module

public import PaperLib.Algebra.Polynomial.DividedDifference
public import PaperLib.Analysis.Calculus.HermiteGenocchi.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Step Recurrences and the Hermite--Genocchi Divided-Difference Identity

This module establishes the simplex step recurrences for `Lagrange.simplexAverage`, introduces the
vector-valued divided difference `Lagrange.dividedDiffVec`, proves its partial-fraction recurrences
and reindexing invariance, and derives the Banach-space and scalar Hermite--Genocchi identities
equating divided differences on pairwise distinct nodes with `Lagrange.hermiteGenocchi`.

## Main declarations

* `Lagrange.sub_smul_simplexAverage_deriv`, `Lagrange.sub_smul_simplexAverage_deriv_tail_init`,
  `Lagrange.sub_last_smul_simplexAverage_deriv`: simplex step recurrences along first/last and
  final two nodes.
* `Lagrange.dividedDiffVec`, `Lagrange.dividedDiffVec_eq_dividedDiff`,
  `Lagrange.dividedDiffVec_comp_equiv`, `Lagrange.dividedDiff_comp_equiv`: vector-valued divided
  differences, compatibility with scalar `Lagrange.dividedDiff`, and reindexing invariance.
* `Lagrange.sub_smul_dividedDiffVec_tail_init`, `Lagrange.sub_smul_dividedDiffVec`,
  `Lagrange.sub_mul_dividedDiff_tail_init`, `Lagrange.sub_mul_dividedDiff`: partial-fraction step
  recurrences for vector-valued and scalar divided differences.
* `Lagrange.dividedDiffVec_eq_hermiteGenocchi`,
  `Lagrange.dividedDiffVec_eq_hermiteGenocchi_of_contDiff`,
  `Lagrange.dividedDiff_eq_hermiteGenocchi`,
  `Lagrange.dividedDiff_eq_hermiteGenocchi_of_contDiff`: the Hermite--Genocchi identity on convex
  open sets and globally on `ℝ`.

## References

* Michael Borinsky, Zeno Capatti, Eric Laenen, Alexandre Salas-Bernárdez, *Flow-oriented
  perturbation theory*, arXiv:2210.05532 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset MeasureTheory Set WithLp

namespace Lagrange

private lemma convexHull_range_subset {E ι : Type*} [AddCommMonoid E] [Module ℝ E] {U : Set E}
    (hU : Convex ℝ U) {x : ι → E} (hx : ∀ i, x i ∈ U) : convexHull ℝ (Set.range x) ⊆ U :=
  hU.convexHull_subset_iff.mpr (Set.range_subset_iff.mpr hx)

private lemma continuousOn_iteratedDeriv_convexHull {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {m : ℕ} {U : Set ℝ} (hU_open : IsOpen U)
    {f : ℝ → F} (hf : ContDiffOn ℝ m f U) {x : Fin (m + 1) → ℝ}
    (hsub : convexHull ℝ (Set.range x) ⊆ U) :
    ContinuousOn (iteratedDeriv m f) (convexHull ℝ (Set.range x)) :=
  ((ContDiffOn.continuousOn_iteratedDerivWithin (𝕜 := ℝ) hf le_rfl hU_open.uniqueDiffOn).congr
    fun _ ht ↦ (iteratedDerivWithin_of_isOpen hU_open ht).symm).mono hsub

section StepRecurrence

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Simplex step recurrence (first and last nodes):** for convex `U ⊆ ℝ` and derivative `h'`
continuous on `convexHull ℝ (Set.range x)`,
`(x_{m+1} - x_0) • ℐ_{m+1}(h'; x) = ℐ_m(h; x_{m+1}, x_1, …, x_m) - ℐ_m(h; x_0, …, x_m)`. -/
theorem sub_smul_simplexAverage_deriv {m : ℕ} {U : Set ℝ} (hU : Convex ℝ U)
    {x : Fin (m + 2) → ℝ} (hx : ∀ i, x i ∈ U) {h h' : ℝ → F}
    (hh : ∀ t ∈ convexHull ℝ (Set.range x), HasDerivWithinAt h (h' t) U t)
    (hh' : ContinuousOn h' (convexHull ℝ (Set.range x))) :
    (x (Fin.last (m + 1)) - x 0) • simplexAverage h' x =
      simplexAverage h (Fin.cons (x (Fin.last (m + 1))) (fun i : Fin m ↦ x i.succ.castSucc)) -
        simplexAverage h (Fin.init x) := by
  have hconv_sub : convexHull ℝ (Set.range x) ⊆ U := convexHull_range_subset hU hx
  have hint_h' : IntegrableOn (fun u ↦ (x (Fin.last (m + 1)) - x 0) • h' (simplexBarycenter x u))
      (TauCeti.fullSimplex (m + 1)) :=
    (integrableOn_comp_simplexBarycenter hh').smul (x (Fin.last (m + 1)) - x 0)
  rw [simplexAverage_apply, ← integral_smul,
    TauCeti.setIntegral_fullSimplex_eq_iterated hint_h' (Fin.last m)]
  let xTop : Fin (m + 1) → ℝ := Fin.cons (x (Fin.last (m + 1))) (fun i : Fin m ↦ x i.succ.castSucc)
  have hslice (y : Fin m → ℝ) (hy : y ∈ TauCeti.coordinateSimplex (Fin m)) :
      ∫ t in Icc 0 (1 - ∑ k, y k),
        (x (Fin.last (m + 1)) - x 0) •
          h' (simplexBarycenter x (toLp 2 ((Fin.last m).insertNth t y))) =
        h (simplexBarycenter xTop (toLp 2 y)) -
          h (simplexBarycenter (Fin.init x) (toLp 2 y)) := by
    set S : ℝ := 1 - ∑ k : Fin m, y k
    have hS : 0 ≤ S := sub_nonneg.mpr ((TauCeti.mem_coordinateSimplex _ _).1 hy).2
    let γ : ℝ → ℝ := fun t ↦ x 0 + ∑ k : Fin m, y k * (x k.succ.castSucc - x 0) +
      t * (x (Fin.last (m + 1)) - x 0)
    have hγ_eq : ∀ t : ℝ,
        simplexBarycenter x (toLp 2 ((Fin.last m).insertNth t y)) = γ t := fun t ↦ by
      rw [simplexBarycenter_eq_add_sum_sub]
      change x 0 + ∑ j : Fin (m + 1),
        ((Fin.last m).insertNth (α := fun _ ↦ ℝ) t y j) * (x j.succ - x 0) = γ t
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ i : Fin m,
          (Fin.last m).insertNth (α := fun _ ↦ ℝ) t y i.castSucc = y i := fun i ↦ by
        rw [← congrFun Fin.succAbove_last i]
        exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) (Fin.last m) t y i
      have hlast_app : (Fin.last m).insertNth (α := fun _ ↦ ℝ) t y (Fin.last m) = t :=
        Fin.insertNth_apply_same (α := fun _ ↦ ℝ) (Fin.last m) t y
      simp_rw [hcast, Fin.succ_castSucc, hlast_app, Fin.succ_last]; dsimp only [γ]; ring
    have hγ0 : γ 0 = simplexBarycenter (Fin.init x) (toLp 2 y) := by
      rw [simplexBarycenter_eq_add_sum_sub]; dsimp only [γ, Fin.init]
      simp_rw [show ∀ i : Fin m, i.succ.castSucc = i.castSucc.succ from fun i ↦
        (Fin.succ_castSucc i).symm]
      simp only [Fin.castSucc_zero, zero_mul, add_zero, smul_eq_mul]
    have hγS : γ S = simplexBarycenter xTop (toLp 2 y) := by
      rw [simplexBarycenter_eq_add_sum_sub]
      change x 0 + ∑ k : Fin m, y k * (x k.succ.castSucc - x 0) +
          (1 - ∑ k : Fin m, y k) * (x (Fin.last (m + 1)) - x 0) =
        xTop 0 + ∑ k : Fin m, y k * (xTop k.succ - xTop 0)
      simp only [xTop, Fin.cons_zero, Fin.cons_succ, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul]; ring
    have hγ_mem : ∀ t ∈ Icc 0 S, γ t ∈ convexHull ℝ (Set.range x) := fun t ht ↦ by
      rw [← hγ_eq t]
      exact simplexBarycenter_mem_convexHull x
        ((TauCeti.toLp_insertNth_mem_fullSimplex_iff (Fin.last m) t y).2 ⟨hy, ht⟩)
    simp_rw [hγ_eq]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hS, ← hγS, ← hγ0]
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (x (Fin.last (m + 1)) - x 0) t := fun t ↦ by
      dsimp only [γ]
      have hd := (hasDerivAt_id t).mul_const (x (Fin.last (m + 1)) - x 0)
      rw [one_mul] at hd
      exact hd.const_add (x 0 + ∑ k : Fin m, y k * (x k.succ.castSucc - x 0))
    have hcomp_deriv : ∀ t ∈ Icc 0 S,
        HasDerivWithinAt (h ∘ γ) ((x (Fin.last (m + 1)) - x 0) • h' (γ t)) (Icc 0 S) t :=
      fun t ht ↦ (hh (γ t) (hγ_mem t ht)).scomp t (hγ_deriv t).hasDerivWithinAt
        (fun s hs ↦ hconv_sub (hγ_mem s hs))
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hS
      (fun t ht ↦ (hcomp_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (hcomp_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) ?_
    exact (continuousOn_const.smul
      (hh'.comp (by fun_prop : Continuous γ).continuousOn hγ_mem)).intervalIntegrable_of_Icc hS
  rw [setIntegral_congr_fun (TauCeti.isClosed_coordinateSimplex _).measurableSet hslice,
    TauCeti.setIntegral_coordinateSimplex_eq_fullSimplex]
  simp only [toLp_ofLp]
  have hh_cont : ContinuousOn h (convexHull ℝ (Set.range x)) := fun t ht ↦
    ((hh t ht).mono hconv_sub).continuousWithinAt
  have hsub_top : Set.range xTop ⊆ Set.range x := by
    rintro _ ⟨k, rfl⟩; cases k using Fin.cases with
    | zero => exact ⟨Fin.last (m + 1), rfl⟩
    | succ i => exact ⟨i.succ.castSucc, rfl⟩
  have hsub_bot : Set.range (Fin.init x) ⊆ Set.range x := by
    rintro _ ⟨k, rfl⟩; exact ⟨k.castSucc, rfl⟩
  rw [simplexAverage_apply, simplexAverage_apply]
  exact integral_sub (integrableOn_comp_simplexBarycenter (hh_cont.mono (convexHull_mono hsub_top)))
    (integrableOn_comp_simplexBarycenter (hh_cont.mono (convexHull_mono hsub_bot)))

private lemma cons_last_eq_tail_comp_finRotate_symm {α : Type*} {m : ℕ} (x : Fin (m + 2) → α) :
    Fin.cons (x (Fin.last (m + 1))) (fun i : Fin m ↦ x i.succ.castSucc) =
      Fin.tail x ∘ (finRotate (m + 1)).symm := by
  ext k; cases k using Fin.cases with
  | zero =>
    have h0 : (finRotate (m + 1)).symm 0 = Fin.last m :=
      (finRotate (m + 1)).symm_apply_eq.mpr finRotate_last.symm
    simp [h0, Fin.tail]
  | succ i =>
    have hsymm : (finRotate (m + 1)).symm i.succ = i.castSucc :=
      (finRotate (m + 1)).symm_apply_eq.mpr (finRotate_of_lt i.isLt).symm
    simp [hsymm, Fin.tail, Fin.castSucc_succ]

/-- Tail-init formulation of `Lagrange.sub_smul_simplexAverage_deriv`. -/
theorem sub_smul_simplexAverage_deriv_tail_init {m : ℕ} {U : Set ℝ} (hU : Convex ℝ U)
    {x : Fin (m + 2) → ℝ} (hx : ∀ i, x i ∈ U) {h h' : ℝ → F}
    (hh : ∀ t ∈ convexHull ℝ (Set.range x), HasDerivWithinAt h (h' t) U t)
    (hh' : ContinuousOn h' (convexHull ℝ (Set.range x))) :
    (x (Fin.last (m + 1)) - x 0) • simplexAverage h' x =
      simplexAverage h (Fin.tail x) - simplexAverage h (Fin.init x) := by
  rw [sub_smul_simplexAverage_deriv hU hx hh hh', cons_last_eq_tail_comp_finRotate_symm,
    simplexAverage_comp_perm]

/-- **Simplex step recurrence (last two nodes):**
`(x_{m+1} - x_m) • ℐ_{m+1}(h'; x) = ℐ_m(h; x_0, …, x_{m-1}, x_{m+1}) - ℐ_m(h; x_0, …, x_m)`. -/
theorem sub_last_smul_simplexAverage_deriv {m : ℕ} {U : Set ℝ} (hU : Convex ℝ U)
    {x : Fin (m + 2) → ℝ} (hx : ∀ i, x i ∈ U) {h h' : ℝ → F}
    (hh : ∀ t ∈ convexHull ℝ (Set.range x), HasDerivWithinAt h (h' t) U t)
    (hh' : ContinuousOn h' (convexHull ℝ (Set.range x))) :
    (x (Fin.last (m + 1)) - x (Fin.castSucc (Fin.last m))) • simplexAverage h' x =
      simplexAverage h (Fin.snoc (Fin.init (Fin.init x)) (x (Fin.last (m + 1)))) -
        simplexAverage h (Fin.init x) := by
  let τ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 (Fin.castSucc (Fin.last m))
  have hrange : Set.range (x ∘ τ) = Set.range x := by
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  have hrec := sub_smul_simplexAverage_deriv (x := x ∘ τ) hU (fun i ↦ hx (τ i))
    (by rwa [hrange]) (by rwa [hrange])
  have hτ_last : τ (Fin.last (m + 1)) = Fin.last (m + 1) :=
    Equiv.swap_apply_of_ne_of_ne Fin.last_pos.ne' (Fin.castSucc_lt_last (Fin.last m)).ne'
  rw [simplexAverage_comp_perm h' x τ, Function.comp_apply, Function.comp_apply, hτ_last,
    Equiv.swap_apply_left] at hrec
  rw [hrec]
  rcases m with _ | m
  · simp [Fin.snoc, Fin.init, τ]
  · let σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 (Fin.last (m + 1))
    have hmid_idx : ∀ j : Fin m,
        τ j.castSucc.succ.castSucc = j.castSucc.succ.castSucc ∧
          σ j.castSucc.succ = j.castSucc.succ := fun j ↦ by
      have hj_ne : j.castSucc.succ ≠ Fin.last (m + 1) := fun h ↦
        (Fin.castSucc_lt_last j).ne (Fin.succ_inj.mp (h.trans (Fin.succ_last m).symm))
      exact ⟨Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (Fin.castSucc_inj.not.mpr hj_ne),
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hj_ne⟩
    have htop : (Fin.cons (x (Fin.last (m + 2)))
        (fun i : Fin (m + 1) ↦ (x ∘ τ) i.succ.castSucc)) =
        Fin.snoc (Fin.init (Fin.init x)) (x (Fin.last (m + 2))) ∘ σ := by
      ext k; cases k using Fin.cases with
      | zero => simp [Function.comp_apply, σ, Fin.snoc]
      | succ i =>
        cases i using Fin.lastCases with
        | last =>
          have h1 : (Fin.last m).succ.castSucc = Fin.castSucc (Fin.last (m + 1)) := by
            rw [Fin.succ_last]
          have h2 : τ (Fin.castSucc (Fin.last (m + 1))) = 0 := Equiv.swap_apply_right _ _
          have h3 : σ (Fin.last m).succ = 0 := by
            rw [Fin.succ_last]; exact Equiv.swap_apply_right _ _
          simp only [Function.comp_apply, Fin.cons_succ, h1, h2, h3]
          simp [Fin.snoc, Fin.init]
        | cast j =>
          simp only [Function.comp_apply, Fin.cons_succ, (hmid_idx j).1, (hmid_idx j).2]
          rw [Fin.succ_castSucc j, Fin.snoc_castSucc]; rfl
    have hbot : Fin.init (x ∘ τ) = Fin.init x ∘ σ := by
      ext k; cases k using Fin.cases with
      | zero => simp [Fin.init, τ, σ]
      | succ i =>
        cases i using Fin.lastCases with
        | last => simp [Fin.init, τ, σ, Fin.succ_last m]
        | cast j => dsimp only [Fin.init, Function.comp_apply]; rw [(hmid_idx j).1, (hmid_idx j).2]
    change simplexAverage h (Fin.cons (x (Fin.last (m + 2)))
        (fun i : Fin (m + 1) ↦ (x ∘ τ) i.succ.castSucc)) -
      simplexAverage h (Fin.init (x ∘ τ)) = _
    rw [htop, hbot, simplexAverage_comp_perm, simplexAverage_comp_perm]

end StepRecurrence

section DividedDifferenceBridge

/-- Vector-valued Lagrange divided difference `∑ i, (∏ j ≠ i, (x i - x j)⁻¹) • f (x i)`. -/
noncomputable def dividedDiffVec {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} (x : Fin m → K) (f : K → V) : V :=
  ∑ i : Fin m, (∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹) • f (x i)

/-- Unapplied definitional unfolding of `Lagrange.dividedDiffVec`. -/
theorem dividedDiffVec_def {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m : ℕ} :
    dividedDiffVec (K := K) (V := V) (m := m) =
      fun x f ↦ ∑ i : Fin m, (∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹) • f (x i) := rfl

/-- Pointwise sum formula for `Lagrange.dividedDiffVec`. -/
@[grind =]
theorem dividedDiffVec_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}
    (x : Fin m → K) (f : K → V) :
    dividedDiffVec x f = ∑ i : Fin m, (∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹) • f (x i) := rfl

/-- Compatibility of `Lagrange.dividedDiffVec` with scalar `Lagrange.dividedDiff` when `V = K`. -/
@[simp]
theorem dividedDiffVec_eq_dividedDiff {K : Type*} [Field K] {m : ℕ} (x : Fin m → K) (f : K → K) :
    dividedDiffVec x f = dividedDiff x f := by
  rw [dividedDiffVec_apply, dividedDiff_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, mul_comm]

/-- On a single node, `Lagrange.dividedDiffVec` evaluates `f` at `x 0`. -/
@[simp]
theorem dividedDiffVec_fin_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (x : Fin 1 → K) (f : K → V) : dividedDiffVec x f = f (x 0) := by simp [dividedDiffVec_apply]

/-- Reindexing invariance of `Lagrange.dividedDiffVec` along any bijection `e : Fin m ≃ Fin n`. -/
theorem dividedDiffVec_comp_equiv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m n : ℕ} (x : Fin n → K) (e : Fin m ≃ Fin n) (f : K → V) :
    dividedDiffVec (x ∘ e) f = dividedDiffVec x f := by
  rw [dividedDiffVec_apply, dividedDiffVec_apply, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprod : ∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, (x (e i) - x (e j))⁻¹ =
      ∏ k ∈ (Finset.univ : Finset (Fin n)).erase (e i), (x (e i) - x k)⁻¹ :=
    Finset.prod_bij (fun (j : Fin m) _ ↦ e j)
      (fun j hj ↦ Finset.mem_erase.mpr ⟨e.injective.ne (Finset.mem_erase.mp hj).1,
        Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun k hk ↦ ⟨e.symm k, Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (by simpa using congrArg e h), Finset.mem_univ _⟩,
        e.apply_symm_apply k⟩)
      (fun _ _ ↦ rfl)
  simp only [Function.comp_apply, hprod]

/-- Reindexing invariance of scalar `Lagrange.dividedDiff` along any `e : Fin m ≃ Fin n`. -/
theorem dividedDiff_comp_equiv {K : Type*} [Field K] {m n : ℕ} (x : Fin n → K) (e : Fin m ≃ Fin n)
    (f : K → K) : dividedDiff (x ∘ e) f = dividedDiff x f := by
  rw [← dividedDiffVec_eq_dividedDiff, ← dividedDiffVec_eq_dividedDiff]
  exact dividedDiffVec_comp_equiv x e f

/-- Partial-fraction step recurrence `(x_{m+1} - x_0) • f[x] = f[Fin.tail x] - f[Fin.init x]`. -/
theorem sub_smul_dividedDiffVec_tail_init {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} {x : Fin (m + 2) → K} (hx : Function.Injective x) (f : K → V) :
    (x (Fin.last (m + 1)) - x 0) • dividedDiffVec x f =
      dividedDiffVec (Fin.tail x) f - dividedDiffVec (Fin.init x) f := by
  rw [dividedDiffVec_apply, dividedDiffVec_apply, dividedDiffVec_apply, Finset.smul_sum,
    Fin.sum_univ_castSucc (n := m + 1), Fin.sum_univ_succ (n := m),
    Fin.sum_univ_castSucc (f := fun k : Fin (m + 1) ↦
      (∏ j ∈ Finset.univ.erase k, (Fin.tail x k - Fin.tail x j)⁻¹) • f (Fin.tail x k)),
    Fin.sum_univ_succ (f := fun k : Fin (m + 1) ↦
      (∏ j ∈ Finset.univ.erase k, (Fin.init x k - Fin.init x j)⁻¹) • f (Fin.init x k))]
  have hprod_erase_zero : ∀ {n : ℕ} (y : Fin (n + 1) → K) (a : Fin n),
      ∏ j ∈ (Finset.univ : Finset (Fin (n + 1))).erase a.succ, (y a.succ - y j)⁻¹ =
        (y a.succ - y 0)⁻¹ *
          ∏ k ∈ (Finset.univ : Finset (Fin n)).erase a, (y a.succ - y k.succ)⁻¹ := by
    intro n y a
    rw [← Finset.mul_prod_erase _ _
      (Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero a).symm, Finset.mem_univ _⟩)]; congr 1; symm
    refine Finset.prod_bij (fun (k : Fin n) _ ↦ k.succ)
      (fun k hk ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero k,
        Finset.mem_erase.mpr ⟨Fin.succ_inj.not.mpr (Finset.mem_erase.mp hk).1, Finset.mem_univ _⟩⟩)
      (fun _ _ _ _ h ↦ Fin.succ_inj.mp h) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero (Finset.mem_erase.mp hj).1
    exact ⟨k, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (congrArg Fin.succ h),
        Finset.mem_univ _⟩, rfl⟩
  have hprod_erase_last : ∀ {n : ℕ} (y : Fin (n + 1) → K) (a : Fin n),
      ∏ j ∈ (Finset.univ : Finset (Fin (n + 1))).erase a.castSucc, (y a.castSucc - y j)⁻¹ =
        (y a.castSucc - y (Fin.last n))⁻¹ *
          ∏ k ∈ (Finset.univ : Finset (Fin n)).erase a, (y a.castSucc - y k.castSucc)⁻¹ := by
    intro n y a
    rw [← Finset.mul_prod_erase _ _
      (Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last a).ne', Finset.mem_univ _⟩)]; congr 1; symm
    refine Finset.prod_bij (fun (k : Fin n) _ ↦ k.castSucc)
      (fun k hk ↦ Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last k).ne,
        Finset.mem_erase.mpr ⟨Fin.castSucc_inj.not.mpr (Finset.mem_erase.mp hk).1,
          Finset.mem_univ _⟩⟩)
      (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    have hjl : j ≠ Fin.last n := (Finset.mem_erase.mp hj).1
    have hja : j ≠ a.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    exact ⟨j.castPred hjl, Finset.mem_erase.mpr
      ⟨fun h ↦ hja (by rw [← h, Fin.castSucc_castPred]), Finset.mem_univ _⟩,
      Fin.castSucc_castPred j hjl⟩
  have h0 : (x (Fin.last (m + 1)) - x 0) •
      ((∏ j ∈ (Finset.univ : Finset (Fin (m + 2))).erase (Fin.castSucc (0 : Fin (m + 1))),
          (x (Fin.castSucc (0 : Fin (m + 1))) - x j)⁻¹) • f (x (Fin.castSucc (0 : Fin (m + 1))))) =
      -((∏ k ∈ (Finset.univ : Finset (Fin (m + 1))).erase (0 : Fin (m + 1)),
          (Fin.init x (0 : Fin (m + 1)) - Fin.init x k)⁻¹) • f (Fin.init x (0 : Fin (m + 1)))) := by
    rw [hprod_erase_last x 0]; simp only [Fin.castSucc_zero, Fin.init, smul_smul]
    rw [show x (Fin.last (m + 1)) - x 0 = -(x 0 - x (Fin.last (m + 1))) by ring, ← mul_assoc,
      neg_mul, mul_inv_cancel₀ (sub_ne_zero.mpr (hx.ne Fin.last_pos.ne)), neg_one_mul, neg_smul]
  have hlast : (x (Fin.last (m + 1)) - x 0) •
      ((∏ j ∈ (Finset.univ : Finset (Fin (m + 2))).erase (Fin.last (m + 1)),
          (x (Fin.last (m + 1)) - x j)⁻¹) • f (x (Fin.last (m + 1)))) =
      (∏ k ∈ (Finset.univ : Finset (Fin (m + 1))).erase (Fin.last m),
          (Fin.tail x (Fin.last m) - Fin.tail x k)⁻¹) • f (Fin.tail x (Fin.last m)) := by
    have hls : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
    rw [← hls, hprod_erase_zero x (Fin.last m)]; simp only [Fin.tail, hls, smul_smul]
    rw [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr (hx.ne Fin.last_pos.ne')), one_mul]
  have hmid : ∀ i : Fin m,
      (x (Fin.last (m + 1)) - x 0) •
        ((∏ j ∈ (Finset.univ : Finset (Fin (m + 2))).erase i.succ.castSucc,
            (x i.succ.castSucc - x j)⁻¹) • f (x i.succ.castSucc)) =
      (∏ k ∈ (Finset.univ : Finset (Fin (m + 1))).erase i.castSucc,
          (Fin.tail x i.castSucc - Fin.tail x k)⁻¹) • f (Fin.tail x i.castSucc) -
      (∏ k ∈ (Finset.univ : Finset (Fin (m + 1))).erase i.succ,
          (Fin.init x i.succ - Fin.init x k)⁻¹) • f (Fin.init x i.succ) := fun i ↦ by
    rw [hprod_erase_last x i.succ]
    change (x (Fin.last (m + 1)) - x 0) •
        (((x i.succ.castSucc - x (Fin.last (m + 1)))⁻¹ *
            ∏ k ∈ (Finset.univ : Finset (Fin (m + 1))).erase i.succ,
              (Fin.init x i.succ - Fin.init x k)⁻¹) • f (x i.succ.castSucc)) = _
    rw [hprod_erase_zero (Fin.init x) i, hprod_erase_last (Fin.tail x) i]
    have hsc : ∀ r : Fin m, (Fin.tail x) r.castSucc = x r.succ.castSucc := fun _ ↦ by
      simp only [Fin.tail, Fin.castSucc_succ]
    simp only [hsc, show Fin.tail x (Fin.last m) = x (Fin.last (m + 1)) by simp [Fin.tail],
      show Fin.init x 0 = x 0 from rfl,
      show ∀ r : Fin m, Fin.init x r.succ = x r.succ.castSucc from fun _ ↦ rfl,
      smul_smul, ← sub_smul]; congr 1
    have hne0 : x i.succ.castSucc - x 0 ≠ 0 := sub_ne_zero.mpr (hx.ne (by simp [Fin.ext_iff]))
    have hnel : x i.succ.castSucc - x (Fin.last (m + 1)) ≠ 0 :=
      sub_ne_zero.mpr (hx.ne (Fin.castSucc_lt_last i.succ).ne)
    field_simp [hne0, hnel]; ring
  rw [h0, hlast, Finset.sum_congr rfl fun i _ ↦ hmid i, Finset.sum_sub_distrib]; abel

/-- Partial-fraction step recurrence for `Lagrange.dividedDiffVec` with `Fin.cons`. -/
theorem sub_smul_dividedDiffVec {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} {x : Fin (m + 2) → K} (hx : Function.Injective x) (f : K → V) :
    (x (Fin.last (m + 1)) - x 0) • dividedDiffVec x f =
      dividedDiffVec (Fin.cons (x (Fin.last (m + 1))) (fun i : Fin m ↦ x i.succ.castSucc)) f -
        dividedDiffVec (Fin.init x) f := by
  rw [sub_smul_dividedDiffVec_tail_init hx f, cons_last_eq_tail_comp_finRotate_symm,
    dividedDiffVec_comp_equiv]

/-- Scalar partial-fraction step recurrence (`Fin.tail` / `Fin.init` form). -/
theorem sub_mul_dividedDiff_tail_init {K : Type*} [Field K] {m : ℕ} {x : Fin (m + 2) → K}
    (hx : Function.Injective x) (f : K → K) :
    (x (Fin.last (m + 1)) - x 0) * dividedDiff x f =
      dividedDiff (Fin.tail x) f - dividedDiff (Fin.init x) f := by
  simpa only [dividedDiffVec_eq_dividedDiff, smul_eq_mul] using
    sub_smul_dividedDiffVec_tail_init hx f

/-- Scalar partial-fraction step recurrence (`Fin.cons` / `Fin.init` form). -/
theorem sub_mul_dividedDiff {K : Type*} [Field K] {m : ℕ} {x : Fin (m + 2) → K}
    (hx : Function.Injective x) (f : K → K) :
    (x (Fin.last (m + 1)) - x 0) * dividedDiff x f =
      dividedDiff (Fin.cons (x (Fin.last (m + 1))) (fun i : Fin m ↦ x i.succ.castSucc)) f -
        dividedDiff (Fin.init x) f := by
  simpa only [dividedDiffVec_eq_dividedDiff, smul_eq_mul] using sub_smul_dividedDiffVec hx f

private lemma hasDerivWithinAt_iteratedDeriv_of_contDiffOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {m : ℕ} {U : Set ℝ} (hU_open : IsOpen U) {f : ℝ → F}
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f U) {t : ℝ} (htU : t ∈ U) :
    HasDerivWithinAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f t) U t := by
  have hcd : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f t := hf.contDiffAt (hU_open.mem_nhds htU)
  have hle : ((1 : ℕ) : WithTop ℕ∞) + (m : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by
    norm_cast; omega
  have hdiff : DifferentiableAt ℝ (iteratedDeriv m f) t :=
    (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) F).symm.differentiableAt.comp t
      ((hcd.iteratedFDeriv_right hle).differentiableAt one_ne_zero)
  rw [iteratedDeriv_succ]; exact hdiff.hasDerivAt.hasDerivWithinAt

/-- **Hermite--Genocchi Identity (Banach-space form on a convex open set):** for `f ∈ C^m(U, F)`
and pairwise distinct nodes `x : Fin (m + 1) → ℝ` in `U`,
`dividedDiffVec x f = hermiteGenocchi m f x`. -/
theorem dividedDiffVec_eq_hermiteGenocchi {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {m : ℕ} {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : ℝ → F} (hf : ContDiffOn ℝ m f U) {x : Fin (m + 1) → ℝ}
    (hxU : ∀ i, x i ∈ U) (hx_inj : Function.Injective x) :
    dividedDiffVec x f = hermiteGenocchi m f x := by
  induction m with
  | zero => rw [dividedDiffVec_fin_one, hermiteGenocchi_zero]
  | succ m ih =>
    have hne : x (Fin.last (m + 1)) - x 0 ≠ 0 := sub_ne_zero.mpr (hx_inj.ne Fin.last_pos.ne')
    have hf_le : ContDiffOn ℝ m f U := hf.of_le (by exact_mod_cast Nat.le_succ m)
    have hsub : convexHull ℝ (Set.range x) ⊆ U := convexHull_range_subset hU_conv hxU
    have hstep_int := sub_smul_simplexAverage_deriv_tail_init hU_conv hxU
      (fun _ ht ↦ hasDerivWithinAt_iteratedDeriv_of_contDiffOn hU_open hf (hsub ht))
      (continuousOn_iteratedDeriv_convexHull hU_open hf hsub)
    have htail_eq : dividedDiffVec (Fin.tail x) f = hermiteGenocchi m f (Fin.tail x) :=
      ih hf_le (fun i ↦ hxU i.succ) (hx_inj.comp (Fin.succ_injective _))
    have hinit_eq : dividedDiffVec (Fin.init x) f = hermiteGenocchi m f (Fin.init x) :=
      ih hf_le (fun i ↦ hxU i.castSucc) (hx_inj.comp (Fin.castSucc_injective _))
    have hsmul_eq : (x (Fin.last (m + 1)) - x 0) • dividedDiffVec x f =
        (x (Fin.last (m + 1)) - x 0) • hermiteGenocchi (m + 1) f x := by
      rw [sub_smul_dividedDiffVec_tail_init hx_inj f, htail_eq, hinit_eq, hermiteGenocchi_apply,
        hermiteGenocchi_apply, hermiteGenocchi_apply, hstep_int]
    simpa [inv_smul_smul₀ hne] using congrArg ((x (Fin.last (m + 1)) - x 0)⁻¹ • ·) hsmul_eq

/-- Global $C^m(\mathbb{R}, F)$ specialization of `Lagrange.dividedDiffVec_eq_hermiteGenocchi`. -/
theorem dividedDiffVec_eq_hermiteGenocchi_of_contDiff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {m : ℕ} {f : ℝ → F} (hf : ContDiff ℝ m f)
    {x : Fin (m + 1) → ℝ} (hx_inj : Function.Injective x) :
    dividedDiffVec x f = hermiteGenocchi m f x :=
  dividedDiffVec_eq_hermiteGenocchi isOpen_univ convex_univ hf.contDiffOn
    (fun _ ↦ Set.mem_univ _) hx_inj

/-- **Hermite--Genocchi Identity (scalar `Lagrange.dividedDiff` form on a convex open set).** -/
theorem dividedDiff_eq_hermiteGenocchi {m : ℕ} {U : Set ℝ} (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ m f U) {x : Fin (m + 1) → ℝ}
    (hxU : ∀ i, x i ∈ U) (hx_inj : Function.Injective x) :
    dividedDiff x f = hermiteGenocchi m f x := by
  rw [← dividedDiffVec_eq_dividedDiff]
  exact dividedDiffVec_eq_hermiteGenocchi hU_open hU_conv hf hxU hx_inj

/-- Global $C^m(\mathbb{R}, \mathbb{R})$ specialization of
`Lagrange.dividedDiff_eq_hermiteGenocchi`. -/
theorem dividedDiff_eq_hermiteGenocchi_of_contDiff {m : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ m f)
    {x : Fin (m + 1) → ℝ} (hx_inj : Function.Injective x) :
    dividedDiff x f = hermiteGenocchi m f x :=
  dividedDiff_eq_hermiteGenocchi isOpen_univ convex_univ hf.contDiffOn (fun _ ↦ Set.mem_univ _)
    hx_inj

end DividedDifferenceBridge

end Lagrange
