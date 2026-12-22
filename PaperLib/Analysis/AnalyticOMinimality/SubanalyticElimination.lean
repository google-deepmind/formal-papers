/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.WeierstrassElimination

import PaperLib.Analysis.AnalyticOMinimality.AnalyticFactorization
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Denef–van den Dries Subanalytic Fiber Elimination

Completes the fiber-dimension induction for `Real.HasFiberElimination` on all
`Real.IsBasicAnalyticUnit` sets:

1. **Step 2 (`step2_level2_nonzero`)**: combines Denef–van den Dries multivariable factorization
   (`Real.exists_dvd_factorization`) with local single-equation Weierstrass elimination
   (`Real.exists_local_nhd_hasFiberElimination_of_analytic_eq`) to eliminate fibers on the
   non-identically-vanishing zero locus of an analytic equation and prove quantifier-free
   definability of the identical-vanishing locus.
2. **Step 3 (`step3_level1`)**: eliminates fibers on pure positivity loci (`r = 0` equations)
   via the boundary–interior critical-point barrier `H(x, y) = ∏ (1 - y_l^2) · ∏ g_j(x, y)`
   and `Real.HasUniformConnectedCover.of_meets_components`.
3. **Step 4 & Full Induction (`Real.hasFiberElimination_of_isBasicAnalyticUnit`)**: combines
   Steps 2 and 3 via `F = ∑ f_i^2` to establish `Real.HasFiberElimination` for every basic
   analytic unit at every fiber dimension `k : ℕ`.

## Main declarations

* `Real.hasFiberElimination_of_isBasicAnalyticUnit`
-/

@[expose] public section

open Filter Topology FirstOrder FirstOrder.Language

namespace Real

/-! ### 1. Analytic Identity Principle, Compact Box Covering, and Fiber Insertion -/

private lemma analyticAt_coord {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    AnalyticAt ℝ (fun z : Fin n → ℝ ↦ z i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).analyticAt x

private lemma isCompact_compactBox {n : ℕ} (a b : Fin n → ℝ) :
    IsCompact (compactBox a b) := by
  rw [compactBox_def]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma isCompact_unitCube (n : ℕ) : IsCompact (unitCube n) := by
  have heq : unitCube n = compactBox (fun _ : Fin n ↦ (-1 : ℝ)) (fun _ ↦ 1) := by
    ext x; simp [mem_unitCube_iff, mem_compactBox_iff]
  rw [heq]
  exact isCompact_compactBox _ _

private lemma convex_unitCube (n : ℕ) : Convex ℝ (unitCube n) := by
  have heq : unitCube n = Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1 := by
    ext x; simp [mem_unitCube_iff, Pi.le_def, forall_and]
  rw [heq]
  exact convex_pi fun _ _ ↦ convex_Icc (-1) 1

private lemma analyticOnNhd_unitCube_eqOn_zero_iff_eventuallyEq_zero
    {k : ℕ} {h : (Fin k → ℝ) → ℝ} (hh : AnalyticOnNhd ℝ h (unitCube k))
    {y₀ : Fin k → ℝ} (hy₀ : y₀ ∈ unitCube k) :
    (∀ y ∈ unitCube k, h y = 0) ↔ h =ᶠ[𝓝 y₀] 0 := by
  constructor
  · intro hall
    obtain ⟨ρ, hρ_pos, hρ_an⟩ := (hh y₀ hy₀).exists_ball_analyticOnNhd
    let ε : ℝ := min (1 / 2) (ρ / 2)
    have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hρ_pos)
    have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_le_rho : ε ≤ ρ / 2 := min_le_right _ _
    let y₁ : Fin k → ℝ := fun j ↦ (1 - ε) * y₀ j
    have hy₁_ball : y₁ ∈ Metric.ball y₀ ρ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hρ_pos]
      intro j
      have hj := mem_unitCube_iff.mp hy₀ j
      rw [Real.dist_eq, abs_lt]
      dsimp only [y₁]
      constructor <;> nlinarith
    let W : Set (Fin k → ℝ) :=
      Metric.ball y₀ ρ ∩ Set.pi Set.univ fun _ : Fin k ↦ Set.Ioo (-1 : ℝ) 1
    have hW_open : IsOpen W :=
      Metric.isOpen_ball.inter (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
    have hy₁_W : y₁ ∈ W := by
      refine ⟨hy₁_ball, fun j _ ↦ ?_⟩
      have hj := mem_unitCube_iff.mp hy₀ j
      dsimp only [y₁]
      constructor <;> nlinarith
    have hW_sub : W ⊆ unitCube k := fun y hy ↦ mem_unitCube_iff.mpr fun j ↦
      ⟨(hy.2 j trivial).1.le, (hy.2 j trivial).2.le⟩
    have hy₁_zero : h =ᶠ[𝓝 y₁] 0 := by
      filter_upwards [hW_open.mem_nhds hy₁_W] with y hy
      exact hall y (hW_sub hy)
    have hball_zero : Set.EqOn h 0 (Metric.ball y₀ ρ) :=
      hρ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball y₀ ρ).isPreconnected hy₁_ball hy₁_zero
    filter_upwards [Metric.ball_mem_nhds y₀ hρ_pos] with y hy
    exact hball_zero hy
  · intro hzero y hy
    exact hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_unitCube k).isPreconnected hy₀ hzero hy

private lemma exists_fin_box_cover_of_isCompact {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : IsCompact K) {δ : (Fin n → ℝ) → ℝ} (hδ : ∀ p ∈ K, 0 < δ p) :
    ∃ (N : ℕ) (pts : Fin N → Fin n → ℝ),
      (∀ i, pts i ∈ K) ∧
      K ⊆ ⋃ i : Fin N,
        compactBox (fun j ↦ pts i j - δ (pts i)) (fun j ↦ pts i j + δ (pts i)) := by
  classical
  have hcov : K ⊆ ⋃ p ∈ K, Metric.ball p (δ p) := fun p hp ↦
    Set.mem_biUnion hp (Metric.mem_ball_self (hδ p hp))
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    hK.elim_finite_subcover_image (fun p _ ↦ Metric.isOpen_ball) hcov
  let s : Finset (Fin n → ℝ) := ht_fin.toFinset
  let eqv : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  refine ⟨Fintype.card s, fun i ↦ (eqv i).val,
    fun i ↦ ht_sub (ht_fin.mem_toFinset.mp (eqv i).property), fun p hp ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp (ht_cov hp) with ⟨q, hqt, hpq⟩
  have hqs : q ∈ s := ht_fin.mem_toFinset.mpr hqt
  refine Set.mem_iUnion.mpr ⟨eqv.symm ⟨q, hqs⟩, ?_⟩
  simp only [Equiv.apply_symm_apply, mem_compactBox_iff]
  intro j
  have hj := (dist_pi_lt_iff (hδ q (ht_sub hqt))).mp (Metric.mem_ball.mp hpq) j
  rw [Real.dist_eq, abs_lt] at hj
  constructor <;> linarith

private lemma hasFiberElimination_insertNth_const {m k : ℕ} (l : Fin (k + 1)) (c : ℝ)
    {B : Set (Fin (m + k) → ℝ)} (hB : HasFiberElimination B) :
    HasFiberElimination
      {z : Fin (m + (k + 1)) → ℝ |
        Fin.append (z ∘ Fin.castAdd (k + 1)) (Fin.removeNth l (z ∘ Fin.natAdd m)) ∈ B ∧
        z (Fin.natAdd m l) = c} := by
  rcases hB with ⟨hQ, hC, N, τ, hτ_term, hτ_wit⟩
  refine ⟨?_, ?_, N, fun i j x ↦ Fin.insertNth (α := fun _ ↦ ℝ) l c (fun r ↦ τ i r x) j,
    fun i j ↦ ?_, fun x ⟨y, hy⟩ ↦ ?_⟩
  · refine hQ.of_eq ?_
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨Fin.insertNth (α := fun _ ↦ ℝ) l c v, ?_, ?_⟩
      · have h1 : Fin.append x (Fin.insertNth (α := fun _ ↦ ℝ) l c v) ∘
            Fin.castAdd (k + 1) = x := funext (Fin.append_left x _)
        have h2 : Fin.append x (Fin.insertNth (α := fun _ ↦ ℝ) l c v) ∘ Fin.natAdd m =
            Fin.insertNth (α := fun _ ↦ ℝ) l c v := funext (Fin.append_right x _)
        rw [h1, h2, Fin.removeNth_insertNth]
        exact hv
      · simp only [Fin.append_right, Fin.insertNth_apply_same]
    · rintro ⟨y, hyB, _⟩
      have h1 : Fin.append x y ∘ Fin.castAdd (k + 1) = x := funext (Fin.append_left x y)
      have h2 : Fin.append x y ∘ Fin.natAdd m = y := funext (Fin.append_right x y)
      rw [h1, h2] at hyB
      exact ⟨Fin.removeNth l y, hyB⟩
  · let Ψ : (Fin m → ℝ) → (Fin k → ℝ) → (Fin (k + 1) → ℝ) :=
      fun _ v ↦ Fin.insertNth (α := fun _ ↦ ℝ) l c v
    have hΨ_cont : ∀ x : Fin m → ℝ,
        ContinuousOn (Ψ x) {v : Fin k → ℝ | Fin.append x v ∈ B} := fun _ ↦
      (continuous_pi fun j ↦ Fin.succAboveCases
        (α := fun j ↦ Continuous (fun v : Fin k → ℝ ↦ Ψ 0 v j)) l
        (by simpa only [Ψ, Fin.insertNth_apply_same] using continuous_const)
        (fun r ↦ by simpa only [Ψ, Fin.insertNth_apply_succAbove] using continuous_apply r)
        j).continuousOn
    refine (hC.image_fiber Ψ hΨ_cont).of_eq ?_
    ext z
    simp only [Set.mem_ofPred_eq, Ψ]
    constructor
    · rintro ⟨v, hvB, hzv⟩
      refine ⟨?_, ?_⟩
      · rw [hzv, Fin.removeNth_insertNth]
        exact hvB
      · have hval := congrFun hzv l
        simpa only [Function.comp_apply, Fin.insertNth_apply_same] using hval
    · rintro ⟨hzB, hzl⟩
      refine ⟨Fin.removeNth l (z ∘ Fin.natAdd m), hzB, ?_⟩
      have hval : (z ∘ Fin.natAdd m) l = c := hzl
      rw [← hval, Fin.insertNth_self_removeNth]
  · refine Fin.succAboveCases (α := fun j ↦
        IsTermFun anStarFamily
          (fun x ↦ Fin.insertNth (α := fun _ ↦ ℝ) l c (fun r ↦ τ i r x) j))
      l ?_ (fun r ↦ ?_) j
    · simpa only [Fin.insertNth_apply_same] using IsTermFun.const c
    · simpa only [Fin.insertNth_apply_succAbove] using hτ_term i r
  · have h1 : Fin.append x y ∘ Fin.castAdd (k + 1) = x := funext (Fin.append_left x y)
    have h2 : Fin.append x y ∘ Fin.natAdd m = y := funext (Fin.append_right x y)
    simp only [Set.mem_ofPred_eq, h1, h2] at hy
    obtain ⟨i, hi⟩ := hτ_wit x ⟨Fin.removeNth l y, hy.1⟩
    refine ⟨i, ?_, ?_⟩
    · have h1' : ∀ y' : Fin (k + 1) → ℝ, Fin.append x y' ∘ Fin.castAdd (k + 1) = x :=
        fun y' ↦ funext (Fin.append_left x y')
      have h2' : ∀ y' : Fin (k + 1) → ℝ, Fin.append x y' ∘ Fin.natAdd m = y' :=
        fun y' ↦ funext (Fin.append_right x y')
      simp only [h1', h2', Fin.removeNth_insertNth]
      exact hi
    · simp only [Fin.append_right, Fin.insertNth_apply_same]

/-! ### 2. Step 2: Non-Identically-Vanishing Zero Locus via Factorization and Weierstrass -/

private lemma step2_local_factorization_box {m k s : ℕ}
    (hIH : ∀ (m' : ℕ) (B : Set (Fin (m' + k) → ℝ)),
      IsBasicAnalyticUnit B → HasFiberElimination B)
    {f : (Fin (m + (k + 1)) → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f (unitCube (m + (k + 1))))
    {g : Fin s → (Fin (m + (k + 1)) → ℝ) → ℝ}
    (hg : ∀ j, AnalyticOnNhd ℝ (g j) (unitCube (m + (k + 1))))
    {x₀ : Fin m → ℝ} (hx₀ : x₀ ∈ unitCube m)
    {y₀ : Fin (k + 1) → ℝ} (hy₀ : y₀ ∈ unitCube (k + 1)) :
    ∃ ρ : ℝ, 0 < ρ ∧
      let Kx := compactBox (fun i ↦ x₀ i - ρ) (fun i ↦ x₀ i + ρ)
      let Ky := compactBox (fun j ↦ max (-1) (y₀ j - ρ)) (fun j ↦ min 1 (y₀ j + ρ))
      IsQFDefinableIn anInvFamily
        {x : Fin m → ℝ | x ∈ Kx ∧ x ∈ unitCube m ∧
          ∀ y ∈ unitCube (k + 1), f (Fin.append x y) = 0} ∧
      HasFiberElimination
        {z : Fin (m + (k + 1)) → ℝ |
          z ∈ unitCube (m + (k + 1)) ∧
          z ∘ Fin.castAdd (k + 1) ∈ Kx ∧
          z ∘ Fin.natAdd m ∈ Ky ∧
          f z = 0 ∧ (∀ j : Fin s, 0 < g j z) ∧
          ¬ (∀ y ∈ unitCube (k + 1), f (Fin.append (z ∘ Fin.castAdd (k + 1)) y) = 0)} := by
  have hp₀ : Fin.append x₀ y₀ ∈ unitCube (m + (k + 1)) :=
    finAppend_mem_unitCube_iff.mpr ⟨hx₀, hy₀⟩
  let app : (Fin m → ℝ) × (Fin (k + 1) → ℝ) → (Fin (m + (k + 1)) → ℝ) :=
    fun p ↦ Fin.append p.1 p.2
  have happ_an : AnalyticAt ℝ app (x₀, y₀) := by
    rw [analyticAt_pi_iff]
    intro idx
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
    · exact ((analyticAt_coord a x₀).comp
        ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin (k + 1) → ℝ)).analyticAt (x₀, y₀))).congr
        (Filter.Eventually.of_forall fun p ↦ by
          simp only [Fin.append_left, Function.comp_apply, ContinuousLinearMap.coe_fst'])
    · exact ((analyticAt_coord b y₀).comp
        ((ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin (k + 1) → ℝ)).analyticAt (x₀, y₀))).congr
        (Filter.Eventually.of_forall fun p ↦ by
          simp only [Fin.append_right, Function.comp_apply, ContinuousLinearMap.coe_snd'])
  obtain ⟨r, a, u, ha_an, hu_an, hfact, hlin⟩ :=
    exists_dvd_factorization ((hf _ hp₀).comp_of_eq happ_an rfl)
  -- Extract a common radius `r₀ > 0` for factorization and analyticity of `a l`.
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hfact
  obtain ⟨Px, hPx, Py, hPy, hPxy⟩ := hfact
  obtain ⟨rx0, hrx0_pos, hrx0_sub⟩ := Metric.nhds_basis_ball.eventually_iff.mp hPx
  obtain ⟨ry0, hry0_pos, hry0_sub⟩ := Metric.nhds_basis_ball.eventually_iff.mp hPy
  choose ra hra_pos hra_an using fun l : Fin r ↦ (ha_an l).exists_ball_analyticOnNhd
  let ι0 := Option (Option (Fin r))
  let rad0 : ι0 → ℝ := fun
    | none => rx0
    | some none => ry0
    | some (some l) => ra l
  have hne0 : (Finset.univ : Finset ι0).Nonempty := ⟨none, Finset.mem_univ none⟩
  let r₀ : ℝ := Finset.univ.inf' hne0 rad0
  have hr₀_pos : 0 < r₀ := by
    rw [Finset.lt_inf'_iff]
    rintro (⟨⟩ | ⟨⟨⟩ | l⟩) _
    · exact hrx0_pos
    · exact hry0_pos
    · exact hra_pos l
  have hr₀_le_rx : r₀ ≤ rx0 := Finset.inf'_le rad0 (Finset.mem_univ none)
  have hr₀_le_ry : r₀ ≤ ry0 := Finset.inf'_le rad0 (Finset.mem_univ (some none))
  have hr₀_le_ra : ∀ l : Fin r, r₀ ≤ ra l :=
    fun l ↦ Finset.inf'_le rad0 (Finset.mem_univ (some (some l)))
  -- Combined functions `F_comb` and `g_comb` on `Fin ((m + r) + (k + 1)) → ℝ`.
  let projX : (Fin ((m + r) + (k + 1)) → ℝ) → (Fin m → ℝ) :=
    fun w ↦ (w ∘ Fin.castAdd (k + 1)) ∘ Fin.castAdd r
  let projZ : (Fin ((m + r) + (k + 1)) → ℝ) → (Fin r → ℝ) :=
    fun w ↦ (w ∘ Fin.castAdd (k + 1)) ∘ Fin.natAdd m
  let projY : (Fin ((m + r) + (k + 1)) → ℝ) → (Fin (k + 1) → ℝ) :=
    fun w ↦ w ∘ Fin.natAdd (m + r)
  let F_comb : (Fin ((m + r) + (k + 1)) → ℝ) → ℝ :=
    fun w ↦ ∑ l : Fin r, projZ w l * u l (projX w, projY w)
  let g_comb : Fin s → (Fin ((m + r) + (k + 1)) → ℝ) → ℝ :=
    fun j w ↦ g j (Fin.append (projX w) (projY w))
  have hproj_eval : ∀ (x : Fin m → ℝ) (zv : Fin r → ℝ) (y : Fin (k + 1) → ℝ),
      projX (Fin.append (Fin.append x zv) y) = x ∧
      projZ (Fin.append (Fin.append x zv) y) = zv ∧
      projY (Fin.append (Fin.append x zv) y) = y := fun x zv y ↦ by
    refine ⟨?_, ?_, ?_⟩
    · ext a'; simp only [projX, Function.comp_apply, Fin.append_left]
    · ext l; simp only [projZ, Function.comp_apply, Fin.append_left, Fin.append_right]
    · ext b; simp only [projY, Function.comp_apply, Fin.append_right]
  -- Apply Step 1 at `(x₀, z₀, y₀)` for every `l₀ : Fin r` and `z₀ ∈ Z_{l₀}`.
  let Zface : Fin r → Set (Fin r → ℝ) := fun l₀ ↦ {zv ∈ unitCube r | zv l₀ = 1}
  have hZface_compact : ∀ l₀ : Fin r, IsCompact (Zface l₀) := fun l₀ ↦
    (isCompact_unitCube r).of_isClosed_subset
      ((isCompact_unitCube r).isClosed.inter (isClosed_eq (continuous_apply l₀) continuous_const))
      (fun _ hz ↦ hz.1)
  have hstep1_pt : ∀ (l₀ : Fin r) (z₀ : Fin r → ℝ), z₀ ∈ Zface l₀ →
      ∃ (δxz δy : ℝ), 0 < δxz ∧ 0 < δy ∧
        (∀ p ∈ compactBox (fun i ↦ Fin.append x₀ z₀ i - δxz)
            (fun i ↦ Fin.append x₀ z₀ i + δxz),
          ¬ (fun y : Fin (k + 1) → ℝ ↦ F_comb (Fin.append p y)) =ᶠ[𝓝 y₀] 0) ∧
        ∀ (axz bxz : Fin (m + r) → ℝ), (∀ i, axz i < bxz i) →
          compactBox axz bxz ⊆
            compactBox (fun i ↦ Fin.append x₀ z₀ i - δxz)
              (fun i ↦ Fin.append x₀ z₀ i + δxz) →
        ∀ (ay by_ : Fin (k + 1) → ℝ),
          compactBox ay by_ ⊆ compactBox (fun j ↦ y₀ j - δy) (fun j ↦ y₀ j + δy) →
        HasFiberElimination
          {w : Fin ((m + r) + (k + 1)) → ℝ |
            w ∘ Fin.castAdd (k + 1) ∈ compactBox axz bxz ∧
            w ∘ Fin.natAdd (m + r) ∈ compactBox ay by_ ∧
            F_comb w = 0 ∧ ∀ j : Fin s, 0 < g_comb j w} := by
    intro l₀ z₀ hz₀
    let q₀ : Fin ((m + r) + (k + 1)) → ℝ := Fin.append (Fin.append x₀ z₀) y₀
    have hq₀ := hproj_eval x₀ z₀ y₀
    have hprojXY_an : AnalyticAt ℝ (fun w ↦ (projX w, projY w)) q₀ := by
      refine AnalyticAt.prod ?_ ?_
      · rw [analyticAt_pi_iff]
        intro a'
        exact analyticAt_coord (Fin.castAdd (k + 1) (Fin.castAdd r a')) q₀
      · rw [analyticAt_pi_iff]
        intro b
        exact analyticAt_coord (Fin.natAdd (m + r) b) q₀
    have hFcomb_an : AnalyticAt ℝ F_comb q₀ := by
      refine Finset.analyticAt_fun_sum Finset.univ fun l _ ↦ ?_
      exact (analyticAt_coord (Fin.castAdd (k + 1) (Fin.natAdd m l)) q₀).mul
        ((hu_an l).comp_of_eq hprojXY_an (Prod.ext hq₀.1 hq₀.2.2))
    have hgcomb_an : ∀ j : Fin s, AnalyticAt ℝ (g_comb j) q₀ := fun j ↦ by
      have happ_xy : AnalyticAt ℝ (fun w ↦ Fin.append (projX w) (projY w)) q₀ := by
        rw [analyticAt_pi_iff]
        intro idx
        refine Fin.addCases (fun a' ↦ ?_) (fun b ↦ ?_) idx
        · simpa only [Fin.append_left, projX, Function.comp_apply] using
            analyticAt_coord (Fin.castAdd (k + 1) (Fin.castAdd r a')) q₀
        · simpa only [Fin.append_right, projY, Function.comp_apply] using
            analyticAt_coord (Fin.natAdd (m + r) b) q₀
      exact (hg j _ hp₀).comp_of_eq happ_xy (by rw [hq₀.1, hq₀.2.2])
    have hFcomb_nz :
        ¬ (fun y : Fin (k + 1) → ℝ ↦
          F_comb (Fin.append (Fin.append x₀ z₀) y)) =ᶠ[𝓝 y₀] 0 := by
      have hfun : (fun y : Fin (k + 1) → ℝ ↦ F_comb (Fin.append (Fin.append x₀ z₀) y)) =
          fun y ↦ ∑ l : Fin r, z₀ l * u l (x₀, y) := by
        ext y
        dsimp only [F_comb]
        rw [(hproj_eval x₀ z₀ y).1, (hproj_eval x₀ z₀ y).2.1, (hproj_eval x₀ z₀ y).2.2]
      rw [hfun]
      exact hlin l₀ z₀ hz₀.2
    exact exists_local_nhd_hasFiberElimination_of_analytic_eq hIH hFcomb_an hFcomb_nz hgcomb_an
  -- Cover each compact face `Zface l₀` by finitely many `δxz / 2`-boxes.
  have hcover_face : ∀ l₀ : Fin r,
      ∃ (N : ℕ) (zpts : Fin N → Fin r → ℝ) (δxz δy : Fin N → ℝ),
        (∀ i, zpts i ∈ Zface l₀ ∧ 0 < δxz i ∧ 0 < δy i) ∧
        (Zface l₀ ⊆ ⋃ i : Fin N,
          compactBox (fun l ↦ zpts i l - δxz i / 2) (fun l ↦ zpts i l + δxz i / 2)) ∧
        (∀ i, ∀ p ∈ compactBox (fun idx ↦ Fin.append x₀ (zpts i) idx - δxz i)
            (fun idx ↦ Fin.append x₀ (zpts i) idx + δxz i),
          ¬ (fun y : Fin (k + 1) → ℝ ↦ F_comb (Fin.append p y)) =ᶠ[𝓝 y₀] 0) ∧
        (∀ i, ∀ (axz bxz : Fin (m + r) → ℝ), (∀ idx, axz idx < bxz idx) →
          compactBox axz bxz ⊆
            compactBox (fun idx ↦ Fin.append x₀ (zpts i) idx - δxz i)
              (fun idx ↦ Fin.append x₀ (zpts i) idx + δxz i) →
          ∀ (ay by_ : Fin (k + 1) → ℝ),
            compactBox ay by_ ⊆
              compactBox (fun j ↦ y₀ j - δy i) (fun j ↦ y₀ j + δy i) →
          HasFiberElimination
            {w : Fin ((m + r) + (k + 1)) → ℝ |
              w ∘ Fin.castAdd (k + 1) ∈ compactBox axz bxz ∧
              w ∘ Fin.natAdd (m + r) ∈ compactBox ay by_ ∧
              F_comb w = 0 ∧ ∀ j : Fin s, 0 < g_comb j w}) := by
    intro l₀
    classical
    let δfun : (Fin r → ℝ) → ℝ := fun zv ↦
      if h : zv ∈ Zface l₀ then (hstep1_pt l₀ zv h).choose / 2 else 1
    have hδfun_pos : ∀ zv ∈ Zface l₀, 0 < δfun zv := fun zv hzv ↦ by
      simp only [δfun, hzv, ↓reduceDIte]
      exact half_pos (hstep1_pt l₀ zv hzv).choose_spec.choose_spec.1
    obtain ⟨N, zpts, hzpts_mem, hzpts_cov⟩ :=
      exists_fin_box_cover_of_isCompact (hZface_compact l₀) hδfun_pos
    refine ⟨N, zpts,
      fun i ↦ (hstep1_pt l₀ (zpts i) (hzpts_mem i)).choose,
      fun i ↦ (hstep1_pt l₀ (zpts i) (hzpts_mem i)).choose_spec.choose,
      fun i ↦ ⟨hzpts_mem i,
        (hstep1_pt l₀ (zpts i) (hzpts_mem i)).choose_spec.choose_spec.1,
        (hstep1_pt l₀ (zpts i) (hzpts_mem i)).choose_spec.choose_spec.2.1⟩,
      ?_,
      fun i ↦ (hstep1_pt l₀ (zpts i) (hzpts_mem i)).choose_spec.choose_spec.2.2.1,
      fun i ↦ (hstep1_pt l₀ (zpts i) (hzpts_mem i)).choose_spec.choose_spec.2.2.2⟩
    intro zv hzv
    rcases Set.mem_iUnion.mp (hzpts_cov hzv) with ⟨i, hi⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    simpa only [δfun, hzpts_mem i, ↓reduceDIte] using hi
  choose N zpts δxz δy hface_pos hface_cov hface_nz hface_elim using hcover_face
  -- Pick a single positive radius `ρ` below `r₀ / 2`, `δxz l₀ i / 2`, and `δy l₀ i / 2`.
  let ιρ := Option (Σ l₀ : Fin r, Fin (N l₀) × Bool)
  let radρ : ιρ → ℝ := fun
    | none => r₀ / 2
    | some ⟨l₀, i, false⟩ => δxz l₀ i / 2
    | some ⟨l₀, i, true⟩ => δy l₀ i / 2
  have hneρ : (Finset.univ : Finset ιρ).Nonempty := ⟨none, Finset.mem_univ none⟩
  let ρ : ℝ := Finset.univ.inf' hneρ radρ
  have hρ_pos : 0 < ρ := by
    rw [Finset.lt_inf'_iff]
    rintro (⟨⟩ | ⟨l₀, i, ⟨⟩ | ⟨⟩⟩) _
    · exact half_pos hr₀_pos
    · exact half_pos (hface_pos l₀ i).2.1
    · exact half_pos (hface_pos l₀ i).2.2
  have hρ_le_r0 : ρ ≤ r₀ / 2 := Finset.inf'_le radρ (Finset.mem_univ none)
  have hρ_le_δxz : ∀ (l₀ : Fin r) (i : Fin (N l₀)), ρ ≤ δxz l₀ i / 2 := fun l₀ i ↦
    Finset.inf'_le radρ (Finset.mem_univ (some ⟨l₀, (i, false)⟩ : ιρ))
  have hρ_le_δy : ∀ (l₀ : Fin r) (i : Fin (N l₀)), ρ ≤ δy l₀ i / 2 := fun l₀ i ↦
    Finset.inf'_le radρ (Finset.mem_univ (some ⟨l₀, (i, true)⟩ : ιρ))
  -- Define the boxes `Kx`, `Ky` and approximate `a l` on `Kx` by `restrictedAnalyticFamily` terms.
  let Kx : Set (Fin m → ℝ) := compactBox (fun i ↦ x₀ i - ρ) (fun i ↦ x₀ i + ρ)
  let Ky : Set (Fin (k + 1) → ℝ) :=
    compactBox (fun j ↦ max (-1) (y₀ j - ρ)) (fun j ↦ min 1 (y₀ j + ρ))
  have hKx_ball : Kx ⊆ Metric.ball x₀ r₀ := fun x hx ↦ by
    rw [Metric.mem_ball, dist_pi_lt_iff hr₀_pos]
    intro i
    have hi := mem_compactBox_iff.mp hx i
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hKy_ball : Ky ⊆ Metric.ball y₀ r₀ := fun y hy ↦ by
    rw [Metric.mem_ball, dist_pi_lt_iff hr₀_pos]
    intro j
    have hj := mem_compactBox_iff.mp hy j
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_right (-1) (y₀ j - ρ), min_le_right (1 : ℝ) (y₀ j + ρ)]
  choose Ta hTa_term hTa_eq using fun l : Fin r ↦
    exists_isTermFun_eqOn_compactBox
      ((hra_an l).mono (hKx_ball.trans (Metric.ball_subset_ball (hr₀_le_ra l))))
  -- On `Kx ∩ unitCube m`, `f(x, ·) ≡ 0` iff all `Ta l x = 0`.
  let Xface : Fin r → Set (Fin m → ℝ) := fun l₀ ↦
    {x : Fin m → ℝ | x ∈ Kx ∧ x ∈ unitCube m ∧ Ta l₀ x ≠ 0 ∧
      ∀ l : Fin r, (Ta l x) ^ 2 ≤ (Ta l₀ x) ^ 2}
  let φface : Fin r → (Fin m → ℝ) → (Fin (m + r) → ℝ) := fun l₀ x ↦
    Fin.append x (fun l : Fin r ↦ Ta l x * (Ta l₀ x)⁻¹)
  have hXface_nz : ∀ (l₀ : Fin r) (x : Fin m → ℝ), x ∈ Xface l₀ →
      ∃ i : Fin (N l₀),
        (fun l : Fin r ↦ Ta l x * (Ta l₀ x)⁻¹) ∈
          compactBox (fun l ↦ zpts l₀ i l - δxz l₀ i / 2)
            (fun l ↦ zpts l₀ i l + δxz l₀ i / 2) ∧
        ¬ (∀ y ∈ unitCube (k + 1), f (Fin.append x y) = 0) := by
    intro l₀ x hx
    have hzv_mem : (fun l : Fin r ↦ Ta l x * (Ta l₀ x)⁻¹) ∈ Zface l₀ := by
      refine ⟨mem_unitCube_iff.mpr fun l ↦ ?_, mul_inv_cancel₀ hx.2.2.1⟩
      have hsq_pos : 0 < (Ta l₀ x) ^ 2 := sq_pos_of_ne_zero hx.2.2.1
      have hratio : (Ta l x * (Ta l₀ x)⁻¹) ^ 2 ≤ 1 := by
        rw [mul_pow, inv_pow, ← div_eq_mul_inv, div_le_one hsq_pos]
        exact hx.2.2.2 l
      have habs : |Ta l x * (Ta l₀ x)⁻¹| ≤ 1 := by
        nlinarith [sq_abs (Ta l x * (Ta l₀ x)⁻¹), abs_nonneg (Ta l x * (Ta l₀ x)⁻¹)]
      exact abs_le.mp habs
    rcases Set.mem_iUnion.mp (hface_cov l₀ hzv_mem) with ⟨i, hi⟩
    refine ⟨i, hi, fun hall ↦ ?_⟩
    have hφ_mem : φface l₀ x ∈
        compactBox (fun idx ↦ Fin.append x₀ (zpts l₀ i) idx - δxz l₀ i)
          (fun idx ↦ Fin.append x₀ (zpts l₀ i) idx + δxz l₀ i) := by
      rw [mem_compactBox_iff]
      intro idx
      refine Fin.addCases (fun a' ↦ ?_) (fun l ↦ ?_) idx
      · simp only [φface, Fin.append_left]
        have ha' := mem_compactBox_iff.mp hx.1 a'
        have hle := hρ_le_δxz l₀ i
        have hpos := (hface_pos l₀ i).2.1
        constructor <;> linarith
      · simp only [φface, Fin.append_right]
        have hl := mem_compactBox_iff.mp hi l
        have hpos := (hface_pos l₀ i).2.1
        constructor <;> linarith
    have hslice_f : AnalyticOnNhd ℝ (fun y : Fin (k + 1) → ℝ ↦ f (Fin.append x y))
        (unitCube (k + 1)) := fun y hy ↦ by
      have hemb : AnalyticAt ℝ (fun y' : Fin (k + 1) → ℝ ↦ Fin.append x y') y := by
        rw [analyticAt_pi_iff]
        intro idx
        refine Fin.addCases (fun a' ↦ ?_) (fun b ↦ ?_) idx
        · simpa only [Fin.append_left] using analyticAt_const (v := x a')
        · simpa only [Fin.append_right] using analyticAt_coord b y
      exact (hf _ (finAppend_mem_unitCube_iff.mpr ⟨hx.2.1, hy⟩)).comp hemb
    have hf_ev : (fun y : Fin (k + 1) → ℝ ↦ f (Fin.append x y)) =ᶠ[𝓝 y₀] 0 :=
      (analyticOnNhd_unitCube_eqOn_zero_iff_eventuallyEq_zero hslice_f hy₀).mp hall
    apply hface_nz l₀ i (φface l₀ x) hφ_mem
    filter_upwards [hf_ev, Metric.ball_mem_nhds y₀ hr₀_pos] with y hyf hy_ball
    have hfact_xy : f (Fin.append x y) = ∑ l : Fin r, a l x * u l (x, y) :=
      hPxy (hrx0_sub (Metric.ball_subset_ball hr₀_le_rx (hKx_ball hx.1)))
        (hry0_sub (Metric.ball_subset_ball hr₀_le_ry hy_ball))
    have hTa_a : ∀ l, a l x = Ta l x := fun l ↦ (hTa_eq l hx.1).symm
    have hcomb_eq :
        F_comb (Fin.append (φface l₀ x) y) = (Ta l₀ x)⁻¹ * f (Fin.append x y) := by
      dsimp only [F_comb, φface]
      rw [(hproj_eval x _ y).1, (hproj_eval x _ y).2.1, (hproj_eval x _ y).2.2, hfact_xy,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hTa_a l]; ring
    rw [hcomb_eq, hyf]; simp
  refine ⟨ρ, hρ_pos, ?_, ?_⟩
  · -- Clause A: `{x ∈ Kx ∩ unitCube m | ∀ y ∈ unitCube (k + 1), f(x, y) = 0}` is QF.
    have hvan_eq :
        {x : Fin m → ℝ | x ∈ Kx ∧ x ∈ unitCube m ∧
          ∀ y ∈ unitCube (k + 1), f (Fin.append x y) = 0} =
        Kx ∩ unitCube m ∩ ⋂ l : Fin r, {x : Fin m → ℝ | Ta l x = 0} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hxK, hxU, hall⟩
        refine ⟨⟨hxK, hxU⟩, fun l ↦ ?_⟩
        by_contra hne
        have hne_fin : (Finset.univ : Finset (Fin r)).Nonempty := ⟨l, Finset.mem_univ l⟩
        obtain ⟨l₀, _, hl₀_max⟩ :=
          Finset.exists_max_image (Finset.univ : Finset (Fin r)) (fun j ↦ (Ta j x) ^ 2) hne_fin
        have hl₀_ne : Ta l₀ x ≠ 0 := by
          intro h0
          have hle := hl₀_max l (Finset.mem_univ l)
          rw [h0, zero_pow two_ne_zero] at hle
          exact hne (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
        have hxface : x ∈ Xface l₀ :=
          ⟨hxK, hxU, hl₀_ne, fun j ↦ hl₀_max j (Finset.mem_univ j)⟩
        exact (hXface_nz l₀ x hxface).choose_spec.2 hall
      · rintro ⟨⟨hxK, hxU⟩, hTa0⟩
        refine ⟨hxK, hxU, ?_⟩
        have hslice_f : AnalyticOnNhd ℝ (fun y : Fin (k + 1) → ℝ ↦ f (Fin.append x y))
            (unitCube (k + 1)) := fun y hy ↦ by
          have hemb : AnalyticAt ℝ (fun y' : Fin (k + 1) → ℝ ↦ Fin.append x y') y := by
            rw [analyticAt_pi_iff]
            intro idx
            refine Fin.addCases (fun a' ↦ ?_) (fun b ↦ ?_) idx
            · simpa only [Fin.append_left] using analyticAt_const (v := x a')
            · simpa only [Fin.append_right] using analyticAt_coord b y
          exact (hf _ (finAppend_mem_unitCube_iff.mpr ⟨hxU, hy⟩)).comp hemb
        rw [analyticOnNhd_unitCube_eqOn_zero_iff_eventuallyEq_zero hslice_f hy₀]
        filter_upwards [Metric.ball_mem_nhds y₀ hr₀_pos] with y hy_ball
        have hfact_xy : f (Fin.append x y) = ∑ l : Fin r, a l x * u l (x, y) :=
          hPxy (hrx0_sub (Metric.ball_subset_ball hr₀_le_rx (hKx_ball hxK)))
            (hry0_sub (Metric.ball_subset_ball hr₀_le_ry hy_ball))
        rw [hfact_xy]
        exact Finset.sum_eq_zero fun l _ ↦ by
          rw [← hTa_eq l hxK, hTa0 l, zero_mul]
    rw [hvan_eq]
    refine ((IsQFDefinableIn.compactBox _ _).inter (IsQFDefinableIn.unitCube _)).inter
      (IsQFDefinableIn.iInter_finite fun l ↦
        (IsQFDefinableIn.eqLocus
          ((hTa_term l).mono restrictedAnalyticFamily_subset_anInvFamily) IsTermFun.zero).of_eq
          (by ext x; rfl))
  · -- Clause B: `B_nz ∩ (Kx × Ky)` has `HasFiberElimination`.
    let B_piece :
        (l₀ : Fin r) → Fin (N l₀) → Set (Fin (m + (k + 1)) → ℝ) := fun l₀ i ↦
      {z : Fin (m + (k + 1)) → ℝ |
        Fin.append (φface l₀ (z ∘ Fin.castAdd (k + 1))) (z ∘ Fin.natAdd m) ∈
          {w : Fin ((m + r) + (k + 1)) → ℝ |
            w ∘ Fin.castAdd (k + 1) ∈
              compactBox
                (Fin.append (fun a' ↦ x₀ a' - ρ) (fun l ↦ zpts l₀ i l - δxz l₀ i / 2))
                (Fin.append (fun a' ↦ x₀ a' + ρ)
                  (fun l ↦ zpts l₀ i l + δxz l₀ i / 2)) ∧
            w ∘ Fin.natAdd (m + r) ∈ Ky ∧
            F_comb w = 0 ∧ ∀ j : Fin s, 0 < g_comb j w} ∧
        z ∘ Fin.castAdd (k + 1) ∈ Xface l₀}
    have hXface_qf : ∀ l₀ : Fin r, IsQFDefinableIn anInvFamily (Xface l₀) := fun l₀ ↦ by
      have hTa_inv : ∀ l : Fin r, IsTermFun anInvFamily (Ta l) :=
        fun l ↦ (hTa_term l).mono restrictedAnalyticFamily_subset_anInvFamily
      have hsq : ∀ l : Fin r, IsTermFun anInvFamily (fun x ↦ (Ta l x) ^ 2) := fun l ↦
        (hTa_inv l).pow 2
      have heq : Xface l₀ = Kx ∩ unitCube m ∩ ({x | Ta l₀ x = 0}ᶜ) ∩
          ⋂ l : Fin r, {x | (Ta l x) ^ 2 ≤ (Ta l₀ x) ^ 2} := by
        ext x; simp [Xface]; tauto
      rw [heq]
      refine (((IsQFDefinableIn.compactBox _ _).inter (IsQFDefinableIn.unitCube _)).inter
        ((IsQFDefinableIn.eqLocus (hTa_inv l₀) IsTermFun.zero).of_eq (by ext x; rfl)).compl).inter
        (IsQFDefinableIn.iInter_finite fun l ↦
          (IsQFDefinableIn.sublevel (hsq l) (hsq l₀)).of_eq (by ext x; rfl))
    have hpiece_elim :
        ∀ (l₀ : Fin r) (i : Fin (N l₀)), HasFiberElimination (B_piece l₀ i) := by
      intro l₀ i
      have hlt : ∀ idx : Fin (m + r),
          Fin.append (fun a' ↦ x₀ a' - ρ) (fun l ↦ zpts l₀ i l - δxz l₀ i / 2) idx <
          Fin.append (fun a' ↦ x₀ a' + ρ) (fun l ↦ zpts l₀ i l + δxz l₀ i / 2) idx := by
        intro idx
        refine Fin.addCases (fun a' ↦ ?_) (fun l ↦ ?_) idx
        · simp only [Fin.append_left]; linarith
        · simp only [Fin.append_right]; linarith [(hface_pos l₀ i).2.1]
      have hsub_xz : compactBox
          (Fin.append (fun a' ↦ x₀ a' - ρ) (fun l ↦ zpts l₀ i l - δxz l₀ i / 2))
          (Fin.append (fun a' ↦ x₀ a' + ρ) (fun l ↦ zpts l₀ i l + δxz l₀ i / 2)) ⊆
          compactBox (fun idx ↦ Fin.append x₀ (zpts l₀ i) idx - δxz l₀ i)
            (fun idx ↦ Fin.append x₀ (zpts l₀ i) idx + δxz l₀ i) := by
        intro p hp
        rw [mem_compactBox_iff] at hp ⊢
        intro idx
        refine Fin.addCases (fun a' ↦ ?_) (fun l ↦ ?_) idx
        · have ha' := hp (Fin.castAdd r a')
          simp only [Fin.append_left] at ha' ⊢
          have hle := hρ_le_δxz l₀ i
          have hpos := (hface_pos l₀ i).2.1
          constructor <;> linarith
        · have hl := hp (Fin.natAdd m l)
          simp only [Fin.append_right] at hl ⊢
          have hpos := (hface_pos l₀ i).2.1
          constructor <;> linarith
      have hsub_y :
          Ky ⊆ compactBox (fun j ↦ y₀ j - δy l₀ i) (fun j ↦ y₀ j + δy l₀ i) := by
        intro y hy
        rw [mem_compactBox_iff] at hy ⊢
        intro j
        have hj := hy j
        have hle := hρ_le_δy l₀ i
        have hpos := (hface_pos l₀ i).2.2
        have hlo := le_max_right (-1 : ℝ) (y₀ j - ρ)
        have hhi := min_le_right (1 : ℝ) (y₀ j + ρ)
        constructor <;> linarith
      have hstep := hface_elim l₀ i _ _ hlt hsub_xz _ _ hsub_y
      have hφ_term :
          ∀ idx : Fin (m + r), IsTermFun anInvFamily (fun x ↦ φface l₀ x idx) := by
        intro idx
        refine Fin.addCases (fun a' ↦ ?_) (fun l ↦ ?_) idx
        · simpa only [φface, Fin.append_left] using IsTermFun.proj (F := anInvFamily) a'
        · simpa only [φface, Fin.append_right] using
            ((hTa_term l).mono restrictedAnalyticFamily_subset_anInvFamily).mul
              (((hTa_term l₀).mono restrictedAnalyticFamily_subset_anInvFamily).inv_anInv)
      exact (hstep.preimage_base hφ_term).inter_base (hXface_qf l₀)
    have hunion_eq :
        {z : Fin (m + (k + 1)) → ℝ |
          z ∈ unitCube (m + (k + 1)) ∧
          z ∘ Fin.castAdd (k + 1) ∈ Kx ∧
          z ∘ Fin.natAdd m ∈ Ky ∧
          f z = 0 ∧ (∀ j : Fin s, 0 < g j z) ∧
          ¬ (∀ y ∈ unitCube (k + 1), f (Fin.append (z ∘ Fin.castAdd (k + 1)) y) = 0)} =
        ⋃ l₀ : Fin r, ⋃ i : Fin (N l₀), B_piece l₀ i := by
      ext z
      let x := z ∘ Fin.castAdd (k + 1)
      let y := z ∘ Fin.natAdd m
      have hz_eq : Fin.append x y = z := by
        ext idx; refine Fin.addCases (fun a' ↦ Fin.append_left _ _ a')
          (fun b ↦ Fin.append_right _ _ b) idx
      have hcomp1 : ∀ l₀ : Fin r,
          Fin.append (φface l₀ (z ∘ Fin.castAdd (k + 1))) (z ∘ Fin.natAdd m) ∘
            Fin.castAdd (k + 1) = φface l₀ (z ∘ Fin.castAdd (k + 1)) :=
        fun l₀ ↦ funext (Fin.append_left _ _)
      have hcomp2 : ∀ l₀ : Fin r,
          Fin.append (φface l₀ (z ∘ Fin.castAdd (k + 1))) (z ∘ Fin.natAdd m) ∘
            Fin.natAdd (m + r) = z ∘ Fin.natAdd m :=
        fun l₀ ↦ funext (Fin.append_right _ _)
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, B_piece, hcomp1, hcomp2]
      constructor
      · rintro ⟨hzU, hxK, hyK, hfz, hgz, hnz⟩
        have hxU : x ∈ unitCube m := (finAppend_mem_unitCube_iff.mp (hz_eq.symm ▸ hzU)).1
        have hex_ne : ∃ l : Fin r, Ta l x ≠ 0 := by
          by_contra hall0
          push Not at hall0
          apply hnz
          have hslice_f : AnalyticOnNhd ℝ (fun y' : Fin (k + 1) → ℝ ↦ f (Fin.append x y'))
              (unitCube (k + 1)) := fun y' hy' ↦ by
            have hemb : AnalyticAt ℝ (fun y'' : Fin (k + 1) → ℝ ↦ Fin.append x y'') y' := by
              rw [analyticAt_pi_iff]
              intro idx
              refine Fin.addCases (fun a' ↦ ?_) (fun b ↦ ?_) idx
              · simpa only [Fin.append_left] using analyticAt_const (v := x a')
              · simpa only [Fin.append_right] using analyticAt_coord b y'
            exact (hf _ (finAppend_mem_unitCube_iff.mpr ⟨hxU, hy'⟩)).comp hemb
          rw [analyticOnNhd_unitCube_eqOn_zero_iff_eventuallyEq_zero hslice_f hy₀]
          filter_upwards [Metric.ball_mem_nhds y₀ hr₀_pos] with y' hy'_ball
          have hfact_xy' : f (Fin.append x y') = ∑ l : Fin r, a l x * u l (x, y') :=
            hPxy (hrx0_sub (Metric.ball_subset_ball hr₀_le_rx (hKx_ball hxK)))
              (hry0_sub (Metric.ball_subset_ball hr₀_le_ry hy'_ball))
          rw [hfact_xy']
          exact Finset.sum_eq_zero fun l _ ↦ by rw [← hTa_eq l hxK, hall0 l, zero_mul]
        rcases hex_ne with ⟨l_ne, hl_ne⟩
        obtain ⟨l₀, _, hl₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin r))
          (fun l ↦ (Ta l x) ^ 2) ⟨l_ne, Finset.mem_univ l_ne⟩
        have hl₀_ne : Ta l₀ x ≠ 0 := by
          intro h0
          have hle := hl₀_max l_ne (Finset.mem_univ l_ne)
          rw [h0, zero_pow two_ne_zero] at hle
          exact hl_ne (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
        have hxface : x ∈ Xface l₀ :=
          ⟨hxK, hxU, hl₀_ne, fun l ↦ hl₀_max l (Finset.mem_univ l)⟩
        obtain ⟨i, hi_box, _⟩ := hXface_nz l₀ x hxface
        refine ⟨l₀, i, ⟨?_, hyK, ?_, ?_⟩, hxface⟩
        · rw [mem_compactBox_iff]
          intro idx
          refine Fin.addCases (fun a' ↦ ?_) (fun l ↦ ?_) idx
          · simpa only [φface, Fin.append_left] using mem_compactBox_iff.mp hxK a'
          · simpa only [φface, Fin.append_right] using mem_compactBox_iff.mp hi_box l
        · have hfact_xy : f (Fin.append x y) = ∑ l : Fin r, a l x * u l (x, y) :=
            hPxy (hrx0_sub (Metric.ball_subset_ball hr₀_le_rx (hKx_ball hxK)))
              (hry0_sub (Metric.ball_subset_ball hr₀_le_ry (hKy_ball hyK)))
          dsimp only [F_comb, φface]
          rw [(hproj_eval x _ y).1, (hproj_eval x _ y).2.1, (hproj_eval x _ y).2.2]
          have hsum_eq :
              (∑ l : Fin r, Ta l x * (Ta l₀ x)⁻¹ * u l (x, y)) =
                (Ta l₀ x)⁻¹ * ∑ l : Fin r, a l x * u l (x, y) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [hTa_eq l hxK]; ring
          rw [hsum_eq, ← hfact_xy, hz_eq, hfz, mul_zero]
        · intro j
          dsimp only [g_comb, φface]
          rw [(hproj_eval x _ y).1, (hproj_eval x _ y).2.2, hz_eq]
          exact hgz j
      · rintro ⟨l₀, i, ⟨hφbox, hyK, hF0, hg0⟩, hxface⟩
        have hyU : y ∈ unitCube (k + 1) := mem_unitCube_iff.mpr fun j ↦
          ⟨(le_max_left (-1) _).trans (mem_compactBox_iff.mp hyK j).1,
            (mem_compactBox_iff.mp hyK j).2.trans (min_le_left 1 _)⟩
        have hzU : z ∈ unitCube (m + (k + 1)) :=
          hz_eq ▸ finAppend_mem_unitCube_iff.mpr ⟨hxface.2.1, hyU⟩
        have hfact_xy : f (Fin.append x y) = ∑ l : Fin r, a l x * u l (x, y) :=
          hPxy (hrx0_sub (Metric.ball_subset_ball hr₀_le_rx (hKx_ball hxface.1)))
            (hry0_sub (Metric.ball_subset_ball hr₀_le_ry (hKy_ball hyK)))
        have hfz : f z = 0 := by
          rw [← hz_eq, hfact_xy]
          dsimp only [F_comb, φface] at hF0
          rw [(hproj_eval x _ y).1, (hproj_eval x _ y).2.1, (hproj_eval x _ y).2.2] at hF0
          have hsum_eq :
              (∑ l : Fin r, a l x * u l (x, y)) =
                Ta l₀ x * ∑ l : Fin r, Ta l x * (Ta l₀ x)⁻¹ * u l (x, y) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            have hinv : Ta l₀ x * (Ta l x * (Ta l₀ x)⁻¹) = Ta l x := by
              rw [mul_left_comm, mul_inv_cancel₀ hxface.2.2.1, mul_one]
            rw [← mul_assoc, hinv, hTa_eq l hxface.1]
          rw [hsum_eq, hF0, mul_zero]
        have hgz : ∀ j : Fin s, 0 < g j z := fun j ↦ by
          have hj := hg0 j
          dsimp only [g_comb, φface] at hj
          rw [(hproj_eval x _ y).1, (hproj_eval x _ y).2.2, hz_eq] at hj
          exact hj
        exact ⟨hzU, hxface.1, hyK, hfz, hgz, (hXface_nz l₀ x hxface).choose_spec.2⟩
    rw [hunion_eq]
    exact HasFiberElimination.iUnion_fin fun l₀ ↦
      HasFiberElimination.iUnion_fin (hpiece_elim l₀)

private lemma step2_level2_nonzero {m k s : ℕ}
    (hIH : ∀ (m' : ℕ) (B : Set (Fin (m' + k) → ℝ)),
      IsBasicAnalyticUnit B → HasFiberElimination B)
    {f : (Fin (m + (k + 1)) → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f (unitCube (m + (k + 1))))
    {g : Fin s → (Fin (m + (k + 1)) → ℝ) → ℝ}
    (hg : ∀ j, AnalyticOnNhd ℝ (g j) (unitCube (m + (k + 1)))) :
    IsQFDefinableIn anInvFamily
      {x : Fin m → ℝ |
        x ∈ unitCube m ∧ ∀ y ∈ unitCube (k + 1), f (Fin.append x y) = 0} ∧
    HasFiberElimination
      {z : Fin (m + (k + 1)) → ℝ |
        z ∈ unitCube (m + (k + 1)) ∧ f z = 0 ∧ (∀ j : Fin s, 0 < g j z) ∧
        ¬ (∀ y ∈ unitCube (k + 1), f (Fin.append (z ∘ Fin.castAdd (k + 1)) y) = 0)} := by
  classical
  constructor
  · -- Cover `unitCube m` at `y₀ = 0`.
    have hy₀ : (0 : Fin (k + 1) → ℝ) ∈ unitCube (k + 1) :=
      mem_unitCube_iff.mpr fun _ ↦ by norm_num
    let δx : (Fin m → ℝ) → ℝ := fun x ↦
      if hx : x ∈ unitCube m then (step2_local_factorization_box hIH hf hg hx hy₀).choose else 1
    have hδx_pos : ∀ x ∈ unitCube m, 0 < δx x := fun x hx ↦ by
      simp only [δx, hx, ↓reduceDIte]
      exact (step2_local_factorization_box hIH hf hg hx hy₀).choose_spec.1
    obtain ⟨Nx, xpts, hxpts_mem, hxpts_cov⟩ :=
      exists_fin_box_cover_of_isCompact (isCompact_unitCube m) hδx_pos
    have hunion :
        {x : Fin m → ℝ |
          x ∈ unitCube m ∧ ∀ y ∈ unitCube (k + 1), f (Fin.append x y) = 0} =
        ⋃ i : Fin Nx,
          {x : Fin m → ℝ |
            x ∈ compactBox (fun a ↦ xpts i a - δx (xpts i))
              (fun a ↦ xpts i a + δx (xpts i)) ∧
            x ∈ unitCube m ∧ ∀ y ∈ unitCube (k + 1), f (Fin.append x y) = 0} := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hxU, hall⟩
        rcases Set.mem_iUnion.mp (hxpts_cov hxU) with ⟨i, hi⟩
        exact ⟨i, hi, hxU, hall⟩
      · rintro ⟨_, _, hxU, hall⟩
        exact ⟨hxU, hall⟩
    rw [hunion]
    refine IsQFDefinableIn.iUnion_finite fun i ↦ ?_
    have hloc := (step2_local_factorization_box hIH hf hg (hxpts_mem i) hy₀).choose_spec.2.1
    simpa only [δx, hxpts_mem i, ↓reduceDIte] using hloc
  · -- Cover `unitCube (m + (k + 1))` by local boxes.
    let δp : (Fin (m + (k + 1)) → ℝ) → ℝ := fun p ↦
      if hp : p ∈ unitCube (m + (k + 1)) then
        have hxy : p ∘ Fin.castAdd (k + 1) ∈ unitCube m ∧
            p ∘ Fin.natAdd m ∈ unitCube (k + 1) :=
          ⟨mem_unitCube_iff.mpr fun a ↦ mem_unitCube_iff.mp hp (Fin.castAdd (k + 1) a),
            mem_unitCube_iff.mpr fun b ↦ mem_unitCube_iff.mp hp (Fin.natAdd m b)⟩
        (step2_local_factorization_box hIH hf hg hxy.1 hxy.2).choose
      else 1
    have hδp_pos : ∀ p ∈ unitCube (m + (k + 1)), 0 < δp p := fun p hp ↦ by
      simp only [δp, hp, ↓reduceDIte]
      have hxy : p ∘ Fin.castAdd (k + 1) ∈ unitCube m ∧
          p ∘ Fin.natAdd m ∈ unitCube (k + 1) :=
        ⟨mem_unitCube_iff.mpr fun a ↦ mem_unitCube_iff.mp hp (Fin.castAdd (k + 1) a),
          mem_unitCube_iff.mpr fun b ↦ mem_unitCube_iff.mp hp (Fin.natAdd m b)⟩
      exact (step2_local_factorization_box hIH hf hg hxy.1 hxy.2).choose_spec.1
    obtain ⟨Np, ppts, hppts_mem, hppts_cov⟩ :=
      exists_fin_box_cover_of_isCompact (isCompact_unitCube (m + (k + 1))) hδp_pos
    have hunion :
        {z : Fin (m + (k + 1)) → ℝ |
          z ∈ unitCube (m + (k + 1)) ∧ f z = 0 ∧ (∀ j : Fin s, 0 < g j z) ∧
          ¬ (∀ y ∈ unitCube (k + 1), f (Fin.append (z ∘ Fin.castAdd (k + 1)) y) = 0)} =
        ⋃ i : Fin Np,
          {z : Fin (m + (k + 1)) → ℝ |
            z ∈ unitCube (m + (k + 1)) ∧
            z ∘ Fin.castAdd (k + 1) ∈
              compactBox (fun a ↦ ppts i (Fin.castAdd (k + 1) a) - δp (ppts i))
                (fun a ↦ ppts i (Fin.castAdd (k + 1) a) + δp (ppts i)) ∧
            z ∘ Fin.natAdd m ∈
              compactBox (fun b ↦ max (-1) (ppts i (Fin.natAdd m b) - δp (ppts i)))
                (fun b ↦ min 1 (ppts i (Fin.natAdd m b) + δp (ppts i))) ∧
            f z = 0 ∧ (∀ j : Fin s, 0 < g j z) ∧
            ¬ (∀ y ∈ unitCube (k + 1), f (Fin.append (z ∘ Fin.castAdd (k + 1)) y) = 0)} := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hzU, hfz, hgz, hnz⟩
        rcases Set.mem_iUnion.mp (hppts_cov hzU) with ⟨i, hi⟩
        refine ⟨i, hzU, ?_, ?_, hfz, hgz, hnz⟩
        · rw [mem_compactBox_iff]
          intro a
          simpa only [Function.comp_apply] using mem_compactBox_iff.mp hi (Fin.castAdd (k + 1) a)
        · rw [mem_compactBox_iff]
          intro b
          have hb1 := mem_unitCube_iff.mp hzU (Fin.natAdd m b)
          have hb2 := mem_compactBox_iff.mp hi (Fin.natAdd m b)
          exact ⟨max_le hb1.1 hb2.1, le_min hb1.2 hb2.2⟩
      · rintro ⟨_, hzU, _, _, hfz, hgz, hnz⟩
        exact ⟨hzU, hfz, hgz, hnz⟩
    rw [hunion]
    refine HasFiberElimination.iUnion_fin fun i ↦ ?_
    have hxy : ppts i ∘ Fin.castAdd (k + 1) ∈ unitCube m ∧
        ppts i ∘ Fin.natAdd m ∈ unitCube (k + 1) :=
      ⟨mem_unitCube_iff.mpr fun a ↦ mem_unitCube_iff.mp (hppts_mem i) (Fin.castAdd (k + 1) a),
        mem_unitCube_iff.mpr fun b ↦ mem_unitCube_iff.mp (hppts_mem i) (Fin.natAdd m b)⟩
    have hloc := (step2_local_factorization_box hIH hf hg hxy.1 hxy.2).choose_spec.2.2
    simpa only [δp, hppts_mem i, ↓reduceDIte, Function.comp_apply] using hloc

/-! ### 3. Step 3: Pure Positivity Locus via Boundary–Interior Critical Points -/

private lemma step3_level1 {m k s : ℕ}
    (hIH : ∀ (m' : ℕ) (B : Set (Fin (m' + k) → ℝ)),
      IsBasicAnalyticUnit B → HasFiberElimination B)
    {g : Fin s → (Fin (m + (k + 1)) → ℝ) → ℝ}
    (hg : ∀ j, AnalyticOnNhd ℝ (g j) (unitCube (m + (k + 1)))) :
    HasFiberElimination
      {z : Fin (m + (k + 1)) → ℝ |
        z ∈ unitCube (m + (k + 1)) ∧ ∀ j : Fin s, 0 < g j z} := by
  let U : Set (Fin (m + (k + 1)) → ℝ) :=
    {z | z ∈ unitCube (m + (k + 1)) ∧ ∀ j : Fin s, 0 < g j z}
  let H : (Fin (m + (k + 1)) → ℝ) → ℝ := fun z ↦
    (∏ l : Fin (k + 1), (1 - (z (Fin.natAdd m l)) ^ 2)) * ∏ j : Fin s, g j z
  let e0 : Fin (m + (k + 1)) → ℝ := Pi.single (Fin.natAdd m 0) (1 : ℝ)
  let dH : (Fin (m + (k + 1)) → ℝ) → ℝ := fun z ↦ fderiv ℝ H z e0
  have hH_an : AnalyticOnNhd ℝ H (unitCube (m + (k + 1))) := by
    intro z hz
    have hprod1 : AnalyticAt ℝ
        (fun w : Fin (m + (k + 1)) → ℝ ↦
          ∏ l : Fin (k + 1), (1 - (w (Fin.natAdd m l)) ^ 2)) z :=
      Finset.analyticAt_fun_prod Finset.univ fun l _ ↦
        analyticAt_const.sub ((analyticAt_coord (Fin.natAdd m l) z).pow 2)
    have hprod2 : AnalyticAt ℝ (fun w ↦ ∏ j : Fin s, g j w) z :=
      Finset.analyticAt_fun_prod Finset.univ fun j _ ↦ hg j z hz
    exact hprod1.mul hprod2
  have hdH_an : AnalyticOnNhd ℝ dH (unitCube (m + (k + 1))) := fun z hz ↦
    ((ContinuousLinearMap.apply ℝ ℝ e0).analyticAt (fderiv ℝ H z)).comp (hH_an.fderiv z hz)
  -- Define boundary faces `U_face l σ` and interior critical set `Z_crit`.
  let U_face : Fin (k + 1) → Bool → Set (Fin (m + (k + 1)) → ℝ) := fun l σ ↦
    {z | z ∈ U ∧ z (Fin.natAdd m l) = if σ then (1 : ℝ) else -1}
  let Z_crit : Set (Fin (m + (k + 1)) → ℝ) :=
    {z | z ∈ unitCube (m + (k + 1)) ∧ dH z = 0 ∧ (∀ j : Fin s, 0 < g j z) ∧
      ¬ (∀ y ∈ unitCube (k + 1), dH (Fin.append (z ∘ Fin.castAdd (k + 1)) y) = 0)}
  let Z : Set (Fin (m + (k + 1)) → ℝ) :=
    (⋃ l : Fin (k + 1), U_face l false ∪ U_face l true) ∪ Z_crit
  have hZ_sub : Z ⊆ U := by
    intro z hz
    rcases hz with hzface | hzc
    · rcases Set.mem_iUnion.mp hzface with ⟨l, h | h⟩
      · exact h.1
      · exact h.1
    · exact ⟨hzc.1, hzc.2.2.1⟩
  have hface_elim : ∀ (l : Fin (k + 1)) (σ : Bool), HasFiberElimination (U_face l σ) := by
    intro l σ
    let c : ℝ := if σ then (1 : ℝ) else -1
    have hc_mem : -1 ≤ c ∧ c ≤ 1 := by cases σ <;> norm_num [c]
    let emb : (Fin (m + k) → ℝ) → (Fin (m + (k + 1)) → ℝ) := fun w ↦
      Fin.append (w ∘ Fin.castAdd k)
        (Fin.insertNth (α := fun _ ↦ ℝ) l c (w ∘ Fin.natAdd m))
    have hemb_an : AnalyticOnNhd ℝ emb (unitCube (m + k)) := fun w _ ↦ by
      rw [analyticAt_pi_iff]
      intro idx
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
      · simpa only [emb, Fin.append_left, Function.comp_apply] using
          analyticAt_coord (Fin.castAdd k a) w
      · refine Fin.succAboveCases
          (α := fun b ↦ AnalyticAt ℝ (fun w' ↦ emb w' (Fin.natAdd m b)) w)
          l ?_ (fun r ↦ ?_) b
        · simpa only [emb, Fin.append_right, Fin.insertNth_apply_same] using
            analyticAt_const (v := c)
        · simpa only [emb, Fin.append_right, Fin.insertNth_apply_succAbove,
            Function.comp_apply] using analyticAt_coord (Fin.natAdd m r) w
    have hemb_maps : Set.MapsTo emb (unitCube (m + k)) (unitCube (m + (k + 1))) := fun w hw ↦ by
      refine finAppend_mem_unitCube_iff.mpr
        ⟨mem_unitCube_iff.mpr fun a ↦ mem_unitCube_iff.mp hw (Fin.castAdd k a),
          mem_unitCube_iff.mpr fun b ↦ ?_⟩
      refine Fin.succAboveCases
        (α := fun b ↦ -1 ≤ Fin.insertNth (α := fun _ ↦ ℝ) l c (w ∘ Fin.natAdd m) b ∧
          Fin.insertNth (α := fun _ ↦ ℝ) l c (w ∘ Fin.natAdd m) b ≤ 1)
        l ?_ (fun r ↦ ?_) b
      · simpa only [Fin.insertNth_apply_same] using hc_mem
      · simpa only [Fin.insertNth_apply_succAbove, Function.comp_apply] using
          mem_unitCube_iff.mp hw (Fin.natAdd m r)
    let B_face : Set (Fin (m + k) → ℝ) :=
      {w | w ∈ unitCube (m + k) ∧ ∀ j : Fin s, 0 < g j (emb w)}
    have hB_bas : IsBasicAnalyticUnit B_face := by
      refine ⟨0, s, Fin.elim0, fun j w ↦ g j (emb w), fun i ↦ i.elim0,
        fun j ↦ (hg j).comp hemb_an hemb_maps, ?_⟩
      ext w; simp [B_face]
    refine (hasFiberElimination_insertNth_const l c (hIH m B_face hB_bas)).of_eq ?_
    ext z
    simp only [Set.mem_ofPred_eq, B_face, U_face, U, c]
    constructor
    · rintro ⟨⟨hcube, hpos⟩, hzl⟩
      have hcube' := finAppend_mem_unitCube_iff.mp hcube
      have hrem_emb : emb (Fin.append (z ∘ Fin.castAdd (k + 1))
          (Fin.removeNth l (z ∘ Fin.natAdd m))) = z := by
        dsimp only [emb, c]
        have h1 : Fin.append (z ∘ Fin.castAdd (k + 1)) (Fin.removeNth l (z ∘ Fin.natAdd m)) ∘
            Fin.castAdd k = z ∘ Fin.castAdd (k + 1) := funext (Fin.append_left _ _)
        have h2 : Fin.append (z ∘ Fin.castAdd (k + 1)) (Fin.removeNth l (z ∘ Fin.natAdd m)) ∘
            Fin.natAdd m = Fin.removeNth l (z ∘ Fin.natAdd m) := funext (Fin.append_right _ _)
        have hzl' : (z ∘ Fin.natAdd m) l = if σ = true then (1 : ℝ) else -1 := hzl
        rw [h1, h2, ← hzl']
        have hins : Fin.insertNth (α := fun _ ↦ ℝ) l ((z ∘ Fin.natAdd m) l)
            (Fin.removeNth l (z ∘ Fin.natAdd m)) = z ∘ Fin.natAdd m :=
          Fin.insertNth_self_removeNth l (z ∘ Fin.natAdd m)
        rw [hins]
        ext idx
        exact Fin.addCases (fun a ↦ Fin.append_left _ _ a)
          (fun b ↦ Fin.append_right _ _ b) idx
      have hzU : z ∈ unitCube (m + (k + 1)) := hrem_emb ▸ hemb_maps hcube
      exact ⟨⟨hzU, fun j ↦ hrem_emb ▸ hpos j⟩, hzl⟩
    · rintro ⟨⟨hzU, hpos⟩, hzl⟩
      have hcube : Fin.append (z ∘ Fin.castAdd (k + 1))
          (Fin.removeNth l (z ∘ Fin.natAdd m)) ∈ unitCube (m + k) :=
        finAppend_mem_unitCube_iff.mpr
          ⟨mem_unitCube_iff.mpr fun a ↦ mem_unitCube_iff.mp hzU (Fin.castAdd (k + 1) a),
            mem_unitCube_iff.mpr fun r ↦ mem_unitCube_iff.mp hzU (Fin.natAdd m (l.succAbove r))⟩
      have hrem_emb : emb (Fin.append (z ∘ Fin.castAdd (k + 1))
          (Fin.removeNth l (z ∘ Fin.natAdd m))) = z := by
        dsimp only [emb, c]
        have h1 : Fin.append (z ∘ Fin.castAdd (k + 1)) (Fin.removeNth l (z ∘ Fin.natAdd m)) ∘
            Fin.castAdd k = z ∘ Fin.castAdd (k + 1) := funext (Fin.append_left _ _)
        have h2 : Fin.append (z ∘ Fin.castAdd (k + 1)) (Fin.removeNth l (z ∘ Fin.natAdd m)) ∘
            Fin.natAdd m = Fin.removeNth l (z ∘ Fin.natAdd m) := funext (Fin.append_right _ _)
        have hzl' : (z ∘ Fin.natAdd m) l = if σ = true then (1 : ℝ) else -1 := hzl
        rw [h1, h2, ← hzl']
        have hins : Fin.insertNth (α := fun _ ↦ ℝ) l ((z ∘ Fin.natAdd m) l)
            (Fin.removeNth l (z ∘ Fin.natAdd m)) = z ∘ Fin.natAdd m :=
          Fin.insertNth_self_removeNth l (z ∘ Fin.natAdd m)
        rw [hins]
        ext idx
        exact Fin.addCases (fun a ↦ Fin.append_left _ _ a)
          (fun b ↦ Fin.append_right _ _ b) idx
      exact ⟨⟨hcube, fun j ↦ hrem_emb.symm ▸ hpos j⟩, hzl⟩
  have hZ_elim : HasFiberElimination Z :=
    (HasFiberElimination.iUnion_fin fun l ↦
      (hface_elim l false).union (hface_elim l true)).union
      (step2_level2_nonzero hIH hdH_an hg).2
  -- Key geometric claim: `Z` meets every connected component of every fiber `U_x`.
  have hmeet : ∀ (x : Fin m → ℝ) (y : Fin (k + 1) → ℝ), Fin.append x y ∈ U →
      ∃ w ∈ connectedComponentIn {v : Fin (k + 1) → ℝ | Fin.append x v ∈ U} y,
        Fin.append x w ∈ Z := by
    intro x y hyU
    have hxU : x ∈ unitCube m := (finAppend_mem_unitCube_iff.mp hyU.1).1
    let Ux : Set (Fin (k + 1) → ℝ) := {v | Fin.append x v ∈ U}
    let C : Set (Fin (k + 1) → ℝ) := connectedComponentIn Ux y
    have hyC : y ∈ C := mem_connectedComponentIn hyU
    by_cases hbdry : ∃ w ∈ C, ∃ l : Fin (k + 1), w l = -1 ∨ w l = 1
    · rcases hbdry with ⟨w, hwC, l, hw_eq | hw_eq⟩
      · refine ⟨w, hwC, Or.inl (Set.mem_iUnion.mpr
          ⟨l, Or.inl ⟨connectedComponentIn_subset Ux y hwC, ?_⟩⟩)⟩
        simpa only [Fin.append_right, Bool.false_eq_true, ↓reduceIte] using hw_eq
      · refine ⟨w, hwC, Or.inl (Set.mem_iUnion.mpr
          ⟨l, Or.inr ⟨connectedComponentIn_subset Ux y hwC, ?_⟩⟩)⟩
        simpa only [Fin.append_right, ↓reduceIte] using hw_eq
    · -- `C ⊆ (-1, 1)^{k+1}`: `C` is open, `H(x, ·)` vanishes on `closure C \ C`, max in `C`.
      push Not at hbdry
      have hC_int : ∀ w ∈ C, ∀ l : Fin (k + 1), -1 < w l ∧ w l < 1 := fun w hwC l ↦ by
        have hwU := (finAppend_mem_unitCube_iff.mp (connectedComponentIn_subset Ux y hwC).1).2
        have hl := mem_unitCube_iff.mp hwU l
        exact ⟨lt_of_le_of_ne hl.1 (Ne.symm (hbdry w hwC l).1),
          lt_of_le_of_ne hl.2 (hbdry w hwC l).2⟩
      have happ_cont : Continuous (fun v : Fin (k + 1) → ℝ ↦ Fin.append x v) :=
        continuous_pi fun idx ↦ Fin.addCases (fun _ ↦ by simpa using continuous_const)
          (fun b ↦ by simpa using continuous_apply b) idx
      have hg_cont : ∀ j : Fin s,
          ContinuousOn (fun v : Fin (k + 1) → ℝ ↦ g j (Fin.append x v)) (unitCube (k + 1)) :=
        fun j ↦ (hg j).continuousOn.comp happ_cont.continuousOn fun v hv ↦
          finAppend_mem_unitCube_iff.mpr ⟨hxU, hv⟩
      have hH_cont :
          ContinuousOn (fun v : Fin (k + 1) → ℝ ↦ H (Fin.append x v)) (unitCube (k + 1)) :=
        hH_an.continuousOn.comp happ_cont.continuousOn fun v hv ↦
          finAppend_mem_unitCube_iff.mpr ⟨hxU, hv⟩
      let Ux_open : Set (Fin (k + 1) → ℝ) :=
        {v | (∀ l : Fin (k + 1), -1 < v l ∧ v l < 1) ∧
          ∀ j : Fin s, 0 < g j (Fin.append x v)}
      have hUx_open_sub : Ux_open ⊆ Ux := fun v hv ↦
        ⟨finAppend_mem_unitCube_iff.mpr ⟨hxU, mem_unitCube_iff.mpr fun l ↦
          ⟨(hv.1 l).1.le, (hv.1 l).2.le⟩⟩, hv.2⟩
      have hUx_open_nhd : ∀ v ∈ Ux_open, Ux_open ∈ 𝓝 v := by
        intro v hv
        have hbox_nhd :
            {w : Fin (k + 1) → ℝ | ∀ l : Fin (k + 1), -1 < w l ∧ w l < 1} ∈ 𝓝 v := by
          have heq : {w : Fin (k + 1) → ℝ | ∀ l : Fin (k + 1), -1 < w l ∧ w l < 1} =
              Set.pi Set.univ fun _ : Fin (k + 1) ↦ Set.Ioo (-1 : ℝ) 1 := by ext w; simp
          rw [heq]
          exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).mem_nhds
            fun l _ ↦ hv.1 l
        have hv_unit : v ∈ unitCube (k + 1) :=
          mem_unitCube_iff.mpr fun l ↦ ⟨(hv.1 l).1.le, (hv.1 l).2.le⟩
        have hg_nhd :
            ∀ j : Fin s, {w : Fin (k + 1) → ℝ | 0 < g j (Fin.append x w)} ∈ 𝓝 v := by
          intro j
          have hcont_at : ContinuousAt (fun w : Fin (k + 1) → ℝ ↦ g j (Fin.append x w)) v :=
            (hg j (Fin.append x v)
              (finAppend_mem_unitCube_iff.mpr ⟨hxU, hv_unit⟩)).continuousAt.comp
              happ_cont.continuousAt
          exact hcont_at.preimage_mem_nhds (isOpen_Ioi.mem_nhds (hv.2 j))
        filter_upwards [hbox_nhd, Filter.eventually_all.mpr hg_nhd] with w hw1 hw2
        exact ⟨hw1, hw2⟩
      have hC_open : IsOpen C := by
        rw [isOpen_iff_mem_nhds]
        intro w hwC
        have hw_op : w ∈ Ux_open := ⟨hC_int w hwC, (connectedComponentIn_subset Ux y hwC).2⟩
        obtain ⟨ε, hε_pos, hε_sub⟩ :=
          Metric.nhds_basis_ball.mem_iff.mp (hUx_open_nhd w hw_op)
        refine Filter.mem_of_superset (Metric.ball_mem_nhds w hε_pos) ?_
        have hsub : Metric.ball w ε ⊆ connectedComponentIn Ux w :=
          (convex_ball w ε).isPreconnected.subset_connectedComponentIn
            (Metric.mem_ball_self hε_pos) (hε_sub.trans hUx_open_sub)
        rwa [← connectedComponentIn_eq hwC] at hsub
      have hC_sub_unit : C ⊆ unitCube (k + 1) := fun w hwC ↦
        (finAppend_mem_unitCube_iff.mp (connectedComponentIn_subset Ux y hwC).1).2
      have hcl_sub_unit : closure C ⊆ unitCube (k + 1) :=
        closure_minimal hC_sub_unit (isCompact_unitCube (k + 1)).isClosed
      have hcl_compact : IsCompact (closure C) :=
        (isCompact_unitCube (k + 1)).of_isClosed_subset isClosed_closure hcl_sub_unit
      obtain ⟨ystar, hystar_cl, hystar_max⟩ :=
        hcl_compact.exists_isMaxOn ⟨y, subset_closure hyC⟩ (hH_cont.mono hcl_sub_unit)
      have hH_y_pos : 0 < H (Fin.append x y) := by
        refine mul_pos (Finset.prod_pos fun l _ ↦ ?_) (Finset.prod_pos fun j _ ↦ hyU.2 j)
        simp only [Fin.append_right]
        have hl := hC_int y hyC l
        nlinarith
      have hH_ystar_pos : 0 < H (Fin.append x ystar) :=
        lt_of_lt_of_le hH_y_pos (hystar_max (subset_closure hyC))
      have hystar_C : ystar ∈ C := by
        by_contra hnotC
        have hnot_op : ystar ∉ Ux_open := by
          intro hop
          obtain ⟨ε, hε_pos, hε_sub⟩ :=
            Metric.nhds_basis_ball.mem_iff.mp (hUx_open_nhd ystar hop)
          obtain ⟨w, hwC, hdw⟩ := Metric.mem_closure_iff.mp hystar_cl ε hε_pos
          have hw_ball : w ∈ Metric.ball ystar ε := by
            simpa [Metric.mem_ball, dist_comm] using hdw
          have hsub : Metric.ball ystar ε ⊆ connectedComponentIn Ux w :=
            (convex_ball ystar ε).isPreconnected.subset_connectedComponentIn
              hw_ball (hε_sub.trans hUx_open_sub)
          rw [← connectedComponentIn_eq hwC] at hsub
          exact hnotC (hsub (Metric.mem_ball_self hε_pos))
        have hg_nonneg : ∀ j : Fin s, 0 ≤ g j (Fin.append x ystar) := fun j ↦ by
          have hclosed : IsClosed {v : Fin (k + 1) → ℝ | v ∈ unitCube (k + 1) ∧
              0 ≤ g j (Fin.append x v)} :=
            (hg_cont j).preimage_isClosed_of_isClosed (isCompact_unitCube (k + 1)).isClosed
              isClosed_Ici
          have hsub : C ⊆ {v : Fin (k + 1) → ℝ | v ∈ unitCube (k + 1) ∧
              0 ≤ g j (Fin.append x v)} := fun v hvC ↦
            ⟨hC_sub_unit hvC, (connectedComponentIn_subset Ux y hvC).2 j |>.le⟩
          exact (closure_minimal hsub hclosed hystar_cl).2
        have hH0 : H (Fin.append x ystar) = 0 := by
          dsimp only [Ux_open, Set.mem_ofPred_eq] at hnot_op
          push Not at hnot_op
          by_cases hint : ∀ l : Fin (k + 1), -1 < ystar l ∧ ystar l < 1
          · obtain ⟨j, hj⟩ := hnot_op hint
            have hj0 : g j (Fin.append x ystar) = 0 := le_antisymm hj (hg_nonneg j)
            dsimp only [H]
            rw [Finset.prod_eq_zero (Finset.mem_univ j) hj0, mul_zero]
          · push Not at hint
            obtain ⟨l, hl⟩ := hint
            have hunit := mem_unitCube_iff.mp (hcl_sub_unit hystar_cl) l
            have hsq1 : 1 - (ystar l) ^ 2 = 0 := by
              rcases eq_or_lt_of_le hunit.1 with h1 | h1
              · rw [← h1]; norm_num
              · have h2 : ystar l = 1 := le_antisymm hunit.2 (hl h1)
                rw [h2]; norm_num
            dsimp only [H]
            have hfac : 1 - (Fin.append x ystar (Fin.natAdd m l)) ^ 2 = 0 := by
              simpa only [Fin.append_right] using hsq1
            rw [Finset.prod_eq_zero (Finset.mem_univ l) hfac, zero_mul]
        linarith
      -- Directional line `γ t = Fin.append x (Function.update ystar 0 t)` along coordinate `0`.
      let γ : ℝ → (Fin (m + (k + 1)) → ℝ) :=
        fun t ↦ Fin.append x (Function.update ystar 0 t)
      have hγ_deriv : ∀ t : ℝ, HasDerivAt γ e0 t := fun t ↦ by
        have hγ_aff : γ = fun s' ↦ Fin.append x (Function.update ystar 0 0) + s' • e0 := by
          ext s' idx
          refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
          · have hne : Fin.castAdd (k + 1) a ≠ Fin.natAdd m 0 := by
              intro heq
              have hval := congrArg Fin.val heq
              simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
              omega
            simp only [γ, e0, Pi.add_apply, Pi.smul_apply, Fin.append_left, Pi.single_apply, hne,
              ↓reduceIte, smul_zero, add_zero]
          · by_cases hb0 : b = 0
            · subst hb0
              simp only [γ, e0, Pi.add_apply, Pi.smul_apply, Fin.append_right,
                Function.update_self, Pi.single_eq_same, smul_eq_mul, mul_one, zero_add]
            · have hne : Fin.natAdd m b ≠ Fin.natAdd m 0 := fun heq ↦
                hb0 (Fin.ext (by
                  have h := congrArg Fin.val heq
                  simp only [Fin.val_natAdd] at h
                  omega))
              simp only [γ, e0, Pi.add_apply, Pi.smul_apply, Fin.append_right,
                Function.update_of_ne hb0, Pi.single_apply, hne, ↓reduceIte, smul_zero, add_zero]
        rw [hγ_aff]
        have hderiv : HasDerivAt
            (fun s' : ℝ ↦ Fin.append x (Function.update ystar 0 0) + s' • e0)
            (0 + (1 : ℝ) • e0) t :=
          (hasDerivAt_const t (Fin.append x (Function.update ystar 0 0))).add
            ((hasDerivAt_id t).smul_const e0)
        simpa only [zero_add, one_smul] using hderiv
      have hHγ_deriv :
          ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (fun s' ↦ H (γ s')) (dH (γ t)) t := by
        intro t ht
        have hγ_mem : γ t ∈ unitCube (m + (k + 1)) := by
          refine finAppend_mem_unitCube_iff.mpr ⟨hxU, mem_unitCube_iff.mpr fun l ↦ ?_⟩
          by_cases hl0 : l = 0
          · subst hl0; simpa only [Function.update_self] using ⟨ht.1, ht.2⟩
          · simpa only [Function.update_of_ne hl0] using
              mem_unitCube_iff.mp (hC_sub_unit hystar_C) l
        exact (hH_an (γ t) hγ_mem).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
      have hdH_zero : dH (Fin.append x ystar) = 0 := by
        have hγ_ystar : γ (ystar 0) = Fin.append x ystar := by
          dsimp only [γ]; rw [Function.update_eq_self]
        have hmax_loc : IsLocalMax (fun s' ↦ H (γ s')) (ystar 0) := by
          have hcont_upd : Continuous (fun s' : ℝ ↦ Function.update ystar 0 s') :=
            continuous_pi fun l ↦ by
              by_cases hl0 : l = 0
              · subst hl0
                have hfun : (fun s' : ℝ ↦ Function.update ystar 0 s' 0) = id := by
                  ext s'; simp
                rw [hfun]
                exact continuous_id
              · simpa only [Function.update_of_ne hl0] using continuous_const
          have hnhd : (fun s' ↦ Function.update ystar 0 s') ⁻¹' C ∈ 𝓝 (ystar 0) :=
            hcont_upd.continuousAt.preimage_mem_nhds
              (hC_open.mem_nhds (by simpa only [Function.update_eq_self] using hystar_C))
          filter_upwards [hnhd] with s' hs'
          rw [hγ_ystar]
          exact hystar_max (subset_closure hs')
        have hderiv := hHγ_deriv (ystar 0) (mem_unitCube_iff.mp (hC_sub_unit hystar_C) 0)
        rw [hγ_ystar] at hderiv
        exact hmax_loc.hasDerivAt_eq_zero hderiv
      have hdH_nz : ¬ (∀ v ∈ unitCube (k + 1), dH (Fin.append x v) = 0) := by
        intro hall0
        have hlt1 : ystar 0 < 1 := (hC_int ystar hystar_C 0).2
        have hge_neg1 : -1 ≤ ystar 0 := (hC_int ystar hystar_C 0).1.le
        have hcont_Icc : ContinuousOn (fun s' ↦ H (γ s')) (Set.Icc (ystar 0) 1) := fun t ht ↦
          (hHγ_deriv t ⟨hge_neg1.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt
        have hderiv_Ioo : ∀ t ∈ Set.Ioo (ystar 0) 1, HasDerivAt (fun s' ↦ H (γ s')) 0 t := by
          intro t ht
          have ht_unit : Function.update ystar 0 t ∈ unitCube (k + 1) :=
            mem_unitCube_iff.mpr fun l ↦ by
              by_cases hl0 : l = 0
              · subst hl0
                simpa only [Function.update_self] using ⟨hge_neg1.trans ht.1.le, ht.2.le⟩
              · simpa only [Function.update_of_ne hl0] using
                  mem_unitCube_iff.mp (hC_sub_unit hystar_C) l
          have hd0 : dH (γ t) = 0 := hall0 _ ht_unit
          rw [← hd0]
          exact hHγ_deriv t ⟨hge_neg1.trans ht.1.le, ht.2.le⟩
        obtain ⟨c, hc, hslope⟩ :=
          exists_hasDerivAt_eq_slope (fun s' ↦ H (γ s')) (fun _ ↦ 0) hlt1 hcont_Icc hderiv_Ioo
        have hH1 : H (γ 1) = 0 := by
          dsimp only [H, γ]
          have hfac : 1 - (Fin.append x (Function.update ystar 0 1) (Fin.natAdd m 0)) ^ 2 = 0 := by
            simp only [Fin.append_right, Function.update_self]; norm_num
          rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (k + 1))) hfac, zero_mul]
        have hH_eq : H (γ 1) = H (γ (ystar 0)) := by
          have hsub_ne : (1 : ℝ) - ystar 0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt1)
          have hnum : H (γ 1) - H (γ (ystar 0)) = 0 :=
            (div_eq_zero_iff.mp hslope.symm).resolve_right hsub_ne
          linarith
        have hγ_ystar : γ (ystar 0) = Fin.append x ystar := by
          dsimp only [γ]; rw [Function.update_eq_self]
        rw [hH1, hγ_ystar] at hH_eq
        linarith
      refine ⟨ystar, hystar_C, Or.inr ⟨(connectedComponentIn_subset Ux y hystar_C).1, hdH_zero,
        (connectedComponentIn_subset Ux y hystar_C).2, ?_⟩⟩
      have hcomp : Fin.append x ystar ∘ Fin.castAdd (k + 1) = x :=
        funext (Fin.append_left x ystar)
      rwa [hcomp]
  -- Lift all 3 clauses of `HasFiberElimination` from `Z` to `U`.
  rcases hZ_elim with ⟨hQZ, hCZ, NZ, τZ, hτZ_term, hτZ_wit⟩
  refine ⟨?_, hCZ.of_meets_components hZ_sub hmeet, NZ, τZ, hτZ_term,
    fun x ⟨y, hyU⟩ ↦ ?_⟩
  · refine hQZ.of_eq ?_
    ext x
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨y, hyZ⟩ ↦ ⟨y, hZ_sub hyZ⟩,
      fun ⟨y, hyU⟩ ↦ let ⟨w, _, hwZ⟩ := hmeet x y hyU; ⟨w, hwZ⟩⟩
  · obtain ⟨w, _, hwZ⟩ := hmeet x y hyU
    obtain ⟨i, hiZ⟩ := hτZ_wit x ⟨w, hwZ⟩
    exact ⟨i, hZ_sub hiZ⟩

/-! ### 4. Step 4 and Complete Fiber-Dimension Induction -/

private lemma step4_level2_general {m k r s : ℕ}
    (hIH : ∀ (m' : ℕ) (B : Set (Fin (m' + k) → ℝ)),
      IsBasicAnalyticUnit B → HasFiberElimination B)
    {f : Fin r → (Fin (m + (k + 1)) → ℝ) → ℝ}
    (hf : ∀ i, AnalyticOnNhd ℝ (f i) (unitCube (m + (k + 1))))
    {g : Fin s → (Fin (m + (k + 1)) → ℝ) → ℝ}
    (hg : ∀ j, AnalyticOnNhd ℝ (g j) (unitCube (m + (k + 1)))) :
    HasFiberElimination
      {z : Fin (m + (k + 1)) → ℝ |
        z ∈ unitCube (m + (k + 1)) ∧ (∀ i : Fin r, f i z = 0) ∧
          ∀ j : Fin s, 0 < g j z} := by
  let F : (Fin (m + (k + 1)) → ℝ) → ℝ := fun z ↦ ∑ i : Fin r, (f i z) ^ 2
  have hF_an : AnalyticOnNhd ℝ F (unitCube (m + (k + 1))) := fun z hz ↦
    Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ (hf i z hz).pow 2
  have hF_iff : ∀ z, F z = 0 ↔ ∀ i : Fin r, f i z = 0 := fun z ↦ by
    dsimp only [F]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (f i z)]
    simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff]
  obtain ⟨hX_vanish, hB_nz⟩ := step2_level2_nonzero hIH hF_an hg
  have hU_elim := step3_level1 hIH hg
  have hsplit :
      {z : Fin (m + (k + 1)) → ℝ |
        z ∈ unitCube (m + (k + 1)) ∧ (∀ i : Fin r, f i z = 0) ∧
          ∀ j : Fin s, 0 < g j z} =
      {z : Fin (m + (k + 1)) → ℝ |
        z ∈ unitCube (m + (k + 1)) ∧ F z = 0 ∧ (∀ j : Fin s, 0 < g j z) ∧
        ¬ (∀ y ∈ unitCube (k + 1), F (Fin.append (z ∘ Fin.castAdd (k + 1)) y) = 0)} ∪
      {z : Fin (m + (k + 1)) → ℝ |
        z ∈ {w : Fin (m + (k + 1)) → ℝ |
          w ∈ unitCube (m + (k + 1)) ∧ ∀ j : Fin s, 0 < g j w} ∧
        z ∘ Fin.castAdd (k + 1) ∈
          {x : Fin m → ℝ |
            x ∈ unitCube m ∧ ∀ y ∈ unitCube (k + 1), F (Fin.append x y) = 0}} := by
    ext z
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hzU, hfz, hgz⟩
      by_cases hall : ∀ y ∈ unitCube (k + 1), F (Fin.append (z ∘ Fin.castAdd (k + 1)) y) = 0
      · right
        exact ⟨⟨hzU, hgz⟩,
          mem_unitCube_iff.mpr fun a ↦ mem_unitCube_iff.mp hzU (Fin.castAdd (k + 1) a), hall⟩
      · left
        exact ⟨hzU, (hF_iff z).mpr hfz, hgz, hall⟩
    · rintro (⟨hzU, hFz, hgz, _⟩ | ⟨⟨hzU, hgz⟩, _, hall⟩)
      · exact ⟨hzU, (hF_iff z).mp hFz, hgz⟩
      · have hyU : z ∘ Fin.natAdd m ∈ unitCube (k + 1) :=
          mem_unitCube_iff.mpr fun b ↦ mem_unitCube_iff.mp hzU (Fin.natAdd m b)
        have hz_eq : Fin.append (z ∘ Fin.castAdd (k + 1)) (z ∘ Fin.natAdd m) = z := by
          ext idx
          exact Fin.addCases (fun a ↦ Fin.append_left _ _ a)
            (fun b ↦ Fin.append_right _ _ b) idx
        have hFz : F z = 0 := hz_eq ▸ hall (z ∘ Fin.natAdd m) hyU
        exact ⟨hzU, (hF_iff z).mp hFz, hgz⟩
  rw [hsplit]
  exact hB_nz.union (hU_elim.inter_base hX_vanish)

/-- **Master Subanalytic Fiber Elimination**: every basic analytic unit `B ⊆ [-1, 1]^{m+k}`
satisfies `Real.HasFiberElimination` over `ℝ^m` (quantifier-free definable projection in
`Real.anInvFamily`, uniform preconnected fiber cover, and finite `Real.anStarFamily`-term fiber
witnessing). -/
theorem hasFiberElimination_of_isBasicAnalyticUnit :
    ∀ (k m : ℕ) (B : Set (Fin (m + k) → ℝ)), IsBasicAnalyticUnit B → HasFiberElimination B
  | 0, m, B, hB => by
    rcases hB with ⟨r, s, f, g, hf, hg, rfl⟩
    choose Tf hTf_term hTf_eq using fun i : Fin r ↦
      exists_isTermFun_eqOn_compactBox (a := fun _ ↦ (-1 : ℝ)) (b := fun _ ↦ 1) (by
        have heq :
            compactBox (fun _ : Fin (m + 0) ↦ (-1 : ℝ)) (fun _ ↦ 1) = unitCube (m + 0) := by
          ext z; simp [mem_compactBox_iff, mem_unitCube_iff]
        rw [heq]; exact hf i)
    choose Tg hTg_term hTg_eq using fun j : Fin s ↦
      exists_isTermFun_eqOn_compactBox (a := fun _ ↦ (-1 : ℝ)) (b := fun _ ↦ 1) (by
        have heq :
            compactBox (fun _ : Fin (m + 0) ↦ (-1 : ℝ)) (fun _ ↦ 1) = unitCube (m + 0) := by
          ext z; simp [mem_compactBox_iff, mem_unitCube_iff]
        rw [heq]; exact hg j)
    have hproj_qf : IsQFDefinableIn anInvFamily
        {x : Fin m → ℝ | Fin.append x Fin.elim0 ∈
          {z | z ∈ unitCube (m + 0) ∧ (∀ i, f i z = 0) ∧ ∀ j, 0 < g j z}} := by
      have heq :
          {x : Fin m → ℝ | Fin.append x Fin.elim0 ∈
            {z | z ∈ unitCube (m + 0) ∧ (∀ i, f i z = 0) ∧ ∀ j, 0 < g j z}} =
          unitCube m ∩
            (⋂ i : Fin r, {x : Fin m → ℝ | Tf i (Fin.append x Fin.elim0) = 0}) ∩
            (⋂ j : Fin s, {x : Fin m → ℝ | 0 < Tg j (Fin.append x Fin.elim0)}) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, finAppend_mem_unitCube_iff]
        have hbox :
            compactBox (fun _ : Fin (m + 0) ↦ (-1 : ℝ)) (fun _ ↦ 1) = unitCube (m + 0) := by
          ext z; simp [mem_compactBox_iff, mem_unitCube_iff]
        have he0 : Fin.elim0 ∈ unitCube 0 := mem_unitCube_iff.mpr fun i ↦ i.elim0
        constructor
        · rintro ⟨⟨hxU, _⟩, hfx, hgx⟩
          have hmem : Fin.append x Fin.elim0 ∈
              compactBox (fun _ : Fin (m + 0) ↦ (-1 : ℝ)) (fun _ ↦ 1) :=
            hbox.symm ▸ finAppend_mem_unitCube_iff.mpr ⟨hxU, he0⟩
          exact ⟨⟨hxU, fun i ↦ (hTf_eq i hmem).trans (hfx i)⟩,
            fun j ↦ (hTg_eq j hmem).symm ▸ hgx j⟩
        · rintro ⟨⟨hxU, hTfx⟩, hTgx⟩
          have hmem : Fin.append x Fin.elim0 ∈
              compactBox (fun _ : Fin (m + 0) ↦ (-1 : ℝ)) (fun _ ↦ 1) :=
            hbox.symm ▸ finAppend_mem_unitCube_iff.mpr ⟨hxU, he0⟩
          exact ⟨⟨hxU, he0⟩, fun i ↦ (hTf_eq i hmem).symm.trans (hTfx i),
            fun j ↦ (hTg_eq j hmem) ▸ hTgx j⟩
      rw [heq]
      have happ_term : ∀ idx : Fin (m + 0),
          IsTermFun anInvFamily
            (fun x : Fin m → ℝ ↦ Fin.append x Fin.elim0 idx) := fun idx ↦
        Fin.addCases (fun a ↦ by simpa only [Fin.append_left] using IsTermFun.proj a)
          (fun b ↦ b.elim0) idx
      refine ((IsQFDefinableIn.unitCube _).inter (IsQFDefinableIn.iInter_finite fun i ↦
        (IsQFDefinableIn.eqLocus
          (((hTf_term i).mono restrictedAnalyticFamily_subset_anInvFamily).comp_vec happ_term)
          IsTermFun.zero).of_eq (by ext x; rfl))).inter
        (IsQFDefinableIn.iInter_finite fun j ↦
          (IsQFDefinableIn.ltLocus IsTermFun.zero
            (((hTg_term j).mono restrictedAnalyticFamily_subset_anInvFamily).comp_vec
              happ_term)).of_eq (by ext x; rfl))
    exact HasFiberElimination.of_k_zero hproj_qf
  | k + 1, m, B, hB => by
    rcases hB with ⟨r, s, f, g, hf, hg, rfl⟩
    exact step4_level2_general (hasFiberElimination_of_isBasicAnalyticUnit k) hf hg

end Real

