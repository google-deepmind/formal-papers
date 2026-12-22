module

public import Mathlib.Analysis.ODE.ExistUnique

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Periodic Orbits of Nonvanishing Smooth Vector Fields on Compact Fibers

Provides the local sign-change helper `exists_opposite_signs_of_hasDerivAt_ne_zero` and the
compact periodic orbit theorem `exists_periodic_orbit_on_compact`, which glues uniform local
integral curves of a nonvanishing $C^\infty$ vector field on a compact invariant set with local
flow-box coverage into a global periodic orbit of minimal positive period $T_0 > 0$.

## Main declarations

* `EuclideanGeometry.exists_opposite_signs_of_hasDerivAt_ne_zero`
* `EuclideanGeometry.exists_periodic_orbit_on_compact`
-/

@[expose] public section

open scoped NNReal Topology

namespace EuclideanGeometry

/-- Helper: `HasDerivAt` of a function with nonzero derivative implies the function is locally
injective away from `0` (in fact takes strictly opposite signs on `-δ` and `δ`). -/
theorem exists_opposite_signs_of_hasDerivAt_ne_zero {g : ℝ → ℝ} {d : ℝ}
    (hg0 : g 0 = 0) (hgd : HasDerivAt g d 0) (hd : d ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ < η ∧
      ((0 < g δ ∧ g (-δ) < 0) ∨ (g δ < 0 ∧ 0 < g (-δ))) := by
  have hlim := hgd.tendsto_slope_zero
  have hopen : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t⁻¹ * g t - d| < |d| / 2 := by
    have h1 : Metric.ball d (|d| / 2) ∈ 𝓝 d :=
      Metric.ball_mem_nhds d (half_pos (abs_pos.mpr hd))
    filter_upwards [hlim h1] with t ht
    simpa [slope_def_field, hg0, Real.dist_eq, div_eq_inv_mul] using ht
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hopen
  obtain ⟨r, hr, hball⟩ := hopen
  let δ := min (r / 2) (η / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr) (half_pos hη)
  have hδ_lt : δ < η := (min_le_right _ _).trans_lt (half_lt_self hη)
  have hδ_r : dist δ 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  have hnegδ_r : dist (-δ) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  have hpos_est := hball hδ_r (ne_of_gt hδ_pos)
  have hneg_est := hball hnegδ_r (ne_of_lt (neg_lt_zero.mpr hδ_pos))
  refine ⟨δ, hδ_pos, hδ_lt, ?_⟩
  rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
  · right
    rw [abs_of_neg hd_neg, abs_lt] at hpos_est hneg_est
    have h1 : δ⁻¹ * g δ < 0 := by linarith
    have h2 : (-δ)⁻¹ * g (-δ) < 0 := by linarith
    constructor
    · nlinarith [inv_pos.mpr hδ_pos]
    · have hinv : (-δ)⁻¹ < 0 := inv_lt_zero.mpr (neg_lt_zero.mpr hδ_pos)
      nlinarith
  · left
    rw [abs_of_pos hd_pos, abs_lt] at hpos_est hneg_est
    have h1 : 0 < δ⁻¹ * g δ := by linarith
    have h2 : 0 < (-δ)⁻¹ * g (-δ) := by linarith
    constructor
    · nlinarith [inv_pos.mpr hδ_pos]
    · have hinv : (-δ)⁻¹ < 0 := inv_lt_zero.mpr (neg_lt_zero.mpr hδ_pos)
      nlinarith


/-! ### 4. Global Periodic Flow on a Compact Regular 1-Dimensional Fiber -/

section PeriodicFlow

/-- A `C^∞` vector field `X` with no zeros on a compact invariant set `M ⊆ (α → ℝ)` satisfying the
local flow-box coverage property admits a global periodic integral curve `γ : ℝ → M` from `z₀` of
minimal period `T₀ > 0` that is injective on `[0, T₀)`. -/
theorem exists_periodic_orbit_on_compact {α : Type*} [Fintype α]
    {X : (α → ℝ) → (α → ℝ)} (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    {M : Set (α → ℝ)} (hM : IsCompact M) {z₀ : α → ℝ} (hz₀ : z₀ ∈ M)
    (hX_ne : ∀ z ∈ M, X z ≠ 0)
    (hinv : ∀ z ∈ M, ∀ (φ : ℝ → α → ℝ) (ε : ℝ), 0 < ε → φ 0 = z →
      (∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt φ (X (φ t)) t) → ∀ t ∈ Set.Ioo (-ε) ε, φ t ∈ M)
    (hflowbox : ∀ w ∈ M, ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ φ : ℝ → α → ℝ,
      φ 0 = w ∧ (∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt φ (X (φ t)) t ∧ φ t ∈ M) ∧
      ∀ z ∈ M ∩ Metric.ball w r, ∃ t ∈ Set.Ioo (-ε) ε, φ t = z) :
    ∃ (γ : ℝ → α → ℝ) (T₀ : ℝ) (K : ℝ≥0),
      LipschitzOnWith K X M ∧ 0 < T₀ ∧ γ 0 = z₀ ∧ (∀ t, γ t ∈ M) ∧
      (∀ t, HasDerivAt γ (X (γ t)) t) ∧ (∀ t, γ (t + T₀) = γ t) ∧
      Set.InjOn γ (Set.Ico 0 T₀) := by
  classical
  -- Step 1: Global Lipschitz constant `K` for `X` on `M` via boundedness of `fderiv ℝ X` on a
  -- closed ball containing `M`.
  obtain ⟨R, hMR⟩ := hM.isBounded.subset_closedBall (0 : α → ℝ)
  let R' : ℝ := max R 1
  have hMR' : M ⊆ Metric.closedBall 0 R' :=
    hMR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  have hcb_ne : (Metric.closedBall (0 : α → ℝ) R').Nonempty :=
    ⟨0, Metric.mem_closedBall_self (le_trans zero_le_one (le_max_right R 1))⟩
  have hfd_cont : Continuous (fun z : α → ℝ ↦ ‖fderiv ℝ X z‖) :=
    (hX.continuous_fderiv (by simp)).norm
  obtain ⟨z_max, -, hz_max⟩ := (isCompact_closedBall (0 : α → ℝ) R').exists_isMaxOn hcb_ne
    hfd_cont.continuousOn
  let K : ℝ≥0 := ‖fderiv ℝ X z_max‖₊
  have hXLip_cb : LipschitzOnWith K X (Metric.closedBall 0 R') :=
    (convex_closedBall 0 R').lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z _ ↦ (hX.differentiable (by simp)).differentiableAt)
      (fun z hz ↦ by
        change (‖fderiv ℝ X z‖₊ : ℝ≥0) ≤ K
        exact_mod_cast hz_max hz)
  have hXLip : LipschitzOnWith K X M := hXLip_cb.mono hMR'
  -- Step 2: Uniform local existence radius `δ > 0` across compact `M`.
  have hloc : ∀ w ∈ M, ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ x ∈ Metric.closedBall w r,
      ∃ φ : ℝ → α → ℝ, φ 0 = x ∧ ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt φ (X (φ t)) t := fun w _ ↦ by
    have hX1 : ContDiffAt ℝ 1 X w := hX.contDiffAt.of_le (by simp)
    obtain ⟨r, hr, ε, hε, H⟩ :=
      hX1.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
    refine ⟨r, hr, ε, hε, fun x hx ↦ ?_⟩
    obtain ⟨φ, hφ0, hφd⟩ := H x hx
    exact ⟨φ, hφ0, fun t ht ↦ hφd t (by simpa using ht)⟩
  choose rLoc hrLoc εLoc hεLoc hLocSol using hloc
  let rFun : (α → ℝ) → ℝ := fun w ↦ if hw : w ∈ M then rLoc w hw else 1
  obtain ⟨F, hFM, hFfin, hFcov⟩ := hM.elim_finite_subcover_image
    (c := fun w ↦ Metric.ball w (rFun w))
    (fun _ _ ↦ Metric.isOpen_ball)
    (fun w hw ↦ by
      have hr : 0 < rFun w := by simp only [rFun, hw, ↓reduceDIte]; exact hrLoc w hw
      exact Set.mem_biUnion hw (Metric.mem_ball_self hr))
  let Ffin : Finset (α → ℝ) := hFfin.toFinset
  have hFfinM : ∀ w ∈ Ffin, w ∈ M := fun w hw ↦ hFM (hFfin.mem_toFinset.mp hw)
  have hFne : Ffin.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hz := hFcov hz₀
    rw [Set.mem_iUnion₂] at hz
    obtain ⟨w, hwF, _⟩ := hz
    have hwFin : w ∈ Ffin := hFfin.mem_toFinset.mpr hwF
    simp [hempty] at hwFin
  let δ : ℝ := Ffin.attach.inf' (Finset.attach_nonempty_iff.mpr hFne)
    (fun w ↦ εLoc w.val (hFfinM w.val w.property))
  have hδ_pos : 0 < δ := by
    change 0 < Ffin.attach.inf' _ _
    rw [Finset.lt_inf'_iff]
    intro w _
    exact hεLoc w.val (hFfinM w.val w.property)
  have hunif : ∀ x ∈ M, ∃ φ : ℝ → α → ℝ, φ 0 = x ∧
      ∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt φ (X (φ t)) t ∧ φ t ∈ M := fun x hx ↦ by
    have hxF := hFcov hx
    rw [Set.mem_iUnion₂] at hxF
    obtain ⟨w, hwF, hxw⟩ := hxF
    have hwFin : w ∈ Ffin := hFfin.mem_toFinset.mpr hwF
    have hxw' : x ∈ Metric.ball w (rLoc w (hFM hwF)) := by
      simpa [rFun, hFM hwF] using hxw
    have hδ_le : δ ≤ εLoc w (hFfinM w hwFin) :=
      Finset.inf'_le (f := fun u : {u // u ∈ Ffin} ↦ εLoc u.val (hFfinM u.val u.property))
        (Finset.mem_attach Ffin ⟨w, hwFin⟩)
    obtain ⟨φ, hφ0, hφd⟩ := hLocSol w (hFM hwF) x (Metric.ball_subset_closedBall hxw')
    have hφd' : ∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt φ (X (φ t)) t := fun t ht ↦
      hφd t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨φ, hφ0, fun t ht ↦ ⟨hφd' t ht, hinv x hx φ δ hδ_pos hφ0 hφd' t ht⟩⟩
  -- Step 3: Glue uniform local solutions with step size `h := δ / 2` to a global solution `γ`.
  let h : ℝ := δ / 2
  have hh_eq : 2 * h = δ := by dsimp only [h]; ring
  have hh_pos : 0 < h := half_pos hδ_pos
  have hh_mem : h ∈ Set.Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  have hnegh_mem : -h ∈ Set.Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  let nextStep : {x : α → ℝ // x ∈ M} → {x : α → ℝ // x ∈ M} := fun x ↦
    let φ := Classical.choose (hunif x.val x.property)
    ⟨φ h, ((Classical.choose_spec (hunif x.val x.property)).2 h hh_mem).2⟩
  let prevStep : {x : α → ℝ // x ∈ M} → {x : α → ℝ // x ∈ M} := fun x ↦
    let φ := Classical.choose (hunif x.val x.property)
    ⟨φ (-h), ((Classical.choose_spec (hunif x.val x.property)).2 (-h) hnegh_mem).2⟩
  let yPos : ℕ → {x : α → ℝ // x ∈ M} := Nat.rec ⟨z₀, hz₀⟩ (fun _ y ↦ nextStep y)
  let yNeg : ℕ → {x : α → ℝ // x ∈ M} := Nat.rec (prevStep ⟨z₀, hz₀⟩) (fun _ y ↦ prevStep y)
  let ySub : ℤ → {x : α → ℝ // x ∈ M}
    | Int.ofNat n => yPos n
    | Int.negSucc n => yNeg n
  let φk : ℤ → ℝ → α → ℝ := fun k ↦ Classical.choose (hunif (ySub k).val (ySub k).property)
  have hφk0 : ∀ k : ℤ, φk k 0 = (ySub k).val := fun k ↦
    (Classical.choose_spec (hunif (ySub k).val (ySub k).property)).1
  have hφkd : ∀ k : ℤ, ∀ s ∈ Set.Ioo (-δ) δ,
      HasDerivAt (φk k) (X (φk k s)) s ∧ φk k s ∈ M := fun k ↦
    (Classical.choose_spec (hunif (ySub k).val (ySub k).property)).2
  let gk : ℤ → ℝ → α → ℝ := fun k t ↦ φk k (t - (k : ℝ) * h)
  have hgk_sol : ∀ k : ℤ, ∀ t ∈ Set.Ioo (((k : ℝ) - 2) * h) (((k : ℝ) + 2) * h),
      HasDerivAt (gk k) (X (gk k t)) t ∧ gk k t ∈ M := fun k t ht ↦ by
    have hs : t - (k : ℝ) * h ∈ Set.Ioo (-δ) δ := by
      constructor <;> linarith [ht.1, ht.2, hh_eq]
    obtain ⟨hd, hm⟩ := hφkd k (t - (k : ℝ) * h) hs
    have hsub : HasDerivAt (fun u : ℝ ↦ u - (k : ℝ) * h) 1 t := by
      simpa using (hasDerivAt_id t).sub_const ((k : ℝ) * h)
    have hcomp := hd.scomp t hsub
    simpa [gk, Function.comp_def, one_smul] using And.intro hcomp hm
  have hgk_overlap : ∀ k : ℤ, Set.EqOn (gk k) (gk (k + 1))
      (Set.Ioo (((k : ℝ) - 1) * h) (((k : ℝ) + 2) * h)) := fun k ↦ by
    have hsub_k : Set.Ioo (((k : ℝ) - 1) * h) (((k : ℝ) + 2) * h) ⊆
        Set.Ioo (((k : ℝ) - 2) * h) (((k : ℝ) + 2) * h) := fun t ht ↦
      ⟨by linarith [ht.1], ht.2⟩
    have hsub_k1 : Set.Ioo (((k : ℝ) - 1) * h) (((k : ℝ) + 2) * h) ⊆
        Set.Ioo ((((k + 1 : ℤ) : ℝ) - 2) * h) ((((k + 1 : ℤ) : ℝ) + 2) * h) := fun t ht ↦ by
      push_cast; constructor <;> linarith [ht.1, ht.2]
    cases k with
    | ofNat n =>
      -- Match at `t₀ = ((n : ℝ) + 1) * h`
      have ht₀ : ((n : ℝ) + 1) * h ∈
          Set.Ioo (((Int.ofNat n : ℝ) - 1) * h) (((Int.ofNat n : ℝ) + 2) * h) := by
        simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
        constructor <;> linarith
      have heq₀ : gk (Int.ofNat n) (((n : ℝ) + 1) * h) =
          gk (Int.ofNat n + 1) (((n : ℝ) + 1) * h) := by
        have hstep : (ySub (Int.ofNat n + 1)).val = φk (Int.ofNat n) h := by
          have hadd : Int.ofNat n + 1 = Int.ofNat (n + 1) := rfl
          rw [hadd]
        have h1 : ((n : ℝ) + 1) * h - (Int.ofNat n : ℝ) * h = h := by
          simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; ring
        have h2 : ((n : ℝ) + 1) * h - ((Int.ofNat n + 1 : ℤ) : ℝ) * h = 0 := by
          simp only [Int.ofNat_eq_natCast, Int.cast_add, Int.cast_natCast, Int.cast_one]; ring
        simp only [gk, h1, h2, hφk0, hstep]
      exact ODE_solution_unique_of_mem_Ioo (v := fun _ ↦ X) (s := fun _ ↦ M)
        (fun _ _ ↦ hXLip) ht₀
        (fun t ht ↦ hgk_sol (Int.ofNat n) t (hsub_k ht))
        (fun t ht ↦ hgk_sol (Int.ofNat n + 1) t (hsub_k1 ht)) heq₀
    | negSucc n =>
      -- Match at `t₀ = (Int.negSucc n : ℝ) * h`
      have ht₀ : (Int.negSucc n : ℝ) * h ∈
          Set.Ioo (((Int.negSucc n : ℝ) - 1) * h) (((Int.negSucc n : ℝ) + 2) * h) := by
        constructor <;> linarith
      have heq₀ : gk (Int.negSucc n) ((Int.negSucc n : ℝ) * h) =
          gk (Int.negSucc n + 1) ((Int.negSucc n : ℝ) * h) := by
        have h1 : (Int.negSucc n : ℝ) * h - (Int.negSucc n : ℝ) * h = 0 := sub_self _
        have h2 : (Int.negSucc n : ℝ) * h - ((Int.negSucc n + 1 : ℤ) : ℝ) * h = -h := by
          push_cast; ring
        have hstep : (ySub (Int.negSucc n)).val = φk (Int.negSucc n + 1) (-h) := by
          cases n with
          | zero => rfl
          | succ m =>
            have hadd : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
            rw [hadd]
        simp only [gk, h1, h2, hφk0, hstep]
      exact ODE_solution_unique_of_mem_Ioo (v := fun _ ↦ X) (s := fun _ ↦ M)
        (fun _ _ ↦ hXLip) ht₀
        (fun t ht ↦ hgk_sol (Int.negSucc n) t (hsub_k ht))
        (fun t ht ↦ hgk_sol (Int.negSucc n + 1) t (hsub_k1 ht)) heq₀
  let γ : ℝ → α → ℝ := fun t ↦ gk ⌊t / h⌋ t
  have hγ_eq_gk : ∀ (k : ℤ) (t : ℝ),
      t ∈ Set.Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h) → γ t = gk k t := fun k t ht ↦ by
    have hfl : ⌊t / h⌋ = k := by
      rw [Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ hh_pos]; exact ht.1
      · rw [div_lt_iff₀ hh_pos]; exact ht.2
    simp only [γ, hfl]
  have hγ_eq_on_nbhd : ∀ (k : ℤ) (t : ℝ),
      t ∈ Set.Ioo (((k : ℝ) - 1) * h) (((k : ℝ) + 1) * h) → γ t = gk k t := fun k t ht ↦ by
    by_cases hge : (k : ℝ) * h ≤ t
    · exact hγ_eq_gk k t ⟨hge, ht.2⟩
    · have hlt : t < (k : ℝ) * h := not_le.mp hge
      have ht_prev : t ∈ Set.Ico (((k - 1 : ℤ) : ℝ) * h) ((((k - 1 : ℤ) : ℝ) + 1) * h) := by
        push_cast; constructor <;> linarith [ht.1]
      rw [hγ_eq_gk (k - 1) t ht_prev]
      have hov := hgk_overlap (k - 1) (show t ∈ Set.Ioo ((((k - 1 : ℤ) : ℝ) - 1) * h)
          ((((k - 1 : ℤ) : ℝ) + 2) * h) by push_cast; constructor <;> linarith [ht.1, ht.2])
      simpa [sub_add_cancel] using hov
  have hγ0 : γ 0 = z₀ := by
    rw [hγ_eq_gk 0 0 ⟨by simp, by simp [hh_pos]⟩]
    simp [gk, hφk0, ySub, yPos]
  have hγ_sol : ∀ t : ℝ, HasDerivAt γ (X (γ t)) t ∧ γ t ∈ M := fun t ↦ by
    let k := ⌊t / h⌋
    have hfl := Int.floor_le (t / h)
    have hlt := Int.lt_floor_add_one (t / h)
    have ht_nbhd : t ∈ Set.Ioo (((k : ℝ) - 1) * h) (((k : ℝ) + 1) * h) := by
      constructor
      · have : (k : ℝ) * h ≤ t := (le_div_iff₀ hh_pos).mp hfl
        linarith
      · exact (div_lt_iff₀ hh_pos).mp hlt
    have hev : γ =ᶠ[𝓝 t] gk k := by
      filter_upwards [isOpen_Ioo.mem_nhds ht_nbhd] with s hs
      exact hγ_eq_on_nbhd k s hs
    have hgk_t := hgk_sol k t ⟨by linarith [ht_nbhd.1], by linarith [ht_nbhd.2]⟩
    have hEq_t : γ t = gk k t := hγ_eq_on_nbhd k t ht_nbhd
    rw [hEq_t]
    exact ⟨hgk_t.1.congr_of_eventuallyEq hev, hgk_t.2⟩
  -- Step 4: Periodicity via compactness + flow-box coverage + ODE uniqueness.
  obtain ⟨w, hwM, ψ, hψ_mono, hψ_lim⟩ := hM.tendsto_subseq (fun n : ℕ ↦ (hγ_sol (n : ℝ)).2)
  obtain ⟨r, hr, ε, hε, φw, hφw0, hφwd, hφwcov⟩ := hflowbox w hwM
  have hev_ball : ∀ᶠ k in Filter.atTop, γ (ψ k : ℝ) ∈ Metric.ball w r :=
    hψ_lim (Metric.ball_mem_nhds w hr)
  rw [Filter.eventually_atTop] at hev_ball
  obtain ⟨k₁, hk₁⟩ := hev_ball
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * ε)
  let k₂ : ℕ := k₁ + m + 1
  have hk₁_lt : k₁ < k₂ := by omega
  have hball₁ : γ (ψ k₁ : ℝ) ∈ M ∩ Metric.ball w r := ⟨(hγ_sol _).2, hk₁ k₁ le_rfl⟩
  have hball₂ : γ (ψ k₂ : ℝ) ∈ M ∩ Metric.ball w r := ⟨(hγ_sol _).2, hk₁ k₂ hk₁_lt.le⟩
  obtain ⟨s₁, hs₁, hφs₁⟩ := hφwcov _ hball₁
  obtain ⟨s₂, hs₂, hφs₂⟩ := hφwcov _ hball₂
  have hshift_eq : Set.EqOn φw (fun t ↦ γ ((ψ k₁ : ℝ) - s₁ + t)) (Set.Ioo (-ε) ε) := by
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ ↦ X) (s := fun _ ↦ M)
      (fun _ _ ↦ hXLip) hs₁ hφwd (fun t _ ↦ ?_) (by simp [hφs₁])
    have hd := (hγ_sol ((ψ k₁ : ℝ) - s₁ + t)).1.scomp t
      (by simpa using (hasDerivAt_id t).const_add ((ψ k₁ : ℝ) - s₁))
    exact ⟨by simpa [Function.comp_def] using hd, (hγ_sol _).2⟩
  have hγ_hit : γ ((ψ k₁ : ℝ) - s₁ + s₂) = γ (ψ k₂ : ℝ) := (hshift_eq hs₂).symm.trans hφs₂
  let T : ℝ := (ψ k₂ : ℝ) - ((ψ k₁ : ℝ) - s₁ + s₂)
  have hT_pos : 0 < T := by
    have hψ_diff : k₂ - k₁ ≤ ψ k₂ - ψ k₁ := by
      have hstep : ∀ d : ℕ, ψ k₁ + d ≤ ψ (k₁ + d) := fun d ↦ by
        induction d with
        | zero => simp
        | succ d ih =>
          have hlt := hψ_mono (show k₁ + d < k₁ + (d + 1) by omega)
          omega
      have := hstep (k₂ - k₁)
      rw [Nat.add_sub_cancel' hk₁_lt.le] at this
      omega
    have hψ_real : (m : ℝ) < (ψ k₂ : ℝ) - (ψ k₁ : ℝ) := by
      have : m + 1 ≤ ψ k₂ - ψ k₁ := by omega
      have hle_ψ : ψ k₁ ≤ ψ k₂ := (hψ_mono hk₁_lt).le
      have hsub_cast : ((ψ k₂ - ψ k₁ : ℕ) : ℝ) = (ψ k₂ : ℝ) - (ψ k₁ : ℝ) := Nat.cast_sub hle_ψ
      have h1 : ((m + 1 : ℕ) : ℝ) ≤ (ψ k₂ : ℝ) - (ψ k₁ : ℝ) := by
        rw [← hsub_cast]; exact_mod_cast this
      push_cast at h1; linarith
    dsimp only [T]
    linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2, hm]
  have hγ_per_T : ∀ t : ℝ, γ (t + T) = γ t := by
    have huniq : (fun t ↦ γ (t + T)) = γ :=
      ODE_solution_unique_univ (v := fun _ ↦ X) (s := fun _ ↦ M) (t₀ := (ψ k₁ : ℝ) - s₁ + s₂)
        (fun _ ↦ hXLip)
        (fun t ↦ ⟨by
          simpa [Function.comp_def] using
            (hγ_sol (t + T)).1.scomp t ((hasDerivAt_id t).add_const T), (hγ_sol _).2⟩)
        hγ_sol (by
          have hsum : ((ψ k₁ : ℝ) - s₁ + s₂) + T = (ψ k₂ : ℝ) := by dsimp only [T]; ring
          rw [hsum, hγ_hit])
    exact fun t ↦ congr_fun huniq t
  -- Step 5: Minimal positive period `T₀ > 0` and injectivity on `[0, T₀)`.
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : α, X z₀ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hX_ne z₀ hz₀ (funext hall)
  have hj₀_deriv : HasDerivAt (fun t ↦ γ t j₀ - z₀ j₀) (X z₀ j₀) 0 := by
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) j₀).hasFDerivAt
      |>.comp_hasDerivAt 0 (hγ_sol 0).1
    simpa [hγ0] using h1.sub_const (z₀ j₀)
  have hlim0 := hj₀_deriv.tendsto_slope_zero
  have hopen0 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ * (γ t j₀ - z₀ j₀) ≠ 0 := by
    have hne : {y : ℝ | y ≠ 0} ∈ 𝓝 (X z₀ j₀) := isOpen_ne.mem_nhds hj₀
    filter_upwards [hlim0 hne] with t ht
    simpa [slope_def_field, hγ0, div_eq_inv_mul] using ht
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hopen0
  obtain ⟨η, hη_pos, hη_ball⟩ := hopen0
  let S : Set ℝ := {t : ℝ | 0 < t ∧ γ t = z₀}
  have hS_ne : S.Nonempty := ⟨T, hT_pos, by simpa [hγ0] using hγ_per_T 0⟩
  have hS_lb : ∀ t ∈ S, η ≤ t := fun t ⟨ht_pos, hγt⟩ ↦ by
    by_contra hlt
    push Not at hlt
    have hdist : dist t 0 < η := by rwa [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    have hne0 := hη_ball hdist (ne_of_gt ht_pos)
    simp [hγt] at hne0
  have hS_eq : S = Set.Ici η ∩ {t : ℝ | γ t = z₀} := by
    ext t
    simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici]
    exact ⟨fun h ↦ ⟨hS_lb t h, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨lt_of_lt_of_le hη_pos h1, h2⟩⟩
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ_sol t).1.continuousAt
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact isClosed_Ici.inter (isClosed_eq hγ_cont continuous_const)
  have hS_bdd : BddBelow S := ⟨η, hS_lb⟩
  let T₀ : ℝ := sInf S
  have hT₀_mem : T₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hT₀_pos : 0 < T₀ := hT₀_mem.1
  have hγ_per_T₀ : ∀ t : ℝ, γ (t + T₀) = γ t := by
    have huniq : (fun t ↦ γ (t + T₀)) = γ :=
      ODE_solution_unique_univ (v := fun _ ↦ X) (s := fun _ ↦ M) (t₀ := 0)
        (fun _ ↦ hXLip)
        (fun t ↦ ⟨by
          simpa [Function.comp_def] using
            (hγ_sol (t + T₀)).1.scomp t ((hasDerivAt_id t).add_const T₀), (hγ_sol _).2⟩)
        hγ_sol (by simpa [hγ0] using hT₀_mem.2)
    exact fun t ↦ congr_fun huniq t
  have hγ_inj : Set.InjOn γ (Set.Ico 0 T₀) := by
    intro t₁ ht₁ t₂ ht₂ heq
    by_contra hne
    wlog hlt : t₁ < t₂ generalizing t₁ t₂
    · exact this ht₂ ht₁ heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have huniq : (fun t ↦ γ (t + (t₂ - t₁))) = γ :=
      ODE_solution_unique_univ (v := fun _ ↦ X) (s := fun _ ↦ M) (t₀ := t₁)
        (fun _ ↦ hXLip)
        (fun t ↦ ⟨by
          simpa [Function.comp_def] using
            (hγ_sol (t + (t₂ - t₁))).1.scomp t ((hasDerivAt_id t).add_const (t₂ - t₁)),
          (hγ_sol _).2⟩)
        hγ_sol (by simpa [add_sub_cancel] using heq.symm)
    have hmem : t₂ - t₁ ∈ S :=
      ⟨sub_pos.mpr hlt, by simpa [hγ0] using congr_fun huniq 0⟩
    have hle : T₀ ≤ t₂ - t₁ := csInf_le hS_bdd hmem
    linarith [ht₁.1, ht₂.2]
  exact ⟨γ, T₀, K, hXLip, hT₀_pos, hγ0, fun t ↦ (hγ_sol t).2, fun t ↦ (hγ_sol t).1,
    hγ_per_T₀, hγ_inj⟩

end PeriodicFlow

end EuclideanGeometry
