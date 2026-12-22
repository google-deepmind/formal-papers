module

public import PaperLib.Probability.SpinGlassConformalKPZ.GeometricBurke

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Shifted-Geometric Directed Last-Passage Percolation and Upper-Tail Large Deviations

Upper-tail large deviation theory for directed last-passage percolation on $\mathbb{N}_{\ge 1}^2$
with independent identically distributed shifted-geometric vertex weights
$W_{m, n} \sim \mathrm{Geom}(1 - \varepsilon) + 1$, establishing subgrid superadditivity, existence
and strict positivity of the upper-tail large deviation rate above the Johansson–Seppäläinen shape
function, specialization on the Kolmogorov infinite product space, and vanishing of the rate below
the deterministic path-length threshold (Seppäläinen, *Markov Process. Related Fields* 4 (1998),
1–26; Johansson, *Comm. Math. Phys.* 209 (2000), no. 2, 437–476).

## Main declarations

- Subgrid superadditivity: `directedLastPassageTime_add_shift_le` (re-exporting coordinate
  monotonicity `directedLastPassageTime_mono` from `TASEPCornerGrowth`).
- Upper-tail large deviation rate & convergence: `geometricLPPRate`, `geometricLPPRate_pos`,
  `tendsto_neg_log_prob_finGridGeometricWeights_ge_shape_add`,
  `IsIIDGeometricLPPWeights.tendsto_neg_log_prob_ge_shape_add`.
- Product-space specialization & sub-threshold vanishing:
  `exists_intendedDomain_geometricLPP_ldp`, `geometricLPPRate_eq_zero_of_add_lt`.

## References

* Kai-Chun Chen, I-Hsiang Wang, *On the Information Velocity over a Tandem of Erasure Channels*,
  arXiv:2604.13588 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Disjoint-Subgrid Superadditivity and Shifted Fekete Convergence -/

/-- Superadditivity of `directedLastPassageTime` across two disjoint diagonally shifted subgrids
for arbitrary nonnegative vertex weights $W \ge 0$ on $\mathbb{N}_{\ge 1}^2$. -/
theorem directedLastPassageTime_add_shift_le {W : ℕ → ℕ → ℝ}
    (hW : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → 0 ≤ W m n)
    {M₁ N₁ M₂ N₂ : ℕ} (hM₁ : 1 ≤ M₁) (hN₁ : 1 ≤ N₁) (hM₂ : 1 ≤ M₂) (hN₂ : 1 ≤ N₂) :
    directedLastPassageTime W M₁ N₁ +
      directedLastPassageTime (fun m n ↦ W (M₁ + m) (N₁ + n)) M₂ N₂ ≤
      directedLastPassageTime W (M₁ + M₂) (N₁ + N₂) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM₂
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN₂
  clear hM₂ hN₂
  induction m generalizing n with
  | zero =>
      induction n with
      | zero =>
          simp only [Nat.zero_add, directedLastPassageTime_one_one]
          rw [directedLastPassageTime_eq_max_add hW (M := M₁ + 1) (N := N₁ + 1)
              (by omega) (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel]
          linarith [directedLastPassageTime_mono hW le_rfl (Nat.le_succ N₁) (M₁ := M₁),
            le_max_left (directedLastPassageTime W M₁ (N₁ + 1))
              (directedLastPassageTime W (M₁ + 1) N₁)]
      | succ n ihn =>
          simp only [Nat.zero_add, directedLastPassageTime_one_succ]
          have hstep := directedLastPassageTime_eq_max_add hW
            (M := M₁ + 1) (N := N₁ + (n + 2)) (by omega) (by omega)
          rw [show M₁ + 1 - 1 = M₁ by omega, show N₁ + (n + 2) - 1 = N₁ + (n + 1) by omega] at hstep
          linarith [ihn, le_max_right (directedLastPassageTime W M₁ (N₁ + (n + 2)))
            (directedLastPassageTime W (M₁ + 1) (N₁ + (n + 1)))]
  | succ m ihm =>
      induction n with
      | zero =>
          simp only [Nat.zero_add, directedLastPassageTime_succ_one]
          have hstep := directedLastPassageTime_eq_max_add hW
            (M := M₁ + (m + 2)) (N := N₁ + 1) (by omega) (by omega)
          rw [show M₁ + (m + 2) - 1 = M₁ + (m + 1) by omega, show N₁ + 1 - 1 = N₁ by omega] at hstep
          linarith [ihm 0, le_max_left (directedLastPassageTime W (M₁ + (m + 1)) (N₁ + 1))
            (directedLastPassageTime W (M₁ + (m + 2)) N₁)]
      | succ n ihn =>
          simp only [directedLastPassageTime_succ_succ]
          have hstep := directedLastPassageTime_eq_max_add hW
            (M := M₁ + (m + 2)) (N := N₁ + (n + 2)) (by omega) (by omega)
          rw [show M₁ + (m + 2) - 1 = M₁ + (m + 1) by omega,
            show N₁ + (n + 2) - 1 = N₁ + (n + 1) by omega] at hstep
          have hmax : directedLastPassageTime W M₁ N₁ +
              max (directedLastPassageTime (fun i j ↦ W (M₁ + i) (N₁ + j)) (m + 1) (n + 2))
                (directedLastPassageTime (fun i j ↦ W (M₁ + i) (N₁ + j)) (m + 2) (n + 1)) ≤
              max (directedLastPassageTime W (M₁ + (m + 1)) (N₁ + (n + 2)))
                (directedLastPassageTime W (M₁ + (m + 2)) (N₁ + (n + 1))) := by
            rw [add_max]; exact max_le_max (ihm (n + 1)) ihn
          linarith

private lemma shifted_fekete_tendsto {a : ℕ → ℝ} {K₀ : ℕ} {c₀ C₁ : ℝ} (hc₀ : 0 < c₀)
    (hsub : ∀ k₁ k₂ : ℕ, K₀ ≤ k₁ → K₀ ≤ k₂ → a (k₁ + k₂) ≤ a k₁ + a k₂)
    (hlo : ∀ k : ℕ, K₀ ≤ k → c₀ ≤ a k / (k : ℝ))
    (hhi : ∀ k : ℕ, K₀ ≤ k → a k / (k : ℝ) ≤ C₁) :
    0 < Filter.liminf (fun k : ℕ ↦ a k / (k : ℝ)) Filter.atTop ∧
      Filter.Tendsto (fun k : ℕ ↦ a k / (k : ℝ)) Filter.atTop
        (nhds (Filter.liminf (fun k : ℕ ↦ a k / (k : ℝ)) Filter.atTop)) := by
  let u : ℕ → ℝ := fun k ↦ a k / (k : ℝ)
  let S : Set ℝ := {x : ℝ | ∀ᶠ k in atTop, x ≤ u k}
  have hL_eq : Filter.liminf u atTop = sSup S := liminf_eq
  have hc₀_mem : c₀ ∈ S := eventually_atTop.mpr ⟨K₀, hlo⟩
  have hS_ne : S.Nonempty := ⟨c₀, hc₀_mem⟩
  have hS_bdd : BddAbove S := by
    refine ⟨C₁, fun x hx ↦ ?_⟩
    obtain ⟨k, hk1, hk2⟩ := (hx.and (eventually_atTop.mpr ⟨K₀, hhi⟩)).exists
    exact hk1.trans hk2
  refine ⟨by rw [hL_eq]; exact hc₀.trans_le (le_csSup hS_bdd hc₀_mem), ?_⟩
  rw [hL_eq, tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨x, hxS, hbx⟩ := exists_lt_of_lt_csSup hS_ne hb
    exact hxS.mono fun k hk ↦ hbx.trans_le hk
  · let η : ℝ := (b - sSup S) / 2
    have hη : 0 < η := by dsimp [η]; linarith
    have hnot_mem : ¬ (∀ᶠ k in atTop, sSup S + η ≤ u k) :=
      fun hmem ↦ by linarith [le_csSup hS_bdd hmem]
    simp only [eventually_atTop, not_exists, not_forall, not_le] at hnot_mem
    obtain ⟨m, hm_ge, hm_lt⟩ := hnot_mem (max 1 K₀)
    have hm1 : 1 ≤ m := (le_max_left 1 K₀).trans hm_ge
    have hmK : K₀ ≤ m := (le_max_right 1 K₀).trans hm_ge
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have ham_pos : 0 ≤ a m := by
      have h1 := (le_div_iff₀ hm_pos).mp (hlo m hmK); nlinarith
    let B : ℝ := ∑ r ∈ Finset.Ico m (2 * m), |a r|
    have hq_ind : ∀ (q : ℕ) {r : ℕ}, K₀ ≤ r → 1 ≤ q → a (q * m + r) ≤ (q : ℝ) * a m + a r := by
      intro q; induction q with
      | zero => intro _ _ hq; omega
      | succ q ih =>
          intro r hr _
          rcases Nat.eq_zero_or_pos q with rfl | hq_pos
          · simpa using hsub m r hmK hr
          · rw [show (q + 1) * m + r = m + (q * m + r) by ring]
            have hstep := hsub m (q * m + r) hmK (by omega)
            have hprev := ih hr hq_pos
            push_cast; linarith
    obtain ⟨N_cut, hN_cut⟩ := exists_nat_gt (B / η)
    rw [eventually_atTop]
    refine ⟨max (2 * m) (max 1 N_cut), fun n hn ↦ ?_⟩
    have hn2m : 2 * m ≤ n := (le_max_left _ _).trans hn
    have hn1 : 1 ≤ n := (le_max_left 1 N_cut).trans ((le_max_right _ _).trans hn)
    have hnN : N_cut ≤ n := (le_max_right 1 N_cut).trans ((le_max_right _ _).trans hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    let q : ℕ := (n - m) / m
    let r : ℕ := m + (n - m) % m
    have hq1 : 1 ≤ q := Nat.div_pos (by omega) hm1
    have hr_mem : r ∈ Finset.Ico m (2 * m) := by
      rw [Finset.mem_Ico]; have := Nat.mod_lt (n - m) hm1; omega
    have hrK : K₀ ≤ r := hmK.trans (Finset.mem_Ico.mp hr_mem).1
    have hdecomp : q * m + r = n := by
      dsimp [q, r]; have := Nat.div_add_mod' (n - m) m; omega
    have har_le : a r ≤ B := (le_abs_self (a r)).trans
      (Finset.single_le_sum (f := fun x ↦ |a x|) (fun _ _ ↦ abs_nonneg _) hr_mem)
    have hq_le_div : (q : ℝ) ≤ (n : ℝ) / (m : ℝ) :=
      (le_div_iff₀ hm_pos).mpr (by exact_mod_cast (by omega : q * m ≤ n))
    have han_le : a n ≤ ((n : ℝ) / (m : ℝ)) * a m + B := by
      have h1 := hq_ind q hrK hq1; rw [hdecomp] at h1
      linarith [mul_le_mul_of_nonneg_right hq_le_div ham_pos]
    have hun_le : u n ≤ u m + B / (n : ℝ) := by
      dsimp [u]; rw [div_le_iff₀ hn_pos]
      calc a n ≤ ((n : ℝ) / (m : ℝ)) * a m + B := han_le
        _ = (a m / (m : ℝ) + B / (n : ℝ)) * (n : ℝ) := by field_simp [hm_pos.ne', hn_pos.ne']
    have hBn_lt : B / (n : ℝ) < η := by
      have hlt : B / η < (n : ℝ) := hN_cut.trans_le (Nat.cast_le.mpr hnN)
      exact (div_lt_iff₀ hn_pos).mpr (((div_lt_iff₀ hη).mp hlt).trans_eq (mul_comm (n : ℝ) η))
    dsimp [u, η] at hun_le hBn_lt hm_lt ⊢; linarith

/-! ### 2. Upper-Tail Large Deviation Rate and Convergence -/

/-- Exact asymptotic upper-tail large deviation rate
$I(\varepsilon, \gamma, \delta) = \lim_{k \to \infty} -\frac{1}{k}\log\mathbb{P}\bigl(
L(\lfloor \gamma k \rfloor, k) \ge k(\mu(\varepsilon, \gamma) + \delta)\bigr)$
for shifted-geometric directed last-passage percolation when $\varepsilon \in (0, 1)$, and $0$
outside $(0, 1)$. -/
noncomputable def geometricLPPRate (ε γ δ : ℝ) : ℝ :=
  if hε : 0 < ε ∧ ε < 1 then
    let p : unitInterval := ⟨1 - ε, by linarith [hε.2], by linarith [hε.1]⟩
    Filter.liminf (fun k : ℕ ↦ -(1 / (k : ℝ)) * Real.log
      ((Measure.pi fun _ : Fin (Nat.floor (γ * (k : ℝ))) × Fin k ↦ geometricMeasure p).real
        {g | (k : ℝ) * (geometricLPPShape ε γ + δ) ≤
          directedLastPassageTime (finGridGeometricWeights g) (Nat.floor (γ * (k : ℝ))) k}))
      Filter.atTop
  else 0

lemma geometricLPPRate_def (ε γ δ : ℝ) :
    geometricLPPRate ε γ δ =
      if hε : 0 < ε ∧ ε < 1 then
        let p : unitInterval := ⟨1 - ε, by linarith [hε.2], by linarith [hε.1]⟩
        Filter.liminf (fun k : ℕ ↦ -(1 / (k : ℝ)) * Real.log
          ((Measure.pi fun _ : Fin (Nat.floor (γ * (k : ℝ))) × Fin k ↦ geometricMeasure p).real
            {g | (k : ℝ) * (geometricLPPShape ε γ + δ) ≤
              directedLastPassageTime (finGridGeometricWeights g) (Nat.floor (γ * (k : ℝ))) k}))
          Filter.atTop
      else 0 := by rfl

/-- Finite-grid upper-tail large deviation convergence and strict rate positivity for
shifted-geometric directed last-passage percolation on `Fin ⌊γ * k⌋₊ × Fin k → ℕ`. -/
theorem tendsto_neg_log_prob_finGridGeometricWeights_ge_shape_add
    {ε γ δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hγ : 0 < γ) (hδ : 0 < δ) :
    0 < geometricLPPRate ε γ δ ∧
      Filter.Tendsto
        (fun k : ℕ ↦ -(1 / (k : ℝ)) * Real.log
          ((Measure.pi fun _ : Fin (Nat.floor (γ * (k : ℝ))) × Fin k ↦
              geometricMeasure ⟨1 - ε, by linarith, by linarith⟩).real
            {g | (k : ℝ) * (geometricLPPShape ε γ + δ) ≤
              directedLastPassageTime (finGridGeometricWeights g)
                (Nat.floor (γ * (k : ℝ))) k}))
        Filter.atTop (nhds (geometricLPPRate ε γ δ)) := by
  let p : unitInterval := ⟨1 - ε, by linarith, by linarith⟩
  have hp : p ≠ 0 := by intro h; have := congrArg Subtype.val h; dsimp [p] at this; linarith
  let μ₀ := Measure.infinitePi fun _ : ℕ × ℕ ↦ geometricMeasure p
  have hW₀ := isIIDGeometricLPPWeights_infinitePi p
  let s : ℝ := geometricLPPShape ε γ + δ
  have hs_pos : 0 < s := add_pos (geometricLPPShape_pos hε0.le hε1 hγ.le) hδ
  let P_grid : ℕ → ℝ := fun k ↦
    (Measure.pi fun _ : Fin (Nat.floor (γ * (k : ℝ))) × Fin k ↦ geometricMeasure p).real
      {g | (k : ℝ) * s ≤
        directedLastPassageTime (finGridGeometricWeights g) (Nat.floor (γ * (k : ℝ))) k}
  have hP_eq : ∀ k : ℕ, P_grid k =
      μ₀.real {ω | (k : ℝ) * s ≤
        directedLastPassageTime (canonicalGeometricLPPWeights ω) (Nat.floor (γ * (k : ℝ))) k} :=
    fun k ↦ (hW₀.measureReal_directedLastPassageTime_mem
      (Nat.floor (γ * (k : ℝ))) k (S := Set.Ici ((k : ℝ) * s)) measurableSet_Ici).symm
  obtain ⟨c₀, hc₀, hexp_ub⟩ :=
    exists_exp_upper_bound_prob_finGridGeometricWeights_ge_shape_add hε0 hε1 hγ hδ
  let K₀ : ℕ := max 1 (Nat.ceil (1 / γ))
  have hM_ge_one : ∀ {k : ℕ}, K₀ ≤ k → 1 ≤ Nat.floor (γ * (k : ℝ)) := fun {k} hk ↦ by
    have h1 : 1 / γ ≤ (k : ℝ) :=
      (Nat.le_ceil (1 / γ)).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans hk))
    have h2 : ((1 : ℕ) : ℝ) ≤ γ * (k : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 hγ.le
      rwa [mul_one_div_cancel hγ.ne', ← Nat.cast_one] at this
    exact Nat.le_floor h2
  have hP_pos_lb : ∀ {k : ℕ}, K₀ ≤ k →
      ε ^ Nat.ceil ((k : ℝ) * s) * (1 - ε) ≤ P_grid k := fun {k} hk ↦ by
    rw [hP_eq k]
    have hk1 : 1 ≤ k := (le_max_left 1 _).trans hk
    have hM1 : 1 ≤ Nat.floor (γ * (k : ℝ)) := hM_ge_one hk
    let n₀ : ℕ := Nat.ceil ((k : ℝ) * s)
    have hsub_ev : {ω : ℕ × ℕ → ℕ | ω (0, 0) = n₀} ⊆
        {ω | (k : ℝ) * s ≤ directedLastPassageTime (canonicalGeometricLPPWeights ω)
          (Nat.floor (γ * (k : ℝ))) k} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hmono := directedLastPassageTime_mono
        (fun m n _ _ ↦ canonicalGeometricLPPWeights_nonneg ω m n) hM1 hk1
      rw [directedLastPassageTime_one_one,
        canonicalGeometricLPPWeights_of_ge_one ω le_rfl le_rfl] at hmono
      simp only [Nat.sub_self, hω] at hmono
      linarith [Nat.le_ceil ((k : ℝ) * s)]
    have heval_mp := measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ ↦ geometricMeasure p) (0, 0)
    have hsing : μ₀.real {ω : ℕ × ℕ → ℕ | ω (0, 0) = n₀} = ε ^ n₀ * (1 - ε) := by
      have hpre : {ω : ℕ × ℕ → ℕ | ω (0, 0) = n₀} =
          (fun ω : ℕ × ℕ → ℕ ↦ ω (0, 0)) ⁻¹' ({n₀} : Set ℕ) := rfl
      rw [Measure.real, hpre,
        heval_mp.measure_preimage (MeasurableSet.singleton n₀).nullMeasurableSet,
        ← Measure.real, geometricMeasure_real_singleton hp n₀]
      dsimp [p]; ring
    rw [← hsing]; exact measureReal_mono hsub_ev
  let a : ℕ → ℝ := fun k ↦ -Real.log (P_grid k)
  have hP_pos : ∀ {k : ℕ}, K₀ ≤ k → 0 < P_grid k := fun hk ↦
    lt_of_lt_of_le (mul_pos (pow_pos hε0 _) (by linarith)) (hP_pos_lb hk)
  have hlo : ∀ k : ℕ, K₀ ≤ k → c₀ ≤ a k / (k : ℝ) := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr ((le_max_left 1 _).trans hk)
    have hlog := Real.log_le_log (hP_pos hk) (hexp_ub k)
    rw [Real.log_exp] at hlog; dsimp [a]; rw [le_div_iff₀ hk_pos]; linarith
  let C₁ : ℝ := (s + 1) * (-Real.log ε) + (-Real.log (1 - ε))
  have hhi : ∀ k : ℕ, K₀ ≤ k → a k / (k : ℝ) ≤ C₁ := fun k hk ↦ by
    have hk1 : 1 ≤ k := (le_max_left 1 _).trans hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    let n₀ : ℕ := Nat.ceil ((k : ℝ) * s)
    have hlog := Real.log_le_log (mul_pos (pow_pos hε0 n₀) (by linarith)) (hP_pos_lb hk)
    rw [Real.log_mul (pow_pos hε0 _).ne' (by linarith), Real.log_pow] at hlog
    have hn₀_le : (n₀ : ℝ) ≤ (k : ℝ) * (s + 1) := by
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (k : ℝ) * s), hk_ge1]
    have hlogε_nonpos : 0 ≤ -Real.log ε := neg_nonneg.mpr (Real.log_nonpos hε0.le hε1.le)
    have hlog1ε_nonpos : 0 ≤ -Real.log (1 - ε) :=
      neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
    dsimp [a, C₁]; rw [div_le_iff₀ hk_pos]
    linarith [mul_le_mul_of_nonneg_right hn₀_le hlogε_nonpos,
      le_mul_of_one_le_left hlog1ε_nonpos hk_ge1]
  have hsub : ∀ k₁ k₂ : ℕ, K₀ ≤ k₁ → K₀ ≤ k₂ → a (k₁ + k₂) ≤ a k₁ + a k₂ := by
    intro k₁ k₂ hk₁ hk₂
    have hk₁_1 : 1 ≤ k₁ := (le_max_left 1 _).trans hk₁
    have hk₂_1 : 1 ≤ k₂ := (le_max_left 1 _).trans hk₂
    let M₁ : ℕ := Nat.floor (γ * (k₁ : ℝ))
    let M₂ : ℕ := Nat.floor (γ * (k₂ : ℝ))
    let M₁₂ : ℕ := Nat.floor (γ * ((k₁ + k₂ : ℕ) : ℝ))
    have hM₁_1 : 1 ≤ M₁ := hM_ge_one hk₁
    have hM₂_1 : 1 ≤ M₂ := hM_ge_one hk₂
    have hM_sum : M₁ + M₂ ≤ M₁₂ := by
      apply Nat.le_floor; push_cast
      linarith [Nat.floor_le (by positivity : 0 ≤ γ * (k₁ : ℝ)),
        Nat.floor_le (by positivity : 0 ≤ γ * (k₂ : ℝ))]
    let S₁ : Set (ℕ × ℕ) := {q | q.1 < M₁ ∧ q.2 < k₁}
    let S₂ : Set (ℕ × ℕ) := {q | M₁ ≤ q.1 ∧ q.1 < M₁ + M₂ ∧ k₁ ≤ q.2 ∧ q.2 < k₁ + k₂}
    have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ hq1 hq2 ↦ not_le.mpr hq1.1 hq2.1
    let L₁ : (ℕ × ℕ → ℕ) → ℝ := fun ω ↦
      directedLastPassageTime (canonicalGeometricLPPWeights ω) M₁ k₁
    let L₂ : (ℕ × ℕ → ℕ) → ℝ := fun ω ↦
      directedLastPassageTime (fun m n ↦ canonicalGeometricLPPWeights ω (M₁ + m) (k₁ + n)) M₂ k₂
    let f₁ : (S₁ → ℕ) → ℝ := fun z ↦ directedLastPassageTime (fun m n ↦
      if h : 1 ≤ m ∧ m ≤ M₁ ∧ 1 ≤ n ∧ n ≤ k₁ then
        (z ⟨(m - 1, n - 1), by dsimp [S₁]; omega⟩ : ℝ) + 1 else 0) M₁ k₁
    let f₂ : (S₂ → ℕ) → ℝ := fun z ↦ directedLastPassageTime (fun m n ↦
      if h : 1 ≤ m ∧ m ≤ M₂ ∧ 1 ≤ n ∧ n ≤ k₂ then
        (z ⟨(M₁ + m - 1, k₁ + n - 1), by dsimp [S₂]; omega⟩ : ℝ) + 1 else 0) M₂ k₂
    have hm_shift : Measurable (fun r : ℕ ↦ (r : ℝ) + 1) := Measurable.of_discrete
    have hf₁_meas : Measurable f₁ := by
      refine measurable_directedLastPassageTime (fun m n _ _ ↦ ?_) M₁ k₁
      by_cases h : 1 ≤ m ∧ m ≤ M₁ ∧ 1 ≤ n ∧ n ≤ k₁
      · simp only [h]; exact hm_shift.comp (measurable_pi_apply _)
      · simp only [h]; exact measurable_const
    have hf₂_meas : Measurable f₂ := by
      refine measurable_directedLastPassageTime (fun m n _ _ ↦ ?_) M₂ k₂
      by_cases h : 1 ≤ m ∧ m ≤ M₂ ∧ 1 ≤ n ∧ n ≤ k₂
      · simp only [h]; exact hm_shift.comp (measurable_pi_apply _)
      · simp only [h]; exact measurable_const
    have hL₁_eq : L₁ = f₁ ∘ S₁.domRestrict := by
      ext ω; refine directedLastPassageTime_congr_box M₁ k₁ fun m n hm1 hmM hn1 hnk ↦ ?_
      have hcond : 1 ≤ m ∧ m ≤ M₁ ∧ 1 ≤ n ∧ n ≤ k₁ := ⟨hm1, hmM, hn1, hnk⟩
      simp [hm1, hn1, hcond, Set.domRestrict]
    have hL₂_eq : L₂ = f₂ ∘ S₂.domRestrict := by
      ext ω; refine directedLastPassageTime_congr_box M₂ k₂ fun m n hm1 hmM hn1 hnk ↦ ?_
      have hcond : 1 ≤ m ∧ m ≤ M₂ ∧ 1 ≤ n ∧ n ≤ k₂ := ⟨hm1, hmM, hn1, hnk⟩
      have hm_sh : 1 ≤ M₁ + m := by omega
      have hn_sh : 1 ≤ k₁ + n := by omega
      simp [hm_sh, hn_sh, hcond, Set.domRestrict]
    have hind : IndepFun L₁ L₂ μ₀ := by
      rw [hL₁_eq, hL₂_eq]
      exact (TauCeti.Probability.indepFun_domRestrict_infinitePi
        (fun _ : ℕ × ℕ ↦ geometricMeasure p) hdisj).comp hf₁_meas hf₂_meas
    have hL₂_prob : μ₀.real {ω | (k₂ : ℝ) * s ≤ L₂ ω} = P_grid k₂ := by
      rw [hP_eq k₂]
      let sh : ℕ × ℕ → ℕ × ℕ := fun q ↦ (M₁ + q.1, k₁ + q.2)
      have hsh_inj : Function.Injective sh := fun ⟨_, _⟩ ⟨_, _⟩ hq ↦ by
        simp only [sh, Prod.mk.injEq] at hq; exact Prod.ext (by omega) (by omega)
      let Φ : (ℕ × ℕ → ℕ) → (ℕ × ℕ → ℕ) := fun ω q ↦ ω (sh q)
      have hΦ_meas : Measurable Φ := Measurable.of_eval fun q ↦ measurable_pi_apply (sh q)
      have hΦ_map : μ₀.map Φ = μ₀ := Measure.map_infinitePi_infinitePi_of_inj hsh_inj
      have hL₂_comp : ∀ ω, L₂ ω =
          directedLastPassageTime (canonicalGeometricLPPWeights (Φ ω)) M₂ k₂ := fun ω ↦ by
        refine directedLastPassageTime_congr_box M₂ k₂ fun m n hm1 _ hn1 _ ↦ ?_
        have hm_sh : 1 ≤ M₁ + m := by omega
        have hn_sh : 1 ≤ k₁ + n := by omega
        simp only [canonicalGeometricLPPWeights_of_ge_one, hm1, hn1, hm_sh, hn_sh, Φ, sh]
        rw [show M₁ + m - 1 = M₁ + (m - 1) by omega, show k₁ + n - 1 = k₁ + (n - 1) by omega]
      have hE_meas : MeasurableSet
          {ω : ℕ × ℕ → ℕ | (k₂ : ℝ) * s ≤
            directedLastPassageTime (canonicalGeometricLPPWeights ω) M₂ k₂} :=
        measurableSet_le measurable_const (measurable_directedLastPassageTime
          (fun m n _ _ ↦ measurable_canonicalGeometricLPPWeights m n) M₂ k₂)
      have hpre : {ω | (k₂ : ℝ) * s ≤ L₂ ω} =
          Φ ⁻¹' {ω | (k₂ : ℝ) * s ≤
            directedLastPassageTime (canonicalGeometricLPPWeights ω) M₂ k₂} := by
        ext ω; simp [hL₂_comp ω]
      rw [Measure.real, hpre, ← Measure.map_apply hΦ_meas hE_meas, hΦ_map, ← Measure.real]
    have hsuper_prob : P_grid k₁ * P_grid k₂ ≤ P_grid (k₁ + k₂) := by
      rw [hP_eq k₁, ← hL₂_prob, hP_eq (k₁ + k₂)]
      have hinter_sub :
          ({ω | (k₁ : ℝ) * s ≤ L₁ ω} ∩ {ω | (k₂ : ℝ) * s ≤ L₂ ω}) ⊆
            {ω | ((k₁ + k₂ : ℕ) : ℝ) * s ≤
              directedLastPassageTime (canonicalGeometricLPPWeights ω) M₁₂ (k₁ + k₂)} := by
        rintro ω ⟨h1, h2⟩; simp only [Set.mem_ofPred_eq] at h1 h2 ⊢
        have hcat := directedLastPassageTime_add_shift_le
          (fun m n _ _ ↦ canonicalGeometricLPPWeights_nonneg ω m n) hM₁_1 hk₁_1 hM₂_1 hk₂_1
        have hmono := directedLastPassageTime_mono
          (fun m n _ _ ↦ canonicalGeometricLPPWeights_nonneg ω m n) (N₁ := k₁ + k₂) hM_sum le_rfl
        push_cast; linarith
      have hinter_eq : μ₀.real ({ω | (k₁ : ℝ) * s ≤ L₁ ω} ∩ {ω | (k₂ : ℝ) * s ≤ L₂ ω}) =
          μ₀.real {ω | (k₁ : ℝ) * s ≤ L₁ ω} * μ₀.real {ω | (k₂ : ℝ) * s ≤ L₂ ω} := by
        have hind_ev := indepFun_iff_measure_inter_preimage_eq_mul.mp hind
          (Set.Ici ((k₁ : ℝ) * s)) (Set.Ici ((k₂ : ℝ) * s)) measurableSet_Ici measurableSet_Ici
        simp only [Measure.real]
        change (μ₀ (L₁ ⁻¹' Set.Ici ((k₁ : ℝ) * s) ∩ L₂ ⁻¹' Set.Ici ((k₂ : ℝ) * s))).toReal = _
        rw [hind_ev, ENNReal.toReal_mul]; rfl
      rw [← hinter_eq]; exact measureReal_mono hinter_sub
    have hlog := Real.log_le_log (mul_pos (hP_pos hk₁) (hP_pos hk₂)) hsuper_prob
    rw [Real.log_mul (hP_pos hk₁).ne' (hP_pos hk₂).ne'] at hlog
    dsimp [a]; linarith
  have hfekete := shifted_fekete_tendsto hc₀ hsub hlo hhi
  have hfun_eq : (fun k : ℕ ↦ a k / (k : ℝ)) =
      fun k : ℕ ↦ -(1 / (k : ℝ)) * Real.log (P_grid k) := by ext k; dsimp [a]; ring
  rw [hfun_eq] at hfekete
  have hrate_eq : geometricLPPRate ε γ δ =
      Filter.liminf (fun k : ℕ ↦ -(1 / (k : ℝ)) * Real.log (P_grid k)) Filter.atTop := by
    simp only [geometricLPPRate_def, hε0, hε1, and_self, ↓reduceDIte]; rfl
  rwa [← hrate_eq] at hfekete

/-- Strict positivity of `geometricLPPRate ε γ δ` for all $\varepsilon \in (0, 1)$, $\gamma > 0$,
and $\delta > 0$. -/
theorem geometricLPPRate_pos {ε γ δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hγ : 0 < γ) (hδ : 0 < δ) :
    0 < geometricLPPRate ε γ δ :=
  (tendsto_neg_log_prob_finGridGeometricWeights_ge_shape_add hε0 hε1 hγ hδ).1

/-- Upper-tail large deviation rate convergence and strict positivity for any probability space
$(\Omega, \mu)$ carrying an array $W$ satisfying `IsIIDGeometricLPPWeights` with failure parameter
$\varepsilon \in (0, 1)$, aspect ratio $\gamma > 0$, and excess $\delta > 0$. -/
theorem IsIIDGeometricLPPWeights.tendsto_neg_log_prob_ge_shape_add
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : Ω → ℕ → ℕ → ℝ}
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hW : IsIIDGeometricLPPWeights μ ⟨1 - ε, by linarith, by linarith⟩ W)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    0 < geometricLPPRate ε γ δ ∧
    Filter.Tendsto
      (fun k : ℕ ↦
        -(1 / (k : ℝ)) * Real.log
          (μ.real {ω | (k : ℝ) * (geometricLPPShape ε γ + δ) ≤
            directedLastPassageTime (W ω) (Nat.floor (γ * (k : ℝ))) k}))
      Filter.atTop (nhds (geometricLPPRate ε γ δ)) := by
  obtain ⟨hpos, htend⟩ := tendsto_neg_log_prob_finGridGeometricWeights_ge_shape_add hε0 hε1 hγ hδ
  refine ⟨hpos, ?_⟩
  convert htend using 1; ext k; congr 2
  exact hW.measureReal_directedLastPassageTime_mem (Nat.floor (γ * (k : ℝ))) k
    (S := Set.Ici ((k : ℝ) * (geometricLPPShape ε γ + δ))) measurableSet_Ici

/-! ### 3. Product-Space Specialization and Vanishing Below the Deterministic Threshold -/

/-- Concrete specialization at $\varepsilon = 1/2$, $\gamma = 1$, $\delta = 1$ on the Kolmogorov
infinite product space $(\mathbb{N}^2 \to \mathbb{N}, \mathrm{Geom}(1/2)^{\otimes \mathbb{N}^2})$,
showing strict positivity and convergence of the diagonal upper-tail rate
`geometricLPPRate (1 / 2) 1 1`. -/
theorem exists_intendedDomain_geometricLPP_ldp :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let μ := Measure.infinitePi fun _ : ℕ × ℕ ↦ geometricMeasure p
    IsIIDGeometricLPPWeights μ p canonicalGeometricLPPWeights ∧
      0 < geometricLPPRate (1 / 2) 1 1 ∧
      Filter.Tendsto
        (fun k : ℕ ↦
          -(1 / (k : ℝ)) * Real.log
            (μ.real {ω | (k : ℝ) * (geometricLPPShape (1 / 2) 1 + 1) ≤
              directedLastPassageTime (canonicalGeometricLPPWeights ω) k k}))
        Filter.atTop (nhds (geometricLPPRate (1 / 2) 1 1)) := by
  intro p μ
  have hW := isIIDGeometricLPPWeights_infinitePi p
  have hp_eq : (⟨1 - (1 / 2 : ℝ), by norm_num, by norm_num⟩ : unitInterval) = p := by
    ext; dsimp [p]; norm_num
  have hldp := IsIIDGeometricLPPWeights.tendsto_neg_log_prob_ge_shape_add
    (ε := 1 / 2) (by norm_num) (by norm_num) (by rwa [hp_eq])
    (γ := 1) (δ := 1) (by norm_num) (by norm_num)
  refine ⟨hW, hldp.1, ?_⟩
  convert hldp.2 using 1; ext k; simp only [one_mul, Nat.floor_natCast]; rfl

/-- Vanishing of the rate below the deterministic path-length threshold: when
$\varepsilon \in (0, 1)$, $\gamma > 0$, and $\mu(\varepsilon, \gamma) + \delta < 1 + \gamma$,
the upper-tail probability equals $1$ for all sufficiently large $k$, and
`geometricLPPRate ε γ δ = 0`. -/
theorem geometricLPPRate_eq_zero_of_add_lt {ε γ δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ : 0 < γ)
    (hsub : geometricLPPShape ε γ + δ < 1 + γ) :
    geometricLPPRate ε γ δ = 0 := by
  let p : unitInterval := ⟨1 - ε, by linarith, by linarith⟩
  simp only [geometricLPPRate_def, hε0, hε1, and_self, ↓reduceDIte]
  let gap : ℝ := (1 + γ) - (geometricLPPShape ε γ + δ)
  have hgap : 0 < gap := sub_pos.mpr hsub
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (1 / γ) (2 / gap))
  have hev : (fun k : ℕ ↦
      -(1 / (k : ℝ)) * Real.log
        ((Measure.pi fun _ : Fin (Nat.floor (γ * (k : ℝ))) × Fin k ↦ geometricMeasure p).real
          {g | (k : ℝ) * (geometricLPPShape ε γ + δ) ≤
            directedLastPassageTime (finGridGeometricWeights g)
              (Nat.floor (γ * (k : ℝ))) k})) =ᶠ[atTop] fun _ ↦ (0 : ℝ) := by
    rw [EventuallyEq, eventually_atTop]
    refine ⟨max 1 N₀, fun k hk ↦ ?_⟩
    have hk1 : 1 ≤ k := (le_max_left 1 N₀).trans hk
    have hkN : N₀ ≤ k := (le_max_right 1 N₀).trans hk
    have hk_gt : max (1 / γ) (2 / gap) < (k : ℝ) := hN₀.trans_le (Nat.cast_le.mpr hkN)
    have hk_invγ : 1 / γ < (k : ℝ) := (le_max_left _ _).trans_lt hk_gt
    have hk_gap : 2 / gap < (k : ℝ) := (le_max_right _ _).trans_lt hk_gt
    let M : ℕ := Nat.floor (γ * (k : ℝ))
    have hM1 : 1 ≤ M := by
      refine Nat.le_floor ?_
      have := mul_lt_mul_of_pos_left hk_invγ hγ
      rw [mul_one_div_cancel hγ.ne', ← Nat.cast_one] at this; exact this.le
    have hM_gt : γ * (k : ℝ) - 1 < (M : ℝ) := Nat.sub_one_lt_floor (γ * (k : ℝ))
    have h2_lt : 2 < (k : ℝ) * gap := (div_lt_iff₀ hgap).mp hk_gap
    have huniv : {g : Fin M × Fin k → ℕ | (k : ℝ) * (geometricLPPShape ε γ + δ) ≤
        directedLastPassageTime (finGridGeometricWeights g) M k} = Set.univ := by
      ext g; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hpath := isUpRightLatticePath_cornerUpRightPath hM1 hk1
      have hw_le := upRightPathWeight_le_directedLastPassageTime (finGridGeometricWeights g) hpath
      have hw_ge : ((M + k - 1 : ℕ) : ℝ) ≤
          upRightPathWeight (finGridGeometricWeights g) (cornerUpRightPath M k) := by
        rw [upRightPathWeight_def]
        have h1 : ∀ i : Fin (M + k - 1),
            (1 : ℝ) ≤ finGridGeometricWeights g
              (cornerUpRightPath M k i).1 (cornerUpRightPath M k i).2 := fun i ↦ by
          rw [cornerUpRightPath_def]
          by_cases hi : i.val < M - 1
          · simp only [hi, ↓reduceIte]
            have hm' : i.val + 1 - 1 < M := by omega
            have hn' : 1 - 1 < k := by omega
            rw [finGridGeometricWeights_of_lt g hm' hn']
            linarith [Nat.cast_nonneg (α := ℝ) (g (⟨i.val + 1 - 1, hm'⟩, ⟨1 - 1, hn'⟩))]
          · simp only [hi, ↓reduceIte]
            have hm' : M - 1 < M := by omega
            have hn' : i.val - (M - 1) + 1 - 1 < k := by omega
            rw [finGridGeometricWeights_of_lt g hm' hn']
            linarith [Nat.cast_nonneg (α := ℝ) (g (⟨M - 1, hm'⟩, ⟨i.val - (M - 1) + 1 - 1, hn'⟩))]
        calc ((M + k - 1 : ℕ) : ℝ) = ∑ _i : Fin (M + k - 1), (1 : ℝ) := by simp
          _ ≤ ∑ i : Fin (M + k - 1), finGridGeometricWeights g
                (cornerUpRightPath M k i).1 (cornerUpRightPath M k i).2 :=
              Finset.sum_le_sum fun i _ ↦ h1 i
      have hcast : ((M + k - 1 : ℕ) : ℝ) = (M : ℝ) + (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ M + k), Nat.cast_add, Nat.cast_one]
      rw [hcast] at hw_ge; dsimp [gap] at h2_lt; linarith
    rw [huniv, probReal_univ, Real.log_one, mul_zero]
  rw [Filter.liminf_congr hev]; exact liminf_const 0

end ProbabilityTheory
