module

public import PaperLib.Analysis.PDE.SturmLiouville.RobinShooting

import PaperLib.Analysis.ODE.Sturm
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sturm--Picone Oscillation, Zero-Counting, and Root Uniqueness for Excited 1D Robin Modes

This module proves exact nodal zero-counting, interior sign changes, and root uniqueness in every
spectral gap $(\lambda_{n+1}^{\mathrm{D}}(\ell, d, b), \lambda_{n+2}^{\mathrm{D}}(\ell, d, b))$ for
the outward-normal Robin shooting family `SturmLiouville.robinTrial` ($\ell, \sigma, d > 0$)
under standard Lean axioms:

1. **Zero simplicity, finiteness, and nodal sign switching**: Liouville-gauged shooting solutions
   admit only finitely many interior zeros in $(0, \ell)$, every interior zero is simple, and the
   function changes sign strictly across each simple zero.
2. **Excited-mode nodal zero structure and sign change**: any root $\lambda \in
   (\lambda_{n+1}^{\mathrm{D}}, \lambda_{n+2}^{\mathrm{D}})$ of `robinMatch ℓ σ d b` gives
   `robinTrial σ d b lam` exactly $n + 1$ interior zeros in $(0, \ell)$ and attains both strictly
   positive and strictly negative interior values (`robinTrial_succ_sign_change`).
3. **Interlacing root uniqueness**: each Dirichlet gap
   $(\lambda_{n+1}^{\mathrm{D}}, \lambda_{n+2}^{\mathrm{D}})$ contains a unique matching root of
   `robinMatch ℓ σ d b` (`existsUnique_robinMatch_zero_Ioo_succ`).

## Main declarations

* `SturmLiouville.robinTrial_succ_sign_change`
* `SturmLiouville.existsUnique_robinMatch_zero_Ioo_succ`

## References

* Yurij Salmaniw, Alexander P Browning, *Structural identifiability of linear-in-parameter
  parabolic PDEs through auxiliary elliptic operators*, arXiv:2411.17553 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace SturmLiouville

/-! ### Private Sturm--Liouville and Nodal Helpers -/

private lemma hasDerivAt_sin_mul (ω x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (ω * t)) (ω * Real.cos (ω * x)) x := by
  simpa only [mul_one, mul_comm (Real.cos _)] using ((hasDerivAt_id' x).const_mul ω).sin

private lemma hasDerivAt_cos_mul (ω x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (ω * t)) (-(ω * Real.sin (ω * x))) x := by
  convert ((hasDerivAt_id' x).const_mul ω).cos using 1; simp only [mul_one]; ring

private lemma iteratedDeriv_two_sin_mul (ω x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ Real.sin (ω * t)) x = -(ω ^ 2 * Real.sin (ω * x)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun t : ℝ ↦ Real.sin (ω * t)) = fun t : ℝ ↦ ω * Real.cos (ω * t) from
      funext fun t ↦ (hasDerivAt_sin_mul ω t).deriv]
  have h : HasDerivAt (fun t : ℝ ↦ ω * Real.cos (ω * t)) (-(ω ^ 2 * Real.sin (ω * x))) x := by
    convert (hasDerivAt_cos_mul ω x).const_mul ω using 1
    generalize Real.sin (ω * x) = s; ring
  exact h.deriv

private lemma hasDerivAt_of_contDiff_two {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (x : ℝ) :
    HasDerivAt φ (deriv φ x) x ∧ HasDerivAt (deriv φ) (iteratedDeriv 2 φ x) x := by
  refine ⟨(hφ.differentiable (by norm_num) x).hasDerivAt, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((hφ.deriv' (n := 1)).differentiable one_ne_zero x).hasDerivAt

private lemma isSturmLiouvilleSolOn_of_id2 {μ : ℝ} {y : ℝ → ℝ}
    (hy : ContDiff ℝ 2 y) (hid2 : ∀ x : ℝ, iteratedDeriv 2 y x = -μ * y x) (S : Set ℝ) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ μ) y (deriv y) S := by
  rw [ODE.isSturmLiouvilleSolOn_iff]
  intro t _
  obtain ⟨hd1, hd2⟩ := hasDerivAt_of_contDiff_two hy t
  rw [hid2 t] at hd2
  exact ⟨zero_lt_one, by simpa only [div_one] using hd1.hasDerivWithinAt,
    by simpa only [neg_mul] using hd2.hasDerivWithinAt⟩

private lemma isSturmLiouvilleSolOn_dirichletMode (ℓ : ℝ) (k : ℕ) (S : Set ℝ) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ (k * Real.pi / ℓ) ^ 2)
      (fun x ↦ Real.sin (k * Real.pi * x / ℓ))
      (deriv fun x ↦ Real.sin (k * Real.pi * x / ℓ)) S := by
  have hfn : (fun x : ℝ ↦ Real.sin (k * Real.pi * x / ℓ)) =
      fun x : ℝ ↦ Real.sin ((k * Real.pi / ℓ) * x) := funext fun x ↦ by ring_nf
  have hcd : ContDiff ℝ 2 (fun x : ℝ ↦ Real.sin (k * Real.pi * x / ℓ)) :=
    Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const ℓ)
  exact isSturmLiouvilleSolOn_of_id2 hcd (fun x ↦ by
    rw [hfn, iteratedDeriv_two_sin_mul]; simp only [mul_div_right_comm]; ring) S

private lemma robinTrialGauge_id2 {σ d b lam : ℝ} (hd : 0 < d) (x : ℝ) :
    iteratedDeriv 2 (liouvilleGauge d b (robinTrial σ d b lam)) x =
      -(lam / d - b ^ 2 / (4 * d ^ 2)) * liouvilleGauge d b (robinTrial σ d b lam) x := by
  have hode := advDiffOp1D_robinTrial_eq_zero (σ := σ) (b := b) (lam := lam) hd.ne' x
  rw [advDiffOp1D_apply] at hode
  have hcd := (contDiff_robinTrial σ d b lam).contDiffAt (x := x)
  have hred :=
    (advDiffOp1D_eq_zero_iff_liouvilleGauge (b := b) (lam := lam) hd.ne' hcd).mp (by linarith)
  linarith

private lemma isSturmLiouvilleSolOn_robinTrialGauge {σ d b lam : ℝ} (hd : 0 < d) (S : Set ℝ) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ lam / d - b ^ 2 / (4 * d ^ 2))
      (liouvilleGauge d b (robinTrial σ d b lam))
      (deriv (liouvilleGauge d b (robinTrial σ d b lam))) S :=
  isSturmLiouvilleSolOn_of_id2 (contDiff_liouvilleGauge (contDiff_robinTrial σ d b lam) d b)
    (robinTrialGauge_id2 hd) S

private lemma liouvilleGauge_robinTrial_zero (σ d b lam : ℝ) :
    liouvilleGauge d b (robinTrial σ d b lam) 0 = σ := by
  rw [liouvilleGauge_apply, mul_zero, zero_div, Real.exp_zero, one_mul, robinTrial_zero]

private lemma robinTrialGauge_finite_zeros_Ioo {ℓ σ d b lam : ℝ}
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hd : 0 < d) :
    {x ∈ Set.Ioo 0 ℓ | liouvilleGauge d b (robinTrial σ d b lam) x = 0}.Finite := by
  let y := liouvilleGauge d b (robinTrial σ d b lam)
  let Z : Set ℝ := {x ∈ Set.Ioo 0 ℓ | y x = 0}
  have hy_cd : ContDiff ℝ 2 y := contDiff_liouvilleGauge (contDiff_robinTrial σ d b lam) d b
  have hy_sl :=
    isSturmLiouvilleSolOn_robinTrialGauge (σ := σ) (b := b) (lam := lam) hd (Set.Icc 0 ℓ)
  have hy'_ne : ∀ t ∈ Set.Icc 0 ℓ, y t = 0 → deriv y t ≠ 0 := fun t ht hyt ↦
    ODE.quasiDeriv_ne_zero_of_eq_zero continuousOn_const continuousOn_const hy_sl
      ⟨0, ⟨le_rfl, hℓ.le⟩, by rw [liouvilleGauge_robinTrial_zero]; exact hσ.ne'⟩ ht hyt
  by_contra hnf
  have hinf : Z.Infinite := hnf
  let a := hinf.natEmbedding Z
  have ha_mem : ∀ k : ℕ, (a k : ℝ) ∈ Set.Icc 0 ℓ := fun k ↦ Set.Ioo_subset_Icc_self (a k).property.1
  obtain ⟨x₀, hx₀_mem, φ, hφ_mono, hx₀_lim⟩ := isCompact_Icc.tendsto_subseq ha_mem
  have hsub_inj : Function.Injective (fun k ↦ (a (φ k) : ℝ)) :=
    Subtype.coe_injective.comp (a.injective.comp hφ_mono.injective)
  have hev_ne : ∀ᶠ k in Filter.atTop, (a (φ k) : ℝ) ≠ x₀ := by
    by_cases hhit : ∃ k₀, (a (φ k₀) : ℝ) = x₀
    · obtain ⟨k₀, hk₀⟩ := hhit
      refine Filter.eventually_atTop.mpr ⟨k₀ + 1, fun k hk heq ↦ ?_⟩
      have hkeq := hsub_inj (heq.trans hk₀.symm)
      omega
    · push Not at hhit
      exact Filter.Eventually.of_forall hhit
  have hyx₀ : y x₀ = 0 := by
    have hcont_lim : Filter.Tendsto (fun k ↦ y (a (φ k))) Filter.atTop (nhds (y x₀)) :=
      (hy_cd.continuous.tendsto x₀).comp hx₀_lim
    have hzero_seq : (fun k ↦ y (a (φ k))) = fun _ ↦ (0 : ℝ) := funext fun k ↦ (a (φ k)).property.2
    rw [hzero_seq] at hcont_lim
    exact tendsto_nhds_unique hcont_lim tendsto_const_nhds
  have hslope_lim : Filter.Tendsto (fun k ↦ slope y x₀ (a (φ k))) Filter.atTop
      (nhds (deriv y x₀)) := by
    have htend := (hy_cd.differentiable (by norm_num) x₀).hasDerivAt.tendsto_slope
    have hx₀_nhds : Filter.Tendsto (fun k ↦ (a (φ k) : ℝ)) Filter.atTop (nhdsWithin x₀ {x₀}ᶜ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx₀_lim hev_ne
    exact htend.comp hx₀_nhds
  have hslope_zero : ∀ᶠ k in Filter.atTop, 0 = slope y x₀ (a (φ k)) := by
    filter_upwards [hev_ne] with k hk
    rw [slope_def_field, (a (φ k)).property.2, hyx₀, sub_zero, zero_div]
  have hderiv_zero : deriv y x₀ = 0 :=
    tendsto_nhds_unique hslope_lim ((tendsto_const_nhds (x := (0 : ℝ))).congr' hslope_zero)
  exact hy'_ne x₀ hx₀_mem hyx₀ hderiv_zero

private lemma sign_switch_across_simple_zero {f : ℝ → ℝ} {a r u sgn : ℝ}
    (har : a < r) (hru : r < u) (hsgn : sgn ≠ 0) (hf_cont : Continuous f)
    (hf_diff : DifferentiableAt ℝ f r) (hfr : f r = 0) (hf'r : deriv f r ≠ 0)
    (hleft : ∀ x ∈ Set.Ioo a r, 0 < sgn * f x) (hright_ne : ∀ x ∈ Set.Ioo r u, f x ≠ 0) :
    ∀ x ∈ Set.Ioo r u, 0 < (-sgn) * f x := by
  intro x hx
  by_contra! hle
  have hx_pos : 0 < sgn * f x :=
    lt_of_le_of_ne (by linarith) (mul_ne_zero hsgn (hright_ne x hx)).symm
  have hall_right : ∀ z ∈ Set.Ioo r u, 0 < sgn * f z := by
    intro z hz
    by_contra! hnz
    have hlt_z : sgn * f z < 0 := lt_of_le_of_ne hnz (mul_ne_zero hsgn (hright_ne z hz))
    have hcont : Continuous (fun t : ℝ ↦ sgn * f t) := continuous_const.mul hf_cont
    rcases le_total z x with hzx | hxz
    · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hzx hcont.continuousOn ⟨hlt_z.le, hx_pos.le⟩
      exact hright_ne w ⟨hz.1.trans_le hw.1, hw.2.trans_lt hx.2⟩
        ((mul_eq_zero.mp hw0).resolve_left hsgn)
    · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hxz hcont.continuousOn ⟨hlt_z.le, hx_pos.le⟩
      exact hright_ne w ⟨hx.1.trans_le hw.1, hw.2.trans_lt hz.2⟩
        ((mul_eq_zero.mp hw0).resolve_left hsgn)
  have hmin : IsLocalMin (fun t ↦ sgn * f t) r := by
    refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨har, hru⟩) fun z hz ↦ ?_
    dsimp only; rw [hfr, mul_zero]
    rcases lt_trichotomy z r with hzr | rfl | hrz
    · exact (hleft z ⟨hz.1, hzr⟩).le
    · rw [hfr, mul_zero]
    · exact (hall_right z ⟨hrz, hz.2⟩).le
  have hd0 := hmin.deriv_eq_zero
  rw [(hf_diff.hasDerivAt.const_mul sgn).deriv] at hd0
  exact hf'r ((mul_eq_zero.mp hd0).resolve_left hsgn)

private structure RobinSuccZeroData (ℓ σ d b lam : ℝ) (n : ℕ) where
  zeros : Fin (n + 1) → ℝ
  strictMono : StrictMono zeros
  pos_zero : 0 < zeros 0
  lt_len : zeros ⟨n, Nat.lt_succ_self n⟩ < ℓ
  eq_zero : ∀ i : Fin (n + 1), robinTrial σ d b lam (zeros i) = 0
  mem_zeros : ∀ x ∈ Set.Ioo 0 ℓ, robinTrial σ d b lam x = 0 → x ∈ Set.range zeros
  left_pos : ∀ x ∈ Set.Ico 0 (zeros 0), 0 < robinTrial σ d b lam x
  deriv_first_neg : deriv (robinTrial σ d b lam) (zeros 0) < 0
  right_sign : ∀ x ∈ Set.Ioc (zeros ⟨n, Nat.lt_succ_self n⟩) ℓ,
    0 < (-1 : ℝ) ^ (n + 1) * robinTrial σ d b lam x
  deriv_last_sign : 0 < (-1 : ℝ) ^ (n + 1) * deriv (robinTrial σ d b lam)
    (zeros ⟨n, Nat.lt_succ_self n⟩)
  gap_nonempty : ∃ x₁ ∈ Set.Ioo 0 ℓ, 0 < robinTrial σ d b lam x₁
  gap_neg : ∃ x₂ ∈ Set.Ioo 0 ℓ, robinTrial σ d b lam x₂ < 0

private def robinSuccZeroData_of_match {ℓ σ d b lam : ℝ} {n : ℕ}
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hd : 0 < d)
    (hlo : dirichletEigenval1D ℓ d b (n + 1) < lam)
    (hhi : lam < dirichletEigenval1D ℓ d b (n + 2))
    (hmatch : robinMatch ℓ σ d b lam = 0) :
    RobinSuccZeroData ℓ σ d b lam n := by
  set μ : ℝ := lam / d - b ^ 2 / (4 * d ^ 2)
  set y : ℝ → ℝ := liouvilleGauge d b (robinTrial σ d b lam)
  have hy_cd : ContDiff ℝ 2 y := contDiff_liouvilleGauge (contDiff_robinTrial σ d b lam) d b
  have hy_sl :=
    isSturmLiouvilleSolOn_robinTrialGauge (σ := σ) (b := b) (lam := lam) hd (Set.Icc 0 ℓ)
  have hcalc : b ^ 2 / (4 * d ^ 2) * d = b ^ 2 / (4 * d) := by field_simp [hd.ne']
  have hμ_lo : (((n + 1 : ℕ) : ℝ) * Real.pi / ℓ) ^ 2 < μ := by
    rw [dirichletEigenval1D_apply] at hlo
    dsimp only [μ]; rw [lt_sub_iff_add_lt, lt_div_iff₀ hd]; linarith
  have hμ_hi : μ < (((n + 2 : ℕ) : ℝ) * Real.pi / ℓ) ^ 2 := by
    rw [dirichletEigenval1D_apply] at hhi
    dsimp only [μ]; rw [sub_lt_iff_lt_add, div_lt_iff₀ hd]; linarith
  have hy0_pos : 0 < y 0 := by dsimp only [y]; rw [liouvilleGauge_robinTrial_zero]; exact hσ
  have huℓ_sign : 0 < (-1 : ℝ) ^ (n + 1) * robinTrial σ d b lam ℓ :=
    robinTrial_end_mul_pos_succ hℓ hσ hd hlo hhi hmatch
  have hyℓ_sign : 0 < (-1 : ℝ) ^ (n + 1) * y ℓ := by
    dsimp only [y]; rw [liouvilleGauge_apply]
    calc
      0 < Real.exp (b * ℓ / (2 * d)) * ((-1 : ℝ) ^ (n + 1) * robinTrial σ d b lam ℓ) :=
        mul_pos (Real.exp_pos _) huℓ_sign
      _ = (-1 : ℝ) ^ (n + 1) * (Real.exp (b * ℓ / (2 * d)) * robinTrial σ d b lam ℓ) := by ring
  have hyℓ_ne : y ℓ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hyℓ_sign; exact hyℓ_sign.false
  have hy'_ne : ∀ t ∈ Set.Icc 0 ℓ, y t = 0 → deriv y t ≠ 0 := fun t ht hyt ↦
    ODE.quasiDeriv_ne_zero_of_eq_zero continuousOn_const continuousOn_const hy_sl
      ⟨0, ⟨le_rfl, hℓ.le⟩, hy0_pos.ne'⟩ ht hyt
  have hfin := robinTrialGauge_finite_zeros_Ioo (σ := σ) (b := b) (lam := lam) hℓ hσ hd
  let S : Finset ℝ := hfin.toFinset
  have hmem_S : ∀ r : ℝ, r ∈ S ↔ r ∈ Set.Ioo 0 ℓ ∧ y r = 0 := fun r ↦ by
    simp only [S, Set.Finite.mem_toFinset, Set.mem_sep_iff]; rfl
  let m : ℕ := S.card
  let t : Fin m ↪o ℝ := S.orderEmbOfFin rfl
  have ht_mem : ∀ i : Fin m, t i ∈ Set.Ioo 0 ℓ ∧ y (t i) = 0 :=
    fun i ↦ (hmem_S (t i)).mp (S.orderEmbOfFin_mem rfl i)
  have hm_ge : n + 1 ≤ m := by
    have hsub_zero : ∀ j : Fin (n + 1), ∃ z ∈ Set.Ioo ((j : ℝ) * ℓ / (n + 1 : ℕ))
        (((j : ℝ) + 1) * ℓ / (n + 1 : ℕ)), y z = 0 := by
      intro j
      let a_j : ℝ := (j : ℝ) * ℓ / (n + 1 : ℕ)
      let b_j : ℝ := ((j : ℝ) + 1) * ℓ / (n + 1 : ℕ)
      have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have hab : a_j < b_j := by dsimp only [a_j, b_j]; gcongr; linarith
      have ha0 : 0 ≤ a_j := by dsimp only [a_j]; positivity
      have hbℓ : b_j ≤ ℓ := by
        dsimp only [b_j]; rw [div_le_iff₀ hn1_pos]
        have hj1 : ((j : ℝ) + 1) ≤ (n + 1 : ℕ) := by
          have : j.val + 1 ≤ n + 1 := j.isLt; exact_mod_cast this
        nlinarith
      have hsub : Set.Icc a_j b_j ⊆ Set.Icc 0 ℓ := fun s hs ↦ ⟨ha0.trans hs.1, hs.2.trans hbℓ⟩
      let u_lo : ℝ → ℝ := fun x ↦ Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x / ℓ)
      have hu_a : u_lo a_j = 0 := by
        dsimp only [u_lo, a_j]
        have harg : ((n + 1 : ℕ) : ℝ) * Real.pi * ((j : ℝ) * ℓ / (n + 1 : ℕ)) / ℓ =
            (j : ℕ) * Real.pi := by field_simp [hn1_pos.ne', hℓ.ne']
        rw [harg, Real.sin_nat_mul_pi]
      have hu_b : u_lo b_j = 0 := by
        dsimp only [u_lo, b_j]
        have harg : ((n + 1 : ℕ) : ℝ) * Real.pi * (((j : ℝ) + 1) * ℓ / (n + 1 : ℕ)) / ℓ =
            ((j.val + 1 : ℕ) : ℝ) * Real.pi := by
          field_simp [hn1_pos.ne', hℓ.ne']; push_cast; ring
        rw [harg, Real.sin_nat_mul_pi]
      let mid : ℝ := (a_j + b_j) / 2
      have hu_mid : u_lo mid ≠ 0 := by
        dsimp only [u_lo, mid, a_j, b_j]
        have harg : ((n + 1 : ℕ) : ℝ) * Real.pi *
            (((j : ℝ) * ℓ / (n + 1 : ℕ) + ((j : ℝ) + 1) * ℓ / (n + 1 : ℕ)) / 2) / ℓ =
            Real.pi / 2 + (j : ℕ) * Real.pi := by
          field_simp [hn1_pos.ne', hℓ.ne']; ring
        rw [harg, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two]
        exact mul_ne_zero (pow_ne_zero _ (by norm_num)) one_ne_zero
      exact ODE.exists_mem_Ioo_eq_zero_of_lt_q hab continuousOn_const continuousOn_const
        continuousOn_const continuousOn_const (fun _ _ ↦ le_rfl) (fun _ _ ↦ hμ_lo.le)
        ((isSturmLiouvilleSolOn_dirichletMode ℓ (n + 1) _).mono hsub) (hy_sl.mono hsub)
        hu_a hu_b ⟨mid, ⟨by dsimp [mid, a_j, b_j]; linarith, by dsimp [mid, a_j, b_j]; linarith⟩,
          hμ_lo, hu_mid⟩
    choose z hz_mem hz_zero using hsub_zero
    have hz_S : ∀ j : Fin (n + 1), z j ∈ S := fun j ↦ by
      rw [hmem_S]
      have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have ha0 : 0 ≤ (j : ℝ) * ℓ / (n + 1 : ℕ) := by positivity
      have hbℓ : ((j : ℝ) + 1) * ℓ / (n + 1 : ℕ) ≤ ℓ := by
        rw [div_le_iff₀ hn1_pos]
        have : j.val + 1 ≤ n + 1 := j.isLt
        have hj1 : ((j : ℝ) + 1) ≤ (n + 1 : ℕ) := by exact_mod_cast this
        nlinarith
      exact ⟨⟨ha0.trans_lt (hz_mem j).1, (hz_mem j).2.trans_le hbℓ⟩, hz_zero j⟩
    have hz_mono : StrictMono z := fun j₁ j₂ hj ↦ by
      have hj1 : ((j₁ : ℝ) + 1) ≤ (j₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
      have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have hle : ((j₁ : ℝ) + 1) * ℓ / (n + 1 : ℕ) ≤ (j₂ : ℝ) * ℓ / (n + 1 : ℕ) := by gcongr
      exact ((hz_mem j₁).2.trans_le hle).trans (hz_mem j₂).1
    let f : Fin (n + 1) → S := fun j ↦ ⟨z j, hz_S j⟩
    have hf_inj : Function.Injective f := fun j₁ j₂ h ↦
      hz_mono.injective (congrArg Subtype.val h)
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective f hf_inj
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le (Nat.succ_pos n) hm_ge
  have hm_le : m ≤ n + 2 := by
    by_cases hm2 : m ≤ 1
    · omega
    push Not at hm2
    have hgap : ∀ i : Fin (m - 1), ∃ k : ℕ, 1 ≤ k ∧ k ≤ n + 1 ∧
        (k : ℝ) * ℓ / (n + 2 : ℕ) ∈ Set.Ioo (t ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩)
          (t ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) := by
      intro i
      let i₀ : Fin m := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
      let i₁ : Fin m := ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
      have hi_lt : t i₀ < t i₁ := t.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val))
      have hsub : Set.Icc (t i₀) (t i₁) ⊆ Set.Icc 0 ℓ := fun s hs ↦
        ⟨(ht_mem i₀).1.1.le.trans hs.1, hs.2.trans (ht_mem i₁).1.2.le⟩
      have hy_nontriv : ∃ s ∈ Set.Icc (t i₀) (t i₁), y s ≠ 0 := by
        by_contra hall; push Not at hall
        have hdv : HasDerivWithinAt y 0 (Set.Icc (t i₀) (t i₁)) (t i₀) :=
          (hasDerivWithinAt_const (t i₀) (Set.Icc (t i₀) (t i₁)) (0 : ℝ)).congr
            (fun s hs ↦ hall s hs) (hall (t i₀) ⟨le_rfl, hi_lt.le⟩)
        have hdv' : HasDerivWithinAt y (deriv y (t i₀)) (Set.Icc (t i₀) (t i₁)) (t i₀) :=
          (hy_cd.differentiable (by norm_num) (t i₀)).hasDerivAt.hasDerivWithinAt
        have hu := uniqueDiffOn_Icc hi_lt (t i₀) ⟨le_rfl, hi_lt.le⟩
        exact hy'_ne (t i₀) (Set.Ioo_subset_Icc_self (ht_mem i₀).1) (ht_mem i₀).2
          ((hdv'.derivWithin hu).symm.trans (hdv.derivWithin hu))
      obtain ⟨s_nz, hs_nz_mem, hs_nz_ne⟩ := hy_nontriv
      obtain ⟨r, hr_mem, hr_sin⟩ := ODE.exists_mem_Ioo_eq_zero_of_lt_q hi_lt
        continuousOn_const continuousOn_const continuousOn_const continuousOn_const
        (fun _ _ ↦ le_rfl) (fun _ _ ↦ hμ_hi.le) (hy_sl.mono hsub)
        (isSturmLiouvilleSolOn_dirichletMode ℓ (n + 2) (Set.Icc (t i₀) (t i₁)))
        (ht_mem i₀).2 (ht_mem i₁).2 ⟨s_nz, hs_nz_mem, hμ_hi, hs_nz_ne⟩
      have hr_ioo : r ∈ Set.Ioo 0 ℓ :=
        ⟨(ht_mem i₀).1.1.trans hr_mem.1, hr_mem.2.trans (ht_mem i₁).1.2⟩
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hr_sin
      have hn2_pos : (0 : ℝ) < (n + 2 : ℕ) := by positivity
      have hk_pos : 0 < k := Int.cast_pos.mp (pos_of_mul_pos_left
        (by rw [hk]; exact div_pos (mul_pos (mul_pos hn2_pos Real.pi_pos) hr_ioo.1) hℓ)
        Real.pi_pos.le)
      have hk_lt : k < (n + 2 : ℤ) := Int.cast_lt.mp (by
        have h1 : (k : ℝ) * Real.pi < ((n + 2 : ℕ) : ℝ) * Real.pi := by
          rw [hk, div_lt_iff₀ hℓ]
          exact mul_lt_mul_of_pos_left hr_ioo.2 (mul_pos hn2_pos Real.pi_pos)
        exact lt_of_mul_lt_mul_right h1 Real.pi_pos.le)
      have hr_eq : r = (k.natAbs : ℝ) * ℓ / (n + 2 : ℕ) := by
        have hk_cast : (k.natAbs : ℝ) = k := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg hk_pos.le]
        have hmul : (k : ℝ) * ℓ = ((n + 2 : ℕ) : ℝ) * r := by
          apply mul_right_cancel₀ Real.pi_ne_zero
          have hk' : ((k : ℝ) * Real.pi) * ℓ = (((n + 2 : ℕ) : ℝ) * Real.pi * r / ℓ) * ℓ :=
            congrArg (· * ℓ) hk
          rw [div_mul_cancel₀ _ hℓ.ne'] at hk'
          linarith
        rw [hk_cast, eq_div_iff hn2_pos.ne']
        linarith
      refine ⟨k.natAbs, Int.natAbs_pos.mpr hk_pos.ne', ?_, hr_eq ▸ hr_mem⟩
      have hle_int : k ≤ n + 1 := Int.lt_add_one_iff.mp hk_lt
      exact_mod_cast Int.ofNat_le.mp (by rw [Int.natAbs_of_nonneg hk_pos.le]; exact hle_int)
    choose k hk_ge hk_le hk_mem using hgap
    let f : Fin (m - 1) → Fin (n + 1) :=
      fun i ↦ ⟨k i - 1, by have := hk_ge i; have := hk_le i; omega⟩
    have hf_inj : Function.Injective f := by
      have aux : ∀ a b : Fin (m - 1), a < b → f a = f b → False := fun a b hab hfeq ↦ by
        have hi_le : (⟨a.val + 1, Nat.add_lt_of_lt_sub a.isLt⟩ : Fin m) ≤
            ⟨b.val, Nat.lt_of_lt_pred b.isLt⟩ := Fin.mk_le_mk.mpr hab
        have hr_lt : (k a : ℝ) * ℓ / (n + 2 : ℕ) < (k b : ℝ) * ℓ / (n + 2 : ℕ) :=
          ((hk_mem a).2.trans_le (t.monotone hi_le)).trans (hk_mem b).1
        have hn2_pos : (0 : ℝ) < (n + 2 : ℕ) := by positivity
        have hk_lt : (k a : ℝ) < k b := by
          have hmul : (k a : ℝ) * (ℓ / (n + 2 : ℕ)) < (k b : ℝ) * (ℓ / (n + 2 : ℕ)) := by
            simpa only [mul_div_assoc] using hr_lt
          exact lt_of_mul_lt_mul_right hmul (div_pos hℓ hn2_pos).le
        have hk_nat_lt : k a < k b := Nat.cast_lt.mp hk_lt
        have hk_eq : k a - 1 = k b - 1 := congrArg Fin.val hfeq
        have := hk_ge a; have := hk_ge b; omega
      intro i₁ i₂ hfeq
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exact False.elim (aux i₁ i₂ hlt hfeq)
      · rfl
      · exact False.elim (aux i₂ i₁ hgt hfeq.symm)
    have hcard := Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_fin] at hcard; omega
  let p : ℕ → ℝ := fun j ↦
    if j = 0 then 0 else if h : j - 1 < m then t ⟨j - 1, h⟩ else ℓ
  have hp0 : p 0 = 0 := by simp [p]
  have hp_succ : ∀ i : Fin m, p (i.val + 1) = t i := fun i ↦ by
    simp only [p, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel, i.isLt]; rfl
  have hp_last : p (m + 1) = ℓ := by simp [p]
  have hp_lt : ∀ j, j ≤ m → p j < p (j + 1) := by
    intro j hj
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [hp0, hp_succ ⟨0, hm_pos⟩]; exact (ht_mem ⟨0, hm_pos⟩).1.1
    · have hj1 : j - 1 < m := by omega
      have hpe : p j = t ⟨j - 1, hj1⟩ := by simp [p, hj0, hj1]
      rw [hpe]
      rcases eq_or_lt_of_le hj with rfl | hjlt
      · rw [hp_last]; exact (ht_mem ⟨m - 1, hj1⟩).1.2
      · rw [hp_succ ⟨j, hjlt⟩]
        exact t.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hrange : ∀ z : ℝ, z ∈ S ↔ z ∈ Set.range t := fun z ↦ by
    rw [S.range_orderEmbOfFin rfl]; rfl
  have hno_zero_gap : ∀ j, j ≤ m → ∀ x ∈ Set.Ioo (p j) (p (j + 1)), y x ≠ 0 := by
    intro j hj x hx hyx
    have hx_ioo : x ∈ Set.Ioo 0 ℓ := by
      have hp0_le : 0 ≤ p j := by
        rcases eq_or_ne j 0 with rfl | hj0
        · rw [hp0]
        · have hj1 : j - 1 < m := by omega
          simp only [p, hj0, ↓reduceIte, hj1, ↓reduceDIte]
          exact (ht_mem ⟨j - 1, hj1⟩).1.1.le
      have hpℓ_le : p (j + 1) ≤ ℓ := by
        rcases eq_or_lt_of_le hj with rfl | hjlt
        · rw [hp_last]
        · rw [hp_succ ⟨j, hjlt⟩]; exact (ht_mem ⟨j, hjlt⟩).1.2.le
      exact ⟨hp0_le.trans_lt hx.1, hx.2.trans_le hpℓ_le⟩
    have hx_S : x ∈ S := (hmem_S x).mpr ⟨hx_ioo, hyx⟩
    obtain ⟨k, hk⟩ := (hrange x).mp hx_S
    rw [← hp_succ k] at hk
    rcases lt_trichotomy k.val j with hkj | rfl | hjk
    · have hle : p (k.val + 1) ≤ p j := by
        have hstep : ∀ a b, a ≤ b → b ≤ m → p a ≤ p b := fun a b hab hb ↦ by
          induction hab with
          | refl => exact le_rfl
          | @step c hca ih =>
            exact (ih (Nat.le_of_succ_le hb)).trans (hp_lt c (Nat.le_of_succ_le hb)).le
        exact hstep (k.val + 1) j hkj hj
      linarith [hx.1, hk, hle]
    · linarith [hx.2, hk]
    · have hle : p (j + 1) ≤ p (k.val + 1) := by
        have hstep : ∀ a b, a ≤ b → b ≤ m + 1 → p a ≤ p b := fun a b hab hb ↦ by
          induction hab with
          | refl => exact le_rfl
          | @step c hca ih =>
            exact (ih (Nat.le_of_succ_le hb)).trans (hp_lt c (by omega)).le
        exact hstep (j + 1) (k.val + 1) (Nat.le_succ_of_le hjk)
          (Nat.succ_le_of_lt (Nat.lt_succ_of_lt k.isLt))
      linarith [hx.2, hk, hle]
  have hsign_gap : ∀ j, j ≤ m → ∀ x ∈ Set.Ioo (p j) (p (j + 1)), 0 < (-1 : ℝ) ^ j * y x := by
    intro j
    induction j with
    | zero =>
      intro _ x hx
      rw [pow_zero, one_mul]; rw [hp0] at hx
      by_contra! hle
      obtain ⟨w, hw, hyw⟩ := intermediate_value_Icc' hx.1.le hy_cd.continuous.continuousOn
        ⟨hle, hy0_pos.le⟩
      rcases eq_or_lt_of_le hw.1 with rfl | hw0
      · exact hy0_pos.ne' hyw
      · exact hno_zero_gap 0 (Nat.zero_le m) w ⟨by rw [hp0]; exact hw0, hw.2.trans_lt hx.2⟩ hyw
    | succ k ih =>
      intro hk x hx
      have hk_le : k ≤ m := Nat.le_of_succ_le hk
      have hpk1 : p (k + 1) = t ⟨k, hk⟩ := hp_succ ⟨k, hk⟩
      have hy_r : y (p (k + 1)) = 0 := hpk1 ▸ (ht_mem ⟨k, hk⟩).2
      have hr_icc : p (k + 1) ∈ Set.Icc 0 ℓ := hpk1 ▸ Set.Ioo_subset_Icc_self (ht_mem ⟨k, hk⟩).1
      rw [show (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) by rw [pow_succ, mul_neg_one]]
      exact sign_switch_across_simple_zero (hp_lt k hk_le) (hp_lt (k + 1) hk)
        (pow_ne_zero _ (by norm_num)) hy_cd.continuous (hy_cd.differentiable (by norm_num) _)
        hy_r (hy'_ne _ hr_icc hy_r) (ih hk_le) (hno_zero_gap (k + 1) hk) x hx
  have hm_eq : m = n + 1 := by
    by_contra hm_ne
    have hm_val : m = n + 2 := by omega
    have hgap_m := hsign_gap m le_rfl; rw [hp_last] at hgap_m
    have hle_ℓ : 0 ≤ (-1 : ℝ) ^ m * y ℓ := by
      have hlim : Filter.Tendsto (fun x ↦ (-1 : ℝ) ^ m * y x) (nhdsWithin ℓ (Set.Ioo (p m) ℓ))
          (nhds ((-1 : ℝ) ^ m * y ℓ)) :=
        ((continuous_const.mul hy_cd.continuous).tendsto ℓ).mono_left nhdsWithin_le_nhds
      have hnebot : (nhdsWithin ℓ (Set.Ioo (p m) ℓ)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp <| by
          rw [closure_Ioo (hp_lt m le_rfl |>.trans_eq hp_last).ne]
          exact ⟨(hp_lt m le_rfl |>.trans_eq hp_last).le, le_rfl⟩
      exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun x hx ↦ (hgap_m x hx).le)
    have hpos_m : 0 < (-1 : ℝ) ^ m * y ℓ :=
      lt_of_le_of_ne hle_ℓ (mul_ne_zero (pow_ne_zero _ (by norm_num)) hyℓ_ne).symm
    have hprod : 0 < ((-1 : ℝ) ^ m * y ℓ) * ((-1 : ℝ) ^ (n + 1) * y ℓ) := mul_pos hpos_m hyℓ_sign
    have hpow_neg : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (n + 1) = -1 := by
      rw [hm_val, ← pow_add, show n + 2 + (n + 1) = 2 * (n + 1) + 1 by ring,
        pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have heq_neg : ((-1 : ℝ) ^ m * y ℓ) * ((-1 : ℝ) ^ (n + 1) * y ℓ) = -(y ℓ ^ 2) := by
      calc ((-1 : ℝ) ^ m * y ℓ) * ((-1 : ℝ) ^ (n + 1) * y ℓ)
          = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (n + 1)) * (y ℓ ^ 2) := by ring
        _ = -(y ℓ ^ 2) := by rw [hpow_neg, neg_one_mul]
    rw [heq_neg] at hprod; linarith [sq_nonneg (y ℓ)]
  let zeros : Fin (n + 1) → ℝ := fun i ↦ t ⟨i.val, by rw [hm_eq]; exact i.isLt⟩
  have hz_strict : StrictMono zeros := fun i₁ i₂ h ↦ t.strictMono (Fin.mk_lt_mk.mpr h)
  have hz0_pos : 0 < zeros 0 := (ht_mem ⟨0, by rw [hm_eq]; exact Nat.succ_pos n⟩).1.1
  have hzn_lt : zeros ⟨n, Nat.lt_succ_self n⟩ < ℓ :=
    (ht_mem ⟨n, by rw [hm_eq]; exact Nat.lt_succ_self n⟩).1.2
  have hz_eq : ∀ i : Fin (n + 1), robinTrial σ d b lam (zeros i) = 0 := fun i ↦ by
    have h0 := (ht_mem ⟨i.val, by rw [hm_eq]; exact i.isLt⟩).2
    dsimp only [y] at h0; rw [liouvilleGauge_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Real.exp_ne_zero _)
  have hz_mem : ∀ x ∈ Set.Ioo 0 ℓ, robinTrial σ d b lam x = 0 → x ∈ Set.range zeros := by
    intro x hx hux
    have hx_S : x ∈ S := (hmem_S x).mpr ⟨hx, by
      dsimp only [y]; rw [liouvilleGauge_apply, hux, mul_zero]⟩
    obtain ⟨j, hj⟩ := (hrange x).mp hx_S
    exact ⟨⟨j.val, by rw [← hm_eq]; exact j.isLt⟩, hj⟩
  have hleft_y : ∀ x ∈ Set.Ico 0 (zeros 0), 0 < y x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · exact hy0_pos
    · have hp1 : p 1 = zeros 0 := hp_succ ⟨0, by rw [hm_eq]; exact Nat.succ_pos n⟩
      have h1 := hsign_gap 0 (Nat.zero_le m) x ⟨by rw [hp0]; exact hx_pos, by rw [hp1]; exact hx.2⟩
      simpa only [pow_zero, one_mul] using h1
  have hleft_u : ∀ x ∈ Set.Ico 0 (zeros 0), 0 < robinTrial σ d b lam x := fun x hx ↦ by
    have hyx := hleft_y x hx
    dsimp only [y] at hyx; rw [liouvilleGauge_apply] at hyx
    exact pos_of_mul_pos_right hyx (Real.exp_pos _).le
  have hright_y : ∀ x ∈ Set.Ioc (zeros ⟨n, Nat.lt_succ_self n⟩) ℓ, 0 < (-1 : ℝ) ^ (n + 1) * y x :=
    fun x hx ↦ by
      rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
      · exact hyℓ_sign
      · have hpm : p (n + 1) = zeros ⟨n, Nat.lt_succ_self n⟩ :=
          hp_succ ⟨n, by rw [hm_eq]; exact Nat.lt_succ_self n⟩
        exact hsign_gap (n + 1) (by omega) x
          ⟨by rw [hpm]; exact hx.1, by rw [← hm_eq, hp_last]; exact hx_lt⟩
  have hright_u : ∀ x ∈ Set.Ioc (zeros ⟨n, Nat.lt_succ_self n⟩) ℓ,
      0 < (-1 : ℝ) ^ (n + 1) * robinTrial σ d b lam x := fun x hx ↦ by
    have hyx := hright_y x hx
    dsimp only [y] at hyx; rw [liouvilleGauge_apply] at hyx
    have hmul : Real.exp (b * x / (2 * d)) *
        ((-1 : ℝ) ^ (n + 1) * robinTrial σ d b lam x) > 0 := by linarith
    exact pos_of_mul_pos_right hmul (Real.exp_pos _).le
  have hu_cd := contDiff_robinTrial σ d b lam
  have hu'_ne : ∀ i : Fin (n + 1), deriv (robinTrial σ d b lam) (zeros i) ≠ 0 := by
    intro i hdz
    have hdu :=
      deriv_liouvilleGaugeInv (b := b) hd.ne' (hy_cd.differentiable (by norm_num) (zeros i))
    have hfn_eq : liouvilleGaugeInv d b y = robinTrial σ d b lam :=
      liouvilleGaugeInv_liouvilleGauge d b (robinTrial σ d b lam)
    have hti := ht_mem ⟨i.val, by rw [hm_eq]; exact i.isLt⟩
    rw [hfn_eq, hti.2, mul_zero, sub_zero, hdz] at hdu
    exact hy'_ne (zeros i) (Set.Ioo_subset_Icc_self hti.1)
      hti.2 ((mul_eq_zero.mp hdu.symm).resolve_left (Real.exp_ne_zero _))
  have hderiv_first_neg : deriv (robinTrial σ d b lam) (zeros 0) < 0 := by
    have hlim : Filter.Tendsto (slope (fun t ↦ -robinTrial σ d b lam t) (zeros 0))
        (nhdsWithin (zeros 0) (Set.Ioo 0 (zeros 0)))
        (nhds (-deriv (robinTrial σ d b lam) (zeros 0))) :=
      ((hu_cd.differentiable (by norm_num) (zeros 0)).hasDerivAt.neg).tendsto_slope.mono_left
        (nhdsWithin_mono _ fun _ hx ↦ hx.2.ne)
    have hnebot : (nhdsWithin (zeros 0) (Set.Ioo 0 (zeros 0))).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp <| by
        rw [closure_Ioo hz0_pos.ne]; exact ⟨hz0_pos.le, le_rfl⟩
    have hge : 0 ≤ -deriv (robinTrial σ d b lam) (zeros 0) :=
      ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦ by
        rw [slope_def_field, hz_eq 0, neg_zero, sub_zero]
        exact div_nonneg_of_nonpos (neg_nonpos.mpr (hleft_u t ⟨ht.1.le, ht.2⟩).le)
          (sub_nonpos.mpr ht.2.le))
    exact lt_of_le_of_ne (neg_nonneg.mp hge) (hu'_ne 0)
  have hderiv_last_sign : 0 < (-1 : ℝ) ^ (n + 1) * deriv (robinTrial σ d b lam)
      (zeros ⟨n, Nat.lt_succ_self n⟩) := by
    have hlim : Filter.Tendsto (slope (fun t ↦ (-1 : ℝ) ^ (n + 1) * robinTrial σ d b lam t)
        (zeros ⟨n, Nat.lt_succ_self n⟩))
        (nhdsWithin (zeros ⟨n, Nat.lt_succ_self n⟩) (Set.Ioo (zeros ⟨n, Nat.lt_succ_self n⟩) ℓ))
        (nhds ((-1 : ℝ) ^ (n + 1) *
          deriv (robinTrial σ d b lam) (zeros ⟨n, Nat.lt_succ_self n⟩))) :=
      ((hu_cd.differentiable (by norm_num) _).hasDerivAt.const_mul
        ((-1 : ℝ) ^ (n + 1))).tendsto_slope.mono_left
        (nhdsWithin_mono _ fun _ hx ↦ hx.1.ne')
    have hnebot : (nhdsWithin (zeros ⟨n, Nat.lt_succ_self n⟩)
        (Set.Ioo (zeros ⟨n, Nat.lt_succ_self n⟩) ℓ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp <| by
        rw [closure_Ioo hzn_lt.ne]; exact ⟨le_rfl, hzn_lt.le⟩
    have hge : 0 ≤ (-1 : ℝ) ^ (n + 1) * deriv (robinTrial σ d b lam)
        (zeros ⟨n, Nat.lt_succ_self n⟩) :=
      ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦ by
        rw [slope_def_field, hz_eq ⟨n, Nat.lt_succ_self n⟩, mul_zero, sub_zero]
        exact div_nonneg (hright_u t ⟨ht.1, ht.2.le⟩).le (sub_pos.mpr ht.1).le)
    exact lt_of_le_of_ne hge
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (hu'_ne ⟨n, Nat.lt_succ_self n⟩)).symm
  have hgap1 : ∃ x₁ ∈ Set.Ioo 0 ℓ, 0 < robinTrial σ d b lam x₁ :=
    ⟨zeros 0 / 2, ⟨half_pos hz0_pos, (half_lt_self hz0_pos).trans
      ((ht_mem ⟨0, by rw [hm_eq]; exact Nat.succ_pos n⟩).1.2)⟩,
      hleft_u (zeros 0 / 2) ⟨(half_pos hz0_pos).le, half_lt_self hz0_pos⟩⟩
  have hgap2 : ∃ x₂ ∈ Set.Ioo 0 ℓ, robinTrial σ d b lam x₂ < 0 := by
    have hm1 : 1 ≤ m := hm_eq ▸ Nat.succ_pos n
    have hp12 : p 1 < p 2 := hp_lt 1 hm1
    let x₂ : ℝ := (p 1 + p 2) / 2
    have hx₂_mem : x₂ ∈ Set.Ioo (p 1) (p 2) := by
      dsimp [x₂]; exact ⟨by linarith, by linarith⟩
    have hx₂_ioo : x₂ ∈ Set.Ioo 0 ℓ := by
      have hp1_pos : 0 < p 1 := by rw [hp_succ ⟨0, hm_pos⟩]; exact (ht_mem ⟨0, hm_pos⟩).1.1
      have hp2_le : p 2 ≤ ℓ := by
        rcases eq_or_lt_of_le hm1 with h1 | h1
        · have : 2 = m + 1 := by omega
          rw [this, hp_last]
        · rw [hp_succ ⟨1, h1⟩]; exact (ht_mem ⟨1, h1⟩).1.2.le
      exact ⟨hp1_pos.trans hx₂_mem.1, hx₂_mem.2.trans_le hp2_le⟩
    have hneg_y : y x₂ < 0 := by
      have h1 := hsign_gap 1 hm1 x₂ hx₂_mem
      rw [pow_one, neg_one_mul] at h1; linarith
    refine ⟨x₂, hx₂_ioo, ?_⟩
    dsimp only [y] at hneg_y; rw [liouvilleGauge_apply] at hneg_y
    exact (mul_neg_iff.mp hneg_y).elim (fun h ↦ h.2) fun h ↦ absurd (Real.exp_pos _) h.1.not_gt
  exact ⟨zeros, hz_strict, hz0_pos, hzn_lt, hz_eq, hz_mem, hleft_u, hderiv_first_neg, hright_u,
    hderiv_last_sign, hgap1, hgap2⟩

/-- Interior nodal sign change of excited outward-normal Robin trial eigenfunctions on $(0, \ell)$
for $\lambda_{n+1}^{\mathrm{D}} < \lambda < \lambda_{n+2}^{\mathrm{D}}$ with $\ell, \sigma, d > 0$.
-/
theorem robinTrial_succ_sign_change {ℓ σ d b lam : ℝ} {n : ℕ}
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hd : 0 < d)
    (hlo : dirichletEigenval1D ℓ d b (n + 1) < lam)
    (hhi : lam < dirichletEigenval1D ℓ d b (n + 2))
    (hmatch : robinMatch ℓ σ d b lam = 0) :
    (∃ x₁ ∈ Set.Ioo 0 ℓ, 0 < robinTrial σ d b lam x₁) ∧
      (∃ x₂ ∈ Set.Ioo 0 ℓ, robinTrial σ d b lam x₂ < 0) :=
  let data := robinSuccZeroData_of_match hℓ hσ hd hlo hhi hmatch
  ⟨data.gap_nonempty, data.gap_neg⟩

private lemma exists_robin_succ_root_contradiction {ℓ σ d b lam₁ lam₂ : ℝ} {n : ℕ}
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hd : 0 < d)
    (hlo₁ : dirichletEigenval1D ℓ d b (n + 1) < lam₁)
    (hhi₁ : lam₁ < dirichletEigenval1D ℓ d b (n + 2))
    (hmatch₁ : robinMatch ℓ σ d b lam₁ = 0)
    (hlo₂ : dirichletEigenval1D ℓ d b (n + 1) < lam₂)
    (hhi₂ : lam₂ < dirichletEigenval1D ℓ d b (n + 2))
    (hmatch₂ : robinMatch ℓ σ d b lam₂ = 0)
    (hlt : lam₁ < lam₂) : False := by
  let data₁ := robinSuccZeroData_of_match hℓ hσ hd hlo₁ hhi₁ hmatch₁
  let data₂ := robinSuccZeroData_of_match hℓ hσ hd hlo₂ hhi₂ hmatch₂
  let u₁ := robinTrial σ d b lam₁
  let u₂ := robinTrial σ d b lam₂
  have hu₂_cd := contDiff_robinTrial σ d b lam₂
  obtain ⟨hw0, hwℓ⟩ := robinTrial_wronskian_end_eq_zero hσ.ne' hmatch₁ hmatch₂
  -- 1. Zero of u₂ in (0, data₁.zeros 0)
  have hs0 : ∃ s ∈ Set.Ioo 0 (data₁.zeros 0), u₂ s = 0 := by
    by_contra hno
    have hpos_ioo : ∀ x ∈ Set.Ioo 0 (data₁.zeros 0), 0 < u₂ x := fun x hx ↦ by
      by_contra! hle
      obtain ⟨w, hw, hw0_eq⟩ := intermediate_value_Icc' hx.1.le hu₂_cd.continuous.continuousOn
        ⟨hle, by change 0 ≤ robinTrial σ d b lam₂ 0; rw [robinTrial_zero]; exact hσ.le⟩
      rcases eq_or_lt_of_le hw.1 with rfl | hw0_pos
      · have h0 : u₂ 0 = σ := robinTrial_zero σ d b lam₂; linarith
      · exact hno ⟨w, ⟨hw0_pos, hw.2.trans_lt hx.2⟩, hw0_eq⟩
    have hu₂_t0_nonneg : 0 ≤ u₂ (data₁.zeros 0) := by
      have hlim : Filter.Tendsto u₂ (nhdsWithin (data₁.zeros 0) (Set.Ioo 0 (data₁.zeros 0)))
          (nhds (u₂ (data₁.zeros 0))) :=
        (hu₂_cd.continuous.tendsto (data₁.zeros 0)).mono_left nhdsWithin_le_nhds
      have hnebot : (nhdsWithin (data₁.zeros 0) (Set.Ioo 0 (data₁.zeros 0))).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp <| by
          rw [closure_Ioo data₁.pos_zero.ne]; exact ⟨data₁.pos_zero.le, le_rfl⟩
      exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun x hx ↦ (hpos_ioo x hx).le)
    have hsub_pos := robinTrial_wronskian_sub_pos (σ := σ) (d := d) (b := b) hd data₁.pos_zero hlt
      (fun x hx ↦ by
        rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
        · rw [robinTrial_zero, robinTrial_zero]; positivity
        · rcases eq_or_lt_of_le hx.2 with hx_eq | hx_lt
          · rw [hx_eq, data₁.eq_zero 0, zero_mul]
          · exact mul_nonneg (data₁.left_pos x ⟨hx_pos.le, hx_lt⟩).le
              (hpos_ioo x ⟨hx_pos, hx_lt⟩).le)
      ⟨0, ⟨le_rfl, data₁.pos_zero.le⟩, by
        rw [robinTrial_zero, robinTrial_zero]; exact mul_ne_zero hσ.ne' hσ.ne'⟩
    dsimp only at hsub_pos
    rw [hw0, mul_zero, zero_sub] at hsub_pos
    have hE_t0 : Real.exp (b * data₁.zeros 0 / d) *
        TauCeti.scalarWronskian u₁ (deriv u₁) u₂ (deriv u₂) (data₁.zeros 0) =
        Real.exp (b * data₁.zeros 0 / d) * (-(deriv u₁ (data₁.zeros 0))) *
          u₂ (data₁.zeros 0) := by
      dsimp only [u₁]
      rw [TauCeti.scalarWronskian_apply, data₁.eq_zero 0, zero_mul, zero_sub]; ring
    have hd_neg := data₁.deriv_first_neg
    have hnonneg : 0 ≤ Real.exp (b * data₁.zeros 0 / d) *
        TauCeti.scalarWronskian u₁ (deriv u₁) u₂ (deriv u₂) (data₁.zeros 0) := by
      rw [hE_t0]; have h1 : 0 < -(deriv u₁ (data₁.zeros 0)) := neg_pos.mpr hd_neg; positivity
    linarith
  -- 2. Zero of u₂ in each (data₁.zeros i, data₁.zeros (i+1))
  have hmid : ∀ i : Fin n, ∃ s ∈ Set.Ioo (data₁.zeros ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (data₁.zeros ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), u₂ s = 0 := by
    intro i
    let a_i := data₁.zeros ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let b_i := data₁.zeros ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hab : a_i < b_i := data₁.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val))
    set μ₁ : ℝ := lam₁ / d - b ^ 2 / (4 * d ^ 2)
    set μ₂ : ℝ := lam₂ / d - b ^ 2 / (4 * d ^ 2)
    have hμ_lt : μ₁ < μ₂ := by dsimp only [μ₁, μ₂]; gcongr
    let y₁ := liouvilleGauge d b u₁
    let y₂ := liouvilleGauge d b u₂
    have hy₁_cd := contDiff_liouvilleGauge (contDiff_robinTrial σ d b lam₁) d b
    have hy₁_a : y₁ a_i = 0 := by
      dsimp only [y₁, u₁]
      rw [liouvilleGauge_apply, data₁.eq_zero ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, mul_zero]
    have hy₁_b : y₁ b_i = 0 := by
      dsimp only [y₁, u₁]
      rw [liouvilleGauge_apply, data₁.eq_zero ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, mul_zero]
    have hy₁_sl := isSturmLiouvilleSolOn_robinTrialGauge (σ := σ) (b := b) (lam := lam₁) hd
      (Set.Icc 0 ℓ)
    have ha_mem : a_i ∈ Set.Icc 0 ℓ :=
      ⟨data₁.pos_zero.le.trans (data₁.strictMono.monotone (Fin.zero_le _)),
        (data₁.strictMono.monotone (Fin.le_last _)).trans data₁.lt_len.le⟩
    have hb_mem : b_i ∈ Set.Icc 0 ℓ :=
      ⟨data₁.pos_zero.le.trans (data₁.strictMono.monotone (Fin.zero_le _)),
        (data₁.strictMono.monotone (Fin.le_last _)).trans data₁.lt_len.le⟩
    have hsub : Set.Icc a_i b_i ⊆ Set.Icc 0 ℓ :=
      fun s hs ↦ ⟨ha_mem.1.trans hs.1, hs.2.trans hb_mem.2⟩
    have hy₁_nontriv : ∃ s ∈ Set.Icc a_i b_i, y₁ s ≠ 0 := by
      by_contra hall; push Not at hall
      have hdv : HasDerivWithinAt y₁ 0 (Set.Icc a_i b_i) a_i :=
        (hasDerivWithinAt_const a_i (Set.Icc a_i b_i) (0 : ℝ)).congr (fun s hs ↦ hall s hs)
          (hall a_i ⟨le_rfl, hab.le⟩)
      have hdv' : HasDerivWithinAt y₁ (deriv y₁ a_i) (Set.Icc a_i b_i) a_i :=
        (hy₁_cd.differentiable (by norm_num) a_i).hasDerivAt.hasDerivWithinAt
      have hu := uniqueDiffOn_Icc hab a_i ⟨le_rfl, hab.le⟩
      have hdz : deriv y₁ a_i = 0 := (hdv'.derivWithin hu).symm.trans (hdv.derivWithin hu)
      exact ODE.quasiDeriv_ne_zero_of_eq_zero continuousOn_const continuousOn_const hy₁_sl
        ⟨0, ⟨le_rfl, hℓ.le⟩, by rw [liouvilleGauge_robinTrial_zero]; exact hσ.ne'⟩ ha_mem hy₁_a hdz
    obtain ⟨s_nz, hs_nz_mem, hs_nz_ne⟩ := hy₁_nontriv
    obtain ⟨r, hr_mem, hr_y2⟩ := ODE.exists_mem_Ioo_eq_zero_of_lt_q hab continuousOn_const
      continuousOn_const continuousOn_const continuousOn_const (fun _ _ ↦ le_rfl)
      (fun _ _ ↦ hμ_lt.le) (hy₁_sl.mono hsub)
      (isSturmLiouvilleSolOn_robinTrialGauge (σ := σ) (b := b) (lam := lam₂) hd (Set.Icc a_i b_i))
      hy₁_a hy₁_b ⟨s_nz, hs_nz_mem, hμ_lt, hs_nz_ne⟩
    rw [liouvilleGauge_apply] at hr_y2
    exact ⟨r, hr_mem, (mul_eq_zero.mp hr_y2).resolve_left (Real.exp_ne_zero _)⟩
  -- 3. Zero of u₂ in (data₁.zeros ⟨n, _⟩, ℓ)
  have hsn1 : ∃ s ∈ Set.Ioo (data₁.zeros ⟨n, Nat.lt_succ_self n⟩) ℓ, u₂ s = 0 := by
    let tn := data₁.zeros ⟨n, Nat.lt_succ_self n⟩
    have htn_lt : tn < ℓ := data₁.lt_len
    have hu₂_ℓ_sign : 0 < (-1 : ℝ) ^ (n + 1) * u₂ ℓ :=
      robinTrial_end_mul_pos_succ hℓ hσ hd hlo₂ hhi₂ hmatch₂
    by_contra hno
    have hpos_ioo : ∀ x ∈ Set.Ioo tn ℓ, 0 < (-1 : ℝ) ^ (n + 1) * u₂ x := fun x hx ↦ by
      by_contra! hle
      obtain ⟨w, hw, hw0_eq⟩ := intermediate_value_Icc hx.2.le
        (continuous_const.mul hu₂_cd.continuous).continuousOn ⟨hle, hu₂_ℓ_sign.le⟩
      dsimp only [Pi.mul_apply] at hw0_eq
      rcases eq_or_lt_of_le hw.2 with rfl | hw_lt
      · linarith
      · exact hno ⟨w, ⟨hx.1.trans_le hw.1, hw_lt⟩, (mul_eq_zero.mp hw0_eq).resolve_left
          (pow_ne_zero _ (by norm_num))⟩
    have hu₂_tn_nonneg : 0 ≤ (-1 : ℝ) ^ (n + 1) * u₂ tn := by
      have hlim : Filter.Tendsto (fun x ↦ (-1 : ℝ) ^ (n + 1) * u₂ x)
          (nhdsWithin tn (Set.Ioo tn ℓ)) (nhds ((-1 : ℝ) ^ (n + 1) * u₂ tn)) :=
        ((continuous_const.mul hu₂_cd.continuous).tendsto tn).mono_left nhdsWithin_le_nhds
      have hnebot : (nhdsWithin tn (Set.Ioo tn ℓ)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp <| by
          rw [closure_Ioo htn_lt.ne]; exact ⟨le_rfl, htn_lt.le⟩
      exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun x hx ↦ (hpos_ioo x hx).le)
    have hsub_pos := robinTrial_wronskian_sub_pos (σ := σ) (d := d) (b := b) hd htn_lt hlt
      (fun x hx ↦ by
        rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
        · rw [data₁.eq_zero ⟨n, Nat.lt_succ_self n⟩, zero_mul]
        · have h1 := data₁.right_sign x ⟨hx_gt, hx.2⟩
          have h2 : 0 < (-1 : ℝ) ^ (n + 1) * u₂ x := by
            rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
            · exact hu₂_ℓ_sign
            · exact hpos_ioo x ⟨hx_gt, hx_lt⟩
          have hsq : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
          have hprod : u₁ x * u₂ x =
              ((-1 : ℝ) ^ (n + 1) * u₁ x) * ((-1 : ℝ) ^ (n + 1) * u₂ x) := by
            linear_combination (u₁ x * u₂ x) * hsq.symm
          exact hprod ▸ (mul_pos h1 h2).le)
      ⟨ℓ, ⟨htn_lt.le, le_rfl⟩, by
        have h1 := data₁.right_sign ℓ ⟨htn_lt, le_rfl⟩
        exact mul_ne_zero (fun h0 ↦ by rw [h0, mul_zero] at h1; exact h1.false)
          (fun h0 ↦ by
            dsimp only [u₂] at hu₂_ℓ_sign
            rw [h0, mul_zero] at hu₂_ℓ_sign
            exact hu₂_ℓ_sign.false)⟩
    dsimp only at hsub_pos
    rw [hwℓ, mul_zero, sub_zero] at hsub_pos
    have hsq : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hE_tn : Real.exp (b * tn / d) *
        TauCeti.scalarWronskian u₁ (deriv u₁) u₂ (deriv u₂) tn =
        -Real.exp (b * tn / d) * ((-1 : ℝ) ^ (n + 1) * deriv u₁ tn) *
          ((-1 : ℝ) ^ (n + 1) * u₂ tn) := by
      dsimp only [u₁]
      rw [TauCeti.scalarWronskian_apply, data₁.eq_zero ⟨n, Nat.lt_succ_self n⟩, zero_mul, zero_sub]
      calc Real.exp (b * tn / d) * -(deriv (robinTrial σ d b lam₁) tn * u₂ tn)
          = -Real.exp (b * tn / d) * (1 * (deriv (robinTrial σ d b lam₁) tn * u₂ tn)) := by ring
        _ = -Real.exp (b * tn / d) * (((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1)) *
              (deriv (robinTrial σ d b lam₁) tn * u₂ tn)) := by rw [hsq]
        _ = -Real.exp (b * tn / d) * ((-1 : ℝ) ^ (n + 1) * deriv (robinTrial σ d b lam₁) tn) *
              ((-1 : ℝ) ^ (n + 1) * u₂ tn) := by ring
    have hd_pos := data₁.deriv_last_sign
    have hE_nonpos : Real.exp (b * tn / d) *
        TauCeti.scalarWronskian u₁ (deriv u₁) u₂ (deriv u₂) tn ≤ 0 := by
      rw [hE_tn]
      have hprod : 0 ≤ Real.exp (b * tn / d) * ((-1 : ℝ) ^ (n + 1) * deriv u₁ tn) *
          ((-1 : ℝ) ^ (n + 1) * u₂ tn) := by positivity
      linarith
    linarith
  -- 4. Map n + 2 strictly increasing interior zeros of u₂ into Fin (n + 1) for contradiction
  obtain ⟨s₀, hs₀_mem, hs₀_zero⟩ := hs0
  choose s_mid hs_mid_mem hs_mid_zero using hmid
  obtain ⟨s_last, hs_last_mem, hs_last_zero⟩ := hsn1
  let f : Fin (n + 2) → ℝ := fun k ↦
    if hk0 : k.val = 0 then s₀
    else if hkn : k.val ≤ n then s_mid ⟨k.val - 1, by omega⟩
    else s_last
  have hf_ioo : ∀ k : Fin (n + 2), f k ∈ Set.Ioo 0 ℓ := fun k ↦ by
    dsimp only [f]
    split_ifs with h0 hkn
    · exact ⟨hs₀_mem.1, hs₀_mem.2.trans
        ((data₁.strictMono.monotone (Fin.zero_le _)).trans_lt data₁.lt_len)⟩
    · have hk1 : k.val - 1 < n := by omega
      have ha := (data₁.pos_zero.trans_le
        (data₁.strictMono.monotone (Fin.zero_le _))).trans (hs_mid_mem ⟨k.val - 1, hk1⟩).1
      have hmid_mem := hs_mid_mem ⟨k.val - 1, hk1⟩
      have hb := lt_trans hmid_mem.2
        ((data₁.strictMono.monotone (Fin.le_last _)).trans_lt data₁.lt_len)
      exact ⟨ha, hb⟩
    · exact ⟨(data₁.pos_zero.trans_le
        (data₁.strictMono.monotone (Fin.zero_le _))).trans hs_last_mem.1, hs_last_mem.2⟩
  have hf_zero : ∀ k : Fin (n + 2), u₂ (f k) = 0 := fun k ↦ by
    dsimp only [f]
    split_ifs with h0 hkn
    · exact hs₀_zero
    · exact hs_mid_zero ⟨k.val - 1, by omega⟩
    · exact hs_last_zero
  have hf_mono : StrictMono f := by
    intro k₁ k₂ hlt_k
    have hk_lt : k₁.val < k₂.val := hlt_k
    dsimp only [f]
    split_ifs with h10 h1n h20 h2n
    · omega
    · exact hs₀_mem.2.trans_le ((data₁.strictMono.monotone (Fin.zero_le _)).trans
        (hs_mid_mem ⟨k₂.val - 1, by omega⟩).1.le)
    · exact hs₀_mem.2.trans_le ((data₁.strictMono.monotone (Fin.zero_le _)).trans
        hs_last_mem.1.le)
    · omega
    · have hk1 : k₁.val - 1 < n := by omega
      have hk2 : k₂.val - 1 < n := by omega
      have hm1 := (hs_mid_mem ⟨k₁.val - 1, hk1⟩).2
      have hm2 := (hs_mid_mem ⟨k₂.val - 1, hk2⟩).1
      exact hm1.trans_le ((data₁.strictMono.monotone
        (Fin.mk_le_mk.mpr (show (k₁.val - 1) + 1 ≤ k₂.val - 1 by omega))).trans hm2.le)
    · have hk1 : k₁.val - 1 < n := by omega
      have hm1 := (hs_mid_mem ⟨k₁.val - 1, hk1⟩).2
      exact hm1.trans_le ((data₁.strictMono.monotone
        (Fin.mk_le_mk.mpr (show (k₁.val - 1) + 1 ≤ n by omega))).trans hs_last_mem.1.le)
    · omega
    · omega
    · omega
  let g : Fin (n + 2) → Fin (n + 1) :=
    fun k ↦ Classical.choose (data₂.mem_zeros (f k) (hf_ioo k) (hf_zero k))
  have hg_inj : Function.Injective g := fun k₁ k₂ hgeq ↦ by
    have h1 := Classical.choose_spec (data₂.mem_zeros (f k₁) (hf_ioo k₁) (hf_zero k₁))
    have h2 := Classical.choose_spec (data₂.mem_zeros (f k₂) (hf_ioo k₂) (hf_zero k₂))
    exact hf_mono.injective (h1.symm.trans ((congrArg data₂.zeros hgeq).trans h2))
  have hcard := Fintype.card_le_of_injective g hg_inj
  simp only [Fintype.card_fin] at hcard; omega

/-- Unique existence of the excited outward-normal Robin eigenvalue in each spectral gap
$(\lambda_{n+1}^{\mathrm{D}}(\ell, d, b), \lambda_{n+2}^{\mathrm{D}}(\ell, d, b))$ ($n \in
\mathbb{N}$) when $\ell, \sigma, d > 0$. -/
theorem existsUnique_robinMatch_zero_Ioo_succ {ℓ σ d b : ℝ}
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hd : 0 < d) (n : ℕ) :
    ∃! lam : ℝ, lam ∈ Set.Ioo (dirichletEigenval1D ℓ d b (n + 1))
      (dirichletEigenval1D ℓ d b (n + 2)) ∧ robinMatch ℓ σ d b lam = 0 := by
  obtain ⟨lam₀, hlo₀, hhi₀, hmatch₀⟩ := exists_robinMatch_zero_Ioo_succ (b := b) hℓ hσ hd n
  refine ⟨lam₀, ⟨⟨hlo₀, hhi₀⟩, hmatch₀⟩, fun lam ⟨⟨hlo, hhi⟩, hmatch⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact exists_robin_succ_root_contradiction hℓ hσ hd hlo hhi hmatch hlo₀ hhi₀ hmatch₀ hlt
  · exact exists_robin_succ_root_contradiction hℓ hσ hd hlo₀ hhi₀ hmatch₀ hlo hhi hmatch hlt

end SturmLiouville

end
