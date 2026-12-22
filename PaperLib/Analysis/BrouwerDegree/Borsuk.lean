module

public import PaperLib.Analysis.BrouwerDegree.Basic

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Calculus.Sard.OutermostStratum

/-!
# Borsuk's Odd-Degree Theorem

This module proves **Borsuk's odd-degree theorem** (`BrouwerDegree.brouwerDegree_odd_of_odd_on`)
and its nonvanishing corollary (`BrouwerDegree.brouwerDegree_ne_zero_of_odd_on`) for continuous maps
on the closure of a bounded symmetric open neighborhood of `0` in any finite-dimensional real
normed space that are odd on the boundary and avoid `0` there.

The proof treats `Subsingleton E` directly (`brouwerDegree f Ω 0 = 1`), reduces `Nontrivial E` to
`EuclideanSpace ℝ (Fin d)` via `ContinuousLinearEquiv.ofFinrankEq`, replaces `f` by its global
oddification `f_odd`, approximates `f_odd` uniformly on `closure Ω` by a smooth odd map via
Stone--Weierstrass (`ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints`),
blends with the identity on a small ball around `0` using `Real.smoothTransition`, perturbs
inductively along the coordinate strata `{x | x k ≠ 0}` via Morse--Sard
(`TauCeti.interior_image_criticalPoints_eq_empty`) to achieve regularity at all zeros while
preserving oddness and regularity near `0` and on prior strata, and evaluates the resulting regular
degree via `TauCeti.brouwerDegree_eq_sum_sign_det` by pairing nonzero zeros `{x, -x}`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `BrouwerDegree.brouwerDegree_odd_of_odd_on`: the Brouwer degree at `0` of a boundary-odd map on a
  bounded symmetric open neighborhood of `0` is odd.
- `BrouwerDegree.brouwerDegree_ne_zero_of_odd_on`: every such map has nonzero Brouwer degree at `0`.

## References

* Liejun Shen, Marco Squassina, Xiaoyu Zeng, *Infinitely many solutions for a class of
  fractional Schrodinger equations coupled with neutral scalar field*, arXiv:2402.12006 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Module Set TopologicalSpace Topology
open scoped ContDiff

namespace BrouwerDegree

section Helpers

private lemma exists_pos_norm_le_on_frontier {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] {U : Set E₀} (hU_bdd : Bornology.IsBounded U)
    {f : E₀ → E₀} (hf : ContinuousOn f (closure U)) (hfr : (0 : E₀) ∉ f '' frontier U) :
    ∃ γ > 0, ∀ x ∈ frontier U, γ ≤ ‖f x‖ := by
  by_cases hne : (frontier U).Nonempty
  · have hcomp : IsCompact (frontier U) :=
      hU_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    have hcont : ContinuousOn (fun x ↦ ‖f x‖) (frontier U) :=
      continuous_norm.comp_continuousOn (hf.mono frontier_subset_closure)
    obtain ⟨x₀, hx₀, hmin⟩ := hcomp.exists_isMinOn hne hcont
    have hne0 : f x₀ ≠ 0 := fun h0 ↦ hfr ⟨x₀, hx₀, h0⟩
    exact ⟨‖f x₀‖, norm_pos_iff.2 hne0, fun x hx ↦ hmin hx⟩
  · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    exact absurd ⟨x, hx⟩ hne

private lemma exists_contDiff_approx_euclidean {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU_bdd : Bornology.IsBounded U) {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousOn f (closure U)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ ⊤ g ∧ ∀ x ∈ closure U, ‖g x - f x‖ < ε := by
  let M_d := EuclideanSpace ℝ (Fin d)
  let K : Set M_d := closure U
  have : CompactSpace K := isCompact_iff_compactSpace.1 hU_bdd.isCompact_closure
  let A : Subalgebra ℝ C(↥K, ℝ) :=
    { carrier := {φ : C(↥K, ℝ) | ∃ ψ : M_d → ℝ, ContDiff ℝ ⊤ ψ ∧ ∀ x : K, φ x = ψ x.val}
      mul_mem' := by
        rintro φ₁ φ₂ ⟨ψ₁, hψ₁, h₁⟩ ⟨ψ₂, hψ₂, h₂⟩
        exact ⟨ψ₁ * ψ₂, hψ₁.mul hψ₂, fun x ↦ by simp [h₁ x, h₂ x]⟩
      one_mem' := ⟨fun _ ↦ 1, contDiff_const, fun _ ↦ rfl⟩
      add_mem' := by
        rintro φ₁ φ₂ ⟨ψ₁, hψ₁, h₁⟩ ⟨ψ₂, hψ₂, h₂⟩
        exact ⟨ψ₁ + ψ₂, hψ₁.add hψ₂, fun x ↦ by simp [h₁ x, h₂ x]⟩
      zero_mem' := ⟨fun _ ↦ 0, contDiff_const, fun _ ↦ rfl⟩
      algebraMap_mem' := fun r ↦ ⟨fun _ ↦ r, contDiff_const, fun _ ↦ rfl⟩ }
  have hA_sep : A.SeparatesPoints := by
    intro x y hxy
    have hne : (x : M_d) ≠ (y : M_d) := Subtype.coe_ne_coe.mpr hxy
    have hcoord : ∃ i : Fin d, x.val i ≠ y.val i := by
      by_contra! hall
      exact hne (WithLp.equiv 2 (Fin d → ℝ) |>.injective (funext hall))
    obtain ⟨i, hi⟩ := hcoord
    let π : M_d →L[ℝ] ℝ := EuclideanSpace.proj i
    let φ : C(↥K, ℝ) := ⟨fun z ↦ π z.val, π.continuous.comp continuous_subtypeVal⟩
    refine ⟨⇑φ, ⟨φ, ⟨π, π.contDiff, fun _ ↦ rfl⟩, rfl⟩, hi⟩
  let δ : ℝ := ε / ((d : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hfK : Continuous (K.domRestrict f) := hf.domRestrict
  have happrox : ∀ i : Fin d, ∃ ψ : M_d → ℝ,
      ContDiff ℝ ⊤ ψ ∧ ∀ x : K, ‖ψ x.val - f x.val i‖ < δ := by
    intro i
    let fi : C(↥K, ℝ) :=
      ⟨fun x : K ↦ f x.val i, (EuclideanSpace.proj i).continuous.comp hfK⟩
    obtain ⟨gi, hgi⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A hA_sep fi δ hδ
    obtain ⟨ψ, hψ_cd, hψ_eq⟩ := gi.property
    refine ⟨ψ, hψ_cd, fun x ↦ ?_⟩
    have hx := (ContinuousMap.norm_lt_iff _ hδ).1 hgi x
    have hsub : (gi : C(↥K, ℝ)) x - fi x = ψ x.val - f x.val i := by
      rw [hψ_eq x]
      rfl
    rwa [sub_apply, hsub] at hx
  choose ψ hψ_cd hψ_close using happrox
  let g : M_d → M_d := fun x ↦ WithLp.toLp 2 (fun i ↦ ψ i x)
  have hg_cd : ContDiff ℝ ⊤ g := by
    have hpi : ContDiff ℝ ⊤ (fun x (i : Fin d) ↦ ψ i x) := contDiff_pi.2 hψ_cd
    exact (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp hpi
  refine ⟨g, hg_cd, fun x hx ↦ ?_⟩
  have hsq : ‖g x - f x‖ ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖(g x - f x) i‖ ^ 2
        ≤ ∑ _i : Fin d, δ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi : ‖ψ i x - f x i‖ < δ := hψ_close i ⟨x, hx⟩
          have hsub : (g x - f x) i = ψ i x - f x i := rfl
          rw [hsub]
          exact sq_le_sq.2 (by simpa [Real.norm_eq_abs, abs_of_pos hδ] using hi.le)
      _ = (d : ℝ) * δ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hnorm_le : ‖g x - f x‖ ≤ √(d : ℝ) * δ := by
    rw [← Real.sqrt_sq (norm_nonneg (g x - f x))]
    refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hδ.le]
  have hsqrt_lt : √(d : ℝ) < (d : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  calc ‖g x - f x‖ ≤ √(d : ℝ) * δ := hnorm_le
    _ < ((d : ℝ) + 1) * δ := mul_lt_mul_of_pos_right hsqrt_lt hδ
    _ = ε := by dsimp only [δ]; field_simp

private lemma mem_closure_neg {E : Type*} [NormedAddCommGroup E] {Ω : Set E}
    (hΩ_symm : ∀ x ∈ Ω, -x ∈ Ω) {x : E} (hx : x ∈ closure Ω) : -x ∈ closure Ω := by
  have himg : (Homeomorph.neg E) '' Ω ⊆ Ω := by
    rintro _ ⟨y, hy, rfl⟩
    exact hΩ_symm y hy
  have hcl : -x ∈ (Homeomorph.neg E) '' closure Ω := ⟨x, hx, rfl⟩
  rw [(Homeomorph.neg E).image_closure Ω] at hcl
  exact closure_mono himg hcl

private lemma exists_contDiff_odd_approx_blend {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_symm : ∀ x ∈ Ω, -x ∈ Ω)
    {f_odd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_cont : ContinuousOn f_odd (closure Ω)) (hf_odd : ∀ x, f_odd (-x) = -f_odd x)
    {γ δ₀ : ℝ} (hγ : 0 < γ) (hδ₀ : 0 < δ₀) (hball : closedBall (0 : EuclideanSpace ℝ (Fin d))
      (4 * δ₀) ⊆ Ω) :
    ∃ h₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ ∞ h₀ ∧ (∀ x, h₀ (-x) = -h₀ x) ∧
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ₀, h₀ x = x) ∧
        (∀ x ∈ frontier Ω, ‖h₀ x - f_odd x‖ < γ / 4) := by
  let M_d := EuclideanSpace ℝ (Fin d)
  obtain ⟨g, hg_cd, hg_close⟩ := exists_contDiff_approx_euclidean hΩ_bdd hf_cont (by positivity :
    0 < γ / 4)
  have hg_cd_inf : ContDiff ℝ ∞ g := hg_cd.of_le le_top
  let g_odd : M_d → M_d := fun x ↦ (1 / 2 : ℝ) • (g x - g (-x))
  have hg_odd_cd : ContDiff ℝ ∞ g_odd :=
    (hg_cd_inf.sub (hg_cd_inf.comp contDiff_neg)).const_smul (1 / 2 : ℝ)
  have hg_odd_symm : ∀ x, g_odd (-x) = -g_odd x := by
    intro x
    simp only [g_odd, neg_neg]
    module
  have hg_odd_close : ∀ x ∈ closure Ω, ‖g_odd x - f_odd x‖ < γ / 4 := by
    intro x hx
    have hnx : -x ∈ closure Ω := mem_closure_neg hΩ_symm hx
    have hdiff : g_odd x - f_odd x =
        (1 / 2 : ℝ) • ((g x - f_odd x) - (g (-x) - f_odd (-x))) := by
      dsimp only [g_odd]
      rw [hf_odd x]
      module
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc (1 / 2 : ℝ) * ‖(g x - f_odd x) - (g (-x) - f_odd (-x))‖
        ≤ (1 / 2 : ℝ) * (‖g x - f_odd x‖ + ‖g (-x) - f_odd (-x)‖) := by
          gcongr; exact norm_sub_le _ _
      _ < (1 / 2 : ℝ) * (γ / 4 + γ / 4) := by
          gcongr <;> [exact hg_close x hx; exact hg_close (-x) hnx]
      _ = γ / 4 := by ring
  let normSq : M_d → ℝ := fun x ↦ ∑ i : Fin d, (x i) ^ 2
  have hnormSq_eq : ∀ x : M_d, normSq x = ‖x‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hnormSq_cd : ContDiff ℝ ∞ normSq := by
    refine ContDiff.sum fun i _ ↦ ?_
    exact (((EuclideanSpace.proj i : M_d →L[ℝ] ℝ).contDiff).pow 2).of_le le_top
  have hnormSq_even : ∀ x : M_d, normSq (-x) = normSq x := by
    intro x
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (-x i) ^ 2 = (x i) ^ 2
    ring
  let χ : M_d → ℝ := fun x ↦ Real.smoothTransition ((normSq x - δ₀ ^ 2) / (3 * δ₀ ^ 2))
  have hχ_cd : ContDiff ℝ ∞ χ := by
    have hst : ContDiff ℝ ∞ Real.smoothTransition :=
      Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
    exact hst.comp ((hnormSq_cd.sub contDiff_const).div_const (3 * δ₀ ^ 2))
  have hχ_even : ∀ x : M_d, χ (-x) = χ x := fun x ↦ by simp only [χ, hnormSq_even]
  have hχ_ball : ∀ x ∈ ball (0 : M_d) δ₀, χ x = 0 := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    refine Real.smoothTransition.zero_of_nonpos ?_
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    rw [hnormSq_eq]
    nlinarith [norm_nonneg x]
  have hχ_out : ∀ x : M_d, 2 * δ₀ ≤ ‖x‖ → χ x = 1 := by
    intro x hx
    refine Real.smoothTransition.one_of_one_le ?_
    rw [one_le_div (by positivity), hnormSq_eq]
    nlinarith
  let h₀ : M_d → M_d := fun x ↦ (1 - χ x) • x + χ x • g_odd x
  refine ⟨h₀, ?_, ?_, ?_, ?_⟩
  · exact ((contDiff_const.sub hχ_cd).smul contDiff_id).add (hχ_cd.smul hg_odd_cd)
  · intro x
    dsimp only [h₀]
    rw [hχ_even, hg_odd_symm]
    module
  · intro x hx
    dsimp only [h₀]
    rw [hχ_ball x hx, sub_zero, one_smul, zero_smul, add_zero]
  · intro x hx
    have hx_not_mem : x ∉ Ω := (hΩ_open.frontier_eq ▸ hx).2
    have hx_not_cb : x ∉ closedBall (0 : M_d) (4 * δ₀) := fun hcb ↦ hx_not_mem (hball hcb)
    rw [mem_closedBall_zero_iff, not_le] at hx_not_cb
    have hx_ge : 2 * δ₀ ≤ ‖x‖ := by linarith
    have hx_eq : h₀ x = g_odd x := by
      dsimp only [h₀]
      rw [hχ_out x hx_ge, sub_self, zero_smul, one_smul, zero_add]
    rw [hx_eq]
    exact hg_odd_close x (frontier_subset_closure hx)

private lemma exists_perturb_step_preserve {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsCompact A) {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hh_cd : ContDiff ℝ ∞ h) (hh_reg : ∀ x ∈ A, h x = 0 → (fderiv ℝ h x).det ≠ 0) (j : Fin d) :
    ∃ ε₀ > 0, ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ < ε₀ → ∀ x ∈ A,
      h x - (x j) • y = 0 → (fderiv ℝ (fun z ↦ h z - (z j) • y) x).det ≠ 0 := by
  let M_d := EuclideanSpace ℝ (Fin d)
  let L : M_d → M_d →L[ℝ] M_d := fun y ↦ (EuclideanSpace.proj j).smulRight y
  have hh_diff : Differentiable ℝ h := (contDiff_infty_iff_fderiv.1 hh_cd).1
  have hh_fderiv_cont : Continuous (fderiv ℝ h) := (contDiff_infty_iff_fderiv.1 hh_cd).2.continuous
  have hfderiv_eq : ∀ y x : M_d,
      fderiv ℝ (fun z ↦ h z - (z j) • y) x = fderiv ℝ h x - L y := by
    intro y x
    have hd : HasFDerivAt (fun z ↦ h z - (L y) z) (fderiv ℝ h x - L y) x :=
      (hh_diff x).hasFDerivAt.sub (L y).hasFDerivAt
    exact hd.fderiv
  by_contra! hcontra
  have hseq : ∀ n : ℕ, ∃ y : M_d, ∃ x ∈ A,
      ‖y‖ < 1 / ((n : ℝ) + 1) ∧ h x - (x j) • y = 0 ∧
        (fderiv ℝ (fun z ↦ h z - (z j) • y) x).det = 0 := by
    intro n
    obtain ⟨y, hy_norm, x, hxA, hx0, hdet0⟩ := hcontra (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨y, x, hxA, hy_norm, hx0, hdet0⟩
  choose y x hxA hy_norm hx_zero hdet_zero using hseq
  obtain ⟨x₀, hx₀A, φ, hφ_mono, hφ_lim⟩ := hA.tendsto_subseq hxA
  have hy_tendsto : Tendsto y atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n ↦ norm_nonneg (y n)) (fun n ↦ (hy_norm n).le) ?_
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hy_sub_tendsto : Tendsto (fun n ↦ y (φ n)) atTop (𝓝 0) :=
    hy_tendsto.comp hφ_mono.tendsto_atTop
  have hL_tendsto : Tendsto (fun n ↦ L (y (φ n))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
      (hy_sub_tendsto.norm.trans (by simp))
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    calc ‖L (y (φ n)) v‖ = |v j| * ‖y (φ n)‖ := by
          change ‖(v j) • y (φ n)‖ = |v j| * ‖y (φ n)‖
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖v‖ * ‖y (φ n)‖ := by
          gcongr
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
      _ = ‖y (φ n)‖ * ‖v‖ := mul_comm _ _
  have hx₀_zero : h x₀ = 0 := by
    have hval_lim : Tendsto (fun n ↦ h (x (φ n)) - (x (φ n) j) • y (φ n)) atTop
        (𝓝 (h x₀ - (x₀ j) • (0 : M_d))) :=
      (hh_cd.continuous.continuousAt.tendsto.comp hφ_lim).sub
        (((EuclideanSpace.proj j).continuous.continuousAt.tendsto.comp hφ_lim).smul
          hy_sub_tendsto)
    rw [smul_zero, sub_zero] at hval_lim
    have hconst_lim : Tendsto (fun n ↦ h (x (φ n)) - (x (φ n) j) • y (φ n)) atTop (𝓝 0) := by
      simp only [hx_zero]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hval_lim hconst_lim
  have hdet_lim : Tendsto (fun n ↦ (fderiv ℝ h (x (φ n)) - L (y (φ n))).det) atTop
      (𝓝 (fderiv ℝ h x₀ - 0).det) := by
    refine ContinuousLinearMap.continuous_det.continuousAt.tendsto.comp ?_
    exact (hh_fderiv_cont.continuousAt.tendsto.comp hφ_lim).sub hL_tendsto
  rw [sub_zero] at hdet_lim
  have hdet_const : Tendsto (fun n ↦ (fderiv ℝ h (x (φ n)) - L (y (φ n))).det) atTop (𝓝 0) := by
    have h0 : ∀ n, (fderiv ℝ h (x (φ n)) - L (y (φ n))).det = 0 := fun n ↦ by
      rw [← hfderiv_eq (y (φ n)) (x (φ n))]
      exact hdet_zero (φ n)
    simp only [h0]
    exact tendsto_const_nhds
  exact hh_reg x₀ hx₀A hx₀_zero (tendsto_nhds_unique hdet_lim hdet_const)

private lemma exists_regular_odd_approx_step {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (K : Fin d → Set (EuclideanSpace ℝ (Fin d)))
    (hK_compact : ∀ j, IsCompact (K j))
    (hK_nonzero : ∀ j, ∀ x ∈ K j, x j ≠ 0)
    {γ R_Ω : ℝ} (hγ : 0 < γ) (hR_Ω : 0 < R_Ω)
    (hR_Ω_bound : ∀ x ∈ closure Ω, ‖x‖ ≤ R_Ω)
    {k : ℕ} (hk : k < d)
    {h₀ h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {δ₀ : ℝ}
    (hh_cd : ContDiff ℝ ∞ h) (hh_odd : ∀ x, h (-x) = -h x)
    (hh_ball : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ₀, h x = x - T x)
    (hT_bound : ∀ x, ‖T x‖ ≤ ((k : ℝ) / (2 * ((d : ℝ) + 1))) * ‖x‖)
    (hh_close : ∀ x ∈ closure Ω, ‖h x - h₀ x‖ ≤ (k : ℝ) * γ / (4 * ((d : ℝ) + 1)))
    (hh_reg : ∀ j : Fin d, (j : ℕ) < k → ∀ x ∈ K j, h x = 0 → (fderiv ℝ h x).det ≠ 0) :
    ∃ (h' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (T' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      ContDiff ℝ ∞ h' ∧ (∀ x, h' (-x) = -h' x) ∧
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ₀, h' x = x - T' x) ∧
        (∀ x, ‖T' x‖ ≤ (((k + 1 : ℕ) : ℝ) / (2 * ((d : ℝ) + 1))) * ‖x‖) ∧
        (∀ x ∈ closure Ω, ‖h' x - h₀ x‖ ≤ ((k + 1 : ℕ) : ℝ) * γ / (4 * ((d : ℝ) + 1))) ∧
        (∀ j : Fin d, (j : ℕ) < k + 1 → ∀ x ∈ K j, h' x = 0 → (fderiv ℝ h' x).det ≠ 0) := by
  let M_d := EuclideanSpace ℝ (Fin d)
  let j_k : Fin d := ⟨k, hk⟩
  let A_k : Set M_d := ⋃ j ∈ {j : Fin d | (j : ℕ) < k}, K j
  have hA_k_compact : IsCompact A_k :=
    (Set.toFinite {j : Fin d | (j : ℕ) < k}).isCompact_biUnion fun j _ ↦ hK_compact j
  have hA_k_reg : ∀ x ∈ A_k, h x = 0 → (fderiv ℝ h x).det ≠ 0 := by
    intro x hx hx0
    rw [mem_iUnion₂] at hx
    rcases hx with ⟨j, hj, hxj⟩
    exact hh_reg j hj x hxj hx0
  obtain ⟨ε₀, hε₀, hε₀_prop⟩ := exists_perturb_step_preserve hA_k_compact hh_cd hA_k_reg j_k
  let ε : ℝ := min ε₀ (min (1 / (2 * ((d : ℝ) + 1))) (γ / (4 * R_Ω * ((d : ℝ) + 1))))
  have hε : 0 < ε := lt_min hε₀ (lt_min (by positivity) (by positivity))
  let O_k : Set M_d := {x : M_d | x j_k ≠ 0}
  have hO_k_open : IsOpen O_k :=
    isOpen_compl_singleton.preimage (EuclideanSpace.proj j_k).continuous
  let ψ : M_d → M_d := fun x ↦ (x j_k)⁻¹ • h x
  have hψ_cd : ∀ x ∈ O_k, ContDiffAt ℝ ∞ ψ x := fun x hx ↦
    ((EuclideanSpace.proj j_k).contDiff.contDiffAt.inv hx).smul hh_cd.contDiffAt
  have hk_sard : ((finrank ℝ M_d - finrank ℝ M_d + 1 : ℕ) : ℕ∞ω) ≤ ∞ := by
    rw [Nat.sub_self, zero_add]
    exact WithTop.coe_le_coe.2 le_top
  have hdense : Dense (ψ '' (O_k ∩ {x | ¬ Function.Surjective (fderiv ℝ ψ x)}))ᶜ :=
    interior_eq_empty_iff_dense_compl.1
      (TauCeti.interior_image_criticalPoints_eq_empty hψ_cd hk_sard)
  obtain ⟨y, hy_ball, hy_reg⟩ :=
    hdense.inter_open_nonempty (ball (0 : M_d) ε) isOpen_ball ⟨0, mem_ball_self hε⟩
  rw [mem_ball_zero_iff] at hy_ball
  have hy_lt_ε₀ : ‖y‖ < ε₀ := hy_ball.trans_le (min_le_left _ _)
  have hy_le_inv : ‖y‖ ≤ 1 / (2 * ((d : ℝ) + 1)) :=
    hy_ball.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hy_le_gam : ‖y‖ ≤ γ / (4 * R_Ω * ((d : ℝ) + 1)) :=
    hy_ball.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  let L_y : M_d →L[ℝ] M_d := (EuclideanSpace.proj j_k).smulRight y
  let h' : M_d → M_d := fun x ↦ h x - (x j_k) • y
  let T' : M_d →L[ℝ] M_d := T + L_y
  have hLy_cd : ContDiff ℝ ∞ (fun x : M_d ↦ (x j_k) • y) :=
    (L_y.contDiff : ContDiff ℝ ∞ (L_y : M_d → M_d))
  refine ⟨h', T', hh_cd.sub hLy_cd, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only [h']
    rw [hh_odd x]
    simp only [PiLp.neg_apply, neg_smul, sub_neg_eq_add]
    abel
  · intro x hx
    dsimp only [h', T']
    rw [hh_ball x hx]
    change x - T x - (x j_k) • y = x - (T x + (x j_k) • y)
    abel
  · intro x
    calc ‖T' x‖ = ‖T x + (x j_k) • y‖ := by
          change ‖T x + (x j_k) • y‖ = ‖T x + (x j_k) • y‖; rfl
      _ ≤ ‖T x‖ + ‖(x j_k) • y‖ := norm_add_le _ _
      _ ≤ ((k : ℝ) / (2 * ((d : ℝ) + 1))) * ‖x‖ + ‖x‖ * (1 / (2 * ((d : ℝ) + 1))) := by
          gcongr
          · exact hT_bound x
          · rw [norm_smul, Real.norm_eq_abs]
            refine mul_le_mul ?_ hy_le_inv (norm_nonneg _) (norm_nonneg _)
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j_k
      _ = (((k + 1 : ℕ) : ℝ) / (2 * ((d : ℝ) + 1))) * ‖x‖ := by
          push_cast
          ring
  · intro x hx
    have hstep : ‖h' x - h x‖ ≤ γ / (4 * ((d : ℝ) + 1)) := by
      have hdiff : h' x - h x = -((x j_k) • y) := by dsimp only [h']; abel
      rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs]
      have hcoord : |x j_k| ≤ R_Ω :=
        le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j_k) (hR_Ω_bound x hx)
      calc |x j_k| * ‖y‖ ≤ R_Ω * (γ / (4 * R_Ω * ((d : ℝ) + 1))) :=
            mul_le_mul hcoord hy_le_gam (norm_nonneg _) hR_Ω.le
        _ = γ / (4 * ((d : ℝ) + 1)) := by field_simp
    calc ‖h' x - h₀ x‖ = ‖(h' x - h x) + (h x - h₀ x)‖ := by abel_nf
      _ ≤ ‖h' x - h x‖ + ‖h x - h₀ x‖ := norm_add_le _ _
      _ ≤ γ / (4 * ((d : ℝ) + 1)) + (k : ℝ) * γ / (4 * ((d : ℝ) + 1)) :=
          add_le_add hstep (hh_close x hx)
      _ = ((k + 1 : ℕ) : ℝ) * γ / (4 * ((d : ℝ) + 1)) := by
          push_cast
          ring
  · intro j hj x hxj hx0
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | heq
    · have hxA : x ∈ A_k := mem_iUnion₂.2 ⟨j, hlt, hxj⟩
      exact hε₀_prop y hy_lt_ε₀ x hxA hx0
    · have hjj : j = j_k := Fin.ext heq
      subst hjj
      have hxO : x ∈ O_k := hK_nonzero j_k x hxj
      have hψx : ψ x = y := by
        dsimp only [ψ]
        have hhx : h x = (x j_k) • y := sub_eq_zero.1 hx0
        rw [hhx, smul_smul, inv_mul_cancel₀ hxO, one_smul]
      have hsurj_ψ : Function.Surjective (fderiv ℝ ψ x) := by
        by_contra hns
        exact hy_reg ⟨x, ⟨hxO, hns⟩, hψx⟩
      have hev : h' =ᶠ[𝓝 x] fun z ↦ (z j_k) • (ψ z - y) := by
        filter_upwards [hO_k_open.mem_nhds hxO] with z hz
        have hzj : z j_k ≠ 0 := hz
        dsimp only [h', ψ]
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hzj, one_smul]
      have hψ_diff : DifferentiableAt ℝ ψ x := (hψ_cd x hxO).differentiableAt (by simp)
      have hderiv_prod : HasFDerivAt (fun z ↦ (z j_k) • (ψ z - y))
          ((x j_k) • fderiv ℝ ψ x + (EuclideanSpace.proj j_k).smulRight (ψ x - y)) x :=
        (EuclideanSpace.proj j_k).hasFDerivAt.smul (hψ_diff.hasFDerivAt.sub_const y)
      rw [hψx, sub_self, ContinuousLinearMap.smulRight_zero, add_zero] at hderiv_prod
      have hderiv_h' : fderiv ℝ h' x = (x j_k) • fderiv ℝ ψ x :=
        (hderiv_prod.congr_of_eventuallyEq hev).fderiv
      have hsurj_h' : Function.Surjective (fderiv ℝ h' x) := by
        intro w
        obtain ⟨v, hv⟩ := hsurj_ψ ((x j_k)⁻¹ • w)
        refine ⟨v, ?_⟩
        simp [hderiv_h', hv, smul_smul, mul_inv_cancel₀ hxO]
      intro hdet0
      have hlt : LinearMap.range (fderiv ℝ h' x).toLinearMap < ⊤ :=
        LinearMap.range_lt_top_of_det_eq_zero hdet0
      exact hlt.ne (LinearMap.range_eq_top.2 hsurj_h')

private lemma exists_regular_odd_approx {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (K : Fin d → Set (EuclideanSpace ℝ (Fin d)))
    (hK_compact : ∀ j, IsCompact (K j))
    (hK_nonzero : ∀ j, ∀ x ∈ K j, x j ≠ 0)
    {γ R_Ω δ₀ : ℝ} (hγ : 0 < γ) (hR_Ω : 0 < R_Ω)
    (hR_Ω_bound : ∀ x ∈ closure Ω, ‖x‖ ≤ R_Ω)
    {h₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hh₀_cd : ContDiff ℝ ∞ h₀) (hh₀_odd : ∀ x, h₀ (-x) = -h₀ x)
    (hh₀_ball : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ₀, h₀ x = x) :
    ∀ m ≤ d, ∃ (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      ContDiff ℝ ∞ h ∧ (∀ x, h (-x) = -h x) ∧
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ₀, h x = x - T x) ∧
        (∀ x, ‖T x‖ ≤ ((m : ℝ) / (2 * ((d : ℝ) + 1))) * ‖x‖) ∧
        (∀ x ∈ closure Ω, ‖h x - h₀ x‖ ≤ (m : ℝ) * γ / (4 * ((d : ℝ) + 1))) ∧
        (∀ j : Fin d, (j : ℕ) < m → ∀ x ∈ K j, h x = 0 → (fderiv ℝ h x).det ≠ 0) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨h₀, 0, hh₀_cd, hh₀_odd, fun x hx ↦ ?_, fun x ↦ ?_, fun x _ ↦ ?_, fun j hj ↦ ?_⟩
    · simp [hh₀_ball x hx]
    · simp
    · simp
    · exact absurd hj (Nat.not_lt_zero _)
  | succ m ih =>
    intro hm
    obtain ⟨h, T, hh_cd, hh_odd, hh_ball, hT_bound, hh_close, hh_reg⟩ :=
      ih (Nat.le_of_succ_le hm)
    exact exists_regular_odd_approx_step Ω K hK_compact hK_nonzero hγ hR_Ω hR_Ω_bound hm
      hh_cd hh_odd hh_ball hT_bound hh_close hh_reg

private lemma fderiv_neg_eq_of_odd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → E} (hh_diff : Differentiable ℝ h) (hh_odd : ∀ z, h (-z) = -h z) (x : E) :
    fderiv ℝ h (-x) = fderiv ℝ h x := by
  have hneg : HasFDerivAt (fun z : E ↦ -z) (-ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).neg
  have hcomp : HasFDerivAt (fun z : E ↦ -h (-z))
      (-((fderiv ℝ h (-x)).comp (-ContinuousLinearMap.id ℝ E))) x :=
    ((hh_diff (-x)).hasFDerivAt.comp x hneg).neg
  have hfun : (fun z : E ↦ -h (-z)) = h := funext fun z ↦ by rw [hh_odd z, neg_neg]
  have hop : -((fderiv ℝ h (-x)).comp (-ContinuousLinearMap.id ℝ E)) = fderiv ℝ h (-x) := by
    ext v
    simp
  rw [hfun, hop] at hcomp
  exact hcomp.fderiv.symm

private lemma even_sum_of_involution {E : Type*} [AddCommGroup E] (s : E → ℤ) :
    ∀ S : Finset E, (∀ x ∈ S, -x ∈ S ∧ x ≠ -x ∧ s (-x) = s x) → Even (∑ x ∈ S, s x) := by
  classical
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    by_cases hne : S.Nonempty
    · obtain ⟨a, ha⟩ := hne
      obtain ⟨hna, hane, hsa⟩ := hS a ha
      let S' : Finset E := (S.erase a).erase (-a)
      have hna_er : -a ∈ S.erase a := Finset.mem_erase.2 ⟨hane.symm, hna⟩
      have hS'_sub : S' ⊂ S :=
        (Finset.erase_ssubset hna_er).trans (Finset.erase_ssubset ha)
      have hS'_inv : ∀ x ∈ S', -x ∈ S' ∧ x ≠ -x ∧ s (-x) = s x := by
        intro x hx
        have hx1 : x ≠ -a := (Finset.mem_erase.1 hx).1
        have hx2 : x ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
        have hxS : x ∈ S := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2
        obtain ⟨hnxS, hne_x, hsx⟩ := hS x hxS
        refine ⟨Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hnxS⟩⟩, hne_x, hsx⟩
        · intro h
          exact hx2 (by rw [← neg_neg x, h, neg_neg])
        · intro h
          exact hx1 (by rw [← neg_neg x, h])
      have heven' : Even (∑ x ∈ S', s x) := ih S' hS'_sub hS'_inv
      have hsum : ∑ x ∈ S, s x = s a + s (-a) + ∑ x ∈ S', s x := by
        rw [← Finset.add_sum_erase S s ha, ← Finset.add_sum_erase (S.erase a) s hna_er]
        ring
      rw [hsum, hsa]
      exact Even.add ⟨s a, rfl⟩ heven'
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
      exact ⟨0, rfl⟩

private theorem brouwerDegree_odd_of_odd_on_euclidean {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Ω)
    (hΩ_symm : ∀ x ∈ Ω, -x ∈ Ω)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_cont : ContinuousOn f (closure Ω))
    (hf_fr : (0 : EuclideanSpace ℝ (Fin d)) ∉ f '' frontier Ω)
    (hf_odd : ∀ x ∈ frontier Ω, f (-x) = -f x) :
    Odd (TauCeti.brouwerDegree f Ω 0) := by
  classical
  let M_d := EuclideanSpace ℝ (Fin d)
  let f_odd : M_d → M_d := fun x ↦ (1 / 2 : ℝ) • (f x - f (-x))
  have hf_neg_cont : ContinuousOn (fun x ↦ f (-x)) (closure Ω) :=
    hf_cont.comp continuous_neg.continuousOn fun x hx ↦ mem_closure_neg hΩ_symm hx
  have hf_odd_cont : ContinuousOn f_odd (closure Ω) :=
    (hf_cont.sub hf_neg_cont).const_smul (1 / 2 : ℝ)
  have hf_odd_symm : ∀ x, f_odd (-x) = -f_odd x := by
    intro x
    simp only [f_odd, neg_neg]
    module
  have hf_odd_eq_on_fr : ∀ x ∈ frontier Ω, f_odd x = f x := by
    intro x hx
    dsimp only [f_odd]
    rw [hf_odd x hx, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num
  have hf_odd_fr : (0 : M_d) ∉ f_odd '' frontier Ω := by
    rintro ⟨x, hx, hfx⟩
    rw [hf_odd_eq_on_fr x hx] at hfx
    exact hf_fr ⟨x, hx, hfx⟩
  have hdeg_f_fodd : TauCeti.brouwerDegree f Ω 0 = TauCeti.brouwerDegree f_odd Ω 0 := by
    refine TauCeti.brouwerDegree_eq_of_norm_sub_lt hΩ_open hΩ_bdd hf_cont hf_odd_cont
      fun x hx ↦ ?_
    rw [hf_odd_eq_on_fr x hx, sub_self, norm_zero, sub_zero, norm_pos_iff]
    exact fun hfx ↦ hf_fr ⟨x, hx, hfx⟩
  obtain ⟨γ, hγ, hγ_le⟩ := exists_pos_norm_le_on_frontier hΩ_bdd hf_odd_cont hf_odd_fr
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.1 (hΩ_open.mem_nhds h0)
  let δ₀ : ℝ := r₀ / 5
  have hδ₀ : 0 < δ₀ := by positivity
  have hball : closedBall (0 : M_d) (4 * δ₀) ⊆ Ω :=
    (closedBall_subset_ball (by dsimp only [δ₀]; linarith)).trans hr₀_sub
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.closure.subset_closedBall (0 : M_d)
  let R_Ω : ℝ := max R₀ 1
  have hR_Ω : 0 < R_Ω := by positivity
  have hR_Ω_bound : ∀ x ∈ closure Ω, ‖x‖ ≤ R_Ω := fun x hx ↦
    (mem_closedBall_zero_iff.1 (hR₀ hx)).trans (le_max_left R₀ 1)
  obtain ⟨h₀, hh₀_cd, hh₀_odd, hh₀_ball, hh₀_fr⟩ :=
    exists_contDiff_odd_approx_blend hΩ_open hΩ_bdd hΩ_symm hf_odd_cont hf_odd_symm hγ hδ₀ hball
  let r_c : ℝ := δ₀ / ((d : ℝ) + 1)
  have hr_c : 0 < r_c := by positivity
  let K : Fin d → Set M_d := fun j ↦ {x ∈ closure Ω | δ₀ ≤ ‖x‖ ∧ r_c ≤ |x j|}
  have hK_compact : ∀ j, IsCompact (K j) := by
    intro j
    have hclosed : IsClosed {x : M_d | δ₀ ≤ ‖x‖ ∧ r_c ≤ |x j|} := by
      change IsClosed ({x : M_d | δ₀ ≤ ‖x‖} ∩ {x : M_d | r_c ≤ |EuclideanSpace.proj j x|})
      exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_const (continuous_abs.comp (EuclideanSpace.proj j).continuous))
    exact hΩ_bdd.isCompact_closure.inter_right hclosed
  have hK_nonzero : ∀ j, ∀ x ∈ K j, x j ≠ 0 := by
    intro j x hx hxj
    have hrle : r_c ≤ |x j| := hx.2.2
    rw [hxj, abs_zero] at hrle
    linarith
  have hcover : ∀ x ∈ closure Ω, δ₀ ≤ ‖x‖ → ∃ j : Fin d, x ∈ K j := by
    intro x hx hnorm
    by_contra! hnone
    have hcoord : ∀ j : Fin d, |x j| < r_c := fun j ↦ by
      by_contra hle
      exact hnone j ⟨hx, hnorm, not_lt.1 hle⟩
    have hsq : ‖x‖ ^ 2 ≤ (d : ℝ) * r_c ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ j : Fin d, ‖x j‖ ^ 2
          ≤ ∑ _j : Fin d, r_c ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [Real.norm_eq_abs]
            exact sq_le_sq.2 (by simpa [abs_of_pos hr_c] using (hcoord j).le)
        _ = (d : ℝ) * r_c ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    have hlt_sq : (d : ℝ) * r_c ^ 2 < δ₀ ^ 2 := by
      have hd_lt : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) d]
      have hpos : 0 < δ₀ ^ 2 / ((d : ℝ) + 1) ^ 2 := by positivity
      calc (d : ℝ) * r_c ^ 2
          = (d : ℝ) * (δ₀ ^ 2 / ((d : ℝ) + 1) ^ 2) := by dsimp only [r_c]; field_simp
        _ < ((d : ℝ) + 1) ^ 2 * (δ₀ ^ 2 / ((d : ℝ) + 1) ^ 2) :=
            mul_lt_mul_of_pos_right hd_lt hpos
        _ = δ₀ ^ 2 := by field_simp
    have hδ_sq : δ₀ ^ 2 ≤ ‖x‖ ^ 2 := sq_le_sq.2 (by
      rw [abs_of_pos hδ₀, abs_of_nonneg (norm_nonneg x)]
      exact hnorm)
    linarith
  obtain ⟨h, T, hh_cd, hh_odd, hh_ball, hT_bound, hh_close, hh_reg⟩ :=
    exists_regular_odd_approx Ω K hK_compact hK_nonzero hγ hR_Ω hR_Ω_bound hh₀_cd hh₀_odd
      hh₀_ball d le_rfl
  have hT_half : ∀ x, ‖T x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
    intro x
    refine (hT_bound x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hlt_fr : ∀ x ∈ frontier Ω, ‖h x - f_odd x‖ < ‖f_odd x - 0‖ := by
    intro x hx
    rw [sub_zero]
    have h1 : ‖h x - h₀ x‖ < γ / 4 := by
      refine (hh_close x (frontier_subset_closure hx)).trans_lt ?_
      have hd_lt : (d : ℝ) * γ < ((d : ℝ) + 1) * γ := by nlinarith
      rw [div_lt_iff₀ (by positivity)]
      calc (d : ℝ) * γ < ((d : ℝ) + 1) * γ := hd_lt
        _ = (γ / 4) * (4 * ((d : ℝ) + 1)) := by ring
    calc ‖h x - f_odd x‖ = ‖(h x - h₀ x) + (h₀ x - f_odd x)‖ := by abel_nf
      _ ≤ ‖h x - h₀ x‖ + ‖h₀ x - f_odd x‖ := norm_add_le _ _
      _ < γ / 4 + γ / 4 := add_lt_add h1 (hh₀_fr x hx)
      _ < γ := by linarith
      _ ≤ ‖f_odd x‖ := hγ_le x hx
  have hdeg_fodd_h : TauCeti.brouwerDegree f_odd Ω 0 = TauCeti.brouwerDegree h Ω 0 :=
    TauCeti.brouwerDegree_eq_of_norm_sub_lt hΩ_open hΩ_bdd hf_odd_cont hh_cd.continuous.continuousOn
      hlt_fr
  have hh_fr : (0 : M_d) ∉ h '' frontier Ω := by
    rintro ⟨x, hx, hhx⟩
    have h := hlt_fr x hx
    rw [hhx, zero_sub, norm_neg, sub_zero] at h
    exact lt_irrefl _ h
  have hh_diff : Differentiable ℝ h := (contDiff_infty_iff_fderiv.1 hh_cd).1
  have hderiv_h : ∀ x ∈ Ω, h x = 0 → HasFDerivAt h (fderiv ℝ h x) x := fun x _ _ ↦
    (hh_diff x).hasFDerivAt
  have hdet_h : ∀ x ∈ Ω, h x = 0 → (fderiv ℝ h x).det ≠ 0 := by
    intro x hx hx0
    by_cases hnorm : ‖x‖ < δ₀
    · have hx_ball : x ∈ ball (0 : M_d) δ₀ := mem_ball_zero_iff.2 hnorm
      have hxT : x - T x = 0 := by rwa [← hh_ball x hx_ball]
      have hx_eq : x = T x := sub_eq_zero.1 hxT
      have hx_zero : x = 0 := by
        have hle : ‖x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
          calc ‖x‖ = ‖T x‖ := congrArg norm hx_eq
            _ ≤ (1 / 2 : ℝ) * ‖x‖ := hT_half x
        exact norm_eq_zero.1 (by linarith [norm_nonneg x])
      subst hx_zero
      have hev : h =ᶠ[𝓝 (0 : M_d)] (ContinuousLinearMap.id ℝ M_d - T) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ₀)] with z hz
        exact hh_ball z hz
      have hfderiv0 : fderiv ℝ h 0 = ContinuousLinearMap.id ℝ M_d - T :=
        ((ContinuousLinearMap.id ℝ M_d - T).hasFDerivAt.congr_of_eventuallyEq hev).fderiv
      rw [hfderiv0]
      intro hdet0
      have hlt : LinearMap.range (ContinuousLinearMap.id ℝ M_d - T).toLinearMap < ⊤ :=
        LinearMap.range_lt_top_of_det_eq_zero hdet0
      refine hlt.ne (LinearMap.ker_eq_bot_iff_range_eq_top.1 (LinearMap.ker_eq_bot.2 ?_))
      intro v₁ v₂ hvv
      have hsub0 : (ContinuousLinearMap.id ℝ M_d - T) (v₁ - v₂) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact hvv
      simp only [sub_apply, ContinuousLinearMap.id_apply] at hsub0
      have hv_eq : v₁ - v₂ = T (v₁ - v₂) := sub_eq_zero.1 hsub0
      have hv_le : ‖v₁ - v₂‖ ≤ (1 / 2 : ℝ) * ‖v₁ - v₂‖ := by
        calc ‖v₁ - v₂‖ = ‖T (v₁ - v₂)‖ := congrArg norm hv_eq
          _ ≤ (1 / 2 : ℝ) * ‖v₁ - v₂‖ := hT_half (v₁ - v₂)
      exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith [norm_nonneg (v₁ - v₂)]))
    · obtain ⟨j, hxj⟩ := hcover x (subset_closure hx) (not_lt.1 hnorm)
      exact hh_reg j j.isLt x hxj hx0
  rw [hdeg_f_fodd, hdeg_fodd_h, TauCeti.brouwerDegree_eq_sum_sign_det hΩ_open hΩ_bdd
    hh_cd.continuous.continuousOn hh_fr hderiv_h hdet_h]
  let Z := (TauCeti.finite_zeros_of_hasFDerivAt hΩ_open hΩ_bdd hh_cd.continuous.continuousOn
    hh_fr hderiv_h hdet_h).toFinset
  let s : M_d → ℤ := fun x ↦ (SignType.sign (fderiv ℝ h x).det : ℤ)
  have hh0 : h 0 = 0 := by
    rw [hh_ball 0 (mem_ball_self hδ₀), map_zero, sub_zero]
  have h0Z : (0 : M_d) ∈ Z := by
    rw [Finite.mem_toFinset]
    exact ⟨h0, hh0⟩
  have hs0_odd : Odd (s 0) := by
    have hdet0 : (fderiv ℝ h 0).det ≠ 0 := hdet_h 0 h0 hh0
    dsimp only [s]
    rcases lt_trichotomy (fderiv ℝ h 0).det 0 with hd | hd | hd
    · rw [sign_neg hd]
      exact ⟨-1, by norm_num⟩
    · exact absurd hd hdet0
    · rw [sign_pos hd]
      exact ⟨0, by norm_num⟩
  let S : Finset M_d := Z.erase 0
  have hS_inv : ∀ x ∈ S, -x ∈ S ∧ x ≠ -x ∧ s (-x) = s x := by
    intro x hx
    have hx_ne : x ≠ 0 := (Finset.mem_erase.1 hx).1
    have hxZ : x ∈ Z := (Finset.mem_erase.1 hx).2
    rw [Finite.mem_toFinset] at hxZ
    refine ⟨Finset.mem_erase.2 ⟨neg_ne_zero.2 hx_ne, ?_⟩, ?_, ?_⟩
    · rw [Finite.mem_toFinset]
      exact ⟨hΩ_symm x hxZ.1, by rw [hh_odd x, hxZ.2, neg_zero]⟩
    · intro hneg
      apply hx_ne
      have h2 : (2 : ℝ) • x = 0 := by
        calc (2 : ℝ) • x = x + x := two_smul ℝ x
          _ = x + (-x) := by conv_rhs => rw [← hneg]
          _ = 0 := add_neg_cancel x
      exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
    · dsimp only [s]
      rw [fderiv_neg_eq_of_odd hh_diff hh_odd x]
  have hS_even : Even (∑ x ∈ S, s x) := even_sum_of_involution s S hS_inv
  rw [← Finset.add_sum_erase Z s h0Z]
  exact hs0_odd.add_even hS_even

end Helpers

/-- **Borsuk's odd-degree theorem**: if `Ω` is a bounded symmetric open neighborhood of `0` in a
finite-dimensional real normed space `E`, and `f : E → E` is continuous on `closure Ω`, avoids `0`
on `frontier Ω`, and is odd on `frontier Ω` (`f (-x) = -f x` for all `x ∈ frontier Ω`), then
`TauCeti.brouwerDegree f Ω 0` is odd. -/
theorem brouwerDegree_odd_of_odd_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (h0 : (0 : E) ∈ Ω) (hΩ_symm : ∀ x ∈ Ω, -x ∈ Ω)
    {f : E → E} (hf_cont : ContinuousOn f (closure Ω)) (hf_fr : (0 : E) ∉ f '' frontier Ω)
    (hf_odd : ∀ x ∈ frontier Ω, f (-x) = -f x) :
    Odd (TauCeti.brouwerDegree f Ω 0) := by
  by_cases hsub : Subsingleton E
  · have hEq : EqOn f id Ω := fun x _ ↦ Subsingleton.elim (f x) x
    rw [TauCeti.brouwerDegree_congr_on hEq, TauCeti.brouwerDegree_id_of_mem hΩ_open h0]
    exact odd_one
  · let d := finrank ℝ E
    let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
    let Ω' : Set (EuclideanSpace ℝ (Fin d)) := e '' Ω
    let f' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := e ∘ f ∘ e.symm
    have hΩ'_open : IsOpen Ω' := e.toHomeomorph.isOpen_image.2 hΩ_open
    have hΩ'_bdd : Bornology.IsBounded Ω' :=
      (e : E →L[ℝ] EuclideanSpace ℝ (Fin d)).lipschitzWith.isBounded_image hΩ_bdd
    have h0' : (0 : EuclideanSpace ℝ (Fin d)) ∈ Ω' := ⟨0, h0, map_zero e⟩
    have hΩ'_symm : ∀ x ∈ Ω', -x ∈ Ω' := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨-x, hΩ_symm x hx, map_neg e x⟩
    have hcl : closure Ω' = e '' closure Ω := (e.toHomeomorph.image_closure Ω).symm
    have hfr : frontier Ω' = e '' frontier Ω := (e.toHomeomorph.image_frontier Ω).symm
    have hf'_cont : ContinuousOn f' (closure Ω') := by
      rw [hcl]
      exact e.continuous.comp_continuousOn <| hf_cont.comp e.symm.continuous.continuousOn
        fun y hy ↦ by rcases hy with ⟨x, hx, rfl⟩; simpa using hx
    have hf'_fr : (0 : EuclideanSpace ℝ (Fin d)) ∉ f' '' frontier Ω' := by
      rintro ⟨y, hy, hfy⟩
      rw [hfr] at hy
      rcases hy with ⟨x, hx, rfl⟩
      simp only [f', Function.comp_apply, e.symm_apply_apply] at hfy
      exact hf_fr ⟨x, hx, e.map_eq_zero_iff.1 hfy⟩
    have hf'_odd : ∀ x ∈ frontier Ω', f' (-x) = -f' x := by
      intro x hx
      rw [hfr] at hx
      rcases hx with ⟨y, hy, rfl⟩
      have hneg : -e y = e (-y) := (map_neg e y).symm
      rw [hneg]
      simp only [f', Function.comp_apply, e.symm_apply_apply]
      rw [hf_odd y hy, map_neg]
    have hdeg : TauCeti.brouwerDegree f' Ω' 0 = TauCeti.brouwerDegree f Ω 0 := by
      simpa [f', Ω'] using TauCeti.brouwerDegree_conj_continuousLinearEquiv e f Ω 0
    rw [← hdeg]
    exact brouwerDegree_odd_of_odd_on_euclidean hΩ'_open hΩ'_bdd h0' hΩ'_symm
      hf'_cont hf'_fr hf'_odd

/-- **Nonvanishing corollary of Borsuk's theorem**: any continuous map on the closure of a bounded
symmetric open neighborhood `Ω` of `0` in a finite-dimensional real normed space that is odd on
`frontier Ω` and avoids `0` there has nonzero Brouwer degree `TauCeti.brouwerDegree f Ω 0 ≠ 0`. -/
theorem brouwerDegree_ne_zero_of_odd_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (h0 : (0 : E) ∈ Ω) (hΩ_symm : ∀ x ∈ Ω, -x ∈ Ω)
    {f : E → E} (hf_cont : ContinuousOn f (closure Ω)) (hf_fr : (0 : E) ∉ f '' frontier Ω)
    (hf_odd : ∀ x ∈ frontier Ω, f (-x) = -f x) :
    TauCeti.brouwerDegree f Ω 0 ≠ 0 := by
  rcases brouwerDegree_odd_of_odd_on hΩ_open hΩ_bdd h0 hΩ_symm hf_cont hf_fr hf_odd with ⟨k, hk⟩
  omega

end BrouwerDegree
