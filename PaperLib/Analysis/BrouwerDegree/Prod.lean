module

public import PaperLib.Analysis.BrouwerDegree.Basic

import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Calculus.Sard.OutermostStratum

/-!
# Product-with-Identity Stabilization for Brouwer Degree

This module proves the finite-dimensional product-with-identity stabilization formula
`BrouwerDegree.Prod.brouwerDegree_prodMap_id`: for a bounded open set `U` in a
finite-dimensional real normed space `E₀`, a positive radius `r > 0`, a finite-dimensional real
normed space `W`, and a map `f : E₀ → E₀` continuous on `closure U` with `0 ∉ f '' frontier U`,
`brouwerDegree (Prod.map f id) (U ×ˢ Metric.ball (0 : W) r) 0 = brouwerDegree f U 0`.

The proof handles `Subsingleton E₀` directly, reduces `Nontrivial E₀` to
`EuclideanSpace ℝ (Fin d)` via `ContinuousLinearEquiv.ofFinrankEq`, uniformly approximates `f`
on `closure U` by smooth maps via Stone--Weierstrass
(`ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints`), selects a small
regular value via Morse--Sard (`ContDiff.dense_compl_image_criticalPoints`), transfers degree via
Rouché comparison (`brouwerDegree_eq_of_norm_sub_lt`), and equates the regular determinant-sign
sums via `brouwerDegree_eq_sum_sign_det` and `LinearMap.det_prodMap`.

## Main declarations

- `BrouwerDegree.Prod.brouwerDegree_prodMap_id`: product-with-identity stabilization of Brouwer
  degree at `0`.

## References

* Nolbert Morales, Edward A. Turner, *Generalized Quasispecies Model with Time Delays and
  Periodic Fluctuations in Replication*, arXiv:2508.12424 (2025) (source licensed under CC BY
  4.0).
-/

public section

namespace BrouwerDegree.Prod

open Metric Module Set TauCeti

section ProdDegree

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

private lemma brouwerDegree_prodMap_id_euclidean {d : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {r : ℝ} (hr : 0 < r) {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousOn f (closure U)) (hfr : (0 : EuclideanSpace ℝ (Fin d)) ∉ f '' frontier U) :
    brouwerDegree (Prod.map f id) (U ×ˢ Metric.ball (0 : W) r) 0 = brouwerDegree f U 0 := by
  let M_d := EuclideanSpace ℝ (Fin d)
  obtain ⟨γ, hγ, hγ_le⟩ := exists_pos_norm_le_on_frontier hU_bdd hf hfr
  let ε : ℝ := min γ r / 4
  have hε : 0 < ε := by positivity
  obtain ⟨g, hg_cd, hg_close⟩ := exists_contDiff_approx_euclidean hU_bdd hf hε
  have hdense : Dense (g '' {x | ¬ Function.Surjective (fderiv ℝ g x)})ᶜ :=
    hg_cd.dense_compl_image_criticalPoints (hk := le_top)
  obtain ⟨v, hv_ball, hv_reg⟩ :=
    hdense.inter_open_nonempty (Metric.ball (0 : M_d) ε) isOpen_ball ⟨0, mem_ball_self hε⟩
  have hv_norm : ‖v‖ < ε := mem_ball_zero_iff.1 hv_ball
  let g_reg : M_d → M_d := fun x ↦ g x - v
  have hg_reg_cont : Continuous g_reg := hg_cd.continuous.sub continuous_const
  have hclose_reg : ∀ x ∈ closure U, ‖g_reg x - f x‖ < min γ r / 2 := by
    intro x hx
    calc ‖g_reg x - f x‖ = ‖(g x - f x) - v‖ := by
          congr 1; dsimp only [g_reg]; abel
      _ ≤ ‖g x - f x‖ + ‖v‖ := norm_sub_le _ _
      _ < ε + ε := add_lt_add (hg_close x hx) hv_norm
      _ = min γ r / 2 := by dsimp only [ε]; ring
  have hlt_U : ∀ x ∈ frontier U, ‖g_reg x - f x‖ < ‖f x - 0‖ := by
    intro x hx
    rw [sub_zero]
    calc ‖g_reg x - f x‖ < min γ r / 2 := hclose_reg x (frontier_subset_closure hx)
      _ < γ := by linarith [min_le_left γ r]
      _ ≤ ‖f x‖ := hγ_le x hx
  have hdeg_U : brouwerDegree f U 0 = brouwerDegree g_reg U 0 :=
    brouwerDegree_eq_of_norm_sub_lt hU_open hU_bdd hf hg_reg_cont.continuousOn hlt_U
  have hfr_g : (0 : M_d) ∉ g_reg '' frontier U := by
    rintro ⟨x, hx, hgx⟩
    have h := hlt_U x hx
    rw [hgx, zero_sub, norm_neg, sub_zero] at h
    exact lt_irrefl _ h
  have hprod_open : IsOpen (U ×ˢ Metric.ball (0 : W) r) := hU_open.prod isOpen_ball
  have hprod_bdd : Bornology.IsBounded (U ×ˢ Metric.ball (0 : W) r) :=
    hU_bdd.prod isBounded_ball
  have hf_prod_cont : ContinuousOn (Prod.map f id) (closure (U ×ˢ Metric.ball (0 : W) r)) := by
    rw [closure_prod_eq]
    exact hf.prodMap continuousOn_id
  have hg_prod_cont : Continuous (Prod.map g_reg (id : W → W)) :=
    hg_reg_cont.prodMap continuous_id
  have hlt_prod : ∀ p ∈ frontier (U ×ˢ Metric.ball (0 : W) r),
      ‖Prod.map g_reg id p - Prod.map f id p‖ < ‖Prod.map f id p - 0‖ := by
    rintro ⟨x, w⟩ hp
    have hp_cl : (x, w) ∈ closure U ×ˢ closure (Metric.ball (0 : W) r) := by
      rw [← closure_prod_eq]; exact frontier_subset_closure hp
    have hdiff : Prod.map g_reg id (x, w) - Prod.map f id (x, w) = (g_reg x - f x, (0 : W)) := by
      simp [Prod.map]
    have hnorm_diff : ‖Prod.map g_reg id (x, w) - Prod.map f id (x, w)‖ = ‖g_reg x - f x‖ := by
      rw [hdiff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    have hnorm_rhs : min γ r / 2 < ‖Prod.map f id (x, w) - 0‖ := by
      rw [sub_zero, Prod.map_apply, id_eq, Prod.norm_def]
      rw [frontier_prod_eq] at hp
      rcases hp with ⟨_, hw⟩ | ⟨hx, _⟩
      · have hws : ‖w‖ = r := mem_sphere_zero_iff_norm.1 (frontier_ball_subset_sphere hw)
        calc min γ r / 2 < r := by linarith [min_le_right γ r]
          _ = ‖w‖ := hws.symm
          _ ≤ max ‖f x‖ ‖w‖ := le_max_right _ _
      · calc min γ r / 2 < γ := by linarith [min_le_left γ r]
          _ ≤ ‖f x‖ := hγ_le x hx
          _ ≤ max ‖f x‖ ‖w‖ := le_max_left _ _
    rw [hnorm_diff]
    exact (hclose_reg x hp_cl.1).trans hnorm_rhs
  have hdeg_prod : brouwerDegree (Prod.map f id) (U ×ˢ Metric.ball (0 : W) r) 0 =
      brouwerDegree (Prod.map g_reg id) (U ×ˢ Metric.ball (0 : W) r) 0 :=
    brouwerDegree_eq_of_norm_sub_lt hprod_open hprod_bdd hf_prod_cont
      hg_prod_cont.continuousOn hlt_prod
  have hfr_prod_g : (0 : M_d × W) ∉ Prod.map g_reg id '' frontier (U ×ˢ Metric.ball (0 : W) r) := by
    rintro ⟨p, hp, hgp⟩
    have h := hlt_prod p hp
    rw [hgp, zero_sub, norm_neg, sub_zero] at h
    exact lt_irrefl _ h
  have hderiv_g : ∀ x ∈ U, g_reg x = 0 → HasFDerivAt g_reg (fderiv ℝ g x) x := fun x _ _ ↦
    ((hg_cd.differentiable (by simp)) x).hasFDerivAt.sub_const v
  have hdet_g : ∀ x ∈ U, g_reg x = 0 → (fderiv ℝ g x).det ≠ 0 := by
    intro x _ hgx hdet0
    have hsurj : Function.Surjective (fderiv ℝ g x) := by
      by_contra hns
      exact hv_reg ⟨x, hns, sub_eq_zero.1 hgx⟩
    have hlt : LinearMap.range (fderiv ℝ g x).toLinearMap < ⊤ :=
      LinearMap.range_lt_top_of_det_eq_zero hdet0
    exact hlt.ne (LinearMap.range_eq_top.2 hsurj)
  have hderiv_prod : ∀ p ∈ U ×ˢ Metric.ball (0 : W) r, Prod.map g_reg id p = 0 →
      HasFDerivAt (Prod.map g_reg (id : W → W))
        ((fderiv ℝ g p.1).prodMap (ContinuousLinearMap.id ℝ W)) p := by
    rintro ⟨x, w⟩ ⟨hx, _⟩ hp
    have hgx : g_reg x = 0 := congrArg Prod.fst hp
    exact (hderiv_g x hx hgx).prodMap (x, w) (hasFDerivAt_id w)
  have hdet_prod : ∀ p ∈ U ×ˢ Metric.ball (0 : W) r, Prod.map g_reg id p = 0 →
      ((fderiv ℝ g p.1).prodMap (ContinuousLinearMap.id ℝ W)).det ≠ 0 := by
    rintro ⟨x, w⟩ ⟨hx, _⟩ hp
    have hgx : g_reg x = 0 := congrArg Prod.fst hp
    have hdet_eq : ((fderiv ℝ g x).prodMap (ContinuousLinearMap.id ℝ W)).det =
        (fderiv ℝ g x).det := by
      rw [ContinuousLinearMap.det]
      change LinearMap.det ((fderiv ℝ g x).toLinearMap.prodMap (LinearMap.id : W →ₗ[ℝ] W)) = _
      rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]
    rw [hdet_eq]
    exact hdet_g x hx hgx
  rw [hdeg_U, hdeg_prod,
    brouwerDegree_eq_sum_sign_det hU_open hU_bdd hg_reg_cont.continuousOn hfr_g hderiv_g hdet_g,
    brouwerDegree_eq_sum_sign_det hprod_open hprod_bdd hg_prod_cont.continuousOn hfr_prod_g
      hderiv_prod hdet_prod]
  refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finite.mem_toFinset] at hp ⊢
    exact ⟨hp.1.1, congrArg Prod.fst hp.2⟩
  · intro p₁ hp₁ p₂ hp₂ hfst
    rw [Finite.mem_toFinset] at hp₁ hp₂
    have hw₁ : p₁.2 = 0 := congrArg Prod.snd hp₁.2
    have hw₂ : p₂.2 = 0 := congrArg Prod.snd hp₂.2
    exact Prod.ext hfst (hw₁.trans hw₂.symm)
  · intro x hx
    rw [Finite.mem_toFinset] at hx
    refine ⟨(x, 0), ?_, rfl⟩
    rw [Finite.mem_toFinset]
    exact ⟨⟨hx.1, mem_ball_self hr⟩, Prod.ext hx.2 rfl⟩
  · intro p hp
    rw [Finite.mem_toFinset] at hp
    have hdet_eq : ((fderiv ℝ g p.1).prodMap (ContinuousLinearMap.id ℝ W)).det =
        (fderiv ℝ g p.1).det := by
      rw [ContinuousLinearMap.det]
      change LinearMap.det ((fderiv ℝ g p.1).toLinearMap.prodMap (LinearMap.id : W →ₗ[ℝ] W)) = _
      rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]
    rw [hdet_eq]

/-- **Product-with-identity stabilization of Brouwer degree**: for a bounded open set `U` in a
finite-dimensional real normed space `E₀`, a ball `Metric.ball (0 : W) r` (`0 < r`) in another
finite-dimensional real normed space `W`, and a map `f : E₀ → E₀` continuous on `closure U` with
`0 ∉ f '' frontier U`, the product map `Prod.map f id` on `U ×ˢ Metric.ball (0 : W) r` has the
same Brouwer degree at `0` as `f` on `U`. -/
theorem brouwerDegree_prodMap_id {E₀ W : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {U : Set E₀} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {r : ℝ} (hr : 0 < r) {f : E₀ → E₀} (hf : ContinuousOn f (closure U))
    (hfr : (0 : E₀) ∉ f '' frontier U) :
    brouwerDegree (Prod.map f id) (U ×ˢ Metric.ball (0 : W) r) 0 = brouwerDegree f U 0 := by
  by_cases hsub : Subsingleton E₀
  · by_cases hU_empty : U = ∅
    · subst hU_empty
      simp
    · obtain ⟨x₀, hx₀⟩ := Set.ne_empty_iff_nonempty.1 hU_empty
      have h0U : (0 : E₀) ∈ U := Subsingleton.elim x₀ 0 ▸ hx₀
      have hf_id : EqOn f id U := fun x _ ↦ Subsingleton.elim (f x) x
      have hprod_id : EqOn (Prod.map f id) id (U ×ˢ Metric.ball (0 : W) r) := fun p _ ↦
        Prod.ext (Subsingleton.elim (f p.1) p.1) rfl
      have hprod_open : IsOpen (U ×ˢ Metric.ball (0 : W) r) := hU_open.prod isOpen_ball
      rw [brouwerDegree_congr_on hf_id, brouwerDegree_congr_on hprod_id,
        brouwerDegree_id_of_mem hU_open h0U]
      exact brouwerDegree_id_of_mem hprod_open (p := (0 : E₀ × W))
        ⟨h0U, mem_ball_self hr⟩
  · let d := finrank ℝ E₀
    let eE : E₀ ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
    let Φ : (E₀ × W) ≃L[ℝ] (EuclideanSpace ℝ (Fin d) × W) :=
      eE.prodCongr (ContinuousLinearEquiv.refl ℝ W)
    let U' : Set (EuclideanSpace ℝ (Fin d)) := eE '' U
    let f' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := eE ∘ f ∘ eE.symm
    have hU'_open : IsOpen U' := eE.toHomeomorph.isOpen_image.2 hU_open
    have hU'_bdd : Bornology.IsBounded U' :=
      (eE : E₀ →L[ℝ] EuclideanSpace ℝ (Fin d)).lipschitzWith.isBounded_image hU_bdd
    have hcl : closure U' = eE '' closure U := (eE.toHomeomorph.image_closure U).symm
    have hfr' : frontier U' = eE '' frontier U := (eE.toHomeomorph.image_frontier U).symm
    have hf' : ContinuousOn f' (closure U') := by
      rw [hcl]
      exact eE.continuous.comp_continuousOn <| hf.comp eE.symm.continuous.continuousOn
        fun y hy ↦ by rcases hy with ⟨x, hx, rfl⟩; simpa using hx
    have hfr'_ne : (0 : EuclideanSpace ℝ (Fin d)) ∉ f' '' frontier U' := by
      rintro ⟨y, hy, hfy⟩
      rw [hfr'] at hy
      rcases hy with ⟨x, hx, rfl⟩
      simp only [f', Function.comp_apply, eE.symm_apply_apply] at hfy
      exact hfr ⟨x, hx, eE.map_eq_zero_iff.1 hfy⟩
    have hΦ_img : Φ '' (U ×ˢ Metric.ball (0 : W) r) = U' ×ˢ Metric.ball (0 : W) r := by
      ext ⟨y, w⟩
      simp only [mem_image, mem_prod, mem_ball, dist_zero_right, Prod.exists]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, b, ⟨ha, hb⟩, hab⟩
        have h1 : eE a = y := congrArg Prod.fst hab
        have h2 : b = w := congrArg Prod.snd hab
        exact ⟨⟨a, ha, h1⟩, h2 ▸ hb⟩
      · rintro ⟨⟨a, ha, rfl⟩, hw⟩
        exact ⟨a, w, ⟨ha, hw⟩, rfl⟩
    have hΦ_map : Φ ∘ Prod.map f id ∘ Φ.symm = Prod.map f' id := by
      ext ⟨y, w⟩ <;> simp [Φ, f']
    rw [← brouwerDegree_conj_continuousLinearEquiv Φ (Prod.map f id) (U ×ˢ Metric.ball (0 : W) r) 0,
      ← brouwerDegree_conj_continuousLinearEquiv eE f U 0, map_zero, map_zero, hΦ_img, hΦ_map]
    exact brouwerDegree_prodMap_id_euclidean hU'_open hU'_bdd hr hf' hfr'_ne

end ProdDegree

end BrouwerDegree.Prod

section CompatShims

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `BrouwerDegree.Prod.brouwerDegree_prodMap_id`. -/
alias TauCeti.brouwerDegree_prodMap_id := BrouwerDegree.Prod.brouwerDegree_prodMap_id

end CompatShims
