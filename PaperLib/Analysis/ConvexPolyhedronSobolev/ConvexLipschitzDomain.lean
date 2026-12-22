module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Quantitative Lipschitz Regularity of Open Convex Domains

This module proves that every open convex subset of `WithLp 2 (ℝ × E)` or of any normed real space
isometric to `WithLp 2 (ℝ × E)` is a Lipschitz domain, with explicit uniform Lipschitz constant
`L_η = (1 + η) R / ((1 - η) r)` (`η ∈ (0, 1)`), `3 R / r`, and every `L > R / r` whenever
`ball x₀ r ⊆ Ω ⊆ ball x₀ R`.

## Main declarations

* `Convex.isLipschitzDomainWith_of_ball_subset_of_subset_ball`,
  `Convex.isLipschitzDomainWith_three_mul_div`,
  `Convex.isLipschitzDomainWith_of_div_lt`: quantitative inradius--circumradius Lipschitz bounds
  `L_η = (1 + η) R / ((1 - η) r)` (`η ∈ (0, 1)`), `3 R / r`, and every `L > R / r` for open convex
  domains `ball x₀ r ⊆ Ω ⊆ ball x₀ R` in `WithLp 2 (ℝ × E)`.
* `Convex.isLipschitzDomain`, `Convex.exists_isLipschitzDomainWith_of_isBounded`,
  `Convex.isLipschitzDomain_of_affineIsometryEquiv`,
  `Convex.exists_isLipschitzDomainWith_image_of_isBounded`: unconditional `Set.IsLipschitzDomain`
  regularity of open convex sets (empty, bounded, or unbounded) and uniform
  `Set.IsLipschitzDomainWith`
  regularity of bounded open convex sets.

## References

* Xinliang Liu, Lei Zhang, Shengxin Zhu, *Generalized Rough Polyharmonic Splines for Multiscale
  PDEs with Rough Coefficients*, arXiv:2103.01788 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology Filter Metric Set TauCeti TopologicalSpace
open scoped NNReal RealInnerProductSpace Topology

/-- Core local chart construction at a frontier point of an open convex set containing `ball x₀ r`
and contained in `ball x₀ R`. -/
private lemma convex_isLipschitzDomainAtWith_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Set (WithLp 2 (ℝ × E))} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x₀ p : WithLp 2 (ℝ × E)} {r R η : ℝ} (hr : 0 < r) (hball : ball x₀ r ⊆ Ω)
    (hΩR : Ω ⊆ ball x₀ R) (hp : p ∈ frontier Ω) (hη0 : 0 < η) (hη1 : η < 1) :
    Ω.IsLipschitzDomainAtWith (E := E) (((1 + η) * R / ((1 - η) * r)).toNNReal) p := by
  have hx₀Ω : x₀ ∈ Ω := hball (mem_ball_self hr)
  have hRpos : 0 < R := pos_of_mem_ball (hΩR hx₀Ω)
  have hp_not_Ω : p ∉ Ω := by
    rw [hopen.frontier_eq] at hp
    exact hp.2
  have hp_cl : p ∈ closure Ω := frontier_subset_closure hp
  set ρ : ℝ := ‖x₀ - p‖
  have hρ_ge : r ≤ ρ := by
    by_contra hlt
    exact hp_not_Ω (hball (by simpa [dist_eq_norm, norm_sub_rev, ρ] using not_le.1 hlt))
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hr hρ_ge
  have hρ_le : ρ ≤ R := by
    have hp_cb : p ∈ closedBall x₀ R :=
      closure_ball_subset_closedBall (closure_mono hΩR hp_cl)
    simpa [mem_closedBall, dist_eq_norm, norm_sub_rev, ρ] using hp_cb
  set v : WithLp 2 (ℝ × E) := ρ⁻¹ • (x₀ - p)
  set u₁ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (1, 0)
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ_pos.le), inv_mul_cancel₀ hρ_pos.ne']
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
    simp [u₁]
  let Q : WithLp 2 (ℝ × E) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E) := (ℝ ∙ (v - u₁))ᗮ.reflection
  have hQv : Q v = u₁ := Submodule.reflection_sub (hv_norm.trans hu₁_norm.symm)
  let e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) :=
    (AffineIsometryEquiv.constVAdd ℝ (WithLp 2 (ℝ × E)) (-p)).trans Q.toAffineIsometryEquiv
  have hep : e p = 0 := by simp [e]
  have hex₀ : e x₀ = WithLp.toLp 2 (ρ, 0) := by
    have hx₀p : x₀ - p = ρ • v := by simp [v, smul_smul, hρ_pos.ne']
    have h1 : e x₀ = Q (x₀ - p) := by simp [e, sub_eq_neg_add]
    rw [h1, hx₀p, map_smul, hQv]
    exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [u₁]) (by simp [u₁])
  set U : Set (WithLp 2 (ℝ × E)) := e '' Ω
  have hU_open : IsOpen U := e.toHomeomorph.isOpenMap Ω hopen
  have hU_conv : Convex ℝ U := hconv.affine_image e.toAffineEquiv.toAffineMap
  have h0_not_U : (0 : WithLp 2 (ℝ × E)) ∉ U := by
    rintro ⟨z, hz, hez⟩
    exact hp_not_Ω (e.injective (hez.trans hep.symm) ▸ hz)
  have h0_cl_U : (0 : WithLp 2 (ℝ × E)) ∈ closure U := by
    have hcl : e p ∈ closure U := image_closure_subset_closure_image e.continuous ⟨p, hp_cl, rfl⟩
    simpa [hep] using hcl
  have htop_mem : ∀ y : E, ‖y‖ < r → WithLp.toLp 2 (ρ, y) ∈ U := by
    intro y hy
    refine ⟨e.symm (WithLp.toLp 2 (ρ, y)), hball ?_, e.apply_symm_apply _⟩
    rw [mem_ball, ← e.dist_map, e.apply_symm_apply, hex₀, dist_eq_norm]
    have hsub : WithLp.toLp 2 (ρ, y) - WithLp.toLp 2 (ρ, (0 : E)) = WithLp.toLp 2 (0, y) :=
      WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
    rw [hsub]
    have hnorm : ‖(WithLp.toLp 2 (0, y) : WithLp 2 (ℝ × E))‖ = ‖y‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      simp
    rwa [hnorm]
  have haxis_pos : ∀ s : ℝ, WithLp.toLp 2 (s, (0 : E)) ∈ U → 0 < s := by
    intro s hs
    by_contra hs_not_pos
    have hs_le : s ≤ 0 := not_lt.1 hs_not_pos
    have hρ0 : WithLp.toLp 2 (ρ, (0 : E)) ∈ U := htop_mem 0 (by simpa using hr)
    have hden : 0 < ρ - s := by linarith
    have ha : 0 ≤ ρ / (ρ - s) := div_nonneg hρ_pos.le hden.le
    have hb : 0 ≤ -s / (ρ - s) := div_nonneg (neg_nonneg.2 hs_le) hden.le
    have hab : ρ / (ρ - s) + -s / (ρ - s) = 1 := by field_simp [hden.ne']; ring
    have hcomb := hU_conv hs hρ0 ha hb hab
    have hzero : (ρ / (ρ - s)) • (WithLp.toLp 2 (s, (0 : E)) : WithLp 2 (ℝ × E)) +
        (-s / (ρ - s)) • WithLp.toLp 2 (ρ, (0 : E)) = 0 :=
      WithLp.ofLp_injective 2 <| Prod.ext
        (by change (ρ / (ρ - s)) * s + (-s / (ρ - s)) * ρ = 0; field_simp [hden.ne']; ring)
        (by change (ρ / (ρ - s)) • (0 : E) + (-s / (ρ - s)) • (0 : E) = 0; simp)
    exact h0_not_U (hzero ▸ hcomb)
  have hlb : ∀ {t : ℝ} {y : E}, ‖y‖ < η * r → WithLp.toLp 2 (t, y) ∈ U → -(η * ρ) < t := by
    intro t y hy hty
    set w : E := (-η⁻¹) • y
    have hw : ‖w‖ < r := by
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.2 hη0.le)]
      exact (inv_mul_lt_iff₀ hη0).2 hy
    have hρw : WithLp.toLp 2 (ρ, w) ∈ U := htop_mem w hw
    have hden : 0 < 1 + η := by linarith
    have ha : 0 ≤ 1 / (1 + η) := by positivity
    have hb : 0 ≤ η / (1 + η) := by positivity
    have hab : 1 / (1 + η) + η / (1 + η) = 1 := by field_simp [hden.ne']
    have hcomb := hU_conv hty hρw ha hb hab
    have heq : (1 / (1 + η)) • (WithLp.toLp 2 (t, y) : WithLp 2 (ℝ × E)) +
        (η / (1 + η)) • WithLp.toLp 2 (ρ, w) = WithLp.toLp 2 ((t + η * ρ) / (1 + η), 0) :=
      WithLp.ofLp_injective 2 <| Prod.ext
        (by change (1 / (1 + η)) * t + (η / (1 + η)) * ρ = (t + η * ρ) / (1 + η); ring)
        (by
          change (1 / (1 + η)) • y + (η / (1 + η)) • ((-η⁻¹) • y) = 0
          rw [smul_smul, ← add_smul]
          have hc : 1 / (1 + η) + η / (1 + η) * (-η⁻¹) = 0 := by
            field_simp [hden.ne', hη0.ne']
            ring
          rw [hc, zero_smul])
    have hpos := haxis_pos ((t + η * ρ) / (1 + η)) (heq ▸ hcomb)
    have htη : 0 < t + η * ρ := (div_pos_iff_of_pos_right hden).1 hpos
    linarith
  set S : E → Set ℝ := fun y => {t : ℝ | WithLp.toLp 2 (t, y) ∈ U}
  set φ₀ : E → ℝ := fun y => sInf (S y)
  have hb_pos : 0 < η * r := mul_pos hη0 hr
  have hS_ne : ∀ {y : E}, ‖y‖ < η * r → (S y).Nonempty := fun {y} hy =>
    ⟨ρ, htop_mem y (hy.trans_le (mul_le_of_le_one_left hr.le hη1.le))⟩
  have hS_bdd : ∀ {y : E}, ‖y‖ < η * r → BddBelow (S y) := fun {y} hy =>
    ⟨-(η * ρ), fun t ht => (hlb hy ht).le⟩
  have hφ₀_bounds : ∀ {y : E}, ‖y‖ < η * r → -(η * ρ) ≤ φ₀ y ∧ φ₀ y ≤ ρ := by
    intro y hy
    exact ⟨le_csInf (hS_ne hy) fun t ht => (hlb hy ht).le,
      csInf_le (hS_bdd hy) (htop_mem y (hy.trans_le (mul_le_of_le_one_left hr.le hη1.le)))⟩
  have hφ₀_zero : φ₀ 0 = 0 := by
    apply le_antisymm
    · refine le_of_forall_pos_lt_add fun ε hε => ?_
      rw [zero_add]
      set δ : ℝ := min (r / 2) (min (ε / 2) (ε * r / (4 * ρ)))
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨z, hzU, hz0⟩ := Metric.mem_closure_iff.1 h0_cl_U δ hδ_pos
      have hz_norm : ‖z‖ < δ := by simpa using hz0
      have hzfst : |z.fst| < δ := by
        have hsq : z.fst ^ 2 ≤ ‖z‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
          linarith [sq_nonneg ‖z.snd‖]
        exact (abs_le_of_sq_le_sq hsq (norm_nonneg z)).trans_lt hz_norm
      have hzsnd : ‖z.snd‖ < δ := by
        have hsq : ‖z.snd‖ ^ 2 ≤ ‖z‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
          linarith [sq_nonneg z.fst]
        exact (le_of_sq_le_sq hsq (norm_nonneg z)).trans_lt hz_norm
      by_cases hy0 : z.snd = 0
      · have hz_eq : z = WithLp.toLp 2 (z.fst, 0) :=
          WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp [hy0])
        have hmem : z.fst ∈ S 0 := by
          change WithLp.toLp 2 (z.fst, 0) ∈ U
          rwa [← hz_eq]
        have hle : φ₀ 0 ≤ z.fst := csInf_le (hS_bdd (by simpa using hb_pos)) hmem
        have hlt : z.fst < ε / 2 := (le_abs_self z.fst).trans_lt
          (hzfst.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        linarith
      · set θ : ℝ := 2 * ‖z.snd‖ / r
        have hθ_pos : 0 < θ := div_pos (mul_pos two_pos (norm_pos_iff.2 hy0)) hr
        set w' : E := (-(r / (2 * ‖z.snd‖))) • z.snd
        have hw' : ‖w'‖ < r := by
          rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
          have : r / (2 * ‖z.snd‖) * ‖z.snd‖ = r / 2 := by
            field_simp [norm_ne_zero_iff.2 hy0]
          rw [this]
          linarith
        have hρw' : WithLp.toLp 2 (ρ, w') ∈ U := htop_mem w' hw'
        have hden : 0 < 1 + θ := by linarith
        have ha : 0 ≤ 1 / (1 + θ) := by positivity
        have hb : 0 ≤ θ / (1 + θ) := by positivity
        have hab : 1 / (1 + θ) + θ / (1 + θ) = 1 := by field_simp [hden.ne']
        have hz_pair : z = WithLp.toLp 2 (z.fst, z.snd) :=
          WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
        have hzU' : WithLp.toLp 2 (z.fst, z.snd) ∈ U := hz_pair ▸ hzU
        have hcomb := hU_conv hzU' hρw' ha hb hab
        set s₀ : ℝ := (z.fst + θ * ρ) / (1 + θ)
        have heq : (1 / (1 + θ)) • (WithLp.toLp 2 (z.fst, z.snd) : WithLp 2 (ℝ × E)) +
            (θ / (1 + θ)) • WithLp.toLp 2 (ρ, w') = WithLp.toLp 2 (s₀, 0) :=
          WithLp.ofLp_injective 2 <| Prod.ext
            (by
              change (1 / (1 + θ)) * z.fst + (θ / (1 + θ)) * ρ = (z.fst + θ * ρ) / (1 + θ)
              ring)
            (by
              change (1 / (1 + θ)) • z.snd + (θ / (1 + θ)) • (-(r / (2 * ‖z.snd‖)) • z.snd) = 0
              rw [smul_smul, ← add_smul]
              have hc : 1 / (1 + θ) + θ / (1 + θ) * -(r / (2 * ‖z.snd‖)) = 0 := by
                have hθw : θ * (r / (2 * ‖z.snd‖)) = 1 := by
                  simp only [θ]
                  field_simp [hr.ne', norm_ne_zero_iff.2 hy0]
                calc 1 / (1 + θ) + θ / (1 + θ) * -(r / (2 * ‖z.snd‖))
                    = (1 - θ * (r / (2 * ‖z.snd‖))) / (1 + θ) := by ring
                  _ = 0 := by rw [hθw, sub_self, zero_div]
              rw [hc, zero_smul])
        have hs₀_mem : s₀ ∈ S 0 := by
          change WithLp.toLp 2 (s₀, 0) ∈ U
          rwa [← heq]
        have hle : φ₀ 0 ≤ s₀ := csInf_le (hS_bdd (by simpa using hb_pos)) hs₀_mem
        have hzfst_lt : z.fst < ε / 2 := (le_abs_self z.fst).trans_lt
          (hzfst.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        have hθρ_lt : θ * ρ < ε / 2 := by
          have hzsnd_lt : ‖z.snd‖ < ε * r / (4 * ρ) :=
            hzsnd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
          calc θ * ρ = 2 * ‖z.snd‖ / r * ρ := rfl
            _ < 2 * (ε * r / (4 * ρ)) / r * ρ := by gcongr
            _ = ε / 2 := by field_simp [hr.ne', hρ_pos.ne']; ring
        have hs₀_lt : s₀ < ε := by
          rw [div_lt_iff₀ hden]
          nlinarith
        exact hle.trans_lt hs₀_lt
    · exact le_csInf (hS_ne (by simpa using hb_pos)) fun t ht => (haxis_pos t ht).le
  have hgraph : ∀ z ∈ normalCylinder ρ (η * r), (e.symm z ∈ Ω ↔ φ₀ z.snd < z.fst) := by
    intro z hz
    rw [mem_normalCylinder] at hz
    obtain ⟨-, hz_lt, hy_lt⟩ := hz
    have hsymm : e.symm z ∈ Ω ↔ z ∈ U := by
      refine ⟨fun h => ⟨e.symm z, h, e.apply_symm_apply z⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩
      simpa using hx
    rw [hsymm]
    constructor
    · intro hzU
      obtain ⟨ε, hε, hballU⟩ := Metric.isOpen_iff.1 hU_open z hzU
      have hmem : z.fst - ε / 2 ∈ S z.snd := by
        refine hballU ?_
        rw [mem_ball, dist_eq_norm]
        have hsub : WithLp.toLp 2 (z.fst - ε / 2, z.snd) - z = WithLp.toLp 2 (-(ε / 2), 0) :=
          WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
        rw [hsub]
        have hnorm : ‖(WithLp.toLp 2 (-(ε / 2), (0 : E)) : WithLp 2 (ℝ × E))‖ = ε / 2 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
          simp [Real.norm_eq_abs, abs_of_pos hε]
        rw [hnorm]
        linarith
      exact (csInf_le (hS_bdd hy_lt) hmem).trans_lt (by linarith)
    · intro hlt
      obtain ⟨t₁, ht₁S, ht₁_lt⟩ := exists_lt_of_csInf_lt (hS_ne hy_lt) hlt
      have hρ_y : WithLp.toLp 2 (ρ, z.snd) ∈ U :=
        htop_mem z.snd (hy_lt.trans_le (mul_le_of_le_one_left hr.le hη1.le))
      have hden : 0 < ρ - t₁ := by linarith
      set lam : ℝ := (z.fst - t₁) / (ρ - t₁)
      have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.2 ht₁_lt.le) hden.le
      have hlam1 : 0 ≤ 1 - lam := by
        have : 1 - lam = (ρ - z.fst) / (ρ - t₁) := by simp only [lam]; field_simp [hden.ne']; ring
        rw [this]
        exact div_nonneg (sub_nonneg.2 hz_lt.le) hden.le
      have hcomb := hU_conv ht₁S hρ_y hlam1 hlam0 (sub_add_cancel 1 lam)
      have heq : (1 - lam) • (WithLp.toLp 2 (t₁, z.snd) : WithLp 2 (ℝ × E)) +
          lam • WithLp.toLp 2 (ρ, z.snd) = z :=
        WithLp.ofLp_injective 2 <| Prod.ext
          (by
            change (1 - (z.fst - t₁) / (ρ - t₁)) * t₁ + (z.fst - t₁) / (ρ - t₁) * ρ = z.fst
            field_simp [hden.ne']
            ring)
          (by
            change (1 - lam) • z.snd + lam • z.snd = z.snd
            rw [← add_smul, sub_add_cancel, one_smul])
      exact heq ▸ hcomb
  set Lreal : ℝ := (1 + η) * R / ((1 - η) * r)
  have hLreal_nonneg : 0 ≤ Lreal := by
    have : 0 < 1 - η := sub_pos.2 hη1
    positivity
  set Lnn : ℝ≥0 := Lreal.toNNReal
  have hLipOn : LipschitzOnWith Lnn φ₀ (ball 0 (η * r)) := by
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ => ?_
    simp only [mem_ball_zero_iff] at hy₁ hy₂
    by_cases h12 : y₁ = y₂
    · simp [h12]
    have hstep : ∀ {w₁ w₂ : E}, ‖w₁‖ < η * r → ‖w₂‖ < η * r → w₁ ≠ w₂ →
        φ₀ w₂ - φ₀ w₁ ≤ Lreal * ‖w₂ - w₁‖ := by
      intro w₁ w₂ hw₁ hw₂ hne
      set δ : ℝ := ‖w₂ - w₁‖
      have hδ : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
      have h1η : 0 < 1 - η := sub_pos.2 hη1
      set z : E := w₂ + ((1 - η) * r / δ) • (w₂ - w₁)
      have hz_norm : ‖z‖ < r := by
        calc ‖z‖ ≤ ‖w₂‖ + ‖((1 - η) * r / δ) • (w₂ - w₁)‖ := norm_add_le _ _
          _ = ‖w₂‖ + ((1 - η) * r / δ) * δ := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          _ = ‖w₂‖ + (1 - η) * r := by rw [div_mul_cancel₀ _ hδ.ne']
          _ < η * r + (1 - η) * r := by linarith
          _ = r := by ring
      have hρz : WithLp.toLp 2 (ρ, z) ∈ U := htop_mem z hz_norm
      have hden : 0 < δ + (1 - η) * r := by positivity
      set μ : ℝ := δ / (δ + (1 - η) * r)
      have hμ0 : 0 ≤ μ := by positivity
      have h1m_eq : 1 - μ = (1 - η) * r / (δ + (1 - η) * r) := by
        simp only [μ]; field_simp [hden.ne']; ring
      have h1m_pos : 0 < 1 - μ := by rw [h1m_eq]; positivity
      have hle_t : ∀ t₁ ∈ S w₁, φ₀ w₂ ≤ (1 - μ) * t₁ + μ * ρ := by
        intro t₁ ht₁
        have hcomb := hU_conv ht₁ hρz h1m_pos.le hμ0 (sub_add_cancel 1 μ)
        have heq : (1 - μ) • (WithLp.toLp 2 (t₁, w₁) : WithLp 2 (ℝ × E)) +
            μ • WithLp.toLp 2 (ρ, z) = WithLp.toLp 2 ((1 - μ) * t₁ + μ * ρ, w₂) :=
          WithLp.ofLp_injective 2 <| Prod.ext
            (by change (1 - μ) * t₁ + μ * ρ = (1 - μ) * t₁ + μ * ρ; rfl)
            (by
              change (1 - μ) • w₁ + μ • (w₂ + ((1 - η) * r / δ) • (w₂ - w₁)) = w₂
              rw [smul_add, smul_smul]
              have hprod : μ * ((1 - η) * r / δ) = 1 - μ := by
                rw [h1m_eq]
                simp only [μ]
                field_simp [hden.ne', hδ.ne']
              rw [hprod]
              calc (1 - μ) • w₁ + (μ • w₂ + (1 - μ) • (w₂ - w₁))
                  = ((1 - μ) + μ) • w₂ := by module
                _ = w₂ := by rw [sub_add_cancel, one_smul])
        have hmem2 : WithLp.toLp 2 ((1 - μ) * t₁ + μ * ρ, w₂) ∈ U := heq ▸ hcomb
        exact csInf_le (hS_bdd hw₂) hmem2
      have hφ_le : (φ₀ w₂ - μ * ρ) / (1 - μ) ≤ φ₀ w₁ := by
        refine le_csInf (hS_ne hw₁) fun t₁ ht₁ => ?_
        rw [div_le_iff₀ h1m_pos]
        linarith [hle_t t₁ ht₁]
      have hineq : φ₀ w₂ - φ₀ w₁ ≤ μ * (ρ - φ₀ w₁) := by
        have := (div_le_iff₀ h1m_pos).1 hφ_le
        linarith
      have hρ_sub : 0 ≤ ρ - φ₀ w₁ := sub_nonneg.2 (hφ₀_bounds hw₁).2
      have hρ_le_1η : ρ - φ₀ w₁ ≤ (1 + η) * R := by
        have hlb1 := (hφ₀_bounds hw₁).1
        nlinarith
      have hμ_le : μ ≤ δ / ((1 - η) * r) := by
        simp only [μ]
        gcongr
        linarith
      calc φ₀ w₂ - φ₀ w₁ ≤ μ * (ρ - φ₀ w₁) := hineq
        _ ≤ (δ / ((1 - η) * r)) * ((1 + η) * R) :=
            mul_le_mul hμ_le hρ_le_1η hρ_sub (by positivity)
        _ = Lreal * ‖w₂ - w₁‖ := by simp only [Lreal, δ]; ring
    rw [Real.dist_eq, dist_eq_norm, abs_le]
    have hLcoe : (Lnn : ℝ) = Lreal := Real.coe_toNNReal Lreal hLreal_nonneg
    rw [hLcoe]
    have h21 : φ₀ y₂ - φ₀ y₁ ≤ Lreal * ‖y₂ - y₁‖ := hstep hy₁ hy₂ h12
    have h12' : φ₀ y₁ - φ₀ y₂ ≤ Lreal * ‖y₁ - y₂‖ := hstep hy₂ hy₁ (Ne.symm h12)
    rw [norm_sub_rev] at h21
    exact ⟨by linarith, h12'⟩
  obtain ⟨ψ, -, hchart⟩ :=
    exists_isLipschitzChartWith_of_lipschitzOnWith hρ_pos hb_pos hφ₀_zero hLipOn hgraph
  exact (Set.isLipschitzDomainAtWith_iff ..).2 ⟨e, ψ, ρ, η * r, hep, hchart⟩

namespace Convex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Quantitative inradius--circumradius Lipschitz theorem for open convex domains.** If an open
convex set `Ω ⊆ WithLp 2 (ℝ × E)` satisfies `ball x₀ r ⊆ Ω ⊆ ball x₀ R` with `0 < r`, then for
every `η ∈ (0, 1)`, `Ω` is an `L_η`-Lipschitz domain with `L_η = (1 + η) R / ((1 - η) r)`. -/
theorem isLipschitzDomainWith_of_ball_subset_of_subset_ball {Ω : Set (WithLp 2 (ℝ × E))}
    (hconv : Convex ℝ Ω) (hopen : IsOpen Ω) {x₀ : WithLp 2 (ℝ × E)} {r R η : ℝ} (hr : 0 < r)
    (hball : ball x₀ r ⊆ Ω) (hΩR : Ω ⊆ ball x₀ R) (hη0 : 0 < η) (hη1 : η < 1) :
    Ω.IsLipschitzDomainWith (((1 + η) * R / ((1 - η) * r)).toNNReal) :=
  (Set.isLipschitzDomainWith_iff ..).2
    ⟨hopen, fun _ hp => convex_isLipschitzDomainAtWith_aux hopen hconv hr hball hΩR hp hη0 hη1⟩

/-- Specializing `η = 1 / 2` gives the uniform Lipschitz constant `3 R / r` for any open convex
domain satisfying `ball x₀ r ⊆ Ω ⊆ ball x₀ R`. -/
theorem isLipschitzDomainWith_three_mul_div {Ω : Set (WithLp 2 (ℝ × E))}
    (hconv : Convex ℝ Ω) (hopen : IsOpen Ω) {x₀ : WithLp 2 (ℝ × E)} {r R : ℝ} (hr : 0 < r)
    (hball : ball x₀ r ⊆ Ω) (hΩR : Ω ⊆ ball x₀ R) :
    Ω.IsLipschitzDomainWith ((3 * R / r).toNNReal) := by
  have hhalf := hconv.isLipschitzDomainWith_of_ball_subset_of_subset_ball hopen hr hball hΩR
    (η := 1 / 2) (by norm_num) (by norm_num)
  refine hhalf.mono ?_
  exact Real.toNNReal_le_toNNReal (le_of_eq (by ring))

/-- Every constant `L > R / r` serves as a global Lipschitz constant for an open convex domain
satisfying `ball x₀ r ⊆ Ω ⊆ ball x₀ R`. -/
theorem isLipschitzDomainWith_of_div_lt {Ω : Set (WithLp 2 (ℝ × E))}
    (hconv : Convex ℝ Ω) (hopen : IsOpen Ω) {x₀ : WithLp 2 (ℝ × E)} {r R : ℝ} (hr : 0 < r)
    (hball : ball x₀ r ⊆ Ω) (hΩR : Ω ⊆ ball x₀ R) {L : ℝ≥0} (hL : R / r < L) :
    Ω.IsLipschitzDomainWith L := by
  have hx₀ : x₀ ∈ Ω := hball (mem_ball_self hr)
  have hRpos : 0 < R := pos_of_mem_ball (hΩR hx₀)
  set α : ℝ := (L : ℝ) * r / R
  have hα_gt1 : 1 < α := by
    have hLr : R < (L : ℝ) * r := (div_lt_iff₀ hr).1 hL
    exact (one_lt_div hRpos).2 hLr
  set η : ℝ := (α - 1) / (α + 1)
  have hη0 : 0 < η := div_pos (sub_pos.2 hα_gt1) (by linarith)
  have hη1 : η < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hη_spec := hconv.isLipschitzDomainWith_of_ball_subset_of_subset_ball hopen hr hball hΩR
    hη0 hη1
  refine hη_spec.mono ?_
  rw [Real.toNNReal_le_iff_le_coe]
  have hden1 : 0 < α + 1 := by linarith
  have heq : (1 + η) * R / ((1 - η) * r) = (L : ℝ) := by
    have h1p : 1 + η = 2 * α / (α + 1) := by simp only [η]; field_simp [hden1.ne']; ring
    have h1m : 1 - η = 2 / (α + 1) := by simp only [η]; field_simp [hden1.ne']; ring
    rw [h1p, h1m]
    simp only [α]
    field_simp [hden1.ne', hr.ne', hRpos.ne']
  exact le_of_eq heq

/-- Every open convex subset `Ω ⊆ WithLp 2 (ℝ × E)` (empty, bounded, or unbounded) is a Lipschitz
domain modeled on `ℝ × E`. -/
theorem isLipschitzDomain {Ω : Set (WithLp 2 (ℝ × E))} (hconv : Convex ℝ Ω) (hopen : IsOpen Ω) :
    Ω.IsLipschitzDomain E := by
  rw [Set.isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith]
  intro p hp
  rcases eq_empty_or_nonempty Ω with rfl | ⟨x₀, hx₀⟩
  · simp at hp
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.1 hopen x₀ hx₀
  set R_p : ℝ := dist p x₀ + r₀ + 1
  have hp_ball : p ∈ ball x₀ R_p := by
    rw [mem_ball]
    linarith [dist_nonneg (x := p) (y := x₀)]
  set Ω_p : Set (WithLp 2 (ℝ × E)) := Ω ∩ ball x₀ R_p
  have hΩp_open : IsOpen Ω_p := hopen.inter isOpen_ball
  have hΩp_conv : Convex ℝ Ω_p := hconv.inter (convex_ball x₀ R_p)
  have hr₀_le_Rp : r₀ ≤ R_p := by linarith [dist_nonneg (x := p) (y := x₀)]
  have hball_sub : ball x₀ r₀ ⊆ Ω_p :=
    subset_inter hball₀ (ball_subset_ball hr₀_le_Rp)
  have hp_fr : p ∈ frontier Ω_p := by
    have hfr_inter : frontier Ω_p ∩ ball x₀ R_p = frontier Ω ∩ ball x₀ R_p := by
      rw [← frontier_inter_open_inter isOpen_ball, inter_assoc, inter_self,
        frontier_inter_open_inter isOpen_ball]
    exact (hfr_inter.superset ⟨hp, hp_ball⟩).1
  have hLip_p := ((Set.isLipschitzDomainWith_iff ..).1
    (hΩp_conv.isLipschitzDomainWith_three_mul_div hΩp_open hr₀ hball_sub
      inter_subset_right)).2 p hp_fr
  obtain ⟨e, φ, a, b, hep, hchart⟩ := (Set.isLipschitzDomainAtWith_iff ..).1 hLip_p
  obtain ⟨ε, hε, hball_e⟩ := Metric.isOpen_iff.1
    (isOpen_ball.preimage e.symm.continuous) 0 (by simpa [e.symm_apply_eq.2 hep.symm] using hp_ball)
  set a' : ℝ := min a (ε / 2)
  set b' : ℝ := min b (ε / 2)
  have ha' : 0 < a' := lt_min hchart.toIsLipschitzChart.height_pos (half_pos hε)
  have hb' : 0 < b' := lt_min hchart.toIsLipschitzChart.radius_pos (half_pos hε)
  refine ⟨_, (Set.isLipschitzDomainAtWith_iff ..).2 ⟨e, φ, a', b', hep,
    (Set.isLipschitzChartWith_iff ..).2 ⟨ha', hb', hchart.apply_zero,
      hchart.lipschitzWith, fun z hz => ?_⟩⟩⟩
  have hz_big : z ∈ normalCylinder a b :=
    normalCylinder_mono (min_le_left _ _) (min_le_left _ _) hz
  have hz_ball : e.symm z ∈ ball x₀ R_p := by
    refine hball_e ?_
    rw [mem_ball_zero_iff]
    rw [mem_normalCylinder] at hz
    have hzfst : |z.fst| < ε / 2 := abs_lt.2 ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hz.1,
      hz.2.1.trans_le (min_le_right _ _)⟩
    have hzsnd : ‖z.snd‖ < ε / 2 := hz.2.2.trans_le (min_le_right _ _)
    refine (sq_lt_sq₀ (norm_nonneg z) hε.le).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
    have h1 : |z.fst| ^ 2 < (ε / 2) ^ 2 := sq_lt_sq.2 (by rwa [abs_abs, abs_of_pos (half_pos hε)])
    have h2 : ‖z.snd‖ ^ 2 < (ε / 2) ^ 2 :=
      sq_lt_sq.2 (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos (half_pos hε)])
    nlinarith
  have hmem_Ωp := hchart.symm_mem_iff hz_big
  simpa [Ω_p, hz_ball] using hmem_Ωp

/-- Every bounded open convex subset `Ω ⊆ WithLp 2 (ℝ × E)` admits a uniform Lipschitz constant `L`
making it an `L`-Lipschitz domain. -/
theorem exists_isLipschitzDomainWith_of_isBounded {Ω : Set (WithLp 2 (ℝ × E))}
    (hconv : Convex ℝ Ω) (hopen : IsOpen Ω) (hbdd : IsBounded Ω) :
    ∃ L : ℝ≥0, Ω.IsLipschitzDomainWith L := by
  rcases eq_empty_or_nonempty Ω with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, (Set.isLipschitzDomainWith_iff ..).2 ⟨isOpen_empty, by simp⟩⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen x₀ hx₀
  obtain ⟨R, hΩR⟩ := hbdd.subset_ball x₀
  exact ⟨_, hconv.isLipschitzDomainWith_three_mul_div hopen hr hball hΩR⟩

/-- Transporting along a surjective affine isometry `e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)`: every open
convex subset `U ⊆ F` is a Lipschitz domain modeled on `ℝ × E`. -/
theorem isLipschitzDomain_of_affineIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set F} (hconv : Convex ℝ U) (hopen : IsOpen U)
    (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) : U.IsLipschitzDomain E := by
  rw [← Set.isLipschitzDomain_image_iff e]
  exact (hconv.affine_image e.toAffineEquiv.toAffineMap).isLipschitzDomain
    (e.toHomeomorph.isOpenMap U hopen)

/-- Transporting along a surjective affine isometry `e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)`: if `U ⊆ F`
is open, convex, and bounded, then `e '' U` is an `L`-Lipschitz domain for some `L ≥ 0`. -/
theorem exists_isLipschitzDomainWith_image_of_isBounded {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set F} (hconv : Convex ℝ U) (hopen : IsOpen U) (hbdd : IsBounded U)
    (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) : ∃ L : ℝ≥0, (e '' U).IsLipschitzDomainWith L :=
  (hconv.affine_image e.toAffineEquiv.toAffineMap).exists_isLipschitzDomainWith_of_isBounded
    (e.toHomeomorph.isOpenMap U hopen) (e.lipschitzWith.isBounded_image hbdd)

end Convex

end
