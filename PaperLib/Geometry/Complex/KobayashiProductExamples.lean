module

public import PaperLib.Geometry.Complex.KobayashiIsometry

import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.Conformal.Poincare.Isometry.Classification
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Kobayashi Geometry of the Unit Disc and Bidisc Counterexample

Exact Kobayashi, Carathéodory, and Lempert invariant distances and infinitesimal metrics on the
open unit disc `unitBallOpens ℂ` and the bidisc `bidiscOpens = unitBallOpens (ℂ × ℂ)`, proof that
both are Lempert manifolds, unconditional Kobayashi isometry rigidity on `unitBallOpens ℂ`
(verifying `Complex.GaussierSeshadriConjectureFor` on the disc), and the smooth bijective
Kobayashi distance and metric isometry `(z, w) ↦ (z, conj w)` on `bidiscOpens` that is neither
holomorphic nor anti-holomorphic, developed under standard Lean axioms.

## Main declarations

* `Complex.invariantDists_unitBallOpens`, `Complex.invariantMetrics_unitBallOpens`,
  `Complex.isTautManifold_unitBallOpens`, `Complex.isLempertManifold_unitBallOpens`,
  `Complex.unitBallOpens_connected_hyperbolic_not_product`: exact Poincaré invariant distances and
  metrics, tautness, Lempert property, connectedness, Kobayashi hyperbolicity, and product
  irreducibility of `unitBallOpens ℂ`.
* `Complex.holomorphic_or_antiholomorphic_of_isKobayashiDistIsometry_unitBallOpens`,
  `Complex.gaussierSeshadriConjectureFor_unitBallOpens`: unconditional classification of Kobayashi
  distance isometries on `unitBallOpens ℂ` and verification of `GaussierSeshadriConjectureFor`.
* `Complex.bidiscOpens`, `Complex.bidiscOpens_def`, `Complex.mem_bidiscOpens_iff`,
  `Complex.invariantDists_bidiscOpens`, `Complex.invariantMetrics_bidiscOpens`,
  `Complex.isTautManifold_bidiscOpens`, `Complex.isLempertManifold_bidiscOpens`: open unit bidisc
  `𝔻 × 𝔻`, exact product-maximum invariant distances and infinitesimal metrics, tautness, and the
  Lempert property.
* `Complex.bidiscConjSecond`, `Complex.coe_bidiscConjSecond`,
  `Complex.bidiscConjSecond_isometry_not_holomorphic_or_antiholomorphic`: partial-conjugation map
  `(z, w) ↦ (z, conj w)` on `bidiscOpens` as a smooth bijective Kobayashi distance and metric
  isometry that is neither holomorphic nor anti-holomorphic.

## References

* Anand Chavan, *Rigidity of Kobayashi isometries of a class of 2-dimensional Lempert
  manifolds*, arXiv:2509.05480 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set TopologicalSpace Topology TauCeti
open scoped ComplexConjugate ContDiff ENNReal Manifold

namespace Complex

/-! ### 1. Unit-disc invariant geometry and Gaussier–Seshadri rigidity -/

section UnitDiscBenchmarks

/-- Exact Poincaré evaluation of `caratheodoryPoincareDist`, `kobayashiManifoldDist`, and
`lempertFun` on `unitBallOpens ℂ`. -/
theorem invariantDists_unitBallOpens (z w : unitBallOpens ℂ) :
    caratheodoryPoincareDist ℂ (unitBallOpens ℂ) z w =
      ENNReal.ofReal (hyperbolicDist (z : ℂ) (w : ℂ)) ∧
    kobayashiManifoldDist ℂ (unitBallOpens ℂ) z w =
      ENNReal.ofReal (hyperbolicDist (z : ℂ) (w : ℂ)) ∧
    lempertFun ℂ (unitBallOpens ℂ) z w =
      ENNReal.ofReal (hyperbolicDist (z : ℂ) (w : ℂ)) := by
  have hlow : ENNReal.ofReal (hyperbolicDist (z : ℂ) (w : ℂ)) ≤
      caratheodoryPoincareDist ℂ (unitBallOpens ℂ) z w :=
    le_caratheodoryPoincareDist z w (contMDiff_subtypeVal.mdifferentiable one_ne_zero)
      fun p ↦ mem_ball_zero_iff.mpr (mem_unitBallOpens.mp p.property)
  obtain ⟨φ, hφ_disc, hval, -⟩ := exists_holomorphicDisc_lift_opens_deriv
    (U := unitBallOpens ℂ) ⟨0, zero_mem_unitBallOpens ℂ⟩ differentiableOn_id
    fun ζ hζ ↦ mem_unitBallOpens.mpr hζ
  have hz_lt : ‖(z : ℂ)‖ < 1 := mem_unitBallOpens.mp z.property
  have hw_lt : ‖(w : ℂ)‖ < 1 := mem_unitBallOpens.mp w.property
  have hφz : φ (z : ℂ) = z := Subtype.ext (hval (z : ℂ) hz_lt)
  have hφw : φ (w : ℂ) = w := Subtype.ext (hval (w : ℂ) hw_lt)
  have hupp : lempertFun ℂ (unitBallOpens ℂ) z w ≤
      ENNReal.ofReal (hyperbolicDist (z : ℂ) (w : ℂ)) := by
    have hlem := lempertFun_le hφ_disc (mem_ball_zero_iff.mpr hz_lt) (mem_ball_zero_iff.mpr hw_lt)
    rwa [hφz, hφw] at hlem
  have hck :=
    caratheodoryPoincareDist_le_kobayashiManifoldDist (E := ℂ) (M := unitBallOpens ℂ) z w
  have hkl := kobayashiManifoldDist_le_lempertFun (E := ℂ) (M := unitBallOpens ℂ) z w
  exact ⟨le_antisymm (hck.trans (hkl.trans hupp)) hlow,
    le_antisymm (hkl.trans hupp) (hlow.trans hck),
    le_antisymm hupp (hlow.trans (hck.trans hkl))⟩

/-- Exact Poincaré density evaluation `‖v‖ / (1 - ‖p‖ ^ 2)` of `caratheodoryReiffen` and
`kobayashiRoyden` on `unitBallOpens ℂ`. -/
theorem invariantMetrics_unitBallOpens (p : unitBallOpens ℂ)
    (X : TangentSpace 𝓘(ℂ, ℂ) p) :
    caratheodoryReiffen ℂ (unitBallOpens ℂ) p X =
      ‖tangentSpaceCastModel 𝓘(ℂ, ℂ) p X‖ / (1 - ‖(p : ℂ)‖ ^ 2) ∧
    kobayashiRoyden ℂ (unitBallOpens ℂ) p X =
      ‖tangentSpaceCastModel 𝓘(ℂ, ℂ) p X‖ / (1 - ‖(p : ℂ)‖ ^ 2) := by
  set v : ℂ := tangentSpaceCastModel 𝓘(ℂ, ℂ) p X
  have hp_lt : ‖(p : ℂ)‖ < 1 := mem_unitBallOpens.mp p.property
  have hden_pos : 0 < 1 - ‖(p : ℂ)‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one hp_lt
  have hle_γ_κ := caratheodoryReiffen_le_kobayashiRoyden (E := ℂ) (M := unitBallOpens ℂ) p X
  have hlow_γ : ‖v‖ / (1 - ‖(p : ℂ)‖ ^ 2) ≤ caratheodoryReiffen ℂ (unitBallOpens ℂ) p X := by
    let Mφ : ℂ → ℂ := fun w ↦ (w - (p : ℂ)) / (1 - conj (p : ℂ) * w)
    let F : unitBallOpens ℂ → ℂ := Mφ ∘ Subtype.val
    have hp_ne : (1 : ℂ) - conj (p : ℂ) * (p : ℂ) ≠ 0 :=
      one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hp_lt.le hp_lt
    have hMφ_deriv : HasDerivAt Mφ (1 / (1 - conj (p : ℂ) * (p : ℂ))) (p : ℂ) := by
      have h := hasDerivAt_unitDiscMoebiusFormula (p : ℂ) (p : ℂ) hp_ne
      have hv_eq : (1 - conj (p : ℂ) * (p : ℂ)) / (1 - conj (p : ℂ) * (p : ℂ)) ^ 2 =
          1 / (1 - conj (p : ℂ) * (p : ℂ)) := by rw [sq, ← div_div, div_self hp_ne]
      exact hv_eq ▸ h
    have hF_md : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) F := fun z ↦
      (((differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hp_lt).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (mem_unitBallOpens.mp z.property)))
        ).mdifferentiableAt).comp z (contMDiff_subtypeVal.mdifferentiable one_ne_zero z)
    have hF_maps : ∀ z : unitBallOpens ℂ, F z ∈ Metric.ball (0 : ℂ) 1 := fun z ↦
      mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hp_lt
        (mem_ball_zero_iff.mpr (mem_unitBallOpens.mp z.property))
    have hmv : mvfderiv 𝓘(ℂ, ℂ) F p X = (1 / (1 - conj (p : ℂ) * (p : ℂ))) * v := by
      have h1 : mvfderiv 𝓘(ℂ, ℂ) F p X =
          mvfderiv 𝓘(ℂ, ℂ) Mφ (p : ℂ)
            ((NormedSpace.fromTangentSpace (𝕜 := ℂ) (p : ℂ)).symm v) :=
        Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℂ, ℂ)) (J := 𝓘(ℂ, ℂ)) (f := Mφ) (x := p) X
      rw [h1, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, hMφ_deriv.hasFDerivAt.fderiv,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
    have hnorm : ‖mvfderiv 𝓘(ℂ, ℂ) F p X‖ = ‖v‖ / (1 - ‖(p : ℂ)‖ ^ 2) := by
      rw [hmv, norm_mul, norm_div, norm_one,
        norm_one_sub_conj_mul_self_of_norm_le_one hp_lt.le, one_div_mul_eq_div]
    exact hnorm ▸ le_caratheodoryReiffen p X hF_md hF_maps (by simp [F, Mφ])
  have hupp_κ : kobayashiRoyden ℂ (unitBallOpens ℂ) p X ≤ ‖v‖ / (1 - ‖(p : ℂ)‖ ^ 2) := by
    let g : ℂ → ℂ := fun ζ ↦ (ζ - (-(p : ℂ))) / (1 - conj (-(p : ℂ)) * ζ)
    have hneg_lt : ‖(-(p : ℂ))‖ < 1 := by simpa using hp_lt
    obtain ⟨φ, hφ_disc, hval, hderiv_φ⟩ := exists_holomorphicDisc_lift_opens_deriv
      (U := unitBallOpens ℂ) ⟨0, zero_mem_unitBallOpens ℂ⟩
      (differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hneg_lt) fun ζ hζ ↦
        mem_unitBallOpens.mpr (mem_ball_zero_iff.mp
          (mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hneg_lt (mem_ball_zero_iff.mpr hζ)))
    have hφ0 : φ 0 = p := Subtype.ext (by rw [hval 0 (by simp)]; simp)
    have hg_d0 : HasDerivAt g (1 - conj (p : ℂ) * (p : ℂ)) 0 := by
      have h := hasDerivAt_unitDiscMoebiusFormula (-(p : ℂ)) 0 (by simp)
      have heq : (1 - conj (-(p : ℂ)) * (-(p : ℂ))) / (1 - conj (-(p : ℂ)) * 0) ^ 2 =
          1 - conj (p : ℂ) * (p : ℂ) := by simp [map_neg]
      exact heq ▸ h
    have h1_sub : (1 : ℂ) - conj (p : ℂ) * (p : ℂ) = ((1 - ‖(p : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, _root_.Complex.mul_conj', ← _root_.Complex.ofReal_pow,
        _root_.Complex.ofReal_sub, _root_.Complex.ofReal_one]
    let α : ℂ := v / ((1 - ‖(p : ℂ)‖ ^ 2 : ℝ) : ℂ)
    have hα_eq : α • tangentSpaceCastModel 𝓘(ℂ, ℂ) (φ 0)
        (holomorphicDiscDeriv ℂ (unitBallOpens ℂ) φ) = v := by
      rw [hderiv_φ, hg_d0.deriv, h1_sub, smul_eq_mul,
        div_mul_cancel₀ _ (_root_.Complex.ofReal_ne_zero.mpr hden_pos.ne')]
    have hα_norm : ‖α‖ = ‖v‖ / (1 - ‖(p : ℂ)‖ ^ 2) := by
      dsimp only [α]
      rw [norm_div, _root_.Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
    exact (kobayashiRoyden_le hφ_disc hφ0 hα_eq).trans_eq hα_norm
  exact ⟨le_antisymm (hle_γ_κ.trans hupp_κ) hlow_γ,
    le_antisymm hupp_κ (hlow_γ.trans hle_γ_κ)⟩

/-- **`unitBallOpens ℂ` is a taut complex manifold**. -/
theorem isTautManifold_unitBallOpens : IsTautManifold ℂ (unitBallOpens ℂ) := by
  refine isTautManifold_of_bounded_opens (unitBallOpens ℂ)
    (by rw [coe_unitBallOpens]; exact isBounded_ball)
    (zero_mem_unitBallOpens ℂ) fun g hg hg_cl ↦ ?_
  rw [coe_unitBallOpens] at hg_cl ⊢
  have hcl : closure (Metric.ball (0 : ℂ) 1) ⊆ Metric.closedBall (0 : ℂ) 1 :=
    closure_ball_subset_closedBall
  by_cases hex : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, ‖g z₀‖ = 1
  · right
    obtain ⟨z₀, hz₀, hnorm1⟩ := hex
    intro z hz
    have hconst : g z = g z₀ := _root_.Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hg hz₀
      (fun w hw ↦ (mem_closedBall_zero_iff.mp (hcl (hg_cl w hw))).trans_eq hnorm1.symm) hz
    rw [mem_ball_zero_iff, hconst, hnorm1]
    exact lt_irrefl 1
  · left
    push Not at hex
    exact fun z hz ↦ mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp (hcl (hg_cl z hz))).lt_of_ne (hex z hz))

/-- **The complex open unit disc `unitBallOpens ℂ` is a Lempert manifold**. -/
theorem isLempertManifold_unitBallOpens : IsLempertManifold ℂ (unitBallOpens ℂ) := by
  rw [isLempertManifold_iff]
  refine ⟨isTautManifold_unitBallOpens, fun z w ↦ ?_, fun p X ↦ ?_⟩
  · obtain ⟨hc, hk, hl⟩ := invariantDists_unitBallOpens z w
    exact ⟨hl.trans hk.symm, hk.trans hc.symm⟩
  · obtain ⟨hγ, hκ⟩ := invariantMetrics_unitBallOpens p X
    exact hκ.trans hγ.symm

/-- `unitBallOpens ℂ` is connected, Kobayashi hyperbolic, and not biholomorphic to a nontrivial
product of complex manifolds. -/
theorem unitBallOpens_connected_hyperbolic_not_product :
    ConnectedSpace (unitBallOpens ℂ) ∧
      IsKobayashiHyperbolic ℂ (unitBallOpens ℂ) ∧
      ¬ IsBiholomorphicToProduct ℂ (unitBallOpens ℂ) := by
  have hconn : ConnectedSpace (unitBallOpens ℂ) := Subtype.connectedSpace
    (by rw [coe_unitBallOpens]
        exact ⟨⟨0, mem_ball_self zero_lt_one⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩)
  have hhyp : IsKobayashiHyperbolic ℂ (unitBallOpens ℂ) := by
    rw [isKobayashiHyperbolic_iff]
    intro z w h0
    rw [(invariantDists_unitBallOpens z w).2.1, ENNReal.ofReal_eq_zero] at h0
    have heq0 : hyperbolicDist (z : ℂ) (w : ℂ) = 0 :=
      le_antisymm h0 (hyperbolicDist_nonneg _ _)
    exact Subtype.ext ((hyperbolicDist_eq_zero_iff_of_mem_ball
      (mem_ball_zero_iff.mpr (mem_unitBallOpens.mp z.property))
      (mem_ball_zero_iff.mpr (mem_unitBallOpens.mp w.property))).mp heq0)
  have : Nonempty (unitBallOpens ℂ) := ⟨⟨0, zero_mem_unitBallOpens ℂ⟩⟩
  exact ⟨hconn, hhyp, not_isBiholomorphicToProduct_of_finrank_le_one (by simp)⟩

/-- **Unconditional Kobayashi distance isometry rigidity on `unitBallOpens ℂ`**: every Kobayashi
distance isometry `f : unitBallOpens ℂ → unitBallOpens ℂ` (even without assuming continuity, `C^1`
smoothness, or surjectivity) is either holomorphic or anti-holomorphic. -/
theorem holomorphic_or_antiholomorphic_of_isKobayashiDistIsometry_unitBallOpens
    {f : unitBallOpens ℂ → unitBallOpens ℂ}
    (hisom : IsKobayashiDistIsometry ℂ (unitBallOpens ℂ) ℂ (unitBallOpens ℂ) f) :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f ∨
      IsAntiholomorphic ℂ (unitBallOpens ℂ) ℂ (unitBallOpens ℂ) f := by
  let g : ℂ → ℂ := fun z ↦
    if hz : ‖z‖ < 1 then (f ⟨z, mem_unitBallOpens.mpr hz⟩ : ℂ) else 0
  have hg_val : ∀ z : ℂ, (hz : ‖z‖ < 1) → g z = (f ⟨z, mem_unitBallOpens.mpr hz⟩ : ℂ) :=
    fun z hz ↦ by dsimp only [g]; rw [dite_eq_left hz]
  have hg_maps : MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [hg_val z hz']
    exact mem_ball_zero_iff.mpr (mem_unitBallOpens.mp (f ⟨z, mem_unitBallOpens.mpr hz'⟩).property)
  have hg_iso : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1,
      hyperbolicDist (g z) (g w) = hyperbolicDist z w := fun z hz w hw ↦ by
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    let zU : unitBallOpens ℂ := ⟨z, mem_unitBallOpens.mpr hz'⟩
    let wU : unitBallOpens ℂ := ⟨w, mem_unitBallOpens.mpr hw'⟩
    have h1 := congrArg ENNReal.toReal ((isKobayashiDistIsometry_iff.mp hisom) zU wU)
    rw [(invariantDists_unitBallOpens zU wU).2.1,
      (invariantDists_unitBallOpens (f zU) (f wU)).2.1,
      ENNReal.toReal_ofReal (hyperbolicDist_nonneg _ _),
      ENNReal.toReal_ofReal (hyperbolicDist_nonneg _ _)] at h1
    rw [hg_val z hz', hg_val w hw']
    exact h1.symm
  obtain ⟨u, b, hu, hb, hholo | hanti⟩ :=
    exists_eqOn_ball_unitDiscStandardAutomorphismFormula_or_conj_of_hyperbolicDist_map_eq
      hg_maps hg_iso
  · left
    intro x
    rw [← Manifold.mdifferentiableAt_subtype_val_comp_iff]
    let φ : ℂ → ℂ := fun z ↦ u * ((z - b) / (1 - conj b * z))
    have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) :=
      (differentiableOn_const u).mul (differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hb)
    have heq : (Subtype.val : unitBallOpens ℂ → ℂ) ∘ f = φ ∘ Subtype.val := by
      ext y
      have hy : ‖(y : ℂ)‖ < 1 := mem_unitBallOpens.mp y.property
      exact (hg_val (y : ℂ) hy).symm.trans (hholo (mem_ball_zero_iff.mpr hy))
    rw [heq, Manifold.mdifferentiableAt_comp_subtype_val_iff]
    exact (hφ_diff.differentiableAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.mpr (mem_unitBallOpens.mp x.property)))).mdifferentiableAt
  · right
    rw [isAntiholomorphic_iff]
    intro x
    let φ : ℂ → ℂ := fun z ↦ u * ((z - b) / (1 - conj b * z))
    let ψ : ℂ → ℂ := φ ∘ conj
    have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) :=
      (differentiableOn_const u).mul (differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hb)
    have hev : ∀ᶠ y : ℂ in 𝓝 (x : ℂ), ∀ hy : y ∈ unitBallOpens ℂ, (f ⟨y, hy⟩ : ℂ) = ψ y :=
      Filter.Eventually.of_forall fun y hy ↦
        (hg_val y (mem_unitBallOpens.mp hy)).symm.trans
          (hanti (mem_ball_zero_iff.mpr (mem_unitBallOpens.mp hy)))
    rw [isAntiholomorphicAt_opens_iff hev]
    have hx_conj : conj (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, _root_.Complex.norm_conj]; exact mem_unitBallOpens.mp x.property
    have hφ_at : DifferentiableAt ℂ φ (conj (x : ℂ)) :=
      hφ_diff.differentiableAt (isOpen_ball.mem_nhds hx_conj)
    have hψ_fderiv : HasFDerivAt ψ
        ((fderiv ℂ φ (conj (x : ℂ))).restrictScalars ℝ ∘L
          _root_.Complex.conjCLE.toContinuousLinearMap) (x : ℂ) :=
      (hφ_at.hasFDerivAt.restrictScalars ℝ).comp (x : ℂ) _root_.Complex.conjCLE.hasFDerivAt
    refine ⟨hψ_fderiv.differentiableAt, fun v ↦ ?_⟩
    rw [hψ_fderiv.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, _root_.Complex.conjCLE_apply, _root_.Complex.conjCLE_apply,
      smul_eq_mul, map_mul, _root_.Complex.conj_I, neg_mul,
      ContinuousLinearMap.coe_restrictScalars', map_neg, ← smul_eq_mul, map_smul]

/-- **Unconditional verification of `GaussierSeshadriConjectureFor` on `unitBallOpens ℂ`**. -/
theorem gaussierSeshadriConjectureFor_unitBallOpens :
    GaussierSeshadriConjectureFor ℂ (unitBallOpens ℂ) ℂ (unitBallOpens ℂ) := by
  rw [gaussierSeshadriConjectureFor_iff]
  exact fun _ _ _ _ _ _ _ _ hisom ↦
    holomorphic_or_antiholomorphic_of_isKobayashiDistIsometry_unitBallOpens hisom

end UnitDiscBenchmarks

/-! ### 2. Bidisc product counterexample `(z, w) ↦ (z, conj w)` -/

section BidiscCounterexample

/-- The open unit bidisc `𝔻 × 𝔻` as an open submanifold `Opens (ℂ × ℂ)` of `ℂ × ℂ` (where
`‖(z, w)‖ = max ‖z‖ ‖w‖ < 1`). -/
noncomputable def bidiscOpens : Opens (ℂ × ℂ) := unitBallOpens (ℂ × ℂ)

/-- Definitional unfolding of `Complex.bidiscOpens`. -/
theorem bidiscOpens_def : bidiscOpens = unitBallOpens (ℂ × ℂ) := by
  rfl

/-- Membership characterization for `Complex.bidiscOpens`. -/
@[simp, grind =]
theorem mem_bidiscOpens_iff {p : ℂ × ℂ} :
    p ∈ bidiscOpens ↔ ‖p.1‖ < 1 ∧ ‖p.2‖ < 1 := by
  rw [bidiscOpens_def, mem_unitBallOpens, Prod.norm_def, max_lt_iff]

/-- Shared product Möbius disc lift on `bidiscOpens` centered at `p` with slopes `(c₁, c₂)` of
norm at most `1`. -/
private lemma exists_bidisc_moebius_disc (p : bidiscOpens) {c₁ c₂ : ℂ}
    (hc₁ : ‖c₁‖ ≤ 1) (hc₂ : ‖c₂‖ ≤ 1) :
    ∃ φ ∈ holomorphicDiscs (ℂ × ℂ) bidiscOpens, φ 0 = p ∧
      (∀ ζ : ℂ, ‖ζ‖ < 1 →
        (φ ζ : ℂ × ℂ) = ((c₁ * ζ - (-p.val.1)) / (1 - conj (-p.val.1) * (c₁ * ζ)),
          (c₂ * ζ - (-p.val.2)) / (1 - conj (-p.val.2) * (c₂ * ζ)))) ∧
      tangentSpaceCastModel 𝓘(ℂ, ℂ × ℂ) (φ 0) (holomorphicDiscDeriv (ℂ × ℂ) bidiscOpens φ) =
        (((1 - ‖p.val.1‖ ^ 2 : ℝ) : ℂ) * c₁, ((1 - ‖p.val.2‖ ^ 2 : ℝ) : ℂ) * c₂) := by
  have hp := mem_bidiscOpens_iff.mp p.property
  let M₁ : ℂ → ℂ := fun z ↦ (z - (-p.val.1)) / (1 - conj (-p.val.1) * z)
  let M₂ : ℂ → ℂ := fun w ↦ (w - (-p.val.2)) / (1 - conj (-p.val.2) * w)
  let G : ℂ → ℂ × ℂ := fun ζ ↦ (M₁ (c₁ * ζ), M₂ (c₂ * ζ))
  have hm_lt : ∀ {c ζ : ℂ}, ‖c‖ ≤ 1 → ‖ζ‖ < 1 → ‖c * ζ‖ < 1 := fun {c ζ} hc hζ ↦
    (norm_mul c ζ).trans_lt ((mul_le_of_le_one_left (norm_nonneg ζ) hc).trans_lt hζ)
  have hG_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1) :=
    ((differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (by simpa using hp.1)).comp
      ((differentiable_const c₁).mul differentiable_id).differentiableOn
      fun _ hζ ↦ mem_ball_zero_iff.mpr (hm_lt hc₁ (mem_ball_zero_iff.mp hζ))).prodMk
    ((differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (by simpa using hp.2)).comp
      ((differentiable_const c₂).mul differentiable_id).differentiableOn
      fun _ hζ ↦ mem_ball_zero_iff.mpr (hm_lt hc₂ (mem_ball_zero_iff.mp hζ)))
  have hG_maps : ∀ ζ : ℂ, ‖ζ‖ < 1 → G ζ ∈ bidiscOpens := fun ζ hζ ↦
    mem_bidiscOpens_iff.mpr
      ⟨mem_ball_zero_iff.mp (mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one
          (by simpa using hp.1) (mem_ball_zero_iff.mpr (hm_lt hc₁ hζ))),
        mem_ball_zero_iff.mp (mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one
          (by simpa using hp.2) (mem_ball_zero_iff.mpr (hm_lt hc₂ hζ)))⟩
  have h0_mem : (0 : ℂ × ℂ) ∈ bidiscOpens := by
    rw [bidiscOpens_def]; exact zero_mem_unitBallOpens (ℂ × ℂ)
  obtain ⟨φ, hφ_disc, hval, hderiv_φ⟩ := exists_holomorphicDisc_lift_opens_deriv
    (U := bidiscOpens) ⟨0, h0_mem⟩ hG_diff hG_maps
  have hφ0 : φ 0 = p := Subtype.ext (by rw [hval 0 (by simp)]; ext <;> simp [G, M₁, M₂])
  have hMd : ∀ u : ℂ, HasDerivAt (fun z ↦ (z - (-u)) / (1 - conj (-u) * z))
      (((1 - ‖u‖ ^ 2 : ℝ) : ℂ)) 0 := fun u ↦ by
    have h := hasDerivAt_unitDiscMoebiusFormula (-u) 0 (by simp)
    have heq : (1 - conj (-u) * (-u)) / (1 - conj (-u) * 0) ^ 2 = ((1 - ‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_zero, sub_zero, one_pow, div_one, map_neg, neg_mul_neg, mul_comm,
        _root_.Complex.mul_conj']
      simp
    exact heq ▸ h
  have hG_d0 : HasDerivAt G
      (((1 - ‖p.val.1‖ ^ 2 : ℝ) : ℂ) * c₁, ((1 - ‖p.val.2‖ ^ 2 : ℝ) : ℂ) * c₂) 0 := by
    have hd1 : HasDerivAt (fun ζ ↦ M₁ (c₁ * ζ)) (((1 - ‖p.val.1‖ ^ 2 : ℝ) : ℂ) * c₁) 0 :=
      (by rw [mul_zero]; exact hMd p.val.1 : HasDerivAt M₁ _ (c₁ * 0)).comp (0 : ℂ)
        (by simpa using (hasDerivAt_id (0 : ℂ)).const_mul c₁)
    have hd2 : HasDerivAt (fun ζ ↦ M₂ (c₂ * ζ)) (((1 - ‖p.val.2‖ ^ 2 : ℝ) : ℂ) * c₂) 0 :=
      (by rw [mul_zero]; exact hMd p.val.2 : HasDerivAt M₂ _ (c₂ * 0)).comp (0 : ℂ)
        (by simpa using (hasDerivAt_id (0 : ℂ)).const_mul c₂)
    exact hd1.prodMk hd2
  exact ⟨φ, hφ_disc, hφ0, hval, hderiv_φ.trans hG_d0.deriv⟩

/-- Exact sup-formula for `caratheodoryPoincareDist`, `kobayashiManifoldDist`, and `lempertFun` on
the bidisc `bidiscOpens`. -/
theorem invariantDists_bidiscOpens (p q : bidiscOpens) :
    caratheodoryPoincareDist (ℂ × ℂ) bidiscOpens p q =
      max (ENNReal.ofReal (hyperbolicDist p.val.1 q.val.1))
        (ENNReal.ofReal (hyperbolicDist p.val.2 q.val.2)) ∧
    kobayashiManifoldDist (ℂ × ℂ) bidiscOpens p q =
      max (ENNReal.ofReal (hyperbolicDist p.val.1 q.val.1))
        (ENNReal.ofReal (hyperbolicDist p.val.2 q.val.2)) ∧
    lempertFun (ℂ × ℂ) bidiscOpens p q =
      max (ENNReal.ofReal (hyperbolicDist p.val.1 q.val.1))
        (ENNReal.ofReal (hyperbolicDist p.val.2 q.val.2)) := by
  have hp := mem_bidiscOpens_iff.mp p.property
  have hq := mem_bidiscOpens_iff.mp q.property
  have hπ₁_md : MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) (fun x : bidiscOpens ↦ x.val.1) :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).contDiff.contMDiff.mdifferentiable one_ne_zero).comp
      (contMDiff_subtypeVal.mdifferentiable one_ne_zero)
  have hπ₂_md : MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) (fun x : bidiscOpens ↦ x.val.2) :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).contDiff.contMDiff.mdifferentiable one_ne_zero).comp
      (contMDiff_subtypeVal.mdifferentiable one_ne_zero)
  have hlow : max (ENNReal.ofReal (hyperbolicDist p.val.1 q.val.1))
        (ENNReal.ofReal (hyperbolicDist p.val.2 q.val.2)) ≤
      caratheodoryPoincareDist (ℂ × ℂ) bidiscOpens p q :=
    max_le
      (le_caratheodoryPoincareDist p q hπ₁_md fun x ↦
        mem_ball_zero_iff.mpr (mem_bidiscOpens_iff.mp x.property).1)
      (le_caratheodoryPoincareDist p q hπ₂_md fun x ↦
        mem_ball_zero_iff.mpr (mem_bidiscOpens_iff.mp x.property).2)
  let a₁ : ℂ := (q.val.1 - p.val.1) / (1 - conj p.val.1 * q.val.1)
  let a₂ : ℂ := (q.val.2 - p.val.2) / (1 - conj p.val.2 * q.val.2)
  have ha₁_lt : ‖a₁‖ < 1 := mem_ball_zero_iff.mp
    (mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hp.1 (mem_ball_zero_iff.mpr hq.1))
  have ha₂_lt : ‖a₂‖ < 1 := mem_ball_zero_iff.mp
    (mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hp.2 (mem_ball_zero_iff.mpr hq.2))
  have hd₁ : hyperbolicDist p.val.1 q.val.1 = Real.artanh ‖a₁‖ := by
    rw [hyperbolicDist_comm, hyperbolicDist_def, pseudoHyperbolicExpr_def]
  have hd₂ : hyperbolicDist p.val.2 q.val.2 = Real.artanh ‖a₂‖ := by
    rw [hyperbolicDist_comm, hyperbolicDist_def, pseudoHyperbolicExpr_def]
  let r : ℝ := max ‖a₁‖ ‖a₂‖
  have hr_nn : 0 ≤ r := le_max_of_le_left (norm_nonneg a₁)
  have hr_lt1 : r < 1 := max_lt ha₁_lt ha₂_lt
  have hupp : lempertFun (ℂ × ℂ) bidiscOpens p q ≤
      max (ENNReal.ofReal (hyperbolicDist p.val.1 q.val.1))
        (ENNReal.ofReal (hyperbolicDist p.val.2 q.val.2)) := by
    rcases hr_nn.eq_or_lt with hr0 | hr_pos
    · have ha₁0 : a₁ = 0 := norm_eq_zero.mp (le_antisymm ((le_max_left _ _).trans_eq hr0.symm)
        (norm_nonneg _))
      have ha₂0 : a₂ = 0 := norm_eq_zero.mp (le_antisymm ((le_max_right _ _).trans_eq hr0.symm)
        (norm_nonneg _))
      have hpq1 : q.val.1 = p.val.1 := by
        have h := leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hp.1
          (mem_ball_zero_iff.mpr hq.1)
        dsimp only at h; change (a₁ - (-p.val.1)) / (1 - conj (-p.val.1) * a₁) = q.val.1 at h
        rw [ha₁0] at h; simpa using h.symm
      have hpq2 : q.val.2 = p.val.2 := by
        have h := leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hp.2
          (mem_ball_zero_iff.mpr hq.2)
        dsimp only at h; change (a₂ - (-p.val.2)) / (1 - conj (-p.val.2) * a₂) = q.val.2 at h
        rw [ha₂0] at h; simpa using h.symm
      have hpq : q = p := Subtype.ext (Prod.ext hpq1 hpq2)
      subst hpq; simp
    · have hc₁_le : ‖a₁ / (r : ℂ)‖ ≤ 1 := by
        rw [norm_div, _root_.Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_le_one hr_pos]
        exact le_max_left _ _
      have hc₂_le : ‖a₂ / (r : ℂ)‖ ≤ 1 := by
        rw [norm_div, _root_.Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_le_one hr_pos]
        exact le_max_right _ _
      obtain ⟨φ, hφ_disc, hφ0, hval, -⟩ := exists_bidisc_moebius_disc p hc₁_le hc₂_le
      have hr_c : ‖(r : ℂ)‖ < 1 := by
        rwa [_root_.Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      have hφr : φ (r : ℂ) = q := Subtype.ext <| by
        rw [hval (r : ℂ) hr_c,
          div_mul_cancel₀ a₁ (_root_.Complex.ofReal_ne_zero.mpr hr_pos.ne'),
          div_mul_cancel₀ a₂ (_root_.Complex.ofReal_ne_zero.mpr hr_pos.ne')]
        exact Prod.ext
          (leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hp.1 (mem_ball_zero_iff.mpr hq.1))
          (leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hp.2 (mem_ball_zero_iff.mpr hq.2))
      have hlem := lempertFun_le hφ_disc (mem_ball_self zero_lt_one) (mem_ball_zero_iff.mpr hr_c)
      rw [hφ0, hφr, hyperbolicDist_comm, hyperbolicDist_zero_right,
        _root_.Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at hlem
      refine hlem.trans ?_
      rw [hd₁, hd₂]
      rcases max_choice ‖a₁‖ ‖a₂‖ with hr_eq | hr_eq
      · exact (ENNReal.ofReal_le_ofReal (by rw [show r = ‖a₁‖ from hr_eq])).trans
          (le_max_left _ _)
      · exact (ENNReal.ofReal_le_ofReal (by rw [show r = ‖a₂‖ from hr_eq])).trans
          (le_max_right _ _)
  have hck := caratheodoryPoincareDist_le_kobayashiManifoldDist
    (E := ℂ × ℂ) (M := bidiscOpens) p q
  have hkl := kobayashiManifoldDist_le_lempertFun (E := ℂ × ℂ) (M := bidiscOpens) p q
  exact ⟨le_antisymm (hck.trans (hkl.trans hupp)) hlow,
    le_antisymm (hkl.trans hupp) (hlow.trans hck),
    le_antisymm hupp (hlow.trans (hck.trans hkl))⟩

/-- Exact sup-formula for `caratheodoryReiffen` and `kobayashiRoyden` on `bidiscOpens`. -/
theorem invariantMetrics_bidiscOpens (p : bidiscOpens)
    (X : TangentSpace 𝓘(ℂ, ℂ × ℂ) p) :
    caratheodoryReiffen (ℂ × ℂ) bidiscOpens p X =
      max (‖(tangentSpaceCastModel 𝓘(ℂ, ℂ × ℂ) p X).1‖ / (1 - ‖p.val.1‖ ^ 2))
        (‖(tangentSpaceCastModel 𝓘(ℂ, ℂ × ℂ) p X).2‖ / (1 - ‖p.val.2‖ ^ 2)) ∧
    kobayashiRoyden (ℂ × ℂ) bidiscOpens p X =
      max (‖(tangentSpaceCastModel 𝓘(ℂ, ℂ × ℂ) p X).1‖ / (1 - ‖p.val.1‖ ^ 2))
        (‖(tangentSpaceCastModel 𝓘(ℂ, ℂ × ℂ) p X).2‖ / (1 - ‖p.val.2‖ ^ 2)) := by
  set v : ℂ × ℂ := tangentSpaceCastModel 𝓘(ℂ, ℂ × ℂ) p X
  have hp := mem_bidiscOpens_iff.mp p.property
  have hd1_pos : 0 < 1 - ‖p.val.1‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one hp.1
  have hd2_pos : 0 < 1 - ‖p.val.2‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one hp.2
  have hle_γ_κ := caratheodoryReiffen_le_kobayashiRoyden (E := ℂ × ℂ) (M := bidiscOpens) p X
  have hproj_md : ∀ (L : (ℂ × ℂ) →L[ℂ] ℂ)
      (hL : ∀ x : bidiscOpens, ‖L x.val‖ < 1),
      let pr : bidiscOpens → unitBallOpens ℂ := fun x ↦ ⟨L x.val, mem_unitBallOpens.mpr (hL x)⟩
      MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) pr ∧
        tangentSpaceCastModel 𝓘(ℂ, ℂ) (pr p) (mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) pr p X) = L v := by
    intro L hL pr
    refine ⟨fun x ↦ Manifold.mdifferentiableAt_subtype_val_comp_iff.mp
      ((L.contDiff.contMDiff.mdifferentiable one_ne_zero).comp
        (contMDiff_subtypeVal.mdifferentiable one_ne_zero) x), ?_⟩
    have h1 := (Manifold.mfderiv_subtype_val_comp_apply (I := 𝓘(ℂ, ℂ)) (J := 𝓘(ℂ, ℂ × ℂ))
      (f := pr) (x := p) X).symm
    have h2 := Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℂ, ℂ)) (J := 𝓘(ℂ, ℂ × ℂ))
      (f := (L : ℂ × ℂ → ℂ)) (x := p) X
    have h3 : mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) (L : ℂ × ℂ → ℂ) (p : ℂ × ℂ) X = L v := by
      rw [mfderiv_eq_fderiv, L.fderiv]; rfl
    exact (h1.trans h2).trans h3
  obtain ⟨hproj₁_md, hmfd₁⟩ := hproj_md (ContinuousLinearMap.fst ℂ ℂ ℂ)
    fun x ↦ (mem_bidiscOpens_iff.mp x.property).1
  obtain ⟨hproj₂_md, hmfd₂⟩ := hproj_md (ContinuousLinearMap.snd ℂ ℂ ℂ)
    fun x ↦ (mem_bidiscOpens_iff.mp x.property).2
  have hlow_γ : max (‖v.1‖ / (1 - ‖p.val.1‖ ^ 2)) (‖v.2‖ / (1 - ‖p.val.2‖ ^ 2)) ≤
      caratheodoryReiffen (ℂ × ℂ) bidiscOpens p X := by
    refine max_le ?_ ?_
    · have hc := caratheodoryReiffen_map_le hproj₁_md p X
      rwa [(invariantMetrics_unitBallOpens _ _).1, hmfd₁] at hc
    · have hc := caratheodoryReiffen_map_le hproj₂_md p X
      rwa [(invariantMetrics_unitBallOpens _ _).1, hmfd₂] at hc
  let R : ℝ := max (‖v.1‖ / (1 - ‖p.val.1‖ ^ 2)) (‖v.2‖ / (1 - ‖p.val.2‖ ^ 2))
  have hR_nn : 0 ≤ R := le_max_of_le_left (by positivity)
  have hupp_κ : kobayashiRoyden (ℂ × ℂ) bidiscOpens p X ≤ R := by
    rcases hR_nn.eq_or_lt with hR0 | hR_pos
    · have hv1 : v.1 = 0 := norm_eq_zero.mp (le_antisymm (by
          have := (div_le_iff₀ hd1_pos).mp ((le_max_left _ _).trans_eq hR0.symm)
          simpa using this) (norm_nonneg _))
      have hv2 : v.2 = 0 := norm_eq_zero.mp (le_antisymm (by
          have := (div_le_iff₀ hd2_pos).mp ((le_max_right _ _).trans_eq hR0.symm)
          simpa using this) (norm_nonneg _))
      have hX0 : X = 0 := (tangentSpaceCastModel 𝓘(ℂ, ℂ × ℂ) p).injective (Prod.ext hv1 hv2)
      rw [hX0, kobayashiRoyden_zero_vec, ← hR0]
    · let d₁ : ℂ := ((1 - ‖p.val.1‖ ^ 2 : ℝ) : ℂ)
      let d₂ : ℂ := ((1 - ‖p.val.2‖ ^ 2 : ℝ) : ℂ)
      have hd₁_ne : d₁ ≠ 0 := _root_.Complex.ofReal_ne_zero.mpr hd1_pos.ne'
      have hd₂_ne : d₂ ≠ 0 := _root_.Complex.ofReal_ne_zero.mpr hd2_pos.ne'
      have hR_ne : (R : ℂ) ≠ 0 := _root_.Complex.ofReal_ne_zero.mpr hR_pos.ne'
      have hc₁_le : ‖v.1 / (d₁ * (R : ℂ))‖ ≤ 1 := by
        dsimp only [d₁]
        rw [← _root_.Complex.ofReal_mul, norm_div, _root_.Complex.norm_real,
          Real.norm_of_nonneg (by positivity), div_le_one (by positivity), ← div_le_iff₀' hd1_pos]
        exact le_max_left _ _
      have hc₂_le : ‖v.2 / (d₂ * (R : ℂ))‖ ≤ 1 := by
        dsimp only [d₂]
        rw [← _root_.Complex.ofReal_mul, norm_div, _root_.Complex.norm_real,
          Real.norm_of_nonneg (by positivity), div_le_one (by positivity), ← div_le_iff₀' hd2_pos]
        exact le_max_right _ _
      obtain ⟨φ, hφ_disc, hφ0, -, hderiv_φ⟩ := exists_bidisc_moebius_disc p hc₁_le hc₂_le
      have hα_eq : (R : ℂ) • tangentSpaceCastModel 𝓘(ℂ, ℂ × ℂ) (φ 0)
          (holomorphicDiscDeriv (ℂ × ℂ) bidiscOpens φ) = v := by
        rw [hderiv_φ]
        ext
        · change (R : ℂ) * (d₁ * (v.1 / (d₁ * (R : ℂ)))) = v.1
          field_simp [hd₁_ne, hR_ne]
        · change (R : ℂ) * (d₂ * (v.2 / (d₂ * (R : ℂ)))) = v.2
          field_simp [hd₂_ne, hR_ne]
      have hle := kobayashiRoyden_le hφ_disc hφ0 hα_eq
      rwa [_root_.Complex.norm_real, Real.norm_of_nonneg hR_pos.le] at hle
  exact ⟨le_antisymm (hle_γ_κ.trans hupp_κ) hlow_γ,
    le_antisymm hupp_κ (hlow_γ.trans hle_γ_κ)⟩

/-- **The bidisc `bidiscOpens` is a taut complex manifold**. -/
theorem isTautManifold_bidiscOpens : IsTautManifold (ℂ × ℂ) bidiscOpens := by
  refine isTautManifold_of_bounded_opens bidiscOpens
    (by rw [bidiscOpens_def, coe_unitBallOpens]; exact isBounded_ball)
    (by rw [bidiscOpens_def]; exact zero_mem_unitBallOpens (ℂ × ℂ)) fun g hg hg_cl ↦ ?_
  have hcl : closure (bidiscOpens : Set (ℂ × ℂ)) ⊆ Metric.closedBall (0 : ℂ × ℂ) 1 := by
    rw [bidiscOpens_def, coe_unitBallOpens]; exact closure_ball_subset_closedBall
  have hg1_diff : DifferentiableOn ℂ (fun z ↦ (g z).1) (Metric.ball (0 : ℂ) 1) :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp_differentiableOn hg
  have hg2_diff : DifferentiableOn ℂ (fun z ↦ (g z).2) (Metric.ball (0 : ℂ) 1) :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp_differentiableOn hg
  have hnorm_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖(g z).1‖ ≤ 1 ∧ ‖(g z).2‖ ≤ 1 := fun z hz ↦ by
    have hb := mem_closedBall_zero_iff.mp (hcl (hg_cl z hz))
    rwa [Prod.norm_def, max_le_iff] at hb
  by_cases hex : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, g z₀ ∈ (bidiscOpens : Set (ℂ × ℂ))
  · left
    obtain ⟨z₀, hz₀, hz₀_in⟩ := hex
    obtain ⟨hz₀_1, hz₀_2⟩ := mem_bidiscOpens_iff.mp hz₀_in
    intro z hz
    rw [SetLike.mem_coe, mem_bidiscOpens_iff]
    refine ⟨(hnorm_le z hz).1.lt_of_ne fun h1 ↦ ?_, (hnorm_le z hz).2.lt_of_ne fun h2 ↦ ?_⟩
    · have hconst : (g z₀).1 = (g z).1 := _root_.Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hg1_diff hz
        (fun w hw ↦ (hnorm_le w hw).1.trans_eq h1.symm) hz₀
      exact hz₀_1.ne (hconst.symm ▸ h1)
    · have hconst : (g z₀).2 = (g z).2 := _root_.Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hg2_diff hz
        (fun w hw ↦ (hnorm_le w hw).2.trans_eq h2.symm) hz₀
      exact hz₀_2.ne (hconst.symm ▸ h2)
  · right; push Not at hex; exact hex

/-- **The bidisc `bidiscOpens` is a Lempert manifold**. -/
theorem isLempertManifold_bidiscOpens : IsLempertManifold (ℂ × ℂ) bidiscOpens := by
  rw [isLempertManifold_iff]
  refine ⟨isTautManifold_bidiscOpens, fun p q ↦ ?_, fun p X ↦ ?_⟩
  · obtain ⟨hc, hk, hl⟩ := invariantDists_bidiscOpens p q
    exact ⟨hl.trans hk.symm, hk.trans hc.symm⟩
  · obtain ⟨hγ, hκ⟩ := invariantMetrics_bidiscOpens p X
    exact hκ.trans hγ.symm

/-- Partial-conjugation map `(z, w) ↦ (z, conj w)` on the bidisc `bidiscOpens`. -/
def bidiscConjSecond (p : bidiscOpens) : bidiscOpens :=
  ⟨(p.val.1, conj p.val.2), by
    obtain ⟨h1, h2⟩ := mem_bidiscOpens_iff.mp p.property
    exact mem_bidiscOpens_iff.mpr ⟨h1, by rwa [_root_.Complex.norm_conj]⟩⟩

/-- Coordinate coercion of `Complex.bidiscConjSecond`. -/
@[simp, grind =]
theorem coe_bidiscConjSecond (p : bidiscOpens) :
    (bidiscConjSecond p : ℂ × ℂ) = (p.val.1, conj p.val.2) := by
  rfl

/-- **Bidisc sharpness and counterexample theorem**:
1. `bidiscOpens` is connected, Kobayashi hyperbolic, and biholomorphic to the product
   `unitBallOpens ℂ × unitBallOpens ℂ` (`IsBiholomorphicToProduct (ℂ × ℂ) bidiscOpens`);
2. `bidiscConjSecond : (z, w) ↦ (z, conj w)` is a smooth (`C^∞` over `ℝ`) involutive bijection,
   both a Kobayashi distance isometry (`IsKobayashiDistIsometry`) and a `C^1` Kobayashi metric
   isometry (`IsKobayashiMetricIsometry`);
3. `bidiscConjSecond` is **neither** holomorphic (`¬ MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ)`)
   **nor** anti-holomorphic
   (`¬ IsAntiholomorphic (ℂ × ℂ) bidiscOpens (ℂ × ℂ) bidiscOpens`). -/
theorem bidiscConjSecond_isometry_not_holomorphic_or_antiholomorphic :
    ConnectedSpace bidiscOpens ∧
    IsKobayashiHyperbolic (ℂ × ℂ) bidiscOpens ∧
    IsBiholomorphicToProduct (ℂ × ℂ) bidiscOpens ∧
    Function.Bijective bidiscConjSecond ∧
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ bidiscConjSecond ∧
    IsKobayashiDistIsometry (ℂ × ℂ) bidiscOpens (ℂ × ℂ) bidiscOpens bidiscConjSecond ∧
    IsKobayashiMetricIsometry (ℂ × ℂ) bidiscOpens (ℂ × ℂ) bidiscOpens bidiscConjSecond ∧
    ¬ MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) bidiscConjSecond ∧
    ¬ IsAntiholomorphic (ℂ × ℂ) bidiscOpens (ℂ × ℂ) bidiscOpens bidiscConjSecond := by
  have hconn : ConnectedSpace bidiscOpens := Subtype.connectedSpace
    (by rw [bidiscOpens_def, coe_unitBallOpens]
        exact ⟨⟨0, mem_ball_self zero_lt_one⟩, (convex_ball (0 : ℂ × ℂ) 1).isPreconnected⟩)
  have hhyp : IsKobayashiHyperbolic (ℂ × ℂ) bidiscOpens := by
    rw [isKobayashiHyperbolic_iff]
    intro p q h0
    rw [(invariantDists_bidiscOpens p q).2.1] at h0
    have hp := mem_bidiscOpens_iff.mp p.property
    have hq := mem_bidiscOpens_iff.mp q.property
    have hd1 : hyperbolicDist p.val.1 q.val.1 = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp
      (nonpos_iff_eq_zero.mp ((le_max_left _ _).trans_eq h0))) (hyperbolicDist_nonneg _ _)
    have hd2 : hyperbolicDist p.val.2 q.val.2 = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp
      (nonpos_iff_eq_zero.mp ((le_max_right _ _).trans_eq h0))) (hyperbolicDist_nonneg _ _)
    exact Subtype.ext (Prod.ext
      ((hyperbolicDist_eq_zero_iff_of_mem_ball (mem_ball_zero_iff.mpr hp.1)
        (mem_ball_zero_iff.mpr hq.1)).mp hd1)
      ((hyperbolicDist_eq_zero_iff_of_mem_ball (mem_ball_zero_iff.mpr hp.2)
        (mem_ball_zero_iff.mpr hq.2)).mp hd2))
  have hprod : IsBiholomorphicToProduct (ℂ × ℂ) bidiscOpens := by
    rw [isBiholomorphicToProduct_iff]
    refine ⟨ℂ, unitBallOpens ℂ, ℂ, unitBallOpens ℂ, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, by simp, by simp, ⟨?_⟩⟩
    exact
      { toEquiv :=
          { toFun := fun p ↦ (⟨p.val.1, mem_unitBallOpens.mpr
              (mem_bidiscOpens_iff.mp p.property).1⟩,
              ⟨p.val.2, mem_unitBallOpens.mpr (mem_bidiscOpens_iff.mp p.property).2⟩)
            invFun := fun q ↦ ⟨(q.1.val, q.2.val), mem_bidiscOpens_iff.mpr
              ⟨mem_unitBallOpens.mp q.1.property, mem_unitBallOpens.mp q.2.property⟩⟩
            left_inv := fun p ↦ by ext <;> rfl
            right_inv := fun q ↦ by ext <;> rfl }
        contMDiff_toFun := by
          refine ContMDiff.prodMk ?_ ?_
          · rw [← ContMDiff.subtypeVal_comp_iff (unitBallOpens ℂ)]
            exact ((ContinuousLinearMap.fst ℂ ℂ ℂ).contDiff.contMDiff).comp contMDiff_subtypeVal
          · rw [← ContMDiff.subtypeVal_comp_iff (unitBallOpens ℂ)]
            exact ((ContinuousLinearMap.snd ℂ ℂ ℂ).contDiff.contMDiff).comp contMDiff_subtypeVal
        contMDiff_invFun := by
          rw [← ContMDiff.subtypeVal_comp_iff bidiscOpens]
          exact ((contMDiff_subtypeVal (I := 𝓘(ℂ, ℂ))).comp
            (contMDiff_fst (I := 𝓘(ℂ, ℂ)) (J := 𝓘(ℂ, ℂ)))).prodMk_space
            ((contMDiff_subtypeVal (I := 𝓘(ℂ, ℂ))).comp
              (contMDiff_snd (I := 𝓘(ℂ, ℂ)) (J := 𝓘(ℂ, ℂ)))) }
  have hinv : Function.Involutive bidiscConjSecond := fun p ↦ by ext <;> simp
  let L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).prod
      (_root_.Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))
  have hL_apply : ∀ u : ℂ × ℂ, L u = (u.1, conj u.2) := fun _ ↦ rfl
  have hsmooth : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ bidiscConjSecond := by
    rw [← ContMDiff.subtypeVal_comp_iff bidiscOpens]
    have heq : (Subtype.val : bidiscOpens → ℂ × ℂ) ∘ bidiscConjSecond = L ∘ Subtype.val := by
      ext p <;> simp [hL_apply]
    rw [heq]; exact L.contDiff.contMDiff.comp contMDiff_subtypeVal
  have hdist_isom : IsKobayashiDistIsometry (ℂ × ℂ) bidiscOpens (ℂ × ℂ) bidiscOpens
      bidiscConjSecond := by
    rw [isKobayashiDistIsometry_iff]
    intro p q
    rw [(invariantDists_bidiscOpens p q).2.1,
      (invariantDists_bidiscOpens (bidiscConjSecond p) (bidiscConjSecond q)).2.1]
    simp [hyperbolicDist_conj]
  have hmet_isom : IsKobayashiMetricIsometry (ℂ × ℂ) bidiscOpens (ℂ × ℂ) bidiscOpens
      bidiscConjSecond :=
    isKobayashiMetricIsometry_of_isKobayashiDistIsometry isLempertManifold_bidiscOpens
      isLempertManifold_bidiscOpens (hsmooth.of_le (by simp)) hdist_isom
  let p₀ : bidiscOpens := ⟨0, by rw [bidiscOpens_def]; exact zero_mem_unitBallOpens (ℂ × ℂ)⟩
  have hnot_holo : ¬ MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) bidiscConjSecond := fun hmd ↦ by
    have h0 := hmd p₀
    rw [← Manifold.mdifferentiableAt_subtype_val_comp_iff] at h0
    have heq : (Subtype.val : bidiscOpens → ℂ × ℂ) ∘ bidiscConjSecond =
        (L : ℂ × ℂ → ℂ × ℂ) ∘ Subtype.val := by ext x <;> simp [hL_apply]
    rw [heq, Manifold.mdifferentiableAt_comp_subtype_val_iff,
      mdifferentiableAt_iff_differentiableAt] at h0
    have hL_eq : (fderiv ℂ (L : ℂ × ℂ → ℂ × ℂ) 0).restrictScalars ℝ = L :=
      (h0.hasFDerivAt.restrictScalars ℝ).unique L.hasFDerivAt
    have hI := (fderiv ℂ (L : ℂ × ℂ → ℂ × ℂ) 0).map_smul _root_.Complex.I ((0 : ℂ), (1 : ℂ))
    have hI' : L (_root_.Complex.I • ((0 : ℂ), (1 : ℂ))) =
        _root_.Complex.I • L ((0 : ℂ), (1 : ℂ)) := by
      rw [← hL_eq]; exact hI
    have hfalse : (-_root_.Complex.I : ℂ) = _root_.Complex.I := by
      simpa [hL_apply] using congrArg Prod.snd hI'
    exact _root_.Complex.I_ne_zero (by linear_combination -hfalse / 2)
  have hnot_anti : ¬ IsAntiholomorphic (ℂ × ℂ) bidiscOpens (ℂ × ℂ) bidiscOpens
      bidiscConjSecond := fun hanti ↦ by
    have h0 := isAntiholomorphic_iff.mp hanti p₀
    have hev : ∀ᶠ y : ℂ × ℂ in 𝓝 (p₀ : ℂ × ℂ), ∀ hy : y ∈ bidiscOpens,
        (bidiscConjSecond ⟨y, hy⟩ : ℂ × ℂ) = L y :=
      Filter.Eventually.of_forall fun y _ ↦ coe_bidiscConjSecond _
    rw [isAntiholomorphicAt_opens_iff hev] at h0
    have h1 := h0.2 ((1 : ℂ), (0 : ℂ))
    rw [L.fderiv] at h1
    have hfalse : (_root_.Complex.I : ℂ) = -_root_.Complex.I := by
      simpa [hL_apply] using congrArg Prod.fst h1
    exact _root_.Complex.I_ne_zero (by linear_combination hfalse / 2)
  exact ⟨hconn, hhyp, hprod, hinv.bijective, hsmooth, hdist_isom, hmet_isom, hnot_holo, hnot_anti⟩

end BidiscCounterexample

end Complex
