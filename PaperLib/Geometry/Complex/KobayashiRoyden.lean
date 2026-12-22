module

public import PaperLib.Geometry.Complex.KobayashiManifold

import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Kobayashi–Royden Infinitesimal Pseudometric, Indicatrix, and Functoriality

The Kobayashi–Royden infinitesimal pseudometric `κ_M(p; X)`, Kobayashi indicatrix `I_M(p)`,
holomorphic disc velocity `f'(0)`, chart and open-subset disc lifting with prescribed derivative,
comparison `γ_M ≤ κ_M` with the Carathéodory–Reiffen pseudometric, and holomorphic contraction /
biholomorphism invariance, developed under standard Lean axioms on top of
`Complex.holomorphicDiscs` and `TauCeti.caratheodoryReiffen`.

## Main declarations

* `Complex.holomorphicDiscDeriv`, `Complex.tangentSpaceCastModel_holomorphicDiscDeriv`,
  `Complex.exists_holomorphicDisc_lift_opens_deriv`: tangent velocity `f'(0) ∈ T_{f(0)} M` of a
  map `f : ℂ → M`, chart derivative evaluation, and lifting into an open subset `U : Opens E`
  with prescribed derivative at `0`.
* `Complex.kobayashiRoyden`, `Complex.kobayashiIndicatrix`, `Complex.mem_kobayashiIndicatrix_iff`:
  Kobayashi–Royden infinitesimal pseudometric `κ_M(p; X)` and open indicatrix `I_M(p)`.
* `Complex.kobayashiRoyden_eq_sInf_transport`, `Complex.kobayashiRoyden_set_bddBelow`,
  `Complex.kobayashiRoyden_le`, `Complex.exists_chart_disc_kobayashiRoyden`,
  `Complex.kobayashiRoyden_set_nonempty`, `Complex.kobayashiRoyden_nonneg`,
  `Complex.kobayashiRoyden_zero_vec`, `Complex.kobayashiRoyden_smul`:
  transport characterization, local chart disc witness `(2 / R) * ‖X‖`, nonnegativity, and
  complex homogeneity `κ_M(p; c • X) = ‖c‖ * κ_M(p; X)`.
* `Complex.caratheodoryReiffen_le_kobayashiRoyden`, `Complex.kobayashiRoyden_map_le`,
  `Complex.kobayashiRoyden_of_diffeomorph`:
  infinitesimal comparison `γ_M ≤ κ_M`, holomorphic contraction, and biholomorphism invariance.

## References

* Anand Chavan, *Rigidity of Kobayashi isometries of a class of 2-dimensional Lempert
  manifolds*, arXiv:2509.05480 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set TopologicalSpace Topology TauCeti
open scoped ContDiff Manifold

namespace Complex

/-! ### 1. Kobayashi–Royden infinitesimal pseudometric and indicatrix -/

section KobayashiRoydenMetric

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Complex velocity vector `f'(0) ∈ T_{f(0)} M` of a map `f : ℂ → M` at the origin. -/
noncomputable def holomorphicDiscDeriv (f : ℂ → M) : TangentSpace 𝓘(ℂ, E) (f 0) :=
  mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f 0 ((NormedSpace.fromTangentSpace (𝕜 := ℂ) (0 : ℂ)).symm 1)

/-- Definitional unfolding of `Complex.holomorphicDiscDeriv`. -/
theorem holomorphicDiscDeriv_def (f : ℂ → M) :
    holomorphicDiscDeriv E M f =
      mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f 0 ((NormedSpace.fromTangentSpace (𝕜 := ℂ) (0 : ℂ)).symm 1) := by
  rfl

/-- Kobayashi–Royden infinitesimal pseudometric `κ_M(p; X)` on a complex manifold `M`, defined as
`inf {‖α‖ | f ∈ 𝒪(𝔻, M), f(0) = p, α • f'(0) = X}`. -/
noncomputable def kobayashiRoyden (p : M) (X : TangentSpace 𝓘(ℂ, E) p) : ℝ :=
  sInf {r : ℝ | ∃ (f : ℂ → M) (α : ℂ), f ∈ holomorphicDiscs E M ∧ f 0 = p ∧
    α • tangentSpaceCastModel 𝓘(ℂ, E) (f 0) (holomorphicDiscDeriv E M f) =
      tangentSpaceCastModel 𝓘(ℂ, E) p X ∧ r = ‖α‖}

/-- Definitional unfolding of `Complex.kobayashiRoyden`. -/
theorem kobayashiRoyden_def (p : M) (X : TangentSpace 𝓘(ℂ, E) p) :
    kobayashiRoyden E M p X =
      sInf {r : ℝ | ∃ (f : ℂ → M) (α : ℂ), f ∈ holomorphicDiscs E M ∧ f 0 = p ∧
        α • tangentSpaceCastModel 𝓘(ℂ, E) (f 0) (holomorphicDiscDeriv E M f) =
          tangentSpaceCastModel 𝓘(ℂ, E) p X ∧ r = ‖α‖} := by
  rfl

/-- Kobayashi indicatrix `I_M(p) = {X ∈ T_p M | κ_M(p; X) < 1}` at a point `p : M`. -/
def kobayashiIndicatrix (p : M) : Set (TangentSpace 𝓘(ℂ, E) p) :=
  {X | kobayashiRoyden E M p X < 1}

/-- Definitional unfolding of `Complex.kobayashiIndicatrix`. -/
theorem kobayashiIndicatrix_def (p : M) :
    kobayashiIndicatrix E M p = {X | kobayashiRoyden E M p X < 1} := by
  rfl

variable {E M}

/-- Membership characterization for `Complex.kobayashiIndicatrix`. -/
@[simp, grind =]
theorem mem_kobayashiIndicatrix_iff {p : M} {X : TangentSpace 𝓘(ℂ, E) p} :
    X ∈ kobayashiIndicatrix E M p ↔ kobayashiRoyden E M p X < 1 := by
  rfl

/-- Chart coordinate evaluation of `holomorphicDiscDeriv`: in the preferred chart at `f 0`,
`holomorphicDiscDeriv E M f` equals `deriv (chartAt E (f 0) ∘ f) 0`. -/
theorem tangentSpaceCastModel_holomorphicDiscDeriv {f : ℂ → M}
    (hf : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f 0) :
    tangentSpaceCastModel 𝓘(ℂ, E) (f 0) (holomorphicDiscDeriv E M f) =
      deriv (chartAt E (f 0) ∘ f) 0 := by
  have h := hf.tangentSpaceCastModel_mfderiv_apply
    ((NormedSpace.fromTangentSpace (𝕜 := ℂ) (0 : ℂ)).symm 1)
  simpa [holomorphicDiscDeriv_def, NormedSpace.fromTangentSpace, writtenInExtChartAt,
    fderiv_apply_one_eq_deriv] using h

/-- Lift of a holomorphic map `g : ℂ → E` mapping `Metric.ball (0 : ℂ) 1` into a nonempty
`U : Opens E` to an admissible holomorphic disc `φ ∈ holomorphicDiscs E U`, preserving values on
the unit disc and its derivative at `0`. -/
theorem exists_holomorphicDisc_lift_opens_deriv {U : Opens E} (hU : (U : Set E).Nonempty)
    {g : ℂ → E} (hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hg_maps : ∀ ζ : ℂ, ‖ζ‖ < 1 → g ζ ∈ U) :
    ∃ φ ∈ holomorphicDiscs E U, (∀ ζ : ℂ, ‖ζ‖ < 1 → (φ ζ : E) = g ζ) ∧
      tangentSpaceCastModel 𝓘(ℂ, E) (φ 0) (holomorphicDiscDeriv E U φ) = deriv g 0 := by
  obtain ⟨φ, hφ_disc, hval⟩ := exists_holomorphicDisc_lift_opens hU hg_diff hg_maps
  have hev : (Subtype.val : U → E) ∘ φ =ᶠ[𝓝 (0 : ℂ)] g := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with ζ hζ
    exact hval ζ (mem_ball_zero_iff.mp hζ)
  have h1 := Manifold.mfderiv_subtype_val_comp_apply (I := 𝓘(ℂ, E)) (J := 𝓘(ℂ, ℂ))
    (f := φ) (x := (0 : ℂ)) ((NormedSpace.fromTangentSpace (𝕜 := ℂ) (0 : ℂ)).symm 1)
  have h2 : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ((Subtype.val : U → E) ∘ φ) 0
      ((NormedSpace.fromTangentSpace (𝕜 := ℂ) (0 : ℂ)).symm 1) =
      mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, E) g 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℂ) (0 : ℂ)).symm 1) :=
    DFunLike.congr_fun (hev.mfderiv_eq (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, E))) _
  have h3 : tangentSpaceCastModel 𝓘(ℂ, E) (g 0)
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, E) g 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℂ) (0 : ℂ)).symm 1)) = deriv g 0 := by
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, fderiv_apply_one_eq_deriv,
      NormedSpace.fromTangentSpace, ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨φ, hφ_disc, hval, (h1.symm.trans h2).trans h3⟩

/-- Dependent-transport (`hp ▸ ·`) characterization of `kobayashiRoyden`. -/
theorem kobayashiRoyden_eq_sInf_transport (p : M) (X : TangentSpace 𝓘(ℂ, E) p) :
    kobayashiRoyden E M p X =
      sInf {r : ℝ | ∃ (f : ℂ → M) (α : ℂ), f ∈ holomorphicDiscs E M ∧
        ∃ hp : f 0 = p, α • (hp ▸ holomorphicDiscDeriv E M f : TangentSpace 𝓘(ℂ, E) p) = X ∧
          r = ‖α‖} := by
  rw [kobayashiRoyden_def]
  congr 1; ext r
  refine ⟨?_, ?_⟩
  · rintro ⟨f, α, hf, hp, hα, hr⟩
    subst hp
    refine ⟨f, α, hf, rfl, (tangentSpaceCastModel 𝓘(ℂ, E) (f 0)).injective ?_, hr⟩
    simpa only [map_smul] using hα
  · rintro ⟨f, α, hf, hp, hα, hr⟩
    subst hp
    have hα' : α • tangentSpaceCastModel 𝓘(ℂ, E) (f 0) (holomorphicDiscDeriv E M f) =
        tangentSpaceCastModel 𝓘(ℂ, E) (f 0) X := by
      simpa only [map_smul] using congrArg (tangentSpaceCastModel 𝓘(ℂ, E) (f 0)) hα
    exact ⟨f, α, hf, rfl, hα', hr⟩

/-- The defining set of `kobayashiRoyden` is bounded below by `0`. -/
theorem kobayashiRoyden_set_bddBelow (p : M) (X : TangentSpace 𝓘(ℂ, E) p) :
    BddBelow {r : ℝ | ∃ (f : ℂ → M) (α : ℂ), f ∈ holomorphicDiscs E M ∧ f 0 = p ∧
      α • tangentSpaceCastModel 𝓘(ℂ, E) (f 0) (holomorphicDiscDeriv E M f) =
        tangentSpaceCastModel 𝓘(ℂ, E) p X ∧ r = ‖α‖} :=
  ⟨0, by rintro _ ⟨_, α, -, -, -, rfl⟩; exact norm_nonneg α⟩

/-- Upper bound for `kobayashiRoyden` from an admissible holomorphic disc. -/
theorem kobayashiRoyden_le {p : M} {X : TangentSpace 𝓘(ℂ, E) p} {f : ℂ → M}
    (hf : f ∈ holomorphicDiscs E M) (hp : f 0 = p) {α : ℂ}
    (hα : α • tangentSpaceCastModel 𝓘(ℂ, E) (f 0) (holomorphicDiscDeriv E M f) =
      tangentSpaceCastModel 𝓘(ℂ, E) p X) :
    kobayashiRoyden E M p X ≤ ‖α‖ :=
  csInf_le (kobayashiRoyden_set_bddBelow p X) ⟨f, α, hf, hp, hα, rfl⟩

/-- Explicit local chart witness and linear upper bound `(2 / R) * ‖X‖` for `kobayashiRoyden`. -/
theorem exists_chart_disc_kobayashiRoyden [IsManifold 𝓘(ℂ, E) 1 M] (p : M) {R : ℝ}
    (hR : 0 < R) (hball : Metric.ball (chartAt E p p) R ⊆ (chartAt E p).target)
    (X : TangentSpace 𝓘(ℂ, E) p) :
    ∃ (f : ℂ → M) (α : ℂ), f ∈ holomorphicDiscs E M ∧ f 0 = p ∧
      α • tangentSpaceCastModel 𝓘(ℂ, E) (f 0) (holomorphicDiscDeriv E M f) =
        tangentSpaceCastModel 𝓘(ℂ, E) p X ∧
      ‖α‖ = (2 / R) * ‖tangentSpaceCastModel 𝓘(ℂ, E) p X‖ := by
  let u : E := tangentSpaceCastModel 𝓘(ℂ, E) p X
  by_cases hu : u = 0
  · refine ⟨fun _ ↦ p, 0, const_mem_holomorphicDiscs (E := E) p, rfl, ?_, ?_⟩ <;>
      simp [u, hu]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let e := chartAt E p
    let c : ℝ := R / (2 * ‖u‖)
    have hc_pos : 0 < c := by positivity
    let g : ℂ → E := fun ζ ↦ e p + ζ • (c • u)
    have hg_maps : MapsTo g (Metric.ball (0 : ℂ) 1) e.target := fun ζ hζ ↦ hball <| by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
        Real.norm_of_nonneg hc_pos.le]
      have hcu : c * ‖u‖ = R / 2 := by dsimp only [c]; field_simp [hu_pos.ne']
      rw [hcu]
      calc ‖ζ‖ * (R / 2) < 1 * (R / 2) := mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp hζ)
            (half_pos hR)
        _ < R := by linarith
    have hg_diff : Differentiable ℂ g :=
      (differentiable_const (e p)).add (differentiable_id.smul_const (c • u))
    have hsymm_md : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm e.target :=
      (contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (x := p)).mdifferentiableOn one_ne_zero
    let f : ℂ → M := e.symm ∘ g
    have hf_disc : f ∈ holomorphicDiscs E M := mem_holomorphicDiscs_iff.mpr fun ζ hζ ↦
      ((hsymm_md.mdifferentiableAt (e.open_target.mem_nhds (hg_maps hζ))).comp ζ
        (hg_diff.differentiableAt.mdifferentiableAt)).mdifferentiableWithinAt
    have hf0 : f 0 = p := by simp [f, g, e, (chartAt E p).left_inv (mem_chart_source E p)]
    have hev : chartAt E (f 0) ∘ f =ᶠ[𝓝 (0 : ℂ)] g := by
      rw [hf0]
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with ζ hζ
      exact e.right_inv (hg_maps hζ)
    have hderiv_g : HasDerivAt g (c • u) 0 := by
      have h1 : HasDerivAt (fun ζ : ℂ ↦ e p + ζ • (c • u)) (0 + (1 : ℂ) • (c • u)) 0 :=
        (hasDerivAt_const (0 : ℂ) (e p)).add ((hasDerivAt_id (0 : ℂ)).smul_const (c • u))
      simpa only [zero_add, one_smul] using h1
    have hderiv : tangentSpaceCastModel 𝓘(ℂ, E) (f 0) (holomorphicDiscDeriv E M f) = c • u := by
      rw [tangentSpaceCastModel_holomorphicDiscDeriv
        ((mem_holomorphicDiscs_iff.mp hf_disc).mdifferentiableAt
          (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))),
        hev.deriv_eq, hderiv_g.deriv]
    let α : ℂ := ((c⁻¹ : ℝ) : ℂ)
    refine ⟨f, α, hf_disc, hf0, ?_, ?_⟩
    · dsimp only [α]
      rw [hderiv, _root_.Complex.coe_smul, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
    · dsimp only [α, c]
      rw [_root_.Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), inv_div]
      ring

/-- On a `C^1` complex manifold, the defining set of `kobayashiRoyden E M p X` is nonempty. -/
theorem kobayashiRoyden_set_nonempty [IsManifold 𝓘(ℂ, E) 1 M] (p : M)
    (X : TangentSpace 𝓘(ℂ, E) p) :
    {r : ℝ | ∃ (f : ℂ → M) (α : ℂ), f ∈ holomorphicDiscs E M ∧ f 0 = p ∧
      α • tangentSpaceCastModel 𝓘(ℂ, E) (f 0) (holomorphicDiscDeriv E M f) =
        tangentSpaceCastModel 𝓘(ℂ, E) p X ∧ r = ‖α‖}.Nonempty := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp (chartAt E p).open_target (chartAt E p p)
    ((chartAt E p).map_source (mem_chart_source E p))
  obtain ⟨f, α, hf, hp, hα, -⟩ := exists_chart_disc_kobayashiRoyden p hR hball X
  exact ⟨‖α‖, f, α, hf, hp, hα, rfl⟩

/-- Nonnegativity of `kobayashiRoyden`. -/
theorem kobayashiRoyden_nonneg (p : M) (X : TangentSpace 𝓘(ℂ, E) p) :
    0 ≤ kobayashiRoyden E M p X :=
  Real.sInf_nonneg fun _ ⟨_, α, _, _, _, h⟩ ↦ h ▸ norm_nonneg α

/-- Vanishing of `kobayashiRoyden` on the zero tangent vector. -/
@[simp]
theorem kobayashiRoyden_zero_vec (p : M) : kobayashiRoyden E M p 0 = 0 :=
  le_antisymm (by
    have h0 := kobayashiRoyden_le (p := p) (X := 0) (const_mem_holomorphicDiscs (E := E) p) rfl
      (α := 0) (by simp)
    simpa using h0) (kobayashiRoyden_nonneg p 0)

/-- Complex homogeneity `κ_M(p; c • X) = ‖c‖ * κ_M(p; X)` of `kobayashiRoyden`. -/
theorem kobayashiRoyden_smul [IsManifold 𝓘(ℂ, E) 1 M] (p : M) (c : ℂ)
    (X : TangentSpace 𝓘(ℂ, E) p) :
    kobayashiRoyden E M p (c • X) = ‖c‖ * kobayashiRoyden E M p X := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hmul : ∀ (a : ℂ) (Y : TangentSpace 𝓘(ℂ, E) p), a ≠ 0 →
        kobayashiRoyden E M p (a • Y) ≤ ‖a‖ * kobayashiRoyden E M p Y := fun a Y ha ↦ by
      have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      rw [← div_le_iff₀' ha_pos]
      refine le_csInf (kobayashiRoyden_set_nonempty p Y) ?_
      rintro _ ⟨f, α, hf, hp, hα, rfl⟩
      rw [div_le_iff₀' ha_pos, ← norm_mul]
      refine kobayashiRoyden_le hf hp ?_
      rw [mul_smul, hα, map_smul]
    refine le_antisymm (hmul c X hc) ?_
    have hinv := hmul c⁻¹ (c • X) (inv_ne_zero hc)
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp hinv

/-- **Infinitesimal comparison `γ_M ≤ κ_M`**: the Carathéodory–Reiffen pseudometric is bounded
above by the Kobayashi–Royden pseudometric. -/
theorem caratheodoryReiffen_le_kobayashiRoyden [IsManifold 𝓘(ℂ, E) 1 M] (p : M)
    (X : TangentSpace 𝓘(ℂ, E) p) :
    caratheodoryReiffen E M p X ≤ kobayashiRoyden E M p X := by
  refine le_csInf (kobayashiRoyden_set_nonempty p X) ?_
  rintro _ ⟨f, α, hf, hp, hα, rfl⟩
  subst hp
  have hX : X = α • holomorphicDiscDeriv E M f :=
    (tangentSpaceCastModel 𝓘(ℂ, E) (f 0)).injective (by simpa only [map_smul] using hα.symm)
  rw [hX]
  refine caratheodoryReiffen_le (f 0) _ fun F hF hmaps hFp ↦ ?_
  have hg_diff : DifferentiableOn ℂ (F ∘ f) (Metric.ball (0 : ℂ) 1) := fun ζ hζ ↦
    (mdifferentiableAt_iff_differentiableAt.mp
      ((hF _).comp ζ ((mem_holomorphicDiscs_iff.mp hf).mdifferentiableAt
        (isOpen_ball.mem_nhds hζ)))).differentiableWithinAt
  have hg_maps : MapsTo (F ∘ f) (Metric.ball (0 : ℂ) 1) (Metric.closedBall ((F ∘ f) 0) 1) := by
    intro ζ _
    simpa [Function.comp_apply, hFp] using ball_subset_closedBall (hmaps (f ζ))
  have hderiv_le : ‖deriv (F ∘ f) 0‖ ≤ 1 :=
    _root_.Complex.norm_deriv_le_one_of_mapsTo_ball hg_diff hg_maps zero_lt_one
  have hf0 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f 0 :=
    (mem_holomorphicDiscs_iff.mp hf).mdifferentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have hchain : mvfderiv 𝓘(ℂ, E) F (f 0) (holomorphicDiscDeriv E M f) = deriv (F ∘ f) 0 := by
    rw [holomorphicDiscDeriv_def, ← mvfderiv_comp_apply 0 (hF (f 0)) hf0, mvfderiv_eq_fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, fderiv_apply_one_eq_deriv]
  rw [map_smul, hchain, smul_eq_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg α) hderiv_le

end KobayashiRoydenMetric

/-! ### 2. Functoriality and biholomorphism invariance -/

section KobayashiRoydenFunctoriality

variable {E E' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E' N]

/-- **Holomorphic contraction** of `kobayashiRoyden`. -/
theorem kobayashiRoyden_map_le [IsManifold 𝓘(ℂ, E) 1 M] {Φ : M → N}
    (hΦ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') Φ) (p : M) (X : TangentSpace 𝓘(ℂ, E) p) :
    kobayashiRoyden E' N (Φ p) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') Φ p X) ≤ kobayashiRoyden E M p X := by
  refine le_csInf (kobayashiRoyden_set_nonempty p X) ?_
  rintro _ ⟨f, α, hf, hp, hα, rfl⟩
  subst hp
  have hX : X = α • holomorphicDiscDeriv E M f :=
    (tangentSpaceCastModel 𝓘(ℂ, E) (f 0)).injective (by simpa only [map_smul] using hα.symm)
  refine kobayashiRoyden_le (comp_mem_holomorphicDiscs hΦ hf) rfl ?_
  have hf0 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f 0 :=
    (mem_holomorphicDiscs_iff.mp hf).mdifferentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have hcomp : holomorphicDiscDeriv E' N (Φ ∘ f) =
      mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') Φ (f 0) (holomorphicDiscDeriv E M f) := by
    rw [holomorphicDiscDeriv_def, holomorphicDiscDeriv_def,
      mfderiv_comp 0 (hΦ (f 0)) hf0, ContinuousLinearMap.comp_apply]
  rw [hX, map_smul, Function.comp_apply, map_smul, hcomp]

/-- **Biholomorphism invariance** of `kobayashiRoyden`. -/
theorem kobayashiRoyden_of_diffeomorph [IsManifold 𝓘(ℂ, E) 1 M] [IsManifold 𝓘(ℂ, E') 1 N]
    (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E')⟯ N) (p : M) (X : TangentSpace 𝓘(ℂ, E) p) :
    kobayashiRoyden E' N (Φ p) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') Φ p X) = kobayashiRoyden E M p X := by
  have hΦ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') Φ := Φ.mdifferentiable (by simp)
  have hΨ : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) Φ.symm := Φ.symm.mdifferentiable (by simp)
  refine le_antisymm (kobayashiRoyden_map_le hΦ p X) ?_
  refine le_csInf (kobayashiRoyden_set_nonempty (Φ p) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') Φ p X)) ?_
  rintro _ ⟨f, α, hf, hfp, hα, rfl⟩
  have hg_disc : (Φ.symm ∘ f) ∈ holomorphicDiscs E M := comp_mem_holomorphicDiscs hΨ hf
  have hg0 : (Φ.symm ∘ f) 0 = p := by simp [Function.comp_apply, hfp]
  refine kobayashiRoyden_le hg_disc hg0 ?_
  have hf0 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E') f 0 :=
    (mem_holomorphicDiscs_iff.mp hf).mdifferentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have hchain : holomorphicDiscDeriv E M (Φ.symm ∘ f) =
      mfderiv 𝓘(ℂ, E') 𝓘(ℂ, E) Φ.symm (f 0) (holomorphicDiscDeriv E' N f) := by
    rw [holomorphicDiscDeriv_def, holomorphicDiscDeriv_def,
      mfderiv_comp 0 (hΨ (f 0)) hf0, ContinuousLinearMap.comp_apply]
  have hid : Φ.symm ∘ Φ = id := funext Φ.symm_apply_apply
  have hc := DFunLike.congr_fun (mfderiv_comp p (hΨ (Φ p)) (hΦ p)).symm X
  rw [ContinuousLinearMap.comp_apply] at hc
  have hdiff_id : tangentSpaceCastModel 𝓘(ℂ, E) ((Φ.symm ∘ Φ) p)
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (Φ.symm ∘ Φ) p X) =
      tangentSpaceCastModel 𝓘(ℂ, E) p X := by
    have h1 := ((hΨ (Φ p)).comp p (hΦ p)).tangentSpaceCastModel_mfderiv_apply X
    have hw : writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E) p (Φ.symm ∘ Φ) =ᶠ[𝓝 (extChartAt 𝓘(ℂ, E) p p)]
        id := by
      filter_upwards [(isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)] with u hu
      change (extChartAt 𝓘(ℂ, E) ((Φ.symm ∘ Φ) p))
          ((Φ.symm ∘ Φ) ((extChartAt 𝓘(ℂ, E) p).symm u)) = u
      rw [hid]
      change extChartAt 𝓘(ℂ, E) p ((extChartAt 𝓘(ℂ, E) p).symm u) = u
      exact (extChartAt 𝓘(ℂ, E) p).right_inv hu
    have hfw : fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E) p (Φ.symm ∘ Φ))
        (extChartAt 𝓘(ℂ, E) p p) =
        fderiv ℂ (fun y : E ↦ y) (extChartAt 𝓘(ℂ, E) p p) := hw.fderiv_eq
    rw [hfw, fderiv_fun_id, ContinuousLinearMap.id_apply] at h1
    exact h1
  have hleft : tangentSpaceCastModel 𝓘(ℂ, E) ((Φ.symm ∘ f) 0)
      (α • holomorphicDiscDeriv E M (Φ.symm ∘ f)) =
      tangentSpaceCastModel 𝓘(ℂ, E) p X := by
    let Y₀ : TangentSpace 𝓘(ℂ, E') (f 0) :=
      (tangentSpaceCastModel 𝓘(ℂ, E') (f 0)).symm
        (tangentSpaceCastModel 𝓘(ℂ, E') (Φ p) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') Φ p X))
    have hα_pt : α • holomorphicDiscDeriv E' N f = Y₀ :=
      (tangentSpaceCastModel 𝓘(ℂ, E') (f 0)).injective (by simpa [Y₀] using hα)
    have hEq1 : tangentSpaceCastModel 𝓘(ℂ, E) ((Φ.symm ∘ f) 0)
        (α • holomorphicDiscDeriv E M (Φ.symm ∘ f)) =
        tangentSpaceCastModel 𝓘(ℂ, E) (Φ.symm (f 0))
          (mfderiv 𝓘(ℂ, E') 𝓘(ℂ, E) Φ.symm (f 0) Y₀) := by
      rw [hchain, ← map_smul, hα_pt]; rfl
    have hEq2 : ∀ {q₁ q₂ : N} (hq : q₁ = q₂) (v : TangentSpace 𝓘(ℂ, E') q₂),
        tangentSpaceCastModel 𝓘(ℂ, E) (Φ.symm q₁)
          (mfderiv 𝓘(ℂ, E') 𝓘(ℂ, E) Φ.symm q₁
            ((tangentSpaceCastModel 𝓘(ℂ, E') q₁).symm (tangentSpaceCastModel 𝓘(ℂ, E') q₂ v))) =
        tangentSpaceCastModel 𝓘(ℂ, E) (Φ.symm q₂)
          (mfderiv 𝓘(ℂ, E') 𝓘(ℂ, E) Φ.symm q₂ v) := by
      rintro q _ rfl v
      rw [ContinuousLinearEquiv.symm_apply_apply]
    have hEq3 := hEq2 hfp (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') Φ p X)
    change tangentSpaceCastModel 𝓘(ℂ, E) (Φ.symm (f 0))
        (mfderiv 𝓘(ℂ, E') 𝓘(ℂ, E) Φ.symm (f 0) Y₀) = _ at hEq3
    rw [hEq1, hEq3, hc]
    exact hdiff_id
  rwa [map_smul] at hleft

end KobayashiRoydenFunctoriality

end Complex
