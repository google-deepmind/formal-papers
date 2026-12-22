module

public import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Strict Plurisubharmonicity and Core Sets of Domains

Develops the general (non-smooth) perturbation definition of strict plurisubharmonicity
(`Complex.IsStrictlyPlurisubharmonicOn` and `Complex.IsStrictlyPlurisubharmonicNear`), local
boundedness (`Complex.IsLocallyBoundedOn`), and the core sets `Complex.pshCore`,
`Complex.pshCoreLocBounded`, and `Complex.pshCoreSmooth` of Harz–Shcherbina–Tomassini and Harz.

## Main declarations

* `Complex.IsPlurisubharmonicOn.eq_bot_of_eqOn_bot_of_isConnected`: identity principle showing that
  a plurisubharmonic function on a connected open set which equals `⊥` on a nonempty open subset
  is identically `⊥`.
* `Complex.IsStrictlyPlurisubharmonicOn`, `Complex.IsStrictlyPlurisubharmonicNear`: smooth
  compactly supported perturbation definition of strict plurisubharmonicity on a set and near a
  point, with projection, congruence, monotonicity, additive, and positive-scaling API, plus
  ball-neighborhood and open-subset germ characterizations.
* `Complex.isStrictlyPlurisubharmonicOn_coe_of_isStrictlyPlurisubharmonicAt`,
  `Complex.isStrictlyPlurisubharmonicAt_of_isStrictlyPlurisubharmonicOn_coe`,
  `Complex.isStrictlyPlurisubharmonicOn_coe_iff_isStrictlyPlurisubharmonicAt`: equivalence with
  pointwise Levi-form positivity (`TauCeti.IsStrictlyPlurisubharmonicAt`) for `C²` functions on
  nonempty open subsets of finite-dimensional complex normed spaces.
* `Complex.isStrictlyPlurisubharmonicOn_norm_sq`,
  `Complex.not_isStrictlyPlurisubharmonicNear_of_constOn_complexDisc`,
  `Complex.not_isStrictlyPlurisubharmonicOn_const`,
  `Complex.not_isStrictlyPlurisubharmonicNear_of_eqOn_const`: strict plurisubharmonicity of the
  squared norm and obstructions from constancy on complex discs or open sets.
* `Complex.IsLocallyBoundedOn`, `Complex.isLocallyBoundedOn_coe_of_continuousOn`: local
  two-sided boundedness for `EReal`-valued functions.
* `Complex.pshCoreWith`, `Complex.pshCore`, `Complex.pshCoreLocBounded`, `Complex.pshCoreSmooth`:
  core sets for general, locally bounded, and `C^k` bounded-above plurisubharmonic functions,
  their inclusion chain, vanishing on bounded open sets in finite-dimensional complex inner
  product spaces, and general separation/witness criteria.
* `Complex.isStrictlyPlurisubharmonicOn_norm_sq_unitDisc`,
  `Complex.not_isStrictlyPlurisubharmonicOn_zero_unitDisc`,
  `Complex.pshCoreSmooth_top_unitDisc`, `Complex.pshCore_unitDisc`: non-vacuity and sharpness
  witnesses on the open unit disc in `ℂ`.

## References

* Tobias Harz, *On smoothing of plurisubharmonic functions on unbounded domains*,
  arXiv:2104.14448 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace Complex

/-! ### Identity principle for the `-∞` locus of a plurisubharmonic function -/

section BotIdentity

private lemma exists_real_upper_bound_on_compact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {u : X → EReal} (hu_top : ∀ x ∈ K, u x < ⊤)
    (hu_usc : UpperSemicontinuousOn u K) :
    ∃ M : ℝ, ∀ x ∈ K, u x ≤ (M : EReal) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  · obtain ⟨x₀, hx₀, hmax⟩ := hu_usc.exists_isMaxOn hne hK
    rcases eq_bot_or_bot_lt (u x₀) with hbot | hbot
    · exact ⟨0, fun x hx ↦ (isMaxOn_iff.1 hmax x hx).trans (hbot.trans_le bot_le)⟩
    · lift u x₀ to ℝ using ⟨(hu_top x₀ hx₀).ne, hbot.ne'⟩ with r hr
      exact ⟨r, fun x hx ↦ (isMaxOn_iff.1 hmax x hx).trans_eq hr.symm⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **Identity principle for the `-∞` locus.** If `u` is plurisubharmonic on a connected open set
`U` in a complex normed space and equals `⊥` on a nonempty open subset `W ⊆ U`, then `u` is
identically `⊥` on `U`. -/
theorem IsPlurisubharmonicOn.eq_bot_of_eqOn_bot_of_isConnected {u : V → EReal} {U W : Set V}
    (hU_open : IsOpen U) (hU_conn : IsConnected U) (hu : IsPlurisubharmonicOn u U)
    (hW_open : IsOpen W) (hW_sub : W ⊆ U) (hW_ne : W.Nonempty)
    (hbot : ∀ z ∈ W, u z = ⊥) :
    ∀ z ∈ U, u z = ⊥ := by
  let O : Set V := interior {z ∈ U | u z = ⊥}
  have hO_open : IsOpen O := isOpen_interior
  have hO_bot : ∀ z ∈ O, u z = ⊥ := fun _ hz ↦ (interior_subset hz).2
  have hW_sub_O : W ⊆ O := interior_maximal (fun z hz ↦ ⟨hW_sub hz, hbot z hz⟩) hW_open
  have hcl_sub : ∀ w ∈ U, w ∈ closure O → w ∈ O := by
    intro w hwU hw_cl
    obtain ⟨R₀, hR₀, hball₀⟩ := Metric.isOpen_iff.1 hU_open w hwU
    let R : ℝ := R₀ / 3
    have hR : 0 < R := by positivity
    have hball3 : ball w (3 * R) ⊆ U := by
      simpa [R, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)] using hball₀
    obtain ⟨p, hpO, hwp⟩ := Metric.mem_closure_iff.1 hw_cl R hR
    obtain ⟨δ, hδ, hp_ball⟩ := Metric.isOpen_iff.1 hO_open p hpO
    have hball_bot : ∀ q ∈ ball w R, u q = ⊥ := by
      intro q hq
      have hqU : q ∈ U := hball3 (ball_subset_ball (by linarith) hq)
      let v : V := p - q
      have hD : (fun ζ : ℂ ↦ q + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ U := by
        rintro _ ⟨ζ, hζ, rfl⟩
        apply hball3
        rw [mem_ball]
        have hζ1 : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.1 hζ
        have hdist_qp : dist p q < 2 * R := by
          have htri := dist_triangle p w q
          rw [dist_comm p w, dist_comm w q] at htri
          linarith [mem_ball.1 hq]
        calc dist (q + ζ • v) w
            ≤ dist (q + ζ • v) q + dist q w := dist_triangle _ _ _
          _ = ‖ζ‖ * dist p q + dist q w := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm]
          _ ≤ 1 * dist p q + dist q w := by gcongr
          _ < 3 * R := by linarith [mem_ball.1 hq]
      obtain ⟨M, hM⟩ := exists_real_upper_bound_on_compact
        ((isCompact_closedBall (0 : ℂ) 1).image (by fun_prop))
        (fun x hx ↦ hu.lt_top (hD hx)) (hu.upperSemicontinuousOn.mono hD)
      have hdef := hu.deficit_lintegral_le hqU hD fun θ _ ↦
        hM _ (mem_image_of_mem _ (sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ)))
      have hp_eq : q + circleMap 0 1 (2 * Real.pi) • v = p := by
        simp [circleMap, exp_two_pi_mul_I, v]
      have hγ_cont : Continuous fun θ : ℝ ↦ q + circleMap 0 1 θ • v := by fun_prop
      obtain ⟨η, hη, hη_ball⟩ :=
        Metric.continuousAt_iff.1 (hγ_cont.continuousAt (x := 2 * Real.pi)) δ hδ
      let η' : ℝ := min (η / 2) Real.pi
      have hη'_pos : 0 < η' := lt_min (half_pos hη) Real.pi_pos
      have htop_le : ⊤ ≤ ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          ((M : EReal) - u (q + circleMap 0 1 θ • v)).toENNReal := by
        calc (⊤ : ℝ≥0∞)
            = ⊤ * ENNReal.ofReal η' := (ENNReal.top_mul (ENNReal.ofReal_pos.2 hη'_pos).ne').symm
          _ = ∫⁻ _ in Ioc (2 * Real.pi - η') (2 * Real.pi), (⊤ : ℝ≥0∞) := by
              rw [setLIntegral_const, Real.volume_Ioc, sub_sub_cancel]
          _ ≤ ∫⁻ θ in Ioc (2 * Real.pi - η') (2 * Real.pi),
                ((M : EReal) - u (q + circleMap 0 1 θ • v)).toENNReal := by
              refine setLIntegral_mono' measurableSet_Ioc fun θ hθ ↦ ?_
              have hdist_θ : dist θ (2 * Real.pi) < η := by
                rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hθ.2)]
                linarith [min_le_left (η / 2) Real.pi, hθ.1, hη]
              simp [hO_bot _ (hp_ball (by simpa [hp_eq] using hη_ball hdist_θ))]
          _ ≤ ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
                ((M : EReal) - u (q + circleMap 0 1 θ • v)).toENNReal :=
              lintegral_mono_set fun θ hθ ↦
                ⟨by linarith [min_le_right (η / 2) Real.pi, Real.pi_pos, hθ.1], hθ.2⟩
      have htop_rhs : ⊤ ≤ ((M : EReal) - u q).toENNReal :=
        (ENNReal.mul_top (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)).symm.trans_le
          ((mul_le_mul_of_nonneg_left htop_le zero_le).trans hdef)
      by_contra hq_ne
      lift u q to ℝ using ⟨hu.ne_top hqU, hq_ne⟩ with r
      rw [← EReal.coe_sub, EReal.real_coe_toENNReal, top_le_iff] at htop_rhs
      exact ENNReal.ofReal_ne_top htop_rhs
    have hball_sub : ball w R ⊆ {z ∈ U | u z = ⊥} := fun q hq ↦
      ⟨hball3 (ball_subset_ball (by linarith) hq), hball_bot q hq⟩
    exact interior_maximal hball_sub isOpen_ball (mem_ball_self hR)
  have hUO_open : IsOpen (U \ O) := by
    have hUO_eq : U \ O = U ∩ (closure O)ᶜ := Set.ext fun w ↦
      ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hcl ↦ h2 (hcl_sub w h1 hcl)⟩,
        fun ⟨h1, hcl⟩ ↦ ⟨h1, fun h2 ↦ hcl (subset_closure h2)⟩⟩
    exact hUO_eq ▸ hU_open.inter isClosed_closure.isOpen_compl
  rcases hU_conn.isPreconnected.subset_or_subset hO_open hUO_open disjoint_sdiff_self_right
      (fun x hx ↦ by classical exact if h : x ∈ O then .inl h else .inr ⟨hx, h⟩) with h | h
  · exact fun z hz ↦ hO_bot z (h hz)
  · obtain ⟨z₀, hz₀⟩ := hW_ne; exact absurd (hW_sub_O hz₀) (h (hW_sub hz₀)).2

end BotIdentity

/-! ### General strict plurisubharmonicity on sets and near points -/

section StrictPsh

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A function `φ : V → EReal` is **strictly plurisubharmonic on `Ω`** if it is plurisubharmonic
on `Ω`, is not identically `⊥` on `Ω`, and remains plurisubharmonic on `Ω` after adding `ε * θ`
for every smooth compactly supported test function `θ : V → ℝ` with `tsupport θ ⊆ Ω` and all
sufficiently small `ε ∈ (-ε₀, ε₀)`. -/
def IsStrictlyPlurisubharmonicOn (φ : V → EReal) (Ω : Set V) : Prop :=
  IsPlurisubharmonicOn φ Ω ∧ (∃ z ∈ Ω, φ z ≠ ⊥) ∧
    ∀ θ : V → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ω →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo (-ε₀) ε₀,
        IsPlurisubharmonicOn (fun z ↦ φ z + ((ε * θ z : ℝ) : EReal)) Ω

/-- A function `φ : V → EReal` is **strictly plurisubharmonic near `z`** in `Ω` if there exists a
connected open neighborhood `U ⊆ Ω` of `z` on which `φ` is strictly plurisubharmonic. -/
def IsStrictlyPlurisubharmonicNear (φ : V → EReal) (Ω : Set V) (z : V) : Prop :=
  ∃ U : Set V, IsOpen U ∧ IsConnected U ∧ z ∈ U ∧ U ⊆ Ω ∧ IsStrictlyPlurisubharmonicOn φ U

theorem isStrictlyPlurisubharmonicOn_def (φ : V → EReal) (Ω : Set V) :
    IsStrictlyPlurisubharmonicOn φ Ω = (IsPlurisubharmonicOn φ Ω ∧ (∃ z ∈ Ω, φ z ≠ ⊥) ∧
      ∀ θ : V → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ω →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo (-ε₀) ε₀,
          IsPlurisubharmonicOn (fun z ↦ φ z + ((ε * θ z : ℝ) : EReal)) Ω) := rfl

@[simp, grind =]
theorem isStrictlyPlurisubharmonicOn_iff {φ : V → EReal} {Ω : Set V} :
    IsStrictlyPlurisubharmonicOn φ Ω ↔ IsPlurisubharmonicOn φ Ω ∧ (∃ z ∈ Ω, φ z ≠ ⊥) ∧
      ∀ θ : V → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ω →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo (-ε₀) ε₀,
          IsPlurisubharmonicOn (fun z ↦ φ z + ((ε * θ z : ℝ) : EReal)) Ω := Iff.rfl

theorem isStrictlyPlurisubharmonicNear_def (φ : V → EReal) (Ω : Set V) (z : V) :
    IsStrictlyPlurisubharmonicNear φ Ω z = (∃ U : Set V, IsOpen U ∧ IsConnected U ∧ z ∈ U ∧
      U ⊆ Ω ∧ IsStrictlyPlurisubharmonicOn φ U) := rfl

@[simp, grind =]
theorem isStrictlyPlurisubharmonicNear_iff {φ : V → EReal} {Ω : Set V} {z : V} :
    IsStrictlyPlurisubharmonicNear φ Ω z ↔ ∃ U : Set V, IsOpen U ∧ IsConnected U ∧ z ∈ U ∧
      U ⊆ Ω ∧ IsStrictlyPlurisubharmonicOn φ U := Iff.rfl

/-- A strictly plurisubharmonic function on `Ω` is plurisubharmonic on `Ω`. -/
theorem IsStrictlyPlurisubharmonicOn.isPlurisubharmonicOn {φ : V → EReal} {Ω : Set V}
    (h : IsStrictlyPlurisubharmonicOn φ Ω) : IsPlurisubharmonicOn φ Ω := h.1

/-- A strictly plurisubharmonic function on `Ω` is not identically `⊥` on `Ω`. -/
theorem IsStrictlyPlurisubharmonicOn.exists_ne_bot {φ : V → EReal} {Ω : Set V}
    (h : IsStrictlyPlurisubharmonicOn φ Ω) : ∃ z ∈ Ω, φ z ≠ ⊥ := h.2.1

/-- Stability of a strictly plurisubharmonic function under small smooth compactly supported
perturbations. -/
theorem IsStrictlyPlurisubharmonicOn.exists_perturb {φ : V → EReal} {Ω : Set V}
    (h : IsStrictlyPlurisubharmonicOn φ Ω) {θ : V → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hcomp : HasCompactSupport θ) (hsupp : tsupport θ ⊆ Ω) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo (-ε₀) ε₀,
      IsPlurisubharmonicOn (fun z ↦ φ z + ((ε * θ z : ℝ) : EReal)) Ω :=
  h.2.2 θ hθ hcomp hsupp

/-- Strict plurisubharmonicity on `Ω` depends only on the values of `φ` on `Ω`. -/
theorem IsStrictlyPlurisubharmonicOn.congr {φ₁ φ₂ : V → EReal} {Ω : Set V}
    (h : IsStrictlyPlurisubharmonicOn φ₁ Ω) (heq : EqOn φ₁ φ₂ Ω) :
    IsStrictlyPlurisubharmonicOn φ₂ Ω := by
  refine ⟨h.isPlurisubharmonicOn.congr heq, ?_, fun θ hθ hcomp hsupp ↦ ?_⟩
  · obtain ⟨z, hz, hne⟩ := h.exists_ne_bot; exact ⟨z, hz, heq hz ▸ hne⟩
  · obtain ⟨ε₀, hε₀, hpert⟩ := h.exists_perturb hθ hcomp hsupp
    exact ⟨ε₀, hε₀, fun ε hε ↦ (hpert ε hε).congr fun z hz ↦ by dsimp only; rw [heq hz]⟩

/-- Restricting a strictly plurisubharmonic function to a subset `U ⊆ Ω` on which it is not
identically `⊥` preserves strict plurisubharmonicity. -/
theorem IsStrictlyPlurisubharmonicOn.mono {φ : V → EReal} {Ω U : Set V}
    (h : IsStrictlyPlurisubharmonicOn φ Ω) (hU : U ⊆ Ω) (hne : ∃ z ∈ U, φ z ≠ ⊥) :
    IsStrictlyPlurisubharmonicOn φ U := by
  refine ⟨h.isPlurisubharmonicOn.mono hU, hne, fun θ hθ hcomp hsupp ↦ ?_⟩
  obtain ⟨ε₀, hε₀, hpert⟩ := h.exists_perturb hθ hcomp (hsupp.trans hU)
  exact ⟨ε₀, hε₀, fun ε hε ↦ (hpert ε hε).mono hU⟩

/-- Restricting a strictly plurisubharmonic function on a connected open set `Ω` to any nonempty
open subset `U ⊆ Ω` automatically preserves strict plurisubharmonicity. -/
theorem IsStrictlyPlurisubharmonicOn.mono_of_isConnected {φ : V → EReal} {Ω U : Set V}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (h : IsStrictlyPlurisubharmonicOn φ Ω)
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hU_sub : U ⊆ Ω) :
    IsStrictlyPlurisubharmonicOn φ U := by
  refine h.mono hU_sub ?_
  by_contra! hall
  obtain ⟨z, hz, hne⟩ := h.exists_ne_bot
  exact hne (h.isPlurisubharmonicOn.eq_bot_of_eqOn_bot_of_isConnected hΩ_open hΩ_conn hU_open
    hU_sub hU_ne hall z hz)

private lemma ereal_add_add_coe {a b : EReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (c : ℝ) :
    a + (b + (c : EReal)) = a + b + (c : EReal) := by
  rcases eq_bot_or_bot_lt a with rfl | ha_bot; · simp
  rcases eq_bot_or_bot_lt b with rfl | hb_bot; · simp
  lift a to ℝ using ⟨ha, ha_bot.ne'⟩ with ra
  lift b to ℝ using ⟨hb, hb_bot.ne'⟩ with rb
  norm_cast; ring

private lemma ereal_add_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ := by
  rcases eq_top_or_lt_top a with rfl | ha_top
  · rcases eq_top_or_lt_top b with rfl | hb_top; · simp
    lift b to ℝ using ⟨hb_top.ne, hb⟩ with rb; simp
  · lift a to ℝ using ⟨ha_top.ne, ha⟩ with ra
    rcases eq_top_or_lt_top b with rfl | hb_top; · simp
    lift b to ℝ using ⟨hb_top.ne, hb⟩ with rb; norm_cast; exact EReal.coe_ne_bot _

/-- The sum of a plurisubharmonic function `u` and a strictly plurisubharmonic function `v` on `Ω`
is strictly plurisubharmonic on `Ω`, provided `u` and `v` are simultaneously not `⊥` at some point
of `Ω`. -/
theorem IsStrictlyPlurisubharmonicOn.add_left {u v : V → EReal} {Ω : Set V}
    (hu : IsPlurisubharmonicOn u Ω) (hv : IsStrictlyPlurisubharmonicOn v Ω)
    (hne : ∃ z ∈ Ω, u z ≠ ⊥ ∧ v z ≠ ⊥) :
    IsStrictlyPlurisubharmonicOn (u + v) Ω := by
  refine ⟨hu.add hv.isPlurisubharmonicOn, ?_, fun θ hθ hcomp hsupp ↦ ?_⟩
  · obtain ⟨z, hz, hu_ne, hv_ne⟩ := hne; exact ⟨z, hz, ereal_add_ne_bot hu_ne hv_ne⟩
  · obtain ⟨ε₀, hε₀, hpert⟩ := hv.exists_perturb hθ hcomp hsupp
    refine ⟨ε₀, hε₀, fun ε hε ↦ (hu.add (hpert ε hε)).congr fun z hz ↦ ?_⟩
    exact ereal_add_add_coe (hu.ne_top hz) (hv.isPlurisubharmonicOn.ne_top hz) (ε * θ z)

/-- The sum of a strictly plurisubharmonic function `u` and a plurisubharmonic function `v` on `Ω`
is strictly plurisubharmonic on `Ω`, provided `u` and `v` are simultaneously not `⊥` at some point
of `Ω`. -/
theorem IsStrictlyPlurisubharmonicOn.add_right {u v : V → EReal} {Ω : Set V}
    (hu : IsStrictlyPlurisubharmonicOn u Ω) (hv : IsPlurisubharmonicOn v Ω)
    (hne : ∃ z ∈ Ω, u z ≠ ⊥ ∧ v z ≠ ⊥) :
    IsStrictlyPlurisubharmonicOn (u + v) Ω := by
  obtain ⟨z, hz, hu_ne, hv_ne⟩ := hne
  exact (hu.add_left hv ⟨z, hz, hv_ne, hu_ne⟩).congr fun w _ ↦ add_comm (v w) (u w)

/-- Adding a real-valued strictly plurisubharmonic function to a plurisubharmonic function that is
not identically `⊥` yields a strictly plurisubharmonic function. -/
theorem IsStrictlyPlurisubharmonicOn.add_coe_right {u : V → EReal} {f : V → ℝ} {Ω : Set V}
    (hu : IsPlurisubharmonicOn u Ω) (hne : ∃ z ∈ Ω, u z ≠ ⊥)
    (hf : IsStrictlyPlurisubharmonicOn (fun z ↦ (f z : EReal)) Ω) :
    IsStrictlyPlurisubharmonicOn (fun z ↦ u z + (f z : EReal)) Ω :=
  let ⟨z, hz, hu_ne⟩ := hne; hf.add_left hu ⟨z, hz, hu_ne, EReal.coe_ne_bot (f z)⟩

/-- Adding a plurisubharmonic function that is not identically `⊥` to a real-valued strictly
plurisubharmonic function yields a strictly plurisubharmonic function. -/
theorem IsStrictlyPlurisubharmonicOn.add_coe_left {f : V → ℝ} {u : V → EReal} {Ω : Set V}
    (hf : IsStrictlyPlurisubharmonicOn (fun z ↦ (f z : EReal)) Ω)
    (hu : IsPlurisubharmonicOn u Ω) (hne : ∃ z ∈ Ω, u z ≠ ⊥) :
    IsStrictlyPlurisubharmonicOn (fun z ↦ (f z : EReal) + u z) Ω :=
  let ⟨z, hz, hu_ne⟩ := hne; hf.add_right hu ⟨z, hz, EReal.coe_ne_bot (f z), hu_ne⟩

/-- Adding a real constant preserves strict plurisubharmonicity on `Ω`. -/
theorem IsStrictlyPlurisubharmonicOn.add_const {φ : V → EReal} {Ω : Set V}
    (h : IsStrictlyPlurisubharmonicOn φ Ω) (c : ℝ) :
    IsStrictlyPlurisubharmonicOn (fun z ↦ φ z + (c : EReal)) Ω :=
  let ⟨z, hz, hne⟩ := h.exists_ne_bot
  h.add_right (isPlurisubharmonicOn_coe_const c Ω) ⟨z, hz, hne, EReal.coe_ne_bot c⟩

/-- Positive real scaling preserves strict plurisubharmonicity on `Ω`. -/
theorem IsStrictlyPlurisubharmonicOn.const_mul {φ : V → EReal} {Ω : Set V}
    (h : IsStrictlyPlurisubharmonicOn φ Ω) {c : ℝ} (hc : 0 < c) :
    IsStrictlyPlurisubharmonicOn (fun z ↦ (c : EReal) * φ z) Ω := by
  refine ⟨h.isPlurisubharmonicOn.const_mul hc.le, ?_, fun θ hθ hcomp hsupp ↦ ?_⟩
  · obtain ⟨z, hz, hne⟩ := h.exists_ne_bot
    lift φ z to ℝ using ⟨h.isPlurisubharmonicOn.ne_top hz, hne⟩ with r hr
    exact ⟨z, hz, by rw [← hr, ← EReal.coe_mul]; exact EReal.coe_ne_bot _⟩
  · obtain ⟨ε₀, hε₀, hpert⟩ := h.exists_perturb hθ hcomp hsupp
    refine ⟨c * ε₀, mul_pos hc hε₀, fun ε hε ↦ ?_⟩
    have hε_div : ε / c ∈ Ioo (-ε₀) ε₀ :=
      ⟨(lt_div_iff₀ hc).2 (by linarith [hε.1]), (div_lt_iff₀ hc).2 (by linarith [hε.2])⟩
    refine ((hpert (ε / c) hε_div).const_mul hc.le).congr fun z hz ↦ ?_
    rcases eq_bot_or_bot_lt (φ z) with hbot | hbot
    · simp [hbot, EReal.coe_mul_bot_of_pos hc]
    · lift φ z to ℝ using ⟨h.isPlurisubharmonicOn.ne_top hz, hbot.ne'⟩ with r
      norm_cast; field_simp [hc.ne']

/-- If `φ` is strictly plurisubharmonic near `z` in `Ω`, then `z ∈ Ω`. -/
theorem IsStrictlyPlurisubharmonicNear.mem {φ : V → EReal} {Ω : Set V} {z : V}
    (h : IsStrictlyPlurisubharmonicNear φ Ω z) : z ∈ Ω := let ⟨_, _, _, hz, hU, _⟩ := h; hU hz

/-- Strict plurisubharmonicity near `z` in `Ω` depends only on the values of `φ` on `Ω`. -/
theorem IsStrictlyPlurisubharmonicNear.congr {φ₁ φ₂ : V → EReal} {Ω : Set V} {z : V}
    (h : IsStrictlyPlurisubharmonicNear φ₁ Ω z) (heq : EqOn φ₁ φ₂ Ω) :
    IsStrictlyPlurisubharmonicNear φ₂ Ω z :=
  let ⟨U, ho, hc, hz, hU, hs⟩ := h; ⟨U, ho, hc, hz, hU, hs.congr (heq.mono hU)⟩

/-- Strict plurisubharmonicity near `z` is monotone in the ambient set `Ω`. -/
theorem IsStrictlyPlurisubharmonicNear.mono {φ : V → EReal} {U Ω : Set V} {z : V}
    (h : IsStrictlyPlurisubharmonicNear φ U z) (hsub : U ⊆ Ω) :
    IsStrictlyPlurisubharmonicNear φ Ω z :=
  let ⟨W, ho, hc, hz, hW, hs⟩ := h; ⟨W, ho, hc, hz, hW.trans hsub, hs⟩

/-- Adding a real constant preserves strict plurisubharmonicity near `z`. -/
theorem IsStrictlyPlurisubharmonicNear.add_const {φ : V → EReal} {Ω : Set V} {z : V}
    (h : IsStrictlyPlurisubharmonicNear φ Ω z) (c : ℝ) :
    IsStrictlyPlurisubharmonicNear (fun w ↦ φ w + (c : EReal)) Ω z :=
  let ⟨U, ho, hc, hz, hU, hs⟩ := h; ⟨U, ho, hc, hz, hU, hs.add_const c⟩

/-- Adding a plurisubharmonic function `u` not `⊥` at `z` on the left preserves strict
plurisubharmonicity near `z` when `v z ≠ ⊥`. -/
theorem IsStrictlyPlurisubharmonicNear.add_left {u v : V → EReal} {Ω : Set V} {z : V}
    (hu : IsPlurisubharmonicOn u Ω) (hv : IsStrictlyPlurisubharmonicNear v Ω z)
    (hu_ne : u z ≠ ⊥) (hv_ne : v z ≠ ⊥) : IsStrictlyPlurisubharmonicNear (u + v) Ω z :=
  let ⟨U, ho, hc, hz, hU, hs⟩ := hv
  ⟨U, ho, hc, hz, hU, hs.add_left (hu.mono hU) ⟨z, hz, hu_ne, hv_ne⟩⟩

/-- Adding a plurisubharmonic function `v` not `⊥` at `z` on the right preserves strict
plurisubharmonicity near `z` when `u z ≠ ⊥`. -/
theorem IsStrictlyPlurisubharmonicNear.add_right {u v : V → EReal} {Ω : Set V} {z : V}
    (hu : IsStrictlyPlurisubharmonicNear u Ω z) (hv : IsPlurisubharmonicOn v Ω)
    (hu_ne : u z ≠ ⊥) (hv_ne : v z ≠ ⊥) : IsStrictlyPlurisubharmonicNear (u + v) Ω z :=
  let ⟨U, ho, hc, hz, hU, hs⟩ := hu
  ⟨U, ho, hc, hz, hU, hs.add_right (hv.mono hU) ⟨z, hz, hu_ne, hv_ne⟩⟩

/-- On a preconnected open set `Ω`, strict plurisubharmonicity on `Ω` implies strict
plurisubharmonicity near every point of `Ω`. -/
theorem IsStrictlyPlurisubharmonicOn.isStrictlyPlurisubharmonicNear_of_isPreconnected
    {φ : V → EReal} {Ω : Set V} (hΩ : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (h : IsStrictlyPlurisubharmonicOn φ Ω) {z : V} (hz : z ∈ Ω) :
    IsStrictlyPlurisubharmonicNear φ Ω z := ⟨Ω, hΩ, ⟨⟨z, hz⟩, hΩ_conn⟩, hz, Subset.rfl, h⟩

/-- On an open set `Ω`, strict plurisubharmonicity on `Ω` implies strict plurisubharmonicity near
every point `z ∈ Ω` with `φ z ≠ ⊥`. -/
theorem IsStrictlyPlurisubharmonicOn.isStrictlyPlurisubharmonicNear_of_ne_bot
    {φ : V → EReal} {Ω : Set V} (hΩ : IsOpen Ω) (h : IsStrictlyPlurisubharmonicOn φ Ω)
    {z : V} (hz : z ∈ Ω) (hne : φ z ≠ ⊥) : IsStrictlyPlurisubharmonicNear φ Ω z := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ z hz
  exact ⟨ball z r, isOpen_ball, (convex_ball z r).isConnected (nonempty_ball.2 hr),
    mem_ball_self hr, hball, h.mono hball ⟨z, mem_ball_self hr, hne⟩⟩

/-- **Ball-neighborhood characterization.** `φ` is strictly plurisubharmonic near `z` in `Ω` if
and only if there exists an open ball `ball z r ⊆ Ω` (`0 < r`) on which `φ` is strictly
plurisubharmonic. -/
theorem isStrictlyPlurisubharmonicNear_iff_exists_ball {φ : V → EReal} {Ω : Set V} {z : V} :
    IsStrictlyPlurisubharmonicNear φ Ω z ↔
      ∃ r : ℝ, 0 < r ∧ ball z r ⊆ Ω ∧ IsStrictlyPlurisubharmonicOn φ (ball z r) := by
  constructor
  · rintro ⟨U, hU_open, hU_conn, hzU, hUΩ, hstrict⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU_open z hzU
    exact ⟨r, hr, hball.trans hUΩ,
      hstrict.mono_of_isConnected hU_open hU_conn isOpen_ball (nonempty_ball.2 hr) hball⟩
  · rintro ⟨r, hr, hball, hstrict⟩
    exact ⟨ball z r, isOpen_ball, (convex_ball z r).isConnected (nonempty_ball.2 hr),
      mem_ball_self hr, hball, hstrict⟩

/-- **Locality (germ invariance).** For any open subset `W ⊆ Ω` containing `z`, strict
plurisubharmonicity near `z` in `W` is equivalent to strict plurisubharmonicity near `z` in `Ω`. -/
theorem isStrictlyPlurisubharmonicNear_iff_of_isOpen_subset {φ : V → EReal} {W Ω : Set V}
    (hW : IsOpen W) {z : V} (hz : z ∈ W) (hWΩ : W ⊆ Ω) :
    IsStrictlyPlurisubharmonicNear φ W z ↔ IsStrictlyPlurisubharmonicNear φ Ω z := by
  refine ⟨fun h ↦ h.mono hWΩ, fun h ↦ ?_⟩
  rw [isStrictlyPlurisubharmonicNear_iff_exists_ball] at h ⊢
  obtain ⟨r₁, hr₁, _, hstrict₁⟩ := h
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.1 hW z hz
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, (ball_subset_ball (min_le_right _ _)).trans hball₂,
    hstrict₁.mono_of_isConnected isOpen_ball ((convex_ball z r₁).isConnected (nonempty_ball.2 hr₁))
      isOpen_ball (nonempty_ball.2 (lt_min hr₁ hr₂)) (ball_subset_ball (min_le_left _ _))⟩

end StrictPsh

/-! ### Equivalence with `TauCeti.IsStrictlyPlurisubharmonicAt` and obstructions -/

section SmoothEquivalence

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private lemma re_leviForm_add_smul {f θ : V → ℝ} {z : V} (hf : ContDiffAt ℝ 2 f z)
    (hθ : ContDiffAt ℝ 2 θ z) (ε : ℝ) (v : V) :
    (TauCeti.leviForm (fun w ↦ f w + ε • θ w) z v v).re =
      (TauCeti.leviForm f z v v).re + ε * (TauCeti.leviForm θ z v v).re := by
  have hεθ : ContDiffAt ℝ 2 (ε • θ) z := hθ.const_smul ε
  change (TauCeti.leviForm (f + ε • θ) z v v).re = _
  rw [TauCeti.leviForm_add hf hεθ, LinearMap.add_apply, LinearMap.add_apply,
    TauCeti.leviForm_smul]
  simp

private lemma exists_smooth_bump_dual_norm_sq [FiniteDimensional ℂ V] {U : Set V}
    (hU : IsOpen U) {z₀ : V} (hz₀ : z₀ ∈ U) {v : V} (hv : v ≠ 0) :
    ∃ (θ : V → ℝ) (ρ : ℝ) (ℓ : StrongDual ℂ V),
      0 < ρ ∧ closedBall z₀ ρ ⊆ U ∧ ℓ v = (‖v‖ : ℂ) ∧
      ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ U ∧
      (∀ w ∈ closedBall z₀ ρ, θ w = ‖ℓ (w - z₀)‖ ^ 2) := by
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  obtain ⟨ℓ, _, hℓv⟩ := exists_dual_vector ℂ v (norm_ne_zero_iff.2 hv)
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  let χ : ContDiffBump z₀ := ⟨R / 4, R / 2, by positivity, by linarith⟩
  let q : V → ℝ := fun w ↦ ‖ℓ (w - z₀)‖ ^ 2
  have hq_smooth : ContDiff ℝ ∞ q :=
    (contDiff_norm_sq ℂ).comp
      ((ℓ.contDiff.comp (contDiff_id.sub contDiff_const)).restrict_scalars ℝ)
  have hθ_supp : tsupport (fun w ↦ χ w * q w) ⊆ U :=
    (tsupport_mul_subset_left (f := (χ : V → ℝ)) (g := q)).trans
      (by rw [χ.tsupport_eq]; exact (closedBall_subset_ball (by dsimp [χ]; linarith)).trans hball)
  refine ⟨fun w ↦ χ w * q w, R / 4, ℓ, by positivity,
    (closedBall_subset_ball (by linarith)).trans hball, by simpa using hℓv,
    χ.contDiff.mul hq_smooth, χ.hasCompactSupport.mul_right, hθ_supp, fun w hw ↦ ?_⟩
  simp [q, χ.one_of_mem_closedBall hw]

/-- For a `C²` real-valued function `f` on a nonempty open subset `Ω` of a finite-dimensional
complex normed space, pointwise strict plurisubharmonicity (`TauCeti.IsStrictlyPlurisubharmonicAt`)
everywhere on `Ω` implies general strict plurisubharmonicity on `Ω`. -/
theorem isStrictlyPlurisubharmonicOn_coe_of_isStrictlyPlurisubharmonicAt [FiniteDimensional ℂ V]
    {f : V → ℝ} {Ω : Set V} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hf : ContDiffOn ℝ 2 f Ω)
    (hstrict : ∀ z ∈ Ω, TauCeti.IsStrictlyPlurisubharmonicAt f z) :
    IsStrictlyPlurisubharmonicOn (fun z ↦ (f z : EReal)) Ω := by
  refine ⟨isPlurisubharmonicOn_coe_of_isStrictlyPlurisubharmonicAt hΩ hf hstrict,
    let ⟨z, hz⟩ := hne; ⟨z, hz, EReal.coe_ne_bot _⟩, fun θ hθ hcomp hsupp ↦ ?_⟩
  have hf_d2 : ContinuousOn (fun x ↦ fderiv ℝ (fderiv ℝ f) x) Ω :=
    (hf.fderiv_of_isOpen hΩ (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hθ2 : ContDiff ℝ 2 θ := hθ.of_le (by simp)
  have hθ_d2 : ContinuousOn (fun x ↦ fderiv ℝ (fderiv ℝ θ) x) univ :=
    (hθ2.contDiffOn.fderiv_of_isOpen isOpen_univ (m := 1)
      (by norm_num)).continuousOn_fderiv_of_isOpen isOpen_univ le_rfl
  obtain ⟨c, hc, hle_f⟩ := hcomp.exists_pos_mul_sq_norm_le_re_leviForm (hf_d2.mono hsupp)
    fun x hx v hv ↦ by
      simpa only [TauCeti.leviForm_def] using
        (TauCeti.isStrictlyPlurisubharmonicAt_iff.1 (hstrict x (hsupp hx)) v hv)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (hθ_d2.mono (subset_univ _))
  let M' : ℝ := max M 0 + 1; have hM'_pos : 0 < M' := by positivity
  let ε₀ : ℝ := 2 * c / M'
  refine ⟨ε₀, by positivity, fun ε hε ↦ ?_⟩
  rw [show (fun z ↦ (f z : EReal) + ((ε * θ z : ℝ) : EReal)) =
      fun z ↦ ((f z + ε • θ z : ℝ) : EReal) from funext fun _ ↦ (EReal.coe_add _ _).symm]
  refine (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hΩ
    (hf.add (hθ2.const_smul ε).contDiffOn)).2 fun z hz v ↦ ?_
  rw [re_leviForm_add_smul (hf.contDiffAt (hΩ.mem_nhds hz)) hθ2.contDiffAt ε v]
  by_cases hzK : z ∈ tsupport θ
  · have hf_ge : c * ‖v‖ ^ 2 ≤ (TauCeti.leviForm f z v v).re := by
      simpa only [TauCeti.leviForm_def] using hle_f z hzK v
    have hθ_abs : |(TauCeti.leviForm θ z v v).re| ≤ M' * ‖v‖ ^ 2 / 2 := by
      have h1 := ContinuousLinearMap.abs_re_leviForm_toBilinForm_apply_self_le
        (fderiv ℝ (fderiv ℝ θ) z) v
      rw [← TauCeti.leviForm_def] at h1
      exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((hM z hzK).trans ((le_max_left M 0).trans (by linarith))) (sq_nonneg _)) (by norm_num))
    have hprod_le : |ε * (TauCeti.leviForm θ z v v).re| ≤ c * ‖v‖ ^ 2 := by
      calc |ε * (TauCeti.leviForm θ z v v).re| = |ε| * |(TauCeti.leviForm θ z v v).re| := abs_mul ..
        _ ≤ ε₀ * (M' * ‖v‖ ^ 2 / 2) :=
            mul_le_mul (abs_le.2 ⟨hε.1.le, hε.2.le⟩) hθ_abs (abs_nonneg _) (by positivity)
        _ = c * ‖v‖ ^ 2 := by dsimp [ε₀]; field_simp [hM'_pos.ne']
    linarith [(abs_le.1 hprod_le).1]
  · have hlevi_θ : TauCeti.leviForm θ z = 0 := by
      rw [TauCeti.leviForm_congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hzK)]
      simpa using TauCeti.leviForm_smul 0 (0 : V → ℝ) z
    rw [hlevi_θ]; simp only [LinearMap.zero_apply, zero_re, mul_zero, add_zero]
    rcases eq_or_ne v 0 with rfl | hv; · simp
    exact (TauCeti.isStrictlyPlurisubharmonicAt_iff.1 (hstrict z hz) v hv).le

/-- Conversely, for a `C²` real-valued function `f` on an open subset `Ω` of a finite-dimensional
complex normed space, general strict plurisubharmonicity on `Ω` implies pointwise strict
plurisubharmonicity (`TauCeti.IsStrictlyPlurisubharmonicAt`) at every point of `Ω`. -/
theorem isStrictlyPlurisubharmonicAt_of_isStrictlyPlurisubharmonicOn_coe [FiniteDimensional ℂ V]
    {f : V → ℝ} {Ω : Set V} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    (hstrict : IsStrictlyPlurisubharmonicOn (fun z ↦ (f z : EReal)) Ω) :
    ∀ z ∈ Ω, TauCeti.IsStrictlyPlurisubharmonicAt f z := by
  intro z hz
  refine TauCeti.isStrictlyPlurisubharmonicAt_iff.2 fun v hv ↦ ?_
  obtain ⟨θ, ρ, ℓ, hρ, _, hℓv, hθ_smooth, hθ_comp, hθ_supp, hθ_eq⟩ :=
    exists_smooth_bump_dual_norm_sq hΩ hz hv
  obtain ⟨ε₀, hε₀, hpert⟩ := hstrict.exists_perturb hθ_smooth hθ_comp hθ_supp
  let ε : ℝ := -(ε₀ / 2)
  have hpsh := hpert ε ⟨by dsimp [ε]; linarith, by dsimp [ε]; linarith⟩
  rw [show (fun w ↦ (f w : EReal) + ((ε * θ w : ℝ) : EReal)) =
      fun w ↦ ((f w + ε • θ w : ℝ) : EReal) from funext fun _ ↦ (EReal.coe_add _ _).symm] at hpsh
  have hθ2 : ContDiff ℝ 2 θ := hθ_smooth.of_le (by simp)
  have hge := (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hΩ
    (hf.add (hθ2.const_smul ε).contDiffOn)).1 hpsh z hz v
  rw [re_leviForm_add_smul (hf.contDiffAt (hΩ.mem_nhds hz)) hθ2.contDiffAt ε v] at hge
  have hlevi_θ : (TauCeti.leviForm θ z v v).re = ‖v‖ ^ 2 := by
    rw [TauCeti.leviForm_congr_of_eventuallyEq (mem_of_superset (closedBall_mem_nhds z hρ) hθ_eq)]
    let g : V → ℂ := fun w ↦ ℓ (w - z)
    have hg_c2 : ContDiffAt ℂ 2 g z :=
      (ℓ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
    have hcomp := TauCeti.leviForm_comp_apply (contDiff_norm_sq ℂ).contDiffAt hg_c2 v v
    have hgd : HasFDerivAt g ℓ z := by
      simpa [g, Function.comp_def] using ℓ.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z)
    change (TauCeti.leviForm ((fun ζ : ℂ ↦ ‖ζ‖ ^ 2) ∘ g) z v v).re = ‖v‖ ^ 2
    rw [hcomp, hgd.fderiv, TauCeti.leviForm_norm_sq]; simp [hℓv, ← ofReal_pow]
  rw [hlevi_θ] at hge
  have hpos : 0 < (ε₀ / 2) * ‖v‖ ^ 2 := mul_pos (half_pos hε₀) (sq_pos_of_pos (norm_pos_iff.2 hv))
  dsimp [ε] at hge; linarith

/-- **`C²` equivalence of strict plurisubharmonicity.** For a `C²` function `f : V → ℝ` on a
nonempty open subset `Ω` of a finite-dimensional complex normed space, general perturbation
strict plurisubharmonicity on `Ω` is equivalent to positive definiteness of the Levi form
(`TauCeti.IsStrictlyPlurisubharmonicAt`) at every point of `Ω`. -/
theorem isStrictlyPlurisubharmonicOn_coe_iff_isStrictlyPlurisubharmonicAt [FiniteDimensional ℂ V]
    {f : V → ℝ} {Ω : Set V} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hf : ContDiffOn ℝ 2 f Ω) :
    IsStrictlyPlurisubharmonicOn (fun z ↦ (f z : EReal)) Ω ↔
      ∀ z ∈ Ω, TauCeti.IsStrictlyPlurisubharmonicAt f z :=
  ⟨isStrictlyPlurisubharmonicAt_of_isStrictlyPlurisubharmonicOn_coe hΩ hf,
    isStrictlyPlurisubharmonicOn_coe_of_isStrictlyPlurisubharmonicAt hΩ hne hf⟩

/-- **Complex-disc obstruction to strict plurisubharmonicity.** On a finite-dimensional complex
normed space, if `φ : V → EReal` takes a finite real constant value `c` along a nontrivial closed
complex affine disc `{z₀ + ζ • v : ‖ζ‖ ≤ r}` (`v ≠ 0`, `r > 0`), then `φ` cannot be strictly
plurisubharmonic near `z₀` in any set `Ω`. -/
theorem not_isStrictlyPlurisubharmonicNear_of_constOn_complexDisc [FiniteDimensional ℂ V]
    {φ : V → EReal} {Ω : Set V} {z₀ v : V} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r) {c : ℝ}
    (hconst : ∀ ζ ∈ closedBall (0 : ℂ) r, φ (z₀ + ζ • v) = (c : EReal)) :
    ¬ IsStrictlyPlurisubharmonicNear φ Ω z₀ := by
  rintro ⟨U, hU_open, _, hz₀U, _, hstrict⟩
  obtain ⟨θ, ρ, ℓ, hρ, hρ_sub, hℓv, hθ_smooth, hθ_comp, hθ_supp, hθ_eq⟩ :=
    exists_smooth_bump_dual_norm_sq hU_open hz₀U hv
  obtain ⟨ε₀, hε₀, hpert⟩ := hstrict.exists_perturb hθ_smooth hθ_comp hθ_supp
  let ε : ℝ := -(ε₀ / 2)
  have hψ_psh := hpert ε ⟨by dsimp [ε]; linarith, by dsimp [ε]; linarith⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  let s : ℝ := min r (ρ / ‖v‖)
  have hs_pos : 0 < s := lt_min hr (div_pos hρ hv_pos)
  have hD_cb : ∀ ζ ∈ closedBall (0 : ℂ) 1, z₀ + ζ • (s • v) ∈ closedBall z₀ ρ := fun ζ hζ ↦ by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
      Real.norm_of_nonneg hs_pos.le]
    have h1 : s * ‖v‖ ≤ ρ := (mul_le_mul_of_nonneg_right (min_le_right _ _) hv_pos.le).trans_eq
      (div_mul_cancel₀ ρ hv_pos.ne')
    exact (mul_le_of_le_one_left (by positivity) (mem_closedBall_zero_iff.1 hζ)).trans h1
  have hD_U : (fun ζ : ℂ ↦ z₀ + ζ • (s • v)) '' closedBall (0 : ℂ) 1 ⊆ U := by
    rintro _ ⟨ζ, hζ, rfl⟩; exact hρ_sub (hD_cb ζ hζ)
  have hφ_on_D : ∀ ζ ∈ closedBall (0 : ℂ) 1, φ (z₀ + ζ • (s • v)) = (c : EReal) := fun ζ hζ ↦ by
    rw [show ζ • (s • v) = (ζ * (s : ℂ)) • v by rw [← Complex.coe_smul, smul_smul]]
    refine hconst (ζ * (s : ℂ)) ?_
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hs_pos.le]
    exact (mul_le_of_le_one_left hs_pos.le (mem_closedBall_zero_iff.1 hζ)).trans (min_le_left _ _)
  have hθ_on_D : ∀ ζ ∈ closedBall (0 : ℂ) 1,
      θ (z₀ + ζ • (s • v)) = ‖ζ‖ ^ 2 * (s * ‖v‖) ^ 2 := fun ζ hζ ↦ by
    rw [hθ_eq _ (hD_cb ζ hζ), add_sub_cancel_left, map_smul, ← Complex.coe_smul, map_smul, hℓv,
      smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, Complex.norm_of_nonneg hs_pos.le,
      Complex.norm_of_nonneg hv_pos.le, mul_pow]
  let M : ℝ := c + ε * (s * ‖v‖) ^ 2
  have hcenter := hψ_psh.le_of_forall_circle_le hz₀U hD_U (M := M) fun t _ ↦ by
    have hmem : circleMap 0 1 t ∈ closedBall (0 : ℂ) 1 :=
      sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one t)
    rw [hφ_on_D _ hmem, hθ_on_D _ hmem, show ‖circleMap 0 1 t‖ = 1 by simp [circleMap],
      one_pow, one_mul, ← EReal.coe_add]
  have hφ0 : φ z₀ = (c : EReal) := by simpa using hφ_on_D 0 (mem_closedBall_self zero_le_one)
  have hθ0 : θ z₀ = 0 := by simpa using hθ_on_D 0 (mem_closedBall_self zero_le_one)
  rw [hφ0, hθ0, mul_zero, EReal.coe_zero, add_zero, EReal.coe_le_coe_iff] at hcenter
  have hpos : 0 < (ε₀ / 2) * (s * ‖v‖) ^ 2 :=
    mul_pos (half_pos hε₀) (sq_pos_of_pos (mul_pos hs_pos hv_pos))
  dsimp [M, ε] at hcenter; linarith

/-- On a nontrivial finite-dimensional complex normed space, no constant function `z ↦ c` is
strictly plurisubharmonic on any open set `Ω`. -/
theorem not_isStrictlyPlurisubharmonicOn_const [FiniteDimensional ℂ V] [Nontrivial V]
    {Ω : Set V} (hΩ : IsOpen Ω) (c : EReal) :
    ¬ IsStrictlyPlurisubharmonicOn (fun _ ↦ c) Ω := by
  intro hstrict
  obtain ⟨z, hz, hne_bot⟩ := hstrict.exists_ne_bot
  lift c to ℝ using ⟨hstrict.isPlurisubharmonicOn.ne_top hz, hne_bot⟩ with r
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hpos := TauCeti.isStrictlyPlurisubharmonicAt_iff.1
    (isStrictlyPlurisubharmonicAt_of_isStrictlyPlurisubharmonicOn_coe hΩ contDiffOn_const hstrict
      z hz) v hv
  have hzero : TauCeti.leviForm (fun _ : V ↦ r) z = 0 :=
    TauCeti.leviForm_re_eq_zero (contDiffAt_const (c := (r : ℂ)))
  simp [hzero] at hpos

/-- On a nontrivial finite-dimensional complex normed space, if `φ : V → EReal` is constant on an
open set `W` containing `z`, then `φ` is not strictly plurisubharmonic near `z` in any set `Ω`. -/
theorem not_isStrictlyPlurisubharmonicNear_of_eqOn_const [FiniteDimensional ℂ V] [Nontrivial V]
    {φ : V → EReal} {Ω W : Set V} (hW : IsOpen W) {c : EReal}
    (hconst : ∀ w ∈ W, φ w = c) {z : V} (hz : z ∈ W) :
    ¬ IsStrictlyPlurisubharmonicNear φ Ω z := by
  rcases eq_bot_or_bot_lt c with rfl | hc_bot
  · rintro ⟨U, hU_open, hU_conn, hzU, _, hstrict⟩
    obtain ⟨w, hwU, hne⟩ := hstrict.exists_ne_bot
    exact hne (hstrict.isPlurisubharmonicOn.eq_bot_of_eqOn_bot_of_isConnected hU_open hU_conn
      (hU_open.inter hW) inter_subset_left ⟨z, hzU, hz⟩ (fun _ hw ↦ hconst _ hw.2) w hwU)
  · rcases eq_top_or_lt_top c with rfl | hc_top
    · rintro ⟨_, _, _, hzU, _, hstrict⟩; exact hstrict.isPlurisubharmonicOn.ne_top hzU (hconst z hz)
    · lift c to ℝ using ⟨hc_top.ne, hc_bot.ne'⟩ with r₀
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hW z hz
      let r : ℝ := R / (2 * ‖v‖)
      have hr : 0 < r := div_pos hR (mul_pos two_pos (norm_pos_iff.2 hv))
      refine not_isStrictlyPlurisubharmonicNear_of_constOn_complexDisc hv hr (c := r₀)
        fun ζ hζ ↦ hconst _ (hball ?_)
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      have hmul : r * ‖v‖ = R / 2 := by dsimp [r]; field_simp [(norm_pos_iff.2 hv).ne']
      exact ((mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.1 hζ) (norm_nonneg v)).trans_eq
        hmul).trans_lt (half_lt_self hR)

end SmoothEquivalence

/-! ### Squared norm on finite-dimensional complex inner product spaces -/

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- On a finite-dimensional complex inner product space `E`, the squared norm `z ↦ ‖z‖ ^ 2` is
strictly plurisubharmonic on every nonempty open subset `Ω ⊆ E`. -/
theorem isStrictlyPlurisubharmonicOn_norm_sq [FiniteDimensional ℂ E] {Ω : Set E}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    IsStrictlyPlurisubharmonicOn (fun z : E ↦ ((‖z‖ ^ 2 : ℝ) : EReal)) Ω := by
  refine isStrictlyPlurisubharmonicOn_coe_of_isStrictlyPlurisubharmonicAt hΩ hne
    (contDiff_norm_sq ℂ).contDiffOn fun _ _ ↦
      TauCeti.isStrictlyPlurisubharmonicAt_iff.2 fun v hv ↦ ?_
  rw [TauCeti.leviForm_norm_sq]
  simpa [← ofReal_pow] using sq_pos_of_pos (norm_pos_iff.2 hv)

end InnerProduct

/-! ### Locally bounded (`L^∞_loc`) functions -/

section LocallyBounded

variable {X : Type*} [TopologicalSpace X]

/-- A function `φ : X → EReal` is **locally bounded on `Ω`** (`L^∞_loc(Ω)`) if every point `z ∈ Ω`
has an open neighborhood `U ⊆ Ω` on which `φ` is bounded both above and below by finite real
constants. -/
def IsLocallyBoundedOn (φ : X → EReal) (Ω : Set X) : Prop :=
  ∀ z ∈ Ω, ∃ U : Set X, IsOpen U ∧ z ∈ U ∧ U ⊆ Ω ∧
    ∃ M : ℝ, ∀ w ∈ U, ((-M : ℝ) : EReal) ≤ φ w ∧ φ w ≤ (M : EReal)

theorem isLocallyBoundedOn_def (φ : X → EReal) (Ω : Set X) :
    IsLocallyBoundedOn φ Ω = (∀ z ∈ Ω, ∃ U : Set X, IsOpen U ∧ z ∈ U ∧ U ⊆ Ω ∧
      ∃ M : ℝ, ∀ w ∈ U, ((-M : ℝ) : EReal) ≤ φ w ∧ φ w ≤ (M : EReal)) := rfl

@[simp, grind =]
theorem isLocallyBoundedOn_iff {φ : X → EReal} {Ω : Set X} :
    IsLocallyBoundedOn φ Ω ↔ ∀ z ∈ Ω, ∃ U : Set X, IsOpen U ∧ z ∈ U ∧ U ⊆ Ω ∧
      ∃ M : ℝ, ∀ w ∈ U, ((-M : ℝ) : EReal) ≤ φ w ∧ φ w ≤ (M : EReal) := Iff.rfl

/-- A locally bounded function on `Ω` never takes the value `⊥` on `Ω`. -/
theorem IsLocallyBoundedOn.ne_bot {φ : X → EReal} {Ω : Set X}
    (h : IsLocallyBoundedOn φ Ω) {z : X} (hz : z ∈ Ω) : φ z ≠ ⊥ := by
  obtain ⟨_, _, hzU, _, M, hM⟩ := h z hz
  exact fun hbot ↦ EReal.coe_ne_bot (-M) (le_bot_iff.1 (hbot ▸ (hM z hzU).1))

/-- A locally bounded function on `Ω` never takes the value `⊤` on `Ω`. -/
theorem IsLocallyBoundedOn.ne_top {φ : X → EReal} {Ω : Set X}
    (h : IsLocallyBoundedOn φ Ω) {z : X} (hz : z ∈ Ω) : φ z ≠ ⊤ := by
  obtain ⟨_, _, hzU, _, M, hM⟩ := h z hz
  exact fun htop ↦ EReal.coe_ne_top M (top_le_iff.1 (htop ▸ (hM z hzU).2))

/-- Local boundedness on `Ω` depends only on the values of `φ` on `Ω`. -/
theorem IsLocallyBoundedOn.congr {φ₁ φ₂ : X → EReal} {Ω : Set X}
    (h : IsLocallyBoundedOn φ₁ Ω) (heq : EqOn φ₁ φ₂ Ω) :
    IsLocallyBoundedOn φ₂ Ω := fun z hz ↦
  let ⟨U, hU_open, hzU, hUΩ, M, hM⟩ := h z hz
  ⟨U, hU_open, hzU, hUΩ, M, fun w hw ↦ by rw [← heq (hUΩ hw)]; exact hM w hw⟩

/-- Restriction of a locally bounded function to an open subset `U ⊆ Ω` remains locally bounded. -/
theorem IsLocallyBoundedOn.mono {φ : X → EReal} {Ω U : Set X}
    (h : IsLocallyBoundedOn φ Ω) (hU : IsOpen U) (hUΩ : U ⊆ Ω) :
    IsLocallyBoundedOn φ U := fun z hz ↦
  let ⟨W, hW_open, hzW, _, M, hM⟩ := h z (hUΩ hz)
  ⟨W ∩ U, hW_open.inter hU, ⟨hzW, hz⟩, inter_subset_right, M, fun w hw ↦ hM w hw.1⟩

/-- Adding a real constant preserves local boundedness on `Ω`. -/
theorem IsLocallyBoundedOn.add_const {φ : X → EReal} {Ω : Set X}
    (h : IsLocallyBoundedOn φ Ω) (c : ℝ) :
    IsLocallyBoundedOn (fun z ↦ φ z + (c : EReal)) Ω := by
  intro z hz
  obtain ⟨U, hU_open, hzU, hUΩ, M, hM⟩ := h z hz
  refine ⟨U, hU_open, hzU, hUΩ, M + |c|, fun w hw ↦ ⟨?_, ?_⟩⟩
  · have h1 : ((-(M + |c|) : ℝ) : EReal) ≤ ((-M + c : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.2 (by linarith [neg_abs_le c])
    exact h1.trans (by rw [EReal.coe_add]; exact add_le_add (hM w hw).1 le_rfl)
  · exact (add_le_add (hM w hw).2 le_rfl).trans
      (by rw [← EReal.coe_add]; exact EReal.coe_le_coe_iff.2 (by linarith [le_abs_self c]))

/-- A function globally bounded between two finite real constants on an open set `Ω` is locally
bounded on `Ω`. -/
theorem IsLocallyBoundedOn.of_bounds {φ : X → EReal} {Ω : Set X} (hΩ : IsOpen Ω) {a b : ℝ}
    (ha : ∀ w ∈ Ω, (a : EReal) ≤ φ w) (hb : ∀ w ∈ Ω, φ w ≤ (b : EReal)) :
    IsLocallyBoundedOn φ Ω := fun z hz ↦
  ⟨Ω, hΩ, hz, Subset.rfl, max |a| |b|, fun w hw ↦
    ⟨(EReal.coe_le_coe_iff.2 (by linarith [neg_abs_le a, le_max_left |a| |b|])).trans (ha w hw),
      (hb w hw).trans (EReal.coe_le_coe_iff.2 (by linarith [le_abs_self b, le_max_right |a| |b|]))⟩⟩

/-- Every real-valued continuous function on an open set `Ω` is locally bounded on `Ω`. -/
theorem isLocallyBoundedOn_coe_of_continuousOn {f : X → ℝ} {Ω : Set X}
    (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω) :
    IsLocallyBoundedOn (fun z ↦ (f z : EReal)) Ω := by
  intro z hz
  obtain ⟨W, hW_sub, hW_open, hzW⟩ := mem_nhds_iff.1
    ((hf.continuousAt (hΩ.mem_nhds hz)).preimage_mem_nhds (ball_mem_nhds (f z) zero_lt_one))
  refine ⟨Ω ∩ W, hΩ.inter hW_open, ⟨hz, hzW⟩, inter_subset_left, |f z| + 1, fun w hw ↦ ?_⟩
  have hlt : |f w - f z| < 1 := by simpa [Real.dist_eq] using hW_sub hw.2
  have hle : |f w| ≤ |f z| + 1 := by
    linarith [show |f w| ≤ |f w - f z| + |f z| by simpa using abs_add_le (f w - f z) (f z)]
  exact ⟨EReal.coe_le_coe_iff.2 (abs_le.1 hle).1, EReal.coe_le_coe_iff.2 (abs_le.1 hle).2⟩

end LocallyBounded

/-! ### Core sets of domains with respect to subclasses of plurisubharmonic functions -/

section CoreSets

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The **core set of `Ω` with respect to the predicate `P`**: the set of points `z ∈ Ω` at which
every plurisubharmonic function `φ` on `Ω` satisfying `P φ` and bounded from above on `Ω` fails to
be strictly plurisubharmonic near `z`. -/
def pshCoreWith (P : (V → EReal) → Prop) (Ω : Set V) : Set V :=
  {z ∈ Ω | ∀ φ : V → EReal, IsPlurisubharmonicOn φ Ω → P φ →
    (∃ M : ℝ, ∀ w ∈ Ω, φ w ≤ (M : EReal)) → ¬ IsStrictlyPlurisubharmonicNear φ Ω z}

/-- The **core `c(Ω)`** with respect to all bounded-above plurisubharmonic functions on `Ω`. -/
def pshCore (Ω : Set V) : Set V :=
  pshCoreWith (fun _ ↦ True) Ω

/-- The **locally bounded core `c*(Ω)`** with respect to bounded-above functions in
`PSH(Ω) ∩ L^∞_loc(Ω)`. -/
def pshCoreLocBounded (Ω : Set V) : Set V :=
  pshCoreWith (fun φ ↦ IsLocallyBoundedOn φ Ω) Ω

/-- The **`C^k`-smooth core `c^k(Ω)`** (`k : ℕ∞`, with `0` = continuous and `⊤` = `C^∞`) with
respect to bounded-above functions in `PSH(Ω) ∩ C^k(Ω)`. -/
def pshCoreSmooth (k : ℕ∞) (Ω : Set V) : Set V :=
  pshCoreWith
    (fun φ ↦ ∃ f : V → ℝ, ContDiffOn ℝ k f Ω ∧ EqOn φ (fun z ↦ (f z : EReal)) Ω) Ω

theorem pshCoreWith_def (P : (V → EReal) → Prop) (Ω : Set V) :
    pshCoreWith P Ω = {z ∈ Ω | ∀ φ : V → EReal, IsPlurisubharmonicOn φ Ω → P φ →
      (∃ M : ℝ, ∀ w ∈ Ω, φ w ≤ (M : EReal)) → ¬ IsStrictlyPlurisubharmonicNear φ Ω z} := rfl

@[simp, grind =]
theorem mem_pshCoreWith_iff {P : (V → EReal) → Prop} {Ω : Set V} {z : V} :
    z ∈ pshCoreWith P Ω ↔ z ∈ Ω ∧ ∀ φ : V → EReal, IsPlurisubharmonicOn φ Ω → P φ →
      (∃ M : ℝ, ∀ w ∈ Ω, φ w ≤ (M : EReal)) → ¬ IsStrictlyPlurisubharmonicNear φ Ω z := Iff.rfl

theorem pshCore_def (Ω : Set V) : pshCore Ω = pshCoreWith (fun _ ↦ True) Ω := rfl

@[simp, grind =]
theorem mem_pshCore_iff {Ω : Set V} {z : V} :
    z ∈ pshCore Ω ↔ z ∈ Ω ∧ ∀ φ : V → EReal, IsPlurisubharmonicOn φ Ω →
      (∃ M : ℝ, ∀ w ∈ Ω, φ w ≤ (M : EReal)) → ¬ IsStrictlyPlurisubharmonicNear φ Ω z := by
  simp [pshCore_def]

theorem pshCoreLocBounded_def (Ω : Set V) :
    pshCoreLocBounded Ω = pshCoreWith (fun φ ↦ IsLocallyBoundedOn φ Ω) Ω := rfl

@[simp, grind =]
theorem mem_pshCoreLocBounded_iff {Ω : Set V} {z : V} :
    z ∈ pshCoreLocBounded Ω ↔ z ∈ Ω ∧ ∀ φ : V → EReal, IsPlurisubharmonicOn φ Ω →
      IsLocallyBoundedOn φ Ω → (∃ M : ℝ, ∀ w ∈ Ω, φ w ≤ (M : EReal)) →
        ¬ IsStrictlyPlurisubharmonicNear φ Ω z := Iff.rfl

theorem pshCoreSmooth_def (k : ℕ∞) (Ω : Set V) :
    pshCoreSmooth k Ω = pshCoreWith
      (fun φ ↦ ∃ f : V → ℝ, ContDiffOn ℝ k f Ω ∧ EqOn φ (fun z ↦ (f z : EReal)) Ω) Ω := rfl

@[simp, grind =]
theorem mem_pshCoreSmooth_iff {k : ℕ∞} {Ω : Set V} {z : V} :
    z ∈ pshCoreSmooth k Ω ↔ z ∈ Ω ∧ ∀ φ : V → EReal, IsPlurisubharmonicOn φ Ω →
      (∃ f : V → ℝ, ContDiffOn ℝ k f Ω ∧ EqOn φ (fun w ↦ (f w : EReal)) Ω) →
      (∃ M : ℝ, ∀ w ∈ Ω, φ w ≤ (M : EReal)) → ¬ IsStrictlyPlurisubharmonicNear φ Ω z := Iff.rfl

/-- Real-valued membership characterization for `Complex.pshCoreSmooth k Ω`. -/
theorem mem_pshCoreSmooth_iff_real {k : ℕ∞} {Ω : Set V} {z : V} :
    z ∈ pshCoreSmooth k Ω ↔ z ∈ Ω ∧
      ∀ f : V → ℝ, IsPlurisubharmonicOn (fun w ↦ (f w : EReal)) Ω → ContDiffOn ℝ k f Ω →
        (∃ M : ℝ, ∀ w ∈ Ω, f w ≤ M) →
          ¬ IsStrictlyPlurisubharmonicNear (fun w ↦ (f w : EReal)) Ω z := by
  rw [mem_pshCoreSmooth_iff]
  refine and_congr_right fun _ ↦ ⟨fun h f hf_psh hf_ck ⟨M, hM⟩ ↦ ?_,
    fun h φ hφ ⟨f, hf_ck, heq⟩ ⟨M, hM⟩ hstrict ↦ ?_⟩
  · exact h (fun w ↦ (f w : EReal)) hf_psh ⟨f, hf_ck, eqOn_refl _ _⟩
      ⟨M, fun w hw ↦ EReal.coe_le_coe_iff.2 (hM w hw)⟩
  · refine h f (hφ.congr heq) hf_ck ⟨M, fun w hw ↦ ?_⟩ (hstrict.congr heq)
    exact EReal.coe_le_coe_iff.1 ((heq hw).symm.trans_le (hM w hw))

/-- Membership in the continuous core `pshCoreSmooth 0 Ω` characterized directly via real-valued
continuous functions on `Ω`. -/
theorem mem_pshCoreSmooth_zero_iff {Ω : Set V} {z : V} :
    z ∈ pshCoreSmooth 0 Ω ↔ z ∈ Ω ∧
      ∀ f : V → ℝ, IsPlurisubharmonicOn (fun w ↦ (f w : EReal)) Ω → ContinuousOn f Ω →
        (∃ M : ℝ, ∀ w ∈ Ω, f w ≤ M) →
          ¬ IsStrictlyPlurisubharmonicNear (fun w ↦ (f w : EReal)) Ω z := by
  rw [mem_pshCoreSmooth_iff_real]
  simp only [WithTop.coe_zero, contDiffOn_zero]

/-- Every core set of `Ω` is a subset of `Ω`. -/
theorem pshCoreWith_subset (P : (V → EReal) → Prop) (Ω : Set V) : pshCoreWith P Ω ⊆ Ω :=
  fun _ hz ↦ hz.1

/-- `pshCoreWith` is antitone in the class predicate `P`. -/
theorem pshCoreWith_mono {P Q : (V → EReal) → Prop} {Ω : Set V} (hQP : ∀ φ, Q φ → P φ) :
    pshCoreWith P Ω ⊆ pshCoreWith Q Ω :=
  fun _ ⟨hzΩ, hz⟩ ↦ ⟨hzΩ, fun φ hφ hQ hbdd ↦ hz φ hφ (hQP φ hQ) hbdd⟩

/-- The general core `c(Ω)` is contained in the locally bounded core `c*(Ω)`. -/
theorem pshCore_subset_pshCoreLocBounded (Ω : Set V) : pshCore Ω ⊆ pshCoreLocBounded Ω :=
  pshCoreWith_mono fun _ _ ↦ trivial

/-- On an open set `Ω`, `c*(Ω) ⊆ c^0(Ω)`. -/
theorem pshCoreLocBounded_subset_pshCoreSmooth_zero {Ω : Set V} (hΩ : IsOpen Ω) :
    pshCoreLocBounded Ω ⊆ pshCoreSmooth 0 Ω :=
  pshCoreWith_mono fun _ ⟨_, hf, heq⟩ ↦
    (isLocallyBoundedOn_coe_of_continuousOn hΩ
      (by rwa [WithTop.coe_zero, contDiffOn_zero] at hf)).congr heq.symm

/-- The smooth core sets `c^k(Ω)` are monotone in the regularity order `k : ℕ∞`. -/
theorem pshCoreSmooth_mono {k m : ℕ∞} (hkm : k ≤ m) (Ω : Set V) :
    pshCoreSmooth k Ω ⊆ pshCoreSmooth m Ω :=
  pshCoreWith_mono fun _ ⟨f, hf, heq⟩ ↦ ⟨f, hf.of_le (WithTop.coe_le_coe.2 hkm), heq⟩

/-- If a bounded-above `P`-admissible plurisubharmonic function on `Ω` is strictly plurisubharmonic
near every point of `W`, then `W` is disjoint from `pshCoreWith P Ω`. -/
theorem disjoint_pshCoreWith_of_exists_strictlyPshNear {P : (V → EReal) → Prop} {Ω W : Set V}
    {φ : V → EReal} (hφ : IsPlurisubharmonicOn φ Ω) (hP : P φ)
    (hbdd : ∃ M : ℝ, ∀ w ∈ Ω, φ w ≤ (M : EReal))
    (hstrict : ∀ z ∈ W, IsStrictlyPlurisubharmonicNear φ Ω z) :
    Disjoint W (pshCoreWith P Ω) :=
  disjoint_left.2 fun z hzW hzcore ↦ hzcore.2 φ hφ hP hbdd (hstrict z hzW)

/-- If a bounded-above `P`-admissible plurisubharmonic function on `Ω` is strictly plurisubharmonic
on a preconnected open subset `W ⊆ Ω`, then `W` is disjoint from `pshCoreWith P Ω`. -/
theorem disjoint_pshCoreWith_of_exists_strictlyPsh {P : (V → EReal) → Prop} {Ω W : Set V}
    (hW : IsOpen W) (hW_conn : IsPreconnected W) (hWΩ : W ⊆ Ω)
    {φ : V → EReal} (hφ : IsPlurisubharmonicOn φ Ω) (hP : P φ)
    (hbdd : ∃ M : ℝ, ∀ w ∈ Ω, φ w ≤ (M : EReal)) (hstrict : IsStrictlyPlurisubharmonicOn φ W) :
    Disjoint W (pshCoreWith P Ω) :=
  disjoint_pshCoreWith_of_exists_strictlyPshNear hφ hP hbdd fun _ hz ↦
    (hstrict.isStrictlyPlurisubharmonicNear_of_isPreconnected hW hW_conn hz).mono hWΩ

/-- If a bounded-above `P`-admissible plurisubharmonic function on `Ω` is strictly plurisubharmonic
on an open subset `W ⊆ Ω` and never takes `⊥` on `W`, then `W` is disjoint from
`pshCoreWith P Ω`. -/
theorem disjoint_pshCoreWith_of_exists_strictlyPsh_of_ne_bot {P : (V → EReal) → Prop}
    {Ω W : Set V} (hW : IsOpen W) (hWΩ : W ⊆ Ω)
    {φ : V → EReal} (hφ : IsPlurisubharmonicOn φ Ω) (hP : P φ)
    (hbdd : ∃ M : ℝ, ∀ w ∈ Ω, φ w ≤ (M : EReal)) (hne : ∀ z ∈ W, φ z ≠ ⊥)
    (hstrict : IsStrictlyPlurisubharmonicOn φ W) : Disjoint W (pshCoreWith P Ω) :=
  disjoint_pshCoreWith_of_exists_strictlyPshNear hφ hP hbdd fun z hz ↦
    (hstrict.isStrictlyPlurisubharmonicNear_of_ne_bot hW hz (hne z hz)).mono hWΩ

/-- **Constancy criterion for core inclusion.** On a nontrivial finite-dimensional complex normed
space, if `W ⊆ Ω` is open, `P` is invariant under adding real constants, and every negative
`P`-admissible plurisubharmonic function on `Ω` is constant on `W`, then `W ⊆ pshCoreWith P Ω`. -/
theorem subset_pshCoreWith_of_forall_constOn [FiniteDimensional ℂ V] [Nontrivial V]
    {P : (V → EReal) → Prop} {Ω W : Set V} (hW : IsOpen W) (hWΩ : W ⊆ Ω)
    (hP_shift : ∀ φ : V → EReal, ∀ c : ℝ, P φ → P (fun z ↦ φ z + (c : EReal)))
    (hconst : ∀ φ : V → EReal, IsPlurisubharmonicOn φ Ω → P φ →
      (∀ w ∈ Ω, φ w < (0 : EReal)) → ∃ c : EReal, ∀ w ∈ W, φ w = c) :
    W ⊆ pshCoreWith P Ω := by
  intro z hzW
  refine ⟨hWΩ hzW, fun φ hφ hP ⟨M, hM⟩ hstrict ↦ ?_⟩
  let c₀ : ℝ := -(M + 1)
  have hlt0 : ∀ w ∈ Ω, φ w + (c₀ : EReal) < (0 : EReal) := fun w hw ↦
    ((add_le_add (hM w hw) le_rfl).trans_eq
      (by rw [← EReal.coe_add]; congr 1; dsimp [c₀]; ring)).trans_lt
      (EReal.coe_lt_coe_iff.2 (by norm_num : (-1 : ℝ) < 0))
  obtain ⟨_, hc⟩ := hconst (fun w ↦ φ w + (c₀ : EReal))
    (hφ.add (isPlurisubharmonicOn_coe_const c₀ Ω)) (hP_shift φ c₀ hP) hlt0
  exact not_isStrictlyPlurisubharmonicNear_of_eqOn_const hW hc hzW (hstrict.add_const c₀)

/-- Separation criterion yielding `pshCoreWith P₁ Ω ≠ pshCoreWith P₂ Ω`. -/
theorem pshCoreWith_ne_of_witness {P₁ P₂ : (V → EReal) → Prop} {Ω W : Set V}
    (hne : W.Nonempty) (hdisj : Disjoint W (pshCoreWith P₁ Ω)) (hW : W ⊆ pshCoreWith P₂ Ω) :
    pshCoreWith P₁ Ω ≠ pshCoreWith P₂ Ω := fun heq ↦
  let ⟨_, hz⟩ := hne; disjoint_left.1 hdisj hz (heq ▸ hW hz)

/-- Strict-inclusion criterion yielding `pshCoreWith P₁ Ω ⊂ pshCoreWith P₂ Ω`. -/
theorem pshCoreWith_ssubset_of_witness {P₁ P₂ : (V → EReal) → Prop} {Ω W : Set V}
    (hsub : pshCoreWith P₁ Ω ⊆ pshCoreWith P₂ Ω) (hne : W.Nonempty)
    (hdisj : Disjoint W (pshCoreWith P₁ Ω)) (hW : W ⊆ pshCoreWith P₂ Ω) :
    pshCoreWith P₁ Ω ⊂ pshCoreWith P₂ Ω :=
  ssubset_iff_subset_ne.2 ⟨hsub, pshCoreWith_ne_of_witness hne hdisj hW⟩

end CoreSets

/-! ### Vanishing of core sets on bounded open sets -/

section BoundedDomains

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- On any bounded open subset `Ω` of a finite-dimensional complex inner product space `E`, every
smooth core `pshCoreSmooth k Ω` (`k : ℕ∞`) is empty, witnessed by `z ↦ ‖z‖ ^ 2`. -/
theorem pshCoreSmooth_eq_empty_of_isBounded [FiniteDimensional ℂ E] {Ω : Set E}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (k : ℕ∞) : pshCoreSmooth k Ω = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun z hz ↦ ?_
  obtain ⟨R, hR_pos, hR⟩ := hbdd.exists_pos_norm_le
  have hstrict_Ω := isStrictlyPlurisubharmonicOn_norm_sq hΩ ⟨z, hz.1⟩
  have hck : ContDiffOn ℝ k (fun w : E ↦ ‖w‖ ^ 2) Ω :=
    ((contDiff_norm_sq ℂ (n := (⊤ : WithTop ℕ∞))).of_le le_top).contDiffOn
  refine hz.2 (fun w : E ↦ ((‖w‖ ^ 2 : ℝ) : EReal)) hstrict_Ω.isPlurisubharmonicOn
    ⟨fun w : E ↦ ‖w‖ ^ 2, hck, eqOn_refl _ _⟩ ⟨R ^ 2, fun w hw ↦ ?_⟩
    (hstrict_Ω.isStrictlyPlurisubharmonicNear_of_ne_bot hΩ hz.1 (EReal.coe_ne_bot _))
  exact EReal.coe_le_coe_iff.2 (sq_le_sq' (by linarith [norm_nonneg w, hR_pos]) (hR w hw))

/-- On any bounded open subset `Ω` of a finite-dimensional complex inner product space `E`,
`pshCoreLocBounded Ω = ∅`. -/
theorem pshCoreLocBounded_eq_empty_of_isBounded [FiniteDimensional ℂ E] {Ω : Set E}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) : pshCoreLocBounded Ω = ∅ :=
  subset_empty_iff.1 ((pshCoreLocBounded_subset_pshCoreSmooth_zero hΩ).trans
    (pshCoreSmooth_eq_empty_of_isBounded hΩ hbdd 0).subset)

/-- On any bounded open subset `Ω` of a finite-dimensional complex inner product space `E`,
`pshCore Ω = ∅`. -/
theorem pshCore_eq_empty_of_isBounded [FiniteDimensional ℂ E] {Ω : Set E}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) : pshCore Ω = ∅ :=
  subset_empty_iff.1 ((pshCore_subset_pshCoreLocBounded Ω).trans
    (pshCoreLocBounded_eq_empty_of_isBounded hΩ hbdd).subset)

end BoundedDomains

/-! ### Non-vacuity and sharpness witnesses on the unit disc -/

section Witnesses

/-- Positive witness: `z ↦ ‖z‖ ^ 2` is strictly plurisubharmonic on the open unit disc in `ℂ`. -/
theorem isStrictlyPlurisubharmonicOn_norm_sq_unitDisc :
    IsStrictlyPlurisubharmonicOn (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : EReal)) (ball (0 : ℂ) 1) :=
  isStrictlyPlurisubharmonicOn_norm_sq isOpen_ball (nonempty_ball.2 zero_lt_one)

/-- Negative sharpness witness: `z ↦ 0` is not strictly plurisubharmonic on the open unit disc. -/
theorem not_isStrictlyPlurisubharmonicOn_zero_unitDisc :
    ¬ IsStrictlyPlurisubharmonicOn (fun _ : ℂ ↦ (0 : EReal)) (ball (0 : ℂ) 1) :=
  not_isStrictlyPlurisubharmonicOn_const isOpen_ball (0 : EReal)

/-- Non-vacuity witness: the `C^∞` core `pshCoreSmooth ⊤` of the open unit disc in `ℂ` is empty. -/
theorem pshCoreSmooth_top_unitDisc : pshCoreSmooth ⊤ (ball (0 : ℂ) 1) = ∅ :=
  pshCoreSmooth_eq_empty_of_isBounded isOpen_ball isBounded_ball ⊤

/-- Non-vacuity witness: the general core `pshCore` of the open unit disc in `ℂ` is empty. -/
theorem pshCore_unitDisc : pshCore (ball (0 : ℂ) 1) = ∅ :=
  pshCore_eq_empty_of_isBounded isOpen_ball isBounded_ball

end Witnesses

end Complex
