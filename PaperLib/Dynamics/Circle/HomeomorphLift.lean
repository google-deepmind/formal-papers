module

public import PaperLib.Dynamics.Circle.MapLift
public import PaperLib.Dynamics.Circle.RegularValue
public import TauCeti.Analysis.SpecialFunctions.Ramp
public import TauCeti.Topology.Instances.AddCircle.Lift

/-!
# Orientation Dichotomy and Piecewise-Linear Constructors for Circle Homeomorphisms

Orientation dichotomy for circle homeomorphisms on `UnitAddCircle` ($\mathbb{S}^1 =
\mathbb{R}/\mathbb{Z}$), open-interval and zero/sign transport along lifts, and explicit
orientation-preserving piecewise-linear circle homeomorphisms interpolating cyclic node tuples.

## Main declarations
- `Dynamics.HasDegPosOneLift`, `Dynamics.HasDegNegOneLift`: degree-$+1$ and degree-$-1$
  homeomorphic lift predicates (`_def`/`_iff`, composition/inversion closure, negation conjugacy,
  and equivalence with `Dynamics.IsOrientationPreservingCircleHomeo`).
- `Dynamics.hasDegPosOneLift_or_hasDegNegOneLift`,
  `Dynamics.not_hasDegPosOneLift_and_hasDegNegOneLift`, `Dynamics.hasDegPosOneLift_refl`,
  `Dynamics.not_hasDegNegOneLift_refl`, `Dynamics.hasDegNegOneLift_neg`,
  `Dynamics.not_hasDegPosOneLift_neg`, `Dynamics.refl_ne_neg_unitAddCircle`: lift dichotomy and
  nontrivial witnesses on `UnitAddCircle ≃ₜ UnitAddCircle`.
- `Dynamics.image_Ioo_of_strictMono_homeomorph`, `Dynamics.image_Ioo_of_strictAnti_homeomorph`,
  `Dynamics.preimage_zero_of_isCircleMapLift`, `Dynamics.preimage_pos_of_isCircleMapLift`,
  `Dynamics.preimage_neg_of_isCircleMapLift`, `Dynamics.image_circleZeroSet_eq_symm`: open-interval
  and zero/sign preimage transport for `CircleC1VectorField`.
- `Dynamics.plCircleBase`, `Dynamics.plCircleLift`: piecewise-linear base map (built from
  `TauCeti.ramp` over `Dynamics.extCircleNodes` reused from `PaperLib.Dynamics.Circle.RegularValue`)
  and degree-$1$ real extension.
- `Dynamics.plCircleLiftHomeomorph`, `Dynamics.piecewiseLinearCircleHomeomorph`: bundled
  piecewise-linear real and circle homeomorphisms built via `AddCircle.homeomorphOfLift`.
-/

@[expose] public section

namespace Dynamics

open Function Set

section OrientationDichotomy

/-- A circle homeomorphism $h : \mathbb{S}^1 \to \mathbb{S}^1$ admits a degree-$+1$ lift if some
strictly increasing homeomorphism $H : \mathbb{R} \to \mathbb{R}$ lifts $h$ with
$H(x + 1) = H(x) + 1$ for all $x \in \mathbb{R}$. -/
def HasDegPosOneLift (h : UnitAddCircle ≃ₜ UnitAddCircle) : Prop :=
  ∃ H : ℝ ≃ₜ ℝ, IsCircleMapLift H h ∧ StrictMono H ∧ ∀ x : ℝ, H (x + 1) = H x + 1

/-- Definitional equality for `Dynamics.HasDegPosOneLift`. -/
lemma hasDegPosOneLift_def (h : UnitAddCircle ≃ₜ UnitAddCircle) : HasDegPosOneLift h =
    (∃ H : ℝ ≃ₜ ℝ, IsCircleMapLift H h ∧ StrictMono H ∧ ∀ x : ℝ, H (x + 1) = H x + 1) := rfl

/-- Characterization of `Dynamics.HasDegPosOneLift`. -/
@[simp, grind =] lemma hasDegPosOneLift_iff (h : UnitAddCircle ≃ₜ UnitAddCircle) :
    HasDegPosOneLift h ↔
      ∃ H : ℝ ≃ₜ ℝ, IsCircleMapLift H h ∧ StrictMono H ∧ ∀ x : ℝ, H (x + 1) = H x + 1 := Iff.rfl

/-- A circle homeomorphism $h : \mathbb{S}^1 \to \mathbb{S}^1$ admits a degree-$-1$ lift if some
strictly decreasing homeomorphism $H : \mathbb{R} \to \mathbb{R}$ lifts $h$ with
$H(x + 1) = H(x) - 1$ for all $x \in \mathbb{R}$. -/
def HasDegNegOneLift (h : UnitAddCircle ≃ₜ UnitAddCircle) : Prop :=
  ∃ H : ℝ ≃ₜ ℝ, IsCircleMapLift H h ∧ StrictAnti H ∧ ∀ x : ℝ, H (x + 1) = H x - 1

/-- Definitional equality for `Dynamics.HasDegNegOneLift`. -/
lemma hasDegNegOneLift_def (h : UnitAddCircle ≃ₜ UnitAddCircle) : HasDegNegOneLift h =
    (∃ H : ℝ ≃ₜ ℝ, IsCircleMapLift H h ∧ StrictAnti H ∧ ∀ x : ℝ, H (x + 1) = H x - 1) := rfl

/-- Characterization of `Dynamics.HasDegNegOneLift`. -/
@[simp, grind =] lemma hasDegNegOneLift_iff (h : UnitAddCircle ≃ₜ UnitAddCircle) :
    HasDegNegOneLift h ↔
      ∃ H : ℝ ≃ₜ ℝ, IsCircleMapLift H h ∧ StrictAnti H ∧ ∀ x : ℝ, H (x + 1) = H x - 1 := Iff.rfl

private lemma strictMono_symm_of_strictMono (H : ℝ ≃ₜ ℝ) (hsm : StrictMono H) :
    StrictMono H.symm := fun _ _ hab ↦ by
  by_contra hle; have hba := hsm.monotone (le_of_not_gt hle)
  exact hab.not_ge (by simpa only [Homeomorph.apply_symm_apply] using hba)

private lemma strictAnti_symm_of_strictAnti (H : ℝ ≃ₜ ℝ) (hsa : StrictAnti H) :
    StrictAnti H.symm := fun _ _ hab ↦ by
  by_contra hle; have hba := hsa.antitone (le_of_not_gt hle)
  exact hab.not_ge (by simpa only [Homeomorph.apply_symm_apply] using hba)

private lemma isCircleMapLift_symm {H : ℝ ≃ₜ ℝ} {h : UnitAddCircle ≃ₜ UnitAddCircle}
    (hL : IsCircleMapLift H h) : IsCircleMapLift H.symm h.symm := by
  refine ⟨H.symm.continuous, fun y ↦ ?_⟩
  have hy : h ((H.symm y : ℝ) : UnitAddCircle) = (y : UnitAddCircle) := by
    rw [← hL.semiconj (H.symm y), Homeomorph.apply_symm_apply]
  exact ((h.symm_apply_eq).mpr hy.symm).symm

/-- `HasDegPosOneLift` is closed under homeomorphism composition `Homeomorph.trans`. -/
theorem hasDegPosOneLift_trans {h₁ h₂ : UnitAddCircle ≃ₜ UnitAddCircle}
    (h1 : HasDegPosOneLift h₁) (h2 : HasDegPosOneLift h₂) : HasDegPosOneLift (h₁.trans h₂) := by
  rcases h1 with ⟨H₁, hL₁, hsm₁, hper₁⟩; rcases h2 with ⟨H₂, hL₂, hsm₂, hper₂⟩
  refine ⟨H₁.trans H₂, ⟨(H₁.trans H₂).continuous, fun x ↦ ?_⟩, hsm₂.comp hsm₁, fun x ↦ ?_⟩
  · change ((H₂ (H₁ x) : ℝ) : UnitAddCircle) = h₂ (h₁ (x : UnitAddCircle))
    rw [← hL₁.semiconj x, ← hL₂.semiconj (H₁ x)]
  · change H₂ (H₁ (x + 1)) = H₂ (H₁ x) + 1; rw [hper₁, hper₂]

/-- `HasDegPosOneLift` is preserved by inversion `Homeomorph.symm`. -/
theorem hasDegPosOneLift_symm {h : UnitAddCircle ≃ₜ UnitAddCircle} (hh : HasDegPosOneLift h) :
    HasDegPosOneLift h.symm := by
  rcases hh with ⟨H, hL, hsm, hper⟩
  refine ⟨H.symm, isCircleMapLift_symm hL, strictMono_symm_of_strictMono H hsm, fun y ↦ ?_⟩
  exact H.injective (by rw [Homeomorph.apply_symm_apply, hper, Homeomorph.apply_symm_apply])

/-- `HasDegNegOneLift` is preserved by inversion `Homeomorph.symm`. -/
theorem hasDegNegOneLift_symm {h : UnitAddCircle ≃ₜ UnitAddCircle} (hh : HasDegNegOneLift h) :
    HasDegNegOneLift h.symm := by
  rcases hh with ⟨H, hL, hsa, hper⟩
  refine ⟨H.symm, isCircleMapLift_symm hL, strictAnti_symm_of_strictAnti H hsa, fun y ↦ ?_⟩
  apply H.injective; have hstep := hper (H.symm y - 1)
  rw [sub_add_cancel, Homeomorph.apply_symm_apply] at hstep
  rw [Homeomorph.apply_symm_apply]; linarith

/-- Precomposing with negation swaps degree-$-1$ and degree-$+1$ lifts. -/
theorem hasDegNegOneLift_iff_hasDegPosOneLift_neg_trans (h : UnitAddCircle ≃ₜ UnitAddCircle) :
    HasDegNegOneLift h ↔ HasDegPosOneLift ((Homeomorph.neg UnitAddCircle).trans h) := by
  constructor
  · rintro ⟨H, hL, hsa, hper⟩
    refine ⟨(Homeomorph.neg ℝ).trans H, ⟨((Homeomorph.neg ℝ).trans H).continuous, fun x ↦ ?_⟩,
      fun _ _ hab ↦ hsa (neg_lt_neg hab), fun x ↦ ?_⟩
    · change ((H (-x) : ℝ) : UnitAddCircle) = h (-(x : UnitAddCircle))
      rw [hL.semiconj (-x), AddCircle.coe_neg]
    · change H (-(x + 1)) = H (-x) + 1
      have hstep := hper (-(x + 1)); rw [show -(x + 1) + 1 = -x by ring] at hstep; linarith
  · rintro ⟨G, hL, hsm, hper⟩
    refine ⟨(Homeomorph.neg ℝ).trans G, ⟨((Homeomorph.neg ℝ).trans G).continuous, fun x ↦ ?_⟩,
      fun _ _ hab ↦ hsm (neg_lt_neg hab), fun x ↦ ?_⟩
    · change ((G (-x) : ℝ) : UnitAddCircle) = h (x : UnitAddCircle)
      have hx := hL.semiconj (-x)
      change ((G (-x) : ℝ) : UnitAddCircle) = h (-((-x : ℝ) : UnitAddCircle)) at hx
      rwa [AddCircle.coe_neg, neg_neg] at hx
    · change G (-(x + 1)) = G (-x) - 1
      have hstep := hper (-(x + 1)); rw [show -(x + 1) + 1 = -x by ring] at hstep; linarith

/-- The identity homeomorphism on `UnitAddCircle` admits a degree-$+1$ lift. -/
theorem hasDegPosOneLift_refl : HasDegPosOneLift (Homeomorph.refl UnitAddCircle) :=
  ⟨Homeomorph.refl ℝ, ⟨continuous_id, fun _ ↦ rfl⟩, strictMono_id, fun _ ↦ rfl⟩

/-- Negation on `UnitAddCircle` admits a degree-$-1$ lift. -/
theorem hasDegNegOneLift_neg : HasDegNegOneLift (Homeomorph.neg UnitAddCircle) :=
  ⟨Homeomorph.neg ℝ,
    ⟨(Homeomorph.neg ℝ).continuous, fun x ↦ by
      change ((-x : ℝ) : UnitAddCircle) = -(x : UnitAddCircle)
      exact AddCircle.coe_neg (p := (1 : ℝ))⟩,
    fun _ _ hab ↦ neg_lt_neg hab, fun x ↦ by change -(x + 1) = -x - 1; ring⟩

private lemma exists_homeomorph_lift_of_isCircleMapLift {h : UnitAddCircle ≃ₜ UnitAddCircle}
    {F : ℝ → ℝ} (hF : IsCircleMapLift F h) : ∃ H : ℝ ≃ₜ ℝ, ⇑H = F := by
  obtain ⟨G, hG_cont, _, hleft, hright⟩ :=
    h.exists_addCircle_lift_symm_leftInverse_rightInverse hF.continuous_lift
      fun x ↦ (hF.semiconj x).symm
  exact ⟨⟨⟨F, G, hleft, hright⟩, hF.continuous_lift, hG_cont⟩, rfl⟩

/-- **Lift dichotomy for circle homeomorphisms.** Every homeomorphism
$h : \mathbb{S}^1 \to \mathbb{S}^1$ admits a degree-$+1$ or a degree-$-1$ homeomorphic lift. -/
theorem hasDegPosOneLift_or_hasDegNegOneLift (h : UnitAddCircle ≃ₜ UnitAddCircle) :
    HasDegPosOneLift h ∨ HasDegNegOneLift h := by
  obtain ⟨F, hF⟩ := exists_isCircleMapLift_of_continuous h.continuous
  obtain ⟨H, hH⟩ := exists_homeomorph_lift_of_isCircleMapLift hF
  have hHL : IsCircleMapLift H h := by rwa [hH]
  rcases AddCircle.strictMono_or_strictAnti_of_lift (T := 1) H.continuous
    (fun x ↦ (hHL.semiconj x).symm) with ⟨hsm, hper⟩ | ⟨hsa, hper⟩
  · exact Or.inl ⟨H, hHL, hsm, hper⟩
  · exact Or.inr ⟨H, hHL, hsa, hper⟩

/-- No circle homeomorphism simultaneously admits both a degree-$+1$ lift and a degree-$-1$ lift. -/
theorem not_hasDegPosOneLift_and_hasDegNegOneLift (h : UnitAddCircle ≃ₜ UnitAddCircle) :
    ¬ (HasDegPosOneLift h ∧ HasDegNegOneLift h) := by
  rintro ⟨⟨H₁, hL₁, _, hper₁⟩, ⟨H₂, hL₂, _, hper₂⟩⟩
  have hdeg_eq := hL₁.circleLiftDegree_eq_of_isCircleMapLift hL₂
  have hd1 : (1 : ℤ) = circleLiftDegree H₁ :=
    eq_circleLiftDegree_of_map_add_one fun x ↦ by simpa using hper₁ x
  have hd2 : (-1 : ℤ) = circleLiftDegree H₂ :=
    eq_circleLiftDegree_of_map_add_one fun x ↦ by simpa [sub_eq_add_neg] using hper₂ x
  omega

/-- Negative witness: `Homeomorph.refl UnitAddCircle` has no degree-$-1$ lift. -/
theorem not_hasDegNegOneLift_refl : ¬ HasDegNegOneLift (Homeomorph.refl UnitAddCircle) :=
  fun hneg ↦ not_hasDegPosOneLift_and_hasDegNegOneLift _ ⟨hasDegPosOneLift_refl, hneg⟩

/-- Negative witness: `Homeomorph.neg UnitAddCircle` has no degree-$+1$ lift. -/
theorem not_hasDegPosOneLift_neg : ¬ HasDegPosOneLift (Homeomorph.neg UnitAddCircle) :=
  fun hpos ↦ not_hasDegPosOneLift_and_hasDegNegOneLift _ ⟨hpos, hasDegNegOneLift_neg⟩

/-- Nontriviality witness: the identity and negation homeomorphisms of `UnitAddCircle` differ. -/
theorem refl_ne_neg_unitAddCircle :
    Homeomorph.refl UnitAddCircle ≠ Homeomorph.neg UnitAddCircle :=
  fun heq ↦ not_hasDegPosOneLift_neg (heq ▸ hasDegPosOneLift_refl)

/-- `HasDegPosOneLift h` holds iff `h` is an orientation-preserving circle homeomorphism. -/
theorem hasDegPosOneLift_iff_isOrientationPreservingCircleHomeo
    (h : UnitAddCircle ≃ₜ UnitAddCircle) :
    HasDegPosOneLift h ↔ IsOrientationPreservingCircleHomeo h := by
  constructor
  · rintro ⟨H, hL, hsm, hper⟩
    let F : CircleDeg1Lift := ⟨⟨H, hsm.monotone⟩, hper⟩
    have hto : F.toCircle = ⇑h := by
      ext z; induction z using QuotientAddGroup.induction_on with | H x =>
      rw [F.toCircle_coe]; exact hL.semiconj x
    exact hto ▸ F.isOrientationPreservingCircleHomeo_toCircle H.bijective
  · intro horient
    rcases hasDegPosOneLift_or_hasDegNegOneLift h with hpos | ⟨H, hL, _, hper⟩
    · exact hpos
    · exfalso
      have hd1 : circleLiftDegree H = 1 := hL.circleLiftDegree_eq_one_of_homeo horient
      have hdneg : (-1 : ℤ) = circleLiftDegree H :=
        eq_circleLiftDegree_of_map_add_one fun x ↦ by simpa [sub_eq_add_neg] using hper x
      omega

/-- A strictly increasing homeomorphism $H : \mathbb{R} \to \mathbb{R}$ sends $(a, b)$ onto
$(H(a), H(b))$ for all $a, b \in \mathbb{R}$. -/
theorem image_Ioo_of_strictMono_homeomorph (H : ℝ ≃ₜ ℝ) (hsm : StrictMono H) (a b : ℝ) :
    H '' Ioo a b = Ioo (H a) (H b) := by
  have hsymm := strictMono_symm_of_strictMono H hsm; ext y
  refine ⟨fun ⟨_, ⟨hax, hxb⟩, hx⟩ ↦ hx ▸ ⟨hsm hax, hsm hxb⟩, fun ⟨hay, hyb⟩ ↦ ?_⟩
  exact ⟨H.symm y, ⟨by simpa only [Homeomorph.symm_apply_apply] using hsymm hay,
    by simpa only [Homeomorph.symm_apply_apply] using hsymm hyb⟩, H.apply_symm_apply y⟩

/-- A strictly decreasing homeomorphism $H : \mathbb{R} \to \mathbb{R}$ sends $(a, b)$ onto
$(H(b), H(a))$ for all $a, b \in \mathbb{R}$. -/
theorem image_Ioo_of_strictAnti_homeomorph (H : ℝ ≃ₜ ℝ) (hsa : StrictAnti H) (a b : ℝ) :
    H '' Ioo a b = Ioo (H b) (H a) := by
  have hsymm := strictAnti_symm_of_strictAnti H hsa; ext y
  refine ⟨fun ⟨_, ⟨hax, hxb⟩, hx⟩ ↦ hx ▸ ⟨hsa hxb, hsa hax⟩, fun ⟨hby, hya⟩ ↦ ?_⟩
  exact ⟨H.symm y, ⟨by simpa only [Homeomorph.symm_apply_apply] using hsymm hya,
    by simpa only [Homeomorph.symm_apply_apply] using hsymm hby⟩, H.apply_symm_apply y⟩

/-- Pulling back $\{v : g(v) = 0\}$ along a continuous lift $H$ of $h$. -/
theorem preimage_zero_of_isCircleMapLift {H : ℝ → ℝ} {h : UnitAddCircle → UnitAddCircle}
    (hH : IsCircleMapLift H h) (g : CircleC1VectorField) :
    H ⁻¹' {v : ℝ | g v = 0} = {u : ℝ | g.toCircle (h (u : UnitAddCircle)) = 0} := by
  ext u; simp only [mem_preimage, mem_ofPred_eq, ← hH.semiconj u, g.toCircle_coe]

/-- Pulling back $\{v : g(v) > 0\}$ along a continuous lift $H$ of $h$. -/
theorem preimage_pos_of_isCircleMapLift {H : ℝ → ℝ} {h : UnitAddCircle → UnitAddCircle}
    (hH : IsCircleMapLift H h) (g : CircleC1VectorField) :
    H ⁻¹' {v : ℝ | 0 < g v} = {u : ℝ | 0 < g.toCircle (h (u : UnitAddCircle))} := by
  ext u; simp only [mem_preimage, mem_ofPred_eq, ← hH.semiconj u, g.toCircle_coe]

/-- Pulling back $\{v : g(v) < 0\}$ along a continuous lift $H$ of $h$. -/
theorem preimage_neg_of_isCircleMapLift {H : ℝ → ℝ} {h : UnitAddCircle → UnitAddCircle}
    (hH : IsCircleMapLift H h) (g : CircleC1VectorField) :
    H ⁻¹' {v : ℝ | g v < 0} = {u : ℝ | g.toCircle (h (u : UnitAddCircle)) < 0} := by
  ext u; simp only [mem_preimage, mem_ofPred_eq, ← hH.semiconj u, g.toCircle_coe]

/-- Image of the circle zero set of $f \in C^1(\mathbb{S}^1)$ under a circle homeomorphism $h$. -/
theorem image_circleZeroSet_eq_symm (h : UnitAddCircle ≃ₜ UnitAddCircle)
    (f : CircleC1VectorField) :
    h '' f.circleZeroSet = {q : UnitAddCircle | f.toCircle (h.symm q) = 0} := by
  ext q; simp only [mem_image, f.mem_circleZeroSet_iff, mem_ofPred_eq]
  exact ⟨fun ⟨_, hp, hpq⟩ ↦ hpq ▸ by simpa only [Homeomorph.symm_apply_apply] using hp,
    fun hq ↦ ⟨h.symm q, hq, h.apply_symm_apply q⟩⟩

end OrientationDichotomy

section PiecewiseLinearBase

variable {n : ℕ} [NeZero n]
/-- The piecewise-linear base interpolation map $B_{x, y} : \mathbb{R} \to \mathbb{R}$ associated
with $n$-tuples $x, y : \mathrm{Fin}\, n \to \mathbb{R}$ ($n \ge 1$). -/
noncomputable def plCircleBase (x y : Fin n → ℝ) (w : ℝ) : ℝ :=
  y ⟨0, NeZero.pos n⟩ + ∑ k : Fin n, (extCircleNodes y k.succ - extCircleNodes y k.castSucc) *
    TauCeti.ramp (extCircleNodes x k.castSucc)
      (extCircleNodes x k.succ - extCircleNodes x k.castSucc) w

/-- Definitional equality for `Dynamics.plCircleBase`. -/
lemma plCircleBase_def (x y : Fin n → ℝ) :
    plCircleBase x y = fun w ↦ y ⟨0, NeZero.pos n⟩ + ∑ k : Fin n,
      (extCircleNodes y k.succ - extCircleNodes y k.castSucc) *
        TauCeti.ramp (extCircleNodes x k.castSucc)
          (extCircleNodes x k.succ - extCircleNodes x k.castSucc) w := rfl

/-- Pointwise evaluation of `Dynamics.plCircleBase`. -/
@[simp, grind =] lemma plCircleBase_apply (x y : Fin n → ℝ) (w : ℝ) :
    plCircleBase x y w = y ⟨0, NeZero.pos n⟩ + ∑ k : Fin n,
      (extCircleNodes y k.succ - extCircleNodes y k.castSucc) *
        TauCeti.ramp (extCircleNodes x k.castSucc)
          (extCircleNodes x k.succ - extCircleNodes x k.castSucc) w := rfl

/-- For every $x, y : \mathrm{Fin}\, n \to \mathbb{R}$ ($n \ge 1$), `plCircleBase x y` is
continuous on $\mathbb{R}$. -/
theorem continuous_plCircleBase (x y : Fin n → ℝ) : Continuous (plCircleBase x y) := by
  rw [plCircleBase_def]; refine continuous_const.add ?_
  have hsum : ∀ s : Finset (Fin n), Continuous fun w : ℝ ↦ ∑ k ∈ s,
      (extCircleNodes y k.succ - extCircleNodes y k.castSucc) *
        TauCeti.ramp (extCircleNodes x k.castSucc)
          (extCircleNodes x k.succ - extCircleNodes x k.castSucc) w := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp_rw [Finset.sum_empty]; exact continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_const.mul (TauCeti.continuous_ramp _ _)).add ih
  exact hsum Finset.univ

private lemma sum_extCircleNodes_sub_lt (y : Fin n → ℝ) (k : Fin n) :
    y ⟨0, NeZero.pos n⟩ + ∑ j ∈ Finset.univ.filter (· < k),
      (extCircleNodes y j.succ - extCircleNodes y j.castSucc) = extCircleNodes y k.castSucc := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  induction k using Fin.induction with
  | zero =>
    have hempty : Finset.univ.filter (· < (0 : Fin (m + 1))) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; exact not_lt.mpr (Fin.zero_le j)
    rw [hempty, Finset.sum_empty, add_zero, extCircleNodes_castSucc]; rfl
  | succ i ih =>
    have hfilt : Finset.univ.filter (· < i.succ) =
        insert i.castSucc (Finset.univ.filter (· < i.castSucc)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun hj ↦ (eq_or_lt_of_le (Nat.le_of_lt_succ hj)).imp Fin.ext id,
        fun hj ↦ hj.elim (fun h ↦ h ▸ Fin.castSucc_lt_succ) (·.trans Fin.castSucc_lt_succ)⟩
    have hnotmem : i.castSucc ∉ Finset.univ.filter (· < i.castSucc) := by simp
    rw [hfilt, Finset.sum_insert hnotmem]
    have hstep : extCircleNodes y i.castSucc.succ = extCircleNodes y i.succ.castSucc := by congr 1
    rw [hstep]; linarith [ih]

section BaseXSpan

variable {x : Fin n → ℝ} (y : Fin n → ℝ) (hx : StrictMono x)
variable (hx_span : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < x ⟨0, NeZero.pos n⟩ + 1)
include hx hx_span
/-- On each closed subinterval $[\hat{x}_k, \hat{x}_{k+1}]$, `plCircleBase x y` is given by the
affine interpolation formula between $\hat{y}_k$ and $\hat{y}_{k+1}$. -/
theorem plCircleBase_eq_affine_of_mem_Icc (k : Fin n) {w : ℝ}
    (hw : w ∈ Icc (extCircleNodes x k.castSucc) (extCircleNodes x k.succ)) :
    plCircleBase x y w = extCircleNodes y k.castSucc +
      (extCircleNodes y k.succ - extCircleNodes y k.castSucc) *
        ((w - extCircleNodes x k.castSucc) /
          (extCircleNodes x k.succ - extCircleNodes x k.castSucc)) := by
  have hsmX := strictMono_extCircleNodes hx hx_span
  rw [plCircleBase_apply]
  let f : Fin n → ℝ := fun j ↦ (extCircleNodes y j.succ - extCircleNodes y j.castSucc) *
    TauCeti.ramp (extCircleNodes x j.castSucc)
      (extCircleNodes x j.succ - extCircleNodes x j.castSucc) w
  have hle_split : Finset.univ.filter (· ≤ k) = insert k (Finset.univ.filter (· < k)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      le_iff_eq_or_lt]
  have hgt : Finset.univ.filter (fun j : Fin n ↦ ¬ j ≤ k) = Finset.univ.filter (k < ·) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  have hsplit : ∑ j : Fin n, f j =
      (∑ j ∈ Finset.univ.filter (· < k), f j) + f k + ∑ j ∈ Finset.univ.filter (k < ·), f j := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (· ≤ k)),
      hle_split, Finset.sum_insert (by simp : k ∉ Finset.univ.filter (· < k)), hgt]; ring
  have hlt_sum : ∑ j ∈ Finset.univ.filter (· < k), f j =
      ∑ j ∈ Finset.univ.filter (· < k), (extCircleNodes y j.succ - extCircleNodes y j.castSucc) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hjle : j.succ ≤ k.castSucc := Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hj).2
      dsimp only [f]
      rw [TauCeti.ramp_eq_one (sub_pos.mpr (hsmX (Fin.castSucc_lt_succ (i := j))))
        (by rw [add_sub_cancel]; exact (hsmX.monotone hjle).trans hw.1), mul_one]
  have hgt_sum : ∑ j ∈ Finset.univ.filter (k < ·), f j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hkle : k.succ ≤ j.castSucc := Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hj).2
      dsimp only [f]
      rw [TauCeti.ramp_eq_zero (sub_pos.mpr (hsmX (Fin.castSucc_lt_succ (i := j)))).le
        (hw.2.trans (hsmX.monotone hkle)), mul_zero]
  change y ⟨0, NeZero.pos n⟩ + ∑ j : Fin n, f j = _
  rw [hsplit, hlt_sum, hgt_sum, add_zero]
  dsimp only [f]
  rw [TauCeti.ramp_eq_div (sub_pos.mpr (hsmX (Fin.castSucc_lt_succ (i := k))))
    (by rwa [add_sub_cancel])]
  linarith [sum_extCircleNodes_sub_lt y k]

/-- `plCircleBase x y` maps every extended node $\hat{x}_m$ ($0 \le m \le n$) to $\hat{y}_m$. -/
theorem plCircleBase_extCircleNodes (m : Fin (n + 1)) :
    plCircleBase x y (extCircleNodes x m) = extCircleNodes y m := by
  have hsmX := strictMono_extCircleNodes hx hx_span
  rcases Fin.eq_castSucc_or_eq_last m with ⟨k, rfl⟩ | rfl
  · have hw : extCircleNodes x k.castSucc ∈
        Icc (extCircleNodes x k.castSucc) (extCircleNodes x k.succ) :=
      ⟨le_rfl, (hsmX (Fin.castSucc_lt_succ (i := k))).le⟩
    rw [plCircleBase_eq_affine_of_mem_Icc y hx hx_span k hw, sub_self, zero_div, mul_zero,
      add_zero]
  · let kn : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
    have hkn : kn.succ = Fin.last n := Fin.ext (Nat.sub_add_cancel (NeZero.pos n))
    have hw : extCircleNodes x (Fin.last n) ∈
        Icc (extCircleNodes x kn.castSucc) (extCircleNodes x kn.succ) := by
      rw [hkn]; exact ⟨(hsmX (hkn ▸ Fin.castSucc_lt_succ (i := kn))).le, le_rfl⟩
    rw [plCircleBase_eq_affine_of_mem_Icc y hx hx_span kn hw, ← hkn,
      div_self (extCircleNodes_step_pos hx hx_span kn).ne', mul_one, add_sub_cancel]

/-- `plCircleBase x y` maps every node $x_i$ ($0 \le i < n$) to $y_i$. -/
theorem plCircleBase_node (i : Fin n) : plCircleBase x y (x i) = y i := by
  simpa only [extCircleNodes_castSucc] using plCircleBase_extCircleNodes y hx hx_span i.castSucc

private lemma plCircleBase_add_one :
    plCircleBase x y (x ⟨0, NeZero.pos n⟩ + 1) = y ⟨0, NeZero.pos n⟩ + 1 := by
  simpa only [extCircleNodes_last] using plCircleBase_extCircleNodes y hx hx_span (Fin.last n)

end BaseXSpan

section BaseProps

variable {x y : Fin n → ℝ} (hx : StrictMono x)
variable (hx_span : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < x ⟨0, NeZero.pos n⟩ + 1)
variable (hy : StrictMono y)
variable (hy_span : y ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < y ⟨0, NeZero.pos n⟩ + 1)
include hx hx_span hy hy_span
/-- `plCircleBase x y` is strictly increasing on $[x_0, x_0 + 1]$. -/
theorem strictMonoOn_plCircleBase :
    StrictMonoOn (plCircleBase x y) (Icc (x ⟨0, NeZero.pos n⟩) (x ⟨0, NeZero.pos n⟩ + 1)) := by
  have hsmX := strictMono_extCircleNodes hx hx_span
  intro u hu v hv huv; rw [plCircleBase_apply, plCircleBase_apply]
  have hsum : ∑ k : Fin n, (extCircleNodes y k.succ - extCircleNodes y k.castSucc) *
        TauCeti.ramp (extCircleNodes x k.castSucc)
          (extCircleNodes x k.succ - extCircleNodes x k.castSucc) u <
      ∑ k : Fin n, (extCircleNodes y k.succ - extCircleNodes y k.castSucc) *
        TauCeti.ramp (extCircleNodes x k.castSucc)
          (extCircleNodes x k.succ - extCircleNodes x k.castSucc) v := by
    refine Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left
      (TauCeti.monotone_ramp _ (sub_pos.mpr (hsmX (Fin.castSucc_lt_succ (i := j)))).le huv.le)
      (extCircleNodes_step_pos hy hy_span j).le) ?_
    obtain ⟨k, hk⟩ := exists_subinterval_of_mem_Icc (x := x) (w := (u + v) / 2)
      ⟨by linarith [hu.1, huv], by linarith [hv.2, huv]⟩
    refine ⟨k, Finset.mem_univ k, mul_lt_mul_of_pos_left ?_ (extCircleNodes_step_pos hy hy_span k)⟩
    have hstep := hsmX (Fin.castSucc_lt_succ (i := k))
    set a := max u (extCircleNodes x k.castSucc); set b := min v (extCircleNodes x k.succ)
    have hab : a < b := lt_min (max_lt huv (by linarith [hk.1])) (max_lt (by linarith [hk.2]) hstep)
    let ρ := TauCeti.ramp (extCircleNodes x k.castSucc)
      (extCircleNodes x k.succ - extCircleNodes x k.castSucc)
    have hmono : Monotone ρ := TauCeti.monotone_ramp _ (sub_pos.mpr hstep).le
    have ha : a ∈ Icc (extCircleNodes x k.castSucc) (extCircleNodes x k.succ) :=
      ⟨le_max_right _ _, hab.le.trans (min_le_right _ _)⟩
    have hb : b ∈ Icc (extCircleNodes x k.castSucc) (extCircleNodes x k.succ) :=
      ⟨(le_max_right _ _).trans hab.le, min_le_right _ _⟩
    calc ρ u ≤ ρ a := hmono (le_max_left _ _)
      _ < ρ b := by
          dsimp only [ρ]
          rw [TauCeti.ramp_eq_div (sub_pos.mpr hstep) (by rwa [add_sub_cancel]),
            TauCeti.ramp_eq_div (sub_pos.mpr hstep) (by rwa [add_sub_cancel])]
          exact div_lt_div_of_pos_right (sub_lt_sub_right hab _) (sub_pos.mpr hstep)
      _ ≤ ρ v := hmono (min_le_left _ _)
  linarith

/-- For $w \in [x_0, x_0 + 1]$, `plCircleBase x y w ∈ [y_0, y_0 + 1]`. -/
theorem plCircleBase_mem_Icc {w : ℝ}
    (hw : w ∈ Icc (x ⟨0, NeZero.pos n⟩) (x ⟨0, NeZero.pos n⟩ + 1)) :
    plCircleBase x y w ∈ Icc (y ⟨0, NeZero.pos n⟩) (y ⟨0, NeZero.pos n⟩ + 1) := by
  have hmono := (strictMonoOn_plCircleBase hx hx_span hy hy_span).monotoneOn
  exact ⟨plCircleBase_node y hx hx_span ⟨0, NeZero.pos n⟩ ▸ hmono ⟨le_rfl, by linarith⟩ hw hw.1,
    plCircleBase_add_one y hx hx_span ▸ hmono hw ⟨by linarith, le_rfl⟩ hw.2⟩

/-- For $w \in [x_0, x_0 + 1)$, `plCircleBase x y w ∈ [y_0, y_0 + 1)`. -/
theorem plCircleBase_mem_Ico {w : ℝ}
    (hw : w ∈ Ico (x ⟨0, NeZero.pos n⟩) (x ⟨0, NeZero.pos n⟩ + 1)) :
    plCircleBase x y w ∈ Ico (y ⟨0, NeZero.pos n⟩) (y ⟨0, NeZero.pos n⟩ + 1) :=
  ⟨(plCircleBase_mem_Icc hx hx_span hy hy_span ⟨hw.1, hw.2.le⟩).1,
    plCircleBase_add_one y hx hx_span ▸
      strictMonoOn_plCircleBase hx hx_span hy hy_span ⟨hw.1, hw.2.le⟩ ⟨by linarith, le_rfl⟩ hw.2⟩

/-- On $[x_0, x_0 + 1]$, `plCircleBase y x` is a left inverse to `plCircleBase x y`. -/
theorem plCircleBase_comp_symm {w : ℝ}
    (hw : w ∈ Icc (x ⟨0, NeZero.pos n⟩) (x ⟨0, NeZero.pos n⟩ + 1)) :
    plCircleBase y x (plCircleBase x y w) = w := by
  obtain ⟨k, hk⟩ := exists_subinterval_of_mem_Icc (x := x) hw
  have hdx := extCircleNodes_step_pos hx hx_span k; have hdy := extCircleNodes_step_pos hy hy_span k
  have hv_eq := plCircleBase_eq_affine_of_mem_Icc y hx hx_span k hk
  have ht0 := div_nonneg (sub_nonneg.mpr hk.1) hdx.le
  have ht1 := (div_le_one hdx).mpr (show w - extCircleNodes x k.castSucc ≤ _ by linarith [hk.2])
  have hv_mem : plCircleBase x y w ∈ Icc (extCircleNodes y k.castSucc) (extCircleNodes y k.succ) :=
    hv_eq ▸ ⟨by nlinarith, by nlinarith⟩
  rw [plCircleBase_eq_affine_of_mem_Icc x hy hy_span k hv_mem, hv_eq]
  field_simp [hdx.ne', hdy.ne']; ring

end BaseProps

end PiecewiseLinearBase

section PiecewiseLinearLift

variable {n : ℕ} [NeZero n]
/-- Degree-$1$ real extension $L_{x, y} : \mathbb{R} \to \mathbb{R}$ of `plCircleBase x y`. -/
noncomputable def plCircleLift (x y : Fin n → ℝ) (u : ℝ) : ℝ :=
  plCircleBase x y (x ⟨0, NeZero.pos n⟩ + Int.fract (u - x ⟨0, NeZero.pos n⟩)) +
    ⌊u - x ⟨0, NeZero.pos n⟩⌋

/-- Definitional equality for `Dynamics.plCircleLift`. -/
lemma plCircleLift_def (x y : Fin n → ℝ) :
    plCircleLift x y = fun u ↦
      plCircleBase x y (x ⟨0, NeZero.pos n⟩ + Int.fract (u - x ⟨0, NeZero.pos n⟩)) +
        ⌊u - x ⟨0, NeZero.pos n⟩⌋ := rfl

/-- Pointwise evaluation of `Dynamics.plCircleLift`. -/
@[simp, grind =] lemma plCircleLift_apply (x y : Fin n → ℝ) (u : ℝ) :
    plCircleLift x y u =
      plCircleBase x y (x ⟨0, NeZero.pos n⟩ + Int.fract (u - x ⟨0, NeZero.pos n⟩)) +
        ⌊u - x ⟨0, NeZero.pos n⟩⌋ := rfl

private lemma add_fract_sub_mem_Ico (x : Fin n → ℝ) (u : ℝ) :
    x ⟨0, NeZero.pos n⟩ + Int.fract (u - x ⟨0, NeZero.pos n⟩) ∈
      Ico (x ⟨0, NeZero.pos n⟩) (x ⟨0, NeZero.pos n⟩ + 1) :=
  ⟨by linarith [Int.fract_nonneg (u - x ⟨0, NeZero.pos n⟩)],
    by linarith [Int.fract_lt_one (u - x ⟨0, NeZero.pos n⟩)]⟩

/-- Integer shift property $L_{x, y}(u + m) = L_{x, y}(u) + m$ for all $m \in \mathbb{Z}$. -/
theorem plCircleLift_add_int (x y : Fin n → ℝ) (u : ℝ) (m : ℤ) :
    plCircleLift x y (u + m) = plCircleLift x y u + m := by
  rw [plCircleLift_apply, plCircleLift_apply]
  have hsub : u + (m : ℝ) - x ⟨0, NeZero.pos n⟩ = (u - x ⟨0, NeZero.pos n⟩) + m := by ring
  rw [hsub, Int.fract_add_intCast, Int.floor_add_intCast]; push_cast; ring

/-- Unit shift property $L_{x, y}(u + 1) = L_{x, y}(u) + 1$ for all $u \in \mathbb{R}$. -/
theorem plCircleLift_add_one (x y : Fin n → ℝ) (u : ℝ) :
    plCircleLift x y (u + 1) = plCircleLift x y u + 1 := by
  simpa only [Int.cast_one] using plCircleLift_add_int x y u 1

/-- On $[x_0, x_0 + 1)$, `plCircleLift x y` agrees unconditionally with `plCircleBase x y`. -/
theorem plCircleLift_eq_plCircleBase_of_mem_Ico (x y : Fin n → ℝ) {u : ℝ}
    (hu : u ∈ Ico (x ⟨0, NeZero.pos n⟩) (x ⟨0, NeZero.pos n⟩ + 1)) :
    plCircleLift x y u = plCircleBase x y u := by
  have hsub : u - x ⟨0, NeZero.pos n⟩ ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hu.1, by linarith [hu.2]⟩
  rw [plCircleLift_apply, Int.fract_eq_self.mpr hsub, Int.floor_eq_zero_iff.mpr hsub,
    Int.cast_zero, add_zero, add_sub_cancel]

section LiftXSpan

variable {x : Fin n → ℝ} (y : Fin n → ℝ) (hx : StrictMono x)
variable (hx_span : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < x ⟨0, NeZero.pos n⟩ + 1)
include hx hx_span
/-- On $[x_0, x_0 + 1]$, `plCircleLift x y` agrees with `plCircleBase x y`. -/
theorem plCircleLift_eq_plCircleBase_of_mem_Icc {u : ℝ}
    (hu : u ∈ Icc (x ⟨0, NeZero.pos n⟩) (x ⟨0, NeZero.pos n⟩ + 1)) :
    plCircleLift x y u = plCircleBase x y u := by
  rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · rw [plCircleLift_add_one, plCircleLift_eq_plCircleBase_of_mem_Ico x y ⟨le_rfl, by linarith⟩,
      plCircleBase_node y hx hx_span ⟨0, NeZero.pos n⟩, plCircleBase_add_one y hx hx_span]
  · exact plCircleLift_eq_plCircleBase_of_mem_Ico x y ⟨hu.1, hlt⟩

/-- `plCircleLift x y` maps every extended node $\hat{x}_m$ ($0 \le m \le n$) to $\hat{y}_m$. -/
theorem plCircleLift_extCircleNodes (m : Fin (n + 1)) :
    plCircleLift x y (extCircleNodes x m) = extCircleNodes y m := by
  have hsmX := strictMono_extCircleNodes hx hx_span
  have hmem : extCircleNodes x m ∈ Icc (x ⟨0, NeZero.pos n⟩) (x ⟨0, NeZero.pos n⟩ + 1) := by
    rw [← extCircleNodes_last x, ← extCircleNodes_zero x]
    exact ⟨hsmX.monotone (Fin.zero_le m), hsmX.monotone (Fin.le_last m)⟩
  rw [plCircleLift_eq_plCircleBase_of_mem_Icc y hx hx_span hmem,
    plCircleBase_extCircleNodes y hx hx_span m]

/-- `plCircleLift x y` maps every node $x_i$ ($0 \le i < n$) to $y_i$. -/
theorem plCircleLift_node (i : Fin n) : plCircleLift x y (x i) = y i := by
  simpa only [extCircleNodes_castSucc] using plCircleLift_extCircleNodes y hx hx_span i.castSucc

/-- `plCircleLift x y` is continuous on $\mathbb{R}$. -/
theorem continuous_plCircleLift : Continuous (plCircleLift x y) := by
  let x₀ := x ⟨0, NeZero.pos n⟩
  let g₀ : ℝ → ℝ := fun t ↦ plCircleBase x y (x₀ + t) - t
  have hg₀_cont : Continuous g₀ :=
    ((continuous_plCircleBase x y).comp (continuous_const.add continuous_id)).sub continuous_id
  have hg₀_end : g₀ 0 = g₀ 1 := by
    have h0 : plCircleBase x y (x₀ + 0) = y ⟨0, NeZero.pos n⟩ := by
      rw [add_zero]; exact plCircleBase_node y hx hx_span ⟨0, NeZero.pos n⟩
    have h1 := plCircleBase_add_one y hx hx_span
    change plCircleBase x y (x₀ + 0) - 0 = plCircleBase x y (x₀ + 1) - 1; linarith
  have hper_cont : Continuous (periodicFractExt g₀) :=
    (contDiff_periodicFractExt_of_contDiffOn_Icc 0 (contDiffOn_zero.mpr hg₀_cont.continuousOn)
      fun m hm ↦ by
        obtain rfl : m = 0 := Nat.le_zero.mp hm
        simpa only [iteratedDerivWithin_zero] using hg₀_end).continuous
  have heq : plCircleLift x y = fun u ↦ periodicFractExt g₀ (u - x₀) + (u - x₀) := by
    ext u; have hff := Int.fract_add_floor (u - x₀)
    change plCircleBase x y (x₀ + Int.fract (u - x₀)) + ⌊u - x₀⌋ =
      (plCircleBase x y (x₀ + Int.fract (u - x₀)) - Int.fract (u - x₀)) + (u - x₀); linarith
  rw [heq]
  exact (hper_cont.comp (continuous_id.sub continuous_const)).add
    (continuous_id.sub continuous_const)

end LiftXSpan

section LiftProps

variable {x y : Fin n → ℝ} (hx : StrictMono x)
variable (hx_span : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < x ⟨0, NeZero.pos n⟩ + 1)
variable (hy : StrictMono y)
variable (hy_span : y ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < y ⟨0, NeZero.pos n⟩ + 1)
include hx hx_span hy hy_span
/-- `plCircleLift x y` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_plCircleLift : StrictMono (plCircleLift x y) := by
  intro u v huv; let x₀ := x ⟨0, NeZero.pos n⟩
  have hu_mem := add_fract_sub_mem_Ico x u; have hv_mem := add_fract_sub_mem_Ico x v
  have hfl : ⌊u - x₀⌋ ≤ ⌊v - x₀⌋ := Int.floor_mono (sub_le_sub_right huv.le _)
  rw [plCircleLift_apply, plCircleLift_apply]
  rcases eq_or_lt_of_le hfl with heq | hlt
  · have hfr : Int.fract (u - x₀) < Int.fract (v - x₀) := by
      have hu_eq := Int.fract_add_floor (u - x₀); have hv_eq := Int.fract_add_floor (v - x₀)
      have hcast : (⌊u - x₀⌋ : ℝ) = ⌊v - x₀⌋ := congrArg Int.cast heq
      linarith
    have hsm := strictMonoOn_plCircleBase hx hx_span hy hy_span
      ⟨hu_mem.1, hu_mem.2.le⟩ ⟨hv_mem.1, hv_mem.2.le⟩ (by linarith)
    rw [show ⌊u - x ⟨0, NeZero.pos n⟩⌋ = ⌊v - x ⟨0, NeZero.pos n⟩⌋ from heq]; linarith
  · have hstep : (⌊u - x₀⌋ : ℝ) + 1 ≤ ⌊v - x₀⌋ := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    linarith [(plCircleBase_mem_Ico hx hx_span hy hy_span hu_mem).2,
      (plCircleBase_mem_Ico hx hx_span hy hy_span hv_mem).1]

/-- `plCircleLift y x` is the inverse of `plCircleLift x y` on $\mathbb{R}$. -/
theorem plCircleLift_comp_symm (u : ℝ) : plCircleLift y x (plCircleLift x y u) = u := by
  set w := x ⟨0, NeZero.pos n⟩ + Int.fract (u - x ⟨0, NeZero.pos n⟩)
  have hw_Ico : w ∈ Ico (x ⟨0, NeZero.pos n⟩) (x ⟨0, NeZero.pos n⟩ + 1) :=
    add_fract_sub_mem_Ico x u
  rw [plCircleLift_apply x y u, plCircleLift_add_int y x (plCircleBase x y w),
    plCircleLift_eq_plCircleBase_of_mem_Ico y x (plCircleBase_mem_Ico hx hx_span hy hy_span hw_Ico),
    plCircleBase_comp_symm hx hx_span hy hy_span ⟨hw_Ico.1, hw_Ico.2.le⟩]
  have hff := Int.fract_add_floor (u - x ⟨0, NeZero.pos n⟩); dsimp only [w]; linarith

end LiftProps

end PiecewiseLinearLift

section PiecewiseLinearHomeomorphs

variable {n : ℕ} [NeZero n]
/-- Quotient projection $u \mapsto e(L_{x, y}(u))$ of `plCircleLift x y` is $1$-periodic. -/
theorem periodic_coe_plCircleLift (x y : Fin n → ℝ) :
    Periodic (fun u : ℝ ↦ (plCircleLift x y u : UnitAddCircle)) 1 := fun u ↦ by
  dsimp only; rw [plCircleLift_add_one, AddCircle.coe_add_period]

section Bundled

variable (x y : Fin n → ℝ) (hx : StrictMono x)
variable (hx_span : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < x ⟨0, NeZero.pos n⟩ + 1)
variable (hy : StrictMono y)
variable (hy_span : y ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < y ⟨0, NeZero.pos n⟩ + 1)
/-- Strictly increasing piecewise-linear homeomorphism $\mathbb{R} \simeq_t \mathbb{R}$
interpolating cyclic node tuples $x$ and $y$, with inverse `plCircleLiftHomeomorph y x`. -/
noncomputable def plCircleLiftHomeomorph : ℝ ≃ₜ ℝ where
  toFun := plCircleLift x y
  invFun := plCircleLift y x
  left_inv := plCircleLift_comp_symm hx hx_span hy hy_span
  right_inv := plCircleLift_comp_symm hy hy_span hx hx_span
  continuous_toFun := continuous_plCircleLift y hx hx_span
  continuous_invFun := continuous_plCircleLift x hy hy_span

/-- Definitional equality for `Dynamics.plCircleLiftHomeomorph`. -/
lemma plCircleLiftHomeomorph_def :
    ⇑(plCircleLiftHomeomorph x y hx hx_span hy hy_span) = plCircleLift x y := rfl

/-- Pointwise evaluation of `Dynamics.plCircleLiftHomeomorph`. -/
@[simp, grind =] lemma plCircleLiftHomeomorph_apply (u : ℝ) :
    plCircleLiftHomeomorph x y hx hx_span hy hy_span u = plCircleLift x y u := rfl

/-- Inverse of `plCircleLiftHomeomorph x y` is `plCircleLiftHomeomorph y x`. -/
@[simp, grind =] lemma plCircleLiftHomeomorph_symm :
    (plCircleLiftHomeomorph x y hx hx_span hy hy_span).symm =
      plCircleLiftHomeomorph y x hy hy_span hx hx_span := rfl

/-- Orientation-preserving piecewise-linear circle homeomorphism `UnitAddCircle ≃ₜ UnitAddCircle`
interpolating cyclic node tuples $x$ and $y$ via `AddCircle.homeomorphOfLift`. -/
noncomputable def piecewiseLinearCircleHomeomorph : UnitAddCircle ≃ₜ UnitAddCircle :=
  AddCircle.homeomorphOfLift (periodic_coe_plCircleLift x y).lift one_ne_zero
    (strictMono_plCircleLift hx hx_span hy hy_span).injective (continuous_plCircleLift y hx hx_span)
    (plCircleLift_add_one x y) fun u ↦ (periodic_coe_plCircleLift x y).lift_coe u

/-- Definitional equality for `Dynamics.piecewiseLinearCircleHomeomorph`. -/
lemma piecewiseLinearCircleHomeomorph_def :
    ⇑(piecewiseLinearCircleHomeomorph x y hx hx_span hy hy_span) =
      (periodic_coe_plCircleLift x y).lift :=
  AddCircle.coe_homeomorphOfLift one_ne_zero
    (strictMono_plCircleLift hx hx_span hy hy_span).injective
    (continuous_plCircleLift y hx hx_span) (plCircleLift_add_one x y)
    fun u ↦ (periodic_coe_plCircleLift x y).lift_coe u

/-- Evaluation of `piecewiseLinearCircleHomeomorph` on `(u : UnitAddCircle)`. -/
@[simp, grind =] lemma piecewiseLinearCircleHomeomorph_coe (u : ℝ) :
    piecewiseLinearCircleHomeomorph x y hx hx_span hy hy_span (u : UnitAddCircle) =
      (plCircleLift x y u : UnitAddCircle) := by
  rw [piecewiseLinearCircleHomeomorph_def]; exact (periodic_coe_plCircleLift x y).lift_coe u

/-- Inverse of `piecewiseLinearCircleHomeomorph x y` is `piecewiseLinearCircleHomeomorph y x`. -/
@[simp, grind =] lemma piecewiseLinearCircleHomeomorph_symm :
    (piecewiseLinearCircleHomeomorph x y hx hx_span hy hy_span).symm =
      piecewiseLinearCircleHomeomorph y x hy hy_span hx hx_span := by
  ext z; induction z using QuotientAddGroup.induction_on with | H u =>
  apply (piecewiseLinearCircleHomeomorph x y hx hx_span hy hy_span).injective
  rw [Homeomorph.apply_symm_apply, piecewiseLinearCircleHomeomorph_coe,
    piecewiseLinearCircleHomeomorph_coe, plCircleLift_comp_symm hy hy_span hx hx_span u]

end Bundled

section BundledProps

variable {x y : Fin n → ℝ} (hx : StrictMono x)
variable (hx_span : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < x ⟨0, NeZero.pos n⟩ + 1)
variable (hy : StrictMono y)
variable (hy_span : y ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < y ⟨0, NeZero.pos n⟩ + 1)
/-- `plCircleLiftHomeomorph` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_plCircleLiftHomeomorph :
    StrictMono (plCircleLiftHomeomorph x y hx hx_span hy hy_span) :=
  strictMono_plCircleLift hx hx_span hy hy_span

/-- Unit shift equivariance for `plCircleLiftHomeomorph`. -/
theorem plCircleLiftHomeomorph_add_one (u : ℝ) :
    plCircleLiftHomeomorph x y hx hx_span hy hy_span (u + 1) =
      plCircleLiftHomeomorph x y hx hx_span hy hy_span u + 1 :=
  plCircleLift_add_one x y u

/-- Integer shift equivariance for `plCircleLiftHomeomorph`. -/
theorem plCircleLiftHomeomorph_add_int (u : ℝ) (m : ℤ) :
    plCircleLiftHomeomorph x y hx hx_span hy hy_span (u + m) =
      plCircleLiftHomeomorph x y hx hx_span hy hy_span u + m :=
  plCircleLift_add_int x y u m

/-- Node interpolation for `plCircleLiftHomeomorph`: $H(x_i) = y_i$. -/
theorem plCircleLiftHomeomorph_node (i : Fin n) :
    plCircleLiftHomeomorph x y hx hx_span hy hy_span (x i) = y i :=
  plCircleLift_node y hx hx_span i

/-- Extended node interpolation for `plCircleLiftHomeomorph`: $H(\hat{x}_m) = \hat{y}_m$. -/
theorem plCircleLiftHomeomorph_extCircleNodes (m : Fin (n + 1)) :
    plCircleLiftHomeomorph x y hx hx_span hy hy_span (extCircleNodes x m) = extCircleNodes y m :=
  plCircleLift_extCircleNodes y hx hx_span m

/-- `plCircleLiftHomeomorph` maps $(\hat{x}_k, \hat{x}_{k+1})$ onto $(\hat{y}_k, \hat{y}_{k+1})$. -/
theorem plCircleLiftHomeomorph_image_Ioo (k : Fin n) :
    plCircleLiftHomeomorph x y hx hx_span hy hy_span ''
        Ioo (extCircleNodes x k.castSucc) (extCircleNodes x k.succ) =
      Ioo (extCircleNodes y k.castSucc) (extCircleNodes y k.succ) := by
  have hsm := strictMono_plCircleLiftHomeomorph hx hx_span hy hy_span
  rw [image_Ioo_of_strictMono_homeomorph _ hsm,
    plCircleLiftHomeomorph_extCircleNodes hx hx_span hy hy_span,
    plCircleLiftHomeomorph_extCircleNodes hx hx_span hy hy_span]

/-- Circle node interpolation: `piecewiseLinearCircleHomeomorph` maps $e(x_i)$ to $e(y_i)$. -/
theorem piecewiseLinearCircleHomeomorph_node (i : Fin n) :
    piecewiseLinearCircleHomeomorph x y hx hx_span hy hy_span (x i : UnitAddCircle) =
      (y i : UnitAddCircle) := by
  rw [piecewiseLinearCircleHomeomorph_coe, plCircleLift_node y hx hx_span i]

/-- `plCircleLift x y` is a continuous lift of `piecewiseLinearCircleHomeomorph x y`. -/
theorem isCircleMapLift_plCircleLift :
    IsCircleMapLift (plCircleLift x y)
      (piecewiseLinearCircleHomeomorph x y hx hx_span hy hy_span) :=
  ⟨continuous_plCircleLift y hx hx_span,
    fun u ↦ (piecewiseLinearCircleHomeomorph_coe x y hx hx_span hy hy_span u).symm⟩

/-- `piecewiseLinearCircleHomeomorph` admits a degree-$+1$ lift. -/
theorem hasDegPosOneLift_piecewiseLinearCircleHomeomorph :
    HasDegPosOneLift (piecewiseLinearCircleHomeomorph x y hx hx_span hy hy_span) :=
  ⟨plCircleLiftHomeomorph x y hx hx_span hy hy_span,
    isCircleMapLift_plCircleLift hx hx_span hy hy_span,
    strictMono_plCircleLiftHomeomorph hx hx_span hy hy_span,
    plCircleLiftHomeomorph_add_one hx hx_span hy hy_span⟩

/-- `piecewiseLinearCircleHomeomorph` is an orientation-preserving circle homeomorphism. -/
theorem isOrientationPreservingCircleHomeo_piecewiseLinearCircleHomeomorph :
    IsOrientationPreservingCircleHomeo
      (piecewiseLinearCircleHomeomorph x y hx hx_span hy hy_span) :=
  (hasDegPosOneLift_iff_isOrientationPreservingCircleHomeo _).mp
    (hasDegPosOneLift_piecewiseLinearCircleHomeomorph hx hx_span hy hy_span)

end BundledProps

end PiecewiseLinearHomeomorphs

end Dynamics
