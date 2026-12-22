module

public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
public import PaperLib.Topology.Metrizable.MappingCylinder
public import Mathlib.Topology.Homotopy.Equiv

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sequences

/-!
# Strong Deformation Retractions of Metrizable Mapping Cylinders and Cylinder Products

This module constructs strong deformation retractions for Melikhov's metrizable mapping cylinder
`TopologicalSpace.MetrizableCylinder` and its product with `unitInterval`, under standard Lean
axioms: (1) `TopologicalSpace.MetrizableCylinder.deformation`, scaling height to $0$ while fixing
`Set.range mkBase`, inducing `TopologicalSpace.MetrizableCylinder.homotopyEquiv`
(`MetrizableCylinder f ≃ₕ N`), base retracts, and connectedness/path-connectedness inheritance;
(2) `TopologicalSpace.unitSquareCornerRetraction` and
`TopologicalSpace.unitSquareCornerDeformation`, radially projecting `[0, 1]²` from `(0, 2)` onto
`({1} × [0, 1]) ∪ ([0, 1] × {0})`; and (3) `TopologicalSpace.MetrizableCylinder.prodDeformationZero`
and `TopologicalSpace.MetrizableCylinder.prodDeformationOne`, lifting the corner deformation to
`MetrizableCylinder f × [0, 1]` onto `(Set.range mkTop ×ˢ Set.univ) ∪ (Set.univ ×ˢ {0})` and
`(Set.range mkTop ×ˢ Set.univ) ∪ (Set.univ ×ˢ {1})`.

## Main declarations

- `TopologicalSpace.MetrizableCylinder.deformation`,
  `TopologicalSpace.MetrizableCylinder.homotopyEquiv`,
  `TopologicalSpace.MetrizableCylinder.isRetract_base`,
  `TopologicalSpace.MetrizableCylinder.isSubsetRetract_range_mkBase`.
- `TopologicalSpace.unitSquareCornerRetraction`, `TopologicalSpace.unitSquareCornerDeformation`.
- `TopologicalSpace.MetrizableCylinder.prodDeformationZero`,
  `TopologicalSpace.MetrizableCylinder.prodDeformationOne`.

## References

* Vladislav Zemlyanoy, *Fine shape of metrizable spaces as a left fraction localization*,
  arXiv:2311.11624 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open Filter Function Set Topology unitInterval
universe u v w

namespace TopologicalSpace

/-! ### 1. Fiberwise Height Reparametrization and Base Strong Deformation Retraction -/

namespace MetrizableCylinder
section BaseDeformation
variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]

private def withHeight (f : C(M, N)) (x : MetrizableCylinder f) (s' : unitInterval) :
    MetrizableCylinder f :=
  match x.toJoin with
  | MetrizableJoin.left m => mkPair (f := f) m s'
  | MetrizableJoin.mid m _ _ => mkPair (f := f) m s'
  | MetrizableJoin.right n => mkBase (f := f) n

private lemma withHeight_mkBase (f : C(M, N)) (n : N) (s' : unitInterval) :
    withHeight f (mkBase n) s' = mkBase n := by dsimp only [withHeight]; rw [toJoin_mkBase]

private lemma withHeight_mkTop (f : C(M, N)) (m : M) (s' : unitInterval) :
    withHeight f (mkTop m) s' = mkPair m s' := by dsimp only [withHeight]; rw [toJoin_mkTop]

private lemma withHeight_mkCyl (f : C(M, N)) (m : M) (s : Set.Ioc (0 : ℝ) 1)
    (s' : unitInterval) : withHeight f (mkCyl m s) s' = mkPair m s' := by
  by_cases hs : s.val = 1
  · rw [mkCyl_of_eq_one m hs, withHeight_mkTop]
  · dsimp only [withHeight]; rw [toJoin_mkCyl_of_lt (lt_of_le_of_ne (mem_Ioc.mp s.property).2 hs)]

private lemma withHeight_mkPair_of_zero_imp (f : C(M, N)) (m : M) {s s' : unitInterval}
    (h0 : s = 0 → s' = 0) : withHeight f (mkPair m s) s' = mkPair m s' := by
  by_cases hs : (s : ℝ) = 0
  · have hs0 : s = 0 := Subtype.ext hs; rw [hs0, h0 hs0, mkPair_zero, withHeight_mkBase]
  · rw [mkPair_of_pos m (lt_of_le_of_ne s.property.1 (Ne.symm hs)), withHeight_mkCyl]

private lemma withHeight_height_self (f : C(M, N)) (x : MetrizableCylinder f) :
    withHeight f x x.height = x := by
  induction x using ind with
  | cyl m s =>
    have hpos : 0 < ((mkCyl (f := f) m s).height : ℝ) := by
      rw [height_mkCyl]; exact (mem_Ioc.mp s.property).1
    rw [withHeight_mkCyl, mkPair_of_pos m hpos]; congr 1; ext; exact height_mkCyl m s
  | base n => exact withHeight_mkBase f n _

private lemma height_withHeight (f : C(M, N)) {x : MetrizableCylinder f} {s' : unitInterval}
    (h0 : x.height = 0 → s' = 0) : (withHeight f x s').height = s' := by
  induction x using ind with
  | cyl m s => rw [withHeight_mkCyl, height_mkPair]
  | base n => rw [withHeight_mkBase, height_mkBase, h0 (height_mkBase n)]

private lemma leftProj_withHeight_of_pos (f : C(M, N)) (m₀ : M) {x : MetrizableCylinder f}
    {s' : unitInterval} (hx : x ∉ Set.range (mkBase (f := f))) (hs' : 0 < (s' : ℝ)) :
    (withHeight f x s').toJoin.leftProj m₀ = x.toJoin.leftProj m₀ := by
  obtain ⟨m, s, rfl⟩ := exists_mkCyl_of_notMem_range_mkBase hx
  rw [withHeight_mkCyl, mkPair_of_pos m hs', leftProj_mkCyl, leftProj_mkCyl]

section MetrizableBaseDeformation
variable [MetrizableSpace M] [MetrizableSpace N]

private lemma withHeight_zero (f : C(M, N)) (x : MetrizableCylinder f) :
    withHeight f x 0 = mkBase (proj f x) := by
  induction x using ind with
  | cyl m s => rw [withHeight_mkCyl, mkPair_zero, proj_mkCyl]
  | base n => rw [withHeight_mkBase, proj_mkBase]

private lemma proj_withHeight (f : C(M, N)) (x : MetrizableCylinder f) (s' : unitInterval) :
    proj f (withHeight f x s') = proj f x := by
  induction x using ind with
  | cyl m s => rw [withHeight_mkCyl, proj_mkPair, proj_mkCyl]
  | base n => rw [withHeight_mkBase]

private lemma continuous_withHeight {Z : Type w} [TopologicalSpace Z] [SequentialSpace Z]
    (f : C(M, N)) {g : Z → MetrizableCylinder f} {φ : Z → unitInterval}
    (hg : Continuous g) (hφ : Continuous φ) (hzero : ∀ z, (g z).height = 0 → φ z = 0) :
    Continuous (fun z ↦ withHeight f (g z) (φ z)) := by
  refine SeqContinuous.continuous fun u z huz ↦ ?_
  have hgu : Tendsto (fun k ↦ g (u k)) atTop (𝓝 (g z)) := hg.continuousAt.tendsto.comp huz
  have hφu : Tendsto (fun k ↦ (φ (u k) : ℝ)) atTop (𝓝 (φ z : ℝ)) :=
    (continuous_subtypeVal.comp hφ).continuousAt.tendsto.comp huz
  have hht : Tendsto (fun k ↦ ((withHeight f (g (u k)) (φ (u k))).height : ℝ)) atTop
      (𝓝 (φ z : ℝ)) :=
    hφu.congr fun k ↦ (congrArg Subtype.val (height_withHeight f (hzero (u k)))).symm
  by_cases hz0 : (φ z : ℝ) = 0
  · have hz0' : φ z = 0 := Subtype.ext hz0
    rw [hz0', withHeight_zero]; rw [hz0] at hht
    refine tendsto_mkBase_iff_seq.mpr ⟨hht, ?_⟩
    exact ((proj f).continuous.continuousAt.tendsto.comp hgu).congr fun k ↦
      (proj_withHeight f (g (u k)) (φ (u k))).symm
  · have hφpos : 0 < (φ z : ℝ) := lt_of_le_of_ne (φ z).property.1 (Ne.symm hz0)
    have hgz_not_base : g z ∉ Set.range (mkBase (f := f)) := by
      rw [← height_eq_zero_iff]; exact fun hh ↦ hz0 (congrArg Subtype.val (hzero z hh))
    obtain ⟨m, s, hgz⟩ := exists_mkCyl_of_notMem_range_mkBase hgz_not_base
    rw [hgz] at hgu ⊢
    have hleft_g : Tendsto (fun k ↦ (g (u k)).toJoin.leftProj m) atTop (𝓝 m) := by
      by_cases hs1 : s.val = 1
      · rw [mkCyl_of_eq_one m hs1] at hgu; exact (tendsto_mkTop_iff_seq.mp hgu).2
      · exact ((tendsto_mkCyl_iff_seq (lt_of_le_of_ne (mem_Ioc.mp s.property).2 hs1)).mp hgu).2
    have hev_pos : ∀ᶠ k in atTop, 0 < (φ (u k) : ℝ) := hφu (Ioi_mem_nhds hφpos)
    have hleft : Tendsto (fun k ↦ (withHeight f (g (u k)) (φ (u k))).toJoin.leftProj m)
        atTop (𝓝 m) := by
      refine hleft_g.congr' (hev_pos.mono fun k hk ↦ ?_)
      have hnot_base : g (u k) ∉ Set.range (mkBase (f := f)) := by
        rw [← height_eq_zero_iff]; exact fun hh ↦ hk.ne' (congrArg Subtype.val (hzero (u k) hh))
      exact (leftProj_withHeight_of_pos f m hnot_base hk).symm
    rw [withHeight_mkCyl, mkPair_of_pos m hφpos]
    by_cases hφ1 : (φ z : ℝ) = 1
    · rw [mkCyl_of_eq_one m hφ1]; rw [hφ1] at hht; exact tendsto_mkTop_iff_seq.mpr ⟨hht, hleft⟩
    · exact (tendsto_mkCyl_iff_seq (lt_of_le_of_ne (φ z).property.2 hφ1)).mpr ⟨hht, hleft⟩

/-- Strong deformation retraction of `MetrizableCylinder f` onto `Set.range mkBase`, scaling the
height coordinate by `σ t` while fixing `mkBase n` for all `t ∈ [0, 1]`. -/
def deformation (f : C(M, N)) :
    C(MetrizableCylinder f × unitInterval, MetrizableCylinder f) where
  toFun p := withHeight f p.1 (σ p.2 * p.1.height)
  continuous_toFun :=
    continuous_withHeight f continuous_fst
      ((continuous_symm.comp continuous_snd).mul (continuous_height.comp continuous_fst))
      fun _ hp ↦ by simp [hp]

/-- Definitional characterization of `deformation` via case splitting on `toJoin`. -/
theorem deformation_def (f : C(M, N)) :
    ⇑(deformation f) = fun p : MetrizableCylinder f × unitInterval ↦
      match p.1.toJoin with
      | MetrizableJoin.left m => mkPair (f := f) m (σ p.2 * p.1.height)
      | MetrizableJoin.mid m _ _ => mkPair (f := f) m (σ p.2 * p.1.height)
      | MetrizableJoin.right n => mkBase (f := f) n := by rfl

/-- At `t = 0`, `deformation f` is the identity on `MetrizableCylinder f`. -/
@[simp] theorem deformation_zero (f : C(M, N)) (x : MetrizableCylinder f) :
    deformation f (x, 0) = x := by
  change withHeight f x (σ 0 * x.height) = x
  rw [symm_zero, one_mul]; exact withHeight_height_self f x

/-- At `t = 1`, `deformation f` collapses every point `x` to `mkBase (proj f x)`. -/
@[simp] theorem deformation_one (f : C(M, N)) (x : MetrizableCylinder f) :
    deformation f (x, 1) = mkBase (proj f x) := by
  change withHeight f x (σ 1 * x.height) = mkBase (proj f x)
  rw [symm_one, zero_mul]; exact withHeight_zero f x

/-- `deformation f` fixes every base point `mkBase n` at all times `t`. -/
@[simp] theorem deformation_mkBase (f : C(M, N)) (n : N) (t : unitInterval) :
    deformation f (mkBase n, t) = mkBase n := withHeight_mkBase f n _

/-- Action of `deformation f` on a pair point `mkPair m s`. -/
@[simp] theorem deformation_mkPair (f : C(M, N)) (m : M) (s t : unitInterval) :
    deformation f (mkPair m s, t) = mkPair m (σ t * s) := by
  change withHeight f (mkPair m s) (σ t * (mkPair m s).height) = mkPair m (σ t * s)
  rw [height_mkPair]; exact withHeight_mkPair_of_zero_imp f m fun hs ↦ by rw [hs, mul_zero]

/-- Action of `deformation f` on a half-open cylinder point `mkCyl m s`. -/
@[simp] theorem deformation_mkCyl (f : C(M, N)) (m : M) (s : Set.Ioc (0 : ℝ) 1)
    (t : unitInterval) :
    deformation f (mkCyl m s, t) =
      mkPair m (σ t * ⟨s.val, (mem_Ioc.mp s.property).1.le, (mem_Ioc.mp s.property).2⟩) := by
  have hs_pos : 0 < ((⟨s.val, (mem_Ioc.mp s.property).1.le,
      (mem_Ioc.mp s.property).2⟩ : unitInterval) : ℝ) :=
    (mem_Ioc.mp s.property).1
  rw [← mkPair_of_pos m hs_pos, deformation_mkPair]

/-- Action of `deformation f` on a top-face point `mkTop m`. -/
@[simp] theorem deformation_mkTop (f : C(M, N)) (m : M) (t : unitInterval) :
    deformation f (mkTop m, t) = mkPair m (σ t) := by
  rw [← mkPair_one m, deformation_mkPair, mul_one]

/-- Height coordinate along `deformation f`. -/
@[simp] theorem height_deformation (f : C(M, N)) (x : MetrizableCylinder f) (t : unitInterval) :
    (deformation f (x, t)).height = σ t * x.height :=
  height_withHeight f fun hx ↦ by rw [hx, mul_zero]

/-- `deformation f` preserves fibers of the base projection `proj f`. -/
@[simp] theorem proj_deformation (f : C(M, N)) (x : MetrizableCylinder f) (t : unitInterval) :
    proj f (deformation f (x, t)) = proj f x := proj_withHeight f x _

/-- Canonical homotopy equivalence between `MetrizableCylinder f` and `N` with forward map
`proj f` and inverse map `mkBase`. -/
def homotopyEquiv (f : C(M, N)) : ContinuousMap.HomotopyEquiv (MetrizableCylinder f) N where
  toFun := proj f
  invFun := ⟨mkBase (f := f), continuous_mkBase⟩
  left_inv :=
    ⟨{ toFun := fun p ↦ deformation f (p.2, σ p.1)
       continuous_toFun := (deformation f).continuous.comp
         (continuous_snd.prodMk (continuous_symm.comp continuous_fst))
       map_zero_left := fun x ↦ by dsimp only; rw [symm_zero, deformation_one]; rfl
       map_one_left := fun x ↦ by dsimp only; rw [symm_one, deformation_zero]; rfl }⟩
  right_inv := by
    have hcomp : (proj f).comp ⟨mkBase (f := f), continuous_mkBase⟩ = ContinuousMap.id N :=
      ContinuousMap.ext proj_mkBase
    rw [hcomp]

/-- Forward continuous map of `homotopyEquiv f` is `proj f`. -/
@[simp] theorem homotopyEquiv_toFun (f : C(M, N)) : (homotopyEquiv f).toFun = proj f := by rfl

/-- Inverse continuous map of `homotopyEquiv f` is `mkBase`. -/
@[simp] theorem homotopyEquiv_invFun (f : C(M, N)) :
    (homotopyEquiv f).invFun = ⟨mkBase (f := f), continuous_mkBase⟩ := by rfl

/-- The base space `N` is a topological retract of `MetrizableCylinder f`. -/
theorem isRetract_base (f : C(M, N)) : IsRetract N (MetrizableCylinder f) :=
  ⟨⟨mkBase (f := f), continuous_mkBase⟩, proj f, ContinuousMap.ext proj_mkBase⟩

/-- The embedded base `Set.range mkBase` is a subset retract of `MetrizableCylinder f`. -/
theorem isSubsetRetract_range_mkBase (f : C(M, N)) :
    IsSubsetRetract (Set.range (mkBase (f := f))) :=
  isSubsetRetract_range_of_comp_eq_id (i := ⟨mkBase (f := f), continuous_mkBase⟩) (r := proj f)
    (ContinuousMap.ext proj_mkBase)

/-- When the base space `N` is path-connected, `MetrizableCylinder f` is path-connected. -/
instance instPathConnectedSpace [PathConnectedSpace N] {f : C(M, N)} :
    PathConnectedSpace (MetrizableCylinder f) := by
  obtain ⟨n₀⟩ := (inferInstance : Nonempty N)
  refine ⟨⟨mkBase n₀⟩, fun {x y} ↦ ?_⟩
  let seg (z : MetrizableCylinder f) : Path z (mkBase (proj f z)) :=
    { toFun := fun t ↦ deformation f (z, t)
      continuous_toFun := (deformation f).continuous.comp (continuous_const.prodMk continuous_id)
      source' := deformation_zero f z
      target' := deformation_one f z }
  have h1 : Joined x (mkBase (proj f x)) := ⟨seg x⟩
  exact (h1.trans ((PathConnectedSpace.joined (proj f x) (proj f y)).map continuous_mkBase)).trans
    ⟨(seg y).symm⟩

/-- When the base space `N` is connected, `MetrizableCylinder f` is connected. -/
instance instConnectedSpace [ConnectedSpace N] {f : C(M, N)} :
    ConnectedSpace (MetrizableCylinder f) := by
  obtain ⟨n₀⟩ := (inferInstance : Nonempty N)
  have hpre : PreconnectedSpace (MetrizableCylinder f) := ⟨by
    let S : MetrizableCylinder f → Set (MetrizableCylinder f) :=
      fun x ↦ Set.range (mkBase (f := f)) ∪ Set.range (fun t ↦ deformation f (x, t))
    have huniv : (univ : Set (MetrizableCylinder f)) = ⋃₀ Set.range S := by
      ext x; exact ⟨fun _ ↦ ⟨S x, ⟨x, rfl⟩, Or.inr ⟨0, deformation_zero f x⟩⟩, fun _ ↦ trivial⟩
    rw [huniv]
    refine isPreconnected_sUnion (mkBase n₀) (Set.range S)
      (by rintro _ ⟨x, rfl⟩; exact Or.inl ⟨n₀, rfl⟩) ?_
    rintro _ ⟨x, rfl⟩
    exact IsPreconnected.union (mkBase (proj f x)) ⟨proj f x, rfl⟩ ⟨1, deformation_one f x⟩
      (isPreconnected_range continuous_mkBase)
      (isPreconnected_range
        ((deformation f).continuous.comp (continuous_const.prodMk continuous_id)))⟩
  exact @ConnectedSpace.mk _ _ hpre ⟨mkBase n₀⟩

end MetrizableBaseDeformation
end BaseDeformation
end MetrizableCylinder

/-! ### 2. Unit-Square Corner Strong Deformation Retraction -/

section UnitSquareCorner

private lemma div_mem_unitInterval_of_two_add_le {s t : unitInterval}
    (h : 2 * (s : ℝ) + (t : ℝ) ≤ 2) : 2 * (s : ℝ) / (2 - (t : ℝ)) ∈ unitInterval := by
  have hden : 0 < 2 - (t : ℝ) := by linarith [t.property.2]
  exact ⟨div_nonneg (by linarith [s.property.1]) hden.le, (div_le_one hden).mpr (by linarith)⟩

private lemma div_mem_unitInterval_of_two_lt_two_add {s t : unitInterval}
    (h : ¬ (2 * (s : ℝ) + (t : ℝ) ≤ 2)) :
    (2 * (s : ℝ) + (t : ℝ) - 2) / (s : ℝ) ∈ unitInterval := by
  have hs_pos : 0 < (s : ℝ) := by linarith [t.property.2]
  exact ⟨div_nonneg (by linarith) hs_pos.le,
    (div_le_one hs_pos).mpr (by linarith [s.property.2, t.property.2])⟩

/-- Explicit radial retraction of `unitInterval × unitInterval` from `(0, 2)` onto
`{q | q.1 = 1 ∨ q.2 = 0}`. -/
def unitSquareCornerRetraction :
    C(unitInterval × unitInterval, unitInterval × unitInterval) where
  toFun p :=
    if h : 2 * (p.1 : ℝ) + (p.2 : ℝ) ≤ 2 then
      (⟨2 * (p.1 : ℝ) / (2 - (p.2 : ℝ)), div_mem_unitInterval_of_two_add_le h⟩, 0)
    else
      (1, ⟨(2 * (p.1 : ℝ) + (p.2 : ℝ) - 2) / (p.1 : ℝ),
        div_mem_unitInterval_of_two_lt_two_add h⟩)
  continuous_toFun := by
    let fstReal : unitInterval × unitInterval → ℝ :=
      fun p ↦ min (2 * (p.1 : ℝ) / (2 - (p.2 : ℝ))) 1
    let sndReal : unitInterval × unitInterval → ℝ :=
      fun p ↦ max 0 ((2 * (p.1 : ℝ) + (p.2 : ℝ) - 2) / max (p.1 : ℝ) (1 / 2))
    have hfst_cont : Continuous fstReal :=
      Continuous.min
        (Continuous.div (continuous_const.mul (continuous_subtypeVal.comp continuous_fst))
          (continuous_const.sub (continuous_subtypeVal.comp continuous_snd))
          fun p ↦ by linarith [p.2.property.2])
        continuous_const
    have hsnd_cont : Continuous sndReal :=
      Continuous.max continuous_const
        (Continuous.div
          (((continuous_const.mul (continuous_subtypeVal.comp continuous_fst)).add
            (continuous_subtypeVal.comp continuous_snd)).sub continuous_const)
          ((continuous_subtypeVal.comp continuous_fst).max continuous_const) fun p ↦
            (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)).ne')
    rw [continuous_prodMk]
    refine ⟨continuous_induced_rng.mpr (hfst_cont.congr fun p ↦ ?_),
      continuous_induced_rng.mpr (hsnd_cont.congr fun p ↦ ?_)⟩
    · dsimp only [Function.comp_apply, fstReal]
      have hden : 0 < 2 - (p.2 : ℝ) := by linarith [p.2.property.2]
      split_ifs with h
      · exact min_eq_left ((div_le_one hden).mpr (by linarith))
      · exact min_eq_right ((one_le_div hden).mpr (by linarith))
    · dsimp only [Function.comp_apply, sndReal]
      split_ifs with h
      · have hmax : 0 < max (p.1 : ℝ) (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
        simpa using max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hmax.le)
      · have hp1 : (1 / 2 : ℝ) ≤ (p.1 : ℝ) := by linarith [p.2.property.2]
        have hp_pos : 0 < (p.1 : ℝ) := by linarith
        rw [max_eq_left hp1]; exact max_eq_right (div_nonneg (by linarith) hp_pos.le)

/-- Definitional unfolding of `unitSquareCornerRetraction`. -/
theorem unitSquareCornerRetraction_def :
    ⇑unitSquareCornerRetraction = fun p : unitInterval × unitInterval ↦
      if h : 2 * (p.1 : ℝ) + (p.2 : ℝ) ≤ 2 then
        (⟨2 * (p.1 : ℝ) / (2 - (p.2 : ℝ)),
          ⟨div_nonneg (by linarith [p.1.property.1]) (by linarith [p.2.property.2]),
            (div_le_one (by linarith [p.2.property.2])).mpr (by linarith)⟩⟩, 0)
      else
        (1, ⟨(2 * (p.1 : ℝ) + (p.2 : ℝ) - 2) / (p.1 : ℝ),
          ⟨div_nonneg (by linarith) (by linarith [p.2.property.2]),
            (div_le_one (by linarith [p.2.property.2])).mpr
                (by linarith [p.1.property.2, p.2.property.2])⟩⟩) := by
  rfl

/-- Every value of `unitSquareCornerRetraction` lies in `{q | q.1 = 1 ∨ q.2 = 0}`. -/
theorem unitSquareCornerRetraction_mem (p : unitInterval × unitInterval) :
    unitSquareCornerRetraction p ∈ {q : unitInterval × unitInterval | q.1 = 1 ∨ q.2 = 0} := by
  change (unitSquareCornerRetraction p).1 = 1 ∨ (unitSquareCornerRetraction p).2 = 0
  rw [unitSquareCornerRetraction_def]; dsimp only
  split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- `unitSquareCornerRetraction` fixes `{q | q.1 = 1 ∨ q.2 = 0}` pointwise. -/
theorem unitSquareCornerRetraction_eq_self_of_mem {p : unitInterval × unitInterval}
    (hp : p.1 = 1 ∨ p.2 = 0) : unitSquareCornerRetraction p = p := by
  rcases p with ⟨s, t⟩; rw [unitSquareCornerRetraction_def]; dsimp only at hp ⊢
  rcases hp with rfl | rfl
  · split_ifs with h
    · have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
      have ht0 : (t : ℝ) = 0 := by linarith [t.property.1, h1]
      ext <;> dsimp <;> rw [ht0]; norm_num
    · ext <;> dsimp; ring
  · have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
    rw [dite_eq_left (by linarith [s.property.2, h0])]; ext <;> dsimp; ring

/-- On the left edge `{0} × [0, 1]`, `unitSquareCornerRetraction` collapses to `(0, 0)`. -/
@[simp] theorem unitSquareCornerRetraction_zero_left (t : unitInterval) :
    unitSquareCornerRetraction (0, t) = (0, 0) := by
  rw [unitSquareCornerRetraction_def]; dsimp only
  have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
  rw [dite_eq_left (by linarith [t.property.2, h0])]; ext <;> simp

/-- `unitSquareCornerRetraction` does not decrease the first coordinate. -/
theorem le_unitSquareCornerRetraction_fst (s t : unitInterval) :
    s ≤ (unitSquareCornerRetraction (s, t)).1 := by
  rw [unitSquareCornerRetraction_def]; dsimp only; split_ifs with h
  · change (s : ℝ) ≤ 2 * (s : ℝ) / (2 - (t : ℝ))
    rw [le_div_iff₀ (by linarith [t.property.2])]; nlinarith [s.property.1, t.property.1]
  · exact s.property.2

private lemma interp_mem_unitInterval (a b u : unitInterval) :
    (1 - (u : ℝ)) * (a : ℝ) + (u : ℝ) * (b : ℝ) ∈ unitInterval :=
  ⟨add_nonneg (mul_nonneg (one_sub_nonneg u) a.property.1) (mul_nonneg u.property.1 b.property.1),
    by nlinarith [u.property.1, u.property.2, a.property.2, b.property.2]⟩

/-- Strong deformation retraction of `unitInterval × unitInterval` onto
`{q | q.1 = 1 ∨ q.2 = 0}` obtained by linear interpolation along radial rays from `(0, 2)`. -/
def unitSquareCornerDeformation :
    C((unitInterval × unitInterval) × unitInterval, unitInterval × unitInterval) where
  toFun p :=
    (⟨(1 - (p.2 : ℝ)) * (p.1.1 : ℝ) + (p.2 : ℝ) * ((unitSquareCornerRetraction p.1).1 : ℝ),
        interp_mem_unitInterval p.1.1 (unitSquareCornerRetraction p.1).1 p.2⟩,
      ⟨(1 - (p.2 : ℝ)) * (p.1.2 : ℝ) + (p.2 : ℝ) * ((unitSquareCornerRetraction p.1).2 : ℝ),
        interp_mem_unitInterval p.1.2 (unitSquareCornerRetraction p.1).2 p.2⟩)
  continuous_toFun := by fun_prop

/-- Definitional unfolding of `unitSquareCornerDeformation` as linear interpolation toward
`unitSquareCornerRetraction`. -/
theorem unitSquareCornerDeformation_def :
    ⇑unitSquareCornerDeformation =
      fun p : (unitInterval × unitInterval) × unitInterval ↦
        (⟨(1 - (p.2 : ℝ)) * (p.1.1 : ℝ) +
            (p.2 : ℝ) * ((unitSquareCornerRetraction p.1).1 : ℝ),
            ⟨add_nonneg (mul_nonneg (one_sub_nonneg p.2) p.1.1.property.1)
              (mul_nonneg p.2.property.1 (unitSquareCornerRetraction p.1).1.property.1),
              by nlinarith [p.2.property.1, p.2.property.2, p.1.1.property.2,
                (unitSquareCornerRetraction p.1).1.property.2]⟩⟩,
          ⟨(1 - (p.2 : ℝ)) * (p.1.2 : ℝ) +
            (p.2 : ℝ) * ((unitSquareCornerRetraction p.1).2 : ℝ),
            ⟨add_nonneg (mul_nonneg (one_sub_nonneg p.2) p.1.2.property.1)
              (mul_nonneg p.2.property.1 (unitSquareCornerRetraction p.1).2.property.1),
              by nlinarith [p.2.property.1, p.2.property.2, p.1.2.property.2,
                (unitSquareCornerRetraction p.1).2.property.2]⟩⟩) := by rfl

private lemma coe_unitSquareCornerDeformation_fst (p : unitInterval × unitInterval)
    (u : unitInterval) :
    ((unitSquareCornerDeformation (p, u)).1 : ℝ) =
      (1 - (u : ℝ)) * (p.1 : ℝ) + (u : ℝ) * ((unitSquareCornerRetraction p).1 : ℝ) := by rfl

private lemma coe_unitSquareCornerDeformation_snd (p : unitInterval × unitInterval)
    (u : unitInterval) :
    ((unitSquareCornerDeformation (p, u)).2 : ℝ) =
      (1 - (u : ℝ)) * (p.2 : ℝ) + (u : ℝ) * ((unitSquareCornerRetraction p).2 : ℝ) := by rfl

/-- Explicit real-coordinate formula for `unitSquareCornerDeformation` when `2 * s + t ≤ 2`. -/
theorem coe_unitSquareCornerDeformation_of_le {s t u : unitInterval}
    (h : 2 * (s : ℝ) + (t : ℝ) ≤ 2) :
    (((unitSquareCornerDeformation ((s, t), u)).1 : ℝ),
        ((unitSquareCornerDeformation ((s, t), u)).2 : ℝ)) =
      ((1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (2 * (s : ℝ) / (2 - (t : ℝ))),
        (1 - (u : ℝ)) * (t : ℝ)) := by
  rw [coe_unitSquareCornerDeformation_fst, coe_unitSquareCornerDeformation_snd,
    unitSquareCornerRetraction_def]; dsimp only; rw [dite_eq_left h]; simp

/-- Explicit real-coordinate formula for `unitSquareCornerDeformation` when `2 ≤ 2 * s + t`. -/
theorem coe_unitSquareCornerDeformation_of_ge {s t u : unitInterval}
    (h : 2 ≤ 2 * (s : ℝ) + (t : ℝ)) :
    (((unitSquareCornerDeformation ((s, t), u)).1 : ℝ),
        ((unitSquareCornerDeformation ((s, t), u)).2 : ℝ)) =
      ((1 - (u : ℝ)) * (s : ℝ) + (u : ℝ),
        (1 - (u : ℝ)) * (t : ℝ) + (u : ℝ) * ((2 * (s : ℝ) + (t : ℝ) - 2) / (s : ℝ))) := by
  rw [coe_unitSquareCornerDeformation_fst, coe_unitSquareCornerDeformation_snd,
    unitSquareCornerRetraction_def]; dsimp only
  split_ifs with hle
  · have heq : 2 * (s : ℝ) + (t : ℝ) = 2 := le_antisymm hle h
    have hden : 2 - (t : ℝ) ≠ 0 := by linarith [t.property.2]
    have h1 : 2 * (s : ℝ) / (2 - (t : ℝ)) = 1 := (div_eq_iff hden).mpr (by linarith)
    have h2 : (2 * (s : ℝ) + (t : ℝ) - 2) / (s : ℝ) = 0 := by rw [heq, sub_self, zero_div]
    dsimp only; rw [h1, h2]; simp
  · simp

/-- At `u = 0`, `unitSquareCornerDeformation` is the identity on `unitInterval × unitInterval`. -/
@[simp] theorem unitSquareCornerDeformation_zero (p : unitInterval × unitInterval) :
    unitSquareCornerDeformation (p, 0) = p := by
  rcases p with ⟨s, t⟩
  ext <;> simp [coe_unitSquareCornerDeformation_fst, coe_unitSquareCornerDeformation_snd]

/-- At `u = 1`, `unitSquareCornerDeformation` agrees with `unitSquareCornerRetraction`. -/
@[simp] theorem unitSquareCornerDeformation_one (p : unitInterval × unitInterval) :
    unitSquareCornerDeformation (p, 1) = unitSquareCornerRetraction p := by
  ext <;> simp [coe_unitSquareCornerDeformation_fst, coe_unitSquareCornerDeformation_snd]

/-- At `u = 1`, `unitSquareCornerDeformation` lands in `{q | q.1 = 1 ∨ q.2 = 0}`. -/
theorem unitSquareCornerDeformation_one_mem (p : unitInterval × unitInterval) :
    unitSquareCornerDeformation (p, 1) ∈
      {q : unitInterval × unitInterval | q.1 = 1 ∨ q.2 = 0} := by
  rw [unitSquareCornerDeformation_one]; exact unitSquareCornerRetraction_mem p

/-- `unitSquareCornerDeformation` fixes the right edge `{1} × [0, 1]` for all `u`. -/
@[simp] theorem unitSquareCornerDeformation_one_left (t u : unitInterval) :
    unitSquareCornerDeformation ((1, t), u) = (1, t) := by
  have hr := unitSquareCornerRetraction_eq_self_of_mem (p := (1, t)) (Or.inl rfl)
  ext <;> simp [coe_unitSquareCornerDeformation_fst, coe_unitSquareCornerDeformation_snd, hr]
  ring

/-- `unitSquareCornerDeformation` fixes the bottom edge `[0, 1] × {0}` for all `u`. -/
@[simp] theorem unitSquareCornerDeformation_zero_right (s u : unitInterval) :
    unitSquareCornerDeformation ((s, 0), u) = (s, 0) := by
  have hr := unitSquareCornerRetraction_eq_self_of_mem (p := (s, 0)) (Or.inr rfl)
  ext <;> simp [coe_unitSquareCornerDeformation_fst, coe_unitSquareCornerDeformation_snd, hr]
  ring

/-- `unitSquareCornerDeformation` fixes every point of `{p | p.1 = 1 ∨ p.2 = 0}` at all times. -/
theorem unitSquareCornerDeformation_fixed {p : unitInterval × unitInterval}
    (hp : p.1 = 1 ∨ p.2 = 0) (u : unitInterval) :
    unitSquareCornerDeformation (p, u) = p := by
  rcases p with ⟨s, t⟩; rcases hp with rfl | rfl
  · exact unitSquareCornerDeformation_one_left t u
  · exact unitSquareCornerDeformation_zero_right s u

/-- Along `{0} × [0, 1]`, `unitSquareCornerDeformation` retracts linearly onto `(0, 0)`. -/
@[simp] theorem unitSquareCornerDeformation_zero_left (t u : unitInterval) :
    unitSquareCornerDeformation ((0, t), u) = (0, σ u * t) := by
  ext <;> simp [coe_unitSquareCornerDeformation_fst, coe_unitSquareCornerDeformation_snd,
    coe_symm_eq]

/-- `unitSquareCornerDeformation` never decreases the first coordinate. -/
theorem le_unitSquareCornerDeformation_fst (s t u : unitInterval) :
    s ≤ (unitSquareCornerDeformation ((s, t), u)).1 := by
  have hr : (s : ℝ) ≤ ((unitSquareCornerRetraction (s, t)).1 : ℝ) :=
    le_unitSquareCornerRetraction_fst s t
  change (s : ℝ) ≤ ((unitSquareCornerDeformation ((s, t), u)).1 : ℝ)
  rw [coe_unitSquareCornerDeformation_fst]; dsimp only; nlinarith [u.property.1]

/-- `(unitSquareCornerDeformation ((s, t), u)).1 = 0` holds if and only if `s = 0`. -/
@[simp] theorem unitSquareCornerDeformation_fst_eq_zero_iff (s t u : unitInterval) :
    (unitSquareCornerDeformation ((s, t), u)).1 = 0 ↔ s = 0 := by
  refine ⟨fun h ↦ le_antisymm ?_ s.property.1, fun hs ↦ by subst hs; simp⟩
  exact h ▸ le_unitSquareCornerDeformation_fst s t u

/-- `{q | q.1 = 1 ∨ q.2 = 0}` is a subset retract of `unitInterval × unitInterval`. -/
theorem isSubsetRetract_unitSquareCorner :
    IsSubsetRetract {q : unitInterval × unitInterval | q.1 = 1 ∨ q.2 = 0} :=
  ⟨⟨fun p ↦ ⟨unitSquareCornerRetraction p, unitSquareCornerRetraction_mem p⟩,
      unitSquareCornerRetraction.continuous.subtype_mk _⟩,
    fun ⟨_, hp⟩ ↦ Subtype.ext (unitSquareCornerRetraction_eq_self_of_mem hp)⟩

end UnitSquareCorner

/-! ### 3. Cylinder-Product Strong Deformation Retractions -/

namespace MetrizableCylinder
section ProdDeformations
variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  [MetrizableSpace M] [MetrizableSpace N]

/-- Strong deformation retraction of `MetrizableCylinder f × unitInterval` onto
`(Set.range mkTop ×ˢ Set.univ) ∪ (Set.univ ×ˢ {0})`. -/
def prodDeformationZero (f : C(M, N)) :
    C((MetrizableCylinder f × unitInterval) × unitInterval,
      MetrizableCylinder f × unitInterval) where
  toFun z :=
    let q := unitSquareCornerDeformation ((z.1.1.height, z.1.2), z.2)
    (withHeight f z.1.1 q.1, q.2)
  continuous_toFun := by
    have hq : Continuous fun z : (MetrizableCylinder f × unitInterval) × unitInterval ↦
        unitSquareCornerDeformation ((z.1.1.height, z.1.2), z.2) :=
      unitSquareCornerDeformation.continuous.comp
        (((continuous_height.comp (continuous_fst.comp continuous_fst)).prodMk
          (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
    refine (continuous_withHeight f (continuous_fst.comp continuous_fst)
      (continuous_fst.comp hq) fun z hz ↦ ?_).prodMk (continuous_snd.comp hq)
    exact (unitSquareCornerDeformation_fst_eq_zero_iff z.1.1.height z.1.2 z.2).mpr hz

/-- Definitional characterization of `prodDeformationZero` via `toJoin` and
`unitSquareCornerDeformation`. -/
theorem prodDeformationZero_def (f : C(M, N)) :
    ⇑(prodDeformationZero f) =
      fun z : (MetrizableCylinder f × unitInterval) × unitInterval ↦
        (match z.1.1.toJoin with
          | MetrizableJoin.left m =>
            mkPair (f := f) m (unitSquareCornerDeformation ((z.1.1.height, z.1.2), z.2)).1
          | MetrizableJoin.mid m _ _ =>
            mkPair (f := f) m (unitSquareCornerDeformation ((z.1.1.height, z.1.2), z.2)).1
          | MetrizableJoin.right n => mkBase (f := f) n,
          (unitSquareCornerDeformation ((z.1.1.height, z.1.2), z.2)).2) := by rfl

/-- Height of the first factor of `prodDeformationZero f`. -/
@[simp] theorem height_prodDeformationZero_fst (f : C(M, N))
    (p : MetrizableCylinder f × unitInterval) (u : unitInterval) :
    (prodDeformationZero f (p, u)).1.height =
      (unitSquareCornerDeformation ((p.1.height, p.2), u)).1 :=
  height_withHeight f fun hp ↦ (unitSquareCornerDeformation_fst_eq_zero_iff _ _ _).mpr hp

/-- Second coordinate of `prodDeformationZero f`. -/
@[simp] theorem prodDeformationZero_snd (f : C(M, N))
    (p : MetrizableCylinder f × unitInterval) (u : unitInterval) :
    (prodDeformationZero f (p, u)).2 =
      (unitSquareCornerDeformation ((p.1.height, p.2), u)).2 := by rfl

/-- Action of `prodDeformationZero f` on `(mkPair m s, t)`. -/
@[simp] theorem prodDeformationZero_mkPair (f : C(M, N)) (m : M) (s t u : unitInterval) :
    prodDeformationZero f ((mkPair m s, t), u) =
      (mkPair m (unitSquareCornerDeformation ((s, t), u)).1,
        (unitSquareCornerDeformation ((s, t), u)).2) := by
  refine Prod.ext ?_ (by simp)
  change withHeight f (mkPair m s)
    (unitSquareCornerDeformation (((mkPair m s).height, t), u)).1 = _
  rw [height_mkPair]
  exact withHeight_mkPair_of_zero_imp f m fun hs ↦
    (unitSquareCornerDeformation_fst_eq_zero_iff s t u).mpr hs

/-- Action of `prodDeformationZero f` on `(mkCyl m s, t)`. -/
@[simp] theorem prodDeformationZero_mkCyl (f : C(M, N)) (m : M) (s : Set.Ioc (0 : ℝ) 1)
    (t u : unitInterval) :
    prodDeformationZero f ((mkCyl m s, t), u) =
      (mkPair m (unitSquareCornerDeformation
          ((⟨s.val, (mem_Ioc.mp s.property).1.le, (mem_Ioc.mp s.property).2⟩, t), u)).1,
        (unitSquareCornerDeformation
          ((⟨s.val, (mem_Ioc.mp s.property).1.le, (mem_Ioc.mp s.property).2⟩, t), u)).2) := by
  have hs_pos : 0 < ((⟨s.val, (mem_Ioc.mp s.property).1.le,
      (mem_Ioc.mp s.property).2⟩ : unitInterval) : ℝ) :=
    (mem_Ioc.mp s.property).1
  rw [← mkPair_of_pos m hs_pos, prodDeformationZero_mkPair]

/-- At `u = 0`, `prodDeformationZero f` is the identity on the product. -/
@[simp] theorem prodDeformationZero_zero (f : C(M, N))
    (p : MetrizableCylinder f × unitInterval) : prodDeformationZero f (p, 0) = p := by
  rcases p with ⟨x, t⟩; refine Prod.ext ?_ (by simp)
  change withHeight f x (unitSquareCornerDeformation ((x.height, t), 0)).1 = x
  rw [unitSquareCornerDeformation_zero]; exact withHeight_height_self f x

/-- At `u = 1`, `prodDeformationZero f` lands in
`(Set.range mkTop ×ˢ Set.univ) ∪ (Set.univ ×ˢ {0})`. -/
theorem prodDeformationZero_one_mem (f : C(M, N)) (p : MetrizableCylinder f × unitInterval) :
    prodDeformationZero f (p, 1) ∈
      (Set.range (mkTop (f := f)) ×ˢ Set.univ) ∪ (Set.univ ×ˢ {(0 : unitInterval)}) := by
  rcases unitSquareCornerDeformation_one_mem (p.1.height, p.2) with h1 | h2
  · exact Or.inl ⟨(height_eq_one_iff _).mp ((height_prodDeformationZero_fst f p 1).trans h1),
      trivial⟩
  · exact Or.inr ⟨trivial, h2⟩

/-- `prodDeformationZero f` fixes `(mkTop m, t)` for all `t` and `u`. -/
@[simp] theorem prodDeformationZero_mkTop (f : C(M, N)) (m : M) (t u : unitInterval) :
    prodDeformationZero f ((mkTop m, t), u) = (mkTop m, t) := by
  rw [← mkPair_one m, prodDeformationZero_mkPair, unitSquareCornerDeformation_one_left,
    mkPair_one]

/-- `prodDeformationZero f` fixes `(x, 0)` for all `x` and `u`. -/
@[simp] theorem prodDeformationZero_zero_right (f : C(M, N)) (x : MetrizableCylinder f)
    (u : unitInterval) : prodDeformationZero f ((x, 0), u) = (x, 0) := by
  refine Prod.ext ?_ (by simp)
  change withHeight f x (unitSquareCornerDeformation ((x.height, 0), u)).1 = x
  rw [unitSquareCornerDeformation_zero_right]; exact withHeight_height_self f x

/-- `prodDeformationZero f` fixes the lower product corner pointwise. -/
theorem prodDeformationZero_fixed {f : C(M, N)} {p : MetrizableCylinder f × unitInterval}
    (hp : p ∈ (Set.range (mkTop (f := f)) ×ˢ Set.univ) ∪ (Set.univ ×ˢ {(0 : unitInterval)}))
    (u : unitInterval) : prodDeformationZero f (p, u) = p := by
  rcases p with ⟨x, t⟩; rcases hp with ⟨⟨m, rfl⟩, -⟩ | ⟨-, ht⟩
  · exact prodDeformationZero_mkTop f m t u
  · dsimp only at ht; rw [mem_singleton_iff.mp ht]; exact prodDeformationZero_zero_right f x u

/-- Along `Set.range mkBase × unitInterval`, `prodDeformationZero f` scales the second factor to
`0`. -/
@[simp] theorem prodDeformationZero_mkBase (f : C(M, N)) (n : N) (t u : unitInterval) :
    prodDeformationZero f ((mkBase n, t), u) = (mkBase n, σ u * t) :=
  Prod.ext (withHeight_mkBase f n _) (by simp)

/-- First-factor membership in `Set.range mkBase` is invariant under `prodDeformationZero f`. -/
theorem prodDeformationZero_fst_mem_range_mkBase_iff (f : C(M, N)) (x : MetrizableCylinder f)
    (t u : unitInterval) :
    (prodDeformationZero f ((x, t), u)).1 ∈ Set.range (mkBase (f := f)) ↔
      x ∈ Set.range (mkBase (f := f)) := by
  rw [← height_eq_zero_iff, ← height_eq_zero_iff, height_prodDeformationZero_fst,
    unitSquareCornerDeformation_fst_eq_zero_iff]

/-- `prodDeformationZero f` never decreases the height of the first coordinate. -/
theorem le_height_prodDeformationZero_fst (f : C(M, N))
    (p : MetrizableCylinder f × unitInterval) (u : unitInterval) :
    p.1.height ≤ (prodDeformationZero f (p, u)).1.height := by
  rw [height_prodDeformationZero_fst]; exact le_unitSquareCornerDeformation_fst p.1.height p.2 u

/-- `prodDeformationZero f` preserves `proj f` on the first coordinate. -/
@[simp] theorem proj_prodDeformationZero_fst (f : C(M, N))
    (p : MetrizableCylinder f × unitInterval) (u : unitInterval) :
    proj f (prodDeformationZero f (p, u)).1 = proj f p.1 := proj_withHeight f p.1 _

/-- `(Set.range mkTop ×ˢ Set.univ) ∪ (Set.univ ×ˢ {0})` is a subset retract of the product. -/
theorem isSubsetRetract_top_union_zero (f : C(M, N)) :
    IsSubsetRetract
      ((Set.range (mkTop (f := f)) ×ˢ (Set.univ : Set unitInterval)) ∪
        (Set.univ ×ˢ {(0 : unitInterval)})) :=
  ⟨⟨fun p ↦ ⟨prodDeformationZero f (p, 1), prodDeformationZero_one_mem f p⟩,
      ((prodDeformationZero f).continuous.comp
        (continuous_id.prodMk continuous_const)).subtype_mk _⟩,
    fun ⟨_, hp⟩ ↦ Subtype.ext (prodDeformationZero_fixed hp 1)⟩

/-- Strong deformation retraction of `MetrizableCylinder f × unitInterval` onto
`(Set.range mkTop ×ˢ Set.univ) ∪ (Set.univ ×ˢ {1})`, conjugating the second factor by `σ`. -/
def prodDeformationOne (f : C(M, N)) :
    C((MetrizableCylinder f × unitInterval) × unitInterval,
      MetrizableCylinder f × unitInterval) :=
  let conj : C(MetrizableCylinder f × unitInterval, MetrizableCylinder f × unitInterval) :=
    (ContinuousMap.id (MetrizableCylinder f)).prodMap symmHomeomorph.toContinuousMap
  conj.comp ((prodDeformationZero f).comp (conj.prodMap (ContinuousMap.id unitInterval)))

/-- Definitional characterization of `prodDeformationOne` via conjugation by `symmHomeomorph`. -/
theorem prodDeformationOne_def (f : C(M, N)) :
    prodDeformationOne f =
      ((ContinuousMap.id (MetrizableCylinder f)).prodMap symmHomeomorph.toContinuousMap).comp
        ((prodDeformationZero f).comp
          (((ContinuousMap.id (MetrizableCylinder f)).prodMap
            symmHomeomorph.toContinuousMap).prodMap
            (ContinuousMap.id unitInterval))) := by rfl

/-- Pointwise formula for `prodDeformationOne f` in terms of `prodDeformationZero f` and `σ`. -/
theorem prodDeformationOne_apply (f : C(M, N)) (p : MetrizableCylinder f × unitInterval)
    (u : unitInterval) :
    prodDeformationOne f (p, u) =
      ((prodDeformationZero f ((p.1, σ p.2), u)).1,
        σ (prodDeformationZero f ((p.1, σ p.2), u)).2) := by rfl

/-- Height of the first factor of `prodDeformationOne f`. -/
@[simp] theorem height_prodDeformationOne_fst (f : C(M, N))
    (p : MetrizableCylinder f × unitInterval) (u : unitInterval) :
    (prodDeformationOne f (p, u)).1.height =
      (unitSquareCornerDeformation ((p.1.height, σ p.2), u)).1 := by
  rw [prodDeformationOne_apply, height_prodDeformationZero_fst]

/-- Second coordinate of `prodDeformationOne f`. -/
@[simp] theorem prodDeformationOne_snd (f : C(M, N))
    (p : MetrizableCylinder f × unitInterval) (u : unitInterval) :
    (prodDeformationOne f (p, u)).2 =
      σ (unitSquareCornerDeformation ((p.1.height, σ p.2), u)).2 := by
  rw [prodDeformationOne_apply, prodDeformationZero_snd]

/-- Action of `prodDeformationOne f` on `(mkPair m s, t)`. -/
@[simp] theorem prodDeformationOne_mkPair (f : C(M, N)) (m : M) (s t u : unitInterval) :
    prodDeformationOne f ((mkPair m s, t), u) =
      (mkPair m (unitSquareCornerDeformation ((s, σ t), u)).1,
        σ (unitSquareCornerDeformation ((s, σ t), u)).2) := by
  rw [prodDeformationOne_apply, prodDeformationZero_mkPair]

/-- Action of `prodDeformationOne f` on `(mkCyl m s, t)`. -/
@[simp] theorem prodDeformationOne_mkCyl (f : C(M, N)) (m : M) (s : Set.Ioc (0 : ℝ) 1)
    (t u : unitInterval) :
    prodDeformationOne f ((mkCyl m s, t), u) =
      (mkPair m (unitSquareCornerDeformation
          ((⟨s.val, (mem_Ioc.mp s.property).1.le, (mem_Ioc.mp s.property).2⟩, σ t), u)).1,
        σ (unitSquareCornerDeformation
          ((⟨s.val, (mem_Ioc.mp s.property).1.le, (mem_Ioc.mp s.property).2⟩, σ t), u)).2) := by
  rw [prodDeformationOne_apply, prodDeformationZero_mkCyl]

/-- At `u = 0`, `prodDeformationOne f` is the identity on the product. -/
@[simp] theorem prodDeformationOne_zero (f : C(M, N))
    (p : MetrizableCylinder f × unitInterval) : prodDeformationOne f (p, 0) = p := by
  rcases p with ⟨x, t⟩; rw [prodDeformationOne_apply, prodDeformationZero_zero, symm_symm]

/-- At `u = 1`, `prodDeformationOne f` lands in
`(Set.range mkTop ×ˢ Set.univ) ∪ (Set.univ ×ˢ {1})`. -/
theorem prodDeformationOne_one_mem (f : C(M, N)) (p : MetrizableCylinder f × unitInterval) :
    prodDeformationOne f (p, 1) ∈
      (Set.range (mkTop (f := f)) ×ˢ Set.univ) ∪ (Set.univ ×ˢ {(1 : unitInterval)}) := by
  rw [prodDeformationOne_apply]
  rcases prodDeformationZero_one_mem f (p.1, σ p.2) with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact Or.inl ⟨h1, trivial⟩
  · rw [mem_singleton_iff.mp h2, symm_zero]; exact Or.inr ⟨trivial, rfl⟩

/-- `prodDeformationOne f` fixes `(mkTop m, t)` for all `t` and `u`. -/
@[simp] theorem prodDeformationOne_mkTop (f : C(M, N)) (m : M) (t u : unitInterval) :
    prodDeformationOne f ((mkTop m, t), u) = (mkTop m, t) := by
  rw [prodDeformationOne_apply, prodDeformationZero_mkTop, symm_symm]

/-- `prodDeformationOne f` fixes `(x, 1)` for all `x` and `u`. -/
@[simp] theorem prodDeformationOne_one_right (f : C(M, N)) (x : MetrizableCylinder f)
    (u : unitInterval) : prodDeformationOne f ((x, 1), u) = (x, 1) := by
  rw [prodDeformationOne_apply, symm_one, prodDeformationZero_zero_right, symm_zero]

/-- `prodDeformationOne f` fixes the upper product corner pointwise. -/
theorem prodDeformationOne_fixed {f : C(M, N)} {p : MetrizableCylinder f × unitInterval}
    (hp : p ∈ (Set.range (mkTop (f := f)) ×ˢ Set.univ) ∪ (Set.univ ×ˢ {(1 : unitInterval)}))
    (u : unitInterval) : prodDeformationOne f (p, u) = p := by
  rcases p with ⟨x, t⟩; rcases hp with ⟨⟨m, rfl⟩, -⟩ | ⟨-, ht⟩
  · exact prodDeformationOne_mkTop f m t u
  · dsimp only at ht; rw [mem_singleton_iff.mp ht]; exact prodDeformationOne_one_right f x u

/-- Along `Set.range mkBase × unitInterval`, `prodDeformationOne f` slides the second factor to
`1`. -/
@[simp] theorem prodDeformationOne_mkBase (f : C(M, N)) (n : N) (t u : unitInterval) :
    prodDeformationOne f ((mkBase n, t), u) = (mkBase n, σ (σ u * σ t)) := by
  rw [prodDeformationOne_apply, prodDeformationZero_mkBase]

/-- First-factor membership in `Set.range mkBase` is invariant under `prodDeformationOne f`. -/
theorem prodDeformationOne_fst_mem_range_mkBase_iff (f : C(M, N)) (x : MetrizableCylinder f)
    (t u : unitInterval) :
    (prodDeformationOne f ((x, t), u)).1 ∈ Set.range (mkBase (f := f)) ↔
      x ∈ Set.range (mkBase (f := f)) := by
  rw [prodDeformationOne_apply]; exact prodDeformationZero_fst_mem_range_mkBase_iff f x (σ t) u

/-- `prodDeformationOne f` never decreases the height of the first coordinate. -/
theorem le_height_prodDeformationOne_fst (f : C(M, N))
    (p : MetrizableCylinder f × unitInterval) (u : unitInterval) :
    p.1.height ≤ (prodDeformationOne f (p, u)).1.height := by
  rw [height_prodDeformationOne_fst]
  exact le_unitSquareCornerDeformation_fst p.1.height (σ p.2) u

/-- `prodDeformationOne f` preserves `proj f` on the first coordinate. -/
@[simp] theorem proj_prodDeformationOne_fst (f : C(M, N))
    (p : MetrizableCylinder f × unitInterval) (u : unitInterval) :
    proj f (prodDeformationOne f (p, u)).1 = proj f p.1 := by
  rw [prodDeformationOne_apply, proj_prodDeformationZero_fst]

/-- `(Set.range mkTop ×ˢ Set.univ) ∪ (Set.univ ×ˢ {1})` is a subset retract of the product. -/
theorem isSubsetRetract_top_union_one (f : C(M, N)) :
    IsSubsetRetract
      ((Set.range (mkTop (f := f)) ×ˢ (Set.univ : Set unitInterval)) ∪
        (Set.univ ×ˢ {(1 : unitInterval)})) :=
  ⟨⟨fun p ↦ ⟨prodDeformationOne f (p, 1), prodDeformationOne_one_mem f p⟩,
      ((prodDeformationOne f).continuous.comp
        (continuous_id.prodMk continuous_const)).subtype_mk _⟩,
    fun ⟨_, hp⟩ ↦ Subtype.ext (prodDeformationOne_fixed hp 1)⟩

end ProdDeformations
end MetrizableCylinder

/-! ### 4. Concrete Benchmarks and Non-Vacuity Witnesses -/

section Witnesses

/-- Constant continuous map `Bool → unitInterval` with value `0`. -/
def boolZeroUnitIntervalMap : C(Bool, unitInterval) := ContinuousMap.const Bool 0

/-- The top face `Set.range mkTop` of `MetrizableCylinder boolZeroUnitIntervalMap` is not a subset
retract because the cylinder is connected whereas `Bool` is disconnected. -/
theorem not_isSubsetRetract_range_mkTop_boolZeroUnitIntervalMap :
    ¬ IsSubsetRetract (Set.range (MetrizableCylinder.mkTop (f := boolZeroUnitIntervalMap))) := by
  intro hret; have hconn := hret.isRetract.connectedSpace
  let a : ↥(Set.range (MetrizableCylinder.mkTop (f := boolZeroUnitIntervalMap))) :=
    ⟨MetrizableCylinder.mkTop true, ⟨true, rfl⟩⟩
  let b : ↥(Set.range (MetrizableCylinder.mkTop (f := boolZeroUnitIntervalMap))) :=
    ⟨MetrizableCylinder.mkTop false, ⟨false, rfl⟩⟩
  have hclopen : IsClopen ({a} : Set ↥(Set.range (MetrizableCylinder.mkTop
      (f := boolZeroUnitIntervalMap)))) := by
    refine ⟨isClosed_singleton, ?_⟩
    have heq : ({a} : Set _) = {b}ᶜ := by
      ext ⟨_, m, rfl⟩; cases m <;> simp [a, b, Subtype.ext_iff]
    rw [heq]; exact isClosed_singleton.isOpen_compl
  rcases (@isClopen_iff _ _ hconn.toPreconnectedSpace _).mp hclopen with hempty | huniv
  · exact Set.notMem_empty a (hempty ▸ rfl)
  · have hba : b ∈ ({a} : Set _) := huniv ▸ trivial
    exact Bool.false_ne_true (MetrizableCylinder.mkTop_inj.mp (congrArg Subtype.val hba))

/-- Adjoining `MetrizableCylinder boolZeroUnitIntervalMap × {0}` makes the product corner a subset
retract even though `Set.range mkTop` itself is not a retract. -/
theorem isSubsetRetract_top_union_zero_boolZeroUnitIntervalMap :
    IsSubsetRetract ((Set.range (MetrizableCylinder.mkTop (f := boolZeroUnitIntervalMap)) ×ˢ
      (Set.univ : Set unitInterval)) ∪ (Set.univ ×ˢ {(0 : unitInterval)})) :=
  MetrizableCylinder.isSubsetRetract_top_union_zero boolZeroUnitIntervalMap

/-- Terminal evaluation of `MetrizableCylinder.deformation` on `realDoubleMap : C(ℝ, ℝ)`. -/
theorem deformation_realDoubleMap_mkTop_one (x : ℝ) :
    MetrizableCylinder.deformation realDoubleMap (MetrizableCylinder.mkTop x, 1) =
      MetrizableCylinder.mkBase (realDoubleMap x) := by
  rw [MetrizableCylinder.deformation_one, MetrizableCylinder.proj_mkTop]

/-- Noncompact homotopy equivalence witness `MetrizableCylinder realDoubleMap ≃ₕ ℝ`. -/
theorem nonempty_homotopyEquiv_cylinder_realDoubleMap :
    Nonempty (ContinuousMap.HomotopyEquiv (MetrizableCylinder realDoubleMap) ℝ) :=
  ⟨MetrizableCylinder.homotopyEquiv realDoubleMap⟩

/-- Interior benchmark for `unitSquareCornerDeformation` at `((1/2, 1/2), 1)`. -/
theorem unitSquareCornerDeformation_half_one :
    ((unitSquareCornerDeformation ((⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩), 1)).1 : ℝ) =
        2 / 3 ∧
      (unitSquareCornerDeformation ((⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩), 1)).2 = 0 := by
  let h : unitInterval := ⟨1 / 2, by norm_num⟩
  have hcoe := coe_unitSquareCornerDeformation_of_le (s := h) (t := h) (u := 1) (by norm_num [h])
  have h1_one : ((1 : unitInterval) : ℝ) = 1 := rfl
  refine ⟨?_, Subtype.ext ?_⟩
  · have hfst := congrArg Prod.fst hcoe; dsimp only [h] at hfst; rw [h1_one] at hfst; linarith
  · change ((unitSquareCornerDeformation ((h, h), 1)).2 : ℝ) = 0
    have hsnd := congrArg Prod.snd hcoe; dsimp only [h] at hsnd; rw [h1_one] at hsnd; linarith

end Witnesses
end TopologicalSpace
