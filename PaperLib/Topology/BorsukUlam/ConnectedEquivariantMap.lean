/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead
public import PaperLib.Topology.BorsukUlam.SphereCap
public import Mathlib.Topology.Homotopy.Contractible
import PaperLib.Topology.BorsukUlam.KuhnParity
import TauCeti.Topology.Homotopy.Cube.Sphere

/-!
# Equivariant Sphere Maps into $k$-Connected $\mathbb{Z}/2\mathbb{Z}$-Spaces

This module develops equivariant extension of sphere maps into $k$-connected topological spaces
equipped with continuous antipodal $\mathbb{Z}/2\mathbb{Z}$-actions, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Low-dimensional sphere nullhomotopy**
   (`PaperLib.TopologicalSpace.IsNConnected.sphereMap_nullhomotopic`): every continuous map
   $S^m \to Y$ into a $k$-connected topological space $Y$ ($m \le k$) is nullhomotopic.
2. **Equivariant suspension extension**
   (`PaperLib.AntipodalSphere.extendNullhomotopicEquivariantMap`): given a continuous
   $\mathbb{Z}/2\mathbb{Z}$-equivariant map $f \colon S^m \to Y$ and a nullhomotopy $F$
   contracting $f$ to a point $c_0 \in Y$, equivariantly suspending $F$ along the head coordinate
   produces a continuous $\mathbb{Z}/2\mathbb{Z}$-equivariant map $S^{m+1} \to Y$ agreeing at
   $y = (y_0, y') \in S^{m+1}$ with $f(\nu(y))$ on the equatorial collar and with
   $\sigma(y_0) \cdot c_0$ on the polar caps.
3. **Inductive equivariant map existence and sharpness**
   (`PaperLib.AntipodalSphere.nonempty_equivariantMap_of_sphereMap_nullhomotopic`,
   `PaperLib.AntipodalSphere.nonempty_equivariantMap_of_isNConnected`,
   `PaperLib.AntipodalSphere.nonempty_equivariantMap_antipodalSphere_self_of_isNConnected`,
   `PaperLib.AntipodalSphere.not_isNConnected_antipodalSphere_self`): every $k$-connected
   $\mathbb{Z}/2\mathbb{Z}$-space $Y$ admits a continuous $\mathbb{Z}/2\mathbb{Z}$-equivariant
   map $S^{k+1} \to Y$; instantiating on $S^{k+1}$ gives a self-map witness, and combining with
   the Borsuk–Ulam theorem shows that $S^k$ is not $k$-connected.

## Main definitions

* `PaperLib.AntipodalSphere.extendNullhomotopicEquivariantMap`: extends a nullhomotopic
  `Multiplicative (ZMod 2)`-equivariant map `AntipodalSphere (m + 1) → Y` to a
  `Multiplicative (ZMod 2)`-equivariant map `AntipodalSphere (m + 2) → Y`.

## Main results

* `PaperLib.TopologicalSpace.IsNConnected.sphereMap_nullhomotopic`: every continuous map
  `AntipodalSphere (m + 1) → Y` into a `k`-connected space (`m ≤ k`) is nullhomotopic.
* `PaperLib.AntipodalSphere.extendNullhomotopicEquivariantMap_of_abs_le`,
  `PaperLib.AntipodalSphere.extendNullhomotopicEquivariantMap_sphereInlFun`,
  `PaperLib.AntipodalSphere.extendNullhomotopicEquivariantMap_of_le_abs`,
  `PaperLib.AntipodalSphere.extendNullhomotopicEquivariantMap_northPole`,
  `PaperLib.AntipodalSphere.extendNullhomotopicEquivariantMap_southPole`: equatorial collar,
  equator, polar-cap, and pole evaluations of `extendNullhomotopicEquivariantMap`.
* `PaperLib.AntipodalSphere.nonempty_equivariantMap_of_sphereMap_nullhomotopic`: every nonempty
  `Multiplicative (ZMod 2)`-space `Y` in which every continuous sphere map
  `AntipodalSphere (m + 1) → Y` (`m ≤ k`) is nullhomotopic admits a continuous
  `Multiplicative (ZMod 2)`-equivariant map `AntipodalSphere (k + 2) → Y`.
* `PaperLib.AntipodalSphere.nonempty_equivariantMap_of_isNConnected`: every `k`-connected
  `Multiplicative (ZMod 2)`-space `Y` admits a continuous `Multiplicative (ZMod 2)`-equivariant
  map `AntipodalSphere (k + 2) → Y`.
* `PaperLib.AntipodalSphere.nonempty_equivariantMap_antipodalSphere_self_of_isNConnected`:
  non-degenerate witness instantiating `nonempty_equivariantMap_of_isNConnected` on
  `AntipodalSphere (k + 2)`.
* `PaperLib.AntipodalSphere.not_isNConnected_antipodalSphere_self`: combining
  `nonempty_equivariantMap_of_isNConnected` with the Borsuk–Ulam theorem shows that
  `AntipodalSphere (k + 1)` is not `k`-connected.

## References

* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Ch. 4, Section 4.1, ISBN 0-521-79540-0, Zbl 1044.55001.

## Tags

Borsuk-Ulam, equivariant map, n-connected space, nullhomotopy, sphere suspension
-/

public section

universe u

open unitInterval
open scoped Topology.Homotopy

namespace PaperLib

namespace TopologicalSpace

open _root_.TopologicalSpace (IsNConnected)

private lemma sphereMap_nullhomotopic_zero {Y : Type u} [TopologicalSpace Y]
    (hY : PathConnectedSpace Y) (f : C(AntipodalSphere 1, Y)) : f.Nullhomotopic := by
  have : DiscreteTopology (AntipodalSphere 1) :=
    zmod2EquivariantHomeomorphSphereOne.toHomeomorph.symm.isEmbedding.discreteTopology
  let y₀ : Y := f (AntipodalSphere.northPole 0)
  refine ⟨y₀, ⟨{
    toFun := fun p ↦ PathConnectedSpace.somePath (f p.2) y₀ p.1
    continuous_toFun := by
      refine continuous_prod_of_discrete_right.mpr fun x ↦ ?_
      exact (PathConnectedSpace.somePath (f x) y₀).continuous
    map_zero_left := fun x ↦ (PathConnectedSpace.somePath (f x) y₀).source
    map_one_left := fun x ↦ (PathConnectedSpace.somePath (f x) y₀).target }⟩⟩

private lemma sphereMap_nullhomotopic_succ {k r : ℕ} {Y : Type u} [TopologicalSpace Y]
    (hconn : IsNConnected k Y) (hr : r + 1 ≤ k) (f : C(AntipodalSphere (r + 2), Y)) :
    f.Nullhomotopic := by
  -- Step 1: pull `f` back along the cube-collapse quotient map to an element of `π_{r+1}(Y, y₀)`.
  let s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 2))) 1 :=
    AntipodalSphere.northPole (r + 1)
  let y₀ : Y := f s₀
  let q : C(Fin (r + 1) → I, Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 2))) 1) :=
    TauCeti.sphereCollapse (r + 1) s₀
  let γ : GenLoop (Fin (r + 1)) Y y₀ :=
    ⟨f.comp q, fun z hz ↦ by
      change f (TauCeti.sphereCollapse (r + 1) s₀ z) = y₀
      rw [(TauCeti.sphereCollapse_eq_basepoint_iff (r + 1) s₀ z).mpr hz]⟩
  -- Step 2: triviality of `π_{r+1}(Y, y₀)` yields a relative nullhomotopy `F` on `I^{r+1}`.
  have hsub : Subsingleton (HomotopyGroup (Fin (r + 1)) Y y₀) :=
    hconn.subsingleton_homotopyGroup hr y₀
  have hmk : (Quotient.mk' γ : HomotopyGroup (Fin (r + 1)) Y y₀) = Quotient.mk' GenLoop.const :=
    hsub.elim _ _
  have hhom : GenLoop.Homotopic γ GenLoop.const := Quotient.exact' hmk
  rcases hhom with ⟨F⟩
  have hbdry :
      ∀ (t : I) (z : Fin (r + 1) → I), z ∈ Cube.boundary (Fin (r + 1)) → F (t, z) = y₀ :=
    fun t z hz ↦ (F.prop' t z hz).trans (γ.property z hz)
  have hfiber : ∀ (t : I) {z z' : Fin (r + 1) → I},
      TauCeti.sphereCollapse (r + 1) s₀ z = TauCeti.sphereCollapse (r + 1) s₀ z' →
      F (t, z) = F (t, z') := by
    intro t z z' heq
    rcases TauCeti.eq_or_mem_boundary_of_sphereCollapse_eq (r + 1) s₀ heq with rfl | ⟨hz, hz'⟩
    · rfl
    · rw [hbdry t z hz, hbdry t z' hz']
  -- Step 3: descend `F` along the quotient map `id × sphereCollapse` to `I × S^{r+1}`.
  let Hfun : I × Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 2))) 1 → Y := fun p ↦
    F (p.1, (TauCeti.sphereCollapse_surjective (r + 1) s₀ p.2).choose)
  have hcomp :
      Hfun ∘ ((ContinuousMap.id I).prodMap (TauCeti.sphereCollapse (r + 1) s₀)) =
        F.toContinuousMap := by
    ext ⟨t, z⟩
    exact hfiber t (TauCeti.sphereCollapse_surjective (r + 1) s₀
      (TauCeti.sphereCollapse (r + 1) s₀ z)).choose_spec
  have hcont : Continuous Hfun :=
    (TauCeti.isQuotientMap_prodMap_id_sphereCollapse (r + 1) s₀ I).continuous_iff.mpr
      (hcomp.symm ▸ F.continuous)
  refine ⟨y₀, ⟨{
    toFun := Hfun
    continuous_toFun := hcont
    map_zero_left := fun x ↦ by
      let x' : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 2))) 1 := x
      let z := (TauCeti.sphereCollapse_surjective (r + 1) s₀ x').choose
      have hz : TauCeti.sphereCollapse (r + 1) s₀ z = x' :=
        (TauCeti.sphereCollapse_surjective (r + 1) s₀ x').choose_spec
      change F (0, z) = f x'
      rw [F.apply_zero z]
      change f (TauCeti.sphereCollapse (r + 1) s₀ z) = f x'
      rw [hz]
    map_one_left := fun x ↦ by
      let x' : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 2))) 1 := x
      let z := (TauCeti.sphereCollapse_surjective (r + 1) s₀ x').choose
      change F (1, z) = y₀
      rw [F.apply_one z]
      exact GenLoop.const_apply }⟩⟩

/-- Every continuous map from the $m$-sphere `AntipodalSphere (m + 1)` into a $k$-connected space
`Y` (with `m ≤ k`) is nullhomotopic. -/
theorem IsNConnected.sphereMap_nullhomotopic {k m : ℕ} {Y : Type u} [TopologicalSpace Y]
    (hconn : IsNConnected k Y) (hm : m ≤ k) (f : C(AntipodalSphere (m + 1), Y)) :
    f.Nullhomotopic := by
  cases m with
  | zero => exact sphereMap_nullhomotopic_zero hconn.pathConnectedSpace f
  | succ r => exact sphereMap_nullhomotopic_succ hconn hm f

end TopologicalSpace

namespace AntipodalSphere

open _root_.AntipodalSphere
open _root_.TopologicalSpace (IsNConnected isNConnected_sphere)

private noncomputable def extendNullhomotopicFun {m : ℕ} {Y : Type u} [TopologicalSpace Y]
    [MulAction (Multiplicative (ZMod 2)) Y]
    (F : ContinuousMap (I × AntipodalSphere (m + 1)) Y)
    (y : AntipodalSphere (m + 2)) : Y :=
  let s := realSignToZMod2 (y.val 0)
  s • F (sphereUnjoinParam (y.val 0), s • normalizedTail y)

private lemma mul_self_eq_one_zmod2 (g : Multiplicative (ZMod 2)) : g * g = 1 := by
  revert g; decide

private lemma extendNullhomotopicFun_of_abs_le {m : ℕ} {Y : Type u} [TopologicalSpace Y]
    [MulAction (Multiplicative (ZMod 2)) Y]
    {f : EquivariantMap (Multiplicative (ZMod 2)) (AntipodalSphere (m + 1)) Y}
    {F : ContinuousMap (I × AntipodalSphere (m + 1)) Y}
    (hF0 : ∀ x, F (0, x) = f x) {y : AntipodalSphere (m + 2)} (hy : |y.val 0| ≤ 1 / 3) :
    extendNullhomotopicFun F y = f (normalizedTail y) := by
  simp only [extendNullhomotopicFun, sphereUnjoinParam_eq_zero_of_abs_le hy, hF0,
    f.map_smul, ← mul_smul, mul_self_eq_one_zmod2, one_smul]

private lemma extendNullhomotopicFun_of_le_abs {m : ℕ} {Y : Type u} [TopologicalSpace Y]
    [MulAction (Multiplicative (ZMod 2)) Y] {y₀ : Y}
    {F : ContinuousMap (I × AntipodalSphere (m + 1)) Y}
    (hF1 : ∀ x, F (1, x) = y₀) {y : AntipodalSphere (m + 2)} (hy : 2 / 3 ≤ |y.val 0|) :
    extendNullhomotopicFun F y = realSignToZMod2 (y.val 0) • y₀ := by
  simp only [extendNullhomotopicFun, sphereUnjoinParam_eq_one_of_le_abs hy, hF1]

private lemma continuousAt_extendNullhomotopicFun_of_pos {m : ℕ} {Y : Type u}
    [TopologicalSpace Y] [MulAction (Multiplicative (ZMod 2)) Y]
    (F : ContinuousMap (I × AntipodalSphere (m + 1)) Y)
    {y₀' : AntipodalSphere (m + 2)} (h0 : 0 < y₀'.val 0) (h1 : y₀'.val 0 < 1) :
    ContinuousAt (extendNullhomotopicFun F) y₀' := by
  have hopen : IsOpen {y : AntipodalSphere (m + 2) | 0 < y.val 0 ∧ y.val 0 < 1} :=
    (isOpen_lt continuous_const (continuous_head (m + 1))).inter
      (isOpen_lt (continuous_head (m + 1)) continuous_const)
  have hc1 : ContinuousAt (fun y : AntipodalSphere (m + 2) ↦
      F (sphereUnjoinParam (y.val 0), normalizedTail y)) y₀' :=
    F.continuous.continuousAt.comp (((continuous_sphereUnjoinParam.comp
      (continuous_head (m + 1))).continuousAt).prodMk
      (continuousAt_normalizedTail (by rw [abs_of_pos h0]; exact h1)))
  refine hc1.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds ⟨h0, h1⟩] with y hy
  simp only [extendNullhomotopicFun, realSignToZMod2_of_nonneg hy.1.le, one_smul]

private lemma extendNullhomotopicFun_smul {m : ℕ} {Y : Type u} [TopologicalSpace Y]
    [MulAction (Multiplicative (ZMod 2)) Y]
    {f : EquivariantMap (Multiplicative (ZMod 2)) (AntipodalSphere (m + 1)) Y}
    {y₀ : Y} {F : ContinuousMap (I × AntipodalSphere (m + 1)) Y}
    (hF0 : ∀ x, F (0, x) = f x) (hF1 : ∀ x, F (1, x) = y₀)
    (g : Multiplicative (ZMod 2)) (y : AntipodalSphere (m + 2)) :
    extendNullhomotopicFun F (g • y) = g • extendNullhomotopicFun F y := by
  rcases eq_or_ne g 1 with rfl | hg
  · simp
  · rw [eq_ofAdd_one_of_ne_one hg]
    let γ := Multiplicative.ofAdd (1 : ZMod 2)
    have hy0 : (γ • y).val 0 = -y.val 0 := by
      simp only [γ, val_smul_apply, zmod2Sign_gen, neg_mul, one_mul]
    by_cases hmid : |y.val 0| ≤ 1 / 3
    · have hmid' : |(γ • y).val 0| ≤ 1 / 3 := by rw [hy0, abs_neg]; exact hmid
      rw [extendNullhomotopicFun_of_abs_le hF0 hmid',
        extendNullhomotopicFun_of_abs_le hF0 hmid,
        normalizedTail_smul_of_abs_lt_one γ (by linarith), f.map_smul]
    · have hy_ne : y.val 0 ≠ 0 := fun hz ↦ hmid (by simp [hz])
      by_cases hcap : 2 / 3 ≤ |y.val 0|
      · have hcap' : 2 / 3 ≤ |(γ • y).val 0| := by rw [hy0, abs_neg]; exact hcap
        rw [extendNullhomotopicFun_of_le_abs hF1 hcap',
          extendNullhomotopicFun_of_le_abs hF1 hcap, hy0, realSignToZMod2_neg hy_ne, mul_smul]
      · have hlt1 : |y.val 0| < 1 := by
          rcases lt_or_eq_of_le (abs_apply_le_one y 0) with h | h
          · exact h
          · exfalso; exact hcap (by linarith)
        rw [extendNullhomotopicFun, extendNullhomotopicFun, hy0, sphereUnjoinParam_neg,
          realSignToZMod2_neg hy_ne, normalizedTail_smul_of_abs_lt_one γ hlt1, mul_smul]
        have hcomm : (γ * realSignToZMod2 (y.val 0)) • (γ • normalizedTail y) =
            realSignToZMod2 (y.val 0) • normalizedTail y := by
          rw [← mul_smul, mul_right_comm, mul_self_eq_one_zmod2, one_mul]
        rw [hcomm]

private lemma continuous_extendNullhomotopicFun {m : ℕ} {Y : Type u} [TopologicalSpace Y]
    [MulAction (Multiplicative (ZMod 2)) Y]
    [ContinuousConstSMul (Multiplicative (ZMod 2)) Y]
    {f : EquivariantMap (Multiplicative (ZMod 2)) (AntipodalSphere (m + 1)) Y}
    {y₀ : Y} {F : ContinuousMap (I × AntipodalSphere (m + 1)) Y}
    (hF0 : ∀ x, F (0, x) = f x) (hF1 : ∀ x, F (1, x) = y₀) :
    Continuous (extendNullhomotopicFun F) := by
  rw [continuous_iff_continuousAt]
  intro y₀'
  by_cases h1 : |y₀'.val 0| < 1 / 3
  · -- Regime 1: equatorial collar `|y₀| < 1 / 3`, where the map reduces to `f ∘ normalizedTail`.
    have hopen : IsOpen {y : AntipodalSphere (m + 2) | |y.val 0| < 1 / 3} :=
      isOpen_lt (continuous_abs.comp (continuous_head (m + 1))) continuous_const
    exact (f.continuous.continuousAt.comp (continuousAt_normalizedTail
      (by linarith))).congr_of_eventuallyEq (by
        filter_upwards [hopen.mem_nhds h1] with y hy
        exact extendNullhomotopicFun_of_abs_le hF0 hy.le)
  · by_cases h2 : 2 / 3 < |y₀'.val 0|
    · -- Regime 2: polar caps `2 / 3 < |y₀|`, where the map is locally constant (`y₀` or `-1 • y₀`).
      by_cases hpos : 0 ≤ y₀'.val 0
      · have hopen : IsOpen {y : AntipodalSphere (m + 2) | 2 / 3 < y.val 0} :=
          isOpen_lt continuous_const (continuous_head (m + 1))
        have hmem : 2 / 3 < y₀'.val 0 := by rwa [abs_of_nonneg hpos] at h2
        exact continuousAt_const.congr_of_eventuallyEq (by
          filter_upwards [hopen.mem_nhds hmem] with y (hy : 2 / 3 < y.val 0)
          rw [extendNullhomotopicFun_of_le_abs hF1
            (by rw [abs_of_pos (by linarith)]; exact hy.le),
            realSignToZMod2_of_nonneg (by linarith), one_smul])
      · let γ := Multiplicative.ofAdd (1 : ZMod 2)
        have hopen : IsOpen {y : AntipodalSphere (m + 2) | y.val 0 < -(2 / 3)} :=
          isOpen_lt (continuous_head (m + 1)) continuous_const
        have hmem : y₀'.val 0 < -(2 / 3) := by rw [abs_of_neg (not_le.mp hpos)] at h2; linarith
        exact (continuousAt_const (y := γ • y₀)).congr_of_eventuallyEq (by
          filter_upwards [hopen.mem_nhds hmem] with y (hy : y.val 0 < -(2 / 3))
          rw [extendNullhomotopicFun_of_le_abs hF1
            (by rw [abs_of_neg (by linarith)]; linarith),
            realSignToZMod2_of_neg (by linarith)])
    · -- Regimes 3–4: upper band `0 < y₀ < 1` directly, lower band `-1 < y₀ < 0` by equivariance.
      by_cases hpos : 0 ≤ y₀'.val 0
      · rw [abs_of_nonneg hpos] at h1 h2
        exact continuousAt_extendNullhomotopicFun_of_pos F (by linarith) (by linarith)
      · let γ := Multiplicative.ofAdd (1 : ZMod 2)
        have hneg0 : 0 < (γ • y₀').val 0 := by
          simp only [γ, val_smul_apply, zmod2Sign_gen, neg_mul, one_mul]
          linarith [not_le.mp hpos]
        have hneg1 : (γ • y₀').val 0 < 1 := by
          rw [abs_of_neg (not_le.mp hpos)] at h2
          simp only [γ, val_smul_apply, zmod2Sign_gen, neg_mul, one_mul]
          linarith
        have hc := (continuous_const_smul γ).continuousAt.comp
          ((continuousAt_extendNullhomotopicFun_of_pos F hneg0 hneg1).comp
            (continuous_const_smul γ).continuousAt)
        refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
        simp only [Function.comp_apply]
        rw [extendNullhomotopicFun_smul hF0 hF1 γ y, ← mul_smul,
          mul_self_eq_one_zmod2, one_smul]

/-- Given a `Multiplicative (ZMod 2)`-equivariant map `f : AntipodalSphere (m + 1) → Y` and a
nullhomotopy `F` contracting `f` to a constant `y₀ : Y`, `extendNullhomotopicEquivariantMap f F`
is a continuous `Multiplicative (ZMod 2)`-equivariant map `AntipodalSphere (m + 2) → Y` obtained
by equivariantly suspending `F` along the head coordinate. -/
noncomputable def extendNullhomotopicEquivariantMap {m : ℕ} {Y : Type u} [TopologicalSpace Y]
    [MulAction (Multiplicative (ZMod 2)) Y]
    [ContinuousConstSMul (Multiplicative (ZMod 2)) Y]
    (f : EquivariantMap (Multiplicative (ZMod 2)) (AntipodalSphere (m + 1)) Y)
    {y₀ : Y}
    (F : ContinuousMap.Homotopy f.toContinuousMap
      (ContinuousMap.const (AntipodalSphere (m + 1)) y₀)) :
    EquivariantMap (Multiplicative (ZMod 2)) (AntipodalSphere (m + 2)) Y where
  toContinuousMap :=
    ⟨extendNullhomotopicFun F.toContinuousMap,
      continuous_extendNullhomotopicFun (f := f) (y₀ := y₀) F.map_zero_left F.map_one_left⟩
  map_smul' := extendNullhomotopicFun_smul (f := f) (y₀ := y₀) F.map_zero_left F.map_one_left

/-- Functional formula for
`PaperLib.AntipodalSphere.extendNullhomotopicEquivariantMap`. -/
theorem extendNullhomotopicEquivariantMap_def {m : ℕ} {Y : Type u} [TopologicalSpace Y]
    [MulAction (Multiplicative (ZMod 2)) Y]
    [ContinuousConstSMul (Multiplicative (ZMod 2)) Y]
    (f : EquivariantMap (Multiplicative (ZMod 2)) (AntipodalSphere (m + 1)) Y)
    {y₀ : Y}
    (F : ContinuousMap.Homotopy f.toContinuousMap
      (ContinuousMap.const (AntipodalSphere (m + 1)) y₀)) :
    ⇑(extendNullhomotopicEquivariantMap f F) = fun y : AntipodalSphere (m + 2) ↦
      realSignToZMod2 (y.val 0) •
        F (sphereUnjoinParam (y.val 0), realSignToZMod2 (y.val 0) • normalizedTail y) := by
  rfl

/-- Pointwise evaluation formula for
`PaperLib.AntipodalSphere.extendNullhomotopicEquivariantMap`. -/
@[grind =]
theorem extendNullhomotopicEquivariantMap_apply {m : ℕ} {Y : Type u} [TopologicalSpace Y]
    [MulAction (Multiplicative (ZMod 2)) Y]
    [ContinuousConstSMul (Multiplicative (ZMod 2)) Y]
    (f : EquivariantMap (Multiplicative (ZMod 2)) (AntipodalSphere (m + 1)) Y)
    {y₀ : Y}
    (F : ContinuousMap.Homotopy f.toContinuousMap
      (ContinuousMap.const (AntipodalSphere (m + 1)) y₀))
    (y : AntipodalSphere (m + 2)) :
    extendNullhomotopicEquivariantMap f F y =
      realSignToZMod2 (y.val 0) •
        F (sphereUnjoinParam (y.val 0), realSignToZMod2 (y.val 0) • normalizedTail y) := by
  rfl

/-- On the equatorial collar `|y.1 0| ≤ 1 / 3`, `extendNullhomotopicEquivariantMap f F` reduces
to `f (normalizedTail y)`. -/
theorem extendNullhomotopicEquivariantMap_of_abs_le {m : ℕ} {Y : Type u} [TopologicalSpace Y]
    [MulAction (Multiplicative (ZMod 2)) Y]
    [ContinuousConstSMul (Multiplicative (ZMod 2)) Y]
    (f : EquivariantMap (Multiplicative (ZMod 2)) (AntipodalSphere (m + 1)) Y)
    {y₀ : Y}
    (F : ContinuousMap.Homotopy f.toContinuousMap
      (ContinuousMap.const (AntipodalSphere (m + 1)) y₀))
    {y : AntipodalSphere (m + 2)} (hy : |y.val 0| ≤ 1 / 3) :
    extendNullhomotopicEquivariantMap f F y = f (normalizedTail y) :=
  extendNullhomotopicFun_of_abs_le F.map_zero_left hy

/-- Along the equatorial inclusion `sphereInlFun (m + 1)`, `extendNullhomotopicEquivariantMap f F`
recovers `f`. -/
@[simp, grind =]
theorem extendNullhomotopicEquivariantMap_sphereInlFun {m : ℕ} {Y : Type u} [TopologicalSpace Y]
    [MulAction (Multiplicative (ZMod 2)) Y]
    [ContinuousConstSMul (Multiplicative (ZMod 2)) Y]
    (f : EquivariantMap (Multiplicative (ZMod 2)) (AntipodalSphere (m + 1)) Y)
    {y₀ : Y}
    (F : ContinuousMap.Homotopy f.toContinuousMap
      (ContinuousMap.const (AntipodalSphere (m + 1)) y₀))
    (u : AntipodalSphere (m + 1)) :
    extendNullhomotopicEquivariantMap f F (sphereInlFun (m + 1) u) = f u := by
  rw [extendNullhomotopicEquivariantMap_of_abs_le f F
      (by simp only [sphereInlFun_zero, abs_zero]; norm_num),
    normalizedTail_sphereInlFun]

/-- On the polar caps `2 / 3 ≤ |y.1 0|`, `extendNullhomotopicEquivariantMap f F` evaluates to
`realSignToZMod2 (y.1 0) • y₀`. -/
theorem extendNullhomotopicEquivariantMap_of_le_abs {m : ℕ} {Y : Type u} [TopologicalSpace Y]
    [MulAction (Multiplicative (ZMod 2)) Y]
    [ContinuousConstSMul (Multiplicative (ZMod 2)) Y]
    (f : EquivariantMap (Multiplicative (ZMod 2)) (AntipodalSphere (m + 1)) Y)
    {y₀ : Y}
    (F : ContinuousMap.Homotopy f.toContinuousMap
      (ContinuousMap.const (AntipodalSphere (m + 1)) y₀))
    {y : AntipodalSphere (m + 2)} (hy : 2 / 3 ≤ |y.val 0|) :
    extendNullhomotopicEquivariantMap f F y = realSignToZMod2 (y.val 0) • y₀ :=
  extendNullhomotopicFun_of_le_abs F.map_one_left hy

/-- At the north pole, `extendNullhomotopicEquivariantMap f F` evaluates to the contraction target
`y₀`. -/
@[simp, grind =]
theorem extendNullhomotopicEquivariantMap_northPole {m : ℕ} {Y : Type u} [TopologicalSpace Y]
    [MulAction (Multiplicative (ZMod 2)) Y]
    [ContinuousConstSMul (Multiplicative (ZMod 2)) Y]
    (f : EquivariantMap (Multiplicative (ZMod 2)) (AntipodalSphere (m + 1)) Y)
    {y₀ : Y}
    (F : ContinuousMap.Homotopy f.toContinuousMap
      (ContinuousMap.const (AntipodalSphere (m + 1)) y₀)) :
    extendNullhomotopicEquivariantMap f F (northPole (m + 1)) = y₀ := by
  rw [extendNullhomotopicEquivariantMap_of_le_abs f F
      (by simp only [northPole_zero, abs_one]; norm_num),
    northPole_zero, realSignToZMod2_of_nonneg zero_le_one, one_smul]

/-- At the south pole, `extendNullhomotopicEquivariantMap f F` evaluates to
`Multiplicative.ofAdd (1 : ZMod 2) • y₀`. -/
@[simp, grind =]
theorem extendNullhomotopicEquivariantMap_southPole {m : ℕ} {Y : Type u} [TopologicalSpace Y]
    [MulAction (Multiplicative (ZMod 2)) Y]
    [ContinuousConstSMul (Multiplicative (ZMod 2)) Y]
    (f : EquivariantMap (Multiplicative (ZMod 2)) (AntipodalSphere (m + 1)) Y)
    {y₀ : Y}
    (F : ContinuousMap.Homotopy f.toContinuousMap
      (ContinuousMap.const (AntipodalSphere (m + 1)) y₀)) :
    extendNullhomotopicEquivariantMap f F (southPole (m + 1)) =
      Multiplicative.ofAdd (1 : ZMod 2) • y₀ := by
  rw [extendNullhomotopicEquivariantMap_of_le_abs f F
      (by simp only [southPole_zero, abs_neg, abs_one]; norm_num),
    southPole_zero, realSignToZMod2_of_neg (by norm_num)]

/-- Every nonempty `Multiplicative (ZMod 2)`-space `Y` in which every continuous sphere map
`AntipodalSphere (m + 1) → Y` for `m ≤ k` is nullhomotopic admits a continuous
`Multiplicative (ZMod 2)`-equivariant map `AntipodalSphere (k + 2) → Y`. -/
theorem nonempty_equivariantMap_of_sphereMap_nullhomotopic {k : ℕ} {Y : Type u}
    [TopologicalSpace Y] [MulAction (Multiplicative (ZMod 2)) Y]
    [ContinuousConstSMul (Multiplicative (ZMod 2)) Y] (hne : Nonempty Y)
    (hnull : ∀ {m : ℕ}, m ≤ k → ∀ f : C(AntipodalSphere (m + 1), Y),
      ∃ y₀ : Y, ContinuousMap.Homotopic f (ContinuousMap.const (AntipodalSphere (m + 1)) y₀)) :
    Nonempty (EquivariantMap (Multiplicative (ZMod 2)) (AntipodalSphere (k + 2)) Y) := by
  have hrec : ∀ m : ℕ, m ≤ k + 1 →
      Nonempty (EquivariantMap (Multiplicative (ZMod 2)) (AntipodalSphere (m + 1)) Y) := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨y₀⟩ := hne
      let orb : EquivariantMap (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) Y :=
        { toContinuousMap := ⟨fun g ↦ g • y₀, continuous_of_discreteTopology⟩
          map_smul' := fun g h ↦ by simp [mul_smul] }
      exact ⟨orb.comp zmod2EquivariantHomeomorphSphereOne.symm.toEquivariantMap⟩
    | succ m ih =>
      intro hm
      obtain ⟨f⟩ := ih (Nat.le_of_succ_le hm)
      have hm' : m ≤ k := Nat.le_of_succ_le_succ hm
      obtain ⟨y₀, ⟨F⟩⟩ := hnull hm' f.toContinuousMap
      exact ⟨extendNullhomotopicEquivariantMap f F⟩
  exact hrec (k + 1) le_rfl

/-- Every $k$-connected topological space `Y` equipped with a continuous
`Multiplicative (ZMod 2)`-action admits a continuous `Multiplicative (ZMod 2)`-equivariant map
from the $(k+1)$-sphere `AntipodalSphere (k + 2)` into `Y`. -/
theorem nonempty_equivariantMap_of_isNConnected {k : ℕ} {Y : Type u} [TopologicalSpace Y]
    [MulAction (Multiplicative (ZMod 2)) Y]
    [ContinuousConstSMul (Multiplicative (ZMod 2)) Y]
    (hconn : IsNConnected k Y) :
    Nonempty (EquivariantMap (Multiplicative (ZMod 2)) (AntipodalSphere (k + 2)) Y) :=
  nonempty_equivariantMap_of_sphereMap_nullhomotopic hconn.nonempty
    (fun hm f ↦ PaperLib.TopologicalSpace.IsNConnected.sphereMap_nullhomotopic hconn hm f)

/-- Non-degenerate instantiation of
`PaperLib.AntipodalSphere.nonempty_equivariantMap_of_isNConnected` on the $k$-connected antipodal
sphere `AntipodalSphere (k + 2)`. -/
theorem nonempty_equivariantMap_antipodalSphere_self_of_isNConnected (k : ℕ) :
    Nonempty (EquivariantMap (Multiplicative (ZMod 2))
      (AntipodalSphere (k + 2)) (AntipodalSphere (k + 2))) :=
  nonempty_equivariantMap_of_isNConnected (isNConnected_sphere k)

/-- The $k$-sphere `AntipodalSphere (k + 1)` is not $k$-connected, proved by combining
`PaperLib.AntipodalSphere.nonempty_equivariantMap_of_isNConnected` with the Borsuk–Ulam
theorem. -/
theorem not_isNConnected_antipodalSphere_self (k : ℕ) :
    ¬ IsNConnected k (AntipodalSphere (k + 1)) := by
  intro hconn
  obtain ⟨f⟩ := nonempty_equivariantMap_of_isNConnected hconn
  exact ((borsukUlamFor_iff (k + 1)).mp (borsukUlamFor (k + 1))).false f

end AntipodalSphere

end PaperLib
