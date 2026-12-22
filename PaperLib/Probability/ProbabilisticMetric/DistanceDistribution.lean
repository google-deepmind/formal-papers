module

public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.UnitInterval

import Mathlib.Topology.Order.LeftRightLim

/-!
# Distance Distribution Functions and Complete Lattice Structure

This module defines the space $\Delta^+$ (`ProbabilityTheory.DistanceDistributionFun`) of
distance distribution functions on $[0, \infty]$ taking values in $[0, 1]$, characterizes
left-continuity on $(0, \infty)$ via the left-supremum identity $f(x) = \sup_{t < x} f(t)$, and
establishes the complete lattice structure on $\Delta^+$ under the pointwise order.

## Main declarations

* `ProbabilityTheory.continuousWithinAt_Iio_iff_eq_iSup_lt`: equivalence between left-continuity
  and the left-supremum identity $f(x) = \sup_{t < x} f(t)$ on $(0, \infty)$.
* `ProbabilityTheory.DistanceDistributionFun`: bundled monotone functions $f : [0, \infty] \to
  [0, 1]$ with $f(0) = 0$, $f(\infty) = 1$, and left-continuity on $(0, \infty)$.
* `ProbabilityTheory.DistanceDistributionFun.apply_eq_iSup_lt`,
  `ProbabilityTheory.DistanceDistributionFun.ofISupLt`: left-supremum characterization and
  constructor for $\Delta^+$.
* `ProbabilityTheory.DistanceDistributionFun.instPartialOrder`,
  `ProbabilityTheory.DistanceDistributionFun.instCompleteLattice`: complete lattice structure on
  $\Delta^+$ under the pointwise order, with pointwise binary lattice operations and arbitrary
  suprema, and left-continuous regularization for arbitrary infima.

## References

* Hongliang Lai, Mengyu Luo, Jie Zhang, *When is the operation $τ_{T,L}$ a triangle function on
  $\Delta^+$?*, arXiv:2510.26439 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped ENNReal NNReal Topology unitInterval

namespace ProbabilityTheory

/-! ### Left-continuity characterization on `(0, ∞)` -/

/-- A monotone function `φ : ℝ≥0∞ → I` is left-continuous at `x ∈ (0, ∞)` if and only if
`φ x = ⨆ t < x, φ t`. -/
theorem continuousWithinAt_Iio_iff_eq_iSup_lt {φ : ℝ≥0∞ → I} (hφ : Monotone φ) {x : ℝ≥0∞}
    (hx0 : 0 < x) (hxtop : x < ⊤) :
    ContinuousWithinAt φ (Set.Iio x) x ↔ φ x = ⨆ (t : ℝ≥0∞) (_ : t < x), φ t := by
  have hneBot : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hx0⟩
  have hxne : x ≠ ⊤ := hxtop.ne
  rw [hφ.continuousWithinAt_Iio_iff_leftLim_eq, hφ.leftLim_eq_sSup, sSup_image, eq_comm]
  exact Iff.rfl

/-! ### Distance distribution functions (`Δ⁺`) -/

/-- A distance distribution function (an element of $\Delta^+$): a monotone function
`f : ℝ≥0∞ → I` satisfying `f 0 = 0`, `f ⊤ = 1`, and left-continuity on `(0, ⊤)`. -/
structure DistanceDistributionFun where
  /-- The underlying function `ℝ≥0∞ → I`. -/
  toFun : ℝ≥0∞ → I
  /-- Value at `0` is `0`. -/
  map_zero' : toFun 0 = 0
  /-- Value at `⊤` is `1`. -/
  map_top' : toFun ⊤ = 1
  /-- Monotonicity on `ℝ≥0∞`. -/
  monotone' : Monotone toFun
  /-- Left-continuity at every finite positive point. -/
  leftContinuous' : ∀ x : ℝ≥0∞, 0 < x → x < ⊤ → ContinuousWithinAt toFun (Set.Iio x) x

namespace DistanceDistributionFun

/-- `FunLike` coercion of `DistanceDistributionFun` to functions `ℝ≥0∞ → I`. -/
instance instFunLike : FunLike DistanceDistributionFun ℝ≥0∞ I where
  coe := DistanceDistributionFun.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

@[simp]
theorem toFun_eq_coe (f : DistanceDistributionFun) : f.toFun = f := rfl

@[simp]
theorem mk_apply (toFun : ℝ≥0∞ → I) (h0 : toFun 0 = 0) (ht : toFun ⊤ = 1) (hm : Monotone toFun)
    (hlc : ∀ x : ℝ≥0∞, 0 < x → x < ⊤ → ContinuousWithinAt toFun (Set.Iio x) x) (x : ℝ≥0∞) :
    DistanceDistributionFun.mk toFun h0 ht hm hlc x = toFun x := rfl

/-- Extensionality for distance distribution functions. -/
@[ext]
theorem ext {f g : DistanceDistributionFun} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem map_zero (f : DistanceDistributionFun) : f 0 = 0 := f.map_zero'

@[simp]
theorem map_top (f : DistanceDistributionFun) : f ⊤ = 1 := f.map_top'

/-- Every distance distribution function is monotone. -/
theorem monotone (f : DistanceDistributionFun) : Monotone f := f.monotone'

/-- Every distance distribution function is left-continuous at every `x ∈ (0, ⊤)`. -/
theorem leftContinuous (f : DistanceDistributionFun) {x : ℝ≥0∞} (hx0 : 0 < x) (hxtop : x < ⊤) :
    ContinuousWithinAt f (Set.Iio x) x :=
  f.leftContinuous' x hx0 hxtop

/-- Left-supremum identity `f x = ⨆ t < x, f t` for every `f ∈ Δ⁺` and `x ∈ (0, ⊤)`. -/
theorem apply_eq_iSup_lt (f : DistanceDistributionFun) {x : ℝ≥0∞} (hx0 : 0 < x) (hxtop : x < ⊤) :
    f x = ⨆ (t : ℝ≥0∞) (_ : t < x), f t :=
  (continuousWithinAt_Iio_iff_eq_iSup_lt f.monotone hx0 hxtop).mp (f.leftContinuous hx0 hxtop)

/-- Construct a `DistanceDistributionFun` from boundary values, monotonicity, and the
left-supremum identity on `(0, ⊤)`. -/
def ofISupLt (f : ℝ≥0∞ → I) (h0 : f 0 = 0) (ht : f ⊤ = 1) (hm : Monotone f)
    (hsup : ∀ x : ℝ≥0∞, 0 < x → x < ⊤ → f x = ⨆ (t : ℝ≥0∞) (_ : t < x), f t) :
    DistanceDistributionFun where
  toFun := f
  map_zero' := h0
  map_top' := ht
  monotone' := hm
  leftContinuous' x hx0 hxtop :=
    (continuousWithinAt_Iio_iff_eq_iSup_lt hm hx0 hxtop).mpr (hsup x hx0 hxtop)

@[simp]
theorem ofISupLt_apply (f : ℝ≥0∞ → I) (h0 : f 0 = 0) (ht : f ⊤ = 1) (hm : Monotone f)
    (hsup : ∀ x : ℝ≥0∞, 0 < x → x < ⊤ → f x = ⨆ (t : ℝ≥0∞) (_ : t < x), f t) (x : ℝ≥0∞) :
    ofISupLt f h0 ht hm hsup x = f x := by
  rfl

/-! ### Complete lattice structure on `Δ⁺` -/

/-- Pointwise partial order on `DistanceDistributionFun`: `f ≤ g ↔ ∀ x, f x ≤ g x`. -/
instance instPartialOrder : PartialOrder DistanceDistributionFun where
  le f g := ∀ x, f x ≤ g x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ x := (h₁ x).trans (h₂ x)
  le_antisymm _ _ h₁ h₂ := ext fun x ↦ le_antisymm (h₁ x) (h₂ x)

theorem le_def {f g : DistanceDistributionFun} : f ≤ g ↔ ∀ x, f x ≤ g x := Iff.rfl

private lemma iSup_lt_mono_proof {φ : ℝ≥0∞ → I} {x y : ℝ≥0∞} (hxy : x ≤ y) :
    (⨆ (t : ℝ≥0∞) (_ : t < x), φ t) ≤ ⨆ (t : ℝ≥0∞) (_ : t < y), φ t :=
  iSup₂_le fun t ht ↦ le_iSup₂_of_le t (lt_of_lt_of_le ht hxy) le_rfl

/-- Complete lattice structure on `DistanceDistributionFun` under the pointwise order. -/
instance instCompleteLattice : CompleteLattice DistanceDistributionFun where
  le := instPartialOrder.le
  le_refl := instPartialOrder.le_refl
  le_trans := instPartialOrder.le_trans
  le_antisymm := instPartialOrder.le_antisymm
  sup f g :=
    ofISupLt (fun x ↦ f x ⊔ g x) (by simp) (by simp) (f.monotone.sup g.monotone)
      (fun x hx0 hxtop ↦ by
        refine le_antisymm ?_
          (iSup₂_le fun t ht ↦ sup_le_sup (f.monotone ht.le) (g.monotone ht.le))
        refine sup_le ?_ ?_
        · rw [f.apply_eq_iSup_lt hx0 hxtop]
          exact iSup₂_mono fun t _ ↦ le_sup_left
        · rw [g.apply_eq_iSup_lt hx0 hxtop]
          exact iSup₂_mono fun t _ ↦ le_sup_right)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ x := sup_le (h₁ x) (h₂ x)
  inf f g :=
    ofISupLt (fun x ↦ f x ⊓ g x) (by simp) (by simp) (f.monotone.inf g.monotone)
      (fun x hx0 hxtop ↦ by
        refine le_antisymm ?_
          (iSup₂_le fun t ht ↦ inf_le_inf (f.monotone ht.le) (g.monotone ht.le))
        rw [f.apply_eq_iSup_lt hx0 hxtop, g.apply_eq_iSup_lt hx0 hxtop]
        refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
        rw [lt_inf_iff] at hr
        obtain ⟨t₁, ht₁_lt⟩ := lt_iSup_iff.mp hr.1
        obtain ⟨ht₁x, hrt₁⟩ := lt_iSup_iff.mp ht₁_lt
        obtain ⟨t₂, ht₂_lt⟩ := lt_iSup_iff.mp hr.2
        obtain ⟨ht₂x, hrt₂⟩ := lt_iSup_iff.mp ht₂_lt
        exact le_iSup₂_of_le (t₁ ⊔ t₂) (max_lt ht₁x ht₂x)
          (le_inf (hrt₁.le.trans (f.monotone le_sup_left))
            (hrt₂.le.trans (g.monotone le_sup_right))))
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ x := le_inf (h₁ x) (h₂ x)
  top :=
    ofISupLt (fun x ↦ if x = 0 then 0 else 1) (by simp) (by simp)
      (fun x y hxy ↦ by
        by_cases hy : y = 0
        · subst hy; simp [nonpos_iff_eq_zero.mp hxy]
        · simp [hy, unitInterval.le_one'])
      (fun x hx0 _ ↦ by
        simp only [hx0.ne', ↓reduceIte]
        refine le_antisymm ?_ (iSup₂_le fun _ _ ↦ unitInterval.le_one')
        obtain ⟨t, ht0, htx⟩ := exists_between hx0
        exact le_iSup₂_of_le t htx (by simp [ht0.ne']))
  le_top f x := by
    change f x ≤ if x = 0 then 0 else 1
    by_cases hx : x = 0 <;> simp [hx, unitInterval.le_one']
  bot :=
    ofISupLt (fun x ↦ if x = ⊤ then 1 else 0) (by simp) (by simp)
      (fun x y hxy ↦ by
        by_cases hx : x = ⊤
        · subst hx; simp [top_le_iff.mp hxy]
        · simp [hx])
      (fun x _ hxtop ↦ by
        simp only [hxtop.ne, ↓reduceIte]
        exact (le_antisymm (iSup₂_le fun t ht ↦ by
          rw [ite_eq_right (ht.trans hxtop).ne]) unitInterval.nonneg').symm)
  bot_le f x := by
    change (if x = ⊤ then 1 else 0) ≤ f x
    by_cases hx : x = ⊤ <;> simp [hx]
  sSup S :=
    ofISupLt (fun x ↦ if x = ⊤ then 1 else ⨆ f ∈ S, f x)
      (by
        simp only [ENNReal.zero_ne_top, ↓reduceIte, map_zero]
        exact le_antisymm (iSup₂_le fun _ _ ↦ le_rfl) unitInterval.nonneg')
      (by simp)
      (fun x y hxy ↦ by
        by_cases hy : y = ⊤
        · simp [hy, unitInterval.le_one']
        · have hx : x ≠ ⊤ := fun h ↦ hy (top_le_iff.mp (h ▸ hxy))
          simp only [hx, hy, ↓reduceIte]
          exact iSup₂_mono fun f _ ↦ f.monotone hxy)
      (fun x hx0 hxtop ↦ by
        simp only [hxtop.ne, ↓reduceIte]
        refine le_antisymm ?_ ?_
        · refine iSup₂_le fun f hf ↦ ?_
          rw [f.apply_eq_iSup_lt hx0 hxtop]
          refine iSup₂_le fun t ht ↦ le_iSup₂_of_le t ht ?_
          rw [ite_eq_right (ht.trans hxtop).ne]
          exact le_iSup₂_of_le f hf le_rfl
        · refine iSup₂_le fun t ht ↦ ?_
          rw [ite_eq_right (ht.trans hxtop).ne]
          exact iSup₂_mono fun f _ ↦ f.monotone ht.le)
  isLUB_sSup S := by
    refine ⟨fun f hf x ↦ ?_, fun g hg x ↦ ?_⟩
    · change f x ≤ if x = ⊤ then 1 else ⨆ h ∈ S, h x
      by_cases hx : x = ⊤
      · simp [hx]
      · simp only [hx, ↓reduceIte]
        exact le_iSup₂_of_le f hf le_rfl
    · change (if x = ⊤ then 1 else ⨆ h ∈ S, h x) ≤ g x
      by_cases hx : x = ⊤
      · simp [hx]
      · simp only [hx, ↓reduceIte]
        exact iSup₂_le fun f hf ↦ hg hf x
  sInf S :=
    ofISupLt
      (fun x ↦ if x = 0 then 0 else if x = ⊤ then 1 else
        ⨆ (t : ℝ≥0∞) (_ : t < x), ⨅ f ∈ S, f t)
      (by simp) (by simp)
      (fun x y hxy ↦ by
        by_cases hx0 : x = 0
        · simp [hx0]
        · by_cases hytop : y = ⊤
          · simp [hytop, unitInterval.le_one']
          · have hy0 : y ≠ 0 := fun h ↦ hx0 (nonpos_iff_eq_zero.mp (h ▸ hxy))
            have hxtop : x ≠ ⊤ := fun h ↦ hytop (top_le_iff.mp (h ▸ hxy))
            simp only [hx0, hxtop, hy0, hytop, ↓reduceIte]
            exact iSup_lt_mono_proof hxy)
      (fun x hx0 hxtop ↦ by
        simp only [hx0.ne', hxtop.ne, ↓reduceIte]
        refine le_antisymm ?_ ?_
        · refine iSup₂_le fun u hu ↦ ?_
          obtain ⟨t, hut, htx⟩ := exists_between hu
          have ht0 : t ≠ 0 := (lt_of_le_of_lt zero_le hut).ne'
          have httop : t ≠ ⊤ := (htx.trans hxtop).ne
          refine le_iSup₂_of_le t htx ?_
          simp only [ht0, httop, ↓reduceIte]
          exact le_iSup₂_of_le u hut le_rfl
        · refine iSup₂_le fun t ht ↦ ?_
          by_cases ht0 : t = 0
          · simp [ht0]
          · simp only [ht0, (ht.trans hxtop).ne, ↓reduceIte]
            exact iSup₂_le fun v hv ↦ le_iSup₂_of_le v (hv.trans ht) le_rfl)
  isGLB_sInf S := by
    refine ⟨fun f hf x ↦ ?_, fun g hg x ↦ ?_⟩
    · change (if x = 0 then 0 else if x = ⊤ then 1 else
        ⨆ (t : ℝ≥0∞) (_ : t < x), ⨅ h ∈ S, h t) ≤ f x
      by_cases hx0 : x = 0
      · simp [hx0]
      · by_cases hxtop : x = ⊤
        · simp [hxtop]
        · simp only [hx0, hxtop, ↓reduceIte]
          exact iSup₂_le fun t ht ↦
            (biInf_le (fun h : DistanceDistributionFun ↦ h t) hf).trans (f.monotone ht.le)
    · change g x ≤ (if x = 0 then 0 else if x = ⊤ then 1 else
        ⨆ (t : ℝ≥0∞) (_ : t < x), ⨅ h ∈ S, h t)
      by_cases hx0 : x = 0
      · simp [hx0]
      · by_cases hxtop : x = ⊤
        · simp [hxtop]
        · simp only [hx0, hxtop, ↓reduceIte]
          rw [g.apply_eq_iSup_lt (pos_iff_ne_zero.mpr hx0) (lt_top_iff_ne_top.mpr hxtop)]
          exact iSup₂_mono fun t _ ↦ le_iInf₂ fun f hf ↦ hg hf t

theorem bot_apply (x : ℝ≥0∞) :
    (⊥ : DistanceDistributionFun) x = if x = ⊤ then 1 else 0 := by
  rfl

@[simp]
theorem bot_apply_of_lt_top {x : ℝ≥0∞} (hx : x < ⊤) :
    (⊥ : DistanceDistributionFun) x = 0 := by
  rw [bot_apply, ite_eq_right hx.ne]

theorem top_apply (x : ℝ≥0∞) :
    (⊤ : DistanceDistributionFun) x = if x = 0 then 0 else 1 := by
  rfl

@[simp]
theorem top_apply_of_pos {x : ℝ≥0∞} (hx : 0 < x) :
    (⊤ : DistanceDistributionFun) x = 1 := by
  rw [top_apply, ite_eq_right hx.ne']

@[simp]
theorem sup_apply (f g : DistanceDistributionFun) (x : ℝ≥0∞) :
    (f ⊔ g) x = f x ⊔ g x := by
  rfl

@[simp]
theorem inf_apply (f g : DistanceDistributionFun) (x : ℝ≥0∞) :
    (f ⊓ g) x = f x ⊓ g x := by
  rfl

theorem sSup_apply (S : Set DistanceDistributionFun) (x : ℝ≥0∞) :
    sSup S x = if x = ⊤ then 1 else ⨆ f ∈ S, f x := by
  change (instCompleteLattice.sSup S) x = _
  rfl

theorem sSup_apply_of_lt_top (S : Set DistanceDistributionFun) {x : ℝ≥0∞} (hx : x < ⊤) :
    sSup S x = ⨆ f ∈ S, f x := by
  rw [sSup_apply, ite_eq_right hx.ne]

theorem iSup_apply_of_lt_top {ι : Sort*} (f : ι → DistanceDistributionFun) {x : ℝ≥0∞}
    (hx : x < ⊤) :
    (⨆ i, f i) x = ⨆ i, f i x := by
  rw [iSup, sSup_apply_of_lt_top _ hx, iSup_range]

theorem sInf_apply (S : Set DistanceDistributionFun) (x : ℝ≥0∞) :
    sInf S x = if x = 0 then 0 else if x = ⊤ then 1 else
      ⨆ (t : ℝ≥0∞) (_ : t < x), ⨅ f ∈ S, f t := by
  change (instCompleteLattice.sInf S) x = _
  rfl

theorem sInf_apply_of_pos_of_lt_top (S : Set DistanceDistributionFun) {x : ℝ≥0∞}
    (hx0 : 0 < x) (hxtop : x < ⊤) :
    sInf S x = ⨆ (t : ℝ≥0∞) (_ : t < x), ⨅ f ∈ S, f t := by
  rw [sInf_apply, ite_eq_right hx0.ne', ite_eq_right hxtop.ne]

end DistanceDistributionFun

end ProbabilityTheory
