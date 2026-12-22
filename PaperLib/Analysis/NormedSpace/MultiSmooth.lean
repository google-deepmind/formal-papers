module

public import PaperLib.Analysis.Normed.AbsoluteSum.UnitBallGeometry
public import PaperLib.Analysis.NormedSpace.Smoothness
public import PaperLib.Analysis.PolyhedralBanach.ExtremeContraction
public import Mathlib.Analysis.Normed.Lp.PiLp

import PaperLib.Analysis.NormedSpace.DualityMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Multi-Smoothness of Finite Order and Smooth Bounded Linear Operators

This module develops pointwise smoothness, $k$-smoothness, and multi-smoothness of finite order
in real normed spaces, together with the Sain--Paul--Mal--Ray characterization of smooth points in
spaces of bounded linear operators and explicit geometric witnesses on $\ell_1^2$ and
$\mathcal{B}(\ell_2^2)$.

For a nonzero vector $x$ in a real normed space $E$, `NormedSpace.IsSmoothPoint x` holds when
the set of unit-norm support functionals `BishopPhelpsBollobas.normingStates ℝ E x` is a
subsingleton (equivalently a singleton), `NormedSpace.IsKSmooth k x` holds when the real linear
span of `BishopPhelpsBollobas.normingStates ℝ E x` is finite-dimensional of dimension `k`, and
`NormedSpace.IsFiniteMultiSmooth x` holds when that span is finite-dimensional. Every
`normingStates ℝ E x` is an extreme subset of the closed dual unit ball, so the unique norming
state of a smooth point is an extreme point of $B_{E^*}$.

For a smooth bounded linear operator `T : X →L[ℝ] Y` attaining its norm at `x₀ : X`, the
Sain--Paul--Mal--Ray theorem (`[SPMR, Th. 3.3]`) shows that every norming state `y*` of `T x₀`
yields a rank-one tensor functional `ContinuousLinearMap.dualTensor y* x₀` in the norming states
of `T`, forcing `T.normAttainmentSet = {x₀, -x₀}`, `IsSmoothPoint (T x₀)`, preservation of
Birkhoff--James orthogonality at `x₀`, and `x₀ ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ`.

## Main declarations

* `NormedSpace.IsSmoothPoint`, `NormedSpace.IsKSmooth`, `NormedSpace.IsFiniteMultiSmooth`:
  pointwise smoothness, $k$-smoothness, and finite-order multi-smoothness for nonzero vectors,
  with `_def`/`_iff` characterizations, `isFiniteMultiSmooth_iff_exists_isKSmooth`,
  `isSmoothPoint_iff_isKSmooth_one`, and `isSmoothNorm_iff_forall_isSmoothPoint`.
* `NormedSpace.normingStates_isExtreme_closedBall`,
  `NormedSpace.IsSmoothPoint.normingState_mem_extremePoints`: extreme-subset preservation of
  norming states inside $B_{E^*}$.
* `LinearIsometryEquiv.isSmoothPoint_iff`, `LinearIsometryEquiv.isKSmooth_iff`,
  `LinearIsometryEquiv.isFiniteMultiSmooth_iff`: invariance under linear isometric equivalences.
* `ContinuousLinearMap.dualTensor`, `ContinuousLinearMap.dualTensor_mem_normingStates`,
  `ContinuousLinearMap.normAttainmentSet_eq_pair_of_isSmoothPoint`,
  `NormedSpace.IsSmoothPoint.apply_of_normAttainmentSet`,
  `NormedSpace.IsBirkhoffOrthogonal.apply_of_normAttainmentSet_of_isSmoothPoint`,
  `ContinuousLinearMap.mem_extremePoints_of_normAttainmentSet_subset_pair`:
  the Sain--Paul--Mal--Ray theorem and norm-attainment extreme-point criterion.
* `NormedSpace.isKSmooth_two_toLp_one_zero_piLp_one`,
  `NormedSpace.isSmoothPoint_toLp_one_one_piLp_one`,
  `NormedSpace.not_isFiniteMultiSmooth_zero_piLp_one`,
  `NormedSpace.rankOneProjPiLpTwo`, `NormedSpace.isSmoothPoint_rankOneProjPiLpTwo`,
  `NormedSpace.normAttainmentSet_rankOneProjPiLpTwo`,
  `NormedSpace.not_isSmoothPoint_id_piLpTwo`: concrete non-vacuity and sharpness witnesses on
  $\ell_1^2$ and $\mathcal{B}(\ell_2^2)$.

## References

* Arpita Mal, *An approximation problem in the space of bounded operators*, arXiv:2203.10266
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Metric Set PaperLib
open scoped InnerProductSpace Pointwise

namespace NormedSpace

/-! ### Smooth, $k$-smooth, and finite-order multi-smooth points -/

section MultiSmoothDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonzero vector `x : E` in a real normed space is a **smooth point** if its set of
unit-norm supporting functionals `BishopPhelpsBollobas.normingStates ℝ E x` is a subsingleton. -/
def IsSmoothPoint (x : E) : Prop :=
  x ≠ 0 ∧ (BishopPhelpsBollobas.normingStates ℝ E x).Subsingleton

/-- A nonzero vector `x : E` in a real normed space is **$k$-smooth** if the real linear span of
`BishopPhelpsBollobas.normingStates ℝ E x` is finite-dimensional and has dimension `k`. -/
def IsKSmooth (k : ℕ) (x : E) : Prop :=
  x ≠ 0 ∧
    FiniteDimensional ℝ (Submodule.span ℝ (BishopPhelpsBollobas.normingStates ℝ E x)) ∧
    Module.finrank ℝ (Submodule.span ℝ (BishopPhelpsBollobas.normingStates ℝ E x)) = k

/-- A nonzero vector `x : E` in a real normed space is **multi-smooth of finite order** if the
real linear span of `BishopPhelpsBollobas.normingStates ℝ E x` is finite-dimensional. -/
def IsFiniteMultiSmooth (x : E) : Prop :=
  x ≠ 0 ∧ FiniteDimensional ℝ (Submodule.span ℝ (BishopPhelpsBollobas.normingStates ℝ E x))

/-- Definitional equality for `NormedSpace.IsSmoothPoint`. -/
theorem isSmoothPoint_def (x : E) :
    IsSmoothPoint x = (x ≠ 0 ∧ (BishopPhelpsBollobas.normingStates ℝ E x).Subsingleton) :=
  rfl

/-- Unfolding characterization of `NormedSpace.IsSmoothPoint`. -/
@[simp, grind =]
theorem isSmoothPoint_iff {x : E} :
    IsSmoothPoint x ↔ x ≠ 0 ∧ (BishopPhelpsBollobas.normingStates ℝ E x).Subsingleton :=
  Iff.rfl

/-- Definitional equality for `NormedSpace.IsKSmooth`. -/
theorem isKSmooth_def (k : ℕ) (x : E) :
    IsKSmooth k x =
      (x ≠ 0 ∧
        FiniteDimensional ℝ (Submodule.span ℝ (BishopPhelpsBollobas.normingStates ℝ E x)) ∧
        Module.finrank ℝ (Submodule.span ℝ (BishopPhelpsBollobas.normingStates ℝ E x)) = k) :=
  rfl

/-- Unfolding characterization of `NormedSpace.IsKSmooth`. -/
@[simp, grind =]
theorem isKSmooth_iff {k : ℕ} {x : E} :
    IsKSmooth k x ↔
      x ≠ 0 ∧
        FiniteDimensional ℝ (Submodule.span ℝ (BishopPhelpsBollobas.normingStates ℝ E x)) ∧
        Module.finrank ℝ (Submodule.span ℝ (BishopPhelpsBollobas.normingStates ℝ E x)) = k :=
  Iff.rfl

/-- Definitional equality for `NormedSpace.IsFiniteMultiSmooth`. -/
theorem isFiniteMultiSmooth_def (x : E) :
    IsFiniteMultiSmooth x =
      (x ≠ 0 ∧ FiniteDimensional ℝ (Submodule.span ℝ (BishopPhelpsBollobas.normingStates ℝ E x))) :=
  rfl

/-- Unfolding characterization of `NormedSpace.IsFiniteMultiSmooth`. -/
@[simp, grind =]
theorem isFiniteMultiSmooth_iff {x : E} :
    IsFiniteMultiSmooth x ↔
      x ≠ 0 ∧ FiniteDimensional ℝ (Submodule.span ℝ (BishopPhelpsBollobas.normingStates ℝ E x)) :=
  Iff.rfl

/-- Every smooth point is nonzero. -/
theorem IsSmoothPoint.ne_zero {x : E} (hx : IsSmoothPoint x) : x ≠ 0 :=
  hx.1

/-- The set of norming states of a smooth point is a subsingleton. -/
theorem IsSmoothPoint.subsingleton {x : E} (hx : IsSmoothPoint x) :
    (BishopPhelpsBollobas.normingStates ℝ E x).Subsingleton :=
  hx.2

/-- Every $k$-smooth point is nonzero. -/
theorem IsKSmooth.ne_zero {k : ℕ} {x : E} (hx : IsKSmooth k x) : x ≠ 0 :=
  hx.1

/-- The span of norming states at a $k$-smooth point is finite-dimensional. -/
theorem IsKSmooth.span_finiteDimensional {k : ℕ} {x : E} (hx : IsKSmooth k x) :
    FiniteDimensional ℝ (Submodule.span ℝ (BishopPhelpsBollobas.normingStates ℝ E x)) :=
  hx.2.1

/-- The span of norming states at a $k$-smooth point has `finrank` equal to `k`. -/
theorem IsKSmooth.finrank_span {k : ℕ} {x : E} (hx : IsKSmooth k x) :
    Module.finrank ℝ (Submodule.span ℝ (BishopPhelpsBollobas.normingStates ℝ E x)) = k :=
  hx.2.2

/-- Every $k$-smooth point is multi-smooth of finite order. -/
theorem IsKSmooth.isFiniteMultiSmooth {k : ℕ} {x : E} (hx : IsKSmooth k x) :
    IsFiniteMultiSmooth x :=
  ⟨hx.1, hx.2.1⟩

/-- Every finite-order multi-smooth point is nonzero. -/
theorem IsFiniteMultiSmooth.ne_zero {x : E} (hx : IsFiniteMultiSmooth x) : x ≠ 0 :=
  hx.1

/-- The span of norming states at a finite-order multi-smooth point is finite-dimensional. -/
theorem IsFiniteMultiSmooth.span_finiteDimensional {x : E} (hx : IsFiniteMultiSmooth x) :
    FiniteDimensional ℝ (Submodule.span ℝ (BishopPhelpsBollobas.normingStates ℝ E x)) :=
  hx.2

/-- The zero vector is never a smooth point. -/
theorem not_isSmoothPoint_zero : ¬ IsSmoothPoint (0 : E) := by
  simp

/-- The zero vector is never $k$-smooth for any `k : ℕ`. -/
theorem not_isKSmooth_zero (k : ℕ) : ¬ IsKSmooth k (0 : E) := by
  simp

/-- The zero vector is never multi-smooth of finite order. -/
theorem not_isFiniteMultiSmooth_zero : ¬ IsFiniteMultiSmooth (0 : E) := by
  simp

/-- A vector is multi-smooth of finite order if and only if it is $k$-smooth for some `k : ℕ`. -/
theorem isFiniteMultiSmooth_iff_exists_isKSmooth {x : E} :
    IsFiniteMultiSmooth x ↔ ∃ k : ℕ, IsKSmooth k x :=
  ⟨fun h ↦ ⟨_, h.1, h.2, rfl⟩, fun ⟨_, hx, hfd, _⟩ ↦ ⟨hx, hfd⟩⟩

/-- Every smooth point admits a unique unit-norm supporting functional. -/
theorem IsSmoothPoint.existsUnique_normingState {x : E} (hx : IsSmoothPoint x) :
    ∃! f : StrongDual ℝ E, f ∈ BishopPhelpsBollobas.normingStates ℝ E x := by
  obtain ⟨f₀, hf₀⟩ := BishopPhelpsBollobas.normingStates_nonempty_of_norm_ne_zero (𝕜 := ℝ)
    (norm_ne_zero_iff.mpr hx.1)
  exact ⟨f₀, hf₀, fun g hg ↦ hx.2 hg hf₀⟩

/-- The unique unit-norm supporting functional at a smooth point `x`. -/
noncomputable def IsSmoothPoint.normingState {x : E} (hx : IsSmoothPoint x) : StrongDual ℝ E :=
  hx.existsUnique_normingState.choose

/-- Definitional equality for `IsSmoothPoint.normingState`. -/
theorem IsSmoothPoint.normingState_def {x : E} (hx : IsSmoothPoint x) :
    hx.normingState = hx.existsUnique_normingState.choose :=
  rfl

/-- The canonical norming state of a smooth point belongs to `normingStates ℝ E x`. -/
theorem IsSmoothPoint.normingState_mem_normingStates {x : E} (hx : IsSmoothPoint x) :
    hx.normingState ∈ BishopPhelpsBollobas.normingStates ℝ E x :=
  hx.existsUnique_normingState.choose_spec.1

/-- Any norming state of a smooth point equals `hx.normingState`. -/
theorem IsSmoothPoint.eq_normingState {x : E} (hx : IsSmoothPoint x) {f : StrongDual ℝ E}
    (hf : f ∈ BishopPhelpsBollobas.normingStates ℝ E x) : f = hx.normingState :=
  hx.existsUnique_normingState.choose_spec.2 f hf

/-- The canonical norming state of a smooth point has operator norm `1`. -/
@[simp]
theorem IsSmoothPoint.norm_normingState {x : E} (hx : IsSmoothPoint x) : ‖hx.normingState‖ = 1 :=
  (BishopPhelpsBollobas.mem_normingStates_iff.mp hx.normingState_mem_normingStates).1

/-- Evaluating the canonical norming state of a smooth point `x` at `x` gives `‖x‖`. -/
@[simp]
theorem IsSmoothPoint.normingState_apply_self {x : E} (hx : IsSmoothPoint x) :
    hx.normingState x = ‖x‖ :=
  (BishopPhelpsBollobas.mem_normingStates_iff.mp hx.normingState_mem_normingStates).2

/-- A $k$-smooth point has smoothness order at least `1`. -/
theorem IsKSmooth.one_le {k : ℕ} {x : E} (hx : IsKSmooth k x) : 1 ≤ k := by
  by_contra! hk
  have hk0 : k = 0 := by omega
  obtain ⟨f₀, hf₀⟩ := BishopPhelpsBollobas.normingStates_nonempty_of_norm_ne_zero (𝕜 := ℝ)
    (norm_ne_zero_iff.mpr hx.1)
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ by
    have h1 := (BishopPhelpsBollobas.mem_normingStates_iff.mp hf₀).1
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have : FiniteDimensional ℝ (Submodule.span ℝ (BishopPhelpsBollobas.normingStates ℝ E x)) :=
    hx.2.1
  have hbot : Submodule.span ℝ (BishopPhelpsBollobas.normingStates ℝ E x) = ⊥ :=
    Submodule.finrank_eq_zero.mp (hx.2.2.trans hk0)
  have hmem : f₀ ∈ (⊥ : Submodule ℝ (StrongDual ℝ E)) :=
    hbot ▸ Submodule.subset_span hf₀
  rw [Submodule.mem_bot] at hmem
  exact hf₀_ne hmem

/-- No vector is $0$-smooth. -/
theorem not_isKSmooth_zero_order (x : E) : ¬ IsKSmooth 0 x :=
  fun hx ↦ by linarith [hx.one_le]

/-- A vector is a smooth point if and only if it is $1$-smooth. -/
theorem isSmoothPoint_iff_isKSmooth_one {x : E} :
    IsSmoothPoint x ↔ IsKSmooth 1 x := by
  constructor
  · intro hx
    obtain ⟨f₀, hf₀, huniq⟩ := hx.existsUnique_normingState
    have hset : BishopPhelpsBollobas.normingStates ℝ E x = {f₀} := by
      ext f
      exact ⟨fun hf ↦ Set.mem_singleton_iff.mpr (huniq f hf),
        fun hf ↦ Set.mem_singleton_iff.mp hf ▸ hf₀⟩
    have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ by
      have h1 := (BishopPhelpsBollobas.mem_normingStates_iff.mp hf₀).1
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    refine ⟨hx.1, ?_, ?_⟩
    · rw [hset]
      infer_instance
    · rw [hset, finrank_span_singleton hf₀_ne]
  · rintro ⟨hx0, hfd, hrk⟩
    refine ⟨hx0, fun f₁ hf₁ f₂ hf₂ ↦ ?_⟩
    have : FiniteDimensional ℝ (Submodule.span ℝ (BishopPhelpsBollobas.normingStates ℝ E x)) :=
      hfd
    let W := Submodule.span ℝ (BishopPhelpsBollobas.normingStates ℝ E x)
    let v₁ : W := ⟨f₁, Submodule.subset_span hf₁⟩
    let v₂ : W := ⟨f₂, Submodule.subset_span hf₂⟩
    have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ by
      have h1 := (BishopPhelpsBollobas.mem_normingStates_iff.mp hf₁).1
      have hf10 : f₁ = 0 := congrArg Subtype.val h0
      rw [hf10, norm_zero] at h1
      exact zero_ne_one h1
    have hspan_top : Submodule.span ℝ ({v₁} : Set W) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton hv₁_ne, hrk]
    have hv₂_mem : v₂ ∈ Submodule.span ℝ ({v₁} : Set W) := hspan_top ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv₂_mem
    have hcf : c • f₁ = f₂ := congrArg Subtype.val hc
    have hev := DFunLike.congr_fun hcf x
    rw [smul_apply, smul_eq_mul] at hev
    have h1x : f₁ x = ‖x‖ := by
      simpa using (BishopPhelpsBollobas.mem_normingStates_iff.mp hf₁).2
    have h2x : f₂ x = ‖x‖ := by
      simpa using (BishopPhelpsBollobas.mem_normingStates_iff.mp hf₂).2
    rw [h1x, h2x] at hev
    have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    have hc1 : c = 1 := mul_right_cancel₀ hxn (by simpa using hev)
    rw [← hcf, hc1, one_smul]

/-- Every smooth point is multi-smooth of finite order. -/
theorem IsSmoothPoint.isFiniteMultiSmooth {x : E} (hx : IsSmoothPoint x) :
    IsFiniteMultiSmooth x :=
  (isSmoothPoint_iff_isKSmooth_one.mp hx).isFiniteMultiSmooth

end MultiSmoothDefs

section BridgesAndScaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rescaling a nonzero vector by `‖x‖` maps `normingStates ℝ E x` into `TauCeti.dualitySet ℝ x`. -/
theorem smul_mem_dualitySet_iff_mem_normingStates {x : E} (hx : x ≠ 0) {g : StrongDual ℝ E} :
    ‖x‖ • g ∈ TauCeti.dualitySet ℝ x ↔ g ∈ BishopPhelpsBollobas.normingStates ℝ E x := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [TauCeti.mem_dualitySet_iff, BishopPhelpsBollobas.mem_normingStates_iff]
  simp only [smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg hx_pos.le,
    RCLike.ofReal_real_eq_id, id_eq]
  constructor
  · rintro ⟨hfx, hfn⟩
    have hg1 : ‖g‖ = 1 := mul_left_cancel₀ hx_pos.ne' (by simpa using hfn)
    have hgx : g x = ‖x‖ := mul_left_cancel₀ hx_pos.ne' (by simpa [sq] using hfx)
    exact ⟨hg1, hgx⟩
  · rintro ⟨hg1, hgx⟩
    exact ⟨by rw [hgx, sq], by rw [hg1, mul_one]⟩

/-- Rescaling by `‖x‖⁻¹` maps `TauCeti.dualitySet ℝ x` into `normingStates ℝ E x`. -/
theorem inv_norm_smul_mem_normingStates_iff_mem_dualitySet {x : E} (hx : x ≠ 0)
    {f : StrongDual ℝ E} :
    ‖x‖⁻¹ • f ∈ BishopPhelpsBollobas.normingStates ℝ E x ↔ f ∈ TauCeti.dualitySet ℝ x := by
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simpa [smul_smul, mul_inv_cancel₀ hxn] using
    (smul_mem_dualitySet_iff_mem_normingStates hx (g := ‖x‖⁻¹ • f)).symm

/-- A vector `x : E` is a smooth point if and only if `x ≠ 0` and `TauCeti.dualitySet ℝ x` is a
subsingleton. -/
theorem isSmoothPoint_iff_ne_zero_and_dualitySet_subsingleton {x : E} :
    IsSmoothPoint x ↔ x ≠ 0 ∧ (TauCeti.dualitySet ℝ x).Subsingleton := by
  refine and_congr_right fun hx ↦ ?_
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  constructor
  · intro hsub f₁ hf₁ f₂ hf₂
    have h1 := (inv_norm_smul_mem_normingStates_iff_mem_dualitySet hx).mpr hf₁
    have h2 := (inv_norm_smul_mem_normingStates_iff_mem_dualitySet hx).mpr hf₂
    exact smul_right_injective (StrongDual ℝ E) (inv_ne_zero hxn) (hsub h1 h2)
  · intro hsub g₁ hg₁ g₂ hg₂
    have h1 := (smul_mem_dualitySet_iff_mem_normingStates hx).mpr hg₁
    have h2 := (smul_mem_dualitySet_iff_mem_normingStates hx).mpr hg₂
    exact smul_right_injective (StrongDual ℝ E) hxn (hsub h1 h2)

/-- A real normed space has a smooth norm if and only if every nonzero vector is a smooth point. -/
theorem isSmoothNorm_iff_forall_isSmoothPoint :
    IsSmoothNorm E ↔ ∀ x : E, x ≠ 0 → IsSmoothPoint x := by
  rw [isSmoothNorm_iff_existsUnique_unit_dual]
  refine forall₂_congr fun x hx ↦ ?_
  rw [isSmoothPoint_iff]
  have hne : (BishopPhelpsBollobas.normingStates ℝ E x).Nonempty :=
    BishopPhelpsBollobas.normingStates_nonempty_of_norm_ne_zero (𝕜 := ℝ)
      (norm_ne_zero_iff.mpr hx)
  constructor
  · rintro ⟨f₀, hf₀, huniq⟩
    refine ⟨hx, fun g₁ hg₁ g₂ hg₂ ↦ ?_⟩
    rw [BishopPhelpsBollobas.mem_normingStates_iff] at hg₁ hg₂
    exact (huniq g₁ (by simpa using hg₁)).trans (huniq g₂ (by simpa using hg₂)).symm
  · rintro ⟨_, hsub⟩
    obtain ⟨f₀, hf₀⟩ := hne
    refine ⟨f₀, ?_, fun g hg ↦ ?_⟩
    · simpa [BishopPhelpsBollobas.mem_normingStates_iff] using hf₀
    · exact hsub ((BishopPhelpsBollobas.mem_normingStates_iff).mpr (by simpa using hg)) hf₀

/-- Every nonzero vector in a smooth normed space is a smooth point. -/
theorem IsSmoothNorm.isSmoothPoint [IsSmoothNorm E] {x : E} (hx : x ≠ 0) : IsSmoothPoint x :=
  isSmoothNorm_iff_forall_isSmoothPoint.mp ‹_› x hx

/-- On the unit sphere, `NormedSpace.IsSmoothPoint` coincides with
`BishopPhelpsBollobas.IsSmoothPoint`. -/
theorem isSmoothPoint_and_norm_eq_one_iff_bishopPhelpsBollobas {x : E} :
    (IsSmoothPoint x ∧ ‖x‖ = 1) ↔ BishopPhelpsBollobas.IsSmoothPoint ℝ E x := by
  rw [BishopPhelpsBollobas.isSmoothPoint_iff_subsingleton, mem_sphere_zero_iff_norm,
    isSmoothPoint_iff]
  refine ⟨fun ⟨⟨_, hsub⟩, hn⟩ ↦ ⟨hn, hsub⟩, fun ⟨hn, hsub⟩ ↦ ⟨⟨fun h0 ↦ ?_, hsub⟩, hn⟩⟩
  rw [h0, norm_zero] at hn
  exact zero_ne_one hn

/-- Positive scaling leaves `BishopPhelpsBollobas.normingStates ℝ E x` unchanged. -/
theorem normingStates_smul_of_pos {x : E} {c : ℝ} (hc : 0 < c) :
    BishopPhelpsBollobas.normingStates ℝ E (c • x) =
      BishopPhelpsBollobas.normingStates ℝ E x := by
  ext f
  simp only [BishopPhelpsBollobas.mem_normingStates_iff, map_smul, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg hc.le, RCLike.ofReal_real_eq_id, id_eq]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ mul_left_cancel₀ hc.ne' h, fun h ↦ by rw [h]⟩

/-- Negating a vector negates its set of norming states. -/
theorem normingStates_neg (x : E) :
    BishopPhelpsBollobas.normingStates ℝ E (-x) =
      -BishopPhelpsBollobas.normingStates ℝ E x := by
  ext f
  simp only [Set.mem_neg, BishopPhelpsBollobas.mem_normingStates_iff, norm_neg, map_neg,
    neg_apply]

/-- Scaling by any nonzero real scalar preserves the linear span of `normingStates ℝ E x`. -/
theorem span_normingStates_smul {x : E} {c : ℝ} (hc : c ≠ 0) :
    Submodule.span ℝ (BishopPhelpsBollobas.normingStates ℝ E (c • x)) =
      Submodule.span ℝ (BishopPhelpsBollobas.normingStates ℝ E x) := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have hpos : 0 < -c := neg_pos.mpr hneg
    have hsm : c • x = -((-c) • x) := by rw [neg_smul, neg_neg]
    rw [hsm, normingStates_neg, normingStates_smul_of_pos hpos, Submodule.span_neg]
  · rw [normingStates_smul_of_pos hpos]

/-- Scaling by a nonzero real scalar preserves and reflects `IsSmoothPoint`. -/
theorem isSmoothPoint_smul_iff {x : E} {c : ℝ} (hc : c ≠ 0) :
    IsSmoothPoint (c • x) ↔ IsSmoothPoint x := by
  have hne : c • x ≠ 0 ↔ x ≠ 0 := by simp [hc]
  rw [isSmoothPoint_iff, isSmoothPoint_iff, hne]
  refine and_congr_right fun _ ↦ ?_
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have hsm : c • x = -((-c) • x) := by rw [neg_smul, neg_neg]
    rw [hsm, normingStates_neg, normingStates_smul_of_pos (neg_pos.mpr hneg)]
    exact ⟨fun h f₁ hf₁ f₂ hf₂ ↦ neg_inj.mp (h (Set.neg_mem_neg.mpr hf₁) (Set.neg_mem_neg.mpr hf₂)),
      fun h f₁ hf₁ f₂ hf₂ ↦ neg_inj.mp (h hf₁ hf₂)⟩
  · rw [normingStates_smul_of_pos hpos]

/-- Scaling by a nonzero real scalar preserves and reflects `IsKSmooth k`. -/
theorem isKSmooth_smul_iff {k : ℕ} {x : E} {c : ℝ} (hc : c ≠ 0) :
    IsKSmooth k (c • x) ↔ IsKSmooth k x := by
  have hne : c • x ≠ 0 ↔ x ≠ 0 := by simp [hc]
  rw [isKSmooth_iff, isKSmooth_iff, hne, span_normingStates_smul hc]

/-- Scaling by a nonzero real scalar preserves and reflects `IsFiniteMultiSmooth`. -/
theorem isFiniteMultiSmooth_smul_iff {x : E} {c : ℝ} (hc : c ≠ 0) :
    IsFiniteMultiSmooth (c • x) ↔ IsFiniteMultiSmooth x := by
  have hne : c • x ≠ 0 ↔ x ≠ 0 := by simp [hc]
  rw [isFiniteMultiSmooth_iff, isFiniteMultiSmooth_iff, hne, span_normingStates_smul hc]

end BridgesAndScaling

section ExtremeSubsetSeminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- For every `x : E`, `BishopPhelpsBollobas.normingStates ℝ E x` is an extreme subset of the
closed dual unit ball `Metric.closedBall (0 : StrongDual ℝ E) 1`. -/
theorem normingStates_isExtreme_closedBall (x : E) :
    IsExtreme ℝ (Metric.closedBall (0 : StrongDual ℝ E) 1)
      (BishopPhelpsBollobas.normingStates ℝ E x) := by
  refine ⟨fun f hf ↦ ?_, fun f₁ hf₁ f₂ hf₂ f hf hfseg ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right,
      (BishopPhelpsBollobas.mem_normingStates_iff.mp hf).1]
  · rw [BishopPhelpsBollobas.mem_normingStates_iff] at hf ⊢
    rw [Metric.mem_closedBall, dist_zero_right] at hf₁ hf₂
    rcases hfseg with ⟨a, b, ha, hb, hab, hcomb⟩
    have hnorm₁ : ‖f₁‖ = 1 := by
      have htri : 1 ≤ a * ‖f₁‖ + b * ‖f₂‖ := by
        calc (1 : ℝ) = ‖f‖ := hf.1.symm
          _ = ‖a • f₁ + b • f₂‖ := by rw [hcomb]
          _ ≤ ‖a • f₁‖ + ‖b • f₂‖ := norm_add_le _ _
          _ = a * ‖f₁‖ + b * ‖f₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
      nlinarith
    have hle₁ : f₁ x ≤ ‖x‖ :=
      (le_abs_self (f₁ x)).trans <| by
        simpa [Real.norm_eq_abs] using (f₁.le_opNorm x).trans
          (mul_le_of_le_one_left (norm_nonneg x) hf₁)
    have hle₂ : f₂ x ≤ ‖x‖ :=
      (le_abs_self (f₂ x)).trans <| by
        simpa [Real.norm_eq_abs] using (f₂.le_opNorm x).trans
          (mul_le_of_le_one_left (norm_nonneg x) hf₂)
    have hfx : f x = ‖x‖ := by simpa using hf.2
    have hev : a * f₁ x + b * f₂ x = ‖x‖ := by
      have h := DFunLike.congr_fun hcomb x
      simpa [add_apply, smul_apply, smul_eq_mul, hfx] using h
    have h1eq : f₁ x = ‖x‖ := by
      by_contra hne
      have hlt : f₁ x < ‖x‖ := lt_of_le_of_ne hle₁ hne
      have h1 : a * f₁ x < a * ‖x‖ := mul_lt_mul_of_pos_left hlt ha
      have h2 : b * f₂ x ≤ b * ‖x‖ := mul_le_mul_of_nonneg_left hle₂ hb.le
      have hsum : a * ‖x‖ + b * ‖x‖ = ‖x‖ := by rw [← add_mul, hab, one_mul]
      linarith
    refine ⟨hnorm₁, ?_⟩
    simpa using h1eq

/-- Extreme points of `BishopPhelpsBollobas.normingStates ℝ E x` are extreme points of the closed
dual unit ball `Metric.closedBall (0 : StrongDual ℝ E) 1`. -/
theorem extremePoints_normingStates_subset (x : E) :
    (BishopPhelpsBollobas.normingStates ℝ E x).extremePoints ℝ ⊆
      (Metric.closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ :=
  (normingStates_isExtreme_closedBall x).extremePoints_subset_extremePoints

/-- The extreme points of `BishopPhelpsBollobas.normingStates ℝ E x` are precisely the norming
states of `x` that are extreme points of the closed dual unit ball. -/
theorem extremePoints_normingStates_eq (x : E) :
    (BishopPhelpsBollobas.normingStates ℝ E x).extremePoints ℝ =
      BishopPhelpsBollobas.normingStates ℝ E x ∩
        (Metric.closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ :=
  (normingStates_isExtreme_closedBall x).extremePoints_eq

end ExtremeSubsetSeminormed

section ExtremeSubsetNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a smooth point `x : E`, any functional in `BishopPhelpsBollobas.normingStates ℝ E x` is an
extreme point of `Metric.closedBall (0 : StrongDual ℝ E) 1`. -/
theorem IsSmoothPoint.mem_extremePoints_closedBall_of_mem_normingStates {x : E}
    (hx : IsSmoothPoint x) {f : StrongDual ℝ E}
    (hf : f ∈ BishopPhelpsBollobas.normingStates ℝ E x) :
    f ∈ (Metric.closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ := by
  have hset : BishopPhelpsBollobas.normingStates ℝ E x = {f} := by
    ext g
    exact ⟨fun hg ↦ Set.mem_singleton_iff.mpr (hx.2 hg hf),
      fun hg ↦ Set.mem_singleton_iff.mp hg ▸ hf⟩
  exact extremePoints_normingStates_subset x (by simp [hset])

/-- At a smooth point `x : E`, its unique norming state `hx.normingState` is an extreme point of
`Metric.closedBall (0 : StrongDual ℝ E) 1`. -/
theorem IsSmoothPoint.normingState_mem_extremePoints {x : E} (hx : IsSmoothPoint x) :
    hx.normingState ∈ (Metric.closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ :=
  hx.mem_extremePoints_closedBall_of_mem_normingStates hx.normingState_mem_normingStates

end ExtremeSubsetNormed

end NormedSpace

namespace LinearIsometryEquiv

section Invariance

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def dualPrecompEquiv (e : E ≃ₗᵢ[ℝ] F) : StrongDual ℝ F ≃ₗ[ℝ] StrongDual ℝ E where
  toFun g := g.comp (e : E →L[ℝ] F)
  invFun f := f.comp (e.symm : F →L[ℝ] E)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv g := by ext; simp
  right_inv f := by ext; simp

private lemma dualPrecompEquiv_image_normingStates (e : E ≃ₗᵢ[ℝ] F) (x : E) :
    dualPrecompEquiv e '' BishopPhelpsBollobas.normingStates ℝ F (e x) =
      BishopPhelpsBollobas.normingStates ℝ E x := by
  ext f
  simp only [Set.mem_image]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact (BishopPhelpsBollobas.comp_mem_normingStates_iff e).mpr hg
  · intro hf
    refine ⟨f.comp (e.symm : F →L[ℝ] E), ?_, by ext; simp [dualPrecompEquiv]⟩
    exact (BishopPhelpsBollobas.comp_mem_normingStates_iff e.symm (x := e x) (g := f)).mpr
      (by simpa using hf)

private noncomputable def spanNormingStatesEquiv (e : E ≃ₗᵢ[ℝ] F) (x : E) :
    Submodule.span ℝ (BishopPhelpsBollobas.normingStates ℝ F (e x)) ≃ₗ[ℝ]
      Submodule.span ℝ (BishopPhelpsBollobas.normingStates ℝ E x) :=
  (Submodule.equivMapOfInjective (dualPrecompEquiv e).toLinearMap
    (dualPrecompEquiv e).injective _).trans <|
    LinearEquiv.ofEq _ _ (by
      rw [← Submodule.span_image]
      exact congrArg (Submodule.span ℝ) (dualPrecompEquiv_image_normingStates e x))

/-- Linear isometric equivalences preserve and reflect `NormedSpace.IsFiniteMultiSmooth`. -/
theorem isFiniteMultiSmooth_iff (e : E ≃ₗᵢ[ℝ] F) {x : E} :
    NormedSpace.IsFiniteMultiSmooth (e x) ↔ NormedSpace.IsFiniteMultiSmooth x := by
  have hne : e x ≠ 0 ↔ x ≠ 0 := e.injective.ne_iff' (map_zero e)
  rw [NormedSpace.isFiniteMultiSmooth_iff, NormedSpace.isFiniteMultiSmooth_iff, hne]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : FiniteDimensional ℝ (Submodule.span ℝ (BishopPhelpsBollobas.normingStates ℝ F (e x))) :=
      h
    exact Module.Finite.equiv (spanNormingStatesEquiv e x)
  · have : FiniteDimensional ℝ (Submodule.span ℝ (BishopPhelpsBollobas.normingStates ℝ E x)) :=
      h
    exact Module.Finite.equiv (spanNormingStatesEquiv e x).symm

/-- Linear isometric equivalences preserve and reflect `NormedSpace.IsKSmooth`. -/
theorem isKSmooth_iff (e : E ≃ₗᵢ[ℝ] F) {k : ℕ} {x : E} :
    NormedSpace.IsKSmooth k (e x) ↔ NormedSpace.IsKSmooth k x := by
  have hne : e x ≠ 0 ↔ x ≠ 0 := e.injective.ne_iff' (map_zero e)
  rw [NormedSpace.isKSmooth_iff, NormedSpace.isKSmooth_iff, hne]
  refine and_congr_right fun _ ↦ and_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ ?_
  · have : FiniteDimensional ℝ (Submodule.span ℝ (BishopPhelpsBollobas.normingStates ℝ F (e x))) :=
      h
    exact Module.Finite.equiv (spanNormingStatesEquiv e x)
  · have : FiniteDimensional ℝ (Submodule.span ℝ (BishopPhelpsBollobas.normingStates ℝ E x)) :=
      h
    exact Module.Finite.equiv (spanNormingStatesEquiv e x).symm
  · rw [(spanNormingStatesEquiv e x).finrank_eq]

/-- Linear isometric equivalences preserve and reflect `NormedSpace.IsSmoothPoint`. -/
theorem isSmoothPoint_iff (e : E ≃ₗᵢ[ℝ] F) {x : E} :
    NormedSpace.IsSmoothPoint (e x) ↔ NormedSpace.IsSmoothPoint x := by
  simp only [NormedSpace.isSmoothPoint_iff_isKSmooth_one, e.isKSmooth_iff]

end Invariance

end LinearIsometryEquiv

/-! ### Rank-one tensor functionals and the Sain--Paul--Mal--Ray theorem -/

namespace ContinuousLinearMap

section DualTensor

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The rank-one tensor functional `y* ⊗ x : StrongDual 𝕜 (X →L[𝕜] Y)` acting by
`(y* ⊗ x) A = y* (A x)`. -/
noncomputable def dualTensor (yStar : StrongDual 𝕜 Y) (x : X) : StrongDual 𝕜 (X →L[𝕜] Y) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ yStar (A x)
      map_add' := fun A B ↦ by simp
      map_smul' := fun c A ↦ by simp }
    (‖yStar‖ * ‖x‖)
    fun A ↦ by
      calc ‖yStar (A x)‖ ≤ ‖yStar‖ * ‖A x‖ := yStar.le_opNorm (A x)
        _ ≤ ‖yStar‖ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg _)
        _ = ‖yStar‖ * ‖x‖ * ‖A‖ := by ring

/-- Definitional equality for `ContinuousLinearMap.dualTensor`. -/
theorem dualTensor_def (yStar : StrongDual 𝕜 Y) (x : X) :
    dualTensor yStar x =
      LinearMap.mkContinuous
        { toFun := fun A ↦ yStar (A x)
          map_add' := fun A B ↦ by simp
          map_smul' := fun c A ↦ by simp }
        (‖yStar‖ * ‖x‖)
        fun A ↦ by
          calc ‖yStar (A x)‖ ≤ ‖yStar‖ * ‖A x‖ := yStar.le_opNorm (A x)
            _ ≤ ‖yStar‖ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg _)
            _ = ‖yStar‖ * ‖x‖ * ‖A‖ := by ring :=
  rfl

/-- Evaluation formula for `ContinuousLinearMap.dualTensor`. -/
@[simp, grind =]
theorem dualTensor_apply (yStar : StrongDual 𝕜 Y) (x : X) (A : X →L[𝕜] Y) :
    dualTensor yStar x A = yStar (A x) :=
  rfl

/-- Operator norm upper bound for `ContinuousLinearMap.dualTensor`. -/
theorem norm_dualTensor_le (yStar : StrongDual 𝕜 Y) (x : X) :
    ‖dualTensor yStar x‖ ≤ ‖yStar‖ * ‖x‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg yStar) (norm_nonneg x)) _

end DualTensor

section DualTensorNorm

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Exact operator norm of `ContinuousLinearMap.dualTensor y* x`. -/
theorem norm_dualTensor (yStar : StrongDual 𝕜 Y) (x : X) :
    ‖dualTensor yStar x‖ = ‖yStar‖ * ‖x‖ := by
  refine le_antisymm (norm_dualTensor_le yStar x) ?_
  rcases eq_or_lt_of_le (norm_nonneg x) with hx | hx
  · rw [← hx, mul_zero]
    exact norm_nonneg _
  · obtain ⟨f, hf1, hfx⟩ := exists_dual_vector 𝕜 x hx.ne'
    have hbound : ‖yStar‖ ≤ ‖dualTensor yStar x‖ / ‖x‖ := by
      refine yStar.opNorm_le_bound (by positivity) fun y ↦ ?_
      let A : X →L[𝕜] Y := f.smulRight y
      have hAnorm : ‖A‖ ≤ ‖y‖ := by
        simp [A, hf1]
      have hcalc : ‖x‖ * ‖yStar y‖ ≤ ‖dualTensor yStar x‖ * ‖y‖ := by
        calc
          ‖x‖ * ‖yStar y‖ = ‖(‖x‖ : 𝕜) * yStar y‖ := by
            rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hx.le]
          _ = ‖dualTensor yStar x A‖ := by simp [A, hfx]
          _ ≤ ‖dualTensor yStar x‖ * ‖A‖ := (dualTensor yStar x).le_opNorm A
          _ ≤ ‖dualTensor yStar x‖ * ‖y‖ :=
            mul_le_mul_of_nonneg_left hAnorm (norm_nonneg _)
      rw [div_mul_eq_mul_div, le_div_iff₀ hx, mul_comm ‖yStar y‖ ‖x‖]
      exact hcalc
    exact (le_div_iff₀ hx).mp hbound

/-- Every norming state `y*` of `T x₀` at a norm-attaining unit vector `x₀ ∈ T.normAttainmentSet`
induces a norming state `dualTensor y* x₀` of `T`. -/
theorem dualTensor_mem_normingStates {T : X →L[𝕜] Y} {x₀ : X} (hx₀ : x₀ ∈ T.normAttainmentSet)
    {yStar : StrongDual 𝕜 Y} (hyStar : yStar ∈ BishopPhelpsBollobas.normingStates 𝕜 Y (T x₀)) :
    dualTensor yStar x₀ ∈ BishopPhelpsBollobas.normingStates 𝕜 (X →L[𝕜] Y) T := by
  obtain ⟨hx₀_norm, hx₀_att⟩ := (mem_normAttainmentSet_iff T).mp hx₀
  obtain ⟨hy_norm, hy_att⟩ := BishopPhelpsBollobas.mem_normingStates_iff.mp hyStar
  rw [BishopPhelpsBollobas.mem_normingStates_iff]
  exact ⟨by rw [norm_dualTensor, hy_norm, hx₀_norm, mul_one], by simp [hy_att, hx₀_att]⟩

end DualTensorNorm

section SainPaulMalRay

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma eq_zero_of_forall_strongDual_apply_eq_zero {z : X}
    (hz : ∀ f : StrongDual ℝ X, f z = 0) : z = 0 := by
  by_contra hne
  obtain ⟨f, _, hfz⟩ := exists_dual_vector ℝ z (norm_ne_zero_iff.mpr hne)
  rw [hz f] at hfz
  exact norm_ne_zero_iff.mpr hne hfz.symm

/-- **Sain--Paul--Mal--Ray norm-attainment pair theorem**: if `T : X →L[ℝ] Y`
is a smooth point and `x₀ ∈ T.normAttainmentSet`, then `T.normAttainmentSet = {x₀, -x₀}`. -/
theorem normAttainmentSet_eq_pair_of_isSmoothPoint {T : X →L[ℝ] Y}
    (hT : NormedSpace.IsSmoothPoint T) {x₀ : X} (hx₀ : x₀ ∈ T.normAttainmentSet) :
    T.normAttainmentSet = {x₀, -x₀} := by
  ext x₁
  refine ⟨fun hx₁ ↦ ?_, ?_⟩
  · have hT_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT.1
    obtain ⟨_, hx₀_att⟩ := (mem_normAttainmentSet_iff T).mp hx₀
    obtain ⟨hx₁_norm, hx₁_att⟩ := (mem_normAttainmentSet_iff T).mp hx₁
    obtain ⟨y₀, hy₀⟩ := BishopPhelpsBollobas.normingStates_nonempty_of_norm_ne_zero (𝕜 := ℝ)
      (by rw [hx₀_att]; exact hT_pos.ne')
    obtain ⟨y₁, hy₁⟩ := BishopPhelpsBollobas.normingStates_nonempty_of_norm_ne_zero (𝕜 := ℝ)
      (by rw [hx₁_att]; exact hT_pos.ne')
    have hΦ₀ := dualTensor_mem_normingStates hx₀ hy₀
    have hΦ₁ := dualTensor_mem_normingStates hx₁ hy₁
    have hΦeq : dualTensor y₀ x₀ = dualTensor y₁ x₁ := hT.2 hΦ₀ hΦ₁
    have hy₀_att : y₀ (T x₀) = ‖T‖ := by
      simpa [hx₀_att] using (BishopPhelpsBollobas.mem_normingStates_iff.mp hy₀).2
    let c : ℝ := y₁ (T x₀) / ‖T‖
    have hdual_zero : ∀ f : StrongDual ℝ X, f (x₀ - c • x₁) = 0 := fun f ↦ by
      have happ := DFunLike.congr_fun hΦeq (f.smulRight (T x₀))
      simp only [dualTensor_apply, smulRight_apply, map_smul, smul_eq_mul, hy₀_att] at happ
      rw [map_sub, map_smul, smul_eq_mul]
      have hdiv : y₁ (T x₀) / ‖T‖ * f x₁ = f x₀ := by
        calc
          y₁ (T x₀) / ‖T‖ * f x₁ = (f x₁ * y₁ (T x₀)) / ‖T‖ := by ring
          _ = (f x₀ * ‖T‖) / ‖T‖ := by rw [← happ]
          _ = f x₀ := mul_div_cancel_right₀ (f x₀) hT_pos.ne'
      dsimp [c]
      linarith
    have hx_eq : x₀ = c • x₁ :=
      sub_eq_zero.mp (eq_zero_of_forall_strongDual_apply_eq_zero hdual_zero)
    have hx₀_norm : ‖x₀‖ = 1 := ((mem_normAttainmentSet_iff T).mp hx₀).1
    have hc_abs : |c| = 1 := by
      have h1 : ‖x₀‖ = |c| * ‖x₁‖ := by rw [hx_eq, norm_smul, Real.norm_eq_abs]
      simpa [hx₀_norm, hx₁_norm] using h1.symm
    rcases (abs_eq zero_le_one).mp hc_abs with hc1 | hc1
    · left
      rw [hx_eq, hc1, one_smul]
    · right
      change x₁ = -x₀
      rw [hx_eq, hc1, neg_one_smul, neg_neg]
  · rintro (rfl | rfl)
    · exact hx₀
    · exact (neg_mem_normAttainmentSet_iff T).mpr hx₀

/-- If `T : X →L[ℝ] Y` is nonzero, `x₀ ∈ T.normAttainmentSet`, and
`T.normAttainmentSet ⊆ {x₀, -x₀}`, then `x₀` is an extreme point of the closed unit ball of
`X`. -/
theorem mem_extremePoints_of_normAttainmentSet_subset_pair {T : X →L[ℝ] Y} (hT : T ≠ 0)
    {x₀ : X} (hx₀ : x₀ ∈ T.normAttainmentSet) (hsub : T.normAttainmentSet ⊆ {x₀, -x₀}) :
    x₀ ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ := by
  have hT_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT
  obtain ⟨hx₀_norm, hx₀_att⟩ := (mem_normAttainmentSet_iff T).mp hx₀
  refine mem_extremePoints_iff_left.mpr ⟨mem_closedBall_zero_iff.mpr hx₀_norm.le,
    fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at hx₁ hx₂
  have hT1 : ‖T x₁‖ ≤ ‖T‖ := (T.le_opNorm x₁).trans (mul_le_of_le_one_right (norm_nonneg T) hx₁)
  have hT2 : ‖T x₂‖ ≤ ‖T‖ := (T.le_opNorm x₂).trans (mul_le_of_le_one_right (norm_nonneg T) hx₂)
  have htri : ‖T‖ ≤ a * ‖T x₁‖ + b * ‖T x₂‖ := by
    calc
      ‖T‖ = ‖T x₀‖ := hx₀_att.symm
      _ = ‖a • T x₁ + b • T x₂‖ := by rw [← hcomb, map_add, map_smul, map_smul]
      _ ≤ ‖a • T x₁‖ + ‖b • T x₂‖ := norm_add_le _ _
      _ = a * ‖T x₁‖ + b * ‖T x₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
  have hT1_eq : ‖T x₁‖ = ‖T‖ := by nlinarith
  have hx₁_norm : ‖x₁‖ = 1 := le_antisymm hx₁ <| by
    have hop := T.le_opNorm x₁
    rw [hT1_eq] at hop
    exact le_of_mul_le_mul_left (by simpa using hop) hT_pos
  have hx₁_mem : x₁ ∈ T.normAttainmentSet := (mem_normAttainmentSet_iff T).mpr ⟨hx₁_norm, hT1_eq⟩
  rcases hsub hx₁_mem with rfl | hx₁_neg
  · rfl
  · exfalso
    rw [Set.mem_singleton_iff] at hx₁_neg
    have hscaled : (1 + a) • x₀ = b • x₂ := by
      have h1 : x₀ = -(a • x₀) + b • x₂ := by
        simpa [hx₁_neg, smul_neg] using hcomb.symm
      calc (1 + a) • x₀ = x₀ + a • x₀ := by module
        _ = (-(a • x₀) + b • x₂) + a • x₀ := congrArg (· + a • x₀) h1
        _ = b • x₂ := by module
    have hnorms : (1 + a) * ‖x₀‖ = b * ‖x₂‖ := by
      have h := congrArg norm hscaled
      rwa [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg hb.le] at h
    rw [hx₀_norm, mul_one] at hnorms
    nlinarith

end SainPaulMalRay

end ContinuousLinearMap

namespace NormedSpace

section SainPaulMalRayNormed

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Sain--Paul--Mal--Ray smoothness transfer**: if `T : X →L[ℝ] Y` is a
smooth point and `x₀ ∈ T.normAttainmentSet`, then `T x₀` is a smooth point of `Y`. -/
theorem IsSmoothPoint.apply_of_normAttainmentSet {T : X →L[ℝ] Y} (hT : IsSmoothPoint T)
    {x₀ : X} (hx₀ : x₀ ∈ T.normAttainmentSet) : IsSmoothPoint (T x₀) := by
  obtain ⟨hx₀_norm, hx₀_att⟩ := (ContinuousLinearMap.mem_normAttainmentSet_iff T).mp hx₀
  have hTx₀_ne : T x₀ ≠ 0 := by
    intro h0
    have hn : ‖T‖ = 0 := by simpa [h0] using hx₀_att.symm
    exact hT.1 (norm_eq_zero.mp hn)
  refine ⟨hTx₀_ne, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have hΦeq : ContinuousLinearMap.dualTensor y₁ x₀ = ContinuousLinearMap.dualTensor y₂ x₀ :=
    hT.2 (ContinuousLinearMap.dualTensor_mem_normingStates hx₀ hy₁)
      (ContinuousLinearMap.dualTensor_mem_normingStates hx₀ hy₂)
  obtain ⟨f, _, hfx⟩ := exists_dual_vector ℝ x₀ (by rw [hx₀_norm]; exact one_ne_zero)
  have hfx' : f x₀ = 1 := by simpa [hx₀_norm] using hfx
  ext y
  have happ := DFunLike.congr_fun hΦeq (f.smulRight y)
  simpa [hfx'] using happ

/-- If `T : X →L[ℝ] Y` is a smooth point and `x₀ ∈ T.normAttainmentSet`, then `x₀` is an extreme
point of `Metric.closedBall (0 : X) 1`. -/
theorem IsSmoothPoint.mem_extremePoints_of_mem_normAttainmentSet {T : X →L[ℝ] Y}
    (hT : IsSmoothPoint T) {x₀ : X} (hx₀ : x₀ ∈ T.normAttainmentSet) :
    x₀ ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ :=
  ContinuousLinearMap.mem_extremePoints_of_normAttainmentSet_subset_pair hT.1 hx₀
    (ContinuousLinearMap.normAttainmentSet_eq_pair_of_isSmoothPoint hT hx₀).subset

/-- At any norm-attaining unit vector `x₀ ∈ T.normAttainmentSet`, Birkhoff--James orthogonality
`T x₀ ⊥_BJ A x₀` implies `T ⊥_BJ A`. -/
theorem IsBirkhoffOrthogonal.of_apply_of_mem_normAttainmentSet {T A : X →L[ℝ] Y} {x₀ : X}
    (hx₀ : x₀ ∈ T.normAttainmentSet) (h : IsBirkhoffOrthogonal ℝ (T x₀) (A x₀)) :
    IsBirkhoffOrthogonal ℝ T A := by
  obtain ⟨hx₀_norm, hx₀_att⟩ := (ContinuousLinearMap.mem_normAttainmentSet_iff T).mp hx₀
  rw [isBirkhoffOrthogonal_def]
  intro c
  calc
    ‖T‖ = ‖T x₀‖ := hx₀_att.symm
    _ ≤ ‖T x₀ + c • A x₀‖ := (isBirkhoffOrthogonal_def.mp h) c
    _ = ‖(T + c • A) x₀‖ := rfl
    _ ≤ ‖T + c • A‖ * ‖x₀‖ := (T + c • A).le_opNorm x₀
    _ = ‖T + c • A‖ := by rw [hx₀_norm, mul_one]

/-- **Sain--Paul--Mal--Ray orthogonality theorem**: if `T : X →L[ℝ] Y` is a
smooth point and `x₀ ∈ T.normAttainmentSet`, then `T ⊥_BJ A` implies `T x₀ ⊥_BJ A x₀`. -/
theorem IsBirkhoffOrthogonal.apply_of_normAttainmentSet_of_isSmoothPoint {T : X →L[ℝ] Y}
    (hT : IsSmoothPoint T) {x₀ : X} (hx₀ : x₀ ∈ T.normAttainmentSet) {A : X →L[ℝ] Y}
    (hTA : IsBirkhoffOrthogonal ℝ T A) : IsBirkhoffOrthogonal ℝ (T x₀) (A x₀) := by
  obtain ⟨Φ, hΦ_dual, hΦA⟩ := isBirkhoffOrthogonal_iff_exists_dualitySet.mp hTA
  have hΦ_ns : ‖T‖⁻¹ • Φ ∈ BishopPhelpsBollobas.normingStates ℝ (X →L[ℝ] Y) T :=
    (inv_norm_smul_mem_normingStates_iff_mem_dualitySet hT.1).mpr hΦ_dual
  have hx₀_att : ‖T x₀‖ = ‖T‖ := ((ContinuousLinearMap.mem_normAttainmentSet_iff T).mp hx₀).2
  have hTx₀_ne : T x₀ ≠ 0 := (hT.apply_of_normAttainmentSet hx₀).1
  obtain ⟨yStar, hyStar⟩ := BishopPhelpsBollobas.normingStates_nonempty_of_norm_ne_zero (𝕜 := ℝ)
    (norm_ne_zero_iff.mpr hTx₀_ne)
  have hten_ns := ContinuousLinearMap.dualTensor_mem_normingStates hx₀ hyStar
  have hΦeq : ‖T‖⁻¹ • Φ = ContinuousLinearMap.dualTensor yStar x₀ := hT.2 hΦ_ns hten_ns
  have hyA : yStar (A x₀) = 0 := by
    have happ := DFunLike.congr_fun hΦeq A
    simp only [smul_apply, smul_eq_mul, hΦA, mul_zero,
      ContinuousLinearMap.dualTensor_apply] at happ
    exact happ.symm
  refine isBirkhoffOrthogonal_iff_exists_dualitySet.mpr ⟨‖T x₀‖ • yStar, ?_, ?_⟩
  · exact (smul_mem_dualitySet_iff_mem_normingStates hTx₀_ne).mpr hyStar
  · simp [hyA]

/-- Equivalence between operator Birkhoff--James orthogonality `T ⊥_BJ A` and vector
orthogonality `T x₀ ⊥_BJ A x₀` when `T` is a smooth point attaining its norm at `x₀`. -/
theorem isBirkhoffOrthogonal_iff_apply_of_isSmoothPoint {T : X →L[ℝ] Y}
    (hT : IsSmoothPoint T) {x₀ : X} (hx₀ : x₀ ∈ T.normAttainmentSet) (A : X →L[ℝ] Y) :
    IsBirkhoffOrthogonal ℝ T A ↔ IsBirkhoffOrthogonal ℝ (T x₀) (A x₀) :=
  ⟨fun h ↦ h.apply_of_normAttainmentSet_of_isSmoothPoint hT hx₀,
    fun h ↦ h.of_apply_of_mem_normAttainmentSet hx₀⟩

end SainPaulMalRayNormed

/-! ### Non-vacuity and sharpness witnesses on $\ell_1^2$ and $\mathcal{B}(\ell_2^2)$ -/

section Witnesses

private lemma norm_piLp_one_fin_two (x : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    ‖x‖ = |x 0| + |x 1| := by
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]

private lemma piLp_one_decomp (z : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    z = z 0 • WithLp.toLp 1 ![(1 : ℝ), 0] + z 1 • WithLp.toLp 1 ![(0 : ℝ), 1] := by
  ext i
  fin_cases i <;> simp

private lemma opNorm_strongDual_piLp_one_le (f : StrongDual ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ)))
    {M : ℝ} (hM : 0 ≤ M)
    (h0 : |f (WithLp.toLp 1 ![(1 : ℝ), 0])| ≤ M)
    (h1 : |f (WithLp.toLp 1 ![(0 : ℝ), 1])| ≤ M) :
    ‖f‖ ≤ M := by
  refine f.opNorm_le_bound hM fun z ↦ ?_
  have hz := congrArg f (piLp_one_decomp z)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hz
  rw [hz, Real.norm_eq_abs, norm_piLp_one_fin_two]
  have htri := abs_add_le (z 0 * f (WithLp.toLp 1 ![(1 : ℝ), 0]))
    (z 1 * f (WithLp.toLp 1 ![(0 : ℝ), 1]))
  rw [abs_mul, abs_mul] at htri
  nlinarith [abs_nonneg (z 0), abs_nonneg (z 1)]

/-- On `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`, the vector `(1, 0)` is $2$-smooth (`IsKSmooth 2`). -/
theorem isKSmooth_two_toLp_one_zero_piLp_one :
    IsKSmooth 2 (WithLp.toLp 1 ![(1 : ℝ), 0] : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := by
  let x : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![(1 : ℝ), 0]
  let e₀ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![(1 : ℝ), 0]
  let e₁ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![(0 : ℝ), 1]
  have hx_ne : x ≠ 0 := by
    intro h0
    have hv := congrArg (fun z : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ z 0) h0
    simp [x] at hv
  have hx_norm : ‖x‖ = 1 := by
    rw [norm_piLp_one_fin_two]
    simp [x]
  let φPlus : StrongDual ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
    PiLp.proj (𝕜 := ℝ) (p := 1) (β := fun _ : Fin 2 ↦ ℝ) 0 +
      PiLp.proj (𝕜 := ℝ) (p := 1) (β := fun _ : Fin 2 ↦ ℝ) 1
  let φMinus : StrongDual ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
    PiLp.proj (𝕜 := ℝ) (p := 1) (β := fun _ : Fin 2 ↦ ℝ) 0 -
      PiLp.proj (𝕜 := ℝ) (p := 1) (β := fun _ : Fin 2 ↦ ℝ) 1
  have hφPlus_mem : φPlus ∈ BishopPhelpsBollobas.normingStates ℝ _ x := by
    rw [BishopPhelpsBollobas.mem_normingStates_iff]
    refine ⟨le_antisymm (opNorm_strongDual_piLp_one_le φPlus zero_le_one
      (by simp [φPlus]) (by simp [φPlus])) ?_, by simp [φPlus, x, hx_norm]⟩
    have hle := φPlus.le_opNorm x
    simpa [φPlus, x, hx_norm] using hle
  have hφMinus_mem : φMinus ∈ BishopPhelpsBollobas.normingStates ℝ _ x := by
    rw [BishopPhelpsBollobas.mem_normingStates_iff]
    refine ⟨le_antisymm (opNorm_strongDual_piLp_one_le φMinus zero_le_one
      (by simp [φMinus]) (by simp [φMinus])) ?_, by simp [φMinus, x, hx_norm]⟩
    have hle := φMinus.le_opNorm x
    simpa [φMinus, x, hx_norm] using hle
  let pair : Fin 2 → StrongDual ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := ![φPlus, φMinus]
  have hlin : LinearIndependent ℝ pair := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := DFunLike.congr_fun hc e₀
    have h1 := DFunLike.congr_fun hc e₁
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_apply, smul_apply, smul_eq_mul, zero_apply, pair, φPlus, φMinus, e₀, e₁,
      sub_apply, PiLp.proj_apply, mul_one, add_zero, sub_zero, zero_add,
      zero_sub, mul_neg] at h0 h1
    fin_cases i <;> dsimp <;> linarith
  have hspan_formula : ∀ (f : StrongDual ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ))),
      f = ((f e₀ + f e₁) / 2) • φPlus + ((f e₀ - f e₁) / 2) • φMinus := fun f ↦ by
    ext z
    have hφP : φPlus z = z.ofLp 0 + z.ofLp 1 := rfl
    have hφM : φMinus z = z.ofLp 0 - z.ofLp 1 := rfl
    have hfz : f z = z.ofLp 0 * f e₀ + z.ofLp 1 * f e₁ := by
      have h := congrArg f (piLp_one_decomp z)
      simpa [e₀, e₁, map_add, map_smul, smul_eq_mul] using h
    change f z = ((f e₀ + f e₁) / 2) * φPlus z + ((f e₀ - f e₁) / 2) * φMinus z
    rw [hfz, hφP, hφM]
    ring
  have hspan_top :
      Submodule.span ℝ (BishopPhelpsBollobas.normingStates ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) x) =
        ⊤ := by
    rw [eq_top_iff]
    intro f _
    rw [hspan_formula f]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hφPlus_mem))
      (Submodule.smul_mem _ _ (Submodule.subset_span hφMinus_mem))
  have hpair_span_top : Submodule.span ℝ (Set.range pair) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    rw [hspan_formula f]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let B : Module.Basis (Fin 2) ℝ (StrongDual ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ))) :=
    Module.Basis.mk hlin (hpair_span_top.ge)
  have hfd_dual : FiniteDimensional ℝ (StrongDual ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ))) :=
    Module.Finite.of_basis B
  have hrk_dual : Module.finrank ℝ (StrongDual ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ))) = 2 := by
    rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
  refine ⟨hx_ne, ?_, ?_⟩
  · rw [hspan_top]
    infer_instance
  · rw [hspan_top, finrank_top, hrk_dual]

/-- On `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`, `(1, 0)` is not a smooth point. -/
theorem not_isSmoothPoint_toLp_one_zero_piLp_one :
    ¬ IsSmoothPoint (WithLp.toLp 1 ![(1 : ℝ), 0] : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := by
  intro h
  have hk := isSmoothPoint_iff_isKSmooth_one.mp h
  have h2 := isKSmooth_two_toLp_one_zero_piLp_one
  have heq := hk.finrank_span.symm.trans h2.finrank_span
  norm_num at heq

/-- On `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`, the vector `(1, 1)` is a smooth point (`1`-smooth). -/
theorem isSmoothPoint_toLp_one_one_piLp_one :
    IsSmoothPoint (WithLp.toLp 1 ![(1 : ℝ), 1] : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := by
  let x : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![(1 : ℝ), 1]
  let e₀ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![(1 : ℝ), 0]
  let e₁ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![(0 : ℝ), 1]
  have hx_ne : x ≠ 0 := by
    intro h0
    have hv := congrArg (fun z : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ z 0) h0
    simp [x] at hv
  have hx_norm : ‖x‖ = 2 := by
    rw [norm_piLp_one_fin_two]
    norm_num [x]
  have hx_decomp : x = e₀ + e₁ := by
    ext i
    fin_cases i <;> simp [x, e₀, e₁]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [norm_piLp_one_fin_two]
    norm_num [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_piLp_one_fin_two]
    norm_num [e₁]
  refine ⟨hx_ne, fun f₁ hf₁ f₂ hf₂ ↦ ?_⟩
  rw [BishopPhelpsBollobas.mem_normingStates_iff] at hf₁ hf₂
  have hcoord : ∀ f : StrongDual ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ)),
      ‖f‖ = 1 → f x = ‖x‖ → f e₀ = 1 ∧ f e₁ = 1 := fun f hfn hfx ↦ by
    have hsum : f e₀ + f e₁ = 2 := by
      rw [← map_add, ← hx_decomp, hfx, hx_norm]
    have h0 : f e₀ ≤ 1 := (le_abs_self (f e₀)).trans <| by
      simpa [Real.norm_eq_abs, hfn, he₀_norm] using f.le_opNorm e₀
    have h1 : f e₁ ≤ 1 := (le_abs_self (f e₁)).trans <| by
      simpa [Real.norm_eq_abs, hfn, he₁_norm] using f.le_opNorm e₁
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hf₁0, hf₁1⟩ := hcoord f₁ hf₁.1 hf₁.2
  obtain ⟨hf₂0, hf₂1⟩ := hcoord f₂ hf₂.1 hf₂.2
  ext z
  rw [piLp_one_decomp z, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
    hf₁0, hf₁1, hf₂0, hf₂1]

/-- On `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`, `(1, 1)` is $1$-smooth. -/
theorem isKSmooth_one_toLp_one_one_piLp_one :
    IsKSmooth 1 (WithLp.toLp 1 ![(1 : ℝ), 1] : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
  isSmoothPoint_iff_isKSmooth_one.mp isSmoothPoint_toLp_one_one_piLp_one

/-- On `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`, the zero vector is not multi-smooth of finite order. -/
theorem not_isFiniteMultiSmooth_zero_piLp_one :
    ¬ IsFiniteMultiSmooth (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
  not_isFiniteMultiSmooth_zero

/-- Explicit rank-one orthogonal projection `x ↦ x 0 • (1, 0)` on `PiLp 2 (fun _ : Fin 2 ↦ ℝ)`. -/
def rankOneProjPiLpTwo :
    PiLp 2 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp 2 (fun _ : Fin 2 ↦ ℝ) :=
  (PiLp.proj (p := 2) (β := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).smulRight
    (WithLp.toLp 2 ![(1 : ℝ), 0])

/-- Definitional equality for `NormedSpace.rankOneProjPiLpTwo`. -/
theorem rankOneProjPiLpTwo_def :
    rankOneProjPiLpTwo =
      (PiLp.proj (p := 2) (β := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).smulRight
        (WithLp.toLp 2 ![(1 : ℝ), 0]) :=
  rfl

/-- Evaluation formula for `NormedSpace.rankOneProjPiLpTwo`. -/
@[simp, grind =]
theorem rankOneProjPiLpTwo_apply (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :
    rankOneProjPiLpTwo x = x 0 • WithLp.toLp 2 ![(1 : ℝ), 0] :=
  rfl

private lemma norm_sq_piLp_two_fin_two (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

private lemma piLp_two_decomp (z : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :
    z = z 0 • WithLp.toLp 2 ![(1 : ℝ), 0] + z 1 • WithLp.toLp 2 ![(0 : ℝ), 1] := by
  ext i
  fin_cases i <;> simp

private lemma rankOneProjPiLpTwo_basis_zero :
    rankOneProjPiLpTwo (WithLp.toLp 2 ![(1 : ℝ), 0]) = WithLp.toLp 2 ![(1 : ℝ), 0] := by
  ext i
  fin_cases i <;> simp

private lemma norm_toLp_two_one_zero :
    ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : PiLp 2 (fun _ : Fin 2 ↦ ℝ))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : PiLp 2 (fun _ : Fin 2 ↦ ℝ))‖ ^ 2 = 1 := by
    rw [norm_sq_piLp_two_fin_two]
    norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] : PiLp 2 (fun _ : Fin 2 ↦ ℝ))]

private lemma norm_toLp_two_zero_one :
    ‖(WithLp.toLp 2 ![(0 : ℝ), 1] : PiLp 2 (fun _ : Fin 2 ↦ ℝ))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), 1] : PiLp 2 (fun _ : Fin 2 ↦ ℝ))‖ ^ 2 = 1 := by
    rw [norm_sq_piLp_two_fin_two]
    norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), 1] : PiLp 2 (fun _ : Fin 2 ↦ ℝ))]

/-- `NormedSpace.rankOneProjPiLpTwo` has operator norm `1`. -/
theorem norm_rankOneProjPiLpTwo : ‖rankOneProjPiLpTwo‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
  · rw [one_mul, rankOneProjPiLpTwo_apply, norm_smul, norm_toLp_two_one_zero, mul_one,
      Real.norm_eq_abs]
    have hsq : |x 0| ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [sq_abs, norm_sq_piLp_two_fin_two]
      linarith [sq_nonneg (x 1)]
    nlinarith [abs_nonneg (x 0), norm_nonneg x]
  · have h := rankOneProjPiLpTwo.le_opNorm (WithLp.toLp 2 ![(1 : ℝ), 0])
    simpa [rankOneProjPiLpTwo_basis_zero, norm_toLp_two_one_zero] using h

/-- `NormedSpace.rankOneProjPiLpTwo` is nonzero. -/
theorem rankOneProjPiLpTwo_ne_zero : rankOneProjPiLpTwo ≠ 0 := fun h0 ↦ by
  have h := norm_rankOneProjPiLpTwo
  rw [h0, norm_zero] at h
  exact zero_ne_one h

/-- The norm-attainment set of `rankOneProjPiLpTwo` is `{±(1, 0)}`. -/
theorem normAttainmentSet_rankOneProjPiLpTwo :
    rankOneProjPiLpTwo.normAttainmentSet =
      {WithLp.toLp 2 ![(1 : ℝ), 0], -WithLp.toLp 2 ![(1 : ℝ), 0]} := by
  ext x
  rw [ContinuousLinearMap.mem_normAttainmentSet_iff, norm_rankOneProjPiLpTwo,
    rankOneProjPiLpTwo_apply, norm_smul, norm_toLp_two_one_zero, mul_one, Real.norm_eq_abs]
  constructor
  · rintro ⟨hx_norm, hx0_abs⟩
    have hsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      rw [← norm_sq_piLp_two_fin_two, hx_norm, one_pow]
    have hx0_sq : x 0 ^ 2 = 1 := by rw [← sq_abs, hx0_abs, one_pow]
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by linarith)
    rcases (abs_eq zero_le_one).mp hx0_abs with hx0 | hx0
    · left
      ext i
      fin_cases i <;> simp [hx0, hx1]
    · right
      ext i
      fin_cases i <;> simp [hx0, hx1]
  · rintro (rfl | rfl)
    · exact ⟨norm_toLp_two_one_zero, by simp⟩
    · exact ⟨by simpa using norm_toLp_two_one_zero, by simp⟩

/-- `NormedSpace.rankOneProjPiLpTwo` is a smooth point of
`PiLp 2 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp 2 (fun _ : Fin 2 ↦ ℝ)`. -/
theorem isSmoothPoint_rankOneProjPiLpTwo : IsSmoothPoint rankOneProjPiLpTwo := by
  let H := PiLp 2 (fun _ : Fin 2 ↦ ℝ)
  let e₀ : H := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e₁ : H := WithLp.toLp 2 ![(0 : ℝ), 1]
  let p₀ : StrongDual ℝ H := PiLp.proj (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : StrongDual ℝ H := PiLp.proj (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 1
  let E₀₀ : H →L[ℝ] H := p₀.smulRight e₀
  let E₀₁ : H →L[ℝ] H := p₁.smulRight e₀
  let E₁₀ : H →L[ℝ] H := p₀.smulRight e₁
  let E₁₁ : H →L[ℝ] H := p₁.smulRight e₁
  have he₀_norm : ‖e₀‖ = 1 := norm_toLp_two_one_zero
  have hE₀₀_eval : ∀ z : H, (E₀₀ z).ofLp 0 = z.ofLp 0 ∧ (E₀₀ z).ofLp 1 = 0 := fun z ↦
    ⟨mul_one (z.ofLp 0), mul_zero (z.ofLp 0)⟩
  have hE₀₁_eval : ∀ z : H, (E₀₁ z).ofLp 0 = z.ofLp 1 ∧ (E₀₁ z).ofLp 1 = 0 := fun z ↦
    ⟨mul_one (z.ofLp 1), mul_zero (z.ofLp 1)⟩
  have hE₁₀_eval : ∀ z : H, (E₁₀ z).ofLp 0 = 0 ∧ (E₁₀ z).ofLp 1 = z.ofLp 0 := fun z ↦
    ⟨mul_zero (z.ofLp 0), mul_one (z.ofLp 0)⟩
  have hE₁₁_eval : ∀ z : H, (E₁₁ z).ofLp 0 = 0 ∧ (E₁₁ z).ofLp 1 = z.ofLp 1 := fun z ↦
    ⟨mul_zero (z.ofLp 1), mul_one (z.ofLp 1)⟩
  have hE_decomp : ∀ A : H →L[ℝ] H,
      A = (A e₀ 0) • E₀₀ + (A e₁ 0) • E₀₁ + (A e₀ 1) • E₁₀ + (A e₁ 1) • E₁₁ := fun A ↦ by
    ext x i
    have hx : A x = x 0 • A e₀ + x 1 • A e₁ := by
      have h := congrArg A (piLp_two_decomp x)
      simpa [e₀, e₁, map_add, map_smul] using h
    change (A x).ofLp i =
      (((A e₀ 0) • E₀₀ + (A e₁ 0) • E₀₁ + (A e₀ 1) • E₁₀ + (A e₁ 1) • E₁₁) x).ofLp i
    rw [hx]
    fin_cases i
    · change x.ofLp 0 * (A e₀).ofLp 0 + x.ofLp 1 * (A e₁).ofLp 0 =
        (A e₀).ofLp 0 * (E₀₀ x).ofLp 0 + (A e₁).ofLp 0 * (E₀₁ x).ofLp 0 +
          (A e₀).ofLp 1 * (E₁₀ x).ofLp 0 + (A e₁).ofLp 1 * (E₁₁ x).ofLp 0
      rw [(hE₀₀_eval x).1, (hE₀₁_eval x).1, (hE₁₀_eval x).1, (hE₁₁_eval x).1]
      ring
    · change x.ofLp 0 * (A e₀).ofLp 1 + x.ofLp 1 * (A e₁).ofLp 1 =
        (A e₀).ofLp 0 * (E₀₀ x).ofLp 1 + (A e₁).ofLp 0 * (E₀₁ x).ofLp 1 +
          (A e₀).ofLp 1 * (E₁₀ x).ofLp 1 + (A e₁).ofLp 1 * (E₁₁ x).ofLp 1
      rw [(hE₀₀_eval x).2, (hE₀₁_eval x).2, (hE₁₀_eval x).2, (hE₁₁_eval x).2]
      ring
  have hquad : ∀ (Φ : StrongDual ℝ (H →L[ℝ] H)) (U : H →L[ℝ] H),
      ‖Φ‖ = 1 → Φ E₀₀ = 1 →
      (∀ c : ℝ, ‖E₀₀ + c • U‖ ≤ Real.sqrt (1 + c ^ 2)) → Φ U = 0 := fun Φ U hΦn hΦT hU ↦ by
    have hsq_bound : ∀ c : ℝ, (1 + c * Φ U) ^ 2 ≤ 1 + c ^ 2 := fun c ↦ by
      have h1 : |1 + c * Φ U| ≤ Real.sqrt (1 + c ^ 2) := by
        calc |1 + c * Φ U| = ‖Φ (E₀₀ + c • U)‖ := by
              rw [map_add, map_smul, smul_eq_mul, hΦT, Real.norm_eq_abs]
          _ ≤ ‖Φ‖ * ‖E₀₀ + c • U‖ := Φ.le_opNorm _
          _ ≤ Real.sqrt (1 + c ^ 2) := by
              simpa [hΦn] using (mul_le_mul_of_nonneg_left (hU c) (norm_nonneg Φ))
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs, Real.sq_sqrt (by positivity)] at h2
    have htest := hsq_bound (Φ U)
    nlinarith [sq_nonneg (Φ U)]
  refine ⟨rankOneProjPiLpTwo_ne_zero, fun Φ₁ hΦ₁ Φ₂ hΦ₂ ↦ ?_⟩
  rw [BishopPhelpsBollobas.mem_normingStates_iff, norm_rankOneProjPiLpTwo] at hΦ₁ hΦ₂
  have hΦ_vals : ∀ Φ : StrongDual ℝ (H →L[ℝ] H),
      ‖Φ‖ = 1 → Φ E₀₀ = 1 → Φ E₀₁ = 0 ∧ Φ E₁₀ = 0 ∧ Φ E₁₁ = 0 := fun Φ hΦn hΦT ↦ by
    have h₀₁ : Φ E₀₁ = 0 := hquad Φ E₀₁ hΦn hΦT fun c ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
      have hvec : (E₀₀ + c • E₀₁) x = (x 0 + c * x 1) • e₀ := by
        ext i
        change (E₀₀ x).ofLp i + c * (E₀₁ x).ofLp i = ((x 0 + c * x 1) • e₀).ofLp i
        fin_cases i <;> dsimp
        · rw [(hE₀₀_eval x).1, (hE₀₁_eval x).1]
          exact (mul_one _).symm
        · rw [(hE₀₀_eval x).2, (hE₀₁_eval x).2]
          rw [mul_zero, add_zero]
          exact (mul_zero _).symm
      rw [hvec, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
      have hcs : (x 0 + c * x 1) ^ 2 ≤ (1 + c ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by
        nlinarith [sq_nonneg (c * x 0 - x 1)]
      rw [← norm_sq_piLp_two_fin_two] at hcs
      have hcs' : |x 0 + c * x 1| ^ 2 ≤ (Real.sqrt (1 + c ^ 2) * ‖x‖) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
        exact hcs
      nlinarith [abs_nonneg (x 0 + c * x 1),
        mul_nonneg (Real.sqrt_nonneg (1 + c ^ 2)) (norm_nonneg x)]
    have h₁₀ : Φ E₁₀ = 0 := hquad Φ E₁₀ hΦn hΦT fun c ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
      have h0 : ((E₀₀ + c • E₁₀) x).ofLp 0 = x.ofLp 0 := by
        change (E₀₀ x).ofLp 0 + c * (E₁₀ x).ofLp 0 = x.ofLp 0
        rw [(hE₀₀_eval x).1, (hE₁₀_eval x).1]
        ring
      have h1 : ((E₀₀ + c • E₁₀) x).ofLp 1 = c * x.ofLp 0 := by
        change (E₀₀ x).ofLp 1 + c * (E₁₀ x).ofLp 1 = c * x.ofLp 0
        rw [(hE₀₀_eval x).2, (hE₁₀_eval x).2]
        ring
      have hsq : ‖(E₀₀ + c • E₁₀) x‖ ^ 2 ≤ (Real.sqrt (1 + c ^ 2) * ‖x‖) ^ 2 := by
        rw [norm_sq_piLp_two_fin_two, mul_pow, Real.sq_sqrt (by positivity),
          norm_sq_piLp_two_fin_two]
        change ((E₀₀ + c • E₁₀) x).ofLp 0 ^ 2 + ((E₀₀ + c • E₁₀) x).ofLp 1 ^ 2 ≤
          (1 + c ^ 2) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)
        rw [h0, h1]
        nlinarith [sq_nonneg (c * x.ofLp 1), sq_nonneg (x.ofLp 1)]
      nlinarith [norm_nonneg ((E₀₀ + c • E₁₀) x),
        mul_nonneg (Real.sqrt_nonneg (1 + c ^ 2)) (norm_nonneg x)]
    have h₁₁ : Φ E₁₁ = 0 := by
      have hnorm_pm : ∀ s : ℝ, |s| = 1 → ‖E₀₀ + s • E₁₁‖ ≤ 1 := fun s hs ↦
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
          rw [one_mul]
          have h0 : ((E₀₀ + s • E₁₁) x).ofLp 0 = x.ofLp 0 := by
            change (E₀₀ x).ofLp 0 + s * (E₁₁ x).ofLp 0 = x.ofLp 0
            rw [(hE₀₀_eval x).1, (hE₁₁_eval x).1]
            ring
          have h1 : ((E₀₀ + s • E₁₁) x).ofLp 1 = s * x.ofLp 1 := by
            change (E₀₀ x).ofLp 1 + s * (E₁₁ x).ofLp 1 = s * x.ofLp 1
            rw [(hE₀₀_eval x).2, (hE₁₁_eval x).2]
            ring
          have hsq : ‖(E₀₀ + s • E₁₁) x‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [norm_sq_piLp_two_fin_two, norm_sq_piLp_two_fin_two]
            change ((E₀₀ + s • E₁₁) x).ofLp 0 ^ 2 + ((E₀₀ + s • E₁₁) x).ofLp 1 ^ 2 =
              x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2
            rw [h0, h1]
            have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
            nlinarith [hs2]
          nlinarith [norm_nonneg ((E₀₀ + s • E₁₁) x), norm_nonneg x]
      have hp : 1 + Φ E₁₁ ≤ 1 := by
        calc 1 + Φ E₁₁ = Φ (E₀₀ + (1 : ℝ) • E₁₁) := by rw [map_add, map_smul, hΦT]; simp
          _ ≤ ‖Φ (E₀₀ + (1 : ℝ) • E₁₁)‖ := le_abs_self _
          _ ≤ ‖Φ‖ * ‖E₀₀ + (1 : ℝ) • E₁₁‖ := Φ.le_opNorm _
          _ ≤ 1 * 1 := mul_le_mul hΦn.le (hnorm_pm 1 (by norm_num)) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hm : 1 - Φ E₁₁ ≤ 1 := by
        calc 1 - Φ E₁₁ = Φ (E₀₀ + (-1 : ℝ) • E₁₁) := by rw [map_add, map_smul, hΦT]; ring
          _ ≤ ‖Φ (E₀₀ + (-1 : ℝ) • E₁₁)‖ := le_abs_self _
          _ ≤ ‖Φ‖ * ‖E₀₀ + (-1 : ℝ) • E₁₁‖ := Φ.le_opNorm _
          _ ≤ 1 * 1 := mul_le_mul hΦn.le (hnorm_pm (-1) (by norm_num)) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      linarith
    exact ⟨h₀₁, h₁₀, h₁₁⟩
  have hΦ₁T : Φ₁ E₀₀ = 1 := by
    change Φ₁ rankOneProjPiLpTwo = 1
    simpa using hΦ₁.2
  have hΦ₂T : Φ₂ E₀₀ = 1 := by
    change Φ₂ rankOneProjPiLpTwo = 1
    simpa using hΦ₂.2
  obtain ⟨h₁₀₁, h₁₁₀, h₁₁₁⟩ := hΦ_vals Φ₁ hΦ₁.1 hΦ₁T
  obtain ⟨h₂₀₁, h₂₁₀, h₂₁₁⟩ := hΦ_vals Φ₂ hΦ₂.1 hΦ₂T
  ext A
  rw [hE_decomp A]
  simp [hΦ₁T, hΦ₂T, h₁₀₁, h₁₁₀, h₁₁₁, h₂₀₁, h₂₁₀, h₂₁₁]

/-- Sharpness witness: the identity operator on `PiLp 2 (fun _ : Fin 2 ↦ ℝ)` is not a smooth
point, demonstrating that smoothness of `H` does not make `H →L[ℝ] H` smooth. -/
theorem not_isSmoothPoint_id_piLpTwo :
    ¬ IsSmoothPoint (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin 2 ↦ ℝ))) := by
  intro h
  let e₀ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e₁ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hid_norm : ‖ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin 2 ↦ ℝ))‖ = 1 :=
    ContinuousLinearMap.norm_id
  have he₀_mem :
      e₀ ∈ (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin 2 ↦ ℝ))).normAttainmentSet := by
    rw [ContinuousLinearMap.mem_normAttainmentSet_iff]
    refine ⟨norm_toLp_two_one_zero, ?_⟩
    simp [hid_norm, norm_toLp_two_one_zero, e₀]
  have he₁_mem :
      e₁ ∈ (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin 2 ↦ ℝ))).normAttainmentSet := by
    rw [ContinuousLinearMap.mem_normAttainmentSet_iff]
    refine ⟨norm_toLp_two_zero_one, ?_⟩
    simp [hid_norm, norm_toLp_two_zero_one, e₁]
  have hpair := ContinuousLinearMap.normAttainmentSet_eq_pair_of_isSmoothPoint h he₀_mem
  rw [hpair] at he₁_mem
  rcases he₁_mem with heq | heq
  · have hv := congrArg (fun z : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ z 0) heq
    simp [e₀, e₁] at hv
  · have hv := congrArg (fun z : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ z 0) heq
    simp [e₀, e₁] at hv

/-- Consequently, `PiLp 2 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp 2 (fun _ : Fin 2 ↦ ℝ)` does not have a
smooth norm. -/
theorem not_isSmoothNorm_op_piLpTwo :
    ¬ IsSmoothNorm (PiLp 2 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp 2 (fun _ : Fin 2 ↦ ℝ)) := by
  intro h
  have hid_ne : ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) ≠ 0 := by
    intro h0
    have hv := congrArg (fun f : _ →L[ℝ] _ ↦ (f (WithLp.toLp 2 ![(1 : ℝ), 0])) 0) h0
    simp at hv
  exact not_isSmoothPoint_id_piLpTwo (h.isSmoothPoint hid_ne)

/-- Concrete Sain--Paul--Mal--Ray witness for `rankOneProjPiLpTwo`: at `e₀ = (1, 0)` and
`A = (x ↦ x 1 • (0, 1))`, `T` is smooth, attains its norm at the extreme point `e₀`, `T e₀` is
smooth, `T ⊥_BJ A`, and `T e₀ ⊥_BJ A e₀`. -/
theorem sainPaulMalRay_witness_rankOneProjPiLpTwo :
    let H := PiLp 2 (fun _ : Fin 2 ↦ ℝ)
    let e₀ : H := WithLp.toLp 2 ![(1 : ℝ), 0]
    let e₁ : H := WithLp.toLp 2 ![(0 : ℝ), 1]
    let A : H →L[ℝ] H := (PiLp.proj (p := 2) (β := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).smulRight e₁
    IsSmoothPoint rankOneProjPiLpTwo ∧
      e₀ ∈ rankOneProjPiLpTwo.normAttainmentSet ∧
      e₀ ∈ (Metric.closedBall (0 : H) 1).extremePoints ℝ ∧
      IsSmoothPoint (rankOneProjPiLpTwo e₀) ∧
      IsBirkhoffOrthogonal ℝ rankOneProjPiLpTwo A ∧
      IsBirkhoffOrthogonal ℝ (rankOneProjPiLpTwo e₀) (A e₀) := by
  dsimp only
  let H := PiLp 2 (fun _ : Fin 2 ↦ ℝ)
  let e₀ : H := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e₁ : H := WithLp.toLp 2 ![(0 : ℝ), 1]
  let A : H →L[ℝ] H := (PiLp.proj (p := 2) (β := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).smulRight e₁
  have hx₀ : e₀ ∈ rankOneProjPiLpTwo.normAttainmentSet := by
    rw [normAttainmentSet_rankOneProjPiLpTwo]
    simp [e₀]
  have hT := isSmoothPoint_rankOneProjPiLpTwo
  have hTA : IsBirkhoffOrthogonal ℝ rankOneProjPiLpTwo A := by
    rw [isBirkhoffOrthogonal_def]
    intro c
    rw [norm_rankOneProjPiLpTwo]
    have h := (rankOneProjPiLpTwo + c • A).le_opNorm e₀
    have hAe₀ : A e₀ = 0 := zero_smul ℝ e₁
    have hT0 : (rankOneProjPiLpTwo + c • A) e₀ = e₀ := by
      simp [hAe₀, e₀]
    have he₀_norm : ‖e₀‖ = 1 := norm_toLp_two_one_zero
    rw [hT0, he₀_norm, mul_one] at h
    exact h
  exact ⟨hT, hx₀, hT.mem_extremePoints_of_mem_normAttainmentSet hx₀,
    hT.apply_of_normAttainmentSet hx₀, hTA,
    hTA.apply_of_normAttainmentSet_of_isSmoothPoint hT hx₀⟩

end Witnesses

end NormedSpace
