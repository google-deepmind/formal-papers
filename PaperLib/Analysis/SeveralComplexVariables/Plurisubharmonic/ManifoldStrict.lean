module

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Manifold
public import TauCeti.Geometry.Manifold.Complex.LeviForm
public import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import TauCeti.Analysis.Complex.LeviForm.Basic
import TauCeti.Analysis.Complex.LeviForm.Laplacian
import TauCeti.Analysis.Complex.LeviForm.MaximumPrinciple
import TauCeti.Analysis.Complex.LeviForm.MeanValue
import TauCeti.Analysis.Complex.LeviForm.RealTrace
import TauCeti.Analysis.InnerProductSpace.SquaredDistance
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Strict Plurisubharmonicity on Complex Manifolds

Develops Richberg-style perturbation strict plurisubharmonicity on arbitrary boundaryless complex
manifolds (`Complex.IsManifoldStrictlyPlurisubharmonicOn` and
`Complex.IsManifoldStrictlyPlurisubharmonicNear`), proves invariance and equivalence with chartwise
strict plurisubharmonicity and the `C²` Levi form (`TauCeti.IsManifoldStrictlyPlurisubharmonicAt`),
establishes finite-partition gluing without `SigmaCompactSpace`, and produces local `C^∞` strictly
plurisubharmonic coordinate functions.

## Main declarations

* `Complex.IsManifoldStrictlyPlurisubharmonicOn`,
  `Complex.isManifoldStrictlyPlurisubharmonicOn_def`,
  `Complex.isManifoldStrictlyPlurisubharmonicOn_iff`,
  `Complex.IsManifoldStrictlyPlurisubharmonicNear`,
  `Complex.isManifoldStrictlyPlurisubharmonicNear_def`,
  `Complex.isManifoldStrictlyPlurisubharmonicNear_iff`: perturbation-based strict
  plurisubharmonicity on subsets of a complex manifold and near points, with monotonicity,
  connected-domain restriction, additive, and positive-scaling API.
* `Complex.isManifoldStrictlyPlurisubharmonicNear_iff_chart`,
  `Complex.isManifoldStrictlyPlurisubharmonicNear_coe_iff_chart`,
  `Complex.isManifoldStrictlyPlurisubharmonicNear_coe_iff`: equivalence with Euclidean strict
  plurisubharmonicity in charts and with `TauCeti.IsStrictlyPlurisubharmonicAt` /
  `TauCeti.IsManifoldStrictlyPlurisubharmonicAt` for `C²` functions.
* `Complex.isManifoldStrictlyPlurisubharmonicOn_of_forall_near`,
  `Complex.exists_isManifoldStrictlyPlurisubharmonicOn_of_forall_near`,
  `Complex.exists_contMDiff_isStrictlyPlurisubharmonicOn_ball`: finite-partition gluing via a
  finite smooth partition of unity on compact supports, and local `C^∞` strictly plurisubharmonic
  functions bounded in `(1/2, 1)`.

## References

* Zbigniew Slodkowski, *Compact pseudoconcave sets*, arXiv:2211.05887 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ContDiff ENNReal Manifold

namespace Complex

/-! ### Strict plurisubharmonicity on manifolds, chart equivalence, bumps, and gluing -/

section ManifoldStrictPsh

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A function `φ : M → EReal` is **strictly plurisubharmonic on `Ω ⊆ M`** if it is manifold
plurisubharmonic on `Ω`, is not identically `⊥` on `Ω`, and `z ↦ φ z + ε * θ z` remains manifold
plurisubharmonic on `Ω` for every compactly supported real `C^∞` function `θ : M → ℝ` with
`tsupport θ ⊆ Ω` and all sufficiently small `ε ∈ (-ε₀, ε₀)`. -/
def IsManifoldStrictlyPlurisubharmonicOn (φ : M → EReal) (Ω : Set M) : Prop :=
  IsManifoldPlurisubharmonicOn I φ Ω ∧ (∃ z ∈ Ω, φ z ≠ ⊥) ∧
    ∀ θ : M → ℝ, ContMDiff (I.restrictScalars ℝ) 𝓘(ℝ) ∞ θ →
      HasCompactSupport θ → tsupport θ ⊆ Ω →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo (-ε₀) ε₀,
        IsManifoldPlurisubharmonicOn I (fun z ↦ φ z + ((ε * θ z : ℝ) : EReal)) Ω

/-- A function `φ : M → EReal` is **strictly plurisubharmonic near `z`** in `Ω ⊆ M` if there exists
a connected open neighborhood `U ⊆ Ω` of `z` on which `φ` is manifold strictly plurisubharmonic. -/
def IsManifoldStrictlyPlurisubharmonicNear (φ : M → EReal) (Ω : Set M) (z : M) : Prop :=
  ∃ U : Set M, IsOpen U ∧ IsConnected U ∧ z ∈ U ∧ U ⊆ Ω ∧
    IsManifoldStrictlyPlurisubharmonicOn I φ U

/-- Definitional unfolding of `Complex.IsManifoldStrictlyPlurisubharmonicOn`. -/
theorem isManifoldStrictlyPlurisubharmonicOn_def (φ : M → EReal) (Ω : Set M) :
    IsManifoldStrictlyPlurisubharmonicOn I φ Ω =
      (IsManifoldPlurisubharmonicOn I φ Ω ∧ (∃ z ∈ Ω, φ z ≠ ⊥) ∧
        ∀ θ : M → ℝ, ContMDiff (I.restrictScalars ℝ) 𝓘(ℝ) ∞ θ →
          HasCompactSupport θ → tsupport θ ⊆ Ω →
          ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo (-ε₀) ε₀,
            IsManifoldPlurisubharmonicOn I (fun z ↦ φ z + ((ε * θ z : ℝ) : EReal)) Ω) := by
  rfl

/-- Equivalence characterization of `Complex.IsManifoldStrictlyPlurisubharmonicOn`. -/
@[simp, grind =]
theorem isManifoldStrictlyPlurisubharmonicOn_iff {φ : M → EReal} {Ω : Set M} :
    IsManifoldStrictlyPlurisubharmonicOn I φ Ω ↔
      IsManifoldPlurisubharmonicOn I φ Ω ∧ (∃ z ∈ Ω, φ z ≠ ⊥) ∧
        ∀ θ : M → ℝ, ContMDiff (I.restrictScalars ℝ) 𝓘(ℝ) ∞ θ →
          HasCompactSupport θ → tsupport θ ⊆ Ω →
          ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo (-ε₀) ε₀,
            IsManifoldPlurisubharmonicOn I (fun z ↦ φ z + ((ε * θ z : ℝ) : EReal)) Ω := by
  rfl

/-- Definitional unfolding of `Complex.IsManifoldStrictlyPlurisubharmonicNear`. -/
theorem isManifoldStrictlyPlurisubharmonicNear_def (φ : M → EReal) (Ω : Set M) (z : M) :
    IsManifoldStrictlyPlurisubharmonicNear I φ Ω z =
      (∃ U : Set M, IsOpen U ∧ IsConnected U ∧ z ∈ U ∧ U ⊆ Ω ∧
        IsManifoldStrictlyPlurisubharmonicOn I φ U) := by
  rfl

/-- Equivalence characterization of `Complex.IsManifoldStrictlyPlurisubharmonicNear`. -/
@[simp, grind =]
theorem isManifoldStrictlyPlurisubharmonicNear_iff {φ : M → EReal} {Ω : Set M} {z : M} :
    IsManifoldStrictlyPlurisubharmonicNear I φ Ω z ↔
      ∃ U : Set M, IsOpen U ∧ IsConnected U ∧ z ∈ U ∧ U ⊆ Ω ∧
        IsManifoldStrictlyPlurisubharmonicOn I φ U := by
  rfl

/-- A manifold strictly plurisubharmonic function on `Ω` is manifold plurisubharmonic on `Ω`. -/
theorem IsManifoldStrictlyPlurisubharmonicOn.isManifoldPlurisubharmonicOn
    {φ : M → EReal} {Ω : Set M} (h : IsManifoldStrictlyPlurisubharmonicOn I φ Ω) :
    IsManifoldPlurisubharmonicOn I φ Ω := h.1

/-- A manifold strictly plurisubharmonic function on `Ω` is not identically `⊥` on `Ω`. -/
theorem IsManifoldStrictlyPlurisubharmonicOn.exists_ne_bot {φ : M → EReal} {Ω : Set M}
    (h : IsManifoldStrictlyPlurisubharmonicOn I φ Ω) : ∃ z ∈ Ω, φ z ≠ ⊥ := h.2.1

/-- Stability of manifold strict plurisubharmonicity under small `C^∞` compactly supported
perturbations. -/
theorem IsManifoldStrictlyPlurisubharmonicOn.exists_perturb {φ : M → EReal} {Ω : Set M}
    (h : IsManifoldStrictlyPlurisubharmonicOn I φ Ω) {θ : M → ℝ}
    (hθ : ContMDiff (I.restrictScalars ℝ) 𝓘(ℝ) ∞ θ) (hcomp : HasCompactSupport θ)
    (hsupp : tsupport θ ⊆ Ω) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo (-ε₀) ε₀,
      IsManifoldPlurisubharmonicOn I (fun z ↦ φ z + ((ε * θ z : ℝ) : EReal)) Ω :=
  h.2.2 θ hθ hcomp hsupp

/-- Manifold strict plurisubharmonicity on `Ω` depends only on the values of `φ` on `Ω`. -/
theorem IsManifoldStrictlyPlurisubharmonicOn.congr {φ₁ φ₂ : M → EReal} {Ω : Set M}
    (h : IsManifoldStrictlyPlurisubharmonicOn I φ₁ Ω) (heq : EqOn φ₁ φ₂ Ω) :
    IsManifoldStrictlyPlurisubharmonicOn I φ₂ Ω := by
  refine ⟨(h.isManifoldPlurisubharmonicOn I).congr I heq, ?_, fun θ hθ hcomp hsupp ↦ ?_⟩
  · obtain ⟨z, hz, hne⟩ := h.exists_ne_bot I; exact ⟨z, hz, heq hz ▸ hne⟩
  · obtain ⟨ε₀, hε₀, hpert⟩ := h.exists_perturb I hθ hcomp hsupp
    exact ⟨ε₀, hε₀, fun ε hε ↦ (hpert ε hε).congr I fun z hz ↦ by dsimp only; rw [heq hz]⟩

/-- Restricting a manifold strictly plurisubharmonic function to a subset `U ⊆ Ω` on which it is not
identically `⊥` preserves strict plurisubharmonicity. -/
theorem IsManifoldStrictlyPlurisubharmonicOn.mono {φ : M → EReal} {Ω U : Set M}
    (h : IsManifoldStrictlyPlurisubharmonicOn I φ Ω) (hU : U ⊆ Ω) (hne : ∃ z ∈ U, φ z ≠ ⊥) :
    IsManifoldStrictlyPlurisubharmonicOn I φ U := by
  refine ⟨(h.isManifoldPlurisubharmonicOn I).mono I hU, hne, fun θ hθ hcomp hsupp ↦ ?_⟩
  obtain ⟨ε₀, hε₀, hpert⟩ := h.exists_perturb I hθ hcomp (hsupp.trans hU)
  exact ⟨ε₀, hε₀, fun ε hε ↦ (hpert ε hε).mono I hU⟩

/-- Restricting a manifold strictly plurisubharmonic function on a connected open set `Ω` to any
nonempty open subset `U ⊆ Ω` automatically preserves strict plurisubharmonicity. -/
theorem IsManifoldStrictlyPlurisubharmonicOn.mono_of_isConnected {φ : M → EReal} {Ω U : Set M}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (h : IsManifoldStrictlyPlurisubharmonicOn I φ Ω)
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hU_sub : U ⊆ Ω) :
    IsManifoldStrictlyPlurisubharmonicOn I φ U := by
  refine h.mono I hU_sub ?_
  by_contra! hall
  obtain ⟨z, hz, hne⟩ := h.exists_ne_bot I
  exact hne ((h.isManifoldPlurisubharmonicOn I).eq_bot_of_eqOn_bot_of_isConnected I hΩ_open
    hΩ_conn hU_open hU_sub hU_ne hall z hz)

/-- Manifold strict plurisubharmonicity near `z` in `Ω` implies `z ∈ Ω`. -/
theorem IsManifoldStrictlyPlurisubharmonicNear.mem {φ : M → EReal} {Ω : Set M} {z : M}
    (h : IsManifoldStrictlyPlurisubharmonicNear I φ Ω z) : z ∈ Ω :=
  let ⟨_, _, _, hz, hU, _⟩ := h; hU hz

/-- Manifold strict plurisubharmonicity near `z` is monotone in `Ω`. -/
theorem IsManifoldStrictlyPlurisubharmonicNear.mono {φ : M → EReal} {U Ω : Set M} {z : M}
    (h : IsManifoldStrictlyPlurisubharmonicNear I φ U z) (hsub : U ⊆ Ω) :
    IsManifoldStrictlyPlurisubharmonicNear I φ Ω z :=
  let ⟨W, ho, hc, hz, hW, hs⟩ := h; ⟨W, ho, hc, hz, hW.trans hsub, hs⟩

/-- Manifold strict plurisubharmonicity near `z` depends only on values on `Ω`. -/
theorem IsManifoldStrictlyPlurisubharmonicNear.congr {φ₁ φ₂ : M → EReal} {Ω : Set M} {z : M}
    (h : IsManifoldStrictlyPlurisubharmonicNear I φ₁ Ω z) (heq : EqOn φ₁ φ₂ Ω) :
    IsManifoldStrictlyPlurisubharmonicNear I φ₂ Ω z :=
  let ⟨W, ho, hc, hz, hW, hs⟩ := h; ⟨W, ho, hc, hz, hW, hs.congr I (heq.mono hW)⟩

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

/-- Sum of a manifold plurisubharmonic function and a manifold strictly plurisubharmonic function on
`Ω`. -/
theorem IsManifoldStrictlyPlurisubharmonicOn.add_left {u v : M → EReal} {Ω : Set M}
    (hu : IsManifoldPlurisubharmonicOn I u Ω) (hv : IsManifoldStrictlyPlurisubharmonicOn I v Ω)
    (hne : ∃ z ∈ Ω, u z ≠ ⊥ ∧ v z ≠ ⊥) :
    IsManifoldStrictlyPlurisubharmonicOn I (u + v) Ω := by
  refine ⟨hu.add I (hv.isManifoldPlurisubharmonicOn I), ?_, fun θ hθ hcomp hsupp ↦ ?_⟩
  · obtain ⟨z, hz, hu_ne, hv_ne⟩ := hne; exact ⟨z, hz, ereal_add_ne_bot hu_ne hv_ne⟩
  · obtain ⟨ε₀, hε₀, hpert⟩ := hv.exists_perturb I hθ hcomp hsupp
    refine ⟨ε₀, hε₀, fun ε hε ↦ (hu.add I (hpert ε hε)).congr I fun z hz ↦ ?_⟩
    exact ereal_add_add_coe (hu.ne_top I hz) ((hv.isManifoldPlurisubharmonicOn I).ne_top I hz)
      (ε * θ z)

/-- Sum of a manifold strictly plurisubharmonic function and a manifold plurisubharmonic function on
`Ω`. -/
theorem IsManifoldStrictlyPlurisubharmonicOn.add_right {u v : M → EReal} {Ω : Set M}
    (hu : IsManifoldStrictlyPlurisubharmonicOn I u Ω) (hv : IsManifoldPlurisubharmonicOn I v Ω)
    (hne : ∃ z ∈ Ω, u z ≠ ⊥ ∧ v z ≠ ⊥) :
    IsManifoldStrictlyPlurisubharmonicOn I (u + v) Ω := by
  obtain ⟨z, hz, hu_ne, hv_ne⟩ := hne
  exact (hu.add_left I hv ⟨z, hz, hv_ne, hu_ne⟩).congr I fun w _ ↦ add_comm (v w) (u w)

/-- Adding a manifold plurisubharmonic function `u` (`u z ≠ ⊥`) on the left preserves strict
plurisubharmonicity near `z`. -/
theorem IsManifoldStrictlyPlurisubharmonicNear.add_left {u v : M → EReal} {Ω : Set M} {z : M}
    (hu : IsManifoldPlurisubharmonicOn I u Ω) (hv : IsManifoldStrictlyPlurisubharmonicNear I v Ω z)
    (hu_ne : u z ≠ ⊥) (hv_ne : v z ≠ ⊥) :
    IsManifoldStrictlyPlurisubharmonicNear I (u + v) Ω z := by
  obtain ⟨U, hU_open, hU_conn, hzU, hUΩ, hv_strict⟩ := hv
  exact ⟨U, hU_open, hU_conn, hzU, hUΩ,
    hv_strict.add_left I (hu.mono I hUΩ) ⟨z, hzU, hu_ne, hv_ne⟩⟩

/-- Adding a manifold plurisubharmonic function `v` (`v z ≠ ⊥`) on the right preserves strict
plurisubharmonicity near `z`. -/
theorem IsManifoldStrictlyPlurisubharmonicNear.add_right {u v : M → EReal} {Ω : Set M} {z : M}
    (hu : IsManifoldStrictlyPlurisubharmonicNear I u Ω z) (hv : IsManifoldPlurisubharmonicOn I v Ω)
    (hu_ne : u z ≠ ⊥) (hv_ne : v z ≠ ⊥) :
    IsManifoldStrictlyPlurisubharmonicNear I (u + v) Ω z := by
  obtain ⟨U, hU_open, hU_conn, hzU, hUΩ, hu_strict⟩ := hu
  exact ⟨U, hU_open, hU_conn, hzU, hUΩ,
    hu_strict.add_right I (hv.mono I hUΩ) ⟨z, hzU, hu_ne, hv_ne⟩⟩

/-- Positive real scaling preserves manifold strict plurisubharmonicity on `Ω`. -/
theorem IsManifoldStrictlyPlurisubharmonicOn.const_mul {φ : M → EReal} {Ω : Set M}
    (h : IsManifoldStrictlyPlurisubharmonicOn I φ Ω) {c : ℝ} (hc : 0 < c) :
    IsManifoldStrictlyPlurisubharmonicOn I (fun z ↦ (c : EReal) * φ z) Ω := by
  refine ⟨(h.isManifoldPlurisubharmonicOn I).const_mul I hc.le, ?_, fun θ hθ hcomp hsupp ↦ ?_⟩
  · obtain ⟨z, hz, hne⟩ := h.exists_ne_bot I
    lift φ z to ℝ using ⟨(h.isManifoldPlurisubharmonicOn I).ne_top I hz, hne⟩ with r hr
    exact ⟨z, hz, by rw [← hr, ← EReal.coe_mul]; exact EReal.coe_ne_bot _⟩
  · obtain ⟨ε₀, hε₀, hpert⟩ := h.exists_perturb I hθ hcomp hsupp
    refine ⟨c * ε₀, mul_pos hc hε₀, fun ε hε ↦ ?_⟩
    have hε_div : ε / c ∈ Ioo (-ε₀) ε₀ :=
      ⟨(lt_div_iff₀ hc).2 (by linarith [hε.1]), (div_lt_iff₀ hc).2 (by linarith [hε.2])⟩
    refine ((hpert (ε / c) hε_div).const_mul I hc.le).congr I fun z hz ↦ ?_
    rcases eq_bot_or_bot_lt (φ z) with hbot | hbot
    · simp [hbot, EReal.coe_mul_bot_of_pos hc]
    · lift φ z to ℝ using ⟨(h.isManifoldPlurisubharmonicOn I).ne_top I hz, hbot.ne'⟩ with r
      norm_cast; field_simp [hc.ne']

/-- Positive real scaling preserves manifold strict plurisubharmonicity near `z`. -/
theorem IsManifoldStrictlyPlurisubharmonicNear.const_mul {φ : M → EReal} {Ω : Set M} {z : M}
    (h : IsManifoldStrictlyPlurisubharmonicNear I φ Ω z) {c : ℝ} (hc : 0 < c) :
    IsManifoldStrictlyPlurisubharmonicNear I (fun w ↦ (c : EReal) * φ w) Ω z :=
  let ⟨U, ho, hconn, hz, hU, hs⟩ := h; ⟨U, ho, hconn, hz, hU, hs.const_mul I hc⟩

private lemma isOpen_extChartAt_target_inter' (x : M) {U : Set M} (hU : IsOpen U) :
    IsOpen ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) :=
  (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hU

private lemma extChartAt_restrictScalars_eq (x : M) :
    extChartAt (I.restrictScalars ℝ) x = extChartAt I x := by
  ext y
  · simp [extChartAt, OpenPartialHomeomorph.extend]
  · simp [extChartAt, OpenPartialHomeomorph.extend]
  · simp [extChartAt]

private noncomputable def liftRealChartFun (x : M) (g : E → ℝ) (w : M) : ℝ := by
  classical
  exact if w ∈ (extChartAt I x).source then g (extChartAt I x w) else 0

omit [I.Boundaryless] in
private lemma liftRealChartFun_eq_of_mem {x : M} {g : E → ℝ} {w : M}
    (hw : w ∈ (extChartAt I x).source) :
    liftRealChartFun I x g w = g (extChartAt I x w) := by
  classical
  dsimp only [liftRealChartFun]
  exact ite_eq_left hw

omit [I.Boundaryless] in
private lemma liftRealChartFun_eq_zero_of_notMem {x : M} {g : E → ℝ} {w : M}
    (hw : w ∉ (extChartAt I x).source) :
    liftRealChartFun I x g w = 0 := by
  classical
  dsimp only [liftRealChartFun]
  exact ite_eq_right hw

private lemma liftRealChartFun_contMDiff [IsManifold I ω M] [T2Space M]
    (x : M) {K₀ : Set E} (hK₀_comp : IsCompact K₀) (hK₀_tgt : K₀ ⊆ (extChartAt I x).target)
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ K₀) :
    ContMDiff (I.restrictScalars ℝ) 𝓘(ℝ) ∞ (liftRealChartFun I x g) ∧
      HasCompactSupport (liftRealChartFun I x g) ∧
      tsupport (liftRealChartFun I x g) ⊆ (extChartAt I x).symm '' K₀ := by
  classical
  let G := liftRealChartFun I x g
  let K : Set M := (extChartAt I x).symm '' K₀
  have hK_comp : IsCompact K :=
    hK₀_comp.image_of_continuousOn ((continuousOn_extChartAt_symm x).mono hK₀_tgt)
  have hK_closed : IsClosed K := hK_comp.isClosed
  have hK_src : K ⊆ (extChartAt I x).source := by
    rintro _ ⟨z, hz, rfl⟩
    exact (extChartAt I x).map_target (hK₀_tgt hz)
  have hG_supp : Function.support G ⊆ K := by
    intro w hw
    by_cases hw_src : w ∈ (extChartAt I x).source
    · have hg_ne : g (extChartAt I x w) ≠ 0 := by
        simpa [G, liftRealChartFun_eq_of_mem I hw_src] using hw
      exact ⟨extChartAt I x w, hsupp (subset_tsupport g hg_ne), (extChartAt I x).left_inv hw_src⟩
    · exact absurd (liftRealChartFun_eq_zero_of_notMem I hw_src : G w = 0) hw
  refine ⟨fun w ↦ ?_, HasCompactSupport.of_support_subset_isCompact hK_comp hG_supp,
    closure_minimal hG_supp hK_closed⟩
  by_cases hw_src : w ∈ (extChartAt I x).source
  · have hloc : G =ᶠ[𝓝 w] g ∘ extChartAt (I.restrictScalars ℝ) x := by
      filter_upwards [(isOpen_extChartAt_source x).mem_nhds hw_src] with y hy
      dsimp only [G, Function.comp_apply]
      rw [liftRealChartFun_eq_of_mem I hy, extChartAt_restrictScalars_eq]
    have : IsManifold I ∞ M := IsManifold.of_le (n := ω) (by simp)
    have : IsManifold (I.restrictScalars ℝ) ∞ M :=
      TauCeti.ComplexManifold.isManifold_restrictScalars_real
    have hex : ContMDiffAt (I.restrictScalars ℝ) 𝓘(ℝ, E) ∞
        (extChartAt (I.restrictScalars ℝ) x) w :=
      contMDiffAt_extChartAt' (by simpa [extChartAt_source] using hw_src)
    exact (hg.contDiffAt.contMDiffAt.comp w hex).congr_of_eventuallyEq hloc
  · have hwK : w ∉ K := fun h ↦ hw_src (hK_src h)
    have hloc : G =ᶠ[𝓝 w] 0 := by
      filter_upwards [hK_closed.isOpen_compl.mem_nhds hwK] with y hy
      dsimp only [G, Pi.zero_apply]
      by_cases hy_src : y ∈ (extChartAt I x).source
      · have hy_K : y ∉ K := hy
        have hgy : extChartAt I x y ∉ tsupport g := fun h ↦
          hy_K ⟨extChartAt I x y, hsupp h, (extChartAt I x).left_inv hy_src⟩
        rw [liftRealChartFun_eq_of_mem I hy_src, image_eq_zero_of_notMem_tsupport hgy]
      · rw [liftRealChartFun_eq_zero_of_notMem I hy_src]
    exact contMDiffAt_const.congr_of_eventuallyEq hloc

private lemma isManifoldStrictlyPlurisubharmonicOn_of_chart
    [FiniteDimensional ℂ E] [IsManifold I ω M]
    {φ : M → EReal} {x : M} {W : Set M} (hW_open : IsOpen W)
    (hW_src : W ⊆ (extChartAt I x).source)
    (hstrict : IsStrictlyPlurisubharmonicOn (φ ∘ (extChartAt I x).symm)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' W)) :
    IsManifoldStrictlyPlurisubharmonicOn I φ W := by
  classical
  let Ω_x := (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' W
  have hΩ_x_open : IsOpen Ω_x := isOpen_extChartAt_target_inter' I x hW_open
  refine ⟨isManifoldPlurisubharmonicOn_of_chart I hW_open hW_src hstrict.isPlurisubharmonicOn, ?_,
    fun θ hθ hcomp hsupp ↦ ?_⟩
  · obtain ⟨w, hw, hne⟩ := hstrict.exists_ne_bot
    exact ⟨(extChartAt I x).symm w, hw.2, hne⟩
  · let K_E : Set E := extChartAt I x '' tsupport θ
    have hK_E_comp : IsCompact K_E :=
      hcomp.isCompact.image_of_continuousOn
        ((continuousOn_extChartAt x).mono (hsupp.trans hW_src))
    have hK_E_closed : IsClosed K_E := hK_E_comp.isClosed
    have hK_E_sub : K_E ⊆ Ω_x := by
      rintro _ ⟨y, hy, rfl⟩
      have hy_src : y ∈ (extChartAt I x).source := hW_src (hsupp hy)
      refine ⟨(extChartAt I x).map_source hy_src, ?_⟩
      rw [Set.mem_preimage, (extChartAt I x).left_inv hy_src]
      exact hsupp hy
    let θ_E : E → ℝ := fun z ↦ if z ∈ Ω_x then θ ((extChartAt I x).symm z) else 0
    have hθ_E_sm : ContDiff ℝ ∞ θ_E := by
      refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
      by_cases hz : z ∈ Ω_x
      · have hloc : θ_E =ᶠ[𝓝 z] θ ∘ (extChartAt (I.restrictScalars ℝ) x).symm := by
          filter_upwards [hΩ_x_open.mem_nhds hz] with w hw
          dsimp only [θ_E, Function.comp_apply]
          rw [ite_eq_left hw, extChartAt_restrictScalars_eq]
        have hy_src : (extChartAt I x).symm z ∈ (chartAt H x).source := by
          simpa [extChartAt_source] using hW_src hz.2
        have : IsManifold I ∞ M := IsManifold.of_le (n := ω) (by simp)
        have : IsManifold (I.restrictScalars ℝ) ∞ M :=
          TauCeti.ComplexManifold.isManifold_restrictScalars_real
        have hθ_at : ContMDiffAt (I.restrictScalars ℝ) 𝓘(ℝ) ∞ θ ((extChartAt I x).symm z) :=
          hθ _
        rw [contMDiffAt_iff_source_of_mem_source hy_src] at hθ_at
        have hr : range (I.restrictScalars ℝ) = univ :=
          ModelWithCorners.Boundaryless.range_eq_univ
        have heq_z : extChartAt (I.restrictScalars ℝ) x ((extChartAt I x).symm z) = z := by
          rw [extChartAt_restrictScalars_eq]; exact (extChartAt I x).right_inv hz.1
        rw [hr, contMDiffWithinAt_univ] at hθ_at
        have hcd := hθ_at.contDiffAt
        change ContDiffAt ℝ ∞ (θ ∘ (extChartAt (I.restrictScalars ℝ) x).symm)
          (extChartAt (I.restrictScalars ℝ) x ((extChartAt I x).symm z)) at hcd
        rw [heq_z] at hcd
        exact hcd.congr_of_eventuallyEq hloc
      · have hzK : z ∉ K_E := fun h ↦ hz (hK_E_sub h)
        have hloc : θ_E =ᶠ[𝓝 z] 0 := by
          filter_upwards [hK_E_closed.isOpen_compl.mem_nhds hzK] with w hw
          dsimp only [θ_E, Pi.zero_apply]
          by_cases hwΩ : w ∈ Ω_x
          · have hwy : (extChartAt I x).symm w ∉ tsupport θ := fun h ↦
              hw ⟨(extChartAt I x).symm w, h, (extChartAt I x).right_inv hwΩ.1⟩
            rw [ite_eq_left hwΩ, image_eq_zero_of_notMem_tsupport hwy]
          · rw [ite_eq_right hwΩ]
        exact contDiffAt_const.congr_of_eventuallyEq hloc
    have hθ_E_supp_sub : Function.support θ_E ⊆ K_E := by
      intro z hz
      by_cases hzΩ : z ∈ Ω_x
      · have hne : θ ((extChartAt I x).symm z) ≠ 0 := by
          dsimp only [θ_E] at hz
          rw [Function.mem_support, ite_eq_left hzΩ] at hz
          exact hz
        exact ⟨(extChartAt I x).symm z, subset_tsupport θ hne, (extChartAt I x).right_inv hzΩ.1⟩
      · exact absurd (by dsimp only [θ_E]; rw [ite_eq_right hzΩ] : θ_E z = 0) hz
    have hθ_E_comp : HasCompactSupport θ_E :=
      HasCompactSupport.of_support_subset_isCompact hK_E_comp hθ_E_supp_sub
    have hθ_E_tsupp : tsupport θ_E ⊆ Ω_x :=
      (closure_minimal hθ_E_supp_sub hK_E_closed).trans hK_E_sub
    obtain ⟨ε₀, hε₀, hpert⟩ := hstrict.exists_perturb hθ_E_sm hθ_E_comp hθ_E_tsupp
    refine ⟨ε₀, hε₀, fun ε hε ↦ isManifoldPlurisubharmonicOn_of_chart I hW_open hW_src ?_⟩
    exact (hpert ε hε).congr fun w hw ↦ by
      dsimp only [Function.comp_apply, θ_E]
      rw [ite_eq_left hw, EReal.coe_mul]

/-- **Chart characterization of manifold strict plurisubharmonicity near a point.** -/
theorem isManifoldStrictlyPlurisubharmonicNear_iff_chart
    [FiniteDimensional ℂ E] [IsManifold I ω M] [T2Space M]
    {φ : M → EReal} {Ω : Set M} (hΩ : IsOpen Ω) {z : M} (hz : z ∈ Ω) :
    IsManifoldStrictlyPlurisubharmonicNear I φ Ω z ↔
      IsStrictlyPlurisubharmonicNear (φ ∘ (extChartAt I z).symm)
        ((extChartAt I z).target ∩ (extChartAt I z).symm ⁻¹' Ω) (extChartAt I z z) := by
  let Ω_z : Set E := (extChartAt I z).target ∩ (extChartAt I z).symm ⁻¹' Ω
  have hΩ_z_open : IsOpen Ω_z := isOpen_extChartAt_target_inter' I z hΩ
  have hz_tgt : extChartAt I z z ∈ Ω_z := by
    refine ⟨mem_extChartAt_target z, ?_⟩
    rw [Set.mem_preimage, (extChartAt I z).left_inv (mem_extChartAt_source z)]
    exact hz
  constructor
  · rintro ⟨U, hU_open, hU_conn, hzU, hUΩ, hU_strict⟩
    let U₁ : Set M := U ∩ (extChartAt I z).source
    have hU₁_open : IsOpen U₁ := hU_open.inter (isOpen_extChartAt_source z)
    have hO_U₁ : IsOpen ((extChartAt I z).target ∩ (extChartAt I z).symm ⁻¹' U₁) :=
      isOpen_extChartAt_target_inter' I z hU₁_open
    have hz_U₁ : extChartAt I z z ∈ (extChartAt I z).target ∩ (extChartAt I z).symm ⁻¹' U₁ := by
      refine ⟨mem_extChartAt_target z, ?_⟩
      rw [Set.mem_preimage, (extChartAt I z).left_inv (mem_extChartAt_source z)]
      exact ⟨hzU, mem_extChartAt_source z⟩
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.1 hO_U₁ (extChartAt I z z) hz_U₁
    let B : Set E := ball (extChartAt I z z) r
    let W₁ : Set M := (extChartAt I z).source ∩ extChartAt I z ⁻¹' B
    have hW₁_open : IsOpen W₁ := isOpen_extChartAt_preimage' z isOpen_ball
    have hz_W₁ : z ∈ W₁ := ⟨mem_extChartAt_source z, mem_ball_self hr_pos⟩
    have hW₁_U : W₁ ⊆ U := fun y hy ↦ by
      have hy' : (extChartAt I z).symm (extChartAt I z y) ∈ U₁ := (hball hy.2).2
      rw [(extChartAt I z).left_inv hy.1] at hy'
      exact hy'.1
    have hW₁_strict := hU_strict.mono_of_isConnected I hU_open hU_conn hW₁_open ⟨z, hz_W₁⟩ hW₁_U
    have hB_eq : (extChartAt I z).target ∩ (extChartAt I z).symm ⁻¹' W₁ = B := by
      ext w
      constructor
      · intro hw
        have hw' : extChartAt I z ((extChartAt I z).symm w) ∈ B := hw.2.2
        rwa [(extChartAt I z).right_inv hw.1] at hw'
      · intro hw
        have hw_tgt : w ∈ (extChartAt I z).target := (hball hw).1
        refine ⟨hw_tgt, (extChartAt I z).map_target hw_tgt, ?_⟩
        rw [Set.mem_preimage, (extChartAt I z).right_inv hw_tgt]
        exact hw
    have hB_strict : IsStrictlyPlurisubharmonicOn (φ ∘ (extChartAt I z).symm) B := by
      refine ⟨hB_eq ▸ (isManifoldPlurisubharmonicOn_iff I).1
          (hW₁_strict.isManifoldPlurisubharmonicOn I) z, ?_, fun θ hθ hcomp hsupp ↦ ?_⟩
      · obtain ⟨y, hy, hne⟩ := hW₁_strict.exists_ne_bot I
        refine ⟨extChartAt I z y, hy.2, ?_⟩
        rwa [Function.comp_apply, (extChartAt I z).left_inv hy.1]
      · have hsupp_tgt : tsupport θ ⊆ (extChartAt I z).target := fun w hw ↦ (hball (hsupp hw)).1
        obtain ⟨hG_sm, hG_comp, hG_supp⟩ :=
          liftRealChartFun_contMDiff I z hcomp.isCompact hsupp_tgt hθ Subset.rfl
        have hG_W₁ : tsupport (liftRealChartFun I z θ) ⊆ W₁ := by
          intro y hy
          obtain ⟨w, hw, rfl⟩ := hG_supp hy
          have hw_tgt : w ∈ (extChartAt I z).target := hsupp_tgt hw
          refine ⟨(extChartAt I z).map_target hw_tgt, ?_⟩
          rw [Set.mem_preimage, (extChartAt I z).right_inv hw_tgt]
          exact hsupp hw
        obtain ⟨ε₀, hε₀, hpert⟩ := hW₁_strict.exists_perturb I hG_sm hG_comp hG_W₁
        refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
        have hchart := hB_eq ▸ (isManifoldPlurisubharmonicOn_iff I).1 (hpert ε hε) z
        refine hchart.congr fun w hw ↦ ?_
        have hw_src : (extChartAt I z).symm w ∈ (extChartAt I z).source :=
          (extChartAt I z).map_target (hball hw).1
        rw [Function.comp_apply, liftRealChartFun_eq_of_mem I hw_src,
          (extChartAt I z).right_inv (hball hw).1, EReal.coe_mul]
        rfl
    have hB_sub : B ⊆ Ω_z := fun w hw ↦ ⟨(hball hw).1, hUΩ (hball hw).2.1⟩
    exact ⟨B, isOpen_ball, (convex_ball _ _).isConnected (nonempty_ball.2 hr_pos),
      mem_ball_self hr_pos, hB_sub, hB_strict⟩
  · rintro ⟨V, hV_open, hV_conn, hzV, hV_sub, hV_strict⟩
    let W : Set M := (extChartAt I z).source ∩ extChartAt I z ⁻¹' V
    have hW_open : IsOpen W := isOpen_extChartAt_preimage' z hV_open
    have hz_W : z ∈ W := ⟨mem_extChartAt_source z, hzV⟩
    have hW_src : W ⊆ (extChartAt I z).source := inter_subset_left
    have hW_Ω : W ⊆ Ω := fun y hy ↦ by
      have hy' : (extChartAt I z).symm (extChartAt I z y) ∈ Ω := (hV_sub hy.2).2
      rwa [(extChartAt I z).left_inv hy.1] at hy'
    have hW_img : W = (extChartAt I z).symm '' V := by
      ext y
      constructor
      · intro hy
        exact ⟨extChartAt I z y, hy.2, (extChartAt I z).left_inv hy.1⟩
      · rintro ⟨w, hw, rfl⟩
        have hw_tgt : w ∈ (extChartAt I z).target := (hV_sub hw).1
        refine ⟨(extChartAt I z).map_target hw_tgt, ?_⟩
        rw [Set.mem_preimage, (extChartAt I z).right_inv hw_tgt]
        exact hw
    have hW_conn : IsConnected W := by
      rw [hW_img]
      exact hV_conn.image _ ((continuousOn_extChartAt_symm z).mono fun w hw ↦ (hV_sub hw).1)
    have hV_eq : (extChartAt I z).target ∩ (extChartAt I z).symm ⁻¹' W = V := by
      ext w
      constructor
      · intro hw
        have hw' : extChartAt I z ((extChartAt I z).symm w) ∈ V := hw.2.2
        rwa [(extChartAt I z).right_inv hw.1] at hw'
      · intro hw
        have hw_tgt : w ∈ (extChartAt I z).target := (hV_sub hw).1
        refine ⟨hw_tgt, (extChartAt I z).map_target hw_tgt, ?_⟩
        rw [Set.mem_preimage, (extChartAt I z).right_inv hw_tgt]
        exact hw
    exact ⟨W, hW_open, hW_conn, hz_W, hW_Ω,
      isManifoldStrictlyPlurisubharmonicOn_of_chart I hW_open hW_src (hV_eq ▸ hV_strict)⟩

/-- **Levi-form characterization of manifold strict plurisubharmonicity in charts** for `C²`
functions on arbitrary boundaryless complex manifolds. -/
theorem isManifoldStrictlyPlurisubharmonicNear_coe_iff_chart
    [FiniteDimensional ℂ E] [IsManifold I ω M] [T2Space M]
    {f : M → ℝ} {Ω : Set M} (hΩ : IsOpen Ω)
    (hf : ContMDiffOn (I.restrictScalars ℝ) 𝓘(ℝ) 2 f Ω) {z : M} (hz : z ∈ Ω) :
    IsManifoldStrictlyPlurisubharmonicNear I (fun w ↦ (f w : EReal)) Ω z ↔
      TauCeti.IsStrictlyPlurisubharmonicAt (f ∘ (extChartAt I z).symm) (extChartAt I z z) := by
  let Ω_z : Set E := (extChartAt I z).target ∩ (extChartAt I z).symm ⁻¹' Ω
  have hΩ_z_open : IsOpen Ω_z := isOpen_extChartAt_target_inter' I z hΩ
  have hz_tgt : extChartAt I z z ∈ Ω_z := by
    refine ⟨mem_extChartAt_target z, ?_⟩
    rw [Set.mem_preimage, (extChartAt I z).left_inv (mem_extChartAt_source z)]
    exact hz
  have hf_chart : ContDiffOn ℝ 2 (f ∘ (extChartAt I z).symm) Ω_z := by
    intro w hw
    have hy_Ω : (extChartAt I z).symm w ∈ Ω := hw.2
    have hy_src : (extChartAt I z).symm w ∈ (chartAt H z).source := by
      simpa [extChartAt_source] using (extChartAt I z).map_target hw.1
    have : IsManifold I 2 M := IsManifold.of_le (n := ω) (by simp)
    have : IsManifold (I.restrictScalars ℝ) 2 M :=
      TauCeti.ComplexManifold.isManifold_restrictScalars_real
    have hf_at : ContMDiffAt (I.restrictScalars ℝ) 𝓘(ℝ) 2 f ((extChartAt I z).symm w) :=
      (hf _ hy_Ω).contMDiffAt (hΩ.mem_nhds hy_Ω)
    rw [contMDiffAt_iff_source_of_mem_source hy_src] at hf_at
    have hr : range (I.restrictScalars ℝ) = univ := ModelWithCorners.Boundaryless.range_eq_univ
    have heq_w : extChartAt (I.restrictScalars ℝ) z ((extChartAt I z).symm w) = w := by
      rw [extChartAt_restrictScalars_eq]; exact (extChartAt I z).right_inv hw.1
    rw [hr, contMDiffWithinAt_univ] at hf_at
    have hcd := hf_at.contDiffAt
    change ContDiffAt ℝ 2 (f ∘ (extChartAt (I.restrictScalars ℝ) z).symm)
      (extChartAt (I.restrictScalars ℝ) z ((extChartAt I z).symm w)) at hcd
    rw [heq_w, extChartAt_restrictScalars_eq] at hcd
    exact hcd.contDiffWithinAt
  rw [isManifoldStrictlyPlurisubharmonicNear_iff_chart I hΩ hz,
    isStrictlyPlurisubharmonicNear_iff_exists_ball]
  constructor
  · rintro ⟨r, hr_pos, hball, hstrict⟩
    exact isStrictlyPlurisubharmonicAt_of_isStrictlyPlurisubharmonicOn_coe isOpen_ball
      (hf_chart.mono hball) hstrict _ (mem_ball_self hr_pos)
  · intro hstrict
    have hf_d2 : ContinuousOn (fun x ↦ fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I z).symm)) x) Ω_z :=
      (hf_chart.fderiv_of_isOpen hΩ_z_open (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
        hΩ_z_open le_rfl
    let posSet : Set (E →L[ℝ] E →L[ℝ] ℝ) :=
      {B | ∀ v : E, v ≠ 0 → 0 < (B.toBilinForm.leviForm v v).re}
    have hpos_open : IsOpen posSet := TauCeti.isOpen_setOf_forall_re_leviForm_toBilinForm_pos
    have hV_open : IsOpen (Ω_z ∩ (fun x ↦ fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I z).symm)) x) ⁻¹'
        posSet) := hf_d2.isOpen_inter_preimage hΩ_z_open hpos_open
    have hz_mem : extChartAt I z z ∈
        Ω_z ∩ (fun x ↦ fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I z).symm)) x) ⁻¹' posSet := by
      refine ⟨hz_tgt, ?_⟩
      intro v hv
      simpa only [TauCeti.leviForm_def] using
        (TauCeti.isStrictlyPlurisubharmonicAt_iff.1 hstrict v hv)
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.1 hV_open (extChartAt I z z) hz_mem
    refine ⟨r, hr_pos, hball.trans inter_subset_left,
      isStrictlyPlurisubharmonicOn_coe_of_isStrictlyPlurisubharmonicAt isOpen_ball
        (nonempty_ball.2 hr_pos) (hf_chart.mono (hball.trans inter_subset_left)) fun w hw ↦ ?_⟩
    exact TauCeti.isStrictlyPlurisubharmonicAt_iff.2 fun v hv ↦ by
      rw [TauCeti.leviForm_def]
      exact (hball hw).2 v hv

end ManifoldStrictPsh

/-- **Compatibility with `TauCeti.IsManifoldStrictlyPlurisubharmonicAt`** for `C²` functions on
complex manifolds modelled directly on `E` via `𝓘(ℂ, E)`. -/
theorem isManifoldStrictlyPlurisubharmonicNear_coe_iff
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M] [T2Space M]
    {f : M → ℝ} {Ω : Set M} (hΩ : IsOpen Ω)
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) 2 f Ω) {z : M} (hz : z ∈ Ω) :
    IsManifoldStrictlyPlurisubharmonicNear 𝓘(ℂ, E) (fun w ↦ (f w : EReal)) Ω z ↔
      TauCeti.IsManifoldStrictlyPlurisubharmonicAt E f z := by
  have hf' : ContMDiffOn (𝓘(ℂ, E).restrictScalars ℝ) 𝓘(ℝ) 2 f Ω := by
    rwa [modelWithCornersSelf_restrictScalars]
  rw [isManifoldStrictlyPlurisubharmonicNear_coe_iff_chart 𝓘(ℂ, E) hΩ hf' hz]
  have hman2 : IsManifold 𝓘(ℂ, E) 2 M := IsManifold.of_le (n := ω) (by simp)
  have hf_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f z := (hf z hz).contMDiffAt (hΩ.mem_nhds hz)
  simpa using (TauCeti.isManifoldStrictlyPlurisubharmonicAt_iff_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) z) (mem_chart_source E z) hf_at).symm

section ManifoldStrictPsh

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

omit [I.Boundaryless] in
private lemma isManifoldPlurisubharmonicOn_sum_univ
    {N : ℕ} (hN : 0 < N) {u : Fin N → M → EReal} {Ω : Set M}
    (hu : ∀ j : Fin N, IsManifoldPlurisubharmonicOn I (u j) Ω) :
    IsManifoldPlurisubharmonicOn I (fun w ↦ ∑ j : Fin N, u j w) Ω := by
  classical
  have haux : ∀ s : Finset (Fin N), s.Nonempty →
      IsManifoldPlurisubharmonicOn I (fun w ↦ ∑ j ∈ s, u j w) Ω := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | @insert a s ha ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs_ne
      · simpa using hu a
      · refine ((hu a).add I (ih hs_ne)).congr I fun w _ ↦ ?_
        rw [Finset.sum_insert ha, Pi.add_apply]
  exact haux Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩

private lemma fin_sum_ereal_bot {N : ℕ} (hN : 0 < N) :
    ∑ _j : Fin N, (⊥ : EReal) = ⊥ := by
  classical
  have haux : ∀ s : Finset (Fin N), s.Nonempty → ∑ _j ∈ s, (⊥ : EReal) = ⊥ := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | @insert a s ha ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs_ne
      · simp
      · rw [Finset.sum_insert ha, ih hs_ne, EReal.bot_add]
  exact haux Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩

/-- **Finite-partition gluing for manifold strict plurisubharmonicity.** If `φ` is manifold strictly
plurisubharmonic near every point of a nonempty open set `Ω ⊆ M`, then `φ` is globally manifold
strictly plurisubharmonic on `Ω` (via a finite smooth partition of unity on `tsupport θ`, requiring
no compactness or `SigmaCompactSpace` assumptions on `M`). -/
theorem isManifoldStrictlyPlurisubharmonicOn_of_forall_near
    [FiniteDimensional ℂ E] [IsManifold I ω M] [T2Space M]
    {φ : M → EReal} {Ω : Set M} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hnear : ∀ z ∈ Ω, IsManifoldStrictlyPlurisubharmonicNear I φ Ω z) :
    IsManifoldStrictlyPlurisubharmonicOn I φ Ω := by
  classical
  have hφ_psh : IsManifoldPlurisubharmonicOn I φ Ω :=
    isManifoldPlurisubharmonicOn_of_locally_manifold I hΩ fun p hp ↦
      let ⟨U, hU_open, _, hpU, hUΩ, hU_strict⟩ := hnear p hp
      ⟨U, hU_open, hpU, hUΩ, hU_strict.isManifoldPlurisubharmonicOn I⟩
  have hφ_ne : ∃ z ∈ Ω, φ z ≠ ⊥ := by
    obtain ⟨z₀, hz₀⟩ := hne
    obtain ⟨U, _, _, _, hUΩ, hU_strict⟩ := hnear z₀ hz₀
    obtain ⟨w, hwU, hne⟩ := hU_strict.exists_ne_bot I
    exact ⟨w, hUΩ hwU, hne⟩
  refine ⟨hφ_psh, hφ_ne, fun θ hθ hcomp hsupp ↦ ?_⟩
  let K : Set M := tsupport θ
  have hK_comp : IsCompact K := hcomp.isCompact
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨1, one_pos, fun ε _ ↦ hφ_psh.congr I fun z _ ↦ ?_⟩
    have hzK : z ∉ K := by simp [hK_empty]
    simp [image_eq_zero_of_notMem_tsupport hzK]
  · have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    have : IsManifold I ∞ M := IsManifold.of_le (n := ω) (by simp)
    have : IsManifold (I.restrictScalars ℝ) ∞ M :=
      TauCeti.ComplexManifold.isManifold_restrictScalars_real
    choose U hU_open _ hzU hUΩ hU_strict using fun p : K ↦ hnear p.val (hsupp p.property)
    have hK_sub : K ⊆ ⋃ p : K, U p := fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
    obtain ⟨N, χ, zf, hχ_supp, hχ_sum⟩ :=
      hK_comp.exists_finite_smooth_sum_eq_one_subordinate (I.restrictScalars ℝ) hU_open hK_sub
    have hN : 0 < N := by
      rcases Nat.eq_zero_or_pos N with rfl | hpos
      · obtain ⟨z₀, hz₀⟩ := hK_ne
        have h1 := hχ_sum z₀ hz₀
        simp at h1
      · exact hpos
    let Uf : Fin N → Set M := fun j ↦ U (zf j)
    let θf : Fin N → M → ℝ := fun j w ↦ χ j w * θ w
    have hθ_sum : ∀ w : M, ∑ j : Fin N, θf j w = θ w := fun w ↦ by
      by_cases hwK : w ∈ K
      · simp only [θf, ← Finset.sum_mul, hχ_sum w hwK, one_mul]
      · simp [θf, image_eq_zero_of_notMem_tsupport hwK]
    have hθf_sm : ∀ j : Fin N, ContMDiff (I.restrictScalars ℝ) 𝓘(ℝ) ∞ (θf j) := fun j ↦
      (χ j).contMDiff.mul hθ
    have hθf_comp : ∀ j : Fin N, HasCompactSupport (θf j) := fun j ↦ hcomp.mul_left
    have hθf_supp : ∀ j : Fin N, tsupport (θf j) ⊆ Uf j := fun j ↦
      (tsupport_mul_subset_left (f := (χ j : M → ℝ)) (g := θ)).trans (hχ_supp j)
    have hpert_j : ∀ j : Fin N, ∃ ε_j : ℝ, 0 < ε_j ∧ ∀ ε ∈ Ioo (-ε_j) ε_j,
        IsManifoldPlurisubharmonicOn I (fun w ↦ φ w + ((ε * θf j w : ℝ) : EReal)) Ω := fun j ↦ by
      obtain ⟨ε_j, hε_j, hpert⟩ :=
        (hU_strict (zf j)).exists_perturb I (hθf_sm j) (hθf_comp j) (hθf_supp j)
      refine ⟨ε_j, hε_j, fun ε hε ↦ ?_⟩
      refine isManifoldPlurisubharmonicOn_of_locally_manifold I hΩ fun p hp ↦ ?_
      by_cases hp_supp : p ∈ tsupport (θf j)
      · exact ⟨Uf j, hU_open (zf j), hθf_supp j hp_supp, hUΩ (zf j), hpert ε hε⟩
      · refine ⟨Ω ∩ (tsupport (θf j))ᶜ, hΩ.inter (isClosed_tsupport (θf j)).isOpen_compl,
          ⟨hp, hp_supp⟩, inter_subset_left, ?_⟩
        refine (hφ_psh.mono I inter_subset_left).congr I fun w hw ↦ ?_
        simp [image_eq_zero_of_notMem_tsupport hw.2]
    choose εf hεf_pos hεf_psh using hpert_j
    let j_univ : Finset (Fin N) := Finset.univ
    have hj_ne : j_univ.Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    let ε_min : ℝ := j_univ.inf' hj_ne εf
    have hε_min_pos : 0 < ε_min := (Finset.lt_inf'_iff hj_ne).2 fun j _ ↦ hεf_pos j
    refine ⟨ε_min / (N : ℝ), by positivity, fun ε hε ↦ ?_⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hNε_mem : ∀ j : Fin N, (N : ℝ) * ε ∈ Ioo (-(εf j)) (εf j) := fun j ↦ by
      have hle : ε_min ≤ εf j := Finset.inf'_le εf (Finset.mem_univ j)
      constructor
      · have h1 : -ε < ε_min / (N : ℝ) := neg_lt.1 hε.1
        rw [lt_div_iff₀ hN_pos] at h1
        linarith
      · have h1 : ε < ε_min / (N : ℝ) := hε.2
        have h2 : (N : ℝ) * ε < ε_min := by
          rwa [lt_div_iff₀ hN_pos, mul_comm] at h1
        linarith
    have hsum_psh : IsManifoldPlurisubharmonicOn I
        (fun w ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) *
          ∑ j : Fin N, (φ w + ((((N : ℝ) * ε) * θf j w : ℝ) : EReal))) Ω :=
      (isManifoldPlurisubharmonicOn_sum_univ I hN fun j ↦
        hεf_psh j ((N : ℝ) * ε) (hNε_mem j)).const_mul I (by positivity)
    refine hsum_psh.congr I fun w hw ↦ ?_
    rcases eq_bot_or_bot_lt (φ w) with hbot | hbot
    · have hsum_bot : (∑ j : Fin N, ((⊥ : EReal) + ((((N : ℝ) * ε) * θf j w : ℝ) : EReal))) =
          ⊥ := by
        have hpt : (fun j : Fin N ↦ (⊥ : EReal) + ((((N : ℝ) * ε) * θf j w : ℝ) : EReal)) =
            fun _ ↦ ⊥ := funext fun j ↦ EReal.bot_add _
        rw [hpt]
        exact fin_sum_ereal_bot hN
      dsimp only
      rw [hbot, hsum_bot, EReal.coe_mul_bot_of_pos (inv_pos.2 hN_pos), EReal.bot_add]
    · lift φ w to ℝ using ⟨hφ_psh.ne_top I hw, hbot.ne'⟩ with r
      have hcoe_sum : ∀ s : Finset (Fin N),
          (∑ j ∈ s, ((r : EReal) + (((N : ℝ) * ε * θf j w : ℝ) : EReal))) =
            ((∑ j ∈ s, (r + (N : ℝ) * ε * θf j w) : ℝ) : EReal) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ← EReal.coe_add, ← EReal.coe_add]
      rw [hcoe_sum Finset.univ, ← EReal.coe_mul]
      congr 1
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hsum_θ : ∑ j : Fin N, (N : ℝ) * ε * θf j w = (N : ℝ) * ε * θ w := by
        simp_rw [mul_assoc, ← Finset.mul_sum, hθ_sum w]
      rw [hsum_θ]
      field_simp [hN_pos.ne']

/-- Open-neighborhood variant of finite-bump gluing: if `φ` is manifold strictly plurisubharmonic
near every point of a nonempty set `K ⊆ Ω` (`Ω` open), then `φ` is manifold strictly
plurisubharmonic on an open neighborhood `W` with `K ⊆ W ⊆ Ω`. -/
theorem exists_isManifoldStrictlyPlurisubharmonicOn_of_forall_near
    [FiniteDimensional ℂ E] [IsManifold I ω M] [T2Space M]
    {φ : M → EReal} {K Ω : Set M} (hK : K.Nonempty)
    (hnear : ∀ z ∈ K, IsManifoldStrictlyPlurisubharmonicNear I φ Ω z) :
    ∃ W : Set M, IsOpen W ∧ K ⊆ W ∧ W ⊆ Ω ∧ IsManifoldStrictlyPlurisubharmonicOn I φ W := by
  classical
  choose U hU_open hU_conn hzU hUΩ hU_strict using fun z (hz : z ∈ K) ↦ hnear z hz
  let W : Set M := ⋃ z ∈ K, U z ‹_›
  have hW_open : IsOpen W := isOpen_iUnion fun z ↦ isOpen_iUnion fun hz ↦ hU_open z hz
  have hKW : K ⊆ W := fun z hz ↦ mem_iUnion₂.2 ⟨z, hz, hzU z hz⟩
  have hWΩ : W ⊆ Ω := iUnion₂_subset hUΩ
  have hW_ne : W.Nonempty := hK.mono hKW
  refine ⟨W, hW_open, hKW, hWΩ,
    isManifoldStrictlyPlurisubharmonicOn_of_forall_near I hW_open hW_ne fun w hw ↦ ?_⟩
  obtain ⟨z, hz, hwU⟩ := mem_iUnion₂.1 hw
  exact ⟨U z hz, hU_open z hz, hU_conn z hz, hwU,
    fun _ hy ↦ mem_iUnion₂.2 ⟨z, hz, hy⟩, hU_strict z hz⟩

/-- On any finite-dimensional boundaryless Hausdorff complex manifold `M`, every point `p` in an
open set `V ⊆ M` admits a globally `C^∞` bounded function `v : M → ℝ` taking values in
`(1/2, 1)` which is strictly plurisubharmonic on an open neighborhood `W ⊆ V` of `p`. -/
theorem exists_contMDiff_isStrictlyPlurisubharmonicOn_ball
    [FiniteDimensional ℂ E] [IsManifold I ω M] [T2Space M]
    {V : Set M} (hV : IsOpen V) {p : M} (hp : p ∈ V) :
    ∃ (v : M → ℝ) (W : Set M),
      IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧ ContMDiff (I.restrictScalars ℝ) 𝓘(ℝ) ∞ v ∧
      (∀ w, 1 / 2 < v w ∧ v w < 1) ∧
      IsManifoldStrictlyPlurisubharmonicOn I (fun w ↦ (v w : EReal)) W := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let d : ℕ := Module.finrank ℂ E
  let L : E ≃L[ℂ] EuclideanSpace ℂ (Fin d) :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin d) ℂ).symm
  let z₀ : E := extChartAt I p p
  let q : E → ℝ := fun z ↦ ‖L z - L z₀‖ ^ 2
  have hq_sm : ContDiff ℝ ∞ q :=
    (contDiff_norm_sq ℂ).comp
      ((L.toContinuousLinearMap.contDiff.sub contDiff_const).restrict_scalars ℝ)
  obtain ⟨ρ, hρ_tgt, hρ_V⟩ :=
    TauCeti.exists_contDiffBump_extChartAt_subset (I := I.restrictScalars ℝ)
      BoundarylessManifold.isInteriorPoint (hV.mem_nhds hp)
  have h_eq : extChartAt (I.restrictScalars ℝ) p = extChartAt I p :=
    extChartAt_restrictScalars_eq I p
  have h_pt : extChartAt (I.restrictScalars ℝ) p p = extChartAt I p p := by rw [h_eq]
  have hρ_tgt' : closedBall (extChartAt (I.restrictScalars ℝ) p p) ρ.rOut ⊆
      (extChartAt I p).target := by
    rwa [← h_eq]
  have hρ_V' : (extChartAt I p).symm ''
      closedBall (extChartAt (I.restrictScalars ℝ) p p) ρ.rOut ⊆ V := by
    intro w ⟨y, hy, hyw⟩
    exact hρ_V ⟨y, hy, by rw [h_eq]; exact hyw⟩
  let K₀ : Set E := closedBall (extChartAt (I.restrictScalars ℝ) p p) ρ.rOut
  have hK₀_comp : IsCompact K₀ := isCompact_closedBall _ ρ.rOut
  obtain ⟨M₀, hM₀⟩ := hK₀_comp.exists_bound_of_continuousOn hq_sm.continuous.continuousOn
  let c : ℝ := 1 / (8 * (max M₀ 0 + 1))
  have hc_pos : 0 < c := by positivity
  let g : E → ℝ := fun z ↦ ρ z * (c * q z)
  have hg_sm : ContDiff ℝ ∞ g := ρ.contDiff.mul (contDiff_const.mul hq_sm)
  have hg_supp : tsupport g ⊆ K₀ :=
    (tsupport_mul_subset_left (f := (ρ : E → ℝ)) (g := fun z ↦ c * q z)).trans
      (by rw [ρ.tsupport_eq])
  let G : M → ℝ := liftRealChartFun I p g
  have hG_sm : ContMDiff (I.restrictScalars ℝ) 𝓘(ℝ) ∞ G :=
    (liftRealChartFun_contMDiff I p hK₀_comp hρ_tgt' hg_sm hg_supp).1
  let v : M → ℝ := fun w ↦ (3 / 4 : ℝ) + G w
  let B : Set E := ball (extChartAt (I.restrictScalars ℝ) p p) ρ.rIn
  let W : Set M := (extChartAt I p).source ∩ extChartAt I p ⁻¹' B
  have hW_open : IsOpen W := isOpen_extChartAt_preimage' p isOpen_ball
  have hpW : p ∈ W :=
    ⟨mem_extChartAt_source p, by rw [Set.mem_preimage, ← h_pt]; exact mem_ball_self ρ.rIn_pos⟩
  have hW_src : W ⊆ (extChartAt I p).source := inter_subset_left
  have hW_V : W ⊆ V := fun w hw ↦ hρ_V' ⟨extChartAt I p w,
    closedBall_subset_closedBall ρ.rIn_lt_rOut.le (ball_subset_closedBall hw.2),
    (extChartAt I p).left_inv hw.1⟩
  have hv_sm : ContMDiff (I.restrictScalars ℝ) 𝓘(ℝ) ∞ v := contMDiff_const.add hG_sm
  have hv_bd : ∀ w, 1 / 2 < v w ∧ v w < 1 := fun w ↦ by
    dsimp only [v, G]
    by_cases hw : w ∈ (extChartAt I p).source
    · rw [liftRealChartFun_eq_of_mem I hw]
      by_cases hw_ball : extChartAt I p w ∈ K₀
      · have hq_nn : 0 ≤ q (extChartAt I p w) := sq_nonneg _
        have hq_le : q (extChartAt I p w) ≤ max M₀ 0 + 1 := by
          have h1 := hM₀ (extChartAt I p w) hw_ball
          rw [Real.norm_eq_abs] at h1
          exact (le_abs_self _).trans (h1.trans ((le_max_left M₀ 0).trans (by linarith)))
        have hcg_nn : 0 ≤ ρ (extChartAt I p w) * (c * q (extChartAt I p w)) :=
          mul_nonneg ρ.nonneg (mul_nonneg hc_pos.le hq_nn)
        have hcg_le : ρ (extChartAt I p w) * (c * q (extChartAt I p w)) ≤ 1 / 8 := by
          have hmul : c * q (extChartAt I p w) ≤ c * (max M₀ 0 + 1) :=
            mul_le_mul_of_nonneg_left hq_le hc_pos.le
          have hc_eq : c * (max M₀ 0 + 1) = 1 / 8 := by
            dsimp [c]; field_simp [(by positivity : 0 < max M₀ 0 + 1).ne']
          calc ρ (extChartAt I p w) * (c * q (extChartAt I p w))
              ≤ 1 * (c * q (extChartAt I p w)) :=
                mul_le_mul_of_nonneg_right ρ.le_one (mul_nonneg hc_pos.le hq_nn)
            _ = c * q (extChartAt I p w) := one_mul _
            _ ≤ c * (max M₀ 0 + 1) := hmul
            _ = 1 / 8 := hc_eq
        constructor <;> linarith
      · have hρ_zero : ρ (extChartAt I p w) = 0 := by
          have : extChartAt I p w ∉ tsupport (ρ : E → ℝ) := by rwa [ρ.tsupport_eq]
          exact image_eq_zero_of_notMem_tsupport this
        simp only [g, hρ_zero, zero_mul, add_zero]
        constructor <;> norm_num
    · rw [liftRealChartFun_eq_zero_of_notMem I hw, add_zero]
      constructor <;> norm_num
  have hB_tgt : B ⊆ (extChartAt I p).target := fun z hz ↦
    hρ_tgt' (closedBall_subset_closedBall ρ.rIn_lt_rOut.le (ball_subset_closedBall hz))
  have hB_eq : (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' W = B := by
    ext z
    constructor
    · intro hz
      have hz' : extChartAt I p ((extChartAt I p).symm z) ∈ B := hz.2.2
      rwa [(extChartAt I p).right_inv hz.1] at hz'
    · intro hz
      have hzt : z ∈ (extChartAt I p).target := hB_tgt hz
      refine ⟨hzt, (extChartAt I p).map_target hzt, ?_⟩
      rw [Set.mem_preimage, (extChartAt I p).right_inv hzt]
      exact hz
  have hq_strict : ∀ z : E, TauCeti.IsStrictlyPlurisubharmonicAt (fun y ↦ 3 / 4 + c * q y) z :=
    fun z ↦ by
      have hq_at : TauCeti.IsStrictlyPlurisubharmonicAt q z :=
        TauCeti.isStrictlyPlurisubharmonicAt_norm_sq_sub_comp
          L.toContinuousLinearMap.contDiff.contDiffAt
          (by rw [L.fderiv]; exact L.injective)
      let φ : ℝ → ℝ := fun t ↦ 3 / 4 + c * t
      have hφ_sm : ContDiffAt ℝ 2 φ (q z) :=
        (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt
      have hφ_d1 : deriv φ (q z) = c := by
        have hd : HasDerivAt φ c (q z) := by
          simpa [φ] using ((hasDerivAt_id (q z)).const_mul c).const_add (3 / 4 : ℝ)
        exact hd.deriv
      have hφ_d2 : iteratedDeriv 2 φ (q z) = 0 := by
        have hderiv : deriv φ = fun _ ↦ c := funext fun t ↦ by
          simp [φ]
        rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv, deriv_const]
      exact hq_at.scalar_comp hφ_sm (hq_sm.of_le (by simp)).contDiffAt
        (by rwa [hφ_d1]) (by rw [hφ_d2])
  have hB_strict : IsStrictlyPlurisubharmonicOn (fun z ↦ ((3 / 4 + c * q z : ℝ) : EReal)) B := by
    refine isStrictlyPlurisubharmonicOn_coe_of_isStrictlyPlurisubharmonicAt isOpen_ball
      (nonempty_ball.2 ρ.rIn_pos) ?_ fun z _ ↦ hq_strict z
    exact (contDiff_const.add (contDiff_const.mul (hq_sm.of_le (by simp)))).contDiffOn
  have hW_strict : IsManifoldStrictlyPlurisubharmonicOn I (fun w ↦ (v w : EReal)) W := by
    refine isManifoldStrictlyPlurisubharmonicOn_of_chart I hW_open hW_src ?_
    rw [hB_eq]
    refine hB_strict.congr fun z hz ↦ ?_
    have hz_src : (extChartAt I p).symm z ∈ (extChartAt I p).source :=
      (extChartAt I p).map_target (hB_tgt hz)
    have hρ_one : ρ z = 1 := ρ.one_of_mem_closedBall (ball_subset_closedBall hz)
    dsimp only [Function.comp_apply, v, G]
    rw [liftRealChartFun_eq_of_mem I hz_src, (extChartAt I p).right_inv (hB_tgt hz)]
    dsimp only [g]
    rw [hρ_one, one_mul]
  exact ⟨v, W, hW_open, hpW, hW_V, hv_sm, hv_bd, hW_strict⟩

end ManifoldStrictPsh

end Complex
