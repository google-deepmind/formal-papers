module

public import PaperLib.Probability.ProbabilisticMetric.SibleyMetric
public import PaperLib.Probability.ProbabilisticMetric.TConormDuality

/-!
# Triangle Functions, Pullback Transport, and Supremum Convolution Basics

This module constructs the pullback order isomorphism `comapOrderIso Φ` and homeomorphism
`comapHomeomorph Φ` on `(Δ⁺, d_L)` induced by an order automorphism `Φ : ℝ≥0∞ ≃o ℝ≥0∞`, defines
Šerstnev triangle functions (`IsTriangleFunction`) and Schweizer–Sklar supremum convolutions
`tauOp T L` and `tauAddOp T` on `Δ⁺`, establishes monotonicity, boundary evaluations (on `ε₀`,
`ε_⊤`, `V_p`, and `ε_a` vs `ε_b`), and proves isomorphism transport of `IsRawTriangleFunction` and
`IsContinuousRawTriangleFunction`.

## Main declarations

* `ProbabilityTheory.DistanceDistributionFun.comapOrderIso`,
  `ProbabilityTheory.DistanceDistributionFun.comapHomeomorph`: order-isomorphism and
  homeomorphism transport `f ↦ f ∘ Φ` induced by `Φ : ℝ≥0∞ ≃o ℝ≥0∞`.
* `ProbabilityTheory.IsTriangleFunction`, `ProbabilityTheory.tauOp`,
  `ProbabilityTheory.tauAddOp`, `ProbabilityTheory.MapsIntoDistanceDistribution`,
  `ProbabilityTheory.toTriangleOp`, `ProbabilityTheory.IsRawTriangleFunction`,
  `ProbabilityTheory.IsContinuousRawTriangleFunction`: triangle functions on `Δ⁺` and the raw
  supremum convolution `τ_{T, L}` together with predicates expressing membership in `Δ⁺` and the
  triangle-function axioms.
* `ProbabilityTheory.tauOp_mono_args`, `ProbabilityTheory.tauOp_top`,
  `ProbabilityTheory.tauOp_zero`, `ProbabilityTheory.tauOp_monotone`,
  `ProbabilityTheory.tauOp_step_zero_right`, `ProbabilityTheory.tauOp_step_zero_left`,
  `ProbabilityTheory.tauOp_step_top_right`, `ProbabilityTheory.tauOp_step_top_left`,
  `ProbabilityTheory.tauOp_constInterior`, `ProbabilityTheory.tauOp_step_step`,
  `ProbabilityTheory.tauOp_comapOrderIso`, `ProbabilityTheory.isRawTriangleFunction_tauOp_congr`,
  `ProbabilityTheory.isContinuousRawTriangleFunction_tauOp_congr`: monotonicity, boundary
  evaluations, and isomorphism transport for `τ_{T, L}`.

## References

* Hongliang Lai, Mengyu Luo, Jie Zhang, *When is the operation $τ_{T,L}$ a triangle function on
  $\Delta^+$?*, arXiv:2510.26439 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal unitInterval

namespace ProbabilityTheory

namespace DistanceDistributionFun

/-! ### 1. Pullback Order Isomorphism and Homeomorphism on `Δ⁺` -/

/-- Pullback `Φ^* f = f ∘ Φ` of an order isomorphism `Φ : ℝ≥0∞ ≃o ℝ≥0∞`, as an order isomorphism
of `DistanceDistributionFun` onto itself. -/
def comapOrderIso (Φ : ℝ≥0∞ ≃o ℝ≥0∞) : DistanceDistributionFun ≃o DistanceDistributionFun where
  toFun f := ofISupLt (fun x ↦ f (Φ x))
    (by have h0 : Φ 0 = 0 := Φ.map_bot; rw [h0, f.map_zero])
    (by rw [Φ.map_top, f.map_top])
    (fun _ _ hxy ↦ f.monotone (Φ.monotone hxy))
    (fun x hx0 hxtop ↦ by
      have hΦ0 : 0 < Φ x := by simpa [show Φ 0 = 0 from Φ.map_bot] using Φ.strictMono hx0
      have hΦtop : Φ x < ⊤ := by simpa [Φ.map_top] using Φ.strictMono hxtop
      rw [f.apply_eq_iSup_lt hΦ0 hΦtop]
      refine le_antisymm ?_ (iSup₂_le fun t ht ↦ le_iSup₂_of_le (Φ t) (Φ.strictMono ht) le_rfl)
      refine iSup₂_le fun s hs ↦ le_iSup₂_of_le (Φ.symm s) ?_ (by simp)
      simpa using Φ.symm.strictMono hs)
  invFun f := ofISupLt (fun x ↦ f (Φ.symm x))
    (by have h0 : Φ.symm 0 = 0 := Φ.symm.map_bot; rw [h0, f.map_zero])
    (by rw [Φ.symm.map_top, f.map_top])
    (fun _ _ hxy ↦ f.monotone (Φ.symm.monotone hxy))
    (fun x hx0 hxtop ↦ by
      have hΦ0 : 0 < Φ.symm x := by
        simpa [show Φ.symm 0 = 0 from Φ.symm.map_bot] using Φ.symm.strictMono hx0
      have hΦtop : Φ.symm x < ⊤ := by simpa [Φ.symm.map_top] using Φ.symm.strictMono hxtop
      rw [f.apply_eq_iSup_lt hΦ0 hΦtop]
      refine le_antisymm ?_
        (iSup₂_le fun t ht ↦ le_iSup₂_of_le (Φ.symm t) (Φ.symm.strictMono ht) le_rfl)
      refine iSup₂_le fun s hs ↦ le_iSup₂_of_le (Φ s) ?_ (by simp)
      simpa using Φ.strictMono hs)
  left_inv f := by
    apply DistanceDistributionFun.ext; intro x
    change f (Φ (Φ.symm x)) = f x; simp
  right_inv f := by
    apply DistanceDistributionFun.ext; intro x
    change f (Φ.symm (Φ x)) = f x; simp
  map_rel_iff' := fun {f g} ↦ ⟨fun h x ↦ by
    have hx := h (Φ.symm x)
    change f (Φ (Φ.symm x)) ≤ g (Φ (Φ.symm x)) at hx
    simpa using hx, fun h x ↦ h (Φ x)⟩

@[simp]
theorem comapOrderIso_apply (Φ : ℝ≥0∞ ≃o ℝ≥0∞) (f : DistanceDistributionFun) (x : ℝ≥0∞) :
    comapOrderIso Φ f x = f (Φ x) :=
  rfl

@[simp]
theorem comapOrderIso_symm_apply (Φ : ℝ≥0∞ ≃o ℝ≥0∞) (f : DistanceDistributionFun) (x : ℝ≥0∞) :
    (comapOrderIso Φ).symm f x = f (Φ.symm x) :=
  rfl

@[simp]
theorem comapOrderIso_step (Φ : ℝ≥0∞ ≃o ℝ≥0∞) (r : ℝ≥0∞) :
    comapOrderIso Φ (step (Φ r)) = step r := by
  ext x
  rw [comapOrderIso_apply, step_apply, step_apply]
  have h1 : Φ r < Φ x ↔ r < x := Φ.lt_iff_lt
  have h2 : Φ x = ⊤ ↔ x = ⊤ := ⟨fun h ↦ Φ.injective (h.trans Φ.map_top.symm), fun h ↦ by simp [h]⟩
  simp [h1, h2]

@[simp]
theorem comapOrderIso_constInterior (Φ : ℝ≥0∞ ≃o ℝ≥0∞) (p : I) :
    comapOrderIso Φ (constInterior p) = constInterior p := by
  ext x
  rw [comapOrderIso_apply, constInterior_apply, constInterior_apply]
  have h0_eq : Φ 0 = 0 := Φ.map_bot
  have h0 : Φ x = 0 ↔ x = 0 :=
    ⟨fun h ↦ Φ.injective (h.trans h0_eq.symm), fun h ↦ by simp [h, h0_eq]⟩
  have htop : Φ x = ⊤ ↔ x = ⊤ :=
    ⟨fun h ↦ Φ.injective (h.trans Φ.map_top.symm), fun h ↦ by simp [h]⟩
  simp [h0, htop]

/-- Continuity of the pullback map `comapOrderIso Φ` on `(Δ⁺, d_L)`. -/
@[continuity, fun_prop]
theorem continuous_comapOrderIso (Φ : ℝ≥0∞ ≃o ℝ≥0∞) : Continuous (comapOrderIso Φ) := by
  refine continuous_iff_seqContinuous.mpr fun F f hF ↦ ?_
  rw [tendsto_dist_iff_forall_continuousAt] at hF ⊢
  intro x hx0 hxtop hcont
  have hΦ0 : 0 < Φ x := by simpa [show Φ 0 = 0 from Φ.map_bot] using Φ.strictMono hx0
  have hΦtop : Φ x < ⊤ := by simpa [Φ.map_top] using Φ.strictMono hxtop
  have hcont_f : ContinuousAt f (Φ x) := by
    have hcomp : ContinuousAt (fun y : ℝ≥0∞ ↦ comapOrderIso Φ f (Φ.symm y)) (Φ x) :=
      (by simpa using hcont : ContinuousAt (comapOrderIso Φ f) (Φ.symm (Φ x))).comp
        Φ.symm.continuous.continuousAt
    simpa [comapOrderIso_apply] using hcomp
  simpa [comapOrderIso_apply] using hF (Φ x) hΦ0 hΦtop hcont_f

/-- Pullback `Φ^* f = f ∘ Φ` of an order isomorphism `Φ : ℝ≥0∞ ≃o ℝ≥0∞`, bundled as a
homeomorphism of `(Δ⁺, d_L)` onto itself. -/
def comapHomeomorph (Φ : ℝ≥0∞ ≃o ℝ≥0∞) : DistanceDistributionFun ≃ₜ DistanceDistributionFun where
  toEquiv := (comapOrderIso Φ).toEquiv
  continuous_toFun := continuous_comapOrderIso Φ
  continuous_invFun := (continuous_comapOrderIso Φ.symm).congr fun f ↦ by ext x; simp

@[simp]
theorem comapHomeomorph_apply (Φ : ℝ≥0∞ ≃o ℝ≥0∞) (f : DistanceDistributionFun) :
    comapHomeomorph Φ f = comapOrderIso Φ f :=
  rfl

@[simp]
theorem comapHomeomorph_symm_apply (Φ : ℝ≥0∞ ≃o ℝ≥0∞) (f : DistanceDistributionFun) :
    (comapHomeomorph Φ).symm f = (comapOrderIso Φ).symm f :=
  rfl

end DistanceDistributionFun

/-! ### 2. Triangle Functions and Supremum Convolution `τ_{T, L}` -/

open DistanceDistributionFun

/-- A **triangle function** on `Δ⁺` (`DistanceDistributionFun`) is a commutative, associative,
coordinatewise monotone binary operation having `step 0` (`ε₀`) as identity. -/
def IsTriangleFunction
    (τ : DistanceDistributionFun → DistanceDistributionFun → DistanceDistributionFun) : Prop :=
  (∀ f g : DistanceDistributionFun, τ f g = τ g f) ∧
    (∀ f g h : DistanceDistributionFun, τ (τ f g) h = τ f (τ g h)) ∧
    (∀ ⦃f₁ f₂ g₁ g₂ : DistanceDistributionFun⦄,
      f₁ ≤ f₂ → g₁ ≤ g₂ → τ f₁ g₁ ≤ τ f₂ g₂) ∧
    (∀ f : DistanceDistributionFun, τ f (step 0) = f)

@[simp, grind =]
theorem isTriangleFunction_iff
    {τ : DistanceDistributionFun → DistanceDistributionFun → DistanceDistributionFun} :
    IsTriangleFunction τ ↔
      (∀ f g : DistanceDistributionFun, τ f g = τ g f) ∧
        (∀ f g h : DistanceDistributionFun, τ (τ f g) h = τ f (τ g h)) ∧
        (∀ ⦃f₁ f₂ g₁ g₂ : DistanceDistributionFun⦄,
          f₁ ≤ f₂ → g₁ ≤ g₂ → τ f₁ g₁ ≤ τ f₂ g₂) ∧
        (∀ f : DistanceDistributionFun, τ f (step 0) = f) :=
  Iff.rfl

namespace IsTriangleFunction

variable {τ : DistanceDistributionFun → DistanceDistributionFun → DistanceDistributionFun}

/-- Commutativity of a triangle function. -/
theorem comm (hτ : IsTriangleFunction τ) (f g : DistanceDistributionFun) : τ f g = τ g f :=
  hτ.1 f g

/-- Associativity of a triangle function. -/
theorem assoc (hτ : IsTriangleFunction τ) (f g h : DistanceDistributionFun) :
    τ (τ f g) h = τ f (τ g h) :=
  hτ.2.1 f g h

/-- Joint monotonicity of a triangle function. -/
theorem mono (hτ : IsTriangleFunction τ) {f₁ f₂ g₁ g₂ : DistanceDistributionFun}
    (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) : τ f₁ g₁ ≤ τ f₂ g₂ :=
  hτ.2.2.1 hf hg

/-- Left monotonicity of a triangle function. -/
theorem mono_left (hτ : IsTriangleFunction τ) {f₁ f₂ : DistanceDistributionFun} (hf : f₁ ≤ f₂)
    (g : DistanceDistributionFun) : τ f₁ g ≤ τ f₂ g :=
  hτ.2.2.1 hf le_rfl

/-- Right monotonicity of a triangle function. -/
theorem mono_right (hτ : IsTriangleFunction τ) (f : DistanceDistributionFun)
    {g₁ g₂ : DistanceDistributionFun} (hg : g₁ ≤ g₂) : τ f g₁ ≤ τ f g₂ :=
  hτ.2.2.1 le_rfl hg

/-- Right identity `τ f (step 0) = f` of a triangle function. -/
theorem op_step_zero (hτ : IsTriangleFunction τ) (f : DistanceDistributionFun) :
    τ f (step 0) = f :=
  hτ.2.2.2 f

/-- Left identity `τ (step 0) f = f` of a triangle function. -/
theorem step_zero_op (hτ : IsTriangleFunction τ) (f : DistanceDistributionFun) :
    τ (step 0) f = f :=
  (hτ.comm (step 0) f).trans (hτ.op_step_zero f)

/-- Construct `IsTriangleFunction τ` from commutativity, associativity, coordinatewise monotonicity,
and left identity `τ (step 0) f = f`. -/
theorem of_step_zero_left
    (hcomm : ∀ f g : DistanceDistributionFun, τ f g = τ g f)
    (hassoc : ∀ f g h : DistanceDistributionFun, τ (τ f g) h = τ f (τ g h))
    (hmono : ∀ ⦃f₁ f₂ g₁ g₂ : DistanceDistributionFun⦄,
      f₁ ≤ f₂ → g₁ ≤ g₂ → τ f₁ g₁ ≤ τ f₂ g₂)
    (hid : ∀ f : DistanceDistributionFun, τ (step 0) f = f) : IsTriangleFunction τ :=
  ⟨hcomm, hassoc, hmono, fun f ↦ (hcomm f (step 0)).trans (hid f)⟩

end IsTriangleFunction

/-- The Schweizer–Sklar supremum convolution `τ_{T, L}(f, g)(x) = sup_{L(u, v) = x} T(f(u), g(v))`
defined unconditionally as a function `ℝ≥0∞ → I`. -/
def tauOp (T : I → I → I) (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (f g : DistanceDistributionFun)
    (x : ℝ≥0∞) : I :=
  ⨆ (u : ℝ≥0∞) (v : ℝ≥0∞) (_ : L u v = x), T (f u) (g v)

/-- Definitional unfolding of `tauOp`. -/
theorem tauOp_def (T : I → I → I) (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (f g : DistanceDistributionFun)
    (x : ℝ≥0∞) :
    tauOp T L f g x = ⨆ (u : ℝ≥0∞) (v : ℝ≥0∞) (_ : L u v = x), T (f u) (g v) := by
  rw [tauOp]

/-- Lower bound for `tauOp` from a single pair `(u, v)` with `L u v = x`. -/
theorem le_tauOp {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} {f g : DistanceDistributionFun}
    {x u v : ℝ≥0∞} (huv : L u v = x) : T (f u) (g v) ≤ tauOp T L f g x := by
  rw [tauOp_def]
  exact le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le huv le_rfl))

/-- Upper bound criterion for `tauOp`. -/
theorem tauOp_le {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} {f g : DistanceDistributionFun}
    {x : ℝ≥0∞} {a : I} (h : ∀ u v : ℝ≥0∞, L u v = x → T (f u) (g v) ≤ a) :
    tauOp T L f g x ≤ a := by
  rw [tauOp_def]
  exact iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun huv ↦ h u v huv

/-- The additive supremum convolution `τ_T = τ_{T, +}` on `Δ⁺`. -/
def tauAddOp (T : I → I → I) (f g : DistanceDistributionFun) (x : ℝ≥0∞) : I :=
  tauOp T tconormAdd f g x

/-- Definitional unfolding of `tauAddOp`. -/
theorem tauAddOp_def (T : I → I → I) (f g : DistanceDistributionFun) (x : ℝ≥0∞) :
    tauAddOp T f g x = tauOp T tconormAdd f g x := by
  rw [tauAddOp]

@[simp, grind =]
theorem tauAddOp_eq (T : I → I → I) (f g : DistanceDistributionFun) (x : ℝ≥0∞) :
    tauAddOp T f g x = tauOp T tconormAdd f g x :=
  tauAddOp_def T f g x

/-- Predicate asserting that a raw binary map `M : Δ⁺ → Δ⁺ → ℝ≥0∞ → I` takes values in `Δ⁺`
for all pairs `(f, g)`. -/
def MapsIntoDistanceDistribution
    (M : DistanceDistributionFun → DistanceDistributionFun → ℝ≥0∞ → I) : Prop :=
  ∀ f g : DistanceDistributionFun,
    M f g 0 = 0 ∧ M f g ⊤ = 1 ∧ Monotone (M f g) ∧
      ∀ x : ℝ≥0∞, 0 < x → x < ⊤ → ContinuousWithinAt (M f g) (Set.Iio x) x

@[simp, grind =]
theorem mapsIntoDistanceDistribution_iff
    {M : DistanceDistributionFun → DistanceDistributionFun → ℝ≥0∞ → I} :
    MapsIntoDistanceDistribution M ↔
      ∀ f g : DistanceDistributionFun,
        M f g 0 = 0 ∧ M f g ⊤ = 1 ∧ Monotone (M f g) ∧
          ∀ x : ℝ≥0∞, 0 < x → x < ⊤ → ContinuousWithinAt (M f g) (Set.Iio x) x :=
  Iff.rfl

/-- Lift a raw map `M` satisfying `MapsIntoDistanceDistribution M` to a binary operation on
`DistanceDistributionFun`. -/
def toTriangleOp (M : DistanceDistributionFun → DistanceDistributionFun → ℝ≥0∞ → I)
    (hM : MapsIntoDistanceDistribution M) (f g : DistanceDistributionFun) :
    DistanceDistributionFun where
  toFun := M f g
  map_zero' := (hM f g).1
  map_top' := (hM f g).2.1
  monotone' := (hM f g).2.2.1
  leftContinuous' := (hM f g).2.2.2

@[simp]
theorem toTriangleOp_apply
    (M : DistanceDistributionFun → DistanceDistributionFun → ℝ≥0∞ → I)
    (hM : MapsIntoDistanceDistribution M) (f g : DistanceDistributionFun) (x : ℝ≥0∞) :
    toTriangleOp M hM f g x = M f g x :=
  rfl

/-- Predicate asserting that a raw map `M : Δ⁺ → Δ⁺ → ℝ≥0∞ → I` maps `Δ⁺ × Δ⁺` into `Δ⁺` and
defines a triangle function on `Δ⁺`. -/
def IsRawTriangleFunction
    (M : DistanceDistributionFun → DistanceDistributionFun → ℝ≥0∞ → I) : Prop :=
  ∃ τ : DistanceDistributionFun → DistanceDistributionFun → DistanceDistributionFun,
    IsTriangleFunction τ ∧ ∀ f g x, τ f g x = M f g x

@[simp, grind =]
theorem isRawTriangleFunction_iff
    {M : DistanceDistributionFun → DistanceDistributionFun → ℝ≥0∞ → I} :
    IsRawTriangleFunction M ↔
      ∃ τ : DistanceDistributionFun → DistanceDistributionFun → DistanceDistributionFun,
        IsTriangleFunction τ ∧ ∀ f g x, τ f g x = M f g x :=
  Iff.rfl

/-- Any raw triangle function maps `Δ⁺ × Δ⁺` into `Δ⁺`. -/
theorem IsRawTriangleFunction.mapsIntoDistanceDistribution
    {M : DistanceDistributionFun → DistanceDistributionFun → ℝ≥0∞ → I}
    (hM : IsRawTriangleFunction M) : MapsIntoDistanceDistribution M := by
  obtain ⟨τ, _, hτ⟩ := hM
  intro f g
  have hfun : M f g = ⇑(τ f g) := funext fun x ↦ (hτ f g x).symm
  rw [hfun]
  exact ⟨(τ f g).map_zero, (τ f g).map_top, (τ f g).monotone, fun x hx0 hxtop ↦
    (τ f g).leftContinuous hx0 hxtop⟩

/-- Given `hM : MapsIntoDistanceDistribution M`, `M` is a raw triangle function if and only if
its bundled lift `toTriangleOp M hM` satisfies `IsTriangleFunction`. -/
theorem isRawTriangleFunction_iff_toTriangleOp
    {M : DistanceDistributionFun → DistanceDistributionFun → ℝ≥0∞ → I}
    (hM : MapsIntoDistanceDistribution M) :
    IsRawTriangleFunction M ↔ IsTriangleFunction (toTriangleOp M hM) := by
  refine ⟨fun ⟨τ, hτ, hEq⟩ ↦ ?_, fun htri ↦ ⟨toTriangleOp M hM, htri, fun _ _ _ ↦ rfl⟩⟩
  have hfun : τ = toTriangleOp M hM := by
    funext f g; apply DistanceDistributionFun.ext; intro x; exact hEq f g x
  rwa [← hfun]

/-- Predicate asserting that a raw map `M : Δ⁺ → Δ⁺ → ℝ≥0∞ → I` maps `Δ⁺ × Δ⁺` into `Δ⁺` and
defines a jointly continuous triangle function on `(Δ⁺, d_L)`. -/
def IsContinuousRawTriangleFunction
    (M : DistanceDistributionFun → DistanceDistributionFun → ℝ≥0∞ → I) : Prop :=
  ∃ τ : DistanceDistributionFun → DistanceDistributionFun → DistanceDistributionFun,
    IsTriangleFunction τ ∧ Continuous (Function.uncurry τ) ∧ ∀ f g x, τ f g x = M f g x

@[simp, grind =]
theorem isContinuousRawTriangleFunction_iff
    {M : DistanceDistributionFun → DistanceDistributionFun → ℝ≥0∞ → I} :
    IsContinuousRawTriangleFunction M ↔
      ∃ τ : DistanceDistributionFun → DistanceDistributionFun → DistanceDistributionFun,
        IsTriangleFunction τ ∧ Continuous (Function.uncurry τ) ∧ ∀ f g x, τ f g x = M f g x :=
  Iff.rfl

/-- Every continuous raw triangle function is a raw triangle function. -/
theorem IsContinuousRawTriangleFunction.isRawTriangleFunction
    {M : DistanceDistributionFun → DistanceDistributionFun → ℝ≥0∞ → I}
    (hM : IsContinuousRawTriangleFunction M) : IsRawTriangleFunction M := by
  obtain ⟨τ, hτ, _, hEq⟩ := hM
  exact ⟨τ, hτ, hEq⟩

/-! ### 3. Monotonicity, Boundary Evaluations, and Isomorphism Transport -/

private lemma tauOp_flip (T : I → I → I) (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞)
    (f g : DistanceDistributionFun) (x : ℝ≥0∞) :
    tauOp (fun a b ↦ T b a) (fun u v ↦ L v u) g f x = tauOp T L f g x := by
  refine le_antisymm ?_ ?_
  · exact tauOp_le fun u v huv ↦ le_tauOp (T := T) (L := L) (u := v) (v := u) huv
  · exact tauOp_le fun u v huv ↦
      le_tauOp (T := fun a b ↦ T b a) (L := fun u v ↦ L v u) (u := v) (v := u) huv

private lemma isTNormPreOp_flip {T : I → I → I} (hT : IsTNormPreOp T) :
    IsTNormPreOp (fun a b ↦ T b a) :=
  isTNormPreOp_iff.mpr ⟨fun _ _ _ _ ha hb ↦ hT.mono hb ha, hT.one_mul, hT.mul_one⟩

private lemma isTConorm_flip {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L) :
    IsTConorm (fun u v ↦ L v u) := by
  refine isTConorm_iff.mpr ⟨fun u v w ↦ ?_, fun u v ↦ hL.comm v u,
    fun _ _ _ _ hu hv ↦ hL.mono hv hu, fun u ↦ hL.zero_right u⟩
  calc
    L w (L v u) = L (L v u) w := hL.comm _ _
    _ = L (L u v) w := by rw [hL.comm v u]
    _ = L u (L v w) := hL.assoc u v w
    _ = L u (L w v) := by rw [hL.comm v w]
    _ = L (L w v) u := hL.comm _ _

/-- Coordinatewise monotonicity of `tauOp T L` in `(f, g)` for `T ∈ 𝒯`. -/
theorem tauOp_mono_args {T : I → I → I} (hT : IsTNormPreOp T) (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞)
    {f₁ f₂ g₁ g₂ : DistanceDistributionFun} (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) (x : ℝ≥0∞) :
    tauOp T L f₁ g₁ x ≤ tauOp T L f₂ g₂ x :=
  tauOp_le fun u v huv ↦ (hT.mono (hf u) (hg v)).trans (le_tauOp huv)

/-- Endpoint evaluation `tauOp T L f g ⊤ = 1` for `T ∈ 𝒯` and `L ∈ ℒ`. -/
theorem tauOp_top {T : I → I → I} (hT : IsTNormPreOp T) {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConormPreOp L) (f g : DistanceDistributionFun) :
    tauOp T L f g ⊤ = 1 := by
  refine le_antisymm unitInterval.le_one' ?_
  calc
    (1 : I) = T (f ⊤) (g ⊤) := by rw [f.map_top, g.map_top, hT.mul_one]
    _ ≤ tauOp T L f g ⊤ := le_tauOp hL.top_top

/-- Endpoint evaluation `tauOp T L f g 0 = 0` when `T ∈ 𝒯` and `L` is monotone with `0` as right
identity. -/
theorem tauOp_zero {T : I → I → I} (hT : IsTNormPreOp T) {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hmono : ∀ ⦃u u' v v' : ℝ≥0∞⦄, u ≤ u' → v ≤ v' → L u v ≤ L u' v')
    (h0r : ∀ u : ℝ≥0∞, L u 0 = u) (f g : DistanceDistributionFun) :
    tauOp T L f g 0 = 0 := by
  refine le_antisymm (tauOp_le fun u v huv ↦ ?_) unitInterval.nonneg'
  have hu : u = 0 := le_antisymm ((h0r u).symm.le.trans ((hmono le_rfl bot_le).trans_eq huv)) bot_le
  rw [hu, f.map_zero, hT.zero_mul]

/-- Endpoint evaluation `tauOp T L f g 0 = 0` for `T ∈ 𝒯` and a t-conorm `L`. -/
theorem tauOp_zero_of_isTConorm {T : I → I → I} (hT : IsTNormPreOp T)
    {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L) (f g : DistanceDistributionFun) :
    tauOp T L f g 0 = 0 :=
  tauOp_zero hT (fun _ _ _ _ hu hv ↦ hL.mono hu hv) hL.zero_right f g

/-- Monotonicity of `tauOp T L f g` on `[0, ⊤]` for `T ∈ 𝒯` and `L ∈ ℒ`. -/
theorem tauOp_monotone {T : I → I → I} (hT : IsTNormPreOp T) {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConormPreOp L) (f g : DistanceDistributionFun) :
    Monotone (tauOp T L f g) := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  by_cases hy : y = ⊤
  · subst hy; rw [tauOp_top hT hL]; exact unitInterval.le_one'
  refine tauOp_le fun u v huv ↦ ?_
  by_cases hu0 : u = 0
  · subst hu0; rw [f.map_zero, hT.zero_mul]; exact unitInterval.nonneg'
  by_cases hv0 : v = 0
  · subst hv0; rw [g.map_zero, hT.mul_zero]; exact unitInterval.nonneg'
  have hu_pos : 0 < u := pos_iff_ne_zero.mpr hu0
  have hv_pos : 0 < v := pos_iff_ne_zero.mpr hv0
  have hitv_pos : ∀ {a b : ℝ≥0∞}, 0 < a → 0 < b →
      ContinuousAt (Function.uncurry L) (a, b) := fun {a b} ha hb ↦
    hL.continuousAt (fun h ↦ ha.ne' (congrArg Prod.fst h)) (fun h ↦ hb.ne' (congrArg Prod.snd h))
  by_cases hutop : u = ⊤
  · subst hutop
    have hcont : ContinuousOn (fun t : ℝ≥0∞ ↦ L ⊤ t) (Icc v ⊤) := fun t ht ↦
      ((hitv_pos ENNReal.zero_lt_top (lt_of_lt_of_le hv_pos ht.1)).comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc (le_top : v ≤ ⊤) hcont
      ⟨huv.le.trans hlt.le, le_top.trans_eq hL.top_top.symm⟩
    exact (hT.mono_right (f ⊤) (g.monotone ht_mem.1)).trans (le_tauOp ht_eq)
  by_cases hvtop : v = ⊤
  · subst hvtop
    have hcont : ContinuousOn (fun t : ℝ≥0∞ ↦ L t ⊤) (Icc u ⊤) := fun t ht ↦
      ((hitv_pos (lt_of_lt_of_le hu_pos ht.1) ENNReal.zero_lt_top).comp
        (f := fun s : ℝ≥0∞ ↦ (s, (⊤ : ℝ≥0∞)))
        (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
    obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc (le_top : u ≤ ⊤) hcont
      ⟨huv.le.trans hlt.le, le_top.trans_eq hL.top_top.symm⟩
    exact (hT.mono_left (f.monotone ht_mem.1) (g ⊤)).trans (le_tauOp ht_eq)
  have hcont : ContinuousOn (fun t : ℝ≥0∞ ↦ L (u + t) (v + t)) (Icc 0 ⊤) := fun t _ ↦
    ((hitv_pos (lt_of_lt_of_le hu_pos le_self_add) (lt_of_lt_of_le hv_pos le_self_add)).comp
      (f := fun s : ℝ≥0∞ ↦ (u + s, v + s))
      ((continuousAt_const.add continuousAt_id).prodMk
        (continuousAt_const.add continuousAt_id))).continuousWithinAt
  have hy_mem : y ∈ Icc (L (u + 0) (v + 0)) (L (u + ⊤) (v + ⊤)) := by
    simp only [add_zero, add_top, hL.top_top]; exact ⟨huv.le.trans hlt.le, le_top⟩
  obtain ⟨t, _, ht_eq⟩ := intermediate_value_Icc (bot_le : (0 : ℝ≥0∞) ≤ ⊤) hcont hy_mem
  exact (hT.mono (f.monotone le_self_add) (g.monotone le_self_add)).trans (le_tauOp ht_eq)

/-- Right identity evaluation `tauOp T L f (step 0) x = f x` for `T ∈ 𝒯` and a continuous
t-conorm `L`. -/
theorem tauOp_step_zero_right {T : I → I → I} (hT : IsTNormPreOp T) {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hcL : Continuous (Function.uncurry L))
    (f : DistanceDistributionFun) (x : ℝ≥0∞) :
    tauOp T L f (step 0) x = f x := by
  by_cases hx0 : x = 0
  · subst hx0; rw [tauOp_zero_of_isTConorm hT hL, f.map_zero]
  by_cases hxtop : x = ⊤
  · subst hxtop; rw [tauOp_top hT (hL.isTConormPreOp_of_continuous hcL), f.map_top]
  have hx0' : 0 < x := pos_iff_ne_zero.mpr hx0
  have hxtop' : x < ⊤ := lt_top_iff_ne_top.mpr hxtop
  refine le_antisymm ?_ ?_
  · refine tauOp_le fun u v huv ↦ ?_
    by_cases hv0 : v = 0
    · subst hv0; rw [(step 0).map_zero, hT.mul_zero]; exact unitInterval.nonneg'
    · rw [step_zero_apply (pos_iff_ne_zero.mpr hv0), hT.mul_one]
      exact f.monotone ((hL.le_left u v).trans_eq huv)
  · rw [f.apply_eq_iSup_lt hx0' hxtop']
    refine iSup₂_le fun u hu ↦ ?_
    have hcont : ContinuousOn (fun t : ℝ≥0∞ ↦ L u t) (Icc 0 x) :=
      (hcL.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hx_mem : x ∈ Icc (L u 0) (L u x) := by rw [hL.zero_right]; exact ⟨hu.le, hL.le_right u x⟩
    obtain ⟨v, _, hv_eq⟩ := intermediate_value_Icc (bot_le : (0 : ℝ≥0∞) ≤ x) hcont hx_mem
    have hv0 : v ≠ 0 := fun h0 ↦ by
      dsimp only at hv_eq; rw [h0, hL.zero_right] at hv_eq; exact hu.ne hv_eq
    have heval : f u = T (f u) (step 0 v) := by
      rw [step_zero_apply (pos_iff_ne_zero.mpr hv0), hT.mul_one]
    exact heval.le.trans (le_tauOp hv_eq)

/-- Left identity evaluation `tauOp T L (step 0) f x = f x` for `T ∈ 𝒯` and a continuous
t-conorm `L`. -/
theorem tauOp_step_zero_left {T : I → I → I} (hT : IsTNormPreOp T) {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hcL : Continuous (Function.uncurry L))
    (f : DistanceDistributionFun) (x : ℝ≥0∞) :
    tauOp T L (step 0) f x = f x := by
  rw [← tauOp_flip]
  exact tauOp_step_zero_right (isTNormPreOp_flip hT) (isTConorm_flip hL)
    (hcL.comp continuous_swap) f x

/-- Right absorbing evaluation `tauOp T L f (step ⊤) x = step ⊤ x` for `T ∈ 𝒯` and a continuous
t-conorm `L`. -/
theorem tauOp_step_top_right {T : I → I → I} (hT : IsTNormPreOp T) {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hcL : Continuous (Function.uncurry L))
    (f : DistanceDistributionFun) (x : ℝ≥0∞) :
    tauOp T L f (step ⊤) x = step ⊤ x := by
  by_cases hxtop : x = ⊤
  · subst hxtop; rw [tauOp_top hT (hL.isTConormPreOp_of_continuous hcL), (step ⊤).map_top]
  have hxtop' : x < ⊤ := lt_top_iff_ne_top.mpr hxtop
  rw [step_top_apply hxtop']
  refine le_antisymm (tauOp_le fun u v huv ↦ ?_) unitInterval.nonneg'
  rw [step_top_apply ((hL.le_right u v).trans_lt (huv.symm ▸ hxtop')), hT.mul_zero]

/-- Left absorbing evaluation `tauOp T L (step ⊤) f x = step ⊤ x` for `T ∈ 𝒯` and a continuous
t-conorm `L`. -/
theorem tauOp_step_top_left {T : I → I → I} (hT : IsTNormPreOp T) {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hcL : Continuous (Function.uncurry L))
    (f : DistanceDistributionFun) (x : ℝ≥0∞) :
    tauOp T L (step ⊤) f x = step ⊤ x := by
  rw [← tauOp_flip]
  exact tauOp_step_top_right (isTNormPreOp_flip hT) (isTConorm_flip hL)
    (hcL.comp continuous_swap) f x

/-- Boundary evaluation on interior-constant functions:
`tauOp T L (constInterior p) (constInterior q) x = constInterior (T p q) x`. -/
theorem tauOp_constInterior {T : I → I → I} (hT : IsTNormPreOp T) {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hcL : Continuous (Function.uncurry L)) (p q : I) (x : ℝ≥0∞) :
    tauOp T L (constInterior p) (constInterior q) x = constInterior (T p q) x := by
  by_cases hx0 : x = 0
  · subst hx0; rw [tauOp_zero_of_isTConorm hT hL, (constInterior _).map_zero]
  by_cases hxtop : x = ⊤
  · subst hxtop; rw [tauOp_top hT (hL.isTConormPreOp_of_continuous hcL), (constInterior _).map_top]
  have hx0' : 0 < x := pos_iff_ne_zero.mpr hx0
  have hxtop' : x < ⊤ := lt_top_iff_ne_top.mpr hxtop
  rw [constInterior_apply_of_pos_of_lt_top (T p q) hx0' hxtop']
  refine le_antisymm ?_ ?_
  · refine tauOp_le fun u v huv ↦ ?_
    have hutop : u < ⊤ := (hL.le_left u v).trans_lt (huv.symm ▸ hxtop')
    have hvtop : v < ⊤ := (hL.le_right u v).trans_lt (huv.symm ▸ hxtop')
    have hp : constInterior p u ≤ p := by
      by_cases hu0 : u = 0
      · subst hu0; simp
      · rw [constInterior_apply_of_pos_of_lt_top p (pos_iff_ne_zero.mpr hu0) hutop]
    have hq : constInterior q v ≤ q := by
      by_cases hv0 : v = 0
      · subst hv0; simp
      · rw [constInterior_apply_of_pos_of_lt_top q (pos_iff_ne_zero.mpr hv0) hvtop]
    exact hT.mono hp hq
  · have hcont : ContinuousOn (fun t : ℝ≥0∞ ↦ L t t) (Icc 0 x) :=
      (hcL.comp (continuous_id.prodMk continuous_id)).continuousOn
    have hx_mem : x ∈ Icc (L 0 0) (L x x) := by rw [hL.zero_left]; exact ⟨hx0'.le, hL.le_left x x⟩
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc (bot_le : (0 : ℝ≥0∞) ≤ x) hcont hx_mem
    have hu0 : u ≠ 0 := fun h0 ↦ by
      dsimp only at hu_eq; rw [h0, hL.zero_left] at hu_eq; exact hx0'.ne hu_eq
    have hu_pos : 0 < u := pos_iff_ne_zero.mpr hu0
    have hutop : u < ⊤ := hu_mem.2.trans_lt hxtop'
    have heval : T p q = T (constInterior p u) (constInterior q u) := by
      rw [constInterior_apply_of_pos_of_lt_top p hu_pos hutop,
        constInterior_apply_of_pos_of_lt_top q hu_pos hutop]
    exact heval.le.trans (le_tauOp hu_eq)

/-- Boundary evaluation on unit steps under `(LCS)`:
`tauOp T L (step a) (step b) x = step (L a b) x`. -/
theorem tauOp_step_step {T : I → I → I} (hT : IsTNormPreOp T) {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConorm L) (hcL : Continuous (Function.uncurry L)) (hLCS : SatisfiesLCS L)
    (a b x : ℝ≥0∞) :
    tauOp T L (step a) (step b) x = step (L a b) x := by
  by_cases hx0 : x = 0
  · subst hx0; rw [tauOp_zero_of_isTConorm hT hL, (step _).map_zero]
  by_cases hxtop : x = ⊤
  · subst hxtop; rw [tauOp_top hT (hL.isTConormPreOp_of_continuous hcL), (step _).map_top]
  have hxtop' : x < ⊤ := lt_top_iff_ne_top.mpr hxtop
  by_cases hle : x ≤ L a b
  · rw [step_apply_of_le hle hxtop']
    refine le_antisymm (tauOp_le fun u v huv ↦ ?_) unitInterval.nonneg'
    have hnot : ¬ (a < u ∧ b < v) := fun ⟨hau, hbv⟩ ↦
      (satisfiesLCS_iff.mp hLCS hau hbv (huv.symm ▸ hxtop')).not_ge (huv.le.trans hle)
    rw [not_and_or, not_lt, not_lt] at hnot
    rcases hnot with hua | hvb
    · rw [step_apply_of_le hua ((hL.le_left u v).trans_lt (huv.symm ▸ hxtop')), hT.zero_mul]
    · rw [step_apply_of_le hvb ((hL.le_right u v).trans_lt (huv.symm ▸ hxtop')), hT.mul_zero]
  · have hlt : L a b < x := lt_of_not_ge hle
    rw [step_apply_of_lt hlt]
    refine le_antisymm unitInterval.le_one' ?_
    have hatop : a ≠ ⊤ := ((hL.le_left a b).trans_lt (hlt.trans hxtop')).ne
    have hbtop : b ≠ ⊤ := ((hL.le_right a b).trans_lt (hlt.trans hxtop')).ne
    have hcont : ContinuousOn (fun t : ℝ≥0∞ ↦ L (a + t) (b + t)) (Icc 0 ⊤) :=
      (hcL.comp ((continuous_const.add continuous_id).prodMk
        (continuous_const.add continuous_id))).continuousOn
    have hx_mem : x ∈ Icc (L (a + 0) (b + 0)) (L (a + ⊤) (b + ⊤)) := by
      simp only [add_zero, add_top, hL.top_left]; exact ⟨hlt.le, le_top⟩
    obtain ⟨t, _, ht_eq⟩ := intermediate_value_Icc (bot_le : (0 : ℝ≥0∞) ≤ ⊤) hcont hx_mem
    have ht0 : t ≠ 0 := fun h0 ↦ by
      dsimp only at ht_eq; rw [h0, add_zero, add_zero] at ht_eq; exact hlt.ne ht_eq
    have heval : (1 : I) = T (step a (a + t)) (step b (b + t)) := by
      rw [step_apply_of_lt (ENNReal.lt_add_right hatop ht0),
        step_apply_of_lt (ENNReal.lt_add_right hbtop ht0), hT.mul_one]
    exact heval.le.trans (le_tauOp ht_eq)

/-- Isomorphism transport of `tauOp`: if `Φ (L₁ u v) = L₂ (Φ u) (Φ v)` for all `u, v`, then
`tauOp T L₁ (comapOrderIso Φ f) (comapOrderIso Φ g) x = tauOp T L₂ f g (Φ x)`. -/
theorem tauOp_comapOrderIso (T : I → I → I) {L₁ L₂ : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (Φ : ℝ≥0∞ ≃o ℝ≥0∞) (hΦ : ∀ u v : ℝ≥0∞, Φ (L₁ u v) = L₂ (Φ u) (Φ v))
    (f g : DistanceDistributionFun) (x : ℝ≥0∞) :
    tauOp T L₁ (comapOrderIso Φ f) (comapOrderIso Φ g) x = tauOp T L₂ f g (Φ x) := by
  refine le_antisymm ?_ ?_
  · refine tauOp_le fun u v huv ↦ ?_
    rw [comapOrderIso_apply, comapOrderIso_apply]
    exact le_tauOp ((hΦ u v).symm.trans (congrArg Φ huv))
  · refine tauOp_le fun u' v' huv' ↦ ?_
    have hL₁ : L₁ (Φ.symm u') (Φ.symm v') = x := Φ.injective <| by simpa [hΦ] using huv'
    have heval : T (f u') (g v') =
        T (comapOrderIso Φ f (Φ.symm u')) (comapOrderIso Φ g (Φ.symm v')) := by
      simp [comapOrderIso_apply]
    exact heval.le.trans (le_tauOp hL₁)

private lemma isTriangleFunction_conj_comap (Φ : ℝ≥0∞ ≃o ℝ≥0∞)
    {τ₁ : DistanceDistributionFun → DistanceDistributionFun → DistanceDistributionFun}
    (hτ₁ : IsTriangleFunction τ₁) :
    IsTriangleFunction (fun f g ↦
      (comapOrderIso Φ).symm (τ₁ (comapOrderIso Φ f) (comapOrderIso Φ g))) := by
  refine ⟨fun f g ↦ ?_, fun f g h ↦ ?_, fun f₁ f₂ g₁ g₂ hf hg ↦ ?_, fun f ↦ ?_⟩
  · simp [hτ₁.comm]
  · simp [hτ₁.assoc]
  · exact (comapOrderIso Φ).symm.monotone
      (hτ₁.mono ((comapOrderIso Φ).monotone hf) ((comapOrderIso Φ).monotone hg))
  · have hstep : comapOrderIso Φ (step 0) = step 0 := by
      simpa [show Φ 0 = 0 from Φ.map_bot] using comapOrderIso_step Φ 0
    simp [hstep, hτ₁.op_step_zero]

/-- Isomorphism transport of `IsRawTriangleFunction` along an order isomorphism intertwining
`L₁` and `L₂`. -/
theorem isRawTriangleFunction_tauOp_congr (T : I → I → I) {L₁ L₂ : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (Φ : ℝ≥0∞ ≃o ℝ≥0∞) (hΦ : ∀ u v : ℝ≥0∞, Φ (L₁ u v) = L₂ (Φ u) (Φ v)) :
    IsRawTriangleFunction (tauOp T L₁) ↔ IsRawTriangleFunction (tauOp T L₂) := by
  have forward : ∀ (A B : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (Ψ : ℝ≥0∞ ≃o ℝ≥0∞),
      (∀ u v, Ψ (A u v) = B (Ψ u) (Ψ v)) →
      IsRawTriangleFunction (tauOp T A) → IsRawTriangleFunction (tauOp T B) := by
    intro A B Ψ hΨ ⟨τA, hτA_tri, hτA_eq⟩
    refine ⟨fun f g ↦ (comapOrderIso Ψ).symm (τA (comapOrderIso Ψ f) (comapOrderIso Ψ g)),
      isTriangleFunction_conj_comap Ψ hτA_tri, fun f g x ↦ ?_⟩
    rw [comapOrderIso_symm_apply, hτA_eq, tauOp_comapOrderIso T Ψ hΨ, Ψ.apply_symm_apply]
  refine ⟨forward L₁ L₂ Φ hΦ, forward L₂ L₁ Φ.symm fun u v ↦ Φ.injective ?_⟩
  simp [hΦ]

/-- Isomorphism transport of `IsContinuousRawTriangleFunction` along an order isomorphism
intertwining `L₁` and `L₂`. -/
theorem isContinuousRawTriangleFunction_tauOp_congr (T : I → I → I)
    {L₁ L₂ : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (Φ : ℝ≥0∞ ≃o ℝ≥0∞)
    (hΦ : ∀ u v : ℝ≥0∞, Φ (L₁ u v) = L₂ (Φ u) (Φ v)) :
    IsContinuousRawTriangleFunction (tauOp T L₁) ↔
      IsContinuousRawTriangleFunction (tauOp T L₂) := by
  have forward : ∀ (A B : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (Ψ : ℝ≥0∞ ≃o ℝ≥0∞),
      (∀ u v, Ψ (A u v) = B (Ψ u) (Ψ v)) →
      IsContinuousRawTriangleFunction (tauOp T A) →
      IsContinuousRawTriangleFunction (tauOp T B) := by
    intro A B Ψ hΨ ⟨τA, hτA_tri, hτA_cont, hτA_eq⟩
    let τB : DistanceDistributionFun → DistanceDistributionFun → DistanceDistributionFun :=
      fun f g ↦ (comapOrderIso Ψ).symm (τA (comapOrderIso Ψ f) (comapOrderIso Ψ g))
    have hcont : Continuous (Function.uncurry τB) :=
      (comapHomeomorph Ψ).symm.continuous.comp
        (hτA_cont.comp ((comapHomeomorph Ψ).continuous.prodMap (comapHomeomorph Ψ).continuous))
    refine ⟨τB, isTriangleFunction_conj_comap Ψ hτA_tri, hcont, fun f g x ↦ ?_⟩
    dsimp only [τB]
    rw [comapOrderIso_symm_apply, hτA_eq, tauOp_comapOrderIso T Ψ hΨ, Ψ.apply_symm_apply]
  refine ⟨forward L₁ L₂ Φ hΦ, forward L₂ L₁ Φ.symm fun u v ↦ Φ.injective ?_⟩
  simp [hΦ]

end ProbabilityTheory
