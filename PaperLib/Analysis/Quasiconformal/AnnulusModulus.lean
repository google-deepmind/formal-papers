module

public import PaperLib.Analysis.Quasiconformal.Modulus
public import PaperLib.Topology.JordanCurve.Enclosure
public import TauCeti.MeasureTheory.Integral.Circle.LIntegral

import PaperLib.Topology.BorsukUlam.InvarianceDomain
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan.Basic
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan.Stability
import TauCeti.MeasureTheory.Function.MetricDerivative.ConstantSpeed
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Affine
import TauCeti.Topology.JordanCurve.Interval

/-!
# Planar Annuli, Separating Loop Modulus, and Concentric Evaluation

This module develops planar annuli in $\mathbb{C}$ and their conformal $2$-modulus via
separating Jordan loops, building on `PaperLib.Analysis.Quasiconformal.Modulus`,
`PaperLib.Topology.JordanCurve.Enclosure`, and `TauCeti.MeasureTheory.Integral.Circle.LIntegral`.

## Main declarations

- `Complex.openAnnulusZero`, `Complex.closedAnnulusZero`, `Complex.IsClosedPlanarAnnulus`,
  `Complex.IsPlanarAnnulus`, `Complex.IsPlanarAnnulus.exists_jordanAnnulus`: concentric and planar
  annuli and their nested Jordan-curve boundary characterization.
- `Complex.AnnulusSeparatesZeroInf`, `Complex.IsSeparatingLoopIn`,
  `Complex.annulusSeparatingCurves`, `Complex.concentricLoop`: origin-infinity separating annuli
  and separating simple closed loops.
- `Complex.annulusModulusExt`, `Complex.annulusModulus`,
  `Complex.annulusModulusExt_openAnnulusZero`, `Complex.annulusModulus_openAnnulusZero`,
  `Complex.annulusModulusExt_le_of_subset`, `Complex.annulusModulus_le_of_subset`: conformal
  modulus of a planar annulus, exact concentric evaluation, and inclusion monotonicity.
-/

@[expose] public section

open Bornology Function MeasureTheory Metric Set Topology
open PaperLib.MeasureTheory
open scoped ENNReal NNReal Real

namespace Complex

section PlanarAnnuliAndLoops

private lemma isPreconnected_subset_or_subset_of_isClosed {X : Type*} [TopologicalSpace X]
    {u v s : Set X} (hu : IsClosed u) (hv : IsClosed v) (huv : Disjoint u v)
    (hsuv : s ⊆ u ∪ v) (hs : IsPreconnected s) : s ⊆ u ∨ s ⊆ v := by
  rcases (s ∩ u).eq_empty_or_nonempty with hsu | hsu
  · exact Or.inr ((disjoint_iff_inter_eq_empty.mpr hsu).subset_right_of_subset_union hsuv)
  · refine Or.inl <|
      (disjoint_iff_inter_eq_empty.mpr (by_contra fun hne ↦ ?_)).subset_left_of_subset_union hsuv
    obtain ⟨x, -, hxu, hxv⟩ := isPreconnected_closed_iff.mp hs u v hu hv hsuv hsu
      (ne_empty_iff_nonempty.mp hne); exact disjoint_left.mp huv hxu hxv

/-- The concentric open planar annulus $A_{r, r'} = \{z \in \mathbb{C} \mid r < \lVert z \rVert <
r'\}$ centered at $0$. -/
def openAnnulusZero (r r' : ℝ) : Set ℂ := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < r'}

/-- Definitional equation for `Complex.openAnnulusZero`. -/
theorem openAnnulusZero_def (r r' : ℝ) :
    openAnnulusZero r r' = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < r'} := rfl

/-- Membership characterization for `Complex.openAnnulusZero`. -/
@[simp, grind =] theorem mem_openAnnulusZero_iff {r r' : ℝ} {z : ℂ} :
    z ∈ openAnnulusZero r r' ↔ r < ‖z‖ ∧ ‖z‖ < r' := Iff.rfl

/-- Representation of `Complex.openAnnulusZero` as $B(0, r') \setminus \overline{B}(0, r)$. -/
theorem openAnnulusZero_eq_ball_sdiff_closedBall (r r' : ℝ) :
    openAnnulusZero r r' = ball (0 : ℂ) r' \ closedBall (0 : ℂ) r := by ext z; simp [and_comm]

/-- The concentric open annulus `Complex.openAnnulusZero r r'` is open in $\mathbb{C}$. -/
theorem isOpen_openAnnulusZero (r r' : ℝ) : IsOpen (openAnnulusZero r r') :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- The concentric open annulus `Complex.openAnnulusZero r r'` is Borel measurable. -/
theorem measurableSet_openAnnulusZero (r r' : ℝ) : MeasurableSet (openAnnulusZero r r') :=
  (isOpen_openAnnulusZero r r').measurableSet

/-- The concentric open annulus `Complex.openAnnulusZero r r'` is bounded. -/
theorem isBounded_openAnnulusZero (r r' : ℝ) : IsBounded (openAnnulusZero r r') :=
  isBounded_ball.subset fun _ hz ↦ mem_ball_zero_iff.mpr (mem_openAnnulusZero_iff.mp hz).2

/-- When $r' \le r$, the concentric open annulus `Complex.openAnnulusZero r r'` is empty. -/
theorem openAnnulusZero_eq_empty_of_ge {r r' : ℝ} (h : r' ≤ r) : openAnnulusZero r r' = ∅ := by
  ext z; simp only [mem_openAnnulusZero_iff, mem_empty_iff_false, iff_false, not_and]
  exact fun hr hr' ↦ by linarith

/-- The concentric closed planar annulus $\overline{A}_{r, r'} = \{z \in \mathbb{C} \mid r \le
\lVert z \rVert \le r'\}$ centered at $0$. -/
def closedAnnulusZero (r r' : ℝ) : Set ℂ := {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ r'}

/-- Definitional equation for `Complex.closedAnnulusZero`. -/
theorem closedAnnulusZero_def (r r' : ℝ) :
    closedAnnulusZero r r' = {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ r'} := rfl

/-- Membership characterization for `Complex.closedAnnulusZero`. -/
@[simp, grind =] theorem mem_closedAnnulusZero_iff {r r' : ℝ} {z : ℂ} :
    z ∈ closedAnnulusZero r r' ↔ r ≤ ‖z‖ ∧ ‖z‖ ≤ r' := Iff.rfl

/-- Representation of `Complex.closedAnnulusZero` as $\overline{B}(0, r') \setminus B(0, r)$. -/
theorem closedAnnulusZero_eq_closedBall_sdiff_ball (r r' : ℝ) :
    closedAnnulusZero r r' = closedBall (0 : ℂ) r' \ ball (0 : ℂ) r := by ext z; simp [and_comm]

/-- The concentric closed annulus `Complex.closedAnnulusZero r r'` is closed in $\mathbb{C}$. -/
theorem isClosed_closedAnnulusZero (r r' : ℝ) : IsClosed (closedAnnulusZero r r') :=
  (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

/-- The concentric closed annulus `Complex.closedAnnulusZero r r'` is compact in $\mathbb{C}$. -/
theorem isCompact_closedAnnulusZero (r r' : ℝ) : IsCompact (closedAnnulusZero r r') :=
  isCompact_of_isClosed_isBounded (isClosed_closedAnnulusZero r r') <|
    isBounded_closedBall.subset fun _ hz ↦ mem_closedBall_zero_iff.mpr hz.2

/-- `Complex.openAnnulusZero r r'` is contained in `Complex.closedAnnulusZero r r'`. -/
theorem openAnnulusZero_subset_closedAnnulusZero (r r' : ℝ) :
    openAnnulusZero r r' ⊆ closedAnnulusZero r r' := fun _ ⟨h₁, h₂⟩ ↦ ⟨h₁.le, h₂.le⟩

/-- For $0 < r < r'$, the closure of `openAnnulusZero r r'` is `closedAnnulusZero r r'`. -/
theorem closure_openAnnulusZero {r r' : ℝ} (hr : 0 < r) (hrr' : r < r') :
    closure (openAnnulusZero r r') = closedAnnulusZero r r' := by
  have hr' : 0 < r' := hr.trans hrr'
  rw [show openAnnulusZero r r' = TauCeti.jordanAnnulus (sphere 0 r) (sphere 0 r') by
    rw [TauCeti.jordanAnnulus_sphere 0 hr.le hr'.le, openAnnulusZero_eq_ball_sdiff_closedBall],
    (show TauCeti.JordanStrictlyEncloses (sphere 0 r) (sphere 0 r') by
      rw [TauCeti.jordanStrictlyEncloses_iff, TauCeti.jordanInside_sphere 0 hr'.le]
      exact fun z hz ↦ mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hz).trans_lt hrr'))
      |>.closure_jordanAnnulus (TauCeti.isJordanCurve_sphere 0 hr)
        (TauCeti.isJordanCurve_sphere 0 hr'),
    TauCeti.filledHull_sphere 0 hr'.le, TauCeti.jordanInside_sphere 0 hr.le,
    closedAnnulusZero_eq_closedBall_sdiff_ball]

/-- For $0 < r$, the interior of `closedAnnulusZero r r'` is `openAnnulusZero r r'`. -/
theorem interior_closedAnnulusZero {r : ℝ} (hr : 0 < r) (r' : ℝ) :
    interior (closedAnnulusZero r r') = openAnnulusZero r r' := by
  rw [closedAnnulusZero_eq_closedBall_sdiff_ball, sdiff_eq, interior_inter, interior_compl,
    ← sdiff_eq, interior_closedBall', closure_ball 0 hr.ne',
    openAnnulusZero_eq_ball_sdiff_closedBall]

private lemma norm_div_norm_smul {a : ℝ} {x : ℂ} (ha : 0 ≤ a) (hx : 0 < ‖x‖) :
    ‖(a / ‖x‖ : ℝ) • x‖ = a := by
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg ha hx.le), div_mul_cancel₀ _ hx.ne']

/-- Explicit radial homeomorphism between `closedAnnulusZero 1 2` and `closedAnnulusZero r r'`
for $0 < r < r'$. -/
noncomputable def closedAnnulusZeroHomeomorph {r r' : ℝ} (hr : 0 < r) (hrr' : r < r') :
    closedAnnulusZero 1 2 ≃ₜ closedAnnulusZero r r' where
  toFun z := ⟨(((r' - r) * ‖(z : ℂ)‖ + (2 * r - r')) / ‖(z : ℂ)‖ : ℝ) • (z : ℂ), by
    have hzn : 0 < ‖(z : ℂ)‖ := zero_lt_one.trans_le z.property.1
    have hφ : r ≤ (r' - r) * ‖(z : ℂ)‖ + (2 * r - r') := by nlinarith [z.property.1]
    have hφ' : (r' - r) * ‖(z : ℂ)‖ + (2 * r - r') ≤ r' := by nlinarith [z.property.2]
    have hn := norm_div_norm_smul (hr.le.trans hφ) hzn
    exact mem_closedAnnulusZero_iff.mpr ⟨hn.symm ▸ hφ, hn.symm ▸ hφ'⟩⟩
  invFun w := ⟨(((‖(w : ℂ)‖ - (2 * r - r')) / (r' - r)) / ‖(w : ℂ)‖ : ℝ) • (w : ℂ), by
    have hwn : 0 < ‖(w : ℂ)‖ := hr.trans_le w.property.1; have hsub : 0 < r' - r := sub_pos.mpr hrr'
    have hψ1 : 1 ≤ (‖(w : ℂ)‖ - (2 * r - r')) / (r' - r) :=
      (one_le_div hsub).mpr (by linarith [w.property.1])
    have hψ2 : (‖(w : ℂ)‖ - (2 * r - r')) / (r' - r) ≤ 2 :=
      (div_le_iff₀ hsub).mpr (by linarith [w.property.2])
    have hn := norm_div_norm_smul (zero_le_one.trans hψ1) hwn
    exact mem_closedAnnulusZero_iff.mpr ⟨hn.symm ▸ hψ1, hn.symm ▸ hψ2⟩⟩
  left_inv z := by
    ext1; set n := ‖(z : ℂ)‖; have hzn : 0 < n := zero_lt_one.trans_le z.property.1
    set φ := (r' - r) * n + (2 * r - r'); have hφ : 0 < φ := by dsimp [φ]; nlinarith [z.property.1]
    have hlin : (φ - (2 * r - r')) / (r' - r) = n := by
      rw [show φ - (2 * r - r') = (r' - r) * n by dsimp [φ]; ring,
        mul_div_cancel_left₀ n (sub_pos.mpr hrr').ne']
    dsimp only; rw [norm_div_norm_smul hφ.le hzn, hlin, smul_smul, div_mul_div_cancel₀ hφ.ne',
      div_self hzn.ne', one_smul]
  right_inv w := by
    ext1; set n := ‖(w : ℂ)‖; have hwn : 0 < n := hr.trans_le w.property.1
    have hsub : 0 < r' - r := sub_pos.mpr hrr'; set ψ := (n - (2 * r - r')) / (r' - r)
    have hψ : 0 < ψ := div_pos (by linarith [w.property.1]) hsub
    have hlin : (r' - r) * ψ + (2 * r - r') = n := by
      dsimp [ψ]; rw [mul_div_cancel₀ _ hsub.ne']; ring
    dsimp only; rw [norm_div_norm_smul hψ.le hwn, hlin, smul_smul, div_mul_div_cancel₀ hψ.ne',
      div_self hwn.ne', one_smul]
  continuous_toFun := .subtype_mk ((Continuous.div (by fun_prop)
    (continuous_norm.comp continuous_subtypeVal) fun z ↦
      (zero_lt_one.trans_le z.property.1).ne').smul continuous_subtypeVal) _
  continuous_invFun := .subtype_mk ((Continuous.div (by fun_prop)
    (continuous_norm.comp continuous_subtypeVal) fun w ↦
      (hr.trans_le w.property.1).ne').smul continuous_subtypeVal) _

/-- A subset $K \subseteq \mathbb{C}$ is a **closed planar annulus** if it is homeomorphic to the
model closed annulus $\overline{A}_{1, 2}$. -/
def IsClosedPlanarAnnulus (K : Set ℂ) : Prop := Nonempty (closedAnnulusZero 1 2 ≃ₜ K)

/-- Definitional equation for `Complex.IsClosedPlanarAnnulus`. -/
theorem isClosedPlanarAnnulus_def (K : Set ℂ) :
    IsClosedPlanarAnnulus K = Nonempty (closedAnnulusZero 1 2 ≃ₜ K) := rfl

/-- Characterization of `Complex.IsClosedPlanarAnnulus`. -/
@[simp, grind =] theorem isClosedPlanarAnnulus_iff {K : Set ℂ} :
    IsClosedPlanarAnnulus K ↔ Nonempty (closedAnnulusZero 1 2 ≃ₜ K) := Iff.rfl

/-- Every closed planar annulus is compact. -/
theorem IsClosedPlanarAnnulus.isCompact {K : Set ℂ} (hK : IsClosedPlanarAnnulus K) :
    IsCompact K := by
  obtain ⟨e⟩ := hK; have := isCompact_iff_compactSpace.mp (isCompact_closedAnnulusZero 1 2)
  exact isCompact_iff_compactSpace.mpr e.compactSpace

/-- Every closed planar annulus is closed in $\mathbb{C}$. -/
theorem IsClosedPlanarAnnulus.isClosed {K : Set ℂ} (hK : IsClosedPlanarAnnulus K) : IsClosed K :=
  hK.isCompact.isClosed

/-- Every concentric closed annulus $\overline{A}_{r, r'}$ with $0 < r < r'$ is a closed planar
annulus. -/
theorem isClosedPlanarAnnulus_closedAnnulusZero {r r' : ℝ} (hr : 0 < r) (hrr' : r < r') :
    IsClosedPlanarAnnulus (closedAnnulusZero r r') := ⟨closedAnnulusZeroHomeomorph hr hrr'⟩

/-- A subset $A \subseteq \mathbb{C}$ is an **(open) planar annulus** if it is the interior of a
closed planar annulus $K \subseteq \mathbb{C}$. -/
def IsPlanarAnnulus (A : Set ℂ) : Prop := ∃ K : Set ℂ, IsClosedPlanarAnnulus K ∧ A = interior K

/-- Definitional equation for `Complex.IsPlanarAnnulus`. -/
theorem isPlanarAnnulus_def (A : Set ℂ) :
    IsPlanarAnnulus A = ∃ K : Set ℂ, IsClosedPlanarAnnulus K ∧ A = interior K := rfl

/-- Characterization of `Complex.IsPlanarAnnulus`. -/
@[simp, grind =] theorem isPlanarAnnulus_iff {A : Set ℂ} :
    IsPlanarAnnulus A ↔ ∃ K : Set ℂ, IsClosedPlanarAnnulus K ∧ A = interior K := Iff.rfl

/-- Every planar annulus is open in $\mathbb{C}$. -/
theorem IsPlanarAnnulus.isOpen {A : Set ℂ} (hA : IsPlanarAnnulus A) : IsOpen A := by
  obtain ⟨_, -, rfl⟩ := hA; exact isOpen_interior

/-- Every planar annulus is bounded in $\mathbb{C}$. -/
theorem IsPlanarAnnulus.isBounded {A : Set ℂ} (hA : IsPlanarAnnulus A) : IsBounded A := by
  obtain ⟨_, hK, rfl⟩ := hA; exact hK.isCompact.isBounded.subset interior_subset

/-- Every concentric open annulus $A_{r, r'}$ with $0 < r < r'$ is a planar annulus. -/
theorem isPlanarAnnulus_openAnnulusZero {r r' : ℝ} (hr : 0 < r) (hrr' : r < r') :
    IsPlanarAnnulus (openAnnulusZero r r') :=
  ⟨closedAnnulusZero r r', isClosedPlanarAnnulus_closedAnnulusZero hr hrr',
    (interior_closedAnnulusZero hr r').symm⟩

/-- Complement decomposition $(\mathrm{Ann}(J_1, J_2))^c = \widehat{J_1} \cup
(\mathrm{Int}(J_2))^c$. -/
theorem compl_jordanAnnulus_eq_union (J₁ J₂ : Set ℂ) :
    (TauCeti.jordanAnnulus J₁ J₂)ᶜ = TauCeti.filledHull J₁ ∪ (TauCeti.jordanInside J₂)ᶜ := by
  ext z; simp only [mem_compl_iff, TauCeti.mem_jordanAnnulus_iff, mem_union]; tauto

/-- For nested planar Jordan curves $J_1 \subseteq \mathrm{Int}(J_2)$, the filled hull
$\widehat{J_1}$ is the connected component of $(\mathrm{Ann}(J_1, J_2))^c$ containing each of its
points, and is bounded. -/
theorem connectedComponentIn_compl_jordanAnnulus_of_mem_filledHull {J₁ J₂ : Set ℂ}
    (h₁ : TauCeti.IsJordanCurve J₁) (h₂ : TauCeti.IsJordanCurve J₂)
    (h : TauCeti.JordanStrictlyEncloses J₁ J₂) {z : ℂ} (hz : z ∈ TauCeti.filledHull J₁) :
    connectedComponentIn (TauCeti.jordanAnnulus J₁ J₂)ᶜ z = TauCeti.filledHull J₁ := by
  have hB_sub : TauCeti.filledHull J₁ ⊆ (TauCeti.jordanAnnulus J₁ J₂)ᶜ :=
    compl_jordanAnnulus_eq_union J₁ J₂ ▸ subset_union_left
  have hdisj : Disjoint (TauCeti.filledHull J₁) (TauCeti.jordanInside J₂)ᶜ :=
    disjoint_compl_right.mono_left (h.filledHull_subset_jordanInside h₁ h₂)
  exact Subset.antisymm ((isPreconnected_subset_or_subset_of_isClosed
    h₁.isClosed.isClosed_filledHull h₂.isOpen_jordanInside.isClosed_compl hdisj
    (compl_jordanAnnulus_eq_union J₁ J₂ ▸ connectedComponentIn_subset _ z)
    isPreconnected_connectedComponentIn).resolve_right fun hsub ↦
      disjoint_left.mp hdisj hz (hsub (mem_connectedComponentIn (hB_sub hz))))
    (IsPreconnected.subset_connectedComponentIn
      (h₁.closure_jordanInside ▸ h₁.isConnected_jordanInside.isPreconnected.closure) hz hB_sub)

/-- For nested planar Jordan curves $J_1 \subseteq \mathrm{Int}(J_2)$, the closed exterior
$(\mathrm{Int}(J_2))^c = \overline{\mathrm{Ext}(J_2)}$ is the connected component of
$(\mathrm{Ann}(J_1, J_2))^c$ containing each of its points, and is unbounded. -/
theorem connectedComponentIn_compl_jordanAnnulus_of_notMem_jordanInside {J₁ J₂ : Set ℂ}
    (h₁ : TauCeti.IsJordanCurve J₁) (h₂ : TauCeti.IsJordanCurve J₂)
    (h : TauCeti.JordanStrictlyEncloses J₁ J₂) {z : ℂ} (hz : z ∉ TauCeti.jordanInside J₂) :
    connectedComponentIn (TauCeti.jordanAnnulus J₁ J₂)ᶜ z = (TauCeti.jordanInside J₂)ᶜ := by
  have hC_sub : (TauCeti.jordanInside J₂)ᶜ ⊆ (TauCeti.jordanAnnulus J₁ J₂)ᶜ :=
    compl_jordanAnnulus_eq_union J₁ J₂ ▸ subset_union_right
  have hdisj : Disjoint (TauCeti.filledHull J₁) (TauCeti.jordanInside J₂)ᶜ :=
    disjoint_compl_right.mono_left (h.filledHull_subset_jordanInside h₁ h₂)
  exact Subset.antisymm ((isPreconnected_subset_or_subset_of_isClosed
    h₁.isClosed.isClosed_filledHull h₂.isOpen_jordanInside.isClosed_compl hdisj
    (compl_jordanAnnulus_eq_union J₁ J₂ ▸ connectedComponentIn_subset _ z)
    isPreconnected_connectedComponentIn).resolve_left fun hsub ↦
      disjoint_right.mp hdisj hz (hsub (mem_connectedComponentIn (hC_sub hz))))
    (IsPreconnected.subset_connectedComponentIn
      (h₂.closure_jordanOutside ▸ h₂.isConnected_jordanOutside.isPreconnected.closure) hz hC_sub)

/-- For nested planar Jordan curves $J_1 \subseteq \mathrm{Int}(J_2)$, the Jordan outside
$\mathrm{Ext}(J_2)$ is the unique unbounded connected component of
$(\overline{\mathrm{Ann}(J_1, J_2)})^c$. -/
theorem connectedComponentIn_compl_closure_jordanAnnulus_of_mem_jordanOutside {J₁ J₂ : Set ℂ}
    (h₁ : TauCeti.IsJordanCurve J₁) (h₂ : TauCeti.IsJordanCurve J₂)
    (h : TauCeti.JordanStrictlyEncloses J₁ J₂) {z : ℂ} (hz : z ∈ TauCeti.jordanOutside J₂) :
    connectedComponentIn (closure (TauCeti.jordanAnnulus J₁ J₂))ᶜ z = TauCeti.jordanOutside J₂ := by
  have hcompl : (closure (TauCeti.jordanAnnulus J₁ J₂))ᶜ =
      TauCeti.jordanInside J₁ ∪ TauCeti.jordanOutside J₂ := by
    rw [h.closure_jordanAnnulus h₁ h₂]; ext w
    simp only [mem_compl_iff, mem_sdiff, mem_union, TauCeti.mem_jordanOutside_iff]
    refine ⟨fun hw ↦ ?_, fun hw ⟨hH₂, hnI₁⟩ ↦ hw.elim hnI₁ fun hnH₂ ↦ hnH₂ hH₂⟩
    by_cases hwH₂ : w ∈ TauCeti.filledHull J₂
    · exact Or.inl (by_contra fun hnI₁ ↦ hw ⟨hwH₂, hnI₁⟩)
    · exact Or.inr hwH₂
  have hdisj : Disjoint (TauCeti.jordanInside J₁) (TauCeti.jordanOutside J₂) :=
    (TauCeti.disjoint_jordanInside_jordanOutside J₂).mono_left
      ((TauCeti.jordanInside_subset_filledHull J₁).trans (h.filledHull_subset_jordanInside h₁ h₂))
  rw [hcompl]; refine Subset.antisymm ?_
    (h₂.isConnected_jordanOutside.isPreconnected.subset_connectedComponentIn hz subset_union_right)
  exact (IsPreconnected.subset_or_subset h₁.isOpen_jordanInside h₂.isOpen_jordanOutside hdisj
    (connectedComponentIn_subset _ z) isPreconnected_connectedComponentIn).resolve_left
    fun hsub ↦ disjoint_right.mp hdisj hz (hsub (mem_connectedComponentIn (Or.inr hz)))

/-- Uniqueness of the inner and outer boundary Jordan curves of a nested Jordan annulus:
if $\mathrm{Ann}(J_1, J_2) = \mathrm{Ann}(J_1', J_2')$, then $J_1 = J_1'$ and $J_2 = J_2'$. -/
theorem jordanAnnulus_inj_of_jordanStrictlyEncloses {J₁ J₂ J₁' J₂' : Set ℂ}
    (h₁ : TauCeti.IsJordanCurve J₁) (h₂ : TauCeti.IsJordanCurve J₂)
    (h : TauCeti.JordanStrictlyEncloses J₁ J₂) (h₁' : TauCeti.IsJordanCurve J₁')
    (h₂' : TauCeti.IsJordanCurve J₂') (h' : TauCeti.JordanStrictlyEncloses J₁' J₂')
    (heq : TauCeti.jordanAnnulus J₁ J₂ = TauCeti.jordanAnnulus J₁' J₂') :
    J₁ = J₁' ∧ J₂ = J₂' := by
  obtain ⟨z₁, hz₁⟩ := h₁.nonempty; have hz₁H := TauCeti.subset_filledHull hz₁
  have hcomp₁ := connectedComponentIn_compl_jordanAnnulus_of_mem_filledHull h₁ h₂ h hz₁H
  rw [heq] at hcomp₁
  have hz₁H' : z₁ ∈ TauCeti.filledHull J₁' := by
    rcases (compl_jordanAnnulus_eq_union J₁' J₂' ▸ (heq ▸ compl_jordanAnnulus_eq_union J₁ J₂ ▸
      Or.inl hz₁H : z₁ ∈ (TauCeti.jordanAnnulus J₁' J₂')ᶜ)) with hmem | hmem
    · exact hmem
    · have hbdd : IsBounded (TauCeti.jordanInside J₂')ᶜ :=
        (connectedComponentIn_compl_jordanAnnulus_of_notMem_jordanInside h₁' h₂' h' hmem) ▸
          hcomp₁ ▸ h₁.isCompact_filledHull.isBounded
      exact False.elim (h₂'.not_isBounded_jordanOutside (hbdd.subset fun w hw hwI₂ ↦
        disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside J₂') hwI₂ hw))
  have hJ₁_eq : J₁ = J₁' := by
    rw [← h₁.frontier_filledHull, ← hcomp₁,
      connectedComponentIn_compl_jordanAnnulus_of_mem_filledHull h₁' h₂' h' hz₁H',
      h₁'.frontier_filledHull]
  have hfr := congrArg frontier heq
  rw [h.frontier_jordanAnnulus h₁ h₂, h'.frontier_jordanAnnulus h₁' h₂', hJ₁_eq] at hfr
  have hdisj : Disjoint J₁' J₂ := disjoint_left.mpr fun w hw₁ hw₂ ↦
    (TauCeti.mem_jordanInside_iff.mp (TauCeti.jordanStrictlyEncloses_iff.mp h (hJ₁_eq ▸ hw₁))).2 hw₂
  have hdisj' : Disjoint J₁' J₂' := disjoint_left.mpr fun w hw₁ hw₂ ↦
    (TauCeti.mem_jordanInside_iff.mp (TauCeti.jordanStrictlyEncloses_iff.mp h' hw₁)).2 hw₂
  refine ⟨hJ₁_eq, Subset.antisymm (fun w hw ↦ ?_) (fun w hw ↦ ?_)⟩
  · have hw_u : w ∈ J₁' ∪ J₂' := hfr ▸ (Or.inr hw : w ∈ J₁' ∪ J₂)
    exact hw_u.resolve_left (disjoint_right.mp hdisj hw)
  · have hw_u : w ∈ J₁' ∪ J₂ := hfr.symm ▸ (Or.inr hw : w ∈ J₁' ∪ J₂')
    exact hw_u.resolve_left (disjoint_right.mp hdisj' hw)

private lemma jordanAnnulus_eq_of_frontier_eq {W J₁ J₂ : Set ℂ} (hW_open : IsOpen W)
    (hW_conn : IsConnected W) (hW_bdd : IsBounded W) (hJ₁ : TauCeti.IsJordanCurve J₁)
    (hJ₂ : TauCeti.IsJordanCurve J₂) (hJ : TauCeti.JordanStrictlyEncloses J₁ J₂)
    (hfr : frontier W = J₁ ∪ J₂) : W = TauCeti.jordanAnnulus J₁ J₂ := by
  have hJ_sub : J₁ ⊆ TauCeti.jordanInside J₂ := TauCeti.jordanStrictlyEncloses_iff.mp hJ
  have hW_compl : W ⊆ (J₁ ∪ J₂)ᶜ :=
    (disjoint_left.mpr fun z hzW hzJ ↦ (hW_open.frontier_eq ▸ hfr ▸ hzJ).2 hzW).subset_compl_right
  have hcov : (J₁ ∪ J₂)ᶜ = TauCeti.jordanInside J₁ ∪
      (TauCeti.jordanAnnulus J₁ J₂ ∪ TauCeti.jordanOutside J₂) := by
    ext z; simp only [mem_compl_iff, mem_union, TauCeti.mem_jordanInside_iff,
      TauCeti.mem_jordanAnnulus_iff, TauCeti.mem_jordanOutside_iff, not_or]
    refine ⟨fun ⟨hz₁, hz₂⟩ ↦ ?_, ?_⟩
    · by_cases hH₁ : z ∈ TauCeti.filledHull J₁
      · exact Or.inl ⟨hH₁, hz₁⟩
      · by_cases hH₂ : z ∈ TauCeti.filledHull J₂
        · exact Or.inr (Or.inl ⟨⟨hH₂, hz₂⟩, hH₁⟩)
        · exact Or.inr (Or.inr hH₂)
    · rintro (⟨hH₁, hz₁⟩ | ⟨⟨hH₂, hz₂⟩, hH₁⟩ | hH₂)
      · exact ⟨hz₁, (TauCeti.mem_jordanInside_iff.mp
          (hJ.filledHull_subset_jordanInside hJ₁ hJ₂ hH₁)).2⟩
      · exact ⟨fun hz₁ ↦ hH₁ (TauCeti.subset_filledHull hz₁), hz₂⟩
      · exact ⟨fun hz₁ ↦ hH₂ (TauCeti.jordanInside_subset_filledHull J₂ (hJ_sub hz₁)),
          fun hz₂ ↦ hH₂ (TauCeti.subset_filledHull hz₂)⟩
  have hd1 : Disjoint (TauCeti.jordanInside J₁)
      (TauCeti.jordanAnnulus J₁ J₂ ∪ TauCeti.jordanOutside J₂) :=
    disjoint_left.mpr fun z hzI₁ hrest ↦ hrest.elim
      (fun hzA ↦ (TauCeti.mem_jordanAnnulus_iff.mp hzA).2 (TauCeti.mem_jordanInside_iff.mp hzI₁).1)
      fun hzO₂ ↦ TauCeti.mem_jordanOutside_iff.mp hzO₂ (TauCeti.jordanInside_subset_filledHull J₂
        (hJ.filledHull_subset_jordanInside hJ₁ hJ₂ (TauCeti.mem_jordanInside_iff.mp hzI₁).1))
  have hd2 : Disjoint (TauCeti.jordanAnnulus J₁ J₂) (TauCeti.jordanOutside J₂) :=
    disjoint_left.mpr fun z hzA hzO₂ ↦ TauCeti.mem_jordanOutside_iff.mp hzO₂
      (TauCeti.jordanInside_subset_filledHull J₂ (TauCeti.mem_jordanAnnulus_iff.mp hzA).1)
  rcases IsPreconnected.subset_or_subset hJ₁.isOpen_jordanInside
    ((hJ₁.isOpen_jordanAnnulus hJ₂).union hJ₂.isOpen_jordanOutside) hd1
    (hcov ▸ hW_compl) hW_conn.isPreconnected with hsub_in | hsub_rest
  · exfalso; obtain ⟨z₂, hz₂⟩ := hJ₂.nonempty
    have hJ₂_sub : J₂ ⊆ TauCeti.filledHull J₁ :=
      (subset_union_right.trans (hfr ▸ frontier_subset_closure)).trans <| closure_minimal
        (hsub_in.trans (TauCeti.jordanInside_subset_filledHull J₁))
        hJ₁.isClosed.isClosed_filledHull
    exact (TauCeti.mem_jordanInside_iff.mp
      (hJ.filledHull_subset_jordanInside hJ₁ hJ₂ (hJ₂_sub hz₂))).2 hz₂
  · obtain ⟨z₀, hz₀⟩ := hW_conn.nonempty
    rcases IsPreconnected.subset_or_subset (hJ₁.isOpen_jordanAnnulus hJ₂)
      hJ₂.isOpen_jordanOutside hd2 hsub_rest hW_conn.isPreconnected with hsub_ann | hsub_out
    · refine Subset.antisymm hsub_ann <|
        (hJ.isConnected_jordanAnnulus hJ₁ hJ₂).isPreconnected.subset_of_closure_inter_subset
          hW_open ⟨z₀, hsub_ann hz₀, hz₀⟩ fun z ⟨hz_cl, hzA⟩ ↦ by
            by_contra hznotW
            have hzfr : z ∈ J₁ ∪ J₂ := hfr ▸ (hW_open.frontier_eq ▸ ⟨hz_cl, hznotW⟩)
            rcases TauCeti.mem_jordanAnnulus_iff.mp hzA with ⟨hzI₂, hznotH₁⟩
            exact hzfr.elim (fun hz₁ ↦ hznotH₁ (TauCeti.subset_filledHull hz₁))
              fun hz₂ ↦ (TauCeti.mem_jordanInside_iff.mp hzI₂).2 hz₂
    · exact False.elim <| hJ₂.not_isBounded_jordanOutside <| hW_bdd.subset <|
        hJ₂.isConnected_jordanOutside.isPreconnected.subset_of_closure_inter_subset
          hW_open ⟨z₀, hsub_out hz₀, hz₀⟩ fun z ⟨hz_cl, hzO₂⟩ ↦ by
            by_contra hznotW
            have hzfr : z ∈ J₁ ∪ J₂ := hfr ▸ (hW_open.frontier_eq ▸ ⟨hz_cl, hznotW⟩)
            have hnotH₂ : z ∉ TauCeti.filledHull J₂ := TauCeti.mem_jordanOutside_iff.mp hzO₂
            exact hzfr.elim
              (fun hz₁ ↦ hnotH₂ (TauCeti.jordanInside_subset_filledHull J₂ (hJ_sub hz₁)))
              fun hz₂ ↦ hnotH₂ (TauCeti.subset_filledHull hz₂)

/-- **Jordan-curve boundary characterization of a planar annulus.** Every planar annulus
$A \subseteq \mathbb{C}$ is a nested Jordan annulus $\mathrm{Ann}(J_1, J_2)$ for uniquely
determined planar Jordan curves $J_1, J_2 \subseteq \mathbb{C}$ with $J_1 \subseteq
\mathrm{Int}(J_2)$. -/
theorem IsPlanarAnnulus.exists_jordanAnnulus {A : Set ℂ} (hA : IsPlanarAnnulus A) :
    ∃ J₁ J₂ : Set ℂ, TauCeti.IsJordanCurve J₁ ∧ TauCeti.IsJordanCurve J₂ ∧
      TauCeti.JordanStrictlyEncloses J₁ J₂ ∧ A = TauCeti.jordanAnnulus J₁ J₂ := by
  classical
  obtain ⟨K, ⟨e⟩, rfl⟩ := hA
  let f : ℂ → ℂ := fun z ↦ if hz : z ∈ closedAnnulusZero 1 2 then (e ⟨z, hz⟩ : ℂ) else 0
  have hf_eq : ∀ z (hz : z ∈ closedAnnulusZero 1 2), f z = (e ⟨z, hz⟩ : ℂ) :=
    fun z hz ↦ by dsimp only [f]; split_ifs; rfl
  have hf_cont : ContinuousOn f (closedAnnulusZero 1 2) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (show (closedAnnulusZero 1 2).domRestrict f = Subtype.val ∘ e from
      funext fun z ↦ hf_eq z.val z.property) ▸ continuous_subtypeVal.comp e.continuous
  have hf_inj : InjOn f (closedAnnulusZero 1 2) := fun x hx y hy hxy ↦
    congrArg Subtype.val (e.injective (Subtype.ext (hf_eq x hx ▸ hf_eq y hy ▸ hxy)))
  have hK_img : f '' closedAnnulusZero 1 2 = K := by
    ext y
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hf_eq x hx ▸ (e ⟨x, hx⟩).property, fun hy ↦
      ⟨(e.symm ⟨y, hy⟩ : ℂ), (e.symm ⟨y, hy⟩).property, ?_⟩⟩
    rw [hf_eq _ (e.symm ⟨y, hy⟩).property]
    simp
  let W := f '' openAnnulusZero 1 2
  have hW_open : IsOpen W := isOpen_image_of_continuousOn_injOn (isOpen_openAnnulusZero 1 2)
    (hf_cont.mono (openAnnulusZero_subset_closedAnnulusZero 1 2))
    (hf_inj.mono (openAnnulusZero_subset_closedAnnulusZero 1 2))
  have hint_eq : interior K = W := by
    refine Subset.antisymm (fun y hy ↦ ?_) (interior_maximal
      (hK_img ▸ image_mono (openAnnulusZero_subset_closedAnnulusZero 1 2)) hW_open)
    let g : ℂ → ℂ := fun w ↦ if hw : w ∈ interior K then (e.symm ⟨w, interior_subset hw⟩ : ℂ) else 0
    have hg_eq : ∀ w (hw : w ∈ interior K), g w = (e.symm ⟨w, interior_subset hw⟩ : ℂ) :=
      fun w hw ↦ by dsimp only [g]; split_ifs; rfl
    have hg_cont : ContinuousOn g (interior K) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (show (interior K).domRestrict g =
          fun w ↦ (e.symm ⟨w.val, interior_subset w.property⟩ : ℂ) from
        funext fun w ↦ hg_eq w.val w.property) ▸
        continuous_subtypeVal.comp (e.symm.continuous.comp (continuous_subtypeVal.subtype_mk _))
    have hg_inj : InjOn g (interior K) := fun u hu v hv huv ↦
      congrArg Subtype.val (e.symm.injective (Subtype.ext (hg_eq u hu ▸ hg_eq v hv ▸ huv)))
    have hg_sub : g '' interior K ⊆ openAnnulusZero 1 2 := by
      rw [← interior_closedAnnulusZero zero_lt_one 2]
      refine interior_maximal (fun _ ⟨w, hw, hwg⟩ ↦ ?_)
        (isOpen_image_of_continuousOn_injOn isOpen_interior hg_cont hg_inj)
      rw [← hwg, hg_eq w hw]; exact (e.symm ⟨w, interior_subset hw⟩).property
    have hgy : g y ∈ openAnnulusZero 1 2 := hg_sub ⟨y, hy, rfl⟩
    refine ⟨g y, hgy, ?_⟩
    rw [hf_eq (g y) (openAnnulusZero_subset_closedAnnulusZero 1 2 hgy),
      show (⟨g y, openAnnulusZero_subset_closedAnnulusZero 1 2 hgy⟩ : closedAnnulusZero 1 2) =
        e.symm ⟨y, interior_subset hy⟩ from Subtype.ext (hg_eq y hy), e.apply_symm_apply]
  have hS₁_sub : sphere (0 : ℂ) 1 ⊆ closedAnnulusZero 1 2 :=
    fun _ hz ↦ ⟨(mem_sphere_zero_iff_norm.mp hz).ge, by linarith [mem_sphere_zero_iff_norm.mp hz]⟩
  have hS₂_sub : sphere (0 : ℂ) 2 ⊆ closedAnnulusZero 1 2 :=
    fun _ hz ↦ ⟨by linarith [mem_sphere_zero_iff_norm.mp hz], (mem_sphere_zero_iff_norm.mp hz).le⟩
  let C₁ := f '' sphere (0 : ℂ) 1; let C₂ := f '' sphere (0 : ℂ) 2
  have hC₁ : TauCeti.IsJordanCurve C₁ :=
    (TauCeti.isJordanCurve_sphere 0 zero_lt_one).image (hf_cont.mono hS₁_sub) (hf_inj.mono hS₁_sub)
  have hC₂ : TauCeti.IsJordanCurve C₂ :=
    (TauCeti.isJordanCurve_sphere 0 zero_lt_two).image (hf_cont.mono hS₂_sub) (hf_inj.mono hS₂_sub)
  have hdisj_C : Disjoint C₁ C₂ := Disjoint.image (disjoint_left.mpr fun z hz₁ hz₂ ↦ by
    linarith [mem_sphere_zero_iff_norm.mp hz₁, mem_sphere_zero_iff_norm.mp hz₂])
    hf_inj hS₁_sub hS₂_sub
  have hW_conn : IsConnected W :=
    ((show openAnnulusZero 1 2 = TauCeti.jordanAnnulus (sphere 0 1) (sphere 0 2) by
      rw [TauCeti.jordanAnnulus_sphere 0 zero_le_one (by norm_num),
        openAnnulusZero_eq_ball_sdiff_closedBall]) ▸
      TauCeti.jordanStrictlyEncloses_sphere_one_two.isConnected_jordanAnnulus
        (TauCeti.isJordanCurve_sphere 0 zero_lt_one)
        (TauCeti.isJordanCurve_sphere 0 zero_lt_two)).image f
      (hf_cont.mono (openAnnulusZero_subset_closedAnnulusZero 1 2))
  have hW_cl : closure W = K := Subset.antisymm
    (closure_minimal (hint_eq ▸ interior_subset) (IsClosedPlanarAnnulus.isClosed ⟨e⟩))
    (by rw [← hK_img, ← closure_openAnnulusZero zero_lt_one one_lt_two]
        exact (closure_openAnnulusZero zero_lt_one one_lt_two ▸ hf_cont).image_closure)
  have hS_diff : closedAnnulusZero 1 2 \ openAnnulusZero 1 2 = sphere (0 : ℂ) 1 ∪ sphere 0 2 := by
    ext z; simp only [mem_sdiff, mem_closedAnnulusZero_iff, mem_openAnnulusZero_iff, mem_union,
      mem_sphere_zero_iff_norm, not_and_or, not_lt]
    exact ⟨fun ⟨⟨h1, h2⟩, h⟩ ↦ h.elim (fun hle ↦ Or.inl (le_antisymm hle h1))
      fun hge ↦ Or.inr (le_antisymm h2 hge),
      fun h ↦ h.elim (fun h1 ↦ by rw [h1]; norm_num) fun h2 ↦ by rw [h2]; norm_num⟩
  have hW_fr : frontier W = C₁ ∪ C₂ := by
    rw [hW_open.frontier_eq, hW_cl, ← hK_img,
      ← hf_inj.image_sdiff_subset (openAnnulusZero_subset_closedAnnulusZero 1 2), hS_diff]
    rw [image_union]
  have hW_bdd : IsBounded W :=
    (IsClosedPlanarAnnulus.isCompact ⟨e⟩).isBounded.subset (hW_cl ▸ subset_closure)
  rcases hC₁.disjoint_trichotomy hC₂ hdisj_C with h12 | h21 | hdisj_hull
  · exact ⟨C₁, C₂, hC₁, hC₂, h12, hint_eq.trans
      (jordanAnnulus_eq_of_frontier_eq hW_open hW_conn hW_bdd hC₁ hC₂ h12 hW_fr)⟩
  · exact ⟨C₂, C₁, hC₂, hC₁, h21, hint_eq.trans (jordanAnnulus_eq_of_frontier_eq hW_open
      hW_conn hW_bdd hC₂ hC₁ h21 (union_comm C₁ C₂ ▸ hW_fr))⟩
  · exfalso
    have hW_disj : Disjoint W (C₁ ∪ C₂) :=
      disjoint_left.mpr fun z hzW hzC ↦ (hW_open.frontier_eq ▸ hW_fr ▸ hzC).2 hzW
    rcases hC₁.subset_jordanInside_or_jordanOutside hW_conn.isPreconnected
      (hW_disj.mono_right subset_union_left) with hW_in₁ | hW_out₁
    · obtain ⟨z₂, hz₂⟩ := hC₂.nonempty; exact disjoint_left.mp hdisj_hull
        (closure_minimal (hW_in₁.trans (TauCeti.jordanInside_subset_filledHull C₁))
          hC₁.isClosed.isClosed_filledHull (frontier_subset_closure (hW_fr.symm ▸ Or.inr hz₂)))
        (TauCeti.subset_filledHull hz₂)
    · rcases hC₂.subset_jordanInside_or_jordanOutside hW_conn.isPreconnected
        (hW_disj.mono_right subset_union_right) with hW_in₂ | hW_out₂
      · obtain ⟨z₁, hz₁⟩ := hC₁.nonempty; exact disjoint_right.mp hdisj_hull
          (closure_minimal (hW_in₂.trans (TauCeti.jordanInside_subset_filledHull C₂))
            hC₂.isClosed.isClosed_filledHull (frontier_subset_closure (hW_fr.symm ▸ Or.inl hz₁)))
          (TauCeti.subset_filledHull hz₁)
      · let Ω := (TauCeti.filledHull C₁ ∪ TauCeti.filledHull C₂)ᶜ
        have hW_Ω : W ⊆ Ω := fun z hz hmem ↦ hmem.elim
          (TauCeti.mem_jordanOutside_iff.mp (hW_out₁ hz))
          (TauCeti.mem_jordanOutside_iff.mp (hW_out₂ hz))
        obtain ⟨z₀, hz₀⟩ := hW_conn.nonempty
        have hΩ_sub_W : Ω ⊆ W := fun z hz ↦ by
          refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hW_open
            ⟨z₀, mem_connectedComponentIn (hW_Ω hz₀), hz₀⟩ (fun u ⟨hu_cl, hu_cc⟩ ↦ ?_) ?_
          · by_contra hunotW
            exact connectedComponentIn_subset _ _ hu_cc
              ((show u ∈ C₁ ∪ C₂ from hW_fr ▸ hW_open.frontier_eq ▸ ⟨hu_cl, hunotW⟩).elim
                (fun h1 ↦ Or.inl (TauCeti.subset_filledHull h1))
                fun h2 ↦ Or.inr (TauCeti.subset_filledHull h2))
          · exact TauCeti.janiszewski hC₁.isClosed.isClosed_filledHull
              hC₂.isClosed.isClosed_filledHull hC₁.isCompact_filledHull.isBounded
              hC₂.isCompact_filledHull.isBounded (hdisj_hull.eq_bot ▸ isPreconnected_empty)
              ((TauCeti.jordanOutside_def C₁ ▸ hC₁.isConnected_jordanOutside).isPreconnected
                |>.subset_connectedComponentIn (TauCeti.mem_jordanOutside_iff.mp (hW_out₁ hz₀))
                  subset_rfl fun h ↦ hz (Or.inl h))
              ((TauCeti.jordanOutside_def C₂ ▸ hC₂.isConnected_jordanOutside).isPreconnected
                |>.subset_connectedComponentIn (TauCeti.mem_jordanOutside_iff.mp (hW_out₂ hz₀))
                  subset_rfl fun h ↦ hz (Or.inr h))
        exact NormedSpace.unbounded_univ ℂ ℂ (((hC₁.isCompact_filledHull.isBounded.union
          hC₂.isCompact_filledHull.isBounded).union (hW_bdd.subset hΩ_sub_W)).subset fun u _ ↦ by
            simpa [Ω] using em (u ∈ TauCeti.filledHull C₁ ∪ TauCeti.filledHull C₂))

/-- Every planar annulus is connected. -/
theorem IsPlanarAnnulus.isConnected {A : Set ℂ} (hA : IsPlanarAnnulus A) : IsConnected A := by
  obtain ⟨J₁, J₂, h₁, h₂, h, rfl⟩ := hA.exists_jordanAnnulus
  exact h.isConnected_jordanAnnulus h₁ h₂

/-- A planar annulus $A \subseteq \mathbb{C}$ **separates $0$ from $\infty$** if $0 \notin A$ and
$0$ lies in the Jordan inside $\mathrm{Int}(J_1)$ of the inner boundary curve $J_1$ of $A$. -/
def AnnulusSeparatesZeroInf (A : Set ℂ) : Prop :=
  IsPlanarAnnulus A ∧ 0 ∉ A ∧
    ∃ J₁ J₂ : Set ℂ, TauCeti.IsJordanCurve J₁ ∧ TauCeti.IsJordanCurve J₂ ∧
      TauCeti.JordanStrictlyEncloses J₁ J₂ ∧ A = TauCeti.jordanAnnulus J₁ J₂ ∧
      (0 : ℂ) ∈ TauCeti.jordanInside J₁

/-- Definitional equation for `Complex.AnnulusSeparatesZeroInf`. -/
theorem annulusSeparatesZeroInf_def (A : Set ℂ) :
    AnnulusSeparatesZeroInf A = (IsPlanarAnnulus A ∧ 0 ∉ A ∧
      ∃ J₁ J₂ : Set ℂ, TauCeti.IsJordanCurve J₁ ∧ TauCeti.IsJordanCurve J₂ ∧
        TauCeti.JordanStrictlyEncloses J₁ J₂ ∧ A = TauCeti.jordanAnnulus J₁ J₂ ∧
        (0 : ℂ) ∈ TauCeti.jordanInside J₁) := rfl

/-- Characterization of `Complex.AnnulusSeparatesZeroInf`. -/
@[simp, grind =] theorem annulusSeparatesZeroInf_iff {A : Set ℂ} :
    AnnulusSeparatesZeroInf A ↔ IsPlanarAnnulus A ∧ 0 ∉ A ∧
      ∃ J₁ J₂ : Set ℂ, TauCeti.IsJordanCurve J₁ ∧ TauCeti.IsJordanCurve J₂ ∧
        TauCeti.JordanStrictlyEncloses J₁ J₂ ∧ A = TauCeti.jordanAnnulus J₁ J₂ ∧
        (0 : ℂ) ∈ TauCeti.jordanInside J₁ := Iff.rfl

/-- For $0 < r < r'$, the concentric open annulus $A_{r, r'}$ satisfies
`Complex.AnnulusSeparatesZeroInf`. -/
theorem annulusSeparatesZeroInf_openAnnulusZero {r r' : ℝ} (hr : 0 < r) (hrr' : r < r') :
    AnnulusSeparatesZeroInf (openAnnulusZero r r') := by
  refine ⟨isPlanarAnnulus_openAnnulusZero hr hrr', by simp [hr.not_gt],
    sphere (0 : ℂ) r, sphere (0 : ℂ) r',
    TauCeti.isJordanCurve_sphere 0 hr, TauCeti.isJordanCurve_sphere 0 (hr.trans hrr'), ?_, ?_, ?_⟩
  · rw [TauCeti.jordanStrictlyEncloses_iff, TauCeti.jordanInside_sphere 0 (hr.trans hrr').le]
    exact fun z hz ↦ mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hz).trans_lt hrr')
  · rw [TauCeti.jordanAnnulus_sphere 0 hr.le (hr.trans hrr').le,
      openAnnulusZero_eq_ball_sdiff_closedBall]
  · rw [TauCeti.jordanInside_sphere 0 hr.le]; exact mem_ball_self hr

/-- Under a continuous injective map $f$ on $U \supseteq \overline{B}(0, \rho)$ ($\rho > 0$),
$f(S(0, \rho))$ is a Jordan curve with inside $f(B(0, \rho))$ and filled hull
$f(\overline{B}(0, \rho))$. -/
theorem image_ball_and_closedBall_eq_jordanInside_and_filledHull {U : Set ℂ} {f : ℂ → ℂ}
    {ρ : ℝ} (hρ : 0 < ρ) (hsub : closedBall (0 : ℂ) ρ ⊆ U)
    (hf_cont : ContinuousOn f U) (hf_inj : InjOn f U) :
    TauCeti.IsJordanCurve (f '' sphere (0 : ℂ) ρ) ∧
      f '' ball (0 : ℂ) ρ = TauCeti.jordanInside (f '' sphere (0 : ℂ) ρ) ∧
      f '' closedBall (0 : ℂ) ρ = TauCeti.filledHull (f '' sphere (0 : ℂ) ρ) := by
  have hJ := (TauCeti.isJordanCurve_sphere 0 hρ).image
    (hf_cont.mono (sphere_subset_closedBall.trans hsub))
    (hf_inj.mono (sphere_subset_closedBall.trans hsub))
  have hD_open : IsOpen (f '' ball (0 : ℂ) ρ) := isOpen_image_of_continuousOn_injOn isOpen_ball
    (hf_cont.mono (ball_subset_closedBall.trans hsub))
    (hf_inj.mono (ball_subset_closedBall.trans hsub))
  have hK_comp : IsCompact (f '' closedBall (0 : ℂ) ρ) :=
    (isCompact_closedBall (0 : ℂ) ρ).image_of_continuousOn (hf_cont.mono hsub)
  have hD_cl : closure (f '' ball (0 : ℂ) ρ) = f '' closedBall (0 : ℂ) ρ := Subset.antisymm
    (closure_minimal (image_mono ball_subset_closedBall) hK_comp.isClosed)
    (by rw [← closure_ball (0 : ℂ) hρ.ne']
        exact (closure_ball (0 : ℂ) hρ.ne' ▸ hf_cont.mono hsub).image_closure)
  have hD_fr : frontier (f '' ball (0 : ℂ) ρ) = f '' sphere (0 : ℂ) ρ := by
    rw [hD_open.frontier_eq, hD_cl, ← (hf_inj.mono hsub).image_sdiff_subset ball_subset_closedBall,
      closedBall_sdiff_ball]
  have hD_in : f '' ball (0 : ℂ) ρ = TauCeti.jordanInside (f '' sphere (0 : ℂ) ρ) := by
    have heq := TauCeti.IsJordanCurve.eq_filledHull_sdiff_of_isOpen_of_isBounded
      (hD_fr ▸ hJ) hD_open (hK_comp.isBounded.subset (image_mono ball_subset_closedBall))
    rwa [hD_fr, ← TauCeti.jordanInside_def] at heq
  exact ⟨hJ, hD_in, by rw [← hD_cl, hD_in, hJ.closure_jordanInside]⟩

/-- Under a continuous injective map $f$ on an open set $U \supseteq \overline{A}_{r, r'}$
($0 < r < r'$), the image $f(A_{r, r'})$ is a planar annulus. -/
theorem isPlanarAnnulus_image_openAnnulusZero {U : Set ℂ} {f : ℂ → ℂ} {r r' : ℝ}
    (hr : 0 < r) (hrr' : r < r') (hU : IsOpen U) (hsub : closedAnnulusZero r r' ⊆ U)
    (hf_cont : ContinuousOn f U) (hf_inj : InjOn f U) :
    IsPlanarAnnulus (f '' openAnnulusZero r r') := by
  have := isCompact_iff_compactSpace.mp (isCompact_closedAnnulusZero r r')
  let e_img : closedAnnulusZero r r' ≃ₜ ↥(f '' closedAnnulusZero r r') :=
    Continuous.homeoOfEquivCompactToT2 (f := (hf_inj.mono hsub).bijOn_image.equiv f)
      ((hf_cont.mono hsub).mapsToRestrict (hf_inj.mono hsub).bijOn_image.mapsTo)
  refine ⟨f '' closedAnnulusZero r r', ⟨(closedAnnulusZeroHomeomorph hr hrr').trans e_img⟩, ?_⟩
  have hsub_open := (openAnnulusZero_subset_closedAnnulusZero r r').trans hsub
  refine Subset.antisymm
    (interior_maximal (image_mono (openAnnulusZero_subset_closedAnnulusZero r r'))
      (isOpen_image_of_continuousOn_injOn (isOpen_openAnnulusZero r r') (hf_cont.mono hsub_open)
        (hf_inj.mono hsub_open))) fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := interior_subset hy; refine ⟨x, ?_, rfl⟩
  rw [← interior_closedAnnulusZero hr r', mem_interior_iff_mem_nhds]
  obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (hf_cont.continuousWithinAt (hsub hx) (isOpen_interior.mem_nhds hy))
  exact Filter.mem_of_superset (Filter.inter_mem (hU.mem_nhds (hsub hx)) hV) fun z ⟨hzU, hzV⟩ ↦
    let ⟨w, hw, hwz⟩ := interior_subset (hVU ⟨hzV, hzU⟩); hf_inj (hsub hw) hzU hwz ▸ hw

/-- If $0 < r < r'$, $U \subseteq \mathbb{C}$ is open with $\overline{B}(0, r') \subseteq U$, and
$f : \mathbb{C} \to \mathbb{C}$ is continuous and injective on $U$ with $f(0) = 0$, then
$f(A_{r, r'})$ satisfies `Complex.AnnulusSeparatesZeroInf`. -/
theorem annulusSeparatesZeroInf_image_openAnnulusZero_of_continuousOn_injOn {U : Set ℂ}
    {f : ℂ → ℂ} {r r' : ℝ} (hr : 0 < r) (hrr' : r < r') (hU : IsOpen U)
    (hsub : closedBall (0 : ℂ) r' ⊆ U) (hf_cont : ContinuousOn f U) (hf_inj : InjOn f U)
    (hf0 : f 0 = 0) : AnnulusSeparatesZeroInf (f '' openAnnulusZero r r') := by
  have hr' : 0 < r' := hr.trans hrr'
  have hsub_ann : closedAnnulusZero r r' ⊆ U :=
    (closedAnnulusZero_eq_closedBall_sdiff_ball r r' ▸ sdiff_subset).trans hsub
  obtain ⟨hJ₁, hI₁, hH₁⟩ := image_ball_and_closedBall_eq_jordanInside_and_filledHull hr
    ((closedBall_subset_closedBall hrr'.le).trans hsub) hf_cont hf_inj
  obtain ⟨hJ₂, hI₂, -⟩ :=
    image_ball_and_closedBall_eq_jordanInside_and_filledHull hr' hsub hf_cont hf_inj
  refine ⟨isPlanarAnnulus_image_openAnnulusZero hr hrr' hU hsub_ann hf_cont hf_inj, ?_,
    f '' sphere (0 : ℂ) r, f '' sphere (0 : ℂ) r', hJ₁, hJ₂, ?_, ?_, ?_⟩
  · rintro ⟨z, hz, hfz⟩
    have hz0 : z = 0 := hf_inj (hsub_ann (openAnnulusZero_subset_closedAnnulusZero r r' hz))
      (hsub (mem_closedBall_self hr'.le)) (hfz.trans hf0.symm)
    exact hr.not_gt (by simpa [hz0] using hz.1)
  · rw [TauCeti.jordanStrictlyEncloses_iff, ← hI₂]
    exact image_mono fun z hz ↦
      mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hz).trans_lt hrr')
  · rw [TauCeti.jordanAnnulus_def, ← hI₂, ← hH₁, openAnnulusZero_eq_ball_sdiff_closedBall]
    exact (hf_inj.mono (ball_subset_closedBall.trans hsub)).image_sdiff_subset
      (closedBall_subset_ball hrr')
  · have hmem0 : f 0 ∈ f '' ball (0 : ℂ) r := mem_image_of_mem f (mem_ball_self hr)
    rwa [hf0, hI₁] at hmem0

/-- If $0 < r < r'$ and $f : \mathbb{C} \simeq_t \mathbb{C}$ is a global homeomorphism with
$f(0) = 0$, then $f(A_{r, r'})$ satisfies `Complex.AnnulusSeparatesZeroInf`. -/
theorem annulusSeparatesZeroInf_image_openAnnulusZero_homeomorph (f : ℂ ≃ₜ ℂ) {r r' : ℝ}
    (hr : 0 < r) (hrr' : r < r') (hf0 : f 0 = 0) :
    AnnulusSeparatesZeroInf (f '' openAnnulusZero r r') :=
  annulusSeparatesZeroInf_image_openAnnulusZero_of_continuousOn_injOn hr hrr' isOpen_univ
    (subset_univ _) f.continuous.continuousOn f.injective.injOn hf0

/-- A map $\gamma : \mathbb{R} \to \mathbb{C}$ is a **separating simple closed loop** in $A$ if it
is continuous on $[0, 1]$, closed ($\gamma(0) = \gamma(1)$), injective on $[0, 1)$, maps $[0, 1]$
into $A$, and whenever $A = \mathrm{Ann}(J_1, J_2)$ for nested Jordan curves $J_1 \subseteq
\mathrm{Int}(J_2)$, the inner filled hull $\widehat{J_1}$ lies in $\mathrm{Int}(\gamma([0, 1]))$.
-/
def IsSeparatingLoopIn (A : Set ℂ) (γ : ℝ → ℂ) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧ γ 0 = γ 1 ∧ InjOn γ (Ico 0 1) ∧ MapsTo γ (Icc 0 1) A ∧
    ∀ J₁ J₂ : Set ℂ, TauCeti.IsJordanCurve J₁ → TauCeti.IsJordanCurve J₂ →
      TauCeti.JordanStrictlyEncloses J₁ J₂ → A = TauCeti.jordanAnnulus J₁ J₂ →
      TauCeti.filledHull J₁ ⊆ TauCeti.jordanInside (γ '' Icc 0 1)

/-- Definitional equation for `Complex.IsSeparatingLoopIn`. -/
theorem isSeparatingLoopIn_def (A : Set ℂ) (γ : ℝ → ℂ) :
    IsSeparatingLoopIn A γ = (ContinuousOn γ (Icc 0 1) ∧ γ 0 = γ 1 ∧ InjOn γ (Ico 0 1) ∧
      MapsTo γ (Icc 0 1) A ∧ ∀ J₁ J₂ : Set ℂ, TauCeti.IsJordanCurve J₁ →
        TauCeti.IsJordanCurve J₂ → TauCeti.JordanStrictlyEncloses J₁ J₂ →
        A = TauCeti.jordanAnnulus J₁ J₂ →
        TauCeti.filledHull J₁ ⊆ TauCeti.jordanInside (γ '' Icc 0 1)) := rfl

/-- Characterization of `Complex.IsSeparatingLoopIn`. -/
@[simp, grind =] theorem isSeparatingLoopIn_iff {A : Set ℂ} {γ : ℝ → ℂ} :
    IsSeparatingLoopIn A γ ↔ ContinuousOn γ (Icc 0 1) ∧ γ 0 = γ 1 ∧ InjOn γ (Ico 0 1) ∧
      MapsTo γ (Icc 0 1) A ∧ ∀ J₁ J₂ : Set ℂ, TauCeti.IsJordanCurve J₁ →
        TauCeti.IsJordanCurve J₂ → TauCeti.JordanStrictlyEncloses J₁ J₂ →
        A = TauCeti.jordanAnnulus J₁ J₂ →
        TauCeti.filledHull J₁ ⊆ TauCeti.jordanInside (γ '' Icc 0 1) := Iff.rfl

/-- The trace $\gamma([0, 1])$ of any separating loop $\gamma$ is a planar Jordan curve. -/
theorem IsSeparatingLoopIn.isJordanCurve_image {A : Set ℂ} {γ : ℝ → ℂ}
    (hγ : IsSeparatingLoopIn A γ) : TauCeti.IsJordanCurve (γ '' Icc 0 1) :=
  TauCeti.isJordanCurve_image_Icc zero_lt_one hγ.1 hγ.2.1 hγ.2.2.1

/-- The family $\Gamma_{\mathrm{sep}}(A)$ of separating simple closed loops in $A$. -/
def annulusSeparatingCurves (A : Set ℂ) : Set (ℝ → ℂ) := {γ : ℝ → ℂ | IsSeparatingLoopIn A γ}

/-- Definitional equation for `Complex.annulusSeparatingCurves`. -/
theorem annulusSeparatingCurves_def (A : Set ℂ) :
    annulusSeparatingCurves A = {γ : ℝ → ℂ | IsSeparatingLoopIn A γ} := rfl

/-- Membership characterization for `Complex.annulusSeparatingCurves`. -/
@[simp, grind =] theorem mem_annulusSeparatingCurves_iff {A : Set ℂ} {γ : ℝ → ℂ} :
    γ ∈ annulusSeparatingCurves A ↔ IsSeparatingLoopIn A γ := Iff.rfl

/-- Constructor for `Complex.IsSeparatingLoopIn` at a specific nested Jordan decomposition
$A = \mathrm{Ann}(J_1, J_2)$, using uniqueness of $(J_1, J_2)$. -/
theorem isSeparatingLoopIn_of_jordanAnnulus {J₁ J₂ : Set ℂ} {γ : ℝ → ℂ}
    (h₁ : TauCeti.IsJordanCurve J₁) (h₂ : TauCeti.IsJordanCurve J₂)
    (h : TauCeti.JordanStrictlyEncloses J₁ J₂) (hcont : ContinuousOn γ (Icc 0 1))
    (hclosed : γ 0 = γ 1) (hinj : InjOn γ (Ico 0 1))
    (hmaps : MapsTo γ (Icc 0 1) (TauCeti.jordanAnnulus J₁ J₂))
    (hencl : TauCeti.filledHull J₁ ⊆ TauCeti.jordanInside (γ '' Icc 0 1)) :
    IsSeparatingLoopIn (TauCeti.jordanAnnulus J₁ J₂) γ := by
  refine ⟨hcont, hclosed, hinj, hmaps, fun J₁' J₂' h₁' h₂' h' heq ↦ ?_⟩
  exact (fun ⟨rfl, rfl⟩ ↦ hencl)
    (jordanAnnulus_inj_of_jordanStrictlyEncloses h₁ h₂ h h₁' h₂' h' heq)

/-- The standard unit-period concentric circle loop $\gamma_\rho(t) = \rho e^{2\pi i t}$ of radius
$\rho$ centered at $0$ in $\mathbb{C}$. -/
noncomputable def concentricLoop (ρ : ℝ) (t : ℝ) : ℂ := circleMap 0 ρ (2 * Real.pi * t)

/-- Definitional equation for `Complex.concentricLoop`. -/
theorem concentricLoop_def (ρ t : ℝ) :
    concentricLoop ρ t = circleMap 0 ρ (2 * Real.pi * t) := rfl

/-- Pointwise evaluation of `Complex.concentricLoop`. -/
@[simp, grind =] theorem concentricLoop_apply (ρ t : ℝ) :
    concentricLoop ρ t = circleMap 0 ρ (2 * Real.pi * t) := rfl

/-- Exponential formula $\gamma_\rho(t) = \rho \exp(2\pi i t)$. -/
theorem concentricLoop_eq_mul_exp (ρ t : ℝ) :
    concentricLoop ρ t = (ρ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) := by
  simp only [concentricLoop_apply, circleMap, zero_add]; congr 2; push_cast; ring

/-- `Complex.concentricLoop ρ` is continuous on $\mathbb{R}$. -/
theorem continuous_concentricLoop (ρ : ℝ) : Continuous (concentricLoop ρ) :=
  (continuous_circleMap 0 ρ).comp (continuous_const.mul continuous_id)

/-- `Complex.concentricLoop ρ` is closed on $[0, 1]$: $\gamma_\rho(0) = \gamma_\rho(1)$. -/
theorem concentricLoop_zero_eq_one (ρ : ℝ) : concentricLoop ρ 0 = concentricLoop ρ 1 := by
  simpa [concentricLoop_apply] using (periodic_circleMap 0 ρ 0).symm

/-- For $\rho \ne 0$, `Complex.concentricLoop ρ` is injective on $[0, 1)$. -/
theorem injOn_concentricLoop_Ico {ρ : ℝ} (hρ : ρ ≠ 0) : InjOn (concentricLoop ρ) (Ico 0 1) := by
  intro s hs t ht hst
  have hcm := injOn_circleMap_of_abs_sub_le' (c := (0 : ℂ)) hρ
    (by linarith : 2 * Real.pi - 0 ≤ 2 * Real.pi)
  exact mul_left_cancel₀ Real.two_pi_pos.ne' (hcm
    ⟨mul_nonneg Real.two_pi_pos.le hs.1, by nlinarith [Real.pi_pos, hs.2]⟩
    ⟨mul_nonneg Real.two_pi_pos.le ht.1, by nlinarith [Real.pi_pos, ht.2]⟩ hst)

/-- For $\rho \ge 0$, the trace of `Complex.concentricLoop ρ` on $[0, 1]$ is $S(0, \rho)$. -/
@[simp] theorem image_concentricLoop_Icc {ρ : ℝ} (hρ : 0 ≤ ρ) :
    concentricLoop ρ '' Icc 0 1 = sphere (0 : ℂ) ρ := by
  have himg : (fun t : ℝ ↦ 2 * Real.pi * t) '' Icc 0 1 = Icc 0 (2 * Real.pi) := by
    ext θ; refine ⟨fun ⟨t, ⟨ht0, ht1⟩, ht⟩ ↦ ht ▸ ⟨by positivity, by nlinarith [Real.pi_pos]⟩,
      fun ⟨hθ0, hθ1⟩ ↦ ⟨θ / (2 * Real.pi), ⟨div_nonneg hθ0 Real.two_pi_pos.le,
        (div_le_one Real.two_pi_pos).mpr hθ1⟩, mul_div_cancel₀ _ Real.two_pi_pos.ne'⟩⟩
  change (circleMap 0 ρ ∘ fun t : ℝ ↦ 2 * Real.pi * t) '' Icc 0 1 = sphere 0 ρ
  rw [image_comp, himg, ← zero_add (2 * Real.pi),
    (periodic_circleMap 0 ρ).image_Icc Real.two_pi_pos 0, range_circleMap, abs_of_nonneg hρ]

/-- For $0 < r < \rho < r'$, the concentric circle $\gamma_\rho$ belongs to
`annulusSeparatingCurves (openAnnulusZero r r')`. -/
theorem concentricLoop_mem_annulusSeparatingCurves_openAnnulusZero {r r' ρ : ℝ} (hr : 0 < r)
    (hρ : ρ ∈ Ioo r r') :
    concentricLoop ρ ∈ annulusSeparatingCurves (openAnnulusZero r r') := by
  have hρ_pos : 0 < ρ := hr.trans hρ.1; have hr'_pos : 0 < r' := hρ_pos.trans hρ.2
  have hA : openAnnulusZero r r' = TauCeti.jordanAnnulus (sphere 0 r) (sphere 0 r') := by
    rw [TauCeti.jordanAnnulus_sphere 0 hr.le hr'_pos.le, openAnnulusZero_eq_ball_sdiff_closedBall]
  rw [mem_annulusSeparatingCurves_iff, hA]
  refine isSeparatingLoopIn_of_jordanAnnulus (TauCeti.isJordanCurve_sphere 0 hr)
    (TauCeti.isJordanCurve_sphere 0 hr'_pos) ?_ (continuous_concentricLoop ρ).continuousOn
    (concentricLoop_zero_eq_one ρ) (injOn_concentricLoop_Ico hρ_pos.ne') ?_ ?_
  · rw [TauCeti.jordanStrictlyEncloses_iff, TauCeti.jordanInside_sphere 0 hr'_pos.le]
    exact fun z hz ↦
      mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hz).trans_lt (hρ.1.trans hρ.2))
  · rw [← hA]; intro t _; simp [concentricLoop_apply, abs_of_pos hρ_pos, hρ.1, hρ.2]
  · rw [image_concentricLoop_Icc hρ_pos.le, TauCeti.filledHull_sphere 0 hr.le,
      TauCeti.jordanInside_sphere 0 hρ_pos.le]; exact closedBall_subset_ball hρ.1

end PlanarAnnuliAndLoops

section AnnulusConformalModulus

/-- Any line segment from a point inside a Jordan curve $\Gamma$ to a point outside
$\mathrm{Int}(\Gamma)$ intersects $\Gamma$. -/
theorem exists_lineMap_mem_of_mem_jordanInside_of_notMem_jordanInside {Γ : Set ℂ} {z w : ℂ}
    (hΓ : TauCeti.IsJordanCurve Γ) (hz : z ∈ TauCeti.jordanInside Γ)
    (hw : w ∉ TauCeti.jordanInside Γ) : ∃ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap z w s ∈ Γ := by
  by_contra! hnot
  rcases hΓ.subset_jordanInside_or_jordanOutside
    (isPreconnected_Icc.image _ (AffineMap.lineMap_continuous (R := ℝ)).continuousOn)
    (disjoint_left.mpr fun _ ⟨s, hs, hx⟩ ↦ hx ▸ hnot s hs) with hin | hout
  · exact hw (hin ⟨1, ⟨zero_le_one, le_rfl⟩, AffineMap.lineMap_apply_one z w⟩)
  · exact disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside Γ) hz
      (hout ⟨0, ⟨le_rfl, zero_le_one⟩, AffineMap.lineMap_apply_zero z w⟩)

/-- For any rectifiable closed loop $\gamma$ on $[0, 1]$ and $t_1, t_2 \in [0, 1]$, twice the
chord distance $2 d(\gamma(t_1), \gamma(t_2))$ is at most the total variation of $\gamma$. -/
theorem two_mul_dist_le_toReal_eVariationOn_of_loop {γ : ℝ → ℂ} (hγ : Metric.IsRectifiableCurve γ)
    (hclosed : γ 0 = γ 1) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) :
    2 * dist (γ t₁) (γ t₂) ≤ (eVariationOn γ (Icc 0 1)).toReal := by
  suffices h : ∀ u v, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → u ≤ v →
      2 * dist (γ u) (γ v) ≤ (eVariationOn γ (Icc 0 1)).toReal from
    (le_total t₁ t₂).elim (h t₁ t₂ ht₁ ht₂) fun h21 ↦
      (mul_le_mul_of_nonneg_left (dist_comm _ _).le (by norm_num)).trans (h t₂ t₁ ht₂ ht₁ h21)
  intro u v hu hv huv
  have hd1 := hγ.dist_le_variationOnFromTo_sub ⟨le_rfl, zero_le_one⟩ hu hu.1
  have hd2 := hγ.dist_le_variationOnFromTo_sub hu hv huv
  have hd3 := hγ.dist_le_variationOnFromTo_sub hv ⟨zero_le_one, le_rfl⟩ hv.2
  have htri : dist (γ u) (γ v) ≤ dist (γ u) (γ 0) + dist (γ 1) (γ v) :=
    (dist_triangle (γ u) (γ 0) (γ v)).trans_eq (by rw [hclosed, dist_comm (γ 1) (γ v)])
  rw [dist_comm (γ v) (γ u)] at hd2
  linarith [variationOnFromTo.self γ (Icc 0 1) 0,
    show variationOnFromTo γ (Icc 0 1) 0 1 = (eVariationOn γ (Icc 0 1)).toReal from
      (variationOnFromTo.eq_of_le _ _ zero_le_one).trans (by rw [inter_self])]

/-- Parametric extended-real line integral formula for an absolutely continuous planar curve
$\gamma : [0, 1] \to \mathbb{C}$. -/
theorem curveELIntegral_eq_of_absolutelyContinuousOnInterval_complex {γ : ℝ → ℂ}
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) (ρ : ℂ → ℝ≥0∞) :
    curveELIntegral ρ γ = ∫⁻ t in Icc (0 : ℝ) 1, ρ (γ t) * ENNReal.ofReal ‖deriv γ t‖ := by
  let ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hγ' := ι.lipschitzWith.comp_absolutelyContinuousOnInterval hγ
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hrect : Metric.IsRectifiableCurve γ := ⟨uIcc_of_le h01 ▸ hγ.continuousOn,
    uIcc_of_le h01 ▸ hγ.boundedVariationOn⟩
  have hrect' := isRectifiableCurve_of_absolutelyContinuousOnInterval hγ'
  have hev : ∀ s : Set ℝ, eVariationOn (ι ∘ γ) s = eVariationOn γ s := fun s ↦ by
    simp only [eVariationOn, Function.comp_apply, ι.isometry.edist_eq]
  have hnp : EqOn (ι ∘ naturalParameterization γ (Icc 0 1) 0)
      (naturalParameterization (ι ∘ γ) (Icc 0 1) 0)
      (Icc 0 (eVariationOn (ι ∘ γ) (Icc 0 1)).toReal) :=
    hrect'.eqOn_naturalParameterization fun t ht ↦ by
      have hv : variationOnFromTo (ι ∘ γ) (Icc 0 1) 0 t = variationOnFromTo γ (Icc 0 1) 0 t := by
        rw [variationOnFromTo.eq_of_le _ _ ht.1, variationOnFromTo.eq_of_le _ _ ht.1, hev]
      rw [Function.comp_apply, hv, Function.comp_apply,
        hrect.naturalParameterization_variationOnFromTo ht, Function.comp_apply]
  have hlhs : curveELIntegral ρ γ = curveELIntegral (ρ ∘ ι.symm) (ι ∘ γ) := by
    rw [hrect.curveELIntegral_eq, hrect'.curveELIntegral_eq, ← hev (Icc 0 1)]
    exact setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
      rw [Function.comp_apply, ← hnp hs, Function.comp_apply, ι.symm_apply_apply]
  rw [hlhs, curveELIntegral_eq_of_absolutelyContinuousOnInterval hγ' (ρ ∘ ι.symm)]
  refine setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  have hd : deriv (ι ∘ γ) t = ι (deriv γ t) := by
    by_cases hdt : DifferentiableAt ℝ γ t
    · exact ((ι : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp_hasDerivAt t
        hdt.hasDerivAt).deriv
    · have hdt' : ¬ DifferentiableAt ℝ (ι ∘ γ) t := fun h ↦ hdt <| by
        simpa [Function.comp_def] using
          ((ι.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).differentiableAt).comp t h
      rw [deriv_zero_of_not_differentiableAt hdt, deriv_zero_of_not_differentiableAt hdt', map_zero]
  simp only [Function.comp_apply, ι.symm_apply_apply, hd, ι.norm_map]

/-- Derivative of `Complex.concentricLoop ρ` at $t \in \mathbb{R}$. -/
theorem hasDerivAt_concentricLoop (ρ t : ℝ) :
    HasDerivAt (concentricLoop ρ) ((2 * Real.pi : ℝ) • (circleMap 0 ρ (2 * Real.pi * t) * I)) t :=
  (hasDerivAt_circleMap (0 : ℂ) ρ (2 * Real.pi * t)).scomp t
    (by simpa using (hasDerivAt_id t).const_mul (2 * Real.pi))

/-- Explicit derivative formula for `Complex.concentricLoop ρ`. -/
theorem deriv_concentricLoop (ρ t : ℝ) :
    deriv (concentricLoop ρ) t = (2 * Real.pi : ℝ) • (circleMap 0 ρ (2 * Real.pi * t) * I) :=
  (hasDerivAt_concentricLoop ρ t).deriv

/-- Constant speed $\lVert \gamma_\rho'(t) \rVert = 2\pi \rho$ for $\rho \ge 0$. -/
theorem norm_deriv_concentricLoop {ρ : ℝ} (hρ : 0 ≤ ρ) (t : ℝ) :
    ‖deriv (concentricLoop ρ) t‖ = 2 * Real.pi * ρ := by
  rw [deriv_concentricLoop, norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le, norm_mul, norm_I,
    mul_one, norm_circleMap_zero, abs_of_nonneg hρ]

/-- `Complex.concentricLoop ρ` is absolutely continuous on $[0, 1]$. -/
theorem absolutelyContinuousOnInterval_concentricLoop (ρ : ℝ) :
    AbsolutelyContinuousOnInterval (concentricLoop ρ) 0 1 := by
  let C : ℝ≥0 := ⟨2 * Real.pi * |ρ|, by positivity⟩
  exact (lipschitzWith_of_nnNorm_deriv_le (C := C)
    (fun t ↦ (hasDerivAt_concentricLoop ρ t).differentiableAt) fun t ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, deriv_concentricLoop, norm_smul,
        Real.norm_of_nonneg Real.two_pi_pos.le, norm_mul, norm_I, mul_one, norm_circleMap_zero]
      exact le_rfl).lipschitzOnWith.absolutelyContinuousOnInterval

/-- `Complex.concentricLoop ρ` is rectifiable on $[0, 1]$. -/
theorem isRectifiableCurve_concentricLoop (ρ : ℝ) :
    Metric.IsRectifiableCurve (concentricLoop ρ) :=
  ⟨(continuous_concentricLoop ρ).continuousOn, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
    (absolutelyContinuousOnInterval_concentricLoop ρ).boundedVariationOn⟩

/-- Line integral of $g : \mathbb{C} \to [0, \infty]$ along `Complex.concentricLoop ρ` ($\rho > 0$)
equals `TauCeti.circleLIntegral g 0 ρ`. -/
theorem curveELIntegral_concentricLoop {ρ : ℝ} (hρ : 0 < ρ) (g : ℂ → ℝ≥0∞) :
    curveELIntegral g (concentricLoop ρ) = TauCeti.circleLIntegral g 0 ρ := by
  rw [curveELIntegral_eq_of_absolutelyContinuousOnInterval_complex
    (absolutelyContinuousOnInterval_concentricLoop ρ)]
  simp_rw [norm_deriv_concentricLoop hρ.le, concentricLoop_apply]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  have haff := TauCeti.setLIntegral_comp_mul_add_uIoc
    (fun θ ↦ g (circleMap 0 ρ θ)) Real.two_pi_pos.ne' 0 0 1
  simp only [mul_zero, add_zero, mul_one, uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    uIoc_of_le Real.two_pi_pos.le, restrict_Ioc_eq_restrict_Icc] at haff
  rw [haff, abs_inv, abs_of_pos Real.two_pi_pos,
    TauCeti.circleLIntegral_eq_lintegral_Ioc g 0 ρ 0, zero_add,
    ENNReal.ofReal_mul Real.two_pi_pos.le, mul_comm (ENNReal.ofReal (2 * Real.pi)⁻¹),
    mul_assoc, ← mul_assoc (ENNReal.ofReal (2 * Real.pi)⁻¹),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le), inv_mul_cancel₀ Real.two_pi_pos.ne',
    ENNReal.ofReal_one, one_mul, mul_comm _ (ENNReal.ofReal ρ), restrict_Ioc_eq_restrict_Icc]

/-- Radial logarithmic integral $\int_{(r, r')} \sigma^{-1} \, d\sigma = \log(r' / r)$ in
`ℝ≥0∞` for $0 < r < r'$. -/
theorem lintegral_inv_ofReal_Ioo_eq_log {r r' : ℝ} (hr : 0 < r) (hrr' : r < r') :
    ∫⁻ ρ in Ioo r r', (ENNReal.ofReal ρ)⁻¹ = ENNReal.ofReal (Real.log (r' / r)) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x⁻¹) (uIcc r r') :=
    ContinuousOn.inv₀ continuousOn_id fun x hx ↦ (hr.trans_le (uIcc_of_le hrr'.le ▸ hx).1).ne'
  have hval : ∫ x in Ioo r r', x⁻¹ = Real.log (r' / r) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hrr'.le]
    exact integral_inv_of_pos hr (hr.trans hrr')
  rw [← hval, ofReal_integral_eq_lintegral_ofReal
    (hcont.intervalIntegrable.1.mono_set Ioo_subset_Ioc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ (inv_pos.mpr (hr.trans hx.1)).le)]
  exact setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦
    (ENNReal.ofReal_inv_of_pos (hr.trans hx.1)).symm

/-- Extended-real conformal $2$-modulus $M(A) = M_2(\Gamma_{\mathrm{sep}}(A))$ of a planar set
$A \subseteq \mathbb{C}$, defined as the planar $2$-modulus of its separating loop family. -/
noncomputable def annulusModulusExt (A : Set ℂ) : ℝ≥0∞ :=
  PaperLib.MeasureTheory.curvePModulus volume 2 (annulusSeparatingCurves A)

/-- Definitional equation for `Complex.annulusModulusExt`. -/
theorem annulusModulusExt_def (A : Set ℂ) :
    annulusModulusExt A =
      PaperLib.MeasureTheory.curvePModulus volume 2 (annulusSeparatingCurves A) := rfl

/-- Real-valued conformal $2$-modulus of a planar set $A \subseteq \mathbb{C}$. -/
noncomputable def annulusModulus (A : Set ℂ) : ℝ := (annulusModulusExt A).toReal

/-- Definitional equation for `Complex.annulusModulus`. -/
theorem annulusModulus_def (A : Set ℂ) :
    annulusModulus A = (annulusModulusExt A).toReal := rfl

/-- The real conformal modulus `Complex.annulusModulus A` is nonnegative. -/
theorem annulusModulus_nonneg (A : Set ℂ) : 0 ≤ annulusModulus A := ENNReal.toReal_nonneg

/-- When `annulusModulusExt A ≠ ⊤`, `ENNReal.ofReal (annulusModulus A)` recovers it. -/
theorem ofReal_annulusModulus {A : Set ℂ} (hfin : annulusModulusExt A ≠ ⊤) :
    ENNReal.ofReal (annulusModulus A) = annulusModulusExt A := ENNReal.ofReal_toReal hfin

/-- Every planar annulus $A$ satisfying `Complex.AnnulusSeparatesZeroInf` has finite conformal
modulus (`annulusModulusExt A ≠ ⊤`). -/
theorem annulusModulusExt_ne_top_of_annulusSeparatesZeroInf {A : Set ℂ}
    (hA : AnnulusSeparatesZeroInf A) : annulusModulusExt A ≠ ⊤ := by
  obtain ⟨hA_plan, -, J₁, J₂, hJ₁, hJ₂, hJ, hA_eq, h0_in⟩ := hA
  obtain ⟨δ, hδ, hball_in⟩ := Metric.isOpen_iff.mp hJ₁.isOpen_jordanInside 0 h0_in
  let r₀ : ℝ := δ / 2; have hr₀ : 0 < r₀ := half_pos hδ
  have hpos_in : (r₀ : ℂ) ∈ TauCeti.jordanInside J₁ :=
    hball_in (by simpa [r₀, Real.norm_of_nonneg hr₀.le, abs_of_pos hδ] using half_lt_self hδ)
  have hneg_in : (-r₀ : ℂ) ∈ TauCeti.jordanInside J₁ :=
    hball_in (by simpa [r₀, abs_of_pos hr₀, abs_of_pos hδ] using half_lt_self hδ)
  let ρ : ℂ → ℝ≥0∞ := A.indicator fun _ ↦ ENNReal.ofReal (4 * r₀)⁻¹
  have hρ_adm : ρ ∈ admissibleDensities (annulusSeparatingCurves A) := by
    refine ⟨measurable_const.indicator hA_plan.isOpen.measurableSet, fun γ hγ hrect ↦ ?_⟩
    let Γ := γ '' Icc 0 1; have hΓ : TauCeti.IsJordanCurve Γ := hγ.isJordanCurve_image
    have hH₁_in := hγ.2.2.2.2 J₁ J₂ hJ₁ hJ₂ hJ hA_eq
    obtain ⟨C_R, hC_R⟩ := isBounded_iff_forall_norm_le.mp hΓ.isCompact_filledHull.isBounded
    let M : ℝ := max C_R r₀ + 1
    have hr₀_le_M : r₀ ≤ M := (le_max_right C_R r₀).trans (lt_add_one _).le
    have hM_not : ∀ x : ℝ, |x| = M → (x : ℂ) ∉ TauCeti.jordanInside Γ := fun x hx hm ↦
      (lt_of_le_of_lt (le_max_left C_R r₀) (lt_add_one _)).not_ge <| by
        simpa [hx] using hC_R (x : ℂ) (TauCeti.jordanInside_subset_filledHull Γ hm)
    obtain ⟨s₁, hs₁, t₁, ht₁, hγt₁⟩ := exists_lineMap_mem_of_mem_jordanInside_of_notMem_jordanInside
      hΓ (hH₁_in (TauCeti.jordanInside_subset_filledHull J₁ hpos_in))
      (hM_not M (abs_of_pos (hr₀.trans_le hr₀_le_M)))
    obtain ⟨s₂, hs₂, t₂, ht₂, hγt₂⟩ := exists_lineMap_mem_of_mem_jordanInside_of_notMem_jordanInside
      hΓ (hH₁_in (TauCeti.jordanInside_subset_filledHull J₁ hneg_in))
      (by simpa using hM_not (-M) (by rw [abs_neg, abs_of_pos (hr₀.trans_le hr₀_le_M)]))
    have hre₁ : r₀ ≤ (γ t₁).re := by
      rw [hγt₁, AffineMap.lineMap_apply_module]
      simp only [add_re, smul_re, ofReal_re, smul_eq_mul]; nlinarith [hs₁.1, hs₁.2, hr₀_le_M]
    have hre₂ : (γ t₂).re ≤ -r₀ := by
      rw [hγt₂, AffineMap.lineMap_apply_module]
      simp only [add_re, smul_re, neg_re, ofReal_re, smul_eq_mul]
      nlinarith [hs₂.1, hs₂.2, hr₀_le_M]
    have hL : 4 * r₀ ≤ (eVariationOn γ (Icc 0 1)).toReal := by
      have hdist : 2 * r₀ ≤ dist (γ t₁) (γ t₂) :=
        (by rw [sub_re]; linarith : 2 * r₀ ≤ (γ t₁ - γ t₂).re).trans
          ((re_le_norm _).trans_eq (dist_eq_norm _ _).symm)
      linarith [two_mul_dist_le_toReal_eVariationOn_of_loop hrect hγ.2.1 ht₁ ht₂]
    set L := (eVariationOn γ (Icc 0 1)).toReal
    have hnp_mem : ∀ s ∈ Icc 0 L, naturalParameterization γ (Icc 0 1) 0 s ∈ A := fun s hs ↦
      let ⟨_, ht, hst⟩ := (hrect.2.image_naturalParameterization_Icc hrect.1 zero_le_one).symm ▸
        mem_image_of_mem _ hs; hst ▸ hγ.2.2.2.1 ht
    rw [hrect.curveELIntegral_eq, setLIntegral_congr_fun measurableSet_Icc
      fun s hs ↦ indicator_of_mem (hnp_mem s hs) _, setLIntegral_const, Real.volume_Icc, sub_zero,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity))]
    exact ENNReal.one_le_ofReal.mpr ((le_inv_mul_iff₀ (by positivity)).mpr (by linarith))
  obtain ⟨R_A, hR_A⟩ := isBounded_iff_forall_norm_le.mp hA_plan.isBounded
  have hvol_lt : volume A < ⊤ := (measure_mono fun z hz ↦
    mem_ball_zero_iff.mpr ((hR_A z hz).trans_lt (lt_add_one R_A))).trans_lt measure_ball_lt_top
  have hle : annulusModulusExt A ≤ ENNReal.ofReal ((4 * r₀)⁻¹ ^ 2) * volume A := by
    refine (sInf_le (mem_image_of_mem _ hρ_adm)).trans ?_
    simp_rw [show ∀ z : ℂ, ρ z ^ (2 : ℝ) =
        A.indicator (fun _ ↦ ENNReal.ofReal ((4 * r₀)⁻¹ ^ 2)) z from fun z ↦ by
      by_cases hz : z ∈ A
      · dsimp only [ρ]; rw [indicator_of_mem hz, indicator_of_mem hz, ENNReal.rpow_ofNat,
          ← ENNReal.ofReal_pow (by positivity)]
      · simp [ρ, hz]]
    rw [lintegral_indicator hA_plan.isOpen.measurableSet, setLIntegral_const]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_lt.ne) hle

/-- Inclusion monotonicity of `Complex.annulusSeparatingCurves` between origin-infinity separating
planar annuli. -/
theorem annulusSeparatingCurves_mono {A₁ A₂ : Set ℂ} (hsub : A₁ ⊆ A₂)
    (h₁ : AnnulusSeparatesZeroInf A₁) (h₂ : AnnulusSeparatesZeroInf A₂) :
    annulusSeparatingCurves A₁ ⊆ annulusSeparatingCurves A₂ := fun γ hγ ↦ by
  obtain ⟨-, -, J₁₁, J₁₂, hJ₁₁, hJ₁₂, hse₁, hA₁_eq, h0_in₁⟩ := h₁
  obtain ⟨-, -, J₂₁, J₂₂, hJ₂₁, hJ₂₂, hse₂, hA₂_eq, h0_in₂⟩ := h₂
  let Γ := γ '' Icc 0 1; have hΓ : TauCeti.IsJordanCurve Γ := hγ.isJordanCurve_image
  have h0_in_Γ : (0 : ℂ) ∈ TauCeti.jordanInside Γ :=
    hγ.2.2.2.2 J₁₁ J₁₂ hJ₁₁ hJ₁₂ hse₁ hA₁_eq (TauCeti.jordanInside_subset_filledHull J₁₁ h0_in₁)
  rw [mem_annulusSeparatingCurves_iff, hA₂_eq]
  refine isSeparatingLoopIn_of_jordanAnnulus hJ₂₁ hJ₂₂ hse₂ hγ.1 hγ.2.1 hγ.2.2.1
    (hA₂_eq ▸ hγ.2.2.2.1.mono_right hsub) ?_
  have hdisj : Disjoint (TauCeti.filledHull J₂₁) Γ := disjoint_left.mpr fun z hzH ⟨t, ht, hzt⟩ ↦
    (TauCeti.mem_jordanAnnulus_iff.mp (hA₂_eq ▸ hsub (hzt ▸ hγ.2.2.2.1 ht))).2 hzH
  exact (hΓ.subset_jordanInside_or_jordanOutside
    (hJ₂₁.closure_jordanInside ▸ hJ₂₁.isConnected_jordanInside.isPreconnected.closure)
    hdisj).resolve_right fun hout ↦ disjoint_left.mp
      (TauCeti.disjoint_jordanInside_jordanOutside Γ) h0_in_Γ
      (hout (TauCeti.jordanInside_subset_filledHull J₂₁ h0_in₂))

/-- Inclusion monotonicity of `Complex.annulusModulusExt` between origin-infinity separating planar
annuli. -/
theorem annulusModulusExt_mono {A₁ A₂ : Set ℂ} (hsub : A₁ ⊆ A₂)
    (h₁ : AnnulusSeparatesZeroInf A₁) (h₂ : AnnulusSeparatesZeroInf A₂) :
    annulusModulusExt A₁ ≤ annulusModulusExt A₂ :=
  PaperLib.MeasureTheory.curvePModulus_mono volume 2 (annulusSeparatingCurves_mono hsub h₁ h₂)

/-- **Concentric annulus modulus formula (extended-real version).** For $0 < r < r'$,
$M(A_{r, r'}) = \frac{1}{2\pi} \log(r' / r)$. -/
theorem annulusModulusExt_openAnnulusZero {r r' : ℝ} (hr : 0 < r) (hrr' : r < r') :
    annulusModulusExt (openAnnulusZero r r') =
      ENNReal.ofReal ((1 / (2 * Real.pi)) * Real.log (r' / r)) := by
  have hr' : 0 < r' := hr.trans hrr'
  refine le_antisymm ?_ ?_
  · let ρ₀ : ℂ → ℝ≥0∞ :=
      (openAnnulusZero r r').indicator fun z ↦ ENNReal.ofReal (2 * Real.pi * ‖z‖)⁻¹
    have hρ₀_meas : Measurable ρ₀ :=
      (ENNReal.measurable_ofReal.comp (measurable_const.mul continuous_norm.measurable).inv)
        |>.indicator (measurableSet_openAnnulusZero r r')
    have hρ₀_adm : ρ₀ ∈ admissibleDensities (annulusSeparatingCurves (openAnnulusZero r r')) := by
      refine ⟨hρ₀_meas, fun γ hγ hrect ↦ ?_⟩
      have h0_in : (0 : ℂ) ∈ TauCeti.filledHull (γ '' Icc 0 1) \ (γ '' Icc 0 1) := by
        rw [← TauCeti.jordanInside_def]
        refine hγ.2.2.2.2 (sphere 0 r) (sphere 0 r') (TauCeti.isJordanCurve_sphere 0 hr)
          (TauCeti.isJordanCurve_sphere 0 hr') ?_ ?_
          (TauCeti.filledHull_sphere (0 : ℂ) hr.le ▸ mem_closedBall_self hr.le)
        · rw [TauCeti.jordanStrictlyEncloses_iff, TauCeti.jordanInside_sphere 0 hr'.le]
          exact fun z hz ↦ mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hz).trans_lt hrr')
        · rw [TauCeti.jordanAnnulus_sphere 0 hr.le hr'.le, openAnnulusZero_eq_ball_sdiff_closedBall]
      set η := naturalParameterization γ (Icc 0 1) 0
      set L := (eVariationOn γ (Icc 0 1)).toReal; have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
      have h0_not_η : (0 : ℂ) ∉ η '' uIcc 0 L :=
        (uIcc_of_le hL_nn ▸ hrect.2.image_naturalParameterization_Icc hrect.1 zero_le_one).symm ▸
          h0_in.2
      have hwind_norm : ‖TauCeti.Contour.windingNumber η 0 L 0‖ = 1 := by
        rw [ContinuousOn.windingNumber_naturalParameterization_eq_jordanSign
          hrect.1 hγ.2.1 hγ.2.2.1 h0_in]
        rcases BoundedVariationOn.jordanSign_naturalParameterization_eq_one_or_neg_one
          zero_lt_one hrect.2 hrect.1 hγ.2.1 hγ.2.2.1 with hs | hs <;> simp [hs]
      have hint_norm : 2 * Real.pi = ‖∫ s in 0..L, (η s)⁻¹ * deriv η s‖ := by
        have hn := congrArg norm ((hrect.2.absolutelyContinuousOnInterval_naturalParameterization
          hrect.1 zero_le_one).windingNumber_eq_integral h0_not_η)
        rw [hwind_norm, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one] at hn
        simp only [sub_zero] at hn; linarith [(eq_inv_mul_iff_mul_eq₀ Real.two_pi_pos.ne').mp hn]
      have h2π_le : ENNReal.ofReal (2 * Real.pi) ≤ ∫⁻ s in Icc 0 L, ENNReal.ofReal ‖η s‖⁻¹ := by
        rw [hint_norm, intervalIntegral.integral_of_le hL_nn, ofReal_norm,
          ← restrict_Ioo_eq_restrict_Icc]
        refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        rw [← restrict_Ioo_eq_restrict_Ioc]
        refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
        have hlip_d : ‖deriv η s‖ ≤ 1 := by
          simpa using norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hs.1 hs.2)
            hrect.lipschitzOnWith_naturalParameterization
        rw [← ofReal_norm, norm_mul, norm_inv]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_of_le_one_right (inv_nonneg.mpr (norm_nonneg _)) hlip_d)
      have hη_in : ∀ s ∈ Icc 0 L, η s ∈ openAnnulusZero r r' := fun s hs ↦ by
        obtain ⟨t, ht, hst⟩ : η s ∈ γ '' Icc 0 1 :=
          (hrect.2.image_naturalParameterization_Icc hrect.1 zero_le_one).symm ▸
            mem_image_of_mem _ hs
        exact hst ▸ hγ.2.2.2.1 ht
      rw [hrect.curveELIntegral_eq]
      calc (1 : ℝ≥0∞) = ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (2 * Real.pi) := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
              inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ * ∫⁻ s in Icc 0 L, ENNReal.ofReal ‖η s‖⁻¹ := by gcongr
        _ = ∫⁻ s in Icc 0 L, ρ₀ (η s) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
            dsimp only [ρ₀]
            rw [indicator_of_mem (hη_in s hs),
              ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le)]
            congr 1; ring
    refine (sInf_le (mem_image_of_mem _ hρ₀_adm)).trans_eq ?_
    simp_rw [show ∀ x : ℝ≥0∞, x ^ (2 : ℝ) = x ^ 2 from fun x ↦ by simp]
    rw [← TauCeti.lintegral_circleLIntegral_eq_lintegral (hρ₀_meas.pow_const 2) 0]
    have hcirc : ∀ σ ∈ Ioi (0 : ℝ), TauCeti.circleLIntegral (fun z ↦ ρ₀ z ^ 2) 0 σ =
        (Ioo r r').indicator (fun σ ↦ ENNReal.ofReal (2 * Real.pi)⁻¹ * (ENNReal.ofReal σ)⁻¹) σ := by
      intro σ (hσ_pos : 0 < σ)
      by_cases hmem : σ ∈ Ioo r r'
      · rw [indicator_of_mem hmem, TauCeti.circleLIntegral_congr 0 σ (h := fun _ ↦
            ENNReal.ofReal ((2 * Real.pi * σ)⁻¹ ^ 2)) fun _ z hz ↦ by
          have hzn : ‖z‖ = σ := mem_sphere_zero_iff_norm.mp hz
          dsimp only [ρ₀]
          rw [indicator_of_mem (show z ∈ openAnnulusZero r r' from ⟨hzn ▸ hmem.1, hzn ▸ hmem.2⟩),
            hzn, ← ENNReal.ofReal_pow (inv_nonneg.mpr (by positivity))],
          TauCeti.circleLIntegral_const, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_inv_of_pos hσ_pos,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le)]
        congr 1; field_simp [Real.two_pi_pos.ne', hσ_pos.ne']
      · rw [indicator_of_notMem hmem, TauCeti.circleLIntegral_congr 0 σ (h := 0) fun _ z hz ↦ by
          simp [ρ₀, show z ∉ openAnnulusZero r r' from fun hzA ↦
            hmem ⟨mem_sphere_zero_iff_norm.mp hz ▸ hzA.1,
              mem_sphere_zero_iff_norm.mp hz ▸ hzA.2⟩], TauCeti.circleLIntegral_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcirc, setLIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_left fun x (hx : x ∈ Ioo r r') ↦ hr.trans hx.1,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_inv_ofReal_Ioo_eq_log hr hrr',
      ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le), one_div]
  · refine le_sInf ?_; rintro _ ⟨ρ_adm, ⟨hmeas, hadm⟩, rfl⟩
    simp_rw [show ∀ x : ℝ≥0∞, x ^ (2 : ℝ) = x ^ 2 from fun x ↦ by simp]
    have hcirc_ge : ∀ σ ∈ Ioo r r', 1 ≤ TauCeti.circleLIntegral ρ_adm 0 σ ^ 2 := fun σ hσ ↦ by
      simpa using pow_le_pow_left (by
        rw [← curveELIntegral_concentricLoop (hr.trans hσ.1)]
        exact hadm _ (concentricLoop_mem_annulusSeparatingCurves_openAnnulusZero hr hσ)
          (isRectifiableCurve_concentricLoop σ) : 1 ≤ TauCeti.circleLIntegral ρ_adm 0 σ) 2
    rw [show ENNReal.ofReal ((1 / (2 * Real.pi)) * Real.log (r' / r)) =
        ENNReal.ofReal (Real.log (r' / r)) / ENNReal.ofReal (2 * Real.pi) by
        rw [one_div_mul_eq_div, ENNReal.ofReal_div_of_pos Real.two_pi_pos],
      ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact (lintegral_inv_ofReal_Ioo_eq_log hr hrr').symm.le.trans <|
      (setLIntegral_mono' measurableSet_Ioo fun σ hσ ↦ by
        rw [div_eq_mul_inv]; simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (hcirc_ge σ hσ) zero_le).trans <|
      (lintegral_mono_set fun σ (hσ : σ ∈ Ioo r r') ↦ hr.trans hσ.1).trans
        (TauCeti.lintegral_circleLIntegral_sq_div_le_lintegral_sq hmeas 0)

/-- **Concentric annulus modulus formula (real-valued version).** For $0 < r < r'$,
$\mathrm{annulusModulus}(A_{r, r'}) = \frac{1}{2\pi} \log(r' / r)$. -/
theorem annulusModulus_openAnnulusZero {r r' : ℝ} (hr : 0 < r) (hrr' : r < r') :
    annulusModulus (openAnnulusZero r r') = (1 / (2 * Real.pi)) * Real.log (r' / r) := by
  rw [annulusModulus_def, annulusModulusExt_openAnnulusZero hr hrr']
  exact ENNReal.toReal_ofReal
    (mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hr).mpr hrr'.le)))

/-- Monotonicity of `Complex.annulusModulusExt` for concentric annuli contained in $A$. -/
theorem annulusModulusExt_le_of_subset {A : Set ℂ} {r r' : ℝ} (hr : 0 < r) (hrr' : r < r')
    (hsub : openAnnulusZero r r' ⊆ A) (hA : AnnulusSeparatesZeroInf A) :
    annulusModulusExt (openAnnulusZero r r') ≤ annulusModulusExt A :=
  annulusModulusExt_mono hsub (annulusSeparatesZeroInf_openAnnulusZero hr hrr') hA

/-- Monotonicity of `Complex.annulusModulus` for concentric annuli contained in $A$. -/
theorem annulusModulus_le_of_subset {A : Set ℂ} {r r' : ℝ} (hr : 0 < r) (hrr' : r < r')
    (hsub : openAnnulusZero r r' ⊆ A) (hA : AnnulusSeparatesZeroInf A) :
    annulusModulus (openAnnulusZero r r') ≤ annulusModulus A :=
  ENNReal.toReal_mono (annulusModulusExt_ne_top_of_annulusSeparatesZeroInf hA)
    (annulusModulusExt_le_of_subset hr hrr' hsub hA)

end AnnulusConformalModulus

end Complex
