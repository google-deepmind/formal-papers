module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Covering.Quotient
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.Regular.Basic

import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed.Equivalence
import TauCeti.AlgebraicTopology.UniversalCover.Deck.FundamentalGroup.Opposite
import TauCeti.Analysis.Normed.Module.Ball.Radial.OrderIso
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Homeomorph
import TauCeti.Topology.Homeomorph.Extend

/-!
# Morton Brown's Monotone Open-Cell Union Theorem and Universal-Cover Rigidity Invariants

This module develops compactly supported piecewise-radial engulfing homeomorphisms on real normed
spaces, proves Morton Brown's 1961 theorem that any topological space exhausted by a countable
monotone sequence of open subsets homeomorphic to $d$-dimensional Euclidean space is itself
homeomorphic to $d$-dimensional Euclidean space, and establishes universal-cover, deck-monodromy,
Euclidean-dimension, and free-abelian fundamental-group invariants for topological spaces.

## Main declarations

- `Homeomorph.radialTwoZone`, `Homeomorph.radialThreeZone`: compactly supported two-zone radial
  scaling and three-zone annular compression self-homeomorphisms of a real normed space $E$.
- `TopologicalSpace.homeomorphEuclideanOfMonotoneOpenUnion`,
  `TopologicalSpace.nonempty_homeomorph_euclideanSpace_of_monotone_isOpen_iUnion`,
  `TopologicalSpace.nonempty_homeomorph_euclideanSpace_of_monotone_subspace_iUnion`: Morton Brown's
  monotone open-cell union theorem in ambient and subspace formulations.
- `TopologicalSpace.IsUniversalCoveringMap`, `TopologicalSpace.AdmitsContractibleUniversalCover`,
  `TopologicalSpace.AdmitsEuclideanUniversalCover`,
  `TopologicalSpace.HasFreeAbelianFundamentalGroup`: universal covering maps, contractible and
  $n$-dimensional Euclidean universal-cover predicates, and rank-$n$ free abelian fundamental
  groups.
- `TopologicalSpace.IsUniversalCoveringMap.surjective`,
  `TopologicalSpace.IsUniversalCoveringMap.isRegular`,
  `TopologicalSpace.IsUniversalCoveringMap.isQuotientCoveringMap`,
  `TopologicalSpace.IsUniversalCoveringMap.deckMulEquivFundamentalGroup`,
  `TopologicalSpace.IsUniversalCoveringMap.deckMulEquivFundamentalGroup_eq_fromPath`,
  `TopologicalSpace.IsUniversalCoveringMap.hasFreeAbelianFundamentalGroup_iff`,
  `TopologicalSpace.IsUniversalCoveringMap.exists_homeomorph_comp_eq`,
  `TopologicalSpace.AdmitsContractibleUniversalCover.pathConnectedSpace`,
  `TopologicalSpace.AdmitsContractibleUniversalCover.locallyPathConnectedSpace`,
  `TopologicalSpace.AdmitsEuclideanUniversalCover.pathConnectedSpace`,
  `TopologicalSpace.AdmitsEuclideanUniversalCover.locallyPathConnectedSpace`,
  `TopologicalSpace.HasFreeAbelianFundamentalGroup.pathConnectedSpace`,
  `TopologicalSpace.AdmitsEuclideanUniversalCover.eq_of_admitsEuclideanUniversalCover`,
  `Homeomorph.admitsContractibleUniversalCover_iff`,
  `Homeomorph.admitsEuclideanUniversalCover_iff`,
  `Homeomorph.hasFreeAbelianFundamentalGroup_iff`, `TopologicalSpace.eq_of_pi_int_addEquiv`,
  `TopologicalSpace.eq_of_multiplicative_pi_int_mulEquiv`,
  `TopologicalSpace.HasFreeAbelianFundamentalGroup.eq_of_hasFreeAbelianFundamentalGroup`:
  regularity, quotient-covering presentation, deck monodromy isomorphism, universal-cover
  uniqueness, base-space connectedness projections, homeomorphism invariance across universes,
  Brouwer dimension uniqueness, and free-abelian rank uniqueness, together with concrete
  `[Nontrivial]` positive and negative witnesses on `AddCircle (1 : ℝ)`,
  `EuclideanSpace ℝ (Fin d)`, `unitInterval`, and `Bool`.
-/

public section

universe u v

open Set Metric Topology

namespace Homeomorph

section RadialEngulfing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma image_radial_closedBall_eq {φ : ℝ ≃o ℝ} (hφ : φ 0 = 0) {r₁ r₂ : ℝ} (h : φ r₁ = r₂) :
    φ.radialHomeomorph hφ '' closedBall (0 : E) r₁ = closedBall (0 : E) r₂ := by
  have hsub {ψ : ℝ ≃o ℝ} (hψ : ψ 0 = 0) {s₁ s₂ : ℝ} (hs : ψ s₁ = s₂) :
      ψ.radialHomeomorph hψ '' closedBall (0 : E) s₁ ⊆ closedBall (0 : E) s₂ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff, OrderIso.norm_radialHomeomorph (E := E), ← hs]
    exact ψ.monotone (mem_closedBall_zero_iff.mp hx)
  refine Subset.antisymm (hsub hφ h) ?_
  rw [(φ.radialHomeomorph hφ).image_eq_preimage_symm, OrderIso.radialHomeomorph_symm]
  exact fun _ hy ↦ hsub _ (φ.symm_apply_eq.mpr h.symm) (mem_image_of_mem _ hy)

private lemma image_radial_ball_eq {φ : ℝ ≃o ℝ} (hφ : φ 0 = 0) {r₁ r₂ : ℝ} (h : φ r₁ = r₂) :
    φ.radialHomeomorph hφ '' ball (0 : E) r₁ = ball (0 : E) r₂ := by
  have hsub {ψ : ℝ ≃o ℝ} (hψ : ψ 0 = 0) {s₁ s₂ : ℝ} (hs : ψ s₁ = s₂) :
      ψ.radialHomeomorph hψ '' ball (0 : E) s₁ ⊆ ball (0 : E) s₂ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_ball_zero_iff, OrderIso.norm_radialHomeomorph (E := E), ← hs]
    exact ψ.strictMono (mem_ball_zero_iff.mp hx)
  refine Subset.antisymm (hsub hφ h) ?_
  rw [(φ.radialHomeomorph hφ).image_eq_preimage_symm, OrderIso.radialHomeomorph_symm]
  exact fun _ hy ↦ hsub _ (φ.symm_apply_eq.mpr h.symm) (mem_image_of_mem _ hy)

private noncomputable def twoZoneFun (r₁ r₂ R t : ℝ) : ℝ :=
  if t ≤ r₁ then (r₂ / r₁) * t else if t < R then r₂ + (R - r₂) / (R - r₁) * (t - r₁) else t

private lemma strictMono_twoZoneFun {r₁ r₂ R : ℝ} (hr₁ : 0 < r₁) (hr₁R : r₁ < R)
    (hr₂ : 0 < r₂) (hr₂R : r₂ < R) : StrictMono (twoZoneFun r₁ r₂ R) := by
  intro s t hst
  have hk₁ : 0 < r₂ / r₁ := div_pos hr₂ hr₁
  have hk₂ : 0 < (R - r₂) / (R - r₁) := div_pos (sub_pos.mpr hr₂R) (sub_pos.mpr hr₁R)
  have heq₁ : (r₂ / r₁) * r₁ = r₂ := div_mul_cancel₀ _ hr₁.ne'
  have heq₂ : (R - r₂) / (R - r₁) * (R - r₁) = R - r₂ :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hr₁R.ne')
  dsimp only [twoZoneFun]; split_ifs <;> nlinarith

private lemma twoZoneFun_leftInv {r₁ r₂ R : ℝ} (hr₁ : 0 < r₁) (hr₁R : r₁ < R)
    (hr₂ : 0 < r₂) (hr₂R : r₂ < R) (t : ℝ) :
    twoZoneFun r₂ r₁ R (twoZoneFun r₁ r₂ R t) = t := by
  have hk₁ : 0 < r₂ / r₁ := div_pos hr₂ hr₁
  have hk₂ : 0 < (R - r₂) / (R - r₁) := div_pos (sub_pos.mpr hr₂R) (sub_pos.mpr hr₁R)
  have heq₁ : (r₂ / r₁) * r₁ = r₂ := div_mul_cancel₀ _ hr₁.ne'
  have heq₂ : (R - r₂) / (R - r₁) * (R - r₁) = R - r₂ :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hr₁R.ne')
  have hinv₁ : (r₁ / r₂) * (r₂ / r₁) = 1 :=
    (div_mul_div_cancel₀ hr₂.ne').trans (div_self hr₁.ne')
  have hinv₂ : (R - r₁) / (R - r₂) * ((R - r₂) / (R - r₁)) = 1 :=
    (div_mul_div_cancel₀ (sub_ne_zero.mpr hr₂R.ne')).trans (div_self (sub_ne_zero.mpr hr₁R.ne'))
  dsimp only [twoZoneFun]; split_ifs <;> nlinarith

private noncomputable def twoZoneOrderIso {r₁ r₂ R : ℝ} (hr₁ : 0 < r₁) (hr₁R : r₁ < R)
    (hr₂ : 0 < r₂) (hr₂R : r₂ < R) : ℝ ≃o ℝ where
  toFun := twoZoneFun r₁ r₂ R
  invFun := twoZoneFun r₂ r₁ R
  left_inv := twoZoneFun_leftInv hr₁ hr₁R hr₂ hr₂R
  right_inv := twoZoneFun_leftInv hr₂ hr₂R hr₁ hr₁R
  map_rel_iff' := (strictMono_twoZoneFun hr₁ hr₁R hr₂ hr₂R).le_iff_le

private lemma twoZoneOrderIso_zero {r₁ r₂ R : ℝ} (hr₁ : 0 < r₁) (hr₁R : r₁ < R)
    (hr₂ : 0 < r₂) (hr₂R : r₂ < R) : twoZoneOrderIso hr₁ hr₁R hr₂ hr₂R 0 = 0 := by
  change twoZoneFun r₁ r₂ R 0 = 0; simp [twoZoneFun, hr₁.le]

/-- Compactly supported two-zone piecewise-radial scaling homeomorphism of a real normed space $E$
for radii $0 < r_1 < R$ and $0 < r_2 < R$: it scales $\overline{B}(0, r_1)$ linearly by
$r_2 / r_1$, interpolates radially on the annulus $r_1 < \|x\| < R$, and equals the identity for
$\|x\| \ge R$. -/
noncomputable def radialTwoZone {r₁ r₂ R : ℝ} (hr₁ : 0 < r₁) (hr₁R : r₁ < R)
    (hr₂ : 0 < r₂) (hr₂R : r₂ < R) : E ≃ₜ E :=
  (twoZoneOrderIso hr₁ hr₁R hr₂ hr₂R).radialHomeomorph (twoZoneOrderIso_zero hr₁ hr₁R hr₂ hr₂R)

/-- The inverse of `Homeomorph.radialTwoZone` swaps the inner radii $r_1$ and $r_2$. -/
theorem radialTwoZone_symm {r₁ r₂ R : ℝ} (hr₁ : 0 < r₁) (hr₁R : r₁ < R)
    (hr₂ : 0 < r₂) (hr₂R : r₂ < R) :
    (radialTwoZone (E := E) hr₁ hr₁R hr₂ hr₂R).symm = radialTwoZone hr₂ hr₂R hr₁ hr₁R := by
  ext x
  rw [radialTwoZone, OrderIso.radialHomeomorph_symm, OrderIso.radialHomeomorph_apply,
    radialTwoZone, OrderIso.radialHomeomorph_apply]
  rfl

/-- Explicit three-branch formula for `Homeomorph.radialTwoZone` on $E$. -/
theorem radialTwoZone_def {r₁ r₂ R : ℝ} (hr₁ : 0 < r₁) (hr₁R : r₁ < R)
    (hr₂ : 0 < r₂) (hr₂R : r₂ < R) (x : E) :
    radialTwoZone hr₁ hr₁R hr₂ hr₂R x =
      if ‖x‖ ≤ r₁ then (r₂ / r₁) • x
      else if ‖x‖ < R then ((r₂ + (R - r₂) / (R - r₁) * (‖x‖ - r₁)) / ‖x‖) • x
      else x := by
  rw [radialTwoZone, OrderIso.radialHomeomorph_apply]
  change ((twoZoneFun r₁ r₂ R ‖x‖) / ‖x‖) • x = _
  dsimp only [twoZoneFun]
  split_ifs with h1 h2
  · rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · rw [mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hx0)]
  · rfl
  · rw [div_self (by linarith : ‖x‖ ≠ 0), one_smul]

/-- On the inner closed ball $\|x\| \le r_1$, `Homeomorph.radialTwoZone` scales linearly by
$r_2 / r_1$. -/
theorem radialTwoZone_of_norm_le {r₁ r₂ R : ℝ} (hr₁ : 0 < r₁) (hr₁R : r₁ < R)
    (hr₂ : 0 < r₂) (hr₂R : r₂ < R) {x : E} (hx : ‖x‖ ≤ r₁) :
    radialTwoZone hr₁ hr₁R hr₂ hr₂R x = (r₂ / r₁) • x := by
  rw [radialTwoZone_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- On the open annulus $r_1 < \|x\| < R$, `Homeomorph.radialTwoZone` applies affine radial
interpolation between $r_2$ and $R$. -/
theorem radialTwoZone_of_lt_of_lt {r₁ r₂ R : ℝ} (hr₁ : 0 < r₁) (hr₁R : r₁ < R)
    (hr₂ : 0 < r₂) (hr₂R : r₂ < R) {x : E} (hx₁ : r₁ < ‖x‖) (hxR : ‖x‖ < R) :
    radialTwoZone hr₁ hr₁R hr₂ hr₂R x =
      ((r₂ + (R - r₂) / (R - r₁) * (‖x‖ - r₁)) / ‖x‖) • x := by
  rw [radialTwoZone_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx₁),
    ite_eq_left_iff.mpr fun h ↦ absurd hxR h]

/-- Outside the open ball $B(0, R)$ (i.e. for $R \le \|x\|$), `Homeomorph.radialTwoZone` is the
identity. -/
theorem radialTwoZone_of_le_norm {r₁ r₂ R : ℝ} (hr₁ : 0 < r₁) (hr₁R : r₁ < R)
    (hr₂ : 0 < r₂) (hr₂R : r₂ < R) {x : E} (hx : R ≤ ‖x‖) :
    radialTwoZone hr₁ hr₁R hr₂ hr₂R x = x := by
  rw [radialTwoZone_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (hr₁R.trans_le hx)),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]

/-- `Homeomorph.radialTwoZone` fixes the origin `0`. -/
@[simp, grind =]
theorem radialTwoZone_zero {r₁ r₂ R : ℝ} (hr₁ : 0 < r₁) (hr₁R : r₁ < R)
    (hr₂ : 0 < r₂) (hr₂R : r₂ < R) : radialTwoZone hr₁ hr₁R hr₂ hr₂R (0 : E) = 0 := by
  rw [radialTwoZone_of_norm_le hr₁ hr₁R hr₂ hr₂R (by simp [hr₁.le]), smul_zero]

/-- `Homeomorph.radialTwoZone` maps $\overline{B}(0, r_1)$ onto $\overline{B}(0, r_2)$. -/
theorem image_radialTwoZone_closedBall {r₁ r₂ R : ℝ} (hr₁ : 0 < r₁) (hr₁R : r₁ < R)
    (hr₂ : 0 < r₂) (hr₂R : r₂ < R) :
    radialTwoZone hr₁ hr₁R hr₂ hr₂R '' closedBall (0 : E) r₁ = closedBall (0 : E) r₂ :=
  image_radial_closedBall_eq _ (by
    change twoZoneFun r₁ r₂ R r₁ = r₂; simp [twoZoneFun, div_mul_cancel₀ _ hr₁.ne'])

/-- `Homeomorph.radialTwoZone` maps $B(0, r_1)$ onto $B(0, r_2)$. -/
theorem image_radialTwoZone_ball {r₁ r₂ R : ℝ} (hr₁ : 0 < r₁) (hr₁R : r₁ < R)
    (hr₂ : 0 < r₂) (hr₂R : r₂ < R) :
    radialTwoZone hr₁ hr₁R hr₂ hr₂R '' ball (0 : E) r₁ = ball (0 : E) r₂ :=
  image_radial_ball_eq _ (by
    change twoZoneFun r₁ r₂ R r₁ = r₂; simp [twoZoneFun, div_mul_cancel₀ _ hr₁.ne'])

private noncomputable def threeZoneFun (a b₁ b₂ R t : ℝ) : ℝ :=
  if t ≤ a then t
  else if t ≤ b₁ then a + (b₂ - a) / (b₁ - a) * (t - a)
  else if t < R then b₂ + (R - b₂) / (R - b₁) * (t - b₁)
  else t

private lemma strictMono_threeZoneFun {a b₁ b₂ R : ℝ} (hab₁ : a < b₁) (hb₁R : b₁ < R)
    (hab₂ : a < b₂) (hb₂R : b₂ < R) : StrictMono (threeZoneFun a b₁ b₂ R) := by
  intro s t hst
  have hk₁ : 0 < (b₂ - a) / (b₁ - a) := div_pos (sub_pos.mpr hab₂) (sub_pos.mpr hab₁)
  have hk₂ : 0 < (R - b₂) / (R - b₁) := div_pos (sub_pos.mpr hb₂R) (sub_pos.mpr hb₁R)
  have heq₁ : (b₂ - a) / (b₁ - a) * (b₁ - a) = b₂ - a :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hab₁.ne')
  have heq₂ : (R - b₂) / (R - b₁) * (R - b₁) = R - b₂ :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hb₁R.ne')
  dsimp only [threeZoneFun]; split_ifs <;> nlinarith

private lemma threeZoneFun_leftInv {a b₁ b₂ R : ℝ} (hab₁ : a < b₁) (hb₁R : b₁ < R)
    (hab₂ : a < b₂) (hb₂R : b₂ < R) (t : ℝ) :
    threeZoneFun a b₂ b₁ R (threeZoneFun a b₁ b₂ R t) = t := by
  have hk₁ : 0 < (b₂ - a) / (b₁ - a) := div_pos (sub_pos.mpr hab₂) (sub_pos.mpr hab₁)
  have hk₂ : 0 < (R - b₂) / (R - b₁) := div_pos (sub_pos.mpr hb₂R) (sub_pos.mpr hb₁R)
  have heq₁ : (b₂ - a) / (b₁ - a) * (b₁ - a) = b₂ - a :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hab₁.ne')
  have heq₂ : (R - b₂) / (R - b₁) * (R - b₁) = R - b₂ :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hb₁R.ne')
  have hinv₁ : (b₁ - a) / (b₂ - a) * ((b₂ - a) / (b₁ - a)) = 1 :=
    (div_mul_div_cancel₀ (sub_ne_zero.mpr hab₂.ne')).trans (div_self (sub_ne_zero.mpr hab₁.ne'))
  have hinv₂ : (R - b₁) / (R - b₂) * ((R - b₂) / (R - b₁)) = 1 :=
    (div_mul_div_cancel₀ (sub_ne_zero.mpr hb₂R.ne')).trans (div_self (sub_ne_zero.mpr hb₁R.ne'))
  dsimp only [threeZoneFun]; split_ifs <;> nlinarith

private noncomputable def threeZoneOrderIso {a b₁ b₂ R : ℝ} (hab₁ : a < b₁) (hb₁R : b₁ < R)
    (hab₂ : a < b₂) (hb₂R : b₂ < R) : ℝ ≃o ℝ where
  toFun := threeZoneFun a b₁ b₂ R
  invFun := threeZoneFun a b₂ b₁ R
  left_inv := threeZoneFun_leftInv hab₁ hb₁R hab₂ hb₂R
  right_inv := threeZoneFun_leftInv hab₂ hb₂R hab₁ hb₁R
  map_rel_iff' := (strictMono_threeZoneFun hab₁ hb₁R hab₂ hb₂R).le_iff_le

private lemma threeZoneOrderIso_zero {a b₁ b₂ R : ℝ} (ha : 0 < a) (hab₁ : a < b₁)
    (hb₁R : b₁ < R) (hab₂ : a < b₂) (hb₂R : b₂ < R) :
    threeZoneOrderIso hab₁ hb₁R hab₂ hb₂R 0 = 0 := by
  change threeZoneFun a b₁ b₂ R 0 = 0; simp [threeZoneFun, ha.le]

/-- Compactly supported three-zone annular compression homeomorphism of a real normed space $E$ for
radii $0 < a < b_1 < R$ and $0 < a < b_2 < R$: it fixes $\overline{B}(0, a)$ and $E \setminus
B(0, R)$ pointwise while mapping $\overline{B}(0, b_1)$ onto $\overline{B}(0, b_2)$ and $B(0, b_1)$
onto $B(0, b_2)$. -/
noncomputable def radialThreeZone {a b₁ b₂ R : ℝ} (ha : 0 < a) (hab₁ : a < b₁)
    (hb₁R : b₁ < R) (hab₂ : a < b₂) (hb₂R : b₂ < R) : E ≃ₜ E :=
  (threeZoneOrderIso hab₁ hb₁R hab₂ hb₂R).radialHomeomorph
    (threeZoneOrderIso_zero ha hab₁ hb₁R hab₂ hb₂R)

/-- Explicit piecewise radial formula for `Homeomorph.radialThreeZone` on $E$. -/
theorem radialThreeZone_def {a b₁ b₂ R : ℝ} (ha : 0 < a) (hab₁ : a < b₁)
    (hb₁R : b₁ < R) (hab₂ : a < b₂) (hb₂R : b₂ < R) (x : E) :
    radialThreeZone ha hab₁ hb₁R hab₂ hb₂R x =
      if ‖x‖ ≤ a then x
      else if ‖x‖ ≤ b₁ then ((a + (b₂ - a) / (b₁ - a) * (‖x‖ - a)) / ‖x‖) • x
      else if ‖x‖ < R then ((b₂ + (R - b₂) / (R - b₁) * (‖x‖ - b₁)) / ‖x‖) • x
      else x := by
  rw [radialThreeZone, OrderIso.radialHomeomorph_apply]
  change ((threeZoneFun a b₁ b₂ R ‖x‖) / ‖x‖) • x = _
  dsimp only [threeZoneFun]
  split_ifs with h1 h2 h3
  · rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · rw [div_self (norm_ne_zero_iff.mpr hx0), one_smul]
  · rfl
  · rfl
  · rw [div_self (by linarith : ‖x‖ ≠ 0), one_smul]

/-- The inverse of `Homeomorph.radialThreeZone` swaps the intermediate radii $b_1$ and $b_2$. -/
theorem radialThreeZone_symm {a b₁ b₂ R : ℝ} (ha : 0 < a) (hab₁ : a < b₁)
    (hb₁R : b₁ < R) (hab₂ : a < b₂) (hb₂R : b₂ < R) :
    (radialThreeZone (E := E) ha hab₁ hb₁R hab₂ hb₂R).symm =
      radialThreeZone ha hab₂ hb₂R hab₁ hb₁R := by
  ext x
  rw [radialThreeZone, OrderIso.radialHomeomorph_symm, OrderIso.radialHomeomorph_apply,
    radialThreeZone, OrderIso.radialHomeomorph_apply]
  rfl

/-- On the inner core $\|x\| \le a$, `Homeomorph.radialThreeZone` fixes every point. -/
theorem radialThreeZone_of_norm_le {a b₁ b₂ R : ℝ} (ha : 0 < a) (hab₁ : a < b₁)
    (hb₁R : b₁ < R) (hab₂ : a < b₂) (hb₂R : b₂ < R) {x : E} (hx : ‖x‖ ≤ a) :
    radialThreeZone ha hab₁ hb₁R hab₂ hb₂R x = x := by
  rw [radialThreeZone_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Outside $B(0, R)$ (i.e. for $R \le \|x\|$), `Homeomorph.radialThreeZone` fixes every point. -/
theorem radialThreeZone_of_le_norm {a b₁ b₂ R : ℝ} (ha : 0 < a) (hab₁ : a < b₁)
    (hb₁R : b₁ < R) (hab₂ : a < b₂) (hb₂R : b₂ < R) {x : E} (hx : R ≤ ‖x‖) :
    radialThreeZone ha hab₁ hb₁R hab₂ hb₂R x = x := by
  have hb₁x : b₁ < ‖x‖ := hb₁R.trans_le hx
  rw [radialThreeZone_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (hab₁.trans hb₁x)),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hb₁x),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]

/-- `Homeomorph.radialThreeZone` fixes the origin `0`. -/
@[simp, grind =]
theorem radialThreeZone_zero {a b₁ b₂ R : ℝ} (ha : 0 < a) (hab₁ : a < b₁)
    (hb₁R : b₁ < R) (hab₂ : a < b₂) (hb₂R : b₂ < R) :
    radialThreeZone ha hab₁ hb₁R hab₂ hb₂R (0 : E) = 0 :=
  radialThreeZone_of_norm_le ha hab₁ hb₁R hab₂ hb₂R (by simp [ha.le])

/-- `Homeomorph.radialThreeZone` maps $\overline{B}(0, b_1)$ onto $\overline{B}(0, b_2)$. -/
theorem image_radialThreeZone_closedBall {a b₁ b₂ R : ℝ} (ha : 0 < a) (hab₁ : a < b₁)
    (hb₁R : b₁ < R) (hab₂ : a < b₂) (hb₂R : b₂ < R) :
    radialThreeZone ha hab₁ hb₁R hab₂ hb₂R '' closedBall (0 : E) b₁ = closedBall (0 : E) b₂ :=
  image_radial_closedBall_eq _ (by
    change threeZoneFun a b₁ b₂ R b₁ = b₂
    simp [threeZoneFun, not_le.mpr hab₁, div_mul_cancel₀ _ (sub_ne_zero.mpr hab₁.ne')])

/-- `Homeomorph.radialThreeZone` maps $B(0, b_1)$ onto $B(0, b_2)$. -/
theorem image_radialThreeZone_ball {a b₁ b₂ R : ℝ} (ha : 0 < a) (hab₁ : a < b₁)
    (hb₁R : b₁ < R) (hab₂ : a < b₂) (hb₂R : b₂ < R) :
    radialThreeZone ha hab₁ hb₁R hab₂ hb₂R '' ball (0 : E) b₁ = ball (0 : E) b₂ :=
  image_radial_ball_eq _ (by
    change threeZoneFun a b₁ b₂ R b₁ = b₂
    simp [threeZoneFun, not_le.mpr hab₁, div_mul_cancel₀ _ (sub_ne_zero.mpr hab₁.ne')])

end RadialEngulfing

end Homeomorph

namespace TopologicalSpace

section MortonBrown

private lemma mortonBrown_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {W : Type*} [TopologicalSpace W] (eW : W ≃ₜ E) {g : E → W} (hg : IsOpenEmbedding g)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {K : Set W} (hK : IsCompact K) :
    ∃ g' : E → W, IsOpenEmbedding g' ∧
      (∀ x ∈ closedBall (0 : E) r₀, g' x = g x) ∧ K ⊆ g' '' ball (0 : E) (r₀ + 1) := by
  have : T2Space W := eW.symm.t2Space
  let e₀ : W ≃ₜ E := eW.trans (Homeomorph.subRight (eW (g 0)))
  have he₀_zero : e₀ (g 0) = 0 := sub_self _
  have hopen₁ : IsOpen (e₀ '' (g '' ball (0 : E) (r₀ / 2))) :=
    e₀.isOpenMap _ (hg.isOpenMap _ isOpen_ball)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp hopen₁ 0
    ⟨g 0, ⟨0, mem_ball_self (half_pos hr₀), rfl⟩, he₀_zero⟩
  set δ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hδ_sub : e₀.symm '' closedBall (0 : E) δ ⊆ g '' ball (0 : E) (r₀ / 2) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hδ₀_sub (closedBall_subset_ball (half_lt_self hδ₀_pos) hz)
    rwa [← hwz, e₀.symm_apply_apply]
  have hopen₂ : IsOpen (g ⁻¹' (e₀ ⁻¹' ball (0 : E) (δ / 2))) :=
    (isOpen_ball.preimage e₀.continuous).preimage hg.continuous
  obtain ⟨η₀, hη₀_pos, hη₀_sub⟩ := Metric.isOpen_iff.mp hopen₂ 0
    (by simp [he₀_zero, half_pos hδ_pos])
  set η := min (η₀ / 2) (r₀ / 2)
  have hη_pos : 0 < η := lt_min (half_pos hη₀_pos) (half_pos hr₀)
  have hη_lt_r₀ : η < r₀ := (min_le_right _ _).trans_lt (half_lt_self hr₀)
  have hη_sub : g '' closedBall (0 : E) η ⊆ e₀ ⁻¹' ball (0 : E) (δ / 2) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hη₀_sub (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hη₀_pos)) hx)
  have hr₀1 : r₀ < r₀ + 1 := lt_add_one r₀
  have hη1 : η < r₀ + 1 := hη_lt_r₀.trans hr₀1
  let α : E ≃ₜ E := Homeomorph.radialTwoZone hr₀ hr₀1 hη_pos hη1
  have hC_closed : IsClosed (g '' closedBall (0 : E) (r₀ + 1)) :=
    ((isCompact_closedBall 0 (r₀ + 1)).image hg.continuous).isClosed
  obtain ⟨αW, hαW_g, -⟩ := hg.exists_homeomorph_extend α hC_closed
    (image_subset_range _ _) fun z hz ↦
      Homeomorph.radialTwoZone_of_le_norm hr₀ hr₀1 hη_pos hη1
        (not_lt.mp fun hlt ↦ hz ⟨z, ball_subset_closedBall (mem_ball_zero_iff.mpr hlt), rfl⟩)
  obtain ⟨M₁, hδM₁, hKM₁⟩ :=
    ((hK.image αW.continuous).image e₀.continuous).isBounded.subset_ball_lt δ (0 : E)
  have hhalf_δ_M₁ : δ / 2 < M₁ := (half_lt_self hδ_pos).trans hδM₁
  have hM₁_lt : M₁ < M₁ + 1 := lt_add_one M₁
  have hδ_lt_R₁ : δ < M₁ + 1 := hδM₁.trans hM₁_lt
  let β : E ≃ₜ E := Homeomorph.radialThreeZone (half_pos hδ_pos) hhalf_δ_M₁ hM₁_lt
    (half_lt_self hδ_pos) hδ_lt_R₁
  let βW : W ≃ₜ W := e₀.trans (β.trans e₀.symm)
  let Θ : W ≃ₜ W := αW.trans (βW.trans αW.symm)
  refine ⟨Θ.symm ∘ g, Θ.symm.isOpenEmbedding.comp hg, fun x hx ↦ ?_, fun w hw ↦ ?_⟩
  · rw [Function.comp_apply, Homeomorph.symm_apply_eq]
    change g x = αW.symm (e₀.symm (β (e₀ (αW (g x)))))
    rw [hαW_g]
    have hαx : α x ∈ closedBall (0 : E) η := by
      rw [← Homeomorph.image_radialTwoZone_closedBall hr₀ hr₀1 hη_pos hη1]
      exact mem_image_of_mem _ hx
    have he₀_lt : ‖e₀ (g (α x))‖ ≤ δ / 2 :=
      (mem_ball_zero_iff.mp (hη_sub (mem_image_of_mem g hαx))).le
    rw [Homeomorph.radialThreeZone_of_norm_le (half_pos hδ_pos) hhalf_δ_M₁ hM₁_lt
      (half_lt_self hδ_pos) hδ_lt_R₁ he₀_lt, e₀.symm_apply_apply, ← hαW_g, αW.symm_apply_apply]
  · have hβ_mem : β (e₀ (αW w)) ∈ ball (0 : E) δ := by
      rw [← Homeomorph.image_radialThreeZone_ball (half_pos hδ_pos) hhalf_δ_M₁ hM₁_lt
        (half_lt_self hδ_pos) hδ_lt_R₁]
      exact mem_image_of_mem β (hKM₁ (mem_image_of_mem e₀ (mem_image_of_mem αW hw)))
    have hβW_mem : βW (αW w) ∈ g '' ball (0 : E) (r₀ / 2) :=
      hδ_sub (mem_image_of_mem e₀.symm (ball_subset_closedBall hβ_mem))
    obtain ⟨u, hu, hu_eq⟩ := hβW_mem
    have hαsymm_u : α.symm u ∈ ball (0 : E) (r₀ + 1) := by
      by_contra hnot
      have hge : r₀ + 1 ≤ ‖α.symm u‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hnot)
      have hfix : α (α.symm u) = α.symm u :=
        Homeomorph.radialTwoZone_of_le_norm hr₀ hr₀1 hη_pos hη1 hge
      rw [α.apply_symm_apply] at hfix
      have hu_lt : ‖u‖ < r₀ / 2 := mem_ball_zero_iff.mp hu
      rw [← hfix] at hge; linarith
    refine ⟨α.symm u, hαsymm_u, ?_⟩
    rw [Function.comp_apply, Homeomorph.symm_apply_eq]
    change g (α.symm u) = αW.symm (βW (αW w))
    rw [← hu_eq]
    exact αW.eq_symm_apply.mpr ((hαW_g (α.symm u)).trans (congrArg g (α.apply_symm_apply u)))

/-- **Morton Brown's monotone open-cell union homeomorphism**: any topological space $S$ covered by
a monotone nondecreasing sequence $U_0 \subseteq U_1 \subseteq \cdots$ of open subsets each
homeomorphic to `EuclideanSpace ℝ (Fin d)` is homeomorphic to `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def homeomorphEuclideanOfMonotoneOpenUnion {S : Type*} [TopologicalSpace S]
    {d : ℕ} {U : ℕ → Set S} (hmono : Monotone U) (hopen : ∀ k, IsOpen (U k))
    (hcov : (⋃ k, U k) = Set.univ)
    (hcell : ∀ k, Nonempty (↥(U k) ≃ₜ EuclideanSpace ℝ (Fin d))) :
    S ≃ₜ EuclideanSpace ℝ (Fin d) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let h : ∀ k, ↥(U k) ≃ₜ E := fun k ↦ (hcell k).some
  let C : ℕ → Set S := fun n ↦
    ⋃ j ∈ Finset.range (n + 1), Subtype.val '' ((h j).symm '' closedBall (0 : E) (n : ℝ))
  have hC_sub (n : ℕ) : C n ⊆ U n := by
    refine iUnion₂_subset fun j hj ↦ ?_
    rintro _ ⟨u, -, rfl⟩
    exact hmono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) u.property
  have hC_compact (n : ℕ) : IsCompact (C n) :=
    (Finset.finite_toSet _).isCompact_biUnion fun j _ ↦
      ((isCompact_closedBall 0 (n : ℝ)).image (h j).symm.continuous).image continuous_subtypeVal
  have hC_cov (s : S) : ∃ n, s ∈ C n := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov ▸ mem_univ s : s ∈ ⋃ k, U k)
    let x : E := h j ⟨s, hj⟩
    let n : ℕ := max j ⌈‖x‖⌉₊
    refine ⟨n, mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _)),
      ⟨s, hj⟩, ⟨x, ?_, (h j).symm_apply_apply ⟨s, hj⟩⟩, rfl⟩⟩
    rw [mem_closedBall_zero_iff]
    exact (Nat.le_ceil ‖x‖).trans (by exact_mod_cast le_max_right j ⌈‖x‖⌉₊)
  let EmbStep (n : ℕ) := {g : E → ↥(U n) // IsOpenEmbedding g}
  have hstep_lift (n : ℕ) (gn : EmbStep n) :
      ∃ gn1 : EmbStep (n + 1),
        (∀ x ∈ closedBall (0 : E) ((n : ℝ) + 1), (gn1.val x : S) = (gn.val x : S)) ∧
        C n ⊆ Subtype.val '' (gn1.val '' ball (0 : E) ((n : ℝ) + 2)) := by
    let incl : ↥(U n) → ↥(U (n + 1)) := Set.inclusion (hmono (Nat.le_succ n))
    have hincl : IsOpenEmbedding incl := by
      refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuous_inclusion _) (Set.inclusion_injective _) fun V hV ↦ ?_
      have heq : incl '' V = Subtype.val ⁻¹' (Subtype.val '' V : Set S) := by
        ext w; simp only [mem_image, mem_preimage]
        exact ⟨fun ⟨v, hv, hvw⟩ ↦ ⟨v, hv, congrArg Subtype.val hvw⟩,
          fun ⟨v, hv, hvw⟩ ↦ ⟨v, hv, Subtype.ext hvw⟩⟩
      rw [heq]; exact ((hopen n).isOpenMap_subtypeVal V hV).preimage continuous_subtypeVal
    let Ksub : Set ↥(U (n + 1)) := Subtype.val ⁻¹' C n
    have hC_sub_n1 : C n ⊆ U (n + 1) := (hC_sub n).trans (hmono (Nat.le_succ n))
    have hKsub_img : Subtype.val '' Ksub = C n := Subtype.coe_image_of_subset hC_sub_n1
    have hKsub_compact : IsCompact Ksub := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, hKsub_img]
      exact hC_compact n
    obtain ⟨g', hg'_open, hg'_agree, hg'_cov⟩ :=
      mortonBrown_step (h (n + 1)) (hincl.comp gn.property) (by positivity : (0 : ℝ) < (n : ℝ) + 1)
        hKsub_compact
    refine ⟨⟨g', hg'_open⟩, fun x hx ↦ congrArg Subtype.val (hg'_agree x hx), fun s hs ↦ ?_⟩
    obtain ⟨x, hx, hgx⟩ := hg'_cov (show (⟨s, hC_sub_n1 hs⟩ : ↥(U (n + 1))) ∈ Ksub from hs)
    exact ⟨g' x, mem_image_of_mem g' (by convert hx using 2; ring), congrArg Subtype.val hgx⟩
  let seq : ∀ n, EmbStep n := fun n ↦
    Nat.rec ⟨(h 0).symm, (h 0).symm.isOpenEmbedding⟩ (fun k gk ↦ (hstep_lift k gk).choose) n
  let gS : ℕ → E → S := fun n x ↦ ((seq n).val x).val
  have hgS_open (n : ℕ) : IsOpenEmbedding (gS n) :=
    (hopen n).isOpenEmbedding_subtypeVal.comp (seq n).property
  have hgS_step (n : ℕ) {x : E} (hx : x ∈ closedBall (0 : E) ((n : ℝ) + 1)) :
      gS (n + 1) x = gS n x := (hstep_lift n (seq n)).choose_spec.1 x hx
  have hgS_cov (n : ℕ) : C n ⊆ gS (n + 1) '' ball (0 : E) ((n : ℝ) + 2) := by
    rw [show gS (n + 1) '' ball (0 : E) ((n : ℝ) + 2) =
      Subtype.val '' ((seq (n + 1)).val '' ball (0 : E) ((n : ℝ) +
        2)) from (image_image _ _ _).symm]
    exact (hstep_lift n (seq n)).choose_spec.2
  have hgS_le {n m : ℕ} (hnm : n ≤ m) {x : E} (hx : ‖x‖ ≤ (n : ℝ) + 1) : gS m x = gS n x := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ k hnk ih =>
      have hnkR : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hnk
      rw [hgS_step k (mem_closedBall_zero_iff.mpr (by linarith)), ih]
  let G : E → S := fun x ↦ gS (⌊‖x‖⌋₊ + 1) x
  have hG_eq (n : ℕ) {x : E} (hx : x ∈ ball (0 : E) ((n : ℝ) + 1)) : G x = gS n x := by
    have hlt : ‖x‖ < (n : ℝ) + 1 := mem_ball_zero_iff.mp hx
    rcases le_or_gt n (⌊‖x‖⌋₊ + 1) with hle | hgt
    · exact hgS_le hle hlt.le
    · exact (hgS_le hgt.le (by push_cast; linarith [Nat.lt_floor_add_one ‖x‖])).symm
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun x ↦
    ((hgS_open ⌊‖x‖⌋₊).continuous.continuousAt).congr
      (Filter.eventually_of_mem
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (Nat.lt_floor_add_one ‖x‖)))
        fun y hy ↦ (hG_eq ⌊‖x‖⌋₊ hy).symm)
  have hG_open : IsOpenMap G := fun V hV ↦ by
    have hcovV : G '' V = ⋃ n : ℕ, gS n '' (V ∩ ball (0 : E) ((n : ℝ) + 1)) := by
      ext s; simp only [mem_image, mem_iUnion, mem_inter_iff]
      exact ⟨fun ⟨x, hxV, hGx⟩ ↦ ⟨⌊‖x‖⌋₊, x,
        ⟨hxV, mem_ball_zero_iff.mpr (Nat.lt_floor_add_one ‖x‖)⟩,
        (hG_eq _ (mem_ball_zero_iff.mpr (Nat.lt_floor_add_one ‖x‖))).symm.trans hGx⟩,
        fun ⟨n, x, ⟨hxV, hxB⟩, hgx⟩ ↦ ⟨x, hxV, (hG_eq n hxB).trans hgx⟩⟩
    rw [hcovV]; exact isOpen_iUnion fun n ↦ (hgS_open n).isOpenMap _ (hV.inter isOpen_ball)
  have hG_inj : Function.Injective G := fun x y hxy ↦ by
    let n := max ⌊‖x‖⌋₊ ⌊‖y‖⌋₊
    have hxB : x ∈ ball (0 : E) ((n : ℝ) + 1) := mem_ball_zero_iff.mpr
      ((Nat.lt_floor_add_one ‖x‖).trans_le (by gcongr; exact_mod_cast le_max_left _ _))
    have hyB : y ∈ ball (0 : E) ((n : ℝ) + 1) := mem_ball_zero_iff.mpr
      ((Nat.lt_floor_add_one ‖y‖).trans_le (by gcongr; exact_mod_cast le_max_right _ _))
    rw [hG_eq n hxB, hG_eq n hyB] at hxy
    exact (hgS_open n).injective hxy
  have hG_surj : Function.Surjective G := fun s ↦ by
    obtain ⟨n, hs⟩ := hC_cov s
    obtain ⟨x, hxB, hgx⟩ := hgS_cov n hs
    have hxB' : x ∈ ball (0 : E) (((n + 1 : ℕ) : ℝ) + 1) := by convert hxB using 2; push_cast; ring
    exact ⟨x, (hG_eq (n + 1) hxB').trans hgx⟩
  let eG : E ≃ S := Equiv.ofBijective G ⟨hG_inj, hG_surj⟩
  refine { toEquiv := eG.symm, continuous_toFun := ?_, continuous_invFun := hG_cont }
  rw [continuous_def]; intro V hV
  change IsOpen (eG.symm ⁻¹' V)
  rw [← eG.image_eq_preimage_symm]; exact hG_open V hV

/-- **Morton Brown's monotone open-cell union theorem**: if a topological space $S$ is the union of
a monotone sequence $U_0 \subseteq U_1 \subseteq \cdots$ of open subsets each homeomorphic to
`EuclideanSpace ℝ (Fin d)`, then `Nonempty (S ≃ₜ EuclideanSpace ℝ (Fin d))`. -/
theorem nonempty_homeomorph_euclideanSpace_of_monotone_isOpen_iUnion
    {S : Type*} [TopologicalSpace S] {d : ℕ} {U : ℕ → Set S}
    (hmono : Monotone U) (hopen : ∀ k, IsOpen (U k)) (hcov : (⋃ k, U k) = Set.univ)
    (hcell : ∀ k, Nonempty (↥(U k) ≃ₜ EuclideanSpace ℝ (Fin d))) :
    Nonempty (S ≃ₜ EuclideanSpace ℝ (Fin d)) :=
  ⟨homeomorphEuclideanOfMonotoneOpenUnion hmono hopen hcov hcell⟩

/-- **Subspace formulation of Morton Brown's monotone open-cell union theorem**: if a subset
$A \subseteq X$ of a topological space $X$ is the union $A = \bigcup_{k \in \mathbb{N}} V_k$ of a
monotone sequence of subsets $V_k$ that are open in $A$ and each homeomorphic to
`EuclideanSpace ℝ (Fin d)`, then $A$ is homeomorphic to `EuclideanSpace ℝ (Fin d)`. -/
theorem nonempty_homeomorph_euclideanSpace_of_monotone_subspace_iUnion
    {X : Type*} [TopologicalSpace X] {A : Set X} {d : ℕ} {V : ℕ → Set X}
    (hmono : Monotone V) (hcov : (⋃ k, V k) = A)
    (hopen : ∀ k, IsOpen ((Subtype.val : ↥A → X) ⁻¹' V k))
    (hcell : ∀ k, Nonempty (↥(V k) ≃ₜ EuclideanSpace ℝ (Fin d))) :
    Nonempty (↥A ≃ₜ EuclideanSpace ℝ (Fin d)) := by
  let U : ℕ → Set ↥A := fun k ↦ (Subtype.val : ↥A → X) ⁻¹' V k
  have hU_mono : Monotone U := fun _ _ hij ↦ preimage_mono (hmono hij)
  have hU_cov : (⋃ k, U k) = Set.univ := by
    ext ⟨x, hx⟩; simp only [U, mem_iUnion, mem_preimage, mem_univ, iff_true]
    exact mem_iUnion.mp (hcov.symm ▸ hx)
  have hV_sub (k : ℕ) : V k ⊆ A := hcov ▸ subset_iUnion V k
  have hU_cell (k : ℕ) : Nonempty (↥(U k) ≃ₜ EuclideanSpace ℝ (Fin d)) :=
    ⟨(Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
      fun x hx ↦ ⟨⟨x, hV_sub k hx⟩, rfl⟩).trans (hcell k).some⟩
  exact nonempty_homeomorph_euclideanSpace_of_monotone_isOpen_iUnion hU_mono hopen hU_cov hU_cell

end MortonBrown

section UniversalCoverInvariants

/-- A map $P : E \to M$ between topological spaces is a **universal covering map** if $P$ is a
covering map, $E$ is simply connected and locally path-connected, and $M$ is path-connected. -/
@[expose] def IsUniversalCoveringMap {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
    (P : E → M) : Prop :=
  IsCoveringMap P ∧ SimplyConnectedSpace E ∧ LocallyPathConnectedSpace E ∧ PathConnectedSpace M

/-- Definitional unfolding of `TopologicalSpace.IsUniversalCoveringMap`. -/
lemma isUniversalCoveringMap_def {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
    (P : E → M) :
    IsUniversalCoveringMap P =
      (IsCoveringMap P ∧ SimplyConnectedSpace E ∧
        LocallyPathConnectedSpace E ∧ PathConnectedSpace M) := rfl

/-- Characterization of `TopologicalSpace.IsUniversalCoveringMap` as a covering map from a simply
connected, locally path-connected total space onto a path-connected base space. -/
@[simp, grind =]
lemma isUniversalCoveringMap_iff {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
    {P : E → M} :
    IsUniversalCoveringMap P ↔
      IsCoveringMap P ∧ SimplyConnectedSpace E ∧
        LocallyPathConnectedSpace E ∧ PathConnectedSpace M := Iff.rfl

/-- A topological space $M : \mathrm{Type}\;u$ **admits a contractible universal cover** if there
exist a contractible space $E : \mathrm{Type}\;u$ and a universal covering map $P : E \to M$. -/
@[expose] def AdmitsContractibleUniversalCover (M : Type u) [TopologicalSpace M] : Prop :=
  ∃ (E : Type u) (_ : TopologicalSpace E) (P : E → M),
    ContractibleSpace E ∧ IsUniversalCoveringMap P

/-- Definitional unfolding of `TopologicalSpace.AdmitsContractibleUniversalCover`. -/
lemma admitsContractibleUniversalCover_def (M : Type u) [TopologicalSpace M] :
    AdmitsContractibleUniversalCover M =
      ∃ (E : Type u) (_ : TopologicalSpace E) (P : E → M),
        ContractibleSpace E ∧ IsUniversalCoveringMap P := rfl

/-- Characterization of `TopologicalSpace.AdmitsContractibleUniversalCover` by the existence of a
universal covering map from a contractible space. -/
@[simp, grind =]
lemma admitsContractibleUniversalCover_iff {M : Type u} [TopologicalSpace M] :
    AdmitsContractibleUniversalCover M ↔
      ∃ (E : Type u) (_ : TopologicalSpace E) (P : E → M),
        ContractibleSpace E ∧ IsUniversalCoveringMap P := Iff.rfl

/-- A topological space $M : \mathrm{Type}\;u$ **admits an $n$-dimensional Euclidean universal
cover** if there exist a topological space $E : \mathrm{Type}\;u$ homeomorphic to
`EuclideanSpace ℝ (Fin n)` and a universal covering map $P : E \to M$. -/
@[expose] def AdmitsEuclideanUniversalCover (n : ℕ) (M : Type u) [TopologicalSpace M] : Prop :=
  ∃ (E : Type u) (_ : TopologicalSpace E) (P : E → M),
    Nonempty (E ≃ₜ EuclideanSpace ℝ (Fin n)) ∧ IsUniversalCoveringMap P

/-- Definitional unfolding of `TopologicalSpace.AdmitsEuclideanUniversalCover`. -/
lemma admitsEuclideanUniversalCover_def (n : ℕ) (M : Type u) [TopologicalSpace M] :
    AdmitsEuclideanUniversalCover n M =
      ∃ (E : Type u) (_ : TopologicalSpace E) (P : E → M),
        Nonempty (E ≃ₜ EuclideanSpace ℝ (Fin n)) ∧ IsUniversalCoveringMap P := rfl

/-- Characterization of `TopologicalSpace.AdmitsEuclideanUniversalCover` by the existence of a
universal covering map from a space homeomorphic to `EuclideanSpace ℝ (Fin n)`. -/
@[simp, grind =]
lemma admitsEuclideanUniversalCover_iff {n : ℕ} {M : Type u} [TopologicalSpace M] :
    AdmitsEuclideanUniversalCover n M ↔
      ∃ (E : Type u) (_ : TopologicalSpace E) (P : E → M),
        Nonempty (E ≃ₜ EuclideanSpace ℝ (Fin n)) ∧ IsUniversalCoveringMap P := Iff.rfl

/-- A topological space $M$ **has free abelian fundamental group of rank $n$** if $M$ is
path-connected and $\pi_1(M, x_0) \cong \mathbb{Z}^n$ at every basepoint $x_0 \in M$. -/
@[expose] def HasFreeAbelianFundamentalGroup (n : ℕ) (M : Type*) [TopologicalSpace M] : Prop :=
  PathConnectedSpace M ∧
    ∀ x₀ : M, Nonempty (FundamentalGroup M x₀ ≃* Multiplicative (Fin n → ℤ))

/-- Definitional unfolding of `TopologicalSpace.HasFreeAbelianFundamentalGroup`. -/
lemma hasFreeAbelianFundamentalGroup_def (n : ℕ) (M : Type*) [TopologicalSpace M] :
    HasFreeAbelianFundamentalGroup n M =
      (PathConnectedSpace M ∧
        ∀ x₀ : M, Nonempty (FundamentalGroup M x₀ ≃* Multiplicative (Fin n → ℤ))) := rfl

/-- Characterization of `TopologicalSpace.HasFreeAbelianFundamentalGroup` by path-connectedness and
isomorphism of $\pi_1(M, x_0)$ with $\mathbb{Z}^n$ at every basepoint. -/
@[simp, grind =]
lemma hasFreeAbelianFundamentalGroup_iff {n : ℕ} {M : Type*} [TopologicalSpace M] :
    HasFreeAbelianFundamentalGroup n M ↔
      PathConnectedSpace M ∧
        ∀ x₀ : M, Nonempty (FundamentalGroup M x₀ ≃* Multiplicative (Fin n → ℤ)) := Iff.rfl

/-- On a path-connected space $M$, if $\pi_1(M, x_0) \cong \mathbb{Z}^n$ at a single basepoint
$x_0 \in M$, then $M$ has free abelian fundamental group of rank $n$ at every basepoint. -/
theorem hasFreeAbelianFundamentalGroup_of_exists {n : ℕ} {M : Type*} [TopologicalSpace M]
    [PathConnectedSpace M] {x₀ : M}
    (h : Nonempty (FundamentalGroup M x₀ ≃* Multiplicative (Fin n → ℤ))) :
    HasFreeAbelianFundamentalGroup n M := by
  obtain ⟨e₀⟩ := h
  exact ⟨inferInstance, fun x ↦
    ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x x₀).trans e₀⟩⟩

/-- Precomposing a universal covering map with a homeomorphism of total spaces preserves
`IsUniversalCoveringMap`. -/
theorem IsUniversalCoveringMap.comp_homeomorph {E E' M : Type*}
    [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace M]
    {P : E → M} (hP : IsUniversalCoveringMap P) (e : E' ≃ₜ E) :
    IsUniversalCoveringMap (P ∘ e) := by
  have := hP.2.1; have := hP.2.2.1; have := hP.2.2.2
  exact ⟨hP.1.comp_homeomorph e, e.toHomotopyEquiv.simplyConnectedSpace,
    e.symm.locallyPathConnectedSpace, inferInstance⟩

/-- Postcomposing a universal covering map with a homeomorphism of base spaces preserves
`IsUniversalCoveringMap`. -/
theorem IsUniversalCoveringMap.homeomorph_comp {E M N : Type*}
    [TopologicalSpace E] [TopologicalSpace M] [TopologicalSpace N]
    {P : E → M} (hP : IsUniversalCoveringMap P) (e : M ≃ₜ N) :
    IsUniversalCoveringMap (e ∘ P) := by
  have := hP.2.1; have := hP.2.2.1; have := hP.2.2.2
  exact ⟨hP.1.homeomorph_comp e, inferInstance, inferInstance, e.pathConnectedSpace⟩

/-- Every universal covering map $P : E \to M$ is surjective. -/
theorem IsUniversalCoveringMap.surjective {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
    {P : E → M} (hP : IsUniversalCoveringMap P) : Function.Surjective P := by
  have := hP.2.1; have := hP.2.2.2; exact IsCoveringMap.surjective hP.1

/-- Every universal covering map $P : E \to M$ has regular (fiberwise transitive) deck action. -/
theorem IsUniversalCoveringMap.isRegular {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
    {P : E → M} (hP : IsUniversalCoveringMap P) : TauCeti.Deck.IsRegular P := by
  have := hP.2.1; have := hP.2.2.1
  refine TauCeti.Deck.isRegular_iff_exists_apply_eq.mpr ⟨hP.surjective, fun {e₁ e₂} he ↦ ?_⟩
  obtain ⟨h, hh, hcomp⟩ :=
    IsCoveringMap.exists_homeomorph_comp_eq_of_simplyConnectedSpace hP.1 hP.1 he rfl
  exact ⟨⟨h, hcomp⟩, hh⟩

/-- Every universal covering map $P : E \to M$ presents $M$ as a quotient covering map of $E$
modulo `deck P`. -/
theorem IsUniversalCoveringMap.isQuotientCoveringMap {E M : Type*} [TopologicalSpace E]
    [TopologicalSpace M] {P : E → M} (hP : IsUniversalCoveringMap P) :
    IsQuotientCoveringMap P (deck P) := by
  have := hP.2.1; exact hP.isRegular.isQuotientCoveringMap hP.1

/-- Canonical deck-monodromy group isomorphism $\mathrm{deck}(P) \xrightarrow{\sim}
\pi_1(M, P(x_0))$ for a universal covering map $P : E \to M$ and basepoint lift $x_0 \in E$,
obtained by composing `TauCeti.Deck.IsRegular.deckFundamentalGroupEquiv` with opposite-group
inversion. -/
noncomputable def IsUniversalCoveringMap.deckMulEquivFundamentalGroup {E M : Type*}
    [TopologicalSpace E] [TopologicalSpace M] {P : E → M}
    (hP : IsUniversalCoveringMap P) (x₀ : E) :
    deck P ≃* FundamentalGroup M (P x₀) :=
  have := hP.2.1
  (hP.isRegular.deckFundamentalGroupEquiv hP.1 ⟨x₀, Set.mem_singleton _⟩).trans
    (MulEquiv.inv' (FundamentalGroup M (P x₀))).symm

/-- Monodromy characterization of `IsUniversalCoveringMap.deckMulEquivFundamentalGroup`: for any
$\tau \in \mathrm{deck}(P)$ and any path $\gamma$ in $E$ from $x_0$ to $\tau^{-1} \cdot x_0$, the
isomorphism sends $\tau$ to the loop homotopy class $[P \circ \gamma] \in \pi_1(M, P(x_0))$. -/
theorem IsUniversalCoveringMap.deckMulEquivFundamentalGroup_eq_fromPath {E M : Type*}
    [TopologicalSpace E] [TopologicalSpace M] {P : E → M}
    (hP : IsUniversalCoveringMap P) (x₀ : E) (τ : deck P)
    (γ : Path x₀ ((τ⁻¹ : deck P) • x₀)) :
    hP.deckMulEquivFundamentalGroup x₀ τ =
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk
          ((γ.map hP.1.continuous).cast rfl (deck.proj_smul τ⁻¹ x₀).symm)) := by
  have := hP.2.1
  set α : Path (P x₀) (P x₀) := (γ.map hP.1.continuous).cast rfl (deck.proj_smul τ⁻¹ x₀).symm
  set g : FundamentalGroup M (P x₀) := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α)
  rw [deckMulEquivFundamentalGroup, MulEquiv.trans_apply, MulEquiv.symm_apply_eq,
    MulEquiv.inv'_apply]
  have hinv : hP.isRegular.deckFundamentalGroupEquiv hP.1 ⟨x₀, Set.mem_singleton _⟩ τ⁻¹ =
      MulOpposite.op g := by
    rw [TauCeti.Deck.IsRegular.deckFundamentalGroupEquiv_apply_eq_op_iff]
    refine congrArg Subtype.val (IsCoveringMap.monodromy_eq_of_map_eq hP.1
      (ey := ⟨(τ⁻¹ : deck P) • x₀, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr
        (deck.proj_smul τ⁻¹ x₀))⟩) (Path.Homotopic.Quotient.mk γ) ?_)
    dsimp only [g, FundamentalGroup.toPath, FundamentalGroup.toArrow,
      FundamentalGroup.fromPath, FundamentalGroup.fromArrow]
    rw [← Path.Homotopic.Quotient.mk_map]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ ↦ rfl))
  calc hP.isRegular.deckFundamentalGroupEquiv hP.1 ⟨x₀, Set.mem_singleton _⟩ τ
      = (hP.isRegular.deckFundamentalGroupEquiv hP.1 ⟨x₀, Set.mem_singleton _⟩ τ⁻¹)⁻¹ := by
          rw [map_inv, inv_inv]
    _ = (MulOpposite.op g)⁻¹ := by rw [hinv]
    _ = MulOpposite.op g⁻¹ := (MulOpposite.op_inv g).symm

/-- For a universal covering map $P : E \to M$, the base $M$ has free abelian fundamental group of
rank $n$ if and only if $\mathrm{deck}(P) \cong \mathbb{Z}^n$. -/
theorem IsUniversalCoveringMap.hasFreeAbelianFundamentalGroup_iff {n : ℕ}
    {E M : Type*} [TopologicalSpace E] [TopologicalSpace M] {P : E → M}
    (hP : IsUniversalCoveringMap P) :
    HasFreeAbelianFundamentalGroup n M ↔
      Nonempty (deck P ≃* Multiplicative (Fin n → ℤ)) := by
  have := hP.2.1; have := hP.2.2.2
  obtain ⟨x₀⟩ := (inferInstance : Nonempty E)
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨e⟩ := h (P x₀)
    exact ⟨(hP.deckMulEquivFundamentalGroup x₀).trans e⟩
  · rintro ⟨e⟩
    exact hasFreeAbelianFundamentalGroup_of_exists
      ⟨(hP.deckMulEquivFundamentalGroup x₀).symm.trans e⟩

/-- **Uniqueness of universal covers**: any two universal covering maps $P_1 : E_1 \to M$ and
$P_2 : E_2 \to M$ over the same base $M$ admit a homeomorphism $\Phi : E_1 \simeq_{\mathrm{top}}
E_2$ satisfying $P_2 \circ \Phi = P_1$. -/
theorem IsUniversalCoveringMap.exists_homeomorph_comp_eq
    {E₁ E₂ M : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace M]
    {P₁ : E₁ → M} {P₂ : E₂ → M}
    (hP₁ : IsUniversalCoveringMap P₁) (hP₂ : IsUniversalCoveringMap P₂) :
    ∃ Φ : E₁ ≃ₜ E₂, P₂ ∘ Φ = P₁ := by
  have := hP₁.2.1; have := hP₁.2.2.1; have := hP₂.2.1; have := hP₂.2.2.1
  obtain ⟨x₁⟩ := (inferInstance : Nonempty E₁)
  obtain ⟨x₂, hx₂⟩ := hP₂.surjective (P₁ x₁)
  obtain ⟨Φ, -, hcomp⟩ :=
    IsCoveringMap.exists_homeomorph_comp_eq_of_simplyConnectedSpace hP₁.1 hP₂.1 rfl hx₂
  exact ⟨Φ, hcomp⟩

/-- Every space admitting an $n$-dimensional Euclidean universal cover admits a contractible
universal cover. -/
theorem AdmitsEuclideanUniversalCover.admitsContractibleUniversalCover
    {n : ℕ} {M : Type u} [TopologicalSpace M] (hM : AdmitsEuclideanUniversalCover n M) :
    AdmitsContractibleUniversalCover M := by
  obtain ⟨E, tE, P, ⟨e⟩, hP⟩ := hM
  let : TopologicalSpace E := tE
  exact ⟨E, tE, P, e.contractibleSpace, hP⟩

/-- Cross-universe constructor for `AdmitsEuclideanUniversalCover`: if $P : E \to M$ is a universal
covering map with $E : \mathrm{Type}\;v$ homeomorphic to `EuclideanSpace ℝ (Fin n)`, then
$M : \mathrm{Type}\;u$ admits an $n$-dimensional Euclidean universal cover in universe $u$. -/
theorem admitsEuclideanUniversalCover_of_isUniversalCoveringMap
    {n : ℕ} {E : Type v} {M : Type u} [TopologicalSpace E] [TopologicalSpace M]
    {P : E → M} (hP : IsUniversalCoveringMap P) (he : Nonempty (E ≃ₜ EuclideanSpace ℝ (Fin n))) :
    AdmitsEuclideanUniversalCover n M := by
  obtain ⟨e₀⟩ := he
  let eU : ULift.{u} (EuclideanSpace ℝ (Fin n)) ≃ₜ E := Homeomorph.ulift.trans e₀.symm
  exact ⟨ULift.{u} (EuclideanSpace ℝ (Fin n)), inferInstance, P ∘ eU,
    ⟨Homeomorph.ulift⟩, hP.comp_homeomorph eU⟩

/-- **Brouwer dimension uniqueness for Euclidean universal covers**: if $M$ admits both an
$m$-dimensional and an $n$-dimensional Euclidean universal cover, then $m = n$. -/
theorem AdmitsEuclideanUniversalCover.eq_of_admitsEuclideanUniversalCover
    {m n : ℕ} {M : Type u} [TopologicalSpace M]
    (hm : AdmitsEuclideanUniversalCover m M) (hn : AdmitsEuclideanUniversalCover n M) :
    m = n := by
  obtain ⟨E₁, tE₁, P₁, ⟨e₁⟩, hP₁⟩ := hm
  obtain ⟨E₂, tE₂, P₂, ⟨e₂⟩, hP₂⟩ := hn
  let : TopologicalSpace E₁ := tE₁; let : TopologicalSpace E₂ := tE₂
  obtain ⟨Φ, -⟩ := hP₁.exists_homeomorph_comp_eq hP₂
  let Ψ : EuclideanSpace ℝ (Fin m) ≃ₜ EuclideanSpace ℝ (Fin n) := e₁.symm.trans (Φ.trans e₂)
  simpa [finrank_euclideanSpace_fin] using
    (Homeomorph.refl _).isOpenEmbedding.finrank_eq Ψ.isOpenEmbedding

private theorem small_of_isUniversalCoveringMap {E : Type v} {M : Type u}
    [TopologicalSpace E] [TopologicalSpace M] {P : E → M} (hP : IsUniversalCoveringMap P) :
    Small.{u} E := by
  have := hP.2.1
  obtain ⟨x₀⟩ := (inferInstance : Nonempty E)
  let Φ : (Σ y : M, Path.Homotopic.Quotient (P x₀) y) → E := fun q ↦
    (hP.1.monodromy q.2 ⟨x₀, Set.mem_singleton _⟩).val
  refine small_of_surjective (f := Φ) fun e ↦ ?_
  let γ : Path x₀ e := PathConnectedSpace.somePath x₀ e
  refine ⟨⟨P e, Path.Homotopic.Quotient.mk (γ.map hP.1.continuous)⟩, ?_⟩
  refine congrArg Subtype.val (hP.1.monodromy_eq_of_map_eq
    (ey := ⟨e, Set.mem_singleton _⟩) (Path.Homotopic.Quotient.mk γ) ?_)
  rw [← Path.Homotopic.Quotient.mk_map]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ ↦ rfl))

/-- Cross-universe constructor for `AdmitsContractibleUniversalCover`: any universal covering map
$P : E \to M$ from a contractible space $E : \mathrm{Type}\;v$ shrinks to universe $u$. -/
theorem admitsContractibleUniversalCover_of_isUniversalCoveringMap
    {E : Type v} {M : Type u} [tE : TopologicalSpace E] [TopologicalSpace M]
    {P : E → M} (hP : IsUniversalCoveringMap P) (hc : ContractibleSpace E) :
    AdmitsContractibleUniversalCover M := by
  have : Small.{u} E := small_of_isUniversalCoveringMap hP
  let tS : TopologicalSpace (Shrink.{u} E) :=
    TopologicalSpace.induced (equivShrink.{u} E).symm tE
  let eS : @Homeomorph (Shrink.{u} E) E tS tE :=
    @Homeomorph.mk (Shrink.{u} E) E tS tE (equivShrink.{u} E).symm
      continuous_induced_dom (continuous_induced_rng.mpr (by simpa using continuous_id))
  exact ⟨Shrink.{u} E, tS, P ∘ eS, @Homeomorph.contractibleSpace _ _ tS tE hc eS,
    @IsUniversalCoveringMap.comp_homeomorph E (Shrink.{u} E) M tE tS _ P hP eS⟩

/-- `AdmitsContractibleUniversalCover` transfers forward along a homeomorphism
$e : M \simeq_{\mathrm{top}} N$ across arbitrary universes. -/
theorem AdmitsContractibleUniversalCover.of_homeomorph {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (hM : AdmitsContractibleUniversalCover M) (e : M ≃ₜ N) :
    AdmitsContractibleUniversalCover N := by
  obtain ⟨E, tE, P, hc, hP⟩ := hM
  let : TopologicalSpace E := tE
  exact admitsContractibleUniversalCover_of_isUniversalCoveringMap (hP.homeomorph_comp e) hc

/-- Homeomorphism invariance of `AdmitsContractibleUniversalCover` across arbitrary universes. -/
theorem _root_.Homeomorph.admitsContractibleUniversalCover_iff {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (e : M ≃ₜ N) :
    AdmitsContractibleUniversalCover M ↔ AdmitsContractibleUniversalCover N :=
  ⟨fun h ↦ h.of_homeomorph e, fun h ↦ h.of_homeomorph e.symm⟩

/-- `AdmitsEuclideanUniversalCover n` transfers forward along a homeomorphism
$e : M \simeq_{\mathrm{top}} N$ across arbitrary universes. -/
theorem AdmitsEuclideanUniversalCover.of_homeomorph {n : ℕ} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (hM : AdmitsEuclideanUniversalCover n M) (e : M ≃ₜ N) :
    AdmitsEuclideanUniversalCover n N := by
  obtain ⟨E, tE, P, heE, hP⟩ := hM
  let : TopologicalSpace E := tE
  exact admitsEuclideanUniversalCover_of_isUniversalCoveringMap (hP.homeomorph_comp e) heE

/-- Homeomorphism invariance of `AdmitsEuclideanUniversalCover n` across arbitrary universes. -/
theorem _root_.Homeomorph.admitsEuclideanUniversalCover_iff {n : ℕ} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (e : M ≃ₜ N) :
    AdmitsEuclideanUniversalCover n M ↔ AdmitsEuclideanUniversalCover n N :=
  ⟨fun h ↦ h.of_homeomorph e, fun h ↦ h.of_homeomorph e.symm⟩

/-- `HasFreeAbelianFundamentalGroup n` transfers forward along a homeomorphism
$e : M \simeq_{\mathrm{top}} N$ across arbitrary universes. -/
theorem HasFreeAbelianFundamentalGroup.of_homeomorph {n : ℕ} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (hM : HasFreeAbelianFundamentalGroup n M) (e : M ≃ₜ N) :
    HasFreeAbelianFundamentalGroup n N := by
  have := hM.1
  refine ⟨e.pathConnectedSpace, fun y₀ ↦ ?_⟩
  obtain ⟨eπ⟩ := hM.2 (e.symm y₀)
  exact ⟨(FundamentalGroup.homeomorphMulEquivOfEq e (e.apply_symm_apply y₀)).symm.trans eπ⟩

/-- Homeomorphism invariance of `HasFreeAbelianFundamentalGroup n` across arbitrary universes. -/
theorem _root_.Homeomorph.hasFreeAbelianFundamentalGroup_iff {n : ℕ} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (e : M ≃ₜ N) :
    HasFreeAbelianFundamentalGroup n M ↔ HasFreeAbelianFundamentalGroup n N :=
  ⟨fun h ↦ h.of_homeomorph e, fun h ↦ h.of_homeomorph e.symm⟩

/-- **Free-abelian rank uniqueness** (additive form): if $\mathbb{Z}^m \cong \mathbb{Z}^n$ as
additive groups, then $m = n$. -/
theorem eq_of_pi_int_addEquiv {m n : ℕ} (h : Nonempty ((Fin m → ℤ) ≃+ (Fin n → ℤ))) : m = n := by
  classical
  obtain ⟨ψ⟩ := h
  let liftMod2 {k : ℕ} (v : Fin k → ZMod 2) : Fin k → ℤ := fun i ↦ (v i).val
  let projMod2 {k : ℕ} (u : Fin k → ℤ) : Fin k → ZMod 2 := fun i ↦ (u i : ZMod 2)
  have hproj_lift {k : ℕ} (v : Fin k → ZMod 2) : projMod2 (liftMod2 v) = v := by
    ext i; simp [projMod2, liftMod2]
  have heven_iff {k : ℕ} (u w : Fin k → ℤ) :
      projMod2 u = projMod2 w ↔ ∃ z : Fin k → ℤ, u - w = z + z := by
    constructor
    · intro heq
      have hdiv (i : Fin k) : (2 : ℤ) ∣ u i - w i :=
        ZMod.intCast_zmod_eq_zero_iff_dvd _ 2 |>.mp
          (by simpa [projMod2, sub_eq_zero] using congrFun heq i)
      choose z hz using hdiv
      exact ⟨z, funext fun i ↦ by rw [Pi.sub_apply, Pi.add_apply, hz i, two_mul]⟩
    · rintro ⟨z, hz⟩; ext i
      have hi : u i = (2 : ℤ) * z i + w i := by
        have hcoord := congrFun hz i; simp only [Pi.sub_apply, Pi.add_apply] at hcoord; linarith
      simp only [projMod2, hi, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
  let f : (Fin m → ZMod 2) → (Fin n → ZMod 2) := fun v ↦ projMod2 (ψ (liftMod2 v))
  let g : (Fin n → ZMod 2) → (Fin m → ZMod 2) := fun w ↦ projMod2 (ψ.symm (liftMod2 w))
  have hgf (v : Fin m → ZMod 2) : g (f v) = v := by
    refine ((heven_iff _ _).mpr ?_).trans (hproj_lift v)
    obtain ⟨z, hz⟩ := (heven_iff (liftMod2 (f v)) (ψ (liftMod2 v))).mp (hproj_lift _)
    exact ⟨ψ.symm z, by rw [← map_add, ← hz, map_sub, ψ.symm_apply_apply]⟩
  have hfg (w : Fin n → ZMod 2) : f (g w) = w := by
    refine ((heven_iff _ _).mpr ?_).trans (hproj_lift w)
    obtain ⟨z, hz⟩ := (heven_iff (liftMod2 (g w)) (ψ.symm (liftMod2 w))).mp (hproj_lift _)
    exact ⟨ψ z, by rw [← map_add, ← hz, map_sub, ψ.apply_symm_apply]⟩
  have hcard := Fintype.card_congr ⟨f, g, hgf, hfg⟩
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
  exact Nat.pow_right_injective (by norm_num : 1 < 2) hcard

/-- **Free-abelian rank uniqueness** (multiplicative form): if `Multiplicative (Fin m → ℤ)` and
`Multiplicative (Fin n → ℤ)` are isomorphic as groups, then $m = n$. -/
theorem eq_of_multiplicative_pi_int_mulEquiv {m n : ℕ}
    (h : Nonempty (Multiplicative (Fin m → ℤ) ≃* Multiplicative (Fin n → ℤ))) : m = n := by
  obtain ⟨e⟩ := h; exact eq_of_pi_int_addEquiv ⟨MulEquiv.toAdditive e⟩

/-- If a topological space $M$ has free abelian fundamental group of both rank $m$ and rank $n$,
then $m = n$. -/
theorem HasFreeAbelianFundamentalGroup.eq_of_hasFreeAbelianFundamentalGroup
    {m n : ℕ} {M : Type*} [TopologicalSpace M]
    (hm : HasFreeAbelianFundamentalGroup m M) (hn : HasFreeAbelianFundamentalGroup n M) :
    m = n := by
  have := hm.1
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨em⟩ := hm.2 x₀; obtain ⟨en⟩ := hn.2 x₀
  exact eq_of_multiplicative_pi_int_mulEquiv ⟨em.symm.trans en⟩

/-- Any space admitting a contractible universal cover is path-connected. -/
theorem AdmitsContractibleUniversalCover.pathConnectedSpace
    {M : Type u} [TopologicalSpace M] (h : AdmitsContractibleUniversalCover M) :
    PathConnectedSpace M := by
  obtain ⟨_, _, _, -, hP⟩ := h
  exact hP.2.2.2

/-- Any space admitting a contractible universal cover is locally path-connected. -/
theorem AdmitsContractibleUniversalCover.locallyPathConnectedSpace
    {M : Type u} [TopologicalSpace M] (h : AdmitsContractibleUniversalCover M) :
    LocallyPathConnectedSpace M := by
  obtain ⟨E, tE, P, -, hP⟩ := h
  let : TopologicalSpace E := tE
  have := hP.2.2.1
  exact (hP.1.isQuotientMap hP.surjective).locallyPathConnectedSpace

/-- Any space admitting an $n$-dimensional Euclidean universal cover is path-connected. -/
theorem AdmitsEuclideanUniversalCover.pathConnectedSpace
    {n : ℕ} {M : Type u} [TopologicalSpace M] (h : AdmitsEuclideanUniversalCover n M) :
    PathConnectedSpace M :=
  h.admitsContractibleUniversalCover.pathConnectedSpace

/-- Any space admitting an $n$-dimensional Euclidean universal cover is locally path-connected. -/
theorem AdmitsEuclideanUniversalCover.locallyPathConnectedSpace
    {n : ℕ} {M : Type u} [TopologicalSpace M] (h : AdmitsEuclideanUniversalCover n M) :
    LocallyPathConnectedSpace M :=
  h.admitsContractibleUniversalCover.locallyPathConnectedSpace

/-- Any space with free abelian fundamental group of rank $n$ is path-connected. -/
theorem HasFreeAbelianFundamentalGroup.pathConnectedSpace
    {n : ℕ} {M : Type*} [TopologicalSpace M] (h : HasFreeAbelianFundamentalGroup n M) :
    PathConnectedSpace M :=
  h.1

end UniversalCoverInvariants

section NontrivialWitnesses

private lemma not_pathConnectedSpace_bool : ¬ PathConnectedSpace Bool := by
  intro h
  have hclopen : IsClopen ({true} : Set Bool) := ⟨isClosed_discrete _, isOpen_discrete _⟩
  have hmem : false ∈ ({true} : Set Bool) :=
    hclopen.eq_univ ⟨true, Set.mem_singleton _⟩ ▸ Set.mem_univ false
  simp at hmem

/-- Concrete `[Nontrivial]` positive witness for `IsUniversalCoveringMap`: the quotient map
$\mathbb{R} \to \mathbb{R}/\mathbb{Z}$ onto `AddCircle (1 : ℝ)` is a universal covering map. -/
theorem isUniversalCoveringMap_coe_addCircle_one :
    IsUniversalCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  exact ⟨AddCircle.isCoveringMap_coe (1 : ℝ), inferInstance, inferInstance, inferInstance⟩

/-- Concrete `[Nontrivial]` negative witness for `IsUniversalCoveringMap`: the identity map on
`Bool` is not a universal covering map because `Bool` is disconnected. -/
theorem not_isUniversalCoveringMap_id_bool : ¬ IsUniversalCoveringMap (@id Bool) :=
  fun h ↦ not_pathConnectedSpace_bool h.2.2.2

/-- Concrete `[Nontrivial]` positive witness for `AdmitsEuclideanUniversalCover`: the unit circle
`AddCircle (1 : ℝ)` admits a $1$-dimensional Euclidean universal cover. -/
theorem admitsEuclideanUniversalCover_addCircle_one :
    AdmitsEuclideanUniversalCover 1 (AddCircle (1 : ℝ)) :=
  ⟨ℝ, inferInstance, ((↑) : ℝ → AddCircle (1 : ℝ)),
    ⟨((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 1) ℝ).symm).toHomeomorph⟩,
    isUniversalCoveringMap_coe_addCircle_one⟩

/-- Concrete `[Nontrivial]` positive witness for `AdmitsContractibleUniversalCover`: the unit circle
`AddCircle (1 : ℝ)` admits a contractible universal cover. -/
theorem admitsContractibleUniversalCover_addCircle_one :
    AdmitsContractibleUniversalCover (AddCircle (1 : ℝ)) :=
  admitsEuclideanUniversalCover_addCircle_one.admitsContractibleUniversalCover

/-- Concrete `[Nontrivial]` negative witness for `AdmitsContractibleUniversalCover`: `Bool` does not
admit a contractible universal cover. -/
theorem not_admitsContractibleUniversalCover_bool :
    ¬ AdmitsContractibleUniversalCover Bool := by
  rintro ⟨E, tE, P, -, hP⟩
  let : TopologicalSpace E := tE
  exact not_pathConnectedSpace_bool hP.2.2.2

/-- Concrete `[Nontrivial]` negative witness for `AdmitsEuclideanUniversalCover`: the unit circle
`AddCircle (1 : ℝ)` does not admit a $2$-dimensional Euclidean universal cover. -/
theorem not_admitsEuclideanUniversalCover_two_addCircle_one :
    ¬ AdmitsEuclideanUniversalCover 2 (AddCircle (1 : ℝ)) := fun h2 ↦ by
  have h12 := admitsEuclideanUniversalCover_addCircle_one.eq_of_admitsEuclideanUniversalCover h2
  omega

/-- Concrete `[Nontrivial]` positive witness for `HasFreeAbelianFundamentalGroup`: the unit circle
`AddCircle (1 : ℝ)` has free abelian fundamental group of rank $1$. -/
theorem hasFreeAbelianFundamentalGroup_addCircle_one :
    HasFreeAbelianFundamentalGroup 1 (AddCircle (1 : ℝ)) := by
  refine ⟨inferInstance, fun x₀ ↦ ?_⟩
  obtain ⟨e₀, he₀⟩ := QuotientAddGroup.mk_surjective x₀
  exact ⟨(AddCircle.fundamentalGroupMulEquiv (1 : ℝ) one_ne_zero ⟨e₀, he₀⟩).trans
    (AddEquiv.funUnique (Fin 1) ℤ).symm.toMultiplicative⟩

/-- Concrete `[Nontrivial]` negative witness for `HasFreeAbelianFundamentalGroup`: Euclidean space
`EuclideanSpace ℝ (Fin d)` does not have free abelian fundamental group of rank $1$. -/
theorem not_hasFreeAbelianFundamentalGroup_one_euclideanSpace (d : ℕ) :
    ¬ HasFreeAbelianFundamentalGroup 1 (EuclideanSpace ℝ (Fin d)) := by
  rintro ⟨-, h⟩
  obtain ⟨e⟩ := h 0
  have : Subsingleton (Multiplicative (Fin 1 → ℤ)) := e.symm.injective.subsingleton
  have hne : Multiplicative.ofAdd (fun _ : Fin 1 ↦ (0 : ℤ)) ≠
      Multiplicative.ofAdd (fun _ : Fin 1 ↦ (1 : ℤ)) := fun heq ↦ by
    have hc := congrFun (Multiplicative.ofAdd.injective heq) 0; omega
  exact hne (Subsingleton.elim _ _)

/-- Concrete positive witness for `AdmitsEuclideanUniversalCover`: `EuclideanSpace ℝ (Fin n)`
admits an $n$-dimensional Euclidean universal cover via the identity map. -/
theorem admitsEuclideanUniversalCover_euclideanSpace (n : ℕ) :
    AdmitsEuclideanUniversalCover n (EuclideanSpace ℝ (Fin n)) :=
  ⟨EuclideanSpace ℝ (Fin n), inferInstance, id, ⟨Homeomorph.refl _⟩,
    IsCoveringMap.id, inferInstance, inferInstance, inferInstance⟩

/-- Concrete positive witness for `AdmitsContractibleUniversalCover`: `EuclideanSpace ℝ (Fin n)`
admits a contractible universal cover. -/
theorem admitsContractibleUniversalCover_euclideanSpace (n : ℕ) :
    AdmitsContractibleUniversalCover (EuclideanSpace ℝ (Fin n)) :=
  (admitsEuclideanUniversalCover_euclideanSpace n).admitsContractibleUniversalCover

/-- Every simply connected space has free abelian fundamental group of rank $0$. -/
theorem hasFreeAbelianFundamentalGroup_zero_of_simplyConnectedSpace
    {M : Type*} [TopologicalSpace M] [SimplyConnectedSpace M] :
    HasFreeAbelianFundamentalGroup 0 M :=
  ⟨inferInstance, fun _ ↦ ⟨{
    toFun := fun _ ↦ 1
    invFun := fun _ ↦ 1
    left_inv := fun _ ↦ Subsingleton.elim _ _
    right_inv := fun _ ↦ Subsingleton.elim _ _
    map_mul' := fun _ _ ↦ Subsingleton.elim _ _ }⟩⟩

/-- Concrete positive witness for `HasFreeAbelianFundamentalGroup`: `EuclideanSpace ℝ (Fin n)` has
free abelian fundamental group of rank $0$. -/
theorem hasFreeAbelianFundamentalGroup_zero_euclideanSpace (n : ℕ) :
    HasFreeAbelianFundamentalGroup 0 (EuclideanSpace ℝ (Fin n)) :=
  hasFreeAbelianFundamentalGroup_zero_of_simplyConnectedSpace

/-- Concrete `[Nontrivial]` negative witness for `AdmitsEuclideanUniversalCover`: the compact unit
interval `unitInterval` does not admit an $n$-dimensional Euclidean universal cover for any $n$. -/
theorem not_admitsEuclideanUniversalCover_unitInterval (n : ℕ) :
    ¬ AdmitsEuclideanUniversalCover n unitInterval := by
  rintro ⟨E, tE, P, ⟨e⟩, hP⟩
  let : TopologicalSpace E := tE
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hid : IsUniversalCoveringMap (@id unitInterval) :=
    ⟨IsCoveringMap.id, inferInstance, (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace,
      inferInstance⟩
  obtain ⟨Φ, -⟩ := hid.exists_homeomorph_comp_eq hP
  let Ψ : unitInterval ≃ₜ EuclideanSpace ℝ (Fin n) := Φ.trans e
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton unitInterval := Ψ.injective.subsingleton
    exact zero_ne_one (Subsingleton.elim (0 : unitInterval) 1)
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hcomp : IsCompact (univ : Set (EuclideanSpace ℝ (Fin n))) := by
      simpa [Ψ.range_coe] using
        (isCompact_univ : IsCompact (univ : Set unitInterval)).image Ψ.continuous
    exact NoncompactSpace.noncompact_univ hcomp

/-- Concrete `[Nontrivial]` negative witness for `HasFreeAbelianFundamentalGroup`: Euclidean space
`EuclideanSpace ℝ (Fin d)` does not have free abelian fundamental group of any rank $n \ge 1$. -/
theorem not_hasFreeAbelianFundamentalGroup_euclideanSpace_of_one_le {n d : ℕ} (hn : 1 ≤ n) :
    ¬ HasFreeAbelianFundamentalGroup n (EuclideanSpace ℝ (Fin d)) := fun h ↦ by
  have h0 :=
    (hasFreeAbelianFundamentalGroup_zero_euclideanSpace d).eq_of_hasFreeAbelianFundamentalGroup h
  omega

end NontrivialWitnesses

end TopologicalSpace
