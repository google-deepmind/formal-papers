module

public import PaperLib.Geometry.Hyperbolic.KleinBall
public import Mathlib.Topology.MetricSpace.Closeds

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Sets.VietorisTopology

/-!
# Horoballs, Horoconvex Domains, Blaschke Selection, and Borisenko–Miquel Bounds

Ideal-direction Busemann functions, closed horoballs, horoconvex (`h`-convex) domains, parallel
`ε`-thickenings, properness of `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E`, Hausdorff
  closedness, hyperbolic inner
and outer radii, Blaschke selection for horoconvex domains, and Borisenko–Miquel–Gallego–Reventós
circumradius and support-angle estimates on `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E`.

## Main declarations

- `busemann`, `time_sub_inner_pos`, `exp_busemann`, `abs_busemann_sub_le_dist`,
  `continuous_busemann`, `busemann_lorentzIsometry`, `closedHoroball`,
  `closedBall_subset_closedHoroball_iff`, `cthickening_closedHoroball`:
  ideal-direction Busemann functions and closed horoballs.
- `IsHConvex`, `isClosed_of_isHConvex`, `isHConvex_closedHoroball`, `isHConvex_sInter`,
  `isHConvex_iInter`, `isHConvex_closedBall`, `exists_isHConvex`, `exists_not_isHConvex`,
  `exists_supporting_closedHoroball_of_nearest`, `isHConvex_cthickening`:
  horoconvex subsets, supporting horoballs, and preservation under parallel thickenings.
- `instProperSpace`, `isClosed_setOf_isHConvex`, `innerRadius`, `outerRadius`,
  `exists_inscribed_closedBall`, `blaschke_selection_isHConvex`:
  properness, Hausdorff closedness, inner/outer radii, and Blaschke selection.
- `arcosh_exp_eq`, `arcosh_exp_lt_add_log_two`, `arcosh_exp_le_linear_sqrt`,
  `borisenkoMiquel_cosh_dist_le_exp_innerRadius`, `borisenkoMiquel_dist_le`,
  `borisenkoMiquel_dist_lt_add_log_two`, `borisenkoMiquel_outerRadius_le`,
  `borisenkoMiquel_support_angle_ge`, `borisenkoMiquel_support_angle_ge_of_subset_closedHoroball`:
  Borisenko–Miquel–Gallego–Reventós circumradius and support-angle bounds.
-/

public section
open PaperLib.Geometry.Hyperbolic

open Filter Metric Set TopologicalSpace
open scoped InnerProductSpace Topology

namespace PaperLib.Geometry.Hyperbolic.HyperboloidSpace
open TauCeti PaperLib.Geometry.Hyperbolic

/-! ### Ideal-direction Busemann functions and closed horoballs -/

section Busemann
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private lemma norm_inv_smul_eq_one {v : E} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hv),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private lemma exists_unit [Nontrivial E] : ∃ u : E, ‖u‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E); exact ⟨‖v‖⁻¹ • v, norm_inv_smul_eq_one hv⟩

/-- For unit `u : E` and `p : HyperboloidSpace E`, `p.1 - ⟪p.2, u⟫_ℝ` is strictly positive. -/
theorem time_sub_inner_pos {u : E} (hu : ‖u‖ = 1) (p : HyperboloidSpace E) :
    0 < (p.toHyperboloid : ℝ × E).1 - ⟪(p.toHyperboloid : ℝ × E).2, u⟫_ℝ := by
  have hcs := real_inner_le_norm (p.toHyperboloid : ℝ × E).2 u; rw [hu, mul_one] at hcs
  linarith [TauCeti.mem_futureCone.mp p.mem_futureCone]

/-- The **ideal-direction Busemann function** `b_u(p) = log (p₀ - ⟪p̄, u⟫_ℝ)`. -/
@[expose] noncomputable def busemann (u : E) (p : HyperboloidSpace E) : ℝ :=
  Real.log ((p.toHyperboloid : ℝ × E).1 - ⟪(p.toHyperboloid : ℝ × E).2, u⟫_ℝ)

/-- Definitional unfolding of `PaperLib.Geometry.Hyperbolic.HyperboloidSpace.busemann`. -/
lemma busemann_def (u : E) (p : HyperboloidSpace E) :
    busemann u p =
      Real.log ((p.toHyperboloid : ℝ × E).1 - ⟪(p.toHyperboloid : ℝ × E).2, u⟫_ℝ) := rfl

/-- At `origin = (1, 0)`, every Busemann function vanishes. -/
@[simp, grind =] theorem busemann_origin (u : E) :
    busemann u (origin : HyperboloidSpace E) = 0 := by rw [busemann_def, val_origin]; simp

/-- Exponential identity `exp (busemann u p) = p₀ - ⟪p̄, u⟫_ℝ` for unit `u`. -/
@[simp, grind =] theorem exp_busemann {u : E} (hu : ‖u‖ = 1) (p : HyperboloidSpace E) :
    Real.exp (busemann u p) = (p.toHyperboloid : ℝ × E).1 - ⟪(p.toHyperboloid : ℝ × E).2, u⟫_ℝ :=
  Real.exp_log (time_sub_inner_pos hu p)

private lemma lorentzForm_null_self {u : E} (hu : ‖u‖ = 1) :
    lorentzForm ((1 : ℝ), u) ((1 : ℝ), u) = 0 := by
  rw [lorentzForm_apply, real_inner_self_eq_norm_sq, hu]; norm_num

private lemma lorentzForm_null_eq_neg_exp_busemann {u : E} (hu : ‖u‖ = 1)
    (p : HyperboloidSpace E) :
    lorentzForm (p.toHyperboloid : ℝ × E) ((1 : ℝ), u) = -Real.exp (busemann u p) := by
  rw [exp_busemann hu, lorentzForm_apply]; simp

private lemma exp_busemann_le_exp_dist_mul {u : E} (hu : ‖u‖ = 1) (p q : HyperboloidSpace E) :
    Real.exp (busemann u p) ≤ Real.exp (dist p q) * Real.exp (busemann u q) := by
  by_cases hpq0 : p = q
  · simp [hpq0]
  have hsh : 0 < Real.sinh (dist p q) := Real.sinh_pos_iff.mpr (dist_pos.mpr hpq0)
  have hll := lorentzForm_null_self hu
  have hlp := lorentzForm_null_eq_neg_exp_busemann hu p
  have hlq := lorentzForm_null_eq_neg_exp_busemann hu q
  have hpq : lorentzForm (p.toHyperboloid : ℝ × E) q.toHyperboloid = -Real.cosh (dist p q) := by
    linarith [cosh_dist p q]
  let w : Hyperboloid.tangent q.toHyperboloid :=
    Real.exp (busemann u q) • Hyperboloid.tangentProjection q.toHyperboloid
        (p.toHyperboloid : ℝ × E) +
      Real.sinh (dist p q) • Hyperboloid.tangentProjection q.toHyperboloid ((1 : ℝ), u)
  have hw_nn : 0 ≤ lorentzForm (w : ℝ × E) w := by
    by_cases hw0 : w = 0
    · simp [hw0]
    · exact (Hyperboloid.lorentzForm_self_pos q.toHyperboloid w hw0).le
  simp only [w, Submodule.coe_add, Submodule.coe_smul_of_tower, Hyperboloid.coe_tangentProjection,
    map_add, map_smul, add_apply, smul_apply, smul_eq_mul, lorentzForm_self_eq_neg_one,
    lorentzForm_comm (q.toHyperboloid : ℝ × E) p.toHyperboloid, lorentzForm_comm ((1 : ℝ), u) _,
    hpq, hlp, hlq, hll] at hw_nn
  have hfac : 0 ≤ 2 * Real.exp (busemann u q) * Real.sinh (dist p q) *
      (Real.exp (dist p q) * Real.exp (busemann u q) - Real.exp (busemann u p)) := by
    rw [← Real.cosh_add_sinh (dist p q)]
    nlinarith [Real.cosh_sq_sub_sinh_sq (dist p q), sq_nonneg (Real.exp (busemann u q))]
  nlinarith [mul_pos (mul_pos two_pos (Real.exp_pos (busemann u q))) hsh]

/-- Every ideal-direction Busemann function (`‖u‖ = 1`) is `1`-Lipschitz. -/
theorem abs_busemann_sub_le_dist {u : E} (hu : ‖u‖ = 1) (p q : HyperboloidSpace E) :
    |busemann u p - busemann u q| ≤ dist p q := by
  have hle : ∀ a b : HyperboloidSpace E, busemann u a - busemann u b ≤ dist a b := fun a b ↦ by
    have h := exp_busemann_le_exp_dist_mul hu a b
    rw [← Real.exp_add] at h; linarith [Real.exp_le_exp.mp h]
  exact abs_le.mpr ⟨by linarith [hle q p, dist_comm q p], hle p q⟩

/-- Every ideal-direction Busemann function (`‖u‖ = 1`) is continuous. -/
theorem continuous_busemann {u : E} (hu : ‖u‖ = 1) :
    Continuous (busemann u : HyperboloidSpace E → ℝ) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun p q ↦ by
    simpa [Real.dist_eq] using abs_busemann_sub_le_dist hu p q).continuous

/-- Equivariance of `busemann` under an orthochronous Lorentz isometry `L`. -/
theorem busemann_lorentzIsometry {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hL : MapsTo L (futureCone E) (futureCone E)) {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    {c : ℝ} (hc : 0 < c) (hdir : ∀ v : ℝ × E, lorentzForm (L v) (1, u) = c * lorentzForm v (1, w))
    (p : HyperboloidSpace E) :
    busemann u (lorentzIsometry hq hL p) = busemann w p + Real.log c := by
  apply Real.exp_injective; rw [Real.exp_add, Real.exp_log hc]
  have h := hdir p.toHyperboloid
  rw [← val_lorentzIsometry hq hL p, lorentzForm_null_eq_neg_exp_busemann hu,
    lorentzForm_null_eq_neg_exp_busemann hw] at h
  linarith

/-- The **closed horoball** `{p | busemann u p ≤ c}` in ideal direction `u` at level `c`. -/
@[expose] def closedHoroball (u : E) (c : ℝ) : Set (HyperboloidSpace E) := {p | busemann u p ≤ c}

/-- Definitional unfolding of `PaperLib.Geometry.Hyperbolic.HyperboloidSpace.closedHoroball`. -/
lemma closedHoroball_def (u : E) (c : ℝ) :
    closedHoroball u c = {p : HyperboloidSpace E | busemann u p ≤ c} := rfl

/-- Membership characterization for
  `PaperLib.Geometry.Hyperbolic.HyperboloidSpace.closedHoroball`. -/
@[simp, grind =] theorem mem_closedHoroball_iff {u : E} {c : ℝ} {p : HyperboloidSpace E} :
    p ∈ closedHoroball u c ↔ busemann u p ≤ c := Iff.rfl

/-- Every closed horoball in a unit direction `u` is closed. -/
theorem isClosed_closedHoroball {u : E} (hu : ‖u‖ = 1) (c : ℝ) : IsClosed (closedHoroball u c) :=
  isClosed_le (continuous_busemann hu) continuous_const

private theorem exists_point_dist_and_busemann {u : E} (hu : ‖u‖ = 1) (p : HyperboloidSpace E)
    (s : ℝ) : ∃ q : HyperboloidSpace E, dist p q = |s| ∧ busemann u q = busemann u p + s := by
  let a : ℝ := Real.exp (busemann u p); have ha : a ≠ 0 := (Real.exp_pos _).ne'
  let v : ℝ × E := (p.toHyperboloid : ℝ × E) - a⁻¹ • ((1 : ℝ), u)
  have hll := lorentzForm_null_self hu; have hpl := lorentzForm_null_eq_neg_exp_busemann hu p
  have hv_mem : v ∈ Hyperboloid.tangent p.toHyperboloid := by
    rw [Hyperboloid.mem_tangent, ← sub_eq_zero, ← lorentzForm_apply]
    simp only [v, map_sub, map_smul, smul_eq_mul, lorentzForm_self_eq_neg_one, hpl]
    field_simp [ha]; ring
  have hvv : lorentzForm v v = 1 := by
    simp only [v, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      lorentzForm_self_eq_neg_one, lorentzForm_comm ((1 : ℝ), u) _, hpl, hll]
    field_simp [ha]; ring
  refine ⟨geodesicLine p ⟨v, hv_mem⟩ hvv s,
    by simpa [geodesicLine_zero] using dist_geodesicLine p ⟨v, hv_mem⟩ hvv 0 s, ?_⟩
  apply Real.exp_injective; rw [Real.exp_add, ← Real.cosh_add_sinh s]
  have h := lorentzForm_null_eq_neg_exp_busemann hu (geodesicLine p ⟨v, hv_mem⟩ hvv s)
  simp only [val_geodesicLine, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    v, map_sub, sub_apply, hpl, hll] at h
  linarith

/-- A closed ball `closedBall p r` (`0 ≤ r`) lies in `closedHoroball u c` iff `b_u(p) + r ≤ c`. -/
theorem closedBall_subset_closedHoroball_iff {u : E} (hu : ‖u‖ = 1) (p : HyperboloidSpace E)
    {r : ℝ} (hr : 0 ≤ r) (c : ℝ) :
    Metric.closedBall p r ⊆ closedHoroball u c ↔ busemann u p + r ≤ c := by
  refine ⟨fun hsub ↦ ?_, fun hle q hq ↦ ?_⟩
  · obtain ⟨q, hd, hb⟩ := exists_point_dist_and_busemann hu p r
    linarith [mem_closedHoroball_iff.mp
      (hsub (by rw [mem_closedBall, dist_comm, hd, abs_of_nonneg hr]))]
  · rw [mem_closedBall] at hq; rw [mem_closedHoroball_iff]
    linarith [(abs_le.mp (abs_busemann_sub_le_dist hu q p)).2]

/-- The closed `ε`-thickening (`0 ≤ ε`) of `closedHoroball u c` is `closedHoroball u (c + ε)`. -/
theorem cthickening_closedHoroball {u : E} (hu : ‖u‖ = 1) (c : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    Metric.cthickening ε (closedHoroball u c) = closedHoroball u (c + ε) := by
  ext p; rw [Metric.mem_cthickening_iff, mem_closedHoroball_iff]
  refine ⟨fun hinf ↦ le_of_forall_pos_le_add fun δ hδ ↦ ?_, fun hbp ↦ ?_⟩
  · obtain ⟨q, hq, hpq⟩ := Metric.infEDist_lt_iff.mp (lt_of_le_of_lt hinf
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith : ε < ε + δ)))
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hpq
    linarith [(abs_le.mp (abs_busemann_sub_le_dist hu p q)).2, show busemann u q ≤ c from hq]
  · by_cases hpc : busemann u p ≤ c
    · simp [Metric.infEDist_zero_of_mem (show p ∈ closedHoroball u c from hpc)]
    · push Not at hpc; obtain ⟨q, hd, hb⟩ := exists_point_dist_and_busemann hu p (c - busemann u p)
      exact (Metric.infEDist_le_edist_of_mem (show q ∈ closedHoroball u c by
        rw [mem_closedHoroball_iff, hb]; linarith)).trans (by
          rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (by
            rw [hd, abs_of_neg (by linarith)]; linarith))
end Busemann

/-! ### Horoconvexity, supporting horoballs, and parallel thickenings -/

section Horoconvex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- A subset `A ⊆ PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` is **horoconvex (`h`-convex)**
  if every exterior
point `q ∉ A` is strictly separated from `A` by a closed horoball. -/
def IsHConvex (A : Set (HyperboloidSpace E)) : Prop :=
  ∀ q, q ∉ A → ∃ u : E, ‖u‖ = 1 ∧ ∃ c : ℝ, (∀ x ∈ A, busemann u x ≤ c) ∧ c < busemann u q

/-- Characterization of `PaperLib.Geometry.Hyperbolic.HyperboloidSpace.IsHConvex`. -/
@[simp, grind =] theorem isHConvex_iff {A : Set (HyperboloidSpace E)} :
    IsHConvex A ↔
      ∀ q, q ∉ A → ∃ u : E, ‖u‖ = 1 ∧ ∃ c : ℝ, (∀ x ∈ A, busemann u x ≤ c) ∧ c < busemann u q :=
  Iff.rfl

/-- Every horoconvex subset of `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` is closed. -/
theorem isClosed_of_isHConvex {A : Set (HyperboloidSpace E)} (hA : IsHConvex A) : IsClosed A := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro q hq
  obtain ⟨u, hu, c, hAc, hcq⟩ := hA q hq
  exact ⟨{x | c < busemann u x}, fun x hx hxA ↦ not_le_of_gt hx (hAc x hxA),
    isOpen_lt continuous_const (continuous_busemann hu), hcq⟩

/-- Every closed horoball in a unit direction `u` is horoconvex. -/
theorem isHConvex_closedHoroball {u : E} (hu : ‖u‖ = 1) (c : ℝ) :
    IsHConvex (closedHoroball u c) := fun _ hq ↦ ⟨u, hu, c, fun _ hx ↦ hx, not_le.mp hq⟩

/-- Any intersection of horoconvex sets is horoconvex. -/
theorem isHConvex_sInter {S : Set (Set (HyperboloidSpace E))} (hS : ∀ A ∈ S, IsHConvex A) :
    IsHConvex (⋂₀ S) := fun q hq ↦ by
  simp only [mem_sInter, not_forall] at hq
  obtain ⟨A, hAS, hqA⟩ := hq; obtain ⟨u, hu, c, hAc, hcq⟩ := hS A hAS q hqA
  exact ⟨u, hu, c, fun x hx ↦ hAc x (hx A hAS), hcq⟩

/-- Any indexed intersection of horoconvex sets is horoconvex. -/
theorem isHConvex_iInter {ι : Sort*} {A : ι → Set (HyperboloidSpace E)}
    (hA : ∀ i, IsHConvex (A i)) : IsHConvex (⋂ i, A i) := fun q hq ↦ by
  simp only [mem_iInter, not_forall] at hq
  obtain ⟨i, hqi⟩ := hq; obtain ⟨u, hu, c, hic, hcq⟩ := hA i q hqi
  exact ⟨u, hu, c, fun x hx ↦ hic x (mem_iInter.mp hx i), hcq⟩

/-- The whole space `Set.univ` is horoconvex. -/
theorem isHConvex_univ : IsHConvex (Set.univ : Set (HyperboloidSpace E)) :=
  fun _ hq ↦ absurd (mem_univ _) hq

/-- The empty set `∅` is horoconvex whenever `E` is nontrivial. -/
theorem isHConvex_empty [Nontrivial E] : IsHConvex (∅ : Set (HyperboloidSpace E)) := by
  obtain ⟨u, hu⟩ := exists_unit (E := E)
  exact fun q _ ↦ ⟨u, hu, busemann u q - 1, fun _ hx ↦ False.elim hx, by linarith⟩

private lemma lorentzForm_map_eq {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v) (a b : ℝ × E) :
    lorentzForm (L a) (L b) = lorentzForm a b := by
  have h1 := hq (a + b); have h2 := hq a; have h3 := hq b; rw [map_add] at h1
  have hp1 := lorentzForm_self (L a + L b); have hp2 := lorentzForm_self (a + b)
  simp only [map_add, add_apply, lorentzForm_self, lorentzForm_comm] at hp1 hp2; linarith

private lemma exists_busemann_pullback {L Li : (ℝ × E) →L[ℝ] ℝ × E}
    (hqL : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hLC : MapsTo L (futureCone E) (futureCone E))
    (hqLi : ∀ v, minkowskiNormSq (Li v) = minkowskiNormSq v)
    (hLLi : ∀ v, L (Li v) = v) {w : E} (hw : ‖w‖ = 1) :
    ∃ (u : E) (c : ℝ), ‖u‖ = 1 ∧ 0 < c ∧ ∀ z : HyperboloidSpace E,
      busemann w (lorentzIsometry hqL hLC z) = busemann u z + Real.log c := by
  let l0 : ℝ × E := Li (1, w)
  have hl0_null : minkowskiNormSq l0 = 0 := by rw [hqLi, minkowskiNormSq_def, hw]; norm_num
  have hl0_pos : 0 < l0.1 := by
    have hpair : lorentzForm (L (origin : HyperboloidSpace E).toHyperboloid) (1, w) < 0 := by
      have h1 := TauCeti.mem_futureCone.mp (hLC (origin : HyperboloidSpace E).mem_futureCone)
      have h2 := real_inner_le_norm (L (origin : HyperboloidSpace E).toHyperboloid).2 w
      rw [hw, mul_one] at h2; rw [lorentzForm_apply]; simp only [mul_one]; linarith
    have hpol := lorentzForm_map_eq hqL ((origin : HyperboloidSpace E).toHyperboloid : ℝ × E) l0
    rw [hLLi] at hpol; rw [hpol, val_origin, lorentzForm_apply] at hpair; simp at hpair; linarith
  let u : E := (l0.1)⁻¹ • l0.2
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hl0_pos]
    rw [minkowskiNormSq_def, sub_eq_zero] at hl0_null
    rw [(sq_eq_sq₀ (norm_nonneg _) hl0_pos.le).mp hl0_null.symm, inv_mul_cancel₀ hl0_pos.ne']
  refine ⟨u, l0.1, hu, hl0_pos, busemann_lorentzIsometry hqL hLC hw hu hl0_pos fun v ↦ ?_⟩
  have h1 := lorentzForm_map_eq hqL v l0; rw [hLLi] at h1; rw [h1]
  have hl0_eq : l0 = l0.1 • ((1 : ℝ), u) := Prod.ext (by simp) (by simp [u, smul_smul, hl0_pos.ne'])
  conv_lhs => rw [hl0_eq]
  rw [map_smul, smul_eq_mul]

private lemma isHConvex_image_lorentzIsometry {L Li : (ℝ × E) →L[ℝ] ℝ × E}
    (hqL : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hLC : MapsTo L (futureCone E) (futureCone E))
    (hqLi : ∀ v, minkowskiNormSq (Li v) = minkowskiNormSq v)
    (hLCi : MapsTo Li (futureCone E) (futureCone E)) (hLiL : ∀ v, Li (L v) = v)
    (hLLi : ∀ v, L (Li v) = v) {A : Set (HyperboloidSpace E)} (hA : IsHConvex A) :
    IsHConvex (lorentzIsometry hqL hLC '' A) := by
  have hLiL_pt : ∀ z, lorentzIsometry hqLi hLCi (lorentzIsometry hqL hLC z) = z :=
    fun _ ↦ ext (by simp [hLiL])
  have hLLi_pt : ∀ z, lorentzIsometry hqL hLC (lorentzIsometry hqLi hLCi z) = z :=
    fun _ ↦ ext (by simp [hLLi])
  intro q' hq'; obtain ⟨u, hu, c, hAc, hcq⟩ := hA _ fun hmem ↦ hq' ⟨_, hmem, hLLi_pt q'⟩
  obtain ⟨w, k, hw, _, hbi⟩ := exists_busemann_pullback hqLi hLCi hqL hLiL hu
  refine ⟨w, hw, c - Real.log k, ?_, by linarith [hbi q']⟩
  rintro _ ⟨y, hy, rfl⟩
  have h1 := hbi (lorentzIsometry hqL hLC y); rw [hLiL_pt] at h1; linarith [hAc y hy]

private lemma exists_lorentzIsometry_to_origin (p : HyperboloidSpace E) :
    ∃ (L : (ℝ × E) →L[ℝ] ℝ × E) (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
      (hL : MapsTo L (futureCone E) (futureCone E)), lorentzIsometry hq hL p = origin ∧
      ∃ (Li : (ℝ × E) →L[ℝ] ℝ × E), (∀ v, minkowskiNormSq (Li v) = minkowskiNormSq v) ∧
        MapsTo Li (futureCone E) (futureCone E) ∧ (∀ v, Li (L v) = v) ∧ (∀ v, L (Li v) = v) := by
  by_cases hp0 : (p.toHyperboloid : ℝ × E).2 = 0
  · have hp : p = origin := ext (Prod.ext (by
        have hsq := p.time_sq; rw [hp0, norm_zero] at hsq; rw [fst_origin]; nlinarith [p.time_pos])
      (by rw [snd_origin]; exact hp0))
    have hq_id : ∀ v : ℝ × E, minkowskiNormSq (ContinuousLinearMap.id ℝ (ℝ × E) v) =
        minkowskiNormSq v := fun _ ↦ rfl
    have hC_id : MapsTo (ContinuousLinearMap.id ℝ (ℝ × E)) (futureCone E) (futureCone E) :=
      fun _ hv ↦ hv
    exact ⟨ContinuousLinearMap.id ℝ (ℝ × E), hq_id, hC_id,
      ext (by rw [val_lorentzIsometry, ContinuousLinearMap.id_apply, hp]),
      ContinuousLinearMap.id ℝ (ℝ × E), hq_id, hC_id, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · let t : ℝ := (p.toHyperboloid : ℝ × E).1; let x : E := (p.toHyperboloid : ℝ × E).2
    let r : ℝ := ‖x‖; have hr : 0 < r := norm_pos_iff.mpr hp0; have ht : 0 < t := p.time_pos
    have htr : t ^ 2 - r ^ 2 = 1 := by linarith [p.time_sq]
    let e : E := r⁻¹ • x; have he : ‖e‖ = 1 := norm_inv_smul_eq_one hp0
    have hx_eq : x = r • e := by simp [e, smul_smul, hr.ne']
    let mkB : ℝ → (ℝ × E) →L[ℝ] ℝ × E := fun s ↦
      (t • ContinuousLinearMap.fst ℝ ℝ E + (s * r) • ((innerSL ℝ e).comp
          (ContinuousLinearMap.snd ℝ ℝ E))).prod
        (ContinuousLinearMap.snd ℝ ℝ E + (((s * r) • ContinuousLinearMap.fst ℝ ℝ E +
          (t - 1) • ((innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ ℝ E))).smulRight e))
    have hB : ∀ s (v : ℝ × E), mkB s v =
        (t * v.1 + s * r * ⟪e, v.2⟫_ℝ, v.2 + (s * r * v.1 + (t - 1) * ⟪e, v.2⟫_ℝ) • e) :=
      fun _ _ ↦ Prod.ext (by simp [mkB, mul_assoc]) (by simp [mkB, mul_assoc])
    have hBq : ∀ s, s ^ 2 = 1 → ∀ v, minkowskiNormSq (mkB s v) = minkowskiNormSq v :=
        fun s hs v ↦ by
      rw [hB, minkowskiNormSq_def, minkowskiNormSq_def, norm_add_sq_real, norm_smul,
        Real.norm_eq_abs, he, mul_one, real_inner_smul_right, sq_abs, real_inner_comm e v.2]
      linear_combination (v.1 ^ 2 - ⟪e, v.2⟫_ℝ ^ 2) * htr -
        (r ^ 2 * v.1 ^ 2 - r ^ 2 * ⟪e, v.2⟫_ℝ ^ 2) * hs
    have hBc : ∀ s, s ^ 2 = 1 → MapsTo (mkB s) (futureCone E) (futureCone E) := fun s hs v hv ↦ by
      have hqp : 0 < minkowskiNormSq (mkB s v) := by rw [hBq s hs v]; exact minkowskiNormSq_pos hv
      have hfst : 0 < (mkB s v).1 := by
        rw [hB]; have hv1 := TauCeti.mem_futureCone.mp hv
        have hcs : |⟪e, v.2⟫_ℝ| ≤ ‖v.2‖ := by simpa [he] using abs_real_inner_le_norm e v.2
        have hs1 : |s| = 1 := by have := sq_abs s; rw [hs] at this; nlinarith [abs_nonneg s]
        have h1 : |s * r * ⟪e, v.2⟫_ℝ| ≤ r * ‖v.2‖ := by
          rw [abs_mul, abs_mul, hs1, one_mul, abs_of_pos hr]
          exact mul_le_mul_of_nonneg_left hcs hr.le
        have : r < t := by nlinarith
        linarith [neg_abs_le (s * r * ⟪e, v.2⟫_ℝ), show r * ‖v.2‖ < t * v.1 by
          nlinarith [norm_nonneg v.2]]
      rw [TauCeti.mem_futureCone]; rw [minkowskiNormSq_def] at hqp
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hfst.le two_ne_zero).1 (by linarith)
    have hcomp : ∀ s₁ : ℝ, s₁ ^ 2 = 1 → ∀ v, mkB s₁ (mkB (-s₁) v) = v := fun s₁ h1 v ↦ by
      rw [hB, hB]
      have hin : ⟪e, v.2 + (-s₁ * r * v.1 + (t - 1) * ⟪e, v.2⟫_ℝ) • e⟫_ℝ =
          -s₁ * r * v.1 + t * ⟪e, v.2⟫_ℝ := by
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
      refine Prod.ext (by rw [hin]; linear_combination v.1 * htr - r ^ 2 * v.1 * h1) ?_
      rw [hin, add_assoc, ← add_smul, show (-s₁ * r * v.1 + (t - 1) * ⟪e, v.2⟫_ℝ) +
          (s₁ * r * (t * v.1 + -s₁ * r * ⟪e, v.2⟫_ℝ) +
            (t - 1) * (-s₁ * r * v.1 + t * ⟪e, v.2⟫_ℝ)) = 0 by
        linear_combination ⟪e, v.2⟫_ℝ * htr - r ^ 2 * ⟪e, v.2⟫_ℝ * h1, zero_smul, add_zero]
    refine ⟨mkB (-1), hBq (-1) (by norm_num), hBc (-1) (by norm_num), ?_, mkB 1,
      hBq 1 (by norm_num), hBc 1 (by norm_num), hcomp 1 (by norm_num),
      by simpa using hcomp (-1) (by norm_num)⟩
    apply ext; rw [val_lorentzIsometry, val_origin, hB]
    have hex : ⟪e, x⟫_ℝ = r := by
      rw [hx_eq, real_inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
    refine Prod.ext (by change t * t + (-1) * r * ⟪e, x⟫_ℝ = 1; rw [hex]; linarith) ?_
    change x + ((-1) * r * t + (t - 1) * ⟪e, x⟫_ℝ) • e = 0
    rw [hex, hx_eq, ← add_smul, show r + ((-1) * r * t + (t - 1) * r) = 0 by ring, zero_smul]

private lemma exists_unit_polar_of_ne_origin {p : HyperboloidSpace E} (hp : p ≠ origin) :
    ∃ e : E, ‖e‖ = 1 ∧
      (p.toHyperboloid : ℝ × E) = (Real.cosh (dist origin p), Real.sinh (dist origin p) • e) := by
  have hne : (p.toHyperboloid : ℝ × E).2 ≠ 0 := fun h0 ↦ hp (ext (Prod.ext (by
    rw [fst_origin]; have hsq := p.time_sq; rw [h0, norm_zero] at hsq; nlinarith [p.time_pos])
    (by rw [snd_origin]; exact h0)))
  have hnorm : ‖(p.toHyperboloid : ℝ × E).2‖ = Real.sinh (dist origin p) :=
    (sq_eq_sq₀ (norm_nonneg _) (Real.sinh_nonneg_iff.mpr dist_nonneg)).mp (by
      have h1 := p.time_sq; rw [← cosh_dist_origin_left p] at h1
      linarith [Real.cosh_sq_sub_sinh_sq (dist origin p)])
  refine ⟨‖(p.toHyperboloid : ℝ × E).2‖⁻¹ • (p.toHyperboloid : ℝ × E).2,
    norm_inv_smul_eq_one hne, Prod.ext (cosh_dist_origin_left p).symm ?_⟩
  rw [smul_smul, ← hnorm, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_smul]

/-- Every closed geodesic ball `Metric.closedBall p r` (`0 ≤ r`) is horoconvex. -/
theorem isHConvex_closedBall (p : HyperboloidSpace E) {r : ℝ} (hr : 0 ≤ r) :
    IsHConvex (Metric.closedBall p r) := fun q hq ↦ by
  rw [mem_closedBall, not_le] at hq
  obtain ⟨L, hqL, hLC, hp0, Li, hqLi, _, _, hLLi⟩ := exists_lorentzIsometry_to_origin p
  let q' : HyperboloidSpace E := lorentzIsometry hqL hLC q
  have hq'_dist : dist origin q' = dist q p := by rw [dist_comm, ← hp0, dist_lorentzIsometry]
  obtain ⟨e, he, hq'_val⟩ := exists_unit_polar_of_ne_origin (p := q')
    (fun h ↦ by rw [h, dist_self] at hq'_dist; linarith)
  have hw : ‖-e‖ = 1 := by rwa [norm_neg]
  have hq'_bus : busemann (-e) q' = dist q p := by
    apply Real.exp_injective; rw [exp_busemann hw, hq'_val, hq'_dist, ← Real.cosh_add_sinh]
    simp only [inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
  obtain ⟨u, _, hu, _, hb_eq⟩ := exists_busemann_pullback hqL hLC hqLi hLLi hw
  refine ⟨u, hu, busemann u p + r,
    fun x hx ↦ (closedBall_subset_closedHoroball_iff hu p hr _).mpr le_rfl hx, ?_⟩
  have hbp := hb_eq p; rw [hp0, busemann_origin] at hbp
  have hbq := hb_eq q; change busemann (-e) q' = _ at hbq; rw [hq'_bus] at hbq; linarith

/-- Positive witness: `closedBall origin 1` is nonempty and horoconvex. -/
theorem exists_isHConvex : ∃ A : Set (HyperboloidSpace E), A.Nonempty ∧ IsHConvex A :=
  ⟨Metric.closedBall origin 1, ⟨origin, mem_closedBall_self zero_le_one⟩,
    isHConvex_closedBall origin zero_le_one⟩

/-- Negative witness: for nontrivial `E`, a two-point set `{origin, p}` is not horoconvex. -/
theorem exists_not_isHConvex [Nontrivial E] :
    ∃ A : Set (HyperboloidSpace E), A.Nonempty ∧ ¬ IsHConvex A := by
  obtain ⟨p, hp⟩ := exists_ne (origin : HyperboloidSpace E)
  refine ⟨{origin, p}, ⟨origin, by simp⟩, fun hA ↦ ?_⟩
  have hd_pos : 0 < dist origin p := dist_pos.mpr hp.symm
  have hm_not : midpoint origin p ∉ ({origin, p} : Set (HyperboloidSpace E)) := by
    rintro (h1 | h2)
    · have := dist_midpoint_left origin p; rw [h1, dist_self] at this; linarith
    · have h2' : midpoint origin p = p := h2
      have := dist_midpoint_right origin p; rw [h2', dist_self] at this; linarith
  obtain ⟨u, hu, c, hAc, hcm⟩ := hA (midpoint origin p) hm_not
  have h1 := Real.exp_le_exp.mpr (hAc origin (by simp))
  have h2 := Real.exp_le_exp.mpr (hAc p (by simp))
  have hm_exp : Real.exp (busemann u (midpoint origin p)) =
      (Real.exp (busemann u origin) + Real.exp (busemann u p)) /
        (2 * Real.cosh (dist origin p / 2)) := by
    rw [exp_busemann hu, exp_busemann hu origin, exp_busemann hu p, val_midpoint,
      hyperboloidNormalize_def, sqrt_minkowskiNormSq_add]
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
      inner_smul_left, inner_add_left, conj_trivial]
    field_simp [(by positivity : (2 * Real.cosh (dist origin p / 2)) ≠ 0)]; ring
  refine not_le_of_gt hcm (Real.exp_le_exp.mp ?_)
  rw [hm_exp, div_le_iff₀ (by positivity)]
  nlinarith [Real.one_le_cosh (dist origin p / 2), (Real.exp_pos c).le]

private theorem exists_horosphere_interp_closer {e : E} (he : ‖e‖ = 1) {R : ℝ} (hR : 0 < R)
    {y : HyperboloidSpace E} (hy : 0 < busemann e y) :
    ∃ z : HyperboloidSpace E,
      (∀ v : E, ‖v‖ = 1 → busemann v z ≤ max (busemann v origin) (busemann v y)) ∧
      -lorentzForm (Real.cosh R, (-Real.sinh R) • e) (z.toHyperboloid : ℝ × E) < Real.cosh R := by
  let a : ℝ := Real.exp (busemann e y)
  have ha_gt : 1 < a := by simpa [a] using Real.one_lt_exp_iff.mpr hy
  let tY : ℝ := a⁻¹; have htY : 0 < tY := inv_pos.mpr (zero_lt_one.trans ha_gt)
  have htY_lt : tY < 1 := inv_lt_one_of_one_lt₀ ha_gt
  have hta : tY * a = 1 := inv_mul_cancel₀ (zero_lt_one.trans ha_gt).ne'
  let y0 : ℝ := (y.toHyperboloid : ℝ × E).1
  have hy0_ge : 1 ≤ y0 := by simpa only [y0, ← cosh_dist_origin_left y] using Real.one_le_cosh _
  have hsh : 0 < Real.sinh R := Real.sinh_pos_iff.mpr hR
  let lam : ℝ := min (1 / 2) ((1 - tY) * Real.sinh R / (2 * (Real.exp R * tY * (y0 - 1) + 1)))
  have hlam0 : 0 < lam := lt_min (by norm_num) (div_pos (by nlinarith) (by positivity))
  have hlam1 : lam < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let tL : ℝ := 1 - lam + lam * tY; have htL : 0 < tL := by nlinarith
  let cL : ℝ := (1 - lam) * lam * tY * (y0 - 1)
  have hcL : 0 ≤ cL := mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hlam0.le) htY.le)
    (by linarith)
  let o0 : ℝ × E := ((1 : ℝ), (0 : E)); let l0 : ℝ × E := ((1 : ℝ), e)
  let wL : ℝ × E := (1 - lam) • o0 + (lam * tY) • (y.toHyperboloid : ℝ × E) - cL • l0
  have ho_self : lorentzForm o0 o0 = -1 := by simp [o0, lorentzForm_apply]
  have ho_y : lorentzForm o0 y.toHyperboloid = -y0 := by simp [o0, y0, lorentzForm_apply]
  have ho_l : lorentzForm o0 l0 = -1 := by simp [o0, l0, lorentzForm_apply]
  have hy_l : lorentzForm (y.toHyperboloid : ℝ × E) l0 = -a :=
    lorentzForm_null_eq_neg_exp_busemann he y
  have hl_self : lorentzForm l0 l0 = 0 := lorentzForm_null_self he
  have hwL_fst : wL.1 = tL + lam ^ 2 * tY * (y0 - 1) := by
    simp only [wL, o0, l0, cL, tL, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
  have hwL_sq : lorentzForm wL wL = -tL ^ 2 := by
    simp only [wL, map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
      lorentzForm_comm (y.toHyperboloid : ℝ × E) o0, lorentzForm_comm l0 _,
      ho_self, lorentzForm_self_eq_neg_one, ho_y, ho_l, hy_l, hl_self]
    simp only [cL, tL]; linear_combination 2 * lam ^ 2 * (1 - lam) * tY * (y0 - 1) * hta
  let zVal : ℝ × E := tL⁻¹ • wL
  have hz_mem : zVal ∈ hyperboloid E := by
    rw [mem_hyperboloid]; refine ⟨?_, ?_⟩
    · simp only [zVal, Prod.smul_fst, smul_eq_mul, hwL_fst]
      exact mul_pos (inv_pos.mpr htL) (by nlinarith)
    · have hself := lorentzForm_self zVal
      rw [show minkowskiNormSq zVal = -lorentzForm zVal zVal by linarith]
      simp only [zVal, map_smul, smul_apply, smul_eq_mul, hwL_sq]; field_simp [htL.ne']
  refine ⟨ofHyperboloid ⟨zVal, hz_mem⟩, fun v hv ↦ ?_, ?_⟩
  · rw [busemann_origin, ← Real.exp_le_exp,
      show Real.exp (max (0 : ℝ) (busemann v y)) = max 1 (Real.exp (busemann v y)) by
        simpa [Real.exp_zero] using Real.exp_monotone.map_max (a := (0 : ℝ)) (b := busemann v y)]
    set M := max (1 : ℝ) (Real.exp (busemann v y))
    have hpair := lorentzForm_null_eq_neg_exp_busemann hv (ofHyperboloid ⟨zVal, hz_mem⟩)
    rw [val_toHyperboloid_ofHyperboloid] at hpair
    have hlv : 0 ≤ -lorentzForm l0 ((1 : ℝ), v) := by
      rw [lorentzForm_apply]; simp only [l0, mul_one]
      have hcs := real_inner_le_norm e v; rw [he, hv, mul_one] at hcs; linarith
    have hov : lorentzForm o0 ((1 : ℝ), v) = -1 := by simp [o0, lorentzForm_apply]
    simp only [zVal, wL, map_smul, map_sub, map_add, smul_apply, sub_apply, add_apply, smul_eq_mul,
      hov, lorentzForm_null_eq_neg_exp_busemann hv y] at hpair
    have hexp_z : Real.exp (busemann v (ofHyperboloid ⟨zVal, hz_mem⟩)) =
        tL⁻¹ * ((1 - lam) + lam * tY * Real.exp (busemann v y) -
          cL * (-lorentzForm l0 ((1 : ℝ), v))) := by linarith
    rw [hexp_z, inv_mul_le_iff₀ htL]
    have h1M : 1 ≤ M := le_max_left _ _
    have hyM : Real.exp (busemann v y) ≤ M := le_max_right _ _
    have htLM : tL * M = (1 - lam) * M + lam * tY * M := by simp only [tL]; ring
    nlinarith [mul_nonneg hcL hlv, mul_le_mul_of_nonneg_left hyM (mul_nonneg hlam0.le htY.le)]
  · have hx_eq : (Real.cosh R, (-Real.sinh R) • e) = Real.exp R • o0 - Real.sinh R • l0 :=
      Prod.ext (by simp [o0, l0, ← Real.cosh_add_sinh]) (by simp [o0, l0])
    rw [val_toHyperboloid_ofHyperboloid, hx_eq]
    have how : lorentzForm o0 wL = -wL.1 := by simp [o0, lorentzForm_apply]
    have hlw : lorentzForm l0 wL = -1 := by
      simp only [wL, map_sub, map_add, map_smul, smul_eq_mul, lorentzForm_comm l0 o0,
        lorentzForm_comm l0 (y.toHyperboloid : ℝ × E), ho_l, hy_l, hl_self]
      linear_combination -lam * hta
    simp only [zVal, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, how, hlw, hwL_fst]
    have hnum : -(tL⁻¹ * (Real.exp R * -(tL + lam ^ 2 * tY * (y0 - 1)) - Real.sinh R * -1)) -
        Real.cosh R = tL⁻¹ * (lam * (lam * Real.exp R * tY * (y0 - 1) -
          (1 - tY) * Real.sinh R)) := by
      field_simp [htL.ne']; rw [← Real.cosh_add_sinh R]; simp only [tL]; ring
    have hmul : lam * (2 * (Real.exp R * tY * (y0 - 1) + 1)) ≤ (1 - tY) * Real.sinh R :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hneg : lam * Real.exp R * tY * (y0 - 1) - (1 - tY) * Real.sinh R < 0 := by
      nlinarith [mul_pos hlam0 (Real.exp_pos R)]
    linarith [mul_neg_of_pos_of_neg (inv_pos.mpr htL) (mul_neg_of_pos_of_neg hlam0 hneg)]

/-- **Supporting horoball theorem**: if `A` is horoconvex and `a ∈ A` is a nearest point of `A` to
`x ≠ a`, there exists unit `u` with `A ⊆ closedHoroball u (b_u(a))` and
`b_u(x) = b_u(a) + dist x a`. -/
theorem exists_supporting_closedHoroball_of_nearest {A : Set (HyperboloidSpace E)}
    (hA : IsHConvex A) {x a : HyperboloidSpace E} (ha : a ∈ A) (hxa : x ≠ a)
    (hnear : ∀ y ∈ A, dist x a ≤ dist x y) :
    ∃ u : E, ‖u‖ = 1 ∧ A ⊆ closedHoroball u (busemann u a) ∧
      busemann u x = busemann u a + dist x a := by
  let R : ℝ := dist x a; have hR : 0 < R := dist_pos.mpr hxa
  obtain ⟨L, hqL, hLC, ha0, Li, hqLi, hLCi, hLiL, hLLi⟩ := exists_lorentzIsometry_to_origin a
  let Lmap := lorentzIsometry hqL hLC; let x' : HyperboloidSpace E := Lmap x
  have hx'_dist : dist origin x' = R := by rw [dist_comm, ← ha0, dist_lorentzIsometry]
  obtain ⟨e0, he0, hx'_val0⟩ := exists_unit_polar_of_ne_origin (p := x')
    (fun h ↦ by rw [h, dist_self] at hx'_dist; linarith)
  let e : E := -e0; have he : ‖e‖ = 1 := by rwa [norm_neg]
  have hx'_val : (x'.toHyperboloid : ℝ × E) = (Real.cosh R, (-Real.sinh R) • e) := by
    rw [hx'_val0, hx'_dist]; simp [e]
  have hA'_hconv := isHConvex_image_lorentzIsometry hqL hLC hqLi hLCi hLiL hLLi hA
  have hA'_sub : ∀ y ∈ A, busemann e (Lmap y) ≤ 0 := fun y hy ↦ by
    by_contra hgt; push Not at hgt
    obtain ⟨z, hz_bus, hz_closer⟩ := exists_horosphere_interp_closer he hR hgt
    have hz_mem : z ∈ Lmap '' A := by
      by_contra hz_not; obtain ⟨v, hv, c, hvc, hcz⟩ := hA'_hconv z hz_not
      exact not_le_of_gt hcz
        ((hz_bus v hv).trans (max_le (hvc origin ⟨a, ha, ha0⟩) (hvc (Lmap y) ⟨y, hy, rfl⟩)))
    obtain ⟨z0, hz0A, rfl⟩ := hz_mem
    have hcosh_ge : Real.cosh R ≤
        -lorentzForm (x'.toHyperboloid : ℝ × E) (Lmap z0).toHyperboloid := by
      rw [← cosh_dist, Real.cosh_le_cosh, abs_of_pos hR, abs_of_nonneg dist_nonneg]
      change dist x a ≤ dist (Lmap x) (Lmap z0); rw [dist_lorentzIsometry]; exact hnear z0 hz0A
    rw [hx'_val] at hcosh_ge; exact not_lt_of_ge hcosh_ge hz_closer
  obtain ⟨u, k, hu, _, hb_pull⟩ := exists_busemann_pullback hqL hLC hqLi hLLi he
  have hba : busemann u a + Real.log k = 0 := by
    have h := hb_pull a; rw [ha0, busemann_origin] at h; exact h.symm
  have hbx' : busemann e x' = R := by
    apply Real.exp_injective; rw [exp_busemann he, hx'_val, ← Real.cosh_add_sinh]
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
  refine ⟨u, hu, fun y hy ↦ by rw [mem_closedHoroball_iff]; linarith [hb_pull y, hA'_sub y hy], ?_⟩
  have h1 := hb_pull x; change busemann e x' = _ at h1; rw [hbx'] at h1; linarith

/-- **Horoconvexity of parallel sets**: for nonempty compact horoconvex `A` and `0 ≤ ε`,
`Metric.cthickening ε A` is horoconvex. -/
theorem isHConvex_cthickening {A : Set (HyperboloidSpace E)} (hAne : A.Nonempty)
    (hAc : IsCompact A) (hA : IsHConvex A) {ε : ℝ} (hε : 0 ≤ ε) :
    IsHConvex (Metric.cthickening ε A) := fun x hx ↦ by
  obtain ⟨a, ha, hxa_eq⟩ := hAc.exists_infDist_eq_dist hAne x
  have hnear : ∀ y ∈ A, dist x a ≤ dist x y := fun y hy ↦ hxa_eq ▸ Metric.infDist_le_dist_of_mem hy
  have hR_gt : ε < dist x a := not_le.mp fun hle ↦
    hx (Metric.mem_cthickening_of_dist_le x a ε A ha hle)
  have hxa : x ≠ a := fun h ↦ by subst h; rw [dist_self] at hR_gt; linarith
  obtain ⟨u, hu, hA_sub, hbx⟩ := exists_supporting_closedHoroball_of_nearest hA ha hxa hnear
  refine ⟨u, hu, busemann u a + ε, fun y hy ↦ ?_, by linarith⟩
  have hy' := Metric.cthickening_subset_of_subset ε hA_sub hy
  rwa [cthickening_closedHoroball hu (busemann u a) hε, mem_closedHoroball_iff] at hy'
end Horoconvex

/-! ### Properness, Hausdorff closedness, inner/outer radii, and Blaschke selection -/

section ProperAndBlaschke
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- When `E` is finite-dimensional, `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` is a proper
  metric space. -/
instance instProperSpace [FiniteDimensional ℝ E] : ProperSpace (HyperboloidSpace E) where
  isCompact_closedBall p r := by
    by_cases hr : r < 0
    · rw [Metric.closedBall_eq_empty.mpr hr]; exact isCompact_empty
    · push Not at hr
      let f : E → HyperboloidSpace E := fun x ↦ ofHyperboloid (Hyperboloid.parametrization x)
      have hcont : Continuous f := Metric.continuous_iff.mpr fun x ε hε ↦ by
        have hpair : ∀ y : E, -lorentzForm ((f x).toHyperboloid : ℝ × E) (f y).toHyperboloid =
            Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2) - ⟪x, y⟫_ℝ :=
          fun _ ↦ by simp [f, lorentzForm_apply]
        have hcd : Continuous (fun y : E ↦ dist (f x) (f y)) := by
          simp_rw [dist_eq, Hyperboloid.hyperboloidDist_def, hpair]
          exact Real.continuousOn_arcosh.comp_continuous (by fun_prop) fun y ↦ by
            change 1 ≤ Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2) - ⟪x, y⟫_ℝ
            rw [← hpair y, ← cosh_dist]; exact Real.one_le_cosh _
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcd.continuousAt ε hε
        refine ⟨δ, hδ, fun y hy ↦ ?_⟩
        have hdy := hball hy
        rwa [Real.dist_eq, dist_self, sub_zero, abs_of_nonneg dist_nonneg, dist_comm] at hdy
      refine ((isCompact_closedBall (0 : E) (Real.sinh (dist origin p + r))).image
        hcont).of_isClosed_subset isClosed_closedBall fun q hq ↦ ?_
      rw [mem_closedBall] at hq
      refine ⟨(q.toHyperboloid : ℝ × E).2, mem_closedBall_zero_iff.mpr ?_, ext (Prod.ext
        (by rw [toHyperboloid_ofHyperboloid, Hyperboloid.coe_parametrization, ← q.time_sq,
              Real.sqrt_sq q.time_pos.le])
        (by rw [toHyperboloid_ofHyperboloid, Hyperboloid.coe_parametrization]))⟩
      have ht : (q.toHyperboloid : ℝ × E).1 ≤ Real.cosh (dist origin p + r) := by
        rw [← cosh_dist_origin_left, Real.cosh_le_cosh, abs_of_nonneg dist_nonneg,
          abs_of_nonneg (by positivity)]
        exact (dist_triangle origin p q).trans (by rw [dist_comm p q]; linarith)
      exact (sq_le_sq₀ (norm_nonneg _) (Real.sinh_nonneg_iff.mpr (by positivity))).mp
        (by nlinarith [q.time_sq, Real.cosh_sq_sub_sinh_sq (dist origin p + r), q.time_pos])

/-- Horoconvex nonempty compacta form a closed subset in the Hausdorff metric topology. -/
theorem isClosed_setOf_isHConvex :
    IsClosed {K : NonemptyCompacts (HyperboloidSpace E) |
      IsHConvex (K : Set (HyperboloidSpace E))} := by
  rw [← isSeqClosed_iff_isClosed]; intro Kseq K hKseq hlim q hq; rw [Metric.tendsto_nhds] at hlim
  let r : ℝ := Metric.infDist q (K : Set (HyperboloidSpace E))
  have hr_pos : 0 < r := not_le.mp fun hle ↦
    hq ((K.isCompact.isClosed.mem_iff_infDist_zero K.nonempty).mpr
      (le_antisymm hle Metric.infDist_nonneg))
  obtain ⟨n, hn⟩ := (hlim (r / 3) (by positivity)).exists
  have hK_sub : (K : Set (HyperboloidSpace E)) ⊆
      Metric.cthickening (r / 3) (Kseq n : Set (HyperboloidSpace E)) := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx
      (by rwa [dist_comm] : dist K (Kseq n) < r / 3) (edist_ne_top K (Kseq n))
    exact Metric.mem_cthickening_of_dist_le x y (r / 3) _ hy hxy.le
  have hq_not : q ∉ Metric.cthickening (r / 3) (Kseq n : Set (HyperboloidSpace E)) := fun hqmem ↦ by
    obtain ⟨y, hy, hqy⟩ := Metric.infEDist_lt_iff.mp (lt_of_le_of_lt
      (Metric.mem_cthickening_iff.mp hqmem)
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith : r / 3 < r / 2)))
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hqy
    obtain ⟨z, hz, hyz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hy hn (edist_ne_top (Kseq n) K)
    linarith [Metric.infDist_le_dist_of_mem (x := q) hz, dist_triangle q y z]
  obtain ⟨u, hu, c, hsub, hcq⟩ := isHConvex_cthickening (Kseq n).nonempty (Kseq n).isCompact
    (hKseq n) (by positivity : 0 ≤ r / 3) q hq_not
  exact ⟨u, hu, c, fun x hx ↦ hsub x (hK_sub hx), hcq⟩

/-- The **hyperbolic inner radius** (inradius): supremum of radii `r ≥ 0` of inscribed balls. -/
@[expose] noncomputable def innerRadius (A : Set (HyperboloidSpace E)) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ ∃ p, Metric.closedBall p r ⊆ A}

/-- Definitional unfolding of `PaperLib.Geometry.Hyperbolic.HyperboloidSpace.innerRadius`. -/
lemma innerRadius_def (A : Set (HyperboloidSpace E)) :
    innerRadius A = sSup {r : ℝ | 0 ≤ r ∧ ∃ p, Metric.closedBall p r ⊆ A} := rfl

/-- The **hyperbolic outer radius** (circumradius): infimum of radii `r ≥ 0` of enclosing balls. -/
@[expose] noncomputable def outerRadius (A : Set (HyperboloidSpace E)) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ p, A ⊆ Metric.closedBall p r}

/-- Definitional unfolding of `PaperLib.Geometry.Hyperbolic.HyperboloidSpace.outerRadius`. -/
lemma outerRadius_def (A : Set (HyperboloidSpace E)) :
    outerRadius A = sInf {r : ℝ | 0 ≤ r ∧ ∃ p, A ⊆ Metric.closedBall p r} := rfl

/-- `innerRadius A` is always nonnegative. -/
theorem innerRadius_nonneg (A : Set (HyperboloidSpace E)) : 0 ≤ innerRadius A :=
  Real.sSup_nonneg fun _ hr ↦ hr.1

/-- `outerRadius A` is always nonnegative. -/
theorem outerRadius_nonneg (A : Set (HyperboloidSpace E)) : 0 ≤ outerRadius A :=
  Real.sInf_nonneg fun _ hr ↦ hr.1

private lemma bddAbove_innerRadius_set [Nontrivial E] {A : Set (HyperboloidSpace E)}
    (hA : Bornology.IsBounded A) : BddAbove {r : ℝ | 0 ≤ r ∧ ∃ p, Metric.closedBall p r ⊆ A} := by
  obtain ⟨u, hu⟩ := exists_unit (E := E); obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hA
  refine ⟨max C 0, fun r ⟨hr, p, hsub⟩ ↦ ?_⟩
  obtain ⟨q, hd, _⟩ := exists_point_dist_and_busemann hu p r
  have hle : dist p q ≤ C := hC (hsub (mem_closedBall_self hr))
    (hsub (by rw [mem_closedBall, dist_comm, hd, abs_of_nonneg hr]))
  rw [hd, abs_of_nonneg hr] at hle; exact hle.trans (le_max_left _ _)

/-- Monotonicity of `innerRadius` for bounded sets. -/
theorem innerRadius_mono [Nontrivial E] {A B : Set (HyperboloidSpace E)} (hAB : A ⊆ B)
    (hB : Bornology.IsBounded B) : innerRadius A ≤ innerRadius B := by
  by_cases hAne : A.Nonempty
  · obtain ⟨a, ha⟩ := hAne
    exact csSup_le ⟨0, le_rfl, a, by simpa using ha⟩ fun r ⟨hr, p, hsub⟩ ↦
      le_csSup (bddAbove_innerRadius_set hB) ⟨hr, p, hsub.trans hAB⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hAne; subst hAne
    have hempty : {r : ℝ | 0 ≤ r ∧ ∃ p : HyperboloidSpace E, Metric.closedBall p r ⊆ ∅} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_exists]
      exact fun hr p hsub ↦ hsub (mem_closedBall_self hr)
    rw [innerRadius_def, hempty, Real.sSup_empty]; exact innerRadius_nonneg B

/-- Monotonicity of `outerRadius` for bounded sets. -/
theorem outerRadius_mono {A B : Set (HyperboloidSpace E)} (hAB : A ⊆ B)
    (hB : Bornology.IsBounded B) : outerRadius A ≤ outerRadius B := by
  obtain ⟨R, hR⟩ := hB.subset_closedBall origin
  exact le_csInf ⟨max R 0, le_max_right _ _, origin,
    hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩ fun r ⟨hr, p, hsub⟩ ↦
    csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hr, p, hAB.trans hsub⟩

private lemma radius_le_of_closedBall_subset [Nontrivial E] {p q : HyperboloidSpace E}
    {r R : ℝ} (hr : 0 ≤ r) (hsub : Metric.closedBall p r ⊆ Metric.closedBall q R) : r ≤ R := by
  obtain ⟨u, hu⟩ := exists_unit (E := E)
  obtain ⟨p₁, hd₁, hb₁⟩ := exists_point_dist_and_busemann hu p r
  obtain ⟨p₂, hd₂, hb₂⟩ := exists_point_dist_and_busemann hu p (-r)
  have hp₁ : dist p₁ q ≤ R := hsub (by rw [mem_closedBall, dist_comm, hd₁, abs_of_nonneg hr])
  have hp₂ : dist p₂ q ≤ R :=
    hsub (by rw [mem_closedBall, dist_comm, hd₂, abs_neg, abs_of_nonneg hr])
  linarith [(abs_le.mp (abs_busemann_sub_le_dist hu p₁ p₂)).2, dist_triangle p₁ q p₂,
    dist_comm q p₂]

/-- For every bounded subset `A`, `innerRadius A ≤ outerRadius A`. -/
theorem innerRadius_le_outerRadius [Nontrivial E] {A : Set (HyperboloidSpace E)}
    (hA : Bornology.IsBounded A) : innerRadius A ≤ outerRadius A := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall origin
  refine le_csInf ⟨max R 0, le_max_right _ _, origin,
    hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩ fun R₀ ⟨hR₀, q, hq⟩ ↦ ?_
  by_cases hne_in : {r : ℝ | 0 ≤ r ∧ ∃ p, Metric.closedBall p r ⊆ A}.Nonempty
  · exact csSup_le hne_in fun r ⟨hr, _, hp⟩ ↦ radius_le_of_closedBall_subset hr (hp.trans hq)
  · rw [Set.not_nonempty_iff_eq_empty] at hne_in
    rw [innerRadius_def, hne_in, Real.sSup_empty]; exact hR₀

/-- The inner radius of `Metric.closedBall p r` (`0 ≤ r`) is `r`. -/
@[simp, grind =] theorem innerRadius_closedBall [Nontrivial E] (p : HyperboloidSpace E) {r : ℝ}
    (hr : 0 ≤ r) : innerRadius (Metric.closedBall p r) = r :=
  le_antisymm (csSup_le ⟨r, hr, p, Subset.rfl⟩ fun _ ⟨hs, _, hsub⟩ ↦
      radius_le_of_closedBall_subset hs hsub)
    (le_csSup (bddAbove_innerRadius_set isBounded_closedBall) ⟨hr, p, Subset.rfl⟩)

/-- The outer radius of `Metric.closedBall p r` (`0 ≤ r`) is `r`. -/
@[simp, grind =] theorem outerRadius_closedBall [Nontrivial E] (p : HyperboloidSpace E) {r : ℝ}
    (hr : 0 ≤ r) : outerRadius (Metric.closedBall p r) = r :=
  le_antisymm (csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hr, p, Subset.rfl⟩)
    (le_csInf ⟨r, hr, p, Subset.rfl⟩ fun _ ⟨_, _, hsub⟩ ↦ radius_le_of_closedBall_subset hr hsub)

private lemma closedBall_subset_of_isClosed_of_ball_subset {A : Set (HyperboloidSpace E)}
    (hAcl : IsClosed A) {o : HyperboloidSpace E} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball o r ⊆ A) : Metric.closedBall o r ⊆ A := fun x hx ↦ by
  rw [mem_closedBall] at hx
  by_cases hxo : x = o
  · subst hxo; exact hball (mem_ball_self hr)
  · let d : ℝ := dist o x; have hd_pos : 0 < d := dist_pos.mpr (Ne.symm hxo)
    have hsh : 0 < Real.sinh d := Real.sinh_pos_iff.mpr hd_pos
    let v : ℝ × E := (Real.sinh d)⁻¹ •
      ((x.toHyperboloid : ℝ × E) - Real.cosh d • (o.toHyperboloid : ℝ × E))
    have hoc : lorentzForm (o.toHyperboloid : ℝ × E) x.toHyperboloid = -Real.cosh d := by
      linarith [cosh_dist o x]
    have hv_mem : v ∈ Hyperboloid.tangent o.toHyperboloid := by
      rw [Hyperboloid.mem_tangent, ← sub_eq_zero, ← lorentzForm_apply]
      simp only [v, map_smul, map_sub, smul_eq_mul, lorentzForm_self_eq_neg_one, hoc]; ring
    have hvv : lorentzForm v v = 1 := by
      simp only [v, map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul,
        lorentzForm_self_eq_neg_one, lorentzForm_comm (x.toHyperboloid : ℝ × E) _, hoc]
      field_simp [hsh.ne']; linarith [Real.cosh_sq_sub_sinh_sq d]
    have hgx : geodesicLine o ⟨v, hv_mem⟩ hvv d = x := ext (by
      rw [val_geodesicLine]; simp [v, smul_smul, mul_inv_cancel₀ hsh.ne'])
    have hcl : IsClosed ((geodesicLine o ⟨v, hv_mem⟩ hvv) ⁻¹' A) :=
      hAcl.preimage (Metric.isIsometricLine_iff_isometry.mp
        (isIsometricLine_geodesicLine o ⟨v, hv_mem⟩ hvv)).continuous
    have hmem : d ∈ (geodesicLine o ⟨v, hv_mem⟩ hvv) ⁻¹' A := by
      rw [← hcl.closure_eq]
      refine closure_mono (fun t (ht : t ∈ Ioo 0 d) ↦ hball ?_)
        (by rw [closure_Ioo hd_pos.ne]; exact right_mem_Icc.mpr hd_pos.le)
      have hdt := dist_geodesicLine o ⟨v, hv_mem⟩ hvv t 0
      rw [geodesicLine_zero, sub_zero, abs_of_pos ht.1] at hdt
      rw [mem_ball, hdt]; exact ht.2.trans_le (by rwa [dist_comm] at hx)
    rwa [mem_preimage, hgx] at hmem

/-- **Existence of a maximal inscribed ball** for compact `A` with `0 < innerRadius A`. -/
theorem exists_inscribed_closedBall {A : Set (HyperboloidSpace E)}
    (hAc : IsCompact A) (hr : 0 < innerRadius A) :
    ∃ o : HyperboloidSpace E, Metric.closedBall o (innerRadius A) ⊆ A := by
  let ρ : ℝ := innerRadius A
  have hne : {r : ℝ | 0 ≤ r ∧ ∃ p, Metric.closedBall p r ⊆ A}.Nonempty :=
    ne_empty_iff_nonempty.mp fun he ↦ by simp [innerRadius_def, he] at hr
  have hex : ∀ n : ℕ, ∃ p ∈ A, Metric.closedBall p (max 0 (ρ - 1 / (n + 1 : ℝ))) ⊆ A := fun n ↦ by
    obtain ⟨r, ⟨hr0, p, hsub⟩, hrgt⟩ := exists_lt_of_lt_csSup hne
      (show ρ - 1 / (n + 1 : ℝ) < ρ by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])
    exact ⟨p, hsub (mem_closedBall_self hr0),
      (closedBall_subset_closedBall (max_le hr0 hrgt.le)).trans hsub⟩
  choose p hpA hpBall using hex; obtain ⟨o, _, φ, hφ, hlim⟩ := hAc.tendsto_subseq hpA
  refine ⟨o, closedBall_subset_of_isClosed_of_ball_subset hAc.isClosed hr fun y hy ↦ ?_⟩
  rw [mem_ball] at hy
  let δ : ℝ := (ρ - dist y o) / 2; have hδ : 0 < δ := half_pos (sub_pos.mpr hy)
  obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp hlim δ hδ; obtain ⟨k₂, hk₂⟩ := exists_nat_gt δ⁻¹
  let k : ℕ := max k₁ k₂; have hdk : dist (p (φ k)) o < δ := hk₁ k (le_max_left _ _)
  have hinv : 1 / ((φ k : ℝ) + 1) < δ := (div_lt_iff₀ (by positivity)).mpr (by
    have h := mul_lt_mul_of_pos_left (show δ⁻¹ < (φ k : ℝ) + 1 by
      linarith [Nat.cast_le (α := ℝ).mpr ((le_max_right k₁ k₂).trans (hφ.id_le k))]) hδ
    rwa [mul_inv_cancel₀ hδ.ne'] at h)
  refine hpBall (φ k) ((dist_triangle y o (p (φ k))).trans (le_trans ?_ (le_max_right _ _)))
  rw [dist_comm o (p (φ k))]; linarith [show 2 * δ = ρ - dist y o by simp only [δ]; ring]

/-- **Blaschke Selection Theorem for horoconvex domains** with uniform positive inradius bound. -/
theorem blaschke_selection_isHConvex [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ℕ → NonemptyCompacts (HyperboloidSpace E)} {R r₀ : ℝ} (hr₀ : 0 < r₀)
    (hK_hconv : ∀ i, IsHConvex (K i : Set (HyperboloidSpace E)))
    (hK_bdd : ∀ i, (K i : Set (HyperboloidSpace E)) ⊆ Metric.closedBall origin R)
    (hK_inrad : ∀ i, r₀ ≤ innerRadius (K i : Set (HyperboloidSpace E))) :
    ∃ (L : NonemptyCompacts (HyperboloidSpace E)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (K ∘ φ) atTop (nhds L) ∧
      IsHConvex (L : Set (HyperboloidSpace E)) ∧
      r₀ ≤ innerRadius (L : Set (HyperboloidSpace E)) := by
  have hS_comp : IsCompact ({A : NonemptyCompacts (HyperboloidSpace E) |
      (A : Set (HyperboloidSpace E)) ⊆ Metric.closedBall origin R} ∩
      {A | IsHConvex (A : Set (HyperboloidSpace E))}) :=
    (NonemptyCompacts.isCompact_subsets_of_isCompact (isCompact_closedBall origin R)).inter_right
      isClosed_setOf_isHConvex
  obtain ⟨L, hLS, φ, hφ, hlim⟩ := hS_comp.tendsto_subseq (fun i ↦ ⟨hK_bdd i, hK_hconv i⟩)
  refine ⟨L, φ, hφ, hlim, hLS.2, ?_⟩
  have hex_o : ∀ i : ℕ, ∃ o ∈ Metric.closedBall origin R,
      Metric.closedBall o r₀ ⊆ (K (φ i) : Set (HyperboloidSpace E)) := fun i ↦ by
    obtain ⟨o, ho⟩ := exists_inscribed_closedBall (K (φ i)).isCompact
      (lt_of_lt_of_le hr₀ (hK_inrad (φ i)))
    have ho' := (closedBall_subset_closedBall (hK_inrad (φ i))).trans ho
    exact ⟨o, hK_bdd (φ i) (ho' (mem_closedBall_self hr₀.le)), ho'⟩
  choose o ho_bdd ho_ball using hex_o
  obtain ⟨o₀, _, ψ, hψ, hlim_o⟩ := (isCompact_closedBall origin R).tendsto_subseq ho_bdd
  refine le_csSup (bddAbove_innerRadius_set L.isCompact.isBounded) ⟨hr₀.le, o₀,
    closedBall_subset_of_isClosed_of_ball_subset L.isCompact.isClosed hr₀ fun y hy ↦ ?_⟩
  rw [mem_ball] at hy; rw [L.isCompact.isClosed.mem_iff_infDist_zero L.nonempty]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
  rw [zero_add]
  obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp (hlim.comp hψ.tendsto_atTop) ε hε
  obtain ⟨k₂, hk₂⟩ := Metric.tendsto_atTop.mp hlim_o (r₀ - dist y o₀) (by linarith)
  let k : ℕ := max k₁ k₂
  have hyk : y ∈ (K (φ (ψ k)) : Set (HyperboloidSpace E)) := ho_ball (ψ k) (by
    rw [mem_closedBall]
    have : dist (o (ψ k)) o₀ < r₀ - dist y o₀ := hk₂ k (le_max_right _ _)
    linarith [dist_triangle y o₀ (o (ψ k)), dist_comm o₀ (o (ψ k))])
  obtain ⟨z, hz, hyz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hyk (hk₁ k (le_max_left _ _))
    (edist_ne_top (K (φ (ψ k))) L)
  exact (Metric.infDist_le_dist_of_mem hz).trans hyz.le
end ProperAndBlaschke

/-! ### Borisenko–Miquel–Gallego–Reventós inner/outer radius and support-angle bounds -/

section BorisenkoMiquel
private lemma tanh_nonneg_of_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Real.tanh u :=
  Real.tanh_eq_sinh_div_cosh u ▸ div_nonneg (Real.sinh_nonneg_iff.mpr hu) (Real.cosh_pos u).le

private lemma tanh_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.tanh u ≤ u := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos u)]
  let f : ℝ → ℝ := fun x ↦ x * Real.cosh x - Real.sinh x
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt f (x * Real.sinh x) x := fun x _ ↦ by
    have h := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
    rw [show (id * Real.cosh - Real.sinh) = f from rfl] at h
    convert h using 1; simp only [id_eq, one_mul]; ring
  have hfu := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(hderiv x (interior_subset hx)).deriv]
      exact mul_nonneg (interior_subset hx) (Real.sinh_nonneg_iff.mpr (interior_subset hx)))
    (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hu hu
  simp only [f, zero_mul, Real.sinh_zero, sub_zero] at hfu; linarith

/-- Exact Borisenko–Miquel identity for `arcosh (exp ρ)` (`0 ≤ ρ`). -/
theorem arcosh_exp_eq {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Real.arcosh (Real.exp ρ) =
      ρ + Real.log ((1 + Real.sqrt (Real.tanh (ρ / 2))) ^ 2 / (1 + Real.tanh (ρ / 2))) := by
  have ht_nn : 0 ≤ Real.tanh (ρ / 2) := tanh_nonneg_of_nonneg (by positivity)
  apply Real.exp_injective
  rw [Real.exp_arcosh (Real.one_le_exp hρ), Real.exp_add, Real.exp_log (by positivity)]
  have ht_eq : Real.tanh (ρ / 2) = (Real.exp ρ - 1) / (Real.exp ρ + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      div_div_div_cancel_right₀ (two_ne_zero' ℝ),
      div_eq_div_iff (by positivity : Real.exp (ρ / 2) + Real.exp (-(ρ / 2)) ≠ 0) (by positivity)]
    have hmul : Real.exp (ρ / 2) * Real.exp (ρ / 2) = Real.exp ρ := by
      rw [← Real.exp_add]; congr 1; ring
    have hinv : Real.exp (-(ρ / 2)) * Real.exp (ρ / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [← hmul]; linear_combination -2 * Real.exp (ρ / 2) * hinv
  have hden : Real.exp ρ + 1 ≠ 0 := by positivity
  have h1add : 1 + Real.tanh (ρ / 2) = 2 * Real.exp ρ / (Real.exp ρ + 1) := by
    rw [ht_eq]; field_simp [hden]; ring
  have hsqrt : Real.sqrt (Real.tanh (ρ / 2)) * (Real.exp ρ + 1) =
      Real.sqrt (Real.exp ρ ^ 2 - 1) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.exp ρ + 1), ← Real.sqrt_mul ht_nn, ht_eq]
    congr 1; field_simp [hden]; ring
  rw [← hsqrt, h1add]; field_simp [hden, (Real.exp_pos ρ).ne']
  rw [show (1 + Real.sqrt (Real.tanh (ρ / 2))) ^ 2 =
      1 + 2 * Real.sqrt (Real.tanh (ρ / 2)) + Real.tanh (ρ / 2) by
    nlinarith [Real.sq_sqrt ht_nn], ht_eq]
  field_simp [hden]; ring

/-- Sharp Borisenko–Miquel bound `arcosh (exp ρ) < ρ + log 2` for `0 < ρ`. -/
theorem arcosh_exp_lt_add_log_two {ρ : ℝ} (hρ : 0 < ρ) :
    Real.arcosh (Real.exp ρ) < ρ + Real.log 2 := by
  rw [← Real.exp_lt_exp, Real.exp_arcosh (Real.one_le_exp hρ.le), Real.exp_add,
    Real.exp_log two_pos]
  linarith [(Real.sqrt_lt' (Real.exp_pos ρ)).mpr
    (by linarith : Real.exp ρ ^ 2 - 1 < Real.exp ρ ^ 2)]

/-- Linear-plus-square-root bound `arcosh (exp ρ) ≤ ρ + √2 * √ρ` for `0 ≤ ρ`. -/
theorem arcosh_exp_le_linear_sqrt {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Real.arcosh (Real.exp ρ) ≤ ρ + Real.sqrt 2 * Real.sqrt ρ := by
  rw [arcosh_exp_eq hρ]
  have ht_nn : 0 ≤ Real.tanh (ρ / 2) := tanh_nonneg_of_nonneg (by positivity)
  have h1 := Real.log_le_sub_one_of_pos
    (by positivity : 0 < (1 + Real.sqrt (Real.tanh (ρ / 2))) ^ 2 / (1 + Real.tanh (ρ / 2)))
  have h2 : (1 + Real.sqrt (Real.tanh (ρ / 2))) ^ 2 / (1 + Real.tanh (ρ / 2)) - 1 ≤
      2 * Real.sqrt (Real.tanh (ρ / 2)) := by
    rw [show (1 + Real.sqrt (Real.tanh (ρ / 2))) ^ 2 / (1 + Real.tanh (ρ / 2)) - 1 =
        2 * Real.sqrt (Real.tanh (ρ / 2)) / (1 + Real.tanh (ρ / 2)) by
      field_simp [(by positivity : 1 + Real.tanh (ρ / 2) ≠ 0)]; nlinarith [Real.sq_sqrt ht_nn]]
    exact div_le_self (by positivity) (by linarith)
  have heq2 : 2 * Real.sqrt (ρ / 2) = Real.sqrt 2 * Real.sqrt ρ := by
    rw [Real.sqrt_div hρ]; field_simp [(Real.sqrt_pos.mpr two_pos).ne']
    rw [mul_comm, Real.sq_sqrt zero_le_two]
  linarith [Real.sqrt_le_sqrt (tanh_le_self_of_nonneg (show (0 : ℝ) ≤ ρ / 2 by positivity))]
section GeometricBorisenkoMiquel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- **Borisenko–Miquel `cosh`-distance bound**: for compact horoconvex `A` with maximal inscribed
ball `closedBall o (innerRadius A) ⊆ A` (`0 < innerRadius A`), every `p ∈ A` satisfies
`cosh (dist o p) ≤ exp (innerRadius A)`. -/
theorem borisenkoMiquel_cosh_dist_le_exp_innerRadius [Nontrivial E]
    {A : Set (HyperboloidSpace E)} (hAc : IsCompact A) (hA : IsHConvex A)
    {o : HyperboloidSpace E} (hρ : 0 < innerRadius A)
    (hball : Metric.closedBall o (innerRadius A) ⊆ A) {p : HyperboloidSpace E} (hp : p ∈ A) :
    Real.cosh (dist o p) ≤ Real.exp (innerRadius A) := by
  let ρ : ℝ := innerRadius A; by_contra hgt; push Not at hgt
  have hpo : p ≠ o := fun h ↦ by
    subst h; rw [dist_self, Real.cosh_zero] at hgt; exact not_lt_of_ge (Real.one_le_exp hρ.le) hgt
  obtain ⟨L, hqL, hLC, ho0, Li, hqLi, hLCi, hLiL, hLLi⟩ := exists_lorentzIsometry_to_origin o
  let Lmap := lorentzIsometry hqL hLC; let Limap := lorentzIsometry hqLi hLCi
  have hLiL_pt : ∀ z, Limap (Lmap z) = z := fun _ ↦ ext (by simp [Limap, Lmap, hLiL])
  have hLLi_pt : ∀ z, Lmap (Limap z) = z := fun _ ↦ ext (by simp [Limap, Lmap, hLLi])
  let A' : Set (HyperboloidSpace E) := Lmap '' A
  have hA'_hconv := isHConvex_image_lorentzIsometry hqL hLC hqLi hLCi hLiL hLLi hA
  have hball' : Metric.closedBall origin ρ ⊆ A' := fun z hz ↦ ⟨Limap z, hball (by
    rw [mem_closedBall] at hz ⊢; rw [← dist_lorentzIsometry hqL hLC (Limap z) o, ho0]
    change dist (Lmap (Limap z)) origin ≤ ρ; rwa [hLLi_pt]), hLLi_pt z⟩
  let p' : HyperboloidSpace E := Lmap p; let d : ℝ := dist origin p'
  have hd_eq : d = dist o p := by simp only [d, p', ← ho0]; exact dist_lorentzIsometry hqL hLC o p
  have hd_pos : 0 < d := by rw [hd_eq]; exact dist_pos.mpr (Ne.symm hpo)
  obtain ⟨e, he, hp'_val⟩ := exists_unit_polar_of_ne_origin (p := p')
    (fun h ↦ by simp [d, h] at hd_pos)
  let η : ℝ := Real.cosh d - Real.exp ρ; have hη : 0 < η := by linarith [hd_eq ▸ hgt]
  have hshd : 0 < Real.sinh d := Real.sinh_pos_iff.mpr hd_pos
  let α₀ : ℝ := min (1 / 2) (η / (2 * Real.sinh d))
  have hα₀_pos : 0 < α₀ := lt_min (by norm_num) (by positivity)
  let γ : ℝ := Real.log (1 + η / (2 * Real.exp ρ))
  have hγ_pos : 0 < γ :=
    Real.log_pos (by linarith [show (0 : ℝ) < η / (2 * Real.exp ρ) by positivity])
  let s' : ℝ := min (α₀ / 2) (γ / 2)
  have hs'_pos : 0 < s' := lt_min (by positivity) (by positivity)
  have hcs'_lt_one : Real.cosh s' - α₀ * Real.sinh s' < 1 := by
    have h1 := Real.cosh_two_mul (s' / 2); have h2 := Real.sinh_two_mul (s' / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h1 h2
    have hlt : Real.sinh (s' / 2) < α₀ * Real.cosh (s' / 2) := (div_lt_iff₀ (Real.cosh_pos _)).mp
      (by rw [← Real.tanh_eq_sinh_div_cosh]
          linarith [tanh_le_self_of_nonneg (show (0 : ℝ) ≤ s' / 2 by positivity),
            min_le_left (α₀ / 2) (γ / 2)])
    nlinarith [Real.cosh_sq_sub_sinh_sq (s' / 2),
      Real.sinh_pos_iff.mpr (show (0 : ℝ) < s' / 2 by positivity)]
  have hcs'_pos : 0 < Real.cosh s' - α₀ * Real.sinh s' := by
    have hsh_lt : Real.sinh s' < Real.cosh s' := by
      rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-s')]
    nlinarith [Real.sinh_pos_iff.mpr hs'_pos, min_le_left (1 / 2 : ℝ) (η / (2 * Real.sinh d))]
  let δ : ℝ := min (γ / 2) (-Real.log (Real.cosh s' - α₀ * Real.sinh s'))
  have hδ_pos : 0 < δ := lt_min (by positivity) (neg_pos.mpr (Real.log_neg hcs'_pos hcs'_lt_one))
  have hos_mem : (Real.cosh s', Real.sinh s' • e) ∈ hyperboloid E := by
    rw [mem_hyperboloid, minkowskiNormSq_def, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
    exact ⟨Real.cosh_pos s', Real.cosh_sq_sub_sinh_sq s'⟩
  let o_s : HyperboloidSpace E := ofHyperboloid ⟨(Real.cosh s', Real.sinh s' • e), hos_mem⟩
  have hdist_os : dist o_s origin = s' := by
    have h1 := congrArg Real.arcosh (cosh_dist_origin_right o_s)
    rwa [Real.arcosh_cosh dist_nonneg, val_toHyperboloid_ofHyperboloid,
      Real.arcosh_cosh hs'_pos.le] at h1
  have hbigger : Metric.closedBall o_s (ρ + δ) ⊆ A' := fun q hq ↦ by
    by_contra hq_not; obtain ⟨v, hv, c, hA'c, hcq⟩ := hA'_hconv q hq_not
    have hρ_le_c : ρ ≤ c := by
      have h := (closedBall_subset_closedHoroball_iff hv origin hρ.le c).mp
        (hball'.trans fun x hx ↦ hA'c x hx)
      rwa [busemann_origin, zero_add] at h
    have hbp'_le_c : busemann v p' ≤ c := hA'c p' ⟨p, hp, rfl⟩
    have h_os_le : busemann v o_s + (ρ + δ) ≤ c := by
      let α : ℝ := ⟪e, v⟫_ℝ
      have hbos : Real.exp (busemann v o_s) = Real.cosh s' - α * Real.sinh s' := by
        rw [exp_busemann hv]; change Real.cosh s' - ⟪Real.sinh s' • e, v⟫_ℝ = _
        rw [real_inner_smul_left]; ring
      have hbp' : Real.exp (busemann v p') = Real.cosh d - α * Real.sinh d := by
        rw [exp_busemann hv, hp'_val]; simp only [real_inner_smul_left]; ring
      by_cases hα : α₀ ≤ α
      · have hblog : busemann v o_s ≤ Real.log (Real.cosh s' - α₀ * Real.sinh s') := by
          rw [← Real.exp_le_exp, Real.exp_log hcs'_pos, hbos]
          nlinarith [Real.sinh_pos_iff.mpr hs'_pos]
        linarith [min_le_right (γ / 2) (-Real.log (Real.cosh s' - α₀ * Real.sinh s'))]
      · push Not at hα
        have hbos_le : busemann v o_s ≤ s' := by
          have hlip := (abs_le.mp (abs_busemann_sub_le_dist hv o_s origin)).2
          rwa [busemann_origin, sub_zero, hdist_os] at hlip
        have hbp'_ge : Real.exp (ρ + γ) ≤ Real.exp (busemann v p') := by
          rw [hbp', Real.exp_add, Real.exp_log (by positivity),
            show Real.exp ρ * (1 + η / (2 * Real.exp ρ)) = Real.exp ρ + η / 2 by
              field_simp [(Real.exp_pos ρ).ne']]
          nlinarith [(le_div_iff₀ (by positivity : 0 < 2 * Real.sinh d)).mp
            (min_le_right (1 / 2 : ℝ) (η / (2 * Real.sinh d))), hshd]
        linarith [Real.exp_le_exp.mp hbp'_ge, min_le_right (α₀ / 2) (γ / 2),
          min_le_left (γ / 2) (-Real.log (Real.cosh s' - α₀ * Real.sinh s'))]
    exact not_le_of_gt hcq ((closedBall_subset_closedHoroball_iff hv o_s (by positivity) c).mpr
      h_os_le hq)
  have hbiggerA : Metric.closedBall (Limap o_s) (ρ + δ) ⊆ A := fun z hz ↦ by
    obtain ⟨w, hwA, hw_eq⟩ := hbigger (by
      rw [mem_closedBall] at hz ⊢; rw [← dist_lorentzIsometry hqLi hLCi (Lmap z) o_s]
      change dist (Limap (Lmap z)) (Limap o_s) ≤ ρ + δ; rwa [hLiL_pt])
    rwa [← show w = z by simpa [hLiL_pt] using congrArg Limap hw_eq]
  have hle_inrad : ρ + δ ≤ ρ :=
    le_csSup (bddAbove_innerRadius_set hAc.isBounded) ⟨by positivity, Limap o_s, hbiggerA⟩
  linarith

/-- **Borisenko–Miquel distance bound**: `dist o p ≤ arcosh (exp (innerRadius A))`. -/
theorem borisenkoMiquel_dist_le [Nontrivial E]
    {A : Set (HyperboloidSpace E)} (hAc : IsCompact A) (hA : IsHConvex A)
    {o : HyperboloidSpace E} (hρ : 0 < innerRadius A)
    (hball : Metric.closedBall o (innerRadius A) ⊆ A) {p : HyperboloidSpace E} (hp : p ∈ A) :
    dist o p ≤ Real.arcosh (Real.exp (innerRadius A)) := by
  have h1 := (Real.arcosh_le_arcosh (Real.cosh_pos (dist o p)) (Real.exp_pos _)).mpr
    (borisenkoMiquel_cosh_dist_le_exp_innerRadius hAc hA hρ hball hp)
  rwa [Real.arcosh_cosh dist_nonneg] at h1

/-- **Borisenko–Miquel logarithmic excess bound**: `dist o p < innerRadius A + log 2`. -/
theorem borisenkoMiquel_dist_lt_add_log_two [Nontrivial E]
    {A : Set (HyperboloidSpace E)} (hAc : IsCompact A) (hA : IsHConvex A)
    {o : HyperboloidSpace E} (hρ : 0 < innerRadius A)
    (hball : Metric.closedBall o (innerRadius A) ⊆ A) {p : HyperboloidSpace E} (hp : p ∈ A) :
    dist o p < innerRadius A + Real.log 2 :=
  (borisenkoMiquel_dist_le hAc hA hρ hball hp).trans_lt (arcosh_exp_lt_add_log_two hρ)

/-- **Borisenko–Miquel outer-radius bound**: `outerRadius A ≤ 2 * (ρ + √ρ)`. -/
theorem borisenkoMiquel_outerRadius_le [Nontrivial E]
    {A : Set (HyperboloidSpace E)} (hAc : IsCompact A) (hA : IsHConvex A)
    (hρ : 0 < innerRadius A) :
    outerRadius A ≤ 2 * (innerRadius A + Real.sqrt (innerRadius A)) := by
  obtain ⟨o, hball⟩ := exists_inscribed_closedBall hAc hρ
  have hout : outerRadius A ≤ Real.arcosh (Real.exp (innerRadius A)) :=
    csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨Real.arcosh_nonneg (Real.one_le_exp hρ.le), o, fun p hp ↦ by
      rw [mem_closedBall, dist_comm]; exact borisenkoMiquel_dist_le hAc hA hρ hball hp⟩
  have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
  nlinarith [arcosh_exp_le_linear_sqrt hρ.le, Real.sqrt_nonneg (innerRadius A)]
end GeometricBorisenkoMiquel
/-- **Borisenko–Miquel support-angle inequality (analytic form)**: if `0 < r`, `r ≤ d`, and
`cosh d - pPar ≤ exp (-r)`, then `tanh r < √(1 - exp (-2 * r)) ≤ pPar / sinh d`. -/
theorem borisenkoMiquel_support_angle_ge {r d pPar : ℝ} (hr : 0 < r) (hrd : r ≤ d)
    (hpar : Real.cosh d - pPar ≤ Real.exp (-r)) :
    Real.tanh r < Real.sqrt (1 - Real.exp (-2 * r)) ∧
      Real.sqrt (1 - Real.exp (-2 * r)) ≤ pPar / Real.sinh d := by
  have hshd : 0 < Real.sinh d := Real.sinh_pos_iff.mpr (lt_of_lt_of_le hr hrd)
  have hrad_pos : 0 < 1 - Real.exp (-2 * r) := by
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * r < 0)]
  constructor
  · rw [Real.lt_sqrt (tanh_nonneg_of_nonneg hr.le)]
    have ht_eq : Real.tanh r = (1 - Real.exp (-2 * r)) / (1 + Real.exp (-2 * r)) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
        div_div_div_cancel_right₀ (two_ne_zero' ℝ),
        div_eq_div_iff (by positivity : Real.exp r + Real.exp (-r) ≠ 0) (by positivity)]
      have h1 : Real.exp r * Real.exp (-2 * r) = Real.exp (-r) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination 2 * h1
    rw [ht_eq, div_pow, div_lt_iff₀ (by positivity)]
    nlinarith [Real.exp_pos (-2 * r), sq_nonneg (Real.exp (-2 * r))]
  · refine le_trans ?_ (div_le_div_of_nonneg_right (show Real.cosh d - Real.exp (-r) ≤ pPar by
      linarith) hshd.le)
    rw [le_div_iff₀ hshd, ← sq_le_sq₀ (by positivity) (by
      linarith [Real.exp_lt_one_iff.mpr (by linarith : -r < 0), Real.one_le_cosh d]),
      mul_pow, Real.sq_sqrt hrad_pos.le,
      show Real.exp (-2 * r) = Real.exp (-r) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring]
    nlinarith [Real.cosh_sq_sub_sinh_sq d, sq_nonneg (Real.exp (-r) * Real.cosh d - 1)]

/-- **Geometric Borisenko–Miquel support-angle bound**: if `closedBall p r ⊆ closedHoroball u c`
(`0 < r`, `‖u‖ = 1`) and `busemann u q = c`, then for the unit inward horosphere normal
`n := (exp (b_u(q)))⁻¹ • (1, u) - q`, `tanh r < √(1 - exp (-2 * r)) ≤ ⟪proj_q(p), n⟫ / sinh d`. -/
theorem borisenkoMiquel_support_angle_ge_of_subset_closedHoroball
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) {p q : HyperboloidSpace E} {r c : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall p r ⊆ closedHoroball u c) (hq_tan : busemann u q = c) :
    let n : ℝ × E :=
      (Real.exp (busemann u q))⁻¹ • ((1 : ℝ), u) - (q.toHyperboloid : ℝ × E)
    Real.tanh r < Real.sqrt (1 - Real.exp (-2 * r)) ∧
      Real.sqrt (1 - Real.exp (-2 * r)) ≤
        lorentzForm (Hyperboloid.tangentProjection q.toHyperboloid (p.toHyperboloid : ℝ × E) :
          ℝ × E) n / Real.sinh (dist q p) := by
  intro n
  have hbp : busemann u p + r ≤ c := (closedBall_subset_closedHoroball_iff hu p hr.le c).mp hball
  have hrd : r ≤ dist q p := by linarith [(abs_le.mp (abs_busemann_sub_le_dist hu q p)).2]
  have hexp_le : Real.exp (busemann u p) / Real.exp (busemann u q) ≤ Real.exp (-r) := by
    rw [← Real.exp_sub]; exact Real.exp_le_exp.mpr (by linarith)
  have hqn : lorentzForm (q.toHyperboloid : ℝ × E) n = 0 := by
    simp only [n, map_sub, map_smul, smul_eq_mul, lorentzForm_self_eq_neg_one,
      lorentzForm_null_eq_neg_exp_busemann hu q]
    field_simp [(Real.exp_pos (busemann u q)).ne']; ring
  have hpair : lorentzForm
      (Hyperboloid.tangentProjection q.toHyperboloid (p.toHyperboloid : ℝ × E) : ℝ × E) n =
      Real.cosh (dist q p) - Real.exp (busemann u p) / Real.exp (busemann u q) := by
    rw [Hyperboloid.coe_tangentProjection, map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, hqn, mul_zero, add_zero]
    simp only [n, map_sub, map_smul, smul_eq_mul, lorentzForm_null_eq_neg_exp_busemann hu p]
    have hpq : lorentzForm (p.toHyperboloid : ℝ × E) q.toHyperboloid = -Real.cosh (dist q p) := by
      rw [lorentzForm_comm]; linarith [cosh_dist q p]
    rw [hpq]; field_simp [(Real.exp_pos (busemann u q)).ne']; ring
  exact borisenkoMiquel_support_angle_ge hr hrd (by rw [hpair]; linarith)
end BorisenkoMiquel

end PaperLib.Geometry.Hyperbolic.HyperboloidSpace
