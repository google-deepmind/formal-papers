module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Curvilinear Coordinate Diffeomorphisms on the Unit Hypercube

Domain geometry and explicit smooth and real-analytic coordinate transformations on the closed and
open unit hypercubes $[0, 1]^D$ and $(0, 1)^D$ in `EuclideanSpace ℝ (Fin D)`.

## Main declarations

* `PaperLib.Curvilinear.unitHypercube`, `PaperLib.Curvilinear.unitHypercubeOpen`: closed and open
  unit hypercubes with compactness, closedness, convexity, interior, closure, and frontier
  characterizations.
* `PaperLib.Curvilinear.bijOn_Icc_of_strictMonoOn`,
  `PaperLib.Curvilinear.bijOn_Ioo_of_strictMonoOn`,
  `PaperLib.Curvilinear.continuousOn_invFunOn_Icc`,
  `PaperLib.Curvilinear.hasDerivAt_invFunOn_of_hasDerivAt`: one-dimensional monotone bijection,
  inverse continuity, and inverse derivative on $[0, 1]$.
* `PaperLib.Curvilinear.unitCdf`: cumulative distribution map $\xi \mapsto \int_0^\xi p(t)\,dt$
  with differentiability, strict monotonicity, bijectivity, and $C^{n+1}$ regularity.
* `PaperLib.Curvilinear.trigNormConst`, `PaperLib.Curvilinear.trigDensity`,
  `PaperLib.Curvilinear.trigCdf`, `PaperLib.Curvilinear.phaseCosDensity`,
  `PaperLib.Curvilinear.phaseCosCdf`: normalized trigonometric and phase-shifted cosine densities
  and their real-analytic bijective CDFs.
* `PaperLib.Curvilinear.transfiniteMap2D`, `PaperLib.Curvilinear.transfiniteMap2DDet`:
  two-dimensional ruled transfinite interpolation map and Jacobian determinant with positivity,
  global surjectivity and injectivity, closed/open square bijectivity, $C^n$ and analytic
  regularity, and witnesses.

## References

* Vladimir Fanaskov, Tianchi Yu, Alexander Rudikov, Ivan Oseledets, *General Covariance Data
  Augmentation for Neural PDE Solvers*, arXiv:2301.12730 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Filter Topology

namespace PaperLib.Curvilinear

/-! ### Section 1: Unit Hypercube Domains -/

/-- The closed unit hypercube $[0, 1]^D$ in `EuclideanSpace ℝ (Fin D)`. -/
def unitHypercube (D : ℕ) : Set (EuclideanSpace ℝ (Fin D)) :=
  {x | ∀ i : Fin D, x i ∈ Set.Icc (0 : ℝ) 1}

/-- The open unit hypercube $(0, 1)^D$ in `EuclideanSpace ℝ (Fin D)`. -/
def unitHypercubeOpen (D : ℕ) : Set (EuclideanSpace ℝ (Fin D)) :=
  {x | ∀ i : Fin D, x i ∈ Set.Ioo (0 : ℝ) 1}

lemma unitHypercube_def (D : ℕ) :
    unitHypercube D = {x : EuclideanSpace ℝ (Fin D) | ∀ i : Fin D, x i ∈ Set.Icc (0 : ℝ) 1} := by
  rfl

lemma unitHypercubeOpen_def (D : ℕ) :
    unitHypercubeOpen D = {x : EuclideanSpace ℝ (Fin D) | ∀ i : Fin D, x i ∈ Set.Ioo (0 : ℝ) 1} :=
  by rfl

@[simp, grind =]
lemma mem_unitHypercube {D : ℕ} {x : EuclideanSpace ℝ (Fin D)} :
    x ∈ unitHypercube D ↔ ∀ i : Fin D, x i ∈ Set.Icc (0 : ℝ) 1 := by rfl

@[simp, grind =]
lemma mem_unitHypercubeOpen {D : ℕ} {x : EuclideanSpace ℝ (Fin D)} :
    x ∈ unitHypercubeOpen D ↔ ∀ i : Fin D, x i ∈ Set.Ioo (0 : ℝ) 1 := by rfl

/-- The open unit hypercube is contained in the closed unit hypercube. -/
lemma unitHypercubeOpen_subset_unitHypercube (D : ℕ) : unitHypercubeOpen D ⊆ unitHypercube D :=
  fun _ hx i ↦ Set.Ioo_subset_Icc_self (hx i)

private lemma equiv_preimage_univ_pi (D : ℕ) (s : Set ℝ) :
    {x : EuclideanSpace ℝ (Fin D) | ∀ i : Fin D, x i ∈ s} =
      (EuclideanSpace.equiv (Fin D) ℝ).toHomeomorph ⁻¹' Set.pi Set.univ (fun _ : Fin D ↦ s) := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]; rfl

/-- The closed unit hypercube $[0, 1]^D$ is compact. -/
theorem isCompact_unitHypercube (D : ℕ) : IsCompact (unitHypercube D) := by
  rw [unitHypercube_def, equiv_preimage_univ_pi]
  exact (EuclideanSpace.equiv (Fin D) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- The closed unit hypercube $[0, 1]^D$ is closed. -/
theorem isClosed_unitHypercube (D : ℕ) : IsClosed (unitHypercube D) :=
  (isCompact_unitHypercube D).isClosed

/-- The closed unit hypercube $[0, 1]^D$ is convex. -/
theorem convex_unitHypercube (D : ℕ) : Convex ℝ (unitHypercube D) :=
  fun x hx y hy a b ha hb hab i ↦
    ⟨by simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
        add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hy i).1),
     by have hle : a * x i + b * y i ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha) (mul_le_mul_of_nonneg_left (hy i).2 hb)
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_one, hab] using hle⟩

/-- The open unit hypercube $(0, 1)^D$ is open. -/
theorem isOpen_unitHypercubeOpen (D : ℕ) : IsOpen (unitHypercubeOpen D) := by
  rw [unitHypercubeOpen_def, equiv_preimage_univ_pi]
  exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
    (EuclideanSpace.equiv (Fin D) ℝ).toHomeomorph.continuous

/-- The interior of $[0, 1]^D$ is $(0, 1)^D$. -/
theorem interior_unitHypercube (D : ℕ) : interior (unitHypercube D) = unitHypercubeOpen D := by
  rw [unitHypercube_def, unitHypercubeOpen_def, equiv_preimage_univ_pi, equiv_preimage_univ_pi,
    ← (EuclideanSpace.equiv (Fin D) ℝ).toHomeomorph.preimage_interior,
    interior_pi_set Set.finite_univ]
  simp only [interior_Icc]

/-- The closure of $(0, 1)^D$ is $[0, 1]^D$. -/
theorem closure_unitHypercubeOpen (D : ℕ) : closure (unitHypercubeOpen D) = unitHypercube D := by
  rw [unitHypercubeOpen_def, unitHypercube_def, equiv_preimage_univ_pi, equiv_preimage_univ_pi,
    ← (EuclideanSpace.equiv (Fin D) ℝ).toHomeomorph.preimage_closure, closure_pi_set]
  simp only [closure_Ioo (zero_ne_one (α := ℝ))]

/-- The frontier of $[0, 1]^D$ is $[0, 1]^D \setminus (0, 1)^D$. -/
theorem frontier_unitHypercube (D : ℕ) :
    frontier (unitHypercube D) = unitHypercube D \ unitHypercubeOpen D := by
  rw [(isClosed_unitHypercube D).frontier_eq, interior_unitHypercube]

/-- A point lies in $\partial([0, 1]^D)$ iff it is in $[0, 1]^D$ with a coordinate in $\{0, 1\}$. -/
theorem mem_frontier_unitHypercube_iff {D : ℕ} {x : EuclideanSpace ℝ (Fin D)} :
    x ∈ frontier (unitHypercube D) ↔ x ∈ unitHypercube D ∧ ∃ i : Fin D, x i = 0 ∨ x i = 1 := by
  rw [frontier_unitHypercube, Set.mem_sdiff, mem_unitHypercube, mem_unitHypercubeOpen]
  refine ⟨fun ⟨hx, hnot⟩ ↦ ?_, fun ⟨hx, i, hi⟩ ↦ ⟨hx, fun hall ↦ ?_⟩⟩
  · push Not at hnot; obtain ⟨i, hi⟩ := hnot
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hi
    exact ⟨hx, i, hi.imp (fun h0 ↦ le_antisymm h0 (hx i).1) (fun h1 ↦ le_antisymm (hx i).2 h1)⟩
  · rcases hi with h0 | h1
    · exact absurd h0 (hall i).1.ne'
    · exact absurd h1 (hall i).2.ne

/-! ### Section 2: One-Dimensional Monotone Bijections and Unit-Interval CDF Maps -/

/-- A continuous strictly increasing map on $[0, 1]$ fixing $0$ and $1$ is bijective on $[0, 1]$. -/
theorem bijOn_Icc_of_strictMonoOn {y : ℝ → ℝ} (hcont : ContinuousOn y (Set.Icc 0 1))
    (hmono : StrictMonoOn y (Set.Icc 0 1)) (hy0 : y 0 = 0) (hy1 : y 1 = 1) :
    Set.BijOn y (Set.Icc 0 1) (Set.Icc 0 1) :=
  ⟨fun _ hx ↦ ⟨hy0 ▸ hmono.monotoneOn (by norm_num) hx hx.1,
      hy1 ▸ hmono.monotoneOn hx (by norm_num) hx.2⟩,
    hmono.injOn, fun _ ht ↦ intermediate_value_Icc zero_le_one hcont (by simpa [hy0, hy1] using ht)⟩

/-- A continuous strictly increasing map on $[0, 1]$ fixing $0$ and $1$ is bijective on $(0, 1)$. -/
theorem bijOn_Ioo_of_strictMonoOn {y : ℝ → ℝ} (hcont : ContinuousOn y (Set.Icc 0 1))
    (hmono : StrictMonoOn y (Set.Icc 0 1)) (hy0 : y 0 = 0) (hy1 : y 1 = 1) :
    Set.BijOn y (Set.Ioo 0 1) (Set.Ioo 0 1) := by
  refine ⟨fun _ hx ↦ ⟨hy0 ▸ hmono (by norm_num) (Set.Ioo_subset_Icc_self hx) hx.1,
      hy1 ▸ hmono (Set.Ioo_subset_Icc_self hx) (by norm_num) hx.2⟩,
    hmono.injOn.mono Set.Ioo_subset_Icc_self, fun t ht ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ :=
    (bijOn_Icc_of_strictMonoOn hcont hmono hy0 hy1).surjOn (Set.Ioo_subset_Icc_self ht)
  exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun h0 ↦ by rw [← h0, hy0] at ht; exact lt_irrefl 0 ht.1,
    lt_of_le_of_ne hx.2 fun h1 ↦ by rw [h1, hy1] at ht; exact lt_irrefl 1 ht.2⟩, rfl⟩

/-- Any right inverse $z$ preserving $[0, 1]$ of a continuous bijection $y$ of $[0, 1]$ is
continuous on $[0, 1]$. -/
theorem continuousOn_invFunOn_Icc {y z : ℝ → ℝ} (hcont : ContinuousOn y (Set.Icc 0 1))
    (hbij : Set.BijOn y (Set.Icc 0 1) (Set.Icc 0 1))
    (hz_maps : Set.MapsTo z (Set.Icc 0 1) (Set.Icc 0 1)) (hyz : Set.RightInvOn z y (Set.Icc 0 1)) :
    ContinuousOn z (Set.Icc 0 1) := by
  have he : Continuous hbij.equiv :=
    (continuousOn_iff_continuous_domRestrict.mp hcont).subtype_mk fun x ↦ hbij.mapsTo x.property
  have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let h : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1 := he.homeoOfEquivCompactToT2
  rw [continuousOn_iff_continuous_domRestrict,
    show (Set.Icc (0 : ℝ) 1).domRestrict z = Subtype.val ∘ h.symm from funext fun t ↦
      (hbij.injOn (h.symm t).property (hz_maps t.property)
        ((congrArg Subtype.val (h.apply_symm_apply t)).trans (hyz t.property).symm)).symm]
  exact continuous_subtypeVal.comp h.symm.continuous

/-- Derivative of a one-dimensional inverse $z$ of a continuous strictly monotone map $y$ on
$[0, 1]$ at an interior image point. -/
theorem hasDerivAt_invFunOn_of_hasDerivAt {y z : ℝ → ℝ} {x y' : ℝ}
    (hcont : ContinuousOn y (Set.Icc 0 1)) (hmono : StrictMonoOn y (Set.Icc 0 1))
    (hy0 : y 0 = 0) (hy1 : y 1 = 1) (hz_maps : Set.MapsTo z (Set.Icc 0 1) (Set.Icc 0 1))
    (hyz : Set.RightInvOn z y (Set.Icc 0 1)) (hx : x ∈ Set.Icc 0 1) (hzx : z x ∈ Set.Ioo 0 1)
    (hy' : HasDerivAt y y' (z x)) (hy'_ne : y' ≠ 0) : HasDerivAt z y'⁻¹ x := by
  have hz_cont := continuousOn_invFunOn_Icc hcont
    (bijOn_Icc_of_strictMonoOn hcont hmono hy0 hy1) hz_maps hyz
  have hx_open : x ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [← hyz hx]; exact (bijOn_Ioo_of_strictMonoOn hcont hmono hy0 hy1).mapsTo hzx
  have hnhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx_open.1 hx_open.2
  exact hy'.of_local_left_inverse (hz_cont.continuousAt hnhds) hy'_ne
    (Filter.eventually_of_mem hnhds fun _ ht ↦ hyz ht)

/-- Cumulative distribution map $\xi \mapsto \int_0^\xi p(t)\,dt$ of a density $p$. -/
noncomputable def unitCdf (p : ℝ → ℝ) (ξ : ℝ) : ℝ := ∫ t in (0 : ℝ)..ξ, p t

lemma unitCdf_def (p : ℝ → ℝ) (ξ : ℝ) : unitCdf p ξ = ∫ t in (0 : ℝ)..ξ, p t := by rfl

@[simp, grind =]
lemma unitCdf_zero (p : ℝ → ℝ) : unitCdf p 0 = 0 := intervalIntegral.integral_same

/-- If $\int_0^1 p(t)\,dt = 1$, then `unitCdf p 1 = 1`. -/
lemma unitCdf_one_eq_one {p : ℝ → ℝ} (hp : ∫ t in (0 : ℝ)..1, p t = 1) : unitCdf p 1 = 1 := hp

/-- Fundamental theorem of calculus for `unitCdf p` at a continuity point of a locally integrable
density $p$. -/
theorem hasDerivAt_unitCdf_of_continuousAt {p : ℝ → ℝ} {ξ : ℝ}
    (hloc : MeasureTheory.LocallyIntegrable p MeasureTheory.volume) (hcont : ContinuousAt p ξ) :
    HasDerivAt (unitCdf p) (p ξ) ξ := by
  obtain ⟨s, hs, hInt⟩ := hloc ξ
  exact intervalIntegral.integral_hasDerivAt_right
    (hloc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    ⟨s, hs, hInt.aestronglyMeasurable⟩ hcont

/-- Fundamental theorem of calculus for `unitCdf p` when $p$ is globally continuous. -/
theorem hasDerivAt_unitCdf {p : ℝ → ℝ} (hp : Continuous p) (ξ : ℝ) :
    HasDerivAt (unitCdf p) (p ξ) ξ :=
  hasDerivAt_unitCdf_of_continuousAt hp.locallyIntegrable hp.continuousAt

/-- Derivative of `unitCdf p` for a globally continuous density $p$. -/
theorem deriv_unitCdf {p : ℝ → ℝ} (hp : Continuous p) (ξ : ℝ) : deriv (unitCdf p) ξ = p ξ :=
  (hasDerivAt_unitCdf hp ξ).deriv

/-- Continuity of `unitCdf p` on $[0, 1]$ when $p$ is continuous on $[0, 1]$. -/
theorem continuousOn_unitCdf {p : ℝ → ℝ} (hp : ContinuousOn p (Set.Icc 0 1)) :
    ContinuousOn (unitCdf p) (Set.Icc 0 1) := by
  have h1 : IntervalIntegrable p MeasureTheory.volume 0 1 :=
    (hp.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hcont := intervalIntegral.continuousOn_primitive_interval' h1
    (by norm_num : (0 : ℝ) ∈ Set.uIcc 0 1)
  rwa [Set.uIcc_of_le zero_le_one] at hcont

/-- Strict monotonicity of `unitCdf p` on $[0, 1]$ for a continuous density positive on $(0, 1)$. -/
theorem strictMonoOn_unitCdf {p : ℝ → ℝ} (hp : ContinuousOn p (Set.Icc 0 1))
    (hpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < p t) : StrictMonoOn (unitCdf p) (Set.Icc 0 1) := by
  have hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p t := fun t ht ↦ by
    have : (𝓝[Set.Ioo (0 : ℝ) 1] t).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo (zero_ne_one (α := ℝ))])
    exact ge_of_tendsto ((hp t ht).mono_left (nhdsWithin_mono t Set.Ioo_subset_Icc_self))
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hpos s hs).le)
  intro a ha b hb hab
  have hia : IntervalIntegrable p MeasureTheory.volume 0 a :=
    (hp.mono (by rw [Set.uIcc_of_le ha.1]; exact Set.Icc_subset_Icc_right ha.2)).intervalIntegrable
  have hiab : IntervalIntegrable p MeasureTheory.volume a b :=
    (hp.mono (by rw [Set.uIcc_of_le hab.le]; exact Set.Icc_subset_Icc ha.1 hb.2)).intervalIntegrable
  have hsplit : unitCdf p a + ∫ t in a..b, p t = unitCdf p b :=
    intervalIntegral.integral_add_adjacent_intervals hia hiab
  have hpos_int : 0 < ∫ t in a..b, p t :=
    intervalIntegral.integral_pos hab (hp.mono (Set.Icc_subset_Icc ha.1 hb.2))
      (fun t ht ↦ hnonneg t ⟨ha.1.trans ht.1.le, ht.2.trans hb.2⟩)
      ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, hpos _ ⟨by linarith [ha.1], by linarith [hb.2]⟩⟩
  linarith

section UnitCdfBij
variable {p : ℝ → ℝ} (hp : ContinuousOn p (Set.Icc 0 1))
  (hpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < p t) (hnorm : ∫ t in (0 : ℝ)..1, p t = 1)
include hp hpos hnorm

/-- Bijectivity of `unitCdf p` on $[0, 1]$ for a normalized positive continuous density. -/
theorem bijOn_unitCdf_Icc : Set.BijOn (unitCdf p) (Set.Icc 0 1) (Set.Icc 0 1) :=
  bijOn_Icc_of_strictMonoOn (continuousOn_unitCdf hp) (strictMonoOn_unitCdf hp hpos)
    (unitCdf_zero p) (unitCdf_one_eq_one hnorm)

/-- Bijectivity of `unitCdf p` on $(0, 1)$ for a normalized positive continuous density. -/
theorem bijOn_unitCdf_Ioo : Set.BijOn (unitCdf p) (Set.Ioo 0 1) (Set.Ioo 0 1) :=
  bijOn_Ioo_of_strictMonoOn (continuousOn_unitCdf hp) (strictMonoOn_unitCdf hp hpos)
    (unitCdf_zero p) (unitCdf_one_eq_one hnorm)

/-- `unitCdf p` maps $[0, 1]$ into $[0, 1]$ for a normalized positive continuous density. -/
theorem mapsTo_unitCdf_Icc : Set.MapsTo (unitCdf p) (Set.Icc 0 1) (Set.Icc 0 1) :=
  (bijOn_unitCdf_Icc hp hpos hnorm).mapsTo

/-- `unitCdf p` maps $(0, 1)$ into $(0, 1)$ for a normalized positive continuous density. -/
theorem mapsTo_unitCdf_Ioo : Set.MapsTo (unitCdf p) (Set.Ioo 0 1) (Set.Ioo 0 1) :=
  (bijOn_unitCdf_Ioo hp hpos hnorm).mapsTo
end UnitCdfBij

/-- Higher-order smoothness: if $p$ is $C^n$ ($n \in \mathbb{N} \cup \{\infty\}$), then
`unitCdf p` is $C^{n+1}$. -/
theorem contDiff_unitCdf {p : ℝ → ℝ} {n : ℕ∞} (hp : ContDiff ℝ (n : WithTop ℕ∞) p) :
    ContDiff ℝ ((n : WithTop ℕ∞) + 1) (unitCdf p) := by
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun ξ ↦ (hasDerivAt_unitCdf hp.continuous ξ).differentiableAt,
    fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
  rwa [show deriv (unitCdf p) = p from funext (deriv_unitCdf hp.continuous)]

/-! ### Section 3: Normalized Trigonometric Density and Analytic CDF -/

private lemma neg_abs_le_mul_of_abs_le_one (a : ℝ) {x : ℝ} (hx : |x| ≤ 1) : -|a| ≤ a * x :=
  (abs_le.mp <| by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg a) hx).1

private lemma two_pi_nat_succ_ne_zero (n : ℕ) : 2 * Real.pi * ((n + 1 : ℕ) : ℝ) ≠ 0 := by
  positivity

private lemma bijOn_Icc_Ioo_of_hasDerivAt_strictMono {f f' : ℝ → ℝ}
    (hd : ∀ ξ, HasDerivAt f (f' ξ) ξ) (hmono : StrictMono f) (h0 : f 0 = 0) (h1 : f 1 = 1) :
    Set.BijOn f (Set.Icc 0 1) (Set.Icc 0 1) ∧ Set.BijOn f (Set.Ioo 0 1) (Set.Ioo 0 1) :=
  have hc := (continuous_iff_continuousAt.mpr fun ξ ↦ (hd ξ).continuousAt).continuousOn
  ⟨bijOn_Icc_of_strictMonoOn hc (hmono.strictMonoOn _) h0 h1,
    bijOn_Ioo_of_strictMonoOn hc (hmono.strictMonoOn _) h0 h1⟩

section Trig

variable {N : ℕ} (c d : Fin N → ℝ)

/-- Normalization constant $\sum_{k=0}^{N-1} (|c_k| + |d_k|) + \beta$. -/
def trigNormConst (β : ℝ) : ℝ := ∑ k : Fin N, (|c k| + |d k|) + β

/-- Normalized trigonometric probability density on $[0, 1]$. -/
noncomputable def trigDensity (β ξ : ℝ) : ℝ :=
  1 + (∑ k : Fin N, (c k * Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ξ) +
    d k * Real.sin (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ξ))) / trigNormConst c d β

/-- Closed-form analytic cumulative distribution function of `trigDensity c d β`. -/
noncomputable def trigCdf (β ξ : ℝ) : ℝ :=
  ξ + (∑ k : Fin N, (c k * Real.sin (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ξ) +
    d k * (1 - Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ξ))) /
      (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ))) / trigNormConst c d β

lemma trigNormConst_def (β : ℝ) :
    trigNormConst c d β = ∑ k : Fin N, (|c k| + |d k|) + β := by rfl

lemma trigDensity_def (β ξ : ℝ) : trigDensity c d β ξ =
    1 + (∑ k : Fin N, (c k * Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ξ) +
      d k * Real.sin (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ξ))) / trigNormConst c d β := by rfl

lemma trigCdf_def (β ξ : ℝ) : trigCdf c d β ξ =
    ξ + (∑ k : Fin N, (c k * Real.sin (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ξ) +
      d k * (1 - Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ξ))) /
        (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ))) / trigNormConst c d β := by rfl

/-- Positivity of `trigNormConst c d β` when $\beta > 0$. -/
theorem trigNormConst_pos {β : ℝ} (hβ : 0 < β) : 0 < trigNormConst c d β := by
  have : 0 ≤ ∑ k : Fin N, (|c k| + |d k|) :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  linarith [trigNormConst_def c d β]

/-- Uniform lower bound $\beta / C \le \mathrm{trigDensity}(c, d, \beta, \xi)$ for $\beta > 0$. -/
theorem trigDensity_lower_bound {β : ℝ} (hβ : 0 < β) (ξ : ℝ) :
    β / trigNormConst c d β ≤ trigDensity c d β ξ := by
  have hC := trigNormConst_pos c d hβ
  have hsum : -(∑ k : Fin N, (|c k| + |d k|)) ≤
      ∑ k : Fin N, (c k * Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ξ) +
        d k * Real.sin (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ξ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun k _ ↦ by
      have hc := neg_abs_le_mul_of_abs_le_one (c k)
        (Real.abs_cos_le_one (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ξ))
      have hd := neg_abs_le_mul_of_abs_le_one (d k)
        (Real.abs_sin_le_one (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ξ))
      linarith
  rw [trigDensity_def, one_add_div hC.ne']
  exact div_le_div_of_nonneg_right (by rw [trigNormConst_def]; linarith) hC.le

/-- Strict positivity of `trigDensity c d β` everywhere on $\mathbb{R}$ when $\beta > 0$. -/
theorem trigDensity_pos {β : ℝ} (hβ : 0 < β) (ξ : ℝ) : 0 < trigDensity c d β ξ :=
  lt_of_lt_of_le (div_pos hβ (trigNormConst_pos c d hβ)) (trigDensity_lower_bound c d hβ ξ)

/-- Exact derivative of `trigCdf c d β` is `trigDensity c d β`. -/
theorem hasDerivAt_trigCdf (β ξ : ℝ) : HasDerivAt (trigCdf c d β) (trigDensity c d β ξ) ξ := by
  have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin N))) ↦ show
      HasDerivAt (fun x ↦ (c k * Real.sin (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * x) +
        d k * (1 - Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * x))) /
          (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ)))
        (c k * Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ξ) +
          d k * Real.sin (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ξ)) ξ from by
    set ω : ℝ := 2 * Real.pi * ((k.val + 1 : ℕ) : ℝ)
    have hω : ω ≠ 0 := two_pi_nat_succ_ne_zero k.val
    have hlin : HasDerivAt (fun x ↦ ω * x) ω ξ := by simpa using (hasDerivAt_id ξ).const_mul ω
    have hsin : HasDerivAt (fun x ↦ Real.sin (ω * x)) (Real.cos (ω * ξ) * ω) ξ :=
      (Real.hasDerivAt_sin (ω * ξ)).comp ξ hlin
    have hcos : HasDerivAt (fun x ↦ 1 - Real.cos (ω * x)) (Real.sin (ω * ξ) * ω) ξ := by
      simpa using ((Real.hasDerivAt_cos (ω * ξ)).comp ξ hlin).const_sub (1 : ℝ)
    convert ((hsin.const_mul (c k)).fun_add (hcos.const_mul (d k))).div_const ω using 1
    field_simp [hω]
  exact (hasDerivAt_id ξ).fun_add (hsum.div_const (trigNormConst c d β))

/-- `deriv (trigCdf c d β) ξ = trigDensity c d β ξ`. -/
theorem deriv_trigCdf (β ξ : ℝ) : deriv (trigCdf c d β) ξ = trigDensity c d β ξ :=
  (hasDerivAt_trigCdf c d β ξ).deriv

@[simp, grind =]
theorem trigCdf_zero (β : ℝ) : trigCdf c d β 0 = 0 := by simp [trigCdf_def]

@[simp, grind =]
theorem trigCdf_one (β : ℝ) : trigCdf c d β 1 = 1 := by
  rw [trigCdf_def, Finset.sum_eq_zero fun k _ ↦ ?_, zero_div, add_zero]
  have harg : 2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * 1 =
      0 + ((k.val + 1 : ℕ) : ℝ) * (2 * Real.pi) := by ring
  rw [harg, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]; simp

/-- `trigCdf c d β` coincides with `unitCdf (trigDensity c d β)`. -/
theorem trigCdf_eq_unitCdf (β ξ : ℝ) : trigCdf c d β ξ = unitCdf (trigDensity c d β) ξ := by
  have hcont : Continuous (trigDensity c d β) := by unfold trigDensity; fun_prop
  rw [unitCdf_def, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_trigCdf c d β x) (hcont.intervalIntegrable 0 ξ), trigCdf_zero, sub_zero]

/-- `trigCdf c d β` is strictly increasing on $\mathbb{R}$ when $\beta > 0$. -/
theorem strictMono_trigCdf {β : ℝ} (hβ : 0 < β) : StrictMono (trigCdf c d β) :=
  strictMono_of_deriv_pos fun ξ ↦ by rw [deriv_trigCdf]; exact trigDensity_pos c d hβ ξ

/-- `trigCdf c d β` maps $[0, 1]$ bijectively onto $[0, 1]$ when $\beta > 0$. -/
theorem bijOn_trigCdf_Icc {β : ℝ} (hβ : 0 < β) :
    Set.BijOn (trigCdf c d β) (Set.Icc 0 1) (Set.Icc 0 1) :=
  (bijOn_Icc_Ioo_of_hasDerivAt_strictMono (hasDerivAt_trigCdf c d β)
    (strictMono_trigCdf c d hβ) (trigCdf_zero c d β) (trigCdf_one c d β)).1

/-- `trigCdf c d β` maps $(0, 1)$ bijectively onto $(0, 1)$ when $\beta > 0$. -/
theorem bijOn_trigCdf_Ioo {β : ℝ} (hβ : 0 < β) :
    Set.BijOn (trigCdf c d β) (Set.Ioo 0 1) (Set.Ioo 0 1) :=
  (bijOn_Icc_Ioo_of_hasDerivAt_strictMono (hasDerivAt_trigCdf c d β)
    (strictMono_trigCdf c d hβ) (trigCdf_zero c d β) (trigCdf_one c d β)).2

/-- Global real-analyticity of `trigCdf c d β`. -/
theorem analyticOnNhd_trigCdf (β : ℝ) : AnalyticOnNhd ℝ (trigCdf c d β) Set.univ := fun ξ _ ↦ by
  unfold trigCdf
  simp_rw [div_eq_mul_inv (b := trigNormConst c d β)]
  refine analyticAt_id.fun_add ((Finset.analyticAt_fun_sum _ fun k _ ↦ ?_).fun_mul analyticAt_const)
  have hlin : AnalyticAt ℝ (fun x ↦ 2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * x) ξ :=
    analyticAt_const.fun_mul analyticAt_id
  exact ((analyticAt_const.fun_mul (Real.analyticAt_sin.comp hlin)).fun_add
    (analyticAt_const.fun_mul (analyticAt_const.fun_sub (Real.analyticAt_cos.comp hlin)))).div
    analyticAt_const (two_pi_nat_succ_ne_zero k.val)

/-- `trigCdf c d β` is smooth (and real-analytic) on $\mathbb{R}$. -/
theorem contDiff_trigCdf (β : ℝ) : ContDiff ℝ ⊤ (trigCdf c d β) :=
  (analyticOnNhd_trigCdf c d β).contDiff

end Trig

/-! ### Section 4: Phase-Shifted Cosine Density and Analytic CDF -/

section PhaseCos

variable {N : ℕ}

/-- Phase-shifted cosine probability density on $[0, 1]$. -/
noncomputable def phaseCosDensity (β : ℝ) (c φ : Fin N → ℝ) (ξ : ℝ) : ℝ :=
  (β + ∑ k : Fin N, c k * Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ξ + φ k)) / β

/-- Closed-form analytic cumulative distribution function of `phaseCosDensity β c φ`. -/
noncomputable def phaseCosCdf (β : ℝ) (c φ : Fin N → ℝ) (ξ : ℝ) : ℝ :=
  ξ + (∑ k : Fin N, c k / (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ)) *
    (Real.sin (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ξ + φ k) - Real.sin (φ k))) / β

lemma phaseCosDensity_def (β : ℝ) (c φ : Fin N → ℝ) (ξ : ℝ) : phaseCosDensity β c φ ξ =
    (β + ∑ k : Fin N, c k * Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ξ + φ k)) / β := by rfl

lemma phaseCosCdf_def (β : ℝ) (c φ : Fin N → ℝ) (ξ : ℝ) : phaseCosCdf β c φ ξ =
    ξ + (∑ k : Fin N, c k / (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ)) *
      (Real.sin (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ξ + φ k) - Real.sin (φ k))) / β := by rfl

/-- Uniform lower bound $(\beta - \sum_k |c_k|) / \beta \le \mathrm{phaseCosDensity}(\beta, c,
\varphi, \xi)$ for $\beta > 0$. -/
theorem phaseCosDensity_lower_bound {β : ℝ} (hβ : 0 < β) (c φ : Fin N → ℝ) (ξ : ℝ) :
    (β - ∑ k : Fin N, |c k|) / β ≤ phaseCosDensity β c φ ξ := by
  have hsum : -(∑ k : Fin N, |c k|) ≤
      ∑ k : Fin N, c k * Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ξ + φ k) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun k _ ↦ neg_abs_le_mul_of_abs_le_one (c k) (Real.abs_cos_le_one _)
  rw [phaseCosDensity_def]; exact div_le_div_of_nonneg_right (by linarith) hβ.le

/-- Exact derivative of `phaseCosCdf β c φ` is `phaseCosDensity β c φ` when $\beta \ne 0$. -/
theorem hasDerivAt_phaseCosCdf {β : ℝ} (hβ : β ≠ 0) (c φ : Fin N → ℝ) (ξ : ℝ) :
    HasDerivAt (phaseCosCdf β c φ) (phaseCosDensity β c φ ξ) ξ := by
  have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin N))) ↦ show
      HasDerivAt (fun x ↦ c k / (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ)) *
        (Real.sin (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * x + φ k) - Real.sin (φ k)))
        (c k * Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ξ + φ k)) ξ from by
    set ω : ℝ := 2 * Real.pi * ((k.val + 1 : ℕ) : ℝ)
    have hω : ω ≠ 0 := two_pi_nat_succ_ne_zero k.val
    have hlin : HasDerivAt (fun x ↦ ω * x + φ k) ω ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul ω).add_const (φ k)
    have hsin : HasDerivAt (fun x ↦ Real.sin (ω * x + φ k) - Real.sin (φ k))
        (Real.cos (ω * ξ + φ k) * ω) ξ := by
      simpa using ((Real.hasDerivAt_sin (ω * ξ + φ k)).comp ξ hlin).sub_const (Real.sin (φ k))
    convert hsin.const_mul (c k / ω) using 1
    field_simp [hω]
  have hcomb : HasDerivAt (phaseCosCdf β c φ)
      (1 + (∑ k : Fin N, c k * Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ξ + φ k)) / β) ξ :=
    (hasDerivAt_id ξ).fun_add (hsum.div_const β)
  rwa [← div_self hβ, ← add_div] at hcomb

/-- `deriv (phaseCosCdf β c φ) ξ = phaseCosDensity β c φ ξ` when $\beta \ne 0$. -/
theorem deriv_phaseCosCdf {β : ℝ} (hβ : β ≠ 0) (c φ : Fin N → ℝ) (ξ : ℝ) :
    deriv (phaseCosCdf β c φ) ξ = phaseCosDensity β c φ ξ :=
  (hasDerivAt_phaseCosCdf hβ c φ ξ).deriv

@[simp, grind =]
theorem phaseCosCdf_zero (β : ℝ) (c φ : Fin N → ℝ) : phaseCosCdf β c φ 0 = 0 := by
  simp [phaseCosCdf_def]

@[simp, grind =]
theorem phaseCosCdf_one (β : ℝ) (c φ : Fin N → ℝ) : phaseCosCdf β c φ 1 = 1 := by
  rw [phaseCosCdf_def, Finset.sum_eq_zero fun k _ ↦ ?_, zero_div, add_zero]
  have harg : 2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * 1 + φ k =
      φ k + ((k.val + 1 : ℕ) : ℝ) * (2 * Real.pi) := by ring
  rw [harg, Real.sin_add_nat_mul_two_pi]; ring

/-- `phaseCosCdf β c φ` coincides with `unitCdf (phaseCosDensity β c φ)` when $\beta \ne 0$. -/
theorem phaseCosCdf_eq_unitCdf {β : ℝ} (hβ : β ≠ 0) (c φ : Fin N → ℝ) (ξ : ℝ) :
    phaseCosCdf β c φ ξ = unitCdf (phaseCosDensity β c φ) ξ := by
  have hcont : Continuous (phaseCosDensity β c φ) := by unfold phaseCosDensity; fun_prop
  rw [unitCdf_def, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_phaseCosCdf hβ c φ x) (hcont.intervalIntegrable 0 ξ),
    phaseCosCdf_zero, sub_zero]

section PhaseCosPos
variable {β : ℝ} {c : Fin N → ℝ} (hβ : ∑ k : Fin N, |c k| < β) (φ : Fin N → ℝ)
include hβ

/-- Strict positivity of `phaseCosDensity β c φ` when $\sum_k |c_k| < \beta$. -/
theorem phaseCosDensity_pos (ξ : ℝ) : 0 < phaseCosDensity β c φ ξ :=
  have hβ_pos : 0 < β := lt_of_le_of_lt (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hβ
  lt_of_lt_of_le (div_pos (sub_pos.mpr hβ) hβ_pos) (phaseCosDensity_lower_bound hβ_pos c φ ξ)

/-- `phaseCosCdf β c φ` is strictly increasing on $\mathbb{R}$ when $\sum_k |c_k| < \beta$. -/
theorem strictMono_phaseCosCdf : StrictMono (phaseCosCdf β c φ) :=
  strictMono_of_deriv_pos fun ξ ↦ by
    rw [deriv_phaseCosCdf (lt_of_le_of_lt (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hβ).ne']
    exact phaseCosDensity_pos hβ φ ξ

/-- `phaseCosCdf β c φ` maps $[0, 1]$ bijectively onto $[0, 1]$ when $\sum_k |c_k| < \beta$. -/
theorem bijOn_phaseCosCdf_Icc : Set.BijOn (phaseCosCdf β c φ) (Set.Icc 0 1) (Set.Icc 0 1) :=
  (bijOn_Icc_Ioo_of_hasDerivAt_strictMono
    (hasDerivAt_phaseCosCdf (lt_of_le_of_lt (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hβ).ne' c φ)
    (strictMono_phaseCosCdf hβ φ) (phaseCosCdf_zero β c φ) (phaseCosCdf_one β c φ)).1

/-- `phaseCosCdf β c φ` maps $(0, 1)$ bijectively onto $(0, 1)$ when $\sum_k |c_k| < \beta$. -/
theorem bijOn_phaseCosCdf_Ioo : Set.BijOn (phaseCosCdf β c φ) (Set.Ioo 0 1) (Set.Ioo 0 1) :=
  (bijOn_Icc_Ioo_of_hasDerivAt_strictMono
    (hasDerivAt_phaseCosCdf (lt_of_le_of_lt (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hβ).ne' c φ)
    (strictMono_phaseCosCdf hβ φ) (phaseCosCdf_zero β c φ) (phaseCosCdf_one β c φ)).2
end PhaseCosPos

/-- Global real-analyticity of `phaseCosCdf β c φ`. -/
theorem analyticOnNhd_phaseCosCdf (β : ℝ) (c φ : Fin N → ℝ) :
    AnalyticOnNhd ℝ (phaseCosCdf β c φ) Set.univ := fun ξ _ ↦ by
  unfold phaseCosCdf
  simp_rw [div_eq_mul_inv (b := β)]
  refine analyticAt_id.fun_add ((Finset.analyticAt_fun_sum _ fun k _ ↦ ?_).fun_mul analyticAt_const)
  have hlin : AnalyticAt ℝ (fun x ↦ 2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * x + φ k) ξ :=
    (analyticAt_const.fun_mul analyticAt_id).fun_add analyticAt_const
  exact analyticAt_const.fun_mul ((Real.analyticAt_sin.comp hlin).fun_sub analyticAt_const)

/-- `phaseCosCdf β c φ` is smooth (and real-analytic) on $\mathbb{R}$. -/
theorem contDiff_phaseCosCdf (β : ℝ) (c φ : Fin N → ℝ) : ContDiff ℝ ⊤ (phaseCosCdf β c φ) :=
  (analyticOnNhd_phaseCosCdf β c φ).contDiff

end PhaseCos

/-! ### Section 5: Two-Dimensional Ruled Transfinite Interpolation -/

/-- Two-dimensional ruled transfinite interpolation map on `EuclideanSpace ℝ (Fin 2)` induced by
four boundary edge maps $y_1, y_2, y_3, y_4 : \mathbb{R} \to \mathbb{R}$. -/
def transfiniteMap2D (y₁ y₂ y₃ y₄ : ℝ → ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![(1 - ξ 1) * y₁ (ξ 0) + ξ 1 * y₂ (ξ 0), (1 - ξ 0) * y₃ (ξ 1) + ξ 0 * y₄ (ξ 1)]

/-- Explicit Jacobian determinant expression for `transfiniteMap2D`. -/
def transfiniteMap2DDet (y₁' y₂' y₃' y₄' y₁ y₂ y₃ y₄ : ℝ → ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((1 - ξ 1) * y₁' (ξ 0) + ξ 1 * y₂' (ξ 0)) * ((1 - ξ 0) * y₃' (ξ 1) + ξ 0 * y₄' (ξ 1)) -
    (y₂ (ξ 0) - y₁ (ξ 0)) * (y₄ (ξ 1) - y₃ (ξ 1))

section Transfinite2D

variable {y₁ y₂ y₃ y₄ y₁' y₂' y₃' y₄' : ℝ → ℝ}

lemma transfiniteMap2D_def (y₁ y₂ y₃ y₄ : ℝ → ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    transfiniteMap2D y₁ y₂ y₃ y₄ ξ = WithLp.toLp 2
      ![(1 - ξ 1) * y₁ (ξ 0) + ξ 1 * y₂ (ξ 0), (1 - ξ 0) * y₃ (ξ 1) + ξ 0 * y₄ (ξ 1)] := by rfl

@[simp, grind =]
lemma transfiniteMap2D_apply_zero (y₁ y₂ y₃ y₄ : ℝ → ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    transfiniteMap2D y₁ y₂ y₃ y₄ ξ 0 = (1 - ξ 1) * y₁ (ξ 0) + ξ 1 * y₂ (ξ 0) := by rfl

@[simp, grind =]
lemma transfiniteMap2D_apply_one (y₁ y₂ y₃ y₄ : ℝ → ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    transfiniteMap2D y₁ y₂ y₃ y₄ ξ 1 = (1 - ξ 0) * y₃ (ξ 1) + ξ 0 * y₄ (ξ 1) := by rfl

lemma transfiniteMap2DDet_def (y₁' y₂' y₃' y₄' y₁ y₂ y₃ y₄ : ℝ → ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    transfiniteMap2DDet y₁' y₂' y₃' y₄' y₁ y₂ y₃ y₄ ξ =
      ((1 - ξ 1) * y₁' (ξ 0) + ξ 1 * y₂' (ξ 0)) * ((1 - ξ 0) * y₃' (ξ 1) + ξ 0 * y₄' (ξ 1)) -
        (y₂ (ξ 0) - y₁ (ξ 0)) * (y₄ (ξ 1) - y₃ (ξ 1)) := by rfl

/-- Evaluation of `transfiniteMap2D` on the bottom edge $\xi_1 = 0$. -/
lemma transfiniteMap2D_edge_bottom (hy₃0 : y₃ 0 = 0) (hy₄0 : y₄ 0 = 0) (s : ℝ) :
    transfiniteMap2D y₁ y₂ y₃ y₄ (WithLp.toLp 2 ![s, 0]) = WithLp.toLp 2 ![y₁ s, 0] := by
  ext i; fin_cases i <;> simp [hy₃0, hy₄0]

/-- Evaluation of `transfiniteMap2D` on the top edge $\xi_1 = 1$. -/
lemma transfiniteMap2D_edge_top (hy₃1 : y₃ 1 = 1) (hy₄1 : y₄ 1 = 1) (s : ℝ) :
    transfiniteMap2D y₁ y₂ y₃ y₄ (WithLp.toLp 2 ![s, 1]) = WithLp.toLp 2 ![y₂ s, 1] := by
  ext i; fin_cases i <;> simp [hy₃1, hy₄1]

/-- Evaluation of `transfiniteMap2D` on the left edge $\xi_0 = 0$. -/
lemma transfiniteMap2D_edge_left (hy₁0 : y₁ 0 = 0) (hy₂0 : y₂ 0 = 0) (t : ℝ) :
    transfiniteMap2D y₁ y₂ y₃ y₄ (WithLp.toLp 2 ![0, t]) = WithLp.toLp 2 ![0, y₃ t] := by
  ext i; fin_cases i <;> simp [hy₁0, hy₂0]

/-- Evaluation of `transfiniteMap2D` on the right edge $\xi_0 = 1$. -/
lemma transfiniteMap2D_edge_right (hy₁1 : y₁ 1 = 1) (hy₂1 : y₂ 1 = 1) (t : ℝ) :
    transfiniteMap2D y₁ y₂ y₃ y₄ (WithLp.toLp 2 ![1, t]) = WithLp.toLp 2 ![1, y₄ t] := by
  ext i; fin_cases i <;> simp [hy₁1, hy₂1]

private lemma convex_mem_Icc {t a b : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * a + t * b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by nlinarith [ht.1, ht.2, ha.1, hb.1], by nlinarith [ht.1, ht.2, ha.2, hb.2]⟩

private lemma convex_mem_Ioo {t a b : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - t) * a + t * b ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by nlinarith [ht.1, ht.2, ha.1, hb.1], by nlinarith [ht.1, ht.2, ha.2, hb.2]⟩

/-- `transfiniteMap2D` preserves $[0, 1]^2$ when all four edge maps preserve $[0, 1]$. -/
theorem mapsTo_transfiniteMap2D_unitHypercube (hy₁ : Set.MapsTo y₁ (Set.Icc 0 1) (Set.Icc 0 1))
    (hy₂ : Set.MapsTo y₂ (Set.Icc 0 1) (Set.Icc 0 1))
    (hy₃ : Set.MapsTo y₃ (Set.Icc 0 1) (Set.Icc 0 1))
    (hy₄ : Set.MapsTo y₄ (Set.Icc 0 1) (Set.Icc 0 1)) :
    Set.MapsTo (transfiniteMap2D y₁ y₂ y₃ y₄) (unitHypercube 2) (unitHypercube 2) := fun ξ hξ i ↦ by
  fin_cases i
  · exact convex_mem_Icc (hξ 1) (hy₁ (hξ 0)) (hy₂ (hξ 0))
  · exact convex_mem_Icc (hξ 0) (hy₃ (hξ 1)) (hy₄ (hξ 1))

/-- `transfiniteMap2D` preserves $(0, 1)^2$ when all four edge maps preserve $(0, 1)$. -/
theorem mapsTo_transfiniteMap2D_unitHypercubeOpen (hy₁ : Set.MapsTo y₁ (Set.Ioo 0 1) (Set.Ioo 0 1))
    (hy₂ : Set.MapsTo y₂ (Set.Ioo 0 1) (Set.Ioo 0 1))
    (hy₃ : Set.MapsTo y₃ (Set.Ioo 0 1) (Set.Ioo 0 1))
    (hy₄ : Set.MapsTo y₄ (Set.Ioo 0 1) (Set.Ioo 0 1)) :
    Set.MapsTo (transfiniteMap2D y₁ y₂ y₃ y₄) (unitHypercubeOpen 2) (unitHypercubeOpen 2) :=
  fun ξ hξ i ↦ by
    fin_cases i
    · exact convex_mem_Ioo (hξ 1) (hy₁ (hξ 0)) (hy₂ (hξ 0))
    · exact convex_mem_Ioo (hξ 0) (hy₃ (hξ 1)) (hy₄ (hξ 1))

/-- Positivity of `transfiniteMap2DDet` at $\xi \in [0, 1]^2$ under positive derivative lower
bounds $m_0, m_1$ whose product exceeds $|y_2(\xi_0) - y_1(\xi_0)| \cdot |y_4(\xi_1) - y_3(\xi_1)|$.
-/
theorem transfiniteMap2DDet_pos {ξ : EuclideanSpace ℝ (Fin 2)} {m₀ m₁ : ℝ}
    (hξ : ξ ∈ unitHypercube 2) (hm₀ : 0 < m₀) (hm₁ : 0 < m₁)
    (hy₁' : m₀ ≤ y₁' (ξ 0)) (hy₂' : m₀ ≤ y₂' (ξ 0))
    (hy₃' : m₁ ≤ y₃' (ξ 1)) (hy₄' : m₁ ≤ y₄' (ξ 1))
    (hcross : |y₂ (ξ 0) - y₁ (ξ 0)| * |y₄ (ξ 1) - y₃ (ξ 1)| < m₀ * m₁) :
    0 < transfiniteMap2DDet y₁' y₂' y₃' y₄' y₁ y₂ y₃ y₄ ξ := by
  have hs := hξ 0; have ht := hξ 1
  have hA : m₀ ≤ (1 - ξ 1) * y₁' (ξ 0) + ξ 1 * y₂' (ξ 0) := by nlinarith [ht.1, ht.2]
  have hB : m₁ ≤ (1 - ξ 0) * y₃' (ξ 1) + ξ 0 * y₄' (ξ 1) := by nlinarith [hs.1, hs.2]
  have hAB := mul_le_mul hA hB hm₁.le (hm₀.le.trans hA)
  have hC : (y₂ (ξ 0) - y₁ (ξ 0)) * (y₄ (ξ 1) - y₃ (ξ 1)) ≤
      |y₂ (ξ 0) - y₁ (ξ 0)| * |y₄ (ξ 1) - y₃ (ξ 1)| := by rw [← abs_mul]; exact le_abs_self _
  rw [transfiniteMap2DDet_def]; linarith

private lemma strictMonoOn_convex_edge {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hmono₁ : StrictMonoOn y₁ (Set.Icc 0 1)) (hmono₂ : StrictMonoOn y₂ (Set.Icc 0 1)) :
    StrictMonoOn (fun s ↦ (1 - t) * y₁ s + t * y₂ s) (Set.Icc 0 1) := fun _ hs₁ _ hs₂ hlt ↦ by
  have h1 := hmono₁ hs₁ hs₂ hlt; have h2 := hmono₂ hs₁ hs₂ hlt
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simpa using h1
  · nlinarith [ht.2]

private lemma continuousOn_fiber_root (hmono₁ : StrictMonoOn y₁ (Set.Icc 0 1))
    (hmono₂ : StrictMonoOn y₂ (Set.Icc 0 1)) (x₀ : ℝ) (s : ℝ → ℝ)
    (hs_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, s t ∈ Set.Icc (0 : ℝ) 1)
    (hs_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) * y₁ (s t) + t * y₂ (s t) = x₀) :
    ContinuousOn s (Set.Icc 0 1) := fun t₀ ht₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ by
  have hs₀ := hs_mem t₀ ht₀
  have hFm : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      StrictMonoOn (fun r ↦ (1 - t) * y₁ r + t * y₂ r) (Set.Icc 0 1) :=
    fun t ht ↦ strictMonoOn_convex_edge ht hmono₁ hmono₂
  have hct : ∀ r : ℝ, Continuous fun t : ℝ ↦ (1 - t) * y₁ r + t * y₂ r := fun _ ↦ by fun_prop
  have hupper : ∀ᶠ t in 𝓝[Set.Icc 0 1] t₀, s t < s t₀ + ε := by
    by_cases h1 : 1 < s t₀ + ε
    · exact eventually_nhdsWithin_of_forall fun t ht ↦ (hs_mem t ht).2.trans_lt h1
    · have hs' : s t₀ + ε ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs₀.1], le_of_not_gt h1⟩
      have hev : ∀ᶠ t in 𝓝 t₀, x₀ < (1 - t) * y₁ (s t₀ + ε) + t * y₂ (s t₀ + ε) :=
        (hct _).continuousAt.eventually
          (isOpen_Ioi.mem_nhds (by rw [← hs_eq t₀ ht₀]; exact hFm t₀ ht₀ hs₀ hs' (by linarith)))
      filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hgt ht
      by_contra hge
      have hle := (hFm t ht).monotoneOn hs' (hs_mem t ht) (le_of_not_gt hge)
      rw [hs_eq t ht] at hle; linarith
  have hlower : ∀ᶠ t in 𝓝[Set.Icc 0 1] t₀, s t₀ - ε < s t := by
    by_cases h0 : s t₀ - ε < 0
    · exact eventually_nhdsWithin_of_forall fun t ht ↦ h0.trans_le (hs_mem t ht).1
    · have hs' : s t₀ - ε ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_not_gt h0, by linarith [hs₀.2]⟩
      have hev : ∀ᶠ t in 𝓝 t₀, (1 - t) * y₁ (s t₀ - ε) + t * y₂ (s t₀ - ε) < x₀ :=
        (hct _).continuousAt.eventually
          (isOpen_Iio.mem_nhds (by rw [← hs_eq t₀ ht₀]; exact hFm t₀ ht₀ hs' hs₀ (by linarith)))
      filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hlt' ht
      by_contra hle
      have hge := (hFm t ht).monotoneOn (hs_mem t ht) hs' (le_of_not_gt hle)
      rw [hs_eq t ht] at hge; linarith
  filter_upwards [hupper, hlower] with t hu hl
  rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩

section Surj
variable (hcont₁ : ContinuousOn y₁ (Set.Icc 0 1)) (hcont₂ : ContinuousOn y₂ (Set.Icc 0 1))
  (hcont₃ : ContinuousOn y₃ (Set.Icc 0 1)) (hcont₄ : ContinuousOn y₄ (Set.Icc 0 1))
  (hmono₁ : StrictMonoOn y₁ (Set.Icc 0 1)) (hmono₂ : StrictMonoOn y₂ (Set.Icc 0 1))
  (hy₁0 : y₁ 0 = 0) (hy₁1 : y₁ 1 = 1) (hy₂0 : y₂ 0 = 0) (hy₂1 : y₂ 1 = 1)
  (hy₃0 : y₃ 0 = 0) (hy₃1 : y₃ 1 = 1) (hy₄0 : y₄ 0 = 0) (hy₄1 : y₄ 1 = 1)
include hcont₁ hcont₂ hcont₃ hcont₄ hmono₁ hmono₂ hy₁0 hy₁1 hy₂0 hy₂1 hy₃0 hy₃1 hy₄0 hy₄1

/-- Global surjectivity of `transfiniteMap2D` onto $[0, 1]^2$ for four continuous edge maps fixing
$0$ and $1$ with $y_1, y_2$ strictly increasing on $[0, 1]$. -/
theorem surjOn_transfiniteMap2D_unitHypercube :
    Set.SurjOn (transfiniteMap2D y₁ y₂ y₃ y₄) (unitHypercube 2) (unitHypercube 2) := fun x hx ↦ by
  have hfiber : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ s ∈ Set.Icc (0 : ℝ) 1, (1 - t) * y₁ s + t * y₂ s = x 0 := fun t ht ↦
    (bijOn_Icc_of_strictMonoOn
      ((continuousOn_const.mul hcont₁).add (continuousOn_const.mul hcont₂))
      (strictMonoOn_convex_edge ht hmono₁ hmono₂)
      (by simp [hy₁0, hy₂0]) (by simp [hy₁1, hy₂1])).surjOn (hx 0)
  classical
  let s : ℝ → ℝ := fun t ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then (hfiber t ht).choose else 0
  have hs_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, s t ∈ Set.Icc (0 : ℝ) 1 := fun t ht ↦ by
    simp only [s, ht, ↓reduceDIte]; exact (hfiber t ht).choose_spec.1
  have hs_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) * y₁ (s t) + t * y₂ (s t) = x 0 := fun t ht ↦ by
    simp only [s, ht, ↓reduceDIte]; exact (hfiber t ht).choose_spec.2
  have hs_cont := continuousOn_fiber_root hmono₁ hmono₂ (x 0) s hs_mem hs_eq
  let g : ℝ → ℝ := fun t ↦ (1 - s t) * y₃ t + s t * y₄ t
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc zero_le_one
    (((continuousOn_const.sub hs_cont).mul hcont₃).add (hs_cont.mul hcont₄))
    (by simpa [g, hy₃0, hy₄0, hy₃1, hy₄1] using hx 1)
  refine ⟨WithLp.toLp 2 ![s t, t], fun i ↦ by fin_cases i <;> simpa using (by
      first | exact hs_mem t ht | exact ht),
    by ext i; fin_cases i <;> simpa [g] using (by first | exact hs_eq t ht | exact hgt)⟩

/-- Global surjectivity of `transfiniteMap2D` onto the open unit square $(0, 1)^2$. -/
theorem surjOn_transfiniteMap2D_unitHypercubeOpen :
    Set.SurjOn (transfiniteMap2D y₁ y₂ y₃ y₄) (unitHypercubeOpen 2) (unitHypercubeOpen 2) := by
  intro x hx
  obtain ⟨ξ, hξ, hFξ⟩ := surjOn_transfiniteMap2D_unitHypercube hcont₁ hcont₂ hcont₃ hcont₄
    hmono₁ hmono₂ hy₁0 hy₁1 hy₂0 hy₂1 hy₃0 hy₃1 hy₄0 hy₄1
    (unitHypercubeOpen_subset_unitHypercube 2 hx)
  have hF0 : (1 - ξ 1) * y₁ (ξ 0) + ξ 1 * y₂ (ξ 0) = x 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hFξ
  have hF1 : (1 - ξ 0) * y₃ (ξ 1) + ξ 0 * y₄ (ξ 1) = x 1 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hFξ
  have hξ0 : ξ 0 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne (hξ 0).1 fun h0 ↦ by rw [← h0, hy₁0, hy₂0] at hF0; linarith [(hx 0).1],
      lt_of_le_of_ne (hξ 0).2 fun h1 ↦ by rw [h1, hy₁1, hy₂1] at hF0; linarith [(hx 0).2]⟩
  have hξ1 : ξ 1 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne (hξ 1).1 fun h0 ↦ by rw [← h0, hy₃0, hy₄0] at hF1; linarith [(hx 1).1],
      lt_of_le_of_ne (hξ 1).2 fun h1 ↦ by rw [h1, hy₃1, hy₄1] at hF1; linarith [(hx 1).2]⟩
  exact ⟨ξ, fun i ↦ by fin_cases i <;> assumption, hFξ⟩
end Surj

private lemma abs_sub_ge_mul_of_hasDerivAt_ge {f f' : ℝ → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (hf : ∀ r ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' r) r ∧ m ≤ f' r)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    m * |b - a| ≤ |f b - f a| := by
  have hsub : ∀ r ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun x ↦ f x - m * x) (f' r - m) r :=
    fun r hr ↦ by simpa using (hf r hr).1.fun_sub ((hasDerivAt_id r).const_mul m)
  have hmono : MonotoneOn (fun r ↦ f r - m * r) (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun r hr ↦ (hsub r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hsub r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [(hsub r (interior_subset hr)).deriv]; linarith [(hf r (interior_subset hr)).2])
  have hord : ∀ {x y : ℝ}, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → x ≤ y →
      m * |y - x| ≤ |f y - f x| := fun {x y} hx hy hxy ↦ by
    have hdiff : m * (y - x) ≤ f y - f x := by linarith [hmono hx hy hxy]
    rwa [abs_of_nonneg (sub_nonneg.mpr hxy),
      abs_of_nonneg ((mul_nonneg hm (sub_nonneg.mpr hxy)).trans hdiff)]
  rcases le_total a b with hab | hba
  · exact hord ha hb hab
  · rw [abs_sub_comm b a, abs_sub_comm (f b) (f a)]; exact hord hb ha hba

private lemma convex_edge_coord_bound {u₁ u₂ u₁' u₂' : ℝ → ℝ} {m s₁ s₂ t₁ t₂ : ℝ}
    (hm : 0 ≤ m) (hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 1) (hs₂ : s₂ ∈ Set.Icc (0 : ℝ) 1)
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1)
    (hu : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt u₁ (u₁' r) r ∧ HasDerivAt u₂ (u₂' r) r ∧ m ≤ u₁' r ∧ m ≤ u₂' r)
    (hEq : (1 - t₁) * u₁ s₁ + t₁ * u₂ s₁ = (1 - t₂) * u₁ s₂ + t₂ * u₂ s₂) :
    m * |s₂ - s₁| ≤ |t₂ - t₁| * |u₂ s₂ - u₁ s₂| := by
  have hstep := abs_sub_ge_mul_of_hasDerivAt_ge
    (f := fun s ↦ (1 - t₁) * u₁ s + t₁ * u₂ s) (f' := fun s ↦ (1 - t₁) * u₁' s + t₁ * u₂' s) hm
    (fun s hs ↦ by
      obtain ⟨hd1, hd2, hm1, hm2⟩ := hu s hs
      exact ⟨(hd1.const_mul _).fun_add (hd2.const_mul _), by nlinarith [ht₁.1, ht₁.2]⟩) hs₁ hs₂
  have hid : ((1 - t₁) * u₁ s₂ + t₁ * u₂ s₂) - ((1 - t₁) * u₁ s₁ + t₁ * u₂ s₁) =
      (t₁ - t₂) * (u₂ s₂ - u₁ s₂) := by linarith
  rwa [hid, abs_mul, abs_sub_comm t₁ t₂] at hstep

/-- Elementary global injectivity of `transfiniteMap2D` on $[0, 1]^2$ under positive derivative
lower bounds $m_0, m_1$ whose product dominates $|y_2(s) - y_1(s)| \cdot |y_4(t) - y_3(t)|$. -/
theorem injOn_transfiniteMap2D_unitHypercube {m₀ m₁ : ℝ} (hm₀ : 0 < m₀) (hm₁ : 0 < m₁)
    (hy₁₂ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt y₁ (y₁' s) s ∧ HasDerivAt y₂ (y₂' s) s ∧ m₀ ≤ y₁' s ∧ m₀ ≤ y₂' s)
    (hy₃₄ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt y₃ (y₃' t) t ∧ HasDerivAt y₄ (y₄' t) t ∧ m₁ ≤ y₃' t ∧ m₁ ≤ y₄' t)
    (hcross : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |y₂ s - y₁ s| * |y₄ t - y₃ t| < m₀ * m₁) :
    Set.InjOn (transfiniteMap2D y₁ y₂ y₃ y₄) (unitHypercube 2) := fun ξ hξ η hη hEq ↦ by
  have hs := convex_edge_coord_bound hm₀.le (hξ 0) (hη 0) (hξ 1) hy₁₂
    (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq)
  have ht := convex_edge_coord_bound hm₁.le (hξ 1) (hη 1) (hξ 0) hy₃₄
    (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hEq)
  have hmul := mul_le_mul hs ht (mul_nonneg hm₁.le (abs_nonneg _))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hcross_η := hcross (η 0) (hη 0) (η 1) (hη 1)
  have hzero_prod : |η 0 - ξ 0| * |η 1 - ξ 1| = 0 := by
    by_contra hne
    have : 0 < |η 0 - ξ 0| * |η 1 - ξ 1| :=
      lt_of_le_of_ne (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Ne.symm hne)
    nlinarith
  have hzero : η 0 = ξ 0 ∧ η 1 = ξ 1 := by
    rcases mul_eq_zero.mp hzero_prod with h0' | h1'
    · rw [h0', zero_mul] at ht
      exact ⟨sub_eq_zero.mp (abs_eq_zero.mp h0'),
        sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by nlinarith) (abs_nonneg _)))⟩
    · rw [h1', zero_mul] at hs
      exact ⟨sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by nlinarith) (abs_nonneg _))),
        sub_eq_zero.mp (abs_eq_zero.mp h1')⟩
  ext i; fin_cases i
  · exact hzero.1.symm
  · exact hzero.2.symm

private lemma cont_mono_of_deriv {y y' : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hy : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt y (y' s) s ∧ m ≤ y' s) :
    ContinuousOn y (Set.Icc 0 1) ∧ StrictMonoOn y (Set.Icc 0 1) :=
  ⟨fun s hs ↦ (hy s hs).1.continuousAt.continuousWithinAt,
    strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun s hs ↦ (hy s hs).1.continuousAt.continuousWithinAt) (fun s hs ↦ by
        rw [(hy s (interior_subset hs)).1.deriv]
        exact lt_of_lt_of_le hm (hy s (interior_subset hs)).2)⟩

section Bij
variable {m₀ m₁ : ℝ} (hm₀ : 0 < m₀) (hm₁ : 0 < m₁)
  (hy₁₂ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
    HasDerivAt y₁ (y₁' s) s ∧ HasDerivAt y₂ (y₂' s) s ∧ m₀ ≤ y₁' s ∧ m₀ ≤ y₂' s)
  (hy₃₄ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivAt y₃ (y₃' t) t ∧ HasDerivAt y₄ (y₄' t) t ∧ m₁ ≤ y₃' t ∧ m₁ ≤ y₄' t)
  (hy₁0 : y₁ 0 = 0) (hy₁1 : y₁ 1 = 1) (hy₂0 : y₂ 0 = 0) (hy₂1 : y₂ 1 = 1)
  (hy₃0 : y₃ 0 = 0) (hy₃1 : y₃ 1 = 1) (hy₄0 : y₄ 0 = 0) (hy₄1 : y₄ 1 = 1)
  (hcross : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    |y₂ s - y₁ s| * |y₄ t - y₃ t| < m₀ * m₁)
include hm₀ hm₁ hy₁₂ hy₃₄ hy₁0 hy₁1 hy₂0 hy₂1 hy₃0 hy₃1 hy₄0 hy₄1 hcross

/-- Global bijectivity of `transfiniteMap2D` on the closed unit square $[0, 1]^2$. -/
theorem bijOn_transfiniteMap2D_unitHypercube :
    Set.BijOn (transfiniteMap2D y₁ y₂ y₃ y₄) (unitHypercube 2) (unitHypercube 2) := by
  obtain ⟨hc1, hm1⟩ := cont_mono_of_deriv hm₀ fun s h ↦ ⟨(hy₁₂ s h).1, (hy₁₂ s h).2.2.1⟩
  obtain ⟨hc2, hm2⟩ := cont_mono_of_deriv hm₀ fun s h ↦ ⟨(hy₁₂ s h).2.1, (hy₁₂ s h).2.2.2⟩
  obtain ⟨hc3, hm3⟩ := cont_mono_of_deriv hm₁ fun t h ↦ ⟨(hy₃₄ t h).1, (hy₃₄ t h).2.2.1⟩
  obtain ⟨hc4, hm4⟩ := cont_mono_of_deriv hm₁ fun t h ↦ ⟨(hy₃₄ t h).2.1, (hy₃₄ t h).2.2.2⟩
  exact ⟨mapsTo_transfiniteMap2D_unitHypercube (bijOn_Icc_of_strictMonoOn hc1 hm1 hy₁0 hy₁1).mapsTo
      (bijOn_Icc_of_strictMonoOn hc2 hm2 hy₂0 hy₂1).mapsTo
      (bijOn_Icc_of_strictMonoOn hc3 hm3 hy₃0 hy₃1).mapsTo
      (bijOn_Icc_of_strictMonoOn hc4 hm4 hy₄0 hy₄1).mapsTo,
    injOn_transfiniteMap2D_unitHypercube hm₀ hm₁ hy₁₂ hy₃₄ hcross,
    surjOn_transfiniteMap2D_unitHypercube hc1 hc2 hc3 hc4 hm1 hm2
      hy₁0 hy₁1 hy₂0 hy₂1 hy₃0 hy₃1 hy₄0 hy₄1⟩

/-- Global bijectivity of `transfiniteMap2D` on the open unit square $(0, 1)^2$. -/
theorem bijOn_transfiniteMap2D_unitHypercubeOpen :
    Set.BijOn (transfiniteMap2D y₁ y₂ y₃ y₄) (unitHypercubeOpen 2) (unitHypercubeOpen 2) := by
  obtain ⟨hc1, hm1⟩ := cont_mono_of_deriv hm₀ fun s h ↦ ⟨(hy₁₂ s h).1, (hy₁₂ s h).2.2.1⟩
  obtain ⟨hc2, hm2⟩ := cont_mono_of_deriv hm₀ fun s h ↦ ⟨(hy₁₂ s h).2.1, (hy₁₂ s h).2.2.2⟩
  obtain ⟨hc3, hm3⟩ := cont_mono_of_deriv hm₁ fun t h ↦ ⟨(hy₃₄ t h).1, (hy₃₄ t h).2.2.1⟩
  obtain ⟨hc4, hm4⟩ := cont_mono_of_deriv hm₁ fun t h ↦ ⟨(hy₃₄ t h).2.1, (hy₃₄ t h).2.2.2⟩
  exact ⟨mapsTo_transfiniteMap2D_unitHypercubeOpen
      (bijOn_Ioo_of_strictMonoOn hc1 hm1 hy₁0 hy₁1).mapsTo
      (bijOn_Ioo_of_strictMonoOn hc2 hm2 hy₂0 hy₂1).mapsTo
      (bijOn_Ioo_of_strictMonoOn hc3 hm3 hy₃0 hy₃1).mapsTo
      (bijOn_Ioo_of_strictMonoOn hc4 hm4 hy₄0 hy₄1).mapsTo,
    (injOn_transfiniteMap2D_unitHypercube hm₀ hm₁ hy₁₂ hy₃₄ hcross).mono
      (unitHypercubeOpen_subset_unitHypercube 2),
    surjOn_transfiniteMap2D_unitHypercubeOpen hc1 hc2 hc3 hc4 hm1 hm2
      hy₁0 hy₁1 hy₂0 hy₂1 hy₃0 hy₃1 hy₄0 hy₄1⟩
end Bij

/-- Higher-order smoothness of `transfiniteMap2D` inherited from $C^n$ edge maps. -/
theorem contDiff_transfiniteMap2D {n : WithTop ℕ∞} (hy₁ : ContDiff ℝ n y₁) (hy₂ : ContDiff ℝ n y₂)
    (hy₃ : ContDiff ℝ n y₃) (hy₄ : ContDiff ℝ n y₄) :
    ContDiff ℝ n (transfiniteMap2D y₁ y₂ y₃ y₄) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  have h0 : ContDiff ℝ n (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ n (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  fin_cases i
  · exact ((contDiff_const.sub h1).mul (hy₁.comp h0)).add (h1.mul (hy₂.comp h0))
  · exact ((contDiff_const.sub h0).mul (hy₃.comp h1)).add (h0.mul (hy₄.comp h1))

/-- Global real-analyticity of `transfiniteMap2D` inherited from real-analytic edge maps. -/
theorem analyticOnNhd_transfiniteMap2D (hy₁ : AnalyticOnNhd ℝ y₁ Set.univ)
    (hy₂ : AnalyticOnNhd ℝ y₂ Set.univ) (hy₃ : AnalyticOnNhd ℝ y₃ Set.univ)
    (hy₄ : AnalyticOnNhd ℝ y₄ Set.univ) :
    AnalyticOnNhd ℝ (transfiniteMap2D y₁ y₂ y₃ y₄) Set.univ := fun ξ _ ↦ by
  refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.analyticAt _).comp
    (analyticAt_pi_iff.mpr fun i ↦ ?_)
  have h0 : AnalyticAt ℝ (fun η : EuclideanSpace ℝ (Fin 2) ↦ η 0) ξ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).analyticAt ξ
  have h1 : AnalyticAt ℝ (fun η : EuclideanSpace ℝ (Fin 2) ↦ η 1) ξ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).analyticAt ξ
  fin_cases i
  · exact ((analyticAt_const.fun_sub h1).fun_mul ((hy₁ _ trivial).comp h0)).fun_add
      (h1.fun_mul ((hy₂ _ trivial).comp h0))
  · exact ((analyticAt_const.fun_sub h0).fun_mul ((hy₃ _ trivial).comp h1)).fun_add
      (h0.fun_mul ((hy₄ _ trivial).comp h1))

end Transfinite2D

/-! ### Section 6: Non-Vacuity and Sharpness Witnesses -/

/-- `transfiniteMap2D id id id id` is the identity on `EuclideanSpace ℝ (Fin 2)`. -/
theorem transfiniteMap2D_id_eq : transfiniteMap2D id id id id = id := by
  funext ξ; ext i; fin_cases i <;> simp <;> ring

/-- Non-vacuity witness: the identity transfinite map is a bijection of $[0, 1]^2$. -/
theorem bijOn_transfiniteMap2D_id :
    Set.BijOn (transfiniteMap2D id id id id) (unitHypercube 2) (unitHypercube 2) := by
  rw [transfiniteMap2D_id_eq]; exact Set.bijOn_id _

/-- Non-vacuity witness: a non-identity, globally real-analytic two-dimensional transfinite map
built from `trigCdf` that is bijective on $[0, 1]^2$ and $(0, 1)^2$ with strictly positive
`transfiniteMap2DDet` on $[0, 1]^2$. -/
theorem exists_nontrivial_trigCdf_transfiniteMap2D_bijOn :
    ∃ y₁ y₂ y₃ y₄ : ℝ → ℝ,
      transfiniteMap2D y₁ y₂ y₃ y₄ ≠ id ∧
      AnalyticOnNhd ℝ (transfiniteMap2D y₁ y₂ y₃ y₄) Set.univ ∧
      Set.BijOn (transfiniteMap2D y₁ y₂ y₃ y₄) (unitHypercube 2) (unitHypercube 2) ∧
      Set.BijOn (transfiniteMap2D y₁ y₂ y₃ y₄) (unitHypercubeOpen 2) (unitHypercubeOpen 2) ∧
      ∀ ξ ∈ unitHypercube 2,
        0 < transfiniteMap2DDet (deriv y₁) (deriv y₂) (deriv y₃) (deriv y₄) y₁ y₂ y₃ y₄ ξ := by
  let c : Fin 1 → ℝ := ![1]; let d : Fin 1 → ℝ := ![0]; let y := trigCdf c d 10
  have hC : trigNormConst c d 10 = 11 := by simp [trigNormConst_def, c, d]; norm_num
  have hm₀ : (0 : ℝ) < 10 / 11 := by norm_num
  have hy : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt y (trigDensity c d 10 s) s ∧ HasDerivAt id 1 s ∧
      (10 / 11 : ℝ) ≤ trigDensity c d 10 s ∧ (10 / 11 : ℝ) ≤ 1 := fun s _ ↦
    ⟨hasDerivAt_trigCdf c d 10 s, hasDerivAt_id s,
      by simpa [hC] using trigDensity_lower_bound c d (by norm_num : (0 : ℝ) < 10) s, by norm_num⟩
  have hdiff : ∀ s : ℝ, |id s - y s| ≤ 1 / 11 := fun s ↦ by
    have heq : id s - y s = -(Real.sin (2 * Real.pi * s) / (2 * Real.pi) / 11) := by
      simp [y, trigCdf_def, hC, c, d]
    rw [heq, abs_neg, abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      abs_of_pos (by norm_num : (0 : ℝ) < 11)]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr
      ((Real.abs_sin_le_one _).trans (by linarith [Real.two_le_pi]))) (by norm_num)
  have hcross : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |id s - y s| * |id t - y t| < (10 / 11 : ℝ) * (10 / 11 : ℝ) := fun s _ t _ ↦ by
    have := mul_le_mul (hdiff s) (hdiff t) (abs_nonneg _) (by norm_num); linarith
  have h0 := trigCdf_zero c d 10; have h1 := trigCdf_one c d 10
  refine ⟨y, id, y, id, ?_,
    analyticOnNhd_transfiniteMap2D (analyticOnNhd_trigCdf c d 10) (fun _ _ ↦ analyticAt_id)
      (analyticOnNhd_trigCdf c d 10) (fun _ _ ↦ analyticAt_id),
    bijOn_transfiniteMap2D_unitHypercube hm₀ hm₀ hy hy h0 h1 rfl rfl h0 h1 rfl rfl hcross,
    bijOn_transfiniteMap2D_unitHypercubeOpen hm₀ hm₀ hy hy h0 h1 rfl rfl h0 h1 rfl rfl hcross,
    fun ξ hξ ↦ transfiniteMap2DDet_pos hξ hm₀ hm₀
      ((deriv_trigCdf c d 10 (ξ 0)) ▸ (hy (ξ 0) (hξ 0)).2.2.1)
      ((deriv_id (ξ 0)) ▸ (hy (ξ 0) (hξ 0)).2.2.2)
      ((deriv_trigCdf c d 10 (ξ 1)) ▸ (hy (ξ 1) (hξ 1)).2.2.1)
      ((deriv_id (ξ 1)) ▸ (hy (ξ 1) (hξ 1)).2.2.2) (hcross (ξ 0) (hξ 0) (ξ 1) (hξ 1))⟩
  intro hEq
  have hval := congrArg (fun f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) ↦
    f (WithLp.toLp 2 ![1 / 4, 0]) 0) hEq
  have harg : 2 * Real.pi * (4 : ℝ)⁻¹ = Real.pi / 2 := by ring
  have hpos : (0 : ℝ) < (2 * Real.pi)⁻¹ / 11 := by positivity
  simp only [transfiniteMap2D_apply_zero, id_eq, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_zero, one_mul, zero_mul, add_zero, y, trigCdf_def, hC, c, d,
    Fin.sum_univ_one, Fin.val_zero, Nat.cast_add, Nat.cast_zero, Nat.cast_one, zero_add,
    mul_one, one_div, harg, Real.sin_pi_div_two] at hval
  linarith

/-- Sharpness witness: strict monotonicity of all four boundary maps fixing $0$ and $1$ does not
imply positivity of `transfiniteMap2DDet` ($y_1(s) = y_3(s) = s^4$,
$y_2(s) = y_4(s) = 1 - (1 - s)^4$ gives $-33 / 64 < 0$ at $(1/2, 1/2)$). -/
theorem exists_strictMono_transfiniteMap2DDet_neg :
    ∃ y₁ y₂ y₃ y₄ : ℝ → ℝ,
      StrictMonoOn y₁ (Set.Icc 0 1) ∧ StrictMonoOn y₂ (Set.Icc 0 1) ∧
      StrictMonoOn y₃ (Set.Icc 0 1) ∧ StrictMonoOn y₄ (Set.Icc 0 1) ∧
      y₁ 0 = 0 ∧ y₁ 1 = 1 ∧ y₂ 0 = 0 ∧ y₂ 1 = 1 ∧
      y₃ 0 = 0 ∧ y₃ 1 = 1 ∧ y₄ 0 = 0 ∧ y₄ 1 = 1 ∧
      ∃ ξ ∈ unitHypercubeOpen 2,
        transfiniteMap2DDet (deriv y₁) (deriv y₂) (deriv y₃) (deriv y₄) y₁ y₂ y₃ y₄ ξ < 0 := by
  let y₁ : ℝ → ℝ := fun s ↦ s ^ 4; let y₂ : ℝ → ℝ := fun s ↦ 1 - (1 - s) ^ 4
  have hm₁ : StrictMonoOn y₁ (Set.Icc 0 1) := fun _ ha _ _ hab ↦
    pow_lt_pow_left₀ hab ha.1 (by norm_num)
  have hm₂ : StrictMonoOn y₂ (Set.Icc 0 1) := fun a _ b hb hab ↦ by
    have := pow_lt_pow_left₀ (by linarith : 1 - b < 1 - a)
      (by linarith [hb.2]) (by norm_num : 4 ≠ 0)
    dsimp [y₂]; linarith
  have hd₁ : deriv y₁ (1 / 2) = 1 / 2 := by rw [(hasDerivAt_pow 4 (1 / 2 : ℝ)).deriv]; norm_num
  have hd₂ : deriv y₂ (1 / 2) = 1 / 2 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_sub (1 : ℝ)
    have h2 : HasDerivAt y₂ _ (1 / 2) :=
      ((hasDerivAt_pow 4 (1 - (1 / 2 : ℝ))).comp (1 / 2 : ℝ) h1).const_sub (1 : ℝ)
    rw [h2.deriv]; norm_num
  have h01 : y₁ 0 = 0 ∧ y₁ 1 = 1 ∧ y₂ 0 = 0 ∧ y₂ 1 = 1 := by norm_num [y₁, y₂]
  refine ⟨y₁, y₂, y₁, y₂, hm₁, hm₂, hm₁, hm₂, h01.1, h01.2.1, h01.2.2.1, h01.2.2.2,
    h01.1, h01.2.1, h01.2.2.1, h01.2.2.2, WithLp.toLp 2 ![1 / 2, 1 / 2],
    fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  simp only [transfiniteMap2DDet_def, Matrix.cons_val_zero, Matrix.cons_val_one, hd₁, hd₂]
  norm_num [y₁, y₂]

end PaperLib.Curvilinear

end
