module

public import PaperLib.Analysis.OperatorSpace.OperatorSystem
public import PaperLib.Topology.Compactification.GleasonCover.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Topology.ContinuousMap.ContinuousSqrt

import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.CStarAlgebra.Matrix.Order

/-!
# The Stone–Nakano Theorem, Kantorovich UCP Extension, and Gleason Cover Rigidity

This module develops the order-completeness, operator-system injectivity, and rigidity theory of
continuous function algebras on extremally disconnected compact Hausdorff (Stonean) spaces under
standard Lean axioms:

1. **Stone–Nakano theorem**: For any extremally disconnected compact Hausdorff space `Z`, every
   nonempty bounded-above (or bounded-below) subset of `C(Z, ℝ)` admits a least upper bound (or
   greatest lower bound) in `C(Z, ℝ)`.
2. **Riesz–Kantorovich cone extension and UCP injectivity of `C(Z, ℂ)`**: Positive `ℝ`-linear
   maps from cofinal subspaces of real vector spaces into `C(Z, ℝ)` extend to positive `ℝ`-linear
   maps on the ambient space; every positive `ℂ`-linear map from a unital C⋆-algebra into
   `C(Z, ℂ)` is automatically completely positive; and every unital positive (hence every unital
   completely positive) `ℂ`-linear map from an operator subsystem `S : OperatorSubsystem D` into
   `C(Z, ℂ)` extends to a unital completely positive map `D →CP C(Z, ℂ)`.
3. **Gleason cover C⋆-embedding and rigidity**: Pullback along `TopologicalSpace.gleasonCoverMap`
   yields an isometric unital `⋆`-algebra embedding `gleasonCoverStarAlgHom X` whose image is
   rigid under all unital positive (and unital completely positive) endomorphisms.
4. **Separating witnesses**: Dedekind-completeness and rigidity witnesses on
   `TopologicalSpace.GleasonCover (Set.Icc (0 : ℝ) 1)`, paired with a bounded ramp family in
   `C(Set.Icc (0 : ℝ) 1, ℝ)` lacking a continuous supremum (`¬ ExtremallyDisconnected [0, 1]`).

## Main declarations

- `ContinuousMap.exists_isLUB_of_extremallyDisconnected`,
  `ContinuousMap.exists_isGLB_of_extremallyDisconnected`
- `ContinuousMap.exists_positive_linear_extension_of_extremallyDisconnected`
- `ContinuousMap.completelyPositiveOfPositive`,
  `ContinuousMap.exists_ucp_extension_of_extremallyDisconnected`,
  `ContinuousMap.exists_ucp_extension_of_isCompletelyPositive`
- `ContinuousMap.gleasonCoverStarAlgHom`, `ContinuousMap.gleasonCoverStarAlgHom_injective`,
  `ContinuousMap.isometry_gleasonCoverStarAlgHom`, `ContinuousMap.gleasonCoverStarAlgHom_rigid`,
  `ContinuousMap.gleasonCoverStarAlgHom_rigid_cp`
- `ContinuousMap.exists_isLUB_gleasonCover_unitInterval`,
  `ContinuousMap.gleasonCover_unitInterval_nontrivial_and_rigid`,
  `ContinuousMap.exists_nonempty_bddAbove_not_exists_isLUB_unitInterval`,
  `ContinuousMap.not_extremallyDisconnected_unitInterval`

## References

* Vrej Zarikian, *A Generalization of Whyburn's Theorem, and Aperiodicity for Abelian
  C*-Inclusions*, arXiv:2011.13460 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ComplexStarModule Pointwise Topology

namespace ContinuousMap

/-! ### 1. The Stone–Nakano Theorem -/

section StoneNakano

/-- **Stone–Nakano theorem** (supremum form): on an extremally disconnected compact Hausdorff
space `Z`, every nonempty bounded-above subset `S ⊆ C(Z, ℝ)` has a least upper bound in
`C(Z, ℝ)`. -/
theorem exists_isLUB_of_extremallyDisconnected {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [T2Space Z] [ExtremallyDisconnected Z] {S : Set C(Z, ℝ)} (hne : S.Nonempty)
    (hbdd : BddAbove S) : ∃ g : C(Z, ℝ), IsLUB S g := by
  obtain ⟨f₀, hf₀⟩ := hne
  obtain ⟨M, hM⟩ := hbdd
  let U : ℝ → Set Z := fun r ↦ ⋃ f ∈ S, {z : Z | r < f z}
  let V : ℝ → Set Z := fun r ↦ closure (U r)
  have hU_open (r : ℝ) : IsOpen (U r) :=
    isOpen_biUnion fun f _ ↦ isOpen_Ioi.preimage f.continuous
  have hV_open (r : ℝ) : IsOpen (V r) := ExtremallyDisconnected.open_closure (U r) (hU_open r)
  have hV_anti : Antitone V := fun r₁ r₂ hr ↦
    closure_mono (Set.biUnion_mono Set.Subset.rfl fun f _ z hz ↦ lt_of_le_of_lt hr hz)
  have hne_set (z : Z) : {r : ℝ | z ∈ V r}.Nonempty :=
    ⟨f₀ z - 1, subset_closure (Set.mem_biUnion hf₀ (show f₀ z - 1 < f₀ z by linarith))⟩
  have hbdd_set (z : Z) : BddAbove {r : ℝ | z ∈ V r} := by
    refine ⟨‖M‖, fun r hr ↦ ?_⟩
    by_contra! hlt
    have hU_empty : U r = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      rcases Set.mem_iUnion₂.mp hx with ⟨f, hfS, hfx⟩
      change r < f x at hfx
      have hMx : M x ≤ ‖M‖ := (Real.le_norm_self (M x)).trans (ContinuousMap.norm_coe_le_norm M x)
      linarith [ContinuousMap.le_def.mp (hM hfS) x]
    simp [V, hU_empty] at hr
  let g₀ : Z → ℝ := fun z ↦ sSup {r : ℝ | z ∈ V r}
  have hg₀_lsc : LowerSemicontinuous g₀ := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro t
    have heq : g₀ ⁻¹' Set.Ioi t = ⋃ r > t, V r := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Ioi, g₀, lt_csSup_iff (hbdd_set z) (hne_set z),
        Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨r, hzr, htr⟩ ↦ ⟨r, htr, hzr⟩, fun ⟨r, htr, hzr⟩ ↦ ⟨r, hzr, htr⟩⟩
    exact heq ▸ isOpen_iUnion fun r ↦ isOpen_iUnion fun _ ↦ hV_open r
  have hg₀_usc : UpperSemicontinuous g₀ := by
    rw [upperSemicontinuous_iff_isOpen_preimage]
    intro t
    have heq : g₀ ⁻¹' Set.Iio t = ⋃ r < t, (V r)ᶜ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_compl_iff, exists_prop]
      refine ⟨fun hlt ↦ ⟨(g₀ z + t) / 2, by linarith, fun hzV ↦ ?_⟩, ?_⟩
      · linarith [le_csSup (hbdd_set z) hzV]
      · rintro ⟨r, hrt, hnotV⟩
        refine lt_of_le_of_lt (csSup_le (hne_set z) fun s hzs ↦ ?_) hrt
        by_contra! hrs
        exact hnotV (hV_anti hrs.le hzs)
    exact heq ▸ isOpen_iUnion fun r ↦ isOpen_iUnion fun _ ↦ isClosed_closure.isOpen_compl
  let g : C(Z, ℝ) := ⟨g₀, continuous_iff_lower_upperSemicontinuous.mpr ⟨hg₀_lsc, hg₀_usc⟩⟩
  refine ⟨g, fun f hfS z ↦ ?_, fun h hh z ↦ ?_⟩
  · change f z ≤ g₀ z
    by_contra! hlt
    have hzU : z ∈ U ((g₀ z + f z) / 2) :=
      Set.mem_biUnion hfS (show (g₀ z + f z) / 2 < f z by linarith)
    linarith [le_csSup (hbdd_set z) (subset_closure hzU)]
  · change g₀ z ≤ h z
    by_contra! hlt
    let r := (h z + g₀ z) / 2
    obtain ⟨s, hzs, hrs⟩ := (lt_csSup_iff (hbdd_set z) (hne_set z)).mp
      (show r < g₀ z by dsimp [r]; linarith)
    obtain ⟨x, hxW, hxU⟩ := mem_closure_iff.mp (hV_anti hrs.le hzs) {x : Z | h x < r}
      (isOpen_Iio.preimage h.continuous) (show h z < r by dsimp [r]; linarith)
    rcases Set.mem_iUnion₂.mp hxU with ⟨f, hfS, hrf⟩
    change r < f x at hrf
    change h x < r at hxW
    linarith [ContinuousMap.le_def.mp (hh hfS) x]

/-- **Stone–Nakano theorem** (infimum form): on an extremally disconnected compact Hausdorff
space `Z`, every nonempty bounded-below subset `S ⊆ C(Z, ℝ)` has a greatest lower bound in
`C(Z, ℝ)`. -/
theorem exists_isGLB_of_extremallyDisconnected {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [T2Space Z] [ExtremallyDisconnected Z] {S : Set C(Z, ℝ)} (hne : S.Nonempty)
    (hbdd : BddBelow S) : ∃ g : C(Z, ℝ), IsGLB S g := by
  obtain ⟨g, hg⟩ := exists_isLUB_of_extremallyDisconnected hne.neg hbdd.neg
  refine ⟨-g, fun f hfS ↦ neg_le.mp (hg.1 (Set.neg_mem_neg.mpr hfS)),
    fun h hh ↦ le_neg.mpr (hg.2 fun f hf ↦ le_neg.mp (hh (Set.mem_neg.mp hf)))⟩

end StoneNakano

/-! ### 2. Kantorovich Order-Unit Extension and UCP Injectivity of `C(Z, ℂ)` -/

section KantorovichAndUCP

private lemma exists_between_of_forall_le_of_extremallyDisconnected {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [ExtremallyDisconnected Z]
    {Sn Sp : Set C(Z, ℝ)} (hSn : Sn.Nonempty) (hSp : Sp.Nonempty)
    (hle : ∀ a ∈ Sn, ∀ b ∈ Sp, a ≤ b) : (upperBounds Sn ∩ lowerBounds Sp).Nonempty := by
  obtain ⟨b₀, hb₀⟩ := hSp
  obtain ⟨c, hc⟩ := exists_isLUB_of_extremallyDisconnected hSn ⟨b₀, fun a ha ↦ hle a ha b₀ hb₀⟩
  exact ⟨c, hc.1, fun b hb ↦ hc.2 fun a ha ↦ hle a ha b hb⟩

private lemma smul_le_smul_iff_of_pos_continuousMap {Z : Type*} [TopologicalSpace Z] {r : ℝ}
    (hr : 0 < r) {f g : C(Z, ℝ)} : r • f ≤ r • g ↔ f ≤ g :=
  ⟨fun h z ↦ (mul_le_mul_iff_right₀ hr).mp (h z), fun h z ↦ (mul_le_mul_iff_right₀ hr).mpr (h z)⟩

private lemma kantorovich_step {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [ExtremallyDisconnected Z] {E : Type*} [AddCommGroup E] [Module ℝ E] (s : PointedCone ℝ E)
    (f : E →ₗ.[ℝ] C(Z, ℝ)) (nonneg : ∀ x : f.domain, (x : E) ∈ s → 0 ≤ f x)
    (dense : ∀ y : E, ∃ x : f.domain, (x : E) + y ∈ s) (hdom : f.domain ≠ ⊤) :
    ∃ g : E →ₗ.[ℝ] C(Z, ℝ), f < g ∧ ∀ x : g.domain, (x : E) ∈ s → 0 ≤ g x := by
  obtain ⟨y, -, hy⟩ : ∃ y ∈ (⊤ : Submodule ℝ E), y ∉ f.domain :=
    exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr hdom)
  obtain ⟨c, le_c, c_le⟩ :
      ∃ c : C(Z, ℝ), (∀ x : f.domain, -(x : E) - y ∈ s → f x ≤ c) ∧
        ∀ x : f.domain, (x : E) + y ∈ s → c ≤ f x := by
    let Sp : Set C(Z, ℝ) := f '' {x : f.domain | (x : E) + y ∈ s}
    let Sn : Set C(Z, ℝ) := f '' {x : f.domain | -(x : E) - y ∈ s}
    have hSn : Sn.Nonempty :=
      let ⟨x, hx⟩ := dense (-y)
      ⟨f (-x), ⟨-x, by simpa [sub_eq_add_neg] using hx, rfl⟩⟩
    have hSp : Sp.Nonempty :=
      let ⟨x, hx⟩ := dense y
      ⟨f x, ⟨x, hx, rfl⟩⟩
    obtain ⟨c, hcSn, hcSp⟩ := exists_between_of_forall_le_of_extremallyDisconnected hSn hSp (by
      rintro _ ⟨xn, hxn, rfl⟩ _ ⟨xp, hxp, rfl⟩
      have hmem := s.add_mem hxp hxn
      rw [add_assoc, add_sub_cancel, ← sub_eq_add_neg, ← AddSubgroupClass.coe_sub] at hmem
      exact sub_nonneg.mp (f.map_sub xp xn ▸ nonneg (xp - xn) hmem))
    exact ⟨c, fun x hx ↦ hcSn ⟨x, hx, rfl⟩, fun x hx ↦ hcSp ⟨x, hx, rfl⟩⟩
  have hle_sup : f ≤ f.supSpanSingleton y (-c) hy :=
    ⟨le_sup_left, fun x x' hxx' ↦ by
      rw [LinearPMap.supSpanSingleton_apply_of_mem f (-c) hy x' (hxx' ▸ x.property)]
      exact congrArg f (Subtype.ext hxx')⟩
  refine ⟨f.supSpanSingleton y (-c) hy, lt_iff_le_not_ge.mpr ⟨hle_sup, fun H ↦ ?_⟩, ?_⟩
  · have Hdom := LinearPMap.domain_mono.monotone H
    rw [LinearPMap.domain_supSpanSingleton, sup_le_iff, Submodule.span_le,
      Set.singleton_subset_iff] at Hdom
    exact hy Hdom.2
  · rintro ⟨w, hw⟩ hws
    rcases Submodule.mem_sup.mp hw with ⟨x, hx, y', hy', rfl⟩
    rcases Submodule.mem_span_singleton.mp hy' with ⟨r, rfl⟩
    simp only at hws
    rw [LinearPMap.supSpanSingleton_apply_mk f y (-c) hy x hx r, smul_neg, ← sub_eq_add_neg,
      sub_nonneg]
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · have hmem : -(r⁻¹ • x) - y ∈ s := by
        rwa [← s.smul_mem_iff (neg_pos.mpr hr), smul_sub, smul_neg, neg_smul, neg_neg, smul_smul,
          mul_inv_cancel₀ hr.ne, one_smul, sub_eq_add_neg, neg_smul, neg_neg]
      have h1 := le_c (r⁻¹ • ⟨x, hx⟩) hmem
      rwa [f.map_smul, ← smul_le_smul_iff_of_pos_continuousMap (neg_pos.mpr hr), neg_smul,
        neg_smul, neg_le_neg_iff, smul_smul, mul_inv_cancel₀ hr.ne, one_smul] at h1
    · simp only [zero_smul, add_zero] at hws
      rw [RingHom.id_apply, zero_smul]
      exact nonneg ⟨x, hx⟩ hws
    · have hmem : r⁻¹ • x + y ∈ s := by
        rwa [← s.smul_mem_iff hr, smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      have h1 := c_le (r⁻¹ • ⟨x, hx⟩) hmem
      rwa [f.map_smul, ← smul_le_smul_iff_of_pos_continuousMap hr, smul_smul,
        mul_inv_cancel₀ hr.ne', one_smul] at h1

/-- **Riesz–Kantorovich positive linear extension theorem** into `C(Z, ℝ)`: given a pointed convex
cone `s` in a real vector space `E`, a submodule `W ≤ E` such that `W + s = E`, and a positive
`ℝ`-linear map `f : W →ₗ[ℝ] C(Z, ℝ)` on `W ∩ s`, there exists a positive `ℝ`-linear extension
`g : E →ₗ[ℝ] C(Z, ℝ)` whenever `Z` is extremally disconnected, compact, and Hausdorff. -/
theorem exists_positive_linear_extension_of_extremallyDisconnected {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [ExtremallyDisconnected Z] {E : Type*}
    [AddCommGroup E] [Module ℝ E] (s : PointedCone ℝ E) (W : Submodule ℝ E)
    (f : W →ₗ[ℝ] C(Z, ℝ)) (hpos : ∀ x : W, (x : E) ∈ s → 0 ≤ f x)
    (hdense : ∀ y : E, ∃ x : W, (x : E) + y ∈ s) :
    ∃ g : E →ₗ[ℝ] C(Z, ℝ), (∀ x : W, g (x : E) = f x) ∧ ∀ x ∈ s, 0 ≤ g x := by
  let p₀ : E →ₗ.[ℝ] C(Z, ℝ) := ⟨W, f⟩
  let P : Set (E →ₗ.[ℝ] C(Z, ℝ)) := {p | ∀ x : p.domain, (x : E) ∈ s → 0 ≤ p x}
  have hchain : ∀ c ⊆ P, IsChain (· ≤ ·) c → ∀ q₀ ∈ c, ∃ ub ∈ P, ∀ z ∈ c, z ≤ ub := by
    intro c hcP hch q₀ hq₀
    have cne : c.Nonempty := ⟨q₀, hq₀⟩
    have hcd : DirectedOn (· ≤ ·) c := hch.directedOn
    refine ⟨LinearPMap.sSup c hcd, ?_, fun _ hz ↦ LinearPMap.le_sSup hcd hz⟩
    rintro ⟨x, hx⟩ hxs
    rcases (LinearPMap.mem_domain_sSup_iff cne hcd).mp hx with ⟨q, hqc, hxq⟩
    rw [show (⟨x, hx⟩ : (LinearPMap.sSup c hcd).domain) =
      ⟨(⟨x, hxq⟩ : q.domain), (LinearPMap.le_sSup hcd hqc).1 hxq⟩ from rfl,
      LinearPMap.sSup_apply hcd hqc ⟨x, hxq⟩]
    exact hcP hqc ⟨x, hxq⟩ hxs
  obtain ⟨q, hp₀q, hqP, hmax⟩ := zorn_le_nonempty₀ P hchain p₀ hpos
  have hdom : q.domain = ⊤ := by
    by_contra hne
    have hq_dense : ∀ y : E, ∃ x : q.domain, (x : E) + y ∈ s := fun y ↦
      let ⟨x, hx⟩ := hdense y
      ⟨Submodule.inclusion hp₀q.1 x, hx⟩
    obtain ⟨r, hqr, hrP⟩ := kantorovich_step s q hqP hq_dense hne
    exact hqr.ne' ((hmax hrP hqr.le).antisymm hqr.le)
  rcases q with ⟨q_dom, g⟩
  subst hdom
  refine ⟨g.comp (LinearMap.id.codRestrict ⊤ fun _ ↦ trivial), fun x ↦ (hp₀q.2 rfl).symm,
    fun x hx ↦ hqP ⟨x, trivial⟩ hx⟩

/-- Every positive `ℂ`-linear map from a unital C⋆-algebra `D` into a commutative C⋆-algebra
`C(Z, ℂ)` is automatically completely positive. -/
def completelyPositiveOfPositive {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] {D : Type*}
    [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] (Φ : D →ₚ[ℂ] C(Z, ℂ)) :
    D →CP C(Z, ℂ) where
  toLinearMap := Φ.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro f
    rw [ContinuousMap.le_def]
    intro z
    let v : Fin k → D := fun i ↦ (f i z) • (1 : D)
    have hsum := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM v
    have hterm (i j : Fin k) : star (v i) * M i j * v j = (star (f i z) * f j z) • M i j := by
      simp only [v, star_smul, star_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
        smul_smul, mul_comm (f j z)]
    simp_rw [hterm] at hsum
    simpa [map_sum, map_smul, CStarMatrix.map_apply, mul_assoc, mul_left_comm, mul_comm] using
      (Φ.map_nonneg hsum) z

theorem completelyPositiveOfPositive_def {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] (Φ : D →ₚ[ℂ] C(Z, ℂ)) :
    (completelyPositiveOfPositive Φ).toLinearMap = Φ.toLinearMap := by rfl

@[simp, grind =]
theorem completelyPositiveOfPositive_apply {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] (Φ : D →ₚ[ℂ] C(Z, ℂ))
    (d : D) : completelyPositiveOfPositive Φ d = Φ d := by rfl

private def ofRealContinuousLinearMap (Z : Type*) [TopologicalSpace Z] :
    C(Z, ℝ) →ₗ[ℝ] C(Z, ℂ) where
  toFun g := ⟨fun z ↦ (g z : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  map_add' f g := by ext z; simp
  map_smul' r g := by ext z; simp

@[simp]
private lemma ofRealContinuousLinearMap_apply {Z : Type*} [TopologicalSpace Z] (g : C(Z, ℝ))
    (z : Z) : ofRealContinuousLinearMap Z g z = (g z : ℂ) := rfl

private def reContinuousLinearMap (Z : Type*) [TopologicalSpace Z] :
    C(Z, ℂ) →ₗ[ℝ] C(Z, ℝ) where
  toFun h := ⟨fun z ↦ (h z).re, Complex.continuous_re.comp h.continuous⟩
  map_add' f g := by ext z; simp
  map_smul' r g := by ext z; simp

@[simp]
private lemma reContinuousLinearMap_apply {Z : Type*} [TopologicalSpace Z] (h : C(Z, ℂ))
    (z : Z) : reContinuousLinearMap Z h z = (h z).re := rfl

/-- **UCP injectivity of `C(Z, ℂ)`** on extremally disconnected compact Hausdorff spaces: every
unital positive `ℂ`-linear map `φ` from an operator subsystem `S : OperatorSubsystem D` of a
unital C⋆-algebra `D` into `(⊤ : OperatorSubsystem C(Z, ℂ))` extends to a unital completely
positive map `Φ : D →CP C(Z, ℂ)`. -/
theorem exists_ucp_extension_of_extremallyDisconnected {Z : Type*} [TopologicalSpace Z]
    [CompactSpace Z] [T2Space Z] [ExtremallyDisconnected Z] {D : Type*} [CStarAlgebra D]
    [PartialOrder D] [StarOrderedRing D] (S : OperatorSubsystem D)
    (φ : S →ₗ[ℂ] (⊤ : OperatorSubsystem C(Z, ℂ))) (hφ1 : OperatorSubsystem.IsUnital φ)
    (hφ_pos : OperatorSubsystem.IsPositive φ) :
    ∃ Φ : D →CP C(Z, ℂ), Φ 1 = 1 ∧ ∀ x : S, Φ (x : D) = (φ x : C(Z, ℂ)) := by
  let E := selfAdjoint D
  let s : PointedCone ℝ E :=
    { carrier := {a : E | 0 ≤ (a : D)}
      zero_mem' := le_rfl
      add_mem' := fun ha hb ↦ add_nonneg ha hb
      smul_mem' := fun c _ ha ↦ smul_nonneg c.val_nonneg ha }
  let W : Submodule ℝ E :=
    { carrier := {a : E | (a : D) ∈ S}
      zero_mem' := zero_mem S
      add_mem' := fun ha hb ↦ add_mem ha hb
      smul_mem' := fun r _ ha ↦ S.real_smul_mem r ha }
  let toS : W →ₗ[ℝ] S :=
    { toFun := fun a ↦ ⟨(a.val : D), a.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r a ↦ Subtype.ext (Complex.coe_smul r (a.val : D)).symm }
  let ψ₀ : W →ₗ[ℝ] C(Z, ℝ) :=
    (reContinuousLinearMap Z).comp
      (((OperatorSubsystem.topEquiv C(Z, ℂ)).symm.toLinearMap.restrictScalars ℝ).comp
        ((φ.restrictScalars ℝ).comp toS))
  have hψ₀_pos (a : W) (ha : (a : E) ∈ s) : 0 ≤ ψ₀ a := fun z ↦
    (Complex.le_def.mp ((hφ_pos (toS a) ha) z)).1
  have hdense (y : E) : ∃ x : W, (x : E) + y ∈ s := by
    have hsa_one : IsSelfAdjoint (‖(y : D)‖ • (1 : D)) := by
      rw [IsSelfAdjoint, star_smul, star_trivial, star_one]
    refine ⟨⟨⟨‖(y : D)‖ • (1 : D), hsa_one⟩, S.real_smul_mem ‖(y : D)‖ (one_mem S)⟩, ?_⟩
    change 0 ≤ ‖(y : D)‖ • (1 : D) + (y : D)
    have h := sub_nonneg.mpr y.property.neg_algebraMap_norm_le_self
    rwa [Algebra.algebraMap_eq_smul_one, sub_neg_eq_add, add_comm] at h
  obtain ⟨Ψ, hΨ_ext, hΨ_pos⟩ :=
    exists_positive_linear_extension_of_extremallyDisconnected s W ψ₀ hψ₀_pos hdense
  let ι := ofRealContinuousLinearMap Z
  let Φ_lin : D →ₗ[ℂ] C(Z, ℂ) :=
    { toFun := fun d ↦ ι (Ψ (ℜ d)) + Complex.I • ι (Ψ (ℑ d))
      map_add' := fun a b ↦ by simp only [map_add, smul_add]; abel
      map_smul' := fun c d ↦ by
        simp only [realPart_smul, imaginaryPart_smul, map_sub, map_add, map_smul,
          RingHom.id_apply]
        ext z
        apply Complex.ext <;> simp <;> ring }
  have hΦ_nonneg {d : D} (hd : 0 ≤ d) : 0 ≤ Φ_lin d := by
    have hsa := hd.isSelfAdjoint
    have him : ℑ d = 0 := hsa.imaginaryPart
    have hre : ℜ d ∈ s := by change 0 ≤ (ℜ d : D); rwa [hsa.coe_realPart]
    rw [ContinuousMap.le_def]
    intro z
    change (0 : ℂ) ≤ (ι (Ψ (ℜ d)) + Complex.I • ι (Ψ (ℑ d))) z
    rw [him, map_zero, map_zero, smul_zero, add_zero]
    exact Complex.le_def.mpr ⟨by simpa [ι] using ContinuousMap.le_def.mp (hΨ_pos (ℜ d) hre) z,
      by simp [ι]⟩
  let Φ_pos : D →ₚ[ℂ] C(Z, ℂ) :=
    { toLinearMap := Φ_lin
      monotone' := fun a b hab ↦
        sub_nonneg.mp (map_sub Φ_lin b a ▸ hΦ_nonneg (sub_nonneg.mpr hab)) }
  refine ⟨completelyPositiveOfPositive Φ_pos, ?_, fun x ↦ ?_⟩
  · rw [completelyPositiveOfPositive_apply]
    change ι (Ψ (ℜ (1 : D))) + Complex.I • ι (Ψ (ℑ (1 : D))) = 1
    rw [realPart_one, (IsSelfAdjoint.one D).imaginaryPart, map_zero, map_zero, smul_zero,
      add_zero, hΨ_ext ⟨(1 : E), one_mem S⟩]
    ext z
    have hφ1_val : (φ 1 : C(Z, ℂ)) = 1 :=
      congrArg Subtype.val (OperatorSubsystem.isUnital_iff.mp hφ1)
    change (((φ 1 : C(Z, ℂ)) z).re : ℂ) = 1
    simp [hφ1_val]
  · rw [completelyPositiveOfPositive_apply]
    change ι (Ψ (ℜ (x : D))) + Complex.I • ι (Ψ (ℑ (x : D))) = (φ x : C(Z, ℂ))
    let rW : W := ⟨ℜ (x : D), S.realPart_mem x.property⟩
    let imW : W := ⟨ℑ (x : D), S.imaginaryPart_mem x.property⟩
    rw [hΨ_ext rW, hΨ_ext imW]
    let rS : S := toS rW
    let imS : S := toS imW
    have hx_eq : x = rS + Complex.I • imS :=
      Subtype.ext (by simpa [rS, imS, toS] using (realPart_add_I_smul_imaginaryPart (x : D)).symm)
    have hsa_re (u : W) : ι (ψ₀ u) = (φ (toS u) : C(Z, ℂ)) := by
      ext z
      have hstar : star (toS u) = toS u := Subtype.ext u.val.property.star_eq
      have hφs := congrArg (fun v : (⊤ : OperatorSubsystem C(Z, ℂ)) ↦ (v : C(Z, ℂ)) z)
        (hφ_pos.map_star (toS u))
      rw [hstar] at hφs
      exact Complex.ext rfl (Complex.conj_eq_iff_im.mp hφs.symm).symm
    rw [hsa_re rW, hsa_re imW, hx_eq, map_add, map_smul]
    rfl

/-- Corollary of `exists_ucp_extension_of_extremallyDisconnected` for unital completely positive
operator-subsystem maps into `(⊤ : OperatorSubsystem C(Z, ℂ))`. -/
theorem exists_ucp_extension_of_isCompletelyPositive {Z : Type*} [TopologicalSpace Z]
    [CompactSpace Z] [T2Space Z] [ExtremallyDisconnected Z] {D : Type*} [CStarAlgebra D]
    [PartialOrder D] [StarOrderedRing D] (S : OperatorSubsystem D)
    (φ : S →ₗ[ℂ] (⊤ : OperatorSubsystem C(Z, ℂ))) (hφ1 : OperatorSubsystem.IsUnital φ)
    (hφ_cp : OperatorSubsystem.IsCompletelyPositive φ) :
    ∃ Φ : D →CP C(Z, ℂ), Φ 1 = 1 ∧ ∀ x : S, Φ (x : D) = (φ x : C(Z, ℂ)) :=
  exists_ucp_extension_of_extremallyDisconnected S φ hφ1 hφ_cp.isPositive

end KantorovichAndUCP

/-! ### 3. Gleason Cover C⋆-Embedding and Rigidity -/

section GleasonCoverRigidity

/-- Canonical unital `⋆`-algebra homomorphism `C(X, ℂ) →⋆ₐ[ℂ] C(GleasonCover X, ℂ)` obtained by
pulling back continuous functions along `TopologicalSpace.gleasonCoverMap X`. -/
def gleasonCoverStarAlgHom (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    C(X, ℂ) →⋆ₐ[ℂ] C(TopologicalSpace.GleasonCover X, ℂ) :=
  ContinuousMap.compStarAlgHom' ℂ ℂ
    ⟨TopologicalSpace.gleasonCoverMap X, TopologicalSpace.continuous_gleasonCoverMap⟩

theorem gleasonCoverStarAlgHom_def (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    gleasonCoverStarAlgHom X =
      ContinuousMap.compStarAlgHom' ℂ ℂ
        ⟨TopologicalSpace.gleasonCoverMap X, TopologicalSpace.continuous_gleasonCoverMap⟩ := by
  rfl

@[simp, grind =]
theorem gleasonCoverStarAlgHom_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (f : C(X, ℂ)) (p : TopologicalSpace.GleasonCover X) :
    gleasonCoverStarAlgHom X f p = f (TopologicalSpace.gleasonCoverMap X p) := by rfl

/-- `gleasonCoverStarAlgHom X` is injective for every compact Hausdorff space `X`. -/
theorem gleasonCoverStarAlgHom_injective (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] : Function.Injective (gleasonCoverStarAlgHom X) := fun f g hfg ↦ by
  ext x
  obtain ⟨p, rfl⟩ := TopologicalSpace.surjective_gleasonCoverMap (X := X) x
  simpa using congrArg (fun h : C(TopologicalSpace.GleasonCover X, ℂ) ↦ h p) hfg

/-- `gleasonCoverStarAlgHom X` is an isometry for every compact Hausdorff space `X`. -/
theorem isometry_gleasonCoverStarAlgHom (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] : Isometry (gleasonCoverStarAlgHom X) := by
  refine Isometry.of_dist_eq fun f g ↦ le_antisymm
    ((ContinuousMap.dist_le dist_nonneg).mpr fun p ↦
      ContinuousMap.dist_apply_le_dist (TopologicalSpace.gleasonCoverMap X p))
    ((ContinuousMap.dist_le dist_nonneg).mpr fun x ↦ ?_)
  obtain ⟨p, rfl⟩ := TopologicalSpace.surjective_gleasonCoverMap (X := X) x
  exact ContinuousMap.dist_apply_le_dist (f := gleasonCoverStarAlgHom X f)
    (g := gleasonCoverStarAlgHom X g) p

@[simp]
theorem norm_gleasonCoverStarAlgHom {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (f : C(X, ℂ)) : ‖gleasonCoverStarAlgHom X f‖ = ‖f‖ :=
  (isometry_gleasonCoverStarAlgHom X).norm_map_of_map_zero (map_zero _) f

private def clopenIndicator {X : Type*} [TopologicalSpace X]
    (U : TopologicalSpace.RegularOpen X) : C(TopologicalSpace.GleasonCover X, ℂ) where
  toFun := Set.indicator (StoneSpectrum.basicSet U) (fun _ ↦ (1 : ℂ))
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ StoneSpectrum.basicSet U
    · exact continuousAt_const.congr (Filter.eventuallyEq_of_mem
        ((StoneSpectrum.isOpen_basicSet U).mem_nhds hp)
        fun _ hq ↦ (Set.indicator_of_mem hq _).symm)
    · exact continuousAt_const.congr (Filter.eventuallyEq_of_mem
        ((StoneSpectrum.isClosed_basicSet U).isOpen_compl.mem_nhds hp)
        fun _ hq ↦ (Set.indicator_of_notMem hq _).symm)

private lemma clopenIndicator_apply_of_mem {X : Type*} [TopologicalSpace X]
    {U : TopologicalSpace.RegularOpen X} {p : TopologicalSpace.GleasonCover X} (hp : U ∈ p) :
    clopenIndicator U p = 1 := by
  change Set.indicator (StoneSpectrum.basicSet U) (fun _ ↦ (1 : ℂ)) p = 1
  exact Set.indicator_of_mem (StoneSpectrum.mem_basicSet.mpr hp) _

private lemma clopenIndicator_apply_of_notMem {X : Type*} [TopologicalSpace X]
    {U : TopologicalSpace.RegularOpen X} {p : TopologicalSpace.GleasonCover X} (hp : U ∉ p) :
    clopenIndicator U p = 0 := by
  change Set.indicator (StoneSpectrum.basicSet U) (fun _ ↦ (1 : ℂ)) p = 0
  exact Set.indicator_of_notMem (mt StoneSpectrum.mem_basicSet.mp hp) _

private lemma clopenIndicator_add_compl {X : Type*} [TopologicalSpace X]
    (U : TopologicalSpace.RegularOpen X) : clopenIndicator U + clopenIndicator Uᶜ = 1 := by
  ext p
  by_cases hp : U ∈ p
  · simp [clopenIndicator_apply_of_mem hp,
      clopenIndicator_apply_of_notMem (StoneSpectrum.compl_mem_iff.not.mpr (not_not.mpr hp))]
  · simp [clopenIndicator_apply_of_notMem hp,
      clopenIndicator_apply_of_mem (StoneSpectrum.compl_mem_iff.mpr hp)]

private lemma clopenIndicator_le_one {X : Type*} [TopologicalSpace X]
    (U : TopologicalSpace.RegularOpen X) : clopenIndicator U ≤ 1 := by
  rw [ContinuousMap.le_def]; intro p
  by_cases hp : U ∈ p <;>
    simp [clopenIndicator_apply_of_mem, clopenIndicator_apply_of_notMem, hp]

private lemma clopenIndicator_mul {X : Type*} [TopologicalSpace X]
    (U V : TopologicalSpace.RegularOpen X) :
    clopenIndicator U * clopenIndicator V = clopenIndicator (U ⊓ V) := by
  ext p
  by_cases hU : U ∈ p <;> by_cases hV : V ∈ p
  · simp [clopenIndicator_apply_of_mem hU, clopenIndicator_apply_of_mem hV,
      clopenIndicator_apply_of_mem (StoneSpectrum.inf_mem_iff.mpr ⟨hU, hV⟩)]
  · simp [clopenIndicator_apply_of_mem hU, clopenIndicator_apply_of_notMem hV,
      clopenIndicator_apply_of_notMem (fun h ↦ hV (StoneSpectrum.inf_mem_iff.mp h).2)]
  · simp [clopenIndicator_apply_of_notMem hU, clopenIndicator_apply_of_mem hV,
      clopenIndicator_apply_of_notMem (fun h ↦ hU (StoneSpectrum.inf_mem_iff.mp h).1)]
  · simp [clopenIndicator_apply_of_notMem hU, clopenIndicator_apply_of_notMem hV,
      clopenIndicator_apply_of_notMem (fun h ↦ hU (StoneSpectrum.inf_mem_iff.mp h).1)]

private lemma clopenIndicator_star {X : Type*} [TopologicalSpace X]
    (U : TopologicalSpace.RegularOpen X) : star (clopenIndicator U) = clopenIndicator U := by
  ext p
  by_cases hp : U ∈ p <;>
    simp [clopenIndicator_apply_of_mem, clopenIndicator_apply_of_notMem, hp]

private lemma gleasonCoverMap_mem_compl_of_notMem {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {U : TopologicalSpace.RegularOpen X}
    {p : TopologicalSpace.GleasonCover X} (hp : U ∉ p) :
    TopologicalSpace.gleasonCoverMap X p ∈ (U : Set X)ᶜ := by
  have hsub : ((Uᶜ : TopologicalSpace.RegularOpen X) : Set X) ⊆ (U : Set X)ᶜ := fun x hx hxU ↦ by
    have hbot : x ∈ ((U ⊓ Uᶜ : TopologicalSpace.RegularOpen X) : Set X) := ⟨hxU, hx⟩
    simp at hbot
  exact closure_minimal hsub U.isOpen.isClosed_compl
    (TopologicalSpace.gleasonCoverMap_mem_closure (StoneSpectrum.compl_mem_iff.mpr hp))

private lemma apply_clopenIndicator_eq_one_of_mem_basicSet {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X]
    (θ : C(TopologicalSpace.GleasonCover X, ℂ) →ₚ[ℂ] C(TopologicalSpace.GleasonCover X, ℂ))
    (hθ1 : θ 1 = 1)
    (hθ_fix : ∀ f : C(X, ℂ), θ (gleasonCoverStarAlgHom X f) = gleasonCoverStarAlgHom X f)
    (U : TopologicalSpace.RegularOpen X) {q : TopologicalSpace.GleasonCover X}
    (hq : q ∈ StoneSpectrum.basicSet U) : θ (clopenIndicator U) q = 1 := by
  have h_over_U (p : TopologicalSpace.GleasonCover X)
      (hpU : TopologicalSpace.gleasonCoverMap X p ∈ (U : Set X)) :
      θ (clopenIndicator U) p = 1 := by
    let x := TopologicalSpace.gleasonCoverMap X p
    obtain ⟨f, hf0, hf1, hf_Icc⟩ := exists_continuous_zero_one_of_isClosed
      U.isOpen.isClosed_compl isClosed_singleton
      (Set.disjoint_singleton_right.mpr (Set.notMem_compl_iff.mpr hpU))
    let fC : C(X, ℂ) := ofRealContinuousLinearMap X f
    have hle_ind : gleasonCoverStarAlgHom X fC ≤ clopenIndicator U := by
      rw [ContinuousMap.le_def]; intro r
      by_cases hr : U ∈ r
      · rw [clopenIndicator_apply_of_mem hr, gleasonCoverStarAlgHom_apply,
          ofRealContinuousLinearMap_apply]
        exact Complex.le_def.mpr ⟨by simpa using (hf_Icc _).2, by simp⟩
      · rw [clopenIndicator_apply_of_notMem hr, gleasonCoverStarAlgHom_apply,
          ofRealContinuousLinearMap_apply, hf0 (gleasonCoverMap_mem_compl_of_notMem hr)]
        simp
    have hlo : gleasonCoverStarAlgHom X fC ≤ θ (clopenIndicator U) := by
      simpa [hθ_fix fC] using θ.monotone' hle_ind
    have hhi : θ (clopenIndicator U) ≤ 1 := by
      simpa [hθ1] using θ.monotone' (clopenIndicator_le_one U)
    have hfx : gleasonCoverStarAlgHom X fC p = 1 := by simp [fC, hf1 rfl]
    exact le_antisymm (ContinuousMap.le_def.mp hhi p)
      (hfx ▸ ContinuousMap.le_def.mp hlo p)
  by_contra hne
  let W : Set (TopologicalSpace.GleasonCover X) :=
    {p | θ (clopenIndicator U) p ≠ 1} ∩ StoneSpectrum.basicSet U
  have hW_open : IsOpen W :=
    (isOpen_ne.preimage (θ (clopenIndicator U)).continuous).inter
      (StoneSpectrum.isOpen_basicSet U)
  have hqW : q ∈ W := ⟨hne, hq⟩
  obtain ⟨_, ⟨V, rfl⟩, hqV, hVW⟩ :=
    StoneSpectrum.isTopologicalBasis_range_basicSet.exists_subset_of_mem_open hqW hW_open
  obtain ⟨x, hxV⟩ := TopologicalSpace.RegularOpen.coe_nonempty.mpr
    (fun hbot ↦ q.bot_notMem (hbot ▸ StoneSpectrum.mem_basicSet.mp hqV))
  have hVU : V ≤ U := StoneSpectrum.basicSet_subset_iff.mp (hVW.trans Set.inter_subset_right)
  obtain ⟨p, hpx⟩ := TopologicalSpace.surjective_gleasonCoverMap (X := X) x
  have hofSet : TopologicalSpace.RegularOpen.ofSet (V : Set X) = V :=
    TopologicalSpace.RegularOpen.ext V.interior_closure_coe
  have hpV : p ∈ StoneSpectrum.basicSet V := by
    rw [StoneSpectrum.mem_basicSet, ← hofSet]
    exact TopologicalSpace.mem_gleasonCover_ofSet_of_isOpen V.isOpen (hpx.symm ▸ hxV)
  exact (hVW hpV).1 (h_over_U p (hpx.symm ▸ hVU hxV))

/-- **Rigidity of the Gleason cover C⋆-embedding**: every unital positive `ℂ`-linear endomorphism
`θ` of `C(GleasonCover X, ℂ)` that fixes the image of `gleasonCoverStarAlgHom X` is the identity
map. -/
theorem gleasonCoverStarAlgHom_rigid {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (θ : C(TopologicalSpace.GleasonCover X, ℂ) →ₚ[ℂ] C(TopologicalSpace.GleasonCover X, ℂ))
    (hθ1 : θ 1 = 1)
    (hθ_fix : ∀ f : C(X, ℂ), θ (gleasonCoverStarAlgHom X f) = gleasonCoverStarAlgHom X f)
    (g : C(TopologicalSpace.GleasonCover X, ℂ)) : θ g = g := by
  have hθ_ind (U : TopologicalSpace.RegularOpen X) :
      θ (clopenIndicator U) = clopenIndicator U := by
    ext q
    by_cases hq : U ∈ q
    · rw [clopenIndicator_apply_of_mem hq]
      exact apply_clopenIndicator_eq_one_of_mem_basicSet θ hθ1 hθ_fix U
        (StoneSpectrum.mem_basicSet.mpr hq)
    · have h1 := apply_clopenIndicator_eq_one_of_mem_basicSet θ hθ1 hθ_fix Uᶜ
        (StoneSpectrum.mem_basicSet.mpr (StoneSpectrum.compl_mem_iff.mpr hq))
      have hsum : θ (clopenIndicator U) q + θ (clopenIndicator Uᶜ) q = 1 := by
        simpa [map_add] using congrArg (fun k : C(TopologicalSpace.GleasonCover X, ℂ) ↦ k q)
          (show θ (clopenIndicator U + clopenIndicator Uᶜ) = 1 by
            rw [clopenIndicator_add_compl, hθ1])
      rw [clopenIndicator_apply_of_notMem hq]
      rw [h1] at hsum
      exact add_right_cancel (hsum.trans (zero_add 1).symm)
  let R : Set C(TopologicalSpace.GleasonCover X, ℂ) := Set.range (clopenIndicator (X := X))
  let M : Submodule ℂ C(TopologicalSpace.GleasonCover X, ℂ) := Submodule.span ℂ R
  have hone_M : (1 : C(TopologicalSpace.GleasonCover X, ℂ)) ∈ M := by
    have htop : clopenIndicator (⊤ : TopologicalSpace.RegularOpen X) = 1 := by
      ext p; exact clopenIndicator_apply_of_mem p.top_mem
    exact htop ▸ Submodule.subset_span ⟨⊤, rfl⟩
  have hmul_left (U : TopologicalSpace.RegularOpen X) {b : C(TopologicalSpace.GleasonCover X, ℂ)}
      (hb : b ∈ M) : clopenIndicator U * b ∈ M := by
    have hle : M ≤ M.comap (LinearMap.mulLeft ℂ (clopenIndicator U)) :=
      Submodule.span_le.mpr (by
        rintro _ ⟨V, rfl⟩
        change clopenIndicator U * clopenIndicator V ∈ M
        rw [clopenIndicator_mul]
        exact Submodule.subset_span ⟨U ⊓ V, rfl⟩)
    exact hle hb
  have hmul_M (a b : C(TopologicalSpace.GleasonCover X, ℂ)) (ha : a ∈ M) (hb : b ∈ M) :
      a * b ∈ M := by
    have hle : M ≤ M.comap (LinearMap.mulRight ℂ b) :=
      Submodule.span_le.mpr (by rintro _ ⟨U, rfl⟩; exact hmul_left U hb)
    exact hle ha
  let A : StarSubalgebra ℂ C(TopologicalSpace.GleasonCover X, ℂ) :=
    { toSubalgebra := M.toSubalgebra hone_M hmul_M
      star_mem' := fun {a} (ha : a ∈ M) ↦
        Submodule.span_induction (p := fun x _ ↦ star x ∈ M)
          (by rintro _ ⟨U, rfl⟩; rw [clopenIndicator_star]; exact Submodule.subset_span ⟨U, rfl⟩)
          (by simp) (fun x y _ _ hx hy ↦ by rw [star_add]; exact M.add_mem hx hy)
          (fun c x _ hx ↦ by rw [star_smul]; exact M.smul_mem (star c) hx) ha }
  have hsep : A.SeparatesPoints := by
    intro p q hpq
    have hne_mem : ∃ U : TopologicalSpace.RegularOpen X, ¬ (U ∈ p ↔ U ∈ q) := by
      by_contra! hall; exact hpq (SetLike.ext hall)
    obtain ⟨U, hU⟩ := hne_mem
    refine ⟨clopenIndicator U, ⟨clopenIndicator U, Submodule.subset_span ⟨U, rfl⟩, rfl⟩, ?_⟩
    by_cases hp : U ∈ p
    · have hq : U ∉ q := fun hq ↦ hU ⟨fun _ ↦ hq, fun _ ↦ hp⟩
      simp [clopenIndicator_apply_of_mem hp, clopenIndicator_apply_of_notMem hq]
    · have hq : U ∈ q := by_contra fun hq ↦ hU ⟨fun h ↦ absurd h hp, fun h ↦ absurd h hq⟩
      simp [clopenIndicator_apply_of_notMem hp, clopenIndicator_apply_of_mem hq]
  have hdense_A : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let eqSub : Submodule ℂ C(TopologicalSpace.GleasonCover X, ℂ) :=
    LinearMap.eqLocus θ.toLinearMap LinearMap.id
  have hA_sub : (A : Set C(TopologicalSpace.GleasonCover X, ℂ)) ⊆ (eqSub : Set _) :=
    Submodule.span_le.mpr (by rintro _ ⟨U, rfl⟩; exact hθ_ind U)
  have htop_mem : g ∈ (A.topologicalClosure : Set C(TopologicalSpace.GleasonCover X, ℂ)) := by
    rw [hdense_A]; trivial
  exact closure_minimal hA_sub (isClosed_eq (map_continuous θ) continuous_id) htop_mem

/-- Complete-positivity specialization of `gleasonCoverStarAlgHom_rigid`: every unital completely
positive endomorphism of `C(GleasonCover X, ℂ)` fixing the image of `gleasonCoverStarAlgHom X` is
the identity. -/
theorem gleasonCoverStarAlgHom_rigid_cp {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X]
    (θ : C(TopologicalSpace.GleasonCover X, ℂ) →CP C(TopologicalSpace.GleasonCover X, ℂ))
    (hθ1 : θ 1 = 1)
    (hθ_fix : ∀ f : C(X, ℂ), θ (gleasonCoverStarAlgHom X f) = gleasonCoverStarAlgHom X f)
    (g : C(TopologicalSpace.GleasonCover X, ℂ)) : θ g = g :=
  gleasonCoverStarAlgHom_rigid ⟨θ.toLinearMap, OrderHomClass.mono θ⟩ hθ1 hθ_fix g

end GleasonCoverRigidity

/-! ### 4. Separating Witnesses on `[0, 1]` and its Gleason Cover -/

section Witnesses

/-- Positive witness: on the Gleason cover of `Set.Icc (0 : ℝ) 1`, every nonempty bounded-above
family of real-valued continuous functions admits a least upper bound. -/
theorem exists_isLUB_gleasonCover_unitInterval
    {S : Set C(TopologicalSpace.GleasonCover (Set.Icc (0 : ℝ) 1), ℝ)} (hne : S.Nonempty)
    (hbdd : BddAbove S) :
    ∃ g : C(TopologicalSpace.GleasonCover (Set.Icc (0 : ℝ) 1), ℝ), IsLUB S g :=
  exists_isLUB_of_extremallyDisconnected hne hbdd

/-- Joint non-degeneracy and rigidity witness on the Gleason cover of `Set.Icc (0 : ℝ) 1`:
the cover is nontrivial, `gleasonCoverStarAlgHom` is isometric, and any unital completely positive
self-map fixing `C(Set.Icc (0 : ℝ) 1, ℂ)` is the identity. -/
theorem gleasonCover_unitInterval_nontrivial_and_rigid :
    Nontrivial (TopologicalSpace.GleasonCover (Set.Icc (0 : ℝ) 1)) ∧
      Isometry (gleasonCoverStarAlgHom (Set.Icc (0 : ℝ) 1)) ∧
      ∀ θ : C(TopologicalSpace.GleasonCover (Set.Icc (0 : ℝ) 1), ℂ) →CP
          C(TopologicalSpace.GleasonCover (Set.Icc (0 : ℝ) 1), ℂ),
        θ 1 = 1 →
        (∀ f : C(Set.Icc (0 : ℝ) 1, ℂ),
          θ (gleasonCoverStarAlgHom (Set.Icc (0 : ℝ) 1) f) =
            gleasonCoverStarAlgHom (Set.Icc (0 : ℝ) 1) f) →
        ∀ g, θ g = g := by
  refine ⟨?_, isometry_gleasonCoverStarAlgHom _, fun θ h1 hfix g ↦
    gleasonCoverStarAlgHom_rigid_cp θ h1 hfix g⟩
  obtain ⟨p₀, hp₀⟩ :=
    TopologicalSpace.surjective_gleasonCoverMap (X := Set.Icc (0 : ℝ) 1) ⟨0, by norm_num⟩
  obtain ⟨p₁, hp₁⟩ :=
    TopologicalSpace.surjective_gleasonCoverMap (X := Set.Icc (0 : ℝ) 1) ⟨1, by norm_num⟩
  refine ⟨p₀, p₁, fun heq ↦ ?_⟩
  have hval : (0 : ℝ) = 1 := congrArg Subtype.val (hp₀.symm.trans (heq ▸ hp₁))
  norm_num at hval

/-- Negative witness: `C(Set.Icc (0 : ℝ) 1, ℝ)` is not Dedekind complete; the bounded nonempty
family of continuous ramp approximations to the indicator of `(1/2, 1]` admits no least upper
bound in `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem exists_nonempty_bddAbove_not_exists_isLUB_unitInterval :
    ∃ S : Set C(Set.Icc (0 : ℝ) 1, ℝ),
      S.Nonempty ∧ BddAbove S ∧ ¬ ∃ g : C(Set.Icc (0 : ℝ) 1, ℝ), IsLUB S g := by
  let ramp : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun n ↦
    ⟨fun x ↦ max 0 (min 1 (((n : ℝ) + 1) * ((x : ℝ) - 1 / 2))),
      continuous_const.max (continuous_const.min
        (continuous_const.mul (continuous_subtypeVal.sub continuous_const)))⟩
  refine ⟨Set.range ramp, ⟨ramp 0, 0, rfl⟩, ⟨1, ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩ x; exact max_le zero_le_one (min_le_left 1 _)
  · rintro ⟨g, hg⟩
    have hg_le_zero (x : Set.Icc (0 : ℝ) 1) (hx : (x : ℝ) < 1 / 2) : g x ≤ 0 := by
      let δ : ℝ := 1 / 2 - (x : ℝ)
      have hδ : 0 < δ := sub_pos.mpr hx
      let h : C(Set.Icc (0 : ℝ) 1, ℝ) :=
        ⟨fun y ↦ max 0 (min 1 (δ⁻¹ * ((y : ℝ) - (x : ℝ)))),
          continuous_const.max (continuous_const.min
            (continuous_const.mul (continuous_subtypeVal.sub continuous_const)))⟩
      have hh_ub : h ∈ upperBounds (Set.range ramp) := by
        rintro _ ⟨n, rfl⟩ y
        by_cases hy : (y : ℝ) ≤ 1 / 2
        · have hle : ((n : ℝ) + 1) * ((y : ℝ) - 1 / 2) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hy)
          change max 0 (min 1 _) ≤ max 0 _
          rw [max_eq_left (min_le_of_right_le hle)]
          exact le_max_left 0 _
        · push Not at hy
          have h1 : 1 ≤ δ⁻¹ * ((y : ℝ) - (x : ℝ)) := by
            rw [le_inv_mul_iff₀ hδ]; dsimp [δ]; linarith
          change max 0 (min 1 _) ≤ max 0 (min 1 (δ⁻¹ * ((y : ℝ) - (x : ℝ))))
          rw [min_eq_left h1, max_eq_right zero_le_one]
          exact max_le zero_le_one (min_le_left 1 _)
      simpa [h] using (hg.2 hh_ub x : g x ≤ h x)
    have hone_le_g (x : Set.Icc (0 : ℝ) 1) (hx : 1 / 2 < (x : ℝ)) : 1 ≤ g x := by
      obtain ⟨n, hn⟩ := exists_nat_ge (((x : ℝ) - 1 / 2)⁻¹)
      have hpos : 0 < (x : ℝ) - 1 / 2 := sub_pos.mpr hx
      have h1 : 1 ≤ ((n : ℝ) + 1) * ((x : ℝ) - 1 / 2) := by
        rw [mul_comm, ← inv_le_iff_one_le_mul₀' hpos]
        exact hn.trans (by linarith)
      have hramp1 : ramp n x = 1 := by
        change max 0 (min 1 (((n : ℝ) + 1) * ((x : ℝ) - 1 / 2))) = 1
        rw [min_eq_left h1, max_eq_right zero_le_one]
      have hgle : ramp n x ≤ g x := hg.1 ⟨n, rfl⟩ x
      rwa [hramp1] at hgle
    let mid : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    obtain ⟨ε, hε, hcont⟩ :=
      Metric.continuousAt_iff.mp (g.continuous.continuousAt (x := mid)) (1 / 2) (by norm_num)
    let d : ℝ := min (ε / 2) (1 / 4)
    have hd_pos : 0 < d := lt_min (half_pos hε) (by norm_num)
    have hd_le : d ≤ 1 / 4 := min_le_right _ _
    have hd_lt_eps : d < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2 - d, by constructor <;> linarith⟩
    let x₂ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2 + d, by constructor <;> linarith⟩
    have hc₁ : |g x₁ - g mid| < 1 / 2 := hcont (by
      change |(1 / 2 - d) - 1 / 2| < ε; rwa [sub_sub_cancel_left, abs_neg, abs_of_pos hd_pos])
    have hc₂ : |g x₂ - g mid| < 1 / 2 := hcont (by
      change |(1 / 2 + d) - 1 / 2| < ε; rwa [add_sub_cancel_left, abs_of_pos hd_pos])
    have hg₁ : g x₁ ≤ 0 := hg_le_zero x₁ (by change 1 / 2 - d < 1 / 2; linarith)
    have hg₂ : 1 ≤ g x₂ := hone_le_g x₂ (by change 1 / 2 < 1 / 2 + d; linarith)
    rw [abs_lt] at hc₁ hc₂
    linarith

/-- Corollary of the Stone–Nakano theorem and the ramp counterexample: the closed unit interval
`Set.Icc (0 : ℝ) 1` is not extremally disconnected. -/
theorem not_extremallyDisconnected_unitInterval :
    ¬ ExtremallyDisconnected (Set.Icc (0 : ℝ) 1) := fun _ ↦
  let ⟨_, hne, hbdd, hno⟩ := exists_nonempty_bddAbove_not_exists_isLUB_unitInterval
  hno (exists_isLUB_of_extremallyDisconnected hne hbdd)

end Witnesses

end ContinuousMap
