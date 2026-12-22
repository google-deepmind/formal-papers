/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.Separation.CompletelyRegular
public import PaperLib.Optimization.MetricRegularity.LinearOpenness

import PaperLib.Topology.Compactification.Basic

/-!
# Quasi-Continuous Correspondences and Čoban–Kenderov–Revalski Generic Upper Semicontinuity

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module develops
quasi-continuous set-valued maps (`PaperLib.SetValuedMap.IsQuasiContinuous`), subspace openness
(`PaperLib.SetValuedMap.IsOpenIntoSubspace`), the closed-graph property of compact-valued upper
hemicontinuous correspondences (`PaperLib.UpperHemicontinuous.isClosed_graph`), and the
Čoban–Kenderov–Revalski generic single-valuedness, compact-valuedness, and upper hemicontinuity
theorems on Baire spaces (`PaperLib.SetValuedMap.exists_isGδ_dense_singleton_upperHemicontinuousAt`
and
`PaperLib.SetValuedMap.exists_isGδ_dense_isCompact_upperHemicontinuousAt_of_isGδ_stoneCechUnit`),
together with Čech-completeness sufficient conditions for locally compact and completely metrizable
subspaces, multi-valued positive witnesses on `ℝ`, and a rational-fiber sharpness counterexample
over `ℚ`.

## Main definitions

- `PaperLib.SetValuedMap.IsQuasiContinuous`: quasi-continuity of a correspondence `Φ : Z → Set T`.
- `PaperLib.SetValuedMap.IsOpenIntoSubspace`: openness of a correspondence `Φ : Z → Set T` into
  a subspace `G ⊆ T`.
- `PaperLib.SetValuedMap.signJumpCorrespondence`: multi-valued sign-jump correspondence on `ℝ`.
- `PaperLib.SetValuedMap.ratFibers`: rational-fiber correspondence `ℝ → Set ℚ`.

## Main results

- `PaperLib.SetValuedMap.isQuasiContinuous_of_prod_open`,
  `PaperLib.Continuous.isQuasiContinuous_singleton`: product-rectangle reduction for
  quasi-continuity and continuous singleton correspondences.
- `PaperLib.SetValuedMap.isOpenIntoSubspace_of_forall_mem_exists_open`,
  `PaperLib.SetValuedMap.isOpenIntoSubspace_of_prod_open`,
  `PaperLib.IsOpenMap.isOpenIntoSubspace_singleton`: ambient-neighborhood, product-rectangle, and
  open-map criteria for subspace openness.
- `PaperLib.UpperHemicontinuous.isClosed_graph`: closed-graph lemma for compact-valued upper
  hemicontinuous correspondences into Hausdorff spaces.
- `PaperLib.SetValuedMap.exists_isGδ_dense_singleton_upperHemicontinuousAt`:
  Čoban–Kenderov–Revalski generic single-valuedness and upper hemicontinuity on a dense `Gδ`
  subset of a Baire domain when the target subspace `G` admits a dense completely metrizable
  subset.
- `PaperLib.SetValuedMap.isGδ_range_stoneCechUnit_of_locallyCompactSpace`,
  `PaperLib.SetValuedMap.isGδ_range_stoneCechUnit_of_isCompletelyMetrizableSpace`:
  Čech-completeness of locally compact Tychonoff and completely metrizable spaces.
- `PaperLib.SetValuedMap.exists_isGδ_dense_isCompact_upperHemicontinuousAt_of_isGδ_stoneCechUnit`,
  `PaperLib.SetValuedMap.exists_isGδ_dense_isCompact_upperHemicontinuousAt_of_locallyCompactSpace`:
  Čoban–Kenderov–Revalski generic nonempty compact-valuedness and upper hemicontinuity on a dense
  `Gδ` subset of a Baire domain.
- `PaperLib.SetValuedMap.not_exists_isGδ_dense_subset_dom_ratFibers`,
  `PaperLib.SetValuedMap.not_exists_dense_isCompletelyMetrizableSpace_rat`,
  `PaperLib.SetValuedMap.not_exists_dense_isGδ_stoneCechUnit_rat`: rational-fiber sharpness
  counterexamples refuting both generic theorems without target completeness.

## References

- M. M. Čoban, P. S. Kenderov, and J. P. Revalski, *Generic well-posedness of optimization
  problems in topological spaces*, Mathematika **36** (1989), 301–324,
  DOI: `10.1112/s0025579300013152`.
- S. Kempisty, *Sur les fonctions quasicontinues*, Fund. Math. **19** (1932), 184–197,
  DOI: `10.4064/fm-19-1-184-197`.
- G. Beer, *On a generic optimization theorem of Petar Kenderov*, Nonlinear Anal. (1988),
  DOI: `10.1016/0362-546x(88)90020-x`.
- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics **156**,
  Springer, 1995, DOI: `10.1007/978-1-4612-4190-4`, ISBN `9781461241904`.
- Ľ. Holá, D. Holý, and W. Moors, *USCO and Quasicontinuous Mappings*, De Gruyter, 2021,
  DOI: `10.1515/9783110750188`, ISBN `9783110750188`.
* D. Gaumont, D. Kamburova, J. P. Revalski, *Generic variational principles for supinf problems
  with constraints*, arXiv:2609.28289 (2026) (source licensed under CC BY 4.0).

## Tags

quasi-continuous correspondence, upper hemicontinuity, Baire space, Čech-complete, Stone–Čech
compactification, Čoban–Kenderov–Revalski theorem
-/

public section

open Filter Set TopologicalSpace Topology
open _root_.SetValuedMap (dom graph preimage mem_dom_iff mem_graph_iff mem_image_iff
  mem_preimage_iff dom_eq_univ_of_nonempty image_mono)

namespace PaperLib

/-! ### Quasi-Continuity, Subspace Openness, and Closed Graphs -/

section BasicAPI

namespace SetValuedMap

variable {Z T X Y : Type*}

/-- For any correspondence `Φ : Z → Set T`, sets `U : Set Z`, and `V : Set T`, the image `Φ(U)`
meets `V` if and only if `U` meets the lower inverse `preimage Φ V`. -/
lemma image_inter_nonempty_iff_inter_preimage_nonempty {Φ : Z → Set T} {U : Set Z} {V : Set T} :
    (_root_.SetValuedMap.image Φ U ∩ V).Nonempty ↔ (U ∩ preimage Φ V).Nonempty :=
  ⟨fun ⟨t, htU, htV⟩ ↦
    let ⟨z, hzU, htz⟩ := mem_image_iff.mp htU
    ⟨z, hzU, mem_preimage_iff.mpr ⟨t, htz, htV⟩⟩,
   fun ⟨z, hzU, hzV⟩ ↦
    let ⟨t, htz, htV⟩ := mem_preimage_iff.mp hzV
    ⟨t, mem_image_iff.mpr ⟨z, hzU, htz⟩, htV⟩⟩

/-- The set-valued image of `S` under a singleton correspondence `z ↦ {f z}` equals `f '' S`. -/
@[simp]
lemma image_singletonMap (f : Z → T) (S : Set Z) :
    _root_.SetValuedMap.image (fun z ↦ ({f z} : Set T)) S = f '' S := by
  ext t
  simp only [mem_image_iff, mem_singleton_iff, mem_image]
  exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨z, hz, h.symm⟩, fun ⟨z, hz, h⟩ ↦ ⟨z, hz, h.symm⟩⟩

/-- The effective domain of a singleton correspondence `z ↦ {f z}` is `Set.univ`. -/
@[simp]
lemma dom_singletonMap (f : Z → T) : dom (fun z ↦ ({f z} : Set T)) = Set.univ :=
  dom_eq_univ_of_nonempty fun z ↦ singleton_nonempty (f z)

/-- The graph of a singleton correspondence `z ↦ {f z}` is `{p : Z × T | p.2 = f p.1}`. -/
lemma graph_singletonMap (f : Z → T) :
    graph (fun z ↦ ({f z} : Set T)) = {p : Z × T | p.2 = f p.1} := by
  ext ⟨z, t⟩; simp [mem_graph_iff]

end SetValuedMap

end BasicAPI

section QuasiContinuityAndOpenness

variable {Z T X Y : Type*} [TopologicalSpace Z] [TopologicalSpace T]

namespace SetValuedMap

/-- A correspondence `Φ : Z → Set T` between topological spaces is *quasi-continuous* if for every
open set `U ⊆ Z` and every open set `V ⊆ T` such that `Φ(U) ∩ V` is nonempty, there exists a
nonempty open subset `U' ⊆ U` with `Φ(U') ⊆ V`. -/
@[expose]
def IsQuasiContinuous (Φ : Z → Set T) : Prop :=
  ∀ ⦃U : Set Z⦄ ⦃V : Set T⦄, IsOpen U → IsOpen V →
    (_root_.SetValuedMap.image Φ U ∩ V).Nonempty →
      ∃ U' : Set Z, U' ⊆ U ∧ IsOpen U' ∧ U'.Nonempty ∧ _root_.SetValuedMap.image Φ U' ⊆ V

/-- Definitional unfolding of `PaperLib.SetValuedMap.IsQuasiContinuous`. -/
lemma isQuasiContinuous_def (Φ : Z → Set T) :
    IsQuasiContinuous Φ =
      (∀ ⦃U : Set Z⦄ ⦃V : Set T⦄, IsOpen U → IsOpen V →
        (_root_.SetValuedMap.image Φ U ∩ V).Nonempty →
          ∃ U' : Set Z, U' ⊆ U ∧ IsOpen U' ∧ U'.Nonempty ∧
            _root_.SetValuedMap.image Φ U' ⊆ V) := rfl

/-- Characterization of `PaperLib.SetValuedMap.IsQuasiContinuous`. -/
lemma isQuasiContinuous_iff {Φ : Z → Set T} :
    IsQuasiContinuous Φ ↔
      ∀ ⦃U : Set Z⦄ ⦃V : Set T⦄, IsOpen U → IsOpen V →
        (_root_.SetValuedMap.image Φ U ∩ V).Nonempty →
          ∃ U' : Set Z, U' ⊆ U ∧ IsOpen U' ∧ U'.Nonempty ∧
            _root_.SetValuedMap.image Φ U' ⊆ V := Iff.rfl

/-- Reformulation of `PaperLib.SetValuedMap.IsQuasiContinuous` using `SetValuedMap.preimage`. -/
lemma isQuasiContinuous_iff_preimage {Φ : Z → Set T} :
    IsQuasiContinuous Φ ↔
      ∀ ⦃U : Set Z⦄ ⦃V : Set T⦄, IsOpen U → IsOpen V → (U ∩ preimage Φ V).Nonempty →
        ∃ U' : Set Z, U' ⊆ U ∧ IsOpen U' ∧ U'.Nonempty ∧ _root_.SetValuedMap.image Φ U' ⊆ V := by
  simp only [isQuasiContinuous_iff, image_inter_nonempty_iff_inter_preimage_nonempty]

/-- Product-rectangle reduction for quasi-continuity: a correspondence `Φ : Z → Set (X × Y)` into
a product of topological spaces is quasi-continuous whenever the quasi-continuity condition holds
for all open `W ⊆ Z` and all open rectangles `U ×ˢ V ⊆ X × Y`. -/
lemma isQuasiContinuous_of_prod_open [TopologicalSpace X] [TopologicalSpace Y]
    {Φ : Z → Set (X × Y)}
    (h : ∀ ⦃W : Set Z⦄ ⦃U : Set X⦄ ⦃V : Set Y⦄,
      IsOpen W → IsOpen U → IsOpen V → (_root_.SetValuedMap.image Φ W ∩ (U ×ˢ V)).Nonempty →
        ∃ W' : Set Z, W' ⊆ W ∧ IsOpen W' ∧ W'.Nonempty ∧
          _root_.SetValuedMap.image Φ W' ⊆ U ×ˢ V) :
    IsQuasiContinuous Φ := by
  intro W Ω hW hΩ ⟨p, hpW, hpΩ⟩
  obtain ⟨U, V, hU, hV, hpU, hpV, hUV⟩ := isOpen_prod_iff.mp hΩ p.1 p.2 hpΩ
  obtain ⟨W', hW'W, hW'o, hW'ne, hW'sub⟩ := h hW hU hV ⟨p, hpW, ⟨hpU, hpV⟩⟩
  exact ⟨W', hW'W, hW'o, hW'ne, hW'sub.trans hUV⟩

end SetValuedMap

/-- Every continuous single-valued map `f : Z → T` induces a quasi-continuous singleton
correspondence `z ↦ {f z}`. -/
lemma Continuous.isQuasiContinuous_singleton {f : Z → T} (hf : Continuous f) :
    SetValuedMap.IsQuasiContinuous (fun z ↦ {f z}) := by
  intro U V hU hV hne
  rw [SetValuedMap.image_singletonMap] at hne
  rcases hne with ⟨_, ⟨z₀, hz₀U, rfl⟩, hz₀V⟩
  refine ⟨U ∩ f ⁻¹' V, inter_subset_left, hU.inter (hV.preimage hf), ⟨z₀, hz₀U, hz₀V⟩, ?_⟩
  rw [SetValuedMap.image_singletonMap]
  rintro _ ⟨z, ⟨-, hzV⟩, rfl⟩
  exact hzV

namespace SetValuedMap

/-- A correspondence `Φ : Z → Set T` is *open into the subspace* `G : Set T` if every fiber `Φ z`
is contained in `G` and, for every open set `O ⊆ Z`, the trace `(Subtype.val : G → T) ⁻¹' Φ(O)` is
open in the subspace topology on `G`. -/
@[expose]
def IsOpenIntoSubspace (Φ : Z → Set T) (G : Set T) : Prop :=
  (∀ z : Z, Φ z ⊆ G) ∧
    ∀ ⦃O : Set Z⦄, IsOpen O → IsOpen ((Subtype.val : G → T) ⁻¹' _root_.SetValuedMap.image Φ O)

/-- Definitional unfolding of `PaperLib.SetValuedMap.IsOpenIntoSubspace`. -/
lemma isOpenIntoSubspace_def (Φ : Z → Set T) (G : Set T) :
    IsOpenIntoSubspace Φ G =
      ((∀ z : Z, Φ z ⊆ G) ∧
        ∀ ⦃O : Set Z⦄, IsOpen O →
          IsOpen ((Subtype.val : G → T) ⁻¹' _root_.SetValuedMap.image Φ O)) := rfl

/-- Characterization of `PaperLib.SetValuedMap.IsOpenIntoSubspace`. -/
lemma isOpenIntoSubspace_iff {Φ : Z → Set T} {G : Set T} :
    IsOpenIntoSubspace Φ G ↔
      (∀ z : Z, Φ z ⊆ G) ∧
        ∀ ⦃O : Set Z⦄, IsOpen O →
          IsOpen ((Subtype.val : G → T) ⁻¹' _root_.SetValuedMap.image Φ O) := Iff.rfl

/-- If `Φ` is open into `G`, then `Φ z ⊆ G` for every `z : Z`. -/
lemma IsOpenIntoSubspace.subset {Φ : Z → Set T} {G : Set T}
    (h : IsOpenIntoSubspace Φ G) (z : Z) : Φ z ⊆ G := h.1 z

/-- If `Φ` is open into `G`, then `image Φ S ⊆ G` for every `S : Set Z`. -/
lemma IsOpenIntoSubspace.image_subset {Φ : Z → Set T} {G : Set T}
    (h : IsOpenIntoSubspace Φ G) (S : Set Z) : _root_.SetValuedMap.image Φ S ⊆ G :=
  fun _ ht ↦ let ⟨z, _, htz⟩ := mem_image_iff.mp ht; h.subset z htz

/-- If `Φ` is open into `G` and `O ⊆ Z` is open, then `(Subtype.val : G → T) ⁻¹' image Φ O` is
open in `G`. -/
lemma IsOpenIntoSubspace.isOpen_preimage {Φ : Z → Set T} {G : Set T}
    (h : IsOpenIntoSubspace Φ G) {O : Set Z} (hO : IsOpen O) :
    IsOpen ((Subtype.val : G → T) ⁻¹' _root_.SetValuedMap.image Φ O) := h.2 hO

/-- Openness into `Set.univ : Set T` is equivalent to mapping open subsets of `Z` to open subsets
of `T`. -/
lemma isOpenIntoSubspace_univ_iff {Φ : Z → Set T} :
    IsOpenIntoSubspace Φ Set.univ ↔
      ∀ ⦃O : Set Z⦄, IsOpen O → IsOpen (_root_.SetValuedMap.image Φ O) := by
  refine ⟨fun h O hO ↦ ?_, fun h ↦ ⟨fun _ ↦ subset_univ _, fun O hO ↦ ?_⟩⟩
  · obtain ⟨W, hW, hW_eq⟩ := isOpen_induced_iff.mp (h.isOpen_preimage hO)
    convert hW
    ext t
    have ht : (⟨t, trivial⟩ : (Set.univ : Set T)) ∈ (Subtype.val ⁻¹' W) ↔
        (⟨t, trivial⟩ : (Set.univ : Set T)) ∈ Subtype.val ⁻¹' _root_.SetValuedMap.image Φ O := by
      rw [hW_eq]
    simpa using ht.symm
  · exact (h hO).preimage continuous_subtypeVal

/-- Pointwise ambient-neighborhood criterion for `IsOpenIntoSubspace`: if every fiber `Φ z` lies in
`G` and for every open `O ⊆ Z` and every `p ∈ Φ(O)` there exists an ambient open neighborhood
`W ⊆ T` of `p` satisfying `W ∩ G ⊆ Φ(O)`, then `Φ` is open into `G`. -/
lemma isOpenIntoSubspace_of_forall_mem_exists_open {Φ : Z → Set T} {G : Set T}
    (hsub : ∀ z : Z, Φ z ⊆ G)
    (hopen : ∀ O : Set Z, IsOpen O → ∀ p ∈ _root_.SetValuedMap.image Φ O,
      ∃ W : Set T, IsOpen W ∧ p ∈ W ∧ W ∩ G ⊆ _root_.SetValuedMap.image Φ O) :
    IsOpenIntoSubspace Φ G := by
  refine ⟨hsub, fun O hO ↦ isOpen_iff_forall_mem_open.mpr fun g hg ↦ ?_⟩
  obtain ⟨W, hW, hgW, hWG⟩ := hopen O hO g.val hg
  exact ⟨Subtype.val ⁻¹' W, fun g' hg' ↦ hWG ⟨hg', g'.property⟩,
    hW.preimage continuous_subtypeVal, hgW⟩

/-- Product-rectangle criterion for `IsOpenIntoSubspace` into `G ⊆ X × Y`. -/
lemma isOpenIntoSubspace_of_prod_open [TopologicalSpace X] [TopologicalSpace Y]
    {Φ : Z → Set (X × Y)} {G : Set (X × Y)} (hsub : ∀ z : Z, Φ z ⊆ G)
    (hopen : ∀ O : Set Z, IsOpen O → ∀ p ∈ _root_.SetValuedMap.image Φ O,
      ∃ (U : Set X) (V : Set Y), IsOpen U ∧ IsOpen V ∧ p ∈ U ×ˢ V ∧
        (U ×ˢ V) ∩ G ⊆ _root_.SetValuedMap.image Φ O) :
    IsOpenIntoSubspace Φ G := by
  refine isOpenIntoSubspace_of_forall_mem_exists_open hsub fun O hO p hp ↦ ?_
  obtain ⟨U, V, hU, hV, hpUV, hUVG⟩ := hopen O hO p hp
  exact ⟨U ×ˢ V, hU.prod hV, hpUV, hUVG⟩

end SetValuedMap

/-- Every open map `f : Z → T` induces a singleton correspondence `z ↦ {f z}` that is open into
`Set.univ : Set T`. -/
lemma IsOpenMap.isOpenIntoSubspace_singleton {f : Z → T} (hf : IsOpenMap f) :
    SetValuedMap.IsOpenIntoSubspace (fun z ↦ {f z}) Set.univ :=
  SetValuedMap.isOpenIntoSubspace_univ_iff.mpr fun O hO ↦ by
    rw [SetValuedMap.image_singletonMap]; exact hf O hO

/-- Every upper hemicontinuous correspondence `K : X → Set Y` with compact values into a Hausdorff
space `Y` has closed graph in `X × Y`. -/
lemma UpperHemicontinuous.isClosed_graph [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {K : X → Set Y} (hK_uhc : UpperHemicontinuous K)
    (hK_comp : ∀ x, IsCompact (K x)) : IsClosed (graph K) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨x, y⟩ (hy : y ∉ K x)
  obtain ⟨U_K, V_y, hUK_open, hVy_open, hK_sub, hy_mem, hdisj⟩ :=
    (hK_comp x).separation_of_notMem hy
  obtain ⟨W_x, hWx_sub, hWx_open, hx_mem⟩ :=
    mem_nhds_iff.mp (hK_uhc.forall_isOpen x U_K hUK_open hK_sub)
  refine ⟨W_x ×ˢ V_y, ?_, hWx_open.prod hVy_open, ⟨hx_mem, hy_mem⟩⟩
  rintro ⟨x', y'⟩ ⟨hx', hy'⟩ (hy'K : y' ∈ K x')
  exact Set.disjoint_left.mp hdisj (hWx_sub hx' hy'K) hy'

namespace SetValuedMap

/-- The singleton correspondence `z ↦ {f z}` of a continuous map into a Hausdorff space has closed
graph. -/
lemma isClosed_graph_singletonMap [T2Space T] {f : Z → T} (hf : Continuous f) :
    IsClosed (graph (fun z ↦ {f z})) :=
  UpperHemicontinuous.isClosed_graph hf.upperHemicontinuous fun _ ↦ isCompact_singleton

end SetValuedMap

end QuasiContinuityAndOpenness

namespace SetValuedMap

/-! ### Čoban–Kenderov–Revalski Generic Single-Valuedness and Upper Hemicontinuity -/

section GenericSingleValued

private lemma half_inv_succ_add_self (n : ℕ) :
    1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp; ring

/-- Cauchy-sequence and ball-shrinking helper for nested `1 / (2 * (n + 1))`-balls. -/
private lemma cauchySeq_and_exists_ball_subset {M : Type*} [PseudoMetricSpace M]
    {c y : ℕ → M}
    (hy_ball : ∀ ⦃n k : ℕ⦄, n ≤ k → y k ∈ Metric.ball (c n) (1 / (2 * ((n : ℝ) + 1)))) :
    CauchySeq y ∧ ∀ {m_star : M}, Tendsto y atTop (𝓝 m_star) →
      ∀ {δ : ℝ}, 0 < δ → ∃ n : ℕ,
        Metric.ball (c n) (1 / (2 * ((n : ℝ) + 1))) ⊆ Metric.ball m_star δ := by
  refine ⟨Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_, fun {m_star} hm_lim {δ} hδ_pos ↦ ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk l hl ↦ ?_⟩
    calc
      dist (y k) (y l) ≤ dist (y k) (c N) + dist (y l) (c N) := dist_triangle_right _ _ _
      _ < 1 / (2 * ((N : ℝ) + 1)) + 1 / (2 * ((N : ℝ) + 1)) :=
        add_lt_add (Metric.mem_ball.mp (hy_ball hk)) (Metric.mem_ball.mp (hy_ball hl))
      _ = 1 / ((N : ℝ) + 1) := half_inv_succ_add_self N
      _ < ε := hN
  · obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (half_pos hδ_pos)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hm_lim) (δ / 2) (half_pos hδ_pos)
    let n := max N₁ N₂
    refine ⟨n, fun m hm ↦ Metric.mem_ball.mpr ?_⟩
    have hm_c : dist m (c n) < 1 / (2 * ((n : ℝ) + 1)) := Metric.mem_ball.mp hm
    have hyn_c : dist (c n) (y n) < 1 / (2 * ((n : ℝ) + 1)) := by
      rw [dist_comm]; exact Metric.mem_ball.mp (hy_ball le_rfl)
    have hyn_m : dist (y n) m_star < δ / 2 := hN₂ n (le_max_right _ _)
    have h2r : 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) < δ / 2 := by
      rw [half_inv_succ_add_self n]
      exact lt_of_le_of_lt (by gcongr; exact le_max_left _ _) hN₁
    have htri := dist_triangle4 m (c n) (y n) m_star
    linarith

private lemma exists_mem_dense_subspace_image {Z T : Type*} [TopologicalSpace Z]
    [TopologicalSpace T] {Φ : Z → Set T} {G : Set T} (hdom : Dense (dom Φ))
    (hopen : IsOpenIntoSubspace Φ G) {M : Set G} (hM_dense : Dense M)
    {O : Set Z} (hO : IsOpen O) (hOne : O.Nonempty) :
    ∃ m : M, (m.val.val : T) ∈ _root_.SetValuedMap.image Φ O := by
  obtain ⟨z₀, hz₀O, hz₀dom⟩ := hdom.inter_open_nonempty O hO hOne
  obtain ⟨t₀, ht₀⟩ := mem_dom_iff.mp hz₀dom
  obtain ⟨g, hg_pre, hgM⟩ := hM_dense.inter_open_nonempty
    ((Subtype.val : G → T) ⁻¹' _root_.SetValuedMap.image Φ O) (hopen.isOpen_preimage hO)
    ⟨⟨t₀, hopen.subset z₀ ht₀⟩, mem_image_iff.mpr ⟨z₀, hz₀O, ht₀⟩⟩
  exact ⟨⟨g, hgM⟩, hg_pre⟩

/-- **Čoban–Kenderov–Revalski Generic Single-Valuedness and Upper Hemicontinuity Theorem**:
if `Z` is a Baire space, `T` is a regular Hausdorff (`T3Space`) space, `Φ : Z → Set T` has dense
effective domain, closed graph, quasi-continuity, and openness into a subspace `G ⊆ T` that
contains a dense completely metrizable subset `M ⊆ G`, then there exists a dense `Gδ` subset
`D ⊆ Z` at every point of which `Φ` is single-valued and upper hemicontinuous. -/
theorem exists_isGδ_dense_singleton_upperHemicontinuousAt {Z T : Type*}
    [TopologicalSpace Z] [BaireSpace Z] [TopologicalSpace T] [T3Space T]
    {Φ : Z → Set T} {G : Set T}
    (hdom : Dense (dom Φ))
    (hgr : IsClosed (graph Φ))
    (hqc : IsQuasiContinuous Φ)
    (hopen : IsOpenIntoSubspace Φ G)
    (hM : ∃ M : Set G, Dense M ∧ TopologicalSpace.IsCompletelyMetrizableSpace M) :
    ∃ D : Set Z, IsGδ D ∧ Dense D ∧
      D ⊆ {z : Z | (∃ t : T, Φ z = {t}) ∧ UpperHemicontinuousAt Φ z} := by
  -- Step 1: Equip `M` with a compatible complete metric and build dense open sets `W n ⊆ Z`.
  obtain ⟨M, hM_dense, hM_cm⟩ := hM
  let := TopologicalSpace.upgradeIsCompletelyMetrizable M
  let ιM : M → T := fun m ↦ m.val.val
  have hιM_emb : IsEmbedding ιM := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  let r : ℕ → ℝ := fun n ↦ 1 / (2 * ((n : ℝ) + 1))
  let W : ℕ → Set Z := fun n ↦
    ⋃₀ {U : Set Z | IsOpen U ∧ ∃ (V : Set T) (c : M),
      IsOpen V ∧ _root_.SetValuedMap.image Φ U ⊆ V ∧ ιM ⁻¹' V ⊆ Metric.ball c (r n)}
  have hW_open : ∀ n : ℕ, IsOpen (W n) := fun n ↦ isOpen_sUnion fun _ hU ↦ hU.1
  have hW_dense : ∀ n : ℕ, Dense (W n) := fun n ↦ dense_iff_inter_open.mpr fun O hO hOne ↦ by
    obtain ⟨m₀, hm₀⟩ := exists_mem_dense_subspace_image hdom hopen hM_dense hO hOne
    obtain ⟨V₀, hV₀_open, hV₀_eq⟩ :=
      hιM_emb.isInducing.isOpen_iff.mp (Metric.isOpen_ball (x := m₀) (ε := r n))
    have hm₀_V₀ : ιM m₀ ∈ V₀ := by
      change m₀ ∈ ιM ⁻¹' V₀; rw [hV₀_eq]; exact Metric.mem_ball_self (by positivity)
    obtain ⟨U', hU'O, hU'o, ⟨z₁, hz₁⟩, hU'V₀⟩ := hqc hO hV₀_open ⟨ιM m₀, hm₀, hm₀_V₀⟩
    exact ⟨z₁, hU'O hz₁, mem_sUnion.mpr ⟨U', ⟨hU'o, V₀, m₀, hV₀_open, hU'V₀, hV₀_eq.le⟩, hz₁⟩⟩
  refine ⟨⋂ n : ℕ, W n, IsGδ.iInter_of_isOpen hW_open,
    dense_iInter_of_isOpen_nat hW_open hW_dense, fun z hzD ↦ ?_⟩
  -- Step 2: For `z ∈ ⋂ n, W n`, extract a Cauchy sequence `(y k)` in `M` converging to `m_star`.
  have hzW : ∀ n : ℕ, ∃ (U : Set Z) (V : Set T) (c : M),
      z ∈ U ∧ IsOpen U ∧ IsOpen V ∧ _root_.SetValuedMap.image Φ U ⊆ V ∧
        ιM ⁻¹' V ⊆ Metric.ball c (r n) := fun n ↦ by
    rcases mem_sUnion.mp (mem_iInter.mp hzD n) with ⟨U, ⟨hUo, V, c, hVo, hUV, hball⟩, hzU⟩
    exact ⟨U, V, c, hzU, hUo, hVo, hUV, hball⟩
  choose U V c hzU hUo hVo hUV hball using hzW
  have hy_ex : ∀ k : ℕ, ∃ y : M, ιM y ∈ _root_.SetValuedMap.image Φ (⋂ j ≤ k, U j) := fun k ↦
    exists_mem_dense_subspace_image hdom hopen hM_dense
      ((Set.finite_le_nat k).isOpen_biInter fun j _ ↦ hUo j)
      ⟨z, mem_iInter₂.mpr fun j _ ↦ hzU j⟩
  choose y hy using hy_ex
  have hy_ball : ∀ ⦃n k : ℕ⦄, n ≤ k → y k ∈ Metric.ball (c n) (r n) :=
    fun n k hnk ↦ hball n (hUV n (image_mono (iInter₂_subset n hnk) (hy k)))
  obtain ⟨hy_cauchy, hball_shrink⟩ := cauchySeq_and_exists_ball_subset hy_ball
  obtain ⟨m_star, hm_lim⟩ := cauchySeq_tendsto_of_complete hy_cauchy
  let t_star : T := ιM m_star
  -- Step 3: Show `Φ (U n)` shrinks into any open neighborhood `W_T` of `t_star`, using `T3Space T`.
  have h_shrink : ∀ W_T : Set T, IsOpen W_T → t_star ∈ W_T →
      ∃ n : ℕ, _root_.SetValuedMap.image Φ (U n) ⊆ W_T := by
    intro W_T hWT ht_mem
    obtain ⟨F, hF_nhds, hF_closed, hF_sub⟩ :=
      exists_mem_nhds_isClosed_subset (hWT.mem_nhds ht_mem)
    obtain ⟨W₁, hW₁F, hW₁_open, htW₁⟩ := mem_nhds_iff.mp hF_nhds
    obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
      Metric.isOpen_iff.mp (hW₁_open.preimage hιM_emb.continuous) m_star htW₁
    obtain ⟨n, hn_sub⟩ := hball_shrink hm_lim hδ_pos
    refine ⟨n, fun p hp ↦ hF_sub ?_⟩
    rw [← hF_closed.closure_eq, mem_closure_iff]
    intro O_T hOT hpOT
    obtain ⟨g, hg_pre, hgM⟩ := hM_dense.inter_open_nonempty
      ((Subtype.val : G → T) ⁻¹' (O_T ∩ V n))
      ((hOT.inter (hVo n)).preimage continuous_subtypeVal)
      ⟨⟨p, hopen.image_subset (U n) hp⟩, hpOT, hUV n hp⟩
    exact ⟨ιM ⟨g, hgM⟩, hg_pre.1, hW₁F (hδ_ball (hn_sub (hball n hg_pre.2)))⟩
  -- Step 4: Deduce `t_star ∈ Φ z`, single-valuedness `Φ z = {t_star}`, and upper hemicontinuity.
  have ht_mem_Φz : t_star ∈ Φ z := by
    change (z, t_star) ∈ graph Φ
    rw [← hgr.closure_eq, mem_closure_iff]
    intro O_prod hO_prod hz_prod
    obtain ⟨O_Z, W_T, hOZ, hWT, hzOZ, htWT, hprod_sub⟩ :=
      isOpen_prod_iff.mp hO_prod z t_star hz_prod
    obtain ⟨n, hn⟩ := h_shrink W_T hWT htWT
    obtain ⟨z', ⟨hz'OZ, hz'Un⟩, hz'dom⟩ :=
      hdom.inter_open_nonempty (O_Z ∩ U n) (hOZ.inter (hUo n)) ⟨z, hzOZ, hzU n⟩
    obtain ⟨t', ht'⟩ := mem_dom_iff.mp hz'dom
    exact ⟨(z', t'), hprod_sub ⟨hz'OZ, hn (mem_image_iff.mpr ⟨z', hz'Un, ht'⟩)⟩, ht'⟩
  have hΦz_eq : Φ z = {t_star} := by
    refine Subset.antisymm (fun t' ht' ↦ ?_) (singleton_subset_iff.mpr ht_mem_Φz)
    rw [mem_singleton_iff]
    by_contra hne
    obtain ⟨n, hn⟩ := h_shrink ({t'}ᶜ) isOpen_compl_singleton (Ne.symm hne)
    exact hn (mem_image_iff.mpr ⟨z, hzU n, ht'⟩) rfl
  refine ⟨⟨t_star, hΦz_eq⟩, UpperHemicontinuousAt.of_forall_isOpen fun W_T hWT hsub ↦ ?_⟩
  obtain ⟨n, hn⟩ := h_shrink W_T hWT (hsub ht_mem_Φz)
  exact eventually_of_mem ((hUo n).mem_nhds (hzU n)) fun z' hz' t' ht' ↦
    hn (mem_image_iff.mpr ⟨z', hz', ht'⟩)

end GenericSingleValued

/-! ### Čech-Completeness and Čoban–Kenderov–Revalski Generic Compact-Valuedness -/

section GenericCompactValued

/-- Every locally compact Tychonoff space is Čech-complete: the image of `stoneCechUnit` is open,
hence a `Gδ` subset of `StoneCech E`. -/
lemma isGδ_range_stoneCechUnit_of_locallyCompactSpace {E : Type*} [TopologicalSpace E]
    [T35Space E] [LocallyCompactSpace E] :
    IsGδ (Set.range (stoneCechUnit : E → StoneCech E)) := by
  have hcomp : IsHausdorffCompactification (stoneCechUnit : E → StoneCech E) :=
    isHausdorffCompactification_stoneCechUnit
  have hcl : IsClosed (compactificationRemainder (stoneCechUnit : E → StoneCech E)) :=
    (hcomp.locallyCompactSpace_iff_isClosed_remainder).mp ‹_›
  rw [compactificationRemainder_def] at hcl
  rw [← compl_compl (Set.range (stoneCechUnit : E → StoneCech E))]
  exact hcl.isOpen_compl.isGδ

/-- **Čech's Theorem**: every completely metrizable space `E` is Čech-complete, i.e. the canonical
image `Set.range (stoneCechUnit : E → StoneCech E)` is a `Gδ` subset of `StoneCech E`. -/
lemma isGδ_range_stoneCechUnit_of_isCompletelyMetrizableSpace {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.IsCompletelyMetrizableSpace E] :
    IsGδ (Set.range (stoneCechUnit : E → StoneCech E)) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable E
  let j : E → StoneCech E := stoneCechUnit
  have hj_emb : IsDenseEmbedding j := isDenseEmbedding_stoneCechUnit
  let r : ℕ → ℝ := fun n ↦ 1 / (2 * ((n : ℝ) + 1))
  let A : ℕ → Set (StoneCech E) := fun n ↦
    ⋃₀ {W : Set (StoneCech E) | IsOpen W ∧ ∃ c : E, j ⁻¹' W ⊆ Metric.ball c (r n)}
  have hA_open : ∀ n : ℕ, IsOpen (A n) := fun n ↦ isOpen_sUnion fun _ hW ↦ hW.1
  suffices Set.range j = ⋂ n : ℕ, A n from this ▸ IsGδ.iInter_of_isOpen hA_open
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨e, rfl⟩
    refine mem_iInter.mpr fun n ↦ ?_
    obtain ⟨W, hWo, hW_eq⟩ :=
      hj_emb.isEmbedding.isInducing.isOpen_iff.mp (Metric.isOpen_ball (x := e) (ε := r n))
    have heW : j e ∈ W := by
      change e ∈ j ⁻¹' W; rw [hW_eq]; exact Metric.mem_ball_self (by positivity)
    exact mem_sUnion.mpr ⟨W, ⟨hWo, e, hW_eq.le⟩, heW⟩
  · intro y hy
    have hyW : ∀ n : ℕ, ∃ (W : Set (StoneCech E)) (c : E),
        y ∈ W ∧ IsOpen W ∧ j ⁻¹' W ⊆ Metric.ball c (r n) := fun n ↦ by
      rcases mem_sUnion.mp (mem_iInter.mp hy n) with ⟨W, ⟨hWo, c, hball⟩, hyW⟩
      exact ⟨W, c, hyW, hWo, hball⟩
    choose W c hyW hWo hball using hyW
    have hx_ex : ∀ k : ℕ, ∃ x : E, j x ∈ ⋂ i ≤ k, W i := fun k ↦ by
      rcases hj_emb.dense.inter_open_nonempty
        (⋂ i ≤ k, W i) ((Set.finite_le_nat k).isOpen_biInter fun i _ ↦ hWo i)
        ⟨y, mem_iInter₂.mpr fun i _ ↦ hyW i⟩ with ⟨_, hx_mem, x, rfl⟩
      exact ⟨x, hx_mem⟩
    choose x hx using hx_ex
    have hx_ball : ∀ ⦃n k : ℕ⦄, n ≤ k → x k ∈ Metric.ball (c n) (r n) :=
      fun n k hnk ↦ hball n (mem_iInter₂.mp (hx k) n hnk)
    obtain ⟨hx_cauchy, hball_shrink⟩ := cauchySeq_and_exists_ball_subset hx_ball
    obtain ⟨x_star, hx_lim⟩ := cauchySeq_tendsto_of_complete hx_cauchy
    refine ⟨x_star, ?_⟩
    by_contra hne
    have hj_mem_compl : j x_star ∈ ({y}ᶜ : Set (StoneCech E)) := hne
    obtain ⟨F, hF_nhds, hF_closed, hF_sub⟩ :=
      exists_mem_nhds_isClosed_subset (isOpen_compl_singleton.mem_nhds hj_mem_compl)
    obtain ⟨U, hUF, hU_open, hxU⟩ := mem_nhds_iff.mp hF_nhds
    obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
      Metric.isOpen_iff.mp (hU_open.preimage hj_emb.continuous) x_star hxU
    obtain ⟨n, hn_sub⟩ := hball_shrink hx_lim hδ_pos
    have hyFc : y ∈ Fᶜ := fun hyF ↦ hF_sub hyF (mem_singleton y)
    rcases hj_emb.dense.inter_open_nonempty
      (W n ∩ Fᶜ) ((hWo n).inter hF_closed.isOpen_compl) ⟨y, hyW n, hyFc⟩
      with ⟨_, ⟨heWn, heFc⟩, e', rfl⟩
    exact heFc (hUF (hδ_ball (hn_sub (hball n heWn))))

/-- Transfer `IsGδ (Set.range stoneCechUnit)` to any Hausdorff compactification `kEmb : E → K₀`. -/
private lemma isGδ_range_of_isHausdorffCompactification {E K₀ : Type*}
    [TopologicalSpace E] [TopologicalSpace K₀] {kEmb : E → K₀}
    (hk_comp : IsHausdorffCompactification kEmb)
    (hE_Gδ : IsGδ (Set.range (stoneCechUnit : E → StoneCech E))) :
    IsGδ (Set.range kEmb) := by
  have := hk_comp.t35Space
  have := hk_comp.compactSpace
  have := hk_comp.t2Space
  have hβE_comp : IsHausdorffCompactification (stoneCechUnit : E → StoneCech E) :=
    isHausdorffCompactification_stoneCechUnit
  let π : StoneCech E → K₀ := stoneCechExtend hk_comp.continuous
  have hπ_cont : Continuous π := continuous_stoneCechExtend hk_comp.continuous
  have hπ_comm : π ∘ stoneCechUnit = kEmb := stoneCechExtend_extends hk_comp.continuous
  have hπ_closed : IsClosedMap π :=
    hβE_comp.isClosedMap_of_continuous_comp_eq hk_comp hπ_cont hπ_comm
  have hπ_rem : π '' (Set.range (stoneCechUnit : E → StoneCech E))ᶜ = (Set.range kEmb)ᶜ := by
    simpa only [compactificationRemainder_def] using
      hβE_comp.image_compactificationRemainder_eq hk_comp hπ_cont hπ_comm
  obtain ⟨O, hOo, hO_eq⟩ := hE_Gδ.eq_iInter_nat
  refine ⟨Set.range fun n : ℕ ↦ (π '' (O n)ᶜ)ᶜ, ?_, countable_range _, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (hπ_closed _ (hOo n).isClosed_compl).isOpen_compl
  · rw [sInter_range, ← compl_inj_iff, compl_iInter]
    simp_rw [compl_compl]
    rw [← image_iUnion, ← compl_iInter, ← hO_eq, hπ_rem]

/-- **Čoban–Kenderov–Revalski Generic Compact-Valuedness and Upper Hemicontinuity Theorem**:
if `Z` is a Baire space, `T` is a Tychonoff (`T35Space`) space, `Φ : Z → Set T` has dense effective
domain, closed graph, quasi-continuity, and openness into a subspace `G ⊆ T` containing a dense
Čech-complete subset `E ⊆ G` (i.e. `Set.range (stoneCechUnit : E → StoneCech E)` is `Gδ` in
`StoneCech E`), then there exists a dense `Gδ` subset `D ⊆ Z` at every point of which `Φ` has
nonempty compact values and is upper hemicontinuous. -/
theorem exists_isGδ_dense_isCompact_upperHemicontinuousAt_of_isGδ_stoneCechUnit {Z T : Type*}
    [TopologicalSpace Z] [BaireSpace Z] [TopologicalSpace T] [T35Space T]
    {Φ : Z → Set T} {G : Set T}
    (hdom : Dense (dom Φ))
    (hgr : IsClosed (graph Φ))
    (hqc : IsQuasiContinuous Φ)
    (hopen : IsOpenIntoSubspace Φ G)
    (hE : ∃ E : Set G, Dense E ∧ IsGδ (Set.range (stoneCechUnit : E → StoneCech E))) :
    ∃ D : Set Z, IsGδ D ∧ Dense D ∧
      D ⊆ {z : Z | (Φ z).Nonempty ∧ IsCompact (Φ z) ∧ UpperHemicontinuousAt Φ z} := by
  -- Step 1: Embed `E ⊆ G ⊆ T` into `K₀ := closure (range (j ∘ ιE)) ⊆ StoneCech T` as a `Gδ`.
  obtain ⟨E, hE_dense, hE_Gδ⟩ := hE
  let j : T → StoneCech T := stoneCechUnit
  have hj_emb : IsEmbedding j := isEmbedding_stoneCechUnit
  let ιE : E → T := fun e ↦ e.val.val
  have hιE_emb : IsEmbedding ιE := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  let K₀ : Set (StoneCech T) := closure (Set.range (j ∘ ιE))
  have : CompactSpace K₀ := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let kEmb : E → K₀ := fun e ↦ ⟨j (ιE e), subset_closure ⟨e, rfl⟩⟩
  have hkEmb_emb : IsEmbedding kEmb := by
    have hcomp : (Subtype.val : K₀ → StoneCech T) ∘ kEmb = j ∘ ιE := rfl
    exact IsEmbedding.of_comp ((hj_emb.continuous.comp hιE_emb.continuous).subtype_mk _)
      continuous_subtypeVal (hcomp ▸ hj_emb.comp hιE_emb)
  have hkEmb_dense : DenseRange kEmb := by
    rw [denseRange_iff_closure_range]
    ext p
    simp only [mem_univ, iff_true, closure_subtype, ← Set.range_comp]
    exact p.property
  have hk_comp : IsHausdorffCompactification kEmb :=
    ⟨inferInstance, inferInstance, ⟨⟨hkEmb_emb.isInducing, hkEmb_dense⟩, hkEmb_emb.injective⟩⟩
  obtain ⟨A, hAo, hA_eq⟩ := (isGδ_range_of_isHausdorffCompactification hk_comp hE_Gδ).eq_iInter_nat
  have hjG : ∀ ⦃t : T⦄, t ∈ G → j t ∈ K₀ := fun t ht ↦ by
    have hcont : Continuous (fun g : G ↦ j g.val) := hj_emb.continuous.comp continuous_subtypeVal
    have himg : (fun g : G ↦ j g.val) '' E = Set.range (j ∘ ιE) :=
      Set.image_eq_range (fun g : G ↦ j g.val) E
    change j t ∈ closure (Set.range (j ∘ ιE))
    rw [← himg]
    exact image_closure_subset_closure_image hcont ⟨⟨t, ht⟩, hE_dense ⟨t, ht⟩, rfl⟩
  -- Step 2: Construct dense open `W n ⊆ Z` whose intersection `D` traps neighborhoods in `A n`.
  let W : ℕ → Set Z := fun n ↦
    ⋃₀ {U : Set Z | IsOpen U ∧ ∃ H : Set K₀,
      IsOpen H ∧ closure H ⊆ A n ∧
        (Subtype.val : K₀ → StoneCech T) ⁻¹' (j '' _root_.SetValuedMap.image Φ U) ⊆ H}
  have hW_open : ∀ n : ℕ, IsOpen (W n) := fun n ↦ isOpen_sUnion fun _ hU ↦ hU.1
  have hW_dense : ∀ n : ℕ, Dense (W n) := fun n ↦ dense_iff_inter_open.mpr fun O hO hOne ↦ by
    obtain ⟨e₀, he₀⟩ := exists_mem_dense_subspace_image hdom hopen hE_dense hO hOne
    have hk_mem : kEmb e₀ ∈ A n := by
      have hk_range : kEmb e₀ ∈ Set.range kEmb := ⟨e₀, rfl⟩
      rw [hA_eq, mem_iInter] at hk_range; exact hk_range n
    obtain ⟨F_H, hFH_nhds, hFH_closed, hFH_sub⟩ :=
      exists_mem_nhds_isClosed_subset ((hAo n).mem_nhds hk_mem)
    obtain ⟨H, hHF, hHo, hkH⟩ := mem_nhds_iff.mp hFH_nhds
    obtain ⟨H_amb, hH_amb_open, hH_eq⟩ := isOpen_induced_iff.mp hHo
    have he₀_V₀ : ιE e₀ ∈ j ⁻¹' H_amb := by
      change (kEmb e₀).val ∈ H_amb; rw [← mem_preimage, hH_eq]; exact hkH
    obtain ⟨U', hU'O, hU'o, ⟨z₁, hz₁⟩, hU'V₀⟩ :=
      hqc hO (hH_amb_open.preimage hj_emb.continuous) ⟨ιE e₀, he₀, he₀_V₀⟩
    refine ⟨z₁, hU'O hz₁, mem_sUnion.mpr
      ⟨U', ⟨hU'o, H, hHo, (closure_minimal hHF hFH_closed).trans hFH_sub, ?_⟩, hz₁⟩⟩
    rw [← hH_eq]
    rintro p ⟨t, htU', hjt⟩
    change p.val ∈ H_amb; rw [← hjt]; exact hU'V₀ htU'
  refine ⟨⋂ n : ℕ, W n, IsGδ.iInter_of_isOpen hW_open,
    dense_iInter_of_isOpen_nat hW_open hW_dense, fun z hzD ↦ ?_⟩
  -- Step 3: For `z ∈ ⋂ n, W n`, form the directed closed family `F U` in `K₀` with limit `Cz`.
  let Nz := {U : Set Z // IsOpen U ∧ z ∈ U}
  have : Nonempty Nz := ⟨⟨Set.univ, isOpen_univ, trivial⟩⟩
  let F : Nz → Set K₀ := fun U ↦
    closure ((Subtype.val : K₀ → StoneCech T) ⁻¹' (j '' _root_.SetValuedMap.image Φ U.val))
  have hF_dir : Directed (· ⊇ ·) F := fun U₁ U₂ ↦
    ⟨⟨U₁.val ∩ U₂.val, U₁.property.1.inter U₂.property.1, U₁.property.2, U₂.property.2⟩,
      closure_mono (Set.preimage_mono (Set.image_mono (image_mono inter_subset_left))),
      closure_mono (Set.preimage_mono (Set.image_mono (image_mono inter_subset_right)))⟩
  have hF_ne : ∀ U : Nz, (F U).Nonempty := fun U ↦ by
    obtain ⟨z', hz'U, hz'dom⟩ := hdom.inter_open_nonempty U.val U.property.1 ⟨z, U.property.2⟩
    obtain ⟨t', ht'⟩ := mem_dom_iff.mp hz'dom
    exact ⟨⟨j t', hjG (hopen.subset z' ht')⟩,
      subset_closure ⟨t', mem_image_iff.mpr ⟨z', hz'U, ht'⟩, rfl⟩⟩
  have hF_cl : ∀ U : Nz, IsClosed (F U) := fun _ ↦ isClosed_closure
  let Cz : Set K₀ := ⋂ U : Nz, F U
  have hCz_ne : Cz.Nonempty :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F hF_dir hF_ne
      (fun U ↦ (hF_cl U).isCompact) hF_cl
  have hCz_comp : IsCompact Cz := (isClosed_iInter hF_cl).isCompact
  have hCz_range : Cz ⊆ Set.range kEmb := by
    rw [hA_eq, subset_iInter_iff]; intro n
    rcases mem_sUnion.mp (mem_iInter.mp hzD n) with ⟨U_n, ⟨hUno, H_n, _, hclHn, hsubHn⟩, hzUn⟩
    exact (iInter_subset F ⟨U_n, hUno, hzUn⟩).trans ((closure_mono hsubHn).trans hclHn)
  have hCz_sub_j : (Subtype.val : K₀ → StoneCech T) '' Cz ⊆ Set.range j := by
    rintro _ ⟨p, hpCz, rfl⟩; rcases hCz_range hpCz with ⟨e, rfl⟩; exact ⟨ιE e, rfl⟩
  -- Step 4: Identify `Φ z = j ⁻¹' (Subtype.val '' Cz)` and conclude compactness & hemicontinuity.
  have hΦz_eq : Φ z = j ⁻¹' ((Subtype.val : K₀ → StoneCech T) '' Cz) := by
    refine Subset.antisymm (fun t ht ↦ ⟨⟨j t, hjG (hopen.subset z ht)⟩, mem_iInter.mpr fun U ↦
      subset_closure ⟨t, mem_image_iff.mpr ⟨z, U.property.2, ht⟩, rfl⟩, rfl⟩) fun t ⟨p, hpCz,
          hp_eq⟩ ↦ ?_
    change (z, t) ∈ graph Φ
    rw [← hgr.closure_eq, mem_closure_iff]
    intro O_prod hO_prod hz_prod
    obtain ⟨O_Z, V_T, hOZ, hVT, hzOZ, htVT, hprod_sub⟩ := isOpen_prod_iff.mp hO_prod z t hz_prod
    obtain ⟨W_amb, hW_amb_open, hW_eq⟩ := hj_emb.isInducing.isOpen_iff.mp hVT
    have hp_W : p ∈ (Subtype.val : K₀ → StoneCech T) ⁻¹' W_amb := by
      change p.val ∈ W_amb; rw [hp_eq]; change t ∈ j ⁻¹' W_amb; rw [hW_eq]; exact htVT
    obtain ⟨q, hqW, t', ht'_im, hjt'⟩ := mem_closure_iff.mp (mem_iInter.mp hpCz ⟨O_Z, hOZ, hzOZ⟩)
      ((Subtype.val : K₀ → StoneCech T) ⁻¹' W_amb)
      (hW_amb_open.preimage continuous_subtypeVal) hp_W
    obtain ⟨z', hz'OZ, ht'z'⟩ := mem_image_iff.mp ht'_im
    have ht'VT : t' ∈ V_T := by rw [← hW_eq]; change j t' ∈ W_amb; rw [hjt']; exact hqW
    exact ⟨(z', t'), hprod_sub ⟨hz'OZ, ht'VT⟩, ht'z'⟩
  have hΦz_ne : (Φ z).Nonempty := by
    rw [hΦz_eq]; rcases hCz_ne with ⟨p, hpCz⟩
    rcases hCz_sub_j ⟨p, hpCz, rfl⟩ with ⟨t, hjt⟩; exact ⟨t, p, hpCz, hjt.symm⟩
  have hΦz_comp : IsCompact (Φ z) := by
    rw [hΦz_eq]; refine hj_emb.isCompact_iff.mpr ?_
    rw [Set.image_preimage_eq_of_subset hCz_sub_j]
    exact hCz_comp.image continuous_subtypeVal
  refine ⟨hΦz_ne, hΦz_comp, UpperHemicontinuousAt.of_forall_isOpen fun W_T hWT hΦ_sub ↦ ?_⟩
  obtain ⟨W_amb, hW_amb_open, hW_eq⟩ := hj_emb.isInducing.isOpen_iff.mp hWT
  let W_K : Set K₀ := (Subtype.val : K₀ → StoneCech T) ⁻¹' W_amb
  have hWK_open : IsOpen W_K := hW_amb_open.preimage continuous_subtypeVal
  have hdisj : Disjoint W_Kᶜ (⋂ U : Nz, F U) := by
    rw [Set.disjoint_compl_left_iff_subset]; intro p hpCz
    rcases hCz_sub_j ⟨p, hpCz, rfl⟩ with ⟨t, hjt⟩
    have htW : t ∈ j ⁻¹' W_amb := hW_eq ▸ hΦ_sub (hΦz_eq ▸ ⟨p, hpCz, hjt.symm⟩)
    change p.val ∈ W_amb; rw [← hjt]; exact htW
  obtain ⟨U_star, hU_disj⟩ :=
    hWK_open.isClosed_compl.isCompact.elim_directed_family_closed F hF_cl hdisj hF_dir
  have hF_sub_WK : F U_star ⊆ W_K := Set.disjoint_compl_left_iff_subset.mp hU_disj
  refine eventually_of_mem (U_star.property.1.mem_nhds U_star.property.2) fun z' hz' t' ht' ↦ ?_
  rw [← hW_eq]
  change (⟨j t', hjG (hopen.subset z' ht')⟩ : K₀) ∈ W_K
  exact hF_sub_WK (subset_closure ⟨t', mem_image_iff.mpr ⟨z', hz', ht'⟩, rfl⟩)

/-- Specialization of `exists_isGδ_dense_isCompact_upperHemicontinuousAt_of_isGδ_stoneCechUnit`
when `G` contains a dense locally compact subspace `E`. -/
theorem exists_isGδ_dense_isCompact_upperHemicontinuousAt_of_locallyCompactSpace {Z T : Type*}
    [TopologicalSpace Z] [BaireSpace Z] [TopologicalSpace T] [T35Space T]
    {Φ : Z → Set T} {G : Set T}
    (hdom : Dense (dom Φ))
    (hgr : IsClosed (graph Φ))
    (hqc : IsQuasiContinuous Φ)
    (hopen : IsOpenIntoSubspace Φ G)
    (hE : ∃ E : Set G, Dense E ∧ LocallyCompactSpace E) :
    ∃ D : Set Z, IsGδ D ∧ Dense D ∧
      D ⊆ {z : Z | (Φ z).Nonempty ∧ IsCompact (Φ z) ∧ UpperHemicontinuousAt Φ z} := by
  obtain ⟨E, hE_dense, hE_lc⟩ := hE
  exact exists_isGδ_dense_isCompact_upperHemicontinuousAt_of_isGδ_stoneCechUnit
    hdom hgr hqc hopen ⟨E, hE_dense, isGδ_range_stoneCechUnit_of_locallyCompactSpace⟩

end GenericCompactValued

/-! ### Positive Multi-Valued Witness and Rational-Fiber Sharpness Counterexample -/

section Witnesses

/-- Continuous open singleton positive witness on `ℝ`: the correspondence `x ↦ {x}` satisfies all
hypotheses and the conclusion of the Čoban–Kenderov–Revalski generic single-valuedness theorem. -/
theorem exists_isGδ_dense_singleton_upperHemicontinuousAt_id_real :
    ∃ D : Set ℝ, IsGδ D ∧ Dense D ∧
      D ⊆ {z : ℝ | (∃ t : ℝ, ({z} : Set ℝ) = {t}) ∧
        UpperHemicontinuousAt (fun x : ℝ ↦ ({x} : Set ℝ)) z} :=
  exists_isGδ_dense_singleton_upperHemicontinuousAt (G := Set.univ)
    (dom_singletonMap (@id ℝ) ▸ dense_univ)
    (isClosed_graph_singletonMap continuous_id)
    (Continuous.isQuasiContinuous_singleton continuous_id)
    (IsOpenMap.isOpenIntoSubspace_singleton (Homeomorph.refl ℝ).isOpenMap)
    ⟨Set.univ, dense_univ, inferInstance⟩

/-- Multi-valued jump correspondence `Σ : ℝ → Set ℝ` equal to `{-1}` on `(-∞, 0)`, `{1}` on
`(0, ∞)`, and `{-1, 1}` at `0`. -/
@[expose]
def signJumpCorrespondence (x : ℝ) : Set ℝ :=
  {y : ℝ | (x ≤ 0 ∧ y = -1) ∨ (0 ≤ x ∧ y = 1)}

/-- Definitional unfolding of `PaperLib.SetValuedMap.signJumpCorrespondence`. -/
lemma signJumpCorrespondence_def (x : ℝ) :
    signJumpCorrespondence x = {y : ℝ | (x ≤ 0 ∧ y = -1) ∨ (0 ≤ x ∧ y = 1)} := rfl

@[simp]
lemma signJumpCorrespondence_of_neg {x : ℝ} (hx : x < 0) :
    signJumpCorrespondence x = {-1} := by
  ext y; simp [signJumpCorrespondence_def, hx.le, hx.not_ge]

@[simp]
lemma signJumpCorrespondence_of_pos {x : ℝ} (hx : 0 < x) :
    signJumpCorrespondence x = {1} := by
  ext y; simp [signJumpCorrespondence_def, hx.le, hx.not_ge]

@[simp]
lemma signJumpCorrespondence_zero : signJumpCorrespondence 0 = {-1, 1} := by
  ext y; simp [signJumpCorrespondence_def]

/-- The effective domain of `signJumpCorrespondence` is `Set.univ`. -/
@[simp]
lemma dom_signJumpCorrespondence : dom signJumpCorrespondence = Set.univ :=
  dom_eq_univ_of_nonempty fun x ↦
    (le_total x 0).elim (fun hx ↦ ⟨-1, Or.inl ⟨hx, rfl⟩⟩) (fun hx ↦ ⟨1, Or.inr ⟨hx, rfl⟩⟩)

/-- `signJumpCorrespondence` is genuinely multi-valued at `0`: its fiber at `0` is not a
singleton. -/
theorem not_exists_singleton_signJumpCorrespondence_zero :
    ¬ ∃ t : ℝ, signJumpCorrespondence 0 = {t} := by
  rintro ⟨t, ht⟩
  rw [signJumpCorrespondence_zero] at ht
  have h1 : (-1 : ℝ) ∈ ({t} : Set ℝ) := ht ▸ mem_insert (-1) {1}
  have h2 : (1 : ℝ) ∈ ({t} : Set ℝ) := ht ▸ mem_insert_of_mem (-1) rfl
  rw [mem_singleton_iff] at h1 h2
  linarith

/-- The graph of `signJumpCorrespondence` is closed in `ℝ × ℝ`. -/
theorem isClosed_graph_signJumpCorrespondence : IsClosed (graph signJumpCorrespondence) := by
  have hgr_eq : graph signJumpCorrespondence =
      (Set.Iic (0 : ℝ) ×ˢ ({-1} : Set ℝ)) ∪ (Set.Ici (0 : ℝ) ×ˢ ({1} : Set ℝ)) := by
    ext ⟨x, y⟩; simp [mem_graph_iff, signJumpCorrespondence_def]
  rw [hgr_eq]
  exact (isClosed_Iic.prod isClosed_singleton).union (isClosed_Ici.prod isClosed_singleton)

/-- `signJumpCorrespondence` is quasi-continuous on `ℝ`. -/
theorem isQuasiContinuous_signJumpCorrespondence : IsQuasiContinuous signJumpCorrespondence := by
  intro U V hU _ ⟨y, hyU, hyV⟩
  obtain ⟨x₀, hx₀U, hyx₀⟩ := mem_image_iff.mp hyU
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀U
  have hIoo_sub : Set.Ioo (x₀ - r) (x₀ + r) ⊆ U := fun x ⟨hx₁, hx₂⟩ ↦
    hr_sub (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩))
  rcases hyx₀ with ⟨hx₀_le, rfl⟩ | ⟨hx₀_ge, rfl⟩
  · let b := min (x₀ + r) 0
    refine ⟨Set.Ioo (x₀ - r) b, (Set.Ioo_subset_Ioo_right (min_le_left _ _)).trans hIoo_sub,
      isOpen_Ioo, Set.nonempty_Ioo.mpr (lt_min (by linarith) (by linarith)), fun t ht ↦ ?_⟩
    rcases mem_image_iff.mp ht with ⟨x, hx, htx⟩
    rw [signJumpCorrespondence_of_neg (lt_of_lt_of_le hx.2 (min_le_right _ _))] at htx
    exact (mem_singleton_iff.mp htx) ▸ hyV
  · let a := max (x₀ - r) 0
    refine ⟨Set.Ioo a (x₀ + r), (Set.Ioo_subset_Ioo_left (le_max_left _ _)).trans hIoo_sub,
      isOpen_Ioo, Set.nonempty_Ioo.mpr (max_lt (by linarith) (by linarith)), fun t ht ↦ ?_⟩
    rcases mem_image_iff.mp ht with ⟨x, hx, htx⟩
    rw [signJumpCorrespondence_of_pos (lt_of_le_of_lt (le_max_right _ _) hx.1)] at htx
    exact (mem_singleton_iff.mp htx) ▸ hyV

/-- `signJumpCorrespondence` is open into the discrete two-point subspace `{-1, 1} ⊆ ℝ`. -/
theorem isOpenIntoSubspace_signJumpCorrespondence :
    IsOpenIntoSubspace signJumpCorrespondence ({-1, 1} : Set ℝ) := by
  have hsub : ∀ x : ℝ, signJumpCorrespondence x ⊆ ({-1, 1} : Set ℝ) := by
    rintro x y (⟨-, rfl⟩ | ⟨-, rfl⟩) <;> simp
  refine isOpenIntoSubspace_of_forall_mem_exists_open hsub fun O _ p hp ↦ ?_
  rcases mem_image_iff.mp hp with ⟨x, hxO, hpx⟩
  rcases hsub x hpx with rfl | hp1
  · refine ⟨Set.Iio 0, isOpen_Iio, by norm_num, fun q ⟨hq_lt, hqG⟩ ↦ ?_⟩
    rcases hqG with rfl | hq1
    · exact mem_image_iff.mpr ⟨x, hxO, hpx⟩
    · rw [mem_singleton_iff] at hq1; linarith [mem_Iio.mp hq_lt]
  · rw [mem_singleton_iff] at hp1; subst hp1
    refine ⟨Set.Ioi 0, isOpen_Ioi, by norm_num, fun q ⟨hq_gt, hqG⟩ ↦ ?_⟩
    rcases hqG with rfl | hq1
    · linarith [mem_Ioi.mp hq_gt]
    · rw [mem_singleton_iff] at hq1; exact hq1 ▸ mem_image_iff.mpr ⟨x, hxO, hpx⟩

/-- Multi-valued positive witness on `ℝ`: `signJumpCorrespondence` satisfies every hypothesis of
both Čoban–Kenderov–Revalski generic theorems with `G = {-1, 1}` despite having a two-point fiber
at `0`. -/
theorem exists_isGδ_dense_singleton_upperHemicontinuousAt_signJumpCorrespondence :
    ∃ D : Set ℝ, IsGδ D ∧ Dense D ∧
      D ⊆ {z : ℝ | (∃ t : ℝ, signJumpCorrespondence z = {t}) ∧
        UpperHemicontinuousAt signJumpCorrespondence z} := by
  let G : Set ℝ := {-1, 1}
  have hG_closed : IsClosed G := ((finite_singleton (1 : ℝ)).insert (-1)).isClosed
  have : PolishSpace G := hG_closed.polishSpace
  have : PolishSpace (Set.univ : Set G) := isClosed_univ.polishSpace
  exact exists_isGδ_dense_singleton_upperHemicontinuousAt (G := G)
    (dom_signJumpCorrespondence ▸ dense_univ)
    isClosed_graph_signJumpCorrespondence
    isQuasiContinuous_signJumpCorrespondence
    isOpenIntoSubspace_signJumpCorrespondence
    ⟨Set.univ, dense_univ, inferInstance⟩

/-- Rational-fiber correspondence `ratFibers : ℝ → Set ℚ` assigning to each `x : ℝ` the fiber
`{q : ℚ | (q : ℝ) = x}` (a singleton when `x` is rational and `∅` when `x` is irrational). -/
@[expose]
def ratFibers (x : ℝ) : Set ℚ := {q : ℚ | (q : ℝ) = x}

/-- Definitional unfolding of `PaperLib.SetValuedMap.ratFibers`. -/
lemma ratFibers_def (x : ℝ) : ratFibers x = {q : ℚ | (q : ℝ) = x} := rfl

@[simp, grind =]
lemma mem_ratFibers_iff {x : ℝ} {q : ℚ} : q ∈ ratFibers x ↔ (q : ℝ) = x := Iff.rfl

/-- The effective domain of `ratFibers` is `Set.range ((↑) : ℚ → ℝ)`. -/
lemma dom_ratFibers : dom ratFibers = Set.range ((↑) : ℚ → ℝ) := by
  ext x; simp [mem_dom_iff, Set.Nonempty]

/-- For every `S : Set ℝ`, `_root_.SetValuedMap.image ratFibers S = ((↑) : ℚ → ℝ) ⁻¹' S`. -/
@[simp]
lemma image_ratFibers (S : Set ℝ) :
    _root_.SetValuedMap.image ratFibers S = ((↑) : ℚ → ℝ) ⁻¹' S := by
  ext q; simp [mem_image_iff]

/-- `dom ratFibers` is dense in `ℝ`. -/
theorem dense_dom_ratFibers : Dense (dom ratFibers) :=
  dom_ratFibers ▸ Rat.denseRange_cast

/-- `graph ratFibers` is closed in `ℝ × ℚ`. -/
theorem isClosed_graph_ratFibers : IsClosed (graph ratFibers) :=
  isClosed_eq (Rat.continuous_coe_real.comp continuous_snd) continuous_fst

/-- `ratFibers` is quasi-continuous from `ℝ` to `ℚ`. -/
theorem isQuasiContinuous_ratFibers : IsQuasiContinuous ratFibers := by
  intro U V hU hV ⟨q₀, hq₀U, hq₀V⟩
  rw [image_ratFibers, mem_preimage] at hq₀U
  obtain ⟨W, hWo, hW_eq⟩ := Rat.isEmbedding_coe_real.isInducing.isOpen_iff.mp hV
  have hq₀W : (q₀ : ℝ) ∈ W := by change q₀ ∈ ((↑) : ℚ → ℝ) ⁻¹' W; rw [hW_eq]; exact hq₀V
  refine ⟨U ∩ W, inter_subset_left, hU.inter hWo, ⟨(q₀ : ℝ), hq₀U, hq₀W⟩, ?_⟩
  rw [image_ratFibers, ← hW_eq]
  exact Set.preimage_mono inter_subset_right

/-- `ratFibers` is open into `Set.univ : Set ℚ`. -/
theorem isOpenIntoSubspace_ratFibers_univ :
    IsOpenIntoSubspace ratFibers (Set.univ : Set ℚ) :=
  isOpenIntoSubspace_univ_iff.mpr fun O hO ↦ by
    rw [image_ratFibers]; exact hO.preimage Rat.continuous_coe_real

/-- **Sharpness of Target Completeness**: although `ratFibers : ℝ → Set ℚ` has dense effective
domain, closed graph, quasi-continuity, and openness into `Set.univ : Set ℚ`, no dense `Gδ` subset
of `ℝ` is contained in `dom ratFibers`. -/
theorem not_exists_isGδ_dense_subset_dom_ratFibers :
    ¬ ∃ D : Set ℝ, IsGδ D ∧ Dense D ∧ D ⊆ dom ratFibers := by
  rintro ⟨D, hD_Gδ, hD_dense, hD_sub⟩
  let I : Set ℝ := ⋂ q : ℚ, ({(q : ℝ)}ᶜ : Set ℝ)
  have hI_Gδ : IsGδ I := IsGδ.iInter_of_isOpen fun _ ↦ isOpen_compl_singleton
  have hI_dense : Dense I :=
    dense_iInter_of_isOpen (fun _ ↦ isOpen_compl_singleton) (fun _ ↦ dense_compl_singleton _)
  have hDI_res : D ∩ I ∈ residual ℝ :=
    inter_mem (residual_of_dense_Gδ hD_Gδ hD_dense) (residual_of_dense_Gδ hI_Gδ hI_dense)
  obtain ⟨x, hxD, hxI⟩ := (dense_of_mem_residual hDI_res).nonempty
  rw [dom_ratFibers] at hD_sub
  rcases hD_sub hxD with ⟨q, rfl⟩
  exact mem_iInter.mp hxI q rfl

/-- Target-completeness sharpness for the generic compact-valuedness theorem: `ratFibers` fails the
conclusion of `exists_isGδ_dense_isCompact_upperHemicontinuousAt_of_isGδ_stoneCechUnit`. -/
theorem not_exists_isGδ_dense_nonempty_upperHemicontinuousAt_ratFibers :
    ¬ ∃ D : Set ℝ, IsGδ D ∧ Dense D ∧
      D ⊆ {z : ℝ | (ratFibers z).Nonempty ∧ IsCompact (ratFibers z) ∧
        UpperHemicontinuousAt ratFibers z} :=
  fun ⟨D, hD_Gδ, hD_dense, hD_sub⟩ ↦
    not_exists_isGδ_dense_subset_dom_ratFibers ⟨D, hD_Gδ, hD_dense, fun _ hx ↦ (hD_sub hx).1⟩

/-- Target-completeness sharpness for the generic single-valuedness theorem: `ratFibers` fails the
conclusion of `exists_isGδ_dense_singleton_upperHemicontinuousAt`. -/
theorem not_exists_isGδ_dense_singleton_upperHemicontinuousAt_ratFibers :
    ¬ ∃ D : Set ℝ, IsGδ D ∧ Dense D ∧
      D ⊆ {z : ℝ | (∃ q : ℚ, ratFibers z = {q}) ∧ UpperHemicontinuousAt ratFibers z} := by
  rintro ⟨D, hD_Gδ, hD_dense, hD_sub⟩
  refine not_exists_isGδ_dense_subset_dom_ratFibers ⟨D, hD_Gδ, hD_dense, fun x hx ↦ ?_⟩
  rcases (hD_sub hx).1 with ⟨q, hq⟩
  rw [mem_dom_iff, hq]
  exact singleton_nonempty q

/-- Corollary of `ratFibers`: `ℚ` contains no dense completely metrizable subspace. -/
theorem not_exists_dense_isCompletelyMetrizableSpace_rat :
    ¬ ∃ M : Set (Set.univ : Set ℚ), Dense M ∧ TopologicalSpace.IsCompletelyMetrizableSpace M :=
  fun hM ↦ not_exists_isGδ_dense_singleton_upperHemicontinuousAt_ratFibers
    (exists_isGδ_dense_singleton_upperHemicontinuousAt dense_dom_ratFibers
      isClosed_graph_ratFibers isQuasiContinuous_ratFibers isOpenIntoSubspace_ratFibers_univ hM)

/-- Corollary of `ratFibers`: `ℚ` contains no dense Čech-complete subspace. -/
theorem not_exists_dense_isGδ_stoneCechUnit_rat :
    ¬ ∃ E : Set (Set.univ : Set ℚ),
      Dense E ∧ IsGδ (Set.range (stoneCechUnit : E → StoneCech E)) :=
  fun hE ↦ not_exists_isGδ_dense_nonempty_upperHemicontinuousAt_ratFibers
    (exists_isGδ_dense_isCompact_upperHemicontinuousAt_of_isGδ_stoneCechUnit dense_dom_ratFibers
      isClosed_graph_ratFibers isQuasiContinuous_ratFibers isOpenIntoSubspace_ratFibers_univ hE)

end Witnesses

end SetValuedMap

end PaperLib
