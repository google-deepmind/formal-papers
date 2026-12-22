module

public import PaperLib.Dynamics.Circle.ExpandingMap
public import PaperLib.Dynamics.Topological.DevaneyChaos

import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Vellekoop--Berglund Theorem: Transitivity Implies Devaney Chaos on Real Intervals

This module establishes the Vellekoop--Berglund theorem (*Amer. Math. Monthly* **101**(4), 1994,
353--355): on any nondegenerate real interval $I \subseteq \mathbb{R}$, a continuous
topologically transitive self-map $f : I \to I$ automatically has dense periodic points and
sensitive dependence on initial conditions, and therefore is Devaney chaotic if and only if it is
continuous and topologically transitive.

It also establishes general topological equivalences on spaces without isolated points (strictly
positive hitting times in `Dynamics.IsTopologicallyTransitive` and Birkhoff equivalence with
`Dynamics.IsPointTransitive`), together with canonical positive and sharpness witnesses
(`Dynamics.tentMapIcc`, `id` on $[0, 1]$, and `Dynamics.twoPointSwap` on `{0, 1} ⊆ ℝ`).

## Main declarations

- `Dynamics.isTopologicallyTransitive_iff_exists_pos_of_noIsolatedPoints`: equivalence between
  `n : ℕ` and `1 ≤ n` hitting times in `Dynamics.IsTopologicallyTransitive` on Hausdorff spaces
  without isolated points (`[PerfectSpace X]`).
- `Dynamics.isTopologicallyTransitive_iff_isPointTransitive_of_noIsolatedPoints`: equivalence
  between topological transitivity and existence of a dense orbit on second-countable Baire $T_1$
  spaces without isolated points.
- `Dynamics.dense_periodicPts_of_isTopologicallyTransitive_interval`: density of periodic points
  for any continuous topologically transitive self-map of a nondegenerate real interval.
- `Dynamics.hasSensitiveDependence_of_isTopologicallyTransitive_interval`: sensitive dependence on
  initial conditions for any continuous topologically transitive self-map of a nondegenerate real
  interval.
- `Dynamics.isMetricDevaneyChaotic_iff_isTopologicallyTransitive_interval`,
  `Dynamics.isMetricDevaneyChaotic_iff_isTopologicallyTransitive_Icc`,
  `Dynamics.isMetricDevaneyChaoticOn_iff_isTopologicallyTransitive_interval`: the
  Vellekoop--Berglund characterization of Devaney chaos on arbitrary nondegenerate intervals and
  closed intervals $[a, b]$ ($a < b$).
- `Dynamics.isTopologicallyTransitive_tentMapIcc`,
  `Dynamics.not_isTopologicallyTransitive_id_unitIcc`,
  `Dynamics.not_isMetricDevaneyChaotic_id_unitIcc`,
  `Dynamics.exists_noninterval_transitive_not_chaotic`: positive and sharpness witnesses.

## References

* Rezki Chemlal, *A note on combining chaotic dynamical systems using the fuzzy logic XOR
  operator*, arXiv:2101.00053 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Filter Function Metric Set Topology
open scoped Topology

/-! ### 1. Positive hitting times and point transitivity on spaces without isolated points -/

section TopologicalEquivalences

private lemma not_isOpen_singleton_of_perfectSpace {X : Type*} [TopologicalSpace X]
    [PerfectSpace X] (x : X) : ¬ IsOpen ({x} : Set X) := by
  intro hopen
  have hnb : (𝓝[≠] x).NeBot := (perfectSpace_iff_forall_not_isolated.mp inferInstance) x
  have hmem : ({x}ᶜ ∩ {x} : Set X) ∈ 𝓝[≠] x :=
    inter_mem_nhdsWithin {x}ᶜ (hopen.mem_nhds rfl)
  rw [compl_inter_self, empty_mem_iff_bot] at hmem
  exact hnb.ne hmem

/-- On any Hausdorff space without isolated points (`[PerfectSpace X]`), topological transitivity
is equivalent to requiring strictly positive hitting times `1 ≤ n`. -/
theorem isTopologicallyTransitive_iff_exists_pos_of_noIsolatedPoints
    {X : Type*} [TopologicalSpace X] [T2Space X] [PerfectSpace X] {f : X → X} :
    IsTopologicallyTransitive f ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ n : ℕ, 1 ≤ n ∧ (f^[n] '' U ∩ V).Nonempty := by
  refine ⟨fun h U V hU ⟨u, huU⟩ hV ⟨v, hvV⟩ ↦ ?_,
    fun h U V hU hUne hV hVne ↦ let ⟨n, _, hn⟩ := h U V hU hUne hV hVne; ⟨n, hn⟩⟩
  have hex : ∃ w ∈ V, w ≠ u := by
    by_contra hall
    push Not at hall
    have hVeq : V = {u} := Subset.antisymm (fun w hw ↦ hall w hw) fun w hw ↦ by
      rw [mem_singleton_iff.mp hw]
      rcases eq_or_ne v u with rfl | hvu
      · exact hvV
      · exact absurd (hall v hvV) hvu
    exact not_isOpen_singleton_of_perfectSpace u (hVeq ▸ hV)
  obtain ⟨w, hwV, hwu⟩ := hex
  obtain ⟨W₁, W₂, hW₁, hW₂, huW₁, hwW₂, hdisj⟩ := t2_separation hwu.symm
  obtain ⟨n, z, ⟨y, hy, rfl⟩, hz⟩ := h (U ∩ W₁) (V ∩ W₂)
    (hU.inter hW₁) ⟨u, huU, huW₁⟩ (hV.inter hW₂) ⟨w, hwV, hwW₂⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [iterate_zero, id_eq] at hz
    exact absurd (Set.disjoint_left.mp hdisj hy.2 hz.2) id
  · exact ⟨n, Nat.pos_of_ne_zero hn0, f^[n] y, ⟨y, hy.1, rfl⟩, hz.1⟩

/-- On any nonempty second-countable Baire $T_1$ space without isolated points, a continuous
self-map $f : X \to X$ is topologically transitive if and only if it is point-transitive (admits a
point with dense forward orbit). -/
theorem isTopologicallyTransitive_iff_isPointTransitive_of_noIsolatedPoints
    {X : Type*} [TopologicalSpace X] [T1Space X] [PerfectSpace X] [SecondCountableTopology X]
    [BaireSpace X] [Nonempty X] {f : X → X} (hcont : Continuous f) :
    IsTopologicallyTransitive f ↔ IsPointTransitive f := by
  classical
  refine ⟨fun h ↦ h.isPointTransitive hcont, fun ⟨x₀, hx₀⟩ U V hU ⟨u, huU⟩ hV ⟨v, hvV⟩ ↦ ?_⟩
  obtain ⟨_, hmemU, n₁, rfl⟩ := hx₀.inter_open_nonempty U hU ⟨u, huU⟩
  let S : Finset X := (Finset.range (n₁ + 1)).image (fun k ↦ f^[k] x₀)
  have hS_closed : IsClosed (S : Set X) := S.finite_toSet.isClosed
  have hne : (V \ (S : Set X)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hV_fin : V.Finite := S.finite_toSet.subset hemp
    have hV_sub : (V \ {v}).Finite := hV_fin.sdiff
    have hsing : ({v} : Set X) = V ∩ (V \ {v})ᶜ := by
      ext z; simp only [mem_singleton_iff, mem_inter_iff, mem_compl_iff, Set.mem_sdiff]
      constructor
      · rintro rfl; exact ⟨hvV, fun ⟨_, hz⟩ ↦ hz rfl⟩
      · rintro ⟨hzV, hnot⟩
        by_contra hzv
        exact hnot ⟨hzV, hzv⟩
    exact not_isOpen_singleton_of_perfectSpace v (hsing ▸ hV.inter hV_sub.isClosed.isOpen_compl)
  obtain ⟨w, hwV, hwS⟩ := hne
  have hw_open : IsOpen (V ∩ (S : Set X)ᶜ) := hV.inter hS_closed.isOpen_compl
  obtain ⟨_, ⟨hzV, hzS⟩, n₂, rfl⟩ := hx₀.inter_open_nonempty _ hw_open ⟨w, hwV, hwS⟩
  have hn_gt : n₁ < n₂ := by
    by_contra! hle
    exact hzS (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨n₂, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), rfl⟩))
  refine ⟨n₂ - n₁, f^[n₂] x₀, ⟨f^[n₁] x₀, hmemU, ?_⟩, hzV⟩
  rw [← iterate_add_apply, Nat.sub_add_cancel hn_gt.le]

end TopologicalEquivalences

/-! ### 2. Interval topology, infinite/perfect properties, and IVT helpers -/

section IntervalAux

private lemma mem_uIcc_of_ordConnected {I : Set ℝ} (hI : I.OrdConnected) {a b x : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) (hx : x ∈ uIcc a b) : x ∈ I := by
  rcases le_total a b with hab | hba
  · exact hI.out ha hb (by simpa [uIcc_of_le hab] using hx)
  · exact hI.out hb ha (by simpa [uIcc_of_ge hba] using hx)

private lemma infinite_of_ordConnected_nontrivial {I : Set ℝ} (hI : I.OrdConnected)
    (hI_nt : I.Nontrivial) : Infinite ↥I := by
  obtain ⟨a, ha, b, hb, hab⟩ := hI_nt
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact ((Set.Icc_infinite hlt).mono (hI.out ha hb)).to_subtype
  · exact ((Set.Icc_infinite hlt).mono (hI.out hb ha)).to_subtype

private lemma exists_between_dist_lt {I : Set ℝ} (hI : I.OrdConnected) {x y : ↥I}
    (hxy : x ≠ y) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ↥I, (((x : ℝ) < (y : ℝ) → (x : ℝ) < (z : ℝ) ∧ (z : ℝ) < (y : ℝ)) ∧
      ((y : ℝ) < (x : ℝ) → (y : ℝ) < (z : ℝ) ∧ (z : ℝ) < (x : ℝ))) ∧ dist z x < ε := by
  have hyx_ne : (y : ℝ) - (x : ℝ) ≠ 0 := sub_ne_zero.mpr (fun h ↦ hxy (Subtype.ext h.symm))
  have hdist_pos : 0 < |(y : ℝ) - (x : ℝ)| := abs_pos.mpr hyx_ne
  let t : ℝ := min (1 / 2 : ℝ) (ε / (2 * |(y : ℝ) - (x : ℝ)|))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_eps : t ≤ ε / (2 * |(y : ℝ) - (x : ℝ)|) := min_le_right _ _
  let zr : ℝ := (1 - t) * (x : ℝ) + t * (y : ℝ)
  have hzr_mem : zr ∈ I := by
    refine mem_uIcc_of_ordConnected hI x.property y.property ?_
    rcases le_total (x : ℝ) (y : ℝ) with hle | hge
    · rw [uIcc_of_le hle]; exact ⟨by nlinarith, by nlinarith⟩
    · rw [uIcc_of_ge hge]; exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨⟨zr, hzr_mem⟩, ⟨fun hlt ↦ ⟨by dsimp [zr]; nlinarith, by dsimp [zr]; nlinarith⟩,
    fun hgt ↦ ⟨by dsimp [zr]; nlinarith, by dsimp [zr]; nlinarith⟩⟩, ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq,
    show zr - (x : ℝ) = t * ((y : ℝ) - (x : ℝ)) by dsimp [zr]; ring,
    abs_mul, abs_of_pos ht_pos]
  calc t * |(y : ℝ) - (x : ℝ)|
      ≤ (ε / (2 * |(y : ℝ) - (x : ℝ)|)) * |(y : ℝ) - (x : ℝ)| :=
        mul_le_mul_of_nonneg_right ht_le_eps hdist_pos.le
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

private lemma perfectSpace_of_ordConnected_nontrivial {I : Set ℝ} (hI : I.OrdConnected)
    (hI_nt : I.Nontrivial) : PerfectSpace ↥I := by
  rw [perfectSpace_iff_forall_not_isolated]
  intro x
  obtain ⟨y, hy⟩ : ∃ y : ↥I, y ≠ x := by
    obtain ⟨a, ha, b, hb, hab⟩ := hI_nt
    by_cases hax : a = (x : ℝ)
    · exact ⟨⟨b, hb⟩, fun h ↦ hab (hax.trans (congrArg Subtype.val h).symm)⟩
    · exact ⟨⟨a, ha⟩, fun h ↦ hax (congrArg Subtype.val h)⟩
  rw [Filter.neBot_iff]
  intro hbot
  have hemp : (∅ : Set ↥I) ∈ 𝓝[≠] x := hbot ▸ Filter.empty_mem_iff_bot.mpr rfl
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hemp
  obtain ⟨z, ⟨hxy, hyx⟩, hzx_dist⟩ := exists_between_dist_lt hI hy.symm hε
  have hzx : z ≠ x := fun h ↦ by
    rcases lt_or_gt_of_ne hy.symm with h1 | h2
    · exact (hxy h1).1.ne (congrArg Subtype.val h.symm)
    · exact (hyx h2).2.ne (congrArg Subtype.val h)
  exact Set.notMem_empty z (hball ⟨Metric.mem_ball.mpr hzx_dist, hzx⟩)

private lemma exists_mem_uIcc_eq_of_le_of_le {I : Set ℝ} (hI : I.OrdConnected) {g : ↥I → ℝ}
    (hg : Continuous g) (u v : ↥I) {c : ℝ}
    (hc : (g u ≤ c ∧ c ≤ g v) ∨ (g v ≤ c ∧ c ≤ g u)) :
    ∃ w : ↥I, (w : ℝ) ∈ uIcc (u : ℝ) (v : ℝ) ∧ g w = c := by
  wlog huv : (u : ℝ) ≤ (v : ℝ) generalizing u v
  · obtain ⟨w, hw, hgw⟩ := this v u hc.symm (not_le.mp huv).le
    exact ⟨w, uIcc_comm (v : ℝ) (u : ℝ) ▸ hw, hgw⟩
  let clamp : ℝ → ↥I := fun r ↦
    ⟨max (u : ℝ) (min r (v : ℝ)), hI.out u.property v.property ⟨le_max_left _ _, max_le huv
        (min_le_right _ _)⟩⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _
  let G : ℝ → ℝ := g ∘ clamp
  have hG_cont : Continuous G := hg.comp hclamp_cont
  have hG_eq : ∀ (r : ℝ) (hr : r ∈ Icc (u : ℝ) (v : ℝ)), G r =
      g ⟨r, hI.out u.property v.property hr⟩ :=
    fun r hr ↦ congrArg g (Subtype.ext (by dsimp [clamp]; rw [min_eq_left hr.2, max_eq_right hr.1]))
  have hGu : G u = g u := hG_eq (u : ℝ) ⟨le_rfl, huv⟩
  have hGv : G v = g v := hG_eq (v : ℝ) ⟨huv, le_rfl⟩
  have hex : ∃ w ∈ Icc (u : ℝ) (v : ℝ), G w = c := by
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact intermediate_value_Icc huv hG_cont.continuousOn ⟨hGu ▸ h1, hGv ▸ h2⟩
    · exact intermediate_value_Icc' huv hG_cont.continuousOn ⟨hGv ▸ h1, hGu ▸ h2⟩
  obtain ⟨w, hw, hGw⟩ := hex
  exact ⟨⟨w, hI.out u.property v.property hw⟩, uIcc_of_le huv ▸ hw, (hG_eq w hw).symm.trans hGw⟩

private lemma ordConnected_coe_image {I : Set ℝ} (hI : I.OrdConnected) {g : ↥I → ↥I}
    (hg : Continuous g) {S : Set ↥I} (hS : (Subtype.val '' S).OrdConnected) :
    (Subtype.val '' (g '' S)).OrdConnected := by
  refine Set.ordConnected_iff.mpr fun x hx y hy hxy z hz ↦ ?_
  obtain ⟨x', ⟨u, hu, rfl⟩, rfl⟩ := hx
  obtain ⟨y', ⟨v, hv, rfl⟩, rfl⟩ := hy
  have hc : ((g u : ℝ) ≤ z ∧ z ≤ (g v : ℝ)) ∨ ((g v : ℝ) ≤ z ∧ z ≤ (g u : ℝ)) :=
    Or.inl ⟨hz.1, hz.2⟩
  obtain ⟨w, hw_uIcc, hgw⟩ := exists_mem_uIcc_eq_of_le_of_le hI
    (continuous_subtypeVal.comp hg) u v hc
  have hw_S : w ∈ S := by
    have hw_im : (w : ℝ) ∈ Subtype.val '' S :=
      mem_uIcc_of_ordConnected hS ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ hw_uIcc
    obtain ⟨w', hw'S, hw'eq⟩ := hw_im
    exact Subtype.ext hw'eq ▸ hw'S
  exact ⟨g w, ⟨w, hw_S, rfl⟩, hgw⟩

private lemma exists_shrunk_Ioo_subset_open {I : Set ℝ} (hI : I.OrdConnected)
    (hI_nt : I.Nontrivial) {O : Set ↥I} (hO_open : IsOpen O) (hO_ne : O.Nonempty) :
    ∃ a b : ℝ, a < b ∧ Icc a b ⊆ I ∧ (∀ y : ↥I, (y : ℝ) ∈ Ioo a b → y ∈ O) ∧
      (∃ u : ↥I, (u : ℝ) < a) ∧ (∃ v : ↥I, b < (v : ℝ)) := by
  obtain ⟨x₀, hx₀O⟩ := hO_ne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hO_open x₀ hx₀O
  obtain ⟨z, hzx₀⟩ : ∃ z : ↥I, z ≠ x₀ := by
    obtain ⟨p, hp, q, hq, hpq⟩ := hI_nt
    exact if hpx : p = (x₀ : ℝ)
      then ⟨⟨q, hq⟩, fun h ↦ hpq (hpx.trans (congrArg Subtype.val h).symm)⟩
      else ⟨⟨p, hp⟩, fun h ↦ hpx (congrArg Subtype.val h)⟩
  obtain ⟨pe, ⟨hxz, hzx⟩, hpe_dist⟩ := exists_between_dist_lt hI hzx₀.symm hδ
  rw [Subtype.dist_eq, Real.dist_eq] at hpe_dist
  have hpe_ne : (pe : ℝ) ≠ (x₀ : ℝ) := fun h ↦ by
    rcases lt_or_gt_of_ne hzx₀.symm with h1 | h2
    · exact (hxz h1).1.ne h.symm
    · exact (hzx h2).2.ne h
  let lo : ℝ := min (x₀ : ℝ) (pe : ℝ)
  let hi : ℝ := max (x₀ : ℝ) (pe : ℝ)
  have hlo_mem : lo ∈ I := by
    rcases min_cases (x₀ : ℝ) (pe : ℝ) with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [lo, h]
  have hhi_mem : hi ∈ I := by
    rcases max_cases (x₀ : ℝ) (pe : ℝ) with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [hi, h]
  have hlo_lt_hi : lo < hi := by
    rcases lt_or_gt_of_ne hpe_ne with hlt | hlt <;> simp [lo, hi, hlt.le, hlt]
  have hhi_sub_lo : hi - lo = |(pe : ℝ) - (x₀ : ℝ)| := by
    rcases le_total (x₀ : ℝ) (pe : ℝ) with h | h <;>
      simp [lo, hi, h, abs_of_nonneg, abs_of_nonpos]
  let d : ℝ := hi - lo
  refine ⟨lo + d / 4, lo + 3 * d / 4, by dsimp [d]; linarith, fun r hr ↦
    hI.out hlo_mem hhi_mem ⟨by dsimp [d] at *; linarith [hr.1], by dsimp [d] at *; linarith [hr.2]⟩,
    fun y hy ↦ hball ?_, ⟨⟨lo, hlo_mem⟩, by dsimp [d]; linarith⟩,
    ⟨⟨hi, hhi_mem⟩, by dsimp [d]; linarith⟩⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
  have h1 : lo ≤ (x₀ : ℝ) := min_le_left _ _
  have h2 : (x₀ : ℝ) ≤ hi := le_max_left _ _
  have hlo_y : lo < (y : ℝ) := by dsimp [d] at *; linarith [hy.1]
  have hy_hi : (y : ℝ) < hi := by dsimp [d] at *; linarith [hy.2]
  exact ⟨by linarith, by linarith⟩

end IntervalAux

/-! ### 3. Vellekoop--Berglund theorem and chaos characterization -/

section VellekoopBerglundCore

private lemma exists_mem_interior_isFixedPt_of_isTopologicallyTransitive
    {I : Set ℝ} (hI : I.OrdConnected) (hI_nt : I.Nontrivial) {g : ↥I → ↥I}
    (hg : Continuous g) (htrans : IsTopologicallyTransitive g) :
    ∃ p : ↥I, (∃ u : ↥I, (u : ℝ) < (p : ℝ)) ∧ (∃ v : ↥I, (p : ℝ) < (v : ℝ)) ∧ g p = p := by
  let Iint : Set ↥I := {x : ↥I | (∃ u : ↥I, (u : ℝ) < (x : ℝ)) ∧ (∃ v : ↥I, (x : ℝ) < (v : ℝ))}
  have hmain : ∀ x₁ ∈ I, ∀ x₂ ∈ I, x₁ < x₂ →
      ∃ p : ↥I, (∃ u : ↥I, (u : ℝ) < (p : ℝ)) ∧ (∃ v : ↥I, (p : ℝ) < (v : ℝ)) ∧ g p = p := by
    intro x₁ hx₁ x₂ hx₂ hx12
    have hmid : ((x₁ + x₂) / 2) ∈ I := hI.out hx₁ hx₂ ⟨by linarith, by linarith⟩
    have hmid_int : ⟨(x₁ + x₂) / 2, hmid⟩ ∈ Iint :=
      ⟨⟨⟨x₁, hx₁⟩, by dsimp; linarith⟩, ⟨⟨x₂, hx₂⟩, by dsimp; linarith⟩⟩
    by_contra hnofix
    push Not at hnofix
    have hsign : (∀ x ∈ Iint, (x : ℝ) < (g x : ℝ)) ∨ (∀ x ∈ Iint, (g x : ℝ) < (x : ℝ)) := by
      let m0 : ↥I := ⟨(x₁ + x₂) / 2, hmid⟩
      have hivt : ∀ u v : ↥I, u ∈ Iint → v ∈ Iint →
          (g u : ℝ) < (u : ℝ) → (v : ℝ) < (g v : ℝ) → False := by
        intro u v hu hv hgu hgv
        let diff : ↥I → ℝ := fun z ↦ (g z : ℝ) - (z : ℝ)
        have hdiff_cont : Continuous diff :=
          (continuous_subtypeVal.comp hg).sub continuous_subtypeVal
        obtain ⟨w, hw_uIcc, hgw⟩ := exists_mem_uIcc_eq_of_le_of_le hI hdiff_cont u v (c := 0)
          (Or.inl ⟨by dsimp [diff]; linarith, by dsimp [diff]; linarith⟩)
        have hw_int : w ∈ Iint := by
          rcases mem_uIcc.mp hw_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨⟨hu.1.choose, hu.1.choose_spec.trans_le h1⟩,
              ⟨hv.2.choose, h2.trans_lt hv.2.choose_spec⟩⟩
          · exact ⟨⟨hv.1.choose, hv.1.choose_spec.trans_le h1⟩,
              ⟨hu.2.choose, h2.trans_lt hu.2.choose_spec⟩⟩
        exact hnofix w hw_int.1 hw_int.2 (Subtype.ext (by dsimp [diff] at hgw; linarith))
      rcases lt_or_gt_of_ne (fun heq ↦ hnofix m0 hmid_int.1 hmid_int.2 (Subtype.ext heq.symm))
          with hm_gt | hm_lt
      · refine Or.inl fun x hx ↦ ?_
        rcases lt_or_gt_of_ne (fun heq ↦ hnofix x hx.1 hx.2 (Subtype.ext heq.symm))
            with hx_gt | hx_lt
        · exact hx_gt
        · exact (hivt x m0 hx hmid_int hx_lt hm_gt).elim
      · refine Or.inr fun x hx ↦ ?_
        rcases lt_or_gt_of_ne (fun heq ↦ hnofix x hx.1 hx.2 (Subtype.ext heq.symm))
            with hx_gt | hx_lt
        · exact (hivt m0 x hmid_int hx hm_lt hx_gt).elim
        · exact hx_lt
    let c : ↥I := ⟨(x₁ + x₂) / 2, hmid⟩
    have hc_int : c ∈ Iint := hmid_int
    have hg_cont : Continuous (fun z : ↥I ↦ (g z : ℝ)) := continuous_subtypeVal.comp hg
    rcases hsign with hpos | hneg
    · have hle_all : ∀ x : ↥I, (c : ℝ) ≤ (x : ℝ) → (c : ℝ) ≤ (g x : ℝ) := fun x hcx ↦ by
        by_cases hx_int : x ∈ Iint
        · exact hcx.trans (hpos x hx_int).le
        · by_contra! hgx
          obtain ⟨δ, hδ, hball⟩ :=
            Metric.continuous_iff.mp hg_cont x ((c : ℝ) - (g x : ℝ)) (by linarith)
          have hcx_lt : (c : ℝ) < (x : ℝ) :=
            lt_of_le_of_ne hcx fun hce ↦ hx_int (Subtype.ext hce ▸ hc_int)
          obtain ⟨z, ⟨_, hgt⟩, hz_dist⟩ :=
            exists_between_dist_lt hI (fun h ↦ hcx_lt.ne' (congrArg Subtype.val h)) hδ
          obtain ⟨hcz, hzx⟩ := hgt hcx_lt
          have hz_int : z ∈ Iint := ⟨⟨hc_int.1.choose, hc_int.1.choose_spec.trans hcz⟩, ⟨x, hzx⟩⟩
          linarith [(abs_lt.mp (hball z hz_dist)).2, hpos z hz_int]
      obtain ⟨n, _, ⟨x, hxU, rfl⟩, hyV⟩ := htrans {x : ↥I | (c : ℝ) < (x : ℝ)}
        {x : ↥I | (x : ℝ) < (c : ℝ)} (isOpen_Ioi.preimage continuous_subtypeVal) hc_int.2
        (isOpen_Iio.preimage continuous_subtypeVal) hc_int.1
      have hinv : ∀ m : ℕ, (c : ℝ) ≤ (g^[m] x : ℝ) := fun m ↦ by
        induction m with
        | zero => exact hxU.le
        | succ m ih => rw [iterate_succ_apply']; exact hle_all _ ih
      exact not_lt_of_ge (hinv n) hyV
    · have hle_all : ∀ x : ↥I, (x : ℝ) ≤ (c : ℝ) → (g x : ℝ) ≤ (c : ℝ) := fun x hxc ↦ by
        by_cases hx_int : x ∈ Iint
        · exact (hneg x hx_int).le.trans hxc
        · by_contra! hgx
          obtain ⟨δ, hδ, hball⟩ :=
            Metric.continuous_iff.mp hg_cont x ((g x : ℝ) - (c : ℝ)) (by linarith)
          have hxc_lt : (x : ℝ) < (c : ℝ) :=
            lt_of_le_of_ne hxc fun hce ↦ hx_int (Subtype.ext hce.symm ▸ hc_int)
          obtain ⟨z, ⟨hlt, _⟩, hz_dist⟩ :=
            exists_between_dist_lt hI (fun h ↦ hxc_lt.ne (congrArg Subtype.val h)) hδ
          obtain ⟨hxz, hzc⟩ := hlt hxc_lt
          have hz_int : z ∈ Iint :=
            ⟨⟨x, hxz⟩, ⟨hc_int.2.choose, hzc.trans hc_int.2.choose_spec⟩⟩
          linarith [(abs_lt.mp (hball z hz_dist)).1, hneg z hz_int]
      obtain ⟨n, _, ⟨x, hxU, rfl⟩, hyV⟩ := htrans {x : ↥I | (x : ℝ) < (c : ℝ)}
        {x : ↥I | (c : ℝ) < (x : ℝ)} (isOpen_Iio.preimage continuous_subtypeVal) hc_int.1
        (isOpen_Ioi.preimage continuous_subtypeVal) hc_int.2
      have hinv : ∀ m : ℕ, (g^[m] x : ℝ) ≤ (c : ℝ) := fun m ↦ by
        induction m with
        | zero => exact hxU.le
        | succ m ih => rw [iterate_succ_apply']; exact hle_all _ ih
      exact not_lt_of_ge (hinv n) hyV
  obtain ⟨x₁, hx₁, x₂, hx₂, hxne⟩ := hI_nt
  rcases lt_or_gt_of_ne hxne with h12 | h21
  · exact hmain x₁ hx₁ x₂ hx₂ h12
  · exact hmain x₂ hx₂ x₁ hx₁ h21

private lemma case1_contradiction_of_hit_fixedPt
    {I : Set ℝ} (hI : I.OrdConnected) (_ : I.Nontrivial) {g : ↥I → ↥I}
    (hg : Continuous g) (htrans : IsTopologicallyTransitive g)
    {p : ↥I} (hp : g p = p) {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ I)
    (hno : ∀ y : ↥I, (y : ℝ) ∈ Ioo a b → ∀ n ≥ 1, g^[n] y ≠ y)
    (hside : ((∀ y : ↥I, (y : ℝ) ∈ Ioo a b → (y : ℝ) < (p : ℝ)) ∧ ∃ u : ↥I, (u : ℝ) < a) ∨
      ((∀ y : ↥I, (y : ℝ) ∈ Ioo a b → (p : ℝ) < (y : ℝ)) ∧ ∃ v : ↥I, b < (v : ℝ)))
    (hk : ∃ k ≥ 1, ∃ x₁ : ↥I, (x₁ : ℝ) ∈ Ioo a b ∧ g^[k] x₁ = p) : False := by
  classical
  obtain ⟨k, hk1, x₁, hx₁_mem, hx₁_hit⟩ := hk
  have hx₁_tail : ∀ m ≥ k, g^[m] x₁ = p := fun m hm ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_comm, iterate_add_apply, hx₁_hit, IsFixedPt.iterate hp d]
  have hsign : ∀ m ≥ k, ∀ y : ↥I, (y : ℝ) ∈ Ioo a b →
      ((x₁ : ℝ) < (p : ℝ) → (y : ℝ) < (g^[m] y : ℝ)) ∧
      ((p : ℝ) < (x₁ : ℝ) → (g^[m] y : ℝ) < (y : ℝ)) := by
    intro m hm y hy
    have hm1 : 1 ≤ m := hk1.trans hm
    have hdiff_cont : Continuous (fun z : ↥I ↦ (g^[m] z : ℝ) - (z : ℝ)) :=
      (continuous_subtypeVal.comp (hg.iterate m)).sub continuous_subtypeVal
    have hneq : ∀ z : ↥I, (z : ℝ) ∈ Ioo a b → (g^[m] z : ℝ) ≠ (z : ℝ) := fun z hz heq ↦
      hno z hz m hm1 (Subtype.ext heq)
    constructor <;> intro hxp
    · by_contra! hle
      have hlt : (g^[m] y : ℝ) < (y : ℝ) := lt_of_le_of_ne hle (hneq y hy)
      have hfx₁ : (x₁ : ℝ) < (g^[m] x₁ : ℝ) := by rw [hx₁_tail m hm]; exact hxp
      obtain ⟨w, hw_uIcc, hgw⟩ := exists_mem_uIcc_eq_of_le_of_le hI hdiff_cont x₁ y (c := 0)
        (Or.inr ⟨show (g^[m] y : ℝ) - (y : ℝ) ≤ 0 by linarith,
          show 0 ≤ (g^[m] x₁ : ℝ) - (x₁ : ℝ) by linarith⟩)
      have hw_Ioo : (w : ℝ) ∈ Ioo a b := by
        rcases mem_uIcc.mp hw_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨hx₁_mem.1.trans_le h1, h2.trans_lt hy.2⟩
        · exact ⟨hy.1.trans_le h1, h2.trans_lt hx₁_mem.2⟩
      exact hneq w hw_Ioo (sub_eq_zero.mp hgw)
    · by_contra! hge
      have hlt : (y : ℝ) < (g^[m] y : ℝ) := lt_of_le_of_ne hge (hneq y hy).symm
      have hfx₁ : (g^[m] x₁ : ℝ) < (x₁ : ℝ) := by rw [hx₁_tail m hm]; exact hxp
      obtain ⟨w, hw_uIcc, hgw⟩ := exists_mem_uIcc_eq_of_le_of_le hI hdiff_cont x₁ y (c := 0)
        (Or.inl ⟨show (g^[m] x₁ : ℝ) - (x₁ : ℝ) ≤ 0 by linarith,
          show 0 ≤ (g^[m] y : ℝ) - (y : ℝ) by linarith⟩)
      have hw_Ioo : (w : ℝ) ∈ Ioo a b := by
        rcases mem_uIcc.mp hw_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨hx₁_mem.1.trans_le h1, h2.trans_lt hy.2⟩
        · exact ⟨hy.1.trans_le h1, h2.trans_lt hx₁_mem.2⟩
      exact hneq w hw_Ioo (sub_eq_zero.mp hgw)
  let F : Set ↥I := ((Finset.range k).image (fun m ↦ g^[m] x₁) : Finset ↥I)
  have hF_fin : F.Finite := Finset.finite_toSet _
  have hsub_side : ∀ (L : Set ↥I), IsOpen L → L.Infinite →
      (∀ m ≥ k, ∀ y : ↥I, (y : ℝ) ∈ Ioo a b → g^[m] y ∉ L) → False := by
    intro L hL_open hL_inf hL_disj
    obtain ⟨v₀, hv₀L, hv₀F⟩ := (hL_inf.sdiff hF_fin).nonempty
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (hL_open.inter hF_fin.isClosed.isOpen_compl)
      v₀ ⟨hv₀L, hv₀F⟩
    let V : Set ↥I := Metric.ball v₀ (r / 2)
    have hV_sub_L : V ⊆ L :=
      fun z hz ↦ (hr_sub (Metric.ball_subset_ball (half_le_self hr_pos.le) hz)).1
    let B : Set ↥I := Metric.closedBall v₀ (r / 2)
    have hF_sub_Bc : F ⊆ Bᶜ := fun z hzF hzB ↦
      (hr_sub ((Metric.mem_closedBall.mp hzB).trans_lt (half_lt_self hr_pos))).2 hzF
    let W : Set ↥I := {y : ↥I | (y : ℝ) ∈ Ioo a b} ∩ ⋂ m ∈ Finset.range k, (g^[m]) ⁻¹' Bᶜ
    have hW_open : IsOpen W := (isOpen_Ioo.preimage continuous_subtypeVal).inter
      (isOpen_biInter_finset fun m _ ↦ Metric.isClosed_closedBall.isOpen_compl.preimage
        (hg.iterate m))
    have hx₁_W : x₁ ∈ W := ⟨hx₁_mem, Set.mem_iInter₂.mpr fun m hm ↦
      hF_sub_Bc (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, hm, rfl⟩))⟩
    obtain ⟨n, _, ⟨y, hyW, rfl⟩, hyV⟩ :=
      htrans W V hW_open ⟨x₁, hx₁_W⟩ Metric.isOpen_ball ⟨v₀, Metric.mem_ball_self (half_pos hr_pos)⟩
    by_cases hn_lt : n < k
    · exact Set.mem_iInter₂.mp hyW.2 n (Finset.mem_range.mpr hn_lt)
        (Metric.ball_subset_closedBall hyV)
    · exact hL_disj n (Nat.le_of_not_lt hn_lt) y hyW.1 (hV_sub_L hyV)
  rcases hside with ⟨hlt_p, u, hu⟩ | ⟨hp_lt, v, hv⟩
  · have huIcc_sub : Ioo (u : ℝ) a ⊆ I :=
      fun r hr ↦ hI.out u.property (hsub (left_mem_Icc.mpr hab.le)) ⟨hr.1.le, hr.2.le⟩
    refine hsub_side {y : ↥I | (y : ℝ) ∈ Ioo (u : ℝ) a} (isOpen_Ioo.preimage continuous_subtypeVal)
      ((Set.Ioo_infinite hu).preimage
        (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]; exact huIcc_sub))
      fun m hm y hy hyL ↦ ?_
    have hgt := (hsign m hm y hy).1 (hlt_p x₁ hx₁_mem)
    linarith [hy.1, hyL.2]
  · have hvIcc_sub : Ioo b (v : ℝ) ⊆ I :=
      fun r hr ↦ hI.out (hsub (right_mem_Icc.mpr hab.le)) v.property ⟨hr.1.le, hr.2.le⟩
    refine hsub_side {y : ↥I | (y : ℝ) ∈ Ioo b (v : ℝ)} (isOpen_Ioo.preimage continuous_subtypeVal)
      ((Set.Ioo_infinite hv).preimage
        (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]; exact hvIcc_sub))
      fun m hm y hy hyL ↦ ?_
    have hlt := (hsign m hm y hy).2 (hp_lt x₁ hx₁_mem)
    linarith [hy.2, hyL.1]

private lemma finite_closure_diff_of_ordConnected (S : Set ℝ) (hS : S.OrdConnected) :
    (closure S \ S).Finite := by
  by_contra hinf
  have hinf' : (closure S \ S).Infinite := hinf
  obtain ⟨t, ht_sub, ht_card⟩ := hinf'.exists_subset_card_eq 3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht_card
  have hmem : ∀ w ∈ ({x, y, z} : Finset ℝ), w ∈ closure S \ S := fun w hw ↦ ht_sub hw
  have htriple : ∃ a b c : ℝ, a ∈ closure S ∧ b ∉ S ∧ c ∈ closure S ∧ a < b ∧ b < c := by
    have hx := hmem x (by simp)
    have hy := hmem y (by simp)
    have hz := hmem z (by simp)
    rcases lt_or_gt_of_ne hxy with hxy' | hyx' <;>
      rcases lt_or_gt_of_ne hxz with hxz' | hzx' <;>
      rcases lt_or_gt_of_ne hyz with hyz' | hzy'
    · exact ⟨x, y, z, hx.1, hy.2, hz.1, hxy', hyz'⟩
    · exact ⟨x, z, y, hx.1, hz.2, hy.1, hxz', hzy'⟩
    · exact (not_lt_of_gt hzx' (hxy'.trans hyz')).elim
    · exact ⟨z, x, y, hz.1, hx.2, hy.1, hzx', hxy'⟩
    · exact ⟨y, x, z, hy.1, hx.2, hz.1, hyx', hxz'⟩
    · exact (not_lt_of_gt hxz' (hzy'.trans hyx')).elim
    · exact ⟨y, z, x, hy.1, hz.2, hx.1, hyz', hzx'⟩
    · exact ⟨z, y, x, hz.1, hy.2, hx.1, hzy', hyx'⟩
  obtain ⟨a, b, c, ha_cl, hb_notS, hc_cl, hab, hbc⟩ := htriple
  obtain ⟨s₁, hs₁, hs₁_dist⟩ := Metric.mem_closure_iff.mp ha_cl (b - a) (sub_pos.mpr hab)
  obtain ⟨s₂, hs₂, hs₂_dist⟩ := Metric.mem_closure_iff.mp hc_cl (c - b) (sub_pos.mpr hbc)
  rw [Real.dist_eq, abs_lt] at hs₁_dist hs₂_dist
  exact hb_notS (hS.out hs₁ hs₂ ⟨by linarith, by linarith⟩)

private lemma finite_compl_of_finite_iUnion_ordConnected_dense {I : Set ℝ} {m : ℕ}
    {M : Fin m → Set ↥I} (hM_ord : ∀ j : Fin m, (Subtype.val '' M j).OrdConnected)
    (hM_dense : Dense (⋃ j : Fin m, M j)) :
    (⋃ j : Fin m, M j)ᶜ.Finite := by
  have hsub : Subtype.val '' (⋃ j : Fin m, M j)ᶜ ⊆
      ⋃ j : Fin m, (closure (Subtype.val '' M j) \ Subtype.val '' M j) := by
    rintro _ ⟨x, hx_compl, rfl⟩
    have hx_cl : x ∈ closure (⋃ j : Fin m, M j) := hM_dense x
    have hx_cl_uni : x ∈ ⋃ j : Fin m, closure (M j) := by
      rwa [closure_iUnion_of_finite] at hx_cl
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx_cl_uni
    refine mem_iUnion.mpr ⟨j, ?_, fun him ↦ hx_compl (mem_iUnion.mpr ⟨j, ?_⟩)⟩
    · rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨y, hyM, hyd⟩ := Metric.mem_closure_iff.mp hj ε hε
      exact ⟨y.val, ⟨y, hyM, rfl⟩, by simpa [Subtype.dist_eq, Real.dist_eq] using hyd⟩
    · obtain ⟨y, hyM, hy_eq⟩ := him
      exact Subtype.ext hy_eq ▸ hyM
  have hfin_rhs : (⋃ j : Fin m, (closure (Subtype.val '' M j) \ Subtype.val '' M j)).Finite :=
    Set.finite_iUnion fun j ↦ finite_closure_diff_of_ordConnected _ (hM_ord j)
  exact Set.Finite.of_finite_image (hfin_rhs.subset hsub) Subtype.val_injective.injOn

private lemma path_graph_bijection_two_cycle {r : ℕ} (hr : 2 ≤ r) {σ : Fin r → Fin r}
    (hbij : Function.Bijective σ)
    (hcycle : ∀ j : Fin r, ∃ k : ℕ, σ^[k] ⟨0, by omega⟩ = j)
    (hadj : ∀ i : Fin r, ∀ h : i.val + 1 < r,
      Int.natAbs (((σ ⟨i.val + 1, h⟩).val : ℤ) - ((σ i).val : ℤ)) = 1) :
    r = 2 ∧ σ ⟨0, by omega⟩ = ⟨1, by omega⟩ ∧ σ ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
  let s : ℕ → ℕ := fun n ↦ if h : n < r then (σ ⟨n, h⟩).val else 0
  have hs_lt : ∀ {n : ℕ}, n < r → s n < r := fun hn ↦ by simp [s, hn, (σ _).isLt]
  have hs_inj : ∀ {a b : ℕ}, a < r → b < r → s a = s b → a = b := fun ha hb hab ↦ by
    simp only [s, ha, hb, ↓reduceDIte] at hab
    exact congrArg Fin.val (hbij.injective (Fin.ext hab))
  have hadj_nat : ∀ {n : ℕ}, n + 1 < r →
      s (n + 1) = s n + 1 ∨ s n = s (n + 1) + 1 := fun {n} hn ↦ by
    have h := hadj ⟨n, by omega⟩ hn
    simp only [s, hn, show n < r by omega, ↓reduceDIte] at h ⊢
    omega
  have hwalk_up : ∀ d a v : ℕ, a + d < r → s a < v → v < s (a + d) →
      ∃ c : ℕ, a < c ∧ c < a + d ∧ s c = v := fun d ↦ by
    induction d with
    | zero => intro a v _ h1 h2; rw [add_zero] at h2; omega
    | succ d ih =>
      intro a v had hva hvb
      have hrec : s (a + 1) < v → ∃ c : ℕ, a < c ∧ c < a + (d + 1) ∧ s c = v := fun h1 ↦ by
        obtain ⟨c, hc1, hc2, hcv⟩ :=
          ih (a + 1) v (by omega) h1 (by rw [show a + 1 + d = a + (d + 1) by omega]; exact hvb)
        exact ⟨c, by omega, by omega, hcv⟩
      rcases hadj_nat (by omega : a + 1 < r) with hstep | hstep
      · by_cases hveq : v = s (a + 1)
        · by_cases hd0 : d = 0
          · subst hd0; rw [show a + (0 + 1) = a + 1 by omega] at hvb; omega
          · exact ⟨a + 1, by omega, by omega, hveq.symm⟩
        · exact hrec (by omega)
      · exact hrec (by omega)
  have hwalk_dn : ∀ d a v : ℕ, a + d < r → s (a + d) < v → v < s a →
      ∃ c : ℕ, a < c ∧ c < a + d ∧ s c = v := fun d ↦ by
    induction d with
    | zero => intro a v _ h1 h2; rw [add_zero] at h1; omega
    | succ d ih =>
      intro a v had hvb hva
      have hrec : v < s (a + 1) → ∃ c : ℕ, a < c ∧ c < a + (d + 1) ∧ s c = v := fun h1 ↦ by
        obtain ⟨c, hc1, hc2, hcv⟩ :=
          ih (a + 1) v (by omega) (by rw [show a + 1 + d = a + (d + 1) by omega]; exact hvb) h1
        exact ⟨c, by omega, by omega, hcv⟩
      rcases hadj_nat (by omega : a + 1 < r) with hstep | hstep
      · exact hrec (by omega)
      · by_cases hveq : v = s (a + 1)
        · by_cases hd0 : d = 0
          · subst hd0; rw [show a + (0 + 1) = a + 1 by omega] at hvb; omega
          · exact ⟨a + 1, by omega, by omega, hveq.symm⟩
        · exact hrec (by omega)
  have hs0_end : s 0 = 0 ∨ s 0 = r - 1 := by
    by_contra hmid
    have hs0_lt : s 0 < r - 1 := by have := hs_lt (by omega : 0 < r); omega
    obtain ⟨a, ha⟩ := hbij.surjective ⟨0, by omega⟩
    obtain ⟨b, hb⟩ := hbij.surjective ⟨r - 1, by omega⟩
    have hsa : s a.val = 0 := by simp [s, a.isLt, ha]
    have hsb : s b.val = r - 1 := by simp [s, b.isLt, hb]
    have ha0 : 0 < a.val := Nat.pos_of_ne_zero fun h ↦ by have : s 0 = 0 := h ▸ hsa; omega
    have hb0 : 0 < b.val := Nat.pos_of_ne_zero fun h ↦ by have : s 0 = r - 1 := h ▸ hsb; omega
    rcases lt_trichotomy a.val b.val with hab | heq | hba
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab.le
      obtain ⟨c, _, _, hcs⟩ := hwalk_up d a.val (s 0) (by rw [← hd]; exact b.isLt)
        (by rw [hsa]; omega) (by rw [← hd, hsb]; exact hs0_lt)
      have := hs_inj (by omega) (by omega) hcs; omega
    · have : s a.val = s b.val := by rw [heq]
      omega
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hba.le
      obtain ⟨c, _, _, hcs⟩ := hwalk_dn d b.val (s 0) (by rw [← hd]; exact a.isLt)
        (by rw [← hd, hsa]; omega) (by rw [hsb]; exact hs0_lt)
      have := hs_inj (by omega) (by omega) hcs; omega
  rcases hs0_end with h0 | htop
  · exfalso
    have hidx : ∀ n < r, s n = n := fun n ↦ by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hn
        rcases n with _ | m
        · exact h0
        · have hm := ih m (by omega) (by omega)
          rcases hadj_nat hn with hup | hdn
          · omega
          · rcases m with _ | k
            · omega
            · have hk := ih k (by omega) (by omega)
              have := hs_inj hn (by omega) (by omega : s (k + 1 + 1) = s k); omega
    have hfix : ∀ k : ℕ, σ^[k] ⟨0, by omega⟩ = ⟨0, by omega⟩ := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [iterate_succ_apply', ih]
        have hs0' := hidx 0 (by omega)
        simp only [s, show (0 : ℕ) < r by omega, ↓reduceDIte] at hs0'
        exact Fin.ext hs0'
    obtain ⟨k, hk⟩ := hcycle ⟨1, by omega⟩
    rw [hfix k] at hk
    have := congrArg Fin.val hk; dsimp at this; omega
  · have hrev : ∀ n < r, s n = r - 1 - n := fun n ↦ by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hn
        rcases n with _ | m
        · exact htop
        · have hm := ih m (by omega) (by omega)
          rcases hadj_nat hn with hup | hdn
          · rcases m with _ | k
            · have := hs_lt hn; omega
            · have hk := ih k (by omega) (by omega)
              have := hs_inj hn (by omega) (by omega : s (k + 1 + 1) = s k); omega
          · omega
    have h2 : ∀ k : ℕ, σ^[k] ⟨0, by omega⟩ = ⟨0, by omega⟩ ∨
        σ^[k] ⟨0, by omega⟩ = ⟨r - 1, by omega⟩ := fun k ↦ by
      induction k with
      | zero => exact Or.inl rfl
      | succ k ih =>
        rw [iterate_succ_apply']
        rcases ih with hk | hk <;> rw [hk]
        · have hs0' := hrev 0 (by omega)
          simp only [s, show (0 : ℕ) < r by omega, ↓reduceDIte] at hs0'
          exact Or.inr (Fin.ext (by simpa using hs0'))
        · have hslast := hrev (r - 1) (by omega)
          simp only [s, show r - 1 < r by omega, ↓reduceDIte] at hslast
          exact Or.inl (Fin.ext (by simpa [Nat.sub_self] using hslast))
    rcases le_or_gt r 2 with hr2 | hr2
    · have heq2 : r = 2 := by omega
      subst heq2
      refine ⟨rfl, Fin.ext ?_, Fin.ext ?_⟩
      · have hs0' := hrev 0 (by omega)
        simp only [s, show (0 : ℕ) < 2 by omega, ↓reduceDIte] at hs0'; exact hs0'
      · have hs1' := hrev 1 (by omega)
        simp only [s, show (1 : ℕ) < 2 by omega, ↓reduceDIte] at hs1'; exact hs1'
    · exfalso
      obtain ⟨k, hk⟩ := hcycle ⟨1, by omega⟩
      rcases h2 k with hk' | hk' <;> rw [hk'] at hk <;>
        have hval := congrArg Fin.val hk <;> dsimp at hval <;> omega

private lemma ordConnected_union_of_inter_nonempty {A B : Set ℝ}
    (hA : A.OrdConnected) (hB : B.OrdConnected) (hAB : (A ∩ B).Nonempty) :
    (A ∪ B).OrdConnected := by
  obtain ⟨w, hwA, hwB⟩ := hAB
  refine Set.ordConnected_iff.mpr fun x hx y hy hxy z hz ↦ ?_
  rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
  · exact Or.inl (hA.out hxA hyA hz)
  · rcases le_total z w with hzw | hwz
    · exact Or.inl (hA.out hxA hwA ⟨hz.1, hzw⟩)
    · exact Or.inr (hB.out hwB hyB ⟨hwz, hz.2⟩)
  · rcases le_total z w with hzw | hwz
    · exact Or.inr (hB.out hxB hwB ⟨hz.1, hzw⟩)
    · exact Or.inl (hA.out hwA hyA ⟨hwz, hz.2⟩)
  · exact Or.inr (hB.out hxB hyB hz)

private lemma ordConnected_iUnion_iterate_of_inter_nonempty {I : Set ℝ} (hI : I.OrdConnected)
    {g : ↥I → ↥I} (hg : Continuous g) {J : Set ↥I} (hJ_ord : (Subtype.val '' J).OrdConnected)
    (hne : (g '' J ∩ J).Nonempty) :
    (Subtype.val '' ⋃ k : ℕ, g^[k] '' J).OrdConnected := by
  have hiter_ord : ∀ n : ℕ, (Subtype.val '' (g^[n] '' J)).OrdConnected := fun n ↦ by
    induction n with
    | zero => simpa using hJ_ord
    | succ n ih =>
      rw [iterate_succ', Set.image_comp]
      exact ordConnected_coe_image hI hg ih
  have hprefix_ord : ∀ N : ℕ, (Subtype.val '' ⋃ k ≤ N, g^[k] '' J).OrdConnected := fun N ↦ by
    induction N with
    | zero =>
      have heq : (⋃ k ≤ 0, g^[k] '' J) = J := by ext z; simp
      simpa [heq] using hJ_ord
    | succ N ih =>
      have hunion : (⋃ k ≤ N + 1, g^[k] '' J) =
          (⋃ k ≤ N, g^[k] '' J) ∪ g^[N + 1] '' J := by
        ext z
        simp only [mem_iUnion, mem_union, Nat.le_succ_iff]
        exact ⟨fun ⟨i, hi, h⟩ ↦ hi.elim (fun hle ↦ Or.inl ⟨i, hle, h⟩)
            (fun heq ↦ Or.inr (by subst heq; exact h)),
          fun h ↦ h.elim (fun ⟨i, hle, h⟩ ↦ ⟨i, Or.inl hle, h⟩) (fun h ↦ ⟨N + 1, Or.inr rfl, h⟩)⟩
      rw [hunion, Set.image_union]
      refine ordConnected_union_of_inter_nonempty ih (hiter_ord (N + 1)) ?_
      obtain ⟨w, ⟨u, huJ, hgu⟩, hwJ⟩ := hne
      refine ⟨(g^[N] w : ℝ), ⟨g^[N] w, ?_, rfl⟩, ⟨g^[N] w, ?_, rfl⟩⟩
      · exact mem_iUnion₂.mpr ⟨N, le_rfl, ⟨w, hwJ, rfl⟩⟩
      · refine ⟨u, huJ, ?_⟩
        rw [iterate_succ_apply, hgu]
  refine Set.ordConnected_iff.mpr fun x hx y hy hxy z hz ↦ ?_
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨k₁, hx₁⟩ := mem_iUnion.mp hx'
  obtain ⟨y', hy', rfl⟩ := hy
  obtain ⟨k₂, hy₂⟩ := mem_iUnion.mp hy'
  let N : ℕ := max k₁ k₂
  have hxN : (x' : ℝ) ∈ Subtype.val '' ⋃ k ≤ N, g^[k] '' J :=
    ⟨x', mem_iUnion₂.mpr ⟨k₁, le_max_left _ _, hx₁⟩, rfl⟩
  have hyN : (y' : ℝ) ∈ Subtype.val '' ⋃ k ≤ N, g^[k] '' J :=
    ⟨y', mem_iUnion₂.mpr ⟨k₂, le_max_right _ _, hy₂⟩, rfl⟩
  obtain ⟨w, hwN, hw_eq⟩ := (hprefix_ord N).out hxN hyN hz
  obtain ⟨k, _, hwk⟩ := mem_iUnion₂.mp hwN
  exact ⟨w, mem_iUnion.mpr ⟨k, hwk⟩, hw_eq⟩

private lemma exists_two_side_components_of_finite_compl
    {I : Set ℝ} (hI : I.OrdConnected) (hI_nt : I.Nontrivial) {f : ↥I → ↥I}
    (hf : Continuous f) (htrans : IsTopologicallyTransitive f)
    {J U : Set ↥I} (hJ_open : IsOpen J) (hJ_ne : J.Nonempty)
    (hJ_ord : (Subtype.val '' J).OrdConnected) (hJU : J ⊆ U)
    (hU_dense : Dense U) (hU_fin : Uᶜ.Finite) (hfU : f '' U ⊆ U)
    {p : ↥I} (hp_notU : p ∉ U)
    (hp_left : ∃ u : ↥I, (u : ℝ) < (p : ℝ)) (hp_right : ∃ v : ↥I, (p : ℝ) < (v : ℝ)) :
    ∃ (C0 C1 : Set ↥I),
      (C0 ∪ C1 = U) ∧
      (∀ x ∈ C0, (x : ℝ) < (p : ℝ)) ∧ (∀ x ∈ C1, (p : ℝ) < (x : ℝ)) ∧
      (Subtype.val '' C0).OrdConnected ∧ (Subtype.val '' C1).OrdConnected ∧
      (f '' C0 ⊆ C1) ∧ (f '' C1 ⊆ C0) := by
  classical
  have : PerfectSpace ↥I := perfectSpace_of_ordConnected_nontrivial hI hI_nt
  let S : Finset ↥I := hU_fin.toFinset
  let k : ℕ := S.card
  have hk_pos : 0 < k := Finset.card_pos.mpr ⟨p, hU_fin.mem_toFinset.mpr hp_notU⟩
  let s : Fin k ↪o ↥I := S.orderEmbOfFin rfl
  have hs_range : Set.range s = Uᶜ := by
    rw [Finset.range_orderEmbOfFin, Set.Finite.coe_toFinset]
  have hs_mem_compl : ∀ i : Fin k, s i ∉ U := fun i ↦
    show s i ∈ Uᶜ from hs_range ▸ Set.mem_range_self i
  let D : Fin (k + 1) → Set ↥I := fun i ↦
    {x : ↥I | (∀ h : 0 < i.val, s ⟨i.val - 1, by omega⟩ < x) ∧
              (∀ h : i.val < k, x < s ⟨i.val, h⟩)}
  have hD_open : ∀ i : Fin (k + 1), IsOpen (D i) := fun i ↦ by
    have h1 : IsOpen {x : ↥I | ∀ h : 0 < i.val, s ⟨i.val - 1, by omega⟩ < x} := by
      by_cases hi : 0 < i.val
      · simp only [hi, forall_true_left]; exact isOpen_Ioi
      · simp only [hi, IsEmpty.forall_iff]; exact isOpen_univ
    have h2 : IsOpen {x : ↥I | ∀ h : i.val < k, x < s ⟨i.val, h⟩} := by
      by_cases hi : i.val < k
      · simp only [hi, forall_true_left]; exact isOpen_Iio
      · simp only [hi, IsEmpty.forall_iff]; exact isOpen_univ
    exact h1.inter h2
  have hD_ord : ∀ i : Fin (k + 1), (Subtype.val '' D i).OrdConnected := fun i ↦ by
    refine Set.ordConnected_iff.mpr fun _ hx _ hy _ _ hz ↦ ?_
    obtain ⟨x, hxD, rfl⟩ := hx
    obtain ⟨y, hyD, rfl⟩ := hy
    refine ⟨⟨_, hI.out x.property y.property hz⟩, ⟨fun hi ↦ lt_of_lt_of_le (hxD.1 hi) hz.1,
      fun hi ↦ lt_of_le_of_lt hz.2 (hyD.2 hi)⟩, rfl⟩
  have hD_disj : Pairwise (fun i j : Fin (k + 1) ↦ Disjoint (D i) (D j)) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    have hi : i.val < k := by omega
    have hj : 0 < j.val := by omega
    have hle : (⟨i.val, hi⟩ : Fin k) ≤ ⟨j.val - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
    exact not_lt_of_ge (s.monotone hle) ((hxj.1 hj).trans (hxi.2 hi))
  have hD_union : (⋃ i : Fin (k + 1), D i) = U := by
    refine Subset.antisymm (iUnion_subset fun i x hx ↦ ?_) fun x hxU ↦ ?_
    · by_contra hx_notU
      obtain ⟨m, rfl⟩ := (hs_range.symm ▸ hx_notU : x ∈ Set.range s)
      rcases lt_or_ge m.val i.val with hmi | him
      · have hi0 : 0 < i.val := by omega
        exact not_lt_of_ge
          (s.monotone (Fin.mk_le_mk.mpr (by omega) : m ≤ ⟨i.val - 1, by omega⟩)) (hx.1 hi0)
      · have hik : i.val < k := by omega
        exact not_lt_of_ge
          (s.monotone (Fin.mk_le_mk.mpr (by omega) : ⟨i.val, hik⟩ ≤ m)) (hx.2 hik)
    · have hx_not_rng : x ∉ Set.range s := by rw [hs_range]; exact fun h ↦ h hxU
      let P : ℕ → Prop := fun m ↦ m = k ∨ ∃ hm : m < k, x < s ⟨m, hm⟩
      have hexP : ∃ m : ℕ, P m := ⟨k, Or.inl rfl⟩
      let i0 : ℕ := Nat.find hexP
      have hi0_le : i0 ≤ k := Nat.find_min' hexP (Or.inl rfl)
      refine mem_iUnion.mpr ⟨⟨i0, Nat.lt_succ_of_le hi0_le⟩, fun hi0_pos ↦ ?_, fun hi0_lt ↦ ?_⟩
      · have hnot : ¬ P (i0 - 1) := Nat.find_min hexP (Nat.sub_lt hi0_pos zero_lt_one)
        have hlt_k : i0 - 1 < k := by omega
        have hnot_lt : ¬ x < s ⟨i0 - 1, hlt_k⟩ := fun h ↦ hnot (Or.inr ⟨hlt_k, h⟩)
        have hne : x ≠ s ⟨i0 - 1, hlt_k⟩ := fun h ↦ hx_not_rng ⟨⟨i0 - 1, hlt_k⟩, h.symm⟩
        exact lt_of_le_of_ne (le_of_not_gt hnot_lt) hne.symm
      · rcases Nat.find_spec hexP with heq | ⟨_, hlt⟩
        · exact absurd heq hi0_lt.ne
        · exact hlt
  have hD_mid_ne : ∀ i : Fin (k + 1), 0 < i.val → i.val < k → (D i).Nonempty := fun i hi0 hik ↦ by
    let u := s ⟨i.val - 1, by omega⟩
    let v := s ⟨i.val, hik⟩
    have huv : (u : ℝ) < (v : ℝ) := s.strictMono (Fin.mk_lt_mk.mpr (by omega))
    let mr : ℝ := ((u : ℝ) + (v : ℝ)) / 2
    exact ⟨⟨mr, hI.out u.property v.property ⟨by dsimp [mr]; linarith, by dsimp [mr]; linarith⟩⟩,
      fun _ ↦ show (u : ℝ) < mr by dsimp [mr]; linarith,
      fun _ ↦ show mr < (v : ℝ) by dsimp [mr]; linarith⟩
  let idx : Finset (Fin (k + 1)) := Finset.univ.filter (fun i ↦ (D i).Nonempty)
  let r : ℕ := idx.card
  let e : Fin r ↪o Fin (k + 1) := idx.orderEmbOfFin rfl
  let C : Fin r → Set ↥I := fun j ↦ D (e j)
  have hC_ne : ∀ j : Fin r, (C j).Nonempty := fun j ↦
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem idx rfl j)).2
  have hC_open : ∀ j : Fin r, IsOpen (C j) := fun j ↦ hD_open (e j)
  have hC_ord : ∀ j : Fin r, (Subtype.val '' C j).OrdConnected := fun j ↦ hD_ord (e j)
  have hC_disj : Pairwise (fun j₁ j₂ : Fin r ↦ Disjoint (C j₁) (C j₂)) := fun j₁ j₂ hj ↦
    hD_disj (e.injective.ne hj)
  have hC_union : (⋃ j : Fin r, C j) = U := by
    rw [← hD_union]
    refine Subset.antisymm (iUnion_subset fun j ↦ subset_iUnion D (e j)) (iUnion_subset fun i ↦ ?_)
    by_cases hne : (D i).Nonempty
    · have hi_rng : i ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      obtain ⟨j, hj⟩ := hi_rng
      exact hj ▸ subset_iUnion C j
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact empty_subset _
  obtain ⟨m₀, hm₀⟩ := (hs_range.symm ▸ hp_notU : p ∈ Set.range s)
  obtain ⟨u₀, hu₀⟩ := hp_left
  obtain ⟨xL, hxL_lt, hxL_U⟩ :=
    hU_dense.inter_open_nonempty _ (isOpen_Iio.preimage continuous_subtypeVal) ⟨u₀, hu₀⟩
  obtain ⟨iL, hxL_D⟩ := mem_iUnion.mp (hD_union.symm ▸ hxL_U)
  have hiL_mem : iL ∈ idx := Finset.mem_filter.mpr ⟨Finset.mem_univ iL, ⟨xL, hxL_D⟩⟩
  have hiL_le : iL.val ≤ m₀.val := by
    by_contra! hm₀_lt
    have hiL0 : 0 < iL.val := by omega
    have hle_m0 : m₀ ≤ ⟨iL.val - 1, by omega⟩ := Fin.le_def.mpr (by dsimp; omega)
    exact not_lt_of_gt hxL_lt ((hm₀ ▸ s.monotone hle_m0).trans_lt (hxL_D.1 hiL0))
  obtain ⟨v₀, hv₀⟩ := hp_right
  obtain ⟨xR, hxR_gt, hxR_U⟩ :=
    hU_dense.inter_open_nonempty _ (isOpen_Ioi.preimage continuous_subtypeVal) ⟨v₀, hv₀⟩
  obtain ⟨iR, hxR_D⟩ := mem_iUnion.mp (hD_union.symm ▸ hxR_U)
  have hiR_mem : iR ∈ idx := Finset.mem_filter.mpr ⟨Finset.mem_univ iR, ⟨xR, hxR_D⟩⟩
  have hiR_ge : m₀.val + 1 ≤ iR.val := by
    by_contra! hiR_le
    have hiRk : iR.val < k := by omega
    have hm0_le : (⟨iR.val, hiRk⟩ : Fin k) ≤ m₀ := Fin.le_def.mpr (by dsimp; omega)
    exact not_lt_of_gt hxR_gt ((hxR_D.2 hiRk).trans_le (hm₀ ▸ s.monotone hm0_le))
  have hr2 : 2 ≤ r := by
    have hne : iL ≠ iR := fun h ↦ by have := congrArg Fin.val h; omega
    have hsub : ({iL, iR} : Finset (Fin (k + 1))) ⊆ idx :=
      Finset.insert_subset_iff.mpr ⟨hiL_mem, Finset.singleton_subset_iff.mpr hiR_mem⟩
    exact (Finset.card_pair hne) ▸ Finset.card_le_card hsub
  have he_step : ∀ j : Fin r, ∀ h : j.val + 1 < r, (e ⟨j.val + 1, h⟩).val = (e j).val + 1 := by
    intro j hj
    have hlt : (e j).val < (e ⟨j.val + 1, hj⟩).val :=
      e.strictMono (Fin.mk_lt_mk.mpr (by omega))
    by_contra hne
    have hmid_lt : (e j).val + 1 < (e ⟨j.val + 1, hj⟩).val := by omega
    have hle_k : (e ⟨j.val + 1, hj⟩).val ≤ k := Nat.le_of_lt_succ (e ⟨j.val + 1, hj⟩).isLt
    let t : Fin (k + 1) := ⟨(e j).val + 1, by omega⟩
    have ht_rng : t ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ t, hD_mid_ne t (by simp [t]) (by simp [t]; omega)⟩
    obtain ⟨q, hq⟩ := ht_rng
    have h1 : j.val < q.val := e.strictMono.lt_iff_lt.mp
      (show (e j).val < (e q).val by rw [hq]; dsimp [t]; omega)
    have h2 : q.val < j.val + 1 := e.strictMono.lt_iff_lt.mp
      (show (e q).val < (e ⟨j.val + 1, hj⟩).val by rw [hq]; dsimp [t]; exact hmid_lt)
    omega
  have hcomp_of_ord : ∀ K : Set ↥I, K.Nonempty → (Subtype.val '' K).OrdConnected → K ⊆ U →
      ∃ q : Fin r, K ⊆ C q := by
    intro K ⟨w₀, hw₀⟩ hK_ord hKU
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hC_union.symm ▸ hKU hw₀)
    refine ⟨q, fun z hzK ↦ ?_⟩
    obtain ⟨q', hq'⟩ := mem_iUnion.mp (hC_union.symm ▸ hKU hzK)
    rcases eq_or_ne q' q with rfl | hne
    · exact hq'
    · exfalso
      have hcontra : ∀ (a b : ↥I) (p₁ p₂ : Fin r), a ∈ K → b ∈ K → a ∈ C p₁ → b ∈ C p₂ →
          p₁ < p₂ → False := fun a b p₁ p₂ haK hbK haC hbC hlt ↦ by
        have he_lt : (e p₁).val < (e p₂).val := e.strictMono hlt
        have hm_lt : (e p₁).val < k := by omega
        have hm_pos : 0 < (e p₂).val := by omega
        have hle : (⟨(e p₁).val, hm_lt⟩ : Fin k) ≤ ⟨(e p₂).val - 1, by omega⟩ :=
          Fin.mk_le_mk.mpr (by omega)
        obtain ⟨c', hc'K, hc'eq⟩ := hK_ord.out ⟨_, haK, rfl⟩ ⟨_, hbK, rfl⟩
          ⟨(haC.2 hm_lt).le, ((s.monotone hle).trans_lt (hbC.1 hm_pos)).le⟩
        exact hs_mem_compl ⟨(e p₁).val, hm_lt⟩ (hKU ((Subtype.ext hc'eq) ▸ hc'K))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hcontra z w₀ q' q hzK hw₀ hq' hq hlt
      · exact hcontra w₀ z q q' hw₀ hzK hq hq' hgt
  obtain ⟨q₀, hJq₀⟩ := hcomp_of_ord J hJ_ne hJ_ord hJU
  choose σ hσ_sub using fun q : Fin r ↦ hcomp_of_ord (f '' C q) ((hC_ne q).image f)
    (ordConnected_coe_image hI hf (hC_ord q))
    ((Set.image_mono (hC_union ▸ subset_iUnion C q)).trans hfU)
  have hσ_iter : ∀ n : ℕ, ∀ q : Fin r, f^[n] '' C q ⊆ C (σ^[n] q) := fun n ↦ by
    induction n with
    | zero => intro q; simp
    | succ n ih =>
      intro q
      rw [iterate_succ', Set.image_comp, iterate_succ_apply']
      exact (Set.image_mono (ih q)).trans (hσ_sub (σ^[n] q))
  have hpos_trans := isTopologicallyTransitive_iff_exists_pos_of_noIsolatedPoints.mp htrans
  have hreach : ∀ q : Fin r, ∃ n : ℕ, σ^[n] q₀ = q := fun q ↦ by
    obtain ⟨n, _, _, ⟨y, hyJ, rfl⟩, hyCq⟩ := hpos_trans J (C q) hJ_open hJ_ne (hC_open q) (hC_ne q)
    refine ⟨n, ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (hC_disj hne) (hσ_iter n q₀ ⟨y, hJq₀ hyJ, rfl⟩) hyCq
  obtain ⟨n₀, hn₀_pos, _, ⟨y₀, hy₀J, rfl⟩, hy₀_hit⟩ :=
    hpos_trans J J hJ_open hJ_ne hJ_open hJ_ne
  have hret : σ^[n₀] q₀ = q₀ := by
    by_contra hne
    exact Set.disjoint_left.mp (hC_disj hne)
      (hσ_iter n₀ q₀ ⟨y₀, hJq₀ hy₀J, rfl⟩) (hJq₀ hy₀_hit)
  have hsurj : Function.Surjective σ := fun q ↦ by
    obtain ⟨n, rfl⟩ := hreach q
    rcases n with _ | m
    · refine ⟨σ^[n₀ - 1] q₀, ?_⟩
      rw [← iterate_succ_apply' σ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn₀_pos, hret,
        iterate_zero_apply]
    · exact ⟨σ^[m] q₀, (iterate_succ_apply' σ m q₀).symm⟩
  have hbij : Function.Bijective σ := ⟨(Finite.injective_iff_surjective).mpr hsurj, hsurj⟩
  have hcycle : ∀ q : Fin r, ∃ n : ℕ, σ^[n] ⟨0, by omega⟩ = q := fun q ↦ by
    obtain ⟨a, ha⟩ := hreach ⟨0, by omega⟩
    obtain ⟨b, hb⟩ := hreach q
    have hpow_ret : ∀ t : ℕ, σ^[t * n₀] q₀ = q₀ := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih => rw [Nat.succ_mul, iterate_add_apply, hret, ih]
    have ha_le : a ≤ b + a * n₀ := by nlinarith
    refine ⟨b + a * n₀ - a, ?_⟩
    rw [← ha, ← iterate_add_apply, Nat.sub_add_cancel ha_le, iterate_add_apply, hpow_ret a, hb]
  have hdisj_cl : ∀ p₁ p₂ : Fin r, p₁.val + 1 < p₂.val →
      Disjoint (closure (C p₁)) (closure (C p₂)) := fun p₁ p₂ hp12 ↦ by
    have he_lt : (e p₁).val + 1 < (e p₂).val := by
      have h1 : (e p₁).val < (e ⟨p₁.val + 1, by omega⟩).val :=
        e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have h2 : (e ⟨p₁.val + 1, by omega⟩).val < (e p₂).val :=
        e.strictMono (Fin.mk_lt_mk.mpr hp12)
      omega
    have hm1 : (e p₁).val < k := by omega
    have hm2 : (e p₂).val - 1 < k := by omega
    have hs_lt : s ⟨(e p₁).val, hm1⟩ < s ⟨(e p₂).val - 1, hm2⟩ :=
      s.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hcl1 : closure (C p₁) ⊆ Iic (s ⟨(e p₁).val, hm1⟩) :=
      closure_minimal (fun (x : ↥I) (hx : x ∈ C p₁) ↦ (hx.2 hm1).le) isClosed_Iic
    have hcl2 : closure (C p₂) ⊆ Ici (s ⟨(e p₂).val - 1, hm2⟩) :=
      closure_minimal (fun (x : ↥I) (hx : x ∈ C p₂) ↦ (hx.1 (by omega)).le) isClosed_Ici
    exact Set.disjoint_left.mpr fun z hz1 hz2 ↦
      not_lt_of_ge ((hcl2 hz2).trans (hcl1 hz1)) hs_lt
  have hadj : ∀ j : Fin r, ∀ h : j.val + 1 < r,
      Int.natAbs (((σ ⟨j.val + 1, h⟩).val : ℤ) - ((σ j).val : ℤ)) = 1 := by
    intro j hj
    have he_succ : (e ⟨j.val + 1, hj⟩).val = (e j).val + 1 := he_step j hj
    have hm : (e j).val < k := by omega
    let c : ↥I := s ⟨(e j).val, hm⟩
    have hc_cl1 : c ∈ closure (C j) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨w, hw⟩ := hC_ne j
      have hwc : (w : ℝ) < (c : ℝ) := hw.2 hm
      obtain ⟨z, ⟨_, hgt⟩, hzc_dist⟩ :=
        exists_between_dist_lt hI (fun h ↦ hwc.ne' (congrArg Subtype.val h)) hε
      obtain ⟨hwz, hzc⟩ := hgt hwc
      exact ⟨z, ⟨fun he0 ↦ (hw.1 he0).trans hwz, fun _ ↦ hzc⟩, dist_comm z c ▸ hzc_dist⟩
    have hc_cl2 : c ∈ closure (C ⟨j.val + 1, hj⟩) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨w, hw⟩ := hC_ne ⟨j.val + 1, hj⟩
      have he_pos : 0 < (e ⟨j.val + 1, hj⟩).val := by omega
      have hidx_eq : (⟨(e ⟨j.val + 1, hj⟩).val - 1, by omega⟩ : Fin k) = ⟨(e j).val, hm⟩ :=
        Fin.ext (by dsimp; omega)
      have hcw' : s ⟨(e j).val, hm⟩ < w := hidx_eq ▸ hw.1 he_pos
      have hcw : (c : ℝ) < (w : ℝ) := hcw'
      obtain ⟨z, ⟨hlt, _⟩, hzc_dist⟩ :=
        exists_between_dist_lt hI (fun h ↦ hcw.ne (congrArg Subtype.val h)) hε
      obtain ⟨hcz, hzw⟩ := hlt hcw
      refine ⟨z, ⟨fun _ ↦ ?_, fun hk' ↦ hzw.trans (hw.2 hk')⟩, dist_comm z c ▸ hzc_dist⟩
      rw [hidx_eq]; exact hcz
    have hfc1 : f c ∈ closure (C (σ j)) :=
      closure_mono (hσ_sub j) (image_closure_subset_closure_image hf ⟨c, hc_cl1, rfl⟩)
    have hfc2 : f c ∈ closure (C (σ ⟨j.val + 1, hj⟩)) :=
      closure_mono (hσ_sub ⟨j.val + 1, hj⟩)
        (image_closure_subset_closure_image hf ⟨c, hc_cl2, rfl⟩)
    have hne : σ ⟨j.val + 1, hj⟩ ≠ σ j := hbij.injective.ne fun h ↦ by
      have h1 := congrArg Fin.val h; dsimp at h1; omega
    by_contra hnot
    have hgt1 : 1 < Int.natAbs (((σ ⟨j.val + 1, hj⟩).val : ℤ) - ((σ j).val : ℤ)) := by
      have hne0 : (((σ ⟨j.val + 1, hj⟩).val : ℤ) - ((σ j).val : ℤ)) ≠ 0 := fun h ↦
        hne (Fin.ext (by omega))
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Set.disjoint_left.mp (hdisj_cl (σ ⟨j.val + 1, hj⟩) (σ j) (by omega)) hfc2 hfc1
    · exact Set.disjoint_left.mp (hdisj_cl (σ j) (σ ⟨j.val + 1, hj⟩) (by omega)) hfc1 hfc2
  obtain ⟨hr2_eq, hσ0, hσ1⟩ := path_graph_bijection_two_cycle hr2 hbij hcycle hadj
  have hiL_rng : iL ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hiL_mem
  have hiR_rng : iR ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hiR_mem
  obtain ⟨jL, hjL⟩ := hiL_rng
  obtain ⟨jR, hjR⟩ := hiR_rng
  have hjLR : jL < jR := e.strictMono.lt_iff_lt.mp (by
    rw [hjL, hjR]; exact show iL < iR by change iL.val < iR.val; omega)
  let j0 : Fin r := ⟨0, by omega⟩
  let j1 : Fin r := ⟨1, by omega⟩
  have he0_eq : e j0 = iL := (Fin.ext (by dsimp [j0]; omega) : j0 = jL) ▸ hjL
  have he1_eq : e j1 = iR := (Fin.ext (by dsimp [j1]; omega) : j1 = jR) ▸ hjR
  refine ⟨C j0, C j1, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, hC_ord j0, hC_ord j1,
    (show σ j0 = j1 from hσ0) ▸ hσ_sub j0, (show σ j1 = j0 from hσ1) ▸ hσ_sub j1⟩
  · rw [← hC_union]
    refine Subset.antisymm (union_subset (subset_iUnion C j0) (subset_iUnion C j1))
      (iUnion_subset fun j ↦ ?_)
    rcases (by omega : j.val = 0 ∨ j.val = 1) with h0 | h1
    · exact (Fin.ext h0.symm : j0 = j) ▸ subset_union_left
    · exact (Fin.ext h1.symm : j1 = j) ▸ subset_union_right
  · have hlt_k : (e j0).val < k := by rw [he0_eq]; omega
    have hle_m0 : (⟨(e j0).val, hlt_k⟩ : Fin k) ≤ m₀ :=
      Fin.le_def.mpr (by dsimp; rw [he0_eq]; exact hiL_le)
    exact (hx.2 hlt_k).trans_le (hm₀ ▸ s.monotone hle_m0)
  · have hpos : 0 < (e j1).val := by rw [he1_eq]; omega
    have hm0_le : m₀ ≤ (⟨(e j1).val - 1, by omega⟩ : Fin k) :=
      Fin.le_def.mpr (by dsimp; rw [he1_eq]; omega)
    exact (hm₀ ▸ s.monotone hm0_le).trans_lt (hx.1 hpos)

private lemma contradiction_of_invariant_half
    {I H : Set ℝ} (hH_ord : H.OrdConnected) (hH_nt : H.Nontrivial) (hH_sub : H ⊆ I)
    {f : ↥I → ↥I} (hf : Continuous f) (htrans : IsTopologicallyTransitive f)
    {U : Set ↥I} {p : ↥I} (hH_int_open : IsOpen {z : ↥I | (z : ℝ) ∈ H ∧ (z : ℝ) ≠ (p : ℝ)})
    (hf2_maps : ∀ x : ↥I, (x : ℝ) ∈ H → (f^[2] x : ℝ) ∈ H)
    (hf_odd : ∀ x : ↥I, (x : ℝ) ∈ H → ∀ k : ℕ,
      (f^[2 * k + 1] x : ℝ) ∈ H → (f^[2 * k + 1] x : ℝ) = (p : ℝ))
    (hinterior_in_U : ∀ q : ↥H,
      (∃ u : ↥H, (u : ℝ) < (q : ℝ)) → (∃ v : ↥H, (q : ℝ) < (v : ℝ)) →
      (⟨(q : ℝ), hH_sub q.property⟩ : ↥I) ∈ U)
    (hq_ne_p : ∀ q : ↥H,
      (∃ u : ↥H, (u : ℝ) < (q : ℝ)) → (∃ v : ↥H, (q : ℝ) < (v : ℝ)) → (q : ℝ) ≠ (p : ℝ))
    {a₀ a b b₀ : ℝ} (ha₀a : a₀ < a) (hab : a < b) (hbb₀ : b < b₀)
    (hsub₀ : Icc a₀ b₀ ⊆ H)
    (hno : ∀ y : ↥I, (y : ℝ) ∈ Ioo a b → ∀ n ≥ 1, f^[n] y ≠ y)
    (hU_eq : ∀ q ∈ U, ∃ n : ℕ, ∃ y : ↥I, (y : ℝ) ∈ Ioo a b ∧ f^[n] y = q) :
    False := by
  classical
  let ι : ↥H → ↥I := fun x ↦ ⟨(x : ℝ), hH_sub x.property⟩
  have hι_cont : Continuous ι := Continuous.subtype_mk continuous_subtypeVal _
  let g : ↥H → ↥H := fun x ↦ ⟨(f^[2] (ι x) : ℝ), hf2_maps (ι x) x.property⟩
  have hg : Continuous g :=
    Continuous.subtype_mk (continuous_subtypeVal.comp ((hf.iterate 2).comp hι_cont)) _
  have hg_iter : ∀ k : ℕ, ∀ x : ↥H, (g^[k] x : ℝ) = (f^[2 * k] (ι x) : ℝ) := fun k x ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', show (g (g^[k] x) : ℝ) = (f^[2] (ι (g^[k] x)) : ℝ) from rfl,
        (Subtype.ext ih : ι (g^[k] x) = f^[2 * k] (ι x)), ← iterate_add_apply,
        show 2 + 2 * k = 2 * (k + 1) by omega]
  have hg_trans : IsTopologicallyTransitive g := by
    have : PerfectSpace ↥H := perfectSpace_of_ordConnected_nontrivial hH_ord hH_nt
    have hpick : ∀ W : Set ↥H, IsOpen W → W.Nonempty →
        ∃ y ∈ W, ∃ ε > 0, (y : ℝ) ≠ (p : ℝ) ∧ Metric.ball y ε ⊆ W := by
      intro W hW ⟨x, hxW⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW x hxW
      by_cases hxp : (x : ℝ) = (p : ℝ)
      · have hnb : (𝓝[≠] x).NeBot := (perfectSpace_iff_forall_not_isolated.mp inferInstance) x
        obtain ⟨y, hy_ball, hy_ne⟩ := hnb.nonempty_of_mem
          (inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ)) self_mem_nhdsWithin)
        obtain ⟨ε, hε, hball_y⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hy_ball
        exact ⟨y, hball hy_ball, ε, hε, fun hyp ↦ hy_ne (Subtype.ext (hyp.trans hxp.symm)),
          hball_y.trans hball⟩
      · exact ⟨x, hxW, δ, hδ, hxp, hball⟩
    intro W₁ W₂ hW₁ hW₁_ne hW₂ hW₂_ne
    obtain ⟨y₁, _, ε₁, hε₁, hy₁_ne, hball₁⟩ := hpick W₁ hW₁ hW₁_ne
    obtain ⟨y₂, _, ε₂, hε₂, hy₂_ne, hball₂⟩ := hpick W₂ hW₂ hW₂_ne
    let S : Set ↥I := {z : ↥I | (z : ℝ) ∈ H ∧ (z : ℝ) ≠ (p : ℝ)}
    obtain ⟨n, _, ⟨z, hzO₁, rfl⟩, hzO₂⟩ := htrans (Metric.ball (ι y₁) ε₁ ∩ S)
      (Metric.ball (ι y₂) ε₂ ∩ S) (Metric.isOpen_ball.inter hH_int_open)
      ⟨ι y₁, Metric.mem_ball_self hε₁, y₁.property, hy₁_ne⟩
      (Metric.isOpen_ball.inter hH_int_open) ⟨ι y₂, Metric.mem_ball_self hε₂, y₂.property, hy₂_ne⟩
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega] at hzO₂
      let z' : ↥H := ⟨(z : ℝ), hzO₁.2.1⟩
      refine ⟨k, g^[k] z',
        ⟨z', hball₁ (by simpa [Subtype.dist_eq, z', ι] using hzO₁.1), rfl⟩, hball₂ ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, hg_iter k z']
      simpa [Metric.mem_ball, Subtype.dist_eq, z', ι] using hzO₂.1
    · exact absurd (hf_odd z hzO₁.2.1 k hzO₂.2.1) hzO₂.2.2
  obtain ⟨q, hq_left, hq_right, hq_fix⟩ :=
    exists_mem_interior_isFixedPt_of_isTopologicallyTransitive hH_ord hH_nt hg hg_trans
  obtain ⟨n, x₁, hx₁_mem, hx₁_hit⟩ := hU_eq (ι q) (hinterior_in_U q hq_left hq_right)
  have hn0 : n ≠ 0 := fun h0 ↦ by
    subst h0
    simp only [iterate_zero, id_eq] at hx₁_hit
    have hfix2 : f^[2] x₁ = x₁ :=
      Subtype.ext (by rw [hx₁_hit]; exact congrArg (Subtype.val : ↥H → ℝ) hq_fix)
    exact hno x₁ hx₁_mem 2 (by omega) hfix2
  have hx₁H_mem : (x₁ : ℝ) ∈ H := hsub₀ ⟨ha₀a.le.trans hx₁_mem.1.le, hx₁_mem.2.le.trans hbb₀.le⟩
  let x₁H : ↥H := ⟨(x₁ : ℝ), hx₁H_mem⟩
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega] at hx₁_hit hn0
    have hgk_hit : g^[k] x₁H = q := Subtype.ext (by
      rw [hg_iter k x₁H]; exact congrArg Subtype.val hx₁_hit)
    have hsub_ab : Icc a b ⊆ H := fun r hr ↦ hsub₀ ⟨ha₀a.le.trans hr.1, le_trans hr.2 hbb₀.le⟩
    have hno_g : ∀ y : ↥H, (y : ℝ) ∈ Ioo a b → ∀ m ≥ 1, g^[m] y ≠ y := fun y hy m hm hmy ↦
      hno (ι y) hy (2 * m) (by omega) (Subtype.ext (by rw [← hg_iter m y, hmy]))
    have hq_not_Ioo : (q : ℝ) ∉ Ioo a b := fun hq_in ↦ hno_g q hq_in 1 le_rfl hq_fix
    have hside_g : ((∀ y : ↥H, (y : ℝ) ∈ Ioo a b → (y : ℝ) < (q : ℝ)) ∧ ∃ u : ↥H, (u : ℝ) < a) ∨
        ((∀ y : ↥H, (y : ℝ) ∈ Ioo a b → (q : ℝ) < (y : ℝ)) ∧ ∃ v : ↥H, b < (v : ℝ)) := by
      rcases le_or_gt (q : ℝ) a with hqa | haq
      · exact Or.inr ⟨fun y hy ↦ hqa.trans_lt hy.1,
          ⟨b₀, hsub₀ (right_mem_Icc.mpr (ha₀a.trans (hab.trans hbb₀)).le)⟩, hbb₀⟩
      · have hbq : b ≤ (q : ℝ) := by by_contra! hqb; exact hq_not_Ioo ⟨haq, hqb⟩
        exact Or.inl ⟨fun y hy ↦ hy.2.trans_le hbq,
          ⟨a₀, hsub₀ (left_mem_Icc.mpr (ha₀a.trans (hab.trans hbb₀)).le)⟩, ha₀a⟩
    exact case1_contradiction_of_hit_fixedPt hH_ord hH_nt hg hg_trans hq_fix hab hsub_ab hno_g
      hside_g ⟨k, by omega, x₁H, hx₁_mem, hgk_hit⟩
  · have hodd_eq : (f^[2 * k + 1] x₁ : ℝ) = (q : ℝ) := congrArg Subtype.val hx₁_hit
    exact hq_ne_p q hq_left hq_right (hodd_eq ▸ hf_odd x₁ hx₁H_mem k (hodd_eq ▸ q.property))

/-- **Vellekoop--Berglund theorem (periodic-point density)**: every continuous, topologically
transitive self-map $f : I \to I$ on a nondegenerate real interval $I \subseteq \mathbb{R}$ has
dense periodic points in $I$. -/
theorem dense_periodicPts_of_isTopologicallyTransitive_interval
    {I : Set ℝ} (hI : I.OrdConnected) (hI_nt : I.Nontrivial) {f : ↥I → ↥I}
    (hf : Continuous f) (htrans : IsTopologicallyTransitive f) :
    Dense (Function.periodicPts f) := by
  classical
  have : Infinite ↥I := infinite_of_ordConnected_nontrivial hI hI_nt
  have : PerfectSpace ↥I := perfectSpace_of_ordConnected_nontrivial hI hI_nt
  obtain ⟨p, hp_left, hp_right, hp⟩ :=
    exists_mem_interior_isFixedPt_of_isTopologicallyTransitive hI hI_nt hf htrans
  by_contra hnot
  rw [dense_iff_inter_open] at hnot
  push Not at hnot
  obtain ⟨O, hO_open, hO_ne, hO_disj⟩ := hnot
  obtain ⟨a₀, b₀, ha₀b₀, hsub₀, hO₀, _, _⟩ :=
    exists_shrunk_Ioo_subset_open hI hI_nt hO_open hO_ne
  let a : ℝ := (3 * a₀ + b₀) / 4
  let b : ℝ := (a₀ + 3 * b₀) / 4
  have ha₀a : a₀ < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hbb₀ : b < b₀ := by dsimp [b]; linarith
  have ha₀_mem : a₀ ∈ I := hsub₀ (left_mem_Icc.mpr ha₀b₀.le)
  have hb₀_mem : b₀ ∈ I := hsub₀ (right_mem_Icc.mpr ha₀b₀.le)
  have hsub : Icc a b ⊆ I := fun r hr ↦ hsub₀ ⟨ha₀a.le.trans hr.1, le_trans hr.2 hbb₀.le⟩
  have hno : ∀ y : ↥I, (y : ℝ) ∈ Ioo a b → ∀ n ≥ 1, f^[n] y ≠ y := by
    intro y hy n hn hfy
    have hyO : y ∈ O := hO₀ y ⟨ha₀a.trans hy.1, hy.2.trans hbb₀⟩
    have hy_per : y ∈ Function.periodicPts f := ⟨n, hn, hfy⟩
    exact Set.notMem_empty y (hO_disj ▸ ⟨hyO, hy_per⟩)
  have hp_not_Ioo₀ : (p : ℝ) ∉ Ioo a₀ b₀ := fun hp_in ↦
    Set.notMem_empty p (hO_disj ▸ (show p ∈ O ∩ Function.periodicPts f from
      ⟨hO₀ p hp_in, ⟨1, zero_lt_one, hp⟩⟩))
  have hp_side₀ : (p : ℝ) ≤ a₀ ∨ b₀ ≤ (p : ℝ) := by
    by_contra! hboth
    exact hp_not_Ioo₀ ⟨hboth.1, hboth.2⟩
  let J : Set ↥I := {y : ↥I | (y : ℝ) ∈ Ioo a b}
  have hJ_open : IsOpen J := isOpen_Ioo.preimage continuous_subtypeVal
  have hJ_ne : J.Nonempty := ⟨⟨(a + b) / 2, hsub ⟨by linarith, by linarith⟩⟩,
    ⟨by dsimp; linarith, by dsimp; linarith⟩⟩
  have hJ_ord : (Subtype.val '' J).OrdConnected := by
    refine Set.ordConnected_iff.mpr fun _ hx _ hy _ _ hz ↦ ?_
    obtain ⟨x, hxJ, rfl⟩ := hx
    obtain ⟨y, hyJ, rfl⟩ := hy
    exact ⟨⟨_, hI.out x.property y.property hz⟩,
      ⟨lt_of_lt_of_le hxJ.1 hz.1, lt_of_le_of_lt hz.2 hyJ.2⟩, rfl⟩
  by_cases hk : ∃ k ≥ 1, ∃ x₁ : ↥I, (x₁ : ℝ) ∈ Ioo a b ∧ f^[k] x₁ = p
  · have hside : ((∀ y : ↥I, (y : ℝ) ∈ Ioo a b → (y : ℝ) < (p : ℝ)) ∧ ∃ u : ↥I, (u : ℝ) < a) ∨
        ((∀ y : ↥I, (y : ℝ) ∈ Ioo a b → (p : ℝ) < (y : ℝ)) ∧ ∃ v : ↥I, b < (v : ℝ)) := by
      rcases hp_side₀ with hpa | hbp
      · exact Or.inr ⟨fun y hy ↦ hpa.trans_lt (ha₀a.trans hy.1), ⟨⟨b₀, hb₀_mem⟩, hbb₀⟩⟩
      · exact Or.inl ⟨fun y hy ↦ (hy.2.trans hbb₀).trans_le hbp, ⟨⟨a₀, ha₀_mem⟩, ha₀a⟩⟩
    exact case1_contradiction_of_hit_fixedPt hI hI_nt hf htrans hp hab hsub hno hside hk
  · have hpos_trans := isTopologicallyTransitive_iff_exists_pos_of_noIsolatedPoints.mp htrans
    obtain ⟨m, hm1, hm_ne⟩ := hpos_trans J J hJ_open hJ_ne hJ_open hJ_ne
    let B : Set ↥I := ⋃ k : ℕ, (f^[m])^[k] '' J
    have hB_ord : (Subtype.val '' B).OrdConnected :=
      ordConnected_iUnion_iterate_of_inter_nonempty hI (hf.iterate m) hJ_ord hm_ne
    let M : Fin m → Set ↥I := fun j ↦ f^[j.val] '' B
    let U : Set ↥I := ⋃ j : Fin m, M j
    have hM_ord : ∀ j : Fin m, (Subtype.val '' M j).OrdConnected := fun j ↦
      ordConnected_coe_image hI (hf.iterate j.val) hB_ord
    have hU_eq_iter : U = ⋃ n : ℕ, f^[n] '' J := by
      refine Subset.antisymm (iUnion_subset fun j ↦ ?_) (iUnion_subset fun n ↦ ?_)
      · rintro _ ⟨w, hwB, rfl⟩
        obtain ⟨k, hw_k⟩ := mem_iUnion.mp hwB
        obtain ⟨y, hyJ, rfl⟩ := hw_k
        refine mem_iUnion.mpr ⟨j.val + m * k, ⟨y, hyJ, ?_⟩⟩
        rw [← iterate_mul, iterate_add_apply]
      · have hmod : n % m < m := Nat.mod_lt n hm1
        refine (subset_iUnion M ⟨n % m, hmod⟩).trans' ?_
        rintro _ ⟨y, hyJ, rfl⟩
        refine ⟨(f^[m])^[n / m] y, mem_iUnion.mpr ⟨n / m, ⟨y, hyJ, rfl⟩⟩, ?_⟩
        rw [← iterate_mul, ← iterate_add_apply,
          show (⟨n % m, hmod⟩ : Fin m).val + m * (n / m) = n from Nat.mod_add_div n m]
    have hU_dense : Dense U := by
      refine dense_iff_inter_open.mpr fun V hV_open hV_ne ↦ ?_
      obtain ⟨n, _, ⟨y, hyJ, rfl⟩, hyV⟩ := htrans J V hJ_open hJ_ne hV_open hV_ne
      exact ⟨f^[n] y, hyV, hU_eq_iter.symm ▸ mem_iUnion.mpr ⟨n, ⟨y, hyJ, rfl⟩⟩⟩
    have hU_fin : Uᶜ.Finite := finite_compl_of_finite_iUnion_ordConnected_dense hM_ord hU_dense
    have hp_notU : p ∉ U := by
      rw [hU_eq_iter]
      intro hp_mem
      obtain ⟨n, x₁, hx₁J, hx₁_hit⟩ := mem_iUnion.mp hp_mem
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp only [iterate_zero, id_eq] at hx₁_hit
        exact hno x₁ hx₁J 1 le_rfl (by rw [iterate_one, hx₁_hit, hp])
      · exact hk ⟨n, hn_pos, x₁, hx₁J, hx₁_hit⟩
    have hJU : J ⊆ U := by
      rw [hU_eq_iter]
      intro y hy
      exact mem_iUnion.mpr ⟨0, y, hy, rfl⟩
    have hfU : f '' U ⊆ U := by
      rw [hU_eq_iter]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨n, y, hyJ, rfl⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨n + 1, ⟨y, hyJ, iterate_succ_apply' f n y⟩⟩
    obtain ⟨C0, C1, hC_union, hC0_lt, hC1_gt, hC0_ord, hC1_ord, hfC0, hfC1⟩ :=
      exists_two_side_components_of_finite_compl hI hI_nt hf htrans hJ_open hJ_ne hJ_ord hJU
        hU_dense hU_fin hfU hp_notU hp_left hp_right
    have hcl0 : ∀ x : ↥I, (x : ℝ) ≤ (p : ℝ) → x ∈ closure C0 := fun x hx_le ↦
      Metric.mem_closure_iff.mpr fun ε hε ↦ by
        have hne : (Metric.ball x ε ∩ {y : ↥I | (y : ℝ) < (p : ℝ)}).Nonempty := by
          rcases eq_or_lt_of_le hx_le with hxp | hxp
          · obtain ⟨u, hu⟩ := hp_left
            obtain ⟨z, ⟨_, hgt⟩, hzp⟩ :=
              exists_between_dist_lt hI (fun h ↦ hu.ne' (congrArg Subtype.val h)) hε
            exact ⟨z, Subtype.ext hxp ▸ Metric.mem_ball.mpr hzp, (hgt hu).2⟩
          · exact ⟨x, Metric.mem_ball_self hε, hxp⟩
        obtain ⟨y, ⟨hyb, hylt⟩, hyU⟩ := hU_dense.inter_open_nonempty _
          (Metric.isOpen_ball.inter (isOpen_Iio.preimage continuous_subtypeVal)) hne
        exact (hC_union ▸ hyU).elim (fun hy0 ↦ ⟨y, hy0, by rw [dist_comm]; exact hyb⟩)
          fun hy1 ↦ absurd (hC1_gt y hy1) (not_lt_of_gt hylt)
    have hcl1 : ∀ x : ↥I, (p : ℝ) ≤ (x : ℝ) → x ∈ closure C1 := fun x hx_le ↦
      Metric.mem_closure_iff.mpr fun ε hε ↦ by
        have hne : (Metric.ball x ε ∩ {y : ↥I | (p : ℝ) < (y : ℝ)}).Nonempty := by
          rcases eq_or_lt_of_le hx_le with hpx | hpx
          · obtain ⟨v, hv⟩ := hp_right
            obtain ⟨z, ⟨hlt, _⟩, hzp⟩ :=
              exists_between_dist_lt hI (fun h ↦ hv.ne (congrArg Subtype.val h)) hε
            exact ⟨z, Subtype.ext hpx.symm ▸ Metric.mem_ball.mpr hzp, (hlt hv).1⟩
          · exact ⟨x, Metric.mem_ball_self hε, hpx⟩
        obtain ⟨y, ⟨hyb, hygt⟩, hyU⟩ := hU_dense.inter_open_nonempty _
          (Metric.isOpen_ball.inter (isOpen_Ioi.preimage continuous_subtypeVal)) hne
        exact (hC_union ▸ hyU).elim (fun hy0 ↦ absurd (hC0_lt y hy0) (not_lt_of_gt hygt))
          fun hy1 ↦ ⟨y, hy1, by rw [dist_comm]; exact hyb⟩
    have hf_LR : ∀ x : ↥I, (x : ℝ) ≤ (p : ℝ) → (p : ℝ) ≤ (f x : ℝ) := fun x hx ↦
      closure_minimal (fun y hy ↦ (hC1_gt y hy).le) (isClosed_Ici.preimage continuous_subtypeVal)
        (closure_mono hfC0 (image_closure_subset_closure_image hf ⟨x, hcl0 x hx, rfl⟩))
    have hf_RL : ∀ x : ↥I, (p : ℝ) ≤ (x : ℝ) → (f x : ℝ) ≤ (p : ℝ) := fun x hx ↦
      closure_minimal (fun y hy ↦ (hC0_lt y hy).le) (isClosed_Iic.preimage continuous_subtypeVal)
        (closure_mono hfC1 (image_closure_subset_closure_image hf ⟨x, hcl1 x hx, rfl⟩))
    have hU_eq' : ∀ q ∈ U, ∃ n : ℕ, ∃ y : ↥I, (y : ℝ) ∈ Ioo a b ∧ f^[n] y = q :=
      fun q hq ↦ mem_iUnion.mp (hU_eq_iter ▸ hq)
    have hC1_all : ∀ q : ↥I, (p : ℝ) < (q : ℝ) → (∃ v : ↥I, (q : ℝ) < (v : ℝ)) → q ∈ U := by
      rintro q hpq ⟨v, hv⟩
      have hne1 : ({y : ↥I | (p : ℝ) < (y : ℝ) ∧ (y : ℝ) < (q : ℝ)}).Nonempty :=
        ⟨⟨(p + q) / 2, hI.out p.property q.property ⟨by linarith, by linarith⟩⟩,
          by dsimp; linarith, by dsimp; linarith⟩
      obtain ⟨z₁, hz₁_in, hz₁_U⟩ := hU_dense.inter_open_nonempty _
        ((isOpen_Ioi.preimage continuous_subtypeVal).inter
          (isOpen_Iio.preimage continuous_subtypeVal)) hne1
      obtain ⟨z₂, hz₂_in, hz₂_U⟩ := hU_dense.inter_open_nonempty _
        (isOpen_Ioi.preimage continuous_subtypeVal) ⟨v, hv⟩
      rw [← hC_union] at hz₁_U hz₂_U
      have hz₁_C1 : z₁ ∈ C1 :=
        hz₁_U.elim (fun h ↦ absurd (hC0_lt z₁ h) (not_lt_of_gt hz₁_in.1)) id
      have hz₂_C1 : z₂ ∈ C1 :=
        hz₂_U.elim (fun h ↦ absurd (hC0_lt z₂ h) (not_lt_of_gt (hpq.trans hz₂_in))) id
      obtain ⟨w, hwC1, hweq⟩ :=
        hC1_ord.out ⟨z₁, hz₁_C1, rfl⟩ ⟨z₂, hz₂_C1, rfl⟩ ⟨hz₁_in.2.le, hz₂_in.le⟩
      exact hC_union ▸ Or.inr ((Subtype.ext hweq.symm : q = w) ▸ hwC1)
    have hC0_all : ∀ q : ↥I, (q : ℝ) < (p : ℝ) → (∃ u : ↥I, (u : ℝ) < (q : ℝ)) → q ∈ U := by
      rintro q hqp ⟨u, hu⟩
      have hne2 : ({y : ↥I | (q : ℝ) < (y : ℝ) ∧ (y : ℝ) < (p : ℝ)}).Nonempty :=
        ⟨⟨(q + p) / 2, hI.out q.property p.property ⟨by linarith, by linarith⟩⟩,
          by dsimp; linarith, by dsimp; linarith⟩
      obtain ⟨z₁, hz₁_in, hz₁_U⟩ := hU_dense.inter_open_nonempty _
        (isOpen_Iio.preimage continuous_subtypeVal) ⟨u, hu⟩
      obtain ⟨z₂, hz₂_in, hz₂_U⟩ := hU_dense.inter_open_nonempty _
        ((isOpen_Ioi.preimage continuous_subtypeVal).inter
          (isOpen_Iio.preimage continuous_subtypeVal)) hne2
      rw [← hC_union] at hz₁_U hz₂_U
      have hz₁_C0 : z₁ ∈ C0 :=
        hz₁_U.elim id (fun h ↦ absurd (hC1_gt z₁ h) (not_lt_of_gt (hz₁_in.trans hqp)))
      have hz₂_C0 : z₂ ∈ C0 :=
        hz₂_U.elim id (fun h ↦ absurd (hC1_gt z₂ h) (not_lt_of_gt hz₂_in.2))
      obtain ⟨w, hwC0, hweq⟩ :=
        hC0_ord.out ⟨z₁, hz₁_C0, rfl⟩ ⟨z₂, hz₂_C0, rfl⟩ ⟨hz₁_in.le, hz₂_in.1.le⟩
      exact hC_union ▸ Or.inl ((Subtype.ext hweq.symm : q = w) ▸ hwC0)
    rcases hp_side₀ with hpa | hbp
    · let H : Set ℝ := I ∩ Ici (p : ℝ)
      obtain ⟨v, hv⟩ := hp_right
      have hH_nt : H.Nontrivial :=
          ⟨(p : ℝ), ⟨p.property, le_rfl⟩, (v : ℝ), ⟨v.property, hv.le⟩, hv.ne⟩
      have hH_int_open : IsOpen {z : ↥I | (z : ℝ) ∈ H ∧ (z : ℝ) ≠ (p : ℝ)} := by
        have heq : {z : ↥I | (z : ℝ) ∈ H ∧ (z : ℝ) ≠ (p : ℝ)} =
            {z : ↥I | (p : ℝ) < (z : ℝ)} := by
          ext z; simp [H, lt_iff_le_and_ne, ne_comm]
        exact heq ▸ isOpen_Ioi.preimage continuous_subtypeVal
      have hf_odd : ∀ x : ↥I, (x : ℝ) ∈ H → ∀ k : ℕ,
          (f^[2 * k + 1] x : ℝ) ∈ H → (f^[2 * k + 1] x : ℝ) = (p : ℝ) := fun x hx k hfk ↦ by
        have hstep : ∀ t : ℕ, (p : ℝ) ≤ (f^[2 * t] x : ℝ) := fun t ↦ by
          induction t with
          | zero => exact hx.2
          | succ t ih =>
            rw [show 2 * (t + 1) = 2 + 2 * t by omega, iterate_add_apply]
            exact hf_LR _ (hf_RL _ ih)
        rw [show 2 * k + 1 = 1 + 2 * k by omega, iterate_add_apply, iterate_one] at hfk ⊢
        exact le_antisymm (hf_RL _ (hstep k)) hfk.2
      exact contradiction_of_invariant_half (hI.inter ordConnected_Ici) hH_nt (fun _ h ↦ h.1)
        hf htrans hH_int_open (fun x hx ↦ ⟨(f^[2] x).property, hf_LR (f x) (hf_RL x hx.2)⟩) hf_odd
        (fun q ⟨u, hu⟩ ⟨v', hv'⟩ ↦
          hC1_all ⟨(q : ℝ), q.property.1⟩ (u.property.2.trans_lt hu) ⟨⟨v', v'.property.1⟩, hv'⟩)
        (fun q ⟨u, hu⟩ _ ↦ (u.property.2.trans_lt hu).ne') ha₀a hab hbb₀
        (fun r hr ↦ ⟨hsub₀ hr, hpa.trans hr.1⟩) hno hU_eq'
    · let H : Set ℝ := I ∩ Iic (p : ℝ)
      obtain ⟨u, hu⟩ := hp_left
      have hH_nt : H.Nontrivial :=
          ⟨(u : ℝ), ⟨u.property, hu.le⟩, (p : ℝ), ⟨p.property, le_rfl⟩, hu.ne⟩
      have hH_int_open : IsOpen {z : ↥I | (z : ℝ) ∈ H ∧ (z : ℝ) ≠ (p : ℝ)} := by
        have heq : {z : ↥I | (z : ℝ) ∈ H ∧ (z : ℝ) ≠ (p : ℝ)} =
            {z : ↥I | (z : ℝ) < (p : ℝ)} := by
          ext z; simp [H, lt_iff_le_and_ne]
        exact heq ▸ isOpen_Iio.preimage continuous_subtypeVal
      have hf_odd : ∀ x : ↥I, (x : ℝ) ∈ H → ∀ k : ℕ,
          (f^[2 * k + 1] x : ℝ) ∈ H → (f^[2 * k + 1] x : ℝ) = (p : ℝ) := fun x hx k hfk ↦ by
        have hstep : ∀ t : ℕ, (f^[2 * t] x : ℝ) ≤ (p : ℝ) := fun t ↦ by
          induction t with
          | zero => exact hx.2
          | succ t ih =>
            rw [show 2 * (t + 1) = 2 + 2 * t by omega, iterate_add_apply]
            exact hf_RL _ (hf_LR _ ih)
        rw [show 2 * k + 1 = 1 + 2 * k by omega, iterate_add_apply, iterate_one] at hfk ⊢
        exact le_antisymm hfk.2 (hf_LR _ (hstep k))
      exact contradiction_of_invariant_half (hI.inter ordConnected_Iic) hH_nt (fun _ h ↦ h.1)
        hf htrans hH_int_open (fun x hx ↦ ⟨(f^[2] x).property, hf_RL (f x) (hf_LR x hx.2)⟩) hf_odd
        (fun q ⟨u', hu'⟩ ⟨v, hv⟩ ↦
          hC0_all ⟨(q : ℝ), q.property.1⟩ (hv.trans_le v.property.2) ⟨⟨u', u'.property.1⟩, hu'⟩)
        (fun q _ ⟨v, hv⟩ ↦ (hv.trans_le v.property.2).ne) ha₀a hab hbb₀
        (fun r hr ↦ ⟨hsub₀ hr, hr.2.trans hbp⟩) hno hU_eq'

/-- **Vellekoop--Berglund theorem (sensitive dependence)**: every continuous, topologically
transitive self-map $f : I \to I$ on a nondegenerate real interval $I \subseteq \mathbb{R}$ has
sensitive dependence on initial conditions. -/
theorem hasSensitiveDependence_of_isTopologicallyTransitive_interval
    {I : Set ℝ} (hI : I.OrdConnected) (hI_nt : I.Nontrivial) {f : ↥I → ↥I}
    (hf : Continuous f) (htrans : IsTopologicallyTransitive f) :
    HasSensitiveDependence f := by
  have : Infinite ↥I := infinite_of_ordConnected_nontrivial hI hI_nt
  exact hasSensitiveDependence_of_isTopologicallyTransitive_dense_periodicPts hf htrans
    (dense_periodicPts_of_isTopologicallyTransitive_interval hI hI_nt hf htrans)

/-- **Vellekoop--Berglund theorem**: on any nondegenerate real interval $I \subseteq \mathbb{R}$,
a self-map $f : I \to I$ is metric Devaney chaotic if and only if it is continuous and
topologically transitive. -/
theorem isMetricDevaneyChaotic_iff_isTopologicallyTransitive_interval
    {I : Set ℝ} (hI : I.OrdConnected) (hI_nt : I.Nontrivial) {f : ↥I → ↥I} :
    IsMetricDevaneyChaotic f ↔ Continuous f ∧ IsTopologicallyTransitive f := by
  have : Infinite ↥I := infinite_of_ordConnected_nontrivial hI hI_nt
  rw [isMetricDevaneyChaotic_iff_of_infinite]
  exact ⟨fun ⟨hc, ht, _⟩ ↦ ⟨hc, ht⟩,
    fun ⟨hc, ht⟩ ↦ ⟨hc, ht, dense_periodicPts_of_isTopologicallyTransitive_interval hI hI_nt hc ht⟩⟩

/-- **Vellekoop--Berglund theorem on compact intervals**: for $a < b$, a self-map
$f : [a, b] \to [a, b]$ is metric Devaney chaotic if and only if it is continuous and topologically
transitive. -/
theorem isMetricDevaneyChaotic_iff_isTopologicallyTransitive_Icc
    {a b : ℝ} (hab : a < b) {f : Icc a b → Icc a b} :
    IsMetricDevaneyChaotic f ↔ Continuous f ∧ IsTopologicallyTransitive f :=
  isMetricDevaneyChaotic_iff_isTopologicallyTransitive_interval ordConnected_Icc
    ⟨a, left_mem_Icc.mpr hab.le, b, right_mem_Icc.mpr hab.le, hab.ne⟩

/-- **Vellekoop--Berglund theorem for invariant intervals**: if $I \subseteq \mathbb{R}$ is a
nondegenerate interval forward-invariant under $f : \mathbb{R} \to \mathbb{R}$, then $f$ is metric
Devaney chaotic on $I$ if and only if $f$ is continuous on $I$ and the induced restriction $f|_I$
is topologically transitive. -/
theorem isMetricDevaneyChaoticOn_iff_isTopologicallyTransitive_interval
    {I : Set ℝ} (hI : I.OrdConnected) (hI_nt : I.Nontrivial) {f : ℝ → ℝ}
    (hmaps : Set.MapsTo f I I) :
    IsMetricDevaneyChaoticOn f I ↔
      ContinuousOn f I ∧ IsTopologicallyTransitive (hmaps.restrict f I I) := by
  rw [isMetricDevaneyChaoticOn_iff_of_mapsTo hmaps,
    isMetricDevaneyChaotic_iff_isTopologicallyTransitive_interval hI hI_nt,
    and_congr_left_iff]
  intro _
  exact (continuous_induced_rng (f := Subtype.val)).trans
    continuousOn_iff_continuous_domRestrict.symm

end VellekoopBerglundCore

/-! ### 4. Canonical positive and sharpness witnesses -/

section VellekoopBerglundWitnesses

/-- The restricted full symmetric tent map `Dynamics.tentMapIcc` on $[0, 1]$ is topologically
transitive. -/
theorem isTopologicallyTransitive_tentMapIcc : IsTopologicallyTransitive tentMapIcc :=
  isTopologicallyMixing_tentMapIcc.isTopologicallyTransitive

/-- The identity map on $[0, 1]$ is not topologically transitive. -/
theorem not_isTopologicallyTransitive_id_unitIcc :
    ¬ IsTopologicallyTransitive (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) := by
  intro h
  let U : Set (Icc (0 : ℝ) 1) := {x | (x : ℝ) < 1 / 2}
  let V : Set (Icc (0 : ℝ) 1) := {x | 1 / 2 < (x : ℝ)}
  have hU_open : IsOpen U := isOpen_Iio.preimage continuous_subtypeVal
  have hV_open : IsOpen V := isOpen_Ioi.preimage continuous_subtypeVal
  have hU_ne : U.Nonempty := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, by dsimp [U]; norm_num⟩
  have hV_ne : V.Nonempty := ⟨⟨1, right_mem_Icc.mpr zero_le_one⟩, by dsimp [V]; norm_num⟩
  obtain ⟨n, _, ⟨x, hxU, rfl⟩, hxV⟩ := h U V hU_open hU_ne hV_open hV_ne
  simp only [iterate_id, id_eq] at hxV
  exact absurd (show (x : ℝ) < (x : ℝ) from hxU.trans hxV) (lt_irrefl _)

/-- The identity map on $[0, 1]$ is not metric Devaney chaotic. -/
theorem not_isMetricDevaneyChaotic_id_unitIcc :
    ¬ IsMetricDevaneyChaotic (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) :=
  fun hf ↦ not_isTopologicallyTransitive_id_unitIcc hf.isTopologicallyTransitive

/-- **Sharpness of the interval hypothesis**: there exists a nontrivial non-interval subset
$S \subseteq \mathbb{R}$ and a continuous, topologically transitive map $f : S \to S$ that is not
metric Devaney chaotic. -/
theorem exists_noninterval_transitive_not_chaotic :
    ∃ (S : Set ℝ), S.Nontrivial ∧ ¬ S.OrdConnected ∧
      ∃ f : ↥S → ↥S, Continuous f ∧ IsTopologicallyTransitive f ∧ ¬ IsMetricDevaneyChaotic f := by
  refine ⟨({0, 1} : Set ℝ), ⟨0, Or.inl rfl, 1, Or.inr rfl, zero_ne_one⟩, fun hord ↦ ?_,
    twoPointSwap, continuous_twoPointSwap, isTopologicallyTransitive_twoPointSwap,
    not_isMetricDevaneyChaotic_twoPointSwap⟩
  have hmem : (1 / 2 : ℝ) ∈ ({0, 1} : Set ℝ) :=
    hord.out (Or.inl rfl) (Or.inr rfl) ⟨by norm_num, by norm_num⟩
  rcases hmem with h0 | h1
  · norm_num at h0
  · norm_num at h1

end VellekoopBerglundWitnesses

end Dynamics
