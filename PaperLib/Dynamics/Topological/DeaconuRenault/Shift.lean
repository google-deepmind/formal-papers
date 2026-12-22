module

public import PaperLib.Dynamics.Topological.DeaconuRenault.Basic
public import PaperLib.Dynamics.Topological.DeaconuRenault.Ultragraph
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Sequences

/-!
# Ultragraph Shift Spaces: Ultrametric Metrizability, Compactness, and Shift Dynamics

This module constructs the ultrametric inducing the cylinder topology on an ultragraph shift space
`G.ShiftPoint`, proves compactness of cylinders and punctured cylinders (hence local compactness and
second countability), and develops the one-sided shift map `shiftFun` on `shiftDom` as a
Deaconu–Renault system `shiftMap` with dense iterated domains.

## Main declarations

* `PaperLib.Dynamics.Ultragraph.ultrapathDist`,
  `PaperLib.Dynamics.Ultragraph.ultrapathDist_def`,
  `PaperLib.Dynamics.Ultragraph.ultrapathDist_self`,
  `PaperLib.Dynamics.Ultragraph.ultrapathDist_nonneg`,
  `PaperLib.Dynamics.Ultragraph.ultrapathDist_le_half`,
  `PaperLib.Dynamics.Ultragraph.ultrapathDist_comm`,
  `PaperLib.Dynamics.Ultragraph.ultrapathDist_triangle_max`,
  `PaperLib.Dynamics.Ultragraph.ultrapathDist_lt_iff`,
  `PaperLib.Dynamics.Ultragraph.ultrapathDist_eq_zero_iff`: ultrametric distance induced by an
  enumeration of ultrapaths.
* `PaperLib.Dynamics.Ultragraph.exists_bijective_ultrapath`,
  `PaperLib.Dynamics.Ultragraph.exists_bijective_simple_ultrapath`,
  `PaperLib.Dynamics.Ultragraph.ultragraphMetricSpace`,
  `PaperLib.Dynamics.Ultragraph.isUltrametricDist_ultragraphMetricSpace`,
  `PaperLib.Dynamics.Ultragraph.secondCountableTopology_shiftPoint`: enumeration existence,
  compatible ultrametric structure preserving `G.instTopologicalSpaceShiftPoint` definitionally,
  and second countability.
* `PaperLib.Dynamics.Ultragraph.isCompact_cylinder`,
  `PaperLib.Dynamics.Ultragraph.isCompact_puncturedCylinder`,
  `PaperLib.Dynamics.Ultragraph.locallyCompactSpace_shiftPoint`: sequential compactness and
  compactness of basic open sets, yielding local compactness of `G.ShiftPoint`.
* `PaperLib.Dynamics.Ultragraph.shiftDom`,
  `PaperLib.Dynamics.Ultragraph.shiftDom_eq_iUnion_ofEdge`,
  `PaperLib.Dynamics.Ultragraph.isOpen_shiftDom`, `PaperLib.Dynamics.Ultragraph.shiftFun`,
  `PaperLib.Dynamics.Ultragraph.consShift`,
  `PaperLib.Dynamics.Ultragraph.isLocalHomeomorphOn_shiftFun`,
  `PaperLib.Dynamics.Ultragraph.shiftMap`, `PaperLib.Dynamics.Ultragraph.shiftMap_iterDom`,
  `PaperLib.Dynamics.Ultragraph.dense_infPath`,
  `PaperLib.Dynamics.Ultragraph.dense_iterDom_shiftMap`: the one-sided shift map, its
  local-homeomorphism structure, and density of iterated domains.

## References

* D. Gonçalves and B. B. Uggioni, *Ultragraph shift spaces and chaos*,
  Bull. Sci. Math. **158** (2020), 102807, DOI: `10.1016/j.bulsci.2019.102807`.
* D. Gonçalves and M. Sobottka, *Continuous shift commuting maps between ultragraph shift spaces*,
  Discrete Contin. Dyn. Syst. **39** (2019), 1033–1048, DOI: `10.3934/dcds.2019043`.
* D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*, Cambridge University
  Press, 1995, DOI: `10.1017/9781108899727`.
* Daniel Gonçalves, Danilo Royer, Felipe Augusto Tasca, *Entropy of local homeomorphisms with
  applications to infinite alphabet shift spaces*, arXiv:2301.09238 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set TopologicalSpace Topology

namespace PaperLib.Dynamics.Ultragraph

/-! ### 1. Ultrametric on `G.ShiftPoint` -/

section Ultrametric

variable {V E : Type*} (G : Ultragraph V E)

/-- The ultrametric distance on `G.ShiftPoint` induced by a sequence `p : ℕ → G.Ultrapath`:
`2 ^ (-(i + 1))` where `i` is the least index for which `G.cylinder (p i)` separates `x` and `y`,
or `0` when no `G.cylinder (p i)` separates `x` and `y`. -/
@[expose]
noncomputable def ultrapathDist (p : ℕ → G.Ultrapath) (x y : G.ShiftPoint) : ℝ :=
  let _ := Classical.propDecidable
  if h : ∃ i : ℕ, (x ∈ G.cylinder (p i) ↔ y ∉ G.cylinder (p i)) then
    (1 / 2 : ℝ) ^ (Nat.find h + 1)
  else 0

theorem ultrapathDist_def (p : ℕ → G.Ultrapath) (x y : G.ShiftPoint) :
    G.ultrapathDist p x y =
      let _ := Classical.propDecidable
      if h : ∃ i : ℕ, (x ∈ G.cylinder (p i) ↔ y ∉ G.cylinder (p i)) then
        (1 / 2 : ℝ) ^ (Nat.find h + 1)
      else 0 := rfl

@[simp]
theorem ultrapathDist_self (p : ℕ → G.Ultrapath) (x : G.ShiftPoint) :
    G.ultrapathDist p x x = 0 := by
  let _ := Classical.propDecidable
  rw [ultrapathDist_def]
  exact dite_eq_right fun ⟨_, h⟩ ↦ by tauto

/-- `G.ultrapathDist` is always nonnegative. -/
theorem ultrapathDist_nonneg (p : ℕ → G.Ultrapath) (x y : G.ShiftPoint) :
    0 ≤ G.ultrapathDist p x y := by
  let _ := Classical.propDecidable
  rw [ultrapathDist_def]
  split_ifs with h
  · positivity
  · exact le_rfl

/-- `G.ultrapathDist` is bounded above by `1 / 2`. -/
theorem ultrapathDist_le_half (p : ℕ → G.Ultrapath) (x y : G.ShiftPoint) :
    G.ultrapathDist p x y ≤ 1 / 2 := by
  let _ := Classical.propDecidable
  rw [ultrapathDist_def]
  split_ifs with h
  · simpa using pow_le_pow_of_le_one (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (Nat.le_add_left 1 (Nat.find h))
  · norm_num

/-- `G.ultrapathDist` is symmetric. -/
theorem ultrapathDist_comm (p : ℕ → G.Ultrapath) (x y : G.ShiftPoint) :
    G.ultrapathDist p x y = G.ultrapathDist p y x := by
  let _ := Classical.propDecidable
  simp only [ultrapathDist_def]
  by_cases hxy : ∃ i : ℕ, (x ∈ G.cylinder (p i) ↔ y ∉ G.cylinder (p i))
  · have hyx : ∃ i : ℕ, (y ∈ G.cylinder (p i) ↔ x ∉ G.cylinder (p i)) :=
      let ⟨i, hi⟩ := hxy; ⟨i, by tauto⟩
    rw [dite_eq_left hxy, dite_eq_left hyx]
    have hfind : Nat.find hxy = Nat.find hyx :=
      le_antisymm (Nat.find_min' hxy (by have := Nat.find_spec hyx; tauto))
        (Nat.find_min' hyx (by have := Nat.find_spec hxy; tauto))
    rw [hfind]
  · have hyx : ¬ ∃ i : ℕ, (y ∈ G.cylinder (p i) ↔ x ∉ G.cylinder (p i)) :=
      fun ⟨i, hi⟩ ↦ hxy ⟨i, by tauto⟩
    rw [dite_eq_right hxy, dite_eq_right hyx]

/-- `G.ultrapathDist` satisfies the strong ultrametric triangle inequality. -/
theorem ultrapathDist_triangle_max (p : ℕ → G.Ultrapath) (x y z : G.ShiftPoint) :
    G.ultrapathDist p x z ≤ max (G.ultrapathDist p x y) (G.ultrapathDist p y z) := by
  let _ := Classical.propDecidable
  by_cases hxz : ∃ i : ℕ, (x ∈ G.cylinder (p i) ↔ z ∉ G.cylinder (p i))
  · rw [ultrapathDist_def, dite_eq_left hxz]
    set k := Nat.find hxz
    have hk : x ∈ G.cylinder (p k) ↔ z ∉ G.cylinder (p k) := Nat.find_spec hxz
    by_cases hxyk : x ∈ G.cylinder (p k) ↔ y ∉ G.cylinder (p k)
    · have hxy : ∃ i : ℕ, (x ∈ G.cylinder (p i) ↔ y ∉ G.cylinder (p i)) := ⟨k, hxyk⟩
      refine le_max_of_le_left ?_
      rw [ultrapathDist_def, dite_eq_left hxy]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (Nat.succ_le_succ (Nat.find_min' hxy hxyk))
    · have hyzk : y ∈ G.cylinder (p k) ↔ z ∉ G.cylinder (p k) := by tauto
      have hyz : ∃ i : ℕ, (y ∈ G.cylinder (p i) ↔ z ∉ G.cylinder (p i)) := ⟨k, hyzk⟩
      refine le_max_of_le_right ?_
      rw [ultrapathDist_def, dite_eq_left hyz]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (Nat.succ_le_succ (Nat.find_min' hyz hyzk))
  · rw [ultrapathDist_def, dite_eq_right hxz]
    exact le_max_of_le_left (G.ultrapathDist_nonneg p x y)

/-- Points lie at `G.ultrapathDist p x y < (1 / 2) ^ (k + 1)` if and only if they agree on
every cylinder `G.cylinder (p j)` for `j ≤ k`. -/
theorem ultrapathDist_lt_iff (p : ℕ → G.Ultrapath) (x y : G.ShiftPoint) (k : ℕ) :
    G.ultrapathDist p x y < (1 / 2 : ℝ) ^ (k + 1) ↔
      ∀ j ≤ k, (x ∈ G.cylinder (p j) ↔ y ∈ G.cylinder (p j)) := by
  let _ := Classical.propDecidable
  rw [ultrapathDist_def]
  constructor
  · intro hlt j hj
    by_contra hnot
    have hsep : ∃ i : ℕ, (x ∈ G.cylinder (p i) ↔ y ∉ G.cylinder (p i)) := ⟨j, by tauto⟩
    rw [dite_eq_left hsep] at hlt
    have hle : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (Nat.find hsep + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (Nat.succ_le_succ ((Nat.find_min' hsep (by tauto)).trans hj))
    exact not_lt_of_ge hle hlt
  · intro hall
    by_cases hsep : ∃ i : ℕ, (x ∈ G.cylinder (p i) ↔ y ∉ G.cylinder (p i))
    · rw [dite_eq_left hsep]
      have hgt : k < Nat.find hsep := by
        by_contra hle
        exact absurd (hall (Nat.find hsep) (not_lt.mp hle)) (by have := Nat.find_spec hsep; tauto)
      exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
        (Nat.succ_lt_succ hgt)
    · rw [dite_eq_right hsep]
      positivity

/-- When `p` enumerates all simple ultrapaths, `G.ultrapathDist p` separates distinct points. -/
theorem ultrapathDist_eq_zero_iff (p : ℕ → G.Ultrapath)
    (hp : ∀ q : G.Ultrapath, q.IsSimple → q ∈ Set.range p) (x y : G.ShiftPoint) :
    G.ultrapathDist p x y = 0 ↔ x = y := by
  let _ := Classical.propDecidable
  refine ⟨fun h0 ↦ G.simple_cylinder_separates_points fun q hq ↦ ?_,
    fun heq ↦ heq ▸ G.ultrapathDist_self p x⟩
  rw [ultrapathDist_def] at h0
  by_cases hsep : ∃ i : ℕ, (x ∈ G.cylinder (p i) ↔ y ∉ G.cylinder (p i))
  · rw [dite_eq_left hsep] at h0
    exact absurd h0 (by positivity)
  · obtain ⟨i, hi⟩ := hp q hq
    rw [← hi]
    by_contra hnot
    exact hsep ⟨i, by tauto⟩

private lemma exists_infPath_from (hns : G.HasNoSinks) (v : V) :
    ∃ γ : G.InfPath, G.source (γ.val 0) = v := by
  classical
  have hstep : ∀ w : V, ∃ e : E, G.source e = w ∧ ∃ w' : V, w' ∈ G.range e := fun w ↦
    let ⟨e, he⟩ := hns w
    ⟨e, he, G.range_nonempty e⟩
  choose nextEdge hsrc nextVert hmem using hstep
  let vertSeq : ℕ → V := Nat.rec v (fun _ w ↦ nextVert w)
  refine ⟨⟨fun n ↦ nextEdge (vertSeq n), fun n ↦ ?_⟩, hsrc v⟩
  change G.source (nextEdge (vertSeq (n + 1))) ∈ G.range (nextEdge (vertSeq n))
  rw [hsrc]
  exact hmem (vertSeq n)

private lemma exists_infPath_with_first_edge (hns : G.HasNoSinks) (e : E) :
    ∃ γ : G.InfPath, γ.val 0 = e := by
  obtain ⟨v, hv⟩ := G.range_nonempty e
  obtain ⟨γ, hγ⟩ := G.exists_infPath_from hns v
  exact ⟨G.infPathCons e γ (hγ ▸ hv), rfl⟩

private lemma infinite_simple_ultrapath [Nonempty V] (hns : G.HasNoSinks) :
    Infinite {q : G.Ultrapath // q.IsSimple} := by
  obtain ⟨γ, _⟩ := G.exists_infPath_from hns (Classical.arbitrary V)
  let pref (n : ℕ) : List E := (ShiftPoint.inf γ).prefixList (n + 1)
  have hlen (n : ℕ) : (pref n).length = n + 1 :=
    ShiftPoint.prefixList_length (le_of_lt (ENat.natCast_lt_top (n + 1)))
  have hne (n : ℕ) : pref n ≠ [] := fun hemp ↦ by
    have := congrArg List.length hemp
    rw [hlen n] at this
    simp at this
  have hlast (n : ℕ) : (pref n).getLast (hne n) = γ.val n := by
    rw [List.getLast_eq_getElem]
    simp only [pref, ShiftPoint.prefixList_inf, List.length_ofFn, Nat.add_sub_cancel,
      List.getElem_ofFn]
  let f : ℕ → {q : G.Ultrapath // q.IsSimple} := fun n ↦
    let q : G.Ultrapath := .pos (pref n) (hne n) ((ShiftPoint.inf γ).prefixList_isPath (n + 1))
      {G.source (γ.val (n + 1))} (.singleton _)
      (singleton_subset_iff.mpr (by rw [pathRange_def, hlast n]; exact γ.property n))
    ⟨q, Or.inl ⟨G.source (γ.val (n + 1)), rfl⟩⟩
  refine Infinite.of_injective f fun m n hmn ↦ ?_
  have hqlen : (f m).val.length = (f n).val.length := congrArg (fun x ↦ x.val.length) hmn
  change (pref m).length = (pref n).length at hqlen
  rw [hlen m, hlen n] at hqlen
  exact Nat.succ.inj hqlen

/-- When `V` and `E` are countable, `V` is nonempty, and `G` has no sinks, `G.Ultrapath` is
countably infinite and admits a bijection from `ℕ`. -/
theorem exists_bijective_ultrapath [Countable V] [Countable E] [Nonempty V] (hns : G.HasNoSinks) :
    ∃ p : ℕ → G.Ultrapath, Function.Bijective p := by
  have := G.countable_ultrapath
  have hinfS := G.infinite_simple_ultrapath hns
  have : Infinite G.Ultrapath :=
    Infinite.of_injective (Subtype.val : {q : G.Ultrapath // q.IsSimple} → G.Ultrapath)
      Subtype.val_injective
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := G.Ultrapath)
  exact ⟨e, e.bijective⟩

/-- When `V` and `E` are countable, `V` is nonempty, and `G` has no sinks, the simple ultrapaths
admit a bijection from `ℕ`. -/
theorem exists_bijective_simple_ultrapath [Countable V] [Countable E] [Nonempty V]
    (hns : G.HasNoSinks) :
    ∃ p : ℕ → G.Ultrapath, (∀ i, (p i).IsSimple) ∧ (∀ q, q.IsSimple → ∃! i, p i = q) := by
  have := G.countable_ultrapath
  have := G.infinite_simple_ultrapath hns
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := {q : G.Ultrapath // q.IsSimple})
  refine ⟨fun i ↦ (e i).val, fun i ↦ (e i).property, fun q hq ↦ ⟨e.symm ⟨q, hq⟩,
    congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩), fun j hj ↦ ?_⟩⟩
  have hsub : e j = ⟨q, hq⟩ := Subtype.ext hj
  simpa using congrArg e.symm hsub

private lemma ultrapathDist_ball_in_cylinder (p : ℕ → G.Ultrapath)
    (hp : ∀ q : G.Ultrapath, q.IsSimple → q ∈ Set.range p) (hns : G.HasNoSinks)
    (hrfum : G.SatisfiesRFUM) (q : G.Ultrapath) {x : G.ShiftPoint} (hx : x ∈ G.cylinder q) :
    ∃ k : ℕ, ∀ y : G.ShiftPoint, G.ultrapathDist p x y < (1 / 2 : ℝ) ^ (k + 1) →
      y ∈ G.cylinder q := by
  obtain ⟨S, hS, hEq⟩ := G.cylinder_eq_union_rfum hns hrfum q
  rw [hEq, mem_iUnion₂] at hx
  obtain ⟨r, hrS, hxr⟩ := hx
  obtain ⟨k, hpk⟩ := hp r (hS r hrS)
  refine ⟨k, fun y hy ↦ ?_⟩
  have hiff := (G.ultrapathDist_lt_iff p x y k).mp hy k le_rfl
  rw [hEq, mem_iUnion₂]
  exact ⟨r, hrS, (hpk ▸ hiff).mp hxr⟩

private lemma ultrapathDist_eq_top (p : ℕ → G.Ultrapath)
    (hp : ∀ q : G.Ultrapath, q.IsSimple → q ∈ Set.range p)
    (hns : G.HasNoSinks) (hrfum : G.SatisfiesRFUM) (m₀ : MetricSpace G.ShiftPoint)
    (hm₀ : ∀ x y : G.ShiftPoint,
      @dist G.ShiftPoint m₀.toDist x y = G.ultrapathDist p x y) :
    G.instTopologicalSpaceShiftPoint =
      m₀.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  classical
  refine TopologicalSpace.ext_iff.mpr fun s ↦ ?_
  rw [show @IsOpen _ m₀.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace s ↔
      ∀ x ∈ s, ∃ ε > 0, ∀ y, G.ultrapathDist p x y < ε → y ∈ s by
    simp only [@Metric.isOpen_iff G.ShiftPoint m₀.toPseudoMetricSpace s, subset_def,
      @Metric.mem_ball G.ShiftPoint m₀.toPseudoMetricSpace, @dist_comm _ m₀.toPseudoMetricSpace,
      hm₀]]
  constructor
  · intro hs x hx
    obtain ⟨W, hWB, hxW, hWs⟩ := G.isTopologicalBasis_cylinderBasis.isOpen_iff.mp hs x hx
    suffices hball : ∃ ε > 0, ∀ y, G.ultrapathDist p x y < ε → y ∈ W by
      obtain ⟨ε, hε, hball⟩ := hball; exact ⟨ε, hε, fun y hy ↦ hWs (hball y hy)⟩
    rcases hWB with ⟨q, _, rfl⟩ | ⟨x₀, hx₀, F, rfl⟩
    · obtain ⟨k, hk⟩ := G.ultrapathDist_ball_in_cylinder p hp hns hrfum q hxW
      exact ⟨(1 / 2 : ℝ) ^ (k + 1), by positivity, hk⟩
    · by_cases hne : x = x₀
      · subst hne
        obtain ⟨i₀, hi₀⟩ := hp (x.toUltrapath hx₀) (x.toUltrapath_isSimple hx₀)
        have hfor : ∀ e : E, ∃ k : ℕ, ∀ he : G.source e ∈ (x.toUltrapath hx₀).range,
            ∀ y : G.ShiftPoint, G.ultrapathDist p x y < (1 / 2 : ℝ) ^ (k + 1) →
              y ∉ G.cylinder ((x.toUltrapath hx₀).appendEdge e he) := by
          intro e
          by_cases he : G.source e ∈ (x.toUltrapath hx₀).range
          · obtain ⟨S, hS, hEq⟩ :=
              G.cylinder_eq_union_rfum hns hrfum ((x.toUltrapath hx₀).appendEdge e he)
            choose idx hidx using fun r (hr : r ∈ S) ↦ hp r (hS r hr)
            refine ⟨S.attach.sup (fun r ↦ idx r.val r.property), fun _ y hy hyc ↦ ?_⟩
            rw [hEq, mem_iUnion₂] at hyc
            obtain ⟨r, hrS, hyr⟩ := hyc
            have hle : idx r hrS ≤ S.attach.sup (fun r' ↦ idx r'.val r'.property) :=
              Finset.le_sup (f := fun r' : {r' // r' ∈ S} ↦ idx r'.val r'.property)
                (Finset.mem_attach S ⟨r, hrS⟩)
            have hiff := (G.ultrapathDist_lt_iff p x y _).mp hy (idx r hrS) hle
            rw [hidx r hrS] at hiff
            have hxc : x ∈ G.cylinder ((x.toUltrapath hx₀).appendEdge e he) := by
              rw [hEq, mem_iUnion₂]; exact ⟨r, hrS, hiff.mpr hyr⟩
            have hlt := ShiftPoint.edgeAt?_eq_some_lt_length
              ((G.mem_cylinder_appendEdge_iff he).mp hxc).2
            rw [ShiftPoint.toUltrapath_length x hx₀] at hlt
            exact lt_irrefl _ hlt
          · exact ⟨0, fun he' ↦ absurd he' he⟩
        choose kf hkf using hfor
        let K : ℕ := max i₀ (F.sup kf)
        refine ⟨(1 / 2 : ℝ) ^ (K + 1), by positivity, fun y hy ↦ ?_⟩
        rw [G.puncturedCylinder_eq_sdiff]
        refine ⟨?_, ?_⟩
        · have hle : (1 / 2 : ℝ) ^ (K + 1) ≤ (1 / 2 : ℝ) ^ (i₀ + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ (le_max_left _ _))
          have hiff := (G.ultrapathDist_lt_iff p x y i₀).mp (lt_of_lt_of_le hy hle) i₀ le_rfl
          rw [hi₀] at hiff
          exact hiff.mp (G.self_mem_cylinder_toUltrapath x hx₀)
        · simp only [mem_iUnion, exists_prop, not_exists, not_and]
          intro e heF he
          have hle : (1 / 2 : ℝ) ^ (K + 1) ≤ (1 / 2 : ℝ) ^ (kf e + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num)
              (Nat.succ_le_succ ((Finset.le_sup heF).trans (le_max_right _ _)))
          exact hkf e he y (lt_of_lt_of_le hy hle)
      · obtain rfl | ⟨hpre, e, ⟨he, _⟩, hedge⟩ := (G.mem_puncturedCylinder_iff hx₀).mp hxW
        · exact absurd rfl hne
        · have hxc : x ∈ G.cylinder ((x₀.toUltrapath hx₀).appendEdge e he) :=
            (G.mem_cylinder_appendEdge_iff he).mpr ⟨hpre, hedge⟩
          obtain ⟨k, hk⟩ := G.ultrapathDist_ball_in_cylinder p hp hns hrfum
            ((x₀.toUltrapath hx₀).appendEdge e he) hxc
          refine ⟨(1 / 2 : ℝ) ^ (k + 1), by positivity, fun y hy ↦ ?_⟩
          obtain ⟨hypre, hyedge⟩ := (G.mem_cylinder_appendEdge_iff he).mp (hk y hy)
          refine (G.mem_puncturedCylinder_iff hx₀).mpr (Or.inr ⟨hypre, e, ⟨he, ?_⟩, hyedge⟩)
          rcases (G.mem_puncturedCylinder_iff hx₀).mp hxW with rfl | ⟨_, e', he', hedge'⟩
          · exact absurd rfl hne
          · exact Option.some.inj (hedge'.symm.trans hedge) ▸ he'.2
  · intro hs
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨ε, hε, hball⟩ := hs x hx
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    let U : Set G.ShiftPoint := ⋂ j ∈ Finset.range (k + 1),
      if x ∈ G.cylinder (p j) then G.cylinder (p j) else (G.cylinder (p j))ᶜ
    refine ⟨U, fun y hy ↦ hball y ?_, ?_, ?_⟩
    · have hk' : (1 / 2 : ℝ) ^ (k + 1) < ε :=
        lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)) hk
      refine lt_trans ((G.ultrapathDist_lt_iff p x y k).mpr fun j hj ↦ ?_) hk'
      simp only [U, mem_iInter, Finset.mem_range] at hy
      have hyj := hy j (Nat.lt_succ_of_le hj)
      split_ifs at hyj with hxj
      · exact ⟨fun _ ↦ hyj, fun _ ↦ hxj⟩
      · exact ⟨fun h ↦ absurd h hxj, fun h ↦ absurd h hyj⟩
    · exact isOpen_biInter_finset fun j _ ↦ by
        split_ifs
        · exact G.isOpen_cylinder (p j)
        · exact (G.isClosed_cylinder (p j)).isOpen_compl
    · simp only [U, mem_iInter, Finset.mem_range]; intro j _; split_ifs with hxj <;> exact hxj

/-- The `MetricSpace` structure on `G.ShiftPoint` induced by `G.ultrapathDist p`, with its
underlying topological space replaced via `MetricSpace.replaceTopology` so it equals
`G.instTopologicalSpaceShiftPoint` definitionally. -/
@[expose, instance_reducible]
noncomputable def ultragraphMetricSpace (p : ℕ → G.Ultrapath)
    (hp : ∀ q : G.Ultrapath, q.IsSimple → q ∈ Set.range p) (hns : G.HasNoSinks)
    (hrfum : G.SatisfiesRFUM) : MetricSpace G.ShiftPoint :=
  let m₀ : MetricSpace G.ShiftPoint :=
    { dist := G.ultrapathDist p
      dist_self := G.ultrapathDist_self p
      dist_comm := G.ultrapathDist_comm p
      dist_triangle := fun x y z ↦
        (G.ultrapathDist_triangle_max p x y z).trans
          (max_le (le_add_of_nonneg_right (G.ultrapathDist_nonneg p y z))
            (le_add_of_nonneg_left (G.ultrapathDist_nonneg p x y)))
      eq_of_dist_eq_zero := fun h ↦ (G.ultrapathDist_eq_zero_iff p hp _ _).mp h }
  m₀.replaceTopology (by exact G.ultrapathDist_eq_top p hp hns hrfum m₀ (fun _ _ ↦ rfl))

@[simp]
theorem ultragraphMetricSpace_dist (p : ℕ → G.Ultrapath)
    (hp : ∀ q : G.Ultrapath, q.IsSimple → q ∈ Set.range p) (hns : G.HasNoSinks)
    (hrfum : G.SatisfiesRFUM) (x y : G.ShiftPoint) :
    @dist G.ShiftPoint (G.ultragraphMetricSpace p hp hns hrfum).toDist x y =
      G.ultrapathDist p x y := rfl

/-- `G.ultragraphMetricSpace` is an ultrametric space. -/
theorem isUltrametricDist_ultragraphMetricSpace (p : ℕ → G.Ultrapath)
    (hp : ∀ q : G.Ultrapath, q.IsSimple → q ∈ Set.range p) (hns : G.HasNoSinks)
    (hrfum : G.SatisfiesRFUM) :
    @IsUltrametricDist G.ShiftPoint (G.ultragraphMetricSpace p hp hns hrfum).toDist :=
  @IsUltrametricDist.mk G.ShiftPoint (G.ultragraphMetricSpace p hp hns hrfum).toDist
    (G.ultrapathDist_triangle_max p)

/-- When `V` and `E` are countable, the cylinder topology on `G.ShiftPoint` is
second-countable. -/
theorem secondCountableTopology_shiftPoint [Countable V] [Countable E] :
    SecondCountableTopology G.ShiftPoint :=
  G.isTopologicalBasis_cylinderBasis.secondCountableTopology G.countable_cylinderBasis

end Ultrametric

/-! ### 2. Compactness of Cylinders and Local Compactness -/

section Compactness

variable {V E : Type*} (G : Ultragraph V E)

private def appendInfPath (p : G.Ultrapath) (γ : G.InfPath)
    (h : G.source (γ.val 0) ∈ p.range) : G.InfPath where
  val i := if hi : i < p.edges.length then p.edges[i] else γ.val (i - p.edges.length)
  property i := by
    dsimp only
    by_cases hi1 : i + 1 < p.edges.length
    · have hi : i < p.edges.length := Nat.lt_of_succ_lt hi1
      rw [dite_eq_left hi1, dite_eq_left hi]
      cases p with
      | zero _ _ => simp at hi
      | pos α _ hp _ _ _ => exact hp i hi1
    · by_cases hi : i < p.edges.length
      · have hlen : i + 1 = p.edges.length := by omega
        rw [dite_eq_right hi1, dite_eq_left hi, hlen, Nat.sub_self]
        cases p with
        | zero _ _ => simp at hi
        | pos α hne _ _ _ hsub =>
          simp only [Ultrapath.edges_pos, Ultrapath.range_pos] at hlen h
          have hlast : (Ultrapath.pos α hne ‹_› _ ‹_› hsub).edges[i]'hi = α.getLast hne := by
            apply Option.some.inj
            have hi_α : i < α.length := by omega
            rw [← List.getElem?_eq_getElem hi, Ultrapath.edges_pos, List.getLast_eq_getElem,
              List.getElem?_eq_getElem hi_α]
            congr 2; omega
          rw [hlast]
          exact hsub h
      · have hk : i + 1 - p.edges.length = i - p.edges.length + 1 := by omega
        rw [dite_eq_right hi1, dite_eq_right hi, hk]
        exact γ.property (i - p.edges.length)

private lemma prefixList_appendInfPath (p : G.Ultrapath) (γ : G.InfPath)
    (h : G.source (γ.val 0) ∈ p.range) :
    (ShiftPoint.inf (G.appendInfPath p γ h)).prefixList p.length = p.edges := by
  refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
  · rw [ShiftPoint.prefixList_length (le_of_lt (ENat.natCast_lt_top p.length)), p.edges_length]
  · simp only [ShiftPoint.prefixList_inf, List.getElem_ofFn, appendInfPath]
    exact dite_eq_left (by simpa [p.edges_length] using hi2)

private lemma edgeAt?_appendInfPath (p : G.Ultrapath) (γ : G.InfPath)
    (h : G.source (γ.val 0) ∈ p.range) :
    (ShiftPoint.inf (G.appendInfPath p γ h)).edgeAt? p.length = some (γ.val 0) := by
  simp only [ShiftPoint.edgeAt?_inf, appendInfPath]
  rw [dite_eq_right (by rw [p.edges_length]; exact lt_irrefl _), p.edges_length, Nat.sub_self]

private lemma cylinder_appendEdge_subset (q : G.Ultrapath) (e : E) (he : G.source e ∈ q.range) :
    G.cylinder (q.appendEdge e he) ⊆ G.cylinder q := fun x hx ↦ by
  obtain ⟨hpre, hedge⟩ := (G.mem_cylinder_appendEdge_iff he).mp hx
  exact G.mem_cylinder_iff.mpr (Or.inr ⟨hpre, e, he, hedge⟩)

private lemma seqCompact_cylinder_dichotomy (hns : G.HasNoSinks) (hrfum : G.SatisfiesRFUM)
    (q : G.Ultrapath) (y : ℕ → G.ShiftPoint) (hy : ∀ n, y n ∈ G.cylinder q) :
    (∃ z ∈ G.cylinder q, ∃ τ : ℕ → ℕ, StrictMono τ ∧ Tendsto (y ∘ τ) atTop (𝓝 z)) ∨
    (∃ (e : E) (he : G.source e ∈ q.range) (τ : ℕ → ℕ),
      StrictMono τ ∧ ∀ n, y (τ n) ∈ G.cylinder (q.appendEdge e he)) := by
  classical
  obtain ⟨⟨F_A, J_A⟩, ⟨hFA, hJA, _, hA⟩, _⟩ :=
    G.existsUnique_rfum_decomp hns hrfum q.range_memSetAlg
  by_cases hI : {n : ℕ | (y n).length = (q.length : ℕ∞)}.Infinite
  · refine Or.inl ?_
    have hfin_map : ∀ n : {n : ℕ // (y n).length = (q.length : ℕ∞)},
        ∃ hfin : (y n.val).IsFin, ((y n.val).toUltrapath hfin).edges = q.edges ∧
          ((y n.val).toUltrapath hfin).range ∈ J_A := by
      rintro ⟨n, hn⟩
      rcases G.mem_cylinder_iff.mp (hy n) with ⟨hfin, hed, hr⟩ | ⟨_, _, _, hedge⟩
      · refine ⟨hfin, hed, (G.mem_rfum_minInf_iff hFA hJA hA).mpr
          ⟨(y n).toUltrapath_range_isMinInfEmitter hfin, hr⟩⟩
      · have hlt := ShiftPoint.edgeAt?_eq_some_lt_length hedge
        rw [hn] at hlt
        exact absurd hlt (lt_irrefl _)
    choose hfin_y hed_y hJ_y using hfin_map
    let f : {n : ℕ // (y n).length = (q.length : ℕ∞)} → {M : Set V // M ∈ J_A} :=
      fun n ↦ ⟨((y n.val).toUltrapath (hfin_y n)).range, hJ_y n⟩
    have : Infinite {n : ℕ // (y n).length = (q.length : ℕ∞)} := hI.to_subtype
    have : Finite {M : Set V // M ∈ J_A} := J_A.finite_toSet
    obtain ⟨M₀, hM₀⟩ := Finite.exists_infinite_fiber f
    let S₁ : Set ℕ := Subtype.val '' (f ⁻¹' {M₀})
    have hS₁ : S₁.Infinite := (Set.infinite_coe_iff.mp hM₀).image Subtype.val_injective.injOn
    obtain ⟨n₀, hn₀⟩ := hS₁.nonempty
    let τ : ℕ → ℕ := Nat.nth (· ∈ S₁)
    refine ⟨y n₀, hy n₀, τ, Nat.nth_strictMono hS₁, ?_⟩
    have hconst : ∀ k, y (τ k) = y n₀ := fun k ↦ by
      have htk : τ k ∈ S₁ := Nat.nth_mem_of_infinite hS₁ k
      have hn₀' : n₀ ∈ S₁ := hn₀
      dsimp only [S₁] at htk hn₀'
      obtain ⟨m, hm, hmk⟩ := htk
      obtain ⟨m₀, hm₀, hm₀eq⟩ := hn₀'
      have heqM : f m = f m₀ := (mem_singleton_iff.mp hm).trans (mem_singleton_iff.mp hm₀).symm
      rw [← hmk, ← hm₀eq]
      exact ShiftPoint.toUltrapath_injective (hfin_y m) (hfin_y m₀)
        (Ultrapath.ext ((hed_y m).trans (hed_y m₀).symm) (congrArg Subtype.val heqM))
    simp_rw [Function.comp_def, hconst]
    exact tendsto_const_nhds
  · have hIfin : {n : ℕ | (y n).length = (q.length : ℕ∞)}.Finite := Set.not_infinite.mp hI
    by_cases hIII : ∃ e : E, {n : ℕ | (y n).edgeAt? q.length = some e}.Infinite
    · obtain ⟨e, hSe⟩ := hIII
      obtain ⟨n₀, hn₀⟩ := hSe.nonempty
      have he : G.source e ∈ q.range := by
        have hlt := ShiftPoint.edgeAt?_eq_some_lt_length hn₀
        rcases G.mem_cylinder_iff.mp (hy n₀) with ⟨hfin, hed, _⟩ | ⟨_, e', he', hedge'⟩
        · have hlen : (y n₀).length = (q.length : ℕ∞) := by
            rw [← (y n₀).toUltrapath_length hfin, ← q.edges_length,
              ← ((y n₀).toUltrapath hfin).edges_length, hed]
          rw [hlen] at hlt
          exact absurd hlt (lt_irrefl _)
        · exact Option.some.inj (hedge'.symm.trans hn₀) ▸ he'
      let τ : ℕ → ℕ := Nat.nth (· ∈ {n : ℕ | (y n).edgeAt? q.length = some e})
      refine Or.inr ⟨e, he, τ, Nat.nth_strictMono hSe, fun k ↦ ?_⟩
      exact (G.mem_cylinder_appendEdge_iff he).mpr
        ⟨(G.mem_cylinder_length_le (hy (τ k))).2, Nat.nth_mem_of_infinite hSe k⟩
    · push Not at hIII
      refine Or.inl ?_
      obtain ⟨N₀, hN₀⟩ := hIfin.bddAbove
      have hFA_emit : (G.emitted (F_A : Set V)).Finite := by
        rw [show G.emitted (F_A : Set V) = ⋃ v ∈ (F_A : Set V), G.emitted {v} by ext e; simp]
        exact F_A.finite_toSet.biUnion hFA
      have hbad_fin : (⋃ e ∈ G.emitted (F_A : Set V),
          {n : ℕ | (y n).edgeAt? q.length = some e}).Finite :=
        hFA_emit.biUnion fun e _ ↦ hIII e
      obtain ⟨N₁, hN₁⟩ := hbad_fin.bddAbove
      let N : ℕ := max (N₀ + 1) (N₁ + 1)
      have hN₀_lt : N₀ < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self N₀) (le_max_left _ _)
      have hN₁_lt : N₁ < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self N₁) (le_max_right _ _)
      have hcover : Set.Ici N ⊆ ⋃ M ∈ (J_A : Set (Set V)),
          {n : ℕ | N ≤ n ∧ ∃ e : E, (y n).edgeAt? q.length = some e ∧ G.source e ∈ M} := by
        intro n hn
        have hn_le : N ≤ n := Set.mem_Ici.mp hn
        have hnN₀ : n ∉ {m : ℕ | (y m).length = (q.length : ℕ∞)} := fun hm ↦ by
          have := hN₀ hm; omega
        have hlt : (q.length : ℕ∞) < (y n).length :=
          lt_of_le_of_ne (G.mem_cylinder_length_le (hy n)).1 (Ne.symm hnN₀)
        rcases G.mem_cylinder_iff.mp (hy n) with ⟨hfin, hed, _⟩ | ⟨_, e, he, hedge⟩
        · have hlen : (y n).length = (q.length : ℕ∞) := by
            rw [← (y n).toUltrapath_length hfin, ← q.edges_length,
              ← ((y n).toUltrapath hfin).edges_length, hed]
          exact absurd hlen (ne_of_gt hlt)
        · have heFA : e ∉ G.emitted (F_A : Set V) := fun he' ↦ by
            have := hN₁ (mem_biUnion he' hedge); omega
          rcases hA ▸ he with hv | hU
          · exact absurd hv heFA
          · rw [mem_iUnion₂] at hU
            obtain ⟨M, hMJ, hsrcM⟩ := hU
            exact mem_biUnion hMJ ⟨hn_le, e, hedge, hsrcM⟩
      have hexM : ∃ M ∈ J_A,
          {n : ℕ | N ≤ n ∧ ∃ e : E, (y n).edgeAt? q.length = some e ∧ G.source e ∈ M}.Infinite := by
        by_contra hall
        push Not at hall
        have hfinU : (⋃ M ∈ (J_A : Set (Set V)), {n : ℕ | N ≤ n ∧ ∃ e : E,
            (y n).edgeAt? q.length = some e ∧ G.source e ∈ M}).Finite :=
          J_A.finite_toSet.biUnion fun M hM ↦ hall M hM
        have hIci_inf : (Set.Ici N).Infinite :=
          Set.infinite_iff_exists_gt.mpr fun a ↦
            ⟨max a N + 1, Nat.le_succ_of_le (le_max_right a N), by omega⟩
        exact hIci_inf (hfinU.subset hcover)
      obtain ⟨M, hMJ, hS₂⟩ := hexM
      have hMmin : G.IsMinInfEmitter M := hJA M hMJ
      have hMsub : M ⊆ q.range := ((G.mem_rfum_minInf_iff hFA hJA hA).mp hMJ).2
      have hz_ex : ∃ z : G.ShiftPoint, ∃ hz : z.IsFin,
          (z.toUltrapath hz).edges = q.edges ∧ (z.toUltrapath hz).range = M := by
        cases q with
        | zero _ _ => exact ⟨.finZero M hMmin, by simp, rfl, rfl⟩
        | pos α hne hpath _ _ hsub =>
          exact ⟨.finPos α hne hpath M hMmin (hMsub.trans hsub), by simp, rfl, rfl⟩
      obtain ⟨z, hzfin, hzed, hzrng⟩ := hz_ex
      have hzc : z ∈ G.cylinder q := G.mem_cylinder_iff.mpr (Or.inl ⟨hzfin, hzed, hzrng ▸ hMsub⟩)
      have hlen_z : (z.toUltrapath hzfin).length = q.length := by
        rw [← (z.toUltrapath hzfin).edges_length, ← q.edges_length, hzed]
      let τ : ℕ → ℕ := Nat.nth (· ∈ {n : ℕ | N ≤ n ∧
        ∃ e : E, (y n).edgeAt? q.length = some e ∧ G.source e ∈ M})
      refine ⟨z, hzc, τ, Nat.nth_strictMono hS₂, ?_⟩
      rw [(G.hasBasis_nhds_of_isFin z hzfin).tendsto_right_iff]
      intro F _
      have hSF_fin : (⋃ f ∈ (F : Set E), {n : ℕ | (y n).edgeAt? q.length = some f}).Finite :=
        F.finite_toSet.biUnion fun f _ ↦ hIII f
      obtain ⟨K, hK⟩ := hSF_fin.bddAbove
      refine eventually_atTop.mpr ⟨K + 1, fun k hk ↦ ?_⟩
      have hmem : τ k ∈ {n : ℕ | N ≤ n ∧
          ∃ e : E, (y n).edgeAt? q.length = some e ∧ G.source e ∈ M} :=
        Nat.nth_mem_of_infinite hS₂ k
      obtain ⟨_, e, hedge, heM⟩ := hmem
      have hle_τ : K < τ k :=
        lt_of_lt_of_le (Nat.lt_of_succ_le hk) ((Nat.nth_strictMono hS₂).id_le k)
      have heF : e ∉ (F : Set E) := fun heF ↦ by
        have := hK (mem_biUnion heF hedge); omega
      refine (G.mem_puncturedCylinder_iff hzfin).mpr (Or.inr ⟨?_, e, ⟨?_, heF⟩, ?_⟩)
      · rw [hlen_z, hzed]; exact (G.mem_cylinder_length_le (hy (τ k))).2
      · rw [hzrng]; exact heM
      · rwa [hlen_z]

/-- Every cylinder `G.cylinder p` in a countable ultragraph with no sinks satisfying Condition
(RFUM) is compact. -/
theorem isCompact_cylinder [Countable V] [Countable E] (hns : G.HasNoSinks)
    (hrfum : G.SatisfiesRFUM) (p : G.Ultrapath) : IsCompact (G.cylinder p) := by
  classical
  have : Nonempty V := ⟨p.range_memSetAlg.nonempty.some⟩
  obtain ⟨pSeq, _, hpSeq⟩ := G.exists_bijective_simple_ultrapath hns
  let m : MetricSpace G.ShiftPoint := G.ultragraphMetricSpace pSeq
    (fun q hq ↦ let ⟨i, hi, _⟩ := hpSeq q hq; ⟨i, hi⟩) hns hrfum
  have hpm : @PseudoMetrizableSpace G.ShiftPoint G.instTopologicalSpaceShiftPoint :=
    ⟨⟨m.toUniformSpace, rfl,
      @EMetric.instIsCountablyGeneratedUniformity G.ShiftPoint m.toPseudoEMetricSpace⟩⟩
  refine @IsSeqCompact.isCompact G.ShiftPoint G.instTopologicalSpaceShiftPoint hpm _ ?_
  intro x hx
  by_contra hno
  let State (k : ℕ) := { s : G.Ultrapath × (ℕ → ℕ) //
    s.1.length = p.length + k ∧ G.cylinder s.1 ⊆ G.cylinder p ∧
    StrictMono s.2 ∧ ∀ n, x (s.2 n) ∈ G.cylinder s.1 }
  have hnext : ∀ (k : ℕ) (s : State k),
      ∃ (e : E) (he : G.source e ∈ s.val.1.range) (τ : ℕ → ℕ),
        StrictMono τ ∧ ∀ n, x (s.val.2 (τ n)) ∈ G.cylinder (s.val.1.appendEdge e he) := by
    intro k s
    rcases G.seqCompact_cylinder_dichotomy hns hrfum s.val.1 (x ∘ s.val.2) s.property.2.2.2 with
      ⟨z, hz, τ, hτ, ht⟩ | hstep
    · exact absurd ⟨z, s.property.2.1 hz, s.val.2 ∘ τ, s.property.2.2.1.comp hτ, ht⟩ hno
    · exact hstep
  let S : ∀ k : ℕ, State k := Nat.rec
    ⟨(p, id), rfl, Subset.rfl, strictMono_id, hx⟩
    fun k s ↦
      let e := Classical.choose (hnext k s)
      let he := Classical.choose (Classical.choose_spec (hnext k s))
      let τ := Classical.choose (Classical.choose_spec (Classical.choose_spec (hnext k s)))
      let hτ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hnext k s)))
      ⟨(s.val.1.appendEdge e he, s.val.2 ∘ τ),
        by rw [Ultrapath.appendEdge_length, s.property.1]; omega,
        (G.cylinder_appendEdge_subset s.val.1 e he).trans s.property.2.1,
        s.property.2.2.1.comp hτ.1, hτ.2⟩
  let q : ℕ → G.Ultrapath := fun k ↦ (S k).val.1
  let ι : ℕ → ℕ → ℕ := fun k ↦ (S k).val.2
  have hstep_prop : ∀ k : ℕ, ∃ (e : E) (he : G.source e ∈ (q k).range) (τ : ℕ → ℕ),
      StrictMono τ ∧ q (k + 1) = (q k).appendEdge e he ∧ ι (k + 1) = ι k ∘ τ := fun k ↦ by
    let hspec := hnext k (S k)
    exact ⟨Classical.choose hspec, Classical.choose (Classical.choose_spec hspec),
      Classical.choose (Classical.choose_spec (Classical.choose_spec hspec)),
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hspec))).1, rfl, rfl⟩
  choose e he τ hτ_mono hq_succ hι_succ using hstep_prop
  have hφ_mono : StrictMono (fun k ↦ ι k k) :=
    strictMono_nat_of_lt_succ fun k ↦ by
      have hlt : k < τ k (k + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) ((hτ_mono k).id_le _)
      change ι k k < ι (k + 1) (k + 1)
      rw [hι_succ k]
      exact (S k).property.2.2.1 hlt
  have hsub_chain : ∀ {k j}, k ≤ j → G.cylinder (q j) ⊆ G.cylinder (q k) := by
    intro k j hkj
    induction hkj with
    | refl => exact Subset.rfl
    | @step m _ ih =>
      refine Subset.trans ?_ ih
      rw [hq_succ m]
      exact G.cylinder_appendEdge_subset (q m) (e m) (he m)
  let eInf : G.InfPath := ⟨e, fun k ↦ by
    have hsrc := he (k + 1)
    rw [hq_succ k, Ultrapath.appendEdge_range] at hsrc
    exact hsrc⟩
  let γ : G.InfPath := G.appendInfPath p eInf (he 0)
  have hprefix_q : ∀ k : ℕ, (ShiftPoint.inf γ).prefixList (q k).length = (q k).edges := by
    intro k
    induction k with
    | zero => exact G.prefixList_appendInfPath p eInf (he 0)
    | succ k ih =>
      have hed_k : (ShiftPoint.inf γ).edgeAt? (q k).length = some (e k) := by
        simp only [ShiftPoint.edgeAt?_inf, γ, appendInfPath]
        have hlen_k : (q k).length = p.edges.length + k := by
          rw [p.edges_length]; exact (S k).property.1
        rw [dite_eq_right (by omega), hlen_k, Nat.add_sub_cancel_left]
      rw [hq_succ k, Ultrapath.appendEdge_length, Ultrapath.appendEdge_edges,
        ShiftPoint.prefixList_succ_eq hed_k, ih]
  have hγ_mem : ShiftPoint.inf γ ∈ G.cylinder p :=
    G.mem_cylinder_iff.mpr (Or.inr ⟨G.prefixList_appendInfPath p eInf (he 0), e 0, he 0,
      G.edgeAt?_appendInfPath p eInf (he 0)⟩)
  refine hno ⟨ShiftPoint.inf γ, hγ_mem, fun k ↦ ι k k, hφ_mono, ?_⟩
  rw [(G.hasBasis_nhds_inf γ).tendsto_right_iff]
  intro n _
  refine eventually_atTop.mpr ⟨n + 1, fun j hj ↦ ?_⟩
  rw [G.mem_cylinder_prefixPath_iff (ENat.natCast_lt_top n)]
  have hjmem : x (ι j j) ∈ G.cylinder (q (n + 1)) := hsub_chain hj ((S j).property.2.2.2 j)
  have hpre := (G.mem_cylinder_length_le hjmem).2
  have hle_n : n + 1 ≤ (q (n + 1)).length := by
    rw [(S (n + 1)).property.1]
    exact Nat.le_add_left _ _
  calc (x (ι j j)).prefixList (n + 1)
      = ((x (ι j j)).prefixList (q (n + 1)).length).take (n + 1) :=
        (ShiftPoint.prefixList_take _ hle_n).symm
    _ = (q (n + 1)).edges.take (n + 1) := by rw [hpre]
    _ = ((ShiftPoint.inf γ).prefixList (q (n + 1)).length).take (n + 1) := by rw [hprefix_q (n + 1)]
    _ = (ShiftPoint.inf γ).prefixList (n + 1) := ShiftPoint.prefixList_take _ hle_n

/-- Every punctured cylinder `G.puncturedCylinder x hx F` in a countable ultragraph with no sinks
satisfying Condition (RFUM) is compact. -/
theorem isCompact_puncturedCylinder [Countable V] [Countable E] (hns : G.HasNoSinks)
    (hrfum : G.SatisfiesRFUM) (x : G.ShiftPoint) (hx : x.IsFin) (F : Finset E) :
    IsCompact (G.puncturedCylinder x hx F) :=
  (G.isCompact_cylinder hns hrfum (x.toUltrapath hx)).of_isClosed_subset
    (G.isClosed_puncturedCylinder x hx F)
    (by rw [G.puncturedCylinder_eq_sdiff x hx F]; exact Set.sdiff_subset)

/-- For a countable ultragraph with no sinks satisfying Condition (RFUM), `G.ShiftPoint` is
locally compact. -/
theorem locallyCompactSpace_shiftPoint [Countable V] [Countable E] (hns : G.HasNoSinks)
    (hrfum : G.SatisfiesRFUM) : LocallyCompactSpace G.ShiftPoint := by
  refine LocallyCompactSpace.of_hasBasis
    (fun x ↦ G.isTopologicalBasis_cylinderBasis.nhds_hasBasis (a := x)) fun _ U ⟨hU, _⟩ ↦ ?_
  rcases hU with ⟨p, _, rfl⟩ | ⟨y, hy, F, rfl⟩
  · exact G.isCompact_cylinder hns hrfum p
  · exact G.isCompact_puncturedCylinder hns hrfum y hy F

end Compactness

/-! ### 3. Shift Map and Deaconu–Renault System -/

section ShiftDynamics

variable {V E : Type*} (G : Ultragraph V E)

/-- The domain `X_∞^{≥ 1}` of the one-sided shift map on `G.ShiftPoint`. -/
@[expose] def shiftDom : Set G.ShiftPoint := {x | 1 ≤ x.length}

theorem shiftDom_def : G.shiftDom = {x | 1 ≤ x.length} := rfl

@[simp, grind =]
theorem mem_shiftDom_iff {x : G.ShiftPoint} : x ∈ G.shiftDom ↔ 1 ≤ x.length := Iff.rfl

/-- The shift domain equals the union of all length-`1` edge cylinders
`G.cylinder (.ofEdge G e)`. -/
theorem shiftDom_eq_iUnion_ofEdge : G.shiftDom = ⋃ e : E, G.cylinder (Ultrapath.ofEdge G e) := by
  ext x
  simp only [mem_shiftDom_iff, mem_iUnion, G.mem_cylinder_ofEdge_iff]
  constructor
  · intro hx
    exact ShiftPoint.exists_edgeAt?_of_lt_length (lt_of_lt_of_le (by exact zero_lt_one) hx)
  · rintro ⟨e, he⟩
    have hlt := ShiftPoint.edgeAt?_eq_some_lt_length he
    cases hx : x.length with
    | top => exact le_top
    | coe n =>
      rw [hx, ENat.natCast_lt_natCast] at hlt
      exact ENat.natCast_le_natCast.mpr (Nat.succ_le_of_lt hlt)

/-- The shift domain `G.shiftDom` is open in `G.ShiftPoint`. -/
theorem isOpen_shiftDom : IsOpen G.shiftDom := by
  rw [G.shiftDom_eq_iUnion_ofEdge]
  exact isOpen_iUnion fun e ↦ G.isOpen_cylinder (Ultrapath.ofEdge G e)

/-- The one-sided shift map on `G.ShiftPoint`, dropping the first edge on paths of length `≥ 1`
and fixing length-`0` points. -/
@[expose] def shiftFun : G.ShiftPoint → G.ShiftPoint
  | .inf γ => .inf (G.infPathShift γ)
  | .finZero A hA => .finZero A hA
  | .finPos [_] _ _ A hA _ => .finZero A hA
  | .finPos (_ :: e₂ :: t) _ hpath A hA hsub =>
    .finPos (e₂ :: t) (List.cons_ne_nil _ _) (G.isPath_cons.mp hpath).1 A hA
      (by simpa [pathRange_def] using hsub)

@[simp, grind =]
theorem shiftFun_inf (γ : G.InfPath) : G.shiftFun (.inf γ) = .inf (G.infPathShift γ) := rfl

@[simp, grind =]
theorem shiftFun_finZero (A : Set V) (hA : G.IsMinInfEmitter A) :
    G.shiftFun (.finZero A hA) = .finZero A hA := rfl

@[simp, grind =]
theorem shiftFun_finPos_singleton (e : E) (hne : [e] ≠ []) (hpath : G.IsPath [e])
    (A : Set V) (hA : G.IsMinInfEmitter A) (hsub : A ⊆ G.pathRange [e] hne) :
    G.shiftFun (.finPos [e] hne hpath A hA hsub) = .finZero A hA := rfl

@[simp, grind =]
theorem shiftFun_finPos_cons_cons (e₁ e₂ : E) (t : List E) (hne : e₁ :: e₂ :: t ≠ [])
    (hpath : G.IsPath (e₁ :: e₂ :: t)) (A : Set V) (hA : G.IsMinInfEmitter A)
    (hsub : A ⊆ G.pathRange (e₁ :: e₂ :: t) hne) :
    G.shiftFun (.finPos (e₁ :: e₂ :: t) hne hpath A hA hsub) =
      .finPos (e₂ :: t) (List.cons_ne_nil _ _) (G.isPath_cons.mp hpath).1 A hA
        (by simpa [pathRange_def] using hsub) := rfl

@[simp, grind =]
theorem length_shiftFun (x : G.ShiftPoint) : (G.shiftFun x).length = x.length - 1 := by
  cases x with
  | inf _ => simp
  | finZero _ _ => simp
  | finPos α hne _ _ _ _ =>
    cases α with
    | nil => exact absurd rfl hne
    | cons _ t =>
      cases t with
      | nil => simp
      | cons _ _ =>
        simp only [shiftFun_finPos_cons_cons, ShiftPoint.length_finPos, List.length_cons]
        norm_cast

@[simp, grind =]
theorem edgeAt?_shiftFun (x : G.ShiftPoint) (i : ℕ) :
    (G.shiftFun x).edgeAt? i = x.edgeAt? (i + 1) := by
  cases x with
  | inf _ => rfl
  | finZero _ _ => rfl
  | finPos α hne _ _ _ _ =>
    cases α with
    | nil => exact absurd rfl hne
    | cons _ t => cases t with | nil => simp | cons _ _ => rfl

@[simp, grind =]
theorem prefixList_shiftFun (x : G.ShiftPoint) (n : ℕ) :
    (G.shiftFun x).prefixList n = (x.prefixList (n + 1)).tail := by
  cases x with
  | inf γ =>
    simp only [shiftFun_inf, ShiftPoint.prefixList_inf, infPathShift_val]
    rw [List.ofFn_succ]
    rfl
  | finZero _ _ => rfl
  | finPos α hne _ _ _ _ =>
    cases α with
    | nil => exact absurd rfl hne
    | cons _ t => cases t with | nil => simp | cons _ _ => simp [List.take_succ_cons]

/-- Local inverse to `G.shiftFun` on `G.cylinder (.zero (G.range e) (.range e))`, prepending edge
`e` when source/range compatibility holds and acting as the identity otherwise. -/
@[expose] noncomputable def consShift (e : E) (x : G.ShiftPoint) : G.ShiftPoint :=
  let _ := Classical.propDecidable
  match x with
  | .inf γ =>
    if h : G.source (γ.val 0) ∈ G.range e then .inf (G.infPathCons e γ h) else .inf γ
  | .finZero A hA =>
    if h : A ⊆ G.range e then
      .finPos [e] (List.cons_ne_nil _ _) (G.isPath_singleton e) A hA (by simpa using h)
    else .finZero A hA
  | .finPos α hne hpath A hA hsub =>
    if h : G.pathSource α hne ∈ G.range e then
      .finPos (e :: α) (List.cons_ne_nil _ _) (G.isPath_cons.mpr ⟨hpath, fun _ ↦ h⟩) A hA
        (by cases α with | nil => exact absurd rfl hne | cons _ _ => exact hsub)
    else .finPos α hne hpath A hA hsub

@[simp, grind =]
theorem consShift_inf {e : E} {γ : G.InfPath} (h : G.source (γ.val 0) ∈ G.range e) :
    G.consShift e (.inf γ) = .inf (G.infPathCons e γ h) := by
  let _ := Classical.propDecidable
  exact dite_eq_left h

@[simp, grind =]
theorem consShift_finZero {e : E} {A : Set V} {hA : G.IsMinInfEmitter A} (h : A ⊆ G.range e) :
    G.consShift e (.finZero A hA) =
      .finPos [e] (List.cons_ne_nil _ _) (G.isPath_singleton e) A hA (by simpa using h) := by
  let _ := Classical.propDecidable
  exact dite_eq_left h

@[simp, grind =]
theorem consShift_finPos {e : E} {α : List E} {hne : α ≠ []} {hpath : G.IsPath α}
    {A : Set V} {hA : G.IsMinInfEmitter A} {hsub : A ⊆ G.pathRange α hne}
    (h : G.pathSource α hne ∈ G.range e) :
    G.consShift e (.finPos α hne hpath A hA hsub) =
      .finPos (e :: α) (List.cons_ne_nil _ _) (G.isPath_cons.mpr ⟨hpath, fun _ ↦ h⟩) A hA
        (by cases α with | nil => exact absurd rfl hne | cons _ _ => exact hsub) := by
  let _ := Classical.propDecidable
  exact dite_eq_left h

private lemma subset_pathRange_cons {A : Set V} {e : E} {α : List E} (hne : α ≠ [])
    (h : A ⊆ G.pathRange α hne) : A ⊆ G.pathRange (e :: α) (List.cons_ne_nil _ _) := by
  cases α with
  | nil => exact absurd rfl hne
  | cons _ _ => exact h

private lemma shiftFun_mem_cylinder_zero {e : E} {x : G.ShiftPoint}
    (hx : x ∈ G.cylinder (Ultrapath.ofEdge G e)) :
    G.shiftFun x ∈ G.cylinder (.zero (G.range e) (.range e)) := by
  rw [G.mem_cylinder_ofEdge_iff] at hx
  cases x with
  | inf γ =>
    simp only [ShiftPoint.edgeAt?_inf, Option.some.injEq] at hx
    simpa [hx] using γ.property 0
  | finZero _ _ => simp at hx
  | finPos α hne hpath A hA hsub =>
    cases α with
    | nil => exact absurd rfl hne
    | cons _ t =>
      simp only [ShiftPoint.edgeAt?_finPos, List.getElem?_cons_zero, Option.some.injEq] at hx
      cases t with
      | nil => simpa [hx] using hsub
      | cons _ _ => simpa [hx, pathSource_def] using hpath 0 (by simp)

private lemma consShift_mem_cylinder_ofEdge {e : E} {y : G.ShiftPoint}
    (hy : y ∈ G.cylinder (.zero (G.range e) (.range e))) :
    G.consShift e y ∈ G.cylinder (Ultrapath.ofEdge G e) := by
  rw [G.mem_cylinder_ofEdge_iff]
  cases y with
  | inf _ => rw [G.consShift_inf hy]; rfl
  | finZero _ _ => rw [G.consShift_finZero hy]; rfl
  | finPos _ _ _ _ _ _ => rw [G.consShift_finPos hy]; rfl

private lemma consShift_shiftFun_of_mem {e : E} {x : G.ShiftPoint}
    (hx : x ∈ G.cylinder (Ultrapath.ofEdge G e)) : G.consShift e (G.shiftFun x) = x := by
  have hzero := G.shiftFun_mem_cylinder_zero hx
  rw [G.mem_cylinder_ofEdge_iff] at hx
  cases x with
  | inf γ =>
    simp only [ShiftPoint.edgeAt?_inf, Option.some.injEq] at hx
    rw [shiftFun_inf, G.consShift_inf (by simpa using hzero)]
    congr 1; ext i; cases i with | zero => exact hx.symm | succ _ => rfl
  | finZero _ _ => simp at hx
  | finPos α hne hpath A hA hsub =>
    cases α with
    | nil => exact absurd rfl hne
    | cons _ t =>
      simp only [ShiftPoint.edgeAt?_finPos, List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      cases t with
      | nil => rw [shiftFun_finPos_singleton, G.consShift_finZero (by simpa using hzero)]
      | cons _ _ => rw [shiftFun_finPos_cons_cons, G.consShift_finPos (by simpa using hzero)]

private lemma shiftFun_consShift_of_mem {e : E} {y : G.ShiftPoint}
    (hy : y ∈ G.cylinder (.zero (G.range e) (.range e))) : G.shiftFun (G.consShift e y) = y := by
  cases y with
  | inf _ => rw [G.consShift_inf hy, shiftFun_inf]; congr 1
  | finZero _ _ => rw [G.consShift_finZero hy, shiftFun_finPos_singleton]
  | finPos α hne _ _ _ _ =>
    cases α with
    | nil => exact absurd rfl hne
    | cons _ _ => rw [G.consShift_finPos hy]; rfl

private lemma consShift_edgeAt?_zero {e : E} {y : G.ShiftPoint}
    (hy : y ∈ G.cylinder (.zero (G.range e) (.range e))) :
    (G.consShift e y).edgeAt? 0 = some e :=
  G.mem_cylinder_ofEdge_iff.mp (G.consShift_mem_cylinder_ofEdge hy)

private lemma consShift_edgeAt?_succ {e : E} {y : G.ShiftPoint}
    (hy : y ∈ G.cylinder (.zero (G.range e) (.range e))) (i : ℕ) :
    (G.consShift e y).edgeAt? (i + 1) = y.edgeAt? i := by
  rw [← G.edgeAt?_shiftFun, G.shiftFun_consShift_of_mem hy]

private lemma consShift_prefixList_succ {e : E} {y : G.ShiftPoint}
    (hy : y ∈ G.cylinder (.zero (G.range e) (.range e))) (n : ℕ) :
    (G.consShift e y).prefixList (n + 1) = e :: y.prefixList n := by
  cases y with
  | inf _ => rw [G.consShift_inf hy, ShiftPoint.prefixList_inf, List.ofFn_succ]; rfl
  | finZero _ _ => rw [G.consShift_finZero hy]; simp
  | finPos _ _ _ _ _ _ => rw [G.consShift_finPos hy]; simp [List.take_succ_cons]

private lemma consShift_isFin_of_mem {e : E} {y : G.ShiftPoint}
    (hy : y ∈ G.cylinder (.zero (G.range e) (.range e))) :
    (G.consShift e y).IsFin ↔ y.IsFin := by
  cases y with
  | inf _ => rw [G.consShift_inf hy]; rfl
  | finZero _ _ => simp [G.consShift_finZero hy]
  | finPos _ _ _ _ _ _ => simp [G.consShift_finPos hy]

private lemma toUltrapath_consShift_edges {e : E} {y : G.ShiftPoint}
    (hy : y ∈ G.cylinder (.zero (G.range e) (.range e))) (hyc : (G.consShift e y).IsFin)
    (hy₀ : y.IsFin) :
    ((G.consShift e y).toUltrapath hyc).edges = e :: (y.toUltrapath hy₀).edges := by
  cases y with
  | inf _ => simp at hy₀
  | finZero _ _ => simp [G.consShift_finZero hy]
  | finPos _ _ _ _ _ _ => simp [G.consShift_finPos hy]

private lemma toUltrapath_consShift_range {e : E} {y : G.ShiftPoint}
    (hy : y ∈ G.cylinder (.zero (G.range e) (.range e))) (hyc : (G.consShift e y).IsFin)
    (hy₀ : y.IsFin) :
    ((G.consShift e y).toUltrapath hyc).range = (y.toUltrapath hy₀).range := by
  cases y with
  | inf _ => simp at hy₀
  | finZero _ _ => simp [G.consShift_finZero hy]
  | finPos _ _ _ _ _ _ => simp [G.consShift_finPos hy]

private lemma consShift_mem_cylinder_cons {e : E} {β : List E} (hne : β ≠ [])
    (hpath : G.IsPath β) {B : Set V} (hB : G.MemSetAlg B) (hsub : B ⊆ G.pathRange β hne)
    (hsrc : G.source (β.head hne) ∈ G.range e) {y : G.ShiftPoint}
    (hy : y ∈ G.cylinder (.zero (G.range e) (.range e))) :
    G.consShift e y ∈ G.cylinder (.pos (e :: β) (List.cons_ne_nil _ _)
        (G.isPath_cons.mpr ⟨hpath, fun _ ↦ hsrc⟩) B hB (G.subset_pathRange_cons hne hsub)) ↔
      y ∈ G.cylinder (.pos β hne hpath B hB hsub) := by
  rw [G.mem_cylinder_iff, G.mem_cylinder_iff]
  simp only [Ultrapath.edges_pos, Ultrapath.range_pos, Ultrapath.length_pos, List.length_cons]
  constructor
  · rintro (⟨hcfin, hed, hr⟩ | ⟨hpre, f, hf, hedge⟩)
    · have hyfin := (G.consShift_isFin_of_mem hy).mp hcfin
      rw [G.toUltrapath_consShift_edges hy hcfin hyfin] at hed
      rw [G.toUltrapath_consShift_range hy hcfin hyfin] at hr
      exact Or.inl ⟨hyfin, (List.cons.inj hed).2, hr⟩
    · rw [G.consShift_prefixList_succ hy] at hpre
      exact Or.inr ⟨(List.cons.inj hpre).2, f, hf, (G.consShift_edgeAt?_succ hy _).symm.trans hedge⟩
  · rintro (⟨hyfin, hed, hr⟩ | ⟨hpre, f, hf, hedge⟩)
    · have hcfin := (G.consShift_isFin_of_mem hy).mpr hyfin
      refine Or.inl ⟨hcfin, ?_, ?_⟩
      · rw [G.toUltrapath_consShift_edges hy hcfin hyfin, hed]
      · rw [G.toUltrapath_consShift_range hy hcfin hyfin]; exact hr
    · refine Or.inr ⟨?_, f, hf, ?_⟩
      · rw [G.consShift_prefixList_succ hy, hpre]
      · rw [G.consShift_edgeAt?_succ hy]; exact hedge

private lemma consShift_mem_puncturedCylinder_cons {e : E} {β : List E} (hne : β ≠ [])
    (hpath : G.IsPath β) {M : Set V} (hM : G.IsMinInfEmitter M)
    (hsub : M ⊆ G.pathRange β hne) (hsrc : G.source (β.head hne) ∈ G.range e)
    (F : Finset E) {y : G.ShiftPoint} (hy : y ∈ G.cylinder (.zero (G.range e) (.range e))) :
    G.consShift e y ∈ G.puncturedCylinder
        (.finPos (e :: β) (List.cons_ne_nil _ _) (G.isPath_cons.mpr ⟨hpath, fun _ ↦ hsrc⟩) M hM
          (G.subset_pathRange_cons hne hsub))
        (by simp) F ↔
      y ∈ G.puncturedCylinder (.finPos β hne hpath M hM hsub) (by simp) F := by
  let w : G.ShiftPoint := .finPos β hne hpath M hM hsub
  let w' : G.ShiftPoint := .finPos (e :: β) (List.cons_ne_nil _ _)
    (G.isPath_cons.mpr ⟨hpath, fun _ ↦ hsrc⟩) M hM (G.subset_pathRange_cons hne hsub)
  rw [G.mem_puncturedCylinder_iff, G.mem_puncturedCylinder_iff]
  simp only [ShiftPoint.toUltrapath_finPos, Ultrapath.length_pos, Ultrapath.edges_pos,
    Ultrapath.range_pos, List.length_cons]
  have heqw : G.consShift e y = w' ↔ y = w :=
    ⟨fun h ↦ by
      have hsh := congrArg G.shiftFun h
      rw [G.shiftFun_consShift_of_mem hy] at hsh
      exact hsh.trans (by cases β with | nil => exact absurd rfl hne | cons _ _ => rfl),
    fun h ↦ h ▸ G.consShift_finPos hsrc⟩
  constructor
  · rintro (heq | ⟨hpre, f, hf, hedge⟩)
    · exact Or.inl (heqw.mp heq)
    · rw [G.consShift_prefixList_succ hy] at hpre
      exact Or.inr ⟨(List.cons.inj hpre).2, f, hf, (G.consShift_edgeAt?_succ hy _).symm.trans hedge⟩
  · rintro (heq | ⟨hpre, f, hf, hedge⟩)
    · exact Or.inl (heqw.mpr heq)
    · refine Or.inr ⟨?_, f, hf, ?_⟩
      · rw [G.consShift_prefixList_succ hy, hpre]
      · rw [G.consShift_edgeAt?_succ hy]; exact hedge

private lemma consShift_mem_puncturedCylinder_singleton {e : E} {M : Set V}
    (hM : G.IsMinInfEmitter M) (hsub : M ⊆ G.range e) (F : Finset E) {y : G.ShiftPoint}
    (hy : y ∈ G.cylinder (.zero (G.range e) (.range e))) :
    G.consShift e y ∈ G.puncturedCylinder
        (.finPos [e] (List.cons_ne_nil _ _) (G.isPath_singleton e) M hM (by simpa using hsub))
        (by simp) F ↔
      y ∈ G.puncturedCylinder (.finZero M hM) (by simp) F := by
  let w : G.ShiftPoint := .finZero M hM
  let w' : G.ShiftPoint := .finPos [e] (List.cons_ne_nil _ _) (G.isPath_singleton e) M hM
    (by simpa using hsub)
  rw [G.mem_puncturedCylinder_iff, G.mem_puncturedCylinder_iff]
  simp only [ShiftPoint.toUltrapath_finPos, Ultrapath.length_pos, Ultrapath.edges_pos,
    Ultrapath.range_pos, List.length_singleton, ShiftPoint.toUltrapath_finZero,
    Ultrapath.length_zero, Ultrapath.edges_zero, Ultrapath.range_zero]
  have heqw : G.consShift e y = w' ↔ y = w :=
    ⟨fun h ↦ by
      have hsh := congrArg G.shiftFun h
      rw [G.shiftFun_consShift_of_mem hy] at hsh
      exact hsh,
    fun h ↦ h ▸ G.consShift_finZero hsub⟩
  constructor
  · rintro (heq | ⟨_, f, hf, hedge⟩)
    · exact Or.inl (heqw.mp heq)
    · exact Or.inr ⟨ShiftPoint.prefixList_zero y, f, hf,
        (G.consShift_edgeAt?_succ hy 0).symm.trans hedge⟩
  · rintro (heq | ⟨_, f, hf, hedge⟩)
    · exact Or.inl (heqw.mpr heq)
    · refine Or.inr ⟨?_, f, hf, ?_⟩
      · simpa using G.consShift_prefixList_succ hy 0
      · rw [G.consShift_edgeAt?_succ hy 0]; exact hedge

private lemma isOpen_biUnion_finset_prop {α : Type*} [TopologicalSpace α] {ι : Type*}
    (s : Finset ι) {P : ι → Prop} (f : ∀ i : ι, P i → Set α)
    (hf : ∀ (i : ι) (hi : P i), IsOpen (f i hi)) :
    IsOpen (⋃ (i ∈ s) (hi : P i), f i hi) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    have hEq : (⋃ (i ∈ insert a s) (hi : P i), f i hi) =
        (⋃ hi : P a, f a hi) ∪ ⋃ (i ∈ s) (hi : P i), f i hi := by
      ext x; simp only [Finset.mem_insert, mem_union, mem_iUnion, exists_prop]
      exact ⟨fun ⟨i, hi, hp, hx⟩ ↦ hi.elim (fun hia ↦ Or.inl ⟨hia ▸ hp, hia ▸ hx⟩)
          fun his ↦ Or.inr ⟨i, his, hp, hx⟩,
        fun h ↦ h.elim (fun ⟨hp, hx⟩ ↦ ⟨a, Or.inl rfl, hp, hx⟩)
          fun ⟨i, his, hp, hx⟩ ↦ ⟨i, Or.inr his, hp, hx⟩⟩
    rw [hEq]
    exact (isOpen_iUnion fun hp ↦ hf a hp).union ih

private lemma source_of_mem_zero_edgeAt? {e f : E} {y : G.ShiftPoint}
    (hy : y ∈ G.cylinder (.zero (G.range e) (.range e))) (h0 : y.edgeAt? 0 = some f) :
    G.source f ∈ G.range e := by
  cases y with
  | inf γ => simp only [ShiftPoint.edgeAt?_inf, Option.some.injEq] at h0; exact h0 ▸ hy
  | finZero _ _ => simp at h0
  | finPos α hneα _ _ _ _ =>
    have hpos : 0 < α.length := List.length_pos_of_ne_nil hneα
    simp only [ShiftPoint.edgeAt?_finPos, List.getElem?_eq_getElem hpos, Option.some.injEq] at h0
    simpa [mem_cylinder_zero_finPos, pathSource_def, List.head_eq_getElem_zero, h0] using hy

private lemma source_head_mem_range_of_mem_zero {e : E} {y : G.ShiftPoint}
    (hy : y ∈ G.cylinder (.zero (G.range e) (.range e))) {β : List E} (hne : β ≠ [])
    (hpre : y.prefixList β.length = β) : G.source (β.head hne) ∈ G.range e :=
  G.source_of_mem_zero_edgeAt? hy <| by
    rw [← ShiftPoint.prefixList_getElem? y (List.length_pos_of_ne_nil hne), hpre,
      List.head_eq_getElem_zero, List.getElem?_eq_getElem]

private lemma edgeAt?_zero_of_prefixList_cons {x : G.ShiftPoint} {n : ℕ} {e : E} {l : List E}
    (h : x.prefixList (n + 1) = e :: l) : x.edgeAt? 0 = some e := by
  rw [← ShiftPoint.prefixList_getElem? x (n := n + 1) (Nat.zero_lt_succ n), h]; rfl

private lemma mem_cylinder_ofEdge_appendEdge_iff {e f : E} (hf : G.source f ∈ G.range e)
    {x : G.ShiftPoint} :
    x ∈ G.cylinder ((Ultrapath.ofEdge G e).appendEdge f hf) ↔
      x.edgeAt? 0 = some e ∧ x.edgeAt? 1 = some f := by
  rw [G.mem_cylinder_appendEdge_iff (p := Ultrapath.ofEdge G e) hf,
    Ultrapath.ofEdge_length, Ultrapath.ofEdge_edges]
  refine and_congr_left fun hx1 ↦ ⟨fun hpre ↦ G.edgeAt?_zero_of_prefixList_cons hpre, fun h0 ↦ ?_⟩
  have hlt := ShiftPoint.edgeAt?_eq_some_lt_length hx1
  have hle : (1 : ℕ∞) ≤ x.length := by
    cases hx : x.length with
    | top => exact le_top
    | coe _ => rw [hx] at hlt; norm_cast at hlt ⊢; omega
  refine List.ext_getElem (by rw [ShiftPoint.prefixList_length hle]; simp) fun i hi1 hi2 ↦ ?_
  have hi0 : i = 0 := Nat.lt_one_iff.mp (by simpa using hi2)
  subst hi0
  have hg := ShiftPoint.prefixList_getElem? x (n := 1) (Nat.zero_lt_succ 0)
  rw [List.getElem?_eq_getElem hi1, h0] at hg
  exact Option.some.inj hg

private lemma isOpen_preimage_shiftFun_punctured_finZero (hns : G.HasNoSinks)
    (hrfum : G.SatisfiesRFUM) (e : E) (M : Set V) (hM : G.IsMinInfEmitter M)
    (hw : (ShiftPoint.finZero M hM).IsFin) (F : Finset E) :
    IsOpen (G.shiftFun ⁻¹' G.puncturedCylinder (.finZero M hM) hw F ∩
      G.cylinder (Ultrapath.ofEdge G e)) := by
  classical
  by_cases hsub : M ⊆ G.range e
  · let w' : G.ShiftPoint := .finPos [e] (List.cons_ne_nil _ _) (G.isPath_singleton e)
      M hM (by simpa using hsub)
    have hw' : w'.IsFin := ShiftPoint.isFin_finPos
    have hEq : G.shiftFun ⁻¹' G.puncturedCylinder (.finZero M hM) hw F ∩
        G.cylinder (Ultrapath.ofEdge G e) = G.puncturedCylinder w' hw' F := by
      ext x
      refine ⟨fun ⟨hx, hxe⟩ ↦ ?_, fun hxw ↦ ?_⟩
      · have hiff := G.consShift_mem_puncturedCylinder_singleton hM hsub F
          (G.shiftFun_mem_cylinder_zero hxe)
        rw [G.consShift_shiftFun_of_mem hxe] at hiff
        exact hiff.mpr hx
      · have hxe : x ∈ G.cylinder (Ultrapath.ofEdge G e) := by
          rw [G.mem_cylinder_ofEdge_iff]
          rcases (G.mem_puncturedCylinder_iff hw').mp hxw with rfl | ⟨hpre, _⟩
          · rfl
          · exact G.edgeAt?_zero_of_prefixList_cons (n := 0) (l := []) hpre
        have hiff := G.consShift_mem_puncturedCylinder_singleton hM hsub F
          (G.shiftFun_mem_cylinder_zero hxe)
        rw [G.consShift_shiftFun_of_mem hxe] at hiff
        exact ⟨hiff.mp hxw, hxe⟩
    rw [hEq]; exact G.isOpen_puncturedCylinder w' hw' F
  · obtain ⟨⟨F_e, J_e⟩, ⟨hFe, hJe, _, hEqRange⟩, _⟩ :=
      G.existsUnique_rfum_decomp hns hrfum (.range e)
    have hfin_emit : (G.emitted (M ∩ G.range e) \ (F : Set E)).Finite := by
      have hsub_u : G.emitted (M ∩ G.range e) ⊆ G.emitted (F_e : Set V) ∪
          ⋃ N ∈ (J_e : Set (Set V)), G.emitted (M ∩ N) := by
        intro f hf
        rcases hEqRange ▸ hf.2 with hv | hU
        · exact Or.inl hv
        · rw [mem_iUnion₂] at hU; obtain ⟨N, hNJ, hN⟩ := hU
          exact Or.inr (mem_biUnion hNJ ⟨hf.1, hN⟩)
      have hfinF : (G.emitted (F_e : Set V)).Finite := by
        rw [show G.emitted (F_e : Set V) = ⋃ v ∈ (F_e : Set V), G.emitted {v} by ext f; simp]
        exact F_e.finite_toSet.biUnion hFe
      have hfinJ : (⋃ N ∈ (J_e : Set (Set V)), G.emitted (M ∩ N)).Finite :=
        J_e.finite_toSet.biUnion fun N hNJ ↦ by
          have hneMN : M ≠ N := fun heq ↦ hsub fun v hv ↦ by
            rw [heq] at hv; rw [hEqRange]; exact Or.inr (mem_biUnion hNJ hv)
          exact (hM.inter_finite hns (hJe N hNJ) hneMN).2
      exact ((hfinF.union hfinJ).subset hsub_u).sdiff
    let E₀ : Finset E := hfin_emit.toFinset
    have hEq : G.shiftFun ⁻¹' G.puncturedCylinder (.finZero M hM) hw F ∩
        G.cylinder (Ultrapath.ofEdge G e) =
        ⋃ (f ∈ E₀) (hf : G.source f ∈ G.range e),
          G.cylinder ((Ultrapath.ofEdge G e).appendEdge f hf) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, G.mem_puncturedCylinder_iff hw,
        G.mem_cylinder_ofEdge_iff, mem_iUnion, exists_prop, G.mem_cylinder_ofEdge_appendEdge_iff]
      constructor
      · rintro ⟨hx, hxe⟩
        have hzero := G.shiftFun_mem_cylinder_zero (G.mem_cylinder_ofEdge_iff.mpr hxe)
        rcases hx with heq | ⟨_, f, hf, hedge⟩
        · exact absurd (by simpa [heq] using hzero) hsub
        · have hsrcf : G.source f ∈ G.range e :=
            G.source_of_mem_zero_edgeAt? hzero (by simpa using hedge)
          refine ⟨f, hfin_emit.mem_toFinset.mpr ⟨⟨hf.1, hsrcf⟩, hf.2⟩, hsrcf, hxe, ?_⟩
          simpa [G.edgeAt?_shiftFun] using hedge
      · rintro ⟨f, hfE₀, _, hxe, hedge⟩
        have hf' := hfin_emit.mem_toFinset.mp hfE₀
        refine ⟨Or.inr ⟨ShiftPoint.prefixList_zero _, f, ⟨hf'.1.1, hf'.2⟩, ?_⟩, hxe⟩
        simpa [G.edgeAt?_shiftFun] using hedge
    rw [hEq]; exact isOpen_biUnion_finset_prop E₀ _ fun _ _ ↦ G.isOpen_cylinder _

private lemma continuousOn_shiftFun_cylinder_ofEdge (hns : G.HasNoSinks) (hrfum : G.SatisfiesRFUM)
    (e : E) : ContinuousOn G.shiftFun (G.cylinder (Ultrapath.ofEdge G e)) := by
  classical
  rw [G.isTopologicalBasis_cylinderBasis.continuousOn_iff]
  intro U hU
  refine ⟨G.shiftFun ⁻¹' U ∩ G.cylinder (Ultrapath.ofEdge G e), ?_, by ext x; simp⟩
  rcases hU with ⟨p, hp_len, rfl⟩ | ⟨w, hw, F, rfl⟩
  · cases p with
    | zero _ _ => simp at hp_len
    | pos β hne hpath B hB hsub =>
      by_cases hsrc : G.source (β.head hne) ∈ G.range e
      · let q : G.Ultrapath := .pos (e :: β) (List.cons_ne_nil _ _)
          (G.isPath_cons.mpr ⟨hpath, fun _ ↦ hsrc⟩) B hB (G.subset_pathRange_cons hne hsub)
        have hEq : G.shiftFun ⁻¹' G.cylinder (.pos β hne hpath B hB hsub) ∩
            G.cylinder (Ultrapath.ofEdge G e) = G.cylinder q := by
          ext x
          refine ⟨fun ⟨hxsh, hxe⟩ ↦ ?_, fun hxq ↦ ?_⟩
          · have hiff := G.consShift_mem_cylinder_cons hne hpath hB hsub hsrc
              (G.shiftFun_mem_cylinder_zero hxe)
            rw [G.consShift_shiftFun_of_mem hxe] at hiff
            exact hiff.mpr hxsh
          · have hxe : x ∈ G.cylinder (Ultrapath.ofEdge G e) :=
              G.mem_cylinder_ofEdge_iff.mpr (G.edgeAt?_zero_of_prefixList_cons
                (n := β.length) (l := β) (G.mem_cylinder_length_le hxq).2)
            have hiff := G.consShift_mem_cylinder_cons hne hpath hB hsub hsrc
              (G.shiftFun_mem_cylinder_zero hxe)
            rw [G.consShift_shiftFun_of_mem hxe] at hiff
            exact ⟨hiff.mp hxq, hxe⟩
        rw [hEq]; exact G.isOpen_cylinder q
      · have hEq : G.shiftFun ⁻¹' G.cylinder (.pos β hne hpath B hB hsub) ∩
            G.cylinder (Ultrapath.ofEdge G e) = ∅ := by
          ext x; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
          intro hxsh hxe
          exact hsrc (G.source_head_mem_range_of_mem_zero (G.shiftFun_mem_cylinder_zero hxe) hne
            (G.mem_cylinder_length_le hxsh).2)
        rw [hEq]; exact isOpen_empty
  · cases w with
    | inf _ => simp at hw
    | finZero M hM => exact G.isOpen_preimage_shiftFun_punctured_finZero hns hrfum e M hM hw F
    | finPos β hne hpath M hM hsub =>
      by_cases hsrc : G.source (β.head hne) ∈ G.range e
      · let w' : G.ShiftPoint := .finPos (e :: β) (List.cons_ne_nil _ _)
          (G.isPath_cons.mpr ⟨hpath, fun _ ↦ hsrc⟩) M hM (G.subset_pathRange_cons hne hsub)
        have hw' : w'.IsFin := ShiftPoint.isFin_finPos
        have hEq : G.shiftFun ⁻¹' G.puncturedCylinder (.finPos β hne hpath M hM hsub) hw F ∩
            G.cylinder (Ultrapath.ofEdge G e) = G.puncturedCylinder w' hw' F := by
          ext x
          refine ⟨fun ⟨hx, hxe⟩ ↦ ?_, fun hxw ↦ ?_⟩
          · have hiff := G.consShift_mem_puncturedCylinder_cons hne hpath hM hsub hsrc F
              (G.shiftFun_mem_cylinder_zero hxe)
            rw [G.consShift_shiftFun_of_mem hxe] at hiff
            exact hiff.mpr hx
          · have hxe : x ∈ G.cylinder (Ultrapath.ofEdge G e) := by
              rw [G.mem_cylinder_ofEdge_iff]
              rcases (G.mem_puncturedCylinder_iff hw').mp hxw with rfl | ⟨hpre, _⟩
              · rfl
              · exact G.edgeAt?_zero_of_prefixList_cons (n := β.length) (l := β) hpre
            have hiff := G.consShift_mem_puncturedCylinder_cons hne hpath hM hsub hsrc F
              (G.shiftFun_mem_cylinder_zero hxe)
            rw [G.consShift_shiftFun_of_mem hxe] at hiff
            exact ⟨hiff.mp hxw, hxe⟩
        rw [hEq]; exact G.isOpen_puncturedCylinder w' hw' F
      · have hEq : G.shiftFun ⁻¹' G.puncturedCylinder (.finPos β hne hpath M hM hsub) hw F ∩
            G.cylinder (Ultrapath.ofEdge G e) = ∅ := by
          ext x; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
          intro hx hxe
          have hzero := G.shiftFun_mem_cylinder_zero hxe
          rcases (G.mem_puncturedCylinder_iff hw).mp hx with heq | ⟨hpre, _⟩
          · exact hsrc (G.source_head_mem_range_of_mem_zero hzero hne (by rw [heq]; simp))
          · exact hsrc (G.source_head_mem_range_of_mem_zero hzero hne (by simpa using hpre))
        rw [hEq]; exact isOpen_empty

private lemma continuousOn_consShift_cylinder_zero (e : E) :
    ContinuousOn (G.consShift e) (G.cylinder (.zero (G.range e) (.range e))) := by
  classical
  rw [G.isTopologicalBasis_cylinderBasis.continuousOn_iff]
  intro U hU
  refine ⟨G.consShift e ⁻¹' U ∩ G.cylinder (.zero (G.range e) (.range e)), ?_, by ext x; simp⟩
  rcases hU with ⟨p, hp_len, rfl⟩ | ⟨w, hw, F, rfl⟩
  · cases p with
    | zero _ _ => simp at hp_len
    | pos β hne hpath B hB hsub =>
      cases β with
      | nil => exact absurd rfl hne
      | cons b t =>
        by_cases hbe : b = e
        · subst hbe
          cases t with
          | nil =>
            have hEq : G.consShift b ⁻¹' G.cylinder (.pos [b] hne hpath B hB hsub) ∩
                G.cylinder (.zero (G.range b) (.range b)) =
                G.cylinder (.zero B hB) ∩ G.cylinder (.zero (G.range b) (.range b)) := by
              ext y; simp only [mem_inter_iff, mem_preimage]
              refine and_congr_left fun hy ↦ ?_
              cases y with
              | inf γ =>
                have hy' : G.source (γ.val 0) ∈ G.range b := hy
                rw [G.consShift_inf hy', mem_cylinder_pos_inf, mem_cylinder_zero_inf]
                simp only [List.length_singleton, List.ofFn_succ, List.ofFn_zero,
                  Fin.isValue, Fin.val_zero]
                rw [G.infPathCons_zero, G.infPathCons_succ b γ hy' 0]
                simp
              | finZero A hA =>
                rw [G.consShift_finZero hy, mem_cylinder_pos_finPos, mem_cylinder_zero_finZero]
                simp
              | finPos α hneα hpathα A hA hsubα =>
                rw [G.consShift_finPos hy, mem_cylinder_pos_finPos, mem_cylinder_zero_finPos]
                have hpos : 0 < α.length := List.length_pos_of_ne_nil hneα
                simp [hneα, pathSource_def, List.head_eq_getElem_zero, hpos]
            rw [hEq]; exact (G.isOpen_cylinder _).inter (G.isOpen_cylinder _)
          | cons b' t' =>
            have hsrc : G.source ((b' :: t').head (List.cons_ne_nil _ _)) ∈ G.range b := by
              simpa using hpath 0 (by simp)
            have hBsub : B ⊆ G.pathRange (b' :: t') (List.cons_ne_nil _ _) := by
              simpa [pathRange_def] using hsub
            let q : G.Ultrapath := .pos (b' :: t') (List.cons_ne_nil _ _)
              (G.isPath_cons.mp hpath).1 B hB hBsub
            have hEq : G.consShift b ⁻¹' G.cylinder (.pos (b :: b' :: t') hne hpath B hB hsub) ∩
                G.cylinder (.zero (G.range b) (.range b)) =
                G.cylinder q ∩ G.cylinder (.zero (G.range b) (.range b)) := by
              ext y; simp only [mem_inter_iff, mem_preimage]
              exact and_congr_left fun hy ↦
                G.consShift_mem_cylinder_cons (List.cons_ne_nil _ _)
                  (G.isPath_cons.mp hpath).1 hB hBsub hsrc hy
            rw [hEq]; exact (G.isOpen_cylinder q).inter (G.isOpen_cylinder _)
        · have hEq : G.consShift e ⁻¹' G.cylinder (.pos (b :: t) hne hpath B hB hsub) ∩
              G.cylinder (.zero (G.range e) (.range e)) = ∅ := by
            ext y; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
            intro hyc hy
            have h0' := G.edgeAt?_zero_of_prefixList_cons (n := t.length) (l := t)
              (G.mem_cylinder_length_le hyc).2
            exact hbe (Option.some.inj (h0'.symm.trans (G.consShift_edgeAt?_zero hy)))
          rw [hEq]; exact isOpen_empty
  · cases w with
    | inf _ => simp at hw
    | finZero M hM =>
      by_cases heM : e ∈ G.emitted M \ (F : Set E)
      · have hEq : G.consShift e ⁻¹' G.puncturedCylinder (.finZero M hM) hw F ∩
            G.cylinder (.zero (G.range e) (.range e)) =
            G.cylinder (.zero (G.range e) (.range e)) := by
          refine inter_eq_right.mpr fun y hy ↦ (G.mem_puncturedCylinder_iff hw).mpr ?_
          exact Or.inr ⟨ShiftPoint.prefixList_zero _, e, heM, G.consShift_edgeAt?_zero hy⟩
        rw [hEq]; exact G.isOpen_cylinder _
      · have hEq : G.consShift e ⁻¹' G.puncturedCylinder (.finZero M hM) hw F ∩
            G.cylinder (.zero (G.range e) (.range e)) = ∅ := by
          ext y; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
          intro hyc hy
          rcases (G.mem_puncturedCylinder_iff hw).mp hyc with heq | ⟨_, f, hf, hedge⟩
          · have h0 := G.consShift_edgeAt?_zero hy; rw [heq] at h0; simp at h0
          · exact heM (Option.some.inj (hedge.symm.trans (G.consShift_edgeAt?_zero hy)) ▸ hf)
        rw [hEq]; exact isOpen_empty
    | finPos β hne hpath M hM hsub =>
      cases β with
      | nil => exact absurd rfl hne
      | cons b t =>
        by_cases hbe : b = e
        · subst hbe
          cases t with
          | nil =>
            have hMsub : M ⊆ G.range b := by simpa using hsub
            have hEq : G.consShift b ⁻¹' G.puncturedCylinder (.finPos [b] hne hpath M hM hsub)
                hw F ∩ G.cylinder (.zero (G.range b) (.range b)) =
                G.puncturedCylinder (.finZero M hM) (by simp) F ∩
                  G.cylinder (.zero (G.range b) (.range b)) := by
              ext y; simp only [mem_inter_iff, mem_preimage]
              exact and_congr_left fun hy ↦
                G.consShift_mem_puncturedCylinder_singleton hM hMsub F hy
            rw [hEq]; exact (G.isOpen_puncturedCylinder _ _ _).inter (G.isOpen_cylinder _)
          | cons b' t' =>
            have hsrc : G.source ((b' :: t').head (List.cons_ne_nil _ _)) ∈ G.range b := by
              simpa using hpath 0 (by simp)
            have hMsub : M ⊆ G.pathRange (b' :: t') (List.cons_ne_nil _ _) := by
              simpa [pathRange_def] using hsub
            let w' : G.ShiftPoint := .finPos (b' :: t') (List.cons_ne_nil _ _)
              (G.isPath_cons.mp hpath).1 M hM hMsub
            have hw' : w'.IsFin := ShiftPoint.isFin_finPos
            have hEq : G.consShift b ⁻¹'
                G.puncturedCylinder (.finPos (b :: b' :: t') hne hpath M hM hsub) hw F ∩
                G.cylinder (.zero (G.range b) (.range b)) =
                G.puncturedCylinder w' hw' F ∩ G.cylinder (.zero (G.range b) (.range b)) := by
              ext y; simp only [mem_inter_iff, mem_preimage]
              exact and_congr_left fun hy ↦
                G.consShift_mem_puncturedCylinder_cons (List.cons_ne_nil _ _)
                  (G.isPath_cons.mp hpath).1 hM hMsub hsrc F hy
            rw [hEq]; exact (G.isOpen_puncturedCylinder w' hw' F).inter (G.isOpen_cylinder _)
        · have hEq : G.consShift e ⁻¹'
              G.puncturedCylinder (.finPos (b :: t) hne hpath M hM hsub) hw F ∩
              G.cylinder (.zero (G.range e) (.range e)) = ∅ := by
            ext y; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
            intro hyc hy
            have h0' : (G.consShift e y).edgeAt? 0 = some b := by
              rcases (G.mem_puncturedCylinder_iff hw).mp hyc with heq | ⟨hpre, _⟩
              · rw [heq, ShiftPoint.edgeAt?_finPos, List.getElem?_cons_zero]
              · exact G.edgeAt?_zero_of_prefixList_cons (n := t.length) (l := t) hpre
            exact hbe (Option.some.inj (h0'.symm.trans (G.consShift_edgeAt?_zero hy)))
          rw [hEq]; exact isOpen_empty

/-- The shift map `G.shiftFun` is a local homeomorphism on its open domain `G.shiftDom`. -/
theorem isLocalHomeomorphOn_shiftFun (hns : G.HasNoSinks) (hrfum : G.SatisfiesRFUM) :
    IsLocalHomeomorphOn G.shiftFun G.shiftDom := by
  intro x hx
  rw [G.shiftDom_eq_iUnion_ofEdge, mem_iUnion] at hx
  obtain ⟨e, hxe⟩ := hx
  refine ⟨{
    toFun := G.shiftFun
    invFun := G.consShift e
    source := G.cylinder (Ultrapath.ofEdge G e)
    target := G.cylinder (.zero (G.range e) (.range e))
    map_source' := fun _ h ↦ G.shiftFun_mem_cylinder_zero h
    map_target' := fun _ h ↦ G.consShift_mem_cylinder_ofEdge h
    left_inv' := fun _ h ↦ G.consShift_shiftFun_of_mem h
    right_inv' := fun _ h ↦ G.shiftFun_consShift_of_mem h
    open_source := G.isOpen_cylinder _
    open_target := G.isOpen_cylinder _
    continuousOn_toFun := G.continuousOn_shiftFun_cylinder_ofEdge hns hrfum e
    continuousOn_invFun := G.continuousOn_consShift_cylinder_zero e }, hxe, rfl⟩

/-- The ultragraph shift space `(G.ShiftPoint, G.shiftFun)` packaged as a `DeaconuRenaultMap`. -/
@[expose] def shiftMap (hns : G.HasNoSinks) (hrfum : G.SatisfiesRFUM) :
    DeaconuRenaultMap G.ShiftPoint where
  dom := G.shiftDom
  toFun := G.shiftFun
  isOpen_dom := G.isOpen_shiftDom
  isLocalHomeomorphOn := G.isLocalHomeomorphOn_shiftFun hns hrfum

@[simp, grind =]
theorem shiftMap_dom (hns : G.HasNoSinks) (hrfum : G.SatisfiesRFUM) :
    (G.shiftMap hns hrfum).dom = G.shiftDom := rfl

@[simp, grind =]
theorem shiftMap_toFun (hns : G.HasNoSinks) (hrfum : G.SatisfiesRFUM) :
    (G.shiftMap hns hrfum).toFun = G.shiftFun := rfl

/-- The `n`-th iterated domain of `G.shiftMap` is the set of shift points of length `≥ n`. -/
@[simp, grind =]
theorem shiftMap_iterDom (hns : G.HasNoSinks) (hrfum : G.SatisfiesRFUM) (n : ℕ) :
    (G.shiftMap hns hrfum).iterDom n = {x : G.ShiftPoint | (n : ℕ∞) ≤ x.length} := by
  induction n with
  | zero => ext x; simp [DeaconuRenaultMap.iterDom_zero]
  | succ n ih =>
    ext x
    rw [DeaconuRenaultMap.mem_iterDom_succ, shiftMap_dom, mem_shiftDom_iff, shiftMap_toFun, ih]
    simp only [mem_ofPred_eq, length_shiftFun]
    cases hx : x.length with
    | top => simp
    | coe k => norm_cast; omega

/-- When `G` has no sinks, the set of infinite paths is dense in `G.ShiftPoint`. -/
theorem dense_infPath (hns : G.HasNoSinks) : Dense {x : G.ShiftPoint | ¬ x.IsFin} := by
  rw [G.isTopologicalBasis_cylinderBasis.dense_iff]
  intro U hU _
  rcases hU with ⟨p, _, rfl⟩ | ⟨x, hx, F, rfl⟩
  · obtain ⟨v, hv⟩ := p.range_memSetAlg.nonempty
    obtain ⟨γ, hγ⟩ := G.exists_infPath_from hns v
    have hmem : G.source (γ.val 0) ∈ p.range := by rw [hγ]; exact hv
    let δ := G.appendInfPath p γ hmem
    refine ⟨ShiftPoint.inf δ, G.mem_cylinder_iff.mpr (Or.inr
      ⟨G.prefixList_appendInfPath p γ hmem, γ.val 0, hmem, G.edgeAt?_appendInfPath p γ hmem⟩),
      by simp⟩
  · have hinf : (G.emitted (x.toUltrapath hx).range \ (F : Set E)).Infinite :=
      (x.toUltrapath_range_isMinInfEmitter hx).1.2.sdiff F.finite_toSet
    obtain ⟨e, he⟩ := hinf.nonempty
    obtain ⟨γ, hγ⟩ := G.exists_infPath_with_first_edge hns e
    have hmem : G.source (γ.val 0) ∈ (x.toUltrapath hx).range := by rw [hγ]; exact he.1
    let δ := G.appendInfPath (x.toUltrapath hx) γ hmem
    refine ⟨ShiftPoint.inf δ, (G.mem_puncturedCylinder_iff hx).mpr (Or.inr
      ⟨G.prefixList_appendInfPath _ γ hmem, e, he,
        by simpa [hγ] using G.edgeAt?_appendInfPath (x.toUltrapath hx) γ hmem⟩), by simp⟩

/-- Every iterated domain `(G.shiftMap hns hrfum).iterDom n` is dense in `G.ShiftPoint`. -/
theorem dense_iterDom_shiftMap (hns : G.HasNoSinks) (hrfum : G.SatisfiesRFUM) (n : ℕ) :
    Dense ((G.shiftMap hns hrfum).iterDom n) := by
  rw [G.shiftMap_iterDom hns hrfum n]
  refine (G.dense_infPath hns).mono fun x hx ↦ ?_
  rw [mem_ofPred_eq, ShiftPoint.isFin_def, not_lt, top_le_iff] at hx
  simp [hx]

end ShiftDynamics

end PaperLib.Dynamics.Ultragraph
