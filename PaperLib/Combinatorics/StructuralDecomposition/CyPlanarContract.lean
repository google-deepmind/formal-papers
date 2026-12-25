module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarArcMap
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarSurgery

import PaperLib.Topology.Path.Arc
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.Analysis.Complex.Circle.CharacterExtension
import TauCeti.Analysis.Complex.Circle.Conj
import TauCeti.Analysis.Complex.Circle.HalfAngle
import TauCeti.Analysis.Complex.Circle.Path
import TauCeti.Analysis.Complex.Circle.PolarCurve
import TauCeti.Analysis.Complex.Circle.PowerRecurrence
import TauCeti.Analysis.Complex.Circle.Rotation
import TauCeti.Analysis.Complex.Circle.Torsion
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Topology.Path.Arc

/-!
# Contraction and Star-Extension Outer-Cycle Surgeries

This module establishes outer-cycle planar drawing preservation under two graph surgeries required
by the Chen--Yu planar circumference induction, together with shared planar path-mapping helpers:

* `contractGraph` and `diskCollapse_outerCycle`: contracting a $2$-connected outer-cycle subgraph
  `B` into a single vertex `none` via `diskCollapse`.
* `starVertexGraph` and `addStarVertex_outerCycle`: adding an exterior apex vertex `none` adjacent
  to a subset `S` of an outer-cycle arc `P`, yielding outer cycle `none :: Q.support.map some`.
-/

@[expose] public section

namespace ChenYuPlanar

open Complex Function Metric Real Set SimpleGraph TauCeti
open scoped unitInterval

/-! ### 0. Shared topological and path helpers -/

section SharedHelpers

variable {V : Type*}

lemma image_Ioo_symm_eq {a b : ℂ} {p : _root_.Path a b} (hp : Injective p) :
    p.symm '' Ioo (0 : I) 1 = p '' Ioo (0 : I) 1 := by
  have h1 := _root_.Path.range_sdiff_endpoints_eq_image_Ioo
    (_root_.Path.injective_symm_iff.mpr hp)
  have h2 := _root_.Path.range_sdiff_endpoints_eq_image_Ioo hp
  rw [← h1, ← h2, _root_.Path.symm_range, pair_comm]

lemma image_Ioo_map_eq {a b : ℂ} {p : _root_.Path a b} {f : ℂ → ℂ} (hf : Continuous f) :
    (p.map hf) '' Ioo (0 : I) 1 = f '' (p '' Ioo (0 : I) 1) := by
  ext z
  simp only [mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨p t, ⟨t, ht, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, rfl⟩

lemma range_map_eq {a b : ℂ} {p : _root_.Path a b} {f : ℂ → ℂ} (hf : Continuous f) :
    range (p.map hf) = f '' range p := by
  ext z
  simp only [mem_range, mem_image]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨p t, ⟨t, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, rfl⟩

lemma isQuotientCollapse_comp_homeomorph {g : ℂ → ℂ} {S : Set ℂ} {p : ℂ}
    (hQ : IsQuotientCollapse g S p) (e : ℂ ≃ₜ ℂ) :
    IsQuotientCollapse (g ∘ e) (e ⁻¹' S) p where
  continuous := hQ.continuous.comp e.continuous
  surjective := hQ.surjective.comp e.surjective
  isBounded_preimage_closedBall r := by
    obtain ⟨R, hR⟩ := (hQ.isBounded_preimage_closedBall r).subset_closedBall 0
    have hcomp : IsCompact (e.symm '' closedBall (0 : ℂ) R) :=
      (isCompact_closedBall (0 : ℂ) R).image e.symm.continuous
    refine hcomp.isBounded.subset fun z hz ↦ ?_
    exact ⟨e z, hR hz, e.symm_apply_apply z⟩
  isClosed_base := hQ.isClosed_base.preimage e.continuous
  maps_base z hz := hQ.maps_base (e z) hz
  ne_of_notMem z hz := hQ.ne_of_notMem (e z) hz
  injOn_compl z₁ hz₁ z₂ hz₂ hEq := e.injective (hQ.injOn_compl hz₁ hz₂ hEq)

lemma edge_Ioo_subset_jordanOutside_of_notMem {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) {B : Set V} {C_B : List B}
    (hCB : IsSimpleCycle G (C_B.map Subtype.val))
    (h_out : ∀ x : V, x ∉ B → ν x ∈ jordanOutside (cycleCurve ν γ (C_B.map Subtype.val)))
    {x y : V} (hxy : G.Adj x y) (hx : x ∉ B) :
    γ hxy '' Ioo (0 : I) 1 ⊆ jordanOutside (cycleCurve ν γ (C_B.map Subtype.val)) := by
  have hne : s(x, y) ∉ cycleEdgeSet (C_B.map Subtype.val) := fun hmem ↦ by
    have hx_mem : x ∈ C_B.map Subtype.val := (mem_of_mem_cycleEdgeSet hmem).1
    rw [List.mem_map] at hx_mem
    obtain ⟨b, -, rfl⟩ := hx_mem
    exact hx b.property
  have hJ := IsPlanarDrawing.isJordanCurve_cycleCurve hD hCB
  have hdisj := IsPlanarDrawing.disjoint_image_Ioo_cycleCurve hD hxy hne
  have hconn : IsPreconnected (γ hxy '' Ioo (0 : I) 1) :=
    (isConnected_Ioo (by norm_num : (0 : I) < 1)).isPreconnected.image _
      (γ hxy).continuous.continuousOn
  rcases hJ.subset_jordanInside_or_jordanOutside hconn hdisj with hin | hout
  · exfalso
    have hcl : ν x ∈ filledHull (cycleCurve ν γ (C_B.map Subtype.val)) := by
      rw [← hJ.closure_jordanInside]
      exact closure_mono hin ((γ hxy).closure_image_Ioo ▸ (γ hxy).source_mem_range)
    exact mem_jordanOutside_iff.mp (h_out x hx) hcl
  · exact hout

lemma edge_range_subset_jordanOutside_of_notMem {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) {B : Set V} {C_B : List B}
    (hCB : IsSimpleCycle G (C_B.map Subtype.val))
    (h_out : ∀ x : V, x ∉ B → ν x ∈ jordanOutside (cycleCurve ν γ (C_B.map Subtype.val)))
    {x y : V} (hxy : G.Adj x y) (hx : x ∉ B) (hy : y ∉ B) :
    range (γ hxy) ⊆ jordanOutside (cycleCurve ν γ (C_B.map Subtype.val)) := by
  have hioo := edge_Ioo_subset_jordanOutside_of_notMem hD hCB h_out hxy hx
  rintro _ ⟨t, rfl⟩
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.property with rfl | rfl | ht
  · rw [(γ hxy).source]; exact h_out x hx
  · rw [(γ hxy).target]; exact h_out y hy
  · exact hioo ⟨t, ht, rfl⟩

lemma filledHull_subcycle_subset {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsOuterCycleDrawing G ν γ C) {B : Set V} {C_B : List B} :
    filledHull (cycleCurve ν γ (C_B.map Subtype.val)) ⊆ filledHull (cycleCurve ν γ C) := by
  have hsub : cycleCurve ν γ (C_B.map Subtype.val) ⊆ filledHull (cycleCurve ν γ C) := by
    intro z hz
    rw [mem_cycleCurve_iff] at hz
    obtain ⟨u, v, huv, -, hz_range⟩ := hz
    exact h.edge_subset_filledHull huv hz_range
  rw [← filledHull_filledHull (cycleCurve ν γ C)]
  exact filledHull_mono hsub

lemma image_upperArc_of_path
    {α : _root_.Path (-1 : ℂ) (Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I))}
    (hα_inj : Injective α) (hα_sub : range α ⊆ sphere (0 : ℂ) 1)
    (hα_disj : Disjoint (α '' Ioo (0 : I) 1) (stdArc (π / 4))) :
    range α = {z ∈ sphere (0 : ℂ) 1 | π / 4 ≤ Complex.arg z} := by
  have hioo_im : ∀ z ∈ α '' Ioo (0 : I) 1, 0 < z.im := by
    have hS_conn : IsPreconnected (α '' Ioo (0 : I) 1) :=
      (isConnected_Ioo (by norm_num : (0 : I) < 1)).isPreconnected.image _
        α.continuous.continuousOn
    have hS_ne_zero : ∀ z ∈ α '' Ioo (0 : I) 1, z.im ≠ 0 := fun z ⟨t, ht, htz⟩ him ↦ by
      have hnorm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp (hα_sub ⟨t, htz⟩)
      have hre2 : z.re ^ 2 = 1 := by
        have h1 : Complex.normSq z = 1 := by
          rw [Complex.normSq_eq_norm_sq, hnorm]; norm_num
        rw [Complex.normSq_apply, him] at h1
        nlinarith
      have hcases : z.re = 1 ∨ z.re = -1 := sq_eq_one_iff.mp hre2
      rcases hcases with h1 | hneg1
      · have hz1 : z = 1 := Complex.ext h1 him
        have hmem : (1 : ℂ) ∈ stdArc (π / 4) := by
          rw [mem_stdArc_iff]
          exact ⟨by simp, by simp; linarith [Real.pi_pos]⟩
        exact disjoint_left.mp hα_disj ⟨t, ht, htz⟩ (hz1 ▸ hmem)
      · have hzneg : z = -1 := Complex.ext hneg1 (by simpa using him)
        have ht0 : t = 0 := hα_inj (htz.trans (hzneg.trans α.source.symm))
        exact (ne_of_gt ht.1) ht0
    have hS_sub : α '' Ioo (0 : I) 1 ⊆ {z : ℂ | 0 < z.im} ∪ {z : ℂ | z.im < 0} :=
      fun z hz ↦ lt_or_gt_of_ne (hS_ne_zero z hz).symm
    have hpos_ne : (α '' Ioo (0 : I) 1 ∩ {z : ℂ | 0 < z.im}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hle : α '' Ioo (0 : I) 1 ⊆ {z : ℂ | z.im ≤ 0} := fun z hz ↦ by
        by_contra hgt
        have hpos : 0 < z.im := lt_of_not_ge hgt
        have : z ∈ α '' Ioo (0 : I) 1 ∩ {z : ℂ | 0 < z.im} := ⟨hz, hpos⟩
        rw [hempty] at this
        exact this
      have hcl : Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I) ∈ {z : ℂ | z.im ≤ 0} := by
        have hcl_sub := closure_minimal hle (isClosed_le Complex.continuous_im continuous_const)
        exact hcl_sub (α.closure_image_Ioo ▸ α.target_mem_range)
      change (Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I)).im ≤ 0 at hcl
      rw [Complex.exp_ofReal_mul_I_im] at hcl
      have hpos : 0 < Real.sin (π / 4) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      linarith
    intro z hz
    by_contra hle
    have hlt : z.im < 0 := lt_of_le_of_ne (not_lt.mp hle) (hS_ne_zero z hz)
    have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hV : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
    obtain ⟨w, -, hw1, hw2⟩ := hS_conn _ _ hU hV hS_sub hpos_ne ⟨z, hz, hlt⟩
    exact lt_asymm (show 0 < w.im from hw1) (show w.im < 0 from hw2)
  have hsub : range α ⊆ {z ∈ sphere (0 : ℂ) 1 | π / 4 ≤ Complex.arg z} := by
    rintro _ ⟨t, rfl⟩
    refine ⟨hα_sub (mem_range_self t), ?_⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.property with rfl | rfl | ht
    · rw [α.source, Complex.arg_neg_one]; linarith [Real.pi_pos]
    · rw [α.target]
      have harg : Complex.arg (Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I)) = π / 4 := by
        simpa only [Circle.coe_exp] using
          Circle.arg_exp (x := π / 4) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      rw [harg]
    · have him : 0 < (α t).im := hioo_im (α t) ⟨t, ht, rfl⟩
      have harg_nn : 0 ≤ Complex.arg (α t) := Complex.arg_nonneg_iff.mpr him.le
      have hnot : α t ∉ stdArc (π / 4) := disjoint_left.mp hα_disj ⟨t, ht, rfl⟩
      rw [mem_stdArc_iff, not_and_or, not_le] at hnot
      have hnorm : ‖α t‖ = 1 := mem_sphere_zero_iff_norm.mp (hα_sub (mem_range_self t))
      have hgt : π / 4 < |Complex.arg (α t)| := hnot.resolve_left (not_not.mpr hnorm)
      rw [abs_of_nonneg harg_nn] at hgt
      exact hgt.le
  refine Subset.antisymm hsub fun w ⟨hw_sph, hw_arg⟩ ↦ ?_
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw_sph
  have hw_ne : w ≠ 0 := by intro h0; simp [h0] at hw_norm
  have hw_arg_le : Complex.arg w ≤ π := Complex.arg_le_pi w
  have hw_arg_nn : 0 ≤ Complex.arg w := by linarith [Real.pi_pos]
  have hw_im : 0 ≤ w.im := Complex.arg_nonneg_iff.mp hw_arg_nn
  have hw_re : w.re = Real.cos (Complex.arg w) := by
    have hcos := Complex.cos_arg hw_ne
    rw [hw_norm, div_one] at hcos
    exact hcos.symm
  have hre_ge : -1 ≤ w.re := by
    rw [hw_re, ← Real.cos_pi]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hw_arg_nn, hw_arg_le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hw_arg_le
  have hre_le : w.re ≤ (Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I)).re := by
    rw [hw_re, Complex.exp_ofReal_mul_I_re]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨hw_arg_nn, hw_arg_le⟩ hw_arg
  have hre_conn : IsPreconnected (Complex.re '' range α) :=
    (isPreconnected_range α.continuous).image _ Complex.continuous_re.continuousOn
  have hre_mem : w.re ∈ Complex.re '' range α :=
    hre_conn.Icc_subset ⟨-1, α.source_mem_range, by simp⟩
      ⟨Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I), α.target_mem_range, rfl⟩ ⟨hre_ge, hre_le⟩
  obtain ⟨z, hz_mem, hz_re⟩ := hre_mem
  obtain ⟨hz_sph, hz_arg⟩ := hsub hz_mem
  have hz_norm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz_sph
  have hz_im : 0 ≤ z.im := Complex.arg_nonneg_iff.mp (by linarith [Real.pi_pos])
  have hsq : z.im ^ 2 = w.im ^ 2 := by
    have hz1 : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz_norm]; norm_num
    have hw1 : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw_norm]; norm_num
    rw [Complex.normSq_apply] at hz1 hw1
    nlinarith
  have him_eq : z.im = w.im := (sq_eq_sq₀ hz_im hw_im).mp hsq
  have hzw : z = w := Complex.ext hz_re him_eq
  exact hzw ▸ hz_mem

end SharedHelpers

/-! ### 1. Contraction of a 2-connected subgraph (`contractGraph` and `diskCollapse_outerCycle`) -/

section DiskContraction

variable {V : Type*}

/-- Contract a vertex subset `B ⊆ V` into a single vertex `none`, preserving outside vertices
`some ⟨w, hw⟩`. -/
def contractGraph (G : SimpleGraph V) (B : Set V) : SimpleGraph (Option {w : V // w ∉ B}) where
  Adj a b := match a, b with
    | some x, some y => G.Adj x.val y.val
    | some x, none => ∃ b' ∈ B, G.Adj x.val b'
    | none, some y => ∃ b' ∈ B, G.Adj b' y.val
    | none, none => False
  symm := ⟨fun a b hab ↦ by
    cases a <;> cases b
    · exact hab
    · obtain ⟨b', hb', h⟩ := hab; exact ⟨b', hb', h.symm⟩
    · obtain ⟨b', hb', h⟩ := hab; exact ⟨b', hb', h.symm⟩
    · exact hab.symm⟩
  loopless := ⟨fun a ha ↦ by
    cases a
    · exact ha
    · exact G.loopless.irrefl _ ha⟩

@[simp]
lemma contractGraph_adj_some_some {G : SimpleGraph V} {B : Set V} {x y : {w : V // w ∉ B}} :
    (contractGraph G B).Adj (some x) (some y) ↔ G.Adj x.val y.val := Iff.rfl

@[simp]
lemma contractGraph_adj_some_none {G : SimpleGraph V} {B : Set V} {x : {w : V // w ∉ B}} :
    (contractGraph G B).Adj (some x) none ↔ ∃ b' ∈ B, G.Adj x.val b' := Iff.rfl

@[simp]
lemma contractGraph_adj_none_some {G : SimpleGraph V} {B : Set V} {y : {w : V // w ∉ B}} :
    (contractGraph G B).Adj none (some y) ↔ ∃ b' ∈ B, G.Adj b' y.val := Iff.rfl

lemma contractGraph_adj_none_none {G : SimpleGraph V} {B : Set V} :
    ¬ (contractGraph G B).Adj none none := id

/-- **Disk-collapse outer-cycle preservation**: contracting a $2$-connected subgraph `B` whose outer
cycle `C_B` leaves every vertex of `V \ B` in `jordanOutside C_B` and meets the parent outer cycle
`C = C_out ++ C_in` in the contiguous nonempty suffix `C_in` preserves `IsOuterCycleDrawing` on
`contractGraph G B` with outer cycle `C_out ++ [none]`. -/
theorem diskCollapse_outerCycle {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsOuterCycleDrawing G ν γ C) {B : Set V} {C_B : List B}
    (hB_ocd : IsOuterCycleDrawing (G.induce B) (ν ∘ Subtype.val) (fun _ _ huv ↦ γ huv) C_B)
    (h_out : ∀ x : V, x ∉ B → ν x ∈ jordanOutside (cycleCurve ν γ (C_B.map Subtype.val)))
    {C_out C_in : List V} (hC_eq : C = C_out ++ C_in)
    (hCout_len : 2 ≤ C_out.length) (hCin_ne : C_in ≠ [])
    (hCout_out : ∀ x ∈ C_out, x ∉ B) (hCin_in : ∀ x ∈ C_in, x ∈ B) :
    ∃ (ν' : Option {w : V // w ∉ B} → ℂ)
      (γ' : ∀ ⦃a b : Option {w : V // w ∉ B}⦄,
        (contractGraph G B).Adj a b → _root_.Path (ν' a) (ν' b))
      (C' : List (Option {w : V // w ∉ B})),
      IsOuterCycleDrawing (contractGraph G B) ν' γ' C' ∧
      C' = (C_out.attach.map fun ⟨w, hw⟩ ↦ some ⟨w, hCout_out w hw⟩) ++ [none] := by
  classical
  have hCB_G : IsSimpleCycle G (C_B.map Subtype.val) :=
    isSimpleCycle_map_val_of_induce hB_ocd.cycle
  have hJCB : IsJordanCurve (cycleCurve ν γ (C_B.map Subtype.val)) :=
    IsPlanarDrawing.isJordanCurve_cycleCurve h.drawing hCB_G
  obtain ⟨e₀, he₀_sph, -, he₀_ball⟩ := hJCB.exists_homeomorph_image_sphere
  let e : ℂ ≃ₜ ℂ := e₀.symm
  have he_ball : e '' filledHull (cycleCurve ν γ (C_B.map Subtype.val)) = closedBall 0 1 := by
    rw [← he₀_ball]; exact e₀.symm_image_image _
  have hA_eq : e ⁻¹' closedBall (0 : ℂ) 1 = filledHull (cycleCurve ν γ (C_B.map Subtype.val)) := by
    ext z; simp only [mem_preimage]
    constructor
    · intro hz
      rw [← he_ball] at hz
      obtain ⟨w, hw, hweq⟩ := hz
      exact e.injective hweq ▸ hw
    · intro hz; exact he_ball ▸ mem_image_of_mem e hz
  let f : ℂ → ℂ := diskCollapse ∘ e
  have hQ : IsQuotientCollapse f (filledHull (cycleCurve ν γ (C_B.map Subtype.val))) 0 :=
    hA_eq ▸ isQuotientCollapse_comp_homeomorph isQuotientCollapse_diskCollapse e
  have hB_fh : ∀ b ∈ B, ν b ∈ filledHull (cycleCurve ν γ (C_B.map Subtype.val)) := fun b hb ↦ by
    have h1 := hB_ocd.vertex_mem_filledHull ⟨b, hb⟩
    rwa [cycleCurve_induce_eq] at h1
  have hB_maps : ∀ b ∈ B, f (ν b) = 0 := fun b hb ↦ hQ.maps_base (ν b) (hB_fh b hb)
  have hCout_ne : C_out ≠ [] := by intro h0; simp [h0] at hCout_len
  let u₀ : V := C_out.head hCout_ne
  let u₁ : V := C_out.getLast hCout_ne
  let v₀ : V := C_in.head hCin_ne
  let v₁ : V := C_in.getLast hCin_ne
  have hC_len : C.length = C_out.length + C_in.length := by simp [hC_eq]
  have hCin_pos : 0 < C_in.length := List.length_pos_of_ne_nil hCin_ne
  have hu₀_ne_u₁ : u₀ ≠ u₁ := by
    have hnodup : C_out.Nodup := (List.nodup_append.mp (hC_eq ▸ h.cycle.1)).1
    dsimp only [u₀, u₁]
    rw [List.head_eq_getElem_zero hCout_ne, List.getLast_eq_getElem hCout_ne]
    intro hEq
    have hfin : (⟨0, by omega⟩ : Fin C_out.length) = ⟨C_out.length - 1, by omega⟩ :=
      (List.nodup_iff_injective_getElem.mp hnodup) hEq
    simp only [Fin.mk.injEq] at hfin
    omega
  have hu₀_adj_v₁ : G.Adj u₀ v₁ := by
    have hidx : C.length - 1 < C.length := by omega
    have hadj := h.cycle.2.2 (C.length - 1) hidx
    have hmod : (C.length - 1 + 1) % C.length = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    simp only [hmod] at hadj
    have hC0 : C[0]'(by omega) = u₀ := by
      dsimp only [u₀]
      rw [List.head_eq_getElem_zero hCout_ne]
      simp [hC_eq, List.getElem_append_left (by omega : 0 < C_out.length)]
    have hClast : C[C.length - 1]'hidx = v₁ := by
      have hCne : C ≠ [] := by rw [hC_eq]; simp [hCin_ne]
      rw [← List.getLast_eq_getElem hCne]
      simp only [hC_eq, List.getLast_append_of_ne_nil _ hCin_ne, v₁]
    rw [hC0, hClast] at hadj
    exact hadj.symm
  have hu₁_adj_v₀ : G.Adj u₁ v₀ := by
    have hidx : C_out.length - 1 < C.length := by omega
    have hadj := h.cycle.2.2 (C_out.length - 1) hidx
    have hmod : (C_out.length - 1 + 1) % C.length = C_out.length := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [hmod] at hadj
    have h1 : C[C_out.length - 1]'hidx = u₁ := by
      dsimp only [u₁]
      rw [List.getLast_eq_getElem hCout_ne]
      simp [hC_eq, List.getElem_append_left (by omega : C_out.length - 1 < C_out.length)]
    have h2 : C[C_out.length]'(by omega) = v₀ := by
      dsimp only [v₀]
      rw [List.head_eq_getElem_zero hCin_ne]
      simp [hC_eq, List.getElem_append_right (le_refl C_out.length)]
    rwa [h1, h2] at hadj
  have hv₀_in : v₀ ∈ B := hCin_in v₀ (List.head_mem hCin_ne)
  have hv₁_in : v₁ ∈ B := hCin_in v₁ (List.getLast_mem hCin_ne)
  -- Boundary witness choice: explicitly pin `u₀ ↦ v₁` and `u₁ ↦ v₀`.
  let wit : ∀ (x : {w : V // w ∉ B}),
      (∃ b' ∈ B, G.Adj x.val b') → {b' : V // b' ∈ B ∧ G.Adj x.val b'} :=
    fun x hx ↦
      if h0 : x.val = u₀ then ⟨v₁, hv₁_in, h0 ▸ hu₀_adj_v₁⟩
      else if h1 : x.val = u₁ then ⟨v₀, hv₀_in, h1 ▸ hu₁_adj_v₀⟩
      else ⟨Classical.choose hx, Classical.choose_spec hx⟩
  let ν' : Option {w : V // w ∉ B} → ℂ := fun a ↦
    match a with
    | some x => f (ν x.val)
    | none => 0
  let γ' : ∀ ⦃a b : Option {w : V // w ∉ B}⦄,
      (contractGraph G B).Adj a b → _root_.Path (ν' a) (ν' b) := fun a b hab ↦
    match a, b with
    | some x, some y => (γ hab).map hQ.continuous
    | some x, none =>
      let w := wit x hab
      ((γ w.property.2).map hQ.continuous).cast rfl (hB_maps w.val w.property.1).symm
    | none, some y =>
      let w := wit y hab.symm
      (((γ w.property.2).map hQ.continuous).cast rfl (hB_maps w.val w.property.1).symm).symm
    | none, none => False.elim hab
  have hdraw' : (contractGraph G B).IsPlanarDrawing ν' γ' := by
    rw [isPlanarDrawing_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- Vertex injectivity
      intro a b hEq
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some y =>
          exfalso
          exact hQ.ne_of_notMem (ν y.val) (mem_jordanOutside_iff.mp
              (h_out y.val y.property)) hEq.symm
      | some x =>
        cases b with
        | none =>
          exfalso
          exact hQ.ne_of_notMem (ν x.val) (mem_jordanOutside_iff.mp (h_out x.val x.property)) hEq
        | some y =>
          have hxy := hQ.injOn_compl (mem_jordanOutside_iff.mp (h_out x.val x.property))
            (mem_jordanOutside_iff.mp (h_out y.val y.property)) hEq
          exact congrArg some (Subtype.ext (h.drawing.injective_vertex hxy))
    · -- Edge-arc injectivity
      intro a b hab
      cases a with
      | none =>
        cases b with
        | none => exact False.elim hab
        | some y =>
          dsimp only [γ']
          rw [_root_.Path.injective_symm_iff]
          let w := wit y hab.symm
          have hinj := hQ.injective_path_map_of_target_mem (h.drawing.injective_arc w.property.2)
            (mem_jordanOutside_iff.mp (h_out y.val y.property)) (hB_fh w.val w.property.1)
            (fun z hz ↦ mem_jordanOutside_iff.mp
              (edge_Ioo_subset_jordanOutside_of_notMem h.drawing hCB_G h_out w.property.2
                  y.property hz))
          exact hinj
      | some x =>
        cases b with
        | none =>
          dsimp only [γ']
          let w := wit x hab
          exact hQ.injective_path_map_of_target_mem (h.drawing.injective_arc w.property.2)
            (mem_jordanOutside_iff.mp (h_out x.val x.property)) (hB_fh w.val w.property.1)
            (fun z hz ↦ mem_jordanOutside_iff.mp
              (edge_Ioo_subset_jordanOutside_of_notMem h.drawing hCB_G h_out w.property.2
                  x.property hz))
        | some y =>
          dsimp only [γ']
          exact hQ.injective_path_map_of_subset_compl (h.drawing.injective_arc hab)
            (fun z hz ↦ mem_jordanOutside_iff.mp
              (edge_range_subset_jordanOutside_of_notMem h.drawing hCB_G h_out hab x.property
                  y.property hz))
    · -- Reversal symmetry of edge traces
      intro a b hab
      cases a with
      | none =>
        cases b with
        | none => exact False.elim hab
        | some y =>
          change range (((γ (wit y hab.symm).property.2).map hQ.continuous).cast _ _) =
            range ((((γ (wit y hab.symm).property.2).map hQ.continuous).cast _ _).symm)
          exact (_root_.Path.symm_range _).symm
      | some x =>
        cases b with
        | none =>
          change range ((((γ (wit x hab).property.2).map hQ.continuous).cast _ _).symm) =
            range (((γ (wit x hab).property.2).map hQ.continuous).cast _ _)
          exact _root_.Path.symm_range _
        | some y =>
          change range ((γ hab.symm).map hQ.continuous) = range ((γ hab).map hQ.continuous)
          rw [range_map_eq, range_map_eq, h.drawing.range_symm hab]
    · -- Vertex disjointness from open edge interiors
      intro a b hab c
      have haux : ∀ {p q : V} (hpq : G.Adj p q) (hp : p ∉ B),
          ν' c ∉ f '' (γ hpq '' Ioo (0 : I) 1) := fun hpq hp ⟨z, hz_ioo, hz_eq⟩ ↦ by
        have hz_out : z ∉ filledHull (cycleCurve ν γ (C_B.map Subtype.val)) :=
          mem_jordanOutside_iff.mp
            (edge_Ioo_subset_jordanOutside_of_notMem h.drawing hCB_G h_out hpq hp hz_ioo)
        cases c with
        | none => exact hQ.ne_of_notMem z hz_out hz_eq
        | some r =>
          have hrz : z = ν r.val :=
            hQ.injOn_compl hz_out (mem_jordanOutside_iff.mp (h_out r.val r.property)) hz_eq
          exact h.drawing.vertex_notMem_image_Ioo hpq r.val (hrz ▸ hz_ioo)
      cases a with
      | none =>
        cases b with
        | none => exact False.elim hab
        | some y =>
          let w := wit y hab.symm
          have hinj : Injective (((γ w.property.2).map hQ.continuous).cast rfl
              (hB_maps w.val w.property.1).symm) :=
            hQ.injective_path_map_of_target_mem (h.drawing.injective_arc w.property.2)
              (mem_jordanOutside_iff.mp (h_out y.val y.property)) (hB_fh w.val w.property.1)
              (fun z hz ↦ mem_jordanOutside_iff.mp
                (edge_Ioo_subset_jordanOutside_of_notMem h.drawing hCB_G h_out w.property.2
                    y.property hz))
          have hioo : γ' hab '' Ioo (0 : I) 1 = f '' (γ w.property.2 '' Ioo (0 : I) 1) := by
            change (((γ w.property.2).map hQ.continuous).cast _ _).symm '' Ioo (0 : I) 1 = _
            rw [image_Ioo_symm_eq hinj]
            exact image_Ioo_map_eq hQ.continuous
          rw [hioo]
          exact haux w.property.2 y.property
      | some x =>
        cases b with
        | none =>
          let w := wit x hab
          have hioo : γ' hab '' Ioo (0 : I) 1 = f '' (γ w.property.2 '' Ioo (0 : I) 1) :=
            image_Ioo_map_eq hQ.continuous
          rw [hioo]
          exact haux w.property.2 x.property
        | some y =>
          have hioo : γ' hab '' Ioo (0 : I) 1 = f '' (γ hab '' Ioo (0 : I) 1) :=
            image_Ioo_map_eq hQ.continuous
          rw [hioo]
          exact haux hab x.property
    · -- Pairwise disjointness of open edge interiors
      intro a b c d hab hcd hne
      have hdisj_lift : ∀ {p₁ q₁ p₂ q₂ : V} (h1 : G.Adj p₁ q₁) (h2 : G.Adj p₂ q₂)
          (hp1 : p₁ ∉ B) (hp2 : p₂ ∉ B) (hne' : s(p₁, q₁) ≠ s(p₂, q₂)),
          Disjoint (f '' (γ h1 '' Ioo (0 : I) 1)) (f '' (γ h2 '' Ioo (0 : I) 1)) :=
        fun h1 h2 hp1 hp2 hne' ↦ disjoint_left.mpr fun z ⟨z₁, hz₁, heq₁⟩ ⟨z₂, hz₂, heq₂⟩ ↦ by
          have ho1 : z₁ ∉ filledHull (cycleCurve ν γ (C_B.map Subtype.val)) :=
            mem_jordanOutside_iff.mp
              (edge_Ioo_subset_jordanOutside_of_notMem h.drawing hCB_G h_out h1 hp1 hz₁)
          have ho2 : z₂ ∉ filledHull (cycleCurve ν γ (C_B.map Subtype.val)) :=
            mem_jordanOutside_iff.mp
              (edge_Ioo_subset_jordanOutside_of_notMem h.drawing hCB_G h_out h2 hp2 hz₂)
          have h12 : z₁ = z₂ := hQ.injOn_compl ho1 ho2 (heq₁.trans heq₂.symm)
          exact disjoint_left.mp (h.drawing.disjoint_image_Ioo h1 h2 hne') hz₁ (h12 ▸ hz₂)
      have hioo_eq : ∀ ⦃u v : Option {w : V // w ∉ B}⦄ (huv : (contractGraph G B).Adj u v),
          ∃ (p q : V) (hpq : G.Adj p q), p ∉ B ∧
            γ' huv '' Ioo (0 : I) 1 = f '' (γ hpq '' Ioo (0 : I) 1) ∧
            ((u.map Subtype.val = some p ∧ v.map Subtype.val = some q ∧ q ∉ B) ∨
             (u.map Subtype.val = some p ∧ v = none ∧ q ∈ B) ∨
             (u = none ∧ v.map Subtype.val = some p ∧ q ∈ B)) := by
        intro u v huv
        cases u with
        | none =>
          cases v with
          | none => exact False.elim huv
          | some y =>
            let w := wit y huv.symm
            have hinj :
                Injective (((γ w.property.2).map hQ.continuous).cast rfl
                    (hB_maps w.val w.property.1).symm) :=
              hQ.injective_path_map_of_target_mem (h.drawing.injective_arc w.property.2)
                (mem_jordanOutside_iff.mp (h_out y.val y.property)) (hB_fh w.val w.property.1)
                (fun z hz ↦ mem_jordanOutside_iff.mp
                  (edge_Ioo_subset_jordanOutside_of_notMem h.drawing hCB_G h_out w.property.2
                      y.property hz))
            refine ⟨y.val, w.val, w.property.2, y.property, ?_, Or.inr
                (Or.inr ⟨rfl, rfl, w.property.1⟩)⟩
            change (((γ w.property.2).map hQ.continuous).cast _ _).symm '' Ioo (0 : I) 1 = _
            rw [image_Ioo_symm_eq hinj]
            exact image_Ioo_map_eq hQ.continuous
        | some x =>
          cases v with
          | none =>
            let w := wit x huv
            exact ⟨x.val, w.val, w.property.2, x.property, image_Ioo_map_eq hQ.continuous,
              Or.inr (Or.inl ⟨rfl, rfl, w.property.1⟩)⟩
          | some y =>
            exact ⟨x.val, y.val, huv, x.property, image_Ioo_map_eq hQ.continuous,
              Or.inl ⟨rfl, rfl, y.property⟩⟩
      have hopt_inj : ∀ {u v : Option {w : V // w ∉ B}},
          u.map Subtype.val = v.map Subtype.val → u = v := fun {u v} hEq ↦ by
        cases u <;> cases v <;> simp_all [Subtype.ext_iff]
      obtain ⟨p₁, q₁, h1, hp1, hioo1, hcase1⟩ := hioo_eq hab
      obtain ⟨p₂, q₂, h2, hp2, hioo2, hcase2⟩ := hioo_eq hcd
      rw [hioo1, hioo2]
      refine hdisj_lift h1 h2 hp1 hp2 fun heq ↦ hne ?_
      rcases hcase1 with ⟨ha1, hb1, hq1⟩ | ⟨ha1, rfl, hq1B⟩ | ⟨rfl, hb1, hq1B⟩ <;>
        rcases hcase2 with ⟨hc2, hd2, hq2⟩ | ⟨hc2, rfl, hq2B⟩ | ⟨rfl, hd2, hq2B⟩
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hopt_inj (ha1.trans hc2.symm), hopt_inj (hb1.trans hd2.symm)]
        · rw [hopt_inj (ha1.trans hd2.symm), hopt_inj (hb1.trans hc2.symm), Sym2.eq_swap]
      · exfalso
        rcases Sym2.eq_iff.mp heq with ⟨-, hq⟩ | ⟨hp, -⟩
        · exact hq1 (hq ▸ hq2B)
        · exact hp1 (hp ▸ hq2B)
      · exfalso
        rcases Sym2.eq_iff.mp heq with ⟨-, hq⟩ | ⟨hp, -⟩
        · exact hq1 (hq ▸ hq2B)
        · exact hp1 (hp ▸ hq2B)
      · exfalso
        rcases Sym2.eq_iff.mp heq with ⟨-, hq⟩ | ⟨-, hq⟩
        · exact hq2 (hq ▸ hq1B)
        · exact hp2 (hq ▸ hq1B)
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨hp, -⟩
        · rw [hopt_inj (ha1.trans hc2.symm)]
        · exact (hp1 (hp ▸ hq2B)).elim
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨hp, -⟩
        · rw [hopt_inj (ha1.trans hd2.symm), Sym2.eq_swap]
        · exact (hp1 (hp ▸ hq2B)).elim
      · exfalso
        rcases Sym2.eq_iff.mp heq with ⟨-, hq⟩ | ⟨-, hq⟩
        · exact hq2 (hq ▸ hq1B)
        · exact hp2 (hq ▸ hq1B)
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨hp, -⟩
        · rw [hopt_inj (hb1.trans hc2.symm), Sym2.eq_swap]
        · exact (hp1 (hp ▸ hq2B)).elim
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨hp, -⟩
        · rw [hopt_inj (hb1.trans hd2.symm)]
        · exact (hp1 (hp ▸ hq2B)).elim
  -- Build the contracted outer cycle `C' = C_out' ++ [none]`.
  let C_out' : List (Option {w : V // w ∉ B}) :=
    C_out.attach.map fun ⟨w, hw⟩ ↦ some ⟨w, hCout_out w hw⟩
  let C' : List (Option {w : V // w ∉ B}) := C_out' ++ [none]
  have hCout'_len : C_out'.length = C_out.length := by simp [C_out']
  have hC'_len : C'.length = C_out.length + 1 := by simp [C', C_out']
  have hCout'_get : ∀ (i : ℕ) (hi : i < C_out.length),
      C_out'[i]'(hCout'_len ▸ hi) = some ⟨C_out[i]'hi, hCout_out _ (List.getElem_mem hi)⟩ :=
    fun i hi ↦ by simp [C_out']
  have hC'_get_out : ∀ (i : ℕ) (hi : i < C_out.length),
      C'[i]'(by omega) = some ⟨C_out[i]'hi, hCout_out _ (List.getElem_mem hi)⟩ := fun i hi ↦ by
    simp only [C', List.getElem_append_left (hCout'_len ▸ hi), hCout'_get i hi]
  have hC'_get_last : C'[C_out.length]'(by omega) = none := by
    simp [C', hCout'_len]
  have hC'_cyc : IsSimpleCycle (contractGraph G B) C' := by
    refine ⟨?_, by omega, fun i hi ↦ ?_⟩
    · rw [List.nodup_append]
      refine ⟨?_, List.nodup_singleton none, ?_⟩
      · have hnodup : C_out.Nodup := (List.nodup_append.mp (hC_eq ▸ h.cycle.1)).1
        refine List.Nodup.of_map (fun a : Option {w : V // w ∉ B} ↦ a.map Subtype.val) ?_
        have hmap : C_out'.map (fun a ↦ a.map Subtype.val) = C_out.map some := by
          simp [C_out', Function.comp_def]
        rw [hmap]
        exact hnodup.map (Option.some_injective V)
      · intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst hb
        simp only [C_out', List.mem_map] at ha
        obtain ⟨_, -, rfl⟩ := ha
        exact Option.some_ne_none _
    · by_cases hi_last : i = C_out.length
      · subst hi_last
        have hmod : (C_out.length + 1) % C'.length = 0 := by rw [← hC'_len, Nat.mod_self]
        simp only [hmod, hC'_get_last, hC'_get_out 0 (by omega)]
        refine ⟨v₁, hv₁_in, ?_⟩
        dsimp only
        rw [← List.head_eq_getElem_zero hCout_ne]
        exact hu₀_adj_v₁.symm
      · by_cases hi_penult : i = C_out.length - 1
        · subst hi_penult
          have hmod : (C_out.length - 1 + 1) % C'.length = C_out.length := by
            rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
          simp only [hmod, hC'_get_last, hC'_get_out (C_out.length - 1) (by omega)]
          refine ⟨v₀, hv₀_in, ?_⟩
          dsimp only
          rw [← List.getLast_eq_getElem hCout_ne]
          exact hu₁_adj_v₀
        · have hi1 : i + 1 < C_out.length := by omega
          have hmod : (i + 1) % C'.length = i + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod, hC'_get_out i (by omega), hC'_get_out (i + 1) hi1,
            contractGraph_adj_some_some]
          have hC_adj := h.cycle.2.2 i (by omega)
          have hC_mod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hC_mod] at hC_adj
          simpa only [hC_eq, List.getElem_append_left (by omega : i < C_out.length),
            List.getElem_append_left hi1] using hC_adj
  -- Verify `cycleCurve ν' γ' C' = f '' cycleCurve ν γ C`.
  have hreq : ∀ {x x' y : V} (hx : x = x') (hadj : G.Adj x y) (hadj' : G.Adj x' y),
      range (γ hadj) = range (γ hadj') := fun hx hadj hadj' ↦ by subst hx; rfl
  have hcurve_eq : cycleCurve ν' γ' C' = f '' cycleCurve ν γ C := by
    ext z
    simp only [mem_cycleCurve_iff, mem_image]
    constructor
    · rintro ⟨a, b, hab, ⟨i, hi, heq⟩, hz⟩
      by_cases hi_last : i = C_out.length
      · subst hi_last
        have hmod : (C_out.length + 1) % C'.length = 0 := by rw [← hC'_len, Nat.mod_self]
        simp only [hmod, hC'_get_last, hC'_get_out 0 (by omega)] at heq
        let u₀' : {w : V // w ∉ B} := ⟨C_out[0]'(by omega), hCout_out _ (List.getElem_mem _)⟩
        have hu₀'_val : u₀'.val = u₀ := (List.head_eq_getElem_zero hCout_ne).symm
        have hu₀'_adj : G.Adj u₀'.val v₁ := by rw [hu₀'_val]; exact hu₀_adj_v₁
        have hrange : range (γ' hab) = f '' range (γ hu₀_adj_v₁) := by
          have hba : (a = none ∧ b = some u₀') ∨ (a = some u₀' ∧ b = none) :=
            Sym2.eq_iff.mp heq
          rcases hba with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · change range ((((γ (wit u₀' hab.symm).property.2).map hQ.continuous).cast _ _).symm) = _
            rw [_root_.Path.symm_range]
            have hw : wit u₀' hab.symm = ⟨v₁, hv₁_in, hu₀'_adj⟩ := by
              simp only [wit, hu₀'_val, ↓reduceDIte]
            rw [hw]
            change range ((γ hu₀'_adj).map hQ.continuous) = _
            rw [range_map_eq, hreq hu₀'_val hu₀'_adj hu₀_adj_v₁]
          · change range (((γ (wit u₀' hab).property.2).map hQ.continuous).cast _ _) = _
            have hw : wit u₀' hab = ⟨v₁, hv₁_in, hu₀'_adj⟩ := by
              simp only [wit, hu₀'_val, ↓reduceDIte]
            rw [hw]
            change range ((γ hu₀'_adj).map hQ.continuous) = _
            rw [range_map_eq, hreq hu₀'_val hu₀'_adj hu₀_adj_v₁]
        rw [hrange] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        refine ⟨w, ?_, rfl⟩
        refine ⟨u₀, v₁, hu₀_adj_v₁, ⟨C.length - 1, by omega, ?_⟩, hw⟩
        have hmodC : (C.length - 1 + 1) % C.length = 0 := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        simp only [hmodC]
        have hC0 : C[0]'(by omega) = u₀ := by
          dsimp only [u₀]
          rw [List.head_eq_getElem_zero hCout_ne]
          simp [hC_eq, List.getElem_append_left (by omega : 0 < C_out.length)]
        have hClast : C[C.length - 1]'(by omega) = v₁ := by
          have hCne : C ≠ [] := by rw [hC_eq]; simp [hCin_ne]
          rw [← List.getLast_eq_getElem hCne]
          simp only [hC_eq, List.getLast_append_of_ne_nil _ hCin_ne, v₁]
        rw [hC0, hClast, Sym2.eq_swap]
      · by_cases hi_penult : i = C_out.length - 1
        · subst hi_penult
          have hmod : (C_out.length - 1 + 1) % C'.length = C_out.length := by
            rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
          simp only [hmod, hC'_get_last, hC'_get_out (C_out.length - 1) (by omega)] at heq
          let u₁' : {w : V // w ∉ B} :=
            ⟨C_out[C_out.length - 1]'(by omega), hCout_out _ (List.getElem_mem _)⟩
          have hu₁'_val : u₁'.val = u₁ := (List.getLast_eq_getElem hCout_ne).symm
          have hu₁'_adj : G.Adj u₁'.val v₀ := by rw [hu₁'_val]; exact hu₁_adj_v₀
          have hrange : range (γ' hab) = f '' range (γ hu₁_adj_v₀) := by
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · change range (((γ (wit u₁' hab).property.2).map hQ.continuous).cast _ _) = _
              have hw : wit u₁' hab = ⟨v₀, hv₀_in, hu₁'_adj⟩ := by
                simp only [wit, hu₁'_val, hu₀_ne_u₁.symm, ↓reduceDIte]
              rw [hw]
              change range ((γ hu₁'_adj).map hQ.continuous) = _
              rw [range_map_eq, hreq hu₁'_val hu₁'_adj hu₁_adj_v₀]
            · change range ((((γ
                (wit u₁' hab.symm).property.2).map hQ.continuous).cast _ _).symm) = _
              rw [_root_.Path.symm_range]
              have hw : wit u₁' hab.symm = ⟨v₀, hv₀_in, hu₁'_adj⟩ := by
                simp only [wit, hu₁'_val, hu₀_ne_u₁.symm, ↓reduceDIte]
              rw [hw]
              change range ((γ hu₁'_adj).map hQ.continuous) = _
              rw [range_map_eq, hreq hu₁'_val hu₁'_adj hu₁_adj_v₀]
          rw [hrange] at hz
          obtain ⟨w, hw, rfl⟩ := hz
          refine ⟨w, ?_, rfl⟩
          refine ⟨u₁, v₀, hu₁_adj_v₀, ⟨C_out.length - 1, by omega, ?_⟩, hw⟩
          have hmodC : (C_out.length - 1 + 1) % C.length = C_out.length := by
            rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
          simp only [hmodC]
          have h1 : C[C_out.length - 1]'(by omega) = u₁ := by
            dsimp only [u₁]
            rw [List.getLast_eq_getElem hCout_ne]
            simp [hC_eq, List.getElem_append_left (by omega : C_out.length - 1 < C_out.length)]
          have h2 : C[C_out.length]'(by omega) = v₀ := by
            dsimp only [v₀]
            rw [List.head_eq_getElem_zero hCin_ne]
            simp [hC_eq, List.getElem_append_right (le_refl C_out.length)]
          rw [h1, h2]
        · have hi1 : i + 1 < C_out.length := by omega
          have hmod : (i + 1) % C'.length = i + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod, hC'_get_out i (by omega), hC'_get_out (i + 1) hi1] at heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · change z ∈ range ((γ hab).map hQ.continuous) at hz
            rw [range_map_eq] at hz
            obtain ⟨w, hw, rfl⟩ := hz
            refine ⟨w, ?_, rfl⟩
            refine ⟨C_out[i]'(by omega), C_out[i + 1]'hi1, hab, ⟨i, by omega, ?_⟩, hw⟩
            have hmodC : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [hmodC]
            simp only [hC_eq, List.getElem_append_left (by omega : i < C_out.length),
              List.getElem_append_left hi1]
          · change z ∈ range ((γ hab).map hQ.continuous) at hz
            rw [range_map_eq] at hz
            obtain ⟨w, hw, rfl⟩ := hz
            refine ⟨w, ?_, rfl⟩
            refine ⟨C_out[i + 1]'hi1, C_out[i]'(by omega), hab, ⟨i, by omega, ?_⟩, hw⟩
            have hmodC : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [hmodC]
            simp only [hC_eq, List.getElem_append_left (by omega : i < C_out.length),
              List.getElem_append_left hi1, Sym2.eq_swap]
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨a, b, hab, ⟨i, hi, heq⟩, hw_range⟩ := hw
      by_cases hi_out : i + 1 < C_out.length
      · have hmodC : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmodC] at heq
        simp only [hC_eq, List.getElem_append_left (by omega : i < C_out.length),
          List.getElem_append_left hi_out] at heq
        let p1 : {w : V // w ∉ B} := ⟨C_out[i]'(by omega), hCout_out _ (List.getElem_mem _)⟩
        let p2 : {w : V // w ∉ B} := ⟨C_out[i + 1]'hi_out, hCout_out _ (List.getElem_mem _)⟩
        have hp_adj : G.Adj p1.val p2.val := by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hab
          · exact hab.symm
        refine ⟨some p1, some p2, hp_adj, ⟨i, by omega, ?_⟩, ?_⟩
        · have hmod' : (i + 1) % C'.length = i + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod', hC'_get_out i (by omega), hC'_get_out (i + 1) hi_out]
          rfl
        · change f w ∈ range ((γ hp_adj).map hQ.continuous)
          rw [range_map_eq]
          refine ⟨w, ?_, rfl⟩
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hw_range
          · rwa [h.drawing.range_symm] at hw_range
      · by_cases hi_penult : i = C_out.length - 1
        · subst hi_penult
          have hmodC : (C_out.length - 1 + 1) % C.length = C_out.length := by
            rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
          simp only [hmodC] at heq
          have h1 : C[C_out.length - 1]'(by omega) = u₁ := by
            dsimp only [u₁]
            rw [List.getLast_eq_getElem hCout_ne]
            simp [hC_eq, List.getElem_append_left (by omega : C_out.length - 1 < C_out.length)]
          have h2 : C[C_out.length]'(by omega) = v₀ := by
            dsimp only [v₀]
            rw [List.head_eq_getElem_zero hCin_ne]
            simp [hC_eq, List.getElem_append_right (le_refl C_out.length)]
          rw [h1, h2] at heq
          let u₁' : {w : V // w ∉ B} :=
            ⟨C_out[C_out.length - 1]'(by omega), hCout_out _ (List.getElem_mem _)⟩
          have hu₁'_val : u₁'.val = u₁ := (List.getLast_eq_getElem hCout_ne).symm
          have hu₁'_adj : G.Adj u₁'.val v₀ := by rw [hu₁'_val]; exact hu₁_adj_v₀
          have hadj' : (contractGraph G B).Adj (some u₁') none := ⟨v₀, hv₀_in, hu₁'_adj⟩
          refine ⟨some u₁', none, hadj', ⟨C_out.length - 1, by omega, ?_⟩, ?_⟩
          · have hmod' : (C_out.length - 1 + 1) % C'.length = C_out.length := by
              rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
            simp only [hmod', hC'_get_out (C_out.length - 1) (by omega), hC'_get_last]
            rfl
          · change f w ∈ range (((γ (wit u₁' hadj').property.2).map hQ.continuous).cast _ _)
            have hw' : wit u₁' hadj' = ⟨v₀, hv₀_in, hu₁'_adj⟩ := by
              simp only [wit, hu₁'_val, hu₀_ne_u₁.symm, ↓reduceDIte]
            rw [hw']
            change f w ∈ range ((γ hu₁'_adj).map hQ.continuous)
            rw [range_map_eq]
            refine ⟨w, ?_, rfl⟩
            have hwm : w ∈ range (γ hu₁_adj_v₀) := by
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hw_range
              · rwa [h.drawing.range_symm] at hw_range
            rwa [hreq hu₁'_val hu₁'_adj hu₁_adj_v₀]
        · by_cases hi_last : i = C.length - 1
          · subst hi_last
            have hmodC : (C.length - 1 + 1) % C.length = 0 := by
              rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
            simp only [hmodC] at heq
            have hC0 : C[0]'(by omega) = u₀ := by
              dsimp only [u₀]
              rw [List.head_eq_getElem_zero hCout_ne]
              simp [hC_eq, List.getElem_append_left (by omega : 0 < C_out.length)]
            have hClast : C[C.length - 1]'(by omega) = v₁ := by
              have hCne : C ≠ [] := by rw [hC_eq]; simp [hCin_ne]
              rw [← List.getLast_eq_getElem hCne]
              simp only [hC_eq, List.getLast_append_of_ne_nil _ hCin_ne, v₁]
            rw [hC0, hClast] at heq
            let u₀' : {w : V // w ∉ B} := ⟨C_out[0]'(by omega), hCout_out _ (List.getElem_mem _)⟩
            have hu₀'_val : u₀'.val = u₀ := (List.head_eq_getElem_zero hCout_ne).symm
            have hu₀'_adj : G.Adj u₀'.val v₁ := by rw [hu₀'_val]; exact hu₀_adj_v₁
            have hadj' : (contractGraph G B).Adj none (some u₀') :=
              ⟨v₁, hv₁_in, hu₀'_adj.symm⟩
            refine ⟨none, some u₀', hadj', ⟨C_out.length, by omega, ?_⟩, ?_⟩
            · have hmod' : (C_out.length + 1) % C'.length = 0 := by rw [← hC'_len, Nat.mod_self]
              simp only [hmod', hC'_get_last, hC'_get_out 0 (by omega)]
              rfl
            · change f w ∈ range ((((γ
                (wit u₀' hadj'.symm).property.2).map hQ.continuous).cast _ _).symm)
              rw [_root_.Path.symm_range]
              have hw' : wit u₀' hadj'.symm = ⟨v₁, hv₁_in, hu₀'_adj⟩ := by
                simp only [wit, hu₀'_val, ↓reduceDIte]
              rw [hw']
              change f w ∈ range ((γ hu₀'_adj).map hQ.continuous)
              rw [range_map_eq]
              refine ⟨w, ?_, rfl⟩
              have hwm : w ∈ range (γ hu₀_adj_v₁) := by
                rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rwa [h.drawing.range_symm] at hw_range
                · exact hw_range
              rwa [hreq hu₀'_val hu₀'_adj hu₀_adj_v₁]
          · -- Internal edge of `C_in`: both endpoints are in `B`, so `f w = 0 = ν' none`.
            have hi_ge : C_out.length ≤ i := by omega
            have hi1_lt : i + 1 < C.length := by omega
            have hmodC : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hi1_lt
            simp only [hmodC] at heq
            have ha_in : a ∈ B := by
              have h1 : C[i]'hi ∈ B := by
                rw [show C[i]'hi = C_in[i - C_out.length]'(by omega) by
                  simp [hC_eq, List.getElem_append_right hi_ge]]
                exact hCin_in _ (List.getElem_mem _)
              have h2 : C[i + 1]'hi1_lt ∈ B := by
                rw [show C[i + 1]'hi1_lt = C_in[i + 1 - C_out.length]'(by omega) by
                  simp [hC_eq, List.getElem_append_right (by omega : C_out.length ≤ i + 1)]]
                exact hCin_in _ (List.getElem_mem _)
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h1
              · exact h2
            have hb_in : b ∈ B := by
              have h1 : C[i]'hi ∈ B := by
                rw [show C[i]'hi = C_in[i - C_out.length]'(by omega) by
                  simp [hC_eq, List.getElem_append_right hi_ge]]
                exact hCin_in _ (List.getElem_mem _)
              have h2 : C[i + 1]'hi1_lt ∈ B := by
                rw [show C[i + 1]'hi1_lt = C_in[i + 1 - C_out.length]'(by omega) by
                  simp [hC_eq, List.getElem_append_right (by omega : C_out.length ≤ i + 1)]]
                exact hCin_in _ (List.getElem_mem _)
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h2
              · exact h1
            have hw_fh : w ∈ filledHull (cycleCurve ν γ (C_B.map Subtype.val)) := by
              have h1 := hB_ocd.edge_subset_filledHull
                (u := ⟨a, ha_in⟩) (v := ⟨b, hb_in⟩) hab hw_range
              rwa [cycleCurve_induce_eq] at h1
            have hfw0 : f w = 0 := hQ.maps_base w hw_fh
            rw [hfw0]
            have hnone_mem : (none : Option {w : V // w ∉ B}) ∈ C' := by simp [C']
            exact (mem_cycleCurve_iff.mp (hC'_cyc.vertex_mem_cycleCurve hnone_mem))
  have hJC' : IsJordanCurve (f '' cycleCurve ν γ C) :=
    hcurve_eq ▸ IsPlanarDrawing.isJordanCurve_cycleCurve hdraw' hC'_cyc
  have hfh_eq : filledHull (cycleCurve ν' γ' C') = f '' filledHull (cycleCurve ν γ C) := by
    rw [hcurve_eq]
    exact (hQ.image_filledHull h.isJordanCurve (filledHull_subcycle_subset h) hJC').symm
  refine ⟨ν', γ', C', ⟨hdraw', hC'_cyc, fun a ↦ ?_, fun a b hab ↦ ?_⟩, rfl⟩
  · rw [hfh_eq]
    cases a with
    | none =>
      exact ⟨ν v₀, h.vertex_mem_filledHull v₀, hB_maps v₀ hv₀_in⟩
    | some x =>
      exact ⟨ν x.val, h.vertex_mem_filledHull x.val, rfl⟩
  · rw [hfh_eq]
    cases a with
    | none =>
      cases b with
      | none => exact False.elim hab
      | some y =>
        let w := wit y hab.symm
        change range ((((γ w.property.2).map hQ.continuous).cast _ _).symm) ⊆ _
        rw [_root_.Path.symm_range]
        change range ((γ w.property.2).map hQ.continuous) ⊆ _
        rw [range_map_eq]
        exact image_mono (h.edge_subset_filledHull w.property.2)
    | some x =>
      cases b with
      | none =>
        let w := wit x hab
        change range (((γ w.property.2).map hQ.continuous).cast _ _) ⊆ _
        change range ((γ w.property.2).map hQ.continuous) ⊆ _
        rw [range_map_eq]
        exact image_mono (h.edge_subset_filledHull w.property.2)
      | some y =>
        change range ((γ hab).map hQ.continuous) ⊆ _
        rw [range_map_eq]
        exact image_mono (h.edge_subset_filledHull hab)

end DiskContraction

/-! ### 2. Exterior star-vertex extension (`starVertexGraph` and `addStarVertex_outerCycle`) -/

section StarExtension

variable {V : Type*}

/-- Add a new apex vertex `none` adjacent to every vertex `some x` with `x ∈ S`. -/
def starVertexGraph (G : SimpleGraph V) (S : Set V) : SimpleGraph (Option V) where
  Adj u v := match u, v with
    | some x, some y => G.Adj x y
    | some x, none => x ∈ S
    | none, some y => y ∈ S
    | none, none => False
  symm := ⟨fun u v huv ↦ by
    cases u <;> cases v
    · exact huv
    · exact huv
    · exact huv
    · exact huv.symm⟩
  loopless := ⟨fun u hu ↦ by
    cases u
    · exact hu
    · exact G.loopless.irrefl _ hu⟩

@[simp]
lemma starVertexGraph_adj_some_some {G : SimpleGraph V} {S : Set V} {x y : V} :
    (starVertexGraph G S).Adj (some x) (some y) ↔ G.Adj x y := Iff.rfl

@[simp]
lemma starVertexGraph_adj_some_none {G : SimpleGraph V} {S : Set V} {x : V} :
    (starVertexGraph G S).Adj (some x) none ↔ x ∈ S := Iff.rfl

@[simp]
lemma starVertexGraph_adj_none_some {G : SimpleGraph V} {S : Set V} {y : V} :
    (starVertexGraph G S).Adj none (some y) ↔ y ∈ S := Iff.rfl

lemma starVertexGraph_adj_none_none {G : SimpleGraph V} {S : Set V} :
    ¬ (starVertexGraph G S).Adj none none := id

/-- **Star-extension outer-cycle preservation**: given an outer-cycle drawing of `G` on `C`
partitioned into internally disjoint simple paths `P, Q : G.Walk a b` and a subset `S ⊆ P.support`
containing `a` and `b`, attaching a new exterior vertex `none` adjacent to `S` preserves
`IsOuterCycleDrawing` with outer cycle `none :: Q.support.map some`. -/
theorem addStarVertex_outerCycle {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsOuterCycleDrawing G ν γ C) {S : Set V} {a b : V} (hab : a ≠ b)
    (haS : a ∈ S) (hbS : b ∈ S) {P Q : G.Walk a b} (hP : P.IsPath) (hQ : Q.IsPath)
    (hdisjV : ∀ x, x ∈ P.support → x ∈ Q.support → x = a ∨ x = b)
    (hcovE : ∀ e, e ∈ cycleEdgeSet C ↔ e ∈ P.edges ∨ e ∈ Q.edges)
    (hdisjE : ∀ e, e ∈ P.edges → e ∉ Q.edges)
    (hS_sub : ∀ x ∈ S, x ∈ P.support) :
    ∃ (ν' : Option V → ℂ)
      (γ' : ∀ ⦃u v : Option V⦄, (starVertexGraph G S).Adj u v → _root_.Path (ν' u) (ν' v))
      (C' : List (Option V)),
      IsOuterCycleDrawing (starVertexGraph G S) ν' γ' C' ∧
      C' = none :: Q.support.map some := by
  have hQ_len : 2 ≤ Q.support.length := by
    have hpos : 1 ≤ Q.length := by
      cases Q with
      | nil => exact (hab rfl).elim
      | cons _ _ => simp
    rw [Walk.length_support]
    omega
  have hQ_head : Q.support[0]'(by omega) = a := by
    rw [← List.head_eq_getElem_zero Q.support_ne_nil, Walk.head_support]
  have hQ_last : Q.support[Q.support.length - 1]'(by omega) = b := by
    rw [← List.getLast_eq_getElem Q.support_ne_nil, Walk.getLast_support]
  have hQ_edge : ∀ (j : ℕ) (hj : j + 1 < Q.support.length),
      s(Q.support[j]'(by omega), Q.support[j + 1]'hj) ∈ Q.edges := fun j hj ↦ by
    have hlen_e : Q.edges.length = Q.support.length - 1 := by
      rw [Walk.length_edges, Walk.length_support]; omega
    have hj' : j < Q.edges.length := by omega
    have hmem : Q.edges[j]'hj' ∈ Q.edges := List.getElem_mem hj'
    have heq : Q.edges[j]'hj' = s(Q.support[j]'(by omega), Q.support[j + 1]'hj) := by
      simp only [Q.edges_eq_zipWith_support, List.getElem_zipWith, List.getElem_tail]
    rwa [← heq]
  have hp_exists : ∃ p ∈ cycleCurve ν γ C, p ∉ range (walkPath γ P) := by
    cases hQ_eq : Q with
    | nil => exact (hab rfl).elim
    | @cons _ q _ haq q' =>
      have haq_Q : s(a, q) ∈ Q.edges := by rw [hQ_eq]; simp
      have haq_C : s(a, q) ∈ cycleEdgeSet C := (hcovE _).mpr (Or.inr haq_Q)
      have haq_notP : s(a, q) ∉ P.edges := fun hP_mem ↦ hdisjE _ hP_mem haq_Q
      let tHalf : I := ⟨1 / 2, by norm_num, by norm_num⟩
      have htHalf : tHalf ∈ Ioo (0 : I) 1 := by
        constructor <;> exact Subtype.mk_lt_mk.mpr (by norm_num)
      refine ⟨γ haq tHalf, ?_, ?_⟩
      · rw [mem_cycleCurve_iff]
        exact ⟨a, q, haq, haq_C, mem_range_self tHalf⟩
      · intro hmem
        rw [mem_range_walkPath_iff_edges h.drawing] at hmem
        rcases hmem with hEq | ⟨u, v, huv, heP, hrange⟩
        · exact h.drawing.vertex_notMem_image_Ioo haq a ⟨tHalf, htHalf, hEq⟩
        · have hne_e : s(a, q) ≠ s(u, v) := fun heq ↦ haq_notP (heq ▸ heP)
          obtain ⟨s, hs⟩ := hrange
          rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) s.property with
            rfl | rfl | hs_ioo
          · rw [(γ huv).source] at hs
            exact h.drawing.vertex_notMem_image_Ioo haq u ⟨tHalf, htHalf, hs.symm⟩
          · rw [(γ huv).target] at hs
            exact h.drawing.vertex_notMem_image_Ioo haq v ⟨tHalf, htHalf, hs.symm⟩
          · exact disjoint_left.mp (h.drawing.disjoint_image_Ioo haq huv hne_e)
              ⟨tHalf, htHalf, rfl⟩ ⟨s, hs_ioo, hs⟩
  obtain ⟨p, hpC, hpP⟩ := hp_exists
  obtain ⟨e, he_sph, he_ball, he_arc, hea, heb, -⟩ :=
    exists_planeHomeomorph_arc_eq_std (α := π / 6) h.isJordanCurve
      (h.drawing.injective_walkPath hP hab)
      (by rw [cycleCurve_eq_range_union h.drawing hab hcovE]; exact subset_union_left)
      hpC hpP (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hea_bot : e (ν a) = starBotPt := by
    rw [hea, starBotPt_def]; push_cast; rfl
  have heb_top : e (ν b) = starTopPt := heb
  have harg_top : Complex.arg starTopPt = π / 6 := by
    rw [starTopPt_def]
    simpa only [Circle.coe_exp] using
      Circle.arg_exp (x := π / 6) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have harg_bot : Complex.arg starBotPt = -(π / 6) := by
    rw [starBotPt_def]
    simpa only [Circle.coe_exp] using
      Circle.arg_exp (x := -(π / 6)) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have he_Q : e '' range (walkPath γ Q) = stdComplArc (π / 6) := by
    ext w
    constructor
    · rintro ⟨z, hzQ, rfl⟩
      have hzC : z ∈ cycleCurve ν γ C := by
        rw [cycleCurve_eq_range_union h.drawing hab hcovE]; exact Or.inr hzQ
      have hnorm : ‖e z‖ = 1 := mem_sphere_zero_iff_norm.mp (he_sph ▸ mem_image_of_mem e hzC)
      rw [mem_stdComplArc_iff]
      refine ⟨hnorm, ?_⟩
      by_cases hmem : e z ∈ stdArc (π / 6)
      · rw [← he_arc] at hmem
        obtain ⟨z', hz'P, hz'eq⟩ := hmem
        have hzP : z ∈ range (walkPath γ P) := e.injective hz'eq ▸ hz'P
        have hinter : z ∈ ({ν a, ν b} : Set ℂ) :=
          range_walkPath_inter_eq_pair h.drawing hab hdisjV hdisjE ▸ ⟨hzP, hzQ⟩
        rcases hinter with rfl | rfl
        · rw [hea_bot, harg_bot, abs_neg, abs_of_pos (by linarith [Real.pi_pos])]
        · rw [heb_top, harg_top, abs_of_pos (by linarith [Real.pi_pos])]
      · rw [mem_stdArc_iff, not_and_or, not_le] at hmem
        exact (hmem.resolve_left (not_not.mpr hnorm)).le
    · intro hw
      obtain ⟨hnorm, harg⟩ := mem_stdComplArc_iff.mp hw
      have hw_sph : w ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hnorm
      rw [← he_sph] at hw_sph
      obtain ⟨z, hzC, rfl⟩ := hw_sph
      rw [cycleCurve_eq_range_union h.drawing hab hcovE] at hzC
      rcases hzC with hzP | hzQ
      · have hmem : e z ∈ stdArc (π / 6) := he_arc ▸ mem_image_of_mem e hzP
        have hle : |Complex.arg (e z)| ≤ π / 6 := (mem_stdArc_iff.mp hmem).2
        have habs : |Complex.arg (e z)| = π / 6 := le_antisymm hle harg
        have hexp : Complex.exp ((Complex.arg (e z) : ℂ) * Complex.I) = e z := by
          have h1 := Complex.norm_mul_exp_arg_mul_I (e z)
          simpa [hnorm] using h1
        rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
        · refine ⟨ν b, (walkPath γ Q).target_mem_range, ?_⟩
          rw [heb_top, starTopPt_def, ← hpos, hexp]
        · refine ⟨ν a, (walkPath γ Q).source_mem_range, ?_⟩
          rw [hea_bot, starBotPt_def, ← hneg, hexp]
      · exact ⟨z, hzQ, rfl⟩
  have hS_arc : ∀ x ∈ S, e (ν x) ∈ stdArc (π / 6) := fun x hxS ↦ by
    rw [← he_arc]
    exact ⟨ν x, vertex_mem_range_walkPath h.drawing P (hS_sub x hxS), rfl⟩
  have he_v_ball : ∀ x : V, e (ν x) ∈ closedBall (0 : ℂ) 1 := fun x ↦
    he_ball ▸ mem_image_of_mem e (h.vertex_mem_filledHull x)
  have he_v_ne_two : ∀ x : V, e (ν x) ≠ 2 := fun x hEq ↦ by
    have hle : ‖e (ν x)‖ ≤ 1 := mem_closedBall_zero_iff.mp (he_v_ball x)
    rw [hEq] at hle
    norm_num at hle
  let ν' : Option V → ℂ := fun u ↦
    match u with
    | some x => e (ν x)
    | none => 2
  let γ' : ∀ ⦃u v : Option V⦄, (starVertexGraph G S).Adj u v → _root_.Path (ν' u) (ν' v) :=
    fun u v huv ↦
      match u, v with
      | some x, some y => (γ huv).map e.continuous
      | none, some y => starSeg (e (ν y))
      | some x, none => (starSeg (e (ν x))).symm
      | none, none => False.elim huv
  have hstar_ioo_gt : ∀ {x : V} (hxS : x ∈ S) {z : ℂ},
      z ∈ starSeg (e (ν x)) '' Ioo (0 : I) 1 → 1 < ‖z‖ := fun {x} hxS z ⟨t, ht, htz⟩ ↦ by
    rw [← htz]
    exact norm_gt_one_starSeg (hS_arc x hxS) (ne_of_lt ht.2)
  have hstar_ioo_ne_two : ∀ {x : V} {z : ℂ},
      z ∈ starSeg (e (ν x)) '' Ioo (0 : I) 1 → z ≠ 2 := fun {x} z ⟨t, ht, htz⟩ h2 ↦ by
    have ht0 : t = 0 := injective_starSeg (he_v_ne_two x)
      (htz.trans (h2.trans (starSeg (e (ν x))).source.symm))
    exact ne_of_gt ht.1 ht0
  have hold_ioo_ball : ∀ {x y : V} (hxy : G.Adj x y) {z : ℂ},
      z ∈ e '' (γ hxy '' Ioo (0 : I) 1) → ‖z‖ ≤ 1 := fun hxy z hz ↦ by
    rcases hz with ⟨_, ⟨t, -, rfl⟩, rfl⟩
    exact mem_closedBall_zero_iff.mp (he_ball ▸ mem_image_of_mem e
      (h.edge_subset_filledHull hxy (mem_range_self t)))
  have hdraw' : (starVertexGraph G S).IsPlanarDrawing ν' γ' := by
    rw [isPlanarDrawing_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u v hEq
      cases u with
      | none =>
        cases v with
        | none => rfl
        | some y => exact (he_v_ne_two y hEq.symm).elim
      | some x =>
        cases v with
        | none => exact (he_v_ne_two x hEq).elim
        | some y => exact congrArg some (h.drawing.injective_vertex (e.injective hEq))
    · intro u v huv
      cases u with
      | none =>
        cases v with
        | none => exact False.elim huv
        | some y => exact injective_starSeg (he_v_ne_two y)
      | some x =>
        cases v with
        | none => exact _root_.Path.injective_symm_iff.mpr (injective_starSeg (he_v_ne_two x))
        | some y => exact e.injective.comp (h.drawing.injective_arc huv)
    · intro u v huv
      cases u with
      | none =>
        cases v with
        | none => exact False.elim huv
        | some y => exact _root_.Path.symm_range (starSeg (e (ν y)))
      | some x =>
        cases v with
        | none => exact (_root_.Path.symm_range (starSeg (e (ν x)))).symm
        | some y =>
          change range ((γ huv.symm).map e.continuous) = range ((γ huv).map e.continuous)
          rw [range_map_eq, range_map_eq, h.drawing.range_symm huv]
    · intro u v huv c hmem
      cases u with
      | none =>
        cases v with
        | none => exact False.elim huv
        | some y =>
          cases c with
          | none => exact hstar_ioo_ne_two hmem rfl
          | some w =>
            have h1 := hstar_ioo_gt huv hmem
            have h2 := mem_closedBall_zero_iff.mp (he_v_ball w)
            linarith
      | some x =>
        cases v with
        | none =>
          have hmem' : ν' c ∈ starSeg (e (ν x)) '' Ioo (0 : I) 1 := by
            rwa [image_Ioo_symm_eq (injective_starSeg (he_v_ne_two x))] at hmem
          cases c with
          | none => exact hstar_ioo_ne_two hmem' rfl
          | some w =>
            have h1 := hstar_ioo_gt huv hmem'
            have h2 := mem_closedBall_zero_iff.mp (he_v_ball w)
            linarith
        | some y =>
          have hmem' : ν' c ∈ e '' (γ huv '' Ioo (0 : I) 1) := by
            rwa [← image_Ioo_map_eq e.continuous]
          cases c with
          | none =>
            have hle := hold_ioo_ball huv hmem'
            change ‖(2 : ℂ)‖ ≤ 1 at hle
            norm_num at hle
          | some w =>
            obtain ⟨z, hz_ioo, hz_eq⟩ := hmem'
            exact h.drawing.vertex_notMem_image_Ioo huv w (e.injective hz_eq ▸ hz_ioo)
    · intro u₁ v₁ u₂ v₂ h1 h2 hne
      have hioo_star_disj : ∀ {x₁ x₂ : V} (hx1 : x₁ ∈ S) (hx2 : x₂ ∈ S) (hxne : x₁ ≠ x₂),
          Disjoint (starSeg (e (ν x₁)) '' Ioo (0 : I) 1) (starSeg (e (ν x₂)) '' Ioo (0 : I) 1) :=
        fun {x₁ x₂} hx1 hx2 hxne ↦ disjoint_left.mpr fun z hz1 hz2 ↦ by
          have hene : e (ν x₁) ≠ e (ν x₂) := fun hEq ↦
            hxne (h.drawing.injective_vertex (e.injective hEq))
          have hz_in : z ∈ range (starSeg (e (ν x₁))) ∩ range (starSeg (e (ν x₂))) :=
            ⟨image_subset_range _ _ hz1, image_subset_range _ _ hz2⟩
          rw [starSeg_inter_eq_two (hS_arc _ hx1) (hS_arc _ hx2) hene] at hz_in
          exact hstar_ioo_ne_two hz1 hz_in
      have hioo_old_star_disj : ∀ {x y w : V} (hxy : G.Adj x y) (hwS : w ∈ S),
          Disjoint (e '' (γ hxy '' Ioo (0 : I) 1)) (starSeg (e (ν w)) '' Ioo (0 : I) 1) :=
        fun hxy hwS ↦ disjoint_left.mpr fun z hz1 hz2 ↦ by
          linarith [hold_ioo_ball hxy hz1, hstar_ioo_gt hwS hz2]
      cases u₁ with
      | none =>
        cases v₁ with
        | none => exact False.elim h1
        | some y₁ =>
          cases u₂ with
          | none =>
            cases v₂ with
            | none => exact False.elim h2
            | some y₂ =>
              have hyne : y₁ ≠ y₂ := fun hEq ↦ hne (by subst hEq; rfl)
              exact hioo_star_disj h1 h2 hyne
          | some x₂ =>
            cases v₂ with
            | none =>
              have hyne : y₁ ≠ x₂ := fun hEq ↦ hne (by subst hEq; exact Sym2.eq_swap)
              change Disjoint _ ((starSeg (e (ν x₂))).symm '' Ioo (0 : I) 1)
              rw [image_Ioo_symm_eq (injective_starSeg (he_v_ne_two x₂))]
              exact hioo_star_disj h1 h2 hyne
            | some y₂ =>
              change Disjoint _ (((γ h2).map e.continuous) '' Ioo (0 : I) 1)
              rw [image_Ioo_map_eq e.continuous]
              exact (hioo_old_star_disj h2 h1).symm
      | some x₁ =>
        cases v₁ with
        | none =>
          change Disjoint ((starSeg (e (ν x₁))).symm '' Ioo (0 : I) 1) _
          rw [image_Ioo_symm_eq (injective_starSeg (he_v_ne_two x₁))]
          cases u₂ with
          | none =>
            cases v₂ with
            | none => exact False.elim h2
            | some y₂ =>
              have hxne : x₁ ≠ y₂ := fun hEq ↦ hne (by subst hEq; exact Sym2.eq_swap)
              exact hioo_star_disj h1 h2 hxne
          | some x₂ =>
            cases v₂ with
            | none =>
              have hxne : x₁ ≠ x₂ := fun hEq ↦ hne (by subst hEq; rfl)
              change Disjoint _ ((starSeg (e (ν x₂))).symm '' Ioo (0 : I) 1)
              rw [image_Ioo_symm_eq (injective_starSeg (he_v_ne_two x₂))]
              exact hioo_star_disj h1 h2 hxne
            | some y₂ =>
              change Disjoint _ (((γ h2).map e.continuous) '' Ioo (0 : I) 1)
              rw [image_Ioo_map_eq e.continuous]
              exact (hioo_old_star_disj h2 h1).symm
        | some y₁ =>
          change Disjoint (((γ h1).map e.continuous) '' Ioo (0 : I) 1) _
          rw [image_Ioo_map_eq e.continuous]
          cases u₂ with
          | none =>
            cases v₂ with
            | none => exact False.elim h2
            | some y₂ => exact hioo_old_star_disj h1 h2
          | some x₂ =>
            cases v₂ with
            | none =>
              change Disjoint _ ((starSeg (e (ν x₂))).symm '' Ioo (0 : I) 1)
              rw [image_Ioo_symm_eq (injective_starSeg (he_v_ne_two x₂))]
              exact hioo_old_star_disj h1 h2
            | some y₂ =>
              change Disjoint _ (((γ h2).map e.continuous) '' Ioo (0 : I) 1)
              rw [image_Ioo_map_eq e.continuous]
              have hne' : s(x₁, y₁) ≠ s(x₂, y₂) := fun hEq ↦ hne (by
                rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rfl
                · exact Sym2.eq_swap)
              exact disjoint_left.mpr fun z ⟨w₁, hw1, hzeq1⟩ ⟨w₂, hw2, hzeq2⟩ ↦
                disjoint_left.mp (h.drawing.disjoint_image_Ioo h1 h2 hne') hw1
                  (e.injective (hzeq1.trans hzeq2.symm) ▸ hw2)
  let C' : List (Option V) := none :: Q.support.map some
  have hC'_len : C'.length = Q.support.length + 1 := by simp [C']
  have hC'_get0 : C'[0]'(by omega) = none := rfl
  have hC'_get_succ : ∀ (j : ℕ) (hj : j < Q.support.length),
      C'[j + 1]'(by omega) = some (Q.support[j]'hj) := fun j hj ↦ by simp [C']
  have hC'_cyc : IsSimpleCycle (starVertexGraph G S) C' := by
    refine ⟨List.nodup_cons.mpr ⟨by simp, hQ.support_nodup.map (Option.some_injective V)⟩,
      by omega, fun i hi ↦ ?_⟩
    by_cases hi0 : i = 0
    · subst hi0
      have hmod : (0 + 1) % C'.length = 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod, hC'_get0, hC'_get_succ 0 (by omega), hQ_head, starVertexGraph_adj_none_some]
      exact haS
    · by_cases hilast : i = Q.support.length
      · subst hilast
        have hmod : (Q.support.length + 1) % C'.length = 0 := by rw [← hC'_len, Nat.mod_self]
        have hi_eq : Q.support.length = (Q.support.length - 1) + 1 := by omega
        simp only [hmod, hC'_get0]
        rw [show C'[Q.support.length]'hi = some (Q.support[Q.support.length - 1]'(by omega)) by
          have := hC'_get_succ (Q.support.length - 1) (by omega)
          simpa [Nat.sub_add_cancel (by omega : 1 ≤ Q.support.length)] using this]
        rw [hQ_last]
        exact hbS
      · have hj : i - 1 + 1 < Q.support.length := by omega
        have hmod : (i + 1) % C'.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        have h1 : C'[i]'hi = some (Q.support[i - 1]'(by omega)) := by
          have := hC'_get_succ (i - 1) (by omega)
          simpa [Nat.sub_add_cancel (by omega : 1 ≤ i)] using this
        have h2 : C'[i + 1]'(by omega) = some (Q.support[i - 1 + 1]'hj) := by
          have := hC'_get_succ (i - 1 + 1) hj
          simpa [Nat.sub_add_cancel (by omega : 1 ≤ i)] using this
        rw [h1, h2, starVertexGraph_adj_some_some]
        exact Q.edges_subset_edgeSet (hQ_edge (i - 1) hj)
  have hcurve_eq : cycleCurve ν' γ' C' = starOuterCurve := by
    rw [starOuterCurve_def]
    ext z
    simp only [mem_cycleCurve_iff, mem_union]
    constructor
    · rintro ⟨u, v, huv, ⟨i, hi, heq⟩, hz⟩
      by_cases hi0 : i = 0
      · subst hi0
        have hmod : (0 + 1) % C'.length = 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod, hC'_get0, hC'_get_succ 0 (by omega), hQ_head] at heq
        left; right
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · change z ∈ range (starSeg (e (ν a))) at hz
          rwa [hea_bot] at hz
        · change z ∈ range (starSeg (e (ν a))).symm at hz
          rwa [_root_.Path.symm_range, hea_bot] at hz
      · by_cases hilast : i = Q.support.length
        · subst hilast
          have hmod : (Q.support.length + 1) % C'.length = 0 := by rw [← hC'_len, Nat.mod_self]
          simp only [hmod, hC'_get0] at heq
          have h1 : C'[Q.support.length]'hi = some b := by
            rw [show C'[Q.support.length]'hi = some (Q.support[Q.support.length - 1]'(by omega)) by
              have := hC'_get_succ (Q.support.length - 1) (by omega)
              simpa [Nat.sub_add_cancel (by omega : 1 ≤ Q.support.length)] using this, hQ_last]
          rw [h1] at heq
          left; left
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · change z ∈ range (starSeg (e (ν b))).symm at hz
            rwa [_root_.Path.symm_range, heb_top] at hz
          · change z ∈ range (starSeg (e (ν b))) at hz
            rwa [heb_top] at hz
        · have hj : i - 1 + 1 < Q.support.length := by omega
          have hmod : (i + 1) % C'.length = i + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod] at heq
          have h1 : C'[i]'hi = some (Q.support[i - 1]'(by omega)) := by
            have := hC'_get_succ (i - 1) (by omega)
            simpa [Nat.sub_add_cancel (by omega : 1 ≤ i)] using this
          have h2 : C'[i + 1]'(by omega) = some (Q.support[i - 1 + 1]'hj) := by
            have := hC'_get_succ (i - 1 + 1) hj
            simpa [Nat.sub_add_cancel (by omega : 1 ≤ i)] using this
          rw [h1, h2] at heq
          right
          rw [← he_Q]
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · change z ∈ range ((γ huv).map e.continuous) at hz
            rw [range_map_eq] at hz
            obtain ⟨w, hw, rfl⟩ := hz
            refine ⟨w, ?_, rfl⟩
            rw [mem_range_walkPath_iff_edges h.drawing]
            exact Or.inr ⟨_, _, huv, hQ_edge (i - 1) hj, hw⟩
          · change z ∈ range ((γ huv).map e.continuous) at hz
            rw [range_map_eq] at hz
            obtain ⟨w, hw, rfl⟩ := hz
            refine ⟨w, ?_, rfl⟩
            rw [mem_range_walkPath_iff_edges h.drawing]
            exact Or.inr ⟨_, _, huv, by rw [Sym2.eq_swap]; exact hQ_edge (i - 1) hj, hw⟩
    · rintro ((hz_top | hz_bot) | hz_compl)
      · refine ⟨some b, none, hbS, ⟨Q.support.length, by omega, ?_⟩, ?_⟩
        · have hmod : (Q.support.length + 1) % C'.length = 0 := by rw [← hC'_len, Nat.mod_self]
          simp only [hmod, hC'_get0]
          rw [show C'[Q.support.length]'(by omega) = some b by
            rw [show C'[Q.support.length]'(by omega) =
                some (Q.support[Q.support.length - 1]'(by omega)) by
              have := hC'_get_succ (Q.support.length - 1) (by omega)
              simpa [Nat.sub_add_cancel (by omega : 1 ≤ Q.support.length)] using this, hQ_last]]
        · change z ∈ range (starSeg (e (ν b))).symm
          rwa [_root_.Path.symm_range, heb_top]
      · refine ⟨none, some a, haS, ⟨0, by omega, ?_⟩, ?_⟩
        · have hmod : (0 + 1) % C'.length = 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod, hC'_get0, hC'_get_succ 0 (by omega), hQ_head]
        · change z ∈ range (starSeg (e (ν a)))
          rwa [hea_bot]
      · rw [← he_Q] at hz_compl
        obtain ⟨w, hw, rfl⟩ := hz_compl
        rw [mem_range_walkPath_iff_edges h.drawing] at hw
        rcases hw with rfl | ⟨u, v, huv, heQ, hw_range⟩
        · refine ⟨none, some a, haS, ⟨0, by omega, ?_⟩, ?_⟩
          · have hmod : (0 + 1) % C'.length = 1 := Nat.mod_eq_of_lt (by omega)
            simp only [hmod, hC'_get0, hC'_get_succ 0 (by omega), hQ_head]
          · exact (starSeg (e (ν a))).target_mem_range
        · obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp heQ
          have hlen_e : Q.edges.length = Q.support.length - 1 := by
            rw [Walk.length_edges, Walk.length_support]; omega
          simp only [Q.edges_eq_zipWith_support, List.getElem_zipWith,
            List.getElem_tail] at hjeq
          refine ⟨some u, some v, huv, ⟨j + 1, by omega, ?_⟩, ?_⟩
          · have hmod : (j + 1 + 1) % C'.length = j + 2 := Nat.mod_eq_of_lt (by omega)
            simp only [hmod, hC'_get_succ j (by omega), hC'_get_succ (j + 1) (by omega)]
            rcases Sym2.eq_iff.mp hjeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]
            · rw [h1, h2, Sym2.eq_swap]
          · change e w ∈ range ((γ huv).map e.continuous)
            rw [range_map_eq]
            exact ⟨w, hw_range, rfl⟩
  refine ⟨ν', γ', C', ⟨hdraw', hC'_cyc, fun u ↦ ?_, fun u v huv ↦ ?_⟩, rfl⟩
  · rw [hcurve_eq]
    cases u with
    | none =>
      exact subset_filledHull
        (by rw [starOuterCurve_def]; exact Or.inl (Or.inl (starSeg starTopPt).source_mem_range))
    | some x => exact closedBall_subset_filledHull_starOuterCurve (he_v_ball x)
  · rw [hcurve_eq]
    cases u with
    | none =>
      cases v with
      | none => exact False.elim huv
      | some y => exact starSeg_range_subset_filledHull_starOuterCurve (hS_arc y huv)
    | some x =>
      cases v with
      | none =>
        change range (starSeg (e (ν x))).symm ⊆ _
        rw [_root_.Path.symm_range]
        exact starSeg_range_subset_filledHull_starOuterCurve (hS_arc x huv)
      | some y =>
        change range ((γ huv).map e.continuous) ⊆ _
        rw [range_map_eq]
        exact Subset.trans (he_ball ▸ image_mono (h.edge_subset_filledHull huv))
          closedBall_subset_filledHull_starOuterCurve

end StarExtension

end ChenYuPlanar
