module

public import PaperLib.Topology.SurfaceMappingClass.AnnulusSpanning
public import Mathlib.Geometry.Manifold.ChartedSpace

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Planar Disk Covers and Embedded Surface Graphs

Core definitions and graph-extension primitives for topological surfaces:

- `TopologicalSpace.exists_finite_openEmbedding_cover_complex`: every compact topological
  2-manifold admits a finite cover by planar open embeddings `φ i : ℂ → S` whose unit disks
  `φ i '' ball 0 1` cover `S`.
- `TopologicalSpace.EmbeddedSurfaceGraph`: a finite topological graph embedded in `S` (finite
  vertex set and finite family of simple edge arcs meeting only at endpoints in `verts`).
- `TopologicalSpace.exists_extend_by_jordanCurve`: extending an `EmbeddedSurfaceGraph` along a
  planar Jordan curve `φ '' Γ` that meets `G.carrier` in finitely many points.
-/

@[expose] public section

noncomputable section

open Complex Metric Real Set TauCeti Topology
open scoped unitInterval

namespace TopologicalSpace

/-! ### 1. Finite Planar Disk Cover of a Compact 2-Manifold -/

section PlanarDiskCover

private def complexToBall (z : ℂ) : ball (0 : ℂ) 1 :=
  ⟨((1 / (1 + ‖z‖) : ℝ) : ℂ) * z, by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg zero_le_one (by linarith [norm_nonneg z]))]
    have hpos : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
    rw [one_div, inv_mul_lt_iff₀ hpos, mul_one]
    linarith⟩

private def ballToComplex (w : ball (0 : ℂ) 1) : ℂ :=
  ((1 / (1 - ‖(w : ℂ)‖) : ℝ) : ℂ) * (w : ℂ)

private lemma complexToBall_left_inv (z : ℂ) : ballToComplex (complexToBall z) = z := by
  have hpos : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hnorm : ‖(complexToBall z : ℂ)‖ = ‖z‖ / (1 + ‖z‖) := by
    change ‖((1 / (1 + ‖z‖) : ℝ) : ℂ) * z‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg zero_le_one hpos.le)]
    ring
  unfold ballToComplex
  rw [hnorm]
  change ((1 / (1 - ‖z‖ / (1 + ‖z‖)) : ℝ) : ℂ) *
    (((1 / (1 + ‖z‖) : ℝ) : ℂ) * z) = z
  rw [← mul_assoc, ← Complex.ofReal_mul]
  have hfac : (1 / (1 - ‖z‖ / (1 + ‖z‖))) * (1 / (1 + ‖z‖)) = 1 := by
    field_simp [hpos.ne']
    ring
  rw [hfac, Complex.ofReal_one, one_mul]

private lemma complexToBall_right_inv (w : ball (0 : ℂ) 1) :
    complexToBall (ballToComplex w) = w := by
  apply Subtype.ext
  have hw : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.mp w.property
  have hpos : 0 < 1 - ‖(w : ℂ)‖ := by linarith
  have hnorm : ‖ballToComplex w‖ = ‖(w : ℂ)‖ / (1 - ‖(w : ℂ)‖) := by
    unfold ballToComplex
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg zero_le_one hpos.le)]
    ring
  change ((1 / (1 + ‖ballToComplex w‖) : ℝ) : ℂ) * ballToComplex w = (w : ℂ)
  rw [hnorm]
  unfold ballToComplex
  rw [← mul_assoc, ← Complex.ofReal_mul]
  have hfac :
      (1 / (1 + ‖(w : ℂ)‖ / (1 - ‖(w : ℂ)‖))) * (1 / (1 - ‖(w : ℂ)‖)) = 1 := by
    field_simp [hpos.ne']
    ring
  rw [hfac, Complex.ofReal_one, one_mul]

private def complexBallHomeo : ℂ ≃ₜ ball (0 : ℂ) 1 where
  toFun := complexToBall
  invFun := ballToComplex
  left_inv := complexToBall_left_inv
  right_inv := complexToBall_right_inv
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hne : ∀ z : ℂ, 1 + ‖z‖ ≠ 0 := fun z ↦ by linarith [norm_nonneg z]
    exact (Complex.continuous_ofReal.comp
      (continuous_const.div (continuous_const.add continuous_norm) hne)).mul continuous_id
  continuous_invFun := by
    have hne : ∀ w : ball (0 : ℂ) 1, 1 - ‖(w : ℂ)‖ ≠ 0 := fun w ↦ by
      have := mem_ball_zero_iff.mp w.property; linarith
    exact (Complex.continuous_ofReal.comp
      (continuous_const.div (continuous_const.sub continuous_subtypeVal.norm) hne)).mul
      continuous_subtypeVal

/-- Every compact topological 2-manifold admits a finite cover by planar open embeddings
`φ i : ℂ → S` whose unit disks `φ i '' ball 0 1` cover `S`. -/
theorem exists_finite_openEmbedding_cover_complex
    {S E : Type*} [TopologicalSpace S] [CompactSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2) :
    ∃ (N : ℕ) (φ : Fin N → ℂ → S),
      (∀ i, IsOpenEmbedding (φ i)) ∧
      (⋃ i, φ i '' ball (0 : ℂ) 1 = univ) := by
  classical
  let eLin : E ≃ₗ[ℝ] ℂ :=
    LinearEquiv.ofFinrankEq E ℂ (by rw [hE, Complex.finrank_real_complex])
  let L : E ≃ₜ ℂ :=
    { toEquiv := eLin.toEquiv
      continuous_toFun := eLin.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := eLin.symm.toLinearMap.continuous_of_finiteDimensional }
  have hex : ∀ x : S,
      ∃ φ : ℂ → S, IsOpenEmbedding φ ∧ x ∈ φ '' ball (0 : ℂ) 1 := by
    intro x
    let e := chartAt E x
    have hx_src : x ∈ e.source := mem_chart_source E x
    have hx_tgt : e x ∈ e.target := e.map_source hx_src
    have hopen : IsOpen (L '' e.target) := L.isOpenMap _ e.open_target
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen (L (e x)) ⟨e x, hx_tgt, rfl⟩
    let z₀ : ℂ := L (e x)
    let g_emb : ℂ → ℂ := fun z ↦ z₀ + ((r : ℂ) * (complexBallHomeo z : ℂ))
    have hg_open : IsOpenEmbedding g_emb := by
      have h1 : IsOpenEmbedding (fun w : ball (0 : ℂ) 1 ↦ (w : ℂ)) :=
        isOpen_ball.isOpenEmbedding_subtypeVal
      have h2 : IsOpenEmbedding (fun z : ℂ ↦ (complexBallHomeo z : ℂ)) :=
        h1.comp complexBallHomeo.isOpenEmbedding
      have h3 : IsOpenEmbedding (fun z : ℂ ↦ (r : ℂ) * (complexBallHomeo z : ℂ)) :=
        (Homeomorph.mulLeft₀ (r : ℂ)
          (Complex.ofReal_ne_zero.mpr hr_pos.ne')).isOpenEmbedding.comp h2
      exact (Homeomorph.addLeft z₀).isOpenEmbedding.comp h3
    have hg_mem : ∀ z : ℂ, L.symm (g_emb z) ∈ e.target := fun z ↦ by
      have hz_ball : g_emb z ∈ ball z₀ r := by
        rw [mem_ball, dist_eq_norm]
        have hsub : g_emb z - z₀ = (r : ℂ) * (complexBallHomeo z : ℂ) := by
          dsimp [g_emb]; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        have hlt : ‖(complexBallHomeo z : ℂ)‖ < 1 :=
          mem_ball_zero_iff.mp (complexBallHomeo z).property
        nlinarith
      obtain ⟨y, hy, hyL⟩ := hr_sub hz_ball
      have : L.symm (g_emb z) = y := by rw [← hyL, L.symm_apply_apply]
      rwa [this]
    let ψ_tgt : ℂ → e.target := fun z ↦ ⟨L.symm (g_emb z), hg_mem z⟩
    have hψ_cont : Continuous ψ_tgt :=
      (L.symm.continuous.comp hg_open.continuous).subtype_mk hg_mem
    have hψ_open : IsOpenEmbedding ψ_tgt := by
      have hcomp : IsOpenEmbedding (Subtype.val ∘ ψ_tgt) := by
        change IsOpenEmbedding (L.symm ∘ g_emb)
        exact L.symm.isOpenEmbedding.comp hg_open
      refine ⟨⟨Topology.IsInducing.of_comp hψ_cont continuous_subtypeVal hcomp.isInducing,
        fun a b h ↦ hcomp.injective (congrArg Subtype.val h)⟩, ?_⟩
      have hrng : range ψ_tgt = Subtype.val ⁻¹' range (Subtype.val ∘ ψ_tgt) := by
        ext ⟨y, hy⟩; simp [Function.comp, Subtype.ext_iff]
      rw [hrng]
      exact hcomp.isOpen_range.preimage continuous_subtypeVal
    let φ : ℂ → S := fun z ↦ e.symm (L.symm (g_emb z))
    have hφ_eq : φ = Subtype.val ∘ e.toHomeomorphSourceTarget.symm ∘ ψ_tgt := by
      ext z; rfl
    have hφ_open : IsOpenEmbedding φ := by
      rw [hφ_eq]
      exact e.open_source.isOpenEmbedding_subtypeVal.comp
        (e.toHomeomorphSourceTarget.symm.isOpenEmbedding.comp hψ_open)
    have hφ0 : φ 0 = x := by
      have h0 : (complexBallHomeo 0 : ℂ) = 0 := by
        change ((1 / (1 + ‖(0 : ℂ)‖) : ℝ) : ℂ) * 0 = 0; simp
      have hg0 : g_emb 0 = L (e x) := by simp [g_emb, h0, z₀]
      dsimp only [φ]
      rw [hg0, L.symm_apply_apply, e.left_inv hx_src]
    exact ⟨φ, hφ_open, ⟨0, mem_ball_self zero_lt_one, hφ0⟩⟩
  let φ_all : S → ℂ → S := fun x ↦ (hex x).choose
  have hφ_open : ∀ x, IsOpenEmbedding (φ_all x) := fun x ↦ (hex x).choose_spec.1
  have hφ_mem : ∀ x, x ∈ φ_all x '' ball (0 : ℂ) 1 := fun x ↦ (hex x).choose_spec.2
  have hcov : (univ : Set S) ⊆ ⋃ x : S, φ_all x '' ball (0 : ℂ) 1 := fun x _ ↦
    mem_iUnion.mpr ⟨x, hφ_mem x⟩
  obtain ⟨F, hF⟩ :=
    isCompact_univ.elim_finite_subcover (fun x : S ↦ φ_all x '' ball (0 : ℂ) 1)
    (fun x ↦ (hφ_open x).isOpenMap _ isOpen_ball) hcov
  let eF : Fin F.card ≃ F := F.equivFin.symm
  refine ⟨F.card, fun i ↦ φ_all (eF i).val, fun i ↦ hφ_open (eF i).val, ?_⟩
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨y, hyF, hxy⟩ := mem_iUnion₂.mp (hF (mem_univ x))
  exact ⟨eF.symm ⟨y, hyF⟩, by simpa using hxy⟩

end PlanarDiskCover

/-! ### 2. Embedded Surface Graphs and Extension Along a Jordan Curve -/

section SurfaceGraphDefs

/-- A finite topological graph embedded in a surface `S`: a finite vertex set `verts` and a
finite family of simple edge arcs meeting only at endpoints in `verts`. -/
structure EmbeddedSurfaceGraph (S : Type*) [TopologicalSpace S] where
  /-- Finite set of vertices embedded in `S`. -/
  verts : Finset S
  /-- Number of embedded edges. -/
  numEdges : ℕ
  /-- Continuous parametrized edge arcs indexed by `Fin numEdges`. -/
  edge : Fin numEdges → C(I, S)
  /-- Each edge arc is injective (a simple arc). -/
  edge_injective : ∀ e, Function.Injective (edge e)
  /-- Endpoints of every edge lie in `verts`. -/
  edge_endpoints : ∀ e, edge e 0 ∈ verts ∧ edge e 1 ∈ verts
  /-- Open edge interiors are disjoint from `verts`. -/
  edge_open_disjoint_verts : ∀ e, ∀ t ∈ Ioo (0 : I) 1, edge e t ∉ verts
  /-- Open edge interiors are disjoint from all other edges. -/
  edge_open_disjoint_edge : ∀ e₁ e₂, e₁ ≠ e₂ →
    ∀ t₁ ∈ Ioo (0 : I) 1, ∀ t₂ : I, edge e₁ t₁ ≠ edge e₂ t₂

namespace EmbeddedSurfaceGraph

variable {S : Type*} [TopologicalSpace S]

/-- The underlying point-set carrier of an embedded surface graph. -/
def carrier (G : EmbeddedSurfaceGraph S) : Set S :=
  (G.verts : Set S) ∪ ⋃ e : Fin G.numEdges, range (G.edge e)

@[simp]
theorem mem_carrier_iff (G : EmbeddedSurfaceGraph S) (x : S) :
    x ∈ G.carrier ↔ x ∈ G.verts ∨ ∃ e : Fin G.numEdges, x ∈ range (G.edge e) := by
  simp [carrier]

/-- The empty embedded graph with no vertices and no edges. -/
def empty : EmbeddedSurfaceGraph S where
  verts := ∅
  numEdges := 0
  edge := Fin.elim0
  edge_injective e := e.elim0
  edge_endpoints e := e.elim0
  edge_open_disjoint_verts e := e.elim0
  edge_open_disjoint_edge e := e.elim0

@[simp]
theorem empty_verts : (empty : EmbeddedSurfaceGraph S).verts = ∅ := rfl

@[simp]
theorem empty_numEdges : (empty : EmbeddedSurfaceGraph S).numEdges = 0 := rfl

@[simp]
theorem empty_carrier : (empty : EmbeddedSurfaceGraph S).carrier = ∅ := by
  ext x; simp [carrier]

theorem isCompact_carrier (G : EmbeddedSurfaceGraph S) : IsCompact G.carrier :=
  G.verts.finite_toSet.isCompact.union
    (isCompact_iUnion fun e ↦ isCompact_range (G.edge e).continuous)

theorem isClosed_carrier [T2Space S] (G : EmbeddedSurfaceGraph S) : IsClosed G.carrier :=
  G.isCompact_carrier.isClosed

end EmbeddedSurfaceGraph

private lemma circle_exp_eq_of_abs_sub_lt {x y : ℝ} (hlt : |x - y| < 2 * π)
    (h : Circle.exp x = Circle.exp y) : x = y := by
  have hval : Complex.exp ((x : ℂ) * Complex.I) = Complex.exp ((y : ℂ) * Complex.I) := by
    have := congrArg Subtype.val h
    simpa [Circle.coe_exp] using this
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hval
  have him : x = y + (k : ℝ) * (2 * π) := by
    have := congrArg Complex.im hk
    simpa [mul_comm] using this
  have hdiff : x - y = (k : ℝ) * (2 * π) := by linarith
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h2 : |x - y| = |(k : ℝ)| * (2 * π) := by
      rw [hdiff, abs_mul, abs_of_pos Real.two_pi_pos]
    nlinarith [Real.two_pi_pos]
  rw [hk0, Int.cast_zero, zero_mul] at hdiff
  linarith

private lemma subdivide_arc_by_finset {S : Type*} [TopologicalSpace S]
    (γ : C(I, S)) (hγ : Function.Injective γ) (V : Finset S)
    (h0 : γ 0 ∈ V) (h1 : γ 1 ∈ V) :
    ∃ (m : ℕ) (sub : Fin m → C(I, S)),
      (∀ j, Function.Injective (sub j)) ∧
      (∀ j, sub j 0 ∈ V ∧ sub j 1 ∈ V) ∧
      (∀ j, ∀ t ∈ Ioo (0 : I) 1, sub j t ∉ V) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ →
        ∀ t₁ ∈ Ioo (0 : I) 1, ∀ t₂ : I, sub j₁ t₁ ≠ sub j₂ t₂) ∧
      (∀ j, ∀ t ∈ Ioo (0 : I) 1, ∃ s ∈ Ioo (0 : I) 1, sub j t = γ s) ∧
      (⋃ j, range (sub j) = range γ) := by
  classical
  have hpre_fin : (γ ⁻¹' (V : Set S)).Finite := V.finite_toSet.preimage hγ.injOn
  let T : Finset I := hpre_fin.toFinset
  have h0T : (0 : I) ∈ T := hpre_fin.mem_toFinset.mpr (Finset.mem_coe.mpr h0)
  have h1T : (1 : I) ∈ T := hpre_fin.mem_toFinset.mpr (Finset.mem_coe.mpr h1)
  have hcard : 2 ≤ T.card := by
    have hsub : ({0, 1} : Finset I) ⊆ T := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hne01 : (0 : I) ≠ 1 := by intro h; have := congrArg Subtype.val h; norm_num at this
    calc 2 = ({0, 1} : Finset I).card := (Finset.card_pair hne01).symm
      _ ≤ T.card := Finset.card_le_card hsub
  let eT : Fin T.card ≃o T := T.orderIsoOfFin rfl
  let m : ℕ := T.card - 1
  have hm : m + 1 = T.card := Nat.sub_add_cancel (by omega)
  let pt : Fin (m + 1) → I := fun j ↦ (eT ⟨j.val, by omega⟩).val
  have hpt_strict : StrictMono pt := fun i j hij ↦ eT.strictMono hij
  have hpt_mem : ∀ j, γ (pt j) ∈ V := fun j ↦
    Finset.mem_coe.mp (hpre_fin.mem_toFinset.mp (eT ⟨j.val, by omega⟩).property)
  have hpt0 : pt ⟨0, by omega⟩ = 0 := by
    apply Subtype.ext
    refine le_antisymm ?_ (pt ⟨0, by omega⟩).property.1
    let idx := eT.symm ⟨0, h0T⟩
    have hle : (⟨0, by omega⟩ : Fin T.card) ≤ idx := Nat.zero_le _
    have hmono : ((eT ⟨0, by omega⟩ : T) : I) ≤ ((eT idx : T) : I) := eT.monotone hle
    have hinv : eT idx = ⟨0, h0T⟩ := eT.apply_symm_apply ⟨0, h0T⟩
    rw [hinv] at hmono
    exact hmono
  have hptm : pt ⟨m, by omega⟩ = 1 := by
    apply Subtype.ext
    refine le_antisymm (pt ⟨m, by omega⟩).property.2 ?_
    let idx := eT.symm ⟨1, h1T⟩
    have hle : idx ≤ (⟨m, by omega⟩ : Fin T.card) := by
      change idx.val ≤ m; omega
    have hmono : ((eT idx : T) : I) ≤ ((eT ⟨m, by omega⟩ : T) : I) := eT.monotone hle
    have hinv : eT idx = ⟨1, h1T⟩ := eT.apply_symm_apply ⟨1, h1T⟩
    rw [hinv] at hmono
    exact hmono
  let seg : Fin m → C(I, I) := fun j ↦
    ⟨fun t ↦ ⟨(1 - (t : ℝ)) * (pt ⟨j.val, by omega⟩ : ℝ) +
        (t : ℝ) * (pt ⟨j.val + 1, by omega⟩ : ℝ), by
      have ha := (pt ⟨j.val, by omega⟩).property
      have hb := (pt ⟨j.val + 1, by omega⟩).property
      constructor <;> nlinarith [t.property.1, t.property.2, ha.1, ha.2, hb.1, hb.2]⟩,
      ((continuous_const.sub continuous_subtypeVal).mul continuous_const |>.add
        (continuous_subtypeVal.mul continuous_const)).subtype_mk _⟩
  have hseg_lt : ∀ j : Fin m,
      (pt ⟨j.val, by omega⟩ : ℝ) < (pt ⟨j.val + 1, by omega⟩ : ℝ) :=
    fun j ↦ hpt_strict (by change j.val < j.val + 1; omega)
  have hseg_inj : ∀ j : Fin m, Function.Injective (seg j) := fun j s t hst ↦ by
    have hval := congrArg Subtype.val hst
    dsimp [seg] at hval
    have hlt := hseg_lt j
    exact Subtype.ext (by nlinarith)
  have hseg_open : ∀ (j : Fin m) (t : I), t ∈ Ioo (0 : I) 1 →
      (pt ⟨j.val, by omega⟩ : ℝ) < (seg j t : ℝ) ∧
      (seg j t : ℝ) < (pt ⟨j.val + 1, by omega⟩ : ℝ) := fun j t ht ↦ by
    dsimp [seg]
    have hlt := hseg_lt j
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    constructor <;> nlinarith
  have hseg_closed : ∀ (j : Fin m) (t : I),
      (pt ⟨j.val, by omega⟩ : ℝ) ≤ (seg j t : ℝ) ∧
      (seg j t : ℝ) ≤ (pt ⟨j.val + 1, by omega⟩ : ℝ) := fun j t ↦ by
    dsimp [seg]
    have hlt := hseg_lt j
    constructor <;> nlinarith [t.property.1, t.property.2]
  refine ⟨m, fun j ↦ γ.comp (seg j), fun j ↦ hγ.comp (hseg_inj j), ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have h0' : seg j 0 = pt ⟨j.val, by omega⟩ := Subtype.ext (by simp [seg])
    have h1' : seg j 1 = pt ⟨j.val + 1, by omega⟩ := Subtype.ext (by simp [seg])
    exact ⟨by simp [h0', hpt_mem], by simp [h1', hpt_mem]⟩
  · intro j t ht hV
    have hmemT : seg j t ∈ T := hpre_fin.mem_toFinset.mpr (Finset.mem_coe.mpr hV)
    let idx := eT.symm ⟨seg j t, hmemT⟩
    have hval : (eT idx : I) = seg j t := by simp [idx]
    have ho := hseg_open j t ht
    have hgt : j.val < idx.val := by
      by_contra hle; push Not at hle
      have hmono : (eT idx : I) ≤ pt ⟨j.val, by omega⟩ := eT.monotone hle
      rw [hval] at hmono
      exact not_lt_of_ge hmono ho.1
    have hlt : idx.val < j.val + 1 := by
      by_contra hle; push Not at hle
      have hmono : pt ⟨j.val + 1, by omega⟩ ≤ (eT idx : I) := eT.monotone hle
      rw [hval] at hmono
      exact not_lt_of_ge hmono ho.2
    omega
  · intro j₁ j₂ hne t₁ ht₁ t₂ heq
    have hse := hγ heq
    have ho₁ := hseg_open j₁ t₁ ht₁
    have hc₂ := hseg_closed j₂ t₂
    rw [hse] at ho₁
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hmono :
          (pt ⟨j₁.val + 1, by omega⟩ : ℝ) ≤ (pt ⟨j₂.val, by omega⟩ : ℝ) :=
        hpt_strict.monotone (by change j₁.val + 1 ≤ j₂.val; omega)
      linarith [ho₁.2, hc₂.1]
    · have hmono :
          (pt ⟨j₂.val + 1, by omega⟩ : ℝ) ≤ (pt ⟨j₁.val, by omega⟩ : ℝ) :=
        hpt_strict.monotone (by change j₂.val + 1 ≤ j₁.val; omega)
      linarith [ho₁.1, hc₂.2]
  · intro j t ht
    have ho := hseg_open j t ht
    have h0le : (0 : ℝ) ≤ (pt ⟨j.val, by omega⟩ : ℝ) := (pt ⟨j.val, by omega⟩).property.1
    have hle1 : (pt ⟨j.val + 1, by omega⟩ : ℝ) ≤ 1 := (pt ⟨j.val + 1, by omega⟩).property.2
    exact ⟨seg j t, ⟨lt_of_le_of_lt h0le ho.1, lt_of_lt_of_le ho.2 hle1⟩, rfl⟩
  · ext x
    simp only [mem_iUnion, mem_range]
    constructor
    · rintro ⟨j, t, rfl⟩; exact ⟨seg j t, rfl⟩
    · rintro ⟨s, rfl⟩
      let S_le : Finset (Fin (m + 1)) := Finset.univ.filter fun j ↦ pt j ≤ s
      have h0le : (⟨0, by omega⟩ : Fin (m + 1)) ∈ S_le := by
        simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and, hpt0]
        exact s.property.1
      let jmax := S_le.max' ⟨_, h0le⟩
      have hjmax_le : pt jmax ≤ s := (Finset.mem_filter.mp (S_le.max'_mem _)).2
      by_cases hlast : jmax.val = m
      · have hs1 : s = 1 := le_antisymm s.property.2 (by
          have : jmax = ⟨m, by omega⟩ := Fin.ext hlast
          rw [this, hptm] at hjmax_le; exact hjmax_le)
        have hm_pos : 0 < m := by omega
        refine ⟨⟨m - 1, by omega⟩, 1, ?_⟩
        have h1' : seg ⟨m - 1, by omega⟩ 1 = 1 := by
          apply Subtype.ext
          change (1 - (1 : ℝ)) * (pt ⟨m - 1, by omega⟩ : ℝ) +
            (1 : ℝ) * (pt ⟨m - 1 + 1, by omega⟩ : ℝ) = (1 : ℝ)
          have hidx : (⟨m - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          rw [sub_self, zero_mul, zero_add, one_mul, hidx, hptm]; rfl
        simp [h1', hs1]
      · have hjlt : jmax.val < m := by omega
        let j : Fin m := ⟨jmax.val, hjlt⟩
        have hs_lt : s < pt ⟨j.val + 1, by omega⟩ := by
          by_contra hge; push Not at hge
          have hmem : (⟨j.val + 1, by omega⟩ : Fin (m + 1)) ∈ S_le := by
            simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and]; exact hge
          have hle := S_le.le_max' _ hmem
          have hle' : jmax.val + 1 ≤ jmax.val := hle
          omega
        have hdiff : 0 < (pt ⟨j.val + 1, by omega⟩ : ℝ) - (pt ⟨j.val, by omega⟩ : ℝ) :=
          sub_pos.mpr (hseg_lt j)
        let t_val : ℝ := ((s : ℝ) - (pt ⟨j.val, by omega⟩ : ℝ)) /
          ((pt ⟨j.val + 1, by omega⟩ : ℝ) - (pt ⟨j.val, by omega⟩ : ℝ))
        have hs_ge : (pt ⟨j.val, by omega⟩ : ℝ) ≤ (s : ℝ) := hjmax_le
        have hs_lt' : (s : ℝ) < (pt ⟨j.val + 1, by omega⟩ : ℝ) := hs_lt
        have ht_mem : t_val ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hs_ge) hdiff.le, (div_le_one hdiff).mpr (by linarith)⟩
        refine ⟨j, ⟨t_val, ht_mem⟩, congrArg γ (Subtype.ext ?_)⟩
        change (1 - t_val) * (pt ⟨j.val, by omega⟩ : ℝ) +
          t_val * (pt ⟨j.val + 1, by omega⟩ : ℝ) = (s : ℝ)
        dsimp [t_val]
        field_simp [hdiff.ne']
        ring

private lemma subdivide_jordanCurve_by_finset {S : Type*} [TopologicalSpace S]
    {φ : ℂ → S} (hφ : IsOpenEmbedding φ) {Γ : Set ℂ} (hΓ : IsJordanCurve Γ)
    (V : Finset S) (hV_sub : (V : Set S) ⊆ φ '' Γ) (hV_card : 2 ≤ V.card) :
    ∃ (m : ℕ) (arcs : Fin m → C(I, S)),
      (∀ j, Function.Injective (arcs j)) ∧
      (∀ j, arcs j 0 ∈ V ∧ arcs j 1 ∈ V) ∧
      (∀ j, ∀ t ∈ Ioo (0 : I) 1, arcs j t ∉ V) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ →
        ∀ t₁ ∈ Ioo (0 : I) 1, ∀ t₂ : I, arcs j₁ t₁ ≠ arcs j₂ t₂) ∧
      (⋃ j, range (arcs j) = φ '' Γ) := by
  classical
  obtain ⟨e, heS, -, -⟩ := hΓ.exists_homeomorph_image_sphere
  let circToS : Circle → S := fun c ↦ φ (e (c : ℂ))
  have hcirc_cont : Continuous circToS :=
    hφ.continuous.comp (e.continuous.comp continuous_subtypeVal)
  have hcirc_inj : Function.Injective circToS := fun c₁ c₂ h ↦
    Subtype.ext (e.injective (hφ.injective h))
  have hcirc_rng : range circToS = φ '' Γ := by
    ext x
    simp only [mem_range, mem_image, circToS]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨e (c : ℂ),
        heS ▸ ⟨(c : ℂ), mem_sphere_zero_iff_norm.mpr (Circle.norm_coe c), rfl⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      rw [← heS] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact ⟨mkCircle w (mem_sphere_zero_iff_norm.mp hw), rfl⟩
  let ang : Circle → ℝ := fun c ↦
    if 0 ≤ Complex.arg (c : ℂ) then Complex.arg (c : ℂ) else Complex.arg (c : ℂ) + 2 * π
  have hang_mem : ∀ c : Circle, ang c ∈ Ico (0 : ℝ) (2 * π) := fun c ↦ by
    dsimp only [ang]
    have hlo := Complex.neg_pi_lt_arg (c : ℂ)
    have hhi := Complex.arg_le_pi (c : ℂ)
    split_ifs with h
    · exact ⟨h, by linarith [Real.pi_pos]⟩
    · exact ⟨by linarith, by linarith⟩
  have hang_exp : ∀ c : Circle, Circle.exp (ang c) = c := fun c ↦ by
    dsimp only [ang]
    split_ifs with h
    · exact Circle.exp_arg c
    · rw [Circle.exp_add, Circle.exp_arg, Circle.exp_two_pi, mul_one]
  have hang_inj : Function.Injective ang := fun c₁ c₂ h ↦ by
    rw [← hang_exp c₁, ← hang_exp c₂, h]
  have hv_ex : ∀ v : V, ∃ c : Circle, circToS c = v.val := fun v ↦
    mem_range.mp (hcirc_rng ▸ hV_sub v.property)
  let cOfV : V → Circle := fun v ↦ (hv_ex v).choose
  have hcOfV : ∀ v : V, circToS (cOfV v) = v.val := fun v ↦ (hv_ex v).choose_spec
  have hcOfV_inj : Function.Injective cOfV := fun v₁ v₂ h ↦
    Subtype.ext (by rw [← hcOfV v₁, ← hcOfV v₂, h])
  let Θ : Finset ℝ := V.attach.image fun v ↦ ang (cOfV v)
  have hΘ_card : Θ.card = V.card := by
    change (Finset.image (ang ∘ cOfV) V.attach).card = V.card
    rw [Finset.card_image_of_injective _ (hang_inj.comp hcOfV_inj), Finset.card_attach]
  have hm_ge : 2 ≤ Θ.card := hΘ_card ▸ hV_card
  let m : ℕ := Θ.card
  let eΘ : Fin m ≃o Θ := Θ.orderIsoOfFin rfl
  let θ : ℕ → ℝ := fun j ↦
    if h : j < m then (eΘ ⟨j, h⟩ : ℝ) else (eΘ ⟨0, by omega⟩ : ℝ) + 2 * π
  have hθ_mem : ∀ j : Fin m, θ j.val ∈ Ico (0 : ℝ) (2 * π) := fun j ↦ by
    have hmem : (eΘ j : ℝ) ∈ Θ := (eΘ j).property
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hmem
    have : θ j.val = (eΘ j : ℝ) := by simp [θ, j.isLt]
    rw [this, ← hv]; exact hang_mem _
  have hθ_strict : ∀ i j : ℕ, i < j → j ≤ m → θ i < θ j := fun i j hij hjm ↦ by
    by_cases hj : j < m
    · have hi : i < m := by omega
      simp only [θ, hi, hj, ↓reduceDIte]
      exact eΘ.strictMono (show (⟨i, hi⟩ : Fin m) < ⟨j, hj⟩ from hij)
    · have hi : i < m := by omega
      simp only [θ, hi, hj, ↓reduceDIte]
      have h0 := hθ_mem ⟨0, by omega⟩
      have hi' := hθ_mem ⟨i, hi⟩
      simp only [θ, hi, show 0 < m by omega, ↓reduceDIte] at h0 hi'
      linarith [h0.1, hi'.2]
  have hθ_step_lt : ∀ j : Fin m, θ (j.val + 1) - θ j.val < 2 * π := fun j ↦ by
    by_cases h1 : j.val + 1 < m
    · have h0 := hθ_mem j
      have h2 := hθ_mem ⟨j.val + 1, h1⟩
      linarith [h0.1, h2.2]
    · have hjeq : j.val + 1 = m := by omega
      have hjpos : 0 < j.val := by omega
      have hlt0 : θ 0 < θ j.val := hθ_strict 0 j.val hjpos (by omega)
      have hm_eq : θ (j.val + 1) = θ 0 + 2 * π := by
        simp [θ, hjeq, show 0 < m by omega]
      linarith
  have hθ_V : ∀ j : ℕ, j ≤ m → circToS (Circle.exp (θ j)) ∈ V := fun j hjm ↦ by
    by_cases hj : j < m
    · have hmem : θ j ∈ Θ := by simp [θ, hj, (eΘ ⟨j, hj⟩).property]
      obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hmem
      rw [← hv, hang_exp, hcOfV]; exact v.property
    · have hjeq : j = m := by omega
      have h0 : θ j = θ 0 + 2 * π := by simp [θ, hjeq, show 0 < m by omega]
      rw [h0, Circle.exp_add, Circle.exp_two_pi, mul_one]
      have hmem : θ 0 ∈ Θ := by simp [θ, show 0 < m by omega, (eΘ ⟨0, by omega⟩).property]
      obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hmem
      rw [← hv, hang_exp, hcOfV]; exact v.property
  let lin : Fin m → I → ℝ := fun j t ↦
    (1 - (t : ℝ)) * θ j.val + (t : ℝ) * θ (j.val + 1)
  let arcs : Fin m → C(I, S) := fun j ↦
    ⟨fun t ↦ circToS (Circle.exp (lin j t)),
      hcirc_cont.comp (Circle.exp.continuous.comp
        ((continuous_const.sub continuous_subtypeVal).mul continuous_const |>.add
          (continuous_subtypeVal.mul continuous_const)))⟩
  have hlin_open : ∀ (j : Fin m) (t : I), t ∈ Ioo (0 : I) 1 →
      θ j.val < lin j t ∧ lin j t < θ (j.val + 1) := fun j t ht ↦ by
    have hlt := hθ_strict j.val (j.val + 1) (by omega) (by omega)
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    dsimp [lin]; constructor <;> nlinarith
  have hlin_closed : ∀ (j : Fin m) (t : I),
      θ j.val ≤ lin j t ∧ lin j t ≤ θ (j.val + 1) := fun j t ↦ by
    have hlt := hθ_strict j.val (j.val + 1) (by omega) (by omega)
    dsimp [lin]; constructor <;> nlinarith [t.property.1, t.property.2]
  have hlin_range : ∀ (j : Fin m) (t : I),
      θ 0 ≤ lin j t ∧ lin j t ≤ θ 0 + 2 * π := fun j t ↦ by
    have hc := hlin_closed j t
    have hlo : θ 0 ≤ θ j.val := by
      by_cases hj0 : j.val = 0
      · rw [hj0]
      · exact (hθ_strict 0 j.val (by omega) (by omega)).le
    have hhi : θ (j.val + 1) ≤ θ 0 + 2 * π := by
      have hm_eq : θ m = θ 0 + 2 * π := by simp [θ, show 0 < m by omega]
      rw [← hm_eq]
      by_cases hjm : j.val + 1 = m
      · rw [hjm]
      · exact (hθ_strict (j.val + 1) m (by omega) le_rfl).le
    exact ⟨hlo.trans hc.1, hc.2.trans hhi⟩
  refine ⟨m, arcs, ?_, ?_, ?_, ?_, ?_⟩
  · intro j s t hst
    have hexp := hcirc_inj hst
    have hdiff : |lin j s - lin j t| < 2 * π := by
      have heq : lin j s - lin j t = ((s : ℝ) - (t : ℝ)) * (θ (j.val + 1) - θ j.val) := by
        dsimp [lin]; ring
      rw [heq, abs_mul]
      have hpos : 0 < θ (j.val + 1) - θ j.val :=
        sub_pos.mpr (hθ_strict j.val (j.val + 1) (by omega) (by omega))
      rw [abs_of_pos hpos]
      have hst_le : |(s : ℝ) - (t : ℝ)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [s.property.1, s.property.2, t.property.1,
            t.property.2]
      nlinarith [hθ_step_lt j]
    have hlin_eq := circle_exp_eq_of_abs_sub_lt hdiff hexp
    have hpos : 0 < θ (j.val + 1) - θ j.val :=
      sub_pos.mpr (hθ_strict j.val (j.val + 1) (by omega) (by omega))
    exact Subtype.ext (by dsimp [lin] at hlin_eq; nlinarith)
  · intro j
    have h0' : lin j 0 = θ j.val := by simp [lin]
    have h1' : lin j 1 = θ (j.val + 1) := by simp [lin]
    exact ⟨by simp [arcs, h0', hθ_V j.val (by omega)],
      by simp [arcs, h1', hθ_V (j.val + 1) (by omega)]⟩
  · intro j t ht hV
    have hv_eq : circToS (cOfV ⟨arcs j t, hV⟩) = arcs j t := hcOfV ⟨arcs j t, hV⟩
    have hc_eq : cOfV ⟨arcs j t, hV⟩ = Circle.exp (lin j t) := hcirc_inj hv_eq
    have hang_memΘ : ang (cOfV ⟨arcs j t, hV⟩) ∈ Θ :=
      Finset.mem_image.mpr ⟨⟨arcs j t, hV⟩, Finset.mem_attach _ _, rfl⟩
    let i := eΘ.symm ⟨ang (cOfV ⟨arcs j t, hV⟩), hang_memΘ⟩
    have hθi : θ i.val = ang (cOfV ⟨arcs j t, hV⟩) := by simp [θ, i.isLt, i]
    have hexp_eq : Circle.exp (θ i.val) = Circle.exp (lin j t) := by
      rw [hθi, hang_exp, hc_eq]
    have ho := hlin_open j t ht
    have hlo : θ 0 ≤ θ j.val := by
      by_cases hj0 : j.val = 0
      · rw [hj0]
      · exact (hθ_strict 0 j.val (by omega) (by omega)).le
    have hhi : θ (j.val + 1) ≤ θ 0 + 2 * π := by
      have hm_eq : θ m = θ 0 + 2 * π := by simp [θ, show 0 < m by omega]
      rw [← hm_eq]
      by_cases hjm : j.val + 1 = m
      · rw [hjm]
      · exact (hθ_strict (j.val + 1) m (by omega) le_rfl).le
    have hi_lo : θ 0 ≤ θ i.val := by
      by_cases hi0 : i.val = 0
      · rw [hi0]
      · exact (hθ_strict 0 i.val (by omega) (by omega)).le
    have hi_hi : θ i.val < θ 0 + 2 * π := by
      have hm_eq : θ m = θ 0 + 2 * π := by simp [θ, show 0 < m by omega]
      rw [← hm_eq]; exact hθ_strict i.val m i.isLt le_rfl
    have habs : |θ i.val - lin j t| < 2 * π := by
      rw [abs_lt]; constructor <;> linarith [ho.1, ho.2]
    have heq := circle_exp_eq_of_abs_sub_lt habs hexp_eq
    rw [← heq] at ho
    have hgt : j.val < i.val := by
      by_contra hle; push Not at hle
      have : θ i.val ≤ θ j.val := by
        rcases eq_or_lt_of_le hle with h | hlt
        · rw [h]
        · exact (hθ_strict i.val j.val hlt (by omega)).le
      linarith [ho.1]
    have hlt : i.val < j.val + 1 := by
      by_contra hle; push Not at hle
      have : θ (j.val + 1) ≤ θ i.val := by
        rcases eq_or_lt_of_le hle with h | hlt
        · rw [h]
        · exact (hθ_strict (j.val + 1) i.val hlt (by omega)).le
      linarith [ho.2]
    omega
  · intro j₁ j₂ hne t₁ ht₁ t₂ heq
    have hexp := hcirc_inj heq
    have ho₁ := hlin_open j₁ t₁ ht₁
    have hc₂ := hlin_closed j₂ t₂
    have hr₂ := hlin_range j₂ t₂
    have hlo₁ : θ 0 ≤ θ j₁.val := by
      by_cases h : j₁.val = 0
      · rw [h]
      · exact (hθ_strict 0 j₁.val (by omega) (by omega)).le
    have hhi₁ : θ (j₁.val + 1) ≤ θ 0 + 2 * π := by
      have hm_eq : θ m = θ 0 + 2 * π := by simp [θ, show 0 < m by omega]
      rw [← hm_eq]
      by_cases h : j₁.val + 1 = m
      · rw [h]
      · exact (hθ_strict (j₁.val + 1) m (by omega) le_rfl).le
    have habs : |lin j₁ t₁ - lin j₂ t₂| < 2 * π := by
      rw [abs_lt]; constructor <;> linarith [ho₁.1, ho₁.2, hr₂.1, hr₂.2]
    have hlin_eq := circle_exp_eq_of_abs_sub_lt habs hexp
    rw [hlin_eq] at ho₁
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hmono : θ (j₁.val + 1) ≤ θ j₂.val := by
        rcases eq_or_lt_of_le (show j₁.val + 1 ≤ j₂.val by omega) with he | hl
        · rw [he]
        · exact (hθ_strict _ _ hl (by omega)).le
      linarith [ho₁.2, hc₂.1]
    · have hmono : θ (j₂.val + 1) ≤ θ j₁.val := by
        rcases eq_or_lt_of_le (show j₂.val + 1 ≤ j₁.val by omega) with he | hl
        · rw [he]
        · exact (hθ_strict _ _ hl (by omega)).le
      linarith [ho₁.1, hc₂.2]
  · ext x
    rw [← hcirc_rng]
    simp only [mem_iUnion, mem_range]
    constructor
    · rintro ⟨j, t, rfl⟩; exact ⟨Circle.exp (lin j t), rfl⟩
    · rintro ⟨c, rfl⟩
      let a : ℝ := if θ 0 ≤ ang c then ang c else ang c + 2 * π
      have ha_exp : Circle.exp a = c := by
        dsimp only [a]
        split_ifs with h
        · exact hang_exp c
        · rw [Circle.exp_add, hang_exp, Circle.exp_two_pi, mul_one]
      have ha_mem : θ 0 ≤ a ∧ a < θ 0 + 2 * π := by
        have hc := hang_mem c
        have h0 := hθ_mem ⟨0, by omega⟩
        dsimp only [a]
        split_ifs with h
        · exact ⟨h, by linarith [hc.2, h0.1]⟩
        · push Not at h; exact ⟨by linarith [hc.1, h0.2], by linarith⟩
      let S_le : Finset (Fin m) := Finset.univ.filter fun j ↦ θ j.val ≤ a
      have h0le : (⟨0, by omega⟩ : Fin m) ∈ S_le := by simp [S_le, ha_mem.1]
      let j := S_le.max' ⟨_, h0le⟩
      have hj_le : θ j.val ≤ a := (Finset.mem_filter.mp (S_le.max'_mem _)).2
      have ha_lt : a < θ (j.val + 1) := by
        by_cases h1 : j.val + 1 < m
        · by_contra hge; push Not at hge
          have hmem : (⟨j.val + 1, h1⟩ : Fin m) ∈ S_le := by simp [S_le, hge]
          have hle := S_le.le_max' _ hmem
          have hle' : j.val + 1 ≤ j.val := hle
          omega
        · have heq : j.val + 1 = m := by omega
          have hm_eq : θ (j.val + 1) = θ 0 + 2 * π := by simp [θ, heq, show 0 < m by omega]
          rw [hm_eq]; exact ha_mem.2
      have hdiff : 0 < θ (j.val + 1) - θ j.val :=
        sub_pos.mpr (hθ_strict j.val (j.val + 1) (by omega) (by omega))
      let t_val : ℝ := (a - θ j.val) / (θ (j.val + 1) - θ j.val)
      have ht_mem : t_val ∈ Icc (0 : ℝ) 1 := ⟨
        div_nonneg (sub_nonneg.mpr hj_le) hdiff.le,
        (div_le_one hdiff).mpr (by linarith)⟩
      refine ⟨j, ⟨t_val, ht_mem⟩, ?_⟩
      change circToS (Circle.exp (lin j ⟨t_val, ht_mem⟩)) = circToS c
      rw [← ha_exp]
      congr 2
      change (1 - t_val) * θ j.val + t_val * θ (j.val + 1) = a
      dsimp [t_val]
      field_simp [hdiff.ne']
      ring

/-- **Extending an embedded surface graph along a Jordan curve**: given an `EmbeddedSurfaceGraph`
`G` and a planar Jordan curve `Γ` in a chart `φ` whose image `φ '' Γ` meets `G.carrier` in
finitely many points, there exists an `EmbeddedSurfaceGraph` `G'` with
`G'.carrier = G.carrier ∪ φ '' Γ`. -/
theorem exists_extend_by_jordanCurve {S : Type*} [TopologicalSpace S]
    (G : EmbeddedSurfaceGraph S) {φ : ℂ → S} (hφ : IsOpenEmbedding φ)
    {Γ : Set ℂ} (hΓ : IsJordanCurve Γ)
    (hfin : ((φ '' Γ) ∩ G.carrier).Finite) :
    ∃ G' : EmbeddedSurfaceGraph S, G'.carrier = G.carrier ∪ φ '' Γ := by
  classical
  obtain ⟨e, heS, -, -⟩ := hΓ.exists_homeomorph_image_sphere
  have h1Γ : (e (1 : ℂ)) ∈ Γ := heS ▸ ⟨1, by simp, rfl⟩
  have hm1Γ : (e (-1 : ℂ)) ∈ Γ := heS ▸ ⟨-1, by simp, rfl⟩
  let V_Γ : Finset S := hfin.toFinset ∪ {φ (e 1), φ (e (-1))}
  have hV_Γ_sub : (V_Γ : Set S) ⊆ φ '' Γ := by
    intro x hx
    simp only [V_Γ, Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, mem_union,
      Finset.mem_coe, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with h | rfl | rfl
    · exact (hfin.mem_toFinset.mp h).1
    · exact ⟨e 1, h1Γ, rfl⟩
    · exact ⟨e (-1), hm1Γ, rfl⟩
  have hV_Γ_card : 2 ≤ V_Γ.card := by
    have hne : φ (e 1) ≠ φ (e (-1)) := fun h ↦ by
      have := e.injective (hφ.injective h); norm_num at this
    calc 2 = ({φ (e 1), φ (e (-1))} : Finset S).card := (Finset.card_pair hne).symm
      _ ≤ V_Γ.card := Finset.card_le_card Finset.subset_union_right
  have hinter_sub : (φ '' Γ) ∩ G.carrier ⊆ (V_Γ : Set S) := fun x hx ↦
    Finset.mem_coe.mpr (Finset.mem_union_left _ (hfin.mem_toFinset.mpr hx))
  let V' : Finset S := G.verts ∪ V_Γ
  have hold_sub : ∀ k : Fin G.numEdges,
      ∃ (m : ℕ) (sub : Fin m → C(I, S)),
        (∀ j, Function.Injective (sub j)) ∧
        (∀ j, sub j 0 ∈ V' ∧ sub j 1 ∈ V') ∧
        (∀ j, ∀ t ∈ Ioo (0 : I) 1, sub j t ∉ V') ∧
        (∀ j₁ j₂, j₁ ≠ j₂ →
          ∀ t₁ ∈ Ioo (0 : I) 1, ∀ t₂ : I, sub j₁ t₁ ≠ sub j₂ t₂) ∧
        (∀ j, ∀ t ∈ Ioo (0 : I) 1, ∃ s ∈ Ioo (0 : I) 1, sub j t = G.edge k s) ∧
        (⋃ j, range (sub j) = range (G.edge k)) := fun k ↦
    subdivide_arc_by_finset (G.edge k) (G.edge_injective k) V'
      (Finset.mem_union_left _ (G.edge_endpoints k).1)
      (Finset.mem_union_left _ (G.edge_endpoints k).2)
  let mOld : Fin G.numEdges → ℕ := fun k ↦ (hold_sub k).choose
  let subOld : ∀ k : Fin G.numEdges, Fin (mOld k) → C(I, S) :=
    fun k ↦ (hold_sub k).choose_spec.choose
  have hOld_spec : ∀ k : Fin G.numEdges,
      (∀ j, Function.Injective (subOld k j)) ∧
      (∀ j, subOld k j 0 ∈ V' ∧ subOld k j 1 ∈ V') ∧
      (∀ j, ∀ t ∈ Ioo (0 : I) 1, subOld k j t ∉ V') ∧
      (∀ j₁ j₂, j₁ ≠ j₂ →
        ∀ t₁ ∈ Ioo (0 : I) 1, ∀ t₂ : I, subOld k j₁ t₁ ≠ subOld k j₂ t₂) ∧
      (∀ j, ∀ t ∈ Ioo (0 : I) 1, ∃ s ∈ Ioo (0 : I) 1, subOld k j t = G.edge k s) ∧
      (⋃ j, range (subOld k j) = range (G.edge k)) :=
    fun k ↦ (hold_sub k).choose_spec.choose_spec
  obtain ⟨mNew, subNew, hNew_inj, hNew_end, hNew_open, hNew_disj, hNew_rng⟩ :=
    subdivide_jordanCurve_by_finset hφ hΓ V_Γ hV_Γ_sub hV_Γ_card
  let Idx := (Σ k : Fin G.numEdges, Fin (mOld k)) ⊕ Fin mNew
  let allEdge : Idx → C(I, S) := fun i ↦ match i with
    | Sum.inl ⟨k, j⟩ => subOld k j
    | Sum.inr j => subNew j
  have hAll_inj : ∀ i : Idx, Function.Injective (allEdge i) := by
    rintro (⟨k, j⟩ | j)
    · exact (hOld_spec k).1 j
    · exact hNew_inj j
  have hAll_end : ∀ i : Idx, allEdge i 0 ∈ V' ∧ allEdge i 1 ∈ V' := by
    rintro (⟨k, j⟩ | j)
    · exact (hOld_spec k).2.1 j
    · exact ⟨Finset.mem_union_right _ (hNew_end j).1, Finset.mem_union_right _ (hNew_end j).2⟩
  have hNew_not_G : ∀ (j : Fin mNew) (t : I),
      t ∈ Ioo (0 : I) 1 → subNew j t ∉ G.carrier := by
    intro j t ht hG
    have hΓmem : subNew j t ∈ φ '' Γ := hNew_rng ▸ mem_iUnion.mpr ⟨j, mem_range_self t⟩
    exact hNew_open j t ht (Finset.mem_coe.mp (hinter_sub ⟨hΓmem, hG⟩))
  have hOld_not_Γ : ∀ (k : Fin G.numEdges) (j : Fin (mOld k)) (t : I),
      t ∈ Ioo (0 : I) 1 → subOld k j t ∉ φ '' Γ := by
    intro k j t ht hΓmem
    have hGmem : subOld k j t ∈ G.carrier := by
      rw [EmbeddedSurfaceGraph.mem_carrier_iff]
      right; refine ⟨k, ?_⟩
      rw [← (hOld_spec k).2.2.2.2.2]
      exact mem_iUnion.mpr ⟨j, mem_range_self t⟩
    exact (hOld_spec k).2.2.1 j t ht (Finset.mem_union_right _
      (Finset.mem_coe.mp (hinter_sub ⟨hΓmem, hGmem⟩)))
  have hAll_open_V : ∀ (i : Idx) (t : I), t ∈ Ioo (0 : I) 1 → allEdge i t ∉ V' := by
    rintro (⟨k, j⟩ | j) t ht hV
    · exact (hOld_spec k).2.2.1 j t ht hV
    · rcases Finset.mem_union.mp hV with hGv | hVΓ
      · exact hNew_not_G j t ht ((EmbeddedSurfaceGraph.mem_carrier_iff G _).mpr (Or.inl hGv))
      · exact hNew_open j t ht hVΓ
  have hAll_disj : ∀ i₁ i₂ : Idx, i₁ ≠ i₂ →
      ∀ t₁ ∈ Ioo (0 : I) 1, ∀ t₂ : I, allEdge i₁ t₁ ≠ allEdge i₂ t₂ := by
    rintro (⟨k₁, j₁⟩ | j₁) (⟨k₂, j₂⟩ | j₂) hne t₁ ht₁ t₂ heq
    · by_cases hk : k₁ = k₂
      · subst hk
        have hjne : j₁ ≠ j₂ := fun h ↦ hne (by subst h; rfl)
        exact (hOld_spec k₁).2.2.2.1 j₁ j₂ hjne t₁ ht₁ t₂ heq
      · obtain ⟨s₁, hs₁, he₁⟩ := (hOld_spec k₁).2.2.2.2.1 j₁ t₁ ht₁
        have hmem₂ : subOld k₂ j₂ t₂ ∈ range (G.edge k₂) :=
          (hOld_spec k₂).2.2.2.2.2 ▸ mem_iUnion.mpr ⟨j₂, mem_range_self t₂⟩
        obtain ⟨s₂, hs₂⟩ := hmem₂
        exact G.edge_open_disjoint_edge k₁ k₂ hk s₁ hs₁ s₂ (by rw [← he₁, heq, hs₂])
    · exact hOld_not_Γ k₁ j₁ t₁ ht₁
        (heq ▸ hNew_rng ▸ mem_iUnion.mpr ⟨j₂, mem_range_self t₂⟩)
    · have hGmem : subOld k₂ j₂ t₂ ∈ G.carrier := by
        rw [EmbeddedSurfaceGraph.mem_carrier_iff]; right
        exact ⟨k₂, (hOld_spec k₂).2.2.2.2.2 ▸
          mem_iUnion.mpr ⟨j₂, mem_range_self t₂⟩⟩
      exact hNew_not_G j₁ t₁ ht₁ (heq ▸ hGmem)
    · exact hNew_disj j₁ j₂ (fun h ↦ hne (congrArg Sum.inr h)) t₁ ht₁ t₂ heq
  let eIdx : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  let G' : EmbeddedSurfaceGraph S :=
    { verts := V'
      numEdges := Fintype.card Idx
      edge := fun i ↦ allEdge (eIdx i)
      edge_injective := fun i ↦ hAll_inj (eIdx i)
      edge_endpoints := fun i ↦ hAll_end (eIdx i)
      edge_open_disjoint_verts := fun i ↦ hAll_open_V (eIdx i)
      edge_open_disjoint_edge := fun i₁ i₂ hne ↦
        hAll_disj (eIdx i₁) (eIdx i₂) (fun h ↦ hne (eIdx.injective h)) }
  refine ⟨G', ?_⟩
  ext x
  simp only [EmbeddedSurfaceGraph.carrier, G', mem_union, Finset.mem_coe, mem_iUnion, mem_range]
  constructor
  · rintro (hV | ⟨i, t, rfl⟩)
    · rcases Finset.mem_union.mp hV with hGv | hVΓ
      · exact Or.inl (Or.inl hGv)
      · exact Or.inr (hV_Γ_sub hVΓ)
    · cases h : eIdx i with
      | inl kj =>
        rcases kj with ⟨k, j⟩
        left; right
        have hmem : subOld k j t ∈ range (G.edge k) :=
          (hOld_spec k).2.2.2.2.2 ▸ mem_iUnion.mpr ⟨j, mem_range_self t⟩
        obtain ⟨s, hs⟩ := hmem
        exact ⟨k, s, by simpa [allEdge] using hs⟩
      | inr j =>
        right
        rw [← hNew_rng]
        exact mem_iUnion.mpr ⟨j, ⟨t, by simp [allEdge]⟩⟩
  · rintro ((hGv | ⟨k, s, rfl⟩) | hΓmem)
    · exact Or.inl (Finset.mem_union_left _ hGv)
    · have hmem : G.edge k s ∈ ⋃ j, range (subOld k j) :=
        (hOld_spec k).2.2.2.2.2.symm ▸ mem_range_self s
      obtain ⟨j, t, ht⟩ := mem_iUnion.mp hmem
      exact Or.inr ⟨eIdx.symm (Sum.inl ⟨k, j⟩), t, by simpa [allEdge] using ht⟩
    · rw [← hNew_rng] at hΓmem
      obtain ⟨j, t, ht⟩ := mem_iUnion.mp hΓmem
      exact Or.inr ⟨eIdx.symm (Sum.inr j), t, by simpa [allEdge] using ht⟩

end SurfaceGraphDefs

end TopologicalSpace
