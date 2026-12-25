module

public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import TauCeti.Topology.JordanCurve.Basic

import PaperLib.Topology.Path.Arc

/-!
# Cycles in Planar Drawings and Explicit Planar Graph Models

This module shows that triangles and simple $4$-cycles in any topological planar drawing trace
planar Jordan curves in `ℂ`, and constructs explicit topological planar drawings for the complete
graph $K_4$ (`completeGraph (Fin 4)`), every simple graph on at most four vertices, and every
cycle graph $C_n$ (`cycleGraph n`).

## Main declarations

- `SimpleGraph.IsPlanarDrawing.isJordanCurve_triangle`,
  `SimpleGraph.IsPlanarDrawing.isJordanCurve_fourCycle`: triangles and simple $4$-cycles in a
  topological planar drawing trace planar Jordan curves in `ℂ`.
- `SimpleGraph.k4PlanarVertex`, `SimpleGraph.k4PlanarVertex_def`,
  `SimpleGraph.k4PlanarVertex_zero`, `SimpleGraph.k4PlanarVertex_one`,
  `SimpleGraph.k4PlanarVertex_two`, `SimpleGraph.k4PlanarVertex_three`,
  `SimpleGraph.isPlanarDrawing_completeGraph_fin4`,
  `SimpleGraph.isTopologicallyPlanar_completeGraph_fin4`: explicit straight-line planar drawing
  and topological planarity of $K_4$ (`completeGraph (Fin 4)`).
- `SimpleGraph.isTopologicallyPlanar_of_card_le_four`,
  `SimpleGraph.isTopologicallyPlanar_cycleGraph`: topological planarity of every simple graph on
  at most four vertices and every cycle graph `cycleGraph n` ($C_n$).

## References

* Ken-ichi Kawarabayashi, Anastasios Sidiropoulos, *Embeddings of Planar Quasimetrics into
  Directed $\ell_1$ and Polylogarithmic Approximation for Directed Sparsest-Cut*,
  arXiv:2111.07974 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Complex Function Set

/-! ### 1. Cycles in planar drawings and explicit planar models ($K_4$, $|V| \le 4$, and $C_n$) -/

section CyclesAndModels

variable {V : Type*}

/-- **Triangles in planar drawings are Jordan curves**: in any planar drawing `(ν, γ)` of `G`,
every triangle `huv : G.Adj u v`, `hvw : G.Adj v w`, `hwu : G.Adj w u` traces a planar Jordan curve
`Set.range (γ huv) ∪ Set.range (γ hvw) ∪ Set.range (γ hwu)` in `ℂ`. -/
theorem IsPlanarDrawing.isJordanCurve_triangle {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) :
    TauCeti.IsJordanCurve (range (γ huv) ∪ range (γ hvw) ∪ range (γ hwu)) := by
  have huw : u ≠ w := hwu.symm.ne
  rw [← hD.range_symm hwu, ← _root_.Path.trans_range (γ huv) (γ hvw)]
  refine TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair
    (hD.injective_trans_of_ne huv hvw huw) (hD.injective_arc hwu.symm)
    (Subset.antisymm (fun z ⟨hz1, hz2⟩ ↦ ?_) ?_)
  · rw [_root_.Path.trans_range] at hz1
    have hne1 : s(u, v) ≠ s(u, w) := fun h ↦
      (Sym2.eq_iff.mp h).elim (fun e ↦ hvw.ne e.2) (fun e ↦ huw e.1)
    have hne2 : s(v, w) ≠ s(u, w) := fun h ↦
      (Sym2.eq_iff.mp h).elim (fun e ↦ huv.ne e.1.symm) (fun e ↦ huw e.2.symm)
    rcases hz1 with hz1 | hz1
    · obtain ⟨rfl | rfl, heq | heq⟩ :=
        hD.endpoints_of_mem_inter_range huv hwu.symm hne1 hz1 hz2
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact (huv.ne (hD.injective_vertex heq.symm)).elim
      · exact (hvw.ne (hD.injective_vertex heq)).elim
    · obtain ⟨rfl | rfl, heq | heq⟩ :=
        hD.endpoints_of_mem_inter_range hvw hwu.symm hne2 hz1 hz2
      · exact (huv.ne (hD.injective_vertex heq.symm)).elim
      · exact (hvw.ne (hD.injective_vertex heq)).elim
      · exact Or.inr rfl
      · exact Or.inr rfl
  · rintro _ (rfl | rfl)
    · exact ⟨((γ huv).trans (γ hvw)).source_mem_range, (γ hwu.symm).source_mem_range⟩
    · exact ⟨((γ huv).trans (γ hvw)).target_mem_range, (γ hwu.symm).target_mem_range⟩

/-- **Four-cycles in planar drawings are Jordan curves**: in any planar drawing `(ν, γ)` of `G`,
every simple $4$-cycle `u ~ a ~ v ~ b ~ u` (`u ≠ v` and `a ≠ b`) traces a planar Jordan curve in
`ℂ`. -/
theorem IsPlanarDrawing.isJordanCurve_fourCycle {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u a v b : V} (hua : G.Adj u a) (hav : G.Adj a v) (hvb : G.Adj v b) (hbu : G.Adj b u)
    (huv : u ≠ v) (hab : a ≠ b) :
    TauCeti.IsJordanCurve
      (range (γ hua) ∪ range (γ hav) ∪ range (γ hvb) ∪ range (γ hbu)) := by
  have heq : range (γ hua) ∪ range (γ hav) ∪ range (γ hvb) ∪ range (γ hbu) =
      range ((γ hua).trans (γ hav)) ∪ range ((γ hbu.symm).trans (γ hvb.symm)) := by
    rw [_root_.Path.trans_range, _root_.Path.trans_range, hD.range_symm hbu, hD.range_symm hvb]
    ext z; simp only [mem_union]; tauto
  rw [heq]
  exact TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair
    (hD.injective_trans_of_ne hua hav huv) (hD.injective_trans_of_ne hbu.symm hvb.symm huv)
    (hD.range_trans_inter_eq_pair hua hav hbu.symm hvb.symm hab)

/-- Explicit straight-line planar vertex placement for $K_4$ (`completeGraph (Fin 4)`), sending
`0 ↦ 0`, `1 ↦ 3`, `2 ↦ 3i`, and `3 ↦ 1 + i` (inside the outer right triangle). -/
def k4PlanarVertex : Fin 4 → ℂ
  | 0 => 0
  | 1 => 3
  | 2 => 3 * Complex.I
  | 3 => 1 + Complex.I

/-- Explicit unfolding of `SimpleGraph.k4PlanarVertex`. -/
theorem k4PlanarVertex_def (i : Fin 4) :
    k4PlanarVertex i =
      match i with | 0 => 0 | 1 => 3 | 2 => 3 * Complex.I | 3 => 1 + Complex.I := by rfl

/-- Vertex `0` of the $K_4$ planar placement is placed at `0 : ℂ`. -/
@[simp, grind =]
theorem k4PlanarVertex_zero : k4PlanarVertex 0 = 0 := by rfl

/-- Vertex `1` of the $K_4$ planar placement is placed at `3 : ℂ`. -/
@[simp, grind =]
theorem k4PlanarVertex_one : k4PlanarVertex 1 = 3 := by rfl

/-- Vertex `2` of the $K_4$ planar placement is placed at `3 * Complex.I`. -/
@[simp, grind =]
theorem k4PlanarVertex_two : k4PlanarVertex 2 = 3 * Complex.I := by rfl

/-- Vertex `3` of the $K_4$ planar placement is placed at `1 + Complex.I`. -/
@[simp, grind =]
theorem k4PlanarVertex_three : k4PlanarVertex 3 = 1 + Complex.I := by rfl

private lemma k4PlanarVertex_re_im (i : Fin 4) :
    (k4PlanarVertex i).re = (match i with | 0 => 0 | 1 => 3 | 2 => 0 | 3 => 1) ∧
      (k4PlanarVertex i).im = (match i with | 0 => 0 | 1 => 0 | 2 => 3 | 3 => 1) := by
  fin_cases i <;> simp

private lemma injective_k4PlanarVertex : Injective k4PlanarVertex := by
  intro i j hij
  have hre := (k4PlanarVertex_re_im i).1.symm.trans
    ((congrArg Complex.re hij).trans (k4PlanarVertex_re_im j).1)
  have him := (k4PlanarVertex_re_im i).2.symm.trans
    ((congrArg Complex.im hij).trans (k4PlanarVertex_re_im j).2)
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; linarith)

/-- **Positive `[Nontrivial]` witness (`IsPlanarDrawing`)**: explicit straight-line planar drawing
of the complete graph $K_4$ (`completeGraph (Fin 4)`). -/
theorem isPlanarDrawing_completeGraph_fin4 :
    (completeGraph (Fin 4)).IsPlanarDrawing k4PlanarVertex
      (fun u v _ ↦ _root_.Path.segment (k4PlanarVertex u) (k4PlanarVertex v)) := by
  refine isPlanarDrawing_iff.mpr ⟨injective_k4PlanarVertex,
    fun u v h ↦ _root_.Path.segment_injective_of_ne (injective_k4PlanarVertex.ne h), ?_, ?_, ?_⟩
  · intro u v _; rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
  · intro u v h w ⟨t, ht, htw⟩
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] at htw
    have hre : (1 - (t : ℝ)) * (k4PlanarVertex u).re + (t : ℝ) * (k4PlanarVertex v).re =
        (k4PlanarVertex w).re := by simpa using congrArg Complex.re htw
    have him : (1 - (t : ℝ)) * (k4PlanarVertex u).im + (t : ℝ) * (k4PlanarVertex v).im =
        (k4PlanarVertex w).im := by simpa using congrArg Complex.im htw
    rw [(k4PlanarVertex_re_im u).1, (k4PlanarVertex_re_im v).1, (k4PlanarVertex_re_im w).1] at hre
    rw [(k4PlanarVertex_re_im u).2, (k4PlanarVertex_re_im v).2, (k4PlanarVertex_re_im w).2] at him
    fin_cases u <;> fin_cases v <;> first | exact h rfl | (fin_cases w <;> linarith)
  · intro u v u' v' h h' hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    have hs0 : (0 : ℝ) < (s : ℝ) := hs.1
    have hs1 : (s : ℝ) < 1 := hs.2
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    rw [_root_.Path.segment_apply, _root_.Path.segment_apply, AffineMap.lineMap_apply_module,
      AffineMap.lineMap_apply_module] at hst
    have hre : (1 - (t : ℝ)) * (k4PlanarVertex u').re + (t : ℝ) * (k4PlanarVertex v').re =
        (1 - (s : ℝ)) * (k4PlanarVertex u).re + (s : ℝ) * (k4PlanarVertex v).re := by
      simpa using congrArg Complex.re hst
    have him : (1 - (t : ℝ)) * (k4PlanarVertex u').im + (t : ℝ) * (k4PlanarVertex v').im =
        (1 - (s : ℝ)) * (k4PlanarVertex u).im + (s : ℝ) * (k4PlanarVertex v).im := by
      simpa using congrArg Complex.im hst
    rw [(k4PlanarVertex_re_im u).1, (k4PlanarVertex_re_im v).1,
      (k4PlanarVertex_re_im u').1, (k4PlanarVertex_re_im v').1] at hre
    rw [(k4PlanarVertex_re_im u).2, (k4PlanarVertex_re_im v).2,
      (k4PlanarVertex_re_im u').2, (k4PlanarVertex_re_im v').2] at him
    fin_cases u <;> fin_cases v <;> first | exact h rfl |
      (fin_cases u' <;> fin_cases v' <;> first | exact h' rfl | exact hne (by decide) | linarith)

/-- **Positive `[Nontrivial]` witness (`IsTopologicallyPlanar`)**: the complete graph $K_4$
(`completeGraph (Fin 4)`) is topologically planar. -/
theorem isTopologicallyPlanar_completeGraph_fin4 :
    (completeGraph (Fin 4)).IsTopologicallyPlanar :=
  isPlanarDrawing_completeGraph_fin4.isTopologicallyPlanar

/-- Every simple graph on at most $4$ vertices is topologically planar. -/
theorem isTopologicallyPlanar_of_card_le_four [Finite V] (G : SimpleGraph V)
    (hcard : Nat.card V ≤ 4) : G.IsTopologicallyPlanar := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let f : Copy G (completeGraph (Fin 4)) :=
    { toHom :=
        { toFun := fun v ↦ Fin.castLE hcard (e v)
          map_rel' := fun h ↦ (Fin.castLE_injective hcard).ne (e.injective.ne h.ne) }
      injective' := (Fin.castLE_injective hcard).comp e.injective }
  exact f.isTopologicallyPlanar isTopologicallyPlanar_completeGraph_fin4

private noncomputable def cycleVertex (n : ℕ) (k : Fin n) : ℂ :=
  (Circle.exp (2 * Real.pi * (k : ℝ) / (n : ℝ)) : ℂ)

private noncomputable def cycleSuccArc (n : ℕ) (k : Fin (n + 3)) :
    _root_.Path (cycleVertex (n + 3) k) (cycleVertex (n + 3) (k + 1)) where
  toFun t := (Circle.exp (2 * Real.pi * ((k : ℝ) + (t : ℝ)) / ((n + 3 : ℕ) : ℝ)) : ℂ)
  continuous_toFun := by fun_prop
  source' := by simp [cycleVertex]
  target' := by
    dsimp [cycleVertex]
    by_cases hk : k.val + 1 < n + 3
    · have hk' : k < Fin.last (n + 2) := Fin.lt_def.mpr (by simpa using hk)
      push_cast [Fin.val_add_one_of_lt hk']; rfl
    · have hlast : k.val + 1 = n + 3 := by omega
      have hk_eq : k = Fin.last (n + 2) := Fin.ext (by simp; omega)
      have hval : ((k + 1 : Fin (n + 3)) : ℕ) = 0 := by rw [hk_eq, Fin.last_add_one]; rfl
      have hexp : 2 * Real.pi * ((k : ℝ) + 1) / ((n + 3 : ℕ) : ℝ) = 2 * Real.pi := by
        have hcast : ((k : ℝ) + 1) = ((n + 3 : ℕ) : ℝ) := by exact_mod_cast hlast
        rw [hcast, mul_div_cancel_right₀ _ (by positivity)]
      have hcirc : Circle.exp (2 * Real.pi * ((k : ℝ) + 1) / ((n + 3 : ℕ) : ℝ)) =
          Circle.exp
            (2 * Real.pi * (((k + 1 : Fin (n + 3)) : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) := by
        rw [hval, Nat.cast_zero, mul_zero, zero_div, Circle.exp_zero, hexp, Circle.exp_two_pi]
      simpa using congrArg (Subtype.val : Circle → ℂ) hcirc

private lemma angle_mem_Ico_two_pi {n : ℕ} (k : Fin (n + 3)) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * Real.pi * ((k : ℝ) + x) / ((n + 3 : ℕ) : ℝ) ∈ Ico 0 (2 * Real.pi) := by
  have hN : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
  refine ⟨by positivity, (div_lt_iff₀ hN).mpr ?_⟩
  have hk : (k : ℝ) + 1 ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast k.isLt
  nlinarith [Real.pi_pos]

private lemma eq_of_circle_exp_div_eq {n : ℕ} {x y : ℝ}
    (hx : 2 * Real.pi * x / ((n + 3 : ℕ) : ℝ) ∈ Ico 0 (2 * Real.pi))
    (hy : 2 * Real.pi * y / ((n + 3 : ℕ) : ℝ) ∈ Ico 0 (2 * Real.pi))
    (h : (Circle.exp (2 * Real.pi * x / ((n + 3 : ℕ) : ℝ)) : ℂ) =
      (Circle.exp (2 * Real.pi * y / ((n + 3 : ℕ) : ℝ)) : ℂ)) : x = y := by
  have hN : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
  have heq := Circle.exp_injOn_Ico (by linarith [Real.pi_pos]) hx hy (Subtype.ext h)
  exact mul_left_cancel₀ (by positivity) ((div_left_inj₀ hN.ne').mp heq)

private lemma injective_cycleVertex (n : ℕ) : Injective (cycleVertex (n + 3)) := by
  intro i j hij
  have hij_real : (i : ℝ) = (j : ℝ) := by
    simpa using eq_of_circle_exp_div_eq
      (by simpa using angle_mem_Ico_two_pi i le_rfl zero_lt_one)
      (by simpa using angle_mem_Ico_two_pi j le_rfl zero_lt_one) hij
  exact Fin.ext (Nat.cast_injective (R := ℝ) hij_real)

private lemma injective_cycleSuccArc (n : ℕ) (k : Fin (n + 3)) :
    Injective (cycleSuccArc n k) := by
  intro s t hst
  have hN : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
  set a := 2 * Real.pi * (k : ℝ) / ((n + 3 : ℕ) : ℝ)
  set b := 2 * Real.pi * ((k : ℝ) + 1) / ((n + 3 : ℕ) : ℝ)
  have hba : b - a < 2 * Real.pi := by
    have hdiff : b - a = 2 * Real.pi / ((n + 3 : ℕ) : ℝ) := by dsimp [a, b]; ring
    rw [hdiff, div_lt_iff₀ hN]
    have h3 : (3 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 n
    nlinarith [Real.pi_pos]
  have hmem : ∀ u : unitInterval,
      2 * Real.pi * ((k : ℝ) + (u : ℝ)) / ((n + 3 : ℕ) : ℝ) ∈ Icc a b := fun u ↦
    ⟨div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos, u.property.1]) hN.le,
      div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos, u.property.2]) hN.le⟩
  have heq := Circle.exp_injOn_Icc hba (hmem s) (hmem t) (Subtype.ext hst)
  have hks : (k : ℝ) + (s : ℝ) = (k : ℝ) + (t : ℝ) :=
    mul_left_cancel₀ (by positivity) ((div_left_inj₀ hN.ne').mp heq)
  exact Subtype.ext (by linarith)

private lemma cycleVertex_notMem_cycleSuccArc_Ioo (n : ℕ) (k w : Fin (n + 3)) :
    cycleVertex (n + 3) w ∉ cycleSuccArc n k '' Ioo (0 : unitInterval) 1 := by
  rintro ⟨t, ht, htw⟩
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have hkw : (k : ℝ) + (t : ℝ) = (w : ℝ) := by
    simpa using eq_of_circle_exp_div_eq (angle_mem_Ico_two_pi k ht0.le ht1)
      (by simpa using angle_mem_Ico_two_pi w le_rfl zero_lt_one) htw
  by_cases hle : w.val ≤ k.val
  · have hle' : (w : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
    linarith
  · have hge' : (k : ℝ) + 1 ≤ (w : ℝ) := by
      have : k.val + 1 ≤ w.val := by omega
      exact_mod_cast this
    linarith

private lemma disjoint_cycleSuccArc_Ioo (n : ℕ) {i j : Fin (n + 3)} (hij : i ≠ j) :
    Disjoint (cycleSuccArc n i '' Ioo (0 : unitInterval) 1)
      (cycleSuccArc n j '' Ioo (0 : unitInterval) 1) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
  have hs0 : (0 : ℝ) < (s : ℝ) := hs.1
  have hs1 : (s : ℝ) < 1 := hs.2
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have hij_eq : (i : ℝ) + (s : ℝ) = (j : ℝ) + (t : ℝ) :=
    eq_of_circle_exp_div_eq (angle_mem_Ico_two_pi i hs0.le hs1)
      (angle_mem_Ico_two_pi j ht0.le ht1) hst.symm
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
    linarith
  · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
    linarith

private lemma image_Ioo_symm_of_injective {x y : ℂ} {α : _root_.Path x y} (hα : Injective α) :
    α.symm '' Ioo (0 : unitInterval) 1 = α '' Ioo (0 : unitInterval) 1 := by
  have hαs : Injective α.symm := _root_.Path.injective_symm_iff.mpr hα
  rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hαs,
    ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hα, _root_.Path.symm_range, pair_comm]

/-- Every cycle graph `SimpleGraph.cycleGraph n` (`n : ℕ`) is topologically planar. -/
theorem isTopologicallyPlanar_cycleGraph (n : ℕ) : (cycleGraph n).IsTopologicallyPlanar := by
  match n with
  | 0 | 1 | 2 =>
    exact isTopologicallyPlanar_of_card_le_four _ (by rw [Nat.card_fin]; omega)
  | m + 3 =>
    let γ : ∀ ⦃u v : Fin (m + 3)⦄, (cycleGraph (m + 3)).Adj u v →
        _root_.Path (cycleVertex (m + 3) u) (cycleVertex (m + 3) v) := fun u v hadj ↦
      if h : v = u + 1 then
        (cycleSuccArc m u).cast rfl (congrArg (cycleVertex (m + 3)) h)
      else
        have hu : u = v + 1 :=
          (TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj).resolve_left h
        ((cycleSuccArc m v).symm).cast (congrArg (cycleVertex (m + 3)) hu) rfl
    have hγ_arc : ∀ ⦃u v : Fin (m + 3)⦄ (hadj : (cycleGraph (m + 3)).Adj u v),
        ∃ k : Fin (m + 3), s(u, v) = s(k, k + 1) ∧ Injective (γ hadj) ∧
          γ hadj '' Ioo (0 : unitInterval) 1 = cycleSuccArc m k '' Ioo (0 : unitInterval) 1 := by
      intro u v hadj; dsimp [γ]; split_ifs with hv
      · subst hv; exact ⟨u, rfl, injective_cycleSuccArc m u, rfl⟩
      · have hu : u = v + 1 :=
          (TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj).resolve_left hv
        subst hu
        exact ⟨v, Sym2.eq_swap,
          _root_.Path.injective_symm_iff.mpr (injective_cycleSuccArc m v),
          image_Ioo_symm_of_injective (injective_cycleSuccArc m v)⟩
    refine IsPlanarDrawing.of_unsymmetrized (injective_cycleVertex m) γ
      (fun _ _ hadj ↦ (hγ_arc hadj).choose_spec.2.1) ?_ ?_
    · intro u v hadj w
      obtain ⟨k, _, _, hioo⟩ := hγ_arc hadj
      rw [hioo]; exact cycleVertex_notMem_cycleSuccArc_Ioo m k w
    · intro u v u' v' h h' hne
      obtain ⟨k, hk_eq, _, hioo⟩ := hγ_arc h
      obtain ⟨k', hk'_eq, _, hioo'⟩ := hγ_arc h'
      rw [hioo, hioo']
      exact disjoint_cycleSuccArc_Ioo m fun hkk ↦ hne (hk_eq.trans (hkk ▸ hk'_eq.symm))

end CyclesAndModels

end SimpleGraph

end
