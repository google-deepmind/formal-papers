/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Connected.Continuum

import PaperLib.Probability.Percolation.PlanarCrossing
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Stretching Along the Paths, Planar Continuum Crossing, and Coin-Tossing Chaos

This module develops the topological method of *stretching along the paths* (SAP) for
discrete-time dynamical systems on topological and Hausdorff spaces, all proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Two-dimensional Bolzano--Miranda and planar continuum wall-crossing**: the two-dimensional
   Bolzano--Miranda theorem on `[0, 1]^2` and arbitrary rectangles `[a₁, b₁] × [a₂, b₂]`, deduced
   from Brouwer's fixed-point theorem (`TauCeti.brouwerFixedPoint_compactConvex`), together with
   the planar continuum wall-crossing theorem (`Dynamics.exists_continuum_crossing_of_bdy_avoid`)
   via Šura-Bura clopen separation and exact planar primal--dual grid crossing complementarity.
2. **Oriented topological rectangles (`Dynamics.OrientedRect`)**: injective continuous embeddings
   of `[0, 1]^2` into a topological space `X`, marked boundary sides (`leftSide`, `rightSide`,
   `boundaryMinus`), the opposite-side joining relation `JoinsSides`, the canonical Hausdorff
   homeomorphism `homeomorphUnitSquare : [0, 1]^2 ≃ₜ carrier`, and the canonical unit square
   `OrientedRect.unitSquare`.
3. **Stretching along the paths, composition, and fixed points**: single-branch
   (`Dynamics.StretchesAlongOn`, `Dynamics.StretchesAlong`) and multi-branch
   (`Dynamics.StretchesAlongMulti`) path-stretching relations, time-reversal symmetry, functorial
   composition on Hausdorff spaces (`Dynamics.stretchesAlongOn_comp`), and fixed-point existence
   (`Dynamics.exists_fixedPoint_of_stretchesAlongOn`).
4. **Symbolic coin-tossing chaos and Hénon horseshoe witness**: the coin-tossing chaos predicate
   `Dynamics.InducesCoinTossingChaos`, minimal-period periodic orbits, full two-sided itineraries
   and periodic orbits from multi-branch SAP
   (`Dynamics.inducesCoinTossingChaos_of_stretchesAlongMulti`), and the concrete quadratic Hénon
   horseshoe `Dynamics.henonHorseshoeHomeo` plus constant-map non-stretching sharpness witness.

## Main definitions

* `Dynamics.OrientedRect`: oriented topological rectangle in `X` parametrizing `[0, 1]^2`.
* `Dynamics.OrientedRect.carrier`, `Dynamics.OrientedRect.leftSide`,
  `Dynamics.OrientedRect.rightSide`, `Dynamics.OrientedRect.boundaryMinus`,
  `Dynamics.OrientedRect.JoinsSides`, `Dynamics.OrientedRect.homeomorphUnitSquare`,
  `Dynamics.OrientedRect.unitSquare`: rectangle geometry and canonical unit square.
* `Dynamics.StretchesAlongOn`, `Dynamics.StretchesAlong`, `Dynamics.StretchesAlongMulti`:
  single- and multi-branch stretching along the paths relations.
* `Dynamics.InducesCoinTossingChaos`: symbolic coin-tossing chaos on `m ≥ 2` disjoint compact
  strips with arbitrary two-sided itineraries and periodic orbits of every period.
* `Dynamics.henonHorseshoeHomeo`, `Dynamics.henonHorseshoeStrip`: concrete quadratic Hénon-type
  planar homeomorphism and vertical horseshoe strips.

## Main results

* `Dynamics.exists_zero_of_opposite_bdy_signs_unitSquare`,
  `Dynamics.exists_zero_of_opposite_bdy_signs_rect`: two-dimensional Bolzano--Miranda theorem.
* `Dynamics.exists_continuum_crossing_of_bdy_avoid`: planar continuum wall-crossing theorem.
* `Dynamics.stretchesAlongOn_of_left_to_right`, `Dynamics.stretchesAlongOn_comp`,
  `Dynamics.stretchesAlong_comp`, `Dynamics.stretchesAlong_comp_of_continuous`,
  `Dynamics.stretchesAlongMulti_comp_stretchesAlong`: SAP time-reversal and functorial composition.
* `Dynamics.exists_fixedPoint_of_stretchesAlongOn`, `Dynamics.exists_fixedPoint_of_stretchesAlong`:
  fixed-point theorem for self-stretching maps.
* `Dynamics.exists_minimalPeriod_of_inducesCoinTossingChaos`,
  `Dynamics.inducesCoinTossingChaos_of_stretchesAlongMulti`,
  `Dynamics.inducesCoinTossingChaos_comp_of_stretchesAlongMulti`: coin-tossing chaos from
  multi-branch SAP.
* `Dynamics.stretchesAlongMulti_henonHorseshoeHomeo`,
  `Dynamics.inducesCoinTossingChaos_henonHorseshoeHomeo`,
  `Dynamics.not_stretchesAlong_const_unitSquare`: concrete non-vacuity and sharpness witnesses.

## References

* C. Miranda, *Un'osservazione su un teorema di Brouwer*, Boll. Un. Mat. Ital. (2) **3** (1940),
  5–7.
* D. Papini and F. Zanolin, *Periodic points and chaotic-like dynamics of planar maps associated
  to nonlinear Hill's equations with indefinite weight*, Nonlinear Anal. Real World Appl. **5**
  (2004), no. 4, 711–748, `doi:10.1016/j.nonrwa.2003.12.005`.
* A. Pascoletti, M. Pireddu, and F. Zanolin, *Multiple periodic solutions and complex dynamics for
  second order ODEs via linked twist maps*, Electron. J. Qual. Theory Differ. Equ. (2007), no. 14,
  1–32, `doi:10.14232/ejqtde.2007.7.14`.
* M. Pireddu and F. Zanolin, *Cutting surfaces and applications to periodic points and chaotic-like
  dynamics*, Topol. Methods Nonlinear Anal. **32** (2008), no. 1, 1–28.
* A. Ruiz-Herrera and F. Zanolin, *An example of chaotic dynamics in 3D systems via stretching
  along paths*, Ann. Mat. Pura Appl. (4) **193** (2014), no. 1, 163–185,
  `doi:10.1007/s10231-012-0271-0`.
* Julián López-Gómez, Eduardo Muñoz-Hernández, Fabio Zanolin, *Subharmonic solutions for a class
  of predator-prey models with degenerate weights in periodic environments*, arXiv:2212.11280
  (2022) (source licensed under CC BY 4.0).

## Tags

topological dynamics, stretching along the paths, Bolzano-Miranda theorem, continuum crossing,
coin-tossing chaos, Henon horseshoe
-/

public section

namespace Dynamics

open Set Function

private abbrev sq01 : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

private lemma lerp_mem {a b c d t : ℝ} (ha : a ∈ Icc c d) (hb : b ∈ Icc c d)
    (ht : t ∈ Icc (0 : ℝ) 1) : (1 - t) * a + t * b ∈ Icc c d :=
  ⟨by nlinarith [ha.1, hb.1, ht.1, ht.2], by nlinarith [ha.2, hb.2, ht.1, ht.2]⟩

/-! ### 1. Two-dimensional Miranda theorem and planar continuum wall-crossing -/

section PlanarCrossing

open Combinatorics.Grid

private lemma clamp_fixed_eq_zero {t v : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h0 : t = 0 → v ≤ 0) (h1 : t = 1 → 0 ≤ v) (hfix : max 0 (min 1 (t - v)) = t) : v = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun heq ↦ not_le_of_gt hlt (h1 heq)
    linarith [lt_min ht1 (by linarith : t < t - v), le_max_right 0 (min 1 (t - v))]
  · have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun heq ↦ not_le_of_gt hgt (h0 heq.symm)
    linarith [max_lt ht0 (lt_of_le_of_lt (min_le_right 1 (t - v)) (by linarith))]

/-- **Two-dimensional Bolzano--Miranda theorem on $[0, 1]^2$**. -/
theorem exists_zero_of_opposite_bdy_signs_unitSquare {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1 ×ˢ Icc 0 1)) (hg : ContinuousOn g (Icc 0 1 ×ˢ Icc 0 1))
    (hf0 : ∀ y ∈ Icc (0 : ℝ) 1, f (0, y) ≤ 0) (hf1 : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ f (1, y))
    (hg0 : ∀ x ∈ Icc (0 : ℝ) 1, g (x, 0) ≤ 0) (hg1 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g (x, 1)) :
    ∃ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f p = 0 ∧ g p = 0 := by
  let c : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  let T : ℝ × ℝ → ℝ × ℝ := fun p ↦ (c (p.1 - f p), c (p.2 - g p))
  have hTc : ContinuousOn T sq01 := (hc.comp_continuousOn (continuous_fst.continuousOn.sub
    hf)).prodMk (hc.comp_continuousOn (continuous_snd.continuousOn.sub hg))
  have hm (t : ℝ) : c t ∈ Icc (0 : ℝ) 1 := ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  have hTm : MapsTo T sq01 sq01 := fun _ _ ↦ ⟨hm _, hm _⟩
  obtain ⟨⟨p, hpS⟩, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc 0 1).prod (convex_Icc 0 1))
    ((nonempty_Icc.mpr zero_le_one).prod (nonempty_Icc.mpr zero_le_one))
    ⟨hTm.restrict T sq01 sq01, hTc.mapsToRestrict hTm⟩
  exact ⟨p, hpS, clamp_fixed_eq_zero hpS.1
      (fun h0 ↦ (Prod.ext h0 rfl : p = (0, p.2)) ▸ hf0 p.2 hpS.2)
      (fun h1 ↦ (Prod.ext h1 rfl : p = (1, p.2)) ▸ hf1 p.2 hpS.2)
      (congrArg (Prod.fst ∘ Subtype.val) hfix),
    clamp_fixed_eq_zero hpS.2 (fun h0 ↦ (Prod.ext rfl h0 : p = (p.1, 0)) ▸ hg0 p.1 hpS.1)
      (fun h1 ↦ (Prod.ext rfl h1 : p = (p.1, 1)) ▸ hg1 p.1 hpS.1)
      (congrArg (Prod.snd ∘ Subtype.val) hfix)⟩

/-- **Two-dimensional Bolzano--Miranda theorem on $[a_1, b_1] \times [a_2, b_2]$**. -/
theorem exists_zero_of_opposite_bdy_signs_rect {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    {f g : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Icc a₁ b₁ ×ˢ Icc a₂ b₂))
    (hg : ContinuousOn g (Icc a₁ b₁ ×ˢ Icc a₂ b₂))
    (hf0 : ∀ y ∈ Icc a₂ b₂, f (a₁, y) ≤ 0) (hf1 : ∀ y ∈ Icc a₂ b₂, 0 ≤ f (b₁, y))
    (hg0 : ∀ x ∈ Icc a₁ b₁, g (x, a₂) ≤ 0) (hg1 : ∀ x ∈ Icc a₁ b₁, 0 ≤ g (x, b₂)) :
    ∃ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, f p = 0 ∧ g p = 0 := by
  let φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ ((1 - q.1) * a₁ + q.1 * b₁, (1 - q.2) * a₂ + q.2 * b₂)
  have hφ : ContinuousOn φ sq01 := by fun_prop
  let h₁ {t} := lerp_mem ⟨le_rfl, ha₁⟩ ⟨ha₁, le_rfl⟩ (t := t)
  let h₂ {t} := lerp_mem ⟨le_rfl, ha₂⟩ ⟨ha₂, le_rfl⟩ (t := t)
  have hm : MapsTo φ sq01 (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := fun _ hq ↦ ⟨h₁ hq.1, h₂ hq.2⟩
  obtain ⟨q, hq, hfq, hgq⟩ := exists_zero_of_opposite_bdy_signs_unitSquare (hf.comp hφ hm)
    (hg.comp hφ hm) (fun _ h ↦ by simpa [φ] using hf0 _ (h₂ h))
    (fun _ h ↦ by simpa [φ] using hf1 _ (h₂ h)) (fun _ h ↦ by simpa [φ] using hg0 _ (h₁ h))
    (fun _ h ↦ by simpa [φ] using hg1 _ (h₁ h))
  exact ⟨φ q, hm hq, hfq, hgq⟩

private noncomputable def primalPt (n : ℕ) (v : ℤ × ℤ) : ℝ × ℝ := (v.1 / n, (v.2 + 1 / 2) / n)

private noncomputable def dualPt (n : ℕ) (v : ℤ × ℤ) : ℝ × ℝ :=
  (((v.1 : ℝ) + 1 / 2) / (n : ℝ), ((v.2 : ℝ) + 1 / 2) / (n : ℝ))

private noncomputable def gridLerp (a b : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)

private def edgeSeg (n : ℕ) (e : Sym2 (ℤ × ℤ)) : Set (ℝ × ℝ) :=
  {x | ∃ u v, e = s(u, v) ∧ ∃ t ∈ Icc (0 : ℝ) 1, x = gridLerp (primalPt n u) (primalPt n v) t}

private lemma primalPt_mem {n : ℕ} (hn : 1 ≤ n) {v : ℤ × ℤ} (hv : v ∈ rectPrimalVertices n) :
    primalPt n v ∈ sq01 := by
  obtain ⟨hv10, hv1n, hv20, hv2n⟩ := hv
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact ⟨⟨div_nonneg (by exact_mod_cast hv10) hn_pos.le,
      (div_le_one hn_pos).mpr (by exact_mod_cast hv1n)⟩,
    ⟨div_nonneg (by linarith [show (0 : ℝ) ≤ v.2 by exact_mod_cast hv20]) hn_pos.le,
      (div_le_one hn_pos).mpr (by linarith [show (v.2 : ℝ) + 1 ≤ n by exact_mod_cast hv2n])⟩⟩

private lemma primal_walk_path {n : ℕ} (hn : 1 ≤ n) {Z : Set (ℝ × ℝ)}
    {ω : gridGraphZ2.edgeSet → Bool} (hω : ∀ e, ω e = true → Disjoint (edgeSeg n e.val) Z) :
    ∀ {u v : ℤ × ℤ} (w : (gridGraphZ2.bondOpenGraph ω).Walk u v), ¬ w.Nil →
      (∀ e ∈ w.edges, ∃ he : e ∈ gridGraphZ2.edgeSet, ⟨e, he⟩ ∈ rectPrimalEdges n) →
      ∃ γ : ℝ → ℝ × ℝ, Continuous γ ∧ γ 0 = primalPt n u ∧ γ 1 = primalPt n v ∧
        ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ sq01 ∧ γ t ∉ Z
  | _, _, .nil, hnil, _ => (hnil SimpleGraph.Walk.Nil.nil).elim
  | u, v, @SimpleGraph.Walk.cons _ _ _ u' _ hadj tail, _, hw => by
    obtain ⟨he_mem, he_rect⟩ := hw s(u, u') (List.mem_cons_self ..)
    let hV {w} := mem_rectPrimalVertices_of_mem_rectPrimalEdges (v := w) he_rect
    have hu := primalPt_mem hn (hV (Sym2.mem_mk_left u u'))
    have hu' := primalPt_mem hn (hV (Sym2.mem_mk_right u u'))
    let γ₁ : ℝ → ℝ × ℝ := gridLerp (primalPt n u) (primalPt n u')
    have hγ₁c : Continuous γ₁ := by unfold γ₁ gridLerp; fun_prop
    have hγ₁m : ∀ t ∈ Icc (0 : ℝ) 1, γ₁ t ∈ sq01 ∧ γ₁ t ∉ Z := fun t ht ↦
      ⟨⟨lerp_mem hu.1 hu'.1 ht, lerp_mem hu.2 hu'.2 ht⟩,
        disjoint_left.mp (hω ⟨s(u, u'), he_mem⟩ hadj.2) ⟨u, u', rfl, t, ht, rfl⟩⟩
    by_cases htail : tail.Nil
    · cases tail with
      | nil => exact ⟨γ₁, hγ₁c, by simp [γ₁, gridLerp], by simp [γ₁, gridLerp], hγ₁m⟩
      | cons _ _ => exact (SimpleGraph.Walk.not_nil_cons htail).elim
    · obtain ⟨γ₂, hγ₂c, hγ₂0, hγ₂1, hγ₂m⟩ :=
        primal_walk_path hn hω tail htail fun e he ↦ hw e (List.mem_cons_of_mem _ he)
      let γ : ℝ → ℝ × ℝ := fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
      have hγc : Continuous γ := Continuous.if_le (hγ₁c.comp (by fun_prop))
        (hγ₂c.comp (by fun_prop)) continuous_id continuous_const
        fun t ht ↦ by rw [ht]; norm_num; simpa [γ₁, gridLerp] using hγ₂0.symm
      refine ⟨γ, hγc, by norm_num [γ, γ₁, gridLerp], by norm_num [γ, hγ₂1], fun t ht ↦ ?_⟩
      by_cases hle : t ≤ 1 / 2 <;> simp only [γ, hle, ↓reduceIte]
      exacts [hγ₁m _ ⟨by linarith [ht.1], by linarith⟩, hγ₂m _ ⟨by linarith, by linarith [ht.2]⟩]

private lemma dual_edge_hit {n : ℕ} (hn : 1 ≤ n) {Z : Set (ℝ × ℝ)} {ω : gridGraphZ2.edgeSet → Bool}
    (hω : ∀ e, ω e = false → (edgeSeg n e.val ∩ Z).Nonempty) {u v : ℤ × ℤ}
    (hadj : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Adj u v)
    (he_dual : ⟨s(u, v), gridGraphZ2.mem_edgeSet.mpr hadj.1⟩ ∈ rectDualEdges n) :
    ∃ z ∈ Z, dist z (dualPt n u) ≤ 1 / (n : ℝ) ∧ dist z (dualPt n v) ≤ 1 / (n : ℝ) := by
  obtain ⟨e₀, he₀_primal, he₀_eq⟩ := he_dual
  have h1 : planarDualConfigEquiv ω ⟨s(u, v), gridGraphZ2.mem_edgeSet.mpr hadj.1⟩ = true := hadj.2
  rw [← he₀_eq, planarDualConfigEquiv_apply_planarDualEdgeEquiv] at h1
  obtain ⟨z, ⟨u', v', huv, t, ⟨ht0, ht1⟩, rfl⟩, hzZ⟩ := hω e₀ (by simpa using h1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcoe : s(u, v) = (planarDualEdgeEquiv e₀ : Sym2 (ℤ × ℤ)) := congrArg Subtype.val he₀_eq.symm
  have hbound : ∀ w : ℤ × ℤ, w ∈ s(u, v) →
      dist (gridLerp (primalPt n u') (primalPt n v') t) (dualPt n w) ≤ 1 / (n : ℝ) := fun w hw ↦ by
    rcases he₀_primal with ⟨x, y, _, _, _, _, rfl⟩ | ⟨x, y, _, _, _, _, rfl⟩ <;>
      simp only [coe_horizGridEdge, coe_vertGridEdge, planarDualEdgeEquiv_horizGridEdge,
        planarDualEdgeEquiv_vertGridEdge] at huv hcoe <;>
      rw [Sym2.eq_iff] at huv <;> rw [hcoe, Sym2.mem_iff] at hw <;>
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [Prod.dist_eq, max_le_iff] <;>
      rcases hw with rfl | rfl <;> simp only [gridLerp, primalPt, dualPt, Real.dist_eq,
        Int.cast_sub, Int.cast_add, Int.cast_one] <;> constructor <;> rw [abs_le] <;>
        constructor <;> (field_simp [hn_pos.ne']; nlinarith)
  exact ⟨_, hzZ, hbound u (Sym2.mem_mk_left u v), hbound v (Sym2.mem_mk_right u v)⟩

private lemma dual_walk_part {n : ℕ} (hn : 1 ≤ n) {Z K_A K_B : Set (ℝ × ℝ)}
    (hZ_cov : Z ⊆ K_A ∪ K_B) {δ : ℝ} (hstep_lt : 2 / (n : ℝ) < δ)
    (hsep : ∀ p ∈ K_A, ∀ q ∈ K_B, δ < dist p q) {ω : gridGraphZ2.edgeSet → Bool}
    (hω : ∀ e, ω e = false → (edgeSeg n e.val ∩ Z).Nonempty) :
    ∀ {u v : ℤ × ℤ} (w : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Walk u v),
      (∀ e ∈ w.edges, ∃ he : e ∈ gridGraphZ2.edgeSet, ⟨e, he⟩ ∈ rectDualEdges n) →
      (∃ z ∈ K_A, dist z (dualPt n u) ≤ 1 / n) → ∃ z' ∈ K_A, dist z' (dualPt n v) ≤ 1 / n
  | _, _, .nil, _, hz => hz
  | u, v, @SimpleGraph.Walk.cons _ _ _ u' _ hadj rest, hw, ⟨z, hzA, hzu⟩ => by
    obtain ⟨_, he_dual⟩ := hw s(u, u') (List.mem_cons_self ..)
    obtain ⟨z₁, hz₁Z, hz₁u, hz₁u'⟩ := dual_edge_hit hn hω hadj he_dual
    have hz₁A : z₁ ∈ K_A := (hZ_cov hz₁Z).resolve_right fun hz₁B ↦ by
      have hd := dist_triangle z (dualPt n u) z₁
      rw [dist_comm (dualPt n u) z₁] at hd
      linarith [hsep z hzA z₁ hz₁B, (by ring : (1 : ℝ) / n + 1 / n = 2 / n)]
    exact dual_walk_part hn hZ_cov hstep_lt hsep hω rest
      (fun e he ↦ hw e (List.mem_cons_of_mem _ he)) ⟨z₁, hz₁A, hz₁u'⟩

private lemma exists_pos_lt {α : Type*} [TopologicalSpace α] {K : Set α} (hK : IsCompact K)
    {f : α → ℝ} (hf : Continuous f) (hpos : ∀ p ∈ K, 0 < f p) : ∃ δ > 0, ∀ p ∈ K, δ < f p := by
  classical
  exact if hne : K.Nonempty then
    let ⟨p₀, hp₀, hm⟩ := hK.exists_isMinOn hne hf.continuousOn
    ⟨f p₀ / 2, half_pos (hpos p₀ hp₀), fun _ hp ↦ (half_lt_self (hpos p₀ hp₀)).trans_le (hm hp)⟩
  else ⟨1, zero_lt_one, fun _ hp ↦ (hne ⟨_, hp⟩).elim⟩

/-- **Planar continuum wall-crossing theorem on $[0, 1]^2$**: every closed $Z \subseteq [0, 1]^2$
meeting every continuous path from $x = 0$ to $x = 1$ contains a continuum from $y = 0$ to $1$. -/
theorem exists_continuum_crossing_of_bdy_avoid {Z : Set (ℝ × ℝ)}
    (hZ_sub : Z ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (hZ_closed : IsClosed Z)
    (hblock : ∀ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Icc (0 : ℝ) 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) →
      (γ 0).1 = 0 → (γ 1).1 = 1 → ∃ t ∈ Icc (0 : ℝ) 1, γ t ∈ Z) :
    ∃ C ⊆ Z, TopologicalSpace.IsContinuum C ∧ (∃ p ∈ C, p.2 = 0) ∧ (∃ q ∈ C, q.2 = 1) := by
  classical
  -- Step 1: Assume no component meets both `y = 0` and `y = 1`, and extract a clopen bipartition.
  by_contra hno
  have : CompactSpace ↥Z := isCompact_iff_compactSpace.mp
    ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hZ_closed hZ_sub)
  let B₀ : Set ↥Z := {z | z.val.2 = 0}
  let T₀ : Set ↥Z := {z | z.val.2 = 1}
  have hpoint : ∀ z ∈ B₀, ∃ U : Set ↥Z, IsClopen U ∧ z ∈ U ∧ Disjoint U T₀ := fun z hz ↦ by
    have hdisj : Disjoint T₀ (connectedComponent z) := disjoint_left.mpr fun w hwT hwC ↦ hno
      ⟨Subtype.val '' connectedComponent z, Subtype.coe_image_subset Z _,
        TopologicalSpace.IsContinuum.image ⟨⟨z, mem_connectedComponent⟩,
          isClosed_connectedComponent.isCompact, isConnected_connectedComponent⟩
          continuous_subtypeVal.continuousOn,
        ⟨z.val, mem_image_of_mem _ mem_connectedComponent, hz⟩, ⟨w.val, mem_image_of_mem _ hwC,
            hwT⟩⟩
    rw [connectedComponent_eq_iInter_isClopen z] at hdisj
    obtain ⟨fin_z, hfin_z⟩ := (isClosed_eq (by fun_prop)
      continuous_const).isCompact.elim_finite_subfamily_closed
      (fun s : { s : Set ↥Z // IsClopen s ∧ z ∈ s } ↦ s.val) (fun s ↦ s.property.1.isClosed) hdisj
    exact ⟨⋂ s ∈ fin_z, s.val, isClopen_biInter_finset fun s _ ↦ s.property.1,
      mem_iInter₂.mpr fun s _ ↦ s.property.2, hfin_z.symm⟩
  choose! U hU_clopen hzU hU_disj using hpoint
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := (isClosed_eq (by fun_prop)
    continuous_const).isCompact.elim_finite_subcover_image
    (fun z hz ↦ (hU_clopen z hz).isOpen) (fun z hz ↦ mem_iUnion₂_of_mem hz (hzU z hz))
  let U_A : Set ↥Z := ⋃ z ∈ t, U z
  have hUA_clopen : IsClopen U_A := ht_fin.isClopen_biUnion fun z hz ↦ hU_clopen z (ht_sub hz)
  have hUd : Disjoint U_A T₀ := disjoint_iUnion₂_left.mpr fun z hz ↦ hU_disj z (ht_sub hz)
  let K_A : Set (ℝ × ℝ) := Subtype.val '' U_A
  let K_B : Set (ℝ × ℝ) := Subtype.val '' U_Aᶜ
  have hKA_comp : IsCompact K_A := hUA_clopen.isClosed.isCompact.image continuous_subtypeVal
  have hKB_comp : IsCompact K_B := hUA_clopen.compl.isClosed.isCompact.image continuous_subtypeVal
  have hZ_cov : Z ⊆ K_A ∪ K_B := fun p hp ↦
    if hpA : (⟨p, hp⟩ : ↥Z) ∈ U_A then Or.inl ⟨⟨p, hp⟩, hpA, rfl⟩ else Or.inr ⟨⟨p, hp⟩, hpA, rfl⟩
  -- Step 2: Obtain a positive separation margin `δ` and a grid mesh `n` with `4 / n < δ`.
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_pos_lt hKA_comp (f := fun p ↦ 1 - p.2) (by fun_prop) <| by
    rintro _ ⟨z, h, rfl⟩
    exact sub_pos.mpr ((hZ_sub z.property).2.2.lt_of_ne (disjoint_left.mp hUd h))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_pos_lt hKB_comp (f := Prod.snd) continuous_snd <| by
    rintro _ ⟨z, hz, rfl⟩
    exact (hZ_sub z.property).2.1.lt_of_ne fun h0 ↦ hz (ht_cov h0.symm)
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := exists_pos_lt (hKA_comp.prod hKB_comp) (f := fun pq ↦ dist pq.1 pq.2)
    continuous_dist fun ⟨_, _⟩ ⟨⟨z₁, hz₁, h₁⟩, ⟨z₂, hz₂, h₂⟩⟩ ↦
      dist_pos.mpr fun heq ↦ hz₂ (Subtype.val_injective (h₁.trans (heq.trans h₂.symm)) ▸ hz₁)
  let δ : ℝ := min δ₁ (min δ₂ δ₃)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos)
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (max 2 (4 / δ))
  have hn2 : (2 : ℝ) < (n : ℝ) := (le_max_left 2 _).trans_lt hn_gt
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by norm_num) hn2
  have hn1 : 1 ≤ n := by exact_mod_cast (lt_trans one_lt_two hn2).le
  have h4n_lt : 4 / (n : ℝ) < δ := (div_lt_iff₀ hn_pos).mpr
    (by simpa [mul_comm] using (div_lt_iff₀ hδ_pos).mp ((le_max_right 2 _).trans_lt hn_gt))
  -- Step 3: Apply planar primal-dual crossing complementarity on the `n × (n - 1)` grid.
  let ω : gridGraphZ2.edgeSet → Bool := fun e ↦ decide (Disjoint (edgeSeg n e.val) Z)
  rcases rectLRCrossing_or_planarDualConfigEquiv_rectDualTBCrossing hn1 ω with
    ⟨_, _, _, _, _, _, w, hw⟩ | ⟨x₁, x₂, _, _, _, _, w, hw⟩
  · obtain ⟨γ, hγc, hγ0, hγ1, hγm⟩ := primal_walk_path hn1 (fun _ ↦ of_decide_eq_true) w
      (fun h ↦ by have h := SimpleGraph.Walk.Nil.eq h; simp only [Prod.mk.injEq] at h; omega) hw
    obtain ⟨t, ht, htZ⟩ := hblock γ hγc.continuousOn (fun t ht ↦ (hγm t ht).1)
      (by simp [hγ0, primalPt]) (by simp [hγ1, primalPt, hn_pos.ne'])
    exact (hγm t ht).2 htZ
  · have hω_f (e) (he : ω e = false) := not_disjoint_iff_nonempty_inter.mp (of_decide_eq_false he)
    have hd_snd : ∀ z x (b : ℤ), dist z (dualPt n (x, b)) ≤ 1 / (n : ℝ) →
        |z.2 - ((b : ℝ) + 1 / 2) / (n : ℝ)| ≤ 1 / (n : ℝ) := fun z x b h ↦ by
      rw [Prod.dist_eq, max_le_iff] at h
      simpa [dualPt, Real.dist_eq] using h.2
    generalize hv_end : (x₂, (n : ℤ) - 1) = v_end at w
    cases w with
    | nil => have := congrArg Prod.snd hv_end; dsimp at this; omega
    | @cons _ u₁ _ hadj rest =>
      subst hv_end
      obtain ⟨_, he_dual⟩ := hw s((x₁, -1), u₁) (List.mem_cons_self ..)
      obtain ⟨z₀, hz₀Z, hz₀_bot, hz₀_u₁⟩ := dual_edge_hit hn1 hω_f hadj he_dual
      have hz₀A : z₀ ∈ K_A := (hZ_cov hz₀Z).resolve_right fun hz₀B ↦ by
        have hd2 := hd_snd z₀ x₁ (-1) hz₀_bot
        rw [Int.cast_neg, Int.cast_one, abs_le] at hd2
        have hy_le : z₀.2 ≤ 1 / (2 * (n : ℝ)) := by field_simp [hn_pos.ne'] at hd2 ⊢; linarith
        linarith [hδ₂ z₀ hz₀B, min_le_left δ₂ δ₃, min_le_right δ₁ (min δ₂ δ₃),
          lt_of_le_of_lt hy_le (lt_trans (by field_simp [hn_pos.ne']; linarith) h4n_lt)]
      obtain ⟨z_end, hz_endA, hz_end_top⟩ := dual_walk_part hn1 hZ_cov
        (lt_trans (by field_simp [hn_pos.ne']; linarith) h4n_lt)
        (fun p a q b ↦ ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (hδ₃ (p, q) ⟨a, b⟩))
        hω_f rest (fun e he ↦ hw e (List.mem_cons_of_mem _ he)) ⟨z₀, hz₀A, hz₀_u₁⟩
      have hd2 := hd_snd z_end x₂ ((n : ℤ) - 1) hz_end_top
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, abs_le] at hd2
      have hy_top : 1 - z_end.2 ≤ 3 / (2 * (n : ℝ)) := by field_simp [hn_pos.ne'] at hd2 ⊢; linarith
      linarith [hδ₁ z_end hz_endA, lt_of_le_of_lt hy_top (lt_trans
        (by field_simp [hn_pos.ne']; linarith) (lt_of_lt_of_le h4n_lt (min_le_left δ₁ _)))]

end PlanarCrossing

/-! ### 2. Oriented topological rectangles -/

/-- An *oriented topological rectangle* in $X$ parametrizes $[0, 1]^2$ injectively into $X$. -/
structure OrientedRect (X : Type*) [TopologicalSpace X] where
  /-- Underlying map $\mathbb{R} \times \mathbb{R} \to X$ parametrizing $[0, 1] \times [0, 1]$. -/
  param : ℝ × ℝ → X
  /-- Continuity of `param` on $[0, 1] \times [0, 1]$. -/
  continuousOn_param : ContinuousOn param (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  /-- Injectivity of `param` on $[0, 1] \times [0, 1]$. -/
  injOn_param : Set.InjOn param (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)

namespace OrientedRect

section General

variable {X : Type*} [TopologicalSpace X]

/-- Underlying compact set $\widetilde{R} = \mathrm{param}([0, 1] \times [0, 1]) \subseteq X$. -/
@[expose] def carrier (R : OrientedRect X) : Set X := R.param '' (Icc 0 1 ×ˢ Icc 0 1)

/-- Definitional unfolding of `OrientedRect.carrier`. -/
theorem carrier_def (R : OrientedRect X) : R.carrier = R.param '' (Icc 0 1 ×ˢ Icc 0 1) := rfl

/-- Left marked boundary component $R_{\ell}^- = \mathrm{param}(\{0\} \times [0, 1])$. -/
@[expose] def leftSide (R : OrientedRect X) : Set X := (fun y ↦ R.param (0, y)) '' Icc 0 1

/-- Definitional unfolding of `OrientedRect.leftSide`. -/
theorem leftSide_def (R : OrientedRect X) : R.leftSide = (fun y ↦ R.param (0, y)) '' Icc 0 1 := rfl

/-- Right marked boundary component $R_{r}^- = \mathrm{param}(\{1\} \times [0, 1])$. -/
@[expose] def rightSide (R : OrientedRect X) : Set X := (fun y ↦ R.param (1, y)) '' Icc 0 1

/-- Definitional unfolding of `OrientedRect.rightSide`. -/
theorem rightSide_def (R : OrientedRect X) :
    R.rightSide = (fun y ↦ R.param (1, y)) '' Icc 0 1 := rfl

/-- Marked exit/entry boundary $R^- = R_{\ell}^- \cup R_{r}^-$ of $R$. -/
@[expose] def boundaryMinus (R : OrientedRect X) : Set X := R.leftSide ∪ R.rightSide

/-- Definitional unfolding of `OrientedRect.boundaryMinus`. -/
theorem boundaryMinus_def (R : OrientedRect X) : R.boundaryMinus = R.leftSide ∪ R.rightSide := rfl

/-- Predicate expressing that $a, b \in X$ lie in opposite marked sides of $R$. -/
@[expose] def JoinsSides (R : OrientedRect X) (a b : X) : Prop :=
  (a ∈ R.leftSide ∧ b ∈ R.rightSide) ∨ (a ∈ R.rightSide ∧ b ∈ R.leftSide)

/-- Definitional equality for `OrientedRect.JoinsSides`. -/
theorem joinsSides_def (R : OrientedRect X) (a b : X) : R.JoinsSides a b =
    ((a ∈ R.leftSide ∧ b ∈ R.rightSide) ∨ (a ∈ R.rightSide ∧ b ∈ R.leftSide)) := rfl

/-- Pointwise characterization of `OrientedRect.JoinsSides`. -/
@[simp, grind =] theorem joinsSides_iff {R : OrientedRect X} {a b : X} : R.JoinsSides a b ↔
    (a ∈ R.leftSide ∧ b ∈ R.rightSide) ∨ (a ∈ R.rightSide ∧ b ∈ R.leftSide) := Iff.rfl

/-- Symmetry of `OrientedRect.JoinsSides`. -/
theorem JoinsSides.symm {R : OrientedRect X} {a b : X} (h : R.JoinsSides a b) : R.JoinsSides b a :=
  h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩

/-- The carrier of every oriented rectangle is compact. -/
theorem isCompact_carrier (R : OrientedRect X) : IsCompact R.carrier :=
  (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn R.continuousOn_param

/-- The carrier of every oriented rectangle is nonempty. -/
theorem nonempty_carrier (R : OrientedRect X) : R.carrier.Nonempty :=
  ⟨R.param (0, 0), (0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩

/-- The left marked side of $R$ lies in $R.\mathrm{carrier}$. -/
theorem leftSide_subset (R : OrientedRect X) : R.leftSide ⊆ R.carrier :=
  fun _ ⟨y, hy, heq⟩ ↦ heq ▸ ⟨(0, y), ⟨⟨le_rfl, zero_le_one⟩, hy⟩, rfl⟩

/-- The right marked side of $R$ lies in $R.\mathrm{carrier}$. -/
theorem rightSide_subset (R : OrientedRect X) : R.rightSide ⊆ R.carrier :=
  fun _ ⟨y, hy, heq⟩ ↦ heq ▸ ⟨(1, y), ⟨⟨zero_le_one, le_rfl⟩, hy⟩, rfl⟩

/-- Opposite marked sides of an oriented rectangle are disjoint. -/
theorem disjoint_sides (R : OrientedRect X) : Disjoint R.leftSide R.rightSide :=
  disjoint_left.mpr fun _ ⟨_, hy₁, h₁⟩ ⟨_, hy₂, h₂⟩ ↦ one_ne_zero (congrArg Prod.fst
    (R.injOn_param ⟨⟨zero_le_one, le_rfl⟩, hy₂⟩ ⟨⟨le_rfl, zero_le_one⟩, hy₁⟩ (h₂.trans h₁.symm)))

/-- Endpoints joining opposite marked sides of $R$ are distinct. -/
theorem ne_of_joinsSides {R : OrientedRect X} {a b : X} (h : R.JoinsSides a b) : a ≠ b := by
  rintro rfl
  rcases h with ⟨hL, hR⟩ | ⟨hR, hL⟩ <;> exact disjoint_left.mp R.disjoint_sides hL hR

/-- In a Hausdorff space $X$, `R.param` restricts to $[0, 1]^2 \simeq_t R.\mathrm{carrier}$. -/
@[expose] noncomputable def homeomorphUnitSquare [T2Space X] (R : OrientedRect X) :
    (↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ≃ₜ ↥R.carrier := by
  have : CompactSpace ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn R.param _ R.injOn_param)
    (R.continuousOn_param.mapsToRestrict (mapsTo_image R.param _))

/-- Evaluation of `OrientedRect.homeomorphUnitSquare` at a point of $[0, 1]^2$. -/
@[simp] theorem coe_homeomorphUnitSquare_apply [T2Space X] (R : OrientedRect X)
    (q : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) : (R.homeomorphUnitSquare q : X) = R.param q.val := rfl

end General

/-- Canonical oriented unit square $[0, 1] \times [0, 1] \subseteq \mathbb{R} \times \mathbb{R}$. -/
@[expose] def unitSquare : OrientedRect (ℝ × ℝ) := ⟨id, continuousOn_id, injOn_id _⟩

/-- The underlying parametrization map of `OrientedRect.unitSquare` is `id`. -/
@[simp] theorem unitSquare_param : unitSquare.param = id := rfl

/-- The carrier of `OrientedRect.unitSquare` is $[0, 1] \times [0, 1]$. -/
@[simp] theorem unitSquare_carrier : unitSquare.carrier = Icc 0 1 ×ˢ Icc 0 1 := image_id _

/-- Membership characterization for the left marked side of `OrientedRect.unitSquare`. -/
@[simp] theorem mem_unitSquare_leftSide {p : ℝ × ℝ} :
    p ∈ unitSquare.leftSide ↔ p.1 = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1 := by
  simp only [leftSide, unitSquare_param, id_eq, mem_image, Prod.ext_iff]
  exact ⟨fun ⟨_, hy, hx, hy'⟩ ↦ ⟨hx.symm, hy' ▸ hy⟩, fun ⟨hx, hy⟩ ↦ ⟨p.2, hy, hx.symm, rfl⟩⟩

/-- Membership characterization for the right marked side of `OrientedRect.unitSquare`. -/
@[simp] theorem mem_unitSquare_rightSide {p : ℝ × ℝ} :
    p ∈ unitSquare.rightSide ↔ p.1 = 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 := by
  simp only [rightSide, unitSquare_param, id_eq, mem_image, Prod.ext_iff]
  exact ⟨fun ⟨_, hy, hx, hy'⟩ ↦ ⟨hx.symm, hy' ▸ hy⟩, fun ⟨hx, hy⟩ ↦ ⟨p.2, hy, hx.symm, rfl⟩⟩

end OrientedRect

/-! ### 3. Stretching along the paths, composition, fixed points, and coin-tossing chaos -/

private lemma isCompact_sep {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {K : Set X}
    (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K) {C : Set Y} (hC : IsClosed C) :
    IsCompact {x ∈ K | f x ∈ C} := by
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  have heq : {x ∈ K | f x ∈ C} = Subtype.val '' {q : ↥K | f q.val ∈ C} :=
    ext fun x ↦ ⟨fun ⟨hxK, hfx⟩ ↦ ⟨⟨x, hxK⟩, hfx, rfl⟩, fun ⟨⟨_, hxK⟩, hfx, rfl⟩ ↦ ⟨hxK, hfx⟩⟩
  exact heq ▸ (hC.preimage (hf.comp_continuous continuous_subtypeVal
    Subtype.prop)).isCompact.image continuous_subtypeVal

section TopologicalSAP

variable {X : Type*} [TopologicalSpace X]

/-- $(K, \psi) : R_1 \leadsto R_2$: compact $K \subseteq R_1.\mathrm{carrier}$ on which $\psi$
is continuous and stretches every side-joining path in $R_1$ across opposite sides of $R_2$. -/
@[expose] def StretchesAlongOn (K : Set X) (ψ : X → X) (R₁ R₂ : OrientedRect X) : Prop :=
  K ⊆ R₁.carrier ∧ IsCompact K ∧ ContinuousOn ψ K ∧
    ∀ γ : ℝ → X, ContinuousOn γ (Icc 0 1) → (∀ t ∈ Icc 0 1, γ t ∈ R₁.carrier) →
      R₁.JoinsSides (γ 0) (γ 1) → ∃ t₀ t₁ : ℝ, 0 ≤ t₀ ∧ t₀ ≤ t₁ ∧ t₁ ≤ 1 ∧
        (∀ t ∈ Icc t₀ t₁, γ t ∈ K ∧ ψ (γ t) ∈ R₂.carrier) ∧ R₂.JoinsSides (ψ (γ t₀)) (ψ (γ t₁))

/-- Definitional equality for `Dynamics.StretchesAlongOn`. -/
theorem stretchesAlongOn_def (K : Set X) (ψ : X → X) (R₁ R₂ : OrientedRect X) :
    StretchesAlongOn K ψ R₁ R₂ = (K ⊆ R₁.carrier ∧ IsCompact K ∧ ContinuousOn ψ K ∧
      ∀ γ : ℝ → X, ContinuousOn γ (Icc 0 1) → (∀ t ∈ Icc 0 1, γ t ∈ R₁.carrier) →
        R₁.JoinsSides (γ 0) (γ 1) → ∃ t₀ t₁, 0 ≤ t₀ ∧ t₀ ≤ t₁ ∧ t₁ ≤ 1 ∧ (∀ t ∈ Icc t₀ t₁,
          γ t ∈ K ∧ ψ (γ t) ∈ R₂.carrier) ∧ R₂.JoinsSides (ψ (γ t₀)) (ψ (γ t₁))) := rfl

/-- Characterization of `Dynamics.StretchesAlongOn`. -/
@[simp, grind =] theorem stretchesAlongOn_iff {K : Set X} {ψ : X → X} {R₁ R₂ : OrientedRect X} :
    StretchesAlongOn K ψ R₁ R₂ ↔ K ⊆ R₁.carrier ∧ IsCompact K ∧ ContinuousOn ψ K ∧
      ∀ γ : ℝ → X, ContinuousOn γ (Icc 0 1) → (∀ t ∈ Icc 0 1, γ t ∈ R₁.carrier) →
        R₁.JoinsSides (γ 0) (γ 1) → ∃ t₀ t₁, 0 ≤ t₀ ∧ t₀ ≤ t₁ ∧ t₁ ≤ 1 ∧ (∀ t ∈ Icc t₀ t₁,
          γ t ∈ K ∧ ψ (γ t) ∈ R₂.carrier) ∧ R₂.JoinsSides (ψ (γ t₀)) (ψ (γ t₁)) := Iff.rfl

/-- Global stretching along the paths $\psi : R_1 \leadsto R_2$ on $K = R_1.\mathrm{carrier}$. -/
@[expose] def StretchesAlong (ψ : X → X) (R₁ R₂ : OrientedRect X) :=
  StretchesAlongOn R₁.carrier ψ R₁ R₂

/-- Definitional equality for `Dynamics.StretchesAlong`. -/
theorem stretchesAlong_def (ψ : X → X) (R₁ R₂ : OrientedRect X) :
    StretchesAlong ψ R₁ R₂ = StretchesAlongOn R₁.carrier ψ R₁ R₂ := rfl

/-- Characterization of `Dynamics.StretchesAlong`. -/
@[simp, grind =] theorem stretchesAlong_iff {ψ : X → X} {R₁ R₂ : OrientedRect X} :
    StretchesAlong ψ R₁ R₂ ↔ StretchesAlongOn R₁.carrier ψ R₁ R₂ := Iff.rfl

/-- Multi-branch stretching along the paths $\psi : R_1 \leadsto^m R_2$ across $m$ pairwise
disjoint compact subsets $K_0, \dots, K_{m-1} \subseteq R_1.\mathrm{carrier}$. -/
@[expose] def StretchesAlongMulti (m : ℕ) (K : Fin m → Set X) (ψ : X → X)
    (R₁ R₂ : OrientedRect X) : Prop :=
  Pairwise (Disjoint on K) ∧ ∀ i : Fin m, StretchesAlongOn (K i) ψ R₁ R₂

/-- Definitional equality for `Dynamics.StretchesAlongMulti`. -/
theorem stretchesAlongMulti_def (m : ℕ) (K : Fin m → Set X) (ψ : X → X) (R₁ R₂ : OrientedRect X) :
    StretchesAlongMulti m K ψ R₁ R₂ =
      (Pairwise (Disjoint on K) ∧ ∀ i, StretchesAlongOn (K i) ψ R₁ R₂) := rfl

/-- Characterization of `Dynamics.StretchesAlongMulti`. -/
@[simp, grind =] theorem stretchesAlongMulti_iff {m : ℕ} {K : Fin m → Set X} {ψ : X → X}
    {R₁ R₂ : OrientedRect X} : StretchesAlongMulti m K ψ R₁ R₂ ↔
      Pairwise (Disjoint on K) ∧ ∀ i, StretchesAlongOn (K i) ψ R₁ R₂ := Iff.rfl

/-- Every compact set $K$ witnessing `StretchesAlongOn K ψ R₁ R₂` is nonempty. -/
theorem StretchesAlongOn.nonempty {K : Set X} {ψ : X → X} {R₁ R₂ : OrientedRect X}
    (h : StretchesAlongOn K ψ R₁ R₂) : K.Nonempty := by
  obtain ⟨t₀, _, _, ht₀₁, _, hmem, _⟩ := h.2.2.2 (fun t ↦ R₁.param (t, 0))
    (R₁.continuousOn_param.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ ht ↦ ⟨ht, le_rfl, zero_le_one⟩) (fun t ht ↦ ⟨(t, 0), ⟨ht, le_rfl, zero_le_one⟩, rfl⟩)
    (Or.inl ⟨⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩)
  exact ⟨R₁.param (t₀, 0), (hmem t₀ ⟨le_rfl, ht₀₁⟩).1⟩

/-- Monotonicity of `StretchesAlongOn` under enlarging the compact subset $K \subseteq K'$. -/
theorem StretchesAlongOn.mono {K K' : Set X} {ψ : X → X} {R₁ R₂ : OrientedRect X}
    (h : StretchesAlongOn K ψ R₁ R₂) (hKK' : K ⊆ K') (hK'R : K' ⊆ R₁.carrier)
    (hK'c : IsCompact K') (hψc : ContinuousOn ψ K') : StretchesAlongOn K' ψ R₁ R₂ :=
  ⟨hK'R, hK'c, hψc, fun γ hγc hγm hγs ↦ let ⟨t₀, t₁, h0, h01, h1, hm, hs⟩ := h.2.2.2 γ hγc hγm hγs
    ⟨t₀, t₁, h0, h01, h1, fun t ht ↦ ⟨hKK' (hm t ht).1, (hm t ht).2⟩, hs⟩⟩

/-- Time-reversal symmetry criterion for `StretchesAlongOn` via left-to-right paths. -/
theorem stretchesAlongOn_of_left_to_right {K : Set X} {ψ : X → X} {R₁ R₂ : OrientedRect X}
    (hsub : K ⊆ R₁.carrier) (hcomp : IsCompact K) (hcont : ContinuousOn ψ K)
    (hpath : ∀ γ : ℝ → X, ContinuousOn γ (Icc 0 1) → (∀ t ∈ Icc 0 1, γ t ∈ R₁.carrier) →
      γ 0 ∈ R₁.leftSide → γ 1 ∈ R₁.rightSide → ∃ t₀ t₁ : ℝ, 0 ≤ t₀ ∧ t₀ ≤ t₁ ∧ t₁ ≤ 1 ∧
        (∀ t ∈ Icc t₀ t₁, γ t ∈ K ∧ ψ (γ t) ∈ R₂.carrier) ∧ R₂.JoinsSides (ψ (γ t₀)) (ψ (γ t₁))) :
    StretchesAlongOn K ψ R₁ R₂ := by
  refine ⟨hsub, hcomp, hcont, fun γ hγc hγm hγs ↦ ?_⟩
  rcases hγs with ⟨hL, hR⟩ | ⟨hR, hL⟩
  · exact hpath γ hγc hγm hL hR
  · have hrev : MapsTo (fun s : ℝ ↦ 1 - s) (Icc 0 1) (Icc 0 1) :=
      fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
    obtain ⟨s₀, s₁, hs0, hs01, hs1, hm, hs⟩ := hpath (fun s ↦ γ (1 - s))
      (hγc.comp (by fun_prop) hrev) (fun s hs ↦ hγm _ (hrev hs)) (by simpa) (by simpa)
    exact ⟨1 - s₁, 1 - s₀, by linarith, by linarith, by linarith, fun t ht ↦
      by simpa using hm (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simpa using hs.symm⟩

/-- **Functorial composition for `StretchesAlongOn`** in a Hausdorff space. -/
theorem stretchesAlongOn_comp [T2Space X] {K₁ K₂ : Set X} {ψ₁ ψ₂ : X → X}
    {R₁ R₂ R₃ : OrientedRect X} (h₁ : StretchesAlongOn K₁ ψ₁ R₁ R₂)
    (h₂ : StretchesAlongOn K₂ ψ₂ R₂ R₃) :
    StretchesAlongOn {x ∈ K₁ | ψ₁ x ∈ K₂} (ψ₂ ∘ ψ₁) R₁ R₃ := by
  refine ⟨(sep_subset _ _).trans h₁.1, isCompact_sep h₁.2.1 h₁.2.2.1 h₂.2.1.isClosed,
    h₂.2.2.1.comp (h₁.2.2.1.mono (sep_subset _ _)) (fun _ hx ↦ hx.2), fun γ hγc hγm hγs ↦ ?_⟩
  obtain ⟨t₀, t₁, ht0, ht01, ht1, hmem₁, hsides₁⟩ := h₁.2.2.2 γ hγc hγm hγs
  have ht_lt : t₀ < t₁ := lt_of_le_of_ne ht01 fun heq ↦ R₂.ne_of_joinsSides hsides₁ (by rw [heq])
  let α : ℝ → ℝ := fun s ↦ (1 - s) * t₀ + s * t₁
  have hα : MapsTo α (Icc 0 1) (Icc t₀ t₁) := fun _ hs ↦ lerp_mem ⟨le_rfl, ht01⟩ ⟨ht01, le_rfl⟩ hs
  obtain ⟨s₀, s₁, hs0, hs01, hs1, hm₂, hs₂⟩ := h₂.2.2.2 (fun s ↦ ψ₁ (γ (α s)))
    (h₁.2.2.1.comp ((hγc.mono (Icc_subset_Icc ht0 ht1)).comp (by fun_prop) hα) fun s hs ↦
      (hmem₁ _ (hα hs)).1) (fun s hs ↦ (hmem₁ _ (hα hs)).2) (by simpa [α] using hsides₁)
  refine ⟨α s₀, α s₁, by nlinarith, by nlinarith, by nlinarith, fun u hu ↦ ?_, by simpa using hs₂⟩
  let s : ℝ := (u - t₀) / (t₁ - t₀)
  have hdt : 0 < t₁ - t₀ := sub_pos.mpr ht_lt
  have hsm : s ∈ Icc s₀ s₁ := ⟨(le_div_iff₀ hdt).mpr (by dsimp [α] at hu; nlinarith [hu.1]),
    (div_le_iff₀ hdt).mpr (by dsimp [α] at hu; nlinarith [hu.2])⟩
  have hαs : α s = u := by dsimp [α, s]; field_simp [hdt.ne']; ring
  have hm₁ := hmem₁ u (hαs ▸ hα ⟨le_trans hs0 hsm.1, le_trans hsm.2 hs1⟩)
  exact ⟨⟨hm₁.1, by simpa [hαs] using (hm₂ s hsm).1⟩, by simpa [hαs] using (hm₂ s hsm).2⟩

/-- **Composition for `StretchesAlong`** if $\psi_2$ is continuous on $\psi_1(\widetilde{R}_1)$. -/
theorem stretchesAlong_comp [T2Space X] {ψ₁ ψ₂ : X → X} {R₁ R₂ R₃ : OrientedRect X}
    (h₁ : StretchesAlong ψ₁ R₁ R₂) (h₂ : StretchesAlong ψ₂ R₂ R₃)
    (hcont₂ : ContinuousOn ψ₂ (ψ₁ '' R₁.carrier)) : StretchesAlong (ψ₂ ∘ ψ₁) R₁ R₃ :=
  (stretchesAlongOn_comp h₁ h₂).mono (sep_subset _ _) Subset.rfl R₁.isCompact_carrier
    (hcont₂.comp h₁.2.2.1 (mapsTo_image ψ₁ R₁.carrier))

/-- Specialization of `Dynamics.stretchesAlong_comp` when $\psi_2$ is globally continuous. -/
theorem stretchesAlong_comp_of_continuous [T2Space X] {ψ₁ ψ₂ : X → X} {R₁ R₂ R₃ : OrientedRect X}
    (h₁ : StretchesAlong ψ₁ R₁ R₂) (h₂ : StretchesAlong ψ₂ R₂ R₃) (hcont₂ : Continuous ψ₂) :
    StretchesAlong (ψ₂ ∘ ψ₁) R₁ R₃ := stretchesAlong_comp h₁ h₂ hcont₂.continuousOn

/-- **Composition of `StretchesAlongMulti` with `StretchesAlong`** in a Hausdorff space. -/
theorem stretchesAlongMulti_comp_stretchesAlong [T2Space X] {m : ℕ} {K : Fin m → Set X}
    {ψ₁ ψ₂ : X → X} {R₁ R₂ R₃ : OrientedRect X} (h₁ : StretchesAlongMulti m K ψ₁ R₁ R₂)
    (h₂ : StretchesAlong ψ₂ R₂ R₃) :
    StretchesAlongMulti m (fun i ↦ {x ∈ K i | ψ₁ x ∈ R₂.carrier}) (ψ₂ ∘ ψ₁) R₁ R₃ :=
  ⟨fun _ _ hij ↦ (h₁.1 hij).mono (sep_subset _ _) (sep_subset _ _),
    fun i ↦ stretchesAlongOn_comp (h₁.2 i) h₂⟩

/-- **Fixed-point theorem for `StretchesAlongOn`** in a Hausdorff space. -/
theorem exists_fixedPoint_of_stretchesAlongOn [T2Space X] {K : Set X} {ψ : X → X}
    {R : OrientedRect X} (h : StretchesAlongOn K ψ R R) : ∃ z ∈ K, ψ z = z := by
  classical
  -- Step 1: Pull back `K ∩ ψ⁻¹(R.carrier)` to `[0, 1]^2` along `R.homeomorphUnitSquare`.
  let K₀ : Set (ℝ × ℝ) := {p ∈ sq01 | R.param p ∈ {z ∈ K | ψ z ∈ R.carrier}}
  have hK₀ : IsCompact K₀ := isCompact_sep (isCompact_Icc.prod isCompact_Icc) R.continuousOn_param
    (isCompact_sep h.2.1 h.2.2.1 R.isCompact_carrier.isClosed).isClosed
  let e := R.homeomorphUnitSquare
  let F : ℝ × ℝ → ℝ × ℝ :=
      fun p ↦ if hp : ψ (R.param p) ∈ R.carrier then (e.symm ⟨_, hp⟩).val else 0
  have hFc : ContinuousOn F K₀ := by
    rw [continuousOn_iff_continuous_domRestrict, show K₀.domRestrict F =
      fun q : ↥K₀ ↦ (e.symm ⟨ψ (R.param q.val), q.property.2.2⟩).val from funext fun q ↦ by
        dsimp [Set.domRestrict, F]; split_ifs with hp; exacts [rfl, (hp q.property.2.2).elim]]
    exact continuous_subtypeVal.comp (e.symm.continuous.comp ((h.2.2.1.comp_continuous
      (R.continuousOn_param.comp_continuous continuous_subtypeVal fun q ↦ q.property.1)
      fun q ↦ q.property.2.1).subtype_mk fun q ↦ q.property.2.2))
  have hFm : ∀ p ∈ K₀, F p ∈ sq01 ∧ R.param (F p) = ψ (R.param p) := fun p hp ↦ by
    dsimp only [F]
    split_ifs with hp'
    exacts [⟨(e.symm _).property, congrArg Subtype.val (e.apply_symm_apply ⟨_, hp'⟩)⟩,
        (hp' hp.2.2).elim]
  -- Step 2: Show the first-coordinate fixed locus `Z₁` blocks every horizontal path in `[0, 1]^2`.
  let Z₁ : Set (ℝ × ℝ) := {p ∈ K₀ | ((F p).1, p.1) ∈ {q : ℝ × ℝ | q.1 = q.2}}
  have hZ₁_cl : IsClosed Z₁ := (isCompact_sep hK₀ ((continuous_fst.comp_continuousOn hFc).prodMk
    continuous_fst.continuousOn) (isClosed_eq continuous_fst continuous_snd)).isClosed
  have hZ₁_blk : ∀ γ₀ : ℝ → ℝ × ℝ, ContinuousOn γ₀ (Icc 0 1) → (∀ t ∈ Icc 0 1, γ₀ t ∈ sq01) →
      (γ₀ 0).1 = 0 → (γ₀ 1).1 = 1 → ∃ t ∈ Icc 0 1, γ₀ t ∈ Z₁ := fun γ₀ hγc hγm hγ0 hγ1 ↦ by
    obtain ⟨t₀, t₁, ht0, ht01, ht1, hm, hs⟩ := h.2.2.2 (fun t ↦ R.param (γ₀ t))
      (R.continuousOn_param.comp hγc hγm) (fun t ht ↦ ⟨γ₀ t, hγm t ht, rfl⟩)
      (Or.inl ⟨⟨_, (hγm 0 ⟨le_rfl, zero_le_one⟩).2, congrArg R.param (Prod.ext hγ0.symm rfl)⟩,
        ⟨_, (hγm 1 ⟨zero_le_one, le_rfl⟩).2, congrArg R.param (Prod.ext hγ1.symm rfl)⟩⟩)
    have hsub : MapsTo γ₀ (Icc t₀ t₁) K₀ := fun t h ↦ ⟨hγm t ⟨ht0.trans h.1, h.2.trans ht1⟩, hm t h⟩
    let g : ℝ → ℝ := fun t ↦ (F (γ₀ t)).1 - (γ₀ t).1
    have hgc : ContinuousOn g (Icc t₀ t₁) := (continuous_fst.comp_continuousOn
      (hFc.comp (hγc.mono (Icc_subset_Icc ht0 ht1)) hsub)).sub
      (continuous_fst.comp_continuousOn (hγc.mono (Icc_subset_Icc ht0 ht1)))
    have hzero : ∀ u ∈ Icc t₀ t₁, ∀ v ∈ Icc t₀ t₁, ψ (R.param (γ₀ u)) ∈ R.leftSide →
        ψ (R.param (γ₀ v)) ∈ R.rightSide → 0 ∈ g '' Icc t₀ t₁ :=
      fun u hu v hv ⟨yL, hyL, hL⟩ ⟨yR, hyR, hR⟩ ↦
        have hu0 : (F (γ₀ u)).1 = 0 := congrArg Prod.fst (R.injOn_param (hFm (γ₀ u) (hsub hu)).1
          ⟨⟨le_rfl, zero_le_one⟩, hyL⟩ ((hFm (γ₀ u) (hsub hu)).2.trans hL.symm))
        have hv1 : (F (γ₀ v)).1 = 1 := congrArg Prod.fst (R.injOn_param (hFm (γ₀ v) (hsub hv)).1
          ⟨⟨zero_le_one, le_rfl⟩, hyR⟩ ((hFm (γ₀ v) (hsub hv)).2.trans hR.symm))
        (isPreconnected_Icc.image g hgc).Icc_subset (mem_image_of_mem g hu) (mem_image_of_mem g hv)
          ⟨by dsimp [g]; linarith [(hsub hu).1.1.1], by dsimp [g]; linarith [(hsub hv).1.1.2]⟩
    obtain ⟨t, ht, hgt⟩ := hs.elim (fun s' ↦ hzero t₀ ⟨le_rfl, ht01⟩ t₁ ⟨ht01, le_rfl⟩ s'.1 s'.2)
      (fun s' ↦ hzero t₁ ⟨ht01, le_rfl⟩ t₀ ⟨le_rfl, ht01⟩ s'.2 s'.1)
    exact ⟨t, ⟨ht0.trans ht.1, ht.2.trans ht1⟩, hsub ht, sub_eq_zero.mp hgt⟩
  -- Step 3: Extract a vertical continuum `C ⊆ Z₁` and apply IVT to the second coordinate on `C`.
  obtain ⟨C, hCZ₁, hCc, ⟨p₀, hp₀, hp₀0⟩, ⟨q₀, hq₀, hq₀1⟩⟩ :=
    exists_continuum_crossing_of_bdy_avoid (Z := Z₁) (fun _ hp ↦ hp.1.1) hZ₁_cl hZ₁_blk
  have hCK : C ⊆ K₀ := fun _ hp ↦ (hCZ₁ hp).1
  obtain ⟨c, hcC, hc2⟩ : (0 : ℝ) ∈ (fun p ↦ (F p).2 - p.2) '' C :=
    (hCc.isPreconnected.image _ (((continuous_snd.comp_continuousOn hFc).sub
      continuous_snd.continuousOn).mono hCK)).Icc_subset (mem_image_of_mem _ hq₀)
      (mem_image_of_mem _ hp₀)
      ⟨by dsimp; linarith [(hFm q₀ (hCK hq₀)).1.2.2], by dsimp; linarith [(hFm p₀ (hCK hp₀)).1.2.1]⟩
  have h1 : (F c).1 = c.1 := (hCZ₁ hcC).2
  have h2 : (F c).2 = c.2 := sub_eq_zero.mp hc2
  exact ⟨R.param c, (hCK hcC).2.1, by rw [← (hFm c (hCK hcC)).2, Prod.ext h1 h2]⟩

/-- **Fixed-point theorem for `StretchesAlong`** in a Hausdorff space. -/
theorem exists_fixedPoint_of_stretchesAlong [T2Space X] {ψ : X → X} {R : OrientedRect X}
    (h : StretchesAlong ψ R R) : ∃ z ∈ R.carrier, ψ z = z := exists_fixedPoint_of_stretchesAlongOn h

/-- **Symbolic coin-tossing chaos** on $m \ge 2$ symbols inside $Q \subseteq X$. -/
@[expose] def InducesCoinTossingChaos (m : ℕ) (Φ : X ≃ₜ X) (Q : Set X) : Prop :=
  2 ≤ m ∧ ∃ H : Fin m → Set X, (∀ j, (H j).Nonempty ∧ IsCompact (H j) ∧ H j ⊆ Q) ∧
    Pairwise (Disjoint on H) ∧ (∀ s : ℤ → Fin m, ∃ z ∈ Q, ∀ i : ℤ, (Φ ^ i) z ∈ H (s i)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ s : ℤ → Fin m, (∀ i : ℤ, s (i + (k : ℤ)) = s i) →
      ∃ z ∈ Q, (Φ ^ (k : ℤ)) z = z ∧ ∀ i : ℤ, (Φ ^ i) z ∈ H (s i))

/-- Definitional equality for `Dynamics.InducesCoinTossingChaos`. -/
theorem inducesCoinTossingChaos_def (m : ℕ) (Φ : X ≃ₜ X) (Q : Set X) :
    InducesCoinTossingChaos m Φ Q = (2 ≤ m ∧ ∃ H : Fin m → Set X,
      (∀ j, (H j).Nonempty ∧ IsCompact (H j) ∧ H j ⊆ Q) ∧ Pairwise (Disjoint on H) ∧
      (∀ s : ℤ → Fin m, ∃ z ∈ Q, ∀ i : ℤ, (Φ ^ i) z ∈ H (s i)) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ s : ℤ → Fin m, (∀ i : ℤ, s (i + (k : ℤ)) = s i) →
        ∃ z ∈ Q, (Φ ^ (k : ℤ)) z = z ∧ ∀ i : ℤ, (Φ ^ i) z ∈ H (s i))) := rfl

/-- Characterization of `Dynamics.InducesCoinTossingChaos`. -/
@[simp, grind =] theorem inducesCoinTossingChaos_iff {m : ℕ} {Φ : X ≃ₜ X} {Q : Set X} :
    InducesCoinTossingChaos m Φ Q ↔ 2 ≤ m ∧ ∃ H : Fin m → Set X,
      (∀ j, (H j).Nonempty ∧ IsCompact (H j) ∧ H j ⊆ Q) ∧ Pairwise (Disjoint on H) ∧
      (∀ s : ℤ → Fin m, ∃ z ∈ Q, ∀ i : ℤ, (Φ ^ i) z ∈ H (s i)) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ s : ℤ → Fin m, (∀ i : ℤ, s (i + (k : ℤ)) = s i) →
        ∃ z ∈ Q, (Φ ^ (k : ℤ)) z = z ∧ ∀ i : ℤ, (Φ ^ i) z ∈ H (s i)) := Iff.rfl

/-- Monotonicity of `InducesCoinTossingChaos` under enlarging $Q \subseteq Q'$. -/
theorem InducesCoinTossingChaos.mono {m : ℕ} {Φ : X ≃ₜ X} {Q Q' : Set X}
    (h : InducesCoinTossingChaos m Φ Q) (hsub : Q ⊆ Q') : InducesCoinTossingChaos m Φ Q' :=
  let ⟨hm, H, hH, hdisj, hitin, hper⟩ := h
  ⟨hm, H, fun j ↦ ⟨(hH j).1, (hH j).2.1, (hH j).2.2.trans hsub⟩, hdisj,
    fun s ↦ let ⟨z, hzQ, hz⟩ := hitin s; ⟨z, hsub hzQ, hz⟩,
    fun k hk s hs ↦ let ⟨z, hzQ, hfix, hz⟩ := hper k hk s hs; ⟨z, hsub hzQ, hfix, hz⟩⟩

/-- **Minimal-period periodic orbits under coin-tossing chaos**. -/
theorem exists_minimalPeriod_of_inducesCoinTossingChaos {m : ℕ} {Φ : X ≃ₜ X} {Q : Set X}
    (h : InducesCoinTossingChaos m Φ Q) {k : ℕ} (hk : 1 ≤ k) {s : ℤ → Fin m}
    (hper : ∀ i : ℤ, s (i + (k : ℤ)) = s i)
    (hmin : ∀ d : ℕ, 1 ≤ d → d < k → ∃ i : ℤ, s (i + (d : ℤ)) ≠ s i) :
    ∃ z ∈ Q, (Φ ^ (k : ℤ)) z = z ∧ ∀ d : ℕ, 1 ≤ d → d < k → (Φ ^ (d : ℤ)) z ≠ z := by
  obtain ⟨_, H, _, hdisj, _, hper_orb⟩ := h
  obtain ⟨z, hzQ, hzk, hzH⟩ := hper_orb k hk s hper
  refine ⟨z, hzQ, hzk, fun d hd hdk heq ↦ ?_⟩
  obtain ⟨i, hne⟩ := hmin d hd hdk
  have h1 := hzH (i + (d : ℤ))
  rw [zpow_add, Homeomorph.mul_apply, heq] at h1
  exact disjoint_left.mp (hdisj hne) h1 (hzH i)

private def wordSet {m : ℕ} (K : Fin m → Set X) (Φ : X ≃ₜ X) (w : ℕ → Fin m) (r : ℕ) : Set X :=
  {x | ∀ j ≤ r, (Φ ^ (j : ℤ)) x ∈ K (w j)}

private lemma wordSet_sap [T2Space X] {m : ℕ} {K : Fin m → Set X} {Φ : X ≃ₜ X} {R : OrientedRect X}
    (h : StretchesAlongMulti m K (⇑Φ) R R) (w : ℕ → Fin m) (r : ℕ) :
    StretchesAlongOn (wordSet K Φ w r) (⇑(Φ ^ ((r + 1 : ℕ) : ℤ))) R R := by
  induction r with
  | zero =>
    have h0 : wordSet K Φ w 0 = K (w 0) := ext fun x ↦ ⟨fun hx ↦ by simpa using hx 0 le_rfl,
      fun hx j hj ↦ by obtain rfl := Nat.le_zero.mp hj; simpa using hx⟩
    simpa [h0] using h.2 (w 0)
  | succ r ih =>
    have hset : {x ∈ wordSet K Φ w r | (Φ ^ ((r + 1 : ℕ) : ℤ)) x ∈ K (w (r + 1))} =
        wordSet K Φ w (r + 1) := ext fun x ↦ ⟨fun ⟨h1, h2⟩ j hj ↦
          (Nat.lt_or_eq_of_le hj).elim (fun hlt ↦ h1 j (by omega)) (· ▸ h2),
        fun hx ↦ ⟨fun j hj ↦ hx j (by omega), hx (r + 1) le_rfl⟩⟩
    have hpow : (⇑(Φ ^ ((r + 1 + 1 : ℕ) : ℤ)) : X → X) = ⇑Φ ∘ ⇑(Φ ^ ((r + 1 : ℕ) : ℤ)) := by
      ext x
      rw [show ((r + 1 + 1 : ℕ) : ℤ) = 1 + ((r + 1 : ℕ) : ℤ) by omega, zpow_add, zpow_one,
        Homeomorph.mul_apply, comp_apply]
    simpa only [hset, hpow] using stretchesAlongOn_comp ih (h.2 (w (r + 1)))

private lemma zpow_fixed (g : X ≃ₜ X) {z : X} (hz : g z = z) (q : ℤ) : (g ^ q) z = z := by
  induction q using Int.induction_on with
  | zero => rfl
  | succ _ ih => rw [zpow_add, zpow_one, Homeomorph.mul_apply, hz, ih]
  | pred _ ih => rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Homeomorph.mul_apply,
      Homeomorph.inv_apply, g.symm_apply_eq.mpr hz.symm, ih]

private lemma periodic_mul {α : Type*} {s : ℤ → α} {k : ℤ}
    (hper : ∀ i : ℤ, s (i + k) = s i) (i q : ℤ) : s (i + k * q) = s i := by
  induction q using Int.induction_on with
  | zero => simp
  | succ _ ih => rw [mul_add, mul_one, ← add_assoc, hper, ih]
  | pred _ ih =>
    have hs (j) : s (j - k) = s j := by simpa using (hper (j - k)).symm
    rw [mul_sub, mul_one, ← add_sub_assoc, hs, ih]

/-- **Coin-tossing chaos from multi-branch stretching along the paths**. -/
theorem inducesCoinTossingChaos_of_stretchesAlongMulti [T2Space X] {m : ℕ} (hm : 2 ≤ m)
    {K : Fin m → Set X} {Φ : X ≃ₜ X} {R : OrientedRect X} (h : StretchesAlongMulti m K (⇑Φ) R R) :
    InducesCoinTossingChaos m Φ R.carrier := by
  refine ⟨hm, K, fun j ↦ ⟨(h.2 j).nonempty, (h.2 j).2.1, (h.2 j).1⟩, h.1, ?_, ?_⟩
  · -- Step 1: Realize arbitrary two-sided itineraries by nested compact intersections.
    intro s
    let C (N : ℕ) : Set X := R.carrier ∩ ⋂ i ∈ Icc (-(N : ℤ)) N, (Φ ^ i) ⁻¹' K (s i)
    have hC_cl : ∀ N, IsClosed (C N) := fun N ↦ R.isCompact_carrier.isClosed.inter
      (isClosed_biInter fun i _ ↦ (h.2 (s i)).2.1.isClosed.preimage (Φ ^ i).continuous)
    have hC_ne : ∀ N : ℕ, (C N).Nonempty := fun N ↦ by
      let w : ℕ → Fin m := fun j ↦ s ((j : ℤ) - (N : ℤ))
      obtain ⟨x, hx⟩ := (wordSet_sap h w (2 * N)).nonempty
      refine ⟨(Φ ^ (N : ℤ)) x, (h.2 (w N)).1 (hx N (by omega)), mem_iInter₂.mpr fun i ⟨_, _⟩ ↦ ?_⟩
      let j : ℕ := (i + (N : ℤ)).toNat
      have hj : (j : ℤ) = i + N := Int.toNat_of_nonneg (by omega)
      change (Φ ^ i) ((Φ ^ (N : ℤ)) x) ∈ K (s i)
      rw [← Homeomorph.mul_apply, ← zpow_add, ← hj, show s i = w j from congrArg s (by omega)]
      exact hx j (by omega)
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
      (fun N _ ⟨hzR, hz⟩ ↦ ⟨hzR, mem_iInter₂.mpr fun i ⟨hlo, hhi⟩ ↦
        mem_iInter₂.mp hz i ⟨by omega, by omega⟩⟩) hC_ne
      (R.isCompact_carrier.of_isClosed_subset (hC_cl 0) inter_subset_left) hC_cl
    rw [mem_iInter] at hz
    refine ⟨z, (hz 0).1, fun i ↦ mem_iInter₂.mp (hz i.natAbs).2 i ⟨?_, ?_⟩⟩
      <;> (have := Int.natCast_natAbs i; omega)
  · -- Step 2: Realize `k`-periodic itineraries via fixed points of `Φ ^ k` on `wordSet`.
    intro k hk s hper
    let w : ℕ → Fin m := fun j ↦ s (j : ℤ)
    obtain ⟨z, hz_word, hfix⟩ := exists_fixedPoint_of_stretchesAlongOn
      (by simpa only [show ((k - 1 + 1 : ℕ) : ℤ) = (k : ℤ) by omega] using wordSet_sap h w (k - 1))
    refine ⟨z, (h.2 (w 0)).1 (by simpa using hz_word 0 (Nat.zero_le _)), hfix, fun i ↦ ?_⟩
    have hk_pos : (0 : ℤ) < k := Nat.cast_pos.mpr hk
    let j : ℕ := (i % (k : ℤ)).toNat
    have hj_eq : (j : ℤ) = i % (k : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg i hk_pos.ne')
    have hi_eq : i = (j : ℤ) + (k : ℤ) * (i / (k : ℤ)) := hj_eq ▸ (Int.emod_add_mul_ediv i k).symm
    have hpow : (Φ ^ i) z = (Φ ^ (j : ℤ)) z := by
      (conv_lhs => rw [hi_eq])
      rw [zpow_add, Homeomorph.mul_apply, zpow_mul, zpow_fixed _ hfix]
    have hsi : s i = w j := by (conv_lhs => rw [hi_eq]); exact periodic_mul hper _ _
    have := hj_eq ▸ Int.emod_lt_of_pos i hk_pos
    rw [hpow, hsi]
    exact hz_word j (by omega)

/-- **Two-stage composition criterion for coin-tossing chaos**. -/
theorem inducesCoinTossingChaos_comp_of_stretchesAlongMulti [T2Space X] {m : ℕ} (hm : 2 ≤ m)
    {K : Fin m → Set X} {Φ₁ Φ₂ : X ≃ₜ X} {Q R : OrientedRect X}
    (h₁ : StretchesAlongMulti m K (⇑Φ₁) Q R) (h₂ : StretchesAlong (⇑Φ₂) R Q) :
    InducesCoinTossingChaos m (Φ₁.trans Φ₂) Q.carrier := by
  have hcoe : (⇑(Φ₁.trans Φ₂) : X → X) = ⇑Φ₂ ∘ ⇑Φ₁ := funext fun _ ↦ Homeomorph.trans_apply Φ₁ Φ₂ _
  exact inducesCoinTossingChaos_of_stretchesAlongMulti hm
    (by rw [hcoe]; exact stretchesAlongMulti_comp_stretchesAlong h₁ h₂)

end TopologicalSAP

/-! ### 4. Non-vacuity and sharpness witnesses (Hénon horseshoe and constant map) -/

private lemma last_le_eq {a u v : ℝ} (huv : u ≤ v) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc u v)) (hu : φ u ≤ a) (hv : a ≤ φ v) :
    ∃ t₀ ∈ Icc u v, φ t₀ = a ∧ ∀ t ∈ Icc t₀ v, a ≤ φ t := by
  let S : Set ℝ := {t ∈ Icc u v | φ t ≤ a}
  have hS : IsCompact S := isCompact_sep isCompact_Icc hφ isClosed_Iic
  have hm : sSup S ∈ S := hS.sSup_mem ⟨u, ⟨le_rfl, huv⟩, hu⟩
  have hgt : ∀ t ∈ Ioc (sSup S) v, a < φ t := fun t ht ↦ lt_of_not_ge fun hle ↦
    not_le_of_gt ht.1 (le_csSup hS.bddAbove ⟨⟨hm.1.1.trans ht.1.le, ht.2⟩, hle⟩)
  have heq : φ (sSup S) = a := le_antisymm hm.2 (by_contra fun hnot ↦ by
    obtain ⟨t', ht'⟩ := intermediate_value_Icc hm.1.2 (hφ.mono (Icc_subset_Icc_left hm.1.1))
      ⟨(lt_of_not_ge hnot).le, hv⟩
    have := le_antisymm (le_csSup hS.bddAbove ⟨⟨hm.1.1.trans ht'.1.1, ht'.1.2⟩, ht'.2.le⟩) ht'.1.1
    exact hnot (this ▸ ht'.2.ge))
  exact ⟨sSup S, hm.1, heq, fun t ht ↦
    (eq_or_lt_of_le ht.1).elim (· ▸ heq.ge) fun h ↦ (hgt t ⟨h, ht.2⟩).le⟩

private lemma crossing_up {a b u v : ℝ} (hab : a ≤ b) (huv : u ≤ v) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc u v)) (hu : φ u ≤ a) (hv : b ≤ φ v) : ∃ t₀ t₁ : ℝ,
      u ≤ t₀ ∧ t₀ ≤ t₁ ∧ t₁ ≤ v ∧ (∀ t ∈ Icc t₀ t₁, φ t ∈ Icc a b) ∧ φ t₀ = a ∧ φ t₁ = b := by
  obtain ⟨t₀, ht₀, hφ₀, hge_a⟩ := last_le_eq huv hφ hu (hab.trans hv)
  obtain ⟨s₁, hs₁, hs₁_eq, hs₁_ge⟩ := last_le_eq (a := -b) (φ := fun s ↦ -φ (-s))
    (neg_le_neg ht₀.2) (((hφ.mono (Icc_subset_Icc_left ht₀.1)).comp continuous_neg.continuousOn
      fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩).neg)
    (by rw [neg_neg]; linarith) (by rw [neg_neg, hφ₀]; linarith)
  refine ⟨t₀, -s₁, ht₀.1, by linarith [hs₁.2], by linarith [hs₁.1], fun t ht ↦
    ⟨hge_a t ⟨ht.1, ht.2.trans (by linarith [hs₁.1])⟩, ?_⟩, hφ₀, by linarith⟩
  have hm := hs₁_ge (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [neg_neg] at hm
  linarith

private lemma sub_crossing {a b u v : ℝ} (hab : a ≤ b) (huv : u ≤ v) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc u v)) (hc : (φ u ≤ a ∧ b ≤ φ v) ∨ (b ≤ φ u ∧ φ v ≤ a)) :
    ∃ t₀ t₁ : ℝ, u ≤ t₀ ∧ t₀ ≤ t₁ ∧ t₁ ≤ v ∧ (∀ t ∈ Icc t₀ t₁, φ t ∈ Icc a b) ∧
      ((φ t₀ = a ∧ φ t₁ = b) ∨ (φ t₀ = b ∧ φ t₁ = a)) := by
  rcases hc with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · obtain ⟨t₀, t₁, h1, h2, h3, h4, h5, h6⟩ := crossing_up hab huv hφ hu hv
    exact ⟨t₀, t₁, h1, h2, h3, h4, Or.inl ⟨h5, h6⟩⟩
  · obtain ⟨t₀, t₁, h1, h2, h3, hm, h0, h1'⟩ := crossing_up (φ := fun t ↦ -φ t)
      (neg_le_neg hab) huv (fun t ht ↦ (hφ t ht).neg) (neg_le_neg hu) (neg_le_neg hv)
    exact ⟨t₀, t₁, h1, h2, h3, fun t ht ↦ ⟨by linarith [(hm t ht).2], by linarith [(hm t ht).1]⟩,
      Or.inr ⟨by linarith, by linarith⟩⟩

/-- Concrete quadratic Hénon-type planar homeomorphism on $\mathbb{R}^2$. -/
@[expose] noncomputable def henonHorseshoeHomeo : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  ⟨⟨fun p ↦ (7 / 4 - 8 * (p.1 - 1 / 2) ^ 2 + (p.2 - 1 / 2) / 4, p.1),
    fun q ↦ (q.2, 1 / 2 + 4 * (q.1 - 7 / 4 + 8 * (q.2 - 1 / 2) ^ 2)),
    fun _ ↦ Prod.ext rfl (by dsimp; ring), fun _ ↦ Prod.ext (by dsimp; ring) rfl⟩,
    by fun_prop, by fun_prop⟩

/-- Evaluation formula for `Dynamics.henonHorseshoeHomeo`. -/
@[simp] theorem henonHorseshoeHomeo_apply (p : ℝ × ℝ) :
    henonHorseshoeHomeo p = (7 / 4 - 8 * (p.1 - 1 / 2) ^ 2 + (p.2 - 1 / 2) / 4, p.1) := rfl

/-- Evaluation formula for the inverse of `Dynamics.henonHorseshoeHomeo`. -/
@[simp] theorem henonHorseshoeHomeo_symm_apply (q : ℝ × ℝ) :
    henonHorseshoeHomeo.symm q = (q.2, 1 / 2 + 4 * (q.1 - 7 / 4 + 8 * (q.2 - 1 / 2) ^ 2)) := rfl

/-- Disjoint vertical strips $K_0 = [0, 3/8] \times [0, 1]$, $K_1 = [5/8, 1] \times [0, 1]$. -/
@[expose] noncomputable def henonHorseshoeStrip (i : Fin 2) : Set (ℝ × ℝ) :=
  if i.val = 0 then Icc (0 : ℝ) (3 / 8) ×ˢ Icc (0 : ℝ) 1 else Icc (5 / 8 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

/-- Formula for the zeroth Hénon horseshoe strip `henonHorseshoeStrip 0`. -/
@[simp] theorem henonHorseshoeStrip_zero : henonHorseshoeStrip 0 = Icc 0 (3 / 8) ×ˢ Icc 0 1 := rfl

/-- Formula for the first Hénon horseshoe strip `henonHorseshoeStrip 1`. -/
@[simp] theorem henonHorseshoeStrip_one : henonHorseshoeStrip 1 = Icc (5 / 8) 1 ×ˢ Icc 0 1 := rfl

private lemma henon_strip_sap {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hc : ∀ y₁ ∈ Icc (0 : ℝ) 1, ∀ y₂ ∈ Icc (0 : ℝ) 1,
      ((henonHorseshoeHomeo (a, y₁)).1 ≤ 0 ∧ 1 ≤ (henonHorseshoeHomeo (b, y₂)).1) ∨
        (1 ≤ (henonHorseshoeHomeo (a, y₁)).1 ∧ (henonHorseshoeHomeo (b, y₂)).1 ≤ 0)) :
    StretchesAlongOn (Icc a b ×ˢ Icc (0 : ℝ) 1) (⇑henonHorseshoeHomeo)
      OrientedRect.unitSquare OrientedRect.unitSquare := by
  refine stretchesAlongOn_of_left_to_right
    (by rw [OrientedRect.unitSquare_carrier]; exact prod_mono (Icc_subset_Icc ha hb) Subset.rfl)
    (isCompact_Icc.prod isCompact_Icc) henonHorseshoeHomeo.continuous.continuousOn
    fun γ hγc hγm hL hR ↦ ?_
  rw [OrientedRect.unitSquare_carrier] at hγm
  obtain ⟨u, v, hu0, huv, hv1, hγ_sub, hγu, hγv⟩ := crossing_up (φ := fun t ↦ (γ t).1) hab
    zero_le_one (continuous_fst.comp_continuousOn hγc)
    (by linarith [(OrientedRect.mem_unitSquare_leftSide.mp hL).1])
    (by linarith [(OrientedRect.mem_unitSquare_rightSide.mp hR).1])
  have hφc : ContinuousOn (fun t ↦ (henonHorseshoeHomeo (γ t)).1) (Icc u v) :=
    continuous_fst.comp_continuousOn (henonHorseshoeHomeo.continuous.comp_continuousOn
      (hγc.mono (Icc_subset_Icc hu0 hv1)))
  have hcross := hc _ (hγm u ⟨hu0, huv.trans hv1⟩).2 _ (hγm v ⟨hu0.trans huv, hv1⟩).2
  rw [← congrArg henonHorseshoeHomeo (Prod.ext hγu rfl : γ u = (a, (γ u).2)),
    ← congrArg henonHorseshoeHomeo (Prod.ext hγv rfl : γ v = (b, (γ v).2))] at hcross
  obtain ⟨t₀, t₁, htu, ht01, htv, hφm, hends⟩ := sub_crossing zero_le_one huv hφc hcross
  refine ⟨t₀, t₁, hu0.trans htu, ht01, htv.trans hv1, fun t ht ↦ ?_, ?_⟩
  · have h01 : t ∈ Icc (0 : ℝ) 1 := ⟨hu0.trans (htu.trans ht.1), (ht.2.trans htv).trans hv1⟩
    exact ⟨⟨hγ_sub t ⟨htu.trans ht.1, ht.2.trans htv⟩, (hγm t h01).2⟩,
      by rw [OrientedRect.unitSquare_carrier]; exact ⟨hφm t ht, (hγm t h01).1⟩⟩
  · have ht₀m := (hγm t₀ ⟨hu0.trans htu, (ht01.trans htv).trans hv1⟩).1
    have ht₁m := (hγm t₁ ⟨(hu0.trans htu).trans ht01, htv.trans hv1⟩).1
    exact hends.elim (fun h ↦ Or.inl ⟨OrientedRect.mem_unitSquare_leftSide.mpr ⟨h.1, ht₀m⟩,
        OrientedRect.mem_unitSquare_rightSide.mpr ⟨h.2, ht₁m⟩⟩)
      (fun h ↦ Or.inr ⟨OrientedRect.mem_unitSquare_rightSide.mpr ⟨h.1, ht₀m⟩,
        OrientedRect.mem_unitSquare_leftSide.mpr ⟨h.2, ht₁m⟩⟩)

/-- `Dynamics.henonHorseshoeHomeo` satisfies 2-branch stretching along the paths on $[0, 1]^2$. -/
theorem stretchesAlongMulti_henonHorseshoeHomeo :
    StretchesAlongMulti 2 henonHorseshoeStrip (⇑henonHorseshoeHomeo)
      OrientedRect.unitSquare OrientedRect.unitSquare := by
  refine ⟨fun i j hij ↦ disjoint_left.mpr fun p hpi hpj ↦ ?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> first | exact hij rfl |
      (simp only [henonHorseshoeStrip, ↓reduceIte, one_ne_zero, mem_prod, mem_Icc] at hpi hpj;
        linarith [hpi.1.1, hpi.1.2, hpj.1.1, hpj.1.2])
  · rw [henonHorseshoeStrip_zero]
    exact henon_strip_sap le_rfl (by norm_num) (by norm_num) fun y₁ hy₁ y₂ hy₂ ↦ Or.inl
      ⟨by simp only [henonHorseshoeHomeo_apply]; linarith [hy₁.1, hy₁.2],
        by simp only [henonHorseshoeHomeo_apply]; linarith [hy₂.1, hy₂.2]⟩
  · rw [henonHorseshoeStrip_one]
    exact henon_strip_sap (by norm_num) (by norm_num) le_rfl fun y₁ hy₁ y₂ hy₂ ↦ Or.inr
      ⟨by simp only [henonHorseshoeHomeo_apply]; linarith [hy₁.1, hy₁.2],
        by simp only [henonHorseshoeHomeo_apply]; linarith [hy₂.1, hy₂.2]⟩

/-- Non-vacuity witness: `Dynamics.henonHorseshoeHomeo` induces 2-symbol chaos in $[0, 1]^2$. -/
theorem inducesCoinTossingChaos_henonHorseshoeHomeo :
    InducesCoinTossingChaos 2 henonHorseshoeHomeo (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
  OrientedRect.unitSquare_carrier ▸ inducesCoinTossingChaos_of_stretchesAlongMulti (le_refl 2)
    stretchesAlongMulti_henonHorseshoeHomeo

/-- Sharpness witness: $(x, y) \mapsto (1/2, 1/2)$ does not stretch $[0, 1]^2$ across itself. -/
theorem not_stretchesAlong_const_unitSquare :
    ¬ StretchesAlong (fun _ : ℝ × ℝ ↦ ((1 / 2 : ℝ), (1 / 2 : ℝ)))
        OrientedRect.unitSquare OrientedRect.unitSquare := by
  intro h
  obtain ⟨_, _, _, _, _, _, hsides⟩ := h.2.2.2 (fun t ↦ (t, 0))
    (continuous_id.prodMk continuous_const).continuousOn
    (fun _ ht ↦ by rw [OrientedRect.unitSquare_carrier]; exact ⟨ht, le_rfl, zero_le_one⟩)
    (Or.inl ⟨OrientedRect.mem_unitSquare_leftSide.mpr ⟨rfl, le_rfl, zero_le_one⟩,
      OrientedRect.mem_unitSquare_rightSide.mpr ⟨rfl, le_rfl, zero_le_one⟩⟩)
  exact OrientedRect.unitSquare.ne_of_joinsSides hsides rfl

end Dynamics
