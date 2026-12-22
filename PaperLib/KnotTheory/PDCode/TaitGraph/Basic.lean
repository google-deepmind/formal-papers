/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.PDCode.TaitGraph.Weights

/-!
# Weighted Cycle Polynomials and Consolidated Tait-Graph Sums

This module defines the weighted Tait-graph cycle polynomials
(`KnotTheory.TaitGraph.Oriented.cbPoly`, `KnotTheory.TaitGraph.Oriented.cwPoly`), the ordered
$CWR_k$ pair (`KnotTheory.TaitGraph.Oriented.cwrPair`), and the unordered $WRP$ pair
(`KnotTheory.TaitGraph.Oriented.wrpSet`) for alternating oriented planar diagram codes
(`TauCeti.OrientedPDCode`). It proves isomorphism transport for weighted edge and simple-cycle
sums (`SimpleGraph.Iso.sum_edgeFinset`, `SimpleGraph.Iso.sum_cyclesOfLength`), specialization of
$CB_k$ and $CW_k$ at $(w, r) = (1, 1)$ to unoriented $k$-cycle counts for $k > 2$, equivalence of
polynomial vanishing with cycle-count vanishing, bipartite odd-cycle vanishing, and diagram
symmetry laws under `mirror`, `reverse`, `relabel`, and `rotateCrossing`, all under standard Lean
axioms.

## Main declarations

* `SimpleGraph.Iso.sum_edgeFinset`, `SimpleGraph.Iso.sum_cyclesOfLength`.
* `KnotTheory.TaitGraph.Oriented.cbPoly`, `KnotTheory.TaitGraph.Oriented.cwPoly`,
  `KnotTheory.TaitGraph.Oriented.cwrPair`, `KnotTheory.TaitGraph.Oriented.wrpSet`.
* `KnotTheory.TaitGraph.Oriented.cwrSqSubst_cbPoly_two`,
  `KnotTheory.TaitGraph.Oriented.cwrSqSubst_cwPoly_two`.
* `KnotTheory.TaitGraph.Oriented.eval_one_cbPoly_of_two_lt`,
  `KnotTheory.TaitGraph.Oriented.eval_one_cwPoly_of_two_lt`,
  `KnotTheory.TaitGraph.Oriented.cbPoly_eq_zero_iff_cycleCount_eq_zero`,
  `KnotTheory.TaitGraph.Oriented.cwPoly_eq_zero_iff_cycleCount_eq_zero`,
  `KnotTheory.TaitGraph.Oriented.cbPoly_eq_zero_of_isBipartite_of_odd`,
  `KnotTheory.TaitGraph.Oriented.cwPoly_eq_zero_of_isBipartite_of_odd`.
* `KnotTheory.TaitGraph.Oriented.cbPoly_mirror`, `KnotTheory.TaitGraph.Oriented.cwPoly_mirror`,
  `KnotTheory.TaitGraph.Oriented.cwrPair_mirror`, `KnotTheory.TaitGraph.Oriented.wrpSet_mirror`,
  `KnotTheory.TaitGraph.Oriented.cwrPair_reverse`,
  `KnotTheory.TaitGraph.Oriented.cwrPair_relabel`,
  `KnotTheory.TaitGraph.Oriented.cwrPair_rotateCrossing`.

## References

* Michal Jablonowski, *Squarefree Matrix Formulas for the CWR Invariant of Alternating Knots and
  Links*, arXiv:2608.06372 (2026) (source licensed under CC BY 4.0).
-/

public section

open TauCeti KnotTheory

private lemma isSimpleCycleEdgeSet_map_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) {s : Finset (Sym2 V₁)}
    (hs : G₁.IsSimpleCycleEdgeSet s) :
    G₂.IsSimpleCycleEdgeSet (s.map ⟨Sym2.map e, Sym2.map.injective e.injective⟩) := by
  obtain ⟨u, c, hc, hmem⟩ := hs
  refine ⟨e u, c.map e.toHom, hc.map e.injective, fun x ↦ ?_⟩
  rw [Finset.mem_map, Function.Embedding.coeFn_mk, SimpleGraph.Walk.edges_map, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, (hmem y).mp hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, (hmem y).mpr hy, rfl⟩

private lemma not_isDiag_of_mem_simpleCycle_edges {V : Type*} {G : SimpleGraph V}
    (γ : G.SimpleCycle) {e : Sym2 V} (he : e ∈ γ.edges) : ¬ e.IsDiag := by
  obtain ⟨u, c, _, hmem⟩ := (G.isSimpleCycleEdgeSet_iff γ.edges).mp γ.isSimpleCycleEdgeSet
  exact G.not_isDiag_of_mem_edgeSet (c.edges_subset_edgeSet ((hmem e).mp he))

namespace SimpleGraph.Iso

/-- Reindexing a weighted sum over `edgeFinset` along a graph isomorphism. -/
theorem sum_edgeFinset {V₁ V₂ R : Type*} [Fintype V₁] [Fintype V₂]
    [AddCommMonoid R] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (w₁ : Sym2 V₁ → R) (w₂ : Sym2 V₂ → R)
    (hw : ∀ ed, w₂ (Sym2.map e ed) = w₁ ed) :
    ∑ ed ∈ G₂.edgeFinset, w₂ ed = ∑ ed ∈ G₁.edgeFinset, w₁ ed := by
  refine Finset.sum_bij (fun ed _ ↦ Sym2.map e.symm ed) ?_ ?_ ?_ ?_
  · intro ed hed
    rw [SimpleGraph.mem_edgeFinset] at hed ⊢
    induction ed using Sym2.ind with | _ u v =>
    exact e.symm.map_rel_iff.mpr hed
  · intro _ _ _ _ h
    exact Sym2.map.injective e.symm.injective h
  · intro ed hed
    rw [SimpleGraph.mem_edgeFinset] at hed
    refine ⟨Sym2.map e ed, ?_, by simp [Sym2.map_map]⟩
    rw [SimpleGraph.mem_edgeFinset]
    induction ed using Sym2.ind with | _ u v =>
    exact e.map_rel_iff.mpr hed
  · intro ed _
    rw [← hw (Sym2.map e.symm ed), Sym2.map_map]
    simp

/-- Reindexing a sum of edge-weight products over `cyclesOfLength k` along a graph isomorphism. -/
theorem sum_cyclesOfLength {V₁ V₂ R : Type*} [Fintype V₁] [Fintype V₂]
    [CommRing R] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (k : ℕ)
    (w₁ : Sym2 V₁ → R) (w₂ : Sym2 V₂ → R) (hw : ∀ ed, w₂ (Sym2.map e ed) = w₁ ed) :
    ∑ γ ∈ G₂.cyclesOfLength k, ∏ ed ∈ γ.edges, w₂ ed =
      ∑ γ ∈ G₁.cyclesOfLength k, ∏ ed ∈ γ.edges, w₁ ed := by
  classical
  let f : Sym2 V₁ ↪ Sym2 V₂ := ⟨Sym2.map e, Sym2.map.injective e.injective⟩
  let g : Sym2 V₂ ↪ Sym2 V₁ := ⟨Sym2.map e.symm, Sym2.map.injective e.symm.injective⟩
  let mapCycle : G₁.SimpleCycle → G₂.SimpleCycle :=
    fun γ ↦ ⟨γ.edges.map f, isSimpleCycleEdgeSet_map_iso e γ.isSimpleCycleEdgeSet⟩
  let invCycle : G₂.SimpleCycle → G₁.SimpleCycle :=
    fun γ ↦ ⟨γ.edges.map g, isSimpleCycleEdgeSet_map_iso e.symm γ.isSimpleCycleEdgeSet⟩
  have hfg : ∀ γ : G₂.SimpleCycle, mapCycle (invCycle γ) = γ := fun γ ↦ by
    apply SimpleGraph.SimpleCycle.ext
    ext x
    simp only [mapCycle, invCycle, SimpleGraph.SimpleCycle.edges_mk, Finset.mem_map, f, g,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa [Sym2.map_map] using hz
    · intro hx; exact ⟨Sym2.map e.symm x, ⟨x, hx, rfl⟩, by simp [Sym2.map_map]⟩
  have hgf : ∀ γ : G₁.SimpleCycle, invCycle (mapCycle γ) = γ := fun γ ↦ by
    apply SimpleGraph.SimpleCycle.ext
    ext x
    simp only [mapCycle, invCycle, SimpleGraph.SimpleCycle.edges_mk, Finset.mem_map, f, g,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa [Sym2.map_map] using hz
    · intro hx; exact ⟨Sym2.map e x, ⟨x, hx, rfl⟩, by simp [Sym2.map_map]⟩
  refine Finset.sum_bij (fun γ _ ↦ invCycle γ) ?_ ?_ ?_ ?_
  · intro γ hγ
    rw [SimpleGraph.mem_cyclesOfLength] at hγ ⊢
    rw [SimpleGraph.SimpleCycle.length_mk, Finset.card_map,
      ← SimpleGraph.SimpleCycle.length_def, hγ]
  · intro γ₁ _ γ₂ _ heq
    simpa [hfg] using congrArg mapCycle heq
  · intro γ hγ
    rw [SimpleGraph.mem_cyclesOfLength] at hγ
    refine ⟨mapCycle γ, ?_, hgf γ⟩
    rw [SimpleGraph.mem_cyclesOfLength, SimpleGraph.SimpleCycle.length_mk, Finset.card_map,
      ← SimpleGraph.SimpleCycle.length_def, hγ]
  · intro γ _
    have hmap : mapCycle (invCycle γ) = γ := hfg γ
    conv_lhs => rw [← hmap]
    simp only [mapCycle, SimpleGraph.SimpleCycle.edges_mk, Finset.prod_map, f,
      Function.Embedding.coeFn_mk, hw]

end SimpleGraph.Iso

namespace KnotTheory.TaitGraph.Oriented

open TauCeti.OrientedPDCode

section CWRAndWRP

variable {n m : ℕ}

/-- The $k$-th black Tait-graph polynomial $CB_k(D; w, r) \in \mathbb{Z}[w, r]$. -/
noncomputable def cbPoly (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    MvPolynomial (Fin 2) ℤ :=
  if k < 2 then 0
  else if k = 2 then
    ∑ e ∈ (blackTaitGraph D.toPDCode hAlt).edgeFinset, blackEdgeWeight D hAlt e
  else
    ∑ γ ∈ (blackTaitGraph D.toPDCode hAlt).cyclesOfLength k,
      ∏ e ∈ γ.edges, blackEdgeWeight D hAlt e

/-- Definitional unfolding of `KnotTheory.TaitGraph.Oriented.cbPoly`. -/
theorem cbPoly_def (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    cbPoly D hAlt k =
      if k < 2 then 0
      else if k = 2 then
        ∑ e ∈ (blackTaitGraph D.toPDCode hAlt).edgeFinset, blackEdgeWeight D hAlt e
      else
        ∑ γ ∈ (blackTaitGraph D.toPDCode hAlt).cyclesOfLength k,
          ∏ e ∈ γ.edges, blackEdgeWeight D hAlt e := by rfl

/-- The $k$-th white Tait-graph polynomial $CW_k(D; w, r) \in \mathbb{Z}[w, r]$. -/
noncomputable def cwPoly (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    MvPolynomial (Fin 2) ℤ :=
  if k < 2 then 0
  else if k = 2 then
    ∑ e ∈ (whiteTaitGraph D.toPDCode hAlt).edgeFinset, whiteEdgeWeight D hAlt e
  else
    ∑ γ ∈ (whiteTaitGraph D.toPDCode hAlt).cyclesOfLength k,
      ∏ e ∈ γ.edges, whiteEdgeWeight D hAlt e

/-- Definitional unfolding of `KnotTheory.TaitGraph.Oriented.cwPoly`. -/
theorem cwPoly_def (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    cwPoly D hAlt k =
      if k < 2 then 0
      else if k = 2 then
        ∑ e ∈ (whiteTaitGraph D.toPDCode hAlt).edgeFinset, whiteEdgeWeight D hAlt e
      else
        ∑ γ ∈ (whiteTaitGraph D.toPDCode hAlt).cyclesOfLength k,
          ∏ e ∈ γ.edges, whiteEdgeWeight D hAlt e := by rfl

@[simp]
theorem cbPoly_of_lt_two (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) {k : ℕ}
    (hk : k < 2) : cbPoly D hAlt k = 0 := by
  rw [cbPoly_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h]

@[simp]
theorem cwPoly_of_lt_two (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) {k : ℕ}
    (hk : k < 2) : cwPoly D hAlt k = 0 := by
  rw [cwPoly_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h]

/-- At length `2`, `cbPoly` sums the consolidated black edge weights over `edgeFinset`. -/
theorem cbPoly_two (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    cbPoly D hAlt 2 =
      ∑ e ∈ (blackTaitGraph D.toPDCode hAlt).edgeFinset, blackEdgeWeight D hAlt e := by
  rw [cbPoly_def]; simp

/-- At length `2`, `cwPoly` sums the consolidated white edge weights over `edgeFinset`. -/
theorem cwPoly_two (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    cwPoly D hAlt 2 =
      ∑ e ∈ (whiteTaitGraph D.toPDCode hAlt).edgeFinset, whiteEdgeWeight D hAlt e := by
  rw [cwPoly_def]; simp

/-- For `2 < k`, `cbPoly` sums edge-weight products over simple $k$-cycles of `blackTaitGraph`. -/
theorem cbPoly_of_two_lt (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) {k : ℕ}
    (hk : 2 < k) :
    cbPoly D hAlt k =
      ∑ γ ∈ (blackTaitGraph D.toPDCode hAlt).cyclesOfLength k,
        ∏ e ∈ γ.edges, blackEdgeWeight D hAlt e := by
  rw [cbPoly_def]
  have h1 : ¬ k < 2 := by omega
  have h2 : k ≠ 2 := by omega
  simp [h1, h2]

/-- For `2 < k`, `cwPoly` sums edge-weight products over simple $k$-cycles of `whiteTaitGraph`. -/
theorem cwPoly_of_two_lt (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) {k : ℕ}
    (hk : 2 < k) :
    cwPoly D hAlt k =
      ∑ γ ∈ (whiteTaitGraph D.toPDCode hAlt).cyclesOfLength k,
        ∏ e ∈ γ.edges, whiteEdgeWeight D hAlt e := by
  rw [cwPoly_def]
  have h1 : ¬ k < 2 := by omega
  have h2 : k ≠ 2 := by omega
  simp [h1, h2]

/-- `cbPoly` vanishes whenever `k` exceeds the number of black faces. -/
theorem cbPoly_eq_zero_of_card_lt (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) {k : ℕ}
    (hk : Fintype.card (BlackFace D.toPDCode hAlt) < k) : cbPoly D hAlt k = 0 := by
  by_cases hk2 : k < 2
  · exact cbPoly_of_lt_two D hAlt hk2
  · by_cases hk' : k = 2
    · subst hk'
      rw [cbPoly_two, Finset.sum_eq_zero]
      intro e he
      exfalso
      induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      have hadj : (blackTaitGraph D.toPDCode hAlt).Adj u v := he
      have hle : 2 ≤ Fintype.card (BlackFace D.toPDCode hAlt) :=
        Fintype.one_lt_card_iff.mpr ⟨u, v, hadj.ne⟩
      omega
    · rw [cbPoly_of_two_lt D hAlt (by omega),
        SimpleGraph.cyclesOfLength_eq_empty_of_card_lt _ hk, Finset.sum_empty]

/-- `cwPoly` vanishes whenever `k` exceeds the number of white faces. -/
theorem cwPoly_eq_zero_of_card_lt (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) {k : ℕ}
    (hk : Fintype.card (WhiteFace D.toPDCode hAlt) < k) : cwPoly D hAlt k = 0 := by
  by_cases hk2 : k < 2
  · exact cwPoly_of_lt_two D hAlt hk2
  · by_cases hk' : k = 2
    · subst hk'
      rw [cwPoly_two, Finset.sum_eq_zero]
      intro e he
      exfalso
      induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      have hadj : (whiteTaitGraph D.toPDCode hAlt).Adj u v := he
      have hle : 2 ≤ Fintype.card (WhiteFace D.toPDCode hAlt) :=
        Fintype.one_lt_card_iff.mpr ⟨u, v, hadj.ne⟩
      omega
    · rw [cwPoly_of_two_lt D hAlt (by omega),
        SimpleGraph.cyclesOfLength_eq_empty_of_card_lt _ hk, Finset.sum_empty]

/-- On any crossing-free oriented diagram (`n = 0`), `cbPoly` vanishes for all `k`. -/
theorem cbPoly_of_zero (D : OrientedPDCode 0) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    cbPoly D hAlt k = 0 := by
  by_cases hk : k < 2
  · exact cbPoly_of_lt_two D hAlt hk
  · refine cbPoly_eq_zero_of_card_lt D hAlt ?_
    have : IsEmpty (BlackFace D.toPDCode hAlt) :=
      ⟨fun u ↦ by obtain ⟨h, _⟩ := D.toPDCode.face_surjective u.val; exact h.elim0⟩
    rw [Fintype.card_eq_zero]
    omega

/-- On any crossing-free oriented diagram (`n = 0`), `cwPoly` vanishes for all `k`. -/
theorem cwPoly_of_zero (D : OrientedPDCode 0) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    cwPoly D hAlt k = 0 := by
  by_cases hk : k < 2
  · exact cwPoly_of_lt_two D hAlt hk
  · refine cwPoly_eq_zero_of_card_lt D hAlt ?_
    have : IsEmpty (WhiteFace D.toPDCode hAlt) :=
      ⟨fun u ↦ by obtain ⟨h, _⟩ := D.toPDCode.face_surjective u.val; exact h.elim0⟩
    rw [Fintype.card_eq_zero]
    omega

/-- Applying `KnotTheory.cwrSqSubst` to `cbPoly` at length `2` sums squared black edge weights. -/
theorem cwrSqSubst_cbPoly_two (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    cwrSqSubst (cbPoly D hAlt 2) =
      ∑ e ∈ (blackTaitGraph D.toPDCode hAlt).edgeFinset, blackEdgeWeight D hAlt e ^ 2 := by
  rw [cbPoly_two, map_sum]
  exact Finset.sum_congr rfl fun e _ ↦ cwrSqSubst_blackEdgeWeight D hAlt e

/-- Applying `KnotTheory.cwrSqSubst` to `cwPoly` at length `2` sums squared white edge weights. -/
theorem cwrSqSubst_cwPoly_two (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    cwrSqSubst (cwPoly D hAlt 2) =
      ∑ e ∈ (whiteTaitGraph D.toPDCode hAlt).edgeFinset, whiteEdgeWeight D hAlt e ^ 2 := by
  rw [cwPoly_two, map_sum]
  exact Finset.sum_congr rfl fun e _ ↦ cwrSqSubst_whiteEdgeWeight D hAlt e

/-- For `2 < k`, specializing `cbPoly` at $(w, r) = (1, 1)$ recovers the unoriented $k$-cycle
count of `blackTaitGraph`. -/
theorem eval_one_cbPoly_of_two_lt (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    {k : ℕ} (hk : 2 < k) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (cbPoly D hAlt k) =
      ((blackTaitGraph D.toPDCode hAlt).cycleCount k : ℤ) := by
  rw [cbPoly_of_two_lt D hAlt hk, map_sum, SimpleGraph.cycleCount_def]
  have hterm : ∀ γ ∈ (blackTaitGraph D.toPDCode hAlt).cyclesOfLength k,
      MvPolynomial.eval (fun _ ↦ (1 : ℤ))
        (∏ e ∈ γ.edges, blackEdgeWeight D hAlt e) = 1 := by
    intro γ _
    rw [map_prod]
    exact Finset.prod_eq_one fun e he ↦
      eval_one_blackEdgeWeight D hAlt (not_isDiag_of_mem_simpleCycle_edges γ he)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- For `2 < k`, specializing `cwPoly` at $(w, r) = (1, 1)$ recovers the unoriented $k$-cycle
count of `whiteTaitGraph`. -/
theorem eval_one_cwPoly_of_two_lt (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    {k : ℕ} (hk : 2 < k) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (cwPoly D hAlt k) =
      ((whiteTaitGraph D.toPDCode hAlt).cycleCount k : ℤ) := by
  rw [cwPoly_of_two_lt D hAlt hk, map_sum, SimpleGraph.cycleCount_def]
  have hterm : ∀ γ ∈ (whiteTaitGraph D.toPDCode hAlt).cyclesOfLength k,
      MvPolynomial.eval (fun _ ↦ (1 : ℤ))
        (∏ e ∈ γ.edges, whiteEdgeWeight D hAlt e) = 1 := by
    intro γ _
    rw [map_prod]
    exact Finset.prod_eq_one fun e he ↦
      eval_one_whiteEdgeWeight D hAlt (not_isDiag_of_mem_simpleCycle_edges γ he)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- For `2 < k`, `cbPoly` vanishes if and only if `blackTaitGraph` has zero $k$-cycles. -/
theorem cbPoly_eq_zero_iff_cycleCount_eq_zero (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) {k : ℕ} (hk : 2 < k) :
    cbPoly D hAlt k = 0 ↔ (blackTaitGraph D.toPDCode hAlt).cycleCount k = 0 := by
  constructor
  · intro h
    have hev := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℤ))) h
    rw [eval_one_cbPoly_of_two_lt D hAlt hk, map_zero, Nat.cast_eq_zero] at hev
    exact hev
  · intro hc
    rw [SimpleGraph.cycleCount_def, Finset.card_eq_zero] at hc
    rw [cbPoly_of_two_lt D hAlt hk, hc, Finset.sum_empty]

/-- For `2 < k`, `cwPoly` vanishes if and only if `whiteTaitGraph` has zero $k$-cycles. -/
theorem cwPoly_eq_zero_iff_cycleCount_eq_zero (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) {k : ℕ} (hk : 2 < k) :
    cwPoly D hAlt k = 0 ↔ (whiteTaitGraph D.toPDCode hAlt).cycleCount k = 0 := by
  constructor
  · intro h
    have hev := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℤ))) h
    rw [eval_one_cwPoly_of_two_lt D hAlt hk, map_zero, Nat.cast_eq_zero] at hev
    exact hev
  · intro hc
    rw [SimpleGraph.cycleCount_def, Finset.card_eq_zero] at hc
    rw [cwPoly_of_two_lt D hAlt hk, hc, Finset.sum_empty]

/-- If `blackTaitGraph` is bipartite, `cbPoly` vanishes at every odd length `k`. -/
theorem cbPoly_eq_zero_of_isBipartite_of_odd (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating)
    (hBip : (blackTaitGraph D.toPDCode hAlt).IsBipartite) {k : ℕ} (hk : Odd k) :
    cbPoly D hAlt k = 0 := by
  by_cases hk2 : k < 2
  · exact cbPoly_of_lt_two D hAlt hk2
  · have hk3 : 2 < k := by
      rcases hk with ⟨m, rfl⟩
      omega
    exact (cbPoly_eq_zero_iff_cycleCount_eq_zero D hAlt hk3).mpr
      (SimpleGraph.cycleCount_eq_zero_of_isBipartite_of_odd hBip hk)

/-- If `whiteTaitGraph` is bipartite, `cwPoly` vanishes at every odd length `k`. -/
theorem cwPoly_eq_zero_of_isBipartite_of_odd (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating)
    (hBip : (whiteTaitGraph D.toPDCode hAlt).IsBipartite) {k : ℕ} (hk : Odd k) :
    cwPoly D hAlt k = 0 := by
  by_cases hk2 : k < 2
  · exact cwPoly_of_lt_two D hAlt hk2
  · have hk3 : 2 < k := by
      rcases hk with ⟨m, rfl⟩
      omega
    exact (cwPoly_eq_zero_iff_cycleCount_eq_zero D hAlt hk3).mpr
      (SimpleGraph.cycleCount_eq_zero_of_isBipartite_of_odd hBip hk)

/-- The $k$-th component $CWR_k(D; w, r) = (CB_k(D; w, r), CW_k(D; w, r))$. -/
noncomputable def cwrPair (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    MvPolynomial (Fin 2) ℤ × MvPolynomial (Fin 2) ℤ :=
  (cbPoly D hAlt k, cwPoly D hAlt k)

/-- Definitional unfolding of `KnotTheory.TaitGraph.Oriented.cwrPair`. -/
theorem cwrPair_def (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    cwrPair D hAlt k = (cbPoly D hAlt k, cwPoly D hAlt k) := by rfl

@[simp]
theorem cwrPair_fst (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    (cwrPair D hAlt k).1 = cbPoly D hAlt k := by rfl

@[simp]
theorem cwrPair_snd (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    (cwrPair D hAlt k).2 = cwPoly D hAlt k := by rfl

/-- On any crossing-free oriented diagram (`n = 0`), `cwrPair` is `(0, 0)` for all `k`. -/
theorem cwrPair_of_zero (D : OrientedPDCode 0) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    cwrPair D hAlt k = (0, 0) := by
  rw [cwrPair_def, cbPoly_of_zero D hAlt k, cwPoly_of_zero D hAlt k]

/-- The unordered $WRP$ pair $\{CB_2(w^2, r^2) + 2 \sum_{k \ge 3} CB_k(w, r), \,
CW_2(w^2, r^2) + 2 \sum_{k \ge 3} CW_k(w, r)\}$ of an alternating diagram. -/
noncomputable def wrpSet (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    Sym2 (MvPolynomial (Fin 2) ℤ) :=
  s(cwrSqSubst (cbPoly D hAlt 2) +
      2 * ∑ k ∈ Finset.Icc 3 D.toPDCode.faceCount, cbPoly D hAlt k,
    cwrSqSubst (cwPoly D hAlt 2) +
      2 * ∑ k ∈ Finset.Icc 3 D.toPDCode.faceCount, cwPoly D hAlt k)

/-- Definitional unfolding of `KnotTheory.TaitGraph.Oriented.wrpSet`. -/
theorem wrpSet_def (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    wrpSet D hAlt =
      s(cwrSqSubst (cbPoly D hAlt 2) +
          2 * ∑ k ∈ Finset.Icc 3 D.toPDCode.faceCount, cbPoly D hAlt k,
        cwrSqSubst (cwPoly D hAlt 2) +
          2 * ∑ k ∈ Finset.Icc 3 D.toPDCode.faceCount, cwPoly D hAlt k) := by
  rfl

private lemma card_blackFace_le_faceCount (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    Fintype.card (BlackFace D.toPDCode hAlt) ≤ D.toPDCode.faceCount := by
  rw [← PDCode.card_face_eq_faceCount]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

private lemma card_whiteFace_le_faceCount (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    Fintype.card (WhiteFace D.toPDCode hAlt) ≤ D.toPDCode.faceCount := by
  rw [← PDCode.card_face_eq_faceCount]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

/-- Extending the upper summation cutoff of `wrpSet` to any `N ≥ faceCount` leaves `wrpSet`
unchanged. -/
theorem wrpSet_eq_of_le (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) {N : ℕ}
    (hN : D.toPDCode.faceCount ≤ N) :
    wrpSet D hAlt =
      s(cwrSqSubst (cbPoly D hAlt 2) + 2 * ∑ k ∈ Finset.Icc 3 N, cbPoly D hAlt k,
        cwrSqSubst (cwPoly D hAlt 2) + 2 * ∑ k ∈ Finset.Icc 3 N, cwPoly D hAlt k) := by
  rw [wrpSet_def]
  have hsub : Finset.Icc 3 D.toPDCode.faceCount ⊆ Finset.Icc 3 N :=
    Finset.Icc_subset_Icc_right hN
  have hB :
      ∑ k ∈ Finset.Icc 3 D.toPDCode.faceCount, cbPoly D hAlt k =
        ∑ k ∈ Finset.Icc 3 N, cbPoly D hAlt k := by
    refine Finset.sum_subset hsub fun k hk hnot ↦ ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hk hnot
    exact cbPoly_eq_zero_of_card_lt D hAlt
      ((card_blackFace_le_faceCount D hAlt).trans_lt (by omega))
  have hW :
      ∑ k ∈ Finset.Icc 3 D.toPDCode.faceCount, cwPoly D hAlt k =
        ∑ k ∈ Finset.Icc 3 N, cwPoly D hAlt k := by
    refine Finset.sum_subset hsub fun k hk hnot ↦ ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hk hnot
    exact cwPoly_eq_zero_of_card_lt D hAlt
      ((card_whiteFace_le_faceCount D hAlt).trans_lt (by omega))
  rw [hB, hW]

@[simp]
theorem cbPoly_mirror (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    cbPoly D.mirror (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt) k =
      MvPolynomial.rename (Equiv.swap 0 1) (cwPoly D hAlt k) := by
  rw [cbPoly_def, cwPoly_def]
  split_ifs with h1 h2
  · simp
  · rw [map_sum]
    simpa using (mirrorWhiteTaitGraphIso D hAlt).sum_edgeFinset
      (fun ed ↦ MvPolynomial.rename (Equiv.swap 0 1) (whiteEdgeWeight D hAlt ed))
      (fun ed ↦ blackEdgeWeight D.mirror
        (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt) ed)
      (fun ed ↦ by rw [coe_mirrorWhiteTaitGraphIso]; exact mirror_blackEdgeWeight_map D hAlt ed)
  · rw [map_sum]
    simp_rw [map_prod]
    exact (mirrorWhiteTaitGraphIso D hAlt).sum_cyclesOfLength k
      (fun ed ↦ MvPolynomial.rename (Equiv.swap 0 1) (whiteEdgeWeight D hAlt ed))
      (fun ed ↦ blackEdgeWeight D.mirror
        (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt) ed)
      (fun ed ↦ by rw [coe_mirrorWhiteTaitGraphIso]; exact mirror_blackEdgeWeight_map D hAlt ed)

@[simp]
theorem cwPoly_mirror (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    cwPoly D.mirror (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt) k =
      MvPolynomial.rename (Equiv.swap 0 1) (cbPoly D hAlt k) := by
  rw [cwPoly_def, cbPoly_def]
  split_ifs with h1 h2
  · simp
  · rw [map_sum]
    simpa using (mirrorBlackTaitGraphIso D hAlt).sum_edgeFinset
      (fun ed ↦ MvPolynomial.rename (Equiv.swap 0 1) (blackEdgeWeight D hAlt ed))
      (fun ed ↦ whiteEdgeWeight D.mirror
        (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt) ed)
      (fun ed ↦ by rw [coe_mirrorBlackTaitGraphIso]; exact mirror_whiteEdgeWeight_map D hAlt ed)
  · rw [map_sum]
    simp_rw [map_prod]
    exact (mirrorBlackTaitGraphIso D hAlt).sum_cyclesOfLength k
      (fun ed ↦ MvPolynomial.rename (Equiv.swap 0 1) (blackEdgeWeight D hAlt ed))
      (fun ed ↦ whiteEdgeWeight D.mirror
        (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt) ed)
      (fun ed ↦ by rw [coe_mirrorBlackTaitGraphIso]; exact mirror_whiteEdgeWeight_map D hAlt ed)

@[simp]
theorem cwrPair_mirror (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    cwrPair D.mirror (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt) k =
      (MvPolynomial.rename (Equiv.swap 0 1) (cwPoly D hAlt k),
        MvPolynomial.rename (Equiv.swap 0 1) (cbPoly D hAlt k)) := by
  rw [cwrPair_def, cbPoly_mirror D hAlt k, cwPoly_mirror D hAlt k]

@[simp]
theorem wrpSet_mirror (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    wrpSet D.mirror (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt) =
      Sym2.map (MvPolynomial.rename (Equiv.swap 0 1)) (wrpSet D hAlt) := by
  rw [wrpSet_def, wrpSet_def]
  simp only [mirror_toPDCode, PDCode.faceCount_mirror, Sym2.map_mk]
  rw [Sym2.eq_swap]
  refine congrArg₂ (fun a b ↦ s(a, b)) ?_ ?_
  · rw [cwPoly_mirror D hAlt 2, map_add, map_mul, map_ofNat, map_sum, cwrSqSubst_rename_swap]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [cwPoly_mirror D hAlt k]
  · rw [cbPoly_mirror D hAlt 2, map_add, map_mul, map_ofNat, map_sum, cwrSqSubst_rename_swap]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [cbPoly_mirror D hAlt k]

@[simp]
theorem cbPoly_reverse (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    cbPoly D.reverse (by rw [D.reverse_toPDCode]; exact hAlt) k = cbPoly D hAlt k := by
  rw [cbPoly_def, cbPoly_def]
  split_ifs with h1 h2
  · rfl
  · exact (reverseBlackTaitGraphIso D hAlt).sum_edgeFinset _ _ fun ed ↦ by
      rw [coe_reverseBlackTaitGraphIso]; exact reverse_blackEdgeWeight_map D hAlt ed
  · exact (reverseBlackTaitGraphIso D hAlt).sum_cyclesOfLength k _ _ fun ed ↦ by
      rw [coe_reverseBlackTaitGraphIso]; exact reverse_blackEdgeWeight_map D hAlt ed

@[simp]
theorem cwPoly_reverse (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    cwPoly D.reverse (by rw [D.reverse_toPDCode]; exact hAlt) k = cwPoly D hAlt k := by
  rw [cwPoly_def, cwPoly_def]
  split_ifs with h1 h2
  · rfl
  · exact (reverseWhiteTaitGraphIso D hAlt).sum_edgeFinset _ _ fun ed ↦ by
      rw [coe_reverseWhiteTaitGraphIso]; exact reverse_whiteEdgeWeight_map D hAlt ed
  · exact (reverseWhiteTaitGraphIso D hAlt).sum_cyclesOfLength k _ _ fun ed ↦ by
      rw [coe_reverseWhiteTaitGraphIso]; exact reverse_whiteEdgeWeight_map D hAlt ed

@[simp]
theorem cwrPair_reverse (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    cwrPair D.reverse (by rw [D.reverse_toPDCode]; exact hAlt) k = cwrPair D hAlt k := by
  rw [cwrPair_def, cwrPair_def, cbPoly_reverse D hAlt k, cwPoly_reverse D hAlt k]

@[simp]
theorem wrpSet_reverse (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    wrpSet D.reverse (by rw [D.reverse_toPDCode]; exact hAlt) = wrpSet D hAlt := by
  rw [wrpSet_def, wrpSet_def]
  simp only [reverse_toPDCode]
  refine congrArg₂ (fun a b ↦ s(a, b)) ?_ ?_
  · rw [cbPoly_reverse D hAlt 2]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ cbPoly_reverse D hAlt k
  · rw [cwPoly_reverse D hAlt 2]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ cwPoly_reverse D hAlt k

@[simp]
theorem cbPoly_relabel (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (k : ℕ) :
    cbPoly (D.relabel half cross)
        (by rw [D.relabel_toPDCode, PDCode.isAlternating_relabel_iff]; exact hAlt) k =
      cbPoly D hAlt k := by
  rw [cbPoly_def, cbPoly_def]
  split_ifs with h1 h2
  · rfl
  · exact (relabelBlackTaitGraphIso D hAlt half cross).sum_edgeFinset _ _ fun ed ↦ by
      rw [coe_relabelBlackTaitGraphIso]; exact relabel_blackEdgeWeight_map D hAlt half cross ed
  · exact (relabelBlackTaitGraphIso D hAlt half cross).sum_cyclesOfLength k _ _ fun ed ↦ by
      rw [coe_relabelBlackTaitGraphIso]; exact relabel_blackEdgeWeight_map D hAlt half cross ed

@[simp]
theorem cwPoly_relabel (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (k : ℕ) :
    cwPoly (D.relabel half cross)
        (by rw [D.relabel_toPDCode, PDCode.isAlternating_relabel_iff]; exact hAlt) k =
      cwPoly D hAlt k := by
  rw [cwPoly_def, cwPoly_def]
  split_ifs with h1 h2
  · rfl
  · exact (relabelWhiteTaitGraphIso D hAlt half cross).sum_edgeFinset _ _ fun ed ↦ by
      rw [coe_relabelWhiteTaitGraphIso]; exact relabel_whiteEdgeWeight_map D hAlt half cross ed
  · exact (relabelWhiteTaitGraphIso D hAlt half cross).sum_cyclesOfLength k _ _ fun ed ↦ by
      rw [coe_relabelWhiteTaitGraphIso]; exact relabel_whiteEdgeWeight_map D hAlt half cross ed

@[simp]
theorem cwrPair_relabel (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (k : ℕ) :
    cwrPair (D.relabel half cross)
        (by rw [D.relabel_toPDCode, PDCode.isAlternating_relabel_iff]; exact hAlt) k =
      cwrPair D hAlt k := by
  rw [cwrPair_def, cwrPair_def, cbPoly_relabel D hAlt half cross k,
    cwPoly_relabel D hAlt half cross k]

@[simp]
theorem wrpSet_relabel (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    wrpSet (D.relabel half cross)
        (by rw [D.relabel_toPDCode, PDCode.isAlternating_relabel_iff]; exact hAlt) =
      wrpSet D hAlt := by
  rw [wrpSet_def, wrpSet_def]
  simp only [relabel_toPDCode, PDCode.faceCount_relabel]
  refine congrArg₂ (fun a b ↦ s(a, b)) ?_ ?_
  · rw [cbPoly_relabel D hAlt half cross 2]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ cbPoly_relabel D hAlt half cross k
  · rw [cwPoly_relabel D hAlt half cross 2]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ cwPoly_relabel D hAlt half cross k

@[simp]
theorem cbPoly_rotateCrossing (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (j : Fin n) (k : ℕ) :
    cbPoly (D.rotateCrossing j)
        (by rw [D.toPDCode_rotateCrossing, PDCode.isAlternating_rotateCrossing_iff]; exact hAlt)
        k =
      cbPoly D hAlt k := by
  rw [cbPoly_def, cbPoly_def]
  split_ifs with h1 h2
  · rfl
  · exact (rotateCrossingBlackTaitGraphIso D hAlt j).sum_edgeFinset _ _ fun ed ↦ by
      rw [coe_rotateCrossingBlackTaitGraphIso]
      exact rotateCrossing_blackEdgeWeight_map D hAlt j ed
  · exact (rotateCrossingBlackTaitGraphIso D hAlt j).sum_cyclesOfLength k _ _ fun ed ↦ by
      rw [coe_rotateCrossingBlackTaitGraphIso]
      exact rotateCrossing_blackEdgeWeight_map D hAlt j ed

@[simp]
theorem cwPoly_rotateCrossing (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (j : Fin n) (k : ℕ) :
    cwPoly (D.rotateCrossing j)
        (by rw [D.toPDCode_rotateCrossing, PDCode.isAlternating_rotateCrossing_iff]; exact hAlt)
        k =
      cwPoly D hAlt k := by
  rw [cwPoly_def, cwPoly_def]
  split_ifs with h1 h2
  · rfl
  · exact (rotateCrossingWhiteTaitGraphIso D hAlt j).sum_edgeFinset _ _ fun ed ↦ by
      rw [coe_rotateCrossingWhiteTaitGraphIso]
      exact rotateCrossing_whiteEdgeWeight_map D hAlt j ed
  · exact (rotateCrossingWhiteTaitGraphIso D hAlt j).sum_cyclesOfLength k _ _ fun ed ↦ by
      rw [coe_rotateCrossingWhiteTaitGraphIso]
      exact rotateCrossing_whiteEdgeWeight_map D hAlt j ed

@[simp]
theorem cwrPair_rotateCrossing (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (j : Fin n) (k : ℕ) :
    cwrPair (D.rotateCrossing j)
        (by rw [D.toPDCode_rotateCrossing, PDCode.isAlternating_rotateCrossing_iff]; exact hAlt)
        k =
      cwrPair D hAlt k := by
  rw [cwrPair_def, cwrPair_def, cbPoly_rotateCrossing D hAlt j k,
    cwPoly_rotateCrossing D hAlt j k]

@[simp]
theorem wrpSet_rotateCrossing (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (j : Fin n) :
    wrpSet (D.rotateCrossing j)
        (by rw [D.toPDCode_rotateCrossing, PDCode.isAlternating_rotateCrossing_iff]; exact hAlt) =
      wrpSet D hAlt := by
  rw [wrpSet_def, wrpSet_def]
  have hfc : (D.rotateCrossing j).toPDCode.faceCount = D.toPDCode.faceCount := by
    rw [D.toPDCode_rotateCrossing, ← PDCode.card_face_eq_faceCount,
      ← PDCode.card_face_eq_faceCount]
    exact Fintype.card_congr (D.toPDCode.rotateCrossingFaceEquiv j).symm
  rw [hfc]
  refine congrArg₂ (fun a b ↦ s(a, b)) ?_ ?_
  · rw [cbPoly_rotateCrossing D hAlt j 2]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ cbPoly_rotateCrossing D hAlt j k
  · rw [cwPoly_rotateCrossing D hAlt j 2]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ cwPoly_rotateCrossing D hAlt j k

end CWRAndWRP

end KnotTheory.TaitGraph.Oriented

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
namespace TauCeti.OrientedPDCode

section CompatShims

variable {n m : ℕ}

/-- Compatibility alias for `KnotTheory.TaitGraph.Oriented.cbPoly`. -/
noncomputable abbrev cbPoly (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (k : ℕ) :=
  KnotTheory.TaitGraph.Oriented.cbPoly D hAlt k

theorem cbPoly_def (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    D.cbPoly hAlt k =
      if k < 2 then 0
      else if k = 2 then
        ∑ e ∈ (D.toPDCode.blackTaitGraph hAlt).edgeFinset, D.blackEdgeWeight hAlt e
      else
        ∑ γ ∈ (D.toPDCode.blackTaitGraph hAlt).cyclesOfLength k,
          ∏ e ∈ γ.edges, D.blackEdgeWeight hAlt e :=
  KnotTheory.TaitGraph.Oriented.cbPoly_def D hAlt k

/-- Compatibility alias for `KnotTheory.TaitGraph.Oriented.cwPoly`. -/
noncomputable abbrev cwPoly (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (k : ℕ) :=
  KnotTheory.TaitGraph.Oriented.cwPoly D hAlt k

theorem cwPoly_def (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    D.cwPoly hAlt k =
      if k < 2 then 0
      else if k = 2 then
        ∑ e ∈ (D.toPDCode.whiteTaitGraph hAlt).edgeFinset, D.whiteEdgeWeight hAlt e
      else
        ∑ γ ∈ (D.toPDCode.whiteTaitGraph hAlt).cyclesOfLength k,
          ∏ e ∈ γ.edges, D.whiteEdgeWeight hAlt e :=
  KnotTheory.TaitGraph.Oriented.cwPoly_def D hAlt k

theorem cbPoly_of_lt_two (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) {k : ℕ}
    (hk : k < 2) : D.cbPoly hAlt k = 0 :=
  KnotTheory.TaitGraph.Oriented.cbPoly_of_lt_two D hAlt (k := k) hk

theorem cwPoly_of_lt_two (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) {k : ℕ}
    (hk : k < 2) : D.cwPoly hAlt k = 0 :=
  KnotTheory.TaitGraph.Oriented.cwPoly_of_lt_two D hAlt (k := k) hk

theorem cbPoly_two (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    D.cbPoly hAlt 2 =
      ∑ e ∈ (D.toPDCode.blackTaitGraph hAlt).edgeFinset, D.blackEdgeWeight hAlt e :=
  KnotTheory.TaitGraph.Oriented.cbPoly_two D hAlt

theorem cwPoly_two (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    D.cwPoly hAlt 2 =
      ∑ e ∈ (D.toPDCode.whiteTaitGraph hAlt).edgeFinset, D.whiteEdgeWeight hAlt e :=
  KnotTheory.TaitGraph.Oriented.cwPoly_two D hAlt

theorem cbPoly_of_two_lt (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) {k : ℕ}
    (hk : 2 < k) :
    D.cbPoly hAlt k =
      ∑ γ ∈ (D.toPDCode.blackTaitGraph hAlt).cyclesOfLength k,
        ∏ e ∈ γ.edges, D.blackEdgeWeight hAlt e :=
  KnotTheory.TaitGraph.Oriented.cbPoly_of_two_lt D hAlt (k := k) hk

theorem cwPoly_of_two_lt (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) {k : ℕ}
    (hk : 2 < k) :
    D.cwPoly hAlt k =
      ∑ γ ∈ (D.toPDCode.whiteTaitGraph hAlt).cyclesOfLength k,
        ∏ e ∈ γ.edges, D.whiteEdgeWeight hAlt e :=
  KnotTheory.TaitGraph.Oriented.cwPoly_of_two_lt D hAlt (k := k) hk

theorem cbPoly_eq_zero_of_card_lt (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) {k : ℕ}
    (hk : Fintype.card (D.toPDCode.BlackFace hAlt) < k) : D.cbPoly hAlt k = 0 :=
  KnotTheory.TaitGraph.Oriented.cbPoly_eq_zero_of_card_lt D hAlt (k := k) hk

theorem cwPoly_eq_zero_of_card_lt (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) {k : ℕ}
    (hk : Fintype.card (D.toPDCode.WhiteFace hAlt) < k) : D.cwPoly hAlt k = 0 :=
  KnotTheory.TaitGraph.Oriented.cwPoly_eq_zero_of_card_lt D hAlt (k := k) hk

theorem cbPoly_of_zero (D : OrientedPDCode 0) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    D.cbPoly hAlt k = 0 :=
  KnotTheory.TaitGraph.Oriented.cbPoly_of_zero D hAlt k

theorem cwPoly_of_zero (D : OrientedPDCode 0) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    D.cwPoly hAlt k = 0 :=
  KnotTheory.TaitGraph.Oriented.cwPoly_of_zero D hAlt k

theorem cwrSqSubst_cbPoly_two (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    cwrSqSubst (D.cbPoly hAlt 2) =
      ∑ e ∈ (D.toPDCode.blackTaitGraph hAlt).edgeFinset, D.blackEdgeWeight hAlt e ^ 2 :=
  KnotTheory.TaitGraph.Oriented.cwrSqSubst_cbPoly_two D hAlt

theorem cwrSqSubst_cwPoly_two (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    cwrSqSubst (D.cwPoly hAlt 2) =
      ∑ e ∈ (D.toPDCode.whiteTaitGraph hAlt).edgeFinset, D.whiteEdgeWeight hAlt e ^ 2 :=
  KnotTheory.TaitGraph.Oriented.cwrSqSubst_cwPoly_two D hAlt

theorem eval_one_cbPoly_of_two_lt (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    {k : ℕ} (hk : 2 < k) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (D.cbPoly hAlt k) =
      ((D.toPDCode.blackTaitGraph hAlt).cycleCount k : ℤ) :=
  KnotTheory.TaitGraph.Oriented.eval_one_cbPoly_of_two_lt D hAlt (k := k) hk

theorem eval_one_cwPoly_of_two_lt (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    {k : ℕ} (hk : 2 < k) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (D.cwPoly hAlt k) =
      ((D.toPDCode.whiteTaitGraph hAlt).cycleCount k : ℤ) :=
  KnotTheory.TaitGraph.Oriented.eval_one_cwPoly_of_two_lt D hAlt (k := k) hk

theorem cbPoly_eq_zero_iff_cycleCount_eq_zero (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) {k : ℕ} (hk : 2 < k) :
    D.cbPoly hAlt k = 0 ↔ (D.toPDCode.blackTaitGraph hAlt).cycleCount k = 0 :=
  KnotTheory.TaitGraph.Oriented.cbPoly_eq_zero_iff_cycleCount_eq_zero D hAlt (k := k) hk

theorem cwPoly_eq_zero_iff_cycleCount_eq_zero (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) {k : ℕ} (hk : 2 < k) :
    D.cwPoly hAlt k = 0 ↔ (D.toPDCode.whiteTaitGraph hAlt).cycleCount k = 0 :=
  KnotTheory.TaitGraph.Oriented.cwPoly_eq_zero_iff_cycleCount_eq_zero D hAlt (k := k) hk

theorem cbPoly_eq_zero_of_isBipartite_of_odd (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating)
    (hBip : (D.toPDCode.blackTaitGraph hAlt).IsBipartite) {k : ℕ} (hk : Odd k) :
    D.cbPoly hAlt k = 0 :=
  KnotTheory.TaitGraph.Oriented.cbPoly_eq_zero_of_isBipartite_of_odd D hAlt hBip (k := k) hk

theorem cwPoly_eq_zero_of_isBipartite_of_odd (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating)
    (hBip : (D.toPDCode.whiteTaitGraph hAlt).IsBipartite) {k : ℕ} (hk : Odd k) :
    D.cwPoly hAlt k = 0 :=
  KnotTheory.TaitGraph.Oriented.cwPoly_eq_zero_of_isBipartite_of_odd D hAlt hBip (k := k) hk

/-- Compatibility alias for `KnotTheory.TaitGraph.Oriented.cwrPair`. -/
noncomputable abbrev cwrPair (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (k : ℕ) :=
  KnotTheory.TaitGraph.Oriented.cwrPair D hAlt k

theorem cwrPair_def (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    D.cwrPair hAlt k = (D.cbPoly hAlt k, D.cwPoly hAlt k) :=
  KnotTheory.TaitGraph.Oriented.cwrPair_def D hAlt k

theorem cwrPair_fst (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    (D.cwrPair hAlt k).1 = D.cbPoly hAlt k :=
  KnotTheory.TaitGraph.Oriented.cwrPair_fst D hAlt k

theorem cwrPair_snd (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    (D.cwrPair hAlt k).2 = D.cwPoly hAlt k :=
  KnotTheory.TaitGraph.Oriented.cwrPair_snd D hAlt k

theorem cwrPair_of_zero (D : OrientedPDCode 0) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    D.cwrPair hAlt k = (0, 0) :=
  KnotTheory.TaitGraph.Oriented.cwrPair_of_zero D hAlt k

/-- Compatibility alias for `KnotTheory.TaitGraph.Oriented.wrpSet`. -/
noncomputable abbrev wrpSet (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :=
  KnotTheory.TaitGraph.Oriented.wrpSet D hAlt

theorem wrpSet_def (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    D.wrpSet hAlt =
      s(cwrSqSubst (D.cbPoly hAlt 2) +
          2 * ∑ k ∈ Finset.Icc 3 D.toPDCode.faceCount, D.cbPoly hAlt k,
        cwrSqSubst (D.cwPoly hAlt 2) +
          2 * ∑ k ∈ Finset.Icc 3 D.toPDCode.faceCount, D.cwPoly hAlt k) :=
  KnotTheory.TaitGraph.Oriented.wrpSet_def D hAlt

theorem wrpSet_eq_of_le (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) {N : ℕ}
    (hN : D.toPDCode.faceCount ≤ N) :
    D.wrpSet hAlt =
      s(cwrSqSubst (D.cbPoly hAlt 2) + 2 * ∑ k ∈ Finset.Icc 3 N, D.cbPoly hAlt k,
        cwrSqSubst (D.cwPoly hAlt 2) + 2 * ∑ k ∈ Finset.Icc 3 N, D.cwPoly hAlt k) :=
  KnotTheory.TaitGraph.Oriented.wrpSet_eq_of_le D hAlt (N := N) hN

theorem cbPoly_mirror (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    D.mirror.cbPoly (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt) k =
      MvPolynomial.rename (Equiv.swap 0 1) (D.cwPoly hAlt k) :=
  KnotTheory.TaitGraph.Oriented.cbPoly_mirror D hAlt k

theorem cwPoly_mirror (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    D.mirror.cwPoly (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt) k =
      MvPolynomial.rename (Equiv.swap 0 1) (D.cbPoly hAlt k) :=
  KnotTheory.TaitGraph.Oriented.cwPoly_mirror D hAlt k

theorem cwrPair_mirror (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    D.mirror.cwrPair (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt) k =
      (MvPolynomial.rename (Equiv.swap 0 1) (D.cwPoly hAlt k),
        MvPolynomial.rename (Equiv.swap 0 1) (D.cbPoly hAlt k)) :=
  KnotTheory.TaitGraph.Oriented.cwrPair_mirror D hAlt k

theorem wrpSet_mirror (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    D.mirror.wrpSet (by rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hAlt) =
      Sym2.map (MvPolynomial.rename (Equiv.swap 0 1)) (D.wrpSet hAlt) :=
  KnotTheory.TaitGraph.Oriented.wrpSet_mirror D hAlt

theorem cbPoly_reverse (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    D.reverse.cbPoly (by rw [D.reverse_toPDCode]; exact hAlt) k = D.cbPoly hAlt k :=
  KnotTheory.TaitGraph.Oriented.cbPoly_reverse D hAlt k

theorem cwPoly_reverse (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    D.reverse.cwPoly (by rw [D.reverse_toPDCode]; exact hAlt) k = D.cwPoly hAlt k :=
  KnotTheory.TaitGraph.Oriented.cwPoly_reverse D hAlt k

theorem cwrPair_reverse (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    D.reverse.cwrPair (by rw [D.reverse_toPDCode]; exact hAlt) k = D.cwrPair hAlt k :=
  KnotTheory.TaitGraph.Oriented.cwrPair_reverse D hAlt k

theorem wrpSet_reverse (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    D.reverse.wrpSet (by rw [D.reverse_toPDCode]; exact hAlt) = D.wrpSet hAlt :=
  KnotTheory.TaitGraph.Oriented.wrpSet_reverse D hAlt

theorem cbPoly_relabel (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (k : ℕ) :
    (D.relabel half cross).cbPoly
        (by rw [D.relabel_toPDCode, PDCode.isAlternating_relabel_iff]; exact hAlt) k =
      D.cbPoly hAlt k :=
  KnotTheory.TaitGraph.Oriented.cbPoly_relabel D hAlt half cross k

theorem cwPoly_relabel (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (k : ℕ) :
    (D.relabel half cross).cwPoly
        (by rw [D.relabel_toPDCode, PDCode.isAlternating_relabel_iff]; exact hAlt) k =
      D.cwPoly hAlt k :=
  KnotTheory.TaitGraph.Oriented.cwPoly_relabel D hAlt half cross k

theorem cwrPair_relabel (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (k : ℕ) :
    (D.relabel half cross).cwrPair
        (by rw [D.relabel_toPDCode, PDCode.isAlternating_relabel_iff]; exact hAlt) k =
      D.cwrPair hAlt k :=
  KnotTheory.TaitGraph.Oriented.cwrPair_relabel D hAlt half cross k

theorem wrpSet_relabel (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    (D.relabel half cross).wrpSet
        (by rw [D.relabel_toPDCode, PDCode.isAlternating_relabel_iff]; exact hAlt) =
      D.wrpSet hAlt :=
  KnotTheory.TaitGraph.Oriented.wrpSet_relabel D hAlt half cross

theorem cbPoly_rotateCrossing (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (j : Fin n) (k : ℕ) :
    (D.rotateCrossing j).cbPoly
        (by rw [D.toPDCode_rotateCrossing, PDCode.isAlternating_rotateCrossing_iff]; exact hAlt)
        k =
      D.cbPoly hAlt k :=
  KnotTheory.TaitGraph.Oriented.cbPoly_rotateCrossing D hAlt j k

theorem cwPoly_rotateCrossing (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (j : Fin n) (k : ℕ) :
    (D.rotateCrossing j).cwPoly
        (by rw [D.toPDCode_rotateCrossing, PDCode.isAlternating_rotateCrossing_iff]; exact hAlt)
        k =
      D.cwPoly hAlt k :=
  KnotTheory.TaitGraph.Oriented.cwPoly_rotateCrossing D hAlt j k

theorem cwrPair_rotateCrossing (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (j : Fin n) (k : ℕ) :
    (D.rotateCrossing j).cwrPair
        (by rw [D.toPDCode_rotateCrossing, PDCode.isAlternating_rotateCrossing_iff]; exact hAlt)
        k =
      D.cwrPair hAlt k :=
  KnotTheory.TaitGraph.Oriented.cwrPair_rotateCrossing D hAlt j k

theorem wrpSet_rotateCrossing (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (j : Fin n) :
    (D.rotateCrossing j).wrpSet
        (by rw [D.toPDCode_rotateCrossing, PDCode.isAlternating_rotateCrossing_iff]; exact hAlt) =
      D.wrpSet hAlt :=
  KnotTheory.TaitGraph.Oriented.wrpSet_rotateCrossing D hAlt j

end CompatShims

end TauCeti.OrientedPDCode
