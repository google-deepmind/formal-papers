module

public import PaperLib.Combinatorics.RibbonGraph.RotationMap.Surgeries
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy

import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Triangle-Free Combinatorial Maps, Euler Bounds, Degeneracy, Witnesses, and Discharging

This module develops the combinatorial genus theory of triangle-free (`SimpleGraph.CliqueFree 3`)
and bipartite finite simple graphs via rotation systems (`SimpleGraph.IsGraphRotation`,
`SimpleGraph.graphGenus`):

1. **Triangle-free face-degree and Euler edge bounds**: minimum degree `≥ 2` and triangle-freeness
   force every face of a rotation system to have degree at least `4`
   (`SimpleGraph.four_le_rotationFaceDegree_of_cliqueFree`). Strong induction on vertex count yields
   the sharp triangle-free Euler edge bound `|E| + 4 ≤ 2|V| + 4g` for `|V| ≥ 3`
   (`SimpleGraph.card_edgeFinset_add_four_le_of_graphGenus_of_cliqueFree`), together with its
   repaired integer form under `3 ≤ |V| ∨ 1 ≤ g`
   (`SimpleGraph.card_edgeFinset_le_int_of_graphGenus_of_cliqueFree`), bipartite specialization, and
   unconditional global bound `|E| ≤ 2|V| + 4g`.
2. **Minimum-degree, degeneracy, and coloring bounds**: for triangle-free finite graphs of genus
   at most `g`, non-adjacent neighborhoods of adjacent vertices force `(minDegree - 2)^2 ≤ 4g` when
   `4 ≤ minDegree`, giving the sharp general bound `max 3 (2 + Nat.sqrt (4 * g))` for minimum
   degree, subgraph degeneracy, degeneracy, and colorability, and specializing cleanly to
   `minDegree ≤ 3`, `degeneracy ≤ 3`, `Colorable 4` at `g = 0` and `minDegree ≤ 4`,
   `degeneracy ≤ 4`, `Colorable 5` for `g ≤ 2`.
3. **Concrete genus witnesses and sharpness counterexamples**: exact genus computations for edgeless
   graphs (`graphGenus_bot`), all cycle graphs (`graphGenus_cycleGraph`), $K_{3,3}$
   (`graphGenus_completeBipartiteGraph_fin_three`), and $K_{4,4}$
   (`graphGenus_completeBipartiteGraph_fin_four`), together with `K_{4,4}` minimum-degree and
   degeneracy sharpness (`4`) and counterexamples on `K_2` and `K_3` showing the necessity of both
   `3 ≤ |V| ∨ 1 ≤ g` and `CliqueFree 3`.
4. **Corner discharging on genus-`≤ 1` and planar triangle-free maps**: general discharging
   existence lemmas for `rotationGenus ≤ 1` and `rotationGenus = 0`, vertex-to-vertex transfer
   specializations, the uniform face-excess corner rule (`SimpleGraph.uniformCornerTransfer`), and
   its structural consequences (`deg(v) ≤ 3` or a `4`-vertex surrounded exclusively by `4`-faces on
   genus `≤ 1`; `deg(v) ≤ 3` when planar or when every face has degree `≥ 5`).

## Main declarations

* `SimpleGraph.four_le_rotationFaceDegree_of_cliqueFree`,
  `SimpleGraph.card_edgeFinset_add_four_le_of_graphGenus_of_cliqueFree`,
  `SimpleGraph.card_edgeFinset_le_of_graphGenus_of_cliqueFree`,
  `SimpleGraph.card_edgeFinset_le_int_of_graphGenus_of_cliqueFree`,
  `SimpleGraph.card_edgeFinset_add_four_le_of_isBipartite_of_graphGenus`,
  `SimpleGraph.card_edgeFinset_le_two_mul_card_add_four_mul_graphGenus_of_cliqueFree`.
* `SimpleGraph.sq_minDegree_sub_two_le_four_mul_graphGenus_of_cliqueFree`,
  `SimpleGraph.minDegree_le_of_graphGenus_le_of_cliqueFree`,
  `SimpleGraph.isSubgraphDegenerate_of_graphGenus_le_of_cliqueFree`,
  `SimpleGraph.isDegenerate_of_graphGenus_le_of_cliqueFree`,
  `SimpleGraph.degeneracy_le_of_graphGenus_le_of_cliqueFree`,
  `SimpleGraph.colorable_of_graphGenus_le_of_cliqueFree`,
  `SimpleGraph.minDegree_le_three_of_graphGenus_eq_zero_of_cliqueFree`,
  `SimpleGraph.isSubgraphDegenerate_three_of_graphGenus_eq_zero_of_cliqueFree`,
  `SimpleGraph.isDegenerate_three_of_graphGenus_eq_zero_of_cliqueFree`,
  `SimpleGraph.degeneracy_le_three_of_graphGenus_eq_zero_of_cliqueFree`,
  `SimpleGraph.colorable_four_of_graphGenus_eq_zero_of_cliqueFree`,
  `SimpleGraph.minDegree_le_four_of_graphGenus_le_two_of_cliqueFree`,
  `SimpleGraph.isSubgraphDegenerate_four_of_graphGenus_le_two_of_cliqueFree`,
  `SimpleGraph.isDegenerate_four_of_graphGenus_le_two_of_cliqueFree`,
  `SimpleGraph.degeneracy_le_four_of_graphGenus_le_two_of_cliqueFree`,
  `SimpleGraph.colorable_five_of_graphGenus_le_two_of_cliqueFree`.
* `SimpleGraph.graphGenus_bot`, `SimpleGraph.graphGenus_cycleGraph`,
  `SimpleGraph.graphGenus_completeBipartiteGraph_fin_three`,
  `SimpleGraph.graphGenus_completeBipartiteGraph_fin_four`,
  `SimpleGraph.minDegree_completeBipartiteGraph_fin_four`,
  `SimpleGraph.degeneracy_completeBipartiteGraph_fin_four`,
  `SimpleGraph.not_int_euler_bound_top_fin_two`,
  `SimpleGraph.not_cliqueFree_euler_bound_top_fin_three`.
* `SimpleGraph.exists_dischargedVertexCharge_le_zero_of_forall_faceCharge_nonneg`,
  `SimpleGraph.exists_dischargedVertexCharge_lt_zero_of_forall_faceCharge_nonneg`,
  `SimpleGraph.exists_vertexTransfer_charge_le_zero_of_cliqueFree`,
  `SimpleGraph.exists_vertexTransfer_charge_lt_zero_of_cliqueFree`,
  `SimpleGraph.uniformCornerTransfer`, `SimpleGraph.uniformCornerTransfer_def`,
  `SimpleGraph.uniformCornerTransfer_nonneg_of_four_le`,
  `SimpleGraph.uniformCornerTransfer_nonneg_of_cliqueFree`,
  `SimpleGraph.uniformCornerTransfer_pos_iff`, `SimpleGraph.uniformCornerTransfer_eq_zero_iff`,
  `SimpleGraph.dischargedFaceCharge_uniformCornerTransfer`,
  `SimpleGraph.exists_degree_add_cornerTransfer_le_four_of_rotationGenus_le_one`,
  `SimpleGraph.exists_degree_le_three_or_four_all_fourFaces_of_rotationGenus_le_one`,
  `SimpleGraph.exists_degree_le_three_of_rotationGenus_le_one_of_five_le_faceDegree`,
  `SimpleGraph.exists_degree_add_cornerTransfer_lt_four_of_rotationGenus_eq_zero`,
  `SimpleGraph.exists_degree_le_three_of_rotationGenus_eq_zero_of_cliqueFree`.

## References

* Alexander Clow, Sean Kim, Ladislav Stacho, *A Note on Large Degenerate Induced Subgraphs in
  Sparse Graphs*, arXiv:2511.13693 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Equiv Equiv.Perm MulAction TauCeti

namespace SimpleGraph

/-! ### 1. Triangle-Free Face Degrees and Euler Edge Bounds -/

section TriangleFreeEuler

private def sym2MapEmb {α β : Type*} (f : α ↪ β) : Sym2 α ↪ Sym2 β :=
  ⟨Sym2.map f, Sym2.map.injective f.injective⟩

private lemma card_edgeFinset_le_induce_compl_add_degree {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    H.edgeFinset.card ≤
      (by classical exact (H.induce {x : V | x ≠ v}).edgeFinset.card) + H.degree v := by
  classical
  let s_in : Finset (Sym2 V) := H.edgeFinset.filter (fun e ↦ v ∈ e)
  let s_out : Finset (Sym2 V) := H.edgeFinset.filter (fun e ↦ v ∉ e)
  have hsplit : H.edgeFinset.card = s_in.card + s_out.card :=
    (Finset.card_filter_add_card_filter_not (s := H.edgeFinset) (fun e ↦ v ∈ e)).symm
  have hin_le : s_in.card ≤ H.degree v := by
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn (fun e ↦ if h : v ∈ e then Sym2.Mem.other h else v)
      (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
    · have hmem := Finset.mem_filter.mp he
      simp only [hmem.2, ↓reduceDIte]
      have hedge : s(v, Sym2.Mem.other hmem.2) ∈ H.edgeSet := by
        rw [Sym2.other_spec hmem.2]; exact mem_edgeFinset.mp hmem.1
      exact (mem_neighborFinset H v _).mpr hedge
    · have h1 := (Finset.mem_filter.mp he₁).2; have h2 := (Finset.mem_filter.mp he₂).2
      simp only [h1, h2, ↓reduceDIte] at heq
      rw [← Sym2.other_spec h1, ← Sym2.other_spec h2, heq]
  have hout_le : s_out.card ≤ (H.induce {x : V | x ≠ v}).edgeFinset.card := by
    let emb : {x : V // x ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hsub : s_out ⊆ (H.induce {x : V | x ≠ v}).edgeFinset.map (sym2MapEmb emb) := by
      intro e he; have hmem := Finset.mem_filter.mp he
      induction e using Sym2.ind with | _ a b =>
      have hav : a ≠ v := fun h ↦ hmem.2 (by rw [h]; exact Sym2.mem_mk_left _ _)
      have hbv : b ≠ v := fun h ↦ hmem.2 (by rw [h]; exact Sym2.mem_mk_right _ _)
      have hadj : H.Adj a b := mem_edgeFinset.mp hmem.1
      exact Finset.mem_map.mpr ⟨s(⟨a, hav⟩, ⟨b, hbv⟩), mem_edgeFinset.mpr hadj, rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_map _).le
  omega

private lemma card_dart_eq_two_mul_card_edgeFinset {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] [Fintype H.Dart] :
    Fintype.card H.Dart = 2 * H.edgeFinset.card := by
  classical
  have h1 : Fintype.card H.Dart = ∑ v : V, H.degree v := by
    let e : H.Dart ≃ Σ v : V, H.neighborSet v :=
      ⟨fun d ↦ ⟨d.fst, ⟨d.snd, d.adj⟩⟩, fun p ↦ ⟨(p.1, p.2.val), p.2.property⟩,
        fun _ ↦ Dart.ext _ _ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
    rw [Fintype.card_congr e, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← card_neighborFinset_eq_degree, ← Set.toFinset_card]; congr 1
  rw [h1, sum_degrees_eq_twice_card_edges]

private lemma orbitCount_isGraphRotation_of_one_le_degree {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hdeg : ∀ v : V, 1 ≤ H.degree v)
    {ρ : Perm H.Dart} (hρ : H.IsGraphRotation ρ) :
    orbitCount ρ = Fintype.card V := by
  classical
  let f : Quotient (SameCycle.setoid ρ) → V :=
    Quotient.lift (fun d : H.Dart ↦ d.fst) fun d₁ d₂ hsc ↦ (hρ d₁ d₂).mp hsc
  have hbij : Function.Bijective f := ⟨fun q₁ q₂ hq ↦ by
      induction q₁ using Quotient.inductionOn with | _ d₁ =>
      induction q₂ using Quotient.inductionOn with | _ d₂ =>
      exact Quotient.sound ((hρ d₁ d₂).mpr hq),
    fun u ↦ by
      obtain ⟨w, hw⟩ := Finset.card_pos.mp
        (by rw [card_neighborFinset_eq_degree]; exact hdeg u : 0 < (H.neighborFinset u).card)
      exact ⟨Quotient.mk (SameCycle.setoid ρ) ⟨(u, w), (mem_neighborFinset H u w).mp hw⟩, rfl⟩⟩
  rw [orbitCount_def, Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card]

private lemma not_isClique_three_of_adj {V : Type*} {H : SimpleGraph V}
    (hcf : H.CliqueFree 3) {a b c : V} (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a) :
    False := by
  classical
  have hne_ab : a ≠ b := hab.ne
  have hne_bc : b ≠ c := hbc.ne
  have hne_ca : c ≠ a := hca.ne
  have hcliq : H.IsNClique 3 ({a, b, c} : Finset V) := by
    rw [isNClique_iff]
    refine ⟨?_, ?_⟩
    · rw [Finset.coe_insert, Finset.coe_pair, isClique_insert, isClique_pair]
      refine ⟨fun _ ↦ hbc, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
      exact ⟨fun _ ↦ hab, fun _ ↦ hca.symm⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne_bc]
      · simp [hne_ab, hne_ca.symm]
  exact hcf {a, b, c} hcliq

/-- In a rotation system on a triangle-free finite graph with minimum degree at least `2`, every
face has degree at least `4`. -/
theorem four_le_rotationFaceDegree_of_cliqueFree {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {ρ : Perm H.Dart}
    (hρ : IsGraphRotation H ρ) (hmin : ∀ v : V, 2 ≤ H.degree v) (hcf : H.CliqueFree 3)
    (f : RotationFace H ρ) : 4 ≤ rotationFaceDegree H ρ f := by
  have h3 := three_le_rotationFaceDegree hρ hmin f
  by_contra! hlt
  have hdeg : rotationFaceDegree H ρ f = 3 := by omega
  obtain ⟨d, rfl⟩ := rotationFaceOf_surjective H ρ f
  obtain ⟨_, _, _, _, hadj1, hadj2, hadj3, _⟩ := threeFace_spec hρ hdeg
  exact not_isClique_three_of_adj hcf hadj1 hadj2 hadj3

private lemma card_edgeFinset_add_four_le_of_two_le_degree_of_cliqueFree {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hcf : H.CliqueFree 3) (hV : 1 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 2 ≤ H.degree v) :
    H.edgeFinset.card + 4 ≤ 2 * Fintype.card V + 4 * H.graphGenus := by
  classical
  obtain ⟨ρ, hρ, hgen⟩ := exists_isGraphRotation_rotationGenus_eq_graphGenus H
  have hedge : involutionEdgeCount (dartSymmPerm H) = H.edgeFinset.card := by
    have h := two_mul_involutionEdgeCount_of_isPerfectMatching (isPerfectMatching_dartSymmPerm H)
    rw [card_dart_eq_two_mul_card_edgeFinset] at h; omega
  have hvert : orbitCount ρ = Fintype.card V :=
    orbitCount_isGraphRotation_of_one_le_degree (fun v ↦ by have := hdeg v; omega) hρ
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp
    (by rw [card_neighborFinset_eq_degree]; have := hdeg v₀; omega :
      0 < (H.neighborFinset v₀).card)
  have hcomp_pos :
      1 ≤ Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, dartSymmPerm H}) H.Dart) :=
    Nat.pos_of_ne_zero (Nat.card_ne_zero.mpr
      ⟨⟨Quotient.mk'' ⟨(v₀, w₀), (mem_neighborFinset H v₀ w₀).mp hw₀⟩⟩, inferInstance⟩)
  have h4F : 4 * Fintype.card (RotationFace H ρ) ≤ 2 * H.edgeFinset.card := by
    have hsum := sum_rotationFaceDegree_eq_two_mul_card_edges H ρ
    have h4 : ∑ _ : RotationFace H ρ, (4 : ℕ) ≤
        ∑ f : RotationFace H ρ, rotationFaceDegree H ρ f :=
      Finset.sum_le_sum fun f _ ↦ four_le_rotationFaceDegree_of_cliqueFree hρ hdeg hcf f
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h4; omega
  have hface_orb : orbitCount (dartSymmPerm H * ρ) = Fintype.card (RotationFace H ρ) := by
    rw [← orbitCount_rotationFacePerm H ρ, orbitCount_def, ← Nat.card_eq_fintype_card]; rfl
  have htwo := two_mul_rotationGenus H ρ
  rw [hgen, dartEulerChar_def, hvert, hedge, hface_orb] at htwo
  omega

private lemma card_edgeFinset_add_four_le_of_graphGenus_of_cliqueFree_aux :
    ∀ n : ℕ, 3 ≤ n → ∀ (V : Type*) [Fintype V] (H : SimpleGraph V)
      [DecidableRel H.Adj], H.CliqueFree 3 → Fintype.card V = n →
      H.edgeFinset.card + 4 ≤ 2 * Fintype.card V + 4 * H.graphGenus := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn V _ H _ hcf hcard
    classical
    by_cases h3 : n = 3
    · have hne_top : H ≠ ⊤ := by
        intro htop
        subst htop
        have hcliq : (⊤ : SimpleGraph V).IsNClique 3 (Finset.univ : Finset V) := by
          rw [isNClique_iff]; exact ⟨IsClique.top _, by rw [Finset.card_univ, hcard, h3]⟩
        exact hcf Finset.univ hcliq
      obtain ⟨a, b, hab, hnot⟩ := ne_top_iff_exists_not_adj.mp hne_top
      have hsub : H.edgeFinset ⊂ (⊤ : SimpleGraph V).edgeFinset := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨edgeFinset_mono le_top, fun heq ↦ hnot ?_⟩
        have hmem : s(a, b) ∈ (⊤ : SimpleGraph V).edgeFinset := mem_edgeFinset.mpr hab
        rw [← heq] at hmem; exact mem_edgeFinset.mp hmem
      have hlt : H.edgeFinset.card < (⊤ : SimpleGraph V).edgeFinset.card :=
        Finset.card_lt_card hsub
      rw [card_edgeFinset_top_eq_card_choose_two, hcard, h3] at hlt
      have hchoose : Nat.choose 3 2 = 3 := by decide
      omega
    · by_cases hdeg : ∀ v : V, 2 ≤ H.degree v
      · exact card_edgeFinset_add_four_le_of_two_le_degree_of_cliqueFree hcf (by omega) hdeg
      · push Not at hdeg; obtain ⟨v, hv⟩ := hdeg
        let V' := {x : V // x ≠ v}; let H' : SimpleGraph V' := H.induce {x : V | x ≠ v}
        have hcard' : Fintype.card V' = n - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
        have hcf' : H'.CliqueFree 3 := (H.cliqueFree_induce_iff _ 3).mpr hcf.cliqueFreeOn
        have hih := ih (n - 1) (by omega) (by omega) V' H' hcf' hcard'
        have hgen : H'.graphGenus ≤ H.graphGenus := graphGenus_induce_le H {x : V | x ≠ v}
        have hedge : H.edgeFinset.card ≤ H'.edgeFinset.card + H.degree v :=
          card_edgeFinset_le_induce_compl_add_degree H v
        omega

/-- **Triangle-free combinatorial Euler edge bound (cleared subtraction)**: every finite
triangle-free simple graph `H` on at least `3` vertices satisfies
`|E(H)| + 4 ≤ 2|V| + 4 * graphGenus H`. -/
theorem card_edgeFinset_add_four_le_of_graphGenus_of_cliqueFree {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcf : H.CliqueFree 3)
    (hV : 3 ≤ Fintype.card V) :
    H.edgeFinset.card + 4 ≤ 2 * Fintype.card V + 4 * H.graphGenus :=
  card_edgeFinset_add_four_le_of_graphGenus_of_cliqueFree_aux (Fintype.card V) hV V H hcf rfl

/-- **Triangle-free combinatorial Euler edge bound**: every finite triangle-free simple graph `H` on
at least `3` vertices satisfies `|E(H)| ≤ 2|V| - 4 + 4 * graphGenus H`. -/
theorem card_edgeFinset_le_of_graphGenus_of_cliqueFree {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcf : H.CliqueFree 3)
    (hV : 3 ≤ Fintype.card V) :
    H.edgeFinset.card ≤ 2 * Fintype.card V - 4 + 4 * H.graphGenus := by
  have h := card_edgeFinset_add_four_le_of_graphGenus_of_cliqueFree H hcf hV; omega

/-- **Repaired integer triangle-free Euler edge bound**: for every finite triangle-free simple
graph `H` with `H.graphGenus ≤ g` and `(3 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g`, one has
`(H.edgeFinset.card : ℤ) ≤ 2 * (Fintype.card V : ℤ) + 4 * (g : ℤ) - 4`. -/
theorem card_edgeFinset_le_int_of_graphGenus_of_cliqueFree {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcf : H.CliqueFree 3) {g : ℕ}
    (hVg : (3 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g) (hg : H.graphGenus ≤ g) :
    (H.edgeFinset.card : ℤ) ≤ 2 * (Fintype.card V : ℤ) + 4 * (g : ℤ) - 4 := by
  classical
  rcases hVg with hV | hg1
  · have hV' : 3 ≤ Fintype.card V := by exact_mod_cast hV
    have h := card_edgeFinset_add_four_le_of_graphGenus_of_cliqueFree H hcf hV'
    omega
  · by_cases hV3 : 3 ≤ Fintype.card V
    · have h := card_edgeFinset_add_four_le_of_graphGenus_of_cliqueFree H hcf hV3
      omega
    · have hle : H.edgeFinset.card ≤ (⊤ : SimpleGraph V).edgeFinset.card :=
        Finset.card_le_card (edgeFinset_mono le_top)
      rw [card_edgeFinset_top_eq_card_choose_two] at hle
      rcases (by omega : Fintype.card V = 0 ∨ Fintype.card V = 1 ∨ Fintype.card V = 2) with
          h | h | h <;> rw [h] at hle ⊢
      · change H.edgeFinset.card ≤ 0 at hle; omega
      · change H.edgeFinset.card ≤ 0 at hle; omega
      · change H.edgeFinset.card ≤ 1 at hle; omega

/-- **Bipartite combinatorial Euler edge bound**: every finite bipartite simple graph `H` on at
least `3` vertices satisfies `|E(H)| + 4 ≤ 2|V| + 4 * graphGenus H`. -/
theorem card_edgeFinset_add_four_le_of_isBipartite_of_graphGenus {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hbip : H.IsBipartite)
    (hV : 3 ≤ Fintype.card V) :
    H.edgeFinset.card + 4 ≤ 2 * Fintype.card V + 4 * H.graphGenus :=
  card_edgeFinset_add_four_le_of_graphGenus_of_cliqueFree H (hbip.cliqueFree (by decide)) hV

/-- **Global triangle-free Euler edge bound (all vertex counts)**: every finite triangle-free
simple graph `H` satisfies `|E(H)| ≤ 2|V| + 4 * graphGenus H`. -/
theorem card_edgeFinset_le_two_mul_card_add_four_mul_graphGenus_of_cliqueFree {V : Type*}
    [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (hcf : H.CliqueFree 3) :
    H.edgeFinset.card ≤ 2 * Fintype.card V + 4 * H.graphGenus := by
  classical
  by_cases hV : 3 ≤ Fintype.card V
  · have h := card_edgeFinset_add_four_le_of_graphGenus_of_cliqueFree H hcf hV; omega
  · have hle : H.edgeFinset.card ≤ (⊤ : SimpleGraph V).edgeFinset.card :=
      Finset.card_le_card (edgeFinset_mono le_top)
    rw [card_edgeFinset_top_eq_card_choose_two] at hle
    rcases (by omega : Fintype.card V = 0 ∨ Fintype.card V = 1 ∨ Fintype.card V = 2) with
        h | h | h <;> rw [h] at hle ⊢
    · change H.edgeFinset.card ≤ 0 at hle; omega
    · change H.edgeFinset.card ≤ 0 at hle; omega
    · change H.edgeFinset.card ≤ 1 at hle; omega

end TriangleFreeEuler

/-! ### 2. Minimum-Degree, Degeneracy, and Colorability Bounds -/

section DegeneracyBounds

/-- In a finite triangle-free simple graph with minimum degree at least `4`, the minimum degree
satisfies `(H.minDegree - 2) ^ 2 ≤ 4 * H.graphGenus`. -/
theorem sq_minDegree_sub_two_le_four_mul_graphGenus_of_cliqueFree {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcf : H.CliqueFree 3)
    (hmin : 4 ≤ H.minDegree) :
    (H.minDegree - 2) ^ 2 ≤ 4 * H.graphGenus := by
  classical
  have hne : Nonempty V := by
    by_contra hempty
    have hempty' : IsEmpty V := not_nonempty_iff.mp hempty
    let _ : Subsingleton V := hempty'.subsingleton
    have hm0 : H.minDegree = 0 := minDegree_of_subsingleton H
    omega
  obtain ⟨u⟩ := hne
  have hdu : 4 ≤ H.degree u := hmin.trans (H.minDegree_le_degree u)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp
    (by rw [card_neighborFinset_eq_degree]; omega : 0 < (H.neighborFinset u).card)
  have hadj : H.Adj u v := (mem_neighborFinset H u v).mp hv
  have hdisj : Disjoint (H.neighborFinset u) (H.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hwu hwv
    exact not_isClique_three_of_adj hcf hadj ((mem_neighborFinset H v w).mp hwv)
      ((mem_neighborFinset H u w).mp hwu).symm
  have hcard_ge : 2 * H.minDegree ≤ Fintype.card V := by
    have hsum : (H.neighborFinset u).card + (H.neighborFinset v).card ≤ Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hsum
    have h1 := H.minDegree_le_degree u
    have h2 := H.minDegree_le_degree v
    omega
  have heuler := card_edgeFinset_add_four_le_of_graphGenus_of_cliqueFree H hcf (by omega)
  have hsum_deg : H.minDegree * Fintype.card V ≤ 2 * H.edgeFinset.card := by
    calc H.minDegree * Fintype.card V
        = ∑ _ : V, H.minDegree := by simp [mul_comm]
      _ ≤ ∑ w : V, H.degree w := Finset.sum_le_sum fun w _ ↦ H.minDegree_le_degree w
      _ = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
  have h1 : (H.minDegree - 4 : ℤ) * (2 * (H.minDegree : ℤ)) ≤
      (H.minDegree - 4 : ℤ) * (Fintype.card V : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_ge) (by omega)
  have h2 : (H.minDegree - 4 : ℤ) * (Fintype.card V : ℤ) + 8 ≤ 8 * (H.graphGenus : ℤ) := by
    have hsumZ : (H.minDegree : ℤ) * Fintype.card V ≤ 2 * H.edgeFinset.card := by
      exact_mod_cast hsum_deg
    have heulZ : (H.edgeFinset.card : ℤ) + 4 ≤ 2 * Fintype.card V + 4 * H.graphGenus := by
      exact_mod_cast heuler
    nlinarith
  have hsqZ : ((H.minDegree : ℤ) - 2) ^ 2 ≤ 4 * (H.graphGenus : ℤ) := by linarith
  have hcast : ((H.minDegree - 2 : ℕ) : ℤ) = (H.minDegree : ℤ) - 2 := by omega
  rw [← Int.ofNat_le, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, hcast]
  exact hsqZ

/-- Unified sharp minimum-degree bound for finite triangle-free simple graphs of genus at most `g`:
`H.minDegree ≤ max 3 (2 + Nat.sqrt (4 * g))`. -/
theorem minDegree_le_of_graphGenus_le_of_cliqueFree {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcf : H.CliqueFree 3) {g : ℕ}
    (hg : H.graphGenus ≤ g) :
    H.minDegree ≤ max 3 (2 + Nat.sqrt (4 * g)) := by
  by_cases h4 : 4 ≤ H.minDegree
  · have hsq := sq_minDegree_sub_two_le_four_mul_graphGenus_of_cliqueFree H hcf h4
    have hle : (H.minDegree - 2) * (H.minDegree - 2) ≤ 4 * g := by
      calc (H.minDegree - 2) * (H.minDegree - 2)
          = (H.minDegree - 2) ^ 2 := (sq _).symm
        _ ≤ 4 * H.graphGenus := hsq
        _ ≤ 4 * g := by omega
    have hsqrt : H.minDegree - 2 ≤ Nat.sqrt (4 * g) := Nat.le_sqrt.mpr hle
    exact le_max_of_le_right (by omega)
  · exact le_max_of_le_left (by omega)

/-- Every finite triangle-free graph of orientable genus at most `g` is
`max 3 (2 + Nat.sqrt (4 * g))`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_of_graphGenus_le_of_cliqueFree {V : Type*} [Finite V]
    (H : SimpleGraph V) (hcf : H.CliqueFree 3) {g : ℕ} (hg : H.graphGenus ≤ g) :
    H.IsSubgraphDegenerate (max 3 (2 + Nat.sqrt (4 * g))) := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  rw [isSubgraphDegenerate_iff_forall_induce_minDegree]
  intro S _
  have hcfS : (H.induce (S : Set V)).CliqueFree 3 :=
    (H.cliqueFree_induce_iff _ 3).mpr hcf.cliqueFreeOn
  have hgenS : (H.induce (S : Set V)).graphGenus ≤ g :=
    (graphGenus_induce_le H (S : Set V)).trans hg
  exact minDegree_le_of_graphGenus_le_of_cliqueFree (H.induce (S : Set V)) hcfS hgenS

/-- Every finite triangle-free graph of orientable genus at most `g` is
`max 3 (2 + Nat.sqrt (4 * g))`-degenerate. -/
theorem isDegenerate_of_graphGenus_le_of_cliqueFree {V : Type*} [Finite V]
    (H : SimpleGraph V) (hcf : H.CliqueFree 3) {g : ℕ} (hg : H.graphGenus ≤ g) :
    H.IsDegenerate (max 3 (2 + Nat.sqrt (4 * g))) :=
  (isSubgraphDegenerate_of_graphGenus_le_of_cliqueFree H hcf hg).isDegenerate

/-- Every finite triangle-free graph of orientable genus at most `g` has degeneracy at most
`max 3 (2 + Nat.sqrt (4 * g))`. -/
theorem degeneracy_le_of_graphGenus_le_of_cliqueFree {V : Type*} [Finite V]
    (H : SimpleGraph V) (hcf : H.CliqueFree 3) {g : ℕ} (hg : H.graphGenus ≤ g) :
    H.degeneracy ≤ max 3 (2 + Nat.sqrt (4 * g)) :=
  (isSubgraphDegenerate_of_graphGenus_le_of_cliqueFree H hcf hg).degeneracy_le

/-- Every finite triangle-free graph of orientable genus at most `g` is
`(max 3 (2 + Nat.sqrt (4 * g)) + 1)`-colorable. -/
theorem colorable_of_graphGenus_le_of_cliqueFree {V : Type*} [Finite V]
    (H : SimpleGraph V) (hcf : H.CliqueFree 3) {g : ℕ} (hg : H.graphGenus ≤ g) :
    H.Colorable (max 3 (2 + Nat.sqrt (4 * g)) + 1) :=
  (isSubgraphDegenerate_of_graphGenus_le_of_cliqueFree H hcf hg).colorable_of_finite

/-- Every finite planar (`graphGenus = 0`) triangle-free graph has minimum degree at most `3`. -/
theorem minDegree_le_three_of_graphGenus_eq_zero_of_cliqueFree {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcf : H.CliqueFree 3) (hg : H.graphGenus = 0) :
    H.minDegree ≤ 3 := by
  simpa using minDegree_le_of_graphGenus_le_of_cliqueFree H hcf (le_of_eq hg)

/-- Every finite planar (`graphGenus = 0`) triangle-free graph is `3`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_three_of_graphGenus_eq_zero_of_cliqueFree {V : Type*} [Finite V]
    (H : SimpleGraph V) (hcf : H.CliqueFree 3) (hg : H.graphGenus = 0) :
    H.IsSubgraphDegenerate 3 := by
  simpa using isSubgraphDegenerate_of_graphGenus_le_of_cliqueFree H hcf (le_of_eq hg)

/-- Every finite planar (`graphGenus = 0`) triangle-free graph is `3`-degenerate. -/
theorem isDegenerate_three_of_graphGenus_eq_zero_of_cliqueFree {V : Type*} [Finite V]
    (H : SimpleGraph V) (hcf : H.CliqueFree 3) (hg : H.graphGenus = 0) :
    H.IsDegenerate 3 :=
  (isSubgraphDegenerate_three_of_graphGenus_eq_zero_of_cliqueFree H hcf hg).isDegenerate

/-- Every finite planar (`graphGenus = 0`) triangle-free graph has degeneracy at most `3`. -/
theorem degeneracy_le_three_of_graphGenus_eq_zero_of_cliqueFree {V : Type*} [Finite V]
    (H : SimpleGraph V) (hcf : H.CliqueFree 3) (hg : H.graphGenus = 0) :
    H.degeneracy ≤ 3 :=
  (isSubgraphDegenerate_three_of_graphGenus_eq_zero_of_cliqueFree H hcf hg).degeneracy_le

/-- Every finite planar (`graphGenus = 0`) triangle-free graph is `4`-colorable. -/
theorem colorable_four_of_graphGenus_eq_zero_of_cliqueFree {V : Type*} [Finite V]
    (H : SimpleGraph V) (hcf : H.CliqueFree 3) (hg : H.graphGenus = 0) :
    H.Colorable 4 :=
  (isSubgraphDegenerate_three_of_graphGenus_eq_zero_of_cliqueFree H hcf hg).colorable_of_finite

/-- Every finite triangle-free graph of orientable genus at most `2` has minimum degree at most
`4`. -/
theorem minDegree_le_four_of_graphGenus_le_two_of_cliqueFree {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcf : H.CliqueFree 3) (hg : H.graphGenus ≤ 2) :
    H.minDegree ≤ 4 := by
  have h := minDegree_le_of_graphGenus_le_of_cliqueFree H hcf hg
  have hval : Nat.sqrt (4 * 2) = 2 := by
    rw [show 4 * 2 = 8 from rfl]
    exact le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by norm_num)))
      (Nat.le_sqrt.mpr (by norm_num))
  rw [hval] at h; omega

/-- Every finite triangle-free graph of orientable genus at most `2` is `4`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_four_of_graphGenus_le_two_of_cliqueFree {V : Type*} [Finite V]
    (H : SimpleGraph V) (hcf : H.CliqueFree 3) (hg : H.graphGenus ≤ 2) :
    H.IsSubgraphDegenerate 4 := by
  have h := isSubgraphDegenerate_of_graphGenus_le_of_cliqueFree H hcf hg
  have hval : Nat.sqrt (4 * 2) = 2 := by
    rw [show 4 * 2 = 8 from rfl]
    exact le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by norm_num)))
      (Nat.le_sqrt.mpr (by norm_num))
  rw [hval] at h; exact h.mono (by omega)

/-- Every finite triangle-free graph of orientable genus at most `2` is `4`-degenerate. -/
theorem isDegenerate_four_of_graphGenus_le_two_of_cliqueFree {V : Type*} [Finite V]
    (H : SimpleGraph V) (hcf : H.CliqueFree 3) (hg : H.graphGenus ≤ 2) :
    H.IsDegenerate 4 :=
  (isSubgraphDegenerate_four_of_graphGenus_le_two_of_cliqueFree H hcf hg).isDegenerate

/-- Every finite triangle-free graph of orientable genus at most `2` has degeneracy at most `4`. -/
theorem degeneracy_le_four_of_graphGenus_le_two_of_cliqueFree {V : Type*} [Finite V]
    (H : SimpleGraph V) (hcf : H.CliqueFree 3) (hg : H.graphGenus ≤ 2) :
    H.degeneracy ≤ 4 :=
  (isSubgraphDegenerate_four_of_graphGenus_le_two_of_cliqueFree H hcf hg).degeneracy_le

/-- Every finite triangle-free graph of orientable genus at most `2` is `5`-colorable. -/
theorem colorable_five_of_graphGenus_le_two_of_cliqueFree {V : Type*} [Finite V]
    (H : SimpleGraph V) (hcf : H.CliqueFree 3) (hg : H.graphGenus ≤ 2) :
    H.Colorable 5 :=
  (isSubgraphDegenerate_four_of_graphGenus_le_two_of_cliqueFree H hcf hg).colorable_of_finite

end DegeneracyBounds

/-! ### 3. Concrete Genus Witnesses and Sharpness Counterexamples -/

section ConcreteWitnesses

private lemma isGraphRotation_of_fst {V : Type*} {H : SimpleGraph V} {ρ : Perm H.Dart}
    (hfst : ∀ d : H.Dart, (ρ d).fst = d.fst)
    (hsame : ∀ d₁ d₂ : H.Dart, d₁.fst = d₂.fst → ρ.SameCycle d₁ d₂) :
    IsGraphRotation H ρ := by
  have hinv_fst : ∀ d : H.Dart, (ρ⁻¹ d).fst = d.fst := fun d ↦ by
    have h := hfst (ρ⁻¹ d); simpa using h.symm
  have hzpow_fst : ∀ (k : ℤ) (d : H.Dart), ((ρ ^ k) d).fst = d.fst := fun k d ↦
    Int.induction_on k rfl
      (fun _ ih ↦ by rw [add_comm _ (1 : ℤ), zpow_add, zpow_one, Perm.mul_apply, hfst, ih])
      (fun _ ih ↦ by
        rw [sub_eq_add_neg, add_comm _ (-1 : ℤ), zpow_add, zpow_neg_one, Perm.mul_apply,
          hinv_fst, ih])
  refine fun d₁ d₂ ↦ ⟨?_, hsame d₁ d₂⟩
  rintro ⟨k, hk⟩; rw [← hk, hzpow_fst]

private lemma card_rotationFace_ge_of_surjective {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} {β : Type*} [Fintype β]
    (inv : G.Dart → β) (hinv : ∀ d, inv (rotationFacePerm G ρ d) = inv d)
    (hsurj : Function.Surjective inv) :
    Fintype.card β ≤ Fintype.card (RotationFace G ρ) := by
  have hzpow : ∀ (k : ℤ) (d : G.Dart), inv ((rotationFacePerm G ρ ^ k) d) = inv d := fun k d ↦ by
    have hinv' : ∀ d, inv ((rotationFacePerm G ρ)⁻¹ d) = inv d := fun d ↦ by
      have h := hinv ((rotationFacePerm G ρ)⁻¹ d); simpa using h.symm
    exact Int.induction_on k rfl
      (fun _ ih ↦ by
        rw [add_comm _ (1 : ℤ), zpow_add, zpow_one, Perm.mul_apply, hinv, ih])
      (fun _ ih ↦ by
        rw [sub_eq_add_neg, add_comm _ (-1 : ℤ), zpow_add, zpow_neg_one, Perm.mul_apply,
          hinv', ih])
  let qf : RotationFace G ρ → β := fun f ↦ inv (rotationFaceOf_surjective G ρ f).choose
  have hqf : ∀ d : G.Dart, qf (rotationFaceOf G ρ d) = inv d := fun d ↦ by
    dsimp [qf]
    let c := (rotationFaceOf_surjective G ρ (rotationFaceOf G ρ d)).choose
    have hc : rotationFaceOf G ρ c = rotationFaceOf G ρ d :=
      (rotationFaceOf_surjective G ρ (rotationFaceOf G ρ d)).choose_spec
    obtain ⟨k, hk⟩ := (rotationFaceOf_eq_iff G ρ).mp hc
    change inv c = inv d
    rw [← hk, hzpow]
  have hq_surj : Function.Surjective qf := fun b ↦
    let ⟨d, hd⟩ := hsurj b; ⟨rotationFaceOf G ρ d, (hqf d).trans hd⟩
  exact Fintype.card_le_of_surjective qf hq_surj

/-- Every edgeless finite simple graph `⊥` has orientable genus `0`. -/
theorem graphGenus_bot {V : Type*} [Finite V] : (⊥ : SimpleGraph V).graphGenus = 0 := by
  have hempty : IsEmpty (⊥ : SimpleGraph V).Dart := ⟨fun d ↦ d.adj⟩
  have hrot : IsGraphRotation (⊥ : SimpleGraph V) 1 := fun d ↦ hempty.elim d
  have hrg : rotationGenus (⊥ : SimpleGraph V) 1 = 0 := by
    let hfinD : Fintype (⊥ : SimpleGraph V).Dart := Fintype.ofIsEmpty
    have h2 := two_mul_rotationGenus (⊥ : SimpleGraph V) 1
    have hcard : Nat.card (orbitRel.Quotient
        (Subgroup.closure ({1, dartSymmPerm (⊥ : SimpleGraph V)} :
          Set (Perm (⊥ : SimpleGraph V).Dart)))
        (⊥ : SimpleGraph V).Dart) = 0 := by
      have hq : IsEmpty (orbitRel.Quotient
          (Subgroup.closure ({1, dartSymmPerm (⊥ : SimpleGraph V)} :
            Set (Perm (⊥ : SimpleGraph V).Dart)))
          (⊥ : SimpleGraph V).Dart) :=
        ⟨fun q ↦ Quotient.inductionOn q fun d ↦ hempty.elim d⟩
      exact Nat.card_eq_zero.mpr (Or.inl hq)
    have hχ : dartEulerChar (1 : Perm (⊥ : SimpleGraph V).Dart) (dartSymmPerm _) = 0 := by
      rw [dartEulerChar_eq_sum_sub_card, orbitCount_def, orbitCount_def, orbitCount_def]
      have hq : ∀ σ : Perm (⊥ : SimpleGraph V).Dart,
          Nat.card (Quotient (SameCycle.setoid σ)) = 0 := fun σ ↦
        Nat.card_eq_zero.mpr (Or.inl ⟨fun q ↦ Quotient.inductionOn q fun d ↦ hempty.elim d⟩)
      rw [hq, hq, hq, Fintype.card_eq_zero]; rfl
    omega
  exact Nat.eq_zero_of_le_zero ((graphGenus_le_rotationGenus hrot).trans (le_of_eq hrg))

private lemma graphGenus_cycleGraph_succ_three (m : ℕ) :
    (cycleGraph (m + 3)).graphGenus = 0 := by
  classical
  let C : SimpleGraph (Fin (m + 3)) := cycleGraph (m + 3)
  have hne_pm : ∀ v : Fin (m + 3), v + 1 ≠ v - 1 := fun v h ↦ by
    have h' : v - 1 = v + 1 := h.symm
    rw [sub_eq_iff_eq_add, add_assoc, left_eq_add] at h'
    exact absurd h' (ne_of_beq_false rfl)
  have hadj_succ : ∀ v : Fin (m + 3), C.Adj v (v + 1) := fun v ↦
    cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left v 1))
  have hadj_pred : ∀ v : Fin (m + 3), C.Adj v (v - 1) := fun v ↦
    cycleGraph_adj.mpr (Or.inl (sub_sub_cancel v 1))
  have hcases : ∀ d : C.Dart, d.snd = d.fst + 1 ∨ d.snd = d.fst - 1 := fun d ↦ by
    rcases cycleGraph_adj.mp d.adj with h | h
    · right
      rw [sub_eq_iff_eq_add'] at h
      exact eq_sub_of_add_eq h.symm
    · left
      rw [sub_eq_iff_eq_add'] at h
      exact h
  let step : C.Dart → C.Dart := fun d ↦
    if d.snd = d.fst + 1 then ⟨(d.fst, d.fst - 1), hadj_pred d.fst⟩
    else ⟨(d.fst, d.fst + 1), hadj_succ d.fst⟩
  have hstep_invol : Function.Involutive step := fun d ↦ by
    by_cases h1 : d.snd = d.fst + 1
    · have hs : step d = ⟨(d.fst, d.fst - 1), hadj_pred d.fst⟩ := by simp [step, h1]
      rw [hs]; dsimp [step]
      have hnot : d.fst - 1 ≠ d.fst + 1 := fun h' ↦ hne_pm d.fst h'.symm
      simp only [hnot, ↓reduceIte]
      exact Dart.ext _ _ (Prod.ext rfl h1.symm)
    · have hs : step d = ⟨(d.fst, d.fst + 1), hadj_succ d.fst⟩ := by simp [step, h1]
      rw [hs]; dsimp [step]
      simp only [↓reduceIte]
      rcases hcases d with h | h
      · exact (h1 h).elim
      · exact Dart.ext _ _ (Prod.ext rfl h.symm)
  let ρ : Perm C.Dart := hstep_invol.toPerm step
  have hρ_fst : ∀ d : C.Dart, (ρ d).fst = d.fst := fun d ↦ by
    change (step d).fst = d.fst; dsimp [step]; split_ifs <;> rfl
  have hrot : IsGraphRotation C ρ := isGraphRotation_of_fst hρ_fst fun d₁ d₂ hfst ↦ by
    rcases hcases d₁ with h1 | h1 <;> rcases hcases d₂ with h2 | h2
    · refine ⟨0, Dart.ext _ _ (Prod.ext ?_ ?_)⟩
      · simpa using hfst
      · simp only [zpow_zero, Perm.one_apply]; rw [h1, h2, hfst]
    · refine ⟨1, Dart.ext _ _ (Prod.ext ?_ ?_)⟩
      · simpa using (hρ_fst d₁).trans hfst
      · simp only [zpow_one]; change (step d₁).snd = d₂.snd
        simp only [step, h1, ↓reduceIte]; rw [h2, hfst]
    · refine ⟨1, Dart.ext _ _ (Prod.ext ?_ ?_)⟩
      · simpa using (hρ_fst d₁).trans hfst
      · simp only [zpow_one]; change (step d₁).snd = d₂.snd
        have hnot : d₁.snd ≠ d₁.fst + 1 := fun h ↦ hne_pm d₁.fst (h.symm.trans h1)
        simp only [step, hnot, ↓reduceIte]; rw [h2, hfst]
    · refine ⟨0, Dart.ext _ _ (Prod.ext ?_ ?_)⟩
      · simpa using hfst
      · simp only [zpow_zero, Perm.one_apply]; rw [h1, h2, hfst]
  have hρ_inv_eq : ρ⁻¹ = ρ := inv_eq_iff_mul_eq_one.mpr (Equiv.ext fun d ↦ hstep_invol d)
  let dir : C.Dart → Bool := fun d ↦ decide (d.snd = d.fst + 1)
  have hdir_face : ∀ d : C.Dart, dir (rotationFacePerm C ρ d) = dir d := fun d ↦ by
    rw [rotationFacePerm_apply, hρ_inv_eq]
    change dir (step d.symm) = dir d
    rcases hcases d with h | h
    · have hsym : d.symm.snd = d.symm.fst - 1 := by
        change d.fst = d.snd - 1; rw [h, add_sub_cancel_right]
      have hnot' : d.fst ≠ d.snd + 1 :=
        fun h' ↦ hne_pm d.symm.fst ((show d.symm.fst + 1 = d.symm.snd from h'.symm).trans hsym)
      have hstep_s : step d.symm = ⟨(d.symm.fst, d.symm.fst + 1), hadj_succ d.symm.fst⟩ := by
        simp [step, hnot']
      rw [hstep_s]; simp [dir, h]
    · have hsym' : d.fst = d.snd + 1 := by
        rw [h, sub_add_cancel]
      have hstep_s : step d.symm = ⟨(d.symm.fst, d.symm.fst - 1), hadj_pred d.symm.fst⟩ := by
        simp [step, hsym']
      rw [hstep_s]
      simp only [dir, h, decide_eq_decide]
      constructor
      · intro h'
        have hbad : d.symm.fst - 1 = d.symm.fst + 1 := h'
        exact (hne_pm d.symm.fst hbad.symm).elim
      · intro h'
        have hbad : d.fst - 1 = d.fst + 1 := h'
        exact (hne_pm d.fst hbad.symm).elim
  have hdir_surj : Function.Surjective dir := fun b ↦ by
    cases b
    · refine ⟨⟨(0, 0 - 1), hadj_pred 0⟩, ?_⟩
      simp only [dir, decide_eq_false_iff_not]
      intro heq; exact hne_pm 0 heq.symm
    · exact ⟨⟨(0, 0 + 1), hadj_succ 0⟩, by simp [dir]⟩
  have hF_ge : 2 ≤ Fintype.card (RotationFace C ρ) := by
    have h := card_rotationFace_ge_of_surjective dir hdir_face hdir_surj
    rwa [Fintype.card_bool] at h
  have hE : C.edgeFinset.card = m + 3 := by
    have hdeg : ∀ v : Fin (m + 3), C.degree v = 2 := fun _ ↦ cycleGraph_degree_three_le
    have hsum := C.sum_degrees_eq_twice_card_edges
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  have hconn : C.Connected := connected_cycleGraph_add_one (n := m + 2)
  have heuler := euler_formula_of_isGraphRotation hconn ⟨⟨(0, 1), hadj_succ 0⟩⟩ hrot
  rw [Fintype.card_fin, hE] at heuler
  have hrg0 : C.rotationGenus ρ = 0 := by omega
  exact Nat.eq_zero_of_le_zero ((graphGenus_le_rotationGenus hrot).trans (le_of_eq hrg0))

/-- Every cycle graph `cycleGraph n` (`n : ℕ`) is planar (`(cycleGraph n).graphGenus = 0`). -/
theorem graphGenus_cycleGraph (n : ℕ) : (cycleGraph n).graphGenus = 0 := by
  match n with
  | 0 => rw [cycleGraph_zero_eq_bot]; exact graphGenus_bot
  | 1 => rw [cycleGraph_one_eq_bot]; exact graphGenus_bot
  | 2 =>
    let C := cycleGraph 2
    have hrot : IsGraphRotation C (1 : Perm C.Dart) := fun d₁ d₂ ↦ by
      rw [Perm.sameCycle_one]
      refine ⟨fun h ↦ congrArg (fun d : C.Dart ↦ d.fst) h, fun hfst ↦ ?_⟩
      rcases d₁ with ⟨⟨u₁, v₁⟩, hadj₁⟩; rcases d₂ with ⟨⟨u₂, v₂⟩, hadj₂⟩
      dsimp only at hfst; subst hfst
      have hv : v₁ = v₂ := by fin_cases u₁ <;> fin_cases v₁ <;> fin_cases v₂ <;> simp_all [C]
      subst hv; rfl
    have hconn : C.Connected := connected_cycleGraph_add_one (n := 1)
    let d₀ : C.Dart := ⟨(0, 1), by decide⟩
    have hd : Nonempty C.Dart := ⟨d₀⟩
    have hE : C.edgeFinset.card = 1 := by decide
    have hF : Fintype.card (RotationFace C 1) = 1 := by
      have hcycle : ∀ d : C.Dart, (rotationFacePerm C 1).SameCycle d₀ d := fun d ↦ by
        rcases d with ⟨⟨u, v⟩, hadj⟩
        have hne : u ≠ v := hadj.ne
        fin_cases u <;> fin_cases v
        · exact (hne rfl).elim
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact (hne rfl).elim
      have hsub : Subsingleton (RotationFace C 1) := ⟨fun f₁ f₂ ↦ by
        obtain ⟨d₁, rfl⟩ := rotationFaceOf_surjective C 1 f₁
        obtain ⟨d₂, rfl⟩ := rotationFaceOf_surjective C 1 f₂
        exact (rotationFaceOf_eq_iff C 1).mpr ((hcycle d₁).symm.trans (hcycle d₂))⟩
      have hle : Fintype.card (RotationFace C 1) ≤ 1 :=
        Fintype.card_le_one_iff_subsingleton.mpr hsub
      have hpos : 0 < Fintype.card (RotationFace C 1) := Fintype.card_pos_iff.mpr
        ⟨rotationFaceOf C 1 d₀⟩
      omega
    have heuler := euler_formula_of_isGraphRotation hconn hd hrot
    rw [Fintype.card_fin, hE, hF] at heuler
    have hrg0 : C.rotationGenus 1 = 0 := by omega
    exact Nat.eq_zero_of_le_zero ((graphGenus_le_rotationGenus hrot).trans (le_of_eq hrg0))
  | m + 3 => exact graphGenus_cycleGraph_succ_three m

private lemma completeBipartiteGraph_fin_connected {m n : ℕ} [NeZero m] [NeZero n] :
    (completeBipartiteGraph (Fin m) (Fin n)).Connected := by
  let G := completeBipartiteGraph (Fin m) (Fin n)
  refine ⟨fun u v ↦ ?_⟩
  rcases u with a | b <;> rcases v with c | d
  · exact (Adj.reachable (by simp [G] : G.Adj (Sum.inl a) (Sum.inr 0))).trans
      (Adj.reachable (by simp [G] : G.Adj (Sum.inr 0) (Sum.inl c)))
  · exact Adj.reachable (by simp)
  · exact Adj.reachable (by simp)
  · exact (Adj.reachable (by simp [G] : G.Adj (Sum.inr b) (Sum.inl 0))).trans
      (Adj.reachable (by simp [G] : G.Adj (Sum.inl 0) (Sum.inr d)))

private lemma card_edgeFinset_completeBipartiteGraph_fin (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] :
    (completeBipartiteGraph (Fin m) (Fin n)).edgeFinset.card = m * n := by
  let G := completeBipartiteGraph (Fin m) (Fin n)
  have hsum : ∑ v : Fin m ⊕ Fin n, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hdegL : ∀ i : Fin m, G.degree (Sum.inl i) = n := fun i ↦ by
    rw [← card_neighborFinset_eq_degree]
    have hset : G.neighborFinset (Sum.inl i) = Finset.univ.image Sum.inr := by
      ext x; rcases x with j | j <;> simp [G]
    rw [hset, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
      Fintype.card_fin]
  have hdegR : ∀ j : Fin n, G.degree (Sum.inr j) = m := fun j ↦ by
    rw [← card_neighborFinset_eq_degree]
    have hset : G.neighborFinset (Sum.inr j) = Finset.univ.image Sum.inl := by
      ext x; rcases x with i | i <;> simp [G]
    rw [hset, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
      Fintype.card_fin]
  rw [Fintype.sum_sum_type] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    hdegL, hdegR] at hsum
  rw [mul_comm n m, ← two_mul] at hsum
  change 2 * (m * n) = 2 * (completeBipartiteGraph (Fin m) (Fin n)).edgeFinset.card at hsum
  omega

/-- The complete bipartite graph $K_{3,3}$ has orientable combinatorial genus equal to `1`. -/
theorem graphGenus_completeBipartiteGraph_fin_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).graphGenus = 1 := by
  classical
  let K := completeBipartiteGraph (Fin 3) (Fin 3)
  have hlow : 1 ≤ K.graphGenus := by
    have hcf : K.CliqueFree 3 :=
      (IsBipartite.completeBipartiteGraph (Fin 3) (Fin 3)).cliqueFree (by decide)
    have hV : 3 ≤ Fintype.card (Fin 3 ⊕ Fin 3) := by decide
    have hE : K.edgeFinset.card = 9 := card_edgeFinset_completeBipartiteGraph_fin 3 3
    have heul := card_edgeFinset_add_four_le_of_graphGenus_of_cliqueFree K hcf hV
    rw [hE, Fintype.card_sum, Fintype.card_fin] at heul
    omega
  let nextFun : K.Dart → K.Dart := fun
    | ⟨(Sum.inl i, Sum.inr j), _⟩ => ⟨(Sum.inl i, Sum.inr (j + 1)), by simp [K]⟩
    | ⟨(Sum.inr j, Sum.inl i), _⟩ => ⟨(Sum.inr j, Sum.inl (i + 1)), by simp [K]⟩
    | ⟨(Sum.inl _, Sum.inl _), h⟩ => False.elim (by simp [K] at h)
    | ⟨(Sum.inr _, Sum.inr _), h⟩ => False.elim (by simp [K] at h)
  let prevFun : K.Dart → K.Dart := fun
    | ⟨(Sum.inl i, Sum.inr j), _⟩ => ⟨(Sum.inl i, Sum.inr (j - 1)), by simp [K]⟩
    | ⟨(Sum.inr j, Sum.inl i), _⟩ => ⟨(Sum.inr j, Sum.inl (i - 1)), by simp [K]⟩
    | ⟨(Sum.inl _, Sum.inl _), h⟩ => False.elim (by simp [K] at h)
    | ⟨(Sum.inr _, Sum.inr _), h⟩ => False.elim (by simp [K] at h)
  let ρ : Perm K.Dart :=
    { toFun := nextFun, invFun := prevFun
      left_inv := fun d ↦ by
        rcases d with ⟨⟨i | j, i' | j'⟩, hadj⟩ <;> simp [K] at hadj
        · exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (add_sub_cancel_right j' 1)))
        · exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (add_sub_cancel_right i' 1)))
      right_inv := fun d ↦ by
        rcases d with ⟨⟨i | j, i' | j'⟩, hadj⟩ <;> simp [K] at hadj
        · exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (sub_add_cancel j' 1)))
        · exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (sub_add_cancel i' 1))) }
  have hrot : IsGraphRotation K ρ := isGraphRotation_of_fst
    (fun d ↦ by rcases d with ⟨⟨i | j, i' | j'⟩, hadj⟩ <;> simp [K] at hadj <;> rfl)
    (fun d₁ d₂ hfst ↦ by
      rcases d₁ with ⟨⟨i₁ | j₁, a₁ | b₁⟩, h1⟩
      · exact False.elim (by simp [K] at h1)
      · rcases d₂ with ⟨⟨i₂ | j₂, a₂ | b₂⟩, h2⟩
        · exact False.elim (by simp [K] at h2)
        · obtain rfl : i₁ = i₂ := Sum.inl.inj hfst
          have hpow : ∀ m : ℕ, (ρ ^ m) ⟨(Sum.inl i₁, Sum.inr b₁), by simp [K]⟩ =
              ⟨(Sum.inl i₁, Sum.inr (b₁ + m • (1 : Fin 3))), by simp [K]⟩ := fun m ↦ by
            induction m with
            | zero => simp
            | succ k ih =>
              rw [pow_succ', Perm.mul_apply, ih]; dsimp [ρ, nextFun]
              exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (by
                rw [succ_nsmul]; abel)))
          have hnsmul : ∀ x : Fin 3, x.val • (1 : Fin 3) = x := fun x ↦ by
            fin_cases x <;> decide
          refine ⟨((b₂ - b₁).val : ℤ), ?_⟩
          rw [zpow_natCast, hpow]
          exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (by
            rw [hnsmul, add_sub_cancel])))
        · exact (Sum.inl_ne_inr hfst).elim
        · exact False.elim (by simp [K] at h2)
      · rcases d₂ with ⟨⟨i₂ | j₂, a₂ | b₂⟩, h2⟩
        · exact False.elim (by simp [K] at h2)
        · exact (Sum.inr_ne_inl hfst).elim
        · obtain rfl : j₁ = j₂ := Sum.inr.inj hfst
          have hpow : ∀ m : ℕ, (ρ ^ m) ⟨(Sum.inr j₁, Sum.inl a₁), by simp [K]⟩ =
              ⟨(Sum.inr j₁, Sum.inl (a₁ + m • (1 : Fin 3))), by simp [K]⟩ := fun m ↦ by
            induction m with
            | zero => simp
            | succ k ih =>
              rw [pow_succ', Perm.mul_apply, ih]; dsimp [ρ, nextFun]
              exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (by
                rw [succ_nsmul]; abel)))
          have hnsmul : ∀ x : Fin 3, x.val • (1 : Fin 3) = x := fun x ↦ by
            fin_cases x <;> decide
          refine ⟨((a₂ - a₁).val : ℤ), ?_⟩
          rw [zpow_natCast, hpow]
          exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (by
            rw [hnsmul, add_sub_cancel])))
        · exact False.elim (by simp [K] at h2)
      · exact False.elim (by simp [K] at h1))
  let inv3 : K.Dart → Fin 3 := fun
    | ⟨(Sum.inl i, Sum.inr j), _⟩ => i - j
    | ⟨(Sum.inr j, Sum.inl i), _⟩ => i - j + 1
    | ⟨(Sum.inl _, Sum.inl _), h⟩ => False.elim (by simp [K] at h)
    | ⟨(Sum.inr _, Sum.inr _), h⟩ => False.elim (by simp [K] at h)
  have hinv_face : ∀ d : K.Dart, inv3 (rotationFacePerm K ρ d) = inv3 d := fun d ↦ by
    rw [rotationFacePerm_apply]
    change inv3 (prevFun d.symm) = inv3 d
    rcases d with ⟨⟨i | j, i' | j'⟩, hadj⟩ <;> simp [K] at hadj
    · dsimp [prevFun, inv3]; abel
    · dsimp [prevFun, inv3]; abel
  have hinv_surj : Function.Surjective inv3 := fun c ↦
    ⟨⟨(Sum.inl c, Sum.inr 0), by simp [K]⟩, by simp [inv3]⟩
  have hF_ge : 3 ≤ Fintype.card (RotationFace K ρ) := by
    have h := card_rotationFace_ge_of_surjective inv3 hinv_face hinv_surj
    rwa [Fintype.card_fin] at h
  have hconn : K.Connected := completeBipartiteGraph_fin_connected (m := 3) (n := 3)
  have heuler := euler_formula_of_isGraphRotation hconn
    ⟨⟨(Sum.inl 0, Sum.inr 0), by simp [K]⟩⟩ hrot
  have hE : K.edgeFinset.card = 9 := card_edgeFinset_completeBipartiteGraph_fin 3 3
  rw [Fintype.card_sum, Fintype.card_fin, hE] at heuler
  have hrg : K.rotationGenus ρ ≤ 1 := by omega
  exact le_antisymm ((graphGenus_le_rotationGenus hrot).trans hrg) hlow

private def k44Sign (k : Fin 4) : Fin 4 :=
  if k.val % 2 = 0 then 1 else -1

private lemma k44Sign_add_sign (a b : Fin 4) : k44Sign (a + k44Sign b) = -k44Sign a := by
  fin_cases a <;> fin_cases b <;> decide

private lemma k44Sign_sub_sign (a b : Fin 4) : k44Sign (a - k44Sign b) = -k44Sign a := by
  fin_cases a <;> fin_cases b <;> decide

private lemma k44Sign_eq_one_or_neg_one (a : Fin 4) : k44Sign a = 1 ∨ k44Sign a = -1 := by
  fin_cases a <;> decide

private lemma k44_nsmul_one (x : Fin 4) : x.val • (1 : Fin 4) = x := by
  fin_cases x <;> decide

private lemma k44_nsmul_neg_one (x : Fin 4) : x.val • (-1 : Fin 4) = -x := by
  fin_cases x <;> decide

/-- The complete bipartite graph $K_{4,4}$ has orientable combinatorial genus equal to `1`. -/
theorem graphGenus_completeBipartiteGraph_fin_four :
    (completeBipartiteGraph (Fin 4) (Fin 4)).graphGenus = 1 := by
  classical
  let K := completeBipartiteGraph (Fin 4) (Fin 4)
  have hlow : 1 ≤ K.graphGenus := by
    have hcf : K.CliqueFree 3 :=
      (IsBipartite.completeBipartiteGraph (Fin 4) (Fin 4)).cliqueFree (by decide)
    have hV : 3 ≤ Fintype.card (Fin 4 ⊕ Fin 4) := by decide
    have hE : K.edgeFinset.card = 16 := card_edgeFinset_completeBipartiteGraph_fin 4 4
    have heul := card_edgeFinset_add_four_le_of_graphGenus_of_cliqueFree K hcf hV
    rw [hE, Fintype.card_sum, Fintype.card_fin] at heul
    omega
  let nextFun : K.Dart → K.Dart := fun
    | ⟨(Sum.inl i, Sum.inr j), _⟩ => ⟨(Sum.inl i, Sum.inr (j + k44Sign i)), by simp [K]⟩
    | ⟨(Sum.inr j, Sum.inl i), _⟩ => ⟨(Sum.inr j, Sum.inl (i - k44Sign j)), by simp [K]⟩
    | ⟨(Sum.inl _, Sum.inl _), h⟩ => False.elim (by simp [K] at h)
    | ⟨(Sum.inr _, Sum.inr _), h⟩ => False.elim (by simp [K] at h)
  let prevFun : K.Dart → K.Dart := fun
    | ⟨(Sum.inl i, Sum.inr j), _⟩ => ⟨(Sum.inl i, Sum.inr (j - k44Sign i)), by simp [K]⟩
    | ⟨(Sum.inr j, Sum.inl i), _⟩ => ⟨(Sum.inr j, Sum.inl (i + k44Sign j)), by simp [K]⟩
    | ⟨(Sum.inl _, Sum.inl _), h⟩ => False.elim (by simp [K] at h)
    | ⟨(Sum.inr _, Sum.inr _), h⟩ => False.elim (by simp [K] at h)
  let ρ : Perm K.Dart :=
    { toFun := nextFun, invFun := prevFun
      left_inv := fun d ↦ by
        rcases d with ⟨⟨i | j, i' | j'⟩, hadj⟩ <;> simp [K] at hadj
        · exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (add_sub_cancel_right j' _)))
        · exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (sub_add_cancel i' _)))
      right_inv := fun d ↦ by
        rcases d with ⟨⟨i | j, i' | j'⟩, hadj⟩ <;> simp [K] at hadj
        · exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (sub_add_cancel j' _)))
        · exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (add_sub_cancel_right i' _))) }
  have hrot : IsGraphRotation K ρ := isGraphRotation_of_fst
    (fun d ↦ by rcases d with ⟨⟨i | j, i' | j'⟩, hadj⟩ <;> simp [K] at hadj <;> rfl)
    (fun d₁ d₂ hfst ↦ by
      rcases d₁ with ⟨⟨i₁ | j₁, a₁ | b₁⟩, h1⟩
      · exact False.elim (by simp [K] at h1)
      · rcases d₂ with ⟨⟨i₂ | j₂, a₂ | b₂⟩, h2⟩
        · exact False.elim (by simp [K] at h2)
        · obtain rfl : i₁ = i₂ := Sum.inl.inj hfst
          have hpow : ∀ t : ℕ, (ρ ^ t) ⟨(Sum.inl i₁, Sum.inr b₁), by simp [K]⟩ =
              ⟨(Sum.inl i₁, Sum.inr (b₁ + t • k44Sign i₁)), by simp [K]⟩ := fun t ↦ by
            induction t with
            | zero => simp
            | succ k ih =>
              rw [pow_succ', Perm.mul_apply, ih]
              dsimp [ρ, nextFun]
              exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (by
                rw [succ_nsmul]; abel)))
          rcases k44Sign_eq_one_or_neg_one i₁ with hs | hs
          · refine ⟨((b₂ - b₁).val : ℤ), ?_⟩
            rw [zpow_natCast, hpow]
            exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (by
              rw [hs, k44_nsmul_one, add_sub_cancel])))
          · refine ⟨((b₁ - b₂).val : ℤ), ?_⟩
            rw [zpow_natCast, hpow]
            exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (by
              rw [hs, k44_nsmul_neg_one]; abel)))
        · exact (Sum.inl_ne_inr hfst).elim
        · exact False.elim (by simp [K] at h2)
      · rcases d₂ with ⟨⟨i₂ | j₂, a₂ | b₂⟩, h2⟩
        · exact False.elim (by simp [K] at h2)
        · exact (Sum.inr_ne_inl hfst).elim
        · obtain rfl : j₁ = j₂ := Sum.inr.inj hfst
          have hpow : ∀ t : ℕ, (ρ ^ t) ⟨(Sum.inr j₁, Sum.inl a₁), by simp [K]⟩ =
              ⟨(Sum.inr j₁, Sum.inl (a₁ - t • k44Sign j₁)), by simp [K]⟩ := fun t ↦ by
            induction t with
            | zero => simp
            | succ k ih =>
              rw [pow_succ', Perm.mul_apply, ih]
              dsimp [ρ, nextFun]
              exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (by
                rw [succ_nsmul]; abel)))
          rcases k44Sign_eq_one_or_neg_one j₁ with hs | hs
          · refine ⟨((a₁ - a₂).val : ℤ), ?_⟩
            rw [zpow_natCast, hpow]
            exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (by
              rw [hs, k44_nsmul_one]; abel)))
          · refine ⟨((a₂ - a₁).val : ℤ), ?_⟩
            rw [zpow_natCast, hpow]
            exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (by
              rw [hs, k44_nsmul_neg_one]; abel)))
        · exact False.elim (by simp [K] at h2)
      · exact False.elim (by simp [K] at h1))
  have hface4 : ∀ d : K.Dart, (rotationFacePerm K ρ)^[4] d = d := fun d ↦ by
    have hstep1 : ∀ (i j : Fin 4) (h : K.Adj (Sum.inl i) (Sum.inr j)),
        rotationFacePerm K ρ ⟨(Sum.inl i, Sum.inr j), h⟩ =
          ⟨(Sum.inr j, Sum.inl (i + k44Sign j)), by simp [K]⟩ := fun _ _ _ ↦ rfl
    have hstep2 : ∀ (j i : Fin 4) (h : K.Adj (Sum.inr j) (Sum.inl i)),
        rotationFacePerm K ρ ⟨(Sum.inr j, Sum.inl i), h⟩ =
          ⟨(Sum.inl i, Sum.inr (j - k44Sign i)), by simp [K]⟩ := fun _ _ _ ↦ rfl
    rcases d with ⟨⟨i | j, i' | j'⟩, hadj⟩
    · simp [K] at hadj
    · change (rotationFacePerm K ρ) ((rotationFacePerm K ρ)
          ((rotationFacePerm K ρ) (rotationFacePerm K ρ ⟨(Sum.inl i, Sum.inr j'), hadj⟩))) = _
      rw [hstep1, hstep2, k44Sign_add_sign, sub_neg_eq_add, hstep1, k44Sign_add_sign,
        add_neg_cancel_right, hstep2, add_sub_cancel_right]
    · change (rotationFacePerm K ρ) ((rotationFacePerm K ρ)
          ((rotationFacePerm K ρ) (rotationFacePerm K ρ ⟨(Sum.inr j, Sum.inl i'), hadj⟩))) = _
      rw [hstep2, hstep1, k44Sign_sub_sign, ← sub_eq_add_neg, hstep2, k44Sign_sub_sign,
        sub_neg_eq_add, sub_add_cancel, hstep1, sub_add_cancel]
    · simp [K] at hadj
  have hdeg_le4 : ∀ f : RotationFace K ρ, rotationFaceDegree K ρ f ≤ 4 := fun f ↦ by
    obtain ⟨d, rfl⟩ := rotationFaceOf_surjective K ρ f
    rw [rotationFaceDegree_eq_minimalPeriod]
    exact Function.IsPeriodicPt.minimalPeriod_le (by norm_num) (hface4 d)
  have hE : K.edgeFinset.card = 16 := card_edgeFinset_completeBipartiteGraph_fin 4 4
  have hF_ge : 8 ≤ Fintype.card (RotationFace K ρ) := by
    have hsum := sum_rotationFaceDegree_eq_two_mul_card_edges K ρ
    have hle : ∑ f : RotationFace K ρ, rotationFaceDegree K ρ f ≤
        ∑ _ : RotationFace K ρ, (4 : ℕ) := Finset.sum_le_sum fun f _ ↦ hdeg_le4 f
    simp only [Finset.sum_const, smul_eq_mul] at hle
    rw [Finset.card_univ] at hle
    omega
  have hconn : K.Connected := completeBipartiteGraph_fin_connected (m := 4) (n := 4)
  have heuler := euler_formula_of_isGraphRotation hconn
    ⟨⟨(Sum.inl 0, Sum.inr 0), by simp [K]⟩⟩ hrot
  rw [Fintype.card_sum, Fintype.card_fin, hE] at heuler
  have hrg : K.rotationGenus ρ ≤ 1 := by omega
  exact le_antisymm ((graphGenus_le_rotationGenus hrot).trans hrg) hlow

/-- The complete bipartite graph $K_{4,4}$ has minimum degree `4`. -/
theorem minDegree_completeBipartiteGraph_fin_four
    [DecidableRel (completeBipartiteGraph (Fin 4) (Fin 4)).Adj] :
    (completeBipartiteGraph (Fin 4) (Fin 4)).minDegree = 4 := by
  let K := completeBipartiteGraph (Fin 4) (Fin 4)
  have hdeg : ∀ v : Fin 4 ⊕ Fin 4, K.degree v = 4 := by
    rintro (i | j)
    · rw [← card_neighborFinset_eq_degree]
      have hset : K.neighborFinset (Sum.inl i) = Finset.univ.image Sum.inr := by
        ext x; rcases x with a | b <;> simp [K]
      rw [hset, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
        Fintype.card_fin]
    · rw [← card_neighborFinset_eq_degree]
      have hset : K.neighborFinset (Sum.inr j) = Finset.univ.image Sum.inl := by
        ext x; rcases x with a | b <;> simp [K]
      rw [hset, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
        Fintype.card_fin]
  exact le_antisymm ((K.minDegree_le_degree (Sum.inl 0)).trans (le_of_eq (hdeg (Sum.inl 0))))
    (K.le_minDegree_of_forall_le_degree 4 fun v ↦ le_of_eq (hdeg v).symm)

/-- The complete bipartite graph $K_{4,4}$ has degeneracy `4`, showing exact sharpness of the
genus-`≤ 2` triangle-free bounds and non-relaxability of the genus-`0` `≤ 3` bounds. -/
theorem degeneracy_completeBipartiteGraph_fin_four :
    (completeBipartiteGraph (Fin 4) (Fin 4)).degeneracy = 4 := by
  classical
  refine le_antisymm ?_ ?_
  · exact degeneracy_le_four_of_graphGenus_le_two_of_cliqueFree _
      ((IsBipartite.completeBipartiteGraph (Fin 4) (Fin 4)).cliqueFree (by decide))
      (by rw [graphGenus_completeBipartiteGraph_fin_four]; omega)
  · have hmd : (completeBipartiteGraph (Fin 4) (Fin 4)).minDegree = 4 :=
      minDegree_completeBipartiteGraph_fin_four
    exact (le_of_eq hmd.symm).trans
      (minDegree_le_degeneracy (completeBipartiteGraph (Fin 4) (Fin 4)))

/-- Sharpness counterexample for `card_edgeFinset_le_int_of_graphGenus_of_cliqueFree`: $K_2$ is
triangle-free (`CliqueFree 3`) with `graphGenus = 0`, yet violates the integer Euler inequality
`|E| ≤ 2|V| + 4g - 4`, showing `(3 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g` is indispensable. -/
theorem not_int_euler_bound_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).CliqueFree 3 ∧ (⊤ : SimpleGraph (Fin 2)).graphGenus = 0 ∧
      ¬ ((⊤ : SimpleGraph (Fin 2)).edgeFinset.card : ℤ) ≤
        2 * (Fintype.card (Fin 2) : ℤ) + 4 * ((⊤ : SimpleGraph (Fin 2)).graphGenus : ℤ) - 4 := by
  have hcf : (⊤ : SimpleGraph (Fin 2)).CliqueFree 3 := cliqueFree_of_card_lt (by decide)
  have hiso : (⊤ : SimpleGraph (Fin 2)) ≃g cycleGraph 2 :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by intro a b; fin_cases a <;> fin_cases b <;> decide }
  have hgen : (⊤ : SimpleGraph (Fin 2)).graphGenus = 0 := by
    rw [hiso.graphGenus_eq, graphGenus_cycleGraph]
  have hE : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
  refine ⟨hcf, hgen, ?_⟩
  rw [hE, hgen, Fintype.card_fin]
  omega

/-- Sharpness counterexample for `card_edgeFinset_add_four_le_of_graphGenus_of_cliqueFree`: $K_3$
satisfies `3 ≤ Fintype.card (Fin 3)` and `graphGenus = 0`, yet violates `|E| + 4 ≤ 2|V| + 4g`,
showing `CliqueFree 3` is indispensable. -/
theorem not_cliqueFree_euler_bound_top_fin_three :
    3 ≤ Fintype.card (Fin 3) ∧ (⊤ : SimpleGraph (Fin 3)).graphGenus = 0 ∧
      ¬ (⊤ : SimpleGraph (Fin 3)).edgeFinset.card + 4 ≤
        2 * Fintype.card (Fin 3) + 4 * (⊤ : SimpleGraph (Fin 3)).graphGenus := by
  have hiso : (⊤ : SimpleGraph (Fin 3)) ≃g cycleGraph 3 :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by intro a b; fin_cases a <;> fin_cases b <;> decide }
  have hgen : (⊤ : SimpleGraph (Fin 3)).graphGenus = 0 := by
    rw [hiso.graphGenus_eq, graphGenus_cycleGraph]
  have hE : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  refine ⟨by decide, hgen, ?_⟩
  rw [hE, hgen, Fintype.card_fin]
  omega

end ConcreteWitnesses

/-! ### 4. Corner Discharging on Genus-`≤ 1` and Planar Triangle-Free Maps -/

section Discharging

section DischargingGeneral

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **General genus-`≤ 1` discharging principle**: for any connected rotation system with
`rotationGenus H ρ ≤ 1`, if every face retains nonnegative discharged charge under `(τVV, τD)`,
then some vertex has nonpositive discharged charge. -/
theorem exists_dischargedVertexCharge_le_zero_of_forall_faceCharge_nonneg {H : SimpleGraph V}
    [DecidableRel H.Adj] {ρ : Perm H.Dart} (hconn : H.Connected) (hd : Nonempty H.Dart)
    (hρ : IsGraphRotation H ρ) (hg : rotationGenus H ρ ≤ 1)
    (τVV : V → V → ℚ) (τD : H.Dart → ℚ)
    (hf : ∀ f : RotationFace H ρ, 0 ≤ dischargedFaceCharge H ρ τD f) :
    ∃ v : V, dischargedVertexCharge H τVV τD v ≤ 0 := by
  have hsum := sum_dischargedCharge_le_zero_of_rotationGenus_le_one hconn hd hρ hg τVV τD
  have hf_sum : 0 ≤ ∑ f : RotationFace H ρ, dischargedFaceCharge H ρ τD f :=
    Finset.sum_nonneg fun f _ ↦ hf f
  have hv_sum : ∑ v : V, dischargedVertexCharge H τVV τD v ≤ 0 := by linarith
  by_contra! hpos
  have hpos_sum : 0 < ∑ v : V, dischargedVertexCharge H τVV τD v :=
    Finset.sum_pos (fun v _ ↦ hpos v) ⟨hconn.nonempty.some, Finset.mem_univ _⟩
  linarith

/-- **Planar discharging principle**: for any connected planar rotation system
(`rotationGenus H ρ = 0`), if every face retains nonnegative discharged charge under `(τVV, τD)`,
then some vertex has strictly negative discharged charge. -/
theorem exists_dischargedVertexCharge_lt_zero_of_forall_faceCharge_nonneg {H : SimpleGraph V}
    [DecidableRel H.Adj] {ρ : Perm H.Dart} (hconn : H.Connected) (hd : Nonempty H.Dart)
    (hρ : IsGraphRotation H ρ) (hg : rotationGenus H ρ = 0)
    (τVV : V → V → ℚ) (τD : H.Dart → ℚ)
    (hf : ∀ f : RotationFace H ρ, 0 ≤ dischargedFaceCharge H ρ τD f) :
    ∃ v : V, dischargedVertexCharge H τVV τD v < 0 := by
  have hcon := sum_dischargedCharge_eq_sum_initialCharge H ρ τVV τD
  have hinit := sum_initialCharge_eq hconn hd hρ
  rw [hg, Nat.cast_zero] at hinit
  have hf_sum : 0 ≤ ∑ f : RotationFace H ρ, dischargedFaceCharge H ρ τD f :=
    Finset.sum_nonneg fun f _ ↦ hf f
  have hv_sum : ∑ v : V, dischargedVertexCharge H τVV τD v < 0 := by linarith
  by_contra! hnonneg
  have hnonneg_sum : 0 ≤ ∑ v : V, dischargedVertexCharge H τVV τD v :=
    Finset.sum_nonneg fun v _ ↦ hnonneg v
  linarith

end DischargingGeneral

/-- **Pure vertex-to-vertex discharging on genus-`≤ 1` triangle-free maps**: when `2 ≤ H.degree v`
for all `v` and `H.CliqueFree 3`, every face has `initialFaceCharge ≥ 0`, so for any vertex
transfer `τVV` there exists `v` with `deg(v) - 4 + ∑ u, (τVV u v - τVV v u) ≤ 0`. -/
theorem exists_vertexTransfer_charge_le_zero_of_cliqueFree {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {ρ : Perm H.Dart} (hconn : H.Connected)
    (hd : Nonempty H.Dart) (hρ : IsGraphRotation H ρ) (hg : rotationGenus H ρ ≤ 1)
    (hmin : ∀ v : V, 2 ≤ H.degree v) (hcf : H.CliqueFree 3) (τVV : V → V → ℚ) :
    ∃ v : V, (H.degree v : ℚ) - 4 + ∑ u : V, (τVV u v - τVV v u) ≤ 0 := by
  classical
  obtain ⟨v, hv⟩ := exists_dischargedVertexCharge_le_zero_of_forall_faceCharge_nonneg
    hconn hd hρ hg τVV 0 fun f ↦ by
      rw [dischargedFaceCharge_def, initialFaceCharge_def]
      have h4 : (4 : ℚ) ≤ rotationFaceDegree H ρ f := by
        exact_mod_cast four_le_rotationFaceDegree_of_cliqueFree hρ hmin hcf f
      simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]; linarith
  refine ⟨v, ?_⟩
  rw [dischargedVertexCharge_def, initialVertexCharge_def] at hv
  simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero] at hv
  exact hv

/-- **Pure vertex-to-vertex discharging on planar triangle-free maps**: when
`rotationGenus H ρ = 0`, `∀ v, 2 ≤ H.degree v`, and `H.CliqueFree 3`, every vertex transfer `τVV`
leaves some vertex with `deg(v) - 4 + ∑ u, (τVV u v - τVV v u) < 0`. -/
theorem exists_vertexTransfer_charge_lt_zero_of_cliqueFree {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {ρ : Perm H.Dart} (hconn : H.Connected)
    (hd : Nonempty H.Dart) (hρ : IsGraphRotation H ρ) (hg : rotationGenus H ρ = 0)
    (hmin : ∀ v : V, 2 ≤ H.degree v) (hcf : H.CliqueFree 3) (τVV : V → V → ℚ) :
    ∃ v : V, (H.degree v : ℚ) - 4 + ∑ u : V, (τVV u v - τVV v u) < 0 := by
  classical
  obtain ⟨v, hv⟩ := exists_dischargedVertexCharge_lt_zero_of_forall_faceCharge_nonneg
    hconn hd hρ hg τVV 0 fun f ↦ by
      rw [dischargedFaceCharge_def, initialFaceCharge_def]
      have h4 : (4 : ℚ) ≤ rotationFaceDegree H ρ f := by
        exact_mod_cast four_le_rotationFaceDegree_of_cliqueFree hρ hmin hcf f
      simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]; linarith
  refine ⟨v, ?_⟩
  rw [dischargedVertexCharge_def, initialVertexCharge_def] at hv
  simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero] at hv
  exact hv

section UniformCorner

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The uniform face-excess corner transfer sending `(deg(f) - 4) / deg(f)` from the face `f` of
dart `d` to its tail vertex `d.fst` (no division-by-zero truncation because every face degree is
positive). -/
def uniformCornerTransfer (H : SimpleGraph V) [DecidableRel H.Adj] (ρ : Perm H.Dart)
    (d : H.Dart) : ℚ :=
  ((rotationFaceDegree H ρ (rotationFaceOf H ρ d) : ℚ) - 4) /
    (rotationFaceDegree H ρ (rotationFaceOf H ρ d) : ℚ)

/-- Definitional expansion of `SimpleGraph.uniformCornerTransfer`. -/
lemma uniformCornerTransfer_def (H : SimpleGraph V) [DecidableRel H.Adj] (ρ : Perm H.Dart)
    (d : H.Dart) :
    uniformCornerTransfer H ρ d =
      ((rotationFaceDegree H ρ (rotationFaceOf H ρ d) : ℚ) - 4) /
        (rotationFaceDegree H ρ (rotationFaceOf H ρ d) : ℚ) := rfl

/-- `uniformCornerTransfer` is nonnegative whenever the incident face has degree at least `4`. -/
theorem uniformCornerTransfer_nonneg_of_four_le {H : SimpleGraph V} [DecidableRel H.Adj]
    {ρ : Perm H.Dart} {d : H.Dart}
    (h4 : 4 ≤ rotationFaceDegree H ρ (rotationFaceOf H ρ d)) :
    0 ≤ uniformCornerTransfer H ρ d := by
  rw [uniformCornerTransfer_def]
  have hpos : (0 : ℚ) < rotationFaceDegree H ρ (rotationFaceOf H ρ d) := by
    exact_mod_cast rotationFaceDegree_pos H ρ (rotationFaceOf H ρ d)
  have h4Q : (4 : ℚ) ≤ rotationFaceDegree H ρ (rotationFaceOf H ρ d) := by exact_mod_cast h4
  exact div_nonneg (sub_nonneg.mpr h4Q) hpos.le

/-- On a triangle-free rotation system of minimum degree at least `2`, `uniformCornerTransfer` is
everywhere nonnegative. -/
theorem uniformCornerTransfer_nonneg_of_cliqueFree {H : SimpleGraph V} [DecidableRel H.Adj]
    {ρ : Perm H.Dart} (hρ : IsGraphRotation H ρ) (hmin : ∀ v : V, 2 ≤ H.degree v)
    (hcf : H.CliqueFree 3) (d : H.Dart) :
    0 ≤ uniformCornerTransfer H ρ d :=
  uniformCornerTransfer_nonneg_of_four_le
    (four_le_rotationFaceDegree_of_cliqueFree hρ hmin hcf (rotationFaceOf H ρ d))

/-- `uniformCornerTransfer` is strictly positive if and only if the incident face has degree
strictly greater than `4`. -/
@[simp]
theorem uniformCornerTransfer_pos_iff (H : SimpleGraph V) [DecidableRel H.Adj] (ρ : Perm H.Dart)
    (d : H.Dart) :
    0 < uniformCornerTransfer H ρ d ↔ 4 < rotationFaceDegree H ρ (rotationFaceOf H ρ d) := by
  rw [uniformCornerTransfer_def]
  have hpos : (0 : ℚ) < rotationFaceDegree H ρ (rotationFaceOf H ρ d) := by
    exact_mod_cast rotationFaceDegree_pos H ρ (rotationFaceOf H ρ d)
  rw [div_pos_iff_of_pos_right hpos, sub_pos]
  exact_mod_cast Iff.rfl

/-- `uniformCornerTransfer` vanishes if and only if the incident face has degree `4`. -/
@[simp]
theorem uniformCornerTransfer_eq_zero_iff (H : SimpleGraph V) [DecidableRel H.Adj]
    (ρ : Perm H.Dart) (d : H.Dart) :
    uniformCornerTransfer H ρ d = 0 ↔ rotationFaceDegree H ρ (rotationFaceOf H ρ d) = 4 := by
  rw [uniformCornerTransfer_def]
  have hne : (rotationFaceDegree H ρ (rotationFaceOf H ρ d) : ℚ) ≠ 0 := by
    exact_mod_cast (rotationFaceDegree_pos H ρ (rotationFaceOf H ρ d)).ne'
  rw [div_eq_zero_iff, sub_eq_zero, or_iff_left hne]
  exact_mod_cast Iff.rfl

/-- Under `uniformCornerTransfer`, every face discharges all its excess and ends with charge `0`. -/
@[simp]
theorem dischargedFaceCharge_uniformCornerTransfer (H : SimpleGraph V) [DecidableRel H.Adj]
    (ρ : Perm H.Dart) (f : RotationFace H ρ) :
    dischargedFaceCharge H ρ (uniformCornerTransfer H ρ) f = 0 := by
  rw [dischargedFaceCharge_def, initialFaceCharge_def]
  have hcongr : ∑ d ∈ rotationFaceDarts H ρ f, uniformCornerTransfer H ρ d =
      ∑ _ ∈ rotationFaceDarts H ρ f,
        (((rotationFaceDegree H ρ f : ℚ) - 4) / (rotationFaceDegree H ρ f : ℚ)) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [uniformCornerTransfer_def, (mem_rotationFaceDarts_iff H ρ).mp hd]
  have hne : (rotationFaceDegree H ρ f : ℚ) ≠ 0 := by
    exact_mod_cast (rotationFaceDegree_pos H ρ f).ne'
  rw [hcongr, Finset.sum_const, ← rotationFaceDegree_def, nsmul_eq_mul,
    mul_div_cancel₀ _ hne, sub_self]

/-- On any connected rotation system with `rotationGenus H ρ ≤ 1`, some vertex satisfies
`deg(v) + ∑_{d.fst = v} (deg(f(d)) - 4) / deg(f(d)) ≤ 4`. -/
theorem exists_degree_add_cornerTransfer_le_four_of_rotationGenus_le_one {H : SimpleGraph V}
    [DecidableRel H.Adj] {ρ : Perm H.Dart} (hconn : H.Connected) (hd : Nonempty H.Dart)
    (hρ : IsGraphRotation H ρ) (hg : rotationGenus H ρ ≤ 1) :
    ∃ v : V, (H.degree v : ℚ) +
      ∑ d ∈ Finset.univ.filter (fun d : H.Dart ↦ d.fst = v), uniformCornerTransfer H ρ d ≤ 4 := by
  obtain ⟨v, hv⟩ := exists_dischargedVertexCharge_le_zero_of_forall_faceCharge_nonneg
    hconn hd hρ hg 0 (uniformCornerTransfer H ρ)
    fun f ↦ by rw [dischargedFaceCharge_uniformCornerTransfer]
  refine ⟨v, ?_⟩
  rw [dischargedVertexCharge_def, initialVertexCharge_def] at hv
  simp only [Pi.zero_apply, sub_self, Finset.sum_const_zero, add_zero] at hv
  linarith

/-- **Toroidal / genus-`≤ 1` triangle-free discharging theorem**: every connected triangle-free
rotation system of minimum degree at least `2` and `rotationGenus H ρ ≤ 1` has a vertex `v` with
either `H.degree v ≤ 3`, or `H.degree v = 4` and every face incident to `v` of degree `4`. -/
theorem exists_degree_le_three_or_four_all_fourFaces_of_rotationGenus_le_one {H : SimpleGraph V}
    [DecidableRel H.Adj] {ρ : Perm H.Dart} (hconn : H.Connected) (hd : Nonempty H.Dart)
    (hρ : IsGraphRotation H ρ) (hg : rotationGenus H ρ ≤ 1)
    (hmin : ∀ v : V, 2 ≤ H.degree v) (hcf : H.CliqueFree 3) :
    ∃ v : V, H.degree v ≤ 3 ∨
      (H.degree v = 4 ∧
        ∀ d : H.Dart, d.fst = v → rotationFaceDegree H ρ (rotationFaceOf H ρ d) = 4) := by
  obtain ⟨v, hv⟩ := exists_degree_add_cornerTransfer_le_four_of_rotationGenus_le_one hconn hd hρ hg
  have hnonneg : ∀ d : H.Dart, 0 ≤ uniformCornerTransfer H ρ d :=
    uniformCornerTransfer_nonneg_of_cliqueFree hρ hmin hcf
  have hsum_nonneg : 0 ≤ ∑ d ∈ Finset.univ.filter (fun d : H.Dart ↦ d.fst = v),
      uniformCornerTransfer H ρ d := Finset.sum_nonneg fun d _ ↦ hnonneg d
  have hdeg4 : H.degree v ≤ 4 := by
    have h4Q : (H.degree v : ℚ) ≤ 4 := by linarith
    exact_mod_cast h4Q
  refine ⟨v, ?_⟩
  by_cases h3 : H.degree v ≤ 3
  · exact Or.inl h3
  · right
    have hdeg_eq : H.degree v = 4 := by omega
    refine ⟨hdeg_eq, fun d hd_fst ↦ ?_⟩
    have hsum_le : ∑ x ∈ Finset.univ.filter (fun x : H.Dart ↦ x.fst = v),
        uniformCornerTransfer H ρ x ≤ 0 := by
      have hdegQ : (H.degree v : ℚ) = 4 := by exact_mod_cast hdeg_eq
      linarith
    have hsum_eq : ∑ x ∈ Finset.univ.filter (fun x : H.Dart ↦ x.fst = v),
        uniformCornerTransfer H ρ x = 0 := le_antisymm hsum_le hsum_nonneg
    have hd_zero := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hnonneg x).mp hsum_eq d
      (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd_fst⟩)
    exact (uniformCornerTransfer_eq_zero_iff H ρ d).mp hd_zero

/-- On a connected rotation system with `rotationGenus H ρ ≤ 1` and every face of degree at least
`5`, there exists a vertex of degree at most `3`. -/
theorem exists_degree_le_three_of_rotationGenus_le_one_of_five_le_faceDegree {H : SimpleGraph V}
    [DecidableRel H.Adj] {ρ : Perm H.Dart} (hconn : H.Connected) (hd : Nonempty H.Dart)
    (hρ : IsGraphRotation H ρ) (hg : rotationGenus H ρ ≤ 1)
    (h5 : ∀ f : RotationFace H ρ, 5 ≤ rotationFaceDegree H ρ f) :
    ∃ v : V, H.degree v ≤ 3 := by
  obtain ⟨v, hv⟩ := exists_degree_add_cornerTransfer_le_four_of_rotationGenus_le_one hconn hd hρ hg
  have hpos : ∀ d : H.Dart, 0 < uniformCornerTransfer H ρ d := fun d ↦
    (uniformCornerTransfer_pos_iff H ρ d).mpr (by have := h5 (rotationFaceOf H ρ d); omega)
  have hnonneg_sum : 0 ≤ ∑ d ∈ Finset.univ.filter (fun d : H.Dart ↦ d.fst = v),
      uniformCornerTransfer H ρ d := Finset.sum_nonneg fun d _ ↦ (hpos d).le
  have hdeg4 : H.degree v ≤ 4 := by
    have h4Q : (H.degree v : ℚ) ≤ 4 := by linarith
    exact_mod_cast h4Q
  refine ⟨v, ?_⟩
  by_contra! hgt
  have hdeg_eq : H.degree v = 4 := by omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp
    (by rw [card_neighborFinset_eq_degree, hdeg_eq]; decide : 0 < (H.neighborFinset v).card)
  let d₀ : H.Dart := ⟨(v, w), (mem_neighborFinset H v w).mp hw⟩
  have hsum_pos : 0 < ∑ d ∈ Finset.univ.filter (fun d : H.Dart ↦ d.fst = v),
      uniformCornerTransfer H ρ d :=
    Finset.sum_pos' (fun d _ ↦ (hpos d).le)
      ⟨d₀, Finset.mem_filter.mpr ⟨Finset.mem_univ d₀, rfl⟩, hpos d₀⟩
  have hdegQ : (H.degree v : ℚ) = 4 := by exact_mod_cast hdeg_eq
  linarith

/-- On any connected planar rotation system (`rotationGenus H ρ = 0`), some vertex satisfies
`deg(v) + ∑_{d.fst = v} (deg(f(d)) - 4) / deg(f(d)) < 4`. -/
theorem exists_degree_add_cornerTransfer_lt_four_of_rotationGenus_eq_zero {H : SimpleGraph V}
    [DecidableRel H.Adj] {ρ : Perm H.Dart} (hconn : H.Connected) (hd : Nonempty H.Dart)
    (hρ : IsGraphRotation H ρ) (hg : rotationGenus H ρ = 0) :
    ∃ v : V, (H.degree v : ℚ) +
      ∑ d ∈ Finset.univ.filter (fun d : H.Dart ↦ d.fst = v), uniformCornerTransfer H ρ d < 4 := by
  obtain ⟨v, hv⟩ := exists_dischargedVertexCharge_lt_zero_of_forall_faceCharge_nonneg
    hconn hd hρ hg 0 (uniformCornerTransfer H ρ)
    fun f ↦ by rw [dischargedFaceCharge_uniformCornerTransfer]
  refine ⟨v, ?_⟩
  rw [dischargedVertexCharge_def, initialVertexCharge_def] at hv
  simp only [Pi.zero_apply, sub_self, Finset.sum_const_zero, add_zero] at hv
  linarith

end UniformCorner

/-- Every connected planar triangle-free rotation system of minimum degree at least `2` has a
vertex of degree at most `3`. -/
theorem exists_degree_le_three_of_rotationGenus_eq_zero_of_cliqueFree {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {ρ : Perm H.Dart} (hconn : H.Connected)
    (hd : Nonempty H.Dart) (hρ : IsGraphRotation H ρ) (hg : rotationGenus H ρ = 0)
    (hmin : ∀ v : V, 2 ≤ H.degree v) (hcf : H.CliqueFree 3) :
    ∃ v : V, H.degree v ≤ 3 := by
  classical
  obtain ⟨v, hv⟩ := exists_degree_add_cornerTransfer_lt_four_of_rotationGenus_eq_zero hconn hd hρ hg
  have hsum_nonneg : 0 ≤ ∑ d ∈ Finset.univ.filter (fun d : H.Dart ↦ d.fst = v),
      uniformCornerTransfer H ρ d :=
    Finset.sum_nonneg fun d _ ↦ uniformCornerTransfer_nonneg_of_cliqueFree hρ hmin hcf d
  have hltQ : (H.degree v : ℚ) < 4 := by linarith
  have hltN : H.degree v < 4 := by exact_mod_cast hltQ
  exact ⟨v, by omega⟩

end Discharging

end SimpleGraph
