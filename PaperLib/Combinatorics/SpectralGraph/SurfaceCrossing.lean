module

public import PaperLib.Combinatorics.GraphMinor.PaddedDecomp
public import PaperLib.Combinatorics.SpectralGraph.BoundaryFlow

import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Combinatorial Euler Bounds, Surface Drawings, and Crossing-Number Flow Congestion

This module develops the unconditional combinatorial Euler edge bound for finite simple graphs of
bounded orientable genus, an abstract combinatorial surface-drawing framework (`SurfaceDrawing`),
the probabilistic Ajtai–Chvátal–Newborn–Szemerédi (ACNS) crossing lemma and genus-$g$
complete-graph crossing lower bounds, flow-induced surface drawings (`AdmitsFlowSurfaceDrawing`),
and the resulting lower bounds on vertex $2$-congestion and optimal dual vertex-weight ratios
$\Lambda_{s^*}(G, B)$.

## Main declarations

* `SimpleGraph.card_edgeFinset_add_six_le_of_graphGenus`,
  `SimpleGraph.card_edgeFinset_le_of_graphGenus`,
  `SimpleGraph.card_edgeFinset_le_three_mul_card_add_six_mul_graphGenus`:
  unconditional combinatorial Euler edge bounds for finite simple graphs of orientable genus $g$.
* `SimpleGraph.SurfaceDrawing`, `SimpleGraph.SurfaceDrawing.inducedCrossings`,
  `SimpleGraph.SurfaceDrawing.ofGraphGenusLe`, `SimpleGraph.SurfaceDrawing.induce`,
  `SimpleGraph.SurfaceDrawing.card_edgeFinset_le_crossings_add`,
  `SimpleGraph.SurfaceDrawing.card_edgeFinset_add_six_le_crossings_add`,
  `SimpleGraph.SurfaceDrawing.probabilistic_crossing_ineq`,
  `SimpleGraph.SurfaceDrawing.acns_crossing_bound_div_64`,
  `SimpleGraph.SurfaceDrawing.acns_crossing_bound_div_100`,
  `SimpleGraph.SurfaceDrawing.completeGraph_planar_crossing_ge`,
  `SimpleGraph.SurfaceDrawing.completeGraph_genus_crossing_ge`.
* `SimpleGraph.exists_surfaceDrawing_completeGraph_fin3_genus_one_crossings_empty`,
  `SimpleGraph.exists_surfaceDrawing_completeGraph_fin4_genus_one_crossings_empty`,
  `SimpleGraph.not_forall_surfaceDrawing_completeGraph_crossings_ge_of_three_mul_sqrt_le`:
  sharpness counterexamples refuting the unguarded threshold $|B| \ge 3\sqrt{g}$ at $g = 1$.
* `SimpleGraph.AdmitsFlowSurfaceDrawing`, `SimpleGraph.admitsFlowSurfaceDrawing_def`,
  `SimpleGraph.admitsFlowSurfaceDrawing_iff`,
  `SimpleGraph.admitsFlowSurfaceDrawing_of_card_le_four`,
  `SimpleGraph.AdmitsFlowSurfaceDrawing.induce`,
  `SimpleGraph.con2LowerBoundConst`, `SimpleGraph.con2LowerBoundConst_pos`,
  `SimpleGraph.sq_con2LowerBoundConst`,
  `SimpleGraph.exists_choice_offDiag_congestion_le_sq_flowCongestionTwo`,
  `SimpleGraph.AdmitsFlowSurfaceDrawing.flowCongestionTwo_ge_of_genus_zero`,
  `SimpleGraph.AdmitsFlowSurfaceDrawing.flowCongestionTwo_ge_div_sqrt_genus_of_pos`,
  `SimpleGraph.AdmitsFlowSurfaceDrawing.flowCongestionTwo_ge_div_sqrt_genus_add_one`,
  `SimpleGraph.AdmitsFlowSurfaceDrawing.flowCongestionTwo_ge_of_max_le`,
  `SimpleGraph.AdmitsFlowSurfaceDrawing.exists_weight_lambdaRatio_ge_of_genus_zero`,
  `SimpleGraph.AdmitsFlowSurfaceDrawing.exists_weight_lambdaRatio_ge_div_sqrt_genus_of_pos`,
  `SimpleGraph.AdmitsFlowSurfaceDrawing.exists_weight_lambdaRatio_ge_div_sqrt_genus_add_one`,
  `SimpleGraph.exists_admitsFlowSurfaceDrawing_and_not_fin5`.
-/

@[expose] public section

open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Unconditional Combinatorial Euler Edge Bound -/

section EulerEdgeBound

open Equiv Equiv.Perm MulAction TauCeti

private lemma zpow_apply_eq_self' {α : Type*} (σ : Perm α) {x : α} (hx : σ x = x) (k : ℤ) :
    (σ ^ k) x = x := by
  refine Int.induction_on k rfl (fun _ ih ↦ by rw [zpow_add, zpow_one, Perm.mul_apply, hx, ih]) ?_
  intro _ ih
  have hinv : σ⁻¹ x = x := by simpa [Perm.coe_inv] using congrArg σ.symm hx.symm
  rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Perm.mul_apply, hinv, ih]

private lemma three_mul_orbitCount_le_card' {α : Type*} [Fintype α] {φ : Perm α}
    (h1 : ∀ x : α, φ x ≠ x) (h2 : ∀ x : α, φ (φ x) ≠ x) :
    3 * orbitCount φ ≤ Fintype.card α := by
  let Q := Quotient (SameCycle.setoid φ)
  let g : Q × Fin 3 → α := fun ⟨q, i⟩ ↦
    match i with | ⟨0, _⟩ => q.out | ⟨1, _⟩ => φ q.out | ⟨2, _⟩ => φ (φ q.out)
  have hmk : ∀ q : Q, ∀ i : Fin 3, Quotient.mk (SameCycle.setoid φ) (g (q, i)) = q := by
    intro q ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact Quotient.out_eq q
    | 1, _ =>
      exact (Quotient.sound (⟨-1, by simp⟩ : φ.SameCycle (φ q.out) q.out)).trans (Quotient.out_eq q)
    | 2, _ =>
      have hsc : φ.SameCycle q.out (φ (φ q.out)) := ⟨2, by rw [zpow_two]; rfl⟩
      exact (Quotient.sound hsc.symm).trans (Quotient.out_eq q)
  have hinj : Function.Injective g := by
    rintro ⟨q₁, ⟨i₁, hi₁⟩⟩ ⟨q₂, ⟨i₂, hi₂⟩⟩ heq
    have hq : q₁ = q₂ := by
      have h1' := hmk q₁ ⟨i₁, hi₁⟩; rw [heq, hmk q₂ ⟨i₂, hi₂⟩] at h1'; exact h1'.symm
    subst hq; refine Prod.ext rfl (Fin.ext ?_)
    match i₁, hi₁, i₂, hi₂ with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => rfl
    | 0, _, 1, _ => exact (h1 q₁.out heq.symm).elim
    | 1, _, 0, _ => exact (h1 q₁.out heq).elim
    | 0, _, 2, _ => exact (h2 q₁.out heq.symm).elim
    | 2, _, 0, _ => exact (h2 q₁.out heq).elim
    | 1, _, 2, _ => exact (h1 q₁.out (φ.injective heq.symm)).elim
    | 2, _, 1, _ => exact (h1 q₁.out (φ.injective heq)).elim
  have hle := Nat.card_le_card_of_injective g hinj
  rw [Nat.card_prod, ← orbitCount_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin] at hle
  omega

private lemma card_dart_eq_two_mul_card_edgeFinset {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] [Fintype H.Dart] :
    Fintype.card H.Dart = 2 * H.edgeFinset.card := by
  classical
  have h1 : Fintype.card H.Dart = ∑ v : V, H.degree v := by
    let e : H.Dart ≃ Σ v : V, H.neighborSet v :=
      ⟨fun d ↦ ⟨d.fst, ⟨d.snd, d.adj⟩⟩, fun p ↦ ⟨(p.1, p.2.val), p.2.property⟩,
        fun d ↦ Dart.ext _ _ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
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

private lemma card_edgeFinset_add_six_le_of_two_le_degree {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hV : 1 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 2 ≤ H.degree v) :
    H.edgeFinset.card + 6 ≤ 3 * Fintype.card V + 6 * H.graphGenus := by
  classical
  let _ : Fintype H.Dart := Fintype.ofFinite H.Dart
  obtain ⟨ρ, hρ, hgen⟩ := exists_isGraphRotation_rotationGenus_eq_graphGenus H
  have hcard_dart : Fintype.card H.Dart = 2 * H.edgeFinset.card :=
    card_dart_eq_two_mul_card_edgeFinset H
  have hedge : involutionEdgeCount (dartSymmPerm H) = H.edgeFinset.card := by
    have h := two_mul_involutionEdgeCount_of_isPerfectMatching (isPerfectMatching_dartSymmPerm H)
    omega
  have hvert : orbitCount ρ = Fintype.card V :=
    orbitCount_isGraphRotation_of_one_le_degree (fun v ↦ by have := hdeg v; omega) hρ
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp
    (by rw [card_neighborFinset_eq_degree]; have := hdeg v₀; omega : 0 < (H.neighborFinset v₀).card)
  have hcomp_pos :
      1 ≤ Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, dartSymmPerm H}) H.Dart) :=
    Nat.pos_of_ne_zero (Nat.card_ne_zero.mpr
      ⟨⟨Quotient.mk'' ⟨(v₀, w₀), (mem_neighborFinset H v₀ w₀).mp hw₀⟩⟩, inferInstance⟩)
  have hρ_ne : ∀ d : H.Dart, ρ d ≠ d := fun d hfix ↦ by
    obtain ⟨w, hw, hws⟩ := Finset.exists_mem_ne
      (by rw [card_neighborFinset_eq_degree]; have := hdeg d.fst; omega :
        1 < (H.neighborFinset d.fst).card) d.snd
    let d' : H.Dart := ⟨(d.fst, w), (mem_neighborFinset H d.fst w).mp hw⟩
    obtain ⟨k, hk⟩ := (hρ d d').mpr rfl
    have heq := (zpow_apply_eq_self' ρ hfix k).symm.trans hk
    exact hws (congrArg (fun x : H.Dart ↦ x.snd) heq).symm
  let φ : Perm H.Dart := dartSymmPerm H * ρ
  have hφ1 : ∀ d : H.Dart, φ d ≠ d := fun d heq ↦
    (ρ d).adj.ne ((hρ.fst_apply d).trans ((congrArg (fun x : H.Dart ↦ x.fst) heq).symm))
  have hφ2 : ∀ d : H.Dart, φ (φ d) ≠ d := fun d heq ↦ by
    have hρφ : ρ (φ d) = d.symm := by
      simpa [φ, dartSymmPerm_apply] using congrArg (dartSymmPerm H) heq
    have hsnd : (ρ d).snd = d.snd := by
      have h1 := hρ.fst_apply (φ d); rw [hρφ] at h1; exact h1.symm
    exact hρ_ne d (Dart.ext _ _ (Prod.ext (hρ.fst_apply d) hsnd))
  have hface : 3 * orbitCount φ ≤ 2 * H.edgeFinset.card := by
    rw [← hcard_dart]; exact three_mul_orbitCount_le_card' hφ1 hφ2
  have htwo := two_mul_rotationGenus H ρ
  rw [hgen, dartEulerChar_def, hvert, hedge] at htwo
  change 2 * (H.graphGenus : ℤ) =
    2 * (Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, dartSymmPerm H}) H.Dart) : ℤ) -
      ((Fintype.card V : ℤ) - (H.edgeFinset.card : ℤ) + (orbitCount φ : ℤ)) at htwo
  omega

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

private lemma card_edgeFinset_add_six_le_of_graphGenus_aux :
    ∀ n : ℕ, 3 ≤ n → ∀ (V : Type*) [Fintype V] (H : SimpleGraph V)
      [DecidableRel H.Adj], Fintype.card V = n →
      H.edgeFinset.card + 6 ≤ 3 * Fintype.card V + 6 * H.graphGenus := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn V _ H _ hcard
    classical
    by_cases h3 : n = 3
    · have hle : H.edgeFinset.card ≤ (⊤ : SimpleGraph V).edgeFinset.card :=
        Finset.card_le_card (edgeFinset_mono le_top)
      rw [card_edgeFinset_top_eq_card_choose_two, hcard, h3] at hle
      have hchoose : Nat.choose 3 2 = 3 := by decide
      omega
    · by_cases hdeg : ∀ v : V, 2 ≤ H.degree v
      · exact card_edgeFinset_add_six_le_of_two_le_degree (by omega) hdeg
      · push Not at hdeg; obtain ⟨v, hv⟩ := hdeg
        let V' := {x : V // x ≠ v}; let H' : SimpleGraph V' := H.induce {x : V | x ≠ v}
        have hcard' : Fintype.card V' = n - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
        have hih := ih (n - 1) (by omega) (by omega) V' H' hcard'
        have hgen : H'.graphGenus ≤ H.graphGenus := (isMinor_induce H {x : V | x ≠ v}).graphGenus_le
        have hedge : H.edgeFinset.card ≤ H'.edgeFinset.card + H.degree v :=
          card_edgeFinset_le_induce_compl_add_degree H v
        omega

/-- **Unconditional combinatorial Euler edge bound (cleared subtraction)**: every finite simple
graph `H` on at least $3$ vertices satisfies $|E(H)| + 6 \le 3|V| + 6\,\mathrm{graphGenus}(H)$. -/
theorem card_edgeFinset_add_six_le_of_graphGenus {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hV : 3 ≤ Fintype.card V) :
    H.edgeFinset.card + 6 ≤ 3 * Fintype.card V + 6 * H.graphGenus :=
  card_edgeFinset_add_six_le_of_graphGenus_aux (Fintype.card V) hV V H rfl

/-- **Unconditional combinatorial Euler edge bound**: every finite simple graph `H` on at least $3$
vertices satisfies $|E(H)| \le 3|V| - 6 + 6\,\mathrm{graphGenus}(H)$. -/
theorem card_edgeFinset_le_of_graphGenus {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hV : 3 ≤ Fintype.card V) :
    H.edgeFinset.card ≤ 3 * Fintype.card V - 6 + 6 * H.graphGenus := by
  have h := card_edgeFinset_add_six_le_of_graphGenus H hV; omega

/-- **Global combinatorial Euler edge bound (all vertex counts)**: for every finite simple graph
`H` (with no lower bound on $|V|$), $|E(H)| \le 3|V| + 6\,\mathrm{graphGenus}(H)$. -/
theorem card_edgeFinset_le_three_mul_card_add_six_mul_graphGenus {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    H.edgeFinset.card ≤ 3 * Fintype.card V + 6 * H.graphGenus := by
  classical
  by_cases hV : 3 ≤ Fintype.card V
  · have h := card_edgeFinset_add_six_le_of_graphGenus H hV; omega
  · have hle : H.edgeFinset.card ≤ (⊤ : SimpleGraph V).edgeFinset.card :=
      Finset.card_le_card (edgeFinset_mono le_top)
    rw [card_edgeFinset_top_eq_card_choose_two] at hle
    rcases (by omega : Fintype.card V = 0 ∨ Fintype.card V = 1 ∨ Fintype.card V = 2) with h | h | h
    · rw [h] at hle ⊢; change H.edgeFinset.card ≤ 0 at hle; omega
    · rw [h] at hle ⊢; change H.edgeFinset.card ≤ 0 at hle; omega
    · rw [h] at hle ⊢; change H.edgeFinset.card ≤ 1 at hle; omega

end EulerEdgeBound

/-! ### 2. Abstract Surface Drawings and the ACNS Crossing Lemma -/

section SurfaceDrawings

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A combinatorial **surface drawing** of a finite simple graph `H` on an orientable surface of
genus `g`: a finite set `crossings` of unordered pairs of distinct, vertex-disjoint edges of `H`,
together with an uncrossed spanning subgraph of genus at most `g` on every induced vertex subset
`S : Finset V` obtained by deleting at most one edge per induced crossing in `S`. -/
structure SurfaceDrawing (H : SimpleGraph V) [DecidableRel H.Adj] (g : ℕ) where
  /-- The unordered pairs of distinct, vertex-disjoint edges of `H` that cross in the drawing. -/
  crossings : Finset (Sym2 H.edgeFinset)
  /-- Every crossing pair consists of two distinct, vertex-disjoint edges of `H`. -/
  crossings_disjoint : ∀ c ∈ crossings, ∃ e₁ e₂ : H.edgeFinset,
    c = s(e₁, e₂) ∧ e₁ ≠ e₂ ∧ ∀ x : V, x ∈ e₁.val → x ∉ e₂.val
  /-- For every subset `S : Finset V`, a crossing-free spanning subgraph of `H.induce S`. -/
  uncrossedSubgraph : ∀ S : Finset V, SimpleGraph S
  /-- Each uncrossed subgraph is a spanning subgraph of `H.induce S`. -/
  uncrossedSubgraph_le : ∀ S : Finset V, uncrossedSubgraph S ≤ H.induce S
  /-- Each uncrossed subgraph has orientable genus at most `g`. -/
  graphGenus_uncrossedSubgraph_le : ∀ S : Finset V, (uncrossedSubgraph S).graphGenus ≤ g
  /-- On every subset `S`, the number of deleted edges is at most the number of crossings whose
  both edges have all endpoints inside `S`. -/
  card_sdiff_le_inducedCrossings : ∀ S : Finset V,
    Nat.card ↑((H.induce S).edgeSet \ (uncrossedSubgraph S).edgeSet) ≤
      (crossings.filter fun c ↦ ∀ e : H.edgeFinset, e ∈ c → ∀ x : V, x ∈ e.val → x ∈ S).card

namespace SurfaceDrawing

/-- The crossings of `D` whose both edges have all endpoints in `S : Finset V`. -/
def inducedCrossings {H : SimpleGraph V} [DecidableRel H.Adj] {g : ℕ}
    (D : SurfaceDrawing H g) (S : Finset V) : Finset (Sym2 H.edgeFinset) :=
  D.crossings.filter fun c ↦ ∀ e : H.edgeFinset, e ∈ c → ∀ x : V, x ∈ e.val → x ∈ S

lemma inducedCrossings_def {H : SimpleGraph V} [DecidableRel H.Adj] {g : ℕ}
    (D : SurfaceDrawing H g) (S : Finset V) :
    D.inducedCrossings S =
      D.crossings.filter fun c ↦ ∀ e : H.edgeFinset, e ∈ c → ∀ x : V, x ∈ e.val → x ∈ S := rfl

@[simp, grind =]
lemma mem_inducedCrossings_iff {H : SimpleGraph V} [DecidableRel H.Adj] {g : ℕ}
    (D : SurfaceDrawing H g) (S : Finset V) {c : Sym2 H.edgeFinset} :
    c ∈ D.inducedCrossings S ↔
      c ∈ D.crossings ∧ ∀ e : H.edgeFinset, e ∈ c → ∀ x : V, x ∈ e.val → x ∈ S := by
  simp [inducedCrossings_def]

@[simp, grind =]
lemma inducedCrossings_univ {H : SimpleGraph V} [DecidableRel H.Adj] {g : ℕ}
    (D : SurfaceDrawing H g) : D.inducedCrossings Finset.univ = D.crossings := by
  ext c; simp

/-- Every finite simple graph `H` of orientable genus at most `g` admits a crossing-free
`SurfaceDrawing H g`. -/
def ofGraphGenusLe {H : SimpleGraph V} [DecidableRel H.Adj] {g : ℕ} (hg : H.graphGenus ≤ g) :
    SurfaceDrawing H g where
  crossings := ∅
  crossings_disjoint := fun _ hc ↦ (Finset.notMem_empty _ hc).elim
  uncrossedSubgraph := fun S ↦ H.induce S
  uncrossedSubgraph_le := fun _ ↦ le_rfl
  graphGenus_uncrossedSubgraph_le := fun S ↦ (isMinor_induce H S).graphGenus_le.trans hg
  card_sdiff_le_inducedCrossings := fun S ↦ by simp

@[simp, grind =]
lemma ofGraphGenusLe_crossings {H : SimpleGraph V} [DecidableRel H.Adj] {g : ℕ}
    (hg : H.graphGenus ≤ g) : (ofGraphGenusLe hg).crossings = ∅ := rfl

@[simp, grind =]
lemma ofGraphGenusLe_uncrossedSubgraph {H : SimpleGraph V} [DecidableRel H.Adj] {g : ℕ}
    (hg : H.graphGenus ≤ g) (S : Finset V) :
    (ofGraphGenusLe hg).uncrossedSubgraph S = H.induce S := rfl

private lemma natCard_sdiff_edgeSet_eq_card_sdiff {W : Type*} [Fintype W] [DecidableEq W]
    (G H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    Nat.card ↑(G.edgeSet \ H.edgeSet) = (G.edgeFinset \ H.edgeFinset).card := by
  classical
  have hset : (G.edgeSet \ H.edgeSet : Set (Sym2 W)) = ↑(G.edgeFinset \ H.edgeFinset) := by
    ext e; simp
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private lemma natCard_sdiff_edgeSet_eq_of_equiv {W₁ W₂ : Type*}
    {G₁ H₁ : SimpleGraph W₁} {G₂ H₂ : SimpleGraph W₂}
    (e : W₁ ≃ W₂) (hG : ∀ u v, G₁.Adj u v ↔ G₂.Adj (e u) (e v))
    (hH : ∀ u v, H₁.Adj u v ↔ H₂.Adj (e u) (e v)) :
    Nat.card ↑(G₁.edgeSet \ H₁.edgeSet) = Nat.card ↑(G₂.edgeSet \ H₂.edgeSet) := by
  refine Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨Sym2.map e x, ?_⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨Sym2.map e.symm y, ?_⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by induction x using Sym2.ind with | _ u v => simp)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by induction y using Sym2.ind with | _ u v => simp) }
  · induction x using Sym2.ind with | _ u v =>
    exact ⟨(hG u v).mp hx.1, fun hm ↦ hx.2 ((hH u v).mpr hm)⟩
  · induction y using Sym2.ind with | _ u v =>
    refine ⟨(hG _ _).mpr (by simpa using hy.1), fun hm ↦ hy.2 ?_⟩
    simpa using (hH _ _).mp hm

/-- Restricting a surface drawing `D : SurfaceDrawing H g` to an induced subgraph `H.induce T`
for `T : Finset V`. -/
noncomputable def induce {H : SimpleGraph V} [DecidableRel H.Adj] {g : ℕ}
    (D : SurfaceDrawing H g) (T : Finset V) : SurfaceDrawing (H.induce T) g := by
  classical
  let mapE : (H.induce T).edgeFinset ↪ H.edgeFinset :=
    ⟨fun e ↦ ⟨Sym2.map Subtype.val e.val, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with | _ a b =>
        have hadj : H.Adj a.val b.val := mem_edgeFinset.mp he
        exact mem_edgeFinset.mpr hadj⟩,
      fun e₁ e₂ h ↦ Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))⟩
  let mapC : Sym2 (H.induce T).edgeFinset ↪ Sym2 H.edgeFinset := mapE.sym2Map
  let crT : Finset (Sym2 (H.induce T).edgeFinset) := Finset.univ.filter fun c ↦ mapC c ∈ D.crossings
  let equivS : ∀ S : Finset T, S ≃ (S.image Subtype.val : Finset V) := fun S ↦
    { toFun := fun x ↦ ⟨x.val.val, Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩⟩
      invFun := fun y ↦
        have hy := Finset.mem_image.mp y.property
        ⟨hy.choose, hy.choose_spec.1⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Subtype.ext
        (Finset.mem_image.mp (Finset.mem_image.mpr ⟨x, hx, rfl⟩)).choose_spec.2)
      right_inv := fun ⟨_, hy⟩ ↦ Subtype.ext (Finset.mem_image.mp hy).choose_spec.2 }
  let subS : ∀ S : Finset T, SimpleGraph S := fun S ↦
    (D.uncrossedSubgraph (S.image Subtype.val)).comap (equivS S)
  refine
    { crossings := crT
      crossings_disjoint := fun c hc ↦ ?_
      uncrossedSubgraph := subS
      uncrossedSubgraph_le := fun S _ _ huv ↦ D.uncrossedSubgraph_le (S.image Subtype.val) huv
      graphGenus_uncrossedSubgraph_le := fun S ↦ by
        let iso : subS S ≃g D.uncrossedSubgraph (S.image Subtype.val) :=
          { toEquiv := equivS S, map_rel_iff' := Iff.rfl }
        rw [iso.graphGenus_eq]; exact D.graphGenus_uncrossedSubgraph_le _
      card_sdiff_le_inducedCrossings := fun S ↦ ?_ }
  · have hmem : mapC c ∈ D.crossings := (Finset.mem_filter.mp hc).2
    induction c using Sym2.ind with | _ e₁ e₂ =>
    obtain ⟨f₁, f₂, hfeq, hfne, hfdisj⟩ := D.crossings_disjoint _ hmem
    have hpair : s(mapE e₁, mapE e₂) = s(f₁, f₂) := hfeq
    refine ⟨e₁, e₂, rfl, fun heq ↦ ?_, fun x hx₁ hx₂ ↦ ?_⟩
    · subst heq
      rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hfne (h1.symm.trans h2)
      · exact hfne (h2.symm.trans h1)
    · have h1' : (x : V) ∈ (mapE e₁).val := Sym2.mem_map.mpr ⟨x, hx₁, rfl⟩
      have h2' : (x : V) ∈ (mapE e₂).val := Sym2.mem_map.mpr ⟨x, hx₂, rfl⟩
      rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at h1'; rw [h2] at h2'; exact hfdisj x.val h1' h2'
      · rw [h1] at h1'; rw [h2] at h2'; exact hfdisj x.val h2' h1'
  · let eqDiff :
        ↑(((H.induce T).induce S).edgeSet \ (subS S).edgeSet) ≃
        ↑((H.induce (S.image Subtype.val)).edgeSet \
          (D.uncrossedSubgraph (S.image Subtype.val)).edgeSet) :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨Sym2.map (equivS S) x, by
          induction x using Sym2.ind with | _ u v => exact hx⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨Sym2.map (equivS S).symm y, by
          induction y using Sym2.ind with | _ u v =>
          have hu : ((equivS S).symm u).val.val = u.val :=
            congrArg Subtype.val ((equivS S).apply_symm_apply u)
          have hv : ((equivS S).symm v).val.val = v.val :=
            congrArg Subtype.val ((equivS S).apply_symm_apply v)
          refine ⟨by change H.Adj ((equivS S).symm u).val.val ((equivS S).symm v).val.val
                     rw [hu, hv]; exact hy.1, fun hm ↦ hy.2 ?_⟩
          change (D.uncrossedSubgraph (S.image Subtype.val)).Adj
            (equivS S ((equivS S).symm u)) (equivS S ((equivS S).symm v)) at hm
          simpa using hm⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by
          induction x using Sym2.ind with | _ u v => simp)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by
          induction y using Sym2.ind with | _ u v => simp) }
    refine (Nat.card_congr eqDiff).le.trans
      ((D.card_sdiff_le_inducedCrossings (S.image Subtype.val)).trans ?_)
    let lhs := D.crossings.filter fun c ↦
      ∀ e : H.edgeFinset, e ∈ c → ∀ x : V, x ∈ e.val → x ∈ S.image Subtype.val
    let rhs := crT.filter fun c ↦
      ∀ e : (H.induce T).edgeFinset, e ∈ c → ∀ x : T, x ∈ e.val → x ∈ S
    have hsub_map : lhs ⊆ rhs.map mapC := by
      intro c hc; have hcf := Finset.mem_filter.mp hc
      induction c using Sym2.ind with | _ f₁ f₂ =>
      have hlift : ∀ f : H.edgeFinset, (∀ x : V, x ∈ f.val → x ∈ S.image Subtype.val) →
          ∃ e : (H.induce T).edgeFinset, mapE e = f ∧ ∀ x : T, x ∈ e.val → x ∈ S := by
        intro ⟨f, hf⟩ hfin; induction f using Sym2.ind with | _ a b =>
        obtain ⟨a', ha'S, rfl⟩ := Finset.mem_image.mp (hfin a (Sym2.mem_mk_left _ _))
        obtain ⟨b', hb'S, rfl⟩ := Finset.mem_image.mp (hfin b (Sym2.mem_mk_right _ _))
        have hadj : H.Adj a'.val b'.val := mem_edgeFinset.mp hf
        refine ⟨⟨s(a', b'), mem_edgeFinset.mpr hadj⟩, rfl, fun x hx ↦ ?_⟩
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
      obtain ⟨e₁, he₁, he₁S⟩ := hlift f₁ fun x hx ↦ hcf.2 f₁ (Sym2.mem_mk_left _ _) x hx
      obtain ⟨e₂, he₂, he₂S⟩ := hlift f₂ fun x hx ↦ hcf.2 f₂ (Sym2.mem_mk_right _ _) x hx
      refine Finset.mem_map.mpr ⟨s(e₁, e₂), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa [mapC, he₁, he₂] using hcf.1⟩,
          fun e he x hx ↦ by
            rcases Sym2.mem_iff.mp he with rfl | rfl; exacts [he₁S x hx, he₂S x hx]⟩,
        by simp [mapC, he₁, he₂]⟩
    exact (Finset.card_le_card hsub_map).trans (Finset.card_map _).le

/-- Induced-subgraph Euler crossing bound on any vertex subset `S : Finset V`:
`|E(H[S])| ≤ |inducedCrossings(D, S)| + 3|S| + 6g`. -/
lemma card_edgeFinset_induce_le_inducedCrossings_add {H : SimpleGraph V} [DecidableRel H.Adj]
    {g : ℕ} (D : SurfaceDrawing H g) (S : Finset V) :
    (H.induce S).edgeFinset.card ≤ (D.inducedCrossings S).card + 3 * S.card + 6 * g := by
  classical
  have hsdiff := D.card_sdiff_le_inducedCrossings S
  rw [natCard_sdiff_edgeSet_eq_card_sdiff] at hsdiff
  have hcard_sdiff := Finset.card_sdiff_of_subset (edgeFinset_mono (D.uncrossedSubgraph_le S))
  have heuler := card_edgeFinset_le_three_mul_card_add_six_mul_graphGenus (D.uncrossedSubgraph S)
  rw [Fintype.card_coe S] at heuler
  have hgen := D.graphGenus_uncrossedSubgraph_le S
  have hcr : (D.inducedCrossings S).card =
      (D.crossings.filter fun c ↦ ∀ e : H.edgeFinset, e ∈ c → ∀ x : V, x ∈ e.val →
          x ∈ S).card := rfl
  omega

private lemma card_edgeFinset_induce_univ {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] :
    (H.induce (Finset.univ : Finset W)).edgeFinset.card = H.edgeFinset.card :=
  Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e)
    (fun e he ↦ by
      induction e using Sym2.ind with | _ a b =>
      have hadj : H.Adj a.val b.val := mem_edgeFinset.mp he
      exact mem_edgeFinset.mpr hadj)
    (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h)
    (fun e he ↦ by
      induction e using Sym2.ind with | _ a b =>
      have hadj : H.Adj a b := mem_edgeFinset.mp he
      exact ⟨s(⟨a, Finset.mem_univ _⟩, ⟨b, Finset.mem_univ _⟩), mem_edgeFinset.mpr hadj, rfl⟩)

/-- Elementary genus-$g$ Euler crossing bound on all vertices:
$|E(H)| \le |\mathrm{crossings}(D)| + 3|V| + 6g$. -/
theorem card_edgeFinset_le_crossings_add {H : SimpleGraph V} [DecidableRel H.Adj]
    {g : ℕ} (D : SurfaceDrawing H g) :
    H.edgeFinset.card ≤ D.crossings.card + 3 * Fintype.card V + 6 * g := by
  have h := D.card_edgeFinset_induce_le_inducedCrossings_add Finset.univ
  rw [D.inducedCrossings_univ, Finset.card_univ, card_edgeFinset_induce_univ] at h
  exact h

/-- Elementary genus-$g$ Euler crossing bound with the $-6$ term when $|V| \ge 3$:
$|E(H)| + 6 \le |\mathrm{crossings}(D)| + 3|V| + 6g$. -/
theorem card_edgeFinset_add_six_le_crossings_add {H : SimpleGraph V} [DecidableRel H.Adj]
    {g : ℕ} (D : SurfaceDrawing H g) (hV : 3 ≤ Fintype.card V) :
    H.edgeFinset.card + 6 ≤ D.crossings.card + 3 * Fintype.card V + 6 * g := by
  classical
  have hsdiff := D.card_sdiff_le_inducedCrossings Finset.univ
  rw [natCard_sdiff_edgeSet_eq_card_sdiff] at hsdiff
  have hcard_sdiff :=
    Finset.card_sdiff_of_subset (edgeFinset_mono (D.uncrossedSubgraph_le Finset.univ))
  have hS : Fintype.card (Finset.univ : Finset V) = Fintype.card V := by
    rw [Fintype.card_coe, Finset.card_univ]
  have heuler := card_edgeFinset_add_six_le_of_graphGenus (D.uncrossedSubgraph Finset.univ)
    (by omega)
  rw [hS] at heuler
  have hgen := D.graphGenus_uncrossedSubgraph_le Finset.univ
  have heq := card_edgeFinset_induce_univ H
  have hcr : (D.crossings.filter fun c ↦
      ∀ e : H.edgeFinset, e ∈ c → ∀ x : V, x ∈ e.val → x ∈ (Finset.univ : Finset V)).card =
      D.crossings.card := by
    simp
  omega

private lemma bernoulli_powerset_sum_eq_one {W : Type*} (U : Finset W) (p : ℝ) :
    (∑ S ∈ U.powerset, p ^ S.card * (1 - p) ^ (U.card - S.card)) = 1 := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hcardU : (insert a U).card = U.card + 1 := Finset.card_insert_of_notMem ha
      have hleft :
          (∑ S ∈ U.powerset, p ^ S.card * (1 - p) ^ ((insert a U).card - S.card)) =
            (1 - p) * ∑ S ∈ U.powerset, p ^ S.card * (1 - p) ^ (U.card - S.card) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hle : S.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        rw [hcardU, show U.card + 1 - S.card = (U.card - S.card) + 1 by omega, pow_succ]; ring
      have hright :
          (∑ S ∈ U.powerset.image (insert a),
            p ^ S.card * (1 - p) ^ ((insert a U).card - S.card)) =
            p * ∑ S ∈ U.powerset, p ^ S.card * (1 - p) ^ (U.card - S.card) := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun S hS ↦ ?_
          have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
          rw [Finset.card_insert_of_notMem haS, hcardU,
            show U.card + 1 - (S.card + 1) = U.card - S.card by omega, pow_succ]; ring
        · intro S₁ hS₁ S₂ hS₂ heq
          have h1' : a ∉ S₁ := fun h ↦ ha (Finset.mem_powerset.mp hS₁ h)
          have h2' : a ∉ S₂ := fun h ↦ ha (Finset.mem_powerset.mp hS₂ h)
          have h := congrArg (fun T ↦ T.erase a) heq
          simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using h
      rw [hleft, hright, ih]; ring
    · rw [Finset.disjoint_left]; intro S hS₁ hS₂
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS₂
      exact ha (Finset.mem_powerset.mp hS₁ (Finset.mem_insert_self a T))

private lemma bernoulli_sum_subset (A : Finset V) (p : ℝ) :
    (∑ S : Finset V, if A ⊆ S then p ^ S.card * (1 - p) ^ (Fintype.card V - S.card) else 0) =
      p ^ A.card := by
  let U : Finset V := Finset.univ \ A
  rw [← Finset.sum_filter]
  have hbij : (∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ A ⊆ S),
        p ^ S.card * (1 - p) ^ (Fintype.card V - S.card)) =
      ∑ T ∈ U.powerset, p ^ A.card * (p ^ T.card * (1 - p) ^ (U.card - T.card)) := by
    refine Finset.sum_bij (fun S _ ↦ S \ A) (fun S _ ↦ ?_) (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_)
      (fun T hT ↦ ?_) (fun S hS ↦ ?_)
    · rw [Finset.mem_powerset]; intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
    · rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₁).2,
        ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₂).2, heq]
    · refine ⟨T ∪ A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩,
        Finset.union_sdiff_cancel_right (Finset.disjoint_left.mpr fun x hxT hxA ↦
          (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT hxT)).2 hxA)⟩
    · have hcardS : S.card = A.card + (S \ A).card := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.mem_filter.mp hS).2; omega
      have hcardU : U.card = Fintype.card V - A.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
      have hsub_eq : Fintype.card V - A.card - (S \ A).card =
          Fintype.card V - (A.card + (S \ A).card) := by omega
      rw [hcardS, pow_add, hcardU, hsub_eq]; ring
  rw [hbij, ← Finset.mul_sum, bernoulli_powerset_sum_eq_one U p, mul_one]

/-- **Probabilistic genus-$g$ crossing inequality**: for any surface drawing
`D : SurfaceDrawing H g` and sampling probability `p ∈ [0, 1]`,
$p^2 |E(H)| \le p^4 |\mathrm{crossings}(D)| + 3 p |V| + 6 g$. -/
theorem probabilistic_crossing_ineq {H : SimpleGraph V} [DecidableRel H.Adj] {g : ℕ}
    (D : SurfaceDrawing H g) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ 2 * (H.edgeFinset.card : ℝ) ≤
      p ^ 4 * (D.crossings.card : ℝ) + 3 * p * (Fintype.card V : ℝ) + 6 * (g : ℝ) := by
  let w : Finset V → ℝ := fun S ↦ p ^ S.card * (1 - p) ^ (Fintype.card V - S.card)
  have hw_nn : ∀ S : Finset V, 0 ≤ w S := fun S ↦
    mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  have hw_sum : ∑ S : Finset V, w S = 1 := by
    simpa [Finset.powerset_univ] using bernoulli_powerset_sum_eq_one (Finset.univ : Finset V) p
  have hmain : (∑ S : Finset V, w S * ((H.induce S).edgeFinset.card : ℝ)) ≤
      (∑ S : Finset V, w S * ((D.inducedCrossings S).card : ℝ)) +
        3 * (∑ S : Finset V, w S * (S.card : ℝ)) + 6 * (g : ℝ) := by
    calc (∑ S : Finset V, w S * ((H.induce S).edgeFinset.card : ℝ))
      _ ≤ ∑ S : Finset V,
            w S * (((D.inducedCrossings S).card : ℝ) + 3 * (S.card : ℝ) + 6 * (g : ℝ)) :=
          Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left
            (by exact_mod_cast D.card_edgeFinset_induce_le_inducedCrossings_add S) (hw_nn S)
      _ = (∑ S : Finset V, w S * ((D.inducedCrossings S).card : ℝ)) +
            3 * (∑ S : Finset V, w S * (S.card : ℝ)) + 6 * (g : ℝ) * (∑ S : Finset V, w S) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · congr 1
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [hw_sum, mul_one]
  have hexp_V : (∑ S : Finset V, w S * (S.card : ℝ)) = p * (Fintype.card V : ℝ) := by
    calc (∑ S : Finset V, w S * (S.card : ℝ))
      _ = ∑ S : Finset V, ∑ v : V, if ({v} : Finset V) ⊆ S then w S else 0 :=
          Finset.sum_congr rfl fun S _ ↦ by
            rw [← Finset.sum_filter,
              show Finset.univ.filter (fun v : V ↦ ({v} : Finset V) ⊆ S) = S by ext v; simp,
              Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ v : V, ∑ S : Finset V, if ({v} : Finset V) ⊆ S then w S else 0 := Finset.sum_comm
      _ = ∑ _v : V, p := Finset.sum_congr rfl fun v _ ↦ by
          simpa using bernoulli_sum_subset ({v} : Finset V) p
      _ = p * (Fintype.card V : ℝ) := by simp [mul_comm]
  have hexp_E : (∑ S : Finset V, w S * ((H.induce S).edgeFinset.card : ℝ)) =
      p ^ 2 * (H.edgeFinset.card : ℝ) := by
    have hcard_ind : ∀ S : Finset V,
        (H.induce S).edgeFinset.card = (H.edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card := fun S ↦
      Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) (fun e he ↦ by
          induction e using Sym2.ind with | _ a b =>
          have hadj : H.Adj a.val b.val := mem_edgeFinset.mp he
          refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hadj, fun x hx ↦ ?_⟩
          rw [Sym2.mem_toFinset] at hx
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> exact Subtype.coe_prop _)
        (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) (fun e he ↦ by
          have hf := Finset.mem_filter.mp he; induction e using Sym2.ind with | _ a b =>
          have hadj : H.Adj a b := mem_edgeFinset.mp hf.1
          exact ⟨s(⟨a, hf.2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))⟩,
            ⟨b, hf.2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))⟩),
            mem_edgeFinset.mpr hadj, rfl⟩)
    calc (∑ S : Finset V, w S * ((H.induce S).edgeFinset.card : ℝ))
      _ = ∑ S : Finset V, ∑ e ∈ H.edgeFinset, if e.toFinset ⊆ S then w S else 0 :=
          Finset.sum_congr rfl fun S _ ↦ by
            rw [hcard_ind S, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ e ∈ H.edgeFinset, ∑ S : Finset V, if e.toFinset ⊆ S then w S else 0 := Finset.sum_comm
      _ = ∑ e ∈ H.edgeFinset, p ^ 2 := Finset.sum_congr rfl fun e he ↦ by
          rw [bernoulli_sum_subset e.toFinset p,
            Sym2.card_toFinset_of_not_isDiag e (H.not_isDiag_of_mem_edgeFinset he)]
      _ = p ^ 2 * (H.edgeFinset.card : ℝ) := by simp [mul_comm]
  have hexp_C : (∑ S : Finset V, w S * ((D.inducedCrossings S).card : ℝ)) =
      p ^ 4 * (D.crossings.card : ℝ) := by
    let verts : Sym2 H.edgeFinset → Finset V := fun c ↦ c.out.1.val.toFinset ∪ c.out.2.val.toFinset
    have hverts_sub : ∀ c ∈ D.crossings, ∀ S : Finset V,
        (∀ e : H.edgeFinset, e ∈ c → ∀ x : V, x ∈ e.val → x ∈ S) ↔ verts c ⊆ S := fun c _ S ↦ by
      have hc_eq : s(c.out.1, c.out.2) = c := Sym2.mk_fst_out_snd_out c
      refine ⟨fun h x hx ↦ ?_, fun h e he x hx ↦ ?_⟩
      · rw [Finset.mem_union, Sym2.mem_toFinset, Sym2.mem_toFinset] at hx
        rcases hx with h1 | h2
        · have hm1 : c.out.1 ∈ c := by
            have hmem : c.out.1 ∈ s(c.out.1, c.out.2) := Sym2.mem_mk_left _ _
            rwa [hc_eq] at hmem
          exact h c.out.1 hm1 x h1
        · have hm2 : c.out.2 ∈ c := by
            have hmem : c.out.2 ∈ s(c.out.1, c.out.2) := Sym2.mem_mk_right _ _
            rwa [hc_eq] at hmem
          exact h c.out.2 hm2 x h2
      · rw [← hc_eq, Sym2.mem_iff] at he
        rcases he with rfl | rfl
        · exact h (Finset.mem_union_left _ (Sym2.mem_toFinset.mpr hx))
        · exact h (Finset.mem_union_right _ (Sym2.mem_toFinset.mpr hx))
    have hverts_card : ∀ c ∈ D.crossings, (verts c).card = 4 := fun c hc ↦ by
      obtain ⟨e₁, e₂, hceq, _, hdisj⟩ := D.crossings_disjoint c hc
      have hpair : s(c.out.1, c.out.2) = s(e₁, e₂) := (Sym2.mk_fst_out_snd_out c).trans hceq
      have hdisj_out : Disjoint c.out.1.val.toFinset c.out.2.val.toFinset := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Sym2.mem_toFinset] at hx1 hx2
        rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1] at hx1; rw [h2] at hx2; exact hdisj x hx1 hx2
        · rw [h1] at hx1; rw [h2] at hx2; exact hdisj x hx2 hx1
      rw [Finset.card_union_of_disjoint hdisj_out,
        Sym2.card_toFinset_of_not_isDiag _ (H.not_isDiag_of_mem_edgeFinset c.out.1.property),
        Sym2.card_toFinset_of_not_isDiag _ (H.not_isDiag_of_mem_edgeFinset c.out.2.property)]
    calc (∑ S : Finset V, w S * ((D.inducedCrossings S).card : ℝ))
      _ = ∑ S : Finset V, ∑ c ∈ D.crossings, if verts c ⊆ S then w S else 0 :=
          Finset.sum_congr rfl fun S _ ↦ by
            rw [inducedCrossings_def, Finset.filter_congr fun c hc ↦ hverts_sub c hc S,
              ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ c ∈ D.crossings, ∑ S : Finset V, if verts c ⊆ S then w S else 0 := Finset.sum_comm
      _ = ∑ c ∈ D.crossings, p ^ 4 := Finset.sum_congr rfl fun c hc ↦ by
          rw [bernoulli_sum_subset (verts c) p, hverts_card c hc]
      _ = p ^ 4 * (D.crossings.card : ℝ) := by simp [mul_comm]
  rw [hexp_E, hexp_C, hexp_V] at hmain; linarith

/-- **Ajtai–Chvátal–Newborn–Szemerédi (ACNS) planar crossing lemma** (sharp constant `1/64`):
if `4 * |V| ≤ |E(H)|`, every planar surface drawing `D : SurfaceDrawing H 0` satisfies
$|E(H)|^3 / (64 |V|^2) \le |\mathrm{crossings}(D)|$. -/
theorem acns_crossing_bound_div_64 {H : SimpleGraph V} [DecidableRel H.Adj]
    (D : SurfaceDrawing H 0) (hm : 4 * Fintype.card V ≤ H.edgeFinset.card) :
    (H.edgeFinset.card : ℝ) ^ 3 / (64 * (Fintype.card V : ℝ) ^ 2) ≤ (D.crossings.card : ℝ) := by
  by_cases hV0 : Fintype.card V = 0; · simp [hV0]
  have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV0)
  have hm_real : 4 * (Fintype.card V : ℝ) ≤ (H.edgeFinset.card : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < H.edgeFinset.card := by linarith
  let p : ℝ := 4 * (Fintype.card V : ℝ) / (H.edgeFinset.card : ℝ)
  have hprob :=
    D.probabilistic_crossing_ineq (by positivity : 0 ≤ p) ((div_le_one hm_pos).mpr hm_real)
  simp only [Nat.cast_zero, mul_zero, add_zero] at hprob
  have h4 : (H.edgeFinset.card : ℝ) ^ 3 / (64 * (Fintype.card V : ℝ) ^ 2) * p ^ 4 =
      p ^ 2 * (H.edgeFinset.card : ℝ) - 3 * p * (Fintype.card V : ℝ) := by
    dsimp only [p]; field_simp [hm_pos.ne', hV_pos.ne']; ring
  exact le_of_mul_le_mul_right (by linarith :
    (H.edgeFinset.card : ℝ) ^ 3 / (64 * (Fintype.card V : ℝ) ^ 2) * p ^ 4 ≤
      (D.crossings.card : ℝ) * p ^ 4) (pow_pos (by positivity : 0 < p) 4)

/-- **ACNS planar crossing lemma** (standard constant `1/100`): if `4 * |V| ≤ |E(H)|`, every planar
surface drawing `D : SurfaceDrawing H 0` satisfies
$|E(H)|^3 / (100 |V|^2) \le |\mathrm{crossings}(D)|$. -/
theorem acns_crossing_bound_div_100 {H : SimpleGraph V} [DecidableRel H.Adj]
    (D : SurfaceDrawing H 0) (hm : 4 * Fintype.card V ≤ H.edgeFinset.card) :
    (H.edgeFinset.card : ℝ) ^ 3 / (100 * (Fintype.card V : ℝ) ^ 2) ≤ (D.crossings.card : ℝ) := by
  refine le_trans ?_ (D.acns_crossing_bound_div_64 hm)
  by_cases hV0 : Fintype.card V = 0; · simp [hV0]
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by
    have : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV0); positivity
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

private lemma two_mul_card_edgeFinset_top_real (hV : 1 ≤ Fintype.card V) :
    (2 : ℝ) * ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  have htwo : 2 * (⊤ : SimpleGraph V).edgeFinset.card = Fintype.card V * (Fintype.card V - 1) := by
    rw [card_edgeFinset_top_eq_card_choose_two, Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (Fintype.card V)).two_dvd
  have h1 : (2 : ℝ) * ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) := by exact_mod_cast htwo
  rw [Nat.cast_sub hV, Nat.cast_one] at h1; exact h1

/-- **Planar complete-graph crossing lower bound**: for any planar surface drawing
`D : SurfaceDrawing ⊤ 0` on `n ≥ 9` vertices, $n^4 / 2000 \le |\mathrm{crossings}(D)|$. -/
theorem completeGraph_planar_crossing_ge (D : SurfaceDrawing (⊤ : SimpleGraph V) 0)
    (hV : 9 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) ^ 4 / 2000 ≤ (D.crossings.card : ℝ) := by
  have hm_cast := two_mul_card_edgeFinset_top_real (V := V) (by omega)
  have hn : (9 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
  have hm_ge : 4 * Fintype.card V ≤ (⊤ : SimpleGraph V).edgeFinset.card := by
    have : (4 * Fintype.card V : ℝ) ≤ ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) := by nlinarith
    exact_mod_cast this
  have hm_lb :
      (2 / 5 : ℝ) * (Fintype.card V : ℝ) ^ 2 ≤ ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) := by
    nlinarith
  have hm3 : ((2 / 5 : ℝ) * (Fintype.card V : ℝ) ^ 2) ^ 3 ≤
      ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hm_lb 3
  refine le_trans ?_ (D.acns_crossing_bound_div_64 hm_ge)
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 64 * (Fintype.card V : ℝ) ^ 2)]
  have hpow : ((2 / 5 : ℝ) * (Fintype.card V : ℝ) ^ 2) ^ 3 =
      (8 / 125 : ℝ) * (Fintype.card V : ℝ) ^ 6 := by ring
  have h6 : (Fintype.card V : ℝ) ^ 4 / 2000 * (64 * (Fintype.card V : ℝ) ^ 2) =
      (4 / 125 : ℝ) * (Fintype.card V : ℝ) ^ 6 := by ring
  nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ Fintype.card V) 6]

/-- **Genus-$g$ complete-graph crossing lower bound**: for any positive genus `1 ≤ g`,
`11 ≤ |V|`, `10 * √g ≤ |V|`, and any genus-$g$ surface drawing `D : SurfaceDrawing ⊤ g`,
$(9 / 10000) |V|^4 / g \le |\mathrm{crossings}(D)|$. -/
theorem completeGraph_genus_crossing_ge {g : ℕ} (hg : 1 ≤ g)
    (D : SurfaceDrawing (⊤ : SimpleGraph V) g) (hV11 : 11 ≤ Fintype.card V)
    (hVsqrt : 10 * Real.sqrt (g : ℝ) ≤ (Fintype.card V : ℝ)) :
    (9 / 10000 : ℝ) * (Fintype.card V : ℝ) ^ 4 / (g : ℝ) ≤ (D.crossings.card : ℝ) := by
  have hg_real : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hg_pos : (0 : ℝ) < (g : ℝ) := by linarith
  have hsqrt_le : Real.sqrt (g : ℝ) ≤ (g : ℝ) := by
    nlinarith [Real.mul_self_sqrt hg_pos.le,
      (by simpa using Real.sqrt_le_sqrt hg_real : (1 : ℝ) ≤ Real.sqrt (g : ℝ))]
  have hn11 : (11 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV11
  have hn_pos : (0 : ℝ) < Fintype.card V := by linarith
  let p : ℝ := 10 * Real.sqrt (g : ℝ) / (Fintype.card V : ℝ)
  have hp_pos : 0 < p := by positivity
  have hprob := D.probabilistic_crossing_ineq hp_pos.le ((div_le_one hn_pos).mpr hVsqrt)
  have hm_cast := two_mul_card_edgeFinset_top_real (V := V) (by omega)
  have hm_lb :
      (5 / 11 : ℝ) * (Fintype.card V : ℝ) ^ 2 ≤ ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) := by
    nlinarith
  have hp2 : p ^ 2 = 100 * (g : ℝ) / (Fintype.card V : ℝ) ^ 2 := by
    dsimp only [p]; rw [div_pow, mul_pow, Real.sq_sqrt hg_pos.le]; norm_num
  have hp4 : p ^ 4 = 10000 * (g : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 4 := by
    rw [show p ^ 4 = (p ^ 2) ^ 2 by ring, hp2, div_pow, mul_pow, ← pow_mul]; norm_num
  have hp2m : 45 * (g : ℝ) ≤ p ^ 2 * ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) := by
    have h1 : p ^ 2 * ((5 / 11 : ℝ) * (Fintype.card V : ℝ) ^ 2) = (500 / 11 : ℝ) * (g : ℝ) := by
      rw [hp2]; field_simp [hn_pos.ne']; ring
    have h2 := mul_le_mul_of_nonneg_left hm_lb (sq_nonneg p)
    linarith
  have h3pn : 3 * p * (Fintype.card V : ℝ) ≤ 30 * (g : ℝ) := by
    have h1 : 3 * p * (Fintype.card V : ℝ) = 30 * Real.sqrt (g : ℝ) := by
      dsimp only [p]; field_simp [hn_pos.ne']; ring
    linarith
  have hrew : (9 / 10000 : ℝ) * (Fintype.card V : ℝ) ^ 4 / (g : ℝ) * p ^ 4 = 9 * (g : ℝ) := by
    rw [hp4]; field_simp [hn_pos.ne', hg_pos.ne']
  exact le_of_mul_le_mul_right (by linarith :
    (9 / 10000 : ℝ) * (Fintype.card V : ℝ) ^ 4 / (g : ℝ) * p ^ 4 ≤
      (D.crossings.card : ℝ) * p ^ 4) (pow_pos hp_pos 4)

end SurfaceDrawing

end SurfaceDrawings

/-! ### 3. Sharpness Witnesses for the $3\sqrt{g}$ Threshold at $g = 1$ -/

section GenusThresholdErrata

private lemma graphGenus_completeGraph_le_zero_of_card_le_four {V : Type*} [Fintype V]
    (hV : Fintype.card V ≤ 4) : (⊤ : SimpleGraph V).graphGenus = 0 := by
  let f : V ↪ Fin 4 := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hV)
  have hmin : (⊤ : SimpleGraph V).IsMinor (completeGraph (Fin 4)) :=
    IsMinor.of_injective_of_adj f.injective fun _ _ huv heq ↦ huv (f.injective heq)
  have hle := hmin.graphGenus_le
  rw [PaperLib.SimpleGraph.graphGenus_completeGraph_fin4] at hle; omega

/-- Sharpness witness on `Fin 3`: `K_3` satisfies `3 ≥ 3√1` yet admits a crossing-free genus-`1`
surface drawing. -/
theorem exists_surfaceDrawing_completeGraph_fin3_genus_one_crossings_empty :
    ∃ D : SurfaceDrawing (⊤ : SimpleGraph (Fin 3)) 1, D.crossings = ∅ :=
  ⟨SurfaceDrawing.ofGraphGenusLe
    (by rw [graphGenus_completeGraph_le_zero_of_card_le_four (by rw [Fintype.card_fin]; omega)]
        omega), rfl⟩

/-- Sharpness witness on `Fin 4`: `K_4` satisfies `4 ≥ 3√1` yet admits a crossing-free genus-`1`
surface drawing. -/
theorem exists_surfaceDrawing_completeGraph_fin4_genus_one_crossings_empty :
    ∃ D : SurfaceDrawing (⊤ : SimpleGraph (Fin 4)) 1, D.crossings = ∅ :=
  ⟨SurfaceDrawing.ofGraphGenusLe
    (by rw [graphGenus_completeGraph_le_zero_of_card_le_four (by rw [Fintype.card_fin])]; omega),
    rfl⟩

/-- **Erratum witness**: no positive constant `c > 0` makes the genus-$g$ complete-graph crossing
bound `c * |V|^4 / g ≤ |crossings(D)|` hold under the unguarded threshold `3 * √g ≤ |V|` alone
(refuted at `g = 1` by `K_3` and `K_4`). -/
theorem not_forall_surfaceDrawing_completeGraph_crossings_ge_of_three_mul_sqrt_le :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ (n g : ℕ), 1 ≤ g → 3 * Real.sqrt (g : ℝ) ≤ (n : ℝ) →
        ∀ D : SurfaceDrawing (⊤ : SimpleGraph (Fin n)) g,
          c * (n : ℝ) ^ 4 / (g : ℝ) ≤ (D.crossings.card : ℝ) := by
  rintro ⟨c, hc, hall⟩
  obtain ⟨D, hD⟩ := exists_surfaceDrawing_completeGraph_fin3_genus_one_crossings_empty
  have hbound := hall 3 1 le_rfl (by norm_num) D
  rw [hD] at hbound; simp only [Finset.card_empty, Nat.cast_zero, Nat.cast_one, div_one] at hbound
  norm_num at hbound; linarith

end GenusThresholdErrata

/-! ### 4. Flow-Induced Surface Drawings and Vertex $2$-Congestion Lower Bounds -/

section FlowSurfaceCrossing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite simple graph `G` with boundary `B : Finset V` **admits flow-induced surface drawings
of genus `g`** if `G.graphGenus ≤ g` and every integral routing `choice` of the edges of $K_B$
along simple paths in `G` induces a genus-$g$ surface drawing `D : SurfaceDrawing ⊤ g` of $K_B$
whose crossing count is bounded by the total off-diagonal vertex pair load
$\sum_{v \in V} \bigl(C_{\mathrm{choice}}(v)^2 - C_{\mathrm{choice}}(v)\bigr)$. -/
def AdmitsFlowSurfaceDrawing (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (g : ℕ) : Prop :=
  G.graphGenus ≤ g ∧
    ∀ choice : (∀ e : (⊤ : SimpleGraph B).edgeFinset, G.Path (e.val.out.1 : V) (e.val.out.2 : V)),
      ∃ D : SurfaceDrawing (⊤ : SimpleGraph B) g,
        (D.crossings.card : ℝ) ≤
          ∑ v : V, (vertexCongestion G B ⊤ (indicatorBoundaryFlow G B ⊤ choice) v ^ 2 -
            vertexCongestion G B ⊤ (indicatorBoundaryFlow G B ⊤ choice) v)

lemma admitsFlowSurfaceDrawing_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (g : ℕ) :
    G.AdmitsFlowSurfaceDrawing B g =
      (G.graphGenus ≤ g ∧
        ∀ choice : (∀ e : (⊤ : SimpleGraph B).edgeFinset, G.Path (e.val.out.1 : V)
            (e.val.out.2 : V)),
          ∃ D : SurfaceDrawing (⊤ : SimpleGraph B) g,
            (D.crossings.card : ℝ) ≤
              ∑ v : V, (vertexCongestion G B ⊤ (indicatorBoundaryFlow G B ⊤ choice) v ^ 2 -
                vertexCongestion G B ⊤ (indicatorBoundaryFlow G B ⊤ choice) v)) := rfl

@[simp, grind =]
lemma admitsFlowSurfaceDrawing_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (g : ℕ) :
    G.AdmitsFlowSurfaceDrawing B g ↔
      G.graphGenus ≤ g ∧
        ∀ choice : (∀ e : (⊤ : SimpleGraph B).edgeFinset, G.Path (e.val.out.1 : V)
            (e.val.out.2 : V)),
          ∃ D : SurfaceDrawing (⊤ : SimpleGraph B) g,
            (D.crossings.card : ℝ) ≤
              ∑ v : V, (vertexCongestion G B ⊤ (indicatorBoundaryFlow G B ⊤ choice) v ^ 2 -
                vertexCongestion G B ⊤ (indicatorBoundaryFlow G B ⊤ choice) v) := Iff.rfl

private lemma indicator_congestion_sq_sub_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (H : SimpleGraph B) [Fintype H.edgeSet]
    (choice : ∀ e : H.edgeFinset, G.Path (e.val.out.1 : V) (e.val.out.2 : V)) (v : V) :
    0 ≤ vertexCongestion G B H (indicatorBoundaryFlow G B H choice) v ^ 2 -
      vertexCongestion G B H (indicatorBoundaryFlow G B H choice) v := by
  rw [vertexCongestion_indicatorBoundaryFlow]
  let k : ℕ := (Finset.univ.filter fun e : H.edgeFinset ↦ v ∈ (choice e).val.support).card
  have hcast : (∑ e : H.edgeFinset, if v ∈ (choice e).val.support then (1 : ℝ) else 0) =
      (k : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcast]
  have hk_real : (k : ℝ) ≤ (k : ℝ) * (k : ℝ) := by exact_mod_cast Nat.le_mul_self k
  nlinarith [sq (k : ℝ)]

/-- Unconditional small-boundary instantiation: whenever `G.graphGenus ≤ g` and `B.card ≤ 4`,
`G` unconditionally satisfies `AdmitsFlowSurfaceDrawing G B g`. -/
theorem admitsFlowSurfaceDrawing_of_card_le_four {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} {g : ℕ} (hg : G.graphGenus ≤ g) (hB : B.card ≤ 4) :
    G.AdmitsFlowSurfaceDrawing B g := by
  refine ⟨hg, fun choice ↦ ?_⟩
  have hgen : (⊤ : SimpleGraph B).graphGenus ≤ g := by
    rw [graphGenus_completeGraph_le_zero_of_card_le_four (by rwa [Fintype.card_coe])]; omega
  refine ⟨SurfaceDrawing.ofGraphGenusLe hgen, ?_⟩
  simp only [SurfaceDrawing.ofGraphGenusLe_crossings, Finset.card_empty, Nat.cast_zero]
  exact Finset.sum_nonneg fun v _ ↦ indicator_congestion_sq_sub_nonneg G B ⊤ choice v

private def sym2Equiv {α β : Type*} (e : α ≃ β) : Sym2 α ≃ Sym2 β where
  toFun := Sym2.map e
  invFun := Sym2.map e.symm
  left_inv := fun x ↦ by induction x using Sym2.ind with | _ a b => simp
  right_inv := fun x ↦ by induction x using Sym2.ind with | _ a b => simp

/-- Induced-subgraph heredity: if `G` admits flow-induced surface drawings on `(B, g)` and
`B ⊆ S`, then `G.induce S` admits flow-induced surface drawings on `(B.subtype (· ∈ S), g)`. -/
theorem AdmitsFlowSurfaceDrawing.induce {G : SimpleGraph V} [DecidableRel G.Adj]
    {B S : Finset V} {g : ℕ} (hdraw : G.AdmitsFlowSurfaceDrawing B g) (hBS : B ⊆ S) :
    (G.induce S).AdmitsFlowSurfaceDrawing (B.subtype fun x ↦ x ∈ S) g := by
  classical
  let B' : Finset S := B.subtype fun x ↦ x ∈ S
  refine ⟨(isMinor_induce G S).graphGenus_le.trans hdraw.1, fun choice' ↦ ?_⟩
  let eqB : B' ≃ B :=
    ⟨fun x ↦ ⟨x.val.val, Finset.mem_subtype.mp x.property⟩,
      fun y ↦ ⟨⟨y.val, hBS y.property⟩, Finset.mem_subtype.mpr y.property⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let eqE : (⊤ : SimpleGraph B').edgeFinset ≃ (⊤ : SimpleGraph B).edgeFinset :=
    { toFun := fun ⟨e, he⟩ ↦ ⟨Sym2.map eqB e, by
        induction e using Sym2.ind with | _ a b =>
        have hne : a ≠ b := mem_edgeFinset.mp he
        exact mem_edgeFinset.mpr fun h ↦ hne (eqB.injective h)⟩
      invFun := fun ⟨e, he⟩ ↦ ⟨Sym2.map eqB.symm e, by
        induction e using Sym2.ind with | _ a b =>
        have hne : a ≠ b := mem_edgeFinset.mp he
        exact mem_edgeFinset.mpr fun h ↦ hne (eqB.symm.injective h)⟩
      left_inv := fun ⟨e, _⟩ ↦ Subtype.ext (by induction e using Sym2.ind with | _ a b => simp)
      right_inv := fun ⟨e, _⟩ ↦ Subtype.ext (by induction e using Sym2.ind with | _ a b => simp) }
  let homS : G.induce (S : Set V) →g G := ⟨Subtype.val, fun h ↦ h⟩
  let liftPath : ∀ e : (⊤ : SimpleGraph B).edgeFinset, G.Path (e.val.out.1 : V) (e.val.out.2 : V) :=
    fun e ↦
      let e' := eqE.symm e
      let w : G.Walk (e'.val.out.1.val : V) (e'.val.out.2.val : V) := (choice' e').val.map homS
      have hw : w.IsPath := (choice' e').property.map Subtype.val_injective
      have hpair : s(eqB e'.val.out.1, eqB e'.val.out.2) = s(e.val.out.1, e.val.out.2) := by
        have h1 : Sym2.map eqB e'.val = e.val := congrArg Subtype.val (eqE.apply_symm_apply e)
        have h2 : Sym2.map eqB s(e'.val.out.1, e'.val.out.2) = s(e.val.out.1, e.val.out.2) := by
          rw [Sym2.mk_fst_out_snd_out, Sym2.mk_fst_out_snd_out]; exact h1
        simpa using h2
      if h : eqB e'.val.out.1 = e.val.out.1 ∧ eqB e'.val.out.2 = e.val.out.2 then
        ⟨w.copy (congrArg Subtype.val h.1) (congrArg Subtype.val h.2),
          (Walk.isPath_copy w _ _).mpr hw⟩
      else
        have hswap := (Sym2.eq_iff.mp hpair).resolve_left h
        ⟨w.reverse.copy (congrArg Subtype.val hswap.2) (congrArg Subtype.val hswap.1),
          (Walk.isPath_copy w.reverse _ _).mpr hw.reverse⟩
  have hsupp_eq : ∀ e : (⊤ : SimpleGraph B).edgeFinset, ∀ v : V,
      v ∈ (liftPath e).val.support ↔
        ∃ hv : v ∈ S, ⟨v, hv⟩ ∈ (choice' (eqE.symm e)).val.support := by
    intro e v; dsimp only [liftPath]; split_ifs
    · rw [Walk.support_copy, Walk.support_map, List.mem_map]
      exact ⟨fun ⟨x, hx, hxv⟩ ↦
          ⟨hxv ▸ x.property, by rwa [show (⟨v, _⟩ : S) = x from Subtype.ext hxv.symm]⟩,
        fun ⟨hv, hmem⟩ ↦ ⟨⟨v, hv⟩, hmem, rfl⟩⟩
    · rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse, Walk.support_map,
        List.mem_map]
      exact ⟨fun ⟨x, hx, hxv⟩ ↦
          ⟨hxv ▸ x.property, by rwa [show (⟨v, _⟩ : S) = x from Subtype.ext hxv.symm]⟩,
        fun ⟨hv, hmem⟩ ↦ ⟨⟨v, hv⟩, hmem, rfl⟩⟩
  obtain ⟨D, hD⟩ := hdraw.2 liftPath
  let mapC : Sym2 (⊤ : SimpleGraph B').edgeFinset ≃ Sym2 (⊤ : SimpleGraph B).edgeFinset :=
    sym2Equiv eqE
  let eqSub : ∀ T : Finset B', T ≃ T.image eqB := fun T ↦
    { toFun := fun x ↦ ⟨eqB x.val, Finset.mem_image_of_mem eqB x.property⟩
      invFun := fun y ↦ ⟨eqB.symm y.val, by
        obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp y.property
        rwa [show eqB.symm y.val = a by rw [← hab, eqB.symm_apply_apply]]⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (eqB.symm_apply_apply _)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (eqB.apply_symm_apply _) }
  let D' : SurfaceDrawing (⊤ : SimpleGraph B') g :=
    { crossings := D.crossings.map mapC.symm.toEmbedding
      crossings_disjoint := fun c hc ↦ by
        obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_map.mp hc
        obtain ⟨f₁, f₂, rfl, hfne, hfdisj⟩ := D.crossings_disjoint c₀ hc₀
        refine ⟨eqE.symm f₁, eqE.symm f₂, rfl, fun h ↦ hfne (eqE.symm.injective h),
          fun x hx1 hx2 ↦ hfdisj (eqB x) ?_ ?_⟩
        · have h1 : eqB x ∈ Sym2.map eqB (eqE.symm f₁).val := Sym2.mem_map.mpr ⟨x, hx1, rfl⟩
          simpa using (congrArg Subtype.val (eqE.apply_symm_apply f₁)) ▸ h1
        · have h2 : eqB x ∈ Sym2.map eqB (eqE.symm f₂).val := Sym2.mem_map.mpr ⟨x, hx2, rfl⟩
          simpa using (congrArg Subtype.val (eqE.apply_symm_apply f₂)) ▸ h2
      uncrossedSubgraph := fun T ↦ (D.uncrossedSubgraph (T.image eqB)).comap (eqSub T)
      uncrossedSubgraph_le := fun T u v huv heq ↦ by
        have h : (eqSub T u).val ≠ (eqSub T v).val := D.uncrossedSubgraph_le (T.image eqB) huv
        exact h (congrArg (fun x : B' ↦ eqB x) heq)
      graphGenus_uncrossedSubgraph_le := fun T ↦ by
        let iso : ((D.uncrossedSubgraph (T.image eqB)).comap (eqSub T)) ≃g
            D.uncrossedSubgraph (T.image eqB) := { toEquiv := eqSub T, map_rel_iff' := Iff.rfl }
        rw [iso.graphGenus_eq]; exact D.graphGenus_uncrossedSubgraph_le _
      card_sdiff_le_inducedCrossings := fun T ↦ by
        rw [SurfaceDrawing.natCard_sdiff_edgeSet_eq_of_equiv
          (G₁ := (⊤ : SimpleGraph B').induce T)
          (G₂ := (⊤ : SimpleGraph B).induce (T.image eqB))
          (eqSub T) (fun u v ↦ by
            change u.val ≠ v.val ↔ eqB u.val ≠ eqB v.val
            exact eqB.injective.ne_iff.symm) (fun _ _ ↦ Iff.rfl)]
        refine (D.card_sdiff_le_inducedCrossings (T.image eqB)).trans ?_
        refine Finset.card_le_card_of_injOn (fun c ↦ mapC.symm c) (fun c hc ↦ ?_)
          (fun _ _ _ _ h ↦ mapC.symm.injective h)
        have hcf := Finset.mem_filter.mp hc
        refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨c, hcf.1, rfl⟩, fun e he x hx ↦ ?_⟩
        have he' : eqE e ∈ c := by
          have := mapC.apply_symm_apply c; rw [← this]; exact Sym2.mem_map.mpr ⟨e, he, rfl⟩
        obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp
          (hcf.2 (eqE e) he' (eqB x) (Sym2.mem_map.mpr ⟨x, hx, rfl⟩))
        rwa [eqB.injective hab] at ha }
  refine ⟨D', ?_⟩
  rw [show D'.crossings.card = D.crossings.card from Finset.card_map _]
  refine hD.trans (le_of_eq ?_)
  have hcong_out : ∀ v : V, v ∉ S →
      vertexCongestion G B ⊤ (indicatorBoundaryFlow G B ⊤ liftPath) v = 0 := fun v hv ↦ by
    rw [vertexCongestion_indicatorBoundaryFlow]
    exact Finset.sum_eq_zero fun e _ ↦ by
      simp [show v ∉ (liftPath e).val.support from fun h ↦ hv (hsupp_eq e v |>.mp h).1]
  have hcong_in : ∀ v : S,
      vertexCongestion G B ⊤ (indicatorBoundaryFlow G B ⊤ liftPath) v.val =
        vertexCongestion (G.induce S) B' ⊤ (indicatorBoundaryFlow (G.induce S) B' ⊤ choice') v :=
    fun v ↦ by
      rw [vertexCongestion_indicatorBoundaryFlow, vertexCongestion_indicatorBoundaryFlow]
      refine Fintype.sum_equiv eqE.symm _ _ fun e ↦ ?_
      simp [(hsupp_eq e v.val).trans ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨v.property, h⟩⟩]
  calc ∑ v : V, (vertexCongestion G B ⊤ (indicatorBoundaryFlow G B ⊤ liftPath) v ^ 2 -
          vertexCongestion G B ⊤ (indicatorBoundaryFlow G B ⊤ liftPath) v)
    _ = ∑ v ∈ S, (vertexCongestion G B ⊤ (indicatorBoundaryFlow G B ⊤ liftPath) v ^ 2 -
          vertexCongestion G B ⊤ (indicatorBoundaryFlow G B ⊤ liftPath) v) :=
        (Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ by rw [hcong_out v hv]; ring).symm
    _ = ∑ v : S, (vertexCongestion G B ⊤ (indicatorBoundaryFlow G B ⊤ liftPath) v.val ^ 2 -
          vertexCongestion G B ⊤ (indicatorBoundaryFlow G B ⊤ liftPath) v.val) :=
        (Finset.sum_coe_sort S _).symm
    _ = _ := Finset.sum_congr rfl fun v _ ↦ by rw [hcong_in v]

/-- Universal positive constant $c = \frac{1}{20\sqrt{5}}$ in the genus-$g$ vertex $2$-congestion
lower bound. -/
noncomputable def con2LowerBoundConst : ℝ := 1 / (20 * Real.sqrt 5)

lemma con2LowerBoundConst_def : con2LowerBoundConst = 1 / (20 * Real.sqrt 5) := rfl

/-- Positivity of `SimpleGraph.con2LowerBoundConst`. -/
lemma con2LowerBoundConst_pos : 0 < con2LowerBoundConst := by
  rw [con2LowerBoundConst_def]; positivity

/-- Square identity `con2LowerBoundConst ^ 2 = 1 / 2000`. -/
lemma sq_con2LowerBoundConst : con2LowerBoundConst ^ 2 = 1 / 2000 := by
  rw [con2LowerBoundConst_def, div_pow, one_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num

private lemma sum_prod_choice_eq_one' {G : SimpleGraph V} [DecidableRel G.Adj] {B : Finset V}
    {H : SimpleGraph B} [Fintype H.edgeSet] {F : BoundaryFlow G B H} (hsum : ∀ e, ∑ p, F e p = 1) :
    (∑ c : ∀ e : H.edgeFinset, G.Path (e.val.out.1 : V) (e.val.out.2 : V),
      ∏ e : H.edgeFinset, F e (c e)) = 1 := by
  simpa only [hsum, Finset.prod_const_one] using
    (Fintype.prod_sum (fun (e : H.edgeFinset) p ↦ F e p)).symm

private lemma sum_prod_choice_indicator_pair' {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} {H : SimpleGraph B} [Fintype H.edgeSet] {F : BoundaryFlow G B H}
    (hsum : ∀ e, ∑ p, F e p = 1) {e₁ e₂ : H.edgeFinset} (hne : e₁ ≠ e₂) (v : V) :
    (∑ c : ∀ e : H.edgeFinset, G.Path (e.val.out.1 : V) (e.val.out.2 : V),
      (∏ e : H.edgeFinset, F e (c e)) * ((if v ∈ (c e₁).val.support then (1 : ℝ) else 0) *
        (if v ∈ (c e₂).val.support then (1 : ℝ) else 0))) =
      (∑ p, if v ∈ p.val.support then F e₁ p else 0) *
        (∑ p, if v ∈ p.val.support then F e₂ p else 0) := by
  let g : ∀ e : H.edgeFinset, G.Path (e.val.out.1 : V) (e.val.out.2 : V) → ℝ :=
    fun e p ↦ if e = e₁ ∨ e = e₂ then (if v ∈ p.val.support then F e p else 0) else F e p
  have hne_g : ∀ {e : H.edgeFinset} (h1 : e ≠ e₁) (h2 : e ≠ e₂) p, g e p = F e p :=
    fun h1 h2 p ↦ ite_eq_right_iff.mpr fun h ↦ (h.elim h1 h2).elim
  have he₂_mem : e₂ ∈ Finset.univ.erase e₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  have hpoint : ∀ c : ∀ e : H.edgeFinset, G.Path (e.val.out.1 : V) (e.val.out.2 : V),
      (∏ e : H.edgeFinset, F e (c e)) * ((if v ∈ (c e₁).val.support then (1 : ℝ) else 0) *
        (if v ∈ (c e₂).val.support then (1 : ℝ) else 0)) = ∏ e : H.edgeFinset, g e (c e) :=
            fun c ↦ by
    have hprod_eq : ∏ e ∈ (Finset.univ.erase e₁).erase e₂, F e (c e) =
        ∏ e ∈ (Finset.univ.erase e₁).erase e₂, g e (c e) :=
      Finset.prod_congr rfl fun e he ↦ (hne_g (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
        (Finset.mem_erase.mp he).1 (c e)).symm
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ e₁),
      ← Finset.prod_erase_mul (Finset.univ.erase e₁) _ he₂_mem,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ e₁),
      ← Finset.prod_erase_mul (Finset.univ.erase e₁) _ he₂_mem, hprod_eq]
    simp only [g, true_or, or_true, ↓reduceIte]; split_ifs <;> ring
  simp_rw [hpoint, ← Fintype.prod_sum]
  have hprod1 : ∏ e ∈ (Finset.univ.erase e₁).erase e₂, (∑ p, g e p) = 1 :=
    Finset.prod_eq_one fun e he ↦ by
      simp_rw [hne_g (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1 (Finset.mem_erase.mp he).1]
      exact hsum e
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ e₁),
    ← Finset.prod_erase_mul (Finset.univ.erase e₁) _ he₂_mem, hprod1, one_mul, mul_comm]; simp [g]

/-- **Off-diagonal probabilistic rounding**: every unit $H$-boundary flow `F` admits a deterministic
path selection `choice` whose total off-diagonal vertex pair load satisfies
$\sum_{v \in V} (C_{\mathrm{choice}}(v)^2 - C_{\mathrm{choice}}(v)) \le \mathrm{con}_2(F)^2$,
with zero $\mathrm{con}_1(F)$ error term. -/
theorem exists_choice_offDiag_congestion_le_sq_flowCongestionTwo (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Finset V) (H : SimpleGraph B) [Fintype H.edgeSet]
    {F : BoundaryFlow G B H} (hF : IsUnitHBoundaryFlow G B H F) :
    ∃ choice : ∀ e : H.edgeFinset, G.Path (e.val.out.1 : V) (e.val.out.2 : V),
      (∑ v : V, (vertexCongestion G B H (indicatorBoundaryFlow G B H choice) v ^ 2 -
        vertexCongestion G B H (indicatorBoundaryFlow G B H choice) v)) ≤
          flowCongestionTwo G B H F ^ 2 := by
  obtain ⟨hnn, hsum⟩ := hF
  let w : (∀ e : H.edgeFinset, G.Path (e.val.out.1 : V) (e.val.out.2 : V)) → ℝ :=
    fun c ↦ ∏ e : H.edgeFinset, F e (c e)
  have hw_nn : ∀ c, 0 ≤ w c := fun c ↦ Finset.prod_nonneg fun e _ ↦ hnn e (c e)
  have hw_sum : ∑ c, w c = 1 := sum_prod_choice_eq_one' hsum
  have hexp_v : ∀ v : V,
      (∑ c, w c * (vertexCongestion G B H (indicatorBoundaryFlow G B H c) v ^ 2 -
        vertexCongestion G B H (indicatorBoundaryFlow G B H c) v)) ≤
          vertexCongestion G B H F v ^ 2 := fun v ↦ by
    let ind : (∀ e : H.edgeFinset, G.Path (e.val.out.1 : V) (e.val.out.2 : V)) →
        H.edgeFinset → ℝ := fun c e ↦ if v ∈ (c e).val.support then 1 else 0
    let fv : H.edgeFinset → ℝ := fun e ↦ ∑ p, if v ∈ p.val.support then F e p else 0
    have hfv_nn : ∀ e, 0 ≤ fv e := fun e ↦ Finset.sum_nonneg fun p _ ↦ by
      split_ifs <;> [exact hnn e p; exact le_rfl]
    have hpoint_v : ∀ c,
        vertexCongestion G B H (indicatorBoundaryFlow G B H c) v ^ 2 -
          vertexCongestion G B H (indicatorBoundaryFlow G B H c) v =
        ∑ e₁ : H.edgeFinset, ∑ e₂ : H.edgeFinset,
          if e₁ = e₂ then (0 : ℝ) else ind c e₁ * ind c e₂ := fun c ↦ by
      rw [vertexCongestion_indicatorBoundaryFlow, sq, Finset.sum_mul_sum]
      have hdiag : (∑ e₁ : H.edgeFinset, ∑ e₂ : H.edgeFinset,
            if e₁ = e₂ then ind c e₁ * ind c e₂ else 0) = ∑ e : H.edgeFinset, ind c e :=
        Finset.sum_congr rfl fun e _ ↦ by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ind]; split_ifs <;> norm_num
      have hsplit : (∑ e₁ : H.edgeFinset, ∑ e₂ : H.edgeFinset, ind c e₁ * ind c e₂) =
          (∑ e₁ : H.edgeFinset, ∑ e₂ : H.edgeFinset,
            if e₁ = e₂ then ind c e₁ * ind c e₂ else 0) +
          (∑ e₁ : H.edgeFinset, ∑ e₂ : H.edgeFinset,
            if e₁ = e₂ then 0 else ind c e₁ * ind c e₂) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      change (∑ e₁, ∑ e₂, ind c e₁ * ind c e₂) - (∑ e, ind c e) = _; linarith
    have hexpand :
        (∑ c, w c * (vertexCongestion G B H (indicatorBoundaryFlow G B H c) v ^ 2 -
          vertexCongestion G B H (indicatorBoundaryFlow G B H c) v)) =
        ∑ e₁ : H.edgeFinset, ∑ e₂ : H.edgeFinset,
          if e₁ = e₂ then (0 : ℝ) else ∑ c, w c * (ind c e₁ * ind c e₂) := by
      calc _ = ∑ c, ∑ e₁ : H.edgeFinset, ∑ e₂ : H.edgeFinset,
              w c * (if e₁ = e₂ then (0 : ℝ) else ind c e₁ * ind c e₂) :=
            Finset.sum_congr rfl fun c _ ↦ by
              rw [hpoint_v c, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
        _ = ∑ e₁ : H.edgeFinset, ∑ e₂ : H.edgeFinset, ∑ c,
              w c * (if e₁ = e₂ then (0 : ℝ) else ind c e₁ * ind c e₂) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ by
            by_cases heq : e₁ = e₂ <;> simp [heq]
    rw [hexpand, show vertexCongestion G B H F v = ∑ e, fv e from rfl, sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun e₁ _ ↦ Finset.sum_le_sum fun e₂ _ ↦ ?_
    by_cases heq : e₁ = e₂
    · simp only [heq, ↓reduceIte]; exact mul_nonneg (hfv_nn e₂) (hfv_nn e₂)
    · simp only [heq, ↓reduceIte]; exact le_of_eq (sum_prod_choice_indicator_pair' hsum heq v)
  have hexp_tot :
      (∑ c, w c * ∑ v : V, (vertexCongestion G B H (indicatorBoundaryFlow G B H c) v ^ 2 -
        vertexCongestion G B H (indicatorBoundaryFlow G B H c) v)) ≤
          flowCongestionTwo G B H F ^ 2 := by
    calc _ = ∑ v : V, ∑ c, w c * (vertexCongestion G B H (indicatorBoundaryFlow G B H c) v ^ 2 -
            vertexCongestion G B H (indicatorBoundaryFlow G B H c) v) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ v : V, vertexCongestion G B H F v ^ 2 := Finset.sum_le_sum fun v _ ↦ hexp_v v
      _ = flowCongestionTwo G B H F ^ 2 := (flowCongestionTwo_sq G B H F).symm
  by_contra hall; push Not at hall
  obtain ⟨c₀, hc₀⟩ : ∃ c, 0 < w c := by
    by_contra h0; push Not at h0; simp [fun c ↦ le_antisymm (h0 c) (hw_nn c)] at hw_sum
  have hgt := Finset.sum_lt_sum (s := Finset.univ)
    (fun c _ ↦ mul_le_mul_of_nonneg_left (hall c).le (hw_nn c))
    ⟨c₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hall c₀) hc₀⟩
  rw [← Finset.sum_mul, hw_sum, one_mul] at hgt; linarith

/-- **Planar vertex $2$-congestion lower bound ($g = 0$)**: if `G` admits planar flow-induced
surface drawings on `B` with `2 ≤ B.card`, every unit complete boundary flow `F` satisfies
$\frac{|B|^2}{20\sqrt{5}} \le \mathrm{con}_2(F)$. -/
theorem AdmitsFlowSurfaceDrawing.flowCongestionTwo_ge_of_genus_zero
    {G : SimpleGraph V} [DecidableRel G.Adj] {B : Finset V}
    (hdraw : G.AdmitsFlowSurfaceDrawing B 0) {F : BoundaryFlow G B ⊤}
    (hF : IsUnitCompleteBoundaryFlow G B F) (hB : 2 ≤ B.card) :
    con2LowerBoundConst * (B.card : ℝ) ^ 2 ≤ flowCongestionTwo G B ⊤ F := by
  have hsq : (B.card : ℝ) ^ 4 / 2000 ≤ flowCongestionTwo G B ⊤ F ^ 2 := by
    by_cases hB9 : 9 ≤ B.card
    · obtain ⟨choice, hchoice⟩ :=
        exists_choice_offDiag_congestion_le_sq_flowCongestionTwo G B ⊤ hF
      obtain ⟨D, hD⟩ := hdraw.2 choice
      have hcr := D.completeGraph_planar_crossing_ge (by rwa [Fintype.card_coe])
      rw [Fintype.card_coe] at hcr; exact hcr.trans (hD.trans hchoice)
    · have hend := card_mul_sq_sub_one_le_sq_flowCongestionTwo hF (by omega)
      have hb2 : (2 : ℝ) ≤ B.card := by exact_mod_cast hB
      have hb8 : (B.card : ℝ) ≤ 8 := by exact_mod_cast (show B.card ≤ 8 by omega)
      have hbm_sq : ((B.card : ℝ) / 2) ^ 2 ≤ ((B.card : ℝ) - 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h3 : (B.card : ℝ) ^ 3 / 4 ≤ (B.card : ℝ) * ((B.card : ℝ) - 1) ^ 2 := by
        nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ B.card) 2]
      have h4 : (B.card : ℝ) ^ 4 ≤ 8 * (B.card : ℝ) ^ 3 := by
        rw [show (B.card : ℝ) ^ 4 = (B.card : ℝ) * (B.card : ℝ) ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right hb8 (by positivity)
      have hstep : (B.card : ℝ) ^ 4 / 2000 ≤ (B.card : ℝ) * ((B.card : ℝ) - 1) ^ 2 := by
        nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ B.card) 3]
      exact hstep.trans hend
  refine le_of_sq_le_sq ?_ (flowCongestionTwo_nonneg G B ⊤ F)
  rw [mul_pow, sq_con2LowerBoundConst, ← pow_mul]; linarith

/-- **Positive-genus vertex $2$-congestion lower bound ($g \ge 1$)**: if `G` admits genus-$g$
flow-induced surface drawings on `B` with `1 ≤ g` and `2 ≤ B.card`, every unit complete boundary
flow `F` satisfies $\frac{|B|^2}{20\sqrt{5g}} \le \mathrm{con}_2(F)$. -/
theorem AdmitsFlowSurfaceDrawing.flowCongestionTwo_ge_div_sqrt_genus_of_pos
    {G : SimpleGraph V} [DecidableRel G.Adj] {B : Finset V} {g : ℕ}
    (hdraw : G.AdmitsFlowSurfaceDrawing B g) (hg : 1 ≤ g) {F : BoundaryFlow G B ⊤}
    (hF : IsUnitCompleteBoundaryFlow G B F) (hB : 2 ≤ B.card) :
    con2LowerBoundConst * (B.card : ℝ) ^ 2 / Real.sqrt (g : ℝ) ≤ flowCongestionTwo G B ⊤ F := by
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hg_pos : (0 : ℝ) < (g : ℝ) := by linarith
  have hsqrt_le : Real.sqrt (g : ℝ) ≤ (g : ℝ) := by
    nlinarith [Real.mul_self_sqrt hg_pos.le,
      (by simpa using Real.sqrt_le_sqrt hg1 : (1 : ℝ) ≤ Real.sqrt (g : ℝ))]
  have hsq : (B.card : ℝ) ^ 4 / (2000 * (g : ℝ)) ≤ flowCongestionTwo G B ⊤ F ^ 2 := by
    by_cases hlarge : 11 ≤ B.card ∧ 10 * Real.sqrt (g : ℝ) ≤ (B.card : ℝ)
    · obtain ⟨choice, hchoice⟩ :=
        exists_choice_offDiag_congestion_le_sq_flowCongestionTwo G B ⊤ hF
      obtain ⟨D, hD⟩ := hdraw.2 choice
      have hcr := D.completeGraph_genus_crossing_ge hg (by rw [Fintype.card_coe]; exact hlarge.1)
        (by rw [Fintype.card_coe]; exact hlarge.2)
      rw [Fintype.card_coe] at hcr
      have hcmp : (B.card : ℝ) ^ 4 / (2000 * (g : ℝ)) ≤
          (9 / 10000 : ℝ) * (B.card : ℝ) ^ 4 / (g : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hg_pos]
        nlinarith [pow_nonneg (Nat.cast_nonneg B.card : (0 : ℝ) ≤ B.card) 4]
      exact hcmp.trans (hcr.trans (hD.trans hchoice))
    · have hend := card_mul_sq_sub_one_le_sq_flowCongestionTwo hF (by omega)
      have hb2 : (2 : ℝ) ≤ B.card := by exact_mod_cast hB
      have hb_le : (B.card : ℝ) ≤ 11 * (g : ℝ) := by
        by_cases h11 : 11 ≤ B.card
        · have hlt : (B.card : ℝ) < 10 * Real.sqrt (g : ℝ) := by
            by_contra hge; push Not at hge; exact hlarge ⟨h11, hge⟩
          linarith
        · have hb10 : (B.card : ℝ) ≤ 10 := by exact_mod_cast (show B.card ≤ 10 by omega)
          linarith
      have hbm_sq : ((B.card : ℝ) / 2) ^ 2 ≤ ((B.card : ℝ) - 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hstep : (B.card : ℝ) ^ 4 / (2000 * (g : ℝ)) ≤
          (B.card : ℝ) * ((B.card : ℝ) - 1) ^ 2 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2000 * (g : ℝ))]
        have h3 : (B.card : ℝ) ^ 3 / 4 ≤ (B.card : ℝ) * ((B.card : ℝ) - 1) ^ 2 := by
          nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ B.card) 2]
        have h4 : (B.card : ℝ) ^ 4 ≤ (11 * (g : ℝ)) * (B.card : ℝ) ^ 3 := by
          rw [show (B.card : ℝ) ^ 4 = (B.card : ℝ) * (B.card : ℝ) ^ 3 by ring]
          exact mul_le_mul_of_nonneg_right hb_le (by positivity)
        nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ B.card) 3]
      exact hstep.trans hend
  refine le_of_sq_le_sq ?_ (flowCongestionTwo_nonneg G B ⊤ F)
  rw [div_pow, mul_pow, sq_con2LowerBoundConst, Real.sq_sqrt hg_pos.le, ← pow_mul]
  rwa [show (1 / 2000 : ℝ) * (B.card : ℝ) ^ 4 / (g : ℝ) =
    (B.card : ℝ) ^ 4 / (2000 * (g : ℝ)) by ring]

/-- **Unified genus-$g$ vertex $2$-congestion lower bound ($g \ge 0$)**: if `G` admits genus-$g$
flow-induced surface drawings on `B` with `2 ≤ B.card`, every unit complete boundary flow `F`
satisfies $\frac{|B|^2}{20\sqrt{5(g + 1)}} \le \mathrm{con}_2(F)$. -/
theorem AdmitsFlowSurfaceDrawing.flowCongestionTwo_ge_div_sqrt_genus_add_one
    {G : SimpleGraph V} [DecidableRel G.Adj] {B : Finset V} {g : ℕ}
    (hdraw : G.AdmitsFlowSurfaceDrawing B g) {F : BoundaryFlow G B ⊤}
    (hF : IsUnitCompleteBoundaryFlow G B F) (hB : 2 ≤ B.card) :
    con2LowerBoundConst * (B.card : ℝ) ^ 2 / Real.sqrt ((g : ℝ) + 1) ≤
      flowCongestionTwo G B ⊤ F := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simpa using hdraw.flowCongestionTwo_ge_of_genus_zero hF hB
  · refine le_trans ?_ (hdraw.flowCongestionTwo_ge_div_sqrt_genus_of_pos hg hF hB)
    have hnum_nn : 0 ≤ con2LowerBoundConst * (B.card : ℝ) ^ 2 := by
      have := con2LowerBoundConst_pos; positivity
    exact div_le_div_of_nonneg_left hnum_nn (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hg))
      (Real.sqrt_le_sqrt (by linarith))

/-- Specialized vertex $2$-congestion lower bound under the threshold
$|B| \ge \max(3\sqrt{g}, |V|^{1/4 + \varepsilon}, 9)$ with $g \ge 1$. -/
theorem AdmitsFlowSurfaceDrawing.flowCongestionTwo_ge_of_max_le
    {G : SimpleGraph V} [DecidableRel G.Adj] {B : Finset V} {g : ℕ}
    (hdraw : G.AdmitsFlowSurfaceDrawing B g) (hg : 1 ≤ g) {F : BoundaryFlow G B ⊤}
    (hF : IsUnitCompleteBoundaryFlow G B F) (ε : ℝ)
    (hB : max (max (3 * Real.sqrt (g : ℝ)) ((Fintype.card V : ℝ) ^ (1 / 4 + ε))) 9 ≤ (B.card : ℝ)) :
    con2LowerBoundConst * (B.card : ℝ) ^ 2 / Real.sqrt ((g : ℝ) + 1) ≤
      con2LowerBoundConst * (B.card : ℝ) ^ 2 / Real.sqrt (g : ℝ) ∧
    con2LowerBoundConst * (B.card : ℝ) ^ 2 / Real.sqrt (g : ℝ) ≤
      flowCongestionTwo G B ⊤ F := by
  have hB9 : 9 ≤ B.card := by exact_mod_cast (le_max_right _ _).trans hB
  refine ⟨?_, hdraw.flowCongestionTwo_ge_div_sqrt_genus_of_pos hg hF (by omega)⟩
  have hnum_nn : 0 ≤ con2LowerBoundConst * (B.card : ℝ) ^ 2 := by
    have := con2LowerBoundConst_pos; positivity
  exact div_le_div_of_nonneg_left hnum_nn (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hg))
    (Real.sqrt_le_sqrt (by linarith))

/-- **Optimal dual vertex-weight ratio lower bound ($g = 0$)**: under pairwise reachability of `B`
with `2 ≤ B.card` and planar flow-induced surface drawings on `B`, there exists a nonnegative
vertex weight `s : V → ℝ` with $\frac{|B|^2}{20\sqrt{5}} \le \Lambda_s(G, B)$. -/
theorem AdmitsFlowSurfaceDrawing.exists_weight_lambdaRatio_ge_of_genus_zero
    {G : SimpleGraph V} [DecidableRel G.Adj] {B : Finset V}
    (hdraw : G.AdmitsFlowSurfaceDrawing B 0) (hB : 2 ≤ B.card)
    (hreach : ∀ u ∈ B, ∀ v ∈ B, G.Reachable u v) :
    ∃ s : V → ℝ, (∀ v : V, 0 ≤ s v) ∧
      con2LowerBoundConst * (B.card : ℝ) ^ 2 ≤ G.lambdaRatio B s := by
  obtain ⟨Fstar, sstar, hFstar, hsstar, heq, _, _⟩ :=
    G.exists_optimal_flow_and_weight_eq B hB hreach
  exact ⟨sstar, hsstar, heq ▸ hdraw.flowCongestionTwo_ge_of_genus_zero hFstar hB⟩

/-- **Optimal dual vertex-weight ratio lower bound ($g \ge 1$)**: under pairwise reachability of
`B` with `2 ≤ B.card` and genus-$g$ flow-induced surface drawings on `B`, there exists a
nonnegative vertex weight `s : V → ℝ` with $\frac{|B|^2}{20\sqrt{5g}} \le \Lambda_s(G, B)$. -/
theorem AdmitsFlowSurfaceDrawing.exists_weight_lambdaRatio_ge_div_sqrt_genus_of_pos
    {G : SimpleGraph V} [DecidableRel G.Adj] {B : Finset V} {g : ℕ}
    (hdraw : G.AdmitsFlowSurfaceDrawing B g) (hg : 1 ≤ g) (hB : 2 ≤ B.card)
    (hreach : ∀ u ∈ B, ∀ v ∈ B, G.Reachable u v) :
    ∃ s : V → ℝ, (∀ v : V, 0 ≤ s v) ∧
      con2LowerBoundConst * (B.card : ℝ) ^ 2 / Real.sqrt (g : ℝ) ≤ G.lambdaRatio B s := by
  obtain ⟨Fstar, sstar, hFstar, hsstar, heq, _, _⟩ :=
    G.exists_optimal_flow_and_weight_eq B hB hreach
  exact ⟨sstar, hsstar, heq ▸ hdraw.flowCongestionTwo_ge_div_sqrt_genus_of_pos hg hFstar hB⟩

/-- **Unified optimal dual vertex-weight ratio lower bound ($g \ge 0$)**: under pairwise
reachability of `B` with `2 ≤ B.card` and genus-$g$ flow-induced surface drawings on `B`, there
exists a nonnegative vertex weight `s : V → ℝ` with
$\frac{|B|^2}{20\sqrt{5(g + 1)}} \le \Lambda_s(G, B)$. -/
theorem AdmitsFlowSurfaceDrawing.exists_weight_lambdaRatio_ge_div_sqrt_genus_add_one
    {G : SimpleGraph V} [DecidableRel G.Adj] {B : Finset V} {g : ℕ}
    (hdraw : G.AdmitsFlowSurfaceDrawing B g) (hB : 2 ≤ B.card)
    (hreach : ∀ u ∈ B, ∀ v ∈ B, G.Reachable u v) :
    ∃ s : V → ℝ, (∀ v : V, 0 ≤ s v) ∧
      con2LowerBoundConst * (B.card : ℝ) ^ 2 / Real.sqrt ((g : ℝ) + 1) ≤ G.lambdaRatio B s := by
  obtain ⟨Fstar, sstar, hFstar, hsstar, heq, _, _⟩ :=
    G.exists_optimal_flow_and_weight_eq B hB hreach
  exact ⟨sstar, hsstar, heq ▸ hdraw.flowCongestionTwo_ge_div_sqrt_genus_add_one hFstar hB⟩

/-- Nontrivial separation witness on `Fin 4` and `Fin 5`: `K_4` satisfies
`AdmitsFlowSurfaceDrawing ⊤ Finset.univ 0` while `K_5` fails it (since `graphGenus(K_5) ≥ 1`). -/
theorem exists_admitsFlowSurfaceDrawing_and_not_fin5 :
    (⊤ : SimpleGraph (Fin 4)).AdmitsFlowSurfaceDrawing Finset.univ 0 ∧
    ¬ (⊤ : SimpleGraph (Fin 5)).AdmitsFlowSurfaceDrawing Finset.univ 0 := by
  refine ⟨admitsFlowSurfaceDrawing_of_card_le_four
      (by rw [PaperLib.SimpleGraph.graphGenus_completeGraph_fin4]) (by simp), fun h ↦ ?_⟩
  have h1 := PaperLib.SimpleGraph.one_le_graphGenus_completeGraph_fin5
  have h0 : (completeGraph (Fin 5)).graphGenus ≤ 0 := h.1
  omega

end FlowSurfaceCrossing

end SimpleGraph
