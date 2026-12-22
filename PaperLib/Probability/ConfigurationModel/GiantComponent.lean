module

public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Probability.ConfigurationModel.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Probability.GeneratingFunction

import PaperLib.Probability.Combinatorics.ConfigurationModel.GiantSubcritical
import PaperLib.Probability.Combinatorics.ConfigurationModel.GiantSupercritical
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue

/-!
# Giant Component Phase Transition in the Configuration Model

Graduate textbook exposition of the Janson–Luczak giant component theorem in $\mathbb{CM}(d)$:
multigraph valencies, component observables and reindexing equivariance, $p$-regular degree
sequences, PGF calculus and extinction fixed-point uniqueness, the Janson–Luczak phase-transition
theorem with vertex/edge corollaries, and base-case and sharpness theorems under standard Lean
axioms.

## Main declarations

- `Configuration.toGraph`, `Configuration.toGraphSimpleIso`, `Configuration.degree_toGraph`,
  `componentVertFinset`, `componentDegCount`, `componentStubSum`, `componentEdgeCount`,
  `Configuration.largestComponentVertices`, `Configuration.secondComponentVertices`,
  `Configuration.largestComponentOpt`, `Configuration.largestComponentDegVertices`,
  `Configuration.largestComponentEdges`, `Configuration.reindexVerts`.
- `degreeCount`, `IsRegularDegreeSeq`, `pmfMean`, `pmfPGFDeriv`, `hasDerivAt_pgf_toMeasure`,
  `continuousOn_pmfPGFDeriv`, `IsSupercriticalPMF`, `halfEdgeExtinction`,
  `TendstoInConfigProb`, `janson_luczak_giant_component`, `oneReg_giantComponent_baseCase`,
  `hubLeaves_not_tendstoInConfigProb_zero`.

## References

- S. Janson and M. J. Łuczak (2009), *A new approach to the giant component problem*,
  Random Structures & Algorithms **34**(2), 197–216, doi:10.1002/rsa.20231.
* Remco van der Hofstad, Manish Pandey, *Connectivity of random graphs after centrality-based
  vertex removal*, arXiv:2303.16596 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory.ConfigurationModel

open Filter Finset
open scoped ENNReal Graph Sym2 Topology
open PaperLib.ProbabilityTheory.ConfigurationModel

universe u

/-! ### 1. Multigraph Realization and Component Observables -/

namespace Configuration
section Multigraph
variable {V : Type*} {d : V → ℕ}

private theorem sym2_pair_eq_iff (C : Configuration d) (a b : Stub d) :
    s(a, C a) = s(b, C b) ↔ a = b ∨ a = C b := by
  rw [Sym2.eq_iff]; refine ⟨fun h ↦ h.elim (.inl ·.1) (.inr ·.1), ?_⟩
  rintro (rfl | rfl) <;> [exact .inl ⟨rfl, rfl⟩; exact .inr ⟨rfl, C.apply_apply b⟩]

/-- Multigraph realization $\mathcal{G}(C)$ whose edges are matched stub pairs $\{s, C(s)\}$. -/
def toGraph (C : Configuration d) : Graph V (Sym2 (Stub d)) where
  vertexSet := Set.univ
  edgeSet := {e | ∃ s : Stub d, e = s(s, C s)}
  IsLink e u v :=
    ∃ s : Stub d, e = s(s, C s) ∧ ((s.1 = u ∧ (C s).1 = v) ∨ (s.1 = v ∧ (C s).1 = u))
  isLink_symm _ _ :=
    ⟨fun _ _ ↦ by rintro ⟨s, rfl, h | h⟩; exacts [⟨s, rfl, .inr h⟩, ⟨s, rfl, .inl h⟩]⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro _ x y v w ⟨s₁, rfl, h₁⟩ ⟨s₂, hs₂, h₂⟩
    rcases (sym2_pair_eq_iff C s₁ s₂).mp hs₂ with rfl | rfl
    · rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
    · rw [C.apply_apply] at h₁
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
  edge_mem_iff_exists_isLink e :=
    ⟨fun ⟨s, hs⟩ ↦ ⟨s.1, (C s).1, s, hs, .inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, s, hs, _⟩ ↦ ⟨s, hs⟩⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp] theorem vertexSet_toGraph (C : Configuration d) : V(C.toGraph) = Set.univ := by rfl
@[simp] theorem edgeSet_toGraph (C : Configuration d) :
    E(C.toGraph) = {e | ∃ s : Stub d, e = s(s, C s)} := by rfl
@[simp] theorem toGraph_isLink (C : Configuration d) (e : Sym2 (Stub d)) (u v : V) :
    C.toGraph.IsLink e u v ↔
      ∃ s : Stub d, e = s(s, C s) ∧ ((s.1 = u ∧ (C s).1 = v) ∨ (s.1 = v ∧ (C s).1 = u)) := by rfl
private theorem toGraph_isLink_iff_stub (C : Configuration d) (e : Sym2 (Stub d)) (u v : V) :
    C.toGraph.IsLink e u v ↔ ∃ s : Stub d, e = s(s, C s) ∧ s.1 = u ∧ (C s).1 = v := by
  rw [toGraph_isLink]; refine ⟨?_, fun ⟨s, he, hu, hv⟩ ↦ ⟨s, he, .inl ⟨hu, hv⟩⟩⟩
  rintro ⟨s, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨s, rfl, rfl, rfl⟩
  · exact ⟨C s, by rw [C.apply_apply, Sym2.eq_swap], rfl, by rw [C.apply_apply]⟩
@[simp] theorem toGraph_adj (C : Configuration d) (u v : V) :
    C.toGraph.Adj u v ↔ ∃ i : Fin (d u), (C ⟨u, i⟩).1 = v := by
  simp only [Graph.Adj, toGraph_isLink_iff_stub]
  exact ⟨fun ⟨_, ⟨w, i⟩, _, hw, hv⟩ ↦ by cases hw; exact ⟨i, hv⟩,
    fun ⟨i, hv⟩ ↦ ⟨s(⟨u, i⟩, C ⟨u, i⟩), ⟨u, i⟩, rfl, rfl, hv⟩⟩

/-- Canonical graph isomorphism `(C.toGraph).toSimpleGraph ≃g C.toSimpleGraph`. -/
def toGraphSimpleIso (C : Configuration d) : (C.toGraph).toSimpleGraph ≃g C.toSimpleGraph where
  toEquiv := Equiv.Set.univ V
  map_rel_iff' {u v} := by
    change C.toSimpleGraph.Adj u.val v.val ↔ (C.toGraph).toSimpleGraph.Adj u v
    simp [toSimpleGraph_adj, Graph.toSimpleGraph_adj, Subtype.ext_iff, toGraph_adj]

theorem toGraph_reachable_iff (C : Configuration d) (u v : V) :
    (C.toGraph).Reachable u v ↔ C.toSimpleGraph.Reachable u v := by
  rw [← Graph.toSimpleGraph_reachable_iff (G := C.toGraph) (u := ⟨u, trivial⟩)
    (v := ⟨v, trivial⟩)]
  exact ⟨(·.map C.toGraphSimpleIso.toHom), (·.map C.toGraphSimpleIso.symm.toHom)⟩

theorem degree_toGraph (C : Configuration d) (v : V) : (C.toGraph).degree v = d v := by
  classical
  let f (i : Fin (d v)) : Sym2 (Stub d) := s((⟨v, i⟩ : Stub d), C ⟨v, i⟩)
  let I := univ.image f; let L := (univ.filter fun i ↦ (C ⟨v, i⟩).1 = v).image f
  have hI : (I : Set (Sym2 (Stub d))) = C.toGraph.incidenceSet v := by
    ext e; rw [mem_coe, mem_image, Graph.mem_incidenceSet]
    simp only [Graph.Inc, toGraph_isLink_iff_stub, mem_univ, true_and, f]
    exact ⟨fun ⟨i, he⟩ ↦ ⟨(C ⟨v, i⟩).1, ⟨v, i⟩, he.symm, rfl, rfl⟩,
      fun ⟨_, ⟨u, i⟩, he, hu, _⟩ ↦ by cases hu; exact ⟨i, he.symm⟩⟩
  have hL : (L : Set (Sym2 (Stub d))) = C.toGraph.loopSet v := by
    ext e; rw [mem_coe, mem_image, Graph.mem_loopSet]
    change (∃ i ∈ univ.filter _, f i = e) ↔ C.toGraph.IsLink e v v
    simp only [toGraph_isLink_iff_stub, mem_filter, mem_univ, true_and, f]
    exact ⟨fun ⟨i, hi, he⟩ ↦ ⟨⟨v, i⟩, he.symm, rfl, hi⟩,
      fun ⟨⟨u, i⟩, he, hu, hi⟩ ↦ by cases hu; exact ⟨i, hi, he.symm⟩⟩
  have hfib : ∀ e ∈ I, #(univ.filter fun k ↦ f k = e) = 1 + if e ∈ L then 1 else 0 := by
    intro e he; obtain ⟨i, _, rfl⟩ := mem_image.mp he
    by_cases hvi : (C ⟨v, i⟩).1 = v
    · have heL : f i ∈ L := mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hvi⟩, rfl⟩
      let j : Fin (d v) := Fin.cast (congrArg d hvi) (C ⟨v, i⟩).2
      have hCj : C ⟨v, i⟩ = ⟨v, j⟩ := Sigma.ext hvi ((Fin.heq_ext_iff (congrArg d hvi)).mpr rfl)
      have hij : i ≠ j := fun h ↦ C.apply_ne_self ⟨v, i⟩ (by rw [hCj, h])
      have hset : (univ.filter fun k ↦ f k = f i) = {i, j} := by
        ext k; rw [mem_filter, mem_insert, mem_singleton, sym2_pair_eq_iff, hCj]
        simp only [mem_univ, true_and, Sigma.mk.inj_iff, heq_eq_eq]
      simp only [heL, ↓reduceIte, hset, card_pair hij]
    · have heL : f i ∉ L := fun h ↦ by
        obtain ⟨k, hk, hfk⟩ := mem_image.mp h
        rcases (sym2_pair_eq_iff C ⟨v, k⟩ ⟨v, i⟩).mp hfk with h1 | h2
        · cases eq_of_heq (Sigma.mk.inj h1).2; exact hvi (mem_filter.mp hk).2
        · exact hvi (congrArg Sigma.fst h2).symm
      have hset : (univ.filter fun k ↦ f k = f i) = {i} := by
        ext k; rw [mem_filter, mem_singleton, sym2_pair_eq_iff]
        exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h1 ↦ eq_of_heq (Sigma.mk.inj h1).2)
            (fun h2 ↦ absurd (congrArg Sigma.fst h2).symm hvi),
          fun hk ↦ ⟨mem_univ k, .inl (by rw [hk])⟩⟩
      simp only [heL, ↓reduceIte, hset, card_singleton, add_zero]
  have hsum := card_eq_sum_card_fiberwise (f := f) (s := univ) (t := I)
    (fun i _ ↦ mem_image.mpr ⟨i, mem_univ i, rfl⟩)
  rw [C.toGraph.degree_eq_ncard_add_ncard (hI ▸ I.finite_toSet), ← hI, ← hL,
    Set.ncard_coe_finset, Set.ncard_coe_finset]
  rw [card_univ, Fintype.card_fin, sum_congr rfl hfib, sum_add_distrib, sum_const, smul_eq_mul,
    mul_one, sum_boole, filter_mem_eq_inter,
    inter_eq_right.mpr (image_subset_image (filter_subset _ _))] at hsum
  exact hsum.symm
end Multigraph
end Configuration

section ComponentObservables
variable {V : Type*} [Fintype V] {d : V → ℕ}

/-- Finite vertex set $V(K)$ of a connected component $K$ of `C.toSimpleGraph`. -/
noncomputable def componentVertFinset (C : Configuration d)
    (K : C.toSimpleGraph.ConnectedComponent) : Finset V := by
  classical exact univ.filter (· ∈ K.supp)
@[simp] theorem mem_componentVertFinset (C : Configuration d)
    (K : C.toSimpleGraph.ConnectedComponent) (v : V) :
    v ∈ componentVertFinset C K ↔ v ∈ K.supp := by classical simp [componentVertFinset]

/-- Number of vertices of prescribed stub degree $j$ in component $K$. -/
noncomputable def componentDegCount (C : Configuration d)
    (K : C.toSimpleGraph.ConnectedComponent) (j : ℕ) : ℕ :=
  #((componentVertFinset C K).filter fun v ↦ d v = j)
theorem componentDegCount_eq_card_filter (C : Configuration d)
    (K : C.toSimpleGraph.ConnectedComponent) (j : ℕ) :
    componentDegCount C K j = #((componentVertFinset C K).filter fun v ↦ d v = j) := by rfl

/-- Total stub sum $\sum_{v \in V(K)} d(v)$ of a connected component $K$. -/
noncomputable def componentStubSum (C : Configuration d)
    (K : C.toSimpleGraph.ConnectedComponent) : ℕ := ∑ v ∈ componentVertFinset C K, d v
/-- Multigraph edge count $\frac{1}{2} \sum_{v \in V(K)} d(v)$ of a connected component $K$. -/
noncomputable def componentEdgeCount (C : Configuration d)
    (K : C.toSimpleGraph.ConnectedComponent) : ℕ := componentStubSum C K / 2

theorem even_componentStubSum (C : Configuration d)
    (K : C.toSimpleGraph.ConnectedComponent) : Even (componentStubSum C K) := by
  classical
  have hp : ∀ {x : Stub d}, x.1 ∈ K.supp → (C x).1 ∈ K.supp := fun {x} hx ↦ by
    by_cases hne : (C x).1 = x.1; · rwa [hne]
    · exact K.mem_supp_of_adj_mem_supp hx
        ((Configuration.toSimpleGraph_adj C x.1 (C x).1).mpr ⟨Ne.symm hne, x.2, rfl⟩)
  have hev := (FixedPointFreeInvolution.ofFun (α := {x : Stub d // x.1 ∈ componentVertFinset C K})
    (fun x ↦ ⟨C x.val, (mem_componentVertFinset C K _).mpr
      (hp ((mem_componentVertFinset C K _).mp x.property))⟩)
    (fun x ↦ Subtype.ext (C.apply_apply x.val))
    (fun x h ↦ C.apply_ne_self x.val (congrArg Subtype.val h))).even_card
  rwa [Fintype.card_subtype, card_filter_stub_fst_mem] at hev

theorem two_mul_componentEdgeCount (C : Configuration d) (K : C.toSimpleGraph.ConnectedComponent) :
    2 * componentEdgeCount C K = ∑ v ∈ componentVertFinset C K, d v := by
  obtain ⟨m, hm⟩ := even_componentStubSum C K; rw [componentEdgeCount, ← componentStubSum]; omega
theorem sum_componentDegCount (C : Configuration d) (K : C.toSimpleGraph.ConnectedComponent) :
    ∑ j ∈ univ.image d, componentDegCount C K j = #(componentVertFinset C K) := by
  simp_rw [componentDegCount_eq_card_filter]
  exact (card_eq_sum_card_fiberwise (fun v _ ↦ mem_image.mpr ⟨v, mem_univ v, rfl⟩)).symm
theorem sum_mul_componentDegCount (C : Configuration d) (K : C.toSimpleGraph.ConnectedComponent) :
    ∑ j ∈ univ.image d, j * componentDegCount C K j = 2 * componentEdgeCount C K := by
  rw [two_mul_componentEdgeCount, ← sum_fiberwise_of_maps_to (g := d)
    (fun v _ ↦ mem_image.mpr ⟨v, mem_univ v, rfl⟩)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [componentDegCount_eq_card_filter, sum_congr rfl (fun v hv ↦ (mem_filter.mp hv).2),
    sum_const, smul_eq_mul, mul_comm]

private noncomputable def compFinset (C : Configuration d) :
    Finset C.toSimpleGraph.ConnectedComponent := by
  classical exact univ.image C.toSimpleGraph.connectedComponentMk
private theorem mem_compFinset (C : Configuration d) (K : C.toSimpleGraph.ConnectedComponent) :
    K ∈ compFinset C := by
  classical
  induction K using SimpleGraph.ConnectedComponent.ind with
  | h v => exact mem_image_of_mem _ (mem_univ v)

namespace Configuration
/-- Vertex count $v_1(C)$ of a largest connected component of `C.toSimpleGraph` (`0` if empty). -/
noncomputable def largestComponentVertices (C : Configuration d) : ℕ :=
  (compFinset C).sup fun K ↦ #(componentVertFinset C K)
/-- Vertex count $v_2(C)$ of a second-largest connected component of `C.toSimpleGraph`. -/
noncomputable def secondComponentVertices (C : Configuration d) : ℕ := by
  classical
  exact ((compFinset C ×ˢ compFinset C).filter fun p ↦
    p.1 ≠ p.2 ∧ #(componentVertFinset C p.1) = C.largestComponentVertices).sup
    fun p ↦ #(componentVertFinset C p.2)
/-- Selected connected component achieving `largestComponentVertices` when `V` is nonempty. -/
noncomputable def largestComponentOpt (C : Configuration d) :
    Option C.toSimpleGraph.ConnectedComponent := by
  classical
  exact if h : ∃ K, #(componentVertFinset C K) = C.largestComponentVertices then some h.choose
    else none
/-- Number of degree-$j$ vertices in the selected largest component of `C`. -/
noncomputable def largestComponentDegVertices (C : Configuration d) (j : ℕ) : ℕ :=
  match C.largestComponentOpt with | some K => componentDegCount C K j | none => 0
/-- Number of multigraph edges in the selected largest component of `C`. -/
noncomputable def largestComponentEdges (C : Configuration d) : ℕ :=
  match C.largestComponentOpt with | some K => componentEdgeCount C K | none => 0

private theorem card_comp_le_largest (C : Configuration d)
    (K : C.toSimpleGraph.ConnectedComponent) :
    #(componentVertFinset C K) ≤ C.largestComponentVertices :=
  Finset.le_sup (f := fun K ↦ #(componentVertFinset C K)) (mem_compFinset C K)
private theorem le_second_of_ne (C : Configuration d) {K₁ K₂ : C.toSimpleGraph.ConnectedComponent}
    (hne : K₁ ≠ K₂) (hK₁ : #(componentVertFinset C K₁) = C.largestComponentVertices) :
    #(componentVertFinset C K₂) ≤ C.secondComponentVertices := by
  classical
  rw [secondComponentVertices]
  refine Finset.le_sup (f := fun p ↦ #(componentVertFinset C p.2)) (b := (K₁, K₂)) ?_
  rw [mem_filter, mem_product]; exact ⟨⟨mem_compFinset C K₁, mem_compFinset C K₂⟩, hne, hK₁⟩
private theorem exists_largestOpt_of_nonempty [Nonempty V] (C : Configuration d) :
    ∃ K : C.toSimpleGraph.ConnectedComponent,
      C.largestComponentOpt = some K ∧ #(componentVertFinset C K) = C.largestComponentVertices := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hex : ∃ K, #(componentVertFinset C K) = C.largestComponentVertices := by
    obtain ⟨K, _, hK⟩ := Finset.exists_mem_eq_sup (compFinset C)
      ⟨_, mem_compFinset C (C.toSimpleGraph.connectedComponentMk v)⟩
      (fun K ↦ #(componentVertFinset C K))
    exact ⟨K, hK.symm⟩
  exact ⟨hex.choose, by simp only [largestComponentOpt, hex, ↓reduceDIte], hex.choose_spec⟩
private theorem empty_comp_props [IsEmpty V] (C : Configuration d) :
    C.largestComponentOpt = none ∧ compFinset C = ∅ := by
  have hno : ¬∃ K : C.toSimpleGraph.ConnectedComponent,
      #(componentVertFinset C K) = C.largestComponentVertices := fun ⟨K, _⟩ ↦ K.ind isEmptyElim
  exact ⟨by simp only [largestComponentOpt, hno, ↓reduceDIte],
    eq_empty_iff_forall_notMem.mpr fun K _ ↦ K.ind isEmptyElim⟩

theorem existsUnique_largestComponent_of_lt (C : Configuration d)
    (hlt : C.secondComponentVertices < C.largestComponentVertices) :
    ∃! K : C.toSimpleGraph.ConnectedComponent,
      #(componentVertFinset C K) = C.largestComponentVertices := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp [largestComponentVertices, (empty_comp_props C).2] at hlt
  obtain ⟨K, _, hK⟩ := C.exists_largestOpt_of_nonempty
  refine ⟨K, hK, fun K' hK' ↦ by_contra fun hne ↦ ?_⟩
  have hle := C.le_second_of_ne (Ne.symm hne) hK; omega
theorem largestComponentOpt_eq_some_of_lt (C : Configuration d)
    (hlt : C.secondComponentVertices < C.largestComponentVertices)
    {K : C.toSimpleGraph.ConnectedComponent}
    (hK : #(componentVertFinset C K) = C.largestComponentVertices) :
    C.largestComponentOpt = some K := by
  obtain ⟨_, _, huniq⟩ := C.existsUnique_largestComponent_of_lt hlt
  have hex : ∃ K', #(componentVertFinset C K') = C.largestComponentVertices := ⟨K, hK⟩
  simp only [largestComponentOpt, hex, ↓reduceDIte]
  exact congrArg some ((huniq hex.choose hex.choose_spec).trans (huniq K hK).symm)
theorem sum_largestComponentDegVertices (C : Configuration d) :
    ∑ j ∈ univ.image d, C.largestComponentDegVertices j = C.largestComponentVertices := by
  rcases isEmpty_or_nonempty V with _ | _
  · obtain ⟨h1, h2⟩ := empty_comp_props C
    simp [largestComponentDegVertices, h1, largestComponentVertices, h2]
  · obtain ⟨K, hopt, hK⟩ := C.exists_largestOpt_of_nonempty
    simp only [largestComponentDegVertices, hopt]; exact (sum_componentDegCount C K).trans hK
theorem sum_mul_largestComponentDegVertices (C : Configuration d) :
    ∑ j ∈ univ.image d, j * C.largestComponentDegVertices j = 2 * C.largestComponentEdges := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp [largestComponentDegVertices, largestComponentEdges, (empty_comp_props C).1]
  · obtain ⟨K, hopt, _⟩ := C.exists_largestOpt_of_nonempty
    simp only [largestComponentDegVertices, largestComponentEdges, hopt]
    exact sum_mul_componentDegCount C K
end Configuration
end ComponentObservables

namespace Configuration
section Reindex
variable {V W : Type*} {d : V → ℕ} {d' : W → ℕ}

/-- Stub equivalence induced by a degree-preserving vertex bijection $e : V \simeq W$. -/
def stubReindex (e : V ≃ W) (hd : ∀ v, d v = d' (e v)) : Stub d ≃ Stub d' where
  toFun s := ⟨e s.1, Fin.cast (hd s.1) s.2⟩
  invFun s' := ⟨e.symm s'.1, Fin.cast (by rw [hd, e.apply_symm_apply]) s'.2⟩
  left_inv := fun ⟨v, _⟩ ↦ Sigma.ext (e.symm_apply_apply v)
    ((Fin.heq_ext_iff (congrArg d (e.symm_apply_apply v))).mpr rfl)
  right_inv := fun ⟨w, _⟩ ↦ Sigma.ext (e.apply_symm_apply w)
    ((Fin.heq_ext_iff (congrArg d' (e.apply_symm_apply w))).mpr rfl)

/-- Bijection between configuration spaces induced by $e : V \simeq W$ with $d(v) = d'(e(v))$. -/
def reindexVerts (e : V ≃ W) (hd : ∀ v, d v = d' (e v)) : Configuration d ≃ Configuration d' where
  toFun C := FixedPointFreeInvolution.ofFun
    (fun s' ↦ stubReindex e hd (C ((stubReindex e hd).symm s'))) (fun _ ↦ by simp)
    (fun s' h ↦ C.apply_ne_self ((stubReindex e hd).symm s')
      ((stubReindex e hd).injective (h.trans ((stubReindex e hd).apply_symm_apply s').symm)))
  invFun C' := FixedPointFreeInvolution.ofFun
    (fun s ↦ (stubReindex e hd).symm (C' (stubReindex e hd s))) (fun _ ↦ by simp)
    (fun s h ↦ C'.apply_ne_self (stubReindex e hd s)
      ((stubReindex e hd).symm.injective (h.trans ((stubReindex e hd).symm_apply_apply s).symm)))
  left_inv _ := FixedPointFreeInvolution.ext fun _ ↦ by simp
  right_inv _ := FixedPointFreeInvolution.ext fun _ ↦ by simp
private theorem reindexVerts_apply (e : V ≃ W) (hd : ∀ v, d v = d' (e v)) (C : Configuration d)
    (s' : Stub d') : reindexVerts e hd C s' = stubReindex e hd (C ((stubReindex e hd).symm s')) :=
  rfl

theorem configProb_reindexVerts [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : V ≃ W) (hd : ∀ v, d v = d' (e v)) (P : Configuration d' → Prop) [DecidablePred P] :
    configProb d (fun C ↦ P (reindexVerts e hd C)) = configProb d' P := by
  rw [configProb_def, configProb_def, Fintype.card_congr (reindexVerts e hd)]; congr 2
  exact card_bij (fun C _ ↦ reindexVerts e hd C)
    (fun _ hC ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hC).2⟩)
    (fun _ _ _ _ h ↦ (reindexVerts e hd).injective h)
    (fun C' hC' ↦ ⟨(reindexVerts e hd).symm C',
      mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hC').2⟩,
      (reindexVerts e hd).apply_symm_apply C'⟩)

/-- Graph isomorphism `C.toSimpleGraph ≃g (reindexVerts e hd C).toSimpleGraph` along `e`. -/
def reindexSimpleIso (e : V ≃ W) (hd : ∀ v, d v = d' (e v)) (C : Configuration d) :
    C.toSimpleGraph ≃g (reindexVerts e hd C).toSimpleGraph where
  toEquiv := e
  map_rel_iff' {u v} := by
    have hsr (j : Fin (d' (e u))) :
        (stubReindex e hd).symm ⟨e u, j⟩ = ⟨u, Fin.cast (hd u).symm j⟩ :=
      (stubReindex e hd).symm_apply_eq.mpr (by simp [stubReindex])
    simp only [toSimpleGraph_adj, ne_eq, e.injective.eq_iff]
    refine and_congr_right fun _ ↦ ⟨fun ⟨j, hj⟩ ↦ ⟨Fin.cast (hd u).symm j, ?_⟩,
      fun ⟨i, hi⟩ ↦ ⟨Fin.cast (hd u) i, ?_⟩⟩
    · rw [reindexVerts_apply, hsr] at hj; exact e.injective hj
    · change (reindexVerts e hd C (stubReindex e hd ⟨u, i⟩)).1 = e v
      rw [reindexVerts_apply, (stubReindex e hd).symm_apply_apply]; exact congrArg e hi

theorem card_componentVertFinset_reindex [Fintype V] [Fintype W] (e : V ≃ W)
    (hd : ∀ v, d v = d' (e v)) (C : Configuration d) (K : C.toSimpleGraph.ConnectedComponent) :
    #(componentVertFinset (reindexVerts e hd C)
      ((C.reindexSimpleIso e hd).connectedComponentEquiv K)) = #(componentVertFinset C K) := by
  have hm (v : V) : e v ∈ ((C.reindexSimpleIso e hd).connectedComponentEquiv K).supp ↔ v ∈ K.supp :=
    SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp
      (φ := C.reindexSimpleIso e hd) (v := v) (C := K)
  refine card_bij (fun w _ ↦ e.symm w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ e.symm.injective h)
    (fun v hv ↦ ⟨e v, ?_, e.symm_apply_apply v⟩)
  · rw [mem_componentVertFinset] at hw ⊢; rwa [← hm, e.apply_symm_apply]
  · rw [mem_componentVertFinset] at hv ⊢; rwa [hm]
theorem largestComponentVertices_reindexVerts [Fintype V] [Fintype W] (e : V ≃ W)
    (hd : ∀ v, d v = d' (e v)) (C : Configuration d) :
    (reindexVerts e hd C).largestComponentVertices = C.largestComponentVertices := by
  refine le_antisymm (Finset.sup_le fun K' _ ↦ ?_) (Finset.sup_le fun K _ ↦ ?_)
  · obtain ⟨K, rfl⟩ := (C.reindexSimpleIso e hd).connectedComponentEquiv.surjective K'
    rw [card_componentVertFinset_reindex]; exact C.card_comp_le_largest K
  · rw [← card_componentVertFinset_reindex e hd C K]
    exact (reindexVerts e hd C).card_comp_le_largest _
private theorem secondComponentVertices_reindex_le [Fintype V] [Fintype W] (e : V ≃ W)
    (hd : ∀ v, d v = d' (e v)) (C : Configuration d) :
    C.secondComponentVertices ≤ (reindexVerts e hd C).secondComponentVertices := by
  classical
  let φ := (C.reindexSimpleIso e hd).connectedComponentEquiv
  rw [secondComponentVertices]; refine Finset.sup_le fun p hp ↦ ?_
  obtain ⟨_, hne, hmax⟩ := mem_filter.mp hp; rw [← card_componentVertFinset_reindex e hd C p.2]
  exact (reindexVerts e hd C).le_second_of_ne (fun h ↦ hne (φ.injective h))
    (by rw [card_componentVertFinset_reindex, largestComponentVertices_reindexVerts, hmax])
theorem secondComponentVertices_reindexVerts [Fintype V] [Fintype W] (e : V ≃ W)
    (hd : ∀ v, d v = d' (e v)) (C : Configuration d) :
    (reindexVerts e hd C).secondComponentVertices = C.secondComponentVertices := by
  have hd' : ∀ w, d' w = d (e.symm w) := fun w ↦ by rw [hd, e.apply_symm_apply]
  have hsymm : reindexVerts e.symm hd' (reindexVerts e hd C) = C := by
    have h1 : ∀ s', stubReindex e.symm hd' s' = (stubReindex e hd).symm s' := fun ⟨_, _⟩ ↦ rfl
    have h2 : ∀ s, (stubReindex e.symm hd').symm s = stubReindex e hd s := fun ⟨_, _⟩ ↦ rfl
    apply FixedPointFreeInvolution.ext; intro s
    simp only [reindexVerts_apply, h1, h2, Equiv.symm_apply_apply]
  have hback := secondComponentVertices_reindex_le e.symm hd' (reindexVerts e hd C)
  rw [hsymm] at hback; exact le_antisymm hback (secondComponentVertices_reindex_le e hd C)
theorem largestComponentOpt_reindexVerts_of_lt [Fintype V] [Fintype W] (e : V ≃ W)
    (hd : ∀ v, d v = d' (e v)) (C : Configuration d)
    (hlt : C.secondComponentVertices < C.largestComponentVertices) :
    (reindexVerts e hd C).largestComponentOpt =
      Option.map (C.reindexSimpleIso e hd).connectedComponentEquiv C.largestComponentOpt := by
  obtain ⟨K, hK, _⟩ := C.existsUnique_largestComponent_of_lt hlt
  have hlt' : (reindexVerts e hd C).secondComponentVertices <
      (reindexVerts e hd C).largestComponentVertices := by
    rwa [secondComponentVertices_reindexVerts, largestComponentVertices_reindexVerts]
  rw [C.largestComponentOpt_eq_some_of_lt hlt hK, Option.map_some]
  exact (reindexVerts e hd C).largestComponentOpt_eq_some_of_lt hlt'
    (by rw [card_componentVertFinset_reindex, largestComponentVertices_reindexVerts, hK])
end Reindex
end Configuration

/-! ### 2. Regular Degree Sequences, Generating Functions, and Extinction Fixed Point -/

/-- Number of vertices in $V$ of prescribed stub degree $j$. -/
def degreeCount {V : Type*} [Fintype V] (d : V → ℕ) (j : ℕ) : ℕ := #(univ.filter (d · = j))
theorem sum_degreeCount {V : Type*} [Fintype V] (d : V → ℕ) :
    ∑ j ∈ univ.image d, degreeCount d j = Fintype.card V := by
  rw [← card_univ]
  exact (card_eq_sum_card_fiberwise (f := d) (fun v _ ↦ mem_image.mpr ⟨v, mem_univ v, rfl⟩)).symm
theorem sum_mul_degreeCount {V : Type*} [Fintype V] (d : V → ℕ) :
    ∑ j ∈ univ.image d, j * degreeCount d j = degreeSequenceSum d := by
  rw [degreeSequenceSum_def, ← sum_fiberwise_of_maps_to (g := d)
    (fun v _ ↦ mem_image.mpr ⟨v, mem_univ v, rfl⟩)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [degreeCount, sum_congr rfl (fun v hv ↦ (mem_filter.mp hv).2), sum_const, smul_eq_mul,
    mul_comm]
theorem largestComponentDegVertices_le_degreeCount {V : Type*} [Fintype V] {d : V → ℕ}
    (C : Configuration d) (j : ℕ) : C.largestComponentDegVertices j ≤ degreeCount d j := by
  cases h : C.largestComponentOpt with
  | none => simp [Configuration.largestComponentDegVertices, h]
  | some K =>
    simp only [Configuration.largestComponentDegVertices, h, componentDegCount_eq_card_filter,
      degreeCount]
    exact card_le_card fun v hv ↦ mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩

/-- Janson–Luczak regularity of $(V_n, d_n)$ with limiting degree distribution $p$. -/
structure IsRegularDegreeSeq {V : ℕ → Type u} [∀ n, Fintype (V n)]
    (d : ∀ n, V n → ℕ) (p : PMF ℕ) : Prop where
  /-- The vertex count $|V_n|$ diverges to $+\infty$. -/
  tendsto_card : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop
  /-- The total stub sum $\sum_{v \in V_n} d_n(v)$ is eventually even. -/
  eventually_even : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))
  /-- The limiting degree distribution $p$ has finite first moment. -/
  summable_mean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)
  /-- Empirical degree proportions converge pointwise to $p(j)$. -/
  tendsto_prop : ∀ j : ℕ, Tendsto
    (fun n ↦ (degreeCount (d n) j : ℝ) / (Fintype.card (V n) : ℝ)) atTop (nhds (p j).toReal)
  /-- Empirical average degree converges to the mean of $p$. -/
  tendsto_mean : Tendsto (fun n ↦ (degreeSequenceSum (d n) : ℝ) / (Fintype.card (V n) : ℝ))
    atTop (nhds (∑' j : ℕ, (j : ℝ) * (p j).toReal))

/-- Mean $\mu_p = \sum_{j = 0}^\infty j p(j)$ of a degree distribution $p$ on $\mathbb{N}$. -/
noncomputable def pmfMean (p : PMF ℕ) : ℝ := ∑' j : ℕ, (j : ℝ) * (p j).toReal
/-- Formal derivative $g_p'(s) = \sum_{j = 0}^\infty (j + 1) p(j + 1) s^j$ of
`TauCeti.Probability.pgf id p.toMeasure`, extending continuously to `[0, 1]`. -/
noncomputable def pmfPGFDeriv (p : PMF ℕ) (s : ℝ) : ℝ :=
  ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (p (j + 1)).toReal * s ^ j
theorem pmfPGFDeriv_eq_tsum_sub_one (p : PMF ℕ) (s : ℝ) :
    pmfPGFDeriv p s = ∑' j : ℕ, (j : ℝ) * (p j).toReal * s ^ (j - 1) :=
  Nat.succ_injective.tsum_eq (f := fun j ↦ (j : ℝ) * (p j).toReal * s ^ (j - 1)) fun j hj ↦ by
    rcases j with _ | j <;> [exact absurd (by simp) hj; exact ⟨j, rfl⟩]
private theorem summable_pmf_toReal (p : PMF ℕ) : Summable (fun j : ℕ ↦ (p j).toReal) :=
  ENNReal.summable_toReal p.tsum_coe_ne_top
private theorem tsum_pmf_toReal (p : PMF ℕ) : (∑' j : ℕ, (p j).toReal) = 1 := by
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]
@[simp] theorem pmfPGFDeriv_zero (p : PMF ℕ) : pmfPGFDeriv p 0 = (p 1).toReal := by
  rw [pmfPGFDeriv, tsum_eq_single 0 (fun j hj ↦ by simp [zero_pow hj])]; simp
@[simp] theorem pmfPGFDeriv_one (p : PMF ℕ) : pmfPGFDeriv p 1 = pmfMean p := by
  simp [pmfPGFDeriv_eq_tsum_sub_one, pmfMean]

theorem hasDerivAt_pgf_toMeasure (p : PMF ℕ) {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (TauCeti.Probability.pgf id p.toMeasure) (pmfPGFDeriv p s) s := by
  have hd := (TauCeti.Probability.analyticOnNhd_pgf p.toMeasure s hs).differentiableAt.hasDerivAt
  have hsum := (TauCeti.Probability.hasSum_deriv_pgf p.toMeasure (abs_lt.mpr hs)).tsum_eq
  have heq : deriv (TauCeti.Probability.pgf id p.toMeasure) s = pmfPGFDeriv p s := by
    rw [← hsum, pmfPGFDeriv]
    congr 1; ext j
    simp [MeasureTheory.measureReal_def, PMF.toMeasure_apply_singleton]
  rwa [heq] at hd

/-- Supercriticality condition $p(1) < \sum_{j \ge 3} j(j - 2) p(j)$ in $[0, \infty]$. -/
def IsSupercriticalPMF (p : PMF ℕ) : Prop :=
  (p 1 : ℝ≥0∞) < ∑' j : ℕ, if 3 ≤ j then ((j * (j - 2) : ℕ) : ℝ≥0∞) * p j else 0
/-- Half-edge extinction probability $\xi_p \in [0, 1]$, the least root of $g_p'(s) = \mu_p s$
in $(0, 1]$ when $p(1) > 0$. -/
noncomputable def halfEdgeExtinction (p : PMF ℕ) : ℝ :=
  if p 1 = 0 then @ite _ (IsSupercriticalPMF p) (Classical.propDecidable _) 0 1
  else sInf {s : ℝ | s ∈ Set.Ioc 0 1 ∧ pmfPGFDeriv p s = pmfMean p * s}
private theorem tendsto_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact (hf i (mem_insert_self i s)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

section PGFTheory
variable {p : PMF ℕ}

theorem continuousOn_pmfPGFDeriv (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) :
    ContinuousOn (pmfPGFDeriv p) (Set.Icc 0 1) := by
  have hshift : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * (p (j + 1)).toReal) := by
    exact_mod_cast (summable_nat_add_iff 1).mpr hmean
  refine continuousOn_tsum (fun j ↦ continuousOn_const.mul (continuousOn_pow j)) hshift
    fun j s hs ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (pow_nonneg hs.1 j)]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs.1 hs.2)

private noncomputable def tailE (p : PMF ℕ) (j : ℕ) : ℝ≥0∞ :=
  if 3 ≤ j then ((j * (j - 2) : ℕ) : ℝ≥0∞) * p j else 0
private theorem tailE_ne_top (p : PMF ℕ) (j : ℕ) : tailE p j ≠ ⊤ := by
  dsimp [tailE]; split_ifs
  · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (p.apply_ne_top j)
  · exact ENNReal.zero_ne_top
private theorem tailE_toReal (p : PMF ℕ) (j : ℕ) :
    (tailE p j).toReal = if 3 ≤ j then ((j * (j - 2) : ℕ) : ℝ) * (p j).toReal else 0 := by
  dsimp [tailE]; split_ifs <;> [rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl]

theorem isSupercriticalPMF_iff_tsum_pos
    (h2 : Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * (p j).toReal)) :
    IsSupercriticalPMF p ↔ 0 < ∑' j : ℕ, (j : ℝ) * ((j : ℝ) - 2) * (p j).toReal := by
  have h1 : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_self_pow two_ne_zero j) ENNReal.toReal_nonneg) h2
  have htsum : Summable (fun j ↦ (tailE p j).toReal) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg) (fun j ↦ ?_) h2
    rw [tailE_toReal]; split_ifs
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast
        (Nat.mul_le_mul_left j (Nat.sub_le j 2)).trans_eq (sq j).symm) ENNReal.toReal_nonneg
    · positivity
  have ht_top : (∑' j, tailE p j) ≠ ⊤ := by
    have heq : (∑' j, tailE p j) = ENNReal.ofReal (∑' j, (tailE p j).toReal) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) htsum]
      exact tsum_congr fun j ↦ (ENNReal.ofReal_toReal (tailE_ne_top p j)).symm
    rw [heq]; exact ENNReal.ofReal_ne_top
  have hfull : Summable (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 2) * (p j).toReal) := by
    have : (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 2) * (p j).toReal) =
        fun j : ℕ ↦ (j : ℝ) ^ 2 * (p j).toReal - 2 * ((j : ℝ) * (p j).toReal) := by ext j; ring
    rw [this]; exact h2.sub (h1.mul_left 2)
  have hsplit : (∑' j : ℕ, (j : ℝ) * ((j : ℝ) - 2) * (p j).toReal) =
      -(p 1).toReal + ∑' j, (tailE p j).toReal := by
    have hd : (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 2) * (p j).toReal - (tailE p j).toReal) =
        fun j : ℕ ↦ if j = 1 then -(p 1).toReal else 0 := by
      ext j; rw [tailE_toReal]; rcases j with _ | _ | _ | j <;> [simp; norm_num; norm_num; skip]
      simp only [show 3 ≤ j + 3 by omega, ↓reduceIte, show j + 3 ≠ 1 by omega,
        show j + 3 - 2 = j + 1 by omega]; push_cast; ring
    have hsub := hfull.tsum_sub htsum; rw [hd, tsum_ite_eq] at hsub; linarith
  change p 1 < ∑' j, tailE p j ↔ _
  rw [← ENNReal.toReal_lt_toReal (p.apply_ne_top 1) ht_top,
    ENNReal.tsum_toReal_eq (tailE_ne_top p), hsplit]
  constructor <;> intro h <;> linarith

theorem halfEdgeExtinction_of_pos (hp1 : 0 < p 1) :
    halfEdgeExtinction p = sInf {s : ℝ | s ∈ Set.Ioc 0 1 ∧ pmfPGFDeriv p s = pmfMean p * s} :=
  ite_eq_right_iff.mpr fun h ↦ (hp1.ne' h).elim
private noncomputable def slopeAux (p : PMF ℕ) (s : ℝ) : ℝ :=
  ∑' j : ℕ, if 3 ≤ j then (j : ℝ) * (p j).toReal * ∑ i ∈ range (j - 2), s ^ (i + 1) else 0
private theorem geom_aux (k : ℕ) (s : ℝ) :
    (1 - s) * ∑ i ∈ range k, s ^ (i + 1) = s - s ^ (k + 1) := by
  induction k with | zero => simp | succ k ih => rw [sum_range_succ, mul_add, ih]; ring
private theorem summable_slopeAux (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    {s : ℝ} (hs : s ∈ Set.Ico 0 1) :
    Summable (fun j : ℕ ↦
      if 3 ≤ j then (j : ℝ) * (p j).toReal * ∑ i ∈ range (j - 2), s ^ (i + 1) else 0) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  refine Summable.of_nonneg_of_le (fun _ ↦ ?_) (fun j ↦ ?_) (hmean.mul_right (1 - s)⁻¹)
  · split_ifs <;> [exact mul_nonneg (by positivity)
      (sum_nonneg fun _ _ ↦ pow_nonneg hs.1 _); exact le_rfl]
  · split_ifs
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← one_div, le_div_iff₀' h1s, geom_aux]; linarith [pow_nonneg hs.1 (j - 2 + 1), hs.2]
    · exact mul_nonneg (by positivity) (inv_nonneg.mpr h1s.le)

private theorem deriv_sub_mean_eq (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    {s : ℝ} (hs : s ∈ Set.Ico 0 1) :
    pmfPGFDeriv p s - pmfMean p * s = (1 - s) * ((p 1).toReal - slopeAux p s) := by
  have hs_d : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal * s ^ (j - 1)) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (pow_nonneg hs.1 _))
      (fun _ ↦ mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs.1 hs.2.le)) hmean
  rw [pmfPGFDeriv_eq_tsum_sub_one, pmfMean, ← tsum_mul_right, ← hs_d.tsum_sub (hmean.mul_right s)]
  have hterm : (fun j : ℕ ↦ (j : ℝ) * (p j).toReal * s ^ (j - 1) - (j : ℝ) * (p j).toReal * s) =
      fun j : ℕ ↦ (if j = 1 then (1 - s) * (p 1).toReal else 0) - (1 - s) *
        (if 3 ≤ j then (j : ℝ) * (p j).toReal * ∑ i ∈ range (j - 2), s ^ (i + 1) else 0) := by
    ext j; rcases j with _ | _ | _ | j
    · simp
    · simp; ring
    · simp
    · rw [show j + 1 + 1 + 1 = j + 3 from rfl]
      simp only [show j + 3 ≠ 1 by omega, ↓reduceIte, show 3 ≤ j + 3 by omega, zero_sub,
        show j + 3 - 1 = j + 2 by omega, show j + 3 - 2 = j + 1 by omega]
      calc ((j + 3 : ℕ) : ℝ) * (p (j + 3)).toReal * s ^ (j + 2) -
              ((j + 3 : ℕ) : ℝ) * (p (j + 3)).toReal * s
          = -(((j + 3 : ℕ) : ℝ) * (p (j + 3)).toReal * (s - s ^ (j + 2))) := by ring
        _ = -((1 - s) * (((j + 3 : ℕ) : ℝ) * (p (j + 3)).toReal *
              ∑ i ∈ range (j + 1), s ^ (i + 1))) := by rw [← geom_aux (j + 1) s]; ring
  rw [hterm, Summable.tsum_sub (summable_of_ne_finset_zero (s := {1}) fun j hj ↦ by
      simp [notMem_singleton.mp hj]) ((summable_slopeAux hmean hs).mul_left (1 - s)),
    tsum_ite_eq, tsum_mul_left, slopeAux]; ring

theorem pmfPGFDeriv_eq_mul_iff_of_not_supercritical
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hp1 : 0 < p 1)
    (hnsup : ¬ IsSupercriticalPMF p) {s : ℝ} (hs : s ∈ Set.Ioc 0 1) :
    pmfPGFDeriv p s = pmfMean p * s ↔ s = 1 := by
  refine ⟨fun heq ↦ by_contra fun hne1 ↦ ?_, fun h ↦ by simp [h]⟩
  have hs_lt : s < 1 := lt_of_le_of_ne hs.2 hne1
  have hle_enn : (∑' j, tailE p j) ≤ p 1 := not_lt.mp hnsup
  have ht_top : (∑' j, tailE p j) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hle_enn (p.apply_lt_top 1))
  have ht_le : (∑' j, (tailE p j).toReal) ≤ (p 1).toReal := by
    rw [← ENNReal.tsum_toReal_eq (tailE_ne_top p)]
    exact ENNReal.toReal_mono (p.apply_ne_top 1) hle_enn
  have hsl : slopeAux p s ≤ s * ∑' j, (tailE p j).toReal := by
    rw [slopeAux, ← tsum_mul_left]
    refine (summable_slopeAux hmean ⟨hs.1.le, hs_lt⟩).tsum_le_tsum (fun j ↦ ?_)
      ((ENNReal.summable_toReal ht_top).mul_left s)
    rw [tailE_toReal]; split_ifs
    · rw [Nat.cast_mul]
      have hsum : ∑ i ∈ range (j - 2), s ^ (i + 1) ≤ ((j - 2 : ℕ) : ℝ) * s :=
        (sum_le_sum fun i _ ↦ by
          simpa using pow_le_pow_of_le_one hs.1.le hs_lt.le (Nat.le_add_left 1 i)).trans_eq
          (by simp)
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
    · simp
  have hlt : slopeAux p s < (p 1).toReal :=
    (hsl.trans (mul_le_mul_of_nonneg_left ht_le hs.1.le)).trans_lt
      ((mul_lt_mul_of_pos_right hs_lt (ENNReal.toReal_pos hp1.ne' (p.apply_ne_top 1))).trans_eq
        (one_mul _))
  have hpos := deriv_sub_mean_eq hmean ⟨hs.1.le, hs_lt⟩
  rw [heq, sub_self] at hpos; linarith [mul_pos (sub_pos.mpr hs_lt) (sub_pos.mpr hlt)]

theorem halfEdgeExtinction_eq_one_of_not_supercritical
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hnsup : ¬ IsSupercriticalPMF p) :
    halfEdgeExtinction p = 1 := by
  by_cases hp0 : p 1 = 0; · simp [halfEdgeExtinction, hp0, hnsup]
  · have hp1 : 0 < p 1 := pos_iff_ne_zero.mpr hp0
    have hset : {s : ℝ | s ∈ Set.Ioc 0 1 ∧ pmfPGFDeriv p s = pmfMean p * s} = {1} := by
      ext s; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨hs, heq⟩ ↦
          (pmfPGFDeriv_eq_mul_iff_of_not_supercritical hmean hp1 hnsup hs).mp heq,
        fun h ↦ by subst h; simp⟩
    rw [halfEdgeExtinction_of_pos hp1, hset, csInf_singleton]

private theorem strictMonoOn_slopeAux
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hsup : IsSupercriticalPMF p) :
    StrictMonoOn (slopeAux p) (Set.Ico 0 1) := by
  have hex : ∃ j₀ : ℕ, 3 ≤ j₀ ∧ 0 < (p j₀).toReal := by
    by_contra! hall
    have hz : (∑' j : ℕ, tailE p j) = 0 := tsum_eq_zero_iff.mpr fun j ↦ by
      dsimp [tailE]; split_ifs with hj
      · have hp0 : p j = 0 := by_contra fun hne ↦ (lt_irrefl (0 : ℝ))
          (lt_of_lt_of_le (ENNReal.toReal_pos hne (p.apply_ne_top j)) (hall j hj))
        simp [hp0]
      · rfl
    change p 1 < ∑' j, tailE p j at hsup; rw [hz] at hsup; exact not_lt_zero hsup
  obtain ⟨j₀, hj₀, hpj₀⟩ := hex; intro s₁ hs₁ s₂ hs₂ hlt
  refine Summable.tsum_lt_tsum (i := j₀) (fun _ ↦ ?_) ?_
    (summable_slopeAux hmean hs₁) (summable_slopeAux hmean hs₂)
  · split_ifs <;> [exact mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ ↦ pow_le_pow_left₀ hs₁.1 hlt.le (i + 1)) (by positivity); exact le_rfl]
  · simp only [hj₀, ↓reduceIte]
    exact mul_lt_mul_of_pos_left (sum_lt_sum (fun i _ ↦ pow_le_pow_left₀ hs₁.1 hlt.le (i + 1))
      ⟨0, mem_range.mpr (by omega), by simpa using hlt⟩) (mul_pos (by positivity) hpj₀)

private theorem extinction_sup_aux (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hp1 : 0 < p 1) (hsup : IsSupercriticalPMF p) :
    halfEdgeExtinction p ∈ Set.Ioo 0 1 ∧
      pmfPGFDeriv p (halfEdgeExtinction p) = pmfMean p * halfEdgeExtinction p ∧
      ∀ s ∈ Set.Ioo 0 1, pmfPGFDeriv p s = pmfMean p * s → s = halfEdgeExtinction p := by
  have hp1_pos : 0 < (p 1).toReal := ENNReal.toReal_pos hp1.ne' (p.apply_ne_top 1)
  have hsup' : p 1 < ⨆ F : Finset ℕ, ∑ j ∈ F, tailE p j := by rw [← tsum_eq_iSup_sum]; exact hsup
  obtain ⟨F, hF⟩ := lt_iSup_iff.mp hsup'
  have hF_r : (p 1).toReal < ∑ j ∈ F, (tailE p j).toReal := by
    rw [← ENNReal.toReal_sum fun j _ ↦ tailE_ne_top p j]
    exact (ENNReal.toReal_lt_toReal (p.apply_ne_top 1)
      (ENNReal.sum_ne_top.mpr fun j _ ↦ tailE_ne_top p j)).mpr hF
  let a (n : ℕ) : ℝ := 1 - (((n : ℝ) + 2))⁻¹
  have ha1 : Tendsto a atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  have htend : Tendsto (fun n ↦ ∑ j ∈ F, if 3 ≤ j then
      (j : ℝ) * (p j).toReal * ∑ i ∈ range (j - 2), a n ^ (i + 1) else 0)
      atTop (nhds (∑ j ∈ F, (tailE p j).toReal)) := by
    refine tendsto_sum_aux F fun j _ ↦ ?_; rw [tailE_toReal]; split_ifs
    · rw [show ((j * (j - 2) : ℕ) : ℝ) * (p j).toReal =
          (j : ℝ) * (p j).toReal * ∑ i ∈ range (j - 2), (1 : ℝ) ^ (i + 1) by
        simp only [one_pow, sum_const, card_range, nsmul_eq_mul, Nat.cast_mul]; ring]
      exact tendsto_const_nhds.mul (tendsto_sum_aux _ fun i _ ↦ ha1.pow (i + 1))
    · exact tendsto_const_nhds
  obtain ⟨n₀, hn₀⟩ := (htend.eventually (lt_mem_nhds hF_r)).exists; let s₁ := a n₀
  have hs₁ : s₁ ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith)),
    sub_lt_self 1 (inv_pos.mpr (by positivity))⟩
  have hle : (p 1).toReal < slopeAux p s₁ := lt_of_lt_of_le hn₀ <|
    (summable_slopeAux hmean ⟨hs₁.1.le, hs₁.2⟩).sum_le_tsum F fun _ _ ↦ by
      split_ifs <;> [exact mul_nonneg (by positivity)
        (sum_nonneg fun _ _ ↦ pow_nonneg hs₁.1.le _); exact le_rfl]
  let Φ (s : ℝ) := pmfPGFDeriv p s - pmfMean p * s
  have hΦc : ContinuousOn Φ (Set.Icc 0 s₁) := ((continuousOn_pmfPGFDeriv hmean).mono
    (Set.Icc_subset_Icc_right hs₁.2.le)).sub (continuousOn_const.mul continuousOn_id)
  have hΦ0 : 0 < Φ 0 := by simp [Φ, hp1_pos]
  have hΦ1 : Φ s₁ < 0 := by
    dsimp [Φ]; rw [deriv_sub_mean_eq hmean ⟨hs₁.1.le, hs₁.2⟩]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hs₁.2) (sub_neg.mpr hle)
  obtain ⟨ξ, hξm, hξe⟩ := intermediate_value_Icc' hs₁.1.le hΦc ⟨hΦ1.le, hΦ0.le⟩
  have hξ : ξ ∈ Set.Ioo 0 1 := ⟨lt_of_le_of_ne hξm.1 fun h ↦ by subst h; linarith,
    (lt_of_le_of_ne hξm.2 fun h ↦ by subst h; linarith).trans hs₁.2⟩
  have huniq : ∀ y ∈ Set.Ioo 0 1, pmfPGFDeriv p y = pmfMean p * y → y = ξ := fun y hy hye ↦ by
    have hsl : ∀ z ∈ Set.Ioo 0 1, pmfPGFDeriv p z = pmfMean p * z →
        slopeAux p z = (p 1).toReal := fun z hz hze ↦ by
      have hf := (deriv_sub_mean_eq hmean ⟨hz.1.le, hz.2⟩).symm
      rw [hze, sub_self, mul_eq_zero] at hf; linarith [hf.resolve_left (sub_ne_zero.mpr hz.2.ne')]
    exact (strictMonoOn_slopeAux hmean hsup).injOn ⟨hy.1.le, hy.2⟩ ⟨hξ.1.le, hξ.2⟩
      ((hsl y hy hye).trans (hsl ξ hξ (sub_eq_zero.mp hξe)).symm)
  have hset : {s : ℝ | s ∈ Set.Ioc 0 1 ∧ pmfPGFDeriv p s = pmfMean p * s} = {ξ, 1} := by
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hs, heq⟩ ↦ ?_, fun h ↦ ?_⟩
    · exact (eq_or_lt_of_le hs.2).elim .inr fun hlt ↦ .inl (huniq s ⟨hs.1, hlt⟩ heq)
    · exact h.elim (fun hr ↦ by subst hr; exact ⟨⟨hξ.1, hξ.2.le⟩, sub_eq_zero.mp hξe⟩)
        (fun hr ↦ by subst hr; exact ⟨⟨zero_lt_one, le_rfl⟩, by simp⟩)
  have hext : halfEdgeExtinction p = ξ := by
    rw [halfEdgeExtinction_of_pos hp1, hset, sInf_pair, min_eq_left hξ.2.le]
  exact ⟨hext ▸ hξ, hext ▸ sub_eq_zero.mp hξe, fun s hs hfp ↦ (huniq s hs hfp).trans hext.symm⟩

theorem halfEdgeExtinction_mem_Ioo_of_supercritical
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hp1 : 0 < p 1)
    (hsup : IsSupercriticalPMF p) : halfEdgeExtinction p ∈ Set.Ioo 0 1 :=
  (extinction_sup_aux hmean hp1 hsup).1
theorem halfEdgeExtinction_fixed_point
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hp1 : 0 < p 1)
    (hsup : IsSupercriticalPMF p) :
    pmfPGFDeriv p (halfEdgeExtinction p) = pmfMean p * halfEdgeExtinction p :=
  (extinction_sup_aux hmean hp1 hsup).2.1
theorem eq_halfEdgeExtinction_of_fixed_point
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hp1 : 0 < p 1)
    (hsup : IsSupercriticalPMF p) {s : ℝ} (hs : s ∈ Set.Ioo 0 1)
    (hfp : pmfPGFDeriv p s = pmfMean p * s) : s = halfEdgeExtinction p :=
  (extinction_sup_aux hmean hp1 hsup).2.2 s hs hfp
end PGFTheory

/-! ### 3. The Janson–Luczak Giant Component Theorem and Corollaries -/

/-- Convergence in uniform configuration-model probability of $X_n$ to $c$. -/
def TendstoInConfigProb {V : ℕ → Type u} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (d : ∀ n, V n → ℕ) (X : ∀ n, Configuration (d n) → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto
    (fun n ↦ @configProb (V n) _ _ (d n) (fun C ↦ ε ≤ |X n C - c|) (Classical.decPred _))
    atTop (nhds 0)
theorem tendstoInConfigProb_iff {V : ℕ → Type u} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (d : ∀ n, V n → ℕ) (X : ∀ n, Configuration (d n) → ℝ) (c : ℝ) :
    TendstoInConfigProb d X c ↔ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ @configProb (V n) _ _ (d n)
        (fun C ↦ ε ≤ |X n C - c|) (Classical.decPred _)) atTop (nhds 0) := Iff.rfl

/-- **Janson–Luczak Giant Component Phase Transition** (Janson and Luczak 2009, *Random
Structures & Algorithms* 34(2), 197–216, Theorem 2.3). -/
theorem janson_luczak_giant_component {V : ℕ → Type u}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ}
    (hreg : IsRegularDegreeSeq d p) (hp1 : 0 < p 1) :
    (IsSupercriticalPMF p →
      (∀ j : ℕ, TendstoInConfigProb d
        (fun n C ↦ (C.largestComponentDegVertices j : ℝ) / (Fintype.card (V n) : ℝ))
        ((p j).toReal * (1 - halfEdgeExtinction p ^ j))) ∧
      TendstoInConfigProb d
        (fun n C ↦ (C.secondComponentVertices : ℝ) / (Fintype.card (V n) : ℝ)) 0) ∧
    (¬ IsSupercriticalPMF p →
      TendstoInConfigProb d
        (fun n C ↦ (C.largestComponentVertices : ℝ) / (Fintype.card (V n) : ℝ)) 0) := by
  classical
  have hcf : ∀ {k : ℕ} {d₀ : Fin k → ℕ} (C₀ : Configuration d₀)
      (L : C₀.toSimpleGraph.ConnectedComponent),
      univ.filter (· ∈ L.supp) = componentVertFinset C₀ L := fun _ _ ↦ by
    ext; simp [mem_componentVertFinset]
  have hreg_fin (M : ℕ) {η : ℝ} (hη : 0 < η) (N₀ : ℕ) :=
    eventually_regular_fin_approx hreg.tendsto_card hreg.eventually_even hreg.summable_mean
      (fun j ↦ by simpa [degreeCount] using hreg.tendsto_prop j) hreg.tendsto_mean M hη N₀
  refine ⟨fun hsup ↦ ?_, fun hnsup ε hε ↦ ?_⟩
  · let ξ := halfEdgeExtinction p
    have hξ := halfEdgeExtinction_mem_Ioo_of_supercritical hreg.summable_mean hp1 hsup
    have hfix : (∑' j : ℕ, (j : ℝ) * (p j).toReal * ξ ^ (j - 1)) =
        (∑' j : ℕ, (j : ℝ) * (p j).toReal) * ξ := by
      simpa [pmfPGFDeriv_eq_tsum_sub_one, pmfMean] using
        halfEdgeExtinction_fixed_point hreg.summable_mean hp1 hsup
    have h1mg : 0 < 1 - ∑' k : ℕ, (p k).toReal * ξ ^ k := by
      have hsk : Summable (fun k : ℕ ↦ (p k).toReal * ξ ^ k) :=
        Summable.of_nonneg_of_le (fun k ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hξ.1.le k))
          (fun _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hξ.1.le hξ.2.le))
          (summable_pmf_toReal p)
      have hp1r : 0 < (p 1).toReal := ENNReal.toReal_pos hp1.ne' (p.apply_ne_top 1)
      linarith [tsum_pmf_toReal p, Summable.tsum_lt_tsum (i := 1)
        (fun _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hξ.1.le hξ.2.le))
        (by simpa [pow_one] using mul_lt_mul_of_pos_left hξ.2 hp1r) hsk (summable_pmf_toReal p)]
    have hjoint : ∀ (j₀ : ℕ) {ε : ℝ}, 0 < ε → Tendsto (fun n ↦ configProb (d n) (fun C ↦
        ε ≤ |(C.largestComponentDegVertices j₀ : ℝ) / (Fintype.card (V n) : ℝ) -
            (p j₀).toReal * (1 - ξ ^ j₀)| ∨
        ε ≤ |(C.secondComponentVertices : ℝ) / (Fintype.card (V n) : ℝ) - 0|)) atTop (nhds 0) :=
      fun j₀ {ε} hε ↦ by
        rw [Metric.tendsto_nhds]; intro δ hδ
        let ε' : ℝ := min ε ((1 - ∑' k : ℕ, (p k).toReal * ξ ^ k) / 2)
        obtain ⟨M, η, N₀, hη, hfin⟩ := configProb_supercritical_giant_profile p hreg.summable_mean
          hp1 hsup hξ hfix j₀ (lt_min hε (half_pos h1mg)) hδ
        filter_upwards [hreg_fin M hη N₀] with n ⟨e, m, hcard, hm, hdeg, hsum, hmax⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (configProb_nonneg _ _)]
        let d' := d n ∘ e.symm; have hd : ∀ v, d n v = d' (e v) := fun v ↦ by simp [d']
        have hfin_n := hfin (d := d') (m := m) (by rw [Fintype.card_fin]; omega) hm
          (by simpa [Fintype.card_fin, d'] using hdeg) (by simpa [Fintype.card_fin, d'] using hsum)
          (by simpa [Fintype.card_fin, d'] using hmax)
        have hVpos : (0 : ℝ) < (Fintype.card (V n) : ℝ) := Nat.cast_pos.mpr (by omega)
        let Q (C' : Configuration d') : Prop := ¬ ∃ K' : C'.toSimpleGraph.ConnectedComponent,
          |(#((univ.filter (· ∈ K'.supp)).filter (d' · = j₀)) : ℝ) /
              (Fintype.card (Fin (Fintype.card (V n))) : ℝ) - (p j₀).toReal * (1 - ξ ^ j₀)| < ε' ∧
          (1 - ∑' k : ℕ, (p k).toReal * ξ ^ k) / 2 *
              (Fintype.card (Fin (Fintype.card (V n))) : ℝ) ≤ (#(univ.filter (· ∈ K'.supp)) : ℝ) ∧
          ∀ K₂ ≠ K', (#(univ.filter (· ∈ K₂.supp)) : ℝ) <
            ε' * (Fintype.card (Fin (Fintype.card (V n))) : ℝ)
        refine (configProb_mono (Q := fun C ↦ Q (Configuration.reindexVerts e hd C)) fun C hbad
            ⟨K', hdegK', hszK', hothK'⟩ ↦ ?_).trans_lt ?_
        · let φ := (C.reindexSimpleIso e hd).connectedComponentEquiv; let K := φ.symm K'
          have hφK : φ K = K' := φ.apply_symm_apply K'
          have hK_card : #(componentVertFinset C K) = #(univ.filter (· ∈ K'.supp)) := by
            rw [hcf (Configuration.reindexVerts e hd C) K', ← hφK]
            exact (Configuration.card_componentVertFinset_reindex e hd C K).symm
          have hK_deg : componentDegCount C K j₀ =
              #((univ.filter (· ∈ K'.supp)).filter (d' · = j₀)) := by
            have hm (v : V n) : e v ∈ K'.supp ↔ v ∈ K.supp := by
              rw [← hφK]; exact SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp
                (φ := C.reindexSimpleIso e hd) (v := v) (C := K)
            exact card_bij (fun v _ ↦ e v) (fun v hv ↦ mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
              (hm v).mpr ((mem_componentVertFinset C K v).mp (mem_filter.mp hv).1)⟩,
              by simpa [d'] using (mem_filter.mp hv).2⟩) (fun _ _ _ _ h ↦ e.injective h)
              (fun w hw ↦ ⟨e.symm w, mem_filter.mpr ⟨(mem_componentVertFinset C K _).mpr
                ((hm (e.symm w)).mp (by simpa using (mem_filter.mp (mem_filter.mp hw).1).2)),
                (mem_filter.mp hw).2⟩, e.apply_symm_apply w⟩)
          have hoth (K₂ : C.toSimpleGraph.ConnectedComponent) (hne : K₂ ≠ K) :
              (#(componentVertFinset C K₂) : ℝ) < ε' * (Fintype.card (V n) : ℝ) := by
            have hlt := hothK' (φ K₂) (fun h ↦ hne (φ.injective (h.trans hφK.symm)))
            rwa [Fintype.card_fin, hcf (Configuration.reindexVerts e hd C) (φ K₂),
              Configuration.card_componentVertFinset_reindex] at hlt
          have hszK : ε' * (Fintype.card (V n) : ℝ) ≤ (#(componentVertFinset C K) : ℝ) :=
            (mul_le_mul_of_nonneg_right (min_le_right _ _) hVpos.le).trans
              (by simpa [Fintype.card_fin, hK_card] using hszK')
          have hK_max : #(componentVertFinset C K) = C.largestComponentVertices :=
            le_antisymm (C.card_comp_le_largest K) (Finset.sup_le fun K₂ _ ↦ by
              by_cases h : K₂ = K; · exact h ▸ le_rfl
              · exact Nat.le_of_lt (by exact_mod_cast (hoth K₂ h).trans_le hszK))
          have hv2_lt : (C.secondComponentVertices : ℝ) < ε' * (Fintype.card (V n) : ℝ) := by
            rw [Configuration.secondComponentVertices]
            set S := (compFinset C ×ˢ compFinset C).filter (fun p ↦
              p.1 ≠ p.2 ∧ #(componentVertFinset C p.1) = C.largestComponentVertices)
            rcases S.eq_empty_or_nonempty with hS | hS
            · rw [hS, Finset.sup_empty, bot_eq_zero, Nat.cast_zero]
              exact mul_pos (lt_min hε (half_pos h1mg)) hVpos
            · obtain ⟨q, hq, hqeq⟩ := Finset.exists_mem_eq_sup S hS
                (fun q ↦ #(componentVertFinset C q.2))
              obtain ⟨_, hne, hq1⟩ := mem_filter.mp hq
              have hq1K : q.1 = K := by_contra fun hne1 ↦ by
                have : (#(componentVertFinset C q.1) : ℝ) = #(componentVertFinset C K) := by
                  exact_mod_cast hq1.trans hK_max.symm
                linarith [hoth q.1 hne1]
              rw [hqeq]; exact hoth q.2 (fun h ↦ hne (hq1K.trans h.symm))
          have hopt := C.largestComponentOpt_eq_some_of_lt
            (by exact_mod_cast hv2_lt.trans_le (hK_max ▸ hszK)) hK_max
          have hε'le : ε' ≤ ε := min_le_left _ _
          rcases hbad with h1 | h2
          · simp only [Configuration.largestComponentDegVertices, hopt, hK_deg] at h1
            rw [Fintype.card_fin] at hdegK'; linarith
          · rw [sub_zero, abs_of_nonneg (by positivity), le_div_iff₀ hVpos] at h2
            linarith [mul_le_mul_of_nonneg_right hε'le hVpos.le]
        · rw [Configuration.configProb_reindexVerts e hd Q]; convert hfin_n
    exact ⟨fun j₀ ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hjoint j₀ hε)
        (fun _ ↦ configProb_nonneg _ _) (fun _ ↦ by convert configProb_mono fun _ ↦ Or.inl),
      fun ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hjoint 0 hε)
        (fun _ ↦ configProb_nonneg _ _) (fun _ ↦ by convert configProb_mono fun _ ↦ Or.inr)⟩
  · rw [Metric.tendsto_nhds]; intro δ hδ
    obtain ⟨M, η, N₀, hη, hfin⟩ := configProb_largestComp_ge_le_of_not_supercritical p
      hreg.summable_mean hp1 hnsup hε hδ
    filter_upwards [hreg_fin M hη N₀] with n ⟨e, m, hcard, hm, hdeg, hsum, hmax⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (configProb_nonneg _ _)]
    let d' := d n ∘ e.symm; have hd : ∀ v, d n v = d' (e v) := fun v ↦ by simp [d']
    have hfin_n := hfin (d := d') (m := m) (by rw [Fintype.card_fin]; omega) hm
      (by simpa [Fintype.card_fin, d'] using hdeg) (by simpa [Fintype.card_fin, d'] using hsum)
      (by simpa [Fintype.card_fin, d'] using hmax)
    have hVpos : (0 : ℝ) < (Fintype.card (V n) : ℝ) := Nat.cast_pos.mpr (by omega)
    have : Nonempty (V n) := Fintype.card_pos_iff.mp (by omega)
    let Q (C' : Configuration d') : Prop := ∃ K' : C'.toSimpleGraph.ConnectedComponent,
      ε * (Fintype.card (Fin (Fintype.card (V n))) : ℝ) ≤ (#(univ.filter (· ∈ K'.supp)) : ℝ)
    refine (configProb_mono (Q := fun C ↦ Q (Configuration.reindexVerts e hd C)) fun C hC ↦
        ?_).trans_lt ?_
    · rw [sub_zero, abs_of_nonneg (by positivity), le_div_iff₀ hVpos] at hC
      obtain ⟨K, _, hK⟩ := C.exists_largestOpt_of_nonempty
      refine ⟨(C.reindexSimpleIso e hd).connectedComponentEquiv K, ?_⟩
      rw [Fintype.card_fin, hcf (Configuration.reindexVerts e hd C),
        Configuration.card_componentVertFinset_reindex, hK]; exact hC
    · rw [Configuration.configProb_reindexVerts e hd Q]; convert hfin_n

section PublicAPI
/-- Unfolding characterization of `componentStubSum`. -/
theorem componentStubSum_def {V : Type*} [Fintype V] {d : V → ℕ} (C : Configuration d)
    (K : C.toSimpleGraph.ConnectedComponent) :
    componentStubSum C K = ∑ v ∈ componentVertFinset C K, d v := by rfl
/-- Unfolding characterization of `componentEdgeCount`. -/
theorem componentEdgeCount_def {V : Type*} [Fintype V] {d : V → ℕ} (C : Configuration d)
    (K : C.toSimpleGraph.ConnectedComponent) :
    componentEdgeCount C K = componentStubSum C K / 2 := by rfl
/-- Every connected component has vertex count at most `largestComponentVertices`. -/
theorem Configuration.card_componentVertFinset_le_largest {V : Type*} [Fintype V] {d : V → ℕ}
    (C : Configuration d) (K : C.toSimpleGraph.ConnectedComponent) :
    #(componentVertFinset C K) ≤ C.largestComponentVertices := C.card_comp_le_largest K
/-- Every component distinct from a largest component has size at most `secondComponentVertices`. -/
theorem Configuration.card_componentVertFinset_le_second {V : Type*} [Fintype V] {d : V → ℕ}
    (C : Configuration d) {K₁ K₂ : C.toSimpleGraph.ConnectedComponent} (hne : K₁ ≠ K₂)
    (hK₁ : #(componentVertFinset C K₁) = C.largestComponentVertices) :
    #(componentVertFinset C K₂) ≤ C.secondComponentVertices := C.le_second_of_ne hne hK₁
/-- On a nonempty vertex set, `largestComponentOpt` selects a maximizing connected component. -/
theorem Configuration.exists_largestComponentOpt {V : Type*} [Fintype V] [Nonempty V] {d : V → ℕ}
    (C : Configuration d) : ∃ K : C.toSimpleGraph.ConnectedComponent,
      C.largestComponentOpt = some K ∧ #(componentVertFinset C K) = C.largestComponentVertices :=
  C.exists_largestOpt_of_nonempty
/-- Evaluation of `largestComponentDegVertices` when `largestComponentOpt = some K`. -/
theorem Configuration.largestComponentDegVertices_of_some {V : Type*} [Fintype V] {d : V → ℕ}
    (C : Configuration d) {K : C.toSimpleGraph.ConnectedComponent}
    (h : C.largestComponentOpt = some K) (j : ℕ) :
    C.largestComponentDegVertices j = componentDegCount C K j := by
  simp [Configuration.largestComponentDegVertices, h]
/-- Evaluation of `largestComponentEdges` when `largestComponentOpt = some K`. -/
theorem Configuration.largestComponentEdges_of_some {V : Type*} [Fintype V] {d : V → ℕ}
    (C : Configuration d) {K : C.toSimpleGraph.ConnectedComponent}
    (h : C.largestComponentOpt = some K) :
    C.largestComponentEdges = componentEdgeCount C K := by
  simp [Configuration.largestComponentEdges, h]
/-- Host vertex of `stubReindex e hd s`. -/
@[simp] theorem Configuration.stubReindex_fst {V W : Type*} {d : V → ℕ} {d' : W → ℕ}
    (e : V ≃ W) (hd : ∀ v, d v = d' (e v)) (s : Stub d) : (stubReindex e hd s).1 = e s.1 := by rfl
/-- Host vertex of `(stubReindex e hd).symm s'`. -/
@[simp] theorem Configuration.stubReindex_symm_fst {V W : Type*} {d : V → ℕ} {d' : W → ℕ}
    (e : V ≃ W) (hd : ∀ v, d v = d' (e v)) (s' : Stub d') :
    ((stubReindex e hd).symm s').1 = e.symm s'.1 := by rfl
/-- Evaluation of `reindexVerts` on a stub. -/
theorem Configuration.apply_reindexVerts {V W : Type*} {d : V → ℕ} {d' : W → ℕ}
    (e : V ≃ W) (hd : ∀ v, d v = d' (e v)) (C : Configuration d) (s' : Stub d') :
    reindexVerts e hd C s' = stubReindex e hd (C ((stubReindex e hd).symm s')) := by rfl
/-- Unfolding characterization of `degreeCount`. -/
theorem degreeCount_def {V : Type*} [Fintype V] (d : V → ℕ) (j : ℕ) :
    degreeCount d j = #(univ.filter (d · = j)) := by rfl
/-- Unfolding characterization of `pmfMean`. -/
theorem pmfMean_def (p : PMF ℕ) : pmfMean p = ∑' j : ℕ, (j : ℝ) * (p j).toReal := by rfl
/-- Unfolding characterization of `pmfPGFDeriv`. -/
theorem pmfPGFDeriv_def (p : PMF ℕ) (s : ℝ) :
    pmfPGFDeriv p s = ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (p (j + 1)).toReal * s ^ j := by rfl
@[simp] theorem isSupercriticalPMF_iff (p : PMF ℕ) :
    IsSupercriticalPMF p ↔
      (p 1 : ℝ≥0∞) < ∑' j : ℕ, if 3 ≤ j then ((j * (j - 2) : ℕ) : ℝ≥0∞) * p j else 0 := by rfl
/-- When `p 1 = 0` and `IsSupercriticalPMF p`, `halfEdgeExtinction p = 0`. -/
theorem halfEdgeExtinction_eq_zero_of_supercritical {p : PMF ℕ} (hp1 : p 1 = 0)
    (hsup : IsSupercriticalPMF p) : halfEdgeExtinction p = 0 := by
  classical
  unfold halfEdgeExtinction
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hp1 h]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hsup h
end PublicAPI

section Asymptotics
variable {V : ℕ → Type u} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
  {d : ∀ n, V n → ℕ} {p : PMF ℕ}

private theorem prob_det (d : ∀ n, V n → ℕ) {a : ℕ → ℝ} {c : ℝ}
    (ha : Tendsto a atTop (nhds c)) : TendstoInConfigProb d (fun n _ ↦ a n) c := by
  intro ε hε; refine tendsto_const_nhds.congr' ?_
  filter_upwards [(Metric.tendsto_nhds.mp ha) ε hε] with n hn
  rw [Real.dist_eq] at hn; symm
  rw [configProb_def, show (@Finset.filter (Configuration (d n)) (fun _ ↦ ε ≤ |a n - c|)
      (Classical.decPred _) univ) = ∅ from
    eq_empty_iff_forall_notMem.mpr fun _ h ↦ not_le.mpr hn (mem_filter.mp h).2]; simp
private theorem prob_const_mul {X : ∀ n, Configuration (d n) → ℝ} {c : ℝ}
    (hX : TendstoInConfigProb d X c) (a : ℝ) :
    TendstoInConfigProb d (fun n C ↦ a * X n C) (a * c) := by
  intro ε hε; rcases eq_or_ne a 0 with rfl | ha
  · simpa using prob_det d (tendsto_const_nhds (x := (0 : ℝ))) ε hε
  · classical
    have ha_pos : 0 < |a| := abs_pos.mpr ha
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hX (ε / |a|) (div_pos hε ha_pos)) (fun _ ↦ configProb_nonneg _ _) fun n ↦ ?_
    convert configProb_mono (d := d n) (P := fun C ↦ ε ≤ |a * X n C - a * c|)
      (Q := fun C ↦ ε / |a| ≤ |X n C - c|) fun C hC ↦ ?_
    rw [div_le_iff₀' ha_pos, ← abs_mul, mul_sub]; exact hC
private theorem prob_add {X Y : ∀ n, Configuration (d n) → ℝ} {c₁ c₂ : ℝ}
    (hX : TendstoInConfigProb d X c₁) (hY : TendstoInConfigProb d Y c₂) :
    TendstoInConfigProb d (fun n C ↦ X n C + Y n C) (c₁ + c₂) := by
  intro ε hε; classical
  have hsum := (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε)); rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ configProb_nonneg _ _) fun n ↦ ?_
  have hmono := configProb_mono (d := d n) (P := fun C ↦ ε ≤ |X n C + Y n C - (c₁ + c₂)|)
    (Q := fun C ↦ ε / 2 ≤ |X n C - c₁| ∨ ε / 2 ≤ |Y n C - c₂|) fun C hC ↦ by
      by_contra! hnot
      have htri : |X n C + Y n C - (c₁ + c₂)| ≤ |X n C - c₁| + |Y n C - c₂| := by
        rw [show X n C + Y n C - (c₁ + c₂) = (X n C - c₁) + (Y n C - c₂) by ring]
        exact abs_add_le _ _
      linarith [hnot.1, hnot.2]
  convert hmono.trans (configProb_union_le (d n) _ _)
private theorem prob_sum {ι : Type*} (s : Finset ι)
    {X : ι → ∀ n, Configuration (d n) → ℝ} {c : ι → ℝ}
    (hX : ∀ i ∈ s, TendstoInConfigProb d (X i) (c i)) :
    TendstoInConfigProb d (fun n C ↦ ∑ i ∈ s, X i n C) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using prob_det d (tendsto_const_nhds (x := (0 : ℝ)))
  | @insert a s ha ih =>
    simp_rw [sum_insert ha]
    exact prob_add (hX a (mem_insert_self a s)) (ih fun i hi ↦ hX i (mem_insert_of_mem hi))
private theorem prob_approx {X : ∀ n, Configuration (d n) → ℝ} {c : ℝ}
    (happ : ∀ δ : ℝ, 0 < δ → ∃ (Y : ∀ n, Configuration (d n) → ℝ) (c' : ℝ),
      TendstoInConfigProb d Y c' ∧ |c' - c| < δ ∧
      ∀ᶠ n in atTop, ∀ C : Configuration (d n), |X n C - Y n C| < δ) :
    TendstoInConfigProb d X c := by
  intro ε hε; classical
  obtain ⟨Y, c', hY, hc', hXY⟩ := happ (ε / 3) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hY (ε / 3) (by positivity)) (Eventually.of_forall fun _ ↦ configProb_nonneg _ _) ?_
  filter_upwards [hXY] with n hn
  convert configProb_mono (d := d n) (P := fun C ↦ ε ≤ |X n C - c|)
    (Q := fun C ↦ ε / 3 ≤ |Y n C - c'|) fun C hC ↦ ?_
  have h1 : |X n C - c| ≤ |X n C - Y n C| + |Y n C - c'| + |c' - c| :=
    (by ring_nf : X n C - c = (X n C - Y n C) + (Y n C - c') + (c' - c)) ▸
      (abs_add_le _ _).trans (by linarith [abs_add_le (X n C - Y n C) (Y n C - c')])
  linarith [hn C]

private theorem degCount_zero {W : Type*} [Fintype W] (d₀ : W → ℕ)
    {j : ℕ} (hj : j ∉ univ.image d₀) : degreeCount d₀ j = 0 := by
  rw [degreeCount, card_eq_zero, filter_eq_empty_iff]
  exact fun v _ hv ↦ hj (mem_image.mpr ⟨v, mem_univ v, hv⟩)
private theorem weighted_tail {W : Type*} [Fintype W] {d₀ : W → ℕ}
    (w : ℕ → ℕ) (C : Configuration d₀) (M : ℕ) :
    ∑ j ∈ range M, w j * C.largestComponentDegVertices j ≤
      ∑ j ∈ univ.image d₀, w j * C.largestComponentDegVertices j ∧
    (∑ j ∈ univ.image d₀, w j * C.largestComponentDegVertices j) -
        ∑ j ∈ range M, w j * C.largestComponentDegVertices j ≤
      (∑ j ∈ univ.image d₀, w j * degreeCount d₀ j) - ∑ j ∈ range M, w j * degreeCount d₀ j ∧
    ∑ j ∈ range M, w j * degreeCount d₀ j ≤ ∑ j ∈ univ.image d₀, w j * degreeCount d₀ j := by
  let S := univ.image d₀ ∪ range M
  have hc : ∑ j ∈ S, w j * C.largestComponentDegVertices j =
      ∑ j ∈ univ.image d₀, w j * C.largestComponentDegVertices j :=
    (sum_subset subset_union_left fun j _ hj ↦ by
      rw [Nat.eq_zero_of_le_zero ((largestComponentDegVertices_le_degreeCount C j).trans_eq
        (degCount_zero d₀ hj)), mul_zero]).symm
  have hd_eq : ∑ j ∈ S, w j * degreeCount d₀ j = ∑ j ∈ univ.image d₀, w j * degreeCount d₀ j :=
    (sum_subset subset_union_left fun j _ hj ↦ by rw [degCount_zero d₀ hj, mul_zero]).symm
  have hsc := sum_sdiff (s₁ := range M) (s₂ := S) subset_union_right
    (f := fun j ↦ w j * C.largestComponentDegVertices j)
  have hsd := sum_sdiff (s₁ := range M) (s₂ := S) subset_union_right
    (f := fun j ↦ w j * degreeCount d₀ j)
  have hle : ∑ j ∈ S \ range M, w j * C.largestComponentDegVertices j ≤
      ∑ j ∈ S \ range M, w j * degreeCount d₀ j :=
    sum_le_sum fun j _ ↦
      Nat.mul_le_mul_left (w j) (largestComponentDegVertices_le_degreeCount C j)
  omega

private theorem tendsto_weighted_sup (hreg : IsRegularDegreeSeq d p)
    (hp1 : 0 < p 1) (hsup : IsSupercriticalPMF p) (w : ℕ → ℕ)
    (hw_sum : Summable (fun j : ℕ ↦ (w j : ℝ) * (p j).toReal))
    (hw_tend : Tendsto (fun n ↦
      ((∑ j ∈ univ.image (d n), w j * degreeCount (d n) j : ℕ) : ℝ) /
        (Fintype.card (V n) : ℝ)) atTop (nhds (∑' j : ℕ, (w j : ℝ) * (p j).toReal))) :
    TendstoInConfigProb d (fun n C ↦
      ((∑ j ∈ univ.image (d n), w j * C.largestComponentDegVertices j : ℕ) : ℝ) /
        (Fintype.card (V n) : ℝ))
      (∑' j : ℕ, (w j : ℝ) * ((p j).toReal * (1 - halfEdgeExtinction p ^ j))) := by
  let ξ := halfEdgeExtinction p
  have hξ := halfEdgeExtinction_mem_Ioo_of_supercritical hreg.summable_mean hp1 hsup
  have hdeg := ((janson_luczak_giant_component hreg hp1).1 hsup).1
  have hlim_sum : Summable (fun j : ℕ ↦ (w j : ℝ) * ((p j).toReal * (1 - ξ ^ j))) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (pow_le_one₀ hξ.1.le hξ.2.le))))
      (fun _ ↦ mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ENNReal.toReal_nonneg
        (sub_le_self _ (pow_nonneg hξ.1.le _))) (Nat.cast_nonneg _)) hw_sum
  refine prob_approx fun δ hδ ↦ ?_
  obtain ⟨M, hMf, hMw⟩ := (((Metric.tendsto_nhds.mp hlim_sum.hasSum.tendsto_sum_nat) δ hδ).and
    ((Metric.tendsto_nhds.mp hw_sum.hasSum.tendsto_sum_nat) (δ / 2) (half_pos hδ))).exists
  rw [Real.dist_eq] at hMf hMw
  refine ⟨fun n C ↦ ∑ j ∈ range M,
      (w j : ℝ) * ((C.largestComponentDegVertices j : ℝ) / (Fintype.card (V n) : ℝ)),
    ∑ j ∈ range M, (w j : ℝ) * ((p j).toReal * (1 - ξ ^ j)),
    prob_sum _ (fun j _ ↦ prob_const_mul (hdeg j) (w j)), hMf, ?_⟩
  have hdet := hw_tend.sub (tendsto_sum_aux (range M) fun j _ ↦
    (hreg.tendsto_prop j).const_mul (w j : ℝ))
  have hlim_lt : (∑' j : ℕ, (w j : ℝ) * (p j).toReal) -
      ∑ j ∈ range M, (w j : ℝ) * (p j).toReal < δ := by linarith [(abs_lt.mp hMw).1]
  filter_upwards [hreg.tendsto_card.eventually (eventually_ge_atTop 1),
    hdet.eventually (gt_mem_nhds hlim_lt)] with n hcard htail C
  have hc_pos : (0 : ℝ) < Fintype.card (V n) := Nat.cast_pos.mpr hcard
  obtain ⟨h1, hdiff, h2⟩ := weighted_tail w C M
  have hnn : 0 ≤ ((∑ j ∈ univ.image (d n), w j * C.largestComponentDegVertices j : ℕ) : ℝ) -
      ∑ j ∈ range M, (w j : ℝ) * (C.largestComponentDegVertices j : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast h1)
  have hle : ((∑ j ∈ univ.image (d n), w j * C.largestComponentDegVertices j : ℕ) : ℝ) -
      ∑ j ∈ range M, (w j : ℝ) * (C.largestComponentDegVertices j : ℝ) ≤
      ((∑ j ∈ univ.image (d n), w j * degreeCount (d n) j : ℕ) : ℝ) -
      ∑ j ∈ range M, (w j : ℝ) * (degreeCount (d n) j : ℝ) := by
    have hcast := Nat.cast_le (α := ℝ).mpr hdiff; rw [Nat.cast_sub h1, Nat.cast_sub h2] at hcast
    simpa only [Nat.cast_sum, Nat.cast_mul] using hcast
  simp_rw [← mul_div_assoc, ← sum_div, ← sub_div]; rw [abs_of_nonneg (div_nonneg hnn hc_pos.le)]
  exact (div_le_div_of_nonneg_right hle hc_pos.le).trans_lt
    (by simpa [sub_div, sum_div, mul_div_assoc] using htail)

theorem tendsto_largestComponentVertices_of_supercritical
    (hreg : IsRegularDegreeSeq d p) (hp1 : 0 < p 1) (hsup : IsSupercriticalPMF p) :
    TendstoInConfigProb d
      (fun n C ↦ (C.largestComponentVertices : ℝ) / (Fintype.card (V n) : ℝ))
      (1 - TauCeti.Probability.pgf id p.toMeasure (halfEdgeExtinction p)) := by
  have hξ := halfEdgeExtinction_mem_Ioo_of_supercritical hreg.summable_mean hp1 hsup
  have hw := tendsto_weighted_sup hreg hp1 hsup (fun _ ↦ 1) (by simpa using summable_pmf_toReal p)
    (by simp only [one_mul, sum_degreeCount, Nat.cast_one, tsum_pmf_toReal]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hreg.tendsto_card.eventually (eventually_ge_atTop 1)] with n hn
        exact (div_self (Nat.cast_ne_zero.mpr (by omega))).symm)
  have hpgf : Summable (fun j : ℕ ↦ (p j).toReal * halfEdgeExtinction p ^ j) :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hξ.1.le j))
      (fun j ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hξ.1.le hξ.2.le))
      (summable_pmf_toReal p)
  have hpgf_eq : TauCeti.Probability.pgf id p.toMeasure (halfEdgeExtinction p) =
      ∑' j : ℕ, (p j).toReal * halfEdgeExtinction p ^ j := by
    rw [TauCeti.Probability.pgf_eq_tsum p.toMeasure (abs_le.mpr ⟨by linarith [hξ.1], hξ.2.le⟩)]
    congr 1; ext j
    simp [MeasureTheory.measureReal_def, PMF.toMeasure_apply_singleton]
  have hlim : (∑' j : ℕ, ((1 : ℕ) : ℝ) * ((p j).toReal * (1 - halfEdgeExtinction p ^ j))) =
      1 - TauCeti.Probability.pgf id p.toMeasure (halfEdgeExtinction p) := by
    simp_rw [Nat.cast_one, one_mul, mul_sub, mul_one]
    rw [(summable_pmf_toReal p).tsum_sub hpgf, tsum_pmf_toReal, hpgf_eq]
  simpa only [one_mul, Configuration.sum_largestComponentDegVertices, hlim] using hw

theorem tendsto_largestComponentEdges_of_supercritical
    (hreg : IsRegularDegreeSeq d p) (hp1 : 0 < p 1) (hsup : IsSupercriticalPMF p) :
    TendstoInConfigProb d
      (fun n C ↦ (C.largestComponentEdges : ℝ) / (Fintype.card (V n) : ℝ))
      (pmfMean p / 2 * (1 - halfEdgeExtinction p ^ 2)) := by
  have hξ := halfEdgeExtinction_mem_Ioo_of_supercritical hreg.summable_mean hp1 hsup
  have hfp := halfEdgeExtinction_fixed_point hreg.summable_mean hp1 hsup
  have hw := prob_const_mul (tendsto_weighted_sup hreg hp1 hsup (fun j ↦ j) hreg.summable_mean
    (by simpa [sum_mul_degreeCount] using hreg.tendsto_mean)) (1 / 2 : ℝ)
  have hderiv : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal * halfEdgeExtinction p ^ (j - 1)) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (pow_nonneg hξ.1.le _))
      (fun _ ↦ mul_le_of_le_one_right (by positivity) (pow_le_one₀ hξ.1.le hξ.2.le))
      hreg.summable_mean
  have hlim : (1 / 2 : ℝ) *
      (∑' j : ℕ, (j : ℝ) * ((p j).toReal * (1 - halfEdgeExtinction p ^ j))) =
      pmfMean p / 2 * (1 - halfEdgeExtinction p ^ 2) := by
    have hfun : (fun j : ℕ ↦ (j : ℝ) * ((p j).toReal * (1 - halfEdgeExtinction p ^ j))) =
        fun j : ℕ ↦ (j : ℝ) * (p j).toReal -
          halfEdgeExtinction p * ((j : ℝ) * (p j).toReal * halfEdgeExtinction p ^ (j - 1)) := by
      ext j; rcases j with _ | j <;> [simp; · simp [pow_succ']; ring]
    rw [hfun, hreg.summable_mean.tsum_sub (hderiv.mul_left _), tsum_mul_left, ← pmfMean,
      ← pmfPGFDeriv_eq_tsum_sub_one, hfp]; ring
  rw [hlim] at hw; convert hw using 1; ext n C
  simp only [Configuration.sum_mul_largestComponentDegVertices, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem tendsto_largestComponentEdges_of_not_supercritical
    (hreg : IsRegularDegreeSeq d p) (hp1 : 0 < p 1) (hnsup : ¬ IsSupercriticalPMF p) :
    TendstoInConfigProb d
      (fun n C ↦ (C.largestComponentEdges : ℝ) / (Fintype.card (V n) : ℝ)) 0 := by
  intro ε hε; classical
  have hv1 := (janson_luczak_giant_component hreg hp1).2 hnsup
  obtain ⟨M₀, hMm⟩ := ((Metric.tendsto_nhds.mp hreg.summable_mean.hasSum.tendsto_sum_nat)
    (ε / 2) (half_pos hε)).exists
  rw [Real.dist_eq] at hMm; let M := M₀ + 1; have hM_pos : (0 : ℝ) < M := by positivity
  have htail_lim : (∑' j : ℕ, (j : ℝ) * (p j).toReal) -
      ∑ j ∈ range M, (j : ℝ) * (p j).toReal < ε := by
    have : ∑ j ∈ range M₀, (j : ℝ) * (p j).toReal ≤ ∑ j ∈ range M, (j : ℝ) * (p j).toReal := by
      simpa [M, sum_range_succ] using mul_nonneg (Nat.cast_nonneg M₀) ENNReal.toReal_nonneg
    linarith [(abs_lt.mp hMm).1]
  have hdet := hreg.tendsto_mean.sub (tendsto_sum_aux (range M) fun j _ ↦
    (hreg.tendsto_prop j).const_mul (j : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hv1 (ε / M) (div_pos hε hM_pos)) (Eventually.of_forall fun _ ↦ configProb_nonneg _ _) ?_
  filter_upwards [hreg.tendsto_card.eventually (eventually_ge_atTop 1),
    hdet.eventually (gt_mem_nhds htail_lim)] with n hcard htail
  convert configProb_mono (d := d n)
    (P := fun C ↦ ε ≤ |(C.largestComponentEdges : ℝ) / (Fintype.card (V n) : ℝ) - 0|)
    (Q := fun C ↦ ε / (M : ℝ) ≤
      |(C.largestComponentVertices : ℝ) / (Fintype.card (V n) : ℝ) - 0|) fun C hC ↦ ?_
  have hc_pos : (0 : ℝ) < Fintype.card (V n) := Nat.cast_pos.mpr hcard
  obtain ⟨hv_le, _, _⟩ := weighted_tail (fun _ ↦ 1) C M
  obtain ⟨_, hdiff, hd_le⟩ := weighted_tail id C M
  simp only [one_mul, id_eq, Configuration.sum_largestComponentDegVertices,
    Configuration.sum_mul_largestComponentDegVertices, sum_mul_degreeCount] at hv_le hdiff hd_le
  have hlow : ∑ j ∈ range M, j * C.largestComponentDegVertices j ≤
      M * C.largestComponentVertices :=
    (sum_le_sum fun j hj ↦ Nat.mul_le_mul_right _ (mem_range.mp hj).le).trans
      (by rw [← mul_sum]; exact Nat.mul_le_mul_left M hv_le)
  have h2e : 2 * C.largestComponentEdges ≤ M * C.largestComponentVertices +
      (degreeSequenceSum (d n) - ∑ j ∈ range M, j * degreeCount (d n) j) := by omega
  have h2e_r : 2 * (C.largestComponentEdges : ℝ) ≤ (M : ℝ) * (C.largestComponentVertices : ℝ) +
      ((degreeSequenceSum (d n) : ℝ) - ∑ j ∈ range M, (j : ℝ) * (degreeCount (d n) j : ℝ)) := by
    have hcast := Nat.cast_le (α := ℝ).mpr h2e; rw [Nat.cast_add, Nat.cast_sub hd_le] at hcast
    simpa only [Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sum] using hcast
  rw [sub_zero, abs_of_nonneg (by positivity)] at hC ⊢; rw [le_div_iff₀ hc_pos] at hC
  simp_rw [← mul_div_assoc, ← sum_div, ← sub_div, div_lt_iff₀ hc_pos] at htail
  rw [div_le_iff₀' hM_pos, ← mul_div_assoc, le_div_iff₀ hc_pos]; linarith
end Asymptotics

/-! ### 4. Unconditional Base Case and Mean-Convergence Sharpness -/

/-- Constant $1$-regular degree sequence on $2(n + 1)$ vertices. -/
def oneRegDeg (n : ℕ) (_ : Fin (2 * (n + 1))) : ℕ := 1
private theorem pure_one_aux :
    Summable (fun j : ℕ ↦ (j : ℝ) * (PMF.pure 1 j).toReal) ∧
      (∑' j : ℕ, (j : ℝ) * (PMF.pure 1 j).toReal) = 1 ∧
      0 < PMF.pure 1 1 ∧ ¬ IsSupercriticalPMF (PMF.pure 1) := by
  refine ⟨summable_of_ne_finset_zero (s := {1}) fun j hj ↦ by
      simp [PMF.pure_apply, notMem_singleton.mp hj],
    by rw [tsum_eq_single 1 fun j hj ↦ by simp [PMF.pure_apply, hj]]; simp, by simp, ?_⟩
  rw [IsSupercriticalPMF, tsum_eq_zero_iff.mpr fun j ↦ by
    split_ifs with hj <;> [simp [PMF.pure_apply, show j ≠ 1 by omega]; rfl]]; exact not_lt_zero

theorem oneReg_giantComponent_baseCase :
    IsRegularDegreeSeq oneRegDeg (PMF.pure 1) ∧ 0 < PMF.pure 1 1 ∧
      ¬ IsSupercriticalPMF (PMF.pure 1) ∧
      (∀ (n : ℕ) (C : Configuration (oneRegDeg n)),
        C.largestComponentVertices = 2 ∧ C.largestComponentEdges = 1) ∧
      TendstoInConfigProb oneRegDeg (fun n C ↦
        (C.largestComponentVertices : ℝ) / (Fintype.card (Fin (2 * (n + 1))) : ℝ)) 0 := by
  obtain ⟨hsum, htsum, hp1, hnsup⟩ := pure_one_aux
  let stubOf {n : ℕ} (v : Fin (2 * (n + 1))) : Stub (oneRegDeg n) :=
    ⟨v, ⟨0, by simp [oneRegDeg]⟩⟩
  have hst : ∀ {n} (s : Stub (oneRegDeg n)), s = stubOf s.1 := by
    rintro n ⟨v, i, hi⟩; simp only [stubOf]; refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    dsimp [oneRegDeg] at hi ⊢; omega
  have hcomp : ∀ (n : ℕ) (C : Configuration (oneRegDeg n)),
      C.largestComponentVertices = 2 ∧ C.largestComponentEdges = 1 := fun n C ↦ by
    have hK_sz : ∀ K : C.toSimpleGraph.ConnectedComponent,
        #(componentVertFinset C K) = 2 ∧ componentEdgeCount C K = 1 := by
      intro K; induction K using SimpleGraph.ConnectedComponent.ind with | h u =>
      let w := (C (stubOf u)).1
      have hwu : w ≠ u := fun h ↦ C.apply_ne_self (stubOf u)
        ((hst (C (stubOf u))).trans (congrArg stubOf h))
      have hCw : (C (stubOf w)).1 = u := by rw [← hst (C (stubOf u)), C.apply_apply]
      have hadj : ∀ a b, C.toSimpleGraph.Adj a b ↔ (C (stubOf a)).1 = b := fun a b ↦ by
        rw [Configuration.toSimpleGraph_adj]
        refine ⟨fun ⟨_, s, hs⟩ ↦ ?_, fun h ↦ ⟨fun hab ↦ ?_, ⟨0, by simp [oneRegDeg]⟩, h⟩⟩
        · have hs0 : (⟨a, s⟩ : Stub (oneRegDeg n)) = stubOf a := hst ⟨a, s⟩; rwa [hs0] at hs
        · exact C.apply_ne_self (stubOf a)
            ((hst (C (stubOf a))).trans (congrArg stubOf (h.trans hab.symm)))
      have hwalk : ∀ {a b} (p : C.toSimpleGraph.Walk a b), a = u ∨ a = w → b = u ∨ b = w := by
        intro a b p; induction p with | nil => exact id | @cons a x _ hax _ ih =>
          rintro (ha | ha) <;> rw [ha] at hax
          · exact ih (.inr ((hadj u x).mp hax).symm)
          · exact ih (.inl (((hadj w x).mp hax).symm.trans hCw))
      have hset : componentVertFinset C (C.toSimpleGraph.connectedComponentMk u) = {u, w} := by
        ext v; simp only [mem_componentVertFinset, SimpleGraph.ConnectedComponent.mem_supp_iff,
          SimpleGraph.ConnectedComponent.eq, mem_insert, mem_singleton]
        exact ⟨fun ⟨p⟩ ↦ hwalk p.reverse (.inl rfl), fun h ↦ h.elim
          (fun hv ↦ by rw [hv]) (fun hv ↦ by rw [hv]; exact ((hadj u w).mpr rfl).symm.reachable)⟩
      have h2 := two_mul_componentEdgeCount C (C.toSimpleGraph.connectedComponentMk u)
      rw [hset, sum_pair hwu.symm] at h2; simp only [oneRegDeg] at h2
      exact ⟨by rw [hset, card_pair hwu.symm], by omega⟩
    have : Nonempty (Fin (2 * (n + 1))) := ⟨⟨0, by omega⟩⟩
    obtain ⟨K, hopt, hK⟩ := C.exists_largestOpt_of_nonempty
    exact ⟨hK.symm.trans (hK_sz K).1, by
      simp only [Configuration.largestComponentEdges, hopt]; exact (hK_sz K).2⟩
  have hreg : IsRegularDegreeSeq oneRegDeg (PMF.pure 1) :=
    { tendsto_card := tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ _ ↦ by
        simp [Fintype.card_fin]; omega⟩
      eventually_even := Eventually.of_forall fun n ↦
        ⟨n + 1, by simp [degreeSequenceSum_def, oneRegDeg]; ring⟩
      summable_mean := hsum
      tendsto_prop := fun j ↦ by
        rcases eq_or_ne j 1 with rfl | hj <;> refine tendsto_const_nhds.congr fun n ↦ ?_
        · have : (2 * (n + 1 : ℝ)) ≠ 0 := by positivity
          simp [degreeCount, oneRegDeg, PMF.pure_apply]; field_simp
        · simp [degreeCount, oneRegDeg, Ne.symm hj, PMF.pure_apply, hj]
      tendsto_mean := by
        rw [htsum]; refine tendsto_const_nhds.congr fun n ↦ ?_
        have : (2 * (n + 1 : ℝ)) ≠ 0 := by positivity
        simp [degreeSequenceSum_def, oneRegDeg]; field_simp }
  refine ⟨hreg, hp1, hnsup, hcomp, fun ε hε ↦ ?_⟩
  have hdet : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (2 * ((n : ℝ) + 1))) atTop (nhds 0) := by
    rw [show (fun n : ℕ ↦ (2 : ℝ) / (2 * ((n : ℝ) + 1))) = fun n : ℕ ↦ (((n : ℝ) + 1))⁻¹ by
      ext n; field_simp]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine (prob_det oneRegDeg hdet ε hε).congr fun n ↦ ?_
  congr 1; ext C; simp [(hcomp n C).1, Fintype.card_fin]

/-- Hub-and-leaves degree sequence on $n + 2$ vertices: vertex $0$ has degree $3(n + 1)$ and the
remaining $n + 1$ leaf vertices have degree $1$. -/
def hubLeavesDeg (n : ℕ) (v : Fin (n + 2)) : ℕ := if v = 0 then 3 * (n + 1) else 1

theorem hubLeaves_not_tendstoInConfigProb_zero :
    Tendsto (fun n ↦ Fintype.card (Fin (n + 2))) atTop atTop ∧
      (∀ n, Even (degreeSequenceSum (hubLeavesDeg n))) ∧
      Summable (fun j : ℕ ↦ (j : ℝ) * (PMF.pure 1 j).toReal) ∧
      (∀ j : ℕ, Tendsto
        (fun n ↦ (degreeCount (hubLeavesDeg n) j : ℝ) / (Fintype.card (Fin (n + 2)) : ℝ))
        atTop (nhds (PMF.pure 1 j).toReal)) ∧
      0 < PMF.pure 1 1 ∧ ¬ IsSupercriticalPMF (PMF.pure 1) ∧
      ¬ TendstoInConfigProb hubLeavesDeg
        (fun n C ↦ (C.largestComponentVertices : ℝ) / (Fintype.card (Fin (n + 2)) : ℝ)) 0 := by
  obtain ⟨hsum, _, hp1, hnsup⟩ := pure_one_aux
  have hdsum : ∀ n, degreeSequenceSum (hubLeavesDeg n) = 2 * (2 * (n + 1)) := fun n ↦ by
    rw [degreeSequenceSum_def, Fin.sum_univ_succ]; simp [hubLeavesDeg, Fin.succ_ne_zero]; omega
  have hinv0 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 2))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ _ ↦ by simp only [Fintype.card_fin]; omega⟩,
    fun n ↦ ⟨2 * (n + 1), by rw [hdsum]; ring⟩, hsum, fun j ↦ ?_, hp1, hnsup, fun hconv ↦ ?_⟩
  · rcases eq_or_ne j 1 with rfl | hj
    · have hdc (n : ℕ) : degreeCount (hubLeavesDeg n) 1 = n + 1 := by
        rw [degreeCount, card_filter, Fin.sum_univ_succ]
        simp [hubLeavesDeg, Fin.succ_ne_zero]
      rw [show (fun n : ℕ ↦ (degreeCount (hubLeavesDeg n) 1 : ℝ) /
          (Fintype.card (Fin (n + 2)) : ℝ)) = fun n : ℕ ↦ 1 - (((n : ℝ) + 2))⁻¹ by
        ext n; rw [hdc, Fintype.card_fin]; push_cast
        have : (n : ℝ) + 2 ≠ 0 := by positivity
        field_simp; ring]
      simpa [PMF.pure_apply] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv0
    · simp only [PMF.pure_apply, hj, ↓reduceIte, ENNReal.toReal_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv0
        (fun _ ↦ by positivity) fun n ↦ ?_
      have hle1 : degreeCount (hubLeavesDeg n) j ≤ 1 := by
        rw [degreeCount, card_filter, Fin.sum_univ_succ]
        simp only [hubLeavesDeg, ↓reduceIte, Fin.succ_ne_zero, hj.symm, sum_const_zero, add_zero]
        split_ifs <;> omega
      rw [Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat, ← one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hle1) (by positivity)
  · have hprob_ge : ∀ n : ℕ, (1 / 4 : ℝ) ≤ @configProb (Fin (n + 2)) _ _ (hubLeavesDeg n)
        (fun C ↦ (1 / 2 : ℝ) ≤ |(C.largestComponentVertices : ℝ) /
          (Fintype.card (Fin (n + 2)) : ℝ) - 0|) (Classical.decPred _) := fun n ↦ by
      classical
      let lf (i : Fin (n + 1)) : Stub (hubLeavesDeg n) :=
        ⟨i.succ, ⟨0, by simp [hubLeavesDeg, Fin.succ_ne_zero]⟩⟩
      let hb : Finset (Stub (hubLeavesDeg n)) := univ.filter (·.1 ∈ ({0} : Finset (Fin (n + 2))))
      have hhb : #hb = 3 * (n + 1) := by
        simpa [hb, hubLeavesDeg] using card_filter_stub_fst_mem (hubLeavesDeg n) {0}
      let lc (C : Configuration (hubLeavesDeg n)) : ℕ :=
        #(univ.filter fun i : Fin (n + 1) ↦ (C (lf i)).1 = 0)
      let E (C : Configuration (hubLeavesDeg n)) : Prop :=
        (1 / 2 : ℝ) ≤ |(C.largestComponentVertices : ℝ) / ((n + 2 : ℕ) : ℝ) - 0|
      let N : ℝ := Fintype.card (Configuration (hubLeavesDeg n))
      have hN : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr
        (Configuration.nonempty_of_even ⟨2 * (n + 1), by rw [hdsum]; ring⟩))
      have hv1_ge : ∀ C, 1 + lc C ≤ C.largestComponentVertices := fun C ↦ by
        let S : Finset (Fin (n + 2)) := insert 0
          ((univ.filter fun i : Fin (n + 1) ↦ (C (lf i)).1 = 0).image Fin.succ)
        have hSc : #S = 1 + lc C := by
          rw [card_insert_of_notMem (by simp [Fin.succ_ne_zero]),
            card_image_of_injective _ (Fin.succ_injective _), add_comm]
        have hSs : S ⊆ componentVertFinset C (C.toSimpleGraph.connectedComponentMk 0) := by
          intro v hv; rw [mem_componentVertFinset, SimpleGraph.ConnectedComponent.mem_supp_iff]
          rcases mem_insert.mp hv with rfl | hv'
          · rfl
          · obtain ⟨i, hi, rfl⟩ := mem_image.mp hv'
            exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
              ((Configuration.toSimpleGraph_adj C i.succ 0).mpr ⟨Fin.succ_ne_zero i,
                ⟨0, by simp [hubLeavesDeg, Fin.succ_ne_zero]⟩, (mem_filter.mp hi).2⟩)
        exact hSc ▸ (card_le_card hSs).trans (C.card_comp_le_largest _)
      have hpt : ∀ C, (lc C : ℝ) ≤ ((n : ℝ) + 1) / 2 + ((n : ℝ) + 1) * (if E C then 1 else 0) :=
        fun C ↦ by
          by_cases hE : E C
          · simp only [hE, ↓reduceIte, mul_one]
            have : (lc C : ℝ) ≤ (n : ℝ) + 1 := by
              exact_mod_cast (card_filter_le _ _).trans_eq (by simp)
            linarith
          · simp only [hE, ↓reduceIte, mul_zero, add_zero]
            have hlt : (C.largestComponentVertices : ℝ) / ((n : ℝ) + 2) < 1 / 2 := by
              dsimp [E] at hE; rw [not_le, sub_zero, abs_of_nonneg (by positivity)] at hE
              simpa [Nat.cast_add] using hE
            have hv : 1 + (lc C : ℝ) ≤ C.largestComponentVertices := by exact_mod_cast hv1_ge C
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)] at hlt; linarith
      have hexp_eq : (∑ C : Configuration (hubLeavesDeg n), (lc C : ℝ)) / N =
          (3 * ((n : ℝ) + 1) ^ 2) / (4 * ((n : ℝ) + 1) - 1) := by
        have hlc : ∀ C, (lc C : ℝ) = ∑ i : Fin (n + 1), ∑ s ∈ hb,
            if C (lf i) = s then (1 : ℝ) else 0 := fun C ↦ by
          simp_rw [sum_ite_eq hb _ (fun _ ↦ (1 : ℝ)), hb, mem_filter, mem_univ, true_and,
            mem_singleton]; simp [lc, sum_boole]
        simp_rw [hlc]; rw [sum_comm, sum_div]
        have hinner : ∀ i : Fin (n + 1), (∑ C : Configuration (hubLeavesDeg n), ∑ s ∈ hb,
            if C (lf i) = s then (1 : ℝ) else 0) / N =
            (3 * ((n : ℝ) + 1)) / (4 * ((n : ℝ) + 1) - 1) := fun i ↦ by
          rw [sum_comm, sum_div]
          have hs_eq : ∀ s ∈ hb, (∑ C : Configuration (hubLeavesDeg n),
              if C (lf i) = s then (1 : ℝ) else 0) / N =
              1 / (4 * ((n : ℝ) + 1) - 1) := fun s hs ↦ by
            have hs0 : s.1 = 0 := by simpa [hb] using hs
            have hp := configProb_pair_eq (hdsum n)
              (fun h : lf i = s ↦ Fin.succ_ne_zero i ((congrArg Sigma.fst h).trans hs0))
            rw [configProb_def] at hp; dsimp [N]; rw [sum_boole]
            exact hp.trans (by congr 1; push_cast; ring)
          rw [sum_congr rfl hs_eq, sum_const, hhb, nsmul_eq_mul]; push_cast; ring
        simp_rw [hinner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      have hexp_ge : 3 / 4 * ((n : ℝ) + 1) ≤ (∑ C, (lc C : ℝ)) / N := by
        rw [hexp_eq, le_div_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])]; nlinarith
      have hexp_le : (∑ C, (lc C : ℝ)) / N ≤
          ((n : ℝ) + 1) / 2 + ((n : ℝ) + 1) * configProb (hubLeavesDeg n) E := by
        have hs := div_le_div_of_nonneg_right (sum_le_sum fun C (_ : C ∈ univ) ↦ hpt C) hN.le
        rw [sum_add_distrib, add_div, sum_const, card_univ, nsmul_eq_mul,
          mul_div_cancel_left₀ _ hN.ne', ← mul_sum, mul_div_assoc] at hs
        simpa [configProb_def, sum_boole, N] using hs
      have hprob_eq : configProb (hubLeavesDeg n) E =
          @configProb (Fin (n + 2)) _ _ (hubLeavesDeg n) (fun C ↦ (1 / 2 : ℝ) ≤
            |(C.largestComponentVertices : ℝ) / (Fintype.card (Fin (n + 2)) : ℝ) - 0|)
            (Classical.decPred _) := by simp only [configProb_def, Fintype.card_fin]; congr 2
      rw [← hprob_eq]; nlinarith [show (0 : ℝ) < (n : ℝ) + 1 by positivity]
    obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp (hconv (1 / 2) (by norm_num)))
      (1 / 4) (by norm_num)).exists
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (configProb_nonneg _ _)] at hn
    linarith [hprob_ge n]

end ProbabilityTheory.ConfigurationModel
