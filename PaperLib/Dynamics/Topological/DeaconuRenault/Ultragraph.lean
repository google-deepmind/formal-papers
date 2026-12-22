module

public import Mathlib.Data.ENat.Basic
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Ultragraphs, Condition (RFUM), Ultrapaths, and Cylinder Topology

Combinatorial and topological foundations of ultragraph shift spaces:
`PaperLib.Dynamics.Ultragraph`, generated nonempty set algebra `MemSetAlg` ($\mathcal{G}^0$),
emitted edges `emitted`, sinks and minimal infinite emitters, Condition (RFUM) and unique finite
decomposition `existsUnique_rfum_decomp`, paths (`IsPath`, `InfPath`), ultrapaths `Ultrapath`, shift
space `ShiftPoint`, cylinders `cylinder`, punctured cylinders `puncturedCylinder`, and the cylinder
topology `instTopologicalSpaceShiftPoint`.

## Main declarations

* `PaperLib.Dynamics.Ultragraph`, `PaperLib.Dynamics.Ultragraph.MemSetAlg`,
  `PaperLib.Dynamics.Ultragraph.MemSetAlg.nonempty`,
  `PaperLib.Dynamics.Ultragraph.MemSetAlg.biUnion_finset`,
  `PaperLib.Dynamics.Ultragraph.countable_memSetAlg`, `PaperLib.Dynamics.Ultragraph.emitted`,
  `PaperLib.Dynamics.Ultragraph.IsSink`, `PaperLib.Dynamics.Ultragraph.HasNoSinks`,
  `PaperLib.Dynamics.Ultragraph.IsInfEmitter`, `PaperLib.Dynamics.Ultragraph.IsMinInfEmitter`,
  `PaperLib.Dynamics.Ultragraph.IsMinInfEmitter.inter_finite`,
  `PaperLib.Dynamics.Ultragraph.IsMinInfEmitter.singleton_of_infinite`,
  `PaperLib.Dynamics.Ultragraph.HasNoSinks.finite_of_emitted_finite`,
  `PaperLib.Dynamics.Ultragraph.SatisfiesRFUM`, `PaperLib.Dynamics.Ultragraph.mem_rfum_minInf_iff`,
  `PaperLib.Dynamics.Ultragraph.existsUnique_rfum_decomp`.
* `PaperLib.Dynamics.Ultragraph.IsPath`, `PaperLib.Dynamics.Ultragraph.pathRange`,
  `PaperLib.Dynamics.Ultragraph.pathSource`, `PaperLib.Dynamics.Ultragraph.InfPath`,
  `PaperLib.Dynamics.Ultragraph.infPath_take_isPath`, `PaperLib.Dynamics.Ultragraph.infPathShift`,
  `PaperLib.Dynamics.Ultragraph.infPathCons`, `PaperLib.Dynamics.Ultragraph.Ultrapath`,
  `PaperLib.Dynamics.Ultragraph.Ultrapath.IsSimple`,
  `PaperLib.Dynamics.Ultragraph.Ultrapath.ofEdge`,
  `PaperLib.Dynamics.Ultragraph.Ultrapath.withRange`,
  `PaperLib.Dynamics.Ultragraph.Ultrapath.appendEdge`,
  `PaperLib.Dynamics.Ultragraph.countable_ultrapath`.
* `PaperLib.Dynamics.Ultragraph.ShiftPoint`, `PaperLib.Dynamics.Ultragraph.cylinder`,
  `PaperLib.Dynamics.Ultragraph.prefixPath`, `PaperLib.Dynamics.Ultragraph.puncturedCylinder`,
  `PaperLib.Dynamics.Ultragraph.puncturedCylinder_empty`,
  `PaperLib.Dynamics.Ultragraph.puncturedCylinder_eq_sdiff`,
  `PaperLib.Dynamics.Ultragraph.cylinder_eq_rfum_decomp`,
  `PaperLib.Dynamics.Ultragraph.cylinder_eq_union_rfum`,
  `PaperLib.Dynamics.Ultragraph.simple_cylinder_separates_points`,
  `PaperLib.Dynamics.Ultragraph.cylinder_separates_points`,
  `PaperLib.Dynamics.Ultragraph.cylinder_inter_eq_empty_or_cylinder`,
  `PaperLib.Dynamics.Ultragraph.cylinderBasis`,
  `PaperLib.Dynamics.Ultragraph.countable_cylinderBasis`,
  `PaperLib.Dynamics.Ultragraph.instTopologicalSpaceShiftPoint`,
  `PaperLib.Dynamics.Ultragraph.isTopologicalBasis_cylinderBasis`,
  `PaperLib.Dynamics.Ultragraph.isOpen_cylinder`,
  `PaperLib.Dynamics.Ultragraph.isOpen_puncturedCylinder`,
  `PaperLib.Dynamics.Ultragraph.isClosed_cylinder`,
  `PaperLib.Dynamics.Ultragraph.isClosed_puncturedCylinder`,
  `PaperLib.Dynamics.Ultragraph.hasBasis_nhds_of_isFin`,
  `PaperLib.Dynamics.Ultragraph.hasBasis_nhds_inf`,
  `PaperLib.Dynamics.Ultragraph.instT2SpaceShiftPoint`.

## References

* M. Tomforde, *A unified approach to Exel-Laca algebras and C*-algebras associated to graphs*,
  J. Operator Theory **50** (2003), 345–368.
* D. Gonçalves and B. B. Uggioni, *Ultragraph shift spaces and chaos*,
  Bull. Sci. Math. **158** (2020), 102807, DOI: `10.1016/j.bulsci.2019.102807`.
* I. Raeburn, *Graph Algebras*, CBMS Regional Conference Series in Mathematics, vol. 103,
  American Mathematical Society, 2005.
* Daniel Gonçalves, Danilo Royer, Felipe Augusto Tasca, *Entropy of local homeomorphisms with
  applications to infinite alphabet shift spaces*, arXiv:2301.09238 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set TopologicalSpace Topology

namespace PaperLib.Dynamics

/-! ### 1. Ultragraphs, Generated Set Algebra, and Condition (RFUM) -/

/-- An *ultragraph* `(V, E, source, range)` with nonempty-valued edge ranges. -/
@[ext] structure Ultragraph (V E : Type*) where
  /-- The source vertex of an edge. -/ source : E → V
  /-- The range vertex set of an edge. -/ range : E → Set V
  /-- Every edge has nonempty range. -/ range_nonempty : ∀ e : E, (range e).Nonempty

namespace Ultragraph
section SetAlgebra
variable {V E : Type*} (G : Ultragraph V E)

/-- The generated nonempty set algebra `𝒢⁰` of `G`. -/
inductive MemSetAlg (G : Ultragraph V E) : Set V → Prop where
  | singleton (v : V) : MemSetAlg G {v} | range (e : E) : MemSetAlg G (G.range e)
  | union {A B : Set V} : MemSetAlg G A → MemSetAlg G B → MemSetAlg G (A ∪ B)
  | inter {A B : Set V} : MemSetAlg G A → MemSetAlg G B → (A ∩ B).Nonempty → MemSetAlg G (A ∩ B)

theorem MemSetAlg.nonempty {G : Ultragraph V E} {A : Set V} (hA : G.MemSetAlg A) : A.Nonempty := by
  induction hA with
  | singleton v => exact singleton_nonempty v | range e => exact G.range_nonempty e
  | union _ _ ihA _ => exact ihA.mono subset_union_left | inter _ _ hne => exact hne

theorem MemSetAlg.biUnion_finset {G : Ultragraph V E} {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → Set V} (hf : ∀ i ∈ s, G.MemSetAlg (f i)) : G.MemSetAlg (⋃ i ∈ s, f i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t _ _ ih =>
    exact (show (⋃ i ∈ t.cons a ‹_›, f i) = f a ∪ ⋃ i ∈ t, f i by ext x; simp) ▸
      .union (hf a (Finset.mem_cons_self a t)) (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- When `V` and `E` are countable, the generated set algebra `𝒢⁰` is countable. -/
theorem countable_memSetAlg [Countable V] [Countable E] :
    Countable {A : Set V // G.MemSetAlg A} := by
  let step (S : Set (Set V)) : Set (Set V) :=
    S ∪ (⋃ A ∈ S, ⋃ B ∈ S, {A ∪ B}) ∪ (⋃ A ∈ S, ⋃ B ∈ S, {C | C = A ∩ B ∧ C.Nonempty})
  let B₀ : Set (Set V) := Set.range singleton ∪ Set.range G.range
  have hChain : (⋃ n : ℕ, step^[n] B₀).Countable := countable_iUnion fun n ↦ by
    induction n with
    | zero => exact (countable_range _).union (countable_range _)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (ih.union (ih.biUnion fun _ _ ↦ ih.biUnion fun _ _ ↦ countable_singleton _)).union
        (ih.biUnion fun A _ ↦ ih.biUnion fun B _ ↦ (countable_singleton (A ∩ B)).mono fun _ h ↦ h.1)
  have hsub : ∀ {k l}, k ≤ l → step^[k] B₀ ⊆ step^[l] B₀ := fun hkl ↦ by
    induction hkl with
    | refl => exact Subset.rfl
    | step _ ih =>
      rw [Function.iterate_succ_apply']; exact ih.trans (subset_union_left.trans subset_union_left)
  refine Set.Countable.to_subtype (s := {A | G.MemSetAlg A}) (hChain.mono fun A hA ↦ ?_)
  induction hA with
  | singleton v => exact mem_iUnion.mpr ⟨0, Or.inl ⟨v, rfl⟩⟩
  | range e => exact mem_iUnion.mpr ⟨0, Or.inr ⟨e, rfl⟩⟩
  | union _ _ ih₁ ih₂ =>
    obtain ⟨m, hm⟩ := mem_iUnion.mp ih₁; obtain ⟨n, hn⟩ := mem_iUnion.mp ih₂
    refine mem_iUnion.mpr ⟨max m n + 1, ?_⟩; rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inr (mem_biUnion (hsub (le_max_left m n) hm)
      (mem_biUnion (hsub (le_max_right m n) hn) rfl)))
  | inter _ _ hne ih₁ ih₂ =>
    obtain ⟨m, hm⟩ := mem_iUnion.mp ih₁; obtain ⟨n, hn⟩ := mem_iUnion.mp ih₂
    refine mem_iUnion.mpr ⟨max m n + 1, ?_⟩; rw [Function.iterate_succ_apply']
    exact Or.inr (mem_biUnion (hsub (le_max_left m n) hm)
      (mem_biUnion (hsub (le_max_right m n) hn) ⟨rfl, hne⟩))

/-- The set `ε(A)` of edges whose source belongs to `A`. -/
@[expose] def emitted (A : Set V) : Set E := {e : E | G.source e ∈ A}

theorem emitted_def (A : Set V) : G.emitted A = {e : E | G.source e ∈ A} := rfl

@[simp, grind =] theorem mem_emitted {A : Set V} {e : E} :
    e ∈ G.emitted A ↔ G.source e ∈ A := Iff.rfl

theorem emitted_mono {A B : Set V} (h : A ⊆ B) : G.emitted A ⊆ G.emitted B := fun _ he ↦ h he

/-- A vertex `v` is a *sink* if it emits no edges. -/
@[expose] def IsSink (v : V) : Prop := G.emitted {v} = ∅

theorem isSink_def (v : V) : G.IsSink v ↔ G.emitted {v} = ∅ := Iff.rfl

@[grind =] theorem isSink_iff (v : V) : G.IsSink v ↔ ∀ e : E, G.source e ≠ v := by
  simp [IsSink, Set.eq_empty_iff_forall_notMem]

/-- An ultragraph `G` *has no sinks* if every vertex emits at least one edge. -/
@[expose] def HasNoSinks : Prop := ∀ v : V, (G.emitted {v}).Nonempty

theorem hasNoSinks_def : G.HasNoSinks ↔ ∀ v : V, (G.emitted {v}).Nonempty := Iff.rfl

theorem HasNoSinks.finite_of_emitted_finite {G : Ultragraph V E} (hns : G.HasNoSinks)
    {A : Set V} (hfin : (G.emitted A).Finite) : A.Finite :=
  (hfin.image G.source).subset fun v hv ↦
    let ⟨e, he⟩ := hns v; ⟨e, by simpa [show G.source e = v from he] using hv, he⟩

/-- A set `A ∈ 𝒢⁰` is an *infinite emitter* if `G.emitted A` is infinite. -/
@[expose] def IsInfEmitter (A : Set V) : Prop := G.MemSetAlg A ∧ (G.emitted A).Infinite

theorem isInfEmitter_def (A : Set V) :
    G.IsInfEmitter A ↔ G.MemSetAlg A ∧ (G.emitted A).Infinite := Iff.rfl

/-- A set `A ∈ 𝒢⁰` is a *minimal infinite emitter* if it has no proper infinite-emitting subset in
`𝒢⁰`. -/
@[expose] def IsMinInfEmitter (A : Set V) : Prop :=
  G.IsInfEmitter A ∧ ∀ B, G.IsInfEmitter B → B ⊆ A → B = A

theorem isMinInfEmitter_def (A : Set V) :
    G.IsMinInfEmitter A ↔ G.IsInfEmitter A ∧ ∀ B, G.IsInfEmitter B → B ⊆ A → B = A := Iff.rfl

theorem IsMinInfEmitter.memSetAlg {G : Ultragraph V E} {A : Set V} (h : G.IsMinInfEmitter A) :
    G.MemSetAlg A := h.1.1

theorem IsMinInfEmitter.singleton_of_infinite {G : Ultragraph V E} {v : V}
    (hinf : (G.emitted {v}).Infinite) : G.IsMinInfEmitter {v} :=
  ⟨⟨.singleton v, hinf⟩, fun _ hB hsub ↦
    (subset_singleton_iff_eq.mp hsub).resolve_left hB.1.nonempty.ne_empty⟩

theorem IsMinInfEmitter.inter_emitted_finite_of_not_subset {G : Ultragraph V E} {M A : Set V}
    (hM : G.IsMinInfEmitter M) (hA : G.MemSetAlg A) (hnsub : ¬ M ⊆ A) :
    (G.emitted (M ∩ A)).Finite := by
  by_contra hinf
  have hne : (M ∩ A).Nonempty := let ⟨e, he⟩ := Set.Infinite.nonempty hinf; ⟨G.source e, he⟩
  exact hnsub ((hM.2 (M ∩ A) ⟨.inter hM.1.1 hA hne, hinf⟩ inter_subset_left) ▸ inter_subset_right)

theorem IsMinInfEmitter.inter_finite {G : Ultragraph V E} (hns : G.HasNoSinks) {M₁ M₂ : Set V}
    (hM₁ : G.IsMinInfEmitter M₁) (hM₂ : G.IsMinInfEmitter M₂) (hne : M₁ ≠ M₂) :
    (M₁ ∩ M₂).Finite ∧ (G.emitted (M₁ ∩ M₂)).Finite :=
  have hfin := hM₁.inter_emitted_finite_of_not_subset hM₂.1.1 fun hsub ↦ hne (hM₂.2 M₁ hM₁.1 hsub)
  ⟨hns.finite_of_emitted_finite hfin, hfin⟩

/-- *Condition (RFUM)*: every edge range decomposes as a finite set of finitely-emitting vertices
together with a finite union of minimal infinite emitters. -/
@[expose] def SatisfiesRFUM : Prop := ∀ e : E, ∃ (F : Finset V) (J : Finset (Set V)),
  (∀ v ∈ F, (G.emitted {v}).Finite) ∧ (∀ M ∈ J, G.IsMinInfEmitter M) ∧
  G.range e = (F : Set V) ∪ ⋃ M ∈ J, M

theorem satisfiesRFUM_def : G.SatisfiesRFUM ↔ ∀ e : E, ∃ (F : Finset V) (J : Finset (Set V)),
    (∀ v ∈ F, (G.emitted {v}).Finite) ∧ (∀ M ∈ J, G.IsMinInfEmitter M) ∧
    G.range e = (F : Set V) ∪ ⋃ M ∈ J, M := Iff.rfl

/-- In any RFUM decomposition `A = F ∪ ⋃ M ∈ J, M`, `J` consists of the minimal infinite emitters
in `A`. -/
theorem mem_rfum_minInf_iff {A : Set V} {F : Finset V} {J : Finset (Set V)}
    (hF : ∀ v ∈ F, (G.emitted {v}).Finite) (hJ : ∀ M ∈ J, G.IsMinInfEmitter M)
    (hA : A = (F : Set V) ∪ ⋃ M ∈ J, M) {M : Set V} : M ∈ J ↔ G.IsMinInfEmitter M ∧ M ⊆ A := by
  refine ⟨fun hM ↦ ⟨hJ M hM, fun _ hv ↦ hA ▸ Or.inr (mem_biUnion hM hv)⟩, fun ⟨hM, hsub⟩ ↦ ?_⟩
  have hEmit : G.emitted M ⊆ G.emitted F ∪ ⋃ M' ∈ (J : Set (Set V)), G.emitted (M ∩ M') := by
    intro e he; rcases hA ▸ hsub he with hv | hU
    · exact Or.inl hv
    · simp only [mem_iUnion, exists_prop] at hU
      obtain ⟨M', hM', hs⟩ := hU; exact Or.inr (mem_biUnion hM' ⟨he, hs⟩)
  have hFinF : (G.emitted (F : Set V)).Finite :=
    (show G.emitted (F : Set V) = ⋃ v ∈ (F : Set V), G.emitted {v} by ext e; simp) ▸
      F.finite_toSet.biUnion fun v hv ↦ hF v hv
  have hEx : ∃ M' ∈ J, (G.emitted (M ∩ M')).Infinite := by
    by_contra hAll; push Not at hAll
    exact hM.1.2 ((hFinF.union (J.finite_toSet.biUnion fun M' hM' ↦ hAll M' hM')).subset hEmit)
  obtain ⟨M', hM'J, hInfMM'⟩ := hEx
  have hne : (M ∩ M').Nonempty := let ⟨e, he⟩ := Set.Infinite.nonempty hInfMM'; ⟨G.source e, he⟩
  have hInf : G.IsInfEmitter (M ∩ M') := ⟨.inter hM.1.1 (hJ M' hM'J).1.1 hne, hInfMM'⟩
  exact ((hM.2 _ hInf inter_subset_left).symm.trans ((hJ M' hM'J).2 _ hInf inter_subset_right)) ▸
    hM'J

private theorem mk_disjoint_rfum_decomp {A : Set V} {F₀ : Finset V} {J : Finset (Set V)}
    (hF₀ : ∀ v ∈ F₀, (G.emitted {v}).Finite) (hJ : ∀ M ∈ J, G.IsMinInfEmitter M)
    (hA : A = (F₀ : Set V) ∪ ⋃ M ∈ J, M) :
    ∃ p : Finset V × Finset (Set V), (∀ v ∈ p.1, (G.emitted {v}).Finite) ∧
      (∀ M ∈ p.2, G.IsMinInfEmitter M) ∧ Disjoint (p.1 : Set V) (⋃ M ∈ p.2, M) ∧
      A = (p.1 : Set V) ∪ ⋃ M ∈ p.2, M := by
  classical
  refine ⟨(F₀.filter fun v ↦ v ∉ ⋃ M ∈ J, M, J), fun v hv ↦ hF₀ v (Finset.mem_filter.mp hv).1, hJ,
    Set.disjoint_left.mpr fun v hv hU ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2 hU, ?_⟩
  rw [hA]; ext v; simp only [mem_union, Finset.mem_coe, Finset.mem_filter]; tauto

/-- *de Castro–Gonçalves Unique RFUM Decomposition*: under no sinks and Condition (RFUM), every
`A ∈ 𝒢⁰` decomposes uniquely as `A = F ∪ ⋃ M ∈ J, M`. -/
theorem existsUnique_rfum_decomp (hns : G.HasNoSinks) (hrfum : G.SatisfiesRFUM)
    {A : Set V} (hA : G.MemSetAlg A) :
    ∃! p : Finset V × Finset (Set V), (∀ v ∈ p.1, (G.emitted {v}).Finite) ∧
      (∀ M ∈ p.2, G.IsMinInfEmitter M) ∧ Disjoint (p.1 : Set V) (⋃ M ∈ p.2, M) ∧
      A = (p.1 : Set V) ∪ ⋃ M ∈ p.2, M := by
  classical
  have hex : ∃ p : Finset V × Finset (Set V), (∀ v ∈ p.1, (G.emitted {v}).Finite) ∧
      (∀ M ∈ p.2, G.IsMinInfEmitter M) ∧ Disjoint (p.1 : Set V) (⋃ M ∈ p.2, M) ∧
      A = (p.1 : Set V) ∪ ⋃ M ∈ p.2, M := by
    induction hA with
    | singleton v =>
      by_cases hinf : (G.emitted {v}).Infinite
      · exact ⟨(∅, {{v}}), by simp, fun M hM ↦
          Finset.mem_singleton.mp hM ▸ IsMinInfEmitter.singleton_of_infinite hinf, by simp, by simp⟩
      · exact ⟨({v}, ∅), fun w hw ↦ Finset.mem_singleton.mp hw ▸ Set.not_infinite.mp hinf,
          by simp, by simp, by simp⟩
    | range e =>
      obtain ⟨F₀, J, hF₀, hJ, hEq⟩ := hrfum e; exact G.mk_disjoint_rfum_decomp hF₀ hJ hEq
    | union _ _ ihA ihB =>
      obtain ⟨⟨F₁, J₁⟩, hF₁, hJ₁, _, hEq₁⟩ := ihA; obtain ⟨⟨F₂, J₂⟩, hF₂, hJ₂, _, hEq₂⟩ := ihB
      refine G.mk_disjoint_rfum_decomp (F₀ := F₁ ∪ F₂) (J := J₁ ∪ J₂)
        (fun v hv ↦ (Finset.mem_union.mp hv).elim (hF₁ v) (hF₂ v))
        (fun M hM ↦ (Finset.mem_union.mp hM).elim (hJ₁ M) (hJ₂ M)) ?_
      rw [hEq₁, hEq₂]; ext v
      simp only [mem_union, Finset.mem_coe, Finset.mem_union, mem_iUnion, exists_prop]
      exact ⟨fun h ↦ h.elim (fun h₁ ↦ h₁.elim (fun hv ↦ Or.inl (Or.inl hv))
          fun ⟨M, hM, hv⟩ ↦ Or.inr ⟨M, Or.inl hM, hv⟩)
        (fun h₂ ↦ h₂.elim (fun hv ↦ Or.inl (Or.inr hv))
          fun ⟨M, hM, hv⟩ ↦ Or.inr ⟨M, Or.inr hM, hv⟩),
        fun h ↦ h.elim (fun hv ↦ hv.elim (fun h1 ↦ Or.inl (Or.inl h1))
          (fun h2 ↦ Or.inr (Or.inl h2))) fun ⟨M, hM, hv⟩ ↦ hM.elim
            (fun h1 ↦ Or.inl (Or.inr ⟨M, h1, hv⟩)) fun h2 ↦ Or.inr (Or.inr ⟨M, h2, hv⟩)⟩
    | @inter A₁ A₂ _ _ _ ihA ihB =>
      obtain ⟨⟨F₁, J₁⟩, hF₁, hJ₁, _, hEq₁⟩ := ihA; obtain ⟨⟨F₂, J₂⟩, hF₂, hJ₂, _, hEq₂⟩ := ihB
      let J := J₁ ∩ J₂; let S : Set V := (A₁ ∩ A₂) \ ⋃ M ∈ J, M
      have hSub : S ⊆ (F₁ : Set V) ∪ (F₂ : Set V) ∪ ⋃ M₁ ∈ (J₁ : Set (Set V)),
          ⋃ M₂ ∈ (J₂ : Set (Set V)), if M₁ = M₂ then (∅ : Set V) else M₁ ∩ M₂ := by
        intro v ⟨⟨hv₁, hv₂⟩, hvJ⟩
        by_cases h1 : v ∈ (F₁ : Set V); · exact Or.inl (Or.inl h1)
        by_cases h2 : v ∈ (F₂ : Set V); · exact Or.inl (Or.inr h2)
        have hU₁ : v ∈ ⋃ M ∈ J₁, M := (hEq₁ ▸ hv₁).resolve_left h1
        have hU₂ : v ∈ ⋃ M ∈ J₂, M := (hEq₂ ▸ hv₂).resolve_left h2
        simp only [mem_iUnion, exists_prop] at hU₁ hU₂
        obtain ⟨M₁, hM₁, hvM₁⟩ := hU₁; obtain ⟨M₂, hM₂, hvM₂⟩ := hU₂
        have hne : M₁ ≠ M₂ := fun heq ↦
          hvJ (mem_biUnion (Finset.mem_inter.mpr ⟨hM₁, heq ▸ hM₂⟩) hvM₁)
        exact Or.inr (mem_biUnion hM₁ (mem_biUnion hM₂ (by simp [hne, hvM₁, hvM₂])))
      have hFinS : S.Finite := ((F₁.finite_toSet.union F₂.finite_toSet).union
        (J₁.finite_toSet.biUnion fun M₁ hM₁ ↦ J₂.finite_toSet.biUnion fun M₂ hM₂ ↦ by
          split_ifs with heq
          · exact finite_empty
          · exact ((hJ₁ M₁ hM₁).inter_finite hns (hJ₂ M₂ hM₂) heq).1)).subset hSub
      refine ⟨(hFinS.toFinset, J), ?_, fun M hM ↦ hJ₁ M (Finset.mem_inter.mp hM).1,
        by rw [Set.Finite.coe_toFinset]; exact disjoint_sdiff_self_left, ?_⟩
      · intro v hv; rcases hSub (hFinS.mem_toFinset.mp hv) with (hv1 | hv2) | hvOff
        · exact hF₁ v hv1
        · exact hF₂ v hv2
        · simp only [mem_iUnion, exists_prop] at hvOff
          obtain ⟨M₁, hM₁, M₂, hM₂, hvM⟩ := hvOff; split_ifs at hvM with heq
          · exact False.elim hvM
          · exact ((hJ₁ M₁ hM₁).inter_finite hns (hJ₂ M₂ hM₂) heq).2.subset
              (G.emitted_mono (singleton_subset_iff.mpr hvM))
      · rw [Set.Finite.coe_toFinset]; refine (sdiff_union_of_subset fun v hv ↦ ?_).symm
        simp only [mem_iUnion, exists_prop] at hv
        obtain ⟨M, hM, hvM⟩ := hv; obtain ⟨hM₁, hM₂⟩ := Finset.mem_inter.mp hM
        exact ⟨hEq₁ ▸ Or.inr (mem_biUnion hM₁ hvM), hEq₂ ▸ Or.inr (mem_biUnion hM₂ hvM)⟩
  obtain ⟨p, hp⟩ := hex
  refine ⟨p, hp, fun ⟨F', J'⟩ ⟨hF', hJ', hDisj', hEq'⟩ ↦ ?_⟩
  have hJeq : J' = p.2 := Finset.ext fun M ↦ by
    rw [G.mem_rfum_minInf_iff hF' hJ' hEq', G.mem_rfum_minInf_iff hp.1 hp.2.1 hp.2.2.2]
  refine Prod.ext (Finset.ext fun v ↦ ?_) hJeq
  have hv₁ : v ∈ F' ↔ v ∈ A \ ⋃ M ∈ J', M := by
    rw [hEq', union_sdiff_right, sdiff_eq_left.mpr hDisj']; exact Finset.mem_coe.symm
  have hv₂ : v ∈ p.1 ↔ v ∈ A \ ⋃ M ∈ p.2, M := by
    rw [hp.2.2.2, union_sdiff_right, sdiff_eq_left.mpr hp.2.2.1]; exact Finset.mem_coe.symm
  rw [hv₁, hv₂, hJeq]

end SetAlgebra

/-! ### 2. Finite Paths, Infinite Paths, and Ultrapaths -/

section Paths
variable {V E : Type*} (G : Ultragraph V E)

/-- A finite list `l` is a *finite path* if `G.source l[i + 1] ∈ G.range l[i]` for consecutive
edges. -/
@[expose] def IsPath (l : List E) : Prop :=
  ∀ i (hi : i + 1 < l.length), G.source l[i + 1] ∈ G.range l[i]

theorem isPath_def (l : List E) :
    G.IsPath l ↔ ∀ i (hi : i + 1 < l.length), G.source l[i + 1] ∈ G.range l[i] := Iff.rfl

@[simp] theorem isPath_nil : G.IsPath [] := fun _ hi ↦ by simp at hi

@[simp] theorem isPath_singleton (e : E) : G.IsPath [e] := fun _ hi ↦ by simp at hi

theorem isPath_cons {e : E} {l : List E} :
    G.IsPath (e :: l) ↔ G.IsPath l ∧ ∀ h : l ≠ [], G.source (l.head h) ∈ G.range e := by
  refine ⟨fun h ↦ ⟨fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi), fun hne ↦ by
    have h0 := h 0 (Nat.succ_lt_succ (List.length_pos_of_ne_nil hne))
    simpa [List.head_eq_getElem_zero] using h0⟩, fun ⟨hl, hhd⟩ i hi ↦ ?_⟩
  cases i with
  | zero => have hne : l ≠ [] := fun hemp ↦ by simp [hemp] at hi
            simpa [List.head_eq_getElem_zero] using hhd hne
  | succ j => exact hl j (Nat.lt_of_succ_lt_succ hi)

theorem isPath_append_iff {l₁ l₂ : List E} :
    G.IsPath (l₁ ++ l₂) ↔ G.IsPath l₁ ∧ G.IsPath l₂ ∧
      ∀ (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []), G.source (l₂.head h₂) ∈ G.range (l₁.getLast h₁) := by
  induction l₁ with
  | nil => simp
  | cons e t ih =>
    simp only [List.cons_append, G.isPath_cons, ih, ne_eq, reduceCtorEq, not_false_eq_true]
    cases t with
    | nil => simp
    | cons e' t' =>
      simp only [List.cons_append, List.head_cons, List.getLast_cons (List.cons_ne_nil e' t'),
        reduceCtorEq, not_false_eq_true, forall_const]; tauto

theorem IsPath.take {G : Ultragraph V E} {l : List E} (h : G.IsPath l) (n : ℕ) :
    G.IsPath (l.take n) := fun i hi ↦ by
  rw [List.length_take] at hi
  simpa [List.getElem_take] using h i (lt_of_lt_of_le hi (Nat.min_le_right _ _))

/-- The range set `G.range (l.getLast hne)` of a nonempty finite path `l`. -/
@[expose] def pathRange (l : List E) (hne : l ≠ []) : Set V := G.range (l.getLast hne)

theorem pathRange_def (l : List E) (hne : l ≠ []) :
    G.pathRange l hne = G.range (l.getLast hne) := rfl

@[simp, grind =] theorem pathRange_singleton (e : E) (hne : [e] ≠ []) :
    G.pathRange [e] hne = G.range e := rfl

@[simp, grind =] theorem pathRange_concat (l : List E) (e : E) (hne : l ++ [e] ≠ []) :
    G.pathRange (l ++ [e]) hne = G.range e := by simp [pathRange]

/-- The source vertex `G.source (l.head hne)` of a nonempty finite path `l`. -/
@[expose] def pathSource (l : List E) (hne : l ≠ []) : V := G.source (l.head hne)

theorem pathSource_def (l : List E) (hne : l ≠ []) :
    G.pathSource l hne = G.source (l.head hne) := rfl

@[simp, grind =] theorem pathSource_cons (e : E) (l : List E) (hne : e :: l ≠ []) :
    G.pathSource (e :: l) hne = G.source e := rfl

/-- An *infinite path* in `G`: `γ : ℕ → E` with `G.source (γ (i + 1)) ∈ G.range (γ i)`. -/
abbrev InfPath (G : Ultragraph V E) := {γ : ℕ → E // ∀ i, G.source (γ (i + 1)) ∈ G.range (γ i)}

theorem infPath_take_isPath (γ : G.InfPath) (n : ℕ) :
    G.IsPath (List.ofFn fun i : Fin n ↦ γ.val i) := fun i hi ↦ by
  simp only [List.length_ofFn] at hi; simpa using γ.property i

/-- Shifting an infinite path left by one edge. -/
@[expose] def infPathShift (γ : G.InfPath) : G.InfPath :=
  ⟨fun i ↦ γ.val (i + 1), fun i ↦ γ.property (i + 1)⟩

@[simp, grind =] theorem infPathShift_val (γ : G.InfPath) (i : ℕ) :
    (G.infPathShift γ).val i = γ.val (i + 1) := rfl

/-- Prepending a compatible edge `e` to an infinite path `γ`. -/
@[expose] def infPathCons (e : E) (γ : G.InfPath) (h : G.source (γ.val 0) ∈ G.range e) :
    G.InfPath :=
  ⟨fun i ↦ match i with | 0 => e | n + 1 => γ.val n,
    fun i ↦ match i with | 0 => h | n + 1 => γ.property n⟩

@[simp, grind =] theorem infPathCons_zero (e : E) (γ : G.InfPath)
    (h : G.source (γ.val 0) ∈ G.range e) : (G.infPathCons e γ h).val 0 = e := rfl

@[simp, grind =] theorem infPathCons_succ (e : E) (γ : G.InfPath)
    (h : G.source (γ.val 0) ∈ G.range e) (n : ℕ) : (G.infPathCons e γ h).val (n + 1) = γ.val n :=
      rfl

/-- An *ultrapath* in `G`: length-`0` `(A, A)` (`A ∈ 𝒢⁰`) or positive-length `(α, A)`. -/
inductive Ultrapath (G : Ultragraph V E) where
  | zero (A : Set V) (hA : G.MemSetAlg A) : Ultrapath G
  | pos (α : List E) (hne : α ≠ []) (hpath : G.IsPath α) (A : Set V) (hA : G.MemSetAlg A)
      (hsub : A ⊆ G.pathRange α hne) : Ultrapath G

namespace Ultrapath
variable {G : Ultragraph V E} {A B : Set V} {hA : G.MemSetAlg A} {hB : G.MemSetAlg B}
  {α : List E} {hne : α ≠ []} {hpath : G.IsPath α} {hsub : A ⊆ G.pathRange α hne}

/-- The length of an ultrapath. -/
@[expose] def length : G.Ultrapath → ℕ | .zero _ _ => 0 | .pos α _ _ _ _ _ => α.length

@[simp, grind =] theorem length_zero : (Ultrapath.zero A hA).length = 0 := rfl

@[simp, grind =] theorem length_pos : (Ultrapath.pos α hne hpath A hA hsub).length = α.length := rfl

/-- The range set `r(p) ∈ 𝒢⁰` of an ultrapath `p`. -/
@[expose] def range : G.Ultrapath → Set V | .zero A _ => A | .pos _ _ _ A _ _ => A

@[simp, grind =] theorem range_zero : (Ultrapath.zero A hA).range = A := rfl

@[simp, grind =] theorem range_pos : (Ultrapath.pos α hne hpath A hA hsub).range = A := rfl

theorem range_memSetAlg (p : G.Ultrapath) : G.MemSetAlg p.range := by
  cases p with | zero _ hA => exact hA | pos _ _ _ _ hA _ => exact hA

/-- The underlying finite list of edges of an ultrapath (`[]` for length `0`). -/
@[expose] def edges : G.Ultrapath → List E | .zero _ _ => [] | .pos α _ _ _ _ _ => α

@[simp, grind =] theorem edges_zero : (Ultrapath.zero A hA).edges = [] := rfl

@[simp, grind =] theorem edges_pos : (Ultrapath.pos α hne hpath A hA hsub).edges = α := rfl

@[simp, grind =] theorem edges_length (p : G.Ultrapath) : p.edges.length = p.length := by
  cases p <;> rfl

@[ext] theorem ext {p q : G.Ultrapath} (he : p.edges = q.edges) (hr : p.range = q.range) :
    p = q := by
  cases p with
  | zero _ _ => cases q with
    | zero _ _ => simp only [range_zero] at hr; subst hr; rfl
    | pos _ hne _ _ _ _ => exact absurd he.symm hne
  | pos _ hne _ _ _ _ => cases q with
    | zero _ _ => exact absurd he hne
    | pos _ _ _ _ _ _ => simp only [edges_pos, range_pos] at he hr; subst he hr; rfl

/-- An ultrapath is *simple* if its range is a vertex singleton or a minimal infinite emitter. -/
@[expose] def IsSimple (p : G.Ultrapath) : Prop :=
  (∃ v : V, p.range = {v}) ∨ G.IsMinInfEmitter p.range

theorem isSimple_def (p : G.Ultrapath) :
    p.IsSimple ↔ (∃ v : V, p.range = {v}) ∨ G.IsMinInfEmitter p.range := Iff.rfl

/-- The length-`1` ultrapath `(e, G.range e)` associated to an edge `e`. -/
@[expose] def ofEdge (G : Ultragraph V E) (e : E) : G.Ultrapath :=
  .pos [e] (List.cons_ne_nil _ _) (G.isPath_singleton e) (G.range e) (.range e) Subset.rfl

@[simp, grind =] theorem ofEdge_length (G : Ultragraph V E) (e : E) :
    (Ultrapath.ofEdge G e).length = 1 := rfl

@[simp, grind =] theorem ofEdge_range (G : Ultragraph V E) (e : E) :
    (Ultrapath.ofEdge G e).range = G.range e := rfl

@[simp, grind =] theorem ofEdge_edges (G : Ultragraph V E) (e : E) :
    (Ultrapath.ofEdge G e).edges = [e] := rfl

/-- Restricting the range of an ultrapath `p` to a subset `B ∈ 𝒢⁰` of `p.range`. -/
@[expose] def withRange (p : G.Ultrapath) (B : Set V) (hB : G.MemSetAlg B) (hsub : B ⊆ p.range) :
    G.Ultrapath :=
  match p with
  | .zero _ _ => .zero B hB | .pos α hne hp _ _ hsub' => .pos α hne hp B hB (hsub.trans hsub')

@[simp, grind =] theorem withRange_length (p : G.Ultrapath) (hsub : B ⊆ p.range) :
    (p.withRange B hB hsub).length = p.length := by cases p <;> rfl

@[simp, grind =] theorem withRange_range (p : G.Ultrapath) (hsub : B ⊆ p.range) :
    (p.withRange B hB hsub).range = B := by cases p <;> rfl

@[simp, grind =] theorem withRange_edges (p : G.Ultrapath) (hsub : B ⊆ p.range) :
    (p.withRange B hB hsub).edges = p.edges := by cases p <;> rfl

/-- Appending an edge `e` emitted from `p.range` to an ultrapath `p`. -/
@[expose] def appendEdge (p : G.Ultrapath) (e : E) (he : G.source e ∈ p.range) : G.Ultrapath :=
  match p with
  | .zero _ _ => Ultrapath.ofEdge G e
  | .pos α _ hp _ _ hsub =>
    .pos (α ++ [e]) (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
      (G.isPath_append_iff.mpr ⟨hp, G.isPath_singleton e, fun _ _ ↦ hsub he⟩)
      (G.range e) (.range e) (by simp)

@[simp, grind =] theorem appendEdge_length (p : G.Ultrapath) (e : E) (he : G.source e ∈ p.range) :
    (p.appendEdge e he).length = p.length + 1 := by cases p <;> simp [appendEdge]

@[simp, grind =] theorem appendEdge_range (p : G.Ultrapath) (e : E) (he : G.source e ∈ p.range) :
    (p.appendEdge e he).range = G.range e := by cases p <;> rfl

@[simp, grind =] theorem appendEdge_edges (p : G.Ultrapath) (e : E) (he : G.source e ∈ p.range) :
    (p.appendEdge e he).edges = p.edges ++ [e] := by cases p <;> rfl
end Ultrapath

/-- When `V` and `E` are countable, the space of ultrapaths `G.Ultrapath` is countable. -/
theorem countable_ultrapath [Countable V] [Countable E] : Countable G.Ultrapath := by
  have := G.countable_memSetAlg
  exact Function.Injective.countable
    (f := fun p : G.Ultrapath ↦ (p.edges, (⟨p.range, p.range_memSetAlg⟩ : {A // G.MemSetAlg A})))
    fun _ _ h ↦ Ultrapath.ext (congrArg Prod.fst h) (congrArg (fun x ↦ x.2.val) h)

end Paths

/-! ### 3. Shift Space, Cylinders, Punctured Cylinders, and Cylinder Topology -/

section ShiftSpace
variable {V E : Type*} (G : Ultragraph V E)

private theorem enat_succ_le_of_lt {n : ℕ} {m : ℕ∞} (h : (n : ℕ∞) < m) :
    ((n + 1 : ℕ) : ℕ∞) ≤ m := by
  cases m with
  | top => exact le_top | coe _ => exact ENat.natCast_le_natCast.mpr (ENat.natCast_lt_natCast.mp h)

/-- A point of the *ultragraph shift space* `X = 𝔭^∞ ∪ X_fin`. -/
inductive ShiftPoint (G : Ultragraph V E) where
  | inf (γ : G.InfPath) : ShiftPoint G
  | finZero (A : Set V) (hA : G.IsMinInfEmitter A) : ShiftPoint G
  | finPos (α : List E) (hne : α ≠ []) (hpath : G.IsPath α) (A : Set V)
      (hA : G.IsMinInfEmitter A) (hsub : A ⊆ G.pathRange α hne) : ShiftPoint G

namespace ShiftPoint
variable {G : Ultragraph V E} {γ : G.InfPath} {A : Set V} {hA : G.IsMinInfEmitter A}
  {α : List E} {hne : α ≠ []} {hpath : G.IsPath α} {hsub : A ⊆ G.pathRange α hne}

/-- The length in `ℕ∞` of a shift point (`⊤`, `0`, or `α.length`). -/
@[expose] def length : G.ShiftPoint → ℕ∞
  | .inf _ => ⊤ | .finZero _ _ => 0 | .finPos α _ _ _ _ _ => (α.length : ℕ∞)

@[simp, grind =] theorem length_inf : (ShiftPoint.inf γ).length = ⊤ := rfl

@[simp, grind =] theorem length_finZero : (ShiftPoint.finZero A hA).length = 0 := rfl

@[simp, grind =] theorem length_finPos :
    (ShiftPoint.finPos α hne hpath A hA hsub).length = (α.length : ℕ∞) := rfl

/-- Predicate characterizing finite boundary paths `X_fin ⊆ G.ShiftPoint`. -/
@[expose] def IsFin (x : G.ShiftPoint) : Prop := x.length < ⊤

theorem isFin_def (x : G.ShiftPoint) : x.IsFin ↔ x.length < ⊤ := Iff.rfl

@[simp, grind =] theorem isFin_inf : (ShiftPoint.inf γ).IsFin ↔ False := by simp [IsFin]

@[simp] theorem isFin_finZero : (ShiftPoint.finZero A hA).IsFin := by simp [IsFin]

@[simp] theorem isFin_finPos : (ShiftPoint.finPos α hne hpath A hA hsub).IsFin := by simp [IsFin]

/-- The `i`-th edge (0-indexed) of a shift point, or `none` if `x.length ≤ i`. -/
@[expose] def edgeAt? : G.ShiftPoint → ℕ → Option E
  | .inf γ, i => some (γ.val i) | .finZero _ _, _ => none | .finPos α _ _ _ _ _, i => α[i]?

@[simp, grind =] theorem edgeAt?_inf (i : ℕ) : (ShiftPoint.inf γ).edgeAt? i = some (γ.val i) := rfl

@[simp, grind =] theorem edgeAt?_finZero (i : ℕ) : (ShiftPoint.finZero A hA).edgeAt? i = none := rfl

@[simp, grind =] theorem edgeAt?_finPos (i : ℕ) :
    (ShiftPoint.finPos α hne hpath A hA hsub).edgeAt? i = α[i]? := rfl

theorem edgeAt?_eq_some_lt_length {x : G.ShiftPoint} {i : ℕ} {e : E} (h : x.edgeAt? i = some e) :
    (i : ℕ∞) < x.length := by
  cases x with
  | inf _ => exact ENat.natCast_lt_top i | finZero _ _ => simp at h
  | finPos _ _ _ _ _ _ =>
    simp only [edgeAt?_finPos, List.getElem?_eq_some_iff] at h
    exact ENat.natCast_lt_natCast.mpr h.1

theorem exists_edgeAt?_of_lt_length {x : G.ShiftPoint} {i : ℕ} (h : (i : ℕ∞) < x.length) :
    ∃ e : E, x.edgeAt? i = some e := by
  cases x with
  | inf γ => exact ⟨γ.val i, rfl⟩ | finZero _ _ => exact absurd h (not_lt_of_ge (OrderBot.bot_le _))
  | finPos α _ _ _ _ _ =>
    have hlt : i < α.length := ENat.natCast_lt_natCast.mp h; exact ⟨α[i], by simp [hlt]⟩

/-- The list of the first `n` edges of a shift point. -/
@[expose] def prefixList : G.ShiftPoint → ℕ → List E
  | .inf γ, n => List.ofFn fun i : Fin n ↦ γ.val i | .finZero _ _, _ => []
  | .finPos α _ _ _ _ _, n => α.take n

@[simp, grind =] theorem prefixList_inf (n : ℕ) :
    (ShiftPoint.inf γ).prefixList n = List.ofFn fun i : Fin n ↦ γ.val i := rfl

@[simp, grind =] theorem prefixList_finZero (n : ℕ) :
    (ShiftPoint.finZero A hA).prefixList n = [] := rfl

@[simp, grind =] theorem prefixList_finPos (n : ℕ) :
    (ShiftPoint.finPos α hne hpath A hA hsub).prefixList n = α.take n := rfl

@[simp, grind =] theorem prefixList_zero (x : G.ShiftPoint) : x.prefixList 0 = [] := by
  cases x <;> simp

theorem prefixList_length {x : G.ShiftPoint} {n : ℕ} (hn : (n : ℕ∞) ≤ x.length) :
    (x.prefixList n).length = n := by
  cases x with
  | inf _ => simp
  | finZero _ _ =>
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero (ENat.natCast_le_natCast.mp hn); subst hn0; simp
  | finPos _ _ _ _ _ _ => simp [List.length_take, Nat.min_eq_left (ENat.natCast_le_natCast.mp hn)]

theorem prefixList_isPath (x : G.ShiftPoint) (n : ℕ) : G.IsPath (x.prefixList n) := by
  cases x with
  | inf γ => exact G.infPath_take_isPath γ n | finZero _ _ => exact G.isPath_nil
  | finPos _ _ hpath _ _ _ => exact hpath.take n

theorem prefixList_take (x : G.ShiftPoint) {m n : ℕ} (h : m ≤ n) :
    (x.prefixList n).take m = x.prefixList m := by
  cases x with
  | inf _ =>
    refine List.ext_getElem (by simp [Nat.min_eq_left h]) fun _ _ _ ↦ by simp [List.getElem_take]
  | finZero _ _ => simp | finPos _ _ _ _ _ _ => simp [List.take_take, Nat.min_eq_left h]

theorem prefixList_getElem? (x : G.ShiftPoint) {i n : ℕ} (hi : i < n) :
    (x.prefixList n)[i]? = x.edgeAt? i := by
  cases x with
  | inf _ => simp [hi] | finZero _ _ => simp
  | finPos _ _ _ _ _ _ => simp [List.getElem?_take_of_lt hi]

theorem prefixList_succ_eq {x : G.ShiftPoint} {n : ℕ} {e : E} (h : x.edgeAt? n = some e) :
    x.prefixList (n + 1) = x.prefixList n ++ [e] := by
  cases x with
  | inf _ =>
    simp only [edgeAt?_inf, Option.some.injEq] at h
    rw [prefixList_inf, List.ofFn_succ', List.concat_eq_append, prefixList_inf, Fin.val_last, h]
    rfl
  | finZero _ _ => simp at h
  | finPos _ _ _ _ _ _ =>
    simp only [edgeAt?_finPos, List.getElem?_eq_some_iff] at h
    obtain ⟨hlt, rfl⟩ := h; simp only [prefixList_finPos]; rw [List.take_add_one]; simp [hlt]

/-- Viewing a finite boundary path `x ∈ X_fin` as an ultrapath in `G.Ultrapath`. -/
@[expose] def toUltrapath : (x : G.ShiftPoint) → x.IsFin → G.Ultrapath
  | .inf _, hx => absurd hx (lt_irrefl ⊤) | .finZero A hA, _ => .zero A hA.1.1
  | .finPos α hne hpath A hA hsub, _ => .pos α hne hpath A hA.1.1 hsub

@[simp, grind =] theorem toUltrapath_finZero (hx : (ShiftPoint.finZero A hA).IsFin) :
    (ShiftPoint.finZero A hA).toUltrapath hx = .zero A hA.1.1 := rfl

@[simp, grind =] theorem toUltrapath_finPos (hx : (ShiftPoint.finPos α hne hpath A hA hsub).IsFin) :
    (ShiftPoint.finPos α hne hpath A hA hsub).toUltrapath hx =
      .pos α hne hpath A hA.1.1 hsub := rfl

@[simp, grind =] theorem toUltrapath_length (x : G.ShiftPoint) (hx : x.IsFin) :
    ((x.toUltrapath hx).length : ℕ∞) = x.length := by
  cases x with
  | inf _ => exact absurd hx (lt_irrefl ⊤) | finZero _ _ => rfl | finPos _ _ _ _ _ _ => rfl

theorem toUltrapath_range_isMinInfEmitter (x : G.ShiftPoint) (hx : x.IsFin) :
    G.IsMinInfEmitter (x.toUltrapath hx).range := by
  cases x with
  | inf _ => exact absurd hx (lt_irrefl ⊤)
  | finZero _ hA => exact hA | finPos _ _ _ _ hA _ => exact hA

theorem toUltrapath_isSimple (x : G.ShiftPoint) (hx : x.IsFin) : (x.toUltrapath hx).IsSimple :=
  Or.inr (x.toUltrapath_range_isMinInfEmitter hx)

theorem toUltrapath_injective {x y : G.ShiftPoint} (hx : x.IsFin) (hy : y.IsFin)
    (h : x.toUltrapath hx = y.toUltrapath hy) : x = y := by
  cases x with
  | inf _ => exact absurd hx (lt_irrefl ⊤)
  | finZero A _ => cases y with
    | inf _ => exact absurd hy (lt_irrefl ⊤)
    | finZero B _ => have hAB : A = B := congrArg Ultrapath.range h; subst hAB; rfl
    | finPos _ hne _ _ _ _ => exact absurd (congrArg Ultrapath.edges h).symm hne
  | finPos α hneα _ A _ _ => cases y with
    | inf _ => exact absurd hy (lt_irrefl ⊤)
    | finZero _ _ => exact absurd (congrArg Ultrapath.edges h) hneα
    | finPos β _ _ B _ _ =>
      have hαβ : α = β := congrArg Ultrapath.edges h
      have hAB : A = B := congrArg Ultrapath.range h; subst hαβ hAB; rfl
end ShiftPoint

private theorem prefix_agree_transfer {z y : G.ShiftPoint} {k n : ℕ} (hkn : k < n)
    (hpre : y.prefixList n = z.prefixList n) :
    y.prefixList k = z.prefixList k ∧ y.edgeAt? k = z.edgeAt? k :=
  ⟨by rw [← ShiftPoint.prefixList_take y (le_of_lt hkn), hpre,
      ShiftPoint.prefixList_take z (le_of_lt hkn)],
   by rw [← ShiftPoint.prefixList_getElem? y hkn, hpre, ShiftPoint.prefixList_getElem? z hkn]⟩

/-- The *cylinder set* `D_p ⊆ G.ShiftPoint` of shift points having `p` as an initial segment. -/
@[expose] def cylinder (p : G.Ultrapath) : Set G.ShiftPoint :=
  match p with
  | .zero B _ => {x | match x with
      | .finZero A _ => A ⊆ B | .finPos α hne _ _ _ _ => G.pathSource α hne ∈ B
      | .inf γ => G.source (γ.val 0) ∈ B}
  | .pos β _ _ B _ _ => {x | match x with
      | .finZero _ _ => False
      | .finPos α _ _ A _ _ => (α = β ∧ A ⊆ B) ∨ (β.length < α.length ∧ α.take β.length = β ∧
          ∃ h : β.length < α.length, G.source α[β.length] ∈ B)
      | .inf γ => List.ofFn (fun i : Fin β.length ↦ γ.val i) = β ∧ G.source (γ.val β.length) ∈ B}

section CylinderSimp
variable {G} {γ : G.InfPath} {A B : Set V} {hA : G.IsMinInfEmitter A} {hB : G.MemSetAlg B}
  {α β : List E} {hneα : α ≠ []} {hneβ : β ≠ []} {hpathα : G.IsPath α} {hpathβ : G.IsPath β}
  {hsubα : A ⊆ G.pathRange α hneα} {hsubβ : B ⊆ G.pathRange β hneβ}
@[simp, grind =] theorem mem_cylinder_zero_inf :
    ShiftPoint.inf γ ∈ G.cylinder (.zero B hB) ↔ G.source (γ.val 0) ∈ B := Iff.rfl

@[simp, grind =] theorem mem_cylinder_zero_finZero :
    ShiftPoint.finZero A hA ∈ G.cylinder (.zero B hB) ↔ A ⊆ B := Iff.rfl

@[simp, grind =] theorem mem_cylinder_zero_finPos :
    ShiftPoint.finPos α hneα hpathα A hA hsubα ∈ G.cylinder (.zero B hB) ↔
      G.pathSource α hneα ∈ B := Iff.rfl

@[simp, grind =] theorem mem_cylinder_pos_inf :
    ShiftPoint.inf γ ∈ G.cylinder (.pos β hneβ hpathβ B hB hsubβ) ↔
      List.ofFn (fun i : Fin β.length ↦ γ.val i) = β ∧ G.source (γ.val β.length) ∈ B := Iff.rfl

@[simp, grind =] theorem mem_cylinder_pos_finZero :
    ShiftPoint.finZero A hA ∈ G.cylinder (.pos β hneβ hpathβ B hB hsubβ) ↔ False := Iff.rfl

@[simp, grind =] theorem mem_cylinder_pos_finPos :
    ShiftPoint.finPos α hneα hpathα A hA hsubα ∈ G.cylinder (.pos β hneβ hpathβ B hB hsubβ) ↔
      (α = β ∧ A ⊆ B) ∨ (β.length < α.length ∧ α.take β.length = β ∧
        ∃ h : β.length < α.length, G.source α[β.length] ∈ B) := Iff.rfl
end CylinderSimp

/-- Unified membership characterization for any cylinder `G.cylinder p` and shift point `x`. -/
theorem mem_cylinder_iff {p : G.Ultrapath} {x : G.ShiftPoint} :
    x ∈ G.cylinder p ↔
      (∃ hx : x.IsFin, (x.toUltrapath hx).edges = p.edges ∧ (x.toUltrapath hx).range ⊆ p.range) ∨
      (x.prefixList p.length = p.edges ∧ ∃ e ∈ G.emitted p.range, x.edgeAt? p.length = some e) := by
  cases p with
  | zero B hB => cases x with
    | inf _ => simp | finZero _ _ => simp
    | finPos α hne _ _ _ _ =>
      have hpos : 0 < α.length := List.length_pos_of_ne_nil hne
      simp only [mem_cylinder_zero_finPos, Ultrapath.edges_zero, Ultrapath.range_zero,
        Ultrapath.length_zero, ShiftPoint.prefixList_zero, ShiftPoint.edgeAt?_finPos,
        ShiftPoint.toUltrapath_finPos, Ultrapath.edges_pos, mem_emitted,
        List.getElem?_eq_getElem hpos, Option.some.injEq, hne, false_and, true_and, pathSource_def,
        List.head_eq_getElem_zero]
      exact ⟨fun h ↦ Or.inr ⟨α[0], h, rfl⟩,
        fun h ↦ h.elim (fun ⟨_, hF⟩ ↦ hF.elim) fun ⟨_, he, hEq⟩ ↦ hEq ▸ he⟩
  | pos β hneβ _ B _ _ => cases x with
    | inf _ => simp | finZero _ _ => simp [hneβ.symm]
    | finPos α _ _ _ _ _ =>
      simp only [mem_cylinder_pos_finPos, ShiftPoint.isFin_finPos, ShiftPoint.toUltrapath_finPos,
        Ultrapath.edges_pos, Ultrapath.range_pos, Ultrapath.length_pos,
        ShiftPoint.prefixList_finPos, ShiftPoint.edgeAt?_finPos, mem_emitted,
        List.getElem?_eq_some_iff, exists_const]
      exact ⟨fun h ↦ h.elim Or.inl fun ⟨hlt, ht, _, hs⟩ ↦ Or.inr ⟨ht, α[β.length], hs, hlt, rfl⟩,
        fun h ↦ h.elim Or.inl fun ⟨ht, _, hs, hlt, hEq⟩ ↦ Or.inr ⟨hlt, ht, hlt, hEq ▸ hs⟩⟩

theorem mem_cylinder_length_le {p : G.Ultrapath} {x : G.ShiftPoint} (hx : x ∈ G.cylinder p) :
    (p.length : ℕ∞) ≤ x.length ∧ x.prefixList p.length = p.edges := by
  rcases G.mem_cylinder_iff.mp hx with ⟨hfin, hed, _⟩ | ⟨hpre, _, _, hedge⟩
  · have hlen : (p.length : ℕ∞) = x.length := by
      rw [← x.toUltrapath_length hfin, ← p.edges_length, ← (x.toUltrapath hfin).edges_length, hed]
    refine ⟨le_of_eq hlen, ?_⟩
    cases x with
    | inf _ => exact absurd hfin (lt_irrefl ⊤) | finZero _ _ => simpa using hed
    | finPos α _ _ _ _ _ => have hα : α = p.edges := hed; simp [hα]
  · exact ⟨le_of_lt (ShiftPoint.edgeAt?_eq_some_lt_length hedge), hpre⟩

theorem cylinder_withRange_subset {p : G.Ultrapath} {B : Set V} (hB : G.MemSetAlg B)
    (hsub : B ⊆ p.range) : G.cylinder (p.withRange B hB hsub) ⊆ G.cylinder p := fun _ hx ↦ by
  rw [G.mem_cylinder_iff] at hx ⊢
  simp only [Ultrapath.withRange_edges, Ultrapath.withRange_range, Ultrapath.withRange_length] at hx
  exact hx.elim (fun ⟨hfin, hed, hr⟩ ↦ Or.inl ⟨hfin, hed, hr.trans hsub⟩)
    fun ⟨hpre, e, he, hedge⟩ ↦ Or.inr ⟨hpre, e, hsub he, hedge⟩

theorem mem_cylinder_toUltrapath_iff {x : G.ShiftPoint} (hx : x.IsFin) {y : G.ShiftPoint} :
    y ∈ G.cylinder (x.toUltrapath hx) ↔ y = x ∨
      (y.prefixList (x.toUltrapath hx).length = (x.toUltrapath hx).edges ∧
        ∃ e ∈ G.emitted (x.toUltrapath hx).range,
          y.edgeAt? (x.toUltrapath hx).length = some e) := by
  rw [G.mem_cylinder_iff]
  refine or_congr_left ⟨fun ⟨hy, hed, hr⟩ ↦ ShiftPoint.toUltrapath_injective hy hx
    (Ultrapath.ext hed ((x.toUltrapath_range_isMinInfEmitter hx).2 _
      (y.toUltrapath_range_isMinInfEmitter hy).1 hr)), ?_⟩
  rintro rfl; exact ⟨hx, rfl, Subset.rfl⟩

@[simp] theorem self_mem_cylinder_toUltrapath (x : G.ShiftPoint) (hx : x.IsFin) :
    x ∈ G.cylinder (x.toUltrapath hx) := (G.mem_cylinder_toUltrapath_iff hx).mpr (Or.inl rfl)

private theorem edgeAt?_succ_mem_pathRange {y : G.ShiftPoint} {n : ℕ}
    (hne : y.prefixList (n + 1) ≠ []) {e : E} (he : y.edgeAt? (n + 1) = some e) :
    G.source e ∈ G.pathRange (y.prefixList (n + 1)) hne := by
  have hlt := ShiftPoint.edgeAt?_eq_some_lt_length he
  have hlen1 : (y.prefixList (n + 1)).length = n + 1 := ShiftPoint.prefixList_length (le_of_lt hlt)
  have hlen2 : (y.prefixList (n + 2)).length = n + 2 :=
    ShiftPoint.prefixList_length (enat_succ_le_of_lt hlt)
  have hstep := y.prefixList_isPath (n + 2) n (by omega)
  have hg1 : (y.prefixList (n + 2))[n]'(by omega) = (y.prefixList (n + 1)).getLast hne := by
    rw [List.getLast_eq_getElem]
    have hget := congrArg (fun l ↦ l[n]?) (ShiftPoint.prefixList_take y (Nat.le_succ (n + 1)))
    change ((y.prefixList (n + 2)).take (n + 1))[n]? = (y.prefixList (n + 1))[n]? at hget
    rw [List.getElem?_take_of_lt (Nat.lt_succ_self n), List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega)] at hget
    exact (Option.some.inj hget).trans (by congr 1; omega)
  have hg2 : (y.prefixList (n + 2))[n + 1]'(by omega) = e := by
    have hget := ShiftPoint.prefixList_getElem? y (n := n + 2) (Nat.lt_succ_self (n + 1))
    rw [List.getElem?_eq_getElem (by omega), he] at hget; exact Option.some.inj hget
  rwa [pathRange_def, ← hg1, ← hg2]

/-- The length-`(n + 1)` prefix ultrapath `(x₀ … xₙ, r(xₙ))` of `x` when `n < x.length`. -/
@[expose] def prefixPath (x : G.ShiftPoint) (n : ℕ) (h : (n : ℕ∞) < x.length) : G.Ultrapath :=
  have hne : x.prefixList (n + 1) ≠ [] := fun hemp ↦ by
    have := congrArg List.length hemp
    rw [ShiftPoint.prefixList_length (enat_succ_le_of_lt h)] at this; simp at this
  .pos (x.prefixList (n + 1)) hne (x.prefixList_isPath (n + 1))
    (G.pathRange (x.prefixList (n + 1)) hne) (.range _) Subset.rfl

@[simp, grind =] theorem prefixPath_length {x : G.ShiftPoint} {n : ℕ} (h : (n : ℕ∞) < x.length) :
    (G.prefixPath x n h).length = n + 1 := ShiftPoint.prefixList_length (enat_succ_le_of_lt h)

@[simp, grind =] theorem prefixPath_edges {x : G.ShiftPoint} {n : ℕ} (h : (n : ℕ∞) < x.length) :
    (G.prefixPath x n h).edges = x.prefixList (n + 1) := rfl

theorem mem_cylinder_prefixPath_iff {x : G.ShiftPoint} {n : ℕ} (h : (n : ℕ∞) < x.length)
    {y : G.ShiftPoint} :
    y ∈ G.cylinder (G.prefixPath x n h) ↔ y.prefixList (n + 1) = x.prefixList (n + 1) := by
  refine ⟨fun hy ↦ by
      simpa [G.prefixPath_length h, G.prefixPath_edges h] using (G.mem_cylinder_length_le hy).2,
    fun hpre ↦ ?_⟩
  have hne : y.prefixList (n + 1) ≠ [] := by
    rw [hpre]; intro hemp; have := congrArg List.length hemp
    rw [ShiftPoint.prefixList_length (enat_succ_le_of_lt h)] at this; simp at this
  have hr : (G.prefixPath x n h).range = G.pathRange (y.prefixList (n + 1)) hne := by
    simp only [prefixPath, pathRange_def, Ultrapath.range_pos, hpre]
  rw [G.mem_cylinder_iff, G.prefixPath_length h, G.prefixPath_edges h, hr]
  by_cases hlt : ((n + 1 : ℕ) : ℕ∞) < y.length
  · obtain ⟨e', he'⟩ := ShiftPoint.exists_edgeAt?_of_lt_length hlt
    exact Or.inr ⟨hpre, e', G.edgeAt?_succ_mem_pathRange hne he', he'⟩
  · have hlen_y : (y.prefixList (n + 1)).length = n + 1 := hpre ▸ G.prefixPath_length h
    cases y with
    | inf _ => exact absurd (ENat.natCast_lt_top (n + 1)) hlt | finZero _ _ => simp at hlen_y
    | finPos α _ _ _ _ hsubα =>
      have hαle : α.length ≤ n + 1 := ENat.natCast_le_natCast.mp (le_of_not_gt hlt)
      refine Or.inl ⟨by simp, by simpa [List.take_of_length_le hαle] using hpre, ?_⟩
      simpa [List.take_of_length_le hαle] using hsubα

theorem mem_cylinder_appendEdge_iff {p : G.Ultrapath} {e : E} (he : G.source e ∈ p.range)
    {x : G.ShiftPoint} :
    x ∈ G.cylinder (p.appendEdge e he) ↔
      x.prefixList p.length = p.edges ∧ x.edgeAt? p.length = some e := by
  refine ⟨fun hx ↦ ?_, fun ⟨hpre, hedge⟩ ↦ ?_⟩
  · obtain ⟨_, hpre⟩ := G.mem_cylinder_length_le hx
    simp only [Ultrapath.appendEdge_length, Ultrapath.appendEdge_edges] at hpre
    refine ⟨?_, ?_⟩
    · have ht := congrArg (List.take p.length) hpre
      rw [ShiftPoint.prefixList_take x (Nat.le_succ p.length), List.take_left' p.edges_length] at ht
      exact ht
    · have hg := congrArg (fun l ↦ l[p.length]?) hpre
      rw [ShiftPoint.prefixList_getElem? x (Nat.lt_succ_self p.length),
        List.getElem?_append_right (le_of_eq p.edges_length), p.edges_length, Nat.sub_self] at hg
      simpa using hg
  · have hlt := ShiftPoint.edgeAt?_eq_some_lt_length hedge
    have hpre1 : x.prefixList (p.length + 1) = p.edges ++ [e] := by
      rw [ShiftPoint.prefixList_succ_eq hedge, hpre]
    have hEq : p.appendEdge e he = G.prefixPath x p.length hlt := by
      ext <;> simp [prefixPath, hpre1]
    rw [hEq, G.mem_cylinder_prefixPath_iff hlt]

theorem mem_cylinder_ofEdge_iff {e : E} {x : G.ShiftPoint} :
    x ∈ G.cylinder (Ultrapath.ofEdge G e) ↔ x.edgeAt? 0 = some e := by
  simpa [Ultrapath.appendEdge] using G.mem_cylinder_appendEdge_iff
    (p := .zero {G.source e} (.singleton _)) (e := e) (mem_singleton _) (x := x)

/-- The *punctured cylinder* `D_{x, F}` around a finite boundary path `x ∈ X_fin` excluding `F`. -/
@[expose] def puncturedCylinder (x : G.ShiftPoint) (hx : x.IsFin) (F : Finset E) :
    Set G.ShiftPoint :=
  match x with
  | .inf _ => absurd hx (lt_irrefl ⊤)
  | .finZero B hB =>
    {y | y = .finZero B hB ∨ ∃ e ∈ G.emitted B \ (F : Set E), y.edgeAt? 0 = some e}
  | .finPos β hne hpath B hB hsub =>
    {y | y = .finPos β hne hpath B hB hsub ∨ (y ∈ G.cylinder (.pos β hne hpath B hB.1.1 hsub) ∧
        ∃ e ∈ G.emitted B \ (F : Set E), y.edgeAt? β.length = some e)}

@[simp, grind =] theorem mem_puncturedCylinder_finZero {B : Set V} {hB : G.IsMinInfEmitter B}
    {hx : (ShiftPoint.finZero B hB).IsFin} {F : Finset E} {y : G.ShiftPoint} :
    y ∈ G.puncturedCylinder (.finZero B hB) hx F ↔
      y = .finZero B hB ∨ ∃ e ∈ G.emitted B \ (F : Set E), y.edgeAt? 0 = some e := Iff.rfl

@[simp, grind =] theorem mem_puncturedCylinder_finPos {β : List E} {hne : β ≠ []}
    {hpath : G.IsPath β} {B : Set V} {hB : G.IsMinInfEmitter B} {hsub : B ⊆ G.pathRange β hne}
    {hx : (ShiftPoint.finPos β hne hpath B hB hsub).IsFin} {F : Finset E} {y : G.ShiftPoint} :
    y ∈ G.puncturedCylinder (.finPos β hne hpath B hB hsub) hx F ↔
      y = .finPos β hne hpath B hB hsub ∨ (y ∈ G.cylinder (.pos β hne hpath B hB.1.1 hsub) ∧
        ∃ e ∈ G.emitted B \ (F : Set E), y.edgeAt? β.length = some e) := Iff.rfl

/-- Unified membership characterization for punctured cylinders. -/
theorem mem_puncturedCylinder_iff {x : G.ShiftPoint} (hx : x.IsFin) {F : Finset E}
    {y : G.ShiftPoint} :
    y ∈ G.puncturedCylinder x hx F ↔ y = x ∨
      (y.prefixList (x.toUltrapath hx).length = (x.toUltrapath hx).edges ∧
        ∃ e ∈ G.emitted (x.toUltrapath hx).range \ (F : Set E),
          y.edgeAt? (x.toUltrapath hx).length = some e) := by
  cases x with
  | inf _ => exact absurd hx (lt_irrefl ⊤) | finZero _ _ => simp
  | finPos _ _ _ _ _ _ =>
    simp only [mem_puncturedCylinder_finPos, ShiftPoint.toUltrapath_finPos,
      Ultrapath.length_pos, Ultrapath.edges_pos, Ultrapath.range_pos]
    exact or_congr_right ⟨fun ⟨hy, he⟩ ↦ ⟨(G.mem_cylinder_length_le hy).2, he⟩,
      fun ⟨hp, e, he, hedge⟩ ↦ ⟨G.mem_cylinder_iff.mpr (Or.inr ⟨hp, e, he.1, hedge⟩), e, he, hedge⟩⟩

@[simp] theorem self_mem_puncturedCylinder (x : G.ShiftPoint) (hx : x.IsFin) (F : Finset E) :
    x ∈ G.puncturedCylinder x hx F := (G.mem_puncturedCylinder_iff hx).mpr (Or.inl rfl)

theorem puncturedCylinder_antitone (x : G.ShiftPoint) (hx : x.IsFin) {F₁ F₂ : Finset E}
    (h : F₁ ⊆ F₂) : G.puncturedCylinder x hx F₂ ⊆ G.puncturedCylinder x hx F₁ := fun _ hy ↦ by
  rw [G.mem_puncturedCylinder_iff hx] at hy ⊢
  exact hy.elim Or.inl fun ⟨hp, e, ⟨he, hn⟩, hg⟩ ↦ Or.inr ⟨hp, e, ⟨he, fun hm ↦ hn (h hm)⟩, hg⟩

@[simp, grind =] theorem puncturedCylinder_empty (x : G.ShiftPoint) (hx : x.IsFin) :
    G.puncturedCylinder x hx ∅ = G.cylinder (x.toUltrapath hx) := by
  ext y; rw [G.mem_puncturedCylinder_iff hx, G.mem_cylinder_toUltrapath_iff hx]; simp

/-- Every punctured cylinder `D_{x, F}` equals `D_x` minus the finite union of one-step extension
cylinders over edges `e ∈ F` emitted from `r(x)`. -/
theorem puncturedCylinder_eq_sdiff (x : G.ShiftPoint) (hx : x.IsFin) (F : Finset E) :
    G.puncturedCylinder x hx F = G.cylinder (x.toUltrapath hx) \
      ⋃ (e ∈ F) (he : G.source e ∈ (x.toUltrapath hx).range),
        G.cylinder ((x.toUltrapath hx).appendEdge e he) := by
  ext y
  simp only [G.mem_puncturedCylinder_iff hx, Set.mem_sdiff, G.mem_cylinder_toUltrapath_iff hx,
    mem_iUnion, exists_prop, G.mem_cylinder_appendEdge_iff]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨hpre, e, ⟨he, hnot⟩, hedge⟩)
    · refine ⟨Or.inl rfl, fun ⟨_, _, _, _, hedge⟩ ↦ ?_⟩
      have hlt := ShiftPoint.edgeAt?_eq_some_lt_length hedge
      rw [ShiftPoint.toUltrapath_length y hx] at hlt; exact lt_irrefl _ hlt
    · exact ⟨Or.inr ⟨hpre, e, he, hedge⟩, fun ⟨e', he'F, _, _, hedge'⟩ ↦
        hnot (Option.some.inj (hedge'.symm.trans hedge) ▸ he'F)⟩
  · rintro ⟨rfl | ⟨hpre, e, he, hedge⟩, hnot⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hpre, e, ⟨he, fun heF ↦ hnot ⟨e, heF, he, hpre, hedge⟩⟩, hedge⟩

/-- Explicit RFUM decomposition of `G.cylinder p` from an RFUM decomposition of `p.range`. -/
theorem cylinder_eq_rfum_decomp (p : G.Ultrapath) {F : Finset V} {J : Finset (Set V)}
    (hF : ∀ v ∈ F, (G.emitted {v}).Finite) (hJ : ∀ M ∈ J, G.IsMinInfEmitter M)
    (hA : p.range = (F : Set V) ∪ ⋃ M ∈ J, M) :
    G.cylinder p =
      (⋃ (v : V) (hv : v ∈ F), G.cylinder (p.withRange {v} (.singleton v)
        (by rw [hA]; exact singleton_subset_iff.mpr (Or.inl hv)))) ∪
      (⋃ (M : Set V) (hM : M ∈ J), G.cylinder (p.withRange M (hJ M hM).memSetAlg
        (by rw [hA]; exact fun _ hx ↦ Or.inr (mem_biUnion hM hx)))) := by
  ext y; simp only [mem_union, mem_iUnion]
  refine ⟨fun hy ↦ ?_, fun h ↦ h.elim (fun ⟨_, _, hy⟩ ↦ G.cylinder_withRange_subset _ _ hy)
    fun ⟨_, _, hy⟩ ↦ G.cylinder_withRange_subset _ _ hy⟩
  rcases G.mem_cylinder_iff.mp hy with ⟨hfin, hed, hr⟩ | ⟨hpre, e, he, hedge⟩
  · have hM := (G.mem_rfum_minInf_iff hF hJ hA).mpr ⟨y.toUltrapath_range_isMinInfEmitter hfin, hr⟩
    refine Or.inr ⟨(y.toUltrapath hfin).range, hM, G.mem_cylinder_iff.mpr (Or.inl ⟨hfin, ?_, ?_⟩)⟩
    · rw [Ultrapath.withRange_edges]; exact hed
    · rw [Ultrapath.withRange_range]
  · rcases hA ▸ he with hv | hU
    · refine Or.inl ⟨G.source e, hv, G.mem_cylinder_iff.mpr (Or.inr ?_)⟩
      rw [Ultrapath.withRange_length, Ultrapath.withRange_edges, Ultrapath.withRange_range]
      exact ⟨hpre, e, mem_singleton _, hedge⟩
    · simp only [mem_iUnion, exists_prop] at hU; obtain ⟨M, hM, hsrc⟩ := hU
      refine Or.inr ⟨M, hM, G.mem_cylinder_iff.mpr (Or.inr ?_)⟩
      rw [Ultrapath.withRange_length, Ultrapath.withRange_edges, Ultrapath.withRange_range]
      exact ⟨hpre, e, hsrc, hedge⟩

/-- Under no sinks and Condition (RFUM), every cylinder is a finite union of simple cylinders. -/
theorem cylinder_eq_union_rfum (hns : G.HasNoSinks) (hrfum : G.SatisfiesRFUM) (p : G.Ultrapath) :
    ∃ S : Finset G.Ultrapath, (∀ q ∈ S, q.IsSimple) ∧ G.cylinder p = ⋃ q ∈ S, G.cylinder q := by
  classical
  obtain ⟨⟨F, J⟩, ⟨hF, hJ, _, hA⟩, _⟩ := G.existsUnique_rfum_decomp hns hrfum p.range_memSetAlg
  let S₁ : Finset G.Ultrapath := F.attach.image fun v ↦
    p.withRange {v.val} (.singleton v.val)
      (by rw [hA]; exact singleton_subset_iff.mpr (Or.inl v.property))
  let S₂ : Finset G.Ultrapath :=
    J.attach.image fun M ↦ p.withRange M.val (hJ M.val M.property).memSetAlg
    (by rw [hA]; exact fun _ hx ↦ Or.inr (mem_biUnion M.property hx))
  refine ⟨S₁ ∪ S₂, fun q hq ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp hq with hq | hq
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hq
      exact Or.inl ⟨v.val, Ultrapath.withRange_range _ _⟩
    · obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp hq
      exact Or.inr (by rw [Ultrapath.withRange_range]; exact hJ M.val M.property)
  · rw [G.cylinder_eq_rfum_decomp p hF hJ hA]; ext y
    simp only [mem_union, mem_iUnion, exists_prop, Finset.mem_union, S₁, S₂,
      Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun h ↦ h.elim (fun ⟨v, hv, hy⟩ ↦ ⟨_, Or.inl ⟨v, hv, rfl⟩, hy⟩)
        fun ⟨M, hM, hy⟩ ↦ ⟨_, Or.inr ⟨M, hM, rfl⟩, hy⟩,
      fun ⟨_, hq, hy⟩ ↦ hq.elim (fun ⟨v, hv, heq⟩ ↦ Or.inl ⟨v, hv, heq ▸ hy⟩)
        fun ⟨M, hM, heq⟩ ↦ Or.inr ⟨M, hM, heq ▸ hy⟩⟩

private theorem exists_simple_prefix_of_lt_length {x : G.ShiftPoint} {n : ℕ}
    (h : (n : ℕ∞) < x.length) :
    ∃ p : G.Ultrapath, p.IsSimple ∧ p.length = n + 1 ∧ x ∈ G.cylinder p ∧
      ∀ y ∈ G.cylinder p, y.prefixList (n + 1) = x.prefixList (n + 1) := by
  have hplen : (G.prefixPath x n h).length = n + 1 := G.prefixPath_length h
  by_cases hlt : ((n + 1 : ℕ) : ℕ∞) < x.length
  · obtain ⟨e', he'⟩ := ShiftPoint.exists_edgeAt?_of_lt_length hlt
    have hne : x.prefixList (n + 1) ≠ [] := by
      have hl : (x.prefixList (n + 1)).length = n + 1 :=
        ShiftPoint.prefixList_length (enat_succ_le_of_lt h)
      intro hemp; simp [hemp] at hl
    let p := (G.prefixPath x n h).withRange {G.source e'} (.singleton _)
      (singleton_subset_iff.mpr (G.edgeAt?_succ_mem_pathRange hne he'))
    refine ⟨p, Or.inl ⟨G.source e', by simp [p]⟩, by simp [p, hplen],
      G.mem_cylinder_iff.mpr (Or.inr
        ⟨by simp [p, hplen, G.prefixPath_edges h], e', by simp [p], by simp [p, hplen, he']⟩),
      fun y hy ↦ by simpa [p, hplen, G.prefixPath_edges h] using (G.mem_cylinder_length_le hy).2⟩
  · have hEq : x.length = ((n + 1 : ℕ) : ℕ∞) :=
      le_antisymm (le_of_not_gt hlt) (enat_succ_le_of_lt h)
    have hfin : x.IsFin := by rw [ShiftPoint.isFin_def, hEq]; exact ENat.natCast_lt_top _
    have hlen : (x.toUltrapath hfin).length = n + 1 :=
      ENat.natCast_inj.mp (by rw [ShiftPoint.toUltrapath_length, hEq])
    refine ⟨x.toUltrapath hfin, x.toUltrapath_isSimple hfin, hlen,
      G.self_mem_cylinder_toUltrapath x hfin, fun y hy ↦ ?_⟩
    have h1 := (G.mem_cylinder_length_le hy).2
    have h2 := (G.mem_cylinder_length_le (G.self_mem_cylinder_toUltrapath x hfin)).2
    rw [hlen] at h1 h2; exact h1.trans h2.symm

/-- Simple cylinders separate points of `G.ShiftPoint`. -/
theorem simple_cylinder_separates_points {x y : G.ShiftPoint}
    (h : ∀ p : G.Ultrapath, p.IsSimple → (x ∈ G.cylinder p ↔ y ∈ G.cylinder p)) : x = y := by
  by_contra hne
  have hlt_sep : ∀ {a b : G.ShiftPoint}, a.length < b.length →
      (∀ p : G.Ultrapath, p.IsSimple → (a ∈ G.cylinder p ↔ b ∈ G.cylinder p)) → False := by
    intro a b hab hEq
    have ha : a.IsFin := lt_of_lt_of_le hab le_top
    have hlt : ((a.toUltrapath ha).length : ℕ∞) < b.length := by rwa [ShiftPoint.toUltrapath_length]
    obtain ⟨p, hsimp, hplen, hb, _⟩ := G.exists_simple_prefix_of_lt_length hlt
    have hle := (G.mem_cylinder_length_le ((hEq p hsimp).mpr hb)).1
    rw [hplen, ← ShiftPoint.toUltrapath_length a ha, ENat.natCast_le_natCast] at hle; omega
  rcases lt_trichotomy x.length y.length with hlt | heq | hgt
  · exact hlt_sep hlt h
  · by_cases hx : x.IsFin
    · rcases (G.mem_cylinder_toUltrapath_iff hx).mp ((h _ (x.toUltrapath_isSimple hx)).mp
        (G.self_mem_cylinder_toUltrapath x hx)) with rfl | ⟨_, _, _, hedge⟩
      · exact hne rfl
      · have hlt := ShiftPoint.edgeAt?_eq_some_lt_length hedge
        rw [ShiftPoint.toUltrapath_length x hx, heq] at hlt; exact lt_irrefl _ hlt
    · cases x with
      | finZero _ _ => simp at hx | finPos _ _ _ _ _ _ => simp at hx
      | inf γ₁ => cases y with
        | finZero _ _ => simp at heq | finPos _ _ _ _ _ _ => simp at heq
        | inf γ₂ =>
          have hex : ∃ k : ℕ, γ₁.val k ≠ γ₂.val k := by
            by_contra hall; push Not at hall
            exact hne (congrArg ShiftPoint.inf (Subtype.ext (funext hall)))
          obtain ⟨k, hk⟩ := hex
          obtain ⟨p, hsimp, _, hγ₁, hpre⟩ := G.exists_simple_prefix_of_lt_length (x := .inf γ₁)
            (n := k) (ENat.natCast_lt_top k)
          have hget := congrArg (fun l ↦ l[k]?) (hpre _ ((h p hsimp).mp hγ₁))
          rw [ShiftPoint.prefixList_getElem? _ (Nat.lt_succ_self k),
            ShiftPoint.prefixList_getElem? _ (Nat.lt_succ_self k)] at hget
          exact hk (Option.some.inj hget).symm
  · exact hlt_sep hgt fun p hp ↦ (h p hp).symm

/-- Cylinders separate points of `G.ShiftPoint`. -/
theorem cylinder_separates_points {x y : G.ShiftPoint}
    (h : ∀ p : G.Ultrapath, x ∈ G.cylinder p ↔ y ∈ G.cylinder p) : x = y :=
  G.simple_cylinder_separates_points fun p _ ↦ h p

/-- Intersection of two cylinders is either empty or a cylinder. -/
theorem cylinder_inter_eq_empty_or_cylinder (p₁ p₂ : G.Ultrapath) :
    G.cylinder p₁ ∩ G.cylinder p₂ = ∅ ∨
      ∃ q : G.Ultrapath, G.cylinder p₁ ∩ G.cylinder p₂ = G.cylinder q := by
  have hle : ∀ q₁ q₂ : G.Ultrapath, q₁.length ≤ q₂.length → G.cylinder q₁ ∩ G.cylinder q₂ = ∅ ∨
      ∃ q : G.Ultrapath, G.cylinder q₁ ∩ G.cylinder q₂ = G.cylinder q := by
    intro q₁ q₂ hlen
    by_cases hne : (G.cylinder q₁ ∩ G.cylinder q₂).Nonempty
    · obtain ⟨x₀, hx₀₁, hx₀₂⟩ := hne
      obtain ⟨_, hx₀pre₁⟩ := G.mem_cylinder_length_le hx₀₁
      obtain ⟨hx₀len₂, hx₀pre₂⟩ := G.mem_cylinder_length_le hx₀₂
      by_cases heq : q₁.length = q₂.length
      · have hed : q₁.edges = q₂.edges := by rw [← hx₀pre₁, heq, hx₀pre₂]
        have hR : (q₁.range ∩ q₂.range).Nonempty := by
          rcases G.mem_cylinder_iff.mp hx₀₁ with ⟨hf, h1, hr₁⟩ | ⟨_, e₁, he₁, hg₁⟩
          · rcases G.mem_cylinder_iff.mp hx₀₂ with ⟨_, _, hr₂⟩ | ⟨_, _, _, hg₂⟩
            · exact (x₀.toUltrapath hf).range_memSetAlg.nonempty.mono (subset_inter hr₁ hr₂)
            · have hlt := ShiftPoint.edgeAt?_eq_some_lt_length hg₂
              rw [← heq, ← q₁.edges_length, ← h1, Ultrapath.edges_length,
                ShiftPoint.toUltrapath_length x₀ hf] at hlt; exact absurd hlt (lt_irrefl _)
          · rcases G.mem_cylinder_iff.mp hx₀₂ with ⟨hf, h2, _⟩ | ⟨_, e₂, he₂, hg₂⟩
            · have hlt := ShiftPoint.edgeAt?_eq_some_lt_length hg₁
              rw [heq, ← q₂.edges_length, ← h2, Ultrapath.edges_length,
                ShiftPoint.toUltrapath_length x₀ hf] at hlt; exact absurd hlt (lt_irrefl _)
            · rw [← heq] at hg₂
              exact ⟨G.source e₁, he₁, Option.some.inj (hg₁.symm.trans hg₂) ▸ he₂⟩
        refine Or.inr ⟨q₁.withRange (q₁.range ∩ q₂.range)
          (.inter q₁.range_memSetAlg q₂.range_memSetAlg hR) inter_subset_left, ?_⟩
        ext x; simp only [mem_inter_iff, G.mem_cylinder_iff, Ultrapath.withRange_edges,
          Ultrapath.withRange_range, Ultrapath.withRange_length]
        refine ⟨?_, fun h ↦ h.elim
          (fun ⟨hf, h1, hr⟩ ↦ ⟨Or.inl ⟨hf, h1, hr.trans inter_subset_left⟩,
            Or.inl ⟨hf, h1.trans hed, hr.trans inter_subset_right⟩⟩)
          fun ⟨hpre, e, ⟨h1, h2⟩, hg⟩ ↦ ⟨Or.inr ⟨hpre, e, h1, hg⟩,
            Or.inr ⟨by rw [← heq, hpre, hed], e, h2, by rw [← heq]; exact hg⟩⟩⟩
        rintro ⟨⟨hf, h1, hr₁⟩ | ⟨hp₁, e₁, he₁, hg₁⟩, ⟨hf', h2, hr₂⟩ | ⟨_, _, he₂, hg₂⟩⟩
        · exact Or.inl ⟨hf, h1, subset_inter hr₁ hr₂⟩
        · have hlt := ShiftPoint.edgeAt?_eq_some_lt_length hg₂
          rw [← heq, ← q₁.edges_length, ← h1, Ultrapath.edges_length,
            ShiftPoint.toUltrapath_length x hf] at hlt; exact absurd hlt (lt_irrefl _)
        · have hlt := ShiftPoint.edgeAt?_eq_some_lt_length hg₁
          rw [heq, ← q₂.edges_length, ← h2, Ultrapath.edges_length,
            ShiftPoint.toUltrapath_length x hf'] at hlt; exact absurd hlt (lt_irrefl _)
        · rw [← heq] at hg₂
          exact Or.inr ⟨hp₁, e₁, ⟨he₁, Option.some.inj (hg₁.symm.trans hg₂) ▸ he₂⟩, hg₁⟩
      · have hlt : q₁.length < q₂.length := lt_of_le_of_ne hlen heq
        have hlt_x₀ : (q₁.length : ℕ∞) < x₀.length :=
          lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr hlt) hx₀len₂
        rcases G.mem_cylinder_iff.mp hx₀₁ with ⟨hf, hed, _⟩ | ⟨_, e₀, he₀, hg₀⟩
        · have hle' : x₀.length = (q₁.length : ℕ∞) := by
            rw [← x₀.toUltrapath_length hf, ← q₁.edges_length, ← (x₀.toUltrapath hf).edges_length,
              hed]
          exact absurd hlt_x₀ (not_lt_of_ge (le_of_eq hle'))
        · refine Or.inr ⟨q₂, inter_eq_right.mpr fun x hx₂ ↦ ?_⟩
          obtain ⟨h1, h2⟩ := G.prefix_agree_transfer hlt
            ((G.mem_cylinder_length_le hx₂).2.trans hx₀pre₂.symm)
          exact G.mem_cylinder_iff.mpr (Or.inr ⟨h1.trans hx₀pre₁, e₀, he₀, h2.trans hg₀⟩)
    · exact Or.inl (not_nonempty_iff_eq_empty.mp hne)
  rcases le_total p₁.length p₂.length with h | h
  · exact hle p₁ p₂ h
  · rw [inter_comm]; exact hle p₂ p₁ h

/-- The basis `ℬ` generating the cylinder topology on `G.ShiftPoint`. -/
@[expose] def cylinderBasis : Set (Set G.ShiftPoint) :=
  {U | (∃ p : G.Ultrapath, 1 ≤ p.length ∧ U = G.cylinder p) ∨
    (∃ (x : G.ShiftPoint) (hx : x.IsFin) (F : Finset E), U = G.puncturedCylinder x hx F)}

theorem cylinderBasis_def : G.cylinderBasis =
    {U | (∃ p : G.Ultrapath, 1 ≤ p.length ∧ U = G.cylinder p) ∨
      (∃ (x : G.ShiftPoint) (hx : x.IsFin) (F : Finset E), U = G.puncturedCylinder x hx F)} := rfl

theorem cylinder_mem_cylinderBasis {p : G.Ultrapath} (hp : 1 ≤ p.length) :
    G.cylinder p ∈ G.cylinderBasis := Or.inl ⟨p, hp, rfl⟩

theorem puncturedCylinder_mem_cylinderBasis (x : G.ShiftPoint) (hx : x.IsFin) (F : Finset E) :
    G.puncturedCylinder x hx F ∈ G.cylinderBasis := Or.inr ⟨x, hx, F, rfl⟩

/-- When `V` and `E` are countable, the cylinder basis `G.cylinderBasis` is countable. -/
theorem countable_cylinderBasis [Countable V] [Countable E] : G.cylinderBasis.Countable := by
  have := G.countable_ultrapath
  have : Countable {x : G.ShiftPoint // x.IsFin} :=
    Function.Injective.countable (f :=
      fun x : {x : G.ShiftPoint // x.IsFin} ↦ x.val.toUltrapath x.property)
      fun x y h ↦ Subtype.ext (ShiftPoint.toUltrapath_injective x.property y.property h)
  rw [cylinderBasis_def, Set.ofPred_or]
  have h₁ : {U : Set G.ShiftPoint |
      ∃ p : G.Ultrapath, 1 ≤ p.length ∧ U = G.cylinder p}.Countable :=
    (Set.countable_range G.cylinder).mono (by rintro _ ⟨p, _, rfl⟩; exact ⟨p, rfl⟩)
  have h₂ : {U : Set G.ShiftPoint | ∃ (x : G.ShiftPoint) (hx : x.IsFin) (F : Finset E),
      U = G.puncturedCylinder x hx F}.Countable :=
    (Set.countable_range fun q : {x : G.ShiftPoint // x.IsFin} × Finset E ↦
      G.puncturedCylinder q.1.val q.1.property q.2).mono (by
        rintro _ ⟨x, hx, F, rfl⟩; exact ⟨(⟨x, hx⟩, F), rfl⟩)
  exact h₁.union h₂

/-- The *cylinder topology* on `G.ShiftPoint`, generated by `G.cylinderBasis`. -/
instance instTopologicalSpaceShiftPoint : TopologicalSpace G.ShiftPoint :=
  TopologicalSpace.generateFrom G.cylinderBasis

private theorem exists_puncturedCylinder_subset_of_mem_basis {z : G.ShiftPoint} (hz : z.IsFin)
    {U : Set G.ShiftPoint} (hU : U ∈ G.cylinderBasis) (hzU : z ∈ U) :
    ∃ F : Finset E, G.puncturedCylinder z hz F ⊆ U := by
  have hzd := (G.mem_cylinder_length_le (G.self_mem_cylinder_toUltrapath z hz)).2
  rcases hU with ⟨p, _, rfl⟩ | ⟨x, hx, F, rfl⟩
  · refine ⟨∅, fun y hy ↦ ?_⟩; rw [G.puncturedCylinder_empty] at hy
    rcases G.mem_cylinder_iff.mp hzU with ⟨_, hed, hr⟩ | ⟨hpre, e, he, hedge⟩
    · rcases (G.mem_cylinder_toUltrapath_iff hz).mp hy with rfl | ⟨_, e', he', hyedge⟩
      · exact hzU
      · have hlen : (z.toUltrapath hz).length = p.length := by
          rw [← (z.toUltrapath hz).edges_length, ← p.edges_length, hed]
        exact G.mem_cylinder_iff.mpr (Or.inr ⟨by rwa [← hlen, ← hed], e', hr he', by rwa [← hlen]⟩)
    · have hlt : p.length < (z.toUltrapath hz).length := by
        have h' := ShiftPoint.edgeAt?_eq_some_lt_length hedge
        rw [← ShiftPoint.toUltrapath_length z hz] at h'; exact ENat.natCast_lt_natCast.mp h'
      obtain ⟨h1, h2⟩ :=
        G.prefix_agree_transfer hlt ((G.mem_cylinder_length_le hy).2.trans hzd.symm)
      exact G.mem_cylinder_iff.mpr (Or.inr ⟨h1.trans hpre, e, he, h2.trans hedge⟩)
  · rcases (G.mem_puncturedCylinder_iff hx).mp hzU with rfl | ⟨hpre, e, he, hedge⟩
    · exact ⟨F, Subset.rfl⟩
    · refine ⟨∅, fun y hy ↦ ?_⟩; rw [G.puncturedCylinder_empty] at hy
      have hlt : (x.toUltrapath hx).length < (z.toUltrapath hz).length := by
        have h' := ShiftPoint.edgeAt?_eq_some_lt_length hedge
        rw [← ShiftPoint.toUltrapath_length z hz] at h'; exact ENat.natCast_lt_natCast.mp h'
      obtain ⟨h1, h2⟩ :=
        G.prefix_agree_transfer hlt ((G.mem_cylinder_length_le hy).2.trans hzd.symm)
      exact (G.mem_puncturedCylinder_iff hx).mpr (Or.inr ⟨h1.trans hpre, e, he, h2.trans hedge⟩)

private theorem exists_prefixPath_subset_of_mem_basis {γ : G.InfPath}
    {U : Set G.ShiftPoint} (hU : U ∈ G.cylinderBasis) (hγU : ShiftPoint.inf γ ∈ U) :
    ∃ n : ℕ, G.cylinder (G.prefixPath (.inf γ) n (ENat.natCast_lt_top n)) ⊆ U := by
  rcases hU with ⟨p, _, rfl⟩ | ⟨x, hx, F, rfl⟩
  · refine ⟨p.length, fun y hy ↦ ?_⟩
    obtain ⟨h1, h2⟩ := G.prefix_agree_transfer (Nat.lt_succ_self p.length)
      ((G.mem_cylinder_prefixPath_iff (ENat.natCast_lt_top p.length)).mp hy)
    rcases G.mem_cylinder_iff.mp hγU with ⟨hf, _, _⟩ | ⟨hpre, e, he, hedge⟩
    · simp at hf
    · exact G.mem_cylinder_iff.mpr (Or.inr ⟨h1.trans hpre, e, he, h2.trans hedge⟩)
  · refine ⟨(x.toUltrapath hx).length, fun y hy ↦ ?_⟩
    obtain ⟨h1, h2⟩ := G.prefix_agree_transfer (Nat.lt_succ_self (x.toUltrapath hx).length)
      ((G.mem_cylinder_prefixPath_iff (ENat.natCast_lt_top _)).mp hy)
    rcases (G.mem_puncturedCylinder_iff hx).mp hγU with heq | ⟨hpre, e, he, hedge⟩
    · subst heq; simp at hx
    · exact (G.mem_puncturedCylinder_iff hx).mpr (Or.inr ⟨h1.trans hpre, e, he, h2.trans hedge⟩)

/-- `G.cylinderBasis` is a topological basis for the cylinder topology on `G.ShiftPoint`. -/
theorem isTopologicalBasis_cylinderBasis : TopologicalSpace.IsTopologicalBasis G.cylinderBasis := by
  classical
  refine ⟨fun U₁ hU₁ U₂ hU₂ z ⟨hz₁, hz₂⟩ ↦ ?_, eq_univ_iff_forall.mpr fun z ↦ ?_, rfl⟩
  · by_cases hz : z.IsFin
    · obtain ⟨F₁, hF₁⟩ := G.exists_puncturedCylinder_subset_of_mem_basis hz hU₁ hz₁
      obtain ⟨F₂, hF₂⟩ := G.exists_puncturedCylinder_subset_of_mem_basis hz hU₂ hz₂
      exact ⟨G.puncturedCylinder z hz (F₁ ∪ F₂), G.puncturedCylinder_mem_cylinderBasis z hz _,
        G.self_mem_puncturedCylinder z hz _, subset_inter
          ((G.puncturedCylinder_antitone z hz Finset.subset_union_left).trans hF₁)
          ((G.puncturedCylinder_antitone z hz Finset.subset_union_right).trans hF₂)⟩
    · cases z with
      | finZero _ _ => simp at hz | finPos _ _ _ _ _ _ => simp at hz
      | inf γ =>
        obtain ⟨n₁, hn₁⟩ := G.exists_prefixPath_subset_of_mem_basis hU₁ hz₁
        obtain ⟨n₂, hn₂⟩ := G.exists_prefixPath_subset_of_mem_basis hU₂ hz₂
        have hlt : ((max n₁ n₂ : ℕ) : ℕ∞) < (ShiftPoint.inf γ).length := ENat.natCast_lt_top _
        have hsub : ∀ {m}, m ≤ max n₁ n₂ → G.cylinder (G.prefixPath (.inf γ) (max n₁ n₂) hlt) ⊆
            G.cylinder (G.prefixPath (.inf γ) m (ENat.natCast_lt_top m)) := fun {m} hm y hy ↦ by
          rw [G.mem_cylinder_prefixPath_iff hlt] at hy
          rw [G.mem_cylinder_prefixPath_iff (ENat.natCast_lt_top m)]
          rw [← ShiftPoint.prefixList_take y (Nat.add_le_add_right hm 1), hy,
            ShiftPoint.prefixList_take _ (Nat.add_le_add_right hm 1)]
        exact ⟨G.cylinder (G.prefixPath (.inf γ) (max n₁ n₂) hlt),
          G.cylinder_mem_cylinderBasis (by rw [G.prefixPath_length hlt]; exact Nat.succ_pos _),
          (G.mem_cylinder_prefixPath_iff hlt).mpr rfl, subset_inter
            ((hsub (le_max_left n₁ n₂)).trans hn₁) ((hsub (le_max_right n₁ n₂)).trans hn₂)⟩
  · by_cases hz : z.IsFin
    · exact mem_sUnion.mpr ⟨G.puncturedCylinder z hz ∅,
        G.puncturedCylinder_mem_cylinderBasis z hz ∅, G.self_mem_puncturedCylinder z hz ∅⟩
    · cases z with
      | finZero _ _ => simp at hz | finPos _ _ _ _ _ _ => simp at hz
      | inf γ => exact mem_sUnion.mpr ⟨G.cylinder (Ultrapath.ofEdge G (γ.val 0)),
          G.cylinder_mem_cylinderBasis (by simp), G.mem_cylinder_ofEdge_iff.mpr rfl⟩

/-- Every punctured cylinder `D_{x, F}` is open in the cylinder topology. -/
theorem isOpen_puncturedCylinder (x : G.ShiftPoint) (hx : x.IsFin) (F : Finset E) :
    IsOpen (G.puncturedCylinder x hx F) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (G.puncturedCylinder_mem_cylinderBasis x hx F)

/-- Every cylinder `D_p` (of length `0` or positive length) is open in the cylinder topology. -/
theorem isOpen_cylinder (p : G.Ultrapath) : IsOpen (G.cylinder p) := by
  cases p with
  | pos β hne _ _ _ _ =>
    exact TopologicalSpace.isOpen_generateFrom_of_mem
      (G.cylinder_mem_cylinderBasis (Nat.succ_le_of_lt (List.length_pos_of_ne_nil hne)))
  | zero B hB =>
    have hEq : G.cylinder (.zero B hB) = (⋃ e ∈ G.emitted B, G.cylinder (Ultrapath.ofEdge G e)) ∪
        (⋃ (M : Set V) (hM : G.IsMinInfEmitter M) (_ : M ⊆ B),
          G.puncturedCylinder (.finZero M hM) (by simp) ∅) := by
      ext x; simp only [mem_union, mem_iUnion, exists_prop, G.mem_cylinder_ofEdge_iff,
        G.puncturedCylinder_empty, mem_emitted]
      cases x with
      | inf γ =>
        simp only [mem_cylinder_zero_inf, ShiftPoint.edgeAt?_inf, Option.some.injEq,
          ShiftPoint.toUltrapath_finZero]
        exact ⟨fun h ↦ Or.inl ⟨γ.val 0, h, rfl⟩,
          fun h ↦ h.elim (fun ⟨_, he, hEq⟩ ↦ hEq ▸ he) fun ⟨_, _, hMB, hγM⟩ ↦ hMB hγM⟩
      | finZero A hA =>
        simp only [mem_cylinder_zero_finZero, ShiftPoint.edgeAt?_finZero, reduceCtorEq, and_false,
          exists_false, false_or, ShiftPoint.toUltrapath_finZero]
        exact ⟨fun hAB ↦ ⟨A, hA, hAB, Subset.rfl⟩, fun ⟨_, _, hMB, hAM⟩ ↦ hAM.trans hMB⟩
      | finPos α hne _ _ _ _ =>
        have hpos : 0 < α.length := List.length_pos_of_ne_nil hne
        simp only [mem_cylinder_zero_finPos, ShiftPoint.edgeAt?_finPos,
          List.getElem?_eq_getElem hpos, Option.some.injEq, ShiftPoint.toUltrapath_finZero,
          pathSource_def, List.head_eq_getElem_zero]
        exact ⟨fun h ↦ Or.inl ⟨α[0], h, rfl⟩,
          fun h ↦ h.elim (fun ⟨_, he, hEq⟩ ↦ hEq ▸ he) fun ⟨_, _, hMB, hαM⟩ ↦ hMB hαM⟩
    rw [hEq]
    exact (isOpen_biUnion fun _ _ ↦ TopologicalSpace.isOpen_generateFrom_of_mem
      (G.cylinder_mem_cylinderBasis (by simp))).union
      (isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
        G.isOpen_puncturedCylinder _ _ _)

/-- Every cylinder `D_p` is closed in the cylinder topology. -/
theorem isClosed_cylinder (p : G.Ultrapath) : IsClosed (G.cylinder p) := by
  classical
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  rcases lt_trichotomy y.length (p.length : ℕ∞) with hlt | heq | hgt
  · have hfin : y.IsFin := lt_of_lt_of_le hlt (le_of_lt (ENat.natCast_lt_top p.length))
    have hk : (y.toUltrapath hfin).length < p.length := by
      rw [← ShiftPoint.toUltrapath_length y hfin] at hlt; exact ENat.natCast_lt_natCast.mp hlt
    have hk' : (y.toUltrapath hfin).length < p.edges.length := by rwa [Ultrapath.edges_length]
    let e := p.edges[(y.toUltrapath hfin).length]'hk'
    refine ⟨G.puncturedCylinder y hfin {e}, fun z hz hzp ↦ ?_,
      G.isOpen_puncturedCylinder y hfin {e}, G.self_mem_puncturedCylinder y hfin {e}⟩
    rcases (G.mem_puncturedCylinder_iff hfin).mp hz with rfl | ⟨_, e', ⟨_, hne⟩, hedge⟩
    · exact hy hzp
    · have hz_e : z.edgeAt? (y.toUltrapath hfin).length = some e := by
        rw [← ShiftPoint.prefixList_getElem? z hk, (G.mem_cylinder_length_le hzp).2,
          List.getElem?_eq_getElem hk']
      exact hne (Finset.mem_coe.mpr (Finset.mem_singleton.mpr
        (Option.some.inj (hedge.symm.trans hz_e))))
  · have hfin : y.IsFin := by rw [ShiftPoint.isFin_def, heq]; exact ENat.natCast_lt_top _
    have hlen : (y.toUltrapath hfin).length = p.length := by
      rw [← ShiftPoint.toUltrapath_length y hfin] at heq; exact ENat.natCast_inj.mp heq
    by_cases hed : (y.toUltrapath hfin).edges = p.edges
    · have hnsub : ¬ (y.toUltrapath hfin).range ⊆ p.range :=
        fun hsub ↦ hy (G.mem_cylinder_iff.mpr (Or.inl ⟨hfin, hed, hsub⟩))
      have hfinE := (y.toUltrapath_range_isMinInfEmitter hfin).inter_emitted_finite_of_not_subset
        p.range_memSetAlg hnsub
      refine ⟨G.puncturedCylinder y hfin hfinE.toFinset, fun z hz hzp ↦ ?_,
        G.isOpen_puncturedCylinder y hfin _, G.self_mem_puncturedCylinder y hfin _⟩
      rcases (G.mem_puncturedCylinder_iff hfin).mp hz with rfl | ⟨_, e, ⟨heM, hnotF⟩, hedge⟩
      · exact hy hzp
      · rw [hlen] at hedge
        rcases G.mem_cylinder_iff.mp hzp with ⟨hzfin, hzed, _⟩ | ⟨_, e', he', hedge'⟩
        · have hlt' := ShiftPoint.edgeAt?_eq_some_lt_length hedge
          rw [← p.edges_length, ← hzed, Ultrapath.edges_length,
            ShiftPoint.toUltrapath_length z hzfin] at hlt'; exact lt_irrefl _ hlt'
        · exact hnotF (Finset.mem_coe.mpr (hfinE.mem_toFinset.mpr
            ⟨heM, Option.some.inj (hedge.symm.trans hedge') ▸ he'⟩))
    · refine ⟨G.puncturedCylinder y hfin ∅, fun z hz hzp ↦ ?_,
        G.isOpen_puncturedCylinder y hfin ∅, G.self_mem_puncturedCylinder y hfin ∅⟩
      rw [G.puncturedCylinder_empty] at hz; have hz₁ := (G.mem_cylinder_length_le hz).2
      rw [hlen, (G.mem_cylinder_length_le hzp).2] at hz₁; exact hed hz₁.symm
  · refine ⟨G.cylinder (G.prefixPath y p.length hgt), fun z hz hzp ↦ ?_,
      G.isOpen_cylinder _, (G.mem_cylinder_prefixPath_iff hgt).mpr rfl⟩
    obtain ⟨h1, h2⟩ := G.prefix_agree_transfer (Nat.lt_succ_self p.length)
      ((G.mem_cylinder_prefixPath_iff hgt).mp hz)
    obtain ⟨e, hedge⟩ := ShiftPoint.exists_edgeAt?_of_lt_length hgt
    have hz_e : z.edgeAt? p.length = some e := h2.trans hedge
    rcases G.mem_cylinder_iff.mp hzp with ⟨hzfin, hzed, _⟩ | ⟨hzp_pre, e', he', hz_e'⟩
    · have hlt' := ShiftPoint.edgeAt?_eq_some_lt_length hz_e
      rw [← p.edges_length, ← hzed, Ultrapath.edges_length,
        ShiftPoint.toUltrapath_length z hzfin] at hlt'; exact lt_irrefl _ hlt'
    · exact hy (G.mem_cylinder_iff.mpr
        (Or.inr ⟨h1.symm.trans hzp_pre, e, Option.some.inj (hz_e'.symm.trans hz_e) ▸ he', hedge⟩))

theorem isClopen_cylinder (p : G.Ultrapath) : IsClopen (G.cylinder p) :=
  ⟨G.isClosed_cylinder p, G.isOpen_cylinder p⟩

theorem isClosed_puncturedCylinder (x : G.ShiftPoint) (hx : x.IsFin) (F : Finset E) :
    IsClosed (G.puncturedCylinder x hx F) := by
  rw [G.puncturedCylinder_eq_sdiff x hx F]
  exact (G.isClosed_cylinder _).sdiff
    (isOpen_biUnion fun _ _ ↦ isOpen_iUnion fun _ ↦ G.isOpen_cylinder _)

/-- Punctured cylinders form a neighborhood basis at any finite boundary path `x ∈ X_fin`. -/
theorem hasBasis_nhds_of_isFin (x : G.ShiftPoint) (hx : x.IsFin) :
    (𝓝 x).HasBasis (fun _ : Finset E ↦ True) (fun F ↦ G.puncturedCylinder x hx F) :=
  (G.isTopologicalBasis_cylinderBasis.nhds_hasBasis (a := x)).to_hasBasis
    (fun _ ⟨hU, hxU⟩ ↦ let ⟨F, hF⟩ := G.exists_puncturedCylinder_subset_of_mem_basis hx hU hxU
      ⟨F, trivial, hF⟩)
    fun F _ ↦ ⟨G.puncturedCylinder x hx F,
      ⟨G.puncturedCylinder_mem_cylinderBasis x hx F, G.self_mem_puncturedCylinder x hx F⟩,
      Subset.rfl⟩

/-- Prefix cylinders form a neighborhood basis at any infinite path `inf γ`. -/
theorem hasBasis_nhds_inf (γ : G.InfPath) :
    (𝓝 (ShiftPoint.inf γ)).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ G.cylinder (G.prefixPath (.inf γ) n (ENat.natCast_lt_top n))) :=
  (G.isTopologicalBasis_cylinderBasis.nhds_hasBasis (a := ShiftPoint.inf γ)).to_hasBasis
    (fun _ ⟨hU, hγU⟩ ↦ let ⟨n, hn⟩ := G.exists_prefixPath_subset_of_mem_basis hU hγU
      ⟨n, trivial, hn⟩)
    fun n _ ↦ have hlt : (n : ℕ∞) < (ShiftPoint.inf γ).length := ENat.natCast_lt_top n
      ⟨G.cylinder (G.prefixPath (.inf γ) n hlt),
        ⟨G.cylinder_mem_cylinderBasis (by rw [G.prefixPath_length hlt]; exact Nat.succ_pos _),
          (G.mem_cylinder_prefixPath_iff hlt).mpr rfl⟩, Subset.rfl⟩

/-- The cylinder topology on `G.ShiftPoint` is Hausdorff. -/
instance instT2SpaceShiftPoint : T2Space G.ShiftPoint := ⟨fun x y hne ↦ by
  have hnot : ¬ ∀ p : G.Ultrapath, x ∈ G.cylinder p ↔ y ∈ G.cylinder p :=
    fun h ↦ hne (G.cylinder_separates_points h)
  push Not at hnot
  obtain ⟨p, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ := hnot
  · exact ⟨G.cylinder p, (G.cylinder p)ᶜ, G.isOpen_cylinder p,
      (G.isClosed_cylinder p).isOpen_compl, hx, hy, disjoint_compl_right⟩
  · exact ⟨(G.cylinder p)ᶜ, G.cylinder p, (G.isClosed_cylinder p).isOpen_compl,
      G.isOpen_cylinder p, hx, hy, disjoint_compl_left⟩⟩

end ShiftSpace
end Ultragraph
end PaperLib.Dynamics
