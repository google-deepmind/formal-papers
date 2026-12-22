module

public import PaperLib.Combinatorics.SymmetricFunction.Bases
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Chromatic Symmetric Functions of Simple Graphs and Stanley's Power-Sum Expansion

This module defines Stanley's chromatic symmetric function $X_G \in \Lambda_R$ for finite simple
graphs $G = (V, E(G))$ and proves its power-sum expansion:

1. **Connected-component partitions (`SimpleGraph.componentPartition`)**:
   Associating to every finite simple graph $G$ the integer partition $\lambda(G) \vdash |V|$ of its
   connected-component cardinalities, with $\lambda(G) = (|V|)$ iff $G$ is connected ($V$ nonempty).
2. **Chromatic symmetric functions (`SimpleGraph.chromaticMvPoly`,
   `SimpleGraph.stableChromaticSymm`, `SimpleGraph.chromaticSymm`)**:
   For any finite simple graph $G$ and commutative semiring $R$, defining $X_G \in \Lambda_R$ via
   compatible proper-coloring monomial generating polynomials, proving symmetry, homogeneity of
   degree $|V|$, isomorphism invariance, and the chromatic-polynomial principal specialization
   $X_G(1^n, 0, \dots) = |\{\kappa : V \to \mathrm{Fin}\, n \text{ proper}\}|$.
3. **Stanley's power-sum expansion (`SimpleGraph.chromaticSymm_eq_sum_psumPart`,
   `SimpleGraph.stableChromaticSymm_eq_sum_stablePsumPart`)**:
   Over any commutative ring $R$, proving
   $$X_G = \sum_{S \subseteq E(G)} (-1)^{|S|} p_{\lambda(S)}$$
   by inclusion-exclusion on monochromatic edge sets.

## Main declarations

- `SimpleGraph.componentPartition`, `SimpleGraph.componentPartition_parts`,
  `SimpleGraph.componentPartition_eq_indiscrete_iff`, `SimpleGraph.Iso.componentPartition_eq`
- `SimpleGraph.chromaticMvPoly`, `SimpleGraph.stableChromaticSymm`, `SimpleGraph.chromaticSymm`,
  `SimpleGraph.eval_one_specialization_chromaticSymm`, `SimpleGraph.Iso.chromaticSymm_eq`
- `SimpleGraph.chromaticSymm_eq_sum_psumPart`,
  `SimpleGraph.stableChromaticSymm_eq_sum_stablePsumPart`

## References

* John M. Campbell, *A lift of chromatic symmetric functions to $\textsf{NSym}$*,
  arXiv:2410.04669 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open DirectSum Finset MvPolynomial TauCeti

/-! ### Component Partitions and Chromatic Symmetric Functions -/

section ChromaticDef

/-- The partition $\lambda(G) \vdash |V|$ given by the cardinalities of the connected components
of a finite simple graph $G$. -/
noncomputable def componentPartition {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (Fintype.card V).Partition where
  parts := by
    classical
    exact (Finset.univ : Finset G.ConnectedComponent).val.map fun c ↦ c.supp.ncard
  parts_pos {k} hk := by
    classical
    rw [Multiset.mem_map] at hk
    obtain ⟨c, -, rfl⟩ := hk
    exact (Set.ncard_pos (Set.toFinite c.supp)).mpr c.nonempty_supp
  parts_sum := by
    classical
    rw [← Finset.sum_eq_multiset_sum]
    have huniv : (Finset.univ : Finset V) =
        (Finset.univ : Finset G.ConnectedComponent).biUnion fun c ↦ c.supp.toFinset := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, Set.mem_toFinset,
        ConnectedComponent.mem_supp_iff, true_iff]
      exact ⟨G.connectedComponentMk v, rfl⟩
    have hdisj : Set.PairwiseDisjoint
        ((Finset.univ : Finset G.ConnectedComponent) : Set G.ConnectedComponent)
        (fun c ↦ c.supp.toFinset) := by
      intro c₁ _ c₂ _ hne
      exact Set.disjoint_toFinset.mpr (G.pairwise_disjoint_supp_connectedComponent hne)
    calc
      ∑ c : G.ConnectedComponent, c.supp.ncard
          = ∑ c : G.ConnectedComponent, c.supp.toFinset.card :=
        Finset.sum_congr rfl fun c _ ↦ by rw [Set.ncard_eq_toFinset_card']
      _ = ((Finset.univ : Finset G.ConnectedComponent).biUnion
            fun c ↦ c.supp.toFinset).card := (Finset.card_biUnion hdisj).symm
      _ = Fintype.card V := by rw [← huniv, Finset.card_univ]

/-- Expansion of `(componentPartition G).parts` for any `[Fintype G.ConnectedComponent]` instance.
-/
theorem componentPartition_parts {V : Type*} [Fintype V] (G : SimpleGraph V)
    [instF : Fintype G.ConnectedComponent] :
    (componentPartition G).parts =
      (@Finset.univ G.ConnectedComponent instF).val.map fun c ↦ c.supp.ncard := by
  dsimp only [componentPartition]
  congr 2
  ext x
  simp

/-- A nonempty finite simple graph $G$ is connected if and only if its component partition is
the indiscrete partition $(|V|)$. -/
theorem componentPartition_eq_indiscrete_iff {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    componentPartition G = Nat.Partition.indiscrete (Fintype.card V) ↔ G.Connected := by
  classical
  constructor
  · intro h
    have hp := congrArg Nat.Partition.parts h
    rw [Nat.Partition.indiscrete_parts Fintype.card_ne_zero, componentPartition_parts] at hp
    have hc := congrArg Multiset.card hp
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Multiset.card_singleton] at hc
    have hsub : Subsingleton G.ConnectedComponent := Fintype.card_le_one_iff_subsingleton.mp hc.le
    exact ⟨fun _ _ ↦ ConnectedComponent.exact (Subsingleton.elim _ _)⟩
  · intro hconn
    apply Nat.Partition.ext
    rw [Nat.Partition.indiscrete_parts Fintype.card_ne_zero, componentPartition_parts]
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have huniv : (Finset.univ : Finset G.ConnectedComponent) = {G.connectedComponentMk v₀} := by
      ext c
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      induction c using ConnectedComponent.ind with
      | h v => exact ConnectedComponent.sound (hconn.preconnected v v₀)
    have hsupp : (G.connectedComponentMk v₀).supp = Set.univ := by
      ext v
      simpa using hconn.preconnected v v₀
    rw [huniv, Finset.singleton_val, ← Multiset.cons_zero, Multiset.map_cons,
      Multiset.map_zero, hsupp, Set.ncard_univ, Nat.card_eq_fintype_card, Multiset.cons_zero]

private lemma componentPartition_parts_congr_equiv {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (componentPartition G).parts = (componentPartition H).parts := by
  classical
  let φ : G.ConnectedComponent ≃ H.ConnectedComponent :=
    { toFun := ConnectedComponent.map e.toHom
      invFun := ConnectedComponent.map e.symm.toHom
      left_inv := fun c ↦ by
        induction c using ConnectedComponent.ind with
        | h v => simp
      right_inv := fun c ↦ by
        induction c using ConnectedComponent.ind with
        | h w => simp }
  have hmap_reach : ∀ {u v : V}, G.Reachable u v → H.Reachable (e u) (e v) := by
    intro u v ⟨w⟩
    exact ⟨w.map e.toHom⟩
  have hmap_reach_symm : ∀ {u v : W}, H.Reachable u v → G.Reachable (e.symm u) (e.symm v) := by
    intro u v ⟨w⟩
    exact ⟨w.map e.symm.toHom⟩
  have hncard : ∀ c : G.ConnectedComponent, (φ c).supp.ncard = c.supp.ncard := fun c ↦ by
    have himg : e '' c.supp = (φ c).supp := by
      ext w
      induction c using ConnectedComponent.ind with
      | h v =>
        simp only [Set.mem_image, ConnectedComponent.mem_supp_iff, φ]
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact ConnectedComponent.sound (hmap_reach (ConnectedComponent.exact hu))
        · intro hw
          refine ⟨e.symm w, ConnectedComponent.sound ?_, e.apply_symm_apply w⟩
          simpa using hmap_reach_symm (ConnectedComponent.exact hw)
    rw [← himg, Set.ncard_image_of_injective _ e.injective]
  rw [componentPartition_parts, componentPartition_parts]
  have hfin : (Finset.univ : Finset H.ConnectedComponent).val =
      (Finset.univ : Finset G.ConnectedComponent).val.map φ := by
    rw [← Finset.map_univ_equiv φ, Finset.map_val]
    rfl
  rw [hfin, Multiset.map_map]
  exact Multiset.map_congr rfl fun c _ ↦ (hncard c).symm

/-- Graph isomorphisms preserve `componentPartition`. -/
theorem Iso.componentPartition_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    componentPartition G =
      cast (congrArg Nat.Partition (Fintype.card_congr e.toEquiv).symm)
        (componentPartition H) := by
  have hparts : (componentPartition G).parts = (componentPartition H).parts :=
    componentPartition_parts_congr_equiv e
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have haux : ∀ (m n : ℕ) (h : m = n) (μ : m.Partition) (ν : n.Partition),
      μ.parts = ν.parts → μ = cast (congrArg Nat.Partition h.symm) ν := by
    intro m n h μ ν hp
    subst h
    exact Nat.Partition.ext hp
  exact haux (Fintype.card V) (Fintype.card W) hcard (componentPartition G)
    (componentPartition H) hparts

/-- The chromatic symmetric polynomial of a finite simple graph $G$ in variables $\sigma$,
$$X_G(x_\sigma) = \sum_{\kappa : G \to \sigma \text{ proper}} \prod_{v \in V(G)} x_{\kappa(v)}.$$ -/
noncomputable def chromaticMvPoly {V : Type*} [Fintype V] (R : Type*) [CommSemiring R]
    (σ : Type*) [Fintype σ] (G : SimpleGraph V) : MvPolynomial σ R :=
  ∑ c : G.Coloring σ, ∏ v : V, MvPolynomial.X (c v)

/-- Definitional expansion of `SimpleGraph.chromaticMvPoly`. -/
theorem chromaticMvPoly_def {V : Type*} [Fintype V] (R : Type*) [CommSemiring R]
    (σ : Type*) [Fintype σ] (G : SimpleGraph V) :
    chromaticMvPoly R σ G = ∑ c : G.Coloring σ, ∏ v : V, MvPolynomial.X (c v) := (rfl)

/-- `chromaticMvPoly R σ G` is symmetric in the color variables `σ`. -/
theorem chromaticMvPoly_isSymmetric {V : Type*} [Fintype V] (R : Type*) [CommSemiring R]
    (σ : Type*) [Fintype σ] (G : SimpleGraph V) :
    (chromaticMvPoly R σ G).IsSymmetric := by
  intro e
  rw [chromaticMvPoly_def, map_sum]
  refine (Fintype.sum_equiv (G.recolorOfEquiv e.symm) _ _ fun c ↦ ?_).symm
  rw [map_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [rename_X]
  simp

/-- `chromaticMvPoly R σ G` is homogeneous of degree `Fintype.card V`. -/
theorem isHomogeneous_chromaticMvPoly {V : Type*} [Fintype V] (R : Type*) [CommSemiring R]
    (σ : Type*) [Fintype σ] (G : SimpleGraph V) :
    (chromaticMvPoly R σ G).IsHomogeneous (Fintype.card V) := by
  rw [chromaticMvPoly_def]
  refine IsHomogeneous.sum _ _ _ fun c _ ↦ ?_
  have hdeg : (∑ _v ∈ (Finset.univ : Finset V), (1 : ℕ)) = Fintype.card V := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  rw [← hdeg]
  exact IsHomogeneous.prod (Finset.univ : Finset V) (fun v ↦ (X (c v) : MvPolynomial σ R))
    (fun _ ↦ (1 : ℕ)) (fun v _ ↦ isHomogeneous_X R (c v))

/-- Specializing the last color variable to $0$ turns $X_G(x_0, \dots, x_d)$ into
$X_G(x_0, \dots, x_{d-1})$. -/
theorem aeval_snoc_zero_chromaticMvPoly {V : Type*} [Fintype V] (R : Type*) [CommSemiring R]
    (d : ℕ) (G : SimpleGraph V) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0)
        (chromaticMvPoly R (Fin (d + 1)) G) =
      chromaticMvPoly R (Fin d) G := by
  classical
  rw [chromaticMvPoly_def, chromaticMvPoly_def, map_sum]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (G.Coloring (Fin (d + 1))))
    (fun c ↦ ∀ v : V, c v ≠ Fin.last d)
    (fun c ↦ (aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) :
        MvPolynomial (Fin (d + 1)) R →ₐ[R] MvPolynomial (Fin d) R)
      (∏ v : V, (MvPolynomial.X (c v) : MvPolynomial (Fin (d + 1)) R)))
  rw [← hsplit]
  have hzero : (∑ c ∈ Finset.univ.filter (fun c : G.Coloring (Fin (d + 1)) ↦
      ¬ ∀ v : V, c v ≠ Fin.last d),
      (aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) :
          MvPolynomial (Fin (d + 1)) R →ₐ[R] MvPolynomial (Fin d) R)
        (∏ v : V, (MvPolynomial.X (c v) : MvPolynomial (Fin (d + 1)) R))) = 0 := by
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    have hnot := (Finset.mem_filter.mp hc).2
    push Not at hnot
    obtain ⟨v, hv⟩ := hnot
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
  rw [hzero, add_zero]
  let emb : Fin d ↪ Fin (d + 1) := ⟨Fin.castSucc, Fin.castSucc_injective d⟩
  refine (Finset.sum_bij (s := (Finset.univ : Finset (G.Coloring (Fin d))))
    (t := Finset.univ.filter (fun c : G.Coloring (Fin (d + 1)) ↦ ∀ v : V, c v ≠ Fin.last d))
    (fun c _ ↦ G.recolorOfEmbedding emb c)
    (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v ↦
      Fin.castSucc_ne_last (c v)⟩)
    (fun _ _ _ _ h ↦ (G.recolorOfEmbedding emb).injective h)
    (fun c hc ↦ by
      have hne : ∀ v : V, c v ≠ Fin.last d := (Finset.mem_filter.mp hc).2
      let c' : G.Coloring (Fin d) :=
        Coloring.mk (fun v ↦ Fin.castPred (c v) (hne v)) fun {v w} hadj hEq ↦
          c.valid hadj (by
            have h1 := congrArg Fin.castSucc hEq
            rwa [Fin.castSucc_castPred (c v) (hne v),
              Fin.castSucc_castPred (c w) (hne w)] at h1)
      refine ⟨c', Finset.mem_univ _, ?_⟩
      ext v
      exact congrArg Fin.val (Fin.castSucc_castPred (c v) (hne v)))
    fun c _ ↦ ?_).symm
  rw [map_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  simp [emb]

/-- The chromatic symmetric function $X_G$ as a compatible family in $\Lambda_R^{|V|}$. -/
noncomputable def stableChromaticSymm {V : Type*} [Fintype V] (R : Type*)
    [CommSemiring R] (G : SimpleGraph V) :
    stableSymmetricSubmodule R (Fintype.card V) :=
  ⟨fun d ↦ ⟨chromaticMvPoly R (Fin d) G,
      mem_symmetricHomogeneousSubmodule.mpr
        ⟨chromaticMvPoly_isSymmetric R (Fin d) G, isHomogeneous_chromaticMvPoly R (Fin d) G⟩⟩,
    mem_stableSymmetricSubmodule.mpr fun d ↦ aeval_snoc_zero_chromaticMvPoly R d G⟩

@[simp, grind =] theorem coe_stableSymmetricProj_stableChromaticSymm {V : Type*} [Fintype V]
    (R : Type*) [CommSemiring R] (d : ℕ) (G : SimpleGraph V) :
    (stableSymmetricProj R (Fintype.card V) d (stableChromaticSymm R G) :
        MvPolynomial (Fin d) R) =
      chromaticMvPoly R (Fin d) G := by
  rw [stableChromaticSymm, stableSymmetricProj_mk]

/-- Stanley's **chromatic symmetric function** $X_G \in \Lambda_R$ of a finite simple graph $G$. -/
noncomputable def chromaticSymm {V : Type*} [Fintype V] (R : Type*) [CommSemiring R]
    (G : SimpleGraph V) : SymmetricFunction R :=
  DirectSum.of _ (Fintype.card V) (stableChromaticSymm R G)

/-- Definitional expansion of `SimpleGraph.chromaticSymm`. -/
theorem chromaticSymm_def {V : Type*} [Fintype V] (R : Type*) [CommSemiring R]
    (G : SimpleGraph V) :
    chromaticSymm R G = DirectSum.of _ (Fintype.card V) (stableChromaticSymm R G) := (rfl)

@[simp, grind =] theorem specialization_chromaticSymm {V : Type*} [Fintype V] (R : Type*)
    [CommSemiring R] (d : ℕ) (G : SimpleGraph V) :
    SymmetricFunction.specialization R d (chromaticSymm R G) = chromaticMvPoly R (Fin d) G := by
  rw [chromaticSymm_def, SymmetricFunction.specialization_of,
    coe_stableSymmetricProj_stableChromaticSymm]

/-- Evaluating $X_G(1^n, 0, \dots)$ gives the number of proper $n$-colorings $\chi_G(n)$ of $G$. -/
theorem eval_one_specialization_chromaticSymm {V : Type*} [Fintype V] (R : Type*) [CommSemiring R]
    (n : ℕ) (G : SimpleGraph V) :
    MvPolynomial.eval (fun _ : Fin n ↦ (1 : R))
        (SymmetricFunction.specialization R n (chromaticSymm R G)) =
      (Fintype.card (G.Coloring (Fin n)) : R) := by
  rw [specialization_chromaticSymm, chromaticMvPoly_def, map_sum]
  simp [Finset.prod_const_one]

/-- Isomorphic finite simple graphs have equal chromatic symmetric functions. -/
theorem Iso.chromaticSymm_eq {V W : Type*} [Fintype V] [Fintype W] (R : Type*) [CommSemiring R]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    chromaticSymm R G = chromaticSymm R H := by
  refine SymmetricFunction.ext_specialization fun d ↦ ?_
  rw [specialization_chromaticSymm, specialization_chromaticSymm, chromaticMvPoly_def,
    chromaticMvPoly_def]
  let φ : G.Coloring (Fin d) ≃ H.Coloring (Fin d) :=
    { toFun := fun c ↦ c.comp e.symm.toHom
      invFun := fun c ↦ c.comp e.toHom
      left_inv := fun c ↦ by ext v; simp
      right_inv := fun c ↦ by ext w; simp }
  refine Fintype.sum_equiv φ _ _ fun c ↦ ?_
  exact (Fintype.prod_equiv e.symm.toEquiv
    (fun w ↦ (MvPolynomial.X ((φ c) w) : MvPolynomial (Fin d) R))
    (fun v ↦ (MvPolynomial.X (c v) : MvPolynomial (Fin d) R)) fun w ↦ by simp [φ]).symm

end ChromaticDef

/-! ### Stanley's Power-Sum Expansion of Chromatic Symmetric Functions -/

section StanleyExpansion

private def monoEdges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (c : V → Fin d) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∀ u v, e = s(u, v) → c u = c v

private lemma mem_monoEdges_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (c : V → Fin d) (e : Sym2 V) :
    e ∈ monoEdges G c ↔ e ∈ G.edgeFinset ∧ ∀ u v, e = s(u, v) → c u = c v := by
  simp [monoEdges]

private lemma monoEdges_eq_empty_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (c : V → Fin d) :
    monoEdges G c = ∅ ↔ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
  constructor
  · intro h u v hadj heq
    have hmem : s(u, v) ∈ monoEdges G c :=
      (mem_monoEdges_iff G c s(u, v)).mpr ⟨G.mem_edgeFinset.mpr hadj, fun x y hxy ↦ by
        rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact heq
        · exact heq.symm⟩
    rw [h] at hmem
    exact Finset.notMem_empty _ hmem
  · intro h
    ext e
    simp only [mem_monoEdges_iff, Finset.notMem_empty, iff_false, not_and]
    intro he hconst
    rw [G.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      exact h he (hconst u v rfl)

private lemma psumPart_componentPartition_fromEdgeSet {V : Type*} [Fintype V] [DecidableEq V]
    (R : Type*) [CommRing R] (d : ℕ) (S : Finset (Sym2 V)) :
    MvPolynomial.psumPart (Fin d) R
        (componentPartition (SimpleGraph.fromEdgeSet (S : Set (Sym2 V)))) =
      ∑ c : V → Fin d,
        if ∀ e ∈ S, ∀ u v : V, e = s(u, v) → c u = c v then
          ∏ v : V, (MvPolynomial.X (c v) : MvPolynomial (Fin d) R)
        else 0 := by
  classical
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
  have hcomp_prod : MvPolynomial.psumPart (Fin d) R (componentPartition H) =
      ∏ C : H.ConnectedComponent, ∑ k : Fin d,
        (MvPolynomial.X k : MvPolynomial (Fin d) R) ^ C.supp.ncard := by
    rw [MvPolynomial.psumPart, componentPartition_parts, Multiset.map_map,
      ← Finset.prod_eq_multiset_prod]
    simp only [Function.comp_apply, MvPolynomial.psum]
  rw [hcomp_prod, Finset.prod_univ_sum]
  let P : (V → Fin d) → Prop := fun c ↦ ∀ e ∈ S, ∀ u v : V, e = s(u, v) → c u = c v
  have hP_iff : ∀ c : V → Fin d,
      P c ↔ ∀ u v : V, H.Reachable u v → c u = c v := fun c ↦ by
    constructor
    · intro hc u v huv
      obtain ⟨w⟩ := huv
      induction w with
      | nil => rfl
      | @cons x y z hxy _ ih =>
        have hS : s(x, y) ∈ S := by
          have h1 : s(x, y) ∈ (S : Set (Sym2 V)) ∧ x ≠ y := by
            simpa [H, SimpleGraph.fromEdgeSet_adj] using hxy
          exact Finset.mem_coe.mp h1.1
        exact (hc s(x, y) hS x y rfl).trans ih
    · intro hreach e heS u v heuv
      subst heuv
      by_cases huv : u = v
      · subst huv; rfl
      · exact hreach u v
          (Adj.reachable (by simpa [H, SimpleGraph.fromEdgeSet_adj] using ⟨heS, huv⟩))
  let toFun : (H.ConnectedComponent → Fin d) → {c : V → Fin d // P c} := fun f ↦
    ⟨fun v ↦ f (H.connectedComponentMk v), (hP_iff _).mpr fun u v huv ↦ by
      rw [ConnectedComponent.eq.mpr huv]⟩
  let invFun : {c : V → Fin d // P c} → (H.ConnectedComponent → Fin d) := fun c C ↦
    C.lift c.val fun u v huv _ ↦ (hP_iff c.val).mp c.property u v ⟨huv⟩
  let equiv : (H.ConnectedComponent → Fin d) ≃ {c : V → Fin d // P c} :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun f ↦ funext fun C ↦ by
        induction C using ConnectedComponent.ind with
        | h v => rfl
      right_inv := fun c ↦ Subtype.ext (funext fun v ↦ rfl) }
  have hprod_bij : (∑ x : H.ConnectedComponent → Fin d,
        ∏ C : H.ConnectedComponent,
          (MvPolynomial.X (x C) : MvPolynomial (Fin d) R) ^ C.supp.ncard) =
      ∑ c ∈ Finset.univ.filter P,
        ∏ v : V, (MvPolynomial.X (c v) : MvPolynomial (Fin d) R) := by
    have hsub : (∑ c ∈ Finset.univ.filter P,
          ∏ v : V, (MvPolynomial.X (c v) : MvPolynomial (Fin d) R)) =
        ∑ c : {c : V → Fin d // P c},
          ∏ v : V, (MvPolynomial.X (c.val v) : MvPolynomial (Fin d) R) :=
      Finset.sum_subtype (Finset.univ.filter P) (p := P) (fun c ↦ by simp)
        (fun c ↦ ∏ v : V, (MvPolynomial.X (c v) : MvPolynomial (Fin d) R))
    rw [hsub]
    refine Fintype.sum_equiv equiv _ _ fun f ↦ ?_
    have hcard : ∀ C : H.ConnectedComponent,
        C.supp.ncard = (Finset.univ.filter fun v : V ↦ H.connectedComponentMk v = C).card :=
      fun C ↦ by
        rw [Set.ncard_eq_toFinset_card']
        congr 1
        ext v
        simp [ConnectedComponent.mem_supp_iff]
    simp_rw [hcard, ← Finset.prod_const]
    have hfib := Finset.prod_fiberwise Finset.univ (fun v ↦ H.connectedComponentMk v)
      fun v ↦ (MvPolynomial.X (f (H.connectedComponentMk v)) : MvPolynomial (Fin d) R)
    refine Eq.trans ?_ hfib
    refine Finset.prod_congr rfl fun C _ ↦ Finset.prod_congr rfl fun v hv ↦ ?_
    rw [(Finset.mem_filter.mp hv).2]
  have hpi :
      (∑ x ∈ Fintype.piFinset (fun _ : H.ConnectedComponent ↦ (Finset.univ : Finset (Fin d))),
        ∏ C : H.ConnectedComponent,
          (MvPolynomial.X (x C) : MvPolynomial (Fin d) R) ^ C.supp.ncard) =
      ∑ x : H.ConnectedComponent → Fin d,
        ∏ C : H.ConnectedComponent,
          (MvPolynomial.X (x C) : MvPolynomial (Fin d) R) ^ C.supp.ncard := by
    rw [Fintype.piFinset_univ]
  rw [hpi, hprod_bij, Finset.sum_filter]

/-- **Stanley's power-sum expansion**: over any commutative ring $R$ and for any finite simple
graph $G$,
$$X_G = \sum_{S \subseteq E(G)} (-1)^{|S|} p_{\lambda(S)}.$$ -/
theorem chromaticSymm_eq_sum_psumPart {V : Type*} [Fintype V] (R : Type*) [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    chromaticSymm R G =
      ∑ S ∈ G.edgeFinset.powerset, ((-1 : R) ^ S.card) •
        DirectSum.of _ (Fintype.card V)
          (stablePsumPart R
            (componentPartition (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))))) := by
  classical
  refine SymmetricFunction.ext_specialization fun d ↦ ?_
  rw [specialization_chromaticSymm, chromaticMvPoly_def, map_sum]
  have hspec : (∑ S ∈ G.edgeFinset.powerset,
        SymmetricFunction.specialization R d (((-1 : R) ^ S.card) •
          DirectSum.of _ (Fintype.card V)
            (stablePsumPart R
              (componentPartition (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))))))) =
      ∑ S ∈ G.edgeFinset.powerset, ∑ c : V → Fin d,
        if ∀ e ∈ S, ∀ u v : V, e = s(u, v) → c u = c v then
          ((-1 : R) ^ S.card) • ∏ v : V, (MvPolynomial.X (c v) : MvPolynomial (Fin d) R)
        else 0 := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_smul, SymmetricFunction.specialization_of, coe_stableSymmetricProj_stablePsumPart,
      psumPart_componentPartition_fromEdgeSet, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> simp
  rw [hspec, Finset.sum_comm]
  have hinner : ∀ c : V → Fin d,
      (∑ S ∈ G.edgeFinset.powerset,
        if ∀ e ∈ S, ∀ u v : V, e = s(u, v) → c u = c v then
          ((-1 : R) ^ S.card) • ∏ v : V, (MvPolynomial.X (c v) : MvPolynomial (Fin d) R)
        else 0) =
      if ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v then
        ∏ v : V, (MvPolynomial.X (c v) : MvPolynomial (Fin d) R)
      else 0 := fun c ↦ by
    have hfilt : (∑ S ∈ G.edgeFinset.powerset,
          if ∀ e ∈ S, ∀ u v : V, e = s(u, v) → c u = c v then
            ((-1 : R) ^ S.card) • ∏ v : V, (MvPolynomial.X (c v) : MvPolynomial (Fin d) R)
          else 0) =
        (∑ S ∈ (monoEdges G c).powerset, (-1 : R) ^ S.card) •
          ∏ v : V, (MvPolynomial.X (c v) : MvPolynomial (Fin d) R) := by
      rw [← Finset.sum_filter, Finset.sum_smul]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext S
      rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
      constructor
      · intro ⟨hSG, hS⟩ e he
        exact (mem_monoEdges_iff G c e).mpr ⟨hSG he, hS e he⟩
      · intro hS
        exact ⟨fun e he ↦ ((mem_monoEdges_iff G c e).mp (hS he)).1,
          fun e he ↦ ((mem_monoEdges_iff G c e).mp (hS he)).2⟩
    rw [hfilt]
    by_cases hprop : ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v
    · rw [ite_eq_left hprop, (monoEdges_eq_empty_iff G c).mpr hprop, Finset.powerset_empty,
        Finset.sum_singleton, Finset.card_empty, pow_zero, one_smul]
    · rw [ite_eq_right hprop]
      have hne : (monoEdges G c).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        exact hprop ((monoEdges_eq_empty_iff G c).mp hemp)
      obtain ⟨e₀, he₀⟩ := hne
      have hpow : (∑ S ∈ (monoEdges G c).powerset, (-1 : R) ^ S.card) = 0 := by
        have hinvol : ∀ S ∈ (monoEdges G c).powerset,
            (if e₀ ∈ S then S.erase e₀ else insert e₀ S) ∈ (monoEdges G c).powerset := by
          intro S hS
          rw [Finset.mem_powerset] at hS ⊢
          split_ifs
          · exact (Finset.erase_subset _ _).trans hS
          · exact Finset.insert_subset_iff.mpr ⟨he₀, hS⟩
        refine Finset.sum_involution
          (fun S _ ↦ if e₀ ∈ S then S.erase e₀ else insert e₀ S)
          (fun S _ ↦ by
            split_ifs with hm
            · rw [← Finset.insert_erase hm,
                Finset.card_insert_of_notMem (Finset.notMem_erase _ _),
                Finset.erase_insert (Finset.notMem_erase _ _), pow_succ]
              ring
            · rw [Finset.card_insert_of_notMem hm, pow_succ]
              ring)
          (fun S _ _ h ↦ by
            by_cases hm : e₀ ∈ S
            · rw [ite_eq_left hm] at h
              exact Finset.notMem_erase e₀ S (h.symm ▸ hm)
            · rw [ite_eq_right hm] at h
              exact hm (h ▸ Finset.mem_insert_self e₀ S))
          hinvol
          (fun S _ ↦ by
            by_cases hm : e₀ ∈ S
            · have hnm : e₀ ∉ S.erase e₀ := Finset.notMem_erase e₀ S
              rw [ite_eq_left hm, ite_eq_right hnm, Finset.insert_erase hm]
            · have him : e₀ ∈ insert e₀ S := Finset.mem_insert_self e₀ S
              rw [ite_eq_right hm, ite_eq_left him, Finset.erase_insert hm])
      rw [hpow, zero_smul]
  simp_rw [hinner]
  let equiv : G.Coloring (Fin d) ≃
      {c : V → Fin d // ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v} :=
    { toFun := fun c ↦ ⟨c, fun _ _ h ↦ c.valid h⟩
      invFun := fun c ↦ Coloring.mk c.val fun h ↦ c.property h
      left_inv := fun c ↦ by ext v; rfl
      right_inv := fun c ↦ by ext v; rfl }
  have hsub : (∑ c : V → Fin d,
        if ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v then
          ∏ v : V, (MvPolynomial.X (c v) : MvPolynomial (Fin d) R)
        else 0) =
      ∑ c : {c : V → Fin d // ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v},
        ∏ v : V, (MvPolynomial.X (c.val v) : MvPolynomial (Fin d) R) := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype (Finset.univ.filter fun c : V → Fin d ↦
        ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v)
      (p := fun c : V → Fin d ↦ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v)
      (fun c ↦ by simp)
      fun c ↦ ∏ v : V, (MvPolynomial.X (c v) : MvPolynomial (Fin d) R)
  exact (Fintype.sum_equiv equiv _ _ fun _ ↦ rfl).trans hsub.symm

/-- Homogeneous degree-$|V|$ version of Stanley's power-sum expansion in
`stableSymmetricSubmodule R (Fintype.card V)`. -/
theorem stableChromaticSymm_eq_sum_stablePsumPart {V : Type*} [Fintype V] (R : Type*) [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    stableChromaticSymm R G =
      ∑ S ∈ G.edgeFinset.powerset, ((-1 : R) ^ S.card) •
        stablePsumPart R
          (componentPartition (SimpleGraph.fromEdgeSet (S : Set (Sym2 V)))) := by
  let proj : SymmetricFunction R →ₗ[R] stableSymmetricSubmodule R (Fintype.card V) :=
    DirectSum.component R ℕ (fun m ↦ ↥(stableSymmetricSubmodule R m)) (Fintype.card V)
  have h := congrArg proj (chromaticSymm_eq_sum_psumPart R G)
  rw [chromaticSymm_def, map_sum] at h
  change DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m)) (Fintype.card V)
      (stableChromaticSymm R G) (Fintype.card V) = _ at h
  rw [DirectSum.of_eq_same] at h
  rw [h]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_smul]
  change ((-1 : R) ^ S.card) • (DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m))
      (Fintype.card V) _ (Fintype.card V)) = _
  rw [DirectSum.of_eq_same]

end StanleyExpansion

end SimpleGraph
