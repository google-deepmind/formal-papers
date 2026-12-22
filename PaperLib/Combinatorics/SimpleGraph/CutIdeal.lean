module

public import PaperLib.Combinatorics.SimpleGraph.RingGraph
public import PaperLib.RingTheory.Groebner.ToricFiberProduct

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Quotient
import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced

/-!
# Cut Ideals of Simple Graphs, Unordered Vertex Bipartitions, and Rooted Reductions

This module defines unordered vertex bipartitions `SimpleGraph.VertexBipartition V` and the
Sturmfels–Sullivant homogeneous cut ideal `SimpleGraph.cutIdeal` of a finite simple graph
`G : SimpleGraph V` over a commutative ring `K`, establishes equivalence with rooted height-1
cut ideals on graphs with at least one edge, and proves sharpness results showing that
disconnected graphs and edgeless graphs fail to admit quadratic Gröbner bases.

## Main declarations

* `SimpleGraph.edgeCutIndicator`, `SimpleGraph.cutExponent`: indicator and cut exponent vector
  for `S : V → Bool`.
* `SimpleGraph.vertexBipartitionSetoid`, `SimpleGraph.VertexBipartition`,
  `SimpleGraph.bipartitionCutExponent`: quotient of vertex partitions `V → Bool` modulo
  complement `S ↦ !S`, together with its induced cut exponent vector.
* `SimpleGraph.cutMap`, `SimpleGraph.cutIdeal`, `SimpleGraph.cutIdeal_eq_toricIdeal`,
  `SimpleGraph.monomial_sub_monomial_mem_cutIdeal_iff`: Sturmfels–Sullivant homomorphism
  `X p ↦ ∏_{e ∈ Cut(p)} s_e ∏_{e ∉ Cut(p)} t_e` into `MvPolynomial (G.edgeSet ⊕ G.edgeSet) K`
  and its kernel `G.cutIdeal K`.
* `SimpleGraph.linear_binomial_mem_cutIdeal_of_bipartitionCutExponent_eq`,
  `SimpleGraph.exists_bipartitionCutExponent_eq_of_not_connected`,
  `SimpleGraph.linear_binomial_mem_cutIdeal_of_not_connected`,
  `SimpleGraph.not_hasQuadraticGroebnerBasis_cutIdeal_of_not_connected`,
  `SimpleGraph.not_hasQuadraticGroebnerBasis_cutIdeal_of_edgeSet_eq_empty`: nonzero linear and
  constant-minus-variable obstructions showing that `G.cutIdeal K` has no quadratic Gröbner
  basis whenever `G` is disconnected (on nonempty `V`) or edgeless (`G.edgeSet = ∅`).
* `SimpleGraph.hasQuadraticGroebnerBasis_toricIdeal_of_equiv`,
  `SimpleGraph.hasBoundedDegreeGroebnerBasis_toricIdeal_sum_self`: toric Gröbner-basis
  transfer lemmas.
* `SimpleGraph.RootedPartition`, `SimpleGraph.rootedCutExponent`,
  `SimpleGraph.rootedHeightOneCutIdeal`, `SimpleGraph.rootedPartitionEquivVertexBipartition`,
  `SimpleGraph.cutIdeal_eq_map_rename_rootedHeightOneCutIdeal`,
  `SimpleGraph.hasQuadraticGroebnerBasis_cutIdeal_iff_rootedHeightOne`,
  `SimpleGraph.hasQuadraticGroebnerBasis_cutIdeal_of_rootedHeightOne`,
  `SimpleGraph.hasQuadraticGroebnerBasis_rootedHeightOneCutIdeal_iff`,
  `SimpleGraph.hasQuadraticGroebnerBasis_cutIdeal_iso_iff`,
  `SimpleGraph.hasQuadraticGroebnerBasis_rootedHeightOneCutIdeal_iso`: equivalence between
  `G.cutIdeal K` and `G.rootedHeightOneCutIdeal K v₀` when `G.edgeSet.Nonempty`, basepoint
  invariance, and graph isomorphism invariance.

## References

* B. Sturmfels and S. Sullivant, *Toric geometry of cuts and splits*, Michigan Math. J. 57
  (2008), 689–709, Section 1.
* U. Nagel and S. Petrović, *Properties of cut ideals associated to ring graphs*, J. Commut.
  Algebra 1 (2009), no. 3, 547–565, Section 2.
* Hidefumi Ohsugi, *Quadratic Gröbner bases for cut ideals of cycles and ring graphs*,
  arXiv:2609.11512 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MvPolynomial TauCeti
open scoped MonomialOrder

namespace SimpleGraph

universe u

/-! ### 1. Cut Exponents, Unordered Vertex Bipartitions, and Cut Ideals -/

section Bipartitions

/-- Indicator `1` if the unordered pair `e` has endpoints in different parts of `S : V → Bool`,
and `0` otherwise. -/
def edgeCutIndicator {V : Type u} (e : Sym2 V) (S : V → Bool) : ℕ :=
  Sym2.lift ⟨fun u v ↦ if S u = S v then 0 else 1, fun u v ↦ by simp [eq_comm]⟩ e

@[simp] theorem edgeCutIndicator_mk {V : Type u} (u v : V) (S : V → Bool) :
    edgeCutIndicator s(u, v) S = if S u = S v then 0 else 1 := rfl

@[simp] theorem edgeCutIndicator_not {V : Type u} (e : Sym2 V) (S : V → Bool) :
    edgeCutIndicator e (fun v ↦ !S v) = edgeCutIndicator e S := by
  induction e using Sym2.ind with | _ u v => simp

theorem edgeCutIndicator_le_one {V : Type u} (e : Sym2 V) (S : V → Bool) :
    edgeCutIndicator e S ≤ 1 := by
  induction e using Sym2.ind with | _ u v => simp only [edgeCutIndicator_mk]; split_ifs <;> omega

/-- Equivalence relation on vertex bipartitions `V → Bool` identifying each partition with its
complement `fun v ↦ !S v`. -/
def vertexBipartitionSetoid (V : Type u) : Setoid (V → Bool) where
  r S₁ S₂ := S₁ = S₂ ∨ S₁ = fun v ↦ !S₂ v
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro S₁ S₂ (rfl | h)
        · exact Or.inl rfl
        · right; funext v; rw [h, Bool.not_not]
      trans := by
        rintro S₁ S₂ S₃ (rfl | h₁₂) (rfl | h₂₃)
        · exact Or.inl rfl
        · exact Or.inr h₂₃
        · exact Or.inr h₁₂
        · left; funext v; rw [h₁₂, h₂₃]; exact Bool.not_not (S₃ v) }

/-- Characterization of equivalence in `SimpleGraph.vertexBipartitionSetoid`. -/
@[simp]
theorem vertexBipartitionSetoid_iff {V : Type u} (S₁ S₂ : V → Bool) :
    (vertexBipartitionSetoid V).r S₁ S₂ ↔ S₁ = S₂ ∨ S₁ = fun v ↦ !S₂ v :=
  Iff.rfl

/-- Unordered bipartitions of the vertex type `V`, i.e., functions `V → Bool` modulo global
boolean complementation `S ↦ !S`. -/
def VertexBipartition (V : Type u) : Type u :=
  Quotient (vertexBipartitionSetoid V)

instance {V : Type u} : Nonempty (VertexBipartition V) :=
  ⟨Quotient.mk (vertexBipartitionSetoid V) (fun _ ↦ false)⟩

noncomputable instance {V : Type u} [Fintype V] : Fintype (VertexBipartition V) := by
  classical
  exact Quotient.fintype (vertexBipartitionSetoid V)

end Bipartitions

section Definitions

variable {V : Type u} (G : SimpleGraph V)

/-- The cut exponent vector `G.cutExponent S : G.edgeSet →₀ ℕ` recording which edges of `G` have
endpoints in opposite parts of `S : V → Bool`. -/
noncomputable def cutExponent [Fintype G.edgeSet] (S : V → Bool) : G.edgeSet →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun e ↦ edgeCutIndicator e.val S

@[simp] theorem cutExponent_apply [Fintype G.edgeSet] (S : V → Bool) (e : G.edgeSet) :
    G.cutExponent S e = edgeCutIndicator e.val S := by simp [cutExponent]

@[simp] theorem cutExponent_not [Fintype G.edgeSet] (S : V → Bool) :
    G.cutExponent (fun v ↦ !S v) = G.cutExponent S := by ext e; simp

/-- The cut exponent vector `G.bipartitionCutExponent p : G.edgeSet →₀ ℕ` of an unordered vertex
bipartition `p : VertexBipartition V`. -/
noncomputable def bipartitionCutExponent [Fintype G.edgeSet] (p : VertexBipartition V) :
    G.edgeSet →₀ ℕ :=
  Quotient.liftOn p G.cutExponent fun _ S₂ h ↦ by
    rcases h with rfl | rfl
    · rfl
    · exact G.cutExponent_not S₂

@[simp] theorem bipartitionCutExponent_mk [Fintype G.edgeSet] (S : V → Bool) :
    G.bipartitionCutExponent (Quotient.mk (vertexBipartitionSetoid V) S) = G.cutExponent S :=
  rfl

/-- The Sturmfels–Sullivant cut algebra homomorphism
`MvPolynomial (VertexBipartition V) K →ₐ[K] MvPolynomial (G.edgeSet ⊕ G.edgeSet) K` sending
`X p` to `∏_{e ∈ Cut(p)} s_e ∏_{e ∉ Cut(p)} t_e`, where `s_e = X (.inl e)` and
`t_e = X (.inr e)`. -/
noncomputable def cutMap (K : Type*) [CommRing K] [Fintype G.edgeSet] :
    MvPolynomial (VertexBipartition V) K →ₐ[K] MvPolynomial (G.edgeSet ⊕ G.edgeSet) K :=
  MvPolynomial.aeval fun p ↦
    monomial (Finsupp.sumFinsuppAddEquivProdFinsupp.symm
      (G.bipartitionCutExponent p,
        Finsupp.equivFunOnFinite.symm fun e ↦ 1 - G.bipartitionCutExponent p e)) 1

/-- The cut ideal `G.cutIdeal K` of a simple graph `G`, defined as the kernel of `G.cutMap K`. -/
noncomputable def cutIdeal (K : Type*) [CommRing K] [Fintype G.edgeSet] :
    Ideal (MvPolynomial (VertexBipartition V) K) :=
  RingHom.ker (G.cutMap K :
    MvPolynomial (VertexBipartition V) K →+* MvPolynomial (G.edgeSet ⊕ G.edgeSet) K)

private noncomputable def cutPairVector [Fintype G.edgeSet] (p : VertexBipartition V) :
    (G.edgeSet →₀ ℕ) × (G.edgeSet →₀ ℕ) :=
  (G.bipartitionCutExponent p,
    Finsupp.equivFunOnFinite.symm fun e ↦ 1 - G.bipartitionCutExponent p e)

private lemma cutPairVector_fst_add_snd [Fintype G.edgeSet] (p : VertexBipartition V)
    (e : G.edgeSet) :
    (cutPairVector G p).1 e + (cutPairVector G p).2 e = 1 := by
  induction p using Quotient.ind with
  | _ S =>
    have hle : edgeCutIndicator e.val S ≤ 1 := edgeCutIndicator_le_one e.val S
    have h1 : (cutPairVector G (Quotient.mk (vertexBipartitionSetoid V) S)).1 e =
        edgeCutIndicator e.val S := by
      simp [cutPairVector]
    have h2 : (cutPairVector G (Quotient.mk (vertexBipartitionSetoid V) S)).2 e =
        1 - edgeCutIndicator e.val S := by
      simp [cutPairVector]
    omega

/-- `G.cutIdeal K` coincides with the toric ideal of the configuration
`p ↦ (G.bipartitionCutExponent p, e ↦ 1 - G.bipartitionCutExponent p e)`. -/
theorem cutIdeal_eq_toricIdeal_pair (K : Type*) [CommRing K] [Fintype G.edgeSet] :
    G.cutIdeal K = TauCeti.toricIdeal K
      (fun p : VertexBipartition V ↦
        (G.bipartitionCutExponent p,
          Finsupp.equivFunOnFinite.symm fun e ↦ 1 - G.bipartitionCutExponent p e)) := by
  let fPair : VertexBipartition V → (G.edgeSet →₀ ℕ) × (G.edgeSet →₀ ℕ) :=
    fun p ↦ (G.bipartitionCutExponent p,
      Finsupp.equivFunOnFinite.symm fun e ↦ 1 - G.bipartitionCutExponent p e)
  have h1 : G.cutIdeal K = TauCeti.toricIdeal K
      (fun p : VertexBipartition V ↦
        Finsupp.sumFinsuppAddEquivProdFinsupp.symm (fPair p)) := by
    rw [cutIdeal, cutMap, toricIdeal_eq_ker_aeval_monomial]
  rw [h1, toricIdeal_eq_span, toricIdeal_eq_span]
  congr 1; ext q; simp only [Set.mem_ofPred_eq]
  have hlin : ∀ w : VertexBipartition V →₀ ℕ,
      Finsupp.linearCombination ℕ
        (fun p ↦ Finsupp.sumFinsuppAddEquivProdFinsupp.symm (fPair p)) w =
      Finsupp.sumFinsuppAddEquivProdFinsupp.symm
        (Finsupp.linearCombination ℕ fPair w) := by
    intro w; induction w using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => simp only [map_add, ihx, ihy]
    | single p c => simp only [Finsupp.linearCombination_single, map_nsmul]
  constructor
  · rintro ⟨u, v, huv, rfl⟩; refine ⟨u, v, ?_, rfl⟩
    change Finsupp.linearCombination ℕ
      (fun p ↦ Finsupp.sumFinsuppAddEquivProdFinsupp.symm (fPair p)) u =
      Finsupp.linearCombination ℕ
      (fun p ↦ Finsupp.sumFinsuppAddEquivProdFinsupp.symm (fPair p)) v at huv
    rw [hlin u, hlin v] at huv
    exact Finsupp.sumFinsuppAddEquivProdFinsupp.symm.injective huv
  · rintro ⟨u, v, huv, rfl⟩; refine ⟨u, v, ?_, rfl⟩
    rw [hlin u, hlin v]
    exact congrArg Finsupp.sumFinsuppAddEquivProdFinsupp.symm huv

private lemma cutIdeal_eq_toricIdeal_pair_aux (K : Type*) [CommRing K] [Fintype G.edgeSet] :
    G.cutIdeal K = TauCeti.toricIdeal K (cutPairVector G) :=
  G.cutIdeal_eq_toricIdeal_pair K

/-- Whenever `G` has at least one edge, `G.cutIdeal K` coincides with the toric ideal of the
height-1 cut configuration `p ↦ (G.bipartitionCutExponent p, Finsupp.single () 1)`. -/
theorem cutIdeal_eq_toricIdeal (K : Type*) [CommRing K] [Fintype G.edgeSet]
    (hedge : G.edgeSet.Nonempty) :
    G.cutIdeal K =
      TauCeti.toricIdeal K
        (fun p : VertexBipartition V ↦ (G.bipartitionCutExponent p, Finsupp.single () 1)) := by
  classical
  rw [G.cutIdeal_eq_toricIdeal_pair_aux K, toricIdeal_eq_span, toricIdeal_eq_span]
  congr 1; ext q; simp only [Set.mem_ofPred_eq]
  let cfg1 := fun p : VertexBipartition V ↦ (G.bipartitionCutExponent p, Finsupp.single () 1)
  have hfst : ∀ w : VertexBipartition V →₀ ℕ,
      (Finsupp.linearCombination ℕ (cutPairVector G) w).1 =
        (Finsupp.linearCombination ℕ cfg1 w).1 := by
    intro w; induction w using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => simp [map_add, ihx, ihy]
    | single p c => simp [cutPairVector, cfg1, Finsupp.linearCombination_single]
  have hsnd_add : ∀ w : VertexBipartition V →₀ ℕ, ∀ e : G.edgeSet,
      (Finsupp.linearCombination ℕ (cutPairVector G) w).1 e +
        (Finsupp.linearCombination ℕ (cutPairVector G) w).2 e =
      w.sum (fun _ k ↦ k) := by
    intro w e; induction w using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy =>
      simp only [map_add, Prod.fst_add, Prod.snd_add, add_apply]
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; omega
    | single p c =>
      simp only [Finsupp.linearCombination_single, Prod.smul_fst, Prod.smul_snd,
        smul_apply, smul_eq_mul, Finsupp.sum_single_index]
      have h1 := cutPairVector_fst_add_snd G p e
      nlinarith
  have hunit : ∀ w : VertexBipartition V →₀ ℕ,
      (Finsupp.linearCombination ℕ cfg1 w).2 () = w.sum (fun _ k ↦ k) := by
    intro w; induction w using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy =>
      simp only [map_add, Prod.snd_add, add_apply]
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ihx, ihy]
    | single p c => simp [cfg1, Finsupp.linearCombination_single]
  obtain ⟨e₀, he₀⟩ := hedge
  let eG : G.edgeSet := ⟨e₀, he₀⟩
  constructor
  · rintro ⟨u, v, huv, rfl⟩; refine ⟨u, v, ?_, rfl⟩
    refine Prod.ext ((hfst u).symm.trans ((congrArg Prod.fst huv).trans (hfst v))) ?_
    ext
    rw [hunit u, hunit v, ← hsnd_add u eG, ← hsnd_add v eG, huv]
  · rintro ⟨u, v, huv, rfl⟩; refine ⟨u, v, ?_, rfl⟩
    have h1 : (Finsupp.linearCombination ℕ (cutPairVector G) u).1 =
        (Finsupp.linearCombination ℕ (cutPairVector G) v).1 :=
      (hfst u).trans ((congrArg Prod.fst huv).trans (hfst v).symm)
    have hdeg : u.sum (fun _ k ↦ k) = v.sum (fun _ k ↦ k) := by
      have h := congrArg (fun x ↦ x.2 ()) huv
      rwa [hunit u, hunit v] at h
    refine Prod.ext h1 (Finsupp.ext fun e ↦ ?_)
    have hu := hsnd_add u e
    have hv := hsnd_add v e
    have h1e := DFunLike.congr_fun h1 e
    omega

/-- Over a nontrivial commutative ring `K` and a graph with at least one edge, a binomial
`monomial u 1 - monomial v 1` belongs to `G.cutIdeal K` if and only if `u` and `v` have equal
total degree and equal weighted cut sums. -/
theorem monomial_sub_monomial_mem_cutIdeal_iff {K : Type*} [CommRing K] [Nontrivial K]
    [Fintype G.edgeSet] (hedge : G.edgeSet.Nonempty) (u v : VertexBipartition V →₀ ℕ) :
    monomial u (1 : K) - monomial v 1 ∈ G.cutIdeal K ↔
      Finsupp.linearCombination ℕ
          (fun p : VertexBipartition V ↦ (G.bipartitionCutExponent p, Finsupp.single () 1)) u =
        Finsupp.linearCombination ℕ
          (fun p : VertexBipartition V ↦ (G.bipartitionCutExponent p, Finsupp.single () 1)) v := by
  rw [G.cutIdeal_eq_toricIdeal K hedge, monomial_sub_monomial_mem_toricIdeal_iff]

/-- If two unordered vertex bipartitions `p₁` and `p₂` induce the same cut vector, then the
linear binomial `X p₁ - X p₂` lies in `G.cutIdeal K`. -/
theorem linear_binomial_mem_cutIdeal_of_bipartitionCutExponent_eq {K : Type*} [CommRing K]
    [Fintype G.edgeSet] {p₁ p₂ : VertexBipartition V}
    (h : G.bipartitionCutExponent p₁ = G.bipartitionCutExponent p₂) :
    X p₁ - X p₂ ∈ G.cutIdeal K := by
  rw [G.cutIdeal_eq_toricIdeal_pair_aux K, X, X]
  refine monomial_sub_monomial_mem_toricIdeal ?_
  simp [Finsupp.linearCombination_single, cutPairVector, h]

/-- If `G` is disconnected on a nonempty vertex type, there exist two distinct unordered vertex
bipartitions `p₁ ≠ p₂` with identical cut vectors. -/
theorem exists_bipartitionCutExponent_eq_of_not_connected [Nonempty V] [Fintype G.edgeSet]
    (hconn : ¬ G.Connected) :
    ∃ p₁ p₂ : VertexBipartition V,
      p₁ ≠ p₂ ∧ G.bipartitionCutExponent p₁ = G.bipartitionCutExponent p₂ := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hex : ∃ v₁ : V, ¬ G.Reachable v₀ v₁ := by
    by_contra hall; push Not at hall
    exact hconn (G.connected_iff_exists_forall_reachable.mpr ⟨v₀, hall⟩)
  obtain ⟨v₁, hv₁⟩ := hex
  let S₁ : V → Bool := fun _ ↦ false
  let S₂ : V → Bool := fun v ↦ decide (G.Reachable v₀ v)
  let p₁ : VertexBipartition V := Quotient.mk (vertexBipartitionSetoid V) S₁
  let p₂ : VertexBipartition V := Quotient.mk (vertexBipartitionSetoid V) S₂
  refine ⟨p₁, p₂, ?_, ?_⟩
  · intro heq
    rcases Quotient.exact heq with h1 | h2
    · have h0 := congrFun h1 v₀; simp [S₁, S₂] at h0
    · have h1 := congrFun h2 v₁; simp [S₁, S₂, hv₁] at h1
  · simp only [p₁, p₂, bipartitionCutExponent_mk]
    ext e; obtain ⟨e_val, he⟩ := e
    induction e_val using Sym2.ind with
    | _ x y =>
      have hadj : G.Adj x y := he
      have hreach : G.Reachable v₀ x ↔ G.Reachable v₀ y :=
        ⟨fun hx ↦ hx.trans hadj.reachable, fun hy ↦ hy.trans hadj.symm.reachable⟩
      simp [S₁, S₂, hreach]

/-- Over any nontrivial commutative ring `K`, the cut ideal of a disconnected graph on a nonempty
vertex set contains a nonzero linear binomial `X p₁ - X p₂`. -/
theorem linear_binomial_mem_cutIdeal_of_not_connected (K : Type*) [CommRing K] [Nontrivial K]
    [Nonempty V] [Fintype G.edgeSet] (hconn : ¬ G.Connected) :
    ∃ p₁ p₂ : VertexBipartition V,
      p₁ ≠ p₂ ∧ (X p₁ - X p₂ : MvPolynomial (VertexBipartition V) K) ≠ 0 ∧
      X p₁ - X p₂ ∈ G.cutIdeal K := by
  obtain ⟨p₁, p₂, hne, hcut⟩ := G.exists_bipartitionCutExponent_eq_of_not_connected hconn
  refine ⟨p₁, p₂, hne, ?_, G.linear_binomial_mem_cutIdeal_of_bipartitionCutExponent_eq hcut⟩
  classical
  intro h0
  have hc := congrArg (fun p : MvPolynomial (VertexBipartition V) K ↦
    p.coeff (Finsupp.single p₁ 1)) h0
  have hne' : Finsupp.single p₁ (1 : ℕ) ≠ Finsupp.single p₂ 1 :=
    fun h ↦ hne (Finsupp.single_left_injective one_ne_zero h)
  rw [X, X, AddMonoidAlgebra.coeff_sub, sub_apply, coeff_monomial, coeff_monomial] at hc
  simp only [↓reduceIte, hne', sub_zero, AddMonoidAlgebra.coeff_zero, zero_apply] at hc
  exact one_ne_zero hc

private lemma coeff_eq_zero_of_mem_ideal_homogeneous_two
    {σ K : Type*} [Field K] {G : Finset (MvPolynomial σ K)}
    (hhom : ∀ g ∈ G, g ≠ 0 → g.IsHomogeneous 2)
    {f : MvPolynomial σ K} (hf : f ∈ Ideal.span (G : Set (MvPolynomial σ K)))
    {d : σ →₀ ℕ} (hd : d.degree < 2) : f.coeff d = 0 := by
  classical
  induction hf using Submodule.span_induction generalizing d with
  | mem g hg =>
    rcases eq_or_ne g 0 with rfl | hg0
    · simp
    · exact (hhom g (Finset.mem_coe.mp hg) hg0).coeff_eq_zero (by omega)
  | zero => simp
  | add x y _ _ hx hy => simp [hx hd, hy hd]
  | smul q x hx ih =>
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have hesum : e.1 + e.2 = d := Finset.mem_antidiagonal.mp he
    have hdeg2 : e.2.degree ≤ d.degree := by
      rw [← hesum, map_add]; exact Nat.le_add_left _ _
    rw [ih (lt_of_le_of_lt hdeg2 hd), mul_zero]

/-- **Disconnected sharpness:** over any field `K`, if `G` is a disconnected graph on a nonempty
vertex type `V`, then `G.cutIdeal K` cannot admit a quadratic Gröbner basis (every quadratic
Gröbner basis generates an ideal containing no nonzero linear forms, whereas `G.cutIdeal K`
contains a nonzero linear binomial). -/
theorem not_hasQuadraticGroebnerBasis_cutIdeal_of_not_connected
    (K : Type*) [Field K] [Nonempty V] [Fintype G.edgeSet] (hconn : ¬ G.Connected) :
    ¬ MonomialOrder.HasQuadraticGroebnerBasis K (G.cutIdeal K) := by
  classical
  rintro ⟨m, GB, hGB, hhom⟩
  obtain ⟨p₁, p₂, hne, -, hmem⟩ := G.linear_binomial_mem_cutIdeal_of_not_connected K hconn
  rw [hGB.ideal_eq_span] at hmem
  have hdeg : (Finsupp.single p₁ 1).degree < 2 := by simp
  have hc := coeff_eq_zero_of_mem_ideal_homogeneous_two hhom hmem hdeg
  have hne' : Finsupp.single p₁ (1 : ℕ) ≠ Finsupp.single p₂ 1 :=
    fun h ↦ hne (Finsupp.single_left_injective one_ne_zero h)
  rw [X, X, AddMonoidAlgebra.coeff_sub, sub_apply, coeff_monomial, coeff_monomial] at hc
  simp only [↓reduceIte, hne', sub_zero] at hc
  exact one_ne_zero hc

/-- **Edgeless sharpness:** over any field `K`, if `G` has no edges (`G.edgeSet = ∅`), then
`X p₀ - 1 ∈ G.cutIdeal K` has nonzero constant term while every polynomial in an ideal generated
by degree-2 homogeneous polynomials has zero constant term, so `G.cutIdeal K` cannot admit a
quadratic Gröbner basis. -/
theorem not_hasQuadraticGroebnerBasis_cutIdeal_of_edgeSet_eq_empty
    (K : Type*) [Field K] [Fintype G.edgeSet] (hemp : G.edgeSet = ∅) :
    ¬ MonomialOrder.HasQuadraticGroebnerBasis K (G.cutIdeal K) := by
  classical
  rintro ⟨m, GB, hGB, hhom⟩
  let p₀ : VertexBipartition V := Quotient.mk (vertexBipartitionSetoid V) (fun _ ↦ false)
  have hemp' : IsEmpty G.edgeSet :=
    ⟨fun e ↦ Set.notMem_empty e.val (hemp ▸ e.property)⟩
  have hsub : cutPairVector G p₀ = 0 := by ext e <;> exact hemp'.elim e
  have hmem : (X p₀ - 1 : MvPolynomial (VertexBipartition V) K) ∈ G.cutIdeal K := by
    rw [G.cutIdeal_eq_toricIdeal_pair_aux K, X]
    have h1 : (1 : MvPolynomial (VertexBipartition V) K) = monomial 0 1 := by simp
    rw [h1]
    refine monomial_sub_monomial_mem_toricIdeal ?_
    simp [Finsupp.linearCombination_single, hsub]
  rw [hGB.ideal_eq_span] at hmem
  have h0deg : (0 : VertexBipartition V →₀ ℕ).degree < 2 := by simp
  have hc := coeff_eq_zero_of_mem_ideal_homogeneous_two hhom hmem h0deg
  have hsingle0 : (Finsupp.single p₀ (1 : ℕ)) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  rw [AddMonoidAlgebra.coeff_sub, sub_apply, X, coeff_monomial, coeff_one] at hc
  simp only [hsingle0.symm, ↓reduceIte, zero_sub, neg_eq_zero] at hc
  exact one_ne_zero hc

end Definitions

/-! ### 2. Toric Quadratic-GB Transfer Lemmas and Rooted Cut Ideals -/

section Transfer

private lemma mapDomain_apply_of_injective {α β M : Type*} [AddCommMonoid M]
    {f : α → β} (hf : Function.Injective f) (v : α →₀ M) (a : α) :
    v.mapDomain f (f a) = v a := by
  classical
  rw [Finsupp.mapDomain_apply,
    Finsupp.sum_eq_single a (fun b _ hba ↦ by simp [hf.ne hba]) (fun _ ↦ by simp),
    Finsupp.single_eq_same]

private lemma comap_inl_map_inl {ι β : Type*} (u : ι →₀ ℕ) :
    (u.mapDomain (Sum.inl : ι → ι ⊕ β)).comapDomain Sum.inl Sum.inl_injective.injOn = u := by
  ext i; simp [mapDomain_apply_of_injective Sum.inl_injective]

private lemma comap_inr_map_inl {ι β : Type*} (u : ι →₀ ℕ) :
    (u.mapDomain (Sum.inl : ι → ι ⊕ β)).comapDomain Sum.inr Sum.inr_injective.injOn = 0 := by
  ext i; simp [Finsupp.mapDomain_of_notMem_range]

private lemma comap_inl_map_inr {ι β : Type*} (u : β →₀ ℕ) :
    (u.mapDomain (Sum.inr : β → ι ⊕ β)).comapDomain Sum.inl Sum.inl_injective.injOn = 0 := by
  ext i; simp [Finsupp.mapDomain_of_notMem_range]

private lemma comap_inr_map_inr {ι β : Type*} (u : β →₀ ℕ) :
    (u.mapDomain (Sum.inr : β → ι ⊕ β)).comapDomain Sum.inr Sum.inr_injective.injOn = u := by
  ext i; simp [mapDomain_apply_of_injective Sum.inr_injective]

private noncomputable def sumLexOrder {ι : Type*} (m : MonomialOrder ι) :
    MonomialOrder (ι ⊕ ι) where
  syn := Lex (m.syn × m.syn)
  isOrderedAddMonoid_syn := inferInstance
  toSyn :=
    { toFun := fun u ↦ toLex (m.toSyn (u.comapDomain Sum.inl Sum.inl_injective.injOn),
        m.toSyn (u.comapDomain Sum.inr Sum.inr_injective.injOn))
      invFun := fun x ↦ (m.toSyn.symm (ofLex x).1).mapDomain Sum.inl +
        (m.toSyn.symm (ofLex x).2).mapDomain Sum.inr
      left_inv := fun u ↦ by
        ext z; rcases z with i | i <;>
          simp [mapDomain_apply_of_injective Sum.inl_injective,
            mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]
      right_inv := fun x ↦ by
        obtain ⟨a, b⟩ := ofLex x
        simp only [Finsupp.comapDomain_add_of_injective Sum.inl_injective,
          Finsupp.comapDomain_add_of_injective Sum.inr_injective,
          comap_inl_map_inl, comap_inl_map_inr, comap_inr_map_inl, comap_inr_map_inr,
          add_zero, zero_add, m.toSyn.apply_symm_apply]
        rfl
      map_add' := fun u v ↦ by
        simp only [Finsupp.comapDomain_add_of_injective Sum.inl_injective,
          Finsupp.comapDomain_add_of_injective Sum.inr_injective, map_add]
        rfl }
  toSyn_monotone := by
    intro u v huv
    rw [Prod.Lex.le_iff]
    by_cases heq : m.toSyn (u.comapDomain Sum.inl Sum.inl_injective.injOn) =
        m.toSyn (v.comapDomain Sum.inl Sum.inl_injective.injOn)
    · right; exact ⟨heq, m.toSyn_monotone fun i ↦ huv (Sum.inr i)⟩
    · left; exact lt_of_le_of_ne (m.toSyn_monotone fun i ↦ huv (Sum.inl i)) heq

private structure RelabelSyn (ι : Type*) where ofFinsupp :: toFinsupp : ι →₀ ℕ

private noncomputable instance {ι : Type*} : AddCommMonoid (RelabelSyn ι) where
  add a b := ⟨a.toFinsupp + b.toFinsupp⟩
  add_assoc _ _ _ := congrArg RelabelSyn.ofFinsupp (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := congrArg RelabelSyn.ofFinsupp (zero_add _)
  add_zero _ := congrArg RelabelSyn.ofFinsupp (add_zero _)
  nsmul n a := ⟨n • a.toFinsupp⟩
  nsmul_zero _ := congrArg RelabelSyn.ofFinsupp (zero_smul ℕ _)
  nsmul_succ _ _ := congrArg RelabelSyn.ofFinsupp (succ_nsmul _ _)
  add_comm _ _ := congrArg RelabelSyn.ofFinsupp (add_comm _ _)

/-- Invariance of `MonomialOrder.HasQuadraticGroebnerBasis` for toric ideals under bijections of
the variable index set and additive monoid equivalences of the exponent monoid. -/
theorem hasQuadraticGroebnerBasis_toricIdeal_of_equiv
    {K ι₁ ι₂ M₁ M₂ : Type*} [Field K] [AddCommMonoid M₁] [AddCommMonoid M₂]
    {a₁ : ι₁ → M₁} {a₂ : ι₂ → M₂} (e₁ : ι₁ ≃ ι₂) (e₂ : M₁ ≃+ M₂)
    (ha : ∀ i, a₂ (e₁ i) = e₂ (a₁ i))
    (h1 : MonomialOrder.HasQuadraticGroebnerBasis K (TauCeti.toricIdeal K a₁)) :
    MonomialOrder.HasQuadraticGroebnerBasis K (TauCeti.toricIdeal K a₂) := by
  classical
  obtain ⟨m₁, G₁, hG₁, hhom₁⟩ := h1
  let φ : (ι₂ →₀ ℕ) ≃+ m₁.syn := (Finsupp.domCongr e₁.symm).trans m₁.toSyn
  let ψ : RelabelSyn ι₂ ≃+ m₁.syn :=
    { toFun := fun s ↦ φ s.toFinsupp
      invFun := fun y ↦ ⟨φ.symm y⟩
      left_inv := fun s ↦ by simp
      right_inv := fun y ↦ by simp
      map_add' := fun a b ↦ φ.map_add _ _ }
  let _ : LinearOrder (RelabelSyn ι₂) := LinearOrder.lift' ψ ψ.injective
  let m₂ : MonomialOrder ι₂ :=
    { syn := RelabelSyn ι₂
      isOrderedAddMonoid_syn :=
        { add_le_add_left := fun a b hab c ↦ by
            change ψ (a + c) ≤ ψ (b + c)
            rw [map_add, map_add]
            exact add_le_add_left (show ψ a ≤ ψ b from hab) (ψ c) }
      wellFoundedLT_syn := InvImage.wf ψ wellFounded_lt
      toSyn :=
        { toFun := RelabelSyn.ofFinsupp
          invFun := RelabelSyn.toFinsupp
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl }
      toSyn_monotone := fun _ _ h ↦ m₁.toSyn_monotone (fun y ↦ h (e₁ y)) }
  have hG₁_iff :=
    m₁.isGroebnerBasis_iff_forall_exists_degree_le_degree (G := (G₁ : Set (MvPolynomial ι₁ K)))
      (I := TauCeti.toricIdeal K a₁) (fun g _ hg0 ↦ (m₁.leadingCoeff_ne_zero_iff.mpr hg0).isUnit)
  have hG₂_iff := m₂.isGroebnerBasis_iff_forall_exists_degree_le_degree
      (G := ((G₁.image (rename (R := K) e₁) : Finset (MvPolynomial ι₂ K)) :
        Set (MvPolynomial ι₂ K)))
      (I := TauCeti.toricIdeal K a₂) (fun g _ hg0 ↦ (m₂.leadingCoeff_ne_zero_iff.mpr hg0).isUnit)
  have hlin : ∀ w : ι₁ →₀ ℕ,
      Finsupp.linearCombination ℕ a₂ (w.mapDomain e₁) = e₂ (Finsupp.linearCombination ℕ a₁ w) := by
    intro w; induction w using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => simp [Finsupp.mapDomain_add, map_add, ihx, ihy]
    | single i c => simp [Finsupp.mapDomain_single, Finsupp.linearCombination_single, ha]
  have hmap_mem : ∀ p : MvPolynomial ι₁ K,
      p ∈ TauCeti.toricIdeal K a₁ → rename (R := K) e₁ p ∈ TauCeti.toricIdeal K a₂ := by
    intro p hp; rw [toricIdeal_eq_span] at hp ⊢
    have hsub : Ideal.span {p : MvPolynomial ι₁ K | ∃ u v,
        Finsupp.linearCombination ℕ a₁ u = Finsupp.linearCombination ℕ a₁ v ∧
          p = monomial u 1 - monomial v 1} ≤
        Ideal.comap (rename (R := K) e₁).toRingHom (Ideal.span {p : MvPolynomial ι₂ K | ∃ u v,
          Finsupp.linearCombination ℕ a₂ u = Finsupp.linearCombination ℕ a₂ v ∧
            p = monomial u 1 - monomial v 1}) := by
      rw [Ideal.span_le]; rintro _ ⟨u, v, huv, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_sub, rename_monomial]
      exact Ideal.subset_span ⟨u.mapDomain e₁, v.mapDomain e₁, by rw [hlin u, hlin v, huv], rfl⟩
    exact hsub hp
  refine ⟨m₂, G₁.image (rename (R := K) e₁), ?_, ?_⟩
  · rw [hG₂_iff]; refine ⟨?_, ?_⟩
    · intro p hp; rw [Finset.mem_coe, Finset.mem_image] at hp
      obtain ⟨g, hgG, rfl⟩ := hp
      exact hmap_mem g ((hG₁_iff.mp hG₁).1 (Finset.mem_coe.mpr hgG))
    · intro f hf hf0
      let g : MvPolynomial ι₁ K := rename (R := K) e₁.symm f
      have hfg : rename (R := K) e₁ g = f := by
        dsimp [g]; rw [rename_rename]
        have hid : ((e₁ : ι₁ → ι₂) ∘ (e₁.symm : ι₂ → ι₁)) = id := funext e₁.apply_symm_apply
        rw [hid, rename_id]; rfl
      have hgI : g ∈ TauCeti.toricIdeal K a₁ := by
        rw [toricIdeal_eq_span] at hf ⊢
        have hsub : Ideal.span {p : MvPolynomial ι₂ K | ∃ u' v',
            Finsupp.linearCombination ℕ a₂ u' = Finsupp.linearCombination ℕ a₂ v' ∧
              p = monomial u' 1 - monomial v' 1} ≤
            Ideal.comap (rename (R := K) e₁.symm).toRingHom
              (Ideal.span {p : MvPolynomial ι₁ K | ∃ u v,
                Finsupp.linearCombination ℕ a₁ u = Finsupp.linearCombination ℕ a₁ v ∧
                  p = monomial u 1 - monomial v 1}) := by
          rw [Ideal.span_le]; rintro _ ⟨u', v', huv', rfl⟩
          simp only [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            map_sub, rename_monomial]
          refine Ideal.subset_span
            ⟨u'.mapDomain e₁.symm, v'.mapDomain e₁.symm, e₂.injective ?_, rfl⟩
          have hu_map : (u'.mapDomain e₁.symm).mapDomain e₁ = u' := by
            ext j; conv_lhs => arg 2; rw [← e₁.apply_symm_apply j]
            rw [mapDomain_apply_of_injective e₁.injective,
              mapDomain_apply_of_injective e₁.symm.injective]
          have hv_map : (v'.mapDomain e₁.symm).mapDomain e₁ = v' := by
            ext j; conv_lhs => arg 2; rw [← e₁.apply_symm_apply j]
            rw [mapDomain_apply_of_injective e₁.injective,
              mapDomain_apply_of_injective e₁.symm.injective]
          rw [← hlin, ← hlin, hu_map, hv_map, huv']
        exact hsub hf
      have hg0 : g ≠ 0 := fun h ↦ hf0 (by rw [← hfg, h, map_zero])
      obtain ⟨b, hbG, hb0, hble⟩ := (hG₁_iff.mp hG₁).2 g hgI hg0
      have hdeg_map : ∀ p : MvPolynomial ι₁ K, p ≠ 0 →
          m₂.degree (rename (R := K) e₁ p) = (m₁.degree p).mapDomain e₁ := by
        intro p hp0; apply m₂.toSyn.injective; apply le_antisymm
        · refine m₂.degree_le_iff.mpr fun c hc ↦ ?_
          rw [support_rename_of_injective e₁.injective, Finset.mem_image] at hc
          obtain ⟨u, hu, rfl⟩ := hc
          have hle1 : u ≼[m₁] m₁.degree p := m₁.le_degree (Finset.mem_coe.mpr hu)
          change φ (u.mapDomain e₁) ≤ φ ((m₁.degree p).mapDomain e₁)
          have hcancel : ∀ w : ι₁ →₀ ℕ, Finsupp.domCongr e₁.symm (w.mapDomain e₁) = w := fun w ↦ by
            ext i; simp [mapDomain_apply_of_injective e₁.injective]
          dsimp only [φ, AddEquiv.trans_apply]; rw [hcancel, hcancel]; exact hle1
        · apply m₂.le_degree; rw [support_rename_of_injective e₁.injective]
          exact Finset.mem_image.mpr ⟨m₁.degree p, m₁.degree_mem_support hp0, rfl⟩
      refine ⟨rename (R := K) e₁ b,
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨b, Finset.mem_coe.mp hbG, rfl⟩),
        fun h ↦ hb0 ((rename_injective e₁ e₁.injective) (h.trans (map_zero _).symm)), ?_⟩
      rw [← hfg, hdeg_map b hb0, hdeg_map g hg0]
      intro j; rw [← e₁.apply_symm_apply j, mapDomain_apply_of_injective e₁.injective,
        mapDomain_apply_of_injective e₁.injective]; exact hble (e₁.symm j)
  · intro p hp; rw [Finset.mem_image] at hp; obtain ⟨g, hgG, rfl⟩ := hp; intro hp0
    have hg0 : g ≠ 0 := fun h ↦ hp0 (by rw [h, map_zero])
    exact (hhom₁ g hgG hg0).rename_isHomogeneous

/-- Duplicating every variable `i : ι` of a configuration `a : ι → M` into
`Sum.elim a a : ι ⊕ ι → M` preserves the existence of a Gröbner basis in degree at most `d`
for every `1 ≤ d`. -/
theorem hasBoundedDegreeGroebnerBasis_toricIdeal_sum_self
    {K ι M : Type*} [Field K] [AddCommMonoid M] [Finite ι] {a : ι → M} {d : ℕ} (hd : 1 ≤ d)
    (h1 : MonomialOrder.HasBoundedDegreeGroebnerBasis K (TauCeti.toricIdeal K a) d) :
    MonomialOrder.HasBoundedDegreeGroebnerBasis K (TauCeti.toricIdeal K (Sum.elim a a)) d := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨m, G, hG, hdeg⟩ := h1
  let w : (ι ⊕ ι) → ℕ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  let mBase : MonomialOrder (ι ⊕ ι) := sumLexOrder m
  let mDup : MonomialOrder (ι ⊕ ι) := mBase.weightRefinement w
  let GDup : Finset (MvPolynomial (ι ⊕ ι) K) :=
    G.image (rename (R := K) Sum.inl) ∪
      Finset.univ.image (fun i : ι ↦ X (.inr i) - X (.inl i))
  have hG_iff :=
    m.isGroebnerBasis_iff_forall_exists_degree_le_degree (G := (G : Set (MvPolynomial ι K)))
      (I := TauCeti.toricIdeal K a) (fun g _ hg0 ↦ (m.leadingCoeff_ne_zero_iff.mpr hg0).isUnit)
  have hGDup_iff := mDup.isGroebnerBasis_iff_forall_exists_degree_le_degree
      (G := (GDup : Set (MvPolynomial (ι ⊕ ι) K))) (I := TauCeti.toricIdeal K (Sum.elim a a))
      (fun g _ hg0 ↦ (mDup.leadingCoeff_ne_zero_iff.mpr hg0).isUnit)
  have hwt_inl : ∀ u : ι →₀ ℕ, Finsupp.weight w (u.mapDomain Sum.inl) = 0 := fun u ↦ by
    simp [Finsupp.weight_apply, Finsupp.sum_mapDomain_index, w]
  have hdeg_inl : ∀ p : MvPolynomial ι K, p ≠ 0 →
      mDup.degree (rename (R := K) Sum.inl p) = (m.degree p).mapDomain Sum.inl := by
    intro p hp0; apply mDup.toSyn.injective; apply le_antisymm
    · rw [mDup.degree_le_iff]; intro c hc
      rw [support_rename_of_injective Sum.inl_injective, Finset.mem_image] at hc
      obtain ⟨u, hu, rfl⟩ := hc
      rw [mBase.weightRefinement_le_iff w, hwt_inl, hwt_inl]
      refine Or.inr ⟨rfl, ?_⟩
      change toLex (m.toSyn ((u.mapDomain Sum.inl).comapDomain Sum.inl Sum.inl_injective.injOn),
          m.toSyn ((u.mapDomain Sum.inl).comapDomain Sum.inr Sum.inr_injective.injOn)) ≤
        toLex (m.toSyn (((m.degree p).mapDomain Sum.inl).comapDomain Sum.inl
            Sum.inl_injective.injOn),
          m.toSyn (((m.degree p).mapDomain Sum.inl).comapDomain Sum.inr Sum.inr_injective.injOn))
      rw [comap_inl_map_inl, comap_inr_map_inl, comap_inl_map_inl, comap_inr_map_inl, map_zero,
        Prod.Lex.toLex_le_toLex]
      rcases lt_or_eq_of_le (m.le_degree (Finset.mem_coe.mpr hu)) with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, le_rfl⟩
    · apply mDup.le_degree; rw [support_rename_of_injective Sum.inl_injective]
      exact Finset.mem_image.mpr ⟨m.degree p, m.degree_mem_support hp0, rfl⟩
  refine ⟨mDup, GDup, ?_, ?_⟩
  · rw [hGDup_iff]; refine ⟨?_, ?_⟩
    · intro p hp; rw [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hp
      rcases hp with ⟨g, hgG, rfl⟩ | ⟨i, -, rfl⟩
      · have hgI : g ∈ TauCeti.toricIdeal K a := (hG_iff.mp hG).1 (Finset.mem_coe.mpr hgG)
        rw [toricIdeal_eq_span] at hgI ⊢
        have hlin : ∀ z : ι →₀ ℕ,
            Finsupp.linearCombination ℕ (Sum.elim a a) (z.mapDomain Sum.inl) =
              Finsupp.linearCombination ℕ a z := fun z ↦ by
          induction z using Finsupp.induction_linear with
          | zero => simp
          | add x y ihx ihy => simp [Finsupp.mapDomain_add, map_add, ihx, ihy]
          | single j c => simp [Finsupp.mapDomain_single, Finsupp.linearCombination_single]
        have hsub : Ideal.span {p : MvPolynomial ι K | ∃ u v,
            Finsupp.linearCombination ℕ a u = Finsupp.linearCombination ℕ a v ∧
              p = monomial u 1 - monomial v 1} ≤
            Ideal.comap (rename (R := K) (Sum.inl : ι → ι ⊕ ι)).toRingHom
              (Ideal.span {p : MvPolynomial (ι ⊕ ι) K | ∃ u v,
                Finsupp.linearCombination ℕ (Sum.elim a a) u =
                  Finsupp.linearCombination ℕ (Sum.elim a a) v ∧
                  p = monomial u 1 - monomial v 1}) := by
          rw [Ideal.span_le]; rintro _ ⟨u, v, huv, rfl⟩
          simp only [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            map_sub, rename_monomial]
          exact Ideal.subset_span
            ⟨u.mapDomain Sum.inl, v.mapDomain Sum.inl, by rw [hlin u, hlin v, huv], rfl⟩
        exact hsub hgI
      · rw [X, X]; refine monomial_sub_monomial_mem_toricIdeal ?_
        simp [Finsupp.linearCombination_single]
    · intro f hf hf0; let u := mDup.degree f
      by_cases hex_inr : ∃ i : ι, 1 ≤ u (.inr i)
      · obtain ⟨i, hi⟩ := hex_inr
        let g : MvPolynomial (ι ⊕ ι) K := X (Sum.inr i) - X (Sum.inl i)
        have hgG : g ∈ (GDup : Set (MvPolynomial (ι ⊕ ι) K)) :=
          Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
        have hlt : Finsupp.single (Sum.inl i) (1 : ℕ) ≺[mDup] Finsupp.single (Sum.inr i) 1 := by
          apply mBase.weightRefinement_lt_of_weight_lt w; simp [Finsupp.weight_apply, w]
        have hne : Finsupp.single (Sum.inr i) (1 : ℕ) ≠ Finsupp.single (Sum.inl i) 1 :=
          fun h ↦ (lt_irrefl _) (h ▸ hlt)
        have hg0 : g ≠ 0 := by
          intro h0
          have hc := congrArg
            (fun p : MvPolynomial (ι ⊕ ι) K ↦ p.coeff (Finsupp.single (Sum.inr i) 1)) h0
          simp [g, X, coeff_monomial, hne] at hc
        have hg_deg : mDup.degree g = Finsupp.single (Sum.inr i) 1 := by
          apply mDup.toSyn.injective
          refine le_antisymm (mDup.degree_le_iff.2 fun z hz ↦ ?_) (mDup.le_degree ?_)
          · simp only [g, X] at hz
            rcases Finset.mem_union.mp (support_sub _ _ _ hz) with hzr | hzl
            · rw [Finset.mem_singleton.mp (support_monomial_subset hzr)]
            · rw [Finset.mem_singleton.mp (support_monomial_subset hzl)]; exact hlt.le
          · rw [MvPolynomial.mem_support_iff]; simp [g, X, coeff_monomial, hne]
        refine ⟨g, hgG, hg0, ?_⟩
        rw [hg_deg]; intro z; simp only [Finsupp.single_apply]
        split_ifs with hzi
        · subst hzi; exact hi
        · exact Nat.zero_le _
      · push Not at hex_inr
        have hu_inr : ∀ i : ι, u (Sum.inr i) = 0 := fun i ↦ Nat.lt_one_iff.mp (hex_inr i)
        have hwt_u : Finsupp.weight w u = 0 := by
          rw [Finsupp.weight_apply, Finsupp.sum]; refine Finset.sum_eq_zero fun z _ ↦ ?_
          rcases z with i | i <;> simp [w, hu_inr]
        have hf_no_inr : ∀ v ∈ f.support, ∀ i : ι, v (Sum.inr i) = 0 := by
          intro v hv i; by_contra hnz
          have hvpos : 1 ≤ v (Sum.inr i) := Nat.one_le_iff_ne_zero.mpr hnz
          have hpos : 1 ≤ Finsupp.weight w v := by
            have hle : v (Sum.inr i) • w (Sum.inr i) ≤ Finsupp.weight w v := by
              rw [Finsupp.weight_apply, Finsupp.sum]
              exact Finset.single_le_sum (f := fun z ↦ v z • w z)
                (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hnz)
            have hw1 : w (Sum.inr i) = 1 := rfl
            rw [hw1, smul_eq_mul, mul_one] at hle; exact le_trans hvpos hle
          have hvu : v ≼[mDup] u := mDup.le_degree (Finset.mem_coe.mpr hv)
          change mDup.toSyn v ≤ mDup.toSyn u at hvu
          rw [mBase.weightRefinement_le_iff w, hwt_u] at hvu
          rcases hvu with hlt | ⟨heq, _⟩ <;> omega
        let f₀ : MvPolynomial ι K := MvPolynomial.aeval (fun z : ι ⊕ ι ↦ X (Sum.elim id id z)) f
        have hterm_eq : ∀ v ∈ f.support,
            rename (R := K) Sum.inl
              (aeval (fun z : ι ⊕ ι ↦ X (Sum.elim id id z)) (monomial v (f.coeff v))) =
            monomial v (f.coeff v) := by
          intro v hv
          have hv_supp : v.support ⊆ Finset.univ.image Sum.inl := by
            intro z hz; rcases z with i | i
            · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
            · exact absurd (hf_no_inr v hv i) (Finsupp.mem_support_iff.mp hz)
          rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul,
            Finsupp.prod_of_support_subset v hv_supp _ (fun _ _ ↦ by simp),
            Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl_injective h), map_prod,
            monomial_eq, Finsupp.prod_of_support_subset v hv_supp _ (fun _ _ ↦ by simp),
            Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl_injective h),
            Algebra.smul_def, MvPolynomial.algebraMap_eq]
          exact congrArg (fun p : MvPolynomial (ι ⊕ ι) K ↦ C (f.coeff v) * p)
            (Finset.prod_congr rfl fun i _ ↦ by simp)
        have hf_eq_rename : rename (R := K) Sum.inl f₀ = f := by
          dsimp only [f₀]
          have has : f = ∑ v ∈ f.support, monomial v (f.coeff v) := f.as_sum
          conv_lhs => arg 2; arg 2; rw [has]
          rw [map_sum, map_sum]
          exact (Finset.sum_congr rfl fun v hv ↦ hterm_eq v hv).trans has.symm
        have hf₀0 : f₀ ≠ 0 := fun h ↦ hf0 (by rw [← hf_eq_rename, h, map_zero])
        have hf₀I : f₀ ∈ TauCeti.toricIdeal K a := by
          have hlin_fold : ∀ w : (ι ⊕ ι) →₀ ℕ,
              Finsupp.linearCombination ℕ a (w.mapDomain (Sum.elim id id)) =
                Finsupp.linearCombination ℕ (Sum.elim a a) w := fun w ↦ by
            induction w using Finsupp.induction_linear with
            | zero => simp
            | add x y ihx ihy => simp [Finsupp.mapDomain_add, map_add, ihx, ihy]
            | single z c => rcases z with i | i <;>
                simp [Finsupp.mapDomain_single, Finsupp.linearCombination_single]
          have hsub : TauCeti.toricIdeal K (Sum.elim a a) ≤
              Ideal.comap
                (aeval (R := K)
                  (fun z : ι ⊕ ι ↦ (X (Sum.elim id id z) : MvPolynomial ι K))).toRingHom
                (TauCeti.toricIdeal K a) := by
            rw [toricIdeal_eq_span, Ideal.span_le]; rintro _ ⟨u', v', huv', rfl⟩
            simp only [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              map_sub, aeval_monomial, Algebra.algebraMap_eq_smul_one, one_smul]
            have haev : ∀ w : (ι ⊕ ι) →₀ ℕ,
                (w.prod fun z k ↦ (X (Sum.elim id id z) : MvPolynomial ι K) ^ k) =
                  monomial (w.mapDomain (Sum.elim id id)) (1 : K) := fun w ↦ by
              induction w using Finsupp.induction_linear with
              | zero => simp
              | add x y ihx ihy =>
                rw [Finsupp.prod_add_index (by simp) (by intros; rw [pow_add]), ihx, ihy,
                  Finsupp.mapDomain_add, monomial_mul_monomial, one_mul]
              | single z c =>
                rw [Finsupp.prod_single_index (by simp), Finsupp.mapDomain_single,
                  X_pow_eq_monomial]
            rw [haev u', haev v', one_mul, one_mul]
            exact monomial_sub_monomial_mem_toricIdeal (R := K)
              ((hlin_fold u').trans (huv'.trans (hlin_fold v').symm))
          exact hsub hf
        obtain ⟨b, hbG, hb0, hble⟩ := (hG_iff.mp hG).2 f₀ hf₀I hf₀0
        refine ⟨rename (R := K) Sum.inl b,
          Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨b, Finset.mem_coe.mp hbG, rfl⟩)),
          fun h ↦ hb0 ((rename_injective Sum.inl Sum.inl_injective)
            (h.trans (map_zero _).symm)), ?_⟩
        rw [← hf_eq_rename, hdeg_inl b hb0, hdeg_inl f₀ hf₀0]
        intro z; rcases z with i | i
        · rw [mapDomain_apply_of_injective Sum.inl_injective,
            mapDomain_apply_of_injective Sum.inl_injective]; exact hble i
        · simp [Finsupp.mapDomain_of_notMem_range]
  · intro p hp; rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hp
    rcases hp with ⟨g, hgG, rfl⟩ | ⟨i, -, rfl⟩
    · intro hp0; have hg0 : g ≠ 0 := fun h ↦ hp0 (by rw [h, map_zero])
      calc (rename (R := K) Sum.inl g).totalDegree ≤ g.totalDegree :=
            totalDegree_rename_le Sum.inl g
        _ ≤ d := hdeg g hgG hg0
    · intro _; refine ((totalDegree_sub _ _).trans (max_le ?_ ?_)).trans hd <;>
        simp [totalDegree_X]

end Transfer

/-! ### 3. Rooted Cut Ideals, Equivalence with Unordered Bipartitions, and Isomorphism -/

section Rooted

/-- Vertex partitions `S : V → Bool` normalized by `S v₀ = false` at a chosen root `v₀ : V`. -/
def RootedPartition (V : Type*) (v₀ : V) : Type _ :=
  { S : V → Bool // S v₀ = false }

noncomputable instance {V : Type*} [Fintype V] (v₀ : V) : Fintype (RootedPartition V v₀) := by
  classical
  exact Subtype.fintype (fun S : V → Bool ↦ S v₀ = false)

/-- Equivalence between rooted partitions `RootedPartition V v₀` (normalized by `S v₀ = false`)
and unordered vertex bipartitions `VertexBipartition V`. -/
noncomputable def rootedPartitionEquivVertexBipartition {V : Type u} (v₀ : V) :
    RootedPartition V v₀ ≃ VertexBipartition V where
  toFun S := Quotient.mk (vertexBipartitionSetoid V) S.val
  invFun p := Quotient.liftOn p
    (fun S : V → Bool ↦ (⟨if S v₀ = false then S else fun v ↦ !S v, by
      by_cases h : S v₀ = false
      · simp [h]
      · have ht : S v₀ = true := Bool.eq_true_of_not_eq_false h
        simp [ht]⟩ : RootedPartition V v₀))
    (fun S₁ S₂ h ↦ by
      rcases h with rfl | rfl
      · rfl
      · apply Subtype.ext; funext w
        by_cases hS₂ : S₂ v₀ = false
        · simp [hS₂, Bool.not_not]
        · have ht : S₂ v₀ = true := Bool.eq_true_of_not_eq_false hS₂
          simp [ht])
  left_inv S := by
    apply Subtype.ext; funext w
    have hS : S.val v₀ = false := S.property
    change (if S.val v₀ = false then S.val else fun v ↦ !S.val v) w = S.val w
    simp [hS]
  right_inv p := by
    induction p using Quotient.ind with
    | _ S =>
      change Quotient.mk (vertexBipartitionSetoid V)
        (if S v₀ = false then S else fun v ↦ !S v) =
        Quotient.mk (vertexBipartitionSetoid V) S
      by_cases h : S v₀ = false
      · simp [h]
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
        exact Quotient.sound (Or.inr rfl)

@[simp] theorem rootedPartitionEquivVertexBipartition_apply {V : Type u} (v₀ : V)
    (S : RootedPartition V v₀) :
    rootedPartitionEquivVertexBipartition v₀ S =
      Quotient.mk (vertexBipartitionSetoid V) S.val :=
  rfl

variable {V : Type u} (G : SimpleGraph V)

/-- Cut exponent vector of a rooted vertex partition `S : RootedPartition V v₀`. -/
noncomputable def rootedCutExponent [Fintype G.edgeSet] (v₀ : V) (S : RootedPartition V v₀) :
    G.edgeSet →₀ ℕ :=
  G.cutExponent S.val

/-- Definitional expansion of `SimpleGraph.rootedCutExponent`. -/
theorem rootedCutExponent_def [Fintype G.edgeSet] (v₀ : V) (S : RootedPartition V v₀) :
    G.rootedCutExponent v₀ S = G.cutExponent S.val := rfl

/-- The height-1 toric ideal associated to `G.rootedCutExponent v₀`. -/
noncomputable def rootedHeightOneCutIdeal (K : Type*) [CommRing K] [Fintype G.edgeSet] (v₀ : V) :
    Ideal (MvPolynomial (RootedPartition V v₀) K) :=
  TauCeti.toricIdeal K fun S : RootedPartition V v₀ ↦
    (G.rootedCutExponent v₀ S, Finsupp.single () 1)

/-- Definitional expansion of `SimpleGraph.rootedHeightOneCutIdeal`. -/
theorem rootedHeightOneCutIdeal_def (K : Type*) [CommRing K] [Fintype G.edgeSet] (v₀ : V) :
    G.rootedHeightOneCutIdeal K v₀ =
      TauCeti.toricIdeal K fun S : RootedPartition V v₀ ↦
        (G.rootedCutExponent v₀ S, Finsupp.single () 1) := rfl

/-- When `G` has at least one edge, `G.cutIdeal K` is the image of `G.rootedHeightOneCutIdeal K v₀`
under renaming variables via `rootedPartitionEquivVertexBipartition v₀`. -/
theorem cutIdeal_eq_map_rename_rootedHeightOneCutIdeal
    (K : Type*) [CommRing K] [Fintype G.edgeSet] (hedge : G.edgeSet.Nonempty) (v₀ : V) :
    G.cutIdeal K =
      Ideal.map (MvPolynomial.rename (R := K) (rootedPartitionEquivVertexBipartition v₀))
        (G.rootedHeightOneCutIdeal K v₀) := by
  classical
  let e := rootedPartitionEquivVertexBipartition v₀
  have hcfg : ∀ S : RootedPartition V v₀,
      (G.bipartitionCutExponent (e S), Finsupp.single () 1) =
        (G.rootedCutExponent v₀ S, Finsupp.single () 1) := fun _ ↦ rfl
  have hlin : ∀ w : RootedPartition V v₀ →₀ ℕ,
      Finsupp.linearCombination ℕ
        (fun p : VertexBipartition V ↦ (G.bipartitionCutExponent p, Finsupp.single () 1))
        (w.mapDomain e) =
      Finsupp.linearCombination ℕ
        (fun S : RootedPartition V v₀ ↦ (G.rootedCutExponent v₀ S, Finsupp.single () 1)) w := by
    intro w; induction w using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => simp [Finsupp.mapDomain_add, map_add, ihx, ihy]
    | single S c => simp [Finsupp.mapDomain_single, Finsupp.linearCombination_single, hcfg]
  have hid_comp : (e : RootedPartition V v₀ → VertexBipartition V) ∘ e.symm = id :=
    funext e.apply_symm_apply
  rw [G.cutIdeal_eq_toricIdeal K hedge, G.rootedHeightOneCutIdeal_def K v₀, toricIdeal_eq_span,
    toricIdeal_eq_span, Ideal.map_span]
  congr 1; ext q; constructor
  · rintro ⟨u, v, huv, rfl⟩
    have hu_map : (u.mapDomain e.symm).mapDomain e = u := by
      rw [← Finsupp.mapDomain_comp, hid_comp, Finsupp.mapDomain_id]
    have hv_map : (v.mapDomain e.symm).mapDomain e = v := by
      rw [← Finsupp.mapDomain_comp, hid_comp, Finsupp.mapDomain_id]
    refine ⟨monomial (u.mapDomain e.symm) (1 : K) - monomial (v.mapDomain e.symm) 1,
      ⟨u.mapDomain e.symm, v.mapDomain e.symm, ?_, rfl⟩, ?_⟩
    · rw [← hlin, ← hlin, hu_map, hv_map, huv]
    · simp only [RingHom.coe_coe, map_sub, rename_monomial]
      change monomial ((u.mapDomain e.symm).mapDomain e) (1 : K) -
          monomial ((v.mapDomain e.symm).mapDomain e) 1 =
        monomial u 1 - monomial v 1
      rw [hu_map, hv_map]
  · rintro ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩
    refine ⟨u.mapDomain e, v.mapDomain e, by rw [hlin u, hlin v, huv], ?_⟩
    simp only [RingHom.coe_coe, map_sub, rename_monomial]
    rfl

/-- When `G` has at least one edge, `G.cutIdeal K` admits a quadratic Gröbner basis if and only if
`G.rootedHeightOneCutIdeal K v₀` does. -/
theorem hasQuadraticGroebnerBasis_cutIdeal_iff_rootedHeightOne
    {K : Type*} [Field K] [Fintype G.edgeSet] (hedge : G.edgeSet.Nonempty) (v₀ : V) :
    MonomialOrder.HasQuadraticGroebnerBasis K (G.cutIdeal K) ↔
      MonomialOrder.HasQuadraticGroebnerBasis K (G.rootedHeightOneCutIdeal K v₀) := by
  let e := rootedPartitionEquivVertexBipartition v₀
  rw [G.cutIdeal_eq_toricIdeal K hedge, G.rootedHeightOneCutIdeal_def K v₀]
  refine ⟨fun h ↦ hasQuadraticGroebnerBasis_toricIdeal_of_equiv e.symm (AddEquiv.refl _) ?_ h,
    fun h ↦ hasQuadraticGroebnerBasis_toricIdeal_of_equiv e (AddEquiv.refl _) ?_ h⟩
  · intro p
    have hp : G.bipartitionCutExponent (e (e.symm p)) = G.bipartitionCutExponent p := by
      rw [e.apply_symm_apply]
    change (G.bipartitionCutExponent (e (e.symm p)), Finsupp.single () 1) =
      (G.bipartitionCutExponent p, Finsupp.single () 1)
    rw [hp]
  · intro S; rfl

/-- When `G` has at least one edge, lifting a quadratic Gröbner basis from
`G.rootedHeightOneCutIdeal K v₀` yields a quadratic Gröbner basis for `G.cutIdeal K`. -/
theorem hasQuadraticGroebnerBasis_cutIdeal_of_rootedHeightOne
    {K : Type*} [Field K] [Fintype G.edgeSet] (hedge : G.edgeSet.Nonempty) (v₀ : V)
    (h0 : MonomialOrder.HasQuadraticGroebnerBasis K (G.rootedHeightOneCutIdeal K v₀)) :
    MonomialOrder.HasQuadraticGroebnerBasis K (G.cutIdeal K) :=
  (G.hasQuadraticGroebnerBasis_cutIdeal_iff_rootedHeightOne hedge v₀).mpr h0

/-- Changing the basepoint `v₀` preserves `HasQuadraticGroebnerBasis` for
`G.rootedHeightOneCutIdeal`. -/
theorem hasQuadraticGroebnerBasis_rootedHeightOneCutIdeal_iff
    {K : Type*} [Field K] [Fintype G.edgeSet] (v₀ v₁ : V) :
    MonomialOrder.HasQuadraticGroebnerBasis K (G.rootedHeightOneCutIdeal K v₀) ↔
      MonomialOrder.HasQuadraticGroebnerBasis K (G.rootedHeightOneCutIdeal K v₁) := by
  let e : RootedPartition V v₀ ≃ RootedPartition V v₁ :=
    (rootedPartitionEquivVertexBipartition v₀).trans
      (rootedPartitionEquivVertexBipartition v₁).symm
  have ha : ∀ S : RootedPartition V v₀,
      (G.rootedCutExponent v₁ (e S), Finsupp.single () 1) =
        (G.rootedCutExponent v₀ S, Finsupp.single () 1) := fun S ↦ by
    have h0 : rootedPartitionEquivVertexBipartition v₁ (e S) =
        rootedPartitionEquivVertexBipartition v₀ S :=
      (rootedPartitionEquivVertexBipartition v₁).apply_symm_apply
        (rootedPartitionEquivVertexBipartition v₀ S)
    have h1 : G.rootedCutExponent v₁ (e S) = G.rootedCutExponent v₀ S :=
      congrArg G.bipartitionCutExponent h0
    exact Prod.ext h1 rfl
  exact ⟨fun h ↦ hasQuadraticGroebnerBasis_toricIdeal_of_equiv e (AddEquiv.refl _) ha h,
    fun h ↦ hasQuadraticGroebnerBasis_toricIdeal_of_equiv e.symm (AddEquiv.refl _)
      (fun S ↦ (ha (e.symm S)).symm.trans (by simp)) h⟩

private def edgeSetEquiv {V' : Type*} {G' : SimpleGraph V'} (iso : G ≃g G') :
    G.edgeSet ≃ G'.edgeSet where
  toFun e := ⟨Sym2.map iso e.val, by
    obtain ⟨e_val, he⟩ := e
    induction e_val using Sym2.ind with | _ x y => exact iso.map_rel_iff.mpr he⟩
  invFun e := ⟨Sym2.map iso.symm e.val, by
    obtain ⟨e_val, he⟩ := e
    induction e_val using Sym2.ind with | _ x y => exact iso.symm.map_rel_iff.mpr he⟩
  left_inv e := Subtype.ext (by
    obtain ⟨e_val, _⟩ := e; induction e_val using Sym2.ind with | _ x y => simp)
  right_inv e := Subtype.ext (by
    obtain ⟨e_val, _⟩ := e; induction e_val using Sym2.ind with | _ x y => simp)

/-- Invariance of `MonomialOrder.HasQuadraticGroebnerBasis K (G.cutIdeal K)` under graph
isomorphism across arbitrary vertex universes. -/
theorem hasQuadraticGroebnerBasis_cutIdeal_iso_iff
    {V' : Type*} {G' : SimpleGraph V'} (iso : G ≃g G')
    (K : Type*) [Field K] [Fintype G.edgeSet] [Fintype G'.edgeSet] :
    MonomialOrder.HasQuadraticGroebnerBasis K (G.cutIdeal K) ↔
      MonomialOrder.HasQuadraticGroebnerBasis K (G'.cutIdeal K) := by
  classical
  let ePart : VertexBipartition V ≃ VertexBipartition V' :=
    { toFun := Quotient.map (fun S v' ↦ S (iso.symm v')) fun S₁ S₂ h ↦ by
        rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      invFun := Quotient.map (fun S' v ↦ S' (iso v)) fun S₁' S₂' h ↦ by
        rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      left_inv := fun p ↦ by
        induction p using Quotient.ind with
        | _ S =>
          apply Quotient.sound; left; funext x; simp
      right_inv := fun p' ↦ by
        induction p' using Quotient.ind with
        | _ S' =>
          apply Quotient.sound; left; funext x'; simp }
  let eMon : ((G.edgeSet →₀ ℕ) × (G.edgeSet →₀ ℕ)) ≃+
      ((G'.edgeSet →₀ ℕ) × (G'.edgeSet →₀ ℕ)) :=
    AddEquiv.prodCongr (Finsupp.domCongr (G.edgeSetEquiv iso))
      (Finsupp.domCongr (G.edgeSetEquiv iso))
  have hcut : ∀ p : VertexBipartition V,
      G'.bipartitionCutExponent (ePart p) =
        Finsupp.domCongr (G.edgeSetEquiv iso) (G.bipartitionCutExponent p) := by
    intro p
    induction p using Quotient.ind with
    | _ S =>
      ext e'; obtain ⟨e_val, he'⟩ := e'
      induction e_val using Sym2.ind with
      | _ x' y' =>
        change (if S (iso.symm x') = S (iso.symm y') then 0 else 1) =
          (Finsupp.domCongr (G.edgeSetEquiv iso) (G.cutExponent S)) ⟨s(x', y'), he'⟩
        rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, cutExponent_apply]
        rfl
  have ha : ∀ p : VertexBipartition V,
      cutPairVector G' (ePart p) = eMon (cutPairVector G p) := by
    intro p
    refine Prod.ext (hcut p) (Finsupp.ext fun e' ↦ ?_)
    have hinv : G'.bipartitionCutExponent (ePart p) e' =
        G.bipartitionCutExponent p ((G.edgeSetEquiv iso).symm e') := by
      rw [hcut p, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
    change 1 - G'.bipartitionCutExponent (ePart p) e' =
      (Finsupp.domCongr (G.edgeSetEquiv iso)
        (Finsupp.equivFunOnFinite.symm fun e ↦ 1 - G.bipartitionCutExponent p e)) e'
    rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
    change 1 - G'.bipartitionCutExponent (ePart p) e' =
      1 - G.bipartitionCutExponent p ((G.edgeSetEquiv iso).symm e')
    rw [hinv]
  rw [G.cutIdeal_eq_toricIdeal_pair_aux K, G'.cutIdeal_eq_toricIdeal_pair_aux K]
  exact ⟨fun h ↦ hasQuadraticGroebnerBasis_toricIdeal_of_equiv ePart eMon ha h,
    fun h ↦ hasQuadraticGroebnerBasis_toricIdeal_of_equiv ePart.symm eMon.symm
      (fun p' ↦ by have h1 := congrArg eMon.symm (ha (ePart.symm p')); simpa using h1.symm) h⟩

/-- Invariance of `MonomialOrder.HasQuadraticGroebnerBasis` for `rootedHeightOneCutIdeal`
under graph isomorphism. -/
theorem hasQuadraticGroebnerBasis_rootedHeightOneCutIdeal_iso
    {V' : Type*} {G' : SimpleGraph V'} (iso : G ≃g G')
    (K : Type*) [Field K] [Fintype G.edgeSet] [Fintype G'.edgeSet] (v₀ : V) :
    MonomialOrder.HasQuadraticGroebnerBasis K (G.rootedHeightOneCutIdeal K v₀) ↔
      MonomialOrder.HasQuadraticGroebnerBasis K (G'.rootedHeightOneCutIdeal K (iso v₀)) := by
  classical
  let ePart : RootedPartition V v₀ ≃ RootedPartition V' (iso v₀) :=
    { toFun := fun S ↦ ⟨S.val ∘ iso.symm, by simp [S.property]⟩
      invFun := fun S' ↦ ⟨S'.val ∘ iso, by simpa using S'.property⟩
      left_inv := fun S ↦ Subtype.ext (funext fun x ↦ by simp)
      right_inv := fun S' ↦ Subtype.ext (funext fun x' ↦ by simp) }
  let eMon : ((G.edgeSet →₀ ℕ) × (Unit →₀ ℕ)) ≃+ ((G'.edgeSet →₀ ℕ) × (Unit →₀ ℕ)) :=
    AddEquiv.prodCongr (Finsupp.domCongr (G.edgeSetEquiv iso)) (AddEquiv.refl _)
  have ha : ∀ S : RootedPartition V v₀,
      (G'.rootedCutExponent (iso v₀) (ePart S), Finsupp.single () 1) =
        eMon (G.rootedCutExponent v₀ S, Finsupp.single () 1) := by
    intro S; refine Prod.ext (Finsupp.ext fun e' ↦ ?_) rfl
    obtain ⟨e_val, he'⟩ := e'; induction e_val using Sym2.ind with
    | _ x' y' =>
      change (if S.val (iso.symm x') = S.val (iso.symm y') then 0 else 1) =
        (Finsupp.domCongr (G.edgeSetEquiv iso) (G.rootedCutExponent v₀ S)) ⟨s(x', y'), he'⟩
      rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
        rootedCutExponent, cutExponent_apply]
      rfl
  have ha' : ∀ S' : RootedPartition V' (iso v₀),
      (G.rootedCutExponent v₀ (ePart.symm S'), Finsupp.single () 1) =
        eMon.symm (G'.rootedCutExponent (iso v₀) S', Finsupp.single () 1) := by
    intro S'; apply eMon.injective; have h1 := ha (ePart.symm S')
    simpa only [ePart.apply_symm_apply, eMon.apply_symm_apply] using h1.symm
  exact ⟨fun h ↦ hasQuadraticGroebnerBasis_toricIdeal_of_equiv ePart eMon ha h,
    fun h ↦ hasQuadraticGroebnerBasis_toricIdeal_of_equiv ePart.symm eMon.symm ha' h⟩

end Rooted

end SimpleGraph
