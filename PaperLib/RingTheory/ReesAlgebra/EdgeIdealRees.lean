/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.EvenCircuit
public import PaperLib.RingTheory.ReesAlgebra.JacobianDual
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Basic

/-!
# Toric and Rees Defining Ideals of Graph Edge Ideals

This module develops the binomial and linear-syzygy presentation theory of toric and Rees defining
ideals of graph edge ideals `G.edgeIdeal k` over an arbitrary commutative ring `k` and simple graph
`G : SimpleGraph V`:

1. **Edge exponent vectors, edge monomials, toric ideals, and Rees defining ideals**:
   `SimpleGraph.edgeSym2Exponent`, `SimpleGraph.edgeSym2Monomial`, `SimpleGraph.edgeExponent`,
   the canonical identification `SimpleGraph.span_range_edgeSym2Monomial_eq_edgeIdeal` with
   `SimpleGraph.edgeIdeal`, `SimpleGraph.edgeToricHom`, `SimpleGraph.edgeToricIdeal` (defined via
   `TauCeti.toricIdeal k G.edgeExponent`), `SimpleGraph.edgeReesHom` (defined via
   `reesAlgebra.mvPolynomialSumEval`), `SimpleGraph.edgeReesDefiningIdeal`, the quotient
   presentation `SimpleGraph.quotientEdgeReesDefiningIdealEquiv`, and the contraction identity
   `SimpleGraph.comap_rename_inr_edgeReesDefiningIdeal`.
2. **Even closed walk binomials and linear Taylor syzygy ideals**:
   `SimpleGraph.EvenClosedWalk.oddMonomial`, `SimpleGraph.EvenClosedWalk.evenMonomial`,
   `SimpleGraph.EvenClosedWalk.binomial`, `SimpleGraph.EvenClosedWalk.reesBinomial`,
   `SimpleGraph.evenWalkBinomialIdeal`, `SimpleGraph.primitiveEvenWalkBinomialIdeal`,
   `SimpleGraph.adjacentEdgeSyzygy`, `SimpleGraph.adjacentEdgeSyzygyIdeal`,
   `SimpleGraph.taylorSyzygy`, `SimpleGraph.taylorSyzygyIdeal`, walk-symmetry identities,
   telescoping colon-ideal membership, and walk-splicing reduction to primitive walks of half-length
   `t ≥ 2` (with Villarreal's full presentation theorems proved in
   `PaperLib.RingTheory.ReesAlgebra.Villarreal`).

## Main declarations

* `SimpleGraph.edgeSym2Exponent`, `SimpleGraph.edgeSym2Monomial`, `SimpleGraph.edgeExponent`,
  `SimpleGraph.span_range_edgeSym2Monomial_eq_edgeIdeal`, `SimpleGraph.edgeToricHom`,
  `SimpleGraph.edgeToricIdeal`, `SimpleGraph.edgeReesHom`, `SimpleGraph.edgeReesDefiningIdeal`,
  `SimpleGraph.quotientEdgeReesDefiningIdealEquiv`,
  `SimpleGraph.comap_rename_inr_edgeReesDefiningIdeal`.
* `SimpleGraph.EvenClosedWalk.oddMonomial`, `SimpleGraph.EvenClosedWalk.evenMonomial`,
  `SimpleGraph.EvenClosedWalk.binomial`, `SimpleGraph.EvenClosedWalk.reesBinomial`,
  `SimpleGraph.evenWalkBinomialIdeal`, `SimpleGraph.primitiveEvenWalkBinomialIdeal`,
  `SimpleGraph.adjacentEdgeSyzygy`, `SimpleGraph.adjacentEdgeSyzygyIdeal`,
  `SimpleGraph.taylorSyzygy`, `SimpleGraph.taylorSyzygyIdeal`,
  `SimpleGraph.EvenClosedWalk.prod_X_mul_reesBinomial_mem_adjacentEdgeSyzygyIdeal`,
  `SimpleGraph.evenWalkBinomialIdeal_eq_primitiveEvenWalkBinomialIdeal`.
-/

@[expose] public section

open Finset MvPolynomial Polynomial reesAlgebra

namespace SimpleGraph

variable {V : Type*}

/-! ### Edge exponents, toric ideals, and Rees defining ideals -/

section EdgeToricAndReesIdeals

/-- Vertex-incidence exponent vector `single u 1 + single v 1 : V →₀ ℕ` of `e : Sym2 V`. -/
noncomputable def edgeSym2Exponent (e : Sym2 V) : V →₀ ℕ :=
  Sym2.lift ⟨fun u v ↦ Finsupp.single u 1 + Finsupp.single v 1, fun _ _ ↦ add_comm _ _⟩ e

theorem edgeSym2Exponent_def (e : Sym2 V) :
    edgeSym2Exponent e =
      Sym2.lift ⟨fun u v ↦ Finsupp.single u 1 + Finsupp.single v 1, fun _ _ ↦ add_comm _ _⟩ e := rfl

@[simp, grind =]
theorem edgeSym2Exponent_mk (u v : V) :
    edgeSym2Exponent s(u, v) = Finsupp.single u 1 + Finsupp.single v 1 := rfl

/-- The coordinate sum of `edgeSym2Exponent e` is `2`. -/
@[simp]
theorem sum_edgeSym2Exponent (e : Sym2 V) :
    (edgeSym2Exponent e).sum (fun _ n ↦ n) = 2 := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeSym2Exponent_mk, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]

theorem edgeSym2Exponent_pos_iff {e : Sym2 V} {v : V} :
    0 < edgeSym2Exponent e v ↔ v ∈ e := by
  classical
  induction e using Sym2.ind with
  | _ x y =>
    simp only [edgeSym2Exponent_mk, add_apply, Finsupp.single_apply, Sym2.mem_iff]
    by_cases hvx : x = v <;> by_cases hvy : y = v <;> simp [hvx, hvy, Ne.symm]

/-- Quadratic edge monomial `X u * X v : MvPolynomial V k` of `e = s(u, v) : Sym2 V`. -/
noncomputable def edgeSym2Monomial (k : Type*) [CommRing k] (e : Sym2 V) : MvPolynomial V k :=
  Sym2.lift ⟨fun u v ↦ MvPolynomial.X u * MvPolynomial.X v, fun _ _ ↦ mul_comm _ _⟩ e

theorem edgeSym2Monomial_def (k : Type*) [CommRing k] (e : Sym2 V) :
    edgeSym2Monomial k e =
      Sym2.lift ⟨fun u v ↦ MvPolynomial.X u * MvPolynomial.X v, fun _ _ ↦ mul_comm _ _⟩ e := rfl

@[simp, grind =]
theorem edgeSym2Monomial_mk (k : Type*) [CommRing k] (u v : V) :
    edgeSym2Monomial k s(u, v) = MvPolynomial.X u * MvPolynomial.X v := rfl

@[simp]
theorem monomial_edgeSym2Exponent (k : Type*) [CommRing k] (e : Sym2 V) :
    MvPolynomial.monomial (edgeSym2Exponent e) (1 : k) = edgeSym2Monomial k e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeSym2Exponent_mk, edgeSym2Monomial_mk, MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one]

/-- Vertex-incidence exponent vector of an edge `e : G.edgeSet`. -/
noncomputable def edgeExponent (G : SimpleGraph V) (e : G.edgeSet) : V →₀ ℕ :=
  edgeSym2Exponent e.val

theorem edgeExponent_def (G : SimpleGraph V) (e : G.edgeSet) :
    G.edgeExponent e = edgeSym2Exponent e.val := rfl

@[simp, grind =]
theorem edgeExponent_apply (G : SimpleGraph V) (e : G.edgeSet) :
    G.edgeExponent e = edgeSym2Exponent e.val := rfl

@[simp, grind =]
theorem edgeExponent_mk (G : SimpleGraph V) (u v : V) (h : s(u, v) ∈ G.edgeSet) :
    G.edgeExponent ⟨s(u, v), h⟩ = Finsupp.single u 1 + Finsupp.single v 1 := rfl

theorem monomial_edgeExponent (k : Type*) [CommRing k] (G : SimpleGraph V) (e : G.edgeSet) :
    MvPolynomial.monomial (G.edgeExponent e) (1 : k) = edgeSym2Monomial k e.val :=
  monomial_edgeSym2Exponent k e.val

/-- Every edge monomial `edgeSym2Monomial k e.1` belongs to `G.edgeIdeal k`. -/
theorem edgeSym2Monomial_mem_edgeIdeal (k : Type*) [CommRing k] (G : SimpleGraph V)
    (e : G.edgeSet) :
    edgeSym2Monomial k e.val ∈ G.edgeIdeal k := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeSym2Monomial_mk, G.edgeIdeal_def (R := k)]
    exact Ideal.subset_span ⟨u, v, G.mem_edgeSet.mp he, rfl⟩

/-- `G.edgeIdeal k` is spanned by the range of `e ↦ edgeSym2Monomial k e.1`. -/
theorem span_range_edgeSym2Monomial_eq_edgeIdeal (k : Type*) [CommRing k] (G : SimpleGraph V) :
    Ideal.span (Set.range fun e : G.edgeSet ↦ edgeSym2Monomial k e.val) = G.edgeIdeal k := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨e, rfl⟩
    exact edgeSym2Monomial_mem_edgeIdeal k G e
  · rw [G.edgeIdeal_def (R := k), Ideal.span_le]
    rintro _ ⟨u, v, huv, rfl⟩
    exact Ideal.subset_span ⟨⟨s(u, v), G.mem_edgeSet.mpr huv⟩, rfl⟩

/-- The edge toric `k`-algebra homomorphism `π_G : MvPolynomial G.edgeSet k →ₐ[k] MvPolynomial V k`
sending `X e` to `edgeSym2Monomial k e.1`. -/
noncomputable def edgeToricHom (k : Type*) [CommRing k] (G : SimpleGraph V) :
    MvPolynomial G.edgeSet k →ₐ[k] MvPolynomial V k :=
  MvPolynomial.aeval fun e : G.edgeSet ↦ edgeSym2Monomial k e.val

theorem edgeToricHom_def (k : Type*) [CommRing k] (G : SimpleGraph V) :
    G.edgeToricHom k = MvPolynomial.aeval fun e : G.edgeSet ↦ edgeSym2Monomial k e.val := rfl

@[simp, grind =]
theorem edgeToricHom_X (k : Type*) [CommRing k] (G : SimpleGraph V) (e : G.edgeSet) :
    G.edgeToricHom k (MvPolynomial.X e) = edgeSym2Monomial k e.val :=
  MvPolynomial.aeval_X _ e

@[simp]
theorem edgeToricHom_monomial (k : Type*) [CommRing k] (G : SimpleGraph V)
    (β : G.edgeSet →₀ ℕ) (c : k) :
    G.edgeToricHom k (MvPolynomial.monomial β c) =
      MvPolynomial.monomial (Finsupp.linearCombination ℕ G.edgeExponent β) c := by
  have heq : (fun e : G.edgeSet ↦ edgeSym2Monomial k e.val) =
      fun e : G.edgeSet ↦ AddMonoidAlgebra.single (G.edgeExponent e) (1 : k) := by
    funext e
    exact (monomial_edgeExponent k G e).symm
  change MvPolynomial.aeval (fun e : G.edgeSet ↦ edgeSym2Monomial k e.val)
      (MvPolynomial.monomial β c) = _
  rw [heq]
  exact TauCeti.aeval_single_monomial (R := k) G.edgeExponent β c

/-- The edge toric ideal `K(G) ⊆ MvPolynomial G.edgeSet k`, defined via `TauCeti.toricIdeal`. -/
noncomputable def edgeToricIdeal (k : Type*) [CommRing k] (G : SimpleGraph V) :
    Ideal (MvPolynomial G.edgeSet k) :=
  TauCeti.toricIdeal k G.edgeExponent

theorem edgeToricIdeal_def (k : Type*) [CommRing k] (G : SimpleGraph V) :
    G.edgeToricIdeal k = TauCeti.toricIdeal k G.edgeExponent := rfl

theorem edgeToricIdeal_eq_ker_edgeToricHom (k : Type*) [CommRing k] (G : SimpleGraph V) :
    G.edgeToricIdeal k = RingHom.ker (RingHomClass.toRingHom (G.edgeToricHom k)) := by
  rw [edgeToricIdeal_def, TauCeti.toricIdeal_eq_ker_aeval_monomial]
  have hfun : (fun e : G.edgeSet ↦ MvPolynomial.monomial (G.edgeExponent e) (1 : k)) =
      fun e : G.edgeSet ↦ edgeSym2Monomial k e.val :=
    funext fun e ↦ monomial_edgeExponent k G e
  rw [edgeToricHom_def, hfun]

@[simp, grind =]
theorem mem_edgeToricIdeal_iff {k : Type*} [CommRing k] {G : SimpleGraph V}
    {p : MvPolynomial G.edgeSet k} :
    p ∈ G.edgeToricIdeal k ↔ G.edgeToricHom k p = 0 := by
  rw [edgeToricIdeal_eq_ker_edgeToricHom, RingHom.mem_ker, RingHom.coe_coe]

/-- The flattened Rees presentation homomorphism
`Ψ_G : MvPolynomial (V ⊕ G.edgeSet) k →ₐ[k] reesAlgebra (G.edgeIdeal k)`. -/
noncomputable def edgeReesHom (k : Type*) [CommRing k] (G : SimpleGraph V) :
    MvPolynomial (V ⊕ G.edgeSet) k →ₐ[k] reesAlgebra (G.edgeIdeal k) :=
  reesAlgebra.mvPolynomialSumEval (fun e : G.edgeSet ↦ edgeSym2Monomial k e.val)
    (edgeSym2Monomial_mem_edgeIdeal k G)

theorem edgeReesHom_def (k : Type*) [CommRing k] (G : SimpleGraph V) :
    G.edgeReesHom k =
      reesAlgebra.mvPolynomialSumEval (fun e : G.edgeSet ↦ edgeSym2Monomial k e.val)
        (edgeSym2Monomial_mem_edgeIdeal k G) := rfl

@[simp, grind =]
theorem edgeReesHom_X_inl (k : Type*) [CommRing k] (G : SimpleGraph V) (v : V) :
    G.edgeReesHom k (MvPolynomial.X (Sum.inl v)) =
      algebraMap (MvPolynomial V k) (reesAlgebra (G.edgeIdeal k)) (MvPolynomial.X v) :=
  reesAlgebra.mvPolynomialSumEval_X_inl _ _ v

@[simp, grind =]
theorem edgeReesHom_X_inr (k : Type*) [CommRing k] (G : SimpleGraph V) (e : G.edgeSet) :
    G.edgeReesHom k (MvPolynomial.X (Sum.inr e)) =
      reesAlgebra.monomialDegreeOne (edgeSym2Monomial_mem_edgeIdeal k G e) :=
  reesAlgebra.mvPolynomialSumEval_X_inr _ _ e

@[simp, grind =]
theorem edgeReesHom_rename_inl (k : Type*) [CommRing k] (G : SimpleGraph V)
    (p : MvPolynomial V k) :
    G.edgeReesHom k (MvPolynomial.rename Sum.inl p) =
      algebraMap (MvPolynomial V k) (reesAlgebra (G.edgeIdeal k)) p :=
  reesAlgebra.mvPolynomialSumEval_rename_inl _ _ p

/-- The flattened Rees defining ideal `J(G) = ker(Ψ_G)` of `G.edgeIdeal k`. -/
noncomputable def edgeReesDefiningIdeal (k : Type*) [CommRing k] (G : SimpleGraph V) :
    Ideal (MvPolynomial (V ⊕ G.edgeSet) k) :=
  RingHom.ker (RingHomClass.toRingHom (G.edgeReesHom k))

theorem edgeReesDefiningIdeal_def (k : Type*) [CommRing k] (G : SimpleGraph V) :
    G.edgeReesDefiningIdeal k = RingHom.ker (RingHomClass.toRingHom (G.edgeReesHom k)) := rfl

@[simp, grind =]
theorem mem_edgeReesDefiningIdeal_iff {k : Type*} [CommRing k] {G : SimpleGraph V}
    {P : MvPolynomial (V ⊕ G.edgeSet) k} :
    P ∈ G.edgeReesDefiningIdeal k ↔ G.edgeReesHom k P = 0 :=
  Iff.rfl

/-- Canonical `k`-algebra isomorphism
`MvPolynomial (V ⊕ G.edgeSet) k ⧸ G.edgeReesDefiningIdeal k ≃ₐ[k] reesAlgebra (G.edgeIdeal k)`. -/
noncomputable def quotientEdgeReesDefiningIdealEquiv (k : Type*) [CommRing k] (G : SimpleGraph V) :
    (MvPolynomial (V ⊕ G.edgeSet) k ⧸ G.edgeReesDefiningIdeal k) ≃ₐ[k]
      reesAlgebra (G.edgeIdeal k) :=
  reesAlgebra.quotientKerMvPolynomialSumEvalEquiv (edgeSym2Monomial_mem_edgeIdeal k G)
    (span_range_edgeSym2Monomial_eq_edgeIdeal k G)

@[simp]
theorem quotientEdgeReesDefiningIdealEquiv_mk (k : Type*) [CommRing k] (G : SimpleGraph V)
    (P : MvPolynomial (V ⊕ G.edgeSet) k) :
    G.quotientEdgeReesDefiningIdealEquiv k (Ideal.Quotient.mk _ P) = G.edgeReesHom k P :=
  reesAlgebra.quotientKerMvPolynomialSumEvalEquiv_mk (edgeSym2Monomial_mem_edgeIdeal k G)
    (span_range_edgeSym2Monomial_eq_edgeIdeal k G) P

private lemma coe_edgeReesHom_monomial_split (k : Type*) [CommRing k] (G : SimpleGraph V)
    (a : V →₀ ℕ) (β : G.edgeSet →₀ ℕ) (c : k) :
    (G.edgeReesHom k
      (MvPolynomial.rename Sum.inl (MvPolynomial.monomial a c) *
        MvPolynomial.rename Sum.inr (MvPolynomial.monomial β 1)) :
      (MvPolynomial V k)[X]) =
      Polynomial.monomial (β.sum fun _ n ↦ n)
        (MvPolynomial.monomial (a + Finsupp.linearCombination ℕ G.edgeExponent β) c) := by
  have hβ : ∀ b : G.edgeSet →₀ ℕ,
      (G.edgeReesHom k (MvPolynomial.rename Sum.inr (MvPolynomial.monomial b 1)) :
        (MvPolynomial V k)[X]) =
      Polynomial.monomial (b.sum fun _ n ↦ n)
        (MvPolynomial.monomial (Finsupp.linearCombination ℕ G.edgeExponent b) 1) := by
    intro b
    induction b using Finsupp.induction with
    | zero => simp
    | single_add e n f he hn ih =>
      have hmul : MvPolynomial.monomial (Finsupp.single e n + f) (1 : k) =
          MvPolynomial.X e ^ n * MvPolynomial.monomial f 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      have hpow : ∀ m : ℕ, (MvPolynomial.monomial (G.edgeExponent e) (1 : k)) ^ m =
          MvPolynomial.monomial (m • G.edgeExponent e) (1 : k) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ, ihm, MvPolynomial.monomial_mul_monomial, mul_one, succ_nsmul]
      rw [hmul, map_mul, map_pow, MvPolynomial.rename_X, map_mul, map_pow, edgeReesHom_X_inr,
        Subalgebra.coe_mul, Subalgebra.coe_pow, reesAlgebra.coe_monomialDegreeOne, ih,
        ← monomial_edgeExponent, Polynomial.monomial_pow, Polynomial.monomial_mul_monomial,
        hpow n, MvPolynomial.monomial_mul_monomial, one_mul,
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, one_mul, map_add, Finsupp.linearCombination_single]
  rw [map_mul, edgeReesHom_rename_inl, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
    Polynomial.algebraMap_eq, hβ β, ← Polynomial.monomial_zero_left,
    Polynomial.monomial_mul_monomial, zero_add, MvPolynomial.monomial_mul_monomial, mul_one]

private lemma sum_linearCombination_edgeExponent {G : SimpleGraph V} (β : G.edgeSet →₀ ℕ) :
    (Finsupp.linearCombination ℕ G.edgeExponent β).sum (fun _ n ↦ n) =
      2 * (β.sum fun _ n ↦ n) := by
  induction β using Finsupp.induction with
  | zero => simp
  | single_add e m f he hm ih =>
    rw [map_add, Finsupp.linearCombination_single,
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, ih, mul_add]
    have hsmul : (m • G.edgeExponent e).sum (fun _ n ↦ n) = 2 * m := by
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ u v =>
        change (m • (Finsupp.single u 1 + Finsupp.single v 1)).sum (fun _ n ↦ n) = 2 * m
        rw [smul_add, Finsupp.smul_single', Finsupp.smul_single', mul_one,
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, two_mul]
    rw [hsmul]

/-- **Contraction identity**: pulling back `G.edgeReesDefiningIdeal k` along `rename Sum.inr`
recovers `G.edgeToricIdeal k`. -/
theorem comap_rename_inr_edgeReesDefiningIdeal (k : Type*) [CommRing k] (G : SimpleGraph V) :
    (G.edgeReesDefiningIdeal k).comap
      (MvPolynomial.rename (R := k) (Sum.inr : G.edgeSet → V ⊕ G.edgeSet)) =
      G.edgeToricIdeal k := by
  classical
  ext p
  rw [Ideal.mem_comap, RingHom.coe_coe, mem_edgeReesDefiningIdeal_iff, mem_edgeToricIdeal_iff]
  have hp : p = ∑ β ∈ p.support, MvPolynomial.monomial β (p.coeff β) := p.as_sum
  have hsplit : ∀ β : G.edgeSet →₀ ℕ, ∀ c : k,
      MvPolynomial.rename (Sum.inr : G.edgeSet → V ⊕ G.edgeSet) (MvPolynomial.monomial β c) =
        MvPolynomial.rename Sum.inl (MvPolynomial.monomial (0 : V →₀ ℕ) c) *
          MvPolynomial.rename Sum.inr (MvPolynomial.monomial β 1) := by
    intro β c
    rw [MvPolynomial.monomial_zero', MvPolynomial.rename_C, ← MvPolynomial.rename_C Sum.inr,
      ← map_mul, MvPolynomial.C_mul_monomial, mul_one]
  constructor
  · intro h0
    have hval : Polynomial.evalRingHom (1 : MvPolynomial V k)
        (G.edgeReesHom k (MvPolynomial.rename Sum.inr p) : (MvPolynomial V k)[X]) = 0 := by
      rw [h0, ZeroMemClass.coe_zero, map_zero]
    rw [hp, map_sum, map_sum] at hval
    have hcoe : ((∑ x ∈ p.support,
        G.edgeReesHom k (MvPolynomial.rename Sum.inr (MvPolynomial.monomial x (p.coeff x))) :
        reesAlgebra (G.edgeIdeal k)) : (MvPolynomial V k)[X]) =
        ∑ x ∈ p.support,
          (G.edgeReesHom k (MvPolynomial.rename Sum.inr (MvPolynomial.monomial x (p.coeff x))) :
            (MvPolynomial V k)[X]) :=
      map_sum (reesAlgebra (G.edgeIdeal k)).val _ _
    rw [hcoe, map_sum] at hval
    rw [hp, map_sum]
    rw [← hval]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hsplit β (p.coeff β), coe_edgeReesHom_monomial_split, zero_add, edgeToricHom_monomial,
      Polynomial.coe_evalRingHom, Polynomial.eval_monomial, one_pow, mul_one]
  · intro htoric
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, hp, map_sum, map_sum]
    have hcoe : ((∑ x ∈ p.support,
        G.edgeReesHom k (MvPolynomial.rename Sum.inr (MvPolynomial.monomial x (p.coeff x))) :
        reesAlgebra (G.edgeIdeal k)) : (MvPolynomial V k)[X]) =
        ∑ x ∈ p.support,
          (G.edgeReesHom k (MvPolynomial.rename Sum.inr (MvPolynomial.monomial x (p.coeff x))) :
            (MvPolynomial V k)[X]) :=
      map_sum (reesAlgebra (G.edgeIdeal k)).val _ _
    rw [hcoe]
    have hterm : ∀ β ∈ p.support,
        (G.edgeReesHom k (MvPolynomial.rename Sum.inr (MvPolynomial.monomial β (p.coeff β))) :
          (MvPolynomial V k)[X]) =
          Polynomial.monomial (β.sum fun _ n ↦ n)
            (MvPolynomial.monomial (Finsupp.linearCombination ℕ G.edgeExponent β) (p.coeff β)) := by
      intro β _
      rw [hsplit β (p.coeff β), coe_edgeReesHom_monomial_split, zero_add]
    rw [Finset.sum_congr rfl hterm]
    refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun d ↦ ?_)
    change (Polynomial.lcoeff (MvPolynomial V k) d) _ = (Polynomial.lcoeff (MvPolynomial V k) d) 0
    rw [map_sum, map_zero]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    ext m
    rw [MvPolynomial.coeff_sum]
    simp only [AddMonoidAlgebra.coeff_zero, zero_apply]
    by_cases hdm : m.sum (fun _ n ↦ n) = 2 * d
    · have htoric_m : (G.edgeToricHom k p).coeff m = 0 := by rw [htoric]; simp
      rw [hp, map_sum, MvPolynomial.coeff_sum] at htoric_m
      simp only [edgeToricHom_monomial, MvPolynomial.coeff_monomial] at htoric_m
      rw [← htoric_m]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      by_cases hm : m = Finsupp.linearCombination ℕ G.edgeExponent β
      · have hd : (β.sum fun _ n ↦ n) = d := by
          have hs := sum_linearCombination_edgeExponent β
          rw [← hm, hdm] at hs; omega
        simp [hd]
      · by_cases hd : (β.sum fun _ n ↦ n) = d <;> simp [hm, hd]
    · refine Finset.sum_eq_zero fun β _ ↦ ?_
      by_cases hd : (β.sum fun _ n ↦ n) = d
      · have hne : m ≠ Finsupp.linearCombination ℕ G.edgeExponent β := fun hm ↦
          hdm (by rw [hm, sum_linearCombination_edgeExponent, hd])
        simp [hd, hne]
      · simp [hd]

theorem rename_inr_mem_edgeReesDefiningIdeal_iff {k : Type*} [CommRing k] {G : SimpleGraph V}
    {p : MvPolynomial G.edgeSet k} :
    MvPolynomial.rename Sum.inr p ∈ G.edgeReesDefiningIdeal k ↔ p ∈ G.edgeToricIdeal k := by
  rw [← comap_rename_inr_edgeReesDefiningIdeal k G, Ideal.mem_comap, RingHom.coe_coe]

end EdgeToricAndReesIdeals

/-! ### Even closed walk binomials and linear Taylor syzygies -/

namespace EvenClosedWalk

section WalkBinomials

variable {G : SimpleGraph V} {t : ℕ}

/-- Odd-indexed edge monomial `∏ i, X (W.oddEdgeElem i)` in `MvPolynomial G.edgeSet k`. -/
noncomputable def oddMonomial (k : Type*) [CommRing k] (W : G.EvenClosedWalk t) :
    MvPolynomial G.edgeSet k :=
  ∏ i : Fin t, MvPolynomial.X (W.oddEdgeElem i)

/-- Even-indexed edge monomial `∏ i, X (W.evenEdgeElem i)` in `MvPolynomial G.edgeSet k`. -/
noncomputable def evenMonomial (k : Type*) [CommRing k] (W : G.EvenClosedWalk t) :
    MvPolynomial G.edgeSet k :=
  ∏ i : Fin t, MvPolynomial.X (W.evenEdgeElem i)

/-- Even closed walk binomial `B_W = evenMonomial - oddMonomial` in `MvPolynomial G.edgeSet k`. -/
noncomputable def binomial (k : Type*) [CommRing k] (W : G.EvenClosedWalk t) :
    MvPolynomial G.edgeSet k :=
  W.evenMonomial k - W.oddMonomial k

/-- Lifted even closed walk binomial `rename Sum.inr (W.binomial k)` in
`MvPolynomial (V ⊕ G.edgeSet) k`. -/
noncomputable def reesBinomial (k : Type*) [CommRing k] (W : G.EvenClosedWalk t) :
    MvPolynomial (V ⊕ G.edgeSet) k :=
  MvPolynomial.rename Sum.inr (W.binomial k)

theorem oddMonomial_def (k : Type*) [CommRing k] (W : G.EvenClosedWalk t) :
    W.oddMonomial k = ∏ i : Fin t, MvPolynomial.X (W.oddEdgeElem i) := rfl

theorem evenMonomial_def (k : Type*) [CommRing k] (W : G.EvenClosedWalk t) :
    W.evenMonomial k = ∏ i : Fin t, MvPolynomial.X (W.evenEdgeElem i) := rfl

theorem binomial_def (k : Type*) [CommRing k] (W : G.EvenClosedWalk t) :
    W.binomial k = W.evenMonomial k - W.oddMonomial k := rfl

theorem reesBinomial_def (k : Type*) [CommRing k] (W : G.EvenClosedWalk t) :
    W.reesBinomial k = MvPolynomial.rename Sum.inr (W.binomial k) := rfl

theorem isBinomial_binomial (k : Type*) [CommRing k] (W : G.EvenClosedWalk t) :
    MvPolynomial.IsBinomial (W.binomial k) := by
  classical
  have hprod : ∀ (n : ℕ) (f : Fin n → G.edgeSet),
      (∏ i : Fin n, MvPolynomial.X (R := k) (f i)) =
        MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (f i) 1) 1 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ m ih =>
      intro f
      rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, ih (fun i ↦ f i.castSucc),
        MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  refine ⟨∑ i, Finsupp.single (W.evenEdgeElem i) 1, ∑ i, Finsupp.single (W.oddEdgeElem i) 1,
    1, -1, ?_⟩
  rw [binomial_def, evenMonomial_def, oddMonomial_def, hprod, hprod, map_neg, sub_eq_add_neg]

theorem edgeToricHom_oddMonomial (k : Type*) [CommRing k] (W : G.EvenClosedWalk t) :
    G.edgeToricHom k (W.oddMonomial k) =
      ∏ i : Fin t, MvPolynomial.X (W.x i) * MvPolynomial.X (W.y i) := by
  rw [oddMonomial_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [edgeToricHom_X, EvenClosedWalk.coe_oddEdgeElem, EvenClosedWalk.oddEdge_def,
    edgeSym2Monomial_mk]

theorem edgeToricHom_evenMonomial (k : Type*) [CommRing k] (W : G.EvenClosedWalk t) :
    G.edgeToricHom k (W.evenMonomial k) =
      ∏ i : Fin t, MvPolynomial.X (W.x i) * MvPolynomial.X (W.y i) := by
  rw [evenMonomial_def, map_prod]
  have h1 : ∀ i : Fin t, G.edgeToricHom k (MvPolynomial.X (W.evenEdgeElem i)) =
      MvPolynomial.X (W.y i) * MvPolynomial.X (W.x (finCyclicSucc i)) := fun i ↦ by
    rw [edgeToricHom_X, EvenClosedWalk.coe_evenEdgeElem, EvenClosedWalk.evenEdge_def,
      edgeSym2Monomial_mk]
  simp_rw [h1, Finset.prod_mul_distrib]
  rw [mul_comm]
  congr 1
  exact Fintype.prod_bijective finCyclicSucc (finCyclicSucc_bijective t) _ _ fun _ ↦ rfl

@[simp]
theorem edgeToricHom_binomial (k : Type*) [CommRing k] (W : G.EvenClosedWalk t) :
    G.edgeToricHom k (W.binomial k) = 0 := by
  rw [binomial_def, map_sub, edgeToricHom_evenMonomial, edgeToricHom_oddMonomial, sub_self]

/-- Every even closed walk binomial belongs to `G.edgeToricIdeal k`. -/
theorem binomial_mem_edgeToricIdeal (k : Type*) [CommRing k] (W : G.EvenClosedWalk t) :
    W.binomial k ∈ G.edgeToricIdeal k := by
  rw [mem_edgeToricIdeal_iff, edgeToricHom_binomial]

/-- Every lifted even closed walk binomial belongs to `G.edgeReesDefiningIdeal k`. -/
theorem reesBinomial_mem_edgeReesDefiningIdeal (k : Type*) [CommRing k] (W : G.EvenClosedWalk t) :
    W.reesBinomial k ∈ G.edgeReesDefiningIdeal k := by
  rw [reesBinomial_def, rename_inr_mem_edgeReesDefiningIdeal_iff]
  exact W.binomial_mem_edgeToricIdeal k

/-- Walk binomials of half-length `t ≤ 1` vanish identically. -/
theorem binomial_eq_zero_of_le_one (k : Type*) [CommRing k] (W : G.EvenClosedWalk t)
    (ht : t ≤ 1) : W.binomial k = 0 := by
  rw [binomial_def, evenMonomial_def, oddMonomial_def]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
  · simp
  · simp only [Fin.prod_univ_one]
    have h0 : finCyclicSucc (0 : Fin 1) = 0 := Subsingleton.elim _ _
    have heq : W.evenEdgeElem 0 = W.oddEdgeElem 0 :=
      Subtype.ext (by
        change s(W.y 0, W.x (finCyclicSucc 0)) = s(W.x 0, W.y 0)
        rw [h0, Sym2.eq_swap])
    rw [heq, sub_self]

/-- Cyclic rotation preserves the walk binomial `B_W`. -/
@[simp]
theorem binomial_rotate (k : Type*) [CommRing k] (W : G.EvenClosedWalk t) (r : ℕ) :
    (W.rotate r).binomial k = W.binomial k := by
  let σ : Fin t → Fin t := fun i ↦ ⟨(i.val + r) % t, Nat.mod_lt _ i.pos⟩
  have hbij : Function.Bijective σ := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun j ↦ ⟨(j.val + t - r % t) % t, Nat.mod_lt _ j.pos⟩, fun i ↦ ?_, fun j ↦ ?_⟩
    · ext; dsimp only [σ]
      have hi := i.isLt; have hr := Nat.mod_lt r i.pos
      rw [show (i.val + r) % t + t - r % t = (i.val + r) % t + (t - r % t) by omega,
        Nat.mod_add_mod, show i.val + r + (t - r % t) = i.val + t + t * (r / t) by
          have := Nat.div_add_mod r t; omega,
        Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · ext; dsimp only [σ]
      have hj := j.isLt; have hr := Nat.mod_lt r j.pos; have hle := Nat.mod_le r t
      rw [Nat.mod_add_mod, show j.val + t - r % t + r = j.val + t + (r - r % t) by omega,
        show r - r % t = t * (r / t) by have := Nat.div_add_mod r t; omega,
        Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have hodd : (W.rotate r).oddMonomial k = W.oddMonomial k :=
    Fintype.prod_bijective σ hbij _ _ fun i ↦
      congrArg MvPolynomial.X (Subtype.ext (W.oddEdge_rotate r i))
  have heven : (W.rotate r).evenMonomial k = W.evenMonomial k :=
    Fintype.prod_bijective σ hbij _ _ fun i ↦
      congrArg MvPolynomial.X (Subtype.ext (W.evenEdge_rotate r i))
  rw [binomial_def, binomial_def, hodd, heven]

/-- Half-step swap negates the walk binomial `B_W`. -/
@[simp]
theorem binomial_swap (k : Type*) [CommRing k] (W : G.EvenClosedWalk t) :
    W.swap.binomial k = -W.binomial k := by
  have hodd : W.swap.oddMonomial k = W.evenMonomial k := rfl
  have heven : W.swap.evenMonomial k = W.oddMonomial k :=
    Fintype.prod_bijective finCyclicSucc (finCyclicSucc_bijective t) _ _ fun _ ↦ rfl
  rw [binomial_def, binomial_def, hodd, heven, neg_sub]

/-- Walk reversal negates the walk binomial `B_W`. -/
@[simp]
theorem binomial_reverse (k : Type*) [CommRing k] (W : G.EvenClosedWalk t) :
    W.reverse.binomial k = -W.binomial k := by
  let τ : Fin t → Fin t := fun i ↦ finCyclicPred i.rev
  have hbij : Function.Bijective τ := (finCyclicPred_bijective t).comp Fin.rev_bijective
  have hodd : W.reverse.oddMonomial k = W.evenMonomial k :=
    Fintype.prod_bijective τ hbij _ _ fun i ↦
      congrArg MvPolynomial.X (Subtype.ext (W.oddEdge_reverse i))
  have heven : W.reverse.evenMonomial k = W.oddMonomial k :=
    Fintype.prod_bijective τ hbij _ _ fun i ↦
      congrArg MvPolynomial.X (Subtype.ext (W.evenEdge_reverse i))
  rw [binomial_def, binomial_def, hodd, heven, neg_sub]

end WalkBinomials

end EvenClosedWalk

section SyzygyAndWalkIdeals

/-- Ideal generated by all even closed walk binomials in `MvPolynomial G.edgeSet k`. -/
noncomputable def evenWalkBinomialIdeal (k : Type*) [CommRing k] (G : SimpleGraph V) :
    Ideal (MvPolynomial G.edgeSet k) :=
  Ideal.span {p | ∃ (t : ℕ) (W : G.EvenClosedWalk t), p = W.binomial k}

theorem evenWalkBinomialIdeal_def (k : Type*) [CommRing k] (G : SimpleGraph V) :
    G.evenWalkBinomialIdeal k =
      Ideal.span {p | ∃ (t : ℕ) (W : G.EvenClosedWalk t), p = W.binomial k} := rfl

/-- Ideal generated by binomials of primitive even closed walks of half-length `t ≥ 2`. -/
noncomputable def primitiveEvenWalkBinomialIdeal (k : Type*) [CommRing k] (G : SimpleGraph V) :
    Ideal (MvPolynomial G.edgeSet k) :=
  Ideal.span {p | ∃ (t : ℕ) (W : G.EvenClosedWalk t), 2 ≤ t ∧ W.IsPrimitive ∧ p = W.binomial k}

theorem primitiveEvenWalkBinomialIdeal_def (k : Type*) [CommRing k] (G : SimpleGraph V) :
    G.primitiveEvenWalkBinomialIdeal k =
      Ideal.span {p | ∃ (t : ℕ) (W : G.EvenClosedWalk t),
        2 ≤ t ∧ W.IsPrimitive ∧ p = W.binomial k} := rfl

theorem primitiveEvenWalkBinomialIdeal_le_evenWalkBinomialIdeal (k : Type*) [CommRing k]
    (G : SimpleGraph V) :
    G.primitiveEvenWalkBinomialIdeal k ≤ G.evenWalkBinomialIdeal k :=
  Ideal.span_mono fun _ ⟨t, W, _, _, hp⟩ ↦ ⟨t, W, hp⟩

theorem evenWalkBinomialIdeal_le_edgeToricIdeal (k : Type*) [CommRing k] (G : SimpleGraph V) :
    G.evenWalkBinomialIdeal k ≤ G.edgeToricIdeal k := by
  rw [evenWalkBinomialIdeal_def, Ideal.span_le]
  rintro _ ⟨t, W, rfl⟩
  exact W.binomial_mem_edgeToricIdeal k

/-- Splicing an even closed walk `W` of half-length `t = t₁ + t₂` (`1 ≤ t₁`, `1 ≤ t₂`) at
`W.x 0 = W.x t₁`: left subwalk of half-length `t₁`. -/
def EvenClosedWalk.spliceLeft {G : SimpleGraph V} {t t₁ t₂ : ℕ} (W : G.EvenClosedWalk t)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (hsum : t₁ + t₂ = t)
    (hx : W.x ⟨0, by omega⟩ = W.x ⟨t₁, by omega⟩) : G.EvenClosedWalk t₁ where
  x a := W.x ⟨a.val, by omega⟩
  y a := W.y ⟨a.val, by omega⟩
  adj_odd a := W.adj_odd ⟨a.val, by omega⟩
  adj_even a := by
    rcases Nat.lt_or_ge (a.val + 1) t₁ with hlt | hge
    · have h1 : finCyclicSucc a = ⟨a.val + 1, hlt⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt hlt])
      have h2 : finCyclicSucc (⟨a.val, by omega⟩ : Fin t) = ⟨a.val + 1, by omega⟩ :=
        Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : a.val + 1 < t)])
      rw [h1]
      simpa only [h2] using W.adj_even ⟨a.val, by omega⟩
    · have ha : a.val + 1 = t₁ := by omega
      have h1 : finCyclicSucc a = ⟨0, ht₁⟩ := Fin.ext (by simp [ha])
      have h2 : finCyclicSucc (⟨a.val, by omega⟩ : Fin t) = ⟨t₁, by omega⟩ :=
        Fin.ext (by simp [ha, Nat.mod_eq_of_lt (by omega : t₁ < t)])
      rw [h1, show W.x ⟨0, by omega⟩ = W.x ⟨t₁, by omega⟩ from hx]
      simpa only [h2] using W.adj_even ⟨a.val, by omega⟩

/-- Splicing an even closed walk `W` of half-length `t = t₁ + t₂` (`1 ≤ t₁`, `1 ≤ t₂`) at
`W.x 0 = W.x t₁`: right subwalk of half-length `t₂`. -/
def EvenClosedWalk.spliceRight {G : SimpleGraph V} {t t₁ t₂ : ℕ} (W : G.EvenClosedWalk t)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (hsum : t₁ + t₂ = t)
    (hx : W.x ⟨0, by omega⟩ = W.x ⟨t₁, by omega⟩) : G.EvenClosedWalk t₂ where
  x b := W.x ⟨t₁ + b.val, by omega⟩
  y b := W.y ⟨t₁ + b.val, by omega⟩
  adj_odd b := W.adj_odd ⟨t₁ + b.val, by omega⟩
  adj_even b := by
    rcases Nat.lt_or_ge (b.val + 1) t₂ with hlt | hge
    · have h1 : finCyclicSucc b = ⟨b.val + 1, hlt⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt hlt])
      have h2 : finCyclicSucc (⟨t₁ + b.val, by omega⟩ : Fin t) = ⟨t₁ + (b.val + 1), by omega⟩ :=
        Fin.ext (by simp [show t₁ + b.val + 1 = t₁ + (b.val + 1) by omega,
          Nat.mod_eq_of_lt (by omega : t₁ + (b.val + 1) < t)])
      rw [h1]
      simpa only [h2] using W.adj_even ⟨t₁ + b.val, by omega⟩
    · have hb : b.val + 1 = t₂ := by omega
      have h1 : finCyclicSucc b = ⟨0, ht₂⟩ := Fin.ext (by simp [hb])
      have h2 : finCyclicSucc (⟨t₁ + b.val, by omega⟩ : Fin t) = ⟨0, by omega⟩ :=
        Fin.ext (by simp [show t₁ + b.val + 1 = t by omega])
      have hidx : (⟨t₁ + (finCyclicSucc b).val, by omega⟩ : Fin t) = ⟨t₁, by omega⟩ := by
        ext; simp [h1]
      rw [hidx, ← hx]
      simpa only [h2] using W.adj_even ⟨t₁ + b.val, by omega⟩

/-- **Walk-splicing binomial identity**: when `W.x 0 = W.x t₁` (`t = t₁ + t₂`),
`B_W = M_even(W₂) B_{W₁} + M_odd(W₁) B_{W₂}`. -/
theorem EvenClosedWalk.binomial_eq_spliced (k : Type*) [CommRing k]
    {G : SimpleGraph V} {t t₁ t₂ : ℕ} (W : G.EvenClosedWalk t)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (hsum : t₁ + t₂ = t)
    (hx : W.x ⟨0, by omega⟩ = W.x ⟨t₁, by omega⟩) :
    W.binomial k =
      (W.spliceRight ht₁ ht₂ hsum hx).evenMonomial k *
        (W.spliceLeft ht₁ ht₂ hsum hx).binomial k +
      (W.spliceLeft ht₁ ht₂ hsum hx).oddMonomial k *
        (W.spliceRight ht₁ ht₂ hsum hx).binomial k := by
  let W₁ := W.spliceLeft ht₁ ht₂ hsum hx
  let W₂ := W.spliceRight ht₁ ht₂ hsum hx
  let eSplit : Fin t₁ ⊕ Fin t₂ ≃ Fin t :=
    (finSumFinEquiv.trans (finCongr hsum))
  have hodd : W.oddMonomial k = W₁.oddMonomial k * W₂.oddMonomial k := by
    rw [oddMonomial_def, ← eSplit.prod_comp, Fintype.prod_sum_type]
    congr 1
  have heven : W.evenMonomial k = W₁.evenMonomial k * W₂.evenMonomial k := by
    rw [evenMonomial_def, ← eSplit.prod_comp, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun a _ ↦ congrArg MvPolynomial.X (Subtype.ext ?_)
      change s(W.y ⟨a.val, by omega⟩, W.x (finCyclicSucc ⟨a.val, by omega⟩)) =
        s(W.y ⟨a.val, by omega⟩, W.x ⟨(finCyclicSucc a).val, by omega⟩)
      congr 1
      rcases Nat.lt_or_ge (a.val + 1) t₁ with hlt | hge
      · have h1 : finCyclicSucc a = ⟨a.val + 1, hlt⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt hlt])
        have h2 : finCyclicSucc (⟨a.val, by omega⟩ : Fin t) = ⟨a.val + 1, by omega⟩ :=
          Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : a.val + 1 < t)])
        rw [h2]; congr 1; ext; simp [h1]
      · have ha : a.val + 1 = t₁ := by omega
        have h1 : finCyclicSucc a = ⟨0, ht₁⟩ := Fin.ext (by simp [ha])
        have h2 : finCyclicSucc (⟨a.val, by omega⟩ : Fin t) = ⟨t₁, by omega⟩ :=
          Fin.ext (by simp [ha, Nat.mod_eq_of_lt (by omega : t₁ < t)])
        have hidx : (⟨(finCyclicSucc a).val, by omega⟩ : Fin t) = ⟨0, by omega⟩ := by
          ext; simp [h1]
        rw [h2, hidx]; exact hx.symm
    · refine Finset.prod_congr rfl fun b _ ↦ congrArg MvPolynomial.X (Subtype.ext ?_)
      change s(W.y ⟨t₁ + b.val, by omega⟩, W.x (finCyclicSucc ⟨t₁ + b.val, by omega⟩)) =
        s(W.y ⟨t₁ + b.val, by omega⟩, W.x ⟨t₁ + (finCyclicSucc b).val, by omega⟩)
      congr 1
      rcases Nat.lt_or_ge (b.val + 1) t₂ with hlt | hge
      · have h1 : finCyclicSucc b = ⟨b.val + 1, hlt⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt hlt])
        have h2 : finCyclicSucc (⟨t₁ + b.val, by omega⟩ : Fin t) = ⟨t₁ + (b.val + 1), by omega⟩ :=
          Fin.ext (by simp [show t₁ + b.val + 1 = t₁ + (b.val + 1) by omega,
            Nat.mod_eq_of_lt (by omega : t₁ + (b.val + 1) < t)])
        rw [h2]; congr 1; ext; simp [h1]
      · have hb : b.val + 1 = t₂ := by omega
        have h1 : finCyclicSucc b = ⟨0, ht₂⟩ := Fin.ext (by simp [hb])
        have h2 : finCyclicSucc (⟨t₁ + b.val, by omega⟩ : Fin t) = ⟨0, by omega⟩ :=
          Fin.ext (by simp [show t₁ + b.val + 1 = t by omega])
        have hidx : (⟨t₁ + (finCyclicSucc b).val, by omega⟩ : Fin t) = ⟨t₁, by omega⟩ := by
          ext; simp [h1]
        rw [h2, hidx]; exact hx
  rw [binomial_def, binomial_def, binomial_def, hodd, heven]
  ring

/-- Every even closed walk binomial belongs to `G.primitiveEvenWalkBinomialIdeal k`. -/
theorem EvenClosedWalk.binomial_mem_primitiveEvenWalkBinomialIdeal (k : Type*) [CommRing k]
    {G : SimpleGraph V} : ∀ {t : ℕ} (W : G.EvenClosedWalk t),
    W.binomial k ∈ G.primitiveEvenWalkBinomialIdeal k := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro W
    by_cases ht : t ≤ 1
    · rw [W.binomial_eq_zero_of_le_one k ht]; exact Submodule.zero_mem _
    · have ht2 : 2 ≤ t := by omega
      by_cases hprim : W.IsPrimitive
      · exact Ideal.subset_span ⟨t, W, ht2, hprim, rfl⟩
      · have hsplit_x : ∀ (U : G.EvenClosedWalk t), ¬ Function.Injective U.x →
            U.binomial k ∈ G.primitiveEvenWalkBinomialIdeal k := by
          intro U hnotx
          rw [Function.Injective] at hnotx
          push Not at hnotx
          obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotx
          wlog hlt : i.val < j.val generalizing i j
          · exact this j i hij_eq.symm hij_ne.symm (by have := Fin.ext_iff.not.mp hij_ne; omega)
          let U' := U.rotate i.val
          let t₁ := j.val - i.val
          let t₂ := t - t₁
          have ht₁ : 1 ≤ t₁ := by omega
          have ht₂ : 1 ≤ t₂ := by have := j.isLt; omega
          have hsum : t₁ + t₂ = t := by omega
          have hx0 : U'.x ⟨0, by omega⟩ = U'.x ⟨t₁, by omega⟩ := by
            simp only [U', EvenClosedWalk.rotate_x, zero_add, Nat.mod_eq_of_lt i.isLt]
            have hj : (t₁ + i.val) % t = j.val := by
              rw [show t₁ + i.val = j.val by omega, Nat.mod_eq_of_lt j.isLt]
            exact hij_eq.trans (congrArg U.x (Fin.ext hj.symm))
          rw [← U.binomial_rotate k i.val, U'.binomial_eq_spliced k ht₁ ht₂ hsum hx0]
          exact Ideal.add_mem _
            (Ideal.mul_mem_left _ _ (ih t₁ (by omega) _))
            (Ideal.mul_mem_left _ _ (ih t₂ (by omega) _))
        by_cases hx : Function.Injective W.x
        · have hnoty : ¬ Function.Injective W.y := fun hy ↦ hprim ⟨hx, hy⟩
          have hswap := hsplit_x W.swap hnoty
          rw [W.binomial_swap k] at hswap
          exact (G.primitiveEvenWalkBinomialIdeal k).neg_mem_iff.mp hswap
        · exact hsplit_x W hx

/-- Primitive even closed walk binomials (`t ≥ 2`) generate the full even walk binomial ideal. -/
theorem evenWalkBinomialIdeal_eq_primitiveEvenWalkBinomialIdeal (k : Type*) [CommRing k]
    (G : SimpleGraph V) :
    G.evenWalkBinomialIdeal k = G.primitiveEvenWalkBinomialIdeal k := by
  apply le_antisymm
  · rw [evenWalkBinomialIdeal_def, Ideal.span_le]
    rintro _ ⟨t, W, rfl⟩
    exact W.binomial_mem_primitiveEvenWalkBinomialIdeal k
  · exact primitiveEvenWalkBinomialIdeal_le_evenWalkBinomialIdeal k G

/-- Adjacent-edge linear syzygy `x_w T_{u,v} - x_u T_{v,w}` in `MvPolynomial (V ⊕ G.edgeSet) k`. -/
noncomputable def adjacentEdgeSyzygy (k : Type*) [CommRing k] (G : SimpleGraph V)
    {u v w : V} (h₁ : s(u, v) ∈ G.edgeSet) (h₂ : s(v, w) ∈ G.edgeSet) :
    MvPolynomial (V ⊕ G.edgeSet) k :=
  MvPolynomial.X (Sum.inl w) * MvPolynomial.X (Sum.inr ⟨s(u, v), h₁⟩) -
    MvPolynomial.X (Sum.inl u) * MvPolynomial.X (Sum.inr ⟨s(v, w), h₂⟩)

theorem adjacentEdgeSyzygy_def (k : Type*) [CommRing k] (G : SimpleGraph V)
    {u v w : V} (h₁ : s(u, v) ∈ G.edgeSet) (h₂ : s(v, w) ∈ G.edgeSet) :
    G.adjacentEdgeSyzygy k h₁ h₂ =
      MvPolynomial.X (Sum.inl w) * MvPolynomial.X (Sum.inr ⟨s(u, v), h₁⟩) -
        MvPolynomial.X (Sum.inl u) * MvPolynomial.X (Sum.inr ⟨s(v, w), h₂⟩) := rfl

/-- Ideal generated by all adjacent-edge linear syzygies of `G`. -/
noncomputable def adjacentEdgeSyzygyIdeal (k : Type*) [CommRing k] (G : SimpleGraph V) :
    Ideal (MvPolynomial (V ⊕ G.edgeSet) k) :=
  Ideal.span {P | ∃ (u v w : V) (h₁ : s(u, v) ∈ G.edgeSet) (h₂ : s(v, w) ∈ G.edgeSet),
    P = G.adjacentEdgeSyzygy k h₁ h₂}

theorem adjacentEdgeSyzygyIdeal_def (k : Type*) [CommRing k] (G : SimpleGraph V) :
    G.adjacentEdgeSyzygyIdeal k =
      Ideal.span {P | ∃ (u v w : V) (h₁ : s(u, v) ∈ G.edgeSet) (h₂ : s(v, w) ∈ G.edgeSet),
        P = G.adjacentEdgeSyzygy k h₁ h₂} := rfl

theorem adjacentEdgeSyzygy_mem_adjacentEdgeSyzygyIdeal (k : Type*) [CommRing k]
    (G : SimpleGraph V) {u v w : V} (h₁ : s(u, v) ∈ G.edgeSet) (h₂ : s(v, w) ∈ G.edgeSet) :
    G.adjacentEdgeSyzygy k h₁ h₂ ∈ G.adjacentEdgeSyzygyIdeal k :=
  Ideal.subset_span ⟨u, v, w, h₁, h₂, rfl⟩

/-- Pairwise Taylor syzygy `x^{cof(e₁,e₂)} T_{e₁} - x^{cof(e₂,e₁)} T_{e₂}` in
`MvPolynomial (V ⊕ G.edgeSet) k`. -/
noncomputable def taylorSyzygy (k : Type*) [CommRing k] (G : SimpleGraph V)
    (e₁ e₂ : G.edgeSet) : MvPolynomial (V ⊕ G.edgeSet) k :=
  MvPolynomial.rename Sum.inl (MvPolynomial.monomial (taylorCofactor G.edgeExponent e₁ e₂) 1) *
      MvPolynomial.X (Sum.inr e₁) -
    MvPolynomial.rename Sum.inl (MvPolynomial.monomial (taylorCofactor G.edgeExponent e₂ e₁) 1) *
      MvPolynomial.X (Sum.inr e₂)

theorem taylorSyzygy_def (k : Type*) [CommRing k] (G : SimpleGraph V)
    (e₁ e₂ : G.edgeSet) :
    G.taylorSyzygy k e₁ e₂ =
      MvPolynomial.rename Sum.inl (MvPolynomial.monomial (taylorCofactor G.edgeExponent e₁ e₂) 1) *
          MvPolynomial.X (Sum.inr e₁) -
        MvPolynomial.rename Sum.inl
          (MvPolynomial.monomial (taylorCofactor G.edgeExponent e₂ e₁) 1) *
          MvPolynomial.X (Sum.inr e₂) := rfl

/-- Ideal generated by all pairwise Taylor syzygies of `G`. -/
noncomputable def taylorSyzygyIdeal (k : Type*) [CommRing k] (G : SimpleGraph V) :
    Ideal (MvPolynomial (V ⊕ G.edgeSet) k) :=
  Ideal.span {P | ∃ e₁ e₂ : G.edgeSet, P = G.taylorSyzygy k e₁ e₂}

theorem taylorSyzygyIdeal_def (k : Type*) [CommRing k] (G : SimpleGraph V) :
    G.taylorSyzygyIdeal k =
      Ideal.span {P | ∃ e₁ e₂ : G.edgeSet, P = G.taylorSyzygy k e₁ e₂} := rfl

theorem taylorSyzygy_mem_taylorSyzygyIdeal (k : Type*) [CommRing k]
    (G : SimpleGraph V) (e₁ e₂ : G.edgeSet) :
    G.taylorSyzygy k e₁ e₂ ∈ G.taylorSyzygyIdeal k :=
  Ideal.subset_span ⟨e₁, e₂, rfl⟩

theorem adjacentEdgeSyzygy_mem_taylorSyzygyIdeal (k : Type*) [CommRing k]
    (G : SimpleGraph V) {u v w : V} (h₁ : s(u, v) ∈ G.edgeSet) (h₂ : s(v, w) ∈ G.edgeSet) :
    G.adjacentEdgeSyzygy k h₁ h₂ ∈ G.taylorSyzygyIdeal k := by
  classical
  by_cases huw : u = w
  · subst huw
    have heq : (⟨s(u, v), h₁⟩ : G.edgeSet) = ⟨s(v, u), h₂⟩ := Subtype.ext Sym2.eq_swap
    rw [adjacentEdgeSyzygy_def, heq, sub_self]
    exact Submodule.zero_mem _
  · have hc1 : taylorCofactor G.edgeExponent ⟨s(u, v), h₁⟩ ⟨s(v, w), h₂⟩ =
        Finsupp.single w 1 := by
      ext z
      simp only [taylorCofactor_def, edgeExponent_mk, Finsupp.tsub_apply, Finsupp.sup_apply,
        add_apply, Finsupp.single_apply]
      by_cases hzu : z = u <;> by_cases hzv : z = v <;> by_cases hzw : z = w <;> simp_all
    have hc2 : taylorCofactor G.edgeExponent ⟨s(v, w), h₂⟩ ⟨s(u, v), h₁⟩ =
        Finsupp.single u 1 := by
      ext z
      simp only [taylorCofactor_def, edgeExponent_mk, Finsupp.tsub_apply, Finsupp.sup_apply,
        add_apply, Finsupp.single_apply]
      by_cases hzu : z = u <;> by_cases hzv : z = v <;> by_cases hzw : z = w <;> simp_all
    have ht := G.taylorSyzygy_mem_taylorSyzygyIdeal k ⟨s(u, v), h₁⟩ ⟨s(v, w), h₂⟩
    rw [taylorSyzygy_def, hc1, hc2] at ht
    have hXw : MvPolynomial.rename (Sum.inl : V → V ⊕ G.edgeSet)
        (MvPolynomial.monomial (Finsupp.single w 1) (1 : k)) =
        MvPolynomial.X (Sum.inl w) := by rw [← MvPolynomial.X, MvPolynomial.rename_X]
    have hXu : MvPolynomial.rename (Sum.inl : V → V ⊕ G.edgeSet)
        (MvPolynomial.monomial (Finsupp.single u 1) (1 : k)) =
        MvPolynomial.X (Sum.inl u) := by rw [← MvPolynomial.X, MvPolynomial.rename_X]
    rw [hXw, hXu] at ht
    exact ht

theorem adjacentEdgeSyzygyIdeal_le_taylorSyzygyIdeal (k : Type*) [CommRing k]
    (G : SimpleGraph V) :
    G.adjacentEdgeSyzygyIdeal k ≤ G.taylorSyzygyIdeal k := by
  rw [adjacentEdgeSyzygyIdeal_def, Ideal.span_le]
  rintro _ ⟨u, v, w, h₁, h₂, rfl⟩
  exact G.adjacentEdgeSyzygy_mem_taylorSyzygyIdeal k h₁ h₂

theorem taylorSyzygy_mem_edgeReesDefiningIdeal (k : Type*) [CommRing k]
    (G : SimpleGraph V) (e₁ e₂ : G.edgeSet) :
    G.taylorSyzygy k e₁ e₂ ∈ G.edgeReesDefiningIdeal k := by
  rw [edgeReesDefiningIdeal_def, edgeReesHom_def, taylorSyzygy_def]
  have hm : (fun e : G.edgeSet ↦ edgeSym2Monomial k e.val) =
      fun e : G.edgeSet ↦ MvPolynomial.monomial (G.edgeExponent e) (1 : k) := by
    funext e; exact (monomial_edgeExponent k G e).symm
  have hmem : ∀ e, MvPolynomial.monomial (G.edgeExponent e) (1 : k) ∈ G.edgeIdeal k := by
    intro e; rw [monomial_edgeExponent]; exact edgeSym2Monomial_mem_edgeIdeal k G e
  have heval : reesAlgebra.mvPolynomialSumEval (fun e : G.edgeSet ↦ edgeSym2Monomial k e.val)
      (edgeSym2Monomial_mem_edgeIdeal k G) =
      reesAlgebra.mvPolynomialSumEval
        (fun e : G.edgeSet ↦ MvPolynomial.monomial (G.edgeExponent e) (1 : k)) hmem := by
    congr 1
  rw [heval]
  exact taylorBinomial_mem_ker_mvPolynomialSumEval G.edgeExponent hmem e₁ e₂

theorem taylorSyzygyIdeal_le_edgeReesDefiningIdeal (k : Type*) [CommRing k]
    (G : SimpleGraph V) :
    G.taylorSyzygyIdeal k ≤ G.edgeReesDefiningIdeal k := by
  rw [taylorSyzygyIdeal_def, Ideal.span_le]
  rintro _ ⟨e₁, e₂, rfl⟩
  exact G.taylorSyzygy_mem_edgeReesDefiningIdeal k e₁ e₂

private lemma prod_sub_prod_mem_ideal {R : Type*} [CommRing R] (I : Ideal R)
    {m : ℕ} (A B : Fin m → R) (h : ∀ i, A i - B i ∈ I) :
    (∏ i, A i) - (∏ i, B i) ∈ I := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hsplit : (∏ i : Fin n, A i.castSucc) * A (Fin.last n) -
        (∏ i : Fin n, B i.castSucc) * B (Fin.last n) =
        A (Fin.last n) * ((∏ i : Fin n, A i.castSucc) - (∏ i : Fin n, B i.castSucc)) +
          (∏ i : Fin n, B i.castSucc) * (A (Fin.last n) - B (Fin.last n)) := by ring
    rw [hsplit]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (ih _ _ fun i ↦ h i.castSucc))
      (Ideal.mul_mem_left _ _ (h (Fin.last n)))

/-- **Colon-ideal telescoping identity**: `(∏ i, x_{x_i}) * W.reesBinomial k` belongs to
`G.adjacentEdgeSyzygyIdeal k`. -/
theorem EvenClosedWalk.prod_X_mul_reesBinomial_mem_adjacentEdgeSyzygyIdeal
    (k : Type*) [CommRing k] {G : SimpleGraph V} {t : ℕ} (W : G.EvenClosedWalk t) :
    (∏ i : Fin t, MvPolynomial.X (Sum.inl (W.x i))) * W.reesBinomial k ∈
      G.adjacentEdgeSyzygyIdeal k := by
  let A : Fin t → MvPolynomial (V ⊕ G.edgeSet) k :=
    fun i ↦ MvPolynomial.X (Sum.inl (W.x i)) * MvPolynomial.X (Sum.inr (W.evenEdgeElem i))
  let B : Fin t → MvPolynomial (V ⊕ G.edgeSet) k :=
    fun i ↦ MvPolynomial.X (Sum.inl (W.x (finCyclicSucc i))) *
      MvPolynomial.X (Sum.inr (W.oddEdgeElem i))
  have hstep : ∀ i : Fin t, A i - B i ∈ G.adjacentEdgeSyzygyIdeal k := by
    intro i
    have hmem := G.adjacentEdgeSyzygy_mem_adjacentEdgeSyzygyIdeal k (W.adj_odd i) (W.adj_even i)
    have hneg : A i - B i = -G.adjacentEdgeSyzygy k (W.adj_odd i) (W.adj_even i) := by
      have hodd : W.oddEdgeElem i = ⟨s(W.x i, W.y i), W.adj_odd i⟩ :=
        Subtype.ext (W.oddEdge_def i)
      have heven : W.evenEdgeElem i = ⟨s(W.y i, W.x (finCyclicSucc i)), W.adj_even i⟩ :=
        Subtype.ext (W.evenEdge_def i)
      dsimp only [A, B, adjacentEdgeSyzygy]
      rw [hodd, heven]
      ring
    rw [hneg]
    exact Submodule.neg_mem _ hmem
  have hprod := prod_sub_prod_mem_ideal (G.adjacentEdgeSyzygyIdeal k) A B hstep
  have hA : (∏ i, A i) =
      (∏ i, MvPolynomial.X (Sum.inl (W.x i))) *
        MvPolynomial.rename Sum.inr (W.evenMonomial k) := by
    simp [A, Finset.prod_mul_distrib, evenMonomial_def, map_prod]
  have hB : (∏ i, B i) =
      (∏ i, MvPolynomial.X (Sum.inl (W.x i))) *
        MvPolynomial.rename Sum.inr (W.oddMonomial k) := by
    simp only [B, Finset.prod_mul_distrib, oddMonomial_def, map_prod, MvPolynomial.rename_X]
    congr 1
    exact Fintype.prod_bijective finCyclicSucc (finCyclicSucc_bijective t) _ _ fun _ ↦ rfl
  rw [hA, hB, ← mul_sub, ← map_sub] at hprod
  exact hprod

end SyzygyAndWalkIdeals

end SimpleGraph
