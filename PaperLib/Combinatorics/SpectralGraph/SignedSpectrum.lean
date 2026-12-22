module

public import PaperLib.Combinatorics.SimpleGraph.ParitySigned
public import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Signless.Basic

import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Signed Graph Matrices, Harary Potentials, Coronal Calculus, and Star-Graph Spectra

This module develops signed graph spectral theory, Harary's vertex-potential characterization of
balance, matrix coronals over `RatFunc F`, Schur-complement and quadratic spectral polynomial
determinant identities, co-regular and star-graph coronal and characteristic polynomial formulas,
and concrete witnesses:

1. Signed degrees, canonical marking, net-regularity, and co-regularity (`posDegree`, `negDegree`,
   `signedDegree`, `canonicalMark`, `IsNetRegular`, `IsCoRegular`).
2. Harary's vertex-potential and switching-set characterizations of balance.
3. Signed adjacency, Laplacian, and signless Laplacian matrices and switching conjugation.
4. Matrix coronals over `RatFunc F`, Schur complements, and quadratic polynomial determinants.
5. Co-regular and star-graph coronals and characteristic polynomials, plus concrete `K_{1,2}` and
   double-star `S_{2,2}` sharpness witnesses.

## Main declarations

* `SimpleGraph.posDegree`, `SimpleGraph.negDegree`, `SimpleGraph.signedDegree`,
  `SimpleGraph.canonicalMark`, `SimpleGraph.IsNetRegular`, `SimpleGraph.IsCoRegular`,
  `SimpleGraph.IsCoRegular.canonicalMark_eq`
* `SimpleGraph.IsBalanced.walk_sign_eq_one`, `SimpleGraph.isBalanced_iff_exists_potential`,
  `SimpleGraph.isBalanced_iff_exists_switchSet_allPositive`
* `SimpleGraph.signedAdjMatrix`, `SimpleGraph.signedLapMatrix`,
  `SimpleGraph.signedSignlessLapMatrix`, `SimpleGraph.signDiagMatrix`,
  `SimpleGraph.IsBalanced.charpoly_signedAdjMatrix_eq`,
  `SimpleGraph.IsBalanced.charpoly_signedSignlessLapMatrix_eq`,
  `SimpleGraph.IsBalanced.charpoly_signedLapMatrix_eq`
* `Matrix.coronal`, `Matrix.det_X_smul_one_sub_ratFunc`, `Matrix.isUnit_X_smul_one_sub_ratFunc`,
  `Matrix.coronal_eq_div_of_mulVec`,
  `Matrix.coronal_conj_diagonal`, `Matrix.coronal_conj_orthogonal`,
  `Matrix.algebraMap_charpoly_fromBlocks`, `Matrix.det_quad_poly_ratFunc_of_charpoly_eq`,
  `Matrix.IsHermitian.det_quad_poly_ratFunc`
* `SimpleGraph.coronal_signedAdjMatrix_of_isNetRegular`,
  `SimpleGraph.coronal_signedAdjMatrix_of_isCoRegular`,
  `SimpleGraph.coronal_signedSignlessLapMatrix_of_isCoRegular`,
  `SimpleGraph.coronal_signedLapMatrix_of_isCoRegular`
* `SimpleGraph.charpoly_signedAdjMatrix_starGraph`,
  `SimpleGraph.charpoly_signedSignlessLapMatrix_starGraph`,
  `SimpleGraph.charpoly_signedLapMatrix_starGraph`,
  `SimpleGraph.coronal_signedAdjMatrix_starGraph_canonicalMark`,
  `SimpleGraph.coronal_signedSignlessLapMatrix_starGraph_canonicalMark`,
  `SimpleGraph.coronal_signedLapMatrix_starGraph_canonicalMark`
* `SimpleGraph.exists_starGraph_coronal_canonicalMark_witness`,
  `SimpleGraph.exists_isNetRegular_coronal_canonicalMark_ne`

## References

* Bishal Sonar, Satyam Guragain, Ravi Srivastava, *On Spectrum of Neighbourhood Corona Product
  of Signed Graphs*, arXiv:2310.12814 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function
open scoped Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Signed Degrees, Canonical Marking, Net-Regularity, and Co-Regularity -/

section SignedDegrees

variable {V : Type*} [Fintype V]

section

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Positive degree of `v` in `(G, σ)`: count of incident `+1` edges. -/
def posDegree (σ : G.EdgeLabeling ℤˣ) (v : V) : ℕ :=
  ((G.neighborFinset v).attach.filter fun u ↦
    σ.get v u.val ((G.mem_neighborFinset v u.val).mp u.property) = 1).card

/-- Definitional expansion of `SimpleGraph.posDegree`. -/
theorem posDegree_def (σ : G.EdgeLabeling ℤˣ) (v : V) : posDegree σ v =
    ((G.neighborFinset v).attach.filter fun u ↦
      σ.get v u.val ((G.mem_neighborFinset v u.val).mp u.property) = 1).card := rfl

/-- Negative degree of `v` in `(G, σ)`: count of incident `-1` edges. -/
def negDegree (σ : G.EdgeLabeling ℤˣ) (v : V) : ℕ :=
  ((G.neighborFinset v).attach.filter fun u ↦
    σ.get v u.val ((G.mem_neighborFinset v u.val).mp u.property) = -1).card

/-- Definitional expansion of `SimpleGraph.negDegree`. -/
theorem negDegree_def (σ : G.EdgeLabeling ℤˣ) (v : V) : negDegree σ v =
    ((G.neighborFinset v).attach.filter fun u ↦
      σ.get v u.val ((G.mem_neighborFinset v u.val).mp u.property) = -1).card := rfl

/-- Signed (net) degree `posDegree σ v - negDegree σ v`. -/
def signedDegree (σ : G.EdgeLabeling ℤˣ) (v : V) : ℤ := (posDegree σ v : ℤ) - (negDegree σ v : ℤ)

/-- Definitional expansion of `SimpleGraph.signedDegree`. -/
theorem signedDegree_def (σ : G.EdgeLabeling ℤˣ) (v : V) :
    signedDegree σ v = (posDegree σ v : ℤ) - (negDegree σ v : ℤ) := rfl

/-- Positive and negative degrees at `v` sum to `G.degree v`. -/
theorem posDegree_add_negDegree (σ : G.EdgeLabeling ℤˣ) (v : V) :
    posDegree σ v + negDegree σ v = G.degree v := by
  rw [posDegree_def, negDegree_def]
  have hcomp : ((G.neighborFinset v).attach.filter fun u ↦
        ¬ σ.get v u.val ((G.mem_neighborFinset v u.val).mp u.property) = 1) =
      ((G.neighborFinset v).attach.filter fun u ↦
        σ.get v u.val ((G.mem_neighborFinset v u.val).mp u.property) = -1) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_attach, true_and]
    rcases Int.units_eq_one_or (σ.get v u.val
        ((G.mem_neighborFinset v u.val).mp u.property)) with h | h <;>
      simp [h]
  rw [← hcomp, Finset.card_filter_add_card_filter_not, Finset.card_attach,
    G.card_neighborFinset_eq_degree v]

/-- Sum-over-neighbors formula for `SimpleGraph.signedDegree`. -/
theorem signedDegree_eq_sum (σ : G.EdgeLabeling ℤˣ) (v : V) : signedDegree σ v =
    ∑ u ∈ (G.neighborFinset v).attach,
      (σ.get v u.val ((G.mem_neighborFinset v u.val).mp u.property) : ℤ) := by
  rw [signedDegree_def, posDegree_def, negDegree_def]
  have hterm (u : {x : V // x ∈ G.neighborFinset v}) :
      (σ.get v u.val ((G.mem_neighborFinset v u.val).mp u.property) : ℤ) =
        (if σ.get v u.val ((G.mem_neighborFinset v u.val).mp u.property) = 1 then (1 : ℤ) else 0) -
          (if σ.get v u.val ((G.mem_neighborFinset v u.val).mp u.property) =
              -1 then (1 : ℤ) else 0) := by
    rcases Int.units_eq_one_or (σ.get v u.val
        ((G.mem_neighborFinset v u.val).mp u.property)) with h | h <;>
      simp [h]
  simp_rw [hterm, Finset.sum_sub_distrib]; simp [Finset.sum_boole]

/-- Canonical vertex marking of `(G, σ)`: product of signs of all edges incident to `v`. -/
def canonicalMark (σ : G.EdgeLabeling ℤˣ) (v : V) : ℤˣ :=
  ∏ u ∈ (G.neighborFinset v).attach, σ.get v u.val ((G.mem_neighborFinset v u.val).mp u.property)

/-- Definitional expansion of `SimpleGraph.canonicalMark`. -/
theorem canonicalMark_def (σ : G.EdgeLabeling ℤˣ) (v : V) : canonicalMark σ v =
    ∏ u ∈ (G.neighborFinset v).attach, σ.get v u.val
        ((G.mem_neighborFinset v u.val).mp u.property) := rfl

/-- The canonical mark at `v` equals `(-1) ^ negDegree σ v`. -/
theorem canonicalMark_eq_neg_one_pow_negDegree (σ : G.EdgeLabeling ℤˣ) (v : V) :
    canonicalMark σ v = (-1 : ℤˣ) ^ negDegree σ v := by
  classical
  let s := (G.neighborFinset v).attach
  let p : {x : V // x ∈ G.neighborFinset v} → Prop :=
    fun u ↦ σ.get v u.val ((G.mem_neighborFinset v u.val).mp u.property) = -1
  have hneg : ∏ u ∈ s.filter p, σ.get v u.val ((G.mem_neighborFinset v u.val).mp u.property) =
      (-1 : ℤˣ) ^ negDegree σ v := by
    rw [negDegree_def, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun u hu ↦ (Finset.mem_filter.mp hu).2
  have hpos : ∏ u ∈ s.filter (fun u ↦ ¬ p u),
      σ.get v u.val ((G.mem_neighborFinset v u.val).mp u.property) = 1 :=
          Finset.prod_eq_one fun u hu ↦ by
    rcases Int.units_eq_one_or (σ.get v u.val
        ((G.mem_neighborFinset v u.val).mp u.property)) with h | h
    · exact h
    · exact absurd h (Finset.mem_filter.mp hu).2
  rw [canonicalMark_def, ← Finset.prod_filter_mul_prod_filter_not s p, hneg, hpos, mul_one]

end

/-- In the all-positive signed graph, `posDegree` equals `G.degree`. -/
@[simp, grind =] theorem posDegree_allPositive (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    posDegree (allPositiveSignature G) v = G.degree v := by
  simp [posDegree_def, G.card_neighborFinset_eq_degree v]

/-- In the all-positive signed graph, `negDegree` vanishes. -/
@[simp, grind =] theorem negDegree_allPositive (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    negDegree (allPositiveSignature G) v = 0 := by simp [negDegree_def]

/-- In the all-positive signed graph, `signedDegree` equals `(G.degree v : ℤ)`. -/
@[simp, grind =] theorem signedDegree_allPositive (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : signedDegree (allPositiveSignature G) v = (G.degree v : ℤ) := by
  simp [signedDegree_def]

/-- Every vertex has canonical mark `1` in the all-positive signed graph. -/
@[simp, grind =] theorem canonicalMark_allPositive (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : canonicalMark (allPositiveSignature G) v = 1 := by
  simp [canonicalMark_eq_neg_one_pow_negDegree]

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- At a degree-`1` vertex `u` adjacent to `r`, `canonicalMark σ u = σ.get r u h`. -/
theorem canonicalMark_of_degree_one (σ : G.EdgeLabeling ℤˣ) {r u : V}
    (hdeg : G.degree u = 1) (h : G.Adj r u) : canonicalMark σ u = σ.get r u h := by
  have hcard : (G.neighborFinset u).card = 1 := by rw [G.card_neighborFinset_eq_degree u, hdeg]
  have hmem : r ∈ G.neighborFinset u := (G.mem_neighborFinset u r).mpr h.symm
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  have hwr : r = w := Finset.mem_singleton.mp (hw ▸ hmem); subst hwr
  have heq : (G.neighborFinset u).attach = {⟨r, hmem⟩} := by
    ext x; simp only [Finset.mem_attach, Finset.mem_singleton, true_iff, Subtype.ext_iff]
    exact Finset.mem_singleton.mp (hw ▸ x.property)
  rw [canonicalMark_def, heq, Finset.prod_singleton, EdgeLabeling.get_comm]

/-- A finite signed graph `(G, σ)` is `k`-net-regular if every vertex has signed degree `k`. -/
def IsNetRegular (σ : G.EdgeLabeling ℤˣ) (k : ℤ) : Prop := ∀ v : V, signedDegree σ v = k

/-- Definitional expansion of `SimpleGraph.IsNetRegular`. -/
theorem isNetRegular_def (σ : G.EdgeLabeling ℤˣ) (k : ℤ) :
    IsNetRegular σ k = ∀ v : V, signedDegree σ v = k := rfl

/-- Characterization of `SimpleGraph.IsNetRegular`. -/
@[simp, grind =] theorem isNetRegular_iff (σ : G.EdgeLabeling ℤˣ) (k : ℤ) :
    IsNetRegular σ k ↔ ∀ v : V, signedDegree σ v = k := Iff.rfl

/-- Every vertex in a `k`-net-regular signed graph has signed degree `k`. -/
theorem IsNetRegular.signedDegree_eq {σ : G.EdgeLabeling ℤˣ} {k : ℤ}
    (h : IsNetRegular σ k) (v : V) : signedDegree σ v = k := h v

/-- A finite signed graph `(G, σ)` is `(r, k)`-co-regular if `G` is `r`-regular and `σ` is
`k`-net-regular. -/
def IsCoRegular (σ : G.EdgeLabeling ℤˣ) (r : ℕ) (k : ℤ) : Prop :=
  G.IsRegularOfDegree r ∧ IsNetRegular σ k

/-- Definitional expansion of `SimpleGraph.IsCoRegular`. -/
theorem isCoRegular_def (σ : G.EdgeLabeling ℤˣ) (r : ℕ) (k : ℤ) :
    IsCoRegular σ r k = (G.IsRegularOfDegree r ∧ IsNetRegular σ k) := rfl

/-- Characterization of `SimpleGraph.IsCoRegular`. -/
@[simp, grind =] theorem isCoRegular_iff (σ : G.EdgeLabeling ℤˣ) (r : ℕ) (k : ℤ) :
    IsCoRegular σ r k ↔ G.IsRegularOfDegree r ∧ IsNetRegular σ k := Iff.rfl

/-- A co-regular signed graph is underlying regular of degree `r`. -/
theorem IsCoRegular.isRegularOfDegree {σ : G.EdgeLabeling ℤˣ} {r : ℕ} {k : ℤ}
    (h : IsCoRegular σ r k) : G.IsRegularOfDegree r := h.1

/-- A co-regular signed graph is net-regular of net-degree `k`. -/
theorem IsCoRegular.isNetRegular {σ : G.EdgeLabeling ℤˣ} {r : ℕ} {k : ℤ}
    (h : IsCoRegular σ r k) : IsNetRegular σ k := h.2

/-- In any co-regular signed graph, all vertices have the same canonical mark. -/
theorem IsCoRegular.canonicalMark_eq {σ : G.EdgeLabeling ℤˣ} {r : ℕ} {k : ℤ}
    (h : IsCoRegular σ r k) (u v : V) : canonicalMark σ u = canonicalMark σ v := by
  have hneg : ∀ w : V, 2 * (negDegree σ w : ℤ) = (r : ℤ) - k := fun w ↦ by
    have h1 : (posDegree σ w : ℤ) + (negDegree σ w : ℤ) = (r : ℤ) := by
      exact_mod_cast (posDegree_add_negDegree σ w).trans (h.1.degree_eq w)
    have h2 : (posDegree σ w : ℤ) - (negDegree σ w : ℤ) = k := by
      simpa [signedDegree_def] using h.2.signedDegree_eq w
    linarith
  have hdeg : negDegree σ u = negDegree σ v := by have hu := hneg u; have hv := hneg v; omega
  rw [canonicalMark_eq_neg_one_pow_negDegree, canonicalMark_eq_neg_one_pow_negDegree, hdeg]

end SignedDegrees

/-! ### 2. Harary's Vertex-Potential Characterization of Balance -/

section HararyBalance

variable {V : Type*}

private lemma units_int_mul_self (x : ℤˣ) : x * x = 1 := by
  rcases Int.units_eq_one_or x with rfl | rfl <;> rfl

private lemma walk_sign_copy {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) {u v u' v' : V}
    (w : G.Walk u v) (hu : u = u') (hv : v = v') : (w.copy hu hv).sign σ = w.sign σ := by
  subst hu hv; rfl

private lemma exists_closed_subwalk_of_not_isPath {G : SimpleGraph V} :
    ∀ {x y : V} (p : G.Walk x y), ¬ p.IsPath → ∃ z : V,
      ∃ (p₁ : G.Walk x z) (c : G.Walk z z) (p₂ : G.Walk z y),
        ¬ c.Nil ∧ p = p₁.append (c.append p₂)
  | _, _, .nil, hp => absurd Walk.IsPath.nil hp
  | x, _, .cons hxt q, hp => by
    classical
    by_cases hq : q.IsPath
    · have hxq : x ∈ q.support := by
        by_contra hnot; exact hp ((Walk.cons_isPath_iff hxt q).mpr ⟨hq, hnot⟩)
      refine ⟨x, Walk.nil, Walk.cons hxt (q.takeUntil x hxq), q.dropUntil x hxq, by simp, ?_⟩
      change Walk.cons hxt q = Walk.cons hxt ((q.takeUntil x hxq).append (q.dropUntil x hxq))
      rw [Walk.take_spec]
    · obtain ⟨z, q₁, c, q₂, hcnil, rfl⟩ := exists_closed_subwalk_of_not_isPath q hq
      exact ⟨z, Walk.cons hxt q₁, c, q₂, hcnil, rfl⟩

private lemma walk_sign_eq_one_aux {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (hσ : IsBalanced σ) :
    ∀ (n : ℕ) (u : V) (w : G.Walk u u), w.length = n → w.sign σ = 1 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u w hlen; cases w with
    | nil => rfl
    | @cons _ v _ hadj p =>
      classical
      by_cases hp : p.IsPath
      · by_cases he : s(u, v) ∈ p.edges
        · have hlen1 : p.length = 1 := hp.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ he)
          cases p with
          | nil => exact absurd he (by simp)
          | @cons _ t _ hvt q => cases q with
            | nil => rw [Walk.sign_cons, Walk.sign_cons, Walk.sign_nil, mul_one,
                EdgeLabeling.get_comm]; exact units_int_mul_self _
            | cons _ _ => simp only [Walk.length_cons] at hlen1; omega
        · exact hσ (Walk.cons hadj p) (by rw [Walk.cons_isCycle_iff]; exact ⟨hp, he⟩)
      · obtain ⟨z, p₁, c, p₂, hcnil, rfl⟩ := exists_closed_subwalk_of_not_isPath p hp
        have hcpos : 0 < c.length := by
          cases c with | nil => exact absurd Walk.Nil.nil hcnil | cons _ _ => simp
        let w' : G.Walk u u := Walk.cons hadj (p₁.append p₂)
        have hlen_c : c.length < n := by
          rw [← hlen, Walk.length_cons, Walk.length_append, Walk.length_append]; omega
        have hlen_w' : w'.length < n := by
          rw [← hlen]; simp only [w', Walk.length_cons, Walk.length_append]; omega
        rw [show (Walk.cons hadj (p₁.append (c.append p₂))).sign σ = c.sign σ * w'.sign σ by
            simp only [w', Walk.sign_cons, Walk.sign_append]; ac_rfl,
          ih c.length hlen_c z c rfl, ih w'.length hlen_w' u w' rfl, mul_one]

/-- Every closed walk in a balanced signed graph has sign `+1`. -/
theorem IsBalanced.walk_sign_eq_one {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (hσ : IsBalanced σ) {u : V} (w : G.Walk u u) : w.sign σ = 1 :=
  walk_sign_eq_one_aux hσ w.length u w rfl

private lemma walk_sign_eq_mul_of_potential {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    {π : V → ℤˣ} (hπ : ∀ ⦃u v : V⦄ (h : G.Adj u v), σ.get u v h = π u * π v) :
    ∀ {u v : V} (w : G.Walk u v), w.sign σ = π u * π v
  | u, _, .nil => by rw [Walk.sign_nil, units_int_mul_self]
  | u, z, .cons (v := v) h w => by
    rw [Walk.sign_cons, hπ h, walk_sign_eq_mul_of_potential hπ w, mul_assoc,
      ← mul_assoc (π v) (π v), units_int_mul_self, one_mul]

/-- **Harary's potential characterization of balance**: `(G, σ)` is balanced iff there exists
`π : V → ℤˣ` with `σ(u, v) = π(u) π(v)` on every edge `u ~ v`. -/
theorem isBalanced_iff_exists_potential {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    IsBalanced σ ↔ ∃ π : V → ℤˣ, ∀ ⦃u v : V⦄ (h : G.Adj u v), σ.get u v h = π u * π v := by
  constructor
  · intro hσ; let base : V → V := fun v ↦ Quot.out (G.connectedComponentMk v)
    have hreach : ∀ v : V, G.Reachable (base v) v := fun v ↦ by
      rw [← ConnectedComponent.eq, show G.connectedComponentMk (base v) =
        G.connectedComponentMk v from Quot.out_eq (G.connectedComponentMk v)]
    let π : V → ℤˣ := fun v ↦ (hreach v).some.sign σ; refine ⟨π, fun {u v} huv ↦ ?_⟩
    have hbase : base u = base v := by
      dsimp only [base]; rw [ConnectedComponent.sound huv.reachable]
    let pᵤ := (hreach u).some; let pᵥ := (hreach v).some.copy hbase.symm rfl
    have hw := hσ.walk_sign_eq_one (pᵤ.append (Walk.cons huv pᵥ.reverse))
    simp only [Walk.sign_append, Walk.sign_cons, Walk.sign_reverse] at hw
    rw [walk_sign_copy σ _ hbase.symm rfl] at hw
    change π u * (σ.get u v huv * π v) = 1 at hw
    calc σ.get u v huv = π u * (π u * (σ.get u v huv * π v)) * π v := by
            rw [← mul_assoc (π u) (π u), units_int_mul_self, one_mul, mul_assoc,
              units_int_mul_self, mul_one]
      _ = π u * π v := by rw [hw, mul_one]
  · rintro ⟨π, hπ⟩ u c _; rw [walk_sign_eq_mul_of_potential hπ c, units_int_mul_self]

/-- On a finite graph `G`, `σ` is balanced iff `σ = switchSet (allPositiveSignature G) S` for
some vertex subset `S : Finset V`. -/
theorem isBalanced_iff_exists_switchSet_allPositive [Finite V] {G : SimpleGraph V}
    (σ : G.EdgeLabeling ℤˣ) :
    IsBalanced σ ↔ ∃ S : Finset V, switchSet (allPositiveSignature G) S = σ := by
  classical
  let _ := Fintype.ofFinite V
  constructor
  · intro hσ; obtain ⟨π, hπ⟩ := (isBalanced_iff_exists_potential σ).mp hσ
    refine ⟨Finset.univ.filter fun v ↦ π v = -1, EdgeLabeling.ext_get fun u v h ↦ ?_⟩
    rw [switchSet_get, allPositiveSignature_get, hπ h]; simp only [Finset.mem_filter,
      Finset.mem_univ, true_and]
    rcases Int.units_eq_one_or (π u) with hu | hu <;>
      rcases Int.units_eq_one_or (π v) with hv | hv <;> simp [hu, hv]
  · rintro ⟨S, rfl⟩; rw [isBalanced_switchSet_iff]; exact isBalanced_allPositive G

end HararyBalance

/-! ### 3. Signed Graph Matrices and Switching Conjugation -/

section SignedMatrices

variable {V : Type*}

/-- Signed adjacency matrix `A(G, σ)` over a ring `R`. -/
def signedAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ)
    (R : Type*) [Ring R] : Matrix V V R :=
  Matrix.of fun u v ↦ if h : G.Adj u v then ((σ.get u v h : ℤ) : R) else 0

/-- Definitional expansion of `SimpleGraph.signedAdjMatrix`. -/
theorem signedAdjMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ)
    (R : Type*) [Ring R] : G.signedAdjMatrix σ R =
      Matrix.of fun u v ↦ if h : G.Adj u v then ((σ.get u v h : ℤ) : R) else 0 := rfl

/-- Entrywise formula for `SimpleGraph.signedAdjMatrix`. -/
@[simp, grind =] theorem signedAdjMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R] (u v : V) :
    G.signedAdjMatrix σ R u v = if h : G.Adj u v then ((σ.get u v h : ℤ) : R) else 0 := rfl

/-- Diagonal entries of `SimpleGraph.signedAdjMatrix` vanish. -/
@[grind =] theorem signedAdjMatrix_apply_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R] (v : V) :
    G.signedAdjMatrix σ R v v = 0 := by simp [signedAdjMatrix_apply]

/-- The signed adjacency matrix of a simple graph is symmetric. -/
theorem isSymm_signedAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ)
    (R : Type*) [Ring R] : (G.signedAdjMatrix σ R).IsSymm := by
  ext u v; simp only [Matrix.transpose_apply, signedAdjMatrix_apply]; by_cases h : G.Adj u v
  · rw [dite_eq_left h.symm, dite_eq_left h, EdgeLabeling.get_comm]
  · simp [h, show ¬ G.Adj v u from fun hvu ↦ h hvu.symm]

/-- The signed adjacency matrix of a simple graph is Hermitian over any star ring `R`. -/
theorem isHermitian_signedAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R] [StarRing R] :
    (G.signedAdjMatrix σ R).IsHermitian := by
  ext u v; simp only [Matrix.conjTranspose_apply, signedAdjMatrix_apply]; by_cases h : G.Adj u v
  · rw [dite_eq_left h.symm, dite_eq_left h, star_intCast, EdgeLabeling.get_comm]
  · simp [h, show ¬ G.Adj v u from fun hvu ↦ h hvu.symm]

/-- For the all-positive signature, `G.signedAdjMatrix` equals `G.adjMatrix R`. -/
@[simp, grind =] theorem signedAdjMatrix_allPositive (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Type*) [Ring R] : G.signedAdjMatrix (allPositiveSignature G) R = G.adjMatrix R := by
  ext u v; simp only [signedAdjMatrix_apply, adjMatrix_apply]; split_ifs <;> simp

/-- Signed Laplacian matrix `L(G, σ) = D(G) - A(G, σ)` over a ring `R`. -/
def signedLapMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R] : Matrix V V R :=
  G.degMatrix R - G.signedAdjMatrix σ R

/-- Definitional expansion of `SimpleGraph.signedLapMatrix`. -/
theorem signedLapMatrix_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R] :
    G.signedLapMatrix σ R = G.degMatrix R - G.signedAdjMatrix σ R := rfl

/-- Diagonal entry `(v, v)` of `G.signedLapMatrix σ R` equals `G.degree v`. -/
@[simp, grind =] theorem signedLapMatrix_apply_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R] (v : V) :
    G.signedLapMatrix σ R v v = G.degree v := by simp [signedLapMatrix_def, degMatrix]

/-- Off-diagonal entry `(u, v)` (`u ≠ v`) of `G.signedLapMatrix σ R`. -/
@[simp, grind =] theorem signedLapMatrix_apply_ne [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R] {u v : V} (h : u ≠ v) :
    G.signedLapMatrix σ R u v = if hadj : G.Adj u v then -((σ.get u v hadj : ℤ) : R) else 0 := by
  by_cases hadj : G.Adj u v <;> simp [signedLapMatrix_def, degMatrix, h, hadj]

/-- The signed Laplacian matrix `G.signedLapMatrix σ R` is symmetric. -/
theorem isSymm_signedLapMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R] :
    (G.signedLapMatrix σ R).IsSymm := (G.isSymm_degMatrix R).sub (G.isSymm_signedAdjMatrix σ R)

/-- The signed Laplacian matrix `G.signedLapMatrix σ R` is Hermitian over any star ring `R`. -/
theorem isHermitian_signedLapMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R] [StarRing R] :
    (G.signedLapMatrix σ R).IsHermitian :=
  (G.isHermitian_degMatrix R).sub (G.isHermitian_signedAdjMatrix σ R)

/-- For the all-positive signature, `G.signedLapMatrix` equals `G.lapMatrix R`. -/
@[simp, grind =] theorem signedLapMatrix_allPositive [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Type*) [Ring R] :
    G.signedLapMatrix (allPositiveSignature G) R = G.lapMatrix R := by
  rw [signedLapMatrix_def, signedAdjMatrix_allPositive, lapMatrix]

/-- Signed signless Laplacian matrix `Q(G, σ) = D(G) + A(G, σ)` over a ring `R`. -/
def signedSignlessLapMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R] : Matrix V V R :=
  G.degMatrix R + G.signedAdjMatrix σ R

/-- Definitional expansion of `SimpleGraph.signedSignlessLapMatrix`. -/
theorem signedSignlessLapMatrix_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R] :
    G.signedSignlessLapMatrix σ R = G.degMatrix R + G.signedAdjMatrix σ R := rfl

/-- Diagonal entry `(v, v)` of `G.signedSignlessLapMatrix σ R` equals `G.degree v`. -/
@[simp, grind =] theorem signedSignlessLapMatrix_apply_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R]
    (v : V) : G.signedSignlessLapMatrix σ R v v = G.degree v := by
  simp [signedSignlessLapMatrix_def, degMatrix]

/-- Off-diagonal entry `(u, v)` (`u ≠ v`) of `G.signedSignlessLapMatrix σ R`. -/
@[simp, grind =] theorem signedSignlessLapMatrix_apply_ne [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R]
    {u v : V} (h : u ≠ v) : G.signedSignlessLapMatrix σ R u v =
      if hadj : G.Adj u v then ((σ.get u v hadj : ℤ) : R) else 0 := by
  simp [signedSignlessLapMatrix_def, degMatrix, h]

/-- The signed signless Laplacian matrix `G.signedSignlessLapMatrix σ R` is symmetric. -/
theorem isSymm_signedSignlessLapMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R] :
    (G.signedSignlessLapMatrix σ R).IsSymm :=
  (G.isSymm_degMatrix R).add (G.isSymm_signedAdjMatrix σ R)

/-- The signed signless Laplacian matrix `G.signedSignlessLapMatrix σ R` is Hermitian over `R`. -/
theorem isHermitian_signedSignlessLapMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R] [StarRing R] :
    (G.signedSignlessLapMatrix σ R).IsHermitian :=
  (G.isHermitian_degMatrix R).add (G.isHermitian_signedAdjMatrix σ R)

/-- For the all-positive signature, `G.signedSignlessLapMatrix` equals `G.signlessLapMatrix R`. -/
@[simp, grind =] theorem signedSignlessLapMatrix_allPositive [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [Ring R] :
    G.signedSignlessLapMatrix (allPositiveSignature G) R = G.signlessLapMatrix R := by
  rw [signedSignlessLapMatrix_def, signedAdjMatrix_allPositive, signlessLapMatrix_def]

/-- Entrywise action of `G.signedAdjMatrix σ R` on `1` equals `signedDegree σ v`. -/
theorem signedAdjMatrix_mulVec_one_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R] (v : V) :
    (G.signedAdjMatrix σ R *ᵥ (1 : V → R)) v = (signedDegree σ v : R) := by
  classical
  let f : V → R := fun u ↦ if h : G.Adj v u then ((σ.get v u h : ℤ) : R) else 0
  have hsum : ∑ u : V, f u = ∑ u ∈ (G.neighborFinset v).attach,
      ((σ.get v u.val ((G.mem_neighborFinset v u.val).mp u.property) : ℤ) : R) := by
    have hfilt : (Finset.univ.filter fun u : V ↦ G.Adj v u) = G.neighborFinset v := by
      ext u; simp [mem_neighborFinset]
    have h1 : ∑ u : V, f u = ∑ u ∈ G.neighborFinset v, f u := by
      rw [← hfilt, Finset.sum_filter]
      exact Finset.sum_congr rfl fun u _ ↦ by dsimp only [f]; split_ifs <;> rfl
    rw [h1, ← Finset.sum_attach (G.neighborFinset v) f]
    exact Finset.sum_congr rfl fun u _ ↦ dite_eq_left ((G.mem_neighborFinset v u.val).mp u.property)
  rw [show (G.signedAdjMatrix σ R *ᵥ (1 : V → R)) v = ∑ u : V, f u by
    simp [Matrix.mulVec, dotProduct, f, signedAdjMatrix_apply],
    hsum, ← Int.cast_sum, ← signedDegree_eq_sum]

/-- Action of `G.signedAdjMatrix σ R` on `1 : V → R`. -/
theorem signedAdjMatrix_mulVec_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R] :
    G.signedAdjMatrix σ R *ᵥ (1 : V → R) = fun v ↦ (signedDegree σ v : R) :=
  funext (G.signedAdjMatrix_mulVec_one_apply σ R)

/-- In a `k`-net-regular signed graph, `1` is a `k`-eigenvector of `G.signedAdjMatrix σ R`. -/
theorem IsNetRegular.signedAdjMatrix_mulVec_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} {k : ℤ} (h : IsNetRegular σ k)
    (R : Type*) [Ring R] : G.signedAdjMatrix σ R *ᵥ (1 : V → R) = (k : R) • (1 : V → R) := by
  ext v; simp [G.signedAdjMatrix_mulVec_one_apply σ R v, h.signedDegree_eq v]

/-- In an `(r, k)`-co-regular signed graph, `1` is an `(r + k)`-eigenvector of `Q(G, σ)`. -/
theorem IsCoRegular.signedSignlessLapMatrix_mulVec_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} {r : ℕ} {k : ℤ}
    (h : IsCoRegular σ r k) (R : Type*) [Ring R] :
    G.signedSignlessLapMatrix σ R *ᵥ (1 : V → R) = ((r : R) + (k : R)) • (1 : V → R) := by
  rw [signedSignlessLapMatrix_def, Matrix.add_mulVec, h.isNetRegular.signedAdjMatrix_mulVec_one R]
  ext v; simp [degMatrix_mulVec_apply, h.isRegularOfDegree.degree_eq v]

/-- In an `(r, k)`-co-regular signed graph, `1` is an `(r - k)`-eigenvector of `L(G, σ)`. -/
theorem IsCoRegular.signedLapMatrix_mulVec_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} {r : ℕ} {k : ℤ}
    (h : IsCoRegular σ r k) (R : Type*) [Ring R] :
    G.signedLapMatrix σ R *ᵥ (1 : V → R) = ((r : R) - (k : R)) • (1 : V → R) := by
  rw [signedLapMatrix_def, Matrix.sub_mulVec, h.isNetRegular.signedAdjMatrix_mulVec_one R]
  ext v; simp [degMatrix_mulVec_apply, h.isRegularOfDegree.degree_eq v]

/-- Diagonal switching matrix `diag(π(u))` associated with `π : V → ℤˣ`. -/
def signDiagMatrix [DecidableEq V] (π : V → ℤˣ) (R : Type*) [Ring R] : Matrix V V R :=
  Matrix.diagonal fun u ↦ ((π u : ℤ) : R)

/-- Definitional expansion of `SimpleGraph.signDiagMatrix`. -/
theorem signDiagMatrix_def [DecidableEq V] (π : V → ℤˣ) (R : Type*) [Ring R] :
    signDiagMatrix π R = Matrix.diagonal fun u ↦ ((π u : ℤ) : R) := rfl

/-- Diagonal entry of `SimpleGraph.signDiagMatrix`. -/
@[simp, grind =] theorem signDiagMatrix_apply_eq [DecidableEq V] (π : V → ℤˣ) (R : Type*)
    [Ring R] (u : V) : signDiagMatrix π R u u = ((π u : ℤ) : R) := by simp [signDiagMatrix_def]

/-- Off-diagonal entry of `SimpleGraph.signDiagMatrix`. -/
@[simp, grind =] theorem signDiagMatrix_apply_ne [DecidableEq V] (π : V → ℤˣ) (R : Type*)
    [Ring R] {u v : V} (h : u ≠ v) : signDiagMatrix π R u v = 0 := by
  simp [signDiagMatrix_def, h]

/-- `signDiagMatrix π R` is self-inverse (`D * D = 1`). -/
@[simp, grind =] theorem signDiagMatrix_mul_self [Fintype V] [DecidableEq V] (π : V → ℤˣ)
    (R : Type*) [Ring R] : signDiagMatrix π R * signDiagMatrix π R = 1 := by
  rw [signDiagMatrix_def, Matrix.diagonal_mul_diagonal]
  ext u v; by_cases huv : u = v
  · subst huv; rcases Int.units_eq_one_or (π u) with h | h <;> simp [h]
  · simp [huv]

/-- Every `signDiagMatrix π R` is a matrix unit. -/
theorem isUnit_signDiagMatrix [Fintype V] [DecidableEq V] (π : V → ℤˣ) (R : Type*) [Ring R] :
    IsUnit (signDiagMatrix π R) :=
  ⟨⟨signDiagMatrix π R, signDiagMatrix π R,
    signDiagMatrix_mul_self π R, signDiagMatrix_mul_self π R⟩, rfl⟩

/-- `signDiagMatrix π R` is symmetric. -/
@[simp] theorem signDiagMatrix_transpose [DecidableEq V] (π : V → ℤˣ) (R : Type*) [Ring R] :
    (signDiagMatrix π R)ᵀ = signDiagMatrix π R := by
  rw [signDiagMatrix_def, Matrix.diagonal_transpose]

/-- Conjugating `G.signedAdjMatrix σ R` by `signDiagMatrix π R` yields `G.signedAdjMatrix τ R`. -/
theorem signDiagMatrix_mul_signedAdjMatrix_mul [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (π : V → ℤˣ) {σ τ : G.EdgeLabeling ℤˣ}
    (hστ : ∀ ⦃u v : V⦄ (h : G.Adj u v), τ.get u v h = π u * σ.get u v h * π v)
    (R : Type*) [Ring R] :
    signDiagMatrix π R * G.signedAdjMatrix σ R * signDiagMatrix π R = G.signedAdjMatrix τ R := by
  ext u v; rw [signDiagMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [signedAdjMatrix_apply]; by_cases hadj : G.Adj u v
  · simp only [hadj, ↓reduceDIte, hστ hadj]; push_cast; rfl
  · simp [hadj]

private lemma signDiagMatrix_mul_degMatrix_mul [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (π : V → ℤˣ) (R : Type*) [Ring R] :
    signDiagMatrix π R * G.degMatrix R * signDiagMatrix π R = G.degMatrix R := by
  rw [signDiagMatrix_def, degMatrix, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext u v; by_cases huv : u = v
  · subst huv; rcases Int.units_eq_one_or (π u) with h | h <;> simp [h]
  · simp [huv]

/-- Conjugating `G.signedLapMatrix σ R` by `signDiagMatrix π R` yields `G.signedLapMatrix τ R`. -/
theorem signDiagMatrix_mul_signedLapMatrix_mul [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (π : V → ℤˣ) {σ τ : G.EdgeLabeling ℤˣ}
    (hστ : ∀ ⦃u v : V⦄ (h : G.Adj u v), τ.get u v h = π u * σ.get u v h * π v)
    (R : Type*) [Ring R] :
    signDiagMatrix π R * G.signedLapMatrix σ R * signDiagMatrix π R = G.signedLapMatrix τ R := by
  rw [signedLapMatrix_def, signedLapMatrix_def, Matrix.mul_sub, Matrix.sub_mul,
    signDiagMatrix_mul_degMatrix_mul, signDiagMatrix_mul_signedAdjMatrix_mul π hστ R]

/-- Conjugating `G.signedSignlessLapMatrix σ R` by `signDiagMatrix π R`. -/
theorem signDiagMatrix_mul_signedSignlessLapMatrix_mul [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (π : V → ℤˣ) {σ τ : G.EdgeLabeling ℤˣ}
    (hστ : ∀ ⦃u v : V⦄ (h : G.Adj u v), τ.get u v h = π u * σ.get u v h * π v)
    (R : Type*) [Ring R] : signDiagMatrix π R * G.signedSignlessLapMatrix σ R *
      signDiagMatrix π R = G.signedSignlessLapMatrix τ R := by
  rw [signedSignlessLapMatrix_def, signedSignlessLapMatrix_def, Matrix.mul_add, Matrix.add_mul,
    signDiagMatrix_mul_degMatrix_mul, signDiagMatrix_mul_signedAdjMatrix_mul π hστ R]

private lemma switchSet_get_eq_mul_potential {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ)
    (S : Finset V) [DecidablePred (· ∈ S)] {u v : V} (h : G.Adj u v) :
    (switchSet σ S).get u v h = (fun x ↦ if x ∈ S then (-1 : ℤˣ) else 1) u * σ.get u v h *
      (fun x ↦ if x ∈ S then (-1 : ℤˣ) else 1) v := by
  rw [switchSet_get]; by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]

/-- Vertex-set switching conjugates `G.signedAdjMatrix σ R` by a `±1` diagonal matrix. -/
theorem signDiagMatrix_switchSet_mul_signedAdjMatrix_mul [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (S : Finset V)
    [DecidablePred (· ∈ S)] (R : Type*) [Ring R] :
    signDiagMatrix (fun x ↦ if x ∈ S then (-1 : ℤˣ) else 1) R * G.signedAdjMatrix σ R *
      signDiagMatrix (fun x ↦ if x ∈ S then (-1 : ℤˣ) else 1) R =
      G.signedAdjMatrix (switchSet σ S) R :=
  signDiagMatrix_mul_signedAdjMatrix_mul _ (fun _ _ h ↦ switchSet_get_eq_mul_potential σ S h) R

/-- Vertex-set switching conjugates `G.signedLapMatrix σ R` by a `±1` diagonal matrix. -/
theorem signDiagMatrix_switchSet_mul_signedLapMatrix_mul [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (S : Finset V)
    [DecidablePred (· ∈ S)] (R : Type*) [Ring R] :
    signDiagMatrix (fun x ↦ if x ∈ S then (-1 : ℤˣ) else 1) R * G.signedLapMatrix σ R *
      signDiagMatrix (fun x ↦ if x ∈ S then (-1 : ℤˣ) else 1) R =
      G.signedLapMatrix (switchSet σ S) R :=
  signDiagMatrix_mul_signedLapMatrix_mul _ (fun _ _ h ↦ switchSet_get_eq_mul_potential σ S h) R

/-- Vertex-set switching conjugates `G.signedSignlessLapMatrix σ R` by a `±1` diagonal matrix. -/
theorem signDiagMatrix_switchSet_mul_signedSignlessLapMatrix_mul [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (S : Finset V)
    [DecidablePred (· ∈ S)] (R : Type*) [Ring R] :
    signDiagMatrix (fun x ↦ if x ∈ S then (-1 : ℤˣ) else 1) R * G.signedSignlessLapMatrix σ R *
      signDiagMatrix (fun x ↦ if x ∈ S then (-1 : ℤˣ) else 1) R =
      G.signedSignlessLapMatrix (switchSet σ S) R :=
  signDiagMatrix_mul_signedSignlessLapMatrix_mul _
    (fun _ _ h ↦ switchSet_get_eq_mul_potential σ S h) R

/-- Conjugating any square matrix by `signDiagMatrix π R` preserves its charpoly. -/
theorem charpoly_conj_signDiagMatrix [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]
    (π : V → ℤˣ) (M : Matrix V V R) :
    (signDiagMatrix π R * M * signDiagMatrix π R).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, signDiagMatrix_mul_self, Matrix.one_mul]

/-- Balanced signed adjacency charpoly equals `adjMatrix` charpoly. -/
theorem IsBalanced.charpoly_signedAdjMatrix_eq [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} (hσ : IsBalanced σ)
    (R : Type*) [CommRing R] : (G.signedAdjMatrix σ R).charpoly = (G.adjMatrix R).charpoly := by
  obtain ⟨π, hπ⟩ := (isBalanced_iff_exists_potential σ).mp hσ
  rw [← charpoly_conj_signDiagMatrix π (G.adjMatrix R), ← signedAdjMatrix_allPositive,
    signDiagMatrix_mul_signedAdjMatrix_mul π (τ := σ)
      (fun _ _ h ↦ by simpa [allPositiveSignature_get] using hπ h) R]

/-- Balanced signed signless Laplacian charpoly equals `signlessLapMatrix` charpoly. -/
theorem IsBalanced.charpoly_signedSignlessLapMatrix_eq [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} (hσ : IsBalanced σ)
    (R : Type*) [CommRing R] :
    (G.signedSignlessLapMatrix σ R).charpoly = (G.signlessLapMatrix R).charpoly := by
  obtain ⟨π, hπ⟩ := (isBalanced_iff_exists_potential σ).mp hσ
  rw [← charpoly_conj_signDiagMatrix π (G.signlessLapMatrix R),
    ← signedSignlessLapMatrix_allPositive, signDiagMatrix_mul_signedSignlessLapMatrix_mul π
      (τ := σ) (fun _ _ h ↦ by simpa [allPositiveSignature_get] using hπ h) R]

/-- Balanced signed Laplacian charpoly equals `lapMatrix` charpoly. -/
theorem IsBalanced.charpoly_signedLapMatrix_eq [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} (hσ : IsBalanced σ)
    (R : Type*) [CommRing R] : (G.signedLapMatrix σ R).charpoly = (G.lapMatrix R).charpoly := by
  obtain ⟨π, hπ⟩ := (isBalanced_iff_exists_potential σ).mp hσ
  rw [← charpoly_conj_signDiagMatrix π (G.lapMatrix R), ← signedLapMatrix_allPositive,
    signDiagMatrix_mul_signedLapMatrix_mul π (τ := σ)
      (fun _ _ h ↦ by simpa [allPositiveSignature_get] using hπ h) R]

end SignedMatrices

end SimpleGraph

/-! ### 4. Coronal over `RatFunc F` and Schur-Complement / Spectral Polynomial Formulas -/

namespace Matrix

section CoronalAndSchur

variable {V F : Type*} [Fintype V] [DecidableEq V] [Field F]

/-- The coronal `Γ_M(μ) = μᵀ (X I - M)⁻¹ μ` in `RatFunc F`. -/
noncomputable def coronal (M : Matrix V V F) (μ : V → F) : RatFunc F :=
  (fun i ↦ RatFunc.C (μ i)) ⬝ᵥ (((RatFunc.X : RatFunc F) • (1 : Matrix V V (RatFunc F)) -
    M.map (RatFunc.C (K := F)))⁻¹ *ᵥ fun i ↦ RatFunc.C (μ i))

/-- Definitional expansion of `Matrix.coronal`. -/
theorem coronal_def (M : Matrix V V F) (μ : V → F) : M.coronal μ =
    (fun i ↦ RatFunc.C (μ i)) ⬝ᵥ (((RatFunc.X : RatFunc F) • (1 : Matrix V V (RatFunc F)) -
      M.map (RatFunc.C (K := F)))⁻¹ *ᵥ fun i ↦ RatFunc.C (μ i)) := rfl

private lemma X_smul_one_sub_map_C_eq_map_charmatrix (M : Matrix V V F) :
    (RatFunc.X : RatFunc F) • (1 : Matrix V V (RatFunc F)) - M.map (RatFunc.C (K := F)) =
      (M.charmatrix).map (algebraMap F[X] (RatFunc F)) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [Matrix.charmatrix_apply_eq]
  · simp [hij]

/-- The determinant of `RatFunc.X • 1 - M.map RatFunc.C` equals `algebraMap M.charpoly`. -/
theorem det_X_smul_one_sub_ratFunc (M : Matrix V V F) :
    ((RatFunc.X : RatFunc F) • (1 : Matrix V V (RatFunc F)) - M.map (RatFunc.C (K := F))).det =
      algebraMap F[X] (RatFunc F) M.charpoly := by
  rw [X_smul_one_sub_map_C_eq_map_charmatrix, Matrix.charpoly, RingHom.map_det,
    RingHom.mapMatrix_apply]

/-- For every `M : Matrix V V F`, `(RatFunc.X : RatFunc F) • 1 - M.map RatFunc.C` is a unit. -/
theorem isUnit_X_smul_one_sub_ratFunc (M : Matrix V V F) : IsUnit
    ((RatFunc.X : RatFunc F) • (1 : Matrix V V (RatFunc F)) - M.map (RatFunc.C (K := F))) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_X_smul_one_sub_ratFunc, isUnit_iff_ne_zero]
  intro h
  exact (Matrix.charpoly_monic M).ne_zero (RatFunc.algebraMap_injective F (by simpa using h))

/-- If `M *ᵥ μ = lam • μ`, then `M.coronal μ = RatFunc.C (μ ⬝ᵥ μ) / (RatFunc.X - RatFunc.C lam)`.
-/
theorem coronal_eq_div_of_mulVec {M : Matrix V V F} {μ : V → F} {lam : F} (h : M *ᵥ μ = lam • μ) :
    M.coronal μ = RatFunc.C (μ ⬝ᵥ μ) / (RatFunc.X - RatFunc.C lam) := by
  let A : Matrix V V (RatFunc F) :=
    (RatFunc.X : RatFunc F) • (1 : Matrix V V (RatFunc F)) - M.map (RatFunc.C (K := F))
  let u : V → RatFunc F := fun i ↦ RatFunc.C (μ i)
  have hAu : A *ᵥ u = (RatFunc.X - RatFunc.C lam) • u := by
    ext i; have hi := congrFun h i
    have hM : (M.map (RatFunc.C (K := F)) *ᵥ u) i = RatFunc.C lam * RatFunc.C (μ i) := by
      calc (M.map (RatFunc.C (K := F)) *ᵥ u) i = RatFunc.C (∑ j : V, M i j * μ j) := by
              simp [u, Matrix.mulVec, dotProduct, map_sum, map_mul]
        _ = RatFunc.C lam * RatFunc.C (μ i) := by
              change RatFunc.C ((M *ᵥ μ) i) = _; rw [hi, Pi.smul_apply, smul_eq_mul, map_mul]
    simp only [A, u, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hM]; ring
  have hXne : (RatFunc.X : RatFunc F) - RatFunc.C lam ≠ 0 := fun h0 ↦ Polynomial.X_sub_C_ne_zero lam
    (RatFunc.algebraMap_injective F (by simpa [RatFunc.algebraMap_eq_C] using h0))
  have hunit : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_X_smul_one_sub_ratFunc M)
  have hinv_u : A⁻¹ *ᵥ u = ((RatFunc.X : RatFunc F) - RatFunc.C lam)⁻¹ • u := by
    have h1 : A⁻¹ *ᵥ (A *ᵥ u) = u := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec]
    rw [hAu, Matrix.mulVec_smul] at h1
    rw [← inv_smul_smul₀ hXne (A⁻¹ *ᵥ u), h1]
  rw [coronal_def]; change u ⬝ᵥ (A⁻¹ *ᵥ u) = _
  rw [hinv_u, dotProduct_smul, smul_eq_mul, div_eq_inv_mul]
  congr 1; simp only [u, dotProduct, map_sum, map_mul]

/-- Orthogonal conjugation invariance of `Matrix.coronal`. -/
theorem coronal_conj_orthogonal (M : Matrix V V F) {P : Matrix V V F}
    (hPT : Pᵀ * P = 1) (hTP : P * Pᵀ = 1) (μ : V → F) :
    (P * M * Pᵀ).coronal (P *ᵥ μ) = M.coronal μ := by
  let PC := P.map (RatFunc.C (K := F)); let PTC := Pᵀ.map (RatFunc.C (K := F))
  have hPCT : PC * PTC = 1 := by
    calc PC * PTC = (P * Pᵀ).map (RatFunc.C (K := F)) := by simp [PC, PTC, Matrix.map_mul]
      _ = 1 := by rw [hTP]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have hPTC : PTC * PC = 1 := by
    calc PTC * PC = (Pᵀ * P).map (RatFunc.C (K := F)) := by simp [PC, PTC, Matrix.map_mul]
      _ = 1 := by rw [hPT]; exact Matrix.map_one _ (map_zero _) (map_one _)
  let A : Matrix V V (RatFunc F) := (RatFunc.X : RatFunc F) • 1 - M.map (RatFunc.C (K := F))
  have hAconj : (RatFunc.X : RatFunc F) • (1 : Matrix V V (RatFunc F)) -
      (P * M * Pᵀ).map (RatFunc.C (K := F)) = PC * A * PTC := by
    calc (RatFunc.X : RatFunc F) • (1 : Matrix V V (RatFunc F)) -
          (P * M * Pᵀ).map (RatFunc.C (K := F))
        = PC * ((RatFunc.X : RatFunc F) • 1) * PTC - PC * M.map (RatFunc.C (K := F)) * PTC := by
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hPCT,
              Matrix.map_mul, Matrix.map_mul]
      _ = PC * A * PTC := by rw [Matrix.mul_sub, Matrix.sub_mul]
  have hAinv : (PC * A * PTC)⁻¹ = PC * A⁻¹ * PTC := by
    have hAunit : IsUnit A.det :=
      (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_X_smul_one_sub_ratFunc M)
    refine Matrix.inv_eq_right_inv ?_
    calc (PC * A * PTC) * (PC * A⁻¹ * PTC) = PC * (A * (PTC * PC) * A⁻¹) * PTC := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hPTC, Matrix.mul_one, Matrix.mul_nonsing_inv A hAunit, Matrix.mul_one, hPCT]
  let u : V → RatFunc F := fun i ↦ RatFunc.C (μ i)
  have hu : (fun i ↦ RatFunc.C ((P *ᵥ μ) i)) = PC *ᵥ u := by
    ext i; simp [PC, u, Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hPCT_eq : PCᵀ = PTC := by ext i j; simp [PC, PTC]
  rw [coronal_def, hAconj, hAinv, hu, Matrix.mulVec_mulVec, Matrix.mul_assoc, hPTC, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPCT_eq,
    Matrix.mulVec_mulVec, hPTC, Matrix.one_mulVec]; rfl

/-- Diagonal `±1`-conjugation invariance of `Matrix.coronal`. -/
theorem coronal_conj_diagonal (M : Matrix V V F) {d : V → F} (hd : ∀ i, d i * d i = 1)
    (μ : V → F) :
    (Matrix.diagonal d * M * Matrix.diagonal d).coronal (fun i ↦ d i * μ i) = M.coronal μ := by
  let P := Matrix.diagonal d
  have hPP : P * P = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simp [hd i]
    · simp [hij]
  have hPT : Pᵀ = P := Matrix.diagonal_transpose d
  have hvec : P *ᵥ μ = fun i ↦ d i * μ i := by ext i; simp [P, Matrix.mulVec_diagonal]
  have hcor := coronal_conj_orthogonal M (by rw [hPT]; exact hPP) (by rw [hPT]; exact hPP) μ
  rwa [hPT, hvec] at hcor

/-- Schur-complement formula for the characteristic polynomial of a `2 × 2` block matrix over
`RatFunc F`. -/
theorem algebraMap_charpoly_fromBlocks {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] (A : Matrix V₁ V₁ F) (B : Matrix V₁ V₂ F) (C : Matrix V₂ V₁ F)
    (D : Matrix V₂ V₂ F) :
    algebraMap F[X] (RatFunc F) (fromBlocks A B C D).charpoly =
      algebraMap F[X] (RatFunc F) D.charpoly *
        ((RatFunc.X : RatFunc F) • (1 : Matrix V₁ V₁ (RatFunc F)) - A.map (RatFunc.C (K := F)) -
          (B.map (RatFunc.C (K := F))) * ((RatFunc.X : RatFunc F) •
            (1 : Matrix V₂ V₂ (RatFunc F)) - D.map (RatFunc.C (K := F)))⁻¹ *
            (C.map (RatFunc.C (K := F)))).det := by
  let f : F[X] →+* RatFunc F := algebraMap F[X] (RatFunc F)
  let M₂₂ := (RatFunc.X : RatFunc F) • (1 : Matrix V₂ V₂ (RatFunc F)) - D.map (RatFunc.C (K := F))
  have hmap : (fromBlocks A B C D).charmatrix.map f =
      fromBlocks ((RatFunc.X : RatFunc F) • (1 : Matrix V₁ V₁ (RatFunc F)) -
          A.map (RatFunc.C (K := F)))
        (-(B.map (RatFunc.C (K := F)))) (-(C.map (RatFunc.C (K := F)))) M₂₂ := by
    rw [Matrix.charmatrix_fromBlocks]; ext (i | i) (j | j)
    · by_cases hij : i = j
      · subst hij; simp [f]
      · simp [f, hij]
    · simp [f]
    · simp [f]
    · by_cases hij : i = j
      · subst hij; simp [f, M₂₂]
      · simp [f, M₂₂, hij]
  have hchar : f (fromBlocks A B C D).charpoly = ((fromBlocks A B C D).charmatrix.map f).det := by
    rw [Matrix.charpoly, RingHom.map_det, RingHom.mapMatrix_apply]
  obtain ⟨_⟩ := (isUnit_X_smul_one_sub_ratFunc D).nonempty_invertible
  rw [hchar, hmap, Matrix.det_fromBlocks₂₂, det_X_smul_one_sub_ratFunc, invOf_eq_nonsing_inv]
  simp [M₂₂, Matrix.mul_assoc]

end CoronalAndSchur

section QuadPolyDet

private lemma eval_list_prod_X_sub_C {K : Type*} [Field K] (rs : List K) (x : K) :
    (rs.map fun r ↦ Polynomial.X - Polynomial.C r).prod.eval x = (rs.map fun r ↦ x - r).prod := by
  induction rs with | nil => simp | cons r rs ih => simp [ih]

private lemma det_aeval_C_mul_list_prod {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    (M : Matrix V V K) (α : Fin (Fintype.card V) → K)
    (hchar : M.charpoly = ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (α i)))
    (l : K) (rs : List K) :
    (Polynomial.aeval M
        (Polynomial.C l * (rs.map fun r ↦ Polynomial.X - Polynomial.C r).prod)).det =
      ∏ i : Fin (Fintype.card V), (l * (rs.map fun r ↦ α i - r).prod) := by
  induction rs with
  | nil => simp [Algebra.algebraMap_eq_smul_one]
  | cons r rs ih =>
    have hsplit : Polynomial.C l * ((r :: rs).map fun s ↦ Polynomial.X - Polynomial.C s).prod =
        (Polynomial.X - Polynomial.C r) *
          (Polynomial.C l * (rs.map fun s ↦ Polynomial.X - Polynomial.C s).prod) := by
      simp only [List.map_cons, List.prod_cons]; ring
    have hdet : (M - r • (1 : Matrix V V K)).det = ∏ i : Fin (Fintype.card V), (α i - r) := by
      have hneg : M - r • (1 : Matrix V V K) = -(Matrix.scalar V r - M) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hneg, Matrix.det_neg, ← Matrix.eval_charpoly M r, hchar, Polynomial.eval_prod,
        show (-1 : K) ^ Fintype.card V = ∏ _i : Fin (Fintype.card V), (-1 : K) by simp,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [sub_eq_add_neg]
    rw [hsplit, map_mul, Matrix.det_mul, ih,
      show Polynomial.aeval M (Polynomial.X - Polynomial.C r) = M - r • 1 by
        simp [Algebra.algebraMap_eq_smul_one], hdet, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by simp only [List.map_cons, List.prod_cons]; ring

/-- Over any field `F`, if `M.charpoly = ∏ i, (X - C (α i))`, then for any `a b c : RatFunc F`,
`det (a • 1 + b • M.map C + c • (M.map C)^2) = ∏ i, (a + b * C (α i) + c * C (α i)^2)`. -/
theorem det_quad_poly_ratFunc_of_charpoly_eq {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (M : Matrix V V F) (α : Fin (Fintype.card V) → F)
    (hchar : M.charpoly = ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (α i)))
    (a b c : RatFunc F) :
    (a • (1 : Matrix V V (RatFunc F)) + b • M.map (RatFunc.C (K := F)) +
        c • (M.map (RatFunc.C (K := F))) ^ 2).det =
      ∏ i : Fin (Fintype.card V), (a + b * RatFunc.C (α i) + c * RatFunc.C (α i) ^ 2) := by
  let p : (RatFunc F)[X] := Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
    Polynomial.C a
  by_cases hp : p = 0
  · have ha : a = 0 := by simpa [p] using congrArg (fun q : (RatFunc F)[X] ↦ q.coeff 0) hp
    have hb : b = 0 := by simpa [p] using congrArg (fun q : (RatFunc F)[X] ↦ q.coeff 1) hp
    have hc : c = 0 := by simpa [p] using congrArg (fun q : (RatFunc F)[X] ↦ q.coeff 2) hp
    subst ha hb hc; simp only [zero_smul, add_zero, zero_mul]
    rcases isEmpty_or_nonempty V with hV | hV
    · rw [Matrix.det_isEmpty, Finset.prod_eq_one]
      intro i; exact absurd (Fin.pos i) (by simp [Fintype.card_eq_zero])
    · have : Nonempty V := hV
      rw [Matrix.det_zero, Finset.prod_eq_zero (Finset.mem_univ ⟨0, Fintype.card_pos⟩) rfl]
  · let K := p.SplittingField; let ι : RatFunc F →+* K := algebraMap (RatFunc F) K
    apply RingHom.injective ι; let MK : Matrix V V K := M.map (ι.comp (RatFunc.C (K := F)))
    have hsplit : (p.map ι).Splits := Polynomial.SplittingField.splits p
    obtain ⟨rs, hrs⟩ := Quotient.exists_rep (p.map ι).roots
    change (rs : Multiset K) = (p.map ι).roots at hrs
    have hpmap : p.map ι = Polynomial.C (p.map ι).leadingCoeff *
        (rs.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
      have heq := hsplit.eq_prod_roots; rw [← hrs] at heq
      simpa only [Multiset.map_coe, Multiset.prod_coe] using heq
    have hMK : MK.charpoly =
        ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (ι (RatFunc.C (α i)))) := by
      rw [show MK = M.map (ι.comp (RatFunc.C (K := F))) from rfl, Matrix.charpoly_map, hchar,
        Polynomial.map_prod]; exact Finset.prod_congr rfl fun i _ ↦ by simp
    have hmat : ((a • (1 : Matrix V V (RatFunc F)) + b • M.map (RatFunc.C (K := F)) +
          c • (M.map (RatFunc.C (K := F))) ^ 2).map ι) = Polynomial.aeval MK (p.map ι) := by
      have hadd (X Y : Matrix V V (RatFunc F)) : (X + Y).map ι = X.map ι + Y.map ι :=
        Matrix.ext fun _ _ ↦ map_add ι _ _
      have hsmul (r : RatFunc F) (X : Matrix V V (RatFunc F)) : (r • X).map ι = ι r • X.map ι :=
        Matrix.ext fun _ _ ↦ map_mul ι _ _
      have hM : (M.map (RatFunc.C (K := F))).map ι = MK := Matrix.ext fun _ _ ↦ rfl
      have hM2 : ((M.map (RatFunc.C (K := F))) ^ 2).map ι = MK ^ 2 := by
        rw [sq, sq, Matrix.map_mul, hM]
      rw [hadd, hadd, hsmul, hsmul, hsmul, Matrix.map_one _ (map_zero _) (map_one _), hM, hM2]
      simp only [p, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_X, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; abel
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmat, hpmap,
      det_aeval_C_mul_list_prod MK _ hMK, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have heval := congrArg (fun q : K[X] ↦ q.eval (ι (RatFunc.C (α i)))) hpmap
    simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_list_prod_X_sub_C] at heval
    rw [← heval]; simp only [p, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, map_add, map_mul, map_pow]; ring

/-- Over `ℝ`, for a Hermitian matrix `M`, `det (a • 1 + b • M.map C + c • (M.map C)^2)` factors
over `hM.eigenvalues₀`. -/
theorem IsHermitian.det_quad_poly_ratFunc {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) (a b c : RatFunc ℝ) :
    (a • (1 : Matrix V V (RatFunc ℝ)) + b • M.map (RatFunc.C (K := ℝ)) +
        c • (M.map (RatFunc.C (K := ℝ))) ^ 2).det =
      ∏ i : Fin (Fintype.card V),
        (a + b * RatFunc.C (hM.eigenvalues₀ i) + c * RatFunc.C (hM.eigenvalues₀ i) ^ 2) := by
  apply det_quad_poly_ratFunc_of_charpoly_eq M hM.eigenvalues₀
  rw [hM.charpoly_eq]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl

end QuadPolyDet

end Matrix

/-! ### 5. Co-Regular and Star-Graph Coronals & Characteristic Polynomials -/

namespace SimpleGraph

section CoRegularCoronals

variable {V F : Type*} [Fintype V] [DecidableEq V] [Field F] {G : SimpleGraph V}
  [DecidableRel G.Adj]

private lemma coronal_const_eigenvector {M : Matrix V V F} {lam : F} {c : ℤˣ} {μ : V → F}
    (hM : M *ᵥ (1 : V → F) = lam • (1 : V → F)) (hμ : ∀ u, μ u = ((c : ℤ) : F)) :
    M.coronal μ = (Fintype.card V : RatFunc F) / (RatFunc.X - RatFunc.C lam) := by
  have heig : M *ᵥ μ = lam • μ := by
    rw [show μ = ((c : ℤ) : F) • (1 : V → F) from funext fun u ↦ by simp [hμ u],
      Matrix.mulVec_smul, hM, smul_comm]
  have hdot : μ ⬝ᵥ μ = (Fintype.card V : F) := by
    rw [dotProduct]
    calc ∑ u : V, μ u * μ u = ∑ _u : V, (1 : F) := Finset.sum_congr rfl fun u _ ↦ by
          rw [hμ u]; rcases Int.units_eq_one_or c with rfl | rfl <;> norm_num
      _ = (Fintype.card V : F) := by simp
  rw [Matrix.coronal_eq_div_of_mulVec heig, hdot, map_natCast]

/-- If `(G, σ)` is `k`-net-regular and `μ` is constant `(c : ℤ)` (`c : ℤˣ`), then
`(G.signedAdjMatrix σ F).coronal μ = |V| / (X - k)`. -/
theorem coronal_signedAdjMatrix_of_isNetRegular {σ : G.EdgeLabeling ℤˣ} {k : ℤ}
    (h : IsNetRegular σ k) {c : ℤˣ} {μ : V → F} (hμ : ∀ u, μ u = ((c : ℤ) : F)) :
    (G.signedAdjMatrix σ F).coronal μ =
      (Fintype.card V : RatFunc F) / (RatFunc.X - RatFunc.C (k : F)) :=
  coronal_const_eigenvector (h.signedAdjMatrix_mulVec_one F) hμ

private lemma coronal_of_isCoRegular_aux {M : Matrix V V F} {σ : G.EdgeLabeling ℤˣ}
    {r : ℕ} {k : ℤ} (h : IsCoRegular σ r k) {lam : F}
    (hM : M *ᵥ (1 : V → F) = lam • (1 : V → F)) :
    M.coronal (fun u ↦ ((canonicalMark σ u : ℤ) : F)) =
      (Fintype.card V : RatFunc F) / (RatFunc.X - RatFunc.C lam) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · simp [Matrix.coronal_def]
  · exact coronal_const_eigenvector hM (c := canonicalMark σ v₀) fun u ↦ by
      simp [h.canonicalMark_eq u v₀]

/-- For an `(r, k)`-co-regular signed graph, the `A`-coronal at the canonical marking equals
`|V| / (X - k)`. -/
theorem coronal_signedAdjMatrix_of_isCoRegular {σ : G.EdgeLabeling ℤˣ} {r : ℕ} {k : ℤ}
    (h : IsCoRegular σ r k) :
    (G.signedAdjMatrix σ F).coronal (fun u ↦ ((canonicalMark σ u : ℤ) : F)) =
      (Fintype.card V : RatFunc F) / (RatFunc.X - RatFunc.C (k : F)) :=
  coronal_of_isCoRegular_aux h (h.isNetRegular.signedAdjMatrix_mulVec_one F)

/-- For an `(r, k)`-co-regular signed graph, the `Q`-coronal at the canonical marking equals
`|V| / (X - (r + k))`. -/
theorem coronal_signedSignlessLapMatrix_of_isCoRegular {σ : G.EdgeLabeling ℤˣ} {r : ℕ} {k : ℤ}
    (h : IsCoRegular σ r k) :
    (G.signedSignlessLapMatrix σ F).coronal (fun u ↦ ((canonicalMark σ u : ℤ) : F)) =
      (Fintype.card V : RatFunc F) / (RatFunc.X - RatFunc.C ((r : F) + (k : F))) :=
  coronal_of_isCoRegular_aux h (h.signedSignlessLapMatrix_mulVec_one F)

/-- For an `(r, k)`-co-regular signed graph, the `L`-coronal at the canonical marking equals
`|V| / (X - (r - k))`. -/
theorem coronal_signedLapMatrix_of_isCoRegular {σ : G.EdgeLabeling ℤˣ} {r : ℕ} {k : ℤ}
    (h : IsCoRegular σ r k) :
    (G.signedLapMatrix σ F).coronal (fun u ↦ ((canonicalMark σ u : ℤ) : F)) =
      (Fintype.card V : RatFunc F) / (RatFunc.X - RatFunc.C ((r : F) - (k : F))) :=
  coronal_of_isCoRegular_aux h (h.signedLapMatrix_mulVec_one F)

end CoRegularCoronals

private lemma coronal_of_mulVec_sol {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (M : Matrix V V F) {μ : V → F} (y : V → RatFunc F)
    (hy : ((RatFunc.X : RatFunc F) • (1 : Matrix V V (RatFunc F)) -
        M.map (RatFunc.C (K := F))) *ᵥ y = fun i ↦ RatFunc.C (μ i)) :
    M.coronal μ = (fun i ↦ RatFunc.C (μ i)) ⬝ᵥ y := by
  let A := (RatFunc.X : RatFunc F) • (1 : Matrix V V (RatFunc F)) - M.map (RatFunc.C (K := F))
  have hunit : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.isUnit_X_smul_one_sub_ratFunc M)
  have hinv : A⁻¹ *ᵥ (fun i ↦ RatFunc.C (μ i)) = y := by
    rw [← hy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec]
  rw [Matrix.coronal_def]
  change (fun i ↦ RatFunc.C (μ i)) ⬝ᵥ (A⁻¹ *ᵥ fun i ↦ RatFunc.C (μ i)) = _; rw [hinv]

section StarSpectra

variable {V : Type*} [DecidableEq V]

private def starPotential (r : V) (σ : (starGraph r).EdgeLabeling ℤˣ) (u : V) : ℤˣ :=
  if h : u = r then 1 else σ.get r u (starGraph_center_adj (Ne.symm h))

private lemma starPotential_center (r : V) (σ : (starGraph r).EdgeLabeling ℤˣ) :
    starPotential r σ r = 1 := dite_eq_left rfl

private lemma starPotential_ne (r : V) (σ : (starGraph r).EdgeLabeling ℤˣ) {u : V} (h : u ≠ r) :
    starPotential r σ u = σ.get r u (starGraph_center_adj (Ne.symm h)) := dite_eq_right h

private lemma starPotential_adj_eq (r : V) (σ : (starGraph r).EdgeLabeling ℤˣ) {u v : V}
    (h : (starGraph r).Adj u v) :
    σ.get u v h = starPotential r σ u * starPotential r σ v := by
  have huv := starGraph_adj.mp h; rcases huv.2 with rfl | rfl
  · rw [starPotential_center, one_mul, starPotential_ne u σ huv.1.symm]
  · rw [starPotential_center, mul_one, starPotential_ne v σ huv.1, EdgeLabeling.get_comm]

variable [Fintype V]

private def starEquiv (r : V) : Unit ⊕ {u : V // u ≠ r} ≃ V where
  toFun | .inl () => r | .inr u => u.val
  invFun v := if h : v = r then .inl () else .inr ⟨v, h⟩
  left_inv | .inl () => dite_eq_left rfl | .inr u => by simp [u.property]
  right_inv v := by by_cases h : v = r <;> simp [h]

private lemma card_subtype_ne {n : ℕ} (r : V) (hcard : Fintype.card V = n + 1) :
    Fintype.card {u : V // u ≠ r} = n := by
  have heq := Fintype.card_congr (starEquiv r)
  simp only [Fintype.card_sum, Fintype.card_unique] at heq; omega

private lemma charpoly_star_aux {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card V = n + 1) (r : V)
    {R : Type*} [CommRing R] (M : Matrix V V R) (d₀ d₁ e : R) (he : e * e = 1)
    (hrr : M r r = d₀) (hrw : ∀ w ≠ r, M r w = e) (hwr : ∀ w ≠ r, M w r = e)
    (hww : ∀ w ≠ r, M w w = d₁)
    (hww' : ∀ w₁ w₂, w₁ ≠ r → w₂ ≠ r → w₁ ≠ w₂ → M w₁ w₂ = 0) :
    M.charpoly = ((Polynomial.X - Polynomial.C d₀) * (Polynomial.X - Polynomial.C d₁) -
      (n : R[X])) * (Polynomial.X - Polynomial.C d₁) ^ (n - 1) := by
  let W := {u : V // u ≠ r}; let eqv : Unit ⊕ W ≃ V := starEquiv r
  have hW : Fintype.card W = n := card_subtype_ne r hcard
  have hcm : (M.reindex eqv.symm eqv.symm).charmatrix =
      Matrix.fromBlocks (Matrix.diagonal fun _ : Unit ↦ Polynomial.X - Polynomial.C d₀)
        (Matrix.vecMulVec (fun _ : Unit ↦ -Polynomial.C e) (fun _ : W ↦ 1))
        (Matrix.vecMulVec (fun _ : W ↦ (1 : R[X])) (fun _ : Unit ↦ -Polynomial.C e))
        (Matrix.diagonal fun _ : W ↦ Polynomial.X - Polynomial.C d₁) := by
    apply Matrix.ext; rintro (i | i) (j | j)
    · simp [eqv, starEquiv, Matrix.charmatrix_apply_eq, hrr]
    · simp [eqv, starEquiv, hrw j.val j.property, Matrix.vecMulVec_apply]
    · simp [eqv, starEquiv, hwr i.val i.property, Matrix.vecMulVec_apply]
    · by_cases hij : i = j
      · subst hij; simp [eqv, starEquiv, Matrix.charmatrix_apply_eq, hww i.val i.property]
      · simp [eqv, starEquiv, hww' i.val j.val i.property j.property (fun h ↦ hij
          (Subtype.ext h)), hij]
  rw [← Matrix.charpoly_reindex eqv.symm, Matrix.charpoly, hcm, Matrix.det_fromBlocks_vecMulVec]
  simp only [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_unique,
    pow_one, hW, Matrix.adjugate_diagonal, Matrix.mulVec_diagonal, dotProduct, mul_one, one_mul]
  simp_rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_unique,
    hW, Nat.sub_self, pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_unique,
    hW, one_smul, nsmul_eq_mul, one_mul]
  have he2 : Polynomial.C e * Polynomial.C e = 1 := by rw [← Polynomial.C_mul, he, Polynomial.C_1]
  have hpow : (Polynomial.X - Polynomial.C d₁) ^ n =
      (Polynomial.X - Polynomial.C d₁) * (Polynomial.X - Polynomial.C d₁) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [hpow]; linear_combination -((n : R[X]) * (Polynomial.X - Polynomial.C d₁) ^ (n - 1)) * he2

/-- The signed adjacency charpoly of `starGraph r` on `n + 1` vertices (`1 ≤ n`). -/
theorem charpoly_signedAdjMatrix_starGraph {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card V = n + 1)
    (r : V) (σ : (starGraph r).EdgeLabeling ℤˣ) (R : Type*) [CommRing R] :
    ((starGraph r).signedAdjMatrix σ R).charpoly =
      Polynomial.X ^ (n - 1) * (Polynomial.X ^ 2 - (n : R[X])) := by
  have hbal : IsBalanced σ := fun _ c hc ↦ absurd hc ((isAcyclic_starGraph r) c)
  rw [hbal.charpoly_signedAdjMatrix_eq R, charpoly_star_aux hn hcard r
    ((starGraph r).adjMatrix R) 0 0 1 (one_mul 1) (by simp)
    (fun _ hw ↦ by simp [adjMatrix_apply, hw.symm]) (fun _ hw ↦ by simp [adjMatrix_apply, hw])
    (fun _ _ ↦ by simp) (fun _ _ h₁ h₂ _ ↦ by simp [adjMatrix_apply, starGraph_adj, h₁, h₂])]
  simp only [Polynomial.C_0, sub_zero]; ring

/-- The signed signless Laplacian charpoly of `starGraph r` on `n + 1` vertices (`1 ≤ n`). -/
theorem charpoly_signedSignlessLapMatrix_starGraph {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card V = n + 1) (r : V) (σ : (starGraph r).EdgeLabeling ℤˣ)
    (R : Type*) [CommRing R] :
    ((starGraph r).signedSignlessLapMatrix σ R).charpoly =
      Polynomial.X * (Polynomial.X - 1) ^ (n - 1) * (Polynomial.X - ((n : R[X]) + 1)) := by
  have hbal : IsBalanced σ := fun _ c hc ↦ absurd hc ((isAcyclic_starGraph r) c)
  have hdr : (starGraph r).degree r = n := by rw [degree_starGraph_center, hcard]; omega
  rw [hbal.charpoly_signedSignlessLapMatrix_eq R, charpoly_star_aux hn hcard r
    ((starGraph r).signlessLapMatrix R) (n : R) 1 1 (one_mul 1) (by simp [hdr])
    (fun _ hw ↦ by simp [signlessLapMatrix_apply_of_ne, hw.symm, adjMatrix_apply])
    (fun _ hw ↦ by simp [signlessLapMatrix_apply_of_ne, hw, adjMatrix_apply])
    (fun _ hw ↦ by simp [degree_starGraph_of_ne_center hw])
    (fun _ _ h₁ h₂ hn ↦ by
      simp [signlessLapMatrix_apply_of_ne, hn, adjMatrix_apply, starGraph_adj, h₁, h₂])]
  simp only [map_natCast, Polynomial.C_1]; ring

/-- The signed Laplacian charpoly of `starGraph r` on `n + 1` vertices (`1 ≤ n`). -/
theorem charpoly_signedLapMatrix_starGraph {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card V = n + 1) (r : V) (σ : (starGraph r).EdgeLabeling ℤˣ)
    (R : Type*) [CommRing R] :
    ((starGraph r).signedLapMatrix σ R).charpoly =
      Polynomial.X * (Polynomial.X - 1) ^ (n - 1) * (Polynomial.X - ((n : R[X]) + 1)) := by
  have hbal : IsBalanced σ := fun _ c hc ↦ absurd hc ((isAcyclic_starGraph r) c)
  have hdr : (starGraph r).degree r = n := by rw [degree_starGraph_center, hcard]; omega
  rw [hbal.charpoly_signedLapMatrix_eq R, charpoly_star_aux hn hcard r
    ((starGraph r).lapMatrix R) (n : R) 1 (-1) (by ring) (by simp [lapMatrix, degMatrix, hdr])
    (fun _ hw ↦ by simp [lapMatrix, degMatrix, hw.symm, adjMatrix_apply])
    (fun _ hw ↦ by simp [lapMatrix, degMatrix, hw, adjMatrix_apply])
    (fun _ hw ↦ by simp [lapMatrix, degMatrix, degree_starGraph_of_ne_center hw])
    (fun _ _ h₁ h₂ hn ↦ by simp [lapMatrix, degMatrix, hn, adjMatrix_apply, starGraph_adj, h₁, h₂])]
  simp only [map_natCast, Polynomial.C_1]; ring

private lemma star_conj_canonicalMark {F : Type*} [Field F]
    (r : V) (σ : (starGraph r).EdgeLabeling ℤˣ) :
    let d : V → F := fun u ↦ ((starPotential r σ u : ℤ) : F)
    (∀ i, d i * d i = 1) ∧ (∀ u, d u * ((canonicalMark σ u : ℤ) : F) =
      if u = r then ((canonicalMark σ r : ℤ) : F) else 1) := by
  intro d; refine ⟨fun i ↦ ?_, fun u ↦ ?_⟩
  · rcases Int.units_eq_one_or (starPotential r σ i) with h | h <;> simp [d, h]
  · by_cases hur : u = r
    · subst hur; simp [d, starPotential_center]
    · have hadj : (starGraph r).Adj r u := starGraph_center_adj (Ne.symm hur)
      have hmark := canonicalMark_of_degree_one σ (degree_starGraph_of_ne_center hur) hadj
      simp only [hur, ↓reduceIte, d, hmark, starPotential_ne r σ hur]
      rcases Int.units_eq_one_or (σ.get r u hadj) with h | h <;> simp [h]

private lemma ratFunc_X_sq_sub_nat_ne_zero {F : Type*} [Field F] (n : ℕ) :
    (RatFunc.X : RatFunc F) ^ 2 - (n : RatFunc F) ≠ 0 := by
  intro h0; have hpoly : Polynomial.X ^ 2 - Polynomial.C (n : F) = 0 :=
    RatFunc.algebraMap_injective F (by simpa [RatFunc.algebraMap_eq_C] using h0)
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C (n : F)).natDegree = 2 :=
    (Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp)).trans (by simp)
  rw [hpoly, Polynomial.natDegree_zero] at hdeg; omega

private lemma ratFunc_X_sub_nat_add_one_ne_zero {F : Type*} [Field F] (n : ℕ) :
    (RatFunc.X : RatFunc F) - ((n : RatFunc F) + 1) ≠ 0 := fun h0 ↦
  Polynomial.X_sub_C_ne_zero ((n : F) + 1)
    (RatFunc.algebraMap_injective F (by simpa [RatFunc.algebraMap_eq_C] using h0))

private lemma canonicalMark_sq_ratFunc {F : Type*} [Field F] (r : V)
    (σ : (starGraph r).EdgeLabeling ℤˣ) :
    RatFunc.C ((canonicalMark σ r : ℤ) : F) * RatFunc.C ((canonicalMark σ r : ℤ) : F) = 1 := by
  rcases Int.units_eq_one_or (canonicalMark σ r) with h | h <;> simp [h]

private lemma starGraph_signed_coronal_aux {F : Type*} [Field F] {n : ℕ}
    (hcard : Fintype.card V = n + 1) (r : V) (σ : (starGraph r).EdgeLabeling ℤˣ)
    (M_sig M_pos : Matrix V V F) (hconj : signDiagMatrix (starPotential r σ) F * M_pos *
      signDiagMatrix (starPotential r σ) F = M_sig)
    (d₀ d₁ e : F) (hrr : M_pos r r = d₀) (hrw : ∀ w ≠ r, M_pos r w = e)
    (hwr : ∀ w ≠ r, M_pos w r = e) (hww : ∀ w ≠ r, M_pos w w = d₁)
    (hww' : ∀ w₁ w₂, w₁ ≠ r → w₂ ≠ r → w₁ ≠ w₂ → M_pos w₁ w₂ = 0)
    (y₀ y₁ : RatFunc F)
    (h0 : ((RatFunc.X : RatFunc F) - RatFunc.C d₀) * y₀ -
      (n : RatFunc F) * RatFunc.C e * y₁ = RatFunc.C ((canonicalMark σ r : ℤ) : F))
    (h1 : -RatFunc.C e * y₀ + ((RatFunc.X : RatFunc F) - RatFunc.C d₁) * y₁ = 1) :
    M_sig.coronal (fun u ↦ ((canonicalMark σ u : ℤ) : F)) =
      RatFunc.C ((canonicalMark σ r : ℤ) : F) * y₀ + (n : RatFunc F) * y₁ := by
  let d : V → F := fun u ↦ ((starPotential r σ u : ℤ) : F)
  obtain ⟨hd, hvec⟩ := star_conj_canonicalMark (F := F) r σ
  let s : F := ((canonicalMark σ r : ℤ) : F); let ν : V → F := fun u ↦ if u = r then s else 1
  have hback : (fun u ↦ ((canonicalMark σ u : ℤ) : F)) = fun u ↦ d u * ν u := funext fun u ↦ by
    have hdu : d u * (d u * ((canonicalMark σ u : ℤ) : F)) = ((canonicalMark σ u : ℤ) : F) := by
      rw [← mul_assoc, hd u, one_mul]
    rw [← hdu, hvec u]
  rw [← hconj, signDiagMatrix_def, hback, Matrix.coronal_conj_diagonal M_pos hd ν]
  let y : V → RatFunc F := fun u ↦ if u = r then y₀ else y₁
  have herase : (Finset.univ.erase r).card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, hcard]; omega
  have hy : ((RatFunc.X : RatFunc F) • (1 : Matrix V V (RatFunc F)) -
      M_pos.map (RatFunc.C (K := F))) *ᵥ y = fun u ↦ RatFunc.C (ν u) := by
    ext v; rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    by_cases hv : v = r
    · subst hv
      have hsum : ∑ w ∈ Finset.univ.erase v,
          (M_pos.map (RatFunc.C (K := F))) v w * y w = (n : RatFunc F) * RatFunc.C e * y₁ := by
        calc ∑ w ∈ Finset.univ.erase v, (M_pos.map (RatFunc.C (K := F))) v w * y w
            = ∑ _w ∈ Finset.univ.erase v, RatFunc.C e * y₁ := Finset.sum_congr rfl fun w hw ↦ by
                have hne := (Finset.mem_erase.mp hw).1; simp [y, hne, hrw w hne]
          _ = (n : RatFunc F) * RatFunc.C e * y₁ := by
              rw [Finset.sum_const, herase, nsmul_eq_mul, mul_assoc]
      rw [hsum]; simp only [Matrix.map_apply, hrr, y, ↓reduceIte, ν]; linear_combination h0
    · have hsum : ∑ w ∈ Finset.univ.erase r,
          (M_pos.map (RatFunc.C (K := F))) v w * y w = RatFunc.C d₁ * y₁ := by
        rw [← Finset.add_sum_erase (Finset.univ.erase r) _
          (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)]
        have hzero : ∑ w ∈ (Finset.univ.erase r).erase v,
            (M_pos.map (RatFunc.C (K := F))) v w * y w = 0 := Finset.sum_eq_zero fun w hw ↦ by
          simp [hww' v w hv (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
            (Finset.mem_erase.mp hw).1.symm]
        rw [hzero, add_zero]; simp [hww v hv, y, hv]
      rw [hsum]; simp only [Matrix.map_apply, hwr v hv, y, hv, ↓reduceIte, ν, map_one]
      linear_combination h1
  rw [coronal_of_mulVec_sol M_pos y hy, dotProduct,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
  have hsum_dot : ∑ w ∈ Finset.univ.erase r, RatFunc.C (ν w) * y w = (n : RatFunc F) * y₁ := by
    calc ∑ w ∈ Finset.univ.erase r, RatFunc.C (ν w) * y w
        = ∑ _w ∈ Finset.univ.erase r, y₁ :=
          Finset.sum_congr rfl fun w hw ↦ by simp [ν, y, (Finset.mem_erase.mp hw).1]
      _ = (n : RatFunc F) * y₁ := by rw [Finset.sum_const, herase, nsmul_eq_mul]
  simp only [ν, s, y, ↓reduceIte, hsum_dot]

/-- The `A`-coronal of `(starGraph r, σ)` on `n + 1` vertices at the canonical marking
is `((n + 1) X + 2 n μ(r)) / (X ^ 2 - n)`. -/
theorem coronal_signedAdjMatrix_starGraph_canonicalMark {F : Type*} [Field F] {n : ℕ}
    (hcard : Fintype.card V = n + 1) (r : V) (σ : (starGraph r).EdgeLabeling ℤˣ) :
    ((starGraph r).signedAdjMatrix σ F).coronal (fun u ↦ ((canonicalMark σ u : ℤ) : F)) =
      ((n + 1 : RatFunc F) * RatFunc.X +
        2 * (n : RatFunc F) * RatFunc.C ((canonicalMark σ r : ℤ) : F)) /
        (RatFunc.X ^ 2 - (n : RatFunc F)) := by
  have hconj : signDiagMatrix (starPotential r σ) F * (starGraph r).adjMatrix F *
      signDiagMatrix (starPotential r σ) F = (starGraph r).signedAdjMatrix σ F := by
    rw [← signedAdjMatrix_allPositive]
    exact signDiagMatrix_mul_signedAdjMatrix_mul _
      (fun _ _ h ↦ by simp [starPotential_adj_eq r σ h]) F
  let s : RatFunc F := RatFunc.C ((canonicalMark σ r : ℤ) : F)
  have hden := ratFunc_X_sq_sub_nat_ne_zero (F := F) n
  have hs_sq := canonicalMark_sq_ratFunc (F := F) r σ
  rw [starGraph_signed_coronal_aux hcard r σ _ ((starGraph r).adjMatrix F) hconj 0 0 1 (by simp)
    (fun w hw ↦ by simp [adjMatrix_apply, hw.symm]) (fun w hw ↦ by simp [adjMatrix_apply, hw])
    (fun w _ ↦ by simp) (fun w₁ w₂ hw₁ hw₂ _ ↦ by
      simp [adjMatrix_apply, starGraph_adj, hw₁, hw₂])
    ((s * RatFunc.X + (n : RatFunc F)) / (RatFunc.X ^ 2 - (n : RatFunc F)))
    ((RatFunc.X + s) / (RatFunc.X ^ 2 - (n : RatFunc F)))]
  · change s * ((s * RatFunc.X + (n : RatFunc F)) / (RatFunc.X ^ 2 - (n : RatFunc F))) +
        (n : RatFunc F) * ((RatFunc.X + s) / (RatFunc.X ^ 2 - (n : RatFunc F))) = _
    have hnum : s * (s * RatFunc.X + (n : RatFunc F)) + (n : RatFunc F) * (RatFunc.X + s) =
        ((n + 1 : RatFunc F) * RatFunc.X + 2 * (n : RatFunc F) * s) := by
      linear_combination RatFunc.X * hs_sq
    rw [mul_div_assoc', mul_div_assoc', ← add_div, hnum]
  · simp only [map_zero, sub_zero, map_one]; field_simp [hden]; ring
  · simp only [map_zero, sub_zero, map_one]; field_simp [hden]; ring

private lemma starGraph_QL_coronal_aux {F : Type*} [Field F] {n : ℕ}
    (hcard : Fintype.card V = n + 1) (r : V) (σ : (starGraph r).EdgeLabeling ℤˣ)
    (M_sig M_pos : Matrix V V F) (e : F) (he : e * e = 1)
    (hconj : signDiagMatrix (starPotential r σ) F * M_pos *
      signDiagMatrix (starPotential r σ) F = M_sig)
    (hrr : M_pos r r = (n : F)) (hrw : ∀ w ≠ r, M_pos r w = e)
    (hwr : ∀ w ≠ r, M_pos w r = e) (hww : ∀ w ≠ r, M_pos w w = 1)
    (hww' : ∀ w₁ w₂, w₁ ≠ r → w₂ ≠ r → w₁ ≠ w₂ → M_pos w₁ w₂ = 0) :
    M_sig.coronal (fun u ↦ ((canonicalMark σ u : ℤ) : F)) =
      ((n + 1 : RatFunc F) * RatFunc.X - ((n : RatFunc F) ^ 2 + 1) +
        2 * RatFunc.C e * (n : RatFunc F) * RatFunc.C ((canonicalMark σ r : ℤ) : F)) /
        (RatFunc.X * (RatFunc.X - ((n : RatFunc F) + 1))) := by
  let s : RatFunc F := RatFunc.C ((canonicalMark σ r : ℤ) : F); let c : RatFunc F := RatFunc.C e
  have hXne : (RatFunc.X : RatFunc F) ≠ 0 := RatFunc.X_ne_zero
  have hXsub := ratFunc_X_sub_nat_add_one_ne_zero (F := F) n
  have hs_sq := canonicalMark_sq_ratFunc (F := F) r σ
  have hc_sq : c * c = 1 := by rw [← map_mul, he, map_one]
  let den : RatFunc F := RatFunc.X * (RatFunc.X - ((n : RatFunc F) + 1))
  rw [starGraph_signed_coronal_aux hcard r σ M_sig M_pos hconj (n : F) 1 e hrr hrw hwr hww hww'
    ((s * (RatFunc.X - 1) + c * (n : RatFunc F)) / den)
    ((RatFunc.X - (n : RatFunc F) + c * s) / den)]
  · change s * ((s * (RatFunc.X - 1) + c * (n : RatFunc F)) / den) +
        (n : RatFunc F) * ((RatFunc.X - (n : RatFunc F) + c * s) / den) = _
    have hnum : s * (s * (RatFunc.X - 1) + c * (n : RatFunc F)) +
          (n : RatFunc F) * (RatFunc.X - (n : RatFunc F) + c * s) =
        ((n + 1 : RatFunc F) * RatFunc.X - ((n : RatFunc F) ^ 2 + 1) +
          2 * c * (n : RatFunc F) * s) := by linear_combination (RatFunc.X - 1) * hs_sq
    rw [mul_div_assoc', mul_div_assoc', ← add_div, hnum]
  · simp only [map_natCast]; dsimp only [den]; field_simp [hXne, hXsub]
    linear_combination -(n : RatFunc F) * s * hc_sq
  · simp only [map_one]; dsimp only [den]; field_simp [hXne, hXsub]
    linear_combination -(n : RatFunc F) * hc_sq

/-- The `Q`-coronal of `(starGraph r, σ)` on `n + 1` vertices at the canonical marking
is `((n + 1) X - (n ^ 2 + 1) + 2 n μ(r)) / (X (X - (n + 1)))`. -/
theorem coronal_signedSignlessLapMatrix_starGraph_canonicalMark {F : Type*} [Field F] {n : ℕ}
    (hcard : Fintype.card V = n + 1) (r : V) (σ : (starGraph r).EdgeLabeling ℤˣ) :
    ((starGraph r).signedSignlessLapMatrix σ F).coronal
        (fun u ↦ ((canonicalMark σ u : ℤ) : F)) =
      ((n + 1 : RatFunc F) * RatFunc.X - ((n : RatFunc F) ^ 2 + 1) +
        2 * (n : RatFunc F) * RatFunc.C ((canonicalMark σ r : ℤ) : F)) /
        (RatFunc.X * (RatFunc.X - ((n : RatFunc F) + 1))) := by
  have hdr : (starGraph r).degree r = n := by rw [degree_starGraph_center, hcard]; omega
  rw [starGraph_QL_coronal_aux hcard r σ _ ((starGraph r).signlessLapMatrix F) 1 (one_mul 1)
    (by
      rw [← signedSignlessLapMatrix_allPositive]
      exact signDiagMatrix_mul_signedSignlessLapMatrix_mul _
        (fun _ _ h ↦ by simp [starPotential_adj_eq r σ h]) F)
    (by simp [hdr]) (fun _ hw ↦ by simp [signlessLapMatrix_apply_of_ne, hw.symm, adjMatrix_apply])
    (fun _ hw ↦ by simp [signlessLapMatrix_apply_of_ne, hw, adjMatrix_apply])
    (fun _ hw ↦ by simp [degree_starGraph_of_ne_center hw])
    (fun _ _ h₁ h₂ hn ↦ by
      simp [signlessLapMatrix_apply_of_ne, hn, adjMatrix_apply, starGraph_adj, h₁, h₂])]
  simp

/-- The `L`-coronal of `(starGraph r, σ)` on `n + 1` vertices at the canonical marking
is `((n + 1) X - (n ^ 2 + 1) - 2 n μ(r)) / (X (X - (n + 1)))`. -/
theorem coronal_signedLapMatrix_starGraph_canonicalMark {F : Type*} [Field F] {n : ℕ}
    (hcard : Fintype.card V = n + 1) (r : V) (σ : (starGraph r).EdgeLabeling ℤˣ) :
    ((starGraph r).signedLapMatrix σ F).coronal (fun u ↦ ((canonicalMark σ u : ℤ) : F)) =
      ((n + 1 : RatFunc F) * RatFunc.X - ((n : RatFunc F) ^ 2 + 1) -
        2 * (n : RatFunc F) * RatFunc.C ((canonicalMark σ r : ℤ) : F)) /
        (RatFunc.X * (RatFunc.X - ((n : RatFunc F) + 1))) := by
  have hdr : (starGraph r).degree r = n := by rw [degree_starGraph_center, hcard]; omega
  rw [starGraph_QL_coronal_aux hcard r σ _ ((starGraph r).lapMatrix F) (-1) (by ring)
    (by
      rw [← signedLapMatrix_allPositive]
      exact signDiagMatrix_mul_signedLapMatrix_mul _
        (fun _ _ h ↦ by simp [starPotential_adj_eq r σ h]) F)
    (by simp [lapMatrix, degMatrix, hdr])
    (fun _ hw ↦ by simp [lapMatrix, degMatrix, hw.symm, adjMatrix_apply])
    (fun _ hw ↦ by simp [lapMatrix, degMatrix, hw, adjMatrix_apply])
    (fun _ hw ↦ by simp [lapMatrix, degMatrix, degree_starGraph_of_ne_center hw])
    (fun _ _ h₁ h₂ hn ↦ by simp [lapMatrix, degMatrix, hn, adjMatrix_apply, starGraph_adj, h₁, h₂])]
  simp only [map_neg, map_one]; ring

end StarSpectra

/-! ### 6. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

private lemma canonicalMark_eq_prod_univ {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (u : V) :
    canonicalMark σ u = ∏ w : V, if h : G.Adj u w then σ.get u w h else 1 := by
  classical
  let f : V → ℤˣ := fun w ↦ if h : G.Adj u w then σ.get u w h else 1
  have hprod : ∏ w ∈ Finset.univ, f w = ∏ w ∈ G.neighborFinset u, f w := by
    symm; exact Finset.prod_subset (Finset.subset_univ _) fun w _ hw ↦
      dite_eq_right (by simpa [mem_neighborFinset] using hw)
  rw [canonicalMark_def, hprod, ← Finset.prod_attach (G.neighborFinset u) f]
  exact Finset.prod_congr rfl fun w _ ↦ (dite_eq_left
      ((G.mem_neighborFinset u w.val).mp w.property)).symm

private def starThreeWitnessSig : (starGraph (0 : Fin 3)).EdgeLabeling ℤˣ :=
  EdgeLabeling.mk (fun u v _ ↦ if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then -1 else 1)
    (fun _ _ _ ↦ by simp [or_comm, and_comm])

private lemma starThreeWitnessSig_get {u v : Fin 3} (h : (starGraph (0 : Fin 3)).Adj u v) :
    starThreeWitnessSig.get u v h = if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then -1 else 1 := rfl

private lemma canonicalMark_starThreeWitnessSig_zero :
    canonicalMark starThreeWitnessSig 0 = -1 := by
  rw [canonicalMark_eq_prod_univ, Fin.prod_univ_three]; decide

/-- Positive witness: there exists a signature `σ` on `K_{1,2}` (`starGraph (0 : Fin 3)`) with
`canonicalMark σ 0 = -1` whose canonical `A`-, `Q`-, and `L`-coronals over `ℚ` equal
`(3 X - 4) / (X^2 - 2)`, `3 / X`, and `(3 X - 1) / (X (X - 3))` (so the `Q`- and `L`-coronals
differ despite `Q` and `L` being cospectral). -/
theorem exists_starGraph_coronal_canonicalMark_witness :
    ∃ σ : (starGraph (0 : Fin 3)).EdgeLabeling ℤˣ,
      canonicalMark σ 0 = -1 ∧
      ((starGraph (0 : Fin 3)).signedAdjMatrix σ ℚ).coronal
          (fun u ↦ ((canonicalMark σ u : ℤ) : ℚ)) =
        (3 * RatFunc.X - 4) / (RatFunc.X ^ 2 - 2) ∧
      ((starGraph (0 : Fin 3)).signedSignlessLapMatrix σ ℚ).coronal
          (fun u ↦ ((canonicalMark σ u : ℤ) : ℚ)) = 3 / RatFunc.X ∧
      ((starGraph (0 : Fin 3)).signedLapMatrix σ ℚ).coronal
          (fun u ↦ ((canonicalMark σ u : ℤ) : ℚ)) =
        (3 * RatFunc.X - 1) / (RatFunc.X * (RatFunc.X - 3)) ∧
      ((starGraph (0 : Fin 3)).signedSignlessLapMatrix σ ℚ).coronal
          (fun u ↦ ((canonicalMark σ u : ℤ) : ℚ)) ≠
        ((starGraph (0 : Fin 3)).signedLapMatrix σ ℚ).coronal
          (fun u ↦ ((canonicalMark σ u : ℤ) : ℚ)) := by
  have hX3 : (RatFunc.X : RatFunc ℚ) - 3 ≠ 0 := fun h0 ↦ Polynomial.X_sub_C_ne_zero 3
    (RatFunc.algebraMap_injective ℚ (by simpa [RatFunc.algebraMap_eq_C] using h0))
  have hA : ((starGraph (0 : Fin 3)).signedAdjMatrix starThreeWitnessSig ℚ).coronal
      (fun u ↦ ((canonicalMark starThreeWitnessSig u : ℤ) : ℚ)) =
      (3 * RatFunc.X - 4) / (RatFunc.X ^ 2 - 2) := by
    rw [coronal_signedAdjMatrix_starGraph_canonicalMark (n := 2) (by simp),
      canonicalMark_starThreeWitnessSig_zero]; norm_num; ring
  have hQ : ((starGraph (0 : Fin 3)).signedSignlessLapMatrix starThreeWitnessSig ℚ).coronal
      (fun u ↦ ((canonicalMark starThreeWitnessSig u : ℤ) : ℚ)) = 3 / RatFunc.X := by
    rw [coronal_signedSignlessLapMatrix_starGraph_canonicalMark (n := 2) (by simp),
      canonicalMark_starThreeWitnessSig_zero]
    norm_num; field_simp [RatFunc.X_ne_zero, hX3]; ring
  have hL : ((starGraph (0 : Fin 3)).signedLapMatrix starThreeWitnessSig ℚ).coronal
      (fun u ↦ ((canonicalMark starThreeWitnessSig u : ℤ) : ℚ)) =
      (3 * RatFunc.X - 1) / (RatFunc.X * (RatFunc.X - 3)) := by
    rw [coronal_signedLapMatrix_starGraph_canonicalMark (n := 2) (by simp),
      canonicalMark_starThreeWitnessSig_zero]; norm_num; ring
  refine ⟨starThreeWitnessSig, canonicalMark_starThreeWitnessSig_zero, hA, hQ, hL, ?_⟩
  rw [hQ, hL]; intro heq
  have hmul := congrArg (· * (RatFunc.X * (RatFunc.X - 3))) heq
  field_simp [RatFunc.X_ne_zero, hX3] at hmul
  have hpoly : (3 : ℚ[X]) * (Polynomial.X - 3) = 3 * Polynomial.X - 1 :=
    RatFunc.algebraMap_injective ℚ
      (by simpa only [map_sub, map_mul, map_ofNat, map_one, RatFunc.algebraMap_X] using hmul)
  have h0 := congrArg (Polynomial.eval 0) hpoly; norm_num at h0

private def doubleStarSixWitness : SimpleGraph (Fin 6) where
  Adj u v := (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
    (u = 1 ∧ (v = 4 ∨ v = 5)) ∨ (v = 1 ∧ (u = 4 ∨ u = 5))
  symm.symm _ _ _ := by tauto
  loopless.irrefl v h := by fin_cases v <;> simp at h

private instance instDecidableRelDoubleStarSixWitnessAdj :
    DecidableRel doubleStarSixWitness.Adj := fun u v ↦ inferInstanceAs (Decidable
  ((u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
   (u = 1 ∧ (v = 4 ∨ v = 5)) ∨ (v = 1 ∧ (u = 4 ∨ u = 5))))

private def doubleStarWitnessSig : doubleStarSixWitness.EdgeLabeling ℤˣ :=
  EdgeLabeling.mk (fun u v _ ↦ if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then -1 else 1)
    (fun _ _ _ ↦ by simp [or_comm, and_comm])

private lemma doubleStarWitnessSig_get {u v : Fin 6} (h : doubleStarSixWitness.Adj u v) :
    doubleStarWitnessSig.get u v h = if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then -1 else 1 := rfl

private lemma doubleStarSixWitness_adj_iff (u v : Fin 6) : doubleStarSixWitness.Adj u v ↔
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
    (u = 1 ∧ (v = 4 ∨ v = 5)) ∨ (v = 1 ∧ (u = 4 ∨ u = 5)) := Iff.rfl

private lemma isNetRegular_doubleStarWitnessSig : IsNetRegular doubleStarWitnessSig 1 := by
  intro v; rw [← Int.cast_inj (α := ℚ), ← signedAdjMatrix_mulVec_one_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_six]
  simp only [Pi.one_apply, mul_one, signedAdjMatrix_apply, doubleStarWitnessSig_get]
  fin_cases v <;> norm_num [doubleStarSixWitness_adj_iff]

private lemma canonicalMark_doubleStarWitnessSig (u : Fin 6) :
    canonicalMark doubleStarWitnessSig u = if u = 0 ∨ u = 1 then -1 else 1 := by
  rw [canonicalMark_eq_prod_univ, Fin.prod_univ_six]; fin_cases u <;> decide

/-- Sharpness witness: there exists a `1`-net-regular, non-regular signed graph `(G, σ)` on
`Fin 6` whose canonical marking is non-constant and whose canonical `A`-coronal over `ℚ` equals
`(6 X - 4) / ((X - 1) (X + 2)) ≠ 6 / (X - 1)`. -/
theorem exists_isNetRegular_coronal_canonicalMark_ne :
    ∃ (G : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj) (σ : G.EdgeLabeling ℤˣ),
      IsNetRegular σ 1 ∧ (¬ ∃ r, G.IsRegularOfDegree r) ∧
      canonicalMark σ 0 ≠ canonicalMark σ 2 ∧
      (G.signedAdjMatrix σ ℚ).coronal (fun u ↦ ((canonicalMark σ u : ℤ) : ℚ)) =
        (6 * RatFunc.X - 4) / ((RatFunc.X - 1) * (RatFunc.X + 2)) ∧
      (G.signedAdjMatrix σ ℚ).coronal (fun u ↦ ((canonicalMark σ u : ℤ) : ℚ)) ≠
        6 / (RatFunc.X - 1) := by
  have hX1 : (RatFunc.X : RatFunc ℚ) - 1 ≠ 0 := fun h0 ↦ Polynomial.X_sub_C_ne_zero 1
    (RatFunc.algebraMap_injective ℚ (by simpa [RatFunc.algebraMap_eq_C] using h0))
  have hX2 : (RatFunc.X : RatFunc ℚ) + 2 ≠ 0 := fun h0 ↦ by
    have hp : Polynomial.X + Polynomial.C (2 : ℚ) = 0 :=
      RatFunc.algebraMap_injective ℚ (by simpa [RatFunc.algebraMap_eq_C] using h0)
    have hv := congrArg (Polynomial.eval 0) hp; norm_num at hv
  have hnotreg : ¬ ∃ r, doubleStarSixWitness.IsRegularOfDegree r := fun ⟨r, hr⟩ ↦ by
    have h0 : doubleStarSixWitness.degree 0 = 3 := by decide
    have h2 : doubleStarSixWitness.degree 2 = 1 := by decide
    have := hr.degree_eq 0; have := hr.degree_eq 2; omega
  have hmark_ne : canonicalMark doubleStarWitnessSig 0 ≠ canonicalMark doubleStarWitnessSig 2 := by
    rw [canonicalMark_doubleStarWitnessSig, canonicalMark_doubleStarWitnessSig]; decide
  let μ : Fin 6 → ℚ := fun u ↦ ((canonicalMark doubleStarWitnessSig u : ℤ) : ℚ)
  let y : Fin 6 → RatFunc ℚ := fun u ↦ if u = 0 ∨ u = 1 then
    (2 - RatFunc.X) / ((RatFunc.X - 1) * (RatFunc.X + 2))
    else RatFunc.X / ((RatFunc.X - 1) * (RatFunc.X + 2))
  have hy : ((RatFunc.X : RatFunc ℚ) • (1 : Matrix (Fin 6) (Fin 6) (RatFunc ℚ)) -
      (doubleStarSixWitness.signedAdjMatrix doubleStarWitnessSig ℚ).map (RatFunc.C (K := ℚ))) *ᵥ
        y = fun u ↦ RatFunc.C (μ u) := by
    ext v; rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    simp only [Matrix.map_apply, signedAdjMatrix_apply, doubleStarWitnessSig_get,
      μ, canonicalMark_doubleStarWitnessSig]
    fin_cases v <;> simp [y, doubleStarSixWitness_adj_iff] <;> field_simp [hX1, hX2] <;> ring
  have hcor : (doubleStarSixWitness.signedAdjMatrix doubleStarWitnessSig ℚ).coronal μ =
      (6 * RatFunc.X - 4) / ((RatFunc.X - 1) * (RatFunc.X + 2)) := by
    rw [coronal_of_mulVec_sol _ y hy, dotProduct, Fin.sum_univ_six]
    simp only [μ, canonicalMark_doubleStarWitnessSig, y]; norm_num; field_simp [hX1, hX2]; ring
  refine ⟨doubleStarSixWitness, inferInstance, doubleStarWitnessSig,
    isNetRegular_doubleStarWitnessSig, hnotreg, hmark_ne, hcor, ?_⟩
  intro heq
  change (doubleStarSixWitness.signedAdjMatrix doubleStarWitnessSig ℚ).coronal μ = _ at heq
  rw [hcor] at heq; have hcross := congrArg (· * ((RatFunc.X - 1) * (RatFunc.X + 2))) heq
  field_simp [hX1, hX2] at hcross
  have hpoly : Polynomial.C (6 : ℚ) * Polynomial.X - Polynomial.C 4 =
      Polynomial.C (6 : ℚ) * (Polynomial.X + Polynomial.C 2) :=
    RatFunc.algebraMap_injective ℚ (by simpa [RatFunc.algebraMap_eq_C] using hcross)
  have hval := congrArg (Polynomial.eval 0) hpoly; norm_num at hval

end Witnesses

end SimpleGraph
