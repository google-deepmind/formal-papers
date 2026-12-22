module

public import PaperLib.Combinatorics.SimpleGraph.Brooks
public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

import PaperLib.FieldTheory.Finite.LinearizedPolynomial
import PaperLib.LinearAlgebra.Projectivization.Spread
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Grassmann Graphs, Brooks' Equality Theorem, Moore-Determinant Colorings, and Cliques

Reusable theory for $q$-Johnson (Grassmann) graphs $J_q(n, k)$ on $k$-dimensional
subspaces of a vector space $V$ over a division ring $F$:
1. Definition, boundary cases (`k = 0`, `k = 1`, `k = Module.finrank F V`),
   `LinearEquiv.grassmannGraphIso`, walk lower bounds and swap geodesics, connectedness,
   `@[simp, grind =]` formulas for `edist` and `dist`, diameter, distance-power adjacency and
   completeness threshold, and regularity for $J_q(n, k)$ and $J_q(n, k)^s$.
2. Brooks' equality characterization (`G.chromaticNumber = G.maxDegree + 1` iff complete or odd
   cycle) and Brooks bounds on $J_q(n, k)$ and $J_q(n, k)^s$.
3. D'haeseleer–Taranchuk (2026) coloring bound $\chi(J_q(n, k)) \le \binom{n}{1}_q$ via Moore
   determinants (`SimpleGraph.mooreDet_ne_zero_of_linearIndependent`, `SimpleGraph.mooreDet_mul`,
   `SimpleGraph.grassmannMoorePoint`).
4. Sunflower, subspace-containment, and distance-power cliques in $J_q(n, k)$ and $J_q(n, k)^s$,
   with concrete `[Nontrivial]` witnesses on `Fin 4 → ZMod 2`, `Fin 2 → ZMod 2`, and
   `Fin 3 → ZMod 2`.

## Main declarations

- **Part 1**: `SimpleGraph.grassmannGraph`, `SimpleGraph.grassmannGraph_def`,
  `SimpleGraph.grassmannGraph_adj`, `SimpleGraph.grassmannGraph_zero_eq_bot`,
  `SimpleGraph.grassmannGraph_one_eq_top`, `SimpleGraph.grassmannGraph_top_eq_bot`,
  `LinearEquiv.grassmannGraphIso`, `SimpleGraph.card_sub_finrank_inf_le_length_walk_grassmannGraph`,
  `SimpleGraph.exists_walk_grassmannGraph_length_eq`, `SimpleGraph.preconnected_grassmannGraph`,
  `SimpleGraph.connected_grassmannGraph`, `SimpleGraph.connected_grassmannGraph_iff`,
  `SimpleGraph.edist_grassmannGraph`, `SimpleGraph.dist_grassmannGraph`,
  `SimpleGraph.ediam_grassmannGraph`, `SimpleGraph.diam_grassmannGraph`,
  `SimpleGraph.graphPower_grassmannGraph_adj_iff`,
  `SimpleGraph.graphPower_grassmannGraph_eq_top_of_le`,
  `SimpleGraph.isRegularOfDegree_grassmannGraph`,
  `SimpleGraph.isRegularOfDegree_grassmannGraph_graphPower`.
- **Part 2**: `SimpleGraph.chromaticNumber_le_maxDegree_add_one_of_finite`,
  `SimpleGraph.colorable_maxDegree_of_connected_of_not_complete_of_not_oddCycle`,
  `SimpleGraph.chromaticNumber_eq_maxDegree_add_one_iff`,
  `SimpleGraph.chromaticNumber_grassmannGraph_le_brooks`,
  `SimpleGraph.chromaticNumber_grassmannGraph_graphPower_le_maxDegree_add_one`,
  `SimpleGraph.chromaticNumber_grassmannGraph_graphPower_le_degree`.
- **Part 3**: `SimpleGraph.mooreDet_ne_zero_of_linearIndependent`, `SimpleGraph.mooreDet_mul`,
  `SimpleGraph.grassmannMoorePoint`, `SimpleGraph.grassmannMoorePoint_eq_mk_of_linearIndependent`,
  `SimpleGraph.grassmannMoorePoint_ne_of_adj`, `SimpleGraph.colorable_grassmannGraph_qBinom_one`,
  `SimpleGraph.chromaticNumber_grassmannGraph_le_qBinom_one`.
- **Part 4**: `SimpleGraph.exists_isNClique_grassmannGraph_sunflower`,
  `SimpleGraph.le_cliqueNum_grassmannGraph_sunflower`,
  `SimpleGraph.exists_isNClique_grassmannGraph_subspace`,
  `SimpleGraph.le_cliqueNum_grassmannGraph_subspace`,
  `SimpleGraph.exists_isNClique_grassmannGraph_graphPower`,
  `SimpleGraph.le_cliqueNum_grassmannGraph_graphPower`,
  `SimpleGraph.le_chromaticNumber_grassmannGraph_graphPower`, and concrete witnesses.

## References

* Gianira N. Alfarano, Alessandro Neri, Beatrice Toesca, *Combinatorial constructions of
  Schubert subspace codes*, arXiv:2607.07479 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Grassmann Graph Definition, Isomorphisms, Metric, Diameter, and Regularity -/

/-- The **Grassmann graph** (or $q$-Johnson graph) $J_q(V, k)$ on $k$-dimensional subspaces
`{W : Submodule F V // Module.finrank F W = k}`, where two $k$-subspaces are adjacent iff
`Module.finrank F ↥(W₁.1 ⊓ W₂.1) + 1 = k` (automatically loopless even at `k = 0`). -/
def grassmannGraph (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V] (k : ℕ) :
    SimpleGraph {W : Submodule F V // Module.finrank F W = k} where
  Adj W₁ W₂ := Module.finrank F ↥(W₁.val ⊓ W₂.val) + 1 = k
  symm := ⟨fun _ _ h ↦ by rwa [inf_comm]⟩
  loopless := ⟨fun W h ↦ by rw [inf_idem, W.property] at h; omega⟩

/-- Definitional unfolding of `SimpleGraph.grassmannGraph` adjacency. -/
theorem grassmannGraph_def (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V] (k : ℕ) :
    (grassmannGraph F V k).Adj = fun (W₁ W₂ : {W : Submodule F V // Module.finrank F W = k}) ↦
      Module.finrank F ↥(W₁.val ⊓ W₂.val) + 1 = k := rfl

/-- Adjacency characterization in `SimpleGraph.grassmannGraph`. -/
@[simp, grind =]
theorem grassmannGraph_adj {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] {k : ℕ}
    (W₁ W₂ : {W : Submodule F V // Module.finrank F W = k}) :
    (grassmannGraph F V k).Adj W₁ W₂ ↔ Module.finrank F ↥(W₁.val ⊓ W₂.val) + 1 = k := Iff.rfl

/-- At `k = 0`, the Grassmann graph `grassmannGraph F V 0` is edgeless (`⊥`). -/
@[simp, grind =]
theorem grassmannGraph_zero_eq_bot (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V] :
    grassmannGraph F V 0 = ⊥ := by ext; simp

/-- At `k = 1`, distinct $1$-dimensional subspaces intersect trivially, so
`grassmannGraph F V 1 = ⊤`. -/
@[simp, grind =]
theorem grassmannGraph_one_eq_top (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V] :
    grassmannGraph F V 1 = ⊤ := by
  ext W₁ W₂; rw [grassmannGraph_adj, top_adj]
  refine ⟨fun h heq ↦ by subst heq; rw [inf_idem, W₁.property] at h; omega, fun hne ↦ ?_⟩
  have _ : FiniteDimensional F W₁.val := Module.finite_of_finrank_pos (by rw [W₁.property]; omega)
  have _ : FiniteDimensional F W₂.val := Module.finite_of_finrank_pos (by rw [W₂.property]; omega)
  have hlt : Module.finrank F ↥(W₁.val ⊓ W₂.val) < 1 := by
    by_contra! hge
    have h1 := Submodule.eq_of_le_of_finrank_eq (inf_le_left : W₁.val ⊓ W₂.val ≤ W₁.val)
      (by have := Submodule.finrank_mono (inf_le_left : W₁.val ⊓ W₂.val ≤ W₁.val); omega)
    have h2 := Submodule.eq_of_le_of_finrank_eq (inf_le_right : W₁.val ⊓ W₂.val ≤ W₂.val)
      (by have := Submodule.finrank_mono (inf_le_right : W₁.val ⊓ W₂.val ≤ W₂.val); omega)
    exact hne (Subtype.ext (h1.symm.trans h2))
  omega

/-- When `Module.finrank F V = k`, `grassmannGraph F V k = ⊥`. -/
theorem grassmannGraph_top_eq_bot {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {k : ℕ} (hV : Module.finrank F V = k) : grassmannGraph F V k = ⊥ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact grassmannGraph_zero_eq_bot F V
  · have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (hV ▸ hk)
    ext W₁ W₂; simp only [grassmannGraph_adj, bot_adj, iff_false]
    rw [Submodule.eq_top_of_finrank_eq (W₁.property.trans hV.symm),
      Submodule.eq_top_of_finrank_eq
          (W₂.property.trans hV.symm), inf_top_eq, finrank_top, hV]; omega

section Iso
variable {F V V' : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
  [AddCommGroup V'] [Module F V']

/-- Functorial graph isomorphism `grassmannGraph F V k ≃g grassmannGraph F V' k` induced by a
linear equivalence `e : V ≃ₗ[F] V'`. -/
def _root_.LinearEquiv.grassmannGraphIso (e : V ≃ₗ[F] V') (k : ℕ) :
    grassmannGraph F V k ≃g grassmannGraph F V' k where
  toFun W := ⟨W.val.map e.toLinearMap, by rw [LinearEquiv.finrank_map_eq, W.property]⟩
  invFun W := ⟨W.val.map e.symm.toLinearMap, by rw [LinearEquiv.finrank_map_eq, W.property]⟩
  left_inv W := Subtype.ext <| by ext; simp
  right_inv W := Subtype.ext <| by ext; simp
  map_rel_iff' {W₁ W₂} := by
    change Module.finrank F ↥(W₁.val.map e.toLinearMap ⊓ W₂.val.map e.toLinearMap) + 1 = k ↔
      Module.finrank F ↥(W₁.val ⊓ W₂.val) + 1 = k
    have hmap : (W₁.val ⊓ W₂.val).map e.toLinearMap =
        W₁.val.map e.toLinearMap ⊓ W₂.val.map e.toLinearMap := by
      ext y; simp only [Submodule.mem_map, Submodule.mem_inf, LinearEquiv.coe_toLinearMap]
      exact ⟨fun ⟨x, ⟨h₁, h₂⟩, hy⟩ ↦ ⟨⟨x, h₁, hy⟩, ⟨x, h₂, hy⟩⟩,
        fun ⟨⟨x₁, h₁, hy₁⟩, ⟨_, h₂, hy₂⟩⟩ ↦ ⟨x₁, ⟨h₁, e.injective (hy₁.trans hy₂.symm) ▸ h₂⟩, hy₁⟩⟩
    rw [← hmap, LinearEquiv.finrank_map_eq]

/-- Forward evaluation of `LinearEquiv.grassmannGraphIso` on the underlying submodule. -/
@[simp, grind =]
theorem _root_.LinearEquiv.grassmannGraphIso_apply_val (e : V ≃ₗ[F] V') (k : ℕ)
    (W : {W : Submodule F V // Module.finrank F W = k}) :
    (e.grassmannGraphIso k W).val = W.val.map e.toLinearMap := rfl

/-- Inverse evaluation of `LinearEquiv.grassmannGraphIso` on the underlying submodule. -/
@[simp, grind =]
theorem _root_.LinearEquiv.grassmannGraphIso_symm_apply_val (e : V ≃ₗ[F] V') (k : ℕ)
    (W : {W : Submodule F V' // Module.finrank F W = k}) :
    ((e.grassmannGraphIso k).symm W).val = W.val.map e.symm.toLinearMap := rfl
end Iso

section MetricAndDiameter
variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private lemma finrank_inf_le_finrank_inf_add_one_of_adj {k : ℕ}
    {A B C : {W : Submodule F V // Module.finrank F W = k}}
    (hadj : (grassmannGraph F V k).Adj A B) :
    Module.finrank F ↥(B.val ⊓ C.val) ≤ Module.finrank F ↥(A.val ⊓ C.val) + 1 := by
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (A.val ⊓ B.val) (B.val ⊓ C.val)
  have hsup : Module.finrank F ↥((A.val ⊓ B.val) ⊔ (B.val ⊓ C.val)) ≤ k :=
    (Submodule.finrank_mono (sup_le inf_le_right inf_le_left)).trans_eq B.property
  have hinf : Module.finrank F ↥((A.val ⊓ B.val) ⊓ (B.val ⊓ C.val)) ≤
      Module.finrank F ↥(A.val ⊓ C.val) :=
    Submodule.finrank_mono
      (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))
  have hadj' : Module.finrank F ↥(A.val ⊓ B.val) + 1 = k := (grassmannGraph_adj A B).mp hadj
  omega

/-- Any walk in `grassmannGraph F V k` between `W₁` and `W₂` has length at least
`k - Module.finrank F ↥(W₁.1 ⊓ W₂.1)`. -/
theorem card_sub_finrank_inf_le_length_walk_grassmannGraph {k : ℕ}
    {W₁ W₂ : {W : Submodule F V // Module.finrank F W = k}}
    (w : (grassmannGraph F V k).Walk W₁ W₂) :
    k - Module.finrank F ↥(W₁.val ⊓ W₂.val) ≤ w.length := by
  induction w with
  | @nil U => rw [inf_idem, U.property, Nat.sub_self]; exact Nat.zero_le _
  | @cons _ _ C hadj _ ih =>
    have := finrank_inf_le_finrank_inf_add_one_of_adj (C := C) hadj
    simp only [Walk.length_cons]; omega

private lemma exists_walk_grassmannGraph_of_sub_eq {k : ℕ} :
    ∀ (d : ℕ) (W₁ W₂ : {W : Submodule F V // Module.finrank F W = k}),
      k - Module.finrank F ↥(W₁.val ⊓ W₂.val) = d →
      ∃ w : (grassmannGraph F V k).Walk W₁ W₂, w.length = d
  | 0, W₁, W₂, hd => by
    have hle := (Submodule.finrank_mono (inf_le_left : W₁.val ⊓ W₂.val ≤
        W₁.val)).trans_eq W₁.property
    have hcard : Module.finrank F ↥(W₁.val ⊓ W₂.val) = k := by omega
    obtain rfl : W₁ = W₂ := Subtype.ext
      ((Submodule.eq_of_le_of_finrank_eq inf_le_left (hcard.trans W₁.property.symm)).symm.trans
        (Submodule.eq_of_le_of_finrank_eq inf_le_right (hcard.trans W₂.property.symm)))
    exact ⟨.nil, rfl⟩
  | d + 1, W₁, W₂, hd => by
    have hlt : Module.finrank F ↥(W₁.val ⊓ W₂.val) < k := by omega
    have hnot_le : ¬ W₂.val ≤ W₁.val := fun hsub ↦ by
      rw [show W₁.val ⊓ W₂.val = W₂.val from inf_eq_right.mpr hsub, W₂.property] at hlt
      exact Nat.lt_irrefl k hlt
    obtain ⟨y, hyW₂, hyW₁⟩ := not_le_iff_exists_mem_notMem.mp hnot_le
    let I₀ := (W₁.val ⊓ W₂.val).comap W₁.val.subtype
    have hI₀_dim : Module.finrank F I₀ = Module.finrank F ↥(W₁.val ⊓ W₂.val) :=
      (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
    obtain ⟨H₀, hH₀_dim, hH₀_inf⟩ := Submodule.exists_finrank_eq_add_and_inf_eq I₀ I₀ le_rfl
      (by rw [W₁.property, hI₀_dim]; omega :
        (k - 1) - Module.finrank F I₀ ≤ Module.finrank F W₁.val - Module.finrank F I₀)
    let H := H₀.map W₁.val.subtype
    have hH_le : H ≤ W₁.val := Submodule.map_subtype_le W₁.val H₀
    have hinf_le_H : W₁.val ⊓ W₂.val ≤ H := by
      have hm := Submodule.map_mono (f := W₁.val.subtype)
        (hH₀_inf ▸ (inf_le_left : H₀ ⊓ I₀ ≤ H₀) : I₀ ≤ H₀)
      rwa [Submodule.map_comap_subtype, inf_eq_right.mpr inf_le_left] at hm
    have hH_dim : Module.finrank F H = k - 1 := by
      rw [(Submodule.equivMapOfInjective W₁.val.subtype W₁.val.injective_subtype
          H₀).symm.finrank_eq,
        hH₀_dim, hI₀_dim]; omega
    let W'₀ := H ⊔ F ∙ y
    let W' : {W : Submodule F V // Module.finrank F W = k} :=
      ⟨W'₀, by rw [Submodule.finrank_sup_span_singleton (fun hy ↦ hyW₁ (hH_le hy)), hH_dim]; omega⟩
    have hadj : (grassmannGraph F V k).Adj W₁ W' := by
      rw [grassmannGraph_adj, inf_comm]; change Module.finrank F ↥(W'₀ ⊓ W₁.val) + 1 = k
      rw [Submodule.sup_span_singleton_inf_eq_of_notMem_sup (by rwa [sup_eq_right.mpr hH_le]),
        inf_eq_left.mpr hH_le, hH_dim]; omega
    have hH_inf_W₂ : H ⊓ W₂.val = W₁.val ⊓ W₂.val :=
      le_antisymm (inf_le_inf_right W₂.val hH_le) (le_inf hinf_le_H inf_le_right)
    have hinter_t : W'₀ ⊓ W₂.val = (W₁.val ⊓ W₂.val) ⊔ F ∙ y := by
      dsimp only [W'₀]
      rw [sup_comm H (F ∙ y), sup_inf_assoc_of_le H
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hyW₂)), hH_inf_W₂, sup_comm]
    have hdim_t : Module.finrank F ↥(W'₀ ⊓ W₂.val) = Module.finrank F ↥(W₁.val ⊓ W₂.val) + 1 := by
      rw [hinter_t, Submodule.finrank_sup_span_singleton
        (fun hy ↦ hyW₁ (Submodule.mem_inf.mp hy).1)]
    obtain ⟨w, hw⟩ := exists_walk_grassmannGraph_of_sub_eq d W' W₂
      (by change k - Module.finrank F ↥(W'₀ ⊓ W₂.val) = d; rw [hdim_t]; omega)
    exact ⟨.cons hadj w, by simp [hw]⟩

/-- Between any two $k$-subspaces `W₁` and `W₂` of a finite-dimensional vector space, there is a
swap walk in `grassmannGraph F V k` of exact length `k - Module.finrank F ↥(W₁.1 ⊓ W₂.1)`. -/
theorem exists_walk_grassmannGraph_length_eq {k : ℕ}
    (W₁ W₂ : {W : Submodule F V // Module.finrank F W = k}) :
    ∃ w : (grassmannGraph F V k).Walk W₁ W₂,
      w.length = k - Module.finrank F ↥(W₁.val ⊓ W₂.val) :=
  exists_walk_grassmannGraph_of_sub_eq (k - Module.finrank F ↥(W₁.val ⊓ W₂.val)) W₁ W₂ rfl

/-- The extended shortest-path distance in `grassmannGraph F V k` equals
`k - Module.finrank F ↥(W₁.1 ⊓ W₂.1)`. -/
@[simp, grind =]
theorem edist_grassmannGraph {k : ℕ} (W₁ W₂ : {W : Submodule F V // Module.finrank F W = k}) :
    (grassmannGraph F V k).edist W₁ W₂ = (k - Module.finrank F ↥(W₁.val ⊓ W₂.val) : ℕ) := by
  refine le_antisymm ?_
    (le_iInf fun w ↦ Nat.cast_le.mpr (card_sub_finrank_inf_le_length_walk_grassmannGraph w))
  obtain ⟨w, hw⟩ := exists_walk_grassmannGraph_length_eq W₁ W₂
  exact (edist_le w).trans_eq (by simp [hw])

/-- The shortest-path distance in `grassmannGraph F V k` equals
`k - Module.finrank F ↥(W₁.1 ⊓ W₂.1)`. -/
@[simp, grind =]
theorem dist_grassmannGraph {k : ℕ} (W₁ W₂ : {W : Submodule F V // Module.finrank F W = k}) :
    (grassmannGraph F V k).dist W₁ W₂ = k - Module.finrank F ↥(W₁.val ⊓ W₂.val) := by
  rw [SimpleGraph.dist, edist_grassmannGraph, ENat.toNat_natCast]

/-- When `k ≤ Module.finrank F V`, the extended diameter of `grassmannGraph F V k` equals
`min k (Module.finrank F V - k)`. -/
theorem ediam_grassmannGraph {k : ℕ} (hk : k ≤ Module.finrank F V) :
    (grassmannGraph F V k).ediam = (min k (Module.finrank F V - k) : ℕ) := by
  refine le_antisymm (ediam_le_of_edist_le fun W₁ W₂ ↦ ?_) ?_
  · rw [edist_grassmannGraph, Nat.cast_le, le_min_iff]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W₁.val W₂.val
    rw [W₁.property, W₂.property] at hsup; have hle := Submodule.finrank_le (W₁.val ⊔ W₂.val)
    exact ⟨Nat.sub_le _ _, by omega⟩
  · set m := min k (Module.finrank F V - k)
    obtain ⟨W₁₀, -, hW₁₀⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V)
      (by simpa [finrank_top] using hk)
    obtain ⟨W₂₀, hW₂₀, hinf⟩ := Submodule.exists_finrank_eq_and_finrank_inf_eq W₁₀ (h := k - m)
      (k := k) (by rw [hW₁₀]; omega) (by omega) (by rw [hW₁₀]; omega)
    have hed : (grassmannGraph F V k).edist ⟨W₁₀, hW₁₀⟩ ⟨W₂₀, hW₂₀⟩ = (m : ℕ) := by
      rw [edist_grassmannGraph]; change ((k - Module.finrank F ↥(W₁₀ ⊓ W₂₀) : ℕ) : ℕ∞) = (m : ℕ)
      rw [inf_comm, hinf]; congr 1; omega
    exact hed ▸ edist_le_ediam

/-- When `k ≤ Module.finrank F V`, the diameter of `grassmannGraph F V k` equals
`min k (Module.finrank F V - k)`. -/
theorem diam_grassmannGraph {k : ℕ} (hk : k ≤ Module.finrank F V) :
    (grassmannGraph F V k).diam = min k (Module.finrank F V - k) := by
  rw [diam, ediam_grassmannGraph hk, ENat.toNat_natCast]

/-- Adjacency in `(grassmannGraph F V k).graphPower s`:
`W₁ ≠ W₂ ∧ k ≤ Module.finrank F ↥(W₁.1 ⊓ W₂.1) + s`. -/
@[grind =]
theorem graphPower_grassmannGraph_adj_iff {k s : ℕ}
    (W₁ W₂ : {W : Submodule F V // Module.finrank F W = k}) :
    ((grassmannGraph F V k).graphPower s).Adj W₁ W₂ ↔
      W₁ ≠ W₂ ∧ k ≤ Module.finrank F ↥(W₁.val ⊓ W₂.val) + s := by
  rw [graphPower_adj, edist_grassmannGraph, Nat.cast_le, Nat.sub_le_iff_le_add, add_comm s]

/-- Once `s ≥ min k (Module.finrank F V - k)`, `(grassmannGraph F V k).graphPower s = ⊤`. -/
theorem graphPower_grassmannGraph_eq_top_of_le {k s : ℕ}
    (hs : min k (Module.finrank F V - k) ≤ s) :
    (grassmannGraph F V k).graphPower s = ⊤ := by
  ext W₁ W₂; rw [graphPower_grassmannGraph_adj_iff, top_adj, and_iff_left_iff_imp]; intro _
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W₁.val W₂.val
  rw [W₁.property, W₂.property] at hsup; have hle := Submodule.finrank_le (W₁.val ⊔ W₂.val); omega

private lemma finrank_inf_le_and_ge_of_ne {k : ℕ}
    {W₁ W₂ : {W : Submodule F V // Module.finrank F W = k}} (hne : W₁ ≠ W₂) :
    Module.finrank F ↥(W₁.val ⊓ W₂.val) < k ∧
      k - (Module.finrank F V - k) ≤ Module.finrank F ↥(W₁.val ⊓ W₂.val) := by
  have hlt : Module.finrank F ↥(W₁.val ⊓ W₂.val) < k :=
    lt_of_le_of_ne ((Submodule.finrank_mono inf_le_left).trans_eq W₁.property) fun heq ↦ hne <|
      Subtype.ext ((Submodule.eq_of_le_of_finrank_eq inf_le_left
          (heq.trans W₁.property.symm)).symm.trans
        (Submodule.eq_of_le_of_finrank_eq inf_le_right (heq.trans W₂.property.symm)))
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W₁.val W₂.val
  rw [W₁.property, W₂.property] at hsup; have hleV := Submodule.finrank_le (W₁.val ⊔ W₂.val); omega
end MetricAndDiameter

/-- Over a finite-dimensional vector space `V`, `grassmannGraph F V k` is preconnected. -/
theorem preconnected_grassmannGraph (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (k : ℕ) : (grassmannGraph F V k).Preconnected := fun W₁ W₂ ↦ by
  obtain ⟨w, -⟩ := exists_walk_grassmannGraph_length_eq W₁ W₂; exact ⟨w⟩

/-- When `k ≤ Module.finrank F V`, the Grassmann graph `grassmannGraph F V k` is connected. -/
theorem connected_grassmannGraph {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {k : ℕ} (hk : k ≤ Module.finrank F V) :
    (grassmannGraph F V k).Connected := by
  obtain ⟨W, -, hW⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V)
    (by simpa [finrank_top] using hk)
  have : Nonempty {W : Submodule F V // Module.finrank F W = k} := ⟨⟨W, hW⟩⟩
  exact ⟨preconnected_grassmannGraph F V k⟩

/-- Over a finite-dimensional vector space `V`, `grassmannGraph F V k` is connected if and only
if `k ≤ Module.finrank F V`. -/
theorem connected_grassmannGraph_iff (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (k : ℕ) :
    (grassmannGraph F V k).Connected ↔ k ≤ Module.finrank F V :=
  ⟨fun h ↦ let ⟨W⟩ := h.nonempty; W.property ▸ Submodule.finrank_le W.val, connected_grassmannGraph⟩

section Regularity
variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Every finite Grassmann graph `grassmannGraph F V k` with `k ≤ Module.finrank F V` is regular
of degree `Nat.card F * qBinom (Nat.card F) k 1 * qBinom (Nat.card F) (Module.finrank F V - k) 1`.
-/
theorem isRegularOfDegree_grassmannGraph {k : ℕ} (hk : k ≤ Module.finrank F V)
    [(grassmannGraph F V k).LocallyFinite] :
    (grassmannGraph F V k).IsRegularOfDegree
      (Nat.card F * qBinom (Nat.card F) k 1 * qBinom (Nat.card F) (Module.finrank F V - k) 1) := by
  intro W₁; rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have : IsEmpty ((grassmannGraph F V 0).neighborSet W₁) := ⟨fun ⟨_, h⟩ ↦ by simp at h⟩
    simp [qBinom_eq_zero_of_lt _ Nat.zero_lt_one]
  · let e : (grassmannGraph F V k).neighborSet W₁ ≃
        {B : Submodule F V // Module.finrank F B = k ∧ Module.finrank F ↥(B ⊓ W₁.val) = k - 1} :=
      { toFun := fun ⟨W₂, hW₂⟩ ↦ ⟨W₂.val, W₂.property, by
          rw [mem_neighborSet, grassmannGraph_adj, inf_comm] at hW₂; omega⟩
        invFun := fun ⟨B, hB, hinf⟩ ↦ ⟨⟨B, hB⟩, by
          rw [mem_neighborSet, grassmannGraph_adj]; change Module.finrank F ↥(W₁.val ⊓ B) + 1 = k
          rw [inf_comm, hinf]; omega⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hsub : k - (k - 1) = 1 := by omega
    have hsymm : qBinom (Nat.card F) k (k - 1) = qBinom (Nat.card F) k 1 := by
      rw [← qBinom_symm (Nat.card F) (Nat.sub_le k 1), hsub]
    rw [Nat.card_congr e, Submodule.natCard_finrank_eq_and_finrank_inf_eq W₁.val (Nat.sub_le k 1),
      W₁.property, hsub, hsymm]
    simp only [pow_one, mul_one]; ring

/-- Every finite distance-power Grassmann graph `(grassmannGraph F V k).graphPower s` is regular of
degree `∑ i ∈ Finset.Icc 1 (min s (min k (n - k))), q ^ (i ^ 2) * qBinom q k (k - i) *
qBinom q (n - k) i`. -/
theorem isRegularOfDegree_grassmannGraph_graphPower (k s : ℕ)
    [((grassmannGraph F V k).graphPower s).LocallyFinite] :
    ((grassmannGraph F V k).graphPower s).IsRegularOfDegree
      (∑ i ∈ Finset.Icc 1 (min s (min k (Module.finrank F V - k))),
        Nat.card F ^ (i ^ 2) * qBinom (Nat.card F) k (k - i) *
          qBinom (Nat.card F) (Module.finrank F V - k) i) := by
  classical
  intro W₁; rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  have hpart : ((grassmannGraph F V k).graphPower s).neighborSet W₁ ≃
      Σ i : Finset.Icc 1 (min s (min k (Module.finrank F V - k))),
        {B : Submodule F V // Module.finrank F B = k ∧
            Module.finrank F ↥(B ⊓ W₁.val) = k - i.val} :=
    { toFun := fun ⟨W₂, hW₂⟩ ↦
        ⟨⟨k - Module.finrank F ↥(W₁.val ⊓ W₂.val),
            let hadj := (graphPower_grassmannGraph_adj_iff W₁ W₂).mp hW₂
            let ⟨_, hge⟩ := finrank_inf_le_and_ge_of_ne hadj.1
            have hkn : k ≤ Module.finrank F V := W₁.property ▸ Submodule.finrank_le W₁.val
            Finset.mem_Icc.mpr ⟨by omega, le_min (by omega) (le_min (by omega) (by omega))⟩⟩,
          ⟨W₂.val, W₂.property, by
            have hle_k := (Submodule.finrank_mono (inf_le_left : W₁.val ⊓ W₂.val ≤
                W₁.val)).trans_eq W₁.property
            change Module.finrank F ↥(W₂.val ⊓ W₁.val) =
                k - (k - Module.finrank F ↥(W₁.val ⊓ W₂.val))
            rw [inf_comm, Nat.sub_sub_self hle_k]⟩⟩
      invFun := fun ⟨i, ⟨B, hB, hinf⟩⟩ ↦ ⟨⟨B, hB⟩, by
        have hi := Finset.mem_Icc.mp i.property; rw [mem_neighborSet,
            graphPower_grassmannGraph_adj_iff]
        refine ⟨fun heq ↦ ?_, ?_⟩
        · have heqB : W₁.val = B := congrArg Subtype.val heq
          rw [← heqB, inf_idem, W₁.property] at hinf; omega
        · change k ≤ Module.finrank F ↥(W₁.val ⊓ B) + s; rw [inf_comm, hinf]; omega⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨i, hi⟩, ⟨B, hB, hinf⟩⟩ ↦ by
        have hi' : 1 ≤ i ∧ i ≤ min s (min k (Module.finrank F V - k)) := Finset.mem_Icc.mp hi
        have hle_k : i ≤ k := hi'.2.trans ((min_le_right _ _).trans (min_le_left _ _))
        change Module.finrank F ↥(B ⊓ W₁.val) = k - i at hinf
        have hsub : k - Module.finrank F ↥(W₁.val ⊓ B) = i := by rw [inf_comm, hinf]; omega
        refine Sigma.ext (Subtype.ext hsub) ?_
        exact (Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [hsub])).mpr rfl }
  have _ : Finite V := Module.finite_of_finite F
  have _ : Finite (Submodule F V) := Finite.of_injective SetLike.coe SetLike.coe_injective
  have _ : Finite {W : Submodule F V // Module.finrank F W = k} := Subtype.finite
  have _ : ∀ i : Finset.Icc 1 (min s (min k (Module.finrank F V - k))),
      Finite {B : Submodule F V //
        Module.finrank F B = k ∧ Module.finrank F ↥(B ⊓ W₁.val) = k - i.val} :=
            fun _ ↦ Subtype.finite
  rw [Nat.card_congr hpart, Nat.card_sigma, ← Finset.sum_coe_sort
    (Finset.Icc 1 (min s (min k (Module.finrank F V - k))))
    (fun i ↦ Nat.card F ^ (i ^ 2) * qBinom (Nat.card F) k (k - i) *
      qBinom (Nat.card F) (Module.finrank F V - k) i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hle_k : i.val ≤ k :=
    (Finset.mem_Icc.mp i.property).2.trans ((min_le_right _ _).trans (min_le_left _ _))
  rw [Submodule.natCard_finrank_eq_and_finrank_inf_eq W₁.val (Nat.sub_le k i.val), W₁.property,
    Nat.sub_sub_self hle_k, sq]; ring
end Regularity

/-! ### 2. Brooks' Equality Theorem and Bounds on Grassmann Graphs -/

section BrooksEquality
variable {V : Type*}

/-- Elementary degree upper bound: for every finite simple graph `G`,
`G.chromaticNumber ≤ G.maxDegree + 1`. -/
theorem chromaticNumber_le_maxDegree_add_one_of_finite [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.chromaticNumber ≤ (G.maxDegree + 1 : ℕ) :=
  G.chromaticNumber_le_degeneracy_add_one.trans
    (by have := G.degeneracy_le_maxDegree; exact_mod_cast Nat.add_le_add_right this 1)

private lemma two_le_maxDegree_of_connected_of_ne_top [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hnot_top : G ≠ ⊤) : 2 ≤ G.maxDegree := by
  classical
  obtain ⟨x, y, hne, hnadj⟩ := ne_top_iff_exists_not_adj.mp hnot_top
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
  have hpath := p.isPath_of_length_eq_dist hp
  have hlen : 2 ≤ p.length := hp ▸ hconn.one_lt_dist_of_ne_of_not_adj hne hnadj
  have hne02 : p.getVert 0 ≠ p.getVert 2 := fun heq ↦ by
    have h0 : 0 < p.support.length := by rw [Walk.length_support]; omega
    have h2 : 2 < p.support.length := by rw [Walk.length_support]; omega
    have hinj := (List.Nodup.getElem_inj_iff hpath.support_nodup).mp
      ((Walk.support_getElem_eq_getVert p h0).trans
        (heq.trans (Walk.support_getElem_eq_getVert p h2).symm))
    omega
  have hsub : ({p.getVert 0, p.getVert 2} : Finset V) ⊆ G.neighborFinset (p.getVert 1) := fun w hw ↦
    (Finset.mem_insert.mp hw).elim
      (fun h ↦ (mem_neighborFinset G _ _).mpr
        (h ▸ (p.adj_getVert_succ (by omega : 0 < p.length)).symm))
      (fun h ↦ (mem_neighborFinset G _ _).mpr
        ((Finset.mem_singleton.mp h) ▸ p.adj_getVert_succ (by omega : 1 < p.length)))
  calc 2 = ({p.getVert 0, p.getVert 2} : Finset V).card := (Finset.card_pair hne02).symm
    _ ≤ (G.neighborFinset (p.getVert 1)).card := Finset.card_le_card hsub
    _ = G.degree (p.getVert 1) := card_neighborFinset_eq_degree G _
    _ ≤ G.maxDegree := G.degree_le_maxDegree _

private lemma exists_adj_mem_notMem_of_walk {G : SimpleGraph V} {S : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) : ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v _ hadj _ ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, hadj⟩

private lemma nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 2) :
    3 ≤ Fintype.card V ∧ Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  classical
  have hnot_acyc : ¬ G.IsAcyclic := fun hacyc ↦ by
    obtain ⟨v, _, hcard⟩ :=
      hacyc.isSubgraphDegenerate_one Set.univ Set.finite_univ ⟨hconn.nonempty.some, trivial⟩
    have hle : G.degree v ≤ 1 := by rw [← ncard_neighborSet]; simpa [neighborSet] using hcard
    have := hreg v; omega
  rw [isAcyclic_iff_forall_not_isCycle] at hnot_acyc; push Not at hnot_acyc
  obtain ⟨_, c, hc⟩ := hnot_acyc
  set m := c.length; have hm3 : 3 ≤ m := hc.three_le_length; have : NeZero m := ⟨by omega⟩
  let f : Fin m → V := fun i ↦ c.getVert (i.val + 1)
  have hf_inj : Function.Injective f := fun i j heq ↦ by
    have hlt : ∀ k : Fin m, k.val < c.support.tail.length := fun k ↦ by
      rw [List.length_tail, Walk.length_support]; omega
    have hget : ∀ k : Fin m, c.support.tail[k.val]'(hlt k) = f k := fun k ↦ by
      rw [List.getElem_tail, Walk.support_getElem_eq_getVert]
    exact Fin.ext ((List.Nodup.getElem_inj_iff hc.support_nodup).mp
      ((hget i).trans (heq.trans (hget j).symm)))
  have hval_add : ∀ i : Fin m, (i + 1).val = if i.val + 1 = m then 0 else i.val + 1 := fun i ↦ by
    rw [Fin.val_add, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)]
    split_ifs with h <;> [rw [h, Nat.mod_self]; exact Nat.mod_eq_of_lt (by omega)]
  have hf_adj : ∀ i : Fin m, G.Adj (f i) (f (i + 1)) := fun i ↦ by
    by_cases hlast : i.val + 1 = m
    · have h0 : f i = c.getVert 0 := by simp [f, hlast, m]
      have h1 : f (i + 1) = c.getVert 1 := by simp [f, hval_add i, hlast]
      rw [h0, h1]; exact c.adj_getVert_succ (by omega)
    · have h1 : (i + 1).val = i.val + 1 := by simp [hval_add i, hlast]
      simpa only [f, h1] using c.adj_getVert_succ (show i.val + 1 < c.length by omega)
  have hf_adj_prev : ∀ i : Fin m, G.Adj (f i) (f (i - 1)) := fun i ↦ by
    simpa only [sub_add_cancel] using (hf_adj (i - 1)).symm
  have hnbr : ∀ (i : Fin m) (w : V), G.Adj (f i) w → w = f (i + 1) ∨ w = f (i - 1) := by
    intro i w hadj
    have hab : f (i + 1) ≠ f (i - 1) := fun h ↦ by
      have hv := congrArg Fin.val (show i + 1 + 1 = i by rw [hf_inj h, sub_add_cancel])
      rw [hval_add (i + 1), hval_add i] at hv; split_ifs at hv <;> omega
    have hsub : ({f (i + 1), f (i - 1)} : Finset V) ⊆ G.neighborFinset (f i) := fun x hx ↦
      (Finset.mem_insert.mp hx).elim (fun h ↦ (mem_neighborFinset G _ _).mpr (h ▸ hf_adj i))
        (fun h ↦ (mem_neighborFinset G _ _).mpr ((Finset.mem_singleton.mp h) ▸ hf_adj_prev i))
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [card_neighborFinset_eq_degree, hreg (f i), Finset.card_pair hab])
    exact (Finset.mem_insert.mp (heq.symm ▸ (mem_neighborFinset G _ _).mpr hadj)).imp id
      Finset.mem_singleton.mp
  have hf_surj : Function.Surjective f := fun u ↦ by
    by_contra hu; obtain ⟨p⟩ := hconn (f 0) u
    obtain ⟨_, ⟨i, rfl⟩, y, hy, hxy⟩ :=
      exists_adj_mem_notMem_of_walk (S := Set.range f) p ⟨0, rfl⟩ hu
    exact (hnbr i y hxy).elim (fun h ↦ hy ⟨i + 1, h.symm⟩) (fun h ↦ hy ⟨i - 1, h.symm⟩)
  let e : Fin m ≃ V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hm_card : m = Fintype.card V := by simpa [Fintype.card_fin] using Fintype.card_congr e
  have hcyc_iff : ∀ i j : Fin m, (cycleGraph m).Adj i j ↔ j = i + 1 ∨ j = i - 1 := fun i j ↦ by
    rw [cycleGraph_adj']
    have h1 : (1 : Fin m).val = 1 := Fin.val_one' m ▸ Nat.mod_eq_of_lt (by omega)
    constructor
    · rintro (h | h) <;> [exact Or.inr (eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp
        (Fin.ext (h.trans h1.symm))).symm);
        exact Or.inl (sub_eq_iff_eq_add'.mp (Fin.ext (h.trans h1.symm)))]
    · rintro (rfl | rfl) <;>
        [exact Or.inr (by simp [Nat.mod_eq_of_lt (by omega : 1 < m)]);
          exact Or.inl (by simp [Nat.mod_eq_of_lt (by omega : 1 < m)])]
  let iso : cycleGraph m ≃g G :=
    { toEquiv := e
      map_rel_iff' := fun {i j} ↦ by
        rw [hcyc_iff i j]
        exact ⟨fun h ↦ (hnbr i (f j) h).imp (fun h ↦ hf_inj h) (fun h ↦ hf_inj h),
          fun h ↦ h.elim (fun h ↦ h ▸ hf_adj i) (fun h ↦ h ▸ hf_adj_prev i)⟩ }
  exact ⟨hm_card ▸ hm3, ⟨by rw [← hm_card]; exact iso.symm⟩⟩

private lemma cliqueFree_maxDegree_add_one_of_connected_of_ne_top [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hnot_top : G ≠ ⊤) :
    G.CliqueFree (G.maxDegree + 1) := by
  classical
  intro S hS; have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [hS.card_eq]; omega)
  have hnbr_eq : ∀ v ∈ S, G.neighborFinset v = S.erase v := fun v hv ↦ by
    have hsub : S.erase v ⊆ G.neighborFinset v := fun w hw ↦ (mem_neighborFinset G v w).mpr
      (hS.isClique hv (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1.symm)
    have hle : (G.neighborFinset v).card ≤ (S.erase v).card := by
      rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem hv, hS.card_eq]
      exact (G.degree_le_maxDegree v).trans (by omega)
    exact (Finset.eq_of_subset_of_card_le hsub hle).symm
  have hall : ∀ u : V, u ∈ S := fun u ↦ by
    by_contra huS; obtain ⟨v₀, hv₀⟩ := hS_ne; obtain ⟨p⟩ := hconn v₀ u
    obtain ⟨x, hxS, y, hyS, hxy⟩ := exists_adj_mem_notMem_of_walk (S := (S : Set V)) p hv₀ huS
    exact hyS (Finset.mem_of_mem_erase (hnbr_eq x hxS ▸ (mem_neighborFinset G x y).mpr hxy))
  exact hnot_top (eq_top_iff.mpr fun u v huv ↦ hS.isClique (hall u) (hall v) huv)

/-- **Brooks' Theorem (sharp colorability form)**: every finite connected simple graph `G` that
is neither complete (`G = ⊤`) nor an odd cycle (`cycleGraph (2 * m + 1)`, `1 ≤ m`) is
`G.maxDegree`-colorable. -/
theorem colorable_maxDegree_of_connected_of_not_complete_of_not_oddCycle [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hnot_top : G ≠ ⊤)
    (hnot_odd : ¬ ∃ m, 1 ≤ m ∧ Nonempty (G ≃g cycleGraph (2 * m + 1))) :
    G.Colorable G.maxDegree := by
  rcases eq_or_lt_of_le (two_le_maxDegree_of_connected_of_ne_top hconn hnot_top) with h2 | h3
  · rw [← h2]
    by_cases hlt : ∃ v, G.degree v < 2
    · exact colorable_of_connected_of_exists_degree_lt hconn
        (fun v ↦ (G.degree_le_maxDegree v).trans_eq h2.symm) hlt
    · push Not at hlt
      have hreg : G.IsRegularOfDegree 2 :=
        fun v ↦ le_antisymm ((G.degree_le_maxDegree v).trans_eq h2.symm) (hlt v)
      obtain ⟨_, ⟨iso⟩⟩ :=
        nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hconn hreg
      have heven : Even (Fintype.card V) := by
        rw [← Nat.not_odd_iff_even]
        rintro ⟨m, hm⟩; exact hnot_odd ⟨m, by omega, ⟨iso.trans (by rw [hm])⟩⟩
      exact (IsBipartite.cycleGraph_of_even heven).of_hom iso.toHom
  · exact colorable_of_maxDegree_le_of_cliqueFree h3 le_rfl
      (cliqueFree_maxDegree_add_one_of_connected_of_ne_top hconn hnot_top)

private lemma maxDegree_cycleGraph_odd {m : ℕ} (hm : 1 ≤ m) :
    (cycleGraph (2 * m + 1)).maxDegree = 2 := by
  obtain ⟨r, hr⟩ : ∃ r, 2 * m + 1 = r + 3 := ⟨2 * m - 2, by omega⟩
  have hreg : (cycleGraph (r + 3)).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
  rw [← hr] at hreg; exact hreg.maxDegree_eq

/-- **Brooks' Equality Characterization**: for a finite connected simple graph `G`,
`G.chromaticNumber = G.maxDegree + 1` if and only if `G` is a complete graph (`G = ⊤`) or an odd
cycle (`cycleGraph (2 * m + 1)`, `1 ≤ m`). -/
theorem chromaticNumber_eq_maxDegree_add_one_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) :
    G.chromaticNumber = (G.maxDegree + 1 : ℕ) ↔
      G = ⊤ ∨ ∃ m, 1 ≤ m ∧ Nonempty (G ≃g cycleGraph (2 * m + 1)) := by
  constructor
  · intro hchi; by_contra hnot; rw [not_or] at hnot
    have hle := (colorable_maxDegree_of_connected_of_not_complete_of_not_oddCycle
      hconn hnot.1 hnot.2).chromaticNumber_le
    rw [hchi] at hle
    have hle' : G.maxDegree + 1 ≤ G.maxDegree := by exact_mod_cast hle
    omega
  · rintro (rfl | ⟨m, hm, ⟨iso⟩⟩)
    · have _ : Nonempty V := hconn.nonempty
      have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
      have hreg : (⊤ : SimpleGraph V).IsRegularOfDegree (Fintype.card V - 1) := fun v ↦ by
        let _ := Classical.decEq V; convert complete_graph_degree v
      rw [chromaticNumber_top, hreg.maxDegree_eq, Nat.cast_inj]; omega
    · have hchi : G.chromaticNumber = 3 := by
        rw [chromaticNumber_congr iso,
          chromaticNumber_cycleGraph_of_odd (2 * m + 1) (by omega) ⟨m, rfl⟩]
      have hdeg : G.maxDegree = 2 := iso.maxDegree_eq.trans (maxDegree_cycleGraph_odd hm)
      rw [hchi, hdeg]; rfl
end BrooksEquality

section GrassmannBrooks
variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

private lemma eighteen_le_grassmann_deg {q k n : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) (hkn : k + 2 ≤ n) :
    18 ≤ q * qBinom q k 1 * qBinom q (n - k) 1 := by
  have hbound : ∀ m, 2 ≤ m → 3 ≤ qBinom q m 1 := fun m hm ↦ by
    rw [qBinom_one_right]
    have hle := Finset.sum_le_sum_of_subset (f := fun i ↦ q ^ i) (Finset.range_mono hm)
    have h2 : ∑ i ∈ Finset.range 2, q ^ i = 1 + q := by simp [Finset.sum_range_succ]
    omega
  have h1 := hbound k hk; have h2 := hbound (n - k) (by omega)
  calc 18 = 2 * 3 * 3 := by norm_num
    _ ≤ q * qBinom q k 1 * qBinom q (n - k) 1 := by gcongr

private lemma chromaticNumber_le_of_not_top_of_eighteen_le {V' : Type*} [Fintype V']
    {G : SimpleGraph V'} [DecidableRel G.Adj] (hconn : G.Connected) (hnot_top : G ≠ ⊤)
    (h18 : 18 ≤ G.maxDegree) : G.chromaticNumber ≤ G.maxDegree := by
  have hnot_odd : ¬ ∃ m, 1 ≤ m ∧ Nonempty (G ≃g cycleGraph (2 * m + 1)) := by
    rintro ⟨m, hm, ⟨iso⟩⟩
    have := iso.maxDegree_eq.trans (maxDegree_cycleGraph_odd hm); omega
  exact (colorable_maxDegree_of_connected_of_not_complete_of_not_oddCycle
    hconn hnot_top hnot_odd).chromaticNumber_le

/-- **Brooks bound for Grassmann graphs**: when `2 ≤ k` and `k + 2 ≤ Module.finrank F V`,
`grassmannGraph F V k` is neither complete nor an odd cycle, so its chromatic number is at most its
regularity degree `Nat.card F * qBinom (Nat.card F) k 1 * qBinom (Nat.card F) (n - k) 1`. -/
theorem chromaticNumber_grassmannGraph_le_brooks {k : ℕ} (hk : 2 ≤ k)
    (hkn : k + 2 ≤ Module.finrank F V) :
    (grassmannGraph F V k).chromaticNumber ≤
      (Nat.card F * qBinom (Nat.card F) k 1 *
        qBinom (Nat.card F) (Module.finrank F V - k) 1 : ℕ) := by
  classical
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have _ : Finite V := Module.finite_of_finite F
  let _ : Fintype {W : Submodule F V // Module.finrank F W = k} := Fintype.ofFinite _
  let G := grassmannGraph F V k
  have hconn : G.Connected := connected_grassmannGraph (by omega)
  have _ : Nonempty {W : Submodule F V // Module.finrank F W = k} := hconn.nonempty
  have hmax : G.maxDegree =
      Nat.card F * qBinom (Nat.card F) k 1 * qBinom (Nat.card F) (Module.finrank F V - k) 1 :=
    (isRegularOfDegree_grassmannGraph (by omega)).maxDegree_eq
  have h18 : 18 ≤ G.maxDegree := hmax ▸ eighteen_le_grassmann_deg Finite.one_lt_card hk hkn
  have hnot_top : G ≠ ⊤ := fun htop ↦ by
    have hed := ediam_grassmannGraph (F := F) (V := V) (k := k) (by omega)
    have h1 : (⊤ : SimpleGraph {W : Submodule F V // Module.finrank F W = k}).ediam ≤ 1 :=
      ediam_le_of_edist_le fun W₁ W₂ ↦ by simp [edist_top]; split_ifs <;> simp
    dsimp [G] at htop; rw [htop] at hed
    have h2 : (2 : ℕ∞) ≤ (min k (Module.finrank F V - k) : ℕ) := by exact_mod_cast (by omega)
    have hle := h2.trans (hed.symm.trans_le h1); norm_num at hle
  exact hmax ▸ chromaticNumber_le_of_not_top_of_eighteen_le hconn hnot_top h18

/-- General `Δ + 1` chromatic-number bound for distance powers of finite Grassmann graphs. -/
theorem chromaticNumber_grassmannGraph_graphPower_le_maxDegree_add_one [FiniteDimensional F V]
    (k s : ℕ) :
    ((grassmannGraph F V k).graphPower s).chromaticNumber ≤
      (∑ i ∈ Finset.Icc 1 (min s (min k (Module.finrank F V - k))),
        Nat.card F ^ (i ^ 2) * qBinom (Nat.card F) k (k - i) *
          qBinom (Nat.card F) (Module.finrank F V - k) i + 1 : ℕ) := by
  classical
  have _ : Finite V := Module.finite_of_finite F
  let _ : Fintype {W : Submodule F V // Module.finrank F W = k} := Fintype.ofFinite _
  let G := (grassmannGraph F V k).graphPower s
  have hreg := isRegularOfDegree_grassmannGraph_graphPower (F := F) (V := V) k s
  have hmax : G.maxDegree ≤
      ∑ i ∈ Finset.Icc 1 (min s (min k (Module.finrank F V - k))),
        Nat.card F ^ (i ^ 2) * qBinom (Nat.card F) k (k - i) *
          qBinom (Nat.card F) (Module.finrank F V - k) i := by
    cases isEmpty_or_nonempty {W : Submodule F V // Module.finrank F W = k}
    · simp
    · exact (IsRegularOfDegree.maxDegree_eq (G := G) (fun W ↦ by convert hreg W)).le
  exact G.chromaticNumber_le_maxDegree_add_one_of_finite.trans
    (by exact_mod_cast Nat.add_le_add_right hmax 1)

/-- **Brooks bound for Grassmann graph distance powers**: when `1 ≤ s` and
`s < min k (Module.finrank F V - k)`, `(grassmannGraph F V k).graphPower s` is connected,
non-complete, and of degree at least `18`, so its chromatic number is at most its degree. -/
theorem chromaticNumber_grassmannGraph_graphPower_le_degree {k s : ℕ} (hs : 1 ≤ s)
    (hsk : s < min k (Module.finrank F V - k)) :
    ((grassmannGraph F V k).graphPower s).chromaticNumber ≤
      (∑ i ∈ Finset.Icc 1 s,
        Nat.card F ^ (i ^ 2) * qBinom (Nat.card F) k (k - i) *
          qBinom (Nat.card F) (Module.finrank F V - k) i : ℕ) := by
  classical
  have hk2 : 2 ≤ k := by have := lt_of_le_of_lt hs (hsk.trans_le (min_le_left _ _)); omega
  have hkn : k + 2 ≤ Module.finrank F V := by
    have := lt_of_le_of_lt hs (hsk.trans_le (min_le_right _ _)); omega
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have _ : Finite V := Module.finite_of_finite F
  let _ : Fintype {W : Submodule F V // Module.finrank F W = k} := Fintype.ofFinite _
  let G := (grassmannGraph F V k).graphPower s
  have hconn : G.Connected :=
    (connected_grassmannGraph (F := F) (V := V) (by omega)).mono fun W₁ W₂ hadj ↦ by
      rw [graphPower_adj]
      exact ⟨hadj.ne, by rw [edist_eq_one_iff_adj.mpr hadj]; exact_mod_cast hs⟩
  have hmin : min s (min k (Module.finrank F V - k)) = s := min_eq_left hsk.le
  have _ : Nonempty {W : Submodule F V // Module.finrank F W = k} := hconn.nonempty
  have hmax : G.maxDegree =
      ∑ i ∈ Finset.Icc 1 s,
        Nat.card F ^ (i ^ 2) * qBinom (Nat.card F) k (k - i) *
          qBinom (Nat.card F) (Module.finrank F V - k) i := by
    have hreg := isRegularOfDegree_grassmannGraph_graphPower (F := F) (V := V) k s
    rw [hmin] at hreg; exact IsRegularOfDegree.maxDegree_eq (G := G) (fun W ↦ by convert hreg W)
  have h18 : 18 ≤ G.maxDegree := by
    rw [hmax]
    have hterm := Finset.single_le_sum (f := fun i ↦
      Nat.card F ^ (i ^ 2) * qBinom (Nat.card F) k (k - i) *
        qBinom (Nat.card F) (Module.finrank F V - k) i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, hs⟩)
    have h18' := eighteen_le_grassmann_deg (Finite.one_lt_card (α := F)) hk2 hkn
    rw [← qBinom_symm (Nat.card F) (by omega : 1 ≤ k)] at h18'
    simp only [one_pow, pow_one] at hterm; exact h18'.trans hterm
  have hnot_top : G ≠ ⊤ := fun htop ↦ by
    obtain ⟨W₁⟩ := hconn.nonempty
    obtain ⟨W₂₀, hW₂₀, hinf⟩ := Submodule.exists_finrank_eq_and_finrank_inf_eq W₁.val
      (h := k - (s + 1)) (k := k) (by rw [W₁.property]; omega) (by omega)
      (by have := lt_of_le_of_lt hs (hsk.trans_le (min_le_right _ _)); rw [W₁.property]; omega)
    let W₂ : {W : Submodule F V // Module.finrank F W = k} := ⟨W₂₀, hW₂₀⟩
    have hne : W₁ ≠ W₂ := fun heq ↦ by
      have heq' : W₁.val = W₂₀ := congrArg Subtype.val heq
      rw [← heq', inf_idem, W₁.property] at hinf; omega
    have hadj : G.Adj W₁ W₂ := by rw [htop, top_adj]; exact hne
    rw [graphPower_grassmannGraph_adj_iff] at hadj
    change W₁ ≠ W₂ ∧ k ≤ Module.finrank F ↥(W₁.val ⊓ W₂₀) + s at hadj
    rw [inf_comm, hinf] at hadj
    have := lt_of_le_of_lt hs (hsk.trans_le (min_le_left _ _)); omega
  exact hmax ▸ chromaticNumber_le_of_not_top_of_eighteen_le hconn hnot_top h18
end GrassmannBrooks

/-! ### 3. D'haeseleer–Taranchuk Bound via Moore Determinants -/

section MooreColoring
open scoped LinearAlgebra.Projectivization

/-- **Moore determinant nonvanishing**: if `F` is a finite field of order `q := Nat.card F`,
`E / F` is a field extension, and `w : Fin k → E` is `F`-linearly independent, then the Moore
matrix `(w i ^ (q ^ j.1))_{i, j}` has nonzero determinant. -/
theorem mooreDet_ne_zero_of_linearIndependent {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] {k : ℕ} {w : Fin k → E} (hw : LinearIndependent F w) :
    Matrix.det (Matrix.of fun i j : Fin k ↦ w i ^ (Nat.card F ^ j.val)) ≠ 0 := by
  classical
  let _ := Fintype.ofFinite F
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [Matrix.det_isEmpty]
  · set q := Nat.card F; have hq : 1 < q := Finite.one_lt_card; intro hdet
    obtain ⟨c, hc_ne, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let P : Polynomial E := ∑ j : Fin k, Polynomial.C (c j) * Polynomial.X ^ (q ^ j.val)
    have hP_ne : P ≠ 0 := fun hP0 ↦ by
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc_ne
      have hcoeff := congrArg (fun p : Polynomial E ↦ p.coeff (q ^ j₀.val)) hP0
      rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Finset.sum_eq_single j₀] at hcoeff
      · exact hj₀ (by simpa using hcoeff)
      · intro j _ hne; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
        exact fun heq ↦ hne (Fin.ext (Nat.pow_right_injective hq heq.symm))
      · exact fun hnot ↦ (hnot (Finset.mem_univ _)).elim
    have hP_deg : P.natDegree ≤ q ^ (k - 1) := (Polynomial.natDegree_sum_le _ _).trans
      (Finset.sup_le fun j _ ↦
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.pow_le_pow_right hq.le (by omega)))
    have hP_lin : P.IsQLinearized q := Finset.sum_induction
      (fun j ↦ Polynomial.C (c j) * Polynomial.X ^ (q ^ j.val))
      (fun p : Polynomial E ↦ p.IsQLinearized q) (fun _ _ ha hb ↦ ha.add hb)
      (Polynomial.IsQLinearized.zero q) fun j _ ↦ Polynomial.IsQLinearized.C_mul_X_pow q j.val (c j)
    let S : Submodule F E := Submodule.span F (Set.range w)
    have hS_sub : S ≤ hP_lin.rootSubmodule := Submodule.span_le.mpr <| by
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, hP_lin.mem_rootSubmodule, ← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hi := congrFun hMc i; rw [Matrix.mulVec, dotProduct] at hi
      simpa [Matrix.of_apply, mul_comm] using hi
    have hS_dim : Module.finrank F S = k := by rw [finrank_span_eq_card hw, Fintype.card_fin]
    have _ : Module.Finite F S := FiniteDimensional.of_finrank_eq_succ
      (by rw [hS_dim]; exact (Nat.sub_add_cancel hk_pos).symm)
    have _ : Finite S := Module.finite_of_finite F; let _ : Fintype S := Fintype.ofFinite S
    let rootsSet : Finset E := Finset.univ.image (Subtype.val : S → E)
    have hroots_card : rootsSet.card = q ^ k := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
        Module.card_eq_pow_finrank (K := F) (V := S), hS_dim, ← Nat.card_eq_fintype_card]
    have hsub_roots : rootsSet.val ⊆ P.roots := fun x hx ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, ← hP_lin.mem_rootSubmodule]
      exact hS_sub u.property
    have hle := ((Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub_roots)).trans
      (Polynomial.card_roots' P)).trans hP_deg
    rw [Finset.card_val, hroots_card] at hle
    exact (Nat.pow_lt_pow_right hq (by omega : k - 1 < k)).not_ge hle

/-- **Basis-change covariance of the Moore determinant**: replacing `w` by `A • w` scales the
Moore determinant by `algebraMap F E A.det`. -/
theorem mooreDet_mul {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) F) (w : Fin k → E) :
    Matrix.det (Matrix.of fun i j : Fin k ↦ (∑ r : Fin k, A i r • w r) ^ (Nat.card F ^ j.val)) =
      algebraMap F E A.det *
        Matrix.det (Matrix.of fun i j : Fin k ↦ w i ^ (Nat.card F ^ j.val)) := by
  let _ := Fintype.ofFinite F
  have hmat : (Matrix.of fun i j : Fin k ↦ (∑ r : Fin k, A i r • w r) ^ (Nat.card F ^ j.val)) =
      A.map (algebraMap F E) * (Matrix.of fun i j : Fin k ↦ w i ^ (Nat.card F ^ j.val)) := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_apply, ← TauCeti.FiniteField.frobeniusAlgHom_pow_apply F E
        j.val,
      map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Matrix.map_apply,
      Matrix.of_apply, Algebra.smul_def]
  rw [hmat, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

/-- Canonical projective Moore determinant point `ℙ F E` associated to a $k$-subspace
`W ≤ E`. -/
noncomputable def grassmannMoorePoint {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    {k : ℕ} (W : {W : Submodule F E // Module.finrank F W = k}) : ℙ F E :=
  if hk : k = 0 then Projectivization.mk F (1 : E) one_ne_zero
  else
    have _ : Module.Finite F W.val := Module.finite_of_finrank_pos (by rw [W.property]; omega)
    let b := Module.finBasisOfFinrankEq F W.val W.property
    let w : Fin k → E := fun i ↦ (b i : E)
    have hw : LinearIndependent F w :=
      (LinearMap.linearIndependent_iff W.val.subtype (Submodule.ker_subtype W.val)).mpr
        b.linearIndependent
    Projectivization.mk F (Matrix.det (Matrix.of fun i j : Fin k ↦ w i ^ (Nat.card F ^ j.val)))
      (mooreDet_ne_zero_of_linearIndependent hw)

/-- Well-definedness of `SimpleGraph.grassmannMoorePoint`: any `F`-linearly independent tuple
`w' : Fin k → E` spanning `W.1` yields the same projective point in `ℙ F E`. -/
theorem grassmannMoorePoint_eq_mk_of_linearIndependent {F E : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] {k : ℕ} (W : {W : Submodule F E // Module.finrank F W = k})
    {w' : Fin k → E} (hw' : LinearIndependent F w')
    (hspan : Submodule.span F (Set.range w') = W.val) :
    grassmannMoorePoint W =
      Projectivization.mk F
        (Matrix.det (Matrix.of fun i j : Fin k ↦ w' i ^ (Nat.card F ^ j.val)))
        (mooreDet_ne_zero_of_linearIndependent hw') := by
  by_cases hk : k = 0
  · subst hk; simp [grassmannMoorePoint, Matrix.det_isEmpty]
  · have _ : Module.Finite F W.val := Module.finite_of_finrank_pos (by rw [W.property]; omega)
    let b := Module.finBasisOfFinrankEq F W.val W.property
    let w : Fin k → E := fun i ↦ (b i : E)
    let A : Matrix (Fin k) (Fin k) F := fun i r ↦
      b.repr ⟨w' i, hspan ▸ Submodule.subset_span (Set.mem_range_self i)⟩ r
    have hw'_eq : ∀ i : Fin k, w' i = ∑ r : Fin k, A i r • w r := fun i ↦
      (congrArg W.val.subtype
          (b.sum_repr ⟨w' i, hspan ▸ Submodule.subset_span ⟨i, rfl⟩⟩)).symm.trans
        (by simp only [A, w, map_sum, map_smul, Submodule.coe_subtype])
    have hdet :
        Matrix.det (Matrix.of fun i j : Fin k ↦ w' i ^ (Nat.card F ^ j.val)) =
          A.det • Matrix.det (Matrix.of fun i j : Fin k ↦ w i ^ (Nat.card F ^ j.val)) := by
      simp_rw [hw'_eq, mooreDet_mul, Algebra.smul_def]
    simp only [grassmannMoorePoint, hk, ↓reduceDIte]
    symm; rw [Projectivization.mk_eq_mk_iff']; exact ⟨A.det, hdet.symm⟩

private lemma linearIndependent_fin_snoc {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    {m : ℕ} {u : Fin m → E} (hu : LinearIndependent F u) {v : E}
    (hv : v ∉ Submodule.span F (Set.range u)) : LinearIndependent F (Fin.snoc u v) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_castSucc] at hc
  have hlast : c (Fin.last m) = 0 := by
    by_contra hne
    have hsum : ∑ j : Fin m, c j.castSucc • u j + c (Fin.last m) • v = 0 := by
      simpa [Fin.snoc_castSucc, Fin.snoc_last] using hc
    have hv_eq : v = (-(c (Fin.last m))⁻¹) • ∑ j : Fin m, c j.castSucc • u j := by
      have h1 := eq_neg_of_add_eq_zero_right hsum
      rw [← one_smul F v, ← inv_mul_cancel₀ hne, mul_smul, h1, smul_neg, neg_smul]
    exact hv (hv_eq ▸ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))))
  have hcast := Fintype.linearIndependent_iff.mp hu (fun j ↦ c j.castSucc)
    (by simpa [hlast, Fin.snoc_castSucc, Fin.snoc_last] using hc)
  exact Fin.lastCases hlast hcast

/-- **Adjacency separation for `SimpleGraph.grassmannMoorePoint`**: adjacent $k$-subspaces in
`grassmannGraph F E k` map to distinct points of `ℙ F E`. -/
theorem grassmannMoorePoint_ne_of_adj {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    {k : ℕ} {W₁ W₂ : {W : Submodule F E // Module.finrank F W = k}}
    (hadj : (grassmannGraph F E k).Adj W₁ W₂) :
    grassmannMoorePoint W₁ ≠ grassmannMoorePoint W₂ := by
  let _ := Fintype.ofFinite F
  have hinf : Module.finrank F ↥(W₁.val ⊓ W₂.val) + 1 = k := (grassmannGraph_adj W₁ W₂).mp hadj
  have hk_pos : 1 ≤ k := by omega
  let m := k - 1; have hm : m + 1 = k := by omega
  let I := W₁.val ⊓ W₂.val
  have _ : FiniteDimensional F W₁.val := Module.finite_of_finrank_pos (by omega)
  have _ : FiniteDimensional F W₂.val := Module.finite_of_finrank_pos (by omega)
  have _ : FiniteDimensional F I := Module.Finite.of_injective
    (Submodule.inclusion (inf_le_left : I ≤ W₁.val)) (Submodule.inclusion_injective _)
  let bI := Module.finBasisOfFinrankEq F I (by dsimp [I, m]; omega : Module.finrank F I = m)
  let u : Fin m → E := fun i ↦ (bI i : E)
  have hu_li : LinearIndependent F u :=
    (LinearMap.linearIndependent_iff I.subtype (Submodule.ker_subtype I)).mpr bI.linearIndependent
  have hu_span : Submodule.span F (Set.range u) = I := by
    have hmap : Submodule.span F (Set.range u) = (⊤ : Submodule F I).map I.subtype := by
      rw [← bI.span_eq, Submodule.map_span, ← Set.range_comp]; rfl
    rw [hmap, Submodule.map_top, Submodule.range_subtype]
  obtain ⟨v₁, hv₁W₁, hv₁I⟩ := not_le_iff_exists_mem_notMem.mp
    (fun h ↦ by have := Submodule.finrank_mono h; dsimp [I] at this; omega : ¬ W₁.val ≤ I)
  obtain ⟨v₂, hv₂W₂, hv₂I⟩ := not_le_iff_exists_mem_notMem.mp
    (fun h ↦ by have := Submodule.finrank_mono h; dsimp [I] at this; omega : ¬ W₂.val ≤ I)
  have hw₁_li := linearIndependent_fin_snoc hu_li (hu_span.symm ▸ hv₁I)
  have hw₂_li := linearIndependent_fin_snoc hu_li (hu_span.symm ▸ hv₂I)
  have hspan_snoc : ∀ {W : Submodule F E} {v : E} (hvW : v ∈ W) (hIW : I ≤ W)
      (hWdim : Module.finrank F W = k) (hwli : LinearIndependent F (Fin.snoc u v)),
      Submodule.span F (Set.range (Fin.snoc u v)) = W := fun {W v} hvW hIW hWdim hwli ↦ by
    have _ : FiniteDimensional F W := Module.finite_of_finrank_pos (by omega)
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_)
      (by rw [finrank_span_eq_card hwli, Fintype.card_fin, hm, hWdim])
    rintro x ⟨i, rfl⟩
    exact Fin.lastCases (by simpa [Fin.snoc_last] using hvW)
      (fun j ↦ by rw [Fin.snoc_castSucc]; exact hIW (hu_span ▸ Submodule.subset_span ⟨j, rfl⟩)) i
  let w₁ : Fin k → E := fun i ↦ Fin.snoc (α := fun _ ↦ E) u v₁ (finCongr hm.symm i)
  let w₂ : Fin k → E := fun i ↦ Fin.snoc (α := fun _ ↦ E) u v₂ (finCongr hm.symm i)
  have hw₁_li' : LinearIndependent F w₁ := hw₁_li.comp _ (finCongr hm.symm).injective
  have hw₂_li' : LinearIndependent F w₂ := hw₂_li.comp _ (finCongr hm.symm).injective
  have hw₁_range : Set.range w₁ = Set.range (Fin.snoc u v₁) := by
    ext x; simp only [Set.mem_range, w₁]; exact Equiv.exists_congr_left (finCongr hm.symm)
  have hw₂_range : Set.range w₂ = Set.range (Fin.snoc u v₂) := by
    ext x; simp only [Set.mem_range, w₂]; exact Equiv.exists_congr_left (finCongr hm.symm)
  rw [grassmannMoorePoint_eq_mk_of_linearIndependent W₁ hw₁_li'
      (hw₁_range ▸ hspan_snoc hv₁W₁ inf_le_left W₁.property hw₁_li),
    grassmannMoorePoint_eq_mk_of_linearIndependent W₂ hw₂_li'
      (hw₂_range ▸ hspan_snoc hv₂W₂ inf_le_right W₂.property hw₂_li)]
  intro heq; rw [eq_comm, Projectivization.mk_eq_mk_iff'] at heq; obtain ⟨a, ha⟩ := heq
  let mooreMat := fun (g : Fin (m + 1) → E) ↦
    Matrix.of fun i j : Fin (m + 1) ↦ g i ^ (Nat.card F ^ j.val)
  have hreidx : ∀ (g : Fin (m + 1) → E),
      Matrix.det (Matrix.of fun i j : Fin k ↦ g (finCongr hm.symm i) ^ (Nat.card F ^ j.val)) =
        (mooreMat g).det := fun g ↦ by
    rw [← Matrix.det_reindex_self (finCongr hm) (mooreMat g)]; rfl
  change a • (Matrix.det (Matrix.of fun i j : Fin k ↦
      Fin.snoc (α := fun _ ↦ E) u v₁ (finCongr hm.symm i) ^ (Nat.card F ^ j.val))) =
    Matrix.det (Matrix.of fun i j : Fin k ↦
      Fin.snoc (α := fun _ ↦ E) u v₂ (finCongr hm.symm i) ^ (Nat.card F ^ j.val)) at ha
  rw [hreidx (Fin.snoc u v₁), hreidx (Fin.snoc u v₂)] at ha
  let v : E := v₂ - a • v₁; let M₁ := mooreMat (Fin.snoc u v₁)
  have hupd : ∀ x : E, mooreMat (Fin.snoc u x) =
      M₁.updateRow (Fin.last m) (fun j ↦ x ^ (Nat.card F ^ j.val)) := fun x ↦ by
    ext i j; refine Fin.lastCases (by simp [mooreMat]) (fun r ↦ by simp [mooreMat, M₁]) i
  have hrow_diff : (fun j : Fin (m + 1) ↦ v ^ (Nat.card F ^ j.val)) =
      (fun j ↦ v₂ ^ (Nat.card F ^ j.val)) +
        (-algebraMap F E a) • (fun j ↦ v₁ ^ (Nat.card F ^ j.val)) := by
    ext j; simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul]
    rw [← TauCeti.FiniteField.frobeniusAlgHom_pow_apply F E j.val, map_sub, map_smul,
      TauCeti.FiniteField.frobeniusAlgHom_pow_apply, TauCeti.FiniteField.frobeniusAlgHom_pow_apply,
      Algebra.smul_def, sub_eq_add_neg]
  have hM₃_det : (mooreMat (Fin.snoc u v)).det = 0 := by
    rw [hupd v, hrow_diff, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, ← hupd v₂,
      ← hupd v₁]
    change (mooreMat (Fin.snoc u v₂)).det + (-algebraMap F E a) * M₁.det = 0
    rw [← ha, Algebra.smul_def]; ring
  have hv_mem : v ∈ Submodule.span F (Set.range u) := by
    by_contra hv_not
    exact mooreDet_ne_zero_of_linearIndependent (linearIndependent_fin_snoc hu_li hv_not) hM₃_det
  rw [hu_span] at hv_mem
  have hv₂_mem : v₂ ∈ W₁.val := by
    rw [← sub_add_cancel v₂ (a • v₁)]
    exact W₁.val.add_mem hv_mem.1 (W₁.val.smul_mem a hv₁W₁)
  exact hv₂I ⟨hv₂_mem, hv₂W₂⟩

/-- **D'haeseleer–Taranchuk (2026) colorability bound**: for `1 ≤ k ≤ Module.finrank F V` over a
finite field `F`, `grassmannGraph F V k` is `qBinom (Nat.card F) (Module.finrank F V) 1`-colorable.
-/
theorem colorable_grassmannGraph_qBinom_one {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Module.finrank F V) :
    (grassmannGraph F V k).Colorable (qBinom (Nat.card F) (Module.finrank F V) 1) := by
  classical
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  set n := Module.finrank F V
  obtain ⟨E, _, _, _, hfinE⟩ := Projectivization.exists_finiteField_extension_finrank F
    (by omega : 1 ≤ n)
  let _ : Finite E := inferInstance; let _ : Fintype (ℙ F E) := Fintype.ofFinite _
  let iso : grassmannGraph F V k ≃g grassmannGraph F E k :=
    (LinearEquiv.ofFinrankEq V E hfinE.symm).grassmannGraphIso k
  have hcard : Fintype.card (ℙ F E) = qBinom (Nat.card F) n 1 := by
    rw [← Nat.card_eq_fintype_card, Projectivization.card_of_finrank F E hfinE, qBinom_one_right]
  let c₀ : (grassmannGraph F E k).Coloring (ℙ F E) :=
    Coloring.mk grassmannMoorePoint fun hadj ↦ grassmannMoorePoint_ne_of_adj hadj
  exact (hcard ▸ c₀.colorable).of_hom iso.toHom

/-- **D'haeseleer–Taranchuk (2026) chromatic bound**: for `1 ≤ k ≤ Module.finrank F V` over a
finite field `F`,
`(grassmannGraph F V k).chromaticNumber ≤ qBinom (Nat.card F) (Module.finrank F V) 1`. -/
theorem chromaticNumber_grassmannGraph_le_qBinom_one {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Module.finrank F V) :
    (grassmannGraph F V k).chromaticNumber ≤
      (qBinom (Nat.card F) (Module.finrank F V) 1 : ℕ) :=
  (colorable_grassmannGraph_qBinom_one hk hkn).chromaticNumber_le
end MooreColoring

/-! ### 4. Cliques in $J_q(n, k)$ and $J_q(n, k)^s$, and Concrete Witnesses -/

section Cliques
variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

private lemma exists_isNClique_grassmannGraph_graphPower_super {k s d : ℕ}
    [FiniteDimensional F V] (hdk : d ≤ k) (hkn : k ≤ Module.finrank F V) (hks : k - d ≤ s) :
    ∃ S : Finset {W : Submodule F V // Module.finrank F W = k},
      ((grassmannGraph F V k).graphPower s).IsNClique
        (qBinom (Nat.card F) (Module.finrank F V - d) (k - d)) S := by
  classical
  have _ : Finite V := Module.finite_of_finite F
  have _ : Finite (Submodule F V) := Finite.of_injective SetLike.coe SetLike.coe_injective
  let _ : Fintype {W : Submodule F V // Module.finrank F W = k} := Fintype.ofFinite _
  obtain ⟨U, -, hU⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V)
    (by rw [finrank_top]; omega : d ≤ Module.finrank F (⊤ : Submodule F V))
  let S : Finset {W : Submodule F V // Module.finrank F W = k} :=
      Finset.univ.filter fun W ↦ U ≤ W.val
  refine ⟨S, ⟨fun W₁ hW₁ W₂ hW₂ hne ↦ ?_, ?_⟩⟩
  · have hle : d ≤ Module.finrank F ↥(W₁.val ⊓ W₂.val) :=
      hU ▸ Submodule.finrank_mono (le_inf (Finset.mem_filter.mp hW₁).2 (Finset.mem_filter.mp hW₂).2)
    rw [graphPower_grassmannGraph_adj_iff]; exact ⟨hne, by omega⟩
  · let T := {B : Submodule F V //
      U ≤ B ∧ B ≤ ⊤ ∧ Module.finrank F B = Module.finrank F U + (k - d)}
    let _ : Fintype T := Fintype.ofFinite _
    let e : S ≃ T :=
      { toFun := fun ⟨W, hW⟩ ↦ ⟨W.val,
          (Finset.mem_filter.mp hW).2, le_top, by rw [W.property, hU]; omega⟩
        invFun := fun ⟨B, hUB, _, hB⟩ ↦ ⟨⟨B, by rw [hB, hU]; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUB⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, ← Nat.card_eq_fintype_card,
      Submodule.natCard_le_and_le_and_finrank_eq (le_top : U ≤ ⊤) (k - d), finrank_top, hU]

private lemma exists_isNClique_grassmannGraph_graphPower_sub {k s m : ℕ}
    [FiniteDimensional F V] (hkm : k ≤ m) (hmn : m ≤ Module.finrank F V) (hms : m - k ≤ s) :
    ∃ S : Finset {W : Submodule F V // Module.finrank F W = k},
      ((grassmannGraph F V k).graphPower s).IsNClique (qBinom (Nat.card F) m (m - k)) S := by
  classical
  have _ : Finite V := Module.finite_of_finite F
  have _ : Finite (Submodule F V) := Finite.of_injective SetLike.coe SetLike.coe_injective
  let _ : Fintype {W : Submodule F V // Module.finrank F W = k} := Fintype.ofFinite _
  obtain ⟨M, -, hM⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V)
    (by rw [finrank_top]; exact hmn : m ≤ Module.finrank F (⊤ : Submodule F V))
  let S : Finset {W : Submodule F V // Module.finrank F W = k} :=
      Finset.univ.filter fun W ↦ W.val ≤ M
  refine ⟨S, ⟨fun W₁ hW₁ W₂ hW₂ hne ↦ ?_, ?_⟩⟩
  · have hsup_le : Module.finrank F ↥(W₁.val ⊔ W₂.val) ≤ m :=
      hM ▸ Submodule.finrank_mono (sup_le (Finset.mem_filter.mp hW₁).2 (Finset.mem_filter.mp hW₂).2)
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq W₁.val W₂.val
    rw [W₁.property, W₂.property] at hmod; rw [graphPower_grassmannGraph_adj_iff]; exact ⟨hne, by
        omega⟩
  · let T := {B : Submodule F V // B ≤ M ∧ Module.finrank F B = k}
    let _ : Fintype T := Fintype.ofFinite _
    let e : S ≃ T :=
      { toFun := fun ⟨W, hW⟩ ↦ ⟨W.val, (Finset.mem_filter.mp hW).2, W.property⟩
        invFun := fun ⟨B, hBM, hB⟩ ↦ ⟨⟨B, hB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBM⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, ← Nat.card_eq_fintype_card,
      Submodule.natCard_le_and_finrank_eq M k, hM, ← qBinom_symm (Nat.card F) hkm]

private lemma card_le_cliqueNum_of_exists_isNClique {k n : ℕ}
    (hpos : 0 < Module.finrank F V) {G : SimpleGraph {W : Submodule F V // Module.finrank F W = k}}
    (hex : ∃ S : Finset {W : Submodule F V // Module.finrank F W = k}, G.IsNClique n S) :
    n ≤ G.cliqueNum := by
  classical
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos hpos
  have _ : Finite V := Module.finite_of_finite F
  have _ : Finite {W : Submodule F V // Module.finrank F W = k} := Subtype.finite
  obtain ⟨S, hS⟩ := hex
  exact hS.card_eq ▸ hS.isClique.card_le_cliqueNum

/-- **Sunflower clique in $J_q(n, k)$**: for `1 ≤ k ≤ Module.finrank F V`, the $k$-subspaces
containing a fixed $(k - 1)$-subspace form a clique of size
`qBinom (Nat.card F) (Module.finrank F V - k + 1) 1` in `grassmannGraph F V k`. -/
theorem exists_isNClique_grassmannGraph_sunflower {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ Module.finrank F V) :
    ∃ S : Finset {W : Submodule F V // Module.finrank F W = k},
      (grassmannGraph F V k).IsNClique
        (qBinom (Nat.card F) (Module.finrank F V - k + 1) 1) S := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨S, hS⟩ := exists_isNClique_grassmannGraph_graphPower_super (F := F) (V := V)
    (k := k) (s := 1) (d := k - 1) (Nat.sub_le k 1) hkn (by omega)
  rw [graphPower_one, show Module.finrank F V - (k - 1) = Module.finrank F V - k + 1 by omega,
    show k - (k - 1) = 1 by omega] at hS
  exact ⟨S, hS⟩

/-- Sunflower clique lower bound on the clique number of `grassmannGraph F V k`. -/
theorem le_cliqueNum_grassmannGraph_sunflower {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ Module.finrank F V) :
    qBinom (Nat.card F) (Module.finrank F V - k + 1) 1 ≤ (grassmannGraph F V k).cliqueNum :=
  card_le_cliqueNum_of_exists_isNClique (F := F) (V := V) (by omega)
    (exists_isNClique_grassmannGraph_sunflower hk hkn)

/-- **Subspace-containment clique in $J_q(n, k)$**: for `k + 1 ≤ Module.finrank F V`, the
$k$-subspaces contained in a fixed $(k + 1)$-subspace form a clique of size
`qBinom (Nat.card F) (k + 1) 1` in `grassmannGraph F V k`. -/
theorem exists_isNClique_grassmannGraph_subspace {k : ℕ} (hkn : k + 1 ≤ Module.finrank F V) :
    ∃ S : Finset {W : Submodule F V // Module.finrank F W = k},
      (grassmannGraph F V k).IsNClique (qBinom (Nat.card F) (k + 1) 1) S := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨S, hS⟩ := exists_isNClique_grassmannGraph_graphPower_sub (F := F) (V := V)
    (k := k) (s := 1) (m := k + 1) (Nat.le_succ k) hkn (by omega)
  rw [graphPower_one, Nat.add_sub_cancel_left] at hS
  exact ⟨S, hS⟩

/-- Subspace-containment clique lower bound on the clique number of `grassmannGraph F V k`. -/
theorem le_cliqueNum_grassmannGraph_subspace {k : ℕ} (hkn : k + 1 ≤ Module.finrank F V) :
    qBinom (Nat.card F) (k + 1) 1 ≤ (grassmannGraph F V k).cliqueNum :=
  card_le_cliqueNum_of_exists_isNClique (F := F) (V := V) (by omega)
    (exists_isNClique_grassmannGraph_subspace hkn)

/-- **Clique construction in distance powers $J_q(n, k)^s$**: whenever
`s < min k (Module.finrank F V - k)`, `(grassmannGraph F V k).graphPower s` contains a clique of
size `qBinom (Nat.card F) (max k (Module.finrank F V - k) + s) s`. -/
theorem exists_isNClique_grassmannGraph_graphPower {k s : ℕ}
    (hs : s < min k (Module.finrank F V - k)) :
    ∃ S : Finset {W : Submodule F V // Module.finrank F W = k},
      ((grassmannGraph F V k).graphPower s).IsNClique
        (qBinom (Nat.card F) (max k (Module.finrank F V - k) + s) s) S := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  rcases le_total k (Module.finrank F V - k) with hle | hle
  · obtain ⟨S, hS⟩ := exists_isNClique_grassmannGraph_graphPower_super (F := F) (V := V)
      (k := k) (s := s) (d := k - s) (Nat.sub_le k s) (by omega) (by omega)
    rw [max_eq_right hle]; exact ⟨S, by convert hS using 2 <;> omega⟩
  · obtain ⟨S, hS⟩ := exists_isNClique_grassmannGraph_graphPower_sub (F := F) (V := V)
      (k := k) (s := s) (m := k + s) (Nat.le_add_right k s) (by omega) (by omega)
    rw [max_eq_left hle]; exact ⟨S, by convert hS using 2; omega⟩

/-- Clique-number lower bound in $J_q(n, k)^s$: for `s < min k (Module.finrank F V - k)`,
`qBinom (Nat.card F) (max k (Module.finrank F V - k) + s) s ≤
((grassmannGraph F V k).graphPower s).cliqueNum`. -/
theorem le_cliqueNum_grassmannGraph_graphPower {k s : ℕ}
    (hs : s < min k (Module.finrank F V - k)) :
    qBinom (Nat.card F) (max k (Module.finrank F V - k) + s) s ≤
      ((grassmannGraph F V k).graphPower s).cliqueNum :=
  card_le_cliqueNum_of_exists_isNClique (F := F) (V := V) (by omega)
    (exists_isNClique_grassmannGraph_graphPower hs)

/-- Chromatic-number lower bound in $J_q(n, k)^s$: for `s < min k (Module.finrank F V - k)`,
`qBinom (Nat.card F) (max k (Module.finrank F V - k) + s) s ≤
((grassmannGraph F V k).graphPower s).chromaticNumber`. -/
theorem le_chromaticNumber_grassmannGraph_graphPower {k s : ℕ}
    (hs : s < min k (Module.finrank F V - k)) :
    ((qBinom (Nat.card F) (max k (Module.finrank F V - k) + s) s : ℕ) : ℕ∞) ≤
      ((grassmannGraph F V k).graphPower s).chromaticNumber :=
  (Nat.cast_le.mpr (le_cliqueNum_grassmannGraph_graphPower (F := F) (V := V) hs)).trans
    cliqueNum_le_chromaticNumber
end Cliques

section Witnesses
/-- Concrete `[Nontrivial]` Brooks bound on $J_2(4, 2)$:
`χ(grassmannGraph (ZMod 2) (Fin 4 → ZMod 2) 2) ≤ 18`. -/
theorem chromaticNumber_grassmannGraph_zmod_two_fin_four_two_le_brooks :
    (grassmannGraph (ZMod 2) (Fin 4 → ZMod 2) 2).chromaticNumber ≤ (18 : ℕ) := by
  have h := chromaticNumber_grassmannGraph_le_brooks (F := ZMod 2) (V := Fin 4 → ZMod 2)
    (k := 2) le_rfl (by simp)
  rwa [Nat.card_zmod, Module.finrank_fin_fun, show 4 - 2 = 2 by rfl,
    show 2 * qBinom 2 2 1 * qBinom 2 2 1 = 18 by decide] at h

/-- Concrete `[Nontrivial]` D'haeseleer–Taranchuk bound on $J_2(4, 2)$:
`χ(grassmannGraph (ZMod 2) (Fin 4 → ZMod 2) 2) ≤ 15` (strictly tighter than Brooks' `18`). -/
theorem chromaticNumber_grassmannGraph_zmod_two_fin_four_two_le_qBinom :
    (grassmannGraph (ZMod 2) (Fin 4 → ZMod 2) 2).chromaticNumber ≤ (15 : ℕ) := by
  have h := chromaticNumber_grassmannGraph_le_qBinom_one (F := ZMod 2) (V := Fin 4 → ZMod 2)
    (k := 2) (by decide) (by simp)
  rwa [Nat.card_zmod, Module.finrank_fin_fun, show qBinom 2 4 1 = 15 by decide] at h

/-- Concrete `[Nontrivial]` clique lower bound on $J_2(4, 2)$:
`7 ≤ (grassmannGraph (ZMod 2) (Fin 4 → ZMod 2) 2).cliqueNum` (and `7 ≤ χ`). -/
theorem le_cliqueNum_grassmannGraph_zmod_two_fin_four_two :
    7 ≤ (grassmannGraph (ZMod 2) (Fin 4 → ZMod 2) 2).cliqueNum ∧
      (7 : ℕ∞) ≤ (grassmannGraph (ZMod 2) (Fin 4 → ZMod 2) 2).chromaticNumber := by
  have hω := le_cliqueNum_grassmannGraph_sunflower (F := ZMod 2) (V := Fin 4 → ZMod 2)
    (k := 2) (by decide) (by simp)
  rw [Nat.card_zmod, Module.finrank_fin_fun, show qBinom 2 (4 - 2 + 1) 1 = 7 by decide] at hω
  exact ⟨hω, (Nat.cast_le.mpr hω).trans cliqueNum_le_chromaticNumber⟩

/-- Sharpness witness for Brooks' equality and D'haeseleer–Taranchuk on $J_2(2, 1) \cong K_3$:
`χ(grassmannGraph (ZMod 2) (Fin 2 → ZMod 2) 1) = 3 = Δ + 1 = qBinom 2 2 1`. -/
theorem chromaticNumber_grassmannGraph_zmod_two_fin_two_one :
    (grassmannGraph (ZMod 2) (Fin 2 → ZMod 2) 1).chromaticNumber = 3 := by
  classical
  have _ : Finite (Fin 2 → ZMod 2) := inferInstance
  let _ : Fintype {W : Submodule (ZMod 2) (Fin 2 → ZMod 2) // Module.finrank (ZMod 2) W = 1} :=
    Fintype.ofFinite _
  rw [grassmannGraph_one_eq_top, chromaticNumber_top, ← Nat.card_eq_fintype_card,
    Submodule.natCard_finrank_eq, Nat.card_zmod, Module.finrank_fin_fun,
    show qBinom 2 2 1 = 3 by decide]; rfl

/-- Negative `[Nontrivial]` witness: `grassmannGraph (ZMod 2) (Fin 3 → ZMod 2) 4` is not
connected since `4 > Module.finrank (ZMod 2) (Fin 3 → ZMod 2)`. -/
theorem not_connected_grassmannGraph_zmod_two_fin_three_four :
    ¬ (grassmannGraph (ZMod 2) (Fin 3 → ZMod 2) 4).Connected := by
  rw [connected_grassmannGraph_iff, Module.finrank_fin_fun]; decide
end Witnesses

end SimpleGraph
