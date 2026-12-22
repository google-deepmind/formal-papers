module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.LinearAlgebra.Projectivization.Constructions

import PaperLib.Combinatorics.FiniteFieldIncidence.ProjectiveLineResidue
import Mathlib.Combinatorics.Configuration
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FinCases

/-!
# Projective Polarity Graphs $H_q$ and Edge-Deleted Polarity Graphs $H_q'$

This module develops the Erdős–Rényi–Brown projective polarity graph $H_q$
(`SimpleGraph.projectivePolarityGraph`) on the projective plane `ℙ F (Fin 3 → F)` over an
arbitrary field `F`, together with its edge-deleted modification $H_q'$
(`SimpleGraph.deletedPolarityGraph`) due to Erdős, Pach, Pollack, and Tuza, under standard Lean
axioms.

1. **Projective polarity graph $H_q$**: vertices are projective points `ℙ F (Fin 3 → F)`, with
   distinct `u ≠ v` adjacent iff `u.orthogonal v` (`u ⬝ᵥ v = 0`). Over any field `F`,
   `projectivePolarityGraph F` is $C_4$-free and has extended diameter at most `2` (hence is
   connected). Over a finite field `F` of order `q = Fintype.card F`, it has `q ^ 2 + q + 1`
   vertices, degrees `q` (at self-orthogonal points) and `q + 1` (at non-self-orthogonal points),
   both degrees occur, and at least `q * (q ^ 2 + q + 1) / 2` edges.
2. **Deleted polarity graph $H_q'$**: given a self-orthogonal point `z` and distinct neighbors
   `u, v` of `z` in `projectivePolarityGraph F`, deleting `z` and all edges joining a neighbor of
   `u` to a neighbor of `v` produces a $C_4$-free graph on `q ^ 2 + q` vertices with minimum degree
   at least `q - 1`, `degree u = degree v = q`, `4 ≤ edist u v`, and connectedness whenever
   `3 ≤ Fintype.card F`.
3. **Prime-power realizations and witnesses**: packaged `Fin n` existence theorems for prime powers
   (`SimpleGraph.exists_projectivePolarityGraph_of_isPrimePow`,
   `SimpleGraph.exists_deletedPolarityGraph_of_isPrimePow`) and concrete witnesses over `ZMod 2`
   (including sharpness of `3 ≤ Fintype.card F` for connectivity of $H_q'$) and `GaloisField 2 2`
   (order `4`).

## Main declarations

- `SimpleGraph.instFintypeProjectivizationFinThree`,
  `SimpleGraph.instDecidableEqProjectivizationFinThree`,
  `SimpleGraph.instDecidableOrthogonalFinThree`: scoped finite-field `Fintype` and computable
  `DecidableEq` / `Decidable` instances on `ℙ F (Fin 3 → F)`.
- `SimpleGraph.projectivePolarityGraph`, `SimpleGraph.projectivePolarityGraph_def`,
  `SimpleGraph.projectivePolarityGraph_adj`, `SimpleGraph.projectivePolarityGraph_adj_mk`,
  `SimpleGraph.instDecidableRelProjectivePolarityGraphAdj`: the projective polarity graph $H_q$.
- `SimpleGraph.card_projectivePolarityGraph`,
  `SimpleGraph.free_cycleGraph_four_projectivePolarityGraph`,
  `SimpleGraph.ediam_projectivePolarityGraph_le_two`,
  `SimpleGraph.connected_projectivePolarityGraph`: order, $C_4$-freeness, diameter `≤ 2`, and
  connectedness of $H_q$.
- `SimpleGraph.card_orthogonal_fin_three`,
  `SimpleGraph.degree_projectivePolarityGraph_eq_ite`,
  `SimpleGraph.card_le_degree_projectivePolarityGraph`,
  `SimpleGraph.degree_projectivePolarityGraph_le_card_add_one`,
  `SimpleGraph.card_edgeFinset_projectivePolarityGraph_ge`,
  `SimpleGraph.exists_self_orthogonal_fin_three`,
  `SimpleGraph.exists_not_self_orthogonal_fin_three`,
  `SimpleGraph.not_adj_of_orthogonal_self`,
  `SimpleGraph.not_adj_of_adj_of_orthogonal_self`,
  `SimpleGraph.exists_degree_projectivePolarityGraph_eq_card`,
  `SimpleGraph.exists_degree_projectivePolarityGraph_eq_card_add_one`: degree formulas, edge-count
  lower bound, and self-orthogonal points.
- `SimpleGraph.deletedPolarityGraph`, `SimpleGraph.deletedPolarityGraph_def`,
  `SimpleGraph.deletedPolarityGraph_adj`,
  `SimpleGraph.instDecidableRelDeletedPolarityGraphAdj`,
  `SimpleGraph.deletedPolarityGraphCopy`, `SimpleGraph.card_deletedPolarityGraph`,
  `SimpleGraph.free_cycleGraph_four_deletedPolarityGraph`,
  `SimpleGraph.card_sub_one_le_degree_deletedPolarityGraph`,
  `SimpleGraph.degree_deletedPolarityGraph_eq_card_of_adj`,
  `SimpleGraph.le_edist_deletedPolarityGraph_u_v`,
  `SimpleGraph.connected_deletedPolarityGraph`,
  `SimpleGraph.le_dist_deletedPolarityGraph_u_v`: the deleted polarity graph $H_q'$ and its
  order, $C_4$-freeness, degree, distance, and connectivity properties.
- `SimpleGraph.exists_projectivePolarityGraph_of_isPrimePow`,
  `SimpleGraph.exists_deletedPolarityGraph_of_isPrimePow`: packaged `Fin n` prime-power
  constructions.
- `SimpleGraph.not_connected_deletedPolarityGraph_zmod_two`: sharpness witness over `ZMod 2`.

## References

* Peter Dankelmann, Alex Alochukwu, *Wiener index in graphs with given minimum degree and
  maximum degree*, arXiv:2011.13970 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open scoped LinearAlgebra.Projectivization Matrix

private lemma ortho_symm {F : Type*} [Field F] {u v : ℙ F (Fin 3 → F)}
    (h : u.orthogonal v) : v.orthogonal u :=
  Projectivization.orthogonal_comm.mp h

/-! ### 1. The Projective Polarity Graph $H_q$ -/

section ProjectivePolarityGraph

/-- Scoped noncomputable `Fintype` instance on `ℙ F (Fin 3 → F)` for any finite field `F`. -/
noncomputable scoped instance instFintypeProjectivizationFinThree
    (F : Type*) [Field F] [Fintype F] : Fintype (ℙ F (Fin 3 → F)) :=
  Fintype.ofFinite _

/-- Scoped computable `DecidableEq` instance on `ℙ F (Fin 3 → F)` via cross-product vanishing. -/
scoped instance instDecidableEqProjectivizationFinThree (F : Type*) [Field F]
    [DecidableEq F] : DecidableEq (ℙ F (Fin 3 → F)) :=
  fun u v ↦ Quotient.recOnSubsingleton₂ u v fun a b ↦
    decidable_of_iff (crossProduct a.val b.val = 0)
      (Projectivization.mk_eq_mk_iff_crossProduct_eq_zero a.property b.property).symm

/-- Scoped computable decidability of projective orthogonality on `ℙ F (Fin 3 → F)`. -/
scoped instance instDecidableOrthogonalFinThree {F : Type*} [Field F] [DecidableEq F]
    (u v : ℙ F (Fin 3 → F)) : Decidable (u.orthogonal v) :=
  Quotient.recOnSubsingleton₂ u v fun a b ↦
    decidable_of_iff (a.val ⬝ᵥ b.val =
        0) (Projectivization.orthogonal_mk a.property b.property).symm

/-- The Erdős–Rényi–Brown projective polarity graph $H_q$ on `ℙ F (Fin 3 → F)`: two distinct
projective points are adjacent iff they are orthogonal under the standard dot product. -/
@[expose] def projectivePolarityGraph (F : Type*) [Field F] : SimpleGraph (ℙ F (Fin 3 → F)) where
  Adj u v := u ≠ v ∧ u.orthogonal v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Projectivization.orthogonal_comm.mp h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `SimpleGraph.projectivePolarityGraph`. -/
lemma projectivePolarityGraph_def (F : Type*) [Field F] :
    projectivePolarityGraph F =
      { Adj := fun u v ↦ u ≠ v ∧ u.orthogonal v
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Projectivization.orthogonal_comm.mp h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  rfl

/-- Adjacency characterization for `SimpleGraph.projectivePolarityGraph`. -/
@[simp, grind =]
theorem projectivePolarityGraph_adj {F : Type*} [Field F] {u v : ℙ F (Fin 3 → F)} :
    (projectivePolarityGraph F).Adj u v ↔ u ≠ v ∧ u.orthogonal v :=
  Iff.rfl

/-- Representative `Projectivization.mk` adjacency characterization for
`SimpleGraph.projectivePolarityGraph`. -/
theorem projectivePolarityGraph_adj_mk {F : Type*} [Field F] {v w : Fin 3 → F}
    (hv : v ≠ 0) (hw : w ≠ 0) :
    (projectivePolarityGraph F).Adj (Projectivization.mk F v hv) (Projectivization.mk F w hw) ↔
      Projectivization.mk F v hv ≠ Projectivization.mk F w hw ∧ v ⬝ᵥ w = 0 := by
  rw [projectivePolarityGraph_adj, Projectivization.orthogonal_mk hv hw]

/-- Computable decidable adjacency for `SimpleGraph.projectivePolarityGraph`. -/
instance instDecidableRelProjectivePolarityGraphAdj (F : Type*) [Field F]
    [DecidableEq F] : DecidableRel (projectivePolarityGraph F).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ u.orthogonal v) projectivePolarityGraph_adj.symm

/-- Over a finite field `F`, `ℙ F (Fin 3 → F)` has `Fintype.card F ^ 2 + Fintype.card F + 1`
vertices. -/
theorem card_projectivePolarityGraph (F : Type*) [Field F] [Fintype F] :
    Fintype.card (ℙ F (Fin 3 → F)) = Fintype.card F ^ 2 + Fintype.card F + 1 := by
  rw [Fintype.card_eq_nat_card, FiniteFieldIncidence.natCard_projectivization_fin_three,
    Nat.card_eq_fintype_card]

/-- Over any field `F`, `SimpleGraph.projectivePolarityGraph F` is $C_4$-free. -/
theorem free_cycleGraph_four_projectivePolarityGraph (F : Type*) [Field F] :
    (cycleGraph 4).Free (projectivePolarityGraph F) := by
  rintro ⟨f⟩
  have h01 : (projectivePolarityGraph F).Adj (f 0) (f 1) := f.toHom.map_rel (by decide)
  have h12 : (projectivePolarityGraph F).Adj (f 1) (f 2) := f.toHom.map_rel (by decide)
  have h23 : (projectivePolarityGraph F).Adj (f 2) (f 3) := f.toHom.map_rel (by decide)
  have h30 : (projectivePolarityGraph F).Adj (f 3) (f 0) := f.toHom.map_rel (by decide)
  rcases Configuration.ofField.eq_or_eq_of_orthogonal h01.2
      (ortho_symm h12.2) (ortho_symm h30.2) h23.2 with h02 | h13
  · exact absurd (f.injective h02) (by decide)
  · exact absurd (f.injective h13) (by decide)

private lemma commonNeighbors_subsingleton_of_free_cycleGraph_four {V : Type*}
    {G : SimpleGraph V} (hfree : (cycleGraph 4).Free G) {u v : V} (huv : u ≠ v) :
    (G.commonNeighbors u v).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  rw [mem_commonNeighbors] at hx hy
  let φ : Fin 4 → V
    | 0 => u
    | 1 => x
    | 2 => v
    | 3 => y
  have hinj : Function.Injective φ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [φ] at hab
    · rfl
    · exact absurd hab hx.1.ne
    · exact absurd hab huv
    · exact absurd hab hy.1.ne
    · exact absurd hab.symm hx.1.ne
    · rfl
    · exact absurd hab.symm hx.2.ne
    · exact absurd hab hxy
    · exact absurd hab.symm huv
    · exact absurd hab hx.2.ne
    · rfl
    · exact absurd hab hy.2.ne
    · exact absurd hab.symm hy.1.ne
    · exact absurd hab.symm hxy
    · exact absurd hab.symm hy.2.ne
    · rfl
  refine hfree ⟨⟨⟨φ, fun {a b} hab ↦ ?_⟩, hinj⟩⟩
  fin_cases a <;> fin_cases b <;>
    first | exact absurd hab (by decide) | exact hx.1 | exact hx.1.symm |
      exact hx.2 | exact hx.2.symm | exact hy.1 | exact hy.1.symm | exact hy.2 | exact hy.2.symm

/-- Over any field `F`, `SimpleGraph.projectivePolarityGraph F` has extended diameter at most
`2`. -/
theorem ediam_projectivePolarityGraph_le_two (F : Type*) [Field F] :
    (projectivePolarityGraph F).ediam ≤ 2 := by
  classical
  refine ediam_le_iff.mpr fun u w ↦ ?_
  by_cases huw : u = w
  · subst huw; simp
  · by_cases horth : u.orthogonal w
    · have hadj : (projectivePolarityGraph F).Adj u w := ⟨huw, horth⟩
      exact (edist_le hadj.toWalk).trans (by norm_num)
    · let c : ℙ F (Fin 3 → F) := Projectivization.cross u w
      have hcu : c.orthogonal u := Projectivization.cross_orthogonal_left huw
      have hcw : c.orthogonal w := Projectivization.cross_orthogonal_right huw
      have huc : u ≠ c := fun h ↦ by rw [← h] at hcw; exact horth hcw
      have hcw_ne : c ≠ w := fun h ↦ by rw [h] at hcu; exact horth (ortho_symm hcu)
      have hadj1 : (projectivePolarityGraph F).Adj u c := ⟨huc, ortho_symm hcu⟩
      have hadj2 : (projectivePolarityGraph F).Adj c w := ⟨hcw_ne, hcw⟩
      exact (edist_le (Walk.cons hadj1 (Walk.cons hadj2 Walk.nil))).trans (by norm_num)

/-- Over any field `F`, `SimpleGraph.projectivePolarityGraph F` is connected. -/
theorem connected_projectivePolarityGraph (F : Type*) [Field F] :
    (projectivePolarityGraph F).Connected := by
  have hne : Nonempty (ℙ F (Fin 3 → F)) := inferInstance
  exact connected_of_ediam_ne_top <| ne_top_of_le_ne_top (by simp)
    (ediam_projectivePolarityGraph_le_two F)

/-- Over a finite field `F`, every projective point `u : ℙ F (Fin 3 → F)` has exactly
`Fintype.card F + 1` orthogonal points in `ℙ F (Fin 3 → F)`. -/
theorem card_orthogonal_fin_three (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (u : ℙ F (Fin 3 → F)) :
    (Finset.univ.filter fun v : ℙ F (Fin 3 → F) ↦ u.orthogonal v).card = Fintype.card F + 1 := by
  let φ : (Fin 3 → F) →ₗ[F] F :=
    { toFun := fun w ↦ u.rep ⬝ᵥ w
      map_add' := dotProduct_add _
      map_smul' := fun c w ↦ by simp [dotProduct_smul] }
  obtain ⟨i, hi⟩ := Function.ne_iff.mp u.rep_ne_zero
  have hsurj : Function.Surjective φ := fun c ↦ by
    refine ⟨Pi.single i (c * (u.rep i)⁻¹), ?_⟩
    simp [φ, dotProduct_single, mul_left_comm, mul_inv_cancel₀ hi]
  have hker : Module.finrank F (LinearMap.ker φ) = 2 := by
    have hadd := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun] at hadd
    have h1 : Module.finrank F F = 1 := Module.finrank_self F
    omega
  have hset : ((Finset.univ.filter fun v : ℙ F (Fin 3 → F) ↦ u.orthogonal v :
      Finset (ℙ F (Fin 3 → F))) : Set (ℙ F (Fin 3 → F))) =
      ((LinearMap.ker φ).projectivization : Set (ℙ F (Fin 3 → F))) := by
    ext v
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      SetLike.mem_coe]
    rw [← v.mk_rep, Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker,
      ← u.mk_rep, Projectivization.orthogonal_mk u.rep_ne_zero v.rep_ne_zero]
    simp [φ]
  have hncard : ((Finset.univ.filter fun v : ℙ F (Fin 3 → F) ↦ u.orthogonal v :
      Finset (ℙ F (Fin 3 → F))) : Set (ℙ F (Fin 3 → F))).ncard = Fintype.card F + 1 := by
    rw [hset, FiniteFieldIncidence.ncard_projectivization_of_finrank_two hker,
      Nat.card_eq_fintype_card]
  rw [← Set.ncard_coe_finset]
  exact hncard

/-- Exact vertex degree formula for `SimpleGraph.projectivePolarityGraph`: `Fintype.card F` at
self-orthogonal points and `Fintype.card F + 1` otherwise. -/
theorem degree_projectivePolarityGraph_eq_ite (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (u : ℙ F (Fin 3 → F)) :
    (projectivePolarityGraph F).degree u =
      if u.orthogonal u then Fintype.card F else Fintype.card F + 1 := by
  let S : Finset (ℙ F (Fin 3 → F)) := Finset.univ.filter fun v ↦ u.orthogonal v
  have hnf : (projectivePolarityGraph F).neighborFinset u = S.erase u := by
    ext v
    simp [S, mem_neighborFinset, projectivePolarityGraph_adj, ne_comm]
  rw [← (projectivePolarityGraph F).card_neighborFinset_eq_degree, hnf]
  by_cases hu : u.orthogonal u
  · have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
    simp only [hu, ↓reduceIte]
    rw [Finset.card_erase_of_mem huS]
    dsimp only [S]
    rw [card_orthogonal_fin_three]
    omega
  · have huS : u ∉ S := fun h ↦ hu (Finset.mem_filter.mp h).2
    simp only [hu, ↓reduceIte]
    rw [Finset.erase_eq_of_notMem huS]
    dsimp only [S]
    rw [card_orthogonal_fin_three]

/-- Lower bound `Fintype.card F ≤ (projectivePolarityGraph F).degree u`. -/
theorem card_le_degree_projectivePolarityGraph (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (u : ℙ F (Fin 3 → F)) :
    Fintype.card F ≤ (projectivePolarityGraph F).degree u := by
  rw [degree_projectivePolarityGraph_eq_ite]
  split_ifs <;> omega

/-- Upper bound `(projectivePolarityGraph F).degree u ≤ Fintype.card F + 1`. -/
theorem degree_projectivePolarityGraph_le_card_add_one (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (u : ℙ F (Fin 3 → F)) :
    (projectivePolarityGraph F).degree u ≤ Fintype.card F + 1 := by
  rw [degree_projectivePolarityGraph_eq_ite]
  split_ifs <;> omega

/-- Handshaking lower bound on the edge count of `SimpleGraph.projectivePolarityGraph F`:
`q * (q ^ 2 + q + 1) / 2 ≤ |(projectivePolarityGraph F).edgeFinset|` for
`q = Fintype.card F`. -/
theorem card_edgeFinset_projectivePolarityGraph_ge (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] :
    Fintype.card F * (Fintype.card F ^ 2 + Fintype.card F + 1) / 2 ≤
      (projectivePolarityGraph F).edgeFinset.card := by
  have hsum := (projectivePolarityGraph F).sum_degrees_eq_twice_card_edges
  have hge : Fintype.card F * (Fintype.card F ^ 2 + Fintype.card F + 1) ≤
      ∑ u : ℙ F (Fin 3 → F), (projectivePolarityGraph F).degree u := by
    calc Fintype.card F * (Fintype.card F ^ 2 + Fintype.card F + 1)
        = ∑ _u : ℙ F (Fin 3 → F), Fintype.card F := by
            rw [Finset.sum_const, Finset.card_univ, card_projectivePolarityGraph,
              smul_eq_mul, mul_comm]
      _ ≤ ∑ u : ℙ F (Fin 3 → F), (projectivePolarityGraph F).degree u :=
          Finset.sum_le_sum fun u _ ↦ card_le_degree_projectivePolarityGraph F u
  omega

/-- Over any finite field `F`, there exists a self-orthogonal projective point
`z : ℙ F (Fin 3 → F)`. -/
theorem exists_self_orthogonal_fin_three (F : Type*) [Field F] [Finite F] :
    ∃ z : ℙ F (Fin 3 → F), z.orthogonal z := by
  obtain ⟨p, hchar⟩ := CharP.exists F
  have hp_pos : p ≠ 0 := by
    rcases CharP.char_is_prime_or_zero F p with hp | rfl
    · exact hp.ne_zero
    · exfalso
      have hinj : Function.Injective (Nat.cast : ℕ → F) := by
        intro a b hab
        by_contra hne
        wlog hlt : a < b generalizing a b
        · exact this hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
        have hsub : ((b - a : ℕ) : F) = 0 := by
          rw [Nat.cast_sub hlt.le, hab, sub_self]
        have hzero : b - a = 0 := by
          simpa using (CharP.cast_eq_zero_iff F 0 (b - a)).mp hsub
        omega
      exact not_finite_iff_infinite.mpr (Infinite.of_injective Nat.cast hinj) ‹Finite F›
  have : NeZero p := ⟨hp_pos⟩
  obtain ⟨a, b, hab⟩ := CharP.sq_add_sq F p (-1)
  let v : Fin 3 → F := ![(a : F), (b : F), 1]
  have hv : v ≠ 0 := fun h ↦ by
    have h2 := congrFun h 2
    simp [v] at h2
  refine ⟨Projectivization.mk F v hv, ?_⟩
  rw [Projectivization.orthogonal_mk hv hv]
  have hdot : v ⬝ᵥ v = (a : F) ^ 2 + (b : F) ^ 2 + 1 := by
    simp [v, sq, add_assoc]
  rw [hdot, hab]
  simp

/-- Over any field `F`, the projective point `[(1, 0, 0)]` is not self-orthogonal. -/
theorem exists_not_self_orthogonal_fin_three (F : Type*) [Field F] :
    ∃ u : ℙ F (Fin 3 → F), ¬ u.orthogonal u := by
  have hv : (![1, 0, 0] : Fin 3 → F) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp at h0
  refine ⟨Projectivization.mk F ![1, 0, 0] hv, ?_⟩
  rw [Projectivization.orthogonal_mk hv hv]
  simp

/-- No neighbor of a self-orthogonal point in `SimpleGraph.projectivePolarityGraph` is itself
self-orthogonal. -/
theorem not_adj_of_orthogonal_self {F : Type*} [Field F] {z u : ℙ F (Fin 3 → F)}
    (hz : z.orthogonal z) (hzu : (projectivePolarityGraph F).Adj z u) : ¬ u.orthogonal u := by
  intro hu
  rcases Configuration.ofField.eq_or_eq_of_orthogonal hz
      (Projectivization.orthogonal_comm.mp hzu.2) hzu.2 hu with h | h
  · exact hzu.ne h
  · exact hzu.ne h

/-- No two neighbors of a self-orthogonal point in `SimpleGraph.projectivePolarityGraph` are
adjacent to each other. -/
theorem not_adj_of_adj_of_orthogonal_self {F : Type*} [Field F] {z u v : ℙ F (Fin 3 → F)}
    (hz : z.orthogonal z) (hzu : (projectivePolarityGraph F).Adj z u)
    (hzv : (projectivePolarityGraph F).Adj z v) :
    ¬ (projectivePolarityGraph F).Adj u v := by
  intro huv
  rcases Configuration.ofField.eq_or_eq_of_orthogonal hz
      (Projectivization.orthogonal_comm.mp hzu.2) hzv.2 huv.2 with h | h
  · exact hzu.ne h
  · exact hzv.ne h

/-- Every finite projective polarity graph contains a vertex of degree `Fintype.card F`. -/
theorem exists_degree_projectivePolarityGraph_eq_card (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] :
    ∃ z : ℙ F (Fin 3 → F), (projectivePolarityGraph F).degree z = Fintype.card F := by
  obtain ⟨z, hz⟩ := exists_self_orthogonal_fin_three F
  refine ⟨z, ?_⟩
  simp [degree_projectivePolarityGraph_eq_ite, hz]

/-- Every finite projective polarity graph contains a vertex of degree `Fintype.card F + 1`. -/
theorem exists_degree_projectivePolarityGraph_eq_card_add_one (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] :
    ∃ v₀ : ℙ F (Fin 3 → F), (projectivePolarityGraph F).degree v₀ = Fintype.card F + 1 := by
  obtain ⟨v₀, hv₀⟩ := exists_not_self_orthogonal_fin_three F
  refine ⟨v₀, ?_⟩
  simp [degree_projectivePolarityGraph_eq_ite, hv₀]

end ProjectivePolarityGraph

/-! ### 2. The Deleted Polarity Graph $H_q'$ -/

section DeletedPolarityGraph

/-- The Erdős–Pach–Pollack–Tuza deleted polarity graph $H_q'$: obtained from
`projectivePolarityGraph F` by deleting vertex `z` and all edges joining a neighbor of `u` to a
neighbor of `v`. -/
@[expose] def deletedPolarityGraph (F : Type*) [Field F] (z u v : ℙ F (Fin 3 → F)) :
    SimpleGraph {x : ℙ F (Fin 3 → F) // x ≠ z} where
  Adj x y := (projectivePolarityGraph F).Adj x.val y.val ∧
    ¬ ((projectivePolarityGraph F).Adj u x.val ∧ (projectivePolarityGraph F).Adj v y.val) ∧
    ¬ ((projectivePolarityGraph F).Adj v x.val ∧ (projectivePolarityGraph F).Adj u y.val)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm,
    fun ⟨h1, h2⟩ ↦ h.2.2 ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ h.2.1 ⟨h2, h1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

/-- Definitional expansion of `SimpleGraph.deletedPolarityGraph`. -/
lemma deletedPolarityGraph_def (F : Type*) [Field F] (z u v : ℙ F (Fin 3 → F)) :
    deletedPolarityGraph F z u v =
      { Adj := fun x y ↦ (projectivePolarityGraph F).Adj x.val y.val ∧
          ¬ ((projectivePolarityGraph F).Adj u x.val ∧ (projectivePolarityGraph F).Adj v y.val) ∧
          ¬ ((projectivePolarityGraph F).Adj v x.val ∧ (projectivePolarityGraph F).Adj u y.val)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm,
          fun ⟨h1, h2⟩ ↦ h.2.2 ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ h.2.1 ⟨h2, h1⟩⟩⟩
        loopless := ⟨fun _ h ↦ h.1.ne rfl⟩ } :=
  rfl

/-- Adjacency characterization for `SimpleGraph.deletedPolarityGraph`. -/
@[simp, grind =]
theorem deletedPolarityGraph_adj {F : Type*} [Field F] {z u v : ℙ F (Fin 3 → F)}
    {x y : {x : ℙ F (Fin 3 → F) // x ≠ z}} :
    (deletedPolarityGraph F z u v).Adj x y ↔
      (projectivePolarityGraph F).Adj x.val y.val ∧
        ¬ ((projectivePolarityGraph F).Adj u x.val ∧ (projectivePolarityGraph F).Adj v y.val) ∧
        ¬ ((projectivePolarityGraph F).Adj v x.val ∧ (projectivePolarityGraph F).Adj u y.val) :=
  Iff.rfl

/-- Computable decidable adjacency for `SimpleGraph.deletedPolarityGraph`. -/
instance instDecidableRelDeletedPolarityGraphAdj {F : Type*} [Field F] [DecidableEq F]
    (z u v : ℙ F (Fin 3 → F)) :
    DecidableRel (deletedPolarityGraph F z u v).Adj :=
  fun x y ↦ decidable_of_iff
    ((projectivePolarityGraph F).Adj x.val y.val ∧
      ¬ ((projectivePolarityGraph F).Adj u x.val ∧ (projectivePolarityGraph F).Adj v y.val) ∧
      ¬ ((projectivePolarityGraph F).Adj v x.val ∧ (projectivePolarityGraph F).Adj u y.val))
    deletedPolarityGraph_adj.symm

/-- Canonical injective graph homomorphism (`SimpleGraph.Copy`) embedding `deletedPolarityGraph`
into `projectivePolarityGraph`. -/
@[expose] def deletedPolarityGraphCopy (F : Type*) [Field F] (z u v : ℙ F (Fin 3 → F)) :
    Copy (deletedPolarityGraph F z u v) (projectivePolarityGraph F) where
  toHom :=
    { toFun := Subtype.val
      map_rel' := fun h ↦ (deletedPolarityGraph_adj.mp h).1 }
  injective' := Subtype.val_injective

/-- Over a finite field `F`, `deletedPolarityGraph F z u v` has
`Fintype.card F ^ 2 + Fintype.card F` vertices. -/
theorem card_deletedPolarityGraph (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (z : ℙ F (Fin 3 → F)) :
    Fintype.card {x : ℙ F (Fin 3 → F) // x ≠ z} = Fintype.card F ^ 2 + Fintype.card F := by
  change Fintype.card {x : ℙ F (Fin 3 → F) // ¬ x = z} = _
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, card_projectivePolarityGraph]
  omega

/-- Over any field `F`, `SimpleGraph.deletedPolarityGraph` is $C_4$-free. -/
theorem free_cycleGraph_four_deletedPolarityGraph (F : Type*) [Field F]
    (z u v : ℙ F (Fin 3 → F)) :
    (cycleGraph 4).Free (deletedPolarityGraph F z u v) :=
  fun ⟨f⟩ ↦ free_cycleGraph_four_projectivePolarityGraph F
    ⟨(deletedPolarityGraphCopy F z u v).comp f⟩

private lemma excluded_neighbors_subsingleton {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {z u v : ℙ F (Fin 3 → F)} (hz : z.orthogonal z)
    (hzu : (projectivePolarityGraph F).Adj z u) (hzv : (projectivePolarityGraph F).Adj z v)
    (huv : u ≠ v) (x : {x : ℙ F (Fin 3 → F) // x ≠ z}) :
    ((projectivePolarityGraph F).neighborFinset x.val |>.filter fun w ↦
      w = z ∨ ((projectivePolarityGraph F).Adj u x.val ∧ (projectivePolarityGraph F).Adj v w) ∨
        ((projectivePolarityGraph F).Adj v x.val ∧ (projectivePolarityGraph F).Adj u w) :
      Set (ℙ F (Fin 3 → F))).Subsingleton := by
  have hfree := free_cycleGraph_four_projectivePolarityGraph F
  intro w₁ hw₁ w₂ hw₂
  simp only [Finset.mem_coe, Finset.mem_filter, mem_neighborFinset] at hw₁ hw₂
  have h_no_both : ¬ ((projectivePolarityGraph F).Adj u x.val ∧
      (projectivePolarityGraph F).Adj v x.val) := by
    rintro ⟨hux, hvx⟩
    have hsub := commonNeighbors_subsingleton_of_free_cycleGraph_four hfree huv
    exact x.property (hsub ⟨hux, hvx⟩ ⟨hzu.symm, hzv.symm⟩)
  by_cases hzx : (projectivePolarityGraph F).Adj z x.val
  · have hnux := not_adj_of_adj_of_orthogonal_self hz hzu hzx
    have hnvx := not_adj_of_adj_of_orthogonal_self hz hzv hzx
    rcases hw₁.2 with rfl | ⟨h, _⟩ | ⟨h, _⟩
    · rcases hw₂.2 with rfl | ⟨h, _⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h hnux
      · exact absurd h hnvx
    · exact absurd h hnux
    · exact absurd h hnvx
  · have hne_z₁ : w₁ ≠ z := fun h ↦ hzx (h ▸ hw₁.1.symm)
    have hne_z₂ : w₂ ≠ z := fun h ↦ hzx (h ▸ hw₂.1.symm)
    rcases hw₁.2 with rfl | ⟨hux, hvw₁⟩ | ⟨hvx, huw₁⟩
    · exact absurd rfl hne_z₁
    · have hnvx : ¬ (projectivePolarityGraph F).Adj v x.val := fun h ↦ h_no_both ⟨hux, h⟩
      rcases hw₂.2 with rfl | ⟨_, hvw₂⟩ | ⟨hvx', _⟩
      · exact absurd rfl hne_z₂
      · have hxv_ne : x.val ≠ v := fun h ↦
          not_adj_of_adj_of_orthogonal_self hz hzu hzv (h ▸ hux)
        exact commonNeighbors_subsingleton_of_free_cycleGraph_four hfree hxv_ne
          ⟨hw₁.1, hvw₁⟩ ⟨hw₂.1, hvw₂⟩
      · exact absurd hvx' hnvx
    · have hnux : ¬ (projectivePolarityGraph F).Adj u x.val := fun h ↦ h_no_both ⟨h, hvx⟩
      rcases hw₂.2 with rfl | ⟨hux', _⟩ | ⟨_, huw₂⟩
      · exact absurd rfl hne_z₂
      · exact absurd hux' hnux
      · have hxu_ne : x.val ≠ u := fun h ↦
          not_adj_of_adj_of_orthogonal_self hz hzv hzu (h ▸ hvx)
        exact commonNeighbors_subsingleton_of_free_cycleGraph_four hfree hxu_ne
          ⟨hw₁.1, huw₁⟩ ⟨hw₂.1, huw₂⟩

private lemma card_neighborFinset_deletedPolarityGraph_add_bad {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {z u v : ℙ F (Fin 3 → F)}
    (x : {x : ℙ F (Fin 3 → F) // x ≠ z}) :
    ((deletedPolarityGraph F z u v).neighborFinset x).card +
      ((projectivePolarityGraph F).neighborFinset x.val |>.filter fun w ↦
        w = z ∨ ((projectivePolarityGraph F).Adj u x.val ∧ (projectivePolarityGraph F).Adj v w) ∨
          ((projectivePolarityGraph F).Adj v x.val ∧ (projectivePolarityGraph F).Adj u w)).card =
      (projectivePolarityGraph F).degree x.val := by
  let S := (projectivePolarityGraph F).neighborFinset x.val
  let bad := S.filter fun w ↦
    w = z ∨ ((projectivePolarityGraph F).Adj u x.val ∧ (projectivePolarityGraph F).Adj v w) ∨
      ((projectivePolarityGraph F).Adj v x.val ∧ (projectivePolarityGraph F).Adj u w)
  have himg : ((deletedPolarityGraph F z u v).neighborFinset x).map
      ⟨Subtype.val, Subtype.val_injective⟩ = S \ bad := by
    ext w
    simp only [Finset.mem_map, mem_neighborFinset, deletedPolarityGraph_adj,
      Function.Embedding.coeFn_mk, Finset.mem_sdiff, Finset.mem_filter, S, bad]
    constructor
    · rintro ⟨⟨y, hy⟩, ⟨hy1, h21, h22⟩, rfl⟩
      refine ⟨hy1, fun ⟨_, hc⟩ ↦ ?_⟩
      rcases hc with h | h | h
      · exact hy h
      · exact h21 h
      · exact h22 h
    · rintro ⟨hwx, hnot⟩
      have hwz : w ≠ z := fun h ↦ hnot ⟨hwx, Or.inl h⟩
      refine ⟨⟨w, hwz⟩, ⟨hwx, ?_, ?_⟩, rfl⟩
      · intro h; exact hnot ⟨hwx, Or.inr (Or.inl h)⟩
      · intro h; exact hnot ⟨hwx, Or.inr (Or.inr h)⟩
  have hsub : bad ⊆ S := Finset.filter_subset _ _
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, himg,
    Finset.card_sdiff_add_card_eq_card hsub,
    (projectivePolarityGraph F).card_neighborFinset_eq_degree]

/-- Minimum degree bound for `SimpleGraph.deletedPolarityGraph`: every vertex has degree at least
`Fintype.card F - 1`. -/
theorem card_sub_one_le_degree_deletedPolarityGraph {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {z u v : ℙ F (Fin 3 → F)} (hz : z.orthogonal z)
    (hzu : (projectivePolarityGraph F).Adj z u) (hzv : (projectivePolarityGraph F).Adj z v)
    (huv : u ≠ v) (x : {x : ℙ F (Fin 3 → F) // x ≠ z}) :
    Fintype.card F - 1 ≤ (deletedPolarityGraph F z u v).degree x := by
  have hbad : ((projectivePolarityGraph F).neighborFinset x.val |>.filter fun w ↦
      w = z ∨ ((projectivePolarityGraph F).Adj u x.val ∧ (projectivePolarityGraph F).Adj v w) ∨
        ((projectivePolarityGraph F).Adj v x.val ∧ (projectivePolarityGraph F).Adj u w)).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb ↦
      excluded_neighbors_subsingleton hz hzu hzv huv x ha hb
  have hsum := card_neighborFinset_deletedPolarityGraph_add_bad (u := u) (v := v) x
  have hdeg := card_le_degree_projectivePolarityGraph F x.val
  rw [← (deletedPolarityGraph F z u v).card_neighborFinset_eq_degree]
  omega

/-- Every neighbor of `z` in `projectivePolarityGraph F` has degree exactly `Fintype.card F` in
`deletedPolarityGraph F z u v`. -/
theorem degree_deletedPolarityGraph_eq_card_of_adj {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {z u v : ℙ F (Fin 3 → F)} (hz : z.orthogonal z)
    (hzu : (projectivePolarityGraph F).Adj z u) (hzv : (projectivePolarityGraph F).Adj z v)
    {x : {x : ℙ F (Fin 3 → F) // x ≠ z}} (hzx : (projectivePolarityGraph F).Adj z x.val) :
    (deletedPolarityGraph F z u v).degree x = Fintype.card F := by
  have hnux := not_adj_of_adj_of_orthogonal_self hz hzu hzx
  have hnvx := not_adj_of_adj_of_orthogonal_self hz hzv hzx
  have hbad_eq : ((projectivePolarityGraph F).neighborFinset x.val |>.filter fun w ↦
      w = z ∨ ((projectivePolarityGraph F).Adj u x.val ∧ (projectivePolarityGraph F).Adj v w) ∨
        ((projectivePolarityGraph F).Adj v x.val ∧ (projectivePolarityGraph F).Adj u w)) = {z} := by
    ext w
    simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨_, rfl | ⟨h, _⟩ | ⟨h, _⟩⟩
      · rfl
      · exact absurd h hnux
      · exact absurd h hnvx
    · rintro rfl
      exact ⟨hzx.symm, Or.inl rfl⟩
  have hsum := card_neighborFinset_deletedPolarityGraph_add_bad (u := u) (v := v) x
  rw [hbad_eq, Finset.card_singleton] at hsum
  have hnx : ¬ x.val.orthogonal x.val := not_adj_of_orthogonal_self hz hzx
  have hdegx : (projectivePolarityGraph F).degree x.val = Fintype.card F + 1 := by
    simp [degree_projectivePolarityGraph_eq_ite, hnx]
  rw [← (deletedPolarityGraph F z u v).card_neighborFinset_eq_degree]
  omega

/-- In `SimpleGraph.deletedPolarityGraph F z u v`, the extended distance between `u` and `v` is at
least `4`. -/
theorem le_edist_deletedPolarityGraph_u_v {F : Type*} [Field F] {z u v : ℙ F (Fin 3 → F)}
    (hz : z.orthogonal z) (hzu : (projectivePolarityGraph F).Adj z u)
    (hzv : (projectivePolarityGraph F).Adj z v) (huv : u ≠ v) :
    4 ≤ (deletedPolarityGraph F z u v).edist ⟨u, hzu.ne.symm⟩ ⟨v, hzv.ne.symm⟩ := by
  refine le_iInf fun p ↦ Nat.cast_le.mpr ?_
  by_contra hlt
  push Not at hlt
  have hfree := free_cycleGraph_four_projectivePolarityGraph F
  rcases p with _ | ⟨h01, p1⟩
  · exact huv rfl
  · have h01' := deletedPolarityGraph_adj.mp h01
    rcases p1 with _ | ⟨h12, p2⟩
    · exact not_adj_of_adj_of_orthogonal_self hz hzu hzv h01'.1
    · have h12' := deletedPolarityGraph_adj.mp h12
      rcases p2 with _ | ⟨h23, p3⟩
      · rename_i w
        have hsub := commonNeighbors_subsingleton_of_free_cycleGraph_four hfree huv
        exact w.property (hsub ⟨h01'.1, h12'.1.symm⟩ ⟨hzu.symm, hzv.symm⟩)
      · have h23' := deletedPolarityGraph_adj.mp h23
        rcases p3 with _ | ⟨h34, p4⟩
        · exact h12'.2.1 ⟨h01'.1, h23'.1.symm⟩
        · simp only [Walk.length_cons] at hlt
          omega

/-- Over any finite field `F` of cardinality at least `3`, `SimpleGraph.deletedPolarityGraph` is
connected. -/
theorem connected_deletedPolarityGraph {F : Type*} [Field F] [Fintype F]
    (hF : 3 ≤ Fintype.card F) {z u v : ℙ F (Fin 3 → F)} (hz : z.orthogonal z)
    (hzu : (projectivePolarityGraph F).Adj z u) (hzv : (projectivePolarityGraph F).Adj z v)
    (huv : u ≠ v) :
    (deletedPolarityGraph F z u v).Connected := by
  classical
  let H := projectivePolarityGraph F
  let H' := deletedPolarityGraph F z u v
  let V' := {x : ℙ F (Fin 3 → F) // x ≠ z}
  let u' : V' := ⟨u, hzu.ne.symm⟩
  let v' : V' := ⟨v, hzv.ne.symm⟩
  have hfree := free_cycleGraph_four_projectivePolarityGraph F
  have hSz_card : (Finset.univ.filter fun s : V' ↦ H.Adj z s.val).card = Fintype.card F := by
    have himg : (Finset.univ.filter fun s : V' ↦ H.Adj z s.val).map
        ⟨Subtype.val, Subtype.val_injective⟩ = H.neighborFinset z := by
      ext w
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, mem_neighborFinset]
      exact ⟨fun ⟨s, hs, hsw⟩ ↦ hsw ▸ hs, fun hw ↦ ⟨⟨w, hw.ne.symm⟩, hw, rfl⟩⟩
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, himg,
      H.card_neighborFinset_eq_degree]
    simp [H, degree_projectivePolarityGraph_eq_ite, hz]
  have hy₀_ex : ∃ y₀ : V', H.Adj z y₀.val ∧ y₀ ≠ u' ∧ y₀ ≠ v' := by
    let Sz := Finset.univ.filter fun s : V' ↦ H.Adj z s.val
    have hu' : u' ∈ Sz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu⟩
    have hv' : v' ∈ Sz.erase u' :=
      Finset.mem_erase.mpr ⟨fun h ↦ huv (congrArg Subtype.val h).symm,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzv⟩⟩
    have hpos : 0 < ((Sz.erase u').erase v').card := by
      rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu', hSz_card]
      omega
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Sz] at hy₀
    exact ⟨y₀, hy₀.2.2, hy₀.2.1, hy₀.1⟩
  obtain ⟨y₀, hzy₀, hy₀u, hy₀v⟩ := hy₀_ex
  have hreach_sz : ∀ s : V', H.Adj z s.val → H'.Reachable y₀ s := by
    intro s hzs
    by_cases hsy : s = y₀
    · rw [hsy]
    · have hy₀_deg : (H'.neighborFinset y₀).card = Fintype.card F := by
        rw [H'.card_neighborFinset_eq_degree]
        exact degree_deletedPolarityGraph_eq_card_of_adj hz hzu hzv hzy₀
      let badU := (H'.neighborFinset y₀).filter fun w : V' ↦ H.Adj u w.val
      let badV := (H'.neighborFinset y₀).filter fun w : V' ↦ H.Adj v w.val
      have hbadU : badU.card ≤ 1 := Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ by
        simp only [Finset.mem_filter, mem_neighborFinset, badU] at hw₁ hw₂
        have hyu_ne : y₀.val ≠ u := fun h ↦ hy₀u (Subtype.ext h)
        have h1 := (deletedPolarityGraph_adj.mp hw₁.1).1
        have h2 := (deletedPolarityGraph_adj.mp hw₂.1).1
        exact Subtype.ext (commonNeighbors_subsingleton_of_free_cycleGraph_four hfree hyu_ne
          ⟨h1, hw₁.2⟩ ⟨h2, hw₂.2⟩)
      have hbadV : badV.card ≤ 1 := Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ by
        simp only [Finset.mem_filter, mem_neighborFinset, badV] at hw₁ hw₂
        have hyv_ne : y₀.val ≠ v := fun h ↦ hy₀v (Subtype.ext h)
        have h1 := (deletedPolarityGraph_adj.mp hw₁.1).1
        have h2 := (deletedPolarityGraph_adj.mp hw₂.1).1
        exact Subtype.ext (commonNeighbors_subsingleton_of_free_cycleGraph_four hfree hyv_ne
          ⟨h1, hw₁.2⟩ ⟨h2, hw₂.2⟩)
      have hgood : ((H'.neighborFinset y₀) \ (badU ∪ badV)).Nonempty := by
        refine Finset.card_pos.mp ?_
        have hle1 : (badU ∪ badV).card ≤ 2 := (Finset.card_union_le _ _).trans (by omega)
        have hle2 := Finset.card_le_card_sdiff_add_card (s := H'.neighborFinset y₀)
          (t := badU ∪ badV)
        omega
      obtain ⟨w, hw⟩ := hgood
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, mem_neighborFinset,
        not_or, not_and, badU, badV] at hw
      rcases hw with ⟨hy₀w, hnuw, hnvw⟩
      have hy₀w' := deletedPolarityGraph_adj.mp hy₀w
      have hnuw' : ¬ H.Adj u w.val := fun h ↦ hnuw hy₀w h
      have hnvw' : ¬ H.Adj v w.val := fun h ↦ hnvw hy₀w h
      have hws_ne : w.val ≠ s.val := fun h ↦
        not_adj_of_adj_of_orthogonal_self hz hzy₀ hzs (h ▸ hy₀w'.1)
      have hws_nadj : ¬ H.Adj w.val s.val := fun h ↦ by
        have hsub := commonNeighbors_subsingleton_of_free_cycleGraph_four hfree
          (fun heq ↦ hsy (Subtype.ext heq.symm))
        exact w.property (hsub ⟨hy₀w'.1, h.symm⟩ ⟨hzy₀.symm, hzs.symm⟩)
      have hws_north : ¬ w.val.orthogonal s.val := fun h ↦ hws_nadj ⟨hws_ne, h⟩
      let c : ℙ F (Fin 3 → F) := Projectivization.cross w.val s.val
      have hcw : c.orthogonal w.val := Projectivization.cross_orthogonal_left hws_ne
      have hcs : c.orthogonal s.val := Projectivization.cross_orthogonal_right hws_ne
      have hwc_ne : w.val ≠ c := fun h ↦ by rw [← h] at hcs; exact hws_north hcs
      have hcs_ne : c ≠ s.val := fun h ↦ by rw [h] at hcw; exact hws_north (ortho_symm hcw)
      have hcz : c ≠ z := by
        intro hcz_eq
        rw [hcz_eq] at hcw
        have hzw : H.Adj z w.val := ⟨w.property.symm, hcw⟩
        exact not_adj_of_adj_of_orthogonal_self hz hzy₀ hzw hy₀w'.1
      let c' : V' := ⟨c, hcz⟩
      have hadj_wc : H'.Adj w c' := by
        rw [deletedPolarityGraph_adj]
        refine ⟨⟨hwc_ne, ortho_symm hcw⟩, ?_, ?_⟩
        · rintro ⟨h, _⟩; exact hnuw' h
        · rintro ⟨h, _⟩; exact hnvw' h
      have hadj_cs : H'.Adj c' s := by
        rw [deletedPolarityGraph_adj]
        refine ⟨⟨hcs_ne, hcs⟩, ?_, ?_⟩
        · rintro ⟨_, h⟩; exact not_adj_of_adj_of_orthogonal_self hz hzv hzs h
        · rintro ⟨_, h⟩; exact not_adj_of_adj_of_orthogonal_self hz hzu hzs h
      exact hy₀w.reachable.trans (hadj_wc.reachable.trans hadj_cs.reachable)
  have hreach_all : ∀ a : V', H'.Reachable y₀ a := by
    intro a
    by_cases hza : H.Adj z a.val
    · exact hreach_sz a hza
    · have hza_north : ¬ a.val.orthogonal z := fun h ↦
        hza ⟨a.property.symm, ortho_symm h⟩
      let p : ℙ F (Fin 3 → F) := Projectivization.cross a.val z
      have hpa : p.orthogonal a.val := Projectivization.cross_orthogonal_left a.property
      have hpz : p.orthogonal z := Projectivization.cross_orthogonal_right a.property
      have hap_ne : a.val ≠ p := fun h ↦ by rw [← h] at hpz; exact hza_north hpz
      have hpz_ne : p ≠ z := fun h ↦ by rw [h] at hpa; exact hza_north (ortho_symm hpa)
      let p' : V' := ⟨p, hpz_ne⟩
      have hzp : H.Adj z p := ⟨hpz_ne.symm, ortho_symm hpz⟩
      have hadj_pa : H'.Adj p' a := by
        rw [deletedPolarityGraph_adj]
        refine ⟨⟨hap_ne.symm, hpa⟩, ?_, ?_⟩
        · rintro ⟨h, _⟩; exact not_adj_of_adj_of_orthogonal_self hz hzu hzp h
        · rintro ⟨h, _⟩; exact not_adj_of_adj_of_orthogonal_self hz hzv hzp h
      exact (hreach_sz p' hzp).trans hadj_pa.reachable
  rw [connected_iff_exists_forall_reachable]
  exact ⟨y₀, hreach_all⟩

/-- Over any finite field `F` of cardinality at least `3`, the distance between `u` and `v` in
`deletedPolarityGraph F z u v` is at least `4`. -/
theorem le_dist_deletedPolarityGraph_u_v {F : Type*} [Field F] [Fintype F]
    (hF : 3 ≤ Fintype.card F) {z u v : ℙ F (Fin 3 → F)} (hz : z.orthogonal z)
    (hzu : (projectivePolarityGraph F).Adj z u) (hzv : (projectivePolarityGraph F).Adj z v)
    (huv : u ≠ v) :
    4 ≤ (deletedPolarityGraph F z u v).dist ⟨u, hzu.ne.symm⟩ ⟨v, hzv.ne.symm⟩ := by
  have hconn := connected_deletedPolarityGraph hF hz hzu hzv huv
  have hcoe := (hconn ⟨u, hzu.ne.symm⟩ ⟨v, hzv.ne.symm⟩).coe_dist_eq_edist
  have hed := le_edist_deletedPolarityGraph_u_v hz hzu hzv huv
  rw [← hcoe] at hed
  exact Nat.cast_le.mp hed

end DeletedPolarityGraph

/-! ### 3. Prime-Power Realizations on `Fin n` -/

section PrimePowerRealizations

/-- For every prime power `q`, there exists a connected $C_4$-free simple graph on
`Fin (q ^ 2 + q + 1)` with a vertex of degree `q + 1` and all degrees in `[q, q + 1]`. -/
theorem exists_projectivePolarityGraph_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ (G : SimpleGraph (Fin (q ^ 2 + q + 1))) (_ : DecidableRel G.Adj),
      ∃ v₀ : Fin (q ^ 2 + q + 1),
        G.Connected ∧ (cycleGraph 4).Free G ∧ G.degree v₀ = q + 1 ∧
          ∀ x, q ≤ G.degree x ∧ G.degree x ≤ q + 1 := by
  classical
  rcases (isPrimePow_nat_iff q).mp hq with ⟨p, n, hp, hn, hq_eq⟩
  have : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p n
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = q := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p n hn.ne', hq_eq]
  have hcardV : Fintype.card (ℙ F (Fin 3 → F)) = q ^ 2 + q + 1 := by
    rw [card_projectivePolarityGraph, hcardF]
  let e : ℙ F (Fin 3 → F) ≃ Fin (q ^ 2 + q + 1) := Fintype.equivFinOfCardEq hcardV
  let G : SimpleGraph (Fin (q ^ 2 + q + 1)) := (projectivePolarityGraph F).map e.toEmbedding
  let iso : projectivePolarityGraph F ≃g G := Iso.map e (projectivePolarityGraph F)
  obtain ⟨v₀, hv₀⟩ := exists_degree_projectivePolarityGraph_eq_card_add_one F
  refine ⟨G, inferInstance, e v₀,
    (iso.connected_iff).mp (connected_projectivePolarityGraph F),
    (free_congr Iso.refl iso).mp (free_cycleGraph_four_projectivePolarityGraph F), ?_, fun x ↦ ?_⟩
  · have hdeg := iso.degree_eq v₀
    change G.degree (e v₀) = (projectivePolarityGraph F).degree v₀ at hdeg
    simpa [hv₀, hcardF] using hdeg
  · obtain ⟨y, rfl⟩ := e.surjective x
    have hdeg := iso.degree_eq y
    change G.degree (e y) = (projectivePolarityGraph F).degree y at hdeg
    rw [hdeg, ← hcardF]
    exact ⟨card_le_degree_projectivePolarityGraph F y,
      degree_projectivePolarityGraph_le_card_add_one F y⟩

/-- For every prime power `q ≥ 3`, there exists a connected $C_4$-free simple graph on
`Fin (q ^ 2 + q)` with minimum degree at least `q - 1` and distinct vertices `u ≠ v` of degree `q`
at distance at least `4`. -/
theorem exists_deletedPolarityGraph_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) (hq3 : 3 ≤ q) :
    ∃ (H : SimpleGraph (Fin (q ^ 2 + q))) (_ : DecidableRel H.Adj),
      ∃ u v : Fin (q ^ 2 + q),
        u ≠ v ∧ H.Connected ∧ (cycleGraph 4).Free H ∧
          (∀ x, q - 1 ≤ H.degree x) ∧ H.degree u = q ∧ H.degree v = q ∧ 4 ≤ H.dist u v := by
  classical
  rcases (isPrimePow_nat_iff q).mp hq with ⟨p, n, hp, hn, hq_eq⟩
  have : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p n
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = q := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p n hn.ne', hq_eq]
  obtain ⟨z, hz⟩ := exists_self_orthogonal_fin_three F
  have hdegz : ((projectivePolarityGraph F).neighborFinset z).card = q := by
    rw [(projectivePolarityGraph F).card_neighborFinset_eq_degree]
    simp [degree_projectivePolarityGraph_eq_ite, hz, hcardF]
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega :
    1 < ((projectivePolarityGraph F).neighborFinset z).card)
  rw [mem_neighborFinset] at hu hv
  let H₀ := deletedPolarityGraph F z u v
  let V₀ := {x : ℙ F (Fin 3 → F) // x ≠ z}
  have hcardV₀ : Fintype.card V₀ = q ^ 2 + q := by
    rw [card_deletedPolarityGraph, hcardF]
  let e : V₀ ≃ Fin (q ^ 2 + q) := Fintype.equivFinOfCardEq hcardV₀
  let H : SimpleGraph (Fin (q ^ 2 + q)) := H₀.map e.toEmbedding
  let iso : H₀ ≃g H := Iso.map e H₀
  let u' : V₀ := ⟨u, hu.ne.symm⟩
  let v' : V₀ := ⟨v, hv.ne.symm⟩
  have hconn₀ : H₀.Connected := connected_deletedPolarityGraph (by omega) hz hu hv huv
  have hconn : H.Connected := iso.connected_iff.mp hconn₀
  refine ⟨H, inferInstance, e u', e v',
    fun heq ↦ huv (congrArg Subtype.val (e.injective heq)), hconn,
    (free_congr Iso.refl iso).mp (free_cycleGraph_four_deletedPolarityGraph F z u v),
    fun x ↦ ?_, ?_, ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := e.surjective x
    have hdeg := iso.degree_eq y
    change H.degree (e y) = H₀.degree y at hdeg
    rw [hdeg, ← hcardF]
    exact card_sub_one_le_degree_deletedPolarityGraph hz hu hv huv y
  · have hdeg := iso.degree_eq u'
    change H.degree (e u') = H₀.degree u' at hdeg
    rw [hdeg, ← hcardF]
    exact degree_deletedPolarityGraph_eq_card_of_adj hz hu hv hu
  · have hdeg := iso.degree_eq v'
    change H.degree (e v') = H₀.degree v' at hdeg
    rw [hdeg, ← hcardF]
    exact degree_deletedPolarityGraph_eq_card_of_adj hz hu hv hv
  · have hcoe := (hconn (e u') (e v')).coe_dist_eq_edist
    have hed : (4 : ℕ∞) ≤ H.edist (e u') (e v') := by
      rw [show e u' = iso u' from rfl, show e v' = iso v' from rfl, iso.edist_eq]
      exact le_edist_deletedPolarityGraph_u_v hz hu hv huv
    rw [← hcoe] at hed
    exact Nat.cast_le.mp hed

end PrimePowerRealizations

/-! ### 4. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- Positive witness over `ZMod 2`: `projectivePolarityGraph (ZMod 2)` has `7` vertices, is
connected, $C_4$-free, has extended diameter at most `2`, and attains both degrees `2` and `3`. -/
example :
    Fintype.card (ℙ (ZMod 2) (Fin 3 → ZMod 2)) = 7 ∧
      (projectivePolarityGraph (ZMod 2)).Connected ∧
      (cycleGraph 4).Free (projectivePolarityGraph (ZMod 2)) ∧
      (projectivePolarityGraph (ZMod 2)).ediam ≤ 2 ∧
      (∃ z : ℙ (ZMod 2) (Fin 3 → ZMod 2), (projectivePolarityGraph (ZMod 2)).degree z = 2) ∧
      (∃ v₀ : ℙ (ZMod 2) (Fin 3 → ZMod 2), (projectivePolarityGraph (ZMod 2)).degree v₀ = 3) := by
  refine ⟨?_, connected_projectivePolarityGraph (ZMod 2),
    free_cycleGraph_four_projectivePolarityGraph (ZMod 2),
    ediam_projectivePolarityGraph_le_two (ZMod 2), ?_, ?_⟩
  · rw [card_projectivePolarityGraph, ZMod.card]; norm_num
  · simpa [ZMod.card] using exists_degree_projectivePolarityGraph_eq_card (ZMod 2)
  · simpa [ZMod.card] using exists_degree_projectivePolarityGraph_eq_card_add_one (ZMod 2)

/-- Sharpness witness for `3 ≤ Fintype.card F` in `SimpleGraph.connected_deletedPolarityGraph`:
over `ZMod 2`, taking `z = [(1, 1, 0)]`, `u = [(0, 0, 1)]`, and `v = [(1, 1, 1)]` satisfies all
orthogonality and adjacency hypotheses, yet `deletedPolarityGraph (ZMod 2) z u v` on `6` vertices
is disconnected. -/
theorem not_connected_deletedPolarityGraph_zmod_two :
    ∃ (z u v : ℙ (ZMod 2) (Fin 3 → ZMod 2)),
      z.orthogonal z ∧ (projectivePolarityGraph (ZMod 2)).Adj z u ∧
      (projectivePolarityGraph (ZMod 2)).Adj z v ∧ u ≠ v ∧
      Fintype.card {x : ℙ (ZMod 2) (Fin 3 → ZMod 2) // x ≠ z} = 6 ∧
      ¬ (deletedPolarityGraph (ZMod 2) z u v).Connected := by
  have hz_ne : (![1, 1, 0] : Fin 3 → ZMod 2) ≠ 0 := by decide
  have hu_ne : (![0, 0, 1] : Fin 3 → ZMod 2) ≠ 0 := by decide
  have hv_ne : (![1, 1, 1] : Fin 3 → ZMod 2) ≠ 0 := by decide
  let z := Projectivization.mk (ZMod 2) ![1, 1, 0] hz_ne
  let u := Projectivization.mk (ZMod 2) ![0, 0, 1] hu_ne
  let v := Projectivization.mk (ZMod 2) ![1, 1, 1] hv_ne
  have mk_ne : ∀ {a b : Fin 3 → ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0),
      crossProduct a b ≠ 0 →
      Projectivization.mk (ZMod 2) a ha ≠ Projectivization.mk (ZMod 2) b hb :=
    fun ha hb hcr h ↦ hcr ((Projectivization.mk_eq_mk_iff_crossProduct_eq_zero ha hb).mp h)
  have hz : z.orthogonal z := by rw [Projectivization.orthogonal_mk]; decide
  have hzu : (projectivePolarityGraph (ZMod 2)).Adj z u :=
    ⟨mk_ne hz_ne hu_ne (by decide), by rw [Projectivization.orthogonal_mk]; decide⟩
  have hzv : (projectivePolarityGraph (ZMod 2)).Adj z v :=
    ⟨mk_ne hz_ne hv_ne (by decide), by rw [Projectivization.orthogonal_mk]; decide⟩
  have huv : u ≠ v := mk_ne hu_ne hv_ne (by decide)
  have hcard : Fintype.card {x : ℙ (ZMod 2) (Fin 3 → ZMod 2) // x ≠ z} = 6 := by
    rw [card_deletedPolarityGraph, ZMod.card]; norm_num
  refine ⟨z, u, v, hz, hzu, hzv, huv, hcard, ?_⟩
  intro hconn
  let H' := deletedPolarityGraph (ZMod 2) z u v
  let u' : {x : ℙ (ZMod 2) (Fin 3 → ZMod 2) // x ≠ z} := ⟨u, hzu.ne.symm⟩
  let v' : {x : ℙ (ZMod 2) (Fin 3 → ZMod 2) // x ≠ z} := ⟨v, hzv.ne.symm⟩
  have ha₁_ne : (![1, 0, 0] : Fin 3 → ZMod 2) ≠ 0 := by decide
  have ha₂_ne : (![0, 1, 0] : Fin 3 → ZMod 2) ≠ 0 := by decide
  let a₁ : ℙ (ZMod 2) (Fin 3 → ZMod 2) := Projectivization.mk (ZMod 2) ![1, 0, 0] ha₁_ne
  let a₂ : ℙ (ZMod 2) (Fin 3 → ZMod 2) := Projectivization.mk (ZMod 2) ![0, 1, 0] ha₂_ne
  let S : Set {x : ℙ (ZMod 2) (Fin 3 → ZMod 2) // x ≠ z} :=
    {x | x.val = u ∨ x.val = a₁ ∨ x.val = a₂}
  have hu_S : u' ∈ S := Or.inl rfl
  have hv_nS : v' ∉ S := by
    rintro (h | h | h)
    · exact huv h.symm
    · exact mk_ne hv_ne ha₁_ne (by decide) h
    · exact mk_ne hv_ne ha₂_ne (by decide) h
  have hclosed : ∀ x ∈ S, ∀ y, H'.Adj x y → y ∈ S := by
    intro x hx y hxy
    have hxy' := deletedPolarityGraph_adj.mp hxy
    have hxy_H : (projectivePolarityGraph (ZMod 2)).Adj x.val y.val := hxy'.1
    induction y_val : y.val using Projectivization.ind with | h w hw =>
    have hw_cases : ∀ w : Fin 3 → ZMod 2, w ≠ 0 →
        w = ![1, 1, 0] ∨ w = ![0, 0, 1] ∨ w = ![1, 1, 1] ∨
        w = ![1, 0, 0] ∨ w = ![0, 1, 0] ∨ w = ![1, 0, 1] ∨ w = ![0, 1, 1] := by
      decide
    have hy_orth_from_x : ∀ {x₀ w₀ : Fin 3 → ZMod 2} {hx₀ : x₀ ≠ 0} {hw₀ : w₀ ≠ 0},
        x.val = Projectivization.mk (ZMod 2) x₀ hx₀ →
        y.val = Projectivization.mk (ZMod 2) w₀ hw₀ → x₀ ⬝ᵥ w₀ = 0 := by
      intro x₀ w₀ hx₀ hw₀ hx_eq hy_eq
      rw [hx_eq, hy_eq, projectivePolarityGraph_adj_mk] at hxy_H
      exact hxy_H.2
    have hkill_vw : ∀ {w₀ : Fin 3 → ZMod 2} {hw₀ : w₀ ≠ 0},
        y.val = Projectivization.mk (ZMod 2) w₀ hw₀ →
        crossProduct ![1, 1, 1] w₀ ≠ 0 → ![1, 1, 1] ⬝ᵥ w₀ = 0 →
        ![0, 0, 1] ⬝ᵥ w₀ ≠ 0 → False := by
      intro w₀ hw₀ hy_eq hcr hvw_dot hu_nz
      have hvw : (projectivePolarityGraph (ZMod 2)).Adj v y.val := by
        rw [hy_eq, projectivePolarityGraph_adj_mk]
        exact ⟨mk_ne hv_ne hw₀ hcr, hvw_dot⟩
      rcases hx with hx | hx | hx
      · exact absurd (hy_orth_from_x hx hy_eq) hu_nz
      · by_cases h1 : (![1, 0, 0] : Fin 3 → ZMod 2) ⬝ᵥ w₀ = 0
        · have hux : (projectivePolarityGraph (ZMod 2)).Adj u x.val := by
            rw [hx, projectivePolarityGraph_adj_mk]
            exact ⟨mk_ne hu_ne ha₁_ne (by decide), by decide⟩
          exact hxy'.2.1 ⟨hux, hvw⟩
        · exact absurd (hy_orth_from_x hx hy_eq) h1
      · by_cases h2 : (![0, 1, 0] : Fin 3 → ZMod 2) ⬝ᵥ w₀ = 0
        · have hux : (projectivePolarityGraph (ZMod 2)).Adj u x.val := by
            rw [hx, projectivePolarityGraph_adj_mk]
            exact ⟨mk_ne hu_ne ha₂_ne (by decide), by decide⟩
          exact hxy'.2.1 ⟨hux, hvw⟩
        · exact absurd (hy_orth_from_x hx hy_eq) h2
    rcases hw_cases w hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd y_val (by simpa using y.property)
    · exact Or.inl (y_val.trans rfl)
    · exfalso
      rcases hx with hx | hx | hx
      · exact absurd (hy_orth_from_x hx y_val) (by decide)
      · exact absurd (hy_orth_from_x hx y_val) (by decide)
      · exact absurd (hy_orth_from_x hx y_val) (by decide)
    · exact Or.inr (Or.inl (y_val.trans rfl))
    · exact Or.inr (Or.inr (y_val.trans rfl))
    · exfalso
      exact hkill_vw y_val (by decide) (by decide) (by decide)
    · exfalso
      exact hkill_vw y_val (by decide) (by decide) (by decide)
  obtain ⟨p⟩ := hconn u' v'
  have hp : ∀ {a b : {x : ℙ (ZMod 2) (Fin 3 → ZMod 2) // x ≠ z}},
      H'.Walk a b → a ∈ S → b ∈ S := by
    intro a b q
    induction q with
    | nil => exact id
    | cons hadj _ ih => exact fun ha ↦ ih (hclosed _ ha _ hadj)
  exact hv_nS (hp p hu_S)

/-- Non-prime prime-power witness over `GaloisField 2 2` (order `4`): `projectivePolarityGraph`
has `21` vertices and is connected and $C_4$-free, while `deletedPolarityGraph` has `20` vertices,
is connected and $C_4$-free, has minimum degree at least `3`, and has `4 ≤ dist u' v'`. -/
example :
    Nat.card (ℙ (GaloisField 2 2) (Fin 3 → GaloisField 2 2)) = 21 ∧
      (projectivePolarityGraph (GaloisField 2 2)).Connected ∧
      (cycleGraph 4).Free (projectivePolarityGraph (GaloisField 2 2)) ∧
      ∃ (z u v : ℙ (GaloisField 2 2) (Fin 3 → GaloisField 2 2))
        (hzu : (projectivePolarityGraph (GaloisField 2 2)).Adj z u)
        (hzv : (projectivePolarityGraph (GaloisField 2 2)).Adj z v),
        Nat.card {x : ℙ (GaloisField 2 2) (Fin 3 → GaloisField 2 2) // x ≠ z} = 20 ∧
        (deletedPolarityGraph (GaloisField 2 2) z u v).Connected ∧
        (cycleGraph 4).Free (deletedPolarityGraph (GaloisField 2 2) z u v) ∧
        (∃ (_ : DecidableRel (deletedPolarityGraph (GaloisField 2 2) z u v).Adj)
          (_ : Fintype {x : ℙ (GaloisField 2 2) (Fin 3 → GaloisField 2 2) // x ≠ z}),
          3 ≤ (deletedPolarityGraph (GaloisField 2 2) z u v).minDegree) ∧
        4 ≤ (deletedPolarityGraph (GaloisField 2 2) z u v).dist
          ⟨u, hzu.ne.symm⟩ ⟨v, hzv.ne.symm⟩ := by
  classical
  let F := GaloisField 2 2
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = 4 := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 2 (by decide)
  have hcard21 : Nat.card (ℙ F (Fin 3 → F)) = 21 := by
    rw [Nat.card_eq_fintype_card, card_projectivePolarityGraph, hcardF]
    norm_num
  obtain ⟨z, hz⟩ := exists_self_orthogonal_fin_three F
  have hdegz : ((projectivePolarityGraph F).neighborFinset z).card = 4 := by
    rw [(projectivePolarityGraph F).card_neighborFinset_eq_degree]
    simp [degree_projectivePolarityGraph_eq_ite, hz, hcardF]
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega :
    1 < ((projectivePolarityGraph F).neighborFinset z).card)
  rw [mem_neighborFinset] at hu hv
  have hcard20 : Nat.card {x : ℙ F (Fin 3 → F) // x ≠ z} = 20 := by
    rw [Nat.card_eq_fintype_card, card_deletedPolarityGraph, hcardF]
    norm_num
  have hF3 : 3 ≤ Fintype.card F := by rw [hcardF]; decide
  have : Nonempty {x : ℙ F (Fin 3 → F) // x ≠ z} := ⟨⟨u, hu.ne.symm⟩⟩
  have hmin : 3 ≤ (deletedPolarityGraph F z u v).minDegree := by
    refine le_minDegree_of_forall_le_degree _ 3 fun x ↦ ?_
    have hle := card_sub_one_le_degree_deletedPolarityGraph hz hu hv huv x
    rw [hcardF] at hle
    exact hle
  refine ⟨hcard21, connected_projectivePolarityGraph F,
    free_cycleGraph_four_projectivePolarityGraph F, z, u, v, hu, hv, hcard20,
    connected_deletedPolarityGraph hF3 hz hu hv huv,
    free_cycleGraph_four_deletedPolarityGraph F z u v,
    ⟨inferInstance, inferInstance, hmin⟩,
    le_dist_deletedPolarityGraph_u_v hF3 hz hu hv huv⟩

end Witnesses

end SimpleGraph
