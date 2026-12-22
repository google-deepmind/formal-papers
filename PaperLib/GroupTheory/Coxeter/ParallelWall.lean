module

public import PaperLib.GroupTheory.Coxeter.SmallRootFiniteness
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Metric

import PaperLib.Combinatorics.CoxeterPoset.WeakLattice
import PaperLib.GroupTheory.Coxeter.GeneralizedGeometric
import PaperLib.GroupTheory.Coxeter.MaxDihedralConjugacy

/-!
# Cayley Graphs, Walls, Minimal Walls, and the Parallel Wall Theorem

Let `cs : CoxeterSystem M W` be an arbitrary Coxeter system on a group `W` with simple generators
indexed by `B`. This module develops the wall geometry of the right Cayley graph
`cs.cayleyGraph = SimpleGraph.mulCayley (Set.range cs.simple)`:

1. **Cayley graph, walls, and half-spaces**: each reflection `r` (`cs.IsReflection r`) determines
   the wall `cs.wallEdges r` of edges `{u, u * cs.simple i}` fixed by left multiplication by `r`
   (`r = u * cs.simple i * u⁻¹`), separating `cs.cayleyGraph` into two connected half-spaces
   `cs.wallHalfSpace r 1` and `cs.wallHalfSpace r r`. The graph distance `cs.cayleyGraph.dist u v`
   equals `cs.length (u⁻¹ * v)` and equals the number of walls separating `u` and `v`.
2. **Wall separation and dominance**: `cs.WallSeparatesFromWall q g r` holds iff `q` separates `g`
   from both endpoints of every edge in `cs.wallEdges r`, coinciding at `g = 1` with strict
   dominance `cs.StrictDominates β α` (`q = s_β`, `r = s_α`).
3. **Minimal walls, extremal walls, and the Brink--Howlett Parallel Wall Theorem**: for every
   `g : W`, `cs.minimalWalls g` ($\mathcal{W}(g)$) translates by `g⁻¹` into `cs.extremalWalls`
   ($\mathcal{U} \simeq \mathrm{smallRoots}\; 0$). Under `[Finite B]`, `cs.extremalWalls` is
   finite, `(cs.minimalWalls g).ncard ≤ (cs.smallRoots 0).ncard`, and every wall at `X¹`-midpoint
   distance `cs.wallDist g r > cs.parallelWallRealBound` is separated from `g` by another wall.

## Main declarations

* `CoxeterSystem.cayleyGraph`, `CoxeterSystem.cayleyGraph_dist_eq_length`,
  `CoxeterSystem.wallEdges`, `CoxeterSystem.WallSeparatesVertices`,
  `CoxeterSystem.wallHalfSpace`, `CoxeterSystem.WallSeparatesFromWall`,
  `CoxeterSystem.wallSeparatesFromWall_one_iff_strictDominates`.
* `CoxeterSystem.minimalWalls`, `CoxeterSystem.extremalWalls`,
  `CoxeterSystem.wallVertexDist`, `CoxeterSystem.wallDist`,
  `CoxeterSystem.parallelWallBound`, `CoxeterSystem.parallelWallRealBound`,
  `CoxeterSystem.exists_wallSeparatesFromWall_of_wallDist_gt`.
* `CoxeterSystem.parallelWall_permThree_extremal_witness`.

## References

* Damian Osajda, Piotr Przytycki, *Coxeter groups are biautomatic*, arXiv:2206.07804 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CoxeterSystem

/-! ### 1. Cayley graph, walls, separation, and graph distance -/

section CayleyAndWalls

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma isReflection_ne_one {r : W} (hr : cs.IsReflection r) : r ≠ 1 := by
  rintro rfl
  have hpos := hr.odd_length.pos
  simp [cs.length_one] at hpos

/-- The right Cayley graph `X¹` of `cs`, joining `u` to `u * cs.simple i` for `i : B`. -/
def cayleyGraph : SimpleGraph W := SimpleGraph.mulCayley (Set.range cs.simple)

/-- Definitional unfolding of `CoxeterSystem.cayleyGraph`. -/
theorem cayleyGraph_def :
    cs.cayleyGraph = SimpleGraph.mulCayley (Set.range cs.simple) := (rfl)

/-- Adjacency in `cs.cayleyGraph`: `u` and `v` are adjacent iff `v = u * cs.simple i` for some
`i : B`. -/
@[simp, grind =]
theorem cayleyGraph_adj {u v : W} :
    cs.cayleyGraph.Adj u v ↔ ∃ i : B, v = u * cs.simple i := by
  rw [cayleyGraph_def, SimpleGraph.mulCayley_adj]
  constructor
  · rintro ⟨_, ⟨i, hi⟩ | ⟨i, hi⟩⟩
    · exact ⟨i, by rw [hi, mul_inv_cancel_left]⟩
    · refine ⟨i, ?_⟩
      have h1 : u = v * cs.simple i := by rw [hi, mul_inv_cancel_left]
      rw [h1, mul_assoc, cs.simple_mul_simple_self, mul_one]
  · rintro ⟨i, rfl⟩
    refine ⟨fun h ↦ cs.simple_ne_one i (mul_left_cancel (a := u) (by simpa using h.symm)),
      Or.inl ⟨i, by simp⟩⟩

/-- Left multiplication acts by graph automorphisms on `cs.cayleyGraph`. -/
theorem cayleyGraph_adj_mul_left (g u v : W) :
    cs.cayleyGraph.Adj (g * u) (g * v) ↔ cs.cayleyGraph.Adj u v := by
  simp [mul_assoc]

/-- Left multiplication map as a graph isomorphism on `cs.cayleyGraph`. -/
def cayleyGraphMulLeftIso (g : W) : cs.cayleyGraph ≃g cs.cayleyGraph where
  toEquiv := Equiv.mulLeft g
  map_rel_iff' := cs.cayleyGraph_adj_mul_left g _ _

@[simp]
theorem cayleyGraphMulLeftIso_apply (g u : W) :
    cs.cayleyGraphMulLeftIso g u = g * u := rfl

@[simp]
theorem cayleyGraphMulLeftIso_symm_apply (g u : W) :
    (cs.cayleyGraphMulLeftIso g).symm u = g⁻¹ * u := rfl

private lemma walk_of_wordProd {u : W} (ω : List B) :
    Nonempty {p : cs.cayleyGraph.Walk u (u * cs.wordProd ω) // p.length = ω.length} := by
  induction ω generalizing u with
  | nil =>
    exact ⟨⟨SimpleGraph.Walk.nil.copy rfl (by simp), by simp⟩⟩
  | cons i ω ih =>
    obtain ⟨⟨q, hq⟩⟩ := ih (u := u * cs.simple i)
    have hadj : cs.cayleyGraph.Adj u (u * cs.simple i) := cs.cayleyGraph_adj.mpr ⟨i, rfl⟩
    exact ⟨⟨(SimpleGraph.Walk.cons hadj q).copy rfl (by rw [cs.wordProd_cons, mul_assoc]),
      by simp [hq]⟩⟩

private lemma exists_wordProd_of_walk {u v : W} (p : cs.cayleyGraph.Walk u v) :
    ∃ ω : List B, ω.length = p.length ∧ u * cs.wordProd ω = v := by
  induction p with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons hadj _ ih =>
    obtain ⟨i, rfl⟩ := cs.cayleyGraph_adj.mp hadj
    obtain ⟨ω, hlen, hprod⟩ := ih
    exact ⟨i :: ω, by simp [hlen], by rw [cs.wordProd_cons, ← mul_assoc, hprod]⟩

/-- `cs.cayleyGraph` is connected. -/
theorem connected_cayleyGraph [Nonempty W] : cs.cayleyGraph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  obtain ⟨ω, _, hprod⟩ := cs.exists_isReduced (u⁻¹ * v)
  obtain ⟨⟨p, _⟩⟩ := cs.walk_of_wordProd (u := u) ω
  have huv : u * cs.wordProd ω = v := by rw [← hprod, mul_inv_cancel_left]
  exact ⟨huv ▸ p⟩

/-- Every pair of vertices is reachable in `cs.cayleyGraph`. -/
theorem reachable_cayleyGraph (u v : W) : cs.cayleyGraph.Reachable u v := by
  have : Nonempty W := ⟨u⟩
  exact cs.connected_cayleyGraph u v

/-- Graph distance in `cs.cayleyGraph` equals `cs.length (u⁻¹ * v)`. -/
theorem cayleyGraph_dist_eq_length (u v : W) :
    cs.cayleyGraph.dist u v = cs.length (u⁻¹ * v) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ω, hred, hprod⟩ := cs.exists_isReduced (u⁻¹ * v)
    obtain ⟨⟨p, hplen⟩⟩ := cs.walk_of_wordProd (u := u) ω
    have huv : u * cs.wordProd ω = v := by rw [← hprod, mul_inv_cancel_left]
    subst huv
    exact (SimpleGraph.dist_le p).trans_eq
      (hplen.trans (hred.eq.symm.trans (congrArg cs.length hprod.symm)))
  · obtain ⟨p, hp⟩ := (cs.reachable_cayleyGraph u v).exists_walk_length_eq_dist
    obtain ⟨ω, hlen, hprod⟩ := cs.exists_wordProd_of_walk p
    have hword : cs.wordProd ω = u⁻¹ * v := by rw [← hprod, inv_mul_cancel_left]
    rw [← hp, ← hlen, ← hword]
    exact cs.length_wordProd_le ω

/-- Graph distance from `1` in `cs.cayleyGraph` equals `cs.length`. -/
@[simp]
theorem cayleyGraph_dist_one (v : W) : cs.cayleyGraph.dist 1 v = cs.length v := by
  rw [cs.cayleyGraph_dist_eq_length, inv_one, one_mul]

/-- Left multiplication preserves graph distance in `cs.cayleyGraph`. -/
@[simp]
theorem cayleyGraph_dist_mul_left (g u v : W) :
    cs.cayleyGraph.dist (g * u) (g * v) = cs.cayleyGraph.dist u v := by
  rw [cs.cayleyGraph_dist_eq_length, cs.cayleyGraph_dist_eq_length, mul_inv_rev, mul_assoc,
    inv_mul_cancel_left]

/-- The wall `cs.wallEdges r` of a reflection `r` is the set of edges of `cs.cayleyGraph` fixed
by left multiplication by `r` (and empty when `¬ cs.IsReflection r`). -/
def wallEdges (r : W) : Set (Sym2 W) :=
  {e ∈ cs.cayleyGraph.edgeSet | cs.IsReflection r ∧ Sym2.map (r * ·) e = e}

/-- Definitional unfolding of `CoxeterSystem.wallEdges`. -/
theorem wallEdges_def (r : W) :
    cs.wallEdges r =
      {e ∈ cs.cayleyGraph.edgeSet | cs.IsReflection r ∧ Sym2.map (r * ·) e = e} := (rfl)

/-- Membership in `cs.wallEdges r` via edge swap `r * u = v` or explicit simple-conjugate
witness. -/
@[simp, grind =]
theorem mem_wallEdges {r : W} {e : Sym2 W} :
    e ∈ cs.wallEdges r ↔
      cs.IsReflection r ∧ e ∈ cs.cayleyGraph.edgeSet ∧ Sym2.map (r * ·) e = e := by
  rw [wallEdges_def]; simp only [Set.mem_ofPred_eq]; tauto

/-- Edge membership `s(u, v) ∈ cs.wallEdges r` holds iff `cs.IsReflection r`, `v = u * cs.simple i`
(for some `i`), and `r = u * cs.simple i * u⁻¹`. -/
theorem pair_mem_wallEdges_iff {r u v : W} :
    s(u, v) ∈ cs.wallEdges r ↔
      cs.IsReflection r ∧ ∃ i : B, v = u * cs.simple i ∧ r = u * cs.simple i * u⁻¹ := by
  rw [mem_wallEdges, SimpleGraph.mem_edgeSet, cs.cayleyGraph_adj]
  constructor
  · rintro ⟨(hr : cs.IsReflection r), ⟨i, rfl⟩, hfix⟩
    have hpair : (r * u = u ∧ r * (u * cs.simple i) = u * cs.simple i) ∨
        (r * u = u * cs.simple i ∧ r * (u * cs.simple i) = u) := by
      change s(r * u, r * (u * cs.simple i)) = s(u, u * cs.simple i) at hfix
      rwa [Sym2.eq_iff] at hfix
    rcases hpair with ⟨hu, _⟩ | ⟨huv, _⟩
    · exact absurd (mul_right_cancel (b := u) (by simpa using hu)) (cs.isReflection_ne_one hr)
    · exact ⟨hr, i, rfl, eq_mul_inv_of_mul_eq huv⟩
  · rintro ⟨hr, i, rfl, rfl⟩
    refine ⟨hr, ⟨i, rfl⟩, ?_⟩
    change s((u * cs.simple i * u⁻¹) * u, (u * cs.simple i * u⁻¹) * (u * cs.simple i)) =
      s(u, u * cs.simple i)
    rw [Sym2.eq_iff]
    right
    refine ⟨?_, ?_⟩ <;> simp [mul_assoc, cs.simple_mul_simple_self]

/-- Every reflection `r` has a nonempty wall `cs.wallEdges r`. -/
theorem nonempty_wallEdges {r : W} (hr : cs.IsReflection r) : (cs.wallEdges r).Nonempty := by
  obtain ⟨u, i, rfl⟩ := hr
  exact ⟨s(u, u * cs.simple i), cs.pair_mem_wallEdges_iff.mpr ⟨⟨u, i, rfl⟩, i, rfl, rfl⟩⟩

/-- Distinct reflections have disjoint walls: if two walls share an edge, their reflections are
equal. -/
theorem eq_of_mem_wallEdges {r₁ r₂ : W} {e : Sym2 W}
    (h₁ : e ∈ cs.wallEdges r₁) (h₂ : e ∈ cs.wallEdges r₂) : r₁ = r₂ := by
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨_, i, rfl, rfl⟩ := cs.pair_mem_wallEdges_iff.mp h₁
    obtain ⟨_, j, hj, rfl⟩ := cs.pair_mem_wallEdges_iff.mp h₂
    have hij : cs.simple i = cs.simple j := mul_left_cancel hj
    rw [hij]

/-- Injectivity of `cs.wallEdges` on reflections. -/
theorem wallEdges_injective {r₁ r₂ : W} (h₁ : cs.IsReflection r₁)
    (heq : cs.wallEdges r₁ = cs.wallEdges r₂) : r₁ = r₂ := by
  obtain ⟨e, he⟩ := cs.nonempty_wallEdges h₁
  exact cs.eq_of_mem_wallEdges he (heq ▸ he)

/-- Left multiplication by `g` transforms `cs.wallEdges r` to `cs.wallEdges (g * r * g⁻¹)`. -/
theorem image_wallEdges_mul_left (g r : W) :
    Sym2.map (g * ·) '' cs.wallEdges r = cs.wallEdges (g * r * g⁻¹) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    constructor
    · rintro ⟨e', he', heq⟩
      induction e' using Sym2.ind with
      | _ u' v' =>
        obtain ⟨hr, i, rfl, rfl⟩ := cs.pair_mem_wallEdges_iff.mp he'
        have hpair : (g * u' = u ∧ g * (u' * cs.simple i) = v) ∨
            (g * u' = v ∧ g * (u' * cs.simple i) = u) := by
          change s(g * u', g * (u' * cs.simple i)) = s(u, v) at heq
          rwa [Sym2.eq_iff] at heq
        rw [cs.pair_mem_wallEdges_iff]
        refine ⟨hr.conj g, i, ?_⟩
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨by simp [mul_assoc], by group⟩
        · refine ⟨by simp [mul_assoc, cs.simple_mul_simple_self], ?_⟩
          simp [mul_assoc]
    · intro he
      obtain ⟨hrg, i, rfl, hrg_eq⟩ := cs.pair_mem_wallEdges_iff.mp he
      have hr : cs.IsReflection r := by
        have h := hrg.conj g⁻¹
        simpa [mul_assoc] using h
      have hre : r = (g⁻¹ * u) * cs.simple i * (g⁻¹ * u)⁻¹ := by
        have h1 : g⁻¹ * (g * r * g⁻¹) * g = g⁻¹ * (u * cs.simple i * u⁻¹) * g :=
          congrArg (fun x ↦ g⁻¹ * x * g) hrg_eq
        simpa [mul_assoc] using h1
      refine ⟨s(g⁻¹ * u, (g⁻¹ * u) * cs.simple i),
        cs.pair_mem_wallEdges_iff.mpr ⟨hr, i, rfl, hre⟩, ?_⟩
      change s(g * (g⁻¹ * u), g * ((g⁻¹ * u) * cs.simple i)) = s(u, u * cs.simple i)
      simp [mul_assoc]

/-- `cs.WallSeparatesVertices r u v` holds when `r` is a reflection separating `u` and `v`, i.e.,
`r` belongs to the symmetric difference of `cs.leftInversions u` and `cs.leftInversions v`. -/
def WallSeparatesVertices (r u v : W) : Prop :=
  cs.IsReflection r ∧ (r ∈ cs.leftInversions u ↔ r ∉ cs.leftInversions v)

/-- Definitional unfolding of `CoxeterSystem.WallSeparatesVertices`. -/
theorem wallSeparatesVertices_def (r u v : W) :
    cs.WallSeparatesVertices r u v =
      (cs.IsReflection r ∧ (r ∈ cs.leftInversions u ↔ r ∉ cs.leftInversions v)) := (rfl)

/-- Membership characterization of `CoxeterSystem.WallSeparatesVertices`. -/
@[simp, grind =]
theorem wallSeparatesVertices_iff {r u v : W} :
    cs.WallSeparatesVertices r u v ↔
      cs.IsReflection r ∧ (r ∈ cs.leftInversions u ↔ r ∉ cs.leftInversions v) := Iff.rfl

/-- Symmetry of `CoxeterSystem.WallSeparatesVertices` in the two vertices. -/
theorem wallSeparatesVertices_comm {r u v : W} :
    cs.WallSeparatesVertices r u v ↔ cs.WallSeparatesVertices r v u := by
  simp only [wallSeparatesVertices_iff]
  tauto

/-- A reflection `r` separates `1` and `g` iff `r ∈ cs.leftInversions g`. -/
theorem wallSeparatesVertices_one_iff {r g : W} :
    cs.WallSeparatesVertices r 1 g ↔ r ∈ cs.leftInversions g := by
  simp only [wallSeparatesVertices_iff, cs.leftInversions_one, Set.mem_empty_iff_false,
    false_iff, not_not]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨cs.isReflection_of_mem_leftInversions h, h⟩⟩

/-- Every reflection separating `u` and `v` is a `u`-conjugate of a left inversion of `u⁻¹ * v`. -/
theorem wallSeparatesVertices_iff_mem_conj_leftInversions {r u v : W} :
    cs.WallSeparatesVertices r u v ↔
      r ∈ (fun t ↦ u * t * u⁻¹) '' cs.leftInversions (u⁻¹ * v) := by
  have hcocycle : cs.leftInversions v =
      symmDiff (cs.leftInversions u) ((fun t ↦ u * t * u⁻¹) '' cs.leftInversions (u⁻¹ * v)) := by
    simpa using cs.leftInversions_mul u (u⁻¹ * v)
  constructor
  · rintro ⟨_, hsep⟩
    have hmem_symm : r ∈ symmDiff (cs.leftInversions u) (cs.leftInversions v) := by
      rw [Set.mem_symmDiff]; tauto
    rw [hcocycle, symmDiff_symmDiff_cancel_left] at hmem_symm
    exact hmem_symm
  · rintro ⟨t, ht, rfl⟩
    have hconjR : cs.IsReflection (u * t * u⁻¹) := (cs.isReflection_of_mem_leftInversions ht).conj u
    have hmem_symm : u * t * u⁻¹ ∈ symmDiff (cs.leftInversions u) (cs.leftInversions v) := by
      rw [hcocycle, symmDiff_symmDiff_cancel_left]
      exact ⟨t, ht, rfl⟩
    rw [Set.mem_symmDiff] at hmem_symm
    exact ⟨hconjR, by tauto⟩

/-- Left-multiplication equivariance of `CoxeterSystem.WallSeparatesVertices`. -/
theorem wallSeparatesVertices_mul_left_iff (g r u v : W) :
    cs.WallSeparatesVertices (g * r * g⁻¹) (g * u) (g * v) ↔ cs.WallSeparatesVertices r u v := by
  rw [cs.wallSeparatesVertices_iff_mem_conj_leftInversions,
    cs.wallSeparatesVertices_iff_mem_conj_leftInversions]
  simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left, Set.mem_image]
  constructor
  · rintro ⟨t, ht, heq⟩
    refine ⟨t, ht, ?_⟩
    have h1 := congrArg (fun x ↦ g⁻¹ * x * g) heq
    simpa [mul_assoc] using h1
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by group⟩

/-- A reflection separates `u` and `v` iff its `u⁻¹`-conjugate separates `1` and `u⁻¹ * v`. -/
theorem wallSeparatesVertices_iff_inv_conj {r u v : W} :
    cs.WallSeparatesVertices r u v ↔ cs.WallSeparatesVertices (u⁻¹ * r * u) 1 (u⁻¹ * v) := by
  have h := cs.wallSeparatesVertices_mul_left_iff u (u⁻¹ * r * u) 1 (u⁻¹ * v)
  simpa [mul_assoc] using h

/-- The number of reflections separating `u` and `v` equals `cs.cayleyGraph.dist u v`. -/
theorem ncard_wallSeparatesVertices_eq_dist (u v : W) :
    {r : W | cs.WallSeparatesVertices r u v}.ncard = cs.cayleyGraph.dist u v := by
  have heq : {r : W | cs.WallSeparatesVertices r u v} =
      (fun t ↦ u * t * u⁻¹) '' cs.leftInversions (u⁻¹ * v) := by
    ext r; exact cs.wallSeparatesVertices_iff_mem_conj_leftInversions
  rw [heq, Set.ncard_image_of_injective _ (fun a b h ↦ by
    have h1 := congrArg (fun x ↦ u⁻¹ * x * u) h
    simpa [mul_assoc] using h1), cs.ncard_leftInversions, cs.cayleyGraph_dist_eq_length]

/-- Every edge in `cs.wallEdges r` has its two endpoints separated by `r`. -/
theorem wallSeparatesVertices_of_mem_wallEdges {r u v : W} (he : s(u, v) ∈ cs.wallEdges r) :
    cs.WallSeparatesVertices r u v := by
  obtain ⟨hr, i, rfl, rfl⟩ := cs.pair_mem_wallEdges_iff.mp he
  refine cs.wallSeparatesVertices_iff_mem_conj_leftInversions.mpr ⟨cs.simple i, ?_, rfl⟩
  rw [show u⁻¹ * (u * cs.simple i) = cs.simple i by group, cs.leftInversions_simple]
  rfl

/-- An adjacent pair `cs.cayleyGraph.Adj u v` is separated by `r` iff `s(u, v) ∈ cs.wallEdges r`. -/
theorem wallSeparatesVertices_of_adj_iff {r u v : W} (hadj : cs.cayleyGraph.Adj u v) :
    cs.WallSeparatesVertices r u v ↔ s(u, v) ∈ cs.wallEdges r := by
  obtain ⟨i, rfl⟩ := cs.cayleyGraph_adj.mp hadj
  rw [cs.wallSeparatesVertices_iff_mem_conj_leftInversions,
    show u⁻¹ * (u * cs.simple i) = cs.simple i by group, cs.leftInversions_simple,
    Set.image_singleton, Set.mem_singleton_iff, cs.pair_mem_wallEdges_iff]
  refine ⟨fun h ↦ ?_, fun ⟨_, j, hj, hreq⟩ ↦ ?_⟩
  · subst h
    exact ⟨⟨u, i, rfl⟩, i, rfl, rfl⟩
  · rw [show cs.simple j = cs.simple i from mul_left_cancel hj.symm] at hreq
    exact hreq

/-- The half-space of `cs.wallEdges r` containing `u`: all vertices not separated from `u` by `r`.
-/
def wallHalfSpace (r u : W) : Set W :=
  {w : W | cs.IsReflection r ∧ (r ∈ cs.leftInversions w ↔ r ∈ cs.leftInversions u)}

/-- Definitional unfolding of `CoxeterSystem.wallHalfSpace`. -/
theorem wallHalfSpace_def (r u : W) :
    cs.wallHalfSpace r u =
      {w : W | cs.IsReflection r ∧ (r ∈ cs.leftInversions w ↔ r ∈ cs.leftInversions u)} := (rfl)

/-- Membership in `cs.wallHalfSpace r u`. -/
@[simp, grind =]
theorem mem_wallHalfSpace {r u w : W} :
    w ∈ cs.wallHalfSpace r u ↔
      cs.IsReflection r ∧ (r ∈ cs.leftInversions w ↔ r ∈ cs.leftInversions u) := Iff.rfl

/-- A vertex `w` lies in `cs.wallHalfSpace r u` iff `r` does not separate `u` and `w` (assuming
`cs.IsReflection r`). -/
theorem mem_wallHalfSpace_iff_not_wallSeparatesVertices {r u w : W} (hr : cs.IsReflection r) :
    w ∈ cs.wallHalfSpace r u ↔ ¬ cs.WallSeparatesVertices r u w := by
  simp only [mem_wallHalfSpace, wallSeparatesVertices_iff, hr, true_and, not_iff]
  tauto

private lemma reachable_one_deleteEdges_wallEdges {r : W} :
    ∀ {x : W}, r ∉ cs.leftInversions x →
      (cs.cayleyGraph.deleteEdges (cs.wallEdges r)).Reachable 1 x := by
  intro x
  induction hn : cs.length x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro hx
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hpos
    · rw [cs.length_eq_zero_iff.mp hn]
    · have hx1 : x ≠ 1 := fun h ↦ by rw [h, cs.length_one] at hn; omega
      obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hx1
      set y := x * cs.simple i
      have hleny : cs.length y + 1 = cs.length x := cs.isRightDescent_iff.mp hi
      have hrw : cs.RightWeakLE y x := by
        rw [cs.rightWeakLE_iff, show y⁻¹ * x = cs.simple i by simp [y, mul_assoc],
          cs.length_simple]
        exact hleny
      have hy_not : r ∉ cs.leftInversions y := fun hy ↦
        hx ((cs.rightWeakLE_iff_leftInversions_subset.mp hrw) hy)
      have hreach : (cs.cayleyGraph.deleteEdges (cs.wallEdges r)).Reachable 1 y :=
        ih (cs.length y) (by omega) rfl hy_not
      have hadj : cs.cayleyGraph.Adj y x := cs.cayleyGraph_adj.mpr
        ⟨i, by simp [y, mul_assoc, cs.simple_mul_simple_self]⟩
      have hnot_sep : ¬ cs.WallSeparatesVertices r y x := by
        simp [hy_not, hx]
      have hadj_del : (cs.cayleyGraph.deleteEdges (cs.wallEdges r)).Adj y x := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hadj, (cs.wallSeparatesVertices_of_adj_iff hadj).not.mp hnot_sep⟩
      exact hreach.trans hadj_del.reachable

/-- In `cs.cayleyGraph.deleteEdges (cs.wallEdges r)`, two vertices `u, v` are reachable iff
`r` does not separate `u` and `v`. -/
theorem reachable_deleteEdges_wallEdges_iff {r : W} (hr : cs.IsReflection r) {u v : W} :
    (cs.cayleyGraph.deleteEdges (cs.wallEdges r)).Reachable u v ↔
      ¬ cs.WallSeparatesVertices r u v := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => simp
    | cons hadj _ ih =>
      rw [SimpleGraph.deleteEdges_adj] at hadj
      have hnot := (cs.wallSeparatesVertices_of_adj_iff hadj.1).not.mpr hadj.2
      simp only [wallSeparatesVertices_iff, hr, true_and, not_iff] at hnot ih ⊢
      exact hnot.trans ih
  · intro hnot
    have hsame : r ∈ cs.leftInversions u ↔ r ∈ cs.leftInversions v := by
      simp only [wallSeparatesVertices_iff, hr, true_and, not_iff] at hnot
      exact not_iff_not.mp hnot
    by_cases hu : r ∈ cs.leftInversions u
    · have hv : r ∈ cs.leftInversions v := hsame.mp hu
      have hru : r ∉ cs.leftInversions (r * u) := by
        rw [cs.mem_leftInversions]
        rintro ⟨_, hlt⟩
        rw [← mul_assoc, hr.mul_self, one_mul] at hlt
        exact absurd hlt (not_lt_of_gt (cs.mem_leftInversions.mp hu).2)
      have hrv : r ∉ cs.leftInversions (r * v) := by
        rw [cs.mem_leftInversions]
        rintro ⟨_, hlt⟩
        rw [← mul_assoc, hr.mul_self, one_mul] at hlt
        exact absurd hlt (not_lt_of_gt (cs.mem_leftInversions.mp hv).2)
      have hreach_u := cs.reachable_one_deleteEdges_wallEdges hru
      have hreach_v := cs.reachable_one_deleteEdges_wallEdges hrv
      have h1 : (cs.cayleyGraph.deleteEdges (cs.wallEdges r)).Reachable (r * u) (r * v) :=
        hreach_u.symm.trans hreach_v
      let mapMulR : (cs.cayleyGraph.deleteEdges (cs.wallEdges r)) →g
          (cs.cayleyGraph.deleteEdges (cs.wallEdges r)) :=
        { toFun := fun x ↦ r * x
          map_rel' := by
            intro a b hab
            rw [SimpleGraph.deleteEdges_adj] at hab ⊢
            refine ⟨(cs.cayleyGraph_adj_mul_left r a b).mpr hab.1, fun hmem ↦ hab.2 ?_⟩
            have himg : Sym2.map (r * ·) s(r * a, r * b) ∈
                Sym2.map (r * ·) '' cs.wallEdges r := Set.mem_image_of_mem _ hmem
            rw [cs.image_wallEdges_mul_left, hr.inv,
              show r * r * r = r by rw [hr.mul_self, one_mul]] at himg
            change s(r * (r * a), r * (r * b)) ∈ cs.wallEdges r at himg
            simpa [← mul_assoc, hr.mul_self] using himg }
      have h2 := h1.map mapMulR
      simpa [mapMulR, ← mul_assoc, hr.mul_self] using h2
    · have hv : r ∉ cs.leftInversions v := fun h ↦ hu (hsame.mpr h)
      exact (cs.reachable_one_deleteEdges_wallEdges hu).symm.trans
        (cs.reachable_one_deleteEdges_wallEdges hv)

/-- Geodesic half-space convexity: if `p` lies on a geodesic in `cs.cayleyGraph` between `u` and
`v`, then every reflection separating `p` from `u` also separates `u` and `v`. -/
theorem wallSeparatesVertices_of_dist_add_dist_eq {u p v r : W}
    (hgeod : cs.cayleyGraph.dist u p + cs.cayleyGraph.dist p v = cs.cayleyGraph.dist u v)
    (hsep : cs.WallSeparatesVertices r u p) : cs.WallSeparatesVertices r u v := by
  rw [cs.cayleyGraph_dist_eq_length, cs.cayleyGraph_dist_eq_length,
    cs.cayleyGraph_dist_eq_length] at hgeod
  have hrw : cs.RightWeakLE (u⁻¹ * p) (u⁻¹ * v) := by
    rw [cs.rightWeakLE_iff, show (u⁻¹ * p)⁻¹ * (u⁻¹ * v) = p⁻¹ * v by group]
    exact hgeod
  rw [cs.wallSeparatesVertices_iff_mem_conj_leftInversions] at hsep ⊢
  obtain ⟨t, ht, rfl⟩ := hsep
  exact ⟨t, (cs.rightWeakLE_iff_leftInversions_subset.mp hrw) ht, rfl⟩

/-- Half-space convexity along geodesics: if `u` and `v` lie in the same half-space of `r`, then so
does any `p` on a geodesic between `u` and `v`. -/
theorem mem_wallHalfSpace_of_dist_add_dist_eq {u p v r x : W}
    (hgeod : cs.cayleyGraph.dist u p + cs.cayleyGraph.dist p v = cs.cayleyGraph.dist u v)
    (hu : u ∈ cs.wallHalfSpace r x) (hv : v ∈ cs.wallHalfSpace r x) :
    p ∈ cs.wallHalfSpace r x := by
  have hr : cs.IsReflection r := hu.1
  rw [cs.mem_wallHalfSpace_iff_not_wallSeparatesVertices hr]
  intro hsep
  have h1 : cs.WallSeparatesVertices r u p := by
    simp only [wallSeparatesVertices_iff, hr, true_and] at hsep ⊢
    simp only [mem_wallHalfSpace] at hu
    tauto
  have huv := cs.wallSeparatesVertices_of_dist_add_dist_eq hgeod h1
  simp only [wallSeparatesVertices_iff, hr, true_and] at huv
  simp only [mem_wallHalfSpace] at hu hv
  tauto

/-- Equivalence between `cs.RightWeakLE p g`, lying on a geodesic from `1` to `g` in
`cs.cayleyGraph`, and having no wall separate `p` from both `1` and `g`. -/
theorem rightWeakLE_iff_no_wall_separates_both {p g : W} :
    cs.RightWeakLE p g ↔
      ¬ ∃ r : W, cs.WallSeparatesVertices r p 1 ∧ cs.WallSeparatesVertices r p g := by
  rw [cs.rightWeakLE_iff_leftInversions_subset]
  simp only [not_exists, not_and]
  constructor
  · intro hsub r hp1 hpg
    have hr : r ∈ cs.leftInversions p := by
      have h2 := hp1.2
      simp only [cs.leftInversions_one, Set.mem_empty_iff_false, not_false_eq_true,
        iff_true] at h2
      exact h2
    have hrg : r ∈ cs.leftInversions g := hsub hr
    have h2 := hpg.2
    tauto
  · intro h r hr
    by_contra hng
    have hp1 : cs.WallSeparatesVertices r p 1 := by
      rw [wallSeparatesVertices_comm]
      exact cs.wallSeparatesVertices_one_iff.mpr hr
    have hpg : cs.WallSeparatesVertices r p g :=
      ⟨cs.isReflection_of_mem_leftInversions hr, iff_of_true hr hng⟩
    exact h r hp1 hpg

/-- Geodesic characterization of `cs.RightWeakLE p g` in `cs.cayleyGraph`. -/
theorem rightWeakLE_iff_dist_add_dist_eq {p g : W} :
    cs.RightWeakLE p g ↔
      cs.cayleyGraph.dist 1 p + cs.cayleyGraph.dist p g = cs.cayleyGraph.dist 1 g := by
  rw [cs.rightWeakLE_iff, cs.cayleyGraph_dist_one, cs.cayleyGraph_dist_eq_length,
    cs.cayleyGraph_dist_one]

end CayleyAndWalls

/-! ### 2. Wall separation from walls and dominance -/

section WallSeparation

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- `cs.WallSeparatesFromWall q g r` asserts that `q` and `r` are reflections and the wall
`cs.wallEdges q` separates the vertex `g` from both endpoints of every edge in `cs.wallEdges r`. -/
def WallSeparatesFromWall (q g r : W) : Prop :=
  cs.IsReflection q ∧ cs.IsReflection r ∧
    ∀ e ∈ cs.wallEdges r, ∀ u ∈ e, cs.WallSeparatesVertices q g u

/-- Definitional unfolding of `CoxeterSystem.WallSeparatesFromWall`. -/
theorem wallSeparatesFromWall_def (q g r : W) :
    cs.WallSeparatesFromWall q g r =
      (cs.IsReflection q ∧ cs.IsReflection r ∧
        ∀ e ∈ cs.wallEdges r, ∀ u ∈ e, cs.WallSeparatesVertices q g u) := (rfl)

/-- Logical characterization of `CoxeterSystem.WallSeparatesFromWall`. -/
@[simp, grind =]
theorem wallSeparatesFromWall_iff {q g r : W} :
    cs.WallSeparatesFromWall q g r ↔
      cs.IsReflection q ∧ cs.IsReflection r ∧
        ∀ e ∈ cs.wallEdges r, ∀ u ∈ e, cs.WallSeparatesVertices q g u := Iff.rfl

/-- No wall separates `g` from itself (`q = r`). -/
theorem wallSeparatesFromWall_ne {q g r : W} (h : cs.WallSeparatesFromWall q g r) : q ≠ r := by
  rintro rfl
  obtain ⟨e, he⟩ := cs.nonempty_wallEdges h.1
  induction e using Sym2.ind with
  | _ u v =>
    have hsep_uv := cs.wallSeparatesVertices_of_mem_wallEdges he
    have hsep_gu := h.2.2 s(u, v) he u (Sym2.mem_mk_left u v)
    have hsep_gv := h.2.2 s(u, v) he v (Sym2.mem_mk_right u v)
    simp only [wallSeparatesVertices_iff, h.1, true_and] at hsep_uv hsep_gu hsep_gv
    tauto

/-- Left-multiplication equivariance of `CoxeterSystem.WallSeparatesFromWall`. -/
theorem wallSeparatesFromWall_mul_left_iff (h q g r : W) :
    cs.WallSeparatesFromWall (h * q * h⁻¹) (h * g) (h * r * h⁻¹) ↔
      cs.WallSeparatesFromWall q g r := by
  simp only [wallSeparatesFromWall_iff]
  have hqr : (cs.IsReflection (h * q * h⁻¹) ∧ cs.IsReflection (h * r * h⁻¹)) ↔
      (cs.IsReflection q ∧ cs.IsReflection r) :=
    and_congr
      ⟨fun hc ↦ by simpa [mul_assoc] using hc.conj h⁻¹, fun hc ↦ hc.conj h⟩
      ⟨fun hc ↦ by simpa [mul_assoc] using hc.conj h⁻¹, fun hc ↦ hc.conj h⟩
  constructor
  · rintro ⟨hq', hr', hall⟩
    have hqr0 := hqr.mp ⟨hq', hr'⟩
    refine ⟨hqr0.1, hqr0.2, fun e he u hu ↦ ?_⟩
    have he' : Sym2.map (h * ·) e ∈ cs.wallEdges (h * r * h⁻¹) := by
      rw [← cs.image_wallEdges_mul_left]
      exact Set.mem_image_of_mem _ he
    have hu' : h * u ∈ Sym2.map (h * ·) e := Sym2.mem_map.mpr ⟨u, hu, rfl⟩
    exact (cs.wallSeparatesVertices_mul_left_iff h q g u).mp (hall _ he' _ hu')
  · rintro ⟨hq, hr, hall⟩
    have hqr' := hqr.mpr ⟨hq, hr⟩
    refine ⟨hqr'.1, hqr'.2, fun e he u hu ↦ ?_⟩
    rw [← cs.image_wallEdges_mul_left] at he
    obtain ⟨e', he', rfl⟩ := he
    obtain ⟨u', hu', rfl⟩ := Sym2.mem_map.mp hu
    exact (cs.wallSeparatesVertices_mul_left_iff h q g u').mpr (hall e' he' u' hu')

/-- Translation to `1`: `cs.WallSeparatesFromWall q g r` iff
`cs.WallSeparatesFromWall (g⁻¹ * q * g) 1 (g⁻¹ * r * g)`. -/
theorem wallSeparatesFromWall_iff_inv_conj {q g r : W} :
    cs.WallSeparatesFromWall q g r ↔
      cs.WallSeparatesFromWall (g⁻¹ * q * g) 1 (g⁻¹ * r * g) := by
  have h := cs.wallSeparatesFromWall_mul_left_iff g (g⁻¹ * q * g) 1 (g⁻¹ * r * g)
  simpa [mul_assoc] using h

private lemma exists_edge_of_mem_leftInversions {r w : W} (hrw : r ∈ cs.leftInversions w) :
    ∃ e ∈ cs.wallEdges r, ∀ u ∈ e, cs.RightWeakLE u w := by
  induction hn : cs.length w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    have hw1 : w ≠ 1 := fun h ↦ by simp [h] at hrw
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw1
    set y := w * cs.simple i
    have hleny : cs.length y + 1 = cs.length w := cs.isRightDescent_iff.mp hi
    have hrw_y : cs.RightWeakLE y w := by
      rw [cs.rightWeakLE_iff, show y⁻¹ * w = cs.simple i by simp [y, mul_assoc], cs.length_simple]
      exact hleny
    by_cases hry : r ∈ cs.leftInversions y
    · obtain ⟨e, he, hsub⟩ := ih (cs.length y) (by omega) hry rfl
      exact ⟨e, he, fun u hu ↦ (hsub u hu).trans hrw_y⟩
    · have hadj : cs.cayleyGraph.Adj y w :=
        cs.cayleyGraph_adj.mpr ⟨i, by simp [y, mul_assoc, cs.simple_mul_simple_self]⟩
      have hsep : cs.WallSeparatesVertices r y w :=
        ⟨cs.isReflection_of_mem_leftInversions hrw, by simp [hry, hrw]⟩
      have he : s(y, w) ∈ cs.wallEdges r :=
        (cs.wallSeparatesVertices_of_adj_iff hadj).mp hsep
      refine ⟨s(y, w), he, fun u hu ↦ ?_⟩
      rcases Sym2.mem_iff.mp hu with hu_eq | hu_eq <;> rw [hu_eq]
      exact hrw_y

/-- Exact bridge between wall separation from `1` and Brink--Howlett strict dominance: for
`α, β : cs.posGeometricRoots`, `cs.WallSeparatesFromWall s_β 1 s_α ↔ cs.StrictDominates β.1 α.1`. -/
theorem wallSeparatesFromWall_one_iff_strictDominates (α β : cs.posGeometricRoots) :
    cs.WallSeparatesFromWall (cs.reflectionOfPosRoot β).val 1 (cs.reflectionOfPosRoot α).val ↔
      cs.StrictDominates β.val α.val := by
  set r := (cs.reflectionOfPosRoot α).val
  set q := (cs.reflectionOfPosRoot β).val
  have hr : cs.IsReflection r := (cs.reflectionOfPosRoot α).property
  have hq : cs.IsReflection q := (cs.reflectionOfPosRoot β).property
  constructor
  · intro hsep
    have hne_qr : q ≠ r := cs.wallSeparatesFromWall_ne hsep
    have hne : β.val ≠ α.val := fun h ↦ hne_qr (congrArg Subtype.val
      (congrArg cs.reflectionOfPosRoot (Subtype.ext h)))
    refine ⟨(cs.dominates_iff_forall_mem_rootInversions β.property α.property).mpr fun w hwα ↦ ?_,
        hne⟩
    have hrw : r ∈ cs.leftInversions w :=
      (cs.mem_leftInversions_reflectionOfPosRoot_iff w α).mpr hwα
    obtain ⟨e, he, hle⟩ := cs.exists_edge_of_mem_leftInversions hrw
    induction e using Sym2.ind with
    | _ u v =>
      have hqu := cs.wallSeparatesVertices_one_iff.mp
        (hsep.2.2 s(u, v) he u (Sym2.mem_mk_left u v))
      have hqw : q ∈ cs.leftInversions w :=
        (cs.rightWeakLE_iff_leftInversions_subset.mp (hle u (Sym2.mem_mk_left u v))) hqu
      exact (cs.mem_leftInversions_reflectionOfPosRoot_iff w β).mp hqw
  · rintro ⟨hdom, hne⟩
    have hne_qr : q ≠ r := fun h ↦
      hne (congrArg Subtype.val (cs.reflectionOfPosRoot.injective (Subtype.ext h)))
    refine ⟨hq, hr, fun e he u hu ↦ ?_⟩
    rw [cs.wallSeparatesVertices_one_iff]
    induction e using Sym2.ind with
    | _ a b =>
      have hsep_ab := cs.wallSeparatesVertices_of_mem_wallEdges he
      have hnot_sep_ab : ¬ cs.WallSeparatesVertices q a b := fun hq_sep ↦ by
        obtain ⟨_, i, rfl, hreq⟩ := cs.pair_mem_wallEdges_iff.mp he
        have hadj : cs.cayleyGraph.Adj a (a * cs.simple i) := cs.cayleyGraph_adj.mpr ⟨i, rfl⟩
        have hq_edge := (cs.wallSeparatesVertices_of_adj_iff hadj).mp hq_sep
        exact hne_qr (cs.eq_of_mem_wallEdges hq_edge he)
      have hr_ab : r ∈ cs.leftInversions a ∨ r ∈ cs.leftInversions b := by
        simp only [wallSeparatesVertices_iff, hr, true_and] at hsep_ab
        tauto
      have hq_a : q ∈ cs.leftInversions a := by
        rcases hr_ab with hra | hrb
        · have haα := (cs.mem_leftInversions_reflectionOfPosRoot_iff a α).mp hra
          have haβ := (cs.dominates_iff_forall_mem_rootInversions β.property α.property).mp hdom a
              haα
          exact (cs.mem_leftInversions_reflectionOfPosRoot_iff a β).mpr haβ
        · have hbα := (cs.mem_leftInversions_reflectionOfPosRoot_iff b α).mp hrb
          have hbβ := (cs.dominates_iff_forall_mem_rootInversions β.property α.property).mp hdom b
              hbα
          have hqb := (cs.mem_leftInversions_reflectionOfPosRoot_iff b β).mpr hbβ
          simp only [wallSeparatesVertices_iff, hq, true_and] at hnot_sep_ab
          tauto
      have hq_b : q ∈ cs.leftInversions b := by
        simp only [wallSeparatesVertices_iff, hq, true_and] at hnot_sep_ab
        tauto
      rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption

/-- No wall can separate `1` from `cs.wallEdges (cs.simple i)`. -/
theorem not_wallSeparatesFromWall_one_simple (q : W) (i : B) :
    ¬ cs.WallSeparatesFromWall q 1 (cs.simple i) := by
  intro h
  have he : s(1, cs.simple i) ∈ cs.wallEdges (cs.simple i) :=
    cs.pair_mem_wallEdges_iff.mpr ⟨cs.isReflection_simple i, i, by simp, by simp⟩
  have hsep := h.2.2 s(1, cs.simple i) he 1 (Sym2.mem_mk_left 1 (cs.simple i))
  simp at hsep

end WallSeparation

/-! ### 3. Minimal walls, extremal walls, and the Brink--Howlett Parallel Wall Theorem -/

section ParallelWallTheorem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The set `cs.minimalWalls g` ($\mathcal{W}(g)$) of *minimal walls* of `g`: reflections `r`
separating `1` from `g` such that no reflection `q` separates `g` from `cs.wallEdges r`. -/
def minimalWalls (g : W) : Set W :=
  {r : W | cs.WallSeparatesVertices r 1 g ∧ ¬ ∃ q : W, cs.WallSeparatesFromWall q g r}

/-- Definitional unfolding of `CoxeterSystem.minimalWalls`. -/
theorem minimalWalls_def (g : W) :
    cs.minimalWalls g =
      {r : W | cs.WallSeparatesVertices r 1 g ∧ ¬ ∃ q : W, cs.WallSeparatesFromWall q g r} :=
  (rfl)

/-- Membership characterization of `CoxeterSystem.minimalWalls`. -/
@[simp, grind =]
theorem mem_minimalWalls {g r : W} :
    r ∈ cs.minimalWalls g ↔
      cs.WallSeparatesVertices r 1 g ∧ ¬ ∃ q : W, cs.WallSeparatesFromWall q g r := Iff.rfl

/-- The set `cs.extremalWalls` ($\mathcal{U}$) of *extremal walls*: reflections `r` such that no
reflection `q` separates `1` from `cs.wallEdges r`. -/
def extremalWalls : Set W :=
  {r : W | cs.IsReflection r ∧ ¬ ∃ q : W, cs.WallSeparatesFromWall q 1 r}

/-- Definitional unfolding of `CoxeterSystem.extremalWalls`. -/
theorem extremalWalls_def :
    cs.extremalWalls =
      {r : W | cs.IsReflection r ∧ ¬ ∃ q : W, cs.WallSeparatesFromWall q 1 r} := (rfl)

/-- Membership characterization of `CoxeterSystem.extremalWalls`. -/
@[simp, grind =]
theorem mem_extremalWalls {r : W} :
    r ∈ cs.extremalWalls ↔
      cs.IsReflection r ∧ ¬ ∃ q : W, cs.WallSeparatesFromWall q 1 r := Iff.rfl

/-- Extremal walls correspond bijectively via `cs.reflectionOfPosRoot` to `0`-small roots
`cs.smallRoots 0`. -/
theorem mem_extremalWalls_iff_mem_smallRoots (α : cs.posGeometricRoots) :
    (cs.reflectionOfPosRoot α).val ∈ cs.extremalWalls ↔ α.val ∈ cs.smallRoots 0 := by
  rw [mem_extremalWalls, cs.mem_smallRoots, cs.domDepth_def, Nat.le_zero,
    Set.ncard_eq_zero (cs.finite_setOf_strictDominates α.property), Set.eq_empty_iff_forall_notMem]
  simp only [Set.mem_ofPred_eq, not_and, not_exists,
      (cs.reflectionOfPosRoot α).property, true_and, α.property]
  constructor
  · intro hno β hβ hdom
    exact hno (cs.reflectionOfPosRoot ⟨β, hβ⟩).val
      ((cs.wallSeparatesFromWall_one_iff_strictDominates α ⟨β, hβ⟩).mpr hdom)
  · intro hno q hsep
    let β : cs.posGeometricRoots := cs.reflectionOfPosRoot.symm ⟨q, hsep.1⟩
    have hβ : (cs.reflectionOfPosRoot β).val = q := by simp [β]
    rw [← hβ, cs.wallSeparatesFromWall_one_iff_strictDominates] at hsep
    exact hno β.val β.property hsep

/-- Left translation by `g⁻¹` maps `cs.minimalWalls g` into `cs.extremalWalls`:
`g⁻¹ * r * g ∈ cs.extremalWalls ∧ r ∈ cs.leftInversions g ↔ r ∈ cs.minimalWalls g`. -/
theorem conj_inv_mem_extremalWalls_iff_mem_minimalWalls (g r : W) :
    g⁻¹ * r * g ∈ cs.extremalWalls ∧ r ∈ cs.leftInversions g ↔ r ∈ cs.minimalWalls g := by
  rw [mem_extremalWalls, mem_minimalWalls, cs.wallSeparatesVertices_one_iff]
  constructor
  · rintro ⟨⟨_, hno⟩, hrinv⟩
    exact ⟨hrinv, fun ⟨q, hq⟩ ↦ hno ⟨g⁻¹ * q * g, cs.wallSeparatesFromWall_iff_inv_conj.mp hq⟩⟩
  · rintro ⟨hrinv, hno⟩
    refine ⟨⟨by simpa using (cs.isReflection_of_mem_leftInversions hrinv).conj g⁻¹,
      fun ⟨q₀, hq₀⟩ ↦ hno ⟨g * q₀ * g⁻¹, ?_⟩⟩, hrinv⟩
    rw [cs.wallSeparatesFromWall_iff_inv_conj]; simpa [mul_assoc] using hq₀

/-- Under `[Finite B]`, `cs.extremalWalls` is finite. -/
theorem finite_extremalWalls [Finite B] : cs.extremalWalls.Finite := by
  have hsub : cs.extremalWalls ⊆
      (fun α : cs.posGeometricRoots ↦ (cs.reflectionOfPosRoot α).val) ''
        {α : cs.posGeometricRoots | α.val ∈ cs.smallRoots 0} := by
    intro r hr
    let α : cs.posGeometricRoots := cs.reflectionOfPosRoot.symm ⟨r, hr.1⟩
    have hα : (cs.reflectionOfPosRoot α).val = r := by simp [α]
    refine ⟨α, ?_, hα⟩
    rw [Set.mem_ofPred_eq, ← cs.mem_extremalWalls_iff_mem_smallRoots, hα]; exact hr
  exact ((cs.finite_smallRoots 0).preimage Subtype.val_injective.injOn |>.image _).subset hsub

/-- Under `[Finite B]`, `cs.minimalWalls g` is finite for every `g : W`. -/
theorem finite_minimalWalls [Finite B] (g : W) : (cs.minimalWalls g).Finite := by
  have hsub : cs.minimalWalls g ⊆ (fun q : W ↦ g * q * g⁻¹) '' cs.extremalWalls := fun r hr ↦
    ⟨g⁻¹ * r * g, ((cs.conj_inv_mem_extremalWalls_iff_mem_minimalWalls g r).mpr hr).1, by group⟩
  exact (cs.finite_extremalWalls.image _).subset hsub

/-- Under `[Finite B]`, `(cs.minimalWalls g).ncard ≤ cs.extremalWalls.ncard` for every `g : W`. -/
theorem ncard_minimalWalls_le [Finite B] (g : W) :
    (cs.minimalWalls g).ncard ≤ cs.extremalWalls.ncard := by
  have hsub : cs.minimalWalls g ⊆ (fun q : W ↦ g * q * g⁻¹) '' cs.extremalWalls := fun r hr ↦
    ⟨g⁻¹ * r * g, ((cs.conj_inv_mem_extremalWalls_iff_mem_minimalWalls g r).mpr hr).1, by group⟩
  exact (Set.ncard_le_ncard hsub (cs.finite_extremalWalls.image _)).trans
    (Set.ncard_image_le cs.finite_extremalWalls)

/-- Vertex distance $d_0(g, \mathcal{W}_r) \in \mathbb{N}$ in `cs.cayleyGraph` from `g` to the
endpoints of edges in `cs.wallEdges r` (`0` when `¬ cs.IsReflection r`). -/
noncomputable def wallVertexDist (g r : W) : ℕ :=
  sInf {d : ℕ | ∃ e ∈ cs.wallEdges r, ∃ u ∈ e, cs.cayleyGraph.dist g u = d}

/-- Definitional unfolding of `CoxeterSystem.wallVertexDist`. -/
theorem wallVertexDist_def (g r : W) :
    cs.wallVertexDist g r =
      sInf {d : ℕ | ∃ e ∈ cs.wallEdges r, ∃ u ∈ e, cs.cayleyGraph.dist g u = d} := (rfl)

/-- Wall distance $d_{X^1}(g, \mathcal{W}_r) = d_0(g, \mathcal{W}_r) + \tfrac{1}{2}$ in the
metric Cayley graph `X¹`. -/
noncomputable def wallDist (g r : W) : ℝ :=
  (cs.wallVertexDist g r : ℝ) + (1 / 2 : ℝ)

/-- Definitional unfolding of `CoxeterSystem.wallDist`. -/
theorem wallDist_def (g r : W) :
    cs.wallDist g r = (cs.wallVertexDist g r : ℝ) + (1 / 2 : ℝ) := (rfl)

private lemma exists_wallVertexDist_eq {g r : W} (hr : cs.IsReflection r) :
    ∃ e ∈ cs.wallEdges r, ∃ u ∈ e, cs.cayleyGraph.dist g u = cs.wallVertexDist g r := by
  obtain ⟨e, he⟩ := cs.nonempty_wallEdges hr
  induction e using Sym2.ind with
  | _ u v =>
    exact Nat.sInf_mem
      (s := {d : ℕ | ∃ e ∈ cs.wallEdges r, ∃ u ∈ e, cs.cayleyGraph.dist g u = d})
      ⟨cs.cayleyGraph.dist g u, s(u, v), he, u, Sym2.mem_mk_left u v, rfl⟩

/-- Left-multiplication invariance of `CoxeterSystem.wallVertexDist`. -/
@[simp]
theorem wallVertexDist_mul_left (h g r : W) :
    cs.wallVertexDist (h * g) (h * r * h⁻¹) = cs.wallVertexDist g r := by
  have hset :
      {d : ℕ | ∃ e ∈ cs.wallEdges (h * r * h⁻¹), ∃ u ∈ e, cs.cayleyGraph.dist (h * g) u = d} =
      {d : ℕ | ∃ e ∈ cs.wallEdges r, ∃ u ∈ e, cs.cayleyGraph.dist g u = d} := by
    ext d; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨e, he, u, hu, rfl⟩
      rw [← cs.image_wallEdges_mul_left] at he
      obtain ⟨e', he', rfl⟩ := he; obtain ⟨u', hu', rfl⟩ := Sym2.mem_map.mp hu
      exact ⟨e', he', u', hu', (cs.cayleyGraph_dist_mul_left h g u').symm⟩
    · rintro ⟨e', he', u', hu', rfl⟩
      refine ⟨Sym2.map (h * ·) e', ?_, h * u', Sym2.mem_map.mpr ⟨u', hu', rfl⟩,
        cs.cayleyGraph_dist_mul_left h g u'⟩
      rw [← cs.image_wallEdges_mul_left]; exact Set.mem_image_of_mem _ he'
  rw [wallVertexDist_def, wallVertexDist_def, hset]

/-- Translation to `1`: `cs.wallVertexDist 1 (g⁻¹ * r * g) = cs.wallVertexDist g r`. -/
theorem wallVertexDist_one_conj (g r : W) :
    cs.wallVertexDist 1 (g⁻¹ * r * g) = cs.wallVertexDist g r := by
  have h : cs.wallVertexDist (g * 1) (g * (g⁻¹ * r * g) * g⁻¹) =
      cs.wallVertexDist 1 (g⁻¹ * r * g) := cs.wallVertexDist_mul_left g 1 (g⁻¹ * r * g)
  simpa [mul_assoc] using h.symm

/-- Triangle-inequality bound across a reflection wall: for `hr : cs.IsReflection r`,
`cs.cayleyGraph.dist g (r * g) ≤ 2 * cs.wallVertexDist g r + 1`, and in `ℝ`,
`(cs.cayleyGraph.dist g (r * g) : ℝ) ≤ 2 * cs.wallDist g r`. -/
theorem dist_mul_self_le_two_mul_wallDist (g r : W) (hr : cs.IsReflection r) :
    (cs.cayleyGraph.dist g (r * g) : ℝ) ≤ 2 * cs.wallDist g r := by
  obtain ⟨e, he, u, hu, hdu⟩ := cs.exists_wallVertexDist_eq (g := g) hr
  have hru : cs.length (u⁻¹ * (r * u)) = 1 := by
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨_, i, rfl, hreq⟩ := cs.pair_mem_wallEdges_iff.mp he
      rw [hreq]
      rcases Sym2.mem_iff.mp hu with hux | hux <;> rw [hux]
      · rw [show x⁻¹ * (x * cs.simple i * x⁻¹ * x) = cs.simple i by group, cs.length_simple]
      · rw [show (x * cs.simple i)⁻¹ * (x * cs.simple i * x⁻¹ * (x * cs.simple i)) =
          cs.simple i by simp [mul_assoc, cs.simple_mul_simple_self], cs.length_simple]
  rw [cs.cayleyGraph_dist_eq_length] at hdu ⊢
  have htri1 := cs.length_mul_le (g⁻¹ * u) (u⁻¹ * (r * u))
  have htri2 := cs.length_mul_le (g⁻¹ * (r * u)) ((r * u)⁻¹ * (r * g))
  have h1 : g⁻¹ * u * (u⁻¹ * (r * u)) = g⁻¹ * (r * u) := by group
  have h2 : g⁻¹ * (r * u) * ((r * u)⁻¹ * (r * g)) = g⁻¹ * (r * g) := by group
  have h3 : (r * u)⁻¹ * (r * g) = (g⁻¹ * u)⁻¹ := by group
  rw [h1] at htri1; rw [h2, h3, cs.length_inv] at htri2
  have hnat : cs.length (g⁻¹ * (r * g)) ≤ 2 * cs.wallVertexDist g r + 1 := by omega
  rw [wallDist_def]
  have hreal : (cs.length (g⁻¹ * (r * g)) : ℝ) ≤ (2 * cs.wallVertexDist g r + 1 : ℕ) := by
    exact_mod_cast hnat
  push_cast at hreal; linarith

/-- Integer parallel wall radius
$Q_0 = \max_{r \in \mathcal{U}} d_0(1, \mathcal{W}_r) \in \mathbb{N}$
for a Coxeter system of finite rank `B`. -/
noncomputable def parallelWallBound [Finite B] : ℕ :=
  let _ : Fintype cs.extremalWalls := cs.finite_extremalWalls.fintype
  Finset.univ.sup fun r : cs.extremalWalls ↦ cs.wallVertexDist 1 r.val

/-- Real parallel wall constant $Q = Q_0 + \tfrac{1}{2}$ in the metric Cayley graph `X¹`. -/
noncomputable def parallelWallRealBound [Finite B] : ℝ :=
  (cs.parallelWallBound : ℝ) + (1 / 2 : ℝ)

/-- **Brink--Howlett Parallel Wall Theorem**: for a Coxeter system of finite rank `B`, whenever a
reflection wall `cs.wallEdges r` lies at distance `cs.wallDist g r > cs.parallelWallRealBound` from
`g`, there exists a reflection `q` separating `g` from `cs.wallEdges r`. -/
theorem exists_wallSeparatesFromWall_of_wallDist_gt [Finite B] {g r : W}
    (hr : cs.IsReflection r) (hgt : cs.parallelWallRealBound < cs.wallDist g r) :
    ∃ q : W, cs.WallSeparatesFromWall q g r := by
  rw [parallelWallRealBound, wallDist_def] at hgt
  have hgt_nat : cs.parallelWallBound < cs.wallVertexDist g r := by
    have : (cs.parallelWallBound : ℝ) < (cs.wallVertexDist g r : ℝ) := by linarith
    exact_mod_cast this
  rw [← cs.wallVertexDist_one_conj g r] at hgt_nat
  have hnot_ext : g⁻¹ * r * g ∉ cs.extremalWalls := fun hmem ↦ by
    let _ : Fintype cs.extremalWalls := cs.finite_extremalWalls.fintype
    have hle : cs.wallVertexDist 1 (g⁻¹ * r * g) ≤ cs.parallelWallBound :=
      Finset.le_sup (f := fun x : cs.extremalWalls ↦ cs.wallVertexDist 1 x.val)
        (Finset.mem_univ ⟨g⁻¹ * r * g, hmem⟩)
    omega
  rw [mem_extremalWalls, not_and, not_not] at hnot_ext
  obtain ⟨q₀, hq₀⟩ := hnot_ext (by simpa using hr.conj g⁻¹)
  refine ⟨g * q₀ * g⁻¹, ?_⟩
  rw [cs.wallSeparatesFromWall_iff_inv_conj]; simpa [mul_assoc] using hq₀

/-- Concrete non-vacuity witness on the finite dihedral Coxeter system `CoxeterMatrix.I 1`
(type `A₂` / `S₃`): `cs.simple 0` is an extremal wall and `(cs.minimalWalls g).ncard ≤
cs.extremalWalls.ncard` for every `g`. -/
theorem parallelWall_permThree_extremal_witness :
    let cs := (CoxeterMatrix.I 1).toCoxeterSystem
    cs.simple 0 ∈ cs.extremalWalls ∧
      ∀ g : (CoxeterMatrix.I 1).Group, (cs.minimalWalls g).ncard ≤ cs.extremalWalls.ncard := by
  intro cs
  refine ⟨⟨cs.isReflection_simple 0, fun ⟨q, hq⟩ ↦
    cs.not_wallSeparatesFromWall_one_simple q 0 hq⟩, fun g ↦ cs.ncard_minimalWalls_le g⟩

end ParallelWallTheorem

end CoxeterSystem
