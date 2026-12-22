module

public import PaperLib.Topology.MetricSpace.QuasiIsometry
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Geometry.Group.WordMetric
public import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Cayley Graphs, Word Metrics, Closed-Ball Finiteness, and Generating-Family Invariance

Given a group $G$ and an indexed generating family $P : \iota \to G$ with
$\langle P(\iota) \rangle = G$, Mathlib's `Group.Generators.wordLength` defines a group norm on $G$
whose associated normed-group structure `Group.Generators.normedGroup` induces the left-invariant
word metric $d_P(g, h) = |g^{-1} h|_P$, while `SimpleGraph.mulCayley` equips $G$ with the
undirected Cayley graph of any subset $s \subseteq G$.

This module connects algebraic word length, geodesic signed words, Cayley graph shortest-path
distance, closed word balls, normed-group properness, free-group reduced norm, and bi-Lipschitz
and quasi-isometric invariance across finite generating families:

1. **Cayley graph automorphisms and connectedness**: left multiplication defines an automorphism
   `SimpleGraph.mulCayleyLeftIso` of `SimpleGraph.mulCayley s`, reachability is governed by
   `Subgroup.closure s` (`SimpleGraph.mulCayley_reachable_iff`), and `SimpleGraph.mulCayley s` is
   connected iff `Subgroup.closure s = ⊤` (`SimpleGraph.mulCayley_connected_iff`).
2. **Generating-family Cayley graphs, geodesic prefixes, and free-group norm**: `P.mulCayley` is
   connected (`Group.Generators.connected_mulCayley`) with `edist` and `dist` equal to
   `P.wordLength (g⁻¹ * h)` (`Group.Generators.edist_mulCayley`, `Group.Generators.dist_mulCayley`).
   Prefixes and suffixes of geodesic words remain geodesic
   (`Group.Generators.IsGeodesic.isGeodesic_take`, `Group.Generators.IsGeodesic.isGeodesic_drop`),
   prefix vertices `P.wordVertex x l k` embed isometrically
   (`Group.Generators.IsGeodesic.wordLength_wordVertex_inv_mul`,
   `Group.Generators.IsGeodesic.cast_wordLength_wordVertex_inv_mul`), and on `FreeGroup α` word
   length over `FreeGroup.basisGenerators α` equals `FreeGroup.norm`
   (`FreeGroup.wordLength_basisGenerators`).
3. **Closed word balls, properness, and quotient contraction**: closed word balls
   `P.closedWordBall n` are finite when `[Finite ι]` (`Group.Generators.finite_closedWordBall`).
   Under `P.normedGroup`, left translation is isometric
   (`Group.Generators.isIsometricSMul_normedGroup`), the topology is discrete
   (`Group.Generators.discreteTopology_normedGroup`), closed balls around `1` of radius `r ≥ 0`
   equal `P.closedWordBall ⌊r⌋₊` (`Group.Generators.closedBall_normedGroup_eq_closedWordBall`),
   and `[Finite ι]` yields `ProperSpace G` (`Group.Generators.properSpace_normedGroup`).
   Surjective homomorphisms contract word length (`Group.Generators.wordLength_map_le`) and map
   closed word balls onto quotient word balls (`Group.Generators.image_closedWordBall_map`).
4. **Bi-Lipschitz and quasi-isometric invariance and concrete witnesses**: the constant
   `P₁.changeGenBound P₂ ≥ 1` linearly bounds `P₂.wordLength` by `P₁.wordLength`
   (`Group.Generators.wordLength_le_changeGenBound_mul`), yielding `(K, K)`-bi-Lipschitz and
   `(L, 0)`-quasi-isometry invariance of `id` across finite generating families
   (`Group.Generators.exists_biLipschitzWith_id`, `Group.Generators.exists_isQuasiIsometry_id`,
   `Group.Generators.isQuasiIsometric_normedGroup`), together with nontrivial witnesses on
   `Multiplicative ℤ` (`Group.Generators.intStdGenerators`,
   `Group.Generators.intTwoThreeGenerators`, `Group.Generators.not_connected_mulCayley_int_two`).

## Main declarations

- `SimpleGraph.mulCayleyLeftIso`, `SimpleGraph.mulCayley_reachable_iff`,
  `SimpleGraph.mulCayley_connected_iff`.
- `Group.Generators.mulCayley`, `Group.Generators.connected_mulCayley`,
  `Group.Generators.edist_mulCayley`, `Group.Generators.dist_mulCayley`,
  `Group.Generators.wordVertex`, `Group.Generators.IsGeodesic.of_append_left`,
  `Group.Generators.IsGeodesic.of_append_right`, `Group.Generators.IsGeodesic.isGeodesic_take`,
  `Group.Generators.IsGeodesic.isGeodesic_drop`,
  `Group.Generators.IsGeodesic.wordLength_wordVertex_inv_mul`,
  `Group.Generators.IsGeodesic.cast_wordLength_wordVertex_inv_mul`,
  `Group.Generators.IsGeodesic.mulCayley_adj_wordVertex_succ`.
- `FreeGroup.basisGenerators`, `FreeGroup.wordLength_basisGenerators`.
- `Group.Generators.closedWordBall`, `Group.Generators.finite_closedWordBall`,
  `Group.Generators.dist_normedGroup_eq`, `Group.Generators.norm_normedGroup_eq`,
  `Group.Generators.closedBall_normedGroup_eq_closedWordBall`,
  `Group.Generators.isIsometricSMul_normedGroup`,
  `Group.Generators.discreteTopology_normedGroup`, `Group.Generators.properSpace_normedGroup`,
  `Group.Generators.wordProd_map`, `Group.Generators.wordLength_map_le`,
  `Group.Generators.image_closedWordBall_map`.
- `Group.Generators.changeGenBound`, `Group.Generators.wordLength_le_changeGenBound_mul`,
  `Group.Generators.exists_biLipschitzWith_id`, `Group.Generators.exists_isQuasiIsometry_id`,
  `Group.Generators.isQuasiIsometric_normedGroup`, `Group.Generators.intStdGenerators`,
  `Group.Generators.wordLength_intStdGenerators`, `Group.Generators.intTwoThreeGenerators`,
  `Group.Generators.wordLength_intTwoThreeGenerators_six`,
  `Group.Generators.wordLength_intTwoThreeGenerators_six_ne`,
  `Group.Generators.not_connected_mulCayley_int_two`.

## References

* Anwesh Ray, *On the distribution of Alexander polynomials in certain families of closed
  braids*, arXiv:2212.10689 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped NNReal Pointwise

/-! ### 1. Cayley Graph Left Automorphisms and Connectedness -/

namespace SimpleGraph

section GroupCayley

variable {G : Type*} [Group G]

/-- Left multiplication by `a : G` as a graph automorphism of the Cayley graph
`SimpleGraph.mulCayley s`, with explicit inverse given by left multiplication by `a⁻¹`. -/
def mulCayleyLeftIso (s : Set G) (a : G) : mulCayley s ≃g mulCayley s where
  toFun x := a * x
  invFun x := a⁻¹ * x
  left_inv := inv_mul_cancel_left a
  right_inv := mul_inv_cancel_left a
  map_rel_iff' := mulCayley_adj_mul_iff_right

/-- Definitional unfolding of `SimpleGraph.mulCayleyLeftIso`. -/
theorem mulCayleyLeftIso_def (s : Set G) (a : G) :
    mulCayleyLeftIso s a =
      { toFun := fun x ↦ a * x
        invFun := fun x ↦ a⁻¹ * x
        left_inv := inv_mul_cancel_left a
        right_inv := mul_inv_cancel_left a
        map_rel_iff' := mulCayley_adj_mul_iff_right } := rfl

@[simp, grind =]
theorem mulCayleyLeftIso_apply (s : Set G) (a x : G) :
    mulCayleyLeftIso s a x = a * x := rfl

@[simp, grind =]
theorem mulCayleyLeftIso_symm_apply (s : Set G) (a x : G) :
    (mulCayleyLeftIso s a).symm x = a⁻¹ * x := rfl

/-- Left multiplication by `1 : G` induces the identity automorphism of `mulCayley s`. -/
@[simp]
theorem mulCayleyLeftIso_one (s : Set G) :
    mulCayleyLeftIso s 1 = Iso.refl := by
  ext x; simp

/-- Left-multiplication Cayley graph automorphisms compose according to group multiplication:
`L_{a * b} = L_a ∘ L_b`. -/
theorem mulCayleyLeftIso_mul (s : Set G) (a b : G) :
    mulCayleyLeftIso s (a * b) = (mulCayleyLeftIso s a).comp (mulCayleyLeftIso s b) := by
  ext x; simp [mul_assoc]

private def mulCayleyReachableSubgroup (s : Set G) : Subgroup G where
  carrier := {g : G | (mulCayley s).Reachable 1 g}
  one_mem' := Reachable.refl 1
  mul_mem' {x y} hx hy := by
    have hxy : (mulCayley s).Reachable (mulCayleyLeftIso s x 1) (mulCayleyLeftIso s x y) :=
      hy.map (mulCayleyLeftIso s x).toHom
    rw [mulCayleyLeftIso_apply, mulCayleyLeftIso_apply, mul_one] at hxy
    exact hx.trans hxy
  inv_mem' {x} hx := by
    have hx' : (mulCayley s).Reachable (mulCayleyLeftIso s x⁻¹ 1) (mulCayleyLeftIso s x⁻¹ x) :=
      hx.map (mulCayleyLeftIso s x⁻¹).toHom
    rw [mulCayleyLeftIso_apply, mulCayleyLeftIso_apply, mul_one, inv_mul_cancel] at hx'
    exact hx'.symm

private lemma walk_inv_mul_mem_closure {s : Set G} {u v : G} (p : (mulCayley s).Walk u v) :
    u⁻¹ * v ∈ Subgroup.closure s := by
  induction p with
  | nil => simp
  | @cons u w v hadj _ ih =>
    have huw : u⁻¹ * w ∈ Subgroup.closure s := by
      rcases (mulCayley_adj s u w).mp hadj with ⟨-, h₁ | h₂⟩
      · exact Subgroup.subset_closure h₁
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure h₂)
    simpa [mul_assoc] using Subgroup.mul_mem _ huw ih

/-- Two vertices `u, v : G` are mutually reachable in `SimpleGraph.mulCayley s` if and only if
`u⁻¹ * v` lies in the subgroup generated by `s`. -/
theorem mulCayley_reachable_iff {s : Set G} {u v : G} :
    (mulCayley s).Reachable u v ↔ u⁻¹ * v ∈ Subgroup.closure s := by
  refine ⟨fun ⟨p⟩ ↦ walk_inv_mul_mem_closure p, fun hmem ↦ ?_⟩
  have hle : Subgroup.closure s ≤ mulCayleyReachableSubgroup s := by
    refine (Subgroup.closure_le (mulCayleyReachableSubgroup s)).mpr fun g hg ↦ ?_
    change (mulCayley s).Reachable 1 g
    by_cases hg1 : g = 1
    · subst hg1; exact Reachable.refl 1
    · exact ((mulCayley_adj s 1 g).mpr ⟨Ne.symm hg1, Or.inl (by simpa using hg)⟩).reachable
  have h1 : (mulCayley s).Reachable 1 (u⁻¹ * v) := hle hmem
  have huv : (mulCayley s).Reachable (mulCayleyLeftIso s u 1) (mulCayleyLeftIso s u (u⁻¹ * v)) :=
    h1.map (mulCayleyLeftIso s u).toHom
  simpa using huv

/-- The Cayley graph `SimpleGraph.mulCayley s` of a group `G` with respect to `s : Set G` is
connected if and only if `s` generates `G` as a subgroup (`Subgroup.closure s = ⊤`). -/
theorem mulCayley_connected_iff {s : Set G} :
    (mulCayley s).Connected ↔ Subgroup.closure s = ⊤ := by
  refine ⟨fun hconn ↦ ?_, fun htop ↦ ⟨fun u v ↦ mulCayley_reachable_iff.mpr ?_⟩⟩
  · rw [Subgroup.eq_top_iff']
    intro g
    simpa using mulCayley_reachable_iff.mp (hconn 1 g)
  · rw [htop]
    exact Subgroup.mem_top _

end GroupCayley

end SimpleGraph

/-! ### 2. Generating-Family Cayley Graph, Shortest-Path Distance, and Geodesic Prefix Paths -/

namespace Group.Generators

section CayleyAndGeodesic

variable {G ι : Type*} [Group G]

/-- The undirected Cayley graph of `G` associated to a generating family `P : Group.Generators G ι`,
defined as `SimpleGraph.mulCayley (Set.range P.val)`. -/
def mulCayley (P : Group.Generators G ι) : SimpleGraph G :=
  SimpleGraph.mulCayley (Set.range P.val)

/-- Definitional unfolding of `Group.Generators.mulCayley`. -/
theorem mulCayley_def (P : Group.Generators G ι) :
    P.mulCayley = SimpleGraph.mulCayley (Set.range P.val) := rfl

/-- Adjacency characterization in `P.mulCayley`: distinct group elements `u ≠ v` are adjacent if
and only if `u⁻¹ * v` or `v⁻¹ * u` belongs to `Set.range P.val`. -/
theorem mulCayley_adj (P : Group.Generators G ι) (u v : G) :
    P.mulCayley.Adj u v ↔ u ≠ v ∧ (u⁻¹ * v ∈ Set.range P.val ∨ v⁻¹ * u ∈ Set.range P.val) :=
  SimpleGraph.mulCayley_adj (Set.range P.val) u v

/-- The Cayley graph `P.mulCayley` of any generating family `P : Group.Generators G ι` is
connected. -/
theorem connected_mulCayley (P : Group.Generators G ι) : P.mulCayley.Connected :=
  SimpleGraph.mulCayley_connected_iff.mpr P.closure_eq_top

private lemma wordLength_val_le_one (P : Group.Generators G ι) (i : ι) :
    P.wordLength (P.val i) ≤ 1 := by
  simpa using P.wordLength_wordProd_le [(i, true)]

private lemma edist_mulCayley_wordProd_le (P : Group.Generators G ι) (x : G)
    (l : List (ι × Bool)) :
    P.mulCayley.edist x (x * P.wordProd l) ≤ l.length := by
  induction l generalizing x with
  | nil => simp
  | cons p ls ih =>
    obtain ⟨i, b⟩ := p
    set step : G := cond b (P.val i) (P.val i)⁻¹
    have hstep : P.mulCayley.edist x (x * step) ≤ 1 := by
      rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
      by_cases hxy : x = x * step
      · exact Or.inr hxy
      · refine Or.inl ((P.mulCayley_adj x (x * step)).mpr ⟨hxy, ?_⟩)
        cases b
        · exact Or.inr ⟨i, by simp [step]⟩
        · exact Or.inl ⟨i, by simp [step]⟩
    have hprod : x * P.wordProd ((i, b) :: ls) = (x * step) * P.wordProd ls := by
      rw [P.wordProd_cons, mul_assoc]
    rw [hprod, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
    exact SimpleGraph.edist_triangle.trans (add_le_add hstep (ih (x * step)))

private lemma wordLength_le_walk_length (P : Group.Generators G ι) {u v : G}
    (p : P.mulCayley.Walk u v) :
    P.wordLength (u⁻¹ * v) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u w v hadj q ih =>
    have huw : P.wordLength (u⁻¹ * w) ≤ 1 := by
      rcases (P.mulCayley_adj u w).mp hadj with ⟨-, ⟨i, hi⟩ | ⟨i, hi⟩⟩
      · exact hi ▸ P.wordLength_val_le_one i
      · have hw : u⁻¹ * w = (P.val i)⁻¹ := by rw [hi]; group
        rw [hw, P.wordLength_inv]
        exact P.wordLength_val_le_one i
    have hmul : P.wordLength (u⁻¹ * v) ≤ P.wordLength (u⁻¹ * w) + P.wordLength (w⁻¹ * v) := by
      simpa [mul_assoc] using P.wordLength_mul_le (u⁻¹ * w) (w⁻¹ * v)
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- In `P.mulCayley`, the extended shortest-walk distance between `g` and `h` equals the coerced
word length `P.wordLength (g⁻¹ * h)`. -/
@[simp, grind =]
theorem edist_mulCayley (P : Group.Generators G ι) (g h : G) :
    P.mulCayley.edist g h = P.wordLength (g⁻¹ * h) := by
  apply le_antisymm
  · obtain ⟨l, hl, hprod⟩ := P.exists_isGeodesic (g⁻¹ * h)
    have hgh : g * P.wordProd l = h := by rw [hprod, mul_inv_cancel_left]
    have hle := P.edist_mulCayley_wordProd_le g l
    rw [hgh, ← hl.eq, hprod] at hle
    exact hle
  · exact le_iInf fun p ↦ mod_cast P.wordLength_le_walk_length p

/-- In `P.mulCayley`, the integer shortest-walk distance between `g` and `h` equals the word length
`P.wordLength (g⁻¹ * h)`. -/
@[simp, grind =]
theorem dist_mulCayley (P : Group.Generators G ι) (g h : G) :
    P.mulCayley.dist g h = P.wordLength (g⁻¹ * h) := by
  have hcast : ((P.mulCayley.dist g h : ℕ) : ℕ∞) = P.wordLength (g⁻¹ * h) := by
    rw [(P.connected_mulCayley g h).coe_dist_eq_edist, P.edist_mulCayley]
  exact_mod_cast hcast

/-- The `k`-th prefix vertex `x * P.wordProd (l.take k)` along a signed word `l : List (ι × Bool)`
starting from `x : G`. -/
def wordVertex (P : Group.Generators G ι) (x : G) (l : List (ι × Bool)) (k : ℕ) : G :=
  x * P.wordProd (l.take k)

/-- Definitional unfolding of `Group.Generators.wordVertex`. -/
theorem wordVertex_def (P : Group.Generators G ι) (x : G) (l : List (ι × Bool)) (k : ℕ) :
    P.wordVertex x l k = x * P.wordProd (l.take k) := rfl

@[simp, grind =]
theorem wordVertex_zero (P : Group.Generators G ι) (x : G) (l : List (ι × Bool)) :
    P.wordVertex x l 0 = x := by simp [wordVertex]

@[simp, grind =]
theorem wordVertex_length (P : Group.Generators G ι) (x : G) (l : List (ι × Bool)) :
    P.wordVertex x l l.length = x * P.wordProd l := by simp [wordVertex]

/-- For `l.length ≤ k`, `P.wordVertex x l k` stabilizes at the endpoint `x * P.wordProd l`. -/
theorem wordVertex_of_ge (P : Group.Generators G ι) (x : G) {l : List (ι × Bool)} {k : ℕ}
    (hk : l.length ≤ k) :
    P.wordVertex x l k = x * P.wordProd l := by
  rw [wordVertex, List.take_of_length_le hk]

private lemma length_add_le_wordLength_of_isGeodesic_append {P : Group.Generators G ι}
    {l₁ l₂ : List (ι × Bool)} (hl : P.IsGeodesic (l₁ ++ l₂)) :
    l₁.length + l₂.length ≤ P.wordLength (P.wordProd l₁) + P.wordLength (P.wordProd l₂) := by
  calc
    l₁.length + l₂.length = (l₁ ++ l₂).length := List.length_append.symm
    _ = P.wordLength (P.wordProd (l₁ ++ l₂)) := hl.eq.symm
    _ = P.wordLength (P.wordProd l₁ * P.wordProd l₂) := by rw [P.wordProd_append]
    _ ≤ P.wordLength (P.wordProd l₁) + P.wordLength (P.wordProd l₂) := P.wordLength_mul_le _ _

/-- Left factor of a geodesic concatenation `l₁ ++ l₂` is geodesic. -/
theorem IsGeodesic.of_append_left {P : Group.Generators G ι} {l₁ l₂ : List (ι × Bool)}
    (hl : P.IsGeodesic (l₁ ++ l₂)) : P.IsGeodesic l₁ := by
  have hle₁ := P.wordLength_wordProd_le l₁
  have hle₂ := P.wordLength_wordProd_le l₂
  have htot := length_add_le_wordLength_of_isGeodesic_append hl
  change P.wordLength (P.wordProd l₁) = l₁.length
  omega

/-- Right factor of a geodesic concatenation `l₁ ++ l₂` is geodesic. -/
theorem IsGeodesic.of_append_right {P : Group.Generators G ι} {l₁ l₂ : List (ι × Bool)}
    (hl : P.IsGeodesic (l₁ ++ l₂)) : P.IsGeodesic l₂ := by
  have hle₁ := P.wordLength_wordProd_le l₁
  have hle₂ := P.wordLength_wordProd_le l₂
  have htot := length_add_le_wordLength_of_isGeodesic_append hl
  change P.wordLength (P.wordProd l₂) = l₂.length
  omega

/-- Every prefix `l.take k` of a geodesic word `l` is geodesic. -/
theorem IsGeodesic.isGeodesic_take {P : Group.Generators G ι} {l : List (ι × Bool)}
    (hl : P.IsGeodesic l) (k : ℕ) : P.IsGeodesic (l.take k) :=
  IsGeodesic.of_append_left (l₂ := l.drop k) (by rwa [List.take_append_drop])

/-- Every suffix `l.drop k` of a geodesic word `l` is geodesic. -/
theorem IsGeodesic.isGeodesic_drop {P : Group.Generators G ι} {l : List (ι × Bool)}
    (hl : P.IsGeodesic l) (k : ℕ) : P.IsGeodesic (l.drop k) :=
  IsGeodesic.of_append_right (l₁ := l.take k) (by rwa [List.take_append_drop])

private lemma wordLength_wordVertex_inv_mul_of_le {P : Group.Generators G ι}
    {l : List (ι × Bool)} (hl : P.IsGeodesic l) (x : G) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ l.length) :
    P.wordLength ((P.wordVertex x l i)⁻¹ * P.wordVertex x l j) = j - i := by
  let u : List (ι × Bool) := (l.take j).drop i
  have hsplit : l.take i ++ u = l.take j := by
    have htd : (l.take j).take i ++ (l.take j).drop i = l.take j := List.take_append_drop i _
    rwa [List.take_take, Nat.min_eq_left hij] at htd
  have hmul : (P.wordVertex x l i)⁻¹ * P.wordVertex x l j = P.wordProd u := by
    rw [wordVertex, wordVertex, ← hsplit, P.wordProd_append]
    group
  have hu : P.IsGeodesic u := (hl.isGeodesic_take j).isGeodesic_drop i
  rw [hmul, hu.eq]
  simp [u, Nat.min_eq_left hj]

/-- Along any geodesic word `l` for `P`, the word-metric distance between prefix vertices at
indices `i ≤ l.length` and `j ≤ l.length` equals `Int.natAbs ((j : ℤ) - (i : ℤ))`. -/
theorem IsGeodesic.wordLength_wordVertex_inv_mul {P : Group.Generators G ι}
    {l : List (ι × Bool)} (hl : P.IsGeodesic l) {x : G} {i j : ℕ}
    (hi : i ≤ l.length) (hj : j ≤ l.length) :
    P.wordLength ((P.wordVertex x l i)⁻¹ * P.wordVertex x l j) =
      Int.natAbs ((j : ℤ) - (i : ℤ)) := by
  rcases le_total i j with hij | hji
  · rw [wordLength_wordVertex_inv_mul_of_le hl x hij hj]; omega
  · have hinv : (P.wordVertex x l i)⁻¹ * P.wordVertex x l j =
        ((P.wordVertex x l j)⁻¹ * P.wordVertex x l i)⁻¹ := by group
    rw [hinv, P.wordLength_inv, wordLength_wordVertex_inv_mul_of_le hl x hji hi]; omega

/-- Real-valued isometric embedding law for prefix vertices along a geodesic word `l`: for
`i ≤ l.length` and `j ≤ l.length`, the word distance between `P.wordVertex x l i` and
`P.wordVertex x l j` equals `|(j : ℝ) - (i : ℝ)|`. -/
theorem IsGeodesic.cast_wordLength_wordVertex_inv_mul {P : Group.Generators G ι}
    {l : List (ι × Bool)} (hl : P.IsGeodesic l) {x : G} {i j : ℕ}
    (hi : i ≤ l.length) (hj : j ≤ l.length) :
    ((P.wordLength ((P.wordVertex x l i)⁻¹ * P.wordVertex x l j) : ℕ) : ℝ) =
      |(j : ℝ) - (i : ℝ)| := by
  rw [hl.wordLength_wordVertex_inv_mul hi hj, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub,
    Int.cast_natCast, Int.cast_natCast]

/-- Consecutive prefix vertices along a geodesic word `l` are adjacent in `P.mulCayley`. -/
theorem IsGeodesic.mulCayley_adj_wordVertex_succ {P : Group.Generators G ι}
    {l : List (ι × Bool)} (hl : P.IsGeodesic l) {x : G} {k : ℕ} (hk : k < l.length) :
    P.mulCayley.Adj (P.wordVertex x l k) (P.wordVertex x l (k + 1)) := by
  rw [← SimpleGraph.dist_eq_one_iff_adj, P.dist_mulCayley,
    hl.wordLength_wordVertex_inv_mul hk.le hk]
  omega

end CayleyAndGeodesic

end Group.Generators

namespace FreeGroup

/-- The canonical basis generating family on `FreeGroup α` sending `a : α` to `FreeGroup.of a`. -/
def basisGenerators (α : Type*) : Group.Generators (FreeGroup α) α :=
  Group.Generators.ofFreeGroupHom (MonoidHom.id (FreeGroup α)) Function.surjective_id

/-- Definitional unfolding of `FreeGroup.basisGenerators`. -/
theorem basisGenerators_def (α : Type*) :
    basisGenerators α =
      Group.Generators.ofFreeGroupHom (MonoidHom.id (FreeGroup α)) Function.surjective_id := rfl

@[simp, grind =]
theorem basisGenerators_val (α : Type*) :
    (basisGenerators α).val = FreeGroup.of := rfl

@[simp, grind =]
theorem basisGenerators_lift (α : Type*) :
    (basisGenerators α).lift = MonoidHom.id (FreeGroup α) :=
  Group.Generators.ofFreeGroupHom_lift (MonoidHom.id (FreeGroup α)) Function.surjective_id

@[simp, grind =]
theorem wordProd_basisGenerators {α : Type*} (l : List (α × Bool)) :
    (basisGenerators α).wordProd l = FreeGroup.mk l := by
  simp [Group.Generators.wordProd]

/-- On `FreeGroup α`, word length with respect to the canonical basis generating family
`FreeGroup.basisGenerators α` equals the reduced-word length `FreeGroup.norm`. -/
@[simp, grind =]
theorem wordLength_basisGenerators {α : Type*} [DecidableEq α] (g : FreeGroup α) :
    (basisGenerators α).wordLength g = g.norm := by
  apply le_antisymm
  · have hmk : (basisGenerators α).wordProd g.toWord = g := by
      rw [wordProd_basisGenerators, mk_toWord]
    simpa [hmk, FreeGroup.norm] using (basisGenerators α).wordLength_wordProd_le g.toWord
  · obtain ⟨l, hl, rfl⟩ := (basisGenerators α).exists_isGeodesic g
    rw [hl.eq, wordProd_basisGenerators]
    exact norm_mk_le

end FreeGroup

/-! ### 3. Closed Word Balls, Normed-Group Properness, and Homomorphism Contraction -/

namespace Group.Generators

section ClosedWordBallsAndProperness

variable {G H ι : Type*} [Group G] [Group H]

/-- The closed word ball `{g : G | P.wordLength g ≤ n}` of radius `n : ℕ` with respect to a
generating family `P : Group.Generators G ι`. -/
def closedWordBall (P : Group.Generators G ι) (n : ℕ) : Set G :=
  {g : G | P.wordLength g ≤ n}

/-- Definitional unfolding of `Group.Generators.closedWordBall`. -/
theorem closedWordBall_def (P : Group.Generators G ι) (n : ℕ) :
    P.closedWordBall n = {g : G | P.wordLength g ≤ n} := rfl

@[simp, grind =]
theorem mem_closedWordBall_iff (P : Group.Generators G ι) {n : ℕ} {g : G} :
    g ∈ P.closedWordBall n ↔ P.wordLength g ≤ n := Iff.rfl

/-- The closed word ball of radius `0` consists solely of the identity element `1`. -/
@[simp]
theorem closedWordBall_zero (P : Group.Generators G ι) :
    P.closedWordBall 0 = {1} := by ext g; simp

/-- The identity element `1 : G` lies in every closed word ball `P.closedWordBall n`. -/
theorem one_mem_closedWordBall (P : Group.Generators G ι) (n : ℕ) :
    (1 : G) ∈ P.closedWordBall n := by simp

/-- Closed word balls are monotone in the integer radius. -/
@[gcongr]
theorem closedWordBall_mono (P : Group.Generators G ι) {m n : ℕ} (hmn : m ≤ n) :
    P.closedWordBall m ⊆ P.closedWordBall n :=
  fun _ hg ↦ hg.trans hmn

/-- Closed word balls are symmetric under group inversion at the element level. -/
@[grind =]
theorem inv_mem_closedWordBall_iff (P : Group.Generators G ι) {n : ℕ} {g : G} :
    g⁻¹ ∈ P.closedWordBall n ↔ g ∈ P.closedWordBall n := by simp

/-- Pointwise group inverse fixes every closed word ball `P.closedWordBall n`. -/
@[simp]
theorem inv_closedWordBall (P : Group.Generators G ι) (n : ℕ) :
    (P.closedWordBall n)⁻¹ = P.closedWordBall n := by ext g; simp

/-- Submultiplicativity of closed word balls under pointwise set multiplication:
`P.closedWordBall m * P.closedWordBall n ⊆ P.closedWordBall (m + n)`. -/
theorem closedWordBall_mul_subset (P : Group.Generators G ι) (m n : ℕ) :
    P.closedWordBall m * P.closedWordBall n ⊆ P.closedWordBall (m + n) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact (P.wordLength_mul_le a b).trans (Nat.add_le_add ha hb)

/-- The countable union of all closed word balls `P.closedWordBall n` (`n : ℕ`) is all of `G`. -/
theorem iUnion_closedWordBall_eq_univ (P : Group.Generators G ι) :
    (⋃ n : ℕ, P.closedWordBall n) = Set.univ :=
  eq_univ_iff_forall.mpr fun g ↦
    mem_iUnion.mpr ⟨P.wordLength g, P.mem_closedWordBall_iff.mpr le_rfl⟩

/-- When the generator index type `ι` is finite, every closed word ball `P.closedWordBall n` is
finite. -/
theorem finite_closedWordBall [Finite ι] (P : Group.Generators G ι) (n : ℕ) :
    (P.closedWordBall n).Finite := by
  induction n with
  | zero =>
    rw [P.closedWordBall_zero]
    exact finite_singleton 1
  | succ n ih =>
    let step : (ι × Bool) → G → G := fun p h ↦ cond p.2 (P.val p.1) (P.val p.1)⁻¹ * h
    have hfin : (P.closedWordBall n ∪ image2 step univ (P.closedWordBall n)).Finite :=
      ih.union (finite_univ.image2 step ih)
    refine hfin.subset fun g hg ↦ ?_
    obtain ⟨l, hlen, rfl⟩ := (P.wordLength_le_iff g).mp hg
    cases l with
    | nil => exact Or.inl (by simp)
    | cons p ls =>
      obtain ⟨i, b⟩ := p
      refine Or.inr ⟨(i, b), mem_univ _, P.wordProd ls, ?_, (P.wordProd_cons i b ls).symm⟩
      exact (P.wordLength_wordProd_le ls).trans (Nat.le_of_succ_le_succ hlen)

/-- Unfolding of the distance in `P.normedGroup` as `(P.wordLength (g⁻¹ * h) : ℝ)`. -/
@[simp]
lemma dist_normedGroup_eq (P : Group.Generators G ι) (g h : G) :
    @dist G P.normedGroup.toDist g h = (P.wordLength (g⁻¹ * h) : ℝ) := rfl

/-- Unfolding of the norm in `P.normedGroup` as `(P.wordLength g : ℝ)`. -/
@[simp]
lemma norm_normedGroup_eq (P : Group.Generators G ι) (g : G) :
    @Norm.norm G P.normedGroup.toNorm g = (P.wordLength g : ℝ) := rfl

/-- For `0 ≤ r`, the metric closed ball of radius `r` centered at `1 : G` in `P.normedGroup`
coincides with `P.closedWordBall ⌊r⌋₊`. -/
theorem closedBall_normedGroup_eq_closedWordBall (P : Group.Generators G ι) {r : ℝ}
    (hr : 0 ≤ r) :
    @Metric.closedBall G P.normedGroup.toPseudoMetricSpace 1 r = P.closedWordBall ⌊r⌋₊ := by
  let _ := P.normedGroup
  ext g
  simp only [Metric.mem_closedBall, P.dist_normedGroup_eq, mul_one, P.wordLength_inv,
    mem_closedWordBall_iff, Nat.le_floor_iff hr]

/-- Left multiplication of `G` on itself is isometric with respect to the word metric induced by
`P.normedGroup`. -/
theorem isIsometricSMul_normedGroup (P : Group.Generators G ι) :
    let _ := P.normedGroup; IsIsometricSMul G G := by
  let _ := P.normedGroup
  infer_instance

/-- The metric topology on `G` induced by `P.normedGroup` is discrete. -/
theorem discreteTopology_normedGroup (P : Group.Generators G ι) :
    let _ := P.normedGroup; DiscreteTopology G := by
  let _ := P.normedGroup
  refine DiscreteTopology.of_forall_le_norm' (r := 1) zero_lt_one fun g hg ↦ ?_
  rw [P.norm_normedGroup_eq]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (P.wordLength_eq_zero_iff.not.mpr hg)

/-- When the generator index type `ι` is finite, `(G, P.normedGroup)` is a proper metric space. -/
theorem properSpace_normedGroup [Finite ι] (P : Group.Generators G ι) :
    let _ := P.normedGroup; ProperSpace G := by
  let _ := P.normedGroup
  refine ProperSpace.of_isCompact_closedBall_of_le 0 fun x r hr ↦ ?_
  have hsub : Metric.closedBall x r ⊆ (x * ·) '' P.closedWordBall ⌊r⌋₊ := by
    intro y hy
    refine ⟨x⁻¹ * y, ?_, mul_inv_cancel_left x y⟩
    rw [Metric.mem_closedBall, dist_comm, P.dist_normedGroup_eq] at hy
    exact P.mem_closedWordBall_iff.mpr ((Nat.le_floor_iff hr).mpr hy)
  exact (((P.finite_closedWordBall ⌊r⌋₊).image (x * ·)).subset hsub).isCompact

/-- Word evaluation commutes with transporting a generating family along a surjective group
homomorphism `f : G →* H`. -/
@[simp, grind =]
theorem wordProd_map (P : Group.Generators G ι) (f : G →* H) (hf : Function.Surjective f)
    (l : List (ι × Bool)) :
    (P.map f hf).wordProd l = f (P.wordProd l) := by
  induction l with
  | nil => simp
  | cons p ls ih =>
    obtain ⟨i, b⟩ := p
    rw [wordProd_cons, wordProd_cons, map_mul, ih]
    cases b <;> simp

/-- Pushing a generating family `P` forward along a surjective group homomorphism `f : G →* H`
does not increase word length: `(P.map f hf).wordLength (f g) ≤ P.wordLength g`. -/
theorem wordLength_map_le (P : Group.Generators G ι) (f : G →* H) (hf : Function.Surjective f)
    (g : G) :
    (P.map f hf).wordLength (f g) ≤ P.wordLength g := by
  obtain ⟨l, hl, rfl⟩ := P.exists_isGeodesic g
  rw [hl.eq, ← P.wordProd_map f hf l]
  exact (P.map f hf).wordLength_wordProd_le l

/-- Under a surjective group homomorphism `f : G →* H`, the image of `P.closedWordBall n` is
exactly `(P.map f hf).closedWordBall n`. -/
theorem image_closedWordBall_map (P : Group.Generators G ι) (f : G →* H)
    (hf : Function.Surjective f) (n : ℕ) :
    f '' P.closedWordBall n = (P.map f hf).closedWordBall n := by
  ext h
  refine ⟨?_, fun hh ↦ ?_⟩
  · rintro ⟨g, hg, rfl⟩
    exact (P.wordLength_map_le f hf g).trans hg
  · obtain ⟨l, hlen, rfl⟩ := ((P.map f hf).wordLength_le_iff h).mp hh
    exact ⟨P.wordProd l, (P.wordLength_wordProd_le l).trans hlen, (P.wordProd_map f hf l).symm⟩

end ClosedWordBallsAndProperness

/-! ### 4. Bi-Lipschitz and Quasi-Isometric Invariance Across Finite Generating Families -/

section InvarianceAndWitnesses

variable {G ι₁ ι₂ : Type*} [Group G]

/-- Positive integer distortion bound `max 1 (sup_{i : ι₁} P₂.wordLength (P₁.val i))` controlling
how long the generators of a finite family `P₁` are in another generating family `P₂`. -/
noncomputable def changeGenBound [Finite ι₁] (P₁ : Group.Generators G ι₁)
    (P₂ : Group.Generators G ι₂) : ℕ :=
  max 1 ((finite_range fun i ↦ P₂.wordLength (P₁.val i)).toFinset.sup id)

/-- Definitional unfolding of `Group.Generators.changeGenBound`. -/
theorem changeGenBound_def [Finite ι₁] (P₁ : Group.Generators G ι₁)
    (P₂ : Group.Generators G ι₂) :
    P₁.changeGenBound P₂ =
      max 1 ((finite_range fun i ↦ P₂.wordLength (P₁.val i)).toFinset.sup id) := rfl

/-- `P₁.changeGenBound P₂` equals `sSup ({1} ∪ Set.range fun i ↦ P₂.wordLength (P₁.val i))`. -/
theorem changeGenBound_eq_sSup [Finite ι₁] (P₁ : Group.Generators G ι₁)
    (P₂ : Group.Generators G ι₂) :
    P₁.changeGenBound P₂ = sSup ({1} ∪ Set.range fun i ↦ P₂.wordLength (P₁.val i)) := by
  let S : Set ℕ := {1} ∪ Set.range fun i ↦ P₂.wordLength (P₁.val i)
  have hS_fin : S.Finite := (finite_singleton 1).union (finite_range _)
  have hS_ne : S.Nonempty := ⟨1, Or.inl rfl⟩
  apply le_antisymm
  · refine max_le (le_csSup hS_fin.bddAbove (Or.inl rfl)) (Finset.sup_le fun k hk ↦ ?_)
    exact le_csSup hS_fin.bddAbove (Or.inr ((Finite.mem_toFinset _).mp hk))
  · refine csSup_le hS_ne ?_
    rintro k (rfl | ⟨i, rfl⟩)
    · exact le_max_left _ _
    · have hmem : P₂.wordLength (P₁.val i) ∈
          (finite_range fun j ↦ P₂.wordLength (P₁.val j)).toFinset :=
        (Finite.mem_toFinset _).mpr ⟨i, rfl⟩
      exact (Finset.le_sup (f := id) hmem).trans (le_max_right _ _)

/-- The change-of-generators constant `P₁.changeGenBound P₂` is unconditionally at least `1`. -/
theorem one_le_changeGenBound [Finite ι₁] (P₁ : Group.Generators G ι₁)
    (P₂ : Group.Generators G ι₂) : 1 ≤ P₁.changeGenBound P₂ :=
  le_max_left _ _

/-- Every generator `P₁.val i` has `P₂`-word length at most `P₁.changeGenBound P₂`. -/
theorem wordLength_val_le_changeGenBound [Finite ι₁] (P₁ : Group.Generators G ι₁)
    (P₂ : Group.Generators G ι₂) (i : ι₁) :
    P₂.wordLength (P₁.val i) ≤ P₁.changeGenBound P₂ := by
  have hmem : P₂.wordLength (P₁.val i) ∈
      (finite_range fun j ↦ P₂.wordLength (P₁.val j)).toFinset :=
    (Finite.mem_toFinset _).mpr ⟨i, rfl⟩
  exact (Finset.le_sup (f := id) hmem).trans (le_max_right _ _)

private lemma wordLength_wordProd_le_mul (P₁ : Group.Generators G ι₁)
    (P₂ : Group.Generators G ι₂) {K : ℕ} (hK : ∀ i, P₂.wordLength (P₁.val i) ≤ K)
    (l : List (ι₁ × Bool)) :
    P₂.wordLength (P₁.wordProd l) ≤ K * l.length := by
  induction l with
  | nil => simp
  | cons p ls ih =>
    obtain ⟨i, b⟩ := p
    rw [P₁.wordProd_cons, List.length_cons, Nat.mul_add, Nat.mul_one, add_comm (K * ls.length)]
    have hstep : P₂.wordLength (cond b (P₁.val i) (P₁.val i)⁻¹) ≤ K := by
      cases b <;> simp [hK i]
    exact (P₂.wordLength_mul_le _ _).trans (Nat.add_le_add hstep ih)

/-- Linear distortion bound on word length when passing from a finite generating family `P₁` to any
generating family `P₂`: `P₂.wordLength g ≤ P₁.changeGenBound P₂ * P₁.wordLength g`. -/
theorem wordLength_le_changeGenBound_mul [Finite ι₁] (P₁ : Group.Generators G ι₁)
    (P₂ : Group.Generators G ι₂) (g : G) :
    P₂.wordLength g ≤ P₁.changeGenBound P₂ * P₁.wordLength g := by
  obtain ⟨l, hl, rfl⟩ := P₁.exists_isGeodesic g
  rw [hl.eq]
  exact wordLength_wordProd_le_mul P₁ P₂ (P₁.wordLength_val_le_changeGenBound P₂) l

/-- For any two finite generating families `P₁` and `P₂` of a group `G`, there exists `K : ℝ≥0`
with `1 ≤ K` such that `id : G → G` is `(K, K)`-bi-Lipschitz from `P₁.normedGroup` to
`P₂.normedGroup`. -/
theorem exists_biLipschitzWith_id [Finite ι₁] [Finite ι₂] (P₁ : Group.Generators G ι₁)
    (P₂ : Group.Generators G ι₂) :
    ∃ K : ℝ≥0, 1 ≤ K ∧
      @BiLipschitzWith G G P₁.normedGroup.toPseudoEMetricSpace
        P₂.normedGroup.toPseudoEMetricSpace K K id := by
  let K₀ : ℕ := max (P₁.changeGenBound P₂) (P₂.changeGenBound P₁)
  have hK₀ : 1 ≤ K₀ := (P₁.one_le_changeGenBound P₂).trans (le_max_left _ _)
  refine ⟨(K₀ : ℝ≥0), by exact_mod_cast hK₀, ?_⟩
  refine (@biLipschitzWith_iff_dist G G P₁.normedGroup.toPseudoMetricSpace
    P₂.normedGroup.toPseudoMetricSpace (K₀ : ℝ≥0) (K₀ : ℝ≥0) id).mpr fun x y ↦ ?_
  simp only [id_eq, P₁.dist_normedGroup_eq, P₂.dist_normedGroup_eq, NNReal.coe_natCast]
  refine ⟨?_, ?_⟩
  · exact_mod_cast (P₂.wordLength_le_changeGenBound_mul P₁ (x⁻¹ * y)).trans
      (Nat.mul_le_mul_right _ (le_max_right _ _))
  · exact_mod_cast (P₁.wordLength_le_changeGenBound_mul P₂ (x⁻¹ * y)).trans
      (Nat.mul_le_mul_right _ (le_max_left _ _))

/-- For any two finite generating families `P₁` and `P₂` of `G`, there exists `L : ℝ` such that
`id : G → G` is an `(L, 0)`-quasi-isometry from `P₁.normedGroup` to `P₂.normedGroup`. -/
theorem exists_isQuasiIsometry_id [Finite ι₁] [Finite ι₂] (P₁ : Group.Generators G ι₁)
    (P₂ : Group.Generators G ι₂) :
    ∃ L : ℝ,
      @Metric.IsQuasiIsometry G G P₁.normedGroup.toPseudoMetricSpace
        P₂.normedGroup.toPseudoMetricSpace L 0 id := by
  obtain ⟨K, -, hK⟩ := P₁.exists_biLipschitzWith_id P₂
  have hqi := @BiLipschitzWith.isQuasiIsometricEmbedding G G
    P₁.normedGroup.toPseudoMetricSpace P₂.normedGroup.toPseudoMetricSpace K K id hK
  refine ⟨max 1 (max (K : ℝ) (K : ℝ)), ?_⟩
  refine (@Metric.isQuasiIsometry_iff G G P₁.normedGroup.toPseudoMetricSpace
    P₂.normedGroup.toPseudoMetricSpace _ 0 id).mpr ⟨hqi, fun y ↦ ⟨y, ?_⟩⟩
  let _ := P₂.normedGroup
  simp

/-- The word-metric spaces induced by any two finite generating families `P₁` and `P₂` of a group
`G` are quasi-isometric. -/
theorem isQuasiIsometric_normedGroup [Finite ι₁] [Finite ι₂] (P₁ : Group.Generators G ι₁)
    (P₂ : Group.Generators G ι₂) :
    @Metric.IsQuasiIsometric G G P₁.normedGroup.toPseudoMetricSpace
      P₂.normedGroup.toPseudoMetricSpace := by
  obtain ⟨L, hL⟩ := P₁.exists_isQuasiIsometry_id P₂
  exact @Metric.IsQuasiIsometry.isQuasiIsometric G G P₁.normedGroup.toPseudoMetricSpace
    P₂.normedGroup.toPseudoMetricSpace L 0 id hL

/-! #### Concrete `[Nontrivial]` Witnesses on `Multiplicative ℤ` -/

/-- The standard singleton generating family `Unit → Multiplicative ℤ` sending `()` to
`Multiplicative.ofAdd 1`. -/
def intStdGenerators : Group.Generators (Multiplicative ℤ) Unit where
  val _ := Multiplicative.ofAdd 1
  closure_eq_top := by
    rw [Subgroup.eq_top_iff']
    intro x
    induction x using Multiplicative.rec with
    | ofAdd z =>
      have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ Subgroup.closure (Set.range fun _ : Unit ↦
          Multiplicative.ofAdd (1 : ℤ)) := Subgroup.subset_closure ⟨(), rfl⟩
      have hz : (Multiplicative.ofAdd (1 : ℤ)) ^ z = Multiplicative.ofAdd z := by
        rw [← ofAdd_zsmul, zsmul_one, Int.cast_id]
      exact hz ▸ Subgroup.zpow_mem _ h1 z

/-- Definitional unfolding of `Group.Generators.intStdGenerators`. -/
theorem intStdGenerators_def :
    intStdGenerators.val = fun _ : Unit ↦ Multiplicative.ofAdd 1 := rfl

@[simp, grind =]
theorem intStdGenerators_val (u : Unit) :
    intStdGenerators.val u = Multiplicative.ofAdd 1 := rfl

private lemma natAbs_toAdd_wordProd_intStd_le (l : List (Unit × Bool)) :
    (Multiplicative.toAdd (intStdGenerators.wordProd l)).natAbs ≤ l.length := by
  induction l with
  | nil => simp
  | cons p ls ih =>
    obtain ⟨_, b⟩ := p
    rw [intStdGenerators.wordProd_cons, toAdd_mul, List.length_cons]
    cases b <;> simp at ih ⊢ <;> omega

/-- On `Multiplicative ℤ` with the standard generator `Multiplicative.ofAdd 1`, the word length of
`Multiplicative.ofAdd z` equals `z.natAbs`. -/
@[simp, grind =]
theorem wordLength_intStdGenerators (z : ℤ) :
    intStdGenerators.wordLength (Multiplicative.ofAdd z) = z.natAbs := by
  apply le_antisymm
  · induction z using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have hstep : intStdGenerators.wordLength (Multiplicative.ofAdd ((k : ℤ) + 1)) ≤
          intStdGenerators.wordLength (Multiplicative.ofAdd (k : ℤ)) +
            intStdGenerators.wordLength (Multiplicative.ofAdd 1) := by
        rw [ofAdd_add]
        exact intStdGenerators.wordLength_mul_le _ _
      have h1 : intStdGenerators.wordLength (Multiplicative.ofAdd 1) ≤ 1 :=
        intStdGenerators.wordLength_val_le_one ()
      omega
    | pred k ih =>
      have hsub : -(k : ℤ) - 1 = -(k : ℤ) + (-1) := by ring
      have hstep : intStdGenerators.wordLength (Multiplicative.ofAdd (-(k : ℤ) - 1)) ≤
          intStdGenerators.wordLength (Multiplicative.ofAdd (-(k : ℤ))) +
            intStdGenerators.wordLength (Multiplicative.ofAdd (-1)) := by
        rw [hsub, ofAdd_add]
        exact intStdGenerators.wordLength_mul_le _ _
      have h1 : intStdGenerators.wordLength (Multiplicative.ofAdd (-1)) ≤ 1 := by
        rw [ofAdd_neg, intStdGenerators.wordLength_inv]
        exact intStdGenerators.wordLength_val_le_one ()
      omega
  · obtain ⟨l, hl, hprod⟩ := intStdGenerators.exists_isGeodesic (Multiplicative.ofAdd z)
    have hlen : intStdGenerators.wordLength (Multiplicative.ofAdd z) = l.length := by
      rw [← hprod, hl.eq]
    rw [hlen]
    simpa [hprod] using natAbs_toAdd_wordProd_intStd_le l

/-- The two-element generating family `Bool → Multiplicative ℤ` sending `true ↦ ofAdd 2` and
`false ↦ ofAdd 3`. -/
def intTwoThreeGenerators : Group.Generators (Multiplicative ℤ) Bool where
  val b := Multiplicative.ofAdd (cond b 2 3)
  closure_eq_top := by
    rw [Subgroup.eq_top_iff']
    intro x
    let S : Set (Multiplicative ℤ) := Set.range fun b : Bool ↦ Multiplicative.ofAdd (cond b 2 3)
    have h2 : Multiplicative.ofAdd (2 : ℤ) ∈ Subgroup.closure S :=
      Subgroup.subset_closure ⟨true, rfl⟩
    have h3 : Multiplicative.ofAdd (3 : ℤ) ∈ Subgroup.closure S :=
      Subgroup.subset_closure ⟨false, rfl⟩
    have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ Subgroup.closure S := by
      have hsub : Multiplicative.ofAdd (3 : ℤ) * (Multiplicative.ofAdd (2 : ℤ))⁻¹ =
          Multiplicative.ofAdd (1 : ℤ) := by
        rw [← ofAdd_neg, ← ofAdd_add]; norm_num
      exact hsub ▸ Subgroup.mul_mem _ h3 (Subgroup.inv_mem _ h2)
    induction x using Multiplicative.rec with
    | ofAdd z =>
      have hz : (Multiplicative.ofAdd (1 : ℤ)) ^ z = Multiplicative.ofAdd z := by
        rw [← ofAdd_zsmul, zsmul_one, Int.cast_id]
      exact hz ▸ Subgroup.zpow_mem (Subgroup.closure S) h1 z

/-- Definitional unfolding of `Group.Generators.intTwoThreeGenerators`. -/
theorem intTwoThreeGenerators_def :
    intTwoThreeGenerators.val = fun b : Bool ↦ Multiplicative.ofAdd (cond b 2 3) := rfl

@[simp, grind =]
theorem intTwoThreeGenerators_val (b : Bool) :
    intTwoThreeGenerators.val b = Multiplicative.ofAdd (cond b 2 3) := rfl

/-- Relative to the generating family `{2, 3}` on `Multiplicative ℤ`, the element `ofAdd 6` has
word length `2` (via `6 = 3 + 3`, while `6 ∉ {0, ±2, ±3}`). -/
theorem wordLength_intTwoThreeGenerators_six :
    intTwoThreeGenerators.wordLength (Multiplicative.ofAdd 6) = 2 := by
  apply le_antisymm
  · have hprod : intTwoThreeGenerators.wordProd [(false, true), (false, true)] =
        Multiplicative.ofAdd 6 := by
      rw [intTwoThreeGenerators.wordProd_cons, intTwoThreeGenerators.wordProd_singleton]
      simp [← ofAdd_add]
    simpa [hprod] using intTwoThreeGenerators.wordLength_wordProd_le [(false, true), (false, true)]
  · by_contra! hlt
    have hle1 : intTwoThreeGenerators.wordLength (Multiplicative.ofAdd 6) ≤ 1 := by omega
    obtain ⟨l, hlen, hprod⟩ := (intTwoThreeGenerators.wordLength_le_iff _).mp hle1
    have h6 : Multiplicative.toAdd (intTwoThreeGenerators.wordProd l) = 6 := by
      rw [hprod, toAdd_ofAdd]
    rcases l with _ | ⟨⟨b₁, b₂⟩, _ | ⟨_, _⟩⟩
    · simp at h6
    · cases b₁ <;> cases b₂ <;> simp at h6
    · simp at hlen

/-- Generator-dependence witness: `ofAdd 6` has word length `2` over `{2, 3}` and word length `6`
over `{1}`. -/
theorem wordLength_intTwoThreeGenerators_six_ne :
    intTwoThreeGenerators.wordLength (Multiplicative.ofAdd 6) ≠
      intStdGenerators.wordLength (Multiplicative.ofAdd 6) := by
  rw [wordLength_intTwoThreeGenerators_six, wordLength_intStdGenerators]
  decide

/-- Negative connectedness witness: the Cayley graph of `Multiplicative ℤ` with respect to the
non-generating singleton `{Multiplicative.ofAdd 2}` is disconnected. -/
theorem not_connected_mulCayley_int_two :
    ¬ (SimpleGraph.mulCayley
        ({Multiplicative.ofAdd (2 : ℤ)} : Set (Multiplicative ℤ))).Connected := by
  rw [SimpleGraph.mulCayley_connected_iff]
  intro htop
  let evenSubgroup : Subgroup (Multiplicative ℤ) :=
    { carrier := {x : Multiplicative ℤ | (2 : ℤ) ∣ Multiplicative.toAdd x}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb ↦ by
        change (2 : ℤ) ∣ Multiplicative.toAdd (a * b)
        rw [toAdd_mul]
        exact dvd_add ha hb
      inv_mem' := fun {a} ha ↦ by
        change (2 : ℤ) ∣ Multiplicative.toAdd a⁻¹
        rw [toAdd_inv]
        exact dvd_neg.mpr ha }
  have hle : Subgroup.closure ({Multiplicative.ofAdd (2 : ℤ)} : Set (Multiplicative ℤ)) ≤
      evenSubgroup := by
    refine (Subgroup.closure_le evenSubgroup).mpr fun x hx ↦ ?_
    rw [mem_singleton_iff] at hx
    exact hx ▸ dvd_refl 2
  have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ evenSubgroup :=
    hle (htop ▸ Subgroup.mem_top _)
  change (2 : ℤ) ∣ 1 at h1
  omega

end InvarianceAndWitnesses

end Group.Generators

end
