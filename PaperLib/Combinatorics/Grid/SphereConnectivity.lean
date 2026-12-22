module

public import PaperLib.Combinatorics.Grid.IntLattice
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.SetTheory.Cardinal.NatCard

/-!
# $2$-Vertex-Connectivity and Menger Disjoint Paths on $\ell_\infty$-Spheres in $\mathbb{Z}^d$

This module proves that for every dimension $d \ge 2$, center $c \in \mathbb{Z}^d$, and radius
$r \ge 1$, the subgraph of `SimpleGraph.intLatticeGraph` induced on the $\ell_\infty$-sphere
`Combinatorics.Grid.intLInfSphere` $c\;r$ is $2$-vertex-connected
(`SimpleGraph.IsVertexConnected ... 2`), and deduces via Menger's set-to-set theorem that any two
subsets $A, B \subseteq S^\infty_r(c)$ of cardinality at least $2$ are linked by $2$ pairwise
vertex-disjoint simple paths inside $S^\infty_r(c)$.

## Main declarations

- `Combinatorics.Grid.intLInfFacet`, `Combinatorics.Grid.intLInfSphere_eq_biUnion_intLInfFacet`:
  the facets $F_{i, \pm}(c, r) = \{x \in B^\infty_r(c) \mid x_i = c_i \pm r\}$ and the union
  decomposition of $S^\infty_r(c)$ for $d > 0$.
- `Combinatorics.Grid.intLInfSphereTranslateEquiv`,
  `Combinatorics.Grid.intLInfSphereTranslateIso`: translation equivalence and graph isomorphism
  identifying the induced subgraph on $S^\infty_r(0)$ with the induced subgraph on $S^\infty_r(c)$.
- `Combinatorics.Grid.isVertexConnected_two_induce_intLInfSphere_zero`,
  `Combinatorics.Grid.isVertexConnected_two_induce_intLInfSphere`: for $d \ge 2$ and $r \ge 1$,
  the induced subgraph `(intLatticeGraph d).induce (intLInfSphere c r : Set (Fin d → ℤ))` is
  $2$-vertex-connected (`SimpleGraph.IsVertexConnected ... 2`).
- `Combinatorics.Grid.exists_paths_induce_intLInfSphere`,
  `Combinatorics.Grid.exists_two_vertexDisjoint_paths_intLInfSphere`: Menger's $2$-disjoint-path
  consequences on $S^\infty_r(c)$ in both induced-subgraph family and ambient
  `(intLatticeGraph d).Walk` forms.
-/

@[expose] public section

section IntLInfFacetsAndTranslation

open SimpleGraph

namespace Combinatorics.Grid

/-- The facet $F_{i, \pm}(c, r) = \{x \in B^\infty_r(c) \mid x_i = c_i \pm r\}$ of the
$\ell_\infty$-sphere $S^\infty_r(c)$ in direction $i : \mathrm{Fin}\,d$ with sign `pos : Bool`
(`true` for $+r$, `false` for $-r$). -/
def intLInfFacet {d : ℕ} (c : Fin d → ℤ) (r : ℕ) (i : Fin d) (pos : Bool) :
    Finset (Fin d → ℤ) :=
  (intLInfBall c r).filter fun x ↦ x i = c i + if pos then (r : ℤ) else -(r : ℤ)

/-- Definitional unfolding of `Combinatorics.Grid.intLInfFacet`. -/
lemma intLInfFacet_def {d : ℕ} (c : Fin d → ℤ) (r : ℕ) (i : Fin d) (pos : Bool) :
    intLInfFacet c r i pos =
      (intLInfBall c r).filter fun x ↦ x i = c i + if pos then (r : ℤ) else -(r : ℤ) := rfl

/-- Membership characterization for `Combinatorics.Grid.intLInfFacet`: $x \in F_{i, \pm}(c, r)$
if and only if $\|c - x\|_\infty \le r$ and $x_i = c_i \pm r$. -/
@[simp, grind =]
lemma mem_intLInfFacet {d : ℕ} {c x : Fin d → ℤ} {r : ℕ} {i : Fin d} {pos : Bool} :
    x ∈ intLInfFacet c r i pos ↔
      intLInfDist c x ≤ r ∧ x i = c i + if pos then (r : ℤ) else -(r : ℤ) := by
  rw [intLInfFacet_def, Finset.mem_filter, mem_intLInfBall]

/-- Every facet $F_{i, \pm}(c, r)$ is contained in the $\ell_\infty$-sphere $S^\infty_r(c)$. -/
lemma intLInfFacet_subset_intLInfSphere {d : ℕ} (c : Fin d → ℤ) (r : ℕ) (i : Fin d) (pos : Bool) :
    intLInfFacet c r i pos ⊆ intLInfSphere c r := by
  intro x hx
  rw [mem_intLInfFacet] at hx
  rw [mem_intLInfSphere]
  apply le_antisymm hx.1
  have hle := natAbs_le_intLInfNorm (c - x) i
  have hcoord : (c i - x i).natAbs = r := by
    rw [hx.2]
    cases pos <;> simp
  simpa [intLInfDist_def, hcoord] using hle

/-- For $d > 0$, every vertex of $S^\infty_r(c)$ lies in at least one facet $F_{i, \pm}(c, r)$. -/
lemma exists_mem_intLInfFacet_of_mem_intLInfSphere {d : ℕ} (hd : 0 < d) {c x : Fin d → ℤ} {r : ℕ}
    (hx : x ∈ intLInfSphere c r) :
    ∃ (i : Fin d) (pos : Bool), x ∈ intLInfFacet c r i pos := by
  rw [mem_intLInfSphere] at hx
  obtain ⟨i, hi⟩ := exists_natAbs_eq_intLInfNorm hd (c - x)
  rw [← intLInfDist_def, hx, Pi.sub_apply] at hi
  have hcases : x i = c i + (r : ℤ) ∨ x i = c i - (r : ℤ) := by omega
  rcases hcases with hp | hn
  · exact ⟨i, true, mem_intLInfFacet.mpr ⟨hx.le, by simpa using hp⟩⟩
  · exact ⟨i, false, mem_intLInfFacet.mpr ⟨hx.le, by simpa [sub_eq_add_neg] using hn⟩⟩

/-- For $d > 0$, the $\ell_\infty$-sphere $S^\infty_r(c)$ equals the union of its $2d$ facets
$F_{i, +}(c, r)$ and $F_{i, -}(c, r)$ over all coordinates $i : \mathrm{Fin}\,d$. -/
theorem intLInfSphere_eq_biUnion_intLInfFacet {d : ℕ} (hd : 0 < d) (c : Fin d → ℤ) (r : ℕ) :
    intLInfSphere c r =
      Finset.univ.biUnion fun i : Fin d ↦
        intLInfFacet c r i true ∪ intLInfFacet c r i false := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · intro hx
    obtain ⟨i, pos, hmem⟩ := exists_mem_intLInfFacet_of_mem_intLInfSphere hd hx
    cases pos
    · exact ⟨i, Or.inr hmem⟩
    · exact ⟨i, Or.inl hmem⟩
  · rintro ⟨i, hmem | hmem⟩
    · exact intLInfFacet_subset_intLInfSphere c r i true hmem
    · exact intLInfFacet_subset_intLInfSphere c r i false hmem

/-- Canonical translation bijection from $S^\infty_r(0)$ to $S^\infty_r(c)$ given by
$x \mapsto c + x$. -/
def intLInfSphereTranslateEquiv {d : ℕ} (c : Fin d → ℤ) (r : ℕ) :
    {x : Fin d → ℤ // x ∈ intLInfSphere (0 : Fin d → ℤ) r} ≃
      {x : Fin d → ℤ // x ∈ intLInfSphere c r} where
  toFun x := ⟨c + x.val, by
    have hx := mem_intLInfSphere.mp x.property
    rw [mem_intLInfSphere]
    simpa [intLInfDist_def] using hx⟩
  invFun y := ⟨y.val - c, by
    have hy := mem_intLInfSphere.mp y.property
    rw [mem_intLInfSphere, intLInfDist_zero_left, ← intLInfNorm_neg, neg_sub]
    exact hy⟩
  left_inv x := Subtype.ext (add_sub_cancel_left c x.val)
  right_inv y := Subtype.ext (add_sub_cancel c y.val)

/-- Forward action of `Combinatorics.Grid.intLInfSphereTranslateEquiv` on lattice coordinates:
$x \mapsto c + x$. -/
@[simp, grind =]
lemma intLInfSphereTranslateEquiv_apply_coe {d : ℕ} (c : Fin d → ℤ) (r : ℕ)
    (x : {x : Fin d → ℤ // x ∈ intLInfSphere (0 : Fin d → ℤ) r}) :
    (intLInfSphereTranslateEquiv c r x).val = c + x.val := rfl

/-- Inverse action of `Combinatorics.Grid.intLInfSphereTranslateEquiv` on lattice coordinates:
$y \mapsto y - c$. -/
@[simp, grind =]
lemma intLInfSphereTranslateEquiv_symm_apply_coe {d : ℕ} (c : Fin d → ℤ) (r : ℕ)
    (y : {x : Fin d → ℤ // x ∈ intLInfSphere c r}) :
    ((intLInfSphereTranslateEquiv c r).symm y).val = y.val - c := rfl

/-- Translating $S^\infty_r(0)$ by $0$ yields the identity equivalence. -/
@[simp]
lemma intLInfSphereTranslateEquiv_zero {d : ℕ} (r : ℕ) :
    intLInfSphereTranslateEquiv (0 : Fin d → ℤ) r = Equiv.refl _ := by
  ext x; simp

/-- Canonical translation graph isomorphism between the subgraphs of `SimpleGraph.intLatticeGraph`
induced on $S^\infty_r(0)$ and on $S^\infty_r(c)$. -/
def intLInfSphereTranslateIso {d : ℕ} (c : Fin d → ℤ) (r : ℕ) :
    (intLatticeGraph d).induce (intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ)) ≃g
      (intLatticeGraph d).induce (intLInfSphere c r : Set (Fin d → ℤ)) where
  toEquiv := intLInfSphereTranslateEquiv c r
  map_rel_iff' := by
    simp only [induce_adj, SetLike.coe_sort_coe, intLInfSphereTranslateEquiv_apply_coe,
      intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_add_left, implies_true]

/-- The underlying equivalence of `Combinatorics.Grid.intLInfSphereTranslateIso` is
`Combinatorics.Grid.intLInfSphereTranslateEquiv`. -/
@[simp, grind =]
lemma intLInfSphereTranslateIso_toEquiv {d : ℕ} (c : Fin d → ℤ) (r : ℕ) :
    (intLInfSphereTranslateIso c r).toEquiv = intLInfSphereTranslateEquiv c r := rfl

/-- Applying `Combinatorics.Grid.intLInfSphereTranslateIso` agrees with
`Combinatorics.Grid.intLInfSphereTranslateEquiv` (written with `SetLike.coe_sort_coe`-normalized
carrier types so `simp` reduces `(intLInfSphereTranslateIso c r x).1` to `c + x.1`). -/
@[simp, grind =]
lemma intLInfSphereTranslateIso_apply {d : ℕ} (c : Fin d → ℤ) (r : ℕ)
    (x : ↥(intLInfSphere (0 : Fin d → ℤ) r)) :
    @DFunLike.coe
      (@SimpleGraph.Iso ↥(intLInfSphere (0 : Fin d → ℤ) r) ↥(intLInfSphere c r)
        ((intLatticeGraph d).induce (intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ)))
        ((intLatticeGraph d).induce (intLInfSphere c r : Set (Fin d → ℤ))))
      ↥(intLInfSphere (0 : Fin d → ℤ) r)
      (fun _ ↦ ↥(intLInfSphere c r))
      RelIso.instFunLike (intLInfSphereTranslateIso c r) x =
      intLInfSphereTranslateEquiv c r x := rfl

/-- Applying `(Combinatorics.Grid.intLInfSphereTranslateIso c r).symm` agrees with
`(Combinatorics.Grid.intLInfSphereTranslateEquiv c r).symm`. -/
@[simp, grind =]
lemma intLInfSphereTranslateIso_symm_apply {d : ℕ} (c : Fin d → ℤ) (r : ℕ)
    (y : ↥(intLInfSphere c r)) :
    @DFunLike.coe
      (@SimpleGraph.Iso ↥(intLInfSphere c r) ↥(intLInfSphere (0 : Fin d → ℤ) r)
        ((intLatticeGraph d).induce (intLInfSphere c r : Set (Fin d → ℤ)))
        ((intLatticeGraph d).induce (intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ))))
      ↥(intLInfSphere c r)
      (fun _ ↦ ↥(intLInfSphere (0 : Fin d → ℤ) r))
      RelIso.instFunLike (intLInfSphereTranslateIso c r).symm y =
      (intLInfSphereTranslateEquiv c r).symm y := rfl

/-- Translating the induced subgraph on $S^\infty_r(0)$ by $0$ yields the identity graph
isomorphism. -/
@[simp]
lemma intLInfSphereTranslateIso_zero {d : ℕ} (r : ℕ) :
    intLInfSphereTranslateIso (0 : Fin d → ℤ) r = Iso.refl := by
  ext x; simp

end Combinatorics.Grid

end IntLInfFacetsAndTranslation

section IntLInfFacetRouting

open SimpleGraph

namespace Combinatorics.Grid

/-- Moving a single coordinate $j$ monotonically from $x_j$ to $t$ inside a subset $U \subseteq
\mathbb{Z}^d$ defines a walk in `(intLatticeGraph d).induce U`. -/
private lemma reachable_induce_update_of_mem_Icc {d : ℕ} {U : Set (Fin d → ℤ)}
    (j : Fin d) {x : Fin d → ℤ} {t : ℤ}
    (hmem : ∀ m : ℤ, min (x j) t ≤ m → m ≤ max (x j) t → Function.update x j m ∈ U)
    (hxU : x ∈ U) (htU : Function.update x j t ∈ U) :
    ((intLatticeGraph d).induce U).Reachable ⟨x, hxU⟩ ⟨Function.update x j t, htU⟩ := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (t - x j).natAbs = n := ⟨(t - x j).natAbs, rfl⟩
  induction n generalizing x with
  | zero =>
    have hxt : x j = t := by omega
    have hEq : (⟨Function.update x j t, htU⟩ : U) = ⟨x, hxU⟩ := by
      ext k; by_cases hk : k = j <;> simp [hk, hxt]
    rw [hEq]
  | succ n ih =>
    let step : ℤ := if x j ≤ t then 1 else -1
    let x' : Fin d → ℤ := Function.update x j (x j + step)
    have hx'_min : min (x j) t ≤ x j + step := by
      dsimp only [step]; split_ifs <;> omega
    have hx'_max : x j + step ≤ max (x j) t := by
      dsimp only [step]; split_ifs <;> omega
    have hx'U : x' ∈ U := hmem (x j + step) hx'_min hx'_max
    have hadj : ((intLatticeGraph d).induce U).Adj ⟨x, hxU⟩ ⟨x', hx'U⟩ := by
      rw [comap_adj, Function.Embedding.coe_subtype, intLatticeGraph_adj_iff_exists_unique_coord]
      refine ⟨j, fun k hk ↦ ?_, ?_⟩
      · simp [x', hk]
      · simp only [x', Function.update_self, step, ← Int.natCast_natAbs]
        split_ifs <;> omega
    have hmem' : ∀ m : ℤ, min (x' j) t ≤ m → m ≤ max (x' j) t → Function.update x' j m ∈ U := by
      intro m hm1 hm2
      rw [Function.update_idem]
      have hxj : x' j = x j + step := Function.update_self j (x j + step) x
      rw [hxj] at hm1 hm2
      exact hmem m (by dsimp only [step] at hm1; split_ifs at hm1 <;> omega)
        (by dsimp only [step] at hm2; split_ifs at hm2 <;> omega)
    have hn' : (t - x' j).natAbs = n := by
      have hxj : x' j = x j + step := Function.update_self j (x j + step) x
      rw [hxj]
      dsimp only [step]
      split_ifs <;> omega
    have hupd : Function.update x' j t = Function.update x j t := Function.update_idem _ _ _
    have hreach := ih hmem' hx'U (hupd ▸ htU) hn'
    have hEq : (⟨Function.update x' j t, hupd ▸ htU⟩ : U) = ⟨Function.update x j t, htU⟩ :=
      Subtype.ext hupd
    rw [hEq] at hreach
    exact hadj.reachable.trans hreach

/-- Updating coordinate $j \ne i$ of a vertex $x \in F_{i, \mathrm{pos}}(0, r)$ by any $m \in
[-r, r]$ keeps the vertex in $F_{i, \mathrm{pos}}(0, r)$. -/
private lemma update_mem_intLInfFacet_zero {d r : ℕ} {i j : Fin d} (hij : j ≠ i) {pos : Bool}
    {x : Fin d → ℤ} (hx : x ∈ intLInfFacet 0 r i pos) {m : ℤ}
    (hm1 : -(r : ℤ) ≤ m) (hm2 : m ≤ (r : ℤ)) :
    Function.update x j m ∈ intLInfFacet 0 r i pos := by
  rw [mem_intLInfFacet] at hx ⊢
  refine ⟨?_, ?_⟩
  · rw [intLInfDist_zero_left, intLInfNorm_le_iff]
    intro k
    by_cases hkj : k = j
    · subst hkj; simp only [Function.update_self]; omega
    · rw [Function.update_of_ne hkj]
      exact (intLInfNorm_le_iff.mp (intLInfDist_zero_left x ▸ hx.1)) k
  · rw [Function.update_of_ne hij.symm]
    exact hx.2

/-- Moving coordinate $j \ne i$ of $x \in F_{i, \mathrm{pos}}(0, r) \setminus \{z\}$ monotonically
to its facet endpoint $\pm r$ stays inside $S^\infty_r(0) \setminus \{z\}$ whenever every
intermediate coordinate value avoids $z_j$ (or differs from $z$ in another coordinate). -/
private lemma reachable_ridge_endpoint_zero {d r : ℕ} {i j : Fin d} (hij : j ≠ i) {pos : Bool}
    (s : Bool) {z x : Fin d → ℤ} (hx : x ∈ intLInfFacet 0 r i pos)
    (hxU : x ∈ (intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ)) \ {z})
    (havoid : ∀ m : ℤ,
      min (x j) (if s then (r : ℤ) else -(r : ℤ)) ≤ m →
      m ≤ max (x j) (if s then (r : ℤ) else -(r : ℤ)) →
      Function.update x j m ≠ z) :
    let c := Function.update x j (if s then (r : ℤ) else -(r : ℤ))
    ∃ hcU : c ∈ (intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ)) \ {z},
      c ∈ intLInfFacet 0 r i pos ∧ c ∈ intLInfFacet 0 r j s ∧
      ((intLatticeGraph d).induce
        ((intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ)) \ {z})).Reachable
        ⟨x, hxU⟩ ⟨c, hcU⟩ := by
  intro c
  let t : ℤ := if s then (r : ℤ) else -(r : ℤ)
  have hxj_le : (x j).natAbs ≤ r :=
    (intLInfNorm_le_iff.mp (intLInfDist_zero_left x ▸ (mem_intLInfFacet.mp hx).1)) j
  have ht_min : -(r : ℤ) ≤ t := by dsimp only [t]; cases s <;> simp
  have ht_max : t ≤ (r : ℤ) := by dsimp only [t]; cases s <;> simp
  have hcF : c ∈ intLInfFacet 0 r i pos :=
    update_mem_intLInfFacet_zero hij hx ht_min ht_max
  have hcFj : c ∈ intLInfFacet 0 r j s :=
    mem_intLInfFacet.mpr ⟨(mem_intLInfFacet.mp hcF).1, by simp [c]⟩
  have hcU : c ∈ (intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ)) \ {z} :=
    ⟨intLInfFacet_subset_intLInfSphere 0 r i pos hcF,
      havoid t (min_le_right (x j) t) (le_max_right (x j) t)⟩
  refine ⟨hcU, hcF, hcFj, reachable_induce_update_of_mem_Icc j (fun m hm1 hm2 ↦ ?_) hxU hcU⟩
  rw [min_le_iff] at hm1
  rw [le_max_iff] at hm2
  have hmF : Function.update x j m ∈ intLInfFacet 0 r i pos :=
    update_mem_intLInfFacet_zero hij hx (by omega) (by omega)
  exact ⟨intLInfFacet_subset_intLInfSphere 0 r i pos hmF, havoid m (by omega) (by omega)⟩

/-- Every vertex $x \in F_{i, \mathrm{pos}}(0, r) \setminus \{z\}$ ($j \ne i$) can move along
coordinate $j$ inside $S^\infty_r(0) \setminus \{z\}$ to one of the two ridge-intersection facets
$F_{j, +}(0, r)$ or $F_{j, -}(0, r)$. -/
private lemma exists_reachable_mem_other_facet {d r : ℕ} {i j : Fin d} (hij : j ≠ i) {pos : Bool}
    {z x : Fin d → ℤ} (hx : x ∈ intLInfFacet 0 r i pos)
    (hxU : x ∈ (intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ)) \ {z}) :
    ∃ (s : Bool) (c : Fin d → ℤ)
      (hcU : c ∈ (intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ)) \ {z}),
      c ∈ intLInfFacet 0 r i pos ∧ c ∈ intLInfFacet 0 r j s ∧
      ((intLatticeGraph d).induce
        ((intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ)) \ {z})).Reachable
        ⟨x, hxU⟩ ⟨c, hcU⟩ := by
  have hxz : x ≠ z := hxU.2
  have hxj_le : (x j).natAbs ≤ r :=
    (intLInfNorm_le_iff.mp (intLInfDist_zero_left x ▸ (mem_intLInfFacet.mp hx).1)) j
  by_cases hdiff : ∃ k ≠ j, x k ≠ z k
  · obtain ⟨hcU, hcF, hcFj, hreach⟩ := reachable_ridge_endpoint_zero hij true hx hxU
      fun m _ _ hEq ↦ by
        obtain ⟨k, hkj, hne⟩ := hdiff
        have hk := congr_fun hEq k
        rw [Function.update_of_ne hkj] at hk
        exact hne hk
    exact ⟨true, _, hcU, hcF, hcFj, hreach⟩
  · push Not at hdiff
    have hxj_ne : x j ≠ z j := fun hEq ↦
      hxz (funext fun k ↦ if hkj : k = j then hkj ▸ hEq else hdiff k hkj)
    by_cases hlt : z j < x j
    · obtain ⟨hcU, hcF, hcFj, hreach⟩ := reachable_ridge_endpoint_zero hij true hx hxU
        fun m hm1 _ hEq ↦ by
          have hj := congr_fun hEq j
          simp only [Function.update_self, ↓reduceIte] at hj hm1
          have hxj_max : x j ≤ (r : ℤ) := by omega
          rw [min_eq_left hxj_max] at hm1
          omega
      exact ⟨true, _, hcU, hcF, hcFj, hreach⟩
    · have hgt : x j < z j := lt_of_le_of_ne (not_lt.mp hlt) hxj_ne
      obtain ⟨hcU, hcF, hcFj, hreach⟩ := reachable_ridge_endpoint_zero hij false hx hxU
        fun m _ hm2 hEq ↦ by
          have hj := congr_fun hEq j
          simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte] at hj hm2
          have hxj_min : -(r : ℤ) ≤ x j := by omega
          rw [max_eq_left hxj_min] at hm2
          omega
      exact ⟨false, _, hcU, hcF, hcFj, hreach⟩

/-- Coordinatewise box routing inside a single facet $F_{i, \mathrm{pos}}(0, r)$ when $z \notin
F_{i, \mathrm{pos}}(0, r)$: any vertex $x \in F_{i, \mathrm{pos}}(0, r)$ is reachable in
$S^\infty_r(0) \setminus \{z\}$ from the axis center $(0, \dots, \pm r, \dots, 0)$ of that facet. -/
private lemma reachable_facet_axis_of_notMem_facet {d r : ℕ}
    {i : Fin d} {pos : Bool} {z : Fin d → ℤ} (hz : z ∉ intLInfFacet 0 r i pos)
    {x : Fin d → ℤ} (hx : x ∈ intLInfFacet 0 r i pos)
    (hxU : x ∈ (intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ)) \ {z}) :
    let e := intAxisPoint d i (if pos then (r : ℤ) else -(r : ℤ))
    ∃ heU : e ∈ (intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ)) \ {z},
      ((intLatticeGraph d).induce
        ((intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ)) \ {z})).Reachable
        ⟨x, hxU⟩ ⟨e, heU⟩ := by
  intro e
  let U : Set (Fin d → ℤ) := (intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ)) \ {z}
  have heF : e ∈ intLInfFacet 0 r i pos := by
    rw [mem_intLInfFacet, intLInfDist_zero_left]
    refine ⟨?_, by simp [e]⟩
    simp only [e, intLInfNorm_intAxisPoint]
    cases pos <;> simp
  have heU : e ∈ U := ⟨intLInfFacet_subset_intLInfSphere 0 r i pos heF,
    fun hEq ↦ hz (hEq ▸ heF)⟩
  refine ⟨heU, ?_⟩
  let bad : (Fin d → ℤ) → Finset (Fin d) :=
    fun y ↦ Finset.univ.filter fun k ↦ k ≠ i ∧ y k ≠ 0
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (bad x).card = n := ⟨(bad x).card, rfl⟩
  induction n generalizing x with
  | zero =>
    have hall : ∀ k : Fin d, k ≠ i → x k = 0 := by
      intro k hki
      by_contra hxk
      have hmem : k ∈ bad x := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki, hxk⟩
      have hpos : 0 < (bad x).card := Finset.card_pos.mpr ⟨k, hmem⟩
      omega
    have hxe : x = e := by
      ext k
      by_cases hki : k = i
      · subst hki
        have hxi := (mem_intLInfFacet.mp hx).2
        simp [e, hxi]
      · simp [e, hki, hall k hki]
    have hEq : (⟨x, hxU⟩ : U) = ⟨e, heU⟩ := Subtype.ext hxe
    rw [hEq]
  | succ n ih =>
    have hne_bad : (bad x).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j, hj_mem⟩ := hne_bad
    obtain ⟨_, hji, _⟩ := Finset.mem_filter.mp hj_mem
    let x' : Fin d → ℤ := Function.update x j 0
    have hx'F : x' ∈ intLInfFacet 0 r i pos :=
      update_mem_intLInfFacet_zero hji hx (by omega) (by omega)
    have hx'U : x' ∈ U := ⟨intLInfFacet_subset_intLInfSphere 0 r i pos hx'F,
      fun hEq ↦ hz (hEq ▸ hx'F)⟩
    have hstep : ((intLatticeGraph d).induce U).Reachable ⟨x, hxU⟩ ⟨x', hx'U⟩ := by
      refine reachable_induce_update_of_mem_Icc j (fun m hm1 hm2 ↦ ?_) hxU hx'U
      have hxj_le : (x j).natAbs ≤ r :=
        (intLInfNorm_le_iff.mp (intLInfDist_zero_left x ▸ (mem_intLInfFacet.mp hx).1)) j
      rw [min_le_iff] at hm1
      rw [le_max_iff] at hm2
      have hm_lo : -(r : ℤ) ≤ m := by omega
      have hm_hi : m ≤ (r : ℤ) := by omega
      have hmF := update_mem_intLInfFacet_zero hji hx hm_lo hm_hi
      exact ⟨intLInfFacet_subset_intLInfSphere 0 r i pos hmF, fun hEq ↦ hz (hEq ▸ hmF)⟩
    have hbad_eq : bad x' = (bad x).erase j := by
      ext k
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hkj : k = j
      · subst hkj; simp [x']
      · simp [x', hkj]
    have hcard' : (bad x').card = n := by
      rw [hbad_eq, Finset.card_erase_of_mem hj_mem]
      omega
    exact hstep.trans (ih hx'F hx'U hcard')

end Combinatorics.Grid

end IntLInfFacetRouting

section IntLInfCleanFacetConnectivity

open SimpleGraph

namespace Combinatorics.Grid

/-- Any two clean facets $F_{i, s_1}(0, r)$ and $F_{j, s_2}(0, r)$ with $i \ne j$ and $z$ in
neither facet share a ridge corner and hence all their vertices are mutually reachable in
$S^\infty_r(0) \setminus \{z\}$. -/
private lemma reachable_clean_facets_ne {d r : ℕ}
    {i j : Fin d} (hij : i ≠ j) {s₁ s₂ : Bool} {z : Fin d → ℤ}
    (hz₁ : z ∉ intLInfFacet 0 r i s₁) (hz₂ : z ∉ intLInfFacet 0 r j s₂)
    {x y : Fin d → ℤ} (hx : x ∈ intLInfFacet 0 r i s₁) (hy : y ∈ intLInfFacet 0 r j s₂)
    (hxU : x ∈ (intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ)) \ {z})
    (hyU : y ∈ (intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ)) \ {z}) :
    ((intLatticeGraph d).induce
      ((intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ)) \ {z})).Reachable
      ⟨x, hxU⟩ ⟨y, hyU⟩ := by
  let corner : Fin d → ℤ :=
    Function.update (intAxisPoint d i (if s₁ then (r : ℤ) else -(r : ℤ)))
      j (if s₂ then (r : ℤ) else -(r : ℤ))
  have hc₁ : corner ∈ intLInfFacet 0 r i s₁ := by
    have he₁ : intAxisPoint d i (if s₁ then (r : ℤ) else -(r : ℤ)) ∈ intLInfFacet 0 r i s₁ := by
      rw [mem_intLInfFacet, intLInfDist_zero_left]
      refine ⟨?_, by simp⟩
      rw [intLInfNorm_intAxisPoint]; cases s₁ <;> simp
    exact update_mem_intLInfFacet_zero hij.symm he₁
      (by cases s₂ <;> simp) (by cases s₂ <;> simp)
  have hc₂ : corner ∈ intLInfFacet 0 r j s₂ := by
    rw [mem_intLInfFacet]
    exact ⟨(mem_intLInfFacet.mp hc₁).1, by simp [corner]⟩
  have hcU : corner ∈ (intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ)) \ {z} :=
    ⟨intLInfFacet_subset_intLInfSphere 0 r i s₁ hc₁, fun hEq ↦ hz₁ (hEq ▸ hc₁)⟩
  obtain ⟨_, hrx⟩ := reachable_facet_axis_of_notMem_facet hz₁ hx hxU
  obtain ⟨_, hrc₁⟩ := reachable_facet_axis_of_notMem_facet hz₁ hc₁ hcU
  obtain ⟨_, hry⟩ := reachable_facet_axis_of_notMem_facet hz₂ hy hyU
  obtain ⟨_, hrc₂⟩ := reachable_facet_axis_of_notMem_facet hz₂ hc₂ hcU
  exact hrx.trans (hrc₁.symm.trans (hrc₂.trans hry.symm))

/-- For $r \ge 1$, the two opposite facets $F_{i, \mathrm{true}}(0, r)$ and
$F_{i, \mathrm{false}}(0, r)$ are disjoint. -/
private lemma disjoint_intLInfFacet_opposite {d r : ℕ} (hr : 1 ≤ r) (i : Fin d) :
    Disjoint (intLInfFacet (0 : Fin d → ℤ) r i true) (intLInfFacet 0 r i false) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have h1 := (mem_intLInfFacet.mp hx₁).2
  have h2 := (mem_intLInfFacet.mp hx₂).2
  simp only [Pi.zero_apply, zero_add, ↓reduceIte, Bool.false_eq_true] at h1 h2
  omega

/-- Every vertex $x \in S^\infty_r(0) \setminus \{z\}$ ($d \ge 2$, $r \ge 1$) is reachable in
$S^\infty_r(0) \setminus \{z\}$ from a vertex lying in a facet $F_{k, s}(0, r)$ that does not
contain $z$. -/
private lemma exists_reachable_clean_facet {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    (z : Fin d → ℤ) {x : Fin d → ℤ}
    (hxU : x ∈ (intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ)) \ {z}) :
    ∃ (k : Fin d) (s : Bool) (w : Fin d → ℤ)
      (hwU : w ∈ (intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ)) \ {z}),
      z ∉ intLInfFacet 0 r k s ∧ w ∈ intLInfFacet 0 r k s ∧
      ((intLatticeGraph d).induce
        ((intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ)) \ {z})).Reachable
        ⟨x, hxU⟩ ⟨w, hwU⟩ := by
  obtain ⟨i, pos, hxi⟩ := exists_mem_intLInfFacet_of_mem_intLInfSphere (by omega) hxU.1
  by_cases hzi : z ∉ intLInfFacet 0 r i pos
  · exact ⟨i, pos, x, hxU, hzi, hxi, Reachable.rfl⟩
  · push Not at hzi
    let j : Fin d := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hij : j ≠ i := by
      dsimp only [j]
      split_ifs with hi0
      · intro hEq; have hval : (1 : ℕ) = i.val := congrArg Fin.val hEq; omega
      · intro hEq; exact hi0 (congrArg Fin.val hEq).symm
    obtain ⟨s, c, hcU, hci, hcj, hxc⟩ := exists_reachable_mem_other_facet hij hxi hxU
    by_cases hzj : z ∉ intLInfFacet 0 r j s
    · exact ⟨j, s, c, hcU, hzj, hcj, hxc⟩
    · push Not at hzj
      have hci_eq_zi : c i = z i := by
        rw [(mem_intLInfFacet.mp hci).2, (mem_intLInfFacet.mp hzi).2]
      have hdiff_i : ∃ k ≠ i, c k ≠ z k := by
        by_contra hall
        push Not at hall
        exact hcU.2 (funext fun k ↦ if hki : k = i then hki ▸ hci_eq_zi else hall k hki)
      obtain ⟨hc'U, hc'j, hc'i, hcc'⟩ := reachable_ridge_endpoint_zero hij.symm (!pos) hcj hcU
        fun m _ _ hEq ↦ by
          obtain ⟨k, hki, hne⟩ := hdiff_i
          have hk := congr_fun hEq k
          rw [Function.update_of_ne hki] at hk
          exact hne hk
      have hzi_opp : z ∉ intLInfFacet 0 r i (!pos) := by
        cases hpos : pos
        · rw [hpos] at hzi
          exact Finset.disjoint_right.mp (disjoint_intLInfFacet_opposite hr i) hzi
        · rw [hpos] at hzi
          exact Finset.disjoint_left.mp (disjoint_intLInfFacet_opposite hr i) hzi
      exact ⟨i, !pos, _, hc'U, hzi_opp, hc'i, hxc.trans hcc'⟩

/-- Deleting any single vertex $z \in \mathbb{Z}^d$ from $S^\infty_r(0)$ ($d \ge 2$, $r \ge 1$)
leaves a connected induced subgraph of `SimpleGraph.intLatticeGraph`. -/
private lemma connected_induce_intLInfSphere_zero_sdiff_singleton {d r : ℕ}
    (hd : 2 ≤ d) (hr : 1 ≤ r) (z : Fin d → ℤ) :
    ((intLatticeGraph d).induce
      ((intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ)) \ {z})).Connected := by
  let U : Set (Fin d → ℤ) := (intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ)) \ {z}
  let i₀ : Fin d := ⟨0, by omega⟩
  have hnonempty : Nonempty U := by
    let p₁ : Fin d → ℤ := intAxisPoint d i₀ (r : ℤ)
    let p₂ : Fin d → ℤ := -intAxisPoint d i₀ (r : ℤ)
    have hp₁ : p₁ ∈ intLInfSphere 0 r := intAxisPoint_mem_intLInfSphere d i₀ r
    have hp₂ : p₂ ∈ intLInfSphere 0 r := neg_intAxisPoint_mem_intLInfSphere d i₀ r
    have hne : p₁ ≠ p₂ := by
      intro hEq
      have h0 := congr_fun hEq i₀
      simp only [p₁, p₂, Pi.neg_apply, intAxisPoint_apply_self] at h0
      omega
    by_cases hzp₁ : p₁ = z
    · exact ⟨⟨p₂, hp₂, fun hzp₂ ↦ hne (hzp₁.trans hzp₂.symm)⟩⟩
    · exact ⟨⟨p₁, hp₁, hzp₁⟩⟩
  refine ⟨fun ⟨x, hxU⟩ ⟨y, hyU⟩ ↦ ?_⟩
  obtain ⟨kx, sx, wx, hwxU, hzx, hwx, hrx⟩ := exists_reachable_clean_facet hd hr z hxU
  obtain ⟨ky, sy, wy, hwyU, hzy, hwy, hry⟩ := exists_reachable_clean_facet hd hr z hyU
  by_cases hkxy : kx ≠ ky
  · exact hrx.trans ((reachable_clean_facets_ne hkxy hzx hzy hwx hwy hwxU hwyU).trans hry.symm)
  · push Not at hkxy
    subst hkxy
    by_cases hsxy : sx = sy
    · subst hsxy
      obtain ⟨_, hwx_ax⟩ := reachable_facet_axis_of_notMem_facet hzx hwx hwxU
      obtain ⟨_, hwy_ax⟩ := reachable_facet_axis_of_notMem_facet hzx hwy hwyU
      exact hrx.trans (hwx_ax.trans (hwy_ax.symm.trans hry.symm))
    · let j : Fin d := if kx.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hj : j ≠ kx := by
        dsimp only [j]
        split_ifs with hk0
        · intro hEq; have hval : (1 : ℕ) = kx.val := congrArg Fin.val hEq; omega
        · intro hEq; exact hk0 (congrArg Fin.val hEq).symm
      have hex_clean_j : ∃ sj : Bool, z ∉ intLInfFacet 0 r j sj := by
        by_cases hzt : z ∉ intLInfFacet 0 r j true
        · exact ⟨true, hzt⟩
        · push Not at hzt
          exact ⟨false, Finset.disjoint_left.mp (disjoint_intLInfFacet_opposite hr j) hzt⟩
      obtain ⟨sj, hzj⟩ := hex_clean_j
      let ej : Fin d → ℤ := intAxisPoint d j (if sj then (r : ℤ) else -(r : ℤ))
      have hejF : ej ∈ intLInfFacet 0 r j sj := by
        rw [mem_intLInfFacet, intLInfDist_zero_left]
        refine ⟨?_, by simp [ej]⟩
        rw [intLInfNorm_intAxisPoint]; cases sj <;> simp
      have hejU : ej ∈ U := ⟨intLInfFacet_subset_intLInfSphere 0 r j sj hejF,
        fun hEq ↦ hzj (hEq ▸ hejF)⟩
      have hr₁ := reachable_clean_facets_ne hj.symm hzx hzj hwx hejF hwxU hejU
      have hr₂ := reachable_clean_facets_ne hj hzj hzy hejF hwy hejU hwyU
      exact hrx.trans (hr₁.trans (hr₂.trans hry.symm))

end Combinatorics.Grid

end IntLInfCleanFacetConnectivity

section IntLInfSphereTwoConnected

open SimpleGraph

namespace Combinatorics.Grid

/-- For $d \ge 2$ and $r \ge 1$, the $\ell_\infty$-sphere $S^\infty_r(0)$ contains at least $3$
distinct vertices ($\pm r e_0$ and $r e_1$), so $|S^\infty_r(0)| \ge 3$. -/
private lemma three_le_card_intLInfSphere_zero {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) :
    3 ≤ Nat.card (intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ)) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  let v₁ : (intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ)) :=
    ⟨intAxisPoint d i₀ (r : ℤ), intAxisPoint_mem_intLInfSphere d i₀ r⟩
  let v₂ : (intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ)) :=
    ⟨-intAxisPoint d i₀ (r : ℤ), neg_intAxisPoint_mem_intLInfSphere d i₀ r⟩
  let v₃ : (intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ)) :=
    ⟨intAxisPoint d i₁ (r : ℤ), intAxisPoint_mem_intLInfSphere d i₁ r⟩
  have h12 : v₁ ≠ v₂ := by
    intro h
    have h0 := congr_fun (congrArg Subtype.val h) i₀
    simp only [v₁, v₂, Pi.neg_apply, intAxisPoint_apply_self] at h0
    omega
  have h13 : v₁ ≠ v₃ := by
    intro h
    have h0 := congr_fun (congrArg Subtype.val h) i₀
    have hi : i₀ ≠ i₁ := fun h ↦ by have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
    simp only [v₁, v₃, intAxisPoint_apply_self, intAxisPoint_apply_of_ne d _ hi] at h0
    omega
  have h23 : v₂ ≠ v₃ := by
    intro h
    have h0 := congr_fun (congrArg Subtype.val h) i₀
    have hi : i₀ ≠ i₁ := fun h ↦ by have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
    simp only [v₂, v₃, Pi.neg_apply, intAxisPoint_apply_self,
      intAxisPoint_apply_of_ne d _ hi] at h0
    omega
  have hcard :
      ({v₁, v₂, v₃} : Finset (intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  rw [Nat.card_eq_fintype_card, ← hcard]
  exact Finset.card_le_univ _

/-- **$2$-Vertex-Connectivity of the Origin-Centered $\ell_\infty$-Sphere**: for $d \ge 2$ and
$r \ge 1$, the induced subgraph of `SimpleGraph.intLatticeGraph` on $S^\infty_r(0)$ is
$2$-vertex-connected (`SimpleGraph.IsVertexConnected ... 2`). -/
theorem isVertexConnected_two_induce_intLInfSphere_zero {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) :
    ((intLatticeGraph d).induce
      (intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ))).IsVertexConnected 2 := by
  let S0 : Set (Fin d → ℤ) := (intLInfSphere (0 : Fin d → ℤ) r : Set (Fin d → ℤ))
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨?_, fun K hK ↦ ?_⟩
  · rw [ENat.card_eq_coe_natCard]
    exact_mod_cast three_le_card_intLInfSphere_zero hd hr
  · have hKle : K.encard ≤ 1 := ENat.lt_two_iff.mp hK
    have h01 : K.encard = 0 ∨ K.encard = 1 := by
      rcases eq_or_ne K.encard 0 with h0 | hne
      · exact .inl h0
      · exact .inr (le_antisymm hKle (Order.one_le_iff_ne_zero.mpr hne))
    rcases h01 with h0 | h1
    · rw [Set.encard_eq_zero.mp h0]
      have hconn0 := connected_induce_intLInfSphere_zero_sdiff_singleton hd hr (0 : Fin d → ℤ)
      have h0not : (0 : Fin d → ℤ) ∉ S0 := by
        simp only [S0, Finset.mem_coe, mem_intLInfSphere, intLInfDist_self]
        omega
      let φ : (intLatticeGraph d).induce (S0 \ {0}) →g
          ((intLatticeGraph d).induce S0).induce (∅ᶜ : Set S0) :=
        { toFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, Set.notMem_empty _⟩
          map_rel' := fun hadj ↦ hadj }
      exact (hconn0.map φ fun ⟨⟨x, hxS0⟩, _⟩ ↦
        ⟨⟨x, hxS0, fun hEq ↦ h0not (hEq ▸ hxS0)⟩, rfl⟩).preconnected
    · obtain ⟨z, rfl⟩ := Set.encard_eq_one.mp h1
      have hconn1 := connected_induce_intLInfSphere_zero_sdiff_singleton hd hr z.val
      let φ : (intLatticeGraph d).induce (S0 \ {z.val}) →g
          ((intLatticeGraph d).induce S0).induce ({z}ᶜ : Set S0) :=
        { toFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, fun hEq ↦ x.property.2
            (congrArg Subtype.val hEq)⟩
          map_rel' := fun hadj ↦ hadj }
      exact (hconn1.map φ fun ⟨⟨x, hxS0⟩, hxz⟩ ↦
        ⟨⟨x, hxS0, fun hEq ↦ hxz (Subtype.ext hEq)⟩, rfl⟩).preconnected

/-- **$2$-Vertex-Connectivity of the $\ell_\infty$-Sphere $S^\infty_r(c)$**: for every dimension
$d \ge 2$, center $c \in \mathbb{Z}^d$, and radius $r \ge 1$, the subgraph of
`SimpleGraph.intLatticeGraph` induced on `Combinatorics.Grid.intLInfSphere` $c\;r$ is
$2$-vertex-connected (`SimpleGraph.IsVertexConnected ... 2`). -/
theorem isVertexConnected_two_induce_intLInfSphere {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    (c : Fin d → ℤ) :
    ((intLatticeGraph d).induce
      (intLInfSphere c r : Set (Fin d → ℤ))).IsVertexConnected 2 :=
  (intLInfSphereTranslateIso c r).isVertexConnected_iff.mpr
    (isVertexConnected_two_induce_intLInfSphere_zero hd hr)

/-- **Menger Disjoint Paths on $S^\infty_r(c)$ (Induced Subgraph Form)**: for $d \ge 2$, $r \ge 1$,
center $c \in \mathbb{Z}^d$, and any subsets $A, B \subseteq S^\infty_r(c)$ of cardinality at
least $2$, there exist $2$ pairwise vertex-disjoint simple paths in
`(intLatticeGraph d).induce (intLInfSphere c r : Set (Fin d → ℤ))` starting in $A$, ending in $B$,
and avoiding $A$ and $B$ at all internal vertices. -/
theorem exists_paths_induce_intLInfSphere {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    (c : Fin d → ℤ)
    (A B : Finset (intLInfSphere c r : Set (Fin d → ℤ)))
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) :
    ∃ (a b : Fin 2 → (intLInfSphere c r : Set (Fin d → ℤ)))
      (P : ∀ i : Fin 2,
        ((intLatticeGraph d).induce
          (intLInfSphere c r : Set (Fin d → ℤ))).Walk (a i) (b i)),
      (∀ i : Fin 2, a i ∈ A) ∧
      (∀ i : Fin 2, b i ∈ B) ∧
      (∀ i : Fin 2, (P i).IsPath) ∧
      (∀ i : Fin 2, ∀ v ∈ (P i).support, v ≠ a i → v ≠ b i → v ∉ A ∧ v ∉ B) ∧
      Pairwise fun i j ↦ (P i).support.Disjoint (P j).support := by
  classical
  let S : Set (Fin d → ℤ) := (intLInfSphere c r : Set (Fin d → ℤ))
  let G_S := (intLatticeGraph d).induce S
  have hvc : G_S.IsVertexConnected 2 := isVertexConnected_two_induce_intLInfSphere hd hr c
  rw [← G_S.forall_exists_walk_iff_exists_paths A B 2]
  intro X hX
  have hAX : (A \ X).Nonempty := Finset.card_pos.mp (by
    have := Finset.card_sdiff_add_card_inter A X
    have := Finset.card_le_card (Finset.inter_subset_right : A ∩ X ⊆ X)
    omega)
  have hBX : (B \ X).Nonempty := Finset.card_pos.mp (by
    have := Finset.card_sdiff_add_card_inter B X
    have := Finset.card_le_card (Finset.inter_subset_right : B ∩ X ⊆ X)
    omega)
  obtain ⟨a, ha⟩ := hAX
  obtain ⟨b, hb⟩ := hBX
  obtain ⟨haA, haX⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbB, hbX⟩ := Finset.mem_sdiff.mp hb
  have hXencard : (X : Set S).encard < 2 := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hX
  have hpre := (SimpleGraph.isVertexConnected_iff.mp hvc).2 hXencard
  obtain ⟨p, hp⟩ := SimpleGraph.reachable_induce_iff.mp
    (hpre ⟨a, by simpa using haX⟩ ⟨b, by simpa using hbX⟩)
  exact ⟨a, haA, b, hbB, p, fun v hv ↦ by simpa using hp v hv⟩

/-- **Two Vertex-Disjoint Paths on $S^\infty_r(c)$ (Ambient Walk Form)**: for $d \ge 2$, $r \ge 1$,
center $c \in \mathbb{Z}^d$, and any subsets $A, B \subseteq \mathbb{Z}^d$ contained in
$S^\infty_r(c)$ with $|A| \ge 2$ and $|B| \ge 2$, there exist two simple paths $p_1 : a_1 \leadsto
b_1$ and $p_2 : a_2 \leadsto b_2$ in `SimpleGraph.intLatticeGraph` $d$ whose vertices all lie in
$S^\infty_r(c)$, with $a_1, a_2 \in A$, $b_1, b_2 \in B$, $a_1 \ne a_2$, $b_1 \ne b_2$, and
disjoint vertex supports. -/
theorem exists_two_vertexDisjoint_paths_intLInfSphere {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    (c : Fin d → ℤ) {A B : Finset (Fin d → ℤ)}
    (hAS : A ⊆ intLInfSphere c r) (hBS : B ⊆ intLInfSphere c r)
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) :
    ∃ (a₁ b₁ a₂ b₂ : Fin d → ℤ)
      (p₁ : (intLatticeGraph d).Walk a₁ b₁) (p₂ : (intLatticeGraph d).Walk a₂ b₂),
      a₁ ∈ A ∧ b₁ ∈ B ∧ a₂ ∈ A ∧ b₂ ∈ B ∧ a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧
      p₁.IsPath ∧ p₂.IsPath ∧
      (∀ x ∈ p₁.support, x ∈ intLInfSphere c r) ∧
      (∀ x ∈ p₂.support, x ∈ intLInfSphere c r) ∧
      Disjoint {x : Fin d → ℤ | x ∈ p₁.support} {x : Fin d → ℤ | x ∈ p₂.support} := by
  let S : Set (Fin d → ℤ) := (intLInfSphere c r : Set (Fin d → ℤ))
  let A' : Finset S := A.attach.map
    ⟨fun x ↦ ⟨x.val, hAS x.property⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let B' : Finset S := B.attach.map
    ⟨fun x ↦ ⟨x.val, hBS x.property⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hA' : 2 ≤ A'.card := by simpa [A'] using hA
  have hB' : 2 ≤ B'.card := by simpa [B'] using hB
  obtain ⟨a, b, P, ha, hb, hPpath, -, hdisj⟩ :=
    exists_paths_induce_intLInfSphere hd hr c A' B' hA' hB'
  have hdisj01 : (P 0).support.Disjoint (P 1).support := hdisj (by decide : (0 : Fin 2) ≠ 1)
  let emb : (intLatticeGraph d).induce S ↪g intLatticeGraph d := Embedding.induce S
  let p₁ : (intLatticeGraph d).Walk (a 0).val (b 0).val := (P 0).map emb.toHom
  let p₂ : (intLatticeGraph d).Walk (a 1).val (b 1).val := (P 1).map emb.toHom
  have ha₁ : (a 0).val ∈ A := by
    rcases Finset.mem_map.mp (ha 0) with ⟨⟨x, hx⟩, _, hEq⟩
    exact congrArg Subtype.val hEq ▸ hx
  have hb₁ : (b 0).val ∈ B := by
    rcases Finset.mem_map.mp (hb 0) with ⟨⟨x, hx⟩, _, hEq⟩
    exact congrArg Subtype.val hEq ▸ hx
  have ha₂ : (a 1).val ∈ A := by
    rcases Finset.mem_map.mp (ha 1) with ⟨⟨x, hx⟩, _, hEq⟩
    exact congrArg Subtype.val hEq ▸ hx
  have hb₂ : (b 1).val ∈ B := by
    rcases Finset.mem_map.mp (hb 1) with ⟨⟨x, hx⟩, _, hEq⟩
    exact congrArg Subtype.val hEq ▸ hx
  have hsupp_disj :
      Disjoint {x : Fin d → ℤ | x ∈ p₁.support} {x : Fin d → ℤ | x ∈ p₂.support} := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [Set.mem_ofPred_eq, show p₁.support = ((P 0).map emb.toHom).support from rfl,
      Walk.support_map, List.mem_map] at hx₁
    rw [Set.mem_ofPred_eq, show p₂.support = ((P 1).map emb.toHom).support from rfl,
      Walk.support_map, List.mem_map] at hx₂
    obtain ⟨u₁, hu₁, rfl⟩ := hx₁
    obtain ⟨u₂, hu₂, hEq⟩ := hx₂
    have hu : u₁ = u₂ := Subtype.ext hEq.symm
    subst hu
    exact hdisj01 hu₁ hu₂
  have ha_ne : (a 0).val ≠ (a 1).val := by
    intro hEq
    have h1 : (a 0).val ∈ p₁.support := p₁.start_mem_support
    have h2 : (a 0).val ∈ p₂.support := hEq.symm ▸ p₂.start_mem_support
    exact Set.disjoint_left.mp hsupp_disj h1 h2
  have hb_ne : (b 0).val ≠ (b 1).val := by
    intro hEq
    have h1 : (b 0).val ∈ p₁.support := p₁.end_mem_support
    have h2 : (b 0).val ∈ p₂.support := hEq.symm ▸ p₂.end_mem_support
    exact Set.disjoint_left.mp hsupp_disj h1 h2
  refine ⟨(a 0).val, (b 0).val, (a 1).val, (b 1).val, p₁, p₂,
    ha₁, hb₁, ha₂, hb₂, ha_ne, hb_ne,
    Walk.IsPath.mk' (by
      rw [show p₁.support = ((P 0).map emb.toHom).support from rfl, Walk.support_map]
      exact (hPpath 0).support_nodup.map emb.injective),
    Walk.IsPath.mk' (by
      rw [show p₂.support = ((P 1).map emb.toHom).support from rfl, Walk.support_map]
      exact (hPpath 1).support_nodup.map emb.injective),
    ?_, ?_, hsupp_disj⟩
  · intro x hx
    rw [show p₁.support = ((P 0).map emb.toHom).support from rfl, Walk.support_map,
      List.mem_map] at hx
    obtain ⟨u, _, rfl⟩ := hx
    exact u.property
  · intro x hx
    rw [show p₂.support = ((P 1).map emb.toHom).support from rfl, Walk.support_map,
      List.mem_map] at hx
    obtain ⟨u, _, rfl⟩ := hx
    exact u.property

end Combinatorics.Grid

end IntLInfSphereTwoConnected
