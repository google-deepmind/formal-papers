module

public import PaperLib.Combinatorics.Grid.BoundaryConnectivity

import PaperLib.Combinatorics.Grid.SphereConnectivity

/-!
# Star Boundaries, Infinite Exterior Clusters, and Deuschel–Pisztora–Kesten Connectivity

This module develops outer $*$-boundaries and inner vertex/$*$-boundaries on the $d$-dimensional
integer lattice $\mathbb{Z}^d$ (`Fin d → ℤ`), the infinite exterior connected component
`Combinatorics.Grid.infiniteComplComponent` of a subset's complement in
`SimpleGraph.intLatticeGraph`, and the boundary connectivity theorems of Deuschel–Pisztora (1996)
and Kesten (1982) for $*$-connected vertex sets:

1. **Star and inner vertex boundaries**: `Combinatorics.Grid.outerStarBoundary`,
   `Combinatorics.Grid.innerVertexBoundary`, `Combinatorics.Grid.innerStarBoundary`, finiteness of
   boundaries of finite sets, and the sharp $(3^d - 1)|U|$ cardinality bound.
2. **Exterior complement component (`2 ≤ d`)**: `Combinatorics.Grid.infiniteComplComponent`,
   antitonicity, translation equivariance, connectedness and infinitude of `(intLInfBall c R)ᶜ` and
   `infiniteComplComponent A` for finite $A$, and finiteness, boundary invariance, and connectivity
   of the hole-filled closure `(infiniteComplComponent A)ᶜ`.
3. **Deuschel–Pisztora & Kesten boundary connectivity**: $*$-connectivity of
   `outerVertexBoundary U V` (`isPreconnected_intStarGraph_outerVertexBoundary_of_starConnected`)
   and nearest-neighbor connectivity of `outerStarBoundary U V` via $4$-scaling
   (`isPreconnected_intLatticeGraph_outerStarBoundary_of_starConnected`) when $U$ is
   $*$-preconnected and $V$ is component-closed and nearest-neighbor preconnected, together with
   exterior specializations to `infiniteComplComponent D` and concrete $\mathbb{Z}^2$ witnesses.

## Main declarations

- `Combinatorics.Grid.outerStarBoundary`, `Combinatorics.Grid.innerVertexBoundary`,
  `Combinatorics.Grid.innerStarBoundary`: outer $*$-boundary and inner vertex/$*$-boundaries.
- `Combinatorics.Grid.finite_outerVertexBoundary`, `Combinatorics.Grid.finite_outerStarBoundary`,
  `Combinatorics.Grid.ncard_outerStarBoundary_le`: finiteness and $(3^d - 1)|U|$ cardinality bound.
- `Combinatorics.Grid.infiniteComplComponent`,
  `Combinatorics.Grid.isPreconnected_intLatticeGraph_compl_intLInfBall`,
  `Combinatorics.Grid.isPreconnected_intLatticeGraph_infiniteComplComponent`,
  `Combinatorics.Grid.finite_compl_infiniteComplComponent`: exterior infinite complement component.
- `Combinatorics.Grid.isPreconnected_intStarGraph_outerVertexBoundary_of_starConnected`,
  `Combinatorics.Grid.isPreconnected_intLatticeGraph_outerStarBoundary_of_starConnected`,
  `Combinatorics.Grid.isPreconnected_intStarGraph_outerVertexBoundary_infiniteComplComponent`,
  `Combinatorics.Grid.isPreconnected_intLatticeGraph_outerStarBoundary_infiniteComplComponent`:
  Deuschel–Pisztora and Kesten boundary connectivity theorems and exterior corollaries.

## References

* Zhenhao Cai, Gady Kozma, Eviatar B. Procaccia, Yuan Zhang, *Vertex-removal stability and the
  least positive value of harmonic measures*, arXiv:2311.03670 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open SimpleGraph

namespace Combinatorics.Grid

private def induceMono {V : Type*} {G : SimpleGraph V} {A B : Set V} (h : A ⊆ B) :
    G.induce A →g G.induce B :=
  ⟨fun z ↦ ⟨z.val, h z.property⟩, fun hadj ↦ hadj⟩

private lemma reachable_induce_of_walk_mem {V : Type*} {G : SimpleGraph V} {A : Set V}
    (S : Set V) {a b : A} (p : (G.induce A).Walk a b) (hS : ∀ z ∈ p.support, z.val ∈ S) :
    (G.induce S).Reachable ⟨a.val, hS a (Walk.start_mem_support p)⟩
      ⟨b.val, hS b (Walk.end_mem_support p)⟩ := by
  induction p with
  | nil => exact Reachable.rfl
  | @cons x y _ hadj _ ih =>
    exact (Adj.reachable (show (G.induce S).Adj ⟨x.val, hS x (Walk.start_mem_support _)⟩
      ⟨y.val, hS y (by simp)⟩ from hadj)).trans (ih fun w hw ↦ hS w (List.mem_cons_of_mem x hw))

private lemma intLatticeGraph_adj_add_unit {d : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    (intLatticeGraph d).Adj x (x + intAxisPoint d i 1) := by
  rw [intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_def]; simp

private lemma reachable_induce_update_of_mem_Icc {d : ℕ} {S : Set (Fin d → ℤ)}
    (j : Fin d) {x : Fin d → ℤ} {t : ℤ}
    (hmem : ∀ m : ℤ, min (x j) t ≤ m → m ≤ max (x j) t → Function.update x j m ∈ S)
    (hxS : x ∈ S) (htS : Function.update x j t ∈ S) :
    ((intLatticeGraph d).induce S).Reachable ⟨x, hxS⟩ ⟨Function.update x j t, htS⟩ := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (t - x j).natAbs = n := ⟨(t - x j).natAbs, rfl⟩
  induction n generalizing x with
  | zero =>
    have hxt : x j = t := by omega
    have hEq : (⟨Function.update x j t, htS⟩ : S) = ⟨x, hxS⟩ := by
      ext k; by_cases hk : k = j <;> simp [hk, hxt]
    rw [hEq]
  | succ n ih =>
    let step : ℤ := if x j ≤ t then 1 else -1
    let x' : Fin d → ℤ := Function.update x j (x j + step)
    have hx'S : x' ∈ S := hmem (x j + step)
      (by dsimp only [step]; split_ifs <;> omega) (by dsimp only [step]; split_ifs <;> omega)
    have hadj : ((intLatticeGraph d).induce S).Adj ⟨x, hxS⟩ ⟨x', hx'S⟩ := by
      rw [comap_adj, Function.Embedding.coe_subtype, intLatticeGraph_adj_iff_exists_unique_coord]
      refine ⟨j, fun k hk ↦ by simp [x', hk], ?_⟩
      simp only [x', Function.update_self, step, ← Int.natCast_natAbs]; split_ifs <;> omega
    have hxj : x' j = x j + step := Function.update_self j (x j + step) x
    have hmem' : ∀ m : ℤ, min (x' j) t ≤ m → m ≤ max (x' j) t → Function.update x' j m ∈ S := by
      intro m hm1 hm2; rw [Function.update_idem]; rw [hxj] at hm1 hm2
      exact hmem m (by dsimp only [step] at hm1; split_ifs at hm1 <;> omega)
        (by dsimp only [step] at hm2; split_ifs at hm2 <;> omega)
    have hn' : (t - x' j).natAbs = n := by rw [hxj]; dsimp only [step]; split_ifs <;> omega
    have hupd : Function.update x' j t = Function.update x j t := Function.update_idem _ _ _
    have hreach := ih hmem' hx'S (hupd ▸ htS) hn'
    rw [show (⟨Function.update x' j t, hupd ▸ htS⟩ : S) = ⟨Function.update x j t, htS⟩ from
      Subtype.ext hupd] at hreach
    exact hadj.reachable.trans hreach

private lemma reachable_induce_of_mem_box {d : ℕ} {S : Set (Fin d → ℤ)} (x y : Fin d → ℤ)
    (hxS : x ∈ S)
    (hbox : ∀ z : Fin d → ℤ,
      (∀ i : Fin d, min (x i) (y i) ≤ z i ∧ z i ≤ max (x i) (y i)) → z ∈ S) :
    ((intLatticeGraph d).induce S).Reachable ⟨x, hxS⟩
      ⟨y, hbox y fun _ ↦ ⟨min_le_right _ _, le_max_right _ _⟩⟩ := by
  let bad : (Fin d → ℤ) → Finset (Fin d) := fun z ↦ Finset.univ.filter fun i ↦ z i ≠ y i
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (bad x).card = n := ⟨(bad x).card, rfl⟩
  induction n generalizing x with
  | zero =>
    have hxy : x = y := funext fun i ↦ by
      by_contra hne
      have : 0 < (bad x).card := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨by simp, hne⟩⟩
      omega
    subst hxy; exact Reachable.rfl
  | succ n ih =>
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (bad x).card)
    let x' := Function.update x j (y j)
    have hsub : ∀ z : Fin d → ℤ,
        (∀ i : Fin d, min (x' i) (y i) ≤ z i ∧ z i ≤ max (x' i) (y i)) → z ∈ S := by
      intro z hz; refine hbox z fun i ↦ ?_
      by_cases hij : i = j
      · subst hij; have h := hz i; simp only [x', Function.update_self, min_self, max_self] at h
        exact ⟨(min_le_right _ _).trans h.1, h.2.trans (le_max_right _ _)⟩
      · simpa [x', hij] using hz i
    have hx'S : x' ∈ S := hsub x' fun _ ↦ ⟨min_le_left _ _, le_max_left _ _⟩
    have hstep : ((intLatticeGraph d).induce S).Reachable ⟨x, hxS⟩ ⟨x', hx'S⟩ := by
      refine reachable_induce_update_of_mem_Icc j (fun m hm1 hm2 ↦ hbox _ fun i ↦ ?_) hxS hx'S
      by_cases hij : i = j
      · subst hij; simp only [Function.update_self]; exact ⟨hm1, hm2⟩
      · simp [hij]
    have hbad : bad x' = (bad x).erase j := by
      ext i; simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hij : i = j <;> simp [x', hij]
    exact hstep.trans (ih x' hx'S hsub (by rw [hbad, Finset.card_erase_of_mem hj]; omega))

section StarAndInnerBoundaries

/-- The outer $*$-boundary of $U$ in $V$ with respect to `Combinatorics.Grid.intStarGraph`:
$\partial^{\mathrm{out},*}_V U = \{v \in V \mid \exists u \in U,\ \|u - v\|_\infty = 1\}$. -/
def outerStarBoundary {d : ℕ} (U V : Set (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {v ∈ V | ∃ u ∈ U, (intStarGraph d).Adj u v}

/-- Definitional unfolding of `Combinatorics.Grid.outerStarBoundary`. -/
lemma outerStarBoundary_def {d : ℕ} (U V : Set (Fin d → ℤ)) :
    outerStarBoundary U V = {v ∈ V | ∃ u ∈ U, (intStarGraph d).Adj u v} := rfl

@[simp, grind =]
lemma mem_outerStarBoundary_iff {d : ℕ} {U V : Set (Fin d → ℤ)} {v : Fin d → ℤ} :
    v ∈ outerStarBoundary U V ↔ v ∈ V ∧ ∃ u ∈ U, (intStarGraph d).Adj u v := Iff.rfl

/-- Every vertex of `outerStarBoundary U V` belongs to $V$. -/
lemma outerStarBoundary_subset_right {d : ℕ} (U V : Set (Fin d → ℤ)) :
    outerStarBoundary U V ⊆ V := fun _ h ↦ h.1

/-- Every outer nearest-neighbor boundary vertex is also an outer $*$-boundary vertex. -/
lemma outerVertexBoundary_subset_outerStarBoundary {d : ℕ} (U V : Set (Fin d → ℤ)) :
    outerVertexBoundary U V ⊆ outerStarBoundary U V := fun _ h ↦ by
  obtain ⟨hv, u, hu, hadj⟩ := mem_outerVertexBoundary_iff.mp h
  exact ⟨hv, u, hu, intLatticeGraph_le_intStarGraph d hadj⟩

/-- Monotonicity of `Combinatorics.Grid.outerStarBoundary` in both arguments. -/
lemma outerStarBoundary_mono {d : ℕ} {U₁ U₂ V₁ V₂ : Set (Fin d → ℤ)}
    (hU : U₁ ⊆ U₂) (hV : V₁ ⊆ V₂) :
    outerStarBoundary U₁ V₁ ⊆ outerStarBoundary U₂ V₂ :=
  fun _ ⟨hv, u, hu, hadj⟩ ↦ ⟨hV hv, u, hU hu, hadj⟩

/-- The inner vertex boundary of $U$ relative to $V$ in `SimpleGraph.intLatticeGraph`:
$\partial^{\mathrm{in}}_V U = \partial^{\mathrm{out}}_U V$. -/
def innerVertexBoundary {d : ℕ} (U V : Set (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  outerVertexBoundary V U

/-- Definitional unfolding of `Combinatorics.Grid.innerVertexBoundary`. -/
lemma innerVertexBoundary_def {d : ℕ} (U V : Set (Fin d → ℤ)) :
    innerVertexBoundary U V = outerVertexBoundary V U := rfl

@[simp, grind =]
lemma mem_innerVertexBoundary_iff {d : ℕ} {U V : Set (Fin d → ℤ)} {u : Fin d → ℤ} :
    u ∈ innerVertexBoundary U V ↔ u ∈ U ∧ ∃ v ∈ V, (intLatticeGraph d).Adj v u := by
  rw [innerVertexBoundary_def, mem_outerVertexBoundary_iff]

/-- Every vertex of `innerVertexBoundary U V` belongs to $U$. -/
lemma innerVertexBoundary_subset_left {d : ℕ} (U V : Set (Fin d → ℤ)) :
    innerVertexBoundary U V ⊆ U :=
  fun _ h ↦ (mem_innerVertexBoundary_iff.mp h).1

/-- The inner $*$-boundary of $U$ relative to $V$ in `Combinatorics.Grid.intStarGraph`:
$\partial^{\mathrm{in},*}_V U = \partial^{\mathrm{out},*}_U V$. -/
def innerStarBoundary {d : ℕ} (U V : Set (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  outerStarBoundary V U

/-- Definitional unfolding of `Combinatorics.Grid.innerStarBoundary`. -/
lemma innerStarBoundary_def {d : ℕ} (U V : Set (Fin d → ℤ)) :
    innerStarBoundary U V = outerStarBoundary V U := rfl

@[simp, grind =]
lemma mem_innerStarBoundary_iff {d : ℕ} {U V : Set (Fin d → ℤ)} {u : Fin d → ℤ} :
    u ∈ innerStarBoundary U V ↔ u ∈ U ∧ ∃ v ∈ V, (intStarGraph d).Adj v u := Iff.rfl

/-- Every vertex of `innerStarBoundary U V` belongs to $U$. -/
lemma innerStarBoundary_subset_left {d : ℕ} (U V : Set (Fin d → ℤ)) :
    innerStarBoundary U V ⊆ U := fun _ h ↦ h.1

/-- Every inner vertex-boundary point is also an inner $*$-boundary point. -/
lemma innerVertexBoundary_subset_innerStarBoundary {d : ℕ} (U V : Set (Fin d → ℤ)) :
    innerVertexBoundary U V ⊆ innerStarBoundary U V :=
  outerVertexBoundary_subset_outerStarBoundary V U

/-- For finite $U \subseteq \mathbb{Z}^d$, `outerStarBoundary U V` is finite. -/
theorem finite_outerStarBoundary {d : ℕ} {U : Set (Fin d → ℤ)} (hU : U.Finite)
    (V : Set (Fin d → ℤ)) : (outerStarBoundary U V).Finite :=
  (hU.biUnion fun x _ ↦ (intStarNeighbors x).finite_toSet).subset fun _ ⟨_, _, hu, hadj⟩ ↦
    Set.mem_biUnion hu (mem_intStarNeighbors_iff.mpr hadj)

/-- For finite $U \subseteq \mathbb{Z}^d$, `outerVertexBoundary U V` is finite. -/
theorem finite_outerVertexBoundary {d : ℕ} {U : Set (Fin d → ℤ)} (hU : U.Finite)
    (V : Set (Fin d → ℤ)) : (outerVertexBoundary U V).Finite :=
  (finite_outerStarBoundary hU V).subset (outerVertexBoundary_subset_outerStarBoundary U V)

/-- **Outer $*$-Boundary Cardinality Bound**: for every finite $U \subseteq \mathbb{Z}^d$ and any
$V \subseteq \mathbb{Z}^d$, $|\partial^{\mathrm{out},*}_V U| \le (3^d - 1)|U|$. -/
theorem ncard_outerStarBoundary_le {d : ℕ} {U : Set (Fin d → ℤ)} (hU : U.Finite)
    (V : Set (Fin d → ℤ)) :
    (outerStarBoundary U V).ncard ≤ (3 ^ d - 1) * U.ncard := by
  classical
  let N := hU.toFinset.biUnion intStarNeighbors
  have hsub : outerStarBoundary U V ⊆ (N : Set (Fin d → ℤ)) := fun _ ⟨_, u, hu, hadj⟩ ↦
    Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨u, hU.mem_toFinset.mpr hu, mem_intStarNeighbors_iff.mpr hadj⟩)
  calc
    (outerStarBoundary U V).ncard ≤ (N : Set (Fin d → ℤ)).ncard :=
      Set.ncard_le_ncard hsub N.finite_toSet
    _ = N.card := Set.ncard_coe_finset N
    _ ≤ ∑ u ∈ hU.toFinset, (intStarNeighbors u).card := Finset.card_biUnion_le
    _ = (3 ^ d - 1) * U.ncard := by
      simp [card_intStarNeighbors, Nat.mul_comm, Set.ncard_eq_toFinset_card U hU]

end StarAndInnerBoundaries

section InfiniteComplComponent

/-- The union of all infinite nearest-neighbor connected components of $A^c$ in
`SimpleGraph.intLatticeGraph` $d$ (for $d \ge 2$ and finite $A$, the unique infinite exterior
component of $A^c$). -/
def infiniteComplComponent {d : ℕ} (A : Set (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {x | ∃ hx : x ∈ Aᶜ,
    {y : (Aᶜ : Set (Fin d → ℤ)) |
      ((intLatticeGraph d).induce Aᶜ).Reachable ⟨x, hx⟩ y}.Infinite}

/-- Definitional unfolding of `Combinatorics.Grid.infiniteComplComponent`. -/
lemma infiniteComplComponent_def {d : ℕ} (A : Set (Fin d → ℤ)) :
    infiniteComplComponent A =
      {x | ∃ hx : x ∈ Aᶜ,
        {y : (Aᶜ : Set (Fin d → ℤ)) |
          ((intLatticeGraph d).induce Aᶜ).Reachable ⟨x, hx⟩ y}.Infinite} := rfl

@[simp, grind =]
lemma mem_infiniteComplComponent_iff {d : ℕ} {A : Set (Fin d → ℤ)} {x : Fin d → ℤ} :
    x ∈ infiniteComplComponent A ↔
      ∃ hx : x ∈ Aᶜ,
        {y : (Aᶜ : Set (Fin d → ℤ)) |
          ((intLatticeGraph d).induce Aᶜ).Reachable ⟨x, hx⟩ y}.Infinite := Iff.rfl

/-- `infiniteComplComponent A` is contained in $A^c$. -/
lemma infiniteComplComponent_subset_compl {d : ℕ} (A : Set (Fin d → ℤ)) :
    infiniteComplComponent A ⊆ Aᶜ := fun _ ⟨hx, _⟩ ↦ hx

/-- Every subset $A \subseteq \mathbb{Z}^d$ is disjoint from `infiniteComplComponent A`. -/
lemma disjoint_infiniteComplComponent {d : ℕ} (A : Set (Fin d → ℤ)) :
    Disjoint A (infiniteComplComponent A) :=
  Set.disjoint_left.mpr fun _ hxA ⟨hxAc, _⟩ ↦ hxAc hxA

/-- Every subset $A \subseteq \mathbb{Z}^d$ lies inside `(infiniteComplComponent A)ᶜ`. -/
lemma subset_compl_infiniteComplComponent {d : ℕ} (A : Set (Fin d → ℤ)) :
    A ⊆ (infiniteComplComponent A)ᶜ :=
  fun _ hxA hxInf ↦ (infiniteComplComponent_subset_compl A hxInf) hxA

/-- Any vertex $x \in A^c \setminus \mathrm{infiniteComplComponent}(A)$ has a finite reachable
component in `(intLatticeGraph d).induce Aᶜ`. -/
lemma finite_reachable_compl_of_notMem_infiniteComplComponent {d : ℕ} {A : Set (Fin d → ℤ)}
    {x : Fin d → ℤ} (hx : x ∈ Aᶜ) (hnot : x ∉ infiniteComplComponent A) :
    {y : (Aᶜ : Set (Fin d → ℤ)) |
      ((intLatticeGraph d).induce Aᶜ).Reachable ⟨x, hx⟩ y}.Finite :=
  Set.not_infinite.mp fun hinf ↦ hnot ⟨hx, hinf⟩

/-- `infiniteComplComponent A` is closed under adjacency in `SimpleGraph.intLatticeGraph` within
$A^c$. -/
lemma mem_infiniteComplComponent_of_adj {d : ℕ} {A : Set (Fin d → ℤ)} {x y : Fin d → ℤ}
    (hx : x ∈ infiniteComplComponent A) (hy : y ∈ Aᶜ)
    (hadj : (intLatticeGraph d).Adj x y) :
    y ∈ infiniteComplComponent A := by
  obtain ⟨hxAc, hinf⟩ := hx
  exact ⟨hy, hinf.mono fun _ hz ↦
    (Adj.reachable (show ((intLatticeGraph d).induce Aᶜ).Adj ⟨y, hy⟩ ⟨x, hxAc⟩
      from hadj.symm)).trans hz⟩

/-- Every lattice neighbor of a vertex in `infiniteComplComponent A` belongs either to $A$ or to
`infiniteComplComponent A`. -/
lemma adj_mem_or_mem_infiniteComplComponent {d : ℕ} {A : Set (Fin d → ℤ)} {v w : Fin d → ℤ}
    (hv : v ∈ infiniteComplComponent A) (hadj : (intLatticeGraph d).Adj v w) :
    w ∈ A ∨ w ∈ infiniteComplComponent A := by
  classical
  exact if hw : w ∈ A then Or.inl hw else Or.inr (mem_infiniteComplComponent_of_adj hv hw hadj)

/-- **Antitonicity of `infiniteComplComponent`**: if $A \subseteq B$, then
$\mathrm{infiniteComplComponent}(B) \subseteq \mathrm{infiniteComplComponent}(A)$. -/
theorem infiniteComplComponent_anti {d : ℕ} {A B : Set (Fin d → ℤ)} (hAB : A ⊆ B) :
    infiniteComplComponent B ⊆ infiniteComplComponent A := by
  have hcompl : Bᶜ ⊆ Aᶜ := Set.compl_subset_compl.mpr hAB
  rintro x ⟨hxBc, hinf⟩
  let ι : ↥(Bᶜ : Set (Fin d → ℤ)) → ↥(Aᶜ : Set (Fin d → ℤ)) := fun y ↦ ⟨y.val, hcompl y.property⟩
  have hι_inj : Function.Injective ι := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  refine mem_infiniteComplComponent_iff.mpr ⟨hcompl hxBc, (hinf.image hι_inj.injOn).mono ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hy.map (induceMono hcompl)

/-- **Translation Equivariance of `infiniteComplComponent`**: translating $A$ by $t + \cdot$
translates `infiniteComplComponent A` by $t + \cdot$. -/
theorem infiniteComplComponent_image_add_left {d : ℕ} (t : Fin d → ℤ) (A : Set (Fin d → ℤ)) :
    infiniteComplComponent ((t + ·) '' A) = (t + ·) '' infiniteComplComponent A := by
  have hpre : ∀ {B : Set (Fin d → ℤ)} (s : Fin d → ℤ) {x : Fin d → ℤ},
      x ∈ infiniteComplComponent B → s + x ∈ infiniteComplComponent ((s + ·) '' B) := by
    intro B s x ⟨hxBc, hinf⟩
    let φ : (intLatticeGraph d).induce Bᶜ →g (intLatticeGraph d).induce ((s + ·) '' B)ᶜ :=
      { toFun := fun y ↦ ⟨s + y.val, fun ⟨b, hb, hEq⟩ ↦ y.property ((add_right_inj s).mp hEq ▸ hb)⟩
        map_rel' := fun {y₁ y₂} hadj ↦ by
          change (intLatticeGraph d).Adj (s + y₁.val) (s + y₂.val)
          rw [intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_add_left]
          exact intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hadj }
    have hφ_inj : Function.Injective φ := fun y₁ y₂ h ↦
      Subtype.ext ((add_right_inj s).mp (congrArg Subtype.val h))
    refine mem_infiniteComplComponent_iff.mpr
      ⟨fun ⟨b, hb, hEq⟩ ↦ hxBc ((add_right_inj s).mp hEq ▸ hb),
        (hinf.image hφ_inj.injOn).mono ?_⟩
    rintro _ ⟨y, hy, rfl⟩; exact hy.map φ
  ext z; constructor
  · intro hz
    have hneg := hpre (-t) hz
    rw [show (-t + ·) '' ((t + ·) '' A) = A by ext w; simp [add_left_comm]] at hneg
    exact ⟨-t + z, hneg, add_neg_cancel_left t z⟩
  · rintro ⟨x, hx, rfl⟩; exact hpre t hx

/-- For $d \ge 1$ and any $c \in \mathbb{Z}^d$, $R \in \mathbb{N}$, `(intLInfBall c R)ᶜ` is
infinite. -/
theorem infinite_compl_intLInfBall {d : ℕ} (hd : 0 < d) (c : Fin d → ℤ) (R : ℕ) :
    ((intLInfBall c R : Set (Fin d → ℤ))ᶜ).Infinite := by
  let i₀ : Fin d := ⟨0, hd⟩
  let f : ℕ → Fin d → ℤ := fun n ↦ c + intAxisPoint d i₀ ((R + 1 + n : ℕ) : ℤ)
  have hf_inj : Function.Injective f := fun m n hEq ↦ by
    have h0 := congr_fun hEq i₀
    simp only [f, Pi.add_apply, intAxisPoint_apply_self] at h0; omega
  refine (Set.infinite_range_of_injective hf_inj).mono ?_
  rintro _ ⟨n, rfl⟩
  rw [Set.mem_compl_iff, Finset.mem_coe, mem_intLInfBall]
  have hnorm : intLInfDist c (f n) = R + 1 + n := by
    dsimp only [f]; rw [intLInfDist_def, sub_add_cancel_left, intLInfNorm_neg,
      intLInfNorm_intAxisPoint]; omega
  omega

/-- **Connectedness of the Exterior of an $\ell_\infty$ Ball**: for $d \ge 2$, $c \in \mathbb{Z}^d$,
and $R \in \mathbb{N}$, `(intLInfBall c R)ᶜ` induces a preconnected subgraph of
`SimpleGraph.intLatticeGraph` $d$. -/
theorem isPreconnected_intLatticeGraph_compl_intLInfBall {d : ℕ} (hd : 2 ≤ d) (c : Fin d → ℤ)
    (R : ℕ) :
    ((intLatticeGraph d).induce (intLInfBall c R : Set (Fin d → ℤ))ᶜ).Preconnected := by
  let E : Set (Fin d → ℤ) := (intLInfBall c R : Set (Fin d → ℤ))ᶜ
  let i₀ : Fin d := ⟨0, by omega⟩
  have hax_mem : ∀ r : ℕ, R + 1 ≤ r → c + intAxisPoint d i₀ (r : ℤ) ∈ E := fun r hr hmem ↦ by
    rw [Finset.mem_coe, mem_intLInfBall, intLInfDist_def, sub_add_cancel_left, intLInfNorm_neg,
      intLInfNorm_intAxisPoint] at hmem; omega
  have haxis : ∀ m : ℕ, ((intLatticeGraph d).induce E).Reachable
      ⟨c + intAxisPoint d i₀ ((R + 1 + m : ℕ) : ℤ), hax_mem _ (by omega)⟩
      ⟨c + intAxisPoint d i₀ ((R + 1 : ℕ) : ℤ), hax_mem _ le_rfl⟩ := by
    intro m; induction m with
    | zero => exact Reachable.rfl
    | succ m ih =>
      have hadj : ((intLatticeGraph d).induce E).Adj
          ⟨c + intAxisPoint d i₀ ((R + 1 + (m + 1) : ℕ) : ℤ), hax_mem _ (by omega)⟩
          ⟨c + intAxisPoint d i₀ ((R + 1 + m : ℕ) : ℤ), hax_mem _ (by omega)⟩ := by
        rw [comap_adj, Function.Embedding.coe_subtype, intLatticeGraph_adj_iff_exists_unique_coord]
        exact ⟨i₀, fun j hj ↦ by simp [hj], by
          simp only [Pi.add_apply, intAxisPoint_apply_self, ← Int.natCast_natAbs]; omega⟩
      exact hadj.reachable.trans ih
  have hreach : ∀ x (hx : x ∈ E), ((intLatticeGraph d).induce E).Reachable ⟨x, hx⟩
      ⟨c + intAxisPoint d i₀ ((R + 1 : ℕ) : ℤ), hax_mem _ le_rfl⟩ := by
    intro x hx
    let r := intLInfDist c x
    have hr : R + 1 ≤ r := by
      have hnot : ¬ intLInfDist c x ≤ R := fun h ↦ hx (mem_intLInfBall.mpr h); omega
    let Sr : Set (Fin d → ℤ) := (intLInfSphere c r : Set (Fin d → ℤ))
    have hSr_sub : Sr ⊆ E := fun z hz hball ↦ by
      have := mem_intLInfSphere.mp hz; have := mem_intLInfBall.mp hball; omega
    have hSr_conn :=
      (isVertexConnected_two_induce_intLInfSphere hd (by omega : 1 ≤ r) c).connected (by decide)
    have hsph : ((intLatticeGraph d).induce E).Reachable ⟨x, hx⟩
        ⟨c + intAxisPoint d i₀ (r : ℤ), hSr_sub (add_intAxisPoint_mem_intLInfSphere c i₀ r)⟩ :=
      (hSr_conn.preconnected ⟨x, mem_intLInfSphere.mpr rfl⟩
        ⟨c + intAxisPoint d i₀ (r : ℤ), add_intAxisPoint_mem_intLInfSphere c i₀ r⟩).map
        (induceMono hSr_sub)
    have hEq : (⟨c + intAxisPoint d i₀ (r : ℤ), hSr_sub
        (add_intAxisPoint_mem_intLInfSphere c i₀ r)⟩ : E) =
      ⟨c + intAxisPoint d i₀ ((R + 1 + (r - (R + 1)) : ℕ) : ℤ), hax_mem _ (by omega)⟩ :=
      Subtype.ext (funext fun j ↦ by
        simp only [Pi.add_apply, intAxisPoint_apply]; split_ifs <;> omega)
    rw [hEq] at hsph; exact hsph.trans (haxis (r - (R + 1)))
  intro x y; exact (hreach x.val x.property).trans (hreach y.val y.property).symm

/-- For $d \ge 2$, whenever $A \subseteq B^\infty_R(c)$, `(intLInfBall c R)ᶜ` lies inside
`infiniteComplComponent A`. -/
theorem compl_intLInfBall_subset_infiniteComplComponent {d : ℕ} (hd : 2 ≤ d)
    {A : Set (Fin d → ℤ)} {c : Fin d → ℤ} {R : ℕ}
    (hA : A ⊆ (intLInfBall c R : Set (Fin d → ℤ))) :
    (intLInfBall c R : Set (Fin d → ℤ))ᶜ ⊆ infiniteComplComponent A := by
  let E : Set (Fin d → ℤ) := (intLInfBall c R : Set (Fin d → ℤ))ᶜ
  have hEA : E ⊆ Aᶜ := Set.compl_subset_compl.mpr hA
  have hEinf : E.Infinite := infinite_compl_intLInfBall (by omega) c R
  have hEpre := isPreconnected_intLatticeGraph_compl_intLInfBall hd c R
  intro x hxE
  let ι : ↥E → ↥(Aᶜ : Set (Fin d → ℤ)) := fun y ↦ ⟨y.val, hEA y.property⟩
  have hι_inj : Function.Injective ι := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hrange : (Set.range ι).Infinite := by
    have : Infinite E := hEinf.to_subtype
    exact Set.infinite_range_of_injective hι_inj
  refine mem_infiniteComplComponent_iff.mpr ⟨hEA hxE, hrange.mono ?_⟩
  rintro _ ⟨y, rfl⟩; exact (hEpre ⟨x, hxE⟩ y).map (induceMono hEA)

private lemma exists_subset_intLInfBall_zero {d : ℕ} {A : Set (Fin d → ℤ)} (hA : A.Finite) :
    ∃ R : ℕ, A ⊆ (intLInfBall (0 : Fin d → ℤ) R : Set (Fin d → ℤ)) := by
  classical
  refine ⟨hA.toFinset.sup intLInfNorm, fun x hx ↦ ?_⟩
  rw [Finset.mem_coe, mem_intLInfBall, intLInfDist_zero_left]
  exact Finset.le_sup (hA.mem_toFinset.mpr hx)

/-- For $d \ge 2$ and finite $A \subseteq \mathbb{Z}^d$, `infiniteComplComponent A` is infinite. -/
theorem infinite_infiniteComplComponent {d : ℕ} (hd : 2 ≤ d) {A : Set (Fin d → ℤ)}
    (hA : A.Finite) : (infiniteComplComponent A).Infinite := by
  obtain ⟨R, hR⟩ := exists_subset_intLInfBall_zero hA
  exact (infinite_compl_intLInfBall (by omega) 0 R).mono
    (compl_intLInfBall_subset_infiniteComplComponent hd hR)

/-- For $d \ge 2$ and finite $A \subseteq \mathbb{Z}^d$, `infiniteComplComponent A` is nonempty. -/
theorem nonempty_infiniteComplComponent {d : ℕ} (hd : 2 ≤ d) {A : Set (Fin d → ℤ)}
    (hA : A.Finite) : (infiniteComplComponent A).Nonempty :=
  (infinite_infiniteComplComponent hd hA).nonempty

/-- **Uniqueness & Preconnectedness of the Exterior Complement Component**: for $d \ge 2$ and
finite $A \subseteq \mathbb{Z}^d$, `infiniteComplComponent A` induces a preconnected subgraph of
`SimpleGraph.intLatticeGraph` $d$. -/
theorem isPreconnected_intLatticeGraph_infiniteComplComponent {d : ℕ} (hd : 2 ≤ d)
    {A : Set (Fin d → ℤ)} (hA : A.Finite) :
    ((intLatticeGraph d).induce (infiniteComplComponent A)).Preconnected := by
  obtain ⟨R, hR⟩ := exists_subset_intLInfBall_zero hA
  let B : Set (Fin d → ℤ) := (intLInfBall (0 : Fin d → ℤ) R : Set (Fin d → ℤ))
  have hBc_sub : Bᶜ ⊆ infiniteComplComponent A :=
    compl_intLInfBall_subset_infiniteComplComponent hd hR
  have hBc_pre := isPreconnected_intLatticeGraph_compl_intLInfBall hd (0 : Fin d → ℤ) R
  have hreach_Bc : ∀ (x : Fin d → ℤ) (hx : x ∈ infiniteComplComponent A),
      ∃ (y : Fin d → ℤ) (hy : y ∈ Bᶜ),
        ((intLatticeGraph d).induce (infiniteComplComponent A)).Reachable
          ⟨x, hx⟩ ⟨y, hBc_sub hy⟩ := by
    intro x ⟨hxAc, hinf⟩
    have hex : ∃ y : ↥(Aᶜ : Set (Fin d → ℤ)),
        ((intLatticeGraph d).induce Aᶜ).Reachable ⟨x, hxAc⟩ y ∧ y.val ∈ Bᶜ := by
      by_contra! hall
      have himg : Subtype.val '' {y : ↥(Aᶜ : Set (Fin d → ℤ)) |
          ((intLatticeGraph d).induce Aᶜ).Reachable ⟨x, hxAc⟩ y} ⊆ B := by
        rintro _ ⟨y, hy, rfl⟩; exact Set.notMem_compl_iff.mp (hall y hy)
      exact hinf ((B.toFinite.subset himg).of_finite_image Subtype.val_injective.injOn)
    obtain ⟨y, ⟨p⟩, hyBc⟩ := hex
    refine ⟨y.val, hyBc, reachable_induce_of_walk_mem (infiniteComplComponent A) p fun z hz ↦ ?_⟩
    have hxz : ((intLatticeGraph d).induce Aᶜ).Reachable ⟨x, hxAc⟩ z := ⟨p.takeUntil z hz⟩
    exact mem_infiniteComplComponent_iff.mpr ⟨z.property, hinf.mono fun _ hw ↦ hxz.symm.trans hw⟩
  intro x₁ x₂
  obtain ⟨y₁, hy₁, hr₁⟩ := hreach_Bc x₁.val x₁.property
  obtain ⟨y₂, hy₂, hr₂⟩ := hreach_Bc x₂.val x₂.property
  exact hr₁.trans (((hBc_pre ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩).map (induceMono hBc_sub)).trans hr₂.symm)

/-- For $d \ge 2$ and finite $A \subseteq \mathbb{Z}^d$, `(infiniteComplComponent A)ᶜ` is finite. -/
theorem finite_compl_infiniteComplComponent {d : ℕ} (hd : 2 ≤ d) {A : Set (Fin d → ℤ)}
    (hA : A.Finite) : (infiniteComplComponent A)ᶜ.Finite := by
  obtain ⟨R, hR⟩ := exists_subset_intLInfBall_zero hA
  exact (intLInfBall (0 : Fin d → ℤ) R).finite_toSet.subset
    (Set.compl_subset_comm.mp (compl_intLInfBall_subset_infiniteComplComponent hd hR))

private lemma outerBoundaries_compl_left_eq {d : ℕ} {U V : Set (Fin d → ℤ)}
    (hdisj : Disjoint U V)
    (hclosed : ∀ ⦃v w : Fin d → ℤ⦄, v ∈ V → (intLatticeGraph d).Adj v w → w ∈ U ∨ w ∈ V) :
    outerVertexBoundary Vᶜ V = outerVertexBoundary U V ∧
      outerStarBoundary Vᶜ V = outerStarBoundary U V := by
  have hUsub : U ⊆ Vᶜ := fun _ hu hv ↦ Set.disjoint_left.mp hdisj hu hv
  refine ⟨?_, ?_⟩
  · ext v; simp only [mem_outerVertexBoundary_iff]
    refine and_congr_right fun hvV ↦ ⟨fun ⟨u, huVc, hadj⟩ ↦ ?_,
      fun ⟨u, huU, hadj⟩ ↦ ⟨u, hUsub huU, hadj⟩⟩
    exact (hclosed hvV hadj.symm).elim (fun huU ↦ ⟨u, huU, hadj⟩)
      (fun huV ↦ False.elim (huVc huV))
  · ext v; simp only [mem_outerStarBoundary_iff]
    refine and_congr_right fun hvV ↦ ⟨?_, fun ⟨u, huU, hadj⟩ ↦ ⟨u, hUsub huU, hadj⟩⟩
    rintro ⟨u, huVc, hadj_star⟩
    have hdist : intLInfDist u v = 1 := intStarGraph_adj_iff.mp hadj_star
    let Q : Set (Fin d → ℤ) := {z | ∀ i : Fin d, min (u i) (v i) ≤ z i ∧ z i ≤ max (u i) (v i)}
    have huQ : u ∈ Q := fun _ ↦ ⟨min_le_left _ _, le_max_left _ _⟩
    obtain ⟨q⟩ := reachable_induce_of_mem_box u v huQ fun _ hz ↦ hz
    suffices ∀ {a b : Q} (r : ((intLatticeGraph d).induce Q).Walk a b),
        a.val ∈ Vᶜ → b.val ∈ V → ∃ x ∈ U, (intStarGraph d).Adj x v from this q huVc hvV
    intro a b r haVc hbV; induction r with
    | nil => exact False.elim (haVc hbV)
    | @cons a c _ hadj_ac _ ih =>
      by_cases hcV : c.val ∈ V
      · have haU : a.val ∈ U := (hclosed hcV hadj_ac.symm).elim id fun haV ↦ False.elim (haVc haV)
        have hle1 : intLInfDist a.val v ≤ 1 := intLInfDist_le_iff.mpr fun i ↦ by
          have := (intLInfDist_le_iff.mp hdist.le) i; have := a.property i; omega
        have hne0 : intLInfDist a.val v ≠ 0 := fun h0 ↦
          Set.disjoint_left.mp hdisj haU (intLInfDist_eq_zero_iff.mp h0 ▸ hvV)
        exact ⟨a.val, haU, intStarGraph_adj_iff.mpr (Nat.le_antisymm hle1
            (Nat.pos_of_ne_zero hne0))⟩
      · exact ih hcV hbV

private lemma exists_reachable_compl_mem_of_closed {d : ℕ} {U V : Set (Fin d → ℤ)}
    (hdisj : Disjoint U V) (hUne : U.Nonempty)
    (hclosed : ∀ ⦃v w : Fin d → ℤ⦄, v ∈ V → (intLatticeGraph d).Adj v w → w ∈ U ∨ w ∈ V)
    {x : Fin d → ℤ} (hx : x ∈ Vᶜ) :
    ∃ u : Fin d → ℤ, ∃ hu : u ∈ U,
      ((intLatticeGraph d).induce Vᶜ).Reachable ⟨x, hx⟩
        ⟨u, fun huV ↦ Set.disjoint_left.mp hdisj hu huV⟩ := by
  obtain ⟨u₀, hu₀U⟩ := hUne
  obtain ⟨w⟩ := (connected_intLatticeGraph d) x u₀
  suffices ∀ {a b : Fin d → ℤ} (p : (intLatticeGraph d).Walk a b) (ha : a ∈ Vᶜ), b ∈ U →
      ∃ u : Fin d → ℤ, ∃ hu : u ∈ U,
        ((intLatticeGraph d).induce Vᶜ).Reachable ⟨a, ha⟩
          ⟨u, fun huV ↦ Set.disjoint_left.mp hdisj hu huV⟩ from this w hx hu₀U
  intro a b p; induction p with
  | @nil a => intro _ hb; exact ⟨a, hb, Reachable.rfl⟩
  | @cons a c _ hadj _ ih =>
    intro ha hb; by_cases hcV : c ∈ V
    · exact (hclosed hcV hadj.symm).elim (fun haU ↦ ⟨a, haU, Reachable.rfl⟩)
        (fun haV ↦ False.elim (ha haV))
    · obtain ⟨u, hu, hr⟩ := ih hcV hb
      exact ⟨u, hu, (Adj.reachable (show ((intLatticeGraph d).induce Vᶜ).Adj ⟨a, ha⟩ ⟨c, hcV⟩
        from hadj)).trans hr⟩

/-- Hole-filling does not alter the outer vertex boundary into `infiniteComplComponent A`. -/
theorem outerVertexBoundary_compl_infiniteComplComponent {d : ℕ} (A : Set (Fin d → ℤ)) :
    outerVertexBoundary (infiniteComplComponent A)ᶜ (infiniteComplComponent A) =
      outerVertexBoundary A (infiniteComplComponent A) :=
  (outerBoundaries_compl_left_eq (disjoint_infiniteComplComponent A)
    fun _ _ hv hadj ↦ adj_mem_or_mem_infiniteComplComponent hv hadj).1

/-- Hole-filling does not alter the outer $*$-boundary into `infiniteComplComponent A`. -/
theorem outerStarBoundary_compl_infiniteComplComponent {d : ℕ} (A : Set (Fin d → ℤ)) :
    outerStarBoundary (infiniteComplComponent A)ᶜ (infiniteComplComponent A) =
      outerStarBoundary A (infiniteComplComponent A) :=
  (outerBoundaries_compl_left_eq (disjoint_infiniteComplComponent A)
    fun _ _ hv hadj ↦ adj_mem_or_mem_infiniteComplComponent hv hadj).2

/-- If $A \subseteq \mathbb{Z}^d$ is nonempty and preconnected in `SimpleGraph.intLatticeGraph`,
then `(infiniteComplComponent A)ᶜ` is also preconnected in `SimpleGraph.intLatticeGraph`. -/
theorem isPreconnected_intLatticeGraph_compl_infiniteComplComponent {d : ℕ} {A : Set (Fin d → ℤ)}
    (hAne : A.Nonempty) (hAconn : ((intLatticeGraph d).induce A).Preconnected) :
    ((intLatticeGraph d).induce (infiniteComplComponent A)ᶜ).Preconnected := by
  have hsub := subset_compl_infiniteComplComponent A
  intro x y
  obtain ⟨u₁, hu₁, hr₁⟩ := exists_reachable_compl_mem_of_closed
    (disjoint_infiniteComplComponent A) hAne
    (fun _ _ hv hadj ↦ adj_mem_or_mem_infiniteComplComponent hv hadj) x.property
  obtain ⟨u₂, hu₂, hr₂⟩ := exists_reachable_compl_mem_of_closed
    (disjoint_infiniteComplComponent A) hAne
    (fun _ _ hv hadj ↦ adj_mem_or_mem_infiniteComplComponent hv hadj) y.property
  exact hr₁.trans (((hAconn ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩).map (induceMono hsub)).trans hr₂.symm)

private lemma isPreconnected_intStarGraph_compl_of_closed {d : ℕ} {U V : Set (Fin d → ℤ)}
    (hdisj : Disjoint U V) (hUne : U.Nonempty)
    (hUconn : ((intStarGraph d).induce U).Preconnected)
    (hclosed : ∀ ⦃v w : Fin d → ℤ⦄, v ∈ V → (intLatticeGraph d).Adj v w → w ∈ U ∨ w ∈ V) :
    ((intStarGraph d).induce Vᶜ).Preconnected := by
  have hsub : U ⊆ Vᶜ := fun _ hu hv ↦ Set.disjoint_left.mp hdisj hu hv
  let liftHom : (intLatticeGraph d).induce Vᶜ →g (intStarGraph d).induce Vᶜ :=
    ⟨id, fun hadj ↦ intLatticeGraph_le_intStarGraph d hadj⟩
  intro x y
  obtain ⟨u₁, hu₁, hr₁⟩ := exists_reachable_compl_mem_of_closed hdisj hUne hclosed x.property
  obtain ⟨u₂, hu₂, hr₂⟩ := exists_reachable_compl_mem_of_closed hdisj hUne hclosed y.property
  exact (hr₁.map liftHom).trans
    (((hUconn ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩).map (induceMono hsub)).trans (hr₂.map liftHom).symm)

/-- If $A \subseteq \mathbb{Z}^d$ is nonempty and preconnected in `Combinatorics.Grid.intStarGraph`,
then `(infiniteComplComponent A)ᶜ` is also preconnected in `Combinatorics.Grid.intStarGraph`. -/
theorem isPreconnected_intStarGraph_compl_infiniteComplComponent {d : ℕ} {A : Set (Fin d → ℤ)}
    (hAne : A.Nonempty) (hAconn : ((intStarGraph d).induce A).Preconnected) :
    ((intStarGraph d).induce (infiniteComplComponent A)ᶜ).Preconnected :=
  isPreconnected_intStarGraph_compl_of_closed (disjoint_infiniteComplComponent A) hAne hAconn
    fun _ _ hv hadj ↦ adj_mem_or_mem_infiniteComplComponent hv hadj

end InfiniteComplComponent

section DeuschelPisztoraAndKesten

/-- Parity of a filtered symmetric difference of finite sets. -/
lemma even_card_filter_symmDiff {α : Type*} [DecidableEq α] (A B : Finset α)
    (P : α → Prop) [DecidablePred P] :
    Even ((symmDiff A B).filter P).card ↔
      (Even (A.filter P).card ↔ Even (B.filter P).card) := by
  have hfilt : (symmDiff A B).filter P = symmDiff (A.filter P) (B.filter P) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_symmDiff]; tauto
  rw [hfilt]; set X := A.filter P; set Y := B.filter P
  have hdisj : Disjoint (X \ Y) (Y \ X) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hcard : (symmDiff X Y).card + 2 * (X ∩ Y).card = X.card + Y.card := by
    rw [show symmDiff X Y = (X \ Y) ∪ (Y \ X) from rfl, Finset.card_union_of_disjoint hdisj]
    have h1 := Finset.card_sdiff_add_card_inter X Y
    have h2 := Finset.card_sdiff_add_card_inter Y X
    rw [Finset.inter_comm] at h2; omega
  rw [Nat.even_iff, Nat.even_iff, Nat.even_iff]; omega

private lemma even_card_filter_foldr_symmDiff {α : Type*} [DecidableEq α]
    (L : List (Finset α)) (P : α → Prop) [DecidablePred P]
    (hL : ∀ S ∈ L, Even (S.filter P).card) :
    Even ((L.foldr symmDiff ∅).filter P).card := by
  induction L with
  | nil => simp
  | cons S L ih =>
    rw [List.foldr_cons, even_card_filter_symmDiff]
    exact ⟨fun _ ↦ ih fun T hT ↦ hL T (List.mem_cons_of_mem S hT), fun _ ↦ hL S List.mem_cons_self⟩

/-- The $\mathbb{F}_2$ edge-parity set of a walk in `SimpleGraph.intLatticeGraph`, obtained by
taking the iterated symmetric difference of its traversed undirected edges. -/
def walkEdgeXor {d : ℕ} :
    ∀ {u v : Fin d → ℤ}, (intLatticeGraph d).Walk u v → Finset (Sym2 (Fin d → ℤ))
  | _, _, .nil => ∅
  | u, _, @Walk.cons _ _ _ w _ _ p => symmDiff {s(u, w)} (walkEdgeXor p)

@[simp, grind =]
lemma walkEdgeXor_nil {d : ℕ} (u : Fin d → ℤ) :
    walkEdgeXor (Walk.nil : (intLatticeGraph d).Walk u u) = ∅ := rfl

@[simp, grind =]
lemma walkEdgeXor_cons {d : ℕ} {u w v : Fin d → ℤ} (h : (intLatticeGraph d).Adj u w)
    (p : (intLatticeGraph d).Walk w v) :
    walkEdgeXor (Walk.cons h p) = symmDiff {s(u, w)} (walkEdgeXor p) := rfl

/-- `walkEdgeXor` sends walk concatenation to `symmDiff`. -/
lemma walkEdgeXor_append {d : ℕ} {u v w : Fin d → ℤ}
    (p : (intLatticeGraph d).Walk u v) (q : (intLatticeGraph d).Walk v w) :
    walkEdgeXor (p.append q) = symmDiff (walkEdgeXor p) (walkEdgeXor q) := by
  induction p with
  | nil => ext e; simp [Finset.mem_symmDiff]
  | cons _ p ih => rw [Walk.cons_append, walkEdgeXor_cons, walkEdgeXor_cons, ih, symmDiff_assoc]

/-- Every edge remaining in `walkEdgeXor p` belongs to `p.edges`. -/
lemma walkEdgeXor_subset_edges {d : ℕ} {u v : Fin d → ℤ}
    (p : (intLatticeGraph d).Walk u v) {e : Sym2 (Fin d → ℤ)} (he : e ∈ walkEdgeXor p) :
    e ∈ p.edges := by
  induction p with
  | nil => simp at he
  | cons _ p ih =>
    simp only [walkEdgeXor_cons, Finset.mem_symmDiff, Finset.mem_singleton] at he
    exact he.elim (fun h ↦ by simp [h.1]) (fun h ↦ List.mem_cons_of_mem _ (ih h.1))

/-- Degree parity of `walkEdgeXor p` at any vertex `w`. -/
lemma even_card_filter_walkEdgeXor_iff {d : ℕ} {u v : Fin d → ℤ}
    (p : (intLatticeGraph d).Walk u v) (w : Fin d → ℤ) :
    Even ((walkEdgeXor p).filter (w ∈ ·)).card ↔ (w = u ↔ w = v) := by
  induction p with
  | nil => simp
  | @cons a b _ hadj _ ih =>
    rw [walkEdgeXor_cons, even_card_filter_symmDiff, ih]
    have hsing : Even (({s(a, b)} : Finset (Sym2 (Fin d → ℤ))).filter (w ∈ ·)).card ↔
        (w ≠ a ∧ w ≠ b) := by
      by_cases hw : w ∈ s(a, b)
      · simp only [Finset.filter_singleton, hw, ↓reduceIte, Finset.card_singleton]
        rw [Sym2.mem_iff] at hw
        exact ⟨fun h ↦ absurd h (by decide),
          fun ⟨_, _⟩ ↦ by rcases hw with rfl | rfl <;> contradiction⟩
      · simp only [Finset.filter_singleton, hw, ↓reduceIte, Finset.card_empty]
        rw [Sym2.mem_iff, not_or] at hw; exact ⟨fun _ ↦ hw, fun _ ↦ ⟨0, rfl⟩⟩
    rw [hsing]; by_cases hwa : w = a
    · subst hwa; simp [hadj.ne]
    · by_cases hwb : w = b
      · subst hwb; simp [hadj.ne.symm]
      · simp [hwa, hwb]

/-- Cut-crossing parity of `walkEdgeXor p` across `edgeCut U Uᶜ`. -/
lemma even_card_filter_walkEdgeXor_edgeCut {d : ℕ} {U : Set (Fin d → ℤ)}
    {u v : Fin d → ℤ} (p : (intLatticeGraph d).Walk u v) [DecidablePred (· ∈ edgeCut U Uᶜ)] :
    Even ((walkEdgeXor p).filter (· ∈ edgeCut U Uᶜ)).card ↔ (u ∈ U ↔ v ∈ U) := by
  induction p with
  | nil => simp
  | @cons a b _ hadj _ ih =>
    rw [walkEdgeXor_cons, even_card_filter_symmDiff, ih]
    have hcut : s(a, b) ∈ edgeCut U Uᶜ ↔ (a ∈ U ↔ b ∉ U) := by
      rw [mem_edgeCut_iff]
      refine ⟨fun ⟨_, haU, _, hbUc, _, hEq⟩ ↦ ?_, fun h ↦ ?_⟩
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun _ ↦ hbUc, fun _ ↦ haU⟩
        · exact ⟨fun ha ↦ absurd ha hbUc, fun hb ↦ absurd haU hb⟩
      · by_cases ha : a ∈ U
        · exact ⟨a, ha, b, h.mp ha, hadj, rfl⟩
        · exact ⟨b, by_contra fun hnb ↦ ha (h.mpr hnb), a, ha, hadj.symm, Sym2.eq_swap⟩
    have hsing : Even (({s(a, b)} : Finset (Sym2 (Fin d → ℤ))).filter (· ∈ edgeCut U Uᶜ)).card ↔
        (a ∈ U ↔ b ∈ U) := by
      by_cases hc : s(a, b) ∈ edgeCut U Uᶜ
      · simp only [Finset.filter_singleton, hc, ↓reduceIte, Finset.card_singleton]
        rw [hcut] at hc; tauto
      · simp only [Finset.filter_singleton, hc, ↓reduceIte, Finset.card_empty]
        rw [hcut] at hc; exact ⟨fun _ ↦ by tauto, fun _ ↦ ⟨0, rfl⟩⟩
    rw [hsing]; tauto

/-- Realization of `unitSquareEdges x i j hij` as `walkEdgeXor w` for a closed $4$-cycle walk
$w$. -/
lemma unitSquareEdges_eq_walkEdgeXor {d : ℕ} (x : Fin d → ℤ) (i j : Fin d) (hij : i ≠ j) :
    ∃ w : (intLatticeGraph d).Walk x x,
      unitSquareEdges x i j hij = walkEdgeXor w ∧
      ∀ z ∈ w.support, ∀ t : Fin d, z t = x t ∨ z t = x t + 1 := by
  let b := x + intAxisPoint d i 1; let c := b + intAxisPoint d j 1; let e := x + intAxisPoint d j 1
  have h3 : (intLatticeGraph d).Adj c e := by
    rw [show c = e + intAxisPoint d i 1 by dsimp only [b, c, e]; abel]
    exact (intLatticeGraph_adj_add_unit e i).symm
  let w : (intLatticeGraph d).Walk x x :=
    Walk.cons (intLatticeGraph_adj_add_unit x i)
      (Walk.cons (intLatticeGraph_adj_add_unit b j)
        (Walk.cons h3 (Walk.cons (intLatticeGraph_adj_add_unit x j).symm Walk.nil)))
  have hab : x ≠ b := fun h ↦ by have := congr_fun h i; simp [b] at this
  have hbc : b ≠ c := fun h ↦ by have := congr_fun h j; simp [b, c] at this
  have hce : c ≠ e := fun h ↦ by have := congr_fun h i; simp [b, c, e] at this
  have hea : e ≠ x := fun h ↦ by have := congr_fun h j; simp [e] at this
  have hac : x ≠ c := fun h ↦ by have := congr_fun h i; simp [b, c, hij] at this
  have hbe : b ≠ e := fun h ↦ by have := congr_fun h i; simp [b, e, hij] at this
  have hne (p q r s : Fin d → ℤ) (h : (p ≠ r ∧ p ≠ s) ∨ (q ≠ r ∧ q ≠ s)) :
      s(p, q) ≠ s(r, s) := fun hEq ↦ by
    rw [Sym2.eq_iff] at hEq
    rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> contradiction
  have hsd (a : Sym2 (Fin d → ℤ)) (S : Finset (Sym2 (Fin d → ℤ))) (ha : a ∉ S) :
      symmDiff {a} S = insert a S := by
    ext z; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1),
      fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨h1, h1 ▸ ha⟩) (fun h2 ↦ Or.inr ⟨h2, fun h1 ↦ ha (h1 ▸ h2)⟩)⟩
  refine ⟨w, ?_, fun z hz t ↦ ?_⟩
  · rw [unitSquareEdges_def]; dsimp only [w, walkEdgeXor]
    change ({s(x, b), s(b, c), s(c, e), s(e, x)} : Finset (Sym2 (Fin d → ℤ))) =
      symmDiff {s(x, b)} (symmDiff {s(b, c)} (symmDiff {s(c, e)} (symmDiff {s(e, x)} ∅)))
    rw [hsd s(e, x) ∅ (Finset.notMem_empty _),
      hsd s(c, e) (insert s(e, x) ∅) (by simp [hne c e e x (Or.inl ⟨hce, hac.symm⟩)]),
      hsd s(b, c) (insert s(c, e) (insert s(e, x) ∅))
        (by simp [hne b c c e (Or.inl ⟨hbc, hbe⟩), hne b c e x (Or.inl ⟨hbe, hab.symm⟩)]),
      hsd s(x, b) (insert s(b, c) (insert s(c, e) (insert s(e, x) ∅)))
        (by simp [hne x b b c (Or.inl ⟨hab, hac⟩), hne x b c e (Or.inl ⟨hac, hea.symm⟩),
          hne x b e x (Or.inr ⟨hbe, hab.symm⟩)])]
    rfl
  · simp only [w, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · left; rfl
    · by_cases hti : t = i <;> simp [hti]
    · by_cases hti : t = i
      · subst hti; simp [b, hij]
      · by_cases htj : t = j
        · subst htj; simp [b, hij.symm]
        · simp [b, hti, htj]
    · by_cases htj : t = j <;> simp [e, htj]
    · left; rfl

/-- **Deuschel–Pisztora (1996) Boundary Connectivity Theorem (Complementary Form)**: if
$U \subseteq \mathbb{Z}^d$ induces a preconnected subgraph of `Combinatorics.Grid.intStarGraph` $d$
and $U^c$ induces a preconnected subgraph of `SimpleGraph.intLatticeGraph` $d$, then
`outerVertexBoundary U Uᶜ` induces a preconnected subgraph of `Combinatorics.Grid.intStarGraph`
$d$. -/
theorem isPreconnected_intStarGraph_outerVertexBoundary_compl_of_starConnected {d : ℕ}
    {U : Set (Fin d → ℤ)}
    (hU : ((intStarGraph d).induce U).Preconnected)
    (hUc : ((intLatticeGraph d).induce Uᶜ).Preconnected) :
    ((intStarGraph d).induce (outerVertexBoundary U Uᶜ)).Preconnected := by
  classical
  let G_B := (intStarGraph d).induce (outerVertexBoundary U Uᶜ)
  intro ⟨v₁, hv₁B⟩ ⟨v₂, hv₂B⟩
  let A : Set (Sym2 (Fin d → ℤ)) :=
    {e | ∃ (u : Fin d → ℤ) (hu : u ∈ U) (v : Fin d → ℤ) (hv : v ∈ Uᶜ)
      (h : (intLatticeGraph d).Adj u v), e = s(u, v) ∧
      G_B.Reachable ⟨v₁, hv₁B⟩ ⟨v, mem_outerVertexBoundary_iff.mpr ⟨hv, u, hu, h⟩⟩}
  have hclique_even : ∀ {x y : Fin d → ℤ} (q : (intLatticeGraph d).Walk x y),
      (x ∈ U ↔ y ∈ U) →
      (∀ z₁ ∈ q.support, ∀ z₂ ∈ q.support, intLInfDist z₁ z₂ ≤ 1) →
      Even ((walkEdgeXor q).filter (· ∈ A)).card := by
    intro x y q hxy hcl
    by_cases hhit : ∃ e ∈ walkEdgeXor q, e ∈ A
    · obtain ⟨e₀, he₀Q, u₀, hu₀U, v₀, hv₀Uc, hadj₀, rfl, hreach₀⟩ := hhit
      have hv₀_supp : v₀ ∈ q.support :=
        Walk.snd_mem_support_of_mem_edges q (walkEdgeXor_subset_edges q he₀Q)
      have hfilt_eq : (walkEdgeXor q).filter (· ∈ A) =
          (walkEdgeXor q).filter (· ∈ edgeCut U Uᶜ) := by
        ext e; simp only [Finset.mem_filter]
        refine and_congr_right fun heQ ↦
          ⟨fun ⟨u, hu, v, hv, h, hEq, _⟩ ↦ mem_edgeCut_iff.mpr ⟨u, hu, v, hv, h, hEq⟩,
            fun hcut ↦ ?_⟩
        obtain ⟨u, huU, v, hvUc, hadj, rfl⟩ := mem_edgeCut_iff.mp hcut
        have hv_supp : v ∈ q.support :=
          Walk.snd_mem_support_of_mem_edges q (walkEdgeXor_subset_edges q heQ)
        refine ⟨u, huU, v, hvUc, hadj, rfl, hreach₀.trans ?_⟩
        by_cases hvv : v₀ = v
        · subst hvv; exact Reachable.rfl
        · have hle := hcl v₀ hv₀_supp v hv_supp
          have hne0 : intLInfDist v₀ v ≠ 0 := fun h ↦ hvv (intLInfDist_eq_zero_iff.mp h)
          exact Adj.reachable (show (intStarGraph d).Adj v₀ v from
            intStarGraph_adj_iff.mpr (Nat.le_antisymm hle (Nat.pos_of_ne_zero hne0)))
      rw [hfilt_eq]
      exact (even_card_filter_walkEdgeXor_edgeCut q).mpr hxy
    · push Not at hhit; rw [Finset.filter_eq_empty_iff.mpr hhit]; simp
  obtain ⟨hv₁Uc, u₁, hu₁U, hadj₁⟩ := mem_outerVertexBoundary_iff.mp hv₁B
  obtain ⟨hv₂Uc, u₂, hu₂U, hadj₂⟩ := mem_outerVertexBoundary_iff.mp hv₂B
  by_contra hnotReach
  have hex_wU : ∃ wU : (intLatticeGraph d).Walk u₂ u₁,
      Even ((walkEdgeXor wU).filter (· ∈ A)).card := by
    obtain ⟨pU⟩ := hU ⟨u₂, hu₂U⟩ ⟨u₁, hu₁U⟩
    suffices ∀ {a b : U} (p : ((intStarGraph d).induce U).Walk a b),
        ∃ w : (intLatticeGraph d).Walk a.val b.val, Even ((walkEdgeXor w).filter (· ∈ A)).card from
      this pU
    intro a b p; induction p with
    | nil => exact ⟨Walk.nil, by simp [walkEdgeXor]⟩
    | @cons y₁ y₂ _ hadj_star _ ih =>
      have hadj_s : (intStarGraph d).Adj y₁.val y₂.val := hadj_star
      obtain ⟨w', hw'⟩ := ih
      let Q : Set (Fin d → ℤ) :=
        {z | ∀ i : Fin d, min (y₁.val i) (y₂.val i) ≤ z i ∧ z i ≤ max (y₁.val i) (y₂.val i)}
      have hy₁Q : y₁.val ∈ Q := fun _ ↦ ⟨min_le_left _ _, le_max_left _ _⟩
      obtain ⟨qQ⟩ := reachable_induce_of_mem_box y₁.val y₂.val hy₁Q fun _ hz ↦ hz
      let q : (intLatticeGraph d).Walk y₁.val y₂.val := qQ.map (Embedding.induce Q).toHom
      have hq_even : Even ((walkEdgeXor q).filter (· ∈ A)).card := by
        refine hclique_even q (iff_of_true y₁.property y₂.property) fun z₁ hz₁ z₂ hz₂ ↦ ?_
        change z₁ ∈ (Walk.map (Embedding.induce Q).toHom qQ).support at hz₁
        change z₂ ∈ (Walk.map (Embedding.induce Q).toHom qQ).support at hz₂
        rw [Walk.support_map, List.mem_map] at hz₁ hz₂
        obtain ⟨⟨w₁, hz₁Q⟩, _, rfl⟩ := hz₁; obtain ⟨⟨w₂, hz₂Q⟩, _, rfl⟩ := hz₂
        refine intLInfDist_le_iff.mpr fun i ↦ ?_
        have h12 := (intLInfDist_le_iff.mp (intStarGraph_adj_iff.mp hadj_s).le) i
        have hw₁ := hz₁Q i; have hw₂ := hz₂Q i
        change (w₁ i - w₂ i).natAbs ≤ 1; omega
      refine ⟨q.append w', ?_⟩
      rw [walkEdgeXor_append, even_card_filter_symmDiff]
      exact ⟨fun _ ↦ hw', fun _ ↦ hq_even⟩
  obtain ⟨wU, hwU_even⟩ := hex_wU
  obtain ⟨pV⟩ := hUc ⟨v₁, hv₁Uc⟩ ⟨v₂, hv₂Uc⟩
  let wV : (intLatticeGraph d).Walk v₁ v₂ := pV.map (Embedding.induce Uᶜ).toHom
  have hwV_even : Even ((walkEdgeXor wV).filter (· ∈ A)).card := by
    have hempty : (walkEdgeXor wV).filter (· ∈ A) = ∅ := Finset.filter_eq_empty_iff.mpr
      fun e he ⟨u, huU, _, _, _, hEq, _⟩ ↦ by
        have hu_supp : u ∈ (Walk.map (Embedding.induce Uᶜ).toHom pV).support :=
          Walk.fst_mem_support_of_mem_edges wV (hEq ▸ walkEdgeXor_subset_edges wV he)
        rw [Walk.support_map, List.mem_map] at hu_supp
        obtain ⟨⟨_, hxUc⟩, _, rfl⟩ := hu_supp; exact hxUc huU
    rw [hempty]; simp
  let e₁ : (intLatticeGraph d).Walk u₁ v₁ := Walk.cons hadj₁ Walk.nil
  let e₂ : (intLatticeGraph d).Walk v₂ u₂ := Walk.cons hadj₂.symm Walk.nil
  have he₂_notA : s(v₂, u₂) ∉ A := by
    rintro ⟨u, huU, v, hvUc, _, hEq, hreach⟩
    rw [Sym2.eq_swap, Sym2.eq_iff] at hEq
    rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnotReach hreach
    · exact hvUc hu₂U
  have he₂_even : Even ((walkEdgeXor e₂).filter (· ∈ A)).card := by
    have hEq : (walkEdgeXor e₂).filter (· ∈ A) = ∅ := Finset.filter_eq_empty_iff.mpr fun z hz ↦ by
      simp only [e₂, walkEdgeXor, Finset.mem_symmDiff, Finset.mem_singleton,
        Finset.notMem_empty, false_and, or_false, not_false_eq_true, and_true] at hz
      exact hz ▸ he₂_notA
    rw [hEq]; simp
  have he₁_A : s(u₁, v₁) ∈ A := ⟨u₁, hu₁U, v₁, hv₁Uc, hadj₁, rfl, Reachable.rfl⟩
  have he₁_not_even : ¬ Even ((walkEdgeXor e₁).filter (· ∈ A)).card := by
    have hEq : (walkEdgeXor e₁).filter (· ∈ A) = {s(u₁, v₁)} := by
      ext z; simp only [e₁, walkEdgeXor, Finset.mem_filter, Finset.mem_symmDiff,
        Finset.mem_singleton, Finset.notMem_empty, false_and, or_false, not_false_eq_true, and_true]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ he₁_A⟩⟩
    rw [hEq, Finset.card_singleton]; decide
  let w : (intLatticeGraph d).Walk u₁ u₁ := e₁.append (wV.append (e₂.append wU))
  obtain ⟨L, hLsq, hCeq⟩ := exists_unitSquare_symmDiff_of_even_edges (walkEdgeXor w)
    (fun _ he ↦ w.edges_subset_edgeSet (walkEdgeXor_subset_edges w he))
    (fun v ↦ (even_card_filter_walkEdgeXor_iff w v).mpr Iff.rfl)
  have hw_even : Even ((walkEdgeXor w).filter (· ∈ A)).card := by
    rw [hCeq]
    refine even_card_filter_foldr_symmDiff L (· ∈ A) fun S hS ↦ ?_
    obtain ⟨x, i, j, hij, rfl⟩ := hLsq S hS
    obtain ⟨wsq, hwsqEq, hcoord⟩ := unitSquareEdges_eq_walkEdgeXor x i j hij
    rw [hwsqEq]
    exact hclique_even wsq Iff.rfl fun z₁ hz₁ z₂ hz₂ ↦ intLInfDist_le_iff.mpr fun t ↦ by
      rcases hcoord z₁ hz₁ t with h1 | h1 <;> rcases hcoord z₂ hz₂ t with h2 | h2 <;>
        (rw [h1, h2]; omega)
  have htail_even : Even ((walkEdgeXor (wV.append (e₂.append wU))).filter (· ∈ A)).card := by
    rw [walkEdgeXor_append, walkEdgeXor_append, even_card_filter_symmDiff]
    refine ⟨fun _ ↦ ?_, fun _ ↦ hwV_even⟩
    rw [even_card_filter_symmDiff]
    exact ⟨fun _ ↦ hwU_even, fun _ ↦ he₂_even⟩
  dsimp only [w] at hw_even
  rw [walkEdgeXor_append, even_card_filter_symmDiff] at hw_even
  exact he₁_not_even (hw_even.mpr htail_even)

/-- **Deuschel–Pisztora (1996) Boundary Connectivity Theorem**: if $U, V \subseteq \mathbb{Z}^d$
are disjoint sets such that $U$ induces a preconnected subgraph of
`Combinatorics.Grid.intStarGraph` $d$, $V$ induces a preconnected subgraph of
`SimpleGraph.intLatticeGraph` $d$, and every lattice neighbor of $V$ belongs to $U \cup V$, then
`outerVertexBoundary U V` induces a preconnected subgraph of `Combinatorics.Grid.intStarGraph`
$d$. -/
theorem isPreconnected_intStarGraph_outerVertexBoundary_of_starConnected {d : ℕ}
    {U V : Set (Fin d → ℤ)}
    (hdisj : Disjoint U V)
    (hU : ((intStarGraph d).induce U).Preconnected)
    (hV : ((intLatticeGraph d).induce V).Preconnected)
    (hclosed : ∀ ⦃v w : Fin d → ℤ⦄, v ∈ V → (intLatticeGraph d).Adj v w → w ∈ U ∨ w ∈ V) :
    ((intStarGraph d).induce (outerVertexBoundary U V)).Preconnected := by
  by_cases hUempty : U = ∅
  · subst hUempty; rintro ⟨_, hv⟩
    obtain ⟨_, _, hu, _⟩ := mem_outerVertexBoundary_iff.mp hv; exact False.elim hu
  · have hUne : U.Nonempty := Set.ne_empty_iff_nonempty.mp hUempty
    have hVc_pre := isPreconnected_intStarGraph_compl_of_closed hdisj hUne hU hclosed
    rw [show outerVertexBoundary U V = outerVertexBoundary Vᶜ (Vᶜ)ᶜ by
      rw [compl_compl, (outerBoundaries_compl_left_eq hdisj hclosed).1]]
    exact isPreconnected_intStarGraph_outerVertexBoundary_compl_of_starConnected hVc_pre
      (by rwa [compl_compl])

/-- **Kesten's (1982) Outer $*$-Boundary Connectivity Theorem (Complementary Form)**: if
$U \subseteq \mathbb{Z}^d$ induces a preconnected subgraph of `Combinatorics.Grid.intStarGraph` $d$
and $U^c$ induces a preconnected subgraph of `SimpleGraph.intLatticeGraph` $d$, then
`outerStarBoundary U Uᶜ` induces a preconnected subgraph of `SimpleGraph.intLatticeGraph` $d$. -/
theorem isPreconnected_intLatticeGraph_outerStarBoundary_compl_of_starConnected {d : ℕ}
    {U : Set (Fin d → ℤ)}
    (hU : ((intStarGraph d).induce U).Preconnected)
    (hUc : ((intLatticeGraph d).induce Uᶜ).Preconnected) :
    ((intLatticeGraph d).induce (outerStarBoundary U Uᶜ)).Preconnected := by
  let U4 : Set (Fin d → ℤ) := {z | ∃ u ∈ U, intLInfDist z ((4 : ℤ) • u) ≤ 2}
  have hU4_pre : ((intLatticeGraph d).induce U4).Preconnected := by
    have hball : ∀ {z u : Fin d → ℤ} (hu : u ∈ U) (hz : z ∈ U4),
        intLInfDist z ((4 : ℤ) • u) ≤ 2 →
        ((intLatticeGraph d).induce U4).Reachable ⟨z, hz⟩
          ⟨(4 : ℤ) • u, ⟨u, hu, by simp⟩⟩ := fun {z u} hu hz hdist ↦
      reachable_induce_of_mem_box z ((4 : ℤ) • u) hz fun w hw ↦ ⟨u, hu, intLInfDist_le_iff.mpr
        fun i ↦ by
          have hzi := (intLInfDist_le_iff.mp hdist) i; have hwi := hw i
          simp only [Pi.smul_apply, smul_eq_mul] at hzi hwi ⊢; omega⟩
    have hscale_walk : ∀ {a b : U} (p : ((intStarGraph d).induce U).Walk a b),
        ((intLatticeGraph d).induce U4).Reachable
          ⟨(4 : ℤ) • a.val, ⟨a.val, a.property, by simp⟩⟩ ⟨(4 : ℤ) • b.val, ⟨b.val, b.property, by
              simp⟩⟩ := by
      intro a b p; induction p with
      | nil => exact Reachable.rfl
      | @cons u₁ u₂ _ hadj_s _ ih =>
        have hadj' : (intStarGraph d).Adj u₁.val u₂.val := hadj_s
        let m : Fin d → ℤ := (2 : ℤ) • (u₁.val + u₂.val)
        have hm1 : intLInfDist m ((4 : ℤ) • u₁.val) ≤ 2 := intLInfDist_le_iff.mpr fun i ↦ by
          have := (intLInfDist_le_iff.mp (intStarGraph_adj_iff.mp hadj').le) i
          simp only [m, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; omega
        have hm2 : intLInfDist m ((4 : ℤ) • u₂.val) ≤ 2 := intLInfDist_le_iff.mpr fun i ↦ by
          have := (intLInfDist_le_iff.mp (intStarGraph_adj_iff.mp hadj').le) i
          simp only [m, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; omega
        have hmU4 : m ∈ U4 := ⟨u₁.val, u₁.property, hm1⟩
        exact (hball u₁.property hmU4 hm1).symm.trans ((hball u₂.property hmU4 hm2).trans ih)
    rintro ⟨z₁, u₁, hu₁, hz₁⟩ ⟨z₂, u₂, hu₂, hz₂⟩
    obtain ⟨pU⟩ := hU ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
    exact (hball hu₁ ⟨u₁, hu₁, hz₁⟩ hz₁).trans
      ((hscale_walk pU).trans (hball hu₂ ⟨u₂, hu₂, hz₂⟩ hz₂).symm)
  have hU4c_pre : ((intLatticeGraph d).induce U4ᶜ).Preconnected := by
    let ρ : (Fin d → ℤ) → Fin d → ℤ := fun y i ↦ (y i + 2) / 4
    have hρ_dist : ∀ y : Fin d → ℤ, intLInfDist y ((4 : ℤ) • ρ y) ≤ 2 := fun y ↦
      intLInfDist_le_iff.mpr fun i ↦ by simp only [ρ, Pi.smul_apply, smul_eq_mul]; omega
    have hρ_mem : ∀ {y : Fin d → ℤ}, y ∈ U4ᶜ → ρ y ∈ Uᶜ :=
      fun {y} hy hu ↦ hy ⟨ρ y, hu, hρ_dist y⟩
    have h4v_mem : ∀ {v : Fin d → ℤ}, v ∈ Uᶜ → (4 : ℤ) • v ∈ U4ᶜ := by
      rintro v hv ⟨u, huU, hdist⟩
      have huv : u = v := funext fun i ↦ by
        have := (intLInfDist_le_iff.mp hdist) i
        simp only [Pi.smul_apply, smul_eq_mul] at this; omega
      exact hv (huv ▸ huU)
    have hto_ρ : ∀ {y : Fin d → ℤ} (hy : y ∈ U4ᶜ),
        ((intLatticeGraph d).induce U4ᶜ).Reachable ⟨y, hy⟩
          ⟨(4 : ℤ) • ρ y, h4v_mem (hρ_mem hy)⟩ := fun {y} hy ↦
      reachable_induce_of_mem_box y ((4 : ℤ) • ρ y) hy fun z hz ⟨u, huU, hzu⟩ ↦
        hy ⟨u, huU, intLInfDist_le_iff.mpr fun i ↦ by
          have hzi := (intLInfDist_le_iff.mp hzu) i; have hbox_i := hz i
          simp only [ρ, Pi.smul_apply, smul_eq_mul] at hzi hbox_i ⊢; omega⟩
    have h4_walk : ∀ {a b : (Uᶜ : Set (Fin d → ℤ))}
        (p : ((intLatticeGraph d).induce Uᶜ).Walk a b),
        ((intLatticeGraph d).induce U4ᶜ).Reachable
          ⟨(4 : ℤ) • a.val, h4v_mem a.property⟩ ⟨(4 : ℤ) • b.val, h4v_mem b.property⟩ := by
      intro a b p; induction p with
      | nil => exact Reachable.rfl
      | @cons v₁ v₂ _ hadj_v _ ih =>
        have hadj' : (intLatticeGraph d).Adj v₁.val v₂.val := hadj_v
        have hseg : ((intLatticeGraph d).induce U4ᶜ).Reachable
            ⟨(4 : ℤ) • v₁.val, h4v_mem v₁.property⟩ ⟨(4 : ℤ) • v₂.val, h4v_mem v₂.property⟩ := by
          refine reachable_induce_of_mem_box ((4 : ℤ) • v₁.val) ((4 : ℤ) • v₂.val)
              (h4v_mem v₁.property)
            fun z hz ⟨u, huU, hzu⟩ ↦ ?_
          obtain ⟨i₀, heq, habs⟩ := intLatticeGraph_adj_iff_exists_unique_coord.mp hadj'
          have huj : ∀ j : Fin d, j ≠ i₀ → u j = v₁.val j := fun j hj ↦ by
            have hzj := hz j; have hzuj := (intLInfDist_le_iff.mp hzu) j; have hvj := heq j hj
            simp only [Pi.smul_apply, smul_eq_mul, ← hvj, min_self, max_self] at hzj hzuj; omega
          have hui₀ : u i₀ = v₁.val i₀ ∨ u i₀ = v₂.val i₀ := by
            have hzi := hz i₀; have hzui := (intLInfDist_le_iff.mp hzu) i₀
            simp only [Pi.smul_apply, smul_eq_mul] at hzi hzui
            simp only [← Int.natCast_natAbs] at habs; omega
          rcases hui₀ with h1 | h2
          · exact v₁.property ((funext fun j ↦
              if hj : j = i₀ then hj ▸ h1.symm else (huj j hj).symm) ▸ huU)
          · exact v₂.property ((funext fun j ↦
              if hj : j = i₀ then hj ▸ h2.symm else ((huj j hj).trans (heq j hj)).symm) ▸ huU)
        exact hseg.trans ih
    intro y₁ y₂
    obtain ⟨pV⟩ := hUc ⟨ρ y₁.val, hρ_mem y₁.property⟩ ⟨ρ y₂.val, hρ_mem y₂.property⟩
    exact (hto_ρ y₁.property).trans ((h4_walk pV).trans (hto_ρ y₂.property).symm)
  have hW4_pre : ((intStarGraph d).induce (outerVertexBoundary U4 U4ᶜ)).Preconnected :=
    isPreconnected_intStarGraph_outerVertexBoundary_compl hU4_pre hU4c_pre
  let Bstar := outerStarBoundary U Uᶜ
  let C : (Fin d → ℤ) → Set (Fin d → ℤ) := fun z ↦ {v | intLInfDist z ((4 : ℤ) • v) ≤ 2}
  have hC_sub : ∀ {z : Fin d → ℤ}, z ∈ outerVertexBoundary U4 U4ᶜ → C z ⊆ Bstar := by
    intro z hz v hvC
    obtain ⟨hzU4c, z', ⟨u, huU, hz'u⟩, hadj_zz'⟩ := mem_outerVertexBoundary_iff.mp hz
    have hvUc : v ∈ Uᶜ := fun hvU ↦ hzU4c ⟨v, hvU, hvC⟩
    have huv_le : intLInfDist u v ≤ 1 := intLInfDist_le_iff.mpr fun i ↦ by
      have h1 := (intLInfDist_le_iff.mp hvC) i; have h2 := (intLInfDist_le_iff.mp hz'u) i
      have h3 : (z' i - z i).natAbs ≤ 1 := by
        refine (natAbs_le_intLInfNorm (z' - z) i).trans ?_; rw [← intLInfDist_def]
        exact (intLInfDist_le_intL1Dist z' z).trans
          (intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hadj_zz').le
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2; omega
    have huv_ne0 : intLInfDist u v ≠ 0 := fun h0 ↦ hvUc (intLInfDist_eq_zero_iff.mp h0 ▸ huU)
    exact ⟨hvUc, u, huU, intStarGraph_adj_iff.mpr
      (Nat.le_antisymm huv_le (Nat.pos_of_ne_zero huv_ne0))⟩
  have hC_reach : ∀ {z : Fin d → ℤ} (hz : z ∈ outerVertexBoundary U4 U4ᶜ) {v₁ v₂ : Fin d → ℤ}
      (hv₁ : v₁ ∈ C z) (hv₂ : v₂ ∈ C z),
      ((intLatticeGraph d).induce Bstar).Reachable
        ⟨v₁, hC_sub hz hv₁⟩ ⟨v₂, hC_sub hz hv₂⟩ := fun {z} hz {v₁ v₂} hv₁ hv₂ ↦
    (reachable_induce_of_mem_box v₁ v₂ hv₁ fun w hw ↦ intLInfDist_le_iff.mpr fun i ↦ by
      have h1 := (intLInfDist_le_iff.mp hv₁) i; have h2 := (intLInfDist_le_iff.mp hv₂) i
      have hwi := hw i; simp only [Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢; omega).map
      (induceMono (hC_sub hz))
  have hC_inter : ∀ {z₁ z₂ : Fin d → ℤ}, (intStarGraph d).Adj z₁ z₂ →
      ∃ m : Fin d → ℤ, m ∈ C z₁ ∧ m ∈ C z₂ := fun {z₁ z₂} hadj_s ↦
    ⟨fun i ↦ (max (z₁ i) (z₂ i) + 1) / 4, intLInfDist_le_iff.mpr fun i ↦ by
        have := (intLInfDist_le_iff.mp (intStarGraph_adj_iff.mp hadj_s).le) i
        simp only [Pi.smul_apply, smul_eq_mul]; omega,
      intLInfDist_le_iff.mpr fun i ↦ by
        have := (intLInfDist_le_iff.mp (intStarGraph_adj_iff.mp hadj_s).le) i
        simp only [Pi.smul_apply, smul_eq_mul]; omega⟩
  have hex_W4 : ∀ {v : Fin d → ℤ}, v ∈ Bstar →
      ∃ z ∈ outerVertexBoundary U4 U4ᶜ, v ∈ C z := by
    rintro v ⟨hvUc, u, huU, hadj_uv⟩
    let a : Fin d → ℤ := (4 : ℤ) • v; let b : Fin d → ℤ := (2 : ℤ) • (u + v)
    have ha_notU4 : a ∈ U4ᶜ := fun ⟨u', hu'U, hdist⟩ ↦ hvUc <| (funext fun i ↦ by
      have := (intLInfDist_le_iff.mp hdist) i
      simp only [a, Pi.smul_apply, smul_eq_mul] at this; omega : u' = v) ▸ hu'U
    have hb_U4 : b ∈ U4 := ⟨u, huU, intLInfDist_le_iff.mpr fun i ↦ by
      have := (intLInfDist_le_iff.mp (intStarGraph_adj_iff.mp hadj_uv).le) i
      simp only [b, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; omega⟩
    let Q : Set (Fin d → ℤ) := {w | ∀ i : Fin d, min (a i) (b i) ≤ w i ∧ w i ≤ max (a i) (b i)}
    have haQ : a ∈ Q := fun _ ↦ ⟨min_le_left _ _, le_max_left _ _⟩
    obtain ⟨pQ⟩ := reachable_induce_of_mem_box a b haQ fun _ hw ↦ hw
    have hvCw : ∀ w : Q, v ∈ C w.val := fun w ↦ intLInfDist_le_iff.mpr fun i ↦ by
      have hwi := w.property i; have huv :=
          (intLInfDist_le_iff.mp (intStarGraph_adj_iff.mp hadj_uv).le) i
      simp only [a, b, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hwi ⊢; omega
    suffices ∀ {x y : Q} (r : ((intLatticeGraph d).induce Q).Walk x y),
        x.val ∈ U4ᶜ → y.val ∈ U4 → ∃ z ∈ outerVertexBoundary U4 U4ᶜ, v ∈ C z from
      this pQ ha_notU4 hb_U4
    intro x y r hxU4c hyU4; induction r with
    | nil => exact False.elim (hxU4c hyU4)
    | @cons x w _ hadj_xw _ ih =>
      by_cases hwU4 : w.val ∈ U4
      · exact ⟨x.val, mem_outerVertexBoundary_iff.mpr ⟨hxU4c, w.val, hwU4, hadj_xw.symm⟩, hvCw x⟩
      · exact ih hwU4 hyU4
  have hchain : ∀ {z₁ z₂ : outerVertexBoundary U4 U4ᶜ}
      (p : ((intStarGraph d).induce (outerVertexBoundary U4 U4ᶜ)).Walk z₁ z₂)
      {v₁ v₂ : Fin d → ℤ} (hv₁ : v₁ ∈ C z₁.val) (hv₂ : v₂ ∈ C z₂.val),
      ((intLatticeGraph d).induce Bstar).Reachable
        ⟨v₁, hC_sub z₁.property hv₁⟩ ⟨v₂, hC_sub z₂.property hv₂⟩ := by
    intro z₁ z₂ p; induction p with
    | @nil z₁ => intro v₁ v₂ hv₁ hv₂; exact hC_reach z₁.property hv₁ hv₂
    | @cons z₁ z' _ hadj_s _ ih =>
      intro v₁ v₂ hv₁ hv₂
      obtain ⟨m, hm₁, hm₂⟩ := hC_inter hadj_s
      exact (hC_reach z₁.property hv₁ hm₁).trans (ih hm₂ hv₂)
  rintro ⟨v₁, hv₁B⟩ ⟨v₂, hv₂B⟩
  obtain ⟨z₁, hz₁, hv₁C⟩ := hex_W4 hv₁B
  obtain ⟨z₂, hz₂, hv₂C⟩ := hex_W4 hv₂B
  obtain ⟨pW⟩ := hW4_pre ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
  exact hchain pW hv₁C hv₂C

/-- **Kesten's (1982) Outer $*$-Boundary Connectivity Theorem**: if $U, V \subseteq \mathbb{Z}^d$
are disjoint sets such that $U$ induces a preconnected subgraph of
`Combinatorics.Grid.intStarGraph` $d$, $V$ induces a preconnected subgraph of
`SimpleGraph.intLatticeGraph` $d$, and every lattice neighbor of $V$ belongs to $U \cup V$, then
`outerStarBoundary U V` induces a preconnected subgraph of `SimpleGraph.intLatticeGraph` $d$. -/
theorem isPreconnected_intLatticeGraph_outerStarBoundary_of_starConnected {d : ℕ}
    {U V : Set (Fin d → ℤ)}
    (hdisj : Disjoint U V)
    (hU : ((intStarGraph d).induce U).Preconnected)
    (hV : ((intLatticeGraph d).induce V).Preconnected)
    (hclosed : ∀ ⦃v w : Fin d → ℤ⦄, v ∈ V → (intLatticeGraph d).Adj v w → w ∈ U ∨ w ∈ V) :
    ((intLatticeGraph d).induce (outerStarBoundary U V)).Preconnected := by
  by_cases hUempty : U = ∅
  · subst hUempty; rintro ⟨_, hv⟩
    obtain ⟨_, _, hu, _⟩ := mem_outerStarBoundary_iff.mp hv; exact False.elim hu
  · have hUne : U.Nonempty := Set.ne_empty_iff_nonempty.mp hUempty
    have hVc_pre := isPreconnected_intStarGraph_compl_of_closed hdisj hUne hU hclosed
    rw [show outerStarBoundary U V = outerStarBoundary Vᶜ (Vᶜ)ᶜ by
      rw [compl_compl, (outerBoundaries_compl_left_eq hdisj hclosed).2]]
    exact isPreconnected_intLatticeGraph_outerStarBoundary_compl_of_starConnected hVc_pre
      (by rwa [compl_compl])

/-- For $d \ge 2$ and any finite nonempty subset $D \subseteq \mathbb{Z}^d$,
`outerVertexBoundary D (infiniteComplComponent D)` is nonempty. -/
theorem nonempty_outerVertexBoundary_infiniteComplComponent {d : ℕ} (hd : 2 ≤ d)
    {D : Set (Fin d → ℤ)} (hD : D.Finite) (hDne : D.Nonempty) :
    (outerVertexBoundary D (infiniteComplComponent D)).Nonempty := by
  obtain ⟨u₀, hu₀⟩ := hDne
  obtain ⟨v₀, hv₀⟩ := nonempty_infiniteComplComponent hd hD
  obtain ⟨w⟩ := (connected_intLatticeGraph d) v₀ u₀
  suffices ∀ {a b : Fin d → ℤ} (p : (intLatticeGraph d).Walk a b),
      a ∈ infiniteComplComponent D → b ∈ D →
      (outerVertexBoundary D (infiniteComplComponent D)).Nonempty from this w hv₀ hu₀
  intro a b p ha hb; induction p with
  | nil => exact False.elim (Set.disjoint_left.mp (disjoint_infiniteComplComponent D) hb ha)
  | @cons a c _ hadj _ ih =>
    rcases adj_mem_or_mem_infiniteComplComponent ha hadj with hcD | hcInf
    · exact ⟨a, mem_outerVertexBoundary_iff.mpr ⟨ha, c, hcD, hadj.symm⟩⟩
    · exact ih hcInf hb

/-- For $d \ge 2$ and any finite nonempty subset $D \subseteq \mathbb{Z}^d$,
`outerStarBoundary D (infiniteComplComponent D)` is nonempty. -/
theorem nonempty_outerStarBoundary_infiniteComplComponent {d : ℕ} (hd : 2 ≤ d)
    {D : Set (Fin d → ℤ)} (hD : D.Finite) (hDne : D.Nonempty) :
    (outerStarBoundary D (infiniteComplComponent D)).Nonempty :=
  (nonempty_outerVertexBoundary_infiniteComplComponent hd hD hDne).mono
    (outerVertexBoundary_subset_outerStarBoundary D (infiniteComplComponent D))

/-- **Deuschel–Pisztora Exterior Boundary Connectivity**: for $d \ge 2$ and any finite
$*$-preconnected subset $D \subseteq \mathbb{Z}^d$,
`outerVertexBoundary D (infiniteComplComponent D)` is $*$-preconnected. -/
theorem isPreconnected_intStarGraph_outerVertexBoundary_infiniteComplComponent {d : ℕ} (hd : 2 ≤ d)
    {D : Set (Fin d → ℤ)} (hD : D.Finite)
    (hDconn : ((intStarGraph d).induce D).Preconnected) :
    ((intStarGraph d).induce (outerVertexBoundary D (infiniteComplComponent D))).Preconnected :=
  isPreconnected_intStarGraph_outerVertexBoundary_of_starConnected
    (disjoint_infiniteComplComponent D) hDconn
    (isPreconnected_intLatticeGraph_infiniteComplComponent hd hD)
    fun _ _ hv hadj ↦ adj_mem_or_mem_infiniteComplComponent hv hadj

/-- **Kesten Exterior $*$-Boundary Connectivity**: for $d \ge 2$ and any finite $*$-preconnected
subset $D \subseteq \mathbb{Z}^d$, `outerStarBoundary D (infiniteComplComponent D)` is preconnected
in `SimpleGraph.intLatticeGraph` $d$. -/
theorem isPreconnected_intLatticeGraph_outerStarBoundary_infiniteComplComponent {d : ℕ}
    (hd : 2 ≤ d) {D : Set (Fin d → ℤ)} (hD : D.Finite)
    (hDconn : ((intStarGraph d).induce D).Preconnected) :
    ((intLatticeGraph d).induce (outerStarBoundary D (infiniteComplComponent D))).Preconnected :=
  isPreconnected_intLatticeGraph_outerStarBoundary_of_starConnected
    (disjoint_infiniteComplComponent D) hDconn
    (isPreconnected_intLatticeGraph_infiniteComplComponent hd hD)
    fun _ _ hv hadj ↦ adj_mem_or_mem_infiniteComplComponent hv hadj

end DeuschelPisztoraAndKesten

section Witnesses

/-- **Non-Vacuity & Sharpness Witness on $\mathbb{Z}^2$**: the diagonal pair
$D = \{0, 1\} = \{(0, 0), (1, 1)\} \subseteq \mathbb{Z}^2$ is finite, nonempty, and preconnected in
`intStarGraph 2` yet disconnected in `intLatticeGraph 2`; its exterior vertex boundary is nonempty
and `intStarGraph 2`-preconnected, its exterior $*$-boundary is nonempty and
`intLatticeGraph 2`-preconnected, and $-1 = (-1, -1)$ lies in its exterior $*$-boundary but not in
its exterior vertex boundary. -/
theorem witness_diagonalPair_starBoundary :
    let D : Set (Fin 2 → ℤ) := {0, 1}
    D.Finite ∧ D.Nonempty ∧
    ((intStarGraph 2).induce D).Preconnected ∧
    ¬ ((intLatticeGraph 2).induce D).Preconnected ∧
    (outerVertexBoundary D (infiniteComplComponent D)).Nonempty ∧
    ((intStarGraph 2).induce (outerVertexBoundary D (infiniteComplComponent D))).Preconnected ∧
    (outerStarBoundary D (infiniteComplComponent D)).Nonempty ∧
    ((intLatticeGraph 2).induce (outerStarBoundary D (infiniteComplComponent D))).Preconnected ∧
    (-1 : Fin 2 → ℤ) ∈ outerStarBoundary D (infiniteComplComponent D) \
      outerVertexBoundary D (infiniteComplComponent D) := by
  intro D
  have hDfin : D.Finite := (Set.finite_singleton _).insert _
  have hDne : D.Nonempty := ⟨0, Set.mem_insert _ _⟩
  have hadj_star : (intStarGraph 2).Adj 0 1 := by
    rw [intStarGraph_adj_iff]
    refine le_antisymm (intLInfDist_le_iff.mpr fun _ ↦ by simp) ?_
    have h := natAbs_le_intLInfNorm ((0 : Fin 2 → ℤ) - 1) 0
    rw [intLInfDist_def]; simpa using h
  have hDstar : ((intStarGraph 2).induce D).Preconnected := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    simp only [D, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Reachable.rfl
    · exact Adj.reachable hadj_star
    · exact Adj.reachable hadj_star.symm
    · exact Reachable.rfl
  have hDnotLat : ¬ ((intLatticeGraph 2).induce D).Preconnected := by
    intro hlat
    have h0 : (0 : Fin 2 → ℤ) ∈ D := Set.mem_insert _ _
    have h1 : (1 : Fin 2 → ℤ) ∈ D := Set.mem_insert_of_mem _ (Set.mem_singleton _)
    obtain ⟨p⟩ := hlat ⟨0, h0⟩ ⟨1, h1⟩
    have hne : (⟨0, h0⟩ : D) ≠ ⟨1, h1⟩ := fun h ↦ by
      have := congr_fun (congrArg Subtype.val h) 0; simp at this
    have hadj : (intLatticeGraph 2).Adj 0 p.snd.val := p.adj_snd fun h ↦ hne (Walk.Nil.eq h)
    have hp2 := p.snd.property
    simp only [D, Set.mem_insert_iff, Set.mem_singleton_iff] at hp2
    rcases hp2 with hEq | hEq
    · exact hadj.ne hEq.symm
    · rw [hEq, intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_def, intL1Norm_def] at hadj
      rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide] at hadj
      simp at hadj
  have hsub_ball : D ⊆ (intLInfBall (1 : Fin 2 → ℤ) 1 : Set (Fin 2 → ℤ)) := by
    intro x hx
    simp only [D, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [Finset.mem_coe, mem_intLInfBall]
    rcases hx with rfl | rfl
    · exact intLInfDist_le_iff.mpr fun _ ↦ by simp
    · simp
  have hm_inf : (-1 : Fin 2 → ℤ) ∈ infiniteComplComponent D := by
    refine compl_intLInfBall_subset_infiniteComplComponent le_rfl hsub_ball ?_
    rw [Set.mem_compl_iff, Finset.mem_coe, mem_intLInfBall]
    intro hle; have h0 := (intLInfDist_le_iff.mp hle) 0; simp at h0
  have hm_star : (-1 : Fin 2 → ℤ) ∈ outerStarBoundary D (infiniteComplComponent D) := by
    refine ⟨hm_inf, 0, Set.mem_insert _ _, ?_⟩
    rw [intStarGraph_adj_iff]
    refine le_antisymm (intLInfDist_le_iff.mpr fun _ ↦ by simp) ?_
    have h := natAbs_le_intLInfNorm ((0 : Fin 2 → ℤ) - (-1)) 0
    rw [intLInfDist_def]; simpa using h
  have hm_notVert : (-1 : Fin 2 → ℤ) ∉ outerVertexBoundary D (infiniteComplComponent D) := by
    intro hmem
    obtain ⟨_, u, hu, hadj⟩ := mem_outerVertexBoundary_iff.mp hmem
    simp only [D, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rw [intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_def, intL1Norm_def] at hadj
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide] at hadj
    rcases hu with rfl | rfl <;> simp at hadj
  exact ⟨hDfin, hDne, hDstar, hDnotLat,
    nonempty_outerVertexBoundary_infiniteComplComponent le_rfl hDfin hDne,
    isPreconnected_intStarGraph_outerVertexBoundary_infiniteComplComponent le_rfl hDfin hDstar,
    nonempty_outerStarBoundary_infiniteComplComponent le_rfl hDfin hDne,
    isPreconnected_intLatticeGraph_outerStarBoundary_infiniteComplComponent le_rfl hDfin hDstar,
    ⟨hm_star, hm_notVert⟩⟩

end Witnesses

end Combinatorics.Grid
