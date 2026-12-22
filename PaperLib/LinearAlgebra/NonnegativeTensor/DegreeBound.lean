module

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.LinearAlgebra.NonnegativeTensor.Reachability
public import PaperLib.LinearAlgebra.NonnegativeTensor.WielandtMatrix

/-!
# Digraph Conditions, Yuan–He–You Degree Bound, and Matrix Primitive Indices

Layer 3 theory completing `PaperLib.LinearAlgebra.NonnegativeTensor.Reachability` and
`PaperLib.LinearAlgebra.NonnegativeTensor.WielandtMatrix`:

1. **Reversed support digraph properties** (`Hypermatrix.IsPrimitive.one_le_outDegree`,
   `Hypermatrix.IsPrimitive.outNeighborSet_ne_singleton`,
   `Hypermatrix.IsPrimitive.exists_two_le_outDegree`):
   for every primitive hypermatrix `A` of order `m ≥ 2` on finite `V`, in
   `D = (A.majorizationMatrix).supportDigraph.reverse`, every vertex has out-degree at least `1`,
   no vertex has `{j}` as its out-neighborhood when `2 ≤ Fintype.card V`, and at least one
   vertex has out-degree at least `2`.
2. **Yuan–He–You primitive degree bound**
   (`Hypermatrix.IsPrimitive.primitiveDegree_le_sq_sub_one_add_one`):
   for every primitive order-`m` (`2 ≤ m`) hypermatrix `A` on nonempty finite `V`,
   `A.primitiveDegree ≤ (Fintype.card V - 1) ^ 2 + 1`.
3. **Matrix reachability, order-`2` bridge, and Wielandt's bound**:
   `Matrix.reachSet`, `Matrix.mem_reachSet_iff_nonempty_arrowWalk`, order-`2` bridge via
   `Hypermatrix.ofMatrix` (`Hypermatrix.ofMatrix_isPrimitive_iff`,
   `Hypermatrix.ofMatrix_primitiveDegree`), and Wielandt's matrix bound
   `Matrix.IsPrimitive.primitiveIndex_le_sq_sub_one_add_one`.
4. **Concrete `Fin 3` witnesses**:
   `Hypermatrix.wielandtOrderThreeFinThree` attaining `(3 - 1) ^ 2 + 1 = 5`, and
   `Hypermatrix.cyclicOrderThreeFinThree` showing positive out-degree everywhere is insufficient
   for primitivity.

## Main declarations

* `Hypermatrix.outNeighborSet_majorizationMatrix_supportDigraph_reverse`,
  `Hypermatrix.outDegree_majorizationMatrix_supportDigraph_reverse`,
  `Hypermatrix.IsPrimitive.one_le_outDegree`,
  `Hypermatrix.IsPrimitive.outNeighborSet_ne_singleton`,
  `Hypermatrix.IsPrimitive.exists_two_le_outDegree`
* `Hypermatrix.IsPrimitive.indexPrimitiveDegree_le_sq_sub_one_add_one`,
  `Hypermatrix.IsPrimitive.primitiveDegree_le_sq_sub_one_add_one`
* `Matrix.reachSet`, `Matrix.mem_reachSet_iff_nonempty_arrowWalk`,
  `Matrix.primitiveIndex_eq_zero_of_nonneg_of_not_isPrimitive`,
  `Hypermatrix.ofMatrix_isPrimitive_iff`, `Hypermatrix.ofMatrix_primitiveDegree`,
  `Matrix.IsPrimitive.primitiveIndex_le_sq_sub_one_add_one`
* `Hypermatrix.wielandtOrderThreeFinThree`,
  `Hypermatrix.primitiveDegree_wielandtOrderThreeFinThree`,
  `Hypermatrix.cyclicOrderThreeFinThree`,
  `Hypermatrix.not_isPrimitive_cyclicOrderThreeFinThree`

## References

* Zilong He, Pingzhi Yuan, Lihua You, *On the exponent set of nonnegative primitive tensors*,
  arXiv:1404.1567 (2014) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace Hypermatrix

/-! ### Section 1: Reversed support digraph conditions -/

section DigraphConditions

variable {m : ℕ} {V : Type*}

private lemma exists_first_arrow {D : Digraph V} :
    ∀ {s t : V} (p : TauCeti.ArrowWalk D.AdjHom s t), 0 < p.length →
      ∃ w : V, ∃ e : D.AdjHom s w, ∃ q : TauCeti.ArrowWalk D.AdjHom w t,
        p = ((TauCeti.ArrowWalk.nil s).cons e).comp q := by
  intro s t p hp
  induction p with
  | nil => exact absurd hp (lt_irrefl 0)
  | @cons x y p' e ih =>
    cases p' with
    | nil => exact ⟨y, e, TauCeti.ArrowWalk.nil y, rfl⟩
    | cons p'' e'' =>
      obtain ⟨w, e', q, hcomp⟩ := ih (by simp)
      refine ⟨w, e', q.cons e, ?_⟩
      rw [hcomp]
      exact (@Quiver.Path.comp_cons V ⟨D.AdjHom⟩ s w x y _ q e).symm

private lemma exists_arrowWalk_length (D : Digraph V) (hstep : ∀ v : V, ∃ w : V, D.Adj v w)
    (j : V) (n : ℕ) : ∃ v : V, ∃ p : TauCeti.ArrowWalk D.AdjHom j v, p.length = n := by
  induction n with
  | zero => exact ⟨j, TauCeti.ArrowWalk.nil j, rfl⟩
  | succ n ih =>
    obtain ⟨v, p, hp⟩ := ih
    obtain ⟨w, hw⟩ := hstep v
    exact ⟨w, p.cons ⟨hw⟩, by simp [hp]⟩

private lemma exists_isCycle_of_not_isPath {D : Digraph V} :
    ∀ {j v : V} (p : TauCeti.ArrowWalk D.AdjHom j v), ¬ p.IsPath →
      ∃ y : V, ∃ (q : TauCeti.ArrowWalk D.AdjHom j y) (c : TauCeti.ArrowWalk D.AdjHom y y),
        c.IsCycle ∧ q.length + c.length ≤ p.length := by
  intro j v p hp
  induction p with
  | nil => exact absurd (TauCeti.ArrowWalk.isPath_nil j) hp
  | @cons x y p' e ih =>
    by_cases hp' : TauCeti.ArrowWalk.IsPath p'
    · have hy : y ∈ TauCeti.ArrowWalk.vertices p' := by
        by_contra hnot
        have hpath : TauCeti.ArrowWalk.IsPath (TauCeti.ArrowWalk.cons p' e) := by
          rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons]
          rw [TauCeti.ArrowWalk.isPath_def] at hp'
          exact hp'.concat hnot
        exact hp hpath
      obtain ⟨q₁_raw, q₂_raw, hcomp_raw⟩ :=
        @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ j x p' y hy
      let q₁ : TauCeti.ArrowWalk D.AdjHom j y := q₁_raw
      let q₂ : TauCeti.ArrowWalk D.AdjHom y x := q₂_raw
      have hcomp : p' = q₁.comp q₂ := hcomp_raw
      have hq₂_path : q₂.IsPath :=
        TauCeti.ArrowWalk.IsPath.of_comp_right (hcomp ▸ hp')
      refine ⟨y, q₁, q₂.cons e, hq₂_path.isCycle_cons e, ?_⟩
      have hlen : TauCeti.ArrowWalk.length p' = q₁.length + q₂.length := by
        rw [hcomp]
        exact @Quiver.Path.length_comp V ⟨D.AdjHom⟩ j y q₁ x q₂
      change q₁.length + (q₂.length + 1) ≤ TauCeti.ArrowWalk.length p' + 1
      omega
    · obtain ⟨z, q, c, hc, hle⟩ := ih hp'
      exact ⟨z, q, c, hc, Nat.le_trans hle (Nat.le_succ _)⟩

variable [Fintype V]

/-- For `1 ≤ m`, the out-neighborhood of `j` in `A.majorizationMatrix.supportDigraph.reverse`
coincides with `reachSet A 1 j`. -/
theorem outNeighborSet_majorizationMatrix_supportDigraph_reverse (hm : 1 ≤ m)
    (A : Hypermatrix m V ℝ) (j : V) :
    (A.majorizationMatrix.supportDigraph.reverse).outNeighborSet j = (reachSet A 1 j : Set V) := by
  ext u
  rw [Finset.mem_coe, mem_reachSet_one_iff hm, Digraph.mem_outNeighborSet_iff,
    Digraph.reverse_adj, Matrix.supportDigraph_adj]

/-- For `1 ≤ m`, the out-degree of `j` in `A.majorizationMatrix.supportDigraph.reverse` equals
`(reachSet A 1 j).card`. -/
theorem outDegree_majorizationMatrix_supportDigraph_reverse (hm : 1 ≤ m)
    (A : Hypermatrix m V ℝ) (j : V) :
    (A.majorizationMatrix.supportDigraph.reverse).outDegree j = (reachSet A 1 j).card := by
  classical
  rw [Digraph.outDegree_def, outNeighborSet_majorizationMatrix_supportDigraph_reverse hm,
    Set.ncard_coe_finset]

private lemma reachSet_empty_of_one_empty (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} {j : V}
    (h1 : reachSet A 1 j = ∅) : ∀ k : ℕ, 1 ≤ k → reachSet A k j = ∅ := by
  intro k hk
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction k' with
  | zero => exact h1
  | succ k' ih =>
    rw [reachSet_succ, ih]
    ext u
    simp only [Finset.notMem_empty, iff_false]
    rw [mem_supportStep_iff]
    rintro ⟨idx, -, hrest, -⟩
    have h1ne : (⟨1, by omega⟩ : Fin m).val ≠ 0 := by simp
    exact Finset.notMem_empty _ (hrest ⟨1, by omega⟩ h1ne)

private lemma reachSet_fixed_singleton {A : Hypermatrix m V ℝ} {j : V}
    (h1 : reachSet A 1 j = {j}) : ∀ k : ℕ, 1 ≤ k → reachSet A k j = {j} := by
  intro k hk
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction k' with
  | zero => exact h1
  | succ k' ih =>
    rw [reachSet_succ, ih, ← reachSet_zero A j, ← reachSet_succ]
    exact h1

/-- For a primitive order-`m` (`2 ≤ m`) hypermatrix `A`, every vertex `j : V` has out-degree at
least `1` in `(A.majorizationMatrix).supportDigraph.reverse`. -/
theorem IsPrimitive.one_le_outDegree (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsPrimitive) (j : V) :
    1 ≤ (A.majorizationMatrix.supportDigraph.reverse).outDegree j := by
  classical
  rw [outDegree_majorizationMatrix_supportDigraph_reverse (by omega)]
  by_contra hlt
  have hcard0 : (reachSet A 1 j).card = 0 := by omega
  have h1 : reachSet A 1 j = ∅ := Finset.card_eq_zero.mp hcard0
  have hγ := hA.primitiveDegree_pos
  have hfull : reachSet A A.primitiveDegree j = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun u ↦
      (mem_reachSet_iff_majorizationMatrix_shaoPow_pos (by omega) hA.1 hγ u j).mpr
        (hA.majorizationMatrix_shaoPow_primitiveDegree_pos hm u j)
  rw [reachSet_empty_of_one_empty hm h1 A.primitiveDegree hγ] at hfull
  exact False.elim (Finset.notMem_empty j (hfull.symm ▸ Finset.mem_univ j))

/-- When `2 ≤ Fintype.card V` and `A` (`2 ≤ m`) is primitive, no vertex `j : V` has
out-neighborhood `{j}` in `(A.majorizationMatrix).supportDigraph.reverse`. -/
theorem IsPrimitive.outNeighborSet_ne_singleton (hm : 2 ≤ m)
    (hn : 2 ≤ Fintype.card V) {A : Hypermatrix m V ℝ} (hA : A.IsPrimitive) (j : V) :
    (A.majorizationMatrix.supportDigraph.reverse).outNeighborSet j ≠ {j} := by
  classical
  intro hEq
  rw [outNeighborSet_majorizationMatrix_supportDigraph_reverse (by omega)] at hEq
  have h1 : reachSet A 1 j = {j} := Finset.coe_inj.mp (by simpa using hEq)
  have hγ := hA.primitiveDegree_pos
  have hfull : reachSet A A.primitiveDegree j = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun u ↦
      (mem_reachSet_iff_majorizationMatrix_shaoPow_pos (by omega) hA.1 hγ u j).mpr
        (hA.majorizationMatrix_shaoPow_primitiveDegree_pos hm u j)
  rw [reachSet_fixed_singleton h1 A.primitiveDegree hγ] at hfull
  have hcard := congrArg Finset.card hfull
  simp only [Finset.card_singleton, Finset.card_univ] at hcard
  omega

private lemma mem_reachSet_of_arrowWalk (hm : 1 ≤ m) {A : Hypermatrix m V ℝ} {u v : V}
    (p : TauCeti.ArrowWalk (A.majorizationMatrix.supportDigraph.reverse).AdjHom u v) :
    v ∈ reachSet A p.length u := by
  let _ : Quiver V := ⟨A.majorizationMatrix.supportDigraph.reverse.AdjHom⟩
  induction p with
  | nil => rw [TauCeti.ArrowWalk.length]; simp [reachSet_zero]
  | @cons x y q e ih =>
    have hadj : 0 < A.majorizationMatrix y x := by simpa using e.down
    have hmem : y ∈ reachSet A 1 x := (mem_reachSet_one_iff hm A y x).mpr hadj
    change y ∈ reachSet A (q.length + 1) u
    rw [reachSet_succ]
    have hy : y ∈ supportStep A {x} := by simpa [reachSet_succ, reachSet_zero] using hmem
    exact supportStep_mono (Finset.singleton_subset_iff.mpr ih) hy

private lemma reachSet_add_subset (A : Hypermatrix m V ℝ) {j w : V} {d : ℕ}
    (hw : w ∈ reachSet A d j) (t : ℕ) :
    reachSet A t w ⊆ reachSet A (d + t) j := by
  simp only [reachSet] at hw ⊢
  rw [add_comm d t, Function.iterate_add_apply]
  have hmono : Monotone ((supportStep A)^[t]) := by
    induction t with
    | zero => exact monotone_id
    | succ t ih =>
      intro S T hST
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact supportStep_mono (ih hST)
  exact hmono (Finset.singleton_subset_iff.mpr hw)

private lemma exists_two_le_outDegree_of_isCycle (hm : 2 ≤ m)
    (hn : 2 ≤ Fintype.card V) {A : Hypermatrix m V ℝ} (hA : A.IsPrimitive) {v₀ : V}
    (c : TauCeti.ArrowWalk (A.majorizationMatrix.supportDigraph.reverse).AdjHom v₀ v₀)
    (hc : c.IsCycle) :
    ∃ w ∈ c.vertices,
      2 ≤ (A.majorizationMatrix.supportDigraph.reverse).outDegree w := by
  classical
  let D := A.majorizationMatrix.supportDigraph.reverse
  obtain ⟨hc_pos, hc_nodup⟩ := (TauCeti.ArrowWalk.isCycle_def c).mp hc
  by_contra hno
  push Not at hno
  have hstep : ∀ v ∈ c.vertices, ∃ w ∈ c.vertices, reachSet A 1 v = {w} := by
    intro v hv
    have hlt : (A.majorizationMatrix.supportDigraph.reverse).outDegree v < 2 := hno v hv
    have hge : 1 ≤ (A.majorizationMatrix.supportDigraph.reverse).outDegree v :=
      hA.one_le_outDegree hm v
    have hcard : (reachSet A 1 v).card = 1 := by
      rw [← outDegree_majorizationMatrix_supportDigraph_reverse (by omega) A v]
      omega
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard
    have hw_mem : w ∈ c.vertices := by
      obtain ⟨c₁_raw, c₂_raw, hcomp_raw⟩ :=
        @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ v₀ v₀ c v hv
      let c₁ : TauCeti.ArrowWalk D.AdjHom v₀ v := c₁_raw
      let c₂ : TauCeti.ArrowWalk D.AdjHom v v₀ := c₂_raw
      have hcomp : c = c₁.comp c₂ := hcomp_raw
      have hnext : ∃ u ∈ c.vertices, Nonempty (D.AdjHom v u) := by
        by_cases hc₂ : 0 < c₂.length
        · obtain ⟨u, e, q, hce⟩ := exists_first_arrow c₂ hc₂
          have hu_c₂ : u ∈ c₂.vertices := by
            rw [hce, TauCeti.ArrowWalk.vertices_nil_cons_comp]
            exact List.mem_cons_of_mem _ (@Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ _ _ q)
          have hu_c : u ∈ c.vertices := by
            rw [hcomp, TauCeti.ArrowWalk.vertices_comp]
            exact List.mem_append_right _ hu_c₂
          exact ⟨u, hu_c, ⟨e⟩⟩
        · obtain rfl : v = v₀ := @Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ v v₀ c₂
            (Nat.eq_zero_of_not_pos hc₂)
          obtain ⟨u, e, q, hce⟩ := exists_first_arrow c hc_pos
          have hu_c : u ∈ c.vertices := by
            rw [hce, TauCeti.ArrowWalk.vertices_nil_cons_comp]
            exact List.mem_cons_of_mem _ (@Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ _ _ q)
          exact ⟨u, hu_c, ⟨e⟩⟩
      obtain ⟨u, hu_c, ⟨eu⟩⟩ := hnext
      have hu_mem : u ∈ reachSet A 1 v := by
        simpa using mem_reachSet_of_arrowWalk (by omega) ((TauCeti.ArrowWalk.nil v).cons eu)
      rw [hw_eq, Finset.mem_singleton] at hu_mem
      rwa [← hu_mem]
    exact ⟨w, hw_mem, hw_eq⟩
  have hsingle : ∀ k : ℕ, 1 ≤ k → ∃ u ∈ c.vertices, reachSet A k v₀ = {u} := by
    intro k hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    clear hk
    induction k' with
    | zero => exact hstep v₀ (@Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ v₀ v₀ c)
    | succ k' ih =>
      obtain ⟨u, hu, hreach⟩ := ih
      obtain ⟨w, hw, hw1⟩ := hstep u hu
      refine ⟨w, hw, ?_⟩
      rw [reachSet_succ, hreach, ← reachSet_zero A u, ← reachSet_succ, hw1]
  obtain ⟨u, -, hfull_eq⟩ := hsingle A.primitiveDegree hA.primitiveDegree_pos
  have hfull : reachSet A A.primitiveDegree v₀ = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun x ↦
      (mem_reachSet_iff_majorizationMatrix_shaoPow_pos (by omega) hA.1
        hA.primitiveDegree_pos x v₀).mpr
        (hA.majorizationMatrix_shaoPow_primitiveDegree_pos hm x v₀)
  rw [hfull] at hfull_eq
  have hcard := congrArg Finset.card hfull_eq
  simp only [Finset.card_univ, Finset.card_singleton] at hcard
  omega

/-- When `2 ≤ Fintype.card V` and `A` (`2 ≤ m`) is primitive, at least one vertex has out-degree
at least `2` in `(A.majorizationMatrix).supportDigraph.reverse`. -/
theorem IsPrimitive.exists_two_le_outDegree (hm : 2 ≤ m)
    (hn : 2 ≤ Fintype.card V) {A : Hypermatrix m V ℝ} (hA : A.IsPrimitive) :
    ∃ w : V, 2 ≤ (A.majorizationMatrix.supportDigraph.reverse).outDegree w := by
  let D := A.majorizationMatrix.supportDigraph.reverse
  have hV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨j⟩ := hV
  have hstep : ∀ v : V, ∃ w : V, D.Adj v w := fun v ↦ by
    have hd : 0 < D.outDegree v := Nat.lt_of_lt_of_le Nat.zero_lt_one (hA.one_le_outDegree hm v)
    exact Digraph.outDegree_pos_iff.mp hd
  obtain ⟨v, p, hp⟩ := exists_arrowWalk_length D hstep j (Fintype.card V)
  have hnot_path : ¬ p.IsPath := by
    intro hpath
    have hnodup : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp hpath
    have hlen : p.vertices.length ≤ Fintype.card V := hnodup.length_le_card
    have hvlen : p.vertices.length = p.length + 1 :=
      @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ j v p
    omega
  obtain ⟨y, _, c, hc, -⟩ := exists_isCycle_of_not_isPath p hnot_path
  obtain ⟨w, -, hw⟩ := exists_two_le_outDegree_of_isCycle hm hn hA c hc
  exact ⟨w, hw⟩

end DigraphConditions

/-! ### Section 2: Yuan–He–You primitive degree bound `γ(A) ≤ (n - 1)^2 + 1` -/

section DegreeBound

variable {m : ℕ} {V : Type*} [Fintype V]

private lemma exists_cycle_witness_of_isPrimitive (hm : 2 ≤ m)
    (hn : 2 ≤ Fintype.card V) {A : Hypermatrix m V ℝ} (hA : A.IsPrimitive) (j : V) :
    ∃ w : V, ∃ d s : ℕ, d ≤ Fintype.card V - 1 ∧ 1 ≤ s ∧ s ≤ Fintype.card V - 1 ∧
      2 ≤ (reachSet A 1 w).card ∧ w ∈ reachSet A d j ∧ w ∈ reachSet A s w := by
  classical
  let D := A.majorizationMatrix.supportDigraph.reverse
  let n := Fintype.card V
  have hstep : ∀ v : V, ∃ w : V, D.Adj v w := fun v ↦
    Digraph.outDegree_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hA.one_le_outDegree hm v))
  obtain ⟨v, p, hp⟩ := exists_arrowWalk_length D hstep j n
  have hnot_path : ¬ p.IsPath := by
    intro hpath
    have hnodup : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp hpath
    have hlen : p.vertices.length ≤ Fintype.card V := hnodup.length_le_card
    have hvlen : p.vertices.length = p.length + 1 :=
      @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ j v p
    omega
  obtain ⟨y, q₁, c, hc, hlen⟩ := exists_isCycle_of_not_isPath p hnot_path
  obtain ⟨hc_pos, hc_nodup⟩ := (TauCeti.ArrowWalk.isCycle_def c).mp hc
  rw [hp] at hlen
  obtain ⟨w, hw_c, hw_deg⟩ := exists_two_le_outDegree_of_isCycle hm hn hA c hc
  have hw_card : 2 ≤ (reachSet A 1 w).card := by
    rwa [← outDegree_majorizationMatrix_supportDigraph_reverse (by omega) A w]
  obtain ⟨c₁_raw, c₂_raw, hc_eq_raw⟩ :=
    @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ y y c w hw_c
  let c₁ : TauCeti.ArrowWalk D.AdjHom y w := c₁_raw
  let c₂ : TauCeti.ArrowWalk D.AdjHom w y := c₂_raw
  have hc_eq : c = c₁.comp c₂ := hc_eq_raw
  have hc_len : c.length = c₁.length + c₂.length := by
    rw [hc_eq]; exact @Quiver.Path.length_comp V ⟨D.AdjHom⟩ y w c₁ y c₂
  have hc_tl_len : c.vertices.tail.length = c.length := by
    have hvl : c.vertices.length = c.length + 1 :=
      @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ y y c
    rw [List.length_tail, hvl]
    simp
  have hc_le_n : c.length ≤ n := by
    have hcard_nodup : c.vertices.tail.length ≤ n := hc_nodup.length_le_card
    omega
  have hw_reach_d : ∃ d ≤ n - 1, w ∈ reachSet A d j := by
    by_cases hwy : w = y
    · subst hwy
      exact ⟨q₁.length, by omega, mem_reachSet_of_arrowWalk (by omega) q₁⟩
    · have hc₂_pos : 0 < c₂.length :=
        Nat.pos_of_ne_zero fun h0 ↦ hwy (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ w y c₂ h0)
      refine ⟨(q₁.comp c₁).length, ?_, mem_reachSet_of_arrowWalk (by omega) (q₁.comp c₁)⟩
      have hcomp_len : (q₁.comp c₁).length = q₁.length + c₁.length :=
        @Quiver.Path.length_comp V ⟨D.AdjHom⟩ j y q₁ w c₁
      omega
  obtain ⟨d, hd, hwd⟩ := hw_reach_d
  by_cases hc_lt : c.length ≤ n - 1
  · refine ⟨w, d, c.length, hd, hc_pos, hc_lt, hw_card, hwd, ?_⟩
    have hc' : (c₂.comp c₁).length = c.length := by
      have hlen' : (c₂.comp c₁).length = c₂.length + c₁.length :=
        @Quiver.Path.length_comp V ⟨D.AdjHom⟩ w y c₂ w c₁
      omega
    exact hc' ▸ mem_reachSet_of_arrowWalk (by omega) (c₂.comp c₁)
  · have hc_eq_n : c.length = n := by omega
    let c' : TauCeti.ArrowWalk D.AdjHom w w := c₂.comp c₁
    have hc'_len : c'.length = n := by
      change (c₂.comp c₁).length = n
      have hlen' : (c₂.comp c₁).length = c₂.length + c₁.length :=
        @Quiver.Path.length_comp V ⟨D.AdjHom⟩ w y c₂ w c₁
      omega
    obtain ⟨w₁, e₀, p_tail, hc'_eq⟩ := exists_first_arrow c' (by omega)
    have hcard_c : c.vertices.tail.toFinset = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [List.toFinset_card_of_nodup hc_nodup]
      change c.vertices.tail.length = n
      omega
    have hex_u : ∃ u ∈ reachSet A 1 w, u ≠ w₁ := by
      by_contra hsub
      push Not at hsub
      have hle1 : (reachSet A 1 w).card ≤ 1 :=
        (Finset.card_le_card (Finset.subset_singleton_iff'.mpr fun u hu ↦ hsub u hu)).trans
          (Finset.card_singleton w₁).le
      omega
    obtain ⟨u, hu_reach, hu_ne⟩ := hex_u
    have eu_adj : D.Adj w u := by
      rw [mem_reachSet_one_iff (by omega)] at hu_reach
      simpa [D] using hu_reach
    by_cases huw : u = w
    · have hew : D.Adj w w := huw ▸ eu_adj
      refine ⟨w, d, 1, hd, le_rfl, by dsimp [n] at *; omega, hw_card, hwd, ?_⟩
      exact mem_reachSet_of_arrowWalk (by omega) ((TauCeti.ArrowWalk.nil w).cons ⟨hew⟩)
    · have hu_c' : u ∈ c'.vertices := by
        have hu_c : u ∈ c.vertices := List.mem_of_mem_tail (by
          rw [← List.mem_toFinset, hcard_c]; exact Finset.mem_univ u)
        rw [hc_eq, TauCeti.ArrowWalk.vertices_comp, List.mem_append] at hu_c
        dsimp [c']
        rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append]
        rcases hu_c with h1 | h2
        · exact Or.inr (List.mem_of_mem_dropLast h1)
        · by_cases hdrop : u ∈ c₂.vertices.dropLast
          · exact Or.inl hdrop
          · have hlast : u = y := by
              have hdl := @Quiver.Path.dropLast_append_end_eq V ⟨D.AdjHom⟩ w y c₂
              change c₂.vertices.dropLast ++ [y] = TauCeti.ArrowWalk.vertices c₂ at hdl
              rw [← hdl, List.mem_append, List.mem_singleton] at h2
              exact h2.resolve_left hdrop
            exact Or.inr (hlast ▸ @Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ y w c₁)
      obtain ⟨p₁_raw, p₂_raw, hp_eq_raw⟩ :=
        @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ w w c' u hu_c'
      let p₁ : TauCeti.ArrowWalk D.AdjHom w u := p₁_raw
      let p₂ : TauCeti.ArrowWalk D.AdjHom u w := p₂_raw
      have hp_eq : c' = p₁.comp p₂ := hp_eq_raw
      have hp_len : p₁.length + p₂.length = n := by
        rw [← hc'_len, hp_eq]
        exact (@Quiver.Path.length_comp V ⟨D.AdjHom⟩ w u p₁ w p₂).symm
      have hp₁_ne0 : p₁.length ≠ 0 := fun h0 ↦
        huw (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ w u p₁ h0).symm
      have hp₁_ne1 : p₁.length ≠ 1 := by
        intro h1
        have hidx1_a : c'.vertices[1]? = some w₁ := by
          have hpt := List.eq_cons_of_mem_head?
            (@Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ w₁ w p_tail)
          change TauCeti.ArrowWalk.vertices p_tail = w₁ :: _ at hpt
          rw [hc'_eq, TauCeti.ArrowWalk.vertices_nil_cons_comp, hpt]
          rfl
        have hidx1_b : c'.vertices[1]? = some u := by
          obtain ⟨u', e', q', hp₁_eq⟩ := exists_first_arrow p₁ (by omega)
          have hq'_len : q'.length = 0 := by
            have hcomp_len : p₁.length =
                ((TauCeti.ArrowWalk.nil w).cons e').length + q'.length := by
              rw [hp₁_eq]
              exact @Quiver.Path.length_comp V ⟨D.AdjHom⟩ w u'
                ((TauCeti.ArrowWalk.nil w).cons e') u q'
            have hcons_len : ((TauCeti.ArrowWalk.nil w).cons e').length = 1 := rfl
            omega
          obtain rfl : u' = u := @Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ u' u q' hq'_len
          have hp_comp : c' = ((TauCeti.ArrowWalk.nil w).cons e').comp (q'.comp p₂) := by
            rw [hp_eq, hp₁_eq]
            exact @Quiver.Path.comp_assoc V ⟨D.AdjHom⟩ w u' u' w
              ((TauCeti.ArrowWalk.nil w).cons e') q' p₂
          have hp2t := List.eq_cons_of_mem_head?
            (@Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ u' w (q'.comp p₂))
          change TauCeti.ArrowWalk.vertices (q'.comp p₂) = u' :: _ at hp2t
          rw [hp_comp, TauCeti.ArrowWalk.vertices_nil_cons_comp, hp2t]
          rfl
        have hwu : w₁ = u := Option.some.inj (hidx1_a.symm.trans hidx1_b)
        exact hu_ne hwu.symm
      have hp₂_le : p₂.length ≤ n - 2 := by omega
      let q_closed : TauCeti.ArrowWalk D.AdjHom w w :=
        ((TauCeti.ArrowWalk.nil w).cons ⟨eu_adj⟩).comp p₂
      have hq_len : q_closed.length = 1 + p₂.length :=
        @Quiver.Path.length_comp V ⟨D.AdjHom⟩ w u
          ((TauCeti.ArrowWalk.nil w).cons ⟨eu_adj⟩) w p₂
      refine ⟨w, d, q_closed.length, hd, by omega, by dsimp [n] at *; omega, hw_card, hwd, ?_⟩
      exact mem_reachSet_of_arrowWalk (by omega) q_closed

/-- Yuan–He–You index-degree bound: for a primitive order-`m` (`2 ≤ m`) hypermatrix `A` on
nonempty finite `V`, every `j : V` satisfies
`A.indexPrimitiveDegree j ≤ (Fintype.card V - 1) ^ 2 + 1`. -/
theorem IsPrimitive.indexPrimitiveDegree_le_sq_sub_one_add_one (hm : 2 ≤ m)
    [Nonempty V] {A : Hypermatrix m V ℝ} (hA : A.IsPrimitive) (j : V) :
    A.indexPrimitiveDegree j ≤ (Fintype.card V - 1) ^ 2 + 1 := by
  classical
  let n := Fintype.card V
  have hn_pos : 1 ≤ n := Fintype.card_pos
  rcases Nat.eq_or_lt_of_le hn_pos with hn1 | hn2
  · have hj := (isPrimitive_iff_forall_isIndexPrimitive hm).mp hA j
    have h1_pos : 1 ≤ (reachSet A 1 j).card := by
      rw [← outDegree_majorizationMatrix_supportDigraph_reverse (by omega) A j]
      exact hA.one_le_outDegree hm j
    have hfull : reachSet A 1 j = Finset.univ :=
      Finset.eq_univ_of_card _
        (le_antisymm (Finset.card_le_univ _) (by dsimp [n] at *; omega))
    have hle := indexPrimitiveDegree_le_of_reachSet_eq_univ (by omega) hj Nat.one_pos hfull
    omega
  · obtain ⟨w, d, s, hd, hs1, hs_le, hw_card, hwd, hws⟩ :=
      exists_cycle_witness_of_isPrimitive hm hn2 hA j
    have hmono_s : ∀ k : ℕ, 1 ≤ k → reachSet A k w ⊆ reachSet A (k + s) w := by
      intro k hk
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
      have hk' := reachSet_add_subset A hws (k' + 1)
      have heq1 : s + (k' + 1) = k' + 1 + s := by omega
      rwa [heq1] at hk'
    have hhw : A.IsIndexPrimitive w := (isPrimitive_iff_forall_isIndexPrimitive hm).mp hA w
    have hcard_climb : ∀ t : ℕ,
        reachSet A (1 + t * s) w = Finset.univ ∨ 2 + t ≤ (reachSet A (1 + t * s) w).card := by
      intro t
      induction t with
      | zero => exact Or.inr (by simpa using hw_card)
      | succ t ih =>
        rcases ih with hfull | hcard_t
        · left
          exact reachSet_eq_univ_of_le (by omega) (by omega) hfull (by nlinarith)
        · have hsub : reachSet A (1 + t * s) w ⊆ reachSet A (1 + (t + 1) * s) w := by
            rw [show 1 + (t + 1) * s = (1 + t * s) + s by ring]
            exact hmono_s (1 + t * s) (by omega)
          rcases (Finset.card_le_card hsub).eq_or_lt with hce | hclt
          · left
            have heq : reachSet A (1 + t * s) w = reachSet A (1 + (t + 1) * s) w :=
              Finset.eq_of_subset_of_card_le hsub hce.ge
            have hper : ∀ q : ℕ,
                reachSet A (1 + t * s) w = reachSet A (1 + t * s + q * s) w := by
              intro q
              induction q with
              | zero => simp
              | succ q ihq =>
                rw [show 1 + t * s + (q + 1) * s = (1 + t * s + q * s) + s by ring]
                have hstep := reachSet_eq_reachSet_of_eq heq (q * s)
                rw [show 1 + (t + 1) * s + q * s = (1 + t * s + q * s) + s by ring] at hstep
                exact ihq.trans hstep
            let K := A.indexPrimitiveDegree w
            have hK_full : reachSet A K w = Finset.univ :=
              reachSet_indexPrimitiveDegree (by omega) hhw
            have hbig : K ≤ 1 + t * s + K * s := by nlinarith
            have hbig_full : reachSet A (1 + t * s + K * s) w = Finset.univ :=
              reachSet_eq_univ_of_le (by omega) (indexPrimitiveDegree_pos_of_isIndexPrimitive hhw)
                hK_full hbig
            rw [← hper K] at hbig_full
            exact reachSet_eq_univ_of_le (by omega) (by omega) hbig_full (by nlinarith)
          · right
            omega
    have hfinal : reachSet A (1 + (n - 2) * s) w = Finset.univ := by
      rcases hcard_climb (n - 2) with hfull | hcard_big
      · exact hfull
      · have hle_n : (reachSet A (1 + (n - 2) * s) w).card ≤ n := Finset.card_le_univ _
        exact Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _)
          (by dsimp [n] at *; omega))
    have hj_full : reachSet A (d + (1 + (n - 2) * s)) j = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun u ↦
        reachSet_add_subset A hwd (1 + (n - 2) * s) (hfinal ▸ Finset.mem_univ u)
    have hj_idx := (isPrimitive_iff_forall_isIndexPrimitive hm).mp hA j
    have hle := indexPrimitiveDegree_le_of_reachSet_eq_univ (by omega) hj_idx (by omega) hj_full
    have hmul : (n - 2) * s ≤ (n - 2) * (n - 1) := Nat.mul_le_mul_left _ hs_le
    have hcalc : d + (1 + (n - 2) * s) ≤ (n - 1) ^ 2 + 1 := by
      have h1 : d + (1 + (n - 2) * s) ≤ (n - 1) + (1 + (n - 2) * (n - 1)) := by omega
      have h2 : (n - 1) + (1 + (n - 2) * (n - 1)) = (n - 1) ^ 2 + 1 := by
        zify [show 1 ≤ n by omega, show 2 ≤ n by omega]
        ring
      omega
    exact hle.trans hcalc

/-- **Yuan–He–You primitive degree bound**: for every nonnegative primitive order-`m` (`2 ≤ m`)
hypermatrix `A` on nonempty finite `V`, `A.primitiveDegree ≤ (Fintype.card V - 1) ^ 2 + 1`. -/
theorem IsPrimitive.primitiveDegree_le_sq_sub_one_add_one (hm : 2 ≤ m)
    [Nonempty V] {A : Hypermatrix m V ℝ} (hA : A.IsPrimitive) :
    A.primitiveDegree ≤ (Fintype.card V - 1) ^ 2 + 1 := by
  classical
  rw [primitiveDegree_eq_sup_indexPrimitiveDegree hm hA]
  exact Finset.sup_le fun j _ ↦ hA.indexPrimitiveDegree_le_sq_sub_one_add_one hm j

end DegreeBound

end Hypermatrix

/-! ### Section 3: Matrix reachability, order-`2` bridge, and Wielandt's bound -/

namespace Matrix

section MatrixReachability

variable {V : Type*} [Fintype V]

/-- The matrix reachability set `S_k(A, j) = { u : V | 0 < (A ^ k) u j }`. -/
noncomputable def reachSet [DecidableEq V] (A : Matrix V V ℝ) (k : ℕ) (j : V) : Finset V := by
  classical exact Finset.univ.filter fun u ↦ 0 < (A ^ k) u j

theorem reachSet_def [DecidableEq V] (A : Matrix V V ℝ) (k : ℕ) (j : V) :
    A.reachSet k j = by classical exact Finset.univ.filter fun u ↦ 0 < (A ^ k) u j :=
  rfl

@[simp, grind =]
theorem mem_reachSet_iff [DecidableEq V] (A : Matrix V V ℝ) (k : ℕ) (j u : V) :
    u ∈ A.reachSet k j ↔ 0 < (A ^ k) u j := by
  classical simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- For an entrywise nonnegative matrix `A : Matrix V V ℝ`, `u ∈ A.reachSet k j` if and only if
there exists a directed walk of length `k` from `j` to `u` in `A.supportDigraph.reverse`. -/
theorem mem_reachSet_iff_nonempty_arrowWalk [DecidableEq V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) (j u : V) :
    u ∈ A.reachSet k j ↔
      Nonempty {p : TauCeti.ArrowWalk A.supportDigraph.reverse.AdjHom j u // p.length = k} := by
  rw [mem_reachSet_iff]
  induction k generalizing u with
  | zero =>
    rw [pow_zero]
    constructor
    · intro hu
      by_cases huj : u = j
      · subst huj; exact ⟨⟨TauCeti.ArrowWalk.nil u, rfl⟩⟩
      · simp [huj] at hu
    · rintro ⟨⟨p, hp⟩⟩
      have hju : j = u :=
        @Quiver.Path.eq_of_length_zero V ⟨A.supportDigraph.reverse.AdjHom⟩ j u p hp
      subst hju
      simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    have hnn : ∀ v ∈ (Finset.univ : Finset V), 0 ≤ A u v * (A ^ k) v j := fun v _ ↦
      mul_nonneg (hA u v) (Matrix.pow_apply_nonneg hA k v j)
    rw [Finset.sum_pos_iff_of_nonneg hnn]
    constructor
    · rintro ⟨v, _, hv⟩
      have huv : 0 < A u v := pos_of_mul_pos_left hv (Matrix.pow_apply_nonneg hA k v j)
      have hvj : 0 < (A ^ k) v j := pos_of_mul_pos_right hv (hA u v)
      obtain ⟨⟨p, hp⟩⟩ := (ih v).mp hvj
      exact ⟨⟨p.cons ⟨by simpa using huv⟩, by simp [hp]⟩⟩
    · rintro ⟨⟨p, hp⟩⟩
      cases p with
      | nil => simp at hp
      | @cons v _ q e =>
        have hq : TauCeti.ArrowWalk.length q = k := by simpa using hp
        have hvj : 0 < (A ^ k) v j := (ih v).mpr ⟨⟨q, hq⟩⟩
        have huv : 0 < A u v := by simpa using e.down
        exact ⟨v, Finset.mem_univ v, mul_pos huv hvj⟩

/-- For an entrywise nonnegative matrix `A : Matrix V V ℝ` that is not primitive,
`A.primitiveIndex = 0`. -/
theorem primitiveIndex_eq_zero_of_nonneg_of_not_isPrimitive [DecidableEq V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hnp : ¬ A.IsPrimitive) : A.primitiveIndex = 0 := by
  rw [primitiveIndex_def]
  have hEmpty : { k : ℕ | 0 < k ∧ ∀ i j : V, 0 < (A ^ k) i j } = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hk, hpos⟩
    exact hnp ⟨hA, k, hk, hpos⟩
  rw [hEmpty, Nat.sInf_empty]

end MatrixReachability

end Matrix

namespace Hypermatrix

section OrderTwoBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The order-`2` hypermatrix `ofMatrix M` of `M : Matrix V V ℝ` is primitive if and only if
`M` is primitive as a matrix. -/
theorem ofMatrix_isPrimitive_iff (M : Matrix V V ℝ) :
    (ofMatrix M).IsPrimitive ↔ M.IsPrimitive := by
  rw [isPrimitive_iff_exists_majorizationMatrix_shaoPow_pos (le_refl 2),
    isNonneg_ofMatrix_iff, Matrix.isPrimitive_iff]
  simp_rw [majorizationMatrix_shaoPow_ofMatrix]

/-- For an entrywise nonnegative matrix `M : Matrix V V ℝ`, the hypermatrix primitive degree of
`ofMatrix M` equals `M.primitiveIndex`. -/
theorem ofMatrix_primitiveDegree {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    (ofMatrix M).primitiveDegree = M.primitiveIndex := by
  by_cases hprim : M.IsPrimitive
  · have hT : (ofMatrix M).IsPrimitive := (ofMatrix_isPrimitive_iff M).mpr hprim
    apply le_antisymm
    · refine primitiveDegree_le_of_majorizationMatrix_shaoPow_pos (le_refl 2) hT.1
        hprim.primitiveIndex_pos fun i j ↦ ?_
      rw [majorizationMatrix_shaoPow_ofMatrix]
      exact hprim.pow_primitiveIndex_pos i j
    · refine Matrix.primitiveIndex_le hT.primitiveDegree_pos fun i j ↦ ?_
      rw [← majorizationMatrix_shaoPow_ofMatrix M (ofMatrix M).primitiveDegree]
      exact hT.majorizationMatrix_shaoPow_primitiveDegree_pos (le_refl 2) i j
  · have hT_np : ¬ (ofMatrix M).IsPrimitive := by rwa [ofMatrix_isPrimitive_iff]
    rw [primitiveDegree_eq_zero_of_isNonneg_of_not_isPrimitive ((isNonneg_ofMatrix_iff M).mpr hM)
      hT_np, Matrix.primitiveIndex_eq_zero_of_nonneg_of_not_isPrimitive hM hprim]

end OrderTwoBridge

end Hypermatrix

namespace Matrix

/-- **Wielandt's bound**: every primitive matrix `A : Matrix V V ℝ` on nonempty finite `V`
satisfies `A.primitiveIndex ≤ (Fintype.card V - 1) ^ 2 + 1`. -/
theorem IsPrimitive.primitiveIndex_le_sq_sub_one_add_one {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsPrimitive) :
    A.primitiveIndex ≤ (Fintype.card V - 1) ^ 2 + 1 := by
  rw [← Hypermatrix.ofMatrix_primitiveDegree hA.nonneg]
  exact ((Hypermatrix.ofMatrix_isPrimitive_iff A).mpr hA).primitiveDegree_le_sq_sub_one_add_one
    (by decide)

end Matrix

/-! ### Section 4: Concrete `Fin 3` sharpness and counterexample witnesses -/

namespace Hypermatrix

section Witnesses

/-- Order-`3` Wielandt hypermatrix on `Fin 3` whose majorization matrix is
`[[0, 1, 1], [1, 0, 0], [0, 1, 0]]` and whose off-majorization entries vanish. -/
def wielandtOrderThreeFinThree : Hypermatrix 3 (Fin 3) ℝ := fun idx ↦
  if idx 1 = idx 2 then
    if (idx 0 = 0 ∧ (idx 1 = 1 ∨ idx 1 = 2)) ∨ (idx 0).val = (idx 1).val + 1 then 1 else 0
  else 0

theorem wielandtOrderThreeFinThree_def :
    wielandtOrderThreeFinThree = fun idx : Fin 3 → Fin 3 ↦
      if idx 1 = idx 2 then
        if (idx 0 = 0 ∧ (idx 1 = 1 ∨ idx 1 = 2)) ∨ (idx 0).val = (idx 1).val + 1 then 1 else 0
      else 0 :=
  rfl

@[simp, grind =]
theorem wielandtOrderThreeFinThree_apply (idx : Fin 3 → Fin 3) :
    wielandtOrderThreeFinThree idx =
      if idx 1 = idx 2 then
        if (idx 0 = 0 ∧ (idx 1 = 1 ∨ idx 1 = 2)) ∨ (idx 0).val = (idx 1).val + 1 then 1 else 0
      else 0 :=
  rfl

/-- `wielandtOrderThreeFinThree` is entrywise nonnegative. -/
theorem wielandtOrderThreeFinThree_nonneg : wielandtOrderThreeFinThree.IsNonneg := by
  intro idx
  rw [wielandtOrderThreeFinThree_apply]
  split_ifs <;> norm_num

private lemma majorizationMatrix_wielandtOrderThreeFinThree :
    wielandtOrderThreeFinThree.majorizationMatrix =
      Matrix.of fun i j : Fin 3 ↦
        if (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ i.val = j.val + 1 then (1 : ℝ) else 0 := by
  ext i j
  rw [majorizationMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- The order-`3` Wielandt hypermatrix `wielandtOrderThreeFinThree` on `Fin 3` is primitive. -/
theorem isPrimitive_wielandtOrderThreeFinThree : wielandtOrderThreeFinThree.IsPrimitive := by
  refine isPrimitive_of_isPrimitive_majorizationMatrix (by decide)
    wielandtOrderThreeFinThree_nonneg ?_
  rw [majorizationMatrix_wielandtOrderThreeFinThree]
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num, 5, by omega, fun i j ↦ ?_⟩
  rw [show (5 : ℕ) = 1 + 1 + 1 + 1 + 1 by rfl, pow_add, pow_add, pow_add, pow_add, pow_one]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply] <;> norm_num

/-- Sharpness witness on `Fin 3`: `wielandtOrderThreeFinThree` attains the Yuan–He–You upper
bound `(3 - 1) ^ 2 + 1 = 5`. -/
theorem primitiveDegree_wielandtOrderThreeFinThree :
    wielandtOrderThreeFinThree.primitiveDegree = 5 := by
  have hprim := isPrimitive_wielandtOrderThreeFinThree
  have hle : wielandtOrderThreeFinThree.primitiveDegree ≤ 5 := by
    simpa using hprim.primitiveDegree_le_sq_sub_one_add_one (by decide)
  have hS1_2 : reachSet wielandtOrderThreeFinThree 1 2 = {0} := by
    ext u; rw [mem_reachSet_one_iff (by decide), majorizationMatrix_wielandtOrderThreeFinThree]
    fin_cases u <;> simp
  have hS1_0 : reachSet wielandtOrderThreeFinThree 1 0 = {1} := by
    ext u; rw [mem_reachSet_one_iff (by decide), majorizationMatrix_wielandtOrderThreeFinThree]
    fin_cases u <;> simp
  have hS1_1 : reachSet wielandtOrderThreeFinThree 1 1 = {0, 2} := by
    ext u; rw [mem_reachSet_one_iff (by decide), majorizationMatrix_wielandtOrderThreeFinThree]
    fin_cases u <;> simp
  have hStep0 : supportStep wielandtOrderThreeFinThree {0} = {1} := hS1_0
  have hStep1 : supportStep wielandtOrderThreeFinThree {1} = {0, 2} := hS1_1
  have hS2 : reachSet wielandtOrderThreeFinThree 2 2 = {1} := by
    change reachSet wielandtOrderThreeFinThree (1 + 1) 2 = {1}
    rw [reachSet_succ, hS1_2, hStep0]
  have hS3 : reachSet wielandtOrderThreeFinThree 3 2 = {0, 2} := by
    change reachSet wielandtOrderThreeFinThree (2 + 1) 2 = {0, 2}
    rw [reachSet_succ, hS2, hStep1]
  have hS4 : reachSet wielandtOrderThreeFinThree 4 2 = {0, 1} := by
    change reachSet wielandtOrderThreeFinThree (3 + 1) 2 = {0, 1}
    rw [reachSet_succ, hS3]
    have hvec : ∀ (u : Fin 3) (t : Fin (3 - 1) → Fin 3),
        (Fin.cons u t ∘ Fin.cast (by omega)) = ![u, t ⟨0, by decide⟩, t ⟨1, by decide⟩] :=
      fun u t ↦ by ext q; fin_cases q <;> rfl
    ext u
    rw [mem_supportStep_iff_cons (by decide)]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨t, ht, hpos⟩
      rw [hvec] at hpos
      have h0 : t ⟨0, by decide⟩ = 0 ∨ t ⟨0, by decide⟩ = 2 := ht ⟨0, by decide⟩
      have h1 : t ⟨1, by decide⟩ = 0 ∨ t ⟨1, by decide⟩ = 2 := ht ⟨1, by decide⟩
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · rw [h0, h1] at hpos; fin_cases u <;> simp at hpos ⊢
      · rw [h0, h1] at hpos; fin_cases u <;> simp at hpos ⊢
      · rw [h0, h1] at hpos; fin_cases u <;> simp at hpos ⊢
      · rw [h0, h1] at hpos; fin_cases u <;> simp at hpos ⊢
    · rintro (rfl | rfl)
      · refine ⟨fun _ ↦ 2, fun _ ↦ Or.inr rfl, ?_⟩
        rw [hvec]; simp
      · refine ⟨fun _ ↦ 0, fun _ ↦ Or.inl rfl, ?_⟩
        rw [hvec]; simp
  have hnot4 : ¬ 2 ∈ reachSet wielandtOrderThreeFinThree 4 2 := by
    rw [hS4]; simp
  let e2 : Fin 3 → ℝ := Pi.single (2 : Fin 3) (1 : ℝ)
  have he2_nn : ∀ i : Fin 3, 0 ≤ e2 i := fun i ↦ by
    by_cases h : i = 2
    · subst h; simp [e2]
    · simp [e2, Pi.single_eq_of_ne h]
  have he2_ne0 : e2 ≠ 0 := fun h0 ↦ by
    have h2 := congrFun h0 2
    simp [e2] at h2
  have h4le : (changMap wielandtOrderThreeFinThree)^[4] e2 2 ≤ 0 := by
    have hnc : ¬ 0 < (contract wielandtOrderThreeFinThree)^[4] e2 2 := by
      rw [← mem_reachSet_iff_contract_iterate_pos (by decide)
        wielandtOrderThreeFinThree_nonneg 4 2 2]
      exact hnot4
    rw [← changMap_iterate_pos_iff_contract_iterate_pos (by decide)
      wielandtOrderThreeFinThree_nonneg he2_nn 4 2] at hnc
    exact le_of_not_gt hnc
  have hgt : 4 < wielandtOrderThreeFinThree.primitiveDegree :=
    lt_primitiveDegree_of_exists_nonpos (by decide) hprim ⟨e2, he2_nn, he2_ne0, 2, h4le⟩
  omega

/-- Directed `3`-cycle order-`3` hypermatrix on `Fin 3` (`0 → 1 → 2 → 0`), non-primitive despite
having every vertex of out-degree `1` in its reversed support digraph. -/
def cyclicOrderThreeFinThree : Hypermatrix 3 (Fin 3) ℝ := fun idx ↦
  if idx 1 = idx 2 ∧ (idx 0).val = ((idx 1).val + 1) % 3 then 1 else 0

theorem cyclicOrderThreeFinThree_def :
    cyclicOrderThreeFinThree = fun idx : Fin 3 → Fin 3 ↦
      if idx 1 = idx 2 ∧ (idx 0).val = ((idx 1).val + 1) % 3 then 1 else 0 :=
  rfl

@[simp, grind =]
theorem cyclicOrderThreeFinThree_apply (idx : Fin 3 → Fin 3) :
    cyclicOrderThreeFinThree idx =
      if idx 1 = idx 2 ∧ (idx 0).val = ((idx 1).val + 1) % 3 then 1 else 0 :=
  rfl

/-- `cyclicOrderThreeFinThree` is entrywise nonnegative. -/
theorem cyclicOrderThreeFinThree_nonneg : cyclicOrderThreeFinThree.IsNonneg := by
  intro idx; rw [cyclicOrderThreeFinThree_apply]; split_ifs <;> norm_num

/-- Hypothesis-sharpness witness on `Fin 3`: `cyclicOrderThreeFinThree` has positive out-degree at
every vertex of its reversed support digraph yet is not primitive. -/
theorem not_isPrimitive_cyclicOrderThreeFinThree : ¬ cyclicOrderThreeFinThree.IsPrimitive := by
  intro hprim
  have h1 : reachSet cyclicOrderThreeFinThree 1 0 = {1} := by
    ext u
    rw [mem_reachSet_one_iff (by decide), majorizationMatrix_apply]
    fin_cases u <;> simp
  have h2 : reachSet cyclicOrderThreeFinThree 1 1 = {2} := by
    ext u
    rw [mem_reachSet_one_iff (by decide), majorizationMatrix_apply]
    fin_cases u <;> simp
  have h3 : reachSet cyclicOrderThreeFinThree 1 2 = {0} := by
    ext u
    rw [mem_reachSet_one_iff (by decide), majorizationMatrix_apply]
    fin_cases u <;> simp
  have hStep0 : supportStep cyclicOrderThreeFinThree {0} = {1} := h1
  have hStep1 : supportStep cyclicOrderThreeFinThree {1} = {2} := h2
  have hStep2 : supportStep cyclicOrderThreeFinThree {2} = {0} := h3
  have hsingle : ∀ k : ℕ, (reachSet cyclicOrderThreeFinThree k 0).card = 1 := by
    intro k
    have hmod : ∃ v : Fin 3, reachSet cyclicOrderThreeFinThree k 0 = {v} := by
      induction k with
      | zero => exact ⟨0, reachSet_zero _ _⟩
      | succ k ih =>
        obtain ⟨v, hv⟩ := ih
        rw [reachSet_succ, hv]
        fin_cases v
        · exact ⟨1, hStep0⟩
        · exact ⟨2, hStep1⟩
        · exact ⟨0, hStep2⟩
    obtain ⟨v, hv⟩ := hmod
    rw [hv, Finset.card_singleton]
  have hfull : reachSet cyclicOrderThreeFinThree cyclicOrderThreeFinThree.primitiveDegree 0 =
      Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun u ↦
      (mem_reachSet_iff_majorizationMatrix_shaoPow_pos (by decide)
        cyclicOrderThreeFinThree_nonneg hprim.primitiveDegree_pos u 0).mpr
        (hprim.majorizationMatrix_shaoPow_primitiveDegree_pos (by decide) u 0)
  have hc := hsingle cyclicOrderThreeFinThree.primitiveDegree
  rw [hfull, Finset.card_univ, Fintype.card_fin] at hc
  omega

end Witnesses

end Hypermatrix
