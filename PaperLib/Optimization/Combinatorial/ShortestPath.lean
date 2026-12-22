module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.TFAE

import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Abel
import TauCeti.Combinatorics.Quiver.BoundedPaths
import TauCeti.Combinatorics.Quiver.Path.Weight

/-!
# Potentials, Conservative Weights, Bellman–Ford Relaxation, and Shortest-Path LP Duality

Node potentials, reduced arc costs, conservative arc weights, walk-infimum shortest-path distances
and Bellman–Ford dynamic-programming relaxation in `WithTop K` (mapping unreachable vertices to
`⊤`), Gallai's potential–negative-cycle duality theorem over linearly ordered abelian groups, and
shortest-path strong LP duality and complementary slackness on `Quiver V`.

## Main declarations
- `Quiver.IsFeasiblePotential`, `Quiver.reducedCost`, `Quiver.IsConservativeWeight`,
  `Quiver.exists_isFeasiblePotential_iff_isConservativeWeight`.
- `Quiver.shortestPathDist`, `Quiver.bellmanFordDist`,
  `Quiver.IsConservativeWeight.isGLB_bellmanFordDist_card_sub_one`,
  `Quiver.IsConservativeWeight.shortestPathDist_eq_bellmanFordDist_card_sub_one`,
  `Quiver.IsConservativeWeight.bellmanFordDist_eq_shortestPathDist`,
  `Quiver.IsConservativeWeight.isGLB_shortestPathDist`.
- `Quiver.IsFeasiblePotential.optimality_of_addWeight_eq_sub`,
  `Quiver.IsFeasiblePotential.complementary_slackness_pair_tfae`,
  `Quiver.IsConservativeWeight.shortest_path_strong_duality`,
  `Quiver.IsConservativeWeight.complementary_slackness_tfae`.

## References

* Vinícius L. de Lima, Manuel Iori, Flávio K. Miyazawa, *Exact solution of network flow models
  with strong relaxations*, arXiv:2105.14961 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Quiver

/-! ### Feasible potentials, reduced costs, and conservative arc weights -/

section FeasiblePotential
variable {V : Type*} [Quiver V] {K : Type*}

/-- A node potential `π : V → K` is feasible for `c` if `π v - π u ≤ c e` for all `e : u ⟶ v`. -/
def IsFeasiblePotential [Sub K] [LE K] (c : ∀ {u v : V}, (u ⟶ v) → K) (π : V → K) : Prop :=
  ∀ ⦃u v : V⦄ (e : u ⟶ v), π v - π u ≤ c e

/-- Definitional equality for `Quiver.IsFeasiblePotential`. -/
lemma isFeasiblePotential_def [Sub K] [LE K] (c : ∀ {u v : V}, (u ⟶ v) → K) (π : V → K) :
    IsFeasiblePotential c π = ∀ ⦃u v : V⦄ (e : u ⟶ v), π v - π u ≤ c e := rfl

/-- Characterization of feasibility of a node potential `π` for arc weights `c`. -/
@[simp, grind =] lemma isFeasiblePotential_iff [Sub K] [LE K] {c : ∀ {u v : V}, (u ⟶ v) → K}
    {π : V → K} : IsFeasiblePotential c π ↔ ∀ ⦃u v : V⦄ (e : u ⟶ v), π v - π u ≤ c e := Iff.rfl

/-- A constant node potential `fun _ ↦ k` is feasible for `c` iff every arrow has nonnegative
weight. -/
theorem isFeasiblePotential_const_iff [AddGroup K] [LE K] {c : ∀ {u v : V}, (u ⟶ v) → K} (k : K) :
    IsFeasiblePotential c (fun _ ↦ k) ↔ ∀ ⦃u v : V⦄ (e : u ⟶ v), 0 ≤ c e := by simp [sub_self]

/-- Any constant potential `fun _ ↦ k` is feasible for nonnegative arc weights. -/
theorem isFeasiblePotential_const [AddGroup K] [LE K] {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : ∀ ⦃u v : V⦄ (e : u ⟶ v), 0 ≤ c e) (k : K) : IsFeasiblePotential c (fun _ ↦ k) :=
  (isFeasiblePotential_const_iff k).mpr hc

/-- Shifting a node potential `π` by a constant `k` preserves feasibility iff `π` is feasible. -/
theorem isFeasiblePotential_add_const_iff [AddCommGroup K] [LE K] {c : ∀ {u v : V}, (u ⟶ v) → K}
    {π : V → K} (k : K) : IsFeasiblePotential c (fun v ↦ π v + k) ↔ IsFeasiblePotential c π := by
  simp [add_sub_add_right_eq_sub]

/-- Shifting a feasible potential by an additive constant preserves feasibility. -/
theorem IsFeasiblePotential.add_const [AddCommGroup K] [LE K] {c : ∀ {u v : V}, (u ⟶ v) → K}
    {π : V → K} (hπ : IsFeasiblePotential c π) (k : K) :
    IsFeasiblePotential c (fun v ↦ π v + k) := (isFeasiblePotential_add_const_iff k).mpr hπ

/-- Pulling back a feasible potential along a quiver prefunctor preserves feasibility. -/
theorem IsFeasiblePotential.comp_prefunctor {U : Type*} [Quiver U] [Sub K] [LE K]
    {c : ∀ {u v : V}, (u ⟶ v) → K} {π : V → K} (hπ : IsFeasiblePotential c π) (φ : U ⥤q V) :
    IsFeasiblePotential (fun {_ _} e ↦ c (φ.map e)) (π ∘ φ.obj) := fun _ _ e ↦ hπ (φ.map e)

section GroupCost
variable [AddGroup K] (c : ∀ {u v : V}, (u ⟶ v) → K) (π : V → K)

/-- The reduced cost of `e : u ⟶ v` with respect to `c` and potential `π` is `c e + π u - π v`. -/
def reducedCost {u v : V} (e : u ⟶ v) : K := c e + π u - π v

/-- Pointwise evaluation of `Quiver.reducedCost`. -/
@[simp, grind =]
lemma reducedCost_apply {u v : V} (e : u ⟶ v) : reducedCost c π e = c e + π u - π v := rfl
end GroupCost

/-- An arrow `e : u ⟶ v` has zero reduced cost under `π` iff `π v - π u = c e`. -/
theorem reducedCost_eq_zero_iff [AddCommGroup K] {c : ∀ {u v : V}, (u ⟶ v) → K} {π : V → K}
    {u v : V} {e : u ⟶ v} : reducedCost c π e = 0 ↔ π v - π u = c e := by
  rw [reducedCost_apply]
  exact ⟨fun h ↦ sub_eq_zero.mp (neg_eq_zero.mp (by rw [← h]; abel)), fun h ↦ by rw [← h]; abel⟩

/-- A potential `π` is feasible for `c` if and only if every arrow has nonnegative reduced cost. -/
theorem isFeasiblePotential_iff_reducedCost_nonneg [AddCommGroup K] [PartialOrder K]
    [IsOrderedAddMonoid K] {c : ∀ {u v : V}, (u ⟶ v) → K} {π : V → K} :
    IsFeasiblePotential c π ↔ ∀ ⦃u v : V⦄ (e : u ⟶ v), 0 ≤ reducedCost c π e :=
  ⟨fun h _ _ e ↦ sub_nonneg.mpr (sub_le_iff_le_add.mp (h e)),
   fun h _ _ e ↦ sub_le_iff_le_add.mpr (sub_nonneg.mp (h e))⟩

/-- **Telescoping path identity**: reduced costs along `p` sum to `p.addWeight c + π u - π v`. -/
theorem Path.addWeight_reducedCost [AddCommGroup K] (c : ∀ {u v : V}, (u ⟶ v) → K) (π : V → K)
    {u v : V} (p : Path u v) : p.addWeight (reducedCost c π) = p.addWeight c + π u - π v := by
  induction p with
  | nil => simp only [Path.addWeight_nil]; abel
  | cons _ _ ih => simp only [Path.addWeight_cons, ih, reducedCost_apply]; abel

/-- **Closed-walk invariance**: along `p : Path u u`, potential reweighting preserves weight. -/
@[simp] theorem Path.addWeight_reducedCost_self [AddCommGroup K] (c : ∀ {u v : V}, (u ⟶ v) → K)
    (π : V → K) {u : V} (p : Path u u) : p.addWeight (reducedCost c π) = p.addWeight c := by
  rw [p.addWeight_reducedCost]; abel

section NonnegWalk
variable [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K] {c : ∀ {u v : V}, (u ⟶ v) → K}

/-- Nonnegative arrow weights give nonnegative total weight along every directed walk. -/
theorem Path.addWeight_nonneg (hc : ∀ ⦃u v : V⦄ (e : u ⟶ v), 0 ≤ c e) {u v : V} (p : Path u v) :
    0 ≤ p.addWeight c := by
  induction p with
  | nil => simp
  | cons _ e ih => rw [Path.addWeight_cons]; exact add_nonneg ih (hc e)

/-- Under nonnegative `c`, `p.addWeight c = 0` iff every arrow along `p` has weight `0`. -/
theorem Path.addWeight_eq_zero_iff_of_nonneg (hc : ∀ ⦃u v : V⦄ (e : u ⟶ v), 0 ≤ c e)
    {s t : V} (p : Path s t) :
    p.addWeight c = 0 ↔ ∀ ⦃u v : V⦄ (e : u ⟶ v) (p₁ : Path s u) (p₂ : Path v t),
      p = (p₁.cons e).comp p₂ → c e = 0 := by
  refine ⟨fun hp0 u v e p₁ p₂ hp_eq ↦ ?_, fun hall ↦ ?_⟩
  · have hsum : (p₁.addWeight c + c e) + p₂.addWeight c = 0 := by
      simpa [hp_eq, Path.addWeight_comp, Path.addWeight_cons] using hp0
    exact le_antisymm (((le_add_of_nonneg_left (p₁.addWeight_nonneg hc)).trans
      (le_add_of_nonneg_right (p₂.addWeight_nonneg hc))).trans hsum.le) (hc e)
  · induction p with
    | nil => exact Path.addWeight_nil c s
    | cons p' e₀ ih =>
      have hp' := ih fun _ _ e p₁ p₂ h ↦ hall e p₁ (p₂.cons e₀) (by rw [h, Path.comp_cons])
      rw [Path.addWeight_cons, hp', hall e₀ p' Path.nil rfl, add_zero]
end NonnegWalk

/-- **Potential weak duality**: feasible `π` satisfies `π v - π u ≤ p.addWeight c` for all walks. -/
theorem IsFeasiblePotential.sub_le_addWeight [AddCommGroup K] [PartialOrder K]
    [IsOrderedAddMonoid K] {c : ∀ {u v : V}, (u ⟶ v) → K} {π : V → K}
    (hπ : IsFeasiblePotential c π) {u v : V} (p : Path u v) : π v - π u ≤ p.addWeight c := by
  have hrc := p.addWeight_nonneg (isFeasiblePotential_iff_reducedCost_nonneg.mp hπ)
  rw [p.addWeight_reducedCost] at hrc; exact sub_le_iff_le_add.mpr (sub_nonneg.mp hrc)

/-- Arc weights `c` are *conservative* if `0 ≤ p.addWeight c` on every closed walk `p`. -/
def IsConservativeWeight [AddMonoid K] [LE K] (c : ∀ {u v : V}, (u ⟶ v) → K) : Prop :=
  ∀ (u : V) (p : Path u u), 0 ≤ p.addWeight c

/-- Definitional equality for `Quiver.IsConservativeWeight`. -/
lemma isConservativeWeight_def [AddMonoid K] [LE K] (c : ∀ {u v : V}, (u ⟶ v) → K) :
    IsConservativeWeight c = ∀ (u : V) (p : Path u u), 0 ≤ p.addWeight c := rfl

/-- Characterization of conservativity of arc weights `c` via closed-walk weights. -/
@[simp, grind =] lemma isConservativeWeight_iff [AddMonoid K] [LE K]
    {c : ∀ {u v : V}, (u ⟶ v) → K} :
    IsConservativeWeight c ↔ ∀ (u : V) (p : Path u u), 0 ≤ p.addWeight c := Iff.rfl

/-- Nonnegative arc weights are conservative. -/
theorem isConservativeWeight_of_nonneg [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K]
    {c : ∀ {u v : V}, (u ⟶ v) → K} (hc : ∀ ⦃u v : V⦄ (e : u ⟶ v), 0 ≤ c e) :
    IsConservativeWeight c := fun _ p ↦ p.addWeight_nonneg hc

/-- Any arc weight admitting a feasible potential is conservative. -/
theorem IsFeasiblePotential.isConservativeWeight [AddCommGroup K] [PartialOrder K]
    [IsOrderedAddMonoid K] {c : ∀ {u v : V}, (u ⟶ v) → K} {π : V → K}
    (hπ : IsFeasiblePotential c π) :
    IsConservativeWeight c := fun _ p ↦ by simpa [sub_self] using hπ.sub_le_addWeight p

/-- Reweighting arc costs by any node potential `π` preserves conservativity. -/
theorem isConservativeWeight_reducedCost_iff [AddCommGroup K] [LE K] {c : ∀ {u v : V}, (u ⟶ v) → K}
    (π : V → K) : IsConservativeWeight (reducedCost c π) ↔ IsConservativeWeight c := by simp

/-- Pulling back conservative arc weights along a quiver prefunctor preserves conservativity. -/
theorem IsConservativeWeight.comp_prefunctor {U : Type*} [Quiver U] [AddMonoid K] [LE K]
    {c : ∀ {u v : V}, (u ⟶ v) → K} (hc : IsConservativeWeight c) (φ : U ⥤q V) :
    IsConservativeWeight (fun {_ _} e ↦ c (φ.map e)) := fun u p ↦ by
  rw [← Prefunctor.addWeight_mapPath φ c p]; exact hc (φ.obj u) (φ.mapPath p)
end FeasiblePotential

/-! ### Cycle deletion and bounded-length walk reduction -/

section CycleDeletion
variable {V : Type*} [Quiver V] {K : Type*}

private lemma exists_cycle_split_of_not_nodup {u v : V} (p : Path u v) (hnd : ¬ p.vertices.Nodup) :
    ∃ (w : V) (p₁ : Path u w) (q : Path w w) (p₂ : Path w v),
      p = (p₁.comp q).comp p₂ ∧ 0 < q.length := by
  rw [List.nodup_iff_injective_get] at hnd; simp only [Function.Injective, not_forall] at hnd
  rcases hnd with ⟨i₀, j₀, hij_eq, hij_ne⟩
  obtain ⟨i, j, hi, hj, hij, hveq⟩ :
      ∃ (i j : ℕ) (_ : i < p.vertices.length) (_ : j < p.vertices.length),
        i < j ∧ p.vertices[i] = p.vertices[j] :=
    (Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne)).elim
      (fun h ↦ ⟨i₀.val, j₀.val, i₀.isLt, j₀.isLt, h, hij_eq⟩)
      (fun h ↦ ⟨j₀.val, i₀.val, j₀.isLt, i₀.isLt, h, hij_eq.symm⟩)
  obtain ⟨w, p_j, p₂, hp_split, hp_j_len, hw⟩ := p.exists_eq_comp_and_length_eq_of_lt_length j hj
  have hi_pj : i < p_j.vertices.length := by rw [Path.vertices_length, hp_j_len]; omega
  obtain ⟨w', p₁, q, hpj_split, hp₁_len, hw'⟩ :=
    p_j.exists_eq_comp_and_length_eq_of_lt_length i hi_pj
  have hi_dl : i < p_j.vertices.dropLast.length := by
    rw [List.length_dropLast, Path.vertices_length, hp_j_len]; exact hij
  have hvi : p.vertices[i] = p_j.vertices[i] := by
    have hcomp_v : p.vertices = p_j.vertices.dropLast ++ p₂.vertices := by
      rw [hp_split, Path.vertices_comp]
    calc p.vertices[i] = (p_j.vertices.dropLast ++ p₂.vertices)[i]'(hcomp_v ▸ hi) := by congr 1
      _ = p_j.vertices[i] := by rw [List.getElem_append_left hi_dl, List.getElem_dropLast hi_dl]
  obtain rfl : w' = w := by rw [hw', ← hvi, hveq, ← hw]
  refine ⟨w', p₁, q, p₂, by rw [hp_split, hpj_split], ?_⟩
  have : j = i + q.length := by rw [← hp_j_len, hpj_split, Path.length_comp, hp₁_len]
  omega

/-- **Conservative simple-walk reduction**: under conservative `c`, every walk `p : Path u v`
reduces to a simple walk `q` with `q.length ≤ p.length` and `q.addWeight c ≤ p.addWeight c`. -/
theorem IsConservativeWeight.exists_nodup_vertices_addWeight_le [AddCommMonoid K] [PartialOrder K]
    [IsOrderedAddMonoid K] {c : ∀ {u v : V}, (u ⟶ v) → K} (hc : IsConservativeWeight c)
    {u v : V} (p : Path u v) :
    ∃ q : Path u v, q.vertices.Nodup ∧ q.length ≤ p.length ∧ q.addWeight c ≤ p.addWeight c := by
  induction hlen : p.length using Nat.strong_induction_on generalizing u v with
  | _ n ih =>
    by_cases hnd : p.vertices.Nodup
    · exact ⟨p, hnd, hlen.le, le_rfl⟩
    · obtain ⟨w, p₁, p_cyc, p₂, hp_eq, hcyc_pos⟩ := exists_cycle_split_of_not_nodup p hnd
      let p' : Path u v := p₁.comp p₂
      have hp'_lt : p'.length < n := by
        have : n = p₁.length + p_cyc.length + p₂.length := by
          rw [← hlen, hp_eq, Path.length_comp, Path.length_comp]
        have : p'.length = p₁.length + p₂.length := Path.length_comp p₁ p₂
        omega
      have hp'_wt : p'.addWeight c ≤ p.addWeight c := by
        simp only [p', hp_eq, Path.addWeight_comp]
        exact add_le_add_left (le_add_of_nonneg_right (hc w p_cyc)) (p₂.addWeight c)
      obtain ⟨q, hq_nd, hq_len, hq_wt⟩ := ih p'.length hp'_lt p' rfl
      exact ⟨q, hq_nd, hq_len.trans (by omega), hq_wt.trans hp'_wt⟩

/-- Every walk `p : Path u v` shortens to a vertex-simple walk `q` with `q.length ≤ p.length`. -/
theorem Path.exists_nodup_vertices {u v : V} (p : Path u v) :
    ∃ q : Path u v, q.vertices.Nodup ∧ q.length ≤ p.length :=
  let ⟨q, hq_nd, hq_len, _⟩ := (isConservativeWeight_of_nonneg (c := fun {_ _ : V} _ ↦ (0 : ℕ))
    fun _ _ _ ↦ le_rfl).exists_nodup_vertices_addWeight_le p
  ⟨q, hq_nd, hq_len⟩

/-- On a finite vertex type `V`, any vertex-simple walk `q` has `q.length < Fintype.card V`. -/
theorem Path.length_lt_card_of_nodup_vertices [Fintype V] {u v : V} {q : Path u v}
    (hq : q.vertices.Nodup) : q.length < Fintype.card V :=
  Nat.lt_iff_add_one_le.mpr (Path.vertices_length q ▸ hq.length_le_card)

/-- On finite `V`, every walk `p : Path u v` admits a simple walk of length `< Fintype.card V`. -/
theorem Path.exists_length_lt_card [Fintype V] {u v : V} (p : Path u v) :
    ∃ q : Path u v, q.vertices.Nodup ∧ q.length < Fintype.card V :=
  let ⟨q, hq_nd, _⟩ := p.exists_nodup_vertices
  ⟨q, hq_nd, q.length_lt_card_of_nodup_vertices hq_nd⟩

/-- **Conservative bounded-length walk reduction**: on finite `V` under conservative `c`, every
walk `p` admits `q` with `q.length < Fintype.card V` and `q.addWeight c ≤ p.addWeight c`. -/
theorem IsConservativeWeight.exists_length_lt_card_addWeight_le [Fintype V] [AddCommMonoid K]
    [PartialOrder K] [IsOrderedAddMonoid K] {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : IsConservativeWeight c) {u v : V} (p : Path u v) :
    ∃ q : Path u v, q.length < Fintype.card V ∧ q.addWeight c ≤ p.addWeight c :=
  let ⟨q, hq_nd, _, hq_wt⟩ := hc.exists_nodup_vertices_addWeight_le p
  ⟨q, q.length_lt_card_of_nodup_vertices hq_nd, hq_wt⟩
end CycleDeletion

/-! ### Gallai's potential–negative-cycle duality theorem -/

section GallaiDuality
variable {V : Type*} [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)]
variable {K : Type*} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- **Gallai's potential–negative-cycle duality theorem**: on a finite quiver with arc weights in
any linearly ordered abelian group `K`, a feasible node potential `π : V → K` exists if and only if
`c` is conservative (`0 ≤ p.addWeight c` on every closed walk `p`). -/
theorem exists_isFeasiblePotential_iff_isConservativeWeight {c : ∀ {u v : V}, (u ⟶ v) → K} :
    (∃ π : V → K, IsFeasiblePotential c π) ↔ IsConservativeWeight c := by
  refine ⟨fun ⟨π, hπ⟩ ↦ hπ.isConservativeWeight, fun hc ↦ ?_⟩
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hfin : ∀ v : V, Finite (Σ u : V, Path.BoundedPaths u v (Fintype.card V)) := fun v ↦ by
    have := fun u : V ↦ TauCeti.Quiver.finite_boundedPaths (Fintype.card V) u v; infer_instance
  let ft : ∀ v : V, Fintype (Σ u : V, Path.BoundedPaths u v (Fintype.card V)) :=
    fun v ↦ @Fintype.ofFinite _ (hfin v)
  have hne : ∀ v : V, (@Finset.univ _ (ft v)).Nonempty :=
    fun v ↦ ⟨⟨v, ⟨Path.nil, Nat.zero_le _⟩⟩, @Finset.mem_univ _ (ft v) _⟩
  let π : V → K := fun v ↦ (@Finset.univ _ (ft v)).inf' (hne v) fun x ↦ x.2.val.addWeight c
  refine ⟨π, fun u v e ↦ ?_⟩
  obtain ⟨x, -, hx_eq⟩ := Finset.exists_mem_eq_inf' (hne u)
    (fun y : Σ w : V, Path.BoundedPaths w u (Fintype.card V) ↦ y.2.val.addWeight c)
  obtain ⟨q, hq_lt, hq_wt⟩ := hc.exists_length_lt_card_addWeight_le (x.2.val.cons e)
  have hπv : π v ≤ q.addWeight c :=
    Finset.inf'_le (s := @Finset.univ _ (ft v))
      (fun y : Σ w : V, Path.BoundedPaths w v (Fintype.card V) ↦ y.2.val.addWeight c)
      (@Finset.mem_univ _ (ft v) ⟨x.1, ⟨q, hq_lt.le⟩⟩)
  exact sub_le_iff_le_add'.mpr ((hπv.trans hq_wt).trans_eq (by rw [Path.addWeight_cons, ← hx_eq]))
end GallaiDuality

/-! ### Walk-infimum shortest-path distance and Bellman–Ford relaxation in `WithTop K` -/

section ShortestPathDist
variable {V : Type*} [Quiver V] {K : Type*} [AddMonoid K]

/-- Global shortest-path distance in `WithTop K` from `s` to `v`, defined as the greatest lower
bound in `WithTop K` of walk weights `((p.addWeight c : K) : WithTop K)` over all directed walks
`p : Path s v` when that greatest lower bound exists, and `⊤` otherwise. -/
noncomputable def shortestPathDist [LE K] (c : ∀ {u v : V}, (u ⟶ v) → K) (s v : V) : WithTop K := by
  classical
  exact if h : (∃ d : WithTop K,
      IsGLB (Set.range fun p : Path s v ↦ ((p.addWeight c : K) : WithTop K)) d)
    then h.choose else ⊤

/-- Definitional formula for `Quiver.shortestPathDist`. -/
lemma shortestPathDist_def [LE K] (c : ∀ {u v : V}, (u ⟶ v) → K) (s v : V) :
    shortestPathDist c s v = (by classical exact if h : (∃ d : WithTop K,
        IsGLB (Set.range fun p : Path s v ↦ ((p.addWeight c : K) : WithTop K)) d)
      then h.choose else ⊤) := rfl

/-- When the `s`–`v` walk weights admit a greatest lower bound, `shortestPathDist c s v` is one. -/
theorem isGLB_shortestPathDist_of_exists [LE K] {c : ∀ {u v : V}, (u ⟶ v) → K} {s v : V}
    (h : ∃ d : WithTop K,
      IsGLB (Set.range fun p : Path s v ↦ ((p.addWeight c : K) : WithTop K)) d) :
    IsGLB (Set.range fun p : Path s v ↦ ((p.addWeight c : K) : WithTop K))
      (shortestPathDist c s v) := by rw [shortestPathDist_def]; split_ifs; exact h.choose_spec

/-- If `d` is a greatest lower bound of all `s`–`v` walk weights, `shortestPathDist c s v = d`. -/
theorem shortestPathDist_eq_of_isGLB [PartialOrder K] {c : ∀ {u v : V}, (u ⟶ v) → K} {s v : V}
    {d : WithTop K}
    (hd : IsGLB (Set.range fun p : Path s v ↦ ((p.addWeight c : K) : WithTop K)) d) :
    shortestPathDist c s v = d := (isGLB_shortestPathDist_of_exists ⟨d, hd⟩).unique hd

/-- Whenever no directed walk from `s` to `v` exists, `shortestPathDist c s v = ⊤`. -/
theorem shortestPathDist_eq_top_of_isEmpty [PartialOrder K] (c : ∀ {u v : V}, (u ⟶ v) → K)
    {s v : V} (h : IsEmpty (Path s v)) : shortestPathDist c s v = ⊤ := by
  apply shortestPathDist_eq_of_isGLB; rw [@Set.range_eq_empty _ _ h]; exact isGLB_empty

/-- Under conservative arc weights, the shortest-path distance from `s` to itself is `0`. -/
theorem IsConservativeWeight.shortestPathDist_self [PartialOrder K] {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : IsConservativeWeight c) (s : V) : shortestPathDist c s s = 0 :=
  shortestPathDist_eq_of_isGLB <| IsLeast.isGLB
    ⟨⟨Path.nil, by simp⟩, by rintro _ ⟨p, rfl⟩; exact WithTop.coe_le_coe.mpr (hc s p)⟩
end ShortestPathDist

section BellmanFord
section FintypeQuiver
variable {V : Type*} [Quiver V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] {K : Type*}

section Basic
variable [AddMonoid K] [LinearOrder K]

/-- `k`-step Bellman–Ford dynamic-programming distance in `WithTop K` from `s : V` to `v : V`,
initialized at `0` for `v = s` and `⊤` for `v ≠ s`, and updated by incoming-arrow relaxation. -/
noncomputable def bellmanFordDist (c : ∀ {u v : V}, (u ⟶ v) → K) (s : V) : ℕ → V → WithTop K
  | 0, v => by classical exact if v = s then 0 else ⊤
  | k + 1, v =>
    bellmanFordDist c s k v ⊓ Finset.univ.inf fun u : V ↦
      Finset.univ.inf fun e : u ⟶ v ↦ bellmanFordDist c s k u + (c e : WithTop K)

/-- At `k = 0`, `bellmanFordDist` is `0` at the source `s` and `⊤` elsewhere. -/
theorem bellmanFordDist_zero [DecidableEq V] (c : ∀ {u v : V}, (u ⟶ v) → K) (s v : V) :
    bellmanFordDist c s 0 v = if v = s then 0 else ⊤ := by
  simp only [bellmanFordDist]; split_ifs <;> rfl

/-- At `k = 0`, the Bellman–Ford distance from `s` to itself is `0`. -/
@[simp, grind =] theorem bellmanFordDist_zero_self (c : ∀ {u v : V}, (u ⟶ v) → K) (s : V) :
    bellmanFordDist c s 0 s = 0 := by simp [bellmanFordDist]

/-- At `k = 0`, any vertex `v ≠ s` has Bellman–Ford distance `⊤`. -/
theorem bellmanFordDist_zero_of_ne (c : ∀ {u v : V}, (u ⟶ v) → K) {s v : V} (h : v ≠ s) :
    bellmanFordDist c s 0 v = ⊤ := by simp [bellmanFordDist, h]

/-- Step-`(k + 1)` incoming-arrow relaxation unfolding for `bellmanFordDist`. -/
@[simp, grind =] theorem bellmanFordDist_succ (c : ∀ {u v : V}, (u ⟶ v) → K) (s : V) (k : ℕ)
    (v : V) : bellmanFordDist c s (k + 1) v = bellmanFordDist c s k v ⊓
      Finset.univ.inf fun u : V ↦
        Finset.univ.inf fun e : u ⟶ v ↦ bellmanFordDist c s k u + (c e : WithTop K) := rfl

/-- One-step monotonicity of Bellman–Ford relaxation: step `k + 1` never exceeds step `k`. -/
theorem bellmanFordDist_succ_le (c : ∀ {u v : V}, (u ⟶ v) → K) (s : V) (k : ℕ) (v : V) :
    bellmanFordDist c s (k + 1) v ≤ bellmanFordDist c s k v := inf_le_left

/-- Bellman–Ford relaxation is antitone in the step budget `k`. -/
theorem bellmanFordDist_antitone (c : ∀ {u v : V}, (u ⟶ v) → K) (s v : V) :
    Antitone fun k ↦ bellmanFordDist c s k v :=
  antitone_nat_of_succ_le fun k ↦ bellmanFordDist_succ_le c s k v

/-- One-step edge relaxation bound for `bellmanFordDist`. -/
theorem bellmanFordDist_succ_le_add (c : ∀ {u v : V}, (u ⟶ v) → K) (s : V) (k : ℕ)
    {u v : V} (e : u ⟶ v) :
    bellmanFordDist c s (k + 1) v ≤ bellmanFordDist c s k u + (c e : WithTop K) :=
  inf_le_right.trans ((Finset.inf_le (Finset.mem_univ u)).trans (Finset.inf_le (Finset.mem_univ e)))

private theorem exists_path_of_bellmanFordDist_eq_coe (c : ∀ {u v : V}, (u ⟶ v) → K) (s : V) :
    ∀ (k : ℕ) {v : V} {x : K},
      bellmanFordDist c s k v = (x : WithTop K) → ∃ p : Path s v, p.length ≤ k ∧ p.addWeight c = x
  | 0, v, x, h => by
    classical
    simp only [bellmanFordDist] at h; split_ifs at h with hvs
    · subst hvs; obtain rfl : x = 0 := WithTop.coe_eq_zero.mp h.symm
      exact ⟨Path.nil, le_rfl, Path.addWeight_nil c v⟩
    · exact absurd h WithTop.top_ne_coe
  | k + 1, v, x, h => by
    rw [bellmanFordDist_succ] at h
    rcases min_choice (bellmanFordDist c s k v)
      (Finset.univ.inf fun u : V ↦ Finset.univ.inf fun e : u ⟶ v ↦
        bellmanFordDist c s k u + (c e : WithTop K)) with hmin | hmin
    · obtain ⟨p, hp_len, hp_wt⟩ := exists_path_of_bellmanFordDist_eq_coe c s k (hmin ▸ h)
      exact ⟨p, Nat.le_succ_of_le hp_len, hp_wt⟩
    · obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf Finset.univ (Finset.univ_nonempty_iff.mpr ⟨s⟩)
        (fun u : V ↦ Finset.univ.inf fun e : u ⟶ v ↦ bellmanFordDist c s k u + (c e : WithTop K))
      rw [hmin, hu] at h
      have he_ne : (Finset.univ : Finset (u ⟶ v)).Nonempty := by
        by_contra hemp
        exact WithTop.top_ne_coe (by rwa [Finset.not_nonempty_iff_eq_empty.mp hemp,
          Finset.inf_empty] at h)
      obtain ⟨e, -, he⟩ := Finset.exists_mem_eq_inf Finset.univ he_ne
        (fun e : u ⟶ v ↦ bellmanFordDist c s k u + (c e : WithTop K))
      rw [he] at h
      have hku_ne : bellmanFordDist c s k u ≠ ⊤ := fun htop ↦
        WithTop.top_ne_coe (by rwa [htop, WithTop.top_add] at h)
      obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.mp hku_ne
      rw [← hy, ← WithTop.coe_add, WithTop.coe_inj] at h
      obtain ⟨p', hp'_len, hp'_wt⟩ := exists_path_of_bellmanFordDist_eq_coe c s k hy.symm
      exact ⟨p'.cons e, Nat.succ_le_succ hp'_len, by rw [Path.addWeight_cons, hp'_wt, h]⟩
end Basic

section OrderedMonoid
variable [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- Walks `p : Path s v` of length `≤ k` satisfy `bellmanFordDist c s k v ≤ p.addWeight c`. -/
theorem bellmanFordDist_le_addWeight_of_length_le (c : ∀ {u v : V}, (u ⟶ v) → K)
    {s v : V} {k : ℕ} (p : Path s v) (hp : p.length ≤ k) :
    bellmanFordDist c s k v ≤ ((p.addWeight c : K) : WithTop K) := by
  induction p generalizing k with
  | nil => simpa [Path.addWeight_nil] using
      (bellmanFordDist_antitone c s s (Nat.zero_le k)).trans (bellmanFordDist_zero_self c s).le
  | @cons u w p' e ih =>
    rcases k with _ | k'; · simp at hp
    refine (bellmanFordDist_succ_le_add c s k' e).trans ?_
    simpa [Path.addWeight_cons, WithTop.coe_add] using
      add_le_add_left (ih (Nat.le_of_succ_le_succ hp)) (c e : WithTop K)

/-- `bellmanFordDist c s k v ≠ ⊤` iff there exists a walk `p : Path s v` with `p.length ≤ k`. -/
theorem bellmanFordDist_ne_top_iff (c : ∀ {u v : V}, (u ⟶ v) → K) {s v : V} {k : ℕ} :
    bellmanFordDist c s k v ≠ ⊤ ↔ ∃ p : Path s v, p.length ≤ k := by
  refine ⟨fun hne ↦ ?_, fun ⟨p, hp⟩ htop ↦ WithTop.coe_ne_top (top_le_iff.mp
    (htop ▸ bellmanFordDist_le_addWeight_of_length_le c p hp))⟩
  obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp hne
  obtain ⟨p, hp_len, -⟩ := exists_path_of_bellmanFordDist_eq_coe c s k hx.symm
  exact ⟨p, hp_len⟩

/-- `bellmanFordDist c s k v = ⊤` iff every `s`–`v` walk has length strictly greater than `k`. -/
@[simp, grind =] theorem bellmanFordDist_eq_top_iff (c : ∀ {u v : V}, (u ⟶ v) → K) {s v : V}
    {k : ℕ} : bellmanFordDist c s k v = ⊤ ↔ ∀ p : Path s v, k < p.length := by
  rw [← not_iff_not, ← ne_eq, bellmanFordDist_ne_top_iff]; push Not; rfl

private lemma bellmanFordDist_eq_top_of_not_exists (c : ∀ {u v : V}, (u ⟶ v) → K) {s v : V}
    {k : ℕ} (h : ¬ ∃ p : Path s v, p.length ≤ k) : bellmanFordDist c s k v = ⊤ :=
  (bellmanFordDist_eq_top_iff c).mpr fun p ↦ Nat.lt_of_not_ge fun hle ↦ h ⟨p, hle⟩

/-- When a walk of length `≤ k` exists, `bellmanFordDist c s k v` is attained by such a walk. -/
theorem exists_length_le_addWeight_eq_bellmanFordDist (c : ∀ {u v : V}, (u ⟶ v) → K)
    {s v : V} {k : ℕ} (h : ∃ p : Path s v, p.length ≤ k) :
    ∃ p : Path s v, p.length ≤ k ∧ ((p.addWeight c : K) : WithTop K) = bellmanFordDist c s k v := by
  obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp ((bellmanFordDist_ne_top_iff c).mpr h)
  obtain ⟨p, hp_len, hp_wt⟩ := exists_path_of_bellmanFordDist_eq_coe c s k hx.symm
  exact ⟨p, hp_len, by rw [hp_wt, hx]⟩

/-- Greatest-lower-bound characterization of `bellmanFordDist` over walks of length `≤ k`. -/
theorem le_bellmanFordDist_iff (c : ∀ {u v : V}, (u ⟶ v) → K) {s v : V} {k : ℕ} {y : WithTop K} :
    y ≤ bellmanFordDist c s k v ↔
      ∀ p : Path s v, p.length ≤ k → y ≤ ((p.addWeight c : K) : WithTop K) := by
  refine ⟨fun hy p hp ↦ hy.trans (bellmanFordDist_le_addWeight_of_length_le c p hp), fun hall ↦ ?_⟩
  by_cases hex : ∃ p : Path s v, p.length ≤ k
  · obtain ⟨p, hp_len, hp_eq⟩ := exists_length_le_addWeight_eq_bellmanFordDist c hex
    exact hp_eq ▸ hall p hp_len
  · rw [bellmanFordDist_eq_top_of_not_exists c hex]; exact le_top

/-- **Walk-infimum characterization at step `Fintype.card V - 1`**: under conservative `c`, step
`Fintype.card V - 1` is the greatest lower bound in `WithTop K` over all `s`–`v` walks. -/
theorem IsConservativeWeight.isGLB_bellmanFordDist_card_sub_one {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : IsConservativeWeight c) (s v : V) :
    IsGLB (Set.range fun p : Path s v ↦ ((p.addWeight c : K) : WithTop K))
      (bellmanFordDist c s (Fintype.card V - 1) v) := by
  rw [isGLB_iff_le_iff]; intro y; rw [le_bellmanFordDist_iff]
  refine ⟨fun hy _ ⟨p, hp⟩ ↦ hp ▸ ?_, fun hy p _ ↦ hy ⟨p, rfl⟩⟩
  obtain ⟨q, hq_lt, hq_wt⟩ := hc.exists_length_lt_card_addWeight_le p
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  exact (hy q (by omega)).trans (WithTop.coe_le_coe.mpr hq_wt)

/-- Under conservative `c`, `shortestPathDist` agrees with step `Fintype.card V - 1`. -/
theorem IsConservativeWeight.shortestPathDist_eq_bellmanFordDist_card_sub_one
    {c : ∀ {u v : V}, (u ⟶ v) → K} (hc : IsConservativeWeight c) (s v : V) :
    shortestPathDist c s v = bellmanFordDist c s (Fintype.card V - 1) v :=
  shortestPathDist_eq_of_isGLB (hc.isGLB_bellmanFordDist_card_sub_one s v)

/-- **Bellman–Ford stabilization**: for conservative `c` and `k ≥ Fintype.card V - 1`,
`bellmanFordDist c s k v = shortestPathDist c s v`. -/
theorem IsConservativeWeight.bellmanFordDist_eq_shortestPathDist {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : IsConservativeWeight c) {s : V} {k : ℕ} (hk : Fintype.card V - 1 ≤ k) (v : V) :
    bellmanFordDist c s k v = shortestPathDist c s v := by
  rw [hc.shortestPathDist_eq_bellmanFordDist_card_sub_one]
  exact le_antisymm (bellmanFordDist_antitone c s v hk) ((le_bellmanFordDist_iff c).mpr fun p _ ↦
    (hc.isGLB_bellmanFordDist_card_sub_one s v).1 ⟨p, rfl⟩)

/-- Under conservative `c`, `bellmanFordDist` stabilizes at step `Fintype.card V - 1`. -/
theorem IsConservativeWeight.bellmanFordDist_eq_card_sub_one {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : IsConservativeWeight c) {s : V} {k : ℕ} (hk : Fintype.card V - 1 ≤ k) (v : V) :
    bellmanFordDist c s k v = bellmanFordDist c s (Fintype.card V - 1) v :=
  (hc.bellmanFordDist_eq_shortestPathDist hk v).trans
    (hc.shortestPathDist_eq_bellmanFordDist_card_sub_one s v)
end OrderedMonoid

section ReducedCostShift
variable [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- Reweighting by a potential `π` shifts `bellmanFordDist` by `π s - π v` in `WithTop K`. -/
theorem bellmanFordDist_reducedCost (c : ∀ {u v : V}, (u ⟶ v) → K) (π : V → K)
    (s : V) (k : ℕ) (v : V) :
    bellmanFordDist (reducedCost c π) s k v =
      bellmanFordDist c s k v + ((π s - π v : K) : WithTop K) := by
  by_cases hex : ∃ p : Path s v, p.length ≤ k
  · obtain ⟨p₁, hp₁_len, hp₁_eq⟩ :=
      exists_length_le_addWeight_eq_bellmanFordDist (reducedCost c π) hex
    obtain ⟨p₂, hp₂_len, hp₂_eq⟩ := exists_length_le_addWeight_eq_bellmanFordDist c hex
    refine le_antisymm ?_ ?_
    · rw [← hp₂_eq, ← WithTop.coe_add, show p₂.addWeight c + (π s - π v) =
        p₂.addWeight (reducedCost c π) by rw [p₂.addWeight_reducedCost]; abel]
      exact bellmanFordDist_le_addWeight_of_length_le (reducedCost c π) p₂ hp₂_len
    · rw [← hp₁_eq]
      have hadd := add_le_add_left
        (bellmanFordDist_le_addWeight_of_length_le c p₁ hp₁_len) ((π s - π v : K) : WithTop K)
      rwa [← WithTop.coe_add, show p₁.addWeight c + (π s - π v) =
        p₁.addWeight (reducedCost c π) by rw [p₁.addWeight_reducedCost]; abel] at hadd
  · rw [bellmanFordDist_eq_top_of_not_exists (reducedCost c π) hex,
      bellmanFordDist_eq_top_of_not_exists c hex, WithTop.top_add]
end ReducedCostShift
end FintypeQuiver

section FiniteConservative
variable {V : Type*} [Quiver V] [∀ u v : V, Finite (u ⟶ v)] {K : Type*}

section OrderedMonoid
variable [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K] {c : ∀ {u v : V}, (u ⟶ v) → K}

/-- Under conservative `c`, `shortestPathDist c s v` is the greatest lower bound of walk weights. -/
theorem IsConservativeWeight.isGLB_shortestPathDist [Finite V] (hc : IsConservativeWeight c)
    (s v : V) : IsGLB (Set.range fun p : Path s v ↦ ((p.addWeight c : K) : WithTop K))
      (shortestPathDist c s v) := by
  classical
  let _ := Fintype.ofFinite V; let _ := fun u w : V ↦ Fintype.ofFinite (u ⟶ w)
  rw [hc.shortestPathDist_eq_bellmanFordDist_card_sub_one]
  exact hc.isGLB_bellmanFordDist_card_sub_one s v

/-- Greatest-lower-bound characterization of `shortestPathDist` under conservative `c`. -/
theorem IsConservativeWeight.le_shortestPathDist_iff [Finite V] (hc : IsConservativeWeight c)
    {s v : V} {y : WithTop K} :
    y ≤ shortestPathDist c s v ↔ ∀ p : Path s v, y ≤ ((p.addWeight c : K) : WithTop K) := by
  rw [(isGLB_iff_le_iff.mp (hc.isGLB_shortestPathDist s v)) y, mem_lowerBounds]
  exact ⟨fun h p ↦ h _ ⟨p, rfl⟩, fun h _ ⟨p, hp⟩ ↦ hp ▸ h p⟩

/-- Under conservative `c`, `shortestPathDist c s v` bounds every `s`–`v` walk weight from below. -/
theorem IsConservativeWeight.shortestPathDist_le_addWeight [Finite V] (hc : IsConservativeWeight c)
    {s v : V} (p : Path s v) : shortestPathDist c s v ≤ ((p.addWeight c : K) : WithTop K) :=
  (hc.le_shortestPathDist_iff.mp le_rfl) p

/-- Under conservative `c`, `shortestPathDist c s v = ⊤` iff `IsEmpty (Path s v)`. -/
theorem IsConservativeWeight.shortestPathDist_eq_top_iff [Finite V] (hc : IsConservativeWeight c)
    {s v : V} : shortestPathDist c s v = ⊤ ↔ IsEmpty (Path s v) := by
  classical
  let _ := Fintype.ofFinite V; let _ := fun u w : V ↦ Fintype.ofFinite (u ⟶ w)
  rw [hc.shortestPathDist_eq_bellmanFordDist_card_sub_one, bellmanFordDist_eq_top_iff]
  refine ⟨fun hall ↦ ⟨fun p ↦ ?_⟩, fun hemp p ↦ hemp.elim p⟩
  obtain ⟨q, -, hq_lt⟩ := p.exists_length_lt_card
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  have hgt := hall q; omega

/-- Under conservative `c`, `shortestPathDist c s v ≠ ⊤` iff `v` is reachable from `s`. -/
theorem IsConservativeWeight.shortestPathDist_ne_top_iff [Finite V] (hc : IsConservativeWeight c)
    {s v : V} : shortestPathDist c s v ≠ ⊤ ↔ Nonempty (Path s v) :=
  hc.shortestPathDist_eq_top_iff.not.trans not_isEmpty_iff

/-- Under conservative `c`, when `v` is reachable from `s`, `shortestPathDist c s v` is attained
by a simple walk `p : Path s v` of length `< Fintype.card V`. -/
theorem IsConservativeWeight.exists_lt_card_addWeight_eq_shortestPathDist [Fintype V]
    (hc : IsConservativeWeight c) {s v : V} (hreach : Nonempty (Path s v)) :
    ∃ p : Path s v, p.vertices.Nodup ∧ p.length < Fintype.card V ∧
      ((p.addWeight c : K) : WithTop K) = shortestPathDist c s v := by
  classical
  let _ := fun u w : V ↦ Fintype.ofFinite (u ⟶ w)
  rcases hreach with ⟨p₀⟩
  obtain ⟨q₀, -, hq₀_lt⟩ := p₀.exists_length_lt_card
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  obtain ⟨p₁, -, hp₁_eq⟩ :=
    exists_length_le_addWeight_eq_bellmanFordDist c (k := Fintype.card V - 1) ⟨q₀, by omega⟩
  rw [← hc.shortestPathDist_eq_bellmanFordDist_card_sub_one] at hp₁_eq
  obtain ⟨p, hp_nd, -, hp_le⟩ := hc.exists_nodup_vertices_addWeight_le p₁
  exact ⟨p, hp_nd, p.length_lt_card_of_nodup_vertices hp_nd,
    le_antisymm ((WithTop.coe_le_coe.mpr hp_le).trans hp₁_eq.le)
      (hc.shortestPathDist_le_addWeight p)⟩

/-- **Bellman optimality triangle inequality**: for conservative `c` and `e : u ⟶ v`,
`shortestPathDist c s v ≤ shortestPathDist c s u + c e`. -/
theorem IsConservativeWeight.shortestPathDist_le_add [Finite V] (hc : IsConservativeWeight c)
    (s : V) {u v : V} (e : u ⟶ v) :
    shortestPathDist c s v ≤ shortestPathDist c s u + (c e : WithTop K) := by
  classical
  let _ := Fintype.ofFinite V; let _ := fun a b : V ↦ Fintype.ofFinite (a ⟶ b)
  rw [← hc.bellmanFordDist_eq_shortestPathDist (Nat.le_succ _) v,
    hc.shortestPathDist_eq_bellmanFordDist_card_sub_one s u]
  exact bellmanFordDist_succ_le_add c s (Fintype.card V - 1) e
end OrderedMonoid

/-- Under conservative `c`, reweighting by `π` shifts `shortestPathDist` by `π s - π v`. -/
theorem IsConservativeWeight.shortestPathDist_reducedCost [Finite V] [AddCommGroup K]
    [LinearOrder K] [IsOrderedAddMonoid K] {c : ∀ {u v : V}, (u ⟶ v) → K}
    (hc : IsConservativeWeight c) (π : V → K) (s v : V) :
    shortestPathDist (reducedCost c π) s v =
      shortestPathDist c s v + ((π s - π v : K) : WithTop K) := by
  classical
  let _ := Fintype.ofFinite V; let _ := fun a b : V ↦ Fintype.ofFinite (a ⟶ b)
  have hc' : IsConservativeWeight (reducedCost c π) :=
    (isConservativeWeight_reducedCost_iff π).mpr hc
  rw [hc'.shortestPathDist_eq_bellmanFordDist_card_sub_one,
    hc.shortestPathDist_eq_bellmanFordDist_card_sub_one, bellmanFordDist_reducedCost]
end FiniteConservative
end BellmanFord

/-! ### Shortest-path strong LP duality and complementary slackness -/

section StrongDuality
section GeneralSlackness
variable {V : Type*} [Quiver V] {K : Type*}

/-- Vanishing of `p.addWeight (reducedCost c π)` is equivalent to `p.addWeight c = π t - π s`. -/
theorem Path.addWeight_reducedCost_eq_zero_iff [AddCommGroup K]
    {c : ∀ {u v : V}, (u ⟶ v) → K} {π : V → K} {s t : V} (p : Path s t) :
    p.addWeight (reducedCost c π) = 0 ↔ p.addWeight c = π t - π s := by
  rw [p.addWeight_reducedCost]
  exact ⟨fun h ↦ sub_eq_zero.mp (by rw [← h]; abel), fun h ↦ by rw [h]; abel⟩

section OrderedGroup
variable [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K]
variable {c : ∀ {u v : V}, (u ⟶ v) → K} {π : V → K}

/-- Under feasible `π`, `p.addWeight (reducedCost c π) = 0` iff all arrows along `p` have zero
reduced cost. -/
theorem IsFeasiblePotential.addWeight_reducedCost_eq_zero_iff_forall_arrow
    (hπ : IsFeasiblePotential c π) {s t : V} (p : Path s t) :
    p.addWeight (reducedCost c π) = 0 ↔ ∀ ⦃u v : V⦄ (e : u ⟶ v) (p₁ : Path s u) (p₂ : Path v t),
      p = (p₁.cons e).comp p₂ → reducedCost c π e = 0 :=
  p.addWeight_eq_zero_iff_of_nonneg (isFeasiblePotential_iff_reducedCost_nonneg.mp hπ)

/-- **Certificate of joint primal-dual optimality**: on an arbitrary quiver over a partially
ordered abelian group `K`, if `π` is feasible for `c` and `p.addWeight c = π t - π s`, then `p`
minimizes `addWeight c` and `π` maximizes `π' t - π' s` over all feasible potentials `π'`. -/
theorem IsFeasiblePotential.optimality_of_addWeight_eq_sub (hπ : IsFeasiblePotential c π)
    {s t : V} {p : Path s t} (hp : p.addWeight c = π t - π s) :
    (∀ q : Path s t, p.addWeight c ≤ q.addWeight c) ∧
      (∀ π' : V → K, IsFeasiblePotential c π' → π' t - π' s ≤ π t - π s) :=
  ⟨fun q ↦ hp.trans_le (hπ.sub_le_addWeight q), fun _ hπ' ↦ (hπ'.sub_le_addWeight p).trans hp.le⟩

/-- Under feasible `π`, `p.addWeight c = π t - π s` certifies both `IsLeast` over `s`–`t` walk
weights and `IsGreatest` over feasible potential differences `π' t - π' s`. -/
theorem IsFeasiblePotential.isLeast_and_isGreatest_of_addWeight_eq_sub
    (hπ : IsFeasiblePotential c π) {s t : V} {p : Path s t} (hp : p.addWeight c = π t - π s) :
    IsLeast (Set.range fun q : Path s t ↦ q.addWeight c) (p.addWeight c) ∧
      IsGreatest {d : K | ∃ π' : V → K, IsFeasiblePotential c π' ∧ π' t - π' s = d}
        (π t - π s) := by
  obtain ⟨hprim, hdual⟩ := hπ.optimality_of_addWeight_eq_sub hp
  exact ⟨⟨⟨p, rfl⟩, by rintro _ ⟨q, rfl⟩; exact hprim q⟩,
    ⟨⟨π, hπ, rfl⟩, by rintro _ ⟨π', hπ', rfl⟩; exact hdual π' hπ'⟩⟩

/-- **Fixed-pair shortest-path complementary slackness (`List.TFAE`)**: on an arbitrary quiver
over a partially ordered abelian group `K`, for any walk `p : Path s t` and feasible potential `π`,
`p.addWeight c = π t - π s`, vanishing walk reduced cost, vanishing arrow reduced costs along `p`,
and arrow potential tightness along `p` are equivalent. -/
theorem IsFeasiblePotential.complementary_slackness_pair_tfae (hπ : IsFeasiblePotential c π)
    {s t : V} (p : Path s t) :
    List.TFAE
      [p.addWeight c = π t - π s,
       p.addWeight (reducedCost c π) = 0,
       ∀ ⦃u v : V⦄ (e : u ⟶ v) (p₁ : Path s u) (p₂ : Path v t),
         p = (p₁.cons e).comp p₂ → reducedCost c π e = 0,
       ∀ ⦃u v : V⦄ (e : u ⟶ v) (p₁ : Path s u) (p₂ : Path v t),
         p = (p₁.cons e).comp p₂ → π v - π u = c e] := by
  tfae_have 1 ↔ 2 := p.addWeight_reducedCost_eq_zero_iff.symm
  tfae_have 2 ↔ 3 := hπ.addWeight_reducedCost_eq_zero_iff_forall_arrow p
  tfae_have 3 ↔ 4 := forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦ reducedCost_eq_zero_iff
  tfae_finish
end OrderedGroup
end GeneralSlackness

section FiniteDuality
variable {V : Type*} [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)]
variable {K : Type*} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
variable {c : ∀ {u v : V}, (u ⟶ v) → K}

/-- **Global single-source shortest-path potential**: for conservative `c` and source `s : V`,
there exists a feasible potential `π : V → K` with `π s = 0` and
`shortestPathDist c s t = ((π t - π s : K) : WithTop K)` on all `s`-reachable `t : V`. -/
theorem IsConservativeWeight.exists_shortestPath_potential (hc : IsConservativeWeight c) (s : V) :
    ∃ π : V → K, IsFeasiblePotential c π ∧ π s = 0 ∧
      ∀ t : V, Nonempty (Path s t) → shortestPathDist c s t = ((π t - π s : K) : WithTop K) := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨π₀, hπ₀⟩ := exists_isFeasiblePotential_iff_isConservativeWeight.mpr hc
  let c' : ∀ {u v : V}, (u ⟶ v) → K := reducedCost c π₀
  have hc'_nonneg : ∀ ⦃u v : V⦄ (e : u ⟶ v), 0 ≤ c' e :=
    isFeasiblePotential_iff_reducedCost_nonneg.mp hπ₀
  have hc'_cons : IsConservativeWeight c' := isConservativeWeight_of_nonneg hc'_nonneg
  let R : Finset V := Finset.univ.filter fun v : V ↦ Nonempty (Path s v)
  have hsR : s ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ s, ⟨Path.nil⟩⟩
  let rawDist : V → K := fun v ↦ if hv : Nonempty (Path s v) then
    (shortestPathDist c' s v).untop (hc'_cons.shortestPathDist_ne_top_iff.mpr hv) else 0
  let d' : V → K := fun v ↦ if Nonempty (Path s v) then rawDist v else R.sup' ⟨s, hsR⟩ rawDist
  have hd'_coe : ∀ {v : V}, Nonempty (Path s v) → (d' v : WithTop K) = shortestPathDist c' s v :=
    fun hv ↦ by dsimp only [d', rawDist]; split_ifs; exact WithTop.coe_untop _ _
  have hd'_s : d' s = 0 :=
    WithTop.coe_inj.mp ((hd'_coe ⟨Path.nil⟩).trans (hc'_cons.shortestPathDist_self s))
  have hd'_feas : IsFeasiblePotential c' d' := fun u v e ↦ by
    by_cases hu : Nonempty (Path s u)
    · have hv : Nonempty (Path s v) := let ⟨p⟩ := hu; ⟨p.cons e⟩
      have htri := hc'_cons.shortestPathDist_le_add s e
      rw [← hd'_coe hv, ← hd'_coe hu, ← WithTop.coe_add, WithTop.coe_le_coe] at htri
      exact sub_le_iff_le_add'.mpr htri
    · dsimp only [d']; split_ifs with hv
      · exact (sub_nonpos.mpr (Finset.le_sup' rawDist
          (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩))).trans (hc'_nonneg e)
      · rw [sub_self]; exact hc'_nonneg e
  let π : V → K := fun v ↦ π₀ v - π₀ s + d' v
  refine ⟨π, fun u v e ↦ ?_, by simp only [π, hd'_s]; abel, fun t ht ↦ ?_⟩
  · calc π v - π u = (π₀ v - π₀ u) + (d' v - d' u) := by simp only [π]; abel
      _ ≤ (π₀ v - π₀ u) + (c e + π₀ u - π₀ v) := add_le_add_right (hd'_feas e) _
      _ = c e := by abel
  · have hshift := hc.shortestPathDist_reducedCost π₀ s t
    obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp (hc.shortestPathDist_ne_top_iff.mpr ht)
    rw [← hd'_coe ht, ← hx, ← WithTop.coe_add, WithTop.coe_inj] at hshift
    rw [← hx, WithTop.coe_inj, eq_sub_of_add_eq hshift.symm]; simp only [π, hd'_s]; abel

/-- Under conservative `c`, `p : Path s t` attains `shortestPathDist c s t` iff it minimizes
`addWeight c` over all walks `q : Path s t`. -/
theorem IsConservativeWeight.coe_addWeight_eq_shortestPathDist_iff (hc : IsConservativeWeight c)
    {s t : V} (p : Path s t) :
    ((p.addWeight c : K) : WithTop K) = shortestPathDist c s t ↔
      ∀ q : Path s t, p.addWeight c ≤ q.addWeight c := by
  classical
  let _ := Fintype.ofFinite V
  refine ⟨fun hp q ↦ WithTop.coe_le_coe.mp (hp.le.trans (hc.shortestPathDist_le_addWeight q)),
    fun hmin ↦ ?_⟩
  obtain ⟨p₀, -, -, hp₀_eq⟩ := hc.exists_lt_card_addWeight_eq_shortestPathDist ⟨p⟩
  exact le_antisymm (hp₀_eq ▸ WithTop.coe_le_coe.mpr (hmin p₀)) (hc.shortestPathDist_le_addWeight p)

/-- **Complementary slackness (walk reduced-cost form)**: under conservative `c`, `p` minimizes
`addWeight c` iff `∃ π` feasible for `c` with `p.addWeight (reducedCost c π) = 0`. -/
theorem IsConservativeWeight.addWeight_le_iff_exists_reducedCost_zero (hc : IsConservativeWeight c)
    {s t : V} (p : Path s t) :
    (∀ q : Path s t, p.addWeight c ≤ q.addWeight c) ↔
      ∃ π : V → K, IsFeasiblePotential c π ∧ p.addWeight (reducedCost c π) = 0 := by
  refine ⟨fun hmin ↦ ?_, fun ⟨π, hπ, hrc0⟩ q ↦
    (p.addWeight_reducedCost_eq_zero_iff.mp hrc0).trans_le (hπ.sub_le_addWeight q)⟩
  obtain ⟨π, hπ, -, hπ_dist⟩ := hc.exists_shortestPath_potential s
  have hp_dist := (hc.coe_addWeight_eq_shortestPathDist_iff p).mpr hmin
  exact ⟨π, hπ, p.addWeight_reducedCost_eq_zero_iff.mpr
    (WithTop.coe_inj.mp (hp_dist.trans (hπ_dist t ⟨p⟩)))⟩

/-- **Complementary slackness (potential-difference form)**: under conservative `c`, `p` minimizes
`addWeight c` iff `∃ π` feasible for `c` with `p.addWeight c = π t - π s`. -/
theorem IsConservativeWeight.addWeight_le_iff_exists_eq_sub (hc : IsConservativeWeight c)
    {s t : V} (p : Path s t) :
    (∀ q : Path s t, p.addWeight c ≤ q.addWeight c) ↔
      ∃ π : V → K, IsFeasiblePotential c π ∧ p.addWeight c = π t - π s := by
  rw [hc.addWeight_le_iff_exists_reducedCost_zero p]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ p.addWeight_reducedCost_eq_zero_iff

/-- **Complementary slackness (per-arrow tightness form)**: under conservative `c`, `p` minimizes
`addWeight c` iff `∃ π` feasible for `c` with `reducedCost c π e = 0` along `p`. -/
theorem IsConservativeWeight.addWeight_le_iff_exists_arrow_slack (hc : IsConservativeWeight c)
    {s t : V} (p : Path s t) :
    (∀ q : Path s t, p.addWeight c ≤ q.addWeight c) ↔
      ∃ π : V → K, IsFeasiblePotential c π ∧
        ∀ ⦃u v : V⦄ (e : u ⟶ v) (p₁ : Path s u) (p₂ : Path v t),
          p = (p₁.cons e).comp p₂ → reducedCost c π e = 0 := by
  rw [hc.addWeight_le_iff_exists_reducedCost_zero p]
  exact exists_congr fun _ ↦ and_congr_right fun hπ ↦
    hπ.addWeight_reducedCost_eq_zero_iff_forall_arrow p

/-- **Equivalent optimality and complementary-slackness characterizations (`List.TFAE`)** for an
`s`–`t` walk `p : Path s t` on a finite quiver under conservative arc weights `c`. -/
theorem IsConservativeWeight.complementary_slackness_tfae (hc : IsConservativeWeight c)
    {s t : V} (p : Path s t) :
    List.TFAE
      [∀ q : Path s t, p.addWeight c ≤ q.addWeight c,
       ((p.addWeight c : K) : WithTop K) = shortestPathDist c s t,
       ∃ π : V → K, IsFeasiblePotential c π ∧ p.addWeight (reducedCost c π) = 0,
       ∃ π : V → K, IsFeasiblePotential c π ∧ p.addWeight c = π t - π s,
       ∃ π : V → K, IsFeasiblePotential c π ∧
         ∀ ⦃u v : V⦄ (e : u ⟶ v) (p₁ : Path s u) (p₂ : Path v t),
           p = (p₁.cons e).comp p₂ → reducedCost c π e = 0] := by
  tfae_have 1 ↔ 2 := (hc.coe_addWeight_eq_shortestPathDist_iff p).symm
  tfae_have 1 ↔ 3 := hc.addWeight_le_iff_exists_reducedCost_zero p
  tfae_have 1 ↔ 4 := hc.addWeight_le_iff_exists_eq_sub p
  tfae_have 1 ↔ 5 := hc.addWeight_le_iff_exists_arrow_slack p
  tfae_finish
end FiniteDuality

section FintypeStrongDuality
variable {V : Type*} [Quiver V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
variable {K : Type*} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
variable {c : ∀ {u v : V}, (u ⟶ v) → K}

/-- **Shortest-path strong LP duality**: under conservative `c`, if `t` is reachable from `s`,
there exist a simple walk `p : Path s t` of length `< Fintype.card V` and a feasible potential `π`
attaining simultaneous primal minimization and dual maximization with common value
`p.addWeight c = π t - π s` matching step `Fintype.card V - 1` and `shortestPathDist c s t`. -/
theorem IsConservativeWeight.exists_path_isFeasiblePotential_eq (hc : IsConservativeWeight c)
    {s t : V} (hreach : Nonempty (Path s t)) :
    ∃ (p : Path s t) (π : V → K),
      p.vertices.Nodup ∧ p.length < Fintype.card V ∧ IsFeasiblePotential c π ∧
      p.addWeight c = π t - π s ∧
      (∀ q : Path s t, p.addWeight c ≤ q.addWeight c) ∧
      (∀ π' : V → K, IsFeasiblePotential c π' → π' t - π' s ≤ π t - π s) ∧
      ((p.addWeight c : K) : WithTop K) = bellmanFordDist c s (Fintype.card V - 1) t ∧
      ((p.addWeight c : K) : WithTop K) = shortestPathDist c s t := by
  obtain ⟨p, hp_nd, hp_lt, hp_dist⟩ := hc.exists_lt_card_addWeight_eq_shortestPathDist hreach
  obtain ⟨π, hπ_feas, -, hπ_dist⟩ := hc.exists_shortestPath_potential s
  have hdist : shortestPathDist c s t = ((π t - π s : K) : WithTop K) := hπ_dist t hreach
  have heq : p.addWeight c = π t - π s := WithTop.coe_inj.mp (hp_dist.trans hdist)
  obtain ⟨hprim, hdual⟩ := hπ_feas.optimality_of_addWeight_eq_sub heq
  exact ⟨p, π, hp_nd, hp_lt, hπ_feas, heq, hprim, hdual,
    hp_dist.trans (hc.shortestPathDist_eq_bellmanFordDist_card_sub_one s t), hp_dist⟩

/-- **Shortest-path strong LP min-max duality (`IsLeast` / `IsGreatest` form)**: under conservative
`c`, if `t` is reachable from `s`, the primal walk-weight minimum and dual feasible-potential
maximum are attained and match step `Fintype.card V - 1` and `shortestPathDist c s t`. -/
theorem IsConservativeWeight.shortest_path_strong_duality (hc : IsConservativeWeight c)
    {s t : V} (hreach : Nonempty (Path s t)) :
    ∃ (p : Path s t) (π : V → K),
      p.vertices.Nodup ∧ p.length < Fintype.card V ∧ IsFeasiblePotential c π ∧
      p.addWeight c = π t - π s ∧
      IsLeast (Set.range fun q : Path s t ↦ q.addWeight c) (p.addWeight c) ∧
      IsGreatest {d : K | ∃ π' : V → K, IsFeasiblePotential c π' ∧ π' t - π' s = d} (π t - π s) ∧
      ((p.addWeight c : K) : WithTop K) = bellmanFordDist c s (Fintype.card V - 1) t ∧
      ((p.addWeight c : K) : WithTop K) = shortestPathDist c s t := by
  obtain ⟨p, π, hp_nd, hp_lt, hπ_feas, heq, -, -, hbf, hsp⟩ :=
    hc.exists_path_isFeasiblePotential_eq hreach
  obtain ⟨hleast, hgreat⟩ := hπ_feas.isLeast_and_isGreatest_of_addWeight_eq_sub heq
  exact ⟨p, π, hp_nd, hp_lt, hπ_feas, heq, hleast, hgreat, hbf, hsp⟩
end FintypeStrongDuality
end StrongDuality

/-! ### Non-vacuity and nontrivial separation witnesses on `Fin 2` -/

section Witnesses

/-- Concrete 2-cycle quiver structure on `Fin 2` with arrows `0 ⟶ 1` and `1 ⟶ 0`. -/
@[instance_reducible] def finTwoCycleQuiver : Quiver (Fin 2) where Hom u v := PLift (u ≠ v)

/-- Definitional formula for `Quiver.finTwoCycleQuiver`. -/
lemma finTwoCycleQuiver_def : finTwoCycleQuiver = ⟨fun u v : Fin 2 ↦ PLift (u ≠ v)⟩ := rfl

/-- Concrete single-arrow acyclic quiver structure on `Fin 2` with a unique arrow `0 ⟶ 1`. -/
@[instance_reducible] def finTwoArcQuiver : Quiver (Fin 2) where Hom u v := PLift (u < v)

/-- Definitional formula for `Quiver.finTwoArcQuiver`. -/
lemma finTwoArcQuiver_def : finTwoArcQuiver = ⟨fun u v : Fin 2 ↦ PLift (u < v)⟩ := rfl

section CycleWitnesses
attribute [local instance] finTwoCycleQuiver

/-- Conservative `ℤ`-weight on `Fin 2` assigning `-3` to `0 ⟶ 1` and `5` to `1 ⟶ 0`. -/
def finTwoConservativeCost {u v : Fin 2} (_ : u ⟶ v) : ℤ := if u.val = 0 then -3 else 5

/-- Pointwise evaluation of `Quiver.finTwoConservativeCost`. -/
@[simp, grind =] lemma finTwoConservativeCost_apply {u v : Fin 2} (e : u ⟶ v) :
    finTwoConservativeCost e = if u.val = 0 then -3 else 5 := rfl

/-- Non-conservative `ℤ`-weight on `Fin 2` assigning `-3` to `0 ⟶ 1` and `1` to `1 ⟶ 0`. -/
def finTwoNegCycleCost {u v : Fin 2} (_ : u ⟶ v) : ℤ := if u.val = 0 then -3 else 1

/-- Pointwise evaluation of `Quiver.finTwoNegCycleCost`. -/
@[simp, grind =] lemma finTwoNegCycleCost_apply {u v : Fin 2} (e : u ⟶ v) :
    finTwoNegCycleCost e = if u.val = 0 then -3 else 1 := rfl

/-- Positive witness on `Fin 2`: `finTwoConservativeCost` admits potential `0 ↦ 0, 1 ↦ -3`. -/
theorem isFeasiblePotential_finTwoConservativeCost :
    IsFeasiblePotential finTwoConservativeCost (fun v : Fin 2 ↦ if v.val = 0 then 0 else -3) := by
  intro u v e; have hne : u.val ≠ v.val := fun h ↦ e.down (Fin.ext h)
  have hu := u.isLt; have hv := v.isLt; dsimp [finTwoConservativeCost]; omega

/-- Positive witness on `Fin 2`: `finTwoConservativeCost` is conservative despite a negative arc. -/
theorem isConservativeWeight_finTwoConservativeCost :
    IsConservativeWeight finTwoConservativeCost :=
  isFeasiblePotential_finTwoConservativeCost.isConservativeWeight

/-- Separation witness on `Fin 2`: `finTwoConservativeCost` has a strictly negative arrow weight. -/
theorem exists_neg_finTwoConservativeCost :
    ∃ (u v : Fin 2) (e : u ⟶ v), finTwoConservativeCost e < 0 := ⟨0, 1, ⟨by decide⟩, by decide⟩

/-- Negative witness on `Fin 2`: `finTwoNegCycleCost` is not conservative (2-cycle weight `-2`). -/
theorem not_isConservativeWeight_finTwoNegCycleCost :
    ¬ IsConservativeWeight finTwoNegCycleCost := fun hc ↦ by
  have h0 := hc 0 ((Path.nil.cons (⟨by decide⟩ : (0 : Fin 2) ⟶ 1)).cons
    (⟨by decide⟩ : (1 : Fin 2) ⟶ 0))
  simp [finTwoNegCycleCost_apply] at h0

/-- Negative witness on `Fin 2`: `finTwoNegCycleCost` admits no feasible potential `Fin 2 → ℤ`. -/
theorem not_exists_isFeasiblePotential_finTwoNegCycleCost :
    ¬ ∃ π : Fin 2 → ℤ, IsFeasiblePotential finTwoNegCycleCost π :=
  fun ⟨_, hπ⟩ ↦ not_isConservativeWeight_finTwoNegCycleCost hπ.isConservativeWeight

/-- Nontrivial witness on `Fin 2` separating conservative arc weights from nonnegative weights. -/
theorem exists_nontrivial_conservative_neg_arc_witness :
    Nontrivial (Fin 2) ∧ IsConservativeWeight finTwoConservativeCost ∧
      (∃ π : Fin 2 → ℤ, IsFeasiblePotential finTwoConservativeCost π) ∧
      ∃ (u v : Fin 2) (e : u ⟶ v), finTwoConservativeCost e < 0 :=
  ⟨inferInstance, isConservativeWeight_finTwoConservativeCost,
    ⟨_, isFeasiblePotential_finTwoConservativeCost⟩, exists_neg_finTwoConservativeCost⟩

/-- Nontrivial positive and negative separation witness on `Fin 2` for `IsConservativeWeight`. -/
theorem exists_nontrivial_isConservativeWeight_separation :
    Nontrivial (Fin 2) ∧ IsConservativeWeight finTwoConservativeCost ∧
      ¬ IsConservativeWeight finTwoNegCycleCost ∧
      ¬ ∃ π : Fin 2 → ℤ, IsFeasiblePotential finTwoNegCycleCost π :=
  ⟨inferInstance, isConservativeWeight_finTwoConservativeCost,
    not_isConservativeWeight_finTwoNegCycleCost, not_exists_isFeasiblePotential_finTwoNegCycleCost⟩
end CycleWitnesses

section UnreachableWitness
attribute [local instance] finTwoArcQuiver

/-- Totalized-value guard witness on `Fin 2`: in the single-arrow quiver `0 ⟶ 1` of cost `-4`,
`shortestPathDist` is `-4` from `0` to `1` and `⊤` (never `0`) on the unreachable pair `(1, 0)`. -/
theorem shortestPathDist_finTwoArc_unreachable :
    shortestPathDist (fun {_ _ : Fin 2} (_ : _ ⟶ _) ↦ (-4 : ℤ)) 0 1 = ((-4 : ℤ) : WithTop ℤ) ∧
      shortestPathDist (fun {_ _ : Fin 2} (_ : _ ⟶ _) ↦ (-4 : ℤ)) 1 0 = ⊤ := by
  constructor
  · have hπ : IsFeasiblePotential (fun {_ _ : Fin 2} (_ : _ ⟶ _) ↦ (-4 : ℤ))
        (fun v : Fin 2 ↦ if v.val = 0 then 0 else -4) := fun u v e ↦ by
      have huv : u.val < v.val := e.down; have hu := u.isLt; have hv := v.isLt; dsimp; omega
    let e01 : (0 : Fin 2) ⟶ 1 := ⟨by decide⟩
    refine shortestPathDist_eq_of_isGLB (IsLeast.isGLB ⟨⟨e01.toPath, by simp⟩, ?_⟩)
    rintro _ ⟨p, rfl⟩; exact WithTop.coe_le_coe.mpr (by simpa using hπ.sub_le_addWeight p)
  · refine shortestPathDist_eq_top_of_isEmpty _ ⟨fun p ↦ ?_⟩
    have hmono : ∀ {a b : Fin 2}, Path a b → a ≤ b := fun q ↦ by
      induction q with | nil => exact le_rfl | cons _ e ih => exact ih.trans e.down.le
    have hle := hmono p; omega
end UnreachableWitness
end Witnesses
end Quiver
