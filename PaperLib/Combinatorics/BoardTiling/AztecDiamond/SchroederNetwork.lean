module

public import PaperLib.Combinatorics.BoardTiling.AztecDiamond.HankelRecurrence
public import PaperLib.Combinatorics.Network.GesselViennot
public import Mathlib.Data.Int.Interval

/-!
# Planar Large Schröder Network, Column Intervals, and LGV Determinant Evaluation

This module constructs the finite planar Large Schröder directed acyclic network in rotated
column-crossing coordinates `(a, c) = ((x + y) / 2, (x - y) / 2)`, evaluates its single-path
total weights in terms of `Combinatorics.schroederDP` and `Combinatorics.schroederSeq`, develops
the column-interval theory `[c(a), d(a)]` of directed walks, proves non-existence of
vertex-disjoint path tuples for non-identity permutations, and evaluates the once-shifted Hankel
determinant `Combinatorics.hankel1` via the Lindström–Gessel–Viennot lemma:

1. **Rotated `(a, c)` Large Schröder DAG**: finite vertex set `Combinatorics.SchroederVertex`,
   simple directed edges `Combinatorics.SchroederEdge` (up, down, and flat steps), acyclicity
   `Combinatorics.schroederGraph_isAcyclic`, height-dependent edge weights
   `Combinatorics.schroederEdgeWeight`, and diagonal sources/sinks
   `Combinatorics.schroederSource` and `Combinatorics.schroederSink`.
2. **Dynamic-programming path-weight evaluation**: exact evaluation of `TauCeti.totalPathWeight`
   to `Combinatorics.schroederSink` via `Combinatorics.schroederDP`
   (`Combinatorics.totalPathWeight_schroederSink_of_le`) and source-to-sink evaluation
   `Combinatorics.totalPathWeight_schroederSource_schroederSink`.
3. **Column intervals and LGV determinant**: column extrema `Combinatorics.schroederColMin` and
   `Combinatorics.schroederColMax`, contiguous column-interval membership
   `Combinatorics.mem_vertices_iff_schroederColInterval`, downward non-crossing propagation,
   elimination of non-identity permutations
   `Combinatorics.not_isNonIntersecting_schroeder_of_ne_one`, and the LGV formula
   `Combinatorics.hankel1_eq_sum_nonIntersecting`.

## Main declarations

* `Combinatorics.SchroederVertex`, `Combinatorics.SchroederEdge`,
  `Combinatorics.schroederGraph_isAcyclic`, `Combinatorics.schroederEdgeWeight`,
  `Combinatorics.schroederSource`, `Combinatorics.schroederSink`: finite Large Schröder network.
* `Combinatorics.totalPathWeight_schroederSink_of_le`,
  `Combinatorics.totalPathWeight_schroederSource_schroederSink`: path-weight evaluations.
* `Combinatorics.schroederColMin`, `Combinatorics.schroederColMax`,
  `Combinatorics.mem_vertices_iff_schroederColInterval`,
  `Combinatorics.areVertexDisjoint_iff_schroederColInterval`,
  `Combinatorics.schroederColMax_lt_schroederColMin_of_disjoint`: column-interval API.
* `Combinatorics.not_isNonIntersecting_schroeder_of_ne_one`,
  `Combinatorics.hankel1_eq_sum_nonIntersecting`: planar non-crossing ordering and LGV determinant
  evaluation of `Combinatorics.hankel1`.

## References

* Grace Zhang, *Stable Cluster Variables*, arXiv:1810.03699 (2018) (source licensed under CC BY
  4.0).
-/

public section

namespace Combinatorics

section NetworkDefs

/-- Vertex of the rotated `(a, c)` planar Large Schröder network of order `k`, consisting of
lattice points `(a, c) ∈ ℤ × ℤ` satisfying `-k ≤ c ≤ a ≤ k`, with height `(a - c).toNat`. -/
@[expose]
def SchroederVertex (k : ℕ) : Type :=
  { p : ℤ × ℤ // -(k : ℤ) ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ (k : ℤ) }

@[ext]
theorem SchroederVertex.ext {k : ℕ} {u v : SchroederVertex k} (h : u.val = v.val) : u = v :=
  Subtype.ext h

/-- Decidable equality on `Combinatorics.SchroederVertex`. -/
instance instDecidableEqSchroederVertex (k : ℕ) : DecidableEq (SchroederVertex k) :=
  inferInstanceAs (DecidableEq { p : ℤ × ℤ // -(k : ℤ) ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ (k : ℤ) })

/-- Finite enumeration of `Combinatorics.SchroederVertex` inside `[-k, k] × [-k, k]`. -/
instance instFintypeSchroederVertex (k : ℕ) : Fintype (SchroederVertex k) :=
  let S : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(k : ℤ)) (k : ℤ) ×ˢ Finset.Icc (-(k : ℤ)) (k : ℤ)).filter fun p ↦ p.2 ≤ p.1
  Fintype.ofEquiv { p : ℤ × ℤ // p ∈ S }
    { toFun := fun ⟨p, hp⟩ ↦ ⟨p, by
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp; omega⟩
      invFun := fun ⟨p, hp⟩ ↦ ⟨p, by
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Elementary directed step in the rotated `(a, c)` Large Schröder network of order `k`:
an up-step `(a, c) → (a, c - 1)`, a down-step `(a, c) → (a - 1, c)`, or a flat step
`(a, c) → (a - 1, c - 1)`. -/
@[expose]
def SchroederEdge (k : ℕ) (u v : SchroederVertex k) : Type :=
  PLift (v.val = (u.val.1, u.val.2 - 1) ∨ v.val = (u.val.1 - 1, u.val.2) ∨
      v.val = (u.val.1 - 1, u.val.2 - 1))

/-- At most one directed edge connects any pair of vertices in `SchroederEdge k`. -/
instance instSubsingletonSchroederEdge (k : ℕ) (u v : SchroederVertex k) :
    Subsingleton (SchroederEdge k u v) :=
  inferInstanceAs (Subsingleton (PLift _))

/-- Decidable equality on `Combinatorics.SchroederEdge`. -/
instance instDecidableEqSchroederEdge (k : ℕ) (u v : SchroederVertex k) :
    DecidableEq (SchroederEdge k u v) :=
  fun a b ↦ isTrue (Subsingleton.elim a b)

/-- Finite enumeration of `Combinatorics.SchroederEdge`. -/
instance instFintypeSchroederEdge (k : ℕ) (u v : SchroederVertex k) :
    Fintype (SchroederEdge k u v) :=
  if h : v.val = (u.val.1, u.val.2 - 1) ∨ v.val = (u.val.1 - 1, u.val.2) ∨
      v.val = (u.val.1 - 1, u.val.2 - 1)
  then ⟨{⟨h⟩}, fun ⟨_⟩ ↦ Finset.mem_singleton_self _⟩
  else ⟨∅, fun ⟨h'⟩ ↦ (h h').elim⟩

private lemma coord_sum_lt_of_edge {k : ℕ} {u v : SchroederVertex k} (e : SchroederEdge k u v) :
    v.val.1 + v.val.2 + 1 ≤ u.val.1 + u.val.2 := by
  rcases e.down with h | h | h <;> rw [h] <;> omega

private lemma coord_sum_walk_le {k : ℕ} {u v : SchroederVertex k}
    (p : TauCeti.ArrowWalk (SchroederEdge k) u v) :
    v.val.1 + v.val.2 + (p.length : ℤ) ≤ u.val.1 + u.val.2 := by
  induction p with
  | nil => simp
  | @cons b c p' e ih =>
    have he := coord_sum_lt_of_edge e
    have hlen : @Quiver.Path.length (SchroederVertex k) ⟨SchroederEdge k⟩ u c
        (@Quiver.Path.cons (SchroederVertex k) ⟨SchroederEdge k⟩ u b c p' e) =
      @Quiver.Path.length (SchroederVertex k) ⟨SchroederEdge k⟩ u b p' + 1 := rfl
    change c.val.1 + c.val.2 + ↑(@Quiver.Path.length (SchroederVertex k) ⟨SchroederEdge k⟩ u c
      (@Quiver.Path.cons (SchroederVertex k) ⟨SchroederEdge k⟩ u b c p' e)) ≤ u.val.1 + u.val.2
    rw [hlen]
    change b.val.1 + b.val.2 + ↑(@Quiver.Path.length (SchroederVertex k) ⟨SchroederEdge k⟩ u b p') ≤
      u.val.1 + u.val.2 at ih
    omega

/-- The finite Large Schröder network `(SchroederVertex k, SchroederEdge k)` is directed acyclic,
since `a + c` strictly decreases along every directed edge. -/
theorem schroederGraph_isAcyclic (k : ℕ) :
    @TauCeti.Quiver.IsAcyclic (SchroederVertex k) ⟨SchroederEdge k⟩ := by
  rw [@TauCeti.Quiver.isAcyclic_iff_forall_length_eq_zero (SchroederVertex k) ⟨SchroederEdge k⟩]
  intro u p
  have h : u.val.1 + u.val.2 +
      (@Quiver.Path.length (SchroederVertex k) ⟨SchroederEdge k⟩ u u p : ℤ) ≤
      u.val.1 + u.val.2 := coord_sum_walk_le p
  omega

/-- Multiplicative edge weight on `SchroederEdge k`: `schroederU y₀ y₁ y₂ y₃ y` on up-steps,
`1` on down-steps, and `schroederE y₀ y₁ y₂ y₃ y` on flat steps, where `y = (u.1.1 - u.1.2).toNat`
is the height of `u` above the main diagonal `a = c`. -/
def schroederEdgeWeight {F : Type*} [Field F] (y₀ y₁ y₂ y₃ : F) {k : ℕ}
    (u v : SchroederVertex k) (_ : SchroederEdge k u v) : F :=
  let y := (u.val.1 - u.val.2).toNat
  if v.val = (u.val.1, u.val.2 - 1) then schroederU y₀ y₁ y₂ y₃ y
  else if v.val = (u.val.1 - 1, u.val.2) then 1
  else schroederE y₀ y₁ y₂ y₃ y

/-- Definitional formula for `Combinatorics.schroederEdgeWeight`. -/
theorem schroederEdgeWeight_def {F : Type*} [Field F] (y₀ y₁ y₂ y₃ : F) {k : ℕ}
    (u v : SchroederVertex k) (e : SchroederEdge k u v) :
    schroederEdgeWeight y₀ y₁ y₂ y₃ u v e =
      if v.val = (u.val.1, u.val.2 - 1) then schroederU y₀ y₁ y₂ y₃ (u.val.1 - u.val.2).toNat
      else if v.val = (u.val.1 - 1, u.val.2) then 1
      else schroederE y₀ y₁ y₂ y₃ (u.val.1 - u.val.2).toNat := by rfl

theorem schroederEdgeWeight_up {F : Type*} [Field F] (y₀ y₁ y₂ y₃ : F) {k : ℕ}
    {u v : SchroederVertex k} (e : SchroederEdge k u v) (h : v.val = (u.val.1, u.val.2 - 1)) :
    schroederEdgeWeight y₀ y₁ y₂ y₃ u v e = schroederU y₀ y₁ y₂ y₃ (u.val.1 - u.val.2).toNat := by
  simp [schroederEdgeWeight_def, h]

theorem schroederEdgeWeight_down {F : Type*} [Field F] (y₀ y₁ y₂ y₃ : F) {k : ℕ}
    {u v : SchroederVertex k} (e : SchroederEdge k u v) (h : v.val = (u.val.1 - 1, u.val.2)) :
    schroederEdgeWeight y₀ y₁ y₂ y₃ u v e = 1 := by
  simp [schroederEdgeWeight_def, h]

theorem schroederEdgeWeight_flat {F : Type*} [Field F] (y₀ y₁ y₂ y₃ : F) {k : ℕ}
    {u v : SchroederVertex k} (e : SchroederEdge k u v) (h : v.val = (u.val.1 - 1, u.val.2 - 1)) :
    schroederEdgeWeight y₀ y₁ y₂ y₃ u v e = schroederE y₀ y₁ y₂ y₃ (u.val.1 - u.val.2).toNat := by
  simp [schroederEdgeWeight_def, h]

/-- The `i`-th diagonal source `(i + 1, i + 1)` in `SchroederVertex k`. -/
def schroederSource (k : ℕ) (i : Fin k) : SchroederVertex k :=
  ⟨((i.val : ℤ) + 1, (i.val : ℤ) + 1), by have := i.isLt; omega⟩

@[simp, grind =]
theorem schroederSource_coe (k : ℕ) (i : Fin k) :
    (schroederSource k i).val = ((i.val : ℤ) + 1, (i.val : ℤ) + 1) := by rfl

/-- The `j`-th diagonal sink `(-j, -j)` in `SchroederVertex k`. -/
def schroederSink (k : ℕ) (j : Fin k) : SchroederVertex k :=
  ⟨(-(j.val : ℤ), -(j.val : ℤ)), by have := j.isLt; omega⟩

@[simp, grind =]
theorem schroederSink_coe (k : ℕ) (j : Fin k) :
    (schroederSink k j).val = (-(j.val : ℤ), -(j.val : ℤ)) := by rfl

end NetworkDefs

section PathWeightDP

variable {F : Type*} [Field F]

private lemma walk_coord_mono {k : ℕ} {u v : SchroederVertex k}
    (p : TauCeti.ArrowWalk (SchroederEdge k) u v) :
    v.val.1 ≤ u.val.1 ∧ v.val.2 ≤ u.val.2 := by
  induction p with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | @cons b c _ e ih =>
    rcases e.down with h | h | h <;> rw [h] <;> omega

private lemma totalPathWeight_schroederSink_of_lt (y₀ y₁ y₂ y₃ : F) {k : ℕ}
    (u : SchroederVertex k) (j : Fin k) (hlt : u.val.2 < -(j.val : ℤ)) :
    TauCeti.totalPathWeight (schroederGraph_isAcyclic k) (schroederEdgeWeight y₀ y₁ y₂ y₃)
      u (schroederSink k j) = 0 := by
  refine TauCeti.totalPathWeight_eq_zero_of_isEmpty _ _ ⟨fun p ↦ ?_⟩
  have hle := (walk_coord_mono p).2
  rw [schroederSink_coe] at hle; omega

private lemma exists_first_step {k : ℕ} {u t : SchroederVertex k}
    (p : TauCeti.ArrowWalk (SchroederEdge k) u t) (hne : u ≠ t) :
    ∃ (w : SchroederVertex k) (e : SchroederEdge k u w)
      (q : TauCeti.ArrowWalk (SchroederEdge k) w t),
      p = ((TauCeti.ArrowWalk.nil u).cons e).comp q := by
  induction p with
  | nil => exact (hne rfl).elim
  | @cons b c p' elast ih =>
    by_cases hub : u = b
    · subst hub
      have hp0 : p' = TauCeti.ArrowWalk.nil u :=
        @TauCeti.Quiver.IsAcyclic.eq_nil (SchroederVertex k) ⟨SchroederEdge k⟩
          (schroederGraph_isAcyclic k) u p'
      subst hp0
      exact ⟨c, elast, TauCeti.ArrowWalk.nil c, rfl⟩
    · obtain ⟨w, e, q, hp'⟩ := ih hub
      exact ⟨w, e, q.cons elast, by rw [hp']; rfl⟩

private lemma totalPathWeight_eq_sum_outEdges (y₀ y₁ y₂ y₃ : F) {k : ℕ}
    {u t : SchroederVertex k} (hne : u ≠ t) :
    TauCeti.totalPathWeight (schroederGraph_isAcyclic k) (schroederEdgeWeight y₀ y₁ y₂ y₃) u t =
      ∑ w : SchroederVertex k, ∑ e : SchroederEdge k u w,
        schroederEdgeWeight y₀ y₁ y₂ y₃ u w e *
          TauCeti.totalPathWeight (schroederGraph_isAcyclic k)
            (schroederEdgeWeight y₀ y₁ y₂ y₃) w t := by
  set wt := schroederEdgeWeight y₀ y₁ y₂ y₃
  set hacyc := schroederGraph_isAcyclic k
  let S : Finset (Σ w : SchroederVertex k,
      Σ _ : SchroederEdge k u w, TauCeti.ArrowWalk (SchroederEdge k) w t) :=
    Finset.univ.sigma fun w ↦ Finset.univ.sigma fun _ ↦ TauCeti.arrowWalkFinset hacyc w t
  have hbij : ∑ p ∈ TauCeti.arrowWalkFinset hacyc u t, TauCeti.pathWeight wt p =
      ∑ x ∈ S, wt u x.1 x.2.1 * TauCeti.pathWeight wt x.2.2 := by
    symm
    refine Finset.sum_bij (fun x _ ↦ ((TauCeti.ArrowWalk.nil u).cons x.2.1).comp x.2.2)
      (fun _ _ ↦ TauCeti.mem_arrowWalkFinset hacyc _) ?_ ?_ ?_
    · rintro ⟨w₁, e₁, q₁⟩ _ ⟨w₂, e₂, q₂⟩ _ heq
      have hv := congrArg TauCeti.ArrowWalk.vertices heq
      rw [TauCeti.ArrowWalk.vertices_nil_cons_comp,
        TauCeti.ArrowWalk.vertices_nil_cons_comp] at hv
      have hq_vert : q₁.vertices = q₂.vertices := List.cons.inj hv |>.2
      have hw : w₁ = w₂ := by
        have hhead := congrArg List.head? hq_vert
        rwa [@Quiver.Path.vertices_head? (SchroederVertex k) ⟨SchroederEdge k⟩,
          @Quiver.Path.vertices_head? (SchroederVertex k) ⟨SchroederEdge k⟩,
          Option.some.injEq] at hhead
      subst hw
      obtain rfl : e₁ = e₂ := Subsingleton.elim e₁ e₂
      obtain rfl : q₁ = q₂ := TauCeti.ArrowWalk.vertices_injective hq_vert
      rfl
    · intro p _
      obtain ⟨w, e, q, rfl⟩ := exists_first_step p hne
      exact ⟨⟨w, e, q⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _, TauCeti.mem_arrowWalkFinset hacyc q⟩⟩, rfl⟩
    · rintro ⟨w, e, q⟩ _
      rw [TauCeti.pathWeight_comp, TauCeti.pathWeight_cons, TauCeti.pathWeight_nil, one_mul]
  rw [TauCeti.totalPathWeight_def, hbij, Finset.sum_sigma, Finset.sum_congr rfl]
  intro w _; rw [Finset.sum_sigma, Finset.sum_congr rfl]
  intro e _; rw [TauCeti.totalPathWeight_def, Finset.mul_sum]

private lemma sum_edge_single {k : ℕ} {u w : SchroederVertex k} (e : SchroederEdge k u w)
    (f : SchroederEdge k u w → F) :
    ∑ e' : SchroederEdge k u w, f e' = f e :=
  Fintype.sum_eq_single e fun e' hne ↦ (hne (Subsingleton.elim e' e)).elim

private lemma totalPathWeight_sink_aux (y₀ y₁ y₂ y₃ : F) {k : ℕ} (j : Fin k) :
    ∀ (dx : ℕ) (u : SchroederVertex k), -(j.val : ℤ) ≤ u.val.2 →
      (u.val.1 + (j.val : ℤ)).toNat + (u.val.2 + (j.val : ℤ)).toNat = dx →
      TauCeti.totalPathWeight (schroederGraph_isAcyclic k) (schroederEdgeWeight y₀ y₁ y₂ y₃)
        u (schroederSink k j) =
        schroederDP y₀ y₁ y₂ y₃ dx (u.val.1 - u.val.2).toNat
  | 0, u, hju, hdx => by
    have hu_prop := u.property
    have heq : u = schroederSink k j := by
      ext <;> dsimp [schroederSink] <;> omega
    subst heq; simp
  | 1, u, hju, hdx => by
    have hu_prop := u.property; have hj_lt := j.isLt
    have ha : u.val.1 = -(j.val : ℤ) + 1 := by omega
    have hc : u.val.2 = -(j.val : ℤ) := by omega
    have hne : u ≠ schroederSink k j := fun h ↦ by
      have := congrArg (fun v ↦ v.val.1) h; simp [ha] at this
    rw [totalPathWeight_eq_sum_outEdges y₀ y₁ y₂ y₃ hne,
      Fintype.sum_eq_single (schroederSink k j)]
    · have he : SchroederEdge k u (schroederSink k j) :=
        ⟨Or.inr (Or.inl (by ext <;> simp [ha, hc]))⟩
      rw [sum_edge_single he, schroederEdgeWeight_down _ _ _ _ he (by ext <;> simp [ha, hc]),
        TauCeti.totalPathWeight_self, mul_one, schroederDP_one]
      simp [ha, hc]
    · intro w hw
      by_cases he : Nonempty (SchroederEdge k u w)
      · obtain ⟨e⟩ := he
        have hwlt : w.val.2 < -(j.val : ℤ) := by
          rcases e.down with h | h | h
          · rw [h]; simp [hc]
          · exfalso; apply hw; apply SchroederVertex.ext
            rw [h, schroederSink_coe]; ext <;> simp [ha, hc]
          · rw [h]; simp [hc]
        exact Finset.sum_eq_zero fun _ _ ↦ by
          rw [totalPathWeight_schroederSink_of_lt y₀ y₁ y₂ y₃ w j hwlt, mul_zero]
      · have : IsEmpty (SchroederEdge k u w) := not_nonempty_iff.mp he
        simp
  | dx + 2, u, hju, hdx => by
    have hu_prop := u.property; have hj_lt := j.isLt
    have hne : u ≠ schroederSink k j := fun h ↦ by
      have h1 := congrArg (fun v ↦ v.val.1) h; have h2 := congrArg (fun v ↦ v.val.2) h
      simp only [schroederSink_coe] at h1 h2; omega
    rw [totalPathWeight_eq_sum_outEdges y₀ y₁ y₂ y₃ hne, schroederDP_add_two]
    let wUp : SchroederVertex k := ⟨(u.val.1, u.val.2 - 1), by omega⟩
    let wFlat : SchroederVertex k := ⟨(u.val.1 - 1, u.val.2 - 1), by omega⟩
    have eUp : SchroederEdge k u wUp := ⟨Or.inl rfl⟩
    have eFlat : SchroederEdge k u wFlat := ⟨Or.inr (Or.inr rfl)⟩
    have hUp_val : ∑ e : SchroederEdge k u wUp,
        schroederEdgeWeight y₀ y₁ y₂ y₃ u wUp e *
          TauCeti.totalPathWeight (schroederGraph_isAcyclic k)
            (schroederEdgeWeight y₀ y₁ y₂ y₃) wUp (schroederSink k j) =
        schroederU y₀ y₁ y₂ y₃ (u.val.1 - u.val.2).toNat *
          schroederDP y₀ y₁ y₂ y₃ (dx + 1) ((u.val.1 - u.val.2).toNat + 1) := by
      rw [sum_edge_single eUp, schroederEdgeWeight_up _ _ _ _ eUp rfl]; congr 1
      by_cases hcj : -(j.val : ℤ) ≤ u.val.2 - 1
      · rw [totalPathWeight_sink_aux y₀ y₁ y₂ y₃ j (dx + 1) wUp hcj (by dsimp [wUp]; omega)]
        congr 1; dsimp [wUp]; omega
      · rw [totalPathWeight_schroederSink_of_lt y₀ y₁ y₂ y₃ wUp j (by dsimp [wUp]; omega),
          schroederDP_eq_zero_of_gt y₀ y₁ y₂ y₃ (by omega)]
    have hFlat_val : ∑ e : SchroederEdge k u wFlat,
        schroederEdgeWeight y₀ y₁ y₂ y₃ u wFlat e *
          TauCeti.totalPathWeight (schroederGraph_isAcyclic k)
            (schroederEdgeWeight y₀ y₁ y₂ y₃) wFlat (schroederSink k j) =
        schroederE y₀ y₁ y₂ y₃ (u.val.1 - u.val.2).toNat *
          schroederDP y₀ y₁ y₂ y₃ dx (u.val.1 - u.val.2).toNat := by
      rw [sum_edge_single eFlat, schroederEdgeWeight_flat _ _ _ _ eFlat rfl]; congr 1
      by_cases hcj : -(j.val : ℤ) ≤ u.val.2 - 1
      · rw [totalPathWeight_sink_aux y₀ y₁ y₂ y₃ j dx wFlat hcj (by dsimp [wFlat]; omega)]
        congr 1; dsimp [wFlat]; omega
      · rw [totalPathWeight_schroederSink_of_lt y₀ y₁ y₂ y₃ wFlat j (by dsimp [wFlat]; omega),
          schroederDP_eq_zero_of_gt y₀ y₁ y₂ y₃ (by omega)]
    have hne_uf : wUp ≠ wFlat := fun h ↦ by
      have := congrArg (fun v ↦ v.val.1) h; dsimp [wUp, wFlat] at this; omega
    by_cases hy : 1 ≤ (u.val.1 - u.val.2).toNat
    · let wDown : SchroederVertex k := ⟨(u.val.1 - 1, u.val.2), by omega⟩
      have eDown : SchroederEdge k u wDown := ⟨Or.inr (Or.inl rfl)⟩
      have hne_ud : wUp ≠ wDown := fun h ↦ by
        have := congrArg (fun v ↦ v.val.1) h; dsimp [wUp, wDown] at this; omega
      have hne_df : wDown ≠ wFlat := fun h ↦ by
        have := congrArg (fun v ↦ v.val.2) h; dsimp [wDown, wFlat] at this; omega
      rw [← Finset.sum_subset (Finset.subset_univ ({wUp, wDown, wFlat} : Finset _))]
      · rw [Finset.sum_insert (by simp [hne_ud, hne_uf]), Finset.sum_insert (by simp [hne_df]),
          Finset.sum_singleton, hUp_val, hFlat_val, sum_edge_single eDown,
          schroederEdgeWeight_down _ _ _ _ eDown rfl, one_mul,
          totalPathWeight_sink_aux y₀ y₁ y₂ y₃ j (dx + 1) wDown hju (by dsimp [wDown]; omega),
          ite_eq_left_iff.mpr fun h ↦ absurd hy h,
          show (wDown.val.1 - wDown.val.2).toNat =
              (u.val.1 - u.val.2).toNat - 1 by dsimp [wDown]; omega,
          add_assoc]
      · intro w _ hw; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        have : IsEmpty (SchroederEdge k u w) := ⟨fun e ↦ by
          rcases e.down with h | h | h
          · exact hw.1 (SchroederVertex.ext h)
          · exact hw.2.1 (SchroederVertex.ext h)
          · exact hw.2.2 (SchroederVertex.ext h)⟩
        simp
    · rw [← Finset.sum_subset (Finset.subset_univ ({wUp, wFlat} : Finset _))]
      · rw [Finset.sum_insert (by simp [hne_uf]), Finset.sum_singleton, hUp_val, hFlat_val,
          ite_eq_right_iff.mpr fun h ↦ absurd h hy, add_zero]
      · intro w _ hw; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        have : IsEmpty (SchroederEdge k u w) := ⟨fun e ↦ by
          rcases e.down with h | h | h
          · exact hw.1 (SchroederVertex.ext h)
          · have := w.property; rw [h] at this; omega
          · exact hw.2 (SchroederVertex.ext h)⟩
        simp

/-- For any vertex `u` with `-j ≤ u.1.2`, the total path weight in `SchroederVertex k` from `u`
to `schroederSink k j` equals `schroederDP` at horizontal span `(a + j) + (c + j)` and height
`a - c`. -/
theorem totalPathWeight_schroederSink_of_le (y₀ y₁ y₂ y₃ : F) {k : ℕ}
    (u : SchroederVertex k) (j : Fin k) (hju : -(j.val : ℤ) ≤ u.val.2) :
    TauCeti.totalPathWeight (schroederGraph_isAcyclic k) (schroederEdgeWeight y₀ y₁ y₂ y₃)
      u (schroederSink k j) =
      schroederDP y₀ y₁ y₂ y₃ ((u.val.1 + (j.val : ℤ)).toNat + (u.val.2 + (j.val : ℤ)).toNat)
        (u.val.1 - u.val.2).toNat :=
  totalPathWeight_sink_aux y₀ y₁ y₂ y₃ j _ u hju rfl

/-- Total path weight in `SchroederVertex k` from `schroederSource k i` to `schroederSink k j`
equals the shifted Large Schröder return number `schroederSeq y₀ y₁ y₂ y₃ (i + j + 1)`. -/
theorem totalPathWeight_schroederSource_schroederSink (y₀ y₁ y₂ y₃ : F) {k : ℕ}
    (i j : Fin k) :
    TauCeti.totalPathWeight (schroederGraph_isAcyclic k) (schroederEdgeWeight y₀ y₁ y₂ y₃)
      (schroederSource k i) (schroederSink k j) =
      schroederSeq y₀ y₁ y₂ y₃ (i.val + j.val + 1) := by
  rw [totalPathWeight_schroederSink_of_le y₀ y₁ y₂ y₃ (schroederSource k i) j
    (by simp; omega), schroederSeq_def]
  simp only [schroederSource_coe, sub_self, Int.toNat_zero]
  congr 1; omega

end PathWeightDP

section ColumnIntervals

/-- Maximum `c`-coordinate `d(a)` visited by a directed walk `p` in column `a`. -/
def schroederColMax {k : ℕ} {u : SchroederVertex k} :
    ∀ {v : SchroederVertex k}, TauCeti.ArrowWalk (SchroederEdge k) u v → ℤ → ℤ
  | _, @Quiver.Path.nil _ .(_) _ => fun _ ↦ u.val.2
  | _, @Quiver.Path.cons _ .(_) _ x y p _ => fun a ↦
      if y.val.1 = x.val.1 then schroederColMax p a
      else if a = y.val.1 then y.val.2 else schroederColMax p a

/-- Minimum `c`-coordinate `c(a)` visited by a directed walk `p` in column `a`. -/
def schroederColMin {k : ℕ} {u : SchroederVertex k} :
    ∀ {v : SchroederVertex k}, TauCeti.ArrowWalk (SchroederEdge k) u v → ℤ → ℤ
  | _, @Quiver.Path.nil _ .(_) _ => fun _ ↦ u.val.2
  | _, @Quiver.Path.cons _ .(_) _ _ y p _ => fun a ↦
      if a = y.val.1 then y.val.2 else schroederColMin p a

@[simp, grind =]
theorem schroederColMax_nil {k : ℕ} (u : SchroederVertex k) (a : ℤ) :
    schroederColMax (TauCeti.ArrowWalk.nil u) a = u.val.2 := by rfl

@[simp, grind =]
theorem schroederColMin_nil {k : ℕ} (u : SchroederVertex k) (a : ℤ) :
    schroederColMin (TauCeti.ArrowWalk.nil u) a = u.val.2 := by rfl

private lemma schroederColMax_cons {k : ℕ} {u x y : SchroederVertex k}
    (p : TauCeti.ArrowWalk (SchroederEdge k) u x) (e : SchroederEdge k x y) (a : ℤ) :
    schroederColMax (TauCeti.ArrowWalk.cons (Q := SchroederEdge k) p e) a =
      if y.val.1 = x.val.1 then schroederColMax p a
      else if a = y.val.1 then y.val.2 else schroederColMax p a := rfl

private lemma schroederColMin_cons {k : ℕ} {u x y : SchroederVertex k}
    (p : TauCeti.ArrowWalk (SchroederEdge k) u x) (e : SchroederEdge k x y) (a : ℤ) :
    schroederColMin (TauCeti.ArrowWalk.cons (Q := SchroederEdge k) p e) a =
      if a = y.val.1 then y.val.2 else schroederColMin p a := rfl

private lemma edge_cases {k : ℕ} {x y : SchroederVertex k} (e : SchroederEdge k x y) :
    (y.val.1 = x.val.1 ∧ y.val.2 = x.val.2 - 1) ∨
      (y.val.1 = x.val.1 - 1 ∧ x.val.2 - 1 ≤ y.val.2 ∧ y.val.2 ≤ x.val.2) := by
  rcases e.down with h | h | h <;> rw [h] <;> omega

/-- In the starting column `u.1.1`, `schroederColMax p u.1.1` equals the starting coordinate
`u.1.2`. -/
theorem schroederColMax_source {k : ℕ} {u v : SchroederVertex k}
    (p : TauCeti.ArrowWalk (SchroederEdge k) u v) :
    schroederColMax p u.val.1 = u.val.2 := by
  induction p with
  | nil => rfl
  | @cons x y p' e ih =>
    change schroederColMax (TauCeti.ArrowWalk.cons (Q := SchroederEdge k) p' e) u.val.1 = u.val.2
    rw [schroederColMax_cons]
    have hx := (walk_coord_mono p').1
    rcases edge_cases e with ⟨h1, _⟩ | ⟨h1, _⟩
    · simp [h1, ih]
    · simp [show y.val.1 ≠ x.val.1 by omega, show u.val.1 ≠ y.val.1 by omega, ih]

/-- In the terminal column `v.1.1`, `schroederColMin p v.1.1` equals the terminal coordinate
`v.1.2`. -/
theorem schroederColMin_target {k : ℕ} {u v : SchroederVertex k}
    (p : TauCeti.ArrowWalk (SchroederEdge k) u v) :
    schroederColMin p v.val.1 = v.val.2 := by
  induction p with
  | nil => rfl
  | @cons x y p' e _ =>
    change schroederColMin (TauCeti.ArrowWalk.cons (Q := SchroederEdge k) p' e) y.val.1 = y.val.2
    simp [schroederColMin_cons]

/-- Column-interval bounds: for every visited column `a ∈ [v.1.1, u.1.1]`,
`v.1.2 ≤ schroederColMin p a ≤ schroederColMax p a ≤ a`. -/
theorem schroederColInterval_bounds {k : ℕ} {u v : SchroederVertex k}
    (p : TauCeti.ArrowWalk (SchroederEdge k) u v) {a : ℤ}
    (hva : v.val.1 ≤ a) (hau : a ≤ u.val.1) :
    v.val.2 ≤ schroederColMin p a ∧
      schroederColMin p a ≤ schroederColMax p a ∧
      schroederColMax p a ≤ a := by
  induction p with
  | nil =>
    have hu := u.property
    simp only [schroederColMin_nil, schroederColMax_nil]; omega
  | @cons x y p' e ih =>
    have hy := y.property
    have hmin_x := schroederColMin_target p'
    change y.val.2 ≤ schroederColMin (TauCeti.ArrowWalk.cons (Q := SchroederEdge k) p' e) a ∧
      schroederColMin (TauCeti.ArrowWalk.cons (Q := SchroederEdge k) p' e) a ≤
        schroederColMax (TauCeti.ArrowWalk.cons (Q := SchroederEdge k) p' e) a ∧
      schroederColMax (TauCeti.ArrowWalk.cons (Q := SchroederEdge k) p' e) a ≤ a
    rw [schroederColMin_cons, schroederColMax_cons]
    rcases edge_cases e with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · simp only [h1, ↓reduceIte]
      by_cases hay : a = x.val.1
      · subst hay; have ihx := ih le_rfl; simp; omega
      · simp only [hay, ↓reduceIte]; have ihx := ih (by omega); omega
    · simp only [show y.val.1 ≠ x.val.1 by omega, ↓reduceIte]
      by_cases hay : a = y.val.1
      · subst hay; simp; omega
      · simp only [hay, ↓reduceIte]; have ihx := ih (by omega); omega

/-- Column-exit bounds: when exiting column `a` (`v.1.1 < a ≤ u.1.1`) to column `a - 1`, the
entry coordinate `schroederColMax p (a - 1)` equals either `schroederColMin p a` (down-step) or
`schroederColMin p a - 1` (flat step). -/
theorem schroederColStep_bounds {k : ℕ} {u v : SchroederVertex k}
    (p : TauCeti.ArrowWalk (SchroederEdge k) u v) {a : ℤ}
    (hva : v.val.1 < a) (hau : a ≤ u.val.1) :
    schroederColMin p a - 1 ≤ schroederColMax p (a - 1) ∧
      schroederColMax p (a - 1) ≤ schroederColMin p a := by
  induction p with
  | nil => omega
  | @cons x y p' e ih =>
    have hmin_x := schroederColMin_target p'
    change schroederColMin (TauCeti.ArrowWalk.cons (Q := SchroederEdge k) p' e) a - 1 ≤
        schroederColMax (TauCeti.ArrowWalk.cons (Q := SchroederEdge k) p' e) (a - 1) ∧
      schroederColMax (TauCeti.ArrowWalk.cons (Q := SchroederEdge k) p' e) (a - 1) ≤
        schroederColMin (TauCeti.ArrowWalk.cons (Q := SchroederEdge k) p' e) a
    rw [schroederColMin_cons, schroederColMax_cons]
    simp only [show a ≠ y.val.1 by omega, ↓reduceIte]
    rcases edge_cases e with ⟨h1, _⟩ | ⟨h1, h2, h3⟩
    · simp only [h1, ↓reduceIte]; exact ih (by omega)
    · simp only [show y.val.1 ≠ x.val.1 by omega, ↓reduceIte]
      by_cases ha1 : a - 1 = y.val.1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha1 h, show a = x.val.1 by omega, hmin_x]; omega
      · simp only [ha1, ↓reduceIte]; exact ih (by omega)

/-- Exact characterization of the visited vertices of any directed walk `p` in `SchroederVertex k`:
`p` visits precisely the contiguous vertical interval `[schroederColMin p a, schroederColMax p a]`
in each column `a ∈ [v.1.1, u.1.1]`. -/
theorem mem_vertices_iff_schroederColInterval {k : ℕ} {u v : SchroederVertex k}
    (p : TauCeti.ArrowWalk (SchroederEdge k) u v) (w : SchroederVertex k) :
    w ∈ p.vertices ↔
      v.val.1 ≤ w.val.1 ∧ w.val.1 ≤ u.val.1 ∧
        schroederColMin p w.val.1 ≤ w.val.2 ∧ w.val.2 ≤ schroederColMax p w.val.1 := by
  induction p with
  | nil =>
    simp only [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton, schroederColMin_nil,
      schroederColMax_nil, SchroederVertex.ext_iff, Prod.ext_iff]
    omega
  | @cons x y p' e ih =>
    have hxu := (walk_coord_mono p').1
    have hmin_x := schroederColMin_target p'
    change w ∈ (TauCeti.ArrowWalk.cons (Q := SchroederEdge k) p' e).vertices ↔
      y.val.1 ≤ w.val.1 ∧ w.val.1 ≤ u.val.1 ∧
        schroederColMin (TauCeti.ArrowWalk.cons (Q := SchroederEdge k) p' e) w.val.1 ≤ w.val.2 ∧
        w.val.2 ≤ schroederColMax (TauCeti.ArrowWalk.cons (Q := SchroederEdge k) p' e) w.val.1
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton, ih, SchroederVertex.ext_iff, Prod.ext_iff,
      schroederColMin_cons, schroederColMax_cons]
    rcases edge_cases e with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, h1]
      by_cases hwy : w.val.1 = x.val.1
      · have hbd := schroederColInterval_bounds p' (a := x.val.1) le_rfl hxu
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hwy h, hwy, hmin_x]; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwy]; omega
    · have hyx : y.val.1 ≠ x.val.1 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyx]
      by_cases hwy : w.val.1 = y.val.1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hwy h,
          ite_eq_left_iff.mpr fun h ↦ absurd hwy h, hwy]; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwy,
          ite_eq_right_iff.mpr fun h ↦ absurd h hwy]; omega

/-- Vertex-disjointness of two walks in `SchroederVertex k` is equivalent to disjointness of their
column intervals `[schroederColMin, schroederColMax]` on every shared column. -/
theorem areVertexDisjoint_iff_schroederColInterval {k : ℕ} {u₁ v₁ u₂ v₂ : SchroederVertex k}
    (p : TauCeti.ArrowWalk (SchroederEdge k) u₁ v₁)
    (q : TauCeti.ArrowWalk (SchroederEdge k) u₂ v₂) :
    TauCeti.AreVertexDisjoint p q ↔
      ∀ a : ℤ, max v₁.val.1 v₂.val.1 ≤ a → a ≤ min u₁.val.1 u₂.val.1 →
        schroederColMax p a < schroederColMin q a ∨
          schroederColMax q a < schroederColMin p a := by
  rw [TauCeti.areVertexDisjoint_iff]
  constructor
  · intro hdisj a hlo hhi
    by_contra hnot; push Not at hnot
    have hp_bd := schroederColInterval_bounds p (a := a) (le_of_max_le_left hlo)
      (le_trans hhi (min_le_left _ _))
    have hq_bd := schroederColInterval_bounds q (a := a) (le_of_max_le_right hlo)
      (le_trans hhi (min_le_right _ _))
    have hv₁ := v₁.property; have hu₁ := u₁.property
    let z : ℤ := max (schroederColMin p a) (schroederColMin q a)
    let w : SchroederVertex k := ⟨(a, z), by dsimp [z]; omega⟩
    have hwp : w ∈ p.vertices := by
      rw [mem_vertices_iff_schroederColInterval]; dsimp [w, z]; omega
    have hwq : w ∈ q.vertices := by
      rw [mem_vertices_iff_schroederColInterval]; dsimp [w, z]; omega
    exact hdisj w hwp hwq
  · intro hcol w hwp hwq
    rw [mem_vertices_iff_schroederColInterval] at hwp hwq
    have hor := hcol w.val.1 (max_le hwp.1 hwq.1) (le_min hwp.2.1 hwq.2.1)
    omega

/-- Downward column propagation of vertical ordering between vertex-disjoint walks: if `q` lies
strictly below `p` in column `a₀`, then `q` remains strictly below `p` in every shared column
`b ≤ a₀`. -/
theorem schroederColMax_lt_schroederColMin_of_disjoint {k : ℕ}
    {u₁ v₁ u₂ v₂ : SchroederVertex k}
    {p : TauCeti.ArrowWalk (SchroederEdge k) u₁ v₁}
    {q : TauCeti.ArrowWalk (SchroederEdge k) u₂ v₂}
    (hdisj : TauCeti.AreVertexDisjoint p q) {b a₀ : ℤ}
    (hlo : max v₁.val.1 v₂.val.1 ≤ b) (hba : b ≤ a₀) (hhi : a₀ ≤ min u₁.val.1 u₂.val.1)
    (hlt : schroederColMax q a₀ < schroederColMin p a₀) :
    schroederColMax q b < schroederColMin p b := by
  have hcol := (areVertexDisjoint_iff_schroederColInterval p q).mp hdisj
  have haux : ∀ n : ℕ, b + (n : ℤ) ≤ min u₁.val.1 u₂.val.1 →
      schroederColMax q (b + (n : ℤ)) < schroederColMin p (b + (n : ℤ)) →
      schroederColMax q b < schroederColMin p b := by
    intro n
    induction n with
    | zero => intro _ h0; simpa using h0
    | succ m ih =>
      intro hhi_m hlt_m
      refine ih (by omega) ?_
      have hp_step := schroederColStep_bounds p (a := b + ((m : ℤ) + 1))
        (by have := le_of_max_le_left hlo; omega)
        (by have := le_trans hhi_m (min_le_left _ _); omega)
      have hq_step := schroederColStep_bounds q (a := b + ((m : ℤ) + 1))
        (by have := le_of_max_le_right hlo; omega)
        (by have := le_trans hhi_m (min_le_right _ _); omega)
      have hq_bd := schroederColInterval_bounds q (a := b + ((m : ℤ) + 1))
        (by have := le_of_max_le_right hlo; omega)
        (by have := le_trans hhi_m (min_le_right _ _); omega)
      have hq_bd0 := schroederColInterval_bounds q (a := b + (m : ℤ))
        (by have := le_of_max_le_right hlo; omega)
        (by have := le_trans hhi_m (min_le_right _ _); omega)
      have hor := hcol (b + (m : ℤ)) (by omega) (by omega)
      rw [show b + ↑(m + 1) = b + ((m : ℤ) + 1) by push_cast; ring] at hlt_m
      rw [show b + ((m : ℤ) + 1) - 1 = b + (m : ℤ) by omega] at hp_step hq_step
      omega
  exact haux (a₀ - b).toNat (by omega) (by rwa [show b + ↑(a₀ - b).toNat = a₀ by omega])

end ColumnIntervals

section LGVEvaluation

private lemma exists_inversion_of_ne_one {k : ℕ} {σ : Equiv.Perm (Fin k)} (hσ : σ ≠ 1) :
    ∃ i j : Fin k, i < j ∧ σ j < σ i := by
  have hex : ∃ x : Fin k, σ x ≠ x := by
    by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
  let S : Finset (Fin k) := Finset.univ.filter fun x ↦ σ x ≠ x
  have hSne : S.Nonempty := by
    obtain ⟨x, hx⟩ := hex; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  let i : Fin k := S.min' hSne
  have hi_ne : σ i ≠ i := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have hfix : ∀ x : Fin k, x < i → σ x = x := fun x hlt ↦ by
    by_contra hne
    exact not_le_of_gt hlt (Finset.min'_le S x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩))
  let j : Fin k := σ.symm i
  have hσj : σ j = i := σ.apply_symm_apply i
  have hij : i < j := by
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact hlt
    · exact (hi_ne (heq ▸ hσj)).elim
    · exact (ne_of_gt hgt (hσj.symm.trans (hfix j hgt))).elim
  have hσi_gt : i < σ i := by
    rcases lt_trichotomy (σ i) i with hlt | heq | hgt
    · exact absurd (σ.injective (hfix (σ i) hlt)) (ne_of_lt hlt)
    · exact (hi_ne heq).elim
    · exact hgt
  exact ⟨i, j, hij, hσj ▸ hσi_gt⟩

/-- Planar non-crossing ordering: for any non-identity permutation `σ ≠ 1`, no path tuple in
`SchroederVertex k` from `schroederSource k` to `schroederSink k ∘ σ` is vertex-disjoint. -/
theorem not_isNonIntersecting_schroeder_of_ne_one {k : ℕ} {σ : Equiv.Perm (Fin k)} (hσ : σ ≠ 1)
    (P : TauCeti.PathTuple (SchroederEdge k) (schroederSource k) (schroederSink k) σ) :
    ¬ TauCeti.IsNonIntersecting P := by
  intro hP
  obtain ⟨i, j, hij, _⟩ := exists_inversion_of_ne_one hσ
  have hdisj : TauCeti.AreVertexDisjoint (P i) (P j) := hP hij.ne
  have hcol := (areVertexDisjoint_iff_schroederColInterval (P i) (P j)).mp hdisj
  have htop_i := schroederColMax_source (P i)
  simp only [schroederSource_coe] at htop_i
  have htop_j := schroederColInterval_bounds (P j) (a := (i.val : ℤ) + 1)
    (by simp; omega) (by simp; omega)
  have hor_top := hcol ((i.val : ℤ) + 1) (by simp; omega) (by simp; omega)
  have hlt_top : schroederColMax (P j) ((i.val : ℤ) + 1) <
      schroederColMin (P i) ((i.val : ℤ) + 1) := by omega
  have hlt_bot := schroederColMax_lt_schroederColMin_of_disjoint hdisj
    (b := -((σ j).val : ℤ)) (a₀ := (i.val : ℤ) + 1)
    (by simp; omega) (by omega) (by simp; omega) hlt_top
  have hbot_j := schroederColInterval_bounds (P j) (a := -((σ j).val : ℤ))
    (by simp) (by simp; omega)
  have hbot_i := schroederColInterval_bounds (P i) (a := -((σ j).val : ℤ))
    (by simp; omega) (by simp; omega)
  simp only [schroederSink_coe] at hbot_j
  omega

/-- **Lindström–Gessel–Viennot evaluation of `hankel1`**: the once-shifted `k × k` Large Schröder
Hankel determinant equals the sum of `pathTupleWeight` over all non-intersecting identity
`k`-tuples of Large Schröder walks from `schroederSource k` to `schroederSink k`. -/
theorem hankel1_eq_sum_nonIntersecting {F : Type*} [Field F] (y₀ y₁ y₂ y₃ : F) (k : ℕ) :
    hankel1 y₀ y₁ y₂ y₃ k =
      ∑ P ∈ TauCeti.nonIntersectingFinset (schroederGraph_isAcyclic k)
          (schroederSource k) (schroederSink k) 1,
        TauCeti.pathTupleWeight (schroederEdgeWeight y₀ y₁ y₂ y₃) P := by
  have hmat : (Matrix.of fun i j : Fin k ↦ schroederSeq y₀ y₁ y₂ y₃ (i.val + j.val + 1)) =
      Matrix.of fun i j : Fin k ↦
        TauCeti.totalPathWeight (schroederGraph_isAcyclic k) (schroederEdgeWeight y₀ y₁ y₂ y₃)
          (schroederSource k i) (schroederSink k j) := by
    ext i j; simp [totalPathWeight_schroederSource_schroederSink]
  rw [hankel1_def, hmat]
  exact TauCeti.det_totalPathWeight_eq_sum_nonIntersecting_id (schroederGraph_isAcyclic k)
    (schroederEdgeWeight y₀ y₁ y₂ y₃) (schroederSource k) (schroederSink k)
    fun _ hσ P ↦ not_isNonIntersecting_schroeder_of_ne_one hσ P

end LGVEvaluation

end Combinatorics
