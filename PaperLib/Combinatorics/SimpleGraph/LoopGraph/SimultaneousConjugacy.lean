module

public import PaperLib.Combinatorics.SimpleGraph.LoopGraph.PrimitiveRoot

import PaperLib.Combinatorics.SimpleGraph.LoopGraph.Conjugacy

/-!
# Decidable Reduction, Shortest Walks, and Simultaneous Conjugacy Search in $\pi(H)$

Develops decidable backtrack reduction, minimum-length walks, and the polynomial-candidate
Simultaneous Conjugacy Search (SCS) decision procedure in $\pi(H)$:

1. **Decidable reduction and shortest walks (`PaperLib.LoopGraph.Walk.reduceB`,
   `PaperLib.LoopGraph.shortestWalk?`, `PaperLib.LoopGraph.length_shortestWalk?_lt_card`)**:
   decidable backtrack reduction coinciding with `Walk.reduce`, decidable equality on `Walk` and
   `ReducedWalk`, minimum-length walks with exact reachability completeness and simple-walk card
   bound `< Fintype.card V`.
2. **Simultaneous conjugacy search (`PaperLib.LoopGraph.IsSimulConjSolution`,
   `PaperLib.LoopGraph.scsCandidates`, `PaperLib.LoopGraph.solveSimulConj?`,
   `PaperLib.LoopGraph.exists_simulConjSolution_iff`,
   `PaperLib.LoopGraph.length_scsCandidates_le`)**: finite candidate enumeration solving systems
   `u_i · Q = Q · v_i` in $\pi(H)(a, b)$ across trivial, loop-torsion, commuting, and non-commuting
   regimes, with quadratic candidate count bound and polynomial walk-length bound.

## Main definitions

- `PaperLib.LoopGraph.Walk.reduceB`, `PaperLib.LoopGraph.instDecidableEqWalk`,
  `PaperLib.LoopGraph.instDecidableEqReducedWalk`, `PaperLib.LoopGraph.shortestWalk?`:
  decidable backtrack reduction, decidable walk equality, and shortest connecting walks.
- `PaperLib.LoopGraph.IsSimulConjSolution`, `PaperLib.LoopGraph.scsCandidates`,
  `PaperLib.LoopGraph.solveSimulConj?`: simultaneous conjugacy solution predicate, finite
  candidate generator, and decision procedure.

## Main results

- `PaperLib.LoopGraph.Walk.reduceB_eq_reduce`, `PaperLib.LoopGraph.isSome_shortestWalk?_iff`,
  `PaperLib.LoopGraph.length_shortestWalk?_le`, `PaperLib.LoopGraph.length_shortestWalk?_lt_card`:
  soundness of decidable reduction and cardinality bound on shortest connecting walks.
- `PaperLib.LoopGraph.isSimulConjSolution_of_solveSimulConj?_eq_some`,
  `PaperLib.LoopGraph.exists_simulConjSolution_iff`, `PaperLib.LoopGraph.length_scsCandidates_le`,
  `PaperLib.LoopGraph.length_le_of_mem_scsCandidates`: soundness, completeness, quadratic
  candidate count bound, and polynomial walk-length bound for SCS.

## References

- A. Brodnik, A. Malnič, and R. Požar, *A subquadratic algorithm for the simultaneous conjugacy
  problem*, Journal of Graph Theory (2022), doi:10.1002/jgt.22798.
- J. R. Stallings, *Topology of finite graphs*, Inventiones mathematicae **71** (1983), 551–565,
  doi:10.1007/bf02095993.
- I. Kapovich and A. Myasnikov, *Stallings Foldings and Subgroups of Free Groups*, Journal of
  Algebra **248** (2002), 608–668, doi:10.1006/jabr.2001.9033.
- R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Springer, 2001,
  doi:10.1007/978-3-642-61896-3.
- J. Stillwell, *Classical Topology and Combinatorial Group Theory*, Springer, 1993,
  doi:10.1007/978-1-4612-4372-4.
* Marcin Wrochna, *Homomorphism Reconfiguration via Homotopy*, arXiv:1408.2812 (2017) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace LoopGraph

section ShortestWalk

variable {V : Type*} {H : LoopGraph V}

private def reduceConsB [DecidableEq V] {u v w : V} (h : H.Adj u v) : H.Walk v w → H.Walk u w
  | .nil => .cons h .nil
  | .cons (v := u') h' r => if hu : u = u' then hu ▸ r else .cons h (.cons h' r)

private lemma reduceConsB_cons_eq [DecidableEq V] {u v w : V} (h : H.Adj u v) (h' : H.Adj v u)
    (r : H.Walk u w) : reduceConsB h (.cons h' r) = r := by
  simp [reduceConsB]

private lemma reduceConsB_cons_ne [DecidableEq V] {u v u' w : V} (h : H.Adj u v) (h' : H.Adj v u')
    (r : H.Walk u' w) (hne : u ≠ u') :
    reduceConsB h (.cons h' r) = .cons h (.cons h' r) := by
  simp [reduceConsB, hne]

private lemma reduceConsB_homotopic [DecidableEq V] {u v w : V} (h : H.Adj u v) :
    ∀ (r : H.Walk v w), (reduceConsB h r).Homotopic (.cons h r)
  | .nil => .refl _
  | .cons (v := u') _ r' => by
    by_cases hu : u = u'
    · subst hu; rw [reduceConsB_cons_eq]; exact (Walk.Homotopic.cancel_backtrack .nil h r').symm
    · rw [reduceConsB_cons_ne _ _ _ hu]; exact .refl _

private lemma isReduced_reduceConsB [DecidableEq V] {u v w : V} (h : H.Adj u v) :
    ∀ {r : H.Walk v w}, r.IsReduced → (reduceConsB h r).IsReduced
  | .nil, _ => Walk.isReduced_cons_nil h
  | .cons (v := u') h' r', hr => by
    by_cases hu : u = u'
    · subst hu; rw [reduceConsB_cons_eq]; exact hr.of_append_right (p := .cons h' .nil)
    · rw [reduceConsB_cons_ne _ _ _ hu]; exact (Walk.isReduced_cons_cons_iff h h' r').mpr ⟨hu, hr⟩

/-- Decidable canonical backtrack reduction of a walk in `H` (`Walk.reduceB = Walk.reduce`). -/
def Walk.reduceB [DecidableEq V] {u v : V} : H.Walk u v → H.Walk u v
  | .nil => .nil
  | .cons h p => reduceConsB h p.reduceB

theorem Walk.reduceB_homotopic [DecidableEq V] {u v : V} :
    ∀ p : H.Walk u v, p.reduceB.Homotopic p
  | .nil => .refl .nil
  | .cons h p =>
    (reduceConsB_homotopic h p.reduceB).trans (p.reduceB_homotopic.append_left (.cons h .nil))

theorem Walk.isReduced_reduceB [DecidableEq V] {u v : V} :
    ∀ p : H.Walk u v, p.reduceB.IsReduced
  | .nil => Walk.isReduced_nil _
  | .cons h p => isReduced_reduceConsB h p.isReduced_reduceB

@[simp]
theorem Walk.reduceB_eq_reduce [DecidableEq V] {u v : V} (p : H.Walk u v) :
    p.reduceB = p.reduce :=
  Walk.eq_reduce_of_isReduced_of_homotopic p.isReduced_reduceB p.reduceB_homotopic

theorem Walk.reduceB_nil [DecidableEq V] (u : V) :
    (Walk.nil : H.Walk u u).reduceB = .nil := by rfl

theorem Walk.reduceB_cons_nil [DecidableEq V] {u v : V} (h : H.Adj u v) :
    (Walk.cons h .nil).reduceB = .cons h .nil := by rfl

/-- Decidable equality on `LoopGraph.Walk` induced by `[DecidableEq V]`. -/
instance instDecidableEqWalk [DecidableEq V] {u v : V} : DecidableEq (H.Walk u v) :=
  fun p q ↦ decidable_of_iff (p.darts = q.darts) Walk.darts_injective.eq_iff

/-- Decidable equality on `LoopGraph.ReducedWalk` induced by `[DecidableEq V]`. -/
instance instDecidableEqReducedWalk [DecidableEq V] {u v : V} :
    DecidableEq (ReducedWalk H u v) :=
  Subtype.instDecidableEq

private noncomputable def walkFromMem (z : V) :
    ∀ {u v : V} (p : H.Walk u v), z ∈ p.support → H.Walk z v
  | u, _, .nil, hz =>
    have hzu : z = u := by simpa using hz
    hzu ▸ .nil
  | u, _, .cons h p, hz =>
    let _ := Classical.propDecidable
    if hzp : z ∈ p.support then walkFromMem z p hzp
    else
      have hzu : z = u := by
        rcases List.mem_cons.mp (by rwa [Walk.support_cons] at hz) with rfl | hp
        · rfl
        · exact (hzp hp).elim
      hzu ▸ .cons h p

private lemma walkFromMem_spec (z : V) :
    ∀ {u v : V} (p : H.Walk u v) (hz : z ∈ p.support),
      (walkFromMem z p hz).length ≤ p.length ∧
        (p.support.Nodup → (walkFromMem z p hz).support.Nodup)
  | u, _, .nil, hz => by
    have hzu : z = u := by simpa using hz
    subst hzu; exact ⟨le_rfl, fun h ↦ h⟩
  | u, _, .cons h p, hz => by
    dsimp only [walkFromMem]
    split_ifs with hzp
    · obtain ⟨hlen, hnod⟩ := walkFromMem_spec z p hzp
      exact ⟨Nat.le_succ_of_le hlen, fun hn ↦ hnod ((List.nodup_cons.mp (by simpa using hn)).2)⟩
    · have hzu : z = u := by
        rcases List.mem_cons.mp (by rwa [Walk.support_cons] at hz) with rfl | hp
        · rfl
        · exact (hzp hp).elim
      subst hzu; exact ⟨le_rfl, fun hn ↦ hn⟩

private lemma walk_exists_nodup_of_walk :
    ∀ {u v : V} (p : H.Walk u v), ∃ q : H.Walk u v, q.length ≤ p.length ∧ q.support.Nodup
  | u, _, .nil => ⟨.nil, le_rfl, by simp⟩
  | u, _, .cons h p => by
    obtain ⟨q, hq_len, hq_nod⟩ := walk_exists_nodup_of_walk p
    classical
    by_cases huq : u ∈ q.support
    · obtain ⟨rlen, rnod⟩ := walkFromMem_spec u q huq
      exact ⟨walkFromMem u q huq, rlen.trans (Nat.le_succ_of_le hq_len), rnod hq_nod⟩
    · exact ⟨.cons h q, Nat.succ_le_succ hq_len, List.nodup_cons.mpr ⟨huq, hq_nod⟩⟩

private lemma length_support_walk {u v : V} (p : H.Walk u v) : p.support.length = p.length + 1 := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [Walk.support_cons, ih]

private lemma exists_walk_length_lt_card [Fintype V] {u v : V} (p : H.Walk u v) :
    ∃ q : H.Walk u v, q.length ≤ p.length ∧ q.length < Fintype.card V := by
  obtain ⟨q, hq_len, hq_nod⟩ := walk_exists_nodup_of_walk p
  have hsup_len := length_support_walk q
  have hle : q.support.length ≤ Fintype.card V := hq_nod.length_le_card
  exact ⟨q, hq_len, by omega⟩

/-- Canonical minimum-length walk from `u` to `v` in `H`, or `none` when `u` and `v` are not
reachable. -/
@[expose] noncomputable def shortestWalk? (H : LoopGraph V) (u v : V) : Option (H.Walk u v) :=
  let _ := Classical.propDecidable
  if hr : H.Reachable u v then
    some (Classical.choose (Nat.find_spec
      (show ∃ k : ℕ, ∃ p : H.Walk u v, p.length = k from hr.elim fun p ↦ ⟨p.length, p, rfl⟩)))
  else none

theorem shortestWalk?_def (H : LoopGraph V) (u v : V) :
    shortestWalk? H u v =
      let _ := Classical.propDecidable
      if hr : H.Reachable u v then
        some (Classical.choose (Nat.find_spec
          (show ∃ k : ℕ, ∃ p : H.Walk u v, p.length = k from
            hr.elim fun p ↦ ⟨p.length, p, rfl⟩)))
      else none := by rfl

@[simp, grind =]
theorem isSome_shortestWalk?_iff {u v : V} :
    (shortestWalk? H u v).isSome ↔ H.Reachable u v := by
  classical
  rw [shortestWalk?_def]; split_ifs with hr <;> simp [hr]

theorem length_shortestWalk?_le {u v : V} {p : H.Walk u v}
    (hp : shortestWalk? H u v = some p) (q : H.Walk u v) : p.length ≤ q.length := by
  classical
  rw [shortestWalk?_def] at hp
  split_ifs at hp with hr
  · have hspec : p.length = Nat.find (show ∃ k : ℕ, ∃ w : H.Walk u v, w.length = k from
        hr.elim fun w ↦ ⟨w.length, w, rfl⟩) := by
      rw [← Option.some_inj.mp hp]
      exact Classical.choose_spec (Nat.find_spec
        (show ∃ k : ℕ, ∃ w : H.Walk u v, w.length = k from hr.elim fun w ↦ ⟨w.length, w, rfl⟩))
    rw [hspec]
    exact Nat.find_min' _ ⟨q, rfl⟩

theorem length_shortestWalk?_lt_card [Fintype V] {u v : V} {p : H.Walk u v}
    (hp : shortestWalk? H u v = some p) : p.length < Fintype.card V := by
  obtain ⟨q, _, hq⟩ := exists_walk_length_lt_card p
  exact lt_of_le_of_lt (length_shortestWalk?_le hp q) hq

end ShortestWalk

section SimultaneousConjugacy

variable {V : Type*} {H : LoopGraph V}

/-- Simultaneous conjugacy predicate: `Q ∈ π(H)(a, b)` satisfies `u_i · Q = Q · v_i` for every
equation `(u_i, v_i)` in `eqs`. -/
@[expose] def IsSimulConjSolution {a b : V} (eqs : List (Pi1 H a × Pi1 H b))
    (Q : ReducedWalk H a b) : Prop :=
  ∀ eq ∈ eqs, eq.1.mul Q = Q.mul eq.2

theorem isSimulConjSolution_def {a b : V} (eqs : List (Pi1 H a × Pi1 H b))
    (Q : ReducedWalk H a b) :
    IsSimulConjSolution eqs Q = (∀ eq ∈ eqs, eq.1.mul Q = Q.mul eq.2) := by rfl

theorem isSimulConjSolution_iff {a b : V} {eqs : List (Pi1 H a × Pi1 H b)}
    {Q : ReducedWalk H a b} :
    IsSimulConjSolution eqs Q ↔ ∀ eq ∈ eqs, eq.1.mul Q = Q.mul eq.2 := Iff.rfl

private noncomputable def firstNeOne? {a b : V} (eqs : List (Pi1 H a × Pi1 H b)) :
    Option (Pi1 H a × Pi1 H b) :=
  let _ := Classical.propDecidable
  eqs.find? (fun eq ↦ decide (eq.1 ≠ 1))

private lemma firstNeOne?_eq_none_iff {a b : V} (eqs : List (Pi1 H a × Pi1 H b)) :
    firstNeOne? eqs = none ↔ ∀ eq ∈ eqs, eq.1 = 1 := by
  dsimp only [firstNeOne?]
  rw [List.find?_eq_none]
  refine ⟨fun h eq heq ↦ by_contra fun hne ↦ by simpa [hne] using h eq heq,
    fun h eq heq ↦ by simp [h eq heq]⟩

private lemma firstNeOne?_eq_some {a b : V} {eqs : List (Pi1 H a × Pi1 H b)}
    {uv : Pi1 H a × Pi1 H b} (h : firstNeOne? eqs = some uv) : uv ∈ eqs ∧ uv.1 ≠ 1 := by
  dsimp only [firstNeOne?] at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

private noncomputable def firstNonComm? {a b : V} (u₀ : Pi1 H a)
    (eqs : List (Pi1 H a × Pi1 H b)) : Option (Pi1 H a × Pi1 H b) :=
  let _ := Classical.propDecidable
  eqs.find? (fun eq ↦ decide (eq.1 * u₀ ≠ u₀ * eq.1))

private lemma firstNonComm?_eq_none_iff {a b : V} (u₀ : Pi1 H a)
    (eqs : List (Pi1 H a × Pi1 H b)) :
    firstNonComm? u₀ eqs = none ↔ ∀ eq ∈ eqs, eq.1 * u₀ = u₀ * eq.1 := by
  dsimp only [firstNonComm?]
  rw [List.find?_eq_none]
  refine ⟨fun h eq heq ↦ by_contra fun hne ↦ by simpa [hne] using h eq heq,
    fun h eq heq ↦ by simp [h eq heq]⟩

private lemma firstNonComm?_eq_some {a b : V} {u₀ : Pi1 H a} {eqs : List (Pi1 H a × Pi1 H b)}
    {uv : Pi1 H a × Pi1 H b} (h : firstNonComm? u₀ eqs = some uv) :
    uv ∈ eqs ∧ uv.1 * u₀ ≠ u₀ * uv.1 := by
  dsimp only [firstNonComm?] at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

private noncomputable def scsCandidatesCore {a b : V} (eqs : List (Pi1 H a × Pi1 H b))
    (u₀ : Pi1 H a) (v₀ : Pi1 H b) : List (ReducedWalk H a b) :=
  let _ := Classical.propDecidable
  if u₀ = 1 then []
  else if v₀ = 1 then []
  else
    let su := ReducedWalk.mk (Walk.reducedCoreStem_isReduced u₀.isReduced)
    let cu : Pi1 H (u₀.walk.reducedCoreVertex u₀.isReduced) :=
      ReducedWalk.mk (Walk.reducedCore_isReducedCore u₀.isReduced).1
    let sv := ReducedWalk.mk (Walk.reducedCoreStem_isReduced v₀.isReduced)
    let yv := v₀.walk.reducedCoreVertex v₀.isReduced
    if cu.walk.length = 1 then
      if hy : u₀.walk.reducedCoreVertex u₀.isReduced = yv then
        let svInv : ReducedWalk H (u₀.walk.reducedCoreVertex u₀.isReduced) b := hy.symm ▸ sv.inv
        [su.mul svInv, su.mul (cu.mul svInv)]
      else []
    else
      let prefs : List (ReducedWalk H (u₀.walk.reducedCoreVertex u₀.isReduced) yv) :=
        (List.range cu.walk.length).filterMap fun k ↦
          if hk : (cu.walk.splitAt k).1 = yv then
            some (hk ▸ ReducedWalk.mk (cu.isReduced.splitAt_fst k))
          else none
      match firstNonComm? u₀ eqs with
      | none => prefs.map fun p ↦ su.mul (p.mul sv.inv)
      | some (u₁, v₁) =>
        let A := su.inv.mul (u₁.mul su)
        let B := sv.inv.mul (v₁.mul sv)
        let M := A.walk.length + B.walk.length + cu.walk.length + 1
        (List.range (2 * M + 1)).flatMap fun (i : ℕ) ↦
          prefs.map fun p ↦ su.mul (((cu ^ ((i : ℤ) - M)).mul p).mul sv.inv)

/-- Finite candidate list for Simultaneous Conjugacy Search in `π(H)`. -/
noncomputable def scsCandidates {a b : V} (eqs : List (Pi1 H a × Pi1 H b)) :
    List (ReducedWalk H a b) :=
  let _ := Classical.propDecidable
  match firstNeOne? eqs with
  | none =>
    if ∀ eq ∈ eqs, eq.2 = 1 then
      match shortestWalk? H a b with
      | some p => [ReducedWalk.ofWalk p]
      | none => []
    else []
  | some (u₀, v₀) => scsCandidatesCore eqs u₀ v₀

/-- Decision and witness search for Simultaneous Conjugacy Search in `π(H)`. -/
noncomputable def solveSimulConj? {a b : V} (eqs : List (Pi1 H a × Pi1 H b)) :
    Option (ReducedWalk H a b) :=
  let _ := Classical.propDecidable
  (scsCandidates eqs).find? (fun Q ↦ decide (IsSimulConjSolution eqs Q))

theorem mem_scsCandidates_of_solveSimulConj?_eq_some {a b : V}
    {eqs : List (Pi1 H a × Pi1 H b)} {Q : ReducedWalk H a b}
    (h : solveSimulConj? eqs = some Q) : Q ∈ scsCandidates eqs := by
  dsimp only [solveSimulConj?] at h
  exact List.mem_of_find?_eq_some h

/-- Any walk returned by `solveSimulConj?` satisfies every equation in `eqs`. -/
theorem isSimulConjSolution_of_solveSimulConj?_eq_some {a b : V}
    {eqs : List (Pi1 H a × Pi1 H b)} {Q : ReducedWalk H a b}
    (h : solveSimulConj? eqs = some Q) : IsSimulConjSolution eqs Q := by
  dsimp only [solveSimulConj?] at h
  simpa using List.find?_some h

private lemma walk_of_pi1_conj_core {x : V} (u : Pi1 H x) :
    u = (ReducedWalk.mk (Walk.reducedCoreStem_isReduced u.isReduced)).mul
      ((ReducedWalk.mk (Walk.reducedCore_isReducedCore u.isReduced).1).mul
        (ReducedWalk.mk (Walk.reducedCoreStem_isReduced u.isReduced)).inv) := by
  apply ReducedWalk.ext
  rw [ReducedWalk.walk_mul, ReducedWalk.walk_mul]
  rw [Walk.reduce_append_right]
  rw [ReducedWalk.walk_mk, ReducedWalk.walk_mk, ReducedWalk.walk_inv, ReducedWalk.walk_mk,
    ← Walk.eq_reducedCore_decomp u.isReduced, Walk.reduce_eq_self_of_isReduced u.isReduced]

private lemma pi1_sq_eq_one_of_length_eq_one {x : V} {c : Pi1 H x} (hc : c.walk.length = 1) :
    c * c = 1 := by
  have hc_eq : ∃ h₁ : H.Adj x x, c = ReducedWalk.singleLoop h₁ := by
    obtain ⟨w, _⟩ := c
    change w.length = 1 at hc
    cases w with
    | nil => simp at hc
    | cons h₁ r =>
      cases r with
      | nil => exact ⟨h₁, ReducedWalk.ext (ReducedWalk.walk_singleLoop h₁).symm⟩
      | cons _ _ => simp at hc
  obtain ⟨h₁, rfl⟩ := hc_eq
  exact ReducedWalk.singleLoop_mul_self h₁

private lemma eqRec_mk_walk_length {u w z : V} {r : H.Walk u w} (hr : r.IsReduced)
    (heq : w = z) : (heq ▸ ReducedWalk.mk hr).walk.length = r.length := by
  cases heq; rfl

private lemma splitAt_filterMap_mem {u y : V} (c : Pi1 H u) {r : H.Walk u u} (hr : r.IsReduced)
    (hcr : r = c.walk) {k : ℕ} (hk_lt : k < c.walk.length)
    (hk : (c.walk.splitAt k).1 = y) :
    (hk ▸ ReducedWalk.mk (c.isReduced.splitAt_fst k)) ∈
      let _ := Classical.propDecidable
      (List.range r.length).filterMap fun j ↦
        if hj : (r.splitAt j).1 = y then some (hj ▸ ReducedWalk.mk (hr.splitAt_fst j))
        else none := by
  subst hcr
  exact List.mem_filterMap.mpr ⟨k, List.mem_range.mpr hk_lt, by simp [hk]⟩

private lemma length_flatMap_le_mul {α β : Type*} (xs : List α) (f : α → List β) (c : ℕ)
    (hfc : ∀ x ∈ xs, (f x).length ≤ c) : (xs.flatMap f).length ≤ xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_one_mul]
    have h1 := hfc x List.mem_cons_self
    have h2 := ih fun y hy ↦ hfc y (List.mem_cons_of_mem _ hy)
    omega

private lemma loop_core_of_conj_eq_one_or_sq {yu yv : V} {cu : Pi1 H yu} {cv : Pi1 H yv}
    (hcu : cu.walk.length = 1) (hcv_core : cv.walk.IsReducedCore) (hcv1 : cv ≠ 1)
    {Q' : ReducedWalk H yu yv} (hconj : cu.mul Q' = Q'.mul cv) : cv.walk.length = 1 := by
  have hcv2 : cv * cv = 1 := by
    have hcu2 : cu * cu = 1 := pi1_sq_eq_one_of_length_eq_one hcu
    have hcv_eq : cv = Q'.inv.mul (cu.mul Q') := by
      rw [hconj, ← ReducedWalk.mul_assoc, ReducedWalk.inv_mul, ReducedWalk.id_mul]
    rw [hcv_eq, Pi1.mul_eq]
    calc (Q'.inv.mul (cu.mul Q')).mul (Q'.inv.mul (cu.mul Q'))
      _ = Q'.inv.mul ((cu.mul ((Q'.mul Q'.inv).mul cu)).mul Q') := by
          simp only [ReducedWalk.mul_assoc]
      _ = Q'.inv.mul ((cu.mul cu).mul Q') := by rw [ReducedWalk.mul_inv, ReducedWalk.id_mul]
      _ = 1 := by
          rw [← Pi1.mul_eq cu cu, hcu2, Pi1.one_eq, ReducedWalk.id_mul, ReducedWalk.inv_mul,
            Pi1.one_eq]
  rcases Nat.lt_trichotomy cv.walk.length 1 with hlt | heq | hgt
  · exact (hcv1 (ReducedWalk.ext (Walk.length_eq_zero_iff.mp (by omega)))).elim
  · exact heq
  · have hcr : cv.walk.IsCyclicallyReduced := hcv_core.isCyclicallyReduced_of_two_le hgt
    have hlen := congrArg (fun x : Pi1 H yv ↦ x.walk.length) hcv2
    have hsq : (cv * cv).walk.length = 2 * cv.walk.length := by
      rw [Pi1.mul_eq, ReducedWalk.walk_mul, Walk.reduce_eq_self_of_isReduced hcr.2,
        Walk.length_append, Nat.two_mul]
    rw [hsq, Pi1.walk_one, Walk.length_nil] at hlen; omega

private lemma solveSimulConj?_mem_of_candidate {a b : V} {eqs : List (Pi1 H a × Pi1 H b)}
    {Q : ReducedWalk H a b} (hmem : Q ∈ scsCandidates eqs) (hsol : IsSimulConjSolution eqs Q) :
    (solveSimulConj? eqs).isSome := by
  dsimp only [solveSimulConj?]
  rw [Option.isSome_iff_ne_none, ne_eq, List.find?_eq_none]
  intro hall
  have hne : ¬IsSimulConjSolution eqs Q := by simpa using hall Q hmem
  exact hne hsol

/-- Completeness and soundness of `solveSimulConj?`: an SCS solution exists in `π(H)(a, b)` iff
`solveSimulConj? eqs` returns `some Q`. -/
theorem exists_simulConjSolution_iff {a b : V} (eqs : List (Pi1 H a × Pi1 H b)) :
    (∃ Q : ReducedWalk H a b, IsSimulConjSolution eqs Q) ↔ (solveSimulConj? eqs).isSome := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨Q, hQ⟩
    cases hfind : firstNeOne? eqs with
    | none =>
      have hall1 : ∀ eq ∈ eqs, eq.1 = 1 := (firstNeOne?_eq_none_iff eqs).mp hfind
      have hall2 : ∀ eq ∈ eqs, eq.2 = 1 := fun eq heq ↦ by
        have hsol := hQ eq heq
        rw [hall1 eq heq, Pi1.one_eq, ReducedWalk.id_mul] at hsol
        simpa [Pi1.one_eq] using ReducedWalk.mul_left_cancel Q (by simpa using hsol.symm)
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (isSome_shortestWalk?_iff.mpr ⟨Q.walk⟩)
      refine solveSimulConj?_mem_of_candidate (Q := ReducedWalk.ofWalk p) ?_ fun eq heq ↦ ?_
      · dsimp only [scsCandidates]
        rw [hfind]
        split_ifs
        rw [hp]; simp
      · simp [hall1 eq heq, hall2 eq heq, Pi1.one_eq]
    | some uv₀ =>
      obtain ⟨u₀, v₀⟩ := uv₀
      obtain ⟨hu₀_mem, hu₀_ne⟩ := firstNeOne?_eq_some hfind
      dsimp only at hu₀_ne
      have hv₀_ne : v₀ ≠ 1 := fun hv1 ↦ hu₀_ne <| by
        have hsol := hQ (u₀, v₀) hu₀_mem
        dsimp only at hsol
        rw [hv1, Pi1.one_eq, ReducedWalk.mul_id] at hsol
        have hsol' : u₀.mul Q = (ReducedWalk.id H a).mul Q := hsol.trans (ReducedWalk.id_mul Q).symm
        simpa [Pi1.one_eq] using ReducedWalk.mul_right_cancel Q hsol'
      let su := ReducedWalk.mk (Walk.reducedCoreStem_isReduced u₀.isReduced)
      let cu : Pi1 H (u₀.walk.reducedCoreVertex u₀.isReduced) :=
        ReducedWalk.mk (Walk.reducedCore_isReducedCore u₀.isReduced).1
      let sv := ReducedWalk.mk (Walk.reducedCoreStem_isReduced v₀.isReduced)
      let cv : Pi1 H (v₀.walk.reducedCoreVertex v₀.isReduced) :=
        ReducedWalk.mk (Walk.reducedCore_isReducedCore v₀.isReduced).1
      let Q' := su.inv.mul (Q.mul sv)
      have hQ_eq : Q = su.mul (Q'.mul sv.inv) := by
        calc Q
          _ = (su.mul su.inv).mul (Q.mul (sv.mul sv.inv)) := by
              rw [ReducedWalk.mul_inv, ReducedWalk.id_mul, ReducedWalk.mul_inv, ReducedWalk.mul_id]
          _ = su.mul ((su.inv.mul (Q.mul sv)).mul sv.inv) := by
              simp only [ReducedWalk.mul_assoc]
          _ = su.mul (Q'.mul sv.inv) := rfl
      have hu₀_de : u₀ = su.mul (cu.mul su.inv) := walk_of_pi1_conj_core u₀
      have hv₀_de : v₀ = sv.mul (cv.mul sv.inv) := walk_of_pi1_conj_core v₀
      have hconj : cu.mul Q' = Q'.mul cv := by
        have hsol := hQ (u₀, v₀) hu₀_mem
        dsimp only at hsol
        rw [hu₀_de, hv₀_de] at hsol
        have h1 := congrArg (fun z ↦ su.inv.mul (z.mul sv)) hsol
        calc cu.mul Q'
          _ = (su.inv.mul su).mul (cu.mul Q') := by rw [ReducedWalk.inv_mul, ReducedWalk.id_mul]
          _ = su.inv.mul (((su.mul (cu.mul su.inv)).mul Q).mul sv) := by
              simp only [Q', ReducedWalk.mul_assoc]
          _ = su.inv.mul ((Q.mul (sv.mul (cv.mul sv.inv))).mul sv) := h1
          _ = (su.inv.mul (Q.mul sv)).mul (cv.mul (sv.inv.mul sv)) := by
              simp only [ReducedWalk.mul_assoc]
          _ = Q'.mul cv := by rw [ReducedWalk.inv_mul, ReducedWalk.mul_id]
      have hcu_ne : cu ≠ 1 := fun hc1 ↦ hu₀_ne <| by
        calc u₀ = su.mul (cu.mul su.inv) := hu₀_de
          _ = su.mul ((1 : Pi1 H _).mul su.inv) := by rw [hc1]
          _ = 1 := by rw [Pi1.one_eq, ReducedWalk.id_mul, ReducedWalk.mul_inv]; rfl
      have hcv_ne : cv ≠ 1 := fun hc1 ↦ hv₀_ne <| by
        calc v₀ = sv.mul (cv.mul sv.inv) := hv₀_de
          _ = sv.mul ((1 : Pi1 H _).mul sv.inv) := by rw [hc1]
          _ = 1 := by rw [Pi1.one_eq, ReducedWalk.id_mul, ReducedWalk.mul_inv]; rfl
      have hcv_core : cv.walk.IsReducedCore := by
        change (ReducedWalk.mk (Walk.reducedCore_isReducedCore v₀.isReduced).1).walk.IsReducedCore
        rw [ReducedWalk.walk_mk]
        exact Walk.reducedCore_isReducedCore v₀.isReduced
      by_cases hcu1 : cu.walk.length = 1
      · have hcv1 : cv.walk.length = 1 := loop_core_of_conj_eq_one_or_sq hcu1 hcv_core hcv_ne hconj
        obtain ⟨hy, _, hQ'_cases⟩ := loop_conj_cases cu cv hcu1 hcv1 Q' hconj
        refine solveSimulConj?_mem_of_candidate ?_ hQ
        have hcu1' : (ReducedWalk.mk (Walk.reducedCore_isReducedCore u₀.isReduced).1).walk.length =
            1 := hcu1
        dsimp only [scsCandidates, scsCandidatesCore]
        rw [hfind]
        dsimp only
        simp only [hu₀_ne, hv₀_ne, hcu1', ↓reduceIte, hy, ↓reduceDIte]
        have hmem_pair : ∀ {yu yv : V} {cu' : Pi1 H yu} {su' : ReducedWalk H a yu}
            {sv' : ReducedWalk H b yv} (hy' : yu = yv) {Q'' : ReducedWalk H yu yv},
            (Q'' = hy' ▸ (1 : Pi1 H yu) ∨ Q'' = hy' ▸ cu') →
            su'.mul (Q''.mul sv'.inv) ∈
              [su'.mul (hy'.symm ▸ sv'.inv), su'.mul (cu'.mul (hy'.symm ▸ sv'.inv))] := by
          intro yu yv cu' su' sv' hy' Q'' hq
          subst hy'
          rcases hq with rfl | rfl <;> simp [Pi1.one_eq]
        rw [hQ_eq]
        exact hmem_pair hy hQ'_cases
      · have hcu_two : 2 ≤ cu.walk.length := by
          cases h : cu.walk with
          | nil => exact (hcu_ne (ReducedWalk.ext h)).elim
          | cons _ p => cases p with | nil => simp [h] at hcu1 | cons _ _ => simp
        have hcv_two : 2 ≤ cv.walk.length := by
          by_contra hlt
          have hcv1 : cv.walk.length = 1 := by
            cases h : cv.walk with
            | nil => exact (hcv_ne (ReducedWalk.ext h)).elim
            | cons _ p => cases p with | nil => rfl | cons _ _ => simp [h] at hlt
          have hsq : cu * cu = 1 := by
            have hcv2 : cv * cv = 1 := pi1_sq_eq_one_of_length_eq_one hcv1
            have hcu_eq : cu = Q'.mul (cv.mul Q'.inv) := by
              calc cu = cu.mul (Q'.mul Q'.inv) := by rw [ReducedWalk.mul_inv, ReducedWalk.mul_id]
                _ = (cu.mul Q').mul Q'.inv := (ReducedWalk.mul_assoc _ _ _).symm
                _ = (Q'.mul cv).mul Q'.inv := by rw [hconj]
                _ = Q'.mul (cv.mul Q'.inv) := ReducedWalk.mul_assoc _ _ _
            rw [hcu_eq, Pi1.mul_eq]
            calc (Q'.mul (cv.mul Q'.inv)).mul (Q'.mul (cv.mul Q'.inv))
              _ = Q'.mul ((cv.mul ((Q'.inv.mul Q').mul cv)).mul Q'.inv) := by
                  simp only [ReducedWalk.mul_assoc]
              _ = Q'.mul ((cv.mul cv).mul Q'.inv) := by
                  rw [ReducedWalk.inv_mul, ReducedWalk.id_mul]
              _ = 1 := by
                  rw [← Pi1.mul_eq cv cv, hcv2, Pi1.one_eq, ReducedWalk.id_mul,
                    ReducedWalk.mul_inv, Pi1.one_eq]
          have hcr : cu.walk.IsCyclicallyReduced := by
            change (ReducedWalk.mk _).walk.IsCyclicallyReduced
            rw [ReducedWalk.walk_mk]
            exact (Walk.reducedCore_isReducedCore u₀.isReduced).isCyclicallyReduced_of_two_le
              (by simpa [cu] using hcu_two)
          have hl := congrArg (fun x : Pi1 H _ ↦ x.walk.length) hsq
          rw [Pi1.mul_eq, ReducedWalk.walk_mul, Walk.reduce_eq_self_of_isReduced hcr.2,
            Walk.length_append, Pi1.walk_one, Walk.length_nil] at hl; omega
        have hcu_cy : cu.walk.IsCyclicallyReduced := by
          change (ReducedWalk.mk _).walk.IsCyclicallyReduced
          rw [ReducedWalk.walk_mk]
          exact (Walk.reducedCore_isReducedCore u₀.isReduced).isCyclicallyReduced_of_two_le
            (by simpa [cu] using hcu_two)
        have hcv_cy : cv.walk.IsCyclicallyReduced := by
          change (ReducedWalk.mk _).walk.IsCyclicallyReduced
          rw [ReducedWalk.walk_mk]
          exact hcv_core.isCyclicallyReduced_of_two_le (by simpa [cv] using hcv_two)
        obtain ⟨n, k, hk, hk_lt, hQ'_form⟩ :=
          conj_cyclicallyReduced_structure hcu_cy hcv_cy hcu_two hconj
        let p := hk ▸ ReducedWalk.mk (cu.isReduced.splitAt_fst k)
        have hcu1' :
            ¬(ReducedWalk.mk (Walk.reducedCore_isReducedCore u₀.isReduced).1).walk.length = 1 :=
          hcu1
        cases hcomm : firstNonComm? u₀ eqs with
        | none =>
          let Q₀ := su.mul (p.mul sv.inv)
          have hsol₀ : IsSimulConjSolution eqs Q₀ := fun eq heq ↦ by
            have hc := (firstNonComm?_eq_none_iff u₀ eqs).mp hcomm eq heq
            have hu₀_zn : u₀ ^ (-n) = su.mul ((cu ^ (-n) : Pi1 H _).mul su.inv) := by
              conv_lhs => rw [hu₀_de]
              exact Pi1.conj_zpow su cu (-n)
            have hQ₀_eq : Q₀ = (u₀ ^ (-n)).mul Q := by
              rw [hu₀_zn, hQ_eq, hQ'_form]
              calc su.mul (p.mul sv.inv)
                _ = su.mul ((1 : Pi1 H _).mul (p.mul sv.inv)) := by
                    rw [Pi1.one_eq, ReducedWalk.id_mul]
                _ = su.mul (((cu ^ (-n) : Pi1 H _) * (cu ^ n : Pi1 H _)).mul (p.mul sv.inv)) := by
                    rw [← zpow_add, neg_add_cancel, zpow_zero]
                _ = su.mul ((cu ^ (-n)).mul ((cu ^ n).mul (p.mul sv.inv))) := by
                    rw [Pi1.mul_eq]; simp only [ReducedWalk.mul_assoc]
                _ = su.mul ((cu ^ (-n)).mul
                    ((su.inv.mul su).mul (((cu ^ n).mul p).mul sv.inv))) := by
                    rw [ReducedWalk.inv_mul, ReducedWalk.id_mul]
                    simp only [ReducedWalk.mul_assoc]
                _ = (su.mul ((cu ^ (-n) : Pi1 H _).mul su.inv)).mul
                    (su.mul (((cu ^ n : Pi1 H _).mul p).mul sv.inv)) := by
                    simp only [ReducedWalk.mul_assoc]
            have hc_inv : eq.1 * (u₀ ^ (-n)) = (u₀ ^ (-n)) * eq.1 := Commute.zpow_right hc (-n)
            have hmul := hQ eq heq
            rw [hQ₀_eq, ← ReducedWalk.mul_assoc, ← Pi1.mul_eq, hc_inv, Pi1.mul_eq,
              ReducedWalk.mul_assoc, hmul, ← ReducedWalk.mul_assoc]
          refine solveSimulConj?_mem_of_candidate ?_ hsol₀
          dsimp only [scsCandidates, scsCandidatesCore]
          rw [hfind]
          dsimp only
          simp only [hu₀_ne, hv₀_ne, hcu1', ↓reduceIte, hcomm]
          exact List.mem_map.mpr ⟨p, splitAt_filterMap_mem cu
            (Walk.reducedCore_isReducedCore u₀.isReduced).1
            (by dsimp only [cu]; rw [ReducedWalk.walk_mk]) hk_lt hk, rfl⟩
        | some uv₁ =>
          obtain ⟨u₁, v₁⟩ := uv₁
          obtain ⟨huv₁_mem, huv₁_nc⟩ := firstNonComm?_eq_some hcomm
          dsimp only at huv₁_nc
          let A := su.inv.mul (u₁.mul su)
          let B := sv.inv.mul (v₁.mul sv)
          have hnc_A : A * cu ≠ cu * A := fun hc ↦ huv₁_nc <| by
            have hsu_A : su.mul (A.mul su.inv) = u₁ := by
              calc su.mul ((su.inv.mul (u₁.mul su)).mul su.inv)
                _ = (su.mul su.inv).mul (u₁.mul (su.mul su.inv)) := by
                    simp only [ReducedWalk.mul_assoc]
                _ = u₁ := by rw [ReducedWalk.mul_inv, ReducedWalk.id_mul, ReducedWalk.mul_id]
            calc u₁ * u₀
              _ = (su.mul (A.mul su.inv)).mul (su.mul (cu.mul su.inv)) := by
                  rw [hsu_A, ← hu₀_de]; rfl
              _ = su.mul ((A.mul ((su.inv.mul su).mul cu)).mul su.inv) := by
                  simp only [ReducedWalk.mul_assoc]
              _ = su.mul (((A * cu : Pi1 H _)).mul su.inv) := by
                  rw [ReducedWalk.inv_mul, ReducedWalk.id_mul]; rfl
              _ = su.mul (((cu * A : Pi1 H _)).mul su.inv) := by rw [hc]
              _ = su.mul ((cu.mul ((su.inv.mul su).mul A)).mul su.inv) := by
                  rw [ReducedWalk.inv_mul, ReducedWalk.id_mul, Pi1.mul_eq]
              _ = (su.mul (cu.mul su.inv)).mul (su.mul (A.mul su.inv)) := by
                  simp only [ReducedWalk.mul_assoc]
              _ = u₀ * u₁ := by rw [← hu₀_de, hsu_A]; rfl
          have hconj_AB : (cu ^ n).inv.mul (A.mul (cu ^ n)) = p.mul (B.mul p.inv) := by
            have hsol₁ := hQ (u₁, v₁) huv₁_mem
            dsimp only at hsol₁
            rw [hQ_eq, hQ'_form] at hsol₁
            have hmid : A.mul ((cu ^ n).mul p) = ((cu ^ n).mul p).mul B := by
              calc A.mul ((cu ^ n).mul p)
                _ = su.inv.mul (u₁.mul (su.mul ((cu ^ n).mul (p.mul (sv.inv.mul sv))))) := by
                    rw [ReducedWalk.inv_mul, ReducedWalk.mul_id]
                    simp only [A, ReducedWalk.mul_assoc]
                _ = su.inv.mul ((u₁.mul (su.mul (((cu ^ n).mul p).mul sv.inv))).mul sv) := by
                    simp only [ReducedWalk.mul_assoc]
                _ = su.inv.mul (((su.mul (((cu ^ n).mul p).mul sv.inv)).mul v₁).mul sv) := by
                    dsimp only [p]; rw [hsol₁]
                _ = (su.inv.mul su).mul ((((cu ^ n).mul p).mul sv.inv).mul (v₁.mul sv)) := by
                    simp only [ReducedWalk.mul_assoc]
                _ = ((cu ^ n).mul p).mul B := by
                    rw [ReducedWalk.inv_mul, ReducedWalk.id_mul]
                    simp only [B, ReducedWalk.mul_assoc]
            calc (cu ^ n).inv.mul (A.mul (cu ^ n))
              _ = (cu ^ n).inv.mul (A.mul ((cu ^ n).mul (p.mul p.inv))) := by
                  rw [ReducedWalk.mul_inv, ReducedWalk.mul_id]
              _ = (cu ^ n).inv.mul ((A.mul ((cu ^ n).mul p)).mul p.inv) := by
                  simp only [ReducedWalk.mul_assoc]
              _ = (cu ^ n).inv.mul ((((cu ^ n).mul p).mul B).mul p.inv) := by rw [hmid]
              _ = ((cu ^ n).inv.mul (cu ^ n)).mul (p.mul (B.mul p.inv)) := by
                  simp only [ReducedWalk.mul_assoc]
              _ = p.mul (B.mul p.inv) := by rw [ReducedWalk.inv_mul, ReducedWalk.id_mul]
          have hn_bnd := zpow_conj_natAbs_le_of_eq hcu_cy hcu_two hnc_A hconj_AB
          have hp_lt : p.walk.length < cu.walk.length := by
            rw [show p.walk.length = (cu.walk.splitAt k).2.1.length from
                eqRec_mk_walk_length (cu.isReduced.splitAt_fst k) hk,
              Walk.length_splitAt_fst]
            exact (Nat.min_le_left _ _).trans_lt hk_lt
          let M := A.walk.length + B.walk.length + cu.walk.length + 1
          have hn_le_M : n.natAbs ≤ M := by omega
          let i := (n + M).toNat
          have hi_lt : i < 2 * M + 1 := by omega
          have hi_eq : (i : ℤ) - M = n := by omega
          refine solveSimulConj?_mem_of_candidate ?_ hQ
          dsimp only [scsCandidates, scsCandidatesCore]
          rw [hfind]
          dsimp only
          simp only [hu₀_ne, hv₀_ne, hcu1', ↓reduceIte, hcomm]
          refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi_lt, ?_⟩
          refine List.mem_map.mpr ⟨p, splitAt_filterMap_mem cu
            (Walk.reducedCore_isReducedCore u₀.isReduced).1
            (by dsimp only [cu]; rw [ReducedWalk.walk_mk]) hk_lt hk, ?_⟩
          rw [hi_eq, hQ_eq, hQ'_form]
  · obtain ⟨Q, hQ⟩ := Option.isSome_iff_exists.mp h
    exact ⟨Q, isSimulConjSolution_of_solveSimulConj?_eq_some hQ⟩

/-- Quadratic polynomial upper bound on the number of SCS candidates in terms of total walk
length of the input equations. -/
theorem length_scsCandidates_le {a b : V} (eqs : List (Pi1 H a × Pi1 H b)) :
    let L := (eqs.map fun p ↦ p.1.walk.length + p.2.walk.length).sum
    (scsCandidates eqs).length ≤ (10 * L + 3) * L + 2 := by
  intro L
  dsimp only [scsCandidates]
  cases hfind : firstNeOne? eqs with
  | none =>
    split_ifs <;> [cases shortestWalk? H a b <;> simp; simp]
  | some uv₀ =>
    obtain ⟨u₀, v₀⟩ := uv₀
    dsimp only [scsCandidatesCore]
    split_ifs
    · simp
    · simp
    · simp
    · simp
    · obtain ⟨hu₀_mem, _⟩ := firstNeOne?_eq_some hfind
      have hL₀ : u₀.walk.length + v₀.walk.length ≤ L :=
        List.single_le_sum (fun x _ ↦ Nat.zero_le _) _
          (List.mem_map.mpr ⟨(u₀, v₀), hu₀_mem, rfl⟩)
      have hde_u₀ := congrArg Walk.length (Walk.eq_reducedCore_decomp u₀.isReduced)
      have hde_v₀ := congrArg Walk.length (Walk.eq_reducedCore_decomp v₀.isReduced)
      simp only [Walk.length_append, Walk.length_reverse] at hde_u₀ hde_v₀
      let cuLen := (u₀.walk.reducedCore u₀.isReduced).length
      cases hcomm : firstNonComm? u₀ eqs with
      | none =>
        rw [List.length_map]
        refine (List.length_filterMap_le _ _).trans ?_
        rw [List.length_range, ReducedWalk.walk_mk]
        have hle : cuLen ≤ L := by dsimp only [cuLen]; omega
        have h1 : cuLen ≤ (10 * L + 3) * L :=
          hle.trans (Nat.le_mul_of_pos_left L (by omega : 0 < 10 * L + 3))
        exact h1.trans (Nat.le_add_right _ 2)
      | some uv₁ =>
        obtain ⟨u₁, v₁⟩ := uv₁
        obtain ⟨hu₁_mem, _⟩ := firstNonComm?_eq_some hcomm
        have hL₁ : u₁.walk.length + v₁.walk.length ≤ L :=
          List.single_le_sum (fun x _ ↦ Nat.zero_le _) _
            (List.mem_map.mpr ⟨(u₁, v₁), hu₁_mem, rfl⟩)
        let su := ReducedWalk.mk (Walk.reducedCoreStem_isReduced u₀.isReduced)
        let sv := ReducedWalk.mk (Walk.reducedCoreStem_isReduced v₀.isReduced)
        let A := su.inv.mul (u₁.mul su)
        let B := sv.inv.mul (v₁.mul sv)
        have hsu_len : su.walk.length = (u₀.walk.reducedCoreStem u₀.isReduced).length := by
          dsimp only [su]; rw [ReducedWalk.walk_mk]
        have hsv_len : sv.walk.length = (v₀.walk.reducedCoreStem v₀.isReduced).length := by
          dsimp only [sv]; rw [ReducedWalk.walk_mk]
        have hA_le : A.walk.length ≤ u₁.walk.length + 2 * su.walk.length := by
          have h1 := ReducedWalk.length_mul_le su.inv (u₁.mul su)
          have h2' := ReducedWalk.length_mul_le u₁ su
          rw [ReducedWalk.walk_inv, Walk.length_reverse] at h1
          dsimp only [A]
          omega
        have hB_le : B.walk.length ≤ v₁.walk.length + 2 * sv.walk.length := by
          have h1 := ReducedWalk.length_mul_le sv.inv (v₁.mul sv)
          have h2' := ReducedWalk.length_mul_le v₁ sv
          rw [ReducedWalk.walk_inv, Walk.length_reverse] at h1
          dsimp only [B]
          omega
        have hM_le : A.walk.length + B.walk.length + cuLen + 1 ≤ 5 * L + 1 := by omega
        have hcu_le : cuLen ≤ L := by dsimp only [cuLen]; omega
        have h2M : 2 * (A.walk.length + B.walk.length + cuLen + 1) + 1 ≤ 10 * L + 3 := by omega
        refine le_trans (length_flatMap_le_mul _ _ cuLen ?_) ?_
        · intro _ _
          rw [List.length_map]
          exact (List.length_filterMap_le _ _).trans (by
            rw [List.length_range, ReducedWalk.walk_mk])
        · rw [List.length_range, ReducedWalk.walk_mk]
          exact (Nat.mul_le_mul h2M hcu_le).trans (Nat.le_add_right _ 2)

/-- Polynomial upper bound on the reduced walk length of every candidate in `scsCandidates eqs`
(and hence on any solution returned by `solveSimulConj?`). -/
theorem length_le_of_mem_scsCandidates [Fintype V] {a b : V}
    {eqs : List (Pi1 H a × Pi1 H b)} {Q : ReducedWalk H a b} (hmem : Q ∈ scsCandidates eqs) :
    let L := (eqs.map fun p ↦ p.1.walk.length + p.2.walk.length).sum
    Q.walk.length ≤ (5 * L + 2) * L + Fintype.card V := by
  intro L
  dsimp only [scsCandidates] at hmem
  cases hfind : firstNeOne? eqs with
  | none =>
    rw [hfind] at hmem
    split_ifs at hmem with hall2
    · cases hsh : shortestWalk? H a b with
      | none => simp [hsh] at hmem
      | some p =>
        rw [hsh] at hmem; simp only [List.mem_singleton] at hmem; subst hmem
        have hle : (ReducedWalk.ofWalk p).walk.length ≤ p.length := by
          rw [ReducedWalk.walk_ofWalk]; exact Walk.length_reduce_le p
        have hcard := length_shortestWalk?_lt_card hsh
        omega
    · simp at hmem
  | some uv₀ =>
    obtain ⟨u₀, v₀⟩ := uv₀
    rw [hfind] at hmem
    dsimp only [scsCandidatesCore] at hmem
    obtain ⟨hu₀_mem, _⟩ := firstNeOne?_eq_some hfind
    have hL₀ : u₀.walk.length + v₀.walk.length ≤ L :=
      List.single_le_sum (fun x _ ↦ Nat.zero_le _) _
        (List.mem_map.mpr ⟨(u₀, v₀), hu₀_mem, rfl⟩)
    have hde_u₀ := congrArg Walk.length (Walk.eq_reducedCore_decomp u₀.isReduced)
    have hde_v₀ := congrArg Walk.length (Walk.eq_reducedCore_decomp v₀.isReduced)
    simp only [Walk.length_append, Walk.length_reverse] at hde_u₀ hde_v₀
    let su := ReducedWalk.mk (Walk.reducedCoreStem_isReduced u₀.isReduced)
    let cu : Pi1 H (u₀.walk.reducedCoreVertex u₀.isReduced) :=
      ReducedWalk.mk (Walk.reducedCore_isReducedCore u₀.isReduced).1
    let sv := ReducedWalk.mk (Walk.reducedCoreStem_isReduced v₀.isReduced)
    have hsu_len : su.walk.length = (u₀.walk.reducedCoreStem u₀.isReduced).length := by
      dsimp only [su]; rw [ReducedWalk.walk_mk]
    have hcu_len : cu.walk.length = (u₀.walk.reducedCore u₀.isReduced).length := by
      dsimp only [cu]; rw [ReducedWalk.walk_mk]
    have hsv_len : sv.walk.length = (v₀.walk.reducedCoreStem v₀.isReduced).length := by
      dsimp only [sv]; rw [ReducedWalk.walk_mk]
    have hL_quad : L ≤ (5 * L + 2) * L := Nat.le_mul_of_pos_left _ (by omega)
    split_ifs at hmem with hu₀ hv₀ hcu1 hy
    · simp at hmem
    · simp at hmem
    · have hsv : (hy.symm ▸ sv.inv).walk.length = sv.walk.length := by
        have hlen : ∀ {x y z : V} {q : H.ReducedWalk x y} (heq : x = z),
            (heq ▸ q).walk.length = q.walk.length := by rintro _ _ _ _ rfl; rfl
        rw [hlen hy.symm, ReducedWalk.walk_inv, Walk.length_reverse]
      change Q ∈ [su.mul (hy.symm ▸ sv.inv), su.mul (cu.mul (hy.symm ▸ sv.inv))] at hmem
      rcases List.mem_cons.mp hmem with rfl | hmem2
      · have h1 := ReducedWalk.length_mul_le su (hy.symm ▸ sv.inv)
        rw [hsv] at h1; omega
      · simp only [List.mem_singleton] at hmem2; subst hmem2
        have h1 := ReducedWalk.length_mul_le su (cu.mul (hy.symm ▸ sv.inv))
        have h2 := ReducedWalk.length_mul_le cu (hy.symm ▸ sv.inv)
        rw [hsv] at h2; omega
    · simp at hmem
    · cases hcomm : firstNonComm? u₀ eqs with
      | none =>
        rw [hcomm, List.mem_map] at hmem
        obtain ⟨p, hp_mem, rfl⟩ := hmem
        rw [List.mem_filterMap] at hp_mem
        obtain ⟨k, _, hk_some⟩ := hp_mem
        split_ifs at hk_some with hk
        obtain rfl := Option.some.inj hk_some
        have hp_len : (hk ▸ ReducedWalk.mk (cu.isReduced.splitAt_fst k)).walk.length ≤
            cu.walk.length := by
          rw [eqRec_mk_walk_length (cu.isReduced.splitAt_fst k) hk, Walk.length_splitAt_fst]
          exact Nat.min_le_right _ _
        have h1 := ReducedWalk.length_mul_le su
          ((hk ▸ ReducedWalk.mk (cu.isReduced.splitAt_fst k)).mul sv.inv)
        have h2 := ReducedWalk.length_mul_le
          (hk ▸ ReducedWalk.mk (cu.isReduced.splitAt_fst k)) sv.inv
        rw [ReducedWalk.walk_inv, Walk.length_reverse] at h2
        change (su.mul ((hk ▸ ReducedWalk.mk
          (cu.isReduced.splitAt_fst k)).mul sv.inv)).walk.length ≤
            (5 * L + 2) * L + Fintype.card V
        omega
      | some uv₁ =>
        obtain ⟨u₁, v₁⟩ := uv₁
        rw [hcomm, List.mem_flatMap] at hmem
        obtain ⟨i, hi_range, hp_map⟩ := hmem
        rw [List.mem_map] at hp_map
        obtain ⟨p, hp_mem, rfl⟩ := hp_map
        rw [List.mem_filterMap] at hp_mem
        obtain ⟨k, _, hk_some⟩ := hp_mem
        split_ifs at hk_some with hk
        obtain rfl := Option.some.inj hk_some
        obtain ⟨hu₁_mem, _⟩ := firstNonComm?_eq_some hcomm
        have hL₁ : u₁.walk.length + v₁.walk.length ≤ L :=
          List.single_le_sum (fun x _ ↦ Nat.zero_le _) _
            (List.mem_map.mpr ⟨(u₁, v₁), hu₁_mem, rfl⟩)
        let A := su.inv.mul (u₁.mul su)
        let B := sv.inv.mul (v₁.mul sv)
        let M := A.walk.length + B.walk.length + cu.walk.length + 1
        have hi_lt : i < 2 * M + 1 := List.mem_range.mp hi_range
        have hA_le : A.walk.length ≤ u₁.walk.length + 2 * su.walk.length := by
          have h1 := ReducedWalk.length_mul_le su.inv (u₁.mul su)
          have h2 := ReducedWalk.length_mul_le u₁ su
          rw [ReducedWalk.walk_inv, Walk.length_reverse] at h1
          dsimp only [A]; omega
        have hB_le : B.walk.length ≤ v₁.walk.length + 2 * sv.walk.length := by
          have h1 := ReducedWalk.length_mul_le sv.inv (v₁.mul sv)
          have h2 := ReducedWalk.length_mul_le v₁ sv
          rw [ReducedWalk.walk_inv, Walk.length_reverse] at h1
          dsimp only [B]; omega
        have hM_le : M ≤ 5 * L + 1 := by dsimp only [M]; omega
        have hna_le : ((i : ℤ) - M).natAbs ≤ M := by omega
        have hzpow_le : (cu ^ ((i : ℤ) - M)).walk.length ≤ M * cu.walk.length := by
          have hz_le : ∀ z : ℤ, (cu ^ z).walk.length ≤ z.natAbs * cu.walk.length := fun z ↦ by
            have hstep : ∀ m : ℕ, (cu ^ m).walk.length ≤ m * cu.walk.length := fun m ↦ by
              induction m with
              | zero => simp
              | succ m ih =>
                rw [pow_succ', Pi1.mul_eq]
                have hm := ReducedWalk.length_mul_le cu (cu ^ m)
                rw [Nat.add_one_mul]; omega
            cases z with
            | ofNat m => simpa [zpow_natCast] using hstep m
            | negSucc m =>
              rw [zpow_negSucc, Pi1.walk_inv, Walk.length_reverse, Int.natAbs_negSucc]
              exact hstep (m + 1)
          exact (hz_le _).trans (Nat.mul_le_mul_right _ hna_le)
        have hp_len : (hk ▸ ReducedWalk.mk (cu.isReduced.splitAt_fst k)).walk.length ≤
            cu.walk.length := by
          rw [eqRec_mk_walk_length (cu.isReduced.splitAt_fst k) hk, Walk.length_splitAt_fst]
          exact Nat.min_le_right _ _
        have h1 := ReducedWalk.length_mul_le su
          (((cu ^ ((i : ℤ) - M)).mul (hk ▸ ReducedWalk.mk (cu.isReduced.splitAt_fst k))).mul
            sv.inv)
        have h2 := ReducedWalk.length_mul_le
          ((cu ^ ((i : ℤ) - M)).mul (hk ▸ ReducedWalk.mk (cu.isReduced.splitAt_fst k))) sv.inv
        have h3 := ReducedWalk.length_mul_le (cu ^ ((i : ℤ) - M))
          (hk ▸ ReducedWalk.mk (cu.isReduced.splitAt_fst k))
        rw [ReducedWalk.walk_inv, Walk.length_reverse] at h2
        have hprod1 : M * cu.walk.length ≤ (5 * L + 1) * cu.walk.length :=
          Nat.mul_le_mul_right _ hM_le
        have hprod2 : (5 * L + 1) * cu.walk.length + (su.walk.length + sv.walk.length +
            cu.walk.length) ≤ (5 * L + 2) * L := by
          have : cu.walk.length ≤ L := by omega
          nlinarith
        change (su.mul (((cu ^ ((i : ℤ) - M)).mul
          (hk ▸ ReducedWalk.mk (cu.isReduced.splitAt_fst k))).mul sv.inv)).walk.length ≤
            (5 * L + 2) * L + Fintype.card V
        omega

end SimultaneousConjugacy

section Witnesses

-- Concrete SCS witness on `k2OneLoop` with order-`2` torsion: solvable conjugate self-loop
-- instances across both vertices `(0, 0)` and `(1, 0)`.
example :
    let h00 : k2OneLoop.Adj 0 0 := Or.inl rfl
    let h10 : k2OneLoop.Adj 1 0 := Or.inr rfl
    let ℓ : Pi1 k2OneLoop 0 := ReducedWalk.singleLoop h00
    let p : Pi1 k2OneLoop 1 :=
      ReducedWalk.ofWalk (.cons h10 (.cons h00 (.cons (k2OneLoop.adj_symm h10) .nil)))
    (solveSimulConj? [(ℓ, ℓ)]).isSome ∧
      ∃ Q : ReducedWalk k2OneLoop 1 0, IsSimulConjSolution [(p, ℓ)] Q := by
  intro h00 h10 ℓ p
  refine ⟨(exists_simulConjSolution_iff [(ℓ, ℓ)]).mp ⟨1, fun eq heq ↦ by
    simp only [List.mem_singleton] at heq; subst heq; simp [Pi1.one_eq]⟩,
    ReducedWalk.mk (Walk.isReduced_cons_nil h10), fun eq heq ↦ ?_⟩
  simp only [List.mem_singleton] at heq; subst heq
  apply ReducedWalk.ext
  have hp_red : (Walk.cons h10 (.cons h00 (.cons (k2OneLoop.adj_symm h10) .nil))).IsReduced :=
    (Walk.isReduced_cons_cons_iff _ _ _).mpr ⟨by decide,
      (Walk.isReduced_cons_cons_iff _ _ _).mpr ⟨by decide, Walk.isReduced_cons_nil _⟩⟩
  have hℓ : ℓ.walk = .cons h00 .nil := by dsimp only [ℓ]; rw [ReducedWalk.walk_singleLoop]
  have hr : (Walk.cons h10 (.cons h00 .nil)).IsReduced :=
    (Walk.isReduced_cons_cons_iff _ _ _).mpr ⟨by decide, Walk.isReduced_cons_nil _⟩
  dsimp only [p]
  rw [ReducedWalk.walk_mul, ReducedWalk.walk_mul, ReducedWalk.walk_ofWalk,
    ReducedWalk.walk_mk, Walk.reduce_eq_self_of_isReduced hp_red, hℓ,
    show (Walk.cons h10 .nil).append (.cons h00 .nil) = Walk.cons h10 (.cons h00 .nil) by rfl,
    Walk.reduce_eq_self_of_isReduced hr]
  rw [show (Walk.cons h10 (.cons h00 (.cons (k2OneLoop.adj_symm h10) .nil))).append
      (Walk.cons h10 .nil) =
      (Walk.cons h10 (.cons h00 .nil)).append
        (.cons (k2OneLoop.adj_symm h10) (.cons h10 .nil)) by rfl]
  have hhom : ((Walk.cons h10 (.cons h00 .nil)).append
      (.cons (k2OneLoop.adj_symm h10) (.cons h10 .nil))).Homotopic
      (Walk.cons h10 (.cons h00 .nil)) := by
    simpa [Walk.append_nil] using
      Walk.Homotopic.cancel_backtrack (.cons h10 (.cons h00 .nil)) (k2OneLoop.adj_symm h10) .nil
  exact (Walk.eq_reduce_of_isReduced_of_homotopic hr hhom.symm).symm

-- Concrete SCS witness on `K₄`: solvable simultaneous system vs unsolvable equation.
example :
    let K4 := SimpleGraph.toLoopGraph (⊤ : _root_.SimpleGraph (Fin 4))
    let t₁ : Pi1 K4 0 := ReducedWalk.ofWalk
      (.cons ((SimpleGraph.toLoopGraph_adj _ (0 : Fin 4) 1).mpr (by decide))
        (.cons ((SimpleGraph.toLoopGraph_adj _ (1 : Fin 4) 2).mpr (by decide))
          (.cons ((SimpleGraph.toLoopGraph_adj _ (2 : Fin 4) 0).mpr (by decide)) .nil)))
    let t₂ : Pi1 K4 0 := ReducedWalk.ofWalk
      (.cons ((SimpleGraph.toLoopGraph_adj _ (0 : Fin 4) 1).mpr (by decide))
        (.cons ((SimpleGraph.toLoopGraph_adj _ (1 : Fin 4) 3).mpr (by decide))
          (.cons ((SimpleGraph.toLoopGraph_adj _ (3 : Fin 4) 0).mpr (by decide)) .nil)))
    (solveSimulConj? [(t₁, t₁), (t₂, t₂)]).isSome ∧
      solveSimulConj? [(t₁, (1 : Pi1 K4 0))] = none := by
  intro K4 t₁ t₂
  refine ⟨(exists_simulConjSolution_iff [(t₁, t₁), (t₂, t₂)]).mp ⟨1, fun eq heq ↦ by
    rcases List.mem_cons.mp heq with rfl | heq2
    · simp [Pi1.one_eq]
    · simp only [List.mem_singleton] at heq2; subst heq2; simp [Pi1.one_eq]⟩, ?_⟩
  by_contra hne
  obtain ⟨Q, hQ⟩ := (exists_simulConjSolution_iff [(t₁, (1 : Pi1 K4 0))]).mpr
    (Option.isSome_iff_ne_none.mpr hne)
  have h1 : t₁.mul Q = (ReducedWalk.id K4 0).mul Q := by
    simpa [Pi1.one_eq] using hQ (t₁, (1 : Pi1 K4 0)) (by simp)
  have ht1_1 : t₁ = 1 := by
    rw [Pi1.one_eq]
    exact ReducedWalk.mul_right_cancel Q h1
  let e01 : K4.Adj 0 1 := (SimpleGraph.toLoopGraph_adj _ _ _).mpr (by decide)
  let e12 : K4.Adj 1 2 := (SimpleGraph.toLoopGraph_adj _ _ _).mpr (by decide)
  let e20 : K4.Adj 2 0 := (SimpleGraph.toLoopGraph_adj _ _ _).mpr (by decide)
  have ht1_red : (Walk.cons e01 (.cons e12 (.cons e20 .nil))).IsReduced :=
    (Walk.isReduced_cons_cons_iff _ _ _).mpr ⟨by decide,
      (Walk.isReduced_cons_cons_iff _ _ _).mpr ⟨by decide, Walk.isReduced_cons_nil _⟩⟩
  have hl := congrArg (fun x : Pi1 K4 0 ↦ x.walk.length) ht1_1
  dsimp only [t₁] at hl
  rw [ReducedWalk.walk_ofWalk, Walk.reduce_eq_self_of_isReduced ht1_red, Pi1.walk_one,
    Walk.length_nil] at hl
  simp at hl

end Witnesses

end LoopGraph

end PaperLib

end
