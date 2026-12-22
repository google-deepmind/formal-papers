module

public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.DiagramReduce

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Curvature and Pure-Arc Greendlinger Theorem

Develops integer combinatorial Gauss–Bonnet curvature for planar combinatorial maps, proves that
reduced spur-free disc diagrams over graphical `C'(1/K)` presentations (`6 ≤ K`) have no interior
self-glued edges, and establishes the pure-arc Greendlinger theorem: every such diagram contains an
interior face with at most `5` branch vertices whose boundary decomposes into `1 ≤ m ≤ 5`
pairwise disjoint pure arcs (either interior pieces of length `< girth / K` or contiguous
exterior arcs).

## Main declarations

* `Group.vertDeg`, `Group.branchCard`: vertex degree and branch-vertex count of a face.
* `Group.gauss_bonnet_int`: integer combinatorial Gauss–Bonnet identity for arbitrary weights.
* `Group.sum_six_sub_branchCard_ge`, `Group.exists_face_le_five_branch_verts`: existence of an
  interior face with at most `5` branch vertices (`vertDeg ≥ 3`).
* `Group.no_interior_self_gluing`: reduced spur-free disc diagrams over `C'(1/K)` (`6 ≤ K`) have
  no interior self-glued edges.
* `Group.PureArc`, `Group.exists_greendlinger_pure_arcs`: pure-arc Greendlinger decomposition of
  an interior face with at most `5` branch vertices.
-/

@[expose] public section

namespace Group

variable {S : Type} {P : GraphicalPresentation S}

section Curvature

/-- Vertex degree of `v` in a combinatorial map `M`, defined as the size of its `M.σ`-orbit. -/
noncomputable def vertDeg (M : CombMap) (v : Quotient (orbitSetoid M.σ)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun d : M.Dart ↦ vertOf M d = v)).card

/-- `vertDeg M (vertOf M d)` equals `cycleLen M.σ d`. -/
@[simp] theorem vertDeg_eq_cycleLen (M : CombMap) (d : M.Dart) :
    vertDeg M (vertOf M d) = cycleLen M.σ d := by
  classical
  unfold vertDeg; exact (cycleLen_eq_card_orbit M.σ d).symm

/-- Every vertex in a combinatorial map has positive degree. -/
theorem vertDeg_pos (M : CombMap) (v : Quotient (orbitSetoid M.σ)) : 0 < vertDeg M v :=
  Quotient.inductionOn v fun d ↦ by
    change 0 < vertDeg M (vertOf M d); rw [vertDeg_eq_cycleLen]; exact cycleLen_pos M.σ d

/-- If `M.σ d ≠ d`, then `vertOf M d` has degree at least `2`. -/
theorem two_le_vertDeg_of_σ_ne (M : CombMap) (d : M.Dart) (h : M.σ d ≠ d) :
    2 ≤ vertDeg M (vertOf M d) := by
  rw [vertDeg_eq_cycleLen M d]
  have hpos := cycleLen_pos M.σ d
  by_contra hlt
  have hpow := pow_cycleLen M.σ d
  rw [show cycleLen M.σ d = 1 by omega, pow_one] at hpow; exact h hpow

/-- When `M.σ d ≠ d`, vertex `vertOf M d` has degree `2` iff `M.σ (M.σ d) = d`. -/
theorem vertDeg_eq_two_iff (M : CombMap) (d : M.Dart) (hne : M.σ d ≠ d) :
    vertDeg M (vertOf M d) = 2 ↔ M.σ (M.σ d) = d := by
  rw [vertDeg_eq_cycleLen M d]
  have hge2 : 2 ≤ cycleLen M.σ d := by
    rw [← vertDeg_eq_cycleLen M d]; exact two_le_vertDeg_of_σ_ne M d hne
  constructor
  · intro h2
    have hpow := pow_cycleLen M.σ d
    rwa [h2, pow_succ', pow_one, Equiv.Perm.mul_apply] at hpow
  · intro h2; by_contra hne2
    exact cycleLen_minimal M.σ d (j := 2) (by omega) (by omega)
      (by rw [pow_succ', pow_one, Equiv.Perm.mul_apply]; exact h2)

/-- At a degree-`2` vertex between consecutive darts `d` and `M.φ d`, the opposite darts are
consecutive in reverse: `M.φ (M.α (M.φ d)) = M.α d`. -/
theorem φ_α_φ_of_vertDeg_eq_two (M : CombMap) (d : M.Dart) (hne : M.σ (M.α d) ≠ M.α d)
    (hdeg : vertDeg M (vertOf M (M.φ d)) = 2) : M.φ (M.α (M.φ d)) = M.α d := by
  have hv : vertOf M (M.φ d) = vertOf M (M.α d) := by
    rw [CombMap.φ_apply]; exact vertOf_σ M (M.α d)
  rw [hv, vertDeg_eq_two_iff M (M.α d) hne] at hdeg
  rwa [CombMap.φ_apply, M.α_involution, CombMap.φ_apply]

/-- At a degree-`2` vertex between `d` and `M.φ d`, the opposite darts lie in the same face. -/
theorem faceOf_α_φ_of_vertDeg_eq_two (M : CombMap) (d : M.Dart) (hne : M.σ (M.α d) ≠ M.α d)
    (hdeg : vertDeg M (vertOf M (M.φ d)) = 2) : faceOf M (M.α (M.φ d)) = faceOf M (M.α d) := by
  rw [← faceOf_φ M (M.α (M.φ d)), φ_α_φ_of_vertDeg_eq_two M d hne hdeg]

/-- Number of darts of face `f` whose tail vertex has degree at least `3`. -/
noncomputable def branchCard (M : CombMap) (f : Quotient (orbitSetoid M.φ)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun d : M.Dart ↦
    faceOf M d = f ∧ 3 ≤ vertDeg M (vertOf M d))).card

/-- Helper: when `IsEmpty M.Iso`, `M.numVerts` equals the cardinality of vertex orbits. -/
private lemma numVerts_eq_card_quot (M : CombMap) (hiso : IsEmpty M.Iso)
    [Fintype (Quotient (orbitSetoid M.σ))] :
    M.numVerts = Fintype.card (Quotient (orbitSetoid M.σ)) := by
  change numCycles M.σ + Fintype.card M.Iso = _
  rw [Fintype.card_eq_zero, add_zero, numCycles_def, Nat.card_eq_fintype_card]

/-- Helper: when `IsEmpty M.Iso`, `M.numFaces` equals the cardinality of face orbits. -/
private lemma numFaces_eq_card_quot' (M : CombMap) (hiso : IsEmpty M.Iso)
    [Fintype (Quotient (orbitSetoid M.φ))] :
    M.numFaces = Fintype.card (Quotient (orbitSetoid M.φ)) := by
  change numCycles M.φ + Fintype.card M.Iso = _
  rw [Fintype.card_eq_zero, add_zero, numCycles_def, Nat.card_eq_fintype_card]

/-- Integer combinatorial Gauss–Bonnet identity: for any map without isolated vertices, any
dart-weight function `w : M.Dart → ℤ`, and any scaling `c : ℤ`, the sum of vertex curvatures
`2c - ∑_{d ∈ v} w d` and face curvatures `2c - ∑_{d ∈ f} (c - w d)` equals `2c · χ(M)`. -/
theorem gauss_bonnet_int (M : CombMap) (hiso : IsEmpty M.Iso) (w : M.Dart → ℤ) (c : ℤ)
    [Fintype (Quotient (orbitSetoid M.σ))] [Fintype (Quotient (orbitSetoid M.φ))]
    [DecidableEq (Quotient (orbitSetoid M.σ))] [DecidableEq (Quotient (orbitSetoid M.φ))] :
    (∑ v : Quotient (orbitSetoid M.σ),
        (2 * c - ∑ d ∈ Finset.univ.filter (fun x : M.Dart ↦ vertOf M x = v), w d)) +
      (∑ f : Quotient (orbitSetoid M.φ),
        (2 * c - ∑ d ∈ Finset.univ.filter (fun x : M.Dart ↦ faceOf M x = f), (c - w d))) =
      2 * c * M.eulerChar := by
  have hsumV : ∑ v : Quotient (orbitSetoid M.σ),
      ∑ d ∈ Finset.univ.filter (fun x : M.Dart ↦ vertOf M x = v), w d =
      ∑ d : M.Dart, w d :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) w
  have hsumF : ∑ f : Quotient (orbitSetoid M.φ),
      ∑ d ∈ Finset.univ.filter (fun x : M.Dart ↦ faceOf M x = f), (c - w d) =
      ∑ d : M.Dart, (c - w d) :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) (fun d ↦ c - w d)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsumV, hsumF, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul,
    ← numVerts_eq_card_quot M hiso, ← numFaces_eq_card_quot' M hiso, ← M.two_mul_numEdges]
  have hχ : M.eulerChar = (M.numVerts : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ) := rfl
  rw [hχ]; push_cast; ring

/-- Curvature lower bound on interior faces: if every vertex (except possibly one `vBad`) has
degree at least `2` in a planar map `M`, then `∑_{f ≠ fExt} (6 - branchCard M f)` is at
least `6` (when `vBad = none`) or `3` (when `vBad = some _`). -/
theorem sum_six_sub_branchCard_ge (M : CombMap) (hiso : IsEmpty M.Iso) (hpl : M.eulerChar = 2)
    (fExt : Quotient (orbitSetoid M.φ)) (vBad : Option (Quotient (orbitSetoid M.σ)))
    (hdeg : ∀ v : Quotient (orbitSetoid M.σ), some v ≠ vBad → 2 ≤ vertDeg M v)
    [Fintype (Quotient (orbitSetoid M.φ))] [DecidableEq (Quotient (orbitSetoid M.φ))] :
    (if vBad.isSome then (3 : ℤ) else 6) ≤
      ∑ f ∈ Finset.univ.erase fExt, ((6 : ℤ) - (branchCard M f : ℤ)) := by
  classical
  let w : M.Dart → ℤ := fun d ↦
    if faceOf M d ≠ fExt ∧ 3 ≤ vertDeg M (vertOf M d) then 2 else 3
  have hgb := gauss_bonnet_int M hiso w 3
  rw [hpl] at hgb
  have hV_term : ∀ v : Quotient (orbitSetoid M.σ),
      (6 : ℤ) - ∑ d ∈ Finset.univ.filter (fun x : M.Dart ↦ vertOf M x = v), w d ≤
        if some v = vBad then 3 else 0 := by
    intro v
    have hcard : (Finset.univ.filter (fun x : M.Dart ↦ vertOf M x = v)).card = vertDeg M v := by
      unfold vertDeg; congr 1
    by_cases h3 : 3 ≤ vertDeg M v
    · have hle : ∑ _d ∈ Finset.univ.filter (fun x : M.Dart ↦ vertOf M x = v), (2 : ℤ) ≤
          ∑ d ∈ Finset.univ.filter (fun x : M.Dart ↦ vertOf M x = v), w d :=
        Finset.sum_le_sum fun d _ ↦ by dsimp only [w]; split_ifs <;> omega
      rw [Finset.sum_const, hcard, nsmul_eq_mul] at hle
      split_ifs <;> omega
    · have heq : ∑ d ∈ Finset.univ.filter (fun x : M.Dart ↦ vertOf M x = v), w d =
          ∑ _d ∈ Finset.univ.filter (fun x : M.Dart ↦ vertOf M x = v), (3 : ℤ) :=
        Finset.sum_congr rfl fun d hd ↦ by
          have hv := (Finset.mem_filter.mp hd).2
          dsimp only [w]; rw [hv]; simp only [h3, and_false, ↓reduceIte]
      rw [heq, Finset.sum_const, hcard, nsmul_eq_mul]
      have hpos := vertDeg_pos M v
      by_cases hvb : some v = vBad
      · simp only [hvb, ↓reduceIte]; omega
      · have h2 := hdeg v hvb
        simp only [hvb, ↓reduceIte]; omega
  have hV_sum : ∑ v : Quotient (orbitSetoid M.σ),
      ((6 : ℤ) - ∑ d ∈ Finset.univ.filter (fun x : M.Dart ↦ vertOf M x = v), w d) ≤
      if vBad.isSome then 3 else 0 := by
    calc ∑ v : Quotient (orbitSetoid M.σ),
          ((6 : ℤ) - ∑ d ∈ Finset.univ.filter (fun x : M.Dart ↦ vertOf M x = v), w d)
        ≤ ∑ v : Quotient (orbitSetoid M.σ), (if some v = vBad then (3 : ℤ) else 0) :=
          Finset.sum_le_sum fun v _ ↦ hV_term v
      _ = if vBad.isSome then 3 else 0 := by
          cases vBad with
          | none => simp
          | some vb =>
            simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
            rw [Finset.sum_ite_eq' Finset.univ vb]; simp
  have hF_ext : (6 : ℤ) -
      ∑ d ∈ Finset.univ.filter (fun x : M.Dart ↦ faceOf M x = fExt), (3 - w d) = 6 := by
    have h0 : ∑ d ∈ Finset.univ.filter (fun x : M.Dart ↦ faceOf M x = fExt), (3 - w d) = 0 :=
      Finset.sum_eq_zero fun d hd ↦ by
        dsimp only [w]; rw [(Finset.mem_filter.mp hd).2]; norm_num
    rw [h0, sub_zero]
  have hF_int : ∀ f ∈ Finset.univ.erase fExt,
      (6 : ℤ) - ∑ d ∈ Finset.univ.filter (fun x : M.Dart ↦ faceOf M x = f), (3 - w d) =
        (6 : ℤ) - (branchCard M f : ℤ) := fun f hf ↦ by
    have hne : f ≠ fExt := Finset.ne_of_mem_erase hf
    congr 1
    have heq : ∑ d ∈ Finset.univ.filter (fun x : M.Dart ↦ faceOf M x = f), (3 - w d) =
        ∑ d ∈ Finset.univ.filter (fun x : M.Dart ↦ faceOf M x = f),
          if 3 ≤ vertDeg M (vertOf M d) then (1 : ℤ) else 0 :=
      Finset.sum_congr rfl fun d hd ↦ by
        dsimp only [w]; rw [(Finset.mem_filter.mp hd).2]
        simp only [hne, ne_eq, not_false_eq_true, true_and]; split_ifs <;> omega
    rw [heq, Finset.sum_boole, Finset.filter_filter]
    congr 1; unfold branchCard; congr 1; ext d; simp
  have hF_split : ∑ f : Quotient (orbitSetoid M.φ),
      ((6 : ℤ) - ∑ d ∈ Finset.univ.filter (fun x : M.Dart ↦ faceOf M x = f), (3 - w d)) =
      6 + ∑ f ∈ Finset.univ.erase fExt, ((6 : ℤ) - (branchCard M f : ℤ)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fExt), hF_ext, Finset.sum_congr rfl hF_int]
  have hgb' : (∑ v : Quotient (orbitSetoid M.σ),
      ((6 : ℤ) - ∑ d ∈ Finset.univ.filter (fun x : M.Dart ↦ vertOf M x = v), w d)) +
      (6 + ∑ f ∈ Finset.univ.erase fExt, ((6 : ℤ) - (branchCard M f : ℤ))) = 12 := by
    rw [← hF_split]; convert hgb using 2 <;> norm_num
  split_ifs at hV_sum ⊢ <;> omega

/-- Every planar map without isolated vertices and with at most one degree-`1` vertex contains an
interior face with at most `5` branch vertices (`vertDeg ≥ 3`). -/
theorem exists_face_le_five_of_at_most_one_deg_one (M : CombMap) (hiso : IsEmpty M.Iso)
    (hpl : M.eulerChar = 2) (fExt : Quotient (orbitSetoid M.φ))
    (vBad : Option (Quotient (orbitSetoid M.σ)))
    (hdeg : ∀ v : Quotient (orbitSetoid M.σ), some v ≠ vBad → 2 ≤ vertDeg M v) :
    ∃ (f : Quotient (orbitSetoid M.φ)), f ≠ fExt ∧ branchCard M f ≤ 5 := by
  classical
  have hsum := sum_six_sub_branchCard_ge M hiso hpl fExt vBad hdeg
  have hpos :
      (0 : ℤ) < ∑ f ∈ Finset.univ.erase fExt, ((6 : ℤ) - (branchCard M f : ℤ)) := by
    split_ifs at hsum <;> omega
  by_contra hall; push Not at hall
  have hle0 : ∑ f ∈ Finset.univ.erase fExt, ((6 : ℤ) - (branchCard M f : ℤ)) ≤ 0 :=
    Finset.sum_nonpos fun f hf ↦ by have := hall f (Finset.ne_of_mem_erase hf); omega
  omega

/-- Every disc diagram without backtracks or exterior spurs has an interior face with at most
`5` branch vertices (`vertDeg ≥ 3`). -/
theorem exists_face_le_five_branch_verts (D : ThetaDiagram P) (hnb : D.NoBacktracks)
    (hns : D.NoSpurs) :
    ∃ (f : Quotient (orbitSetoid D.M.φ)), f ≠ D.fExt ∧ branchCard D.M f ≤ 5 :=
  exists_face_le_five_of_at_most_one_deg_one D.M D.hiso D.hpl D.fExt none fun v _ ↦
    Quotient.inductionOn v fun d ↦
      two_le_vertDeg_of_σ_ne D.M d (D.σ_ne_self_of_noBacktracks_noSpurs hnb hns d)

end Curvature

section CycleCutPartition

/-- Generic partition of a finite permutation cycle into contiguous arcs cut at a nonempty set of
cut positions: returns `k = S.card` starting points and positive lengths summing to `cycleLen`
with no cut strictly inside any arc and pairwise disjoint coverage of the full orbit. -/
private lemma cycle_cut_partition {α : Type*} [Finite α] (p : Equiv.Perm α) (d₀ : α)
    (isCut : α → Prop) [DecidablePred isCut] :
    let L := cycleLen p d₀
    let S := (Finset.univ : Finset (Fin L)).filter (fun i ↦ isCut ((p ^ i.val) d₀))
    S.Nonempty →
    ∃ (starts : Fin S.card → ℕ) (lens : Fin S.card → ℕ),
      (∀ r, starts r < L) ∧
      (∀ r, 1 ≤ lens r) ∧
      (∑ r : Fin S.card, lens r = L) ∧
      (∀ (r : Fin S.card) (j : ℕ), 1 ≤ j → j < lens r →
        ¬ isCut ((p ^ j) ((p ^ starts r) d₀))) ∧
      (∀ r₁ r₂ j₁ j₂, j₁ < lens r₁ → j₂ < lens r₂ →
        (p ^ j₁) ((p ^ starts r₁) d₀) = (p ^ j₂) ((p ^ starts r₂) d₀) →
        r₁ = r₂ ∧ j₁ = j₂) ∧
      (∀ i : Fin L, ∃ (r : Fin S.card) (j : ℕ), j < lens r ∧
        (p ^ j) ((p ^ starts r) d₀) = (p ^ i.val) d₀) := by
  intro L S hSne
  let k := S.card
  have hk_pos : 0 < k := Finset.card_pos.mpr hSne
  let e : Fin k ↪o Fin L := S.orderEmbOfFin rfl
  let starts : Fin k → ℕ := fun r ↦ (e r).val
  let lens : Fin k → ℕ := fun r ↦
    if h : r.val + 1 < k then (e ⟨r.val + 1, h⟩).val - (e r).val
    else L - (e r).val + (e ⟨0, hk_pos⟩).val
  have hstarts_lt : ∀ r, starts r < L := fun r ↦ (e r).isLt
  have hlen_pos : ∀ r, 1 ≤ lens r := fun r ↦ by
    dsimp only [lens]; split_ifs with h
    · have hlt : (e r).val < (e ⟨r.val + 1, h⟩).val := e.strictMono (by simp [Fin.lt_def])
      omega
    · have := (e r).isLt; omega
  have hsum : ∑ r : Fin k, lens r = L := by
    have hpart : ∀ (m : ℕ) (hm : m < k),
        ∑ r ∈ Finset.univ.filter (fun x : Fin k ↦ x.val < m), lens r =
          (e ⟨m, hm⟩).val - (e ⟨0, hk_pos⟩).val := by
      intro m; induction m with
      | zero => intro _; simp [Finset.filter_false]
      | succ m ih =>
        intro hm
        have hflt : Finset.univ.filter (fun x : Fin k ↦ x.val < m + 1) =
            insert ⟨m, by omega⟩ (Finset.univ.filter (fun x : Fin k ↦ x.val < m)) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hflt, Finset.sum_insert (by simp), ih (by omega)]
        have hlm : lens ⟨m, by omega⟩ = (e ⟨m + 1, hm⟩).val - (e ⟨m, by omega⟩).val := by
          dsimp only [lens]; simp only [hm, ↓reduceDIte]
        have hle1 : (e ⟨0, hk_pos⟩).val ≤ (e ⟨m, by omega⟩).val :=
          e.monotone (by simp [Fin.le_def])
        have hle2 : (e ⟨m, by omega⟩).val ≤ (e ⟨m + 1, hm⟩).val :=
          e.monotone (by simp [Fin.le_def])
        rw [hlm]; omega
    have hsplit : (Finset.univ : Finset (Fin k)) =
        insert ⟨k - 1, by omega⟩ (Finset.univ.filter (fun x : Fin k ↦ x.val < k - 1)) := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
        Fin.ext_iff, true_iff]; omega
    rw [hsplit, Finset.sum_insert (by simp), hpart (k - 1) (by omega)]
    have hlast : lens ⟨k - 1, by omega⟩ =
        L - (e ⟨k - 1, by omega⟩).val + (e ⟨0, hk_pos⟩).val := by
      dsimp only [lens]; simp only [show ¬ (k - 1 + 1 < k) by omega, ↓reduceDIte]
    have hle1 : (e ⟨0, hk_pos⟩).val ≤ (e ⟨k - 1, by omega⟩).val :=
      e.monotone (by simp [Fin.le_def])
    have hlt2 : (e ⟨k - 1, by omega⟩).val < L := (e ⟨k - 1, by omega⟩).isLt
    rw [hlast]; omega
  have hpow_add : ∀ a b : ℕ, (p ^ b) ((p ^ a) d₀) = (p ^ ((a + b) % L)) d₀ := fun a b ↦ by
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm, pow_mod_cycleLen]
  have hnot_cut : ∀ (r : Fin k) (j : ℕ), 1 ≤ j → j < lens r →
      ¬ isCut ((p ^ j) ((p ^ starts r) d₀)) := by
    intro r j hj1 hj hcut
    rw [hpow_add] at hcut
    let idx : Fin L := ⟨(starts r + j) % L, Nat.mod_lt _ (cycleLen_pos p d₀)⟩
    have hrng : idx ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin S rfl]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hcut⟩
    rcases hrng with ⟨m, hm⟩
    have hval : (e m).val = (starts r + j) % L := congrArg Fin.val hm
    dsimp only [lens, starts] at hj hval
    by_cases hr : r.val + 1 < k
    · simp only [hr, ↓reduceDIte] at hj
      have hltL : (e r).val + j < L := by have := (e ⟨r.val + 1, hr⟩).isLt; omega
      rw [Nat.mod_eq_of_lt hltL] at hval
      have h1 : r < m := e.lt_iff_lt.mp (by change (e r).val < (e m).val; omega)
      have h2 : m < ⟨r.val + 1, hr⟩ :=
        e.lt_iff_lt.mp (by change (e m).val < (e ⟨r.val + 1, hr⟩).val; omega)
      have : r.val < m.val ∧ m.val < r.val + 1 := ⟨h1, h2⟩; omega
    · simp only [hr, ↓reduceDIte] at hj
      have hrmax : r = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; have := r.isLt; omega)
      have hm_le : (e m).val ≤ (e r).val :=
        e.monotone (by rw [hrmax]; simp [Fin.le_def]; have := m.isLt; omega)
      have hm_ge : (e ⟨0, hk_pos⟩).val ≤ (e m).val := e.monotone (by simp [Fin.le_def])
      by_cases hltL : (e r).val + j < L
      · rw [Nat.mod_eq_of_lt hltL] at hval; omega
      · have hlt2L : (e r).val + j < 2 * L := by
          have := (e r).isLt; have := (e ⟨0, hk_pos⟩).isLt; omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval
        have := (e r).isLt; omega
  have hmod_spec : ∀ (r : Fin k) (j : ℕ), j < lens r →
      (∃ hr : r.val + 1 < k, (starts r + j) % L = starts r + j ∧
        starts r ≤ starts r + j ∧ starts r + j < (e ⟨r.val + 1, hr⟩).val) ∨
      (r.val + 1 = k ∧
        ((starts r ≤ (starts r + j) % L ∧ (starts r + j) % L < L) ∨
         ((starts r + j) % L < (e ⟨0, hk_pos⟩).val))) := by
    intro r j hj
    dsimp only [lens, starts] at hj ⊢
    by_cases hr : r.val + 1 < k
    · simp only [hr, ↓reduceDIte] at hj
      have hltL : (e r).val + j < L := by have := (e ⟨r.val + 1, hr⟩).isLt; omega
      exact Or.inl ⟨hr, Nat.mod_eq_of_lt hltL, by omega, by omega⟩
    · simp only [hr, ↓reduceDIte] at hj
      right; refine ⟨by have := r.isLt; omega, ?_⟩
      by_cases hltL : (e r).val + j < L
      · left; rw [Nat.mod_eq_of_lt hltL]; omega
      · right
        have hlt2L : (e r).val + j < 2 * L := by
          have := (e r).isLt; have := (e ⟨0, hk_pos⟩).isLt; omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hlt_disj : ∀ (r₁ r₂ : Fin k) (j₁ j₂ : ℕ), r₁ < r₂ → j₁ < lens r₁ →
      j₂ < lens r₂ → (starts r₁ + j₁) % L ≠ (starts r₂ + j₂) % L := by
    intro r₁ r₂ j₁ j₂ hlt hj₁ hj₂ hmod_eq
    have hr1 : r₁.val + 1 < k := by have := r₂.isLt; have : r₁.val < r₂.val := hlt; omega
    rcases (hmod_spec r₁ j₁ hj₁).resolve_right (by omega) with ⟨_, hm1, hge1, hlt1⟩
    have hle_next : (e ⟨r₁.val + 1, hr1⟩).val ≤ (e r₂).val :=
      e.monotone (by simp [Fin.le_def]; have : r₁.val < r₂.val := hlt; omega)
    rcases hmod_spec r₂ j₂ hj₂ with ⟨_, hm2, hge2, _⟩ | ⟨_, h2 | h2⟩
    · dsimp only [starts] at hm1 hge1 hlt1 hm2 hge2 hmod_eq; omega
    · dsimp only [starts] at hm1 hge1 hlt1 h2 hmod_eq; omega
    · have h0 : (e ⟨0, hk_pos⟩).val ≤ (e r₁).val := e.monotone (by simp [Fin.le_def])
      dsimp only [starts] at hm1 hge1 hlt1 h2 hmod_eq; omega
  have hinj : ∀ r₁ r₂ j₁ j₂, j₁ < lens r₁ → j₂ < lens r₂ →
      (p ^ j₁) ((p ^ starts r₁) d₀) = (p ^ j₂) ((p ^ starts r₂) d₀) →
      r₁ = r₂ ∧ j₁ = j₂ := fun r₁ r₂ j₁ j₂ hj₁ hj₂ heq ↦ by
    rw [hpow_add, hpow_add] at heq
    have hmod_eq : (starts r₁ + j₁) % L = (starts r₂ + j₂) % L :=
      congrArg Fin.val (@pow_injOn_fin_cycleLen _ _ p d₀
        ⟨_, Nat.mod_lt _ (cycleLen_pos p d₀)⟩ ⟨_, Nat.mod_lt _ (cycleLen_pos p d₀)⟩ heq)
    have hr_eq : r₁ = r₂ := by
      rcases lt_trichotomy r₁ r₂ with hlt | heqr | hgt
      · exact False.elim (hlt_disj r₁ r₂ j₁ j₂ hlt hj₁ hj₂ hmod_eq)
      · exact heqr
      · exact False.elim (hlt_disj r₂ r₁ j₂ j₁ hgt hj₂ hj₁ hmod_eq.symm)
    subst hr_eq; refine ⟨rfl, ?_⟩
    have hle : lens r₁ ≤ L := hsum ▸ Finset.single_le_sum
      (f := lens) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r₁)
    have hlt1 : starts r₁ + j₁ < 2 * L := by have := hstarts_lt r₁; omega
    have hlt2 : starts r₁ + j₂ < 2 * L := by have := hstarts_lt r₁; omega
    have hstep_mod : ∀ a, a < 2 * L → a % L = if a < L then a else a - L := fun a ha ↦ by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hstep_mod _ hlt1, hstep_mod _ hlt2] at hmod_eq; split_ifs at hmod_eq <;> omega
  have hcov : ∀ i : Fin L, ∃ (r : Fin k) (j : ℕ), j < lens r ∧
      (p ^ j) ((p ^ starts r) d₀) = (p ^ i.val) d₀ := fun i ↦ by
    by_cases hlt0 : i.val < (e ⟨0, hk_pos⟩).val
    · refine ⟨⟨k - 1, by omega⟩, L - (e ⟨k - 1, by omega⟩).val + i.val, ?_, ?_⟩
      · dsimp only [lens]; simp only [show ¬ (k - 1 + 1 < k) by omega, ↓reduceDIte]; omega
      · rw [hpow_add]; dsimp only [starts]
        have hltL := (e ⟨k - 1, by omega⟩).isLt
        have hadd : (e ⟨k - 1, by omega⟩).val + (L - (e ⟨k - 1, by omega⟩).val + i.val) =
            L + i.val := by omega
        rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
    · let T := Finset.univ.filter (fun r : Fin k ↦ (e r).val ≤ i.val)
      have hTne : T.Nonempty :=
        ⟨⟨0, hk_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
      let r := T.max' hTne
      have hr_le : (e r).val ≤ i.val := (Finset.mem_filter.mp (T.max'_mem hTne)).2
      refine ⟨r, i.val - (e r).val, ?_, ?_⟩
      · dsimp only [lens]; split_ifs with hr
        · have hnot : ⟨r.val + 1, hr⟩ ∉ T := fun h ↦ by
            have hle := T.le_max' ⟨r.val + 1, hr⟩ h; change r.val + 1 ≤ r.val at hle; omega
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot; omega
        · have := i.isLt; omega
      · rw [hpow_add]; dsimp only [starts]
        rw [show (e r).val + (i.val - (e r).val) = i.val by omega, Nat.mod_eq_of_lt i.isLt]
  exact ⟨starts, lens, hstarts_lt, hlen_pos, hsum, hnot_cut, hinj, hcov⟩

end CycleCutPartition

section NoInteriorSelfGluing

/-- Auxiliary structure for an interior bubble whose exterior face `fExt` is a subarc of a face of
a larger reduced diagram, allowing at most one attachment vertex `vertOf M (M.φ xBad)` to have
degree `1` and at most one dart `xBad ∈ fExt` where the exterior relator walk jumps. -/
private structure InteriorBubble (P : GraphicalPresentation S) where
  M : CombMap
  hiso : IsEmpty M.Iso
  hconn : M.numComps = 1
  hpl : M.eulerChar = 2
  fExt : Quotient (orbitSetoid M.φ)
  lbl : M.Dart → S × Bool
  lbl_α : ∀ d, lbl (M.α d) = flipLetter (lbl d)
  rel : ∀ f : Quotient (orbitSetoid M.φ), f ≠ fExt → P.Rel
  vMap : ∀ f (hf : f ≠ fExt) (d : M.Dart), faceOf M d = f → P.V (rel f hf)
  vMap_adj : ∀ f (hf : f ≠ fExt) (d : M.Dart) (hd : faceOf M d = f),
    P.adj (rel f hf) (vMap f hf d hd) (vMap f hf (M.φ d) ((faceOf_φ M d).trans hd))
  vMap_lbl : ∀ f (hf : f ≠ fExt) (d : M.Dart) (hd : faceOf M d = f),
    P.lbl (rel f hf) (vMap f hf d hd) (vMap f hf (M.φ d) ((faceOf_φ M d).trans hd)) = lbl d
  hnb : ∀ d : M.Dart, faceOf M d ≠ fExt → lbl (M.φ d) ≠ flipLetter (lbl d)
  hnm : ∀ (d : M.Dart) (hf₁ : faceOf M d ≠ fExt) (hf₂ : faceOf M (M.α d) ≠ fExt),
    faceOf M d ≠ faceOf M (M.α d) →
    ∀ (hr : rel _ hf₁ = rel _ hf₂) (τ : P.Deck (rel _ hf₁)),
      hr ▸ vMap _ hf₂ (M.α d) rfl ≠
        P.act (rel _ hf₁) τ (vMap _ hf₁ (M.φ d) (faceOf_φ M d))
  xBad : M.Dart
  hxBad_mem : faceOf M xBad = fExt
  hdeg : ∀ d : M.Dart, vertOf M d ≠ vertOf M (M.φ xBad) → M.σ d ≠ d
  rExt : P.Rel
  vExt : ∀ d : M.Dart, faceOf M d = fExt → P.V rExt
  vExtEnd : P.V rExt
  vExt_adj : ∀ (d : M.Dart) (hd : faceOf M d = fExt),
    P.adj rExt (vExt d hd)
      (if d = xBad then vExtEnd else vExt (M.φ d) ((faceOf_φ M d).trans hd))
  vExt_lbl : ∀ (d : M.Dart) (hd : faceOf M d = fExt),
    P.lbl rExt (vExt d hd)
      (if d = xBad then vExtEnd else vExt (M.φ d) ((faceOf_φ M d).trans hd)) = lbl d
  hnb_ext : ∀ d : M.Dart, faceOf M d = fExt → d ≠ xBad → lbl (M.φ d) ≠ flipLetter (lbl d)
  hnm_ext : ∀ (d : M.Dart) (hf₁ : faceOf M d ≠ fExt) (hf₂ : faceOf M (M.α d) = fExt)
    (hr : rel _ hf₁ = rExt) (τ : P.Deck (rel _ hf₁)),
      hr ▸ vExt (M.α d) hf₂ ≠ P.act (rel _ hf₁) τ (vMap _ hf₁ (M.φ d) (faceOf_φ M d))

/-- Proof-irrelevant congruence for a dependent dart-to-vertex map. -/
private lemma dep_dart_congr {α β : Type*} {p : α → Prop} (F : ∀ x : α, p x → β)
    {x y : α} (hxy : x = y) (hx : p x) (hy : p y) : F x hx = F y hy := by
  subst hxy; rfl

/-- Darts in the same `M.φ`-cycle lie in the same connected component of `M`. -/
private lemma comp_of_sameCycle_φ' (M : CombMap) {x y : M.Dart} (h : M.φ.SameCycle x y) :
    M.compSetoid.r x y := by
  rcases (sameCycle_iff_exists_nat_pow M.φ x y).mp h with ⟨k, rfl⟩
  clear h
  induction k with
  | zero => exact Relation.EqvGen.refl _
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, CombMap.φ_apply]
    exact Relation.EqvGen.trans _ _ _ ih
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
        (Relation.EqvGen.rel _ _ (Or.inr rfl)))

/-- Reversing a reduced walk yields a reduced walk. -/
private lemma isReducedWalk_walkRev {V : Type*} {L : ℕ} {p : Fin (L + 1) → V}
    (hp : IsReducedWalk p) : IsReducedWalk (walkRev p) := by
  intro i hi heq
  have h1 := hp (L - i - 2) (by omega)
  apply h1
  have ha : (⟨L - i, by omega⟩ : Fin (L + 1)) = ⟨L - i - 2 + 2, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have hb : (⟨L - (i + 2), by omega⟩ : Fin (L + 1)) = ⟨L - i - 2, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  simp only [walkRev_apply, ha, hb] at heq
  exact heq.symm

/-- Along a degree-`2` interior chain of length `L`, opposite darts run in reverse along a single
face `f'`. -/
private lemma pure_arc_opp_steps (M : CombMap) (a : M.Dart) (L : ℕ)
    (hσ : ∀ j : ℕ, 1 ≤ j → j < L →
      M.σ (M.α ((M.φ ^ (j - 1)) a)) ≠ M.α ((M.φ ^ (j - 1)) a))
    (hdeg : ∀ j : ℕ, 1 ≤ j → j < L → vertDeg M (vertOf M ((M.φ ^ j) a)) = 2) :
    (∀ j : ℕ, j + 1 < L → M.φ (M.α ((M.φ ^ (j + 1)) a)) = M.α ((M.φ ^ j) a)) ∧
    (∀ k : ℕ, k < L →
      (M.φ ^ k) (M.α ((M.φ ^ (L - 1)) a)) = M.α ((M.φ ^ (L - 1 - k)) a)) ∧
    (∀ j : ℕ, j < L → faceOf M (M.α ((M.φ ^ j) a)) = faceOf M (M.α a)) := by
  have hstep : ∀ j : ℕ, j + 1 < L →
      M.φ (M.α ((M.φ ^ (j + 1)) a)) = M.α ((M.φ ^ j) a) := by
    intro j hj
    have hpow : (M.φ ^ (j + 1)) a = M.φ ((M.φ ^ j) a) := by rw [pow_succ', Equiv.Perm.mul_apply]
    rw [hpow]
    exact φ_α_φ_of_vertDeg_eq_two M ((M.φ ^ j) a) (hσ (j + 1) (by omega) hj)
      (by rw [← hpow]; exact hdeg (j + 1) (by omega) hj)
  have hpow_opp : ∀ k : ℕ, k < L →
      (M.φ ^ k) (M.α ((M.φ ^ (L - 1)) a)) = M.α ((M.φ ^ (L - 1 - k)) a) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega),
        show L - 1 - k = (L - 1 - (k + 1)) + 1 by omega]
      exact hstep (L - 1 - (k + 1)) (by omega)
  have hface : ∀ j : ℕ, j < L → faceOf M (M.α ((M.φ ^ j) a)) = faceOf M (M.α a) := by
    intro j; induction j with
    | zero => intro _; rfl
    | succ j ih => intro hj; rw [← ih (by omega), ← hstep j hj, faceOf_φ]
  exact ⟨hstep, hpow_opp, hface⟩

/-- In a connected map `M`, if `f` is a face whose darts all have `vertDeg = 2`, then `M.α` swaps
`f` with `faceOf M (M.α d₀)` and every dart of `M` lies in one of those two faces. -/
private lemma all_deg_two_two_faces (M : CombMap) (hiso : IsEmpty M.Iso)
    (hconn : M.numComps = 1) (d₀ : M.Dart)
    (hdeg : ∀ x : M.Dart, faceOf M x = faceOf M d₀ → vertDeg M (vertOf M x) = 2)
    (hσ : ∀ x : M.Dart, faceOf M x = faceOf M d₀ → M.σ (M.α x) ≠ M.α x) :
    (∀ y : M.Dart, faceOf M y = faceOf M (M.α d₀) → faceOf M (M.α y) = faceOf M d₀) ∧
    (∀ z : M.Dart, faceOf M z = faceOf M d₀ ∨ faceOf M z = faceOf M (M.α d₀)) := by
  have hopp : ∀ x : M.Dart, faceOf M x = faceOf M d₀ →
      faceOf M (M.α x) = faceOf M (M.α d₀) := by
    intro x hx
    rcases (sameCycle_iff_exists_nat_pow M.φ d₀ x).mp ((faceOf_eq_iff M d₀ x).mp hx.symm) with
      ⟨k, rfl⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk := faceOf_pow_φ M k d₀
      rw [pow_succ', Equiv.Perm.mul_apply,
        faceOf_α_φ_of_vertDeg_eq_two M _ (hσ _ hk) (hdeg _ ((faceOf_φ M _).trans hk))]
      exact ih hk
  have hα_of_f' : ∀ y : M.Dart, faceOf M y = faceOf M (M.α d₀) →
      faceOf M (M.α y) = faceOf M d₀ := by
    intro y hy
    rcases (sameCycle_iff_exists_nat_pow M.φ (M.α d₀) y).mp
        ((faceOf_eq_iff M (M.α d₀) y).mp hy.symm) with ⟨k, rfl⟩
    induction k with
    | zero => rw [pow_zero, Equiv.Perm.coe_one, id_eq, M.α_involution]
    | succ k ih =>
      set u := M.α ((M.φ ^ k) (M.α d₀))
      have hu : faceOf M u = faceOf M d₀ := ih (faceOf_pow_φ M k (M.α d₀))
      have hφ_inv : M.φ (M.φ⁻¹ u) = u := M.φ.apply_symm_apply u
      have hu_prev : faceOf M (M.φ⁻¹ u) = faceOf M d₀ := by
        rw [← faceOf_φ M (M.φ⁻¹ u), hφ_inv]; exact hu
      have hstep := φ_α_φ_of_vertDeg_eq_two M (M.φ⁻¹ u) (hσ _ hu_prev)
        (by rw [hφ_inv]; exact hdeg u hu)
      rw [hφ_inv] at hstep
      rw [pow_succ', Equiv.Perm.mul_apply, ← M.α_involution ((M.φ ^ k) (M.α d₀)), hstep,
        M.α_involution]
      exact hu_prev
  have hclosed : ∀ a b : M.Dart, Relation.EqvGen (fun u v ↦ M.α u = v ∨ M.σ u = v) a b →
      ((faceOf M a = faceOf M d₀ ∨ faceOf M a = faceOf M (M.α d₀)) ↔
       (faceOf M b = faceOf M d₀ ∨ faceOf M b = faceOf M (M.α d₀))) := by
    intro a b hr
    induction hr with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · constructor <;> rintro (h | h)
        · exact Or.inr (hopp u h)
        · exact Or.inl (hα_of_f' u h)
        · exact Or.inr (by rw [← M.α_involution u]; exact hopp _ h)
        · exact Or.inl (by rw [← M.α_involution u]; exact hα_of_f' _ h)
      · constructor
        · rintro (h | h)
          · have hφ_inv : M.φ (M.φ⁻¹ u) = u := M.φ.apply_symm_apply u
            have hp : faceOf M (M.φ⁻¹ u) = faceOf M d₀ := by
              rw [← faceOf_φ M (M.φ⁻¹ u), hφ_inv]; exact h
            have hstep := φ_α_φ_of_vertDeg_eq_two M (M.φ⁻¹ u) (hσ _ hp)
              (by rw [hφ_inv]; exact hdeg u h)
            rw [hφ_inv, CombMap.φ_apply, M.α_involution] at hstep
            exact Or.inr (hstep.symm ▸ hopp _ hp)
          · have hφ : M.σ u = M.φ (M.α u) := by rw [CombMap.φ_apply, M.α_involution]
            exact Or.inl (by rw [hφ, faceOf_φ]; exact hα_of_f' u h)
        · rintro (h | h)
          · have hαu : faceOf M (M.α u) = faceOf M d₀ := by
              rw [← faceOf_φ M (M.α u), CombMap.φ_apply, M.α_involution]; exact h
            exact Or.inr (by rw [← M.α_involution u]; exact hopp _ hαu)
          · have hαv : faceOf M (M.α (M.σ u)) = faceOf M d₀ := hα_of_f' _ h
            have hφ1 : M.φ (M.α (M.σ u)) = M.σ (M.σ u) := by
              rw [CombMap.φ_apply, M.α_involution]
            have hstep := φ_α_φ_of_vertDeg_eq_two M (M.α (M.σ u)) (hσ _ hαv)
              (hdeg _ ((faceOf_φ M _).trans hαv))
            rw [CombMap.φ_apply, M.α_involution, CombMap.φ_apply, M.α_involution] at hstep
            have hσ2 : M.σ (M.σ u) = u := M.σ.injective hstep
            exact Or.inl (hσ2 ▸ ((faceOf_φ M _).symm.trans (by rw [hφ1])).symm.trans hαv)
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact ⟨hα_of_f', fun z ↦
    (hclosed d₀ z (compSetoid_all M hiso hconn d₀ z)).mp (Or.inl rfl)⟩

/-- Helper: small-cancellation bound for a reduced arc against an opposite reduced walk running
in reverse with no deck match on the initial edge. -/
private lemma arc_small_canc_generic {r₁ r₂ : P.Rel} {L : ℕ} (hL : 1 ≤ L)
    (p₁ : Fin (L + 1) → P.V r₁) (p₂ : Fin (L + 1) → P.V r₂)
    (hw₁ : IsGraphWalk (P.adj r₁) p₁) (hw₂ : IsGraphWalk (P.adj r₂) p₂)
    (hr₁ : IsReducedWalk p₁) (hr₂ : IsReducedWalk p₂)
    (hlbl : ∀ k : Fin L, P.lbl r₂ (p₂ k.castSucc) (p₂ k.succ) =
      flipLetter (P.lbl r₁ (p₁ (⟨L - 1 - k.val, by omega⟩ : Fin L).castSucc)
        (p₁ (⟨L - 1 - k.val, by omega⟩ : Fin L).succ)))
    (hno_match : ∀ (hr : r₁ = r₂) (τ : P.Deck r₁),
      hr ▸ p₂ ⟨L - 1, by omega⟩ ≠ P.act r₁ τ (p₁ ⟨1, by omega⟩)) :
    P.smallCancFactor * L < P.girth r₁ := by
  let q₂ := walkRev p₂
  have hqw : IsGraphWalk (P.adj r₂) q₂ := isGraphWalk_walkRev (P.symm r₂) hw₂
  have hqr : IsReducedWalk q₂ := isReducedWalk_walkRev hr₂
  have hword : walkWord (P.lbl r₁) p₁ = walkWord (P.lbl r₂) q₂ := by
    rw [walkWord_walkRev (P.lbl_symm r₂) hw₂]
    refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
    have hi : i < L := by simpa using h1
    simp only [walkWord_def, invWord_def, List.getElem_map, List.getElem_reverse,
      List.getElem_finRange, List.length_map, List.length_finRange, Fin.cast_mk]
    have hstep := hlbl ⟨L - 1 - i, by omega⟩
    have h1' : (⟨L - 1 - (L - 1 - i), by omega⟩ : Fin L) = ⟨i, hi⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [h1'] at hstep; rw [hstep, flipLetter_flipLetter]
  rcases P.smallCanc r₁ r₂ L p₁ q₂ hw₁ hqw hr₁ hqr hword with ⟨hr, τ, hmatch⟩ | hlt
  · exfalso
    have h0 : q₂ 0 = p₂ (Fin.last L) := by simp [q₂, walkRev_apply, Fin.last]
    rw [h0] at hmatch
    have ha1 : P.adj r₁ (p₁ 0) (p₁ ⟨1, by omega⟩) := hw₁ ⟨0, by omega⟩
    have ha2 : P.adj r₂ (p₂ ⟨L - 1, by omega⟩) (p₂ (Fin.last L)) := by
      have h := hw₂ ⟨L - 1, by omega⟩
      have hidx : (⟨L - 1, by omega⟩ : Fin L).succ = Fin.last L := Fin.ext (by simp; omega)
      rwa [hidx] at h
    have hl2 : P.lbl r₂ (p₂ ⟨L - 1, by omega⟩) (p₂ (Fin.last L)) =
        flipLetter (P.lbl r₁ (p₁ 0) (p₁ ⟨1, by omega⟩)) := by
      have h := hlbl ⟨L - 1, by omega⟩
      have h1' : (⟨L - 1, by omega⟩ : Fin L).succ = Fin.last L := Fin.ext (by simp; omega)
      have h2' : (⟨L - 1 - (L - 1), by omega⟩ : Fin L).castSucc = 0 := Fin.ext (by simp)
      have h3' : (⟨L - 1 - (L - 1), by omega⟩ : Fin L).succ = ⟨1, by omega⟩ :=
        Fin.ext (by simp)
      rwa [h1', h2', h3'] at h
    exact hno_match hr τ (ThetaDiagram.folded_edge_match hr τ ha1 rfl ha2 hl2 hmatch)
  · exact lt_of_lt_of_le hlt (min_le_left _ _)

/-- Helper: transport a deck-match equality across an equality of face indices. -/
private lemma rel_match_transport {M : CombMap} {fExt : Quotient (orbitSetoid M.φ)}
    {rel : ∀ f : Quotient (orbitSetoid M.φ), f ≠ fExt → P.Rel}
    {vMap : ∀ f (hf : f ≠ fExt) (d : M.Dart), faceOf M d = f → P.V (rel f hf)}
    {f₁ f₂ : Quotient (orbitSetoid M.φ)} (hf_eq : f₁ = f₂)
    (hf₁ : f₁ ≠ fExt) (hf₂ : f₂ ≠ fExt)
    {r : P.Rel} {v : P.V r} (d : M.Dart) (hd₁ : faceOf M d = f₁) (hd₂ : faceOf M d = f₂)
    (hr : rel f₁ hf₁ = r) (τ : P.Deck (rel f₁ hf₁))
    (h : hr ▸ v = P.act (rel f₁ hf₁) τ (vMap f₁ hf₁ d hd₁)) :
    ∃ (hr' : rel f₂ hf₂ = r) (τ' : P.Deck (rel f₂ hf₂)),
      hr' ▸ v = P.act (rel f₂ hf₂) τ' (vMap f₂ hf₂ d hd₂) := by
  subst hf_eq; exact ⟨hr, τ, h⟩

/-- Helper: walk induced by an interior face of an `InteriorBubble`. -/
private lemma bubble_face_walk (B : InteriorBubble P) (f : Quotient (orbitSetoid B.M.φ))
    (hf : f ≠ B.fExt) (a : B.M.Dart) (ha : faceOf B.M a = f) (L : ℕ) :
    let p : Fin (L + 1) → P.V (B.rel f hf) :=
      fun t ↦ B.vMap f hf ((B.M.φ ^ t.val) a) ((faceOf_pow_φ B.M t.val a).trans ha)
    IsGraphWalk (P.adj (B.rel f hf)) p ∧
    (∀ i : Fin L, P.lbl (B.rel f hf) (p i.castSucc) (p i.succ) = B.lbl ((B.M.φ ^ i.val) a)) ∧
    IsReducedWalk p := by
  intro p
  have hnext : ∀ i : Fin L,
      B.vMap f hf (B.M.φ ((B.M.φ ^ i.val) a))
        ((faceOf_φ B.M _).trans ((faceOf_pow_φ B.M i.val a).trans ha)) = p i.succ := fun i ↦
    dep_dart_congr (B.vMap f hf) (by rw [← Equiv.Perm.mul_apply, ← pow_succ']; rfl) _ _
  have hw : IsGraphWalk (P.adj (B.rel f hf)) p := fun i ↦ by
    rw [← hnext i]; exact B.vMap_adj f hf _ _
  have hlbl : ∀ i : Fin L, P.lbl (B.rel f hf) (p i.castSucc) (p i.succ) =
      B.lbl ((B.M.φ ^ i.val) a) := fun i ↦ by
    rw [← hnext i]; exact B.vMap_lbl f hf _ _
  have hr : IsReducedWalk p := by
    rw [P.isReducedWalk_iff_isReducedWord hw, isReducedWord_def]
    intro i hi
    have hi' : i + 1 < L := by simpa [walkWord_length] using hi
    simp only [walkWord_def, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    rw [hlbl ⟨i + 1, hi'⟩, hlbl ⟨i, by omega⟩, pow_succ', Equiv.Perm.mul_apply]
    exact B.hnb ((B.M.φ ^ i) a) (by rw [faceOf_pow_φ, ha]; exact hf)
  exact ⟨hw, hlbl, hr⟩

/-- `M.σ.SameCycle` descends to `(M.deleteEdge d).σ.SameCycle`. -/
private lemma deleteEdge_σ_sameCycle (M : CombMap) (d : M.Dart) (x y : (M.deleteEdge d).Dart)
    (h : M.σ.SameCycle x.val.val y.val.val) : (M.deleteEdge d).σ.SameCycle x y := by
  let ad : {w : M.Dart // w ≠ d} := ⟨M.α d, M.α_no_fix d⟩
  let e : (M.deleteEdge d).Dart ≃ {z : {w : M.Dart // w ≠ d} // z ≠ ad} :=
    Equiv.subtypeEquivRight fun _ ↦
      ⟨fun h heq ↦ h (congrArg Subtype.val heq), fun h heq ↦ h (Subtype.ext heq)⟩
  have h1 : (puncturePerm (puncturePerm M.σ d) ad).SameCycle (e x) (e y) := by
    rw [sameCycle_puncturePerm_iff, sameCycle_puncturePerm_iff]; exact h
  rcases (sameCycle_iff_exists_nat_pow _ (e x) (e y)).mp h1 with ⟨k, hk⟩
  refine (sameCycle_iff_exists_nat_pow _ x y).mpr ⟨k, ?_⟩
  have hpow : ∀ n, e (((M.deleteEdge d).σ ^ n) x) =
      ((puncturePerm (puncturePerm M.σ d) ad) ^ n) (e x) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]; rfl
  exact e.injective ((hpow k).trans hk)

/-- Deleting a self-glued edge `d₀` splits a connected planar map into two components covered by
`M.φ d₀` and `M.φ (M.α d₀)`. -/
private lemma deleteEdge_sameFace_two_comps (M : CombMap) (hiso : IsEmpty M.Iso)
    (hconn : M.numComps = 1) (hpl : M.eulerChar = 2) (d₀ : M.Dart)
    (hsc : M.φ.SameCycle d₀ (M.α d₀)) (hσ_d₀ : M.σ d₀ ≠ d₀)
    (hσ_ad₀ : M.σ (M.α d₀) ≠ M.α d₀) :
    let M₁ := M.deleteEdge d₀
    ∃ (hφ1 : M.φ d₀ ≠ d₀ ∧ M.φ d₀ ≠ M.α d₀)
      (hφ2 : M.φ (M.α d₀) ≠ d₀ ∧ M.φ (M.α d₀) ≠ M.α d₀),
      IsEmpty M₁.Iso ∧ M₁.numComps = 2 ∧ M₁.eulerChar = 4 ∧
      (∀ x y : M₁.Dart, M.σ.SameCycle x.val.val y.val.val → M₁.compSetoid.r x y) ∧
      (∀ x : M₁.Dart, M₁.compSetoid.r x ⟨⟨M.φ d₀, hφ1.1⟩, hφ1.2⟩ ∨
        M₁.compSetoid.r x ⟨⟨M.φ (M.α d₀), hφ2.1⟩, hφ2.2⟩) ∧
      ¬ M₁.compSetoid.r ⟨⟨M.φ d₀, hφ1.1⟩, hφ1.2⟩
          ⟨⟨M.φ (M.α d₀), hφ2.1⟩, hφ2.2⟩ := by
  intro M₁
  have hφ_ne : ∀ x : M.Dart, M.φ.SameCycle x (M.α x) → M.φ x ≠ x := fun x hscx hfix ↦ by
    rcases (sameCycle_iff_exists_nat_pow M.φ x (M.α x)).mp hscx with ⟨k, hk⟩
    have hpow : ∀ n : ℕ, (M.φ ^ n) x = x := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
    exact M.α_no_fix x (hk.symm.trans (hpow k))
  have hφ1 : M.φ d₀ ≠ d₀ ∧ M.φ d₀ ≠ M.α d₀ :=
    ⟨hφ_ne d₀ hsc, fun h ↦ hσ_ad₀ (by rwa [CombMap.φ_apply] at h)⟩
  have hφ2 : M.φ (M.α d₀) ≠ d₀ ∧ M.φ (M.α d₀) ≠ M.α d₀ :=
    ⟨fun h ↦ hσ_d₀ (by rwa [CombMap.φ_apply, M.α_involution] at h),
     hφ_ne (M.α d₀) (by rw [M.α_involution]; exact hsc.symm)⟩
  have hiso₁ : IsEmpty M₁.Iso := deleteEdge_isEmpty_iso M d₀ hiso hσ_d₀ hσ_ad₀
    (fun ⟨h1, _⟩ ↦ hφ1.1 (by rw [CombMap.φ_apply]; exact h1))
  have hdel := M.planar_deleteEdge_sameFace d₀ (by rw [hpl, hconn]; norm_num) hsc
  have h2c : M₁.numComps = 2 := by change (M.deleteEdge d₀).numComps = 2; rw [hdel.1, hconn]
  have hχ₁ : M₁.eulerChar = 4 := by
    change (M.deleteEdge d₀).eulerChar = 4; rw [hdel.2, hdel.1, hconn]; norm_num
  have hM₁_σ : ∀ x y : M₁.Dart, M.σ.SameCycle x.val.val y.val.val → M₁.compSetoid.r x y := by
    intro x y hsc_σ
    have hsc' := deleteEdge_σ_sameCycle M d₀ x y hsc_σ
    rcases (sameCycle_iff_exists_nat_pow M₁.σ x y).mp hsc' with ⟨k, rfl⟩
    clear hsc_σ hsc'
    induction k with
    | zero => exact Relation.EqvGen.refl _
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (Or.inr rfl))
  let p₁ : M₁.Dart := ⟨⟨M.φ d₀, hφ1.1⟩, hφ1.2⟩
  let p₂ : M₁.Dart := ⟨⟨M.φ (M.α d₀), hφ2.1⟩, hφ2.2⟩
  let Q : M.Dart → Prop := fun u ↦
    (u = d₀ ∨ u = M.α d₀) ∨ ∃ hu : u ≠ d₀ ∧ u ≠ M.α d₀,
      M₁.compSetoid.r ⟨⟨u, hu.1⟩, hu.2⟩ p₁ ∨
      M₁.compSetoid.r ⟨⟨u, hu.1⟩, hu.2⟩ p₂
  have hQ_tr : ∀ {u v : M.Dart} (hu : u ≠ d₀ ∧ u ≠ M.α d₀)
      (hv : v ≠ d₀ ∧ v ≠ M.α d₀),
      M₁.compSetoid.r ⟨⟨v, hv.1⟩, hv.2⟩ ⟨⟨u, hu.1⟩, hu.2⟩ → Q u → Q v := by
    intro u v hu hv hrel hqu
    rcases hqu with (h | h) | ⟨_, h | h⟩
    · exact False.elim (hu.1 h)
    · exact False.elim (hu.2 h)
    · exact Or.inr ⟨hv, Or.inl (Relation.EqvGen.trans _ _ _ hrel h)⟩
    · exact Or.inr ⟨hv, Or.inr (Relation.EqvGen.trans _ _ _ hrel h)⟩
  have hQ_step : ∀ u v : M.Dart, (M.α u = v ∨ M.σ u = v) → (Q u → Q v) := by
    intro u v huv hqu
    by_cases hv : v = d₀ ∨ v = M.α d₀
    · exact Or.inl hv
    · push Not at hv; rcases huv with rfl | rfl
      · exact hQ_tr ⟨fun h ↦ hv.2 (by rw [h]),
          fun h ↦ hv.1 (by rw [h, M.α_involution])⟩ hv
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))) hqu
      · by_cases hu : u = d₀ ∨ u = M.α d₀
        · rcases hu with hu1 | hu2
          · have heq : (⟨⟨M.σ u, hv.1⟩, hv.2⟩ : M₁.Dart) = p₂ :=
              Subtype.ext (Subtype.ext (show M.σ u = M.φ (M.α d₀) by
                rw [hu1, CombMap.φ_apply, M.α_involution]))
            exact Or.inr ⟨hv, Or.inr (heq ▸ Relation.EqvGen.refl p₂)⟩
          · have heq : (⟨⟨M.σ u, hv.1⟩, hv.2⟩ : M₁.Dart) = p₁ :=
              Subtype.ext (Subtype.ext (show M.σ u = M.φ d₀ by rw [hu2, CombMap.φ_apply]))
            exact Or.inr ⟨hv, Or.inl (heq ▸ Relation.EqvGen.refl p₁)⟩
        · push Not at hu
          exact hQ_tr hu hv (Relation.EqvGen.symm _ _ (hM₁_σ ⟨⟨u, hu.1⟩, hu.2⟩
            ⟨⟨M.σ u, hv.1⟩, hv.2⟩ ((sameCycle_iff_exists_nat_pow M.σ u _).mpr
              ⟨1, by rw [pow_one]⟩))) hqu
  have hQ_back : ∀ u v : M.Dart, (M.α u = v ∨ M.σ u = v) → (Q v → Q u) := by
    intro u v huv hqv
    by_cases hu : u = d₀ ∨ u = M.α d₀
    · exact Or.inl hu
    · push Not at hu; rcases huv with rfl | rfl
      · exact hQ_step (M.α u) u (Or.inl (M.α_involution u)) hqv
      · by_cases hv : M.σ u = d₀ ∨ M.σ u = M.α d₀
        · rcases hv with hv1 | hv2
          · refine Or.inr ⟨hu, Or.inr (hM₁_σ _ p₂ ?_)⟩
            have h1 : M.σ.SameCycle u (M.σ (M.σ u)) :=
              (sameCycle_iff_exists_nat_pow M.σ u _).mpr ⟨2, by rw [pow_succ', pow_one]; rfl⟩
            rwa [hv1, ← M.α_involution d₀, ← CombMap.φ_apply] at h1
          · refine Or.inr ⟨hu, Or.inl (hM₁_σ _ p₁ ?_)⟩
            have h1 : M.σ.SameCycle u (M.σ (M.σ u)) :=
              (sameCycle_iff_exists_nat_pow M.σ u _).mpr ⟨2, by rw [pow_succ', pow_one]; rfl⟩
            rwa [hv2, ← CombMap.φ_apply] at h1
        · push Not at hv
          exact hQ_tr hv hu (hM₁_σ ⟨⟨u, hu.1⟩, hu.2⟩ ⟨⟨M.σ u, hv.1⟩, hv.2⟩
            ((sameCycle_iff_exists_nat_pow M.σ u _).mpr ⟨1, by rw [pow_one]⟩)) hqv
  have hQ_inv : ∀ a b : M.Dart, Relation.EqvGen (fun u v ↦ M.α u = v ∨ M.σ u = v) a b →
      (Q a ↔ Q b) := fun a b hr ↦ by
    induction hr with
    | rel u v huv => exact ⟨hQ_step u v huv, hQ_back u v huv⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hcover : ∀ x : M₁.Dart,
      M₁.compSetoid.r x p₁ ∨ M₁.compSetoid.r x p₂ := fun x ↦ by
    have hx := (hQ_inv d₀ x.val.val (compSetoid_all M hiso hconn d₀ x.val.val)).mp (Or.inl
        (Or.inl rfl))
    rcases hx with (h | h) | ⟨_, h⟩
    · exact False.elim (x.val.property h)
    · exact False.elim (x.property h)
    · exact h
  have hsep : ¬ M₁.compSetoid.r p₁ p₂ := fun hsame ↦ by
    have htop1 : ∀ z : M₁.Dart, M₁.compSetoid.r z p₁ := fun z ↦
      (hcover z).elim id fun h ↦ Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hsame)
    have hle1 : Nat.card (Quotient M₁.compSetoid) ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr
        ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound
          (Relation.EqvGen.trans _ _ _ (htop1 x) (Relation.EqvGen.symm _ _ (htop1 y)))⟩
    have hi0 : Fintype.card M₁.Iso = 0 := @Fintype.card_eq_zero _ _ hiso₁
    have : M₁.numComps = Nat.card (Quotient M₁.compSetoid) + Fintype.card M₁.Iso := rfl
    omega
  exact ⟨hφ1, hφ2, hiso₁, h2c, hχ₁, hM₁_σ, hcover, hsep⟩

/-- Deleting a self-glued interior edge `d₀` splits a connected planar map into two planar
components, yielding a strictly smaller `InteriorBubble` on the component away from `fExt`. -/
private lemma shrink_interiorBubble (M : CombMap) (hiso : IsEmpty M.Iso) (hconn : M.numComps = 1)
    (hpl : M.eulerChar = 2) (fExt : Quotient (orbitSetoid M.φ))
    (lbl : M.Dart → S × Bool) (lbl_α : ∀ d, lbl (M.α d) = flipLetter (lbl d))
    (rel : ∀ f : Quotient (orbitSetoid M.φ), f ≠ fExt → P.Rel)
    (vMap : ∀ f (hf : f ≠ fExt) (d : M.Dart), faceOf M d = f → P.V (rel f hf))
    (vMap_adj : ∀ f (hf : f ≠ fExt) (d : M.Dart) (hd : faceOf M d = f),
      P.adj (rel f hf) (vMap f hf d hd) (vMap f hf (M.φ d) ((faceOf_φ M d).trans hd)))
    (vMap_lbl : ∀ f (hf : f ≠ fExt) (d : M.Dart) (hd : faceOf M d = f),
      P.lbl (rel f hf) (vMap f hf d hd) (vMap f hf (M.φ d) ((faceOf_φ M d).trans hd)) = lbl d)
    (hnb : ∀ d : M.Dart, faceOf M d ≠ fExt → lbl (M.φ d) ≠ flipLetter (lbl d))
    (hnm : ∀ (d : M.Dart) (hf₁ : faceOf M d ≠ fExt) (hf₂ : faceOf M (M.α d) ≠ fExt),
      faceOf M d ≠ faceOf M (M.α d) →
      ∀ (hr : rel _ hf₁ = rel _ hf₂) (τ : P.Deck (rel _ hf₁)),
        hr ▸ vMap _ hf₂ (M.α d) rfl ≠
          P.act (rel _ hf₁) τ (vMap _ hf₁ (M.φ d) (faceOf_φ M d)))
    (dExt : M.Dart) (hdExt : faceOf M dExt = fExt) (d₀ : M.Dart)
    (hf₀ : faceOf M d₀ ≠ fExt) (hself : faceOf M (M.α d₀) = faceOf M d₀) :
    ∃ B : InteriorBubble P, Fintype.card B.M.Dart < Fintype.card M.Dart := by
  classical
  have hσ_of_int : ∀ x : M.Dart, faceOf M x ≠ fExt → M.σ (M.α x) ≠ M.α x :=
    fun x hx hfix ↦ hnb x hx (by rw [CombMap.φ_apply, hfix, lbl_α])
  have hsc : M.φ.SameCycle d₀ (M.α d₀) := (faceOf_eq_iff M d₀ (M.α d₀)).mp hself.symm
  have hσ_ad₀ : M.σ (M.α d₀) ≠ M.α d₀ := hσ_of_int d₀ hf₀
  have hσ_d₀ : M.σ d₀ ≠ d₀ := by
    have h1 := hσ_of_int (M.α d₀) (hself.symm ▸ hf₀); rwa [M.α_involution] at h1
  obtain ⟨hφ1, hφ2, hiso₁, h2c, hχ₁, hM₁_σ, hcover, hsep⟩ :=
    deleteEdge_sameFace_two_comps M hiso hconn hpl d₀ hsc hσ_d₀ hσ_ad₀
  set M₁ := M.deleteEdge d₀
  have hdExt_ne : dExt ≠ d₀ ∧ dExt ≠ M.α d₀ :=
    ⟨fun h ↦ hf₀ (by rw [← h]; exact hdExt),
     fun h ↦ hf₀ (hself.symm.trans (by rw [← h]; exact hdExt))⟩
  let dExt₁ : M₁.Dart := ⟨⟨dExt, hdExt_ne.1⟩, hdExt_ne.2⟩
  have build_bubble : ∀ (e : M.Dart) (hfe : faceOf M e ≠ fExt)
      (hself_e : faceOf M (M.α e) = faceOf M e)
      (he_ne : M.φ e ≠ d₀ ∧ M.φ e ≠ M.α d₀)
      (hae_ne : M.φ (M.α e) ≠ d₀ ∧ M.φ (M.α e) ≠ M.α d₀)
      (he_set : e = d₀ ∨ e = M.α d₀)
      (hp_sep : ¬ M₁.compSetoid.r ⟨⟨M.φ e, he_ne.1⟩, he_ne.2⟩
          ⟨⟨M.φ (M.α e), hae_ne.1⟩, hae_ne.2⟩)
      (hExt_other : M₁.compSetoid.r dExt₁ ⟨⟨M.φ (M.α e), hae_ne.1⟩, hae_ne.2⟩),
      ∃ B : InteriorBubble P, Fintype.card B.M.Dart < Fintype.card M.Dart := by
    intro e hfe hself_e he_ne hae_ne he_set hp_sep hExt_other
    let q₀ : M₁.Dart := ⟨⟨M.φ e, he_ne.1⟩, he_ne.2⟩
    let q₁ : M₁.Dart := ⟨⟨M.φ (M.α e), hae_ne.1⟩, hae_ne.2⟩
    have hrc := M₁.restrictComp_eulerChar_of_two_comps hiso₁ h2c hχ₁ hp_sep
    set C := M₁.restrictComp q₀
    have hcard_lt : Fintype.card C.Dart < Fintype.card M.Dart := by
      have h1 : Fintype.card C.Dart ≤ Fintype.card M₁.Dart :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      have h2 : Fintype.card M₁.Dart + 2 = Fintype.card M.Dart := deleteEdge_card_dart M d₀
      omega
    have hαe_in : ∀ x : M.Dart, x ≠ d₀ ∧ x ≠ M.α d₀ ↔ x ≠ e ∧ x ≠ M.α e := by
      intro x; rcases he_set with rfl | rfl
      · exact Iff.rfl
      · rw [M.α_involution]; exact and_comm
    have hφe_ne : M.φ e ≠ e ∧ M.φ e ≠ M.α e := (hαe_in (M.φ e)).mp he_ne
    have hφae_ne : M.φ (M.α e) ≠ e ∧ M.φ (M.α e) ≠ M.α e :=
      (hαe_in (M.φ (M.α e))).mp hae_ne
    have hdel_φ_ne : ∀ x : M₁.Dart, M.φ x.val.val ≠ e → M.φ x.val.val ≠ M.α e →
        (M₁.φ x).val.val = M.φ x.val.val := fun x h1 h2 ↦ by
      rcases he_set with he | he
      · rw [he] at h1 h2; exact deleteEdge_φ_eq_of_ne M d₀ x h1 h2
      · rw [he, M.α_involution] at h2; rw [he] at h1
        exact deleteEdge_φ_eq_of_ne M d₀ x h2 h1
    have hdel_φ_ae : ∀ x : M₁.Dart, M.φ x.val.val = M.α e →
        (M₁.φ x).val.val = M.φ e := fun x h ↦ by
      rcases he_set with he | he
      · have hne1 : M.φ d₀ ≠ d₀ := by rw [← he]; exact hφe_ne.1
        rw [he] at h ⊢; exact deleteEdge_φ_of_eq_ad M d₀ x h hne1
      · rw [he, M.α_involution] at h; rw [he]
        exact deleteEdge_φ_of_eq_d M d₀ x h (by rw [he] at hφe_ne; exact hφe_ne.1)
    have hx_not_e : ∀ x : C.Dart, M.φ x.val.val.val ≠ e := fun x hx ↦ by
      have hαx : M.σ (M.α x.val.val.val) = e := by rwa [CombMap.φ_apply] at hx
      have hsc_q1 : M.σ.SameCycle (M.α x.val.val.val) q₁.val.val := by
        have h1 : M.σ.SameCycle (M.α x.val.val.val) (M.σ (M.σ (M.α x.val.val.val))) :=
          (sameCycle_iff_exists_nat_pow M.σ _ _).mpr ⟨2, by rw [pow_succ', pow_one]; rfl⟩
        rw [hαx, ← M.α_involution e, ← CombMap.φ_apply] at h1; exact h1
      exact hp_sep (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ x.property)
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel x.val (M₁.α x.val) (Or.inl rfl))
          (hM₁_σ (M₁.α x.val) q₁ hsc_q1)))
    have hx_not_ext : ∀ x : C.Dart, faceOf M x.val.val.val ≠ fExt := fun x hx ↦ by
      have hφ_pow : ∀ k : ℕ, ((M₁.φ ^ k) dExt₁).val.val = (M.φ ^ k) dExt := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]
          exact hdel_φ_ne _
            (fun h ↦ hfe (by rw [← h, faceOf_φ, ih, faceOf_pow_φ]; exact hdExt))
            (fun h ↦ hfe (hself_e.symm.trans
              (by rw [← h, faceOf_φ, ih, faceOf_pow_φ]; exact hdExt)))
      rcases (sameCycle_iff_exists_nat_pow M.φ dExt x.val.val.val).mp
          ((faceOf_eq_iff M dExt x.val.val.val).mp (hdExt.trans hx.symm)) with ⟨k, hk⟩
      have hsc_ext : M₁.φ.SameCycle x.val dExt₁ :=
        ((sameCycle_iff_exists_nat_pow M₁.φ dExt₁ x.val).mpr
          ⟨k, Subtype.ext (Subtype.ext ((hφ_pow k).trans hk))⟩).symm
      exact hp_sep (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ x.property)
        (Relation.EqvGen.trans _ _ _ (comp_of_sameCycle_φ' M₁ hsc_ext) hExt_other))
    let yVal := M.φ⁻¹ (M.α e)
    have hy_φ : M.φ yVal = M.α e := M.φ.apply_symm_apply (M.α e)
    have hy_ne : yVal ≠ d₀ ∧ yVal ≠ M.α d₀ := (hαe_in yVal).mpr
      ⟨fun h ↦ hφe_ne.2 (h ▸ hy_φ), fun h ↦ hφae_ne.2 (h ▸ hy_φ)⟩
    let y₁ : M₁.Dart := ⟨⟨yVal, hy_ne.1⟩, hy_ne.2⟩
    have hy_in : M₁.compSetoid.r y₁ q₀ := by
      have hαy : M.σ (M.α yVal) = M.α e := by rwa [← CombMap.φ_apply]
      have hsc_q0 : M.σ.SameCycle (M.α yVal) q₀.val.val := by
        have h1 : M.σ.SameCycle (M.α yVal) (M.σ (M.σ (M.α yVal))) :=
          (sameCycle_iff_exists_nat_pow M.σ _ _).mpr ⟨2, by rw [pow_succ', pow_one]; rfl⟩
        rwa [hαy, ← CombMap.φ_apply] at h1
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel y₁ (M₁.α y₁) (Or.inl rfl))
        (hM₁_σ (M₁.α y₁) q₀ hsc_q0)
    let xBad : C.Dart := ⟨y₁, hy_in⟩
    have hCxBad : (C.φ xBad).val = q₀ := Subtype.ext (Subtype.ext (hdel_φ_ae y₁ hy_φ))
    have hCφ_ne : ∀ x : C.Dart, x ≠ xBad → (C.φ x).val.val.val = M.φ x.val.val.val := fun x hx ↦
      hdel_φ_ne x.val (hx_not_e x) fun heq ↦
        hx (Subtype.ext (Subtype.ext (Subtype.ext (M.φ.injective (heq.trans hy_φ.symm)))))
    have hCφ_face : ∀ x : C.Dart, faceOf M (C.φ x).val.val.val = faceOf M x.val.val.val :=
        fun x ↦ by
      by_cases hx : x = xBad
      · subst hx; rw [hCxBad]
        have h1 : faceOf M yVal = faceOf M (M.α e) := by rw [← faceOf_φ M yVal, hy_φ]
        exact (faceOf_φ M e).trans (hself_e.symm.trans h1.symm)
      · rw [hCφ_ne x hx]; exact faceOf_φ M x.val.val.val
    have hCsc_imp : ∀ x y : C.Dart, C.φ.SameCycle x y →
        faceOf M x.val.val.val = faceOf M y.val.val.val :=
      fun x y hxy ↦ by
        rcases (sameCycle_iff_exists_nat_pow C.φ x y).mp hxy with ⟨k, rfl⟩
        clear hxy
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hCφ_face, ih]
    let fExtC := faceOf C xBad
    have hfExtC_iff : ∀ x : C.Dart, faceOf C x = fExtC ↔ faceOf M x.val.val.val = faceOf M e := by
      have hy_face : faceOf M yVal = faceOf M e := by
        rw [← faceOf_φ M yVal, hy_φ]; exact hself_e
      intro x; constructor
      · intro hx; exact (hCsc_imp x xBad ((faceOf_eq_iff C x xBad).mp hx)).trans hy_face
      · intro hx
        rcases (sameCycle_iff_exists_nat_pow M.φ x.val.val.val yVal).mp
            ((faceOf_eq_iff M x.val.val.val yVal).mp (hx.trans hy_face.symm)) with ⟨k, hk⟩
        have hex : ∃ n ≤ k, (C.φ ^ n) x = xBad := by
          induction k with
          | zero => exact ⟨0, le_rfl, Subtype.ext (Subtype.ext (Subtype.ext hk))⟩
          | succ k _ =>
            by_cases hhit : ∃ n ≤ k, (C.φ ^ n) x = xBad
            · rcases hhit with ⟨n, hn, hEq⟩; exact ⟨n, by omega, hEq⟩
            · have hpow : ∀ n ≤ k + 1, ((C.φ ^ n) x).val.val.val = (M.φ ^ n) x.val.val.val := by
                intro n; induction n with
                | zero => intro _; rfl
                | succ n ihn =>
                  intro hn
                  rw [pow_succ', Equiv.Perm.mul_apply,
                    hCφ_ne _ fun h ↦ hhit ⟨n, by omega, h⟩, ihn (by omega),
                    pow_succ', Equiv.Perm.mul_apply]
              exact ⟨k + 1, le_rfl,
                Subtype.ext (Subtype.ext (Subtype.ext ((hpow (k + 1) le_rfl).trans hk)))⟩
        rcases hex with ⟨n, _, hn⟩
        exact Quotient.sound ((sameCycle_iff_exists_nat_pow C.φ x xBad).mpr ⟨n, hn⟩)
    let projF : Quotient (orbitSetoid C.φ) → Quotient (orbitSetoid M.φ) :=
      Quotient.lift (fun x : C.Dart ↦ faceOf M x.val.val.val) hCsc_imp
    have hproj_ne : ∀ f, f ≠ fExtC → projF f ≠ fExt ∧ projF f ≠ faceOf M e :=
      fun f hf ↦ Quotient.inductionOn f
        (fun x hfx ↦ ⟨hx_not_ext x, fun heq ↦ hfx ((hfExtC_iff x).mpr heq)⟩) hf
    have hCdeg : ∀ x : C.Dart, vertOf C x ≠ vertOf C (C.φ xBad) → C.σ x ≠ x := by
      intro x hx hfix
      have hne_q0 : ¬ M.σ.SameCycle x.val.val.val (M.α e) := fun hsc_ae ↦ by
        have hsc_q0 : M.σ.SameCycle x.val.val.val q₀.val.val := hsc_ae.trans
          ((sameCycle_iff_exists_nat_pow M.σ (M.α e) _).mpr ⟨1, by rw [pow_one]; rfl⟩)
        have h1 : (M.deleteEdge d₀).σ.SameCycle x.val (C.φ xBad).val := by
          rw [hCxBad]; exact deleteEdge_σ_sameCycle M d₀ x.val q₀ hsc_q0
        rcases (sameCycle_iff_exists_nat_pow M₁.σ x.val (C.φ xBad).val).mp h1 with ⟨k, hk⟩
        have hpow : ∀ n : ℕ, ((C.σ ^ n) x).val = (M₁.σ ^ n) x.val := fun n ↦ by
          induction n with
          | zero => rfl
          | succ n ihn =>
            rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ihn]; rfl
        exact hx (Quotient.sound ((sameCycle_iff_exists_nat_pow C.σ x (C.φ xBad)).mpr
          ⟨k, Subtype.ext ((hpow k).trans hk)⟩))
      have hne_e : ¬ M.σ.SameCycle x.val.val.val e := fun hsc_e ↦
        hp_sep (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ x.property)
          (hM₁_σ x.val q₁ (hsc_e.trans ((sameCycle_iff_exists_nat_pow M.σ e _).mpr
            ⟨1, by rw [pow_one]; change M.σ e = M.φ (M.α e)
                   rw [CombMap.φ_apply, M.α_involution]⟩))))
      have hσ_ne_d : M.σ x.val.val.val ≠ d₀ ∧ M.σ x.val.val.val ≠ M.α d₀ := (hαe_in _).mpr
        ⟨fun h ↦ hne_e ((sameCycle_iff_exists_nat_pow M.σ x.val.val.val e).mpr
           ⟨1, by rw [pow_one]; exact h⟩),
         fun h ↦ hne_q0 ((sameCycle_iff_exists_nat_pow M.σ x.val.val.val (M.α e)).mpr
           ⟨1, by rw [pow_one]; exact h⟩)⟩
      have hCσ_val : (C.σ x).val.val.val = M.σ x.val.val.val := by
        change ((M.deleteEdge d₀).σ x.val).val.val = M.σ x.val.val.val
        rw [deleteEdge_σ_val]; dsimp only
        simp only [hσ_ne_d.1, hσ_ne_d.2, ↓reduceIte]
      exact hσ_of_int (M.α x.val.val.val) (hx_not_ext (C.α x)) (by
        rw [M.α_involution]
        exact hCσ_val.symm.trans (congrArg (fun z : C.Dart ↦ z.val.val.val) hfix))
    have hvMap_next : ∀ (f : Quotient (orbitSetoid C.φ)) (hf : f ≠ fExtC) (x : C.Dart)
        (hx : faceOf C x = f),
        vMap (projF f) (hproj_ne f hf).1 (C.φ x).val.val.val
            (by rw [← (faceOf_φ C x).trans hx]; rfl) =
          vMap (projF f) (hproj_ne f hf).1 (M.φ x.val.val.val)
            ((faceOf_φ M x.val.val.val).trans (by rw [← hx]; rfl)) := fun f hf x hx ↦
      dep_dart_congr (vMap (projF f) (hproj_ne f hf).1)
        (hCφ_ne x fun h ↦ hf (hx.symm.trans (by rw [h]))) _ _
    have hvExt_next : ∀ (x : C.Dart) (hx : faceOf C x = fExtC),
        (if x = xBad then vMap (faceOf M e) hfe (M.α e) hself_e
         else vMap (faceOf M e) hfe (C.φ x).val.val.val
           ((hfExtC_iff _).mp ((faceOf_φ C x).trans hx))) =
        vMap (faceOf M e) hfe (M.φ x.val.val.val)
          ((faceOf_φ M x.val.val.val).trans ((hfExtC_iff x).mp hx)) := fun x hx ↦ by
      by_cases hxb : x = xBad
      · subst hxb; simp only [↓reduceIte]
        exact dep_dart_congr (vMap (faceOf M e) hfe) hy_φ.symm _ _
      · simp only [hxb, ↓reduceIte]
        exact dep_dart_congr (vMap (faceOf M e) hfe) (hCφ_ne x hxb) _ _
    refine ⟨{
      M := C, hiso := M₁.restrictComp_isEmpty_iso q₀, hconn := M₁.restrictComp_numComps q₀
      hpl := hrc.1, fExt := fExtC, lbl := fun x ↦ lbl x.val.val.val, lbl_α :=
          fun x ↦ lbl_α x.val.val.val
      rel := fun f hf ↦ rel (projF f) (hproj_ne f hf).1
      vMap := fun f hf x hx ↦ vMap (projF f) (hproj_ne f hf).1 x.val.val.val (by rw [← hx]; rfl)
      vMap_adj := fun f hf x hx ↦ by
        rw [hvMap_next f hf x hx]; exact vMap_adj (projF f) (hproj_ne f hf).1 x.val.val.val _
      vMap_lbl := fun f hf x hx ↦ by
        rw [hvMap_next f hf x hx]; exact vMap_lbl (projF f) (hproj_ne f hf).1 x.val.val.val _
      hnb := fun x hx ↦ by
        rw [hCφ_ne x fun h ↦ hx (by rw [h])]; exact hnb x.val.val.val (hx_not_ext x)
      hnm := fun x hf₁ hf₂ hne hr τ hmatch ↦ by
        have hneM : faceOf M x.val.val.val ≠ faceOf M (M.α x.val.val.val) := fun heq ↦
          hne (Quotient.sound ((M₁.restrictComp_φ_sameCycle q₀ x (C.α x)).mpr (by
            have hne_fe : faceOf M x.val.val.val ≠ faceOf M e := (hproj_ne (faceOf C x) hf₁).2
            have hφ_pow : ∀ k : ℕ, ((M₁.φ ^ k) x.val).val.val = (M.φ ^ k) x.val.val.val :=
                fun k ↦ by
              induction k with
              | zero => rfl
              | succ k ih =>
                rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]
                exact hdel_φ_ne _ (fun h ↦ hne_fe (by rw [← h, faceOf_φ, ih, faceOf_pow_φ]))
                  (fun h ↦ hne_fe (by rw [← hself_e, ← h, faceOf_φ, ih, faceOf_pow_φ]))
            rcases (sameCycle_iff_exists_nat_pow M.φ x.val.val.val (M.α x.val.val.val)).mp
                ((faceOf_eq_iff M _ _).mp heq) with ⟨k, hk⟩
            exact (sameCycle_iff_exists_nat_pow M₁.φ x.val (C.α x).val).mpr
              ⟨k, Subtype.ext (Subtype.ext ((hφ_pow k).trans hk))⟩)))
        exact hnm x.val.val.val (hx_not_ext x) (hx_not_ext (C.α x)) hneM hr τ (by
          rw [← dep_dart_congr (vMap (faceOf M x.val.val.val) (hx_not_ext x))
            (hCφ_ne x fun h ↦ hf₁ (by rw [h])) (by rw [hCφ_face x]) (faceOf_φ M x.val.val.val)]
          exact hmatch)
      xBad := xBad, hxBad_mem := rfl, hdeg := hCdeg
      rExt := rel (faceOf M e) hfe
      vExt := fun x hx ↦ vMap (faceOf M e) hfe x.val.val.val ((hfExtC_iff x).mp hx)
      vExtEnd := vMap (faceOf M e) hfe (M.α e) hself_e
      vExt_adj := fun x hx ↦ by
        rw [hvExt_next x hx]; exact vMap_adj (faceOf M e) hfe x.val.val.val ((hfExtC_iff x).mp hx)
      vExt_lbl := fun x hx ↦ by
        rw [hvExt_next x hx]; exact vMap_lbl (faceOf M e) hfe x.val.val.val ((hfExtC_iff x).mp hx)
      hnb_ext := fun x _ hxb ↦ by rw [hCφ_ne x hxb]; exact hnb x.val.val.val (hx_not_ext x)
      hnm_ext := fun x hf₁ hf₂ hr τ hmatch ↦ by
        have hfe_eq : faceOf M (M.α x.val.val.val) = faceOf M e := (hfExtC_iff (C.α x)).mp hf₂
        have hneM : faceOf M x.val.val.val ≠ faceOf M (M.α x.val.val.val) := by
          rw [hfe_eq]; exact (hproj_ne (faceOf C x) hf₁).2
        have hstep : vMap (faceOf M x.val.val.val) (hx_not_ext x) (C.φ x).val.val.val
            (by rw [hCφ_face x]) =
            vMap (faceOf M x.val.val.val) (hx_not_ext x) (M.φ x.val.val.val)
                (faceOf_φ M x.val.val.val) :=
          dep_dart_congr (vMap (faceOf M x.val.val.val) (hx_not_ext x))
            (hCφ_ne x fun h ↦ hf₁ (by rw [h])) _ (faceOf_φ M x.val.val.val)
        have htr : ∀ {g₁ g₂ : Quotient (orbitSetoid M.φ)} (hg : g₁ = g₂)
            (h1 : g₁ ≠ fExt) (h2 : g₂ ≠ fExt) (hd1 : faceOf M (M.α x.val.val.val) = g₁)
            (hd2 : faceOf M (M.α x.val.val.val) = g₂)
            (hr1 : rel (faceOf M x.val.val.val) (hx_not_ext x) = rel g₁ h1) {w},
            hr1 ▸ vMap g₁ h1 (M.α x.val.val.val) hd1 = w →
            ∃ hr2 : rel (faceOf M x.val.val.val) (hx_not_ext x) = rel g₂ h2,
              hr2 ▸ vMap g₂ h2 (M.α x.val.val.val) hd2 = w := by
          rintro _ _ rfl _ _ _ _ hr1 _ hm; exact ⟨hr1, hm⟩
        obtain ⟨hr2, hmatch2⟩ := htr hfe_eq.symm hfe (hx_not_ext (C.α x)) hfe_eq rfl hr
          (hmatch.trans (congrArg _ hstep))
        exact hnm x.val.val.val (hx_not_ext x) (hx_not_ext (C.α x)) hneM hr2 τ hmatch2 }, hcard_lt⟩
  rcases hcover dExt₁ with h1 | h2
  · have hφ1' : M.φ (M.α (M.α d₀)) ≠ d₀ ∧ M.φ (M.α (M.α d₀)) ≠ M.α d₀ := by
      rw [M.α_involution]; exact hφ1
    have hα2 : (⟨⟨M.φ (M.α (M.α d₀)), hφ1'.1⟩, hφ1'.2⟩ : M₁.Dart) =
        ⟨⟨M.φ d₀, hφ1.1⟩, hφ1.2⟩ :=
      Subtype.ext (Subtype.ext (by dsimp only; rw [M.α_involution]))
    exact build_bubble (M.α d₀) (hself.symm ▸ hf₀)
      (by rw [M.α_involution]; exact hself.symm) hφ2 hφ1' (Or.inr rfl)
      (fun h ↦ hsep (Relation.EqvGen.symm _ _ (by rwa [hα2] at h))) (by rwa [hα2])
  · exact build_bubble d₀ hf₀ hself hφ1 hφ2 (Or.inl rfl) hsep h2

/-- No `InteriorBubble P` can exist when `6 ≤ P.smallCancFactor`. -/
private lemma not_interiorBubble (hK : 6 ≤ P.smallCancFactor) :
    ∀ (n : ℕ) (B : InteriorBubble P), Fintype.card B.M.Dart = n → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B hcard
    classical
    have hno_self : ∀ d : B.M.Dart, faceOf B.M d ≠ B.fExt →
        faceOf B.M (B.M.α d) ≠ faceOf B.M d := fun d hf hself ↦ by
      obtain ⟨B', hlt⟩ := shrink_interiorBubble B.M B.hiso B.hconn B.hpl B.fExt B.lbl B.lbl_α
        B.rel B.vMap B.vMap_adj B.vMap_lbl B.hnb B.hnm B.xBad B.hxBad_mem d hf hself
      exact ih _ (hcard ▸ hlt) B' rfl
    obtain ⟨g, hg, hb5⟩ := exists_face_le_five_of_at_most_one_deg_one B.M B.hiso B.hpl B.fExt
      (some (vertOf B.M (B.M.φ B.xBad))) fun v hv ↦
        Quotient.inductionOn v (fun d hd ↦
          two_le_vertDeg_of_σ_ne B.M d (B.hdeg d fun h ↦ hd (congrArg some h))) hv
    obtain ⟨d₀, hd₀⟩ := Quotient.exists_rep g
    change faceOf B.M d₀ = g at hd₀
    let L := cycleLen B.M.φ d₀
    have hL_pos : 0 < L := cycleLen_pos B.M.φ d₀
    have hσ_g : ∀ x : B.M.Dart, faceOf B.M x = g → B.M.σ (B.M.α x) ≠ B.M.α x :=
      fun x hx hfix ↦ B.hnb x (hx.symm ▸ hg) (by rw [CombMap.φ_apply, hfix, B.lbl_α])
    let isCut : B.M.Dart → Prop :=
      fun d ↦ 3 ≤ vertDeg B.M (vertOf B.M d) ∨ d = B.M.α B.xBad
    let S : Finset (Fin L) := Finset.univ.filter (fun i ↦ isCut ((B.M.φ ^ i.val) d₀))
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hno_cut : ∀ x : B.M.Dart, faceOf B.M x = g → ¬ isCut x := fun x hx ↦ by
        rcases (sameCycle_iff_exists_nat_pow B.M.φ d₀ x).mp
            ((faceOf_eq_iff B.M d₀ x).mp (hd₀.trans hx.symm)) with ⟨k, hk⟩
        have hnot : (⟨k % L, Nat.mod_lt k hL_pos⟩ : Fin L) ∉ S := by
          rw [hempty]; exact Finset.notMem_empty _
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        rwa [pow_mod_cycleLen, hk] at hnot
      have hdeg2 : ∀ x : B.M.Dart, faceOf B.M x = faceOf B.M d₀ →
          vertDeg B.M (vertOf B.M x) = 2 := fun x hx ↦ by
        have hlt3 : ¬ (3 ≤ vertDeg B.M (vertOf B.M x)) := fun h ↦
          hno_cut x (hx.trans hd₀) (Or.inl h)
        have hφ_inv : B.M.φ (B.M.φ⁻¹ x) = x := B.M.φ.apply_symm_apply x
        have hprev : faceOf B.M (B.M.φ⁻¹ x) = g := by
          rw [← faceOf_φ B.M (B.M.φ⁻¹ x), hφ_inv]; exact hx.trans hd₀
        have hv : vertOf B.M x = vertOf B.M (B.M.α (B.M.φ⁻¹ x)) := by
          conv_lhs => rw [← hφ_inv, CombMap.φ_apply]
          exact vertOf_σ B.M _
        have hge2 : 2 ≤ vertDeg B.M (vertOf B.M x) := by
          rw [hv]; exact two_le_vertDeg_of_σ_ne B.M _ (hσ_g _ hprev)
        omega
      have h2f := all_deg_two_two_faces B.M B.hiso B.hconn d₀ hdeg2
        (fun x hx ↦ hσ_g x (hx.trans hd₀))
      have hxBad_opp : faceOf B.M B.xBad = faceOf B.M (B.M.α d₀) :=
        (h2f.2 B.xBad).resolve_left (by rw [B.hxBad_mem, hd₀]; exact hg.symm)
      exact hno_cut (B.M.α B.xBad) ((h2f.1 B.xBad hxBad_opp).trans hd₀) (Or.inr rfl)
    have hScard : S.card ≤ 6 := by
      let S₁ : Finset (Fin L) :=
        Finset.univ.filter (fun i ↦ 3 ≤ vertDeg B.M (vertOf B.M ((B.M.φ ^ i.val) d₀)))
      let S₂ : Finset (Fin L) :=
        Finset.univ.filter (fun i ↦ (B.M.φ ^ i.val) d₀ = B.M.α B.xBad)
      have hsub : S ⊆ S₁ ∪ S₂ := fun i hi ↦ by
        simp only [S, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union] at hi ⊢; exact hi
      have hS₁ : S₁.card ≤ branchCard B.M g := by
        unfold branchCard
        exact Finset.card_le_card_of_injOn (fun i : Fin L ↦ (B.M.φ ^ i.val) d₀)
          (fun i hi ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (faceOf_pow_φ B.M i.val d₀).trans hd₀,
              (Finset.mem_filter.mp hi).2⟩)
          (fun i _ j _ heq ↦ pow_injOn_fin_cycleLen B.M.φ d₀ heq)
      have hS₂ : S₂.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦
        pow_injOn_fin_cycleLen B.M.φ d₀
          ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le S₁ S₂); omega
    obtain ⟨starts, lens, _, hlen_pos, hsum, hnot_cut, _, _⟩ :=
      cycle_cut_partition B.M.φ d₀ isCut hSne
    have hgirth_le : P.girth (B.rel g hg) ≤ L := by
      have hw := bubble_face_walk B g hg d₀ hd₀ L
      refine P.girth_le (B.rel g hg) L _ hL_pos hw.1 hw.2.2 ?_
      exact dep_dart_congr (B.vMap g hg) (by
        rw [Fin.val_zero, pow_zero, Equiv.Perm.coe_one, id_eq, Fin.val_last]
        exact (pow_cycleLen B.M.φ d₀).symm) _ _
    have harc_lt : ∀ r : Fin S.card, P.smallCancFactor * lens r < L := fun r ↦ by
      set a := (B.M.φ ^ starts r) d₀
      have ha_mem : faceOf B.M a = g := (faceOf_pow_φ B.M (starts r) d₀).trans hd₀
      have hdeg2_r : ∀ j : ℕ, 1 ≤ j → j < lens r →
          vertDeg B.M (vertOf B.M ((B.M.φ ^ j) a)) = 2 := fun j hj1 hj ↦ by
        have hlt3 : ¬ (3 ≤ vertDeg B.M (vertOf B.M ((B.M.φ ^ j) a))) :=
          fun h ↦ hnot_cut r j hj1 hj (Or.inl h)
        have hprev : faceOf B.M ((B.M.φ ^ (j - 1)) a) = g :=
          (faceOf_pow_φ B.M (j - 1) a).trans ha_mem
        have hv : vertOf B.M ((B.M.φ ^ j) a) = vertOf B.M (B.M.α ((B.M.φ ^ (j - 1)) a)) := by
          have h1 : (B.M.φ ^ j) a = B.M.φ ((B.M.φ ^ (j - 1)) a) := by
            conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
          rw [h1, CombMap.φ_apply]; exact vertOf_σ B.M _
        have hge2 : 2 ≤ vertDeg B.M (vertOf B.M ((B.M.φ ^ j) a)) := by
          rw [hv]; exact two_le_vertDeg_of_σ_ne B.M _ (hσ_g _ hprev)
        omega
      have hopp := pure_arc_opp_steps B.M a (lens r)
        (fun j _ _ ↦ hσ_g _ ((faceOf_pow_φ B.M (j - 1) a).trans ha_mem)) hdeg2_r
      have hp₁ := bubble_face_walk B g hg a ha_mem (lens r)
      set e₀ := B.M.α ((B.M.φ ^ (lens r - 1)) a)
      have he₀_face : faceOf B.M e₀ = faceOf B.M (B.M.α a) :=
        hopp.2.2 (lens r - 1) (by have := hlen_pos r; omega)
      have hp1_1 : ∀ h, B.vMap g hg ((B.M.φ ^ 1) a) h =
          B.vMap g hg (B.M.φ a) ((faceOf_φ B.M a).trans ha_mem) := fun _ ↦
        dep_dart_congr (B.vMap g hg) (by simp) _ _
      by_cases hfe : faceOf B.M (B.M.α a) = B.fExt
      · have hne_bad : ∀ k : ℕ, k + 1 < lens r → (B.M.φ ^ k) e₀ ≠ B.xBad :=
          fun k hk hEq ↦ by
            rw [hopp.2.1 k (by omega)] at hEq
            exact hnot_cut r (lens r - 1 - k) (by omega) (by omega)
              (Or.inr (by rw [← hEq, B.M.α_involution]))
        let p₂ : Fin (lens r + 1) → P.V B.rExt := fun t ↦
          if ht : t.val < lens r then
            B.vExt ((B.M.φ ^ t.val) e₀) ((faceOf_pow_φ B.M t.val e₀).trans (he₀_face.trans hfe))
          else
            if B.M.α a = B.xBad then B.vExtEnd
            else B.vExt (B.M.φ (B.M.α a)) ((faceOf_φ B.M _).trans hfe)
        have hp₂_step : ∀ k : Fin (lens r), P.adj B.rExt (p₂ k.castSucc) (p₂ k.succ) ∧
            P.lbl B.rExt (p₂ k.castSucc) (p₂ k.succ) =
              B.lbl ((B.M.φ ^ k.val) e₀) := fun k ↦ by
          have h1 := B.vExt_adj ((B.M.φ ^ k.val) e₀)
            ((faceOf_pow_φ B.M k.val e₀).trans (he₀_face.trans hfe))
          have h2 := B.vExt_lbl ((B.M.φ ^ k.val) e₀)
            ((faceOf_pow_φ B.M k.val e₀).trans (he₀_face.trans hfe))
          have hp1 : p₂ k.castSucc = B.vExt ((B.M.φ ^ k.val) e₀)
              ((faceOf_pow_φ B.M k.val e₀).trans (he₀_face.trans hfe)) := by
            dsimp only [p₂]; simp only [Fin.val_castSucc, k.isLt, ↓reduceDIte]
          by_cases hlast : k.val + 1 < lens r
          · simp only [hne_bad k.val hlast, ↓reduceIte] at h1 h2
            have hp2 : p₂ k.succ = B.vExt (B.M.φ ((B.M.φ ^ k.val) e₀))
                ((faceOf_φ B.M _).trans ((faceOf_pow_φ B.M k.val e₀).trans
                  (he₀_face.trans hfe))) := by
              dsimp only [p₂]; simp only [Fin.val_succ, hlast, ↓reduceDIte]
              exact dep_dart_congr B.vExt (by rw [pow_succ', Equiv.Perm.mul_apply]) _ _
            rw [hp1, hp2]; exact ⟨h1, h2⟩
          · have hek : (B.M.φ ^ k.val) e₀ = B.M.α a := by
              rw [hopp.2.1 k.val k.isLt, show lens r - 1 - k.val = 0 by omega]; simp
            have hp2 : p₂ k.succ = if (B.M.φ ^ k.val) e₀ = B.xBad then B.vExtEnd
                else B.vExt (B.M.φ ((B.M.φ ^ k.val) e₀))
                  ((faceOf_φ B.M _).trans ((faceOf_pow_φ B.M k.val e₀).trans
                    (he₀_face.trans hfe))) := by
              dsimp only [p₂]; simp only [Fin.val_succ, hlast, ↓reduceDIte]
              by_cases hb : B.M.α a = B.xBad <;> simp only [hb, hek, ↓reduceIte]
            rw [hp1, hp2]; exact ⟨h1, h2⟩
        have hp₂_r : IsReducedWalk p₂ := by
          rw [P.isReducedWalk_iff_isReducedWord (fun k ↦ (hp₂_step k).1), isReducedWord_def]
          intro i hi
          have hi' : i + 1 < lens r := by simpa [walkWord_length] using hi
          simp only [walkWord_def, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
          rw [(hp₂_step ⟨i + 1, hi'⟩).2, (hp₂_step ⟨i, by omega⟩).2,
            pow_succ', Equiv.Perm.mul_apply]
          exact B.hnb_ext _ ((faceOf_pow_φ B.M i e₀).trans (he₀_face.trans hfe))
            (hne_bad i hi')
        exact lt_of_lt_of_le (arc_small_canc_generic (hlen_pos r) _ p₂ hp₁.1
          (fun k ↦ (hp₂_step k).1) hp₁.2.2 hp₂_r
          (fun k ↦ by
            rw [(hp₂_step k).2, hp₁.2.1 ⟨lens r - 1 - k.val, by omega⟩,
              hopp.2.1 k.val k.isLt, B.lbl_α])
          (fun hr τ hmatch ↦ by
            have hlast : p₂ ⟨lens r - 1, by omega⟩ = B.vExt (B.M.α a) hfe := by
              dsimp only [p₂]
              simp only [show lens r - 1 < lens r by have := hlen_pos r; omega, ↓reduceDIte]
              have heq := hopp.2.1 (lens r - 1) (by have := hlen_pos r; omega)
              simp only [Nat.sub_self, pow_zero, Equiv.Perm.coe_one, id_eq] at heq
              exact dep_dart_congr B.vExt heq _ _
            dsimp only at hmatch; rw [hlast, hp1_1] at hmatch
            obtain ⟨hr', τ', hmatch'⟩ :=
              rel_match_transport ha_mem.symm hg (ha_mem.symm ▸ hg)
                (B.M.φ a) ((faceOf_φ B.M a).trans ha_mem) (faceOf_φ B.M a) hr τ hmatch
            exact B.hnm_ext a (ha_mem.symm ▸ hg) hfe hr' τ' hmatch')) hgirth_le
      · set f' := faceOf B.M (B.M.α a)
        have hf'_ne : f' ≠ g := ha_mem ▸ hno_self a (ha_mem.symm ▸ hg)
        have hp₂ := bubble_face_walk B f' hfe e₀ he₀_face (lens r)
        exact lt_of_lt_of_le (arc_small_canc_generic (hlen_pos r) _ _ hp₁.1 hp₂.1 hp₁.2.2
          hp₂.2.2 (fun k ↦ by
            rw [hp₂.2.1 k, hp₁.2.1 ⟨lens r - 1 - k.val, by omega⟩, hopp.2.1 k.val k.isLt,
              B.lbl_α])
          (fun hr τ hmatch ↦ by
            dsimp only at hmatch
            have hlast : ∀ h, B.vMap f' hfe ((B.M.φ ^ (lens r - 1)) e₀) h =
                B.vMap f' hfe (B.M.α a) rfl := fun _ ↦ by
              have heq := hopp.2.1 (lens r - 1) (by have := hlen_pos r; omega)
              simp only [Nat.sub_self, pow_zero, Equiv.Perm.coe_one, id_eq] at heq
              exact dep_dart_congr (B.vMap f' hfe) heq _ _
            rw [hlast, hp1_1] at hmatch
            obtain ⟨hr', τ', hmatch'⟩ :=
              rel_match_transport ha_mem.symm hg (ha_mem.symm ▸ hg)
                (B.M.φ a) ((faceOf_φ B.M a).trans ha_mem) (faceOf_φ B.M a) hr τ hmatch
            exact B.hnm a (ha_mem.symm ▸ hg) hfe (ha_mem.symm ▸ hf'_ne.symm) hr' τ' hmatch'))
          hgirth_le
    have hsum_lt : ∑ r : Fin S.card, P.smallCancFactor * lens r < ∑ _r : Fin S.card, L :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr
        ⟨⟨0, Finset.card_pos.mpr hSne⟩⟩) fun r _ ↦ harc_lt r
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hsum_lt
    change P.smallCancFactor * L < S.card * L at hsum_lt
    have h6 : 6 * L ≤ P.smallCancFactor * L := Nat.mul_le_mul_right L hK
    have hSc : S.card * L ≤ 6 * L := Nat.mul_le_mul_right L hScard
    omega

/-- In any reduced disc diagram over a graphical `C'(1/K)` presentation (`6 ≤ K`), no interior
face has a self-glued edge (`faceOf D.M (D.M.α d) ≠ faceOf D.M d`). -/
theorem no_interior_self_gluing (D : ThetaDiagram P) (hred : D.IsReduced)
    (hK : 6 ≤ P.smallCancFactor) (d : D.M.Dart) (hf : faceOf D.M d ≠ D.fExt) :
    faceOf D.M (D.M.α d) ≠ faceOf D.M d := fun hself ↦ by
  obtain ⟨B, _⟩ := shrink_interiorBubble D.M D.hiso D.hconn D.hpl D.fExt D.lbl D.lbl_α D.rel
    D.vMap D.vMap_adj D.vMap_lbl hred.1
    (fun x hf₁ hf₂ hne hr τ hmatch ↦ hred.2 x ⟨hf₁, hf₂, hne, hr, τ, hmatch⟩)
    D.dStart D.dStart_mem d hf hself
  exact not_interiorBubble hK _ B rfl

end NoInteriorSelfGluing

section PureArcGreendlinger

/-- A contiguous pure arc of length `len ≥ 1` starting at `start` along an interior face `f`,
whose opposite darts run consecutively in reverse along a single opposite face, and which is a
small-cancellation piece (`smallCancFactor * len < girth (rel f hf)`) whenever that opposite face
is interior. -/
structure PureArc (D : ThetaDiagram P) (f : Quotient (orbitSetoid D.M.φ)) (hf : f ≠ D.fExt) where
  /-- Starting dart of the arc on `f`. -/
  start : D.M.Dart
  /-- `start` belongs to face `f`. -/
  start_mem : faceOf D.M start = f
  /-- Length of the arc. -/
  len : ℕ
  /-- Every pure arc has positive length. -/
  len_pos : 1 ≤ len
  /-- Opposite darts of the arc run consecutively in reverse along their common face. -/
  opp_step : ∀ j : ℕ, j + 1 < len →
    D.M.φ (D.M.α ((D.M.φ ^ (j + 1)) start)) = D.M.α ((D.M.φ ^ j) start)
  /-- All opposite darts of the arc lie in the same face `faceOf D.M (D.M.α start)`. -/
  opp_face : ∀ j : ℕ, j < len →
    faceOf D.M (D.M.α ((D.M.φ ^ j) start)) = faceOf D.M (D.M.α start)
  /-- If the opposite face is interior, the arc satisfies the small-cancellation piece bound. -/
  int_small : faceOf D.M (D.M.α start) ≠ D.fExt →
    P.smallCancFactor * len < P.girth (D.rel f hf)

/-- Constructing a `PureArc` from an interior-degree-`2` run of length `L ≥ 1` on a face `f` of a
reduced, spur-free diagram. -/
private def mk_pureArc (D : ThetaDiagram P) (hred : D.IsReduced) (hns : D.NoSpurs)
    (hK : 6 ≤ P.smallCancFactor) (f : Quotient (orbitSetoid D.M.φ)) (hf : f ≠ D.fExt)
    (a : D.M.Dart) (ha : faceOf D.M a = f) (L : ℕ) (hL : 1 ≤ L)
    (hdeg : ∀ j : ℕ, 1 ≤ j → j < L → vertDeg D.M (vertOf D.M ((D.M.φ ^ j) a)) = 2) :
    PureArc D f hf := by
  have hopp := pure_arc_opp_steps D.M a L
    (fun j _ _ ↦ D.σ_ne_self_of_noBacktracks_noSpurs hred.1 hns _) hdeg
  refine ⟨a, ha, L, hL, hopp.1, hopp.2.2, fun hfe ↦ ?_⟩
  set f' := faceOf D.M (D.M.α a)
  have hf'_ne : f' ≠ f := ha ▸ no_interior_self_gluing D hred hK a (ha.symm ▸ hf)
  set e₀ := D.M.α ((D.M.φ ^ (L - 1)) a)
  have he₀ : faceOf D.M e₀ = f' := hopp.2.2 (L - 1) (by omega)
  have hlbl_fw : ∀ (g : Quotient (orbitSetoid D.M.φ)) (hg : g ≠ D.fExt) (x : D.M.Dart)
      (hx : faceOf D.M x = g) (i : Fin L),
      P.lbl (D.rel g hg) (D.faceWalk g hg x hx L i.castSucc) (D.faceWalk g hg x hx L i.succ) =
        D.lbl ((D.M.φ ^ i.val) x) := fun g hg x hx i ↦ by
    have h1 := D.walkWord_faceWalk g hg x hx L
    have hget :
        (walkWord (P.lbl (D.rel g hg)) (D.faceWalk g hg x hx L))[i.val]'(by simp) =
          ((List.finRange L).map fun j ↦ D.lbl ((D.M.φ ^ j.val) x))[i.val]'(by simp) := by
      simp [h1]
    simpa [walkWord_def] using hget
  let p₁ := D.faceWalk f hf a ha L
  let p₂ := D.faceWalk f' hfe e₀ he₀ L
  exact arc_small_canc_generic hL p₁ p₂ (D.isGraphWalk_faceWalk f hf a ha L)
    (D.isGraphWalk_faceWalk f' hfe e₀ he₀ L) (D.isReducedWalk_faceWalk hred.1 f hf a ha L)
    (D.isReducedWalk_faceWalk hred.1 f' hfe e₀ he₀ L)
    (fun k ↦ by
      rw [hlbl_fw f' hfe e₀ he₀ k, hlbl_fw f hf a ha ⟨L - 1 - k.val, by omega⟩,
        hopp.2.1 k.val k.isLt, D.lbl_α])
    (fun hr τ hmatch ↦ by
      have hlast : p₂ ⟨L - 1, by omega⟩ = D.vMap f' hfe (D.M.α a) rfl := by
        change D.vMap f' hfe ((D.M.φ ^ (L - 1)) e₀) _ = _
        have heq := hopp.2.1 (L - 1) (by omega)
        simp only [Nat.sub_self, pow_zero, Equiv.Perm.coe_one, id_eq] at heq
        exact dep_dart_congr (D.vMap f' hfe) heq _ _
      have hp1_1 : p₁ ⟨1, by omega⟩ = D.vMap f hf (D.M.φ a) ((faceOf_φ D.M a).trans ha) :=
        dep_dart_congr (D.vMap f hf) (by simp) _ _
      rw [hlast, hp1_1] at hmatch
      obtain ⟨hr', τ', hmatch'⟩ := rel_match_transport ha.symm hf (ha.symm ▸ hf)
        (D.M.φ a) ((faceOf_φ D.M a).trans ha) (faceOf_φ D.M a) hr τ hmatch
      exact hred.2 a ⟨ha.symm ▸ hf, hfe, ha.symm ▸ hf'_ne.symm, hr', τ', hmatch'⟩)

/-- Pure-Arc Greendlinger Theorem: every reduced, spur-free disc diagram over a graphical
`C'(1/K)` presentation (`6 ≤ K`) contains an interior face `f` (`hf : f ≠ D.fExt`) whose
boundary is partitioned into `m` pairwise disjoint pure arcs (`1 ≤ m ≤ 5`) covering all
`D.faceLen f` darts of `f`. -/
theorem exists_greendlinger_pure_arcs (D : ThetaDiagram P) (hred : D.IsReduced)
    (hns : D.NoSpurs) (hK : 6 ≤ P.smallCancFactor) :
    ∃ (f : Quotient (orbitSetoid D.M.φ)) (hf : f ≠ D.fExt) (m : ℕ)
      (arcs : Fin m → PureArc D f hf),
      1 ≤ m ∧ m ≤ 5 ∧
      (∑ r : Fin m, (arcs r).len = D.faceLen f) ∧
      (∀ r₁ r₂ j₁ j₂, j₁ < (arcs r₁).len → j₂ < (arcs r₂).len →
        (D.M.φ ^ j₁) (arcs r₁).start = (D.M.φ ^ j₂) (arcs r₂).start →
        r₁ = r₂ ∧ j₁ = j₂) ∧
      (∀ d : D.M.Dart, faceOf D.M d = f →
        ∃ (r : Fin m) (j : ℕ), j < (arcs r).len ∧ (D.M.φ ^ j) (arcs r).start = d) := by
  classical
  obtain ⟨f, hf, hb5⟩ := exists_face_le_five_branch_verts D hred.1 hns
  obtain ⟨d₀, hd₀⟩ := Quotient.exists_rep f
  change faceOf D.M d₀ = f at hd₀
  let L := cycleLen D.M.φ d₀
  have hL_eq : D.faceLen f = L := by rw [← hd₀, D.faceLen_eq_cycleLen d₀]
  have hL_pos : 0 < L := cycleLen_pos D.M.φ d₀
  let isBranch : D.M.Dart → Prop := fun d ↦ 3 ≤ vertDeg D.M (vertOf D.M d)
  let S : Finset (Fin L) := Finset.univ.filter (fun i ↦ isBranch ((D.M.φ ^ i.val) d₀))
  have hScard : S.card = branchCard D.M f := by
    unfold branchCard
    refine Finset.card_bij (fun i _ ↦ (D.M.φ ^ i.val) d₀) (fun i hi ↦ ?_)
      (fun i _ j _ heq ↦ pow_injOn_fin_cycleLen D.M.φ d₀ heq) (fun d hd ↦ ?_)
    · simp only [S, isBranch, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (faceOf_pow_φ D.M i.val d₀).trans hd₀, hi⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      rcases (sameCycle_iff_exists_nat_pow D.M.φ d₀ d).mp
          ((faceOf_eq_iff D.M d₀ d).mp (hd₀.trans hd.1.symm)) with ⟨k, hk⟩
      refine ⟨⟨k % L, Nat.mod_lt k hL_pos⟩, ?_, by rw [pow_mod_cycleLen, hk]⟩
      simp only [S, isBranch, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [pow_mod_cycleLen, hk]; exact hd.2
  by_cases hSne : S.Nonempty
  · obtain ⟨starts, lens, _, hlen_pos, hsum, hnot_cut, hinj, hcov⟩ :=
      cycle_cut_partition D.M.φ d₀ isBranch hSne
    let arcs : Fin S.card → PureArc D f hf := fun r ↦
      mk_pureArc D hred hns hK f hf ((D.M.φ ^ starts r) d₀)
        ((faceOf_pow_φ D.M (starts r) d₀).trans hd₀) (lens r) (hlen_pos r) fun j hj1 hj ↦ by
          set z := (D.M.φ ^ j) ((D.M.φ ^ starts r) d₀)
          have hlt3 : ¬ (3 ≤ vertDeg D.M (vertOf D.M z)) := hnot_cut r j hj1 hj
          have hge2 := two_le_vertDeg_of_σ_ne D.M z
            (D.σ_ne_self_of_noBacktracks_noSpurs hred.1 hns z)
          omega
    refine ⟨f, hf, S.card, arcs, Finset.card_pos.mpr hSne, by omega, hsum.trans hL_eq.symm,
      hinj, fun d hd ↦ ?_⟩
    rcases (sameCycle_iff_exists_nat_pow D.M.φ d₀ d).mp
        ((faceOf_eq_iff D.M d₀ d).mp (hd₀.trans hd.symm)) with ⟨k, hk⟩
    obtain ⟨r, j, hj, heq⟩ := hcov ⟨k % L, Nat.mod_lt k hL_pos⟩
    exact ⟨r, j, hj, heq.trans (by rw [pow_mod_cycleLen, hk])⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    have hdeg2 : ∀ j : ℕ, 1 ≤ j → j < L →
        vertDeg D.M (vertOf D.M ((D.M.φ ^ j) d₀)) = 2 := by
      intro j _ hj
      have hnot : (⟨j, hj⟩ : Fin L) ∉ S := by rw [hSne]; exact Finset.notMem_empty _
      simp only [S, isBranch, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      have hge2 := two_le_vertDeg_of_σ_ne D.M ((D.M.φ ^ j) d₀)
        (D.σ_ne_self_of_noBacktracks_noSpurs hred.1 hns ((D.M.φ ^ j) d₀))
      omega
    let arc₀ : PureArc D f hf := mk_pureArc D hred hns hK f hf d₀ hd₀ L hL_pos hdeg2
    refine ⟨f, hf, 1, fun _ ↦ arc₀, le_rfl, by omega, ?_, ?_, ?_⟩
    · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]; exact hL_eq.symm
    · intro r₁ r₂ j₁ j₂ hj₁ hj₂ heq
      exact ⟨Subsingleton.elim r₁ r₂,
        congrArg Fin.val (@pow_injOn_fin_cycleLen _ _ D.M.φ d₀ ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ heq)⟩
    · intro d hd
      rcases (sameCycle_iff_exists_nat_pow D.M.φ d₀ d).mp
          ((faceOf_eq_iff D.M d₀ d).mp (hd₀.trans hd.symm)) with ⟨k, hk⟩
      exact ⟨0, k % L, Nat.mod_lt k hL_pos, by
        change (D.M.φ ^ (k % L)) d₀ = d; rw [pow_mod_cycleLen, hk]⟩

end PureArcGreendlinger

end Group
