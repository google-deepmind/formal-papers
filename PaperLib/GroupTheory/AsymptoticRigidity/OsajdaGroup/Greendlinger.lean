module

public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.MapCurvature

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.GroupTheory.FreeGroup.Conjugacy.Basic

/-!
# Graphical Greendlinger Theorem, Vertex Potentials, and Cyclic Diagram Reduction

Derives the graphical small-cancellation Greendlinger theorem and planar diagram infrastructure
from the pure-arc decomposition in `MapCurvature`:

1. **Greendlinger's Theorem (`6 ≤ P.smallCancFactor`)**: every reduced, spur-free disc diagram `D`
   contains an interior face `f` whose exterior pure arcs (`1 ≤ k ≤ 5`) form pairwise disjoint
   cyclic subwords of `D.boundaryWord` with total length `≥ (K - (5 - k)) / K · D.faceLen f`
   (in particular `≥ (K - 4) / K · P.girth (D.rel f hf)`). Consequently, any nonempty cyclically
   reduced null-homotopic word `w` has `K * w.length ≥ (K - 4) * P.girth r` for some relator `r`.
2. **Vertex Potential & Cayley Geodesic Bound**: every `ThetaDiagram P` admits a group-valued
   vertex potential `ψ : V(D) → P.PGroup` consistent with all dart labels. Therefore, for any
   interior face `f` and any contiguous geodesic segment `B` of `D.boundaryWord`, at most
   `D.faceLen f / 2` darts of `f` are opposite to `B`.
3. **Cyclic Reduction Preserving Face Count**: any diagram whose boundary evaluation is conjugate
   in `FreeGroup S` to a nonempty cyclically reduced word `w` reduces to a reduced, spur-free
   diagram with exact boundary word `w` and no more interior faces.

## Main declarations

* `Group.GraphicalPresentation.IsGeodesicWord`: Cayley geodesic words in `P.PGroup`.
* `Group.pureArc_ext_cyclic_walk`, `Group.greendlinger_exterior_arcs`,
  `Group.greendlinger_boundary_length_ge`: exterior pure-arc length lower bounds.
* `Group.greendlinger_theorem`, `Group.word_problem_greendlinger`: cyclic-subword Greendlinger
  theorem and length lower bound for null-homotopic cyclically reduced words.
* `Group.exists_vertex_eval`, `Group.potential_pow_φ`, `Group.card_face_darts_on_geodesic_le`:
  group-valued vertex potential and half-perimeter bound along geodesic boundary segments.
* `Group.rotateStart`, `Group.exists_reduced_spurFree_of_isConj`: starting-dart rotation and
  face-count-preserving cyclic reduction of `ThetaDiagram P`.
-/

@[expose] public section

namespace Group

section GeodesicWords

variable {S : Type}

/-- A word `w : List (S × Bool)` is a Cayley geodesic in `P.PGroup` if no strictly shorter word
evaluates to the same group element. -/
def GraphicalPresentation.IsGeodesicWord (P : GraphicalPresentation S)
    (w : List (S × Bool)) : Prop :=
  ∀ w' : List (S × Bool), P.evalGroup w' = P.evalGroup w → w.length ≤ w'.length

/-- Definitional unfolding of `GraphicalPresentation.IsGeodesicWord`. -/
theorem GraphicalPresentation.isGeodesicWord_def (P : GraphicalPresentation S)
    (w : List (S × Bool)) :
    P.IsGeodesicWord w =
      ∀ w' : List (S × Bool), P.evalGroup w' = P.evalGroup w → w.length ≤ w'.length := rfl

/-- The empty word is a Cayley geodesic. -/
@[simp] theorem GraphicalPresentation.isGeodesicWord_nil (P : GraphicalPresentation S) :
    P.IsGeodesicWord [] := fun _ _ ↦ Nat.zero_le _

/-- Formal inversion preserves `IsGeodesicWord`. -/
theorem GraphicalPresentation.IsGeodesicWord.invWord {P : GraphicalPresentation S}
    {w : List (S × Bool)} (hg : P.IsGeodesicWord w) : P.IsGeodesicWord (Group.invWord w) := by
  intro w' hw'
  have hev : P.evalGroup (Group.invWord w') = P.evalGroup w := by
    rw [P.evalGroup_invWord, hw', P.evalGroup_invWord, inv_inv]
  simpa using hg (Group.invWord w') hev

/-- Every contiguous subword `(w.drop a).take m` of a Cayley geodesic is a Cayley geodesic. -/
theorem GraphicalPresentation.IsGeodesicWord.subword {P : GraphicalPresentation S}
    {w : List (S × Bool)} (hg : P.IsGeodesicWord w) (a m : ℕ) :
    P.IsGeodesicWord ((w.drop a).take m) := by
  intro u hu
  let w' := w.take a ++ u ++ w.drop (a + m)
  have hsplit : w = w.take a ++ (w.drop a).take m ++ w.drop (a + m) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hev : P.evalGroup w' = P.evalGroup w := by
    conv_rhs => rw [hsplit]
    simp only [w', P.evalGroup_append, hu]
  have hle := hg w' hev
  have hlen : w.length = (w.take a).length + ((w.drop a).take m).length +
      (w.drop (a + m)).length := by
    conv_lhs => rw [hsplit]
    rw [List.length_append, List.length_append]
  have hlen' : w'.length = (w.take a).length + u.length + (w.drop (a + m)).length := by
    rw [show w' = w.take a ++ u ++ w.drop (a + m) from rfl, List.length_append, List.length_append]
  omega

/-- Canceling an adjacent inverse pair `(w[i], w[i + 1])` preserves `evalWord`. -/
theorem evalWord_take_drop_cancel {w : List (S × Bool)} {i : ℕ} (hi : i + 1 < w.length)
    (hflip : w[i + 1] = flipLetter w[i]) :
    evalWord (w.take i ++ w.drop (i + 2)) = evalWord w := by
  have hsub : w = w.take i ++ [w[i], w[i + 1]] ++ w.drop (i + 2) := by
    refine List.ext_getElem (by simp) fun k h1 _ ↦ ?_
    by_cases hlt1 : k < i
    · have ha : k < (w.take i ++ [w[i], w[i + 1]]).length := by simp; omega
      have hb : k < (w.take i).length := by simp; omega
      rw [List.getElem_append_left ha, List.getElem_append_left hb, List.getElem_take]
    · by_cases hlt2 : k < i + 2
      · have ha : k < (w.take i ++ [w[i], w[i + 1]]).length := by simp; omega
        have hb : (w.take i).length ≤ k := by simp; omega
        rw [List.getElem_append_left ha, List.getElem_append_right hb]
        have hlen : (w.take i).length = i := by simp; omega
        have hk : k = i ∨ k = i + 1 := by omega
        rcases hk with rfl | rfl <;> simp [hlen]
      · have ha : (w.take i ++ [w[i], w[i + 1]]).length ≤ k := by simp; omega
        rw [List.getElem_append_right ha, List.getElem_drop]
        have hlen : (w.take i ++ [w[i], w[i + 1]]).length = i + 2 := by simp; omega
        congr 1; omega
  conv_rhs => rw [hsub]
  simp only [evalWord_append]
  have hpair : evalWord [w[i], w[i + 1]] = 1 := by
    rw [show [w[i], w[i + 1]] = [w[i]] ++ [w[i + 1]] from rfl,
      evalWord_append, evalWord_singleton, evalWord_singleton, hflip,
      evalLetter_flipLetter, mul_inv_cancel]
  rw [hpair, mul_one]

/-- Every Cayley geodesic word is freely reduced (`IsReducedWord`). -/
theorem GraphicalPresentation.IsGeodesicWord.isReducedWord {P : GraphicalPresentation S}
    {w : List (S × Bool)} (hg : P.IsGeodesicWord w) : IsReducedWord w := by
  rw [isReducedWord_def]; intro i hi hflip
  let w' := w.take i ++ w.drop (i + 2)
  have hev : P.evalGroup w' = P.evalGroup w := by
    simp only [GraphicalPresentation.evalGroup_def, w', evalWord_take_drop_cancel hi hflip]
  have hle := hg w' hev
  have hlen' : w'.length + 2 = w.length := by simp [w']; omega
  omega

end GeodesicWords

section GreendlingerCore

variable {S : Type} {P : GraphicalPresentation S}

/-- Walk along a pure exterior arc reversed into `P.V (D.rel f hf)` matches the cyclic subword
of `D.boundaryWord` starting at the opposite dart `e₀`. -/
theorem pureArc_ext_cyclic_walk (D : ThetaDiagram P) (hred : D.IsReduced)
    (f : Quotient (orbitSetoid D.M.φ)) (hf : f ≠ D.fExt) (A : PureArc D f hf)
    (hExt : faceOf D.M (D.M.α A.start) = D.fExt) :
    ∃ (s : ℕ) (q : Fin (A.len + 1) → P.V (D.rel f hf)),
      s < D.boundaryWord.length ∧
      IsGraphWalk (P.adj (D.rel f hf)) q ∧
      IsReducedWalk q ∧
      (∀ k : ℕ, k < A.len →
        (D.M.φ ^ ((s + k) % D.boundaryWord.length)) D.dStart =
          D.M.α ((D.M.φ ^ (A.len - 1 - k)) A.start)) ∧
      (∀ k : Fin A.len,
        D.boundaryWord[(s + k.val) % D.boundaryWord.length]'(Nat.mod_lt _
          (by rw [D.boundaryWord_length]; exact cycleLen_pos D.M.φ D.dStart)) =
          (walkWord (P.lbl (D.rel f hf)) q)[k.val]'(by simp)) := by
  have hL : 1 ≤ A.len := A.len_pos
  set N := cycleLen D.M.φ D.dStart
  have hN_pos : 0 < N := cycleLen_pos D.M.φ D.dStart
  have hbw_len : D.boundaryWord.length = N := D.boundaryWord_length
  set e₀ := D.M.α ((D.M.φ ^ (A.len - 1)) A.start)
  have he₀_ext : faceOf D.M e₀ = D.fExt := (A.opp_face (A.len - 1) (by omega)).trans hExt
  have hopp_pow : ∀ k : ℕ, k < A.len →
      (D.M.φ ^ k) e₀ = D.M.α ((D.M.φ ^ (A.len - 1 - k)) A.start) := by
    intro k; induction k with
    | zero => intro _; simp [e₀]
    | succ k ih =>
      intro hk
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega),
        show A.len - 1 - k = (A.len - 1 - (k + 1)) + 1 by omega]
      exact A.opp_step (A.len - 1 - (k + 1)) (by omega)
  rcases (sameCycle_iff_exists_nat_pow D.M.φ D.dStart e₀).mp
      ((faceOf_eq_iff D.M D.dStart e₀).mp (D.dStart_mem.trans he₀_ext.symm)) with ⟨t, ht⟩
  let s := t % N
  have hs_lt : s < D.boundaryWord.length := by rw [hbw_len]; exact Nat.mod_lt t hN_pos
  have hs_eq : (D.M.φ ^ s) D.dStart = e₀ := by
    dsimp only [s]; rw [pow_mod_cycleLen, ht]
  let q := walkRev (D.faceWalk f hf A.start A.start_mem A.len)
  have hqw : IsGraphWalk (P.adj (D.rel f hf)) q :=
    isGraphWalk_walkRev (P.symm _) (D.isGraphWalk_faceWalk f hf A.start A.start_mem A.len)
  have hqr : IsReducedWalk q := by
    rw [isReducedWalk_def]
    intro i hi heq
    have hred_fw := D.isReducedWalk_faceWalk hred.1 f hf A.start A.start_mem A.len
    rw [isReducedWalk_def] at hred_fw
    have h1 := walkRev_apply (D.faceWalk f hf A.start A.start_mem A.len) ⟨i, by omega⟩
    have h2 := walkRev_apply (D.faceWalk f hf A.start A.start_mem A.len) ⟨i + 2, by omega⟩
    rw [show q = walkRev (D.faceWalk f hf A.start A.start_mem A.len) from rfl, h1, h2] at heq
    apply hred_fw (A.len - (i + 2)) (by omega)
    convert heq.symm using 2; ext; simp; omega
  have hdart : ∀ k : ℕ, k < A.len →
      (D.M.φ ^ ((s + k) % D.boundaryWord.length)) D.dStart =
        D.M.α ((D.M.φ ^ (A.len - 1 - k)) A.start) := fun k hk ↦ by
    rw [hbw_len, pow_mod_cycleLen, show s + k = k + s by omega, pow_add, Equiv.Perm.mul_apply,
      hs_eq]
    exact hopp_pow k hk
  refine ⟨s, q, hs_lt, hqw, hqr, hdart, fun k ↦ ?_⟩
  rw [D.boundaryWord_getElem, hdart k.val k.isLt, D.lbl_α]
  have hrev := walkWord_walkRev (P.lbl_symm (D.rel f hf))
    (D.isGraphWalk_faceWalk f hf A.start A.start_mem A.len)
  have hfw := D.walkWord_faceWalk f hf A.start A.start_mem A.len
  have hqw_eq : walkWord (P.lbl (D.rel f hf)) q =
      invWord ((List.finRange A.len).map fun i ↦ D.lbl ((D.M.φ ^ i.val) A.start)) := by
    dsimp only [q]; rw [hrev, hfw]
  simp only [hqw_eq, invWord_def, List.getElem_reverse, List.getElem_map, List.getElem_finRange,
    List.length_map, List.length_finRange, Fin.cast_mk]

/-- Exterior-arc Greendlinger Theorem: every reduced, spur-free disc diagram `D` over a graphical
`C'(1/K)` presentation (`6 ≤ K`) has an interior face `f` (`hf : f ≠ D.fExt`) partitioned into
`1 ≤ m ≤ 5` disjoint pure arcs whose exterior subset `E` is nonempty (`1 ≤ E.card`) with
`(K - (m - E.card)) * D.faceLen f ≤ K * ∑ r ∈ E, (arcs r).len` and
`∑ r ∈ E, (arcs r).len ≤ D.boundaryWord.length`. -/
theorem greendlinger_exterior_arcs (D : ThetaDiagram P) (hred : D.IsReduced) (hns : D.NoSpurs)
    (hK : 6 ≤ P.smallCancFactor) :
    ∃ (f : Quotient (orbitSetoid D.M.φ)) (hf : f ≠ D.fExt) (m : ℕ)
      (arcs : Fin m → PureArc D f hf) (E : Finset (Fin m)),
      1 ≤ m ∧ m ≤ 5 ∧
      (∑ r : Fin m, (arcs r).len = D.faceLen f) ∧
      (∀ r₁ r₂ j₁ j₂, j₁ < (arcs r₁).len → j₂ < (arcs r₂).len →
        (D.M.φ ^ j₁) (arcs r₁).start = (D.M.φ ^ j₂) (arcs r₂).start →
        r₁ = r₂ ∧ j₁ = j₂) ∧
      (∀ d : D.M.Dart, faceOf D.M d = f →
        ∃ (r : Fin m) (j : ℕ), j < (arcs r).len ∧ (D.M.φ ^ j) (arcs r).start = d) ∧
      (∀ r : Fin m, r ∈ E ↔ faceOf D.M (D.M.α (arcs r).start) = D.fExt) ∧
      1 ≤ E.card ∧
      (P.smallCancFactor - (m - E.card)) * D.faceLen f ≤
        P.smallCancFactor * ∑ r ∈ E, (arcs r).len ∧
      ∑ r ∈ E, (arcs r).len ≤ D.boundaryWord.length := by
  classical
  obtain ⟨f, hf, m, arcs, hm1, hm5, hsum, hinj, hcov⟩ :=
    exists_greendlinger_pure_arcs D hred hns hK
  let E : Finset (Fin m) :=
    Finset.univ.filter fun r : Fin m ↦ faceOf D.M (D.M.α (arcs r).start) = D.fExt
  let I : Finset (Fin m) :=
    Finset.univ.filter fun r : Fin m ↦ faceOf D.M (D.M.α (arcs r).start) ≠ D.fExt
  have hEI_disj : Disjoint E I := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hEI_union : E ∪ I = Finset.univ := by
    ext r; simp only [E, I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (em _)
  have hcard_sum : E.card + I.card = m := by
    rw [← Finset.card_union_of_disjoint hEI_disj, hEI_union, Finset.card_univ, Fintype.card_fin]
  have hlen_sum : ∑ r ∈ E, (arcs r).len + ∑ r ∈ I, (arcs r).len = D.faceLen f := by
    rw [← Finset.sum_union hEI_disj, hEI_union, hsum]
  have hgirth : P.girth (D.rel f hf) ≤ D.faceLen f := D.girth_le_faceLen hred.1 f hf
  have hI_le : P.smallCancFactor * ∑ r ∈ I, (arcs r).len ≤ I.card * D.faceLen f := by
    rw [Finset.mul_sum]
    calc ∑ r ∈ I, P.smallCancFactor * (arcs r).len
        ≤ ∑ _r ∈ I, D.faceLen f := Finset.sum_le_sum fun r hr ↦
          le_of_lt (lt_of_lt_of_le ((arcs r).int_small (Finset.mem_filter.mp hr).2) hgirth)
      _ = I.card * D.faceLen f := by rw [Finset.sum_const, smul_eq_mul]
  have hE_pos : 1 ≤ E.card := by
    by_contra h0
    have hI_eq : I = Finset.univ := by
      rw [Finset.card_eq_zero.mp (by omega : E.card = 0), Finset.empty_union] at hEI_union
      exact hEI_union
    have hI_lt : P.smallCancFactor * ∑ r ∈ I, (arcs r).len < I.card * D.faceLen f := by
      rw [Finset.mul_sum]
      calc ∑ r ∈ I, P.smallCancFactor * (arcs r).len
          < ∑ _r ∈ I, D.faceLen f := Finset.sum_lt_sum_of_nonempty
            (by rw [hI_eq]; exact Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun r hr ↦
            lt_of_lt_of_le ((arcs r).int_small (Finset.mem_filter.mp hr).2) hgirth
        _ = I.card * D.faceLen f := by rw [Finset.sum_const, smul_eq_mul]
    rw [show ∑ r ∈ I, (arcs r).len = D.faceLen f by rw [hI_eq, hsum],
      show I.card = m by rw [hI_eq, Finset.card_univ, Fintype.card_fin]] at hI_lt
    have := Nat.mul_le_mul_right (D.faceLen f) (show m ≤ P.smallCancFactor by omega); omega
  have hbound : (P.smallCancFactor - (m - E.card)) * D.faceLen f ≤
      P.smallCancFactor * ∑ r ∈ E, (arcs r).len := by
    have h1 : P.smallCancFactor * ∑ r ∈ E, (arcs r).len +
        P.smallCancFactor * ∑ r ∈ I, (arcs r).len = P.smallCancFactor * D.faceLen f := by
      rw [← mul_add, hlen_sum]
    have h2 : (P.smallCancFactor - I.card) * D.faceLen f + I.card * D.faceLen f =
        P.smallCancFactor * D.faceLen f := by rw [← add_mul, Nat.sub_add_cancel (by omega)]
    rw [show m - E.card = I.card by omega]; omega
  have hE_le_bw : ∑ r ∈ E, (arcs r).len ≤ D.boundaryWord.length := by
    rw [D.boundaryWord_length, cycleLen_eq_card_orbit D.M.φ D.dStart]
    let T := E.sigma fun r ↦ Finset.range (arcs r).len
    have hT_card : T.card = ∑ r ∈ E, (arcs r).len := by simp [T, Finset.card_sigma]
    rw [← hT_card]
    refine Finset.card_le_card_of_injOn
      (fun p : Σ _ : Fin m, ℕ ↦ D.M.α ((D.M.φ ^ p.2) (arcs p.1).start))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    · simp only [Finset.mem_coe, T, Finset.mem_sigma, Finset.mem_range] at hp ⊢
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (((arcs p.1).opp_face p.2 hp.2).trans (Finset.mem_filter.mp hp.1).2).trans
          D.dStart_mem.symm⟩
    · simp only [Finset.mem_coe, T, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have ⟨hr, hj⟩ := hinj p₁.1 p₂.1 p₁.2 p₂.2 hp₁.2 hp₂.2 (D.M.α.injective heq)
      rcases p₁ with ⟨r₁, j₁⟩; rcases p₂ with ⟨r₂, j₂⟩
      dsimp only at hr hj; subst hr; subst hj; rfl
  exact ⟨f, hf, m, arcs, E, hm1, hm5, hsum, hinj, hcov,
    fun r ↦ by simp [E], hE_pos, hbound, hE_le_bw⟩

/-- Boundary-length Greendlinger bound for reduced, spur-free disc diagrams: there exists an
interior face `f` with `(K - 4) * P.girth (D.rel f hf) ≤ K * D.boundaryWord.length`. -/
theorem greendlinger_boundary_length_ge (D : ThetaDiagram P) (hred : D.IsReduced)
    (hns : D.NoSpurs) (hK : 6 ≤ P.smallCancFactor) :
    ∃ (f : Quotient (orbitSetoid D.M.φ)) (hf : f ≠ D.fExt),
      (P.smallCancFactor - 4) * P.girth (D.rel f hf) ≤
        P.smallCancFactor * D.boundaryWord.length := by
  obtain ⟨f, hf, m, arcs, E, _, hm5, _, _, _, _, hE_pos, hbound, hE_le⟩ :=
    greendlinger_exterior_arcs D hred hns hK
  refine ⟨f, hf, ?_⟩
  have hgirth : P.girth (D.rel f hf) ≤ D.faceLen f := D.girth_le_faceLen hred.1 f hf
  have h1 : (P.smallCancFactor - 4) * P.girth (D.rel f hf) ≤
      (P.smallCancFactor - (m - E.card)) * D.faceLen f := Nat.mul_le_mul (by omega) hgirth
  exact h1.trans (hbound.trans (Nat.mul_le_mul_left _ hE_le))

/-- **Graphical Greendlinger Theorem**: for any nonempty cyclically reduced word `w` with
`P.evalGroup w = 1` in a graphical `C'(1/K)` presentation (`6 ≤ K`), there exists a relator `r`
and `1 ≤ k ≤ 5` disjoint cyclic subwords of `w` realized by reduced walks `q t` in `P.V r` with
`(K - (5 - k)) * P.girth r ≤ K * ∑ t, lens t`. -/
theorem greendlinger_theorem (P : GraphicalPresentation S) (hK : 6 ≤ P.smallCancFactor)
    {w : List (S × Bool)} (hne : w ≠ []) (hcr : IsCyclicallyReducedWord w)
    (hnull : P.evalGroup w = 1) :
    ∃ (r : P.Rel) (k : ℕ) (starts lens : Fin k → ℕ)
      (q : ∀ t : Fin k, Fin (lens t + 1) → P.V r),
      1 ≤ k ∧ k ≤ 5 ∧
      (∀ t : Fin k, starts t < w.length ∧ 1 ≤ lens t) ∧
      (∀ t : Fin k, IsGraphWalk (P.adj r) (q t) ∧ IsReducedWalk (q t)) ∧
      (∀ (t₁ t₂ : Fin k) (j₁ j₂ : ℕ), j₁ < lens t₁ → j₂ < lens t₂ →
        (starts t₁ + j₁) % w.length = (starts t₂ + j₂) % w.length →
        t₁ = t₂ ∧ j₁ = j₂) ∧
      (∀ (t : Fin k) (j : Fin (lens t)),
        w[(starts t + j.val) % w.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne)) =
          (walkWord (P.lbl r) (q t))[j.val]'(by simp)) ∧
      (P.smallCancFactor - (5 - k)) * P.girth r ≤ P.smallCancFactor * ∑ t : Fin k, lens t := by
  classical
  obtain ⟨D, hbd, hred, hns⟩ := exists_reduced_thetaDiagram P hne hcr hnull
  obtain ⟨f, hf, m, arcs, E, _, hm5, _, hinj, _, hEmem, hE_pos, hbound, _⟩ :=
    greendlinger_exterior_arcs D hred hns hK
  let k := E.card
  let e : Fin k ≃ E := (Fintype.equivFinOfCardEq (Fintype.card_coe E)).symm
  let lens : Fin k → ℕ := fun t ↦ (arcs (e t).val).len
  choose starts q hspec using fun t : Fin k ↦
    pureArc_ext_cyclic_walk D hred f hf (arcs (e t).val) ((hEmem (e t).val).mp (e t).property)
  have hk_le : k ≤ 5 := le_trans (by
    have h1 : E.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ E
    simpa using h1) hm5
  have hsum_eq : ∑ t : Fin k, lens t = ∑ r ∈ E, (arcs r).len := by
    rw [← Finset.sum_coe_sort E (fun r ↦ (arcs r).len)]
    exact Equiv.sum_comp e (fun r : E ↦ (arcs r.val).len)
  have hdisj : ∀ (t₁ t₂ : Fin k) (j₁ j₂ : ℕ), j₁ < lens t₁ → j₂ < lens t₂ →
      (starts t₁ + j₁) % w.length = (starts t₂ + j₂) % w.length →
      t₁ = t₂ ∧ j₁ = j₂ := fun t₁ t₂ j₁ j₂ hj₁ hj₂ hmod ↦ by
    rw [← hbd] at hmod
    have hdart_eq : (D.M.φ ^ ((starts t₁ + j₁) % D.boundaryWord.length)) D.dStart =
        (D.M.φ ^ ((starts t₂ + j₂) % D.boundaryWord.length)) D.dStart := by rw [hmod]
    rw [(hspec t₁).2.2.2.1 j₁ hj₁, (hspec t₂).2.2.2.1 j₂ hj₂] at hdart_eq
    have h1 : lens t₁ - 1 - j₁ < (arcs (e t₁).val).len := by dsimp only [lens] at hj₁ ⊢; omega
    have h2 : lens t₂ - 1 - j₂ < (arcs (e t₂).val).len := by dsimp only [lens] at hj₂ ⊢; omega
    have ⟨heq_r, heq_j⟩ := hinj (e t₁).val (e t₂).val (lens t₁ - 1 - j₁)
      (lens t₂ - 1 - j₂) h1 h2 (D.M.α.injective hdart_eq)
    have ht_eq : t₁ = t₂ := e.injective (Subtype.ext heq_r)
    subst ht_eq; exact ⟨rfl, by omega⟩
  refine ⟨D.rel f hf, k, starts, lens, q, hE_pos, hk_le,
    fun t ↦ ⟨hbd ▸ (hspec t).1, (arcs (e t).val).len_pos⟩,
    fun t ↦ ⟨(hspec t).2.1, (hspec t).2.2.1⟩, hdisj, fun t j ↦ ?_, ?_⟩
  · subst hbd; exact (hspec t).2.2.2.2 j
  · have hgirth : P.girth (D.rel f hf) ≤ D.faceLen f := D.girth_le_faceLen hred.1 f hf
    rw [hsum_eq]; exact (Nat.mul_le_mul (by omega) hgirth).trans hbound

/-- Word-problem Greendlinger lower bound: every nonempty cyclically reduced null-homotopic word
in a graphical `C'(1/K)` presentation (`6 ≤ K`) satisfies
`(K - 4) * P.girth r ≤ K * w.length` for some relator `r`. -/
theorem word_problem_greendlinger (P : GraphicalPresentation S) (hK : 6 ≤ P.smallCancFactor)
    {w : List (S × Bool)} (hne : w ≠ []) (hcr : IsCyclicallyReducedWord w)
    (hnull : P.evalGroup w = 1) :
    ∃ r : P.Rel, (P.smallCancFactor - 4) * P.girth r ≤ P.smallCancFactor * w.length := by
  obtain ⟨D, hbd, hred, hns⟩ := exists_reduced_thetaDiagram P hne hcr hnull
  obtain ⟨f, hf, hle⟩ := greendlinger_boundary_length_ge D hred hns hK
  exact ⟨D.rel f hf, hbd ▸ hle⟩

end GreendlingerCore

section VertexPotential

variable {S : Type} {P : GraphicalPresentation S}

/-- Helper: `M.σ.SameCycle` descends to `(M.deleteEdge d).σ.SameCycle` and reflects back. -/
private lemma deleteEdge_σ_sameCycle_iff (M : CombMap) (d : M.Dart)
    (x y : (M.deleteEdge d).Dart) :
    (M.deleteEdge d).σ.SameCycle x y ↔ M.σ.SameCycle x.val.val y.val.val := by
  let ad : {w : M.Dart // w ≠ d} := ⟨M.α d, M.α_no_fix d⟩
  let e : (M.deleteEdge d).Dart ≃ {z : {w : M.Dart // w ≠ d} // z ≠ ad} :=
    Equiv.subtypeEquivRight fun _ ↦
      ⟨fun h heq ↦ h (congrArg Subtype.val heq), fun h heq ↦ h (Subtype.ext heq)⟩
  have hpow : ∀ (n : ℕ) (z : (M.deleteEdge d).Dart),
      e (((M.deleteEdge d).σ ^ n) z) = ((puncturePerm (puncturePerm M.σ d) ad) ^ n) (e z) := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro z
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]; rfl
  have h1 : (M.deleteEdge d).σ.SameCycle x y ↔
      (puncturePerm (puncturePerm M.σ d) ad).SameCycle (e x) (e y) := by
    rw [sameCycle_iff_exists_nat_pow, sameCycle_iff_exists_nat_pow]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, (hpow k x).symm.trans (congrArg e hk)⟩
    · rintro ⟨k, hk⟩; exact ⟨k, e.injective ((hpow k x).trans hk)⟩
  rw [h1, sameCycle_puncturePerm_iff, sameCycle_puncturePerm_iff]; rfl

/-- Helper: face word read along the `φ`-cycle of `d` in `M`. -/
private noncomputable def mapFaceWord (M : CombMap) (lbl : M.Dart → S × Bool)
    (d : M.Dart) : List (S × Bool) :=
  (List.finRange (cycleLen M.φ d)).map fun i ↦ lbl ((M.φ ^ i.val) d)

/-- Telescoping a vertex potential along `k` consecutive steps of `M.φ`. -/
theorem potential_pow_φ (M : CombMap) (lbl : M.Dart → S × Bool)
    (ψ : Quotient (orbitSetoid M.σ) → P.PGroup)
    (hψ : ∀ d : M.Dart, ψ (vertOf M (M.α d)) = ψ (vertOf M d) * P.mkQuot (evalLetter (lbl d)))
    (d : M.Dart) (k : ℕ) :
    ψ (vertOf M ((M.φ ^ k) d)) =
      ψ (vertOf M d) * P.evalGroup ((List.finRange k).map fun i ↦ lbl ((M.φ ^ i.val) d)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ψ (vertOf M (M.φ ((M.φ ^ k) d))) =
        ψ (vertOf M ((M.φ ^ k) d)) * P.mkQuot (evalLetter (lbl ((M.φ ^ k) d))) := by
      have hv : vertOf M (M.φ ((M.φ ^ k) d)) = vertOf M (M.α ((M.φ ^ k) d)) := by
        rw [CombMap.φ_apply]; exact vertOf_σ M _
      rw [hv]; exact hψ _
    rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih, List.finRange_succ_last, List.map_append,
      List.map_singleton, List.map_map, P.evalGroup_append, mul_assoc]
    simp [Function.comp_def, GraphicalPresentation.evalGroup_def, evalWord_singleton]

/-- Helper: if `M.σ` and `M.α` stabilize `{d, M.α d}` in a connected map, then every dart lies in
`{d, M.α d}`. -/
private lemma mem_pair_of_closed (M : CombMap) (hiso : IsEmpty M.Iso) (hconn : M.numComps = 1)
    (d : M.Dart) (hσd : M.σ d = d ∨ M.σ d = M.α d)
    (hσad : M.σ (M.α d) = d ∨ M.σ (M.α d) = M.α d) (x : M.Dart) :
    x = d ∨ x = M.α d := by
  have hclosed : ∀ a b : M.Dart, Relation.EqvGen (fun u v ↦ M.α u = v ∨ M.σ u = v) a b →
      ((a = d ∨ a = M.α d) ↔ (b = d ∨ b = M.α d)) := fun a b hr ↦ by
    induction hr with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact ⟨fun h ↦ h.elim (fun e ↦ Or.inr (e ▸ rfl))
            (fun e ↦ Or.inl (e ▸ M.α_involution d)),
          fun h ↦ h.elim (fun e ↦ Or.inr (by rw [← e, M.α_involution]))
            (fun e ↦ Or.inl (M.α.injective e))⟩
      · refine ⟨fun h ↦ h.elim (fun e ↦ e ▸ hσd) (fun e ↦ e ▸ hσad), fun hv ↦ ?_⟩
        by_contra hu; push Not at hu
        have h1 : ∀ z, z = d ∨ z = M.α d → M.σ z = d ∨ M.σ z = M.α d :=
          fun z hz ↦ hz.elim (fun e ↦ e ▸ hσd) (fun e ↦ e ▸ hσad)
        have hinv : M.σ d ≠ M.σ (M.α d) := fun e ↦ M.α_no_fix d (M.σ.injective e).symm
        rcases hσd with ha | ha <;> rcases hσad with hb | hb <;> rcases hv with hc | hc
        · exact hu.1 (M.σ.injective (hc.trans ha.symm))
        · exact hinv (ha.trans hb.symm)
        · exact hu.1 (M.σ.injective (hc.trans ha.symm))
        · exact hu.2 (M.σ.injective (hc.trans hb.symm))
        · exact hu.2 (M.σ.injective (hc.trans hb.symm))
        · exact hu.1 (M.σ.injective (hc.trans ha.symm))
        · exact hinv (ha.trans hb.symm)
        · exact hu.1 (M.σ.injective (hc.trans ha.symm))
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact (hclosed d x (compSetoid_all M hiso hconn d x)).mp (Or.inl rfl)

/-- Deleting an edge preserves `φ`-iterations and `cycleLen` on faces disjoint from
`{faceOf M d, faceOf M (M.α d)}`. -/
theorem deleteEdge_untouched_face_pow (M : CombMap) (d : M.Dart)
    (x : (M.deleteEdge d).Dart) (h1 : faceOf M x.val.val ≠ faceOf M d)
    (h2 : faceOf M x.val.val ≠ faceOf M (M.α d)) :
    (∀ k : ℕ, (((M.deleteEdge d).φ ^ k) x).val.val = (M.φ ^ k) x.val.val) ∧
    cycleLen (M.deleteEdge d).φ x = cycleLen M.φ x.val.val := by
  have hpow : ∀ k : ℕ, (((M.deleteEdge d).φ ^ k) x).val.val = (M.φ ^ k) x.val.val := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]
      exact deleteEdge_φ_eq_of_ne M d _
        (fun h ↦ h1 (by rw [← faceOf_pow_φ M k x.val.val, ← ih, ← faceOf_φ M, h]))
        (fun h ↦ h2 (by rw [← faceOf_pow_φ M k x.val.val, ← ih, ← faceOf_φ M, h]))
  have hcl : cycleLen (M.deleteEdge d).φ x = cycleLen M.φ x.val.val := by
    have hle1 : cycleLen (M.deleteEdge d).φ x ≤ cycleLen M.φ x.val.val := by
      by_contra hgt
      exact cycleLen_minimal (M.deleteEdge d).φ x (cycleLen_pos M.φ x.val.val) (by omega)
        (Subtype.ext (Subtype.ext ((hpow _).trans (pow_cycleLen M.φ x.val.val))))
    have hle2 : cycleLen M.φ x.val.val ≤ cycleLen (M.deleteEdge d).φ x := by
      by_contra hgt
      exact cycleLen_minimal M.φ x.val.val (cycleLen_pos (M.deleteEdge d).φ x) (by omega)
        ((hpow _).symm.trans (congrArg (fun z : (M.deleteEdge d).Dart ↦ z.val.val)
          (pow_cycleLen (M.deleteEdge d).φ x)))
    omega
  exact ⟨hpow, hcl⟩

/-- Helper: deleting an edge preserves `mapFaceWord` on untouched faces. -/
private lemma deleteEdge_untouched_face_word (M : CombMap) (d : M.Dart) (lbl : M.Dart → S × Bool)
    (x : (M.deleteEdge d).Dart) (h1 : faceOf M x.val.val ≠ faceOf M d)
    (h2 : faceOf M x.val.val ≠ faceOf M (M.α d)) :
    mapFaceWord (M.deleteEdge d) (fun z ↦ lbl z.val.val) x = mapFaceWord M lbl x.val.val := by
  obtain ⟨hpow, hcl⟩ := deleteEdge_untouched_face_pow M d x h1 h2
  unfold mapFaceWord; rw [hcl]
  exact List.ext_getElem (by simp) fun i _ _ ↦ by
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    exact congrArg lbl (hpow i)

/-- Core induction for `exists_vertex_eval`: any connected planar map with `IsEmpty M.Iso` whose
interior faces evaluate to `1` in `P.PGroup` admits a vertex potential `ψ`. -/
private lemma exists_vertex_eval_aux :
    ∀ (n : ℕ) (M : CombMap) (_hcard : Fintype.card M.Dart = n) (_hiso : IsEmpty M.Iso)
      (_hconn : M.numComps = 1) (_hpl : M.eulerChar = 2)
      (fExt : Quotient (orbitSetoid M.φ)) (lbl : M.Dart → S × Bool)
      (_lbl_α : ∀ d : M.Dart, lbl (M.α d) = flipLetter (lbl d))
      (_hfaces : ∀ d : M.Dart, faceOf M d ≠ fExt → P.evalGroup (mapFaceWord M lbl d) = 1),
      ∃ ψ : Quotient (orbitSetoid M.σ) → P.PGroup,
        ∀ d : M.Dart,
          ψ (vertOf M (M.α d)) = ψ (vertOf M d) * P.mkQuot (evalLetter (lbl d)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    classical
    intro M hcard hiso hconn hpl fExt lbl lbl_α hfaces
    have hV_eq : M.numVerts = Fintype.card (Quotient (orbitSetoid M.σ)) := by
      change numCycles M.σ + Fintype.card M.Iso = _
      rw [Fintype.card_eq_zero, add_zero, numCycles_def, Nat.card_eq_fintype_card]
    have hF_eq : M.numFaces = Fintype.card (Quotient (orbitSetoid M.φ)) := by
      change numCycles M.φ + Fintype.card M.Iso = _
      rw [Fintype.card_eq_zero, add_zero, numCycles_def, Nat.card_eq_fintype_card]
    by_cases hF2 : 2 ≤ M.numFaces
    · obtain ⟨dExt, hdExt⟩ := Quotient.exists_rep fExt
      change faceOf M dExt = fExt at hdExt
      have hex_int : ∃ x : M.Dart, faceOf M x ≠ fExt := by
        by_contra hall; push Not at hall
        have hle1 : Fintype.card (Quotient (orbitSetoid M.φ)) ≤ 1 :=
          Fintype.card_le_one_iff.mpr fun a b ↦
            Quotient.inductionOn₂ a b fun x y ↦ (hall x).trans (hall y).symm
        omega
      obtain ⟨x₀, hx₀⟩ := hex_int
      have hex_bd : ∃ d : M.Dart, faceOf M d ≠ fExt ∧ faceOf M (M.α d) = fExt := by
        by_contra hnone; push Not at hnone
        have hstep : ∀ a b : M.Dart,
            Relation.EqvGen (fun u v ↦ M.α u = v ∨ M.σ u = v) a b →
            (faceOf M a = fExt ↔ faceOf M b = fExt) := fun a b hr ↦ by
          induction hr with
          | rel u v huv =>
            rcases huv with rfl | rfl
            · exact ⟨fun hu ↦ by by_contra hv; exact hnone (M.α u) hv (by rwa [M.α_involution]),
                fun hv ↦ by by_contra hu; exact hnone u hu hv⟩
            · have hφ : faceOf M (M.α u) = faceOf M (M.σ u) := by
                rw [← faceOf_φ M (M.α u), CombMap.φ_apply, M.α_involution]
              exact ⟨fun hu ↦ by
                  rw [← hφ]; by_contra hv
                  exact hnone (M.α u) hv (by rw [M.α_involution]; exact hu),
                fun hv ↦ by by_contra hu; exact hnone u hu (hφ.trans hv)⟩
          | refl _ => exact Iff.rfl
          | symm _ _ _ ih' => exact ih'.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        exact hx₀ ((hstep x₀ dExt (compSetoid_all M hiso hconn x₀ dExt)).mpr hdExt)
      obtain ⟨d, hfd, hfad⟩ := hex_bd
      have hdiff : ¬ M.φ.SameCycle d (M.α d) := fun hsc ↦
        hfd (((faceOf_eq_iff M d (M.α d)).mpr hsc).trans hfad)
      have hσd : M.σ d ≠ d := fun hfix ↦
        hdiff (((sameCycle_iff_exists_nat_pow M.φ (M.α d) d).mpr
          ⟨1, by rw [pow_one, CombMap.φ_apply, M.α_involution]; exact hfix⟩).symm)
      have hσad : M.σ (M.α d) ≠ M.α d := fun hfix ↦
        hdiff ((sameCycle_iff_exists_nat_pow M.φ d (M.α d)).mpr
          ⟨1, by rw [pow_one, CombMap.φ_apply]; exact hfix⟩)
      by_cases hloop : M.σ (M.α d) = d ∧ M.σ d = M.α d
      · have hpair : ∀ x : M.Dart, x = d ∨ x = M.α d :=
          mem_pair_of_closed M hiso hconn d (Or.inr hloop.2) (Or.inl hloop.1)
        have hφd : M.φ d = d := by rw [CombMap.φ_apply]; exact hloop.1
        have hcl : cycleLen M.φ d = 1 := by
          have hp := cycleLen_pos M.φ d
          by_contra hne1
          exact cycleLen_minimal M.φ d (j := 1) Nat.zero_lt_one (by omega) (by simpa using hφd)
        have h1d : P.mkQuot (evalLetter (lbl d)) = 1 := by
          have h := hfaces d hfd
          unfold mapFaceWord at h; rw [hcl] at h
          simpa [GraphicalPresentation.evalGroup_def, evalWord_singleton] using h
        have h1ad : P.mkQuot (evalLetter (lbl (M.α d))) = 1 := by
          rw [lbl_α, evalLetter_flipLetter, map_inv, h1d, inv_one]
        exact ⟨fun _ ↦ 1, fun x ↦ by rcases hpair x with rfl | rfl <;> simp [h1d, h1ad]⟩
      · set M' := M.deleteEdge d
        have hiso' : IsEmpty M'.Iso := deleteEdge_isEmpty_iso M d hiso hσd hσad hloop
        have hdel := M.planar_deleteEdge_diffFace d (by rw [hpl, hconn]; norm_num) hdiff
        have hconn' : M'.numComps = 1 := by
          change (M.deleteEdge d).numComps = 1; rw [hdel.1, hconn]
        have hpl' : M'.eulerChar = 2 := by
          change (M.deleteEdge d).eulerChar = 2; rw [hdel.2, hconn']; norm_num
        have hcard_lt : Fintype.card M'.Dart < n := by
          have h1 : Fintype.card M'.Dart = Fintype.card (M.deleteEdge d).Dart := rfl
          have := deleteEdge_card_dart M d; omega
        have hex_ext : ∃ x₀ : M'.Dart,
            faceOf M x₀.val.val = faceOf M d ∨ faceOf M x₀.val.val = fExt := by
          by_cases h1 : M.φ d = d
          · have h2 : M.φ (M.α d) ≠ M.α d := fun h ↦
              hloop ⟨by rwa [CombMap.φ_apply] at h1,
                     by rwa [CombMap.φ_apply, M.α_involution] at h⟩
            have h3 : M.φ (M.α d) ≠ d := fun h ↦
              hσd (by rwa [CombMap.φ_apply, M.α_involution] at h)
            exact ⟨⟨⟨M.φ (M.α d), h3⟩, h2⟩,
              Or.inr ((faceOf_φ M (M.α d)).trans hfad)⟩
          · exact ⟨⟨⟨M.φ d, h1⟩,
                fun h ↦ hσad (by rw [← CombMap.φ_apply]; exact h)⟩,
              Or.inl (faceOf_φ M d)⟩
        obtain ⟨xExt, hxExt⟩ := hex_ext
        let fExt' := faceOf M' xExt
        have hfExt'_of_mem : ∀ y : M'.Dart,
            (faceOf M y.val.val = faceOf M d ∨ faceOf M y.val.val = fExt) →
                faceOf M' y = fExt' := by
          have hall : ∀ y : M'.Dart, (faceOf M y.val.val = faceOf M d ∨ faceOf M y.val.val = fExt) →
              (M.φ * Equiv.swap d (M.α d)).SameCycle y.val.val d := fun y hy ↦ by
            let ψ := M.φ * Equiv.swap d (M.α d)
            have hψ_step : ∀ z : M.Dart, z ≠ d → z ≠ M.α d → ψ z = M.φ z := by
              intro z hz1 hz2
              simp [ψ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hz1 hz2]
            have hto_d_or_ad : ∀ (u : M.Dart) (t : M.Dart), (t = d ∨ t = M.α d) →
                M.φ.SameCycle u t → ψ.SameCycle u d := by
              intro u t ht hsc
              rcases (sameCycle_iff_exists_nat_pow M.φ u t).mp hsc with ⟨k, hk⟩
              have hreach : ∃ j ≤ k, ((M.φ ^ j) u = d ∨ (M.φ ^ j) u = M.α d) ∧
                  ∀ m < j, (M.φ ^ m) u ≠ d ∧ (M.φ ^ m) u ≠ M.α d := by
                classical
                let S := (Finset.range (k + 1)).filter fun m ↦
                  (M.φ ^ m) u = d ∨ (M.φ ^ m) u = M.α d
                have hSne : S.Nonempty := ⟨k, Finset.mem_filter.mpr
                  ⟨Finset.mem_range.mpr (Nat.lt_succ_self k), hk ▸ ht⟩⟩
                let j := S.min' hSne
                have hj := Finset.mem_filter.mp (S.min'_mem hSne)
                refine ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj.1), hj.2, fun m hm ↦ ?_⟩
                have hnot : m ∉ S := fun hmS ↦ by
                  have := S.min'_le m hmS; omega
                simp only [S, Finset.mem_filter, Finset.mem_range, not_and, not_or] at hnot
                exact hnot (by have := Finset.mem_range.mp hj.1; omega)
              obtain ⟨j, _, hj_hit, hj_min⟩ := hreach
              have hψ_pow : (ψ ^ j) u = (M.φ ^ j) u := by
                have haux : ∀ m ≤ j, (ψ ^ m) u = (M.φ ^ m) u := fun m ↦ by
                  induction m with
                  | zero => intro _; rfl
                  | succ m ihm =>
                    intro hm
                    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply,
                      ihm (by omega)]
                    exact hψ_step _ (hj_min m (by omega)).1 (hj_min m (by omega)).2
                exact haux j le_rfl
              have hsc_j : ψ.SameCycle u ((M.φ ^ j) u) :=
                (sameCycle_iff_exists_nat_pow ψ u _).mpr ⟨j, hψ_pow⟩
              rcases hj_hit with hd_eq | had_eq
              · exact hd_eq ▸ hsc_j
              · have hψ_ad : ψ (M.α d) = M.φ d := by simp [ψ, Equiv.Perm.mul_apply]
                have hsc_d_ad : ψ.SameCycle (M.α d) d := by
                  rcases (sameCycle_iff_exists_nat_pow M.φ (M.φ d) d).mp
                      ((sameCycle_iff_exists_nat_pow M.φ d (M.φ d)).mpr
                        ⟨1, by rw [pow_one]⟩).symm with ⟨r, hr⟩
                  have hne_ad : ∀ m, (M.φ ^ m) (M.φ d) ≠ M.α d := fun m h ↦
                    hdiff ((sameCycle_iff_exists_nat_pow M.φ d (M.α d)).mpr
                      ⟨m + 1, by rw [← h, pow_succ, Equiv.Perm.mul_apply]⟩)
                  let T := (Finset.range (r + 1)).filter fun m ↦ (M.φ ^ m) (M.φ d) = d
                  have hTne : T.Nonempty := ⟨r, Finset.mem_filter.mpr
                    ⟨Finset.mem_range.mpr (Nat.lt_succ_self r), hr⟩⟩
                  let j₀ := T.min' hTne
                  have hj₀ := Finset.mem_filter.mp (T.min'_mem hTne)
                  have hpow0 : ∀ m ≤ j₀,
                      (ψ ^ m) (M.φ d) = (M.φ ^ m) (M.φ d) := fun m ↦ by
                    induction m with
                    | zero => intro _; rfl
                    | succ m ihm =>
                      intro hm
                      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply,
                        ihm (by omega)]
                      have hne_d : (M.φ ^ m) (M.φ d) ≠ d := fun heq ↦ by
                        have hjlt := Finset.mem_range.mp hj₀.1
                        have hle := T.min'_le m (Finset.mem_filter.mpr
                          ⟨Finset.mem_range.mpr (by omega), heq⟩)
                        omega
                      exact hψ_step _ hne_d (hne_ad m)
                  refine (sameCycle_iff_exists_nat_pow ψ (M.α d) d).mpr ⟨j₀ + 1, ?_⟩
                  rw [pow_succ, Equiv.Perm.mul_apply, hψ_ad, hpow0 j₀ le_rfl, hj₀.2]
                exact (had_eq ▸ hsc_j).trans hsc_d_ad
            rcases hy with h1 | h2
            · exact hto_d_or_ad y.val.val d (Or.inl rfl) ((faceOf_eq_iff M y.val.val d).mp h1)
            · exact hto_d_or_ad y.val.val (M.α d) (Or.inr rfl)
                ((faceOf_eq_iff M y.val.val (M.α d)).mp (h2.trans hfad.symm))
          intro y hy
          exact Quotient.sound ((deleteEdge_φ_sameCycle_iff M d y xExt).mpr
            ((hall y hy).trans (hall xExt hxExt).symm))
        have hfaces' : ∀ x : M'.Dart, faceOf M' x ≠ fExt' →
            P.evalGroup (mapFaceWord M' (fun z ↦ lbl z.val.val) x) = 1 := fun x hx ↦ by
          have h1 : faceOf M x.val.val ≠ faceOf M d := fun h ↦ hx (hfExt'_of_mem x (Or.inl h))
          have h2 : faceOf M x.val.val ≠ fExt := fun h ↦ hx (hfExt'_of_mem x (Or.inr h))
          rw [deleteEdge_untouched_face_word M d lbl x h1 (hfad.symm ▸ h2)]
          exact hfaces x.val.val h2
        obtain ⟨ψ', hψ'⟩ := ih (Fintype.card M'.Dart) hcard_lt M' rfl hiso' hconn' hpl'
          fExt' (fun z ↦ lbl z.val.val) (fun z ↦ lbl_α z.val.val) hfaces'
        have hex_rep : ∀ v : Quotient (orbitSetoid M.σ),
            ∃ x : M'.Dart, vertOf M x.val.val = v := by
          intro v; refine Quotient.inductionOn v fun u ↦ ?_
          change ∃ x : M'.Dart, vertOf M x.val.val = vertOf M u
          by_cases hu : u ≠ d ∧ u ≠ M.α d
          · exact ⟨⟨⟨u, hu.1⟩, hu.2⟩, rfl⟩
          · push Not at hu
            by_cases hud : u = d
            · rcases hud with rfl
              by_cases hsd : M.σ u = M.α u
              · have hne1 : M.σ (M.α u) ≠ u := fun h ↦ hloop ⟨h, hsd⟩
                exact ⟨⟨⟨M.σ (M.α u), hne1⟩, hσad⟩,
                  by rw [vertOf_σ, ← hsd, vertOf_σ]⟩
              · exact ⟨⟨⟨M.σ u, hσd⟩, hsd⟩, vertOf_σ M u⟩
            · have huad : u = M.α d := hu hud
              rw [huad]
              by_cases hsad : M.σ (M.α d) = d
              · have hne2 : M.σ d ≠ M.α d := fun h ↦ hloop ⟨hsad, h⟩
                exact ⟨⟨⟨M.σ d, hσd⟩, hne2⟩,
                  (vertOf_σ M d).trans ((congrArg (vertOf M) hsad.symm).trans
                    (vertOf_σ M (M.α d)))⟩
              · exact ⟨⟨⟨M.σ (M.α d), hsad⟩, hσad⟩, vertOf_σ M (M.α d)⟩
        let ψ : Quotient (orbitSetoid M.σ) → P.PGroup :=
          fun v ↦ ψ' (vertOf M' (hex_rep v).choose)
        have hψ_val : ∀ x : M'.Dart, ψ (vertOf M x.val.val) = ψ' (vertOf M' x) := fun x ↦ by
          dsimp only [ψ]
          have hsame : M.σ.SameCycle (hex_rep (vertOf M x.val.val)).choose.val.val x.val.val :=
            Quotient.exact (hex_rep (vertOf M x.val.val)).choose_spec
          exact congrArg ψ' (Quotient.sound ((deleteEdge_σ_sameCycle_iff M d _ x).mpr hsame))
        have hψ_ne : ∀ u : M.Dart, u ≠ d → u ≠ M.α d →
            ψ (vertOf M (M.α u)) = ψ (vertOf M u) * P.mkQuot (evalLetter (lbl u)) := by
          intro u hu1 hu2
          let x : M'.Dart := ⟨⟨u, hu1⟩, hu2⟩
          have h1 := hψ' x
          have hα : (M'.α x).val.val = M.α u := rfl
          rw [← hψ_val x, ← hψ_val (M'.α x), hα] at h1; exact h1
        have hψ_d : ψ (vertOf M (M.α d)) = ψ (vertOf M d) * P.mkQuot (evalLetter (lbl d)) := by
          set Lf := cycleLen M.φ d
          have hLf_pos : 0 < Lf := cycleLen_pos M.φ d
          by_cases hLf1 : Lf = 1
          · have hφd : M.φ d = d := by
              have h : (M.φ ^ Lf) d = d := pow_cycleLen M.φ d
              rwa [hLf1, pow_one] at h
            have hv : vertOf M (M.α d) = vertOf M d := by
              rw [← vertOf_σ M (M.α d), ← CombMap.φ_apply, hφd]
            have h1d : P.mkQuot (evalLetter (lbl d)) = 1 := by
              have h := hfaces d hfd
              unfold mapFaceWord at h; rw [show cycleLen M.φ d = 1 from hLf1] at h
              simpa [GraphicalPresentation.evalGroup_def, evalWord_singleton] using h
            rw [hv, h1d, mul_one]
          · have htele : ∀ k ≤ Lf - 1, ψ (vertOf M ((M.φ ^ (k + 1)) d)) =
                ψ (vertOf M (M.φ d)) * P.evalGroup
                  ((List.finRange k).map fun i ↦ lbl ((M.φ ^ (i.val + 1)) d)) := by
              intro k; induction k with
              | zero => intro _; simp
              | succ k ihk =>
                intro hk
                have hne_d : (M.φ ^ (k + 1)) d ≠ d := fun h ↦
                  cycleLen_minimal M.φ d (j := k + 1) (by omega) (by omega) h
                have hne_ad : (M.φ ^ (k + 1)) d ≠ M.α d := fun h ↦
                  hdiff ((sameCycle_iff_exists_nat_pow M.φ d (M.α d)).mpr ⟨k + 1, h⟩)
                have hstep := hψ_ne ((M.φ ^ (k + 1)) d) hne_d hne_ad
                have hv : vertOf M ((M.φ ^ (k + 2)) d) = vertOf M (M.α ((M.φ ^ (k + 1)) d)) := by
                  rw [pow_succ', Equiv.Perm.mul_apply, CombMap.φ_apply]; exact vertOf_σ M _
                rw [hv, hstep, ihk (by omega), List.finRange_succ_last, List.map_append,
                  List.map_singleton, List.map_map, P.evalGroup_append, mul_assoc]
                simp [Function.comp_def, GraphicalPresentation.evalGroup_def, evalWord_singleton]
            have hfull := htele (Lf - 1) le_rfl
            have hLf_eq : Lf - 1 + 1 = Lf := by omega
            rw [hLf_eq, pow_cycleLen M.φ d] at hfull
            have hfw_split : mapFaceWord M lbl d =
                [lbl d] ++ (List.finRange (Lf - 1)).map fun i ↦ lbl ((M.φ ^ (i.val + 1)) d) := by
              unfold mapFaceWord
              refine List.ext_getElem (by simp; omega) fun i h1 _ ↦ ?_
              rcases i with _ | i <;> simp
            have hprod1 : P.mkQuot (evalLetter (lbl d)) *
                P.evalGroup ((List.finRange (Lf - 1)).map fun i ↦ lbl ((M.φ ^ (i.val + 1)) d)) =
                1 := by
              have h := hfaces d hfd
              rw [hfw_split, P.evalGroup_append] at h
              simpa [GraphicalPresentation.evalGroup_def, evalWord_singleton] using h
            have hv_φ : vertOf M (M.φ d) = vertOf M (M.α d) := by
              rw [CombMap.φ_apply]; exact vertOf_σ M _
            rw [hv_φ] at hfull
            have h1 := congrArg (· * P.mkQuot (evalLetter (lbl d))) hfull
            have hinv : P.evalGroup ((List.finRange (Lf - 1)).map fun i ↦
                lbl ((M.φ ^ (i.val + 1)) d)) = (P.mkQuot (evalLetter (lbl d)))⁻¹ :=
              eq_inv_of_mul_eq_one_right hprod1
            rw [hinv, mul_assoc, inv_mul_cancel, mul_one] at h1
            exact h1.symm
        refine ⟨ψ, fun u ↦ ?_⟩
        by_cases hu1 : u = d
        · subst hu1; exact hψ_d
        · by_cases hu2 : u = M.α d
          · subst hu2
            rw [M.α_involution, lbl_α, evalLetter_flipLetter, map_inv, hψ_d, mul_assoc,
              mul_inv_cancel, mul_one]
          · exact hψ_ne u hu1 hu2
    · -- Case 2: `M.numFaces = 1` (planar tree: every vertex sum gives a degree-1 leaf).
      have hF1 : M.numFaces = 1 := by
        have hpos : 0 < M.numFaces := by
          rw [hF_eq]; exact Fintype.card_pos_iff.mpr ⟨fExt⟩
        omega
      have hex_leaf : ∃ d : M.Dart, M.σ d = d := by
        by_contra hno; push Not at hno
        have hsum_deg : ∑ v : Quotient (orbitSetoid M.σ), vertDeg M v = 2 * M.numEdges := by
          have hfib : ∀ v : Quotient (orbitSetoid M.σ),
              vertDeg M v = (Finset.univ.filter fun x : M.Dart ↦ vertOf M x = v).card :=
            fun v ↦ Quotient.inductionOn v fun x ↦ by
              change vertDeg M (vertOf M x) = _
              rw [vertDeg_eq_cycleLen, cycleLen_eq_card_orbit]; congr 1
          have h1 : ∑ v : Quotient (orbitSetoid M.σ), vertDeg M v = Fintype.card M.Dart := by
            simp_rw [hfib]
            rw [← Finset.card_biUnion]
            · rw [show (Finset.univ.biUnion fun v ↦
                  Finset.univ.filter fun x : M.Dart ↦ vertOf M x = v) = Finset.univ by
                ext x; simp, Finset.card_univ]
            · intro v₁ _ v₂ _ hne
              exact Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ hne (h1.symm.trans h2)
          rw [h1, M.two_mul_numEdges]
        have hge2V : 2 * M.numVerts ≤ ∑ v : Quotient (orbitSetoid M.σ), vertDeg M v := by
          rw [hV_eq, ← Finset.card_univ, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun v _ ↦ Quotient.inductionOn v fun x ↦
            two_le_vertDeg_of_σ_ne M x (hno x)
        have hχ : (M.numVerts : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ) = 2 := hpl
        omega
      obtain ⟨d, hσd⟩ := hex_leaf
      by_cases hσad : M.σ (M.α d) = M.α d
      · have hpair : ∀ x : M.Dart, x = d ∨ x = M.α d :=
          mem_pair_of_closed M hiso hconn d (Or.inl hσd) (Or.inr hσad)
        have hv_ne : vertOf M d ≠ vertOf M (M.α d) := fun heq ↦ by
          rcases (sameCycle_iff_exists_nat_pow M.σ d (M.α d)).mp (Quotient.exact heq) with
            ⟨k, hk⟩
          have hpow : ∀ m, (M.σ ^ m) d = d := fun m ↦ by
            induction m with
            | zero => rfl
            | succ m ihm => rw [pow_succ', Equiv.Perm.mul_apply, ihm, hσd]
          exact M.α_no_fix d (hk.symm.trans (hpow k))
        let ψ : Quotient (orbitSetoid M.σ) → P.PGroup :=
          fun v ↦ if v = vertOf M d then 1 else P.mkQuot (evalLetter (lbl d))
        refine ⟨ψ, fun x ↦ ?_⟩
        rcases hpair x with rfl | rfl
        · simp [ψ, hv_ne.symm]
        · simp [ψ, hv_ne.symm, M.α_involution, lbl_α]
      · set e := M.α d
        have hσe : M.σ e ≠ e := hσad
        have hσae : M.σ (M.α e) = M.α e := by rw [M.α_involution]; exact hσd
        have hφe : M.φ e = M.α e := by rw [CombMap.φ_apply]; exact hσae
        set M' := (M.deleteEdge e).dropIso
        have hsc_e : M.φ.SameCycle e (M.α e) :=
          (sameCycle_iff_exists_nat_pow M.φ e (M.α e)).mpr ⟨1, by simpa using hφe⟩
        have hdel := M.planar_deleteEdge_sameFace e (by rw [hpl, hconn]; norm_num) hsc_e
        have hiso1 := deleteEdge_card_iso_of_spur M e hiso hσe hσae
        have hdrop := (M.deleteEdge e).dropIso_invariants
        have hconn' : M'.numComps = 1 := by
          have h1 : M'.numComps + Fintype.card (M.deleteEdge e).Iso =
              (M.deleteEdge e).numComps := hdrop.2.2.2.1
          omega
        have hpl' : M'.eulerChar = 2 := by
          have h1 : (M.deleteEdge e).eulerChar = 4 := by rw [hdel.2, hdel.1, hconn]; norm_num
          have h2 : M'.eulerChar + 2 * (Fintype.card (M.deleteEdge e).Iso : ℤ) =
              (M.deleteEdge e).eulerChar := hdrop.2.2.2.2
          omega
        have hcard_lt : Fintype.card M'.Dart < n := by
          have : Fintype.card M'.Dart = Fintype.card (M.deleteEdge e).Dart := rfl
          have := deleteEdge_card_dart M e; omega
        have hF'_eq : M'.numFaces = 1 := by
          have hFdel := M.deleteEdge_numFaces_of_sameCycle e hsc_e
          have h1 : M'.numFaces + Fintype.card (M.deleteEdge e).Iso =
              (M.deleteEdge e).numFaces := hdrop.2.2.1
          omega
        have hne_ad : M.σ e ≠ M.α e := fun h ↦
          M.α_no_fix e (M.σ.injective (h.trans hσae.symm)).symm
        let repE : M'.Dart := ⟨⟨M.σ e, hσe⟩, hne_ad⟩
        have hfaces' : ∀ x : M'.Dart, faceOf M' x ≠ faceOf M' repE →
            P.evalGroup (mapFaceWord M' (fun z ↦ lbl z.val.val) x) = 1 := fun x hx ↦ by
          exfalso
          have hF'c : Fintype.card (Quotient (orbitSetoid M'.φ)) = 1 := by
            have h1 : M'.numFaces = Fintype.card (Quotient (orbitSetoid M'.φ)) := by
              change numCycles M'.φ + Fintype.card M'.Iso = _
              have hi : IsEmpty M'.Iso := (M.deleteEdge e).dropIso_isEmpty_iso
              rw [@Fintype.card_eq_zero _ _ hi, add_zero, numCycles_def, Nat.card_eq_fintype_card]
            omega
          exact hx (Fintype.card_le_one_iff.mp (by omega) _ _)
        obtain ⟨ψ', hψ'⟩ := ih (Fintype.card M'.Dart) hcard_lt M' rfl
          (M.deleteEdge e).dropIso_isEmpty_iso hconn' hpl' (faceOf M' repE)
          (fun z ↦ lbl z.val.val) (fun z ↦ lbl_α z.val.val) hfaces'
        have hex_rep : ∀ v : Quotient (orbitSetoid M.σ),
            v ≠ vertOf M d → ∃ x : M'.Dart, vertOf M x.val.val = v := by
          intro v hv; refine Quotient.inductionOn v (fun u hu ↦ ?_) hv
          change vertOf M u ≠ vertOf M d at hu
          have hne_d : u ≠ d := fun h ↦ hu (by rw [h])
          by_cases hue : u = e
          · subst hue; exact ⟨repE, vertOf_σ M e⟩
          · exact ⟨⟨⟨u, hue⟩, by rw [M.α_involution]; exact hne_d⟩, rfl⟩
        let ψ : Quotient (orbitSetoid M.σ) → P.PGroup := fun v ↦
          if hv : v = vertOf M d then ψ' (vertOf M' repE) * P.mkQuot (evalLetter (lbl e))
          else ψ' (vertOf M' (hex_rep v hv).choose)
        have hv_ne_d : ∀ x : M'.Dart, vertOf M x.val.val ≠ vertOf M d := fun x hx ↦ by
          rcases (sameCycle_iff_exists_nat_pow M.σ d x.val.val).mp (Quotient.exact hx.symm) with
            ⟨k, hk⟩
          have hpow : ∀ m, (M.σ ^ m) d = d := fun m ↦ by
            induction m with
            | zero => rfl
            | succ m ihm => rw [pow_succ', Equiv.Perm.mul_apply, ihm, hσd]
          have hxd : x.val.val = d := hk.symm.trans (hpow k)
          exact x.property (by rw [hxd, M.α_involution])
        have hψ_val : ∀ x : M'.Dart, ψ (vertOf M x.val.val) = ψ' (vertOf M' x) := fun x ↦ by
          dsimp only [ψ]; simp only [hv_ne_d x, ↓reduceDIte]
          have hsame : M.σ.SameCycle (hex_rep (vertOf M x.val.val)
              (hv_ne_d x)).choose.val.val x.val.val :=
            Quotient.exact (hex_rep (vertOf M x.val.val) (hv_ne_d x)).choose_spec
          exact congrArg ψ' (Quotient.sound ((deleteEdge_σ_sameCycle_iff M e _ x).mpr hsame))
        have hψ_e : ψ (vertOf M (M.α e)) = ψ (vertOf M e) * P.mkQuot (evalLetter (lbl e)) := by
          have hv1 : vertOf M (M.α e) = vertOf M d := by rw [M.α_involution]
          have hv2 : vertOf M e = vertOf M repE.val.val := (vertOf_σ M e).symm
          rw [hv1, hv2, hψ_val repE]
          dsimp only [ψ]; simp
        refine ⟨ψ, fun u ↦ ?_⟩
        by_cases hue : u = e
        · subst hue; exact hψ_e
        · by_cases hud : u = M.α e
          · subst hud
            rw [M.α_involution, lbl_α, evalLetter_flipLetter, map_inv, hψ_e, mul_assoc,
              mul_inv_cancel, mul_one]
          · let x : M'.Dart := ⟨⟨u, hue⟩, hud⟩
            have h1 := hψ' x
            have hα : (M'.α x).val.val = M.α u := rfl
            rw [← hψ_val x, ← hψ_val (M'.α x), hα] at h1; exact h1

/-- **Vertex Potential Theorem**: every combinatorial disc diagram `D : ThetaDiagram P` admits a
group-valued vertex potential `ψ : V(D) → P.PGroup` consistent with all dart labels. -/
theorem exists_vertex_eval (D : ThetaDiagram P) :
    ∃ ψ : Quotient (orbitSetoid D.M.σ) → P.PGroup,
      ∀ d : D.M.Dart,
        ψ (vertOf D.M (D.M.α d)) = ψ (vertOf D.M d) * P.mkQuot (evalLetter (D.lbl d)) := by
  refine exists_vertex_eval_aux (Fintype.card D.M.Dart) D.M rfl D.hiso D.hconn D.hpl D.fExt
    D.lbl D.lbl_α fun d hd ↦ ?_
  set f := faceOf D.M d
  set L := cycleLen D.M.φ d
  have hfw := D.walkWord_faceWalk f hd d rfl L
  have hcl : D.faceWalk f hd d rfl L 0 = D.faceWalk f hd d rfl L (Fin.last L) := by
    change D.vMap f hd ((D.M.φ ^ 0) d) _ = D.vMap f hd ((D.M.φ ^ L) d) _
    have hcongr : ∀ {x y : D.M.Dart} (_hxy : x = y) (hx : faceOf D.M x = f)
        (hy : faceOf D.M y = f), D.vMap f hd x hx = D.vMap f hd y hy :=
      fun hxy _ _ ↦ by cases hxy; rfl
    exact hcongr (by rw [pow_zero, Equiv.Perm.coe_one, id_eq]; exact (pow_cycleLen D.M.φ d).symm)
      _ _
  have h1 := P.evalGroup_eq_one_of_closed_walk (D.isGraphWalk_faceWalk f hd d rfl L) hcl
  rw [hfw] at h1; exact h1

/-- **Half-Perimeter Geodesic Bound**: for any interior face `f` of `D : ThetaDiagram P` and any
contiguous segment `[a, a + m)` of `D.boundaryWord` (`a + m ≤ D.boundaryWord.length`) whose label
word `(D.boundaryWord.drop a).take m` is a Cayley geodesic in `P.PGroup`, at most `D.faceLen f / 2`
darts of `f` are opposite to boundary darts in `[a, a + m)`. -/
theorem card_face_darts_on_geodesic_le (D : ThetaDiagram P) (f : Quotient (orbitSetoid D.M.φ))
    (a m : ℕ) (ham : a + m ≤ D.boundaryWord.length)
    (hgeo : P.IsGeodesicWord ((D.boundaryWord.drop a).take m))
    [DecidablePred fun d : D.M.Dart ↦ faceOf D.M d = f ∧
      ∃ j : ℕ, j < m ∧ D.M.α d = (D.M.φ ^ (a + j)) D.dStart] :
    2 * (Finset.univ.filter fun d : D.M.Dart ↦ faceOf D.M d = f ∧
      ∃ j : ℕ, j < m ∧ D.M.α d = (D.M.φ ^ (a + j)) D.dStart).card ≤ D.faceLen f := by
  classical
  let SB : Finset D.M.Dart := Finset.univ.filter fun d : D.M.Dart ↦ faceOf D.M d = f ∧
    ∃ j : ℕ, j < m ∧ D.M.α d = (D.M.φ ^ (a + j)) D.dStart
  change 2 * SB.card ≤ D.faceLen f
  by_cases hne : SB.Nonempty
  · obtain ⟨ψ, hψ⟩ := exists_vertex_eval D
    let J : Finset ℕ := (Finset.range m).filter fun j ↦
      faceOf D.M (D.M.α ((D.M.φ ^ (a + j)) D.dStart)) = f
    have hJ_card : SB.card ≤ J.card := by
      refine Finset.card_le_card_of_injOn
        (fun d : D.M.Dart ↦ if h : ∃ j, j < m ∧ D.M.α d = (D.M.φ ^ (a + j)) D.dStart
          then h.choose else 0)
        (fun d hd ↦ ?_) (fun d₁ hd₁ d₂ hd₂ heq ↦ ?_)
      · have hd' := (Finset.mem_filter.mp hd).2
        simp only [hd'.2, ↓reduceDIte]
        have hj := hd'.2.choose_spec
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj.1, ?_⟩
        rw [← hj.2, D.M.α_involution]; exact hd'.1
      · have h1 := (Finset.mem_filter.mp hd₁).2.2
        have h2 := (Finset.mem_filter.mp hd₂).2.2
        simp only [h1, h2, ↓reduceDIte] at heq
        exact D.M.α.injective (h1.choose_spec.2.trans
          ((congrArg (fun j ↦ (D.M.φ ^ (a + j)) D.dStart) heq).trans h2.choose_spec.2.symm))
    have hJne : J.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr hne) hJ_card)
    let j₁ := J.min' hJne
    let j₂ := J.max' hJne
    have hj₁_mem := Finset.mem_filter.mp (J.min'_mem hJne)
    have hj₂_mem := Finset.mem_filter.mp (J.max'_mem hJne)
    have hj₁_lt : j₁ < m := Finset.mem_range.mp hj₁_mem.1
    have hj₂_lt : j₂ < m := Finset.mem_range.mp hj₂_mem.1
    have hj₁₂ : j₁ ≤ j₂ := J.min'_le j₂ (J.max'_mem hJne)
    have hJ_le_span : J.card ≤ j₂ - j₁ + 1 := by
      have hsub : J ⊆ Finset.Icc j₁ j₂ := fun j hj ↦
        Finset.mem_Icc.mpr ⟨J.min'_le j hj, J.le_max' j hj⟩
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    let d₁ := D.M.α ((D.M.φ ^ (a + j₁)) D.dStart)
    let d₂ := D.M.α ((D.M.φ ^ (a + j₂)) D.dStart)
    have hd₁_f : faceOf D.M d₁ = f := hj₁_mem.2
    have hd₂_f : faceOf D.M d₂ = f := hj₂_mem.2
    set span := j₂ - j₁ + 1
    let wSpan := (D.boundaryWord.drop (a + j₁)).take span
    have hwSpan_len : wSpan.length = span := by
      rw [show wSpan = (D.boundaryWord.drop (a + j₁)).take span from rfl,
        List.length_take, List.length_drop]; omega
    have hwSpan_geo : P.IsGeodesicWord wSpan := by
      have heq : wSpan = (((D.boundaryWord.drop a).take m).drop j₁).take span := by
        refine List.ext_getElem (by
          rw [hwSpan_len, List.length_take, List.length_drop, List.length_take, List.length_drop]
          omega) fun i h1 _ ↦ ?_
        simp only [wSpan, List.getElem_take, List.getElem_drop]; congr 1; omega
      rw [heq]; exact hgeo.subword j₁ span
    have hwSpan_eq : wSpan = (List.finRange span).map fun i ↦
        D.lbl ((D.M.φ ^ i.val) ((D.M.φ ^ (a + j₁)) D.dStart)) := by
      refine List.ext_getElem (by rw [hwSpan_len]; simp) fun i h1 _ ↦ ?_
      have hi : i < span := by rwa [hwSpan_len] at h1
      simp only [wSpan, List.getElem_take, List.getElem_drop, List.getElem_map,
        List.getElem_finRange, Fin.cast_mk]
      rw [D.boundaryWord_getElem (by omega), ← Equiv.Perm.mul_apply, ← pow_add,
        show i + (a + j₁) = a + j₁ + i by omega]
    have hψ_bd : ψ (vertOf D.M d₂) =
        ψ (vertOf D.M (D.M.φ d₁)) * P.evalGroup wSpan := by
      have h1 := potential_pow_φ D.M D.lbl ψ hψ ((D.M.φ ^ (a + j₁)) D.dStart) span
      rw [← hwSpan_eq] at h1
      have hv_start : vertOf D.M ((D.M.φ ^ (a + j₁)) D.dStart) = vertOf D.M (D.M.φ d₁) := by
        rw [CombMap.φ_apply,
          show D.M.α d₁ = (D.M.φ ^ (a + j₁)) D.dStart from D.M.α_involution _]
        exact (vertOf_σ D.M _).symm
      have hv_end :
          vertOf D.M ((D.M.φ ^ span) ((D.M.φ ^ (a + j₁)) D.dStart)) = vertOf D.M d₂ := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, show span + (a + j₁) = (a + j₂) + 1 by omega,
          pow_succ', Equiv.Perm.mul_apply, CombMap.φ_apply]
        exact vertOf_σ D.M d₂
      rwa [hv_start, hv_end] at h1
    set Lf := cycleLen D.M.φ (D.M.φ d₁)
    have hLf_eq : Lf = D.faceLen f := by
      rw [← hd₁_f, ← faceOf_φ D.M d₁, D.faceLen_eq_cycleLen]
    have hsame_f : faceOf D.M (D.M.φ d₁) = faceOf D.M d₂ :=
      ((faceOf_φ D.M d₁).trans hd₁_f).trans hd₂_f.symm
    rcases (sameCycle_iff_exists_nat_pow D.M.φ (D.M.φ d₁) d₂).mp
        ((faceOf_eq_iff D.M (D.M.φ d₁) d₂).mp hsame_f) with ⟨r, hr⟩
    let k := r % Lf
    have hk_lt : k < Lf := Nat.mod_lt r (cycleLen_pos D.M.φ _)
    have hk_eq : (D.M.φ ^ k) (D.M.φ d₁) = d₂ := by dsimp only [k]; rw [pow_mod_cycleLen, hr]
    let wFwd := (List.finRange k).map fun i ↦ D.lbl ((D.M.φ ^ i.val) (D.M.φ d₁))
    have hψ_fwd : ψ (vertOf D.M d₂) = ψ (vertOf D.M (D.M.φ d₁)) * P.evalGroup wFwd := by
      rw [← hk_eq]; exact potential_pow_φ D.M D.lbl ψ hψ (D.M.φ d₁) k
    have hev_fwd : P.evalGroup wFwd = P.evalGroup wSpan :=
      mul_left_cancel (hψ_fwd.symm.trans hψ_bd)
    let wBwd := invWord ((List.finRange (Lf - k)).map fun i ↦ D.lbl ((D.M.φ ^ i.val) d₂))
    have hψ_bwd : ψ (vertOf D.M (D.M.φ d₁)) =
        ψ (vertOf D.M d₂) * P.evalGroup ((List.finRange (Lf - k)).map fun i ↦
          D.lbl ((D.M.φ ^ i.val) d₂)) := by
      have hback : (D.M.φ ^ (Lf - k)) d₂ = D.M.φ d₁ := by
        rw [← hk_eq, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt hk_lt)]
        exact pow_cycleLen D.M.φ (D.M.φ d₁)
      rw [← hback]; exact potential_pow_φ D.M D.lbl ψ hψ d₂ (Lf - k)
    have hev_bwd : P.evalGroup wBwd = P.evalGroup wSpan := by
      have h1 : P.evalGroup wSpan *
          P.evalGroup ((List.finRange (Lf - k)).map fun i ↦ D.lbl ((D.M.φ ^ i.val) d₂)) = 1 := by
        apply mul_left_cancel (a := ψ (vertOf D.M (D.M.φ d₁)))
        rw [mul_one, ← mul_assoc, ← hψ_bd, ← hψ_bwd]
      rw [show wBwd = invWord _ from rfl, P.evalGroup_invWord]
      apply mul_right_cancel
        (b := P.evalGroup ((List.finRange (Lf - k)).map fun i ↦ D.lbl ((D.M.φ ^ i.val) d₂)))
      rw [inv_mul_cancel, h1]
    have hle1 : span ≤ k := by
      have h := hwSpan_geo wFwd hev_fwd; rw [hwSpan_len] at h; simpa [wFwd] using h
    have hle2 : span ≤ Lf - k := by
      have h := hwSpan_geo wBwd hev_bwd; rw [hwSpan_len] at h; simpa [wBwd] using h
    have hSB_le : SB.card ≤ span := hJ_card.trans hJ_le_span
    rw [← hLf_eq]; omega
  · have h0 : SB.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
    omega

end VertexPotential

section CyclicReduction

variable {S : Type} {P : GraphicalPresentation S}

/-- `IsCyclicallyReducedWord w` implies Mathlib's `FreeGroup.IsCyclicallyReduced w`. -/
private lemma freeGroup_isCyclicallyReduced_of_isCyclicallyReducedWord
    {w : List (S × Bool)} (h : IsCyclicallyReducedWord w) :
    FreeGroup.IsCyclicallyReduced w := by
  rw [FreeGroup.isCyclicallyReduced_iff]
  refine ⟨freeGroup_isReduced_of_isReducedWord h.1, fun a ha b hb hfst ↦ ?_⟩
  have hpos : 0 < w.length := by
    cases w with
    | nil => simp at hb
    | cons _ _ => simp
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.mem_some_iff] at ha
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos, Option.mem_some_iff] at hb
  subst ha; subst hb
  by_contra hne
  apply h.2 hpos
  exact Prod.ext hfst.symm (by
    cases h1 : (w[0]'hpos).2 <;> cases h2 : (w[w.length - 1]'(by omega)).2 <;>
      simp_all [flipLetter_def])

/-- Rotate the starting dart `D.dStart` of a `ThetaDiagram P` by `s` steps along `D.M.φ`. -/
def rotateStart (D : ThetaDiagram P) (s : ℕ) : ThetaDiagram P :=
  { D with
    dStart := (D.M.φ ^ s) D.dStart
    dStart_mem := (faceOf_pow_φ D.M s D.dStart).trans D.dStart_mem }

/-- Boundary word of `rotateStart D s` equals `D.boundaryWord.rotate s`. -/
@[simp] theorem rotateStart_boundaryWord (D : ThetaDiagram P) (s : ℕ) :
    (rotateStart D s).boundaryWord = D.boundaryWord.rotate s := by
  have hcl : cycleLen D.M.φ ((D.M.φ ^ s) D.dStart) = cycleLen D.M.φ D.dStart :=
    (cycleLen_of_sameCycle D.M.φ
      ((sameCycle_iff_exists_nat_pow D.M.φ D.dStart _).mpr ⟨s, rfl⟩)).symm
  refine List.ext_getElem ?_ fun i h1 _ ↦ ?_
  · rw [ThetaDiagram.boundaryWord_length, List.length_rotate, D.boundaryWord_length]; exact hcl
  · rw [ThetaDiagram.boundaryWord_getElem _ h1, List.getElem_rotate, D.boundaryWord_getElem]
    change D.lbl ((D.M.φ ^ i) ((D.M.φ ^ s) D.dStart)) = _
    rw [← Equiv.Perm.mul_apply, ← pow_add, D.boundaryWord_length, pow_mod_cycleLen]

/-- Given any diagram `D` whose boundary evaluation is conjugate in `FreeGroup S` to a nonempty
cyclically reduced word `w`, produces a reduced, spur-free diagram `D'` with exact boundary word
`w` and `D'.numInteriorFaces ≤ D.numInteriorFaces`. -/
theorem exists_reduced_spurFree_of_isConj (D : ThetaDiagram P) {w : List (S × Bool)}
    (hne : w ≠ []) (hcr : IsCyclicallyReducedWord w)
    (hconj : ∃ g : FreeGroup S, evalWord D.boundaryWord = g * evalWord w * g⁻¹) :
    ∃ D' : ThetaDiagram P, D'.boundaryWord = w ∧ D'.IsReduced ∧ D'.NoSpurs ∧
      D'.numInteriorFaces ≤ D.numInteriorFaces := by
  have hne_of_conj : ∀ {u : List (S × Bool)},
      (∃ g : FreeGroup S, evalWord u = g * evalWord w * g⁻¹) → evalWord u ≠ 1 := by
    rintro u ⟨g, hg⟩ h1; rw [h1] at hg
    have hw1 : evalWord w = 1 := by
      have := congrArg (fun x ↦ g⁻¹ * x * g) hg; simpa [mul_assoc] using this.symm
    exact evalWord_ne_one_of_isReducedWord hne hcr.1 hw1
  have haux : ∀ (n : ℕ) (D : ThetaDiagram P), Fintype.card D.M.Dart = n →
      (∃ g : FreeGroup S, evalWord D.boundaryWord = g * evalWord w * g⁻¹) →
      ∃ D' : ThetaDiagram P, IsCyclicallyReducedWord D'.boundaryWord ∧
        D'.IsReduced ∧ D'.numInteriorFaces ≤ D.numInteriorFaces ∧
        ∃ g : FreeGroup S, evalWord D'.boundaryWord = g * evalWord w * g⁻¹ := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro D hcard hconjD
      have hne1 : evalWord D.boundaryWord ≠ 1 := hne_of_conj hconjD
      by_cases hred : IsReducedWord D.boundaryWord
      · by_cases hnb : D.NoBacktracks
        · by_cases hnm : D.NoInternalMatch
          · by_cases hcrD : IsCyclicallyReducedWord D.boundaryWord
            · exact ⟨D, hcrD, ⟨hnb, hnm⟩, le_rfl, hconjD⟩
            · have hpos : 0 < D.boundaryWord.length := by
                rw [D.boundaryWord_length]; exact cycleLen_pos D.M.φ D.dStart
              have h0_eq : D.boundaryWord[0]'hpos =
                  flipLetter (D.boundaryWord[D.boundaryWord.length - 1]'(by omega)) := by
                by_contra hne_l; exact hcrD ⟨hred, fun _ ↦ hne_l⟩
              let Drot := rotateStart D (D.boundaryWord.length - 1)
              have hnot_red : ¬ IsReducedWord Drot.boundaryWord := fun hr ↦ by
                have h2 : 2 ≤ D.boundaryWord.length := by
                  by_contra hlt
                  have h1 : D.boundaryWord.length = 1 := by omega
                  have h := h0_eq; simp only [h1, Nat.sub_self] at h
                  exact flipLetter_ne _ h.symm
                have hstep := hr 0 (by rw [rotateStart_boundaryWord, List.length_rotate]; omega)
                have hget0 : Drot.boundaryWord[0]'(by
                    rw [rotateStart_boundaryWord, List.length_rotate]; omega) =
                    D.boundaryWord[D.boundaryWord.length - 1]'(by omega) := by
                  simp only [Drot, rotateStart_boundaryWord, List.getElem_rotate]
                  congr 1; rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
                have hget1 : Drot.boundaryWord[1]'(by
                    rw [rotateStart_boundaryWord, List.length_rotate]; omega) =
                    D.boundaryWord[0]'hpos := by
                  simp only [Drot, rotateStart_boundaryWord, List.getElem_rotate]
                  congr 1; rw [add_comm, Nat.sub_add_cancel hpos, Nat.mod_self]
                rw [hget0, hget1] at hstep; exact hstep h0_eq
              have hconj_rot : ∃ g' : FreeGroup S,
                  evalWord Drot.boundaryWord = g' * evalWord w * g'⁻¹ := by
                have hc1 : IsConj (evalWord D.boundaryWord) (evalWord Drot.boundaryWord) := by
                  rw [evalWord_eq_freeGroup_mk, evalWord_eq_freeGroup_mk]
                  exact FreeGroup.isConj_mk_of_isRotated
                    ⟨D.boundaryWord.length - 1, (rotateStart_boundaryWord D _).symm⟩
                rcases hconjD with ⟨g, hg⟩
                rcases isConj_iff.mp hc1 with ⟨c, hc⟩
                refine ⟨c * g, ?_⟩
                rw [← hc, hg]; group
              obtain ⟨D₂, hlt₂, hF₂, hev₂⟩ :=
                exists_fold_exterior_backtrack Drot hnot_red (hne_of_conj hconj_rot)
              have hcard₂ : Fintype.card D₂.M.Dart < n := by
                have hDrot : Fintype.card Drot.M.Dart = Fintype.card D.M.Dart := rfl; omega
              have hconj₂ : ∃ g' : FreeGroup S,
                  evalWord D₂.boundaryWord = g' * evalWord w * g'⁻¹ := by
                rcases hconj_rot with ⟨g', hg'⟩; exact ⟨g', hev₂.trans hg'⟩
              obtain ⟨D', hcr', hred', hF', hconj'⟩ := ih _ hcard₂ D₂ rfl hconj₂
              exact ⟨D', hcr', hred', hF'.trans hF₂, hconj'⟩
          · obtain ⟨D₁, hlt, hF₁, hbd₁⟩ := exists_merge_internal_match D hnm
            obtain ⟨D', hcr', hred', hF', hconj'⟩ :=
              ih _ (hcard ▸ hlt) D₁ rfl (hbd₁.symm ▸ hconjD)
            exact ⟨D', hcr', hred', hF'.trans hF₁, hconj'⟩
        · obtain ⟨D₁, hlt, hF₁, hbd₁⟩ := exists_fold_interior_backtrack D hnb
          obtain ⟨D', hcr', hred', hF', hconj'⟩ :=
            ih _ (hcard ▸ hlt) D₁ rfl (hbd₁.symm ▸ hconjD)
          exact ⟨D', hcr', hred', hF'.trans hF₁, hconj'⟩
      · obtain ⟨D₁, hlt, hF₁, hev₁⟩ := exists_fold_exterior_backtrack D hred hne1
        have hconj₁ : ∃ g : FreeGroup S, evalWord D₁.boundaryWord = g * evalWord w * g⁻¹ := by
          rcases hconjD with ⟨g, hg⟩; exact ⟨g, hev₁.trans hg⟩
        obtain ⟨D', hcr', hred', hF', hconj'⟩ := ih _ (hcard ▸ hlt) D₁ rfl hconj₁
        exact ⟨D', hcr', hred', hF'.trans hF₁, hconj'⟩
  obtain ⟨D₁, hcr₁, hred₁, hF₁, hconj₁⟩ := haux (Fintype.card D.M.Dart) D rfl hconj
  have hIsConj : IsConj (FreeGroup.mk D₁.boundaryWord) (FreeGroup.mk w) := by
    rw [← evalWord_eq_freeGroup_mk, ← evalWord_eq_freeGroup_mk]
    rcases hconj₁ with ⟨g, hg⟩
    exact (isConj_iff.mpr ⟨g, hg.symm⟩).symm
  obtain ⟨s, hs⟩ :=
    (FreeGroup.isConj_mk_iff_isRotated
      (freeGroup_isCyclicallyReduced_of_isCyclicallyReducedWord hcr₁)
      (freeGroup_isCyclicallyReduced_of_isCyclicallyReducedWord hcr)).mp hIsConj
  let D' := rotateStart D₁ s
  have hbd' : D'.boundaryWord = w := (rotateStart_boundaryWord D₁ s).trans hs
  exact ⟨D', hbd', hred₁, D'.noSpurs_of_isCyclicallyReducedWord (hbd'.symm ▸ hcr), hF₁⟩

end CyclicReduction

end Group
