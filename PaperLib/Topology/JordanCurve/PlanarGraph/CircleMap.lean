module

public import PaperLib.Topology.Circle.Geodesic

import PaperLib.Topology.PL.Interval
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.Analysis.Complex.Circle.CharacterExtension
import TauCeti.Analysis.Complex.Circle.Conj
import TauCeti.Analysis.Complex.Circle.HalfAngle
import TauCeti.Analysis.Complex.Circle.Path
import TauCeti.Analysis.Complex.Circle.PolarCurve
import TauCeti.Analysis.Complex.Circle.PowerRecurrence
import TauCeti.Analysis.Complex.Circle.Rotation
import TauCeti.Analysis.Complex.Circle.Torsion
import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone

/-!
# Strict Cyclic Lists on the Circle and Piecewise-Linear Circle Homeomorphisms

This module extends `PaperLib.Topology.Circle.Geodesic` with finite strictly counterclockwise
vertex sequences `PaperLib.Circle.IsStrictCyclicList` and piecewise-linear homeomorphisms of
`Circle` (extended radially via `Homeomorph.sphereCone` to norm-preserving homeomorphisms `ℂ ≃ₜ ℂ`):

1. **Counterclockwise cyclic lists (`PaperLib.Circle.IsStrictCyclicList`)**: a list
   `L : List Circle` is strictly cyclic when `L.Nodup` and every increasing triple of indices
   `i < j < k` satisfies `Circle.IsStrictCyclicTriple L[i] L[j] L[k]`. We establish the full API
   characterization (`_iff`), exact evaluations up to length `4`, monotonicity under
   `List.Sublist`, separation of alternating indices (`Circle.Separates`), group symmetries
   (`mul_left`, `mul_right`, `neg`, `reverse_inv`), invariance under cyclic rotation `List.rotate`,
   and realization via strictly increasing angle sequences inside half-open intervals of length
   `2 * π`.
2. **Piecewise-linear circle and radial-cone homeomorphisms**: for any `m : ℕ` and any two strictly
   increasing angle sequences `θ, φ : Fin m → ℝ` inside half-open intervals of length `2 * π`,
   piecewise-linear interpolation on `AddCircle (2 * π)` yields a circle homeomorphism
   `σ : Circle ≃ₜ Circle` sending `Circle.exp (θ i) ↦ Circle.exp (φ i)`
   (`PaperLib.Circle.exists_circle_homeomorph_of_strictMono`), lifting via
   `Homeomorph.sphereCone` to a norm-preserving homeomorphism `ℂ ≃ₜ ℂ`
   (`PaperLib.Circle.exists_homeomorph_norm_eq_of_strictMono`) and a general list-matching theorem
   for strictly cyclic lists of equal length
   (`PaperLib.Circle.exists_circle_homeomorph_map_cyclicList`,
   `PaperLib.Circle.exists_homeomorph_norm_eq_map_cyclicList`).
3. **Nontrivial witnesses**: positive and negative `IsStrictCyclicList` witnesses of length `4` at
   `[1, exp (π / 2), -1, exp (-π / 2)]`.

## Main declarations

- `PaperLib.Circle.IsStrictCyclicList`, `PaperLib.Circle.isStrictCyclicList_iff`,
  `PaperLib.Circle.IsStrictCyclicList.nodup`,
  `PaperLib.Circle.IsStrictCyclicList.isStrictCyclicTriple`
- `PaperLib.Circle.isStrictCyclicList_nil`, `PaperLib.Circle.isStrictCyclicList_singleton`,
  `PaperLib.Circle.isStrictCyclicList_pair`, `PaperLib.Circle.isStrictCyclicList_triple`,
  `PaperLib.Circle.isStrictCyclicList_four`, `PaperLib.Circle.IsStrictCyclicList.of_sublist`
- `PaperLib.Circle.IsStrictCyclicList.separates_of_indices`,
  `PaperLib.Circle.IsStrictCyclicList.separates_of_sublist`,
  `PaperLib.Circle.isStrictCyclicList_mul_left`, `PaperLib.Circle.isStrictCyclicList_mul_right`,
  `PaperLib.Circle.isStrictCyclicList_neg`, `PaperLib.Circle.isStrictCyclicList_reverse_inv`,
  `PaperLib.Circle.isStrictCyclicList_rotate`,
  `PaperLib.Circle.isStrictCyclicList_of_strictMono_exp`
- `PaperLib.Circle.exists_circle_homeomorph_of_strictMono`,
  `PaperLib.Circle.exists_homeomorph_norm_eq_of_strictMono`,
  `PaperLib.Circle.exists_circle_homeomorph_map_cyclicList`,
  `PaperLib.Circle.exists_homeomorph_norm_eq_map_cyclicList`
- `PaperLib.Circle.isStrictCyclicList_cardinal`,
  `PaperLib.Circle.not_isStrictCyclicList_cardinal_swap`

## References

* Paul Seymour, *Thomassen's theorem on the two-linkage problem in acyclic digraphs: a shorter
  proof*, arXiv:2409.09758 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Circle

open _root_.Circle Set Function

/-! ### 1. Strict cyclic lists on `Circle` -/

/-- A list `L : List Circle` is **strictly cyclic** (counterclockwise) if its entries are
pairwise distinct (`L.Nodup`) and every increasing index triple `i < j < k` forms a counterclockwise
strict cyclic triple `Circle.IsStrictCyclicTriple L[i] L[j] L[k]`. -/
def IsStrictCyclicList (L : List Circle) : Prop :=
  L.Nodup ∧ ∀ ⦃i j k : Fin L.length⦄, (i : ℕ) < j → (j : ℕ) < k →
    IsStrictCyclicTriple L[i] L[j] L[k]

/-- Characterization of `PaperLib.Circle.IsStrictCyclicList`. -/
@[grind =]
theorem isStrictCyclicList_iff {L : List Circle} :
    IsStrictCyclicList L ↔
      L.Nodup ∧ ∀ ⦃i j k : Fin L.length⦄, (i : ℕ) < j → (j : ℕ) < k →
        IsStrictCyclicTriple L[i] L[j] L[k] :=
  Iff.rfl

/-- Entries of a strictly cyclic list are pairwise distinct. -/
theorem IsStrictCyclicList.nodup {L : List Circle} (h : IsStrictCyclicList L) : L.Nodup :=
  h.1

/-- Any increasing index triple in a strictly cyclic list is strictly cyclically ordered. -/
theorem IsStrictCyclicList.isStrictCyclicTriple {L : List Circle} (h : IsStrictCyclicList L)
    {i j k : Fin L.length} (hij : (i : ℕ) < j) (hjk : (j : ℕ) < k) :
    IsStrictCyclicTriple L[i] L[j] L[k] :=
  h.2 hij hjk

/-- The empty list is strictly cyclic. -/
@[simp]
theorem isStrictCyclicList_nil : IsStrictCyclicList ([] : List Circle) :=
  ⟨List.nodup_nil, fun i _ _ _ _ ↦ Fin.elim0 i⟩

/-- Any singleton list is strictly cyclic. -/
@[simp]
theorem isStrictCyclicList_singleton (a : Circle) : IsStrictCyclicList [a] := by
  refine ⟨List.nodup_singleton a, fun i j k hij hjk ↦ ?_⟩
  have hk : (k : ℕ) < 1 := k.isLt
  omega

/-- A two-element list `[a, b]` is strictly cyclic if and only if `a ≠ b`. -/
@[simp, grind =]
theorem isStrictCyclicList_pair (a b : Circle) : IsStrictCyclicList [a, b] ↔ a ≠ b := by
  refine ⟨fun h ↦ by simpa using h.nodup, fun hab ↦ ⟨by simp [hab], fun i j k hij hjk ↦ ?_⟩⟩
  have hk : (k : ℕ) < 2 := k.isLt
  omega

/-- A three-element list `[a, b, c]` is strictly cyclic iff `(a, b, c)` is a strict cyclic
triple. -/
@[simp, grind =]
theorem isStrictCyclicList_triple (a b c : Circle) :
    IsStrictCyclicList [a, b, c] ↔ IsStrictCyclicTriple a b c := by
  refine ⟨fun h ↦ h.isStrictCyclicTriple (i := ⟨0, by simp⟩) (j := ⟨1, by simp⟩)
    (k := ⟨2, by simp⟩) (by simp) (by simp), fun h ↦ ⟨?_, ?_⟩⟩
  · simp [h.ne_one_two, h.ne_two_three, h.ne_three_one.symm]
  · intro i j k hij hjk
    have hkLt : (k : ℕ) < 3 := k.isLt
    have hi : (i : ℕ) = 0 := by omega
    have hj : (j : ℕ) = 1 := by omega
    have hk : (k : ℕ) = 2 := by omega
    simpa [Fin.getElem_fin, hi, hj, hk] using h

private lemma angleDiff_eq_of_exp_mul' {x y : Circle} {θ : ℝ} (h₀ : 0 ≤ θ) (h₂ : θ < 2 * Real.pi)
    (hexp : exp θ * x = y) : angleDiff x y = θ := by
  have heq : exp (angleDiff x y) = exp θ :=
    mul_right_cancel ((exp_angleDiff_mul (x := x) (y := y)).trans hexp.symm)
  exact exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
    ⟨angleDiff_nonneg x y, angleDiff_lt_two_pi x y⟩ ⟨h₀, h₂⟩ heq

private lemma isStrictCyclicTriple_of_angleDiff_lt {x a b c : Circle}
    (ha : 0 < angleDiff x a) (hab : angleDiff x a < angleDiff x b)
    (hbc : angleDiff x b < angleDiff x c) : IsStrictCyclicTriple a b c := by
  have hdiff_sub {u : Circle} (hu : angleDiff x a ≤ angleDiff x u) :
      angleDiff a u = angleDiff x u - angleDiff x a := by
    refine angleDiff_eq_of_exp_mul' (sub_nonneg.mpr hu)
      (by linarith [angleDiff_lt_two_pi x u]) ?_
    rw [exp_sub, div_eq_mul_inv, mul_assoc]
    calc
      exp (angleDiff x u) * ((exp (angleDiff x a))⁻¹ * a)
          = exp (angleDiff x u) * ((exp (angleDiff x a))⁻¹ * (exp (angleDiff x a) * x)) := by
              rw [exp_angleDiff_mul]
      _ = exp (angleDiff x u) * x := by rw [inv_mul_cancel_left]
      _ = u := exp_angleDiff_mul
  rw [isStrictCyclicTriple_iff_angleDiff_lt, hdiff_sub hab.le,
    hdiff_sub (hab.trans hbc).le]
  exact ⟨sub_pos.mpr hab, sub_lt_sub_right hbc _⟩

/-- A four-element list `[a, b, c, d]` is strictly cyclic if and only if `(a, b, c)` and
`(a, c, d)` are both strict cyclic triples. -/
theorem isStrictCyclicList_four (a b c d : Circle) :
    IsStrictCyclicList [a, b, c, d] ↔
      IsStrictCyclicTriple a b c ∧ IsStrictCyclicTriple a c d := by
  refine ⟨fun h ↦ ⟨h.isStrictCyclicTriple (i := ⟨0, by simp⟩) (j := ⟨1, by simp⟩)
      (k := ⟨2, by simp⟩) (by simp) (by simp),
    h.isStrictCyclicTriple (i := ⟨0, by simp⟩) (j := ⟨2, by simp⟩)
      (k := ⟨3, by simp⟩) (by simp) (by simp)⟩, fun ⟨habc, hacd⟩ ↦ ⟨?_, ?_⟩⟩
  · have habd : IsStrictCyclicTriple a b d := habc.trans hacd
    simp [habc.ne_one_two, habc.ne_two_three, habc.ne_three_one.symm,
      habd.ne_two_three, hacd.ne_two_three, hacd.ne_three_one.symm]
  · have h0 := isStrictCyclicTriple_iff_angleDiff_lt.mp habc
    have h1 := isStrictCyclicTriple_iff_angleDiff_lt.mp hacd
    have hbcd : IsStrictCyclicTriple b c d := isStrictCyclicTriple_of_angleDiff_lt h0.1 h0.2 h1.2
    have habd : IsStrictCyclicTriple a b d := habc.trans hacd
    intro i j k hij hjk
    have hkLt : (k : ℕ) < 4 := k.isLt
    have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
    rcases hi with hi0 | hi1
    · have hj : (j : ℕ) = 1 ∨ (j : ℕ) = 2 := by omega
      rcases hj with hj1 | hj2
      · have hk : (k : ℕ) = 2 ∨ (k : ℕ) = 3 := by omega
        rcases hk with hk2 | hk3
        · simpa [Fin.getElem_fin, hi0, hj1, hk2] using habc
        · simpa [Fin.getElem_fin, hi0, hj1, hk3] using habd
      · have hk : (k : ℕ) = 3 := by omega
        simpa [Fin.getElem_fin, hi0, hj2, hk] using hacd
    · have hj : (j : ℕ) = 2 := by omega
      have hk : (k : ℕ) = 3 := by omega
      simpa [Fin.getElem_fin, hi1, hj, hk] using hbcd

private lemma exists_strictMono_getElem_of_sublist {α : Type*} :
    ∀ {L₁ L₂ : List α}, List.Sublist L₁ L₂ →
      ∃ f : Fin L₁.length → Fin L₂.length, StrictMono f ∧ ∀ i : Fin L₁.length, L₂[f i] = L₁[i]
  | [], [], .slnil => ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | L₁, _ :: L₂, .cons _ hsub => by
      obtain ⟨f, hf_mono, hf_eq⟩ := exists_strictMono_getElem_of_sublist hsub
      refine ⟨fun i ↦ (f i).succ, fun i j hij ↦ Fin.succ_lt_succ_iff.mpr (hf_mono hij),
        fun i ↦ ?_⟩
      simpa using hf_eq i
  | _ :: L₁, _ :: L₂, .cons_cons _ hsub => by
      obtain ⟨f, hf_mono, hf_eq⟩ := exists_strictMono_getElem_of_sublist hsub
      refine ⟨Fin.cases 0 (fun i ↦ (f i).succ), ?_, ?_⟩
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact (lt_irrefl 0 hij).elim
          | succ j => exact Fin.succ_pos _
        | succ i =>
          cases j using Fin.cases with
          | zero => exact (Fin.not_lt_zero _ hij).elim
          | succ j => exact Fin.succ_lt_succ_iff.mpr (hf_mono (Fin.succ_lt_succ_iff.mp hij))
      · intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => simpa using hf_eq i

/-- Any sublist of a strictly cyclic list is strictly cyclic. -/
theorem IsStrictCyclicList.of_sublist {L₁ L₂ : List Circle} (hsub : List.Sublist L₁ L₂)
    (h : IsStrictCyclicList L₂) : IsStrictCyclicList L₁ := by
  obtain ⟨f, hf_mono, hf_eq⟩ := exists_strictMono_getElem_of_sublist hsub
  refine ⟨hsub.nodup h.nodup, fun i j k hij hjk ↦ ?_⟩
  rw [← hf_eq i, ← hf_eq j, ← hf_eq k]
  exact h.isStrictCyclicTriple (hf_mono (Fin.lt_def.mpr hij)) (hf_mono (Fin.lt_def.mpr hjk))

/-- Alternating indices `i < j < k < l` in a strictly cyclic list satisfy `Circle.Separates`. -/
theorem IsStrictCyclicList.separates_of_indices {L : List Circle} (h : IsStrictCyclicList L)
    {i j k l : Fin L.length} (hij : (i : ℕ) < j) (hjk : (j : ℕ) < k)
    (hkl : (k : ℕ) < l) : Separates L[i] L[k] L[j] L[l] := by
  rw [separates_iff]
  left
  exact ⟨h.isStrictCyclicTriple hij hjk, (h.isStrictCyclicTriple (hij.trans hjk) hkl).rotate⟩

/-- Alternating entries in a `4`-element sublist `List.Sublist [a, b, c, d] L` of a strictly
cyclic list `L` satisfy `Circle.Separates a c b d`. -/
theorem IsStrictCyclicList.separates_of_sublist {L : List Circle} (h : IsStrictCyclicList L)
    {a b c d : Circle} (hsub : List.Sublist [a, b, c, d] L) : Separates a c b d :=
  (h.of_sublist hsub).separates_of_indices (i := ⟨0, by simp⟩) (j := ⟨1, by simp⟩)
    (k := ⟨2, by simp⟩) (l := ⟨3, by simp⟩) (by simp) (by simp) (by simp)

/-- Left multiplication by `c : Circle` preserves `PaperLib.Circle.IsStrictCyclicList`. -/
theorem isStrictCyclicList_mul_left (c : Circle) (L : List Circle) :
    IsStrictCyclicList (L.map (c * ·)) ↔ IsStrictCyclicList L := by
  rw [isStrictCyclicList_iff, isStrictCyclicList_iff, List.nodup_map_iff (mul_right_injective c)]
  refine and_congr_right fun _ ↦ ⟨fun h i j k hij hjk ↦ ?_, fun h i j k hij hjk ↦ ?_⟩
  · have htri := h (i := i.cast (List.length_map _).symm)
      (j := j.cast (List.length_map _).symm) (k := k.cast (List.length_map _).symm) hij hjk
    simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_map,
      isStrictCyclicTriple_mul_left] at htri
    exact htri
  · have hi : (i : ℕ) < L.length := by simpa using i.isLt
    have hj : (j : ℕ) < L.length := by simpa using j.isLt
    have hk : (k : ℕ) < L.length := by simpa using k.isLt
    simp only [Fin.getElem_fin, List.getElem_map, isStrictCyclicTriple_mul_left]
    exact h (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (k := ⟨k, hk⟩) hij hjk

/-- Right multiplication by `c : Circle` preserves `PaperLib.Circle.IsStrictCyclicList`. -/
theorem isStrictCyclicList_mul_right (L : List Circle) (c : Circle) :
    IsStrictCyclicList (L.map (· * c)) ↔ IsStrictCyclicList L := by
  rw [isStrictCyclicList_iff, isStrictCyclicList_iff, List.nodup_map_iff (mul_left_injective c)]
  refine and_congr_right fun _ ↦ ⟨fun h i j k hij hjk ↦ ?_, fun h i j k hij hjk ↦ ?_⟩
  · have htri := h (i := i.cast (List.length_map _).symm)
      (j := j.cast (List.length_map _).symm) (k := k.cast (List.length_map _).symm) hij hjk
    simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_map,
      isStrictCyclicTriple_mul_right] at htri
    exact htri
  · have hi : (i : ℕ) < L.length := by simpa using i.isLt
    have hj : (j : ℕ) < L.length := by simpa using j.isLt
    have hk : (k : ℕ) < L.length := by simpa using k.isLt
    simp only [Fin.getElem_fin, List.getElem_map, isStrictCyclicTriple_mul_right]
    exact h (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (k := ⟨k, hk⟩) hij hjk

/-- Antipodal negation on `Circle` preserves `PaperLib.Circle.IsStrictCyclicList`. -/
theorem isStrictCyclicList_neg (L : List Circle) :
    IsStrictCyclicList (L.map (-·)) ↔ IsStrictCyclicList L := by
  simpa only [neg_one_mul] using isStrictCyclicList_mul_left (-1) L

private lemma isStrictCyclicList_reverse_inv_imp {L : List Circle} (h : IsStrictCyclicList L) :
    IsStrictCyclicList (L.reverse.map (·⁻¹)) := by
  refine ⟨(List.nodup_reverse.mpr h.nodup).map inv_injective, fun i j k hij hjk ↦ ?_⟩
  have hkLt : (k : ℕ) < L.length := by simpa using k.isLt
  have hjLt : (j : ℕ) < L.length := hjk.trans hkLt
  have hiLt : (i : ℕ) < L.length := hij.trans hjLt
  have hij' : L.length - 1 - (k : ℕ) < L.length - 1 - (j : ℕ) := by omega
  have hjk' : L.length - 1 - (j : ℕ) < L.length - 1 - (i : ℕ) := by omega
  have htri := h.isStrictCyclicTriple (i := ⟨L.length - 1 - k, by omega⟩)
    (j := ⟨L.length - 1 - j, by omega⟩) (k := ⟨L.length - 1 - i, by omega⟩) hij' hjk'
  simp only [Fin.getElem_fin, List.getElem_map, List.getElem_reverse, isStrictCyclicTriple_inv]
  exact htri

/-- Reversing and inverting a list preserves and reflects `PaperLib.Circle.IsStrictCyclicList`. -/
theorem isStrictCyclicList_reverse_inv (L : List Circle) :
    IsStrictCyclicList (L.reverse.map (·⁻¹)) ↔ IsStrictCyclicList L := by
  refine ⟨fun h ↦ ?_, isStrictCyclicList_reverse_inv_imp⟩
  have h2 := isStrictCyclicList_reverse_inv_imp h
  have heq : (L.reverse.map (·⁻¹)).reverse.map (·⁻¹) = L := by
    rw [← List.map_reverse, List.reverse_reverse, List.map_map]
    simp
  rwa [heq] at h2

private lemma isStrictCyclicList_cons_iff {a : Circle} {t : List Circle} :
    IsStrictCyclicList (a :: t) ↔
      IsStrictCyclicList t ∧ (∀ b ∈ t, a ≠ b) ∧
        ∀ ⦃i j : Fin t.length⦄, (i : ℕ) < j → IsStrictCyclicTriple a t[i] t[j] := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨ht, hne, htrip⟩ ↦ ⟨?_, ?_⟩⟩
  · refine ⟨(List.nodup_cons.mp h.nodup).2, fun i j k hij hjk ↦ ?_⟩
    exact h.isStrictCyclicTriple (i := i.succ) (j := j.succ) (k := k.succ)
      (by simp [hij]) (by simp [hjk])
  · intro b hb hab
    exact (List.nodup_cons.mp h.nodup).1 (hab ▸ hb)
  · intro i j hij
    exact h.isStrictCyclicTriple (i := 0) (j := i.succ) (k := j.succ)
      (by simp) (by simp [hij])
  · exact List.nodup_cons.mpr ⟨fun ha ↦ hne a ha rfl, ht.nodup⟩
  · intro i j k hij hjk
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (lt_irrefl 0 hij).elim
      | succ j =>
        cases k using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ hjk).elim
        | succ k =>
          simpa using htrip (i := j) (j := k) (by simpa using hjk)
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ j =>
        cases k using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ hjk).elim
        | succ k =>
          exact ht.isStrictCyclicTriple (i := i) (j := j) (k := k)
            (by simpa using hij) (by simpa using hjk)

private lemma isStrictCyclicList_append_singleton_iff {a : Circle} {t : List Circle} :
    IsStrictCyclicList (t ++ [a]) ↔ IsStrictCyclicList (a :: t) := by
  rw [isStrictCyclicList_cons_iff, isStrictCyclicList_iff]
  have hnodup : (t ++ [a]).Nodup ↔ t.Nodup ∧ ∀ b ∈ t, a ≠ b := by
    rw [(List.perm_append_singleton a t).nodup_iff, List.nodup_cons]
    exact ⟨fun ⟨ha, ht⟩ ↦ ⟨ht, fun b hb hba ↦ ha (hba ▸ hb)⟩,
      fun ⟨ht, hne⟩ ↦ ⟨fun ha ↦ hne a ha rfl, ht⟩⟩
  rw [hnodup]
  refine ⟨fun ⟨⟨htnodup, hne⟩, htrip⟩ ↦ ⟨⟨htnodup, fun i j k hij hjk ↦ ?_⟩, hne, fun i j hij ↦ ?_⟩,
    fun ⟨ht, hne, htrip⟩ ↦ ⟨⟨ht.nodup, hne⟩, fun i j k hij hjk ↦ ?_⟩⟩
  · have hi : (i : ℕ) < t.length := (hij.trans hjk).trans k.isLt
    have hj : (j : ℕ) < t.length := hjk.trans k.isLt
    have hk : (k : ℕ) < t.length := k.isLt
    have htri := htrip (i := ⟨i, by simp⟩) (j := ⟨j, by simp⟩)
      (k := ⟨k, by simp⟩) hij hjk
    simp only [Fin.getElem_fin, List.getElem_append_left, hi, hj, hk] at htri
    exact htri
  · have hi : (i : ℕ) < t.length := i.isLt
    have hj : (j : ℕ) < t.length := j.isLt
    have hres := htrip (i := ⟨i, by simp⟩) (j := ⟨j, by simp⟩)
      (k := ⟨t.length, by simp⟩) hij hj
    simp only [Fin.getElem_fin] at hres
    rw [List.getElem_append_left hi, List.getElem_append_left hj,
      List.getElem_append_right (le_refl t.length)] at hres
    simpa using hres.rotate.rotate
  · have hkl : (k : ℕ) < t.length + 1 := by simpa using k.isLt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hkl) with hk_lt | hk_eq
    · have hi : (i : ℕ) < t.length := (hij.trans hjk).trans hk_lt
      have hj : (j : ℕ) < t.length := hjk.trans hk_lt
      simp only [Fin.getElem_fin]
      rw [List.getElem_append_left hi, List.getElem_append_left hj,
        List.getElem_append_left hk_lt]
      exact ht.isStrictCyclicTriple (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (k := ⟨k, hk_lt⟩) hij hjk
    · have hi : (i : ℕ) < t.length := (hij.trans hjk).trans_eq hk_eq
      have hj : (j : ℕ) < t.length := hjk.trans_eq hk_eq
      have hk_rhs : (t ++ [a])[(k : ℕ)] = a := by
        rw [List.getElem_append_right (by omega)]
        simp [hk_eq]
      simp only [Fin.getElem_fin]
      rw [List.getElem_append_left hi, List.getElem_append_left hj, hk_rhs]
      simpa using (htrip (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) hij).rotate

/-- Cyclic rotation of a list preserves and reflects `PaperLib.Circle.IsStrictCyclicList`. -/
theorem isStrictCyclicList_rotate (L : List Circle) (n : ℕ) :
    IsStrictCyclicList (L.rotate n) ↔ IsStrictCyclicList L := by
  induction n generalizing L with
  | zero => simp
  | succ n ih =>
    cases L with
    | nil => simp
    | cons a t =>
      rw [List.rotate_cons_succ, ih, isStrictCyclicList_append_singleton_iff]

/-- Realizing a strictly increasing angle sequence inside a half-open period `[a, a + 2 * π)` via
`Circle.exp` produces a strictly cyclic list. -/
theorem isStrictCyclicList_of_strictMono_exp {n : ℕ} {a : ℝ} {θ : Fin n → ℝ} (hθ : StrictMono θ)
    (hrng : ∀ i : Fin n, θ i ∈ Ico a (a + 2 * Real.pi)) :
    IsStrictCyclicList (List.ofFn (fun i ↦ Circle.exp (θ i))) := by
  have hexp_inj : Injective (fun i : Fin n ↦ Circle.exp (θ i)) := fun i j hij ↦
    hθ.injective (exp_injOn_Ico (by linarith) (hrng i) (hrng j) hij)
  refine ⟨List.nodup_ofFn.mpr hexp_inj, fun i j k hij hjk ↦ ?_⟩
  let i' : Fin n := ⟨i, by simpa using i.isLt⟩
  let j' : Fin n := ⟨j, by simpa using j.isLt⟩
  let k' : Fin n := ⟨k, by simpa using k.isLt⟩
  have hij' : i' < j' := hij
  have hjk' : j' < k' := hjk
  have hik' : i' < k' := hij'.trans hjk'
  have hθij : 0 < θ j' - θ i' := sub_pos.mpr (hθ hij')
  have hθik : 0 < θ k' - θ i' := sub_pos.mpr (hθ hik')
  have hdiff_ij : angleDiff (Circle.exp (θ i')) (Circle.exp (θ j')) = θ j' - θ i' :=
    angleDiff_eq_of_exp_mul' hθij.le (by linarith [(hrng i').1, (hrng j').2]) <| by
      rw [← exp_add, sub_add_cancel]
  have hdiff_ik : angleDiff (Circle.exp (θ i')) (Circle.exp (θ k')) = θ k' - θ i' :=
    angleDiff_eq_of_exp_mul' hθik.le (by linarith [(hrng i').1, (hrng k').2]) <| by
      rw [← exp_add, sub_add_cancel]
  simp only [Fin.getElem_fin, List.getElem_ofFn, isStrictCyclicTriple_iff_angleDiff_lt]
  change 0 < angleDiff (Circle.exp (θ i')) (Circle.exp (θ j')) ∧
    angleDiff (Circle.exp (θ i')) (Circle.exp (θ j')) <
      angleDiff (Circle.exp (θ i')) (Circle.exp (θ k'))
  rw [hdiff_ij, hdiff_ik]
  exact ⟨hθij, sub_lt_sub_right (hθ hjk') (θ i')⟩

/-! ### 2. Piecewise-linear circle and radial-cone homeomorphisms -/

private lemma strictMonoOn_polygonalInterp_aux {N : ℕ} {s v : Fin (N + 2) → ℝ}
    (hs : StrictMono s) (hv : StrictMono v) :
    ∀ (m : ℕ) (hm : m ≤ N + 1) ⦃x y : ℝ⦄,
      x ∈ Icc (s 0) (s ⟨m, by omega⟩) → y ∈ Icc (s 0) (s ⟨m, by omega⟩) → x < y →
        TauCeti.polygonalInterp s v x < TauCeti.polygonalInterp s v y := by
  intro m
  induction m with
  | zero =>
    intro _ x y hx hy hxy
    exact (not_lt_of_ge (hy.2.trans hx.1) hxy).elim
  | succ m ih =>
    intro hm x y hx hy hxy
    have hmk : m < N + 1 := Nat.lt_of_succ_le hm
    let k : Fin (N + 1) := ⟨m, hmk⟩
    have hsm_le : s 0 ≤ s ⟨m, by omega⟩ := hs.monotone (Fin.zero_le _)
    rcases le_or_gt y (s ⟨m, by omega⟩) with hy_le | hy_gt
    · exact ih hmk.le ⟨hx.1, (hxy.le.trans hy_le)⟩ ⟨hy.1, hy_le⟩ hxy
    · rcases le_or_gt (s ⟨m, by omega⟩) x with hx_ge | hx_lt
      · have hxI : x ∈ Icc (s k.castSucc) (s k.succ) := ⟨hx_ge, hxy.le.trans hy.2⟩
        have hyI : y ∈ Icc (s k.castSucc) (s k.succ) := ⟨hx_ge.trans hxy.le, hy.2⟩
        rw [TauCeti.polygonalInterp_eq_secantAffineMap hs v k hxI,
          TauCeti.polygonalInterp_eq_secantAffineMap hs v k hyI,
          TauCeti.secantAffineMap_apply, TauCeti.secantAffineMap_apply]
        have hs_pos : 0 < s k.succ - s k.castSucc := sub_pos.mpr (hs k.castSucc_lt_succ)
        have hv_pos : 0 < v k.succ - v k.castSucc := sub_pos.mpr (hv k.castSucc_lt_succ)
        have hlt : (s k.succ - s k.castSucc)⁻¹ * (x - s k.castSucc) <
            (s k.succ - s k.castSucc)⁻¹ * (y - s k.castSucc) :=
          mul_lt_mul_of_pos_left (sub_lt_sub_right hxy _) (inv_pos.mpr hs_pos)
        simp only [smul_eq_mul]
        gcongr
      · have h1 : TauCeti.polygonalInterp s v x < TauCeti.polygonalInterp s v (s ⟨m, by omega⟩) :=
          ih hmk.le ⟨hx.1, hx_lt.le⟩ ⟨hsm_le, le_rfl⟩ hx_lt
        have hmI : s ⟨m, by omega⟩ ∈ Icc (s k.castSucc) (s k.succ) :=
          ⟨le_rfl, (hs k.castSucc_lt_succ).le⟩
        have hyI : y ∈ Icc (s k.castSucc) (s k.succ) := ⟨hy_gt.le, hy.2⟩
        have h2 : TauCeti.polygonalInterp s v (s ⟨m, by omega⟩) <
            TauCeti.polygonalInterp s v y := by
          rw [TauCeti.polygonalInterp_eq_secantAffineMap hs v k hmI,
            TauCeti.polygonalInterp_eq_secantAffineMap hs v k hyI,
            TauCeti.secantAffineMap_apply, TauCeti.secantAffineMap_apply]
          have hs_pos : 0 < s k.succ - s k.castSucc := sub_pos.mpr (hs k.castSucc_lt_succ)
          have hv_pos : 0 < v k.succ - v k.castSucc := sub_pos.mpr (hv k.castSucc_lt_succ)
          have hlt : (s k.succ - s k.castSucc)⁻¹ * (s ⟨m, by omega⟩ - s k.castSucc) <
              (s k.succ - s k.castSucc)⁻¹ * (y - s k.castSucc) :=
            mul_lt_mul_of_pos_left (sub_lt_sub_right hy_gt _) (inv_pos.mpr hs_pos)
          simp only [smul_eq_mul]
          gcongr
        exact h1.trans h2

private lemma strictMonoOn_polygonalInterp {N : ℕ} {s v : Fin (N + 2) → ℝ}
    (hs : StrictMono s) (hv : StrictMono v) :
    StrictMonoOn (TauCeti.polygonalInterp s v) (Icc (s 0) (s (Fin.last (N + 1)))) :=
  fun _ hx _ hy hxy ↦ strictMonoOn_polygonalInterp_aux hs hv (N + 1) le_rfl hx hy hxy

private lemma strictMono_snoc {n : ℕ} {θ : Fin n → ℝ} (hθ : StrictMono θ) {b : ℝ}
    (hb : ∀ i, θ i < b) : StrictMono (Fin.snoc θ b) := by
  intro i j hij
  cases j using Fin.lastCases with
  | last =>
    cases i using Fin.lastCases with
    | last => exact (lt_irrefl _ hij).elim
    | cast i0 => simpa [Fin.snoc_castSucc, Fin.snoc_last] using hb i0
  | cast j' =>
    cases i using Fin.lastCases with
    | last => exact ((Fin.castSucc_lt_last j').not_gt hij).elim
    | cast i0 => simpa [Fin.snoc_castSucc] using hθ (Fin.castSucc_lt_castSucc_iff.mp hij)

private lemma exists_circle_homeomorph_of_strictMono_zero {m : ℕ} {θ φ : Fin m → ℝ}
    (hθ_mono : StrictMono θ) (hφ_mono : StrictMono φ)
    (hθ_zero : ∀ i, θ i ∈ Ico 0 (2 * Real.pi)) (hφ_zero : ∀ i, φ i ∈ Ico 0 (2 * Real.pi))
    (hθ0 : ∀ hm : 0 < m, θ ⟨0, hm⟩ = 0) (hφ0 : ∀ hm : 0 < m, φ ⟨0, hm⟩ = 0) :
    ∃ σ : Circle ≃ₜ Circle, ∀ i : Fin m, σ (Circle.exp (θ i)) = Circle.exp (φ i) := by
  cases m with
  | zero => exact ⟨Homeomorph.refl Circle, fun i ↦ Fin.elim0 i⟩
  | succ N =>
    let s : Fin (N + 2) → ℝ := Fin.snoc θ (2 * Real.pi)
    let v : Fin (N + 2) → ℝ := Fin.snoc φ (2 * Real.pi)
    have hs_mono : StrictMono s := strictMono_snoc hθ_mono fun i ↦ (hθ_zero i).2
    have hv_mono : StrictMono v := strictMono_snoc hφ_mono fun i ↦ (hφ_zero i).2
    have hs0 : s 0 = 0 := by
      have h0eq : (0 : Fin (N + 2)) = (0 : Fin (N + 1)).castSucc := by rfl
      rw [h0eq]
      simpa [s, Fin.snoc_castSucc] using hθ0 (Nat.succ_pos N)
    have hv0 : v 0 = 0 := by
      have h0eq : (0 : Fin (N + 2)) = (0 : Fin (N + 1)).castSucc := by rfl
      rw [h0eq]
      simpa [v, Fin.snoc_castSucc] using hφ0 (Nat.succ_pos N)
    have hs_last : s (Fin.last (N + 1)) = 2 * Real.pi := by simp [s]
    have hv_last : v (Fin.last (N + 1)) = 2 * Real.pi := by simp [v]
    let g : ℝ → ℝ := TauCeti.polygonalInterp s v
    have hg_cont : Continuous g := TauCeti.continuous_polygonalInterp hs_mono v
    have hg_mono : StrictMonoOn g (Icc 0 (2 * Real.pi)) := by
      simpa only [hs0, hs_last] using strictMonoOn_polygonalInterp hs_mono hv_mono
    have hg0 : g 0 = 0 := by
      simpa [g, hs0, hv0] using TauCeti.polygonalInterp_node hs_mono v 0
    have hg2π : g (2 * Real.pi) = 2 * Real.pi := by
      simpa [g, hs_last, hv_last] using TauCeti.polygonalInterp_node hs_mono v (Fin.last (N + 1))
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    let ψ₀ : ℝ → Circle := fun x ↦ Circle.exp (g x)
    have hψ₀_per : ψ₀ 0 = ψ₀ (2 * Real.pi) := by
      dsimp only [ψ₀]; rw [hg0, hg2π, Circle.exp_zero, Circle.exp_two_pi]
    let ψ_add : AddCircle (2 * Real.pi) → Circle := AddCircle.liftIco (2 * Real.pi) 0 ψ₀
    have hψ_cont : Continuous ψ_add :=
      AddCircle.liftIco_zero_continuous hψ₀_per (Circle.exp.continuous.comp hg_cont).continuousOn
    have hψ_bij : Bijective ψ_add := by
      refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
      · let xa := AddCircle.equivIco (2 * Real.pi) 0 a
        let xb := AddCircle.equivIco (2 * Real.pi) 0 b
        have hxa : (xa : ℝ) ∈ Ico 0 (2 * Real.pi) := by simpa using xa.property
        have hxb : (xb : ℝ) ∈ Ico 0 (2 * Real.pi) := by simpa using xb.property
        have ha_coe := AddCircle.coe_equivIco (p := 2 * Real.pi) (a := 0) (y := a)
        have hb_coe := AddCircle.coe_equivIco (p := 2 * Real.pi) (a := 0) (y := b)
        have ha_eq : ψ_add a = Circle.exp (g xa) := by
          dsimp only [ψ_add, ψ₀]; rw [← ha_coe, AddCircle.liftIco_zero_coe_apply hxa]
        have hb_eq : ψ_add b = Circle.exp (g xb) := by
          dsimp only [ψ_add, ψ₀]; rw [← hb_coe, AddCircle.liftIco_zero_coe_apply hxb]
        rw [ha_eq, hb_eq] at hab
        have hga : g xa ∈ Ico 0 (2 * Real.pi) :=
          ⟨le_trans (by rw [hg0])
              (hg_mono.monotoneOn ⟨le_rfl, Real.two_pi_pos.le⟩ (Ico_subset_Icc_self hxa) hxa.1),
            lt_of_lt_of_eq
              (hg_mono (Ico_subset_Icc_self hxa) ⟨Real.two_pi_pos.le, le_rfl⟩ hxa.2) hg2π⟩
        have hgb : g xb ∈ Ico 0 (2 * Real.pi) :=
          ⟨le_trans (by rw [hg0])
              (hg_mono.monotoneOn ⟨le_rfl, Real.two_pi_pos.le⟩ (Ico_subset_Icc_self hxb) hxb.1),
            lt_of_lt_of_eq
              (hg_mono (Ico_subset_Icc_self hxb) ⟨Real.two_pi_pos.le, le_rfl⟩ hxb.2) hg2π⟩
        have hx_eq := hg_mono.injOn (Ico_subset_Icc_self hxa) (Ico_subset_Icc_self hxb)
          (Circle.exp_injOn_Ico (by linarith) hga hgb hab)
        rw [← ha_coe, ← hb_coe, hx_eq]
      · obtain ⟨t, rfl⟩ := Circle.exp_surjective y
        let t₀ : ℝ := Complex.arg (Circle.exp t : ℂ) +
          if 0 ≤ Complex.arg (Circle.exp t : ℂ) then 0 else 2 * Real.pi
        have ht₀_mem : t₀ ∈ Ico 0 (2 * Real.pi) := by
          have hlo := Complex.neg_pi_lt_arg (Circle.exp t : ℂ)
          have hhi := Complex.arg_le_pi (Circle.exp t : ℂ)
          dsimp only [t₀]
          split_ifs with h0
          · exact ⟨by linarith, by linarith [Real.pi_pos]⟩
          · exact ⟨by linarith [Real.pi_pos], by linarith⟩
        have ht₀_exp : Circle.exp t₀ = Circle.exp t := by
          dsimp only [t₀]
          split_ifs with h0
          · rw [add_zero, Circle.exp_arg]
          · rw [Circle.exp_add_two_pi, Circle.exp_arg]
        have hy_mem : t₀ ∈ Icc (g 0) (g (2 * Real.pi)) := by
          rw [hg0, hg2π]; exact Ico_subset_Icc_self ht₀_mem
        obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc Real.two_pi_pos.le hg_cont.continuousOn hy_mem
        rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
        · exact absurd (hg2π.symm.trans hgx) ht₀_mem.2.ne'
        · refine ⟨(x : AddCircle (2 * Real.pi)), ?_⟩
          dsimp only [ψ_add, ψ₀]
          rw [AddCircle.liftIco_zero_coe_apply ⟨hx.1, hx_lt⟩, hgx, ht₀_exp]
    let σ : Circle ≃ₜ Circle :=
      AddCircle.homeomorphCircle'.symm.trans
        (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ_add hψ_bij) hψ_cont)
    refine ⟨σ, fun i ↦ ?_⟩
    have hsymm : AddCircle.homeomorphCircle'.symm (Circle.exp (θ i)) =
        (θ i : AddCircle (2 * Real.pi)) :=
      AddCircle.homeomorphCircle'.injective <| by
        rw [AddCircle.homeomorphCircle'.apply_symm_apply, AddCircle.homeomorphCircle'_apply_mk]
    have hσ_def :
        σ (Circle.exp (θ i)) = ψ_add (AddCircle.homeomorphCircle'.symm (Circle.exp (θ i))) := rfl
    rw [hσ_def, hsymm]
    dsimp only [ψ_add, ψ₀]
    rw [AddCircle.liftIco_zero_coe_apply (hθ_zero i)]
    have hθ_eq : θ i = s i.castSucc := by simp [s, Fin.snoc_castSucc]
    have hφ_eq : φ i = v i.castSucc := by simp [v, Fin.snoc_castSucc]
    rw [hθ_eq, show g (s i.castSucc) = v i.castSucc from TauCeti.polygonalInterp_node hs_mono v _,
      ← hφ_eq]

/-- **Piecewise-linear circle homeomorphism**: for any `m : ℕ` and any two strictly increasing
angle sequences `θ, φ : Fin m → ℝ` inside half-open periods `[a, a + 2 * π)` and `[b, b + 2 * π)`,
there exists a circle homeomorphism `σ : Circle ≃ₜ Circle` mapping `Circle.exp (θ i)` to
`Circle.exp (φ i)` for every `i : Fin m`. -/
theorem exists_circle_homeomorph_of_strictMono {m : ℕ} {a b : ℝ} {θ φ : Fin m → ℝ}
    (hθ_mono : StrictMono θ) (hφ_mono : StrictMono φ)
    (hθ_rng : ∀ i, θ i ∈ Ico a (a + 2 * Real.pi))
    (hφ_rng : ∀ i, φ i ∈ Ico b (b + 2 * Real.pi)) :
    ∃ σ : Circle ≃ₜ Circle, ∀ i : Fin m, σ (Circle.exp (θ i)) = Circle.exp (φ i) := by
  cases m with
  | zero => exact ⟨Homeomorph.refl Circle, fun i ↦ Fin.elim0 i⟩
  | succ N =>
    let θ₀ : ℝ := θ 0
    let φ₀ : ℝ := φ 0
    let θ' : Fin (N + 1) → ℝ := fun i ↦ θ i - θ₀
    let φ' : Fin (N + 1) → ℝ := fun i ↦ φ i - φ₀
    obtain ⟨σ₀, hσ₀⟩ := exists_circle_homeomorph_of_strictMono_zero
      (fun i j hij ↦ sub_lt_sub_right (hθ_mono hij) θ₀)
      (fun i j hij ↦ sub_lt_sub_right (hφ_mono hij) φ₀)
      (fun i ↦ ⟨sub_nonneg.mpr (hθ_mono.monotone (Fin.zero_le i)),
        by linarith [(hθ_rng 0).1, (hθ_rng i).2]⟩)
      (fun i ↦ ⟨sub_nonneg.mpr (hφ_mono.monotone (Fin.zero_le i)),
        by linarith [(hφ_rng 0).1, (hφ_rng i).2]⟩)
      (fun _ ↦ sub_self θ₀) (fun _ ↦ sub_self φ₀)
    refine ⟨((Homeomorph.mulLeft (Circle.exp (-θ₀))).trans σ₀).trans
        (Homeomorph.mulLeft (Circle.exp φ₀)), fun i ↦ ?_⟩
    change Circle.exp φ₀ * σ₀ (Circle.exp (-θ₀) * Circle.exp (θ i)) = Circle.exp (φ i)
    rw [← Circle.exp_add, show -θ₀ + θ i = θ' i by ring, hσ₀ i, ← Circle.exp_add,
      show φ₀ + φ' i = φ i by ring]

/-- **Piecewise-linear radial-cone homeomorphism**: any two strictly increasing angle sequences
`θ, φ : Fin m → ℝ` in half-open periods `[a, a + 2 * π)` and `[b, b + 2 * π)` are matched by a
norm-preserving global planar homeomorphism `Φ : ℂ ≃ₜ ℂ` sending `(Circle.exp (θ i) : ℂ)` to
`(Circle.exp (φ i) : ℂ)`. -/
theorem exists_homeomorph_norm_eq_of_strictMono {m : ℕ} {a b : ℝ} {θ φ : Fin m → ℝ}
    (hθ_mono : StrictMono θ) (hφ_mono : StrictMono φ)
    (hθ_rng : ∀ i, θ i ∈ Ico a (a + 2 * Real.pi))
    (hφ_rng : ∀ i, φ i ∈ Ico b (b + 2 * Real.pi)) :
    ∃ Φ : ℂ ≃ₜ ℂ, (∀ z : ℂ, ‖Φ z‖ = ‖z‖) ∧
      ∀ i : Fin m, Φ (Circle.exp (θ i) : ℂ) = (Circle.exp (φ i) : ℂ) := by
  obtain ⟨σ, hσ⟩ := exists_circle_homeomorph_of_strictMono hθ_mono hφ_mono hθ_rng hφ_rng
  let σ_sph : Metric.sphere (0 : ℂ) 1 ≃ₜ Metric.sphere (0 : ℂ) 1 :=
    (Circle.homeomorphSphere.symm.trans σ).trans Circle.homeomorphSphere
  refine ⟨σ_sph.sphereCone, σ_sph.norm_sphereCone_apply, fun i ↦ ?_⟩
  have hcone : σ_sph.sphereCone (Circle.exp (θ i) : ℂ) = (σ (Circle.exp (θ i)) : ℂ) := by
    simpa [σ_sph] using σ_sph.sphereCone_apply_coe (Circle.homeomorphSphere (Circle.exp (θ i)))
  rw [hcone, hσ i]

private lemma strictMono_angleDiff_of_isStrictCyclicList {L : List Circle}
    (hL : IsStrictCyclicList L) (hne : 0 < L.length) :
    StrictMono (fun i : Fin L.length ↦ angleDiff L[0] L[i]) := by
  intro i j hij
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · have hi_eq : i = ⟨0, hne⟩ := Fin.ext hi0
    have h0j_ne : L[0] ≠ L[j] := by
      intro heq
      have hidx := hL.nodup.getElem_inj_iff.mp heq
      have hj0 : (j : ℕ) = 0 := by simpa using hidx.symm
      omega
    have hzero : angleDiff L[0] L[i] = 0 := by simp [hi_eq, angleDiff]
    dsimp only
    rw [hzero]
    exact angleDiff_pos h0j_ne
  · have htrip := hL.isStrictCyclicTriple (i := ⟨0, hne⟩) (j := i) (k := j) hipos hij
    exact (isStrictCyclicTriple_iff_angleDiff_lt.mp htrip).2

/-- **Cyclic-list matching via circle homeomorphism**: any two strictly cyclic lists `L₁, L₂` on
`Circle` of the same length are related by a homeomorphism `σ : Circle ≃ₜ Circle` with
`L₁.map σ = L₂`. -/
theorem exists_circle_homeomorph_map_cyclicList {L₁ L₂ : List Circle}
    (h₁ : IsStrictCyclicList L₁) (h₂ : IsStrictCyclicList L₂) (hlen : L₁.length = L₂.length) :
    ∃ σ : Circle ≃ₜ Circle, L₁.map σ = L₂ := by
  by_cases hne : 0 < L₁.length
  · have hne₂ : 0 < L₂.length := hlen ▸ hne
    let θ₁ : Fin L₁.length → ℝ := fun i ↦ angleDiff L₁[0] L₁[i]
    let θ₂ : Fin L₁.length → ℝ := fun i ↦ angleDiff L₂[0] L₂[i.cast hlen]
    have hθ₁_mono : StrictMono θ₁ := strictMono_angleDiff_of_isStrictCyclicList h₁ hne
    have hθ₂_mono : StrictMono θ₂ := fun _ _ hij ↦
      strictMono_angleDiff_of_isStrictCyclicList h₂ hne₂ hij
    obtain ⟨σ₀, hσ₀⟩ := exists_circle_homeomorph_of_strictMono (a := 0) (b := 0)
      hθ₁_mono hθ₂_mono
      (fun i ↦ by rw [zero_add]; exact ⟨angleDiff_nonneg _ _, angleDiff_lt_two_pi _ _⟩)
      (fun i ↦ by rw [zero_add]; exact ⟨angleDiff_nonneg _ _, angleDiff_lt_two_pi _ _⟩)
    let σ : Circle ≃ₜ Circle :=
      ((Homeomorph.mulLeft L₁[0]⁻¹).trans σ₀).trans (Homeomorph.mulLeft L₂[0])
    refine ⟨σ, List.ext_getElem (by simpa using hlen) fun i hi₁ hi₂ ↦ ?_⟩
    simp only [List.getElem_map]
    have hi : i < L₁.length := by simpa using hi₁
    let idx : Fin L₁.length := ⟨i, hi⟩
    have hL₁_eq : L₁[0]⁻¹ * L₁[i] = Circle.exp (θ₁ idx) := by
      dsimp only [θ₁, idx]
      rw [← exp_angleDiff_mul (x := L₁[0]) (y := L₁[i]), mul_comm _ L₁[0], inv_mul_cancel_left]
      rfl
    have hL₂_eq : L₂[0] * Circle.exp (θ₂ idx) = L₂[i] := by
      dsimp only [θ₂, idx]
      rw [mul_comm L₂[0], show L₂[Fin.cast hlen ⟨i, hi⟩] = L₂[i] from rfl,
        exp_angleDiff_mul (x := L₂[0]) (y := L₂[i])]
    change L₂[0] * σ₀ (L₁[0]⁻¹ * L₁[i]) = L₂[i]
    rw [hL₁_eq, hσ₀ idx, hL₂_eq]
  · obtain rfl : L₁ = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : L₂ = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨Homeomorph.refl Circle, rfl⟩

/-- **Cyclic-list matching via norm-preserving planar homeomorphism**: any two strictly cyclic
lists `L₁, L₂` on `Circle` of the same length are related by a norm-preserving homeomorphism
`Φ : ℂ ≃ₜ ℂ` such that `L₁.map (fun z : Circle ↦ Φ (z : ℂ)) = L₂.map (fun z : Circle ↦ (z : ℂ))`. -/
theorem exists_homeomorph_norm_eq_map_cyclicList {L₁ L₂ : List Circle}
    (h₁ : IsStrictCyclicList L₁) (h₂ : IsStrictCyclicList L₂) (hlen : L₁.length = L₂.length) :
    ∃ Φ : ℂ ≃ₜ ℂ, (∀ z : ℂ, ‖Φ z‖ = ‖z‖) ∧
      L₁.map (fun z : Circle ↦ Φ (z : ℂ)) = L₂.map (fun z : Circle ↦ (z : ℂ)) := by
  obtain ⟨σ, hσ⟩ := exists_circle_homeomorph_map_cyclicList h₁ h₂ hlen
  let σ_sph : Metric.sphere (0 : ℂ) 1 ≃ₜ Metric.sphere (0 : ℂ) 1 :=
    (Circle.homeomorphSphere.symm.trans σ).trans Circle.homeomorphSphere
  refine ⟨σ_sph.sphereCone, σ_sph.norm_sphereCone_apply, ?_⟩
  calc
    L₁.map (fun z : Circle ↦ σ_sph.sphereCone (z : ℂ))
        = L₁.map (fun z : Circle ↦ ((σ z : Circle) : ℂ)) :=
      List.map_congr_left fun z _ ↦ by
        simpa [σ_sph] using σ_sph.sphereCone_apply_coe (Circle.homeomorphSphere z)
    _ = (L₁.map σ).map (fun z : Circle ↦ (z : ℂ)) := by
      rw [List.map_map]; rfl
    _ = L₂.map (fun z : Circle ↦ (z : ℂ)) := by rw [hσ]

/-! ### 3. Explicit cardinal-point witnesses -/

/-- **Positive witness**: the four cardinal circle points `[1, exp (π / 2), -1, exp (-π / 2)]` form
a strictly cyclic counterclockwise list. -/
theorem isStrictCyclicList_cardinal :
    IsStrictCyclicList [1, exp (Real.pi / 2), -1, exp (-Real.pi / 2)] := by
  rw [isStrictCyclicList_four]
  refine ⟨isStrictCyclicTriple_one_exp_pi_div_two_neg_one, ?_⟩
  rcases separates_iff.mp separates_one_neg_one_exp_pi_div_two_exp_neg_pi_div_two with
    h | h
  · exact h.2.rotate.rotate
  · exact (isStrictCyclicTriple_one_exp_pi_div_two_neg_one.asymm h.2).elim

/-- **Negative witness**: swapping the last two cardinal points breaks cyclic ordering, so
`[1, exp (π / 2), exp (-π / 2), -1]` is not strictly cyclic. -/
theorem not_isStrictCyclicList_cardinal_swap :
    ¬ IsStrictCyclicList [1, exp (Real.pi / 2), exp (-Real.pi / 2), -1] := by
  rw [isStrictCyclicList_four]
  rintro ⟨-, h1⟩
  have hgood : IsStrictCyclicTriple 1 (-1) (exp (-Real.pi / 2)) :=
    isStrictCyclicList_cardinal.isStrictCyclicTriple (i := ⟨0, by simp⟩)
      (j := ⟨2, by simp⟩) (k := ⟨3, by simp⟩) (by simp) (by simp)
  exact h1.asymm hgood.rotate

end Circle

end PaperLib

end
