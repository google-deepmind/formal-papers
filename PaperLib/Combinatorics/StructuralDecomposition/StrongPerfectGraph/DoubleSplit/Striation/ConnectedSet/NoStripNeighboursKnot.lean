/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.StripParts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.AttachmentTheorem
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.FromTwist
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.ConnectedSet.EndPatterns
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.Vertex.TwistThroughStrip
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# One knot for a set with no neighbours on the strips

Let `F` be a connected set off a striation, such that every connected subset of `F` with nonlocal
attachments is all of `F`, and suppose `F` has no neighbours on the strips. Take antirungs `Qb` and
`Qt` of two different antistrips, where every vertex of `Qb` has a neighbour in `F`. A twist through
these antistrips and two strips gives a knot, with rungs of the two strips as its paths. Since `F`
has no neighbours on the strips, the attachment theorem for knots gives its third outcome. That is
an odd path in `F` whose ends copy the two ends of a rung on `Qb ∪ Qt`. Its attachments are not
local, so the path uses all of `F`.

## Main results

* `oddPath_copying_ends_on_two_antirungs`: the path copies the ends of a rung

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Outcome 3 of the knot attachment theorem produces the required odd path and strip when `F` has
no neighbours on any strip. -/
private lemma oddPath_of_knot_both_ends_copy_no_strip {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hminEq : ∀ F' : Set V, F' ⊆ F → ConnectedSet Gx F' →
      ¬ LocalForStriation Gx S T (attachments Gx F' (striationVertices S T)) → F' = F)
    (hparall : ∀ (k : Fin m) (kk : Fin n),
      ParallelStripAntistrip Gx (S k) (T kk) ∨ CoParallel Gx (S k) (T kk))
    {i i' : Fin m} {jb : Fin n} {P₀ P₀' Qb Qt P₁ P₂ Q₁ Q₂ P P' R : List V}
    {a₁ b₁ a₂ b₂ x₁ y₁ c d r₁ r₂ : V}
    (hP₀ : IsSRung Gx (S i) P₀) (hP₀' : IsSRung Gx (S i') P₀') (hQb : IsSRung Gxᶜ (T jb) Qb)
    (eP₁ : P₁ = P₀ ∨ P₁ = P₀.reverse) (eP₂ : P₂ = P₀' ∨ P₂ = P₀'.reverse)
    (mQ₁ : ∀ v, v ∈ Q₁ ↔ v ∈ Qb) (mQ₂ : ∀ v, v ∈ Q₂ ↔ v ∈ Qt)
    (hLQ₁ : ∀ v ∈ Q₁, v ∈ striationVertices S T)
    (hp₁ : IsPathFrom Gx P₁ a₁ b₁) (hp₂ : IsPathFrom Gx P₂ a₂ b₂) (hq₁ : IsPathFrom Gxᶜ Q₁ x₁ y₁)
    (l1 : 1 ≤ pathLength P₁) (l2 : 1 ≤ pathLength P₂) (l3 : 1 ≤ pathLength Q₁)
    (N11 : ∀ u ∈ Q₁, ∀ w ∈ ({a₁, b₁} : Set V),
      (¬ Gx.Adj u w ↔ ((w = a₁ ∧ u = y₁) ∨ (w = b₁ ∧ u = x₁))))
    (N21 : ∀ u ∈ Q₁, ∀ w ∈ ({a₂, b₂} : Set V),
      (¬ Gx.Adj u w ↔ ((w = a₂ ∧ u = y₁) ∨ (w = b₂ ∧ u = x₁))))
    (hcase : (c, d, P, P') = (a₁, b₁, P₁, P₂) ∨ (c, d, P, P') = (b₁, a₁, P₁, P₂) ∨
      (c, d, P, P') = (a₂, b₂, P₂, P₁) ∨ (c, d, P, P') = (b₂, a₂, P₂, P₁))
    (hR : IsPathFrom Gx R r₁ r₂) (hRF : ∀ v ∈ R, v ∈ F) (hodd : Odd (pathLength R))
    (hcopy₁ : ∀ w ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
      (Gx.Adj r₁ w ↔ Gx.Adj c w))
    (hcopy₂ : ∀ w ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
      (Gx.Adj r₂ w ↔ Gx.Adj d w))
    (hantiI : Gx.IsAntiCompleteBetween {v : V | v ∈ interior R}
      ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂})) :
    ∃ (Sx : Set V × Set V × Set V) (c' d' : V) (R' : List V) (r' s' : V),
      c' ∈ Sx.1 ∧ d' ∈ Sx.2.2 ∧
      (∀ kk : Fin n, ParallelStripAntistrip Gx Sx (T kk) ∨ CoParallel Gx Sx (T kk)) ∧
      IsPathFrom Gx R' r' s' ∧ Odd (pathLength R') ∧ {v : V | v ∈ R'} = F ∧
      (∀ z ∈ ({v : V | v ∈ Qb} ∪ {v : V | v ∈ Qt} : Set V), (Gx.Adj r' z ↔ Gx.Adj c' z)) ∧
      (∀ z ∈ ({v : V | v ∈ Qb} ∪ {v : V | v ∈ Qt} : Set V), (Gx.Adj s' z ↔ Gx.Adj d' z)) ∧
      Gx.IsAntiCompleteBetween {v : V | v ∈ interior R'}
        ({v : V | v ∈ Qb} ∪ {v : V | v ∈ Qt}) := by
  have hab₁ := isPathFrom_ends_ne hp₁ l1
  have hab₂ := isPathFrom_ends_ne hp₂ l2
  have hxy₁ := isPathFrom_ends_ne hq₁ l3
  obtain ⟨hr₁R, hr₂R⟩ := isPathFrom_ends_mem hR
  have mkStrip : ∀ (i₀ : Fin m) (Pb Pz : List V) (u v : V), IsSRung Gx (S i₀) Pb →
      (Pz = Pb ∨ Pz = Pb.reverse) → IsPathFrom Gx Pz u v →
      ∃ Sx : Set V × Set V × Set V, u ∈ Sx.1 ∧ v ∈ Sx.2.2 ∧
        ∀ kk : Fin n, ParallelStripAntistrip Gx Sx (T kk) ∨ CoParallel Gx Sx (T kk) := by
    intro i₀ Pb Pz u v hPb hrev huv
    rcases hrev with rfl | rfl
    · exact ⟨S i₀, (mem_ends_of_isSRung hPb huv).1, (mem_ends_of_isSRung hPb huv).2,
        fun kk => hparall i₀ kk⟩
    · have h2 := isSRung_reverse hPb
      refine ⟨reverseStrip (S i₀), (mem_ends_of_isSRung h2 huv).1, (mem_ends_of_isSRung h2 huv).2,
        fun kk => ?_⟩
      rcases hparall i₀ kk with h | h
      · exact Or.inr ((coParallel_reverseStrip_left _ _).mpr h)
      · exact Or.inl ((parallel_reverseStrip_left _ _).mpr h)
  have revcase : ∀ (Pb Pz : List V), (Pz = Pb ∨ Pz = Pb.reverse) →
      (Pz.reverse = Pb ∨ Pz.reverse = Pb.reverse) := by
    rintro Pb Pz (rfl | rfl)
    · exact Or.inr rfl
    · exact Or.inl (List.reverse_reverse Pb)
  have hcover : ∀ z ∈ Q₁, Gx.Adj z c ∨ Gx.Adj z d := by
    rcases hcase with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    · exact adj_or_adj_end_of_knotNonadj hab₁ hxy₁ N11
    · exact adj_or_adj_end_of_knotNonadj hab₁.symm hxy₁.symm (knotNonadj_swap_ends N11)
    · exact adj_or_adj_end_of_knotNonadj hab₂ hxy₁ N21
    · exact adj_or_adj_end_of_knotNonadj hab₂.symm hxy₁.symm (knotNonadj_swap_ends N21)
  have hRsetF : {z : V | z ∈ R} = F := by
    refine hminEq _ hRF (connectedSet_setOf_mem_of_isPathList hR.isPathList) ?_
    intro hloc
    obtain ⟨z, hzQ, hznot⟩ := hloc.2.1 jb Qb hQb
    refine hznot ⟨hLQ₁ z ((mQ₁ z).mpr hzQ), ?_⟩
    rcases hcover z ((mQ₁ z).mpr hzQ) with hadj | hadj
    · exact ⟨r₁, hr₁R, ((hcopy₁ z (Or.inl (Or.inr ((mQ₁ z).mpr hzQ)))).mpr hadj.symm).symm⟩
    · exact ⟨r₂, hr₂R, ((hcopy₂ z (Or.inl (Or.inr ((mQ₁ z).mpr hzQ)))).mpr hadj.symm).symm⟩
  have memQQ : ∀ (z : V), z ∈ ({v : V | v ∈ Qb} ∪ {v : V | v ∈ Qt} : Set V) →
      z ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V) := by
    rintro z (hz | hz)
    · exact Or.inl (Or.inr ((mQ₁ z).mpr hz))
    · exact Or.inr ((mQ₂ z).mpr hz)
  have hstrip : ∃ Sx : Set V × Set V × Set V, c ∈ Sx.1 ∧ d ∈ Sx.2.2 ∧
      ∀ kk : Fin n, ParallelStripAntistrip Gx Sx (T kk) ∨ CoParallel Gx Sx (T kk) := by
    rcases hcase with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl, -, -⟩ := h
    · exact mkStrip i P₀ P₁ c d hP₀ eP₁ hp₁
    · exact mkStrip i P₀ P₁.reverse c d hP₀ (revcase P₀ P₁ eP₁) (isPathFrom_reverse hp₁)
    · exact mkStrip i' P₀' P₂ c d hP₀' eP₂ hp₂
    · exact mkStrip i' P₀' P₂.reverse c d hP₀' (revcase P₀' P₂ eP₂) (isPathFrom_reverse hp₂)
  obtain ⟨Sx, hc, hd, hpar⟩ := hstrip
  exact ⟨Sx, c, d, R, r₁, r₂, hc, hd, hpar, hR, hodd, hRsetF,
    fun z hz => hcopy₁ z (memQQ z hz), fun z hz => hcopy₂ z (memQQ z hz),
    fun v hv z hz => hantiI hv (memQQ z hz)⟩

/-- Outcome 4 of the knot attachment theorem cannot occur when `F` has no neighbours on `P₁`. -/
private lemma false_of_knot_copy_antipath_end_no_strip {Gx : SimpleGraph V}
    {P₁ P₂ Q₁ Q₂ Qo : List V} {a₁ b₁ x₁ y₁ x₂ y₂ x y f : V} {F : Set V}
    (hp₁ : IsPathFrom Gx P₁ a₁ b₁) (hq₁ : IsPathFrom Gxᶜ Q₁ x₁ y₁) (hq₂ : IsPathFrom Gxᶜ Q₂ x₂ y₂)
    (l1 : 1 ≤ pathLength P₁) (l3 : 1 ≤ pathLength Q₁) (l4 : 1 ≤ pathLength Q₂)
    (N11 : ∀ u ∈ Q₁, ∀ w ∈ ({a₁, b₁} : Set V),
      (¬ Gx.Adj u w ↔ ((w = a₁ ∧ u = y₁) ∨ (w = b₁ ∧ u = x₁))))
    (N12 : ∀ u ∈ Q₂, ∀ w ∈ ({a₁, b₁} : Set V),
      (¬ Gx.Adj u w ↔ ((w = a₁ ∧ u = y₂) ∨ (w = b₁ ∧ u = x₂))))
    (hnoP₁ : ∀ v ∈ P₁, ∀ f ∈ F, ¬ Gx.Adj v f) (hfF : f ∈ F)
    (hcase : (x, y, Qo) = (x₁, y₁, Q₂) ∨ (x, y, Qo) = (y₁, x₁, Q₂) ∨
      (x, y, Qo) = (x₂, y₂, Q₁) ∨ (x, y, Qo) = (y₂, x₂, Q₁))
    (hcopy : ∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Qo} : Set V),
      (Gx.Adj f w ↔ Gx.Adj x w)) : False := by
  obtain ⟨ha₁P, hb₁P⟩ := isPathFrom_ends_mem hp₁
  obtain ⟨hx₁Q, hy₁Q⟩ := isPathFrom_ends_mem hq₁
  obtain ⟨hx₂Q, hy₂Q⟩ := isPathFrom_ends_mem hq₂
  have hab₁ := isPathFrom_ends_ne hp₁ l1
  have hxy₁ := isPathFrom_ends_ne hq₁ l3
  have hxy₂ := isPathFrom_ends_ne hq₂ l4
  have step : ∀ v ∈ P₁, Gx.Adj x v → False :=
    fun v hv hxv => hnoP₁ v hv f hfF ((hcopy v (Or.inl (Or.inl hv))).mpr hxv).symm
  rcases hcase with h | h | h | h <;> simp only [Prod.mk.injEq] at h
  · exact step a₁ ha₁P (h.1 ▸ adj_end_of_knotNonadj hab₁ hxy₁ hx₁Q N11)
  · exact step b₁ hb₁P
      (h.1 ▸ adj_end_of_knotNonadj hab₁.symm hxy₁.symm hy₁Q (knotNonadj_swap_ends N11))
  · exact step a₁ ha₁P (h.1 ▸ adj_end_of_knotNonadj hab₁ hxy₂ hx₂Q N12)
  · exact step b₁ hb₁P
      (h.1 ▸ adj_end_of_knotNonadj hab₁.symm hxy₂.symm hy₂Q (knotNonadj_swap_ends N12))

/-- Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either, and let `(S, T)` be a striation. Let `F` be a connected
set off the striation such that every connected subset of `F` with nonlocal attachments equals `F`,
and suppose `F` has no neighbours on the strips. Let `Qb` and `Qt` be antirungs of two different
antistrips, where every vertex of `Qb` has a neighbour in `F`. Then `F` is the vertex set of an odd
path from `r₁` to `r₂`. There are a triple `(A, C, B)`, parallel or co-parallel to every antistrip,
and vertices `c ∈ A` and `d ∈ B`, such that `r₁` and `r₂` have the same neighbours as `c` and `d` in
`Qb ∪ Qt`, and the interior of the path has no neighbours in `Qb ∪ Qt`. -/
theorem oddPath_copying_ends_on_two_antirungs [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hG : IsBerge Gx)
    (hnoenl : ¬ ∃ (k : ℕ) (J' : SimpleGraph (Fin k)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears Gx J' ∨ Appears Gxᶜ J'))
    (hnoover : ¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V)
      (φ : H.lineGraph ≃g Gx.induce K'),
      IsAppearance Gx (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gx H K' φ)
    (hnoovercompl : ¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V)
      (φ : H.lineGraph ≃g Gxᶜ.induce K'),
      IsAppearance Gxᶜ (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gxᶜ H K' φ)
    (hL : IsStriation Gx S T)
    (hFsub : F ⊆ (striationVertices S T)ᶜ) (hFconn : ConnectedSet Gx F)
    (hminEq : ∀ F' : Set V, F' ⊆ F → ConnectedSet Gx F' →
      ¬ LocalForStriation Gx S T (attachments Gx F' (striationVertices S T)) → F' = F)
    (hno : ∀ k : Fin m, Gx.IsAntiCompleteBetween F (stripVertices (S k)))
    (i : Fin m) {jb jt : Fin n} (hbt : jb ≠ jt)
    {Qb Qt : List V} (hQb : IsSRung Gxᶜ (T jb) Qb) (hQt : IsSRung Gxᶜ (T jt) Qt)
    (hQball : ∀ v ∈ Qb, ∃ f ∈ F, Gx.Adj v f) :
    ∃ (Sx : Set V × Set V × Set V) (c d : V) (R : List V) (r₁ r₂ : V),
      c ∈ Sx.1 ∧ d ∈ Sx.2.2 ∧
      (∀ kk : Fin n, ParallelStripAntistrip Gx Sx (T kk) ∨ CoParallel Gx Sx (T kk)) ∧
      IsPathFrom Gx R r₁ r₂ ∧ Odd (pathLength R) ∧ {v : V | v ∈ R} = F ∧
      (∀ z ∈ ({v : V | v ∈ Qb} ∪ {v : V | v ∈ Qt} : Set V), (Gx.Adj r₁ z ↔ Gx.Adj c z)) ∧
      (∀ z ∈ ({v : V | v ∈ Qb} ∪ {v : V | v ∈ Qt} : Set V), (Gx.Adj r₂ z ↔ Gx.Adj d z)) ∧
      Gx.IsAntiCompleteBetween {v : V | v ∈ interior R}
        ({v : V | v ∈ Qb} ∪ {v : V | v ∈ Qt}) := by
  classical
  obtain ⟨hstrips, -, -, -, -, -, -, -, -, -, -, hparall, -⟩ := id hL
  obtain ⟨i', hii', htw⟩ := exists_twist_with_fixed_strip hL i hbt
  obtain ⟨P₀, hP₀⟩ := IsStrip.exists_sRung (hstrips i)
  obtain ⟨P₀', hP₀'⟩ := IsStrip.exists_sRung (hstrips i')
  obtain ⟨P₁, P₂, Q₁, Q₂, eP₁, eP₂, eQ₁, eQ₂, hknot⟩ :=
    exists_knot_of_twist hL hii' hbt htw hP₀ hP₀' hQb hQt
  have mP₁ := mem_iff_mem_of_eq_or_reverse eP₁; have mP₂ := mem_iff_mem_of_eq_or_reverse eP₂
  have mQ₁ := mem_iff_mem_of_eq_or_reverse eQ₁; have mQ₂ := mem_iff_mem_of_eq_or_reverse eQ₂
  have hVP₁ : ∀ v ∈ P₁, v ∈ stripVertices (S i) :=
    fun v hv => mem_stripVertices_of_isSRung hP₀ ((mP₁ v).mp hv)
  have hVP₂ : ∀ v ∈ P₂, v ∈ stripVertices (S i') :=
    fun v hv => mem_stripVertices_of_isSRung hP₀' ((mP₂ v).mp hv)
  have hLQ₁ : ∀ v ∈ Q₁, v ∈ striationVertices S T :=
    fun v hv => Set.mem_union_right _
      (Set.mem_iUnion.mpr ⟨jb, mem_stripVertices_of_isSRung hQb ((mQ₁ v).mp hv)⟩)
  have hnoP₁ : ∀ v ∈ P₁, ∀ f ∈ F, ¬ Gx.Adj v f :=
    fun _ hv _ hf hadj => hno i hf (hVP₁ _ hv) hadj.symm
  have hnoP₂ : ∀ v ∈ P₂, ∀ f ∈ F, ¬ Gx.Adj v f :=
    fun _ hv _ hf hadj => hno i' hf (hVP₂ _ hv) hadj.symm
  let K : Set V := {v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}
  have hFK : F ⊆ Kᶜ := fun f hf hfK => hFsub hf (by
    rcases hfK with ((hv | hv) | hv) | hv
    · exact Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨i, hVP₁ f hv⟩)
    · exact Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨i', hVP₂ f hv⟩)
    · exact hLQ₁ f hv
    · exact Set.mem_union_right _
        (Set.mem_iUnion.mpr ⟨jt, mem_stripVertices_of_isSRung hQt ((mQ₂ f).mp hv)⟩))
  obtain ⟨a₁, b₁, a₂, b₂, x₁, y₁, x₂, y₂, hp₁, hp₂, hq₁, hq₂,
    -, -, -, -, -, -, l1, l2, l3, l4, -, -, -, -, -, -, N11, N12, N21, -⟩ := id hknot
  have hnl : ¬ LocalForKnot Gx P₁ P₂ Q₁ Q₂ (attachments Gx F K) := fun ⟨_, hnQ₁, _, _⟩ =>
    hnQ₁ (fun z hz => ⟨Or.inl (Or.inr hz), hQball z ((mQ₁ z).mp hz)⟩)
  rcases attachment_outcomes_of_nonlocal_knot Gx hG P₁ P₂ Q₁ Q₂
      a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hp₁ hp₂ hq₁ hq₂ K rfl hnoenl hnoover
      hnoovercompl F hFK hFconn hnl with h1 | h2 | h3 | h4
  · obtain ⟨f, hfF, -, ⟨v, ⟨hfv, -⟩, hvP⟩, -, -⟩ := h1
    exact (hnoP₁ v hvP f hfF hfv.symm).elim
  · obtain ⟨e, P, P', hcase, R, r₁, r₂, hR, hRF, -, -, ⟨z, ⟨hzP, -⟩, hr₂z⟩, -⟩ := h2
    have hr₂F : r₂ ∈ F := hRF r₂ (List.mem_of_mem_getLast? hR.getLast?_eq)
    rcases hcase with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl, rfl⟩ := h
    · exact (hnoP₁ z hzP r₂ hr₂F hr₂z.symm).elim
    · exact (hnoP₁ z hzP r₂ hr₂F hr₂z.symm).elim
    · exact (hnoP₂ z hzP r₂ hr₂F hr₂z.symm).elim
    · exact (hnoP₂ z hzP r₂ hr₂F hr₂z.symm).elim
  · obtain ⟨c, d, P, P', hcase, R, r₁, r₂, hR, hRF, hodd, hcopy₁, hcopy₂, hantiI, -⟩ := h3
    exact oddPath_of_knot_both_ends_copy_no_strip hminEq hparall hP₀ hP₀' hQb eP₁ eP₂ mQ₁ mQ₂
      hLQ₁ hp₁ hp₂ hq₁ l1 l2 l3 N11 N21 hcase hR hRF hodd hcopy₁ hcopy₂ hantiI
  · obtain ⟨x, y, Qo, hcase, f, hfF, hcopy, -⟩ := h4
    exact (false_of_knot_copy_antipath_end_no_strip hp₁ hq₁ hq₂ l1 l3 l4 N11 N12 hnoP₁ hfF
      hcase hcopy).elim

end PaperLib.PerfectGraph
