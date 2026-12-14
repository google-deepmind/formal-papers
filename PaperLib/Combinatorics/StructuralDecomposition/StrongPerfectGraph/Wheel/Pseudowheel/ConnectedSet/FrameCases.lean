/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.ConnectedSet.AttachmentFrame
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.ConnectedSet.MinimalCounterexample
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SubpathSlice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.ConnectedSet.CompleteMember
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.ConnectedSet.TwoVertices
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Building the frame and a special case

Let `G` be in `F₇`, and let `(X, Y, P)` be an optimal pseudowheel, where `P` runs from `p₁` to `pₙ`.
Let `F` be a smallest connected set off `X ∪ Y` and `P`, with no `Y`-complete vertex, that has no
covering subpath. If an attachment at position `a > 0` is followed by a `Y`-complete vertex at
position `b`, this file builds the frame of attachments. It also rules out the case where the second
subpath is the single vertex `p₁`.

## Main results

* `exists_attachmentFrame`: the frame exists
* `false_of_zero_exception`: the special case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section
namespace PaperLib.PerfectGraph
open PaperLib.SimpleGraph (IsBerge)
variable {V : Type*}

/-- If `P` has at least two vertices and its tail begins with `q₂`, then `P[1] = q₂`. -/
private theorem second_eq_of_tail_head? {W : Type*} {P : List W} {q₂ : W} (h1lt : 1 < P.length)
    (hq₂h : P.tail.head? = some q₂) : P[1]'h1lt = q₂ := by
  have h := hq₂h
  rw [List.head?_eq_getElem?,
    List.getElem?_eq_getElem (show 0 < P.tail.length by rw [List.length_tail]; omega)] at h
  simpa using h

/-- A covering subpath `R` of a proper connected subset of `F` determines an interval `[a₁, b₁]`
of indices on `P` containing all vertices of `R`, with no `Y`-complete vertex strictly inside. -/
private theorem exists_covering_subpath_indices {G : SimpleGraph V} {Y : Set V}
    {P R : List V} (hP : IsPathList G P) (hR : IsPathList G R) (hRinf : R <:+: P)
    (hRint : ∀ z ∈ interior R, ¬ VertexComplete G z Y) :
    ∃ (a₁ b₁ : ℕ), a₁ < P.length ∧ b₁ < P.length ∧ a₁ ≤ b₁ ∧
      (∀ (j : ℕ) (hj : j < P.length), P[j]'hj ∈ R ↔ a₁ ≤ j ∧ j ≤ b₁) ∧
      (∀ (j : ℕ) (hj : j < P.length), a₁ < j → j < b₁ → ¬ VertexComplete G (P[j]'hj) Y) := by
  have hnd : P.Nodup := hP.nodup
  have hRsub : ∀ z ∈ R, z ∈ P := by
    obtain ⟨s, t, hst⟩ := hRinf
    intro z hz; rw [← hst]; simp [hz]
  obtain ⟨a₁, ha₁le, hmemR, horR⟩ := exists_index_of_subpath hP hR hRsub
  have hRpos : 0 < R.length := path_length_pos hR
  set b₁ : ℕ := a₁ + R.length - 1
  have hb₁lt : b₁ < P.length := by omega
  have hb₁span : b₁ - a₁ + 1 = R.length := by omega
  refine ⟨a₁, b₁, by omega, hb₁lt, by omega, ?_, ?_⟩
  · intro j hj
    rw [hmemR]
    refine ⟨?_, fun ⟨h1, h2⟩ => ⟨j, hj, h1, by omega, rfl⟩⟩
    rintro ⟨i, hi, h1, h2, he⟩
    have hij : i = j := (List.Nodup.getElem_inj_iff hnd).mp he
    subst hij
    exact ⟨h1, by omega⟩
  · intro j hj h1 h2 hjY
    apply hRint (P[j]'hj) _ hjY
    rcases horR with he | he
    · rw [he, ← hb₁span]
      exact (mem_interior_slice_iff hP (by omega) hb₁lt).mpr ⟨j, hj, h1, h2, rfl⟩
    · rw [← mem_interior_reverse, he, ← hb₁span]
      exact (mem_interior_slice_iff hP (by omega) hb₁lt).mpr ⟨j, hj, h1, h2, rfl⟩

/-- Elements of a list tail are exactly the elements at indices `i ≥ 1`. -/
private theorem mem_tail_iff_getElem (Q : List V) (z : V) :
    z ∈ Q.tail ↔ ∃ (i : ℕ) (hi : i < Q.length), 1 ≤ i ∧ Q[i]'hi = z := by
  constructor
  · intro hz
    obtain ⟨j, hj, hjz⟩ := List.mem_iff_getElem.mp hz
    have hj' : j + 1 < Q.length := by simp only [List.length_tail] at hj; omega
    exact ⟨j + 1, hj', by omega, by rw [← hjz]; simp⟩
  · rintro ⟨i, hi, hi1, rfl⟩
    have hj : i - 1 < Q.tail.length := by rw [List.length_tail]; omega
    have he : Q.tail[i - 1]'hj = Q[i]'hi := by
      simp only [List.getElem_tail]; exact getElem_index_congr Q (by omega) (by omega) hi
    rw [← he]; exact List.getElem_mem hj

/-- Elements of `L.drop d` are exactly the elements of `L` at indices `j ≥ d`. -/
private theorem mem_drop_iff_getElem (L : List V) (d : ℕ) (z : V) :
    z ∈ L.drop d ↔ ∃ (j : ℕ) (hj : j < L.length), d ≤ j ∧ L[j]'hj = z := by
  constructor
  · intro hz
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hz
    have hj : d + r < L.length := by simp only [List.length_drop] at hr; omega
    exact ⟨d + r, hj, by omega, by simp⟩
  · rintro ⟨j, hj, hdj, rfl⟩
    have hr : j - d < (L.drop d).length := by rw [List.length_drop]; omega
    have he : (L.drop d)[j - d]'hr = L[j]'hj := by
      simp only [List.getElem_drop]; exact getElem_index_congr L (by omega) (by omega) hj
    rw [← he]; exact List.getElem_mem hr

/-- The tail of a path `Q` in `F ∪ {P[a]}` from `P[a]` to an `X`-complete vertex of `F` must
exhaust `F` when `F` is a smallest uncovered attaching set and `P[b]` is `Y`-complete. -/
private theorem minimal_path_tail_eq [Finite V] {G : SimpleGraph V}
    {X Y : Set V} {P Q : List V} {p₁ pₙ fX : V} {F : Set V}
    (hP : IsPathList G P) (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hpₙY : ¬ VertexComplete G pₙ Y)
    (hmin : IsMinimalUncoveredSet G X Y P p₁ pₙ F)
    {a b : ℕ} (halen : a < P.length) (hblen : b < P.length) (ha0 : 0 < a) (hab : a < b)
    (hbY : VertexComplete G (P[b]'hblen) Y)
    (hQl : IsPathList G Q) (hQlen2 : 2 ≤ Q.length)
    (hQhead : Q.head? = some (P[a]'halen)) (hQtailSub : {z : V | z ∈ Q.tail} ⊆ F)
    (hfXmem : fX ∈ Q.tail) (hfXX : VertexComplete G fX X) :
    F = {z : V | z ∈ Q.tail} := by
  have hnd : P.Nodup := hP.nodup
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have ⟨⟨hFout, _, hFY⟩, _, hFmin⟩ := hmin
  have hQtailConn : ConnectedSet G {z : V | z ∈ Q.tail} := connectedSet_setOf_mem_of_isPathList
    (by simpa only [List.drop_one] using isPathList_drop hQl (by omega : 1 < Q.length))
  have hQ1lt : 1 < Q.length := by omega
  have hQfirstMem : Q[1]'hQ1lt ∈ Q.tail :=
    (mem_tail_iff_getElem Q _).mpr ⟨1, hQ1lt, le_rfl, rfl⟩
  have hQa1 : G.Adj (P[a]'halen) (Q[1]'hQ1lt) := by
    have hadj := path_adj_succ hQl (by omega : 0 + 1 < Q.length)
    rwa [getElem_zero_of_head? hQhead (by omega)] at hadj
  apply Set.Subset.antisymm ?_ hQtailSub
  by_contra hnot
  have hcardlt : {z : V | z ∈ Q.tail}.ncard < F.ncard := Set.ncard_lt_ncard
    (Set.ssubset_iff_subset_ne.2 ⟨hQtailSub, fun he => hnot (he ▸ Set.Subset.rfl)⟩)
    (Set.toFinite F)
  have hAdmTail : IsAttachingSet G X Y P {z : V | z ∈ Q.tail} :=
    ⟨fun z hz => hFout z (hQtailSub hz), hQtailConn, fun z hz => hFY z (hQtailSub hz)⟩
  obtain ⟨R, hRl, hRinf, hRatt, hRint, hRend⟩ := hFmin _ hAdmTail hcardlt
  have haR : P[a]'halen ∈ R :=
    hRatt _ ⟨List.getElem_mem halen, Q[1]'hQ1lt, hQfirstMem, hQa1⟩
  rcases hRend ⟨fX, hfXmem, hfXX⟩ with hsingle | hlastR
  · have haeq : P[a]'halen = p₁ := by
      have : P[a]'halen ∈ ({p₁} : Set V) := by rw [← hsingle]; exact haR
      simpa using this
    rw [← hp0] at haeq
    have := (List.Nodup.getElem_inj_iff hnd).mp haeq
    omega
  · obtain ⟨aR, bR, -, -, -, hRrange, hRnoY⟩ :=
      exists_covering_subpath_indices hP hRl hRinf hRint
    have hra := (hRrange a halen).mp haR
    have hrn := (hRrange (P.length - 1) hnlt).mp (hpn ▸ hlastR)
    have hbn : b ≠ P.length - 1 := fun he =>
      hpₙY (hpn ▸ (getElem_index_congr P he hblen hnlt ▸ hbY))
    exact hRnoY b hblen (by omega) (by omega) hbY

/-- Any shortest path `Q` from `P[a]` to an `X`-complete vertex of `F` through `F` has `Q.tail`
exhausting `F`, by minimality of `F`. -/
private theorem exists_minimal_xComplete_path [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {X Y : Set V} {P : List V} {p₁ pₙ : V} (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    {F : Set V} (hmin : IsMinimalUncoveredSet G X Y P p₁ pₙ F)
    {a b : ℕ} (halen : a < P.length) (hblen : b < P.length) (ha0 : 0 < a) (hab : a < b)
    (haatt : (P[a]'halen) ∈ attachments G F {w : V | w ∈ P})
    (hbY : VertexComplete G (P[b]'hblen) Y) :
    ∃ Q : List V, ∃ (hQl : IsPathList G Q) (hQlen3 : 3 ≤ Q.length),
      IsPathFrom G Q (P[a]'halen) (Q[Q.length - 1]'(by omega)) ∧
      (∀ z : V, z ∈ Q.tail ↔ z ∈ F) ∧
      (∀ z : V, z ∈ F ↔ ∃ (i : ℕ) (hi : i < Q.length), 1 ≤ i ∧ Q[i]'hi = z) ∧
      VertexComplete G (Q[Q.length - 1]'(by omega)) X ∧
      (∀ z ∈ F, VertexComplete G z X → z = Q[Q.length - 1]'(by omega)) := by
  classical
  obtain ⟨-, _, _, qₙ, ⟨hPfrom, -, -, hPlen⟩, -, -, -, -, hqₙY0⟩ := hopt.1
  have hP : IsPathList G P := hPfrom.1
  have hqn : qₙ = pₙ := Option.some_injective _ (hPfrom.2.2.symm.trans hlast)
  have hpₙY : ¬ VertexComplete G pₙ Y := hqn ▸ hqₙY0
  have ⟨⟨hFout, hFconn, _⟩, hFnoCov, _⟩ := hmin
  have hFP : ∀ f ∈ F, f ∉ P := fun f hf => (hFout f hf).2
  have hFcard : 2 ≤ F.ncard :=
    two_le_ncard_of_not_hasCoveringSubpath G hG X Y P p₁ pₙ hopt hhead hlast F hmin.1 hFnoCov
  obtain ⟨fX, hfXF, hfXX⟩ :=
    exists_xComplete_mem_of_minimal G hG X Y P p₁ pₙ hopt hhead hlast F hmin
  obtain ⟨-, fₐ, hfₐF, hafₐ⟩ := haatt
  have hUconn : ConnectedSet G (F ∪ {P[a]'halen}) :=
    connectedSet_union_singleton hFconn ⟨fₐ, hfₐF, hafₐ⟩
  obtain ⟨T, hTfrom, hTin⟩ := exists_isPathFrom_of_connected hUconn
    (show P[a]'halen ∈ F ∪ {P[a]'halen} from Or.inr rfl)
    (show fX ∈ F ∪ {P[a]'halen} from Or.inl hfXF)
  have hTl : IsPathList G T := hTfrom.1
  have hTpos : 0 < T.length := path_length_pos hTl
  have hT0 : T[0]'hTpos = P[a]'halen := getElem_zero_of_head? hTfrom.2.1 hTpos
  have hTlast : T[T.length - 1]'(by omega) = fX := getElem_last_of_getLast? hTfrom.2.2 hTpos
  have hTaF : P[a]'halen ∉ F := fun h => hFP _ h (List.getElem_mem halen)
  have hTlen2 : 2 ≤ T.length := by
    by_contra h
    have he : (0 : ℕ) = T.length - 1 := by omega
    exact hTaF (by rw [← hT0, getElem_index_congr T he hTpos (by omega), hTlast]; exact hfXF)
  have hexK : ∃ k, ∃ hk : k < T.length, 0 < k ∧ VertexComplete G (T[k]'hk) X :=
    ⟨T.length - 1, by omega, by omega, hTlast ▸ hfXX⟩
  obtain ⟨hklen, hkpos, hkX⟩ := Nat.find_spec hexK
  set k : ℕ := Nat.find hexK
  have hkmin : ∀ (i : ℕ) (hi : i < T.length), 0 < i → i < k →
      ¬ VertexComplete G (T[i]'hi) X := fun i hi hi0 hik hiX => Nat.find_min hexK hik ⟨hi, hi0, hiX⟩
  set Q : List V := T.take (k + 1) with hQdef
  have hQlen : Q.length = k + 1 := by rw [hQdef, List.length_take]; omega
  have hQl : IsPathList G Q := hQdef ▸ isPathList_take hTl (by omega)
  have hQfrom : IsPathFrom G Q (P[a]'halen) (T[k]'hklen) := by
    refine ⟨hQl, ?_, ?_⟩
    · rw [hQdef, List.head?_take, ite_eq_right (by omega)]; exact hTfrom.2.1
    · rw [hQdef, List.getLast?_take, ite_eq_right (by omega)]
      simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hklen, Option.some_or]
  have hQtailSub : {z : V | z ∈ Q.tail} ⊆ F := by
    intro z hz
    have hzT : z ∈ T := List.mem_of_mem_take (hQdef ▸ List.mem_of_mem_tail hz)
    rcases hTin z hzT with hzF | hza
    · exact hzF
    · have hza' : z = P[a]'halen := by simpa using hza
      obtain ⟨l, hQlcons⟩ := List.head?_eq_some_iff.mp hQfrom.2.1
      have hQnd := hQl.nodup
      rw [hQlcons, List.nodup_cons] at hQnd
      exact absurd (by simpa [hQlcons, hza'] using hz) hQnd.1
  have hQlastEq : Q[Q.length - 1]'(by omega) = T[k]'hklen := by
    have hkQ : k < Q.length := by omega
    calc Q[Q.length - 1]'(by omega) = Q[k]'hkQ :=
          getElem_index_congr Q (by omega) (by omega) hkQ
      _ = T[k]'hklen := by simp [Q]
  have hQlastMem : T[k]'hklen ∈ Q.tail :=
    (mem_tail_iff_getElem Q _).mpr ⟨Q.length - 1, by omega, by omega, hQlastEq⟩
  have hTailEq : F = {z : V | z ∈ Q.tail} :=
    minimal_path_tail_eq hP hhead hlast hpₙY hmin halen hblen ha0 hab hbY hQl (by omega)
      hQfrom.2.1 hQtailSub hQlastMem hkX
  have hQlen3 : 3 ≤ Q.length := by
    have hcard : F.ncard ≤ Q.tail.length := by
      rw [hTailEq, ← List.coe_toFinset, Set.ncard_coe_finset]
      exact List.toFinset_card_le _
    simp only [List.length_tail] at hcard; omega
  have hFmem : ∀ z : V, z ∈ F ↔ ∃ (i : ℕ) (hi : i < Q.length), 1 ≤ i ∧ Q[i]'hi = z := fun z => by
    rw [hTailEq]; exact mem_tail_iff_getElem Q z
  refine ⟨Q, hQl, hQlen3, hQlastEq ▸ hQfrom, fun z => by simp only [hTailEq, Set.mem_ofPred_eq],
    hFmem, hQlastEq ▸ hkX, ?_⟩
  intro z hzF hzX
  obtain ⟨i, hi, hi1, rfl⟩ := (hFmem z).mp hzF
  have : ¬ i < k := fun hik => by
    have hQiT : Q[i]'hi = T[i]'(by omega) := by simp [Q]
    exact hkmin i (by omega) (by omega) hik (hQiT ▸ hzX)
  exact getElem_index_congr Q (by omega) hi (by omega)

/-- The interior and the tail-from-index-2 of a path `Q` of length at least `3` whose tail is `F`
form two connected proper subsets of `F` containing `Q[1]` and `Q.getLast` respectively. -/
private theorem path_tail_subparts {G : SimpleGraph V} {Q : List V} {F : Set V} {u : V}
    (hQl : IsPathList G Q) (hQlen3 : 3 ≤ Q.length)
    (hQfrom : IsPathFrom G Q u (Q[Q.length - 1]'(by omega)))
    (hQtailF : ∀ z : V, z ∈ Q.tail ↔ z ∈ F)
    (hFmem : ∀ z : V, z ∈ F ↔ ∃ (i : ℕ) (hi : i < Q.length), 1 ≤ i ∧ Q[i]'hi = z) :
    let F₁ : Set V := {z : V | z ∈ interior Q}
    let F₂ : Set V := {z : V | z ∈ Q.drop 2}
    F₁ ⊂ F ∧ F₂ ⊂ F ∧ ConnectedSet G F₁ ∧ ConnectedSet G F₂ ∧
      Q[1]'(by omega) ∈ F₁ ∧ Q[Q.length - 1]'(by omega) ∈ F₂ := by
  intro F₁ F₂
  have hQ1lt : 1 < Q.length := by omega
  have hfkF : Q[Q.length - 1]'(by omega) ∈ F :=
    (hFmem _).mpr ⟨Q.length - 1, by omega, by omega, rfl⟩
  have hf1F : Q[1]'hQ1lt ∈ F := (hFmem _).mpr ⟨1, hQ1lt, le_rfl, rfl⟩
  have hF₁sub : F₁ ⊆ F := fun z hz => (hQtailF z).mp (List.mem_of_mem_dropLast hz)
  have hF₂sub : F₂ ⊆ F := fun z hz => by
    have hdrop : Q.drop 2 = Q.tail.tail := by
      cases Q with | nil => rfl | cons x l => cases l <;> rfl
    exact (hQtailF z).mp (List.mem_of_mem_tail (by rw [← hdrop]; exact hz))
  have hfknotF₁ : Q[Q.length - 1]'(by omega) ∉ F₁ := fun hz => by
    obtain ⟨i, hi, -, hi2, he⟩ := exists_getElem_of_mem_interior hQl hz
    have hieq : i = Q.length - 1 := (List.Nodup.getElem_inj_iff hQl.nodup).mp he
    omega
  have hf1notF₂ : Q[1]'hQ1lt ∉ F₂ := fun hz => by
    obtain ⟨i, hi, hi2, he⟩ := (mem_drop_iff_getElem Q 2 _).mp hz
    have := (List.Nodup.getElem_inj_iff hQl.nodup).mp he
    omega
  refine ⟨Set.ssubset_iff_subset_ne.2 ⟨hF₁sub, fun he => hfknotF₁ (he ▸ hfkF)⟩,
    Set.ssubset_iff_subset_ne.2 ⟨hF₂sub, fun he => hf1notF₂ (he ▸ hf1F)⟩,
    connectedSet_interior hQfrom,
    connectedSet_setOf_mem_of_isPathList (isPathList_drop hQl (by omega)),
    getElem_mem_interior hQl hQ1lt (by omega) (by omega),
    (mem_drop_iff_getElem Q 2 _).mpr ⟨Q.length - 1, by omega, by omega, rfl⟩⟩

/-- Let `G` be in `F₇`, and let `(X, Y, P)` be an optimal pseudowheel, where `P` runs from `p₁` to
`pₙ`. Let `F` be a smallest connected set off `X ∪ Y` and `P`, with no `Y`-complete vertex, that has
no covering subpath. If the vertex at position `a > 0` is an attachment of `F` and the vertex at a
later position `b` is `Y`-complete, then an attachment frame exists. -/
theorem exists_attachmentFrame [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (F : Set V) (hmin : IsMinimalUncoveredSet G X Y P p₁ pₙ F)
    (a b : ℕ) (halen : a < P.length) (hblen : b < P.length)
    (ha0 : 0 < a) (hab : a < b)
    (haatt : (P[a]'halen) ∈ attachments G F {w : V | w ∈ P})
    (hbY : VertexComplete G (P[b]'hblen) Y) :
    Nonempty (AttachmentFrame G X Y P F a b halen) := by
  classical
  obtain ⟨-, _, _, _, ⟨hPfrom, -, -, hPlen⟩, -, -, -, -, -⟩ := hopt.1
  have hP : IsPathList G P := hPfrom.1
  have hnd : P.Nodup := hP.nodup
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have ⟨⟨hFout, _, hFY⟩, _, hFmin⟩ := hmin
  obtain ⟨Q, hQl, hQlen3, hQfrom, hQtailF, hFmem, hfkX, huniqueX⟩ :=
    exists_minimal_xComplete_path hG hopt hhead hlast hmin halen hblen ha0 hab haatt hbY
  have hQ1lt : 1 < Q.length := by omega
  have hQa1 : G.Adj (P[a]'halen) (Q[1]'hQ1lt) := by
    have hadj := path_adj_succ hQl (by omega : 0 + 1 < Q.length)
    rwa [getElem_zero_of_head? hQfrom.2.1 (by omega)] at hadj
  set F₁ : Set V := {z : V | z ∈ interior Q}
  set F₂ : Set V := {z : V | z ∈ Q.drop 2}
  obtain ⟨hF₁proper, hF₂proper, hF₁conn, hF₂conn, hf1F₁, hfkF₂⟩ :=
    path_tail_subparts hQl hQlen3 hQfrom hQtailF hFmem
  obtain ⟨P₁, hP₁, hP₁inf, hP₁att, hP₁int, -⟩ := hFmin F₁
    ⟨fun z hz => hFout z (hF₁proper.1 hz), hF₁conn, fun z hz => hFY z (hF₁proper.1 hz)⟩
    (Set.ncard_lt_ncard hF₁proper (Set.toFinite F))
  obtain ⟨P₂, hP₂, hP₂inf, hP₂att, hP₂int, hP₂end⟩ := hFmin F₂
    ⟨fun z hz => hFout z (hF₂proper.1 hz), hF₂conn, fun z hz => hFY z (hF₂proper.1 hz)⟩
    (Set.ncard_lt_ncard hF₂proper (Set.toFinite F))
  obtain ⟨a₁, b₁, -, -, -, hP₁range, hP₁noY⟩ :=
    exists_covering_subpath_indices hP hP₁ hP₁inf hP₁int
  obtain ⟨a₂, b₂, ha₂lt, hb₂lt, ha₂b₂, hP₂range, hP₂noY⟩ :=
    exists_covering_subpath_indices hP hP₂ hP₂inf hP₂int
  have haatt₁ : P[a]'halen ∈ attachments G F₁ {z : V | z ∈ P} :=
    ⟨List.getElem_mem halen, Q[1]'hQ1lt, hf1F₁, hQa1⟩
  have hP₂ends : (a₂ = 0 ∧ b₂ = 0) ∨ b₂ = P.length - 1 := by
    rcases hP₂end ⟨Q[Q.length - 1]'(by omega), hfkF₂, hfkX⟩ with hs | hn
    · left
      have hsetmem : ∀ z ∈ P₂, z = p₁ := fun z hz => by
        have : z ∈ ({p₁} : Set V) := by rw [← hs]; exact hz
        simpa using this
      have haeq := hsetmem _ ((hP₂range a₂ ha₂lt).mpr ⟨le_rfl, ha₂b₂⟩)
      have hbeq := hsetmem _ ((hP₂range b₂ hb₂lt).mpr ⟨ha₂b₂, le_rfl⟩)
      rw [← hp0] at haeq hbeq
      exact ⟨(List.Nodup.getElem_inj_iff hnd).mp haeq, (List.Nodup.getElem_inj_iff hnd).mp hbeq⟩
    · right
      have := ((hP₂range _ hnlt).mp (hpn ▸ hn)).2
      omega
  have hW₁ex : ∃ j, ∃ hj : j < P.length, P[j]'hj ∈ attachments G F₁ {z : V | z ∈ P} :=
    ⟨a, halen, haatt₁⟩
  obtain ⟨hαlt, hαatt⟩ := Nat.find_spec hW₁ex
  set α : ℕ := Nat.find hW₁ex
  have hαmin : ∀ (j : ℕ) (hj : j < P.length), j < α →
      P[j]'hj ∉ attachments G F₁ {z : V | z ∈ P} := fun j hj hjα hatt =>
    Nat.find_min hW₁ex hjα ⟨hj, hatt⟩
  obtain ⟨β, -, ⟨hβlt, hβatt⟩, hβmax⟩ := exists_greatest_index_below
    (Q := fun j => ∃ hj : j < P.length, P[j]'hj ∈ attachments G F₁ {z : V | z ∈ P})
    P.length ⟨α, hαlt, hαlt, hαatt⟩
  have hαa : α ≤ a := by by_contra hlt; exact hαmin a halen (by omega) haatt₁
  have haβ : a ≤ β := hβmax a halen ⟨halen, haatt₁⟩
  have ha₁α : a₁ ≤ α := ((hP₁range α hαlt).mp (hP₁att _ hαatt)).1
  have hβb₁ : β ≤ b₁ := ((hP₁range β hβlt).mp (hP₁att _ hβatt)).2
  have hW₁range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G F₁ {z : V | z ∈ P} → α ≤ j ∧ j ≤ β := fun j hj hatt =>
    ⟨by by_contra hlt; exact hαmin j hj (by omega) hatt, hβmax j hj ⟨hj, hatt⟩⟩
  have hαβnoY : ∀ (j : ℕ) (hj : j < P.length), α < j → j < β →
      ¬ VertexComplete G (P[j]'hj) Y := fun j hj hαj hjβ => hP₁noY j hj (by omega) (by omega)
  have hβb : β ≤ b := by
    by_contra hlt
    exact hαβnoY b hblen (lt_of_le_of_lt hαa hab) (by omega) hbY
  exact ⟨{
    Q := Q, isPathList := hQl, three_le_length := hQlen3, isPathFrom := hQfrom
    mem_tail_iff := hQtailF, mem_F_iff := hFmem, vertexComplete_last := hfkX
    eq_last_of_vertexComplete := huniqueX, α := α, β := β, a₂ := a₂, b₂ := b₂
    α_lt_length := hαlt, β_lt_length := hβlt, a₂_lt_length := ha₂lt, b₂_lt_length := hb₂lt
    α_le_a := hαa, a_le_β := haβ, β_le_b := hβb
    getElem_α_mem_attachments := by simpa [F₁] using hαatt
    getElem_β_mem_attachments := by simpa [F₁] using hβatt
    α_le_and_le_β_of_mem_attachments := fun j hj hatt =>
      hW₁range j hj (by simpa [F₁] using hatt)
    not_vertexComplete_of_α_lt_of_lt_β := hαβnoY
    not_vertexComplete_of_a₂_lt_of_lt_b₂ := hP₂noY
    a₂_eq_zero_and_b₂_eq_zero_or_b₂_eq := hP₂ends
    a₂_le_and_le_b₂_of_mem_attachments := fun j hj hatt =>
      (hP₂range j hj).mp (hP₂att _ (by simpa [F₂] using hatt)) }⟩

/-- In the zero-exception case, `P.take (α + 1) ++ Q.tail` is a hole of length at least `6`,
containing `P[0]` and `Q.getLast` as its only `X`-complete vertices, with `Q[1]` adjacent to both
`P[α]` and `P[β]`. -/
private theorem zero_exception_hole {G : SimpleGraph V} (hBerge : IsBerge G)
    {X Y : Set V} {P Q : List V} {p₁ pₙ : V} {F : Set V} {α β : ℕ}
    (hP : IsPathList G P) (hPlen : 5 ≤ P.length) (hPXY : ∀ v ∈ P, v ∉ X ∧ v ∉ Y)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hXuniq : ∀ v ∈ P, VertexComplete G v X ↔ (v = p₁ ∨ v = pₙ))
    (hQl : IsPathList G Q) (hQlen3 : 3 ≤ Q.length)
    (htailF : ∀ z : V, z ∈ Q.tail ↔ z ∈ F)
    (hFmem : ∀ z : V, z ∈ F ↔ ∃ (m : ℕ) (hm : m < Q.length), 1 ≤ m ∧ Q[m]'hm = z)
    (hFP : ∀ z ∈ F, z ∉ P) (hFXY : ∀ z ∈ F, z ∉ X ∪ Y)
    (huniqueX : ∀ z ∈ F, VertexComplete G z X → z = Q[Q.length - 1]'(by omega))
    (hαlt : α < P.length) (hβlt : β < P.length) (hαtwo : 2 ≤ α) (hβlast : β < P.length - 1)
    (hstep : β = α + 1)
    (hW₁range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ interior Q} {z : V | z ∈ P} → α ≤ j ∧ j ≤ β)
    (hW₂range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} → j = 0)
    (hαf1 : G.Adj (P[α]'hαlt) (Q[1]'(by omega)))
    (hp0fk : G.Adj (P[0]'(by omega)) (Q[Q.length - 1]'(by omega))) :
    let C : List V := P.take (α + 1) ++ Q.tail
    IsHoleList G C ∧ 6 ≤ C.length ∧ (∀ z ∈ C, z ∉ X) ∧
      (∀ z ∈ C, VertexComplete G z X →
        z = P[0]'(by omega) ∨ z = Q[Q.length - 1]'(by omega)) := by
  have hPnd : P.Nodup := hP.nodup
  have hQnd : Q.Nodup := hQl.nodup
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have hF₂idx : ∀ (m : ℕ) (hm : m < Q.length), 2 ≤ m → Q[m]'hm ∈ Q.drop 2 := fun m hm hm2 => by
    have hi : m - 2 < (Q.drop 2).length := by rw [List.length_drop]; omega
    have he : (Q.drop 2)[m - 2]'hi = Q[m]'hm := by
      simp only [List.getElem_drop]; exact getElem_index_congr Q (by omega) (by omega) hm
    rw [← he]; exact List.getElem_mem hi
  have hf1Int : Q[1]'(by omega) ∈ interior Q :=
    getElem_mem_interior hQl (by omega) (by omega) (by omega)
  have hPrefix : IsPathFrom G (P.take (α + 1)) (P[0]'h0lt) (P[α]'hαlt) := by
    simpa using isPathFrom_slice hP (show 0 < α by omega) hαlt
  have hTail : IsPathFrom G Q.tail (Q[1]'(by omega)) (Q[Q.length - 1]'(by omega)) := by
    refine ⟨by simpa only [List.drop_one] using isPathList_drop hQl (show 1 < Q.length by omega),
      tail_head?_getElem (by omega), ?_⟩
    rw [List.getLast?_tail, ite_eq_right (by omega), List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (show Q.length - 1 < Q.length by omega)]
  have hmemPrefix : ∀ z : V, z ∈ P.take (α + 1) ↔
      ∃ (j : ℕ) (hj : j < P.length), j ≤ α ∧ P[j]'hj = z := fun z => by
    simpa using mem_slice_iff P (i := 0) (j := α) (Nat.zero_le α) hαlt (x := z)
  have hmemTail : ∀ z : V, z ∈ Q.tail ↔
      ∃ (m : ℕ) (hm : m < Q.length), 1 ≤ m ∧ Q[m]'hm = z := fun z => by rw [htailF, hFmem]
  set C : List V := P.take (α + 1) ++ Q.tail
  have hC : IsHoleList G C := by
    refine glue_hole hPrefix hTail ?_ ?_ (by rw [List.length_take, List.length_tail]; omega)
    · intro z hzP hzQ
      obtain ⟨j, hj, -, rfl⟩ := (hmemPrefix z).mp hzP
      exact hFP _ ((htailF _).mp hzQ) (List.getElem_mem hj)
    · intro z hzP w hzQ
      obtain ⟨j, hj, hjα, rfl⟩ := (hmemPrefix z).mp hzP
      obtain ⟨m, hm, hm1, rfl⟩ := (hmemTail w).mp hzQ
      constructor
      · intro hadj
        rcases eq_or_lt_of_le hm1 with rfl | hm2
        · have hjEq : j = α := by
            have := hW₁range j hj ⟨List.getElem_mem hj, Q[1]'hm, hf1Int, hadj⟩; omega
          exact Or.inl ⟨getElem_index_congr P hjEq hj hαlt, rfl⟩
        · have hjEq : j = 0 := hW₂range j hj ⟨List.getElem_mem hj, Q[m]'hm, hF₂idx m hm hm2, hadj⟩
          have hmEq : m = Q.length - 1 := by
            by_contra hne
            have := hW₁range j hj ⟨List.getElem_mem hj, Q[m]'hm,
              getElem_mem_interior hQl hm hm1 (by omega), hadj⟩
            omega
          exact Or.inr ⟨getElem_index_congr P hjEq hj h0lt,
            getElem_index_congr Q hmEq hm (by omega)⟩
      · rintro (⟨hjEq, hmEq⟩ | ⟨hjEq, hmEq⟩)
        · have hj' : j = α := hPnd.getElem_inj_iff.mp hjEq
          have hm' : m = 1 := hQnd.getElem_inj_iff.mp hmEq
          subst j; subst m; exact hαf1
        · have hj' : j = 0 := hPnd.getElem_inj_iff.mp hjEq
          have hm' : m = Q.length - 1 := hQnd.getElem_inj_iff.mp hmEq
          subst j; subst m; exact hp0fk
  have hClen : C.length = α + 1 + (Q.length - 1) := by
    rw [List.length_append, List.length_take, List.length_tail]; omega
  have hC6 : 6 ≤ C.length := by
    obtain ⟨r, hr⟩ := hBerge.even_of_isHoleList hC
    simp only [holeLength] at hr; omega
  have hCX : ∀ z ∈ C, z ∉ X := fun z hzC hzX => by
    rcases List.mem_append.mp hzC with hzP | hzQ
    · obtain ⟨j, hj, -, rfl⟩ := (hmemPrefix z).mp hzP
      exact (hPXY _ (List.getElem_mem hj)).1 hzX
    · exact hFXY z ((htailF z).mp hzQ) (Set.mem_union_left _ hzX)
  refine ⟨hC, hC6, hCX, fun z hzC hzX => ?_⟩
  rcases List.mem_append.mp hzC with hzP | hzQ
  · obtain ⟨j, hj, hjα, rfl⟩ := (hmemPrefix z).mp hzP
    rcases (hXuniq _ (List.getElem_mem hj)).mp hzX with he | he
    · exact Or.inl (hp0.symm ▸ he)
    · exfalso; rw [← hpn] at he; have := hPnd.getElem_inj_iff.mp he; omega
  · exact Or.inr (huniqueX z ((htailF z).mp hzQ) hzX)

/-- Rules out the hat branch of `false_of_zero_exception` by building a path from the hat vertex
through `P.drop β` to `P[β]` and applying `false_of_two_caps`. -/
private theorem zero_exception_hat_absurd {G : SimpleGraph V} (hG : InF7 G)
    {X Y : Set V} {P Q : List V} {F : Set V} {α β : ℕ}
    (hP : IsPathList G P) (hPXY : ∀ v ∈ P, v ∉ X ∧ v ∉ Y)
    (hQl : IsPathList G Q) (hQlen3 : 3 ≤ Q.length)
    (htailF : ∀ z : V, z ∈ Q.tail ↔ z ∈ F)
    (hFmem : ∀ z : V, z ∈ F ↔ ∃ (m : ℕ) (hm : m < Q.length), 1 ≤ m ∧ Q[m]'hm = z)
    (hFP : ∀ z ∈ F, z ∉ P)
    (hαlt : α < P.length) (hβlt : β < P.length) (hαtwo : 2 ≤ α) (hstep : β = α + 1)
    (hW₁range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ interior Q} {z : V | z ∈ P} → α ≤ j ∧ j ≤ β)
    (hW₂range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} → j = 0)
    (hpnX : VertexComplete G (P[P.length - 1]'(by omega)) X)
    (hαf1 : G.Adj (P[α]'hαlt) (Q[1]'(by omega)))
    (hβf1 : G.Adj (P[β]'hβlt) (Q[1]'(by omega)))
    (hp0fk : G.Adj (P[0]'(by omega)) (Q[Q.length - 1]'(by omega)))
    (hC : IsHoleList G (P.take (α + 1) ++ Q.tail)) (hC6 : 6 ≤ (P.take (α + 1) ++ Q.tail).length)
    (hCX : ∀ z ∈ P.take (α + 1) ++ Q.tail, z ∉ X)
    {hh : V} (hhX : hh ∈ X)
    (hhat : IsHatForHole G (P.take (α + 1) ++ Q.tail) (P[0]'(by omega))
      (Q[Q.length - 1]'(by omega)) hh) :
    False := by
  classical
  have hPnd : P.Nodup := hP.nodup
  have hQnd : Q.Nodup := hQl.nodup
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  set C : List V := P.take (α + 1) ++ Q.tail
  have hmemPrefix : ∀ z : V, z ∈ P.take (α + 1) ↔
      ∃ (j : ℕ) (hj : j < P.length), j ≤ α ∧ P[j]'hj = z := fun z => by
    simpa using mem_slice_iff P (i := 0) (j := α) (Nat.zero_le α) hαlt (x := z)
  have hmemTail : ∀ z : V, z ∈ Q.tail ↔
      ∃ (m : ℕ) (hm : m < Q.length), 1 ≤ m ∧ Q[m]'hm = z := fun z => by rw [htailF, hFmem]
  have hmemC : ∀ z : V, z ∈ C ↔
      ((∃ (j : ℕ) (hj : j < P.length), j ≤ α ∧ P[j]'hj = z) ∨ z ∈ Q.tail) := fun z => by
    simp only [C, List.mem_append, hmemPrefix]
  have hF₂idx : ∀ (m : ℕ) (hm : m < Q.length), 2 ≤ m → Q[m]'hm ∈ Q.drop 2 := fun m hm hm2 =>
    (mem_drop_iff_getElem Q 2 _).mpr ⟨m, hm, hm2, rfl⟩
  have hmemDrop : ∀ z : V, z ∈ P.drop β ↔
      ∃ (j : ℕ) (hj : j < P.length), β ≤ j ∧ P[j]'hj = z := mem_drop_iff_getElem P β
  have hUconn : ConnectedSet G ({z : V | z ∈ P.drop β} ∪ {hh}) :=
    connectedSet_union_singleton (connectedSet_setOf_mem_of_isPathList (isPathList_drop hP hβlt))
      ⟨P[P.length - 1]'hnlt, (hmemDrop _).mpr ⟨P.length - 1, hnlt, by omega, rfl⟩,
        (hpnX hh hhX).symm⟩
  obtain ⟨S, hS, hSin⟩ := exists_isPathFrom_of_connected hUconn
    (show hh ∈ {z : V | z ∈ P.drop β} ∪ {hh} from Or.inr rfl)
    (show P[β]'hβlt ∈ {z : V | z ∈ P.drop β} ∪ {hh} from
      Or.inl ((hmemDrop _).mpr ⟨β, hβlt, le_rfl, rfl⟩))
  have hhpβ : hh ≠ P[β]'hβlt := fun he => (hPXY _ (List.getElem_mem hβlt)).1 (he ▸ hhX)
  have hSC : ∀ z ∈ S, z ∉ C := fun z hzS hzC => by
    rcases hSin z hzS with hzDrop | hzH
    · obtain ⟨j, hj, hβj, rfl⟩ := (hmemDrop z).mp hzDrop
      rcases (hmemC _).mp hzC with ⟨i, hi, hiα, he⟩ | hzQ
      · have hij : i = j := hPnd.getElem_inj_iff.mp he; omega
      · exact hFP _ ((htailF _).mp hzQ) (List.getElem_mem hj)
    · have hzEq : z = hh := by simpa using hzH
      subst z; exact hCX hh hzC hhX
  obtain ⟨-, -, -, -, hhat0, hhatfk, hhatOnly⟩ := hhat
  have hcross : ∀ z ∈ S, ∀ w ∈ C, G.Adj z w ↔
      ((z = hh ∧ (w = P[0]'h0lt ∨ w = Q[Q.length - 1]'(by omega))) ∨
        (z = P[β]'hβlt ∧ (w = P[α]'hαlt ∨ w = Q[1]'(by omega)))) := by
    intro z hzS w hwC
    rcases hSin z hzS with hzDrop | hzH
    · obtain ⟨j, hj, hβj, rfl⟩ := (hmemDrop z).mp hzDrop
      have hjNotH : P[j]'hj ≠ hh := fun he => (hPXY _ (List.getElem_mem hj)).1 (he ▸ hhX)
      constructor
      · intro hadj; right
        rcases (hmemC w).mp hwC with ⟨i, hi, hiα, rfl⟩ | hwQ
        · have hidx := (hP.adj_iff hj hi).mp hadj
          exact ⟨getElem_index_congr P (by omega) hj hβlt,
            Or.inl (getElem_index_congr P (by omega) hi hαlt)⟩
        · obtain ⟨m, hm, hm1, he⟩ := (hmemTail w).mp hwQ
          have hmEq : m = 1 := by
            by_contra hmne
            have := hW₂range j hj ⟨List.getElem_mem hj, Q[m]'hm, hF₂idx m hm (by omega),
              he ▸ hadj⟩
            omega
          have hjEq : j = β := by
            have := hW₁range j hj ⟨List.getElem_mem hj, Q[m]'hm,
              getElem_mem_interior hQl hm (by omega) (by omega), he ▸ hadj⟩
            omega
          exact ⟨getElem_index_congr P hjEq hj hβlt,
            Or.inr (he.symm.trans (getElem_index_congr Q hmEq hm (by omega)))⟩
      · rintro (⟨hzH, -⟩ | ⟨hzβ, hw⟩)
        · exact absurd hzH hjNotH
        · have hjEq : j = β := hPnd.getElem_inj_iff.mp hzβ; subst j
          rcases hw with rfl | rfl
          · exact (hP.adj_iff hβlt hαlt).mpr (Or.inr (by omega))
          · exact hβf1
    · have hzEq : z = hh := by simpa using hzH
      subst z
      constructor
      · intro hhw; left; refine ⟨rfl, ?_⟩
        by_cases hw0 : w = P[0]'h0lt
        · exact Or.inl hw0
        by_cases hwfk : w = Q[Q.length - 1]'(by omega)
        · exact Or.inr hwfk
        exact (hhatOnly w hwC hw0 hwfk hhw).elim
      · rintro (⟨-, hw⟩ | ⟨hhEq, -⟩)
        · rcases hw with rfl | rfl; exacts [hhat0, hhatfk]
        · exact absurd hhEq hhpβ
  have hp0C : P[0]'h0lt ∈ C := (hmemC _).mpr (Or.inl ⟨0, h0lt, by omega, rfl⟩)
  have hfkC : Q[Q.length - 1]'(by omega) ∈ C :=
    (hmemC _).mpr (Or.inr ((hmemTail _).mpr ⟨Q.length - 1, by omega, by omega, rfl⟩))
  have hαC : P[α]'hαlt ∈ C := (hmemC _).mpr (Or.inl ⟨α, hαlt, le_rfl, rfl⟩)
  have hf1C : Q[1]'(by omega) ∈ C :=
    (hmemC _).mpr (Or.inr ((hmemTail _).mpr ⟨1, by omega, by omega, rfl⟩))
  have hp0neα : P[0]'h0lt ≠ P[α]'hαlt := fun he => by
    have := hPnd.getElem_inj_iff.mp he; omega
  have hp0nef1 : P[0]'h0lt ≠ Q[1]'(by omega) := fun he =>
    hFP _ ((htailF _).mp ((hmemTail _).mpr ⟨1, by omega, by omega, rfl⟩))
      (he ▸ List.getElem_mem h0lt)
  have hfkneα : Q[Q.length - 1]'(by omega) ≠ P[α]'hαlt := fun he =>
    hFP _ ((htailF _).mp ((hmemTail _).mpr ⟨Q.length - 1, by omega, by omega, rfl⟩))
      (he ▸ List.getElem_mem hαlt)
  have hfknef1 : Q[Q.length - 1]'(by omega) ≠ Q[1]'(by omega) := fun he => by
    have := hQnd.getElem_inj_iff.mp he; omega
  exact false_of_two_caps hG hC hC6 hp0C hfkC hp0fk hαC hf1C hαf1
    hp0neα hp0nef1 hfkneα hfknef1 hS hhpβ hSC hcross

/-- Rules out the leap branch of `false_of_zero_exception` using `P[P.length - 1]` as a common
neighbour of the leap vertices that is anticomplete to the hole `P.take (α + 1) ++ Q.tail`. -/
private theorem zero_exception_leap_absurd {G : SimpleGraph V} (hBerge : IsBerge G)
    {X : Set V} {P Q : List V} {F : Set V} {α β : ℕ}
    (hP : IsPathList G P) (hQl : IsPathList G Q) (hQlen3 : 3 ≤ Q.length)
    (htailF : ∀ z : V, z ∈ Q.tail ↔ z ∈ F)
    (hFmem : ∀ z : V, z ∈ F ↔ ∃ (m : ℕ) (hm : m < Q.length), 1 ≤ m ∧ Q[m]'hm = z)
    (hFP : ∀ z ∈ F, z ∉ P)
    (hαlt : α < P.length) (hβlast : β < P.length - 1) (hstep : β = α + 1)
    (hW₁range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ interior Q} {z : V | z ∈ P} → α ≤ j ∧ j ≤ β)
    (hW₂range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} → j = 0)
    (hpnX : VertexComplete G (P[P.length - 1]'(by omega)) X)
    (hC : IsHoleList G (P.take (α + 1) ++ Q.tail))
    {aa bb : V} (haaX : aa ∈ X) (hbbX : bb ∈ X)
    (hleap : IsLeapForHole G (P.take (α + 1) ++ Q.tail) (P[0]'(by omega))
        (Q[Q.length - 1]'(by omega)) aa bb ∨
      IsLeapForHole G (P.take (α + 1) ++ Q.tail) (Q[Q.length - 1]'(by omega))
        (P[0]'(by omega)) aa bb) :
    False := by
  have hPnd : P.Nodup := hP.nodup
  have hnlt : P.length - 1 < P.length := by omega
  have hmemPrefix : ∀ z : V, z ∈ P.take (α + 1) ↔
      ∃ (j : ℕ) (hj : j < P.length), j ≤ α ∧ P[j]'hj = z := fun z => by
    simpa using mem_slice_iff P (i := 0) (j := α) (Nat.zero_le α) hαlt (x := z)
  have hF₂idx : ∀ (m : ℕ) (hm : m < Q.length), 2 ≤ m → Q[m]'hm ∈ Q.drop 2 := fun m hm hm2 =>
    (mem_drop_iff_getElem Q 2 _).mpr ⟨m, hm, hm2, rfl⟩
  have hpnC : P[P.length - 1]'hnlt ∉ P.take (α + 1) ++ Q.tail := fun hzC => by
    rcases List.mem_append.mp hzC with hzP | hzQ
    · obtain ⟨j, hj, hjα, he⟩ := (hmemPrefix _).mp hzP
      have := hPnd.getElem_inj_iff.mp he; omega
    · exact hFP _ ((htailF _).mp hzQ) (List.getElem_mem hnlt)
  have hpnAnti : ∀ z ∈ P.take (α + 1) ++ Q.tail, ¬ G.Adj (P[P.length - 1]'hnlt) z := by
    intro z hzC hadj
    rcases List.mem_append.mp hzC with hzP | hzQ
    · obtain ⟨j, hj, hjα, rfl⟩ := (hmemPrefix z).mp hzP
      have hidx := (hP.adj_iff hnlt hj).mp hadj; omega
    · obtain ⟨m, hm, hm1, he⟩ := (hFmem z).mp ((htailF z).mp hzQ)
      by_cases hmOne : m = 1
      · have hr := hW₁range (P.length - 1) hnlt ⟨List.getElem_mem hnlt, Q[m]'hm,
          getElem_mem_interior hQl hm (by omega) (by omega), he ▸ hadj⟩
        omega
      · have := hW₂range (P.length - 1) hnlt
          ⟨List.getElem_mem hnlt, Q[m]'hm, hF₂idx m hm (by omega), he ▸ hadj⟩
        omega
  rcases hleap with hleap | hleap
  · exact false_of_leap_common_neighbour hBerge hC hleap hpnC (hpnX aa haaX) (hpnX bb hbbX) hpnAnti
  · exact false_of_leap_common_neighbour hBerge hC hleap hpnC (hpnX aa haaX) (hpnX bb hbbX) hpnAnti

/-- In the zero-exception case, `Q[1]` sees both `P[α]` and `P[β]`, and `P[0]` sees the last vertex
of `Q`. -/
private theorem zero_exception_key_edges {G : SimpleGraph V} {P Q : List V} {α β : ℕ}
    (hQl : IsPathList G Q) (hQlen3 : 3 ≤ Q.length)
    (hαlt : α < P.length) (hβlt : β < P.length) (hαtwo : 2 ≤ α) (hstep : β = α + 1)
    (hαatt : P[α]'hαlt ∈ attachments G {z : V | z ∈ interior Q} {z : V | z ∈ P})
    (hβatt : P[β]'hβlt ∈ attachments G {z : V | z ∈ interior Q} {z : V | z ∈ P})
    (hW₁range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ interior Q} {z : V | z ∈ P} → α ≤ j ∧ j ≤ β)
    (hW₂range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} → j = 0)
    (hW₂ex : ∃ j, ∃ hj : j < P.length,
      P[j]'hj ∈ attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P}) :
    G.Adj (P[α]'hαlt) (Q[1]'(by omega)) ∧ G.Adj (P[β]'hβlt) (Q[1]'(by omega)) ∧
      G.Adj (P[0]'(by omega)) (Q[Q.length - 1]'(by omega)) := by
  have h0lt : 0 < P.length := by omega
  have hF₂idx : ∀ (m : ℕ) (hm : m < Q.length), 2 ≤ m → Q[m]'hm ∈ Q.drop 2 := fun m hm hm2 =>
    (mem_drop_iff_getElem Q 2 _).mpr ⟨m, hm, hm2, rfl⟩
  have hAttF1 : ∀ (j : ℕ) (hj : j < P.length), 0 < j →
      P[j]'hj ∈ attachments G {z : V | z ∈ interior Q} {z : V | z ∈ P} →
      G.Adj (P[j]'hj) (Q[1]'(by omega)) := by
    intro j hj hj0 ⟨_, z, hz, hjz⟩
    obtain ⟨m, hm, hm1, -, he⟩ := exists_getElem_of_mem_interior hQl hz
    have hmEq : m = 1 := by
      by_contra hne
      have := hW₂range j hj ⟨List.getElem_mem hj, Q[m]'hm, hF₂idx m hm (by omega), he ▸ hjz⟩
      omega
    exact ((getElem_index_congr Q hmEq.symm (by omega) hm).trans he) ▸ hjz
  refine ⟨hAttF1 α hαlt (by omega) hαatt, hAttF1 β hβlt (by omega) hβatt, ?_⟩
  obtain ⟨j, hj, hatt⟩ := hW₂ex
  have hj0 : j = 0 := hW₂range j hj hatt
  obtain ⟨-, z, hz, hjz⟩ := hatt
  obtain ⟨m, hm, hm2, hzEq⟩ := (mem_drop_iff_getElem Q 2 _).mp hz
  have hmLast : m = Q.length - 1 := by
    by_contra hne
    have := hW₁range j hj ⟨List.getElem_mem hj, Q[m]'hm,
      getElem_mem_interior hQl hm (by omega) (by omega), hzEq ▸ hjz⟩
    omega
  rw [← getElem_index_congr P hj0 hj h0lt,
    (getElem_index_congr Q hmLast.symm (by omega) hm).trans hzEq]
  exact hjz

/-- Let `G` be in `F₇`, and let `(X, Y, P)` be an optimal pseudowheel, where `P` runs from `p₁` to
`pₙ`. Let `F` be a smallest connected set off `X ∪ Y` and `P`, with no `Y`-complete vertex, that has
no covering subpath. Given an attachment frame whose second subpath is the single position `0`,
whose first subpath is the edge between two `Y`-complete vertices, and where part of `Q` has an
attachment, we get a contradiction. The parity result for holes gives a cap, which makes a long
prism, or a leap, which gives an odd hole. -/
theorem false_of_zero_exception [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (F : Set V) (hmin : IsMinimalUncoveredSet G X Y P p₁ pₙ F)
    (a b : ℕ) (halen : a < P.length) (hblen : b < P.length)
    (hbY : VertexComplete G (P[b]'hblen) Y)
    (fr : AttachmentFrame G X Y P F a b halen)
    (hzero : fr.a₂ = 0 ∧ fr.b₂ = 0)
    (hW₂ex : ∃ j, ∃ hj : j < P.length,
      P[j]'hj ∈ attachments G {z : V | z ∈ fr.Q.drop 2} {z : V | z ∈ P})
    (hαY : VertexComplete G (P[fr.α]'fr.α_lt_length) Y)
    (hβY : VertexComplete G (P[fr.β]'fr.β_lt_length) Y)
    (hstep : fr.β = fr.α + 1) : False := by
  classical
  let Q : List V := fr.Q
  let α : ℕ := fr.α
  let β : ℕ := fr.β
  have hQl : IsPathList G Q := fr.isPathList
  have hQlen3 : 3 ≤ Q.length := fr.three_le_length
  have hαlt : α < P.length := fr.α_lt_length
  have hβlt : β < P.length := fr.β_lt_length
  have hβb : β ≤ b := fr.β_le_b
  have hstep' : β = α + 1 := by simpa [α, β] using hstep
  have hαY' : VertexComplete G (P[α]'hαlt) Y := by simpa [α] using hαY
  have hβY' : VertexComplete G (P[β]'hβlt) Y := by simpa [β] using hβY
  have hW₁range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ interior Q} {z : V | z ∈ P} → α ≤ j ∧ j ≤ β := by
    simpa [Q, α, β] using fr.α_le_and_le_β_of_mem_attachments
  have hW₂range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} → j = 0 := fun j hj hatt => by
    have hr := fr.a₂_le_and_le_b₂_of_mem_attachments j hj (by simpa [Q] using hatt); omega
  have htailF : ∀ z : V, z ∈ Q.tail ↔ z ∈ F := by simpa [Q] using fr.mem_tail_iff
  have hFmem : ∀ z : V, z ∈ F ↔ ∃ (m : ℕ) (hm : m < Q.length), 1 ≤ m ∧ Q[m]'hm = z := by
    simpa [Q] using fr.mem_F_iff
  obtain ⟨⟨-, -, -, hXanti, -, -⟩, q₁, q₂, qₙ,
    ⟨hPfrom, hq₂h, hPXY, hPlen⟩, hXuniq0, -, -, hq₂Y, hqₙY⟩ := hopt.1
  have hP : IsPathList G P := hPfrom.1
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have h0lt : 0 < P.length := by omega
  have h1lt : 1 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have hp1 : P[1]'h1lt = q₂ := second_eq_of_tail_head? h1lt hq₂h
  have hq₁ : q₁ = p₁ := Option.some_injective _ (hPfrom.2.1.symm.trans hhead)
  have hqₙ : qₙ = pₙ := Option.some_injective _ (hPfrom.2.2.symm.trans hlast)
  have hp0X : VertexComplete G (P[0]'h0lt) X := by
    rw [hp0, ← hq₁]; exact (hXuniq0 q₁ (mem_of_head?_eq_some hPfrom.2.1)).mpr (Or.inl rfl)
  have hpnX : VertexComplete G (P[P.length - 1]'hnlt) X := by
    rw [hpn, ← hqₙ]; exact (hXuniq0 qₙ (mem_of_getLast?_eq_some hPfrom.2.2)).mpr (Or.inr rfl)
  have hXuniq : ∀ v ∈ P, VertexComplete G v X ↔ (v = p₁ ∨ v = pₙ) := fun v hv => by
    rw [← hq₁, ← hqₙ]; exact hXuniq0 v hv
  have ⟨⟨hFout, _, _⟩, _, _⟩ := hmin
  have hFP : ∀ z ∈ F, z ∉ P := fun z hz => (hFout z hz).2
  have hFXY : ∀ z ∈ F, z ∉ X ∪ Y := fun z hz => (hFout z hz).1
  have hαtwo : 2 ≤ α := by
    have hα0 : α ≠ 0 := fun he =>
      hq₂Y (hp1 ▸ (getElem_index_congr P (by omega : β = 1) hβlt h1lt ▸ hβY'))
    have hα1 : α ≠ 1 := fun he => hq₂Y (hp1 ▸ (getElem_index_congr P he hαlt h1lt ▸ hαY'))
    omega
  have hblast : b < P.length - 1 := by
    by_contra hb
    exact (hqₙ ▸ hqₙY)
      (hpn ▸ (getElem_index_congr P (by omega : b = P.length - 1) hblen hnlt ▸ hbY))
  obtain ⟨hαf1, hβf1, hp0fk⟩ := zero_exception_key_edges hQl hQlen3 hαlt hβlt hαtwo hstep'
    (by simpa [Q, α] using fr.getElem_α_mem_attachments)
    (by simpa [Q, β] using fr.getElem_β_mem_attachments) hW₁range hW₂range hW₂ex
  obtain ⟨hC, hC6, hCX, hOnlyX⟩ := zero_exception_hole hBerge hP hPlen hPXY hhead hlast hXuniq
    hQl hQlen3 htailF hFmem hFP hFXY (by simpa [Q] using fr.eq_last_of_vertexComplete) hαlt hβlt
    hαtwo (by omega)
    hstep' hW₁range hW₂range hαf1 hp0fk
  have hp0C : P[0]'h0lt ∈ P.take (α + 1) ++ Q.tail := List.mem_append_left _ (by
    have h := (mem_slice_iff P (i := 0) (j := α) (Nat.zero_le α) hαlt (x := P[0]'h0lt)).mpr
      ⟨0, h0lt, le_rfl, Nat.zero_le α, rfl⟩
    simpa using h)
  have hfkC : Q[Q.length - 1]'(by omega) ∈ P.take (α + 1) ++ Q.tail :=
    List.mem_append_right _ ((htailF _).mpr ((hFmem _).mpr ⟨Q.length - 1, by omega, by omega, rfl⟩))
  rcases hat_or_leap_of_complete_edge G hBerge X hXanti _ hC hCX
      (by simp only [holeLength]; omega) (P[0]'h0lt) (Q[Q.length - 1]'(by omega))
      hp0C hfkC hp0fk hp0X (by simpa [Q] using fr.vertexComplete_last) hOnlyX with
      ⟨hh, hhX, hhat⟩ | ⟨aa, haaX, bb, hbbX, hleap⟩
  · exact zero_exception_hat_absurd hG hP hPXY hQl hQlen3 htailF hFmem hFP hαlt hβlt hαtwo hstep'
      hW₁range hW₂range hpnX hαf1 hβf1 hp0fk hC hC6 hCX hhX hhat
  · exact zero_exception_leap_absurd hBerge hP hQl hQlen3 htailF hFmem hFP hαlt (by omega) hstep'
      hW₁range hW₂range hpnX hC haaX hbbX hleap

end PaperLib.PerfectGraph
end
