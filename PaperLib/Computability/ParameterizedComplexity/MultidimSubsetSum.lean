module

public import Mathlib.Logic.Embedding.Basic
public import PaperLib.Computability.Complexity.Clique
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import PaperLib.Computability.ParameterizedComplexity.WHierarchy

import Mathlib.Data.Finset.Card
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Multidimensional Subset Sum and W[1]-Hardness of Relaxed Subset Sum

Textbook definitions and parameterized hardness of Multidimensional Subset Sum (`MSS`) and
Multidimensional Relaxed Subset Sum (`MRSS`) under standard Lean axioms, proving Ganian, Klute, and
Ordyniak's (2020) theorem that `MRSS` parameterized by `dim + budget` is `W[1]`-hard even when all
input integers are encoded in unary, via a polynomial-time FPT reduction from `cliqueLanguage`.

## Main definitions

* `PaperLib.Computability.MSSInstance`, `PaperLib.Computability.encUnaryMSS`,
  `PaperLib.Computability.encMSS`, `PaperLib.Computability.MSS`.
* `PaperLib.Computability.MRSSInstance`, `PaperLib.Computability.encUnaryMRSS`,
  `PaperLib.Computability.encMRSS`, `PaperLib.Computability.MRSS`.
* `PaperLib.Computability.cliqueToMRSS`: polynomial-time FPT reduction from `cliqueLanguage` to
  unary `MRSS`.

## Main results

* `PaperLib.Computability.cliqueToMRSS_mem_iff`: exact correctness of `cliqueToMRSS`.
* `PaperLib.Computability.computableInPolyTime_cliqueToMRSS`: `cliqueToMRSS` runs in polynomial
  time into `encUnaryMRSS`.
* `PaperLib.Computability.fptReducible_clique_unaryMRSS`,
  `PaperLib.Computability.unaryMRSS_wHard`, `PaperLib.Computability.mrss_wHard`: `W[1]`-hardness
  of `MRSS` under unary and binary integer encodings (assuming `W[1]`-hardness of `cliqueLanguage`).

## References

* R. Ganian, F. Klute, and S. Ordyniak, *On structural parameterizations of the bounded-degree
  vertex deletion problem*, Algorithmica 83 (2021), no. 1, 297–336,
  doi:10.1007/s00453-020-00758-8.
* M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk, and
  S. Saurabh, *Parameterized Algorithms*, Springer, 2015, Chapter 13,
  doi:10.1007/978-3-319-21275-3.
-/

public section

namespace PaperLib.Computability

open _root_.Computability

/-! ### 1. Problem instances, encodings, and languages -/

/-- Binary embedding of natural numbers via `encodeBinaryNat`. -/
@[expose] def encNatMSS : ℕ ↪ List Bool := ⟨encodeBinaryNat, encodeBinaryNat_injective⟩
/-- Named abbreviation for lists of unary-encoded nonnegative integers (`ℕ^k` vectors in unary). -/
abbrev encUnaryVec : List ℕ ↪ List Bool := encList encUnary
/-- Binary embedding of vectors in `ℕ^k` via `encodeBinaryNatList`. -/
@[expose] def encBinaryVec : List ℕ ↪ List Bool :=
  ⟨encodeBinaryNatList, encodeBinaryNatList_injective⟩
/-- Named abbreviation for lists of unary-encoded vectors. -/
abbrev encUnaryVecList : List (List ℕ) ↪ List Bool := encList encUnaryVec
/-- Named abbreviation for lists of binary-encoded vectors. -/
abbrev encBinaryVecList : List (List ℕ) ↪ List Bool := encList encBinaryVec

/-- An instance `(dim, vectors, target)` of **Multidimensional Subset Sum** (`MSS`). -/
@[ext] structure MSSInstance where
  /-- Dimension `k` of each input vector and the target vector. -/
  dim : ℕ
  /-- Finite collection `S = {s_1, …, s_n}` of vectors in `ℕ^k`. -/
  vectors : List (List ℕ)
  /-- Target vector `t ∈ ℕ^k`. -/
  target : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Unary encoding of `MSSInstance`. -/
def encUnaryMSS : MSSInstance ↪ List Bool where
  toFun I := encPair encUnary (encPair encUnaryVecList encUnaryVec) (I.dim, I.vectors, I.target)
  inj' a b h := by
    have hp := (encPair encUnary (encPair encUnaryVecList encUnaryVec)).injective h
    cases a; cases b; simp_all

/-- Binary encoding of `MSSInstance`. -/
def encMSS : MSSInstance ↪ List Bool where
  toFun I := encPair encNatMSS (encPair encBinaryVecList encBinaryVec) (I.dim, I.vectors, I.target)
  inj' a b h := by
    have hp := (encPair encNatMSS (encPair encBinaryVecList encBinaryVec)).injective h
    cases a; cases b; simp_all

/-- **Multidimensional Subset Sum** (`MSS`): well-formed duplicate-free vector sets `S ⊆ ℕ^k` and
target `t ∈ ℕ^k` admitting a subset `S' ⊆ S` with coordinatewise sum equal to `t`. -/
def MSS : Set MSSInstance :=
  { I | I.vectors.Nodup ∧ I.target.length = I.dim ∧ (∀ s ∈ I.vectors, s.length = I.dim) ∧
      ∃ S' : Finset (List ℕ), (∀ s ∈ S', s ∈ I.vectors) ∧
        ∀ j < I.dim, ∑ s ∈ S', s.getD j 0 = I.target.getD j 0 }

/-- Logical characterization of membership in `MSS`. -/
theorem mem_mss_iff {I : MSSInstance} :
    I ∈ MSS ↔ I.vectors.Nodup ∧ I.target.length = I.dim ∧ (∀ s ∈ I.vectors, s.length = I.dim) ∧
      ∃ S' : Finset (List ℕ), (∀ s ∈ S', s ∈ I.vectors) ∧
        ∀ j < I.dim, ∑ s ∈ S', s.getD j 0 = I.target.getD j 0 := Iff.rfl

/-- An instance `(dim, budget, vectors, target)` of **Multidimensional Relaxed Subset Sum**. -/
@[ext] structure MRSSInstance where
  /-- Dimension `k` of each vector and the target. -/
  dim : ℕ
  /-- Maximum cardinality `k'` of the chosen subset `S' ⊆ S`. -/
  budget : ℕ
  /-- Finite set `S = {s_1, …, s_n}` of vectors in `ℕ^k`. -/
  vectors : List (List ℕ)
  /-- Target vector `t ∈ ℕ^k`. -/
  target : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Unary encoding of `MRSSInstance`. -/
@[expose] def encUnaryMRSS : MRSSInstance ↪ List Bool where
  toFun I := encPair encUnary (encPair encUnary (encPair encUnaryVecList encUnaryVec))
    (I.dim, I.budget, I.vectors, I.target)
  inj' a b h := by
    have hp := (encPair encUnary
      (encPair encUnary (encPair encUnaryVecList encUnaryVec))).injective h
    cases a; cases b; simp_all

/-- Binary encoding of `MRSSInstance`. -/
@[expose] def encMRSS : MRSSInstance ↪ List Bool where
  toFun I := encPair encNatMSS (encPair encNatMSS (encPair encBinaryVecList encBinaryVec))
    (I.dim, I.budget, I.vectors, I.target)
  inj' a b h := by
    have hp := (encPair encNatMSS
      (encPair encNatMSS (encPair encBinaryVecList encBinaryVec))).injective h
    cases a; cases b; simp_all

/-- Combined parameter `k + k'` (`dim + budget`) of an `MRSSInstance`. -/
@[expose] def MRSSInstance.param (I : MRSSInstance) : ℕ := I.dim + I.budget

/-- **Multidimensional Relaxed Subset Sum** (`MRSS`): well-formed duplicate-free vector sets
`S ⊆ ℕ^k`, target `t ∈ ℕ^k`, and budget `k'` admitting a subset `S' ⊆ S` with `|S'| ≤ k'` and
coordinatewise sum `∑ s ∈ S', s(j) ≥ t(j)` for all `j < k`. -/
def MRSS : Set MRSSInstance :=
  { I | I.vectors.Nodup ∧ I.target.length = I.dim ∧ (∀ s ∈ I.vectors, s.length = I.dim) ∧
      ∃ S' : Finset (List ℕ), (∀ s ∈ S', s ∈ I.vectors) ∧ S'.card ≤ I.budget ∧
        ∀ j < I.dim, I.target.getD j 0 ≤ ∑ s ∈ S', s.getD j 0 }

/-- Logical characterization of membership in `MRSS`. -/
theorem mem_mrss_iff {I : MRSSInstance} :
    I ∈ MRSS ↔ I.vectors.Nodup ∧ I.target.length = I.dim ∧ (∀ s ∈ I.vectors, s.length = I.dim) ∧
      ∃ S' : Finset (List ℕ), (∀ s ∈ S', s ∈ I.vectors) ∧ S'.card ≤ I.budget ∧
        ∀ j < I.dim, I.target.getD j 0 ≤ ∑ s ∈ S', s.getD j 0 := Iff.rfl

/-- Canonical yes-instance of `MRSS` (`dim = 1`, `budget = 1`, `S = {[1]}`, `t = [1]`). -/
def mrssYesInstance : MRSSInstance := ⟨1, 1, [[1]], [1]⟩
/-- Canonical no-instance of `MRSS` (`dim = 1`, `budget = 1`, `S = {[1]}`, `t = [2]`). -/
def mrssNoInstance : MRSSInstance := ⟨1, 1, [[1]], [2]⟩

/-- `mrssYesInstance` is in `MRSS`. -/
theorem mrssYesInstance_mem : mrssYesInstance ∈ MRSS := by
  refine ⟨by decide, rfl, by decide, {[1]}, by simp [mrssYesInstance], by decide, fun j hj ↦ ?_⟩
  obtain rfl : j = 0 := by dsimp [mrssYesInstance] at hj; omega
  simp [mrssYesInstance]

/-- `mrssNoInstance` is not in `MRSS`. -/
theorem mrssNoInstance_not_mem : mrssNoInstance ∉ MRSS := by
  rintro ⟨_, _, _, S', hsub, _, hsum⟩
  have hle : ∑ s ∈ S', s.getD 0 0 ≤ ∑ s ∈ ({[1]} : Finset (List ℕ)), s.getD 0 0 :=
    Finset.sum_le_sum_of_subset fun s hs ↦ by simpa [mrssNoInstance] using hsub s hs
  have h0 := hsum 0 (by decide); simp [mrssNoInstance] at hle h0; omega

/-! ### 2. Polynomial-time FPT reduction from `cliqueLanguage` to unary `MRSS` -/

private def pairList (m : ℕ) (p : ℕ → ℕ → Bool) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun i ↦ ((List.range m).filter (p i)).map fun j ↦ (i, j)
private def upperPairs (m : ℕ) : List (ℕ × ℕ) := pairList m fun i j ↦ decide (i < j)
private def neqPairs (m : ℕ) : List (ℕ × ℕ) := pairList m fun i j ↦ decide (i ≠ j)

private lemma mem_pairList {m : ℕ} {p : ℕ → ℕ → Bool} {x : ℕ × ℕ} :
    x ∈ pairList m p ↔ x.fst < m ∧ x.snd < m ∧ p x.fst x.snd = true := by
  rcases x with ⟨i, j⟩
  simp only [pairList, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Prod.mk.injEq]
  exact ⟨fun ⟨_, hi, _, ⟨hj, hp⟩, rfl, rfl⟩ ↦ ⟨hi, hj, hp⟩,
    fun ⟨hi, hj, hp⟩ ↦ ⟨i, hi, j, ⟨hj, hp⟩, rfl, rfl⟩⟩

private lemma mem_upperPairs {m : ℕ} {p : ℕ × ℕ} :
    p ∈ upperPairs m ↔ p.fst < m ∧ p.snd < m ∧ p.fst < p.snd := by
  simp [upperPairs, mem_pairList]

private lemma mem_neqPairs {m : ℕ} {p : ℕ × ℕ} :
    p ∈ neqPairs m ↔ p.fst < m ∧ p.snd < m ∧ p.fst ≠ p.snd := by
  simp [neqPairs, mem_pairList]

private lemma nodup_pairList (m : ℕ) (p : ℕ → ℕ → Bool) : (pairList m p).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ ↦ (List.nodup_range.filter _).map fun _ _ h ↦
    (Prod.mk.inj h).2, List.nodup_range.imp fun {i₁ i₂} hne ↦
      List.disjoint_left.mpr fun x h1 h2 ↦ ?_⟩
  simp only [List.mem_map, List.mem_filter, List.mem_range] at h1 h2
  obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2; exact hne (Prod.mk.inj heq).1.symm

private lemma nodup_upperPairs (m : ℕ) : (upperPairs m).Nodup := nodup_pairList m _

private lemma length_pairList_le (m : ℕ) (p : ℕ → ℕ → Bool) : (pairList m p).length ≤ m * m := by
  unfold pairList; rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ m fun x hx ↦ ?_).trans (by simp)
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp)

private lemma length_upperPairs_le (m : ℕ) : (upperPairs m).length ≤ m * m :=
  length_pairList_le m _

private lemma length_neqPairs_le (m : ℕ) : (neqPairs m).length ≤ m * m :=
  length_pairList_le m _

private def vertexVec (m n i u : ℕ) : List ℕ :=
  ((List.range m).map fun i' ↦ if i' == i then 1 else 0) ++ ((upperPairs m).map fun _ ↦ 0) ++
  ((neqPairs m).map fun p ↦ if p.fst == i then u + 1 else 0) ++
  ((neqPairs m).map fun p ↦ if p.fst == i then n - u else 0)

private def edgeVec (m n i j u v : ℕ) : List ℕ :=
  ((List.range m).map fun _ ↦ 0) ++
  ((upperPairs m).map fun p ↦ if p.fst == i && p.snd == j then 1 else 0) ++
  ((neqPairs m).map fun p ↦
    if p.fst == i && p.snd == j then n - u else if p.fst == j && p.snd == i then n - v else 0) ++
  ((neqPairs m).map fun p ↦
    if p.fst == i && p.snd == j then u + 1 else if p.fst == j && p.snd == i then v + 1 else 0)

private def cliqueTarget (m n : ℕ) : List ℕ :=
  ((List.range m).map fun _ ↦ 1) ++ ((upperPairs m).map fun _ ↦ 1) ++
  ((neqPairs m).map fun _ ↦ n + 1) ++ ((neqPairs m).map fun _ ↦ n + 1)

private def mrssDim (m : ℕ) : ℕ :=
  m + (upperPairs m).length + (neqPairs m).length + (neqPairs m).length

private def mrssBudget (m : ℕ) : ℕ := m + (upperPairs m).length

private lemma length_vertexVec (m n i u : ℕ) : (vertexVec m n i u).length = mrssDim m := by
  simp [vertexVec, mrssDim, Nat.add_assoc]
private lemma length_edgeVec (m n i j u v : ℕ) : (edgeVec m n i j u v).length = mrssDim m := by
  simp [edgeVec, mrssDim, Nat.add_assoc]
private lemma length_cliqueTarget (m n : ℕ) : (cliqueTarget m n).length = mrssDim m := by
  simp [cliqueTarget, mrssDim, Nat.add_assoc]

private lemma getD_quad {a b c d : List ℕ} :
    (∀ k < a.length, (a ++ b ++ c ++ d).getD k 0 = a.getD k 0) ∧
    (∀ k < b.length, (a ++ b ++ c ++ d).getD (a.length + k) 0 = b.getD k 0) ∧
    (∀ k < c.length, (a ++ b ++ c ++ d).getD (a.length + b.length + k) 0 = c.getD k 0) ∧
    (∀ k < d.length,
      (a ++ b ++ c ++ d).getD (a.length + b.length + c.length + k) 0 = d.getD k 0) := by
  have g := @List.getD_eq_getElem?_getD ℕ
  refine ⟨fun k hk ↦ by simp only [g, List.append_assoc]; rw [List.getElem?_append_left hk],
    fun k hk ↦ by simp only [g, List.append_assoc]
                  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
                    List.getElem?_append_left hk],
    fun k hk ↦ by simp only [g, List.append_assoc]
                  rw [List.getElem?_append_right (by omega),
                    show a.length + b.length + k - a.length = b.length + k by omega,
                    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
                    List.getElem?_append_left hk],
    fun k hk ↦ by simp only [g, List.append_assoc]
                  rw [List.getElem?_append_right (by omega),
                    show a.length + b.length + c.length + k - a.length = b.length + c.length + k
                      by omega, List.getElem?_append_right (by omega),
                    show b.length + c.length + k - b.length = c.length + k by omega,
                    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]⟩

private lemma vertexVec_coords (m n i u : ℕ) :
    (∀ k < m, (vertexVec m n i u).getD k 0 = if k = i then 1 else 0) ∧
    (∀ k < (upperPairs m).length, (vertexVec m n i u).getD (m + k) 0 = 0) ∧
    (∀ k (hk : k < (neqPairs m).length),
      (vertexVec m n i u).getD (m + (upperPairs m).length + k) 0 =
        if ((neqPairs m)[k]).fst = i then u + 1 else 0) ∧
    (∀ k (hk : k < (neqPairs m).length),
      (vertexVec m n i u).getD (m + (upperPairs m).length + (neqPairs m).length + k) 0 =
        if ((neqPairs m)[k]).fst = i then n - u else 0) := by
  have h := getD_quad (a := (List.range m).map fun i' ↦ if i' == i then 1 else 0)
    (b := (upperPairs m).map fun _ ↦ 0)
    (c := (neqPairs m).map fun p ↦ if p.fst == i then u + 1 else 0)
    (d := (neqPairs m).map fun p ↦ if p.fst == i then n - u else 0)
  have g := @List.getD_eq_getElem?_getD ℕ
  refine ⟨fun k hk ↦ by simpa [vertexVec, g, hk, beq_iff_eq] using h.1 k (by simp [hk]),
    fun k hk ↦ by simpa [vertexVec, g, hk] using h.2.1 k (by simp [hk]),
    fun k hk ↦ by simpa [vertexVec, g, hk, beq_iff_eq] using h.2.2.1 k (by simp [hk]),
    fun k hk ↦ by simpa [vertexVec, g, hk, beq_iff_eq] using h.2.2.2 k (by simp [hk])⟩

private lemma prod_eq_iff {x : ℕ × ℕ} {a b : ℕ} : (x.fst = a ∧ x.snd = b) ↔ x = (a, b) := by
  cases x; simp

private lemma edgeVec_coords (m n i j u v : ℕ) :
    (∀ k < m, (edgeVec m n i j u v).getD k 0 = 0) ∧
    (∀ k (hk : k < (upperPairs m).length),
      (edgeVec m n i j u v).getD (m + k) 0 = if (upperPairs m)[k] = (i, j) then 1 else 0) ∧
    (∀ k (hk : k < (neqPairs m).length),
      (edgeVec m n i j u v).getD (m + (upperPairs m).length + k) 0 =
        if (neqPairs m)[k] = (i, j) then n - u
        else if (neqPairs m)[k] = (j, i) then n - v else 0) ∧
    (∀ k (hk : k < (neqPairs m).length),
      (edgeVec m n i j u v).getD (m + (upperPairs m).length + (neqPairs m).length + k) 0 =
        if (neqPairs m)[k] = (i, j) then u + 1
        else if (neqPairs m)[k] = (j, i) then v + 1 else 0) := by
  have h := getD_quad (a := (List.range m).map fun _ ↦ 0)
    (b := (upperPairs m).map fun p ↦ if p.fst == i && p.snd == j then 1 else 0)
    (c := (neqPairs m).map fun p ↦
      if p.fst == i && p.snd == j then n - u else if p.fst == j && p.snd == i then n - v else 0)
    (d := (neqPairs m).map fun p ↦
      if p.fst == i && p.snd == j then u + 1 else if p.fst == j && p.snd == i then v + 1 else 0)
  have g := @List.getD_eq_getElem?_getD ℕ
  refine ⟨fun k hk ↦ by simpa [edgeVec, g, hk] using h.1 k (by simp [hk]),
    fun k hk ↦ by
      simpa [edgeVec, g, hk, Bool.and_eq_true, beq_iff_eq, prod_eq_iff] using
        h.2.1 k (by simp [hk]),
    fun k hk ↦ by
      simpa [edgeVec, g, hk, Bool.and_eq_true, beq_iff_eq, prod_eq_iff] using
        h.2.2.1 k (by simp [hk]),
    fun k hk ↦ by
      simpa [edgeVec, g, hk, Bool.and_eq_true, beq_iff_eq, prod_eq_iff] using
        h.2.2.2 k (by simp [hk])⟩

private lemma vertexVec_coord1 {m n i u k : ℕ} (hk : k < m) :
    (vertexVec m n i u).getD k 0 = if k = i then 1 else 0 := (vertexVec_coords m n i u).1 k hk
private lemma vertexVec_coord2 {m n i u k : ℕ} (hk : k < (upperPairs m).length) :
    (vertexVec m n i u).getD (m + k) 0 = 0 := (vertexVec_coords m n i u).2.1 k hk
private lemma vertexVec_coord3 {m n i u k : ℕ} (hk : k < (neqPairs m).length) :
    (vertexVec m n i u).getD (m + (upperPairs m).length + k) 0 =
      if ((neqPairs m)[k]).fst = i then u + 1 else 0 := (vertexVec_coords m n i u).2.2.1 k hk
private lemma vertexVec_coord4 {m n i u k : ℕ} (hk : k < (neqPairs m).length) :
    (vertexVec m n i u).getD (m + (upperPairs m).length + (neqPairs m).length + k) 0 =
      if ((neqPairs m)[k]).fst = i then n - u else 0 := (vertexVec_coords m n i u).2.2.2 k hk
private lemma edgeVec_coord1 {m n i j u v k : ℕ} (hk : k < m) :
    (edgeVec m n i j u v).getD k 0 = 0 := (edgeVec_coords m n i j u v).1 k hk
private lemma edgeVec_coord2 {m n i j u v k : ℕ} (hk : k < (upperPairs m).length) :
    (edgeVec m n i j u v).getD (m + k) 0 = if (upperPairs m)[k] = (i, j) then 1 else 0 :=
  (edgeVec_coords m n i j u v).2.1 k hk
private lemma edgeVec_coord3 {m n i j u v k : ℕ} (hk : k < (neqPairs m).length) :
    (edgeVec m n i j u v).getD (m + (upperPairs m).length + k) 0 =
      if (neqPairs m)[k] = (i, j) then n - u else if (neqPairs m)[k] = (j, i) then n - v else 0 :=
  (edgeVec_coords m n i j u v).2.2.1 k hk
private lemma edgeVec_coord4 {m n i j u v k : ℕ} (hk : k < (neqPairs m).length) :
    (edgeVec m n i j u v).getD (m + (upperPairs m).length + (neqPairs m).length + k) 0 =
      if (neqPairs m)[k] = (i, j) then u + 1 else if (neqPairs m)[k] = (j, i) then v + 1 else 0 :=
  (edgeVec_coords m n i j u v).2.2.2 k hk

private lemma cliqueTarget_coords (m n : ℕ) :
    (∀ k < m, (cliqueTarget m n).getD k 0 = 1) ∧
    (∀ k < (upperPairs m).length, (cliqueTarget m n).getD (m + k) 0 = 1) ∧
    (∀ k < (neqPairs m).length, (cliqueTarget m n).getD (m + (upperPairs m).length + k) 0 = n + 1) ∧
    (∀ k < (neqPairs m).length,
      (cliqueTarget m n).getD (m + (upperPairs m).length + (neqPairs m).length + k) 0 = n + 1) := by
  have h := getD_quad (a := (List.range m).map fun _ ↦ 1) (b := (upperPairs m).map fun _ ↦ 1)
    (c := (neqPairs m).map fun _ ↦ n + 1) (d := (neqPairs m).map fun _ ↦ n + 1)
  have g := @List.getD_eq_getElem?_getD ℕ
  exact ⟨fun k hk ↦ by simpa [cliqueTarget, g, hk] using h.1 k (by simp [hk]),
    fun k hk ↦ by simpa [cliqueTarget, g, hk] using h.2.1 k (by simp [hk]),
    fun k hk ↦ by simpa [cliqueTarget, g, hk] using h.2.2.1 k (by simp [hk]),
    fun k hk ↦ by simpa [cliqueTarget, g, hk] using h.2.2.2 k (by simp [hk])⟩

private lemma vertexVec_ne_edgeVec {m n i u a b x y : ℕ} (hi : i < m) :
    vertexVec m n i u ≠ edgeVec m n a b x y := fun h ↦ by
  have hc := congrArg (fun l : List ℕ ↦ l.getD i 0) h
  rw [vertexVec_coord1 hi, edgeVec_coord1 hi] at hc; simp at hc

private lemma vertexVec_inj {m n : ℕ} (hm : 2 ≤ m) {i₁ u₁ i₂ u₂ : ℕ}
    (hi₁ : i₁ < m) (hi₂ : i₂ < m) (h : vertexVec m n i₁ u₁ = vertexVec m n i₂ u₂) :
    i₁ = i₂ ∧ u₁ = u₂ := by
  have hi : i₁ = i₂ := by
    by_contra hne; have hc := congrArg (fun l : List ℕ ↦ l.getD i₁ 0) h
    rw [vertexVec_coord1 hi₁, vertexVec_coord1 hi₁] at hc; simp [hne] at hc
  subst hi; let j : ℕ := if i₁ = 0 then 1 else 0
  obtain ⟨k, hk, hkp⟩ := List.getElem_of_mem
    (mem_neqPairs.mpr ⟨hi₁, by dsimp [j]; split_ifs <;> omega,
      by dsimp [j]; split_ifs <;> omega⟩ : (i₁, j) ∈ neqPairs m)
  have hc := congrArg (fun l : List ℕ ↦ l.getD (m + (upperPairs m).length + k) 0) h
  rw [vertexVec_coord3 hk, vertexVec_coord3 hk, hkp] at hc
  simp only [↓reduceIte, Nat.add_right_cancel_iff] at hc; exact ⟨rfl, hc⟩

private lemma edgeVec_inj {m n i₁ j₁ u₁ v₁ i₂ j₂ u₂ v₂ : ℕ}
    (h1 : i₁ < j₁) (hj₁ : j₁ < m) (h2 : i₂ < j₂) (hj₂ : j₂ < m)
    (h : edgeVec m n i₁ j₁ u₁ v₁ = edgeVec m n i₂ j₂ u₂ v₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  obtain ⟨k, hk, hkp⟩ :=
    List.getElem_of_mem (mem_upperPairs.mpr ⟨by omega, hj₁, h1⟩ : (i₁, j₁) ∈ upperPairs m)
  have hc := congrArg (fun l : List ℕ ↦ l.getD (m + k) 0) h
  rw [edgeVec_coord2 hk, edgeVec_coord2 hk, hkp] at hc
  rcases Prod.mk.inj (by by_contra hne; simp [hne] at hc : (i₁, j₁) = (i₂, j₂)) with ⟨rfl, rfl⟩
  have hne_ji : (i₁, j₁) ≠ (j₁, i₁) := fun heq ↦ by have := (Prod.mk.inj heq).1; omega
  obtain ⟨ka, hka, hkpa⟩ :=
    List.getElem_of_mem (mem_neqPairs.mpr ⟨by omega, hj₁, by omega⟩ : (i₁, j₁) ∈ neqPairs m)
  obtain ⟨kb, hkb, hkpb⟩ :=
    List.getElem_of_mem (mem_neqPairs.mpr ⟨hj₁, by omega, by omega⟩ : (j₁, i₁) ∈ neqPairs m)
  have hu := congrArg
    (fun l : List ℕ ↦ l.getD (m + (upperPairs m).length + (neqPairs m).length + ka) 0) h
  rw [edgeVec_coord4 hka, edgeVec_coord4 hka, hkpa] at hu
  simp only [↓reduceIte, Nat.add_right_cancel_iff] at hu
  have hv := congrArg
    (fun l : List ℕ ↦ l.getD (m + (upperPairs m).length + (neqPairs m).length + kb) 0) h
  rw [edgeVec_coord4 hkb, edgeVec_coord4 hkb, hkpb] at hv
  simp only [hne_ji.symm, ↓reduceIte, Nat.add_right_cancel_iff] at hv
  exact ⟨rfl, rfl, hu, hv⟩

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.fst) :
    (SimpleGraph.encodeFinGraph G).getD (i.val * G.fst + j.val) false =
      let _ := Classical.decRel G.snd.Adj; decide (G.snd.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const (m := G.fst) (fun _ ↦ by simp) _ i.val j.val j.isLt]
  simp [i.isLt, j.isLt]

private noncomputable def adjIndexPairs (G : SimpleGraph.FinGraph) : List (ℕ × ℕ) :=
  pairList G.fst fun u v ↦ (SimpleGraph.encodeFinGraph G).getD (u * G.fst + v) false

private lemma mem_adjIndexPairs {G : SimpleGraph.FinGraph} {e : ℕ × ℕ} :
    e ∈ adjIndexPairs G ↔
      ∃ (hu : e.fst < G.fst) (hv : e.snd < G.fst), G.snd.Adj ⟨e.fst, hu⟩ ⟨e.snd, hv⟩ := by
  rw [adjIndexPairs, mem_pairList]
  constructor
  · rintro ⟨hu, hv, hbit⟩
    have h := encodeFinGraph_getD_entry G ⟨e.fst, hu⟩ ⟨e.snd, hv⟩
    rw [hbit] at h; exact ⟨hu, hv, let _ := Classical.decRel G.snd.Adj; decide_eq_true_eq.mp h.symm⟩
  · rintro ⟨hu, hv, hadj⟩
    refine ⟨hu, hv, ?_⟩
    rw [encodeFinGraph_getD_entry G ⟨e.fst, hu⟩ ⟨e.snd, hv⟩]
    exact (let _ := Classical.decRel G.snd.Adj; decide_eq_true hadj)

private lemma nodup_adjIndexPairs (G : SimpleGraph.FinGraph) : (adjIndexPairs G).Nodup :=
  nodup_pairList G.fst _

private noncomputable def cliqueVectors (G : SimpleGraph.FinGraph) (m : ℕ) : List (List ℕ) :=
  ((List.range m).flatMap fun i ↦ (List.range G.fst).map fun u ↦ vertexVec m G.fst i u) ++
  ((upperPairs m).flatMap fun p ↦
    (adjIndexPairs G).map fun e ↦ edgeVec m G.fst p.fst p.snd e.fst e.snd)

private lemma nodup_cliqueVectors (G : SimpleGraph.FinGraph) {m : ℕ} (hm : 2 ≤ m) :
    (cliqueVectors G m).Nodup := by
  have hvNd : ((List.range m).flatMap fun i ↦
      (List.range G.fst).map fun u ↦ vertexVec m G.fst i u).Nodup :=
    List.nodup_flatMap.mpr ⟨fun i hi ↦ List.nodup_range.map fun _ _ h ↦
        (vertexVec_inj hm (List.mem_range.mp hi) (List.mem_range.mp hi) h).2,
      List.nodup_range.imp_of_mem fun {i₁ i₂} h1 h2 hne ↦ List.disjoint_left.mpr fun s hs1 hs2 ↦ by
        simp only [List.mem_map, List.mem_range] at h1 h2 hs1 hs2
        obtain ⟨_, _, rfl⟩ := hs1; obtain ⟨_, _, heq⟩ := hs2
        exact hne (vertexVec_inj hm h1 h2 heq.symm).1⟩
  have heNd : ((upperPairs m).flatMap fun p ↦
      (adjIndexPairs G).map fun e ↦ edgeVec m G.fst p.fst p.snd e.fst e.snd).Nodup :=
    List.nodup_flatMap.mpr ⟨fun p hp ↦ by
        obtain ⟨_, hj, hij⟩ := mem_upperPairs.mp hp
        exact (nodup_adjIndexPairs G).map fun _ _ h ↦
          Prod.ext (edgeVec_inj hij hj hij hj h).2.2.1 (edgeVec_inj hij hj hij hj h).2.2.2,
      (nodup_upperPairs m).imp_of_mem fun {p₁ p₂} hp1 hp2 hne ↦
        List.disjoint_left.mpr fun s hs1 hs2 ↦ by
          obtain ⟨_, hj1, hij1⟩ := mem_upperPairs.mp hp1
          obtain ⟨_, hj2, hij2⟩ := mem_upperPairs.mp hp2
          simp only [List.mem_map] at hs1 hs2
          obtain ⟨_, _, rfl⟩ := hs1; obtain ⟨_, _, heq⟩ := hs2
          have h := edgeVec_inj hij1 hj1 hij2 hj2 heq.symm; exact hne (Prod.ext h.1 h.2.1)⟩
  refine hvNd.append heNd fun s hs1 hs2 ↦ ?_
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hs1 hs2
  obtain ⟨i, hi, _, _, rfl⟩ := hs1; obtain ⟨_, _, _, _, heq⟩ := hs2
  exact vertexVec_ne_edgeVec hi heq.symm

/-- Polynomial-time FPT reduction from `cliqueLanguage` (`CliqueInstance`) to unary `MRSS`. -/
noncomputable def cliqueToMRSS (x : CliqueInstance) : MRSSInstance :=
  let n := x.fst.fst; let m := x.snd
  if m == 0 then mrssYesInstance
  else if m == 1 then (if n == 0 then mrssNoInstance else mrssYesInstance)
  else if decide (m ≤ n) then ⟨mrssDim m, mrssBudget m, cliqueVectors x.fst m, cliqueTarget m n⟩
  else mrssNoInstance

/-- Combined parameter upper bound `(cliqueToMRSS x).param ≤ 6 * x.snd * x.snd + 2`. -/
theorem cliqueToMRSS_param_le (x : CliqueInstance) :
    (cliqueToMRSS x).param ≤ 6 * x.snd * x.snd + 2 := by
  simp only [cliqueToMRSS, MRSSInstance.param]
  split_ifs
  · simp [mrssYesInstance]
  · simp [mrssNoInstance]
  · simp [mrssYesInstance]
  · have := length_upperPairs_le x.snd; have := length_neqPairs_le x.snd
    have := Nat.le_mul_self x.snd; have : 6 * x.snd * x.snd = 6 * (x.snd * x.snd) :=
      Nat.mul_assoc 6 x.snd x.snd
    dsimp [mrssDim, mrssBudget]; omega
  · simp [mrssNoInstance]

private lemma clique_iff_fin_map (G : SimpleGraph.FinGraph) (m : ℕ) :
    (G, m) ∈ cliqueLanguage ↔
      ∃ f : Fin m → Fin G.fst, ∀ i j : Fin m, i < j → G.snd.Adj (f i) (f j) := by
  classical rw [mem_cliqueLanguage_iff]; constructor
  · rintro ⟨S, hS⟩; let iso := S.orderIsoOfFin hS.card_eq
    refine ⟨fun i ↦ (iso i).val, fun i j hij ↦ hS.isClique (iso i).property (iso j).property
      fun heq ↦ (ne_of_lt hij) (iso.injective (Subtype.ext heq))⟩
  · rintro ⟨f, hf⟩
    have hinj : Function.Injective f := fun i j hij ↦ by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact (G.snd.loopless.irrefl (f j) (hij ▸ hf i j hlt)).elim
      · rfl
      · exact (G.snd.loopless.irrefl (f i) (hij ▸ hf j i hgt)).elim
    refine ⟨Finset.univ.image f, fun u hu v hv huv ↦ ?_,
      by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    rcases lt_or_gt_of_ne (fun h ↦ huv (congrArg f h)) with hlt | hgt
    · exact hf i j hlt
    · exact (hf j i hgt).symm

/-- Exact correctness of `cliqueToMRSS`: `cliqueToMRSS x ∈ MRSS ↔ x ∈ cliqueLanguage`. -/
theorem cliqueToMRSS_mem_iff (x : CliqueInstance) :
    cliqueToMRSS x ∈ MRSS ↔ x ∈ cliqueLanguage := by
  classical
  rcases x with ⟨⟨n, G⟩, m⟩
  rcases m with _ | _ | m'
  · simp only [cliqueToMRSS, beq_self_eq_true, ↓reduceIte, mrssYesInstance_mem, true_iff,
      mem_cliqueLanguage_iff]
    exact ⟨∅, by simp⟩
  · by_cases hn0 : n = 0
    · subst hn0
      have hred1 : cliqueToMRSS (⟨0, G⟩, 1) = mrssNoInstance := by simp [cliqueToMRSS]
      rw [hred1, mem_cliqueLanguage_iff]
      refine ⟨fun h ↦ (mrssNoInstance_not_mem h).elim, fun ⟨S, hcl⟩ ↦ ?_⟩
      obtain ⟨v, _⟩ := Finset.card_pos.mp (by rw [hcl.card_eq]; omega : 0 < S.card)
      exact Fin.elim0 v
    · have hred1 : cliqueToMRSS (⟨n, G⟩, 1) = mrssYesInstance := by simp [cliqueToMRSS, hn0]
      rw [hred1, mem_cliqueLanguage_iff]
      have hn' : 0 < n := Nat.pos_of_ne_zero hn0
      refine ⟨fun _ ↦ ⟨{⟨0, hn'⟩}, by simp⟩, fun _ ↦ mrssYesInstance_mem⟩
  · set m := m' + 2
    have hm2 : 2 ≤ m := by omega
    have hm0 : (m == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hm1 : (m == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
    by_cases hmn : m ≤ n
    · have hred : cliqueToMRSS (⟨n, G⟩, m) =
          ⟨mrssDim m, mrssBudget m, cliqueVectors ⟨n, G⟩ m, cliqueTarget m n⟩ := by
        simp [cliqueToMRSS, hm0, hm1, hmn]
      rw [hred, clique_iff_fin_map]
      have hwf1 : (cliqueVectors ⟨n, G⟩ m).Nodup := nodup_cliqueVectors ⟨n, G⟩ hm2
      have hwf2 : (cliqueTarget m n).length = mrssDim m := length_cliqueTarget m n
      have hwf3 : ∀ s ∈ cliqueVectors ⟨n, G⟩ m, s.length = mrssDim m := by
        intro s hs
        simp only [cliqueVectors, List.mem_append, List.mem_flatMap, List.mem_range,
          List.mem_map] at hs
        rcases hs with ⟨i, _, u, _, rfl⟩ | ⟨p, _, e, _, rfl⟩
        · exact length_vertexVec m n i u
        · exact length_edgeVec m n p.fst p.snd e.fst e.snd
      rw [mem_mrss_iff]
      have ht := cliqueTarget_coords m n
      constructor
      · rintro ⟨_, _, _, S', hsub, hcard, hsum⟩
        let BV (i : ℕ) : Finset (List ℕ) := S'.filter fun s ↦ ∃ u < n, s = vertexVec m n i u
        let BE (p : ℕ × ℕ) : Finset (List ℕ) :=
          S'.filter fun s ↦ ∃ e ∈ adjIndexPairs ⟨n, G⟩, s = edgeVec m n p.fst p.snd e.fst e.snd
        have hBV_pos : ∀ i < m, 1 ≤ (BV i).card := fun i hi ↦ by
          by_contra h0; have hemp : BV i = ∅ := Finset.card_eq_zero.mp (by omega)
          have hzero : ∀ s ∈ S', s.getD i 0 = 0 := fun s hs ↦ by
            have hmem := hsub s hs
            simp only [cliqueVectors, List.mem_append, List.mem_flatMap, List.mem_range,
              List.mem_map] at hmem
            rcases hmem with ⟨i', _, u, hu, rfl⟩ | ⟨p, _, e, _, rfl⟩
            · rw [vertexVec_coord1 hi]; split_ifs with hki
              · subst hki
                have hmemB : vertexVec m n i u ∈ BV i := Finset.mem_filter.mpr ⟨hs, u, hu, rfl⟩
                rw [hemp] at hmemB; exact (Finset.notMem_empty _ hmemB).elim
              · rfl
            · exact edgeVec_coord1 hi
          have hge := hsum i (by dsimp [mrssDim]; omega)
          rw [ht.1 i hi, Finset.sum_eq_zero hzero] at hge; omega
        have hBE_pos : ∀ p ∈ upperPairs m, 1 ≤ (BE p).card := fun p hp ↦ by
          obtain ⟨k, hk, hkp⟩ := List.getElem_of_mem hp
          by_contra h0; have hemp : BE p = ∅ := Finset.card_eq_zero.mp (by omega)
          have hzero : ∀ s ∈ S', s.getD (m + k) 0 = 0 := fun s hs ↦ by
            have hmem := hsub s hs
            simp only [cliqueVectors, List.mem_append, List.mem_flatMap, List.mem_range,
              List.mem_map] at hmem
            rcases hmem with ⟨_, _, _, _, rfl⟩ | ⟨q, _, e, he, rfl⟩
            · exact vertexVec_coord2 hk
            · rw [edgeVec_coord2 hk, hkp]; split_ifs with hpq
              · have hmemB : edgeVec m n q.fst q.snd e.fst e.snd ∈ BE p :=
                  Finset.mem_filter.mpr ⟨hs, e, he, by rw [hpq]⟩
                rw [hemp] at hmemB; exact (Finset.notMem_empty _ hmemB).elim
              · rfl
          have hge := hsum (m + k) (by dsimp [mrssDim]; omega)
          rw [ht.2.1 k hk, Finset.sum_eq_zero hzero] at hge; omega
        have hBV_disj : ∀ i₁ < m, ∀ i₂ < m, i₁ ≠ i₂ → Disjoint (BV i₁) (BV i₂) :=
          fun i₁ h1 i₂ h2 hne ↦ Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
            obtain ⟨_, _, _, rfl⟩ := Finset.mem_filter.mp hs1
            obtain ⟨_, _, _, heq⟩ := Finset.mem_filter.mp hs2
            exact hne (vertexVec_inj hm2 h1 h2 heq).1
        have hBE_disj : ∀ p₁ ∈ upperPairs m, ∀ p₂ ∈ upperPairs m, p₁ ≠ p₂ →
            Disjoint (BE p₁) (BE p₂) :=
          fun p₁ hp1 p₂ hp2 hne ↦ Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
            obtain ⟨_, hj1, hij1⟩ := mem_upperPairs.mp hp1
            obtain ⟨_, hj2, hij2⟩ := mem_upperPairs.mp hp2
            obtain ⟨_, _, _, rfl⟩ := Finset.mem_filter.mp hs1
            obtain ⟨_, _, _, heq⟩ := Finset.mem_filter.mp hs2
            have h := edgeVec_inj hij1 hj1 hij2 hj2 heq; exact hne (Prod.ext h.1 h.2.1)
        have hVE_disj : ∀ i < m, ∀ p ∈ upperPairs m, Disjoint (BV i) (BE p) :=
          fun i hi p _ ↦ Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
            obtain ⟨_, _, _, rfl⟩ := Finset.mem_filter.mp hs1
            obtain ⟨_, _, _, heq⟩ := Finset.mem_filter.mp hs2
            exact vertexVec_ne_edgeVec hi heq
        let Uset := (upperPairs m).toFinset
        have hUcard : Uset.card = (upperPairs m).length :=
          List.toFinset_card_of_nodup (nodup_upperPairs m)
        let allV := (Finset.range m).biUnion BV; let allE := Uset.biUnion BE
        have hdisjVE : Disjoint allV allE := Finset.disjoint_left.mpr fun s hsV hsE ↦ by
          obtain ⟨i, hi, hsi⟩ := Finset.mem_biUnion.mp hsV
          obtain ⟨p, hp, hsp⟩ := Finset.mem_biUnion.mp hsE
          exact Finset.disjoint_left.mp
            (hVE_disj i (Finset.mem_range.mp hi) p (List.mem_toFinset.mp hp)) hsi hsp
        have hcardV : allV.card = ∑ i ∈ Finset.range m, (BV i).card :=
          Finset.card_biUnion fun i₁ h1 i₂ h2 hne ↦
            hBV_disj i₁ (Finset.mem_range.mp h1) i₂ (Finset.mem_range.mp h2) hne
        have hcardE : allE.card = ∑ p ∈ Uset, (BE p).card :=
          Finset.card_biUnion fun p₁ h1 p₂ h2 hne ↦
            hBE_disj p₁ (List.mem_toFinset.mp h1) p₂ (List.mem_toFinset.mp h2) hne
        have hsubAll : allV ∪ allE ⊆ S' := fun s hs ↦ by
          rcases Finset.mem_union.mp hs with hsV | hsE
          · obtain ⟨_, _, hsi⟩ := Finset.mem_biUnion.mp hsV; exact (Finset.mem_filter.mp hsi).1
          · obtain ⟨_, _, hsp⟩ := Finset.mem_biUnion.mp hsE; exact (Finset.mem_filter.mp hsp).1
        have hgeV : m ≤ ∑ i ∈ Finset.range m, (BV i).card :=
          (by simp : m = ∑ _i ∈ Finset.range m, 1).trans_le
            (Finset.sum_le_sum fun i hi ↦ hBV_pos i (Finset.mem_range.mp hi))
        have hgeE : (upperPairs m).length ≤ ∑ p ∈ Uset, (BE p).card :=
          (by simp [hUcard] : (upperPairs m).length = ∑ _p ∈ Uset, 1).trans_le
            (Finset.sum_le_sum fun p hp ↦ hBE_pos p (List.mem_toFinset.mp hp))
        have htot : (allV ∪ allE).card ≤ m + (upperPairs m).length :=
          (Finset.card_le_card hsubAll).trans hcard
        rw [Finset.card_union_of_disjoint hdisjVE, hcardV, hcardE] at htot
        have heqAll : S' = allV ∪ allE := (Finset.eq_of_subset_of_card_le hsubAll (by
          rw [Finset.card_union_of_disjoint hdisjVE, hcardV, hcardE]; dsimp [mrssBudget] at hcard
          omega)).symm
        have hBV_one : ∀ i < m, (BV i).card = 1 := fun i hi ↦ by
          by_contra hne1
          have hsumGt : m < ∑ i' ∈ Finset.range m, (BV i').card := by
            simpa using Finset.sum_lt_sum (fun i' hi' ↦ hBV_pos i' (Finset.mem_range.mp hi'))
              ⟨i, Finset.mem_range.mpr hi, by have := hBV_pos i hi; omega⟩
          omega
        have hBE_one : ∀ p ∈ upperPairs m, (BE p).card = 1 := fun p hp ↦ by
          by_contra hne1
          have hsumGt : (upperPairs m).length < ∑ q ∈ Uset, (BE q).card := by
            have hlt := Finset.sum_lt_sum (fun q hq ↦ hBE_pos q (List.mem_toFinset.mp hq))
              ⟨p, List.mem_toFinset.mpr hp, by have := hBE_pos p hp; omega⟩
            rw [Finset.sum_const, smul_eq_mul, mul_one, hUcard] at hlt; exact hlt
          omega
        have hexV (i : Fin m) : ∃ u : Fin n, BV i.val = {vertexVec m n i.val u.val} := by
          obtain ⟨s, hs⟩ := Finset.card_eq_one.mp (hBV_one i.val i.isLt)
          obtain ⟨_, u, hu, rfl⟩ := Finset.mem_filter.mp (hs ▸ Finset.mem_singleton_self s)
          exact ⟨⟨u, hu⟩, hs⟩
        choose f hf using hexV
        refine ⟨f, fun i j hij ↦ ?_⟩
        have hp : (i.val, j.val) ∈ upperPairs m := mem_upperPairs.mpr ⟨i.isLt, j.isLt, hij⟩
        obtain ⟨se, hse⟩ := Finset.card_eq_one.mp (hBE_one (i.val, j.val) hp)
        obtain ⟨_, e, he, rfl⟩ := Finset.mem_filter.mp (hse ▸ Finset.mem_singleton_self se)
        obtain ⟨heu, hev, headj⟩ := mem_adjIndexPairs.mp he
        have hcheck (a b : Fin m) (hab : a.val ≠ b.val) (endpt : ℕ)
            (he3 : ∀ k (hk : k < (neqPairs m).length), (neqPairs m)[k] = (a.val, b.val) →
              (edgeVec m n i.val j.val e.fst e.snd).getD (m + (upperPairs m).length + k) 0 =
                n - endpt)
            (he4 : ∀ k (hk : k < (neqPairs m).length), (neqPairs m)[k] = (a.val, b.val) →
              (edgeVec m n i.val j.val e.fst e.snd).getD
                (m + (upperPairs m).length + (neqPairs m).length + k) 0 = endpt + 1)
            (honly : ∀ q ∈ upperPairs m, q ≠ (i.val, j.val) →
              (a.val, b.val) ≠ q ∧ (a.val, b.val) ≠ (q.snd, q.fst)) :
            (f a).val = endpt := by
          obtain ⟨k, hk, hkp⟩ := List.getElem_of_mem
            (mem_neqPairs.mpr ⟨a.isLt, b.isLt, hab⟩ : (a.val, b.val) ∈ neqPairs m)
          have hevalSum (idx : ℕ)
              (hvZ : ∀ i' < m, i' ≠ a.val → ∀ u, (vertexVec m n i' u).getD idx 0 = 0)
              (heZ : ∀ q ∈ upperPairs m, q ≠ (i.val, j.val) → ∀ d : ℕ × ℕ,
                (edgeVec m n q.fst q.snd d.fst d.snd).getD idx 0 = 0) :
              ∑ s ∈ S', s.getD idx 0 = (vertexVec m n a.val (f a).val).getD idx 0 +
                (edgeVec m n i.val j.val e.fst e.snd).getD idx 0 := by
            rw [heqAll, Finset.sum_union hdisjVE,
              Finset.sum_biUnion (fun i₁ h1 i₂ h2 hne ↦
                hBV_disj i₁ (Finset.mem_range.mp h1) i₂ (Finset.mem_range.mp h2) hne),
              Finset.sum_biUnion (fun p₁ h1 p₂ h2 hne ↦
                hBE_disj p₁ (List.mem_toFinset.mp h1) p₂ (List.mem_toFinset.mp h2) hne)]
            congr 1
            · rw [Finset.sum_eq_single a.val]
              · rw [hf a, Finset.sum_singleton]
              · intro i' hi' hne; refine Finset.sum_eq_zero fun s hs ↦ ?_
                obtain ⟨_, u, _, rfl⟩ := Finset.mem_filter.mp hs
                exact hvZ i' (Finset.mem_range.mp hi') hne u
              · intro ha; exact (ha (Finset.mem_range.mpr a.isLt)).elim
            · rw [Finset.sum_eq_single (i.val, j.val)]
              · rw [hse, Finset.sum_singleton]
              · intro q hq hne; refine Finset.sum_eq_zero fun s hs ↦ ?_
                obtain ⟨_, d, _, rfl⟩ := Finset.mem_filter.mp hs
                exact heZ q (List.mem_toFinset.mp hq) hne d
              · intro hnot; exact (hnot (List.mem_toFinset.mpr hp)).elim
          have hs3 := hevalSum (m + (upperPairs m).length + k)
            (fun _ _ hne _ ↦ by rw [vertexVec_coord3 hk, hkp]; simp [hne.symm])
            (fun q hq hne _ ↦ by
              obtain ⟨hn1, hn2⟩ := honly q hq hne; rw [edgeVec_coord3 hk, hkp]; simp [hn1, hn2])
          rw [vertexVec_coord3 hk, hkp, he3 k hk hkp] at hs3; simp only [↓reduceIte] at hs3
          have hs4 := hevalSum (m + (upperPairs m).length + (neqPairs m).length + k)
            (fun _ _ hne _ ↦ by rw [vertexVec_coord4 hk, hkp]; simp [hne.symm])
            (fun q hq hne _ ↦ by
              obtain ⟨hn1, hn2⟩ := honly q hq hne; rw [edgeVec_coord4 hk, hkp]; simp [hn1, hn2])
          rw [vertexVec_coord4 hk, hkp, he4 k hk hkp] at hs4; simp only [↓reduceIte] at hs4
          have hge3 := hsum (m + (upperPairs m).length + k) (by dsimp [mrssDim]; omega)
          have hge4 := hsum (m + (upperPairs m).length + (neqPairs m).length + k)
            (by dsimp [mrssDim]; omega)
          rw [ht.2.2.1 k hk, hs3] at hge3; rw [ht.2.2.2 k hk, hs4] at hge4
          have := (f a).isLt; omega
        have hne_ji : (j.val, i.val) ≠ (i.val, j.val) := fun h ↦ by
          have := (Prod.mk.inj h).1; omega
        have hfi : (f i).val = e.fst := hcheck i j (ne_of_lt hij) e.fst
          (fun k hk hkp ↦ by rw [edgeVec_coord3 hk, hkp]; simp only [↓reduceIte])
          (fun k hk hkp ↦ by rw [edgeVec_coord4 hk, hkp]; simp only [↓reduceIte])
          (fun q hq hne ↦ ⟨hne.symm, fun heq ↦ by
            have := (mem_upperPairs.mp hq).2.2; rcases Prod.mk.inj heq with ⟨h1, h2⟩; omega⟩)
        have hfj : (f j).val = e.snd := hcheck j i (ne_of_gt hij) e.snd
          (fun k hk hkp ↦ by rw [edgeVec_coord3 hk, hkp]; simp only [hne_ji, ↓reduceIte])
          (fun k hk hkp ↦ by rw [edgeVec_coord4 hk, hkp]; simp only [hne_ji, ↓reduceIte])
          (fun q hq hne ↦ ⟨fun heq ↦ by
              have := (mem_upperPairs.mp hq).2.2; rcases Prod.mk.inj heq with ⟨h1, h2⟩; omega,
            fun heq ↦ hne (Prod.ext (Prod.mk.inj heq).2.symm (Prod.mk.inj heq).1.symm)⟩)
        convert headj using 1 <;> [exact Fin.ext hfi; exact Fin.ext hfj]
      · rintro ⟨f, hf⟩
        let SV : Finset (List ℕ) :=
          (Finset.univ : Finset (Fin m)).image fun i ↦ vertexVec m n i.val (f i).val
        let SE : Finset (List ℕ) :=
          (upperPairs m).toFinset.attach.image fun p ↦
            have hp := mem_upperPairs.mp (List.mem_toFinset.mp p.property)
            edgeVec m n p.val.fst p.val.snd (f ⟨p.val.fst, hp.1⟩).val (f ⟨p.val.snd, hp.2.1⟩).val
        have hdisj : Disjoint SV SE := Finset.disjoint_left.mpr fun s hsV hsE ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hsV
          obtain ⟨p, _, heq⟩ := Finset.mem_image.mp hsE
          exact vertexVec_ne_edgeVec i.isLt heq.symm
        refine ⟨hwf1, hwf2, hwf3, SV ∪ SE, fun s hs ↦ ?_, ?_, fun idx hidx ↦ ?_⟩
        · simp only [cliqueVectors, List.mem_append, List.mem_flatMap, List.mem_range,
            List.mem_map]
          rcases Finset.mem_union.mp hs with hsV | hsE
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hsV
            exact .inl ⟨i.val, i.isLt, (f i).val, (f i).isLt, rfl⟩
          · obtain ⟨⟨p, hp⟩, _, rfl⟩ := Finset.mem_image.mp hsE
            have hpm := List.mem_toFinset.mp hp
            obtain ⟨h1, h2, h12⟩ := mem_upperPairs.mp hpm
            exact .inr ⟨p, hpm, ((f ⟨p.fst, h1⟩).val, (f ⟨p.snd, h2⟩).val),
              mem_adjIndexPairs.mpr ⟨(f _).isLt, (f _).isLt, hf ⟨p.fst, h1⟩ ⟨p.snd, h2⟩ h12⟩, rfl⟩
        · rw [Finset.card_union_of_disjoint hdisj]
          have hc1 : SV.card ≤ m := Finset.card_image_le.trans (by simp)
          have hc2 : SE.card ≤ (upperPairs m).length := Finset.card_image_le.trans
            (by rw [Finset.card_attach, List.toFinset_card_of_nodup (nodup_upperPairs m)])
          dsimp [mrssBudget]; omega
        · dsimp [mrssDim] at hidx
          by_cases h1 : idx < m
          · rw [ht.1 idx h1]
            have hmem : vertexVec m n idx (f ⟨idx, h1⟩).val ∈ SV ∪ SE :=
              Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨idx, h1⟩, Finset.mem_univ _, rfl⟩)
            exact (by rw [vertexVec_coord1 h1]; simp : 1 ≤ _).trans
              (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)
          · by_cases h2 : idx < m + (upperPairs m).length
            · set k := idx - m; have hk : k < (upperPairs m).length := by omega
              rw [show idx = m + k by omega, ht.2.1 k hk]
              let p := (upperPairs m)[k]
              have hp : p ∈ (upperPairs m).toFinset := List.mem_toFinset.mpr (List.getElem_mem hk)
              have hpm := mem_upperPairs.mp (List.mem_toFinset.mp hp)
              have hmem : edgeVec m n p.fst p.snd (f ⟨p.fst, hpm.1⟩).val
                  (f ⟨p.snd, hpm.2.1⟩).val ∈ SV ∪ SE := Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩)
              refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)
              rw [edgeVec_coord2 hk]; simp [p]
            · have hinc (isC4 : Bool) (k : ℕ) (hk : k < (neqPairs m).length) :
                  n + 1 ≤ ∑ s ∈ SV ∪ SE, s.getD
                    (if isC4 then m + (upperPairs m).length + (neqPairs m).length + k
                     else m + (upperPairs m).length + k) 0 := by
                rcases hq : (neqPairs m)[k] with ⟨a, b⟩
                obtain ⟨ha, hb, hab⟩ := mem_neqPairs.mp (hq ▸ List.getElem_mem hk)
                let sv := vertexVec m n a (f ⟨a, ha⟩).val
                have hsv : sv ∈ SV ∪ SE := Finset.mem_union_left _
                  (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩)
                let idx' := if isC4 then m + (upperPairs m).length + (neqPairs m).length + k
                  else m + (upperPairs m).length + k
                have hpair_ge (se : List ℕ) (hse : se ∈ SV ∪ SE) (hne : sv ≠ se)
                    (hle : n + 1 ≤ sv.getD idx' 0 + se.getD idx' 0) :
                    n + 1 ≤ ∑ s ∈ SV ∪ SE, s.getD idx' 0 := by
                  have hsub2 : ({sv, se} : Finset (List ℕ)) ⊆ SV ∪ SE := fun s hs ↦ by
                    rcases Finset.mem_insert.mp hs with rfl | hs'
                    · exact hsv
                    · exact (Finset.mem_singleton.mp hs') ▸ hse
                  exact hle.trans (le_trans (by rw [Finset.sum_pair hne])
                    (Finset.sum_le_sum_of_subset hsub2))
                rcases lt_or_gt_of_ne hab with hlt | hgt
                · have hp : (a, b) ∈ (upperPairs m).toFinset :=
                    List.mem_toFinset.mpr (mem_upperPairs.mpr ⟨ha, hb, hlt⟩)
                  refine hpair_ge (edgeVec m n a b (f ⟨a, ha⟩).val (f ⟨b, hb⟩).val)
                    (Finset.mem_union_right _
                      (Finset.mem_image.mpr ⟨⟨(a, b), hp⟩, Finset.mem_attach _ _, rfl⟩))
                    (vertexVec_ne_edgeVec ha) ?_
                  cases isC4 <;> dsimp [sv, idx']
                  · rw [vertexVec_coord3 hk, edgeVec_coord3 hk, hq]; simp only [↓reduceIte]
                    have := (f ⟨a, ha⟩).isLt; omega
                  · rw [vertexVec_coord4 hk, edgeVec_coord4 hk, hq]; simp only [↓reduceIte]
                    have := (f ⟨a, ha⟩).isLt; omega
                · have hp : (b, a) ∈ (upperPairs m).toFinset :=
                    List.mem_toFinset.mpr (mem_upperPairs.mpr ⟨hb, ha, hgt⟩)
                  have hne_ab : (a, b) ≠ (b, a) := fun h ↦ hab (Prod.mk.inj h).1
                  refine hpair_ge (edgeVec m n b a (f ⟨b, hb⟩).val (f ⟨a, ha⟩).val)
                    (Finset.mem_union_right _
                      (Finset.mem_image.mpr ⟨⟨(b, a), hp⟩, Finset.mem_attach _ _, rfl⟩))
                    (vertexVec_ne_edgeVec ha) ?_
                  cases isC4 <;> dsimp [sv, idx']
                  · rw [vertexVec_coord3 hk, edgeVec_coord3 hk, hq]
                    simp only [hne_ab, ↓reduceIte]; have := (f ⟨a, ha⟩).isLt; omega
                  · rw [vertexVec_coord4 hk, edgeVec_coord4 hk, hq]
                    simp only [hne_ab, ↓reduceIte]; have := (f ⟨a, ha⟩).isLt; omega
              by_cases h3 : idx < m + (upperPairs m).length + (neqPairs m).length
              · set k := idx - (m + (upperPairs m).length)
                have hk : k < (neqPairs m).length := by omega
                rw [show idx = m + (upperPairs m).length + k by omega, ht.2.2.1 k hk]
                exact hinc false k hk
              · set k := idx - (m + (upperPairs m).length + (neqPairs m).length)
                have hk : k < (neqPairs m).length := by omega
                rw [show idx = m + (upperPairs m).length + (neqPairs m).length + k by omega,
                  ht.2.2.2 k hk]; exact hinc true k hk
    · rw [show cliqueToMRSS (⟨n, G⟩, m) = mrssNoInstance by simp [cliqueToMRSS, hm0, hm1, hmn]]
      refine ⟨fun h ↦ (mrssNoInstance_not_mem h).elim, fun h ↦ ?_⟩
      obtain ⟨S, hcl⟩ := mem_cliqueLanguage_iff.mp h
      have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
      rw [hcl.card_eq] at hle; omega

/-! ### 3. Polynomial-time reduction, unary-to-binary conversion, and `W[1]`-hardness -/

private lemma flatMap_range_mul {α : Type*} (a b : ℕ) (f : ℕ → ℕ → List α) :
    (List.range (a * b)).flatMap (fun q ↦ f (q / b) (q % b)) =
      (List.range a).flatMap fun i ↦ (List.range b).flatMap fun j ↦ f i j := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.succ_mul, List.range_add, List.flatMap_append, ih, List.range_succ,
        List.flatMap_append, List.flatMap_singleton]; congr 1; rw [List.flatMap_map]
      refine List.flatMap_congr fun j hj ↦ ?_; have hj' := List.mem_range.mp hj
      rw [show (a * b + j) / b = a by rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hb,
          Nat.div_eq_of_lt hj', Nat.zero_add],
        show (a * b + j) % b = j by rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hj']]

private lemma encList_flatMap_eq {α : Type} (enc : α ↪ List Bool) (l : List α) :
    encList enc l = l.flatMap fun x ↦ frameBits (enc x) := by
  induction l with
  | nil => exact encList_nil enc
  | cons x xs ih => rw [encList_cons, List.flatMap_cons, ih]

private lemma flatMap_filter_eq {α β : Type*} (p : α → Bool) (f : α → List β) (l : List α) :
    (l.filter p).flatMap f = l.flatMap fun x ↦ if p x then f x else [] := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.filter_cons, List.flatMap_cons]; cases p a <;> simp [ih]

private lemma flatMap_range_getD_pair (w : List Bool) :
    (List.range w.length).flatMap (fun i ↦ [true, w.getD i false]) =
      w.flatMap fun b ↦ [true, b] := by
  induction w with
  | nil => simp
  | cons b bs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      List.flatMap_cons]; simpa using congrArg ([true, b] ++ ·) ih

private lemma polyTime_frameBits_of {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {f : α → List Bool} (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ frameBits (f x)) := by
  have h1 : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p : List Bool × ℕ ↦ [true, p.fst.getD p.snd false]) :=
    polyTime_list_cons (computableInPolyTime_const _ encodeBool true)
      (polyTime_list_cons (polyTime_list_getD (computableInPolyTime_fst _ _)
        (computableInPolyTime_snd _ _)) (computableInPolyTime_const _ id []))
  exact hf.comp <| (polyTime_list_append
    ((computableInPolyTime_length (id : List Bool → List Bool)).build_flatMap_bool h1)
    (computableInPolyTime_const _ id [false])).of_eq fun w ↦ by
      change (List.range w.length).flatMap (fun i ↦ [true, w.getD i false]) ++ [false] =
        w.flatMap (fun b ↦ [true, b]) ++ [false]
      rw [flatMap_range_getD_pair]

private lemma polyTime_frameUnary {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ frameBits (encUnary (f x))) :=
  polyTime_frameBits_of <| hf.comp <|
    (computableInPolyTime_map (fun _ : Unit ↦ true)).reencode fun n ↦ by
      rw [encUnary_apply, unaryUnit_def, List.map_replicate]; rfl

private lemma polyTime_encPair_mk {α β γ αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool} {f : α → β} {g : α → γ}
    (hf : ComputableInPolyTime ea encB f) (hg : ComputableInPolyTime ea encC g) :
    ComputableInPolyTime ea (encPair encB encC) (fun x ↦ (f x, g x)) :=
  computableInPolyTime_of_encode_eq
    (polyTime_list_append (polyTime_frameBits_of (hf.comp (computableInPolyTime_encode_raw encB)))
      (hg.comp (computableInPolyTime_encode_raw encC))) fun _ ↦ encPair_apply encB encC _

private lemma polyTime_mrss_mk_unary {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fd fb : α → ℕ} {fvs : α → List (List ℕ)} {ft : α → List ℕ}
    (hfd : ComputableInPolyTime ea unaryUnit fd) (hfb : ComputableInPolyTime ea unaryUnit fb)
    (hfvs : ComputableInPolyTime ea encUnaryVecList fvs)
    (hft : ComputableInPolyTime ea encUnaryVec ft) :
    ComputableInPolyTime ea encUnaryMRSS (fun x ↦ ⟨fd x, fb x, fvs x, ft x⟩) :=
  computableInPolyTime_of_encode_eq
    (polyTime_encPair_mk (hfd.comp instHasCslibEncodingUnary.to_cslib)
      (polyTime_encPair_mk (hfb.comp instHasCslibEncodingUnary.to_cslib)
        (polyTime_encPair_mk hfvs hft)))
    fun _ ↦ rfl

private lemma polyTime_vertexVec_raw {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fm fn fi fu : α → ℕ}
    (hfm : ComputableInPolyTime ea unaryUnit fm) (hfn : ComputableInPolyTime ea unaryUnit fn)
    (hfi : ComputableInPolyTime ea unaryUnit fi) (hfu : ComputableInPolyTime ea unaryUnit fu) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encUnaryVec (vertexVec (fm x) (fn x) (fi x) (fu x))) := by
  let e1 := encodeProdList ea unaryUnit
  have hx := computableInPolyTime_fst ea unaryUnit; have hq := computableInPolyTime_snd ea unaryUnit
  have hm1 := hx.comp hfm; have hn1 := hx.comp hfn; have hi1 := hx.comp hfi; have hu1 := hx.comp hfu
  have hqdiv := polyTime_div hq hm1
  have hqmod := (hq.prodMk hm1).comp computableInPolyTime_mod_unary
  have hnil := computableInPolyTime_const e1 (id : List Bool → List Bool) []
  have h0 := computableInPolyTime_const e1 (id : List Bool → List Bool) (frameBits (encUnary 0))
  have hp1 := hfm.build_flatMap_bool <| ComputableInPolyTime.ite (polyTime_eq hq hi1)
    (computableInPolyTime_const e1 id (frameBits (encUnary 1))) h0
  have hp2 := (polyTime_mul hfm hfm).build_flatMap_bool <|
    ComputableInPolyTime.ite (polyTime_lt hqdiv hqmod) h0 hnil
  have hp3 := (polyTime_mul hfm hfm).build_flatMap_bool <|
    ComputableInPolyTime.ite (polyTime_eq hqdiv hqmod).not
      (ComputableInPolyTime.ite (polyTime_eq hqdiv hi1)
        (polyTime_frameUnary (polyTime_add hu1 (computableInPolyTime_const e1 unaryUnit 1)))
        h0) hnil
  have hp4 := (polyTime_mul hfm hfm).build_flatMap_bool <|
    ComputableInPolyTime.ite (polyTime_eq hqdiv hqmod).not
      (ComputableInPolyTime.ite (polyTime_eq hqdiv hi1) (polyTime_frameUnary (polyTime_sub hn1 hu1))
        h0) hnil
  refine (polyTime_list_append (polyTime_list_append (polyTime_list_append hp1 hp2) hp3) hp4).of_eq
    fun x ↦ ?_
  simp only [vertexVec, encList_flatMap_eq, List.flatMap_append, List.flatMap_map, upperPairs,
    neqPairs, pairList, List.flatMap_assoc, Function.comp_apply]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_) ?_
  · refine List.flatMap_congr fun i' _ ↦ by by_cases h : i' = fi x <;> simp [h]
  · rw [flatMap_range_mul (f := fun a b ↦ if decide (a < b) then frameBits (encUnary 0) else [])]
    refine List.flatMap_congr fun a _ ↦ ?_; rw [flatMap_filter_eq]
  · rw [flatMap_range_mul (f := fun a b ↦ if !decide (a = b) then
        (if decide (a = fi x) then frameBits (encUnary (fu x + 1)) else frameBits (encUnary 0))
      else [])]
    refine List.flatMap_congr fun a _ ↦ ?_
    rw [flatMap_filter_eq]
    refine List.flatMap_congr fun b _ ↦ by
      by_cases h1 : a = b <;> by_cases h2 : a = fi x <;> simp [h1, h2]
  · rw [flatMap_range_mul (f := fun a b ↦ if !decide (a = b) then
        (if decide (a = fi x) then frameBits (encUnary (fn x - fu x)) else frameBits (encUnary 0))
      else [])]
    refine List.flatMap_congr fun a _ ↦ ?_
    rw [flatMap_filter_eq]
    refine List.flatMap_congr fun b _ ↦ by
      by_cases h1 : a = b <;> by_cases h2 : a = fi x <;> simp [h1, h2]

private lemma polyTime_edgeVec_raw {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fm fn fi fj fu fv : α → ℕ}
    (hfm : ComputableInPolyTime ea unaryUnit fm) (hfn : ComputableInPolyTime ea unaryUnit fn)
    (hfi : ComputableInPolyTime ea unaryUnit fi) (hfj : ComputableInPolyTime ea unaryUnit fj)
    (hfu : ComputableInPolyTime ea unaryUnit fu) (hfv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encUnaryVec (edgeVec (fm x) (fn x) (fi x) (fj x) (fu x) (fv x))) := by
  let e1 := encodeProdList ea unaryUnit
  have hx := computableInPolyTime_fst ea unaryUnit; have hq := computableInPolyTime_snd ea unaryUnit
  have hm1 := hx.comp hfm; have hn1 := hx.comp hfn; have hi1 := hx.comp hfi; have hj1 := hx.comp hfj
  have hu1 := hx.comp hfu; have hv1 := hx.comp hfv
  have hqdiv := polyTime_div hq hm1
  have hqmod := (hq.prodMk hm1).comp computableInPolyTime_mod_unary
  have hnil := computableInPolyTime_const e1 (id : List Bool → List Bool) []
  have h0 := computableInPolyTime_const e1 (id : List Bool → List Bool) (frameBits (encUnary 0))
  have h1 := computableInPolyTime_const e1 (id : List Bool → List Bool) (frameBits (encUnary 1))
  have heqIJ := (polyTime_eq hqdiv hi1).and (polyTime_eq hqmod hj1)
  have heqJI := (polyTime_eq hqdiv hj1).and (polyTime_eq hqmod hi1)
  have hp1 := hfm.build_flatMap_bool h0
  have hp2 := (polyTime_mul hfm hfm).build_flatMap_bool <|
    ComputableInPolyTime.ite (polyTime_lt hqdiv hqmod) (ComputableInPolyTime.ite heqIJ h1 h0) hnil
  have hp3 := (polyTime_mul hfm hfm).build_flatMap_bool <|
    ComputableInPolyTime.ite (polyTime_eq hqdiv hqmod).not
      (ComputableInPolyTime.ite heqIJ (polyTime_frameUnary (polyTime_sub hn1 hu1))
        (ComputableInPolyTime.ite heqJI (polyTime_frameUnary (polyTime_sub hn1 hv1)) h0)) hnil
  have hp4 := (polyTime_mul hfm hfm).build_flatMap_bool <|
    ComputableInPolyTime.ite (polyTime_eq hqdiv hqmod).not
      (ComputableInPolyTime.ite heqIJ
        (polyTime_frameUnary (polyTime_add hu1 (computableInPolyTime_const e1 unaryUnit 1)))
        (ComputableInPolyTime.ite heqJI
          (polyTime_frameUnary (polyTime_add hv1 (computableInPolyTime_const e1 unaryUnit 1))) h0))
      hnil
  refine (polyTime_list_append (polyTime_list_append (polyTime_list_append hp1 hp2) hp3) hp4).of_eq
    fun x ↦ ?_
  simp only [edgeVec, encList_flatMap_eq, List.flatMap_append, List.flatMap_map, upperPairs,
    neqPairs, pairList, List.flatMap_assoc, Function.comp_apply]
  have hite_branch (a b c₁ c₂ c₃ : ℕ) :
      (if !decide (a = b) then
          if decide (a = fi x) && decide (b = fj x) then frameBits (encUnary c₁)
          else if decide (a = fj x) && decide (b = fi x) then frameBits (encUnary c₂)
          else frameBits (encUnary c₃)
        else []) =
      if decide (a ≠ b) then
        frameBits (encUnary (if (a == fi x && b == fj x) = true then c₁
          else if (a == fj x && b == fi x) = true then c₂ else c₃))
      else [] := by
    by_cases hne : a = b
    · simp [hne]
    · simp only [hne, decide_false, Bool.not_false, ne_eq, not_false_eq_true, decide_true,
        ↓reduceIte, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
      split_ifs <;> rfl
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl ?_) ?_) ?_
  · rw [flatMap_range_mul (f := fun a b ↦ if decide (a < b) then
        (if decide (a = fi x) && decide (b = fj x) then frameBits (encUnary 1)
         else frameBits (encUnary 0)) else [])]
    refine List.flatMap_congr fun a _ ↦ ?_
    rw [flatMap_filter_eq]
    refine List.flatMap_congr fun b _ ↦ by
      by_cases hlt : a < b
      · simp only [hlt, decide_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        split_ifs <;> rfl
      · simp [hlt]
  · rw [flatMap_range_mul (f := fun a b ↦ if !decide (a = b) then
        (if decide (a = fi x) && decide (b = fj x) then frameBits (encUnary (fn x - fu x))
         else if decide (a = fj x) && decide (b = fi x) then frameBits (encUnary (fn x - fv x))
         else frameBits (encUnary 0)) else [])]
    refine List.flatMap_congr fun a _ ↦ ?_
    rw [flatMap_filter_eq]
    exact List.flatMap_congr fun b _ ↦ hite_branch a b (fn x - fu x) (fn x - fv x) 0
  · rw [flatMap_range_mul (f := fun a b ↦ if !decide (a = b) then
        (if decide (a = fi x) && decide (b = fj x) then frameBits (encUnary (fu x + 1))
         else if decide (a = fj x) && decide (b = fi x) then frameBits (encUnary (fv x + 1))
         else frameBits (encUnary 0)) else [])]
    refine List.flatMap_congr fun a _ ↦ ?_
    rw [flatMap_filter_eq]
    exact List.flatMap_congr fun b _ ↦ hite_branch a b (fu x + 1) (fv x + 1) 0

private lemma length_pairList_eq (m : ℕ) (p : ℕ → ℕ → Bool) :
    (pairList m p).length = ((List.range (m * m)).filter fun q ↦ p (q / m) (q % m)).length := by
  have h1 : ∀ (q : ℕ → Bool) (g : ℕ → ℕ × ℕ) (l : List ℕ),
      (l.flatMap fun x ↦ if q x then [g x] else []).length = (l.filter q).length := by
    intro q g l; induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, List.filter_cons]; cases q a <;> simp [ih]
  rw [← h1 _ (fun q ↦ (q / m, q % m))]; congr 1; symm
  rw [flatMap_range_mul (f := fun i j ↦ if p i j then [(i, j)] else []), pairList]
  refine List.flatMap_congr fun i _ ↦ ?_
  rw [List.map_eq_flatMap, flatMap_filter_eq]

/-- `cliqueToMRSS` is computable in polynomial time into the unary encoding `encUnaryMRSS`. -/
theorem computableInPolyTime_cliqueToMRSS :
    ComputableInPolyTime encodeClique encUnaryMRSS cliqueToMRSS := by
  have hG := computableInPolyTime_graph_clique
  have hm := computableInPolyTime_target_clique; have hn := computableInPolyTime_numVertices_clique
  have hbits : ComputableInPolyTime encodeClique (id : List Bool → List Bool)
      (fun x : CliqueInstance ↦ SimpleGraph.encodeFinGraph x.fst) :=
    hG.comp (computableInPolyTime_encode_raw SimpleGraph.encodeFinGraph)
  let e1 := encodeProdList encodeClique unaryUnit
  have hx1 := computableInPolyTime_fst encodeClique unaryUnit
  have hq1 := computableInPolyTime_snd encodeClique unaryUnit
  have hm1 := hx1.comp hm; have hn1 := hx1.comp hn
  have hq1_div_m := polyTime_div hq1 hm1
  have hq1_mod_m := (hq1.prodMk hm1).comp computableInPolyTime_mod_unary
  have hq1_div_n := polyTime_div hq1 hn1
  have hq1_mod_n := (hq1.prodMk hn1).comp computableInPolyTime_mod_unary
  have huLen : ComputableInPolyTime encodeClique unaryUnit (fun x ↦ (upperPairs x.snd).length) :=
    ((polyTime_mul hm hm).count_lt (polyTime_lt hq1_div_m hq1_mod_m)).of_eq fun x ↦
      (length_pairList_eq x.snd fun i j ↦ decide (i < j)).symm
  have hnLen : ComputableInPolyTime encodeClique unaryUnit (fun x ↦ (neqPairs x.snd).length) :=
    ((polyTime_mul hm hm).count_lt (polyTime_eq hq1_div_m hq1_mod_m).not).of_eq fun x ↦ by
      rw [neqPairs, length_pairList_eq]; congr 1
  have hdim : ComputableInPolyTime encodeClique unaryUnit (fun x ↦ mrssDim x.snd) :=
    polyTime_add (polyTime_add (polyTime_add hm huLen) hnLen) hnLen
  have hbud : ComputableInPolyTime encodeClique unaryUnit (fun x ↦ mrssBudget x.snd) :=
    polyTime_add hm huLen
  have htarget : ComputableInPolyTime encodeClique encUnaryVec
      (fun x ↦ cliqueTarget x.snd x.fst.fst) := by
    have h1 := computableInPolyTime_const e1 (id : List Bool → List Bool) (frameBits (encUnary 1))
    have hnil := computableInPolyTime_const e1 (id : List Bool → List Bool) []
    have ht1 := hm.build_flatMap_bool h1
    have ht2 := (polyTime_mul hm hm).build_flatMap_bool <|
      ComputableInPolyTime.ite (polyTime_lt hq1_div_m hq1_mod_m) h1 hnil
    have ht3 := (polyTime_mul hm hm).build_flatMap_bool <|
      ComputableInPolyTime.ite (polyTime_eq hq1_div_m hq1_mod_m).not
        (polyTime_frameUnary (polyTime_add hn1 (computableInPolyTime_const e1 unaryUnit 1))) hnil
    refine computableInPolyTime_of_raw
      (polyTime_list_append (polyTime_list_append (polyTime_list_append ht1 ht2) ht3) ht3)
      fun x ↦ ?_
    simp only [cliqueTarget, encList_flatMap_eq, List.flatMap_append, List.flatMap_map, upperPairs,
      neqPairs, pairList, List.flatMap_assoc, Function.comp_apply]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl ?_) ?_) ?_
    · rw [flatMap_range_mul (f := fun a b ↦ if decide (a < b) then frameBits (encUnary 1) else [])]
      refine List.flatMap_congr fun a _ ↦ ?_; rw [flatMap_filter_eq]
    all_goals
      rw [flatMap_range_mul (f := fun a b ↦
        if !decide (a = b) then frameBits (encUnary (x.fst.fst + 1)) else [])]
      refine List.flatMap_congr fun a _ ↦ ?_; rw [flatMap_filter_eq]
      exact List.flatMap_congr fun b _ ↦ by by_cases h : a = b <;> simp [h]
  have hvecs : ComputableInPolyTime encodeClique encUnaryVecList
      (fun x ↦ cliqueVectors x.fst x.snd) := by
    have hvPart := (polyTime_mul hm hn).build_flatMap_bool <|
      polyTime_frameBits_of (polyTime_vertexVec_raw hm1 hn1 hq1_div_n hq1_mod_n)
    let e2 := encodeProdList e1 unaryUnit
    have hp2 := computableInPolyTime_fst e1 unaryUnit
    have hr2 := computableInPolyTime_snd e1 unaryUnit
    have hx2 := hp2.comp hx1; have hm2 := hx2.comp hm; have hn2 := hx2.comp hn
    have hEdgeRow := (polyTime_mul hn1 hn1).build_flatMap_bool <|
      ComputableInPolyTime.ite (polyTime_list_getD (hx2.comp hbits) hr2)
        (polyTime_frameBits_of (polyTime_edgeVec_raw hm2 hn2 (hp2.comp hq1_div_m)
          (hp2.comp hq1_mod_m) (polyTime_div hr2 hn2)
          ((hr2.prodMk hn2).comp computableInPolyTime_mod_unary)))
        (computableInPolyTime_const e2 (id : List Bool → List Bool) [])
    have hePart := (polyTime_mul hm hm).build_flatMap_bool <|
      ComputableInPolyTime.ite (polyTime_lt hq1_div_m hq1_mod_m) hEdgeRow
        (computableInPolyTime_const e1 (id : List Bool → List Bool) [])
    refine computableInPolyTime_of_raw (polyTime_list_append hvPart hePart) fun x ↦ ?_
    rw [cliqueVectors, encList_flatMap_eq encUnaryVec, List.flatMap_append]
    simp only [List.flatMap_map, upperPairs, adjIndexPairs, pairList, List.flatMap_assoc,
      Function.comp_apply]
    congr 1
    · exact flatMap_range_mul x.snd x.fst.fst fun i u ↦
        frameBits (encUnaryVec (vertexVec x.snd x.fst.fst i u))
    · rw [flatMap_range_mul (f := fun a b ↦ if decide (a < b) then
        (List.range (x.fst.fst * x.fst.fst)).flatMap (fun r ↦
          if (SimpleGraph.encodeFinGraph x.fst).getD r false then
            frameBits (encUnaryVec (edgeVec x.snd x.fst.fst a b (r / x.fst.fst) (r % x.fst.fst)))
          else []) else [])]
      refine List.flatMap_congr fun a _ ↦ ?_; rw [flatMap_filter_eq]
      refine List.flatMap_congr fun b _ ↦ ?_
      by_cases hlt : a < b
      · simp only [hlt, decide_true, ↓reduceIte]
        trans (List.range (x.fst.fst * x.fst.fst)).flatMap fun r ↦
          if (SimpleGraph.encodeFinGraph x.fst).getD
              ((r / x.fst.fst) * x.fst.fst + r % x.fst.fst) false then
            frameBits (encUnaryVec (edgeVec x.snd x.fst.fst a b (r / x.fst.fst) (r % x.fst.fst)))
          else []
        · exact List.flatMap_congr fun r _ ↦ by
            rw [show r / x.fst.fst * x.fst.fst + r % x.fst.fst = r by
              rw [Nat.mul_comm]; exact Nat.div_add_mod r x.fst.fst]
        · rw [flatMap_range_mul (f := fun u v ↦
            if (SimpleGraph.encodeFinGraph x.fst).getD (u * x.fst.fst + v) false then
              frameBits (encUnaryVec (edgeVec x.snd x.fst.fst a b u v)) else [])]
          exact List.flatMap_congr fun u _ ↦ by rw [flatMap_filter_eq]
      · simp [hlt]
  have hmain := polyTime_mrss_mk_unary hdim hbud hvecs htarget
  have hc0 := polyTime_eq hm (computableInPolyTime_const encodeClique unaryUnit 0)
  have hc1 := polyTime_eq hm (computableInPolyTime_const encodeClique unaryUnit 1)
  have hcn := polyTime_eq hn (computableInPolyTime_const encodeClique unaryUnit 0)
  exact (ComputableInPolyTime.ite hc0 (computableInPolyTime_const _ _ mrssYesInstance) <|
    ComputableInPolyTime.ite hc1
      (ComputableInPolyTime.ite hcn (computableInPolyTime_const _ _ mrssNoInstance)
        (computableInPolyTime_const _ _ mrssYesInstance)) <|
    ComputableInPolyTime.ite (polyTime_le hm hn) hmain
      (computableInPolyTime_const _ _ mrssNoInstance)).of_eq fun x ↦ by simp [cliqueToMRSS]

private def frameDoubleMSS (w : List Bool) : List Bool :=
  w.flatMap (fun b ↦ [true, b]) ++ [false, false]

private lemma computableInPolyTime_frameDoubleMSS :
    ComputableInPolyTime (id : List Bool → List Bool) id frameDoubleMSS := by
  let h1 : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p : List Bool × ℕ ↦ [true, p.fst.getD p.snd false]) :=
    polyTime_list_cons (computableInPolyTime_const _ encodeBool true)
      (polyTime_list_cons (polyTime_list_getD (computableInPolyTime_fst _ _)
        (computableInPolyTime_snd _ _)) (computableInPolyTime_const _ id []))
  exact (polyTime_list_append
    ((computableInPolyTime_length (id : List Bool → List Bool)).build_flatMap_bool h1)
    (computableInPolyTime_const _ id [false, false])).of_eq fun w ↦ by
      change (List.range w.length).flatMap (fun i ↦ [true, w.getD i false]) ++ [false, false] =
        w.flatMap (fun b ↦ [true, b]) ++ [false, false]
      rw [flatMap_range_getD_pair]

private lemma frameDoubleMSS_rawDelimCount {α : Type} (f : α → List Bool) (xs : List α) :
    rawDelimCount (xs.flatMap fun x ↦ frameDoubleMSS (f x))
      ((xs.flatMap fun x ↦ frameDoubleMSS (f x)).length / 2) = xs.length ∧
    ∀ k (hk : k < xs.length),
      rawExtractBits (xs.flatMap fun x ↦ frameDoubleMSS (f x)) k = f (xs[k]'hk) := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp [ih]; omega
  have haux : ∀ (bs t : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ t).getD (2 * q) false = true ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ t).getD (2 * q + 1) false = bs.getD q false) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ t).getD (2 * bs.length + q) false = t.getD q false := by
    intro bs t; induction bs with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q; refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with
        | zero => simp
        | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  have hpair : ∀ (w r : List Bool), r.length % 2 = 0 →
      (frameDoubleMSS w ++ r).length % 2 = 0 ∧
      (frameDoubleMSS w ++ r).length / 2 = w.length + 1 + r.length / 2 ∧
      (∀ p < w.length, (frameDoubleMSS w ++ r).getD (2 * p) false = true ∧
        (frameDoubleMSS w ++ r).getD (2 * p + 1) false = w.getD p false) ∧
      (frameDoubleMSS w ++ r).getD (2 * w.length) false = false ∧
      (∀ q, (frameDoubleMSS w ++ r).getD (2 * (w.length + 1 + q)) false = r.getD (2 * q) false ∧
        (frameDoubleMSS w ++ r).getD (2 * (w.length + 1 + q) + 1) false =
          r.getD (2 * q + 1) false) := fun w r hr ↦ by
    have hl : (frameDoubleMSS w).length = 2 * w.length + 2 := by simp [frameDoubleMSS, hfm]
    refine ⟨by rw [List.length_append, hl]; omega, by rw [List.length_append, hl]; omega,
      fun p hp ↦ by
        rw [frameDoubleMSS, List.append_assoc]; exact (haux w ([false, false] ++ r) p).1 hp,
      by rw [frameDoubleMSS, List.append_assoc]; simpa using (haux w ([false, false] ++ r) 0).2,
      fun q ↦ by
        rw [frameDoubleMSS, List.append_assoc]
        exact ⟨by simpa [show 2 * (w.length + 1 + q) = 2 * w.length + (2 * q + 2) by omega] using
            (haux w ([false, false] ++ r) (2 * q + 2)).2,
          by simpa [show 2 * (w.length + 1 + q) + 1 = 2 * w.length + (2 * q + 3) by omega] using
            (haux w ([false, false] ++ r) (2 * q + 3)).2⟩⟩
  have hev : ∀ l : List α, (l.flatMap fun x ↦ frameDoubleMSS (f x)).length % 2 = 0 := fun l ↦ by
    induction l with | nil => simp | cons a l ih => rw [List.flatMap_cons]; exact (hpair _ _ ih).1
  have hdc_pref : ∀ (w r : List Bool) (p : ℕ), r.length % 2 = 0 → p ≤ w.length →
      rawDelimCount (frameDoubleMSS w ++ r) p = 0 := fun w r p hr hp ↦ by
    rw [rawDelimCount_def, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro q hq; rw [((hpair w r hr).2.2.1 q (by have := List.mem_range.mp hq; omega)).1]; simp
  have hdc_shift : ∀ (w r : List Bool) (q : ℕ), r.length % 2 = 0 →
      rawDelimCount (frameDoubleMSS w ++ r) (w.length + 1 + q) = 1 + rawDelimCount r q := by
    intro w r q hr
    rw [rawDelimCount_def, List.range_add, List.filter_append, List.length_append, List.range_succ,
      List.filter_append, List.length_append, List.filter_singleton, (hpair w r hr).2.2.2.1,
      List.filter_map]
    have h0 := hdc_pref w r w.length hr le_rfl; rw [rawDelimCount_def] at h0
    rw [h0, List.length_map]; simp only [Function.comp_def]
    rw [List.filter_congr fun j _ ↦ by rw [((hpair w r hr).2.2.2.2 j).1], rawDelimCount_def]; simp
  induction xs with
  | nil => exact ⟨by simp [rawDelimCount_def], fun k hk ↦ by simp at hk⟩
  | cons a xs ih =>
    let R := xs.flatMap fun x ↦ frameDoubleMSS (f x)
    let L := frameDoubleMSS (f a) ++ R
    have hr : R.length % 2 = 0 := hev xs
    have hp := hpair (f a) R hr
    refine ⟨by rw [List.flatMap_cons]; change rawDelimCount L (L.length / 2) = _
               rw [hp.2.1, hdc_shift _ _ _ hr, ih.1]; simp; omega, fun k hk ↦ ?_⟩
    rw [List.flatMap_cons]
    change rawExtractBits L k = _
    rw [rawExtractBits_def, hp.2.1, Nat.add_assoc, List.range_add, List.flatMap_append,
      List.flatMap_map]
    cases k with
    | zero =>
      have htail : (List.range (1 + R.length / 2)).flatMap (fun j ↦
          if L.getD (2 * ((f a).length + j)) false &&
              decide (rawDelimCount L ((f a).length + j) = 0)
          then [L.getD (2 * ((f a).length + j) + 1) false] else []) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro j _
        cases j with
        | zero => rw [Nat.add_zero, hp.2.2.2.1]; simp
        | succ j' =>
          rw [show (f a).length + (j' + 1) = (f a).length + 1 + j' by omega, hdc_shift _ _ j' hr]
          simp
      rw [htail, List.append_nil]
      trans (List.range (f a).length).flatMap fun p ↦ [(f a).getD p false]
      · refine List.flatMap_congr fun p hp' ↦ ?_
        have hlt := List.mem_range.mp hp'
        rw [(hp.2.2.1 p hlt).1, (hp.2.2.1 p hlt).2, hdc_pref _ _ p hr hlt.le]; simp
      · have h1 : ∀ l : List Bool,
            (List.range l.length).flatMap (fun p ↦ [l.getD p false]) = l := by
          intro l; induction l with
          | nil => simp
          | cons b bs ihb =>
            rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
            simpa using congrArg (b :: ·) ihb
        exact h1 (f a)
    | succ k' =>
      have hhead : (List.range (f a).length).flatMap (fun p ↦
          if L.getD (2 * p) false && decide (rawDelimCount L p = k' + 1)
          then [L.getD (2 * p + 1) false] else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro p hp'; rw [hdc_pref _ _ p hr (List.mem_range.mp hp').le]; simp
      rw [hhead, List.nil_append, Nat.add_comm 1 _, List.range_succ_eq_map, List.flatMap_cons,
        List.flatMap_map]
      have hsep : (if L.getD (2 * ((f a).length + 0)) false &&
          decide (rawDelimCount L ((f a).length + 0) = k' + 1)
          then [L.getD (2 * ((f a).length + 0) + 1) false] else []) = [] := by
        rw [Nat.add_zero, hp.2.2.2.1]; simp
      rw [hsep, List.nil_append]
      have hk' : k' < xs.length := by simpa using hk
      have hstep := ih.2 k' hk'; rw [rawExtractBits_def] at hstep
      change _ = f (xs[k']'hk'); rw [← hstep]
      refine List.flatMap_congr fun q _ ↦ ?_
      have hidx : (f a).length + (q + 1) = (f a).length + 1 + q := by omega
      rw [hidx, (hp.2.2.2.2 q).1, (hp.2.2.2.2 q).2, hdc_shift _ _ _ hr, Nat.add_comm 1 _]
      simp [R]

private lemma computableInPolyTime_unary_to_binNat :
    ComputableInPolyTime unaryUnit encodeBinaryNat id := by
  have heval : ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat evalBits :=
    computableInPolyTime_of_raw computableInPolyTime_normBits normBits_eq_encodeBinaryNat
  let step : (ℕ × ℕ) × List Bool → List Bool := fun p ↦ encodeBinaryNat (evalBits p.snd + 1)
  have hinv : ∀ n k, iterUnary step (fun _ ↦ encodeBinaryNat 0) n k = encodeBinaryNat k := by
    intro n k; induction k with
    | zero => rw [iterUnary_def]
    | succ k ih => rw [iterUnary_succ, ih]; simp [step, evalBits_encodeBinaryNat]
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    ((((computableInPolyTime_snd _ _).comp heval).prodMk
      (computableInPolyTime_const _ encodeBinaryNat 1)).comp
      computableInPolyTime_add_binNat).comp computableInPolyTime_encodeBinaryNat_raw
  have hiter := (computableInPolyTime_id unaryUnit).iterate_unary
    (computableInPolyTime_const unaryUnit (id : List Bool → List Bool) (encodeBinaryNat 0))
    hstep (Polynomial.X + Polynomial.C 1) fun x j hj ↦ by
      rw [hinv x j, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        unaryUnit_def, List.length_replicate]
      exact (length_encodeBinaryNat_le_of_lt_two_pow j (j + 1)
        (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self j)))).trans
        (Nat.add_le_add_right hj 1)
  exact computableInPolyTime_of_raw hiter fun n ↦ hinv n n

private def falseCountBefore (w : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter fun j ↦ !(w.getD j false)).length

private def unaryVecElemAt (w : List Bool) (k : ℕ) : ℕ :=
  (((List.range w.length).filter fun p ↦
    w.getD p false && decide (falseCountBefore w p = k)).length) / 2

private lemma falseCountBefore_encUnaryVec (xs : List ℕ) :
    falseCountBefore (encUnaryVec xs) (encUnaryVec xs).length = xs.length ∧
    ∀ k (hk : k < xs.length), unaryVecElemAt (encUnaryVec xs) k = xs[k]'hk := by
  have hblk : ∀ d : ℕ, frameBits (encUnary d) = List.replicate (2 * d) true ++ [false] := fun d ↦ by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [encUnary_apply, List.replicate_succ, frameBits_cons, ← encUnary_apply, ih,
        show 2 * (d + 1) = (2 * d) + 2 by omega, List.replicate_succ, List.replicate_succ]; rfl
  have hget_pre : ∀ (d : ℕ) (r : List Bool) {p : ℕ}, p < 2 * d →
      (frameBits (encUnary d) ++ r).getD p false = true := fun d r {p} hp ↦ by
    rw [hblk d, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [hp]), List.getElem?_replicate]; simp [hp]
  have hget_sep : ∀ (d : ℕ) (r : List Bool),
      (frameBits (encUnary d) ++ r).getD (2 * d) false = false := fun d r ↦ by
    rw [hblk d, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]; rfl
  have hget_post : ∀ (d : ℕ) (r : List Bool) (j : ℕ),
      (frameBits (encUnary d) ++ r).getD (2 * d + 1 + j) false = r.getD j false := fun d r j ↦ by
    have hl : (frameBits (encUnary d)).length = 2 * d + 1 := by rw [hblk d]; simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl,
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
  have hfc_pref : ∀ (d : ℕ) (r : List Bool) (p : ℕ), p ≤ 2 * d →
      falseCountBefore (frameBits (encUnary d) ++ r) p = 0 := fun d r p hp ↦ by
    rw [falseCountBefore, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro j hj; rw [hget_pre d r (by have := List.mem_range.mp hj; omega)]; simp
  have hfc_shift : ∀ (d : ℕ) (r : List Bool) (q : ℕ),
      falseCountBefore (frameBits (encUnary d) ++ r) (2 * d + 1 + q) =
        1 + falseCountBefore r q := fun d r q ↦ by
    rw [falseCountBefore, List.range_add, List.filter_append, List.length_append, List.range_succ,
      List.filter_append, List.length_append, List.filter_singleton, List.filter_map]
    have h0 := hfc_pref d r (2 * d) le_rfl; rw [falseCountBefore] at h0
    rw [h0, hget_sep, List.length_map]; simp only [Function.comp_def]
    rw [List.filter_congr fun j _ ↦ by rw [hget_post], falseCountBefore]; simp
  induction xs with
  | nil => exact ⟨by simp [falseCountBefore], fun k hk ↦ by simp at hk⟩
  | cons d xs ih =>
    let L := frameBits (encUnary d) ++ encUnaryVec xs
    have hlen : (frameBits (encUnary d)).length = 2 * d + 1 := by rw [hblk d]; simp
    refine ⟨by rw [encList_cons, List.length_append, hlen, hfc_shift, ih.1]; simp; omega,
      fun k hk ↦ ?_⟩
    rw [encList_cons, unaryVecElemAt, List.length_append, hlen, List.range_add, List.filter_append,
      List.length_append, List.filter_map, List.length_map]
    cases k with
    | zero =>
      have htail : ((List.range (encUnaryVec xs).length).filter fun j ↦
          L.getD (2 * d + 1 + j) false && decide (falseCountBefore L (2 * d + 1 + j) = 0)).length =
          0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro j _; rw [hfc_shift]; simp
      simp only [Function.comp_def]
      rw [show _ = 0 from htail, Nat.add_zero, List.range_succ, List.filter_append,
        List.length_append, List.filter_singleton, hget_sep]
      have hcongr : (List.range (2 * d)).filter (fun p ↦
          L.getD p false && decide (falseCountBefore L p = 0)) = List.range (2 * d) := by
        rw [List.filter_eq_self]; intro p hp; have hlt := List.mem_range.mp hp
        rw [hfc_pref d _ p hlt.le, hget_pre d _ hlt]; simp
      rw [hcongr]; simp
    | succ k' =>
      have hhead : ((List.range (2 * d + 1)).filter fun p ↦
          L.getD p false && decide (falseCountBefore L p = k' + 1)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro p hp; rw [hfc_pref d _ p (by have := List.mem_range.mp hp; omega)]; simp
      rw [show _ = 0 from hhead, Nat.zero_add]; simp only [Function.comp_def]
      have hcongr : (List.range (encUnaryVec xs).length).filter (fun j ↦
          L.getD (2 * d + 1 + j) false && decide (falseCountBefore L (2 * d + 1 + j) = k' + 1)) =
          (List.range (encUnaryVec xs).length).filter fun j ↦
            (encUnaryVec xs).getD j false && decide (falseCountBefore (encUnaryVec xs) j = k') :=
        List.filter_congr fun j _ ↦ by rw [hfc_shift, hget_post, Nat.add_comm 1 _]; simp
      rw [hcongr]; exact ih.2 k' (by simpa using hk)

/-- Converting an `MRSSInstance` from `encUnaryMRSS` to `encMRSS` is computable in polynomial
time. -/
theorem computableInPolyTime_unaryToBinary_mrss :
    ComputableInPolyTime encUnaryMRSS encMRSS id := by
  have hU2B : ComputableInPolyTime encUnary encNatMSS id :=
    computableInPolyTime_of_encode_eq
      (instHasCslibEncodingUnary.of_cslib.comp computableInPolyTime_unary_to_binNat) fun _ ↦ rfl
  let e := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hFC : ComputableInPolyTime e unaryUnit
      (fun p : List Bool × ℕ ↦ falseCountBefore p.fst p.snd) :=
    ((computableInPolyTime_snd (id : List Bool → List Bool) unaryUnit).count_lt
      (polyTime_list_getD ((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _))
        (computableInPolyTime_snd _ _)).not).of_eq fun _ ↦ rfl
  have hElemAt : ComputableInPolyTime e unaryUnit
      (fun p : List Bool × ℕ ↦ unaryVecElemAt p.fst p.snd) := by
    have hw := (computableInPolyTime_fst e unaryUnit).comp
      (computableInPolyTime_fst (id : List Bool → List Bool) unaryUnit)
    have hk := (computableInPolyTime_fst e unaryUnit).comp
      (computableInPolyTime_snd (id : List Bool → List Bool) unaryUnit)
    have hp := computableInPolyTime_snd e unaryUnit
    have hlen := (computableInPolyTime_fst (id : List Bool → List Bool) unaryUnit).comp
      (computableInPolyTime_length (id : List Bool → List Bool))
    exact (polyTime_div (hlen.count_lt ((polyTime_list_getD hw hp).and
      (polyTime_eq ((hw.prodMk hp).comp hFC) hk)))
      (computableInPolyTime_const e unaryUnit 2)).of_eq fun _ ↦ rfl
  let unaryVecToBinRaw : List Bool → List Bool := fun w ↦
    encodeBinaryNatList ((List.range (falseCountBefore w w.length)).map fun k ↦ unaryVecElemAt w k)
  have hVecRaw : ComputableInPolyTime (id : List Bool → List Bool) id unaryVecToBinRaw :=
    (computableInPolyTime_build_binNatList
      (((computableInPolyTime_id (id : List Bool → List Bool)).prodMk
        (computableInPolyTime_length (id : List Bool → List Bool))).comp hFC)
      (hElemAt.comp computableInPolyTime_unary_to_binNat)).comp
        computableInPolyTime_encodeBinaryNatList_raw
  have hVecRaw_eq : ∀ xs : List ℕ, unaryVecToBinRaw (encUnaryVec xs) = encBinaryVec xs := by
    intro xs; obtain ⟨hc, hx⟩ := falseCountBefore_encUnaryVec xs
    dsimp only [unaryVecToBinRaw, encBinaryVec, Function.Embedding.coeFn_mk]; congr 1
    refine List.ext_getElem (by simp [hc]) fun k hk _ ↦ by simp [hx k (by simpa [hc] using hk)]
  have hVec : ComputableInPolyTime encUnaryVec encBinaryVec id :=
    computableInPolyTime_of_encode_eq
      ((computableInPolyTime_encode_raw encUnaryVec).comp hVecRaw) fun xs ↦ (hVecRaw_eq xs).symm
  let encFramedUVL : List (List ℕ) → List Bool :=
    fun xss ↦ xss.flatMap fun xs ↦ frameDoubleMSS (encUnaryVec xs)
  let encFramedBVL : List (List ℕ) → List Bool :=
    fun xss ↦ xss.flatMap fun xs ↦ frameDoubleMSS (encBinaryVec xs)
  have hVecs : ComputableInPolyTime encUnaryVecList encBinaryVecList id := by
    have hcnt := ((computableInPolyTime_id (id : List Bool → List Bool)).prodMk
      (polyTime_div (computableInPolyTime_length (id : List Bool → List Bool))
        (computableInPolyTime_const _ unaryUnit 2))).comp computableInPolyTime_rawDelimCount
    have h1 : ComputableInPolyTime encFramedUVL encFramedBVL id :=
      computableInPolyTime_reencode_along
        (hcnt.build_flatMap_bool
          ((computableInPolyTime_rawExtractBits.comp hVecRaw).comp
            computableInPolyTime_frameDoubleMSS))
        encFramedUVL (fun _ ↦ rfl) fun xss ↦ by
          obtain ⟨hc, hx⟩ := frameDoubleMSS_rawDelimCount (fun xs ↦ encUnaryVec xs) xss
          simp only [encFramedUVL, encFramedBVL, Function.comp_apply, id_eq]; rw [hc]
          have hr : xss = (List.range xss.length).map fun k ↦ xss.getD k [] :=
            List.ext_getElem (by simp) fun k hk _ ↦ by simp [List.getD_eq_getElem?_getD, hk]
          conv_lhs => rw [hr, List.flatMap_map]
          refine List.flatMap_congr fun k hk ↦ ?_
          have hk' : k < xss.length := List.mem_range.mp hk
          rw [List.getD_eq_getElem _ _ hk', hx k hk', hVecRaw_eq]
    exact ((HasCslibEncoding.of_framedList (eList := encFramedUVL) (enc := encUnaryVec)
        fun _ ↦ rfl).of_cslib.comp h1).comp
      (HasCslibEncoding.of_framedList (eList := encFramedBVL) (enc := encBinaryVec)
        fun _ ↦ rfl).to_cslib
  have hP1 : HasCslibEncoding
      (encodeProdList encUnary (encPair encUnary (encPair encUnaryVecList encUnaryVec)))
      (encPair encUnary (encPair encUnary (encPair encUnaryVecList encUnaryVec))) := inferInstance
  have hP2 : HasCslibEncoding
      (encodeProdList encUnary (encPair encUnaryVecList encUnaryVec))
      (encPair encUnary (encPair encUnaryVecList encUnaryVec)) := inferInstance
  have hP3 : HasCslibEncoding (encodeProdList encUnaryVecList encUnaryVec)
      (encPair encUnaryVecList encUnaryVec) := inferInstance
  have hRawIn : ComputableInPolyTime encUnaryMRSS
      (encPair encUnary (encPair encUnary (encPair encUnaryVecList encUnaryVec)))
      (fun I : MRSSInstance ↦ (I.dim, I.budget, I.vectors, I.target)) :=
    computableInPolyTime_of_encode_eq (computableInPolyTime_id encUnaryMRSS) fun _ ↦ rfl
  have hrest1 := (hRawIn.comp hP1.of_cslib).comp (computableInPolyTime_snd _ _)
  have hrest2 := (hrest1.comp hP2.of_cslib).comp (computableInPolyTime_snd _ _)
  exact computableInPolyTime_of_encode_eq (polyTime_encPair_mk
    (((hRawIn.comp hP1.of_cslib).comp (computableInPolyTime_fst _ _)).comp hU2B)
    (polyTime_encPair_mk
      (((hrest1.comp hP2.of_cslib).comp (computableInPolyTime_fst _ _)).comp hU2B)
      (polyTime_encPair_mk
        (((hrest2.comp hP3.of_cslib).comp (computableInPolyTime_fst _ _)).comp hVecs)
        (((hrest2.comp hP3.of_cslib).comp (computableInPolyTime_snd _ _)).comp hVec)))) fun _ ↦ rfl

/-- `cliqueLanguage` parameterized by clique size `m` is FPT-reducible to unary `MRSS`. -/
theorem fptReducible_clique_unaryMRSS :
    FPTReducible encodeClique encUnaryMRSS Prod.snd MRSSInstance.param cliqueLanguage MRSS :=
  FPTReducible.of_polyTime computableInPolyTime_cliqueToMRSS
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 6) Computable.id) Computable.id)
      (Computable.const 2))
    cliqueToMRSS_param_le fun x ↦ (cliqueToMRSS_mem_iff x).symm

/-- **Ganian–Klute–Ordyniak Theorem (2020)**: unary `MRSS` parameterized by `dim + budget` is
`W[1]`-hard, assuming `W[1]`-hardness of `cliqueLanguage`. -/
theorem unaryMRSS_wHard (hclique : IsWHard 1 encodeClique Prod.snd cliqueLanguage) :
    IsWHard 1 encUnaryMRSS MRSSInstance.param MRSS :=
  hclique.of_fptReducible fptReducible_clique_unaryMRSS

/-- Binary `MRSS` parameterized by `dim + budget` is `W[1]`-hard, assuming `W[1]`-hardness of
`cliqueLanguage`. -/
theorem mrss_wHard (hclique : IsWHard 1 encodeClique Prod.snd cliqueLanguage) :
    IsWHard 1 encMRSS MRSSInstance.param MRSS :=
  (unaryMRSS_wHard hclique).of_fptReducible <|
    FPTReducible.of_polyTime computableInPolyTime_unaryToBinary_mrss
      Computable.id (fun _ ↦ le_rfl) (fun _ ↦ Iff.rfl)

end PaperLib.Computability
