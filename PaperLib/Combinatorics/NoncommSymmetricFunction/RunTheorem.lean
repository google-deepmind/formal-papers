module

public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import PaperLib.Combinatorics.NoncommSymmetricFunction.Ribbon
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.SplitBy
public import TauCeti.RingTheory.WordSeries.Basic
import PaperLib.Combinatorics.AlternatingPerm.Basic

/-!
# Gessel's Run Theorem and Exponential Specialization in `NSym`

Maximal non-decreasing runs and run compositions of words and permutations, the ribbon run counts
$\beta(L)$, the canonical embedding of `NSym R` into `TauCeti.WordSeries ℕ+ R`, Gessel's Run
Theorem for completed noncommutative symmetric functions, and the exponential specialization
$\Phi : \mathrm{NSym}(F) \to_F F\llbracket X \rrbracket$ yielding the power-series Run Theorem.

## Main declarations

- **Runs and run compositions of words**: `NSym.nondecreasingRuns`, `NSym.nondecreasingRuns_eq_iff`,
  `NSym.nondecreasingRuns_append_of_gt`, `NSym.nondecreasingRuns_append_of_le`,
  `NSym.runCompositionList`, `NSym.runCompositionList_append`, `NSym.runComposition`,
  `NSym.compWeight_runComposition`, `NSym.runComposition_mul`.
- **Permutation run compositions and $\beta(L)$**: `NSym.permWord`, `NSym.permRunComp`,
  `NSym.betaCount`, `NSym.betaCount_pos`, `NSym.sum_coarsenings_betaCount`.
- **Word-series embedding**: `NSym.toWordSeries`, `NSym.coeff_toWordSeries_HBasis`,
  `NSym.toWordSeries_RBasis`, `NSym.toWordSeries_injective`.
- **Completed series and Gessel's Run Theorem**: `NSym.completedHSeries`,
  `NSym.coeff_completedHSeries_eq_trunc`, `NSym.completedRSeries`,
  `NSym.coeff_completedRSeries_eq_trunc`, `NSym.completedHSeries_mul_completedRSeries_eq_one`,
  `NSym.completedRSeries_mul_completedHSeries_eq_one`.
- **Exponential specialization and Power-Series Run Theorem**: `NSym.expLift`,
  `NSym.expLift_HBasis`, `NSym.expLift_RBasis`, `NSym.egf_mul_egf_betaCount_eq_one`,
  `NSym.coeff_invOfUnit_egf_eq_sum_betaCount`.
- **Witnesses**: `NSym.runComposition_witness`, `NSym.exists_betaCount_pos`,
  `NSym.runTheorem_witness_egf`.

## References

* David Galvin, John Engbers, Clifford Smyth, *Reciprocals of thinned exponential series*,
  arXiv:2303.14057 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NSym
open Finset

/-! ### Maximal Non-Decreasing Runs and Run Compositions of Words -/

section WordRuns

/-- The list of maximal non-decreasing contiguous runs of a positive-integer word `l : List ℕ+`. -/
def nondecreasingRuns (l : List ℕ+) : List (List ℕ+) :=
  l.splitBy (fun a b ↦ decide (a ≤ b))

/-- Definitional expansion of `NSym.nondecreasingRuns`. -/
theorem nondecreasingRuns_def (l : List ℕ+) :
    nondecreasingRuns l = l.splitBy (fun a b ↦ decide (a ≤ b)) := rfl
@[simp] theorem nondecreasingRuns_nil : nondecreasingRuns [] = [] := rfl
@[simp] theorem nondecreasingRuns_singleton (a : ℕ+) : nondecreasingRuns [a] = [[a]] := by
  rw [nondecreasingRuns_def, List.splitBy_of_isChain (List.cons_ne_nil a [])]
  exact List.isChain_singleton a
@[simp] theorem flatten_nondecreasingRuns (l : List ℕ+) : (nondecreasingRuns l).flatten = l :=
  List.flatten_splitBy _ l
@[simp] theorem nil_notMem_nondecreasingRuns (l : List ℕ+) : [] ∉ nondecreasingRuns l :=
  List.nil_notMem_splitBy _ l
/-- Every run in `nondecreasingRuns l` is nonempty. -/
theorem ne_nil_of_mem_nondecreasingRuns {l m : List ℕ+} (hm : m ∈ nondecreasingRuns l) : m ≠ [] :=
  List.ne_nil_of_mem_splitBy hm
/-- Every run in `nondecreasingRuns l` is non-decreasing. -/
theorem isChain_le_of_mem_nondecreasingRuns {l m : List ℕ+} (hm : m ∈ nondecreasingRuns l) :
    m.IsChain (· ≤ ·) :=
  (List.isChain_of_mem_splitBy hm).imp fun _ _ h ↦ of_decide_eq_true h
/-- Adjacent runs in `nondecreasingRuns l` have a strict descent across their boundary. -/
theorem isChain_gt_nondecreasingRuns (l : List ℕ+) :
    (nondecreasingRuns l).IsChain fun r₁ r₂ ↦ ∃ h₁ h₂, r₂.head h₂ < r₁.getLast h₁ :=
  (List.isChain_getLast_head_splitBy (fun a b : ℕ+ ↦ decide (a ≤ b)) l).imp
    fun _ _ ⟨h₁, h₂, hf⟩ ↦ ⟨h₁, h₂, not_le.mp (of_decide_eq_false hf)⟩

/-- Uniqueness characterization of `nondecreasingRuns l` as the partition of `l` into nonempty
non-decreasing blocks separated by strict descents. -/
theorem nondecreasingRuns_eq_iff {l : List ℕ+} {rs : List (List ℕ+)} :
    nondecreasingRuns l = rs ↔
      l = rs.flatten ∧ [] ∉ rs ∧ (∀ m ∈ rs, m.IsChain (· ≤ ·)) ∧
        rs.IsChain (fun r₁ r₂ ↦ ∃ h₁ h₂, r₂.head h₂ < r₁.getLast h₁) := by
  rw [nondecreasingRuns_def, List.splitBy_eq_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr
    (forall₂_congr fun _ _ ↦ List.IsChain.iff fun _ _ ↦ decide_eq_true_iff) ?_
  refine List.IsChain.iff fun _ _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ ?_
  rw [decide_eq_false_iff_not, not_le]

/-- A nonempty word is non-decreasing if and only if `nondecreasingRuns l = [l]`. -/
theorem nondecreasingRuns_eq_singleton_iff {l : List ℕ+} (hl : l ≠ []) :
    nondecreasingRuns l = [l] ↔ l.IsChain (· ≤ ·) := by rw [nondecreasingRuns_eq_iff]; simp [hl]
@[simp] theorem nondecreasingRuns_eq_nil_iff {l : List ℕ+} : nondecreasingRuns l = [] ↔ l = [] :=
  List.splitBy_eq_nil
/-- If `l ≠ []`, then `nondecreasingRuns l ≠ []`. -/
theorem nondecreasingRuns_ne_nil {l : List ℕ+} (hl : l ≠ []) : nondecreasingRuns l ≠ [] :=
  nondecreasingRuns_eq_nil_iff.not.mpr hl

/-- Splitting `nondecreasingRuns (l₁ ++ l₂)` across a strict descent boundary. -/
theorem nondecreasingRuns_append_of_gt {l₁ l₂ : List ℕ+}
    (hgt : ∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, y < x) :
    nondecreasingRuns (l₁ ++ l₂) = nondecreasingRuns l₁ ++ nondecreasingRuns l₂ := by
  rw [nondecreasingRuns_def, nondecreasingRuns_def, nondecreasingRuns_def, List.splitBy_append]
  exact fun x hx y hy ↦ decide_eq_false (not_le.mpr (hgt x hx y hy))

/-- Merging the boundary runs of `nondecreasingRuns (l₁ ++ l₂)` across a non-descent boundary. -/
theorem nondecreasingRuns_append_of_le {l₁ l₂ : List ℕ+} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (hle : l₁.getLast h₁ ≤ l₂.head h₂) :
    nondecreasingRuns (l₁ ++ l₂) =
      (nondecreasingRuns l₁).dropLast ++
        [((nondecreasingRuns l₁).getLast (nondecreasingRuns_ne_nil h₁) ++
          (nondecreasingRuns l₂).head (nondecreasingRuns_ne_nil h₂))] ++
        (nondecreasingRuns l₂).tail := by
  have hrs₁ : nondecreasingRuns l₁ ≠ [] := nondecreasingRuns_ne_nil h₁
  have hrs₂ : nondecreasingRuns l₂ ≠ [] := nondecreasingRuns_ne_nil h₂
  let A := (nondecreasingRuns l₁).getLast hrs₁
  let B := (nondecreasingRuns l₂).head hrs₂
  have hA_mem : A ∈ nondecreasingRuns l₁ := List.getLast_mem hrs₁
  have hB_mem : B ∈ nondecreasingRuns l₂ := List.head_mem hrs₂
  have hA_ne : A ≠ [] := ne_nil_of_mem_nondecreasingRuns hA_mem
  have hB_ne : B ≠ [] := ne_nil_of_mem_nondecreasingRuns hB_mem
  have hAB_ne : A ++ B ≠ [] := List.append_ne_nil_of_left_ne_nil hA_ne B
  have hrs₁_eq : nondecreasingRuns l₁ = (nondecreasingRuns l₁).dropLast ++ [A] :=
    (List.dropLast_append_getLast hrs₁).symm
  have hrs₂_eq : nondecreasingRuns l₂ = B :: (nondecreasingRuns l₂).tail :=
    (List.cons_head_tail hrs₂).symm
  have hAB_chain : (A ++ B).IsChain (· ≤ ·) := by
    refine (isChain_le_of_mem_nondecreasingRuns hA_mem).append
      (isChain_le_of_mem_nondecreasingRuns hB_mem) fun x hx y hy ↦ ?_
    rw [List.getLast?_eq_some_getLast hA_ne, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_eq_some_head hB_ne, Option.mem_def, Option.some.injEq] at hy
    subst hx hy
    have hAl : A.getLast hA_ne = l₁.getLast h₁ := List.getLast_getLast_splitBy _ h₁
    have hBh : B.head hB_ne = l₂.head h₂ := List.head_head_splitBy _ h₂
    rwa [hAl, hBh]
  change nondecreasingRuns (l₁ ++ l₂) =
    (nondecreasingRuns l₁).dropLast ++ [A ++ B] ++ (nondecreasingRuns l₂).tail
  rw [nondecreasingRuns_eq_iff]
  refine ⟨?_, fun hm ↦ ?_, fun m hm ↦ ?_, ?_⟩
  · have hf₁ : l₁ = ((nondecreasingRuns l₁).dropLast ++ [A]).flatten :=
      hrs₁_eq ▸ (flatten_nondecreasingRuns l₁).symm
    have hf₂ : l₂ = (B :: (nondecreasingRuns l₂).tail).flatten :=
      hrs₂_eq ▸ (flatten_nondecreasingRuns l₂).symm
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
      at hf₁ hf₂ ⊢
    conv_lhs => rw [hf₁, hf₂]
    simp [List.append_assoc]
  · simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with ((hm | hm) | hm)
    · exact nil_notMem_nondecreasingRuns l₁ (List.mem_of_mem_dropLast hm)
    · exact hAB_ne hm.symm
    · exact nil_notMem_nondecreasingRuns l₂ (List.mem_of_mem_tail hm)
  · simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with ((hm | rfl) | hm)
    · exact isChain_le_of_mem_nondecreasingRuns (List.mem_of_mem_dropLast hm)
    · exact hAB_chain
    · exact isChain_le_of_mem_nondecreasingRuns (List.mem_of_mem_tail hm)
  · have hc₁ := isChain_gt_nondecreasingRuns l₁; rw [hrs₁_eq] at hc₁
    have hc₂ := isChain_gt_nondecreasingRuns l₂; rw [hrs₂_eq] at hc₂
    have hleft : ((nondecreasingRuns l₁).dropLast ++ [A ++ B]).IsChain
        (fun r₁ r₂ ↦ ∃ h₁ h₂, r₂.head h₂ < r₁.getLast h₁) := by
      rw [List.isChain_append] at hc₁ ⊢
      refine ⟨hc₁.1, List.isChain_singleton _, fun x hx y hy ↦ ?_⟩
      rw [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy; subst hy
      rcases hc₁.2.2 x hx A (by simp) with ⟨hx_ne, _, hlt⟩
      exact ⟨hx_ne, hAB_ne, by rwa [List.head_append_of_ne_nil hA_ne]⟩
    rw [List.isChain_append]
    refine ⟨hleft, hc₂.tail, fun x hx y hy ↦ ?_⟩
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ []), List.getLast?_singleton,
      Option.mem_def, Option.some.injEq] at hx; subst hx
    rcases (List.isChain_cons.mp hc₂).1 y hy with ⟨_, hy_ne, hlt⟩
    exact ⟨hAB_ne, hy_ne, by rwa [List.getLast_append_of_ne_nil _ hB_ne]⟩

/-- The strong composition of run lengths of a positive-integer list `l : List ℕ+`. -/
def runCompositionList (l : List ℕ+) : List ℕ+ :=
  (nondecreasingRuns l).attach.map fun ⟨r, hr⟩ ↦
    Nat.toPNat r.length (List.length_pos_of_ne_nil (ne_nil_of_mem_nondecreasingRuns hr))
/-- Definitional expansion of `NSym.runCompositionList`. -/
theorem runCompositionList_def (l : List ℕ+) :
    runCompositionList l =
      (nondecreasingRuns l).attach.map fun ⟨r, hr⟩ ↦
        Nat.toPNat r.length (List.length_pos_of_ne_nil (ne_nil_of_mem_nondecreasingRuns hr)) := rfl
/-- Coercing `runCompositionList l` to `List ℕ` gives the lengths of `nondecreasingRuns l`. -/
theorem map_val_runCompositionList (l : List ℕ+) :
    (runCompositionList l).map PNat.val = (nondecreasingRuns l).map List.length := by
  rw [runCompositionList_def, List.map_map, List.map_attach_eq_pmap]; exact List.pmap_eq_map _
@[simp] theorem runCompositionList_nil : runCompositionList [] = [] := rfl
@[simp] theorem runCompositionList_singleton (a : ℕ+) : runCompositionList [a] = [1] := by
  apply List.map_injective_iff.mpr PNat.coe_injective
  rw [map_val_runCompositionList, nondecreasingRuns_singleton]; rfl
/-- The weight of `runCompositionList l` equals the length of `l`. -/
@[simp] theorem compWeight_runCompositionList (l : List ℕ+) :
    compWeight (runCompositionList l) = l.length := by
  rw [compWeight_def, map_val_runCompositionList, ← List.length_flatten, flatten_nondecreasingRuns]

/-- A nonempty list `l : List ℕ+` is non-decreasing implies `runCompositionList l = [|l|]`. -/
theorem runCompositionList_eq_of_isChain {l : List ℕ+} (hl : l ≠ []) (hc : l.IsChain (· ≤ ·)) :
    runCompositionList l = [Nat.toPNat l.length (List.length_pos_of_ne_nil hl)] := by
  apply List.map_injective_iff.mpr PNat.coe_injective
  rw [map_val_runCompositionList, (nondecreasingRuns_eq_singleton_iff hl).mpr hc]; rfl

private lemma nearConcat_eq_dropLast_append_head_tail {α β : List ℕ+} (hα : α ≠ []) (hβ : β ≠ []) :
    nearConcat α β = α.dropLast ++ [α.getLast hα + β.head hβ] ++ β.tail := by
  induction α with
  | nil => exact absurd rfl hα
  | cons a t ih =>
    cases t with
    | nil => cases β with | nil => exact absurd rfl hβ | cons b u => rfl
    | cons c u =>
      have hcu : c :: u ≠ [] := List.cons_ne_nil c u
      change a :: nearConcat (c :: u) β = _
      rw [ih hcu, List.dropLast_cons_of_ne_nil hcu, List.getLast_cons hcu]
      simp [List.cons_append]

/-- Run composition of `l₁ ++ l₂`: near-concatenates when `l₁.getLast ≤ l₂.head` and concatenates
when `l₁.getLast > l₂.head`. -/
theorem runCompositionList_append (l₁ l₂ : List ℕ+) :
    runCompositionList (l₁ ++ l₂) =
      if h₁ : l₁ = [] then runCompositionList l₂
      else if h₂ : l₂ = [] then runCompositionList l₁
      else if l₁.getLast h₁ ≤ l₂.head h₂ then
        nearConcat (runCompositionList l₁) (runCompositionList l₂)
      else runCompositionList l₁ ++ runCompositionList l₂ := by
  by_cases h₁ : l₁ = []
  · subst h₁; simp
  by_cases h₂ : l₂ = []
  · subst h₂; simp [h₁]
  simp only [h₁, h₂, ↓reduceDIte]
  apply List.map_injective_iff.mpr PNat.coe_injective
  by_cases hle : l₁.getLast h₁ ≤ l₂.head h₂
  · rw [ite_eq_left hle, map_val_runCompositionList, nondecreasingRuns_append_of_le h₁ h₂ hle]
    have hr₁ : runCompositionList l₁ ≠ [] := fun h ↦
      (List.length_pos_of_ne_nil h₁).ne' (by simpa using congrArg compWeight h)
    have hr₂ : runCompositionList l₂ ≠ [] := fun h ↦
      (List.length_pos_of_ne_nil h₂).ne' (by simpa using congrArg compWeight h)
    rw [nearConcat_eq_dropLast_append_head_tail hr₁ hr₂]
    have hm₁ := map_val_runCompositionList l₁
    have hm₂ := map_val_runCompositionList l₂
    have hns₁ : nondecreasingRuns l₁ ≠ [] := nondecreasingRuns_ne_nil h₁
    have hns₂ : nondecreasingRuns l₂ ≠ [] := nondecreasingRuns_ne_nil h₂
    simp only [List.map_append, List.map_singleton, List.length_append, PNat.add_coe]
    have hd₁ : (runCompositionList l₁).dropLast.map PNat.val =
        ((nondecreasingRuns l₁).dropLast).map List.length := by
      rw [List.map_dropLast, hm₁, ← List.map_dropLast]
    have ht₂ : (runCompositionList l₂).tail.map PNat.val =
        ((nondecreasingRuns l₂).tail).map List.length := by
      rw [List.map_tail, hm₂, ← List.map_tail]
    have hm₁_ne : (runCompositionList l₁).map PNat.val ≠ [] := by simp [hr₁]
    have hm₂_ne : (runCompositionList l₂).map PNat.val ≠ [] := by simp [hr₂]
    have hl₁_last : ((runCompositionList l₁).getLast hr₁).val =
        ((nondecreasingRuns l₁).getLast hns₁).length := by
      rw [← List.getLast_map (f := PNat.val) hm₁_ne]
      have hsub : ((runCompositionList l₁).map PNat.val).getLast hm₁_ne =
          ((nondecreasingRuns l₁).map List.length).getLast (by simp [hns₁]) := by congr 1
      rw [hsub, List.getLast_map]
    have hl₂_head : ((runCompositionList l₂).head hr₂).val =
        ((nondecreasingRuns l₂).head hns₂).length := by
      rw [← List.head_map (f := PNat.val) hm₂_ne]
      have hsub : ((runCompositionList l₂).map PNat.val).head hm₂_ne =
          ((nondecreasingRuns l₂).map List.length).head (by simp [hns₂]) := by congr 1
      rw [hsub, List.head_map]
    rw [hd₁, ht₂, hl₁_last, hl₂_head]
  · rw [ite_eq_right hle, List.map_append, map_val_runCompositionList, map_val_runCompositionList,
      map_val_runCompositionList, nondecreasingRuns_append_of_gt, List.map_append]
    intro x hx y hy
    rw [List.getLast?_eq_some_getLast h₁, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_eq_some_head h₂, Option.mem_def, Option.some.injEq] at hy
    subst hx hy; exact not_le.mp hle

/-- The strong composition of maximal non-decreasing run lengths of a word `w : FreeMonoid ℕ+`. -/
def runComposition (w : FreeMonoid ℕ+) : List ℕ+ := runCompositionList w.toList
/-- Definitional expansion of `NSym.runComposition`. -/
theorem runComposition_def (w : FreeMonoid ℕ+) : runComposition w = runCompositionList w.toList :=
  rfl
@[simp] theorem runComposition_one : runComposition (1 : FreeMonoid ℕ+) = [] := rfl
@[simp] theorem runComposition_of (a : ℕ+) : runComposition (FreeMonoid.of a) = [1] :=
  runCompositionList_singleton a
@[simp] theorem runComposition_ofList (l : List ℕ+) :
    runComposition (FreeMonoid.ofList l) = runCompositionList l := rfl
/-- The weight of `runComposition w` equals the word length `w.toList.length`. -/
@[simp] theorem compWeight_runComposition (w : FreeMonoid ℕ+) :
    compWeight (runComposition w) = w.toList.length := compWeight_runCompositionList w.toList
/-- Multiplicative boundary behavior of `runComposition (u * v)` on `FreeMonoid ℕ+`. -/
theorem runComposition_mul (u v : FreeMonoid ℕ+) :
    runComposition (u * v) =
      if hu : u.toList = [] then runComposition v
      else if hv : v.toList = [] then runComposition u
      else if u.toList.getLast hu ≤ v.toList.head hv then
        nearConcat (runComposition u) (runComposition v)
      else runComposition u ++ runComposition v :=
  runCompositionList_append u.toList v.toList

end WordRuns

/-! ### Permutation Run Compositions and the $\beta(L)$ Count -/

section PermRunComp

/-- Convert a permutation `σ : Equiv.Perm (Fin n)` to its positive-integer word
`(σ 0 + 1, …, σ (n - 1) + 1)`. -/
def permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ+ :=
  List.ofFn fun i : Fin n ↦ Nat.toPNat ((σ i).val + 1) (Nat.succ_pos _)
/-- Definitional expansion of `NSym.permWord`. -/
theorem permWord_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permWord σ = List.ofFn (fun i : Fin n ↦ Nat.toPNat ((σ i).val + 1) (Nat.succ_pos _)) := rfl
@[simp] theorem length_permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) : (permWord σ).length = n := by
  rw [permWord_def, List.length_ofFn]
@[simp] theorem getElem_permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ)
    (hi : i < (permWord σ).length) :
    (permWord σ)[i] = Nat.toPNat ((σ ⟨i, by simpa using hi⟩).val + 1) (Nat.succ_pos _) := by
  simp only [permWord_def, List.getElem_ofFn]
@[simp] theorem permWord_zero (σ : Equiv.Perm (Fin 0)) : permWord σ = [] := rfl
/-- The run composition `L(σ) ∈ List ℕ+` of a permutation `σ : Equiv.Perm (Fin n)`. -/
def permRunComp {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ+ := runCompositionList (permWord σ)
/-- Definitional expansion of `NSym.permRunComp`. -/
theorem permRunComp_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permRunComp σ = runCompositionList (permWord σ) := rfl
@[simp] theorem permRunComp_zero (σ : Equiv.Perm (Fin 0)) : permRunComp σ = [] := rfl
/-- For every `σ : Equiv.Perm (Fin n)`, the weight of `permRunComp σ` is `n`. -/
@[simp] theorem compWeight_permRunComp {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    compWeight (permRunComp σ) = n := by
  rw [permRunComp_def, compWeight_runCompositionList, length_permWord]
/-- The ribbon / run count $\beta(L)$: the number of permutations of `Fin (compWeight L)` whose
run composition equals `L`. -/
def betaCount (L : List ℕ+) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin (compWeight L)) ↦ permRunComp σ = L).card
/-- Definitional expansion of `NSym.betaCount`. -/
theorem betaCount_def (L : List ℕ+) :
    betaCount L =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (compWeight L)) ↦ permRunComp σ = L).card := rfl
@[simp] theorem betaCount_nil : betaCount [] = 1 := by rw [betaCount_def, compWeight_nil]; decide

private lemma val_toPNat_le_iff {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    Nat.toPNat x hx ≤ Nat.toPNat y hy ↔ x ≤ y := by
  rw [← PNat.coe_le_coe, Nat.toPNat, Nat.toPNat, PNat.mk_coe, PNat.mk_coe]

private lemma perm_eq_one_of_isChain {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hc : (permWord σ).IsChain (· ≤ ·)) : σ = 1 := by
  cases n with
  | zero => ext x; exact x.elim0
  | succ n =>
    have hmono : StrictMono (fun i : Fin (n + 1) ↦ σ i) := by
      refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
      rw [List.isChain_iff_getElem] at hc
      have hle := hc i.val (by rw [length_permWord]; exact i.succ.isLt)
      rw [getElem_permWord, getElem_permWord, val_toPNat_le_iff] at hle
      exact lt_of_le_of_ne (Fin.le_def.mpr (Nat.le_of_succ_le_succ hle)) fun heq ↦
        Fin.castSucc_lt_succ.ne (σ.injective heq)
    have hid : (fun i : Fin (n + 1) ↦ σ i) = id := hmono.eq_id
    ext x; exact congrArg Fin.val (congrFun hid x)

private lemma isChain_of_runCompositionList_eq_singleton {l : List ℕ+} {a : ℕ+}
    (h : runCompositionList l = [a]) : l.IsChain (· ≤ ·) := by
  have hne : l ≠ [] := by intro h0; subst h0; simp at h
  have hlen : (nondecreasingRuns l).map List.length = [a.val] := by
    rw [← map_val_runCompositionList, h]; rfl
  have hrs : nondecreasingRuns l = [l] := by
    rcases hr : nondecreasingRuns l with _ | ⟨r, _ | ⟨r₂, tl⟩⟩
    · rw [hr] at hlen; simp at hlen
    · have hf := flatten_nondecreasingRuns l
      rw [hr, List.flatten_singleton] at hf; rw [hf]
    · rw [hr] at hlen; simp at hlen
  exact (nondecreasingRuns_eq_singleton_iff hne).mp hrs
@[simp] theorem betaCount_singleton (a : ℕ+) : betaCount [a] = 1 := by
  have hw : compWeight [a] = a.val := compWeight_singleton a
  have h1 : permRunComp (1 : Equiv.Perm (Fin (compWeight [a]))) = [a] := by
    rw [permRunComp_def]
    have hne : permWord (1 : Equiv.Perm (Fin (compWeight [a]))) ≠ [] := fun h ↦ by
      have := congrArg List.length h; rw [length_permWord, List.length_nil, hw] at this
      exact a.pos.ne' this
    have hc : (permWord (1 : Equiv.Perm (Fin (compWeight [a])))).IsChain (· ≤ ·) := by
      rw [List.isChain_iff_getElem]; intro i hi
      rw [getElem_permWord, getElem_permWord, val_toPNat_le_iff]
      simp only [Equiv.Perm.coe_one, id_eq]; omega
    rw [runCompositionList_eq_of_isChain hne hc]
    exact congrArg List.singleton (PNat.eq (by rw [Nat.toPNat, PNat.mk_coe, length_permWord, hw]))
  have hset : (Finset.univ.filter fun σ : Equiv.Perm (Fin (compWeight [a])) ↦ permRunComp σ = [a]) =
      {1} := by
    ext σ; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun hσ ↦ perm_eq_one_of_isChain (isChain_of_runCompositionList_eq_singleton hσ),
      fun h ↦ h ▸ h1⟩
  rw [betaCount_def, hset, card_singleton]

private def blockWitnessWord : List ℕ+ → List ℕ+
  | [] => []
  | a :: L => (List.range a.val).map (fun j ↦ Nat.toPNat (compWeight L + 1 + j) (by omega)) ++
      blockWitnessWord L
private lemma length_blockWitnessWord : ∀ L : List ℕ+, (blockWitnessWord L).length = compWeight L
  | [] => rfl
  | a :: L => by rw [blockWitnessWord, List.length_append, List.length_map, List.length_range,
      length_blockWitnessWord L, compWeight_cons]
private lemma mem_blockWitnessWord : ∀ (L : List ℕ+) (x : ℕ+),
    x ∈ blockWitnessWord L ↔ x.val ≤ compWeight L
  | [], x => by simp [blockWitnessWord]
  | a :: L, x => by
    rw [blockWitnessWord, List.mem_append, List.mem_map, compWeight_cons]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro (⟨j, hj, rfl⟩ | hx)
      · have := List.mem_range.mp hj; rw [Nat.toPNat, PNat.mk_coe]; omega
      · have := (mem_blockWitnessWord L x).mp hx; omega
    · by_cases hxl : x.val ≤ compWeight L
      · exact Or.inr ((mem_blockWitnessWord L x).mpr hxl)
      · exact Or.inl ⟨x.val - (compWeight L + 1), List.mem_range.mpr (by omega),
          PNat.eq (by rw [Nat.toPNat, PNat.mk_coe]; omega)⟩
private lemma nodup_blockWitnessWord : ∀ L : List ℕ+, (blockWitnessWord L).Nodup
  | [] => by simp [blockWitnessWord]
  | a :: L => by
    rw [blockWitnessWord, List.nodup_append]
    refine ⟨List.Nodup.map (fun j₁ j₂ h ↦ by
        have := congrArg PNat.val h; rw [Nat.toPNat, Nat.toPNat, PNat.mk_coe, PNat.mk_coe] at this
        omega) List.nodup_range, nodup_blockWitnessWord L, fun x hx y hy hxy ↦ ?_⟩
    rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
    have hy' := (mem_blockWitnessWord L y).mp hy
    have heq := congrArg PNat.val hxy; rw [Nat.toPNat, PNat.mk_coe] at heq; omega
private lemma runCompositionList_blockWitnessWord : ∀ L : List ℕ+,
    runCompositionList (blockWitnessWord L) = L
  | [] => rfl
  | a :: L => by
    let seg := (List.range a.val).map (fun j ↦ Nat.toPNat (compWeight L + 1 + j) (by omega))
    have hseg_len : seg.length = a.val := by rw [List.length_map, List.length_range]
    have hseg_ne : seg ≠ [] := fun h ↦ a.pos.ne' (by simpa [hseg_len] using congrArg List.length h)
    have hseg_chain : seg.IsChain (· ≤ ·) := by
      rw [List.isChain_iff_getElem]; intro i hi
      have hi' : i + 1 < a.val := by rwa [hseg_len] at hi
      rw [show seg[i]'(by omega) = Nat.toPNat (compWeight L + 1 + i) (by omega) by simp [seg],
        show seg[i + 1]'hi = Nat.toPNat (compWeight L + 1 + (i + 1)) (by omega) by simp [seg],
        val_toPNat_le_iff]; omega
    have hseg_rc : runCompositionList seg = [a] := by
      rw [runCompositionList_eq_of_isChain hseg_ne hseg_chain]
      congr 1; apply PNat.eq; rw [Nat.toPNat, PNat.mk_coe, hseg_len]
    rw [blockWitnessWord]; change runCompositionList (seg ++ blockWitnessWord L) = a :: L
    cases hL : blockWitnessWord L with
    | nil =>
      have hLw : L = [] := compWeight_eq_zero_iff.mp (by
        have := length_blockWitnessWord L; rwa [hL, List.length_nil, eq_comm] at this)
      subst hLw; simpa using hseg_rc
    | cons y ys =>
      have hy_le := (mem_blockWitnessWord L y).mp (by rw [hL]; exact List.mem_cons_self)
      rcases List.mem_map.mp (List.getLast_mem hseg_ne) with ⟨j, _, hj_eq⟩
      have hgt : (y :: ys).head (List.cons_ne_nil y ys) < seg.getLast hseg_ne := by
        change y < seg.getLast hseg_ne
        rw [← hj_eq, ← PNat.coe_lt_coe, Nat.toPNat, PNat.mk_coe]; omega
      rw [runCompositionList_append, dite_eq_right hseg_ne, dite_eq_right (List.cons_ne_nil y ys),
        ite_eq_right (not_le.mpr hgt), hseg_rc, ← hL, runCompositionList_blockWitnessWord L,
        List.singleton_append]

/-- Every strong composition `L` is the run composition of at least one permutation of
`Fin (compWeight L)`, so `0 < betaCount L`. -/
theorem betaCount_pos (L : List ℕ+) : 0 < betaCount L := by
  let w := blockWitnessWord L
  have hw_len : w.length = compWeight L := length_blockWitnessWord L
  let f : Fin (compWeight L) → Fin (compWeight L) := fun i ↦
    ⟨(w[i.val]'(by rw [hw_len]; exact i.isLt)).val - 1, by
      have hm := (mem_blockWitnessWord L (w[i.val]'(by rw [hw_len]; exact i.isLt))).mp
        (List.getElem_mem _)
      have hp := (w[i.val]'(by rw [hw_len]; exact i.isLt)).pos; omega⟩
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
    have hval := congrArg Fin.val h; dsimp [f] at hval
    have hp₁ := (w[i₁.val]'(by rw [hw_len]; exact i₁.isLt)).pos
    have hp₂ := (w[i₂.val]'(by rw [hw_len]; exact i₂.isLt)).pos
    have helem : w[i₁.val]'(by rw [hw_len]; exact i₁.isLt) =
        w[i₂.val]'(by rw [hw_len]; exact i₂.isLt) := PNat.eq (by omega)
    exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_blockWitnessWord L)).mp helem)
  let σ : Equiv.Perm (Fin (compWeight L)) :=
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hpw : permWord σ = w := by
    refine List.ext_getElem (by rw [length_permWord, hw_len]) fun i hi₁ hi₂ ↦ ?_
    rw [getElem_permWord]; apply PNat.eq; rw [Nat.toPNat, PNat.mk_coe]
    change (f ⟨i, _⟩).val + 1 = w[i].val; dsimp [f]
    have hp := w[i].pos; omega
  rw [betaCount_def, card_pos]
  exact ⟨σ, mem_filter.mpr ⟨mem_univ σ, by
    rw [permRunComp_def, hpw]; exact runCompositionList_blockWitnessWord L⟩⟩

private lemma repr_basisR_apply (b M : List ℕ+) :
    ((basisR ℤ).repr (RBasis b) : List ℕ+ →₀ ℤ) M = if b = M then 1 else 0 := by
  classical
  rw [← basisR_apply, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

private lemma repr_basisR_sum {ι : Type*} (s : Finset ι) (f : ι → NSym ℤ) (M : List ℕ+) :
    ((basisR ℤ).repr (∑ x ∈ s, f x) : List ℕ+ →₀ ℤ) M =
      ∑ x ∈ s, ((basisR ℤ).repr (f x) : List ℕ+ →₀ ℤ) M := by simp

private lemma repr_basisR_HBasis (L M : List ℕ+) :
    ((basisR ℤ).repr (HBasis L) : List ℕ+ →₀ ℤ) M = if M ∈ coarsenings L then 1 else 0 := by
  classical
  rw [HBasis_eq_sum_coarsenings_RBasis (R := ℤ) L, repr_basisR_sum]
  simp_rw [repr_basisR_apply]
  by_cases hM : M ∈ coarsenings L
  · rw [ite_eq_left hM, sum_eq_single M (fun _ _ hne ↦ ite_eq_right hne)
      (fun h ↦ absurd hM h), ite_eq_left rfl]
  · rw [ite_eq_right hM]
    exact sum_eq_zero fun N hN ↦ ite_eq_right fun hNM : N = M ↦ hM (hNM ▸ hN)

private lemma coarsens_singleton_iff {a : ℕ+} {M : List ℕ+} : Coarsens [a] M ↔ M = [a] := by
  refine ⟨fun ⟨S, hS⟩ ↦ ?_, fun h ↦ h ▸ coarsens_refl [a]⟩
  rw [← hS, show S = ∅ by ext i; exact i.elim0, coarsenComp_empty]

private lemma coarsens_cons_iff {a : ℕ+} {L M : List ℕ+} (hL : L ≠ []) :
    Coarsens (a :: L) M ↔ ∃ N, Coarsens L N ∧ (M = a :: N ∨ M = nearConcat [a] N) := by
  classical
  have hid : (HBasis (a :: L) : NSym ℤ) =
      ∑ N ∈ coarsenings L, (RBasis (a :: N) + RBasis (nearConcat [a] N)) := by
    rw [HBasis_cons, ← RBasis_singleton, HBasis_eq_sum_coarsenings_RBasis (R := ℤ) L, mul_sum]
    refine sum_congr rfl fun N hN ↦ ?_
    have hN_ne : N ≠ [] := fun h0 ↦ by
      rcases mem_coarsenings_iff.mp hN with ⟨S, hS⟩
      have hw := (compWeight_coarsenComp L S).symm
      rw [hS, h0, compWeight_nil, compWeight_eq_zero_iff] at hw; exact hL hw
    rw [RBasis_mul (List.cons_ne_nil a []) hN_ne, List.singleton_append]
  have hrepr := congrArg (fun f : NSym ℤ ↦ ((basisR ℤ).repr f : List ℕ+ →₀ ℤ) M) hid
  rw [repr_basisR_HBasis, repr_basisR_sum] at hrepr
  simp_rw [map_add, FunLike.coe_add, Pi.add_apply, repr_basisR_apply] at hrepr
  constructor
  · intro hM; rw [ite_eq_left (mem_coarsenings_iff.mpr hM)] at hrepr
    by_contra hnot; push Not at hnot
    have hzero : (∑ x ∈ coarsenings L,
        ((if a :: x = M then (1 : ℤ) else 0) + (if nearConcat [a] x = M then 1 else 0))) = 0 :=
      sum_eq_zero fun N hN ↦ by
        obtain ⟨h1, h2⟩ := hnot N (mem_coarsenings_iff.mp hN)
        rw [ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2), add_zero]
    omega
  · rintro ⟨N, hN, hMN⟩; by_contra hnot
    rw [ite_eq_right (mt mem_coarsenings_iff.mp hnot)] at hrepr
    have hnonneg : ∀ x ∈ coarsenings L,
        (0 : ℤ) ≤ (if a :: x = M then 1 else 0) + (if nearConcat [a] x = M then 1 else 0) :=
      fun _ _ ↦ add_nonneg (by split_ifs <;> omega) (by split_ifs <;> omega)
    have hpos : (0 : ℤ) < (if a :: N = M then 1 else 0) +
        (if nearConcat [a] N = M then 1 else 0) := by
      rcases hMN with h1 | h2 <;> [rw [ite_eq_left h1.symm]; rw [ite_eq_left h2.symm]] <;>
        split_ifs <;> omega
    have := sum_pos' hnonneg ⟨N, mem_coarsenings_iff.mpr hN, hpos⟩; omega

private def AllBlocksChain : List ℕ+ → List ℕ+ → Prop
  | [], _ => True
  | a :: L, l => (l.take a.val).IsChain (· ≤ ·) ∧ AllBlocksChain L (l.drop a.val)

private instance instDecidableAllBlocksChain :
    ∀ (L l : List ℕ+), Decidable (AllBlocksChain L l)
  | [], _ => isTrue trivial
  | a :: L, l =>
    let _ := instDecidableAllBlocksChain L (l.drop a.val)
    inferInstanceAs (Decidable ((l.take a.val).IsChain (· ≤ ·) ∧ _))

private lemma allBlocksChain_iff_coarsens (L : List ℕ+) :
    ∀ (l : List ℕ+), l.length = compWeight L →
      (AllBlocksChain L l ↔ Coarsens L (runCompositionList l)) := by
  induction L with
  | nil =>
    intro l hl
    have hnil : l = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    subst hnil; simp [AllBlocksChain, coarsens_refl]
  | cons a L ih =>
    intro l hl
    have hlen_ge : a.val ≤ l.length := by rw [hl, compWeight_cons]; omega
    let l₁ := l.take a.val; let l₂ := l.drop a.val
    have hl_split : l = l₁ ++ l₂ := (List.take_append_drop a.val l).symm
    have hl₁_len : l₁.length = a.val := List.length_take_of_le hlen_ge
    have hl₂_len : l₂.length = compWeight L := by
      rw [List.length_drop, hl, compWeight_cons, Nat.add_sub_cancel_left]
    have hl₁_ne : l₁ ≠ [] := fun h ↦ a.pos.ne' (by simpa [hl₁_len] using congrArg List.length h)
    change l₁.IsChain (· ≤ ·) ∧ AllBlocksChain L l₂ ↔ Coarsens (a :: L) (runCompositionList l)
    rw [ih l₂ hl₂_len]
    cases L with
    | nil =>
      have hl₂_nil : l₂ = [] := List.length_eq_zero_iff.mp (by simpa using hl₂_len)
      have hl_eq : l = l₁ := by rw [hl_split, hl₂_nil, List.append_nil]
      simp only [hl₂_nil, runCompositionList_nil, coarsens_singleton_iff]
      refine ⟨fun ⟨hc₁, _⟩ ↦ ?_, fun hrc ↦ ⟨hl_eq ▸ isChain_of_runCompositionList_eq_singleton hrc,
        coarsens_refl []⟩⟩
      rw [hl_eq, runCompositionList_eq_of_isChain hl₁_ne hc₁]
      congr 1; apply PNat.eq; rw [Nat.toPNat, PNat.mk_coe, hl₁_len]
    | cons d L' =>
      have hL_ne : d :: L' ≠ [] := List.cons_ne_nil d L'
      have hl₂_ne : l₂ ≠ [] := fun h ↦ by
        have := congrArg List.length h; simp [hl₂_len, d.pos.ne'] at this
      rw [coarsens_cons_iff hL_ne, hl_split, runCompositionList_append]
      simp only [hl₁_ne, hl₂_ne, ↓reduceDIte]
      refine ⟨?_, ?_⟩
      · rintro ⟨hc₁, hcoars₂⟩
        have hrc₁ : runCompositionList l₁ = [a] := by
          rw [runCompositionList_eq_of_isChain hl₁_ne hc₁]
          congr 1; apply PNat.eq; rw [Nat.toPNat, PNat.mk_coe, hl₁_len]
        refine ⟨runCompositionList l₂, hcoars₂, ?_⟩
        rw [hrc₁]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
      · rintro ⟨N, hN, hEq⟩
        rcases hrc₁_cons : runCompositionList l₁ with _ | ⟨x, xs⟩
        · exfalso; have := congrArg compWeight hrc₁_cons; simp [hl₁_len, a.pos.ne'] at this
        have hw₁ : x.val + compWeight xs = a.val := by
          have := compWeight_runCompositionList l₁
          rwa [hrc₁_cons, compWeight_cons, hl₁_len] at this
        have hN_ne : N ≠ [] := fun h0 ↦ by
          rcases hN with ⟨S, rfl⟩
          have := congrArg compWeight h0; simp [compWeight_coarsenComp, d.pos.ne'] at this
        rcases List.exists_cons_of_ne_nil hN_ne with ⟨y, ys, rfl⟩
        have hrc₂_ne : runCompositionList l₂ ≠ [] := fun h0 ↦ by
          have := congrArg compWeight h0; simp [hl₂_len, d.pos.ne'] at this
        rcases List.exists_cons_of_ne_nil hrc₂_ne with ⟨z, zs, hrc₂_eq⟩
        rw [hrc₁_cons, hrc₂_eq] at hEq; rw [hrc₂_eq]
        by_cases hle : l₁.getLast hl₁_ne ≤ l₂.head hl₂_ne
        · rw [ite_eq_left hle] at hEq
          cases xs with
          | nil =>
            have hxa : x = a := PNat.eq (by simpa using hw₁); subst hxa
            rw [nearConcat_singleton_cons, nearConcat_singleton_cons] at hEq
            rcases hEq with h1 | h2
            · exfalso; have hh := congrArg PNat.val (List.cons.inj h1).1
              have := z.pos; rw [PNat.add_coe] at hh; omega
            · have hyz : z = y := PNat.eq (by
                have hh := congrArg PNat.val (List.cons.inj h2).1
                rw [PNat.add_coe, PNat.add_coe] at hh; omega)
              have hzs : zs = ys := (List.cons.inj h2).2; subst hyz hzs
              exact ⟨isChain_of_runCompositionList_eq_singleton hrc₁_cons, hN⟩
          | cons x₂ xs' =>
            exfalso
            change x :: nearConcatGen (x₂ :: xs') (z :: zs) = a :: y :: ys ∨
              x :: nearConcatGen (x₂ :: xs') (z :: zs) = nearConcat [a] (y :: ys) at hEq
            rcases hEq with h1 | h2
            · have hxa : x = a := (List.cons.inj h1).1; subst hxa; simp [x₂.pos.ne'] at hw₁
            · rw [nearConcat_singleton_cons] at h2
              have hh := congrArg PNat.val (List.cons.inj h2).1
              have := y.pos; rw [PNat.add_coe] at hh; omega
        · rw [ite_eq_right hle] at hEq
          rcases hEq with h1 | h2
          · simp only [List.cons_append, List.cons.injEq] at h1
            have hxa : x = a := h1.1; subst hxa
            have hxs : xs = [] := by simpa using hw₁
            subst hxs; simp only [List.nil_append] at h1; rw [h1.2]
            exact ⟨isChain_of_runCompositionList_eq_singleton hrc₁_cons, hN⟩
          · exfalso; rw [nearConcat_singleton_cons] at h2
            simp only [List.cons_append, List.cons.injEq] at h2
            have hh := congrArg PNat.val h2.1
            have := y.pos; rw [PNat.add_coe] at hh; omega

private lemma blockStandardize_zero_eq_one_iff {n k : ℕ} (σ : Equiv.Perm (Fin n)) (hk : k ≤ n) :
    σ.blockStandardize 0 k (by omega) = 1 ↔ ((permWord σ).take k).IsChain (· ≤ ·) := by
  let τ := σ.blockStandardize 0 k (by omega)
  have htlen : ((permWord σ).take k).length = k := List.length_take_of_le (by simp [hk])
  rw [List.isChain_iff_getElem]; refine ⟨fun hτ i hi ↦ ?_, fun hchain ↦ ?_⟩
  · have hik : i + 1 < k := by omega
    rw [List.getElem_take, List.getElem_take, getElem_permWord, getElem_permWord, val_toPNat_le_iff]
    have hlt : τ ⟨i, by omega⟩ < τ ⟨i + 1, hik⟩ := by
      change (σ.blockStandardize 0 k (by omega)) ⟨i, by omega⟩ <
        (σ.blockStandardize 0 k (by omega)) ⟨i + 1, hik⟩
      rw [hτ]; exact Nat.lt_succ_self i
    have hval : (σ ⟨0 + i, by omega⟩).val < (σ ⟨0 + (i + 1), by omega⟩).val :=
      (Equiv.Perm.blockStandardize_lt_iff σ 0 k (by omega) ⟨i, by omega⟩ ⟨i + 1, hik⟩).mp hlt
    simp only [Nat.zero_add] at hval; omega
  · cases k with
    | zero => ext x; exact x.elim0
    | succ k =>
      have hmono : StrictMono (fun i : Fin (k + 1) ↦ τ i) := by
        refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
        rw [Equiv.Perm.blockStandardize_lt_iff]
        have hle := hchain i.val (by rw [htlen]; exact i.succ.isLt)
        rw [List.getElem_take, List.getElem_take, getElem_permWord, getElem_permWord,
          val_toPNat_le_iff] at hle
        have hval : (σ ⟨i.val, by omega⟩).val ≤ (σ ⟨i.val + 1, by omega⟩).val :=
          Nat.le_of_succ_le_succ hle
        rw [show (⟨0 + i.castSucc.val, by omega⟩ : Fin n) = ⟨i.val, by omega⟩ from
            Fin.ext (by simp),
          show (⟨0 + i.succ.val, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ from Fin.ext (by simp)]
        exact lt_of_le_of_ne (Fin.le_def.mpr hval) fun heq ↦
          (Nat.ne_of_lt (Nat.lt_succ_self i.val)) (congrArg Fin.val (σ.injective heq))
      have hid : (fun i : Fin (k + 1) ↦ τ i) = id := hmono.eq_id
      ext x; exact congrArg Fin.val (congrFun hid x)

private lemma allBlocksChain_congr_le (L : List ℕ+) :
    ∀ (l₁ l₂ : List ℕ+), l₁.length = l₂.length →
      (∀ (i : ℕ) (h₁ : i + 1 < l₁.length) (h₂ : i + 1 < l₂.length),
        (l₁[i]'(by omega) ≤ l₁[i + 1]'h₁ ↔ l₂[i]'(by omega) ≤ l₂[i + 1]'h₂)) →
      (AllBlocksChain L l₁ ↔ AllBlocksChain L l₂) := by
  induction L with
  | nil => intro _ _ _ _; exact Iff.rfl
  | cons a L ih =>
    intro l₁ l₂ hlen hrel; simp only [AllBlocksChain]; refine and_congr ?_ ?_
    · have htlen : (l₁.take a.val).length = (l₂.take a.val).length := by simp [hlen]
      simp only [List.isChain_iff_getElem]
      refine ⟨fun hc i hi₂ ↦ ?_, fun hc i hi₁ ↦ ?_⟩
      · have hi₁ : i + 1 < (l₁.take a.val).length := by omega
        have h := hc i hi₁; rw [List.getElem_take, List.getElem_take] at h ⊢
        exact (hrel i (by rw [List.length_take] at hi₁; omega)
          (by rw [List.length_take] at hi₂; omega)).mp h
      · have hi₂ : i + 1 < (l₂.take a.val).length := by omega
        have h := hc i hi₂; rw [List.getElem_take, List.getElem_take] at h ⊢
        exact (hrel i (by rw [List.length_take] at hi₁; omega)
          (by rw [List.length_take] at hi₂; omega)).mpr h
    · refine ih (l₁.drop a.val) (l₂.drop a.val) (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
      rw [List.length_drop] at hi₁ hi₂
      simpa only [List.getElem_drop, Nat.add_assoc] using hrel (a.val + i) (by omega) (by omega)

private def blockIncPerms (L : List ℕ+) : Finset (Equiv.Perm (Fin (compWeight L))) :=
  let _ : DecidablePred (fun σ : Equiv.Perm (Fin (compWeight L)) ↦
    AllBlocksChain L (permWord σ)) := fun σ ↦ instDecidableAllBlocksChain L (permWord σ)
  Finset.univ.filter fun σ ↦ AllBlocksChain L (permWord σ)

private lemma mem_blockIncPerms_iff {L : List ℕ+} {σ : Equiv.Perm (Fin (compWeight L))} :
    σ ∈ blockIncPerms L ↔ AllBlocksChain L (permWord σ) := by
  let _ : DecidablePred (fun τ : Equiv.Perm (Fin (compWeight L)) ↦
    AllBlocksChain L (permWord τ)) := fun τ ↦ instDecidableAllBlocksChain L (permWord τ)
  exact mem_filter.trans ⟨And.right, fun h ↦ ⟨mem_univ σ, h⟩⟩

private lemma card_blockIncPerms (L : List ℕ+) :
    (blockIncPerms L).card * (L.map fun a : ℕ+ ↦ a.val.factorial).prod =
      (compWeight L).factorial := by
  induction L with
  | nil => simpa using (show (blockIncPerms []).card = 1 by decide)
  | cons a L ih =>
    have hcard : (blockIncPerms (a :: L)).card =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin (a.val + compWeight L)) ↦
          σ.blockStandardize 0 a.val (by omega) ∈ ({1} : Finset (Equiv.Perm (Fin a.val))) ∧
            σ.blockStandardize a.val (compWeight L) le_rfl ∈ blockIncPerms L).card := by
      have hiff (σ : Equiv.Perm (Fin (a.val + compWeight L))) :
          AllBlocksChain (a :: L) (permWord σ) ↔
            σ.blockStandardize 0 a.val (by omega) = 1 ∧
              AllBlocksChain L (permWord (σ.blockStandardize a.val (compWeight L) le_rfl)) := by
        simp only [AllBlocksChain]
        refine and_congr (blockStandardize_zero_eq_one_iff σ (by omega)).symm ?_
        let ρ := σ.blockStandardize a.val (compWeight L) le_rfl
        refine (allBlocksChain_congr_le L (permWord ρ) ((permWord σ).drop a.val)
          (by simp) fun i hi₁ hi₂ ↦ ?_).symm
        rw [length_permWord] at hi₁
        rw [List.getElem_drop, List.getElem_drop, getElem_permWord, getElem_permWord,
          getElem_permWord, getElem_permWord, val_toPNat_le_iff, val_toPNat_le_iff]
        have hlt := Equiv.Perm.blockStandardize_lt_iff σ a.val (compWeight L)
          le_rfl ⟨i, by omega⟩ ⟨i + 1, hi₁⟩
        have hne1 : ρ ⟨i, by omega⟩ ≠ ρ ⟨i + 1, hi₁⟩ :=
          fun h ↦ (Nat.ne_of_lt (Nat.lt_succ_self i)) (congrArg Fin.val (ρ.injective h))
        have hne2 : σ ⟨a.val + i, by omega⟩ ≠ σ ⟨a.val + (i + 1), by omega⟩ :=
          fun h ↦ (by omega : a.val + i ≠ a.val + (i + 1)) (congrArg Fin.val (σ.injective h))
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have h2 : (σ ⟨a.val + i, by omega⟩).val < (σ ⟨a.val + (i + 1), by omega⟩).val :=
            hlt.mp (lt_of_le_of_ne (Nat.le_of_succ_le_succ h) hne1)
          omega
        · have h2 : (ρ ⟨i, by omega⟩).val < (ρ ⟨i + 1, hi₁⟩).val :=
            hlt.mpr (lt_of_le_of_ne (Nat.le_of_succ_le_succ h) hne2)
          omega
      refine card_bij (fun σ _ ↦ σ) (fun σ hσ ↦ ?_) (fun _ _ _ _ h ↦ h) (fun σ hσ ↦ ⟨σ, ?_, rfl⟩)
      · have h := (hiff σ).mp (mem_blockIncPerms_iff.mp hσ)
        exact mem_filter.mpr ⟨mem_univ _, mem_singleton.mpr h.1, mem_blockIncPerms_iff.mpr h.2⟩
      · rcases (mem_filter.mp hσ).2 with ⟨h1, h2⟩
        exact mem_blockIncPerms_iff.mpr ((hiff σ).mpr
          ⟨mem_singleton.mp h1, mem_blockIncPerms_iff.mp h2⟩)
    rw [hcard, Equiv.Perm.card_filter_blockStandardize_two, card_singleton, mul_one,
      List.map_cons, List.prod_cons, compWeight_cons]
    have hch : (a.val + compWeight L).choose a.val * a.val.factorial *
        (compWeight L).factorial = (a.val + compWeight L).factorial := by
      simpa only [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a.val (compWeight L))
    calc (a.val + compWeight L).choose a.val * (blockIncPerms L).card *
          (a.val.factorial * (L.map fun x : ℕ+ ↦ x.val.factorial).prod)
        = (a.val + compWeight L).choose a.val * a.val.factorial *
            ((blockIncPerms L).card * (L.map fun x : ℕ+ ↦ x.val.factorial).prod) := by ring
      _ = (a.val + compWeight L).choose a.val * a.val.factorial * (compWeight L).factorial := by
            rw [ih]
      _ = (a.val + compWeight L).factorial := hch

/-- **Multinomial coarsening identity for $\beta(L)$**: for every strong composition `L`,
`(\sum_{M \in \mathrm{coarsenings}(L)} \beta(M)) \prod_i L_i! = |L|!`. -/
theorem sum_coarsenings_betaCount (L : List ℕ+) :
    (∑ M ∈ coarsenings L, betaCount M) * (L.map fun a : ℕ+ ↦ a.val.factorial).prod =
      (compWeight L).factorial := by
  rw [← card_blockIncPerms L]; congr 1
  have hpart : (blockIncPerms L).card =
      ∑ M ∈ coarsenings L,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin (compWeight L)) ↦ permRunComp σ = M).card := by
    rw [← card_biUnion]
    · congr 1; ext σ
      simp only [mem_blockIncPerms_iff, mem_biUnion, mem_coarsenings_iff, mem_filter, mem_univ,
        true_and, allBlocksChain_iff_coarsens L (permWord σ) (length_permWord σ), ← permRunComp_def]
      exact ⟨fun h ↦ ⟨permRunComp σ, h, rfl⟩, fun ⟨_, hM, hEq⟩ ↦ hEq ▸ hM⟩
    · intro M₁ _ M₂ _ hne; change Disjoint _ _; rw [disjoint_left]
      exact fun _ h₁ h₂ ↦ hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  rw [hpart]; refine sum_congr rfl fun M hM ↦ ?_
  have hw : compWeight M = compWeight L := by
    rcases mem_coarsenings_iff.mp hM with ⟨S, rfl⟩; exact compWeight_coarsenComp L S
  let e : Equiv.Perm (Fin (compWeight M)) ≃ Equiv.Perm (Fin (compWeight L)) :=
    Equiv.permCongr (finCongr hw)
  have hpw_eq (τ : Equiv.Perm (Fin (compWeight M))) : permWord (e τ) = permWord τ :=
    List.ext_getElem (by simp [hw]) fun i _ _ ↦ by rw [getElem_permWord, getElem_permWord]; congr 2
  rw [betaCount_def]
  exact card_bij (fun τ _ ↦ e τ)
    (fun τ hτ ↦ mem_filter.mpr ⟨mem_univ _, by
      rw [permRunComp_def, hpw_eq, ← permRunComp_def, (mem_filter.mp hτ).2]⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun σ hσ ↦ ⟨e.symm σ, mem_filter.mpr ⟨mem_univ _, by
      have := (mem_filter.mp hσ).2
      rwa [← e.apply_symm_apply σ, permRunComp_def, hpw_eq, ← permRunComp_def] at this⟩,
      e.apply_symm_apply σ⟩)

end PermRunComp

/-! ### Embedding `NSym R` into `TauCeti.WordSeries ℕ+ R` -/

section WordSeriesEmbedding

/-- Canonical $R$-algebra embedding of `NSym R` into `TauCeti.WordSeries ℕ+ R` sending each
generator $H_{[a]}$ to the sum of all non-decreasing words of length $a$ in `FreeMonoid ℕ+`. -/
noncomputable def toWordSeries {R : Type*} [CommSemiring R] :
    NSym R →ₐ[R] TauCeti.WordSeries ℕ+ R :=
  lift fun a : ℕ+ ↦
    TauCeti.WordSeries.mk fun w ↦
      if w.toList.length = a.val ∧ w.toList.IsChain (· ≤ ·) then 1 else 0
/-- Definitional expansion of `NSym.toWordSeries`. -/
theorem toWordSeries_def {R : Type*} [CommSemiring R] :
    (toWordSeries (R := R) : NSym R →ₐ[R] TauCeti.WordSeries ℕ+ R) =
      lift fun a : ℕ+ ↦
        TauCeti.WordSeries.mk fun w ↦
          if w.toList.length = a.val ∧ w.toList.IsChain (· ≤ ·) then 1 else 0 := rfl

private lemma coeff_wordSeries_sum {ι R : Type*} [AddCommMonoid R] (w : FreeMonoid ℕ+)
    (s : Finset ι) (φ : ι → TauCeti.WordSeries ℕ+ R) :
    TauCeti.WordSeries.coeff w (∑ x ∈ s, φ x) = ∑ x ∈ s, TauCeti.WordSeries.coeff w (φ x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hxt iht =>
      rw [Finset.sum_insert hxt, Finset.sum_insert hxt, TauCeti.WordSeries.coeff_add, iht]

/-- Coefficient of `toWordSeries (HBasis L)` at a word `w`: equals `1` if `w` has length
`compWeight L` and `runComposition w ∈ coarsenings L`, and `0` otherwise. -/
theorem coeff_toWordSeries_HBasis {R : Type*} [CommSemiring R] (L : List ℕ+)
    (w : FreeMonoid ℕ+) :
    TauCeti.WordSeries.coeff w (toWordSeries (HBasis L : NSym R)) =
      if w.toList.length = compWeight L ∧ runComposition w ∈ coarsenings L then 1 else 0 := by
  have hblocks : TauCeti.WordSeries.coeff w (toWordSeries (HBasis L : NSym R)) =
      if w.toList.length = compWeight L ∧ AllBlocksChain L w.toList then 1 else 0 := by
    induction L generalizing w with
    | nil =>
      simp only [HBasis_nil, map_one, TauCeti.WordSeries.coeff_one, compWeight_nil, AllBlocksChain,
        and_true]
      have hiff : w = 1 ↔ w.toList.length = 0 :=
        ⟨fun h ↦ by simp [h], fun h ↦ FreeMonoid.ext (List.length_eq_zero_iff.mp h)⟩
      simp only [hiff]
    | cons a L ih =>
      rw [HBasis_cons, map_mul, TauCeti.WordSeries.coeff_mul, FreeMonoid.sum_mulAntidiagonal]
      have hsingleton (u : FreeMonoid ℕ+) :
          TauCeti.WordSeries.coeff u (toWordSeries (HBasis [a] : NSym R)) =
            if u.toList.length = a.val ∧ u.toList.IsChain (· ≤ ·) then 1 else 0 := by
        rw [toWordSeries_def, lift_HBasis, List.map_singleton, List.prod_singleton,
          TauCeti.WordSeries.coeff_mk]
      by_cases hlen : w.toList.length = compWeight (a :: L)
      · have ha_le : a.val ≤ w.toList.length := by rw [hlen, compWeight_cons]; omega
        rw [sum_eq_single a.val]
        · rw [hsingleton, ih]
          have htl : (w.toList.take a.val).length = a.val := List.length_take_of_le ha_le
          have hdl : (w.toList.drop a.val).length = compWeight L := by
            rw [List.length_drop, hlen, compWeight_cons, Nat.add_sub_cancel_left]
          change (if (w.toList.take a.val).length = a.val ∧
              (w.toList.take a.val).IsChain (· ≤ ·) then (1 : R) else 0) *
            (if (w.toList.drop a.val).length = compWeight L ∧
              AllBlocksChain L (w.toList.drop a.val) then 1 else 0) = _
          simp only [htl, hdl, hlen, true_and, AllBlocksChain]
          by_cases hc1 : (w.toList.take a.val).IsChain (· ≤ ·) <;>
            by_cases hc2 : AllBlocksChain L (w.toList.drop a.val) <;> simp [hc1, hc2]
        · intro k hk hne; rw [hsingleton]
          have hkl : (FreeMonoid.ofList (w.toList.take k)).toList.length = k :=
            List.length_take_of_le (Nat.le_of_lt_succ (mem_range.mp hk))
          rw [ite_eq_right (fun h ↦ hne (hkl ▸ h.1)), zero_mul]
        · exact fun hnot ↦ absurd (mem_range.mpr (by omega)) hnot
      · rw [ite_eq_right (fun h : w.toList.length = compWeight (a :: L) ∧ _ ↦ hlen h.1)]
        refine sum_eq_zero fun k hk ↦ ?_
        rw [hsingleton, ih]
        have hk_le : k ≤ w.toList.length := Nat.le_of_lt_succ (mem_range.mp hk)
        have hkl : (FreeMonoid.ofList (w.toList.take k)).toList.length = k :=
          List.length_take_of_le hk_le
        have hdl : (FreeMonoid.ofList (w.toList.drop k)).toList.length = w.toList.length - k :=
          List.length_drop
        by_cases hk1 : k = a.val
        · rw [ite_eq_right (fun h : (FreeMonoid.ofList (w.toList.drop k)).toList.length =
            compWeight L ∧ _ ↦ by
            have h1 := h.1; rw [hdl] at h1; rw [compWeight_cons] at hlen; omega), mul_zero]
        · rw [ite_eq_right (fun h ↦ hk1 (hkl ▸ h.1)), zero_mul]
  rw [hblocks]
  by_cases hlen : w.toList.length = compWeight L
  · exact if_congr (and_congr_right fun _ ↦
      (allBlocksChain_iff_coarsens L w.toList hlen).trans mem_coarsenings_iff.symm) rfl rfl
  · simp [hlen]

/-- **Word-series realization of ribbon Schur functions**: `toWordSeries (RBasis L)` is the
indicator series of all words in `FreeMonoid ℕ+` whose run composition equals `L`. -/
theorem toWordSeries_RBasis {R : Type*} [CommRing R] (L : List ℕ+) :
    toWordSeries (RBasis L : NSym R) =
      TauCeti.WordSeries.mk fun w ↦ if runComposition w = L then 1 else 0 := by
  have hsum (M : List ℕ+) : toWordSeries (HBasis M : NSym R) =
      ∑ N ∈ coarsenings M,
        (TauCeti.WordSeries.mk fun w ↦ if runComposition w = N then (1 : R) else 0) := by
    ext w; rw [coeff_toWordSeries_HBasis, coeff_wordSeries_sum]
    simp_rw [TauCeti.WordSeries.coeff_mk]
    by_cases hc : runComposition w ∈ coarsenings M
    · have hlen : w.toList.length = compWeight M := by
        rcases mem_coarsenings_iff.mp hc with ⟨S, hS⟩
        rw [← compWeight_runComposition, ← hS, compWeight_coarsenComp]
      rw [ite_eq_left (show w.toList.length = compWeight M ∧ _ from ⟨hlen, hc⟩),
        sum_eq_single (runComposition w) (fun _ _ hne ↦ ite_eq_right hne.symm)
          (fun h ↦ absurd hc h), ite_eq_left rfl]
    · rw [ite_eq_right (e := (0 : R)) (fun h : _ ∧ _ ↦ hc h.2)]
      exact (sum_eq_zero fun N hN ↦
        ite_eq_right fun hEq : runComposition w = N ↦ hc (hEq ▸ hN)).symm
  let Φ : NSym R →ₗ[R] TauCeti.WordSeries ℕ+ R :=
    (basisR R).constr R fun N ↦
      TauCeti.WordSeries.mk fun w ↦ if runComposition w = N then (1 : R) else 0
  have hΦ_R (N : List ℕ+) : Φ (RBasis N) =
      TauCeti.WordSeries.mk fun w ↦ if runComposition w = N then (1 : R) else 0 := by
    rw [← basisR_apply, Module.Basis.constr_basis]
  have hagree : (toWordSeries (R := R)).toLinearMap = Φ := (basisH R).ext fun M ↦ by
    rw [basisH_apply, AlgHom.toLinearMap_apply, hsum M, HBasis_eq_sum_coarsenings_RBasis M, map_sum]
    exact sum_congr rfl fun N _ ↦ (hΦ_R N).symm
  simpa [hΦ_R L] using DFunLike.congr_fun hagree (RBasis L)
@[simp] theorem coeff_toWordSeries_RBasis {R : Type*} [CommRing R] (L : List ℕ+)
    (w : FreeMonoid ℕ+) :
    TauCeti.WordSeries.coeff w (toWordSeries (RBasis L : NSym R)) =
      if runComposition w = L then 1 else 0 := by
  rw [toWordSeries_RBasis, TauCeti.WordSeries.coeff_mk]

private lemma eq_sum_repr_basisR {R : Type*} [CommRing R] (x : NSym R) (S : Finset (List ℕ+))
    (hS : ((basisR R).repr x).support ⊆ S) :
    x = ∑ Q ∈ S, (basisR R).repr x Q • RBasis Q := by
  classical
  conv_lhs => rw [← (basisR R).linearCombination_repr x]
  rw [Finsupp.linearCombination_apply, Finsupp.sum,
    show (∑ Q ∈ ((basisR R).repr x).support, (basisR R).repr x Q • basisR R Q) =
      ∑ Q ∈ ((basisR R).repr x).support, (basisR R).repr x Q • RBasis Q from
      sum_congr rfl fun Q _ ↦ by rw [basisR_apply]]
  exact sum_subset hS fun Q _ hnot ↦ by rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]

/-- Over any commutative ring `R`, the canonical homomorphism
`toWordSeries : NSym R →ₐ[R] TauCeti.WordSeries ℕ+ R` is injective. -/
theorem toWordSeries_injective {R : Type*} [CommRing R] :
    Function.Injective (toWordSeries (R := R)) := by
  rw [injective_iff_map_eq_zero]
  intro f hf; classical
  refine (basisR R).repr.injective (Finsupp.ext fun L ↦ ?_)
  rw [map_zero, zero_apply]
  let wL := FreeMonoid.ofList (blockWitnessWord L)
  have hwL_rc : runComposition wL = L := by
    rw [runComposition_ofList, runCompositionList_blockWitnessWord]
  have hc := congrArg (TauCeti.WordSeries.coeff wL) hf
  conv_lhs at hc =>
    rw [eq_sum_repr_basisR f _ (subset_insert L _), map_sum, coeff_wordSeries_sum]
  rw [TauCeti.WordSeries.coeff_zero, sum_eq_single L] at hc
  · simpa [coeff_toWordSeries_RBasis, hwL_rc] using hc
  · intro M _ hne
    rw [map_smul, TauCeti.WordSeries.coeff_smul, coeff_toWordSeries_RBasis, hwL_rc,
      ite_eq_right hne.symm, smul_zero]
  · exact fun hnot ↦ absurd (mem_insert_self L _) hnot

end WordSeriesEmbedding

/-! ### Completed Generating Series and Gessel's Run Theorem -/

section CompletedRunTheorem

/-- The completed complete homogeneous generating series $\sum_{n \ge 0} a_n \mathbf{h}_n$ in
`TauCeti.WordSeries ℕ+ R`, assigning coefficient `a |w|` to every non-decreasing word `w` and `0`
otherwise. -/
noncomputable def completedHSeries {R : Type*} [Semiring R] (a : ℕ → R) :
    TauCeti.WordSeries ℕ+ R :=
  TauCeti.WordSeries.mk fun w ↦ if w.toList.IsChain (· ≤ ·) then a w.toList.length else 0
/-- Definitional expansion of `NSym.completedHSeries`. -/
theorem completedHSeries_def {R : Type*} [Semiring R] (a : ℕ → R) :
    completedHSeries a =
      TauCeti.WordSeries.mk fun w ↦
        if w.toList.IsChain (· ≤ ·) then a w.toList.length else 0 := rfl
@[simp] theorem coeff_completedHSeries {R : Type*} [Semiring R] (a : ℕ → R) (w : FreeMonoid ℕ+) :
    TauCeti.WordSeries.coeff w (completedHSeries a) =
      if w.toList.IsChain (· ≤ ·) then a w.toList.length else 0 := by
  rw [completedHSeries_def, TauCeti.WordSeries.coeff_mk]
@[simp] theorem constantCoeff_completedHSeries {R : Type*} [Semiring R] (a : ℕ → R) :
    TauCeti.WordSeries.constantCoeff (completedHSeries a) = a 0 := by
  rw [TauCeti.WordSeries.constantCoeff_apply, coeff_completedHSeries]; simp

/-- Finite truncation agreement for `completedHSeries`: on any word `w` of length at most `N`
(assuming `a 0 = 1`), `completedHSeries a` agrees with `toWordSeries (1 + ∑_{n=1}^N a_n H_n)`. -/
theorem coeff_completedHSeries_eq_trunc {R : Type*} [CommSemiring R] (a : ℕ → R) (ha0 : a 0 = 1)
    (N : ℕ) {w : FreeMonoid ℕ+} (hw : w.toList.length ≤ N) :
    TauCeti.WordSeries.coeff w (completedHSeries a) =
      TauCeti.WordSeries.coeff w
        (toWordSeries ((1 : NSym R) + ∑ n ∈ Finset.Icc 1 N, a n • HGen (n : ℤ))) := by
  have hterm (u : FreeMonoid ℕ+) (n : ℕ) (hn : 0 < n) :
      TauCeti.WordSeries.coeff u (toWordSeries (a n • (HGen (n : ℤ) : NSym R))) =
        a n * (if u.toList.length = n ∧ u.toList.IsChain (· ≤ ·) then 1 else 0) := by
    rw [show (HGen (n : ℤ) : NSym R) = HBasis [Nat.toPNat n hn] from HGen_pnat (Nat.toPNat n hn),
      map_smul, TauCeti.WordSeries.coeff_smul, toWordSeries_def, lift_HBasis, List.map_singleton,
      List.prod_singleton, TauCeti.WordSeries.coeff_mk, smul_eq_mul, Nat.toPNat, PNat.mk_coe]
  rw [map_add, map_one, map_sum, TauCeti.WordSeries.coeff_add, TauCeti.WordSeries.coeff_one,
    coeff_wordSeries_sum, coeff_completedHSeries]
  rcases eq_or_ne w 1 with rfl | hw1
  · simp only [FreeMonoid.toList_one, List.isChain_nil, ↓reduceIte, List.length_nil, ha0]
    rw [sum_eq_zero fun n hn ↦ ?_, add_zero]
    have hn_pos : 0 < n := (mem_Icc.mp hn).1
    rw [hterm 1 n hn_pos, ite_eq_right (fun h ↦ hn_pos.ne h.1), mul_zero]
  · have hlen_pos : 0 < w.toList.length :=
      List.length_pos_of_ne_nil fun h0 ↦ hw1 (FreeMonoid.ext h0)
    rw [ite_eq_right hw1, zero_add, sum_eq_single w.toList.length]
    · rw [hterm w _ hlen_pos]; by_cases hc : w.toList.IsChain (· ≤ ·) <;> simp [hc]
    · intro n hn hne
      rw [hterm w n (mem_Icc.mp hn).1, ite_eq_right (fun h ↦ hne h.1.symm), mul_zero]
    · exact fun hnot ↦ absurd (mem_Icc.mpr ⟨hlen_pos, hw⟩) hnot

/-- The completed ribbon generating series $\sum_L c_L \mathbf{r}_L$ in `TauCeti.WordSeries ℕ+ R`,
assigning to each word `w` the coefficient `c (runComposition w)`. -/
noncomputable def completedRSeries {R : Type*} (c : List ℕ+ → R) :
    TauCeti.WordSeries ℕ+ R :=
  TauCeti.WordSeries.mk fun w ↦ c (runComposition w)
/-- Definitional expansion of `NSym.completedRSeries`. -/
theorem completedRSeries_def {R : Type*} (c : List ℕ+ → R) :
    completedRSeries c = TauCeti.WordSeries.mk fun w ↦ c (runComposition w) := rfl
@[simp] theorem coeff_completedRSeries {R : Type*} (c : List ℕ+ → R) (w : FreeMonoid ℕ+) :
    TauCeti.WordSeries.coeff w (completedRSeries c) = c (runComposition w) := by
  rw [completedRSeries_def, TauCeti.WordSeries.coeff_mk]
@[simp] theorem constantCoeff_completedRSeries {R : Type*} [Semiring R] (c : List ℕ+ → R) :
    TauCeti.WordSeries.constantCoeff (completedRSeries c) = c [] := by
  rw [TauCeti.WordSeries.constantCoeff_apply, coeff_completedRSeries, runComposition_one]

/-- Finite truncation agreement for `completedRSeries`: on any word `w` of length at most `N`,
`completedRSeries c` agrees with `toWordSeries (∑_{n=0}^N ∑_{L ∈ compsOfWeight n} c_L R_L)`. -/
theorem coeff_completedRSeries_eq_trunc {R : Type*} [CommRing R] (c : List ℕ+ → R) (N : ℕ)
    {w : FreeMonoid ℕ+} (hw : w.toList.length ≤ N) :
    TauCeti.WordSeries.coeff w (completedRSeries c) =
      TauCeti.WordSeries.coeff w
        (toWordSeries (∑ n ∈ Finset.range (N + 1),
          ∑ L ∈ compsOfWeight n, c L • (RBasis L : NSym R))) := by
  rw [map_sum, coeff_wordSeries_sum, coeff_completedRSeries, sum_eq_single w.toList.length]
  · rw [map_sum, coeff_wordSeries_sum, sum_eq_single (runComposition w)]
    · rw [map_smul, TauCeti.WordSeries.coeff_smul, coeff_toWordSeries_RBasis, ite_eq_left rfl,
        smul_eq_mul, mul_one]
    · intro L _ hne; rw [map_smul, TauCeti.WordSeries.coeff_smul, coeff_toWordSeries_RBasis,
        ite_eq_right hne.symm, smul_zero]
    · exact fun hnot ↦ absurd (mem_compsOfWeight_iff.mpr (compWeight_runComposition w)) hnot
  · intro n _ hne; rw [map_sum, coeff_wordSeries_sum]; refine sum_eq_zero fun L hL ↦ ?_
    rw [map_smul, TauCeti.WordSeries.coeff_smul, coeff_toWordSeries_RBasis,
      ite_eq_right (fun hEq ↦ hne (by rw [← mem_compsOfWeight_iff.mp hL, ← hEq,
        compWeight_runComposition])), smul_zero]
  · exact fun hnot ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le hw)) hnot

private lemma powerSeries_cauchy_eq_zero {R : Type*} [Semiring R] {a b : ℕ → R}
    (hab : PowerSeries.mk a * PowerSeries.mk b = 1) {m : ℕ} (hm : 0 < m) :
    ∑ i ∈ Finset.range (m + 1), a i * b (m - i) = 0 := by
  have hc := congrArg (PowerSeries.coeff m) hab
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, ite_eq_right hm.ne',
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  simpa only [PowerSeries.coeff_mk] using hc

/-- **Gessel's Run Theorem (left inverse form)**: over any commutative ring $R$, if sequences
`a, b : ℕ → R` satisfy `a 0 = 1` and `PowerSeries.mk a * PowerSeries.mk b = 1` in `PowerSeries R`,
then in `TauCeti.WordSeries ℕ+ R` we have
`completedHSeries a * completedRSeries (fun L ↦ ∏_{k ∈ L} b k) = 1`. -/
theorem completedHSeries_mul_completedRSeries_eq_one {R : Type*} [CommRing R] {a b : ℕ → R}
    (ha0 : a 0 = 1) (hab : PowerSeries.mk a * PowerSeries.mk b = 1) :
    completedHSeries a * completedRSeries (fun L ↦ (L.map fun k : ℕ+ ↦ b k.val).prod) = 1 := by
  have hb0 : b 0 = 1 := by
    have hc0 := congrArg PowerSeries.constantCoeff hab
    simpa only [map_mul, map_one, PowerSeries.constantCoeff_mk, ha0, one_mul] using hc0
  ext w
  rw [TauCeti.WordSeries.coeff_mul, FreeMonoid.sum_mulAntidiagonal]
  rcases eq_or_ne w 1 with rfl | hw_ne
  · simp [ha0]
  · rw [TauCeti.WordSeries.coeff_one, ite_eq_right hw_ne]
    have hruns_ne : nondecreasingRuns w.toList ≠ [] :=
      nondecreasingRuns_ne_nil (fun h0 ↦ hw_ne (FreeMonoid.ext h0))
    rcases hrs_cons : nondecreasingRuns w.toList with _ | ⟨r, rs⟩
    · exact absurd hrs_cons hruns_ne
    have hr_mem : r ∈ nondecreasingRuns w.toList := by rw [hrs_cons]; exact List.mem_cons_self
    have hr_ne : r ≠ [] := ne_nil_of_mem_nondecreasingRuns hr_mem
    have hr_chain : r.IsChain (· ≤ ·) := isChain_le_of_mem_nondecreasingRuns hr_mem
    have hw_flat : w.toList = r ++ rs.flatten := by
      have hf := (flatten_nondecreasingRuns w.toList).symm; rwa [hrs_cons, List.flatten_cons] at hf
    let m : ℕ := r.length
    have hm_pos : 0 < m := List.length_pos_of_ne_nil hr_ne
    have hm_le : m ≤ w.toList.length := by rw [hw_flat, List.length_append]; omega
    have hvanish_gt (k : ℕ) (hmk : m < k) (hkw : k ≤ w.toList.length) :
        ¬ (w.toList.take k).IsChain (· ≤ ·) := fun hc_take ↦ by
      have hrs_ne : rs ≠ [] := fun hrs0 ↦ by
        rw [hrs0, List.flatten_nil, List.append_nil] at hw_flat; rw [hw_flat] at hkw; omega
      rcases List.exists_cons_of_ne_nil hrs_ne with ⟨r₂, rs', rfl⟩
      have hr₂_ne : r₂ ≠ [] := ne_nil_of_mem_nondecreasingRuns
        (by rw [hrs_cons]; exact List.mem_cons_of_mem r List.mem_cons_self)
      have hc_gt := isChain_gt_nondecreasingRuns w.toList
      rw [hrs_cons, List.isChain_cons_cons] at hc_gt; rcases hc_gt.1 with ⟨_, _, hdesc⟩
      rcases List.exists_cons_of_ne_nil hr₂_ne with ⟨x₂, t₂, hr₂_eq⟩
      have hprefix : r ++ [x₂] <+: w.toList.take k := by
        have hp1 : w.toList = (r ++ [x₂]) ++ (t₂ ++ rs'.flatten) := by
          rw [hw_flat, List.flatten_cons, hr₂_eq]; simp [List.append_assoc]
        have hlen_p : (r ++ [x₂]).length ≤ k := by
          rw [List.length_append, List.length_singleton]; omega
        rw [hp1, List.take_append, List.take_of_length_le hlen_p]; exact List.prefix_append _ _
      have hle_bdy : r.getLast hr_ne ≤ x₂ := (List.isChain_append.mp
        (hc_take.prefix hprefix)).2.2 _ (List.getLast_mem_getLast? hr_ne) _ (by simp)
      rw [show r₂.head hr₂_ne = x₂ by simp [hr₂_eq]] at hdesc
      exact not_lt_of_ge hle_bdy hdesc
    have hsum_trunc :
        (∑ k ∈ Finset.range (w.toList.length + 1),
          TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.take k)) (completedHSeries a) *
            TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.drop k))
              (completedRSeries (fun L ↦ (L.map fun x : ℕ+ ↦ b x.val).prod))) =
        ∑ k ∈ Finset.range (m + 1),
          TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.take k)) (completedHSeries a) *
            TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.drop k))
              (completedRSeries (fun L ↦ (L.map fun x : ℕ+ ↦ b x.val).prod)) := by
      symm; refine sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
      rw [coeff_completedHSeries, FreeMonoid.toList_ofList, ite_eq_right
        (hvanish_gt k (by rw [mem_range] at hnot; omega) (Nat.le_of_lt_succ (mem_range.mp hk))),
        zero_mul]
    rw [hsum_trunc]
    let tailProd : R := (rs.map fun u ↦ b u.length).prod
    have hterm (k : ℕ) (hk : k ∈ Finset.range (m + 1)) :
        TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.take k)) (completedHSeries a) *
          TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.drop k))
            (completedRSeries (fun L ↦ (L.map fun x : ℕ+ ↦ b x.val).prod)) =
        (a k * b (m - k)) * tailProd := by
      have hkm : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
      have htake_chain : (w.toList.take k).IsChain (· ≤ ·) := by
        rw [hw_flat, List.take_append_of_le_length hkm]; exact hr_chain.take k
      rw [coeff_completedHSeries, coeff_completedRSeries, FreeMonoid.toList_ofList,
        ite_eq_left htake_chain, List.length_take_of_le (hkm.trans hm_le), runComposition_ofList]
      have hwprod (l : List ℕ+) : ((runCompositionList l).map fun x : ℕ+ ↦ b x.val).prod =
          ((nondecreasingRuns l).map fun u ↦ b u.length).prod := by
        have hm_val := congrArg (List.map b) (map_val_runCompositionList l)
        rw [List.map_map, List.map_map] at hm_val; exact congrArg List.prod hm_val
      rw [hwprod]
      have hrs_runs : nondecreasingRuns rs.flatten = rs := by
        rw [nondecreasingRuns_eq_iff]
        refine ⟨rfl, fun hnil ↦ nil_notMem_nondecreasingRuns w.toList
          (hrs_cons ▸ List.mem_cons_of_mem r hnil), fun u hu ↦
          isChain_le_of_mem_nondecreasingRuns (hrs_cons ▸ List.mem_cons_of_mem r hu), ?_⟩
        have hc := isChain_gt_nondecreasingRuns w.toList; rw [hrs_cons] at hc; exact hc.tail
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · rw [show w.toList.drop m = rs.flatten by
            rw [hw_flat, List.drop_append_of_le_length le_rfl]; simp,
          hrs_runs, Nat.sub_self, hb0, mul_one]
      · have hr_drop_ne : r.drop k ≠ [] := fun h0 ↦ by
          have := congrArg List.length h0; rw [List.length_drop, List.length_nil] at this; omega
        have hruns_drop : nondecreasingRuns (w.toList.drop k) = r.drop k :: rs := by
          rw [nondecreasingRuns_eq_iff]
          refine ⟨by rw [hw_flat, List.drop_append_of_le_length hkm, List.flatten_cons], ?_, ?_, ?_⟩
          · simp only [List.mem_cons, not_or]
            exact ⟨hr_drop_ne.symm, fun hnil ↦ nil_notMem_nondecreasingRuns w.toList
              (hrs_cons ▸ List.mem_cons_of_mem r hnil)⟩
          · simp only [List.mem_cons, forall_eq_or_imp]
            exact ⟨hr_chain.drop k, fun u hu ↦ isChain_le_of_mem_nondecreasingRuns
              (hrs_cons ▸ List.mem_cons_of_mem r hu)⟩
          · have hc := isChain_gt_nondecreasingRuns w.toList
            rw [hrs_cons] at hc; rw [List.isChain_cons] at hc ⊢
            refine ⟨fun y hy ↦ ?_, hc.2⟩
            rcases hc.1 y hy with ⟨_, hy_ne, hdesc⟩
            exact ⟨hr_drop_ne, hy_ne, by rwa [List.getLast_drop hr_drop_ne]⟩
        rw [hruns_drop, List.map_cons, List.prod_cons, List.length_drop, mul_assoc]
    rw [sum_congr rfl hterm, ← sum_mul, powerSeries_cauchy_eq_zero hab hm_pos, zero_mul]

/-- **Gessel's Run Theorem (right inverse form)**: over any commutative ring $R$, if sequences
`a, b : ℕ → R` satisfy `a 0 = 1` and `PowerSeries.mk a * PowerSeries.mk b = 1` in `PowerSeries R`,
then in `TauCeti.WordSeries ℕ+ R` we also have
`completedRSeries (fun L ↦ ∏_{k ∈ L} b k) * completedHSeries a = 1`. -/
theorem completedRSeries_mul_completedHSeries_eq_one {R : Type*} [CommRing R] {a b : ℕ → R}
    (ha0 : a 0 = 1) (hab : PowerSeries.mk a * PowerSeries.mk b = 1) :
    completedRSeries (fun L ↦ (L.map fun k : ℕ+ ↦ b k.val).prod) * completedHSeries a = 1 := by
  let F := completedHSeries a
  let G := completedRSeries (fun L ↦ (L.map fun k : ℕ+ ↦ b k.val).prod)
  have hFG : F * G = 1 := completedHSeries_mul_completedRSeries_eq_one ha0 hab
  let δ : TauCeti.WordSeries ℕ+ R := 1 - F
  have hδ0 : TauCeti.WordSeries.constantCoeff δ = 0 := by simp [δ, F, ha0]
  have hpow_vanish : ∀ (k : ℕ) (v : FreeMonoid ℕ+), v.toList.length < k →
      TauCeti.WordSeries.coeff v (δ ^ k) = 0 := by
    intro k
    induction k with
    | zero => intro v hv; omega
    | succ k ih =>
      intro v hv; rw [pow_succ, TauCeti.WordSeries.coeff_mul]
      refine sum_eq_zero fun p hp ↦ ?_
      have hlen : p.1.toList.length + p.2.toList.length = v.toList.length := by
        have := congrArg (fun x : FreeMonoid ℕ+ ↦ x.toList.length)
          (Finset.mem_mulAntidiagonal.mp hp)
        simpa only [FreeMonoid.toList_mul, List.length_append] using this
      by_cases hp2 : p.2 = 1
      · rw [hp2, ← TauCeti.WordSeries.constantCoeff_apply, hδ0, mul_zero]
      · have hp2_pos : 0 < p.2.toList.length :=
          List.length_pos_of_ne_nil fun h0 ↦ hp2 (FreeMonoid.ext h0)
        rw [ih p.1 (by omega), zero_mul]
  let H : TauCeti.WordSeries ℕ+ R := TauCeti.WordSeries.mk fun w ↦
    ∑ k ∈ Finset.range (w.toList.length + 1), TauCeti.WordSeries.coeff w (δ ^ k)
  have hHF : H * F = 1 := by
    rw [show F = 1 - δ by simp [δ], mul_sub, mul_one]; ext w
    rw [sub_eq_add_neg, TauCeti.WordSeries.coeff_add, TauCeti.WordSeries.coeff_neg,
      TauCeti.WordSeries.coeff_mk, TauCeti.WordSeries.coeff_mul, TauCeti.WordSeries.coeff_one]
    have hmul_δ : (∑ p ∈ Finset.mulAntidiagonal w,
        TauCeti.WordSeries.coeff p.1 H * TauCeti.WordSeries.coeff p.2 δ) =
      ∑ k ∈ Finset.range (w.toList.length + 1), TauCeti.WordSeries.coeff w (δ ^ (k + 1)) := by
      have hextend (p : FreeMonoid ℕ+ × FreeMonoid ℕ+) (hp : p ∈ Finset.mulAntidiagonal w) :
          TauCeti.WordSeries.coeff p.1 H * TauCeti.WordSeries.coeff p.2 δ =
            (∑ k ∈ Finset.range (w.toList.length + 1),
              TauCeti.WordSeries.coeff p.1 (δ ^ k)) * TauCeti.WordSeries.coeff p.2 δ := by
        have hlen : p.1.toList.length ≤ w.toList.length := by
          have := congrArg (fun x : FreeMonoid ℕ+ ↦ x.toList.length)
            (Finset.mem_mulAntidiagonal.mp hp)
          simp only [FreeMonoid.toList_mul, List.length_append] at this; omega
        congr 1; rw [TauCeti.WordSeries.coeff_mk]
        exact sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦
          hpow_vanish k p.1 (by rw [mem_range] at hnot; omega)
      rw [sum_congr rfl hextend]; simp_rw [sum_mul]; rw [sum_comm]
      exact sum_congr rfl fun k _ ↦ by rw [pow_succ, TauCeti.WordSeries.coeff_mul]
    rw [hmul_δ, Finset.sum_range_succ' _ w.toList.length]
    simp only [pow_zero, TauCeti.WordSeries.coeff_one]
    rw [Finset.sum_range_succ _ w.toList.length,
      hpow_vanish (w.toList.length + 1) w (Nat.lt_succ_self _), add_zero]; abel
  have hHG : H = G := by
    calc H = H * (F * G) := by rw [hFG, mul_one]
      _ = (H * F) * G := (mul_assoc H F G).symm
      _ = G := by rw [hHF, one_mul]
  change G * F = 1; rwa [← hHG]

end CompletedRunTheorem

/-! ### Exponential Specialization and the Power-Series Run Theorem -/

section ExpSpecialization

variable {F : Type*} [CommRing F] [Algebra ℚ F]

/-- The exponential specialization $\Phi : \mathrm{NSym}(F) \to_F F\llbracket X \rrbracket$,
sending each complete homogeneous generator $H_{[a]}$ to $\frac{X^a}{a!}$. -/
noncomputable def expLift : NSym F →ₐ[F] PowerSeries F :=
  lift fun a : ℕ+ ↦ PowerSeries.monomial a.val (algebraMap ℚ F (1 / a.val.factorial))

/-- Definitional expansion of `NSym.expLift`. -/
theorem expLift_def :
    (expLift : NSym F →ₐ[F] PowerSeries F) =
      lift fun a : ℕ+ ↦ PowerSeries.monomial a.val (algebraMap ℚ F (1 / a.val.factorial)) := rfl

/-- Action of `NSym.expLift` on the complete homogeneous basis $H_L$:
$\Phi(H_L) = \bigl(\prod_i \frac{1}{L_i!}\bigr) X^{|L|}$. -/
@[simp] theorem expLift_HBasis (L : List ℕ+) :
    expLift (HBasis L : NSym F) =
      PowerSeries.monomial (compWeight L)
        (algebraMap ℚ F (1 / ((L.map fun a : ℕ+ ↦ a.val.factorial).prod : ℚ))) := by
  rw [expLift_def, lift_HBasis]
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, compWeight_nil, Nat.cast_one, div_one, map_one]
    ext n; simp [PowerSeries.coeff_one]
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, ih, PowerSeries.monomial_mul_monomial, compWeight_cons,
      List.map_cons, List.prod_cons, Nat.cast_mul, ← map_mul, one_div_mul_one_div]

/-- **Exponential specialization on the ribbon Schur basis**: for every strong composition $L$,
$\Phi(R_L) = \frac{\beta(L)}{|L|!} X^{|L|}$. -/
@[simp] theorem expLift_RBasis (L : List ℕ+) :
    expLift (RBasis L : NSym F) =
      PowerSeries.monomial (compWeight L)
        (algebraMap ℚ F (1 / (compWeight L).factorial) * (betaCount L : F)) := by
  let Ψ : NSym F →ₗ[F] PowerSeries F :=
    (basisR F).constr F fun M ↦
      PowerSeries.monomial (compWeight M)
        (algebraMap ℚ F (1 / (compWeight M).factorial) * (betaCount M : F))
  have hΨ_R (M : List ℕ+) : Ψ (RBasis M) =
      PowerSeries.monomial (compWeight M)
        (algebraMap ℚ F (1 / (compWeight M).factorial) * (betaCount M : F)) := by
    rw [← basisR_apply, Module.Basis.constr_basis]
  have hagree : (expLift : NSym F →ₐ[F] PowerSeries F).toLinearMap = Ψ := by
    refine (basisH F).ext fun M ↦ ?_
    rw [basisH_apply, AlgHom.toLinearMap_apply, expLift_HBasis,
      HBasis_eq_sum_coarsenings_RBasis M, map_sum]
    have hcongr : ∀ N ∈ coarsenings M,
        Ψ (RBasis N) =
          PowerSeries.monomial (compWeight M)
            (algebraMap ℚ F (1 / (compWeight M).factorial) * (betaCount N : F)) := by
      intro N hN
      rcases mem_coarsenings_iff.mp hN with ⟨S, rfl⟩
      rw [hΨ_R, compWeight_coarsenComp]
    rw [sum_congr rfl hcongr, ← map_sum (PowerSeries.monomial (compWeight M)), ← mul_sum]
    congr 1
    let P : ℕ := (M.map fun a : ℕ+ ↦ a.val.factorial).prod
    have hmult : ((∑ x ∈ coarsenings M, betaCount x : ℕ) : ℚ) * (P : ℚ) =
        ((compWeight M).factorial : ℚ) := by exact_mod_cast sum_coarsenings_betaCount M
    have hp_ne : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (List.prod_ne_zero (by
      simp only [List.mem_map, not_exists, not_and]
      intro a _ h0; exact Nat.factorial_ne_zero a.val h0))
    have hw_ne : ((compWeight M).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hrat : (1 / (P : ℚ)) =
        (1 / ((compWeight M).factorial : ℚ)) * ((∑ x ∈ coarsenings M, betaCount x : ℕ) : ℚ) := by
      rw [one_div_mul_eq_div, div_eq_div_iff hp_ne hw_ne, one_mul, ← hmult, mul_comm]
    change algebraMap ℚ F (1 / (P : ℚ)) = _
    rw [hrat, map_mul, Nat.cast_sum, map_sum]; simp only [map_natCast]
  simpa [hΨ_R L] using DFunLike.congr_fun hagree (RBasis L)

/-- Action of `NSym.expLift` on integer-indexed generators $H_n$ ($n \in \mathbb{N}$). -/
theorem expLift_HGen_nat (n : ℕ) :
    expLift (HGen (n : ℤ) : NSym F) =
      PowerSeries.monomial n (algebraMap ℚ F (1 / n.factorial)) := by
  cases n with
  | zero =>
    simp only [Nat.cast_zero, HGen_zero, map_one, Nat.factorial_zero, Nat.cast_one, div_one]
    ext k; simp [PowerSeries.coeff_one]
  | succ m =>
    rw [show (HGen ((m + 1 : ℕ) : ℤ) : NSym F) = HBasis [Nat.toPNat (m + 1) (Nat.succ_pos m)] from
      HGen_pnat (Nat.toPNat (m + 1) (Nat.succ_pos m)), expLift_def, lift_HBasis,
      List.map_singleton, List.prod_singleton]
    rfl

/-- **Power-Series Run Theorem (EGF product form)**: over any commutative
$\mathbb{Q}$-algebra $F$, if `a, w : ℕ → F` satisfy `a 0 = 1` and
`PowerSeries.mk a * PowerSeries.mk w = 1` in `PowerSeries F`, then
`PowerSeries.egf a * PowerSeries.egf (fun n ↦ ∑ L ∈ compsOfWeight n, w_L * β(L)) = 1`. -/
theorem egf_mul_egf_betaCount_eq_one {a w : ℕ → F} (ha0 : a 0 = 1)
    (haw : PowerSeries.mk a * PowerSeries.mk w = 1) :
    PowerSeries.egf a *
      PowerSeries.egf (fun n ↦
        ∑ L ∈ compsOfWeight n, (L.map fun k : ℕ+ ↦ w k.val).prod * (betaCount L : F)) = 1 := by
  classical
  ext N; rcases eq_or_ne N 0 with rfl | hN0
  · simp [ha0]
  · rw [PowerSeries.coeff_one, ite_eq_right hN0]
    let H_N : NSym F := (1 : NSym F) + ∑ n ∈ Finset.Icc 1 N, a n • HGen (n : ℤ)
    let R_N : NSym F := ∑ m ∈ Finset.range (N + 1),
      ∑ L ∈ compsOfWeight m, (L.map fun k : ℕ+ ↦ w k.val).prod • (RBasis L : NSym F)
    have hword_agree (u : FreeMonoid ℕ+) (hu : u.toList.length ≤ N) :
        TauCeti.WordSeries.coeff u (toWordSeries (H_N * R_N)) =
          TauCeti.WordSeries.coeff u (1 : TauCeti.WordSeries ℕ+ F) := by
      rw [← completedHSeries_mul_completedRSeries_eq_one ha0 haw, map_mul,
        TauCeti.WordSeries.coeff_mul, TauCeti.WordSeries.coeff_mul]
      refine sum_congr rfl fun p hp ↦ ?_
      have hlen : p.1.toList.length + p.2.toList.length = u.toList.length := by
        simpa only [FreeMonoid.toList_mul, List.length_append] using
          congrArg (fun x : FreeMonoid ℕ+ ↦ x.toList.length) (Finset.mem_mulAntidiagonal.mp hp)
      rw [← coeff_completedHSeries_eq_trunc a ha0 N (by omega),
        ← coeff_completedRSeries_eq_trunc _ N (by omega)]
    have hreprR_prod (M : List ℕ+) (hMN : compWeight M ≤ N) :
        ((basisR F).repr (H_N * R_N) : List ℕ+ →₀ F) M = if M = [] then 1 else 0 := by
      let wM := FreeMonoid.ofList (blockWitnessWord M)
      have hwM_len : wM.toList.length = compWeight M := length_blockWitnessWord M
      have hwM_rc : runComposition wM = M := by
        rw [runComposition_ofList, runCompositionList_blockWitnessWord]
      have hc := hword_agree wM (hwM_len.trans_le hMN)
      conv_lhs at hc =>
        rw [eq_sum_repr_basisR (H_N * R_N) _ (subset_insert M _), map_sum, coeff_wordSeries_sum]
      rw [sum_eq_single M] at hc
      · rw [map_smul, TauCeti.WordSeries.coeff_smul, coeff_toWordSeries_RBasis, hwM_rc,
          ite_eq_left rfl, smul_eq_mul, mul_one, TauCeti.WordSeries.coeff_one] at hc
        have hiff : wM = 1 ↔ M = [] :=
          ⟨fun h1 ↦ compWeight_eq_zero_iff.mp (by
              simpa [hwM_len] using congrArg (fun v : FreeMonoid ℕ+ ↦ v.toList.length) h1),
            fun h0 ↦ by subst h0; rfl⟩
        simpa only [hiff] using hc
      · intro Q _ hne
        rw [map_smul, TauCeti.WordSeries.coeff_smul, coeff_toWordSeries_RBasis, hwM_rc,
          ite_eq_right hne.symm, smul_zero]
      · exact fun hnot ↦ absurd (mem_insert_self M _) hnot
    have hprod_exp_N : PowerSeries.coeff N (expLift (H_N * R_N)) = 0 := by
      conv_lhs => rw [eq_sum_repr_basisR (H_N * R_N) _ Subset.rfl]
      rw [map_sum, map_sum (PowerSeries.coeff N)]
      refine sum_eq_zero fun M _ ↦ ?_
      rw [map_smul, LinearMap.map_smul, expLift_RBasis, PowerSeries.coeff_monomial]
      by_cases hw : N = compWeight M
      · rw [ite_eq_left hw, hreprR_prod M hw.symm.le,
          ite_eq_right (fun h0 ↦ hN0 (by subst h0; exact hw)), zero_smul]
      · rw [ite_eq_right hw, smul_zero]
    have hH_trunc (k : ℕ) (hk : k ≤ N) :
        PowerSeries.coeff k (expLift H_N) = PowerSeries.coeff k (PowerSeries.egf a) := by
      dsimp only [H_N]
      rw [map_add, map_one, map_sum, map_add, PowerSeries.coeff_one, map_sum, PowerSeries.coeff_egf]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [↓reduceIte, Nat.factorial_zero, Nat.cast_one, div_one, map_one, one_mul, ha0]
        rw [sum_eq_zero fun x hx ↦ ?_, add_zero]
        have hx_ne : (0 : ℕ) ≠ x := (Nat.pos_of_ne_zero (by have := (mem_Icc.mp hx).1; omega)).ne
        rw [map_smul, LinearMap.map_smul, expLift_HGen_nat, PowerSeries.coeff_monomial,
          ite_eq_right hx_ne, smul_zero]
      · rw [ite_eq_right hk0, zero_add, sum_eq_single k]
        · rw [map_smul, LinearMap.map_smul, expLift_HGen_nat, PowerSeries.coeff_monomial,
            ite_eq_left rfl, smul_eq_mul, mul_comm]
        · intro x _ hne; rw [map_smul, LinearMap.map_smul, expLift_HGen_nat,
            PowerSeries.coeff_monomial, ite_eq_right hne.symm, smul_zero]
        · exact fun hnot ↦ absurd (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, hk⟩) hnot
    have hR_trunc (k : ℕ) (hk : k ≤ N) :
        PowerSeries.coeff k (expLift R_N) =
          PowerSeries.coeff k (PowerSeries.egf fun n ↦
            ∑ L ∈ compsOfWeight n, (L.map fun x : ℕ+ ↦ w x.val).prod * (betaCount L : F)) := by
      dsimp only [R_N]
      rw [map_sum, map_sum (PowerSeries.coeff k), PowerSeries.coeff_egf, sum_eq_single k]
      · rw [map_sum, map_sum (PowerSeries.coeff k), mul_sum]
        refine sum_congr rfl fun L hL ↦ ?_
        rw [map_smul, LinearMap.map_smul, expLift_RBasis, mem_compsOfWeight_iff.mp hL,
          PowerSeries.coeff_monomial, ite_eq_left rfl, smul_eq_mul]; ring
      · intro m _ hne; rw [map_sum, map_sum (PowerSeries.coeff k)]
        refine sum_eq_zero fun L hL ↦ ?_
        rw [map_smul, LinearMap.map_smul, expLift_RBasis, mem_compsOfWeight_iff.mp hL,
          PowerSeries.coeff_monomial, ite_eq_right hne.symm, smul_zero]
      · exact fun hnot ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
    rw [PowerSeries.coeff_mul, ← hprod_exp_N, map_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun p hp ↦ ?_
    have hp_sum : p.1 + p.2 = N := mem_antidiagonal.mp hp
    rw [hH_trunc p.1 (by omega), hR_trunc p.2 (by omega)]

/-- **Power-Series Run Theorem (explicit reciprocal coefficient form)**: over any commutative
$\mathbb{Q}$-algebra $F$, if `a, w : ℕ → F` satisfy `a 0 = 1` and
`PowerSeries.mk a * PowerSeries.mk w = 1` in `PowerSeries F`, then for every $n \in \mathbb{N}$:
`[X^n] (egf a)⁻¹ = (1 / n!) * ∑_{L ∈ compsOfWeight n} (∏_{k ∈ L} w_k) * β(L)`. -/
theorem coeff_invOfUnit_egf_eq_sum_betaCount {a w : ℕ → F} (ha0 : a 0 = 1)
    (haw : PowerSeries.mk a * PowerSeries.mk w = 1) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.invOfUnit (PowerSeries.egf a) 1) =
      algebraMap ℚ F (1 / n.factorial) *
        ∑ L ∈ compsOfWeight n, (L.map fun k : ℕ+ ↦ w k.val).prod * (betaCount L : F) := by
  have hc : PowerSeries.constantCoeff (PowerSeries.egf a) = (1 : Fˣ) := by simp [ha0]
  let B := PowerSeries.egf (fun m ↦
    ∑ L ∈ compsOfWeight m, (L.map fun k : ℕ+ ↦ w k.val).prod * (betaCount L : F))
  have hinv : PowerSeries.invOfUnit (PowerSeries.egf a) 1 = B := by
    rw [← mul_one (PowerSeries.invOfUnit (PowerSeries.egf a) 1),
      ← egf_mul_egf_betaCount_eq_one ha0 haw, ← mul_assoc, PowerSeries.invOfUnit_mul _ 1 hc,
      one_mul]
  rw [hinv, PowerSeries.coeff_egf]

end ExpSpecialization

/-! ### Non-Vacuity and Noncommutativity Witnesses -/

section Witnesses

/-- Concrete witness for `runComposition` and noncommutativity on words:
`runComposition [2, 1, 3] = [1, 2]` while `runComposition [1, 3, 2] = [2, 1]`. -/
theorem runComposition_witness :
    runComposition (FreeMonoid.ofList [(2 : ℕ+), 1, 3]) = [1, 2] ∧
      runComposition (FreeMonoid.ofList [(1 : ℕ+), 3, 2]) = [2, 1] := by
  have h13 : runCompositionList [(1 : ℕ+), 3] = [2] := by
    rw [runCompositionList_eq_of_isChain (by decide) (by decide)]; rfl
  refine ⟨?_, ?_⟩
  · change runCompositionList ([(2 : ℕ+)] ++ [(1 : ℕ+), 3]) = [1, 2]
    rw [runCompositionList_append, dite_eq_right (by decide), dite_eq_right (by decide),
      ite_eq_right (by decide), runCompositionList_singleton, h13]; rfl
  · change runCompositionList ([(1 : ℕ+), 3] ++ [(2 : ℕ+)]) = [2, 1]
    rw [runCompositionList_append, dite_eq_right (by decide), dite_eq_right (by decide),
      ite_eq_right (by decide), h13, runCompositionList_singleton]; rfl

/-- Non-vacuity witness for `betaCount`: for $L = [2, 1]$ of weight $3$, $\beta([2, 1]) = 2$
(corresponding to the permutations $(1, 3, 2)$ and $(2, 3, 1)$). -/
theorem exists_betaCount_pos : betaCount [(2 : ℕ+), 1] = 2 ∧ 0 < betaCount [(2 : ℕ+), 1] := by
  have hc : coarsenings [(2 : ℕ+), 1] = {[(2 : ℕ+), 1], [(3 : ℕ+)]} := by
    ext M; rw [mem_coarsenings_iff, coarsens_cons_iff (by decide)]
    simp only [coarsens_singleton_iff, exists_eq_left, nearConcat_singleton_cons, mem_insert,
      mem_singleton]; rfl
  have hsum := sum_coarsenings_betaCount [(2 : ℕ+), 1]
  rw [hc, sum_pair (by decide), betaCount_singleton,
    show (compWeight [(2 : ℕ+), 1]).factorial = 6 by decide,
    show (([(2 : ℕ+), 1].map fun a : ℕ+ ↦ a.val.factorial).prod) = 2 by decide] at hsum
  exact ⟨by omega, betaCount_pos [(2 : ℕ+), 1]⟩

/-- Concrete non-vacuity witness for `egf_mul_egf_betaCount_eq_one`: taking $a_0 = 1$, $a_1 = -1$,
and $a_n = 0$ ($n \ge 2$), so $\mathrm{egf}(a) = 1 - X$ and $w_n = 1$, gives
$(1 - X) \sum_{n \ge 0} n! \frac{X^n}{n!} = 1$ in `PowerSeries ℚ`. -/
theorem runTheorem_witness_egf :
    ∃ a w : ℕ → ℚ, a 0 = 1 ∧ a 1 = -1 ∧ w 2 = 1 ∧ PowerSeries.mk a * PowerSeries.mk w = 1 ∧
      PowerSeries.egf a * PowerSeries.egf (fun n ↦
        ∑ L ∈ compsOfWeight n, (L.map fun k : ℕ+ ↦ w k.val).prod * (betaCount L : ℚ)) = 1 := by
  let a : ℕ → ℚ := fun n ↦ if n = 0 then 1 else if n = 1 then -1 else 0
  let w : ℕ → ℚ := fun _ ↦ 1
  have haw : PowerSeries.mk a * PowerSeries.mk w = 1 := by
    ext n; rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    cases n with
    | zero => simp [a, w]
    | succ m =>
      rw [ite_eq_right (Nat.succ_ne_zero m), Finset.sum_range_succ' _ (m + 1),
        Finset.sum_range_succ' _ m]; simp [a, w]
  exact ⟨a, w, rfl, rfl, rfl, haw, egf_mul_egf_betaCount_eq_one rfl haw⟩

end Witnesses

end NSym
