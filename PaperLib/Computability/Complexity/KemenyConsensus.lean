module

public import PaperLib.Computability.Complexity.ThreePartition.Defs
public import PaperLib.Computability.Complexity.VertexCover
public import PaperLib.Optimization.GameTheory.SocialChoice.SeparationDeviation

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kemeny Consensus (Partial-Ranking Kemeny--Snell Aggregation): Encoding and $\mathrm{NP}$-Hardness

Formalizes the Kemeny Consensus decision problem over partial rankings with normalized projected
Kemeny--Snell distance (`PaperLib.SocialChoice.npksDist`) under the prefix-free unary list encoding
(`Computability.encodeKemenyConsensus`), proves order compression to finite rank codomains
(`Fin I.numObjects`), constructs polynomial-time field and token extractors, establishes concrete
non-vacuity witnesses, and proves unconditional strong $\mathrm{NP}$-hardness via a polynomial-time
Karp reduction from `Computability.vertexCoverLanguage` under standard Lean axioms.

## Main declarations

- **Carrier, objective, & language**: `Computability.KemenyConsensusInstance`,
  `Computability.KemenyConsensusInstance.ext`, `Computability.kemenyConsensusObj`,
  `Computability.kemenyConsensusObj_def`, `Computability.kemenyConsensusObj_nonneg`,
  `Computability.kemenyConsensusLanguage`, `Computability.kemenyConsensusLanguage_def`,
  `Computability.mem_kemenyConsensusLanguage_iff`.
- **Order compression**: `Computability.kemenyConsensusObj_eq_of_lt_iff`,
  `Computability.exists_fin_rank_le_of_linearOrder`,
  `Computability.exists_fin_rank_le_iff_of_orderEmbedding`,
  `Computability.exists_fin_rank_le_iff_linearOrder`,
  `Computability.exists_fin_rank_le_iff_nat_rank`.
- **Encoding, injectivity, & polynomial-time extractors**:
  `Computability.KemenyConsensusInstance.toNatList`,
  `Computability.KemenyConsensusInstance.toNatList_injective`,
  `Computability.encodeKemenyConsensus`, `Computability.encodeKemenyConsensus_injective`,
  `Computability.computableInPolyTime_numObjects_kemenyConsensus`,
  `Computability.computableInPolyTime_numRankings_kemenyConsensus`,
  `Computability.computableInPolyTime_thresholdNum_kemenyConsensus`,
  `Computability.computableInPolyTime_thresholdDen_kemenyConsensus`,
  `Computability.computableInPolyTime_toNatList_getD_kemenyConsensus`.
- **Pairwise rankings & non-vacuity witnesses**: `Computability.pairPartialRanking`,
  `Computability.npksDist_pairPartialRanking_eq`, `Computability.yesWitnessKemenyConsensus`,
  `Computability.yesWitnessKemenyConsensus_mem`, `Computability.noWitnessKemenyConsensus`,
  `Computability.noWitnessKemenyConsensus_not_mem`,
  `Computability.exists_mem_and_not_mem_kemenyConsensusLanguage`.
- **Karp reduction & $\mathrm{NP}$-hardness**: `Computability.vertexCoverToKemenyConsensus`,
  `Computability.vertexCoverToKemenyConsensus_mem_iff`,
  `Computability.computableInPolyTime_vertexCoverToKemenyConsensus`,
  `Computability.polyTimeManyOneReducible_vertexCover_kemenyConsensus`,
  `Computability.polyTimeManyOneReducible_threeSAT_kemenyConsensus`,
  `Computability.kemenyConsensusLanguage_isStronglyNPHard`,
  `Computability.kemenyConsensusLanguage_isNPHard`.

## References

* Dorit S. Hochbaum, Erick Moreno-Centeno, *Joint aggregation of cardinal and ordinal
  evaluations with an application to a student paper competition*, arXiv:2101.04765 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace Computability

/-! ### Section 1: Canonical Carrier, Objective, Language, and Order Compression -/

/-- Canonical instance of the Kemeny Consensus decision problem over partial rankings: a candidate
count `numObjects`, a list of partial rankings `rankings : List (Fin numObjects → Option ℕ)`,
and a rational threshold numerator/denominator pair `(thresholdNum, thresholdDen)`. -/
structure KemenyConsensusInstance where
  /-- Number of ranked objects $n$. -/
  numObjects : ℕ
  /-- Profile of input partial rankings over `Fin numObjects`. -/
  rankings : List (Fin numObjects → Option ℕ)
  /-- Threshold numerator. -/
  thresholdNum : ℕ
  /-- Threshold denominator. -/
  thresholdDen : ℕ
  deriving DecidableEq

/-- Extensionality for `Computability.KemenyConsensusInstance`. -/
@[ext] theorem KemenyConsensusInstance.ext {I₁ I₂ : KemenyConsensusInstance}
    (hn : I₁.numObjects = I₂.numObjects) (hr : HEq I₁.rankings I₂.rankings)
    (hp : I₁.thresholdNum = I₂.thresholdNum) (hq : I₁.thresholdDen = I₂.thresholdDen) :
    I₁ = I₂ := by
  cases I₁; cases I₂; simp only at hn hr hp hq; subst hn hp hq; cases hr; rfl

/-- Total normalized projected Kemeny--Snell consensus distance from a complete ranking
`y : Fin I.numObjects → α` to all partial rankings in `I.rankings`. -/
noncomputable def kemenyConsensusObj {α : Type*} [LinearOrder α]
    (I : KemenyConsensusInstance) (y : Fin I.numObjects → α) : ℝ :=
  (I.rankings.map fun b ↦ PaperLib.SocialChoice.npksDist b (fun i ↦ some (y i))).sum

/-- Definitional unfolding of `Computability.kemenyConsensusObj`. -/
lemma kemenyConsensusObj_def {α : Type*} [LinearOrder α]
    (I : KemenyConsensusInstance) (y : Fin I.numObjects → α) :
    kemenyConsensusObj I y =
      (I.rankings.map fun b ↦ PaperLib.SocialChoice.npksDist b (fun i ↦ some (y i))).sum := by
  rw [kemenyConsensusObj]

/-- Nonnegativity of `Computability.kemenyConsensusObj`. -/
theorem kemenyConsensusObj_nonneg {α : Type*} [LinearOrder α]
    (I : KemenyConsensusInstance) (y : Fin I.numObjects → α) :
    0 ≤ kemenyConsensusObj I y := by
  rw [kemenyConsensusObj_def]
  exact List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
    exact PaperLib.SocialChoice.npksDist_nonneg _ _

/-- The canonical Kemeny Consensus decision language: instances `I` with positive denominator
`0 < I.thresholdDen` admitting a complete ranking `y : Fin I.numObjects → Fin I.numObjects` with
`kemenyConsensusObj I y ≤ (I.thresholdNum : ℝ) / (I.thresholdDen : ℝ)`. -/
def kemenyConsensusLanguage : Set KemenyConsensusInstance :=
  {I | 0 < I.thresholdDen ∧
    ∃ y : Fin I.numObjects → Fin I.numObjects,
      kemenyConsensusObj I y ≤ (I.thresholdNum : ℝ) / (I.thresholdDen : ℝ)}

/-- Definitional unfolding of `Computability.kemenyConsensusLanguage`. -/
lemma kemenyConsensusLanguage_def :
    kemenyConsensusLanguage =
      {I : KemenyConsensusInstance | 0 < I.thresholdDen ∧
        ∃ y : Fin I.numObjects → Fin I.numObjects,
          kemenyConsensusObj I y ≤ (I.thresholdNum : ℝ) / (I.thresholdDen : ℝ)} := by
  rw [kemenyConsensusLanguage]

/-- Membership characterization for `Computability.kemenyConsensusLanguage`. -/
@[simp, grind =]
lemma mem_kemenyConsensusLanguage_iff {I : KemenyConsensusInstance} :
    I ∈ kemenyConsensusLanguage ↔ 0 < I.thresholdDen ∧
      ∃ y : Fin I.numObjects → Fin I.numObjects,
        kemenyConsensusObj I y ≤ (I.thresholdNum : ℝ) / (I.thresholdDen : ℝ) := by
  rw [kemenyConsensusLanguage_def]; exact Iff.rfl

private lemma ordinalSign_eq_of_lt_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    {x₁ x₂ : α} {z₁ z₂ : β} (h₁ : x₁ < x₂ ↔ z₁ < z₂) (h₂ : x₂ < x₁ ↔ z₂ < z₁) :
    PaperLib.SocialChoice.ordinalSign x₁ x₂ = PaperLib.SocialChoice.ordinalSign z₁ z₂ := by
  rw [PaperLib.SocialChoice.ordinalSign_def, PaperLib.SocialChoice.ordinalSign_def]
  by_cases hlt : x₁ < x₂
  · have hlt' : z₁ < z₂ := h₁.mp hlt
    simp [hlt, hlt']
  · have hlt' : ¬ (z₁ < z₂) := fun hz ↦ hlt (h₁.mpr hz)
    by_cases hgt : x₂ < x₁
    · have hgt' : z₂ < z₁ := h₂.mp hgt
      simp [hlt, hlt', hgt, hgt']
    · have hgt' : ¬ (z₂ < z₁) := fun hz ↦ hgt (h₂.mpr hz)
      simp [hlt, hlt', hgt, hgt']

private lemma npksDist_eq_of_lt_iff {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    (b : Fin n → Option ℕ) (y : Fin n → α) (z : Fin n → β)
    (h : ∀ i j : Fin n, y i < y j ↔ z i < z j) :
    PaperLib.SocialChoice.npksDist b (fun i ↦ some (y i)) =
      PaperLib.SocialChoice.npksDist b (fun i ↦ some (z i)) := by
  rw [PaperLib.SocialChoice.npksDist_def, PaperLib.SocialChoice.npksDist_def,
    PaperLib.SocialChoice.commonDomain_some_right, PaperLib.SocialChoice.commonDomain_some_right]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PaperLib.SocialChoice.ordinalGap_some, PaperLib.SocialChoice.ordinalGap_some,
    ordinalSign_eq_of_lt_iff (h i j) (h j i)]

/-- Invariance of `kemenyConsensusObj` under order-preserving reparameterizations of the complete
ranking `y`. -/
theorem kemenyConsensusObj_eq_of_lt_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    (I : KemenyConsensusInstance) (y : Fin I.numObjects → α) (z : Fin I.numObjects → β)
    (h : ∀ i j : Fin I.numObjects, y i < y j ↔ z i < z j) :
    kemenyConsensusObj I y = kemenyConsensusObj I z := by
  rw [kemenyConsensusObj_def, kemenyConsensusObj_def]
  congr 1
  exact List.map_congr_left fun b _ ↦ npksDist_eq_of_lt_iff b y z h

/-- Order compression: any complete ranking `y : Fin I.numObjects → α` into an arbitrary linear
order `α` compresses to a finite ranking `Fin I.numObjects → Fin I.numObjects` achieving the exact
same objective value. -/
theorem exists_fin_rank_le_of_linearOrder {α : Type*} [LinearOrder α]
    (I : KemenyConsensusInstance) (τ : ℝ) :
    (∃ y : Fin I.numObjects → α, kemenyConsensusObj I y ≤ τ) →
      (∃ y : Fin I.numObjects → Fin I.numObjects, kemenyConsensusObj I y ≤ τ) := by
  rintro ⟨y, hy⟩
  let S : Finset α := Finset.univ.image y
  have hcard : S.card ≤ I.numObjects := by
    calc S.card ≤ (Finset.univ : Finset (Fin I.numObjects)).card := Finset.card_image_le
      _ = I.numObjects := Finset.card_fin I.numObjects
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let z : Fin I.numObjects → Fin I.numObjects := fun i ↦
    Fin.castLE hcard (e.symm ⟨y i, Finset.mem_image_of_mem y (Finset.mem_univ i)⟩)
  refine ⟨z, ?_⟩
  have hlt : ∀ i j : Fin I.numObjects, y i < y j ↔ z i < z j := fun i j ↦ by
    dsimp only [z]
    rw [← Fin.val_fin_lt, Fin.val_castLE, Fin.val_castLE, Fin.val_fin_lt,
      e.symm.lt_iff_lt, Subtype.mk_lt_mk]
  rwa [← kemenyConsensusObj_eq_of_lt_iff I y z hlt]

/-- Equivalence between finite rankings `Fin I.numObjects → Fin I.numObjects` and rankings into any
linear order `α` admitting an order embedding `Fin I.numObjects ↪o α`. -/
theorem exists_fin_rank_le_iff_of_orderEmbedding {α : Type*} [LinearOrder α]
    (I : KemenyConsensusInstance) (τ : ℝ) (e : Fin I.numObjects ↪o α) :
    (∃ y : Fin I.numObjects → Fin I.numObjects, kemenyConsensusObj I y ≤ τ) ↔
      (∃ y : Fin I.numObjects → α, kemenyConsensusObj I y ≤ τ) := by
  refine ⟨?_, exists_fin_rank_le_of_linearOrder I τ⟩
  rintro ⟨y, hy⟩
  refine ⟨fun i ↦ e (y i), ?_⟩
  have hlt : ∀ i j : Fin I.numObjects, y i < y j ↔ e (y i) < e (y j) :=
    fun i j ↦ e.lt_iff_lt.symm
  rwa [← kemenyConsensusObj_eq_of_lt_iff I y (fun i ↦ e (y i)) hlt]

/-- Order-compression equivalence for any infinite linear order `α`: a Kemeny consensus of cost
at most `τ` exists in `Fin I.numObjects → Fin I.numObjects` if and only if one exists in
`Fin I.numObjects → α`. -/
theorem exists_fin_rank_le_iff_linearOrder {α : Type*} [LinearOrder α] [Infinite α]
    (I : KemenyConsensusInstance) (τ : ℝ) :
    (∃ y : Fin I.numObjects → Fin I.numObjects, kemenyConsensusObj I y ≤ τ) ↔
      (∃ y : Fin I.numObjects → α, kemenyConsensusObj I y ≤ τ) := by
  obtain ⟨S, hcard⟩ := Infinite.exists_subset_card_eq α I.numObjects
  let e : Fin I.numObjects ↪o α :=
    (S.orderIsoOfFin hcard).toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ S))
  exact exists_fin_rank_le_iff_of_orderEmbedding I τ e

/-- Specialization of order compression to `ℕ`-valued rankings. -/
theorem exists_fin_rank_le_iff_nat_rank (I : KemenyConsensusInstance) (τ : ℝ) :
    (∃ y : Fin I.numObjects → Fin I.numObjects, kemenyConsensusObj I y ≤ τ) ↔
      (∃ y : Fin I.numObjects → ℕ, kemenyConsensusObj I y ≤ τ) :=
  exists_fin_rank_le_iff_linearOrder I τ

/-! ### Section 2: Unary List Encoding, Injectivity, and Polynomial-Time Extractors -/

namespace KemenyConsensusInstance

/-- Flattened natural-number list representation of `I : KemenyConsensusInstance`:
`numObjects :: rankings.length :: thresholdNum :: thresholdDen :: encodedRankings`, where each
object rank `Option ℕ` is mapped to `0` (`none`) or `k + 1` (`some k`). -/
def toNatList (I : KemenyConsensusInstance) : List ℕ :=
  I.numObjects :: I.rankings.length :: I.thresholdNum :: I.thresholdDen ::
    I.rankings.flatMap fun b ↦
      (List.finRange I.numObjects).map fun i ↦ Option.elim (b i) 0 Nat.succ

/-- Definitional unfolding of `Computability.KemenyConsensusInstance.toNatList`. -/
lemma toNatList_def (I : KemenyConsensusInstance) :
    I.toNatList =
      I.numObjects :: I.rankings.length :: I.thresholdNum :: I.thresholdDen ::
        I.rankings.flatMap fun b ↦
          (List.finRange I.numObjects).map fun i ↦ Option.elim (b i) 0 Nat.succ := by
  rw [toNatList]

/-- Exact entry count of `I.toNatList`. -/
@[simp, grind =]
lemma length_toNatList (I : KemenyConsensusInstance) :
    I.toNatList.length = 4 + I.rankings.length * I.numObjects := by
  rw [toNatList_def]
  simp only [List.length_cons, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate, smul_eq_mul]
  omega

private lemma getElem?_flatMap_const_nat {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const_nat hf as k j hj

private lemma option_elim_succ_inj :
    Function.Injective (fun o : Option ℕ ↦ Option.elim o 0 Nat.succ)
  | none, none, _ => rfl
  | none, some _, h => by simp only [Option.elim_none, Option.elim_some] at h; omega
  | some _, none, h => by simp only [Option.elim_some, Option.elim_none] at h; omega
  | some a, some b, h => by
    simp only [Option.elim_some] at h
    exact congrArg some (Nat.succ.inj h)

/-- `KemenyConsensusInstance.toNatList` is injective (including when `numObjects = 0`). -/
theorem toNatList_injective : Function.Injective toNatList := by
  intro ⟨n₁, rs₁, p₁, q₁⟩ ⟨n₂, rs₂, p₂, q₂⟩ h
  simp only [toNatList_def, List.cons.injEq] at h
  obtain ⟨hn, hlen, hp, hq, hflat⟩ := h
  subst hn hp hq
  refine KemenyConsensusInstance.ext rfl ?_ rfl rfl
  refine heq_of_eq (List.ext_getElem hlen fun j hj₁ hj₂ ↦ ?_)
  funext i
  let row : (Fin n₁ → Option ℕ) → List ℕ :=
    fun b ↦ (List.finRange n₁).map fun k ↦ Option.elim (b k) 0 Nat.succ
  have hrow_len : ∀ b, (row b).length = n₁ := fun _ ↦ by simp [row]
  have hget₁ := getElem?_flatMap_const_nat hrow_len rs₁ j i.val i.isLt
  have hget₂ := getElem?_flatMap_const_nat hrow_len rs₂ j i.val i.isLt
  change (rs₁.flatMap row)[j * n₁ + i.val]? = _ at hget₁
  change (rs₂.flatMap row)[j * n₁ + i.val]? = _ at hget₂
  have hsome : some (Option.elim ((rs₁[j]'hj₁) i) 0 Nat.succ) =
      some (Option.elim ((rs₂[j]'hj₂) i) 0 Nat.succ) := by
    calc some (Option.elim ((rs₁[j]'hj₁) i) 0 Nat.succ)
        = (rs₁.flatMap row)[j * n₁ + i.val]? := by
          rw [hget₁, List.getElem?_eq_getElem hj₁, Option.bind_some]
          simp [row, i.isLt]
      _ = (rs₂.flatMap row)[j * n₁ + i.val]? := by rw [hflat]
      _ = some (Option.elim ((rs₂[j]'hj₂) i) 0 Nat.succ) := by
          rw [hget₂, List.getElem?_eq_getElem hj₂, Option.bind_some]
          simp [row, i.isLt]
  exact option_elim_succ_inj (Option.some.inj hsome)

end KemenyConsensusInstance

/-- Canonical prefix-free unary bit-string encoding of `I : KemenyConsensusInstance` via
`encodeUnaryNatList I.toNatList`. -/
def encodeKemenyConsensus (I : KemenyConsensusInstance) : List Bool :=
  encodeUnaryNatList I.toNatList

/-- Definitional unfolding of `Computability.encodeKemenyConsensus`. -/
lemma encodeKemenyConsensus_def (I : KemenyConsensusInstance) :
    encodeKemenyConsensus I = encodeUnaryNatList I.toNatList := by
  rw [encodeKemenyConsensus]

/-- Exact bit-length of `encodeKemenyConsensus I`. -/
@[simp, grind =]
lemma length_encodeKemenyConsensus (I : KemenyConsensusInstance) :
    (encodeKemenyConsensus I).length = 4 + I.rankings.length * I.numObjects + I.toNatList.sum := by
  rw [encodeKemenyConsensus_def, length_encodeUnaryNatList,
    KemenyConsensusInstance.length_toNatList]

/-- `encodeKemenyConsensus` is injective on `KemenyConsensusInstance`. -/
theorem encodeKemenyConsensus_injective : Function.Injective encodeKemenyConsensus :=
  encodeUnaryNatList_injective.comp KemenyConsensusInstance.toNatList_injective

/-- Viewing `KemenyConsensusInstance.toNatList` as a `encodeUnaryNatList`-encoded list is in
polynomial time. -/
theorem computableInPolyTime_toNatList_kemenyConsensus :
    ComputableInPolyTime encodeKemenyConsensus encodeUnaryNatList
      KemenyConsensusInstance.toNatList :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Indexed entry lookup `(I, idx) ↦ I.toNatList.getD idx 0` (in unary) is computable in
polynomial time. -/
theorem computableInPolyTime_toNatList_getD_kemenyConsensus :
    ComputableInPolyTime (encodeProdList encodeKemenyConsensus unaryUnit) unaryUnit
      (fun p ↦ p.1.toNatList.getD p.2 0) :=
  ((computableInPolyTime_fst encodeKemenyConsensus unaryUnit).comp
    computableInPolyTime_toNatList_kemenyConsensus |>.prodMk
    (computableInPolyTime_snd encodeKemenyConsensus unaryUnit)).comp
    computableInPolyTime_getD_unaryNatList

/-- Extracting `I.numObjects` (in unary) from `encodeKemenyConsensus I` is computable in
polynomial time. -/
theorem computableInPolyTime_numObjects_kemenyConsensus :
    ComputableInPolyTime encodeKemenyConsensus unaryUnit KemenyConsensusInstance.numObjects :=
  (((computableInPolyTime_id encodeKemenyConsensus).prodMk
    (computableInPolyTime_const encodeKemenyConsensus unaryUnit 0)).comp
    computableInPolyTime_toNatList_getD_kemenyConsensus).of_eq fun I ↦ by
      simp [KemenyConsensusInstance.toNatList_def]

/-- Extracting `I.rankings.length` (in unary) from `encodeKemenyConsensus I` is computable in
polynomial time. -/
theorem computableInPolyTime_numRankings_kemenyConsensus :
    ComputableInPolyTime encodeKemenyConsensus unaryUnit (fun I ↦ I.rankings.length) :=
  (((computableInPolyTime_id encodeKemenyConsensus).prodMk
    (computableInPolyTime_const encodeKemenyConsensus unaryUnit 1)).comp
    computableInPolyTime_toNatList_getD_kemenyConsensus).of_eq fun I ↦ by
      simp [KemenyConsensusInstance.toNatList_def]

/-- Extracting `I.thresholdNum` (in unary) from `encodeKemenyConsensus I` is computable in
polynomial time. -/
theorem computableInPolyTime_thresholdNum_kemenyConsensus :
    ComputableInPolyTime encodeKemenyConsensus unaryUnit KemenyConsensusInstance.thresholdNum :=
  (((computableInPolyTime_id encodeKemenyConsensus).prodMk
    (computableInPolyTime_const encodeKemenyConsensus unaryUnit 2)).comp
    computableInPolyTime_toNatList_getD_kemenyConsensus).of_eq fun I ↦ by
      simp [KemenyConsensusInstance.toNatList_def]

/-- Extracting `I.thresholdDen` (in unary) from `encodeKemenyConsensus I` is computable in
polynomial time. -/
theorem computableInPolyTime_thresholdDen_kemenyConsensus :
    ComputableInPolyTime encodeKemenyConsensus unaryUnit KemenyConsensusInstance.thresholdDen :=
  (((computableInPolyTime_id encodeKemenyConsensus).prodMk
    (computableInPolyTime_const encodeKemenyConsensus unaryUnit 3)).comp
    computableInPolyTime_toNatList_getD_kemenyConsensus).of_eq fun I ↦ by
      simp [KemenyConsensusInstance.toNatList_def]

/-! ### Section 3: Pairwise Partial Rankings and Non-Vacuity Witnesses -/

/-- Partial ranking on `Fin n` preferring object `u` (rank `0`) strictly over object `v`
(rank `1`) and leaving all other objects unranked (`none`). -/
def pairPartialRanking (n u v : ℕ) : Fin n → Option ℕ :=
  fun i ↦ if i.val = u then some 0 else if i.val = v then some 1 else none

/-- Definitional unfolding of `Computability.pairPartialRanking`. -/
lemma pairPartialRanking_def (n u v : ℕ) :
    pairPartialRanking n u v =
      fun i ↦ if i.val = u then some 0 else if i.val = v then some 1 else none := by
  funext i; rw [pairPartialRanking]

/-- Evaluation of `Computability.pairPartialRanking` at an index `i : Fin n`. -/
@[simp, grind =]
lemma pairPartialRanking_apply (n u v : ℕ) (i : Fin n) :
    pairPartialRanking n u v i =
      if i.val = u then some 0 else if i.val = v then some 1 else none := by
  rw [pairPartialRanking_def]

/-- Exact evaluation of `PaperLib.SocialChoice.npksDist` against `pairPartialRanking n u v` for any
complete ranking `y : Fin n → α` when `u < n`, `v < n`, and `u ≠ v`. -/
theorem npksDist_pairPartialRanking_eq {n u v : ℕ} (hu : u < n) (hv : v < n) (huv : u ≠ v)
    {α : Type*} [LinearOrder α] (y : Fin n → α) :
    PaperLib.SocialChoice.npksDist (pairPartialRanking n u v) (fun i ↦ some (y i)) =
      if y ⟨u, hu⟩ < y ⟨v, hv⟩ then 0
      else if y ⟨u, hu⟩ = y ⟨v, hv⟩ then (1 / 2 : ℝ) else 1 := by
  refine PaperLib.SocialChoice.npksDist_pair_eq (Fin.ne_of_val_ne huv) ?_ ?_
    (by decide : 0 < 1) ?_ y
  · simp
  · simp [huv.symm]
  · intro w hw
    by_cases hwu : w.val = u
    · left; exact Fin.ext hwu
    · by_cases hwv : w.val = v
      · right; exact Fin.ext hwv
      · simp [hwu, hwv] at hw

/-- Concrete positive Kemeny Consensus witness: two objects with one pairwise preference `0 ≺ 1`
and threshold `0 / 1`. -/
def yesWitnessKemenyConsensus : KemenyConsensusInstance :=
  ⟨2, [pairPartialRanking 2 0 1], 0, 1⟩

/-- Definitional unfolding of `Computability.yesWitnessKemenyConsensus`. -/
lemma yesWitnessKemenyConsensus_def :
    yesWitnessKemenyConsensus = ⟨2, [pairPartialRanking 2 0 1], 0, 1⟩ := by
  rw [yesWitnessKemenyConsensus]

/-- Concrete negative Kemeny Consensus witness: two objects with contradictory pairwise preferences
`0 ≺ 1` and `1 ≺ 0`, and threshold `1 / 2`. -/
def noWitnessKemenyConsensus : KemenyConsensusInstance :=
  ⟨2, [pairPartialRanking 2 0 1, pairPartialRanking 2 1 0], 1, 2⟩

/-- Definitional unfolding of `Computability.noWitnessKemenyConsensus`. -/
lemma noWitnessKemenyConsensus_def :
    noWitnessKemenyConsensus = ⟨2, [pairPartialRanking 2 0 1, pairPartialRanking 2 1 0], 1, 2⟩ := by
  rw [noWitnessKemenyConsensus]

/-- `yesWitnessKemenyConsensus` belongs to `kemenyConsensusLanguage`. -/
theorem yesWitnessKemenyConsensus_mem : yesWitnessKemenyConsensus ∈ kemenyConsensusLanguage := by
  rw [mem_kemenyConsensusLanguage_iff, yesWitnessKemenyConsensus_def]
  refine ⟨by decide, fun i ↦ i, ?_⟩
  rw [kemenyConsensusObj_def]
  dsimp only
  rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    npksDist_pairPartialRanking_eq (by decide : 0 < 2) (by decide : 1 < 2) (by decide : 0 ≠ 1)]
  norm_num

/-- `noWitnessKemenyConsensus` does not belong to `kemenyConsensusLanguage`. -/
theorem noWitnessKemenyConsensus_not_mem :
    noWitnessKemenyConsensus ∉ kemenyConsensusLanguage := by
  rw [mem_kemenyConsensusLanguage_iff, noWitnessKemenyConsensus_def]
  rintro ⟨_, y, hy⟩
  rw [kemenyConsensusObj_def] at hy
  dsimp only at hy
  rw [List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil,
    add_zero,
    npksDist_pairPartialRanking_eq (by decide : 0 < 2) (by decide : 1 < 2) (by decide : 0 ≠ 1),
    npksDist_pairPartialRanking_eq (by decide : 1 < 2) (by decide : 0 < 2) (by decide : 1 ≠ 0)]
    at hy
  split_ifs at hy <;>
    simp only [Fin.lt_def, Fin.ext_iff] at * <;>
    first | (norm_num at hy; done) | omega

/-- Non-vacuity: `kemenyConsensusLanguage` contains concrete yes- and no-instances. -/
theorem exists_mem_and_not_mem_kemenyConsensusLanguage :
    ∃ I₁ I₂ : KemenyConsensusInstance,
      I₁ ∈ kemenyConsensusLanguage ∧ I₂ ∉ kemenyConsensusLanguage :=
  ⟨yesWitnessKemenyConsensus, noWitnessKemenyConsensus,
    yesWitnessKemenyConsensus_mem, noWitnessKemenyConsensus_not_mem⟩

/-! ### Section 4: Karp Reduction from Vertex Cover and Strong $\mathrm{NP}$-Hardness -/

private def kcVertexRankings (n : ℕ) : List (Fin (2 * n) → Option ℕ) :=
  (List.finRange n).map fun v ↦ pairPartialRanking (2 * n) (2 * v.val) (2 * v.val + 1)

private noncomputable def kcEdgeRankings (G : SimpleGraph.FinGraph) :
    List (Fin (2 * G.1) → Option ℕ) :=
  let _ := Classical.decRel G.2.Adj
  (List.finRange G.1).flatMap fun u ↦
    (List.finRange G.1).flatMap fun v ↦
      if G.2.Adj u v then
        List.replicate (2 * G.1 + 2) (pairPartialRanking (2 * G.1) (2 * u.val + 1) (2 * v.val))
      else []

/-- Polynomial-time Karp reduction from `vertexCoverLanguage` (`SimpleGraph.FinGraph × ℕ`) to
`kemenyConsensusLanguage`. When `G.1 ≤ ℓ`, emits the trivial yes-instance `⟨0, [], 0, 1⟩`; when
`ℓ < n`, constructs `2 * n` objects `(2v, 2v + 1)` with one vertex ranking `(2v, 2v + 1)` per
vertex `v` and `(2n + 2)` copies of the edge ranking `(2u + 1, 2v)` for every ordered adjacent
pair `(u, v)`, with threshold `ℓ / 1`. -/
noncomputable def vertexCoverToKemenyConsensus (I : SimpleGraph.FinGraph × ℕ) :
    KemenyConsensusInstance :=
  if I.1.1 ≤ I.2 then ⟨0, [], 0, 1⟩
  else
    let _ := Classical.decRel I.1.2.Adj
    let vertexRankings :=
      (List.finRange I.1.1).map fun v ↦ pairPartialRanking (2 * I.1.1) (2 * v.val) (2 * v.val + 1)
    let edgeRankings :=
      (List.finRange I.1.1).flatMap fun u ↦
        (List.finRange I.1.1).flatMap fun v ↦
          if I.1.2.Adj u v then
            List.replicate (2 * I.1.1 + 2)
              (pairPartialRanking (2 * I.1.1) (2 * u.val + 1) (2 * v.val))
          else []
    ⟨2 * I.1.1, vertexRankings ++ edgeRankings, I.2, 1⟩

/-- Definitional unfolding of `Computability.vertexCoverToKemenyConsensus`. -/
lemma vertexCoverToKemenyConsensus_def (I : SimpleGraph.FinGraph × ℕ) :
    vertexCoverToKemenyConsensus I =
      if I.1.1 ≤ I.2 then ⟨0, [], 0, 1⟩
      else
        let _ := Classical.decRel I.1.2.Adj
        let vertexRankings :=
          (List.finRange I.1.1).map fun v ↦ pairPartialRanking (2 * I.1.1) (2 * v.val)
              (2 * v.val + 1)
        let edgeRankings :=
          (List.finRange I.1.1).flatMap fun u ↦
            (List.finRange I.1.1).flatMap fun v ↦
              if I.1.2.Adj u v then
                List.replicate (2 * I.1.1 + 2)
                  (pairPartialRanking (2 * I.1.1) (2 * u.val + 1) (2 * v.val))
              else []
        ⟨2 * I.1.1, vertexRankings ++ edgeRankings, I.2, 1⟩ := by
  rw [vertexCoverToKemenyConsensus]

private lemma sum_map_flatMap_real {α β : Type*} (L : List α) (g : α → List β) (f : β → ℝ) :
    ((L.flatMap g).map f).sum = (L.map fun x ↦ ((g x).map f).sum).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih]

private lemma sum_map_finRange_real {n : ℕ} (f : Fin n → ℝ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_def]

private lemma kemenyConsensusObj_kc_split {n : ℕ} {G : SimpleGraph (Fin n)} {ℓ : ℕ}
    {α : Type*} [LinearOrder α] (y : Fin (2 * n) → α) :
    let J : KemenyConsensusInstance :=
      ⟨2 * n, kcVertexRankings n ++ kcEdgeRankings ⟨n, G⟩, ℓ, 1⟩
    kemenyConsensusObj J y =
      (∑ v : Fin n,
        PaperLib.SocialChoice.npksDist (pairPartialRanking (2 * n) (2 * v.val) (2 * v.val + 1))
          (fun i ↦ some (y i))) +
      ∑ u : Fin n, ∑ v : Fin n,
        let _ := Classical.decRel G.Adj
        if G.Adj u v then
          ((2 * n + 2 : ℕ) : ℝ) *
            PaperLib.SocialChoice.npksDist (pairPartialRanking (2 * n) (2 * u.val + 1) (2 * v.val))
              (fun i ↦ some (y i))
        else 0 := by
  classical
  dsimp only
  rw [kemenyConsensusObj_def]
  dsimp only
  rw [List.map_append, List.sum_append]
  congr 1
  · rw [kcVertexRankings, List.map_map, sum_map_finRange_real]; rfl
  · rw [kcEdgeRankings, sum_map_flatMap_real]
    simp_rw [sum_map_flatMap_real]
    rw [sum_map_finRange_real]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [sum_map_finRange_real]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : G.Adj u v
    · simp [huv, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    · simp [huv]

/-- Exact soundness and completeness of `vertexCoverToKemenyConsensus`:
`vertexCoverToKemenyConsensus I ∈ kemenyConsensusLanguage` if and only if
`I ∈ vertexCoverLanguage`. -/
theorem vertexCoverToKemenyConsensus_mem_iff (I : SimpleGraph.FinGraph × ℕ) :
    vertexCoverToKemenyConsensus I ∈ kemenyConsensusLanguage ↔ I ∈ vertexCoverLanguage := by
  classical
  rcases I with ⟨⟨n, G⟩, ℓ⟩
  by_cases hle : n ≤ ℓ
  · rw [vertexCoverToKemenyConsensus_def]
    simp only [hle, ↓reduceIte]
    refine iff_of_true ?_ (univ_mem_vertexCoverLanguage_of_le hle)
    rw [mem_kemenyConsensusLanguage_iff]
    refine ⟨by decide, Fin.elim0, ?_⟩
    simp [kemenyConsensusObj_def]
  · have hlt : ℓ < n := Nat.lt_of_not_ge hle
    have hkc_eq : vertexCoverToKemenyConsensus (⟨n, G⟩, ℓ) =
        ⟨2 * n, kcVertexRankings n ++ kcEdgeRankings ⟨n, G⟩, ℓ, 1⟩ := by
      rw [vertexCoverToKemenyConsensus_def]
      simp only [hle, ↓reduceIte, kcVertexRankings, kcEdgeRankings]
    rw [hkc_eq, mem_kemenyConsensusLanguage_iff]
    dsimp only
    rw [Nat.cast_one, div_one]
    simp only [Nat.zero_lt_succ, true_and]
    constructor
    · rintro ⟨y, hy⟩
      have hobj := kemenyConsensusObj_kc_split (G := G) (ℓ := ℓ) y
      rw [hobj] at hy
      have hv_nonneg : 0 ≤ ∑ v : Fin n,
          PaperLib.SocialChoice.npksDist (pairPartialRanking (2 * n) (2 * v.val) (2 * v.val + 1))
            (fun i ↦ some (y i)) :=
        Finset.sum_nonneg fun _ _ ↦ PaperLib.SocialChoice.npksDist_nonneg _ _
      have he_term_nonneg : ∀ u v : Fin n, 0 ≤ if G.Adj u v then ((2 * n + 2 : ℕ) : ℝ) *
          PaperLib.SocialChoice.npksDist (pairPartialRanking (2 * n) (2 * u.val + 1) (2 * v.val))
            (fun i ↦ some (y i)) else 0 := fun u v ↦ by
        split_ifs
        · exact mul_nonneg (by positivity) (PaperLib.SocialChoice.npksDist_nonneg _ _)
        · exact le_rfl
      have hedge_lt : ∀ u v : Fin n, G.Adj u v →
          y ⟨2 * u.val + 1, by omega⟩ < y ⟨2 * v.val, by omega⟩ := by
        intro u v huv
        by_contra hnot
        have hd_ge : (1 / 2 : ℝ) ≤
            PaperLib.SocialChoice.npksDist (pairPartialRanking (2 * n) (2 * u.val + 1) (2 * v.val))
              (fun i ↦ some (y i)) := by
          rw [npksDist_pairPartialRanking_eq (by omega) (by omega) (by omega)]
          simp only [hnot, ↓reduceIte]
          split_ifs <;> norm_num
        have hterm_ge : (n : ℝ) + 1 ≤
            if G.Adj u v then ((2 * n + 2 : ℕ) : ℝ) *
              PaperLib.SocialChoice.npksDist (pairPartialRanking (2 * n) (2 * u.val +
                  1) (2 * v.val))
                (fun i ↦ some (y i)) else 0 := by
          simp only [huv, ↓reduceIte]
          have hmul : ((2 * n + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ≤ ((2 * n + 2 : ℕ) : ℝ) *
              PaperLib.SocialChoice.npksDist (pairPartialRanking (2 * n) (2 * u.val +
                  1) (2 * v.val))
                (fun i ↦ some (y i)) :=
            mul_le_mul_of_nonneg_left hd_ge (by positivity)
          have hhalf : ((2 * n + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) = (n : ℝ) + 1 := by
            push_cast; ring
          exact hhalf ▸ hmul
        have hsingle_inner : (if G.Adj u v then ((2 * n + 2 : ℕ) : ℝ) *
            PaperLib.SocialChoice.npksDist (pairPartialRanking (2 * n) (2 * u.val + 1) (2 * v.val))
              (fun i ↦ some (y i)) else 0) ≤
            ∑ v' : Fin n, if G.Adj u v' then ((2 * n + 2 : ℕ) : ℝ) *
              PaperLib.SocialChoice.npksDist (pairPartialRanking (2 * n) (2 * u.val +
                  1) (2 * v'.val))
                (fun i ↦ some (y i)) else 0 :=
          Finset.single_le_sum (fun v' _ ↦ he_term_nonneg u v') (Finset.mem_univ v)
        have hsingle_outer : (∑ v' : Fin n, if G.Adj u v' then ((2 * n + 2 : ℕ) : ℝ) *
            PaperLib.SocialChoice.npksDist (pairPartialRanking (2 * n) (2 * u.val + 1) (2 * v'.val))
              (fun i ↦ some (y i)) else 0) ≤
            ∑ u' : Fin n, ∑ v' : Fin n, if G.Adj u' v' then ((2 * n + 2 : ℕ) : ℝ) *
              PaperLib.SocialChoice.npksDist (pairPartialRanking (2 * n) (2 * u'.val +
                  1) (2 * v'.val))
                (fun i ↦ some (y i)) else 0 :=
          Finset.single_le_sum (fun u' _ ↦ Finset.sum_nonneg fun v' _ ↦ he_term_nonneg u' v')
            (Finset.mem_univ u)
        have hℓn : (ℓ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
        linarith
      let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦
        y ⟨2 * v.val + 1, by omega⟩ < y ⟨2 * v.val, by omega⟩
      have hcov : G.IsVertexCover (S : Set (Fin n)) := by
        intro u v huv
        by_contra hneither
        simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ,
          true_and, not_or] at hneither
        have hu : y ⟨2 * u.val, by omega⟩ ≤ y ⟨2 * u.val + 1, by omega⟩ :=
          le_of_not_gt hneither.1
        have hv : y ⟨2 * v.val, by omega⟩ ≤ y ⟨2 * v.val + 1, by omega⟩ :=
          le_of_not_gt hneither.2
        have huv' := hedge_lt u v huv
        have hvu' := hedge_lt v u ((G.adj_comm u v).mp huv)
        exact lt_irrefl _ (lt_of_le_of_lt hu (lt_trans huv' (lt_of_le_of_lt hv hvu')))
      have he_nonneg : 0 ≤ ∑ u : Fin n, ∑ v : Fin n,
          if G.Adj u v then ((2 * n + 2 : ℕ) : ℝ) *
            PaperLib.SocialChoice.npksDist (pairPartialRanking (2 * n) (2 * u.val + 1) (2 * v.val))
              (fun i ↦ some (y i)) else 0 :=
        Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ he_term_nonneg u v
      have hS_le : (S.card : ℝ) ≤ (ℓ : ℝ) := by
        have hsum_ge : (S.card : ℝ) ≤ ∑ v : Fin n,
            PaperLib.SocialChoice.npksDist (pairPartialRanking (2 * n) (2 * v.val) (2 * v.val + 1))
              (fun i ↦ some (y i)) := by
          have hsub : ∑ v ∈ S, (1 : ℝ) ≤ ∑ v : Fin n,
              PaperLib.SocialChoice.npksDist (pairPartialRanking (2 * n) (2 * v.val)
                  (2 * v.val + 1))
                (fun i ↦ some (y i)) := by
            calc ∑ v ∈ S, (1 : ℝ)
                = ∑ v ∈ S,
                    PaperLib.SocialChoice.npksDist
                      (pairPartialRanking (2 * n) (2 * v.val) (2 * v.val + 1))
                      (fun i ↦ some (y i)) := by
                  refine Finset.sum_congr rfl fun v hv ↦ ?_
                  have hvlt : y ⟨2 * v.val + 1, by omega⟩ < y ⟨2 * v.val, by omega⟩ :=
                    (Finset.mem_filter.mp hv).2
                  rw [npksDist_pairPartialRanking_eq (by omega) (by omega) (by omega)]
                  simp [hvlt.not_gt, hvlt.ne']
              _ ≤ ∑ v : Fin n,
                    PaperLib.SocialChoice.npksDist
                      (pairPartialRanking (2 * n) (2 * v.val) (2 * v.val + 1))
                      (fun i ↦ some (y i)) :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ ↦
                    PaperLib.SocialChoice.npksDist_nonneg _ _
          simpa [Finset.sum_const, nsmul_eq_mul] using hsub
        linarith
      exact (mem_vertexCoverLanguage_iff.mpr ⟨S, hcov, by exact_mod_cast hS_le⟩)
    · rw [mem_vertexCoverLanguage_iff]
      rintro ⟨S, hcov, hScard⟩
      dsimp only at hcov hScard
      let J : KemenyConsensusInstance :=
        ⟨2 * n, kcVertexRankings n ++ kcEdgeRankings ⟨n, G⟩, ℓ, 1⟩
      rw [exists_fin_rank_le_iff_nat_rank J (ℓ : ℝ)]
      let h : Fin (2 * n) → ℕ := fun i ↦
        if h0 : i.val % 2 = 0 then
          if (⟨i.val / 2, by omega⟩ : Fin n) ∈ S then 3 else 1
        else
          if (⟨i.val / 2, by omega⟩ : Fin n) ∈ S then 0 else 2
      have h_even : ∀ v : Fin n, h ⟨2 * v.val, by omega⟩ = if v ∈ S then 3 else 1 := fun v ↦ by
        have hmod : (2 * v.val) % 2 = 0 := by omega
        have hdiv : (⟨(2 * v.val) / 2, by omega⟩ : Fin n) = v := Fin.ext (by simp)
        simp only [h, hmod, ↓reduceDIte, hdiv]
      have h_odd : ∀ v : Fin n, h ⟨2 * v.val + 1, by omega⟩ = if v ∈ S then 0 else 2 := fun v ↦ by
        have hmod : (2 * v.val + 1) % 2 ≠ 0 := by omega
        have hdiv : (⟨(2 * v.val + 1) / 2, by omega⟩ : Fin n) = v :=
          Fin.ext (show (2 * v.val + 1) / 2 = v.val by omega)
        simp only [h, hmod, ↓reduceDIte, hdiv]
      refine ⟨h, ?_⟩
      rw [kemenyConsensusObj_kc_split (G := G) (ℓ := ℓ) h]
      have hedge_zero : ∑ u : Fin n, ∑ v : Fin n,
          (if G.Adj u v then ((2 * n + 2 : ℕ) : ℝ) *
            PaperLib.SocialChoice.npksDist (pairPartialRanking (2 * n) (2 * u.val + 1) (2 * v.val))
              (fun i ↦ some (h i)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
        split_ifs with huv
        · have hlt_uv : h ⟨2 * u.val + 1, by omega⟩ < h ⟨2 * v.val, by omega⟩ := by
            rw [h_odd u, h_even v]
            rcases hcov huv with hu | hv
            · have hu' : u ∈ S := Finset.mem_coe.mp hu
              by_cases hv' : v ∈ S <;> simp [hu', hv']
            · have hv' : v ∈ S := Finset.mem_coe.mp hv
              by_cases hu' : u ∈ S <;> simp [hu', hv']
          rw [npksDist_pairPartialRanking_eq (by omega) (by omega) (by omega)]
          simp [hlt_uv]
        · rfl
      have hvert_sum : (∑ v : Fin n,
          PaperLib.SocialChoice.npksDist (pairPartialRanking (2 * n) (2 * v.val) (2 * v.val + 1))
            (fun i ↦ some (h i))) = (S.card : ℝ) := by
        calc (∑ v : Fin n,
              PaperLib.SocialChoice.npksDist (pairPartialRanking (2 * n) (2 * v.val)
                  (2 * v.val + 1))
                (fun i ↦ some (h i)))
            = ∑ v : Fin n, if v ∈ S then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [npksDist_pairPartialRanking_eq (by omega) (by omega) (by omega),
                h_even v, h_odd v]
              by_cases hv : v ∈ S <;> simp [hv]
          _ = (S.card : ℝ) := by
              simp [Finset.sum_ite_mem]
      rw [hedge_zero, add_zero, hvert_sum]
      exact_mod_cast hScard

section PolyCombinators

variable {α αΓ : Type} {ea : α → List αΓ}

private lemma pfst {β βΓ : Type} [Finite αΓ] [Finite βΓ] {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {β βΓ : Type} [Finite αΓ] [Finite βΓ] {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {β βΓ : Type} [Finite αΓ] {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma poly_pairRankingTokens [Finite αΓ]
    {fm fa fb : α → ℕ}
    (hm : ComputableInPolyTime ea unaryUnit fm)
    (ha : ComputableInPolyTime ea unaryUnit fa)
    (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (List.range (fm x)).flatMap fun i ↦
        if i = fa x then encodeUnaryNat 1
        else if i = fb x then encodeUnaryNat 2 else encodeUnaryNat 0) := by
  let enc' := encodeProdList ea unaryUnit
  have hcell : ComputableInPolyTime enc' (id : List Bool → List Bool)
      (fun q : α × ℕ ↦
        if decide (q.2 = fa q.1) then encodeUnaryNat 1
        else if decide (q.2 = fb q.1) then encodeUnaryNat 2 else encodeUnaryNat 0) :=
    ComputableInPolyTime.ite (peq psnd (pfst.comp ha)) (pconst (encodeUnaryNat 1))
      (ComputableInPolyTime.ite (peq psnd (pfst.comp hb)) (pconst (encodeUnaryNat 2))
        (pconst (encodeUnaryNat 0)))
  exact (hm.build_flatMap_bool hcell).of_eq fun x ↦ by
    refine List.flatMap_congr fun i _ ↦ ?_
    simp

end PolyCombinators

private lemma flatMap_finRange_eq_range_kc {β : Type*} (n : ℕ) (f : Fin n → List β)
    (g : ℕ → List β) (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]
  exact List.flatMap_congr fun i _ ↦ h i

private lemma list_range_add_kc (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private lemma flatMap_range_mul_kc {β : Type*} (k n : ℕ) (F : ℕ → ℕ → List β) :
    (List.range (k * n)).flatMap (fun idx ↦ F (idx / n) (idx % n)) =
      (List.range k).flatMap (fun u ↦ (List.range n).flatMap (fun v ↦ F u v)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_one_mul, list_range_add_kc, List.flatMap_append, ih, List.range_succ,
      List.flatMap_append, List.flatMap_singleton]
    congr 1
    rw [List.flatMap_map]
    refine List.flatMap_congr fun v hv ↦ ?_
    have hvn : v < n := List.mem_range.mp hv
    have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le v) hvn
    have hcomm : k * n + v = v + n * k := by rw [Nat.mul_comm k n]; omega
    rw [hcomm, Nat.add_mul_div_left v k hn_pos, Nat.div_eq_of_lt hvn, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hvn]

private lemma flatMap_replicate_eq_range_kc {α : Type*} (m : ℕ) (a : α) (f : α → List Bool) :
    (List.replicate m a).flatMap f = (List.range m).flatMap (fun _ ↦ f a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ', List.flatMap_append, List.flatMap_singleton, ih,
      List.range_succ, List.flatMap_append, List.flatMap_singleton]

private lemma filter_range_mul_eq_sum_kc (k n : ℕ) (p : ℕ → ℕ → Bool) :
    ((List.range (k * n)).filter (fun idx ↦ p (idx / n) (idx % n))).length =
      ((List.range k).map fun u ↦ ((List.range n).filter (fun v ↦ p u v)).length).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_one_mul, list_range_add_kc, List.filter_append, List.length_append, ih,
      List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    congr 1
    rw [List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr fun v hv ↦ ?_
    have hvn : v < n := List.mem_range.mp hv
    have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le v) hvn
    have hcomm : k * n + v = v + n * k := by rw [Nat.mul_comm k n]; omega
    dsimp only [Function.comp_def]
    rw [hcomm, Nat.add_mul_div_left v k hn_pos, Nat.div_eq_of_lt hvn, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hvn]

private lemma kcEdgeRankings_length (G : SimpleGraph.FinGraph) :
    (kcEdgeRankings G).length =
      ((List.range (G.1 * G.1)).filter
        (fun idx ↦ (SimpleGraph.encodeFinGraph G).getD idx false)).length * (2 * G.1 + 2) := by
  classical
  have hlen : (kcEdgeRankings G).length =
      ((List.finRange G.1).map fun u ↦
        ((List.finRange G.1).map fun v ↦
          let _ := Classical.decRel G.2.Adj
          if G.2.Adj u v then 2 * G.1 + 2 else 0).sum).sum := by
    rw [kcEdgeRankings]
    simp only [List.length_flatMap]
    congr 1
    refine List.map_congr_left fun u _ ↦ ?_
    congr 1
    refine List.map_congr_left fun v _ ↦ ?_
    split_ifs <;> simp
  have hsum_range : ∀ (L : List ℕ) (q : ℕ → Bool) (c : ℕ),
      (L.map fun x ↦ if q x then c else 0).sum = (L.filter q).length * c := by
    intro L q c
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases hqx : q x <;> simp [ih, Nat.add_one_mul]; omega
  let pAdj : ℕ → ℕ → Bool := fun u v ↦
    if h : u < G.1 ∧ v < G.1 then
      let _ := Classical.decRel G.2.Adj
      decide (G.2.Adj ⟨u, h.1⟩ ⟨v, h.2⟩)
    else false
  have hflt : (List.range (G.1 * G.1)).filter
      (fun idx ↦ (SimpleGraph.encodeFinGraph G).getD idx false) =
      (List.range (G.1 * G.1)).filter (fun idx ↦ pAdj (idx / G.1) (idx % G.1)) := by
    refine List.filter_congr fun idx hidx ↦ ?_
    have hidx_lt : idx < G.1 * G.1 := List.mem_range.mp hidx
    have hn_pos : 0 < G.1 := by
      rcases eq_or_ne G.1 0 with h0 | hpos
      · simp [h0] at hidx_lt
      · exact Nat.pos_of_ne_zero hpos
    have hu : idx / G.1 < G.1 := Nat.div_lt_of_lt_mul hidx_lt
    have hv : idx % G.1 < G.1 := Nat.mod_lt idx hn_pos
    have hdivmod : idx / G.1 * G.1 + idx % G.1 = idx := by
      have hdm := Nat.div_add_mod idx G.1
      have hcomm : idx / G.1 * G.1 = G.1 * (idx / G.1) := Nat.mul_comm _ _
      omega
    have hget : (SimpleGraph.encodeFinGraph G).getD (idx / G.1 * G.1 + idx % G.1) false =
        let _ := Classical.decRel G.2.Adj
        decide (G.2.Adj ⟨idx / G.1, hu⟩ ⟨idx % G.1, hv⟩) := by
      rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
      let f : Fin G.1 → List Bool := fun a ↦ (List.finRange G.1).map fun b ↦ decide (G.2.Adj a b)
      have hfl : ∀ a, (f a).length = G.1 := fun _ ↦ by simp [f]
      rw [KemenyConsensusInstance.getElem?_flatMap_const_nat hfl _ (idx / G.1) (idx % G.1) hv]
      simp [f, hu, hv]
    rw [hdivmod] at hget
    simp only [pAdj, hu, hv, and_self, ↓reduceDIte, hget]
  rw [hlen, hflt, filter_range_mul_eq_sum_kc]
  have hleft :
      ((List.finRange G.1).map fun u ↦
        ((List.finRange G.1).map fun v ↦
          let _ := Classical.decRel G.2.Adj
          if G.2.Adj u v then 2 * G.1 + 2 else 0).sum).sum =
      ((List.range G.1).map fun u ↦
        ((List.range G.1).filter fun v ↦ pAdj u v).length * (2 * G.1 + 2)).sum := by
    have hm : ∀ (n : ℕ) (f : Fin n → ℕ) (g : ℕ → ℕ), (∀ i : Fin n, f i = g i.val) →
        (List.finRange n).map f = (List.range n).map g := fun n f g h ↦ by
      have hfin : (List.finRange n).map Fin.val = List.range n :=
        List.ext_getElem (by simp) fun i hi _ ↦ by simp
      rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i
    rw [hm G.1 _ (fun u ↦
      ((List.range G.1).filter fun v ↦ pAdj u v).length * (2 * G.1 + 2)) fun u ↦ ?_]
    rw [hm G.1 _ (fun v ↦ if pAdj u.val v then 2 * G.1 + 2 else 0) fun v ↦ by
      simp [pAdj, u.isLt, v.isLt]]
    exact hsum_range (List.range G.1) (pAdj u.val) (2 * G.1 + 2)
  have hsum_mul : ∀ (L : List ℕ) (c : ℕ), (L.map (· * c)).sum = L.sum * c := fun L c ↦ by
    induction L with
    | nil => simp
    | cons a as ih => simp [ih, Nat.add_mul]
  have hcomp :
      ((List.range G.1).map fun u ↦
        ((List.range G.1).filter fun v ↦ pAdj u v).length * (2 * G.1 + 2)) =
      ((List.range G.1).map fun u ↦
        ((List.range G.1).filter fun v ↦ pAdj u v).length).map (· * (2 * G.1 + 2)) := by
    rw [List.map_map]; rfl
  rw [hleft, hcomp, hsum_mul]

/-- `vertexCoverToKemenyConsensus` is computable in polynomial time from `encodeIndependentSet` to
`encodeKemenyConsensus`. -/
theorem computableInPolyTime_vertexCoverToKemenyConsensus :
    ComputableInPolyTime encodeIndependentSet encodeKemenyConsensus
      vertexCoverToKemenyConsensus := by
  let enc := encodeIndependentSet
  let enc1 := encodeProdList enc unaryUnit
  have hn : ComputableInPolyTime enc unaryUnit (fun I : SimpleGraph.FinGraph × ℕ ↦ I.1.1) :=
    computableInPolyTime_numVertices_independentSet
  have hℓ : ComputableInPolyTime enc unaryUnit (fun I : SimpleGraph.FinGraph × ℕ ↦ I.2) :=
    computableInPolyTime_target_independentSet
  have hGbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun I : SimpleGraph.FinGraph × ℕ ↦ SimpleGraph.encodeFinGraph I.1) :=
    computableInPolyTime_graph_independentSet.comp
      ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hcond := ple hn hℓ
  have h2n : ComputableInPolyTime enc unaryUnit (fun I : SimpleGraph.FinGraph × ℕ ↦ 2 * I.1.1) :=
    pmul (pconst 2) hn
  have h2n2 : ComputableInPolyTime enc unaryUnit
      (fun I : SimpleGraph.FinGraph × ℕ ↦ 2 * I.1.1 + 2) :=
    padd h2n (pconst 2)
  have hnsq : ComputableInPolyTime enc unaryUnit
      (fun I : SimpleGraph.FinGraph × ℕ ↦ I.1.1 * I.1.1) :=
    pmul hn hn
  have hNumDirEdges : ComputableInPolyTime enc unaryUnit
      (fun I : SimpleGraph.FinGraph × ℕ ↦
        ((List.range (I.1.1 * I.1.1)).filter
          fun idx ↦ (SimpleGraph.encodeFinGraph I.1).getD idx false).length) :=
    hnsq.count_lt (pgetD (pfst.comp hGbits) psnd)
  have hNumRankings : ComputableInPolyTime enc unaryUnit
      (fun I : SimpleGraph.FinGraph × ℕ ↦
        I.1.1 +
          ((List.range (I.1.1 * I.1.1)).filter
            fun idx ↦ (SimpleGraph.encodeFinGraph I.1).getD idx false).length *
              (2 * I.1.1 + 2)) :=
    padd hn (pmul hNumDirEdges h2n2)
  have hHdr : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun I : SimpleGraph.FinGraph × ℕ ↦
        encodeUnaryNat (2 * I.1.1) ++
          encodeUnaryNat (I.1.1 +
            ((List.range (I.1.1 * I.1.1)).filter
              fun idx ↦ (SimpleGraph.encodeFinGraph I.1).getD idx false).length *
                (2 * I.1.1 + 2)) ++
          encodeUnaryNat I.2 ++
          encodeUnaryNat 1) :=
    papp (papp (papp (h2n.comp computableInPolyTime_encodeUnaryNat)
      (hNumRankings.comp computableInPolyTime_encodeUnaryNat))
      (hℓ.comp computableInPolyTime_encodeUnaryNat)) (pconst (encodeUnaryNat 1))
  have hVertStep : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p : (SimpleGraph.FinGraph × ℕ) × ℕ ↦
        (List.range (2 * p.1.1.1)).flatMap fun i ↦
          if i = 2 * p.2 then encodeUnaryNat 1
          else if i = 2 * p.2 + 1 then encodeUnaryNat 2 else encodeUnaryNat 0) :=
    poly_pairRankingTokens (pfst.comp h2n) (pmul (pconst 2) psnd)
      (padd (pmul (pconst 2) psnd) (pconst 1))
  have hVerts : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun I : SimpleGraph.FinGraph × ℕ ↦
        (List.range I.1.1).flatMap fun v ↦
          (List.range (2 * I.1.1)).flatMap fun i ↦
            if i = 2 * v then encodeUnaryNat 1
            else if i = 2 * v + 1 then encodeUnaryNat 2 else encodeUnaryNat 0) :=
    hn.build_flatMap_bool hVertStep
  have hn1 : ComputableInPolyTime enc1 unaryUnit
      (fun p : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ p.1.1.1) := pfst.comp hn
  have h2n1 : ComputableInPolyTime enc1 unaryUnit
      (fun p : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ 2 * p.1.1.1) := pfst.comp h2n
  have h2n2_1 : ComputableInPolyTime enc1 unaryUnit
      (fun p : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ 2 * p.1.1.1 + 2) := pfst.comp h2n2
  have hBlock : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p : (SimpleGraph.FinGraph × ℕ) × ℕ ↦
        (List.range (2 * p.1.1.1)).flatMap fun i ↦
          if i = 2 * (p.2 / p.1.1.1) + 1 then encodeUnaryNat 1
          else if i = 2 * (p.2 % p.1.1.1) then encodeUnaryNat 2 else encodeUnaryNat 0) :=
    poly_pairRankingTokens h2n1
      (padd (pmul (pconst 2) (pdiv psnd hn1)) (pconst 1))
      (pmul (pconst 2) (pmod psnd hn1))
  have hCopies : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p : (SimpleGraph.FinGraph × ℕ) × ℕ ↦
        (List.range (2 * p.1.1.1 + 2)).flatMap fun _ ↦
          (List.range (2 * p.1.1.1)).flatMap fun i ↦
            if i = 2 * (p.2 / p.1.1.1) + 1 then encodeUnaryNat 1
            else if i = 2 * (p.2 % p.1.1.1) then encodeUnaryNat 2 else encodeUnaryNat 0) :=
    h2n2_1.build_flatMap_bool (pfst.comp hBlock)
  have hEdgeChunk : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p : (SimpleGraph.FinGraph × ℕ) × ℕ ↦
        if (SimpleGraph.encodeFinGraph p.1.1).getD p.2 false then
          (List.range (2 * p.1.1.1 + 2)).flatMap fun _ ↦
            (List.range (2 * p.1.1.1)).flatMap fun i ↦
              if i = 2 * (p.2 / p.1.1.1) + 1 then encodeUnaryNat 1
              else if i = 2 * (p.2 % p.1.1.1) then encodeUnaryNat 2 else encodeUnaryNat 0
        else []) :=
    ComputableInPolyTime.ite (pgetD (pfst.comp hGbits) psnd) hCopies (pconst [])
  have hEdges : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun I : SimpleGraph.FinGraph × ℕ ↦
        (List.range (I.1.1 * I.1.1)).flatMap fun idx ↦
          if (SimpleGraph.encodeFinGraph I.1).getD idx false then
            (List.range (2 * I.1.1 + 2)).flatMap fun _ ↦
              (List.range (2 * I.1.1)).flatMap fun i ↦
                if i = 2 * (idx / I.1.1) + 1 then encodeUnaryNat 1
                else if i = 2 * (idx % I.1.1) then encodeUnaryNat 2 else encodeUnaryNat 0
          else []) :=
    hnsq.build_flatMap_bool hEdgeChunk
  have hElse := papp hHdr (papp hVerts hEdges)
  have hThen : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun _ : SimpleGraph.FinGraph × ℕ ↦ encodeKemenyConsensus ⟨0, [], 0, 1⟩) :=
    pconst (encodeKemenyConsensus ⟨0, [], 0, 1⟩)
  refine (ComputableInPolyTime.ite hcond hThen hElse).of_encode_eq fun ⟨⟨n, G⟩, ℓ⟩ ↦ ?_
  by_cases hle : n ≤ ℓ
  · rw [vertexCoverToKemenyConsensus_def]
    simp [hle]
  · classical
    rw [vertexCoverToKemenyConsensus_def]
    simp only [hle, ↓reduceIte, decide_false, Bool.false_eq_true]
    rw [encodeKemenyConsensus_def, encodeUnaryNatList_def, KemenyConsensusInstance.toNatList_def]
    dsimp only
    rw [List.length_append, List.length_map, List.length_finRange]
    have hEdgeLen :
        ((List.finRange n).flatMap fun u ↦ (List.finRange n).flatMap fun v ↦
          let _ := Classical.decRel G.Adj
          if G.Adj u v then List.replicate (2 * n + 2)
            (pairPartialRanking (2 * n) (2 * u.val + 1) (2 * v.val)) else []).length =
          ((List.range (n * n)).filter
            fun idx ↦ (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD idx false).length *
              (2 * n + 2) := by
      have h := kcEdgeRankings_length ⟨n, G⟩
      simpa [kcEdgeRankings] using h
    simp only [List.flatMap_cons, List.flatMap_assoc, List.flatMap_append, List.append_assoc]
    congr 1
    congr 1
    · simp only [hEdgeLen]
    congr 2
    have hpair_enc : ∀ a b : ℕ,
        ((List.finRange (2 * n)).map fun i ↦
          Option.elim (pairPartialRanking (2 * n) a b i) 0 Nat.succ).flatMap encodeUnaryNat =
          (List.range (2 * n)).flatMap fun i ↦
            if i = a then encodeUnaryNat 1
            else if i = b then encodeUnaryNat 2 else encodeUnaryNat 0 := fun a b ↦ by
      rw [List.flatMap_map]
      refine flatMap_finRange_eq_range_kc (2 * n) _ _ fun i ↦ ?_
      by_cases hia : i.val = a
      · simp [pairPartialRanking_apply, hia]
      · by_cases hib : i.val = b
        · have hba : b ≠ a := fun hba ↦ hia (hib.trans hba)
          simp [pairPartialRanking_apply, hib, hba]
        · simp [pairPartialRanking_apply, hia, hib]
    congr 1
    · rw [List.flatMap_map]
      refine flatMap_finRange_eq_range_kc n _ _ fun v ↦ ?_
      exact hpair_enc (2 * v.val) (2 * v.val + 1)
    · have hF :
          ((List.finRange n).flatMap fun u ↦
            (List.finRange n).flatMap fun v ↦
              let _ := Classical.decRel G.Adj
              (if G.Adj u v then List.replicate (2 * n + 2)
                (pairPartialRanking (2 * n) (2 * u.val + 1) (2 * v.val)) else []).flatMap fun b ↦
                  ((List.finRange (2 * n)).map fun i ↦
                    Option.elim (b i) 0 Nat.succ).flatMap encodeUnaryNat) =
          (List.range (n * n)).flatMap fun idx ↦
            if (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD idx false then
              (List.range (2 * n + 2)).flatMap fun _ ↦
                (List.range (2 * n)).flatMap fun i ↦
                  if i = 2 * (idx / n) + 1 then encodeUnaryNat 1
                  else if i = 2 * (idx % n) then encodeUnaryNat 2 else encodeUnaryNat 0
            else [] := by
        let F : ℕ → ℕ → List Bool := fun u v ↦
          if h : u < n ∧ v < n then
            if G.Adj ⟨u, h.1⟩ ⟨v, h.2⟩ then
              (List.range (2 * n + 2)).flatMap fun _ ↦
                (List.range (2 * n)).flatMap fun i ↦
                  if i = 2 * u + 1 then encodeUnaryNat 1
                  else if i = 2 * v then encodeUnaryNat 2 else encodeUnaryNat 0
            else []
          else []
        have hL :
            ((List.finRange n).flatMap fun u ↦
              (List.finRange n).flatMap fun v ↦
                let _ := Classical.decRel G.Adj
                (if G.Adj u v then List.replicate (2 * n + 2)
                  (pairPartialRanking (2 * n) (2 * u.val + 1) (2 * v.val)) else []).flatMap fun b ↦
                    ((List.finRange (2 * n)).map fun i ↦
                      Option.elim (b i) 0 Nat.succ).flatMap encodeUnaryNat) =
            (List.range n).flatMap fun u ↦ (List.range n).flatMap fun v ↦ F u v := by
          refine flatMap_finRange_eq_range_kc n _ _ fun u ↦ ?_
          refine flatMap_finRange_eq_range_kc n _ _ fun v ↦ ?_
          simp only [F, u.isLt, v.isLt, and_self, ↓reduceDIte]
          by_cases huv : G.Adj u v
          · simp only [huv, ↓reduceIte, flatMap_replicate_eq_range_kc]
            refine List.flatMap_congr fun _ _ ↦ ?_
            exact hpair_enc (2 * u.val + 1) (2 * v.val)
          · simp [huv]
        rw [hL, ← flatMap_range_mul_kc n n F]
        refine List.flatMap_congr fun idx hidx ↦ ?_
        have hidx_lt : idx < n * n := List.mem_range.mp hidx
        have hn_pos : 0 < n := by
          rcases eq_or_ne n 0 with rfl | hpos
          · simp at hidx_lt
          · exact Nat.pos_of_ne_zero hpos
        have hu : idx / n < n := Nat.div_lt_of_lt_mul hidx_lt
        have hv : idx % n < n := Nat.mod_lt idx hn_pos
        have hdivmod : idx / n * n + idx % n = idx := by
          have hdm := Nat.div_add_mod idx n
          have hcomm : idx / n * n = n * (idx / n) := Nat.mul_comm _ _
          omega
        have hget : (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD (idx / n * n + idx % n) false =
            decide (G.Adj ⟨idx / n, hu⟩ ⟨idx % n, hv⟩) := by
          rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
          let f : Fin n → List Bool := fun a ↦ (List.finRange n).map fun b ↦ decide (G.Adj a b)
          have hfl : ∀ a, (f a).length = n := fun _ ↦ by simp [f]
          rw [KemenyConsensusInstance.getElem?_flatMap_const_nat hfl _ (idx / n) (idx % n) hv]
          simp [f, hu, hv]
        rw [hdivmod] at hget
        simp only [F, hu, hv, and_self, ↓reduceDIte, hget]
        by_cases huv : G.Adj ⟨idx / n, hu⟩ ⟨idx % n, hv⟩
        · simp [huv]
        · simp [huv]
      exact hF

/-- Polynomial-time many-one (Karp) reduction from `vertexCoverLanguage` to
`kemenyConsensusLanguage`. -/
theorem polyTimeManyOneReducible_vertexCover_kemenyConsensus :
    PolyTimeManyOneReducible encodeIndependentSet encodeKemenyConsensus
      vertexCoverLanguage kemenyConsensusLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨vertexCoverToKemenyConsensus, computableInPolyTime_vertexCoverToKemenyConsensus,
      fun I ↦ (vertexCoverToKemenyConsensus_mem_iff I).symm⟩

/-- Polynomial-time many-one (Karp) reduction from `threeSATLanguage` to
`kemenyConsensusLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_kemenyConsensus :
    PolyTimeManyOneReducible encodeThreeSAT encodeKemenyConsensus
      threeSATLanguage kemenyConsensusLanguage :=
  polyTimeManyOneReducible_threeSAT_vertexCover.trans
    polyTimeManyOneReducible_vertexCover_kemenyConsensus

/-- Kemeny Consensus under the unary list encoding `encodeKemenyConsensus` is unconditionally
strongly $\mathrm{NP}$-hard. -/
theorem kemenyConsensusLanguage_isStronglyNPHard :
    IsStronglyNPHard encodeKemenyConsensus kemenyConsensusLanguage :=
  IsStronglyNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_kemenyConsensus

/-- Kemeny Consensus under `encodeKemenyConsensus` is unconditionally $\mathrm{NP}$-hard. -/
theorem kemenyConsensusLanguage_isNPHard :
    IsNPHard encodeKemenyConsensus kemenyConsensusLanguage :=
  isStronglyNPHard_iff.mp kemenyConsensusLanguage_isStronglyNPHard

end Computability
