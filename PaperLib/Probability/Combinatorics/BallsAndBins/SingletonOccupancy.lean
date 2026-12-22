module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balls-and-Bins Singleton Occupancy and Order-Rank Symmetry

This module formalizes finite balls-into-bins singleton occupancy combinatorics and order-rank
symmetry for `r` labelled balls independently and uniformly assigned to `V` ordered bins,
modeled by functions `f : Fin r → Fin V`:

1. **Singleton bins, order ranks, and inclusion-exclusion probability**:
   `ProbabilityTheory.singletonBins`, `ProbabilityTheory.singletonCount`,
   `ProbabilityTheory.miniSlotRankOf`, `ProbabilityTheory.winsRank`,
   `ProbabilityTheory.winsTopK`, and Szpankowski's inclusion-exclusion probability
   `ProbabilityTheory.szpankowskiProb`, together with decidability instances and basic bounds.
2. **Exact singleton-count distribution**:
   Exact counting of assignments with a prescribed subset of singleton bins via falling factorials,
   followed by binomial inversion over the powerset to prove
   `ProbabilityTheory.card_singletonCount_eq`, nonnegativity, vanishing above `min V r`, and
   normalization `ProbabilityTheory.sum_szpankowskiProb`.
3. **Ball symmetry across singleton order ranks**:
   Coordinate-swap invariance on `Fin r` and unique existence of the ball occupying each singleton
   order rank `k < singletonCount f` yield the joint distribution
   `ProbabilityTheory.card_winsRank_and_singletonCount`, the marginal rank formula
   `ProbabilityTheory.card_winsRank`, the top-`K` rank formula `ProbabilityTheory.card_winsTopK`,
   and the existence result `ProbabilityTheory.exists_winsRank_zero`.
4. **Small-parameter evaluations**:
   Exact evaluations `ProbabilityTheory.szpankowskiProb_one_one` and
   `ProbabilityTheory.szpankowskiProb_two_one_one`.

## Main declarations

- `ProbabilityTheory.singletonBins`, `ProbabilityTheory.singletonBins_def`,
  `ProbabilityTheory.singletonCount`, `ProbabilityTheory.singletonCount_def`,
  `ProbabilityTheory.miniSlotRankOf`, `ProbabilityTheory.miniSlotRankOf_def`,
  `ProbabilityTheory.winsRank`, `ProbabilityTheory.winsRank_iff`,
  `ProbabilityTheory.instDecidableWinsRank`,
  `ProbabilityTheory.winsTopK`, `ProbabilityTheory.winsTopK_iff`,
  `ProbabilityTheory.instDecidableWinsTopK`,
  `ProbabilityTheory.szpankowskiProb`, `ProbabilityTheory.szpankowskiProb_def`.
- `ProbabilityTheory.mem_singletonBins_iff`, `ProbabilityTheory.image_mem_singletonBins_iff`,
  `ProbabilityTheory.singletonCount_le_min`, `ProbabilityTheory.miniSlotRankOf_lt_singletonCount`.
- `ProbabilityTheory.card_singletonCount_eq`, `ProbabilityTheory.szpankowskiProb_nonneg`,
  `ProbabilityTheory.szpankowskiProb_eq_zero_of_gt`, `ProbabilityTheory.sum_szpankowskiProb`.
- `ProbabilityTheory.card_winsRank_and_singletonCount`, `ProbabilityTheory.card_winsRank`,
  `ProbabilityTheory.card_winsTopK`, `ProbabilityTheory.exists_winsRank_zero`.
- `ProbabilityTheory.szpankowskiProb_one_one`, `ProbabilityTheory.szpankowskiProb_two_one_one`.
-/

public section

namespace ProbabilityTheory

/-! ### 1. Definitions and basic properties -/

/-- The finset of bins (`Fin V`) hit by exactly one ball (`Fin r`) under `f`. -/
def singletonBins {r V : ℕ} (f : Fin r → Fin V) : Finset (Fin V) :=
  Finset.univ.filter fun v ↦ (Finset.univ.filter fun i : Fin r ↦ f i = v).card = 1

/-- Definitional unfolding of `ProbabilityTheory.singletonBins`. -/
theorem singletonBins_def {r V : ℕ} (f : Fin r → Fin V) :
    singletonBins f =
      Finset.univ.filter fun v ↦ (Finset.univ.filter fun i : Fin r ↦ f i = v).card = 1 := by rfl

/-- The number of singleton bins under the assignment `f : Fin r → Fin V`. -/
def singletonCount {r V : ℕ} (f : Fin r → Fin V) : ℕ :=
  (singletonBins f).card

/-- Definitional unfolding of `ProbabilityTheory.singletonCount`. -/
theorem singletonCount_def {r V : ℕ} (f : Fin r → Fin V) :
    singletonCount f = (singletonBins f).card := by rfl

/-- The zero-based order rank of bin `v` among the singleton bins of `f`. -/
def miniSlotRankOf {r V : ℕ} (f : Fin r → Fin V) (v : Fin V) : ℕ :=
  ((singletonBins f).filter (· < v)).card

/-- Definitional unfolding of `ProbabilityTheory.miniSlotRankOf`. -/
theorem miniSlotRankOf_def {r V : ℕ} (f : Fin r → Fin V) (v : Fin V) :
    miniSlotRankOf f v = ((singletonBins f).filter (· < v)).card := by rfl

/-- Ball `u` occupies singleton order rank `k` under `f` when `f u` is a singleton bin of
order rank `k`. -/
def winsRank {r V : ℕ} (f : Fin r → Fin V) (u : Fin r) (k : ℕ) : Prop :=
  f u ∈ singletonBins f ∧ miniSlotRankOf f (f u) = k

/-- Characterization of `ProbabilityTheory.winsRank`. -/
theorem winsRank_iff {r V : ℕ} (f : Fin r → Fin V) (u : Fin r) (k : ℕ) :
    winsRank f u k ↔ f u ∈ singletonBins f ∧ miniSlotRankOf f (f u) = k := by rfl

/-- Ball `u` occupies one of the top `K` singleton order ranks under `f` when `f u` is a
singleton bin of order rank `< K`. -/
def winsTopK {r V : ℕ} (f : Fin r → Fin V) (u : Fin r) (K : ℕ) : Prop :=
  f u ∈ singletonBins f ∧ miniSlotRankOf f (f u) < K

/-- Characterization of `ProbabilityTheory.winsTopK`. -/
theorem winsTopK_iff {r V : ℕ} (f : Fin r → Fin V) (u : Fin r) (K : ℕ) :
    winsTopK f u K ↔ f u ∈ singletonBins f ∧ miniSlotRankOf f (f u) < K := by rfl

/-- Decidability of `ProbabilityTheory.winsRank`. -/
instance instDecidableWinsRank {r V : ℕ} (f : Fin r → Fin V) (u : Fin r) (k : ℕ) :
    Decidable (winsRank f u k) :=
  decidable_of_iff' _ (winsRank_iff f u k)

/-- Decidability of `ProbabilityTheory.winsTopK`. -/
instance instDecidableWinsTopK {r V : ℕ} (f : Fin r → Fin V) (u : Fin r) (K : ℕ) :
    Decidable (winsTopK f u K) :=
  decidable_of_iff' _ (winsTopK_iff f u K)

/-- Szpankowski's inclusion-exclusion probability of observing exactly `s` singleton bins when
`r` balls are placed uniformly at random into `V` bins. -/
noncomputable def szpankowskiProb (r V s : ℕ) : ℝ :=
  ((-1 : ℝ) ^ s * (Nat.factorial V : ℝ) * (Nat.factorial r : ℝ) /
      ((V : ℝ) ^ r * (Nat.factorial s : ℝ))) *
    ∑ m ∈ Finset.Icc s (min V r),
      ((-1 : ℝ) ^ m * ((V - m : ℕ) : ℝ) ^ (r - m)) /
        ((Nat.factorial (m - s) : ℝ) * (Nat.factorial (V - m) : ℝ) *
          (Nat.factorial (r - m) : ℝ))

/-- Definitional unfolding of `ProbabilityTheory.szpankowskiProb`. -/
theorem szpankowskiProb_def (r V s : ℕ) :
    szpankowskiProb r V s =
      ((-1 : ℝ) ^ s * (Nat.factorial V : ℝ) * (Nat.factorial r : ℝ) /
          ((V : ℝ) ^ r * (Nat.factorial s : ℝ))) *
        ∑ m ∈ Finset.Icc s (min V r),
          ((-1 : ℝ) ^ m * ((V - m : ℕ) : ℝ) ^ (r - m)) /
            ((Nat.factorial (m - s) : ℝ) * (Nat.factorial (V - m) : ℝ) *
              (Nat.factorial (r - m) : ℝ)) := by rfl

/-- Membership characterization for `ProbabilityTheory.singletonBins`. -/
@[simp]
theorem mem_singletonBins_iff {r V : ℕ} (f : Fin r → Fin V) (v : Fin V) :
    v ∈ singletonBins f ↔ (Finset.univ.filter fun i : Fin r ↦ f i = v).card = 1 := by
  simp [singletonBins_def]

/-- `f u` is a singleton bin iff `u` is the unique ball assigned to `f u`. -/
theorem image_mem_singletonBins_iff {r V : ℕ} (f : Fin r → Fin V) (u : Fin r) :
    f u ∈ singletonBins f ↔ ∀ i : Fin r, f i = f u → i = u := by
  rw [mem_singletonBins_iff, Finset.card_eq_one]
  refine ⟨fun ⟨a, ha⟩ i hi ↦ ?_, fun h ↦ ⟨u, ?_⟩⟩
  · have hu : u ∈ ({a} : Finset (Fin r)) :=
      ha ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
    have hi' : i ∈ ({a} : Finset (Fin r)) :=
      ha ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    exact (Finset.mem_singleton.mp hi').trans (Finset.mem_singleton.mp hu).symm
  · ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨h i, fun hi ↦ hi ▸ rfl⟩

/-- The number of singleton bins never exceeds `min V r`. -/
theorem singletonCount_le_min {r V : ℕ} (f : Fin r → Fin V) :
    singletonCount f ≤ min V r := by
  rw [singletonCount_def, le_min_iff]
  refine ⟨(Finset.card_le_univ _).trans (by simp), ?_⟩
  have hsub : singletonBins f ⊆ Finset.univ.image f := by
    intro v hv
    have hpos : 0 < (Finset.univ.filter fun i : Fin r ↦ f i = v).card := by
      rw [(mem_singletonBins_iff f v).mp hv]; decide
    rcases Finset.card_pos.mp hpos with ⟨i, hi⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- If `v ∈ singletonBins f`, its order rank among singleton bins is strictly less than
`singletonCount f`. -/
theorem miniSlotRankOf_lt_singletonCount {r V : ℕ} {f : Fin r → Fin V} {v : Fin V}
    (hv : v ∈ singletonBins f) : miniSlotRankOf f v < singletonCount f := by
  rw [miniSlotRankOf_def, singletonCount_def]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
  intro heq
  have hmem : v ∈ (singletonBins f).filter (· < v) := heq.symm ▸ hv
  exact lt_irrefl v (Finset.mem_filter.mp hmem).2

/-! ### 2. Subset counting for singleton bins -/

private lemma succ_mul_descFactorial (n k : ℕ) :
    (n + 1) * Nat.descFactorial n k = Nat.descFactorial (n + 1) (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.succ_sub_succ, ← ih]; ring

private lemma descFactorial_mul_factorial_sub {r m : ℕ} (h : m ≤ r) :
    Nat.descFactorial r m * (r - m).factorial = r.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : r - m = (r - (m + 1)) + 1 := by omega
    rw [Nat.descFactorial_succ, mul_comm (r - m), mul_assoc, h1, ← Nat.factorial_succ, ← h1]
    exact ih (by omega)

private def singletonBinsGen {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) : Finset β :=
  Finset.univ.filter fun b ↦ (Finset.univ.filter fun a : α ↦ f a = b).card = 1

private lemma mem_singletonBinsGen_iff {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (b : β) :
    b ∈ singletonBinsGen f ↔ ∃! a : α, f a = b := by
  simp only [singletonBinsGen, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, ?_, fun x hx ↦ ?_⟩, fun ⟨a, hfa, huniq⟩ ↦ ⟨a, ?_⟩⟩
  · have hm : a ∈ Finset.univ.filter (fun x : α ↦ f x = b) :=
      ha.symm ▸ Finset.mem_singleton_self a
    exact (Finset.mem_filter.mp hm).2
  · exact Finset.mem_singleton.mp (ha ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
  · ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨huniq x, fun hx ↦ hx ▸ hfa⟩

private lemma card_filter_subset_singletonBinsGen :
    ∀ (k : ℕ) {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (S : Finset β), S.card = k →
      (Finset.univ.filter fun f : α → β ↦ S ⊆ singletonBinsGen f).card =
        Nat.descFactorial (Fintype.card α) k *
          (Fintype.card β - k) ^ (Fintype.card α - k) := by
  intro k
  induction k with
  | zero =>
    intro α β _ _ _ _ S hS
    have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    subst hSe
    simp [Nat.descFactorial_zero]
  | succ k ih =>
    intro α β _ _ _ _ S hS
    rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨b₀, hb₀⟩
    let T := S.erase b₀
    have hTcard : T.card = k := by rw [Finset.card_erase_of_mem hb₀, hS]; simp
    have hS_eq : S = insert b₀ T := (Finset.insert_erase hb₀).symm
    let piece : α → Finset (α → β) := fun a₀ ↦
      Finset.univ.filter fun f : α → β ↦
        f a₀ = b₀ ∧ (∀ a : α, a ≠ a₀ → f a ≠ b₀) ∧ T ⊆ singletonBinsGen f
    have hUnion :
        (Finset.univ.filter fun f : α → β ↦ S ⊆ singletonBinsGen f) =
          Finset.univ.biUnion piece := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, piece,
        hS_eq, Finset.insert_subset_iff, mem_singletonBinsGen_iff]
      exact ⟨fun ⟨⟨a₀, hfa₀, hu⟩, hT⟩ ↦ ⟨a₀, hfa₀, fun a hne h ↦ hne (hu a h), hT⟩,
        fun ⟨a₀, hfa₀, hne, hT⟩ ↦ ⟨⟨a₀, hfa₀, fun a h ↦ by_contra fun h' ↦ hne a h' h⟩, hT⟩⟩
    have hDisj : Set.PairwiseDisjoint (Finset.univ : Finset α) piece := by
      intro a₁ _ a₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, piece, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact fun f hf₁ hf₂ ↦ hf₁.2.1 a₂ hne.symm hf₂.1
    rw [hUnion, Finset.card_biUnion hDisj]
    have hpiece : ∀ a₀ : α,
        (piece a₀).card =
          Nat.descFactorial (Fintype.card α - 1) k *
            ((Fintype.card β - 1) - k) ^ ((Fintype.card α - 1) - k) := by
      intro a₀
      let T' : Finset {b : β // b ≠ b₀} := Finset.univ.filter fun b ↦ b.val ∈ T
      have hT'_card : T'.card = k := by
        rw [← hTcard]
        exact Finset.card_bij (fun b _ ↦ b.val) (fun _ hb ↦ (Finset.mem_filter.mp hb).2)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun b hb ↦ ⟨⟨b, Finset.ne_of_mem_erase hb⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩)
      have hbij :
          (piece a₀).card =
            (Finset.univ.filter fun g : {a : α // a ≠ a₀} → {b : β // b ≠ b₀} ↦
              T' ⊆ singletonBinsGen g).card := by
        refine Finset.card_bij
          (fun f hf a ↦ ⟨f a.val, (Finset.mem_filter.mp hf).2.2.1 a.val a.property⟩) ?_ ?_ ?_
        · intro f hf
          simp only [piece, Finset.mem_filter, Finset.mem_univ, true_and] at hf
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb ↦ ?_⟩
          rw [mem_singletonBinsGen_iff]
          rcases (mem_singletonBinsGen_iff f b.val).mp (hf.2.2 (Finset.mem_filter.mp hb).2) with
            ⟨a, hfa, huniq⟩
          exact ⟨⟨a, fun h ↦ b.property (hfa.symm.trans (h ▸ hf.1))⟩, Subtype.ext hfa,
            fun x hx ↦ Subtype.ext (huniq x.val (congrArg Subtype.val hx))⟩
        · intro f₁ hf₁ f₂ hf₂ heq
          simp only [piece, Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
          funext a
          by_cases ha : a = a₀
          · rw [ha, hf₁.1, hf₂.1]
          · exact congrArg Subtype.val (congrFun heq ⟨a, ha⟩)
        · intro g hg
          rw [Finset.mem_filter] at hg
          let f : α → β := fun a ↦ if h : a = a₀ then b₀ else (g ⟨a, h⟩).val
          refine ⟨f, ?_, funext fun a ↦ Subtype.ext (by simp [f, a.property])⟩
          simp only [piece, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by simp [f], fun a ha ↦ by simpa [f, ha] using (g ⟨a, ha⟩).property,
            fun b hb ↦ ?_⟩
          rw [mem_singletonBinsGen_iff]
          have hbne : b ≠ b₀ := Finset.ne_of_mem_erase hb
          have hbT' : (⟨b, hbne⟩ : {x : β // x ≠ b₀}) ∈ T' :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
          rcases (mem_singletonBinsGen_iff g ⟨b, hbne⟩).mp (hg.2 hbT') with ⟨a, hga, huniq⟩
          refine ⟨a.val, by simpa [f, a.property] using congrArg Subtype.val hga, fun x hx ↦ ?_⟩
          have hxne : x ≠ a₀ := fun h ↦ hbne (by simp [f, h] at hx; exact hx.symm)
          simp only [f, hxne, ↓reduceDIte] at hx
          exact congrArg Subtype.val (huniq ⟨x, hxne⟩ (Subtype.ext hx))
      rw [hbij, ih T' hT'_card]
      simp [Fintype.card_subtype_compl]
    simp_rw [hpiece, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.sub_sub, add_comm 1 k]
    rw [← mul_assoc]
    rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
    · simp [h0]
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hn, Nat.succ_sub_one, succ_mul_descFactorial]

private lemma card_filter_subset_singletonBins (r V : ℕ) (S : Finset (Fin V)) :
    (Finset.univ.filter fun f : Fin r → Fin V ↦ S ⊆ singletonBins f).card =
      Nat.descFactorial r S.card * (V - S.card) ^ (r - S.card) := by
  have h := card_filter_subset_singletonBinsGen S.card (α := Fin r) (β := Fin V) S rfl
  simp only [Fintype.card_fin] at h
  convert h using 2
  ext f; rfl

/-! ### 3. Binomial inversion and Szpankowski's formula -/

private lemma sum_powerset_card_fn {α : Type*} (T : Finset α) (g : ℕ → ℝ) :
    ∑ S ∈ T.powerset, g S.card =
      ∑ m ∈ Finset.range (T.card + 1), (T.card.choose m : ℝ) * g m := by
  classical
  have hpart : T.powerset = (Finset.range (T.card + 1)).biUnion (fun m ↦ T.powersetCard m) := by
    ext S
    simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨fun h ↦ ⟨S.card, Nat.lt_succ_of_le (Finset.card_le_card h), h, rfl⟩,
      fun ⟨_, _, h, _⟩ ↦ h⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (T.card + 1) : Set ℕ) (T.powersetCard ·) := by
    intro m₁ _ m₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_powersetCard]
    exact fun S h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2],
    Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

private lemma binomial_inversion_powerset {α : Type*} (T : Finset α) (s : ℕ) :
    ∑ S ∈ T.powerset,
      (if s ≤ S.card then ((-1 : ℝ) ^ (S.card - s)) * (S.card.choose s : ℝ) else 0) =
      if T.card = s then (1 : ℝ) else 0 := by
  rw [sum_powerset_card_fn T
    (fun m ↦ if s ≤ m then ((-1 : ℝ) ^ (m - s)) * (m.choose s : ℝ) else 0)]
  by_cases hle : s ≤ T.card
  · let d := T.card - s
    have hsplit :
        ∑ m ∈ Finset.range (T.card + 1),
          (T.card.choose m : ℝ) *
            (if s ≤ m then ((-1 : ℝ) ^ (m - s)) * (m.choose s : ℝ) else 0) =
        ∑ j ∈ Finset.range (d + 1),
          (T.card.choose s : ℝ) * ((d.choose j : ℝ) * (-1 : ℝ) ^ j) := by
      have hite : ∀ m ∈ Finset.range (T.card + 1),
          (T.card.choose m : ℝ) *
            (if s ≤ m then ((-1 : ℝ) ^ (m - s)) * (m.choose s : ℝ) else 0) =
          if s ≤ m then
            (T.card.choose m : ℝ) * ((-1 : ℝ) ^ (m - s)) * (m.choose s : ℝ) else 0 :=
        fun m _ ↦ by split_ifs <;> ring
      rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]
      refine Finset.sum_bij (fun m _ ↦ m - s) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_filter, Finset.mem_range] at hm
        rw [Finset.mem_range]
        omega
      · intro m₁ hm₁ m₂ hm₂ h
        rw [Finset.mem_filter] at hm₁ hm₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨s + j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
      · intro m hm
        rw [Finset.mem_filter, Finset.mem_range] at hm
        have hcm : (T.card.choose m : ℝ) * (m.choose s : ℝ) =
            (T.card.choose s : ℝ) * (d.choose (m - s) : ℝ) := by
          exact_mod_cast Nat.choose_mul (n := T.card) (k := m) (s := s) hm.2
        calc (T.card.choose m : ℝ) * (-1 : ℝ) ^ (m - s) * (m.choose s : ℝ)
            = ((T.card.choose m : ℝ) * (m.choose s : ℝ)) * (-1 : ℝ) ^ (m - s) := by ring
          _ = (T.card.choose s : ℝ) * ((d.choose (m - s) : ℝ) * (-1 : ℝ) ^ (m - s)) := by
                rw [hcm]; ring
    rw [hsplit, ← Finset.mul_sum]
    have hbin : ∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) * (-1 : ℝ) ^ j =
        ((-1 : ℝ) + 1) ^ d := by
      rw [add_pow]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hbin]
    by_cases heq : T.card = s
    · have hd0 : d = 0 := by omega
      simp [heq, hd0]
    · have h0 : ((-1 : ℝ) + 1) ^ d = 0 := by rw [neg_add_cancel, zero_pow (by omega : d ≠ 0)]
      rw [h0, mul_zero]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h heq).symm
  · rw [Finset.sum_eq_zero fun m hm ↦ by
      have : ¬ s ≤ m := by rw [Finset.mem_range] at hm; omega
      simp [this]]
    exact (ite_eq_right_iff.mpr fun h ↦ by omega).symm

private lemma neg_one_pow_sub {a b : ℕ} (h : b ≤ a) :
    (-1 : ℝ) ^ (a - b) = (-1 : ℝ) ^ b * (-1 : ℝ) ^ a := by
  have h1 : a = b + (a - b) := (Nat.add_sub_cancel' h).symm
  conv_rhs => rw [h1, pow_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Szpankowski's exact formula for the probability that a uniform random assignment
`f : Fin r → Fin V` produces exactly `n₃` singleton bins. -/
theorem card_singletonCount_eq (r V n₃ : ℕ) (hV : 1 ≤ V) :
    ((Finset.univ.filter fun f : Fin r → Fin V ↦ singletonCount f = n₃).card : ℝ) /
        (V : ℝ) ^ r = szpankowskiProb r V n₃ := by
  have hVpos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast hV
  have hcard :
      ((Finset.univ.filter fun f : Fin r → Fin V ↦ singletonCount f = n₃).card : ℝ) =
      ∑ m ∈ Finset.Icc n₃ (min V r),
        (V.choose m : ℝ) * ((-1 : ℝ) ^ (m - n₃)) * (m.choose n₃ : ℝ) *
          (Nat.descFactorial r m : ℝ) * ((V - m : ℕ) : ℝ) ^ (r - m) := by
    have hstep1 :
        ((Finset.univ.filter fun f : Fin r → Fin V ↦ singletonCount f = n₃).card : ℝ) =
        ∑ f : Fin r → Fin V, ∑ S : Finset (Fin V),
          if S ⊆ singletonBins f ∧ n₃ ≤ S.card then
            ((-1 : ℝ) ^ (S.card - n₃)) * (S.card.choose n₃ : ℝ)
          else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      have hcast : ((if singletonCount f = n₃ then 1 else 0 : ℕ) : ℝ) =
          if (singletonBins f).card = n₃ then (1 : ℝ) else 0 := by
        rw [singletonCount_def]
        split_ifs <;> simp
      rw [hcast, ← binomial_inversion_powerset (singletonBins f) n₃]
      have hpow : (singletonBins f).powerset =
          Finset.univ.filter (fun S : Finset (Fin V) ↦ S ⊆ singletonBins f) := by ext S; simp
      rw [hpow, Finset.sum_filter]
      exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp_all
    rw [hstep1, Finset.sum_comm]
    have hstep2 :
        ∑ S : Finset (Fin V), ∑ f : Fin r → Fin V,
          (if S ⊆ singletonBins f ∧ n₃ ≤ S.card then
            ((-1 : ℝ) ^ (S.card - n₃)) * (S.card.choose n₃ : ℝ) else 0) =
        ∑ S ∈ (Finset.univ : Finset (Fin V)).powerset,
          if n₃ ≤ S.card then
            ((-1 : ℝ) ^ (S.card - n₃)) * (S.card.choose n₃ : ℝ) *
              (Nat.descFactorial r S.card : ℝ) * ((V - S.card : ℕ) : ℝ) ^ (r - S.card)
          else 0 := by
      rw [Finset.powerset_univ]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hn : n₃ ≤ S.card
      · simp only [hn, and_true, ↓reduceIte]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          card_filter_subset_singletonBins]
        push_cast; ring
      · simp [hn]
    rw [hstep2, sum_powerset_card_fn (Finset.univ : Finset (Fin V))
      (fun m ↦ if n₃ ≤ m then ((-1 : ℝ) ^ (m - n₃)) * (m.choose n₃ : ℝ) *
        (Nat.descFactorial r m : ℝ) * ((V - m : ℕ) : ℝ) ^ (r - m) else 0)]
    simp only [Finset.card_univ, Fintype.card_fin]
    have hrew :
        ∑ m ∈ Finset.Icc n₃ (min V r),
          (V.choose m : ℝ) * ((-1 : ℝ) ^ (m - n₃)) * (m.choose n₃ : ℝ) *
            (Nat.descFactorial r m : ℝ) * ((V - m : ℕ) : ℝ) ^ (r - m) =
        ∑ m ∈ Finset.Icc n₃ (min V r), (V.choose m : ℝ) *
          (if n₃ ≤ m then ((-1 : ℝ) ^ (m - n₃)) * (m.choose n₃ : ℝ) *
            (Nat.descFactorial r m : ℝ) * ((V - m : ℕ) : ℝ) ^ (r - m) else 0) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : n₃ ≤ m := (Finset.mem_Icc.mp hm).1
      simp only [hmn, ↓reduceIte]; ring
    rw [hrew]
    symm
    refine Finset.sum_subset
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega)
      (fun m hm hnot ↦ ?_)
    rw [Finset.mem_range] at hm; rw [Finset.mem_Icc] at hnot
    by_cases hn : n₃ ≤ m
    · simp [hn, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : r < m)]
    · simp [hn]
  rw [hcard, szpankowskiProb_def, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  have hmV : m ≤ V := le_trans hm.2 (min_le_left V r)
  have hmr : m ≤ r := le_trans hm.2 (min_le_right V r)
  have hfV :
      (V.choose m : ℝ) * (m.factorial : ℝ) * ((V - m).factorial : ℝ) = (V.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmV
  have hfm : (m.choose n₃ : ℝ) * (n₃.factorial : ℝ) * ((m - n₃).factorial : ℝ) =
      (m.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm.1
  have hfr : (Nat.descFactorial r m : ℝ) * ((r - m).factorial : ℝ) = (r.factorial : ℝ) := by
    exact_mod_cast descFactorial_mul_factorial_sub hmr
  have hchooseV : (V.choose m : ℝ) =
      (V.factorial : ℝ) / ((m.factorial : ℝ) * ((V - m).factorial : ℝ)) := by
    field_simp; linarith
  have hchoosem : (m.choose n₃ : ℝ) =
      (m.factorial : ℝ) / ((n₃.factorial : ℝ) * ((m - n₃).factorial : ℝ)) := by
    field_simp; linarith
  have hdesc : (Nat.descFactorial r m : ℝ) = (r.factorial : ℝ) / ((r - m).factorial : ℝ) := by
    field_simp; linarith
  rw [neg_one_pow_sub hm.1, hchooseV, hchoosem, hdesc]
  field_simp

/-- Szpankowski's singleton-count probability is nonnegative whenever `1 ≤ V`. -/
theorem szpankowskiProb_nonneg (r V n₃ : ℕ) (hV : 1 ≤ V) :
    0 ≤ szpankowskiProb r V n₃ := by
  rw [← card_singletonCount_eq r V n₃ hV]; positivity

/-- Szpankowski's singleton-count probability vanishes whenever `min V r < n₃`. -/
theorem szpankowskiProb_eq_zero_of_gt (r V n₃ : ℕ) (h : min V r < n₃) :
    szpankowskiProb r V n₃ = 0 := by
  simp [szpankowskiProb_def, Finset.Icc_eq_empty_of_lt h]

/-- Szpankowski's singleton-count probabilities sum to `1` over `0 ≤ n₃ ≤ min V r`. -/
theorem sum_szpankowskiProb (r V : ℕ) (hV : 1 ≤ V) :
    ∑ n₃ ∈ Finset.Icc 0 (min V r), szpankowskiProb r V n₃ = 1 := by
  have hVpos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast hV
  have hVr_ne : (V : ℝ) ^ r ≠ 0 := pow_ne_zero r hVpos.ne'
  rw [Finset.sum_congr rfl fun n₃ _ ↦ (card_singletonCount_eq r V n₃ hV).symm,
    ← Finset.sum_div, ← Nat.cast_sum]
  have htot :
      ∑ n₃ ∈ Finset.Icc 0 (min V r),
        (Finset.univ.filter fun f : Fin r → Fin V ↦ singletonCount f = n₃).card = V ^ r := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin r → Fin V))) (t := Finset.Icc 0 (min V r))
      (f := singletonCount) (fun f _ ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, singletonCount_le_min f⟩)
    rw [← hfib]; simp
  rw [htot]; push_cast; exact div_self hVr_ne

/-! ### 4. Ball order-rank symmetry and top-`K` rank probabilities -/

private lemma singletonBins_comp_perm {r V : ℕ} (f : Fin r → Fin V) (σ : Equiv.Perm (Fin r)) :
    singletonBins (f ∘ σ) = singletonBins f := by
  ext v
  simp only [mem_singletonBins_iff, Function.comp_apply]
  have hcard :
      (Finset.univ.filter fun i : Fin r ↦ f (σ i) = v).card =
      (Finset.univ.filter fun i : Fin r ↦ f i = v).card :=
    Finset.card_bij (fun i _ ↦ σ i) (fun _ hi ↦ by simp_all) (fun _ _ _ _ h ↦ σ.injective h)
      (fun j hj ↦ ⟨σ.symm j, by simp_all, σ.apply_symm_apply j⟩)
  rw [hcard]

private lemma winsRank_comp_perm {r V : ℕ} (f : Fin r → Fin V) (σ : Equiv.Perm (Fin r))
    (u : Fin r) (k : ℕ) :
    winsRank (f ∘ σ) u k ↔ winsRank f (σ u) k := by
  simp only [winsRank_iff, miniSlotRankOf_def, singletonBins_comp_perm, Function.comp_apply]

private lemma card_winsRank_symm {r V n₃ k : ℕ} (u₁ u₂ : Fin r) :
    (Finset.univ.filter fun f : Fin r → Fin V ↦
      winsRank f u₁ k ∧ singletonCount f = n₃).card =
    (Finset.univ.filter fun f : Fin r → Fin V ↦
      winsRank f u₂ k ∧ singletonCount f = n₃).card := by
  let σ : Equiv.Perm (Fin r) := Equiv.swap u₁ u₂
  refine Finset.card_bij (fun f _ ↦ f ∘ σ) ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter] at hf ⊢
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [winsRank_comp_perm]; simpa [σ] using hf.2.1
    · simpa [singletonCount_def, singletonBins_comp_perm] using hf.2.2
  · intro f₁ _ f₂ _ h
    funext i; simpa using congrFun h (σ.symm i)
  · intro g hg
    refine ⟨g ∘ σ, ?_, funext fun i ↦ by simp [σ]⟩
    rw [Finset.mem_filter] at hg ⊢
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [winsRank_comp_perm]; simpa [σ] using hg.2.1
    · simpa [singletonCount_def, singletonBins_comp_perm] using hg.2.2

private lemma miniSlotRankOf_lt_of_lt {r V : ℕ} {f : Fin r → Fin V} {v₁ v₂ : Fin V}
    (hv₁ : v₁ ∈ singletonBins f) (hlt : v₁ < v₂) :
    miniSlotRankOf f v₁ < miniSlotRankOf f v₂ := by
  rw [miniSlotRankOf_def, miniSlotRankOf_def]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩)
  · rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, lt_trans hx.2 hlt⟩
  · have : v₁ ∈ (singletonBins f).filter (· < v₁) := heq ▸ Finset.mem_filter.mpr ⟨hv₁, hlt⟩
    exact lt_irrefl v₁ (Finset.mem_filter.mp this).2

private lemma existsUnique_winsRank {r V n₃ k : ℕ} {f : Fin r → Fin V}
    (hcnt : singletonCount f = n₃) (hk : k < n₃) :
    ∃! u : Fin r, winsRank f u k := by
  let s := singletonBins f
  have hsc : s.card = n₃ := by rwa [singletonCount_def] at hcnt
  let e : Fin n₃ ↪o Fin V := s.orderEmbOfFin hsc
  let v : Fin V := e ⟨k, hk⟩
  have hv_mem : v ∈ s := Finset.orderEmbOfFin_mem s hsc ⟨k, hk⟩
  have hv_rank : miniSlotRankOf f v = k := by
    rw [miniSlotRankOf_def]
    change (s.filter (· < v)).card = k
    rw [← Finset.card_range k]
    symm
    refine Finset.card_bij
      (fun m hm ↦ e ⟨m, lt_trans (Finset.mem_range.mp hm) hk⟩) ?_ ?_ ?_
    · intro m hm
      exact Finset.mem_filter.mpr
        ⟨Finset.orderEmbOfFin_mem s hsc _, e.lt_iff_lt.mpr (Finset.mem_range.mp hm)⟩
    · intro m₁ _ m₂ _ h
      exact congrArg Fin.val (e.injective h)
    · intro w hw
      rw [Finset.mem_filter] at hw
      let j := (s.orderIsoOfFin hsc).symm ⟨w, hw.1⟩
      have hej : e j = w := by
        change ((s.orderIsoOfFin hsc) ((s.orderIsoOfFin hsc).symm ⟨w, hw.1⟩)).val = w
        simp
      have hjlt : j.val < k := e.lt_iff_lt.mp (hej.symm ▸ hw.2)
      exact ⟨j.val, Finset.mem_range.mpr hjlt, by simpa [Fin.eta] using hej⟩
  have huniq_v : ∀ w ∈ s, miniSlotRankOf f w = k → w = v := by
    intro w hw hwk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := miniSlotRankOf_lt_of_lt hw hlt; omega
    · have := miniSlotRankOf_lt_of_lt hv_mem hgt; omega
  rcases Finset.card_eq_one.mp ((mem_singletonBins_iff f v).mp hv_mem) with ⟨u, hu⟩
  have hmem : u ∈ Finset.univ.filter (fun i : Fin r ↦ f i = v) :=
    hu.symm ▸ Finset.mem_singleton_self u
  have hfu : f u = v := (Finset.mem_filter.mp hmem).2
  refine ⟨u, (winsRank_iff f u k).mpr ⟨hfu.symm ▸ hv_mem, hfu.symm ▸ hv_rank⟩, fun u' hu' ↦ ?_⟩
  dsimp only at hu'
  rw [winsRank_iff] at hu'
  have hfu' : f u' = v := huniq_v (f u') hu'.1 hu'.2
  exact Finset.mem_singleton.mp (hu ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u', hfu'⟩)

/-- Joint probability that ball `u` occupies singleton order rank `k` and the assignment has
exactly `n₃` singleton bins. -/
theorem card_winsRank_and_singletonCount (r V n₃ k : ℕ) (u : Fin r) (hV : 1 ≤ V) :
    ((Finset.univ.filter fun f : Fin r → Fin V ↦
        winsRank f u k ∧ singletonCount f = n₃).card : ℝ) / (V : ℝ) ^ r =
      (if k < n₃ then (1 : ℝ) / (r : ℝ) else 0) * szpankowskiProb r V n₃ := by
  by_cases hk : k < n₃
  · simp only [hk, ↓reduceIte]
    have hrpos : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le u.val) u.isLt
    have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast hrpos.ne'
    let piece : Fin r → Finset (Fin r → Fin V) := fun u' ↦
      Finset.univ.filter fun f : Fin r → Fin V ↦ winsRank f u' k ∧ singletonCount f = n₃
    have hUnion :
        (Finset.univ.filter fun f : Fin r → Fin V ↦ singletonCount f = n₃) =
          Finset.univ.biUnion piece := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, piece]
      exact ⟨fun hcnt ↦ let ⟨u', hu', _⟩ := existsUnique_winsRank hcnt hk; ⟨u', hu', hcnt⟩,
        fun ⟨_, _, hcnt⟩ ↦ hcnt⟩
    have hDisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin r)) piece := by
      intro u₁ _ u₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, piece, Finset.mem_filter,
        Finset.mem_univ, true_and]
      intro f hf₁ hf₂
      rcases existsUnique_winsRank hf₁.2 hk with ⟨_, _, huniq⟩
      exact hne ((huniq u₁ hf₁.1).trans (huniq u₂ hf₂.1).symm)
    have hcard_eq :
        (Finset.univ.filter fun f : Fin r → Fin V ↦ singletonCount f = n₃).card =
        r * (piece u).card := by
      rw [hUnion, Finset.card_biUnion hDisj,
        Finset.sum_congr rfl fun u' _ ↦ card_winsRank_symm u' u,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← card_singletonCount_eq r V n₃ hV, hcard_eq]
    push_cast
    change ((piece u).card : ℝ) / (V : ℝ) ^ r =
      1 / (r : ℝ) * ((r : ℝ) * ((piece u).card : ℝ) / (V : ℝ) ^ r)
    field_simp
  · simp only [hk, ↓reduceIte, zero_mul]
    have hempty :
        (Finset.univ.filter fun f : Fin r → Fin V ↦
          winsRank f u k ∧ singletonCount f = n₃) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro f _ ⟨hw, hcnt⟩
      rcases (winsRank_iff f u k).mp hw with ⟨hmem, hrank⟩
      have hlt := miniSlotRankOf_lt_singletonCount hmem
      omega
    simp [hempty]

/-- Marginal probability that ball `u` occupies singleton order rank `k`. -/
theorem card_winsRank (r V k : ℕ) (u : Fin r) (hV : 1 ≤ V) :
    ((Finset.univ.filter fun f : Fin r → Fin V ↦ winsRank f u k).card : ℝ) / (V : ℝ) ^ r =
      ∑ n₃ ∈ Finset.Icc (k + 1) (min V r), ((1 : ℝ) / (r : ℝ)) * szpankowskiProb r V n₃ := by
  have hfib :
      (Finset.univ.filter fun f : Fin r → Fin V ↦ winsRank f u k).card =
      ∑ n₃ ∈ Finset.Icc (k + 1) (min V r),
        (Finset.univ.filter fun f : Fin r → Fin V ↦
          winsRank f u k ∧ singletonCount f = n₃).card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun f : Fin r → Fin V ↦ winsRank f u k)
      (t := Finset.Icc (k + 1) (min V r)) (f := singletonCount)
      (fun f hf ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        rcases (winsRank_iff f u k).mp hf with ⟨hmem, hrank⟩
        have hlt := miniSlotRankOf_lt_singletonCount hmem
        have hle := singletonCount_le_min f
        simp only [Finset.mem_coe, Finset.mem_Icc]; omega)
    rw [h]
    refine Finset.sum_congr rfl fun n₃ _ ↦ ?_
    congr 1; ext f; simp [and_comm]
  rw [hfib, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun n₃ hn₃ ↦ ?_
  rw [card_winsRank_and_singletonCount r V n₃ k u hV]
  rw [Finset.mem_Icc] at hn₃
  have hk : k < n₃ := by omega
  simp [hk]

/-- Probability that ball `u` occupies one of the top `K` singleton order ranks. -/
theorem card_winsTopK (r V K : ℕ) (u : Fin r) (hV : 1 ≤ V) :
    ((Finset.univ.filter fun f : Fin r → Fin V ↦ winsTopK f u K).card : ℝ) / (V : ℝ) ^ r =
      ∑ n₃ ∈ Finset.Icc 1 (min V r),
        ((min n₃ K : ℕ) : ℝ) / (r : ℝ) * szpankowskiProb r V n₃ := by
  have hfib_n :
      (Finset.univ.filter fun f : Fin r → Fin V ↦ winsTopK f u K).card =
      ∑ n₃ ∈ Finset.Icc 1 (min V r),
        (Finset.univ.filter fun f : Fin r → Fin V ↦
          winsTopK f u K ∧ singletonCount f = n₃).card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun f : Fin r → Fin V ↦ winsTopK f u K)
      (t := Finset.Icc 1 (min V r)) (f := singletonCount)
      (fun f hf ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        rcases (winsTopK_iff f u K).mp hf with ⟨hmem, _⟩
        have hpos : 0 < singletonCount f := by
          rw [singletonCount_def]
          exact Finset.card_pos.mpr ⟨f u, hmem⟩
        have hle := singletonCount_le_min f
        simp only [Finset.mem_coe, Finset.mem_Icc]; omega)
    rw [h]
    refine Finset.sum_congr rfl fun n₃ _ ↦ ?_
    congr 1; ext f; simp [and_comm]
  rw [hfib_n, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun n₃ _ ↦ ?_
  have hfib_k :
      (Finset.univ.filter fun f : Fin r → Fin V ↦
        winsTopK f u K ∧ singletonCount f = n₃).card =
      ∑ k ∈ Finset.range (min n₃ K),
        (Finset.univ.filter fun f : Fin r → Fin V ↦
          winsRank f u k ∧ singletonCount f = n₃).card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun f : Fin r → Fin V ↦
        winsTopK f u K ∧ singletonCount f = n₃)
      (t := Finset.range (min n₃ K)) (f := fun f ↦ miniSlotRankOf f (f u))
      (fun f hf ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        rcases (winsTopK_iff f u K).mp hf.1 with ⟨hmem, hltK⟩
        have hlt₁ := miniSlotRankOf_lt_singletonCount hmem
        simp only [Finset.mem_coe, Finset.mem_range, lt_min_iff]
        exact ⟨hf.2 ▸ hlt₁, hltK⟩)
    rw [h]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range, lt_min_iff] at hk
    congr 1; ext f
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, winsTopK_iff, winsRank_iff]
    exact ⟨fun ⟨⟨⟨hm, _⟩, hc⟩, hr⟩ ↦ ⟨⟨hm, hr⟩, hc⟩,
      fun ⟨⟨hm, hr⟩, hc⟩ ↦ ⟨⟨⟨hm, hr.symm ▸ hk.2⟩, hc⟩, hr⟩⟩
  rw [hfib_k, Nat.cast_sum, Finset.sum_div]
  have hterm : ∀ k ∈ Finset.range (min n₃ K),
      ((Finset.univ.filter fun f : Fin r → Fin V ↦
          winsRank f u k ∧ singletonCount f = n₃).card : ℝ) / (V : ℝ) ^ r =
      (1 : ℝ) / (r : ℝ) * szpankowskiProb r V n₃ := by
    intro k hk
    rw [card_winsRank_and_singletonCount r V n₃ k u hV]
    rw [Finset.mem_range, lt_min_iff] at hk
    simp [hk.1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Whenever `2 ≤ V` or `r = 1`, there exists an assignment in which ball `u` occupies singleton
order rank `0`. -/
theorem exists_winsRank_zero {r V : ℕ} (u : Fin r) (hV : 1 ≤ V) (h : 2 ≤ V ∨ r = 1) :
    ∃ f : Fin r → Fin V, winsRank f u 0 := by
  rcases h with hV2 | hr1
  · let f : Fin r → Fin V := fun i ↦ if i = u then ⟨0, by omega⟩ else ⟨1, by omega⟩
    refine ⟨f, (winsRank_iff f u 0).mpr ⟨?_, ?_⟩⟩
    · rw [image_mem_singletonBins_iff]
      intro i hi
      by_contra hne
      simp only [f, hne, ↓reduceIte, Fin.mk.injEq] at hi
      omega
    · have hfu : f u = ⟨0, by omega⟩ := by simp [f]
      rw [miniSlotRankOf_def, hfu, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _; change ¬ v.val < 0; omega
  · let f : Fin r → Fin V := fun _ ↦ ⟨0, by omega⟩
    refine ⟨f, (winsRank_iff f u 0).mpr ⟨?_, ?_⟩⟩
    · rw [image_mem_singletonBins_iff f u]
      intro i _; exact Fin.ext (by omega : i.val = u.val)
    · have hfu : f u = ⟨0, by omega⟩ := rfl
      rw [miniSlotRankOf_def, hfu, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _; change ¬ v.val < 0; omega

/-! ### 5. Non-vacuity witnesses -/

/-- Concrete evaluation: throwing `1` ball into `V ≥ 1` bins produces `1` singleton bin with
probability `1`. -/
theorem szpankowskiProb_one_one {V : ℕ} (hV : 1 ≤ V) :
    szpankowskiProb 1 V 1 = 1 := by
  rw [szpankowskiProb_def]
  have hmin : min V 1 = 1 := min_eq_right hV
  have hVne : (V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : (V.factorial : ℝ) = (V : ℝ) * ((V - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : V ≠ 0)).symm
  rw [hmin, Finset.Icc_self, Finset.sum_singleton, hfac]
  simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.factorial_one, pow_one,
    Nat.cast_one, mul_one, one_mul]
  field_simp [hVne]

/-- Concrete evaluation: throwing `2` balls into `1` bin yields `1` singleton bin with
probability `0`. -/
theorem szpankowskiProb_two_one_one : szpankowskiProb 2 1 1 = 0 := by
  rw [szpankowskiProb_def]
  have hmin : min 1 2 = 1 := by decide
  rw [hmin, Finset.Icc_self, Finset.sum_singleton]
  norm_num

end ProbabilityTheory
