module

public import PaperLib.Combinatorics.HereditaryGraph.BipartitePart
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.Combinatorics.SetFamily.SunflowerThreshold
import PaperLib.Order.UpperLower.Dilworth
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Bipartite Chain Refinement for $2\Lambda_s$-Free Bipartite Graphs

For any finite bipartite graph $G = (A, B, \mathcal{E})$ that is $2\Lambda_s$-free,
$n K_2$-free, and $\overline{n K_2}^{\mathrm{bip}}$-free, the top part $A$ admits a partition into
at most `PaperLib.BipartiteGraph.chainRefinementBound n s` parts $A_r$ such that every induced
bipartite subgraph $G[A_r, B]$ is $2 K_2$-free (a bipartite chain graph). Proved under standard
Lean axioms by combining Erdős–Rado's Sunflower Lemma with Dilworth's chain-partition theorem on
the inclusion poset of top neighborhoods.

## Main definitions

- `PaperLib.BipartiteGraph.sunflowerStepBound`: single-step Erdős–Rado sunflower bound governing
  the branching factor of the top-neighborhood antichain recurrence.
- `PaperLib.BipartiteGraph.antichainRecBound`: recursive antichain-size bound $R_{n,s}(r)$ for
  the top-neighborhood antichain recurrence.
- `PaperLib.BipartiteGraph.chainRefinementBound`: quantitative bound
  `max (antichainRecBound n s n) 1` on the number of $2 K_2$-free parts in a chain refinement.

## Main results

- `PaperLib.BipartiteGraph.sunflowerStepBound_def`,
  `PaperLib.BipartiteGraph.antichainRecBound_zero`,
  `PaperLib.BipartiteGraph.antichainRecBound_succ`,
  `PaperLib.BipartiteGraph.chainRefinementBound_def`,
  `PaperLib.BipartiteGraph.one_le_chainRefinementBound`,
  `PaperLib.BipartiteGraph.chainRefinementBound_pos`: definitional and positivity properties for the
  sunflower/co-matching antichain recurrence and chain-refinement part bound.
- `PaperLib.BipartiteGraph.exists_partition_matching_two_of_nLambda_two`: chain-refinement theorem
  partitioning the top part `A` into `chainRefinementBound n s` pairwise-disjoint subsets whose
  induced bipartite subgraphs with `B` are all `matching 2`-free.

## References

- P. Erdős and R. Rado, *Intersection theorems for systems of sets*, J. London Math. Soc. **35**
  (1960), 85–90.
- R. P. Dilworth, *A decomposition theorem for partially ordered sets*, Ann. of Math. (2) **51**
  (1950), 161–166.
- A. Atminas, *Discrete Mathematics* **345** (2022), 113089, `doi:10.1016/j.disc.2022.113089`.
-/

public section

namespace PaperLib.BipartiteGraph

open _root_.BipartiteGraph

section Bounds

/-- Single-step Erdős–Rado sunflower bound $\sum_{k=1}^{s-1} (n - 1)^k k!$ governing the branching
factor of the top-neighborhood antichain recurrence. -/
def sunflowerStepBound (n s : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 (s - 1), (n - 1) ^ k * k.factorial

/-- Definitional unfolding of `PaperLib.BipartiteGraph.sunflowerStepBound`. -/
theorem sunflowerStepBound_def (n s : ℕ) :
    sunflowerStepBound n s = ∑ k ∈ Finset.Icc 1 (s - 1), (n - 1) ^ k * k.factorial := by rfl

/-- Recursive antichain-size bound $R_{n,s}(r)$ defined by $R_{n,s}(0) = 0$ and
$R_{n,s}(r + 1) = B(n, s) \cdot R_{n,s}(r) + 1$, where $B(n, s)$ is `sunflowerStepBound n s`. -/
def antichainRecBound (n s : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => sunflowerStepBound n s * antichainRecBound n s r + 1

/-- Base value of `PaperLib.BipartiteGraph.antichainRecBound` at `0`. -/
@[simp] theorem antichainRecBound_zero (n s : ℕ) : antichainRecBound n s 0 = 0 := by rfl

/-- Recurrence step of `PaperLib.BipartiteGraph.antichainRecBound` at `r + 1`. -/
@[simp] theorem antichainRecBound_succ (n s r : ℕ) :
    antichainRecBound n s (r + 1) =
      sunflowerStepBound n s * antichainRecBound n s r + 1 := by rfl

/-- Quantitative bound $W(n, s) = \max(R_{n,s}(n), 1)$ on the number of $2 K_2$-free parts in a
chain refinement of a finite $(2\Lambda_s, n K_2, \overline{n K_2}^{\mathrm{bip}})$-free bipartite
graph. -/
def chainRefinementBound (n s : ℕ) : ℕ :=
  max (antichainRecBound n s n) 1

/-- Definitional unfolding of `PaperLib.BipartiteGraph.chainRefinementBound`. -/
theorem chainRefinementBound_def (n s : ℕ) :
    chainRefinementBound n s = max (antichainRecBound n s n) 1 := by rfl

/-- `PaperLib.BipartiteGraph.chainRefinementBound n s` is always at least `1`. -/
theorem one_le_chainRefinementBound (n s : ℕ) : 1 ≤ chainRefinementBound n s :=
  le_max_right _ _

/-- `PaperLib.BipartiteGraph.chainRefinementBound n s` is strictly positive for all `n` and `s`. -/
theorem chainRefinementBound_pos (n s : ℕ) : 0 < chainRefinementBound n s :=
  one_le_chainRefinementBound n s

end Bounds

section ChainRefinement

private def topNbhdFinset {A B : Type*} [Fintype B] (G : BipartiteGraph A B)
    [DecidableRel G.Adj] (a : A) : Finset B :=
  Finset.univ.filter (G.Adj a)

private lemma mem_topNbhdFinset {A B : Type*} [Fintype B] {G : BipartiteGraph A B}
    [DecidableRel G.Adj] {a : A} {b : B} :
    b ∈ topNbhdFinset G a ↔ G.Adj a b := by
  simp [topNbhdFinset]

private lemma coe_topNbhdFinset {A B : Type*} [Fintype B] (G : BipartiteGraph A B)
    [DecidableRel G.Adj] (a : A) :
    (topNbhdFinset G a : Set B) = G.topNeighborSet a := by
  ext b
  simp [mem_topNbhdFinset]

private lemma card_sdiff_topNbhdFinset {A B : Type*} [Fintype B] [DecidableEq B]
    (G : BipartiteGraph A B) [DecidableRel G.Adj] (a₁ a₂ : A) :
    (topNbhdFinset G a₁ \ topNbhdFinset G a₂).card =
      (G.topNeighborSet a₁ \ G.topNeighborSet a₂).ncard := by
  rw [← coe_topNbhdFinset G a₁, ← coe_topNbhdFinset G a₂, ← Finset.coe_sdiff,
    Set.ncard_coe_finset]

private lemma sdiff_card_mem_icc_of_antichain {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B] {G : BipartiteGraph A B} [DecidableRel G.Adj] {s : ℕ} (hs : 2 ≤ s)
    (hn_free : G.IsInducedSubgraphFree (nLambda 2 s)) {𝒜 : Finset (Finset B)}
    (h𝒜sub : 𝒜 ⊆ Finset.univ.image (topNbhdFinset G))
    (h𝒜anti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset B)))
    {X Y : Finset B} (hX : X ∈ 𝒜) (hY : Y ∈ 𝒜) (hXY : X ≠ Y) (hcard : Y.card ≤ X.card) :
    (Y \ X).card ∈ Finset.Icc 1 (s - 1) := by
  have hnot_sub : ¬ Y ⊆ X := h𝒜anti hY hX hXY.symm
  have hpos : 1 ≤ (Y \ X).card := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hnot_sub)
  have hdiff_le : (Y \ X).card ≤ (X \ Y).card := by
    have h1 := Finset.card_inter_add_card_sdiff X Y
    have h2 := Finset.card_inter_add_card_sdiff Y X
    rw [Finset.inter_comm] at h2
    omega
  obtain ⟨a₁, _, ha₁⟩ := Finset.mem_image.mp (h𝒜sub hX)
  obtain ⟨a₂, _, ha₂⟩ := Finset.mem_image.mp (h𝒜sub hY)
  have hlt_or := (isInducedSubgraphFree_nLambda_two_iff (by omega : 1 ≤ s)).mp hn_free a₁ a₂
  rw [← card_sdiff_topNbhdFinset, ← card_sdiff_topNbhdFinset, ha₁, ha₂] at hlt_or
  have hlt : (Y \ X).card < s := by
    rcases hlt_or with hlt₁ | hlt₂
    · exact lt_of_le_of_lt hdiff_le hlt₁
    · exact hlt₂
  exact Finset.mem_Icc.mpr ⟨hpos, by omega⟩

private lemma exists_matching_of_properSunflower_sdiff {A B : Type*} [Fintype B]
    [DecidableEq B] {G : BipartiteGraph A B} [DecidableRel G.Adj] {n : ℕ}
    {X₀ : Finset B} {S' : Finset (Finset B)}
    (hS' : ∀ Y ∈ S', ∃ a : A, topNbhdFinset G a = Y) {𝒮 : Finset (Finset B)}
    (h𝒮sub : 𝒮 ⊆ S'.image (· \ X₀)) (h𝒮card : 𝒮.card = n)
    (h𝒮prop : Sunflower.IsProperSunflower (𝒮 : Set (Finset B))) :
    Nonempty ((matching n).Embedding G) := by
  classical
  rw [Sunflower.isProperSunflower_def] at h𝒮prop
  obtain ⟨C, hC⟩ := h𝒮prop
  have hC_spec := Finset.isProperSunflowerWithCore_iff_sdiff_nonempty.mp hC
  let e : Fin n ≃ 𝒮 := (Finset.equivFinOfCardEq h𝒮card).symm
  let Z : Fin n → Finset B := fun i ↦ (e i).val
  have hZ_mem : ∀ i : Fin n, Z i ∈ 𝒮 := fun i ↦ (e i).property
  have hZ_inj : Function.Injective Z := fun i j hij ↦ e.injective (Subtype.ext hij)
  have hx_ex : ∀ i : Fin n, ∃ a : A, ∃ Y ∈ S', topNbhdFinset G a = Y ∧ Y \ X₀ = Z i := by
    intro i
    obtain ⟨Y, hYS', hYZ⟩ := Finset.mem_image.mp (h𝒮sub (hZ_mem i))
    obtain ⟨a, ha⟩ := hS' Y hYS'
    exact ⟨a, Y, hYS', ha, hYZ⟩
  let x : Fin n → A := fun i ↦ (hx_ex i).choose
  let Yf : Fin n → Finset B := fun i ↦ (hx_ex i).choose_spec.choose
  have hY_eq : ∀ i, topNbhdFinset G (x i) = Yf i :=
    fun i ↦ (hx_ex i).choose_spec.choose_spec.2.1
  have hZ_eq : ∀ i, Yf i \ X₀ = Z i :=
    fun i ↦ (hx_ex i).choose_spec.choose_spec.2.2
  have hb_ex : ∀ i : Fin n, ∃ b : B, b ∈ Z i \ C := fun i ↦ hC_spec.2 (Z i) (hZ_mem i)
  let b : Fin n → B := fun i ↦ (hb_ex i).choose
  have hb_mem : ∀ i, b i ∈ Z i ∧ b i ∉ C := fun i ↦ Finset.mem_sdiff.mp (hb_ex i).choose_spec
  have hrel : ∀ i j : Fin n, G.Adj (x i) (b j) ↔ i = j := by
    intro i j
    constructor
    · intro hadj
      by_contra hne
      have hbi : b j ∈ Yf i := by
        rw [← hY_eq i, mem_topNbhdFinset]
        exact hadj
      have hb_not_X₀ : b j ∉ X₀ := by
        have hbj := (hb_mem j).1
        rw [← hZ_eq j] at hbj
        exact (Finset.mem_sdiff.mp hbj).2
      have hbj_Zi : b j ∈ Z i := by
        rw [← hZ_eq i]
        exact Finset.mem_sdiff.mpr ⟨hbi, hb_not_X₀⟩
      have hcap : Z i ∩ Z j = C :=
        Sunflower.isSunflowerWithCore_iff.mp hC_spec.1 (hZ_mem i) (hZ_mem j) (hZ_inj.ne hne)
      have hbj_C : b j ∈ C := by
        rw [← hcap]
        exact Finset.mem_inter.mpr ⟨hbj_Zi, (hb_mem j).1⟩
      exact (hb_mem j).2 hbj_C
    · rintro rfl
      have hbi : b i ∈ Z i := (hb_mem i).1
      rw [← hZ_eq i] at hbi
      rw [← mem_topNbhdFinset, hY_eq i]
      exact (Finset.mem_sdiff.mp hbi).1
  have hx_inj : Function.Injective x := by
    intro i j hij
    have hadj : G.Adj (x i) (b j) := hij ▸ (hrel j j).mpr rfl
    exact (hrel i j).mp hadj
  have hb_inj : Function.Injective b := by
    intro i j hij
    have hadj : G.Adj (x i) (b j) := hij ▸ (hrel i i).mpr rfl
    exact (hrel i j).mp hadj
  exact ⟨⟨⟨x, hx_inj⟩, ⟨b, hb_inj⟩, fun {i j} ↦ by simp [hrel i j]⟩⟩

private lemma exists_matching_of_sunflowerStepBound_lt {A B : Type*} [Fintype B]
    [DecidableEq B] {G : BipartiteGraph A B} [DecidableRel G.Adj] {n s : ℕ}
    {X₀ : Finset B} {S' ℱ : Finset (Finset B)}
    (hS' : ∀ Y ∈ S', ∃ a : A, topNbhdFinset G a = Y)
    (hℱsub : ℱ ⊆ S'.image (· \ X₀))
    (hℱmem : ∀ Z ∈ ℱ, Z.card ∈ Finset.Icc 1 (s - 1))
    (hlt : sunflowerStepBound n s < ℱ.card) :
    Nonempty ((matching n).Embedding G) := by
  classical
  have hsum_eq : ℱ.card = ∑ k ∈ Finset.Icc 1 (s - 1), (ℱ.filter (·.card = k)).card :=
    Finset.card_eq_sum_card_fiberwise hℱmem
  have hex : ∃ k ∈ Finset.Icc 1 (s - 1),
      (n - 1) ^ k * k.factorial < (ℱ.filter (·.card = k)).card := by
    by_contra! hle
    have hsum_le :
        ∑ k ∈ Finset.Icc 1 (s - 1), (ℱ.filter (·.card = k)).card ≤ sunflowerStepBound n s := by
      rw [sunflowerStepBound_def]
      exact Finset.sum_le_sum hle
    omega
  obtain ⟨k, _, hk_lt⟩ := hex
  let ℱk := ℱ.filter (·.card = k)
  have hsz : (ℱk : Set (Finset B)).Sized k := fun _ hZ ↦ (Finset.mem_filter.mp hZ).2
  have hthresh : Finset.sunflowerThreshold k n < ℱk.card :=
    lt_of_le_of_lt (Finset.sunflowerThreshold_le_factorial_mul_pow k n) hk_lt
  obtain ⟨𝒮, h𝒮ℱk, h𝒮card, h𝒮prop⟩ :=
    Finset.exists_isProperSunflower_of_sunflowerThreshold_lt hsz hthresh
  exact exists_matching_of_properSunflower_sdiff hS'
    (h𝒮ℱk.trans ((Finset.filter_subset _ _).trans hℱsub)) h𝒮card h𝒮prop

private lemma exists_coMatching_of_tuple {A B : Type*} [Fintype B] {G : BipartiteGraph A B}
    [DecidableRel G.Adj] {n : ℕ} (a : Fin n → A) (K : Fin n → Finset B)
    (hK : ∀ i, (K i).Nonempty ∧ Disjoint (K i) (topNbhdFinset G (a i)))
    (hcross : ∀ i j, i < j → K i ⊆ topNbhdFinset G (a j) ∧ K j ⊆ topNbhdFinset G (a i)) :
    Nonempty ((coMatching n).Embedding G) := by
  classical
  let b : Fin n → B := fun i ↦ (hK i).1.choose
  have hb_mem : ∀ i, b i ∈ K i := fun i ↦ (hK i).1.choose_spec
  have hrel : ∀ i j : Fin n, G.Adj (a i) (b j) ↔ i ≠ j := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact iff_of_true (mem_topNbhdFinset.mp ((hcross i j hij).2 (hb_mem j))) hij.ne
    · refine iff_of_false ?_ (not_ne_iff.mpr rfl)
      rw [← mem_topNbhdFinset]
      exact Finset.disjoint_left.mp (hK i).2 (hb_mem i)
    · exact iff_of_true (mem_topNbhdFinset.mp ((hcross j i hij).1 (hb_mem j))) hij.ne'
  have ha_inj : Function.Injective a := by
    intro i j hij
    by_contra hne
    have hadj : G.Adj (a j) (b j) := hij ▸ (hrel i j).mpr hne
    exact (hrel j j).mp hadj rfl
  have hb_inj : Function.Injective b := by
    intro i j hij
    by_contra hne
    have hadj : G.Adj (a i) (b i) := hij ▸ (hrel i j).mpr hne
    exact (hrel i i).mp hadj rfl
  exact ⟨⟨⟨a, ha_inj⟩, ⟨b, hb_inj⟩, fun {i j} ↦ by simp [hrel i j]⟩⟩

private lemma antichain_induction_step {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B] {G : BipartiteGraph A B} [DecidableRel G.Adj] {n s : ℕ} (hs : 2 ≤ s)
    (hn_free : G.IsInducedSubgraphFree (nLambda 2 s)) {𝒜 : Finset (Finset B)}
    (h𝒜sub : 𝒜 ⊆ Finset.univ.image (topNbhdFinset G))
    (h𝒜anti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset B))) :
    ∀ r t : ℕ, t + r = n →
      ∀ (a : Fin t → A) (K : Fin t → Finset B) (S : Finset (Finset B)),
        (∀ i, (K i).Nonempty ∧ Disjoint (K i) (topNbhdFinset G (a i))) →
        (∀ i j, i < j → K i ⊆ topNbhdFinset G (a j) ∧ K j ⊆ topNbhdFinset G (a i)) →
        S ⊆ 𝒜 → antichainRecBound n s r < S.card →
        (∀ i, ∀ Y ∈ S, Y \ topNbhdFinset G (a i) = K i) →
        Nonempty ((matching n).Embedding G) ∨ Nonempty ((coMatching n).Embedding G) := by
  classical
  intro r
  induction r with
  | zero =>
    intro t ht a K _ hK hcross _ _ _
    have htn : t = n := by omega
    subst htn
    exact Or.inr (exists_coMatching_of_tuple a K hK hcross)
  | succ r ih =>
    intro t htr a K S hK hcross hSsub hScard hSdiff
    have hSne : S.Nonempty := Finset.card_pos.mp (by rw [antichainRecBound_succ] at hScard; omega)
    obtain ⟨X₀, hX₀S, hX₀max⟩ := S.exists_max_image Finset.card hSne
    obtain ⟨a₀, _, ha₀⟩ := Finset.mem_image.mp (h𝒜sub (hSsub hX₀S))
    let S' : Finset (Finset B) := S.erase X₀
    let ℱ : Finset (Finset B) := S'.image (· \ X₀)
    have hS'_mem_A : ∀ Y ∈ S', ∃ x : A, topNbhdFinset G x = Y := by
      intro Y hYS'
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (h𝒜sub (hSsub (Finset.mem_of_mem_erase hYS')))
      exact ⟨x, hx⟩
    have hℱmem : ∀ Z ∈ ℱ, Z.card ∈ Finset.Icc 1 (s - 1) := by
      intro Z hZ
      obtain ⟨Y, hYS', rfl⟩ := Finset.mem_image.mp hZ
      have hYS : Y ∈ S := Finset.mem_of_mem_erase hYS'
      have hne : X₀ ≠ Y := (Finset.ne_of_mem_erase hYS').symm
      exact sdiff_card_mem_icc_of_antichain hs hn_free h𝒜sub h𝒜anti
        (hSsub hX₀S) (hSsub hYS) hne (hX₀max Y hYS)
    by_cases hbranch : sunflowerStepBound n s < ℱ.card
    · exact Or.inl
        (exists_matching_of_sunflowerStepBound_lt hS'_mem_A Finset.Subset.rfl hℱmem hbranch)
    · have hℱ_le : ℱ.card ≤ sunflowerStepBound n s := Nat.le_of_not_lt hbranch
      have hS'_card : sunflowerStepBound n s * antichainRecBound n s r < S'.card := by
        rw [antichainRecBound_succ] at hScard
        have heq : S'.card = S.card - 1 := Finset.card_erase_of_mem hX₀S
        omega
      have hfib : S'.card = ∑ K₀ ∈ ℱ, (S'.filter (· \ X₀ = K₀)).card :=
        Finset.card_eq_sum_card_fiberwise (fun Y hY ↦ Finset.mem_image_of_mem _ hY)
      have hex_K₀ : ∃ K₀ ∈ ℱ, antichainRecBound n s r < (S'.filter (· \ X₀ = K₀)).card := by
        by_contra! hle
        have hsum_le : S'.card ≤ ℱ.card * antichainRecBound n s r := by
          calc S'.card = ∑ K₀ ∈ ℱ, (S'.filter (· \ X₀ = K₀)).card := hfib
            _ ≤ ∑ _K₀ ∈ ℱ, antichainRecBound n s r := Finset.sum_le_sum hle
            _ = ℱ.card * antichainRecBound n s r := by rw [Finset.sum_const, smul_eq_mul]
        have hmul_le : ℱ.card * antichainRecBound n s r ≤
            sunflowerStepBound n s * antichainRecBound n s r :=
          Nat.mul_le_mul_right _ hℱ_le
        omega
      obtain ⟨K₀, hK₀ℱ, hK₀card⟩ := hex_K₀
      obtain ⟨Y₀, hY₀S', hY₀eq⟩ := Finset.mem_image.mp hK₀ℱ
      let S_next : Finset (Finset B) := S'.filter (· \ X₀ = K₀)
      let a' : Fin (t + 1) → A := Fin.snoc a a₀
      let K' : Fin (t + 1) → Finset B := Fin.snoc K K₀
      have hK₀_ne : K₀.Nonempty := by
        rw [← hY₀eq]
        exact Finset.sdiff_nonempty.mpr
          (h𝒜anti (hSsub (Finset.mem_of_mem_erase hY₀S')) (hSsub hX₀S)
            (Finset.ne_of_mem_erase hY₀S'))
      have hK₀_disj : Disjoint K₀ (topNbhdFinset G a₀) := by
        rw [ha₀, ← hY₀eq]
        exact Finset.sdiff_disjoint
      have hK' : ∀ j, (K' j).Nonempty ∧ Disjoint (K' j) (topNbhdFinset G (a' j)) := by
        intro j
        refine Fin.lastCases ?_ ?_ j
        · simpa [a', K'] using ⟨hK₀_ne, hK₀_disj⟩
        · intro i
          simpa [a', K'] using hK i
      have hK₀_sub : ∀ i : Fin t, K₀ ⊆ topNbhdFinset G (a i) := by
        intro i b hbK₀
        by_contra hb_not
        rw [← hY₀eq] at hbK₀
        obtain ⟨hbY₀, hb_not_X₀⟩ := Finset.mem_sdiff.mp hbK₀
        have hb_diff : b ∈ Y₀ \ topNbhdFinset G (a i) := Finset.mem_sdiff.mpr ⟨hbY₀, hb_not⟩
        rw [hSdiff i Y₀ (Finset.mem_of_mem_erase hY₀S'), ← hSdiff i X₀ hX₀S] at hb_diff
        exact hb_not_X₀ (Finset.mem_sdiff.mp hb_diff).1
      have hKi_sub : ∀ i : Fin t, K i ⊆ topNbhdFinset G a₀ := by
        intro i
        rw [ha₀, ← hSdiff i X₀ hX₀S]
        exact Finset.sdiff_subset
      have hcross' : ∀ i j : Fin (t + 1), i < j →
          K' i ⊆ topNbhdFinset G (a' j) ∧ K' j ⊆ topNbhdFinset G (a' i) := by
        intro i j hij
        revert hij
        refine Fin.lastCases ?_ ?_ j
        · revert i
          refine Fin.lastCases ?_ ?_
          · intro hlt
            exact False.elim (lt_irrefl _ hlt)
          · intro i' _
            simpa [a', K'] using ⟨hKi_sub i', hK₀_sub i'⟩
        · intro j' hij'
          have hi_lt : i.val < j'.val := hij'
          let i' : Fin t := ⟨i.val, by omega⟩
          have hi_eq : i = i'.castSucc := Fin.ext rfl
          have ha_eq : a' i = a i' := by rw [hi_eq]; simp [a']
          have hK_eq : K' i = K i' := by rw [hi_eq]; simp [K']
          rw [hK_eq, ha_eq]
          simpa [a', K'] using hcross i' j' hi_lt
      have hS_next_sub : S_next ⊆ 𝒜 := (Finset.filter_subset _ _).trans
        ((Finset.erase_subset _ _).trans hSsub)
      have hS_next_diff : ∀ j : Fin (t + 1), ∀ Y ∈ S_next, Y \ topNbhdFinset G (a' j) = K' j := by
        intro j Y hYS
        refine Fin.lastCases ?_ ?_ j
        · simpa [a', K', ha₀] using (Finset.mem_filter.mp hYS).2
        · intro i
          simpa [a', K'] using hSdiff i Y (Finset.mem_of_mem_erase (Finset.mem_filter.mp hYS).1)
      exact ih (t + 1) (by omega) a' K' S_next hK' hcross' hS_next_sub hK₀card hS_next_diff

private lemma card_antichain_topNbhd_le {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    {G : BipartiteGraph A B} [DecidableRel G.Adj] {n s : ℕ} (hs : 2 ≤ s)
    (hn_free : G.IsInducedSubgraphFree (nLambda 2 s))
    (hm_free : G.IsInducedSubgraphFree (matching n))
    (hc_free : G.IsInducedSubgraphFree (coMatching n))
    {𝒜 : Finset (Finset B)} (h𝒜sub : 𝒜 ⊆ Finset.univ.image (topNbhdFinset G))
    (h𝒜anti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset B))) :
    𝒜.card ≤ chainRefinementBound n s := by
  by_contra! hlt
  have hlt_rec : antichainRecBound n s n < 𝒜.card := by
    rw [chainRefinementBound_def] at hlt
    exact lt_of_le_of_lt (le_max_left _ _) hlt
  have hdisj := antichain_induction_step hs hn_free h𝒜sub h𝒜anti n 0 (Nat.zero_add n)
    Fin.elim0 Fin.elim0 𝒜 (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
    Finset.Subset.rfl hlt_rec (fun i ↦ Fin.elim0 i)
  rcases hdisj with ⟨⟨f⟩⟩ | ⟨⟨g⟩⟩
  · exact hm_free.elim f
  · exact hc_free.elim g

private lemma exists_partition_of_isInducedSubgraphFree_matching_two {A B : Type*}
    {G : BipartiteGraph A B} (n s : ℕ) (hG : G.IsInducedSubgraphFree (matching 2)) :
    ∃ PA : Fin (chainRefinementBound n s) → Set A,
      Pairwise (Function.onFun Disjoint PA) ∧
      (⋃ r, PA r) = Set.univ ∧
      ∀ r, (G.induce (PA r) Set.univ).IsInducedSubgraphFree (matching 2) := by
  refine ⟨fun r ↦ if r.val = 0 then Set.univ else ∅, ?_, ?_, ?_⟩
  · intro r₁ r₂ hne
    change Disjoint (if r₁.val = 0 then Set.univ else ∅) (if r₂.val = 0 then Set.univ else ∅)
    by_cases h₁ : r₁.val = 0
    · have h₂ : r₂.val ≠ 0 := fun h ↦ hne (Fin.ext (h₁.trans h.symm))
      simp [h₁, h₂]
    · simp [h₁]
  · ext a
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨⟨0, chainRefinementBound_pos n s⟩, by simp⟩
  · intro r
    exact hG.induce _ _

private lemma not_isInducedSubgraphFree_matching_zero {A B : Type*} (G : BipartiteGraph A B) :
    ¬ G.IsInducedSubgraphFree (matching 0) :=
  not_isInducedSubgraphFree_of_embedding
    ⟨⟨Fin.elim0, fun i ↦ i.elim0⟩, ⟨Fin.elim0, fun j ↦ j.elim0⟩, fun {i} _ ↦ i.elim0⟩

private lemma subsingleton_of_isInducedSubgraphFree_nLambda_two_zero {A B : Type*}
    {G : BipartiteGraph A B} (h : G.IsInducedSubgraphFree (nLambda 2 0)) : Subsingleton A := by
  refine ⟨fun a₁ a₂ ↦ ?_⟩
  by_contra hne
  have hA_inj : Function.Injective (fun p : Fin 2 × Unit ↦ if p.1 = 0 then a₁ else a₂) := by
    rintro ⟨i₁, ⟨⟩⟩ ⟨i₂, ⟨⟩⟩ heq
    refine Prod.ext ?_ rfl
    fin_cases i₁ <;> fin_cases i₂ <;> dsimp at heq
    · rfl
    · exact False.elim (hne heq)
    · exact False.elim (hne heq.symm)
    · rfl
  have hB_inj : Function.Injective (fun q : Fin 2 × Fin 0 ↦ (Fin.elim0 q.2 : B)) :=
    fun q ↦ Fin.elim0 q.2
  exact h.elim ⟨⟨_, hA_inj⟩, ⟨_, hB_inj⟩, fun {_} q ↦ Fin.elim0 q.2⟩

private lemma isInducedSubgraphFree_matching_two_of_subsingleton {A B : Type*} [Subsingleton A]
    (G : BipartiteGraph A B) : G.IsInducedSubgraphFree (matching 2) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have h01 : (0 : Fin 2) = 1 := f.topEmbedding.injective (Subsingleton.elim _ _)
  exact absurd h01 (by decide)

/-- **Bipartite chain-refinement theorem**: if a finite bipartite graph $G = (A, B, \mathcal{E})$
is induced-$2\Lambda_s$-free, induced-$n K_2$-free, and
induced-$\overline{n K_2}^{\mathrm{bip}}$-free, then the top part $A$ admits a partition into
`chainRefinementBound n s` pairwise-disjoint subsets $A_r$ such that every induced bipartite
subgraph $G[A_r, B]$ is $2 K_2$-free. -/
theorem exists_partition_matching_two_of_nLambda_two {A B : Type*} [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n s : ℕ}
    (hn_free : G.IsInducedSubgraphFree (nLambda 2 s))
    (hm_free : G.IsInducedSubgraphFree (matching n))
    (hc_free : G.IsInducedSubgraphFree (coMatching n)) :
    ∃ PA : Fin (chainRefinementBound n s) → Set A,
      Pairwise (Function.onFun Disjoint PA) ∧
      (⋃ r, PA r) = Set.univ ∧
      ∀ r, (G.induce (PA r) Set.univ).IsInducedSubgraphFree (matching 2) := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | _
  · obtain rfl : n = 0 := by omega
    exact False.elim (not_isInducedSubgraphFree_matching_zero G hm_free)
  · exact exists_partition_of_isInducedSubgraphFree_matching_two 1 s
      (hm_free.mono_right ⟨matchingEmbeddingOfLe (by omega)⟩)
  · rcases Nat.lt_trichotomy s 1 with hs0 | rfl | hs2
    · obtain rfl : s = 0 := by omega
      have := subsingleton_of_isInducedSubgraphFree_nLambda_two_zero hn_free
      exact exists_partition_of_isInducedSubgraphFree_matching_two n 0
        (isInducedSubgraphFree_matching_two_of_subsingleton G)
    · exact exists_partition_of_isInducedSubgraphFree_matching_two n 1
        ((isInducedSubgraphFree_nLambda_one_iff 2 G).mp hn_free)
    · classical
      have := Fintype.ofFinite A
      have := Fintype.ofFinite B
      let 𝒩 : Finset (Finset B) := Finset.univ.image (topNbhdFinset G)
      obtain ⟨𝒞, h𝒞card, h𝒞mem, h𝒞disj, h𝒞union⟩ :=
        Finset.exists_chain_partition_of_forall_antichain_le 𝒩 fun 𝒜 h𝒜sub h𝒜anti ↦
          card_antichain_topNbhd_le hs2 hn_free hm_free hc_free h𝒜sub h𝒜anti
      let e : Fin 𝒞.card ≃ 𝒞 :=
        (Fin.castOrderIso (Fintype.card_coe 𝒞).symm).toEquiv.trans (Fintype.equivFin 𝒞).symm
      let C_of : Fin (chainRefinementBound n s) → Finset (Finset B) := fun r ↦
        if hr : r.val < 𝒞.card then (e ⟨r.val, hr⟩).val else ∅
      let PA : Fin (chainRefinementBound n s) → Set A := fun r ↦
        {a : A | topNbhdFinset G a ∈ C_of r}
      refine ⟨PA, ?_, ?_, ?_⟩
      · intro r₁ r₂ hne
        change Disjoint (PA r₁) (PA r₂)
        rw [Set.disjoint_left]
        intro a ha₁ ha₂
        by_cases h₁ : r₁.val < 𝒞.card <;> by_cases h₂ : r₂.val < 𝒞.card
        · simp only [PA, Set.mem_ofPred_eq, C_of, h₁, h₂, ↓reduceDIte] at ha₁ ha₂
          have hCne : (e ⟨r₁.val, h₁⟩).val ≠ (e ⟨r₂.val, h₂⟩).val := fun heq ↦
            hne (Fin.ext (Fin.mk.inj_iff.mp (e.injective (Subtype.ext heq))))
          exact Finset.disjoint_left.mp
            (h𝒞disj (e ⟨r₁.val, h₁⟩).property (e ⟨r₂.val, h₂⟩).property hCne) ha₁ ha₂
        · simp [PA, C_of, h₂] at ha₂
        · simp [PA, C_of, h₁] at ha₁
        · simp [PA, C_of, h₁] at ha₁
      · ext a
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        have ha𝒩 : topNbhdFinset G a ∈ 𝒩 := Finset.mem_image_of_mem _ (Finset.mem_univ a)
        rw [← h𝒞union, Finset.mem_biUnion] at ha𝒩
        obtain ⟨C, hC, haC⟩ := ha𝒩
        let i : Fin 𝒞.card := e.symm ⟨C, hC⟩
        have hlt : i.val < chainRefinementBound n s := lt_of_lt_of_le i.isLt h𝒞card
        refine ⟨⟨i.val, hlt⟩, ?_⟩
        have hC_eq : C_of ⟨i.val, hlt⟩ = C := by
          simp only [C_of, i.isLt, ↓reduceDIte]
          have he_eq : e ⟨i.val, i.isLt⟩ = ⟨C, hC⟩ := by simp [i]
          exact congrArg Subtype.val he_eq
        simpa [PA, hC_eq] using haC
      · intro r
        rw [isInducedSubgraphFree_matching_two_iff]
        intro a₁ a₂
        by_cases hr : r.val < 𝒞.card
        · have hchain : IsChain (· ⊆ ·) ((C_of r : Finset (Finset B)) : Set (Finset B)) := by
            simpa [C_of, hr] using (h𝒞mem (e ⟨r.val, hr⟩).val (e ⟨r.val, hr⟩).property).2.2
          have ha₁_mem : topNbhdFinset G a₁.val ∈ C_of r := a₁.property
          have ha₂_mem : topNbhdFinset G a₂.val ∈ C_of r := a₂.property
          have hsub_or : topNbhdFinset G a₁.val ⊆ topNbhdFinset G a₂.val ∨
              topNbhdFinset G a₂.val ⊆ topNbhdFinset G a₁.val := by
            by_cases heq : topNbhdFinset G a₁.val = topNbhdFinset G a₂.val
            · exact Or.inl (heq ▸ Finset.Subset.rfl)
            · exact hchain (Finset.mem_coe.mpr ha₁_mem) (Finset.mem_coe.mpr ha₂_mem) heq
          rcases hsub_or with hsub | hsub
          · left
            intro b hb
            exact mem_topNbhdFinset.mp (hsub (mem_topNbhdFinset.mpr hb))
          · right
            intro b hb
            exact mem_topNbhdFinset.mp (hsub (mem_topNbhdFinset.mpr hb))
        · exfalso
          have ha₁_mem : topNbhdFinset G a₁.val ∈ C_of r := a₁.property
          simp [C_of, hr] at ha₁_mem

end ChainRefinement

end PaperLib.BipartiteGraph
