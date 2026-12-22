module

public import PaperLib.Order.WellQuasiOrder.OmegaVector
public import Mathlib.Order.WellQuasiOrder

import PaperLib.Order.WellQuasiOrder.ForbiddenBasis

/-!
# Cone Removal, Dickson $\omega$-Ideal Decomposition, and Sequential Compactness

This module completes the theory of extended natural vectors $S \to \mathrm{WithTop}\,\mathbb{N}$
($\mathbb{N}_\omega^S$) and downward $\omega$-ideals begun in
`PaperLib.Order.WellQuasiOrder.OmegaVector`:

1. **Caps, cone removal, and fibered lower sets**: `Order.singleCoordCap`,
   `Order.coneDiffGenerators`, `Order.IsFirstCoordLowerSet`, `Order.IsIrredundantFiberedBasis`,
   upper-cone complement, cone removal, and `Order.pairwiseInfOmegaVec`.
2. **Dickson $\omega$-ideal decomposition and antichain uniqueness**: finite $\omega$-ideal
   decomposition on `[Finite S]`, antichain reduction on arbitrary $S$, canonical antichain
   uniqueness on `[Finite S]`, and $A$-fibered irredundant decompositions and uniqueness.
3. **Noetherian stabilization and sequential compactness**: finite stabilization of antitone
   lower-set and fibered lower-set chains, `Order.TendstoWithTopNat`, `Order.TendstoOmegaVec`,
   subsequence compactness of $\mathbb{N}_\omega^S$, and limit closure of lower sets.

## Main declarations

- `Order.singleCoordCap`, `Order.coneDiffGenerators`, `Order.pairwiseInfOmegaVec`:
  caps $\chi_{s, k}$, cone-difference generators $\Delta(v, u)$, and meet families $B_1 \sqcap B_2$.
- `Order.IsFirstCoordLowerSet`, `Order.IsIrredundantFiberedBasis`: first-coordinate lower sets in
  $P \times A$ and irredundant fibered bases in $\mathbb{N}_\omega^S \times A$.
- `Order.compl_Ici_eq_biUnion_omegaIdeal_singleCoordCap`,
  `Order.omegaIdeal_sdiff_Ici_eq_biUnion_coneDiffGenerators`,
  `Order.biUnion_omegaIdeal_inter_biUnion_omegaIdeal`: cone removal and binary intersections.
- `Order.isLowerSet_iff_exists_finset_omegaIdeal`,
  `Order.exists_subset_isAntichain_biUnion_omegaIdeal_eq`,
  `Order.eq_of_isAntichain_of_biUnion_omegaIdeal_eq`,
  `Order.isFirstCoordLowerSet_iff_exists_finset_fiberedOmegaIdeal`,
  `Order.eq_of_isIrredundantFiberedBasis_of_biUnion_eq`: Dickson decomposition and uniqueness.
- `Order.exists_forall_ge_eq_iInter_of_antitone_isLowerSet`,
  `Order.exists_forall_ge_eq_of_antitone_isFirstCoordLowerSet`: Noetherian chain stabilization.
- `Order.TendstoWithTopNat`, `Order.TendstoOmegaVec`, `Order.exists_strictMono_tendstoWithTopNat`,
  `Order.exists_strictMono_tendstoOmegaVec`,
  `Order.TendstoOmegaVec.omegaIdeal_subset_of_isLowerSet`: sequential compactness and limits.

## References

* Haoran Zhu, *The k-aggregation Closure for Covering Sets*, arXiv:1911.12943 (2019) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order

section ConeDiffAndFibered

variable {S A P : Type*}

/-- Single-coordinate cap vector $\chi_{s, k} \in \mathbb{N}_\omega^S$, equal to $k$ at $s$ and
$\top$ at every $s' \ne s$. -/
noncomputable def singleCoordCap (s : S) (k : ℕ) : S → WithTop ℕ := by
  classical exact fun s' ↦ if s' = s then (k : WithTop ℕ) else ⊤

/-- Definitional unfolding of the single-coordinate cap vector `Order.singleCoordCap s k`. -/
lemma singleCoordCap_def (s : S) (k : ℕ) :
    singleCoordCap s k =
      (by classical exact fun s' ↦ if s' = s then (k : WithTop ℕ) else ⊤) := rfl

/-- Coordinatewise evaluation of `Order.singleCoordCap s k` at $s' \in S$. -/
@[simp, grind =]
lemma singleCoordCap_apply (s : S) (k : ℕ) (s' : S) [Decidable (s' = s)] :
    singleCoordCap s k s' = if s' = s then (k : WithTop ℕ) else ⊤ := by
  classical dsimp only [singleCoordCap]; split_ifs <;> rfl

/-- Evaluating `Order.singleCoordCap s k` at $s$ yields $(k : \mathrm{WithTop}\,\mathbb{N})$. -/
lemma singleCoordCap_self (s : S) (k : ℕ) :
    singleCoordCap s k s = (k : WithTop ℕ) := by classical simp [singleCoordCap]

/-- Evaluating `Order.singleCoordCap s k` at any coordinate $s' \ne s$ yields $\top$. -/
lemma singleCoordCap_of_ne {s s' : S} (h : s' ≠ s) (k : ℕ) :
    singleCoordCap s k s' = ⊤ := by classical simp [singleCoordCap, h]

/-- Membership of $w : S \to \mathbb{N}$ in `Order.omegaIdeal (Order.singleCoordCap s k)` holds
iff $w(s) \le k$. -/
@[grind =]
lemma mem_omegaIdeal_singleCoordCap_iff {s : S} {k : ℕ} {w : S → ℕ} :
    w ∈ omegaIdeal (singleCoordCap s k) ↔ w s ≤ k := by
  rw [mem_omegaIdeal_iff]
  refine ⟨fun h ↦ WithTop.coe_le_coe.mp ((h s).trans_eq (singleCoordCap_self s k)), fun h s' ↦ ?_⟩
  by_cases hs' : s' = s
  · subst hs'
    exact (WithTop.coe_le_coe.mpr h).trans_eq (singleCoordCap_self s' k).symm
  · exact (singleCoordCap_of_ne hs' k).symm ▸ le_top

/-- Cone-difference generator `Finset`
$\Delta(v, u) = \{v \sqcap \chi_{s, u(s) - 1} \mid s \in S,\; 0 < u(s)\}$ on `[Fintype S]`. -/
noncomputable def coneDiffGenerators [Fintype S] (v : S → WithTop ℕ) (u : S → ℕ) :
    Finset (S → WithTop ℕ) := by
  classical
  exact ((Finset.univ : Finset S).filter fun s ↦ 0 < u s).image
    (fun s ↦ v ⊓ singleCoordCap s (u s - 1))

/-- Definitional unfolding of `Order.coneDiffGenerators v u` on `[Fintype S]`. -/
lemma coneDiffGenerators_def [Fintype S] (v : S → WithTop ℕ) (u : S → ℕ) :
    coneDiffGenerators v u =
      (by
        classical
        exact ((Finset.univ : Finset S).filter fun s ↦ 0 < u s).image
          (fun s ↦ v ⊓ singleCoordCap s (u s - 1))) := rfl

/-- On `[Fintype S]`, $w \in \Delta(v, u)$ (`Order.coneDiffGenerators v u`) iff
$w = v \sqcap \chi_{s, u(s) - 1}$ for some $s \in S$ with $0 < u(s)$. -/
@[simp, grind =]
lemma mem_coneDiffGenerators_iff [Fintype S] {v w : S → WithTop ℕ} {u : S → ℕ} :
    w ∈ coneDiffGenerators v u ↔
      ∃ s : S, 0 < u s ∧ v ⊓ singleCoordCap s (u s - 1) = w := by
  classical
  simp only [coneDiffGenerators, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A subset $W \subseteq P \times A$ is *first-coordinate downward-closed* if $w_1 \le w_2$ and
$(w_2, a) \in W$ imply $(w_1, a) \in W$. -/
def IsFirstCoordLowerSet [LE P] (W : Set (P × A)) : Prop :=
  ∀ ⦃w₁ w₂ : P⦄ {a : A}, w₁ ≤ w₂ → (w₂, a) ∈ W → (w₁, a) ∈ W

/-- On `[LE P]`, `Order.IsFirstCoordLowerSet W` holds iff $w_1 \le w_2$ and $(w_2, a) \in W$
imply $(w_1, a) \in W$. -/
@[simp, grind =]
lemma isFirstCoordLowerSet_iff [LE P] {W : Set (P × A)} :
    IsFirstCoordLowerSet W ↔ ∀ ⦃w₁ w₂ : P⦄ {a : A}, w₁ ≤ w₂ → (w₂, a) ∈ W → (w₁, a) ∈ W := Iff.rfl

/-- `Order.IsFirstCoordLowerSet W` holds iff every $A$-fiber $\{w \in P \mid (w, a) \in W\}$ is a
lower set in $P$. -/
lemma isFirstCoordLowerSet_iff_forall_fiber_isLowerSet [LE P] {W : Set (P × A)} :
    IsFirstCoordLowerSet W ↔ ∀ a : A, IsLowerSet {w : P | (w, a) ∈ W} :=
  ⟨fun h _ _ _ hle hw₂ ↦ h hle hw₂, fun h _ _ a hle hw₂ ↦ h a hle hw₂⟩

/-- Every fibered downward $\omega$-ideal `Order.fiberedOmegaIdeal p` is first-coordinate
downward-closed. -/
theorem isFirstCoordLowerSet_fiberedOmegaIdeal (p : (S → WithTop ℕ) × A) :
    IsFirstCoordLowerSet (fiberedOmegaIdeal p) := by
  intro w₁ w₂ a hle hw₂
  rw [mem_fiberedOmegaIdeal_iff_mem_omegaIdeal] at hw₂ ⊢
  exact ⟨hw₂.1, isLowerSet_omegaIdeal p.1 hle hw₂.2⟩

/-- Any finite union of fibered downward $\omega$-ideals is first-coordinate downward-closed. -/
theorem isFirstCoordLowerSet_biUnion_fiberedOmegaIdeal (B : Finset ((S → WithTop ℕ) × A)) :
    IsFirstCoordLowerSet (⋃ p ∈ B, fiberedOmegaIdeal p) :=
  fun _ _ _ hle hw₂ ↦ let ⟨p, hpB, hwp⟩ := Set.mem_iUnion₂.mp hw₂
    Set.mem_biUnion hpB (isFirstCoordLowerSet_fiberedOmegaIdeal p hle hwp)

/-- A finite family $B \subseteq \mathbb{N}_\omega^S \times A$ is an *irredundant fibered basis* if
for all $p, q \in B$, $p.2 = q.2$ and $p.1 \le q.1$ imply $p = q$. -/
def IsIrredundantFiberedBasis (B : Finset ((S → WithTop ℕ) × A)) : Prop :=
  ∀ ⦃p q : (S → WithTop ℕ) × A⦄, p ∈ B → q ∈ B → p.2 = q.2 → p.1 ≤ q.1 → p = q

/-- `Order.IsIrredundantFiberedBasis B` holds iff $p, q \in B$ with $p.2 = q.2$ and $p.1 \le q.1$
satisfy $p = q$. -/
@[simp, grind =]
lemma isIrredundantFiberedBasis_iff {B : Finset ((S → WithTop ℕ) × A)} :
    IsIrredundantFiberedBasis B ↔
      ∀ ⦃p q : (S → WithTop ℕ) × A⦄, p ∈ B → q ∈ B → p.2 = q.2 → p.1 ≤ q.1 → p = q := Iff.rfl

end ConeDiffAndFibered

section ConeRemoval

variable {S : Type*}

/-- The complement of the principal upper cone `Set.Ici u` in $S \to \mathbb{N}$ is the union of
single-coordinate cap ideals over all $s : S$ with $0 < u(s)$. -/
theorem compl_Ici_eq_biUnion_omegaIdeal_singleCoordCap (u : S → ℕ) :
    (Set.Ici u)ᶜ = ⋃ (s : S) (_ : 0 < u s), omegaIdeal (singleCoordCap s (u s - 1)) := by
  ext w
  simp only [Set.mem_compl_iff, Set.mem_Ici, Pi.le_def, not_forall, not_le, Set.mem_iUnion,
    exists_prop, mem_omegaIdeal_singleCoordCap_iff]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, by omega, by omega⟩, fun ⟨s, hpos, hs⟩ ↦ ⟨s, by omega⟩⟩

/-- Removing `Set.Ici u` from `Order.omegaIdeal v` yields the union of
`Order.omegaIdeal (v ⊓ singleCoordCap s (u s - 1))` over $s : S$ with $0 < u(s)$. -/
theorem omegaIdeal_sdiff_Ici (v : S → WithTop ℕ) (u : S → ℕ) :
    omegaIdeal v \ Set.Ici u =
      ⋃ (s : S) (_ : 0 < u s), omegaIdeal (v ⊓ singleCoordCap s (u s - 1)) := by
  ext w
  rw [Set.mem_sdiff, ← Set.mem_compl_iff, compl_Ici_eq_biUnion_omegaIdeal_singleCoordCap]
  simp only [Set.mem_iUnion, exists_prop, omegaIdeal_inf, Set.mem_inter_iff]
  exact ⟨fun ⟨hwv, s, hpos, hws⟩ ↦ ⟨s, hpos, hwv, hws⟩,
    fun ⟨s, hpos, hwv, hws⟩ ↦ ⟨hwv, s, hpos, hws⟩⟩

/-- On `[Fintype S]`, removing `Set.Ici u` from `Order.omegaIdeal v` equals the union of
`Order.omegaIdeal v'` over $v' \in \Delta(v, u)$ (`Order.coneDiffGenerators v u`). -/
theorem omegaIdeal_sdiff_Ici_eq_biUnion_coneDiffGenerators [Fintype S] (v : S → WithTop ℕ)
    (u : S → ℕ) :
    omegaIdeal v \ Set.Ici u = ⋃ v' ∈ coneDiffGenerators v u, omegaIdeal v' := by
  rw [omegaIdeal_sdiff_Ici]
  ext w
  simp only [Set.mem_iUnion, exists_prop, mem_coneDiffGenerators_iff]
  exact ⟨fun ⟨s, hpos, hw⟩ ↦ ⟨v ⊓ singleCoordCap s (u s - 1), ⟨s, hpos, rfl⟩, hw⟩,
    fun ⟨_, ⟨s, hpos, rfl⟩, hw⟩ ↦ ⟨s, hpos, hw⟩⟩

/-- Pairwise coordinatewise meet `Finset` $\{v_1 \sqcap v_2 \mid v_1 \in B_1,\; v_2 \in B_2\}$. -/
noncomputable def pairwiseInfOmegaVec (B₁ B₂ : Finset (S → WithTop ℕ)) :
    Finset (S → WithTop ℕ) := by
  classical exact (B₁ ×ˢ B₂).image fun p ↦ p.1 ⊓ p.2

/-- Definitional unfolding of the pairwise meet family `Order.pairwiseInfOmegaVec B₁ B₂`. -/
lemma pairwiseInfOmegaVec_def (B₁ B₂ : Finset (S → WithTop ℕ)) :
    pairwiseInfOmegaVec B₁ B₂ = (by classical exact (B₁ ×ˢ B₂).image fun p ↦ p.1 ⊓ p.2) := rfl

/-- Membership in `Order.pairwiseInfOmegaVec B₁ B₂` holds iff $v = v_1 \sqcap v_2$ for some
$v_1 \in B_1$ and $v_2 \in B_2$. -/
@[simp, grind =]
lemma mem_pairwiseInfOmegaVec_iff {B₁ B₂ : Finset (S → WithTop ℕ)} {v : S → WithTop ℕ} :
    v ∈ pairwiseInfOmegaVec B₁ B₂ ↔ ∃ v₁ ∈ B₁, ∃ v₂ ∈ B₂, v₁ ⊓ v₂ = v := by
  classical
  simp only [pairwiseInfOmegaVec, Finset.mem_image, Finset.mem_product, Prod.exists]
  tauto

/-- Binary intersection of two finite unions of downward $\omega$-ideals equals the union over their
pairwise coordinatewise meets `Order.pairwiseInfOmegaVec B₁ B₂`. -/
theorem biUnion_omegaIdeal_inter_biUnion_omegaIdeal (B₁ B₂ : Finset (S → WithTop ℕ)) :
    (⋃ v₁ ∈ B₁, omegaIdeal v₁) ∩ (⋃ v₂ ∈ B₂, omegaIdeal v₂) =
      ⋃ v ∈ pairwiseInfOmegaVec B₁ B₂, omegaIdeal v := by
  ext w
  simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, mem_pairwiseInfOmegaVec_iff]
  refine ⟨fun ⟨⟨v₁, hv₁, hw₁⟩, ⟨v₂, hv₂, hw₂⟩⟩ ↦
      ⟨v₁ ⊓ v₂, ⟨v₁, hv₁, v₂, hv₂, rfl⟩, by rw [omegaIdeal_inf]; exact ⟨hw₁, hw₂⟩⟩,
    fun ⟨_, ⟨v₁, hv₁, v₂, hv₂, rfl⟩, hw⟩ ↦ ?_⟩
  rw [omegaIdeal_inf] at hw
  exact ⟨⟨v₁, hv₁, hw.1⟩, ⟨v₂, hv₂, hw.2⟩⟩

end ConeRemoval

section DecompositionAndUniqueness

variable {S A : Type*}

/-- Every finite union of downward $\omega$-ideals in $S \to \mathbb{N}$ is a lower set. -/
theorem isLowerSet_biUnion_omegaIdeal (B : Finset (S → WithTop ℕ)) :
    IsLowerSet (⋃ v ∈ B, omegaIdeal v) :=
  isLowerSet_iUnion₂ fun v _ ↦ isLowerSet_omegaIdeal v

private lemma biUnion_omegaIdeal_sdiff_Ici [Fintype S] (B : Finset (S → WithTop ℕ)) (u : S → ℕ) :
    (⋃ v ∈ B, omegaIdeal v) \ Set.Ici u =
      ⋃ v' ∈ (by classical exact B.biUnion fun v ↦ coneDiffGenerators v u), omegaIdeal v' := by
  classical
  ext w
  simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨v, hvB, hwv⟩, hwu⟩
    have hw_diff : w ∈ omegaIdeal v \ Set.Ici u := ⟨hwv, hwu⟩
    rw [omegaIdeal_sdiff_Ici_eq_biUnion_coneDiffGenerators] at hw_diff
    rcases Set.mem_iUnion₂.mp hw_diff with ⟨v', hv', hwv'⟩
    exact ⟨v', ⟨v, hvB, hv'⟩, hwv'⟩
  · rintro ⟨v', ⟨v, hvB, hv'⟩, hwv'⟩
    have hw_diff : w ∈ omegaIdeal v \ Set.Ici u := by
      rw [omegaIdeal_sdiff_Ici_eq_biUnion_coneDiffGenerators]
      exact Set.mem_biUnion hv' hwv'
    exact ⟨⟨v, hvB, hw_diff.1⟩, hw_diff.2⟩

/-- **Dickson's Finite $\omega$-Ideal Decomposition Theorem**: On `[Finite S]`, a subset
$W \subseteq S \to \mathbb{N}$ is a lower set iff $W$ is a finite union of downward
$\omega$-ideals. -/
theorem isLowerSet_iff_exists_finset_omegaIdeal [Finite S] {W : Set (S → ℕ)} :
    IsLowerSet W ↔ ∃ B : Finset (S → WithTop ℕ), W = ⋃ v ∈ B, omegaIdeal v := by
  cases nonempty_fintype S
  classical
  refine ⟨fun hW ↦ ?_, fun ⟨B, hB⟩ ↦ hB ▸ isLowerSet_biUnion_omegaIdeal B⟩
  obtain ⟨Fset, hFfin, hFbasis⟩ := isLowerSet_iff_exists_finite_isForbiddenBasis.mp hW
  let F : Finset (S → ℕ) := hFfin.toFinset
  have hW_eq : W = Set.univ \ ⋃ u ∈ F, Set.Ici u := by
    ext w
    rw [hFbasis.mem_iff]
    simp only [F, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_iUnion, exists_prop,
      Set.mem_Ici, hFfin.mem_toFinset, not_exists, not_and]
  suffices ∀ G : Finset (S → ℕ),
      ∃ B : Finset (S → WithTop ℕ), (Set.univ \ ⋃ u ∈ G, Set.Ici u) = ⋃ v ∈ B, omegaIdeal v by
    rcases this F with ⟨B, hB⟩
    exact ⟨B, hW_eq.trans hB⟩
  intro G
  induction G using Finset.induction_on with
  | empty =>
    refine ⟨{⊤}, ?_⟩
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.sdiff_empty,
      Finset.mem_singleton, Set.iUnion_iUnion_eq_left, omegaIdeal_top]
  | @insert u G _ ih =>
    rcases ih with ⟨B, hB⟩
    refine ⟨B.biUnion fun v ↦ coneDiffGenerators v u, ?_⟩
    have hdiff : (Set.univ \ ⋃ x ∈ insert u G, Set.Ici x) =
        ((Set.univ \ ⋃ x ∈ G, Set.Ici x) \ Set.Ici u) := by
      ext w
      simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, Set.mem_sdiff, Set.mem_univ,
        true_and, Set.mem_union, Set.mem_Ici, not_or]
      tauto
    rw [hdiff, hB]
    exact biUnion_omegaIdeal_sdiff_Ici B u

/-- Every finite family $B : \mathrm{Finset}\,(S \to \mathrm{WithTop}\,\mathbb{N})$ contains an
antichain subfamily $B_0 \subseteq B$ generating the same union of downward $\omega$-ideals. -/
theorem exists_subset_isAntichain_biUnion_omegaIdeal_eq (B : Finset (S → WithTop ℕ)) :
    ∃ B₀ : Finset (S → WithTop ℕ), B₀ ⊆ B ∧
      IsAntichain (· ≤ ·) (B₀ : Set (S → WithTop ℕ)) ∧
      (⋃ v ∈ B₀, omegaIdeal v) = ⋃ v ∈ B, omegaIdeal v := by
  classical
  let B₀ : Finset (S → WithTop ℕ) := B.filter fun v ↦ Maximal (· ∈ B) v
  refine ⟨B₀, Finset.filter_subset _ B, fun v₁ hv₁ v₂ hv₂ hne hle ↦
      hne (le_antisymm hle ((Finset.mem_filter.mp hv₁).2.2 (Finset.mem_filter.mp hv₂).1 hle)),
    Set.Subset.antisymm (Set.biUnion_mono (Finset.filter_subset _ B) fun _ _ ↦ le_rfl)
      fun w hw ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp hw with ⟨v, hvB, hwv⟩
  obtain ⟨u, hvu, hmax⟩ := B.exists_le_maximal hvB
  exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hmax.1, hmax⟩)
    (omegaIdeal_subset_omegaIdeal_iff.mpr hvu hwv)

/-- On `[Finite S]`, $W \subseteq S \to \mathbb{N}$ is a lower set iff $W$ is the union of downward
$\omega$-ideals over an antichain `Finset` in $S \to \mathrm{WithTop}\,\mathbb{N}$. -/
theorem isLowerSet_iff_exists_isAntichain_finset_omegaIdeal [Finite S] {W : Set (S → ℕ)} :
    IsLowerSet W ↔ ∃ B : Finset (S → WithTop ℕ),
      IsAntichain (· ≤ ·) (B : Set (S → WithTop ℕ)) ∧ W = ⋃ v ∈ B, omegaIdeal v := by
  refine ⟨fun hW ↦ ?_, fun ⟨B, _, hB⟩ ↦ hB ▸ isLowerSet_biUnion_omegaIdeal B⟩
  obtain ⟨B', rfl⟩ := isLowerSet_iff_exists_finset_omegaIdeal.mp hW
  obtain ⟨B, _, hanti, heq⟩ := exists_subset_isAntichain_biUnion_omegaIdeal_eq B'
  exact ⟨B, hanti, heq.symm⟩

private lemma subset_of_isAntichain_of_biUnion_omegaIdeal_subset [Finite S]
    {B₁ B₂ : Finset (S → WithTop ℕ)}
    (h₁ : IsAntichain (· ≤ ·) (B₁ : Set (S → WithTop ℕ)))
    (hsub : (⋃ v ∈ B₁, omegaIdeal v) ⊆ ⋃ v ∈ B₂, omegaIdeal v)
    (hsub' : (⋃ v ∈ B₂, omegaIdeal v) ⊆ ⋃ v ∈ B₁, omegaIdeal v) :
    B₁ ⊆ B₂ := by
  intro v hv₁
  obtain ⟨u, hu₂, hvu⟩ := omegaIdeal_subset_biUnion_iff.mp
    ((Set.subset_biUnion_of_mem hv₁).trans hsub)
  obtain ⟨v', hv'₁, huv'⟩ := omegaIdeal_subset_biUnion_iff.mp
    ((Set.subset_biUnion_of_mem hu₂).trans hsub')
  have hvv' : v = v' := h₁.eq hv₁ hv'₁ (hvu.trans huv')
  subst hvv'
  exact le_antisymm hvu huv' ▸ hu₂

/-- **Canonical Antichain Uniqueness of $\omega$-Ideal Bases**: On `[Finite S]`, any two antichain
`Finset`s $B_1, B_2 \subseteq S \to \mathrm{WithTop}\,\mathbb{N}$ generating the same union of
downward $\omega$-ideals are equal. -/
theorem eq_of_isAntichain_of_biUnion_omegaIdeal_eq [Finite S]
    {B₁ B₂ : Finset (S → WithTop ℕ)}
    (h₁ : IsAntichain (· ≤ ·) (B₁ : Set (S → WithTop ℕ)))
    (h₂ : IsAntichain (· ≤ ·) (B₂ : Set (S → WithTop ℕ)))
    (heq : (⋃ v ∈ B₁, omegaIdeal v) = ⋃ v ∈ B₂, omegaIdeal v) :
    B₁ = B₂ :=
  Finset.Subset.antisymm
    (subset_of_isAntichain_of_biUnion_omegaIdeal_subset h₁ heq.subset heq.superset)
    (subset_of_isAntichain_of_biUnion_omegaIdeal_subset h₂ heq.superset heq.subset)

/-- Set-level canonical antichain uniqueness on `[Finite S]`: any two antichains
$B_1, B_2 \subseteq S \to \mathrm{WithTop}\,\mathbb{N}$ generating the same union of downward
$\omega$-ideals are equal. -/
theorem eq_of_isAntichain_set_of_biUnion_omegaIdeal_eq [Finite S]
    {B₁ B₂ : Set (S → WithTop ℕ)}
    (h₁ : IsAntichain (· ≤ ·) B₁) (h₂ : IsAntichain (· ≤ ·) B₂)
    (heq : (⋃ v ∈ B₁, omegaIdeal v) = ⋃ v ∈ B₂, omegaIdeal v) :
    B₁ = B₂ := by
  have hfin₁ : B₁.Finite := WellQuasiOrderedLE.finite_of_isAntichain h₁
  have hfin₂ : B₂.Finite := WellQuasiOrderedLE.finite_of_isAntichain h₂
  have hfeq : hfin₁.toFinset = hfin₂.toFinset := by
    apply eq_of_isAntichain_of_biUnion_omegaIdeal_eq
      (by rwa [hfin₁.coe_toFinset]) (by rwa [hfin₂.coe_toFinset])
    simpa only [hfin₁.mem_toFinset, hfin₂.mem_toFinset] using heq
  rw [← hfin₁.coe_toFinset, ← hfin₂.coe_toFinset, hfeq]

/-- Every finite family $B : \mathrm{Finset}\,((S \to \mathrm{WithTop}\,\mathbb{N}) \times A)$
contains an irredundant fibered subfamily $B_0 \subseteq B$ generating the same union of fibered
downward $\omega$-ideals. -/
theorem exists_subset_isIrredundantFiberedBasis_biUnion_eq
    (B : Finset ((S → WithTop ℕ) × A)) :
    ∃ B₀ : Finset ((S → WithTop ℕ) × A), B₀ ⊆ B ∧
      IsIrredundantFiberedBasis B₀ ∧
      (⋃ p ∈ B₀, fiberedOmegaIdeal p) = ⋃ p ∈ B, fiberedOmegaIdeal p := by
  classical
  let B₀ : Finset ((S → WithTop ℕ) × A) :=
    B.filter fun p ↦ Maximal (fun v : S → WithTop ℕ ↦ (v, p.2) ∈ B) p.1
  refine ⟨B₀, Finset.filter_subset _ B, fun p q hp hq heq hle ↦
      Prod.ext (le_antisymm hle ((Finset.mem_filter.mp hp).2.2
        (heq ▸ (Finset.mem_filter.mp hq).1) hle)) heq,
    Set.Subset.antisymm (Set.biUnion_mono (Finset.filter_subset _ B) fun _ _ ↦ le_rfl)
      fun x hx ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp hx with ⟨p, hpB, hxp⟩
  let fib : Finset (S → WithTop ℕ) := (B.filter fun q ↦ q.2 = p.2).image Prod.fst
  obtain ⟨u, hpu, humax⟩ :=
    fib.exists_le_maximal (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpB, rfl⟩, rfl⟩)
  have huB : (u, p.2) ∈ B := by
    rcases Finset.mem_image.mp humax.1 with ⟨q, hq, rfl⟩
    exact (Finset.mem_filter.mp hq).2 ▸ (Finset.mem_filter.mp hq).1
  have huB₀ : (u, p.2) ∈ B₀ := Finset.mem_filter.mpr ⟨huB, huB, fun v hvB huv ↦ humax.2
    (Finset.mem_image.mpr ⟨(v, p.2), Finset.mem_filter.mpr ⟨hvB, rfl⟩, rfl⟩) huv⟩
  exact Set.mem_biUnion huB₀
    ((fiberedOmegaIdeal_subset_fiberedOmegaIdeal_iff (p₁ := p) (p₂ := (u, p.2))).mpr ⟨rfl, hpu⟩ hxp)

/-- On `[Finite S]` and `[Finite A]`, a subset $W \subseteq (S \to \mathbb{N}) \times A$ satisfies
`Order.IsFirstCoordLowerSet W` iff $W$ is a finite union of fibered downward $\omega$-ideals. -/
theorem isFirstCoordLowerSet_iff_exists_finset_fiberedOmegaIdeal [Finite S] [Finite A]
    {W : Set ((S → ℕ) × A)} :
    IsFirstCoordLowerSet W ↔
      ∃ B : Finset ((S → WithTop ℕ) × A), W = ⋃ p ∈ B, fiberedOmegaIdeal p := by
  cases nonempty_fintype A
  classical
  refine ⟨fun hW ↦ ?_, fun ⟨B, hB⟩ ↦ hB ▸ isFirstCoordLowerSet_biUnion_fiberedOmegaIdeal B⟩
  choose Ba hBa using fun a : A ↦ isLowerSet_iff_exists_finset_omegaIdeal.mp
    ((isFirstCoordLowerSet_iff_forall_fiber_isLowerSet.mp hW) a)
  let B : Finset ((S → WithTop ℕ) × A) :=
    Finset.univ.biUnion fun a : A ↦ (Ba a).image fun v ↦ (v, a)
  refine ⟨B, ?_⟩
  ext ⟨w, a⟩
  have hwa : (w, a) ∈ W ↔ w ∈ ⋃ v ∈ Ba a, omegaIdeal v := by
    simpa only [Set.mem_ofPred_eq] using Set.ext_iff.mp (hBa a) w
  rw [hwa]
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · rcases Set.mem_iUnion₂.mp hw with ⟨v, hv, hwv⟩
    exact Set.mem_biUnion
      (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩)
      (mem_fiberedOmegaIdeal_iff_mem_omegaIdeal.mpr ⟨rfl, hwv⟩)
  · rcases Set.mem_iUnion₂.mp hw with ⟨p, hpB, hwp⟩
    rcases Finset.mem_biUnion.mp hpB with ⟨a', _, hp_img⟩
    rcases Finset.mem_image.mp hp_img with ⟨v, hv, rfl⟩
    rcases mem_fiberedOmegaIdeal_iff_mem_omegaIdeal.mp hwp with ⟨rfl, hwv⟩
    exact Set.mem_biUnion hv hwv

/-- Strengthened fibered decomposition on `[Finite S]` and `[Finite A]`: a subset
$W \subseteq (S \to \mathbb{N}) \times A$ is first-coordinate downward-closed iff it is generated by
an irredundant fibered basis. -/
theorem isFirstCoordLowerSet_iff_exists_isIrredundantFiberedBasis [Finite S] [Finite A]
    {W : Set ((S → ℕ) × A)} :
    IsFirstCoordLowerSet W ↔ ∃ B : Finset ((S → WithTop ℕ) × A),
      IsIrredundantFiberedBasis B ∧ W = ⋃ p ∈ B, fiberedOmegaIdeal p := by
  refine ⟨fun hW ↦ ?_, fun ⟨B, _, hB⟩ ↦ hB ▸ isFirstCoordLowerSet_biUnion_fiberedOmegaIdeal B⟩
  obtain ⟨B', rfl⟩ := isFirstCoordLowerSet_iff_exists_finset_fiberedOmegaIdeal.mp hW
  obtain ⟨B, _, hirr, heq⟩ := exists_subset_isIrredundantFiberedBasis_biUnion_eq B'
  exact ⟨B, hirr, heq.symm⟩

private lemma fiber_biUnion_omegaIdeal_subset_of_biUnion_fiberedOmegaIdeal_subset
    [DecidableEq (S → WithTop ℕ)] [DecidableEq A]
    {B₁ B₂ : Finset ((S → WithTop ℕ) × A)} (a : A)
    (hsub : (⋃ p ∈ B₁, fiberedOmegaIdeal p) ⊆ ⋃ p ∈ B₂, fiberedOmegaIdeal p) :
    (⋃ u ∈ (B₁.filter fun p ↦ p.2 = a).image Prod.fst, omegaIdeal u) ⊆
      ⋃ u ∈ (B₂.filter fun p ↦ p.2 = a).image Prod.fst, omegaIdeal u := by
  intro w hw
  rcases Set.mem_iUnion₂.mp hw with ⟨u, huC₁, hwu⟩
  rcases Finset.mem_image.mp huC₁ with ⟨p, hp, rfl⟩
  rcases Finset.mem_filter.mp hp with ⟨hpB₁, hpa⟩
  have hmem : (w, a) ∈ ⋃ q ∈ B₂, fiberedOmegaIdeal q :=
    hsub (Set.mem_biUnion hpB₁ (mem_fiberedOmegaIdeal_iff_mem_omegaIdeal.mpr ⟨hpa.symm, hwu⟩))
  rcases Set.mem_iUnion₂.mp hmem with ⟨q, hqB₂, hwa_q⟩
  rcases mem_fiberedOmegaIdeal_iff_mem_omegaIdeal.mp hwa_q with ⟨haq, hwq⟩
  exact Set.mem_biUnion
    (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqB₂, haq.symm⟩, rfl⟩) hwq

private lemma subset_of_isIrredundantFiberedBasis_of_biUnion_subset [Finite S]
    {B₁ B₂ : Finset ((S → WithTop ℕ) × A)}
    (h₁ : IsIrredundantFiberedBasis B₁)
    (hsub : (⋃ p ∈ B₁, fiberedOmegaIdeal p) ⊆ ⋃ p ∈ B₂, fiberedOmegaIdeal p)
    (hsub' : (⋃ p ∈ B₂, fiberedOmegaIdeal p) ⊆ ⋃ p ∈ B₁, fiberedOmegaIdeal p) :
    B₁ ⊆ B₂ := by
  classical
  rintro ⟨v, a⟩ hva
  let C₁ : Finset (S → WithTop ℕ) := (B₁.filter fun p ↦ p.2 = a).image Prod.fst
  let C₂ : Finset (S → WithTop ℕ) := (B₂.filter fun p ↦ p.2 = a).image Prod.fst
  have hanti : IsAntichain (· ≤ ·) (C₁ : Set (S → WithTop ℕ)) := by
    intro u₁ hu₁ u₂ hu₂ hne hle
    rcases Finset.mem_image.mp hu₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨p₂, hp₂, rfl⟩
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁B, hp₁a⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂B, hp₂a⟩
    exact hne (congrArg Prod.fst (h₁ hp₁B hp₂B (hp₁a.trans hp₂a.symm) hle))
  have hvC₂ : v ∈ C₂ := subset_of_isAntichain_of_biUnion_omegaIdeal_subset hanti
    (fiber_biUnion_omegaIdeal_subset_of_biUnion_fiberedOmegaIdeal_subset a hsub)
    (fiber_biUnion_omegaIdeal_subset_of_biUnion_fiberedOmegaIdeal_subset a hsub')
    (Finset.mem_image.mpr ⟨(v, a), Finset.mem_filter.mpr ⟨hva, rfl⟩, rfl⟩)
  rcases Finset.mem_image.mp hvC₂ with ⟨⟨v', a'⟩, hp, rfl⟩
  exact (Finset.mem_filter.mp hp).2 ▸ (Finset.mem_filter.mp hp).1

/-- **Uniqueness of Irredundant Fibered Bases**: For `[Finite S]` and arbitrary $A$, any two
irredundant fibered bases with the same union of fibered downward $\omega$-ideals are equal. -/
theorem eq_of_isIrredundantFiberedBasis_of_biUnion_eq [Finite S]
    {B₁ B₂ : Finset ((S → WithTop ℕ) × A)}
    (h₁ : IsIrredundantFiberedBasis B₁) (h₂ : IsIrredundantFiberedBasis B₂)
    (heq : (⋃ p ∈ B₁, fiberedOmegaIdeal p) = ⋃ p ∈ B₂, fiberedOmegaIdeal p) :
    B₁ = B₂ :=
  Finset.Subset.antisymm
    (subset_of_isIrredundantFiberedBasis_of_biUnion_subset h₁ heq.subset heq.superset)
    (subset_of_isIrredundantFiberedBasis_of_biUnion_subset h₂ heq.superset heq.subset)

end DecompositionAndUniqueness

section AntitoneStabilization

variable {P Q S A : Type*}

/-- **Noetherian Stabilization of Decreasing Chains of Lower Sets**: In a well-quasi-ordered
preorder $Q$, every antitone sequence $W_0 \supseteq W_1 \supseteq \cdots$ of lower sets stabilizes
to $\bigcap_{k \in \mathbb{N}} W_k$ at a finite index $n$. -/
theorem exists_forall_ge_eq_iInter_of_antitone_isLowerSet [Preorder Q] [WellQuasiOrderedLE Q]
    {W : ℕ → Set Q} (hanti : Antitone W) (hlower : ∀ k, IsLowerSet (W k)) :
    ∃ n : ℕ, ∀ m ≥ n, W m = ⋂ k : ℕ, W k := by
  classical
  obtain ⟨Fset, hFfin, hFbasis⟩ :=
    isLowerSet_iff_exists_finite_isForbiddenBasis.mp (isLowerSet_iInter hlower)
  let F : Finset Q := hFfin.toFinset
  have hex : ∀ x : F, ∃ k : ℕ, x.val ∉ W k := fun x ↦ by
    have hx_not : x.val ∉ ⋂ k : ℕ, W k := hFbasis.subset_compl (hFfin.mem_toFinset.mp x.property)
    simpa only [Set.mem_iInter, not_forall] using hx_not
  choose idx hidx using hex
  refine ⟨Finset.univ.sup idx, fun m hm ↦
    Set.Subset.antisymm (fun y hy ↦ ?_) (Set.iInter_subset W m)⟩
  rw [hFbasis.mem_iff]
  intro x hxF hxy
  let x' : F := ⟨x, hFfin.mem_toFinset.mpr hxF⟩
  exact hidx x' (hlower (idx x') hxy
    (hanti ((Finset.le_sup (f := idx) (Finset.mem_univ x')).trans hm) hy))

/-- In a well-quasi-ordered preorder $Q$, every antitone sequence of lower sets stabilizes at a
finite index: $\exists n,\; \forall m \ge n,\; W_m = W_n$. -/
theorem exists_forall_ge_eq_of_antitone_isLowerSet [Preorder Q] [WellQuasiOrderedLE Q]
    {W : ℕ → Set Q} (hanti : Antitone W) (hlower : ∀ k, IsLowerSet (W k)) :
    ∃ n : ℕ, ∀ m ≥ n, W m = W n := by
  obtain ⟨n, hn⟩ := exists_forall_ge_eq_iInter_of_antitone_isLowerSet hanti hlower
  exact ⟨n, fun m hm ↦ (hn m hm).trans (hn n le_rfl).symm⟩

/-- For a well-quasi-ordered preorder $P$ and `[Finite A]`, every antitone sequence of
first-coordinate downward-closed subsets of $P \times A$ stabilizes to $\bigcap_k W_k$ at a finite
index. -/
theorem exists_forall_ge_eq_iInter_of_antitone_isFirstCoordLowerSet
    [Preorder P] [WellQuasiOrderedLE P] [Finite A]
    {W : ℕ → Set (P × A)} (hanti : Antitone W) (hlower : ∀ k, IsFirstCoordLowerSet (W k)) :
    ∃ n : ℕ, ∀ m ≥ n, W m = ⋂ k : ℕ, W k := by
  cases nonempty_fintype A
  have hex : ∀ a : A, ∃ n : ℕ, ∀ m ≥ n,
      {w : P | (w, a) ∈ W m} = ⋂ k : ℕ, {w : P | (w, a) ∈ W k} := fun a ↦
    exists_forall_ge_eq_iInter_of_antitone_isLowerSet
      (fun _ _ hij _ hw ↦ hanti hij hw)
      (fun k ↦ (isFirstCoordLowerSet_iff_forall_fiber_isLowerSet.mp (hlower k)) a)
  choose idx hidx using hex
  refine ⟨Finset.univ.sup idx, fun m hm ↦ ?_⟩
  ext ⟨w, a⟩
  have ha : idx a ≤ m := (Finset.le_sup (f := idx) (Finset.mem_univ a)).trans hm
  simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using Set.ext_iff.mp (hidx a m ha) w

/-- For a well-quasi-ordered preorder $P$ and `[Finite A]`, every antitone sequence of
first-coordinate downward-closed subsets of $P \times A$ stabilizes at a finite index. -/
theorem exists_forall_ge_eq_of_antitone_isFirstCoordLowerSet
    [Preorder P] [WellQuasiOrderedLE P] [Finite A]
    {W : ℕ → Set (P × A)} (hanti : Antitone W) (hlower : ∀ k, IsFirstCoordLowerSet (W k)) :
    ∃ n : ℕ, ∀ m ≥ n, W m = W n := by
  obtain ⟨n, hn⟩ := exists_forall_ge_eq_iInter_of_antitone_isFirstCoordLowerSet hanti hlower
  exact ⟨n, fun m hm ↦ (hn m hm).trans (hn n le_rfl).symm⟩

/-- Specialization of Noetherian stabilization to $(S \to \mathbb{N}) \times A$ for `[Finite S]` and
`[Finite A]`. -/
theorem exists_forall_ge_eq_of_antitone_isFirstCoordLowerSet_pi_nat [Finite S] [Finite A]
    {W : ℕ → Set ((S → ℕ) × A)} (hanti : Antitone W)
    (hlower : ∀ k, IsFirstCoordLowerSet (W k)) :
    ∃ n : ℕ, ∀ m ≥ n, W m = W n :=
  exists_forall_ge_eq_of_antitone_isFirstCoordLowerSet hanti hlower

end AntitoneStabilization

section SequentialCompactness

variable {S : Type*}

/-- Order-sequential convergence of $g : \mathbb{N} \to \mathrm{WithTop}\,\mathbb{N}$ to $x$:
eventually constant when $x = (k : \mathrm{WithTop}\,\mathbb{N})$ and eventually $\ge N$ for every
$N \in \mathbb{N}$ when $x = \top$. -/
def TendstoWithTopNat (g : ℕ → WithTop ℕ) (x : WithTop ℕ) : Prop :=
  (∀ k : ℕ, x = (k : WithTop ℕ) → ∃ n₀ : ℕ, ∀ n ≥ n₀, g n = (k : WithTop ℕ)) ∧
    (x = ⊤ → ∀ N : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, (N : WithTop ℕ) ≤ g n)

/-- Definitional unfolding of order-sequential convergence `Order.TendstoWithTopNat g x`. -/
lemma tendstoWithTopNat_def (g : ℕ → WithTop ℕ) (x : WithTop ℕ) :
    TendstoWithTopNat g x =
      ((∀ k : ℕ, x = (k : WithTop ℕ) → ∃ n₀ : ℕ, ∀ n ≥ n₀, g n = (k : WithTop ℕ)) ∧
        (x = ⊤ → ∀ N : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, (N : WithTop ℕ) ≤ g n)) := rfl

/-- Order-sequential convergence of $g$ to a finite limit $(k : \mathrm{WithTop}\,\mathbb{N})$
holds iff $g$ is eventually constant at $k$. -/
@[simp, grind =]
lemma tendstoWithTopNat_coe_iff {g : ℕ → WithTop ℕ} {k : ℕ} :
    TendstoWithTopNat g (k : WithTop ℕ) ↔ ∃ n₀ : ℕ, ∀ n ≥ n₀, g n = (k : WithTop ℕ) :=
  ⟨fun h ↦ h.1 k rfl, fun h ↦
    ⟨fun _ hm ↦ hm ▸ h, fun htop ↦ absurd htop WithTop.coe_ne_top⟩⟩

/-- Order-sequential convergence of $g$ to $\top$ holds iff for every $N \in \mathbb{N}$,
$(N : \mathrm{WithTop}\,\mathbb{N}) \le g(n)$ eventually. -/
@[simp, grind =]
lemma tendstoWithTopNat_top_iff {g : ℕ → WithTop ℕ} :
    TendstoWithTopNat g ⊤ ↔ ∀ N : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, (N : WithTop ℕ) ≤ g n :=
  ⟨fun h ↦ h.2 rfl, fun h ↦ ⟨fun _ hk ↦ absurd hk.symm WithTop.coe_ne_top, fun _ ↦ h⟩⟩

/-- Coordinatewise order-sequential convergence of $f : \mathbb{N} \to \mathbb{N}_\omega^S$ to
$v : \mathbb{N}_\omega^S$. -/
def TendstoOmegaVec (f : ℕ → S → WithTop ℕ) (v : S → WithTop ℕ) : Prop :=
  ∀ s : S, TendstoWithTopNat (fun n ↦ f n s) (v s)

/-- `Order.TendstoOmegaVec f v` holds iff each coordinate sequence $n \mapsto f(n)(s)$ converges
order-sequentially to $v(s)$. -/
@[simp, grind =]
lemma tendstoOmegaVec_iff {f : ℕ → S → WithTop ℕ} {v : S → WithTop ℕ} :
    TendstoOmegaVec f v ↔ ∀ s : S, TendstoWithTopNat (fun n ↦ f n s) (v s) := Iff.rfl

/-- Order-sequential limits in $\mathrm{WithTop}\,\mathbb{N}$ preserve eventual $\le$. -/
theorem TendstoWithTopNat.le_of_eventually_le {g₁ g₂ : ℕ → WithTop ℕ} {x₁ x₂ : WithTop ℕ}
    (h₁ : TendstoWithTopNat g₁ x₁) (h₂ : TendstoWithTopNat g₂ x₂)
    (hle : ∃ n₀ : ℕ, ∀ n ≥ n₀, g₁ n ≤ g₂ n) : x₁ ≤ x₂ := by
  rcases hle with ⟨n₀, hn₀⟩
  induction x₂ with
  | top => exact le_top
  | coe m =>
    obtain ⟨n₂, hn₂⟩ := tendstoWithTopNat_coe_iff.mp h₂
    induction x₁ with
    | top =>
      obtain ⟨n₁, hn₁⟩ := tendstoWithTopNat_top_iff.mp h₁ (m + 1)
      let N := max n₀ (max n₁ n₂)
      have hbad : ((m + 1 : ℕ) : WithTop ℕ) ≤ (m : WithTop ℕ) :=
        ((hn₁ N ((le_max_left n₁ n₂).trans (le_max_right n₀ _))).trans
          (hn₀ N (le_max_left n₀ _))).trans_eq
          (hn₂ N ((le_max_right n₁ n₂).trans (le_max_right n₀ _)))
      exact absurd (WithTop.coe_le_coe.mp hbad) (Nat.not_succ_le_self m)
    | coe k =>
      obtain ⟨n₁, hn₁⟩ := tendstoWithTopNat_coe_iff.mp h₁
      let N := max n₀ (max n₁ n₂)
      have h12 : g₁ N ≤ g₂ N := hn₀ N (le_max_left n₀ _)
      rwa [hn₁ N ((le_max_left n₁ n₂).trans (le_max_right n₀ _)),
        hn₂ N ((le_max_right n₁ n₂).trans (le_max_right n₀ _))] at h12

/-- Order-sequential limits in $\mathrm{WithTop}\,\mathbb{N}$ are unique. -/
theorem TendstoWithTopNat.unique {g : ℕ → WithTop ℕ} {x₁ x₂ : WithTop ℕ}
    (h₁ : TendstoWithTopNat g x₁) (h₂ : TendstoWithTopNat g x₂) : x₁ = x₂ :=
  le_antisymm (h₁.le_of_eventually_le h₂ ⟨0, fun _ _ ↦ le_rfl⟩)
    (h₂.le_of_eventually_le h₁ ⟨0, fun _ _ ↦ le_rfl⟩)

/-- Coordinatewise order-sequential limits in $S \to \mathrm{WithTop}\,\mathbb{N}$ preserve
coordinatewise eventual $\le$. -/
theorem TendstoOmegaVec.le_of_eventually_le {f₁ f₂ : ℕ → S → WithTop ℕ} {v₁ v₂ : S → WithTop ℕ}
    (h₁ : TendstoOmegaVec f₁ v₁) (h₂ : TendstoOmegaVec f₂ v₂)
    (hle : ∀ s : S, ∃ n₀ : ℕ, ∀ n ≥ n₀, f₁ n s ≤ f₂ n s) : v₁ ≤ v₂ :=
  fun s ↦ (h₁ s).le_of_eventually_le (h₂ s) (hle s)

/-- Coordinatewise order-sequential limits in $S \to \mathrm{WithTop}\,\mathbb{N}$ are unique. -/
theorem TendstoOmegaVec.unique {f : ℕ → S → WithTop ℕ} {v₁ v₂ : S → WithTop ℕ}
    (h₁ : TendstoOmegaVec f v₁) (h₂ : TendstoOmegaVec f v₂) : v₁ = v₂ :=
  funext fun s ↦ (h₁ s).unique (h₂ s)

/-- Pre-composing with a strictly monotone index map preserves `Order.TendstoWithTopNat`. -/
lemma TendstoWithTopNat.comp_strictMono {g : ℕ → WithTop ℕ} {x : WithTop ℕ}
    (hg : TendstoWithTopNat g x) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoWithTopNat (g ∘ φ) x := by
  induction x with
  | top =>
    exact tendstoWithTopNat_top_iff.mpr fun N ↦
      let ⟨n₀, hn₀⟩ := tendstoWithTopNat_top_iff.mp hg N
      ⟨n₀, fun n hn ↦ hn₀ (φ n) (hn.trans (hφ.id_le n))⟩
  | coe k =>
    obtain ⟨n₀, hn₀⟩ := tendstoWithTopNat_coe_iff.mp hg
    exact tendstoWithTopNat_coe_iff.mpr ⟨n₀, fun n hn ↦ hn₀ (φ n) (hn.trans (hφ.id_le n))⟩

/-- Pre-composing with a strictly monotone index map preserves `Order.TendstoOmegaVec`. -/
lemma TendstoOmegaVec.comp_strictMono {f : ℕ → S → WithTop ℕ} {v : S → WithTop ℕ}
    (hf : TendstoOmegaVec f v) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoOmegaVec (f ∘ φ) v :=
  fun s ↦ (hf s).comp_strictMono hφ

/-- Every sequence $f : \mathbb{N} \to \mathrm{WithTop}\,\mathbb{N}$ admits a strictly increasing
subsequence map $\varphi : \mathbb{N} \to \mathbb{N}$ along which $f \circ \varphi$ is either
constant at some $(k : \mathrm{WithTop}\,\mathbb{N})$ or tends to $\top$. -/
theorem exists_strictMono_const_or_tendsto_top_withTopNat (f : ℕ → WithTop ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ k : ℕ, ∀ n : ℕ, f (φ n) = (k : WithTop ℕ)) ∨
        ∀ N : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, (N : WithTop ℕ) ≤ f (φ n)) := by
  classical
  by_cases hex : ∃ k : ℕ, Infinite {n : ℕ | f n = (k : WithTop ℕ)}
  · rcases hex with ⟨k, hinf⟩
    let φ : ℕ ↪o ℕ := Nat.orderEmbeddingOfSet {n : ℕ | f n = (k : WithTop ℕ)}
    exact ⟨φ, φ.strictMono,
      Or.inl ⟨k, fun n ↦ (Nat.Subtype.ofNat {n : ℕ | f n = (k : WithTop ℕ)} n).property⟩⟩
  · push Not at hex
    refine ⟨id, strictMono_id, Or.inr fun N ↦ ?_⟩
    have hfin : ∀ k : ℕ, {n : ℕ | f n = (k : WithTop ℕ)}.Finite := fun k ↦
      Set.finite_coe_iff.mp (hex k)
    let bound (k : ℕ) : ℕ := ((hfin k).toFinset.sup id) + 1
    refine ⟨(Finset.range N).sup bound, fun n hn ↦ ?_⟩
    dsimp only [id_eq]
    induction hfn : f n with
    | top => exact le_top
    | coe k =>
      refine WithTop.coe_le_coe.mpr ?_
      by_contra! hkN
      have hn_mem : n ∈ (hfin k).toFinset := (hfin k).mem_toFinset.mpr hfn
      have hn_lt : n < bound k := Nat.lt_succ_of_le (Finset.le_sup (f := id) hn_mem)
      have hb_le : bound k ≤ (Finset.range N).sup bound :=
        Finset.le_sup (f := bound) (Finset.mem_range.mpr hkN)
      omega

/-- **Sequential Compactness of $\mathrm{WithTop}\,\mathbb{N}$**: Every sequence
$f : \mathbb{N} \to \mathrm{WithTop}\,\mathbb{N}$ admits a strictly increasing subsequence
converging order-sequentially to some $x \in \mathrm{WithTop}\,\mathbb{N}$. -/
theorem exists_strictMono_tendstoWithTopNat (f : ℕ → WithTop ℕ) :
    ∃ (φ : ℕ → ℕ) (x : WithTop ℕ), StrictMono φ ∧ TendstoWithTopNat (f ∘ φ) x := by
  obtain ⟨φ, hφ, ⟨k, hk⟩ | htop⟩ := exists_strictMono_const_or_tendsto_top_withTopNat f
  · exact ⟨φ, (k : WithTop ℕ), hφ, tendstoWithTopNat_coe_iff.mpr ⟨0, fun n _ ↦ hk n⟩⟩
  · exact ⟨φ, ⊤, hφ, tendstoWithTopNat_top_iff.mpr htop⟩

/-- **Coordinatewise Sequential Compactness of $\mathbb{N}_\omega^S$**: On `[Finite S]`, every
sequence $f : \mathbb{N} \to S \to \mathrm{WithTop}\,\mathbb{N}$ admits a strictly increasing
subsequence converging coordinatewise (`Order.TendstoOmegaVec`) to some
$v : S \to \mathrm{WithTop}\,\mathbb{N}$. -/
theorem exists_strictMono_tendstoOmegaVec [Finite S] (f : ℕ → S → WithTop ℕ) :
    ∃ (φ : ℕ → ℕ) (v : S → WithTop ℕ), StrictMono φ ∧ TendstoOmegaVec (f ∘ φ) v := by
  cases nonempty_fintype S
  classical
  suffices ∀ T : Finset S, ∃ (φ : ℕ → ℕ) (v : S → WithTop ℕ),
      StrictMono φ ∧ ∀ s ∈ T, TendstoWithTopNat (fun n ↦ f (φ n) s) (v s) by
    obtain ⟨φ, v, hφ, hv⟩ := this Finset.univ
    exact ⟨φ, v, hφ, fun s ↦ hv s (Finset.mem_univ s)⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨id, 0, strictMono_id, fun _ hs ↦ absurd hs (Finset.notMem_empty _)⟩
  | @insert s₀ T hs₀ ih =>
    obtain ⟨φ₁, v₁, hφ₁, hv₁⟩ := ih
    obtain ⟨φ₂, x₀, hφ₂, hx₀⟩ := exists_strictMono_tendstoWithTopNat (fun n ↦ f (φ₁ n) s₀)
    refine ⟨φ₁ ∘ φ₂, Function.update v₁ s₀ x₀, hφ₁.comp hφ₂, fun s hs ↦ ?_⟩
    rcases Finset.mem_insert.mp hs with rfl | hsT
    · rwa [Function.update_self]
    · have hs_ne : s ≠ s₀ := fun h ↦ hs₀ (h ▸ hsT)
      rw [Function.update_of_ne hs_ne]
      exact (hv₁ s hsT).comp_strictMono hφ₂

/-- Specialization of coordinatewise sequential compactness to finitary vector sequences
$f : \mathbb{N} \to S \to \mathbb{N}$ on `[Finite S]` via `Order.toOmegaVec`. -/
theorem exists_strictMono_tendstoOmegaVec_toOmegaVec [Finite S] (f : ℕ → S → ℕ) :
    ∃ (φ : ℕ → ℕ) (v : S → WithTop ℕ),
      StrictMono φ ∧ TendstoOmegaVec (fun n ↦ toOmegaVec (f (φ n))) v :=
  exists_strictMono_tendstoOmegaVec (fun n ↦ toOmegaVec (f n))

/-- On `[Finite S]`, if $n \mapsto \iota(f(n))$ converges coordinatewise to $v$, then for every
threshold $N \in \mathbb{N}$, `Order.instantiateTop v N ≤ f n` holds eventually. -/
theorem TendstoOmegaVec.eventually_instantiateTop_le [Finite S] {f : ℕ → S → ℕ}
    {v : S → WithTop ℕ} (hf : TendstoOmegaVec (fun n ↦ toOmegaVec (f n)) v) (N : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, instantiateTop v N ≤ f n := by
  cases nonempty_fintype S
  have hex : ∀ s : S, ∃ n₀ : ℕ, ∀ n ≥ n₀, instantiateTop v N s ≤ f n s := by
    intro s
    have hfs : TendstoWithTopNat (fun n ↦ toOmegaVec (f n) s) (v s) := hf s
    induction hvs : v s with
    | top =>
      rw [hvs, tendstoWithTopNat_top_iff] at hfs
      obtain ⟨n₀, hn₀⟩ := hfs N
      refine ⟨n₀, fun n hn ↦ ?_⟩
      rw [instantiateTop_apply, hvs, WithTop.untopD_top]
      exact WithTop.coe_le_coe.mp (hn₀ n hn)
    | coe k =>
      rw [hvs] at hfs
      obtain ⟨n₀, hn₀⟩ := tendstoWithTopNat_coe_iff.mp hfs
      refine ⟨n₀, fun n hn ↦ ?_⟩
      rw [instantiateTop_apply, hvs, WithTop.untopD_coe]
      exact (WithTop.coe_inj.mp (hn₀ n hn)).ge
  choose idx hidx using hex
  exact ⟨Finset.univ.sup idx,
    fun n hn s ↦ hidx s n ((Finset.le_sup (f := idx) (Finset.mem_univ s)).trans hn)⟩

/-- On `[Finite S]`, if $n \mapsto \iota(f(n))$ converges coordinatewise to $v$, then
$f(n) \in \mathrm{Idl}_{\mathbb{N}}(v)$ (`Order.omegaIdeal v`) holds eventually. -/
theorem TendstoOmegaVec.eventually_mem_omegaIdeal [Finite S] {f : ℕ → S → ℕ}
    {v : S → WithTop ℕ} (hf : TendstoOmegaVec (fun n ↦ toOmegaVec (f n)) v) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, f n ∈ omegaIdeal v := by
  cases nonempty_fintype S
  have hex : ∀ s : S, ∃ n₀ : ℕ, ∀ n ≥ n₀, (f n s : WithTop ℕ) ≤ v s := by
    intro s
    have hfs : TendstoWithTopNat (fun n ↦ toOmegaVec (f n) s) (v s) := hf s
    induction hvs : v s with
    | top => exact ⟨0, fun _ _ ↦ le_top⟩
    | coe k =>
      rw [hvs] at hfs
      obtain ⟨n₀, hn₀⟩ := tendstoWithTopNat_coe_iff.mp hfs
      exact ⟨n₀, fun n hn ↦ (hn₀ n hn).le⟩
  choose idx hidx using hex
  refine ⟨Finset.univ.sup idx, fun n hn ↦ ?_⟩
  rw [mem_omegaIdeal_iff]
  exact fun s ↦ hidx s n ((Finset.le_sup (f := idx) (Finset.mem_univ s)).trans hn)

/-- **Limit Closure of Downward-Closed Sets**: On `[Finite S]`, if $W \subseteq S \to \mathbb{N}$
is a lower set, $f(n) \in W$ for all $n \in \mathbb{N}$, and $n \mapsto \iota(f(n))$ converges
coordinatewise to $v$, then `Order.omegaIdeal v ⊆ W`. -/
theorem TendstoOmegaVec.omegaIdeal_subset_of_isLowerSet [Finite S] {f : ℕ → S → ℕ}
    {v : S → WithTop ℕ} {W : Set (S → ℕ)}
    (hf : TendstoOmegaVec (fun n ↦ toOmegaVec (f n)) v)
    (hW : IsLowerSet W) (hmem : ∀ n : ℕ, f n ∈ W) :
    omegaIdeal v ⊆ W := by
  intro w hw
  rw [omegaIdeal_eq_iUnion_Iic_instantiateTop, Set.mem_iUnion] at hw
  rcases hw with ⟨N, hwN⟩
  obtain ⟨n₀, hn₀⟩ := hf.eventually_instantiateTop_le N
  exact hW (hwN.trans (hn₀ n₀ le_rfl)) (hmem n₀)

end SequentialCompactness

section SeparationWitnesses

/-- Non-vacuity witness on nontrivial carriers `ℕ` and `Fin 2` for `Order.IsFirstCoordLowerSet`. -/
theorem exists_nontrivial_isFirstCoordLowerSet :
    ∃ (P A : Type) (_ : PartialOrder P) (_ : Nontrivial P) (_ : Nontrivial A) (W : Set (P × A)),
      W.Nonempty ∧ Wᶜ.Nonempty ∧ IsFirstCoordLowerSet W :=
  ⟨ℕ, Fin 2, inferInstance, inferInstance, inferInstance,
    {p : ℕ × Fin 2 | p.2 = 0 ∧ p.1 ≤ 1}, ⟨(0, 0), rfl, by decide⟩,
    ⟨(2, 0), fun h ↦ absurd h.2 (by decide)⟩,
    fun _ _ _ hle ⟨ha, hw₂⟩ ↦ ⟨ha, hle.trans hw₂⟩⟩

/-- Non-tautology witness on nontrivial carriers `ℕ` and `Fin 2` for
`Order.IsFirstCoordLowerSet`. -/
theorem exists_nontrivial_not_isFirstCoordLowerSet :
    ∃ (P A : Type) (_ : PartialOrder P) (_ : Nontrivial P) (_ : Nontrivial A) (W : Set (P × A)),
      W.Nonempty ∧ ¬ IsFirstCoordLowerSet W := by
  refine ⟨ℕ, Fin 2, inferInstance, inferInstance, inferInstance, {(1, 0)},
    Set.singleton_nonempty _, fun h ↦ ?_⟩
  have hmem : ((0 : ℕ), (0 : Fin 2)) ∈ ({(1, 0)} : Set (ℕ × Fin 2)) :=
    h (Nat.zero_le 1) (Set.mem_singleton _)
  simp at hmem

/-- Non-vacuity witness on nontrivial `Fin 2` carriers for `Order.IsIrredundantFiberedBasis`,
exhibiting two incomparable vectors in fiber `0`. -/
theorem exists_nontrivial_isIrredundantFiberedBasis :
    ∃ (S A : Type) (_ : Nontrivial S) (_ : Nontrivial A)
      (B : Finset ((S → WithTop ℕ) × A)),
      2 ≤ B.card ∧ IsIrredundantFiberedBasis B := by
  classical
  have hv_ne :
      (singleCoordCap (0 : Fin 2) 1, (0 : Fin 2)) ≠ (singleCoordCap 1 1, 0) := fun h ↦ by
    have h0 : singleCoordCap (0 : Fin 2) 1 0 = singleCoordCap (1 : Fin 2) 1 0 :=
      congr_fun (congrArg Prod.fst h) 0
    rw [singleCoordCap_self, singleCoordCap_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h0
    exact WithTop.coe_ne_top h0
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance,
    {(singleCoordCap 0 1, 0), (singleCoordCap 1 1, 0)}, by simp [hv_ne], ?_⟩
  intro p q hp hq _ hle
  rcases Finset.mem_insert.mp hp with rfl | hp'
  · rcases Finset.mem_insert.mp hq with rfl | hq'
    · rfl
    · rw [Finset.mem_singleton.mp hq'] at hle
      have h1 : singleCoordCap (0 : Fin 2) 1 1 ≤ singleCoordCap (1 : Fin 2) 1 1 := hle 1
      rw [singleCoordCap_of_ne (by decide : (1 : Fin 2) ≠ 0), singleCoordCap_self] at h1
      exact absurd (top_unique h1) WithTop.coe_ne_top
  · rw [Finset.mem_singleton.mp hp'] at hle ⊢
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · have h0 : singleCoordCap (1 : Fin 2) 1 0 ≤ singleCoordCap (0 : Fin 2) 1 0 := hle 0
      rw [singleCoordCap_of_ne (by decide : (0 : Fin 2) ≠ 1), singleCoordCap_self] at h0
      exact absurd (top_unique h0) WithTop.coe_ne_top
    · exact (Finset.mem_singleton.mp hq').symm

/-- Non-tautology witness on nontrivial `Fin 2` carriers for
`Order.IsIrredundantFiberedBasis`. -/
theorem exists_nontrivial_not_isIrredundantFiberedBasis :
    ∃ (S A : Type) (_ : Nontrivial S) (_ : Nontrivial A)
      (B : Finset ((S → WithTop ℕ) × A)),
      ¬ IsIrredundantFiberedBasis B := by
  classical
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, {(0, 0), (⊤, 0)}, fun h ↦ ?_⟩
  have heq : ((0 : Fin 2 → WithTop ℕ), (0 : Fin 2)) = (⊤, 0) :=
    h (by simp) (by simp) rfl le_top
  exact WithTop.coe_ne_top (congr_fun (congrArg Prod.fst heq) 0)

/-- Non-vacuity witness for `Order.TendstoWithTopNat` (diverging sequence `(n : WithTop ℕ)`
tending to `⊤`). -/
theorem exists_nontrivial_tendstoWithTopNat :
    ∃ g : ℕ → WithTop ℕ, Nontrivial (WithTop ℕ) ∧ (∀ n, g n ≠ ⊤) ∧ TendstoWithTopNat g ⊤ :=
  ⟨fun n ↦ (n : WithTop ℕ), inferInstance, fun _ ↦ WithTop.coe_ne_top,
    tendstoWithTopNat_top_iff.mpr fun N ↦ ⟨N, fun _ hn ↦ WithTop.coe_le_coe.mpr hn⟩⟩

/-- Non-tautology witness for `Order.TendstoWithTopNat` (the sequence `(n : WithTop ℕ)` does not
converge to `0`). -/
theorem exists_nontrivial_not_tendstoWithTopNat :
    ∃ g : ℕ → WithTop ℕ, Nontrivial (WithTop ℕ) ∧ ¬ TendstoWithTopNat g (0 : ℕ) := by
  refine ⟨fun n ↦ (n : WithTop ℕ), inferInstance, fun h ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := tendstoWithTopNat_coe_iff.mp h
  exact Nat.succ_ne_zero n₀ (WithTop.coe_inj.mp (hn₀ (n₀ + 1) (Nat.le_succ n₀)))

/-- Non-vacuity witness on nontrivial `Fin 2` for `Order.TendstoOmegaVec`, with coordinate `0`
converging to `(1 : WithTop ℕ)` and coordinate `1` diverging to `⊤`. -/
theorem exists_nontrivial_tendstoOmegaVec :
    ∃ (f : ℕ → Fin 2 → WithTop ℕ) (v : Fin 2 → WithTop ℕ),
      Nontrivial (Fin 2) ∧ v 0 ≠ ⊤ ∧ v 1 = ⊤ ∧ TendstoOmegaVec f v := by
  refine ⟨fun n i ↦ if i = 0 then (1 : WithTop ℕ) else (n : WithTop ℕ),
    singleCoordCap 0 1, inferInstance, ?_, singleCoordCap_of_ne (by decide) 1, fun i ↦ ?_⟩
  · rw [singleCoordCap_self]
    exact WithTop.coe_ne_top
  · by_cases hi : i = 0
    · subst hi
      rw [singleCoordCap_self, tendstoWithTopNat_coe_iff]
      exact ⟨0, fun _ _ ↦ rfl⟩
    · rw [singleCoordCap_of_ne hi, tendstoWithTopNat_top_iff]
      refine fun N ↦ ⟨N, fun n hn ↦ ?_⟩
      dsimp only
      rw [ite_eq_right hi]
      exact WithTop.coe_le_coe.mpr hn

/-- Non-tautology witness on nontrivial `Fin 2` for `Order.TendstoOmegaVec`. -/
theorem exists_nontrivial_not_tendstoOmegaVec :
    ∃ (f : ℕ → Fin 2 → WithTop ℕ) (v : Fin 2 → WithTop ℕ),
      Nontrivial (Fin 2) ∧ ¬ TendstoOmegaVec f v := by
  refine ⟨fun n _ ↦ (n : WithTop ℕ), 0, inferInstance, fun h ↦ ?_⟩
  have h0 : TendstoWithTopNat (fun n ↦ (n : WithTop ℕ)) ((0 : ℕ) : WithTop ℕ) := h 0
  obtain ⟨n₀, hn₀⟩ := tendstoWithTopNat_coe_iff.mp h0
  exact Nat.succ_ne_zero n₀ (WithTop.coe_inj.mp (hn₀ (n₀ + 1) (Nat.le_succ n₀)))

end SeparationWitnesses

end Order
