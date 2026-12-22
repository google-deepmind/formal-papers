module

public import PaperLib.Analysis.SequenceSpace.CombinatorialTsirelson.RegularFamily
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.PNat.Interval
public import Mathlib.SetTheory.Cardinal.Aleph

import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# Higher-Order Schreier Families and Nested Fundamental-Sequence Systems

This module constructs the transfinite hierarchy of higher-order Schreier families
$\mathcal{S}_\alpha$ ($\alpha < \omega_1$) on finite subsets of `ℕ+`, proves their structural
regularity, last-element independence, and unique maximal initial-segment properties, and constructs
a nested fundamental-sequence system below $\omega_1$ whose associated Schreier hierarchy satisfies
quantitative almost-monotonicity ($\mathcal{S}_\xi \subseteq \mathcal{S}_{\eta + k}$ whenever
$\xi < \eta < \omega_1$).

Given any assignment `sys : Ordinal.{0} → ℕ+ → Ordinal.{0}` of sequences to ordinals, we define
`schreierFamily sys α` by transfinite recursion (`Ordinal.limitRecOn`):
- $\mathcal{S}_0 = \mathcal{A}_1$ (`boundedCardFamily 1`);
- $\mathcal{S}_{\beta + 1} = \mathcal{S}_1[\mathcal{S}_\beta]$ (`schreierSucc`);
- $\mathcal{S}_\alpha = \mathcal{L}((\mathcal{S}_{\alpha_n})_{n=1}^\infty)$ (`schreierLimit`) at
  countable limit ordinals $\alpha < \omega_1$.

When `sys` is a fundamental-sequence system below $\omega_1$ (`IsFundamentalSeqSystem`), every
$\mathcal{S}_\alpha$ ($\alpha < \omega_1$) is regular, contains all singletons, satisfies the
singleton-at-one property, contains $\mathcal{S}_1$ for $\alpha \ge 1$, satisfies last-element
independence (`insert_mem_schreierFamily_iff`), and admits a unique maximal initial segment along
every strictly increasing sequence in `ℕ+` (`existsUnique_isMaximal_initial_schreierFamily`).
Using the finite-iterate doubling lemma (`mem_schreierIter_of_two_pow`) and limit-to-successor
inclusion (`subset_schreierIter_of_schreierLimit`), we construct by transfinite recursion a global
nested fundamental-sequence system (`nestedFundamentalSeqSystem`,
`exists_isNestedFundamentalSeqSystem`).

## Main declarations

* `PaperLib.CombinatorialTsirelson.schreierIter`,
  `PaperLib.CombinatorialTsirelson.schreierIter_zero`,
  `PaperLib.CombinatorialTsirelson.schreierIter_succ`,
  `PaperLib.CombinatorialTsirelson.schreierIter_add`,
  `PaperLib.CombinatorialTsirelson.subset_schreierIter`,
  `PaperLib.CombinatorialTsirelson.schreierIter_mono`,
  `PaperLib.CombinatorialTsirelson.schreierIter_mono_nat`,
  `PaperLib.CombinatorialTsirelson.isHereditary_schreierIter`,
  `PaperLib.CombinatorialTsirelson.isSpreading_schreierIter`,
  `PaperLib.CombinatorialTsirelson.isRegular_schreierIter`,
  `PaperLib.CombinatorialTsirelson.eq_singleton_one_of_one_mem_schreierIter`,
  `PaperLib.CombinatorialTsirelson.mem_schreierIter_of_two_pow`,
  `PaperLib.CombinatorialTsirelson.subset_schreierIter_of_schreierLimit`:
  finite iterates $\mathcal{F}^{(k)}$ of `schreierSucc`, the doubling lemma, and limit-to-successor
  inclusion.
* `PaperLib.CombinatorialTsirelson.IsFundamentalSeqSystem`,
  `PaperLib.CombinatorialTsirelson.isFundamentalSeqSystem_iff`,
  `PaperLib.CombinatorialTsirelson.IsFundamentalSeqSystem.strictMono`,
  `PaperLib.CombinatorialTsirelson.IsFundamentalSeqSystem.lt_self`,
  `PaperLib.CombinatorialTsirelson.IsFundamentalSeqSystem.lt_omega_one`,
  `PaperLib.CombinatorialTsirelson.IsFundamentalSeqSystem.exists_eq_add_one`,
  `PaperLib.CombinatorialTsirelson.IsFundamentalSeqSystem.pred_add_one_eq`,
  `PaperLib.CombinatorialTsirelson.IsFundamentalSeqSystem.one_le`,
  `PaperLib.CombinatorialTsirelson.IsFundamentalSeqSystem.iSup_eq`,
  `PaperLib.CombinatorialTsirelson.IsFundamentalSeqSystem.exists_lt`:
  fundamental-sequence systems below $\omega_1$.
* `PaperLib.CombinatorialTsirelson.schreierFamily`,
  `PaperLib.CombinatorialTsirelson.schreierFamily_def`,
  `PaperLib.CombinatorialTsirelson.schreierFamily_zero`,
  `PaperLib.CombinatorialTsirelson.schreierFamily_add_one`,
  `PaperLib.CombinatorialTsirelson.schreierFamily_one`,
  `PaperLib.CombinatorialTsirelson.schreierFamily_limit_of_lt`,
  `PaperLib.CombinatorialTsirelson.schreierFamily_limit`,
  `PaperLib.CombinatorialTsirelson.schreierFamily_add_nat`,
  `PaperLib.CombinatorialTsirelson.schreierFamily_congr`:
  higher-order Schreier families $\mathcal{S}_\alpha$ and their recursion equations.
* `PaperLib.CombinatorialTsirelson.IsNestedFundamentalSeqSystem`,
  `PaperLib.CombinatorialTsirelson.isNestedFundamentalSeqSystem_iff`,
  `PaperLib.CombinatorialTsirelson.IsNestedFundamentalSeqSystem.isFundamentalSeqSystem`,
  `PaperLib.CombinatorialTsirelson.IsNestedFundamentalSeqSystem.schreierFamily_pred_subset_succ`,
  `PaperLib.CombinatorialTsirelson.schreierFamily_pred_mono_of_isNested`,
  `PaperLib.CombinatorialTsirelson.schreierFamily_seq_mono_of_isNested`:
  nested fundamental-sequence systems and monotonicity along fundamental sequences.
* `PaperLib.CombinatorialTsirelson.empty_mem_schreierFamily`,
  `PaperLib.CombinatorialTsirelson.isRegular_schreierFamily`,
  `PaperLib.CombinatorialTsirelson.singleton_mem_schreierFamily`,
  `PaperLib.CombinatorialTsirelson.eq_singleton_one_of_one_mem_schreierFamily`,
  `PaperLib.CombinatorialTsirelson.schreierFamily_subset_add_one`,
  `PaperLib.CombinatorialTsirelson.schreierOne_subset_schreierFamily`,
  `PaperLib.CombinatorialTsirelson.insert_mem_schreierFamily_iff`,
  `PaperLib.CombinatorialTsirelson.existsUnique_isMaximal_initial_schreierFamily`,
  `PaperLib.CombinatorialTsirelson.apply_one_le_of_isMaximal_initial_schreierFamily`,
  `PaperLib.CombinatorialTsirelson.initial_mem_schreierFamily_iff_le_of_isMaximal`:
  structural properties of higher-order Schreier families.
* `PaperLib.CombinatorialTsirelson.nestedFundamentalSeqSystem`,
  `PaperLib.CombinatorialTsirelson.isNestedFundamentalSeqSystem_nestedFundamentalSeqSystem`,
  `PaperLib.CombinatorialTsirelson.exists_subset_schreierFamily_add_nat_nestedFundamentalSeqSystem`,
  `PaperLib.CombinatorialTsirelson.exists_isNestedFundamentalSeqSystem`,
  `PaperLib.CombinatorialTsirelson.pair_two_three_mem_schreierFamily_omega0`,
  `PaperLib.CombinatorialTsirelson.pair_one_two_notMem_schreierFamily_omega0`:
  existence and canonical construction of a nested fundamental-sequence system below $\omega_1$,
  plus transfinite benchmark checks at $\omega$.

## References

- P. G. Casazza and T. J. Shura, *Tsirelson's Space*, Lecture Notes in Mathematics, Springer,
  1989. DOI: `10.1007/bfb0085267`.
- S. A. Argyros and A. Tolias, *Methods in the theory of hereditarily indecomposable Banach
  spaces*, Memoirs of the American Mathematical Society, vol. 170, no. 806, 2004.
  DOI: `10.1090/memo/0806`.
- F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, Graduate Texts in Mathematics,
  Springer, 2016. DOI: `10.1007/978-3-319-31557-7`.
- J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces I*, Springer, 1977.
  DOI: `10.1007/978-3-642-66557-8`.
* Natalia Maślany, *Isometries of combinatorial Tsirelson spaces*, arXiv:2209.00113 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Ordinal

namespace PaperLib.CombinatorialTsirelson

/-! ### Finite iterates of the Schreier successor operation -/

section SchreierIter

/-- The `k`-fold iterate $\mathcal{F}^{(k)}$ of the Schreier successor operation `schreierSucc`,
with `schreierIter ℱ 0 = ℱ` and `schreierIter ℱ (k + 1) = schreierSucc (schreierIter ℱ k)`. -/
def schreierIter (ℱ : Set (Finset ℕ+)) : ℕ → Set (Finset ℕ+)
  | 0 => ℱ
  | k + 1 => schreierSucc (schreierIter ℱ k)

@[simp]
theorem schreierIter_zero (ℱ : Set (Finset ℕ+)) : schreierIter ℱ 0 = ℱ := by
  rfl

@[simp]
theorem schreierIter_succ (ℱ : Set (Finset ℕ+)) (k : ℕ) :
    schreierIter ℱ (k + 1) = schreierSucc (schreierIter ℱ k) := by
  rfl

/-- Iterating `schreierSucc` `m + n` times agrees with iterating `m` times followed by `n` times. -/
theorem schreierIter_add (ℱ : Set (Finset ℕ+)) (m n : ℕ) :
    schreierIter ℱ (m + n) = schreierIter (schreierIter ℱ m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, schreierIter_succ, ih, schreierIter_succ]

/-- Every family `ℱ` is contained in all of its finite Schreier iterates `schreierIter ℱ k`. -/
theorem subset_schreierIter (ℱ : Set (Finset ℕ+)) (k : ℕ) : ℱ ⊆ schreierIter ℱ k := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ _ ih => exact ih.trans (subset_schreierSucc _)

/-- Finite Schreier iteration is monotone with respect to family inclusion. -/
theorem schreierIter_mono {ℱ 𝒢 : Set (Finset ℕ+)} (h : ℱ ⊆ 𝒢) (k : ℕ) :
    schreierIter ℱ k ⊆ schreierIter 𝒢 k := by
  induction k with
  | zero => exact h
  | succ _ ih => exact schreierSucc_mono ih

/-- Finite Schreier iteration is monotone in the iteration count. -/
theorem schreierIter_mono_nat (ℱ : Set (Finset ℕ+)) {j k : ℕ} (hjk : j ≤ k) :
    schreierIter ℱ j ⊆ schreierIter ℱ k := by
  rw [← Nat.add_sub_of_le hjk, schreierIter_add]
  exact subset_schreierIter _ _

/-- Finite Schreier iterates preserve heredity. -/
theorem isHereditary_schreierIter {ℱ : Set (Finset ℕ+)} (hher : IsHereditary ℱ) (k : ℕ) :
    IsHereditary (schreierIter ℱ k) := by
  induction k with
  | zero => exact hher
  | succ _ ih => exact isHereditary_schreierSucc ih

/-- Finite Schreier iterates preserve the spreading property. -/
theorem isSpreading_schreierIter {ℱ : Set (Finset ℕ+)} (hsp : IsSpreading ℱ) (k : ℕ) :
    IsSpreading (schreierIter ℱ k) := by
  induction k with
  | zero => exact hsp
  | succ _ ih => exact isSpreading_schreierSucc ih

/-- Finite Schreier iterates preserve regularity. -/
theorem isRegular_schreierIter {ℱ : Set (Finset ℕ+)} (hℱ : IsRegular ℱ) (k : ℕ) :
    IsRegular (schreierIter ℱ k) := by
  induction k with
  | zero => exact hℱ
  | succ _ ih => exact isRegular_schreierSucc ih

/-- Finite Schreier iterates preserve the singleton-at-one property. -/
theorem eq_singleton_one_of_one_mem_schreierIter {ℱ : Set (Finset ℕ+)}
    (h1 : ∀ S ∈ ℱ, (1 : ℕ+) ∈ S → S = {1}) (k : ℕ) {F : Finset ℕ+}
    (hF : F ∈ schreierIter ℱ k) (hmem : (1 : ℕ+) ∈ F) : F = {1} := by
  induction k generalizing F with
  | zero => exact h1 F hF hmem
  | succ _ ih => exact eq_singleton_one_of_one_mem_schreierSucc (fun _ hS ↦ ih hS) hF hmem

/-- Doubling lemma for Schreier iterates: the union of `1 ≤ d ≤ 2 ^ k` consecutive nonempty sets
`S 0 < S 1 < ⋯ < S (d - 1)` in `ℱ` with `2 ≤ a` for all `a ∈ S 0` belongs to `schreierIter ℱ k`. -/
theorem mem_schreierIter_of_two_pow {ℱ : Set (Finset ℕ+)} {k d : ℕ} (hd1 : 1 ≤ d)
    (hdk : d ≤ 2 ^ k) {S : Fin d → Finset ℕ+} (hne : ∀ i, (S i).Nonempty)
    (hmem : ∀ i, S i ∈ ℱ) (hlow : ∀ a ∈ S ⟨0, hd1⟩, 2 ≤ (a : ℕ))
    (hlt : ∀ ⦃i j : Fin d⦄, i < j → FinsetLt (S i) (S j)) :
    Finset.univ.biUnion S ∈ schreierIter ℱ k := by
  induction k generalizing d with
  | zero =>
    have hd_eq : d = 1 := le_antisymm hdk hd1
    subst hd_eq
    have hU : Finset.univ.biUnion S = S ⟨0, Nat.zero_lt_one⟩ := by
      ext x
      simp
    rw [schreierIter_zero, hU]
    exact hmem ⟨0, Nat.zero_lt_one⟩
  | succ k ih =>
    by_cases hle : d ≤ 2 ^ k
    · exact subset_schreierSucc _ (ih hd1 hle hne hmem hlow hlt)
    · push Not at hle
      set m := 2 ^ k
      have hm1 : 1 ≤ m := Nat.one_le_two_pow
      have hdm1 : 1 ≤ d - m := by omega
      have hdm_le : d - m ≤ m := by
        have _hpow : 2 ^ (k + 1) = m + m := by rw [Nat.pow_succ, Nat.mul_two]
        omega
      let S₁ : Fin m → Finset ℕ+ := fun i ↦ S ⟨i.val, by omega⟩
      let S₂ : Fin (d - m) → Finset ℕ+ := fun i ↦ S ⟨m + i.val, by omega⟩
      have hG₁_mem : Finset.univ.biUnion S₁ ∈ schreierIter ℱ k :=
        ih hm1 le_rfl (fun _ ↦ hne _) (fun _ ↦ hmem _) hlow
          (fun _ _ hij ↦ hlt (Fin.mk_lt_mk.mpr hij))
      have hlow₂ : ∀ a ∈ S₂ ⟨0, hdm1⟩, 2 ≤ (a : ℕ) := by
        intro a ha
        obtain ⟨b, hb⟩ := hne ⟨0, hd1⟩
        have hlt_m : (⟨0, hd1⟩ : Fin d) < ⟨m + 0, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
        exact le_trans (hlow b hb) (le_of_lt (finsetLt_iff.mp (hlt hlt_m) b hb a ha))
      have hG₂_mem : Finset.univ.biUnion S₂ ∈ schreierIter ℱ k :=
        ih hdm1 hdm_le (fun _ ↦ hne _) (fun _ ↦ hmem _) hlow₂
          (fun _ _ hij ↦ hlt (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hij m)))
      let B : Fin 2 → Finset ℕ+ := fun r ↦
        if r.val = 0 then Finset.univ.biUnion S₁ else Finset.univ.biUnion S₂
      rw [schreierIter_succ, mem_schreierSucc_iff]
      refine Or.inr ⟨2, B, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · intro r
        dsimp only [B]
        split_ifs
        · obtain ⟨a, ha⟩ := hne ⟨0, hd1⟩
          exact ⟨a, Finset.mem_biUnion.mpr ⟨⟨0, hm1⟩, Finset.mem_univ _, ha⟩⟩
        · obtain ⟨a, ha⟩ := hne ⟨m, by omega⟩
          exact ⟨a, Finset.mem_biUnion.mpr ⟨⟨0, hdm1⟩, Finset.mem_univ _, by simpa [S₂] using ha⟩⟩
      · intro r
        dsimp only [B]
        split_ifs
        · exact hG₁_mem
        · exact hG₂_mem
      · intro a ha
        dsimp only [B] at ha
        rcases Finset.mem_biUnion.mp ha with ⟨i, _, hai⟩
        by_cases hi0 : i.val = 0
        · exact hlow a (by simpa [S₁, hi0] using hai)
        · obtain ⟨b, hb⟩ := hne ⟨0, hd1⟩
          have hlt0 : (⟨0, hd1⟩ : Fin d) < ⟨i.val, by omega⟩ :=
            Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hi0)
          exact le_trans (hlow b hb) (le_of_lt (finsetLt_iff.mp (hlt hlt0) b hb a hai))
      · intro r s hrs
        have hr0 : r.val = 0 := by omega
        rw [finsetLt_iff]
        intro a ha b hb
        dsimp only [B] at ha hb
        rw [ite_eq_left hr0] at ha
        rw [ite_eq_right (by omega : ¬ s.val = 0)] at hb
        rcases Finset.mem_biUnion.mp ha with ⟨i, _, hai⟩
        rcases Finset.mem_biUnion.mp hb with ⟨j, _, hbj⟩
        have hij : (⟨i.val, by omega⟩ : Fin d) < ⟨m + j.val, by omega⟩ :=
          Fin.mk_lt_mk.mpr (by omega)
        exact finsetLt_iff.mp (hlt hij) a hai b hbj
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, B]
        constructor
        · rintro ⟨idx, hidx⟩
          by_cases hlt_m : idx.val < m
          · refine ⟨⟨0, by decide⟩, ?_⟩
            simp only [↓reduceIte, Finset.mem_biUnion, Finset.mem_univ, true_and, S₁]
            exact ⟨⟨idx.val, hlt_m⟩, hidx⟩
          · let j : Fin (d - m) := ⟨idx.val - m, by omega⟩
            have hj_eq : (⟨m + j.val, by omega⟩ : Fin d) = idx :=
              Fin.ext (by change m + (idx.val - m) = idx.val; omega)
            refine ⟨⟨1, by decide⟩, ?_⟩
            simp only [Nat.one_ne_zero, ↓reduceIte, Finset.mem_biUnion, Finset.mem_univ,
              true_and]
            exact ⟨j, by dsimp only [S₂]; rw [hj_eq]; exact hidx⟩
        · rintro ⟨r, hr⟩
          split_ifs at hr
          · rcases Finset.mem_biUnion.mp hr with ⟨i, _, hxi⟩
            exact ⟨⟨i.val, by omega⟩, hxi⟩
          · rcases Finset.mem_biUnion.mp hr with ⟨j, _, hxj⟩
            exact ⟨⟨m + j.val, by omega⟩, hxj⟩

/-- Limit-to-successor inclusion: if each `G n` is hereditary and satisfies the singleton-at-one
property, and `G 1` contains all singletons, then `G n ⊆ schreierIter (schreierLimit G) n` for
every `n : ℕ+`. -/
theorem subset_schreierIter_of_schreierLimit {G : ℕ+ → Set (Finset ℕ+)}
    (hher : ∀ n, IsHereditary (G n))
    (h1 : ∀ n, ∀ S ∈ G n, (1 : ℕ+) ∈ S → S = {1})
    (hsing : ∀ a : ℕ+, ({a} : Finset ℕ+) ∈ G 1) (n : ℕ+) :
    G n ⊆ schreierIter (schreierLimit G) (n : ℕ) := by
  set ℒ := schreierLimit G
  have hsingℒ : ∀ a : ℕ+, ({a} : Finset ℕ+) ∈ ℒ := fun a ↦
    subset_schreierLimit_one G (hsing a)
  intro F hF
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · exact subset_schreierIter ℒ (n : ℕ) (empty_mem_schreierLimit G)
  · by_cases hn1 : n = 1
    · subst hn1
      exact subset_schreierIter ℒ 1 (subset_schreierLimit_one G hF)
    · have hn2 : 2 ≤ (n : ℕ) := by
        have hpos := n.pos
        have hne : (n : ℕ) ≠ 1 := fun h ↦ hn1 (Subtype.ext h)
        omega
      by_cases h1F : (1 : ℕ+) ∈ F
      · rw [h1 n F hF h1F]
        exact subset_schreierIter ℒ (n : ℕ) (hsingℒ 1)
      · have hge2 : ∀ a ∈ F, 2 ≤ (a : ℕ) := by
          intro a ha
          have hpos := a.pos
          have hne : a ≠ 1 := fun h ↦ h1F (h ▸ ha)
          have hne_nat : (a : ℕ) ≠ 1 := fun h ↦ hne (Subtype.ext h)
          omega
        let Flow : Finset ℕ+ := F.filter fun a ↦ (a : ℕ) < (n : ℕ)
        let Fhigh : Finset ℕ+ := F.filter fun a ↦ (n : ℕ) ≤ (a : ℕ)
        have hFlow_card : Flow.card ≤ (n : ℕ) - 2 := by
          have hsub : Flow.image (fun a : ℕ+ ↦ (a : ℕ)) ⊆ Finset.Ico 2 (n : ℕ) := by
            intro m hm
            rcases Finset.mem_image.mp hm with ⟨a, ha, rfl⟩
            rw [Finset.mem_Ico]
            exact ⟨hge2 a (Finset.mem_of_mem_filter a ha), (Finset.mem_filter.mp ha).2⟩
          calc
            Flow.card = (Flow.image (fun a : ℕ+ ↦ (a : ℕ))).card :=
              (Finset.card_image_of_injective _ PNat.coe_injective).symm
            _ ≤ (Finset.Ico 2 (n : ℕ)).card := Finset.card_le_card hsub
            _ = (n : ℕ) - 2 := Nat.card_Ico 2 (n : ℕ)
        set r := Flow.card
        let e : Fin r ↪o ℕ+ := Flow.orderEmbOfFin rfl
        have he_mem : ∀ i : Fin r, e i ∈ Flow := fun i ↦ Finset.orderEmbOfFin_mem Flow rfl i
        rcases Fhigh.eq_empty_or_nonempty with hHigh_emp | hHigh_ne
        · have hF_eq : F = Flow := by
            ext x
            simp only [Flow, Finset.mem_filter]
            refine ⟨fun hx ↦ ⟨hx, ?_⟩, fun hx ↦ hx.1⟩
            by_contra hnot
            have hxH : x ∈ Fhigh := Finset.mem_filter.mpr ⟨hx, by omega⟩
            rw [hHigh_emp] at hxH
            exact Finset.notMem_empty x hxH
          have hr1 : 1 ≤ r := Finset.card_pos.mpr (hF_eq ▸ hFne)
          have hr_pow : r ≤ 2 ^ (n : ℕ) :=
            le_trans (by omega : r ≤ (n : ℕ)) (Nat.le_of_lt Nat.lt_two_pow_self)
          let S : Fin r → Finset ℕ+ := fun i ↦ {e i}
          have hU : F = Finset.univ.biUnion S := by
            rw [hF_eq]
            ext x
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_singleton]
            refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ he_mem i⟩
            have hx' : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
            rcases hx' with ⟨i, rfl⟩
            exact ⟨i, rfl⟩
          rw [hU]
          refine mem_schreierIter_of_two_pow hr1 hr_pow
            (fun _ ↦ Finset.singleton_nonempty _) (fun i ↦ hsingℒ (e i)) ?_ ?_
          · intro a ha
            rw [Finset.mem_singleton.mp ha]
            exact hge2 _ (Finset.mem_of_mem_filter _ (he_mem ⟨0, hr1⟩))
          · intro i j hij
            rw [finsetLt_iff]
            intro a ha b hb
            rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
            exact e.strictMono hij
        · have hHigh_mem : Fhigh ∈ ℒ := by
            rw [mem_schreierLimit_iff]
            refine Or.inr ⟨n, isHereditary_iff.mp (hher n) hF (Finset.filter_subset _ F), ?_⟩
            rw [natLeFinset_iff]
            exact fun a ha ↦ (Finset.mem_filter.mp ha).2
          have hr_pow : r + 1 ≤ 2 ^ (n : ℕ) :=
            le_trans (by omega : r + 1 ≤ (n : ℕ)) (Nat.le_of_lt Nat.lt_two_pow_self)
          let S : Fin (r + 1) → Finset ℕ+ := fun i ↦
            if hi : i.val < r then {e ⟨i.val, hi⟩} else Fhigh
          have hU : F = Finset.univ.biUnion S := by
            ext x
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S]
            constructor
            · intro hx
              by_cases hlt_n : (x : ℕ) < (n : ℕ)
              · have hxL : x ∈ Set.range e := by
                  rw [Finset.range_orderEmbOfFin]
                  exact Finset.mem_filter.mpr ⟨hx, hlt_n⟩
                rcases hxL with ⟨i, rfl⟩
                exact ⟨⟨i.val, by omega⟩, by simp [i.isLt]⟩
              · refine ⟨⟨r, Nat.lt_succ_self r⟩, ?_⟩
                rw [dite_eq_right (lt_irrefl r)]
                exact Finset.mem_filter.mpr ⟨hx, by omega⟩
            · rintro ⟨i, hxi⟩
              split_ifs at hxi with hi
              · rw [Finset.mem_singleton.mp hxi]
                exact Finset.mem_of_mem_filter _ (he_mem ⟨i.val, hi⟩)
              · exact Finset.mem_of_mem_filter _ hxi
          rw [hU]
          refine mem_schreierIter_of_two_pow (Nat.succ_pos r) hr_pow ?_ ?_ ?_ ?_
          · intro i
            dsimp only [S]
            split_ifs
            · exact Finset.singleton_nonempty _
            · exact hHigh_ne
          · intro i
            dsimp only [S]
            split_ifs
            · exact hsingℒ _
            · exact hHigh_mem
          · intro a ha
            dsimp only [S] at ha
            split_ifs at ha with h0
            · rw [Finset.mem_singleton.mp ha]
              exact hge2 _ (Finset.mem_of_mem_filter _ (he_mem ⟨0, h0⟩))
            · exact hge2 a (Finset.mem_of_mem_filter a ha)
          · intro i j hij
            rw [finsetLt_iff]
            intro a ha b hb
            dsimp only [S] at ha hb
            have hi : i.val < r := by omega
            rw [dite_eq_left hi] at ha
            rw [Finset.mem_singleton.mp ha]
            split_ifs at hb
            · rw [Finset.mem_singleton.mp hb]
              exact e.strictMono (Fin.mk_lt_mk.mpr hij)
            · have ha_lt : (e ⟨i.val, hi⟩ : ℕ) < (n : ℕ) :=
                (Finset.mem_filter.mp (he_mem ⟨i.val, hi⟩)).2
              have hb_ge : (n : ℕ) ≤ (b : ℕ) := (Finset.mem_filter.mp hb).2
              exact lt_of_lt_of_le ha_lt hb_ge

end SchreierIter

/-! ### Fundamental-sequence systems and higher-order Schreier families -/

section SchreierFamily

/-- A function `sys : Ordinal.{0} → ℕ+ → Ordinal.{0}` is a **fundamental-sequence system** below
`ω₁` if to every countable limit ordinal `α < ω₁` it assigns a strictly increasing sequence
`sys α : ℕ+ → Ordinal.{0}` of successor ordinals strictly below `α` whose supremum equals `α`. -/
def IsFundamentalSeqSystem (sys : Ordinal.{0} → ℕ+ → Ordinal.{0}) : Prop :=
  ∀ ⦃α : Ordinal.{0}⦄, Order.IsSuccLimit α → α < ω₁ →
    StrictMono (sys α) ∧ (∀ n, sys α n < α) ∧ (∀ n, ∃ β, sys α n = β + 1) ∧ ⨆ n, sys α n = α

theorem isFundamentalSeqSystem_iff {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}} :
    IsFundamentalSeqSystem sys ↔ ∀ ⦃α : Ordinal.{0}⦄, Order.IsSuccLimit α → α < ω₁ →
      StrictMono (sys α) ∧ (∀ n, sys α n < α) ∧ (∀ n, ∃ β, sys α n = β + 1) ∧
        ⨆ n, sys α n = α :=
  Iff.rfl

/-- At any countable limit ordinal `α < ω₁`, `sys α` is strictly increasing. -/
theorem IsFundamentalSeqSystem.strictMono {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (hsys : IsFundamentalSeqSystem sys) {α : Ordinal.{0}} (hlim : Order.IsSuccLimit α)
    (hα : α < ω₁) : StrictMono (sys α) :=
  (hsys hlim hα).1

/-- Every term `sys α n` at a countable limit ordinal `α < ω₁` is strictly less than `α`. -/
theorem IsFundamentalSeqSystem.lt_self {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (hsys : IsFundamentalSeqSystem sys) {α : Ordinal.{0}} (hlim : Order.IsSuccLimit α)
    (hα : α < ω₁) (n : ℕ+) : sys α n < α :=
  (hsys hlim hα).2.1 n

/-- Every term `sys α n` at a countable limit ordinal `α < ω₁` is countable (`< ω₁`). -/
theorem IsFundamentalSeqSystem.lt_omega_one {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (hsys : IsFundamentalSeqSystem sys) {α : Ordinal.{0}} (hlim : Order.IsSuccLimit α)
    (hα : α < ω₁) (n : ℕ+) : sys α n < ω₁ :=
  (hsys.lt_self hlim hα n).trans hα

/-- Every term `sys α n` at a countable limit ordinal `α < ω₁` is a successor ordinal. -/
theorem IsFundamentalSeqSystem.exists_eq_add_one {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (hsys : IsFundamentalSeqSystem sys) {α : Ordinal.{0}} (hlim : Order.IsSuccLimit α)
    (hα : α < ω₁) (n : ℕ+) : ∃ β, sys α n = β + 1 :=
  (hsys hlim hα).2.2.1 n

/-- Since `sys α n` is a successor ordinal, `Ordinal.pred (sys α n) + 1 = sys α n`. -/
theorem IsFundamentalSeqSystem.pred_add_one_eq {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (hsys : IsFundamentalSeqSystem sys) {α : Ordinal.{0}} (hlim : Order.IsSuccLimit α)
    (hα : α < ω₁) (n : ℕ+) : Ordinal.pred (sys α n) + 1 = sys α n := by
  obtain ⟨β, hβ⟩ := hsys.exists_eq_add_one hlim hα n
  rw [hβ, Ordinal.pred_add_one]

/-- Every term `sys α n` at a countable limit ordinal `α < ω₁` satisfies `1 ≤ sys α n`. -/
theorem IsFundamentalSeqSystem.one_le {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (hsys : IsFundamentalSeqSystem sys) {α : Ordinal.{0}} (hlim : Order.IsSuccLimit α)
    (hα : α < ω₁) (n : ℕ+) : 1 ≤ sys α n := by
  obtain ⟨β, hβ⟩ := hsys.exists_eq_add_one hlim hα n
  rw [hβ]
  exact le_add_self

/-- At any countable limit ordinal `α < ω₁`, the supremum of `sys α` equals `α`. -/
theorem IsFundamentalSeqSystem.iSup_eq {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (hsys : IsFundamentalSeqSystem sys) {α : Ordinal.{0}} (hlim : Order.IsSuccLimit α)
    (hα : α < ω₁) : ⨆ n, sys α n = α :=
  (hsys hlim hα).2.2.2

/-- Cofinality of `sys α` in `α`: for every `ξ < α`, some `n : ℕ+` satisfies `ξ < sys α n`. -/
theorem IsFundamentalSeqSystem.exists_lt {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (hsys : IsFundamentalSeqSystem sys) {α : Ordinal.{0}} (hlim : Order.IsSuccLimit α)
    (hα : α < ω₁) {ξ : Ordinal.{0}} (hξ : ξ < α) : ∃ n : ℕ+, ξ < sys α n := by
  rwa [← hsys.iSup_eq hlim hα, Ordinal.lt_iSup_iff] at hξ

/-- The higher-order Schreier family $\mathcal{S}_\alpha$ determined by an assignment
`sys : Ordinal.{0} → ℕ+ → Ordinal.{0}` via transfinite recursion:
$\mathcal{S}_0 = \mathcal{A}_1$, $\mathcal{S}_{\beta + 1} = \mathcal{S}_1[\mathcal{S}_\beta]$, and
$\mathcal{S}_\alpha = \mathcal{L}((\mathcal{S}_{\alpha_n})_{n=1}^\infty)$ at limit ordinals. -/
noncomputable def schreierFamily (sys : Ordinal.{0} → ℕ+ → Ordinal.{0})
    (α : Ordinal.{0}) : Set (Finset ℕ+) :=
  Ordinal.limitRecOn α
    (boundedCardFamily 1)
    (fun _ Sβ ↦ schreierSucc Sβ)
    (fun γ _ rec ↦
      schreierLimit (fun n ↦ by classical exact if h : sys γ n < γ then rec (sys γ n) h else ∅))

/-- Definitional expansion of `PaperLib.CombinatorialTsirelson.schreierFamily`. -/
theorem schreierFamily_def (sys : Ordinal.{0} → ℕ+ → Ordinal.{0}) (α : Ordinal.{0}) :
    schreierFamily sys α = Ordinal.limitRecOn α
      (boundedCardFamily 1)
      (fun _ Sβ ↦ schreierSucc Sβ)
      (fun γ _ rec ↦
        schreierLimit
          (fun n ↦ by classical exact if h : sys γ n < γ then rec (sys γ n) h else ∅)) := by
  rfl

@[simp]
theorem schreierFamily_zero (sys : Ordinal.{0} → ℕ+ → Ordinal.{0}) :
    schreierFamily sys 0 = boundedCardFamily 1 := by
  exact Ordinal.limitRecOn_zero ..

@[simp]
theorem schreierFamily_add_one (sys : Ordinal.{0} → ℕ+ → Ordinal.{0}) (β : Ordinal.{0}) :
    schreierFamily sys (β + 1) = schreierSucc (schreierFamily sys β) := by
  exact Ordinal.limitRecOn_add_one ..

/-- For any assignment `sys`, the Schreier family at ordinal `1` coincides with `schreierOne`. -/
theorem schreierFamily_one (sys : Ordinal.{0} → ℕ+ → Ordinal.{0}) :
    schreierFamily sys 1 = schreierOne := by
  rw [← zero_add (1 : Ordinal.{0}), schreierFamily_add_one, schreierFamily_zero, schreierOne_def]

/-- At any limit ordinal `α` where `sys α n < α` for all `n : ℕ+`, `schreierFamily sys α` is the
diagonal limit `schreierLimit (fun n ↦ schreierFamily sys (sys α n))`. -/
theorem schreierFamily_limit_of_lt (sys : Ordinal.{0} → ℕ+ → Ordinal.{0}) {α : Ordinal.{0}}
    (hlim : Order.IsSuccLimit α) (hlt : ∀ n, sys α n < α) :
    schreierFamily sys α = schreierLimit (fun n ↦ schreierFamily sys (sys α n)) := by
  rw [schreierFamily, Ordinal.limitRecOn_limit _ _ _ _ hlim]
  congr 1
  funext n
  classical
  exact dite_eq_left (hlt n)

/-- At any countable limit ordinal `α < ω₁` under a fundamental-sequence system `sys`,
`schreierFamily sys α` equals `schreierLimit (fun n ↦ schreierFamily sys (sys α n))`. -/
theorem schreierFamily_limit {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (hsys : IsFundamentalSeqSystem sys) {α : Ordinal.{0}} (hlim : Order.IsSuccLimit α)
    (hα : α < ω₁) :
    schreierFamily sys α = schreierLimit (fun n ↦ schreierFamily sys (sys α n)) :=
  schreierFamily_limit_of_lt sys hlim (hsys.lt_self hlim hα)

/-- Adding a natural-number ordinal `(k : ℕ)` iterates `schreierSucc` `k` times on
`schreierFamily sys η`. -/
theorem schreierFamily_add_nat (sys : Ordinal.{0} → ℕ+ → Ordinal.{0}) (η : Ordinal.{0}) (k : ℕ) :
    schreierFamily sys (η + k) = schreierIter (schreierFamily sys η) k := by
  induction k with
  | zero => simp
  | succ _ ih =>
    rw [Nat.cast_add_one, ← add_assoc, schreierFamily_add_one, ih, schreierIter_succ]

/-- The family `schreierFamily sys α` depends only on the values of `sys` at limit ordinals
`μ ≤ α`. -/
theorem schreierFamily_congr {sys₁ sys₂ : Ordinal.{0} → ℕ+ → Ordinal.{0}} {α : Ordinal.{0}}
    (h : ∀ ⦃μ : Ordinal.{0}⦄, Order.IsSuccLimit μ → μ ≤ α → sys₁ μ = sys₂ μ) :
    schreierFamily sys₁ α = schreierFamily sys₂ α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | add_one β ih =>
    rw [schreierFamily_add_one, schreierFamily_add_one,
      ih (fun _ hμ hle ↦ h hμ (hle.trans le_self_add))]
  | limit γ hlim ih =>
    rw [schreierFamily, schreierFamily, Ordinal.limitRecOn_limit _ _ _ _ hlim,
      Ordinal.limitRecOn_limit _ _ _ _ hlim]
    have hγ : sys₁ γ = sys₂ γ := h hlim le_rfl
    congr 1
    funext n
    classical
    by_cases hn : sys₁ γ n < γ
    · have hn₂ : sys₂ γ n < γ := hγ ▸ hn
      rw [dite_eq_left hn, dite_eq_left hn₂]
      change schreierFamily sys₁ (sys₁ γ n) = schreierFamily sys₂ (sys₂ γ n)
      rw [← hγ]
      exact ih (sys₁ γ n) hn (fun _ hμ hle ↦ h hμ (hle.trans hn.le))
    · have hn₂ : ¬ sys₂ γ n < γ := hγ ▸ hn
      rw [dite_eq_right hn, dite_eq_right hn₂]

/-- A fundamental-sequence system `sys` below `ω₁` is **nested** if at every countable limit
ordinal `α < ω₁` with fundamental sequence `sys α n = β_n + 1`, the predecessor Schreier families
satisfy `schreierFamily sys β_n ⊆ schreierFamily sys β_{n+1}` for all `n : ℕ+`. -/
def IsNestedFundamentalSeqSystem (sys : Ordinal.{0} → ℕ+ → Ordinal.{0}) : Prop :=
  IsFundamentalSeqSystem sys ∧
    ∀ ⦃α : Ordinal.{0}⦄, Order.IsSuccLimit α → α < ω₁ → ∀ n : ℕ+,
      schreierFamily sys (Ordinal.pred (sys α n)) ⊆
        schreierFamily sys (Ordinal.pred (sys α (n + 1)))

theorem isNestedFundamentalSeqSystem_iff {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}} :
    IsNestedFundamentalSeqSystem sys ↔ IsFundamentalSeqSystem sys ∧
      ∀ ⦃α : Ordinal.{0}⦄, Order.IsSuccLimit α → α < ω₁ → ∀ n : ℕ+,
        schreierFamily sys (Ordinal.pred (sys α n)) ⊆
          schreierFamily sys (Ordinal.pred (sys α (n + 1))) :=
  Iff.rfl

/-- Every nested fundamental-sequence system is a fundamental-sequence system. -/
theorem IsNestedFundamentalSeqSystem.isFundamentalSeqSystem
    {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}} (h : IsNestedFundamentalSeqSystem sys) :
    IsFundamentalSeqSystem sys :=
  h.1

/-- One-step inclusion of predecessor Schreier families for a nested fundamental-sequence system. -/
theorem IsNestedFundamentalSeqSystem.schreierFamily_pred_subset_succ
    {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}} (h : IsNestedFundamentalSeqSystem sys)
    {α : Ordinal.{0}} (hlim : Order.IsSuccLimit α) (hα : α < ω₁) (n : ℕ+) :
    schreierFamily sys (Ordinal.pred (sys α n)) ⊆
      schreierFamily sys (Ordinal.pred (sys α (n + 1))) :=
  h.2 hlim hα n

/-- Monotonicity of predecessor Schreier families `schreierFamily sys (Ordinal.pred (sys α m))`
along a nested fundamental-sequence system. -/
theorem schreierFamily_pred_mono_of_isNested {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (h : IsNestedFundamentalSeqSystem sys) {α : Ordinal.{0}} (hlim : Order.IsSuccLimit α)
    (hα : α < ω₁) {m n : ℕ+} (hmn : m ≤ n) :
    schreierFamily sys (Ordinal.pred (sys α m)) ⊆
      schreierFamily sys (Ordinal.pred (sys α n)) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (n : ℕ) = (m : ℕ) + k :=
    ⟨(n : ℕ) - (m : ℕ), by have : (m : ℕ) ≤ (n : ℕ) := hmn; omega⟩
  induction k generalizing n with
  | zero =>
    have h_eq : m = n := PNat.eq (by omega)
    rw [h_eq]
  | succ k ih =>
    let n' : ℕ+ := ⟨(m : ℕ) + k, by have := m.pos; omega⟩
    have hn_eq : n = n' + 1 := PNat.eq (by
      rw [PNat.add_coe, PNat.one_coe]
      change (n : ℕ) = (m : ℕ) + k + 1
      omega)
    rw [hn_eq]
    exact (ih (show m ≤ n' from Nat.le_add_right (m : ℕ) k) rfl).trans (h.2 hlim hα n')

/-- Monotonicity of `schreierFamily sys (sys α m)` in `m : ℕ+` at any countable limit ordinal
`α < ω₁` under a nested fundamental-sequence system. -/
theorem schreierFamily_seq_mono_of_isNested {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (h : IsNestedFundamentalSeqSystem sys) {α : Ordinal.{0}} (hlim : Order.IsSuccLimit α)
    (hα : α < ω₁) {m n : ℕ+} (hmn : m ≤ n) :
    schreierFamily sys (sys α m) ⊆ schreierFamily sys (sys α n) := by
  rw [← h.1.pred_add_one_eq hlim hα m, ← h.1.pred_add_one_eq hlim hα n,
    schreierFamily_add_one, schreierFamily_add_one]
  exact schreierSucc_mono (schreierFamily_pred_mono_of_isNested h hlim hα hmn)

end SchreierFamily

/-! ### Structural properties of higher-order Schreier families -/

section BasicProperties

private def isFundSeqUpTo (sys : Ordinal.{0} → ℕ+ → Ordinal.{0}) (γ : Ordinal.{0}) : Prop :=
  ∀ ⦃α : Ordinal.{0}⦄, Order.IsSuccLimit α → α ≤ γ →
    StrictMono (sys α) ∧ (∀ n, sys α n < α) ∧ (∀ n, ∃ β, sys α n = β + 1) ∧ ⨆ n, sys α n = α

private theorem isFundSeqUpTo_mono {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}} {β γ : Ordinal.{0}}
    (h : isFundSeqUpTo sys γ) (hle : β ≤ γ) : isFundSeqUpTo sys β :=
  fun _ hlim hα ↦ h hlim (hα.trans hle)

private theorem isFundSeqUpTo_of_system {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (hsys : IsFundamentalSeqSystem sys) {α : Ordinal.{0}} (hα : α < ω₁) :
    isFundSeqUpTo sys α :=
  fun _ hlim hle ↦ hsys hlim (lt_of_le_of_lt hle hα)

private theorem isRegular_of_isFundSeqUpTo {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    {α : Ordinal.{0}} (hup : isFundSeqUpTo sys α) :
    IsRegular (schreierFamily sys α) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [schreierFamily_zero]
    exact isRegular_boundedCardFamily 1
  | add_one β ih =>
    rw [schreierFamily_add_one]
    exact isRegular_schreierSucc (ih (isFundSeqUpTo_mono hup le_self_add))
  | limit γ hlim ih =>
    have hlt : ∀ n, sys γ n < γ := (hup hlim le_rfl).2.1
    rw [schreierFamily_limit_of_lt sys hlim hlt]
    exact isRegular_schreierLimit fun n ↦
      ih (sys γ n) (hlt n) (isFundSeqUpTo_mono hup (hlt n).le)

private theorem singleton_mem_of_isFundSeqUpTo {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    {α : Ordinal.{0}} (hup : isFundSeqUpTo sys α) (k : ℕ+) :
    ({k} : Finset ℕ+) ∈ schreierFamily sys α := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [schreierFamily_zero]
    exact singleton_mem_boundedCardFamily le_rfl k
  | add_one β ih =>
    rw [schreierFamily_add_one]
    exact subset_schreierSucc _ (ih (isFundSeqUpTo_mono hup le_self_add))
  | limit γ hlim ih =>
    have hlt : ∀ n, sys γ n < γ := (hup hlim le_rfl).2.1
    rw [schreierFamily_limit_of_lt sys hlim hlt]
    exact subset_schreierLimit_one _
      (ih (sys γ 1) (hlt 1) (isFundSeqUpTo_mono hup (hlt 1).le))

private theorem eq_singleton_one_of_isFundSeqUpTo {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    {α : Ordinal.{0}} (hup : isFundSeqUpTo sys α) {F : Finset ℕ+}
    (hF : F ∈ schreierFamily sys α) (h1 : (1 : ℕ+) ∈ F) : F = {1} := by
  induction α using Ordinal.limitRecOn generalizing F with
  | zero =>
    rw [schreierFamily_zero] at hF
    exact eq_singleton_one_of_one_mem_boundedCardFamily_one hF h1
  | add_one β ih =>
    rw [schreierFamily_add_one] at hF
    exact eq_singleton_one_of_one_mem_schreierSucc
      (fun _ hS h1S ↦ ih (isFundSeqUpTo_mono hup le_self_add) hS h1S) hF h1
  | limit γ hlim ih =>
    have hlt : ∀ n, sys γ n < γ := (hup hlim le_rfl).2.1
    rw [schreierFamily_limit_of_lt sys hlim hlt] at hF
    exact eq_singleton_one_of_one_mem_schreierLimit
      (fun _ hS h1S ↦ ih (sys γ 1) (hlt 1) (isFundSeqUpTo_mono hup (hlt 1).le) hS h1S) hF h1

@[simp]
theorem empty_mem_schreierFamily (sys : Ordinal.{0} → ℕ+ → Ordinal.{0}) (α : Ordinal.{0}) :
    (∅ : Finset ℕ+) ∈ schreierFamily sys α := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [schreierFamily_zero]
    exact empty_mem_boundedCardFamily 1
  | add_one _ _ =>
    rw [schreierFamily_add_one]
    exact empty_mem_schreierSucc _
  | limit γ hlim _ =>
    rw [schreierFamily, Ordinal.limitRecOn_limit _ _ _ _ hlim]
    exact empty_mem_schreierLimit _

/-- For any fundamental-sequence system `sys` below `ω₁` and any countable ordinal `α < ω₁`,
the Schreier family `schreierFamily sys α` is regular. -/
theorem isRegular_schreierFamily {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (hsys : IsFundamentalSeqSystem sys) {α : Ordinal.{0}} (hα : α < ω₁) :
    IsRegular (schreierFamily sys α) :=
  isRegular_of_isFundSeqUpTo (isFundSeqUpTo_of_system hsys hα)

/-- For any fundamental-sequence system `sys` below `ω₁`, any countable ordinal `α < ω₁`, and any
`k : ℕ+`, the singleton `{k}` belongs to `schreierFamily sys α`. -/
theorem singleton_mem_schreierFamily {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (hsys : IsFundamentalSeqSystem sys) {α : Ordinal.{0}} (hα : α < ω₁) (k : ℕ+) :
    ({k} : Finset ℕ+) ∈ schreierFamily sys α :=
  singleton_mem_of_isFundSeqUpTo (isFundSeqUpTo_of_system hsys hα) k

/-- Singleton-at-one property for higher-order Schreier families: if `F ∈ schreierFamily sys α`
(`α < ω₁`) and `1 ∈ F`, then `F = {1}`. -/
theorem eq_singleton_one_of_one_mem_schreierFamily {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (hsys : IsFundamentalSeqSystem sys) {α : Ordinal.{0}} (hα : α < ω₁) {F : Finset ℕ+}
    (hF : F ∈ schreierFamily sys α) (h1 : (1 : ℕ+) ∈ F) : F = {1} :=
  eq_singleton_one_of_isFundSeqUpTo (isFundSeqUpTo_of_system hsys hα) hF h1

/-- Every Schreier family `schreierFamily sys β` is contained in its successor
`schreierFamily sys (β + 1)`. -/
theorem schreierFamily_subset_add_one (sys : Ordinal.{0} → ℕ+ → Ordinal.{0}) (β : Ordinal.{0}) :
    schreierFamily sys β ⊆ schreierFamily sys (β + 1) := by
  rw [schreierFamily_add_one]
  exact subset_schreierSucc _

/-- For any fundamental-sequence system `sys` below `ω₁` and any countable ordinal `1 ≤ α < ω₁`,
the first Schreier family `schreierOne` is contained in `schreierFamily sys α`. -/
theorem schreierOne_subset_schreierFamily {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (hsys : IsFundamentalSeqSystem sys) {α : Ordinal.{0}} (h1 : 1 ≤ α) (hα : α < ω₁) :
    schreierOne ⊆ schreierFamily sys α := by
  induction α using Ordinal.limitRecOn with
  | zero => exact (not_le_of_gt zero_lt_one h1).elim
  | add_one β ih =>
    by_cases hβ0 : β = 0
    · subst hβ0
      rw [zero_add, schreierFamily_one]
    · have h1β : 1 ≤ β := by
        simpa using Order.add_one_le_iff.mpr (pos_iff_ne_zero.mpr hβ0)
      have hβ_lt : β < ω₁ := (lt_add_one β).trans hα
      exact (ih h1β hβ_lt).trans (schreierFamily_subset_add_one sys β)
  | limit γ hlim ih =>
    rw [schreierFamily_limit hsys hlim hα]
    exact (ih (sys γ 1) (hsys.lt_self hlim hα 1) (hsys.one_le hlim hα 1)
      (hsys.lt_omega_one hlim hα 1)).trans
      (subset_schreierLimit_one (fun n ↦ schreierFamily sys (sys γ n)))

private theorem insert_mem_schreierFamily_of_finsetLt {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (hsys : IsFundamentalSeqSystem sys) {α : Ordinal.{0}} (hα : α < ω₁) :
    ∀ {F : Finset ℕ+} {p q : ℕ+}, FinsetLt F {p} → FinsetLt F {q} →
      insert q F ∈ schreierFamily sys α → insert p F ∈ schreierFamily sys α := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro F p q _ hq hins
    rw [schreierFamily_zero, mem_boundedCardFamily_iff] at hins ⊢
    have hq_notMem : q ∉ F := fun hqF ↦ lt_irrefl q (finsetLt_iff.mp hq q hqF q (by simp))
    rw [Finset.card_insert_of_notMem hq_notMem] at hins
    have hF_emp : F = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hF_emp
    simp
  | add_one β ih =>
    intro F p q hp hq hins
    have hβ : β < ω₁ := (lt_add_one β).trans hα
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · simpa using singleton_mem_schreierFamily hsys hα p
    · rw [schreierFamily_add_one, mem_schreierSucc_iff] at hins
      rcases hins with hemp | ⟨d, G, hd, hGne, hGmem, hGlow, hGlt, hU⟩
      · exact ((Finset.insert_nonempty q F).ne_empty hemp).elim
      · let last : Fin d := ⟨d - 1, by omega⟩
        have hq_last : q ∈ G last := by
          have hqU : q ∈ Finset.univ.biUnion G := hU ▸ Finset.mem_insert_self q F
          rcases Finset.mem_biUnion.mp hqU with ⟨i, _, hqi⟩
          by_cases hi : i = last
          · exact hi ▸ hqi
          · have hilt : i < last := Fin.mk_lt_mk.mpr (by
              have hne : i.val ≠ d - 1 := fun h ↦ hi (Fin.ext h)
              omega)
            obtain ⟨y, hy⟩ := hGne last
            have hqy : q < y := finsetLt_iff.mp (hGlt hilt) q hqi y hy
            have hy_ins : y ∈ insert q F :=
              hU.symm ▸ Finset.mem_biUnion.mpr ⟨last, Finset.mem_univ _, hy⟩
            rcases Finset.mem_insert.mp hy_ins with rfl | hyF
            · exact (lt_irrefl y hqy).elim
            · exact (lt_asymm hqy (finsetLt_iff.mp hq y hyF q (by simp))).elim
        have hG_sub_F : ∀ i : Fin d, i ≠ last → G i ⊆ F := by
          intro i hi x hx
          have hilt : i < last := Fin.mk_lt_mk.mpr (by
            have hne : i.val ≠ d - 1 := fun h ↦ hi (Fin.ext h)
            omega)
          have hxq : x < q := finsetLt_iff.mp (hGlt hilt) x hx q hq_last
          have hx_ins : x ∈ insert q F :=
            hU.symm ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
          rcases Finset.mem_insert.mp hx_ins with rfl | hxF
          · exact (lt_irrefl x hxq).elim
          · exact hxF
        let H : Finset ℕ+ := (G last).erase q
        have hH_ins : insert q H = G last := Finset.insert_erase hq_last
        have hHF : H ⊆ F := by
          intro x hx
          have hxq : x ≠ q := Finset.ne_of_mem_erase hx
          have hx_ins : x ∈ insert q F :=
            hU.symm ▸ Finset.mem_biUnion.mpr ⟨last, Finset.mem_univ _, Finset.mem_of_mem_erase hx⟩
          exact (Finset.mem_insert.mp hx_ins).resolve_left hxq
        have hpH_mem : insert p H ∈ schreierFamily sys β :=
          ih hβ (hp.mono hHF Set.Subset.rfl) (hq.mono hHF Set.Subset.rfl)
            (hH_ins.symm ▸ hGmem last)
        by_cases hd1 : d = 1
        · subst hd1
          have hFH : F = H := by
            apply Finset.Subset.antisymm _ hHF
            intro x hxF
            have hxq : x ≠ q := ne_of_lt (finsetLt_iff.mp hq x hxF q (by simp))
            have hxU : x ∈ Finset.univ.biUnion G := hU ▸ Finset.mem_insert_of_mem hxF
            rcases Finset.mem_biUnion.mp hxU with ⟨i, _, hxi⟩
            have hi_eq : i = last := Subsingleton.elim i last
            exact Finset.mem_erase.mpr ⟨hxq, hi_eq ▸ hxi⟩
          rw [hFH, schreierFamily_add_one]
          exact subset_schreierSucc _ hpH_mem
        · let G' : Fin d → Finset ℕ+ := fun i ↦ if i = last then insert p H else G i
          rw [schreierFamily_add_one, mem_schreierSucc_iff]
          refine Or.inr ⟨d, G', hd, ?_, ?_, ?_, ?_, ?_⟩
          · intro i
            dsimp only [G']
            split_ifs
            · exact Finset.insert_nonempty p H
            · exact hGne i
          · intro i
            dsimp only [G']
            split_ifs
            · exact hpH_mem
            · exact hGmem i
          · have h0_ne : (⟨0, hd⟩ : Fin d) ≠ last := by
              intro h0
              have hval : 0 = d - 1 := congrArg Fin.val h0
              omega
            intro a ha
            dsimp only [G'] at ha
            rw [ite_eq_right h0_ne] at ha
            exact hGlow a ha
          · intro i j hij
            dsimp only [G']
            have hi_ne : i ≠ last := by
              intro hi_eq
              rw [hi_eq] at hij
              exact absurd hij (not_lt_of_ge (Fin.mk_le_mk.mpr (by omega)))
            rw [ite_eq_right hi_ne]
            split_ifs with hj_eq
            · rw [finsetLt_iff]
              intro x hx y hy
              rcases Finset.mem_insert.mp hy with rfl | hyH
              · exact finsetLt_iff.mp hp x (hG_sub_F i hi_ne hx) y (by simp)
              · exact finsetLt_iff.mp (hGlt (hj_eq ▸ hij)) x hx y (Finset.mem_of_mem_erase hyH)
            · exact hGlt hij
          · ext x
            simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and, G']
            constructor
            · rintro (rfl | hxF)
              · exact ⟨last, by simp⟩
              · have hxq : x ≠ q := ne_of_lt (finsetLt_iff.mp hq x hxF q (by simp))
                have hxU : x ∈ Finset.univ.biUnion G := hU ▸ Finset.mem_insert_of_mem hxF
                rcases Finset.mem_biUnion.mp hxU with ⟨i, _, hxi⟩
                by_cases hi : i = last
                · refine ⟨last, ?_⟩
                  rw [ite_eq_left rfl]
                  exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxq, hi ▸ hxi⟩)
                · refine ⟨i, ?_⟩
                  rw [ite_eq_right hi]
                  exact hxi
            · rintro ⟨i, hxi⟩
              split_ifs at hxi with hi
              · rcases Finset.mem_insert.mp hxi with rfl | hxH
                · exact Or.inl rfl
                · exact Or.inr (hHF hxH)
              · exact Or.inr (hG_sub_F i hi hxi)
  | limit γ hlim ih =>
    intro F p q hp hq hins
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · simpa using singleton_mem_schreierFamily hsys hα p
    · rw [schreierFamily_limit hsys hlim hα, mem_schreierLimit_iff] at hins ⊢
      rcases hins with hemp | ⟨n, hmem_n, hlow_n⟩
      · exact ((Finset.insert_nonempty q F).ne_empty hemp).elim
      · refine Or.inr ⟨n,
          ih (sys γ n) (hsys.lt_self hlim hα n) (hsys.lt_omega_one hlim hα n) hp hq hmem_n, ?_⟩
        rw [natLeFinset_iff] at hlow_n ⊢
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | haF
        · obtain ⟨b, hbF⟩ := hFne
          exact le_trans (hlow_n b (Finset.mem_insert_of_mem hbF))
            (le_of_lt (finsetLt_iff.mp hp b hbF a (by simp)))
        · exact hlow_n a (Finset.mem_insert_of_mem haF)

/-- Last-element independence for higher-order Schreier families: whenever `FinsetLt F {p}` and
`FinsetLt F {q}`, adjoining `p` belongs to `schreierFamily sys α` (`α < ω₁`) iff adjoining `q`
does. -/
theorem insert_mem_schreierFamily_iff {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (hsys : IsFundamentalSeqSystem sys) {α : Ordinal.{0}} (hα : α < ω₁)
    {F : Finset ℕ+} {p q : ℕ+} (hp : FinsetLt F {p}) (hq : FinsetLt F {q}) :
    insert p F ∈ schreierFamily sys α ↔ insert q F ∈ schreierFamily sys α :=
  ⟨insert_mem_schreierFamily_of_finsetLt hsys hα hq hp,
    insert_mem_schreierFamily_of_finsetLt hsys hα hp hq⟩

private theorem Iic_add_one_pnat (m : ℕ+) :
    Finset.Iic (m + 1) = insert (m + 1) (Finset.Iic m) := by
  ext x
  simp only [Finset.mem_Iic, Finset.mem_insert]
  constructor
  · intro hx
    rcases eq_or_lt_of_le hx with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (PNat.lt_add_one_iff.mp hlt)
  · rintro (rfl | hx)
    · exact le_rfl
    · exact le_trans hx (le_of_lt (PNat.lt_succ_self m))

private theorem finsetLt_image_Iic_succ {j : ℕ+ → ℕ+} (hj : StrictMono j) (m : ℕ+) :
    FinsetLt ((Finset.Iic m).image j) {j (m + 1)} := by
  rw [finsetLt_iff]
  intro a ha b hb
  rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
  rw [Finset.mem_singleton.mp hb]
  exact hj (lt_of_le_of_lt (Finset.mem_Iic.mp hx) (PNat.lt_succ_self m))

/-- If `(Finset.Iic m).image j` is maximal in `schreierFamily sys α` along a strictly increasing
sequence `j : ℕ+ → ℕ+`, then `(Finset.Iic k).image j ∈ schreierFamily sys α` iff `k ≤ m`. -/
theorem initial_mem_schreierFamily_iff_le_of_isMaximal {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (hsys : IsFundamentalSeqSystem sys) {α : Ordinal.{0}} (hα : α < ω₁)
    {j : ℕ+ → ℕ+} (hj : StrictMono j) {m : ℕ+}
    (hm : IsMaximal (schreierFamily sys α) ((Finset.Iic m).image j)) (k : ℕ+) :
    (Finset.Iic k).image j ∈ schreierFamily sys α ↔ k ≤ m := by
  have hher := (isRegular_schreierFamily hsys hα).hereditary
  obtain ⟨hm_mem, hm_max⟩ := isMaximal_iff.mp hm
  constructor
  · intro hk_mem
    by_contra hnot
    push Not at hnot
    have hm1 : m + 1 ≤ k := PNat.add_one_le_iff.mpr hnot
    have hsub : insert (j (m + 1)) ((Finset.Iic m).image j) ⊆ (Finset.Iic k).image j := by
      rw [← Finset.image_insert, ← Iic_add_one_pnat]
      exact Finset.image_subset_image (Finset.Iic_subset_Iic.mpr hm1)
    have hins_mem : insert (j (m + 1)) ((Finset.Iic m).image j) ∈ schreierFamily sys α :=
      isHereditary_iff.mp hher hk_mem hsub
    exact hm_max (j (m + 1))
      (fun a ha ↦ finsetLt_iff.mp (finsetLt_image_Iic_succ hj m) a ha _ (by simp)) hins_mem
  · intro hkm
    exact isHereditary_iff.mp hher hm_mem
      (Finset.image_subset_image (Finset.Iic_subset_Iic.mpr hkm))

/-- Existence and uniqueness of maximal initial segments in higher-order Schreier families: for any
fundamental-sequence system `sys` below `ω₁`, any countable ordinal `α < ω₁`, and any strictly
increasing sequence `j : ℕ+ → ℕ+`, there exists a unique `m : ℕ+` such that
`(Finset.Iic m).image j` is maximal in `schreierFamily sys α`. -/
theorem existsUnique_isMaximal_initial_schreierFamily {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (hsys : IsFundamentalSeqSystem sys) {α : Ordinal.{0}} (hα : α < ω₁)
    {j : ℕ+ → ℕ+} (hj : StrictMono j) :
    ∃! m : ℕ+, IsMaximal (schreierFamily sys α) ((Finset.Iic m).image j) := by
  have hreg := isRegular_schreierFamily hsys hα
  have h1_mem : (Finset.Iic (1 : ℕ+)).image j ∈ schreierFamily sys α := by
    have hIic1 : Finset.Iic (1 : ℕ+) = {1} := Finset.Iic_bot
    rw [hIic1, Finset.image_singleton]
    exact singleton_mem_schreierFamily hsys hα (j 1)
  have hex_not : ∃ N : ℕ+, (Finset.Iic N).image j ∉ schreierFamily sys α := by
    by_contra hall
    push Not at hall
    let f : ℕ → ℕ+ := fun r ↦ j (Nat.succPNat r)
    have hf : StrictMono f := hj.comp Nat.succPNat_strictMono
    refine (isCompactFamily_iff_no_infinite_chain hreg.hereditary).mp hreg.compact ⟨f, hf, ?_⟩
    intro r
    rcases r with _ | r
    · simp
    · have hsub : (Finset.range (r + 1)).image f ⊆
          (Finset.Iic (Nat.succPNat r)).image j := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
        exact Finset.mem_image.mpr ⟨Nat.succPNat t,
          Finset.mem_Iic.mpr (Nat.succPNat_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))),
          rfl⟩
      exact isHereditary_iff.mp hreg.hereditary (hall (Nat.succPNat r)) hsub
  obtain ⟨N, hN_not⟩ := hex_not
  have hN_gt1 : 1 < (N : ℕ) := by
    have hpos := N.pos
    have hne : N ≠ 1 := fun h ↦ hN_not (h ▸ h1_mem)
    have hne_nat : (N : ℕ) ≠ 1 := fun h ↦ hne (PNat.eq h)
    omega
  have hex_nat : ∃ n : ℕ, 1 ≤ n ∧
      (Finset.Iic (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).image j ∉ schreierFamily sys α := by
    refine ⟨(N : ℕ) - 1, by omega, ?_⟩
    have hN_eq : (⟨(N : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = N :=
      PNat.eq (by change (N : ℕ) - 1 + 1 = (N : ℕ); omega)
    exact hN_eq ▸ hN_not
  classical
  set m_nat := Nat.find hex_nat
  have hm_spec := Nat.find_spec hex_nat
  let m : ℕ+ := ⟨m_nat, hm_spec.1⟩
  have hm_succ_eq : m + 1 = ⟨m_nat + 1, Nat.succ_pos m_nat⟩ := PNat.eq rfl
  have hm_succ_not : (Finset.Iic (m + 1)).image j ∉ schreierFamily sys α :=
    hm_succ_eq ▸ hm_spec.2
  have hm_mem : (Finset.Iic m).image j ∈ schreierFamily sys α := by
    by_cases hm1 : m_nat = 1
    · have hm_eq : m = 1 := PNat.eq hm1
      exact hm_eq ▸ h1_mem
    · have hmin := Nat.find_min hex_nat (m := m_nat - 1) (by omega)
      push Not at hmin
      have h_eq : (⟨m_nat - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = m :=
        PNat.eq (by change m_nat - 1 + 1 = m_nat; omega)
      exact h_eq ▸ hmin (by omega)
  have hm_max : IsMaximal (schreierFamily sys α) ((Finset.Iic m).image j) := by
    rw [isMaximal_iff]
    refine ⟨hm_mem, fun n hn hins ↦ hm_succ_not ?_⟩
    rw [Iic_add_one_pnat, Finset.image_insert]
    have hlt_n : FinsetLt ((Finset.Iic m).image j) {n} := by
      rw [finsetLt_iff]
      intro a ha b hb
      rw [Finset.mem_singleton.mp hb]
      exact hn a ha
    exact (insert_mem_schreierFamily_iff hsys hα (finsetLt_image_Iic_succ hj m) hlt_n).mpr hins
  refine ⟨m, hm_max, fun k hk ↦ le_antisymm ?_ ?_⟩
  · exact (initial_mem_schreierFamily_iff_le_of_isMaximal hsys hα hj hm_max k).mp
      (isMaximal_iff.mp hk).1
  · exact (initial_mem_schreierFamily_iff_le_of_isMaximal hsys hα hj hk m).mp hm_mem

/-- For `1 ≤ α < ω₁` and any strictly increasing sequence `j : ℕ+ → ℕ+`, the unique index `m : ℕ+`
making `(Finset.Iic m).image j` maximal in `schreierFamily sys α` satisfies `j 1 ≤ m`. -/
theorem apply_one_le_of_isMaximal_initial_schreierFamily {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (hsys : IsFundamentalSeqSystem sys) {α : Ordinal.{0}} (h1 : 1 ≤ α) (hα : α < ω₁)
    {j : ℕ+ → ℕ+} (hj : StrictMono j) {m : ℕ+}
    (hm : IsMaximal (schreierFamily sys α) ((Finset.Iic m).image j)) :
    j 1 ≤ m := by
  rw [← initial_mem_schreierFamily_iff_le_of_isMaximal hsys hα hj hm (j 1)]
  apply schreierOne_subset_schreierFamily hsys h1 hα
  rw [mem_schreierOne_iff]
  refine Or.inr fun a ha ↦ ?_
  have hcard : ((Finset.Iic (j 1)).image j).card = (j 1 : ℕ) := by
    rw [Finset.card_image_of_injective _ hj.injective]
    change (Finset.Icc 1 (j 1)).card = (j 1 : ℕ)
    rw [PNat.card_Icc]
    simp
  rw [hcard]
  rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
  exact hj.monotone bot_le

end BasicProperties

/-! ### Existence and construction of a nested fundamental-sequence system -/

section NestedExistence

private theorem exists_strictMono_iSup_eq_of_isSuccLimit {α : Ordinal.{0}}
    (hlim : Order.IsSuccLimit α) (hα : α < ω₁) :
    ∃ γ : ℕ+ → Ordinal.{0}, StrictMono γ ∧ (∀ n, γ n < α) ∧ ⨆ n, γ n = α := by
  have hcof : α.cof.ord = ω := by
    rw [Ordinal.cof_eq_aleph0_of_isSuccLimit hlim hα, Cardinal.ord_aleph0]
  obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq hcof
  let γ : ℕ+ → Ordinal.{0} := fun n ↦ (f ⟨(n : ℕ), Ordinal.natCast_lt_omega0 (n : ℕ)⟩).val
  refine ⟨γ, ?_, fun _ ↦ (f _).property, le_antisymm ?_ ?_⟩
  · intro m n hmn
    exact hf.strictMono (Subtype.mk_lt_mk.mpr (Nat.cast_lt.mpr hmn))
  · exact Ordinal.iSup_le fun _ ↦ (f _).property.le
  · rw [← hf.iSup_eq Ordinal.one_lt_omega0]
    refine Ordinal.iSup_le fun i ↦ ?_
    obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp i.property
    let n : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
    have hi_le : i ≤ ⟨(n : ℕ), Ordinal.natCast_lt_omega0 (n : ℕ)⟩ :=
      Subtype.mk_le_mk.mpr (by rw [hm]; exact Nat.cast_le.mpr (Nat.le_succ m))
    exact (Subtype.coe_le_coe.mpr (hf.strictMono.monotone hi_le)).trans (Ordinal.le_iSup γ n)

private noncomputable def nestedBetaSeq (sysAux : Ordinal.{0} → ℕ+ → Ordinal.{0})
    (γ : ℕ+ → Ordinal.{0}) : ℕ+ → Ordinal.{0} :=
  fun n ↦ PNat.recOn n (γ 1) fun m βm ↦
    let ηm := max (βm + 1) (γ (m + 1))
    by
      classical
      exact if hex : ∃ k : ℕ, schreierFamily sysAux βm ⊆ schreierFamily sysAux (ηm + k) then
        ηm + (Classical.choose hex : ℕ)
      else
        ηm

private theorem nestedBetaSeq_one (sysAux : Ordinal.{0} → ℕ+ → Ordinal.{0})
    (γ : ℕ+ → Ordinal.{0}) :
    nestedBetaSeq sysAux γ 1 = γ 1 :=
  rfl

private theorem nestedBetaSeq_succ (sysAux : Ordinal.{0} → ℕ+ → Ordinal.{0})
    (γ : ℕ+ → Ordinal.{0}) (m : ℕ+) :
    nestedBetaSeq sysAux γ (m + 1) =
      let ηm := max (nestedBetaSeq sysAux γ m + 1) (γ (m + 1))
      by
        classical
        exact if hex : ∃ k : ℕ,
            schreierFamily sysAux (nestedBetaSeq sysAux γ m) ⊆ schreierFamily sysAux (ηm + k) then
          ηm + (Classical.choose hex : ℕ)
        else
          ηm :=
  PNat.recOn_succ m _ _

private noncomputable def nestedSysStep (κ : Ordinal.{0})
    (rec : ∀ μ < κ, ℕ+ → Ordinal.{0}) : ℕ+ → Ordinal.{0} := by
  classical
  exact if h : Order.IsSuccLimit κ ∧ κ < ω₁ then
    let sysAux : Ordinal.{0} → ℕ+ → Ordinal.{0} :=
      fun μ ↦ if hμ : μ < κ then rec μ hμ else fun _ ↦ 0
    let γ := Classical.choose (exists_strictMono_iSup_eq_of_isSuccLimit h.1 h.2)
    fun n ↦ nestedBetaSeq sysAux γ n + 1
  else
    fun _ ↦ 0

/-- Canonical nested fundamental-sequence system below `ω₁` constructed by transfinite recursion
so that $\mathcal{S}_\xi \subseteq \mathcal{S}_{\eta + k}$ holds for some $k \in \mathbb{N}$
whenever $\xi < \eta < \omega_1$. -/
noncomputable def nestedFundamentalSeqSystem : Ordinal.{0} → ℕ+ → Ordinal.{0} :=
  Ordinal.lt_wf.fix nestedSysStep

private theorem nestedFundamentalSeqSystem_eq (κ : Ordinal.{0}) :
    nestedFundamentalSeqSystem κ = nestedSysStep κ (fun μ _ ↦ nestedFundamentalSeqSystem μ) :=
  WellFounded.fix_eq Ordinal.lt_wf nestedSysStep κ

private theorem nestedFundamentalSeqSystem_stage (γ : Ordinal.{0}) (hγ : γ < ω₁) :
    (∀ ⦃α : Ordinal.{0}⦄, Order.IsSuccLimit α → α ≤ γ →
      StrictMono (nestedFundamentalSeqSystem α) ∧
      (∀ n, nestedFundamentalSeqSystem α n < α) ∧
      (∀ n, ∃ β, nestedFundamentalSeqSystem α n = β + 1) ∧
      (⨆ n, nestedFundamentalSeqSystem α n = α) ∧
      (∀ n : ℕ+,
        schreierFamily nestedFundamentalSeqSystem (Ordinal.pred (nestedFundamentalSeqSystem α n)) ⊆
          schreierFamily nestedFundamentalSeqSystem
            (Ordinal.pred (nestedFundamentalSeqSystem α (n + 1))))) ∧
    (∀ ⦃ξ η : Ordinal.{0}⦄, ξ < η → η ≤ γ →
      ∃ k : ℕ, schreierFamily nestedFundamentalSeqSystem ξ ⊆
        schreierIter (schreierFamily nestedFundamentalSeqSystem η) k) := by
  let sys := nestedFundamentalSeqSystem
  induction γ using Ordinal.limitRecOn with
  | zero =>
    refine ⟨fun α hlim hle ↦ ?_, fun _ _ hξη hη ↦ ?_⟩
    · rw [nonpos_iff_eq_zero.mp hle] at hlim
      exact (Order.not_isSuccLimit_bot hlim).elim
    · exact (not_lt_zero (lt_of_lt_of_le hξη hη)).elim
  | add_one δ ih =>
    have hδ : δ < ω₁ := (lt_add_one δ).trans hγ
    obtain ⟨ih_seq, ih_sub⟩ := ih hδ
    refine ⟨fun α hlim hle ↦ ?_, fun ξ η hξη hη ↦ ?_⟩
    · rcases lt_or_eq_of_le hle with hlt | rfl
      · exact ih_seq hlim (Order.lt_add_one_iff.mp hlt)
      · exact (Order.not_isSuccLimit_add_one δ hlim).elim
    · rcases lt_or_eq_of_le hη with hlt_η | rfl
      · exact ih_sub hξη (Order.lt_add_one_iff.mp hlt_η)
      · have hξ_le : ξ ≤ δ := Order.lt_add_one_iff.mp hξη
        rcases lt_or_eq_of_le hξ_le with hξ_lt | rfl
        · obtain ⟨k, hk⟩ := ih_sub hξ_lt le_rfl
          exact ⟨k, hk.trans (schreierIter_mono (schreierFamily_subset_add_one sys δ) k)⟩
        · exact ⟨0, schreierFamily_subset_add_one sys ξ⟩
  | limit κ hlim ih =>
    have h_below_seq : ∀ ⦃α : Ordinal.{0}⦄, Order.IsSuccLimit α → α < κ →
        StrictMono (sys α) ∧ (∀ n, sys α n < α) ∧ (∀ n, ∃ β, sys α n = β + 1) ∧
          (⨆ n, sys α n = α) ∧
          (∀ n : ℕ+, schreierFamily sys (Ordinal.pred (sys α n)) ⊆
            schreierFamily sys (Ordinal.pred (sys α (n + 1)))) :=
      fun α hlimα hακ ↦ (ih α hακ (hακ.trans hγ)).1 hlimα le_rfl
    have h_below_sub : ∀ ⦃ξ η : Ordinal.{0}⦄, ξ < η → η < κ →
        ∃ k : ℕ, schreierFamily sys ξ ⊆ schreierFamily sys (η + k) := by
      intro ξ η hξη hηκ
      obtain ⟨k, hk⟩ := (ih η hηκ (hηκ.trans hγ)).2 hξη le_rfl
      exact ⟨k, by rwa [schreierFamily_add_nat]⟩
    classical
    let sysAux : Ordinal.{0} → ℕ+ → Ordinal.{0} :=
      fun μ ↦ if μ < κ then sys μ else fun _ ↦ 0
    have hcongr : ∀ ⦃ζ : Ordinal.{0}⦄, ζ < κ → schreierFamily sysAux ζ = schreierFamily sys ζ := by
      intro ζ hζ
      refine schreierFamily_congr fun μ _ hμζ ↦ ?_
      exact ite_eq_left (lt_of_le_of_lt hμζ hζ)
    set γseq := Classical.choose (exists_strictMono_iSup_eq_of_isSuccLimit hlim hγ)
    obtain ⟨_, hγ_lt, hγ_sup⟩ := Classical.choose_spec
      (exists_strictMono_iSup_eq_of_isSuccLimit hlim hγ)
    let β := nestedBetaSeq sysAux γseq
    have hsys_κ : sys κ = fun n ↦ β n + 1 := by
      change nestedFundamentalSeqSystem κ = _
      rw [nestedFundamentalSeqSystem_eq κ]
      unfold nestedSysStep
      rw [dite_eq_left ⟨hlim, hγ⟩]
      ext n
      dsimp only [β]
      congr 2
    have hβ_rec : ∀ m : ℕ+, β m < κ →
        β (m + 1) < κ ∧ γseq (m + 1) ≤ β (m + 1) ∧ β m < β (m + 1) ∧
          schreierFamily sys (β m) ⊆ schreierFamily sys (β (m + 1)) := by
      intro m hβm_lt
      set ηm := max (β m + 1) (γseq (m + 1))
      have hηm_lt : ηm < κ := max_lt (hlim.add_one_lt hβm_lt) (hγ_lt (m + 1))
      have hβ_lt_η : β m < ηm := lt_of_lt_of_le (lt_add_one (β m)) (le_max_left _ _)
      have hex : ∃ k : ℕ, schreierFamily sysAux (β m) ⊆ schreierFamily sysAux (ηm + k) := by
        obtain ⟨k, hk⟩ := h_below_sub hβ_lt_η hηm_lt
        refine ⟨k, ?_⟩
        rw [hcongr hβm_lt, hcongr (hlim.add_natCast_lt hηm_lt k)]
        exact hk
      have hstep : β (m + 1) = ηm + (Classical.choose hex : ℕ) := by
        change nestedBetaSeq sysAux γseq (m + 1) = _
        rw [nestedBetaSeq_succ]
        exact dite_eq_left hex
      have hsucc_lt : β (m + 1) < κ := hstep ▸ hlim.add_natCast_lt hηm_lt _
      have hspec : schreierFamily sysAux (β m) ⊆ schreierFamily sysAux (β (m + 1)) :=
        hstep.symm ▸ Classical.choose_spec hex
      rw [hcongr hβm_lt, hcongr hsucc_lt] at hspec
      refine ⟨hsucc_lt, ?_, ?_, hspec⟩
      · rw [hstep]
        exact (le_max_right _ _).trans le_self_add
      · rw [hstep]
        exact lt_of_lt_of_le hβ_lt_η le_self_add
    have hβ_lt_ge : ∀ n : ℕ+, β n < κ ∧ γseq n ≤ β n := by
      intro n
      induction n using PNat.recOn with
      | one =>
        change nestedBetaSeq sysAux γseq 1 < κ ∧ γseq 1 ≤ nestedBetaSeq sysAux γseq 1
        rw [nestedBetaSeq_one]
        exact ⟨hγ_lt 1, le_rfl⟩
      | succ m ihm =>
        exact ⟨(hβ_rec m ihm.1).1, (hβ_rec m ihm.1).2.1⟩
    have hκ_props : StrictMono (sys κ) ∧ (∀ n, sys κ n < κ) ∧ (∀ n, ∃ β', sys κ n = β' + 1) ∧
        (⨆ n, sys κ n = κ) ∧
        (∀ n : ℕ+, schreierFamily sys (Ordinal.pred (sys κ n)) ⊆
          schreierFamily sys (Ordinal.pred (sys κ (n + 1)))) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have hmono_nat : StrictMono (fun k : ℕ ↦ sys κ (Nat.succPNat k)) :=
          strictMono_nat_of_lt_succ fun k ↦ by
            have hsucc : Nat.succPNat (k + 1) = Nat.succPNat k + 1 := rfl
            rw [hsucc, hsys_κ]
            exact Order.lt_add_one_iff.mpr
              (Order.add_one_le_iff.mpr (hβ_rec _ (hβ_lt_ge _).1).2.2.1)
        intro a b hab
        simpa using hmono_nat (PNat.natPred_lt_natPred.mpr hab)
      · intro n
        rw [hsys_κ]
        exact hlim.add_one_lt (hβ_lt_ge n).1
      · intro n
        exact ⟨β n, congrFun hsys_κ n⟩
      · apply le_antisymm
        · exact Ordinal.iSup_le fun n ↦ (by rw [hsys_κ]; exact (hlim.add_one_lt (hβ_lt_ge n).1).le)
        · calc
            κ = ⨆ n, γseq n := hγ_sup.symm
            _ ≤ ⨆ m, sys κ m := Ordinal.iSup_le fun n ↦ by
              calc
                γseq n ≤ β n := (hβ_lt_ge n).2
                _ ≤ β n + 1 := le_self_add
                _ = sys κ n := (congrFun hsys_κ n).symm
                _ ≤ ⨆ m, sys κ m := Ordinal.le_iSup (sys κ) n
      · intro n
        rw [hsys_κ, Ordinal.pred_add_one, Ordinal.pred_add_one]
        exact (hβ_rec n (hβ_lt_ge n).1).2.2.2
    have hall_seq : ∀ ⦃α : Ordinal.{0}⦄, Order.IsSuccLimit α → α ≤ κ →
        StrictMono (sys α) ∧ (∀ n, sys α n < α) ∧ (∀ n, ∃ β', sys α n = β' + 1) ∧
          (⨆ n, sys α n = α) ∧
          (∀ n : ℕ+, schreierFamily sys (Ordinal.pred (sys α n)) ⊆
            schreierFamily sys (Ordinal.pred (sys α (n + 1)))) := by
      intro α hlimα hακ
      rcases lt_or_eq_of_le hακ with hlt | h_eq
      · exact h_below_seq hlimα hlt
      · subst α
        exact hκ_props
    refine ⟨hall_seq, fun ξ η hξη hηκ ↦ ?_⟩
    rcases lt_or_eq_of_le hηκ with hη_lt | hη_eq
    · exact (ih η hη_lt (hη_lt.trans hγ)).2 hξη le_rfl
    · subst η
      have hξ_sup : ξ < ⨆ n, sys κ n := hκ_props.2.2.2.1.symm ▸ hξη
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hξ_sup
      have hn_lt : sys κ n < κ := hκ_props.2.1 n
      obtain ⟨m, hm⟩ := (ih (sys κ n) hn_lt (hn_lt.trans hγ)).2 hn le_rfl
      have hup_r : ∀ r : ℕ+, isFundSeqUpTo sys (sys κ r) := fun r _ hlimα hle ↦ by
        have h := hall_seq hlimα (hle.trans (hκ_props.2.1 r).le)
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      have hstep2 : schreierFamily sys (sys κ n) ⊆
          schreierIter (schreierFamily sys κ) (n : ℕ) := by
        rw [schreierFamily_limit_of_lt sys hlim hκ_props.2.1]
        exact subset_schreierIter_of_schreierLimit
          (fun r ↦ (isRegular_of_isFundSeqUpTo (hup_r r)).hereditary)
          (fun r _ hS h1S ↦ eq_singleton_one_of_isFundSeqUpTo (hup_r r) hS h1S)
          (fun a ↦ singleton_mem_of_isFundSeqUpTo (hup_r 1) a) n
      refine ⟨(n : ℕ) + m, ?_⟩
      rw [schreierIter_add]
      exact hm.trans (schreierIter_mono hstep2 m)

/-- The canonically constructed `nestedFundamentalSeqSystem` is a nested fundamental-sequence
system below `ω₁`. -/
theorem isNestedFundamentalSeqSystem_nestedFundamentalSeqSystem :
    IsNestedFundamentalSeqSystem nestedFundamentalSeqSystem := by
  refine ⟨fun α hlim hα ↦ ?_, fun α hlim hα n ↦ ?_⟩
  · have h := (nestedFundamentalSeqSystem_stage α hα).1 hlim le_rfl
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · exact ((nestedFundamentalSeqSystem_stage α hα).1 hlim le_rfl).2.2.2.2 n

/-- Quantitative almost-monotonicity for `nestedFundamentalSeqSystem`: whenever `ξ < η < ω₁`,
there exists `k : ℕ` such that
`schreierFamily nestedFundamentalSeqSystem ξ ⊆ schreierFamily nestedFundamentalSeqSystem (η + k)`.
-/
theorem exists_subset_schreierFamily_add_nat_nestedFundamentalSeqSystem
    {ξ η : Ordinal.{0}} (hξη : ξ < η) (hη : η < ω₁) :
    ∃ k : ℕ, schreierFamily nestedFundamentalSeqSystem ξ ⊆
      schreierFamily nestedFundamentalSeqSystem (η + k) := by
  obtain ⟨k, hk⟩ := (nestedFundamentalSeqSystem_stage η hη).2 hξη le_rfl
  exact ⟨k, by rwa [schreierFamily_add_nat]⟩

/-- Existence of a nested fundamental-sequence system below `ω₁` whose associated higher-order
Schreier families satisfy $\mathcal{S}_\xi \subseteq \mathcal{S}_{\eta + k}$ for some
$k \in \mathbb{N}$ whenever $\xi < \eta < \omega_1$. -/
theorem exists_isNestedFundamentalSeqSystem :
    ∃ sys : Ordinal.{0} → ℕ+ → Ordinal.{0}, IsNestedFundamentalSeqSystem sys ∧
      ∀ ⦃ξ η : Ordinal.{0}⦄, ξ < η → η < ω₁ →
        ∃ k : ℕ, schreierFamily sys ξ ⊆ schreierFamily sys (η + k) :=
  ⟨nestedFundamentalSeqSystem, isNestedFundamentalSeqSystem_nestedFundamentalSeqSystem,
    fun _ _ hξη hη ↦ exists_subset_schreierFamily_add_nat_nestedFundamentalSeqSystem hξη hη⟩

/-! ### Transfinite benchmark checks at $\omega$ -/

/-- Positive benchmark check at the infinite countable limit ordinal `ω`: for any
fundamental-sequence system `sys` below `ω₁`, `{2, 3} ∈ schreierFamily sys ω`. -/
theorem pair_two_three_mem_schreierFamily_omega0 {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (hsys : IsFundamentalSeqSystem sys) :
    ({2, 3} : Finset ℕ+) ∈ schreierFamily sys ω :=
  schreierOne_subset_schreierFamily hsys Ordinal.one_lt_omega0.le Ordinal.omega0_lt_omega_one
    pair_two_three_mem_schreierOne

/-- Negative benchmark check at the infinite countable limit ordinal `ω`: for any
fundamental-sequence system `sys` below `ω₁`, `{1, 2} ∉ schreierFamily sys ω`. -/
theorem pair_one_two_notMem_schreierFamily_omega0 {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (hsys : IsFundamentalSeqSystem sys) :
    ({1, 2} : Finset ℕ+) ∉ schreierFamily sys ω := by
  intro h
  have h1 : ({1, 2} : Finset ℕ+) = {1} :=
    eq_singleton_one_of_one_mem_schreierFamily hsys Ordinal.omega0_lt_omega_one h (by simp)
  have h2 : (2 : ℕ+) ∈ ({1} : Finset ℕ+) := h1 ▸ (by simp)
  exact absurd (Finset.mem_singleton.mp h2) (by decide)

end NestedExistence

end PaperLib.CombinatorialTsirelson
