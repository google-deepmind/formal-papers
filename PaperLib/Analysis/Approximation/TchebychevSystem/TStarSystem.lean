/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.TchebychevSystem.Basic
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Analysis.Approximation.TchebychevSystem.KarlinStudden
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Admissible Sequences and $T^*$-Systems on Compact Intervals

$\varepsilon$-separated finite subsets of $[a, b]$, $(K, \varepsilon)$-admissible node sequences,
$T^*_{K,\varepsilon}$-systems on $[a, b]$, monotonicity and positive scaling invariance, the
$T^*$-system majorization and exact support-interpolation theorem, and concrete witnesses.

## Main declarations

* `Real.IsEpsSeparated`, `Real.IsAdmissibleWitness`, `Real.IsAdmissibleSequence`
  (`_def`, `_iff`, `.mono`, `.subset`, `.mem_Ioo`, `.odd_singletonIdx`).
* `Real.IsTStarSystemOn` (`_def`, `_iff`, `.mono_K`, `.smul_pos`).
* `Real.IsTStarSystemOn.exists_ge_eq_on`: majorization and support interpolation on $[a, b]$.
* `Real.exists_ge_of_isTchebychevSystemOn_empty`, `Real.isTStarSystemOn_monomial_quartic`.
-/

public section

open Filter Function Set Topology
open scoped BigOperators Matrix

namespace Real

/-! ### 1. Separated Sets and Admissible Sequences -/

section Admissible

/-- A finite subset `T' : Finset ℝ` is **`ε`-separated on `[a, b]`** if every `t ∈ T'` lies in
`[a + ε, b - ε]` and every pair of distinct points `s, t ∈ T'` satisfies `ε ≤ |s - t|`. -/
def IsEpsSeparated (T' : Finset ℝ) (a b ε : ℝ) : Prop :=
  (∀ t ∈ T', a + ε ≤ t ∧ t ≤ b - ε) ∧ ∀ s ∈ T', ∀ t ∈ T', s ≠ t → ε ≤ |s - t|

/-- Definitional characterization of `Real.IsEpsSeparated`. -/
theorem isEpsSeparated_def (T' : Finset ℝ) (a b ε : ℝ) : IsEpsSeparated T' a b ε ↔
    (∀ t ∈ T', a + ε ≤ t ∧ t ≤ b - ε) ∧ ∀ s ∈ T', ∀ t ∈ T', s ≠ t → ε ≤ |s - t| := Iff.rfl

/-- Simplification equivalence for `Real.IsEpsSeparated`. -/
@[simp, grind =]
theorem isEpsSeparated_iff {T' : Finset ℝ} {a b ε : ℝ} : IsEpsSeparated T' a b ε ↔
    (∀ t ∈ T', a + ε ≤ t ∧ t ≤ b - ε) ∧ ∀ s ∈ T', ∀ t ∈ T', s ≠ t → ε ≤ |s - t| := Iff.rfl

/-- Monotonicity of `Real.IsEpsSeparated` in the separation radius `ε`. -/
theorem IsEpsSeparated.mono {T' : Finset ℝ} {a b ε₁ ε₂ : ℝ}
    (h : IsEpsSeparated T' a b ε₂) (hε : ε₁ ≤ ε₂) : IsEpsSeparated T' a b ε₁ :=
  ⟨fun t ht ↦ ⟨by linarith [(h.1 t ht).1], by linarith [(h.1 t ht).2]⟩,
    fun s hs t ht hne ↦ hε.trans (h.2 s hs t ht hne)⟩

/-- Passing to a subset preserves `Real.IsEpsSeparated`. -/
theorem IsEpsSeparated.subset {T' S' : Finset ℝ} {a b ε : ℝ}
    (h : IsEpsSeparated S' a b ε) (hTS : T' ⊆ S') : IsEpsSeparated T' a b ε :=
  ⟨fun t ht ↦ h.1 t (hTS ht), fun s hs t ht hne ↦ h.2 s (hTS hs) t (hTS ht) hne⟩

/-- Every element of an `ε`-separated set on `[a, b]` with `0 < ε` lies in `(a, b)`. -/
theorem IsEpsSeparated.mem_Ioo {T' : Finset ℝ} {a b ε : ℝ}
    (h : IsEpsSeparated T' a b ε) (hε : 0 < ε) {t : ℝ} (ht : t ∈ T') : t ∈ Set.Ioo a b :=
  ⟨by linarith [(h.1 t ht).1], by linarith [(h.1 t ht).2]⟩

/-- Witness predicate stating that `(T', l, t₀, lam)` certifies `(K, ε)`-admissibility of the
node sequence `τ : ℕ → Fin (M + 1) → ℝ` on `[a, b]`. -/
def IsAdmissibleWitness (K M : ℕ) (a b ε : ℝ) (τ : ℕ → Fin (M + 1) → ℝ) (T' : Finset ℝ)
    (l : Fin (M + 1)) (t₀ : ℝ) (lam : Fin (M + 1) → ℝ) : Prop :=
  (∀ n, τ n 0 = a ∧ τ n ⟨M, Nat.lt_succ_self M⟩ = b ∧ StrictMono (τ n)) ∧
    IsEpsSeparated T' a b ε ∧ T'.card ≤ K ∧ 0 < l.val ∧ l.val < M ∧ t₀ ∈ Set.Icc a b ∧
    t₀ ∉ T' ∧ (∀ k : Fin (M + 1), 0 < k.val → k.val < M → k ≠ l → lam k ∈ T') ∧
    Tendsto (fun n ↦ τ n l) atTop (𝓝 t₀) ∧ (∀ k : Fin (M + 1), 0 < k.val → k.val < M → k ≠ l →
      Tendsto (fun n ↦ τ n k) atTop (𝓝 (lam k))) ∧ (∀ t ∈ T', ∃ m : ℕ, 0 < m ∧
      (Finset.univ.filter fun k : Fin (M + 1) ↦ 0 < k.val ∧ k.val < M ∧ k ≠ l ∧ lam k = t).card =
        2 * m)

/-- Definitional characterization of `Real.IsAdmissibleWitness`. -/
theorem isAdmissibleWitness_def (K M : ℕ) (a b ε : ℝ) (τ : ℕ → Fin (M + 1) → ℝ) (T' : Finset ℝ)
    (l : Fin (M + 1)) (t₀ : ℝ) (lam : Fin (M + 1) → ℝ) :
    IsAdmissibleWitness K M a b ε τ T' l t₀ lam ↔
      (∀ n, τ n 0 = a ∧ τ n ⟨M, Nat.lt_succ_self M⟩ = b ∧ StrictMono (τ n)) ∧
        IsEpsSeparated T' a b ε ∧ T'.card ≤ K ∧ 0 < l.val ∧ l.val < M ∧ t₀ ∈ Set.Icc a b ∧
        t₀ ∉ T' ∧ (∀ k : Fin (M + 1), 0 < k.val → k.val < M → k ≠ l → lam k ∈ T') ∧
        Tendsto (fun n ↦ τ n l) atTop (𝓝 t₀) ∧ (∀ k : Fin (M + 1), 0 < k.val → k.val < M → k ≠ l →
          Tendsto (fun n ↦ τ n k) atTop (𝓝 (lam k))) ∧ (∀ t ∈ T', ∃ m : ℕ, 0 < m ∧
          (Finset.univ.filter fun k : Fin (M + 1) ↦
            0 < k.val ∧ k.val < M ∧ k ≠ l ∧ lam k = t).card = 2 * m) := Iff.rfl

/-- Simplification equivalence for `Real.IsAdmissibleWitness`. -/
@[simp, grind =]
theorem isAdmissibleWitness_iff {K M : ℕ} {a b ε : ℝ} {τ : ℕ → Fin (M + 1) → ℝ}
    {T' : Finset ℝ} {l : Fin (M + 1)} {t₀ : ℝ} {lam : Fin (M + 1) → ℝ} :
    IsAdmissibleWitness K M a b ε τ T' l t₀ lam ↔
      (∀ n, τ n 0 = a ∧ τ n ⟨M, Nat.lt_succ_self M⟩ = b ∧ StrictMono (τ n)) ∧
        IsEpsSeparated T' a b ε ∧ T'.card ≤ K ∧ 0 < l.val ∧ l.val < M ∧ t₀ ∈ Set.Icc a b ∧
        t₀ ∉ T' ∧ (∀ k : Fin (M + 1), 0 < k.val → k.val < M → k ≠ l → lam k ∈ T') ∧
        Tendsto (fun n ↦ τ n l) atTop (𝓝 t₀) ∧ (∀ k : Fin (M + 1), 0 < k.val → k.val < M → k ≠ l →
          Tendsto (fun n ↦ τ n k) atTop (𝓝 (lam k))) ∧ (∀ t ∈ T', ∃ m : ℕ, 0 < m ∧
          (Finset.univ.filter fun k : Fin (M + 1) ↦
            0 < k.val ∧ k.val < M ∧ k ≠ l ∧ lam k = t).card = 2 * m) := Iff.rfl

/-- A node sequence `τ : ℕ → Fin (M + 1) → ℝ` is **`(K, ε)`-admissible on `[a, b]`** if there
exists an admissible witness tuple `(T', l, t₀, lam)`. -/
def IsAdmissibleSequence (K M : ℕ) (a b ε : ℝ) (τ : ℕ → Fin (M + 1) → ℝ) : Prop :=
  ∃ T' l t₀ lam, IsAdmissibleWitness K M a b ε τ T' l t₀ lam

/-- Definitional characterization of `Real.IsAdmissibleSequence`. -/
theorem isAdmissibleSequence_def (K M : ℕ) (a b ε : ℝ) (τ : ℕ → Fin (M + 1) → ℝ) :
    IsAdmissibleSequence K M a b ε τ ↔
      ∃ T' l t₀ lam, IsAdmissibleWitness K M a b ε τ T' l t₀ lam := Iff.rfl

/-- Simplification equivalence for `Real.IsAdmissibleSequence`. -/
@[simp, grind =]
theorem isAdmissibleSequence_iff {K M : ℕ} {a b ε : ℝ} {τ : ℕ → Fin (M + 1) → ℝ} :
    IsAdmissibleSequence K M a b ε τ ↔
      ∃ T' l t₀ lam, IsAdmissibleWitness K M a b ε τ T' l t₀ lam := Iff.rfl

private lemma card_filter_pos_lt {M : ℕ} (b : ℕ) (hb : b ≤ M) :
    (Finset.univ.filter fun k : Fin M ↦ 0 < k.val ∧ k.val < b).card = b - 1 := by
  have hbij : (Finset.univ.filter fun k : Fin M ↦ 0 < k.val ∧
    k.val < b).card = (Finset.Ioo 0 b).card :=
    Finset.card_bij (fun k _ ↦ k.val) (fun _ hk ↦ Finset.mem_Ioo.mpr (Finset.mem_filter.mp hk).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun n hn ↦ let ⟨h0, hnb⟩ := Finset.mem_Ioo.mp hn
      ⟨⟨n, hnb.trans_le hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hnb⟩, rfl⟩
  rw [hbij, Nat.card_Ioo]; omega

/-- In any `(K, ε)`-admissible witness `(T', l, t₀, lam)`, the singleton index `l` is odd. -/
theorem IsAdmissibleWitness.odd_singletonIdx {K M : ℕ} {a b ε : ℝ}
    {τ : ℕ → Fin (M + 1) → ℝ} {T' : Finset ℝ} {l : Fin (M + 1)} {t₀ : ℝ}
    {lam : Fin (M + 1) → ℝ} (h : IsAdmissibleWitness K M a b ε τ T' l t₀ lam) : Odd l.val := by
  classical
  rcases h with ⟨hτ, _, _, hl0, hlM, _, ht₀T, hlam_mem, ht₀_lim, hlam_lim, hmult⟩
  let fiber : ℝ → Finset (Fin (M + 1)) := fun t ↦
    Finset.univ.filter fun k : Fin (M + 1) ↦ 0 < k.val ∧ k.val < M ∧ k ≠ l ∧ lam k = t
  have hord : ∀ k : Fin (M + 1), 0 < k.val → k.val < M → k ≠ l → (k.val < l.val ↔ lam k < t₀) :=
    fun k hk0 hkM hkl ↦ ⟨fun hlt ↦ lt_of_le_of_ne (le_of_tendsto_of_tendsto (hlam_lim k hk0 hkM hkl)
      ht₀_lim (Eventually.of_forall fun n ↦ ((hτ n).2.2 hlt).le))
      fun heq ↦ ht₀T (heq ▸ hlam_mem k hk0 hkM hkl), fun hlam_lt ↦ by
        by_contra hge; push Not at hge
        have hle := le_of_tendsto_of_tendsto ht₀_lim (hlam_lim k hk0 hkM hkl)
          (Eventually.of_forall fun n ↦ ((hτ n).2.2 (lt_of_le_of_ne hge (Ne.symm hkl))).le)
        linarith⟩
  have hL_eq : (Finset.univ.filter fun k : Fin (M + 1) ↦ 0 < k.val ∧ k.val < l.val) =
      (T'.filter (· < t₀)).biUnion fiber := by
    ext k; simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun ⟨hk0, hkl⟩ ↦ ⟨lam k, ⟨hlam_mem k hk0 (hkl.trans hlM) (Fin.ne_of_lt hkl),
      (hord k hk0 (hkl.trans hlM) (Fin.ne_of_lt hkl)).mp hkl⟩,
      hk0, hkl.trans hlM, Fin.ne_of_lt hkl, rfl⟩,
      fun ⟨_, ⟨_, htt₀⟩, hk0, hkM, hne, rfl⟩ ↦ ⟨hk0, (hord k hk0 hkM hne).mpr htt₀⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(T'.filter (· < t₀)) : Set ℝ) fiber := fun _ _ _ _ hst ↦
    Finset.disjoint_left.mpr fun _ hks hkt ↦ by
      simp only [fiber, Finset.mem_filter] at hks hkt
      exact hst (hks.2.2.2.2.symm.trans hkt.2.2.2.2)
  have heven : Even (l.val - 1) := by
    rw [← card_filter_pos_lt (M := M + 1) l.val (by omega), hL_eq, Finset.card_biUnion hdisj]
    choose m hm using hmult
    refine ⟨∑ t ∈ T'.filter (· < t₀), if ht : t ∈ T' then m t ht else 0, ?_⟩
    rw [← two_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htT : t ∈ T' := (Finset.mem_filter.mp ht).1
    simp only [htT, ↓reduceDIte, fiber, (hm t htT).2]
  obtain ⟨r, hr⟩ := heven; exact ⟨r, by omega⟩

/-- Every `(K, ε)`-admissible sequence admits an admissible witness with odd singleton index. -/
theorem IsAdmissibleSequence.odd_singletonIdx {K M : ℕ} {a b ε : ℝ}
    {τ : ℕ → Fin (M + 1) → ℝ} (h : IsAdmissibleSequence K M a b ε τ) :
    ∃ T' l t₀ lam, IsAdmissibleWitness K M a b ε τ T' l t₀ lam ∧ Odd l.val :=
  let ⟨T', l, t₀, lam, hw⟩ := h; ⟨T', l, t₀, lam, hw, hw.odd_singletonIdx⟩

end Admissible

/-! ### 2. $T^*_{K,\varepsilon}$-Systems and Invariance Properties -/

section TStarDef

/-- A pair `(F', φ)` forms a **`T^*_{K,ε}`-system on `[a, b]`** if for every `(K, ε)`-admissible
sequence `τ` with witness `(T', l, t₀, lam)`, the collocation determinants of
`B_n = (cons F' φ m (τ n j))_{j, m}` are eventually strictly positive, every `(l, m)`-minor of
`B_n` tends to `0`, and every `(l, m)`-minor is `O(minor_{l, m'}(B_n))` whenever the
`(l, m')`-minor is eventually nonzero. -/
def IsTStarSystemOn (K M : ℕ) (a b ε : ℝ) (F' : ℝ → ℝ) (φ : Fin M → ℝ → ℝ) : Prop :=
  ∀ τ T' (l : Fin (M + 1)) t₀ lam, IsAdmissibleWitness K M a b ε τ T' l t₀ lam →
    (∀ᶠ n in atTop, 0 < (Matrix.of fun (j m : Fin (M + 1)) ↦
      (Fin.cons F' φ : Fin (M + 1) → ℝ → ℝ) m (τ n j)).det) ∧
    (∀ m : Fin (M + 1), Tendsto (fun n ↦ ((Matrix.of fun (j k : Fin (M + 1)) ↦
      (Fin.cons F' φ : Fin (M + 1) → ℝ → ℝ) k (τ n j)).submatrix
      l.succAbove m.succAbove).det) atTop (𝓝 0)) ∧
    ∀ m m' : Fin (M + 1), (∀ᶠ n in atTop, ((Matrix.of fun (j k : Fin (M + 1)) ↦
      (Fin.cons F' φ : Fin (M + 1) → ℝ → ℝ) k (τ n j)).submatrix
      l.succAbove m'.succAbove).det ≠ 0) →
      (fun n ↦ ((Matrix.of fun (j k : Fin (M + 1)) ↦ (Fin.cons F' φ : Fin (M + 1) → ℝ → ℝ)
        k (τ n j)).submatrix l.succAbove m.succAbove).det) =O[atTop]
      fun n ↦ ((Matrix.of fun (j k : Fin (M + 1)) ↦ (Fin.cons F' φ : Fin (M + 1) → ℝ → ℝ)
        k (τ n j)).submatrix l.succAbove m'.succAbove).det

/-- Definitional characterization of `Real.IsTStarSystemOn`. -/
theorem isTStarSystemOn_def (K M : ℕ) (a b ε : ℝ) (F' : ℝ → ℝ) (φ : Fin M → ℝ → ℝ) :
    IsTStarSystemOn K M a b ε F' φ ↔
      ∀ τ T' (l : Fin (M + 1)) t₀ lam, IsAdmissibleWitness K M a b ε τ T' l t₀ lam →
        (∀ᶠ n in atTop, 0 < (Matrix.of fun (j m : Fin (M + 1)) ↦
          (Fin.cons F' φ : Fin (M + 1) → ℝ → ℝ) m (τ n j)).det) ∧
        (∀ m : Fin (M + 1), Tendsto (fun n ↦ ((Matrix.of fun (j k : Fin (M + 1)) ↦
          (Fin.cons F' φ : Fin (M + 1) → ℝ → ℝ) k (τ n j)).submatrix
          l.succAbove m.succAbove).det) atTop (𝓝 0)) ∧
        ∀ m m' : Fin (M + 1), (∀ᶠ n in atTop, ((Matrix.of fun (j k : Fin (M + 1)) ↦
          (Fin.cons F' φ : Fin (M + 1) → ℝ → ℝ) k (τ n j)).submatrix
          l.succAbove m'.succAbove).det ≠ 0) →
          (fun n ↦ ((Matrix.of fun (j k : Fin (M + 1)) ↦ (Fin.cons F' φ : Fin (M + 1) → ℝ → ℝ)
            k (τ n j)).submatrix l.succAbove m.succAbove).det) =O[atTop]
          fun n ↦ ((Matrix.of fun (j k : Fin (M + 1)) ↦ (Fin.cons F' φ : Fin (M + 1) → ℝ → ℝ)
            k (τ n j)).submatrix l.succAbove m'.succAbove).det := Iff.rfl

/-- Simplification equivalence for `Real.IsTStarSystemOn`. -/
@[simp, grind =]
theorem isTStarSystemOn_iff {K M : ℕ} {a b ε : ℝ} {F' : ℝ → ℝ} {φ : Fin M → ℝ → ℝ} :
    IsTStarSystemOn K M a b ε F' φ ↔
      ∀ τ T' (l : Fin (M + 1)) t₀ lam, IsAdmissibleWitness K M a b ε τ T' l t₀ lam →
        (∀ᶠ n in atTop, 0 < (Matrix.of fun (j m : Fin (M + 1)) ↦
          (Fin.cons F' φ : Fin (M + 1) → ℝ → ℝ) m (τ n j)).det) ∧
        (∀ m : Fin (M + 1), Tendsto (fun n ↦ ((Matrix.of fun (j k : Fin (M + 1)) ↦
          (Fin.cons F' φ : Fin (M + 1) → ℝ → ℝ) k (τ n j)).submatrix
          l.succAbove m.succAbove).det) atTop (𝓝 0)) ∧
        ∀ m m' : Fin (M + 1), (∀ᶠ n in atTop, ((Matrix.of fun (j k : Fin (M + 1)) ↦
          (Fin.cons F' φ : Fin (M + 1) → ℝ → ℝ) k (τ n j)).submatrix
          l.succAbove m'.succAbove).det ≠ 0) →
          (fun n ↦ ((Matrix.of fun (j k : Fin (M + 1)) ↦ (Fin.cons F' φ : Fin (M + 1) → ℝ → ℝ)
            k (τ n j)).submatrix l.succAbove m.succAbove).det) =O[atTop]
          fun n ↦ ((Matrix.of fun (j k : Fin (M + 1)) ↦ (Fin.cons F' φ : Fin (M + 1) → ℝ → ℝ)
            k (τ n j)).submatrix l.succAbove m'.succAbove).det := Iff.rfl

/-- Antitonicity of `Real.IsTStarSystemOn` in the support cardinality bound `K`. -/
theorem IsTStarSystemOn.mono_K {K K' M : ℕ} {a b ε : ℝ} {F' : ℝ → ℝ} {φ : Fin M → ℝ → ℝ}
    (h : IsTStarSystemOn K M a b ε F' φ) (hK : K' ≤ K) :
    IsTStarSystemOn K' M a b ε F' φ := fun τ T' l t₀ lam ⟨h1, h2, hcard, hrest⟩ ↦
  h τ T' l t₀ lam ⟨h1, h2, hcard.trans hK, hrest⟩

/-- Positive column scaling preserves the `Real.IsTStarSystemOn` property. -/
theorem IsTStarSystemOn.smul_pos {K M : ℕ} {a b ε : ℝ} {F' : ℝ → ℝ} {φ : Fin M → ℝ → ℝ}
    (h : IsTStarSystemOn K M a b ε F' φ) {c : Fin M → ℝ} (hc : ∀ m, 0 < c m) :
    IsTStarSystemOn K M a b ε F' (fun m x ↦ c m * φ m x) := by
  intro τ T' l t₀ lam hw; rcases h τ T' l t₀ lam hw with ⟨hpos, hzero, hbigO⟩
  let d : Fin (M + 1) → ℝ := Fin.cons 1 c
  have hd_pos : ∀ k : Fin (M + 1), 0 < d k := Fin.cases zero_lt_one hc
  have hcons : ∀ (k : Fin (M + 1)) (x : ℝ), (Fin.cons F' (fun m y ↦ c m * φ m y) :
      Fin (M + 1) → ℝ → ℝ) k x = d k * (Fin.cons F' φ : Fin (M + 1) → ℝ → ℝ) k x :=
    fun k x ↦ by cases k using Fin.cases <;> simp [d]
  have hdet : ∀ n, (Matrix.of fun (j k : Fin (M + 1)) ↦ (Fin.cons F' (fun m y ↦ c m * φ m y) :
      Fin (M + 1) → ℝ → ℝ) k (τ n j)).det = (∏ k : Fin (M + 1), d k) *
      (Matrix.of fun (j k : Fin (M + 1)) ↦ (Fin.cons F' φ : Fin (M + 1) → ℝ → ℝ) k (τ n j)).det :=
    fun n ↦ by
      rw [show (Matrix.of fun (j k : Fin (M + 1)) ↦ (Fin.cons F' (fun m y ↦ c m * φ m y) :
          Fin (M + 1) → ℝ → ℝ) k (τ n j)) = Matrix.of fun j k ↦ d k *
          (Matrix.of fun (j' k' : Fin (M + 1)) ↦ (Fin.cons F' φ : Fin (M + 1) → ℝ → ℝ) k'
            (τ n j')) j k from by ext j k; simp [hcons], Matrix.det_mul_row]
  have hminor : ∀ (m : Fin (M + 1)) (n : ℕ), ((Matrix.of fun (j k : Fin (M + 1)) ↦
      (Fin.cons F' (fun r y ↦ c r * φ r y) : Fin (M + 1) → ℝ → ℝ) k (τ n j)).submatrix
      l.succAbove m.succAbove).det = (∏ r : Fin M, d (m.succAbove r)) *
      ((Matrix.of fun (j k : Fin (M + 1)) ↦ (Fin.cons F' φ : Fin (M + 1) → ℝ → ℝ) k
        (τ n j)).submatrix l.succAbove m.succAbove).det := fun m n ↦ by
      rw [show ((Matrix.of fun (j k : Fin (M + 1)) ↦ (Fin.cons F' (fun r y ↦ c r * φ r y) :
          Fin (M + 1) → ℝ → ℝ) k (τ n j)).submatrix l.succAbove m.succAbove) =
          Matrix.of fun j r ↦ d (m.succAbove r) * ((Matrix.of fun (j' k' : Fin (M + 1)) ↦
            (Fin.cons F' φ : Fin (M + 1) → ℝ → ℝ) k' (τ n j')).submatrix
            l.succAbove m.succAbove) j r from by ext j r; simp [hcons], Matrix.det_mul_row]
  refine ⟨hpos.mono fun n hn ↦
    by rw [hdet n]; exact mul_pos (Finset.prod_pos fun _ _ ↦ hd_pos _) hn,
    fun m ↦ by simp_rw [hminor m]; simpa using (hzero m).const_mul _, fun m m' hm' ↦ ?_⟩
  have hprod' : 0 < ∏ r : Fin M, d (m'.succAbove r) := Finset.prod_pos fun r _ ↦ hd_pos _
  have hm'_orig := hm'.mono fun n hn ↦ by rw [hminor m' n] at hn; exact right_ne_zero_of_mul hn
  simp_rw [hminor m, hminor m']
  exact ((hbigO m m' hm'_orig).const_mul_left _).trans
    ((Asymptotics.isBigO_const_mul_right_iff (g := fun n ↦ ((Matrix.of fun (j k : Fin (M + 1)) ↦
      (Fin.cons F' φ : Fin (M + 1) → ℝ → ℝ) k (τ n j)).submatrix
      l.succAbove m'.succAbove).det) hprod'.ne').mpr (Asymptotics.isBigO_refl _ _))

end TStarDef

/-! ### 3. Majorization and Exact Support Interpolation -/

section Interpolation

private lemma continuousOn_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (t : Set ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ) (l : Filter α)
    (g : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_ge_empty_aux {M : ℕ} (hM : 1 ≤ M) {a b : ℝ} (hab : a < b)
    {φ : Fin M → ℝ → ℝ} (hφ : IsTchebychevSystemOn φ (Set.Icc a b)) {F' : ℝ → ℝ}
    (hFbdd : BddAbove (F' '' Set.Icc a b)) :
    ∃ c : Fin M → ℝ, ∀ x ∈ Set.Icc a b, F' x ≤ ∑ m, c m * φ m x := by
  obtain ⟨c₀, hc₀_nn, hc₀_zero⟩ := hφ.exists_nonneg_eq_zero_iff_mem_Icc hab ∅
    (fun _ hx ↦ (Finset.notMem_empty _ hx).elim) (by simpa using hM)
  let p₀ : ℝ → ℝ := fun x ↦ ∑ m, c₀ m * φ m x
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le)
    (continuousOn_sum Finset.univ (fun m x ↦ c₀ m * φ m x) _ fun m _ ↦
      continuousOn_const.mul (hφ.1 m))
  have hp₀_pos : 0 < p₀ x₀ := lt_of_le_of_ne (hc₀_nn x₀ hx₀_mem)
    fun h ↦ Finset.notMem_empty _ ((hc₀_zero x₀ hx₀_mem).mp h.symm)
  obtain ⟨U, hU⟩ := hFbdd; let α : ℝ := max U 0 / p₀ x₀
  refine ⟨fun m ↦ α * c₀ m, fun x hx ↦ ?_⟩
  rw [show (∑ m, (α * c₀ m) * φ m x) = α * p₀ x by simp only [p₀, mul_assoc, Finset.mul_sum]]
  calc F' x ≤ max U 0 := (hU ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    _ = α * p₀ x₀ := (div_mul_cancel₀ _ hp₀_pos.ne').symm
    _ ≤ α * p₀ x :=
      mul_le_mul_of_nonneg_left (hx₀_min hx) (div_nonneg (le_max_right _ _) hp₀_pos.le)

private lemma succAbove_zero_eq {M : ℕ} {l : Fin (M + 1)} (hl0 : 0 < l.val) (hM : 0 < M) :
    l.succAbove ⟨0, hM⟩ = 0 := by
  rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr hl0)]; rfl

private lemma succAbove_pred_eq {M : ℕ} {l : Fin (M + 1)} (hlM : l.val < M) (hM : 0 < M) :
    l.succAbove ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ = ⟨M, Nat.lt_succ_self M⟩ := by
  rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; dsimp; omega)]
  exact Fin.ext (by simp; omega)

private lemma succAbove_interior_iff {M : ℕ} {l : Fin (M + 1)} (hl0 : 0 < l.val) (hlM : l.val < M)
    (j : Fin M) : (0 < (l.succAbove j).val ↔ 0 < j.val) ∧ ((l.succAbove j).val < M ↔
      j.val < M - 1) := by
  have hM : 0 < M := hl0.trans hlM
  have h0 : (0 : Fin (M + 1)) < l.succAbove j ↔ (⟨0, hM⟩ : Fin M) < j := by
    conv_lhs => rw [← succAbove_zero_eq hl0 hM]
    exact l.strictMono_succAbove.lt_iff_lt
  have h1 : l.succAbove j < ⟨M, Nat.lt_succ_self M⟩ ↔ j < ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ := by
    conv_lhs => rw [← succAbove_pred_eq hlM hM]
    exact l.strictMono_succAbove.lt_iff_lt
  rw [Fin.lt_def, Fin.lt_def] at h0 h1; exact ⟨h0, h1⟩

private lemma det_insert_col_sub_eq {M : ℕ} (φ : Fin M → ℝ → ℝ) (F' : ℝ → ℝ)
    (s b : Fin M → ℝ) (l : Fin (M + 1)) (τ : Fin (M + 1) → ℝ)
    (hτ : ∀ j : Fin M, τ (l.succAbove j) = s j)
    (hb : ∀ j : Fin M, (∑ m : Fin M, b m * φ m (s j)) = F' (s j)) (hl : Odd l.val) :
    (Matrix.of fun (j k : Fin (M + 1)) ↦ (Fin.cons F' φ : Fin (M + 1) → ℝ → ℝ) k (τ j)).det =
      ((∑ m : Fin M, b m * φ m (τ l)) - F' (τ l)) * (Matrix.of fun j m ↦ φ m (s j)).det := by
  let B : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
    Matrix.of fun j k ↦ (Fin.cons F' φ : Fin (M + 1) → ℝ → ℝ) k (τ j)
  let v : Fin (M + 1) → ℝ := (Fin.cons 1 (-b) : Fin (M + 1) → ℝ)
  let C : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ := B.updateCol 0 fun j ↦ ∑ k, v k • B j k
  have hCB : C.det = B.det := by simpa [C, v] using Matrix.det_updateCol_sum B 0 v
  have hC_col0 : ∀ j : Fin (M + 1), C j 0 = F' (τ j) - ∑ m : Fin M, b m * φ m (τ j) := fun j ↦ by
    simp only [C, Matrix.updateCol_self, Fin.sum_univ_succ, v, Fin.cons_zero, Fin.cons_succ,
      smul_eq_mul, one_mul, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, B, Matrix.of_apply]
    ring
  have hC_sub : C.submatrix l.succAbove Fin.succ = Matrix.of fun i m ↦ φ m (s i) := by
    ext i m; simp [C, B, hτ i]
  rw [← hCB, Matrix.det_succ_column_zero C, Fin.sum_univ_succAbove _ l]
  have hsum0 : (∑ i : Fin M, (-1) ^ (l.succAbove i : ℕ) * C (l.succAbove i) 0 *
      (C.submatrix (l.succAbove i).succAbove Fin.succ).det) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [hC_col0, hτ i, hb i]
  rw [hsum0, add_zero, hC_col0 l, hC_sub, hl.neg_one_pow]; ring

private lemma abs_minor_succ_eq_abs_cramer {M : ℕ} (φ : Fin M → ℝ → ℝ) (F' : ℝ → ℝ)
    (s : Fin M → ℝ) (l : Fin (M + 1)) (τ : Fin (M + 1) → ℝ)
    (hτ : ∀ j : Fin M, τ (l.succAbove j) = s j) (m : Fin M) :
    |(((Matrix.of fun (j k : Fin (M + 1)) ↦ (Fin.cons F' φ : Fin (M + 1) → ℝ → ℝ) k
        (τ j)).submatrix l.succAbove m.succ.succAbove).det)| =
      |(Matrix.of fun j c ↦ φ c (s j)).cramer (fun j ↦ F' (s j)) m| := by
  let B : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
    Matrix.of fun j k ↦ (Fin.cons F' φ : Fin (M + 1) → ℝ → ℝ) k (τ j)
  let A : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun j c ↦ φ c (s j)
  have hmat : A.updateCol m (fun j ↦ F' (s j)) =
      (B.submatrix l.succAbove m.succ.succAbove).submatrix id m.cycleRange := by
    ext j c
    simp only [A, B, Matrix.submatrix_apply, id_eq, Matrix.of_apply, Fin.succAbove_cycleRange]
    by_cases hcm : c = m
    · subst hcm; simp [Matrix.updateCol_self, Equiv.swap_apply_right, hτ j]
    · simp [Matrix.updateCol_ne hcm, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero c)
        (fun h ↦ hcm (Fin.succ_injective _ h)), hτ j]
  rw [Matrix.cramer_apply]; change |((B.submatrix l.succAbove m.succ.succAbove).det)| = _
  rw [hmat, Matrix.det_permute' m.cycleRange, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign m.cycleRange) with h | h <;> simp [h]

private def interpLam {K' : ℕ} (hK' : 1 ≤ K') (M m₁ : ℕ) (a b : ℝ) (t_ord : Fin K' → ℝ)
    (k : ℕ) : ℝ :=
  if k = 0 then a else if M - 1 ≤ k then b else if k ≤ 2 * m₁ then t_ord ⟨0, hK'⟩
  else t_ord ⟨min ((k - (2 * m₁ + 1)) / 2 + 1) (K' - 1), by omega⟩

private def interpOff (M m₁ k : ℕ) : ℝ :=
  if k = 0 ∨ M - 1 ≤ k then 0 else if k ≤ m₁ then -((m₁ + 1 - k : ℕ) : ℝ)
  else if k ≤ 2 * m₁ then ((k - m₁ : ℕ) : ℝ) else if (k - (2 * m₁ + 1)) % 2 = 0 then -1 else 1

private lemma interpOff_abs_le (M m₁ : ℕ) (hm₁ : 1 ≤ m₁) (k : ℕ) : |interpOff M m₁ k| ≤ m₁ := by
  dsimp only [interpOff]; split_ifs
  · simp
  · rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast (by omega : m₁ + 1 - k ≤ m₁)
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast (by omega : k - m₁ ≤ m₁)
  · norm_num; exact_mod_cast hm₁
  · norm_num; exact_mod_cast hm₁

private lemma interpLam_mem {K' : ℕ} (hK' : 1 ≤ K') (M m₁ : ℕ) (a b : ℝ) (t_ord : Fin K' → ℝ)
    {k : ℕ} (hk0 : 0 < k) (hkM : k < M - 1) :
    ∃ j : Fin K', interpLam hK' M m₁ a b t_ord k = t_ord j := by
  dsimp only [interpLam]; split_ifs <;> [omega; omega; exact ⟨⟨0, hK'⟩, rfl⟩; exact ⟨_, rfl⟩]

private lemma interpVal_lt_succ {K' : ℕ} (hK' : 1 ≤ K') (M m₁ : ℕ) (hm₁ : 1 ≤ m₁)
    (hM : 2 * m₁ + 2 * K' = M) {a b ε δ : ℝ} (t_ord : Fin K' ↪o ℝ)
    (h_ends : ∀ j : Fin K', a + ε ≤ t_ord j ∧ t_ord j ≤ b - ε)
    (h_pair : ∀ j₁ j₂ : Fin K', j₁ < j₂ → t_ord j₁ + ε ≤ t_ord j₂)
    (hδ0 : 0 < δ) (hδε : ((m₁ : ℝ) + 1) * δ ≤ ε / 3) {k : ℕ} (hk1 : k + 1 < M) :
    interpLam hK' M m₁ a b t_ord k + interpOff M m₁ k * δ <
      interpLam hK' M m₁ a b t_ord (k + 1) + interpOff M m₁ (k + 1) * δ := by
  have hm_le : (m₁ : ℝ) * δ ≤ ε / 3 := by nlinarith
  have h2d_le : 2 * δ ≤ ε / 3 := by
    have : (2 : ℝ) ≤ (m₁ : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm₁
    nlinarith
  have evalL : ∀ r, 0 < r → r ≤ m₁ → interpLam hK' M m₁ a b t_ord r + interpOff M m₁ r * δ =
      t_ord ⟨0, hK'⟩ - ((m₁ + 1 - r : ℕ) : ℝ) * δ := fun r hr0 hrm ↦ by
    rw [interpLam, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      interpOff, ite_eq_right (by omega), ite_eq_left hrm]; ring
  have evalR : ∀ r, m₁ < r → r ≤ 2 * m₁ → interpLam hK' M m₁ a b t_ord r + interpOff M m₁ r * δ =
      t_ord ⟨0, hK'⟩ + ((r - m₁ : ℕ) : ℝ) * δ := fun r h1 h2 ↦ by
    rw [interpLam, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2,
      interpOff, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [interpLam, ite_eq_left rfl, interpOff, ite_eq_left (Or.inl rfl),
      evalL 1 one_pos hm₁, Nat.add_sub_cancel]; linarith [(h_ends ⟨0, hK'⟩).1]
  · by_cases hkm1 : k < m₁
    · rw [evalL k hk0 hkm1.le, evalL (k + 1) (by omega) (by omega)]
      have hcast : ((m₁ + 1 - k : ℕ) : ℝ) = ((m₁ + 1 - (k + 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : m₁ + 1 - k = m₁ + 1 - (k + 1) + 1)
      rw [hcast, add_mul, one_mul]; linarith
    · by_cases hkeq1 : k = m₁
      · rw [hkeq1, evalL m₁ hm₁ le_rfl, evalR (m₁ + 1) (by omega) (by omega)]
        simp only [Nat.add_sub_cancel_left, Nat.cast_one]; linarith
      · by_cases hk2m : k < 2 * m₁
        · rw [evalR k (by omega) hk2m.le, evalR (k + 1) (by omega) (by omega)]
          have hcast : ((k + 1 - m₁ : ℕ) : ℝ) = ((k - m₁ : ℕ) : ℝ) + 1 := by
            exact_mod_cast (by omega : k + 1 - m₁ = k - m₁ + 1)
          rw [hcast, add_mul, one_mul]; linarith
        · by_cases hkeq2 : k = 2 * m₁
          · rw [hkeq2, evalR (2 * m₁) (by omega) le_rfl, show ((2 * m₁ - m₁ : ℕ) : ℝ) = (m₁ : ℝ)
              from by exact_mod_cast (by omega : 2 * m₁ - m₁ = m₁)]
            by_cases hK1 : K' = 1
            · rw [interpLam, ite_eq_right (by omega), ite_eq_left (by omega),
                interpOff, ite_eq_left (Or.inr (by omega))]; linarith [(h_ends ⟨0, hK'⟩).2]
            · rw [interpLam, ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), interpOff, ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by simp)]
              linarith [h_pair ⟨0, hK'⟩ ⟨min ((2 * m₁ + 1 - (2 * m₁ + 1)) / 2 + 1) (K' - 1),
                by omega⟩ (Fin.mk_lt_mk.mpr (by omega))]
          · have evalP : ∀ r, 2 * m₁ < r → r < M - 1 → interpLam hK' M m₁ a b t_ord r +
                interpOff M m₁ r * δ = t_ord ⟨min ((r - (2 * m₁ + 1)) / 2 + 1) (K' - 1), by omega⟩ +
                (if (r - (2 * m₁ + 1)) % 2 = 0 then -1 else 1) * δ := fun r hr1 hr2 ↦ by
              rw [interpLam, ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), interpOff, ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega)]
            rw [evalP k (by omega) (by omega)]
            by_cases hkM : k + 1 = M - 1
            · rw [ite_eq_right (by omega : (k - (2 * m₁ + 1)) % 2 ≠ 0), interpLam,
                ite_eq_right (by omega), ite_eq_left (by omega), interpOff,
                ite_eq_left (Or.inr (by omega))]
              linarith [(h_ends ⟨min ((k - (2 * m₁ + 1)) / 2 + 1) (K' - 1), by omega⟩).2]
            · rw [evalP (k + 1) (by omega) (by omega)]
              by_cases hpar : (k - (2 * m₁ + 1)) % 2 = 0
              · rw [ite_eq_left hpar, ite_eq_right (by omega : (k + 1 - (2 * m₁ + 1)) % 2 ≠ 0),
                  show (⟨min ((k - (2 * m₁ + 1)) / 2 + 1) (K' - 1), by omega⟩ : Fin K') =
                    ⟨min ((k + 1 - (2 * m₁ + 1)) / 2 + 1) (K' - 1), by omega⟩ from
                    Fin.ext (by simp; omega)]
                linarith
              · rw [ite_eq_right hpar, ite_eq_left (by omega : (k + 1 - (2 * m₁ + 1)) % 2 = 0)]
                linarith [h_pair ⟨min ((k - (2 * m₁ + 1)) / 2 + 1) (K' - 1), by omega⟩
                  ⟨min ((k + 1 - (2 * m₁ + 1)) / 2 + 1) (K' - 1), by omega⟩
                  (Fin.mk_lt_mk.mpr (by omega))]

private lemma interpLam_fiber_card {K' : ℕ} (hK' : 1 ≤ K') (M m₁ : ℕ) (hm₁ : 1 ≤ m₁)
    (hM : 2 * m₁ + 2 * K' = M) (a b : ℝ) (t_ord : Fin K' ↪o ℝ) (j : Fin K') :
    (Finset.univ.filter fun k : Fin M ↦
      0 < k.val ∧ k.val < M - 1 ∧ interpLam hK' M m₁ a b t_ord k.val = t_ord j).card =
      2 * (if j.val = 0 then m₁ else 1) := by
  by_cases hj0 : j.val = 0
  · have hFeq : (Finset.univ.filter fun k : Fin M ↦
        0 < k.val ∧ k.val < M - 1 ∧ interpLam hK' M m₁ a b t_ord k.val = t_ord j) =
        Finset.univ.filter fun k : Fin M ↦ 0 < k.val ∧ k.val < 2 * m₁ + 1 := by
      rw [show j = ⟨0, hK'⟩ from Fin.ext hj0]; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hk0, hkM, hlam⟩ ↦ ⟨hk0, ?_⟩, fun ⟨hk0, hk2m⟩ ↦ ⟨hk0, by omega, ?_⟩⟩
      · by_contra hgt; rw [interpLam, ite_eq_right hk0.ne', ite_eq_right (by omega),
          ite_eq_right (by omega)] at hlam
        exact absurd (Fin.mk.inj (t_ord.injective hlam)) (by omega)
      · rw [interpLam, ite_eq_right hk0.ne', ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [hFeq, card_filter_pos_lt (2 * m₁ + 1) (by omega), ite_eq_left hj0]; omega
  · simp only [hj0, ↓reduceIte, mul_one]
    let i₁ : Fin M := ⟨2 * m₁ + 1 + 2 * (j.val - 1), by omega⟩
    let i₂ : Fin M := ⟨2 * m₁ + 1 + 2 * (j.val - 1) + 1, by omega⟩
    have hFeq : (Finset.univ.filter fun k : Fin M ↦
        0 < k.val ∧ k.val < M - 1 ∧ interpLam hK' M m₁ a b t_ord k.val = t_ord j) = {i₁, i₂} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hk0, hkM, hlam⟩
        have hgt : 2 * m₁ < k.val := by
          by_contra hle; rw [interpLam, ite_eq_right hk0.ne', ite_eq_right (by omega),
            ite_eq_left (Nat.not_lt.mp hle)] at hlam
          exact hj0 (congrArg Fin.val (t_ord.injective hlam)).symm
        rw [interpLam, ite_eq_right hk0.ne', ite_eq_right (by omega),
          ite_eq_right (by omega)] at hlam
        have hv : min ((k.val - (2 * m₁ + 1)) / 2 + 1) (K' - 1) = j.val :=
          congrArg Fin.val (t_ord.injective hlam)
        have hjeq : (k.val - (2 * m₁ + 1)) / 2 + 1 = j.val :=
          (min_eq_left (by omega : (k.val - (2 * m₁ + 1)) / 2 + 1 ≤ K' - 1)) ▸ hv
        rcases (by omega : k.val = 2 * m₁ + 1 + 2 * (j.val - 1) ∨
            k.val = 2 * m₁ + 1 + 2 * (j.val - 1) + 1) with h | h <;>
          [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
      · rintro (rfl | rfl) <;> refine ⟨by dsimp [i₁, i₂]; omega, by dsimp [i₁, i₂]; omega, ?_⟩
        · rw [interpLam, ite_eq_right (by dsimp [i₁]; omega), ite_eq_right (by dsimp [i₁]; omega),
            ite_eq_right (by dsimp [i₁]; omega)]
          exact congrArg t_ord (Fin.ext (by dsimp [i₁]; omega))
        · rw [interpLam, ite_eq_right (by dsimp [i₂]; omega), ite_eq_right (by dsimp [i₂]; omega),
            ite_eq_right (by dsimp [i₂]; omega)]
          exact congrArg t_ord (Fin.ext (by dsimp [i₂]; omega))
    rw [hFeq, Finset.card_pair (fun h ↦ by have := congrArg Fin.val h; simp [i₁, i₂] at this)]

/-- **Main $T^*$-system majorization and support-interpolation theorem**: for `M ≥ 2 * K + 2` even,
a positively oriented continuous `T`-system `φ` on `[a, b]` (`a < b`), an `ε`-separated set
`T'` with `T'.card ≤ K` (`ε > 0`), and `F'` bounded above on `[a, b]` and continuous at each
point of `T'`, if `T' = ∅` or `(F', φ)` is a `T^*_{K,ε}`-system on `[a, b]`, then some linear
combination `q = ∑ m, c m * φ m` majorizes `F'` on `[a, b]` and equals `F'` on `T'`. -/
theorem IsTStarSystemOn.exists_ge_eq_on {K M : ℕ} {a b ε : ℝ} {F' : ℝ → ℝ} {φ : Fin M → ℝ → ℝ}
    (hM_ge : 2 * K + 2 ≤ M) (hM_even : Even M) (hab : a < b) (hε : 0 < ε)
    (hφ : IsPosTchebychevSystemOn φ (Set.Icc a b)) {T' : Finset ℝ} (hTK : T'.card ≤ K)
    (hTsep : IsEpsSeparated T' a b ε) (hFcont : ∀ t ∈ T', ContinuousAt F' t)
    (hFbdd : BddAbove (F' '' Set.Icc a b)) (hstar : T' = ∅ ∨ IsTStarSystemOn K M a b ε F' φ) :
    ∃ c : Fin M → ℝ,
      (∀ x ∈ Set.Icc a b, F' x ≤ ∑ m, c m * φ m x) ∧ ∀ t ∈ T', ∑ m, c m * φ m t = F' t := by
  classical
  by_cases hT_empty : T' = ∅
  · subst hT_empty
    obtain ⟨c, hc⟩ := exists_ge_empty_aux (by omega) hab hφ.isTchebychevSystemOn hFbdd
    exact ⟨c, hc, fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩
  have hTne : T'.Nonempty := Finset.ne_empty_iff_nonempty.mp hT_empty
  have hTstar : IsTStarSystemOn K M a b ε F' φ := hstar.resolve_left hT_empty
  let K' : ℕ := T'.card; have hK' : 1 ≤ K' := Finset.card_pos.mpr hTne
  have hM_half : 2 * (M / 2) = M := by obtain ⟨h, rfl⟩ := hM_even; omega
  let m₁ : ℕ := M / 2 - K'; have hm₁_pos : 1 ≤ m₁ := by omega
  have hm₁_sum : 2 * m₁ + 2 * K' = M := by omega
  let t_ord : Fin K' ↪o ℝ := T'.orderEmbOfFin rfl
  have ht_sep_ends : ∀ j : Fin K', a + ε ≤ t_ord j ∧ t_ord j ≤ b - ε := fun j ↦
    hTsep.1 (t_ord j) (Finset.orderEmbOfFin_mem T' rfl j)
  have ht_sep_pair : ∀ j₁ j₂ : Fin K', j₁ < j₂ → t_ord j₁ + ε ≤ t_ord j₂ := fun j₁ j₂ hij ↦ by
    have hlt := t_ord.strictMono hij
    have hdist := hTsep.2 (t_ord j₂) (Finset.orderEmbOfFin_mem T' rfl j₂)
      (t_ord j₁) (Finset.orderEmbOfFin_mem T' rfl j₁) hlt.ne'
    rw [abs_of_pos (sub_pos.mpr hlt)] at hdist; linarith
  let lamS : Fin M → ℝ := fun k ↦ interpLam hK' M m₁ a b t_ord k.val
  let coeffS : Fin M → ℝ := fun k ↦ interpOff M m₁ k.val
  let δ₀ : ℝ := ε / (3 * ((m₁ : ℝ) + 1)); have hδ₀_pos : 0 < δ₀ := by positivity
  let δ : ℕ → ℝ := fun n ↦ δ₀ / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by dsimp [δ]; positivity
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hadd
    simpa [δ, div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := δ₀)).mul hinv
  have hδ_bound : ∀ n, ((m₁ : ℝ) + 1) * δ n ≤ ε / 3 := fun n ↦ by
    have hle : δ n ≤ δ₀ :=
      div_le_self hδ₀_pos.le (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
    calc ((m₁ : ℝ) + 1) * δ n ≤ ((m₁ : ℝ) + 1) * δ₀ := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ε / 3 := by dsimp [δ₀]; field_simp
  let S : ℕ → Fin M → ℝ := fun n k ↦ lamS k + coeffS k * δ n
  have hS0 : ∀ n, S n ⟨0, by omega⟩ = a := fun n ↦ by simp [S, lamS, coeffS, interpLam, interpOff]
  have hSM : ∀ n, S n ⟨M - 1, by omega⟩ = b := fun n ↦ by
    dsimp only [S, lamS, coeffS]
    rw [interpLam, ite_eq_right (by omega), ite_eq_left le_rfl, interpOff,
      ite_eq_left (Or.inr le_rfl)]; ring
  have hS_tendsto : ∀ k : Fin M, Tendsto (fun n ↦ S n k) atTop (𝓝 (lamS k)) := fun k ↦ by
    simpa [S] using tendsto_const_nhds.add (tendsto_const_nhds.mul hδ_tendsto)
  have hlamS_mem : ∀ k : Fin M, 0 < k.val → k.val < M - 1 → lamS k ∈ T' := fun k hk0 hkM ↦ by
    obtain ⟨j, hj⟩ := interpLam_mem hK' M m₁ a b t_ord hk0 hkM
    change interpLam hK' M m₁ a b t_ord k.val ∈ T'; rw [hj]; exact Finset.orderEmbOfFin_mem T' rfl j
  have hS_mono : ∀ n, StrictMono (S n) := fun n ↦ by
    have hstep : ∀ k : ℕ, (hk1 : k + 1 < M) →
        S n ⟨k, by omega⟩ < S n ⟨k + 1, hk1⟩ := fun k hk1 ↦
      interpVal_lt_succ hK' M m₁ hm₁_pos hm₁_sum t_ord ht_sep_ends ht_sep_pair
        (hδ_pos n) (hδ_bound n) hk1
    have hchain : ∀ m (a : ℕ) (ha : a + m + 1 < M),
        S n ⟨a, by omega⟩ < S n ⟨a + m + 1, ha⟩ := by
      intro m; induction m with
      | zero => intro a ha; exact hstep a ha
      | succ m ih =>
        intro a ha
        exact (ih a (by omega)).trans (hstep (a + m + 1) (by omega))
    intro i j hij
    have hlt : i.val < j.val := hij
    have h' := hchain (j.val - i.val - 1) i.val (by omega)
    rw [show (⟨i.val, by omega⟩ : Fin M) = i from Fin.ext rfl,
      show (⟨i.val + (j.val - i.val - 1) + 1, by omega⟩ : Fin M) = j from
        Fin.ext (by dsimp; omega)] at h'
    exact h'
  have hS_mem : ∀ n (k : Fin M), S n k ∈ Set.Icc a b := fun n k ↦
    ⟨hS0 n ▸ (hS_mono n).monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)),
     hSM n ▸ (hS_mono n).monotone (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt k.isLt))⟩
  have hex_witness : ∀ t₀ ∈ Set.Ioo a b, t₀ ∉ T' → ∃ (l : Fin (M + 1)) (N₀ : ℕ),
      IsAdmissibleWitness K M a b ε (fun n ↦ l.insertNth t₀ (S (n + N₀))) T' l t₀
        (l.insertNth t₀ lamS) := fun t₀ ht₀_oo ht₀_not ↦ by
    let A : Finset (Fin M) := Finset.univ.filter fun k ↦ 0 < k.val ∧ k.val < M - 1 ∧ lamS k < t₀
    let l_idx : ℕ := 1 + A.card
    have hA_le : A.card ≤ M - 2 := by
      calc A.card ≤ (Finset.univ.filter fun k : Fin M ↦ 0 < k.val ∧ k.val < M - 1).card :=
            Finset.card_le_card fun k hk ↦ let h := Finset.mem_filter.mp hk
              Finset.mem_filter.mpr ⟨Finset.mem_univ k, h.2.1, h.2.2.1⟩
        _ = M - 2 := by rw [card_filter_pos_lt (M - 1) (by omega)]; omega
    let l : Fin (M + 1) := ⟨l_idx, by omega⟩
    let B_set : Finset (Fin M) := Finset.univ.filter fun k ↦ 0 < k.val ∧ k.val < l.val
    have hB_card : B_set.card = A.card := by
      rw [card_filter_pos_lt l.val (by omega)]; simp [l, l_idx]
    have hA_eq_B : A = B_set := by
      refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) hB_card.le
      have hkf := Finset.mem_filter.mp hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkf.2.1, ?_⟩
      by_contra hge
      let C_set : Finset (Fin M) := Finset.univ.filter fun r ↦ 0 < r.val ∧ r.val < k.val + 1
      have hC_sub : C_set ⊆ A := fun r hr ↦ by
        have hrf := Finset.mem_filter.mp hr
        have hle : lamS r ≤ lamS k := by
          dsimp only [lamS, interpLam]; split_ifs <;> try omega
          all_goals exact t_ord.monotone (Fin.mk_le_mk.mpr (by omega))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrf.2.1, by omega, hle.trans_lt hkf.2.2.2⟩
      have hC_card : C_set.card = k.val := by rw [card_filter_pos_lt (k.val + 1) (by omega)]; omega
      have hle_c := Finset.card_le_card hC_sub; simp only [l, l_idx] at hge; omega
    let d : ℝ := min (min (t₀ - a) (b - t₀)) (T'.inf' hTne fun t ↦ |t - t₀|)
    have hd_pos : 0 < d := lt_min (lt_min (sub_pos.mpr ht₀_oo.1) (sub_pos.mpr ht₀_oo.2)) <|
      (Finset.lt_inf'_iff hTne).mpr fun t ht ↦
        abs_pos.mpr (sub_ne_zero.mpr fun h ↦ ht₀_not (h ▸ ht))
    have hmδ : Tendsto (fun n ↦ (m₁ : ℝ) * δ n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (m₁ : ℝ))).mul hδ_tendsto
    obtain ⟨N₀, hN₀⟩ := (hmδ.eventually (gt_mem_nhds hd_pos)).exists_forall_of_atTop
    let τ : ℕ → Fin (M + 1) → ℝ := fun n ↦ l.insertNth t₀ (S (n + N₀))
    let lam : Fin (M + 1) → ℝ := l.insertNth t₀ lamS
    have hl0 : 0 < l.val := by simp [l, l_idx]
    have hlM : l.val < M := by dsimp [l, l_idx]; omega
    have hτ_mono : ∀ n, StrictMono (τ n) := fun n i₁ i₂ hi ↦ by
      have hdiff_lt : ∀ k : Fin M, |S (n + N₀) k - lamS k| < d := fun k ↦ by
        rw [show S (n + N₀) k - lamS k = coeffS k * δ (n + N₀) by simp [S], abs_mul,
          abs_of_pos (hδ_pos _)]
        exact (mul_le_mul_of_nonneg_right (interpOff_abs_le M m₁ hm₁_pos k.val)
          (hδ_pos _).le).trans_lt (hN₀ _ (Nat.le_add_left N₀ n))
      have hd_le : ∀ k : Fin M, 0 < k.val → k.val < M - 1 → d ≤ |lamS k - t₀| := fun k hk0 hkM ↦
        (min_le_right _ _).trans (Finset.inf'_le (fun t ↦ |t - t₀|) (hlamS_mem k hk0 hkM))
      have hleft : ∀ k : Fin M, k.val < l.val → S (n + N₀) k < t₀ := fun k hkl ↦ by
        rcases Nat.eq_zero_or_pos k.val with hk0 | hk0
        · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0, hS0]; exact ht₀_oo.1
        · have hkB : k ∈ B_set := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0, hkl⟩
          have hkA := Finset.mem_filter.mp (hA_eq_B ▸ hkB)
          have h := hd_le k hk0 hkA.2.2.1
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hkA.2.2.2)] at h
          linarith [(abs_sub_lt_iff.mp (hdiff_lt k)).1]
      have hright : ∀ k : Fin M, l.val ≤ k.val → t₀ < S (n + N₀) k := fun k hlk ↦ by
        by_cases hkM : k.val = M - 1
        · rw [show k = ⟨M - 1, by omega⟩ from Fin.ext hkM, hSM]; exact ht₀_oo.2
        · have hk0 : 0 < k.val := lt_of_lt_of_le hl0 hlk
          have hk_notB : k ∉ B_set := fun h ↦ (Finset.mem_filter.mp h).2.2.not_ge hlk
          have hnot_lt : ¬ (lamS k < t₀) := fun h ↦
            hk_notB (hA_eq_B ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0, by omega, h⟩)
          have ht_lt : t₀ < lamS k := lt_of_le_of_ne (not_lt.mp hnot_lt)
            fun h ↦ ht₀_not (h ▸ hlamS_mem k hk0 (by omega))
          have h := hd_le k hk0 (by omega); rw [abs_of_pos (sub_pos.mpr ht_lt)] at h
          linarith [(abs_sub_lt_iff.mp (hdiff_lt k)).2]
      dsimp only [τ]
      cases i₁ using Fin.succAboveCases l with
      | x => cases i₂ using Fin.succAboveCases l with
        | x => exact absurd hi (lt_irrefl l)
        | p j₂ => rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
                  exact hright j₂ ((Fin.lt_succAbove_iff_le_castSucc l j₂).mp hi)
      | p j₁ => cases i₂ using Fin.succAboveCases l with
        | x => rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
               exact hleft j₁ ((Fin.succAbove_lt_iff_castSucc_lt l j₁).mp hi)
        | p j₂ => rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
                  exact hS_mono (n + N₀) (l.strictMono_succAbove.lt_iff_lt.mp hi)
    refine ⟨l, N₀, ?_⟩; rw [isAdmissibleWitness_iff]
    refine ⟨fun n ↦ ⟨?_, ?_, hτ_mono n⟩, hTsep, hTK, hl0, hlM,
      Set.Ioo_subset_Icc_self ht₀_oo, ht₀_not, ?_, ?_, ?_, ?_⟩
    · rw [← succAbove_zero_eq hl0 (by omega)]; simp [hS0]
    · rw [← succAbove_pred_eq hlM (by omega)]; simp [hSM]
    · intro k hk0 hkM hkl; obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hkl
      have hint := succAbove_interior_iff hl0 hlM j
      simpa using hlamS_mem j (hint.1.mp hk0) (hint.2.mp hkM)
    · simp only [Fin.insertNth_apply_same]; exact tendsto_const_nhds
    · intro k _ _ hkl; obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hkl
      simp only [Fin.insertNth_apply_succAbove]
      exact (hS_tendsto j).comp (tendsto_add_atTop_nat N₀)
    · intro t ht; obtain ⟨j, hj⟩ := (T'.orderIsoOfFin rfl).surjective ⟨t, ht⟩
      have hjt : t_ord j = t := congrArg Subtype.val hj
      refine ⟨if j.val = 0 then m₁ else 1, by split_ifs <;> [exact hm₁_pos; exact zero_lt_one], ?_⟩
      rw [← hjt, ← interpLam_fiber_card hK' M m₁ hm₁_pos hm₁_sum a b t_ord j]
      apply Eq.symm
      refine Finset.card_bij (fun (r : Fin M) _ ↦ l.succAbove r) ?_
        (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h) ?_
      · intro r hr; have hrf := Finset.mem_filter.mp hr
        have hint := succAbove_interior_iff hl0 hlM r
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hint.1.mpr hrf.2.1, hint.2.mpr hrf.2.2.1,
          Fin.succAbove_ne l r, by simpa using hrf.2.2.2⟩
      · intro k hk; have hkf := Finset.mem_filter.mp hk
        obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hkf.2.2.2.1
        have hint := succAbove_interior_iff hl0 hlM r
        exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hint.1.mp hkf.2.1,
          hint.2.mp hkf.2.2.1, by simpa using hkf.2.2.2.2⟩, rfl⟩
  let A : ℕ → Matrix (Fin M) (Fin M) ℝ := fun n ↦ Matrix.of fun j m ↦ φ m (S n j)
  have hA_pos : ∀ n, 0 < (A n).det := fun n ↦ by
    simpa [A, discreteWronskian_apply] using hφ.2 (S n) (hS_mono n) (hS_mem n)
  let b_seq : ℕ → Fin M → ℝ := fun n ↦ (A n).det⁻¹ • (A n).cramer (fun j ↦ F' (S n j))
  have hb_interp : ∀ n (j : Fin M), (∑ m : Fin M, b_seq n m * φ m (S n j)) = F' (S n j) := by
    intro n j; have hmul : (A n) *ᵥ b_seq n = fun i ↦ F' (S n i) := by
      dsimp only [b_seq]; rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul,
        inv_mul_cancel₀ (hA_pos n).ne', one_smul]
    simpa [Matrix.mulVec, dotProduct, A, mul_comm] using congrFun hmul j
  obtain ⟨t_ref, ht_ref_oo, ht_ref_not⟩ := ((Set.Ioo_infinite hab).sdiff T'.finite_toSet).nonempty
  obtain ⟨l_ref, N_ref, hw_ref⟩ := hex_witness t_ref ht_ref_oo ht_ref_not
  have hT_ref := hTstar _ T' l_ref t_ref (l_ref.insertNth t_ref lamS) hw_ref
  have hb_bdd : ∃ C ≥ 0, ∀ᶠ n in atTop, ∀ m : Fin M, |b_seq n m| ≤ C := by
    let τ_ref : ℕ → Fin (M + 1) → ℝ := fun n ↦ l_ref.insertNth t_ref (S (n + N_ref))
    have hminor0 : ∀ n, ((Matrix.of fun (j k : Fin (M + 1)) ↦ (Fin.cons F' φ : Fin (M + 1) → ℝ → ℝ)
        k (τ_ref n j)).submatrix l_ref.succAbove (0 : Fin (M + 1)).succAbove) = A (n + N_ref) :=
      fun n ↦ by ext j m; simp [τ_ref, A, Fin.succAbove_zero]
    have hm0_ne : ∀ᶠ n in atTop, ((Matrix.of fun (j k : Fin (M + 1)) ↦ (Fin.cons F' φ :
        Fin (M + 1) → ℝ → ℝ) k (τ_ref n j)).submatrix l_ref.succAbove
        (0 : Fin (M + 1)).succAbove).det ≠ 0 :=
      Eventually.of_forall fun n ↦ by rw [hminor0 n]; exact (hA_pos (n + N_ref)).ne'
    have hm_O : ∀ m : Fin M, ∃ C ≥ 0, ∀ᶠ n in atTop, |b_seq n m| ≤ C := fun m ↦ by
      obtain ⟨C, hC_pos, hC⟩ := (hT_ref.2.2 m.succ 0 hm0_ne).exists_pos; refine ⟨C, hC_pos.le, ?_⟩
      have hshift : ∀ᶠ n in atTop, |b_seq (n + N_ref) m| ≤ C := by
        filter_upwards [Asymptotics.isBigOWith_iff.mp hC] with n hn
        have hnum := abs_minor_succ_eq_abs_cramer φ F' (S (n + N_ref)) l_ref (τ_ref n)
          (fun j ↦ Fin.insertNth_apply_succAbove _ _ _ j) m
        have hden : |((Matrix.of fun (j k : Fin (M + 1)) ↦ (Fin.cons F' φ : Fin (M + 1) → ℝ → ℝ)
            k (τ_ref n j)).submatrix l_ref.succAbove (0 : Fin (M + 1)).succAbove).det| =
            (A (n + N_ref)).det := by rw [hminor0 n, abs_of_pos (hA_pos (n + N_ref))]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, hnum, hden] at hn
        rw [show |b_seq (n + N_ref) m| = |(A (n + N_ref)).cramer (fun j ↦ F' (S (n + N_ref) j)) m| /
            (A (n + N_ref)).det by simp [b_seq, abs_mul, abs_inv, abs_of_pos (hA_pos _),
            div_eq_inv_mul], div_le_iff₀ (hA_pos (n + N_ref))]
        exact hn
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hshift
      refine eventually_atTop.mpr ⟨N₁ + N_ref, fun n hn ↦ ?_⟩
      simpa [Nat.sub_add_cancel (by omega : N_ref ≤ n)] using hN₁ (n - N_ref) (by omega)
    choose Cm hCm_nn hCm using hm_O
    refine ⟨∑ m : Fin M, Cm m, Finset.sum_nonneg fun m _ ↦ hCm_nn m, ?_⟩
    filter_upwards [eventually_all.mpr hCm] with n hn m
    exact (hn m).trans (Finset.single_le_sum (fun r _ ↦ hCm_nn r) (Finset.mem_univ m))
  obtain ⟨C, hC_nn, hb_ev⟩ := hb_bdd; obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hb_ev
  let b_shift : ℕ → Fin M → ℝ := fun n ↦ b_seq (n + N₁)
  have hb_ball : ∀ n, b_shift n ∈ Metric.closedBall (0 : Fin M → ℝ) C := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hC_nn]
    intro m; rw [Real.norm_eq_abs]; exact hN₁ (n + N₁) (Nat.le_add_left N₁ n) m
  obtain ⟨c, _, sub, hsub_mono, hsub_tendsto⟩ :=
    (isCompact_closedBall (0 : Fin M → ℝ) C).tendsto_subseq hb_ball
  have hsub_atTop : Tendsto (fun i ↦ sub i + N₁) atTop atTop :=
    (tendsto_add_atTop_nat N₁).comp hsub_mono.tendsto_atTop
  have hq_const : ∀ z : ℝ, Tendsto (fun i ↦ ∑ m, b_shift (sub i) m * φ m z) atTop
      (𝓝 (∑ m, c m * φ m z)) := fun z ↦ tendsto_sum Finset.univ
    (fun m i ↦ b_shift (sub i) m * φ m z) atTop (fun m ↦ c m * φ m z) fun m _ ↦
      ((continuous_apply m).continuousAt.tendsto.comp hsub_tendsto).mul_const _
  have heq_on_T' : ∀ t ∈ T', ∑ m, c m * φ m t = F' t := fun t ht ↦ by
    obtain ⟨j, hj⟩ := (T'.orderIsoOfFin rfl).surjective ⟨t, ht⟩
    have hjt : t_ord j = t := congrArg Subtype.val hj
    have hcard_pos : 0 < (Finset.univ.filter fun k : Fin M ↦
        0 < k.val ∧ k.val < M - 1 ∧ lamS k = t).card := by
      rw [← hjt, interpLam_fiber_card hK' M m₁ hm₁_pos hm₁_sum a b t_ord j]
      split_ifs <;> [exact mul_pos two_pos hm₁_pos; exact two_pos]
    obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard_pos
    have hS_lim : Tendsto (fun i ↦ S (sub i + N₁) k) atTop (𝓝 t) :=
      (Finset.mem_filter.mp hk).2.2.2 ▸ (hS_tendsto k).comp hsub_atTop
    have ht_mem : t ∈ Set.Icc a b := Set.Ioo_subset_Icc_self (hTsep.mem_Ioo hε ht)
    have hq_lim : Tendsto (fun i ↦ ∑ m, b_shift (sub i) m * φ m (S (sub i + N₁) k))
        atTop (𝓝 (∑ m, c m * φ m t)) := tendsto_sum Finset.univ
      (fun m i ↦ b_shift (sub i) m * φ m (S (sub i + N₁) k)) atTop (fun m ↦ c m * φ m t) fun m _ ↦
        ((continuous_apply m).continuousAt.tendsto.comp hsub_tendsto).mul
          ((hφ.1 m t ht_mem).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr ⟨hS_lim, Eventually.of_forall fun i ↦ hS_mem _ _⟩))
    rw [show (fun i ↦ ∑ m, b_shift (sub i) m * φ m (S (sub i + N₁) k)) =
      fun i ↦ F' (S (sub i + N₁) k) from funext fun i ↦ hb_interp (sub i + N₁) k] at hq_lim
    exact tendsto_nhds_unique hq_lim ((hFcont t ht).tendsto.comp hS_lim)
  refine ⟨c, fun x hx ↦ ?_, heq_on_T'⟩
  have hlim_end : ∀ (k : Fin M) (z : ℝ), (∀ n, S n k = z) → ∑ m, c m * φ m z = F' z :=
    fun k z hz ↦ by
      have hq := hq_const z
      rw [show (fun i ↦ ∑ m, b_shift (sub i) m * φ m z) = fun _ ↦ F' z from funext fun i ↦ by
        simpa [b_shift, hz] using hb_interp (sub i + N₁) k] at hq
      exact (tendsto_const_nhds_iff.mp hq).symm
  by_cases hxa : x = a
  · rw [hxa]; exact (hlim_end ⟨0, by omega⟩ a hS0).ge
  · by_cases hxb : x = b
    · rw [hxb]; exact (hlim_end ⟨M - 1, by omega⟩ b hSM).ge
    · by_cases hxT : x ∈ T'
      · exact (heq_on_T' x hxT).ge
      · obtain ⟨l_x, N₀, hw_x⟩ := hex_witness x
          ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩ hxT
        have hB_pos := (hTstar _ T' l_x x (l_x.insertNth x lamS) hw_x).1
        have hq_gt : ∀ᶠ n in atTop, F' x < ∑ m, b_seq (n + N₀) m * φ m x := by
          filter_upwards [hB_pos] with n hn
          have hdet := det_insert_col_sub_eq φ F' (S (n + N₀)) (b_seq (n + N₀)) l_x
            (l_x.insertNth x (S (n + N₀))) (fun j ↦ Fin.insertNth_apply_succAbove
              (α := fun _ ↦ ℝ) l_x x (S (n + N₀)) j) (hb_interp (n + N₀)) hw_x.odd_singletonIdx
          simp only [Fin.insertNth_apply_same] at hdet; rw [hdet] at hn
          linarith [pos_of_mul_pos_left hn (hA_pos (n + N₀)).le]
        have hq_gt_orig : ∀ᶠ n in atTop, F' x < ∑ m, b_seq n m * φ m x := by
          obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hq_gt
          refine eventually_atTop.mpr ⟨N₂ + N₀, fun n hn ↦ ?_⟩
          simpa [Nat.sub_add_cancel (by omega : N₀ ≤ n)] using hN₂ (n - N₀) (by omega)
        exact ge_of_tendsto (hq_const x) ((hsub_atTop.eventually hq_gt_orig).mono fun _ h ↦ h.le)

end Interpolation

/-! ### 4. Empty-Support Base Case and Quartic Monomial Witness -/

section Witnesses

/-- Every function `F'` bounded above on `[a, b]` (`a < b`) is majorized on `[a, b]` by a linear
combination of any continuous `T`-system `φ` of order `M ≥ 1`. -/
theorem exists_ge_of_isTchebychevSystemOn_empty {M : ℕ} (hM : 1 ≤ M) {a b : ℝ} (hab : a < b)
    {φ : Fin M → ℝ → ℝ} (hφ : IsTchebychevSystemOn φ (Set.Icc a b)) {F' : ℝ → ℝ}
    (hFbdd : BddAbove (F' '' Set.Icc a b)) :
    ∃ c : Fin M → ℝ, ∀ x ∈ Set.Icc a b, F' x ≤ ∑ m, c m * φ m x :=
  exists_ge_empty_aux hM hab hφ hFbdd

private noncomputable def quarticMinorFactor : Fin 5 → ℝ → ℝ → ℝ
  | 0, x₁, x₂ => x₁ * x₂ * (1 - x₁) * (1 - x₂)
  | 1, _, _ => 0
  | 2, x₁, x₂ => -(x₁ ^ 2 * x₂ ^ 2 * (1 - x₁) * (1 - x₂))
  | 3, x₁, x₂ => -(x₁ * x₂ * (1 - x₁) * (1 - x₂) * (x₁ * x₂ + x₁ + x₂))
  | 4, x₁, x₂ => -(x₁ * x₂ * (1 - x₁) * (1 - x₂) * (1 + x₁ + x₂))

private lemma cons_monomial_apply (k : Fin 5) (x : ℝ) :
    (Fin.cons (fun t ↦ t ^ 4) (fun (r : Fin 4) (t : ℝ) ↦ t ^ (r : ℕ)) : Fin 5 → ℝ → ℝ) k x =
      match k.val with | 0 => x ^ 4 | 1 => 1 | 2 => x | 3 => x ^ 2 | _ => x ^ 3 := by
  cases k using Fin.cases with
  | zero => simp
  | succ r => fin_cases r <;> simp only [Fin.cons_succ] <;> simp

private lemma quarticMinor_det_eq (m : Fin 5) (x₁ x₂ : ℝ) :
    (Matrix.of fun (j c : Fin 4) ↦ (Fin.cons (fun x ↦ x ^ 4)
      (fun (r : Fin 4) (x : ℝ) ↦ x ^ (r : ℕ)) : Fin 5 → ℝ → ℝ) (m.succAbove c)
      (![0, x₁, x₂, 1] j)).det = (x₂ - x₁) * quarticMinorFactor m x₁ x₂ := by
  (fin_cases m <;>
    (rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
     simp [quarticMinorFactor, Matrix.det_fin_three, cons_monomial_apply, Fin.succAbove]))
  all_goals ring

/-- For `K = 1`, `M = 4`, and every `ε > 0`, `(x ↦ x ^ 4, (x ↦ x ^ m)_{m < 4})` forms a
`T^*_{1,ε}`-system on `[0, 1]`. -/
theorem isTStarSystemOn_monomial_quartic (ε : ℝ) (hε : 0 < ε) :
    IsTStarSystemOn 1 4 0 1 ε (fun x ↦ x ^ 4) (fun (m : Fin 4) (x : ℝ) ↦ x ^ (m : ℕ)) := by
  intro τ T' l t₀ lam ⟨hτ, hTsep, hTcard, hl0, hlM, _, _, hlam_mem, _, hlam_lim, _⟩
  let φ : Fin 4 → ℝ → ℝ := fun m x ↦ x ^ (m : ℕ)
  let B : ℕ → Matrix (Fin 5) (Fin 5) ℝ := fun n ↦
    Matrix.of fun j k ↦ (Fin.cons (fun x ↦ x ^ 4) φ : Fin 5 → ℝ → ℝ) k (τ n j)
  have hpos : ∀ᶠ n in atTop, 0 < (B n).det := Eventually.of_forall fun n ↦ by
    let σ : Equiv.Perm (Fin 5) :=
      Equiv.swap 3 4 * Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 0 1
    have hσ_sign : (Equiv.Perm.sign σ : ℝ) = 1 := by simp [σ, Equiv.Perm.sign_mul]
    have hB_eq : B n = (Matrix.vandermonde (τ n)).submatrix id σ := by
      ext j k; fin_cases k <;> simp [B, φ, σ, Equiv.swap_apply_def, cons_monomial_apply]
    rw [hB_eq, Matrix.det_permute' σ (Matrix.vandermonde (τ n)), hσ_sign, one_mul,
      Matrix.det_vandermonde]
    exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
      sub_pos.mpr ((hτ n).2.2 (by simpa using Finset.mem_Ioi.mp hj))
  let v : ℕ → Fin 4 → ℝ := fun n j ↦ τ n (l.succAbove j)
  have hv_mono : ∀ n, StrictMono (v n) := fun n ↦ (hτ n).2.2.comp l.strictMono_succAbove
  have hv0 : ∀ n, v n 0 = 0 := fun n ↦ by
    change τ n (l.succAbove ⟨0, by decide⟩) = 0
    rw [succAbove_zero_eq hl0 (by decide : 0 < 4)]; exact (hτ n).1
  have hv3 : ∀ n, v n 3 = 1 := fun n ↦ by
    change τ n (l.succAbove ⟨4 - 1, by decide⟩) = 1
    rw [succAbove_pred_eq hlM (by decide : 0 < 4)]; exact (hτ n).2.1
  have hv_eq_vec : ∀ n, v n = ![0, v n 1, v n 2, 1] := fun n ↦ by
    ext j; fin_cases j <;> simp [hv0 n, hv3 n]
  have hinter : ∀ j : Fin 4, 0 < j.val → j.val < 3 →
      lam (l.succAbove j) ∈ T' ∧ Tendsto (fun n ↦ v n j) atTop (𝓝 (lam (l.succAbove j))) :=
    fun j hj1 hj2 ↦ let hint := succAbove_interior_iff hl0 hlM j
      ⟨hlam_mem _ (hint.1.mpr hj1) (hint.2.mpr hj2) (Fin.succAbove_ne l j),
       hlam_lim _ (hint.1.mpr hj1) (hint.2.mpr hj2) (Fin.succAbove_ne l j)⟩
  let t₁ : ℝ := lam (l.succAbove 1)
  have ht₁_mem : t₁ ∈ T' := (hinter 1 (by decide) (by decide)).1
  have hT_sub : T' = {t₁} := Finset.eq_singleton_iff_unique_mem.mpr ⟨ht₁_mem, fun s hs ↦ by
    by_contra hne
    have : 2 ≤ T'.card := Finset.one_lt_card.mpr ⟨t₁, ht₁_mem, s, hs, Ne.symm hne⟩; omega⟩
  have ht₁_Ioo : t₁ ∈ Set.Ioo 0 1 := hTsep.mem_Ioo hε ht₁_mem
  have hv1_lim : Tendsto (fun n ↦ v n 1) atTop (𝓝 t₁) := (hinter 1 (by decide) (by decide)).2
  have hv2_lim : Tendsto (fun n ↦ v n 2) atTop (𝓝 t₁) := by
    have h2 := hinter 2 (by decide) (by decide)
    have ht₂_eq : lam (l.succAbove 2) = t₁ := Finset.mem_singleton.mp (hT_sub ▸ h2.1)
    exact ht₂_eq ▸ h2.2
  have hminor_eq : ∀ (m : Fin 5) (n : ℕ), ((B n).submatrix l.succAbove m.succAbove).det =
      (v n 2 - v n 1) * quarticMinorFactor m (v n 1) (v n 2) := fun m n ↦ by
    rw [show (B n).submatrix l.succAbove m.succAbove = Matrix.of fun (j c : Fin 4) ↦
        (Fin.cons (fun x ↦ x ^ 4) φ : Fin 5 → ℝ → ℝ) (m.succAbove c) (![0, v n 1, v n 2, 1] j)
      from by ext j c; simp only [B, Matrix.submatrix_apply, Matrix.of_apply]; rw [← hv_eq_vec n]]
    exact quarticMinor_det_eq m (v n 1) (v n 2)
  have hcont_P : ∀ m : Fin 5, Tendsto (fun n ↦ quarticMinorFactor m (v n 1) (v n 2)) atTop
      (𝓝 (quarticMinorFactor m t₁ t₁)) := fun m ↦ by
    have h1 := ((hv1_lim.mul hv2_lim).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hv1_lim)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hv2_lim)
    fin_cases m <;> dsimp [quarticMinorFactor]
    · exact h1
    · exact tendsto_const_nhds
    · exact ((((hv1_lim.pow 2).mul (hv2_lim.pow 2)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hv1_lim)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hv2_lim)).neg
    · exact (h1.mul (((hv1_lim.mul hv2_lim).add hv1_lim).add hv2_lim)).neg
    · exact (h1.mul (((tendsto_const_nhds (x := (1 : ℝ))).add hv1_lim).add hv2_lim)).neg
  refine ⟨hpos, fun m ↦ ?_, fun m m' hm' ↦ ?_⟩
  · rw [show (fun n ↦ ((Matrix.of fun (j k : Fin (4 + 1)) ↦ (Fin.cons (fun x ↦ x ^ 4) φ :
        Fin (4 + 1) → ℝ → ℝ) k (τ n j)).submatrix l.succAbove m.succAbove).det) =
      fun n ↦ (v n 2 - v n 1) * quarticMinorFactor m (v n 1) (v n 2) from funext (hminor_eq m)]
    simpa [sub_self, zero_mul] using (hv2_lim.sub hv1_lim).mul (hcont_P m)
  · by_cases hm'1 : m' = 1
    · subst hm'1; exfalso; obtain ⟨n, hn⟩ := hm'.exists
      rw [hminor_eq 1 n, quarticMinorFactor, mul_zero] at hn; exact hn rfl
    · have hP'_ne : quarticMinorFactor m' t₁ t₁ ≠ 0 := by
        have ht1_0 : 0 < t₁ := ht₁_Ioo.1; have ht1_1 : 0 < 1 - t₁ := sub_pos.mpr ht₁_Ioo.2
        fin_cases m' <;> dsimp [quarticMinorFactor]
        · positivity
        · exact absurd rfl hm'1
        · exact neg_ne_zero.mpr (by positivity)
        · exact neg_ne_zero.mpr (by positivity)
        · exact neg_ne_zero.mpr (by positivity)
      have hev : (fun n ↦ ((B n).submatrix l.succAbove m.succAbove).det /
          ((B n).submatrix l.succAbove m'.succAbove).det) =ᶠ[atTop] fun n ↦
            quarticMinorFactor m (v n 1) (v n 2) / quarticMinorFactor m' (v n 1) (v n 2) :=
        Eventually.of_forall fun n ↦ by
          have hdiff_ne : v n 2 - v n 1 ≠ 0 :=
            (sub_pos.mpr (hv_mono n (by decide : (1 : Fin 4) < 2))).ne'
          dsimp only; rw [hminor_eq m n, hminor_eq m' n, mul_div_mul_left _ _ hdiff_ne]
      exact Asymptotics.isBigO_of_div_tendsto_nhds (hm'.mono fun n hn h0 ↦ (hn h0).elim) _
        (((hcont_P m).div (hcont_P m') hP'_ne).congr' hev.symm)

end Witnesses

end Real
