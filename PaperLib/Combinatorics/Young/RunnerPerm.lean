module

public import PaperLib.Combinatorics.Young.Abacus
public import PaperLib.Combinatorics.Young.FrobeniusSymbol
public import PaperLib.Combinatorics.Young.RimHookRemoval
public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.Data.Finset.Inversions

import TauCeti.Data.Fin.Tuple.Sort
import TauCeti.Data.Finset.Sort
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Macdonald Runner Permutations, Ribbon Decompositions, and Frobenius Asymmetry

This module develops Macdonald's $t$-core and $t$-quotient convention, finite runner counts and
runner-sorting permutations, $t$-ribbon decompositions and $t$-ribbon tileability, and Frobenius
$z$-asymmetric (orthogonal, self-conjugate, and symplectic) Young diagrams:

1. **Macdonald $t$-cores, $t$-quotients, runner counts, and runner-sorting permutations**:
   `YoungDiagram.macdonaldCore`, `YoungDiagram.macdonaldQuotient`, `YoungDiagram.macdonaldQuot`,
   `YoungDiagram.tCoreMacdonaldQuotientEquiv`, `YoungDiagram.runnerCount`, and
   `YoungDiagram.runnerSortPerm`, with exact inversion count and sign formula for the empty diagram.
2. **Ribbon decompositions and $t$-ribbon tileability**:
   `YoungDiagram.RibbonDecomposition`, `YoungDiagram.isRimHook_transpose_iff`, and
   `YoungDiagram.IsRibbonTileable` with reflexivity, containment, and transpose invariance.
3. **Frobenius $z$-asymmetry, orthogonal and symplectic Young diagrams**:
   `YoungDiagram.IsFrobeniusAsymmetric`, `YoungDiagram.IsOrthogonalDiagram`, and
   `YoungDiagram.IsSymplecticDiagram` with transpose duality, uniqueness, cell-weight parity, and
   concrete non-degenerate witnesses.

## Main declarations

- `YoungDiagram.macdonaldCore`, `YoungDiagram.macdonaldQuotient`, `YoungDiagram.macdonaldQuot`,
  `YoungDiagram.tCoreMacdonaldQuotientEquiv`,
  `YoungDiagram.card_eq_card_macdonaldCore_add_mul_sum_macdonaldQuotient`,
  `YoungDiagram.runnerCount`, `YoungDiagram.runnerSortPerm`,
  `YoungDiagram.sign_runnerSortPerm_bot_mul`.
- `YoungDiagram.RibbonDecomposition`, `YoungDiagram.isRimHook_transpose_iff`,
  `YoungDiagram.IsRibbonTileable`, `YoungDiagram.isRibbonTileable_transpose_iff`.
- `YoungDiagram.IsFrobeniusAsymmetric`, `YoungDiagram.IsOrthogonalDiagram`,
  `YoungDiagram.IsSymplecticDiagram`, `YoungDiagram.isFrobeniusAsymmetric_transpose_iff`,
  `YoungDiagram.isFrobeniusAsymmetric_zero_iff`, `YoungDiagram.card_eq_of_isFrobeniusAsymmetric`,
  `YoungDiagram.even_card_of_isOrthogonalDiagram`, `YoungDiagram.even_card_of_isSymplecticDiagram`,
  `YoungDiagram.frobeniusAsymmetry_witnesses`.

## References

* Seamus P. Albion, *Universal characters twisted by roots of unity*, arXiv:2212.07343 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Finset

namespace YoungDiagram

/-! ### Part 1: Macdonald $t$-core, $t$-quotient, runner counts, and runner-sorting permutation -/

section MacdonaldCoreQuotient

/-- The **$t$-core** $\mathrm{core}_t(\mu)$ of a Young diagram `μ`, defined for $1 \le t$ via
`YoungDiagram.pCoreQuotientEquiv` and returning `μ` when $t = 0$. -/
noncomputable def macdonaldCore (t : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  if ht : 1 ≤ t then (pCoreQuotientEquiv t ht μ).1.val else μ

/-- Definitional formula for `YoungDiagram.macdonaldCore`. -/
theorem macdonaldCore_def (t : ℕ) (μ : YoungDiagram) :
    μ.macdonaldCore t = if ht : 1 ≤ t then (pCoreQuotientEquiv t ht μ).1.val else μ := (rfl)

/-- For $1 \le t$, `μ.macdonaldCore t` is a $t$-core Young diagram. -/
theorem isCore_macdonaldCore {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram) :
    (μ.macdonaldCore t).IsCore t := by
  rw [macdonaldCore_def, dite_eq_left ht]
  exact (pCoreQuotientEquiv t ht μ).1.property

/-- At $t = 0$, `μ.macdonaldCore 0 = μ`. -/
@[simp, grind =]
theorem macdonaldCore_zero (μ : YoungDiagram) : μ.macdonaldCore 0 = μ := by
  simp [macdonaldCore_def]

/-- If `μ` is a $t$-core (`1 ≤ t`), then `pCoreQuotientEquiv t ht μ = (⟨μ, hμ⟩, fun _ ↦ ⊥)`. -/
private theorem pCoreQuotientEquiv_of_isCore {t : ℕ} (ht : 1 ≤ t) {μ : YoungDiagram}
    (hμ : μ.IsCore t) :
    pCoreQuotientEquiv t ht μ = (⟨μ, hμ⟩, fun _ ↦ ⊥) := by
  rw [pCoreQuotientEquiv_eq_iff]
  exact ⟨μ.pAbacusCharge t ht,
    fun r ↦ abacusRunner_eq_shiftedBetaSet_bot_of_isCore t ht hμ r,
    fun r ↦ abacusRunner_eq_shiftedBetaSet_bot_of_isCore t ht hμ r⟩

/-- The $t$-core of the empty Young diagram `⊥` is `⊥`. -/
@[simp, grind =]
theorem macdonaldCore_bot (t : ℕ) : (⊥ : YoungDiagram).macdonaldCore t = ⊥ := by
  by_cases ht : 1 ≤ t
  · rw [macdonaldCore_def, dite_eq_left ht, pCoreQuotientEquiv_of_isCore ht (isCore_bot t)]
  · simp [macdonaldCore_def, ht]

/-- If `μ` is already a $t$-core, then `μ.macdonaldCore t = μ`. -/
theorem macdonaldCore_of_isCore {t : ℕ} {μ : YoungDiagram} (hμ : μ.IsCore t) :
    μ.macdonaldCore t = μ := by
  by_cases ht : 1 ≤ t
  · rw [macdonaldCore_def, dite_eq_left ht, pCoreQuotientEquiv_of_isCore ht hμ]
  · simp [macdonaldCore_def, ht]

/-- Taking the $t$-core is idempotent: `(μ.macdonaldCore t).macdonaldCore t = μ.macdonaldCore t`. -/
@[simp, grind =]
theorem macdonaldCore_macdonaldCore (t : ℕ) (μ : YoungDiagram) :
    (μ.macdonaldCore t).macdonaldCore t = μ.macdonaldCore t := by
  by_cases ht : 1 ≤ t
  · exact macdonaldCore_of_isCore (isCore_macdonaldCore ht μ)
  · simp [macdonaldCore_def, ht]

/-- Every Young diagram has $1$-core equal to `⊥`. -/
@[simp, grind =]
theorem macdonaldCore_one (μ : YoungDiagram) : μ.macdonaldCore 1 = ⊥ :=
  isCore_one_iff.mp (isCore_macdonaldCore le_rfl μ)

/-- Helper index map implementing Macdonald's cyclic convention $r \mapsto (r + 1) \bmod t$
on `Fin t`. -/
def macdonaldToAbacusIdx {t : ℕ} (r : Fin t) : Fin t :=
  ⟨(r.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩

/-- Inverse index map of `macdonaldToAbacusIdx` on `Fin t`. -/
def abacusToMacdonaldIdx {t : ℕ} (s : Fin t) : Fin t :=
  ⟨(s.val + t - 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)⟩

/-- Cyclic index equivalence `r ↦ (r + 1) % t` between Macdonald $t$-quotient indices and
James–Kerber abacus runner indices. -/
def macdonaldIdxEquiv (t : ℕ) : Fin t ≃ Fin t where
  toFun := macdonaldToAbacusIdx
  invFun := abacusToMacdonaldIdx
  left_inv r := by
    ext
    dsimp [macdonaldToAbacusIdx, abacusToMacdonaldIdx]
    have hr : r.val < t := r.isLt
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with h | h
    · have hr1 : r.val + 1 = t := h
      have hm : (r.val + 1) % t = 0 := by rw [hr1, Nat.mod_self]
      rw [hm, zero_add, Nat.mod_eq_of_lt (by omega : t - 1 < t)]
      omega
    · rw [Nat.mod_eq_of_lt h, show r.val + 1 + t - 1 = r.val + t by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  right_inv s := by
    ext
    dsimp [macdonaldToAbacusIdx, abacusToMacdonaldIdx]
    have hs : s.val < t := s.isLt
    rw [Nat.mod_add_mod]
    by_cases hs0 : s.val = 0
    · rw [hs0, zero_add, Nat.sub_add_cancel (Nat.pos_of_ne_zero (by omega)), Nat.mod_self]
    · have : s.val + t - 1 + 1 = s.val + t := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hs]

/-- The **Macdonald $r$-th $t$-quotient** $\mu^{(r)}$ of a Young diagram `μ` for `r : Fin t`,
defined as the `(r + 1) % t`-th James–Kerber abacus runner diagram of `μ`. -/
noncomputable def macdonaldQuotient (t : ℕ) (μ : YoungDiagram) (r : Fin t) : YoungDiagram :=
  (pCoreQuotientEquiv t (Nat.one_le_of_lt r.isLt) μ).2 (macdonaldIdxEquiv t r)

/-- Definitional formula for `YoungDiagram.macdonaldQuotient`. -/
theorem macdonaldQuotient_def (t : ℕ) (μ : YoungDiagram) (r : Fin t) :
    μ.macdonaldQuotient t r =
      (pCoreQuotientEquiv t (Nat.one_le_of_lt r.isLt) μ).2 (macdonaldIdxEquiv t r) := (rfl)

/-- Every Macdonald $t$-quotient diagram of `⊥` is `⊥`. -/
@[simp, grind =]
theorem macdonaldQuotient_bot (t : ℕ) (r : Fin t) :
    (⊥ : YoungDiagram).macdonaldQuotient t r = ⊥ := by
  rw [macdonaldQuotient_def, pCoreQuotientEquiv_of_isCore (Nat.one_le_of_lt r.isLt) (isCore_bot t)]

/-- Every Macdonald $t$-quotient diagram of a $t$-core `μ` is `⊥`. -/
theorem macdonaldQuotient_of_isCore {t : ℕ} {μ : YoungDiagram} (hμ : μ.IsCore t) (r : Fin t) :
    μ.macdonaldQuotient t r = ⊥ := by
  rw [macdonaldQuotient_def, pCoreQuotientEquiv_of_isCore (Nat.one_le_of_lt r.isLt) hμ]

/-- Periodic $\mathbb{N}$-indexed **Macdonald $r$-th $t$-quotient** $\mu^{(r)}$: equals
`μ.macdonaldQuotient t ⟨r % t, _⟩` for `1 ≤ t` and `⊥` for `t = 0`. -/
noncomputable def macdonaldQuot (t : ℕ) (μ : YoungDiagram) (r : ℕ) : YoungDiagram :=
  if ht : 1 ≤ t then μ.macdonaldQuotient t ⟨r % t, Nat.mod_lt r ht⟩ else ⊥

/-- Definitional formula for `YoungDiagram.macdonaldQuot`. -/
theorem macdonaldQuot_def (t : ℕ) (μ : YoungDiagram) (r : ℕ) :
    μ.macdonaldQuot t r =
      if ht : 1 ≤ t then μ.macdonaldQuotient t ⟨r % t, Nat.mod_lt r ht⟩ else ⊥ := (rfl)

/-- Evaluation of `YoungDiagram.macdonaldQuot` at `r.1` for `r : Fin t` equals
`YoungDiagram.macdonaldQuotient`. -/
@[simp, grind =]
theorem macdonaldQuot_val (t : ℕ) (μ : YoungDiagram) (r : Fin t) :
    μ.macdonaldQuot t r.val = μ.macdonaldQuotient t r := by
  rw [macdonaldQuot_def, dite_eq_left (Nat.one_le_of_lt r.isLt)]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt r.isLt)

/-- Periodicity modulo `t` of `YoungDiagram.macdonaldQuot`. -/
@[simp, grind =]
theorem macdonaldQuot_mod (t : ℕ) (μ : YoungDiagram) (r : ℕ) :
    μ.macdonaldQuot t (r % t) = μ.macdonaldQuot t r := by
  by_cases ht : 1 ≤ t
  · simp only [macdonaldQuot_def, dite_eq_left ht, Nat.mod_mod]
  · simp [macdonaldQuot_def, ht]

/-- At $t = 0$, `μ.macdonaldQuot 0 r = ⊥`. -/
@[simp, grind =]
theorem macdonaldQuot_zero (μ : YoungDiagram) (r : ℕ) : μ.macdonaldQuot 0 r = ⊥ := by
  simp [macdonaldQuot_def]

/-- Every Macdonald $t$-quotient diagram of `⊥` is `⊥`. -/
@[simp, grind =]
theorem macdonaldQuot_bot (t r : ℕ) : (⊥ : YoungDiagram).macdonaldQuot t r = ⊥ := by
  by_cases ht : 1 ≤ t
  · rw [macdonaldQuot_def, dite_eq_left ht, macdonaldQuotient_bot]
  · simp [macdonaldQuot_def, ht]

/-- Every Macdonald $t$-quotient diagram of a $t$-core `μ` is `⊥`. -/
theorem macdonaldQuot_of_isCore {t : ℕ} {μ : YoungDiagram} (hμ : μ.IsCore t) (r : ℕ) :
    μ.macdonaldQuot t r = ⊥ := by
  by_cases ht : 1 ≤ t
  · rw [macdonaldQuot_def, dite_eq_left ht]
    exact macdonaldQuotient_of_isCore hμ _
  · simp [macdonaldQuot_def, ht]

/-- **Bundled Macdonald $t$-core / $t$-quotient equivalence** for $1 \le t$, reindexing
`YoungDiagram.pCoreQuotientEquiv` along Macdonald's cyclic runner convention `r ↦ (r + 1) % t`. -/
noncomputable def tCoreMacdonaldQuotientEquiv (t : ℕ) (ht : 1 ≤ t) :
    YoungDiagram ≃ {μ : YoungDiagram // μ.IsCore t} × (Fin t → YoungDiagram) :=
  (pCoreQuotientEquiv t ht).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (macdonaldIdxEquiv t).symm (Equiv.refl _)))

@[simp, grind =]
theorem tCoreMacdonaldQuotientEquiv_fst (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) :
    ((tCoreMacdonaldQuotientEquiv t ht μ).1 : YoungDiagram) = μ.macdonaldCore t := by
  rw [tCoreMacdonaldQuotientEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst,
    Equiv.refl_apply, macdonaldCore_def, dite_eq_left ht]

@[simp, grind =]
theorem tCoreMacdonaldQuotientEquiv_snd (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) (r : Fin t) :
    (tCoreMacdonaldQuotientEquiv t ht μ).2 r = μ.macdonaldQuotient t r := by
  simp only [tCoreMacdonaldQuotientEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_snd,
    Equiv.arrowCongr_apply, Equiv.symm_symm, macdonaldQuotient_def]
  rfl

@[simp, grind =]
theorem macdonaldCore_tCoreMacdonaldQuotientEquiv_symm (t : ℕ) (ht : 1 ≤ t)
    (x : {μ : YoungDiagram // μ.IsCore t} × (Fin t → YoungDiagram)) :
    ((tCoreMacdonaldQuotientEquiv t ht).symm x).macdonaldCore t = x.1.val := by
  have h : (tCoreMacdonaldQuotientEquiv t ht ((tCoreMacdonaldQuotientEquiv t ht).symm x)).1 = x.1 :=
    congrArg Prod.fst ((tCoreMacdonaldQuotientEquiv t ht).apply_symm_apply x)
  rw [← tCoreMacdonaldQuotientEquiv_fst t ht ((tCoreMacdonaldQuotientEquiv t ht).symm x)]
  exact congrArg Subtype.val h

@[simp, grind =]
theorem macdonaldQuotient_tCoreMacdonaldQuotientEquiv_symm (t : ℕ) (ht : 1 ≤ t)
    (x : {μ : YoungDiagram // μ.IsCore t} × (Fin t → YoungDiagram)) (r : Fin t) :
    ((tCoreMacdonaldQuotientEquiv t ht).symm x).macdonaldQuotient t r = x.2 r := by
  rw [← tCoreMacdonaldQuotientEquiv_snd t ht ((tCoreMacdonaldQuotientEquiv t ht).symm x) r,
    Equiv.apply_symm_apply]

/-- **Weight identity for the Macdonald $t$-core / $t$-quotient decomposition**: for every
$1 \le t$ and every Young diagram `μ`, $|\mu| = |\mathrm{core}_t(\mu)| + t \sum_{r = 0}^{t - 1}
|\mu^{(r)}|$. -/
theorem card_eq_card_macdonaldCore_add_mul_sum_macdonaldQuotient {t : ℕ} (ht : 1 ≤ t)
    (μ : YoungDiagram) :
    μ.card = (μ.macdonaldCore t).card + t * ∑ r : Fin t, (μ.macdonaldQuotient t r).card := by
  have h := card_eq_card_pCore_add_mul_sum_pQuotient t ht μ
  rw [macdonaldCore_def, dite_eq_left ht]
  rw [h]
  congr 2
  refine (Fintype.sum_equiv (macdonaldIdxEquiv t) _ _ fun r ↦ ?_).symm
  rfl

/-- `Finset.range t` variant of the Macdonald weight identity using `YoungDiagram.macdonaldQuot`. -/
theorem card_eq_card_macdonaldCore_add_mul_sum_macdonaldQuot {t : ℕ} (ht : 1 ≤ t)
    (μ : YoungDiagram) :
    μ.card = (μ.macdonaldCore t).card + t * ∑ r ∈ Finset.range t, (μ.macdonaldQuot t r).card := by
  rw [card_eq_card_macdonaldCore_add_mul_sum_macdonaldQuotient ht μ, ← Fin.sum_univ_eq_sum_range]
  simp_rw [macdonaldQuot_val]

end MacdonaldCoreQuotient

section RunnerCountAndPerm

/-- The **finite runner count** $m_r(\mu; N) = |\{i < N \mid \beta_i(\mu, N) \equiv r \pmod t\}|$
of a Young diagram `μ` at row bound `N` and residue `r` modulo `t`. -/
def runnerCount (t : ℕ) (μ : YoungDiagram) (N r : ℕ) : ℕ :=
  ((Finset.range N).filter fun i ↦ μ.betaNumber N i % t = r).card

/-- Definitional formula for `YoungDiagram.runnerCount`. -/
theorem runnerCount_def (t : ℕ) (μ : YoungDiagram) (N r : ℕ) :
    μ.runnerCount t N r = ((Finset.range N).filter fun i ↦ μ.betaNumber N i % t = r).card := (rfl)

@[simp, grind =]
theorem runnerCount_zero_bound (t : ℕ) (μ : YoungDiagram) (r : ℕ) :
    μ.runnerCount t 0 r = 0 := by
  simp [runnerCount_def]

/-- Sum of finite runner counts over all residues `0 ≤ r < t` equals `N` (when `1 ≤ t`). -/
theorem sum_runnerCount {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram) (N : ℕ) :
    ∑ r ∈ Finset.range t, μ.runnerCount t N r = N := by
  simp only [runnerCount_def]
  rw [← Finset.card_biUnion]
  · have hunion : (Finset.range t).biUnion
        (fun r ↦ (Finset.range N).filter fun i ↦ μ.betaNumber N i % t = r) = Finset.range N := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hi, _⟩ ↦ hi, fun hi ↦ ⟨_, Nat.mod_lt _ ht, hi, rfl⟩⟩
    rw [hunion, Finset.card_range]
  · intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter] at hi₁ hi₂
    exact hne (hi₁.2.symm.trans hi₂.2)

/-- The **$t$-runner-sorting permutation** $w_t(\mu; N) \in \mathfrak{S}_N$, sorting indices
`i : Fin N` lexicographically by `(μ.betaNumber N i % t, (i : ℕ))`. -/
def runnerSortPerm (t : ℕ) (μ : YoungDiagram) (N : ℕ) : Equiv.Perm (Fin N) :=
  Tuple.sort fun i : Fin N ↦ toLex (μ.betaNumber N i % t, (i : ℕ))

/-- Definitional formula for `YoungDiagram.runnerSortPerm`. -/
theorem runnerSortPerm_def (t : ℕ) (μ : YoungDiagram) (N : ℕ) :
    μ.runnerSortPerm t N = Tuple.sort fun i : Fin N ↦ toLex (μ.betaNumber N i % t, (i : ℕ)) :=
  (rfl)

/-- The key function `(μ.betaNumber N i % t, i)` is injective on `Fin N`. -/
private theorem runnerKey_injective (t : ℕ) (μ : YoungDiagram) (N : ℕ) :
    Function.Injective (fun i : Fin N ↦ toLex (μ.betaNumber N i % t, (i : ℕ))) := by
  intro i j hij
  have h := congrArg (fun x ↦ (ofLex x).2) hij
  exact Fin.ext h

/-- The key sequence sorted by `μ.runnerSortPerm t N` is strictly monotone in the lexicographic
order. -/
theorem strictMono_runnerKey_comp_runnerSortPerm (t : ℕ) (μ : YoungDiagram) (N : ℕ) :
    StrictMono
      ((fun i : Fin N ↦ toLex (μ.betaNumber N i % t, (i : ℕ))) ∘ μ.runnerSortPerm t N) :=
  (Tuple.monotone_sort _).strictMono_of_injective
    ((runnerKey_injective t μ N).comp (μ.runnerSortPerm t N).injective)

/-- Residue monotonicity of `μ.runnerSortPerm t N`: if `j₁ ≤ j₂`, then
`μ.betaNumber N (w j₁) % t ≤ μ.betaNumber N (w j₂) % t`. -/
theorem mod_betaNumber_runnerSortPerm_mono (t : ℕ) (μ : YoungDiagram) (N : ℕ) :
    Monotone (fun j : Fin N ↦ μ.betaNumber N (μ.runnerSortPerm t N j) % t) := by
  intro j₁ j₂ hj
  have h := Tuple.monotone_sort (fun i : Fin N ↦ toLex (μ.betaNumber N i % t, (i : ℕ))) hj
  exact (Prod.Lex.toLex_le_toLex'.mp h).1

/-- Strict index monotonicity on equal-residue blocks: if `j₁ < j₂` map to the same residue
modulo `t`, then `(w j₁ : ℕ) < (w j₂ : ℕ)`. -/
theorem val_runnerSortPerm_lt_of_mod_eq {t : ℕ} {μ : YoungDiagram} {N : ℕ} {j₁ j₂ : Fin N}
    (hj : j₁ < j₂)
    (hmod : μ.betaNumber N (μ.runnerSortPerm t N j₁) % t =
      μ.betaNumber N (μ.runnerSortPerm t N j₂) % t) :
    (μ.runnerSortPerm t N j₁ : ℕ) < (μ.runnerSortPerm t N j₂ : ℕ) := by
  have h := strictMono_runnerKey_comp_runnerSortPerm t μ N hj
  exact (Prod.Lex.toLex_lt_toLex'.mp h).2 hmod

/-- Strict beta-number decrease on equal-residue blocks: if `j₁ < j₂` map to the same residue
modulo `t`, then `μ.betaNumber N (w j₂) < μ.betaNumber N (w j₁)`. -/
theorem betaNumber_runnerSortPerm_lt_of_mod_eq {t : ℕ} {μ : YoungDiagram} {N : ℕ} {j₁ j₂ : Fin N}
    (hj : j₁ < j₂)
    (hmod : μ.betaNumber N (μ.runnerSortPerm t N j₁) % t =
      μ.betaNumber N (μ.runnerSortPerm t N j₂) % t) :
    μ.betaNumber N (μ.runnerSortPerm t N j₂) < μ.betaNumber N (μ.runnerSortPerm t N j₁) :=
  μ.betaNumber_lt_betaNumber (val_runnerSortPerm_lt_of_mod_eq hj hmod)
    (μ.runnerSortPerm t N j₂).isLt

/-- Uniqueness characterization of `μ.runnerSortPerm t N`: any permutation `w` of `Fin N` making
`j ↦ toLex (μ.betaNumber N (w j) % t, (w j : ℕ))` monotone (or strictly monotone) equals
`μ.runnerSortPerm t N`. -/
theorem eq_runnerSortPerm_iff {t : ℕ} {μ : YoungDiagram} {N : ℕ} {w : Equiv.Perm (Fin N)} :
    w = μ.runnerSortPerm t N ↔
      StrictMono (fun j : Fin N ↦ toLex (μ.betaNumber N (w j) % t, (w j : ℕ))) := by
  rw [runnerSortPerm_def, Tuple.eq_sort_iff]
  refine ⟨fun ⟨hmono, hstab⟩ j₁ j₂ hj ↦ ?_, fun hsm ↦ ⟨hsm.monotone, fun j₁ j₂ hj hle ↦ ?_⟩⟩
  · have hle : toLex (μ.betaNumber N (w j₁) % t, (w j₁ : ℕ)) ≤
        toLex (μ.betaNumber N (w j₂) % t, (w j₂ : ℕ)) := hmono hj.le
    exact lt_of_le_of_ne hle fun heq ↦ hj.ne (w.injective (runnerKey_injective t μ N heq))
  · rcases hj.lt_or_eq with hlt | rfl
    · have h1 : toLex (μ.betaNumber N (w j₁) % t, (w j₁ : ℕ)) <
          toLex (μ.betaNumber N (w j₂) % t, (w j₂ : ℕ)) := hsm hlt
      exact absurd hle h1.ne
    · exact le_rfl

/-- Characterization of `w = μ.runnerSortPerm t N` via residue monotonicity and equal-residue index
monotonicity. -/
theorem eq_runnerSortPerm_iff_mod_mono {t : ℕ} {μ : YoungDiagram} {N : ℕ}
    {w : Equiv.Perm (Fin N)} :
    w = μ.runnerSortPerm t N ↔
      Monotone (fun j : Fin N ↦ μ.betaNumber N (w j) % t) ∧
      ∀ j₁ j₂ : Fin N, j₁ < j₂ →
        μ.betaNumber N (w j₁) % t = μ.betaNumber N (w j₂) % t → (w j₁ : ℕ) < (w j₂ : ℕ) := by
  rw [eq_runnerSortPerm_iff]
  refine ⟨fun h ↦ ⟨fun j₁ j₂ hj ↦ (Prod.Lex.toLex_le_toLex'.mp (h.monotone hj)).1,
    fun j₁ j₂ hj hmod ↦ (Prod.Lex.toLex_lt_toLex'.mp (h hj)).2 hmod⟩,
    fun ⟨hm, hlt⟩ j₁ j₂ hj ↦ ?_⟩
  rw [Prod.Lex.toLex_lt_toLex']
  exact ⟨hm hj.le, fun hmod ↦ hlt j₁ j₂ hj hmod⟩

/-- The inverse of `μ.runnerSortPerm t N` sends `i : Fin N` to the count of indices `i'` strictly
preceding `i` in the lexicographic `(residue, index)` order. -/
theorem val_runnerSortPerm_symm_apply (t : ℕ) (μ : YoungDiagram) (N : ℕ) (i : Fin N) :
    ((μ.runnerSortPerm t N).symm i : ℕ) =
      ((Finset.univ : Finset (Fin N)).filter fun i' : Fin N ↦
        μ.betaNumber N i' % t < μ.betaNumber N i % t ∨
          (μ.betaNumber N i' % t = μ.betaNumber N i % t ∧ (i' : ℕ) < (i : ℕ))).card := by
  rw [runnerSortPerm_def, Tuple.val_sort_symm_apply (k := i) fun _ h ↦ runnerKey_injective t μ N h]
  simp [Prod.Lex.toLex_lt_toLex]

/-- The finite set of indices `< N` whose bounded $\beta$-number has residue `r` modulo `t`. -/
def runnerIndexSet (t : ℕ) (μ : YoungDiagram) (N r : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun i ↦ μ.betaNumber N i % t = r

/-- Definitional formula for `YoungDiagram.runnerIndexSet`. -/
theorem runnerIndexSet_def (t : ℕ) (μ : YoungDiagram) (N r : ℕ) :
    μ.runnerIndexSet t N r = (Finset.range N).filter fun i ↦ μ.betaNumber N i % t = r := (rfl)

@[simp, grind =]
theorem mem_runnerIndexSet_iff {t : ℕ} {μ : YoungDiagram} {N r i : ℕ} :
    i ∈ μ.runnerIndexSet t N r ↔ i < N ∧ μ.betaNumber N i % t = r := by
  simp [runnerIndexSet_def]

@[simp, grind =]
theorem card_runnerIndexSet (t : ℕ) (μ : YoungDiagram) (N r : ℕ) :
    (μ.runnerIndexSet t N r).card = μ.runnerCount t N r := (rfl)

/-- For `1 ≤ t`, the residue of `μ.betaNumber N (μ.runnerSortPerm t N j)` equals `r` if and
only if `j` lies in the `r`-th contiguous block `[∑_{s < r} m_s, ∑_{s ≤ r} m_s)`. -/
theorem mem_block_iff_mod_eq (t : ℕ) (μ : YoungDiagram) (N r : ℕ) (j : Fin N) :
    μ.betaNumber N (μ.runnerSortPerm t N j) % t = r ↔
      (∑ s ∈ Finset.range r, μ.runnerCount t N s) ≤ (j : ℕ) ∧
        (j : ℕ) < ∑ s ∈ Finset.range (r + 1), μ.runnerCount t N s := by
  set w := μ.runnerSortPerm t N
  have hlt_iff (a : ℕ) :
      (j : ℕ) < ∑ s ∈ Finset.range a, μ.runnerCount t N s ↔
        μ.betaNumber N (w j) % t < a := by
    have hcard_nat : ∑ s ∈ Finset.range a, μ.runnerCount t N s =
        ((Finset.range N).filter fun i ↦ μ.betaNumber N i % t < a).card := by
      simp only [runnerCount_def]
      rw [← Finset.card_biUnion]
      · congr 1
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun ⟨s, hs, hiN, hmod⟩ ↦ ⟨hiN, hmod ▸ hs⟩,
          fun ⟨hiN, hlt⟩ ↦ ⟨_, hlt, hiN, rfl⟩⟩
      · intro s₁ _ s₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro i hi₁ hi₂
        simp only [Finset.mem_filter] at hi₁ hi₂
        exact hne (hi₁.2.symm.trans hi₂.2)
    have hcard_fin : ((Finset.range N).filter fun i ↦ μ.betaNumber N i % t < a).card =
        ((Finset.univ : Finset (Fin N)).filter fun k ↦ μ.betaNumber N (w k) % t < a).card := by
      refine Finset.card_bij
        (fun i hi ↦ w.symm ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
        (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun k hk ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simpa [Equiv.apply_symm_apply] using hi.2
      · have := congrArg Fin.val (w.symm.injective heq)
        exact this
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        refine ⟨(w k : ℕ), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (w k).isLt, hk⟩, ?_⟩
        simp
    rw [hcard_nat, hcard_fin]
    exact (Tuple.lt_card_lt_iff_apply_lt_of_monotone (mod_betaNumber_runnerSortPerm_mono t μ N))
  have h1 := hlt_iff r
  have h2 := hlt_iff (r + 1)
  omega

/-- Block-offset enumeration of `μ.runnerIndexSet t N r`: for `k < μ.runnerCount t N r`, the
`k`-th smallest element of `μ.runnerIndexSet t N r` equals
`(μ.runnerSortPerm t N ⟨(∑ s ∈ Finset.range r, μ.runnerCount t N s) + k, _⟩ : ℕ)`. -/
theorem runnerSortPerm_block_offset_eq_orderEmbOfFin (t : ℕ) (μ : YoungDiagram) (N r : ℕ)
    (hsum : ∑ s ∈ Finset.range (r + 1), μ.runnerCount t N s ≤ N)
    {k : ℕ} (hk : k < μ.runnerCount t N r) :
    (μ.runnerSortPerm t N
        ⟨(∑ s ∈ Finset.range r, μ.runnerCount t N s) + k, by
          rw [Finset.sum_range_succ] at hsum; omega⟩ : ℕ) =
      (μ.runnerIndexSet t N r).orderEmbOfFin (card_runnerIndexSet t μ N r) ⟨k, hk⟩ := by
  let off : ℕ := ∑ s ∈ Finset.range r, μ.runnerCount t N s
  have hbound (m : Fin (μ.runnerCount t N r)) : off + m.val < N := by
    rw [Finset.sum_range_succ] at hsum; omega
  let f : Fin (μ.runnerCount t N r) → ℕ := fun m ↦
    (μ.runnerSortPerm t N ⟨off + m.val, hbound m⟩ : ℕ)
  have hf_mem : ∀ m : Fin (μ.runnerCount t N r), f m ∈ μ.runnerIndexSet t N r := fun m ↦ by
    rw [mem_runnerIndexSet_iff]
    refine ⟨(μ.runnerSortPerm t N ⟨off + m.val, hbound m⟩).isLt, ?_⟩
    rw [mem_block_iff_mod_eq, Finset.sum_range_succ]
    exact ⟨Nat.le_add_right _ _, by dsimp [off]; omega⟩
  have hf_sm : StrictMono f := fun m₁ m₂ hm ↦ by
    have hm' : (⟨off + m₁.val, hbound m₁⟩ : Fin N) < ⟨off + m₂.val, hbound m₂⟩ := by
      simp [Fin.lt_def, hm]
    have hmod₁ : μ.betaNumber N (μ.runnerSortPerm t N ⟨off + m₁.val, hbound m₁⟩) % t = r := by
      rw [mem_block_iff_mod_eq, Finset.sum_range_succ]
      exact ⟨Nat.le_add_right _ _, by dsimp [off]; omega⟩
    have hmod₂ : μ.betaNumber N (μ.runnerSortPerm t N ⟨off + m₂.val, hbound m₂⟩) % t = r := by
      rw [mem_block_iff_mod_eq, Finset.sum_range_succ]
      exact ⟨Nat.le_add_right _ _, by dsimp [off]; omega⟩
    exact val_runnerSortPerm_lt_of_mod_eq hm' (hmod₁.trans hmod₂.symm)
  have huniq : f = ⇑((μ.runnerIndexSet t N r).orderEmbOfFin (card_runnerIndexSet t μ N r)) :=
    Finset.orderEmbOfFin_unique (card_runnerIndexSet t μ N r) hf_mem hf_sm
  exact congrFun huniq ⟨k, hk⟩

/-- For `1 ≤ t`, the hypothesis `∑ s ∈ Finset.range (r + 1), μ.runnerCount t N s ≤ N` holds
automatically whenever `r < t`. -/
theorem sum_runnerCount_le_of_lt {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram) (N r : ℕ) (hr : r < t) :
    ∑ s ∈ Finset.range (r + 1), μ.runnerCount t N s ≤ N := by
  calc ∑ s ∈ Finset.range (r + 1), μ.runnerCount t N s
      ≤ ∑ s ∈ Finset.range t, μ.runnerCount t N s :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hr)
    _ = N := sum_runnerCount ht μ N

/-- For `1 ≤ t` and `r < t`, the `k`-th smallest index in `μ.runnerIndexSet t N r` equals
`(μ.runnerSortPerm t N ⟨(∑ s ∈ Finset.range r, μ.runnerCount t N s) + k, _⟩ : ℕ)`. -/
theorem runnerSortPerm_block_offset_eq_orderEmbOfFin_of_lt {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram)
    (N r : ℕ) (hr : r < t) {k : ℕ} (hk : k < μ.runnerCount t N r) :
    (μ.runnerSortPerm t N
        ⟨(∑ s ∈ Finset.range r, μ.runnerCount t N s) + k, by
          have := sum_runnerCount_le_of_lt ht μ N r hr
          rw [Finset.sum_range_succ] at this; omega⟩ : ℕ) =
      (μ.runnerIndexSet t N r).orderEmbOfFin (card_runnerIndexSet t μ N r) ⟨k, hk⟩ :=
  runnerSortPerm_block_offset_eq_orderEmbOfFin t μ N r (sum_runnerCount_le_of_lt ht μ N r hr) hk

/-- Exact inversion count of `(⊥ : YoungDiagram).runnerSortPerm t (n * t)` for `1 ≤ t`:
`((⊥).runnerSortPerm t (n * t))` orders residue classes from `t - 1` down to `0` across `n`
blocks, giving `Nat.choose (n + 1) 2 * Nat.choose t 2` inversions. -/
theorem card_inversions_runnerSortPerm_bot_mul {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    ((Finset.univ : Finset (Fin (n * t))).inversions
        ((⊥ : YoungDiagram).runnerSortPerm t (n * t))).card =
      Nat.choose (n + 1) 2 * Nat.choose t 2 := by
  set N := n * t
  set w := (⊥ : YoungDiagram).runnerSortPerm t N
  have hbeta (i : Fin N) : (⊥ : YoungDiagram).betaNumber N i = N - 1 - (i : ℕ) := by
    rw [betaNumber_def, rowLen_bot, zero_add]
  have hres (i : Fin N) : (⊥ : YoungDiagram).betaNumber N i % t = (t - 1 - (i : ℕ) % t) := by
    rw [hbeta i]
    have hlt : (i : ℕ) < n * t := i.isLt
    have hq_lt : (i : ℕ) / t < n := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hdm : (i : ℕ) / t * t + (i : ℕ) % t = (i : ℕ) := Nat.div_add_mod' (i : ℕ) t
    have hm : (i : ℕ) % t < t := Nat.mod_lt _ ht
    have hnpos : 1 ≤ n := Nat.pos_of_ne_zero fun hn ↦ by subst hn; simp [N] at hlt
    have hdiv : n * t - 1 - (i : ℕ) = (n - 1 - (i : ℕ) / t) * t + (t - 1 - (i : ℕ) % t) := by
      zify [show (i : ℕ) ≤ n * t - 1 by omega, show 1 ≤ n * t by exact Nat.mul_pos hnpos ht,
        show (i : ℕ) / t ≤ n - 1 by omega, hnpos,
        show (i : ℕ) % t ≤ t - 1 by omega, ht]
      have hdm' : ((i : ℕ) / t : ℤ) * (t : ℤ) + ((i : ℕ) % t : ℤ) = ((i : ℕ) : ℤ) := by
        exact_mod_cast hdm
      linarith
    rw [hdiv, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hinj_inv :
      ((Finset.univ : Finset (Fin N)).inversions w).card =
        ((Finset.univ : Finset (Fin N × Fin N)).filter fun p : Fin N × Fin N ↦
          p.1 < p.2 ∧ (p.1 : ℕ) % t < (p.2 : ℕ) % t).card := by
    refine Finset.card_bij (fun p _ ↦ (w p.2, w p.1)) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_)
    · rw [Finset.mem_inversions] at hp
      rcases hp with ⟨_, _, h12, h21⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨h21, ?_⟩
      have hk := strictMono_runnerKey_comp_runnerSortPerm t ⊥ N h12
      simp only [Function.comp_apply, Prod.Lex.toLex_lt_toLex] at hk
      change _ < _ ∨ _ at hk
      rw [hres (w p.1), hres (w p.2)] at hk
      have h1 : (w p.1 : ℕ) % t < t := Nat.mod_lt _ ht
      have h2 : (w p.2 : ℕ) % t < t := Nat.mod_lt _ ht
      rcases hk with hlt | ⟨_, hval⟩
      · omega
      · exact absurd hval (not_lt.mpr h21.le)
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext (w.injective h.2) (w.injective h.1)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(w.symm q.2, w.symm q.1), ?_, by simp⟩
      rw [Finset.mem_inversions]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_, by simpa using hq.1⟩
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
      · exact hq.1.ne (w.symm.injective heq)
      · have hk := strictMono_runnerKey_comp_runnerSortPerm t ⊥ N hlt
        simp only [Function.comp_apply, Prod.Lex.toLex_lt_toLex] at hk
        change _ < _ ∨ _ at hk
        rw [hres (w (w.symm q.2)), hres (w (w.symm q.1)), Equiv.apply_symm_apply,
          Equiv.apply_symm_apply] at hk
        have h1 : (q.1 : ℕ) % t < t := Nat.mod_lt _ ht
        have h2 : (q.2 : ℕ) % t < t := Nat.mod_lt _ ht
        rcases hk with hlt' | ⟨_, hval⟩
        · omega
        · have hqval : (q.1 : ℕ) < (q.2 : ℕ) := hq.1
          omega
  rw [hinj_inv]
  have hbij2 :
      ((Finset.univ : Finset (Fin N × Fin N)).filter fun p : Fin N × Fin N ↦
          p.1 < p.2 ∧ (p.1 : ℕ) % t < (p.2 : ℕ) % t).card =
        ((Finset.univ : Finset (Fin n × Fin n)).filter (fun q ↦ q.1 ≤ q.2)).card *
          ((Finset.univ : Finset (Fin t × Fin t)).filter (fun r ↦ r.1 < r.2)).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij
      (fun p _ ↦
        ((⟨(p.1 : ℕ) / t, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact p.1.isLt)⟩,
          ⟨(p.2 : ℕ) / t, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact p.2.isLt)⟩),
         (⟨(p.1 : ℕ) % t, Nat.mod_lt _ ht⟩, ⟨(p.2 : ℕ) % t, Nat.mod_lt _ ht⟩)))
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun ⟨⟨q₁, q₂⟩, ⟨r₁, r₂⟩⟩ hqr ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
        Fin.lt_def]
      exact ⟨Nat.div_le_div_right hp.1.le, hp.2⟩
    · simp only [Prod.mk.injEq, Fin.ext_iff] at h
      have h1 : (p₁.1 : ℕ) = (p₂.1 : ℕ) := by
        rw [← Nat.div_add_mod (p₁.1 : ℕ) t, ← Nat.div_add_mod (p₂.1 : ℕ) t, h.1.1, h.2.1]
      have h2 : (p₁.2 : ℕ) = (p₂.2 : ℕ) := by
        rw [← Nat.div_add_mod (p₁.2 : ℕ) t, ← Nat.div_add_mod (p₂.2 : ℕ) t, h.1.2, h.2.2]
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
        Fin.lt_def] at hqr
      have hp1 : q₁.val * t + r₁.val < N := by
        have hq : q₁.val + 1 ≤ n := q₁.isLt
        have hr : r₁.val < t := r₁.isLt
        calc q₁.val * t + r₁.val < q₁.val * t + t := by omega
          _ = (q₁.val + 1) * t := by ring
          _ ≤ n * t := Nat.mul_le_mul_right t hq
      have hp2 : q₂.val * t + r₂.val < N := by
        have hq : q₂.val + 1 ≤ n := q₂.isLt
        have hr : r₂.val < t := r₂.isLt
        calc q₂.val * t + r₂.val < q₂.val * t + t := by omega
          _ = (q₂.val + 1) * t := by ring
          _ ≤ n * t := Nat.mul_le_mul_right t hq
      refine ⟨(⟨q₁.val * t + r₁.val, hp1⟩, ⟨q₂.val * t + r₂.val, hp2⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        have hm1 : (q₁.val * t + r₁.val) % t = r₁.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r₁.isLt]
        have hm2 : (q₂.val * t + r₂.val) % t = r₂.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r₂.isLt]
        rw [hm1, hm2]
        refine ⟨?_, hqr.2⟩
        have hq : q₁.val * t ≤ q₂.val * t := Nat.mul_le_mul_right t hqr.1
        omega
      · have hd1 : (q₁.val * t + r₁.val) / t = q₁.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt r₁.isLt, zero_add]
        have hd2 : (q₂.val * t + r₂.val) / t = q₂.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt r₂.isLt, zero_add]
        have hm1 : (q₁.val * t + r₁.val) % t = r₁.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r₁.isLt]
        have hm2 : (q₂.val * t + r₂.val) % t = r₂.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r₂.isLt]
        simp only [hd1, hd2, hm1, hm2]
  rw [hbij2]
  have h1 : ((Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 ≤ q.2).card =
      Nat.choose (n + 1) 2 := by
    have hsplit : ((Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 ≤ q.2).card =
        ((Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 < q.2).card + n := by
      have hdisj : Disjoint
          ((Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 < q.2)
          ((Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 = q.2) := by
        rw [Finset.disjoint_left]
        intro q hlt heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlt heq
        exact hlt.ne heq
      have hu :
          ((Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 ≤ q.2) =
            ((Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 < q.2) ∪
              ((Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 = q.2) := by
        ext q
        simp [le_iff_lt_or_eq]
      have hdiag : ((Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 = q.2).card = n := by
        refine (Finset.card_bij (fun q _ ↦ q.1) (fun _ _ ↦ Finset.mem_univ _)
          (fun q₁ hq₁ q₂ hq₂ h ↦ ?_) (fun i _ ↦ ⟨(i, i), by simp, rfl⟩)).trans (Fintype.card_fin n)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
        exact Prod.ext h (hq₁.symm.trans (h.trans hq₂))
      rw [hu, Finset.card_union_of_disjoint hdisj, hdiag]
    rw [hsplit, Fintype.card_product_filter_lt, Fintype.card_fin,
      Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
  have h2 : ((Finset.univ : Finset (Fin t × Fin t)).filter fun r ↦ r.1 < r.2).card =
      Nat.choose t 2 := by
    rw [Fintype.card_product_filter_lt, Fintype.card_fin]
  rw [h1, h2]

/-- Exact sign formula for `(⊥ : YoungDiagram).runnerSortPerm t (n * t)` when `1 ≤ t`:
`sgn(w_t(⊥; n t)) = (-1) ^ (Nat.choose (n + 1) 2 * Nat.choose t 2)`. -/
@[simp]
theorem sign_runnerSortPerm_bot_mul {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    Equiv.Perm.sign ((⊥ : YoungDiagram).runnerSortPerm t (n * t)) =
      (-1 : ℤˣ) ^ (Nat.choose (n + 1) 2 * Nat.choose t 2) := by
  rw [TauCeti.sign_eq_neg_one_pow_card_inversion, card_inversions_runnerSortPerm_bot_mul ht n]

end RunnerCountAndPerm

/-- Transpose invariance of `YoungDiagram.IsRimHook`. -/
theorem isRimHook_transpose_iff {μ ν : YoungDiagram} :
    IsRimHook μ.transpose ν.transpose ↔ IsRimHook μ ν := by
  suffices h : ∀ {a b : YoungDiagram}, IsRimHook a b → IsRimHook a.transpose b.transpose from
    ⟨fun htr ↦ by simpa only [transpose_transpose] using h htr, h⟩
  intro a b hab
  obtain ⟨r₁, r₂, hr12, hr_eq⟩ := hab.exists_rimHookRows_eq_Icc
  have hmem_col (c : ℕ) : b.colLen c < a.colLen c ↔ b.rowLen r₂ ≤ c ∧ c < a.rowLen r₁ := by
    have hiff : b.colLen c < a.colLen c ↔ ∃ r, (r, c) ∈ a ∧ (r, c) ∉ b := by
      constructor
      · intro hlt
        exact ⟨b.colLen c, mem_iff_lt_colLen.mpr hlt,
          fun hm ↦ (mem_iff_lt_colLen.mp hm).false⟩
      · rintro ⟨r, hra, hrb⟩
        by_contra hle
        have h1 : a.colLen c ≤ b.colLen c := Nat.not_lt.mp hle
        exact hrb (mem_iff_lt_colLen.mpr ((mem_iff_lt_colLen.mp hra).trans_le h1))
    rw [hiff]
    constructor
    · rintro ⟨r, hra, hrb⟩
      rw [mem_iff_lt_rowLen] at hra hrb
      have hr_mem : r ∈ a.rimHookRows b := mem_rimHookRows.mpr (by omega)
      rw [hr_eq, Finset.mem_Icc] at hr_mem
      have h1 : b.rowLen r₂ ≤ b.rowLen r := b.rowLen_anti r r₂ hr_mem.2
      have h2 : a.rowLen r ≤ a.rowLen r₁ := a.rowLen_anti r₁ r hr_mem.1
      omega
    · rintro ⟨hc1, hc2⟩
      have hex_r : ∃ r, r₁ ≤ r ∧ r ≤ r₂ ∧ b.rowLen r ≤ c ∧ c < a.rowLen r := by
        let S := (Finset.Icc r₁ r₂).filter fun r ↦ b.rowLen r ≤ c
        have hS_ne : S.Nonempty :=
          ⟨r₂, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr12, le_rfl⟩, hc1⟩⟩
        let r := S.min' hS_ne
        have hr_mem := Finset.mem_filter.mp (S.min'_mem hS_ne)
        have hr_icc := Finset.mem_Icc.mp hr_mem.1
        refine ⟨r, hr_icc.1, hr_icc.2, hr_mem.2, ?_⟩
        by_cases hrr1 : r = r₁
        · rwa [hrr1]
        · have hr_pred : r - 1 ∉ S := fun hm ↦ by
            have := S.min'_le (r - 1) hm
            omega
          have h1 : r₁ ≤ r - 1 := by omega
          have h2 : r - 1 ≤ r₂ := by omega
          have hnot : ¬ b.rowLen (r - 1) ≤ c := fun hle ↦
            hr_pred (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, hle⟩)
          have hr_lt : r - 1 + 1 = r := Nat.sub_add_cancel (by omega : 1 ≤ r)
          have hr_lt1 : r - 1 < r₂ := by omega
          have hstep := hab.rowLen_succ (r - 1)
            (rowLen_lt_of_rimHookRows_eq_Icc hr_eq h1 hr_lt1.le)
            (hr_lt.symm ▸ rowLen_lt_of_rimHookRows_eq_Icc hr_eq hr_icc.1 hr_icc.2)
          rw [hr_lt] at hstep
          omega
      obtain ⟨r, _, _, hrc1, hrc2⟩ := hex_r
      exact ⟨r, mem_iff_lt_rowLen.mpr hrc2, fun hm ↦ (mem_iff_lt_rowLen.mp hm).not_ge hrc1⟩
  refine isRimHook_of_forall (fun c hc ↦ ?_)
    (fun heq ↦ hab.ne (YoungDiagram.ext (Finset.ext fun c ↦ by
      have := congrArg (fun d ↦ c.swap ∈ d) heq
      simpa [mem_transpose] using this))) ?_ ?_ ?_
  · rw [mem_transpose] at hc ⊢; exact hab.le hc
  · rw [Set.ordConnected_iff]
    intro i hi j hj hij k hk
    change b.transpose.rowLen i < a.transpose.rowLen i at hi
    change b.transpose.rowLen j < a.transpose.rowLen j at hj
    change b.transpose.rowLen k < a.transpose.rowLen k
    rw [rowLen_transpose, rowLen_transpose] at hi hj ⊢
    rw [hmem_col] at hi hj ⊢
    exact ⟨hi.1.trans hk.1, lt_of_le_of_lt hk.2 hj.2⟩
  · intro i j hij_a hij_b hij_a'
    rw [mem_transpose] at hij_a hij_b hij_a' ⊢
    exact hab.mem_succ_succ_of_notMem hij_a hij_b hij_a'
  · intro i hi hi'
    rw [rowLen_transpose, rowLen_transpose] at hi hi'
    have hci_lt : b.colLen i < a.colLen i := hi
    rw [hmem_col] at hi hi'
    rw [mem_transpose, mem_iff_lt_rowLen]
    change i + 1 < a.rowLen (b.transpose.rowLen i)
    rw [rowLen_transpose]
    let r := b.colLen i
    have hri_mem : (r, i) ∈ a := mem_iff_lt_colLen.mpr hci_lt
    have hri_not : (r, i) ∉ b := fun hm ↦ (mem_iff_lt_colLen.mp hm).false
    rw [mem_iff_lt_rowLen] at hri_mem hri_not
    have hr_mem : r ∈ a.rimHookRows b := mem_rimHookRows.mpr (by omega)
    rw [hr_eq, Finset.mem_Icc] at hr_mem
    rcases eq_or_lt_of_le hr_mem.1 with hr1 | hr1
    · change i + 1 < a.rowLen r
      rw [← hr1]; exact hi'.2
    · have hr_pos : 1 ≤ r := by omega
      have hrb_mem : (r - 1, i) ∈ b := mem_iff_lt_colLen.mpr (by omega)
      rw [mem_iff_lt_rowLen] at hrb_mem
      have hr_lt : r - 1 + 1 = r := Nat.sub_add_cancel hr_pos
      have h1 : r₁ ≤ r - 1 := by omega
      have h2 : r - 1 ≤ r₂ := by omega
      have hstep := hab.rowLen_succ (r - 1)
        (rowLen_lt_of_rimHookRows_eq_Icc hr_eq h1 h2)
        (hr_lt.symm ▸ rowLen_lt_of_rimHookRows_eq_Icc hr_eq hr_mem.1 hr_mem.2)
      rw [hr_lt] at hstep
      change i + 1 < a.rowLen r
      omega

section RibbonDecompositionDefs

/-- A **$t$-ribbon decomposition** (border-strip decomposition) of a skew shape `μ / ν` of
length `k`, given as a finite sequence of Young diagrams `seq 0 = ν ≤ seq 1 ≤ ⋯ ≤ seq k = μ`
where each step `seq (i + 1) / seq i` is a rim hook of size `t`. -/
@[ext]
structure RibbonDecomposition (t : ℕ) (μ ν : YoungDiagram) where
  /-- Number of $t$-ribbons in the decomposition. -/
  length : ℕ
  /-- The intermediate Young diagrams along the decomposition. -/
  seq : Fin (length + 1) → YoungDiagram
  /-- The decomposition starts at `ν`. -/
  seq_zero : seq 0 = ν
  /-- The decomposition ends at `μ`. -/
  seq_last : seq (Fin.last length) = μ
  /-- Each consecutive step `seq (i + 1) / seq i` is a rim hook. -/
  step_isRimHook : ∀ i : Fin length, IsRimHook (seq i.succ) (seq i.castSucc)
  /-- Each consecutive rim hook has size `t`. -/
  step_card : ∀ i : Fin length, (seq i.succ).card = (seq i.castSucc).card + t

namespace RibbonDecomposition

/-- Total height $\mathrm{ht}(D) = \sum_{i = 0}^{k - 1} \mathrm{ht}(\nu^{(i+1)} / \nu^{(i)})$
of a $t$-ribbon decomposition `D`. -/
def totalHeight {t : ℕ} {μ ν : YoungDiagram} (D : RibbonDecomposition t μ ν) : ℕ :=
  ∑ i : Fin D.length, (D.seq i.succ).rimHookHeight (D.seq i.castSucc)

/-- Definitional formula for `RibbonDecomposition.totalHeight`. -/
theorem totalHeight_def {t : ℕ} {μ ν : YoungDiagram} (D : RibbonDecomposition t μ ν) :
    D.totalHeight = ∑ i : Fin D.length, (D.seq i.succ).rimHookHeight (D.seq i.castSucc) := (rfl)

/-- Every diagram along a `RibbonDecomposition t μ ν` satisfies `ν ≤ D.seq i` and
`D.seq i ≤ μ`. -/
theorem le_seq_and_seq_le {t : ℕ} {μ ν : YoungDiagram} (D : RibbonDecomposition t μ ν)
    (i : Fin (D.length + 1)) : ν ≤ D.seq i ∧ D.seq i ≤ μ := by
  have hmono : Monotone D.seq := Fin.monotone_iff_le_succ.mpr fun j ↦ (D.step_isRimHook j).le
  refine ⟨?_, ?_⟩
  · simpa only [D.seq_zero] using hmono (Fin.zero_le i)
  · simpa only [D.seq_last] using hmono (Fin.le_last i)

/-- The cardinality difference satisfies `μ.card = ν.card + D.length * t`. -/
theorem card_eq {t : ℕ} {μ ν : YoungDiagram} (D : RibbonDecomposition t μ ν) :
    μ.card = ν.card + D.length * t := by
  have hstep : ∀ k : ℕ, (hk : k ≤ D.length) →
      (D.seq ⟨k, Nat.lt_succ_of_le hk⟩).card = ν.card + k * t := fun k ↦ by
    induction k with
    | zero =>
      intro _
      have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le D.length)⟩ : Fin (D.length + 1)) = 0 := rfl
      rw [h0, D.seq_zero, zero_mul, add_zero]
    | succ k ih =>
      intro hk
      have h1 := D.step_card ⟨k, by omega⟩
      have h2 := ih (by omega)
      change (D.seq ⟨k + 1, Nat.lt_succ_of_le hk⟩).card =
          (D.seq ⟨k, Nat.lt_succ_of_le (by omega)⟩).card + t at h1
      rw [h1, h2]
      ring
  have hlast := hstep D.length le_rfl
  have hseq : D.seq ⟨D.length, Nat.lt_succ_of_le le_rfl⟩ = μ := by
    change D.seq (Fin.last D.length) = μ; exact D.seq_last
  rwa [hseq] at hlast

/-- The trivial zero-step ribbon decomposition of `ν / ν`. -/
def refl (t : ℕ) (ν : YoungDiagram) : RibbonDecomposition t ν ν where
  length := 0
  seq _ := ν
  seq_zero := rfl
  seq_last := rfl
  step_isRimHook i := Fin.elim0 i
  step_card i := Fin.elim0 i

/-- The trivial zero-step ribbon decomposition has total height `0`. -/
@[simp, grind =]
theorem totalHeight_refl (t : ℕ) (ν : YoungDiagram) : (refl t ν).totalHeight = 0 := by
  simp [totalHeight_def, refl]

/-- Prepending a single $t$-rim-hook step `ν' / ν` to a `RibbonDecomposition t μ ν'`. -/
def cons {t : ℕ} {μ ν' ν : YoungDiagram} (h : IsRimHook ν' ν) (hc : ν'.card = ν.card + t)
    (D : RibbonDecomposition t μ ν') : RibbonDecomposition t μ ν where
  length := D.length + 1
  seq := Fin.cons ν D.seq
  seq_zero := rfl
  seq_last := by
    have : Fin.last (D.length + 1) = Fin.succ (Fin.last D.length) := rfl
    rw [this, Fin.cons_succ, D.seq_last]
  step_isRimHook i := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa [Fin.castSucc_zero, Fin.succ_zero_eq_one, D.seq_zero] using h
    · simpa [Fin.castSucc_succ] using D.step_isRimHook j
  step_card i := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa [Fin.castSucc_zero, Fin.succ_zero_eq_one, D.seq_zero] using hc
    · simpa [Fin.castSucc_succ] using D.step_card j

/-- Appending a single $t$-rim-hook step `μ / μ'` to a `RibbonDecomposition t μ' ν`. -/
def snoc {t : ℕ} {μ μ' ν : YoungDiagram} (D : RibbonDecomposition t μ' ν) (h : IsRimHook μ μ')
    (hc : μ.card = μ'.card + t) : RibbonDecomposition t μ ν where
  length := D.length + 1
  seq := Fin.snoc D.seq μ
  seq_zero := by
    have : (0 : Fin (D.length + 1 + 1)) = Fin.castSucc 0 := rfl
    rw [this, Fin.snoc_castSucc, D.seq_zero]
  seq_last := by
    dsimp [Fin.snoc]
    simp
  step_isRimHook i := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have h1 : (Fin.last D.length).castSucc = Fin.castSucc (Fin.last D.length) := rfl
      have h2 : (Fin.last D.length).succ = Fin.last (D.length + 1) := rfl
      rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last, D.seq_last]
      exact h
    · have h1 : j.castSucc.castSucc = Fin.castSucc j.castSucc := rfl
      have h2 : j.castSucc.succ = Fin.castSucc j.succ := rfl
      rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact D.step_isRimHook j
  step_card i := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have h1 : (Fin.last D.length).castSucc = Fin.castSucc (Fin.last D.length) := rfl
      have h2 : (Fin.last D.length).succ = Fin.last (D.length + 1) := rfl
      rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last, D.seq_last]
      exact hc
    · have h1 : j.castSucc.castSucc = Fin.castSucc j.castSucc := rfl
      have h2 : j.castSucc.succ = Fin.castSucc j.succ := rfl
      rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact D.step_card j

/-- Total height of `D.snoc h hc` equals `D.totalHeight + μ.rimHookHeight μ'`. -/
@[simp, grind =]
theorem totalHeight_snoc {t : ℕ} {μ μ' ν : YoungDiagram} (D : RibbonDecomposition t μ' ν)
    (h : IsRimHook μ μ') (hc : μ.card = μ'.card + t) :
    (D.snoc h hc).totalHeight = D.totalHeight + μ.rimHookHeight μ' := by
  rw [totalHeight_def, totalHeight_def]
  have hsum : (∑ i : Fin (D.snoc h hc).length,
      ((D.snoc h hc).seq i.succ).rimHookHeight ((D.snoc h hc).seq i.castSucc)) =
      ∑ i : Fin (D.length + 1),
        ((D.snoc h hc).seq (Fin.cast rfl i).succ).rimHookHeight
          ((D.snoc h hc).seq (Fin.cast rfl i).castSucc) := rfl
  rw [hsum, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [snoc]
    have h1 : j.castSucc.castSucc = Fin.castSucc j.castSucc := rfl
    have h2 : j.castSucc.succ = Fin.castSucc j.succ := rfl
    rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · dsimp [snoc]
    rw [Fin.snoc_castSucc, Fin.snoc_last, D.seq_last]

/-- Transposing a `RibbonDecomposition t μ ν` gives a
`RibbonDecomposition t μ.transpose ν.transpose` with the transposed diagrams at each step. -/
def transpose {t : ℕ} {μ ν : YoungDiagram} (D : RibbonDecomposition t μ ν) :
    RibbonDecomposition t μ.transpose ν.transpose where
  length := D.length
  seq i := (D.seq i).transpose
  seq_zero := by rw [D.seq_zero]
  seq_last := by rw [D.seq_last]
  step_isRimHook i := isRimHook_transpose_iff.mpr (D.step_isRimHook i)
  step_card i := by simpa only [card_transpose] using D.step_card i

end RibbonDecomposition

/-- A skew shape `μ / ν` is **$t$-ribbon tileable** (`IsRibbonTileable t μ ν`) if it admits a
`RibbonDecomposition t μ ν`. -/
def IsRibbonTileable (t : ℕ) (μ ν : YoungDiagram) : Prop :=
  Nonempty (RibbonDecomposition t μ ν)

/-- Definitional characterization of `YoungDiagram.IsRibbonTileable`. -/
theorem isRibbonTileable_def (t : ℕ) (μ ν : YoungDiagram) :
    IsRibbonTileable t μ ν ↔ Nonempty (RibbonDecomposition t μ ν) := Iff.rfl

/-- Reflexivity of $t$-ribbon tileability: `μ / μ` is $t$-ribbon tileable for every `t` and `μ`. -/
theorem isRibbonTileable_self (t : ℕ) (μ : YoungDiagram) : IsRibbonTileable t μ μ :=
  ⟨RibbonDecomposition.refl t μ⟩

/-- Any $t$-ribbon tileable pair satisfies `ν ≤ μ`. -/
theorem le_of_isRibbonTileable {t : ℕ} {μ ν : YoungDiagram} (h : IsRibbonTileable t μ ν) :
    ν ≤ μ := by
  obtain ⟨D⟩ := h
  have hle := (D.le_seq_and_seq_le (Fin.last D.length)).1
  rwa [D.seq_last] at hle

/-- Transpose symmetry of $t$-ribbon tileability. -/
@[simp, grind =]
theorem isRibbonTileable_transpose_iff {t : ℕ} {μ ν : YoungDiagram} :
    IsRibbonTileable t μ.transpose ν.transpose ↔ IsRibbonTileable t μ ν :=
  ⟨fun ⟨D⟩ ↦ ⟨by simpa only [transpose_transpose] using D.transpose⟩, fun ⟨D⟩ ↦ ⟨D.transpose⟩⟩


end RibbonDecompositionDefs

section FrobeniusAsymmetry

/-- A Young diagram `μ` is **$z$-asymmetric** (`IsFrobeniusAsymmetric z μ`) for `z : ℤ` if its
Frobenius arm and leg coordinates satisfy `(a_i : ℤ) + z = b_i` for every `i < μ.durfee`
(corresponding to $\lambda = (a \mid a + z)$ in Frobenius notation).
In particular, $z = -1$ gives orthogonal diagrams ($b_i = a_i - 1$, i.e. $a_i = b_i + 1$),
$z = 0$ gives self-conjugate diagrams ($b_i = a_i$), and $z = 1$ gives symplectic diagrams
($b_i = a_i + 1$). -/
def IsFrobeniusAsymmetric (z : ℤ) (μ : YoungDiagram) : Prop :=
  ∀ i < μ.durfee, (μ.frobeniusArm i : ℤ) + z = (μ.frobeniusLeg i : ℤ)

/-- Definitional characterization of `YoungDiagram.IsFrobeniusAsymmetric`. -/
theorem isFrobeniusAsymmetric_def (z : ℤ) (μ : YoungDiagram) :
    IsFrobeniusAsymmetric z μ ↔
      ∀ i < μ.durfee, (μ.frobeniusArm i : ℤ) + z = (μ.frobeniusLeg i : ℤ) := Iff.rfl

/-- An **orthogonal** Young diagram (`IsOrthogonalDiagram μ`), i.e., `(-1)`-asymmetric
(`b_i = a_i - 1`, equivalently `a_i = b_i + 1` in Frobenius coordinates). -/
def IsOrthogonalDiagram (μ : YoungDiagram) : Prop :=
  IsFrobeniusAsymmetric (-1) μ

/-- Definitional characterization of `YoungDiagram.IsOrthogonalDiagram`. -/
theorem isOrthogonalDiagram_def (μ : YoungDiagram) :
    IsOrthogonalDiagram μ ↔ IsFrobeniusAsymmetric (-1) μ := Iff.rfl

/-- A **symplectic** Young diagram (`IsSymplecticDiagram μ`), i.e., `1`-asymmetric
(`b_i = a_i + 1` in Frobenius coordinates). -/
def IsSymplecticDiagram (μ : YoungDiagram) : Prop :=
  IsFrobeniusAsymmetric 1 μ

/-- Definitional characterization of `YoungDiagram.IsSymplecticDiagram`. -/
theorem isSymplecticDiagram_def (μ : YoungDiagram) :
    IsSymplecticDiagram μ ↔ IsFrobeniusAsymmetric 1 μ := Iff.rfl

/-- Transpose duality for Frobenius $z$-asymmetry:
`μ.transpose` is $z$-asymmetric if and only if `μ` is `(-z)`-asymmetric. -/
@[simp, grind =]
theorem isFrobeniusAsymmetric_transpose_iff (z : ℤ) (μ : YoungDiagram) :
    IsFrobeniusAsymmetric z μ.transpose ↔ IsFrobeniusAsymmetric (-z) μ := by
  simp only [isFrobeniusAsymmetric_def, durfee_transpose, frobeniusArm_transpose,
    frobeniusLeg_transpose]
  constructor <;> intro h i hi <;> have h' := h i hi <;> omega

/-- `μ.transpose` is orthogonal if and only if `μ` is symplectic. -/
@[simp, grind =]
theorem isOrthogonalDiagram_transpose_iff (μ : YoungDiagram) :
    IsOrthogonalDiagram μ.transpose ↔ IsSymplecticDiagram μ := by
  simp [isOrthogonalDiagram_def, isSymplecticDiagram_def]

/-- `μ.transpose` is symplectic if and only if `μ` is orthogonal. -/
@[simp, grind =]
theorem isSymplecticDiagram_transpose_iff (μ : YoungDiagram) :
    IsSymplecticDiagram μ.transpose ↔ IsOrthogonalDiagram μ := by
  simp [isOrthogonalDiagram_def, isSymplecticDiagram_def]

/-- The empty Young diagram `⊥` is $z$-asymmetric for every `z : ℤ`. -/
@[simp]
theorem isFrobeniusAsymmetric_bot (z : ℤ) : IsFrobeniusAsymmetric z ⊥ := fun i hi ↦ by
  simp at hi

/-- A Young diagram is `0`-asymmetric if and only if it is self-conjugate (`μ.transpose = μ`). -/
@[simp, grind =]
theorem isFrobeniusAsymmetric_zero_iff (μ : YoungDiagram) :
    IsFrobeniusAsymmetric 0 μ ↔ μ.transpose = μ := by
  rw [isFrobeniusAsymmetric_def]
  constructor
  · intro h
    have hbot : μ.frobeniusBot = μ.frobeniusTop := by
      ext x
      simp only [mem_frobeniusBot_iff, mem_frobeniusTop_iff]
      constructor <;> rintro ⟨i, hi, rfl⟩ <;> exact ⟨i, hi, by have := h i hi; omega⟩
    have h1 : equivFrobeniusSets μ.transpose = equivFrobeniusSets μ := by
      ext1
      simp [equivFrobeniusSets_apply, hbot]
    exact equivFrobeniusSets.injective h1
  · intro h i hi
    have h1 := μ.frobeniusArm_transpose i
    rw [h] at h1
    omega

/-- Uniqueness of a $z$-asymmetric Young diagram with prescribed Frobenius top set `A`:
if both `μ₁` and `μ₂` are $z$-asymmetric and `μ₁.frobeniusTop = μ₂.frobeniusTop`, then `μ₁ = μ₂`. -/
theorem eq_of_isFrobeniusAsymmetric {z : ℤ} {μ₁ μ₂ : YoungDiagram}
    (h₁ : IsFrobeniusAsymmetric z μ₁) (h₂ : IsFrobeniusAsymmetric z μ₂)
    (htop : μ₁.frobeniusTop = μ₂.frobeniusTop) : μ₁ = μ₂ := by
  have hdur : μ₁.durfee = μ₂.durfee := by
    rw [← card_frobeniusTop μ₁, ← card_frobeniusTop μ₂, htop]
  have hbot : μ₁.frobeniusBot = μ₂.frobeniusBot := by
    ext y
    simp only [mem_frobeniusBot_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have ha : μ₁.frobeniusArm i ∈ μ₁.frobeniusTop := mem_frobeniusTop_iff.mpr ⟨i, hi, rfl⟩
      rw [htop, mem_frobeniusTop_iff] at ha
      obtain ⟨j, hj, hj_eq⟩ := ha
      refine ⟨j, hj, ?_⟩
      have h1 := h₁ i hi
      have h2 := h₂ j hj
      omega
    · rintro ⟨i, hi, rfl⟩
      have ha : μ₂.frobeniusArm i ∈ μ₂.frobeniusTop := mem_frobeniusTop_iff.mpr ⟨i, hi, rfl⟩
      rw [← htop, mem_frobeniusTop_iff] at ha
      obtain ⟨j, hj, hj_eq⟩ := ha
      refine ⟨j, hj, ?_⟩
      have h1 := h₁ j hj
      have h2 := h₂ i hi
      omega
  rw [← equivFrobeniusSets.symm_apply_apply μ₁, ← equivFrobeniusSets.symm_apply_apply μ₂]
  congr 1
  ext1
  simp [equivFrobeniusSets_apply, htop, hbot]

/-- Exact cell-count formula for $z$-asymmetric Young diagrams:
`(μ.card : ℤ) = (z + 1) * μ.durfee + 2 * ∑ i ∈ Finset.range μ.durfee, (μ.frobeniusArm i : ℤ)`. -/
theorem card_eq_of_isFrobeniusAsymmetric {z : ℤ} {μ : YoungDiagram}
    (h : IsFrobeniusAsymmetric z μ) :
    (μ.card : ℤ) =
      (z + 1) * (μ.durfee : ℤ) + 2 * ∑ i ∈ Finset.range μ.durfee, (μ.frobeniusArm i : ℤ) := by
  have hcard := card_eq_durfee_add_sum_frobenius μ
  have hcast : (μ.card : ℤ) = (μ.durfee : ℤ) +
      ∑ i ∈ Finset.range μ.durfee, ((μ.frobeniusArm i : ℤ) + (μ.frobeniusLeg i : ℤ)) := by
    exact_mod_cast hcard
  rw [hcast]
  have hsum : ∑ i ∈ Finset.range μ.durfee, ((μ.frobeniusArm i : ℤ) + (μ.frobeniusLeg i : ℤ)) =
      z * (μ.durfee : ℤ) + 2 * ∑ i ∈ Finset.range μ.durfee, (μ.frobeniusArm i : ℤ) := by
    have hcongr : ∑ i ∈ Finset.range μ.durfee, ((μ.frobeniusArm i : ℤ) + (μ.frobeniusLeg i : ℤ)) =
        ∑ i ∈ Finset.range μ.durfee, (2 * (μ.frobeniusArm i : ℤ) + z) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := h i (Finset.mem_range.mp hi)
      omega
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  rw [hsum]
  ring

/-- Every orthogonal Young diagram has even cardinality (`Even μ.card`). -/
theorem even_card_of_isOrthogonalDiagram {μ : YoungDiagram} (h : IsOrthogonalDiagram μ) :
    Even μ.card := by
  have hc := card_eq_of_isFrobeniusAsymmetric h
  rw [show (-1 : ℤ) + 1 = 0 by ring, zero_mul, zero_add] at hc
  have ⟨k, hk⟩ : Even (μ.card : ℤ) :=
    ⟨∑ i ∈ Finset.range μ.durfee, (μ.frobeniusArm i : ℤ), by linarith⟩
  have hkn : 0 ≤ k := by linarith [Int.natCast_nonneg μ.card]
  exact ⟨k.toNat, by omega⟩

/-- Every symplectic Young diagram has even cardinality (`Even μ.card`). -/
theorem even_card_of_isSymplecticDiagram {μ : YoungDiagram} (h : IsSymplecticDiagram μ) :
    Even μ.card := by
  have hc := card_eq_of_isFrobeniusAsymmetric h
  rw [show (1 : ℤ) + 1 = 2 by ring] at hc
  have ⟨k, hk⟩ : Even (μ.card : ℤ) :=
    ⟨(μ.durfee : ℤ) + ∑ i ∈ Finset.range μ.durfee, (μ.frobeniusArm i : ℤ), by linarith⟩
  have hkn : 0 ≤ k := by linarith [Int.natCast_nonneg μ.card]
  exact ⟨k.toNat, by omega⟩

/-- Concrete non-degenerate witnesses for `IsOrthogonalDiagram`, `IsSymplecticDiagram`,
and `IsFrobeniusAsymmetric`: `μ_orth = ofFrobeniusSets {3, 1} {2, 0}` has `IsOrthogonalDiagram`,
`μ_orth ≠ ⊥`, `μ_orth.transpose ≠ μ_orth`, `IsSymplecticDiagram μ_orth.transpose`,
and `μ_orth.card = 8` (even). -/
theorem frobeniusAsymmetry_witnesses :
    ∃ μ_orth : YoungDiagram, μ_orth ≠ ⊥ ∧ μ_orth.transpose ≠ μ_orth ∧
      IsOrthogonalDiagram μ_orth ∧ IsSymplecticDiagram μ_orth.transpose ∧
      μ_orth.card = 8 ∧ Even μ_orth.card := by
  let μ : YoungDiagram := ofFrobeniusSets {3, 1} {2, 0} (by decide)
  have hdur : μ.durfee = 2 := durfee_ofFrobeniusSets _ _ _
  have htop : μ.frobeniusTop = {3, 1} := frobeniusTop_ofFrobeniusSets _ _ _
  have hbot : μ.frobeniusBot = {2, 0} := frobeniusBot_ofFrobeniusSets _ _ _
  have harm0 : μ.frobeniusArm 0 = 3 := by
    have h0_lt : 0 < μ.durfee := by rw [hdur]; decide
    have hm : μ.frobeniusArm 0 ∈ ({3, 1} : Finset ℕ) :=
      htop ▸ mem_frobeniusTop_iff.mpr ⟨0, h0_lt, rfl⟩
    have hmem_3 : 3 ∈ μ.frobeniusTop := htop ▸ by decide
    obtain ⟨i3, hi3, hi3_eq⟩ := mem_frobeniusTop_iff.mp hmem_3
    have hle : μ.frobeniusArm i3 ≤ μ.frobeniusArm 0 := by
      rcases eq_or_lt_of_le (Nat.zero_le i3) with h0 | hlt0
      · rw [← h0]
      · exact (μ.strictAntiOn_frobeniusArm h0_lt hi3 hlt0).le
    rw [hi3_eq] at hle
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega
  have harm1 : μ.frobeniusArm 1 = 1 := by
    have h0_lt : 0 < μ.durfee := by rw [hdur]; decide
    have h1_lt : 1 < μ.durfee := by rw [hdur]; decide
    have hm1 : μ.frobeniusArm 1 ∈ ({3, 1} : Finset ℕ) :=
      htop ▸ mem_frobeniusTop_iff.mpr ⟨1, h1_lt, rfl⟩
    have hlt : μ.frobeniusArm 1 < μ.frobeniusArm 0 :=
      μ.strictAntiOn_frobeniusArm h0_lt h1_lt Nat.zero_lt_one
    rw [harm0] at hlt
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
    omega
  have hleg0 : μ.frobeniusLeg 0 = 2 := by
    have h0_lt : 0 < μ.durfee := by rw [hdur]; decide
    have hm0 : μ.frobeniusLeg 0 ∈ ({2, 0} : Finset ℕ) :=
      hbot ▸ mem_frobeniusBot_iff.mpr ⟨0, h0_lt, rfl⟩
    have hmem_2 : 2 ∈ μ.frobeniusBot := hbot ▸ by decide
    obtain ⟨j2, hj2, hj2_eq⟩ := mem_frobeniusBot_iff.mp hmem_2
    have hle : μ.frobeniusLeg j2 ≤ μ.frobeniusLeg 0 := by
      rcases eq_or_lt_of_le (Nat.zero_le j2) with h0 | hlt0
      · rw [← h0]
      · exact (μ.strictAntiOn_frobeniusLeg h0_lt hj2 hlt0).le
    rw [hj2_eq] at hle
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm0
    omega
  have hleg1 : μ.frobeniusLeg 1 = 0 := by
    have h0_lt : 0 < μ.durfee := by rw [hdur]; decide
    have h1_lt : 1 < μ.durfee := by rw [hdur]; decide
    have hm1 : μ.frobeniusLeg 1 ∈ ({2, 0} : Finset ℕ) :=
      hbot ▸ mem_frobeniusBot_iff.mpr ⟨1, h1_lt, rfl⟩
    have hlt : μ.frobeniusLeg 1 < μ.frobeniusLeg 0 :=
      μ.strictAntiOn_frobeniusLeg h0_lt h1_lt Nat.zero_lt_one
    rw [hleg0] at hlt
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
    omega
  have horth : IsOrthogonalDiagram μ := fun i hi ↦ by
    rw [hdur] at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [harm0, hleg0]; norm_num
    · rw [harm1, hleg1]; norm_num
  have hcard : μ.card = 8 := by
    have := card_ofFrobeniusSets ({3, 1} : Finset ℕ) {2, 0} (by decide)
    simpa [μ] using this
  have hne_bot : μ ≠ ⊥ := fun h ↦ by
    have ht := congrArg frobeniusTop h
    rw [htop, frobeniusTop_bot] at ht
    have : (3 : ℕ) ∈ (∅ : Finset ℕ) := ht ▸ by decide
    exact Finset.notMem_empty 3 this
  have hne_tr : μ.transpose ≠ μ := fun h ↦ by
    have ht := congrArg frobeniusTop h
    rw [frobeniusTop_transpose, htop, hbot] at ht
    have : (2 : ℕ) ∈ ({3, 1} : Finset ℕ) := ht ▸ by decide
    revert this; decide
  exact ⟨μ, hne_bot, hne_tr, horth, (isSymplecticDiagram_transpose_iff μ).mpr horth,
    hcard, even_card_of_isOrthogonalDiagram horth⟩

end FrobeniusAsymmetry

end YoungDiagram

end
