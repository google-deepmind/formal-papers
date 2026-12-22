module

public import Mathlib.LinearAlgebra.DirectSum.Finite
public import TauCeti.Combinatorics.Young.Addable
public import TauCeti.Combinatorics.Young.RimHook
public import TauCeti.GroupTheory.Perm.SumCongr
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

import PaperLib.RepresentationTheory.Symmetric.Alternating
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import TauCeti.RepresentationTheory.Symmetric.Specht.MurnaghanNakayama

/-!
# Young's Branching Rule, Pieri One-Box Induction, and the Young Differential Poset

This module formalizes Young's multiplicity-free restriction and one-box Pieri induction rules for
Specht modules along the point-stabilizer tower $S_n \hookrightarrow S_{n+1}$, the corner and
addable-cell degree recurrences on the Young lattice, Stanley's differential-poset up-down
commutation relation at both the partition-counting and representation-theoretic levels, and
concrete branching separation witnesses on $S_3 \downarrow S_2$.

## Main declarations

* `Equiv.Perm.finCastSuccHom`, `Equiv.Perm.finLastStabilizer`, `Equiv.Perm.finCastSuccRangeEquiv`:
  point-stabilizer embedding $\iota_n : S_n \hookrightarrow S_{n+1}$ fixing `Fin.last n`, its image
  subgroup $H_n \le S_{n+1}$ of order $n!$ and index $n + 1$, and $S_n \simeq^* H_n$.
* `YoungDiagram.IsCorner.erasePartition`, `YoungDiagram.IsAddable.addCellPartition`,
  `YoungDiagram.cornersEquivAddablesEraseTop`, `YoungDiagram.card_addables_eq_card_corners_add_one`:
  partition-level corner erasure/cell addition, unit rim hooks, row-shift bijection
  $\mathcal{C}(D) \simeq \mathcal{A}(D) \setminus \{(0, r_0(D))\}$, and
  $|\mathcal{A}(D)| = |\mathcal{C}(D)| + 1$.
* `TauCeti.spechtModuleBaseChange`, `TauCeti.finLastStabilizerSpecht`,
  `TauCeti.finLastStabilizerSpechtℚ`, `TauCeti.finLastStabilizerSpechtℂ`: scalar-extended Specht
  modules over characteristic-zero fields and transport along $S_n \simeq^* H_n$.
* `TauCeti.spechtChar_finCastSuccHom`, `TauCeti.nonempty_iso_res_spechtModule_finCastSuccHom`,
  `TauCeti.finrank_hom_res_spechtModule_finCastSuccHom`,
  `TauCeti.finrank_spechtModule_eq_sum_corners`: Young's restriction rule and corner recurrence.
* `TauCeti.character_indFDRep_finLastStabilizerSpecht`,
  `TauCeti.nonempty_iso_indFDRep_finLastStabilizerSpecht`,
  `TauCeti.finrank_hom_indFDRep_finLastStabilizerSpecht`,
  `TauCeti.mul_finrank_spechtModule_eq_sum_addables`: Pieri one-box induction and addable
  recurrence.
* `YoungDiagram.card_upperCovers_eq_card_lowerCovers_add_ite`,
  `TauCeti.character_res_indFDRep_finLastStabilizerSpecht`,
  `TauCeti.nonempty_iso_res_indFDRep_finLastStabilizerSpecht`: Stanley's differential-poset
  commutation relation and module isomorphism.

## References

* Adriano M. Garsia, Timothy J. McLarnan, *Robinson-Schensted Algorithms Obtained from Tableau
  Recursions*, arXiv:2201.12908 (2022) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory

/-! ### Point-Stabilizer Embedding and Last-Point Stabilizer Subgroup -/

namespace Equiv.Perm

/-- Point-stabilizer group homomorphism $\iota_n : S_n \hookrightarrow S_{n+1}$ fixing `Fin.last n`,
built as the left block inclusion into `Equiv.Perm.finSumPermHom n 1`. -/
def finCastSuccHom (n : ℕ) : Perm (Fin n) →* Perm (Fin (n + 1)) :=
  (finSumPermHom n 1).comp (MonoidHom.inl (Perm (Fin n)) (Perm (Fin 1)))

/-- Defining equation for `Equiv.Perm.finCastSuccHom`. -/
theorem finCastSuccHom_def (n : ℕ) :
    finCastSuccHom n = (finSumPermHom n 1).comp (MonoidHom.inl (Perm (Fin n)) (Perm (Fin 1))) :=
  (rfl)

/-- Evaluating `Equiv.Perm.finCastSuccHom n` at `σ` agrees with `Equiv.Perm.finSumPerm σ 1`. -/
theorem finCastSuccHom_eq_finSumPerm (n : ℕ) (σ : Perm (Fin n)) :
    finCastSuccHom n σ = finSumPerm σ 1 := by
  rw [finCastSuccHom_def, MonoidHom.comp_apply, MonoidHom.inl_apply, finSumPermHom_apply]

/-- The point-stabilizer embedding `finCastSuccHom n σ` acts as `σ` on `i.castSucc`. -/
@[simp, grind =]
theorem finCastSuccHom_apply_castSucc {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    finCastSuccHom n σ i.castSucc = (σ i).castSucc := by
  have hcast : ∀ j : Fin n, Fin.castAdd 1 j = j.castSucc := fun _ ↦ rfl
  rw [finCastSuccHom_eq_finSumPerm, ← hcast, finSumPerm_apply_castAdd, hcast]

/-- The point-stabilizer embedding `finCastSuccHom n σ` fixes `Fin.last n`. -/
@[simp, grind =]
theorem finCastSuccHom_apply_last {n : ℕ} (σ : Perm (Fin n)) :
    finCastSuccHom n σ (Fin.last n) = Fin.last n := by
  have hlast : Fin.natAdd n (0 : Fin 1) = Fin.last n := Fin.ext (by simp)
  rw [← hlast, finCastSuccHom_eq_finSumPerm, finSumPerm_apply_natAdd, Perm.one_apply]

/-- The point-stabilizer homomorphism $\iota_n : S_n \to S_{n+1}$ is injective. -/
theorem finCastSuccHom_injective (n : ℕ) : Function.Injective (finCastSuccHom n) := fun _ _ h ↦
  Perm.ext fun i ↦ Fin.castSucc_injective n <| by
    simpa only [finCastSuccHom_apply_castSucc] using Perm.congr_fun h i.castSucc

/-- The cycle-type multiset of $\iota_n(\sigma) \in S_{n+1}$ adjoins `1` to that of `σ`. -/
theorem parts_partition_finCastSuccHom {n : ℕ} (σ : Perm (Fin n)) :
    (finCastSuccHom n σ).partition.parts = 1 ::ₘ σ.partition.parts := by
  have hone : (1 : Perm (Fin 1)).partition.parts = {1} := by rw [parts_partition]; simp
  rw [finCastSuccHom_eq_finSumPerm, parts_partition_finSumPerm, hone, add_comm,
    Multiset.singleton_add]

/-- Point-stabilizer subgroup $H_n = \iota_n(S_n) \le S_{n+1}$ fixing `Fin.last n`. -/
def finLastStabilizer (n : ℕ) : Subgroup (Perm (Fin (n + 1))) := (finCastSuccHom n).range

/-- Defining equation for `Equiv.Perm.finLastStabilizer`. -/
theorem finLastStabilizer_def (n : ℕ) : finLastStabilizer n = (finCastSuccHom n).range := (rfl)

private theorem val_castSucc_lt_of_apply_last {n : ℕ} {τ : Perm (Fin (n + 1))}
    (hτ : τ (Fin.last n) = Fin.last n) (i : Fin n) : (τ i.castSucc).val < n := by
  by_contra hge; refine Fin.castSucc_ne_last i (τ.injective (Fin.ext ?_))
  rw [hτ, Fin.val_last]; have := (τ i.castSucc).isLt; omega

private def restrictPermOfFixLast {n : ℕ} (τ : Perm (Fin (n + 1)))
    (hτ : τ (Fin.last n) = Fin.last n) : Perm (Fin n) where
  toFun i := ⟨(τ i.castSucc).val, val_castSucc_lt_of_apply_last hτ i⟩
  invFun i := ⟨(τ⁻¹ i.castSucc).val,
    val_castSucc_lt_of_apply_last (Perm.inv_eq_iff_eq.mpr hτ.symm) i⟩
  left_inv i := Fin.ext <| by
    dsimp only; rw [show (⟨(τ i.castSucc).val, val_castSucc_lt_of_apply_last hτ i⟩ :
      Fin n).castSucc = τ i.castSucc from Fin.ext rfl, Perm.inv_def, Equiv.symm_apply_apply,
      Fin.val_castSucc]
  right_inv i := Fin.ext <| by
    dsimp only; rw [show (⟨(τ⁻¹ i.castSucc).val, val_castSucc_lt_of_apply_last
      (Perm.inv_eq_iff_eq.mpr hτ.symm) i⟩ : Fin n).castSucc = τ⁻¹ i.castSucc from Fin.ext rfl,
      Perm.inv_def, Equiv.apply_symm_apply, Fin.val_castSucc]

/-- A permutation of `Fin (n + 1)` belongs to `finLastStabilizer n` iff it fixes `Fin.last n`. -/
@[simp, grind =]
theorem mem_finLastStabilizer_iff {n : ℕ} {τ : Perm (Fin (n + 1))} :
    τ ∈ finLastStabilizer n ↔ τ (Fin.last n) = Fin.last n := by
  rw [finLastStabilizer_def, MonoidHom.mem_range]
  exact ⟨fun ⟨σ, hσ⟩ ↦ hσ ▸ finCastSuccHom_apply_last σ,
    fun hτ ↦ ⟨restrictPermOfFixLast τ hτ, Perm.ext <| Fin.lastCases
      ((finCastSuccHom_apply_last _).trans hτ.symm)
      fun i ↦ (finCastSuccHom_apply_castSucc _ i).trans (Fin.ext rfl)⟩⟩

/-- Decidability of membership in `Equiv.Perm.finLastStabilizer n`. -/
instance instDecidableMemFinLastStabilizer (n : ℕ) (τ : Perm (Fin (n + 1))) :
    Decidable (τ ∈ finLastStabilizer n) :=
  decidable_of_iff (τ (Fin.last n) = Fin.last n) mem_finLastStabilizer_iff.symm

/-- Canonical group isomorphism $S_n \simeq^* H_n$ induced by `Equiv.Perm.finCastSuccHom n`. -/
def finCastSuccRangeEquiv (n : ℕ) : Perm (Fin n) ≃* finLastStabilizer n where
  toFun σ := ⟨finCastSuccHom n σ, mem_finLastStabilizer_iff.mpr (finCastSuccHom_apply_last σ)⟩
  invFun τ := restrictPermOfFixLast τ.val (mem_finLastStabilizer_iff.mp τ.property)
  left_inv σ := by ext i; simp [restrictPermOfFixLast]
  right_inv τ := Subtype.ext <| Perm.ext <| Fin.lastCases
    ((finCastSuccHom_apply_last _).trans (mem_finLastStabilizer_iff.mp τ.property).symm)
    fun i ↦ (finCastSuccHom_apply_castSucc _ i).trans (Fin.ext rfl)
  map_mul' σ₁ σ₂ := Subtype.ext (map_mul (finCastSuccHom n) σ₁ σ₂)

/-- Coercing `finCastSuccRangeEquiv n σ` to `Perm (Fin (n + 1))` yields `finCastSuccHom n σ`. -/
@[simp, grind =]
theorem coe_finCastSuccRangeEquiv_apply {n : ℕ} (σ : Perm (Fin n)) :
    (finCastSuccRangeEquiv n σ : Perm (Fin (n + 1))) = finCastSuccHom n σ := (rfl)

/-- Explicit subtype formula for `finCastSuccRangeEquiv n σ`. -/
theorem finCastSuccRangeEquiv_apply {n : ℕ} (σ : Perm (Fin n)) :
    finCastSuccRangeEquiv n σ =
      ⟨finCastSuccHom n σ, mem_finLastStabilizer_iff.mpr (finCastSuccHom_apply_last σ)⟩ := (rfl)

/-- Applying `finCastSuccHom n` to `(finCastSuccRangeEquiv n).symm τ` recovers the ambient
permutation `τ`. -/
@[simp]
theorem finCastSuccHom_finCastSuccRangeEquiv_symm {n : ℕ} (τ : finLastStabilizer n) :
    finCastSuccHom n ((finCastSuccRangeEquiv n).symm τ) = (τ : Perm (Fin (n + 1))) :=
  congrArg Subtype.val ((finCastSuccRangeEquiv n).apply_symm_apply τ)

/-- Evaluating `(finCastSuccRangeEquiv n).symm τ` at `i` agrees with `τ` at `i.castSucc`. -/
@[simp, grind =]
theorem finCastSuccRangeEquiv_symm_apply {n : ℕ} (τ : finLastStabilizer n) (i : Fin n) :
    ((finCastSuccRangeEquiv n).symm τ i).castSucc = (τ : Perm (Fin (n + 1))) i.castSucc := by
  rw [← finCastSuccHom_apply_castSucc, finCastSuccHom_finCastSuccRangeEquiv_symm]

/-- Composing `finCastSuccHom n` with `(finCastSuccRangeEquiv n).symm` equals the subgroup
inclusion `(finLastStabilizer n).subtype`. -/
@[simp]
theorem finCastSuccHom_comp_finCastSuccRangeEquiv_symm (n : ℕ) :
    (finCastSuccHom n).comp ↑(finCastSuccRangeEquiv n).symm = (finLastStabilizer n).subtype := by
  ext τ x; exact congrArg Fin.val (Perm.congr_fun (finCastSuccHom_finCastSuccRangeEquiv_symm τ) x)

/-- The point-stabilizer subgroup $H_n \le S_{n+1}$ has cardinality $n!$. -/
@[grind =]
theorem card_finLastStabilizer (n : ℕ) : Nat.card (finLastStabilizer n) = n.factorial := by
  rw [Nat.card_congr (finCastSuccRangeEquiv n).symm.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

/-- The point-stabilizer subgroup $H_n \le S_{n+1}$ has index $[S_{n+1} : H_n] = n + 1$. -/
@[simp, grind =]
theorem index_finLastStabilizer (n : ℕ) : (finLastStabilizer n).index = n + 1 := by
  have hmul := (finLastStabilizer n).card_mul_index
  rw [card_finLastStabilizer, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin,
    Nat.factorial_succ, mul_comm (n + 1)] at hmul
  exact Nat.eq_of_mul_eq_mul_left n.factorial_pos hmul

end Equiv.Perm

/-! ### Unit Rim Hooks, Partition Erasure/Addition, and the Corner–Addable Bijection -/

namespace YoungDiagram

/-- Decidability of Young diagram containment `μ ≤ ν` via cell subset decidability. -/
instance instDecidableLE : DecidableLE YoungDiagram :=
  fun μ ν ↦ decidable_of_iff (μ.cells ⊆ ν.cells) cells_subset_iff

/-- Partition of `n` obtained by deleting a corner `c` from `ofPartition lam` (`lam ⊢ n + 1`). -/
def IsCorner.erasePartition {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (ofPartition lam).IsCorner c) : n.Partition :=
  ((ofPartition lam).erase c).toPartition
    (by have hcard := hc.card_erase; rw [card_ofPartition] at hcard; omega)

/-- Defining equation for `YoungDiagram.IsCorner.erasePartition`. -/
theorem IsCorner.erasePartition_def {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (ofPartition lam).IsCorner c) :
    hc.erasePartition = ((ofPartition lam).erase c).toPartition
      (by have hcard := hc.card_erase; rw [card_ofPartition] at hcard; omega) := (rfl)

/-- The Young diagram of `hc.erasePartition` is `(ofPartition lam).erase c`. -/
@[simp, grind =]
theorem ofPartition_erasePartition {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (ofPartition lam).IsCorner c) :
    ofPartition hc.erasePartition = (ofPartition lam).erase c := ofPartition_toPartition _

/-- Partition of `n + 1` obtained by adjoining an addable cell `c` to `ofPartition mu`. -/
def IsAddable.addCellPartition {n : ℕ} {mu : n.Partition} {c : ℕ × ℕ}
    (hc : (ofPartition mu).IsAddable c) : (n + 1).Partition :=
  ((ofPartition mu).addCell c).toPartition (by rw [hc.card_addCell, card_ofPartition])

/-- Defining equation for `YoungDiagram.IsAddable.addCellPartition`. -/
theorem IsAddable.addCellPartition_def {n : ℕ} {mu : n.Partition} {c : ℕ × ℕ}
    (hc : (ofPartition mu).IsAddable c) :
    hc.addCellPartition =
      ((ofPartition mu).addCell c).toPartition (by rw [hc.card_addCell, card_ofPartition]) := (rfl)

/-- The Young diagram of `hc.addCellPartition` is `(ofPartition mu).addCell c`. -/
@[simp, grind =]
theorem ofPartition_addCellPartition {n : ℕ} {mu : n.Partition} {c : ℕ × ℕ}
    (hc : (ofPartition mu).IsAddable c) :
    ofPartition hc.addCellPartition = (ofPartition mu).addCell c := ofPartition_toPartition _

/-- When $|D| = |E| + 1$, the skew shape $D / E$ is a rim hook if and only if $E \subseteq D$. -/
theorem isRimHook_iff_le_of_card_eq_succ {D E : YoungDiagram} (hcard : D.card = E.card + 1) :
    D.IsRimHook E ↔ E ≤ D := by
  refine ⟨fun h ↦ h.le, fun hle ↦ ?_⟩
  have hcard_sdiff : (D.cells \ E.cells).card = 1 := by
    rw [Finset.card_sdiff_of_subset hle]; change D.card - E.card = 1; omega
  obtain ⟨c, hc_sdiff⟩ := Finset.card_eq_one.mp hcard_sdiff
  obtain ⟨hcD, hcE⟩ := Finset.mem_sdiff.mp (hc_sdiff ▸ Finset.mem_singleton_self c)
  have hmemE : ∀ d ∈ D, d ≠ c → d ∈ E := fun d hd hne ↦ by
    by_contra hdE
    exact hne (Finset.mem_singleton.mp (hc_sdiff ▸ Finset.mem_sdiff.mpr ⟨hd, hdE⟩))
  have hc_corner : D.IsCorner c := (isCorner_def D c).mpr ⟨hcD,
    fun hr ↦ hcE (E.up_left_mem le_rfl (Nat.le_succ _)
      (hmemE _ hr fun h ↦ by have := congrArg Prod.snd h; omega)),
    fun hb ↦ hcE (E.up_left_mem (Nat.le_succ _) le_rfl
      (hmemE _ hb fun h ↦ by have := congrArg Prod.fst h; omega))⟩
  have hE_eq : E = D.erase c := by
    ext d; rw [mem_cells, mem_cells, hc_corner.mem_erase_iff]
    exact ⟨fun hd ↦ ⟨hle hd, fun hdc ↦ hcE (hdc ▸ hd)⟩, fun ⟨hdD, hdne⟩ ↦ hmemE d hdD hdne⟩
  exact hE_eq ▸ hc_corner.isRimHook_erase

/-- When $|D| = |E| + 1$, containment $E \subseteq D$ holds iff $E = D \setminus \{c\}$ for a
unique removable corner $c \in \mathcal{C}(D)$. -/
theorem le_iff_existsUnique_corner_erase {D E : YoungDiagram} (hcard : D.card = E.card + 1) :
    E ≤ D ↔ ∃! c, c ∈ D.corners ∧ E = D.erase c := by
  refine ⟨fun hle ↦ ?_, fun ⟨c, ⟨_, hE⟩, _⟩ ↦ hE ▸ erase_le D c⟩
  obtain ⟨c, hc, hE⟩ :=
    ((isRimHook_iff_le_of_card_eq_succ hcard).mpr hle).exists_isCorner_of_card_succ hcard.symm
  refine ⟨c, ⟨mem_corners.mpr hc, hE⟩, fun d ⟨hd, hEd⟩ ↦ ?_⟩
  by_contra hne
  exact notMem_erase (hEd ▸ hE ▸ hc.mem_erase_iff.mpr ⟨(mem_corners.mp hd).mem, hne⟩)

/-- When $|D| = |E| + 1$, containment $E \subseteq D$ holds iff $D = E \cup \{c\}$ for a unique
addable cell $c \in \mathcal{A}(E)$. -/
theorem le_iff_existsUnique_addable_addCell {D E : YoungDiagram} (hcard : D.card = E.card + 1) :
    E ≤ D ↔ ∃! c, c ∈ E.addables ∧ D = E.addCell c := by
  rw [le_iff_existsUnique_corner_erase hcard]; refine existsUnique_congr fun c ↦ ?_
  rw [mem_corners, mem_addables]
  exact ⟨fun ⟨hc, hE⟩ ↦ ⟨hE ▸ hc.isAddable_erase, by rw [hE, hc.addCell_erase]⟩,
    fun ⟨hc, hD⟩ ↦ ⟨hD ▸ hc.isCorner_addCell, by rw [hD, hc.erase_addCell]⟩⟩

/-- Every unit rim hook ($E \subseteq D$ with $|D| = |E| + 1$) has height $0$. -/
theorem rimHookHeight_eq_zero_of_card_eq_succ {D E : YoungDiagram} (hcard : D.card = E.card + 1)
    (hle : E ≤ D) : D.rimHookHeight E = 0 := by
  have hlt := ((isRimHook_iff_le_of_card_eq_succ hcard).mpr hle).card_add_rimHookHeight_lt; omega

/-- For every Young diagram $D$, the cell $(0, r_0(D))$ at the end of row $0$ is addable to $D$. -/
@[simp]
theorem isAddable_zero_rowLen (D : YoungDiagram) : D.IsAddable (0, D.rowLen 0) :=
  isAddable_iff_rowLen.mpr ⟨rfl, fun _ _ ↦ by omega⟩

/-- For every Young diagram $D$, $(0, r_0(D)) \in \mathcal{A}(D)$. -/
theorem zero_rowLen_mem_addables (D : YoungDiagram) : (0, D.rowLen 0) ∈ D.addables :=
  mem_addables.mpr D.isAddable_zero_rowLen

/-- Explicit row-shifting bijection $\Phi_D : \mathcal{C}(D) \xrightarrow{\sim} \mathcal{A}(D)
\setminus \{(0, r_0(D))\}$ sending $(i, r_i(D) - 1)$ to $(i + 1, r_{i+1}(D))$. -/
def cornersEquivAddablesEraseTop (D : YoungDiagram) :
    D.corners ≃ ↥(D.addables.erase (0, D.rowLen 0)) where
  toFun c := ⟨(c.val.1 + 1, D.rowLen (c.val.1 + 1)), by
    have hc : D.IsCorner c.val := mem_corners.mp c.property
    rw [Finset.mem_erase, mem_addables, isAddable_iff_rowLen]
    refine ⟨by simp, rfl, fun i' hi' ↦ ?_⟩; obtain rfl : i' = c.val.1 := by omega
    have := mem_iff_lt_rowLen.not.mp hc.below_notMem; have := hc.rowLen_eq_snd_add_one; omega⟩
  invFun a := ⟨(a.val.1 - 1, D.rowLen (a.val.1 - 1) - 1), by
    rcases a with ⟨⟨_ | i, j⟩, ha_mem⟩
    · obtain ⟨hane, ha_add⟩ := Finset.mem_erase.mp ha_mem
      exact (hane (Prod.ext rfl (isAddable_iff_rowLen.mp (mem_addables.mp ha_add)).1)).elim
    · have ha := isAddable_iff_rowLen.mp (mem_addables.mp (Finset.mem_erase.mp ha_mem).2)
      have := ha.2 i rfl; have := ha.1
      dsimp only; rw [Nat.add_sub_cancel, mem_corners, isCorner_def]; dsimp only
      refine ⟨mem_iff_lt_rowLen.mpr (by omega), ?_, ?_⟩ <;> · rw [mem_iff_lt_rowLen]; omega⟩
  left_inv c := by
    rcases c with ⟨⟨_, _⟩, hc⟩; ext <;> simp [(mem_corners.mp hc).rowLen_eq_snd_add_one]
  right_inv a := by
    rcases a with ⟨⟨_ | i, _⟩, ha_mem⟩
    · obtain ⟨hane, ha_add⟩ := Finset.mem_erase.mp ha_mem
      exact (hane (Prod.ext rfl (isAddable_iff_rowLen.mp (mem_addables.mp ha_add)).1)).elim
    · ext <;> simp [(isAddable_iff_rowLen.mp (mem_addables.mp (Finset.mem_erase.mp ha_mem).2)).1]

/-- Underlying cell formula for `YoungDiagram.cornersEquivAddablesEraseTop`. -/
@[simp, grind =]
theorem coe_cornersEquivAddablesEraseTop_apply (D : YoungDiagram) (c : D.corners) :
    (D.cornersEquivAddablesEraseTop c : ℕ × ℕ) = (c.val.1 + 1, D.rowLen (c.val.1 + 1)) := (rfl)

/-- Underlying cell formula for the inverse of `YoungDiagram.cornersEquivAddablesEraseTop`. -/
@[simp, grind =]
theorem coe_cornersEquivAddablesEraseTop_symm_apply (D : YoungDiagram)
    (a : ↥(D.addables.erase (0, D.rowLen 0))) :
    (D.cornersEquivAddablesEraseTop.symm a : ℕ × ℕ) =
        (a.val.1 - 1, D.rowLen (a.val.1 - 1) - 1) := (rfl)

/-- Every Young diagram $D$ satisfies $|\mathcal{A}(D)| = |\mathcal{C}(D)| + 1$. -/
theorem card_addables_eq_card_corners_add_one (D : YoungDiagram) :
    D.addables.card = D.corners.card + 1 := by
  rw [← Finset.card_erase_add_one D.zero_rowLen_mem_addables, ← Fintype.card_coe,
    ← Fintype.card_coe, Fintype.card_congr D.cornersEquivAddablesEraseTop.symm]

private noncomputable def addablesEquivUpperPartitions {n : ℕ} (mu : n.Partition) :
    (ofPartition mu).addables ≃ {lam : (n + 1).Partition // ofPartition mu ≤ ofPartition lam} :=
  Equiv.ofBijective
    (fun c ↦ ⟨(mem_addables.mp c.property).addCellPartition,
      ofPartition_addCellPartition _ ▸ le_addCell _ _⟩)
    ⟨fun c₁ c₂ h ↦ by
      have hdiag := congrArg (fun x : {lam : (n + 1).Partition // _} ↦ ofPartition x.val) h
      dsimp only at hdiag; rw [ofPartition_addCellPartition, ofPartition_addCellPartition] at hdiag
      exact Subtype.ext (((le_iff_existsUnique_addable_addCell
        (mem_addables.mp c₁.property).card_addCell).mp (le_addCell _ _)).unique
        ⟨c₁.property, rfl⟩ ⟨c₂.property, hdiag⟩),
    fun ⟨lam, hle⟩ ↦ by
      obtain ⟨c, ⟨hc_mem, hlam⟩, -⟩ := (le_iff_existsUnique_addable_addCell
        (by rw [card_ofPartition, card_ofPartition])).mp hle
      exact ⟨⟨c, hc_mem⟩, Subtype.ext (ofPartition_injective
        (by rw [ofPartition_addCellPartition, ← hlam]))⟩⟩

/-- **Stanley's differential-poset cover-counting identity on the Young lattice**: for
$\mu, \nu \vdash (m + 1)$, the count of common upper covers in $(m + 2)$-partitions exceeds the
count of common lower covers in $m$-partitions by $1$ if $\mu = \nu$ and $0$ otherwise. -/
theorem card_upperCovers_eq_card_lowerCovers_add_ite {m : ℕ} (mu nu : (m + 1).Partition) :
    (Finset.univ.filter fun lam : (m + 2).Partition ↦
        ofPartition mu ≤ ofPartition lam ∧ ofPartition nu ≤ ofPartition lam).card =
      (Finset.univ.filter fun kap : m.Partition ↦
        ofPartition kap ≤ ofPartition mu ∧ ofPartition kap ≤ ofPartition nu).card +
        if mu = nu then 1 else 0 := by
  by_cases hmn : mu = nu
  · subst hmn; simp only [and_self, ↓reduceIte]
    rw [← Fintype.card_subtype, ← Fintype.card_subtype,
      Fintype.card_congr (addablesEquivUpperPartitions mu).symm,
      Fintype.card_congr (cornersEquivPartition (card_ofPartition mu)).symm,
      Fintype.card_coe, Fintype.card_coe, card_addables_eq_card_corners_add_one]
  · set D := ofPartition mu; set E := ofPartition nu
    have hDcard : D.card = m + 1 := card_ofPartition mu
    have hEcard : E.card = m + 1 := card_ofPartition nu
    rw [ite_eq_right hmn]
    have hED_not_le : ¬ E ≤ D := fun hle ↦ hmn <| ofPartition_injective <|
      (YoungDiagram.ext <| Finset.eq_of_subset_of_card_le hle <|
        by change D.card ≤ E.card; omega).symm
    have hsum_card : (D ⊔ E).card + (D ⊓ E).card = 2 * m + 2 := by
      have hu := Finset.card_union_add_card_inter D.cells E.cells
      change (D ⊔ E).card + (D ⊓ E).card = D.card + E.card at hu; omega
    have hsup_gt : m + 1 < (D ⊔ E).card := by
      have hlt := Finset.card_lt_card <| cells_ssubset_iff.mpr <|
        lt_of_le_of_ne le_sup_left fun h ↦ hED_not_le (sup_eq_left.mp h.symm)
      change D.card < (D ⊔ E).card at hlt; omega
    by_cases hinf : (D ⊓ E).card = m
    · have hsup : (D ⊔ E).card = m + 2 := by omega
      have hup_eq : (Finset.univ.filter fun lam : (m + 2).Partition ↦
          D ≤ ofPartition lam ∧ E ≤ ofPartition lam) = {(D ⊔ E).toPartition hsup} := by
        ext lam; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ ↦ ofPartition_injective ((YoungDiagram.ext <|
          Finset.eq_of_subset_of_card_le (sup_le h1 h2) <|
            by change (ofPartition lam).card ≤ (D ⊔ E).card; rw [card_ofPartition, hsup]).symm.trans
          (ofPartition_toPartition hsup).symm),
          fun h ↦ by rw [h, ofPartition_toPartition]; exact ⟨le_sup_left, le_sup_right⟩⟩
      have hlow_eq : (Finset.univ.filter fun kap : m.Partition ↦
          ofPartition kap ≤ D ∧ ofPartition kap ≤ E) = {(D ⊓ E).toPartition hinf} := by
        ext kap; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ ↦ ofPartition_injective ((YoungDiagram.ext <|
          Finset.eq_of_subset_of_card_le (le_inf h1 h2) <|
            by change (D ⊓ E).card ≤ (ofPartition kap).card; rw [card_ofPartition, hinf]).trans
          (ofPartition_toPartition hinf).symm),
          fun h ↦ by rw [h, ofPartition_toPartition]; exact ⟨inf_le_left, inf_le_right⟩⟩
      rw [hup_eq, hlow_eq, Finset.card_singleton, Finset.card_singleton, Nat.add_zero]
    · have hup_emp : (Finset.univ.filter fun lam : (m + 2).Partition ↦
          D ≤ ofPartition lam ∧ E ≤ ofPartition lam) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun lam _ ⟨h1, h2⟩ ↦ by
          have hle := Finset.card_le_card (sup_le h1 h2)
          change (D ⊔ E).card ≤ (ofPartition lam).card at hle; rw [card_ofPartition] at hle; omega
      have hlow_emp : (Finset.univ.filter fun kap : m.Partition ↦
          ofPartition kap ≤ D ∧ ofPartition kap ≤ E) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun kap _ ⟨h1, h2⟩ ↦ by
          have hle := Finset.card_le_card (le_inf h1 h2)
          change (ofPartition kap).card ≤ (D ⊓ E).card at hle; rw [card_ofPartition] at hle; omega
      rw [hup_emp, hlow_emp, Finset.card_empty, Finset.card_empty, Nat.add_zero]

/-- In $S_3 \downarrow S_2$, the partition $(2) \vdash 2$ is contained in $(2, 1) \vdash 3$. -/
theorem ofPartition_indiscrete_two_le_singletonSecondRow_one :
    ofPartition (Nat.Partition.indiscrete 2) ≤
      ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1) := by
  rw [le_iff_forall_rowLen_le]; rintro (_ | i)
  · rw [rowLen_ofPartition, rowLen_ofPartition, Nat.Partition.indiscrete_parts (by omega : 2 ≠ 0),
      TauCeti.Nat.Partition.sort_parts_singletonSecondRow]; simp
  · rw [rowLen_eq_zero_iff.mpr ((colLen_ofPartition_indiscrete_le_one 2).trans (by omega))]
    exact Nat.zero_le _

/-- In $S_3 \downarrow S_2$, the partition $(1, 1) \vdash 2$ is not contained in $(3) \vdash 3$. -/
theorem not_ofPartition_ones_two_le_indiscrete_three :
    ¬ (ofPartition (TauCeti.Nat.Partition.ones 2) ≤ ofPartition (Nat.Partition.indiscrete 3)) := by
  intro hle; have hcol := colLen_le_of_le hle 0
  rw [colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate] at hcol
  have := colLen_ofPartition_indiscrete_le_one 3; omega

end YoungDiagram

/-! ### Young's Branching Rule for Restriction and One-Box Pieri Induction -/

namespace TauCeti

open Equiv.Perm YoungDiagram

/-- Scalar extension $k \otimes_{\mathbb{Q}} S^\mu$ of the rational Specht module to a field $k$ of
characteristic zero, generalizing `TauCeti.spechtModuleℂ`. -/
noncomputable def spechtModuleBaseChange (k : Type*) [Field k] [CharZero k] {n : ℕ}
    (mu : n.Partition) : FDRep k (Equiv.Perm (Fin n)) :=
  FDRep.of (Representation.baseChange k (spechtModule (R := ℚ) mu).ρ)

/-- Defining equation for `TauCeti.spechtModuleBaseChange`. -/
theorem spechtModuleBaseChange_def (k : Type*) [Field k] [CharZero k] {n : ℕ} (mu : n.Partition) :
    spechtModuleBaseChange k mu =
      FDRep.of (Representation.baseChange k (spechtModule (R := ℚ) mu).ρ) := (rfl)

/-- The character of `spechtModuleBaseChange k mu` equals the integer Specht character
`spechtChar mu` cast into `k`. -/
@[simp, grind =]
theorem character_spechtModuleBaseChange (k : Type*) [Field k] [CharZero k] {n : ℕ}
    (mu : n.Partition) (σ : Equiv.Perm (Fin n)) :
    (spechtModuleBaseChange k mu).character σ = (spechtChar mu σ : k) := by
  rw [spechtModuleBaseChange_def, FDRep.character_of, Representation.character_baseChange,
    FDRep.character_ρ, ← spechtChar_cast, eq_ratCast, Rat.cast_intCast]

/-- Scalar extension from `ℚ` to any characteristic-zero field `k` preserves the dimension of the
Specht module. -/
@[simp]
theorem finrank_spechtModuleBaseChange (k : Type*) [Field k] [CharZero k] {n : ℕ}
    (mu : n.Partition) :
    Module.finrank k (spechtModuleBaseChange k mu) =
      Module.finrank ℚ (spechtModule (R := ℚ) mu) := by
  rw [spechtModuleBaseChange_def]; exact Module.finrank_baseChange

private theorem finrank_hom_eq_finrank_intertwiningMap {R : Type*} [CommRing R] {G : Type*}
    [Monoid G] (X Y : FDRep R G) :
    Module.finrank R (X ⟶ Y) = Module.finrank R (Representation.IntertwiningMap X.ρ Y.ρ) :=
  (FDRep.forget₂HomLinearEquiv X Y).symm.finrank_eq.trans <|
    (Rep.homLinearEquiv _ _).finrank_eq.trans <| by rw [FDRep.forget₂_ρ, FDRep.forget₂_ρ]; rfl

private theorem finrank_hom_spechtModuleBaseChange {n : ℕ} (k : Type*) [Field k] [CharZero k]
    (mu nu : n.Partition) :
    Module.finrank k (spechtModuleBaseChange k mu ⟶ spechtModuleBaseChange k nu) =
      if mu = nu then 1 else 0 := by
  rw [finrank_hom_eq_finrank_intertwiningMap, spechtModuleBaseChange_def,
    spechtModuleBaseChange_def]
  change Module.finrank k (Representation.IntertwiningMap (Representation.baseChange k _)
    (Representation.baseChange k _)) = _
  rw [Representation.finrank_intertwiningMap_baseChange, ← finrank_hom_eq_finrank_intertwiningMap,
    finrank_hom_spechtModule]

private theorem nonempty_iso_directSum_of_character_eq {k G : Type*} {α : Type} [Field k] [Group G]
    [Finite G] [CharZero k] [Fintype α] (X : FDRep k G) (Y : α → FDRep k G) (p : α → Prop)
    [DecidablePred p] (hX : ∀ g, X.character g = ∑ a : α with p a, (Y a).character g) :
    Nonempty (X ≅ FDRep.of (Representation.directSum fun a : {a : α // p a} ↦ (Y a.val).ρ)) := by
  apply FDRep.nonempty_iso_of_character_eq; ext g
  rw [hX g, FDRep.character_of, Representation.char_directSum]; simp_rw [FDRep.character_ρ]
  exact Finset.sum_subtype (Finset.univ.filter p) (fun _ ↦ by simp) fun a ↦ (Y a).character g

private theorem sum_filter_sum_filter {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (p : α → Prop) [DecidablePred p] (q : α → β → Prop) [∀ a, DecidablePred (q a)] (f : β → M) :
    (∑ a : α with p a, ∑ b : β with q a b, f b) =
      ∑ b : β, (Finset.univ.filter fun a : α ↦ p a ∧ q a b).card • f b := by
  have h1 : ∀ a : α, (if p a then ∑ b : β with q a b, f b else 0) =
      ∑ b : β, if p a ∧ q a b then f b else 0 := fun a ↦ by
    by_cases ha : p a
    · rw [ite_eq_left ha, Finset.sum_filter]
      exact Finset.sum_congr rfl fun b _ ↦ if_congr ⟨fun h ↦ ⟨ha, h⟩, And.right⟩ rfl rfl
    · exact (ite_eq_right ha).trans (Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun h ↦ ha h.1).symm
  rw [Finset.sum_filter, Finset.sum_congr rfl fun a _ ↦ h1 a, Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [← Finset.sum_filter, Finset.sum_const]

private theorem finrank_hom_eq_ite_of_character_eq_sum {k : Type*} [Field k] [CharZero k] {n : ℕ}
    {Y : n.Partition → FDRep k (Equiv.Perm (Fin n))}
    (hdim : ∀ mu nu, Module.finrank k (Y mu ⟶ Y nu) = if mu = nu then 1 else 0)
    (mu : n.Partition) (X : FDRep k (Equiv.Perm (Fin n))) (p : n.Partition → Prop)
    [DecidablePred p] (hX : ∀ σ, X.character σ = ∑ nu : n.Partition with p nu, (Y nu).character σ) :
    Module.finrank k (Y mu ⟶ X) = if p mu then 1 else 0 := by
  have hchar : X.character = ∑ nu : n.Partition, (if p nu then 1 else 0) • (Y nu).character := by
    ext σ; rw [hX σ, Finset.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun nu _ ↦ ?_; rw [Pi.smul_apply]
    by_cases hnu : p nu <;> simp only [hnu, ↓reduceIte, one_smul, zero_smul]
  rw [FDRep.finrank_hom_eq_sum_of_character_eq (Y mu) hchar]; simp_rw [hdim]
  rw [Finset.sum_eq_single mu, ite_eq_left rfl, mul_one]
  · intro nu _ hne; rw [ite_eq_right hne.symm, mul_zero]
  · exact fun habs ↦ absurd (Finset.mem_univ mu) habs

/-- **Young's branching character formula over $\mathbb{Z}$**: for $\lambda \vdash (n + 1)$ and
$\sigma \in S_n$, $\chi^\lambda(\iota_n(\sigma)) = \sum_{\mu \vdash n,\, \mu \subseteq \lambda}
\chi^\mu(\sigma)$. -/
theorem spechtChar_finCastSuccHom {n : ℕ} (lam : (n + 1).Partition) (σ : Equiv.Perm (Fin n)) :
    spechtChar lam (finCastSuccHom n σ) =
      ∑ mu : n.Partition with ofPartition mu ≤ ofPartition lam, spechtChar mu σ := by
  classical
  rw [spechtChar_eq_sum_rimHook lam (finCastSuccHom n σ) σ (parts_partition_finCastSuccHom σ)]
  have hcard : ∀ mu : n.Partition, (ofPartition lam).card = (ofPartition mu).card + 1 := fun _ ↦ by
    rw [card_ofPartition, card_ofPartition]
  have hfilter : (Finset.univ.filter fun mu : n.Partition ↦
      (ofPartition lam).IsRimHook (ofPartition mu)) =
      (Finset.univ.filter fun mu : n.Partition ↦ ofPartition mu ≤ ofPartition lam) := by
    ext mu; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact isRimHook_iff_le_of_card_eq_succ (hcard mu)
  rw [hfilter]; refine Finset.sum_congr rfl fun mu hmu ↦ ?_
  rw [rimHookHeight_eq_zero_of_card_eq_succ (hcard mu) (Finset.mem_filter.mp hmu).2, pow_zero,
    one_mul]

/-- Rational character formula for $\mathrm{Res}^{S_{n+1}}_{S_n} S^\lambda$. -/
theorem character_res_spechtModule_finCastSuccHom {n : ℕ} (lam : (n + 1).Partition)
    (σ : Equiv.Perm (Fin n)) :
    FDRep.character ((Action.res (FGModuleCat ℚ) (finCastSuccHom n)).obj
      (spechtModule (R := ℚ) lam)) σ =
      ∑ mu : n.Partition with ofPartition mu ≤ ofPartition lam,
        (spechtModule (R := ℚ) mu).character σ := by
  rw [FDRep.character_actionRes, ← spechtChar_cast, spechtChar_finCastSuccHom, Int.cast_sum]
  exact Finset.sum_congr rfl fun mu _ ↦ spechtChar_cast mu σ

/-- Scalar-extended character formula for $\mathrm{Res}^{S_{n+1}}_{S_n} (k \otimes_{\mathbb{Q}}
S^\lambda)$ over any field $k$ of characteristic zero. -/
theorem character_res_spechtModuleBaseChange_finCastSuccHom {n : ℕ} (k : Type*) [Field k]
    [CharZero k] (lam : (n + 1).Partition) (σ : Equiv.Perm (Fin n)) :
    FDRep.character ((Action.res (FGModuleCat k) (finCastSuccHom n)).obj
      (spechtModuleBaseChange k lam)) σ =
      ∑ mu : n.Partition with ofPartition mu ≤ ofPartition lam, (spechtChar mu σ : k) := by
  rw [FDRep.character_actionRes, character_spechtModuleBaseChange, spechtChar_finCastSuccHom,
    Int.cast_sum]

/-- Complex character formula for $\mathrm{Res}^{S_{n+1}}_{S_n} S_{\mathbb{C}}^\lambda$. -/
theorem character_res_spechtModuleℂ_finCastSuccHom {n : ℕ} (lam : (n + 1).Partition)
    (σ : Equiv.Perm (Fin n)) :
    FDRep.character ((Action.res (FGModuleCat ℂ) (finCastSuccHom n)).obj (spechtModuleℂ lam)) σ =
      ∑ mu : n.Partition with ofPartition mu ≤ ofPartition lam,
        (spechtModuleℂ mu).character σ := by
  rw [FDRep.character_actionRes, character_spechtModuleℂ_intCast, spechtChar_finCastSuccHom,
    Int.cast_sum]
  exact Finset.sum_congr rfl fun mu _ ↦ (character_spechtModuleℂ_intCast mu σ).symm

/-- **Young's branching rule over $\mathbb{Q}$**: $\mathrm{Res}^{S_{n+1}}_{S_n} S^\lambda \cong
\bigoplus_{\mu \vdash n,\, \mu \subseteq \lambda} S^\mu$. -/
theorem nonempty_iso_res_spechtModule_finCastSuccHom {n : ℕ} (lam : (n + 1).Partition) :
    Nonempty (((Action.res (FGModuleCat ℚ) (finCastSuccHom n)).obj (spechtModule (R := ℚ) lam)) ≅
      FDRep.of (Representation.directSum
        fun mu : {mu : n.Partition // ofPartition mu ≤ ofPartition lam} ↦
          (spechtModule (R := ℚ) mu.val).ρ)) :=
  nonempty_iso_directSum_of_character_eq (_ : FDRep ℚ _) (spechtModule (R := ℚ)) _
    (character_res_spechtModule_finCastSuccHom lam)

/-- **Young's branching rule over any field $k$ of characteristic zero**. -/
theorem nonempty_iso_res_spechtModuleBaseChange_finCastSuccHom {n : ℕ} (k : Type*) [Field k]
    [CharZero k] (lam : (n + 1).Partition) :
    Nonempty (((Action.res (FGModuleCat k) (finCastSuccHom n)).obj
      (spechtModuleBaseChange k lam)) ≅ FDRep.of (Representation.directSum
        fun mu : {mu : n.Partition // ofPartition mu ≤ ofPartition lam} ↦
          (spechtModuleBaseChange k mu.val).ρ)) :=
  nonempty_iso_directSum_of_character_eq (_ : FDRep k _) (spechtModuleBaseChange k) _ fun σ ↦
    (character_res_spechtModuleBaseChange_finCastSuccHom k lam σ).trans
      (Finset.sum_congr rfl fun mu _ ↦ (character_spechtModuleBaseChange k mu σ).symm)

/-- **Young's branching rule over $\mathbb{C}$**: $\mathrm{Res}^{S_{n+1}}_{S_n}
S_{\mathbb{C}}^\lambda \cong \bigoplus_{\mu \vdash n,\, \mu \subseteq \lambda}
S_{\mathbb{C}}^\mu$. -/
theorem nonempty_iso_res_spechtModuleℂ_finCastSuccHom {n : ℕ} (lam : (n + 1).Partition) :
    Nonempty (((Action.res (FGModuleCat ℂ) (finCastSuccHom n)).obj (spechtModuleℂ lam)) ≅
      FDRep.of (Representation.directSum
        fun mu : {mu : n.Partition // ofPartition mu ≤ ofPartition lam} ↦
          (spechtModuleℂ mu.val).ρ)) :=
  nonempty_iso_directSum_of_character_eq (_ : FDRep ℂ _) spechtModuleℂ _
    (character_res_spechtModuleℂ_finCastSuccHom lam)

/-- **Intertwining multiplicity for restriction over $\mathbb{Q}$**:
$\dim_{\mathbb{Q}} \mathrm{Hom}_{\mathbb{Q}[S_n]}(S^\mu, \mathrm{Res}^{S_{n+1}}_{S_n} S^\lambda) =
1$ if $\mu \subseteq \lambda$ and $0$ otherwise. -/
theorem finrank_hom_res_spechtModule_finCastSuccHom {n : ℕ} (mu : n.Partition)
    (lam : (n + 1).Partition) :
    Module.finrank ℚ (spechtModule (R := ℚ) mu ⟶
      (Action.res (FGModuleCat ℚ) (finCastSuccHom n)).obj (spechtModule (R := ℚ) lam)) =
      if ofPartition mu ≤ ofPartition lam then 1 else 0 :=
  finrank_hom_eq_ite_of_character_eq_sum finrank_hom_spechtModule mu (_ : FDRep ℚ _) _
    (character_res_spechtModule_finCastSuccHom lam)

/-- **Intertwining multiplicity for restriction over any characteristic-zero field $k$**. -/
theorem finrank_hom_res_spechtModuleBaseChange_finCastSuccHom {n : ℕ} (k : Type*) [Field k]
    [CharZero k] (mu : n.Partition) (lam : (n + 1).Partition) :
    Module.finrank k (spechtModuleBaseChange k mu ⟶
      (Action.res (FGModuleCat k) (finCastSuccHom n)).obj (spechtModuleBaseChange k lam)) =
      if ofPartition mu ≤ ofPartition lam then 1 else 0 :=
  finrank_hom_eq_ite_of_character_eq_sum (finrank_hom_spechtModuleBaseChange k) mu (_ : FDRep k _)
    _ fun σ ↦ (character_res_spechtModuleBaseChange_finCastSuccHom k lam σ).trans
      (Finset.sum_congr rfl fun nu _ ↦ (character_spechtModuleBaseChange k nu σ).symm)

/-- **Intertwining multiplicity for restriction over $\mathbb{C}$**. -/
theorem finrank_hom_res_spechtModuleℂ_finCastSuccHom {n : ℕ} (mu : n.Partition)
    (lam : (n + 1).Partition) :
    Module.finrank ℂ (spechtModuleℂ mu ⟶
      (Action.res (FGModuleCat ℂ) (finCastSuccHom n)).obj (spechtModuleℂ lam)) =
      if ofPartition mu ≤ ofPartition lam then 1 else 0 := by
  rw [spechtModuleℂ_def, spechtModuleℂ_def, ← spechtModuleBaseChange_def,
    ← spechtModuleBaseChange_def]
  exact finrank_hom_res_spechtModuleBaseChange_finCastSuccHom ℂ mu lam

/-- **Corner degree recurrence on partitions**: for $\lambda \vdash (n + 1)$,
$f^\lambda = \sum_{\mu \vdash n,\, \mu \subseteq \lambda} f^\mu$. -/
theorem finrank_spechtModule_eq_sum_le {n : ℕ} (lam : (n + 1).Partition) :
    Module.finrank ℚ (spechtModule (R := ℚ) lam) =
      ∑ mu : n.Partition with ofPartition mu ≤ ofPartition lam,
        Module.finrank ℚ (spechtModule (R := ℚ) mu) := by
  have h1 := spechtChar_finCastSuccHom lam 1
  rw [map_one, spechtChar_one] at h1; simp_rw [spechtChar_one] at h1; exact_mod_cast h1

/-- **Corner degree recurrence indexed by removable corners**: for $\lambda \vdash (n + 1)$,
$f^\lambda = \sum_{c \in \mathcal{C}(D(\lambda))} f^{\lambda \setminus \{c\}}$. -/
theorem finrank_spechtModule_eq_sum_corners {n : ℕ} (lam : (n + 1).Partition) :
    Module.finrank ℚ (spechtModule (R := ℚ) lam) =
      ∑ c ∈ (ofPartition lam).corners.attach,
        Module.finrank ℚ (spechtModule (R := ℚ) (mem_corners.mp c.property).erasePartition) := by
  rw [finrank_spechtModule_eq_sum_le lam,
    Finset.sum_subtype (p := (ofPartition · ≤ ofPartition lam)) _ (fun _ ↦ by simp),
    ← Finset.univ_eq_attach]
  exact (Fintype.sum_equiv (YoungDiagram.cornersEquivPartition (card_ofPartition lam))
    (fun c ↦ Module.finrank ℚ (spechtModule (R := ℚ) (mem_corners.mp c.property).erasePartition))
    (fun mu ↦ Module.finrank ℚ (spechtModule (R := ℚ) mu.val)) fun c ↦
      congrArg (fun p ↦ Module.finrank ℚ (spechtModule (R := ℚ) p))
        (ofPartition_injective (by
          rw [ofPartition_erasePartition, ofPartition_cornersEquivPartition_apply]))).symm

/-! ### One-Box Pieri Induction Rule -/

/-- Scalar-extended Specht module $k \otimes_{\mathbb{Q}} S^\mu$ transported along
$S_n \simeq^* H_n$. -/
noncomputable def finLastStabilizerSpecht (k : Type*) [Field k] [CharZero k] {n : ℕ}
    (mu : n.Partition) : FDRep k (finLastStabilizer n) :=
  (Action.res (FGModuleCat k) (finCastSuccRangeEquiv n).symm.toMonoidHom).obj
    (spechtModuleBaseChange k mu)

/-- Defining equation for `TauCeti.finLastStabilizerSpecht`. -/
theorem finLastStabilizerSpecht_def (k : Type*) [Field k] [CharZero k] {n : ℕ} (mu : n.Partition) :
    finLastStabilizerSpecht k mu =
      (Action.res (FGModuleCat k) (finCastSuccRangeEquiv n).symm.toMonoidHom).obj
        (spechtModuleBaseChange k mu) := (rfl)

/-- Rational Specht module $S^\mu$ transported to `Equiv.Perm.finLastStabilizer n`. -/
noncomputable abbrev finLastStabilizerSpechtℚ {n : ℕ} (mu : n.Partition) :
    FDRep ℚ (finLastStabilizer n) :=
  (Action.res (FGModuleCat ℚ) (finCastSuccRangeEquiv n).symm.toMonoidHom).obj
    (spechtModule (R := ℚ) mu)

/-- Complex Specht module $S_{\mathbb{C}}^\mu$ transported to `Equiv.Perm.finLastStabilizer n`. -/
noncomputable abbrev finLastStabilizerSpechtℂ {n : ℕ} (mu : n.Partition) :
    FDRep ℂ (finLastStabilizer n) :=
  (Action.res (FGModuleCat ℂ) (finCastSuccRangeEquiv n).symm.toMonoidHom).obj (spechtModuleℂ mu)

private theorem finrank_hom_res_finLastStabilizer {k : Type*} [Field k] {n : ℕ}
    (V : FDRep k (Equiv.Perm (Fin n))) (B : FDRep k (Equiv.Perm (Fin (n + 1)))) :
    Module.finrank k (((Action.res (FGModuleCat k) (finCastSuccRangeEquiv n).symm.toMonoidHom).obj
        V) ⟶ Subgroup.resFDRep (finLastStabilizer n) B) =
      Module.finrank k (V ⟶ (Action.res (FGModuleCat k) (finCastSuccHom n)).obj B) := by
  have hsub : Subgroup.resFDRep (finLastStabilizer n) B =
      (Action.res (FGModuleCat k) (finCastSuccRangeEquiv n).symm.toMonoidHom).obj
        ((Action.res (FGModuleCat k) (finCastSuccHom n)).obj B) := by
    change (Action.res (FGModuleCat k) (finLastStabilizer n).subtype).obj B = _
    rw [← finCastSuccHom_comp_finCastSuccRangeEquiv_symm n, ← MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.actionRes_comp]; rfl
  rw [hsub]
  exact MonoidHom.finrank_hom_actionRes_of_surjective _ (finCastSuccRangeEquiv n).symm.surjective
    V ((Action.res (FGModuleCat k) (finCastSuccHom n)).obj B)

/-- **Frobenius reciprocity multiplicity for one-box induction over $\mathbb{Q}$**:
$\dim_{\mathbb{Q}} \mathrm{Hom}_{\mathbb{Q}[S_{n+1}]}(\mathrm{Ind}_{H_n}^{S_{n+1}} S^\mu,
S^\lambda) = 1$ if $\mu \subseteq \lambda$ and $0$ otherwise. -/
theorem finrank_hom_indFDRep_finLastStabilizerSpecht_rat {n : ℕ} (mu : n.Partition)
    (lam : (n + 1).Partition) :
    Module.finrank ℚ (indFDRep (finLastStabilizerSpechtℚ mu) ⟶ spechtModule (R := ℚ) lam) =
      if ofPartition mu ≤ ofPartition lam then 1 else 0 := by
  rw [FDRep.finrank_hom_indFDRep, finrank_hom_res_finLastStabilizer,
    finrank_hom_res_spechtModule_finCastSuccHom]

/-- **Frobenius reciprocity multiplicity for one-box induction over any characteristic-zero field
$k$**. -/
theorem finrank_hom_indFDRep_finLastStabilizerSpecht {n : ℕ} (k : Type*) [Field k] [CharZero k]
    (mu : n.Partition) (lam : (n + 1).Partition) :
    Module.finrank k (indFDRep (finLastStabilizerSpecht k mu) ⟶ spechtModuleBaseChange k lam) =
      if ofPartition mu ≤ ofPartition lam then 1 else 0 := by
  rw [finLastStabilizerSpecht_def, FDRep.finrank_hom_indFDRep, finrank_hom_res_finLastStabilizer,
    finrank_hom_res_spechtModuleBaseChange_finCastSuccHom]

/-- **Frobenius reciprocity multiplicity for one-box induction over $\mathbb{C}$**. -/
theorem finrank_hom_indFDRep_finLastStabilizerSpechtℂ {n : ℕ} (mu : n.Partition)
    (lam : (n + 1).Partition) :
    Module.finrank ℂ (indFDRep (finLastStabilizerSpechtℂ mu) ⟶ spechtModuleℂ lam) =
      if ofPartition mu ≤ ofPartition lam then 1 else 0 := by
  rw [FDRep.finrank_hom_indFDRep, finrank_hom_res_finLastStabilizer,
    finrank_hom_res_spechtModuleℂ_finCastSuccHom]

/-- **One-box Pieri character formula over $\mathbb{Q}$**: the character of
$\mathrm{Ind}_{H_n}^{S_{n+1}} S^\mu$ is $\sum_{\lambda \vdash n+1,\, \mu \subseteq \lambda}
\chi^\lambda$. -/
theorem character_indFDRep_finLastStabilizerSpecht_rat {n : ℕ} (mu : n.Partition)
    (π : Equiv.Perm (Fin (n + 1))) :
    (indFDRep (finLastStabilizerSpechtℚ mu)).character π =
      ∑ lam : (n + 1).Partition with ofPartition mu ≤ ofPartition lam,
        (spechtModule (R := ℚ) lam).character π := by
  have hexp := eq_sum_spechtChar (ClassFunction.ofFDRep (indFDRep (finLastStabilizerSpechtℚ mu))) π
  rw [ClassFunction.ofFDRep_apply] at hexp; rw [hexp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  let _ : Invertible (Nat.card (Equiv.Perm (Fin (n + 1))) : ℚ) := invertibleOfNonzero (by simp)
  have hpair : ((n + 1).factorial : ℚ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin (n + 1)),
        (ClassFunction.ofFDRep (indFDRep (finLastStabilizerSpechtℚ mu)) : _ → ℚ) σ *
          spechtChar lam σ =
      (Module.finrank ℚ (indFDRep (finLastStabilizerSpechtℚ mu) ⟶
        spechtModule (R := ℚ) lam) : ℚ) := by
    rw [← ClassFunction.characterPairing_ofFDRep_eq_finrank (spechtModule (R := ℚ) lam),
      ClassFunction.characterPairing_symm, ClassFunction.characterPairing_ofFDRep,
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [ClassFunction.ofFDRep_apply, ← spechtChar_cast lam σ⁻¹,
      spechtChar_eq_of_partition_eq lam (Nat.Partition.ext (Equiv.Perm.parts_partition_inv σ)).symm]
  rw [hpair, finrank_hom_indFDRep_finLastStabilizerSpecht_rat, spechtChar_cast]
  by_cases hle : ofPartition mu ≤ ofPartition lam <;>
    simp only [hle, ↓reduceIte, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul]

/-- **One-box Pieri character formula over any field $k$ of characteristic zero**:
$\mathrm{ch}_{S_{n+1}}(\mathrm{Ind}_{H_n}^{S_{n+1}} S_k^\mu)(\pi) =
\sum_{\lambda \vdash n+1,\, \mu \subseteq \lambda} \chi^\lambda(\pi)$. -/
theorem character_indFDRep_finLastStabilizerSpecht {n : ℕ} (k : Type*) [Field k] [CharZero k]
    (mu : n.Partition) (π : Equiv.Perm (Fin (n + 1))) :
    (indFDRep (finLastStabilizerSpecht k mu)).character π =
      ∑ lam : (n + 1).Partition with ofPartition mu ≤ ofPartition lam, (spechtChar lam π : k) := by
  have hrat := congrArg (algebraMap ℚ k) (character_indFDRep_finLastStabilizerSpecht_rat mu π)
  rw [map_sum] at hrat
  have hlhs : (indFDRep (finLastStabilizerSpecht k mu)).character π =
      algebraMap ℚ k ((indFDRep (finLastStabilizerSpechtℚ mu)).character π) := by
    rw [character_indFDRep_sum_quotient, character_indFDRep_sum_quotient, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ht : (Quotient.out t)⁻¹ * π * Quotient.out t ∈ finLastStabilizer n
    · rw [dite_eq_left ht, dite_eq_left ht, finLastStabilizerSpecht_def,
        FDRep.character_actionRes, FDRep.character_actionRes, character_spechtModuleBaseChange,
        ← spechtChar_cast, eq_ratCast, Rat.cast_intCast]
    · rw [dite_eq_right ht, dite_eq_right ht, map_zero]
  exact hlhs.trans (hrat.trans (Finset.sum_congr rfl fun lam _ ↦ by
    rw [← spechtChar_cast, eq_ratCast, Rat.cast_intCast]))

/-- **One-box Pieri character formula over $\mathbb{C}$**. -/
theorem character_indFDRep_finLastStabilizerSpechtℂ {n : ℕ} (mu : n.Partition)
    (π : Equiv.Perm (Fin (n + 1))) :
    (indFDRep (finLastStabilizerSpechtℂ mu)).character π =
      ∑ lam : (n + 1).Partition with ofPartition mu ≤ ofPartition lam,
        (spechtModuleℂ lam).character π := by
  have heq : finLastStabilizerSpechtℂ mu = finLastStabilizerSpecht ℂ mu := by
    change (Action.res (FGModuleCat ℂ) (finCastSuccRangeEquiv n).symm.toMonoidHom).obj
      (spechtModuleℂ mu) = _
    rw [finLastStabilizerSpecht_def, spechtModuleBaseChange_def, spechtModuleℂ_def]
  rw [heq, character_indFDRep_finLastStabilizerSpecht]
  exact Finset.sum_congr rfl fun lam _ ↦ (character_spechtModuleℂ_intCast lam π).symm

/-- **One-box Pieri module decomposition over $\mathbb{Q}$**:
$\mathrm{Ind}_{H_n}^{S_{n+1}} S^\mu \cong \bigoplus_{\lambda \vdash n+1,\, \mu \subseteq \lambda}
S^\lambda$. -/
theorem nonempty_iso_indFDRep_finLastStabilizerSpecht_rat {n : ℕ} (mu : n.Partition) :
    Nonempty (indFDRep (finLastStabilizerSpechtℚ mu) ≅ FDRep.of (Representation.directSum
      fun lam : {lam : (n + 1).Partition // ofPartition mu ≤ ofPartition lam} ↦
        (spechtModule (R := ℚ) lam.val).ρ)) :=
  nonempty_iso_directSum_of_character_eq _ (spechtModule (R := ℚ)) _
    (character_indFDRep_finLastStabilizerSpecht_rat mu)

/-- **One-box Pieri module decomposition over any field $k$ of characteristic zero**. -/
theorem nonempty_iso_indFDRep_finLastStabilizerSpecht {n : ℕ} (k : Type*) [Field k] [CharZero k]
    (mu : n.Partition) :
    Nonempty (indFDRep (finLastStabilizerSpecht k mu) ≅ FDRep.of (Representation.directSum
      fun lam : {lam : (n + 1).Partition // ofPartition mu ≤ ofPartition lam} ↦
        (spechtModuleBaseChange k lam.val).ρ)) :=
  nonempty_iso_directSum_of_character_eq _ (spechtModuleBaseChange k) _ fun π ↦
    (character_indFDRep_finLastStabilizerSpecht k mu π).trans
      (Finset.sum_congr rfl fun lam _ ↦ (character_spechtModuleBaseChange k lam π).symm)

/-- **One-box Pieri module decomposition over $\mathbb{C}$**:
$\mathrm{Ind}_{H_n}^{S_{n+1}} S_{\mathbb{C}}^\mu \cong \bigoplus_{\lambda \vdash n+1,\, \mu
\subseteq \lambda} S_{\mathbb{C}}^\lambda$. -/
theorem nonempty_iso_indFDRep_finLastStabilizerSpechtℂ {n : ℕ} (mu : n.Partition) :
    Nonempty (indFDRep (finLastStabilizerSpechtℂ mu) ≅ FDRep.of (Representation.directSum
      fun lam : {lam : (n + 1).Partition // ofPartition mu ≤ ofPartition lam} ↦
        (spechtModuleℂ lam.val).ρ)) :=
  nonempty_iso_directSum_of_character_eq _ spechtModuleℂ _
    (character_indFDRep_finLastStabilizerSpechtℂ mu)

/-- **Addable degree recurrence on partitions**: for $\mu \vdash n$,
$(n + 1) f^\mu = \sum_{\lambda \vdash n + 1,\, \mu \subseteq \lambda} f^\lambda$. -/
theorem mul_finrank_spechtModule_eq_sum_le {n : ℕ} (mu : n.Partition) :
    (n + 1) * Module.finrank ℚ (spechtModule (R := ℚ) mu) =
      ∑ lam : (n + 1).Partition with ofPartition mu ≤ ofPartition lam,
        Module.finrank ℚ (spechtModule (R := ℚ) lam) := by
  have h1 := character_indFDRep_finLastStabilizerSpecht_rat mu 1
  rw [FDRep.char_one, finrank_indFDRep, index_finLastStabilizer] at h1
  have hres : Module.finrank ℚ (finLastStabilizerSpechtℚ mu) =
      Module.finrank ℚ (spechtModule (R := ℚ) mu) := rfl
  rw [hres] at h1; simp_rw [FDRep.char_one] at h1; exact_mod_cast h1

/-- **Addable degree recurrence indexed by addable cells**: for $\mu \vdash n$,
$(n + 1) f^\mu = \sum_{c \in \mathcal{A}(D(\mu))} f^{\mu \cup \{c\}}$. -/
theorem mul_finrank_spechtModule_eq_sum_addables {n : ℕ} (mu : n.Partition) :
    (n + 1) * Module.finrank ℚ (spechtModule (R := ℚ) mu) =
      ∑ c ∈ (ofPartition mu).addables.attach,
        Module.finrank ℚ (spechtModule (R := ℚ) (mem_addables.mp c.property).addCellPartition) := by
  rw [mul_finrank_spechtModule_eq_sum_le mu,
    Finset.sum_subtype (p := (ofPartition mu ≤ ofPartition ·)) _ (fun _ ↦ by simp),
    ← Finset.univ_eq_attach]
  exact (Fintype.sum_equiv (YoungDiagram.addablesEquivUpperPartitions mu) _ _ fun _ ↦ rfl).symm

/-! ### Young Differential-Poset Up-Down Commutation -/

private theorem character_indFDRep_res_finLastStabilizer {m : ℕ} (mu : (m + 1).Partition)
    (σ : Equiv.Perm (Fin (m + 1))) :
    (indFDRep ((Action.res (FGModuleCat ℚ) (finCastSuccRangeEquiv m).symm.toMonoidHom).obj
      ((Action.res (FGModuleCat ℚ) (finCastSuccHom m)).obj
        (spechtModule (R := ℚ) mu)))).character σ =
      ∑ kap : m.Partition with ofPartition kap ≤ ofPartition mu,
        ∑ nu : (m + 1).Partition with ofPartition kap ≤ ofPartition nu,
          (spechtModule (R := ℚ) nu).character σ := by
  have hcf : ClassFunction.ofFDRep
      ((Action.res (FGModuleCat ℚ) (finCastSuccRangeEquiv m).symm.toMonoidHom).obj
        ((Action.res (FGModuleCat ℚ) (finCastSuccHom m)).obj (spechtModule (R := ℚ) mu))) =
      ∑ kap : m.Partition with ofPartition kap ≤ ofPartition mu,
        ClassFunction.ofFDRep (finLastStabilizerSpechtℚ kap) := Subtype.ext <| funext fun _ ↦ by
    rw [Submodule.coe_sum, Finset.sum_apply, ClassFunction.ofFDRep_apply,
      FDRep.character_actionRes, character_res_spechtModule_finCastSuccHom]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [ClassFunction.ofFDRep_apply, FDRep.character_actionRes]
  have hind := congrArg (fun f ↦ (Subgroup.indClassFunction (finLastStabilizer m) f : _ → ℚ) σ) hcf
  rw [Subgroup.indClassFunction_ofFDRep, ClassFunction.ofFDRep_apply, map_sum,
    Submodule.coe_sum, Finset.sum_apply] at hind
  exact hind.trans (Finset.sum_congr rfl fun _ _ ↦ by
    rw [Subgroup.indClassFunction_ofFDRep, ClassFunction.ofFDRep_apply,
      character_indFDRep_finLastStabilizerSpecht_rat])

/-- **Up-down character commutation identity on $S_{m+1}$**:
$\mathrm{ch}_{S_{m+1}}(\mathrm{Res}^{S_{m+2}}_{S_{m+1}} \mathrm{Ind}_{H_{m+1}}^{S_{m+2}} S^\mu)
= \chi^\mu + \mathrm{ch}_{S_{m+1}}(\mathrm{Ind}_{H_m}^{S_{m+1}} \mathrm{Res}^{S_{m+1}}_{S_m}
S^\mu)$. -/
theorem character_res_indFDRep_finLastStabilizerSpecht {m : ℕ} (mu : (m + 1).Partition) :
    FDRep.character ((Action.res (FGModuleCat ℚ) (finCastSuccHom (m + 1))).obj
      (indFDRep (finLastStabilizerSpechtℚ mu))) =
      (spechtModule (R := ℚ) mu).character +
        (indFDRep ((Action.res (FGModuleCat ℚ) (finCastSuccRangeEquiv m).symm.toMonoidHom).obj
          ((Action.res (FGModuleCat ℚ) (finCastSuccHom m)).obj
            (spechtModule (R := ℚ) mu)))).character := by
  ext σ
  rw [Pi.add_apply, FDRep.character_actionRes, character_indFDRep_finLastStabilizerSpecht_rat,
    character_indFDRep_res_finLastStabilizer]
  simp_rw [← FDRep.character_actionRes _ (finCastSuccHom (m + 1)),
    character_res_spechtModule_finCastSuccHom]
  rw [sum_filter_sum_filter (fun lam : (m + 2).Partition ↦ ofPartition mu ≤ ofPartition lam)
      (fun lam nu ↦ ofPartition nu ≤ ofPartition lam),
    sum_filter_sum_filter (fun kap : m.Partition ↦ ofPartition kap ≤ ofPartition mu)
      (fun kap nu ↦ ofPartition kap ≤ ofPartition nu)]
  have hsingle : (spechtModule (R := ℚ) mu).character σ = ∑ nu : (m + 1).Partition,
      (if mu = nu then 1 else 0) • (spechtModule (R := ℚ) nu).character σ := by
    rw [Finset.sum_eq_single mu, ite_eq_left rfl, one_smul]
    · intro nu _ hne; rw [ite_eq_right hne.symm, zero_smul]
    · exact fun habs ↦ absurd (Finset.mem_univ mu) habs
  conv_rhs => rw [hsingle, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun nu _ ↦ ?_
  rw [card_upperCovers_eq_card_lowerCovers_add_ite mu nu, add_smul, add_comm]

/-- **Up-down module isomorphism in $\mathbb{Q}[S_{m+1}]$-modules**:
$\mathrm{Res}^{S_{m+2}}_{S_{m+1}} \mathrm{Ind}_{H_{m+1}}^{S_{m+2}} S^\mu \cong S^\mu \oplus
\mathrm{Ind}_{H_m}^{S_{m+1}} \mathrm{Res}^{S_{m+1}}_{S_m} S^\mu$. -/
theorem nonempty_iso_res_indFDRep_finLastStabilizerSpecht {m : ℕ} (mu : (m + 1).Partition) :
    Nonempty (((Action.res (FGModuleCat ℚ) (finCastSuccHom (m + 1))).obj
      (indFDRep (finLastStabilizerSpechtℚ mu))) ≅
      (spechtModule (R := ℚ) mu ⊞
        indFDRep ((Action.res (FGModuleCat ℚ) (finCastSuccRangeEquiv m).symm.toMonoidHom).obj
          ((Action.res (FGModuleCat ℚ) (finCastSuccHom m)).obj (spechtModule (R := ℚ) mu))))) :=
  FDRep.nonempty_iso_of_character_eq _ _
    ((character_res_indFDRep_finLastStabilizerSpecht mu).trans (FDRep.char_biprod _ _).symm)

/-! ### Branching Multiplicity Separation on $S_3 \downarrow S_2$ -/

/-- In $S_3 \downarrow S_2$, $S^{(2)}$ has multiplicity $1$ in $\mathrm{Res} S^{(2,1)}$. -/
theorem finrank_hom_res_spechtModule_indiscrete_two_singletonSecondRow_one :
    Module.finrank ℚ (spechtModule (R := ℚ) (Nat.Partition.indiscrete 2) ⟶
      (Action.res (FGModuleCat ℚ) (finCastSuccHom 2)).obj
        (spechtModule (R := ℚ) (TauCeti.Nat.Partition.singletonSecondRow 1))) = 1 :=
  (finrank_hom_res_spechtModule_finCastSuccHom _ _).trans
    (ite_eq_left ofPartition_indiscrete_two_le_singletonSecondRow_one)

/-- In $S_3 \downarrow S_2$, $S^{(1,1)}$ has multiplicity $0$ in $\mathrm{Res} S^{(3)}$. -/
theorem finrank_hom_res_spechtModule_ones_two_indiscrete_three :
    Module.finrank ℚ (spechtModule (R := ℚ) (TauCeti.Nat.Partition.ones 2) ⟶
      (Action.res (FGModuleCat ℚ) (finCastSuccHom 2)).obj
        (spechtModule (R := ℚ) (Nat.Partition.indiscrete 3))) = 0 :=
  (finrank_hom_res_spechtModule_finCastSuccHom _ _).trans
    (ite_eq_right not_ofPartition_ones_two_le_indiscrete_three)

end TauCeti
