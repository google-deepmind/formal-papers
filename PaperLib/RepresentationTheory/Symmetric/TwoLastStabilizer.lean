module

public import PaperLib.RepresentationTheory.Symmetric.Branching
public import Mathlib.GroupTheory.Coset.Basic

/-!
# Two-Last Point Stabilizer, Double Cosets, and Contiguous-Cycle Coset Transversals in $S_n$

This module develops the subgroup, left-coset, double-coset, and contiguous-cycle transversal
combinatorics of the two-last point-stabilizer subgroup $S_{n-2} \le S_n$
(`Equiv.Perm.finTwoLastStabilizer n`):

1. **Two-last stabilizer subgroup and iterated embedding**: `Equiv.Perm.finTwoLastStabilizer n`
   fixing the last two indices of `Fin n`, the canonical monoid embedding
   `Equiv.Perm.finCastSuccTwoHom` compatible with iterating `Equiv.Perm.finCastSuccHom` twice
   (`Equiv.Perm.finCastSuccTwoHom_eq_comp_finCastSuccHom`), the group isomorphism
   `Equiv.Perm.finCastSuccTwoEquiv`, and the subgroup order formula $(n - 2)!$.
2. **Left cosets and ordered distinct pairs**: the explicit bijection
   `Equiv.Perm.leftCosetEquivDistinctPair` from $S_n / S_{n-2}$ onto ordered pairs of distinct
   points in `Fin n`, inverse coset evaluation
   (`Equiv.Perm.leftCosetEquivDistinctPair_symm_apply_pair`), quotient cardinality $n(n - 1)$, and
   subgroup index.
3. **Seven double-coset representatives**: `Equiv.Perm.doubleCosetRep` for $n \ge 4$, pointwise
   evaluation on the four trailing coordinates, and the unique double-coset decomposition
   `Equiv.Perm.exists_unique_doubleCosetRep` of $S_n$ modulo $S_{n-2}$.
4. **Contiguous-cycle Horner coset transversals**: the top-down adjacent-transposition recursion
   `Equiv.Perm.lastCycleTransversal` realizing the contiguous cycles moving `Fin.last m` to `a`,
   its single-step coset and product decompositions (`Equiv.Perm.lastCycleCosetEquiv`,
   `Equiv.Perm.lastCycleMulEquiv`), and the two-step coset transversal
   `Equiv.Perm.twoStepCosetRep` with canonical bijections `Equiv.Perm.twoStepCosetEquiv` and
   `Equiv.Perm.twoStepMulEquiv` on $S_{m+2}$.

## Main declarations

* `Equiv.Perm.finTwoLastStabilizer`, `Equiv.Perm.finCastSuccTwoHom`,
  `Equiv.Perm.finCastSuccTwoHom_eq_comp_finCastSuccHom`, `Equiv.Perm.finCastSuccTwoEquiv`,
  `Equiv.Perm.card_finTwoLastStabilizer`: two-last point-stabilizer subgroup and $S_{n-2}$
  isomorphism.
* `Equiv.Perm.leftCosetEquivDistinctPair`,
  `Equiv.Perm.leftCosetEquivDistinctPair_symm_apply_pair`,
  `Equiv.Perm.card_quotient_finTwoLastStabilizer`, `Equiv.Perm.index_finTwoLastStabilizer`:
  left-coset enumeration by ordered distinct pairs.
* `Equiv.Perm.doubleCosetRep`, `Equiv.Perm.doubleCosetRep_six_apply_sub_three`,
  `Equiv.Perm.exists_unique_doubleCosetRep`: canonical seven-element double-coset transversal for
  $n \ge 4$.
* `Equiv.Perm.lastCycleTransversal`, `Equiv.Perm.lastCycleCosetEquiv`,
  `Equiv.Perm.lastCycleMulEquiv`, `Equiv.Perm.twoStepCosetRep`, `Equiv.Perm.twoStepCosetEquiv`,
  `Equiv.Perm.twoStepMulEquiv`: top-down adjacent-transposition cycle transversals and two-step
  coset factorizations.

## References

* Armando Bellante, Martin Plávala, Alessandro Luongo, *The Generalized Skew Spectrum of
  Graphs*, arXiv:2505.23609 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Nat

namespace Equiv.Perm

/-! ### Part 1: Two-Last Stabilizer Subgroup and Iterated Block Embedding -/

/-- The subgroup of permutations of `Fin n` fixing `⟨n - 2, _⟩` (when `2 ≤ n`) and `⟨n - 1, _⟩`
(when `1 ≤ n`), isomorphic to $S_{n-2}$ for `2 ≤ n`. -/
def finTwoLastStabilizer (n : ℕ) : Subgroup (Perm (Fin n)) where
  carrier := {σ | (∀ h2 : 2 ≤ n, σ ⟨n - 2, by omega⟩ = ⟨n - 2, by omega⟩) ∧
    (∀ h1 : 1 ≤ n, σ ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩)}
  mul_mem' {σ τ} hσ hτ :=
    ⟨fun h2 ↦ by rw [Perm.mul_apply, hτ.1 h2, hσ.1 h2],
     fun h1 ↦ by rw [Perm.mul_apply, hτ.2 h1, hσ.2 h1]⟩
  one_mem' := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  inv_mem' {σ} hσ :=
    ⟨fun h2 ↦ Perm.inv_eq_iff_eq.mpr (hσ.1 h2).symm,
     fun h1 ↦ Perm.inv_eq_iff_eq.mpr (hσ.2 h1).symm⟩

/-- Defining equation for `Equiv.Perm.finTwoLastStabilizer`. -/
theorem finTwoLastStabilizer_def (n : ℕ) :
    finTwoLastStabilizer n =
      { carrier := {σ | (∀ h2 : 2 ≤ n, σ ⟨n - 2, by omega⟩ = ⟨n - 2, by omega⟩) ∧
          (∀ h1 : 1 ≤ n, σ ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩)}
        mul_mem' := fun {σ τ} hσ hτ ↦
          ⟨fun h2 ↦ by rw [Perm.mul_apply, hτ.1 h2, hσ.1 h2],
           fun h1 ↦ by rw [Perm.mul_apply, hτ.2 h1, hσ.2 h1]⟩
        one_mem' := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
        inv_mem' := fun {σ} hσ ↦
          ⟨fun h2 ↦ Perm.inv_eq_iff_eq.mpr (hσ.1 h2).symm,
           fun h1 ↦ Perm.inv_eq_iff_eq.mpr (hσ.2 h1).symm⟩ } := (rfl)

@[simp, grind =]
theorem mem_finTwoLastStabilizer_iff {n : ℕ} {σ : Perm (Fin n)} :
    σ ∈ finTwoLastStabilizer n ↔
      (∀ h2 : 2 ≤ n, σ ⟨n - 2, by omega⟩ = ⟨n - 2, by omega⟩) ∧
        (∀ h1 : 1 ≤ n, σ ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩) := Iff.rfl

/-- Decidability of membership in `Equiv.Perm.finTwoLastStabilizer n`. -/
instance instDecidableMemFinTwoLastStabilizer (n : ℕ) (σ : Perm (Fin n)) :
    Decidable (σ ∈ finTwoLastStabilizer n) :=
  inferInstanceAs (Decidable
    ((∀ h2 : 2 ≤ n, σ ⟨n - 2, by omega⟩ = ⟨n - 2, by omega⟩) ∧
      (∀ h1 : 1 ≤ n, σ ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩)))

/-- Membership in `finTwoLastStabilizer n` for `2 ≤ n` in terms of fixing `n - 2` and `n - 1`. -/
theorem mem_finTwoLastStabilizer_iff_of_two_le {n : ℕ} (hn : 2 ≤ n) {σ : Perm (Fin n)} :
    σ ∈ finTwoLastStabilizer n ↔
      σ ⟨n - 2, by omega⟩ = ⟨n - 2, by omega⟩ ∧ σ ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ :=
  ⟨fun h ↦ ⟨h.1 hn, h.2 (by omega)⟩, fun h ↦ ⟨fun _ ↦ h.1, fun _ ↦ h.2⟩⟩

/-- Membership in `finTwoLastStabilizer (m + 2)` via fixing the two last coordinates. -/
theorem mem_finTwoLastStabilizer_succ_succ_iff {m : ℕ} {σ : Perm (Fin (m + 2))} :
    σ ∈ finTwoLastStabilizer (m + 2) ↔
      σ (Fin.last m).castSucc = (Fin.last m).castSucc ∧
        σ (Fin.last (m + 1)) = Fin.last (m + 1) := by
  rw [mem_finTwoLastStabilizer_iff_of_two_le (by omega)]; rfl

/-- Membership in `finTwoLastStabilizer n` as fixing all indices `x` with `n - 2 ≤ x.1`. -/
theorem mem_finTwoLastStabilizer_iff_forall_le {n : ℕ} {σ : Perm (Fin n)} :
    σ ∈ finTwoLastStabilizer n ↔ ∀ x : Fin n, n - 2 ≤ x.val → σ x = x := by
  rw [mem_finTwoLastStabilizer_iff]
  refine ⟨?_, fun h ↦
    ⟨fun h2 ↦ h ⟨n - 2, by omega⟩ (by simp), fun h1 ↦ h ⟨n - 1, by omega⟩ (by simp; omega)⟩⟩
  rintro ⟨h2, h1⟩ x hx
  rcases le_or_gt 2 n with hn2 | hn2
  · rcases (by omega : x.val = n - 2 ∨ x.val = n - 1) with hx2 | hx1
    · rw [show x = ⟨n - 2, by omega⟩ from Fin.ext hx2]; exact h2 hn2
    · rw [show x = ⟨n - 1, by omega⟩ from Fin.ext hx1]; exact h1 (by omega)
  · have hn1 : 1 ≤ n := by have := x.isLt; omega
    rw [show x = ⟨n - 1, by omega⟩ from Fin.ext (by have := x.isLt; omega)]; exact h1 hn1

/-- Any permutation in `finTwoLastStabilizer n` fixes `⟨n - 2, _⟩` when `2 ≤ n`. -/
theorem finTwoLastStabilizer_apply_sub_two {n : ℕ} (hn : 2 ≤ n) {σ : Perm (Fin n)}
    (hσ : σ ∈ finTwoLastStabilizer n) : σ ⟨n - 2, by omega⟩ = ⟨n - 2, by omega⟩ := hσ.1 hn

/-- Any permutation in `finTwoLastStabilizer n` fixes `⟨n - 1, _⟩` when `1 ≤ n`. -/
theorem finTwoLastStabilizer_apply_sub_one {n : ℕ} (hn : 1 ≤ n) {σ : Perm (Fin n)}
    (hσ : σ ∈ finTwoLastStabilizer n) : σ ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := hσ.2 hn

/-- Canonical embedding $S_{n-2} \hookrightarrow S_n$ for `2 ≤ n` built by iterating
`Equiv.Perm.finCastSuccHom` twice and transporting along `n - 2 + 1 + 1 = n`. -/
def finCastSuccTwoHom (n : ℕ) (hn : 2 ≤ n) : Perm (Fin (n - 2)) →* Perm (Fin n) :=
  MonoidHom.comp
    { toFun := (finCongr (by omega : n - 2 + 1 + 1 = n)).permCongr
      map_one' := by ext x; simp
      map_mul' := fun σ τ ↦ by ext x; simp }
    ((finCastSuccHom (n - 2 + 1)).comp (finCastSuccHom (n - 2)))

/-- Defining equation for `Equiv.Perm.finCastSuccTwoHom`. -/
theorem finCastSuccTwoHom_def (n : ℕ) (hn : 2 ≤ n) :
    finCastSuccTwoHom n hn =
      MonoidHom.comp
        { toFun := (finCongr (by omega : n - 2 + 1 + 1 = n)).permCongr
          map_one' := by ext x; simp
          map_mul' := fun σ τ ↦ by ext x; simp }
        ((finCastSuccHom (n - 2 + 1)).comp (finCastSuccHom (n - 2))) := (rfl)

/-- At `n = m + 2`, `finCastSuccTwoHom (m + 2) hn` equals the two-step composition
`(finCastSuccHom (m + 1)).comp (finCastSuccHom m)`. -/
theorem finCastSuccTwoHom_eq_comp_finCastSuccHom (m : ℕ) (hn : 2 ≤ m + 2 := by omega) :
    finCastSuccTwoHom (m + 2) hn = (finCastSuccHom (m + 1)).comp (finCastSuccHom m) := by
  refine MonoidHom.ext fun σ ↦ Perm.ext fun x ↦ ?_
  rw [finCastSuccTwoHom_def, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply]
  change (finCongr rfl).permCongr (finCastSuccHom (m + 1) (finCastSuccHom m σ)) x =
    finCastSuccHom (m + 1) (finCastSuccHom m σ) x
  simp

@[simp, grind =]
theorem finCastSuccTwoHom_apply_lt {n : ℕ} (hn : 2 ≤ n) (σ : Perm (Fin (n - 2)))
    (i : Fin (n - 2)) :
    finCastSuccTwoHom n hn σ ⟨i.val, by omega⟩ = ⟨(σ i).val, by omega⟩ := by
  rw [finCastSuccTwoHom_def, MonoidHom.comp_apply, MonoidHom.comp_apply]
  change (finCongr (by omega : n - 2 + 1 + 1 = n)).permCongr
    (finCastSuccHom (n - 2 + 1) (finCastSuccHom (n - 2) σ)) ⟨i.val, by omega⟩ = _
  rw [Equiv.permCongr_apply,
    show (finCongr (by omega : n - 2 + 1 + 1 = n)).symm ⟨i.val, by omega⟩ =
      i.castSucc.castSucc from Fin.ext rfl,
    finCastSuccHom_apply_castSucc, finCastSuccHom_apply_castSucc]
  exact Fin.ext rfl

@[simp, grind =]
theorem finCastSuccTwoHom_apply_sub_two {n : ℕ} (hn : 2 ≤ n) (σ : Perm (Fin (n - 2))) :
    finCastSuccTwoHom n hn σ ⟨n - 2, by omega⟩ = ⟨n - 2, by omega⟩ := by
  rw [finCastSuccTwoHom_def, MonoidHom.comp_apply, MonoidHom.comp_apply]
  change (finCongr (by omega : n - 2 + 1 + 1 = n)).permCongr
    (finCastSuccHom (n - 2 + 1) (finCastSuccHom (n - 2) σ)) ⟨n - 2, by omega⟩ = _
  rw [Equiv.permCongr_apply,
    show (finCongr (by omega : n - 2 + 1 + 1 = n)).symm ⟨n - 2, by omega⟩ =
      (Fin.last (n - 2)).castSucc from Fin.ext rfl,
    finCastSuccHom_apply_castSucc, finCastSuccHom_apply_last]
  exact Fin.ext rfl

@[simp, grind =]
theorem finCastSuccTwoHom_apply_sub_one {n : ℕ} (hn : 2 ≤ n) (σ : Perm (Fin (n - 2))) :
    finCastSuccTwoHom n hn σ ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
  rw [finCastSuccTwoHom_def, MonoidHom.comp_apply, MonoidHom.comp_apply]
  change (finCongr (by omega : n - 2 + 1 + 1 = n)).permCongr
    (finCastSuccHom (n - 2 + 1) (finCastSuccHom (n - 2) σ)) ⟨n - 1, by omega⟩ = _
  rw [Equiv.permCongr_apply,
    show (finCongr (by omega : n - 2 + 1 + 1 = n)).symm ⟨n - 1, by omega⟩ =
      Fin.last (n - 2 + 1) from Fin.ext (by simp; omega),
    finCastSuccHom_apply_last]
  exact Fin.ext (by simp; omega)

/-- Every element in the image of `finCastSuccTwoHom n hn` lies in `finTwoLastStabilizer n`. -/
theorem finCastSuccTwoHom_mem_finTwoLastStabilizer {n : ℕ} (hn : 2 ≤ n)
    (σ : Perm (Fin (n - 2))) : finCastSuccTwoHom n hn σ ∈ finTwoLastStabilizer n :=
  (mem_finTwoLastStabilizer_iff_of_two_le hn).mpr
    ⟨finCastSuccTwoHom_apply_sub_two hn σ, finCastSuccTwoHom_apply_sub_one hn σ⟩

/-- Iterating `finCastSuccHom` twice embeds `Perm (Fin m)` into `finTwoLastStabilizer (m + 2)`. -/
theorem finCastSuccHom_finCastSuccHom_mem_finTwoLastStabilizer (m : ℕ) (σ : Perm (Fin m)) :
    finCastSuccHom (m + 1) (finCastSuccHom m σ) ∈ finTwoLastStabilizer (m + 2) := by
  rw [← MonoidHom.comp_apply, ← finCastSuccTwoHom_eq_comp_finCastSuccHom m]
  exact finCastSuccTwoHom_mem_finTwoLastStabilizer (n := m + 2) (by omega) σ

/-- The two-step embedding `finCastSuccTwoHom n hn` is injective. -/
theorem finCastSuccTwoHom_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (finCastSuccTwoHom n hn) := fun σ₁ σ₂ h ↦
  Perm.ext fun i ↦ by
    have hi := congrArg Fin.val (Perm.congr_fun h ⟨i.val, by omega⟩)
    simp only [finCastSuccTwoHom_apply_lt] at hi; exact Fin.ext hi

private theorem val_lt_sub_two_of_mem_finTwoLastStabilizer {n : ℕ} (hn : 2 ≤ n)
    {τ : Perm (Fin n)} (hτ : τ ∈ finTwoLastStabilizer n) (i : Fin (n - 2)) :
    (τ ⟨i.val, by omega⟩).val < n - 2 := by
  have hne2 : (τ ⟨i.val, by omega⟩).val ≠ n - 2 := fun h ↦ by
    have hval := congrArg Fin.val (τ.injective ((Fin.ext h).trans
      (finTwoLastStabilizer_apply_sub_two hn hτ).symm)); simp only at hval; omega
  have hne1 : (τ ⟨i.val, by omega⟩).val ≠ n - 1 := fun h ↦ by
    have hval := congrArg Fin.val (τ.injective ((Fin.ext h).trans
      (finTwoLastStabilizer_apply_sub_one (by omega) hτ).symm)); simp only at hval; omega
  have hlt := (τ ⟨i.val, by omega⟩).isLt; omega

private def restrictPermOfFinTwoLastStabilizer {n : ℕ} (hn : 2 ≤ n) (τ : Perm (Fin n))
    (hτ : τ ∈ finTwoLastStabilizer n) : Perm (Fin (n - 2)) where
  toFun i := ⟨(τ ⟨i.val, by omega⟩).val, val_lt_sub_two_of_mem_finTwoLastStabilizer hn hτ i⟩
  invFun i := ⟨(τ⁻¹ ⟨i.val, by omega⟩).val,
    val_lt_sub_two_of_mem_finTwoLastStabilizer hn ((finTwoLastStabilizer n).inv_mem hτ) i⟩
  left_inv i := Fin.ext <| by
    dsimp only; have hlt : (τ ⟨i.val, by omega⟩).val < n := (τ ⟨i.val, by omega⟩).isLt
    rw [show (⟨(τ ⟨i.val, by omega⟩).val, hlt⟩ : Fin n) = τ ⟨i.val, by omega⟩ from Fin.ext rfl,
      Perm.inv_def, Equiv.symm_apply_apply]
  right_inv i := Fin.ext <| by
    dsimp only; have hlt : (τ⁻¹ ⟨i.val, by omega⟩).val < n := (τ⁻¹ ⟨i.val, by omega⟩).isLt
    rw [show (⟨(τ⁻¹ ⟨i.val, by omega⟩).val, hlt⟩ : Fin n) = τ⁻¹ ⟨i.val, by omega⟩ from Fin.ext rfl,
      Perm.inv_def, Equiv.apply_symm_apply]

/-- Canonical isomorphism $S_{n-2} \simeq^* \mathrm{finTwoLastStabilizer}(n)$ for `2 ≤ n`. -/
def finCastSuccTwoEquiv (n : ℕ) (hn : 2 ≤ n) : Perm (Fin (n - 2)) ≃* finTwoLastStabilizer n where
  toFun σ := ⟨finCastSuccTwoHom n hn σ, finCastSuccTwoHom_mem_finTwoLastStabilizer hn σ⟩
  invFun τ := restrictPermOfFinTwoLastStabilizer hn τ.val τ.property
  left_inv σ := Perm.ext fun i ↦ Fin.ext <| by simp [restrictPermOfFinTwoLastStabilizer]
  right_inv τ := Subtype.ext <| Perm.ext fun x ↦ by
    rcases lt_or_ge x.val (n - 2) with hx | hx
    · rw [show x = ⟨(⟨x.val, hx⟩ : Fin (n - 2)).val, by omega⟩ from Fin.ext rfl,
        finCastSuccTwoHom_apply_lt]; exact Fin.ext rfl
    · rcases (by omega : x.val = n - 2 ∨ x.val = n - 1) with hx2 | hx1
      · rw [show x = ⟨n - 2, by omega⟩ from Fin.ext hx2, finCastSuccTwoHom_apply_sub_two,
          finTwoLastStabilizer_apply_sub_two hn τ.property]
      · rw [show x = ⟨n - 1, by omega⟩ from Fin.ext hx1, finCastSuccTwoHom_apply_sub_one,
          finTwoLastStabilizer_apply_sub_one (by omega) τ.property]
  map_mul' σ₁ σ₂ := Subtype.ext (map_mul (finCastSuccTwoHom n hn) σ₁ σ₂)

@[simp, grind =]
theorem coe_finCastSuccTwoEquiv_apply {n : ℕ} (hn : 2 ≤ n) (σ : Perm (Fin (n - 2))) :
    (finCastSuccTwoEquiv n hn σ : Perm (Fin n)) = finCastSuccTwoHom n hn σ := (rfl)

@[simp]
theorem subtype_comp_finCastSuccTwoEquiv (n : ℕ) (hn : 2 ≤ n) :
    (finTwoLastStabilizer n).subtype.comp ↑(finCastSuccTwoEquiv n hn) =
      finCastSuccTwoHom n hn := by ext σ x; rfl

@[simp]
theorem finCastSuccTwoHom_finCastSuccTwoEquiv_symm {n : ℕ} (hn : 2 ≤ n)
    (τ : finTwoLastStabilizer n) :
    finCastSuccTwoHom n hn ((finCastSuccTwoEquiv n hn).symm τ) = (τ : Perm (Fin n)) :=
  congrArg Subtype.val ((finCastSuccTwoEquiv n hn).apply_symm_apply τ)

/-- The two-last stabilizer subgroup has cardinality `(n - 2)!`. -/
@[grind =]
theorem card_finTwoLastStabilizer (n : ℕ) : Fintype.card (finTwoLastStabilizer n) = (n - 2)! := by
  rcases lt_or_ge n 2 with hn | hn
  · have hsub : Subsingleton (Perm (Fin n)) := by
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> infer_instance
    have : Subsingleton (finTwoLastStabilizer n) := inferInstance
    rw [Fintype.card_eq_one_iff.mpr ⟨1, fun x ↦ Subsingleton.elim x 1⟩,
      show n - 2 = 0 by omega, Nat.factorial_zero]
  · rw [Fintype.card_congr (finCastSuccTwoEquiv n hn).toEquiv.symm, Fintype.card_perm,
      Fintype.card_fin]

/-! ### Part 2: Left Cosets Modulo `finTwoLastStabilizer` and Ordered Distinct Pairs -/

private def permOfDistinctPair {n : ℕ} (hn : 2 ≤ n) (u v : Fin n) : Perm (Fin n) :=
  Equiv.swap (Equiv.swap ⟨n - 2, by omega⟩ u ⟨n - 1, by omega⟩) v * Equiv.swap ⟨n - 2, by omega⟩ u

private theorem permOfDistinctPair_apply {n : ℕ} (hn : 2 ≤ n) (u v : Fin n) (huv : u ≠ v) :
    permOfDistinctPair hn u v ⟨n - 2, by omega⟩ = u ∧
      permOfDistinctPair hn u v ⟨n - 1, by omega⟩ = v := by
  dsimp only [permOfDistinctPair]
  set a : Fin n := ⟨n - 2, by omega⟩; set b : Fin n := ⟨n - 1, by omega⟩
  set τ₁ := Equiv.swap a u
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]; omega
  have h1 : τ₁ a = u := Equiv.swap_apply_left a u
  have hne : τ₁ b ≠ u := fun h ↦ hab (τ₁.injective (h1.trans h.symm))
  exact ⟨by rw [Perm.mul_apply, h1, Equiv.swap_apply_of_ne_of_ne hne.symm huv],
    by rw [Perm.mul_apply, Equiv.swap_apply_left]⟩

/-- Canonical bijection between left cosets `Perm (Fin n) ⧸ finTwoLastStabilizer n` and ordered
pairs of distinct elements of `Fin n`, sending `⟦σ⟧ ↦ (σ(n - 2), σ(n - 1))`. -/
def leftCosetEquivDistinctPair (n : ℕ) (hn : 2 ≤ n) :
    (Perm (Fin n) ⧸ finTwoLastStabilizer n) ≃ {p : Fin n × Fin n // p.1 ≠ p.2} where
  toFun := Quotient.lift
    (fun σ : Perm (Fin n) ↦
      (⟨(σ ⟨n - 2, by omega⟩, σ ⟨n - 1, by omega⟩),
        fun h ↦ by have hval := congrArg Fin.val (σ.injective h); simp only at hval; omega⟩ :
        {p : Fin n × Fin n // p.1 ≠ p.2}))
    fun σ₁ σ₂ h ↦ Subtype.ext <| Prod.ext
      (by
        have hfix := finTwoLastStabilizer_apply_sub_two hn (QuotientGroup.leftRel_apply.mp h)
        rw [Perm.mul_apply, Perm.inv_eq_iff_eq] at hfix; exact hfix.symm)
      (by
        have hfix := finTwoLastStabilizer_apply_sub_one (by omega)
          (QuotientGroup.leftRel_apply.mp h)
        rw [Perm.mul_apply, Perm.inv_eq_iff_eq] at hfix; exact hfix.symm)
  invFun p := (permOfDistinctPair hn p.val.1 p.val.2 : Perm (Fin n) ⧸ finTwoLastStabilizer n)
  left_inv q := by
    obtain ⟨σ, rfl⟩ := Quotient.exists_rep q; apply QuotientGroup.eq.mpr
    rw [mem_finTwoLastStabilizer_iff_of_two_le hn, Perm.mul_apply, Perm.mul_apply]
    dsimp only [Quotient.lift_mk]
    have hne : σ ⟨n - 2, by omega⟩ ≠ σ ⟨n - 1, by omega⟩ := fun h ↦ by
      have hval := congrArg Fin.val (σ.injective h); simp only at hval; omega
    obtain ⟨h1, h2⟩ := permOfDistinctPair_apply hn _ _ hne
    exact ⟨Perm.inv_eq_iff_eq.mpr h1.symm, Perm.inv_eq_iff_eq.mpr h2.symm⟩
  right_inv := fun ⟨⟨u, v⟩, huv⟩ ↦ Subtype.ext <| Prod.ext
    (permOfDistinctPair_apply hn u v huv).1 (permOfDistinctPair_apply hn u v huv).2

@[simp]
theorem leftCosetEquivDistinctPair_apply (n : ℕ) (hn : 2 ≤ n) (σ : Perm (Fin n)) :
    (leftCosetEquivDistinctPair n hn (σ : Perm (Fin n) ⧸ finTwoLastStabilizer n)).val =
      (σ ⟨n - 2, by omega⟩, σ ⟨n - 1, by omega⟩) := (rfl)

/-- A coset `⟦σ⟧` equals `(leftCosetEquivDistinctPair n hn).symm p` if and only if `σ` maps
`⟨n - 2, _⟩` to `p.1.1` and `⟨n - 1, _⟩` to `p.1.2`. -/
theorem eq_leftCosetEquivDistinctPair_symm_iff (n : ℕ) (hn : 2 ≤ n) (σ : Perm (Fin n))
    (p : {p : Fin n × Fin n // p.1 ≠ p.2}) :
    (σ : Perm (Fin n) ⧸ finTwoLastStabilizer n) = (leftCosetEquivDistinctPair n hn).symm p ↔
      σ ⟨n - 2, by omega⟩ = p.val.1 ∧ σ ⟨n - 1, by omega⟩ = p.val.2 := by
  rw [Equiv.eq_symm_apply, Subtype.ext_iff, leftCosetEquivDistinctPair_apply, Prod.ext_iff]

/-- Any representative `Quotient.out` of `(leftCosetEquivDistinctPair n hn).symm ⟨(a, b), hab⟩`
maps `⟨n - 2, _⟩` to `a` and `⟨n - 1, _⟩` to `b`. -/
theorem leftCosetEquivDistinctPair_symm_apply_pair (n : ℕ) (hn : 2 ≤ n)
    (a b : Fin n) (hab : a ≠ b) :
    Quotient.out ((leftCosetEquivDistinctPair n hn).symm ⟨(a, b), hab⟩)
        ⟨n - 2, by omega⟩ = a ∧
      Quotient.out ((leftCosetEquivDistinctPair n hn).symm ⟨(a, b), hab⟩)
        ⟨n - 1, by omega⟩ = b :=
  (eq_leftCosetEquivDistinctPair_symm_iff n hn _ ⟨(a, b), hab⟩).mp (Quotient.out_eq _)

/-- The quotient `Perm (Fin n) ⧸ finTwoLastStabilizer n` has cardinality `n * (n - 1)` for
`2 ≤ n`. -/
@[simp]
theorem card_quotient_finTwoLastStabilizer (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card (Perm (Fin n) ⧸ finTwoLastStabilizer n) = n * (n - 1) := by
  rw [Fintype.card_congr (leftCosetEquivDistinctPair n hn)]
  have heq : Fintype.card {p : Fin n × Fin n // p.1 ≠ p.2} =
      (Finset.univ : Finset (Fin n)).offDiag.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun ⟨p, hp⟩ ↦ ⟨p, Finset.mem_offDiag.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _, hp⟩⟩
        invFun := fun ⟨p, hp⟩ ↦ ⟨p, (Finset.mem_offDiag.mp hp).2.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [heq, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]

/-- The subgroup `finTwoLastStabilizer n` has index `n * (n - 1)` for `2 ≤ n`. -/
@[simp]
theorem index_finTwoLastStabilizer (n : ℕ) (hn : 2 ≤ n) :
    (finTwoLastStabilizer n).index = n * (n - 1) := by
  rw [Subgroup.index, Nat.card_eq_fintype_card, card_quotient_finTwoLastStabilizer n hn]

/-! ### Part 3: Seven Canonical Double-Coset Representatives ($n \ge 4$) -/

/-- The seven canonical double-coset representatives for
$\mathrm{finTwoLastStabilizer}(n) \backslash S_n / \mathrm{finTwoLastStabilizer}(n)$ when `4 ≤ n`.
In 0-based coordinates $a = n - 4, b = n - 3, c = n - 2, d = n - 1$, these are:
`1`, `(c d)`, `(b c)`, `(b d)`, `(b c)(c d)`, `(b d)(d c)`, and `(a c)(b d)`. -/
def doubleCosetRep (n : ℕ) (hn : 4 ≤ n) (i : Fin 7) : Perm (Fin n) :=
  if i.val = 0 then 1
  else if i.val = 1 then Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
  else if i.val = 2 then Equiv.swap ⟨n - 3, by omega⟩ ⟨n - 2, by omega⟩
  else if i.val = 3 then Equiv.swap ⟨n - 3, by omega⟩ ⟨n - 1, by omega⟩
  else if i.val = 4 then Equiv.swap ⟨n - 3, by omega⟩ ⟨n - 2, by omega⟩ *
      Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
  else if i.val = 5 then Equiv.swap ⟨n - 3, by omega⟩ ⟨n - 1, by omega⟩ *
      Equiv.swap ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩
  else Equiv.swap ⟨n - 4, by omega⟩ ⟨n - 2, by omega⟩ *
      Equiv.swap ⟨n - 3, by omega⟩ ⟨n - 1, by omega⟩

/-- Defining equation for `Equiv.Perm.doubleCosetRep`. -/
theorem doubleCosetRep_def (n : ℕ) (hn : 4 ≤ n) (i : Fin 7) :
    doubleCosetRep n hn i =
      if i.val = 0 then 1
      else if i.val = 1 then Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
      else if i.val = 2 then Equiv.swap ⟨n - 3, by omega⟩ ⟨n - 2, by omega⟩
      else if i.val = 3 then Equiv.swap ⟨n - 3, by omega⟩ ⟨n - 1, by omega⟩
      else if i.val = 4 then Equiv.swap ⟨n - 3, by omega⟩ ⟨n - 2, by omega⟩ *
          Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
      else if i.val = 5 then Equiv.swap ⟨n - 3, by omega⟩ ⟨n - 1, by omega⟩ *
          Equiv.swap ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩
      else Equiv.swap ⟨n - 4, by omega⟩ ⟨n - 2, by omega⟩ *
          Equiv.swap ⟨n - 3, by omega⟩ ⟨n - 1, by omega⟩ := (rfl)

@[simp] theorem doubleCosetRep_zero (n : ℕ) (hn : 4 ≤ n) : doubleCosetRep n hn 0 = 1 := (rfl)

@[simp] theorem doubleCosetRep_one (n : ℕ) (hn : 4 ≤ n) :
    doubleCosetRep n hn 1 = Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ := (rfl)

@[simp] theorem doubleCosetRep_two (n : ℕ) (hn : 4 ≤ n) :
    doubleCosetRep n hn 2 = Equiv.swap ⟨n - 3, by omega⟩ ⟨n - 2, by omega⟩ := (rfl)

@[simp] theorem doubleCosetRep_three (n : ℕ) (hn : 4 ≤ n) :
    doubleCosetRep n hn 3 = Equiv.swap ⟨n - 3, by omega⟩ ⟨n - 1, by omega⟩ := (rfl)

@[simp] theorem doubleCosetRep_four (n : ℕ) (hn : 4 ≤ n) :
    doubleCosetRep n hn 4 = Equiv.swap ⟨n - 3, by omega⟩ ⟨n - 2, by omega⟩ *
      Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ := (rfl)

@[simp] theorem doubleCosetRep_five (n : ℕ) (hn : 4 ≤ n) :
    doubleCosetRep n hn 5 = Equiv.swap ⟨n - 3, by omega⟩ ⟨n - 1, by omega⟩ *
      Equiv.swap ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ := (rfl)

@[simp] theorem doubleCosetRep_six (n : ℕ) (hn : 4 ≤ n) :
    doubleCosetRep n hn 6 = Equiv.swap ⟨n - 4, by omega⟩ ⟨n - 2, by omega⟩ *
      Equiv.swap ⟨n - 3, by omega⟩ ⟨n - 1, by omega⟩ := (rfl)

/-- Action of `doubleCosetRep n hn i` on `⟨n - 2, _⟩` for each `i : Fin 7`. -/
theorem doubleCosetRep_apply_sub_two (n : ℕ) (hn : 4 ≤ n) (i : Fin 7) :
    doubleCosetRep n hn i ⟨n - 2, by omega⟩ =
      match i with
      | ⟨0, _⟩ => ⟨n - 2, by omega⟩ | ⟨1, _⟩ => ⟨n - 1, by omega⟩
      | ⟨2, _⟩ => ⟨n - 3, by omega⟩ | ⟨3, _⟩ => ⟨n - 2, by omega⟩
      | ⟨4, _⟩ => ⟨n - 1, by omega⟩ | ⟨5, _⟩ => ⟨n - 3, by omega⟩
      | ⟨6, _⟩ => ⟨n - 4, by omega⟩ := by
  have hbc : (⟨n - 3, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := by simp [Fin.ext_iff]; omega
  have hbd : (⟨n - 3, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
  have hcd : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
  fin_cases i
  · simp
  · simp [Equiv.swap_apply_left]
  · simp [Equiv.swap_apply_right]
  · simp [Equiv.swap_apply_of_ne_of_ne hbc.symm hcd]
  · simp [Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbd.symm hcd.symm]
  · simp [Perm.mul_apply, Equiv.swap_apply_right]
  · simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hbc.symm hcd, Equiv.swap_apply_right]

/-- Action of `doubleCosetRep n hn i` on `⟨n - 1, _⟩` for each `i : Fin 7`. -/
theorem doubleCosetRep_apply_sub_one (n : ℕ) (hn : 4 ≤ n) (i : Fin 7) :
    doubleCosetRep n hn i ⟨n - 1, by omega⟩ =
      match i with
      | ⟨0, _⟩ => ⟨n - 1, by omega⟩ | ⟨1, _⟩ => ⟨n - 2, by omega⟩
      | ⟨2, _⟩ => ⟨n - 1, by omega⟩ | ⟨3, _⟩ => ⟨n - 3, by omega⟩
      | ⟨4, _⟩ => ⟨n - 3, by omega⟩ | ⟨5, _⟩ => ⟨n - 2, by omega⟩
      | ⟨6, _⟩ => ⟨n - 3, by omega⟩ := by
  have hab : (⟨n - 4, by omega⟩ : Fin n) ≠ ⟨n - 3, by omega⟩ := by simp [Fin.ext_iff]; omega
  have hbc : (⟨n - 3, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := by simp [Fin.ext_iff]; omega
  have hbd : (⟨n - 3, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
  have hcd : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
  fin_cases i
  · simp
  · simp [Equiv.swap_apply_right]
  · simp [Equiv.swap_apply_of_ne_of_ne hbd.symm hcd.symm]
  · simp [Equiv.swap_apply_right]
  · simp [Perm.mul_apply, Equiv.swap_apply_right]
  · simp [Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbc.symm hcd]
  · simp [Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab.symm hbc]

/-- Action of each of the seven double-coset representatives on `(⟨n - 2, _⟩, ⟨n - 1, _⟩)`. -/
theorem doubleCosetRep_pair (n : ℕ) (hn : 4 ≤ n) (i : Fin 7) :
    (doubleCosetRep n hn i ⟨n - 2, by omega⟩, doubleCosetRep n hn i ⟨n - 1, by omega⟩) =
      match i with
      | ⟨0, _⟩ => (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)
      | ⟨1, _⟩ => (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)
      | ⟨2, _⟩ => (⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩)
      | ⟨3, _⟩ => (⟨n - 2, by omega⟩, ⟨n - 3, by omega⟩)
      | ⟨4, _⟩ => (⟨n - 1, by omega⟩, ⟨n - 3, by omega⟩)
      | ⟨5, _⟩ => (⟨n - 3, by omega⟩, ⟨n - 2, by omega⟩)
      | ⟨6, _⟩ => (⟨n - 4, by omega⟩, ⟨n - 3, by omega⟩) := by
  rw [doubleCosetRep_apply_sub_two, doubleCosetRep_apply_sub_one]; fin_cases i <;> rfl

/-- The seventh representative `doubleCosetRep n hn 6` maps `⟨n - 4, _⟩` to `⟨n - 2, _⟩`. -/
theorem doubleCosetRep_six_apply_sub_four (n : ℕ) (hn : 4 ≤ n) :
    doubleCosetRep n hn 6 ⟨n - 4, by omega⟩ = ⟨n - 2, by omega⟩ := by
  have hab : (⟨n - 4, by omega⟩ : Fin n) ≠ ⟨n - 3, by omega⟩ := by simp [Fin.ext_iff]; omega
  have had : (⟨n - 4, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
  simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab had, Equiv.swap_apply_left]

/-- The seventh representative `doubleCosetRep n hn 6` maps `⟨n - 3, _⟩` to `⟨n - 1, _⟩`. -/
theorem doubleCosetRep_six_apply_sub_three (n : ℕ) (hn : 4 ≤ n) :
    doubleCosetRep n hn 6 ⟨n - 3, by omega⟩ = ⟨n - 1, by omega⟩ := by
  have had : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨n - 4, by omega⟩ := by simp [Fin.ext_iff]; omega
  have hcd : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := by simp [Fin.ext_iff]; omega
  simp [Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne had hcd]

/-- The seventh representative `doubleCosetRep n hn 6` maps `⟨n - 2, _⟩` to `⟨n - 4, _⟩`. -/
theorem doubleCosetRep_six_apply_sub_two (n : ℕ) (hn : 4 ≤ n) :
    doubleCosetRep n hn 6 ⟨n - 2, by omega⟩ = ⟨n - 4, by omega⟩ :=
  doubleCosetRep_apply_sub_two n hn 6

/-- The seventh representative `doubleCosetRep n hn 6` maps `⟨n - 1, _⟩` to `⟨n - 3, _⟩`. -/
theorem doubleCosetRep_six_apply_sub_one (n : ℕ) (hn : 4 ≤ n) :
    doubleCosetRep n hn 6 ⟨n - 1, by omega⟩ = ⟨n - 3, by omega⟩ :=
  doubleCosetRep_apply_sub_one n hn 6

/-- The seventh representative `doubleCosetRep n hn 6` fixes every index `k < n - 4`. -/
theorem doubleCosetRep_six_apply_lt (n : ℕ) (hn : 4 ≤ n) {k : ℕ} (hk : k < n - 4) :
    doubleCosetRep n hn 6 ⟨k, by omega⟩ = ⟨k, by omega⟩ := by
  have hk4 : (⟨k, by omega⟩ : Fin n) ≠ ⟨n - 4, by omega⟩ := by simp [Fin.ext_iff]; omega
  have hk3 : (⟨k, by omega⟩ : Fin n) ≠ ⟨n - 3, by omega⟩ := by simp [Fin.ext_iff]; omega
  have hk2 : (⟨k, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := by simp [Fin.ext_iff]; omega
  have hk1 : (⟨k, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
  simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hk3 hk1,
    Equiv.swap_apply_of_ne_of_ne hk4 hk2]

private theorem swap_mem_finTwoLastStabilizer {n : ℕ} (hn : 2 ≤ n) {x y : Fin n}
    (hx2 : x ≠ ⟨n - 2, by omega⟩) (hx1 : x ≠ ⟨n - 1, by omega⟩)
    (hy2 : y ≠ ⟨n - 2, by omega⟩) (hy1 : y ≠ ⟨n - 1, by omega⟩) :
    Equiv.swap x y ∈ finTwoLastStabilizer n :=
  (mem_finTwoLastStabilizer_iff_of_two_le hn).mpr
    ⟨Equiv.swap_apply_of_ne_of_ne hx2.symm hy2.symm,
     Equiv.swap_apply_of_ne_of_ne hx1.symm hy1.symm⟩

private def doubleCosetIndex (n : ℕ) (c d : Fin n) (σ : Perm (Fin n)) : Fin 7 :=
  if σ c = c ∧ σ d = d then 0
  else if σ c = d ∧ σ d = c then 1
  else if σ c ≠ c ∧ σ c ≠ d ∧ σ d = d then 2
  else if σ c = c ∧ σ d ≠ c ∧ σ d ≠ d then 3
  else if σ c = d ∧ σ d ≠ c ∧ σ d ≠ d then 4
  else if σ c ≠ c ∧ σ c ≠ d ∧ σ d = c then 5
  else 6

private theorem doubleCosetIndex_doubleCosetRep (n : ℕ) (hn : 4 ≤ n) (i : Fin 7) :
    doubleCosetIndex n ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ (doubleCosetRep n hn i) = i := by
  let a : Fin n := ⟨n - 4, by omega⟩; let b : Fin n := ⟨n - 3, by omega⟩
  let c : Fin n := ⟨n - 2, by omega⟩; let d : Fin n := ⟨n - 1, by omega⟩
  have ha2 : a ≠ c := by simp [a, c, Fin.ext_iff]; omega
  have ha1 : a ≠ d := by simp [a, d, Fin.ext_iff]; omega
  have hb2 : b ≠ c := by simp [b, c, Fin.ext_iff]; omega
  have hb1 : b ≠ d := by simp [b, d, Fin.ext_iff]; omega
  have hcd : c ≠ d := by simp [c, d, Fin.ext_iff]; omega
  dsimp only [doubleCosetIndex]
  rw [doubleCosetRep_apply_sub_two, doubleCosetRep_apply_sub_one]
  fin_cases i <;> simp [a, b, c, d, ha2, ha1, hb2, hb1, hcd, hcd.symm]

private theorem doubleCosetIndex_mul (n : ℕ) (hn : 4 ≤ n)
    (h₁ h₂ : finTwoLastStabilizer n) (r : Perm (Fin n)) :
    doubleCosetIndex n ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ (h₁.val * r * h₂.val) =
      doubleCosetIndex n ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ r := by
  set c : Fin n := ⟨n - 2, by omega⟩; set d : Fin n := ⟨n - 1, by omega⟩
  have h2c : h₂.val c = c := finTwoLastStabilizer_apply_sub_two (by omega) h₂.property
  have h2d : h₂.val d = d := finTwoLastStabilizer_apply_sub_one (by omega) h₂.property
  have h1c : h₁.val c = c := finTwoLastStabilizer_apply_sub_two (by omega) h₁.property
  have h1d : h₁.val d = d := finTwoLastStabilizer_apply_sub_one (by omega) h₁.property
  have hpc : (h₁.val * r * h₂.val) c = h₁.val (r c) := by simp [Perm.mul_apply, h2c]
  have hpd : (h₁.val * r * h₂.val) d = h₁.val (r d) := by simp [Perm.mul_apply, h2d]
  have eqc : ∀ x : Fin n, h₁.val x = c ↔ x = c := fun x ↦
    ⟨fun hx ↦ h₁.val.injective (hx.trans h1c.symm), fun hx ↦ hx ▸ h1c⟩
  have eqd : ∀ x : Fin n, h₁.val x = d ↔ x = d := fun x ↦
    ⟨fun hx ↦ h₁.val.injective (hx.trans h1d.symm), fun hx ↦ hx ▸ h1d⟩
  dsimp only [doubleCosetIndex]; simp only [hpc, hpd, ne_eq, eqc, eqd]

/-- **Double-coset decomposition of $S_n$ modulo $S_{n-2}$ ($n \ge 4$)**: every permutation
$\sigma \in S_n$ lies in a unique double coset
$\mathrm{finTwoLastStabilizer}(n) \cdot r_i \cdot \mathrm{finTwoLastStabilizer}(n)$ for
$i \in \mathrm{Fin}\, 7$. -/
theorem exists_unique_doubleCosetRep (n : ℕ) (hn : 4 ≤ n) (σ : Perm (Fin n)) :
    ∃! i : Fin 7, ∃ h₁ h₂ : finTwoLastStabilizer n,
      σ = h₁.val * doubleCosetRep n hn i * h₂.val := by
  let a : Fin n := ⟨n - 4, by omega⟩; let b : Fin n := ⟨n - 3, by omega⟩
  let c : Fin n := ⟨n - 2, by omega⟩; let d : Fin n := ⟨n - 1, by omega⟩
  have ha2 : a ≠ c := by simp [a, c, Fin.ext_iff]; omega
  have ha1 : a ≠ d := by simp [a, d, Fin.ext_iff]; omega
  have hb2 : b ≠ c := by simp [b, c, Fin.ext_iff]; omega
  have hb1 : b ≠ d := by simp [b, d, Fin.ext_iff]; omega
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]; omega
  have hcd : c ≠ d := by simp [c, d, Fin.ext_iff]; omega
  have finish : ∀ (i : Fin 7) (h₁ : finTwoLastStabilizer n),
      (h₁.val * doubleCosetRep n hn i) c = σ c → (h₁.val * doubleCosetRep n hn i) d = σ d →
      ∃ h₁' h₂' : finTwoLastStabilizer n, σ = h₁'.val * doubleCosetRep n hn i * h₂'.val := by
    intro i h₁ hfc hfd
    let h₂val : Perm (Fin n) := (h₁.val * doubleCosetRep n hn i)⁻¹ * σ
    have hh₂ : h₂val ∈ finTwoLastStabilizer n :=
      (mem_finTwoLastStabilizer_iff_of_two_le (by omega)).mpr
        ⟨by rw [Perm.mul_apply, ← hfc, Perm.inv_def, Equiv.symm_apply_apply],
         by rw [Perm.mul_apply, ← hfd, Perm.inv_def, Equiv.symm_apply_apply]⟩
    exact ⟨h₁, ⟨h₂val, hh₂⟩, by simp [h₂val, mul_assoc]⟩
  have hex : ∃ i : Fin 7, ∃ h₁ h₂ : finTwoLastStabilizer n,
      σ = h₁.val * doubleCosetRep n hn i * h₂.val := by
    set u := σ c; set v := σ d
    have huv : u ≠ v := fun h ↦ hcd (σ.injective h)
    by_cases huc : u = c
    · by_cases hvd : v = d
      · exact ⟨0, finish 0 1 (by simp [huc]) (by simp [hvd])⟩
      · have hvc : v ≠ c := fun h ↦ huv (huc.trans h.symm)
        refine ⟨3, finish 3
          ⟨Equiv.swap b v, swap_mem_finTwoLastStabilizer (by omega) hb2 hb1 hvc hvd⟩ ?_ ?_⟩
        · rw [Perm.mul_apply, doubleCosetRep_apply_sub_two]
          exact (Equiv.swap_apply_of_ne_of_ne hb2.symm fun h ↦ hvc h.symm).trans huc.symm
        · rw [Perm.mul_apply, doubleCosetRep_apply_sub_one]; exact Equiv.swap_apply_left b v
    · by_cases hud : u = d
      · by_cases hvc : v = c
        · refine ⟨1, finish 1 1 ?_ ?_⟩
          · rw [OneMemClass.coe_one, one_mul, doubleCosetRep_apply_sub_two]; exact hud.symm
          · rw [OneMemClass.coe_one, one_mul, doubleCosetRep_apply_sub_one]; exact hvc.symm
        · have hvd : v ≠ d := fun h ↦ huv (hud.trans h.symm)
          refine ⟨4, finish 4
            ⟨Equiv.swap b v, swap_mem_finTwoLastStabilizer (by omega) hb2 hb1 hvc hvd⟩ ?_ ?_⟩
          · rw [Perm.mul_apply, doubleCosetRep_apply_sub_two]
            exact (Equiv.swap_apply_of_ne_of_ne hb1.symm fun h ↦ hvd h.symm).trans hud.symm
          · rw [Perm.mul_apply, doubleCosetRep_apply_sub_one]; exact Equiv.swap_apply_left b v
      · by_cases hvd : v = d
        · refine ⟨2, finish 2
            ⟨Equiv.swap b u, swap_mem_finTwoLastStabilizer (by omega) hb2 hb1 huc hud⟩ ?_ ?_⟩
          · rw [Perm.mul_apply, doubleCosetRep_apply_sub_two]; exact Equiv.swap_apply_left b u
          · rw [Perm.mul_apply, doubleCosetRep_apply_sub_one]
            exact (Equiv.swap_apply_of_ne_of_ne hb1.symm fun h ↦ hud h.symm).trans hvd.symm
        · by_cases hvc : v = c
          · refine ⟨5, finish 5
              ⟨Equiv.swap b u, swap_mem_finTwoLastStabilizer (by omega) hb2 hb1 huc hud⟩ ?_ ?_⟩
            · rw [Perm.mul_apply, doubleCosetRep_apply_sub_two]; exact Equiv.swap_apply_left b u
            · rw [Perm.mul_apply, doubleCosetRep_apply_sub_one]
              exact (Equiv.swap_apply_of_ne_of_ne hb2.symm fun h ↦ huc h.symm).trans hvc.symm
          · let τ₁ := Equiv.swap a u
            have hτ₁ : τ₁ ∈ finTwoLastStabilizer n :=
              swap_mem_finTwoLastStabilizer (by omega) ha2 ha1 huc hud
            have hτ₁b2 : τ₁ b ≠ c := fun h ↦ hb2 (τ₁.injective
              (h.trans (finTwoLastStabilizer_apply_sub_two (by omega) hτ₁).symm))
            have hτ₁b1 : τ₁ b ≠ d := fun h ↦ hb1 (τ₁.injective
              (h.trans (finTwoLastStabilizer_apply_sub_one (by omega) hτ₁).symm))
            let τ₂ := Equiv.swap (τ₁ b) v
            have hτ₂ : τ₂ ∈ finTwoLastStabilizer n :=
              swap_mem_finTwoLastStabilizer (by omega) hτ₁b2 hτ₁b1 hvc hvd
            have h1a : τ₁ a = u := Equiv.swap_apply_left a u
            have hne_bu : τ₁ b ≠ u := fun h ↦ hab.symm (τ₁.injective (h.trans h1a.symm))
            refine ⟨6, finish 6 ⟨τ₂ * τ₁, (finTwoLastStabilizer n).mul_mem hτ₂ hτ₁⟩ ?_ ?_⟩
            · rw [Perm.mul_apply, doubleCosetRep_apply_sub_two]; change τ₂ (τ₁ a) = u; rw [h1a]
              exact Equiv.swap_apply_of_ne_of_ne hne_bu.symm huv
            · rw [Perm.mul_apply, doubleCosetRep_apply_sub_one]; change τ₂ (τ₁ b) = v
              exact Equiv.swap_apply_left (τ₁ b) v
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, fun j ⟨h₁', h₂', hj⟩ ↦ ?_⟩
  obtain ⟨h₁, h₂, hi_eq⟩ := hi
  calc j = doubleCosetIndex n _ _ (doubleCosetRep n hn j) :=
        (doubleCosetIndex_doubleCosetRep n hn j).symm
    _ = doubleCosetIndex n _ _ (h₁'.val * doubleCosetRep n hn j * h₂'.val) :=
        (doubleCosetIndex_mul n hn h₁' h₂' (doubleCosetRep n hn j)).symm
    _ = doubleCosetIndex n _ _ σ := by rw [← hj]
    _ = doubleCosetIndex n _ _ (h₁.val * doubleCosetRep n hn i * h₂.val) := by rw [hi_eq]
    _ = doubleCosetIndex n _ _ (doubleCosetRep n hn i) :=
        doubleCosetIndex_mul n hn h₁ h₂ (doubleCosetRep n hn i)
    _ = i := doubleCosetIndex_doubleCosetRep n hn i

/-! ### Part 4: Contiguous-Cycle Horner Coset Transversals -/

/-- Contiguous-cycle coset representative $\gamma_{m, a} \in S_{m+1}$ sending `Fin.last m` to `a`,
defined recursively from the top down by $\gamma_{m, m} = 1$ and
$\gamma_{m, a} = (a\;\; a+1)\,\gamma_{m, a+1}$ for $a < m$. -/
def lastCycleTransversal (m : ℕ) (a : Fin (m + 1)) : Perm (Fin (m + 1)) :=
  Fin.reverseInduction (motive := fun _ ↦ Perm (Fin (m + 1)))
    1 (fun i γ ↦ Equiv.swap i.castSucc i.succ * γ) a

/-- Defining equation for `Equiv.Perm.lastCycleTransversal`. -/
theorem lastCycleTransversal_def (m : ℕ) (a : Fin (m + 1)) :
    lastCycleTransversal m a =
      Fin.reverseInduction (motive := fun _ ↦ Perm (Fin (m + 1)))
        1 (fun i γ ↦ Equiv.swap i.castSucc i.succ * γ) a := (rfl)

/-- Base case: `lastCycleTransversal m (Fin.last m) = 1`. -/
@[simp, grind =]
theorem lastCycleTransversal_last (m : ℕ) :
    lastCycleTransversal m (Fin.last m) = 1 := Fin.reverseInduction_last

/-- Top-down adjacent-transposition recurrence for `lastCycleTransversal`. -/
@[simp, grind =]
theorem lastCycleTransversal_castSucc (m : ℕ) (a : Fin m) :
    lastCycleTransversal m a.castSucc =
      Equiv.swap a.castSucc a.succ * lastCycleTransversal m a.succ :=
  Fin.reverseInduction_castSucc a

/-- For every `a : Fin (m + 1)`, `lastCycleTransversal m a` maps `Fin.last m` to `a`. -/
@[simp, grind =]
theorem lastCycleTransversal_apply_last (m : ℕ) (a : Fin (m + 1)) :
    lastCycleTransversal m a (Fin.last m) = a := by
  induction a using Fin.reverseInduction with
  | last => simp
  | cast i ih => rw [lastCycleTransversal_castSucc, Perm.mul_apply, ih, Equiv.swap_apply_right]

/-- On `j.castSucc` (`j : Fin m`), `lastCycleTransversal m a` acts as `a.succAbove j`. -/
@[simp, grind =]
theorem lastCycleTransversal_apply_castSucc (m : ℕ) (a : Fin (m + 1)) (j : Fin m) :
    lastCycleTransversal m a j.castSucc = a.succAbove j := by
  induction a using Fin.reverseInduction with
  | last => simp [Fin.succAbove_last]
  | cast i ih =>
    rw [lastCycleTransversal_castSucc, Perm.mul_apply, ih]
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · have h2 : j.castSucc < i.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
      have h1 : j.castSucc < i.succ := lt_trans h2 Fin.castSucc_lt_succ
      rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2,
        Equiv.swap_apply_of_ne_of_ne (ne_of_lt h2) (ne_of_lt h1)]
    · have h1 : j.castSucc < j.succ := Fin.castSucc_lt_succ
      rw [Fin.succAbove_of_castSucc_lt _ _ h1,
        Fin.succAbove_of_le_castSucc _ _ (le_refl _), Equiv.swap_apply_left]
    · have h1 : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
      have h2 : i.castSucc ≤ j.castSucc := le_of_lt (Fin.castSucc_lt_castSucc_iff.mpr hgt)
      have hne1 : j.succ ≠ i.castSucc := ne_of_gt (lt_of_le_of_lt h2 Fin.castSucc_lt_succ)
      have hne2 : j.succ ≠ i.succ := ne_of_gt (Fin.succ_lt_succ_iff.mpr hgt)
      rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2,
        Equiv.swap_apply_of_ne_of_ne hne1 hne2]

/-- Single-step left-coset bijection `Fin (m + 1) ≃ (Perm (Fin (m + 1)) ⧸ finLastStabilizer m)`
induced by `lastCycleTransversal m`. -/
def lastCycleCosetEquiv (m : ℕ) :
    Fin (m + 1) ≃ (Perm (Fin (m + 1)) ⧸ finLastStabilizer m) where
  toFun a := (lastCycleTransversal m a : Perm (Fin (m + 1)) ⧸ finLastStabilizer m)
  invFun := Quotient.lift (fun σ : Perm (Fin (m + 1)) ↦ σ (Fin.last m)) fun σ₁ σ₂ h ↦ by
    have hfix := mem_finLastStabilizer_iff.mp (QuotientGroup.leftRel_apply.mp h)
    rw [Perm.mul_apply, Perm.inv_eq_iff_eq] at hfix; exact hfix.symm
  left_inv a := lastCycleTransversal_apply_last m a
  right_inv q := by
    obtain ⟨σ, rfl⟩ := Quotient.exists_rep q; apply QuotientGroup.eq.mpr
    rw [mem_finLastStabilizer_iff, Perm.mul_apply, Perm.inv_eq_iff_eq]
    exact (lastCycleTransversal_apply_last m (σ (Fin.last m))).symm

@[simp, grind =]
theorem lastCycleCosetEquiv_apply (m : ℕ) (a : Fin (m + 1)) :
    lastCycleCosetEquiv m a =
      (lastCycleTransversal m a : Perm (Fin (m + 1)) ⧸ finLastStabilizer m) := (rfl)

/-- Single-step coset product factorization `Fin (m + 1) × Perm (Fin m) ≃ Perm (Fin (m + 1))`
sending `(a, τ)` to `lastCycleTransversal m a * finCastSuccHom m τ`. -/
def lastCycleMulEquiv (m : ℕ) : Fin (m + 1) × Perm (Fin m) ≃ Perm (Fin (m + 1)) where
  toFun p := lastCycleTransversal m p.1 * finCastSuccHom m p.2
  invFun σ :=
    (σ (Fin.last m),
      (finCastSuccRangeEquiv m).symm
        ⟨(lastCycleTransversal m (σ (Fin.last m)))⁻¹ * σ,
          mem_finLastStabilizer_iff.mpr <| by
            rw [Perm.mul_apply, Perm.inv_eq_iff_eq, lastCycleTransversal_apply_last]⟩)
  left_inv := fun ⟨a, τ⟩ ↦ by
    have ha : (lastCycleTransversal m a * finCastSuccHom m τ) (Fin.last m) = a := by simp
    refine Prod.ext ha ((finCastSuccRangeEquiv m).injective ?_)
    ext x; simp [ha]
  right_inv σ := by
    dsimp only; rw [finCastSuccHom_finCastSuccRangeEquiv_symm, mul_inv_cancel_left]

@[simp, grind =]
theorem lastCycleMulEquiv_apply (m : ℕ) (a : Fin (m + 1)) (τ : Perm (Fin m)) :
    lastCycleMulEquiv m (a, τ) = lastCycleTransversal m a * finCastSuccHom m τ := (rfl)

/-- Two-step contiguous-cycle coset representative
$\gamma_{m+1, a} \cdot \iota_{m+1}(\gamma_{m, b}) \in S_{m+2}$ for
$S_{m+2} / \mathrm{finTwoLastStabilizer}(m + 2)$. -/
def twoStepCosetRep (m : ℕ) (a : Fin (m + 2)) (b : Fin (m + 1)) : Perm (Fin (m + 2)) :=
  lastCycleTransversal (m + 1) a * finCastSuccHom (m + 1) (lastCycleTransversal m b)

/-- Defining equation for `Equiv.Perm.twoStepCosetRep`. -/
theorem twoStepCosetRep_def (m : ℕ) (a : Fin (m + 2)) (b : Fin (m + 1)) :
    twoStepCosetRep m a b =
      lastCycleTransversal (m + 1) a * finCastSuccHom (m + 1) (lastCycleTransversal m b) := (rfl)

/-- `twoStepCosetRep m a b` maps `Fin.last (m + 1)` to `a`. -/
@[simp, grind =]
theorem twoStepCosetRep_apply_last (m : ℕ) (a : Fin (m + 2)) (b : Fin (m + 1)) :
    twoStepCosetRep m a b (Fin.last (m + 1)) = a := by
  rw [twoStepCosetRep_def, Perm.mul_apply, finCastSuccHom_apply_last,
    lastCycleTransversal_apply_last]

/-- `twoStepCosetRep m a b` maps `(Fin.last m).castSucc` to
`lastCycleTransversal (m + 1) a b.castSucc`. -/
theorem twoStepCosetRep_apply_castSucc_last (m : ℕ) (a : Fin (m + 2)) (b : Fin (m + 1)) :
    twoStepCosetRep m a b (Fin.last m).castSucc = lastCycleTransversal (m + 1) a b.castSucc := by
  rw [twoStepCosetRep_def, Perm.mul_apply, finCastSuccHom_apply_castSucc,
    lastCycleTransversal_apply_last]

/-- `twoStepCosetRep m a b` maps `(Fin.last m).castSucc` to `a.succAbove b`. -/
theorem twoStepCosetRep_apply_succAbove (m : ℕ) (a : Fin (m + 2)) (b : Fin (m + 1)) :
    twoStepCosetRep m a b (Fin.last m).castSucc = a.succAbove b := by
  rw [twoStepCosetRep_apply_castSucc_last, lastCycleTransversal_apply_castSucc]

/-- Two-step coset product factorization
`(Fin (m + 2) × Fin (m + 1)) × Perm (Fin m) ≃ Perm (Fin (m + 2))` sending `((a, b), τ)` to
`twoStepCosetRep m a b * finCastSuccHom (m + 1) (finCastSuccHom m τ)`. -/
def twoStepMulEquiv (m : ℕ) :
    (Fin (m + 2) × Fin (m + 1)) × Perm (Fin m) ≃ Perm (Fin (m + 2)) where
  toFun p := twoStepCosetRep m p.1.1 p.1.2 * finCastSuccHom (m + 1) (finCastSuccHom m p.2)
  invFun σ :=
    let q := (lastCycleMulEquiv (m + 1)).symm σ
    let r := (lastCycleMulEquiv m).symm q.2
    ((q.1, r.1), r.2)
  left_inv := fun ⟨⟨a, b⟩, τ⟩ ↦ by
    have hmul : twoStepCosetRep m a b * finCastSuccHom (m + 1) (finCastSuccHom m τ) =
        lastCycleMulEquiv (m + 1) (a, lastCycleMulEquiv m (b, τ)) := by
      rw [twoStepCosetRep_def, mul_assoc, ← map_mul, ← lastCycleMulEquiv_apply,
        ← lastCycleMulEquiv_apply]
    dsimp only; rw [hmul, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  right_inv σ := by
    set q := (lastCycleMulEquiv (m + 1)).symm σ
    set r := (lastCycleMulEquiv m).symm q.2
    calc twoStepCosetRep m q.1 r.1 * finCastSuccHom (m + 1) (finCastSuccHom m r.2)
        = lastCycleMulEquiv (m + 1) (q.1, lastCycleMulEquiv m r) := by
          rw [twoStepCosetRep_def, mul_assoc, ← map_mul, ← lastCycleMulEquiv_apply,
            ← lastCycleMulEquiv_apply]
      _ = lastCycleMulEquiv (m + 1) q := by rw [Equiv.apply_symm_apply]
      _ = σ := Equiv.apply_symm_apply _ σ

@[simp, grind =]
theorem twoStepMulEquiv_apply (m : ℕ) (a : Fin (m + 2)) (b : Fin (m + 1)) (τ : Perm (Fin m)) :
    twoStepMulEquiv m ((a, b), τ) =
      twoStepCosetRep m a b * finCastSuccHom (m + 1) (finCastSuccHom m τ) := (rfl)

private theorem twoStepMulEquiv_symm_pair (m : ℕ) (σ : Perm (Fin (m + 2))) :
    σ (Fin.last (m + 1)) = ((twoStepMulEquiv m).symm σ).1.1 ∧
      σ (Fin.last m).castSucc =
        ((twoStepMulEquiv m).symm σ).1.1.succAbove ((twoStepMulEquiv m).symm σ).1.2 := by
  obtain ⟨⟨a, b⟩, τ⟩ := (twoStepMulEquiv m).surjective σ
  subst σ; rw [Equiv.symm_apply_apply, twoStepMulEquiv_apply]
  exact ⟨by rw [Perm.mul_apply, finCastSuccHom_apply_last, twoStepCosetRep_apply_last],
    by rw [Perm.mul_apply, finCastSuccHom_apply_castSucc, finCastSuccHom_apply_last,
      twoStepCosetRep_apply_succAbove]⟩

/-- Two-step left-coset bijection
`Fin (m + 2) × Fin (m + 1) ≃ (Perm (Fin (m + 2)) ⧸ finTwoLastStabilizer (m + 2))` sending
`(a, b)` to `⟦twoStepCosetRep m a b⟧`. -/
def twoStepCosetEquiv (m : ℕ) :
    Fin (m + 2) × Fin (m + 1) ≃ (Perm (Fin (m + 2)) ⧸ finTwoLastStabilizer (m + 2)) where
  toFun p := (twoStepCosetRep m p.1 p.2 : Perm (Fin (m + 2)) ⧸ finTwoLastStabilizer (m + 2))
  invFun := Quotient.lift (fun σ : Perm (Fin (m + 2)) ↦ ((twoStepMulEquiv m).symm σ).1)
    fun σ₁ σ₂ h ↦ by
      obtain ⟨h2, h1⟩ := mem_finTwoLastStabilizer_succ_succ_iff.mp
        (QuotientGroup.leftRel_apply.mp h)
      rw [Perm.mul_apply, Perm.inv_eq_iff_eq] at h2 h1
      set p₁ := ((twoStepMulEquiv m).symm σ₁).1
      set p₂ := ((twoStepMulEquiv m).symm σ₂).1
      obtain ⟨ha₁, hb₁⟩ := twoStepMulEquiv_symm_pair m σ₁
      obtain ⟨ha₂, hb₂⟩ := twoStepMulEquiv_symm_pair m σ₂
      have ha : p₁.1 = p₂.1 := ha₁.symm.trans (h1.symm.trans ha₂)
      refine Prod.ext ha ((Fin.succAbove_inj (p := p₂.1)).mp ?_)
      exact (congrArg (Fin.succAbove · p₁.2) ha.symm).trans (hb₁.symm.trans (h2.symm.trans hb₂))
  left_inv := fun ⟨a, b⟩ ↦ by
    dsimp only [Quotient.lift_mk]
    have h1 : twoStepCosetRep m a b = twoStepMulEquiv m ((a, b), 1) := by simp
    rw [h1, Equiv.symm_apply_apply]
  right_inv q := by
    obtain ⟨σ, rfl⟩ := Quotient.exists_rep q; apply QuotientGroup.eq.mpr
    dsimp only [Quotient.lift_mk]
    set p := (twoStepMulEquiv m).symm σ
    have hσ : σ = twoStepCosetRep m p.1.1 p.1.2 * finCastSuccHom (m + 1) (finCastSuccHom m p.2) :=
      (Equiv.apply_symm_apply (twoStepMulEquiv m) σ).symm
    rw [hσ, inv_mul_cancel_left]
    exact finCastSuccHom_finCastSuccHom_mem_finTwoLastStabilizer m p.2

@[simp, grind =]
theorem twoStepCosetEquiv_apply (m : ℕ) (p : Fin (m + 2) × Fin (m + 1)) :
    twoStepCosetEquiv m p =
      (twoStepCosetRep m p.1 p.2 : Perm (Fin (m + 2)) ⧸ finTwoLastStabilizer (m + 2)) := (rfl)

end Equiv.Perm
