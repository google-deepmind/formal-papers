module

public import PaperLib.InformationTheory.Coding.ExtendedReedSolomon

import PaperLib.InformationTheory.Coding.PlotkinGriesmer
import Mathlib.Algebra.Field.ULift
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Nonlinear MDS Codes, MDS Conjectures, and Bush–Plotkin Length Bounds

This module develops the foundational theory of nonlinear Maximum Distance Separable (MDS) codes,
their Singleton and information-set characterizations, Segre's linear and nonlinear MDS conjectures,
and unconditional length bounds at `k = 2` and `k = q`:

1. **Existence of linear MDS codes up to length `q + 1`**
   (`CodingTheory.exists_isMDS_of_le_card_add_one`): using singly-extended Reed–Solomon codes on
   `Option F`, constructs an `[m, k, m - k + 1]_q` MDS linear code for all `1 ≤ k ≤ m ≤ q + 1`.
2. **Nonlinear MDS codes** (`CodingTheory.IsNonlinearMDS`): subsets `C ⊆ ι → α` of length
   `Fintype.card ι ≥ k` whose coordinate restriction `C → (s → α)` is bijective for every
   `k`-element subset `s ⊆ ι`, together with cardinality `|α|^k`, coordinate/alphabet transport
   invariance, three-way `List.TFAE` equivalence with the Singleton distance bound, and exact
   agreement `TauCeti.IsMDS.isNonlinearMDS` / `CodingTheory.isNonlinearMDS_coe_iff` with
   `TauCeti.IsMDS` on linear codes.
3. **Conjectured maximum MDS lengths and Segre's MDS conjectures**
   (`CodingTheory.linearMDSConjectureMaxLength`, `CodingTheory.mdsConjectureMaxLength`,
   `CodingTheory.NonlinearMDSConjectureAt`, `CodingTheory.NonlinearMDSConjecture`,
   `CodingTheory.LinearMDSConjecture`): canonical open-conjecture `Prop` definitions, universe
   polymorphism equivalences (`nonlinearMDSConjecture_iff_forall`,
   `linearMDSConjecture_iff_forall`), and `NonlinearMDSConjecture.linearMDSConjecture`.
4. **Unconditional Bush–Plotkin `k = 2` and dual `k = q` theorems plus boundary sharpness**:
   proves `CodingTheory.nonlinearMDSConjectureAt_two` (`n ≤ q + 1` for `k = 2` and all `q ≥ 2`,
   including `q = 6`), `TauCeti.IsMDS.card_le_card_add_one_of_finrank_eq_card` (`n ≤ q + 1` for
   linear `[n, q]_q` MDS codes via puncturing and Euclidean duality), and boundary failures at
   `k = 1` and `k ≥ q + 2`.

## Main declarations

* `CodingTheory.exists_isMDS_of_le_card_add_one`: existence of `[m, k, m - k + 1]_q` linear MDS
  codes over any finite field `F` for `1 ≤ k ≤ m ≤ Fintype.card F + 1`.
* `CodingTheory.IsNonlinearMDS`, `CodingTheory.isNonlinearMDS_def`,
  `CodingTheory.IsNonlinearMDS.le_card`, `CodingTheory.IsNonlinearMDS.bijective_restrict`,
  `CodingTheory.IsNonlinearMDS.natCard_eq`, `CodingTheory.IsNonlinearMDS.image_arrowCongr`,
  `CodingTheory.isNonlinearMDS_image_arrowCongr_iff`,
  `CodingTheory.isNonlinearMDS_image_coordEquiv_iff`,
  `CodingTheory.isNonlinearMDS_image_alphabetEquiv_iff`,
  `CodingTheory.isNonlinearMDS_iff_card_and_le_hammingMinDist`,
  `CodingTheory.isNonlinearMDS_iff_card_and_hammingMinDist_eq`,
  `CodingTheory.isNonlinearMDS_tfae`, `TauCeti.IsMDS.isNonlinearMDS`,
  `CodingTheory.isNonlinearMDS_coe_iff`, `CodingTheory.isMDS_iff_isNonlinearMDS`: nonlinear MDS
  codes, Singleton characterizations, transport invariance, and linear-code bridge.
* `CodingTheory.linearMDSConjectureMaxLength`, `CodingTheory.mdsConjectureMaxLength`,
  `CodingTheory.mdsConjectureMaxLength_le_linearMDSConjectureMaxLength`,
  `CodingTheory.linearMDSConjectureMaxLength_eq_mdsConjectureMaxLength`,
  `CodingTheory.NonlinearMDSConjectureAt`, `CodingTheory.NonlinearMDSConjecture`,
  `CodingTheory.LinearMDSConjecture`,
  `CodingTheory.NonlinearMDSConjectureAt.card_le_of_isNonlinearMDS`,
  `CodingTheory.NonlinearMDSConjecture.card_le_of_isNonlinearMDS`,
  `CodingTheory.nonlinearMDSConjecture_iff_forall`,
  `CodingTheory.LinearMDSConjecture.card_le_of_isMDS`,
  `CodingTheory.linearMDSConjecture_iff_forall`,
  `CodingTheory.NonlinearMDSConjecture.linearMDSConjecture`: conjectured maximum lengths and
  canonical linear and nonlinear MDS conjectures.
* `CodingTheory.card_le_card_add_one_of_natCard_eq_sq`,
  `CodingTheory.nonlinearMDSConjectureAt_two`,
  `TauCeti.IsMDS.card_le_card_add_one_of_finrank_eq_two`, `TauCeti.IsMDS.puncture`,
  `TauCeti.IsMDS.card_le_card_add_one_of_finrank_eq_card`,
  `CodingTheory.not_nonlinearMDSConjectureAt_one`,
  `CodingTheory.exists_isMDS_repetitionCode_gt_maxLength`,
  `CodingTheory.isMDS_singleParityCheckCode_fin_succ`,
  `CodingTheory.not_nonlinearMDSConjectureAt_of_add_two_le`: unconditional Bush–Plotkin `k = 2`
  and linear `k = q` theorems, plus sharpness witnesses at `k = 1` and `k ≥ q + 1`.

## References

* Mira Gonen, Michael Langberg, Alex Sprintson, *Minimizing the alphabet size in codes with
  restricted error sets*, arXiv:2102.02608 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open TauCeti

namespace CodingTheory

/-! ### 1. Existence of linear MDS codes up to length `q + 1` -/

section LinearMDSExistence

variable {F : Type*} [Field F] [Fintype F]

/-- **Existence of MDS linear codes up to length `q + 1`**: over any finite field `F`, for every
finite coordinate set `J` and every `1 ≤ k ≤ Fintype.card J ≤ Fintype.card F + 1`, there exists an
MDS linear code `C : LinearCode F J` of dimension `k` and minimum Hamming distance
`Fintype.card J - k + 1`. -/
theorem exists_isMDS_of_le_card_add_one [DecidableEq F] {J : Type*} [Fintype J]
    {k : ℕ} (hk1 : 1 ≤ k) (hkJ : k ≤ Fintype.card J) (hJF : Fintype.card J ≤ Fintype.card F + 1) :
    ∃ C : LinearCode F J,
      IsMDS C ∧ Module.finrank F C = k ∧
        (C : Set (J → F)).hammingMinDist = Fintype.card J - k + 1 := by
  by_cases hle : Fintype.card J ≤ Fintype.card F
  · obtain ⟨β⟩ := Function.Embedding.nonempty_of_card_le hle
    exact ⟨reedSolomonCode β k, isMDS_reedSolomonCode β.injective hk1 hkJ,
      finrank_reedSolomonCode β.injective hkJ,
      hammingMinDist_reedSolomonCode β.injective hk1 hkJ⟩
  · have hkF : k ≤ Fintype.card F + 1 := hkJ.trans hJF
    have hcard : Fintype.card J = Fintype.card (Option F) := by
      rw [Fintype.card_option]
      omega
    let e : J ≃ Option F := Fintype.equivOfCardEq hcard
    refine ⟨reindex (extendedReedSolomonCode (id : F → F) k) e, ?_, ?_, ?_⟩
    · rw [isMDS_reindex_iff]
      exact isMDS_extendedReedSolomonCode Function.injective_id hk1 hkF
    · rw [finrank_reindex, finrank_extendedReedSolomonCode Function.injective_id hkF]
    · rw [hammingMinDist_reindex,
        hammingMinDist_extendedReedSolomonCode Function.injective_id hk1 hkF, Fintype.card_option]
      omega

end LinearMDSExistence

/-! ### 2. Nonlinear MDS codes, equivalences, and transport invariance -/

section NonlinearMDS

/-- A code `C ⊆ ι → α` on a finite coordinate set `ι` over an alphabet `α` is a **nonlinear
`(|ι|, k)` MDS code** (`IsNonlinearMDS k C`) if `k ≤ Fintype.card ι` and coordinate restriction
`C → (s → α)` is bijective for every `k`-element coordinate subset `s ⊆ ι`. -/
def IsNonlinearMDS {ι α : Type*} [Fintype ι] (k : ℕ) (C : Set (ι → α)) : Prop :=
  k ≤ Fintype.card ι ∧ ∀ s : Set ι, s.ncard = k →
      Function.Bijective (fun (x : C) (i : s) ↦ x.val i.val)

/-- Defining conjunction for `IsNonlinearMDS`. -/
theorem isNonlinearMDS_def {ι α : Type*} [Fintype ι] (k : ℕ) (C : Set (ι → α)) :
    IsNonlinearMDS k C ↔
      k ≤ Fintype.card ι ∧
        ∀ s : Set ι, s.ncard = k → Function.Bijective (fun (x : C) (i : s) ↦ x.val i.val) :=
  Iff.rfl

/-- Parameter bound `k ≤ Fintype.card ι` for a nonlinear MDS code. -/
theorem IsNonlinearMDS.le_card {ι α : Type*} [Fintype ι] {k : ℕ} {C : Set (ι → α)}
    (h : IsNonlinearMDS k C) : k ≤ Fintype.card ι := h.1

/-- Coordinate-restriction bijectivity on any `k`-element subset for a nonlinear MDS code. -/
theorem IsNonlinearMDS.bijective_restrict {ι α : Type*} [Fintype ι]
    {k : ℕ} {C : Set (ι → α)} (h : IsNonlinearMDS k C) {s : Set ι} (hs : s.ncard = k) :
    Function.Bijective (fun (x : C) (i : s) ↦ x.val i.val) :=
  h.2 s hs

/-- Every nonlinear `(|ι|, k)` MDS code over `α` has exact cardinality `Fintype.card α ^ k`. -/
theorem IsNonlinearMDS.natCard_eq {ι α : Type*} [Fintype ι] [Fintype α] {k : ℕ} {C : Set (ι → α)}
    (h : IsNonlinearMDS k C) : Nat.card C = Fintype.card α ^ k := by
  have hk_univ : k ≤ (Set.univ : Set ι).ncard := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    exact h.le_card
  obtain ⟨s, -, hs⟩ := Set.exists_subset_card_eq hk_univ
  classical
  let _ := Fintype.ofFinite s
  calc Nat.card C
      = Nat.card (s → α) := Nat.card_congr (Equiv.ofBijective _ (h.bijective_restrict hs))
    _ = Fintype.card α ^ Fintype.card s := by rw [Nat.card_eq_fintype_card, Fintype.card_fun]
    _ = Fintype.card α ^ k := by rw [Set.fintypeCard_eq_ncard, hs]

/-- Forward transport of `IsNonlinearMDS` along `e : ι ≃ κ` and `σ : α ≃ β`. -/
theorem IsNonlinearMDS.image_arrowCongr {ι κ α β : Type*}
    [Fintype ι] [Fintype κ]
    {k : ℕ} {C : Set (ι → α)} (h : IsNonlinearMDS k C) (e : ι ≃ κ) (σ : α ≃ β) :
    IsNonlinearMDS k (Equiv.arrowCongr e σ '' C) := by
  let φ : (ι → α) ≃ (κ → β) := Equiv.arrowCongr e σ
  refine ⟨by rw [← Fintype.card_congr e]; exact h.le_card, fun t ht ↦ ?_⟩
  let s : Set ι := e ⁻¹' t
  let es : s ≃ t :=
    { toFun := fun i ↦ ⟨e i.val, i.property⟩
      invFun := fun j ↦ ⟨e.symm j.val, by simp [s, j.property]⟩
      left_inv := fun i ↦ Subtype.ext (e.symm_apply_apply i.val)
      right_inv := fun j ↦ Subtype.ext (e.apply_symm_apply j.val) }
  have hs : s.ncard = k := ht ▸ Nat.card_congr es
  let eC : C ≃ (φ '' C) := Equiv.Set.image φ C φ.injective
  let eSub : (s → α) ≃ (t → β) := Equiv.arrowCongr es σ
  have hcomp : (fun (y : φ '' C) (j : t) ↦ y.val j.val) =
      (eSub ∘ (fun (x : C) (i : s) ↦ x.val i.val) ∘ eC.symm) := by
    ext ⟨yv, x, hx, rfl⟩ j
    have heC : eC.symm ⟨φ x, ⟨x, hx, rfl⟩⟩ = ⟨x, hx⟩ := eC.symm_apply_eq.mpr rfl
    simp [Function.comp_apply, heC, φ, eSub, es, Equiv.arrowCongr_apply]
  rw [hcomp]
  exact eSub.bijective.comp ((h.bijective_restrict hs).comp eC.symm.bijective)

/-- Equivalence invariance of `IsNonlinearMDS` under `Equiv.arrowCongr e σ`. -/
@[simp]
theorem isNonlinearMDS_image_arrowCongr_iff {ι κ α β : Type*}
    [Fintype ι] [Fintype κ]
    {k : ℕ} {C : Set (ι → α)} (e : ι ≃ κ) (σ : α ≃ β) :
    IsNonlinearMDS k (Equiv.arrowCongr e σ '' C) ↔ IsNonlinearMDS k C := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_arrowCongr e σ⟩
  have h' := h.image_arrowCongr e.symm σ.symm
  have hfun : (fun x ↦ (e.symm.arrowCongr σ.symm) ((e.arrowCongr σ) x)) = id := by
    ext x i; simp [Equiv.arrowCongr_apply]
  rwa [Set.image_image, hfun, Set.image_id] at h'

/-- Coordinate-relabelling invariance of `IsNonlinearMDS` along `e : κ ≃ ι`. -/
@[simp]
theorem isNonlinearMDS_image_coordEquiv_iff {ι κ α : Type*}
    [Fintype ι] [Fintype κ]
    {k : ℕ} {C : Set (ι → α)} (e : κ ≃ ι) :
    IsNonlinearMDS k ((fun (x : ι → α) (j : κ) ↦ x (e j)) '' C) ↔ IsNonlinearMDS k C := by
  have heq : (fun (x : ι → α) (j : κ) ↦ x (e j)) = Equiv.arrowCongr e.symm (Equiv.refl α) := by
    ext x j; simp [Equiv.arrowCongr_apply]
  rw [heq, isNonlinearMDS_image_arrowCongr_iff]

/-- Alphabet-bijection invariance of `IsNonlinearMDS` along `σ : α ≃ β`. -/
@[simp]
theorem isNonlinearMDS_image_alphabetEquiv_iff {ι α β : Type*}
    [Fintype ι]
    {k : ℕ} {C : Set (ι → α)} (σ : α ≃ β) :
    IsNonlinearMDS k ((fun (x : ι → α) (i : ι) ↦ σ (x i)) '' C) ↔ IsNonlinearMDS k C := by
  have heq : (fun (x : ι → α) (i : ι) ↦ σ (x i)) = Equiv.arrowCongr (Equiv.refl ι) σ := by
    ext x i; simp [Equiv.arrowCongr_apply]
  rw [heq, isNonlinearMDS_image_arrowCongr_iff]

/-- **Singleton-equality characterization of nonlinear MDS codes**: for `2 ≤ Fintype.card α` and
`1 ≤ k`, `IsNonlinearMDS k C` holds if and only if `Nat.card C = Fintype.card α ^ k` and
`Fintype.card ι - k + 1 ≤ C.hammingMinDist`. -/
theorem isNonlinearMDS_iff_card_and_le_hammingMinDist
    {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (hq : 2 ≤ Fintype.card α) {k : ℕ} (hk : 1 ≤ k) {C : Set (ι → α)} :
    IsNonlinearMDS k C ↔
      Nat.card C = Fintype.card α ^ k ∧ Fintype.card ι - k + 1 ≤ C.hammingMinDist := by
  classical
  constructor
  · intro h
    have hcard : Nat.card C = Fintype.card α ^ k := h.natCard_eq
    refine ⟨hcard, ?_⟩
    have h1lt : 1 < Fintype.card C := by
      rw [← Nat.card_eq_fintype_card, hcard]
      calc 1 < 2 ^ 1 := by omega
        _ ≤ Fintype.card α ^ k := (Nat.pow_le_pow_left hq 1).trans
          (Nat.pow_le_pow_right (by omega) hk)
    have hnt : C.Nontrivial :=
      Set.nontrivial_coe_sort.mp (Fintype.one_lt_card_iff_nontrivial.mp h1lt)
    rw [Set.le_hammingMinDist_iff hnt]
    intro x hx y hy hxy
    by_contra hlt
    have hkle := h.le_card
    let t : Set ι := {i | x i = y i}
    have ht_compl_card : tᶜ.ncard = hammingDist x y := by
      rw [show tᶜ = {i | x i ≠ y i} by ext i; simp [t], ← hammingDist_eq_ncard_setOf_ne]
    have ht_sum := Set.ncard_add_ncard_compl t
    rw [Nat.card_eq_fintype_card, ht_compl_card] at ht_sum
    have hk_le_t : k ≤ t.ncard := by omega
    obtain ⟨s, hst, hs_card⟩ := Set.exists_subset_card_eq hk_le_t
    have heq_sub : (⟨x, hx⟩ : C) = ⟨y, hy⟩ :=
      (h.bijective_restrict hs_card).1 (funext fun i ↦ hst i.property)
    exact hxy (congrArg Subtype.val heq_sub)
  · rintro ⟨hcard, hd⟩
    have hpow_le : Fintype.card α ^ k ≤ Fintype.card α ^ Fintype.card ι := by
      rw [← hcard, ← Fintype.card_fun, ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hk_le : k ≤ Fintype.card ι := (Nat.pow_le_pow_iff_right (by omega)).mp hpow_le
    refine ⟨hk_le, fun s hs ↦ ?_⟩
    have hsc : sᶜ.ncard < C.hammingMinDist := by
      have hsum := Set.ncard_add_ncard_compl s
      rw [Nat.card_eq_fintype_card, hs] at hsum; omega
    let _ := Fintype.ofFinite s
    refine (Nat.bijective_iff_injective_and_card _).mpr
      ⟨Set.injective_restrict_of_ncard_compl_lt_hammingMinDist hsc, ?_⟩
    rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fun, Set.fintypeCard_eq_ncard, hs]

/-- **Exact Singleton parameter characterization of nonlinear MDS codes**: for
`2 ≤ Fintype.card α` and `1 ≤ k`, `IsNonlinearMDS k C` holds if and only if `k ≤ Fintype.card ι`,
`Nat.card C = Fintype.card α ^ k`, and `C.hammingMinDist = Fintype.card ι - k + 1`. -/
theorem isNonlinearMDS_iff_card_and_hammingMinDist_eq
    {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (hq : 2 ≤ Fintype.card α) {k : ℕ} (hk : 1 ≤ k) {C : Set (ι → α)} :
    IsNonlinearMDS k C ↔
      k ≤ Fintype.card ι ∧ Nat.card C = Fintype.card α ^ k ∧
        C.hammingMinDist = Fintype.card ι - k + 1 := by
  classical
  rw [isNonlinearMDS_iff_card_and_le_hammingMinDist hq hk]
  refine ⟨fun ⟨hcard, hd⟩ ↦ ?_, fun ⟨_, hcard, hd⟩ ↦ ⟨hcard, hd.ge⟩⟩
  have hpow_le : Fintype.card α ^ k ≤ Fintype.card α ^ Fintype.card ι := by
    rw [← hcard, ← Fintype.card_fun, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hk_le : k ≤ Fintype.card ι := (Nat.pow_le_pow_iff_right (by omega)).mp hpow_le
  have h1lt : 1 < Fintype.card C := by
    rw [← Nat.card_eq_fintype_card, hcard]
    calc 1 < 2 ^ 1 := by omega
      _ ≤ Fintype.card α ^ k := (Nat.pow_le_pow_left hq 1).trans
        (Nat.pow_le_pow_right (by omega) hk)
  have hnt : C.Nontrivial :=
    Set.nontrivial_coe_sort.mp (Fintype.one_lt_card_iff_nontrivial.mp h1lt)
  have hsing := Set.natCard_le_pow_card_sub_hammingMinDist_add_one hnt
  rw [hcard] at hsing
  have hk_ub : k ≤ Fintype.card ι - C.hammingMinDist + 1 :=
    (Nat.pow_le_pow_iff_right (by omega)).mp hsing
  have hd_le_n : C.hammingMinDist ≤ Fintype.card ι := Set.hammingMinDist_le_card
  exact ⟨hk_le, hcard, by omega⟩

/-- **Three-way `List.TFAE` equivalence for nonlinear MDS codes** when `2 ≤ Fintype.card α` and
`1 ≤ k`. -/
theorem isNonlinearMDS_tfae
    {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (hq : 2 ≤ Fintype.card α) {k : ℕ} (hk : 1 ≤ k) (C : Set (ι → α)) :
    [ IsNonlinearMDS k C,
      k ≤ Fintype.card ι ∧ Nat.card C = Fintype.card α ^ k ∧
        C.hammingMinDist = Fintype.card ι - k + 1,
      Nat.card C = Fintype.card α ^ k ∧ Fintype.card ι - k + 1 ≤ C.hammingMinDist ].TFAE := by
  tfae_have 1 ↔ 2 := isNonlinearMDS_iff_card_and_hammingMinDist_eq hq hk
  tfae_have 1 ↔ 3 := isNonlinearMDS_iff_card_and_le_hammingMinDist hq hk
  tfae_finish

end NonlinearMDS

end CodingTheory

namespace TauCeti.IsMDS

/-- Every linear MDS code `C : LinearCode F ι` over a field `F` is a nonlinear MDS code with
parameter `Module.finrank F C`. -/
theorem isNonlinearMDS {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (h : IsMDS C) :
    CodingTheory.IsNonlinearMDS (Module.finrank F C) (C : Set (ι → F)) :=
  ⟨by simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C,
    fun s hs ↦ ((isMDS_iff_forall_isInformationSet h.ne_bot).mp h s hs).bijective⟩

end TauCeti.IsMDS

namespace CodingTheory

section LinearBridge

/-- **Bridge between linear and nonlinear MDS codes**: for a linear code `C : LinearCode F ι` over a
finite field `F` and `1 ≤ k`, `(C : Set (ι → F))` satisfies `IsNonlinearMDS k` if and only if
`IsMDS C ∧ Module.finrank F C = k`. -/
@[simp]
theorem isNonlinearMDS_coe_iff {F ι : Type*} [Field F] [Finite F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} {k : ℕ} (hk : 1 ≤ k) :
    IsNonlinearMDS k (C : Set (ι → F)) ↔ IsMDS C ∧ Module.finrank F C = k := by
  let _ := Fintype.ofFinite F
  refine ⟨fun h ↦ ?_, fun ⟨hmds, hdim⟩ ↦ hdim ▸ hmds.isNonlinearMDS⟩
  have hcard := h.natCard_eq
  have hlin_card : Nat.card (C : Set (ι → F)) = Fintype.card F ^ Module.finrank F C := by
    change Nat.card C = Fintype.card F ^ Module.finrank F C
    rw [Module.natCard_eq_pow_finrank (K := F) (V := C), Nat.card_eq_fintype_card]
  rw [hlin_card] at hcard
  have hdim : Module.finrank F C = k := Nat.pow_right_injective Fintype.one_lt_card hcard
  have hne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  refine ⟨(isMDS_iff_forall_isInformationSet hne).mpr fun s hs ↦ ?_, hdim⟩
  exact (isInformationSet_def C s).mpr (h.bijective_restrict (hs.trans hdim))

/-- A nonzero linear code `C : LinearCode F ι` over a finite field `F` is MDS if and only if its
underlying codeword set satisfies `IsNonlinearMDS (Module.finrank F C)`. -/
theorem isMDS_iff_isNonlinearMDS {F ι : Type*} [Field F] [Finite F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hC : C ≠ ⊥) :
    IsMDS C ↔ IsNonlinearMDS (Module.finrank F C) (C : Set (ι → F)) := by
  have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  rw [isNonlinearMDS_coe_iff Module.finrank_pos, and_iff_left rfl]

end LinearBridge

/-! ### 3. Conjectured maximum lengths and the Linear and Nonlinear MDS Conjectures -/

section MDSConjectures

/-- Conjectured maximum block length `N_MDS^lin(q, k)` for `[n, k]_q` linear MDS codes (`q + 2` when
`q` is even and `k ∈ {3, q - 1}`, and `q + 1` otherwise). -/
def linearMDSConjectureMaxLength (q k : ℕ) : ℕ :=
  if Even q ∧ (k = 3 ∨ k = q - 1) then q + 2 else q + 1

/-- Defining `if`-expression for `linearMDSConjectureMaxLength`. -/
theorem linearMDSConjectureMaxLength_def (q k : ℕ) :
    linearMDSConjectureMaxLength q k =
      if Even q ∧ (k = 3 ∨ k = q - 1) then q + 2 else q + 1 := (rfl)

/-- Conjectured maximum block length `N_MDS(q, k)` for `q`-ary nonlinear `(n, k)` MDS codes
(`q + 2` when `4 ∣ q` and `k ∈ {3, q - 1}`, and `q + 1` otherwise). -/
def mdsConjectureMaxLength (q k : ℕ) : ℕ :=
  if 4 ∣ q ∧ (k = 3 ∨ k = q - 1) then q + 2 else q + 1

/-- Defining `if`-expression for `mdsConjectureMaxLength`. -/
theorem mdsConjectureMaxLength_def (q k : ℕ) :
    mdsConjectureMaxLength q k =
      if 4 ∣ q ∧ (k = 3 ∨ k = q - 1) then q + 2 else q + 1 := (rfl)

/-- `mdsConjectureMaxLength q k ≤ linearMDSConjectureMaxLength q k` because `4 ∣ q → Even q`. -/
theorem mdsConjectureMaxLength_le_linearMDSConjectureMaxLength (q k : ℕ) :
    mdsConjectureMaxLength q k ≤ linearMDSConjectureMaxLength q k := by
  rw [mdsConjectureMaxLength_def, linearMDSConjectureMaxLength_def]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h1.1), h1.2⟩ h2
  · omega
  · exact le_rfl

/-- For every prime power `q ≥ 3` and every `k : ℕ`, `Even q ↔ 4 ∣ q`, so
`linearMDSConjectureMaxLength q k = mdsConjectureMaxLength q k`. -/
theorem linearMDSConjectureMaxLength_eq_mdsConjectureMaxLength
    {q : ℕ} (hq : IsPrimePow q) (hq3 : 3 ≤ q) (k : ℕ) :
    linearMDSConjectureMaxLength q k = mdsConjectureMaxLength q k := by
  have hev_iff : Even q ↔ 4 ∣ q := by
    refine ⟨fun hev ↦ ?_, fun hdvd ↦ even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans hdvd)⟩
    obtain ⟨p, m, hp, hm, rfl⟩ := hq
    have h2dvd : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two (even_iff_two_dvd.mp hev)
    have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.nat_prime).mp h2dvd).symm
    subst hp2
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m = 1 := by omega
      rw [hm1, pow_one] at hq3
      omega
    obtain ⟨r, rfl⟩ : ∃ r, m = 2 + r := ⟨m - 2, by omega⟩
    rw [pow_add]
    exact dvd_mul_right 4 (2 ^ r)
  simp only [linearMDSConjectureMaxLength_def, mdsConjectureMaxLength_def, hev_iff]

/-- Pointwise **Nonlinear MDS Conjecture** at alphabet size `q` and message parameter `k`: every
nonlinear `(n, k)` MDS code over `Fin q` on `Fin n` satisfies `n ≤ mdsConjectureMaxLength q k`. -/
def NonlinearMDSConjectureAt (q k : ℕ) : Prop :=
  ∀ n : ℕ, (∃ C : Set (Fin n → Fin q), IsNonlinearMDS k C) → n ≤ mdsConjectureMaxLength q k

/-- Explicit definition of `NonlinearMDSConjectureAt`. -/
theorem nonlinearMDSConjectureAt_def (q k : ℕ) :
    NonlinearMDSConjectureAt q k ↔
      ∀ n : ℕ, (∃ C : Set (Fin n → Fin q), IsNonlinearMDS k C) →
        n ≤ mdsConjectureMaxLength q k :=
  Iff.rfl

/-- **Canonical Nonlinear MDS Conjecture**: for all integers `q, k` with `2 ≤ k < q` and `q ≠ 6`,
`NonlinearMDSConjectureAt q k` holds. Universe-monomorphic (`Prop`). -/
def NonlinearMDSConjecture : Prop :=
  ∀ q k : ℕ, 2 ≤ k → k < q → q ≠ 6 → NonlinearMDSConjectureAt q k

/-- Explicit definition of `NonlinearMDSConjecture`. -/
theorem nonlinearMDSConjecture_def :
    NonlinearMDSConjecture ↔
      ∀ q k : ℕ, 2 ≤ k → k < q → q ≠ 6 → NonlinearMDSConjectureAt q k :=
  Iff.rfl

/-- **Canonical Linear MDS Conjecture** (Segre 1955): for every finite field `F : Type`, every
block length `n : ℕ`, and every MDS linear code `C : LinearCode F (Fin n)` with
`2 ≤ Module.finrank F C < Fintype.card F`, one has
`n ≤ linearMDSConjectureMaxLength (Fintype.card F) (Module.finrank F C)`.
Universe-monomorphic (`Prop`). -/
def LinearMDSConjecture : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (C : LinearCode F (Fin n)),
    IsMDS C → 2 ≤ Module.finrank F C → Module.finrank F C < Fintype.card F →
      n ≤ linearMDSConjectureMaxLength (Fintype.card F) (Module.finrank F C)

/-- Explicit definition of `LinearMDSConjecture`. -/
theorem linearMDSConjecture_def :
    LinearMDSConjecture ↔
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (C : LinearCode F (Fin n)),
        IsMDS C → 2 ≤ Module.finrank F C → Module.finrank F C < Fintype.card F →
          n ≤ linearMDSConjectureMaxLength (Fintype.card F) (Module.finrank F C) :=
  Iff.rfl

/-- Universe-polymorphic elimination lemma for `NonlinearMDSConjectureAt` across arbitrary finite
coordinate and alphabet types `ι` and `α`. -/
theorem NonlinearMDSConjectureAt.card_le_of_isNonlinearMDS
    {ι α : Type*} [Fintype ι] [Fintype α] {k : ℕ} {C : Set (ι → α)}
    (h : NonlinearMDSConjectureAt (Fintype.card α) k) (hC : IsNonlinearMDS k C) :
    Fintype.card ι ≤ mdsConjectureMaxLength (Fintype.card α) k := by
  let eι := Fintype.equivFin ι
  let eα := Fintype.equivFin α
  exact h (Fintype.card ι) ⟨Equiv.arrowCongr eι eα '' C, hC.image_arrowCongr eι eα⟩

/-- Universe-polymorphic elimination lemma for `NonlinearMDSConjecture` across arbitrary finite
coordinate and alphabet types `ι` and `α`. -/
theorem NonlinearMDSConjecture.card_le_of_isNonlinearMDS
    {ι α : Type*} [Fintype ι] [Fintype α] {k : ℕ} {C : Set (ι → α)}
    (h : NonlinearMDSConjecture) (hC : IsNonlinearMDS k C)
    (hk2 : 2 ≤ k) (hkq : k < Fintype.card α) (hq6 : Fintype.card α ≠ 6) :
    Fintype.card ι ≤ mdsConjectureMaxLength (Fintype.card α) k :=
  (h (Fintype.card α) k hk2 hkq hq6).card_le_of_isNonlinearMDS hC

/-- Equivalence between the universe-monomorphic `NonlinearMDSConjecture` and its quantification
over arbitrary finite coordinate and alphabet types in any universes `u` and `v`. -/
theorem nonlinearMDSConjecture_iff_forall.{u, v} :
    NonlinearMDSConjecture ↔
      ∀ (ι : Type u) (α : Type v) [Fintype ι] [Fintype α] (k : ℕ) (C : Set (ι → α)),
        IsNonlinearMDS k C → 2 ≤ k → k < Fintype.card α → Fintype.card α ≠ 6 →
          Fintype.card ι ≤ mdsConjectureMaxLength (Fintype.card α) k := by
  refine ⟨fun h ι α _ _ k C hC hk2 hkq hq6 ↦ h.card_le_of_isNonlinearMDS hC hk2 hkq hq6, ?_⟩
  intro h q k hk2 hkq hq6 n ⟨C, hC⟩
  let eι : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
  let eα : Fin q ≃ ULift.{v} (Fin q) := Equiv.ulift.symm
  simpa using h (ULift.{u} (Fin n)) (ULift.{v} (Fin q)) k (Equiv.arrowCongr eι eα '' C)
    (hC.image_arrowCongr eι eα) hk2 (by simpa using hkq) (by simpa using hq6)

private def mapLinearCodeRingReindex {F K ι κ : Type*} [Field F] [Field K]
    (σ : F ≃+* K) (e : κ ≃ ι) (C : LinearCode F ι) : LinearCode K κ where
  carrier := {y : κ → K | (fun i ↦ σ.symm (y (e.symm i))) ∈ C}
  add_mem' {y₁ y₂} hy₁ hy₂ := by
    have h : (fun i ↦ σ.symm ((y₁ + y₂) (e.symm i))) =
        (fun i ↦ σ.symm (y₁ (e.symm i))) + (fun i ↦ σ.symm (y₂ (e.symm i))) := by ext i; simp
    rw [Set.mem_ofPred, h]; exact C.add_mem hy₁ hy₂
  zero_mem' := by
    have h : (fun i : ι ↦ σ.symm ((0 : κ → K) (e.symm i))) = 0 := by ext i; simp
    rw [Set.mem_ofPred, h]; exact C.zero_mem
  smul_mem' c {y} hy := by
    have h : (fun i ↦ σ.symm ((c • y) (e.symm i))) =
        σ.symm c • (fun i ↦ σ.symm (y (e.symm i))) := by ext i; simp
    rw [Set.mem_ofPred, h]; exact C.smul_mem (σ.symm c) hy

private lemma coe_mapLinearCodeRingReindex {F K ι κ : Type*} [Field F] [Field K]
    (σ : F ≃+* K) (e : κ ≃ ι) (C : LinearCode F ι) :
    (mapLinearCodeRingReindex σ e C : Set (κ → K)) =
      Equiv.arrowCongr e.symm σ.toEquiv '' (C : Set (ι → F)) := by
  ext y
  change (fun i ↦ σ.symm (y (e.symm i))) ∈ C ↔ ∃ x ∈ C, Equiv.arrowCongr e.symm σ.toEquiv x = y
  refine ⟨fun hy ↦ ⟨_, hy, by ext j; simp [Equiv.arrowCongr_apply]⟩, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
  subst hxy; convert hx using 1; ext i; simp [Equiv.arrowCongr_apply]

/-- Universe-polymorphic elimination lemma for `LinearMDSConjecture`: if `LinearMDSConjecture`
holds, then for **every** finite field `F` and finite coordinate set `ι` in arbitrary universes and
every MDS code `C : LinearCode F ι` with `2 ≤ Module.finrank F C < Fintype.card F`, one has
`Fintype.card ι ≤ linearMDSConjectureMaxLength (Fintype.card F) (Module.finrank F C)`. -/
theorem LinearMDSConjecture.card_le_of_isMDS
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (h : LinearMDSConjecture)
    (hmds : IsMDS C) (hk2 : 2 ≤ Module.finrank F C) (hkq : Module.finrank F C < Fintype.card F) :
    Fintype.card ι ≤ linearMDSConjectureMaxLength (Fintype.card F) (Module.finrank F C) := by
  classical
  obtain ⟨p, _, m, hp, hcardF⟩ := FiniteField.card' F
  have : Fact p.Prime := ⟨hp⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let σ : F ≃+* GaloisField p m.val :=
    (GaloisField.algEquivGaloisFieldOfFintype p m.val hcardF).toRingEquiv
  let _ : Fintype (GaloisField p m.val) := Fintype.ofFinite (GaloisField p m.val)
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let C₀ : LinearCode (GaloisField p m.val) (Fin (Fintype.card ι)) :=
    mapLinearCodeRingReindex σ e C
  have hnonlin : IsNonlinearMDS (Module.finrank F C)
      (C₀ : Set (Fin (Fintype.card ι) → GaloisField p m.val)) := by
    rw [coe_mapLinearCodeRingReindex]
    exact hmds.isNonlinearMDS.image_arrowCongr e.symm σ.toEquiv
  obtain ⟨hmds₀, hdim₀⟩ := (isNonlinearMDS_coe_iff (by omega)).mp hnonlin
  have hcardK : Fintype.card (GaloisField p m.val) = Fintype.card F :=
    Fintype.card_congr σ.toEquiv.symm
  have hub := h (GaloisField p m.val) (Fintype.card ι) C₀ hmds₀ (by omega) (by omega)
  rwa [hcardK, hdim₀] at hub

/-- Equivalence between the universe-monomorphic `LinearMDSConjecture` and its quantification over
arbitrary finite fields and finite coordinate sets in any universes `u` and `v`. -/
theorem linearMDSConjecture_iff_forall.{u, v} :
    LinearMDSConjecture ↔
      ∀ (F : Type u) (ι : Type v) [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
        (C : LinearCode F ι),
          IsMDS C → 2 ≤ Module.finrank F C → Module.finrank F C < Fintype.card F →
            Fintype.card ι ≤
              linearMDSConjectureMaxLength (Fintype.card F) (Module.finrank F C) := by
  refine ⟨fun h F ι _ _ _ _ C hmds hk2 hkq ↦ h.card_le_of_isMDS hmds hk2 hkq, ?_⟩
  intro h F _ _ _ n C hmds hk2 hkq
  let σ : F ≃+* ULift.{u} F := ULift.ringEquiv.symm
  let e : ULift.{v} (Fin n) ≃ Fin n := Equiv.ulift
  let C' : LinearCode (ULift.{u} F) (ULift.{v} (Fin n)) := mapLinearCodeRingReindex σ e C
  have hnonlin : IsNonlinearMDS (Module.finrank F C)
      (C' : Set (ULift.{v} (Fin n) → ULift.{u} F)) := by
    rw [coe_mapLinearCodeRingReindex]
    exact hmds.isNonlinearMDS.image_arrowCongr e.symm σ.toEquiv
  obtain ⟨hmds', hdim'⟩ := (isNonlinearMDS_coe_iff (by omega)).mp hnonlin
  have hcardF : Fintype.card (ULift.{u} F) = Fintype.card F := Fintype.card_ulift _
  simpa [hcardF, hdim'] using h (ULift.{u} F) (ULift.{v} (Fin n)) C' hmds' (by omega) (by omega)

/-- **The Nonlinear MDS Conjecture implies the Linear MDS Conjecture**, using the prime-power
cardinality of finite fields to exclude `q = 6` and equate `linearMDSConjectureMaxLength` with
`mdsConjectureMaxLength`. -/
theorem NonlinearMDSConjecture.linearMDSConjecture
    (h : NonlinearMDSConjecture) : LinearMDSConjecture := by
  intro F _ _ _ n C hmds hk2 hkq
  obtain ⟨p, _, m, hp, hcardF⟩ := FiniteField.card' F
  have hpp : IsPrimePow (Fintype.card F) := ⟨p, (m : ℕ), hp.prime, m.property, hcardF.symm⟩
  have hq6 : Fintype.card F ≠ 6 := fun h6 ↦ by
    have hpm : p ^ (m : ℕ) = 6 := hcardF.symm.trans h6
    have hm_pos : 1 ≤ (m : ℕ) := m.property
    have hp2 : 2 ≤ p := hp.two_le
    rcases eq_or_lt_of_le hm_pos with hm1 | h1lt
    · rw [← hm1, pow_one] at hpm; subst hpm; exact absurd hp (by decide)
    · rcases eq_or_lt_of_le (show 2 ≤ (m : ℕ) by omega) with hm2 | h2lt
      · rw [← hm2] at hpm
        rcases eq_or_lt_of_le hp2 with rfl | h3le
        · omega
        · nlinarith
      · have h8 : 8 ≤ p ^ (m : ℕ) := (show 8 ≤ 2 ^ (m : ℕ) from
          (by norm_num : 8 = 2 ^ 3) ▸ Nat.pow_le_pow_right (by omega) h2lt).trans
          (Nat.pow_le_pow_left hp2 (m : ℕ))
        omega
  have hub := h.card_le_of_isNonlinearMDS hmds.isNonlinearMDS hk2 hkq hq6
  rwa [Fintype.card_fin, ← linearMDSConjectureMaxLength_eq_mdsConjectureMaxLength hpp (by omega)]
    at hub

end MDSConjectures

/-! ### 4. Unconditional Bush–Plotkin theorem for `k = 2` and linear `k = q` -/

section BushPlotkinDimensionTwo

/-- **Unconditional Bush–Plotkin bound for `k = 2`**: for every finite alphabet `α` with
`2 ≤ Fintype.card α` (including `q = 6`), finite `ι`, and `C : Set (ι → α)` with
`Nat.card C = Fintype.card α ^ 2` and `Fintype.card ι - 1 ≤ C.hammingMinDist`,
`Fintype.card ι ≤ Fintype.card α + 1`. -/
theorem card_le_card_add_one_of_natCard_eq_sq {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (hq : 2 ≤ Fintype.card α) {C : Set (ι → α)} (hcard : Nat.card C = Fintype.card α ^ 2)
    (hd : Fintype.card ι - 1 ≤ C.hammingMinDist) : Fintype.card ι ≤ Fintype.card α + 1 := by
  by_cases hn : Fintype.card ι ≤ 1
  · omega
  · obtain ⟨r, hr⟩ : ∃ r, Fintype.card α = r + 2 := ⟨Fintype.card α - 2, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 := ⟨Fintype.card ι - 1, by omega⟩
    have hplot := plotkin_mul_le C
    rw [hcard, hr, hm] at hplot
    have hd' : m ≤ C.hammingMinDist := by omega
    have hsq_sub : (r + 2) ^ 2 - 1 = (r + 1) * (r + 3) := by
      have hexp : (r + 2) ^ 2 = (r + 1) * (r + 3) + 1 := by ring
      omega
    have hstep : ((r + 2) ^ 3 * (r + 1)) * (m * (r + 3)) ≤
        ((r + 2) ^ 3 * (r + 1)) * ((m + 1) * (r + 2)) :=
      calc ((r + 2) ^ 3 * (r + 1)) * (m * (r + 3))
          = (r + 2) * m * (r + 2) ^ 2 * ((r + 2) ^ 2 - 1) := by rw [hsq_sub]; ring
        _ ≤ (r + 2) * C.hammingMinDist * (r + 2) ^ 2 * ((r + 2) ^ 2 - 1) := by gcongr
        _ ≤ (m + 1) * (r + 2 - 1) * ((r + 2) ^ 2) ^ 2 := hplot
        _ = ((r + 2) ^ 3 * (r + 1)) * ((m + 1) * (r + 2)) := by
            rw [show r + 2 - 1 = r + 1 by omega]; ring
    have hcancel := Nat.le_of_mul_le_mul_left hstep (by positivity)
    nlinarith

/-- **Unconditional validity of `NonlinearMDSConjectureAt q 2`** for every `2 ≤ q` (including
`q = 6`). -/
theorem nonlinearMDSConjectureAt_two {q : ℕ} (hq : 2 ≤ q) : NonlinearMDSConjectureAt q 2 := by
  intro n ⟨C, hC⟩
  have hn2 : 2 ≤ n := by simpa using hC.le_card
  obtain ⟨hcard, hd⟩ :=
    (isNonlinearMDS_iff_card_and_le_hammingMinDist (by simpa using hq) (by omega)).mp hC
  rw [Fintype.card_fin] at hcard hd
  have hle : n ≤ q + 1 := by
    simpa only [Fintype.card_fin] using card_le_card_add_one_of_natCard_eq_sq (α := Fin q)
      (ι := Fin n) (by simpa using hq) (by simpa using hcard)
      (by simpa [show n - 2 + 1 = n - 1 by omega] using hd)
  rw [mdsConjectureMaxLength_def]; split_ifs <;> omega

end BushPlotkinDimensionTwo

end CodingTheory

namespace TauCeti.IsMDS

/-- **Unconditional `k = 2` MDS length bound for linear codes** over any finite field `F`. -/
theorem card_le_card_add_one_of_finrank_eq_two
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (h : IsMDS C) (hk : Module.finrank F C = 2) :
    Fintype.card ι ≤ Fintype.card F + 1 := by
  have hcard : Nat.card (C : Set (ι → F)) = Fintype.card F ^ 2 := by
    change Nat.card C = Fintype.card F ^ 2
    rw [← hk, Module.natCard_eq_pow_finrank (K := F) (V := C), Nat.card_eq_fintype_card]
  have hd : Fintype.card ι - 1 ≤ (C : Set (ι → F)).hammingMinDist := by
    have heq := h.hammingMinDist_eq; rw [hk] at heq; omega
  exact CodingTheory.card_le_card_add_one_of_natCard_eq_sq Fintype.one_lt_card hcard hd

/-- **Puncturing an MDS linear code** to any retained coordinate set `J ⊆ ι` of size at least
`Module.finrank F C` preserves dimension and produces an MDS linear code. -/
theorem puncture {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (h : IsMDS C) {J : Set ι} [Fintype J]
    (hJ : Module.finrank F C ≤ J.ncard) :
    IsMDS (TauCeti.puncture C J) ∧
      Module.finrank F (TauCeti.puncture C J) = Module.finrank F C := by
  obtain ⟨S₀, hS₀J, hS₀_card⟩ := Set.exists_subset_card_eq hJ
  have hS₀_info : IsInformationSet C S₀ :=
    (isMDS_iff_forall_isInformationSet h.ne_bot).mp h S₀ hS₀_card
  have hdim : Module.finrank F (TauCeti.puncture C J) = Module.finrank F C :=
    finrank_puncture_eq C J fun x hx hxJ ↦
      congrArg Subtype.val (hS₀_info.ext fun i ↦ hxJ ⟨i.val, hS₀J i.property⟩ : (⟨x, hx⟩ : C) = 0)
  have hD_ne_bot : TauCeti.puncture C J ≠ ⊥ := fun hbot ↦ by
    have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr h.ne_bot
    have hpos : 0 < Module.finrank F C := Module.finrank_pos
    rw [hbot, finrank_bot] at hdim
    omega
  refine ⟨(isMDS_iff_forall_isInformationSet hD_ne_bot).mpr fun s hs ↦ ?_, hdim⟩
  rw [hdim] at hs
  let s' : Set ι := Subtype.val '' s
  let es : s ≃ s' := Equiv.Set.image (Subtype.val : J → ι) s Subtype.val_injective
  have hs'_info : IsInformationSet C s' :=
    (isMDS_iff_forall_isInformationSet h.ne_bot).mp h s' (hs ▸ (Nat.card_congr es).symm)
  classical
  let _ := Fintype.ofFinite s
  let res : TauCeti.puncture C J →ₗ[F] (s → F) :=
    (LinearMap.funLeft F F (Subtype.val : s → J)).domRestrict (TauCeti.puncture C J)
  have hsurj : Function.Surjective res := fun z ↦ by
    obtain ⟨x, hx⟩ := hs'_info.surjective (z ∘ es.symm)
    refine ⟨⟨fun j : J ↦ x.val j.val, mem_puncture.mpr ⟨x.val, x.property, fun _ ↦ rfl⟩⟩, ?_⟩
    ext i
    have hi := congrFun hx (es i)
    have hval : ((es i : s') : ι) = i.val := rfl
    simpa only [res, LinearMap.domRestrict_apply, LinearMap.funLeft_apply, Function.comp_apply,
      Equiv.symm_apply_apply, hval] using hi
  have hfin : Module.finrank F (TauCeti.puncture C J) = Module.finrank F (s → F) := by
    rw [hdim, Module.finrank_fintype_fun_eq_card, Set.fintypeCard_eq_ncard, hs]
  exact (isInformationSet_def _ s).mpr
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩

/-- **Unconditional `k = q` MDS length bound for linear codes**: over any finite field `F`, every
MDS linear code `C : LinearCode F ι` of dimension `Module.finrank F C = Fintype.card F` satisfies
`Fintype.card ι ≤ Fintype.card F + 1`. -/
theorem card_le_card_add_one_of_finrank_eq_card
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (h : IsMDS C) (hk : Module.finrank F C = Fintype.card F) :
    Fintype.card ι ≤ Fintype.card F + 1 := by
  by_contra hgt
  have hle_univ : Fintype.card F + 2 ≤ (Set.univ : Set ι).ncard := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]; omega
  obtain ⟨J, -, hJ_card⟩ := Set.exists_subset_card_eq hle_univ
  classical
  let _ := Fintype.ofFinite J
  have hJ_fintype : Fintype.card J = Fintype.card F + 2 := by
    rw [Set.fintypeCard_eq_ncard, hJ_card]
  obtain ⟨hD_mds, hD_dim⟩ := h.puncture (J := J) (by omega)
  have hD_ne_top : TauCeti.puncture C J ≠ ⊤ := fun htop ↦ by
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, hJ_fintype, hk] at hD_dim; omega
  have hdual_mds : IsMDS (TauCeti.puncture C J).euclideanDual := hD_mds.euclideanDual hD_ne_top
  have hdual_dim : Module.finrank F (TauCeti.puncture C J).euclideanDual = 2 := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual (TauCeti.puncture C J)
    rw [hD_dim, hk, hJ_fintype] at hsum; omega
  have hcontra := hdual_mds.card_le_card_add_one_of_finrank_eq_two hdual_dim
  omega

end TauCeti.IsMDS

namespace CodingTheory

/-! ### 5. Boundary sharpness witnesses (`k = 1` and `k ≥ q + 1`) -/

section SharpnessWitnesses

/-- **Failure of `NonlinearMDSConjectureAt` at `k = 1`**: for every `q : ℕ`,
`¬ NonlinearMDSConjectureAt q 1`, witnessed by the constant-word repetition code at block length
`q + 2 > mdsConjectureMaxLength q 1 = q + 1`. -/
theorem not_nonlinearMDSConjectureAt_one (q : ℕ) : ¬ NonlinearMDSConjectureAt q 1 := by
  intro h
  have hmax : mdsConjectureMaxLength q 1 = q + 1 := by
    rw [mdsConjectureMaxLength_def]
    split_ifs with hcond
    · rcases hcond.2 with h3 | hq1
      · omega
      · have hq2 : q = 2 := by omega
        subst hq2; exact absurd hcond.1 (by decide)
    · rfl
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · have h0 : IsNonlinearMDS 1 (∅ : Set (Fin 2 → Fin 0)) := by
      refine ⟨by simp, fun s hs ↦ ?_⟩
      obtain ⟨i₀, rfl⟩ := Set.ncard_eq_one.mp hs
      exact ⟨fun x ↦ False.elim x.property, fun f ↦ Fin.elim0 (f ⟨i₀, rfl⟩)⟩
    have hle := h 2 ⟨∅, h0⟩
    omega
  · let C : Set (Fin (q + 2) → Fin q) := Set.range (Function.const (Fin (q + 2)))
    have hC : IsNonlinearMDS 1 C := by
      refine ⟨by simp, fun s hs ↦ ?_⟩
      obtain ⟨i₀, rfl⟩ := Set.ncard_eq_one.mp hs
      refine ⟨?_, fun g ↦ ⟨⟨Function.const _ (g ⟨i₀, rfl⟩), ⟨_, rfl⟩⟩, ?_⟩⟩
      · rintro ⟨_, ⟨a, rfl⟩⟩ ⟨_, ⟨b, rfl⟩⟩ hab
        have heq : a = b := congrFun hab ⟨i₀, rfl⟩
        subst heq; rfl
      · ext ⟨j, hj⟩
        rw [Set.mem_singleton_iff] at hj
        subst hj; rfl
    have hle := h (q + 2) ⟨C, hC⟩
    omega

/-- **Linear `k = 1` sharpness via `repetitionCode`**: over every finite field `F`,
`repetitionCode F (Fin (Fintype.card F + 3))` is MDS of dimension `1` and strictly exceeds
`linearMDSConjectureMaxLength (Fintype.card F) 1`. -/
theorem exists_isMDS_repetitionCode_gt_maxLength
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    IsMDS (repetitionCode F (Fin (Fintype.card F + 3))) ∧
      Module.finrank F (repetitionCode F (Fin (Fintype.card F + 3))) = 1 ∧
      linearMDSConjectureMaxLength (Fintype.card F) 1 < Fintype.card F + 3 := by
  refine ⟨isMDS_repetitionCode, finrank_repetitionCode, ?_⟩
  rw [linearMDSConjectureMaxLength_def]
  split_ifs <;> omega

/-- **Linear `k ≥ q + 1` sharpness via `singleParityCheckCode`**: over every finite field `F` and
every `k ≥ Fintype.card F + 1`, `singleParityCheckCode F (Fin (k + 1))` is MDS of dimension `k`
and block length `k + 1 ≥ Fintype.card F + 2`. -/
theorem isMDS_singleParityCheckCode_fin_succ
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] {k : ℕ} (hk : Fintype.card F + 1 ≤ k) :
    IsMDS (singleParityCheckCode F (Fin (k + 1))) ∧
      Module.finrank F (singleParityCheckCode F (Fin (k + 1))) = k ∧
      Fintype.card F + 2 ≤ Fintype.card (Fin (k + 1)) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hcard : 2 ≤ Fintype.card (Fin (k + 1)) := by rw [Fintype.card_fin]; omega
  have hne : Nonempty (Fin (k + 1)) := Fintype.card_pos_iff.mp (by omega)
  refine ⟨isMDS_singleParityCheckCode hcard, ?_, by rw [Fintype.card_fin]; omega⟩
  rw [finrank_singleParityCheckCode, Fintype.card_fin]
  omega

/-- **Failure of `NonlinearMDSConjectureAt` for `k ≥ q + 2`**: for every `q ≥ 1` and every
`k ≥ q + 2`, `¬ NonlinearMDSConjectureAt q k`, witnessed by the modular zero-sum single
parity-check code in `Fin (k + 1) → ZMod q` of block length `k + 1 > mdsConjectureMaxLength q k`. -/
theorem not_nonlinearMDSConjectureAt_of_add_two_le
    {q k : ℕ} (hq : 1 ≤ q) (hk : q + 2 ≤ k) : ¬ NonlinearMDSConjectureAt q k := by
  intro h
  have : NeZero q := ⟨by omega⟩
  let C : Set (Fin (k + 1) → ZMod q) := {x | ∑ i, x i = 0}
  have hC : IsNonlinearMDS k C := by
    refine ⟨by simp, fun s hs ↦ ?_⟩
    have hsc : sᶜ.ncard = 1 := by
      have hsum := Set.ncard_add_ncard_compl s
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, hs] at hsum; omega
    obtain ⟨i₀, hi₀⟩ := Set.ncard_eq_one.mp hsc
    have hni₀ : i₀ ∉ s := fun hms ↦ by
      have hc : i₀ ∈ sᶜ := by simp [hi₀]
      exact hc hms
    have his (i : Fin (k + 1)) (hne : i ≠ i₀) : i ∈ s := by
      by_contra hns
      have hm : i ∈ sᶜ := hns
      rw [hi₀, Set.mem_singleton_iff] at hm
      exact hne hm
    classical
    let _ := Fintype.ofFinite s
    have hsum_split (x : Fin (k + 1) → ZMod q) :
        ∑ i, x i = x i₀ + ∑ j : s, x j.val := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      congr 1
      let eErase : s ≃ ↑(Finset.univ.erase i₀ : Finset (Fin (k + 1))) :=
        { toFun := fun j ↦
            ⟨j.val, Finset.mem_erase.mpr ⟨fun heq ↦ hni₀ (heq ▸ j.property), Finset.mem_univ _⟩⟩
          invFun := fun i ↦ ⟨i.val, his i.val (Finset.mem_erase.mp i.property).1⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
      rw [← Finset.sum_coe_sort (Finset.univ.erase i₀), ← eErase.sum_comp]
      rfl
    constructor
    · intro x y hxy
      apply Subtype.ext; ext i
      by_cases hii₀ : i = i₀
      · subst hii₀
        have hx0 : x.val i = - ∑ j : s, x.val j.val :=
            eq_neg_of_add_eq_zero_left (hsum_split x.val ▸ x.property)
        have hy0 : y.val i = - ∑ j : s, y.val j.val :=
            eq_neg_of_add_eq_zero_left (hsum_split y.val ▸ y.property)
        rw [hx0, hy0]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ congrFun hxy j)
      · exact congrFun hxy ⟨i, his i hii₀⟩
    · intro g
      let x : Fin (k + 1) → ZMod q := fun i ↦ if hi : i ∈ s then g ⟨i, hi⟩ else - ∑ j : s, g j
      have hxs (j : s) : x j.val = g j := by simp [x, j.property]
      have hxi₀ : x i₀ = - ∑ j : s, g j := by simp [x, hni₀]
      refine ⟨⟨x, ?_⟩, funext hxs⟩
      change ∑ i, x i = 0
      rw [hsum_split, hxi₀, Finset.sum_congr rfl fun j _ ↦ hxs j, neg_add_cancel]
  have hZ : NonlinearMDSConjectureAt (Fintype.card (ZMod q)) k := by rwa [ZMod.card q]
  have hub := hZ.card_le_of_isNonlinearMDS hC
  rw [Fintype.card_fin, ZMod.card q, mdsConjectureMaxLength_def] at hub
  split_ifs at hub <;> omega

end SharpnessWitnesses

end CodingTheory
