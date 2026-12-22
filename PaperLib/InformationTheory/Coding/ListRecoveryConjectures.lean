module

public import PaperLib.InformationTheory.Coding.FoldedReedSolomon
public import PaperLib.InformationTheory.Coding.ListRecovery
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Open List-Recovery Conjectures for Folded Reed–Solomon Codes

This module records the canonical open conjecture of Chen and Zhang (2025) on the near-tightness
of the folded Reed–Solomon list-recovery upper bound when `L + 1 = ℓ ^ a` (`a ≥ 2`), together
with its unfolding API, equivalence-transport lemmas, universe-level invariance across arbitrary
`Type u` / `Type v` carriers, and parameter-positivity sanity theorems under standard Lean axioms.

## Main declarations

* `InformationTheory.TightListRecoveryConjecture`: Chen–Zhang Conjecture 3.4 stating that for any
  `ε > 0`, `ℓ ≥ 2`, `a ≥ 2`, `L + 1 = ℓ ^ a`, and `R ≤ (a - 1) / a`, there exist `C ≥ 1` and
  (for each `s ≥ C`) `N₀ ≥ 1` such that every rate-`R` folded Reed–Solomon code over a finite
  field with generator `γ`, appropriate evaluation points `α`, `(k - 1) / s ≥ a`, and block
  length `n ≥ N₀` is `(ρ - ε, ℓ, L)`-list-recoverable for
  `ρ = ((L + 1 - ℓ) / (L + 1)) * (1 - a * R / (a - 1))`.
* `InformationTheory.tightListRecoveryConjecture_def`,
  `InformationTheory.tightListRecoveryConjecture_iff`: definitional unfolding and `@[simp]`
  characterization.
* `InformationTheory.isAppropriateEvalPoints_comp_ringEquiv`,
  `InformationTheory.isListRecoverable_foldedReedSolomonCode_congr`: transport of folded
  Reed–Solomon appropriateness and `(ρ, ℓ, L)`-list-recoverability along coordinate equivalences
  and field isomorphisms.
* `InformationTheory.TightListRecoveryConjecture.transfer_univ`,
  `InformationTheory.tightListRecoveryConjecture_iff_univ`: invariance of
  `TightListRecoveryConjecture` across arbitrary universes `Type u` and `Type v`.
* `InformationTheory.tightListRecoveryConjecture_pos_rate_of_params`: sanity theorem confirming that
  every valid parameter tuple in `TightListRecoveryConjecture` satisfies `a * s + 1 ≤ k`,
  `k < s * Fintype.card ι`, and `0 < R` with strictly positive denominator `s * Fintype.card ι`.

## References

* Y. Chen and Z. Zhang, *Explicit Folded Reed–Solomon and Multiplicity Codes Achieve Relaxed
  Generalized Singleton Bounds*, 2025, Conjecture 3.4.
* Yeyuan Chen, Zihan Zhang, *Explicit Folded Reed-Solomon and Multiplicity Codes Achieve Relaxed
  Generalized Singleton Bounds*, arXiv:2408.15925 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial

namespace InformationTheory

/-! ### Canonical Open Conjecture -/

section OpenConjecture

/-- **Tight Folded Reed–Solomon List-Recovery Conjecture** (Chen and Zhang, 2025, Conjecture 3.4):
for any constants `ε > 0`, `ℓ ≥ 2`, `a ≥ 2`, `L + 1 = ℓ ^ a`, and `R ≤ (a - 1) / a`, there exists
`C ≥ 1` such that for every folding parameter `s ≥ C`, there exists `N₀ ≥ 1` such that for any
finite index type `ι : Type u`, finite field `F : Type v`, degree bound `k`, multiplicative
generator `γ : Fˣ`, and appropriate evaluation points `α : ι → F` with `N₀ ≤ Fintype.card ι`,
`a ≤ (k - 1) / s`, and rate `R = k / (s * Fintype.card ι)`, the code
`foldedReedSolomonCode s (γ : F) α k` is `(ρ - ε, ℓ, L)`-list-recoverable, where
`ρ = ((L + 1 - ℓ) / (L + 1)) * (1 - a * R / (a - 1))`. -/
def TightListRecoveryConjecture.{u, v} : Prop :=
  ∀ {ε R : ℝ} {ℓ a L : ℕ},
    0 < ε → 2 ≤ ℓ → 2 ≤ a → L + 1 = ℓ ^ a → R ≤ ((a : ℝ) - 1) / (a : ℝ) →
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {s : ℕ}, C ≤ s →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {ι : Type u} {F : Type v}
        [Field F] [Finite F] [Fintype ι] [DecidableEq F]
        {k : ℕ} {γ : Fˣ} {α : ι → F},
        N₀ ≤ Fintype.card ι → (a : ℝ) ≤ ((k : ℝ) - 1) / (s : ℝ) →
        (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ) = R →
        Subgroup.zpowers γ = ⊤ → IsAppropriateEvalPoints s (γ : F) α →
        let ρ : ℝ :=
          (((L : ℝ) + 1 - (ℓ : ℝ)) / ((L : ℝ) + 1)) * (1 - (a : ℝ) * R / ((a : ℝ) - 1))
        IsListRecoverable
          (foldedReedSolomonCode s (γ : F) α k : Set (ι → Fin s → F)) (ρ - ε) ℓ L

/-- Definitional unfolding equality for `InformationTheory.TightListRecoveryConjecture`. -/
theorem tightListRecoveryConjecture_def.{u, v} :
    TightListRecoveryConjecture.{u, v} =
      (∀ {ε R : ℝ} {ℓ a L : ℕ},
        0 < ε → 2 ≤ ℓ → 2 ≤ a → L + 1 = ℓ ^ a → R ≤ ((a : ℝ) - 1) / (a : ℝ) →
        ∃ C : ℕ, 1 ≤ C ∧ ∀ {s : ℕ}, C ≤ s →
          ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {ι : Type u} {F : Type v}
            [Field F] [Finite F] [Fintype ι] [DecidableEq F]
            {k : ℕ} {γ : Fˣ} {α : ι → F},
            N₀ ≤ Fintype.card ι → (a : ℝ) ≤ ((k : ℝ) - 1) / (s : ℝ) →
            (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ) = R →
            Subgroup.zpowers γ = ⊤ → IsAppropriateEvalPoints s (γ : F) α →
            let ρ : ℝ :=
              (((L : ℝ) + 1 - (ℓ : ℝ)) / ((L : ℝ) + 1)) * (1 - (a : ℝ) * R / ((a : ℝ) - 1))
            IsListRecoverable
              (foldedReedSolomonCode s (γ : F) α k : Set (ι → Fin s → F)) (ρ - ε) ℓ L) := by
  unfold TightListRecoveryConjecture
  rfl

/-- Unfolding characterization of `InformationTheory.TightListRecoveryConjecture`. -/
@[simp, grind =]
theorem tightListRecoveryConjecture_iff.{u, v} :
    TightListRecoveryConjecture.{u, v} ↔
      ∀ {ε R : ℝ} {ℓ a L : ℕ},
        0 < ε → 2 ≤ ℓ → 2 ≤ a → L + 1 = ℓ ^ a → R ≤ ((a : ℝ) - 1) / (a : ℝ) →
        ∃ C : ℕ, 1 ≤ C ∧ ∀ {s : ℕ}, C ≤ s →
          ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {ι : Type u} {F : Type v}
            [Field F] [Finite F] [Fintype ι] [DecidableEq F]
            {k : ℕ} {γ : Fˣ} {α : ι → F},
            N₀ ≤ Fintype.card ι → (a : ℝ) ≤ ((k : ℝ) - 1) / (s : ℝ) →
            (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ) = R →
            Subgroup.zpowers γ = ⊤ → IsAppropriateEvalPoints s (γ : F) α →
            let ρ : ℝ :=
              (((L : ℝ) + 1 - (ℓ : ℝ)) / ((L : ℝ) + 1)) * (1 - (a : ℝ) * R / ((a : ℝ) - 1))
            IsListRecoverable
              (foldedReedSolomonCode s (γ : F) α k : Set (ι → Fin s → F)) (ρ - ε) ℓ L := by
  rw [tightListRecoveryConjecture_def]

end OpenConjecture

/-! ### Parameter Sanity and Equivalence Transport -/

section TransportAndSanity

/-- Parameter sanity theorem for `TightListRecoveryConjecture`: whenever `1 ≤ s`, `1 ≤ n`,
`2 ≤ a`, `(a : ℝ) ≤ (k - 1) / s`, and `k / (s * n) = R ≤ (a - 1) / a`, the degree bound and rate
necessarily satisfy `a * s + 1 ≤ k`, `k < s * n`, and `0 < R` (avoiding division-by-zero
degeneracy). -/
theorem tightListRecoveryConjecture_pos_rate_of_params {R : ℝ} {a s n k : ℕ}
    (hs : 1 ≤ s) (hn : 1 ≤ n) (ha : 2 ≤ a) (hR_le : R ≤ ((a : ℝ) - 1) / (a : ℝ))
    (hka : (a : ℝ) ≤ ((k : ℝ) - 1) / (s : ℝ)) (hR_eq : (k : ℝ) / ((s * n : ℕ) : ℝ) = R) :
    a * s + 1 ≤ k ∧ k < s * n ∧ 0 < R := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < s * n := Nat.mul_pos hs hn
  have hsn_R : (0 : ℝ) < ((s * n : ℕ) : ℝ) := Nat.cast_pos.mpr hsn_pos
  have has_le : (a : ℝ) * (s : ℝ) ≤ (k : ℝ) - 1 := (le_div_iff₀ hs_pos).mp hka
  have hk_gt : (a : ℝ) * (s : ℝ) + 1 ≤ (k : ℝ) := by linarith
  have hk_nat : a * s + 1 ≤ k := by exact_mod_cast hk_gt
  have hR_lt1 : R < 1 := by
    have hlt1 : ((a : ℝ) - 1) / (a : ℝ) < 1 := (div_lt_one ha_pos).mpr (by linarith)
    exact hR_le.trans_lt hlt1
  have hk_lt_sn : k < s * n := by
    have hk_div : (k : ℝ) / ((s * n : ℕ) : ℝ) < 1 := hR_eq.symm ▸ hR_lt1
    have hk_ltR : (k : ℝ) < ((s * n : ℕ) : ℝ) := (div_lt_one hsn_R).mp hk_div
    exact_mod_cast hk_ltR
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hR_pos : 0 < R := hR_eq ▸ div_pos hk_pos hsn_R
  exact ⟨hk_nat, hk_lt_sn, hR_pos⟩

/-- Transport of `IsAppropriateEvalPoints` along a coordinate bijection `eι : ι₁ ≃ ι₂` and a
ring isomorphism `eF : F₁ ≃+* F₂`. -/
theorem isAppropriateEvalPoints_congr {ι₁ ι₂ F₁ F₂ : Type*} [Ring F₁] [Ring F₂]
    (eι : ι₁ ≃ ι₂) (eF : F₁ ≃+* F₂) {s : ℕ} {γ : F₁} {α : ι₁ → F₁} :
    IsAppropriateEvalPoints s (eF γ) (fun i ↦ eF (α (eι.symm i))) ↔
      IsAppropriateEvalPoints s γ α := by
  rw [isAppropriateEvalPoints_iff, isAppropriateEvalPoints_iff]
  constructor
  · intro h i₁ i₂ j₁ j₂ heq
    have heq' : eF γ ^ (j₁ : ℕ) * eF (α (eι.symm (eι i₁))) =
        eF γ ^ (j₂ : ℕ) * eF (α (eι.symm (eι i₂))) := by
      simpa only [Equiv.symm_apply_apply, ← map_pow, ← map_mul] using congrArg eF heq
    have h' := h (eι i₁) (eι i₂) j₁ j₂ heq'
    exact ⟨eι.injective h'.1, h'.2⟩
  · intro h i₁ i₂ j₁ j₂ heq
    have heq' : eF (γ ^ (j₁ : ℕ) * α (eι.symm i₁)) =
        eF (γ ^ (j₂ : ℕ) * α (eι.symm i₂)) := by
      simpa only [map_mul, map_pow] using heq
    have h' := h (eι.symm i₁) (eι.symm i₂) j₁ j₂ (eF.injective heq')
    exact ⟨eι.symm.injective h'.1, h'.2⟩

private lemma zpowers_map_units_ringEquiv_eq_top {F₁ F₂ : Type*} [Ring F₁] [Ring F₂]
    (eF : F₁ ≃+* F₂) {γ : F₁ˣ} (hγ : Subgroup.zpowers γ = ⊤) :
    Subgroup.zpowers (Units.map eF.toMonoidHom γ) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro u
  have hu : Units.map eF.symm.toMonoidHom u ∈ Subgroup.zpowers γ := by
    rw [hγ]
    trivial
  obtain ⟨m, hm⟩ := hu
  refine ⟨m, ?_⟩
  have h1 := congrArg (Units.map eF.toMonoidHom) hm
  rw [map_zpow] at h1
  change (Units.map eF.toMonoidHom γ) ^ m = u
  rw [h1]
  ext
  simp

private lemma mem_foldedReedSolomonCode_congr {ι₁ ι₂ F₁ F₂ : Type*}
    [Field F₁] [Field F₂] (eι : ι₁ ≃ ι₂) (eF : F₁ ≃+* F₂)
    {s k : ℕ} {γ : F₁} {α : ι₁ → F₁} (x : ι₁ → Fin s → F₁) :
    (fun i j ↦ eF (x (eι.symm i) j)) ∈
        foldedReedSolomonCode s (eF γ) (fun i ↦ eF (α (eι.symm i))) k ↔
      x ∈ foldedReedSolomonCode s γ α k := by
  rw [mem_foldedReedSolomonCode, mem_foldedReedSolomonCode]
  constructor
  · rintro ⟨f, hf_deg, hf_eq⟩
    refine ⟨f.map eF.symm.toRingHom, ?_, fun i j ↦ ?_⟩
    · rw [Polynomial.mem_degreeLT] at hf_deg ⊢
      exact (Polynomial.degree_map_le (f := eF.symm.toRingHom)).trans_lt hf_deg
    · have hpt := hf_eq (eι i) j
      simp only [Equiv.symm_apply_apply] at hpt
      have heval : (f.map eF.symm.toRingHom).eval (γ ^ (j : ℕ) * α i) =
          eF.symm (f.eval (eF γ ^ (j : ℕ) * eF (α i))) := by
        have hcomp : γ ^ (j : ℕ) * α i =
            eF.symm.toRingHom (eF γ ^ (j : ℕ) * eF (α i)) := by
          simp [← map_pow, ← map_mul]
        rw [hcomp, Polynomial.eval_map_apply]
        rfl
      rw [heval, hpt, RingEquiv.symm_apply_apply]
  · rintro ⟨f, hf_deg, hf_eq⟩
    refine ⟨f.map eF.toRingHom, ?_, fun i j ↦ ?_⟩
    · rw [Polynomial.mem_degreeLT] at hf_deg ⊢
      exact (Polynomial.degree_map_le (f := eF.toRingHom)).trans_lt hf_deg
    · have heval : (f.map eF.toRingHom).eval (eF γ ^ (j : ℕ) * eF (α (eι.symm i))) =
          eF (f.eval (γ ^ (j : ℕ) * α (eι.symm i))) := by
        rw [← map_pow, ← map_mul]
        exact Polynomial.eval_map_apply eF.toRingHom (γ ^ (j : ℕ) * α (eι.symm i))
      rw [heval, hf_eq (eι.symm i) j]

/-- Transport of `(ρ, ℓ, L)`-list-recoverability of folded Reed–Solomon codes along a coordinate
bijection `eι : ι₁ ≃ ι₂` and a ring isomorphism `eF : F₁ ≃+* F₂`. -/
theorem isListRecoverable_foldedReedSolomonCode_congr {ι₁ ι₂ F₁ F₂ : Type*}
    [Field F₁] [Field F₂] [Fintype ι₁] [Fintype ι₂] [DecidableEq F₁] [DecidableEq F₂]
    (eι : ι₁ ≃ ι₂) (eF : F₁ ≃+* F₂) {s k : ℕ} {γ : F₁} {α : ι₁ → F₁}
    {ρ : ℝ} {ℓ L : ℕ} :
    IsListRecoverable
        (foldedReedSolomonCode s (eF γ) (fun i ↦ eF (α (eι.symm i))) k :
          Set (ι₂ → Fin s → F₂)) ρ ℓ L ↔
      IsListRecoverable (foldedReedSolomonCode s γ α k : Set (ι₁ → Fin s → F₁)) ρ ℓ L := by
  let gWord : (Fin s → F₁) ≃ (Fin s → F₂) := Equiv.piCongrRight fun _ ↦ eF.toEquiv
  let gCode : (ι₁ → Fin s → F₁) ≃ (ι₂ → Fin s → F₂) :=
    (Equiv.piCongrLeft' (fun _ ↦ Fin s → F₁) eι).trans (Equiv.piCongrRight fun _ ↦ gWord)
  have hgCode_apply : ∀ (x : ι₁ → Fin s → F₁) (i : ι₂) (j : Fin s),
      gCode x i j = eF (x (eι.symm i) j) := fun _ _ _ ↦ rfl
  have hcode_mem : ∀ x : ι₁ → Fin s → F₁,
      gCode x ∈ (foldedReedSolomonCode s (eF γ) (fun i ↦ eF (α (eι.symm i))) k :
        Set (ι₂ → Fin s → F₂)) ↔
        x ∈ (foldedReedSolomonCode s γ α k : Set (ι₁ → Fin s → F₁)) := fun x ↦ by
    rw [SetLike.mem_coe, SetLike.mem_coe]
    exact mem_foldedReedSolomonCode_congr eι eF x
  have hcard_eq : Fintype.card ι₂ = Fintype.card ι₁ := Fintype.card_congr eι.symm
  rw [isListRecoverable_iff, isListRecoverable_iff]
  constructor
  · intro h S hS
    let T : ι₂ → Finset (Fin s → F₂) := fun i ↦ (S (eι.symm i)).image gWord
    have hT : ∀ i : ι₂, (T i).card = ℓ := fun i ↦ by
      rw [Finset.card_image_of_injective _ gWord.injective, hS (eι.symm i)]
    have himg :
        ((foldedReedSolomonCode s γ α k : Set (ι₁ → Fin s → F₁)) ∩ listRecoveryBall ρ S) =
          gCode ⁻¹'
            ((foldedReedSolomonCode s (eF γ) (fun i ↦ eF (α (eι.symm i))) k :
              Set (ι₂ → Fin s → F₂)) ∩ listRecoveryBall ρ T) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, hcode_mem x, mem_listRecoveryBall,
        agreementFinset_def, hcard_eq]
      have hcard_agr :
          (Finset.univ.filter fun i : ι₁ ↦ x i ∈ S i).card =
            (Finset.univ.filter fun j : ι₂ ↦ gCode x j ∈ T j).card := by
        refine Finset.card_bij (fun i _ ↦ eι i) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ eι.injective h)
          (fun j hj ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact Finset.mem_image.mpr
            ⟨x i, by simpa only [Equiv.symm_apply_apply] using hi, by
              ext s₀; simp [hgCode_apply, gWord]⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, Finset.mem_image] at hj
          obtain ⟨w, hw, hwg⟩ := hj
          refine ⟨eι.symm j, ?_, eι.apply_symm_apply j⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hw_eq : w = x (eι.symm j) := gWord.injective (by
            ext s₀
            simpa [hgCode_apply, gWord] using congrFun hwg s₀)
          exact hw_eq ▸ hw
      simp only [hcard_agr]
    rw [himg]
    calc
      (gCode ⁻¹' ((foldedReedSolomonCode s (eF γ) (fun i ↦ eF (α (eι.symm i))) k :
          Set (ι₂ → Fin s → F₂)) ∩ listRecoveryBall ρ T)).encard
          = (gCode '' (gCode ⁻¹' ((foldedReedSolomonCode s (eF γ)
              (fun i ↦ eF (α (eι.symm i))) k :
              Set (ι₂ → Fin s → F₂)) ∩ listRecoveryBall ρ T))).encard :=
            (gCode.injective.encard_image _).symm
      _ = ((foldedReedSolomonCode s (eF γ) (fun i ↦ eF (α (eι.symm i))) k :
          Set (ι₂ → Fin s → F₂)) ∩ listRecoveryBall ρ T).encard := by
            rw [Set.image_preimage_eq _ gCode.surjective]
      _ ≤ L := h T hT
  · intro h T hT
    let S : ι₁ → Finset (Fin s → F₁) := fun i ↦ (T (eι i)).image gWord.symm
    have hS : ∀ i : ι₁, (S i).card = ℓ := fun i ↦ by
      rw [Finset.card_image_of_injective _ gWord.symm.injective, hT (eι i)]
    have himg :
        ((foldedReedSolomonCode s (eF γ) (fun i ↦ eF (α (eι.symm i))) k :
            Set (ι₂ → Fin s → F₂)) ∩ listRecoveryBall ρ T) =
          gCode '' ((foldedReedSolomonCode s γ α k : Set (ι₁ → Fin s → F₁)) ∩
            listRecoveryBall ρ S) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_image]
      constructor
      · rintro ⟨hyC, hyB⟩
        refine ⟨gCode.symm y, ⟨(hcode_mem (gCode.symm y)).mp ?_, ?_⟩, gCode.apply_symm_apply y⟩
        · simpa using hyC
        · rw [mem_listRecoveryBall] at hyB ⊢
          rw [hcard_eq] at hyB
          have hcard_agr :
              (Finset.univ.filter fun j : ι₂ ↦ y j ∈ T j).card =
                (Finset.univ.filter fun i : ι₁ ↦ gCode.symm y i ∈ S i).card := by
            refine Finset.card_bij (fun j _ ↦ eι.symm j) (fun j hj ↦ ?_)
              (fun j₁ _ j₂ _ h ↦ eι.symm.injective h) (fun i hi ↦ ?_)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_image]
                at hj ⊢
              refine ⟨y j, by simpa using hj, ?_⟩
              ext s₀
              simp [gWord, gCode]
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_image]
                at hi ⊢
              obtain ⟨w, hw, hwg⟩ := hi
              refine ⟨eι i, ?_, eι.symm_apply_apply i⟩
              have hw_eq : w = y (eι i) := gWord.symm.injective (by
                ext s₀
                have := congrFun hwg s₀
                simpa [gWord, gCode, hgCode_apply] using this)
              simpa [hw_eq] using hw
          simpa [agreementFinset_def, hcard_agr] using hyB
      · rintro ⟨x, ⟨hxC, hxB⟩, rfl⟩
        refine ⟨(hcode_mem x).mpr hxC, ?_⟩
        rw [mem_listRecoveryBall] at hxB ⊢
        rw [hcard_eq]
        have hcard_agr :
            (Finset.univ.filter fun i : ι₁ ↦ x i ∈ S i).card =
              (Finset.univ.filter fun j : ι₂ ↦ gCode x j ∈ T j).card := by
          refine Finset.card_bij (fun i _ ↦ eι i) (fun i hi ↦ ?_)
            (fun i₁ _ i₂ _ h ↦ eι.injective h) (fun j hj ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_image]
              at hi ⊢
            obtain ⟨w, hw, hwg⟩ := hi
            have hw_eq : w = gWord (x i) := by
              have h1 := congrArg gWord hwg
              simpa [Equiv.apply_symm_apply] using h1
            have hgx : gCode x (eι i) = gWord (x i) := by
              ext s₀
              simp [hgCode_apply, gWord]
            rw [hgx, ← hw_eq]
            exact hw
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_image]
              at hj ⊢
            refine ⟨eι.symm j, ⟨gCode x j, ?_, ?_⟩, eι.apply_symm_apply j⟩
            · simpa only [Equiv.apply_symm_apply] using hj
            · ext s₀
              simp [gWord, hgCode_apply]
        simpa [agreementFinset_def, hcard_agr] using hxB
    rw [himg, gCode.injective.encard_image]
    exact h S hS

end TransportAndSanity

/-! ### Universe-Level Invariance -/

section UniverseInvariance

/-- `TightListRecoveryConjecture` transfers cleanly from any universe pair `(u₁, v₁)` to any other
universe pair `(u₂, v₂)` because every finite index type `ι` and finite field `F` embeds
isomorphically into `ULift (Fin n)` and `ULift {k : ℕ // k < m}`. -/
theorem TightListRecoveryConjecture.transfer_univ.{u₁, v₁, u₂, v₂}
    (h : TightListRecoveryConjecture.{u₁, v₁}) : TightListRecoveryConjecture.{u₂, v₂} := by
  rw [tightListRecoveryConjecture_iff] at h ⊢
  intro ε R ℓ a L hε hℓ ha hLa hR
  obtain ⟨C, hC, hC_spec⟩ := h hε hℓ ha hLa hR
  refine ⟨C, hC, fun {s} hs ↦ ?_⟩
  obtain ⟨N₀, hN₀, hN₀_spec⟩ := hC_spec hs
  refine ⟨N₀, hN₀, fun {ι F} _ _ _ _ {k} {γ} {α} hn hka hrate hγ hα ↦ ?_⟩
  classical
  obtain ⟨m, ⟨eF0⟩⟩ := Finite.exists_equiv_fin F
  let ι₁ : Type u₁ := ULift.{u₁, 0} (Fin (Fintype.card ι))
  let F₁ : Type v₁ := ULift.{v₁, 0} {x : ℕ // x < m}
  let eι : ι₁ ≃ ι := Equiv.ulift.trans (Fintype.equivFin ι).symm
  let eSub : {x : ℕ // x < m} ≃ Fin m :=
    ⟨fun x ↦ ⟨x.val, x.property⟩, fun x ↦ ⟨x.val, x.isLt⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eFEquiv : F₁ ≃ F :=
    (Equiv.ulift.trans eSub).trans eF0.symm
  let _ : Field F₁ := eFEquiv.field
  let _ : Finite F₁ := Finite.of_equiv F eFEquiv.symm
  let _ : DecidableEq F₁ := Classical.decEq F₁
  let eF : F₁ ≃+* F :=
    { toEquiv := eFEquiv
      map_add' := fun x y ↦ by
        change eFEquiv (eFEquiv.symm (eFEquiv x + eFEquiv y)) = eFEquiv x + eFEquiv y
        exact eFEquiv.apply_symm_apply _
      map_mul' := fun x y ↦ by
        change eFEquiv (eFEquiv.symm (eFEquiv x * eFEquiv y)) = eFEquiv x * eFEquiv y
        exact eFEquiv.apply_symm_apply _ }
  let γ₁ : F₁ˣ := Units.map eF.symm.toMonoidHom γ
  let α₁ : ι₁ → F₁ := fun i ↦ eF.symm (α (eι i))
  have hn₁ : N₀ ≤ Fintype.card ι₁ := by
    simpa [Fintype.card_congr eι] using hn
  have hrate₁ : (k : ℝ) / ((s * Fintype.card ι₁ : ℕ) : ℝ) = R := by
    simpa [Fintype.card_congr eι] using hrate
  have hγ₁ : Subgroup.zpowers γ₁ = ⊤ := zpowers_map_units_ringEquiv_eq_top eF.symm hγ
  have hα₁ : IsAppropriateEvalPoints s (γ₁ : F₁) α₁ := by
    have h1 := (isAppropriateEvalPoints_congr eι.symm eF.symm (γ := (γ : F)) (α := α)).mpr hα
    simpa [γ₁, α₁] using h1
  have hrec₁ := hN₀_spec (ι := ι₁) (F := F₁) hn₁ hka hrate₁ hγ₁ hα₁
  have hcongr := (isListRecoverable_foldedReedSolomonCode_congr eι eF (s := s) (k := k)
    (γ := (γ₁ : F₁)) (α := α₁)
    (ρ := (((L : ℝ) + 1 - (ℓ : ℝ)) / ((L : ℝ) + 1)) * (1 - (a : ℝ) * R / ((a : ℝ) - 1)) - ε)
    (ℓ := ℓ) (L := L)).mpr hrec₁
  have hγ_eq : eF (γ₁ : F₁) = (γ : F) := by simp [γ₁]
  have hα_eq : (fun i ↦ eF (α₁ (eι.symm i))) = α := by
    ext i
    simp [α₁]
  simpa [hγ_eq, hα_eq] using hcongr

/-- `TightListRecoveryConjecture` is completely independent of universe levels `u` and `v`. -/
theorem tightListRecoveryConjecture_iff_univ.{u₁, v₁, u₂, v₂} :
    TightListRecoveryConjecture.{u₁, v₁} ↔ TightListRecoveryConjecture.{u₂, v₂} :=
  ⟨fun h ↦ h.transfer_univ, fun h ↦ h.transfer_univ⟩

end UniverseInvariance

end InformationTheory

end
