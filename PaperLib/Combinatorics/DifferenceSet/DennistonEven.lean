module

public import PaperLib.Combinatorics.DifferenceSet.Defs
public import PaperLib.Combinatorics.FiniteFieldIncidence.DennistonArc

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace

/-!
# Characteristic-Two Elementary Abelian Denniston Partial Difference Sets

This module formalizes Denniston's (1969) elementary abelian projective-cone partial difference
sets over a finite field `F` of characteristic `2`, together with the universal Denniston
discriminant identity reused across all three Denniston families:

1. **General Denniston discriminant identity**:
   `pdsDiscriminant_denniston` proves `Δ = (q * m) ^ 2` for any Denniston parameter tuple with
   `2 ≤ m ≤ q`.
2. **Elementary abelian Denniston projective-cone PDSs** (Denniston 1969):
   over a finite field `F` of characteristic `2`, given an anisotropic binary quadratic form
   `Q_θ(x, y) = x ^ 2 + x * y + θ * y ^ 2` (`Algebra.trace (ZMod 2) F θ = 1`, reused directly
   from `PaperLib.Combinatorics.FiniteFieldIncidence.DennistonArc`) and a `ZMod 2`-subspace
   `H : Submodule (ZMod 2) F` of cardinality `m ≥ 2`, the projective cone
   `dennistonConeFinset θ H = {(c, c * a, c * b) | c ≠ 0, Q_θ(a, b) ∈ H}` (and its
   symmetric-form counterpart `dennistonSymConeFinset b H` using `x ^ 2 + b * x * y + y ^ 2`) is
   a Type II regular partial difference set in `F × (F × F)` with Denniston parameters
   `(q ^ 3, ((q + 1) * (m - 1) + 1) * (q - 1), q - m + ((q + 1) * (m - 1) + 1) * (m - 2),
   ((q + 1) * (m - 1) + 1) * (m - 1))` and discriminant `(q * m) ^ 2`. We also construct the
   involutive coordinate-swap automorphism `dennistonSwapAddAut` stabilizing the symmetric cone.

## Main declarations

- `Finset.pdsDiscriminant_denniston`, `Finset.isSquare_pdsDiscriminant_denniston`: discriminant
  identity `Δ = (q * m) ^ 2` for general Denniston parameters.
- `Finset.dennistonConeFinset`, `Finset.card_dennistonConeFinset`,
  `Finset.isPartialDifferenceSet_dennistonConeFinset`,
  `Finset.isRegularPDS_dennistonConeFinset`, `Finset.isTypeIIPDS_dennistonConeFinset`,
  `Finset.isTypeIIPDS_dennistonConeFinset_pow_two`: elementary abelian Denniston projective-cone
  PDSs and their `2 ^ m`, `2 ^ r` specialization.
- `Finset.dennistonSymQuadForm`, `Finset.dennistonSymConeFinset`,
  `Finset.isTypeIIPDS_dennistonSymConeFinset`, `Finset.dennistonSwapAddAut`,
  `Finset.map_dennistonSwapAddAut_dennistonSymConeFinset`: symmetric-form Denniston cone and its
  coordinate-swap stabilizer automorphism.
-/

@[expose] public section

open FiniteFieldIncidence

namespace Finset

/-! ### 1. General Denniston Discriminant Identity -/

section DennistonDiscriminant

/-- The PDS discriminant of Denniston parameters with field size `q` and subgroup size `m`
(`2 ≤ m ≤ q`) equals `(q * m) ^ 2`. -/
theorem pdsDiscriminant_denniston {q m : ℕ} (hm : 2 ≤ m) (hmq : m ≤ q) :
    pdsDiscriminant (((q + 1) * (m - 1) + 1) * (q - 1))
      (q - m + ((q + 1) * (m - 1) + 1) * (m - 2))
      (((q + 1) * (m - 1) + 1) * (m - 1)) = ((q : ℤ) * m) ^ 2 := by
  have hm1 : 1 ≤ m := by omega
  have hq1 : 1 ≤ q := by omega
  rw [pdsDiscriminant_def]
  zify [hm, hm1, hq1, hmq]
  ring

/-- Every Denniston parameter tuple with `2 ≤ m ≤ q` has a square PDS discriminant. -/
theorem isSquare_pdsDiscriminant_denniston {q m : ℕ} (hm : 2 ≤ m) (hmq : m ≤ q) :
    IsSquare (pdsDiscriminant (((q + 1) * (m - 1) + 1) * (q - 1))
      (q - m + ((q + 1) * (m - 1) + 1) * (m - 2))
      (((q + 1) * (m - 1) + 1) * (m - 1))) :=
  ⟨(q : ℤ) * m, by rw [pdsDiscriminant_denniston hm hmq, sq]⟩

end DennistonDiscriminant

/-! ### 2. Characteristic-Two Elementary Abelian Denniston PDSs -/

section EvenElementaryAbelian

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The Denniston projective cone in `F × (F × F)` associated with `θ : F` and a `ZMod 2`-submodule
`H : Submodule (ZMod 2) F`:
`D = {(c, x, y) | c ≠ 0 ∧ dennistonQuadForm θ (c⁻¹ * x, c⁻¹ * y) ∈ H}`. -/
def dennistonConeFinset [Algebra (ZMod 2) F] (θ : F) (H : Submodule (ZMod 2) F)
    [DecidablePred (· ∈ H)] : Finset (F × (F × F)) :=
  (univ : Finset (F × (F × F))).filter fun p ↦
    p.1 ≠ 0 ∧ dennistonQuadForm θ (p.1⁻¹ * p.2.1, p.1⁻¹ * p.2.2) ∈ H

lemma dennistonConeFinset_def [Algebra (ZMod 2) F] (θ : F) (H : Submodule (ZMod 2) F)
    [DecidablePred (· ∈ H)] :
    dennistonConeFinset θ H = (univ : Finset (F × (F × F))).filter fun p ↦
      p.1 ≠ 0 ∧ dennistonQuadForm θ (p.1⁻¹ * p.2.1, p.1⁻¹ * p.2.2) ∈ H := rfl

@[simp, grind =]
lemma mem_dennistonConeFinset_iff [Algebra (ZMod 2) F] (θ : F) (H : Submodule (ZMod 2) F)
    [DecidablePred (· ∈ H)] (p : F × (F × F)) :
    p ∈ dennistonConeFinset θ H ↔
      p.1 ≠ 0 ∧ dennistonQuadForm θ (p.1⁻¹ * p.2.1, p.1⁻¹ * p.2.2) ∈ H := by
  simp only [dennistonConeFinset, mem_filter, mem_univ, true_and]

lemma zero_notMem_dennistonConeFinset [Algebra (ZMod 2) F] (θ : F) (H : Submodule (ZMod 2) F)
    [DecidablePred (· ∈ H)] :
    (0 : F × (F × F)) ∉ dennistonConeFinset θ H := by
  simp

lemma isNegClosed_dennistonConeFinset [Algebra (ZMod 2) F] (θ : F) (H : Submodule (ZMod 2) F)
    [DecidablePred (· ∈ H)] :
    (dennistonConeFinset θ H).IsNegClosed := by
  intro p hp
  rw [mem_dennistonConeFinset_iff] at hp ⊢
  refine ⟨neg_ne_zero.mpr hp.1, ?_⟩
  have h1 : (-p.1)⁻¹ * -p.2.1 = p.1⁻¹ * p.2.1 := by rw [inv_neg, neg_mul_neg]
  have h2 : (-p.1)⁻¹ * -p.2.2 = p.1⁻¹ * p.2.2 := by rw [inv_neg, neg_mul_neg]
  simpa [h1, h2] using hp.2

omit [DecidableEq F] in
private lemma card_dennistonAffineSet_finset [Algebra (ZMod 2) F] {θ : F}
    (hθ : Algebra.trace (ZMod 2) F θ = 1) (H : Submodule (ZMod 2) F) [DecidablePred (· ∈ H)] :
    #((univ : Finset (F × F)).filter fun w ↦ dennistonQuadForm θ w ∈ H) =
      (Fintype.card F + 1) * (Nat.card H - 1) + 1 := by
  have hnat := natCard_dennistonAffineSet hθ H
  have hfin : #((univ : Finset (F × F)).filter fun w ↦ dennistonQuadForm θ w ∈ H) =
      Nat.card (dennistonAffineSet θ H) := by
    let e : {w : F × F // dennistonQuadForm θ w ∈ H} ≃ dennistonAffineSet θ H :=
      Equiv.subtypeEquivRight fun _ ↦ Iff.rfl
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  rw [hfin, hnat, Nat.card_eq_fintype_card (α := F)]
  have hH1 : 1 ≤ Nat.card H := Nat.card_pos
  zify [hH1]
  ring

/-- Cardinality of `dennistonConeFinset θ H`:
`#(dennistonConeFinset θ H) = ((|F| + 1) * (|H| - 1) + 1) * (|F| - 1)`. -/
theorem card_dennistonConeFinset [Algebra (ZMod 2) F] {θ : F}
    (hθ : Algebra.trace (ZMod 2) F θ = 1) (H : Submodule (ZMod 2) F) [DecidablePred (· ∈ H)] :
    #(dennistonConeFinset θ H) =
      ((Fintype.card F + 1) * (Nat.card H - 1) + 1) * (Fintype.card F - 1) := by
  let A : Finset (F × F) := (univ : Finset (F × F)).filter fun w ↦ dennistonQuadForm θ w ∈ H
  have hbij : #(dennistonConeFinset θ H) = #(A ×ˢ (univ : Finset F).erase 0) := by
    refine card_bij (fun p _ ↦ ((p.1⁻¹ * p.2.1, p.1⁻¹ * p.2.2), p.1)) ?_ ?_ ?_
    · intro p hp
      rw [mem_dennistonConeFinset_iff] at hp
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hp.2⟩,
        mem_erase.mpr ⟨hp.1, mem_univ _⟩⟩
    · intro p₁ hp₁ p₂ hp₂ h
      rw [mem_dennistonConeFinset_iff] at hp₁ hp₂
      have hc : p₁.1 = p₂.1 := (Prod.ext_iff.mp h).2
      have hw := (Prod.ext_iff.mp h).1
      have h1 : p₁.2.1 = p₂.2.1 :=
        mul_left_cancel₀ (inv_ne_zero hp₁.1) (by rw [← hc] at hw; exact (Prod.ext_iff.mp hw).1)
      have h2 : p₁.2.2 = p₂.2.2 :=
        mul_left_cancel₀ (inv_ne_zero hp₁.1) (by rw [← hc] at hw; exact (Prod.ext_iff.mp hw).2)
      exact Prod.ext hc (Prod.ext h1 h2)
    · rintro ⟨⟨a, b⟩, c⟩ h
      rw [mem_product, mem_filter, mem_erase] at h
      refine ⟨(c, (c * a, c * b)), ?_, ?_⟩
      · rw [mem_dennistonConeFinset_iff]
        refine ⟨h.2.1, ?_⟩
        simpa [inv_mul_cancel_left₀ h.2.1] using h.1.2
      · simp [inv_mul_cancel_left₀ h.2.1]
  rw [hbij, card_product, card_erase_of_mem (mem_univ (0 : F)), card_univ,
    card_dennistonAffineSet_finset hθ H]

omit [DecidableEq F] in
private lemma card_affineLine_filter_denniston [Algebra (ZMod 2) F] {θ : F}
    (hθ : Algebra.trace (ZMod 2) F θ = 1) (H : Submodule (ZMod 2) F) [DecidablePred (· ∈ H)]
    (u : F × F) {v : F × F} (hv : v ≠ 0) :
    #((univ : Finset F).filter fun t ↦ dennistonQuadForm θ (u + t • v) ∈ H) = 0 ∨
      #((univ : Finset F).filter fun t ↦ dennistonQuadForm θ (u + t • v) ∈ H) = Nat.card H := by
  have hmem := natCard_affineLine_inter_dennistonAffineSet hθ H u hv
  have hparam_inj : Function.Injective (fun t : F ↦ u + t • v) := by
    intro t₁ t₂ h
    have hsub : (t₁ - t₂) • v = 0 := by rw [sub_smul, sub_eq_zero]; exact add_left_cancel h
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)
  have heq :
      {t : F // dennistonQuadForm θ (u + t • v) ∈ H} ≃
        ({u + t • v | t : F} ∩ dennistonAffineSet θ H : Set (F × F)) :=
    { toFun := fun ⟨t, ht⟩ ↦ ⟨u + t • v, ⟨⟨t, rfl⟩, ht⟩⟩
      invFun := fun p ↦ ⟨Classical.choose p.property.1, by
        have ht := Classical.choose_spec p.property.1
        change dennistonQuadForm θ (u + Classical.choose p.property.1 • v) ∈ H
        rw [ht]; exact p.property.2⟩
      left_inv := fun ⟨t, _⟩ ↦
        Subtype.ext <| hparam_inj <|
          Classical.choose_spec (⟨t, rfl⟩ : ∃ s : F, u + s • v = u + t • v)
      right_inv := fun p ↦ Subtype.ext (Classical.choose_spec p.property.1) }
  have hcard : #((univ : Finset F).filter fun t ↦ dennistonQuadForm θ (u + t • v) ∈ H) =
      Nat.card (({u + t • v | t : F} ∩ dennistonAffineSet θ H : Set (F × F))) := by
    rw [← Nat.card_congr heq, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  rw [hcard]
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem

omit [DecidableEq F] in
private lemma card_affineLine_filter_of_mem_denniston [Algebra (ZMod 2) F] {θ : F}
    (hθ : Algebra.trace (ZMod 2) F θ = 1) (H : Submodule (ZMod 2) F) [DecidablePred (· ∈ H)]
    {u v : F × F} (hv : v ≠ 0) (hu : dennistonQuadForm θ u ∈ H) :
    #((univ : Finset F).filter fun t ↦ dennistonQuadForm θ (u + t • v) ∈ H) = Nat.card H := by
  rcases card_affineLine_filter_denniston hθ H u hv with h0 | hH
  · exfalso
    have hmem : (0 : F) ∈ (univ : Finset F).filter fun t ↦ dennistonQuadForm θ (u + t • v) ∈ H := by
      simp [hu]
    exact (card_pos.mpr ⟨0, hmem⟩).ne' h0
  · exact hH

private lemma card_dennistonConeFinset_diff_c0 [Algebra (ZMod 2) F] {θ : F}
    (hθ : Algebra.trace (ZMod 2) F θ = 1) (H : Submodule (ZMod 2) F) [DecidablePred (· ∈ H)]
    {w : F × F} (hw : w ≠ 0) :
    addDiffCount (dennistonConeFinset θ H) (dennistonConeFinset θ H) (0, w) =
      ((Fintype.card F + 1) * (Nat.card H - 1) + 1) * (Nat.card H - 1) := by
  have hchar : CharP F 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  let A : Finset (F × F) := (univ : Finset (F × F)).filter fun p ↦ dennistonQuadForm θ p ∈ H
  have hAcard : #A = (Fintype.card F + 1) * (Nat.card H - 1) + 1 :=
    card_dennistonAffineSet_finset hθ H
  -- A pair `(p₁, p₂) ∈ D × D` satisfies `p₁ - p₂ = (0, w)` iff `p₁.1 = p₂.1 = c ≠ 0`,
  -- `u := c⁻¹ • p₂.2 ∈ A`, and `u + c⁻¹ • w ∈ A`. Setting `t = c⁻¹ ≠ 0`, for each `u ∈ A` there
  -- are `|H| - 1` nonzero `t` with `u + t • w ∈ A`.
  have hbij : addDiffCount (dennistonConeFinset θ H) (dennistonConeFinset θ H) (0, w) =
      #(A.sigma fun u ↦ ((univ : Finset F).erase 0).filter fun t ↦
        dennistonQuadForm θ (u + t • w) ∈ H) := by
    rw [addDiffCount_eq_card_filter_sub]
    refine card_bij
      (fun q _ ↦ ⟨(q.2.1⁻¹ * q.2.2.1, q.2.1⁻¹ * q.2.2.2), q.2.1⁻¹⟩) ?_ ?_ ?_
    · rintro ⟨⟨c₁, x₁, y₁⟩, ⟨c₂, x₂, y₂⟩⟩ hq
      rw [mem_filter, mem_product, mem_dennistonConeFinset_iff, mem_dennistonConeFinset_iff] at hq
      rcases hq with ⟨⟨⟨hc₁, hQ₁⟩, ⟨hc₂, hQ₂⟩⟩, hsub⟩
      have hceq : c₁ = c₂ := sub_eq_zero.mp (congrArg Prod.fst hsub)
      subst hceq
      have hx : x₁ = x₂ + w.1 := eq_add_of_sub_eq' (congrArg (fun p ↦ p.2.1) hsub)
      have hy : y₁ = y₂ + w.2 := eq_add_of_sub_eq' (congrArg (fun p ↦ p.2.2) hsub)
      refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hQ₂⟩,
        mem_filter.mpr ⟨mem_erase.mpr ⟨inv_ne_zero hc₁, mem_univ _⟩, ?_⟩⟩
      have hcoord : (c₁⁻¹ * x₂, c₁⁻¹ * y₂) + c₁⁻¹ • w = (c₁⁻¹ * x₁, c₁⁻¹ * y₁) := by
        ext <;> simp [hx, hy, mul_add]
      rwa [hcoord]
    · rintro ⟨⟨c₁, x₁, y₁⟩, ⟨c₂, x₂, y₂⟩⟩ h₁ ⟨⟨c₁', x₁', y₁'⟩, ⟨c₂', x₂', y₂'⟩⟩ h₂ hEq
      rw [mem_filter, mem_product, mem_dennistonConeFinset_iff,
        mem_dennistonConeFinset_iff] at h₁ h₂
      have hc₁₂ : c₁ = c₂ := sub_eq_zero.mp (congrArg Prod.fst h₁.2)
      have hc₁₂' : c₁' = c₂' := sub_eq_zero.mp (congrArg Prod.fst h₂.2)
      have hfst : (c₂⁻¹ * x₂, c₂⁻¹ * y₂) = (c₂'⁻¹ * x₂', c₂'⁻¹ * y₂') := by
        simpa using congrArg Sigma.fst hEq
      have hsnd : c₂⁻¹ = c₂'⁻¹ := by
        have := congrArg Sigma.snd hEq
        simpa using this
      have hc₂ : c₂ = c₂' := inv_injective hsnd
      subst hc₂ hc₁₂ hc₁₂'
      have hx₂ : x₂ = x₂' := mul_left_cancel₀ (inv_ne_zero h₁.1.1.1) (congrArg Prod.fst hfst)
      have hy₂ : y₂ = y₂' := mul_left_cancel₀ (inv_ne_zero h₁.1.1.1) (congrArg Prod.snd hfst)
      have hx₁ : x₁ = x₁' := by
        have ha : x₁ - x₂ = w.1 := congrArg (fun p ↦ p.2.1) h₁.2
        have hb : x₁' - x₂' = w.1 := congrArg (fun p ↦ p.2.1) h₂.2
        rw [← hx₂] at hb; exact sub_left_inj.mp (ha.trans hb.symm)
      have hy₁ : y₁ = y₁' := by
        have ha : y₁ - y₂ = w.2 := congrArg (fun p ↦ p.2.2) h₁.2
        have hb : y₁' - y₂' = w.2 := congrArg (fun p ↦ p.2.2) h₂.2
        rw [← hy₂] at hb; exact sub_left_inj.mp (ha.trans hb.symm)
      subst hx₁ hy₁ hx₂ hy₂; rfl
    · rintro ⟨⟨a, b⟩, t⟩ h
      rw [mem_sigma, mem_filter, mem_filter, mem_erase] at h
      rcases h with ⟨⟨_, hab⟩, ⟨⟨ht0, _⟩, hshift⟩⟩
      let c := t⁻¹
      have hc0 : c ≠ 0 := inv_ne_zero ht0
      refine ⟨((c, (c * a + w.1, c * b + w.2)), (c, (c * a, c * b))), ?_, ?_⟩
      · rw [mem_filter, mem_product, mem_dennistonConeFinset_iff, mem_dennistonConeFinset_iff]
        refine ⟨⟨⟨hc0, ?_⟩, ⟨hc0, ?_⟩⟩, ?_⟩
        · have hrew : (c⁻¹ * (c * a + w.1), c⁻¹ * (c * b + w.2)) = (a, b) + t • w := by
            ext <;> simp [c, mul_add, mul_inv_cancel_left₀ ht0]
          rwa [hrew]
        · simpa [inv_mul_cancel_left₀ hc0] using hab
        · ext <;> simp
      · refine Sigma.ext ?_ (heq_of_eq (inv_inv t))
        ext <;> simp [inv_mul_cancel_left₀ hc0]
  rw [hbij, card_sigma]
  have hconst : ∀ u ∈ A,
      #(((univ : Finset F).erase 0).filter fun t ↦ dennistonQuadForm θ (u + t • w) ∈ H) =
        Nat.card H - 1 := by
    intro u hu
    have huH : dennistonQuadForm θ u ∈ H := (mem_filter.mp hu).2
    have htot := card_affineLine_filter_of_mem_denniston hθ H hw huH
    have h0 : (0 : F) ∈ (univ : Finset F).filter fun t ↦ dennistonQuadForm θ (u + t • w) ∈ H := by
      simp [huH]
    have herase : ((univ : Finset F).erase 0).filter (fun t ↦ dennistonQuadForm θ (u + t • w) ∈ H) =
        ((univ : Finset F).filter fun t ↦ dennistonQuadForm θ (u + t • w) ∈ H).erase 0 := by
      ext t; simp [and_comm]
    rw [herase, card_erase_of_mem h0, htot]
  rw [sum_congr rfl hconst, sum_const, smul_eq_mul, hAcard]

private lemma card_dennistonConeFinset_diff_c_ne_zero [Algebra (ZMod 2) F] {θ : F}
    (hθ : Algebra.trace (ZMod 2) F θ = 1) (H : Submodule (ZMod 2) F) [DecidablePred (· ∈ H)]
    (hH2 : 2 ≤ Nat.card H) {c : F} (hc : c ≠ 0) (w : F × F) :
    addDiffCount (dennistonConeFinset θ H) (dennistonConeFinset θ H) (c, c • w) =
      if dennistonQuadForm θ w ∈ H then
        Fintype.card F - Nat.card H +
          ((Fintype.card F + 1) * (Nat.card H - 1) + 1) * (Nat.card H - 2)
      else
        ((Fintype.card F + 1) * (Nat.card H - 1) + 1) * (Nat.card H - 1) := by
  have hchar : CharP F 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  let A : Finset (F × F) := (univ : Finset (F × F)).filter fun p ↦ dennistonQuadForm θ p ∈ H
  have hAcard : #A = (Fintype.card F + 1) * (Nat.card H - 1) + 1 :=
    card_dennistonAffineSet_finset hθ H
  -- Rescale `p₁ = (c * s, c * s • u₁)`, `p₂ = (c * (s + 1), c * (s + 1) • u₂)` with `s ≠ 0, 1`:
  -- `p₁ - p₂ = (c, c • w)` iff `s • u₁ + (s + 1) • u₂ = w`, i.e. `u₁ = w + (s + 1) • (u₂ + w)`.
  -- Letting `t = s + 1 ∈ F \ {0, 1}` (in char 2, `s = t + 1`), pairs correspond bijectively to
  -- `(u₂, t)` with `u₂ ∈ A`, `t ∈ F \ {0, 1}`, and `w + t • (u₂ + w) ∈ A`.
  have hbij : addDiffCount (dennistonConeFinset θ H) (dennistonConeFinset θ H) (c, c • w) =
      #(A.sigma fun u ↦ (((univ : Finset F).erase 0).erase 1).filter fun t ↦
        dennistonQuadForm θ (w + t • (u + w)) ∈ H) := by
    rw [addDiffCount_eq_card_filter_sub]
    refine card_bij
      (fun q _ ↦ ⟨(q.2.1⁻¹ * q.2.2.1, q.2.1⁻¹ * q.2.2.2), q.2.1 * q.1.1⁻¹⟩) ?_ ?_ ?_
    · rintro ⟨⟨c₁, x₁, y₁⟩, ⟨c₂, x₂, y₂⟩⟩ hq
      rw [mem_filter, mem_product, mem_dennistonConeFinset_iff, mem_dennistonConeFinset_iff] at hq
      rcases hq with ⟨⟨⟨hc₁, hQ₁⟩, ⟨hc₂, hQ₂⟩⟩, hsub⟩
      have hcdiff : c₁ + c₂ = c := by
        have := congrArg Prod.fst hsub; rwa [CharTwo.sub_eq_add] at this
      have ht0 : c₂ * c₁⁻¹ ≠ 0 := mul_ne_zero hc₂ (inv_ne_zero hc₁)
      have ht1 : c₂ * c₁⁻¹ ≠ 1 := by
        intro h1
        have hce : c₂ = c₁ := by
          have := congrArg (· * c₁) h1; rwa [inv_mul_cancel_right₀ hc₁, one_mul] at this
        rw [hce, CharTwo.add_self_eq_zero] at hcdiff
        exact hc hcdiff.symm
      have hx : x₁ + x₂ = c * w.1 := by
        have := congrArg (fun p ↦ p.2.1) hsub; rwa [CharTwo.sub_eq_add] at this
      have hy : y₁ + y₂ = c * w.2 := by
        have := congrArg (fun p ↦ p.2.2) hsub; rwa [CharTwo.sub_eq_add] at this
      refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hQ₂⟩,
        mem_filter.mpr ⟨mem_erase.mpr ⟨ht1, mem_erase.mpr ⟨ht0, mem_univ _⟩⟩, ?_⟩⟩
      have hcoord : w + (c₂ * c₁⁻¹) • ((c₂⁻¹ * x₂, c₂⁻¹ * y₂) + w) =
          (c₁⁻¹ * x₁, c₁⁻¹ * y₁) := by
        ext
        · change w.1 + c₂ * c₁⁻¹ * (c₂⁻¹ * x₂ + w.1) = c₁⁻¹ * x₁
          have hmul : c₁ * (w.1 + c₂ * c₁⁻¹ * (c₂⁻¹ * x₂ + w.1)) = x₁ := by
            have h1 : c₁ * (c₂ * c₁⁻¹ * (c₂⁻¹ * x₂)) = x₂ := by field_simp [hc₁, hc₂]
            have h2 : c₁ * (c₂ * c₁⁻¹ * w.1) = c₂ * w.1 := by field_simp [hc₁]
            calc
              c₁ * (w.1 + c₂ * c₁⁻¹ * (c₂⁻¹ * x₂ + w.1))
                = c₁ * w.1 + c₁ * (c₂ * c₁⁻¹ * (c₂⁻¹ * x₂)) + c₁ * (c₂ * c₁⁻¹ * w.1) := by ring
              _ = c₁ * w.1 + x₂ + c₂ * w.1 := by rw [h1, h2]
              _ = (c₁ + c₂) * w.1 + x₂ := by ring
              _ = x₁ + (x₂ + x₂) := by rw [hcdiff, ← hx]; ring
              _ = x₁ := by rw [CharTwo.add_self_eq_zero, add_zero]
          exact mul_left_cancel₀ hc₁ (hmul.trans (mul_inv_cancel_left₀ hc₁ x₁).symm)
        · change w.2 + c₂ * c₁⁻¹ * (c₂⁻¹ * y₂ + w.2) = c₁⁻¹ * y₁
          have hmul : c₁ * (w.2 + c₂ * c₁⁻¹ * (c₂⁻¹ * y₂ + w.2)) = y₁ := by
            have h1 : c₁ * (c₂ * c₁⁻¹ * (c₂⁻¹ * y₂)) = y₂ := by field_simp [hc₁, hc₂]
            have h2 : c₁ * (c₂ * c₁⁻¹ * w.2) = c₂ * w.2 := by field_simp [hc₁]
            calc
              c₁ * (w.2 + c₂ * c₁⁻¹ * (c₂⁻¹ * y₂ + w.2))
                = c₁ * w.2 + c₁ * (c₂ * c₁⁻¹ * (c₂⁻¹ * y₂)) + c₁ * (c₂ * c₁⁻¹ * w.2) := by ring
              _ = c₁ * w.2 + y₂ + c₂ * w.2 := by rw [h1, h2]
              _ = (c₁ + c₂) * w.2 + y₂ := by ring
              _ = y₁ + (y₂ + y₂) := by rw [hcdiff, ← hy]; ring
              _ = y₁ := by rw [CharTwo.add_self_eq_zero, add_zero]
          exact mul_left_cancel₀ hc₁ (hmul.trans (mul_inv_cancel_left₀ hc₁ y₁).symm)
      rwa [hcoord]
    · rintro ⟨⟨c₁, x₁, y₁⟩, ⟨c₂, x₂, y₂⟩⟩ h₁ ⟨⟨c₁', x₁', y₁'⟩, ⟨c₂', x₂', y₂'⟩⟩ h₂ hEq
      rw [mem_filter, mem_product, mem_dennistonConeFinset_iff,
        mem_dennistonConeFinset_iff] at h₁ h₂
      have hcd₁ : c₁ + c₂ = c := by
        have := congrArg Prod.fst h₁.2; rwa [CharTwo.sub_eq_add] at this
      have hcd₂ : c₁' + c₂' = c := by
        have := congrArg Prod.fst h₂.2; rwa [CharTwo.sub_eq_add] at this
      have hfst : (c₂⁻¹ * x₂, c₂⁻¹ * y₂) = (c₂'⁻¹ * x₂', c₂'⁻¹ * y₂') := by
        simpa using congrArg Sigma.fst hEq
      have hsnd : c₂ * c₁⁻¹ = c₂' * c₁'⁻¹ := by
        have := congrArg Sigma.snd hEq; simpa using this
      have hcross : c₂ * c₁' = c₂' * c₁ := by
        have hmul := congrArg (· * (c₁ * c₁')) hsnd
        have hl : c₂ * c₁⁻¹ * (c₁ * c₁') = c₂ * c₁' := by field_simp [h₁.1.1.1]
        have hr : c₂' * c₁'⁻¹ * (c₁ * c₁') = c₂' * c₁ := by field_simp [h₂.1.1.1]
        rwa [hl, hr] at hmul
      have hc₁ : c₁ = c₁' := by
        have hsum : c * c₁' = c * c₁ := by
          calc
            c * c₁' = (c₁ + c₂) * c₁' := by rw [hcd₁]
            _ = c₁ * c₁' + c₂ * c₁' := by ring
            _ = c₁ * c₁' + c₂' * c₁ := by rw [hcross]
            _ = (c₁' + c₂') * c₁ := by ring
            _ = c * c₁ := by rw [hcd₂]
        exact (mul_left_cancel₀ hc hsum).symm
      have hc₂ : c₂ = c₂' := add_left_cancel (by rw [hcd₁, ← hcd₂, hc₁])
      subst hc₁ hc₂
      have hx₂ : x₂ = x₂' := mul_left_cancel₀ (inv_ne_zero h₁.1.2.1) (congrArg Prod.fst hfst)
      have hy₂ : y₂ = y₂' := mul_left_cancel₀ (inv_ne_zero h₁.1.2.1) (congrArg Prod.snd hfst)
      have hx₁ : x₁ = x₁' := by
        have ha : x₁ - x₂ = c * w.1 := congrArg (fun p ↦ p.2.1) h₁.2
        have hb : x₁' - x₂' = c * w.1 := congrArg (fun p ↦ p.2.1) h₂.2
        rw [← hx₂] at hb; exact sub_left_inj.mp (ha.trans hb.symm)
      have hy₁ : y₁ = y₁' := by
        have ha : y₁ - y₂ = c * w.2 := congrArg (fun p ↦ p.2.2) h₁.2
        have hb : y₁' - y₂' = c * w.2 := congrArg (fun p ↦ p.2.2) h₂.2
        rw [← hy₂] at hb; exact sub_left_inj.mp (ha.trans hb.symm)
      subst hx₁ hy₁ hx₂ hy₂; rfl
    · rintro ⟨u, t⟩ h
      rw [mem_sigma, mem_filter, mem_filter, mem_erase, mem_erase] at h
      rcases h with ⟨⟨_, huH⟩, ⟨⟨ht1, ht0, _⟩, hshift⟩⟩
      have ht1' : 1 + t ≠ 0 := fun h0 ↦ ht1 (CharTwo.add_eq_zero.mp h0).symm
      let c₁ := c * (1 + t)⁻¹
      let c₂ := c * t * (1 + t)⁻¹
      have hc₁ : c₁ ≠ 0 := mul_ne_zero hc (inv_ne_zero ht1')
      have hc₂ : c₂ ≠ 0 := mul_ne_zero (mul_ne_zero hc ht0) (inv_ne_zero ht1')
      let u₁ := w + t • (u + w)
      refine ⟨((c₁, (c₁ * u₁.1, c₁ * u₁.2)), (c₂, (c₂ * u.1, c₂ * u.2))), ?_, ?_⟩
      · rw [mem_filter, mem_product, mem_dennistonConeFinset_iff, mem_dennistonConeFinset_iff]
        refine ⟨⟨⟨hc₁, ?_⟩, ⟨hc₂, ?_⟩⟩, ?_⟩
        · simpa only [inv_mul_cancel_left₀ hc₁] using hshift
        · simpa [inv_mul_cancel_left₀ hc₂] using huH
        · ext
          · change c₁ - c₂ = c
            rw [CharTwo.sub_eq_add]
            dsimp [c₁, c₂]; field_simp [ht1']
          · change c₁ * u₁.1 - c₂ * u.1 = c * w.1
            rw [CharTwo.sub_eq_add]
            dsimp [c₁, c₂, u₁]
            field_simp [ht1']
            calc
              w.1 + t * (u.1 + w.1) + t * u.1
                = (1 + t) * w.1 + (t + t) * u.1 := by ring
              _ = (1 + t) * w.1 := by rw [CharTwo.add_self_eq_zero, zero_mul, add_zero]
          · change c₁ * u₁.2 - c₂ * u.2 = c * w.2
            rw [CharTwo.sub_eq_add]
            dsimp [c₁, c₂, u₁]
            field_simp [ht1']
            calc
              w.2 + t * (u.2 + w.2) + t * u.2
                = (1 + t) * w.2 + (t + t) * u.2 := by ring
              _ = (1 + t) * w.2 := by rw [CharTwo.add_self_eq_zero, zero_mul, add_zero]
      · refine Sigma.ext (by ext <;> simp [inv_mul_cancel_left₀ hc₂]) ?_
        apply heq_of_eq
        dsimp [c₁, c₂]; field_simp [hc, ht1']
  rw [hbij, card_sigma]
  split_ifs with hwH
  · -- Case `w ∈ A`: split `u = w` (gives `|F| - 2`) vs `u ∈ A.erase w` (each gives `|H| - 2`).
    have hwA : w ∈ A := mem_filter.mpr ⟨mem_univ _, hwH⟩
    rw [← add_sum_erase A _ hwA]
    have hdiag : #((((univ : Finset F).erase 0).erase 1).filter fun t ↦
        dennistonQuadForm θ (w + t • (w + w)) ∈ H) = Fintype.card F - 2 := by
      have hww : w + w = 0 := by ext <;> exact CharTwo.add_self_eq_zero _
      have h10 : (1 : F) ∈ (univ : Finset F).erase 0 :=
        mem_erase.mpr ⟨one_ne_zero, mem_univ (1 : F)⟩
      simp only [hww, smul_zero, add_zero, hwH, filter_true,
        card_erase_of_mem h10, card_erase_of_mem (mem_univ (0 : F)), card_univ]
      omega
    have hoff : ∀ u ∈ A.erase w,
        #((((univ : Finset F).erase 0).erase 1).filter fun t ↦
          dennistonQuadForm θ (w + t • (u + w)) ∈ H) = Nat.card H - 2 := by
      intro u hu
      have huw : u + w ≠ 0 := fun h0 ↦ (mem_erase.mp hu).1 (CharTwo.add_eq_zero.mp h0)
      have huH : dennistonQuadForm θ u ∈ H := (mem_filter.mp (mem_erase.mp hu).2).2
      have htot := card_affineLine_filter_of_mem_denniston hθ H huw hwH
      have h0 : (0 : F) ∈ (univ : Finset F).filter fun t ↦
          dennistonQuadForm θ (w + t • (u + w)) ∈ H := by simp [hwH]
      have h1 : (1 : F) ∈ ((univ : Finset F).filter fun t ↦
          dennistonQuadForm θ (w + t • (u + w)) ∈ H).erase 0 := by
        refine mem_erase.mpr ⟨one_ne_zero, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        have hrew : w + (1 : F) • (u + w) = u := by
          rw [one_smul]
          ext
          · calc w.1 + (u.1 + w.1) = (w.1 + w.1) + u.1 := by ring
              _ = u.1 := by rw [CharTwo.add_self_eq_zero, zero_add]
          · calc w.2 + (u.2 + w.2) = (w.2 + w.2) + u.2 := by ring
              _ = u.2 := by rw [CharTwo.add_self_eq_zero, zero_add]
        rwa [hrew]
      have herase : (((univ : Finset F).erase 0).erase 1).filter
          (fun t ↦ dennistonQuadForm θ (w + t • (u + w)) ∈ H) =
          (((univ : Finset F).filter fun t ↦
            dennistonQuadForm θ (w + t • (u + w)) ∈ H).erase 0).erase 1 := by
        ext t; simp [and_assoc, and_left_comm, and_comm]
      rw [herase, card_erase_of_mem h1, card_erase_of_mem h0, htot]
      omega
    rw [hdiag, sum_congr rfl hoff, sum_const, card_erase_of_mem hwA, smul_eq_mul, hAcard]
    have hHle : Nat.card H ≤ Fintype.card F := by
      rw [← Nat.card_eq_fintype_card]; exact Nat.card_le_card_of_injective _ Subtype.val_injective
    have hA1 : 1 ≤ (Fintype.card F + 1) * (Nat.card H - 1) + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hF2 : 2 ≤ Fintype.card F := le_trans hH2 hHle
    zify [hF2, hH2, hHle, hA1]
    ring
  · -- Case `w ∉ A`: for every `u ∈ A`, `u + w ≠ 0`, `t = 1` hits `u ∈ A`, `t = 0` misses
    -- (`w ∉ A`), so `t ∈ F \ {0, 1}` gives `|H| - 1` hits!
    have hoff : ∀ u ∈ A,
        #((((univ : Finset F).erase 0).erase 1).filter fun t ↦
          dennistonQuadForm θ (w + t • (u + w)) ∈ H) = Nat.card H - 1 := by
      intro u hu
      have huH : dennistonQuadForm θ u ∈ H := (mem_filter.mp hu).2
      have huw : u + w ≠ 0 := fun h0 ↦ hwH (CharTwo.add_eq_zero.mp h0 ▸ huH)
      have h1 : (1 : F) ∈ (univ : Finset F).filter fun t ↦
          dennistonQuadForm θ (w + t • (u + w)) ∈ H := by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hrew : w + (1 : F) • (u + w) = u := by
          rw [one_smul]
          ext
          · calc w.1 + (u.1 + w.1) = (w.1 + w.1) + u.1 := by ring
              _ = u.1 := by rw [CharTwo.add_self_eq_zero, zero_add]
          · calc w.2 + (u.2 + w.2) = (w.2 + w.2) + u.2 := by ring
              _ = u.2 := by rw [CharTwo.add_self_eq_zero, zero_add]
        rwa [hrew]
      have htot : #((univ : Finset F).filter fun t ↦
          dennistonQuadForm θ (w + t • (u + w)) ∈ H) = Nat.card H := by
        rcases card_affineLine_filter_denniston hθ H w huw with h0 | hH
        · exact absurd h0 (card_pos.mpr ⟨1, h1⟩).ne'
        · exact hH
      have herase : (((univ : Finset F).erase 0).erase 1).filter
          (fun t ↦ dennistonQuadForm θ (w + t • (u + w)) ∈ H) =
          ((univ : Finset F).filter fun t ↦
            dennistonQuadForm θ (w + t • (u + w)) ∈ H).erase 1 := by
        ext t
        simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
        constructor
        · rintro ⟨⟨ht1, _⟩, htH⟩; exact ⟨ht1, htH⟩
        · rintro ⟨ht1, htH⟩
          refine ⟨⟨ht1, fun ht0 ↦ hwH ?_⟩, htH⟩
          simpa [ht0] using htH
      rw [herase, card_erase_of_mem h1, htot]
    rw [sum_congr rfl hoff, sum_const, smul_eq_mul, hAcard]

/-- **Denniston's theorem in `(F × (F × F), +)`**: for a finite field `F` of characteristic `2`,
`θ : F` with `Algebra.trace (ZMod 2) F θ = 1`, and a `ZMod 2`-subspace `H` of `F` with
`2 ≤ Nat.card H`, `dennistonConeFinset θ H` is an additive partial difference set with Denniston
parameters. -/
theorem isPartialDifferenceSet_dennistonConeFinset [Algebra (ZMod 2) F] {θ : F}
    (hθ : Algebra.trace (ZMod 2) F θ = 1) (H : Submodule (ZMod 2) F) [DecidablePred (· ∈ H)]
    (hH2 : 2 ≤ Nat.card H) :
    (dennistonConeFinset θ H).IsPartialDifferenceSet
      (Fintype.card F ^ 3)
      (((Fintype.card F + 1) * (Nat.card H - 1) + 1) * (Fintype.card F - 1))
      (Fintype.card F - Nat.card H +
        ((Fintype.card F + 1) * (Nat.card H - 1) + 1) * (Nat.card H - 2))
      (((Fintype.card F + 1) * (Nat.card H - 1) + 1) * (Nat.card H - 1)) := by
  refine ⟨by simp [pow_succ, mul_assoc], card_dennistonConeFinset hθ H, fun g hg0 ↦ ?_⟩
  rcases g with ⟨c, x, y⟩
  by_cases hc : c = 0
  · subst hc
    have hw : (x, y) ≠ 0 := fun h0 ↦ hg0 (Prod.ext rfl h0)
    have hnot : ((0 : F), (x, y)) ∉ dennistonConeFinset θ H := by simp
    exact ⟨fun hmem ↦ (hnot hmem).elim, fun _ ↦ card_dennistonConeFinset_diff_c0 hθ H hw⟩
  · have hrew : (c, (x, y)) = (c, c • (c⁻¹ * x, c⁻¹ * y)) := by
      ext <;> simp [mul_inv_cancel_left₀ hc]
    have hdiff := card_dennistonConeFinset_diff_c_ne_zero hθ H hH2 hc (c⁻¹ * x, c⁻¹ * y)
    rw [← hrew] at hdiff
    constructor
    · intro hmem
      have hQ : dennistonQuadForm θ (c⁻¹ * x, c⁻¹ * y) ∈ H :=
        ((mem_dennistonConeFinset_iff θ H _).mp hmem).2
      simpa only [hQ, ↓reduceIte] using hdiff
    · intro hnot
      have hQ : dennistonQuadForm θ (c⁻¹ * x, c⁻¹ * y) ∉ H :=
        fun h ↦ hnot ((mem_dennistonConeFinset_iff θ H _).mpr ⟨hc, h⟩)
      simpa only [hQ, ↓reduceIte] using hdiff

/-- `dennistonConeFinset θ H` is a regular partial difference set in `(F × (F × F), +)`. -/
theorem isRegularPDS_dennistonConeFinset [Algebra (ZMod 2) F] {θ : F}
    (hθ : Algebra.trace (ZMod 2) F θ = 1) (H : Submodule (ZMod 2) F) [DecidablePred (· ∈ H)]
    (hH2 : 2 ≤ Nat.card H) :
    (dennistonConeFinset θ H).IsRegularPDS
      (Fintype.card F ^ 3)
      (((Fintype.card F + 1) * (Nat.card H - 1) + 1) * (Fintype.card F - 1))
      (Fintype.card F - Nat.card H +
        ((Fintype.card F + 1) * (Nat.card H - 1) + 1) * (Nat.card H - 2))
      (((Fintype.card F + 1) * (Nat.card H - 1) + 1) * (Nat.card H - 1)) :=
  ⟨isPartialDifferenceSet_dennistonConeFinset hθ H hH2,
    zero_notMem_dennistonConeFinset θ H, isNegClosed_dennistonConeFinset θ H⟩

/-- `dennistonConeFinset θ H` is a Type II regular partial difference set in
`(F × (F × F), +)`. -/
theorem isTypeIIPDS_dennistonConeFinset [Algebra (ZMod 2) F] {θ : F}
    (hθ : Algebra.trace (ZMod 2) F θ = 1) (H : Submodule (ZMod 2) F) [DecidablePred (· ∈ H)]
    (hH2 : 2 ≤ Nat.card H) :
    (dennistonConeFinset θ H).IsTypeIIPDS
      (Fintype.card F ^ 3)
      (((Fintype.card F + 1) * (Nat.card H - 1) + 1) * (Fintype.card F - 1))
      (Fintype.card F - Nat.card H +
        ((Fintype.card F + 1) * (Nat.card H - 1) + 1) * (Nat.card H - 2))
      (((Fintype.card F + 1) * (Nat.card H - 1) + 1) * (Nat.card H - 1)) := by
  have hle : Nat.card H ≤ Fintype.card F := by
    rw [← Nat.card_eq_fintype_card]; exact Nat.card_le_card_of_injective _ Subtype.val_injective
  exact ⟨isRegularPDS_dennistonConeFinset hθ H hH2, isSquare_pdsDiscriminant_denniston hH2 hle⟩

/-- Expanded `2 ^ m`, `2 ^ r` parameter form of Denniston's theorem in `(F × (F × F), +)`. -/
theorem isTypeIIPDS_dennistonConeFinset_pow_two [Algebra (ZMod 2) F] {θ : F}
    (hθ : Algebra.trace (ZMod 2) F θ = 1) (H : Submodule (ZMod 2) F) [DecidablePred (· ∈ H)]
    {m r : ℕ} (hF : Fintype.card F = 2 ^ m) (hH : Nat.card H = 2 ^ r) (hr : 1 ≤ r) :
    (dennistonConeFinset θ H).IsTypeIIPDS
      (2 ^ (3 * m))
      ((2 ^ (m + r) - 2 ^ m + 2 ^ r) * (2 ^ m - 1))
      (2 ^ m - 2 ^ r + (2 ^ (m + r) - 2 ^ m + 2 ^ r) * (2 ^ r - 2))
      ((2 ^ (m + r) - 2 ^ m + 2 ^ r) * (2 ^ r - 1)) := by
  have hH2 : 2 ≤ Nat.card H := by
    rw [hH]; exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hr)
  have hII := isTypeIIPDS_dennistonConeFinset hθ H hH2
  have hv : (2 ^ m) ^ 3 = 2 ^ (3 * m) := by rw [← pow_mul, mul_comm]
  have harc : (2 ^ m + 1) * (2 ^ r - 1) + 1 = 2 ^ (m + r) - 2 ^ m + 2 ^ r := by
    have hr1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have hmle : 2 ^ m ≤ 2 ^ m * 2 ^ r := Nat.le_mul_of_pos_right _ hr1
    rw [pow_add]; zify [hr1, hmle]; ring
  rwa [hF, hH, hv, harc] at hII

/-- Symmetric binary quadratic form `Q_b(x, y) = x ^ 2 + b * x * y + y ^ 2` on `F × F`. -/
def dennistonSymQuadForm (b : F) (p : F × F) : F :=
  p.1 ^ 2 + b * p.1 * p.2 + p.2 ^ 2

omit [Fintype F] [DecidableEq F] in
lemma dennistonSymQuadForm_def (b : F) (p : F × F) :
    dennistonSymQuadForm b p = p.1 ^ 2 + b * p.1 * p.2 + p.2 ^ 2 := rfl

omit [Fintype F] [DecidableEq F] in
@[simp, grind =]
lemma dennistonSymQuadForm_apply (b x y : F) :
    dennistonSymQuadForm b (x, y) = x ^ 2 + b * x * y + y ^ 2 := rfl

/-- Symmetric-form Denniston projective cone
`{(c, x, y) | c ≠ 0 ∧ dennistonSymQuadForm b (c⁻¹ * x, c⁻¹ * y) ∈ H}` in `F × (F × F)`. -/
def dennistonSymConeFinset [Algebra (ZMod 2) F] (b : F) (H : Submodule (ZMod 2) F)
    [DecidablePred (· ∈ H)] : Finset (F × (F × F)) :=
  (univ : Finset (F × (F × F))).filter fun p ↦
    p.1 ≠ 0 ∧ dennistonSymQuadForm b (p.1⁻¹ * p.2.1, p.1⁻¹ * p.2.2) ∈ H

@[simp, grind =]
lemma mem_dennistonSymConeFinset_iff [Algebra (ZMod 2) F] (b : F) (H : Submodule (ZMod 2) F)
    [DecidablePred (· ∈ H)] (p : F × (F × F)) :
    p ∈ dennistonSymConeFinset b H ↔
      p.1 ≠ 0 ∧ dennistonSymQuadForm b (p.1⁻¹ * p.2.1, p.1⁻¹ * p.2.2) ∈ H := by
  simp only [dennistonSymConeFinset, mem_filter, mem_univ, true_and]

/-- The additive coordinate-swap automorphism `(c, (x, y)) ↦ (c, (y, x))` of `F × (F × F)`. -/
def dennistonSwapAddAut (F : Type*) [AddCommGroup F] : AddAut (F × (F × F)) where
  toFun p := (p.1, (p.2.2, p.2.1))
  invFun p := (p.1, (p.2.2, p.2.1))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp, grind =]
lemma dennistonSwapAddAut_apply {A : Type*} [AddCommGroup A] (p : A × (A × A)) :
    dennistonSwapAddAut A p = (p.1, (p.2.2, p.2.1)) := rfl

@[simp]
lemma dennistonSwapAddAut_symm {A : Type*} [AddCommGroup A] :
    (dennistonSwapAddAut A).symm = dennistonSwapAddAut A := rfl

/-- `dennistonSwapAddAut F` fixes `dennistonSymConeFinset b H` setwise. -/
theorem map_dennistonSwapAddAut_dennistonSymConeFinset [Algebra (ZMod 2) F] (b : F)
    (H : Submodule (ZMod 2) F) [DecidablePred (· ∈ H)] :
    (dennistonSymConeFinset b H).map (dennistonSwapAddAut F).toEmbedding =
      dennistonSymConeFinset b H := by
  ext ⟨c, x, y⟩
  simp only [mem_map, Equiv.toEmbedding_apply, mem_dennistonSymConeFinset_iff]
  constructor
  · rintro ⟨⟨c', x', y'⟩, ⟨hc', hQ'⟩, hEq⟩
    have hc : c' = c := congrArg Prod.fst hEq
    have hx : y' = x := congrArg (fun p ↦ p.2.1) hEq
    have hy : x' = y := congrArg (fun p ↦ p.2.2) hEq
    subst hc hx hy
    refine ⟨hc', ?_⟩
    have hsym : dennistonSymQuadForm b (c'⁻¹ * y', c'⁻¹ * x') =
        dennistonSymQuadForm b (c'⁻¹ * x', c'⁻¹ * y') := by
      simp only [dennistonSymQuadForm_apply]; ring
    rwa [hsym]
  · rintro ⟨hc, hQ⟩
    refine ⟨(c, (y, x)), ⟨hc, ?_⟩, rfl⟩
    have hsym : dennistonSymQuadForm b (c⁻¹ * y, c⁻¹ * x) =
        dennistonSymQuadForm b (c⁻¹ * x, c⁻¹ * y) := by
      simp only [dennistonSymQuadForm_apply]; ring
    rwa [hsym]

/-- When `b ≠ 0` and `Algebra.trace (ZMod 2) F (b⁻¹ ^ 2) = 1` (equivalently
`Algebra.trace (ZMod 2) F b⁻¹ = 1`), the symmetric-form cone `dennistonSymConeFinset b H` is a
Type II regular PDS in `(F × (F × F), +)`. -/
theorem isTypeIIPDS_dennistonSymConeFinset [Algebra (ZMod 2) F] {b : F} (hb : b ≠ 0)
    (htr : Algebra.trace (ZMod 2) F b⁻¹ = 1) (H : Submodule (ZMod 2) F)
    [DecidablePred (· ∈ H)] (hH2 : 2 ≤ Nat.card H) :
    (dennistonSymConeFinset b H).IsTypeIIPDS
      (Fintype.card F ^ 3)
      (((Fintype.card F + 1) * (Nat.card H - 1) + 1) * (Fintype.card F - 1))
      (Fintype.card F - Nat.card H +
        ((Fintype.card F + 1) * (Nat.card H - 1) + 1) * (Nat.card H - 2))
      (((Fintype.card F + 1) * (Nat.card H - 1) + 1) * (Nat.card H - 1)) := by
  have hθ : Algebra.trace (ZMod 2) F (b⁻¹ ^ 2) = 1 := by
    rw [trace_sq_zmod_two, htr]
  let e : (F × (F × F)) ≃+ (F × (F × F)) :=
    { toFun := fun p ↦ (p.1, (p.2.1, b⁻¹ * p.2.2))
      invFun := fun p ↦ (p.1, (p.2.1, b * p.2.2))
      left_inv := fun ⟨c, x, y⟩ ↦ by simp [mul_inv_cancel_left₀ hb]
      right_inv := fun ⟨c, x, y⟩ ↦ by simp [inv_mul_cancel_left₀ hb]
      map_add' := fun _ _ ↦ by ext <;> simp [mul_add] }
  have hmap : (dennistonConeFinset (b⁻¹ ^ 2) H).map e.toEmbedding =
      dennistonSymConeFinset b H := by
    ext ⟨c, x, y⟩
    simp only [mem_map, Equiv.toEmbedding_apply, mem_dennistonConeFinset_iff,
      mem_dennistonSymConeFinset_iff]
    constructor
    · rintro ⟨⟨c', x', y'⟩, ⟨hc', hQ'⟩, hEq⟩
      have hc : c' = c := congrArg Prod.fst hEq
      have hx : x' = x := congrArg (fun p ↦ p.2.1) hEq
      have hy : b⁻¹ * y' = y := congrArg (fun p ↦ p.2.2) hEq
      subst hc hx
      have hy' : y' = b * y := by rw [← hy, mul_inv_cancel_left₀ hb]
      subst hy'
      refine ⟨hc', ?_⟩
      have hQeq : dennistonSymQuadForm b (c'⁻¹ * x', c'⁻¹ * y) =
          dennistonQuadForm (b⁻¹ ^ 2) (c'⁻¹ * x', c'⁻¹ * (b * y)) := by
        simp only [dennistonSymQuadForm_apply, dennistonQuadForm_apply]
        field_simp [hb]
      rwa [hQeq]
    · rintro ⟨hc, hQ⟩
      refine ⟨(c, (x, b * y)), ⟨hc, ?_⟩, by simp [e, inv_mul_cancel_left₀ hb]⟩
      have hQeq : dennistonQuadForm (b⁻¹ ^ 2) (c⁻¹ * x, c⁻¹ * (b * y)) =
          dennistonSymQuadForm b (c⁻¹ * x, c⁻¹ * y) := by
        simp only [dennistonSymQuadForm_apply, dennistonQuadForm_apply]
        field_simp [hb]
      rwa [hQeq]
  rw [← hmap, e.isTypeIIPDS_map_iff]
  exact isTypeIIPDS_dennistonConeFinset hθ H hH2

end EvenElementaryAbelian

end Finset

