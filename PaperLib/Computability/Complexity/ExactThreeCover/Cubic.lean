module

public import PaperLib.Computability.Complexity.ExactThreeCover.Defs

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Cubic Exact Cover by 3-Sets (Cubic X3C): Predicate, Witnesses, and $\mathrm{NP}$ Membership

Formalizes **Cubic Exact Cover by 3-Sets (Cubic X3C)**
(`Computability.ExactThreeCoverInstance.eltDeg`, `Computability.ExactThreeCoverInstance.IsCubic`,
`Computability.cubicX3CLanguage`, `Computability.cubicX3CNonEmptyLanguage`) over canonical
`Computability.ExactThreeCoverInstance`, double-counting invariants and witness criteria, concrete
positive and negative instances, polynomial-time recognition of `IsCubic`, and unconditional
membership in `Computability.InNP` (`Computability.cubicX3CLanguage_inNP`,
`Computability.cubicX3CNonEmptyLanguage_inNP`).

## Main declarations

- **Cubic predicate & double-counting invariants**:
  `Computability.ExactThreeCoverInstance.eltDeg`,
  `Computability.ExactThreeCoverInstance.IsCubic`,
  `Computability.ExactThreeCoverInstance.IsCubic.numElts_eq_triples_length`,
  `Computability.ExactThreeCoverInstance.IsCubic.card_toFinset`,
  `Computability.ExactThreeCoverInstance.IsCubic.exactCover_card`,
  `Computability.ExactThreeCoverInstance.IsCubic.hasExactCover_imp_three_dvd`,
  `Computability.ExactThreeCoverInstance.IsCubic.isWellFormed`,
  `Computability.ExactThreeCoverInstance.isCubic_and_witnesses_of_three`.
- **Languages & concrete witnesses**:
  `Computability.cubicX3CLanguage`, `Computability.cubicX3CNonEmptyLanguage`,
  `Computability.yesWitnessCubicX3C`, `Computability.noWitnessCubicX3C`,
  `Computability.exists_mem_and_not_mem_cubicX3CLanguage`,
  `Computability.exists_mem_and_not_mem_cubicX3CNonEmptyLanguage`.
- **$\mathrm{P}$/$\mathrm{NP}$ classification**:
  `Computability.computableInPolyTime_eltDeg_exactThreeCover`,
  `Computability.computableInPolyTime_isCubic_exactThreeCover`,
  `Computability.cubicX3CLanguage_inNP`, `Computability.cubicX3CNonEmptyLanguage_inNP`.

## References

* Roberto Bruno, Ugo Vaccaro, *Wyner's Common Information and the Common Entropy are NP-Hard to
  Compute*, arXiv:2610.15402 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Computability

/-! ### Section 1: Cubic X3C Predicate, Double-Counting Bounds, and Witnesses -/

namespace ExactThreeCoverInstance

/-- The occurrence degree of element `x : ℕ` in the triple list `I.triples`. -/
def eltDeg (I : ExactThreeCoverInstance) (x : ℕ) : ℕ :=
  (I.triples.filter fun t ↦ decide (x = t.a₁ ∨ x = t.a₂ ∨ x = t.a₃)).length

/-- Definitional unfolding of `ExactThreeCoverInstance.eltDeg`. -/
lemma eltDeg_def (I : ExactThreeCoverInstance) (x : ℕ) :
    I.eltDeg x = (I.triples.filter fun t ↦ decide (x = t.a₁ ∨ x = t.a₂ ∨ x = t.a₃)).length := by
  rfl

/-- Application-form simplification of `ExactThreeCoverInstance.eltDeg`. -/
@[simp, grind =] lemma eltDeg_apply (I : ExactThreeCoverInstance) (x : ℕ) :
    I.eltDeg x = (I.triples.filter fun t ↦ decide (x = t.a₁ ∨ x = t.a₂ ∨ x = t.a₃)).length := by
  rfl

/-- Cubic regularity predicate on an X3C instance: every triple is well-formed over
`Fin I.numElts`, and every ground element `x : Fin I.numElts` occurs in exactly `3` triples of
`I.triples`. Note that `3 ∣ I.numElts` is intentionally omitted here, as cubic instances of
universe size `4` exist and fail to admit exact covers. -/
def IsCubic (I : ExactThreeCoverInstance) : Prop :=
  (∀ t ∈ I.triples, t.WellFormed I.numElts) ∧ ∀ x : Fin I.numElts, I.eltDeg x.val = 3

/-- Definitional unfolding of `ExactThreeCoverInstance.IsCubic`. -/
lemma isCubic_def (I : ExactThreeCoverInstance) :
    I.IsCubic = ((∀ t ∈ I.triples, t.WellFormed I.numElts) ∧
      ∀ x : Fin I.numElts, I.eltDeg x.val = 3) := by rfl

/-- Equivalence characterization of `ExactThreeCoverInstance.IsCubic`. -/
@[simp, grind =] lemma isCubic_iff {I : ExactThreeCoverInstance} :
    I.IsCubic ↔ (∀ t ∈ I.triples, t.WellFormed I.numElts) ∧
      ∀ x : Fin I.numElts, I.eltDeg x.val = 3 := by rfl

/-- Decidability of `ExactThreeCoverInstance.IsCubic`. -/
instance instDecidableIsCubic (I : ExactThreeCoverInstance) : Decidable I.IsCubic :=
  inferInstanceAs (Decidable ((∀ t ∈ I.triples, t.WellFormed I.numElts) ∧
    ∀ x : Fin I.numElts, I.eltDeg x.val = 3))

end ExactThreeCoverInstance

private lemma sum_filter_triples_eq_three_mul (n : ℕ) (L : List ExactThreeCoverTriple)
    (hwf : ∀ t ∈ L, t.WellFormed n) :
    ∑ x : Fin n, (L.filter fun t ↦ decide (x.val = t.a₁ ∨ x.val = t.a₂ ∨ x.val = t.a₃)).length =
      3 * L.length := by
  induction L with
  | nil => simp
  | cons t ts ih =>
    have hsplit (x : Fin n) :
        ((t :: ts).filter fun u ↦ decide (x.val = u.a₁ ∨ x.val = u.a₂ ∨ x.val = u.a₃)).length =
          (if x.val = t.a₁ ∨ x.val = t.a₂ ∨ x.val = t.a₃ then 1 else 0) +
            (ts.filter fun u ↦ decide (x.val = u.a₁ ∨ x.val = u.a₂ ∨ x.val = u.a₃)).length := by
      by_cases hx : x.val = t.a₁ ∨ x.val = t.a₂ ∨ x.val = t.a₃ <;> simp [hx, Nat.add_comm]
    simp_rw [hsplit, Finset.sum_add_distrib, ih fun u hu ↦ hwf u (List.mem_cons_of_mem _ hu)]
    have hcard : (∑ x : Fin n, if x.val = t.a₁ ∨ x.val = t.a₂ ∨
        x.val = t.a₃ then 1 else 0) = 3 := by
      rw [← Finset.card_filter, show (Finset.univ.filter fun x : Fin n ↦
          x.val = t.a₁ ∨ x.val = t.a₂ ∨ x.val = t.a₃) = t.toFinset n from
        Finset.ext fun x ↦ by simp [ExactThreeCoverTriple.mem_toFinset_iff]]
      exact ExactThreeCoverTriple.card_toFinset_of_wellFormed (hwf t (List.mem_cons_self ..))
    rw [hcard, List.length_cons]; omega

private lemma eltDeg_eq_card_finset (I : ExactThreeCoverInstance) (x : ℕ) :
    I.eltDeg x = (Finset.univ.filter fun j : Fin I.triples.length ↦
      x = (I.triples[j.val]'j.isLt).a₁ ∨ x = (I.triples[j.val]'j.isLt).a₂ ∨
      x = (I.triples[j.val]'j.isLt).a₃).card := by
  have hmap : (List.finRange I.triples.length).map
      (fun j : Fin I.triples.length ↦ I.triples[j.val]'j.isLt) = I.triples :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [ExactThreeCoverInstance.eltDeg_def]; conv_lhs => rw [← hmap]
  rw [List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1; ext j; simp

private lemma forall_eq_three_of_ge_three_of_sum_eq {n : ℕ} (f : Fin n → ℕ)
    (hge : ∀ x : Fin n, 3 ≤ f x) (hsum : ∑ x : Fin n, f x = 3 * n) : ∀ x : Fin n, f x = 3 := by
  intro x₀; by_contra hne; have h4 : 4 ≤ f x₀ := by have := hge x₀; omega
  have hsplit := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ x₀)).symm
  have hconst : ∑ _ ∈ Finset.univ.erase x₀, 3 = 3 * (n - 1) := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm]
  have hrest : 3 * (n - 1) ≤ ∑ x ∈ Finset.univ.erase x₀, f x :=
    hconst ▸ Finset.sum_le_sum fun x _ ↦ hge x
  have := x₀.pos; omega

namespace ExactThreeCoverInstance

/-- Double-counting invariant for cubic X3C instances: `I.numElts = I.triples.length`. -/
theorem IsCubic.numElts_eq_triples_length {I : ExactThreeCoverInstance} (hI : I.IsCubic) :
    I.numElts = I.triples.length := by
  have hsum := sum_filter_triples_eq_three_mul I.numElts I.triples hI.1
  have h3 : ∑ x : Fin I.numElts,
      (I.triples.filter fun t ↦ decide (x.val = t.a₁ ∨ x.val = t.a₂ ∨ x.val = t.a₃)).length =
      3 * I.numElts := by
    rw [Finset.sum_congr rfl fun x _ ↦ by simpa [eltDeg_def] using hI.2 x,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  omega

/-- Every triple in a cubic X3C instance induces a 3-element subset of `Fin I.numElts`. -/
theorem IsCubic.card_toFinset {I : ExactThreeCoverInstance} (hI : I.IsCubic)
    {S : Finset (Fin I.numElts)} (hS : S ∈ I.collection) : S.card = 3 := by
  rcases mem_collection_iff.mp hS with ⟨t, ht, rfl⟩
  exact ExactThreeCoverTriple.card_toFinset_of_wellFormed (hI.1 t ht)

/-- Any exact cover of a cubic X3C instance uses `I.numElts / 3` triples
(`C.card * 3 = I.numElts`). -/
theorem IsCubic.exactCover_card {I : ExactThreeCoverInstance} (hI : I.IsCubic)
    {C : Finset (Finset (Fin I.numElts))} (hC : I.IsExactCover C) : C.card * 3 = I.numElts := by
  have hchar := (isExactCover_iff_pairwiseDisjoint_biUnion I C).mp hC
  have hcard := Finset.card_biUnion fun _ h₁ _ h₂ hne ↦ hchar.2.1 h₁ h₂ hne
  simp only [id_eq] at hcard
  rw [hchar.2.2, Finset.card_univ, Fintype.card_fin,
    Finset.sum_congr rfl fun S hS ↦ hI.card_toFinset (hchar.1 hS),
    Finset.sum_const, smul_eq_mul] at hcard
  exact hcard.symm

/-- Existence of an exact cover in a cubic X3C instance implies `3 ∣ I.numElts`. -/
theorem IsCubic.hasExactCover_imp_three_dvd {I : ExactThreeCoverInstance} (hI : I.IsCubic)
    (hCov : I.HasExactCover) : 3 ∣ I.numElts :=
  let ⟨C, hC⟩ := hCov; ⟨C.card, (hI.exactCover_card hC).symm.trans (mul_comm C.card 3)⟩

/-- Any cubic X3C instance admitting an exact cover is well-formed (`I.IsWellFormed`). -/
theorem IsCubic.isWellFormed {I : ExactThreeCoverInstance} (hI : I.IsCubic)
    (hCov : I.HasExactCover) : I.IsWellFormed := ⟨hI.hasExactCover_imp_three_dvd hCov, hI.1⟩

/-- Double-counting witness criterion: if `I.numElts = I.triples.length`, every triple is
well-formed, and every element `x : Fin I.numElts` lies in three distinct triples `w x`, then
`I.IsCubic` holds and `x` lies in triple `j` iff `j` is one of the three coordinates of `w x`. -/
theorem isCubic_and_witnesses_of_three (I : ExactThreeCoverInstance)
    (hlen : I.numElts = I.triples.length) (hwf : ∀ t ∈ I.triples, t.WellFormed I.numElts)
    (w : Fin I.numElts → Fin I.triples.length × Fin I.triples.length × Fin I.triples.length)
    (hdist : ∀ x : Fin I.numElts,
      (w x).1 ≠ (w x).2.1 ∧ (w x).1 ≠ (w x).2.2 ∧ (w x).2.1 ≠ (w x).2.2)
    (hmem : ∀ x : Fin I.numElts,
      x ∈ (I.triples[(w x).1.val]'(w x).1.isLt).toFinset I.numElts ∧
      x ∈ (I.triples[(w x).2.1.val]'(w x).2.1.isLt).toFinset I.numElts ∧
      x ∈ (I.triples[(w x).2.2.val]'(w x).2.2.isLt).toFinset I.numElts) :
    I.IsCubic ∧ ∀ (x : Fin I.numElts) (j : Fin I.triples.length),
      x ∈ (I.triples[j.val]'j.isLt).toFinset I.numElts ↔
        j = (w x).1 ∨ j = (w x).2.1 ∨ j = (w x).2.2 := by
  let S : Fin I.numElts → Finset (Fin I.triples.length) := fun x ↦ Finset.univ.filter fun j ↦
    x.val = (I.triples[j.val]'j.isLt).a₁ ∨ x.val = (I.triples[j.val]'j.isLt).a₂ ∨
    x.val = (I.triples[j.val]'j.isLt).a₃
  have hcardS : ∀ x, I.eltDeg x.val = (S x).card := fun x ↦ eltDeg_eq_card_finset I x.val
  have hsub : ∀ x, {(w x).1, (w x).2.1, (w x).2.2} ⊆ S x := fun x j hj ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
      ← ExactThreeCoverTriple.mem_toFinset_iff, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
    rcases hj with rfl | rfl | rfl <;> [exact (hmem x).1; exact (hmem x).2.1; exact (hmem x).2.2]
  have hcard3 : ∀ x, ({(w x).1, (w x).2.1, (w x).2.2} :
      Finset (Fin I.triples.length)).card = 3 := fun x ↦ by
    obtain ⟨h12, h13, h23⟩ := hdist x
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hsum : ∑ x : Fin I.numElts, I.eltDeg x.val = 3 * I.numElts := by
    have hsum' := sum_filter_triples_eq_three_mul I.numElts I.triples hwf
    rw [← hlen] at hsum'; simpa [ExactThreeCoverInstance.eltDeg_def] using hsum'
  have hdeg3 := forall_eq_three_of_ge_three_of_sum_eq (fun x ↦ I.eltDeg x.val)
    (fun x ↦ by rw [hcardS x, ← hcard3 x]; exact Finset.card_le_card (hsub x)) hsum
  refine ⟨⟨hwf, hdeg3⟩, fun x j ↦ ?_⟩
  have hEq := (Finset.eq_of_subset_of_card_le (hsub x)
    (by rw [← hcardS x, hdeg3 x, hcard3 x])).symm
  simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and,
    ← ExactThreeCoverTriple.mem_toFinset_iff, Finset.mem_insert, Finset.mem_singleton]
    using (Finset.ext_iff.mp hEq j)

end ExactThreeCoverInstance

/-- The Cubic Exact Cover by 3-Sets (Cubic X3C) decision language: cubic X3C instances admitting
an exact cover. -/
def cubicX3CLanguage : Set ExactThreeCoverInstance := {I | I.IsCubic ∧ I.HasExactCover}

/-- Definitional unfolding of `Computability.cubicX3CLanguage`. -/
lemma cubicX3CLanguage_def :
    cubicX3CLanguage = {I : ExactThreeCoverInstance | I.IsCubic ∧ I.HasExactCover} := by rfl

/-- Membership characterization for `Computability.cubicX3CLanguage`. -/
@[simp, grind =] lemma mem_cubicX3CLanguage_iff {I : ExactThreeCoverInstance} :
    I ∈ cubicX3CLanguage ↔ I.IsCubic ∧ I.HasExactCover := by rfl

/-- Every instance in `cubicX3CLanguage` belongs to `exactThreeCoverLanguage`. -/
theorem cubicX3CLanguage_subset_exactThreeCoverLanguage :
    cubicX3CLanguage ⊆ exactThreeCoverLanguage := fun _ h ↦ ⟨h.1.isWellFormed h.2, h.2⟩

/-- The non-empty Cubic X3C decision language: cubic X3C instances with `1 ≤ I.triples.length`
admitting an exact cover. -/
def cubicX3CNonEmptyLanguage : Set ExactThreeCoverInstance :=
  {I | I.IsCubic ∧ 1 ≤ I.triples.length ∧ I.HasExactCover}

/-- Definitional unfolding of `Computability.cubicX3CNonEmptyLanguage`. -/
lemma cubicX3CNonEmptyLanguage_def :
    cubicX3CNonEmptyLanguage =
      {I : ExactThreeCoverInstance | I.IsCubic ∧ 1 ≤ I.triples.length ∧ I.HasExactCover} := by
  rfl

/-- Membership characterization for `Computability.cubicX3CNonEmptyLanguage`. -/
@[simp, grind =] lemma mem_cubicX3CNonEmptyLanguage_iff {I : ExactThreeCoverInstance} :
    I ∈ cubicX3CNonEmptyLanguage ↔ I.IsCubic ∧ 1 ≤ I.triples.length ∧ I.HasExactCover := by
  rfl

/-- Every instance in `cubicX3CNonEmptyLanguage` belongs to `cubicX3CLanguage`. -/
theorem cubicX3CNonEmptyLanguage_subset :
    cubicX3CNonEmptyLanguage ⊆ cubicX3CLanguage := fun _ h ↦ ⟨h.1, h.2.2⟩

/-- Concrete positive Cubic X3C witness: universe `Fin 3` with
`[⟨0, 1, 2⟩, ⟨0, 1, 2⟩, ⟨0, 1, 2⟩]`. -/
def yesWitnessCubicX3C : ExactThreeCoverInstance := ⟨3, [⟨0, 1, 2⟩, ⟨0, 1, 2⟩, ⟨0, 1, 2⟩]⟩

/-- Definitional unfolding of `Computability.yesWitnessCubicX3C`. -/
lemma yesWitnessCubicX3C_def :
    yesWitnessCubicX3C = ⟨3, [⟨0, 1, 2⟩, ⟨0, 1, 2⟩, ⟨0, 1, 2⟩]⟩ := by rfl

/-- Concrete negative Cubic X3C witness: the 4-element `K₄^(3)` triple system on `Fin 4`, which
is cubic and has distinct triples yet admits no exact cover because `3 ∤ 4`. -/
def noWitnessCubicX3C : ExactThreeCoverInstance :=
  ⟨4, [⟨1, 2, 3⟩, ⟨0, 2, 3⟩, ⟨0, 1, 3⟩, ⟨0, 1, 2⟩]⟩

/-- Definitional unfolding of `Computability.noWitnessCubicX3C`. -/
lemma noWitnessCubicX3C_def :
    noWitnessCubicX3C = ⟨4, [⟨1, 2, 3⟩, ⟨0, 2, 3⟩, ⟨0, 1, 3⟩, ⟨0, 1, 2⟩]⟩ := by rfl

/-- `yesWitnessCubicX3C` is cubic. -/
theorem yesWitnessCubicX3C_isCubic : yesWitnessCubicX3C.IsCubic := by
  rw [yesWitnessCubicX3C_def, ExactThreeCoverInstance.isCubic_iff]; decide

/-- `yesWitnessCubicX3C` belongs to `cubicX3CNonEmptyLanguage`. -/
theorem yesWitnessCubicX3C_mem : yesWitnessCubicX3C ∈ cubicX3CNonEmptyLanguage := by
  refine ⟨yesWitnessCubicX3C_isCubic, by decide,
    {(⟨0, 1, 2⟩ : ExactThreeCoverTriple).toFinset 3}, ?_, fun x ↦ ?_⟩
  · intro S hS; rcases Finset.mem_singleton.mp hS with rfl
    exact ExactThreeCoverInstance.mem_collection_iff.mpr ⟨⟨0, 1, 2⟩, by decide, rfl⟩
  · refine ⟨_, ⟨Finset.mem_singleton_self _, ExactThreeCoverTriple.mem_toFinset_iff.mpr
      (by dsimp only; omega)⟩, fun _ hS ↦ Finset.mem_singleton.mp hS.1⟩

/-- `noWitnessCubicX3C` is cubic (showing `3 ∣ I.numElts` does not follow from `IsCubic`). -/
theorem noWitnessCubicX3C_isCubic : noWitnessCubicX3C.IsCubic := by
  rw [noWitnessCubicX3C_def, ExactThreeCoverInstance.isCubic_iff]; decide

/-- `noWitnessCubicX3C` does not belong to `cubicX3CLanguage` (since `3 ∤ 4`). -/
theorem noWitnessCubicX3C_not_mem : noWitnessCubicX3C ∉ cubicX3CLanguage := by
  rintro ⟨hcub, hcov⟩
  have h3 := hcub.hasExactCover_imp_three_dvd hcov
  rw [noWitnessCubicX3C_def] at h3
  exact absurd h3 (by decide)

/-- Non-vacuity: `cubicX3CLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_cubicX3CLanguage :
    ∃ I₁ I₂ : ExactThreeCoverInstance, I₁ ∈ cubicX3CLanguage ∧ I₂ ∉ cubicX3CLanguage :=
  ⟨yesWitnessCubicX3C, noWitnessCubicX3C,
    cubicX3CNonEmptyLanguage_subset yesWitnessCubicX3C_mem, noWitnessCubicX3C_not_mem⟩

/-- Non-vacuity: `cubicX3CNonEmptyLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_cubicX3CNonEmptyLanguage :
    ∃ I₁ I₂ : ExactThreeCoverInstance,
      I₁ ∈ cubicX3CNonEmptyLanguage ∧ I₂ ∉ cubicX3CNonEmptyLanguage :=
  ⟨yesWitnessCubicX3C, noWitnessCubicX3C, yesWitnessCubicX3C_mem,
    fun h ↦ noWitnessCubicX3C_not_mem (cubicX3CNonEmptyLanguage_subset h)⟩

/-! ### Section 2: Polynomial-Time Recognition of `IsCubic` and $\mathrm{NP}$ Membership -/

section LocalCombinators
private abbrev CPoly {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) :=
  ComputableInPolyTime ea eb
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] : CPoly (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] : CPoly (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pnat [Finite αΓ] (n : ℕ) : CPoly ea unaryUnit (fun _ ↦ n) :=
  computableInPolyTime_const ea unaryUnit n

private lemma ple {f g : α → ℕ} (hf : CPoly ea unaryUnit f) (hg : CPoly ea unaryUnit g) :
    CPoly ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : CPoly ea unaryUnit f) (hg : CPoly ea unaryUnit g) :
    CPoly ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : CPoly ea unaryUnit f) (hg : CPoly ea unaryUnit g) :
    CPoly ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
end LocalCombinators

private lemma length_filter_eq_count_range {α : Type*} (L : List α) (p : α → Bool) :
    (L.filter p).length =
      ((List.range L.length).filter fun j ↦ (L[j]?.map p).getD false).length := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    have h0 : List.range (xs.length + 1) = 0 :: (List.range xs.length).map (1 + ·) :=
      List.ext_getElem (by simp) fun i _ _ ↦ by cases i <;> simp [Nat.add_comm]
    rw [List.length_cons, h0, List.filter_cons, List.filter_cons]
    simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.filter_map]
    have hc : (List.range xs.length).filter (fun j ↦ ((a :: xs)[1 + j]?.map p).getD false) =
        (List.range xs.length).filter (fun j ↦ (xs[j]?.map p).getD false) :=
      List.filter_congr fun j _ ↦ by rw [show 1 + j = j + 1 by omega, List.getElem?_cons_succ]
    cases hp : p a <;> simp [Function.comp_def, hc, ih]

/-- Computing `I.eltDeg x` (in unary) is computable in polynomial time. -/
theorem computableInPolyTime_eltDeg_exactThreeCover :
    ComputableInPolyTime (encodeProdList encodeExactThreeCover unaryUnit) unaryUnit
      (fun p ↦ p.1.eltDeg p.2) := by
  let enc := encodeProdList encodeExactThreeCover unaryUnit
  have hx : CPoly (encodeProdList enc unaryUnit) unaryUnit
      (fun q : (ExactThreeCoverInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hIj : CPoly (encodeProdList enc unaryUnit) enc
      (fun q : (ExactThreeCoverInstance × ℕ) × ℕ ↦ (q.1.1, q.2)) :=
    (pfst.comp pfst).prodMk psnd
  have hP := ((peq hx (hIj.comp computableInPolyTime_tripleA1)).or
    (peq hx (hIj.comp computableInPolyTime_tripleA2))).or
    (peq hx (hIj.comp computableInPolyTime_tripleA3))
  refine ((pfst.comp computableInPolyTime_numTriples_exactThreeCover).count_lt hP).of_eq
    fun ⟨I, x⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  have heq : ∀ j ∈ List.range I.triples.length,
      (decide (x = tripleA1 I j) || decide (x = tripleA2 I j) || decide (x = tripleA3 I j)) =
      (I.triples[j]?.map fun t ↦ decide (x = t.a₁ ∨ x = t.a₂ ∨ x = t.a₃)).getD false := by
    intro j hj; have hjl := List.mem_range.mp hj
    simp only [tripleA1_of_lt hjl, tripleA2_of_lt hjl, tripleA3_of_lt hjl,
      List.getElem?_eq_getElem hjl, Option.map_some, Option.getD_some]
    exact Bool.eq_iff_iff.mpr (by simp [or_assoc])
  rw [List.filter_congr heq, ← length_filter_eq_count_range I.triples _,
    ExactThreeCoverInstance.eltDeg_def]

/-- Deciding `I.IsCubic` is computable in polynomial time. -/
theorem computableInPolyTime_isCubic_exactThreeCover :
    ComputableInPolyTime encodeExactThreeCover encodeBool (fun I ↦ decide I.IsCubic) := by
  have hn : CPoly (encodeProdList encodeExactThreeCover unaryUnit) unaryUnit
      (fun p : ExactThreeCoverInstance × ℕ ↦ p.1.numElts) :=
    pfst.comp computableInPolyTime_numElts_exactThreeCover
  have hwf := ((plt computableInPolyTime_tripleA1 computableInPolyTime_tripleA2).and
    (plt computableInPolyTime_tripleA2 computableInPolyTime_tripleA3)).and
    (plt computableInPolyTime_tripleA3 hn)
  refine ((computableInPolyTime_numTriples_exactThreeCover.forall_lt hwf).and
    (computableInPolyTime_numElts_exactThreeCover.forall_lt
      (peq computableInPolyTime_eltDeg_exactThreeCover (pnat 3)))).of_eq fun I ↦ ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    ExactThreeCoverInstance.isCubic_iff, ExactThreeCoverTriple.wellFormed_iff, and_assoc]
  refine ⟨fun ⟨hwf, hdeg⟩ ↦ ⟨fun t ht ↦ ?_, fun x ↦ hdeg x.val x.isLt⟩,
    fun ⟨hwf, hdeg⟩ ↦ ⟨fun j hj ↦ ?_, fun x hx ↦ hdeg ⟨x, hx⟩⟩⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht; simpa [hj, and_assoc] using hwf j hj
  · simpa [hj, and_assoc] using hwf (I.triples[j]'hj) (List.getElem_mem hj)

/-- `cubicX3CLanguage` belongs unconditionally to `InNP encodeExactThreeCover`. -/
theorem cubicX3CLanguage_inNP : InNP encodeExactThreeCover cubicX3CLanguage := by
  have hP : InP encodeExactThreeCover {I : ExactThreeCoverInstance | I.IsCubic} := by
    simpa using InP.of_bool_computableInPolyTime _ computableInPolyTime_isCubic_exactThreeCover
  convert exactThreeCoverLanguage_inNP.inter_inP hP
  ext I; simp only [Set.mem_inter_iff, mem_exactThreeCoverLanguage_iff, mem_cubicX3CLanguage_iff]
  exact ⟨fun ⟨h, c⟩ ↦ ⟨⟨h.isWellFormed c, c⟩, h⟩, fun ⟨⟨_, c⟩, h⟩ ↦ ⟨h, c⟩⟩

/-- `cubicX3CNonEmptyLanguage` belongs unconditionally to `InNP encodeExactThreeCover`. -/
theorem cubicX3CNonEmptyLanguage_inNP : InNP encodeExactThreeCover cubicX3CNonEmptyLanguage := by
  have hP : InP encodeExactThreeCover {I : ExactThreeCoverInstance | 1 ≤ I.triples.length} := by
    simpa using InP.of_bool_computableInPolyTime _
      (ple (pnat 1) computableInPolyTime_numTriples_exactThreeCover)
  convert cubicX3CLanguage_inNP.inter_inP hP
  ext I; simp only [Set.mem_inter_iff, mem_cubicX3CLanguage_iff, mem_cubicX3CNonEmptyLanguage_iff]
  tauto

end Computability
