/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.BlockDesign.SteinerTriple
public import PaperLib.Combinatorics.Configuration.MOLS

import PaperLib.Combinatorics.Configuration.LeviGraph

/-!
# The Prime Power Conjecture for Finite Projective Planes

This module defines the open-conjecture predicate `Configuration.PrimePowerConjecture` asserting
that every finite combinatorial projective plane has prime-power order (`IsPrimePow q`), proves
its equivalence with the affine-plane, complete-MOLS, and Steiner `2`-design
`S(2, q + 1, q ^ 2 + q + 1)` (`2 ≤ q`) formulations, records conditional prime-power corollaries,
and proves unconditional prime-power constructions, concrete `q = 2` (Fano) and `q = 3`
(`PG(2, 3)`) witnesses, and the `q = 1` sharpness obstruction `S(2, 2, 3)` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Configuration.PrimePowerConjecture`: canonical open-conjecture `Prop` asserting that every
  finite projective plane order is a prime power.

## Main results

- `Configuration.primePowerConjecture_def`, `Configuration.primePowerConjecture_iff`: definitional
  unfolding and logical characterization.
- `Configuration.PrimePowerConjecture.isPrimePow_of_projectivePlane`,
  `Configuration.PrimePowerConjecture.isPrimePow_of_affinePlane`,
  `Configuration.primePowerConjecture_iff_existsFiniteAffinePlane`,
  `Configuration.primePowerConjecture_iff_existsCompleteMOLS`: conditional prime-power
  consequences and affine-plane / complete-MOLS equivalences.
- `Configuration.ProjectivePlane.lineSet_injective`,
  `Configuration.existsFiniteProjectivePlane_iff_exists_isTDesign`,
  `Configuration.primePowerConjecture_iff_isTDesign`,
  `Configuration.PrimePowerConjecture.isPrimePow_of_isTDesign`: projective-plane line-set
  injectivity and the Steiner `2`-design equivalence for `2 ≤ q`.
- `Configuration.existsFiniteProjectivePlane_of_isPrimePow`,
  `Configuration.exists_isTDesign_of_isPrimePow`,
  `Configuration.fanoBlocks_isTDesign_and_isPrimePow`,
  `Configuration.exists_isTDesign_three_and_isPrimePow`,
  `Configuration.powersetCard_two_fin_three_isTDesign_and_not_plane`,
  `Configuration.not_forall_isTDesign_imp_isPrimePow`: unconditional prime-power constructions,
  low-order witnesses (`q = 2, 3`), and `q = 1` sharpness obstruction.

## References

- P. Dembowski, *Finite Geometries*, Ergebnisse der Mathematik und ihrer Grenzgebiete 44,
  Springer-Verlag, 1968, doi:10.1007/978-3-642-62012-6.
- D. R. Hughes and F. C. Piper, *Projective Planes*, Graduate Texts in Mathematics 6,
  Springer-Verlag, 1973.
* Guillermo Alesandroni, Christopher Chin, Noah Ripke, *Characterizing Steiner systems via Betti
  numbers of monomial ideals*, arXiv:2609.31783 (2026) (source licensed under CC BY 4.0).

## Tags

prime power conjecture, projective plane, affine plane, MOLS, Steiner 2-design
-/

public section

namespace Configuration

open scoped Finset

/-! ### Canonical Prime Power Conjecture and equivalent formulations -/

section ConjectureDef

/-- **Prime Power Conjecture** for finite projective planes: every natural number `q` for which
there exists a finite projective plane of order `q` is a prime power (`IsPrimePow q`).
See P. Dembowski, *Finite Geometries*, Ergebnisse der Mathematik und ihrer Grenzgebiete, Vol. 44,
Springer-Verlag, 1968; and D. R. Hughes and F. C. Piper, *Projective Planes*, Graduate Texts in
Mathematics, Vol. 6, Springer-Verlag, 1973. -/
@[expose]
def PrimePowerConjecture : Prop :=
  ∀ q : ℕ, ExistsFiniteProjectivePlane q → IsPrimePow q

/-- Definitional unfolding of `Configuration.PrimePowerConjecture`. -/
lemma primePowerConjecture_def :
    PrimePowerConjecture = (∀ q : ℕ, ExistsFiniteProjectivePlane q → IsPrimePow q) := rfl

/-- Logical characterization of `Configuration.PrimePowerConjecture`. -/
lemma primePowerConjecture_iff :
    PrimePowerConjecture ↔ ∀ q : ℕ, ExistsFiniteProjectivePlane q → IsPrimePow q := Iff.rfl

/-- Conditional on `Configuration.PrimePowerConjecture`, the order of any finite combinatorial
projective plane `(P, L)` is a prime power. -/
theorem PrimePowerConjecture.isPrimePow_of_projectivePlane (h : PrimePowerConjecture)
    {P L : Type*} [Membership P L] [Finite P] [Finite L] [ProjectivePlane P L] :
    IsPrimePow (ProjectivePlane.order P L) :=
  h (ProjectivePlane.order P L) existsFiniteProjectivePlane_of_projectivePlane

/-- Conditional on `Configuration.PrimePowerConjecture`, the order of any finite combinatorial
affine plane `(P, L)` is a prime power. -/
theorem PrimePowerConjecture.isPrimePow_of_affinePlane (h : PrimePowerConjecture)
    {P L : Type*} [Membership P L] [Finite P] [Finite L] [AffinePlane P L] :
    IsPrimePow (AffinePlane.order P L) :=
  h (AffinePlane.order P L)
    ((existsFiniteAffinePlane_iff_existsFiniteProjectivePlane (AffinePlane.order P L)).mp
      existsFiniteAffinePlane_of_affinePlane)

/-- `Configuration.PrimePowerConjecture` is equivalent to asserting that every natural number
admitting a finite affine plane is a prime power. -/
theorem primePowerConjecture_iff_existsFiniteAffinePlane :
    PrimePowerConjecture ↔ ∀ n : ℕ, ExistsFiniteAffinePlane n → IsPrimePow n := by
  simp only [primePowerConjecture_iff, existsFiniteAffinePlane_iff_existsFiniteProjectivePlane]

/-- `Configuration.PrimePowerConjecture` is equivalent to asserting that every natural number
`n ≥ 2` admitting a complete family of `n - 1` mutually orthogonal Latin squares is a prime power.
-/
theorem primePowerConjecture_iff_existsCompleteMOLS :
    PrimePowerConjecture ↔ ∀ n : ℕ, 2 ≤ n → LatinSquare.ExistsCompleteMOLS n → IsPrimePow n := by
  rw [primePowerConjecture_iff]
  refine ⟨fun h n hn hM ↦ h n ((existsFiniteAffinePlane_iff_existsFiniteProjectivePlane n).mp
    ((existsFiniteAffinePlane_iff_existsCompleteMOLS hn).mpr hM)), fun h q hq ↦ ?_⟩
  by_cases hq2 : 2 ≤ q
  · exact h q hq2 ((existsFiniteAffinePlane_iff_existsCompleteMOLS hq2).mp
      ((existsFiniteAffinePlane_iff_existsFiniteProjectivePlane q).mpr hq))
  · exact False.elim (not_existsFiniteProjectivePlane_of_lt_two (by omega) hq)

end ConjectureDef

/-! ### Steiner `2`-design equivalence for projective planes of order `q ≥ 2` -/

section SteinerTwoDesignEquivalence

/-- In any (possibly infinite) projective plane, distinct lines have distinct point sets. -/
theorem ProjectivePlane.lineSet_injective {P L : Type*} [Membership P L] [ProjectivePlane P L] :
    Function.Injective (fun l : L ↦ {p : P | p ∈ l}) := by
  intro l₁ l₂ h
  obtain ⟨p₁, p₂, _, hp₁₂, -, -, hp₁, hp₂, -⟩ :=
    ProjectivePlane.exists_three_points_mem (P := P) l₁
  exact PartialLinear.eq_of_ne_point hp₁₂ hp₁ hp₂
    ((Set.ext_iff.mp h p₁).mp hp₁) ((Set.ext_iff.mp h p₂).mp hp₂)

private lemma choose_two_mul_two (n : ℕ) : n.choose 2 * 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))

private lemma exists_isTDesign_of_existsFiniteProjectivePlane {q : ℕ} (hq : 2 ≤ q)
    (hplane : ExistsFiniteProjectivePlane q) :
    ∃ B : Finset (Finset (Fin (q ^ 2 + q + 1))), B.IsTDesign 2 (q ^ 2 + q + 1) (q + 1) 1 := by
  -- Step 1: Compute `|P| = q^2 + q + 1` via the Levi-graph Moore bound and map to `Fin`.
  obtain ⟨P, L, _, _, _, _, hord⟩ := existsFiniteProjectivePlane_iff.mp hplane
  classical
  cases nonempty_fintype P
  cases nonempty_fintype L
  have hmoore := ProjectivePlane.fintypeCard_leviGraph_eq_mooreBound (P := P) (L := L)
  rw [Fintype.card_sum, ← ProjectivePlane.card_points_eq_card_lines P L, hord] at hmoore
  have hsq : (q + 1) ^ 2 - (q + 1) + 1 = q ^ 2 + q + 1 := by
    have hsub : (q + 1) ^ 2 = (q ^ 2 + q) + (q + 1) := by ring
    omega
  rw [hsq] at hmoore
  have hcardP : Fintype.card P = q ^ 2 + q + 1 := by omega
  let e : P ≃ Fin (q ^ 2 + q + 1) := Fintype.equivFinOfCardEq hcardP
  let lineBlock : L → Finset (Fin (q ^ 2 + q + 1)) :=
    fun l ↦ (Finset.univ.filter fun p : P ↦ p ∈ l).map e.toEmbedding
  have hline_inj : Function.Injective lineBlock := by
    intro l₁ l₂ heq
    have hset : {p : P | p ∈ l₁} = {p : P | p ∈ l₂} := by
      ext p
      have hmem : e p ∈ lineBlock l₁ ↔ e p ∈ lineBlock l₂ := by rw [heq]
      simpa [lineBlock] using hmem
    exact ProjectivePlane.lineSet_injective hset
  -- Step 2: Build an incidence iso onto `B` and convert `IsSteinerTwoDesign` to `IsTDesign`.
  let B : Finset (Finset (Fin (q ^ 2 + q + 1))) := Finset.univ.image lineBlock
  let lineEquiv : L ≃ B :=
    { toFun := fun l ↦ ⟨lineBlock l, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩
      invFun := fun β ↦ (Finset.mem_image.mp β.property).choose
      left_inv := fun l ↦ hline_inj (Finset.mem_image.mp
        (Finset.mem_image_of_mem lineBlock (Finset.mem_univ l))).choose_spec.2
      right_inv := fun β ↦ Subtype.ext (Finset.mem_image.mp β.property).choose_spec.2 }
  let φ : Iso P L (Fin (q ^ 2 + q + 1)) B :=
    { pointEquiv := e
      lineEquiv := lineEquiv
      mem_iff' := fun {p l} ↦ by
        rw [Finset.mem_blockSubtype_iff]
        simp [lineEquiv, lineBlock] }
  have hStP : IsSteinerTwoDesign P L (q + 1) := hord ▸ ProjectivePlane.instIsSteinerTwoDesign
  have hStB : IsSteinerTwoDesign (Fin (q ^ 2 + q + 1)) B (q + 1) :=
    φ.isSteinerTwoDesign_iff.mp hStP
  have hbibd : B.IsBIBD (q ^ 2 + q + 1) (q + 1) 1 :=
    (Finset.isBIBD_one_iff_configurationIsSteinerTwoDesign (by omega : 2 ≤ q + 1)).mpr
      ⟨Fintype.card_fin _, hStB⟩
  exact ⟨B, (Finset.isBIBD_def _ _ _ _).mp hbibd⟩

private lemma existsFiniteProjectivePlane_of_exists_isTDesign {q : ℕ} (hq : 2 ≤ q)
    (hBex : ∃ B : Finset (Finset (Fin (q ^ 2 + q + 1))),
      B.IsTDesign 2 (q ^ 2 + q + 1) (q + 1) 1) :
    ExistsFiniteProjectivePlane q := by
  -- Step 1: Convert `IsTDesign` to `IsSteinerTwoDesign` and deduce `#B = q^2 + q + 1`.
  obtain ⟨B, hB⟩ := hBex
  have hbibd : B.IsBIBD (q ^ 2 + q + 1) (q + 1) 1 := (Finset.isBIBD_def _ _ _ _).mpr hB
  have hSt : IsSteinerTwoDesign (Fin (q ^ 2 + q + 1)) B (q + 1) :=
    ((Finset.isBIBD_one_iff_configurationIsSteinerTwoDesign (by omega : 2 ≤ q + 1)).mp hbibd).2
  let _ : IsSteinerTwoDesign (Fin (q ^ 2 + q + 1)) B (q + 1) := hSt
  have hmul := hB.card_mul_choose_eq
  have hmul2 : #B * ((q + 1) * q) = (q ^ 2 + q + 1) * ((q + 1) * q) := by
    have h1 : (q + 1).choose 2 * 2 = (q + 1) * q := by
      rw [choose_two_mul_two, Nat.add_sub_cancel]
    have h2 : (q ^ 2 + q + 1).choose 2 * 2 = (q ^ 2 + q + 1) * (q ^ 2 + q) := by
      rw [choose_two_mul_two, Nat.add_sub_cancel]
    calc #B * ((q + 1) * q)
        = (#B * (q + 1).choose 2) * 2 := by rw [← h1, mul_assoc]
      _ = (q ^ 2 + q + 1).choose 2 * 2 := by rw [hmul, one_mul]
      _ = (q ^ 2 + q + 1) * (q ^ 2 + q) := h2
      _ = (q ^ 2 + q + 1) * ((q + 1) * q) := by ring
  have hq_sq : 2 * q ≤ q ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right q hq
  have hcardB : #B = q ^ 2 + q + 1 :=
    Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (by omega) (by omega)) hmul2
  have hcard_eq : Fintype.card (Fin (q ^ 2 + q + 1)) = Fintype.card B := by
    rw [Fintype.card_fin, Fintype.card_coe, hcardB]
  -- Step 2: Establish `HasLines` and `HasPoints` by point/line counting and symmetric duality.
  have hex_pt : ∀ β : B, ∃ p : Fin (q ^ 2 + q + 1), p ∉ β := by
    intro β
    have hnot : ¬ (Finset.univ : Finset (Fin (q ^ 2 + q + 1))) ⊆ β.val := fun hsub ↦ by
      have hle := Finset.card_le_card hsub
      rw [hB.card_block β.property, Finset.card_univ, Fintype.card_fin] at hle
      omega
    obtain ⟨p, -, hp⟩ := Finset.not_subset.mp hnot
    exact ⟨p, hp⟩
  have hex_ln : ∀ p : Fin (q ^ 2 + q + 1), ∃ β : B, p ∉ β := by
    intro p
    have hdeg := hB.card_filter_mem_mul_eq (by decide : 1 ≤ 2) p
    simp only [Nat.add_sub_cancel, show (2 : ℕ) - 1 = 1 from rfl,
      Nat.choose_one_right, one_mul] at hdeg
    have hdeg_eq : #(B.filter (p ∈ ·)) = q + 1 := by
      apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < q)
      rw [hdeg]
      ring
    have hnot : ¬ B ⊆ B.filter (p ∈ ·) := fun hsub ↦ by
      have hle := Finset.card_le_card hsub
      rw [hdeg_eq, hcardB] at hle
      omega
    obtain ⟨β, hβB, hβnot⟩ := Finset.not_subset.mp hnot
    exact ⟨⟨β, hβB⟩, fun hpβ ↦ hβnot (Finset.mem_filter.mpr ⟨hβB, hpβ⟩)⟩
  let hlines : HasLines (Fin (q ^ 2 + q + 1)) B :=
    { exists_point := hex_pt
      exists_line := hex_ln
      eq_or_eq := hSt.partialLinear.eq_or_eq
      mkLine := fun hne ↦ (hSt.existsUnique_line hne).choose
      mkLine_ax := fun hne ↦ (hSt.existsUnique_line hne).choose_spec.1 }
  let _ : HasLines (Fin (q ^ 2 + q + 1)) B := hlines
  let hpts : HasPoints (Fin (q ^ 2 + q + 1)) B := HasLines.hasPoints hcard_eq
  -- Step 3: Exhibit three points `(p₁, p₂, p₃)` and three lines `(l₁, l₂, l₃)` in general position.
  obtain ⟨β₂, hβ₂⟩ := Finset.card_pos.mp (by rw [hcardB]; positivity)
  let l₂ : B := ⟨β₂, hβ₂⟩
  have hcard_l₂ : #l₂.val = q + 1 := hB.card_block l₂.property
  obtain ⟨q₀, hq₀l₂⟩ := Finset.card_pos.mp (by rw [hcard_l₂]; omega : 0 < #l₂.val)
  have hcard_e₁ : #(l₂.val.erase q₀) = q := by rw [Finset.card_erase_of_mem hq₀l₂, hcard_l₂]; omega
  obtain ⟨p₂, hp₂e₁⟩ := Finset.card_pos.mp (by rw [hcard_e₁]; omega : 0 < #(l₂.val.erase q₀))
  have hq₀p₂ : q₀ ≠ p₂ := (Finset.mem_erase.mp hp₂e₁).1.symm
  have hp₂l₂ : p₂ ∈ l₂.val := Finset.mem_of_mem_erase hp₂e₁
  have hcard_e₂ : #((l₂.val.erase q₀).erase p₂) = q - 1 := by
    rw [Finset.card_erase_of_mem hp₂e₁, hcard_e₁]
  obtain ⟨p₃, hp₃e₂⟩ :=
    Finset.card_pos.mp (by rw [hcard_e₂]; omega : 0 < #((l₂.val.erase q₀).erase p₂))
  have hp₂p₃ : p₂ ≠ p₃ := (Finset.mem_erase.mp hp₃e₂).1.symm
  have hq₀p₃ : q₀ ≠ p₃ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp₃e₂)).1.symm
  have hp₃l₂ : p₃ ∈ l₂.val := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp₃e₂)
  obtain ⟨x, hxl₂⟩ := hex_pt l₂
  have hpx : p₂ ≠ x := fun heq ↦ hxl₂ (heq ▸ hp₂l₂)
  let l₃ : B := HasLines.mkLine hpx
  have hl₃_ax : p₂ ∈ l₃ ∧ x ∈ l₃ := HasLines.mkLine_ax hpx
  have hl₃_ne_l₂ : l₃ ≠ l₂ := fun heq ↦ hxl₂ (heq ▸ hl₃_ax.2)
  have hcard_inter : 1 ≤ #(l₂.val ∩ l₃.val) :=
    Finset.card_pos.mpr ⟨p₂, Finset.mem_inter.mpr ⟨hp₂l₂, hl₃_ax.1⟩⟩
  have hcard_union : #(l₂.val ∪ l₃.val) ≤ 2 * q + 1 := by
    have hadd := Finset.card_union_add_card_inter l₂.val l₃.val
    rw [hcard_l₂, hB.card_block l₃.property] at hadd
    omega
  have hnot_union : ¬ (Finset.univ : Finset (Fin (q ^ 2 + q + 1))) ⊆ l₂.val ∪ l₃.val :=
      fun hsub ↦ by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨p₁, -, hp₁_not_union⟩ := Finset.not_subset.mp hnot_union
  have hp₁l₂ : p₁ ∉ l₂ := fun h ↦ hp₁_not_union (Finset.mem_union_left _ h)
  have hp₁l₃ : p₁ ∉ l₃ := fun h ↦ hp₁_not_union (Finset.mem_union_right _ h)
  have hp₁q₀ : p₁ ≠ q₀ := fun heq ↦ hp₁l₂ (heq ▸ hq₀l₂)
  let l₁ : B := HasLines.mkLine hp₁q₀
  have hl₁_ax : p₁ ∈ l₁ ∧ q₀ ∈ l₁ := HasLines.mkLine_ax hp₁q₀
  have hp₂l₁ : p₂ ∉ l₁ := fun h ↦
    hp₁l₂ ((PartialLinear.eq_of_ne_point hq₀p₂ hl₁_ax.2 h hq₀l₂ hp₂l₂) ▸ hl₁_ax.1)
  have hp₃l₁ : p₃ ∉ l₁ := fun h ↦
    hp₁l₂ ((PartialLinear.eq_of_ne_point hq₀p₃ hl₁_ax.2 h hq₀l₂ hp₃l₂) ▸ hl₁_ax.1)
  have hp₃l₃ : p₃ ∉ l₃ := fun h ↦
    hl₃_ne_l₂ (PartialLinear.eq_of_ne_point hp₂p₃ hl₃_ax.1 h hp₂l₂ hp₃l₂)
  -- Step 4: Assemble the `ProjectivePlane` instance and compute its order `q`.
  let instPP : ProjectivePlane (Fin (q ^ 2 + q + 1)) B :=
    { hpts, hlines with
      exists_config :=
        ⟨p₁, p₂, p₃, l₁, l₂, l₃, hp₁l₂, hp₁l₃, hp₂l₁, hp₂l₂, hl₃_ax.1, hp₃l₁, hp₃l₂, hp₃l₃⟩ }
  have hord : @ProjectivePlane.order (Fin (q ^ 2 + q + 1)) B _ instPP = q := by
    have hpc := @ProjectivePlane.pointCount_eq (Fin (q ^ 2 + q + 1)) B _ instPP _ _ l₂
    rw [Finset.pointCount_blockSubtype, hcard_l₂] at hpc
    omega
  exact hord ▸ @existsFiniteProjectivePlane_of_projectivePlane
    (Fin (q ^ 2 + q + 1)) B _ inferInstance inferInstance instPP

/-- For every `q ≥ 2`, there exists a finite projective plane of order `q` if and only if there
exists a Steiner `2`-design `S(2, q + 1, q ^ 2 + q + 1)` on `Fin (q ^ 2 + q + 1)`. -/
theorem existsFiniteProjectivePlane_iff_exists_isTDesign {q : ℕ} (hq : 2 ≤ q) :
    ExistsFiniteProjectivePlane q ↔
      ∃ B : Finset (Finset (Fin (q ^ 2 + q + 1))), B.IsTDesign 2 (q ^ 2 + q + 1) (q + 1) 1 :=
  ⟨exists_isTDesign_of_existsFiniteProjectivePlane hq,
    existsFiniteProjectivePlane_of_exists_isTDesign hq⟩

/-- Equivalent Steiner `2`-design formulation of `Configuration.PrimePowerConjecture`: every
`q ≥ 2` admitting a `2`-`(q ^ 2 + q + 1, q + 1, 1)`-design is a prime power. -/
theorem primePowerConjecture_iff_isTDesign :
    PrimePowerConjecture ↔
      ∀ q : ℕ, 2 ≤ q →
        (∃ B : Finset (Finset (Fin (q ^ 2 + q + 1))), B.IsTDesign 2 (q ^ 2 + q + 1) (q + 1) 1) →
          IsPrimePow q := by
  rw [primePowerConjecture_iff]
  refine ⟨fun h q hq hB ↦ h q ((existsFiniteProjectivePlane_iff_exists_isTDesign hq).mpr hB),
    fun h q hq ↦ ?_⟩
  by_cases hq2 : 2 ≤ q
  · exact h q hq2 ((existsFiniteProjectivePlane_iff_exists_isTDesign hq2).mp hq)
  · exact False.elim (not_existsFiniteProjectivePlane_of_lt_two (by omega) hq)

/-- Conditional on `Configuration.PrimePowerConjecture`, if `2 ≤ q` and there exists a
`2`-`(q ^ 2 + q + 1, q + 1, 1)`-design on `Fin (q ^ 2 + q + 1)`, then `q` is a prime power. -/
theorem PrimePowerConjecture.isPrimePow_of_isTDesign (h : PrimePowerConjecture) {q : ℕ}
    (hq : 2 ≤ q) {B : Finset (Finset (Fin (q ^ 2 + q + 1)))}
    (hB : B.IsTDesign 2 (q ^ 2 + q + 1) (q + 1) 1) : IsPrimePow q :=
  (primePowerConjecture_iff_isTDesign.mp h) q hq ⟨B, hB⟩

end SteinerTwoDesignEquivalence

/-! ### Unconditional prime-power realizations, low-order witnesses, and `q = 1` sharpness -/

section BaseCasesAndSharpness

/-- Every prime power `q` admits a finite projective plane of order `q`. -/
theorem existsFiniteProjectivePlane_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ExistsFiniteProjectivePlane q := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  exact existsFiniteProjectivePlane_of_prime_pow hp hk.ne'

/-- Every prime power `q` (which automatically satisfies `2 ≤ q`) admits a Steiner `2`-design
`S(2, q + 1, q ^ 2 + q + 1)` on `Fin (q ^ 2 + q + 1)`. -/
theorem exists_isTDesign_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ B : Finset (Finset (Fin (q ^ 2 + q + 1))), B.IsTDesign 2 (q ^ 2 + q + 1) (q + 1) 1 :=
  (existsFiniteProjectivePlane_iff_exists_isTDesign hq.two_le).mp
    (existsFiniteProjectivePlane_of_isPrimePow hq)

/-- Concrete Fano plane `S(2, 3, 7)` witness at `q = 2`: `SteinerTriple.fanoBlocks` is a
`2`-`(7, 3, 1)`-design, a finite projective plane of order `2` exists, and `2` is a prime power. -/
theorem fanoBlocks_isTDesign_and_isPrimePow :
    SteinerTriple.fanoBlocks.IsTDesign 2 (2 ^ 2 + 2 + 1) (2 + 1) 1 ∧
      ExistsFiniteProjectivePlane 2 ∧ IsPrimePow 2 := by
  have hbibd : SteinerTriple.fanoBlocks.IsBIBD (Fintype.card (Fin 7)) 3 1 :=
    SteinerTriple.isBIBD SteinerTriple.fanoBlocks
  rw [Fintype.card_fin] at hbibd
  exact ⟨(Finset.isBIBD_def (2 ^ 2 + 2 + 1) (2 + 1) 1 SteinerTriple.fanoBlocks).mp hbibd,
    existsFiniteProjectivePlane_two, Nat.prime_two.isPrimePow⟩

/-- Concrete `PG(2, 3)` `S(2, 4, 13)` witness at `q = 3`: there exists a `2`-`(13, 4, 1)`-design
on `Fin 13`, a finite projective plane of order `3` exists, and `3` is a prime power. -/
theorem exists_isTDesign_three_and_isPrimePow :
    (∃ B : Finset (Finset (Fin (3 ^ 2 + 3 + 1))), B.IsTDesign 2 (3 ^ 2 + 3 + 1) (3 + 1) 1) ∧
      ExistsFiniteProjectivePlane 3 ∧ IsPrimePow 3 :=
  ⟨(existsFiniteProjectivePlane_iff_exists_isTDesign (by decide : 2 ≤ 3)).mp
      existsFiniteProjectivePlane_three,
    existsFiniteProjectivePlane_three, Nat.prime_three.isPrimePow⟩

/-- Sharpness witness at `q = 1`: the complete `2`-subset family on `Fin 3`,
`(Finset.univ : Finset (Fin 3)).powersetCard 2`, satisfies `IsTDesign 2 (1 ^ 2 + 1 + 1) (1 + 1) 1`
(`S(2, 2, 3)`), yet no finite projective plane of order `1` exists and `1` is not a prime power. -/
theorem powersetCard_two_fin_three_isTDesign_and_not_plane :
    ((Finset.univ : Finset (Fin 3)).powersetCard 2).IsTDesign 2 (1 ^ 2 + 1 + 1) (1 + 1) 1 ∧
      ¬ ExistsFiniteProjectivePlane 1 ∧ ¬ IsPrimePow 1 := by
  refine ⟨?_, not_existsFiniteProjectivePlane_one, not_isPrimePow_one⟩
  simpa using Finset.isTDesign_powersetCard_univ (V := Fin 3) (t := 2) (k := 2)
    (by decide) (by decide)

/-- Strict necessity of `2 ≤ q` in `Configuration.existsFiniteProjectivePlane_iff_exists_isTDesign`
and `Configuration.primePowerConjecture_iff_isTDesign`: dropping `2 ≤ q` yields a false statement,
unconditionally refuted at `q = 1` by `S(2, 2, 3)`. -/
theorem not_forall_isTDesign_imp_isPrimePow :
    ¬ ∀ q : ℕ,
      (∃ B : Finset (Finset (Fin (q ^ 2 + q + 1))), B.IsTDesign 2 (q ^ 2 + q + 1) (q + 1) 1) →
        IsPrimePow q := by
  intro h
  obtain ⟨hdes, _, hnot_pp⟩ := powersetCard_two_fin_three_isTDesign_and_not_plane
  exact hnot_pp (h 1 ⟨(Finset.univ : Finset (Fin 3)).powersetCard 2, hdes⟩)

end BaseCasesAndSharpness

end Configuration
