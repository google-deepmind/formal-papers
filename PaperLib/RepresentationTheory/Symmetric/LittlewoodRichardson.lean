module

public import Mathlib.LinearAlgebra.DirectSum.Finite
public import PaperLib.RepresentationTheory.Symmetric.OuterInduction
public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic

import PaperLib.RepresentationTheory.Symmetric.Alternating
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.LittlewoodRichardson

/-!
# Littlewood–Richardson, Pieri, and Dual Pieri Rules for Specht Modules

Using the outer induction product `TauCeti.ClassFunction.outerIndProd`, the outer tensor induction
`FDRep.outerTensorInd`, and the multiplicativity of `TauCeti.frobeniusCharacteristicPoly` from
`PaperLib.RepresentationTheory.Symmetric.OuterInduction`, this module translates the
Littlewood–Richardson, Pieri, and dual Pieri expansions of Schur polynomials into character
identities, Specht-module decompositions over $\mathbb{Q}$ and $\mathbb{C}$, branching
multiplicities along `Equiv.Perm.finSumPermHom`, and concrete separation in $S_4$.

## Main declarations

- `YoungDiagram.instDecidableInterlacedByLR`, `YoungDiagram.instDecidableIsVerticalStripLR`:
  decidability of horizontal-strip interlacing and vertical-strip containment on Young diagrams.
- `TauCeti.littlewoodRichardsonCoeff`, `TauCeti.outerIndProd_spechtChar_eq_sum`,
  `TauCeti.nonempty_iso_outerTensorInd_spechtModule_directSum`,
  `TauCeti.finrank_hom_spechtModule_outerTensorInd`,
  `TauCeti.finrank_hom_externalTensor_spechtModule_res_finSumPermHom`: the Littlewood–Richardson
  rule for characters, Specht modules over $\mathbb{Q}$ and $\mathbb{C}$, and block restrictions.
- `TauCeti.outerIndProd_spechtChar_indiscrete_eq_sum`,
  `TauCeti.nonempty_iso_outerTensorInd_spechtModule_indiscrete`,
  `TauCeti.outerIndProd_spechtChar_ones_eq_sum`,
  `TauCeti.nonempty_iso_outerTensorInd_spechtModule_ones`: the Pieri and dual Pieri rules.
- `Nat.Partition.twoTwo`, `TauCeti.finrank_hom_spechtModule_twoTwo_outerTensorInd`,
  `TauCeti.finrank_hom_spechtModule_ones_four_outerTensorInd`: concrete separation of outer
  induction multiplicities in $S_4$.
-/

public section

open CategoryTheory MvPolynomial Finset

namespace YoungDiagram

/-- Decidability of `YoungDiagram.InterlacedBy` via bounded row-length comparisons. -/
instance instDecidableInterlacedByLR (μ ν : YoungDiagram) : Decidable (μ.InterlacedBy ν) :=
  decidable_of_iff
    (∀ i < max (μ.colLen 0) (ν.colLen 0), μ.rowLen (i + 1) ≤ ν.rowLen i ∧ ν.rowLen i ≤ μ.rowLen i)
    ⟨fun h ↦ interlacedBy_iff.mpr fun i ↦ by
      by_cases hi : i < max (μ.colLen 0) (ν.colLen 0)
      · exact h i hi
      · have hμ : μ.colLen 0 ≤ i := (le_max_left _ _).trans (not_lt.mp hi)
        have hν : ν.colLen 0 ≤ i := (le_max_right _ _).trans (not_lt.mp hi)
        rw [rowLen_eq_zero_iff.mpr (hμ.trans (Nat.le_succ i)),
          rowLen_eq_zero_iff.mpr hν, rowLen_eq_zero_iff.mpr hμ]
        exact ⟨le_rfl, le_rfl⟩,
     fun h i _ ↦ interlacedBy_iff.mp h i⟩

/-- Decidability of `YoungDiagram.IsVerticalStrip` via bounded row-length comparisons. -/
instance instDecidableIsVerticalStripLR (μ ν : YoungDiagram) : Decidable (μ.IsVerticalStrip ν) :=
  decidable_of_iff
    (∀ i < max (μ.colLen 0) (ν.colLen 0), ν.rowLen i ≤ μ.rowLen i ∧ μ.rowLen i ≤ ν.rowLen i + 1)
    ⟨fun h ↦ isVerticalStrip_iff.mpr fun i ↦ by
      by_cases hi : i < max (μ.colLen 0) (ν.colLen 0)
      · exact h i hi
      · have hμ : μ.colLen 0 ≤ i := (le_max_left _ _).trans (not_lt.mp hi)
        have hν : ν.colLen 0 ≤ i := (le_max_right _ _).trans (not_lt.mp hi)
        rw [rowLen_eq_zero_iff.mpr hν, rowLen_eq_zero_iff.mpr hμ]
        exact ⟨le_rfl, Nat.zero_le 1⟩,
     fun h i _ ↦ isVerticalStrip_iff.mp h i⟩

end YoungDiagram

namespace TauCeti

open YoungDiagram (ofPartition card_ofPartition)

/-! ### Littlewood–Richardson rule for Specht characters, modules, and restrictions -/

/-- The **Littlewood–Richardson coefficient** $c^\nu_{\lambda \mu} \in \mathbb{N}$ for partitions
$\lambda \vdash a$, $\mu \vdash b$, and $\nu \vdash (a + b)$. -/
noncomputable def littlewoodRichardsonCoeff {a b : ℕ}
    (lam : a.Partition) (mu : b.Partition) (nu : (a + b).Partition) : ℕ :=
  Nat.card (LRTableau (ofPartition lam) (ofPartition nu) (ofPartition mu))

/-- Defining equation for `TauCeti.littlewoodRichardsonCoeff` as the cardinality of
`TauCeti.LRTableau`. -/
theorem littlewoodRichardsonCoeff_def {a b : ℕ}
    (lam : a.Partition) (mu : b.Partition) (nu : (a + b).Partition) :
    littlewoodRichardsonCoeff lam mu nu =
      Nat.card (LRTableau (ofPartition lam) (ofPartition nu) (ofPartition mu)) := (rfl)

/-- Product of partition-indexed Schur polynomials in any finite alphabet `X` expanded with
`TauCeti.littlewoodRichardsonCoeff` multiplicities. -/
theorem schurPoly_mul_schurPoly_eq_sum_littlewoodRichardsonCoeff {R : Type*} [CommSemiring R]
    (X : Type*) [Fintype X] {a b : ℕ} (lam : a.Partition) (mu : b.Partition) :
    schurPoly X R lam * schurPoly X R mu =
      ∑ nu : (a + b).Partition, littlewoodRichardsonCoeff lam mu nu • schurPoly X R nu := by
  have h := diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau
    (N := Fintype.card X) (R := R) (ofPartition lam) (ofPartition mu)
  rw [card_ofPartition, card_ofPartition] at h
  have h' := congrArg (rename (Fintype.equivFin X).symm) h
  rw [map_mul, ← schurPoly_eq_rename, ← schurPoly_eq_rename, map_sum] at h'
  rw [h']
  exact Finset.sum_congr rfl fun nu _ ↦ by
    rw [map_nsmul, ← schurPoly_eq_rename, littlewoodRichardsonCoeff_def]

private theorem frobeniusCharacteristicPoly_fin_injective (n : ℕ) :
    Function.Injective (frobeniusCharacteristicPoly (Fin n) (n := n)) := fun _ _ hfg ↦
  (frobeniusCharacteristic (Fin n) n (by simp)).injective <| Subtype.ext <| by
    rwa [← frobeniusCharacteristicPoly_eq_frobeniusCharacteristic,
      ← frobeniusCharacteristicPoly_eq_frobeniusCharacteristic]

private theorem map_intCast_intClassFunction_spechtModule {R : Type*} [CommRing R] {n : ℕ}
    (lam : n.Partition) (π : Equiv.Perm (Fin n)) :
    (ClassFunction.map (Int.castRingHom R)
        (FDRep.intClassFunction (spechtModule (R := ℚ) lam))).val π = (spechtChar lam π : R) := by
  rw [ClassFunction.map_apply, FDRep.intClassFunction_apply, eq_intCast, ← spechtChar_def]

private theorem map_intClassFunction_spechtModule_eq_ofFDRep {n : ℕ} (lam : n.Partition) :
    ClassFunction.map (Int.castRingHom ℚ) (FDRep.intClassFunction (spechtModule (R := ℚ) lam)) =
      ClassFunction.ofFDRep (spechtModule (R := ℚ) lam) := by
  ext π
  rw [map_intCast_intClassFunction_spechtModule, ClassFunction.ofFDRep_apply, spechtChar_cast]

private theorem map_intClassFunction_spechtModule_eq_ofFDRepℂ {n : ℕ} (lam : n.Partition) :
    ClassFunction.map (Int.castRingHom ℂ) (FDRep.intClassFunction (spechtModule (R := ℚ) lam)) =
      ClassFunction.ofFDRep (spechtModuleℂ lam) := by
  ext π
  rw [map_intCast_intClassFunction_spechtModule, ClassFunction.ofFDRep_apply,
    character_spechtModuleℂ_intCast]

private theorem outerIndProd_spechtChar_of_schurPoly_mul {a b : ℕ}
    (lam : a.Partition) (mu : b.Partition) (c : (a + b).Partition → ℕ)
    (hschur : schurPoly (Fin (a + b)) ℂ lam * schurPoly (Fin (a + b)) ℂ mu =
      ∑ nu : (a + b).Partition, c nu • schurPoly (Fin (a + b)) ℂ nu) :
    ClassFunction.outerIndProd
        (FDRep.intClassFunction (spechtModule (R := ℚ) lam))
        (FDRep.intClassFunction (spechtModule (R := ℚ) mu)) =
      ∑ nu : (a + b).Partition, c nu • FDRep.intClassFunction (spechtModule (R := ℚ) nu) := by
  have hℂ : ClassFunction.outerIndProd (ClassFunction.ofFDRep (spechtModuleℂ lam))
      (ClassFunction.ofFDRep (spechtModuleℂ mu)) =
      ∑ nu : (a + b).Partition, c nu • ClassFunction.ofFDRep (spechtModuleℂ nu) := by
    apply frobeniusCharacteristicPoly_fin_injective (a + b)
    rw [frobeniusCharacteristicPoly_outerIndProd, ClassFunction.ofFDRep_eq_ofCharacter,
      ClassFunction.ofFDRep_eq_ofCharacter, frobeniusCharacteristicPoly_spechtCharacter,
      frobeniusCharacteristicPoly_spechtCharacter, hschur, map_sum]
    exact Finset.sum_congr rfl fun nu _ ↦ by
      rw [map_nsmul, ClassFunction.ofFDRep_eq_ofCharacter,
        frobeniusCharacteristicPoly_spechtCharacter]
  ext π
  refine Int.cast_injective (α := ℂ) ?_
  have hval := congrArg (fun f : ClassFunction ℂ (Equiv.Perm (Fin (a + b))) ↦ f.val π) hℂ
  rw [← map_intClassFunction_spechtModule_eq_ofFDRepℂ lam,
    ← map_intClassFunction_spechtModule_eq_ofFDRepℂ mu,
    ← ClassFunction.map_outerIndProd, ClassFunction.map_apply, eq_intCast] at hval
  rw [hval]
  simp [ClassFunction.ofFDRep_apply, character_spechtModuleℂ_intCast, ← spechtChar_def]

/-- **Littlewood–Richardson rule for complex Specht class functions**:
$(\chi^\lambda \circledast \chi^\mu) = \sum_{\nu \vdash a+b} c^\nu_{\lambda \mu}\, \chi^\nu$ in
$\mathrm{CF}_{\mathbb{C}}(S_{a+b})$. -/
theorem outerIndProd_spechtModuleℂ_eq_sum {a b : ℕ} (lam : a.Partition) (mu : b.Partition) :
    ClassFunction.outerIndProd (ClassFunction.ofFDRep (spechtModuleℂ lam))
        (ClassFunction.ofFDRep (spechtModuleℂ mu)) =
      ∑ nu : (a + b).Partition,
        littlewoodRichardsonCoeff lam mu nu • ClassFunction.ofFDRep (spechtModuleℂ nu) := by
  simpa only [ClassFunction.map_outerIndProd, map_sum, map_nsmul,
    map_intClassFunction_spechtModule_eq_ofFDRepℂ] using
    congrArg (ClassFunction.map (Int.castRingHom ℂ))
      (outerIndProd_spechtChar_of_schurPoly_mul lam mu (littlewoodRichardsonCoeff lam mu)
        (schurPoly_mul_schurPoly_eq_sum_littlewoodRichardsonCoeff (Fin (a + b)) lam mu))

/-- **Littlewood–Richardson rule for rational Specht class functions**:
$(\chi^\lambda \circledast \chi^\mu) = \sum_{\nu \vdash a+b} c^\nu_{\lambda \mu}\, \chi^\nu$ in
$\mathrm{CF}_{\mathbb{Q}}(S_{a+b})$. -/
theorem outerIndProd_spechtModule_eq_sum {a b : ℕ} (lam : a.Partition) (mu : b.Partition) :
    ClassFunction.outerIndProd (ClassFunction.ofFDRep (spechtModule (R := ℚ) lam))
        (ClassFunction.ofFDRep (spechtModule (R := ℚ) mu)) =
      ∑ nu : (a + b).Partition,
        littlewoodRichardsonCoeff lam mu nu • ClassFunction.ofFDRep (spechtModule (R := ℚ) nu) := by
  simpa only [ClassFunction.map_outerIndProd, map_sum, map_nsmul,
    map_intClassFunction_spechtModule_eq_ofFDRep] using
    congrArg (ClassFunction.map (Int.castRingHom ℚ))
      (outerIndProd_spechtChar_of_schurPoly_mul lam mu (littlewoodRichardsonCoeff lam mu)
        (schurPoly_mul_schurPoly_eq_sum_littlewoodRichardsonCoeff (Fin (a + b)) lam mu))

/-- **Littlewood–Richardson rule for integer Specht characters**: for every $\pi \in S_{a+b}$,
$(\chi^\lambda \circledast \chi^\mu)(\pi) = \sum_{\nu \vdash a+b} c^\nu_{\lambda \mu}\,
\chi^\nu(\pi)$ in $\mathbb{Z}$. -/
theorem outerIndProd_spechtChar_eq_sum {a b : ℕ}
    (lam : a.Partition) (mu : b.Partition) (π : Equiv.Perm (Fin (a + b))) :
    (ClassFunction.outerIndProd
        (FDRep.intClassFunction (spechtModule (R := ℚ) lam))
        (FDRep.intClassFunction (spechtModule (R := ℚ) mu))).val π =
      ∑ nu : (a + b).Partition, littlewoodRichardsonCoeff lam mu nu • spechtChar nu π := by
  simpa [← spechtChar_def] using
    congrArg (fun f : ClassFunction ℤ (Equiv.Perm (Fin (a + b))) ↦ f.val π)
      (outerIndProd_spechtChar_of_schurPoly_mul lam mu (littlewoodRichardsonCoeff lam mu)
        (schurPoly_mul_schurPoly_eq_sum_littlewoodRichardsonCoeff (Fin (a + b)) lam mu))

private theorem character_outerTensorInd_eq_sum {k : Type*} [Field k] {a b : ℕ}
    {V : FDRep k (Equiv.Perm (Fin a))} {W : FDRep k (Equiv.Perm (Fin b))}
    {ι : Type*} [Fintype ι] {c : ι → ℕ} {F : ι → FDRep k (Equiv.Perm (Fin (a + b)))}
    (hcf : ClassFunction.outerIndProd (ClassFunction.ofFDRep V) (ClassFunction.ofFDRep W) =
      ∑ i : ι, c i • ClassFunction.ofFDRep (F i)) :
    (FDRep.outerTensorInd V W).character = ∑ i : ι, c i • (F i).character := by
  funext π
  rw [FDRep.character_outerTensorInd,
    congrArg (fun f : ClassFunction k (Equiv.Perm (Fin (a + b))) ↦ f.val π) hcf]
  simp

private theorem nonempty_iso_outerTensorInd_directSum_of_outerIndProd_eq_sum
    {k ι : Type} [Field k] [CharZero k] [Fintype ι] {a b : ℕ}
    {V : FDRep k (Equiv.Perm (Fin a))} {W : FDRep k (Equiv.Perm (Fin b))}
    {F : ι → FDRep k (Equiv.Perm (Fin (a + b)))}
    (hcf : ClassFunction.outerIndProd (ClassFunction.ofFDRep V) (ClassFunction.ofFDRep W) =
      ∑ i : ι, ClassFunction.ofFDRep (F i)) :
    Nonempty (FDRep.outerTensorInd V W ≅
      FDRep.of (Representation.directSum fun i ↦ (F i).ρ)) := by
  apply FDRep.nonempty_iso_of_character_eq
  funext π
  rw [FDRep.character_outerTensorInd,
    congrArg (fun f : ClassFunction k (Equiv.Perm (Fin (a + b))) ↦ f.val π) hcf,
    FDRep.character_of, Representation.char_directSum]
  simp

/-- **Littlewood–Richardson module decomposition over $\mathbb{Q}$**:
$S^\lambda \circledast S^\mu \cong \bigoplus_{\nu \vdash a+b} (S^\nu)^{\oplus c^\nu_{\lambda \mu}}$
in `FDRep ℚ (Equiv.Perm (Fin (a + b)))`. -/
theorem nonempty_iso_outerTensorInd_spechtModule_directSum {a b : ℕ}
    (lam : a.Partition) (mu : b.Partition) :
    Nonempty (FDRep.outerTensorInd (spechtModule (R := ℚ) lam) (spechtModule (R := ℚ) mu) ≅
      FDRep.of (Representation.directSum
        fun i : Σ nu : (a + b).Partition, Fin (littlewoodRichardsonCoeff lam mu nu) ↦
          (spechtModule (R := ℚ) i.1).ρ)) :=
  nonempty_iso_outerTensorInd_directSum_of_outerIndProd_eq_sum <|
    (outerIndProd_spechtModule_eq_sum lam mu).trans (by simp [Fintype.sum_sigma])

/-- **Littlewood–Richardson module decomposition over $\mathbb{C}$**:
$S_{\mathbb{C}}^\lambda \circledast S_{\mathbb{C}}^\mu \cong \bigoplus_{\nu \vdash a+b}
(S_{\mathbb{C}}^\nu)^{\oplus c^\nu_{\lambda \mu}}$ in `FDRep ℂ (Equiv.Perm (Fin (a + b)))`. -/
theorem nonempty_iso_outerTensorInd_spechtModuleℂ_directSum {a b : ℕ}
    (lam : a.Partition) (mu : b.Partition) :
    Nonempty (FDRep.outerTensorInd (spechtModuleℂ lam) (spechtModuleℂ mu) ≅
      FDRep.of (Representation.directSum
        fun i : Σ nu : (a + b).Partition, Fin (littlewoodRichardsonCoeff lam mu nu) ↦
          (spechtModuleℂ i.1).ρ)) :=
  nonempty_iso_outerTensorInd_directSum_of_outerIndProd_eq_sum <|
    (outerIndProd_spechtModuleℂ_eq_sum lam mu).trans (by simp [Fintype.sum_sigma])

/-- Over $\mathbb{Q}$, $\dim_{\mathbb{Q}} \mathrm{Hom}_{\mathbb{Q}[S_{a+b}]}(S^\nu, S^\lambda
\circledast S^\mu) = c^\nu_{\lambda \mu}$. -/
@[simp]
theorem finrank_hom_spechtModule_outerTensorInd {a b : ℕ}
    (lam : a.Partition) (mu : b.Partition) (nu : (a + b).Partition) :
    Module.finrank ℚ
        (spechtModule (R := ℚ) nu ⟶
          FDRep.outerTensorInd (spechtModule (R := ℚ) lam) (spechtModule (R := ℚ) mu)) =
      littlewoodRichardsonCoeff lam mu nu := by
  rw [FDRep.finrank_hom_eq_sum_of_character_eq (spechtModule (R := ℚ) nu)
    (character_outerTensorInd_eq_sum (outerIndProd_spechtModule_eq_sum lam mu))]
  simp

/-- Over $\mathbb{C}$, $\dim_{\mathbb{C}} \mathrm{Hom}_{\mathbb{C}[S_{a+b}]}(S_{\mathbb{C}}^\nu,
S_{\mathbb{C}}^\lambda \circledast S_{\mathbb{C}}^\mu) = c^\nu_{\lambda \mu}$. -/
theorem finrank_hom_spechtModuleℂ_outerTensorInd {a b : ℕ}
    (lam : a.Partition) (mu : b.Partition) (nu : (a + b).Partition) :
    Module.finrank ℂ
        (spechtModuleℂ nu ⟶ FDRep.outerTensorInd (spechtModuleℂ lam) (spechtModuleℂ mu)) =
      littlewoodRichardsonCoeff lam mu nu := by
  rw [FDRep.finrank_hom_eq_sum_of_character_eq (spechtModuleℂ nu)
    (character_outerTensorInd_eq_sum (outerIndProd_spechtModuleℂ_eq_sum lam mu))]
  simp [finrank_hom_spechtModuleℂ]

/-- **Dual Littlewood–Richardson restriction rule**: restricting $S^\nu$ ($\nu \vdash a + b$) along
`Equiv.Perm.finSumPermHom a b` contains $S^\lambda \boxtimes S^\mu$ with multiplicity
$c^\nu_{\lambda \mu}$. -/
theorem finrank_hom_externalTensor_spechtModule_res_finSumPermHom {a b : ℕ}
    (lam : a.Partition) (mu : b.Partition) (nu : (a + b).Partition) :
    Module.finrank ℚ
        (FDRep.of (Representation.externalTensor
            (spechtModule (R := ℚ) lam).ρ (spechtModule (R := ℚ) mu).ρ) ⟶
          (Action.res (FGModuleCat ℚ) (Equiv.Perm.finSumPermHom a b)).obj
            (spechtModule (R := ℚ) nu)) =
      littlewoodRichardsonCoeff lam mu nu := by
  let _ : Invertible (Nat.card (Equiv.Perm (Fin (a + b))) : ℚ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [FDRep.finrank_hom_externalTensor_res_finSumPermHom, FDRep.finrank_hom_comm,
    finrank_hom_spechtModule_outerTensorInd]

/-! ### Pieri and dual Pieri rules for Specht modules -/

private theorem schurPoly_mul_indiscrete_eq_sum_ite {R : Type*} [CommSemiring R]
    (X : Type*) [Fintype X] {a b : ℕ} (lam : a.Partition) :
    schurPoly X R lam * schurPoly X R (_root_.Nat.Partition.indiscrete b) =
      ∑ nu : (a + b).Partition,
        (if (ofPartition nu).InterlacedBy (ofPartition lam) then 1 else 0) •
          schurPoly X R nu := by
  let _ : DecidableEq X := Classical.decEq X
  have hp := hsymm_mul_schurPoly (R := R) (σ := X) lam b
  rw [schurPoly_indiscrete, mul_comm, hp, Finset.filter_congr_decidable, Finset.sum_filter]
  refine Finset.sum_congr rfl fun nu _ ↦ ?_
  by_cases h : (ofPartition nu).InterlacedBy (ofPartition lam)
  · rw [ite_eq_left h, ite_eq_left h, one_smul]
  · rw [ite_eq_right h, ite_eq_right h, zero_smul]

private theorem schurPoly_mul_ones_eq_sum_ite {R : Type*} [CommSemiring R]
    (X : Type*) [Fintype X] {a b : ℕ} (lam : a.Partition) :
    schurPoly X R lam * schurPoly X R (Nat.Partition.ones b) =
      ∑ nu : (a + b).Partition,
        (if (ofPartition nu).IsVerticalStrip (ofPartition lam) then 1 else 0) •
          schurPoly X R nu := by
  have hp := esymm_mul_schurPoly (R := R) (σ := X) lam b
  rw [schurPoly_ones, mul_comm, hp, Finset.filter_congr_decidable, Finset.sum_filter]
  refine Finset.sum_congr rfl fun nu _ ↦ ?_
  by_cases h : (ofPartition nu).IsVerticalStrip (ofPartition lam)
  · rw [ite_eq_left h, ite_eq_left h, one_smul]
  · rw [ite_eq_right h, ite_eq_right h, zero_smul]

private theorem sum_boole_smul_intClassFunction_apply {n : ℕ} (P : n.Partition → Prop)
    [DecidablePred P] (π : Equiv.Perm (Fin n)) :
    (∑ nu : n.Partition,
        (if P nu then 1 else 0) • FDRep.intClassFunction (spechtModule (R := ℚ) nu)).val π =
      ∑ nu : {nu : n.Partition // P nu}, spechtChar nu.val π := by
  have h1 : (∑ nu : n.Partition,
      (if P nu then 1 else 0) • FDRep.intClassFunction (spechtModule (R := ℚ) nu)).val π =
      ∑ nu : n.Partition, if P nu then spechtChar nu π else 0 := by
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun nu _ ↦ ?_
    by_cases hP : P nu <;> simp [hP, ← spechtChar_def]
  rw [h1, ← Finset.sum_filter]
  exact (Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ Finset.mem_filter.mpr ⟨mem_univ _, x.property⟩)
    (fun _ _ _ _ hx ↦ Subtype.ext hx)
    (fun nu hnu ↦ ⟨⟨nu, (Finset.mem_filter.mp hnu).2⟩, mem_univ _, rfl⟩) fun _ _ ↦ rfl).symm

/-- **Pieri rule for integer Specht characters**: inducing $\chi^\lambda$ against $(b)$ sums
$\chi^\nu$ multiplicity-freely over horizontal strips $D(\nu) / D(\lambda)$. -/
theorem outerIndProd_spechtChar_indiscrete_eq_sum {a b : ℕ}
    (lam : a.Partition) (π : Equiv.Perm (Fin (a + b))) :
    (ClassFunction.outerIndProd
        (FDRep.intClassFunction (spechtModule (R := ℚ) lam))
        (FDRep.intClassFunction (spechtModule (R :=
            ℚ) (_root_.Nat.Partition.indiscrete b)))).val π =
      ∑ nu : {nu : (a + b).Partition // (ofPartition nu).InterlacedBy (ofPartition lam)},
        spechtChar nu.val π := by
  rw [congrArg (fun f : ClassFunction ℤ (Equiv.Perm (Fin (a + b))) ↦ f.val π)
    (outerIndProd_spechtChar_of_schurPoly_mul lam (_root_.Nat.Partition.indiscrete b)
      (fun nu ↦ if (ofPartition nu).InterlacedBy (ofPartition lam) then 1 else 0)
      (schurPoly_mul_indiscrete_eq_sum_ite (Fin (a + b)) lam))]
  exact sum_boole_smul_intClassFunction_apply _ π

/-- **Pieri rule for rational Specht class functions**. -/
theorem outerIndProd_spechtModule_indiscrete_eq_sum {a b : ℕ} (lam : a.Partition) :
    ClassFunction.outerIndProd (ClassFunction.ofFDRep (spechtModule (R := ℚ) lam))
        (ClassFunction.ofFDRep (spechtModule (R := ℚ) (_root_.Nat.Partition.indiscrete b))) =
      ∑ nu : {nu : (a + b).Partition // (ofPartition nu).InterlacedBy (ofPartition lam)},
        ClassFunction.ofFDRep (spechtModule (R := ℚ) nu.val) := by
  ext π
  have h := congrArg (Int.cast : ℤ → ℚ) (outerIndProd_spechtChar_indiscrete_eq_sum lam π)
  have hmap := congrArg (fun f : ClassFunction ℚ (Equiv.Perm (Fin (a + b))) ↦ f.val π)
    (ClassFunction.map_outerIndProd (Int.castRingHom ℚ)
      (FDRep.intClassFunction (spechtModule (R := ℚ) lam))
      (FDRep.intClassFunction (spechtModule (R := ℚ) (_root_.Nat.Partition.indiscrete b))))
  rw [map_intClassFunction_spechtModule_eq_ofFDRep, map_intClassFunction_spechtModule_eq_ofFDRep,
    ClassFunction.map_apply, eq_intCast] at hmap
  rw [← hmap, h]; simp [spechtChar_cast]

/-- **Pieri rule for complex Specht class functions**. -/
theorem outerIndProd_spechtModuleℂ_indiscrete_eq_sum {a b : ℕ} (lam : a.Partition) :
    ClassFunction.outerIndProd (ClassFunction.ofFDRep (spechtModuleℂ lam))
        (ClassFunction.ofFDRep (spechtModuleℂ (_root_.Nat.Partition.indiscrete b))) =
      ∑ nu : {nu : (a + b).Partition // (ofPartition nu).InterlacedBy (ofPartition lam)},
        ClassFunction.ofFDRep (spechtModuleℂ nu.val) := by
  ext π
  have h := congrArg (Int.cast : ℤ → ℂ) (outerIndProd_spechtChar_indiscrete_eq_sum lam π)
  have hmap := congrArg (fun f : ClassFunction ℂ (Equiv.Perm (Fin (a + b))) ↦ f.val π)
    (ClassFunction.map_outerIndProd (Int.castRingHom ℂ)
      (FDRep.intClassFunction (spechtModule (R := ℚ) lam))
      (FDRep.intClassFunction (spechtModule (R := ℚ) (_root_.Nat.Partition.indiscrete b))))
  rw [map_intClassFunction_spechtModule_eq_ofFDRepℂ, map_intClassFunction_spechtModule_eq_ofFDRepℂ,
    ClassFunction.map_apply, eq_intCast] at hmap
  rw [← hmap, h]; simp [character_spechtModuleℂ_intCast]

/-- **Pieri module decomposition over $\mathbb{Q}$**: $S^\lambda \circledast S^{(b)}$ decomposes
multiplicity-freely over horizontal strips $D(\nu) / D(\lambda)$. -/
theorem nonempty_iso_outerTensorInd_spechtModule_indiscrete {a b : ℕ} (lam : a.Partition) :
    Nonempty (FDRep.outerTensorInd (spechtModule (R := ℚ) lam)
        (spechtModule (R := ℚ) (_root_.Nat.Partition.indiscrete b)) ≅
      FDRep.of (Representation.directSum
        fun nu : {nu : (a + b).Partition // (ofPartition nu).InterlacedBy (ofPartition lam)} ↦
          (spechtModule (R := ℚ) nu.val).ρ)) :=
  nonempty_iso_outerTensorInd_directSum_of_outerIndProd_eq_sum
    (outerIndProd_spechtModule_indiscrete_eq_sum lam (b := b))

/-- **Pieri module decomposition over $\mathbb{C}$**. -/
theorem nonempty_iso_outerTensorInd_spechtModuleℂ_indiscrete {a b : ℕ} (lam : a.Partition) :
    Nonempty (FDRep.outerTensorInd (spechtModuleℂ lam)
        (spechtModuleℂ (_root_.Nat.Partition.indiscrete b)) ≅
      FDRep.of (Representation.directSum
        fun nu : {nu : (a + b).Partition // (ofPartition nu).InterlacedBy (ofPartition lam)} ↦
          (spechtModuleℂ nu.val).ρ)) :=
  nonempty_iso_outerTensorInd_directSum_of_outerIndProd_eq_sum
    (outerIndProd_spechtModuleℂ_indiscrete_eq_sum lam (b := b))

/-- **Pieri `{0, 1}` multiplicity formula over $\mathbb{Q}$**. -/
theorem finrank_hom_spechtModule_outerTensorInd_indiscrete {a b : ℕ}
    (lam : a.Partition) (nu : (a + b).Partition) :
    Module.finrank ℚ
        (spechtModule (R := ℚ) nu ⟶
          FDRep.outerTensorInd (spechtModule (R := ℚ) lam)
            (spechtModule (R := ℚ) (_root_.Nat.Partition.indiscrete b))) =
      if (ofPartition nu).InterlacedBy (ofPartition lam) then 1 else 0 := by
  have hchar : (FDRep.outerTensorInd (spechtModule (R := ℚ) lam)
      (spechtModule (R := ℚ) (_root_.Nat.Partition.indiscrete b))).character =
      ∑ kap : (a + b).Partition,
        (if (ofPartition kap).InterlacedBy (ofPartition lam) then 1 else 0) •
          (spechtModule (R := ℚ) kap).character :=
    character_outerTensorInd_eq_sum <| by
      simpa only [ClassFunction.map_outerIndProd, map_sum, map_nsmul,
        map_intClassFunction_spechtModule_eq_ofFDRep] using
        congrArg (ClassFunction.map (Int.castRingHom ℚ))
          (outerIndProd_spechtChar_of_schurPoly_mul lam (_root_.Nat.Partition.indiscrete b) _
            (schurPoly_mul_indiscrete_eq_sum_ite (Fin (a + b)) lam))
  rw [FDRep.finrank_hom_eq_sum_of_character_eq (spechtModule (R := ℚ) nu) hchar]
  simp

/-- **Pieri `{0, 1}` multiplicity formula over $\mathbb{C}$**. -/
theorem finrank_hom_spechtModuleℂ_outerTensorInd_indiscrete {a b : ℕ}
    (lam : a.Partition) (nu : (a + b).Partition) :
    Module.finrank ℂ
        (spechtModuleℂ nu ⟶
          FDRep.outerTensorInd (spechtModuleℂ lam)
            (spechtModuleℂ (_root_.Nat.Partition.indiscrete b))) =
      if (ofPartition nu).InterlacedBy (ofPartition lam) then 1 else 0 := by
  rw [finrank_hom_spechtModuleℂ_outerTensorInd, ← finrank_hom_spechtModule_outerTensorInd,
    finrank_hom_spechtModule_outerTensorInd_indiscrete]

/-- **Dual Pieri rule for integer Specht characters**: inducing $\chi^\lambda$ against $(1^b)$ sums
$\chi^\nu$ multiplicity-freely over vertical strips $D(\nu) / D(\lambda)$. -/
theorem outerIndProd_spechtChar_ones_eq_sum {a b : ℕ}
    (lam : a.Partition) (π : Equiv.Perm (Fin (a + b))) :
    (ClassFunction.outerIndProd
        (FDRep.intClassFunction (spechtModule (R := ℚ) lam))
        (FDRep.intClassFunction (spechtModule (R := ℚ) (Nat.Partition.ones b)))).val π =
      ∑ nu : {nu : (a + b).Partition // (ofPartition nu).IsVerticalStrip (ofPartition lam)},
        spechtChar nu.val π := by
  rw [congrArg (fun f : ClassFunction ℤ (Equiv.Perm (Fin (a + b))) ↦ f.val π)
    (outerIndProd_spechtChar_of_schurPoly_mul lam (Nat.Partition.ones b)
      (fun nu ↦ if (ofPartition nu).IsVerticalStrip (ofPartition lam) then 1 else 0)
      (schurPoly_mul_ones_eq_sum_ite (Fin (a + b)) lam))]
  exact sum_boole_smul_intClassFunction_apply _ π

/-- **Dual Pieri rule for rational Specht class functions**. -/
theorem outerIndProd_spechtModule_ones_eq_sum {a b : ℕ} (lam : a.Partition) :
    ClassFunction.outerIndProd (ClassFunction.ofFDRep (spechtModule (R := ℚ) lam))
        (ClassFunction.ofFDRep (spechtModule (R := ℚ) (Nat.Partition.ones b))) =
      ∑ nu : {nu : (a + b).Partition // (ofPartition nu).IsVerticalStrip (ofPartition lam)},
        ClassFunction.ofFDRep (spechtModule (R := ℚ) nu.val) := by
  ext π
  have h := congrArg (Int.cast : ℤ → ℚ) (outerIndProd_spechtChar_ones_eq_sum lam π)
  have hmap := congrArg (fun f : ClassFunction ℚ (Equiv.Perm (Fin (a + b))) ↦ f.val π)
    (ClassFunction.map_outerIndProd (Int.castRingHom ℚ)
      (FDRep.intClassFunction (spechtModule (R := ℚ) lam))
      (FDRep.intClassFunction (spechtModule (R := ℚ) (Nat.Partition.ones b))))
  rw [map_intClassFunction_spechtModule_eq_ofFDRep, map_intClassFunction_spechtModule_eq_ofFDRep,
    ClassFunction.map_apply, eq_intCast] at hmap
  rw [← hmap, h]; simp [spechtChar_cast]

/-- **Dual Pieri rule for complex Specht class functions**. -/
theorem outerIndProd_spechtModuleℂ_ones_eq_sum {a b : ℕ} (lam : a.Partition) :
    ClassFunction.outerIndProd (ClassFunction.ofFDRep (spechtModuleℂ lam))
        (ClassFunction.ofFDRep (spechtModuleℂ (Nat.Partition.ones b))) =
      ∑ nu : {nu : (a + b).Partition // (ofPartition nu).IsVerticalStrip (ofPartition lam)},
        ClassFunction.ofFDRep (spechtModuleℂ nu.val) := by
  ext π
  have h := congrArg (Int.cast : ℤ → ℂ) (outerIndProd_spechtChar_ones_eq_sum lam π)
  have hmap := congrArg (fun f : ClassFunction ℂ (Equiv.Perm (Fin (a + b))) ↦ f.val π)
    (ClassFunction.map_outerIndProd (Int.castRingHom ℂ)
      (FDRep.intClassFunction (spechtModule (R := ℚ) lam))
      (FDRep.intClassFunction (spechtModule (R := ℚ) (Nat.Partition.ones b))))
  rw [map_intClassFunction_spechtModule_eq_ofFDRepℂ, map_intClassFunction_spechtModule_eq_ofFDRepℂ,
    ClassFunction.map_apply, eq_intCast] at hmap
  rw [← hmap, h]; simp [character_spechtModuleℂ_intCast]

/-- **Dual Pieri module decomposition over $\mathbb{Q}$**: $S^\lambda \circledast S^{(1^b)}$
decomposes multiplicity-freely over vertical strips $D(\nu) / D(\lambda)$. -/
theorem nonempty_iso_outerTensorInd_spechtModule_ones {a b : ℕ} (lam : a.Partition) :
    Nonempty (FDRep.outerTensorInd (spechtModule (R := ℚ) lam)
        (spechtModule (R := ℚ) (Nat.Partition.ones b)) ≅
      FDRep.of (Representation.directSum
        fun nu : {nu : (a + b).Partition // (ofPartition nu).IsVerticalStrip (ofPartition lam)} ↦
          (spechtModule (R := ℚ) nu.val).ρ)) :=
  nonempty_iso_outerTensorInd_directSum_of_outerIndProd_eq_sum
    (outerIndProd_spechtModule_ones_eq_sum lam (b := b))

/-- **Dual Pieri module decomposition over $\mathbb{C}$**. -/
theorem nonempty_iso_outerTensorInd_spechtModuleℂ_ones {a b : ℕ} (lam : a.Partition) :
    Nonempty (FDRep.outerTensorInd (spechtModuleℂ lam)
        (spechtModuleℂ (Nat.Partition.ones b)) ≅
      FDRep.of (Representation.directSum
        fun nu : {nu : (a + b).Partition // (ofPartition nu).IsVerticalStrip (ofPartition lam)} ↦
          (spechtModuleℂ nu.val).ρ)) :=
  nonempty_iso_outerTensorInd_directSum_of_outerIndProd_eq_sum
    (outerIndProd_spechtModuleℂ_ones_eq_sum lam (b := b))

/-- **Dual Pieri `{0, 1}` multiplicity formula over $\mathbb{Q}$**. -/
theorem finrank_hom_spechtModule_outerTensorInd_ones {a b : ℕ}
    (lam : a.Partition) (nu : (a + b).Partition) :
    Module.finrank ℚ
        (spechtModule (R := ℚ) nu ⟶
          FDRep.outerTensorInd (spechtModule (R := ℚ) lam)
            (spechtModule (R := ℚ) (Nat.Partition.ones b))) =
      if (ofPartition nu).IsVerticalStrip (ofPartition lam) then 1 else 0 := by
  have hchar : (FDRep.outerTensorInd (spechtModule (R := ℚ) lam)
      (spechtModule (R := ℚ) (Nat.Partition.ones b))).character =
      ∑ kap : (a + b).Partition,
        (if (ofPartition kap).IsVerticalStrip (ofPartition lam) then 1 else 0) •
          (spechtModule (R := ℚ) kap).character :=
    character_outerTensorInd_eq_sum <| by
      simpa only [ClassFunction.map_outerIndProd, map_sum, map_nsmul,
        map_intClassFunction_spechtModule_eq_ofFDRep] using
        congrArg (ClassFunction.map (Int.castRingHom ℚ))
          (outerIndProd_spechtChar_of_schurPoly_mul lam (Nat.Partition.ones b) _
            (schurPoly_mul_ones_eq_sum_ite (Fin (a + b)) lam))
  rw [FDRep.finrank_hom_eq_sum_of_character_eq (spechtModule (R := ℚ) nu) hchar]
  simp

/-- **Dual Pieri `{0, 1}` multiplicity formula over $\mathbb{C}$**. -/
theorem finrank_hom_spechtModuleℂ_outerTensorInd_ones {a b : ℕ}
    (lam : a.Partition) (nu : (a + b).Partition) :
    Module.finrank ℂ
        (spechtModuleℂ nu ⟶
          FDRep.outerTensorInd (spechtModuleℂ lam) (spechtModuleℂ (Nat.Partition.ones b))) =
      if (ofPartition nu).IsVerticalStrip (ofPartition lam) then 1 else 0 := by
  rw [finrank_hom_spechtModuleℂ_outerTensorInd, ← finrank_hom_spechtModule_outerTensorInd,
    finrank_hom_spechtModule_outerTensorInd_ones]

end TauCeti

/-! ### Separation of outer-induction multiplicities in $S_4$ -/

namespace Nat.Partition

open YoungDiagram (ofPartition)

/-- The rectangular partition $(2, 2) \vdash 4$, having two parts equal to $2$. -/
def twoTwo : (4 : ℕ).Partition :=
  ofSums 4 {2, 2} (by simp)

/-- Defining equation for `Nat.Partition.twoTwo` via `Nat.Partition.ofSums`. -/
theorem twoTwo_def : twoTwo = ofSums 4 {2, 2} (by simp) := (rfl)

/-- The parts multiset of `Nat.Partition.twoTwo` is `{2, 2}`. -/
@[simp, grind =]
theorem twoTwo_parts : twoTwo.parts = {2, 2} := by
  simp [twoTwo_def, Multiset.filter_eq_self]

/-- Sorting the parts of `Nat.Partition.twoTwo` in descending order gives `[2, 2]`. -/
theorem sort_parts_twoTwo : twoTwo.parts.sort (· ≥ ·) = [2, 2] := by
  rw [twoTwo_parts, Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp),
    Multiset.sort_singleton]

/-- Row `0` of the diagram of `(2, 2)` has length `2`. -/
theorem rowLen_ofPartition_twoTwo_zero : (ofPartition twoTwo).rowLen 0 = 2 := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_twoTwo]; rfl

/-- Row `1` of the diagram of `(2, 2)` has length `2`. -/
theorem rowLen_ofPartition_twoTwo_one : (ofPartition twoTwo).rowLen 1 = 2 := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_twoTwo]; rfl

/-- Every row `i ≥ 2` of the diagram of `(2, 2)` has length `0`. -/
theorem rowLen_ofPartition_twoTwo_of_two_le {i : ℕ} (hi : 2 ≤ i) :
    (ofPartition twoTwo).rowLen i = 0 := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_twoTwo, List.getD_eq_default]
  simpa using hi

/-- The diagram $D((2))$ interlaces $D((2, 2))$, so $D((2, 2)) / D((2))$ is a horizontal strip. -/
theorem interlacedBy_twoTwo_indiscrete_two :
    (ofPartition twoTwo).InterlacedBy (ofPartition (indiscrete 2)) := by
  have hind : (indiscrete 2).parts.sort (· ≥ ·) = [2] := by
    rw [indiscrete_parts (by decide), Multiset.sort_singleton]
  rw [YoungDiagram.interlacedBy_iff]
  intro i
  match i with
  | 0 =>
    rw [rowLen_ofPartition_twoTwo_zero, rowLen_ofPartition_twoTwo_one,
      YoungDiagram.rowLen_ofPartition, hind]
    decide
  | 1 =>
    rw [rowLen_ofPartition_twoTwo_one, rowLen_ofPartition_twoTwo_of_two_le le_rfl,
      YoungDiagram.rowLen_ofPartition, hind]
    decide
  | k + 2 =>
    rw [rowLen_ofPartition_twoTwo_of_two_le (by omega),
      rowLen_ofPartition_twoTwo_of_two_le (by omega),
      YoungDiagram.rowLen_ofPartition, hind, List.getD_eq_default _ _ (by simp)]
    exact ⟨le_rfl, le_rfl⟩

/-- The diagram $D((2))$ does not interlace $D((1, 1, 1, 1))$. -/
theorem not_interlacedBy_ones_four_indiscrete_two :
    ¬ (ofPartition (TauCeti.Nat.Partition.ones 4)).InterlacedBy (ofPartition (indiscrete 2)) := by
  have hind : (indiscrete 2).parts.sort (· ≥ ·) = [2] := by
    rw [indiscrete_parts (by decide), Multiset.sort_singleton]
  rw [YoungDiagram.interlacedBy_iff]
  intro h
  have h0 := (h 0).2
  have hr0 : (ofPartition (indiscrete 2)).rowLen 0 = 2 := by
    rw [YoungDiagram.rowLen_ofPartition, hind]; rfl
  have ho0 := YoungDiagram.rowLen_ofPartition_ones_le_one 4 0
  omega

end Nat.Partition

namespace TauCeti

/-- In $S_4$, $\dim_{\mathbb{Q}} \mathrm{Hom}_{\mathbb{Q}[S_4]}(S^{(2,2)}, S^{(2)} \circledast
S^{(2)}) = 1$. -/
theorem finrank_hom_spechtModule_twoTwo_outerTensorInd :
    Module.finrank ℚ
        (spechtModule (R := ℚ) _root_.Nat.Partition.twoTwo ⟶
          FDRep.outerTensorInd (spechtModule (R := ℚ) (_root_.Nat.Partition.indiscrete 2))
            (spechtModule (R := ℚ) (_root_.Nat.Partition.indiscrete 2))) = 1 := by
  rw [finrank_hom_spechtModule_outerTensorInd_indiscrete (a := 2) (b := 2)
      (_root_.Nat.Partition.indiscrete 2) _root_.Nat.Partition.twoTwo,
    ite_eq_left _root_.Nat.Partition.interlacedBy_twoTwo_indiscrete_two]

/-- In $S_4$, $\dim_{\mathbb{Q}} \mathrm{Hom}_{\mathbb{Q}[S_4]}(S^{(1,1,1,1)}, S^{(2)} \circledast
S^{(2)}) = 0$. -/
theorem finrank_hom_spechtModule_ones_four_outerTensorInd :
    Module.finrank ℚ
        (spechtModule (R := ℚ) (Nat.Partition.ones 4) ⟶
          FDRep.outerTensorInd (spechtModule (R := ℚ) (_root_.Nat.Partition.indiscrete 2))
            (spechtModule (R := ℚ) (_root_.Nat.Partition.indiscrete 2))) = 0 := by
  rw [finrank_hom_spechtModule_outerTensorInd_indiscrete (a := 2) (b := 2)
      (_root_.Nat.Partition.indiscrete 2) (Nat.Partition.ones 4),
    ite_eq_right _root_.Nat.Partition.not_interlacedBy_ones_four_indiscrete_two]

end TauCeti
