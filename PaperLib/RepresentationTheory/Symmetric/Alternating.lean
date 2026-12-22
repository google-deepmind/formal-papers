module

public import TauCeti.RepresentationTheory.CharacterTable.FrobeniusSchur.InvolutionCount
public import TauCeti.RepresentationTheory.Induction.Clifford.Alternating.FixedConstituents
public import TauCeti.RepresentationTheory.RealForm
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

import TauCeti.CategoryTheory.Simple.Endomorphism
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.CharacterTable.FrobeniusSchur.RealForm
import TauCeti.RepresentationTheory.CharacterTable.FrobeniusSchur.TotallyOrthogonal
import TauCeti.RepresentationTheory.FDRep.Endomorphism
import TauCeti.RepresentationTheory.Induction.Clifford.Decomposition
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose
import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Total Orthogonality of Symmetric Groups and Restriction to the Alternating Group

This module establishes two global structural theorems in the characteristic-zero representation
theory of the symmetric group $S_n = \mathrm{Equiv.Perm}(\mathrm{Fin}\, n)$ for arbitrary
$n \in \mathbb{N}$:

1. **Total orthogonality and the Frobenius–Schur–Schensted identity**: For every partition
   $\lambda \vdash n$, the real scalar extension
   $S_{\mathbb{R}}^\lambda = \mathbb{R} \otimes_{\mathbb{Q}} S^\lambda$ (`TauCeti.spechtModuleℝ`)
   is a simple real form of the complex Specht module $S_{\mathbb{C}}^\lambda$
   (`TauCeti.spechtModuleℂ`), making $S_{\mathbb{C}}^\lambda$ realizable over $\mathbb{R}$ with
   Frobenius–Schur indicator $+1$. Because complex Specht modules exhaust the simple
   $\mathbb{C}[S_n]$-modules, every row of the complex character table of $S_n$ has
   Frobenius–Schur indicator $+1$, and the number of solutions of $\sigma^2 = 1$ in $S_n$ equals
   $\sum_{\lambda \vdash n} f^\lambda$.
2. **Frobenius's restriction dichotomy for $S_n \downarrow A_n$**: Restricting conjugate-partition
   Specht modules to $A_n$ produces isomorphic representations over both $\mathbb{Q}$ and
   $\mathbb{C}$, and for $n \ge 2$ the space of $A_n$-intertwiners between restricted Specht modules
   has dimension $[\lambda = \mu] + [\lambda = \mu^t]$. Consequently, over $\mathbb{C}$ the
   restriction $\mathrm{Res}^{S_n}_{A_n} S_{\mathbb{C}}^\lambda$ is simple if and only if $n \le 1$
   or $\lambda \ne \lambda^t$ (while over $\mathbb{Q}$, $\lambda \ne \lambda^t$ already yields a
   simple module with $1$-dimensional endomorphism algebra), restricted Specht modules are
   isomorphic if and only if $\lambda = \mu$ or $\lambda = \mu^t$, and for $n \ge 2$ with
   $\lambda^t = \lambda$ the complex restriction splits via Clifford theory into two non-isomorphic
   odd-conjugate simple summands of dimension $\tfrac{1}{2} f^\lambda$.

Finally, concrete witnesses on $S_3 \downarrow A_3$ separate the irreducible non-self-conjugate
restriction $\mathrm{Res}^{S_3}_{A_3} S_{\mathbb{C}}^{(3)} \cong
\mathrm{Res}^{S_3}_{A_3} S_{\mathbb{C}}^{(1,1,1)}$ from the reducible self-conjugate standard
restriction $\mathrm{Res}^{S_3}_{A_3} S_{\mathbb{C}}^{(2,1)}$.

## Main declarations

* `TauCeti.spechtModuleℝ`: the real Specht module $\mathbb{R} \otimes_{\mathbb{Q}} S^\lambda$ in
  `FDRep ℝ (Equiv.Perm (Fin n))`, together with `TauCeti.character_spechtModuleℝ_intCast`,
  `TauCeti.finrank_spechtModuleℝ`, and `TauCeti.instSimpleSpechtModuleℝ`.
* `TauCeti.isRealForm_spechtModuleℂ`, `TauCeti.isRealizableOverReal_spechtModuleℂ`,
  `TauCeti.frobeniusSchurIndicator_spechtModuleℂ`, and `TauCeti.sum_spechtChar_sq`: real-form
  realization and Frobenius–Schur indicator $+1$ for complex Specht modules.
* `TauCeti.frobeniusSchurIndicatorRow_perm_eq_one`,
  `TauCeti.card_squareRoot_one_perm_eq_sum_finrank_spechtModule`, and
  `TauCeti.card_filter_sq_eq_one_perm_eq_sum_card_standardYoungTableau`: total orthogonality of
  $S_n$ and the Frobenius–Schur–Schensted involution count for all $n \in \mathbb{N}$.
* `TauCeti.charTwistSpechtModuleConjugateIso`,
  `TauCeti.resAlternatingSpechtModuleConjugateIso`,
  `TauCeti.resAlternatingSpechtModuleℂConjugateIso`,
  `TauCeti.finrank_hom_resAlternating_spechtModule`, and
  `TauCeti.finrank_hom_resAlternating_spechtModuleℂ`: conjugate-transpose restriction isomorphisms
  and $A_n$-intertwining dimension formulas over $\mathbb{Q}$ and $\mathbb{C}$.
* `TauCeti.simple_resAlternating_spechtModuleℂ_iff`,
  `TauCeti.simple_resAlternating_spechtModule_of_ne_conjugate`,
  `TauCeti.nonempty_iso_resAlternating_spechtModule_iff`,
  `TauCeti.nonempty_iso_resAlternating_spechtModuleℂ_iff`,
  `TauCeti.exists_clifford_splitting_resAlternating_spechtModuleℂ`, and
  `TauCeti.even_finrank_spechtModule_of_conjugate_eq`: Frobenius's restriction dichotomy for
  $S_n \downarrow A_n$.
* `TauCeti.simple_resAlternating_spechtModuleℂ_indiscrete_three`,
  `TauCeti.not_simple_resAlternating_spechtModuleℂ_singletonSecondRow_one`, and
  `TauCeti.exists_splitting_resAlternating_spechtModuleℂ_singletonSecondRow_one`: concrete
  irreducible vs. reducible restriction witnesses on $S_3 \downarrow A_3$.

## References

* Aditya Khanna, *Enumeration of Odd-Dimensional Partitions modulo 4*, arXiv:2207.07513 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module
open scoped MonoidAlgebra TensorProduct

/-! ### Real Forms, Frobenius–Schur Indicators, and Involution Counting -/

section TotalOrthogonality

variable {n : ℕ}

private noncomputable local instance instInvertibleCardPermComplex :
    Invertible ((Nat.card (Equiv.Perm (Fin n)) : ℂ)) :=
  invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

/-- The real Specht module $\mathbb{R} \otimes_{\mathbb{Q}} S^\lambda$ associated to a partition
`lam` of `n`, defined as the scalar extension to `ℝ` of the rational Specht module
`TauCeti.spechtModule (R := ℚ) lam`. -/
noncomputable def spechtModuleℝ (lam : n.Partition) : FDRep ℝ (Equiv.Perm (Fin n)) :=
  FDRep.of (_root_.Representation.baseChange ℝ (spechtModule (R := ℚ) lam).ρ)

/-- Definitional equation expressing `TauCeti.spechtModuleℝ` as the bundled `ℝ`-base change of the
rational Specht representation. -/
theorem spechtModuleℝ_def (lam : n.Partition) :
    spechtModuleℝ lam =
      FDRep.of (_root_.Representation.baseChange ℝ (spechtModule (R := ℚ) lam).ρ) :=
  (rfl)

/-- The character of `TauCeti.spechtModuleℝ` is the rational Specht character mapped into `ℝ`. -/
theorem character_spechtModuleℝ (lam : n.Partition) (σ : Equiv.Perm (Fin n)) :
    (spechtModuleℝ lam).character σ =
      algebraMap ℚ ℝ ((spechtModule (R := ℚ) lam).character σ) := by
  rw [spechtModuleℝ_def, ← FDRep.character_ρ, FDRep.of_ρ']
  exact _root_.Representation.character_baseChange _ σ

/-- The character of the real Specht module `TauCeti.spechtModuleℝ` agrees with the integer-valued
Specht character `TauCeti.spechtChar` cast to `ℝ`. -/
@[simp, grind =]
theorem character_spechtModuleℝ_intCast (lam : n.Partition) (σ : Equiv.Perm (Fin n)) :
    (spechtModuleℝ lam).character σ = (spechtChar lam σ : ℝ) := by
  rw [character_spechtModuleℝ, ← spechtChar_cast, eq_ratCast, Rat.cast_intCast]

/-- Scalar extension from `ℚ` to `ℝ` preserves the dimension of the Specht module. -/
@[simp]
theorem finrank_spechtModuleℝ (lam : n.Partition) :
    finrank ℝ (spechtModuleℝ lam) = finrank ℚ (spechtModule (R := ℚ) lam) := by
  rw [spechtModuleℝ_def]
  exact Module.finrank_baseChange

/-- Every real Specht module `TauCeti.spechtModuleℝ lam` is simple in
`FDRep ℝ (Equiv.Perm (Fin n))`. -/
instance instSimpleSpechtModuleℝ (lam : n.Partition) : Simple (spechtModuleℝ lam) := by
  have : NeZero (Nat.card (Equiv.Perm (Fin n)) : ℝ) :=
    ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  apply CategoryTheory.simple_of_finrank_end_eq_one ℝ _
    (fun _ f _ ↦ .mk' ⟨_, Injective.comp_factorThru (𝟙 _) f⟩)
  rw [← (End.linearEquiv (R := ℝ) (X := spechtModuleℝ lam)).finrank_eq,
    (spechtModuleℝ lam).endIntertwiningAlgEquiv.toLinearEquiv.finrank_eq,
    spechtModuleℝ_def,
    FDRep.of_ρ' (_root_.Representation.baseChange ℝ (spechtModule (R := ℚ) lam).ρ),
    _root_.Representation.finrank_intertwiningMap_baseChange,
    (spechtModuleIntertwiningEndAlgEquiv lam).toLinearEquiv.finrank_eq,
    Module.finrank_self]

/-- The real Specht representation `(spechtModuleℝ lam).ρ` is a real form of the complex Specht
representation `(spechtModuleℂ lam).ρ` via cancellation of iterated base change
$\mathbb{C} \otimes_{\mathbb{R}} (\mathbb{R} \otimes_{\mathbb{Q}} S^\lambda) \simeq_{\mathbb{C}}
\mathbb{C} \otimes_{\mathbb{Q}} S^\lambda$. -/
theorem isRealForm_spechtModuleℂ (lam : n.Partition) :
    _root_.Representation.IsRealForm (spechtModuleℂ lam).ρ (spechtModuleℝ lam).ρ := by
  rw [spechtModuleℂ_def, spechtModuleℝ_def, _root_.Representation.isRealForm_iff,
    FDRep.of_ρ', FDRep.of_ρ']
  refine ⟨TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ (spechtModule (R := ℚ) lam),
    fun σ w ↦ ?_⟩
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
  | tmul r v => simp

/-- Every complex Specht representation `(spechtModuleℂ lam).ρ` is realizable over `ℝ`. -/
theorem isRealizableOverReal_spechtModuleℂ (lam : n.Partition) :
    _root_.Representation.IsRealizableOverReal (spechtModuleℂ lam).ρ :=
  (isRealForm_spechtModuleℂ lam).isRealizableOverReal

/-- Every complex Specht representation `(spechtModuleℂ lam).ρ` has Frobenius–Schur indicator
equal to `1`. -/
@[simp, grind =]
theorem frobeniusSchurIndicator_spechtModuleℂ_ρ (lam : n.Partition) :
    TauCeti.Representation.frobeniusSchurIndicator (spechtModuleℂ lam).ρ = 1 := by
  have : _root_.Representation.IsIrreducible (spechtModuleℂ lam).ρ :=
    FDRep.isIrreducible_of_simple (spechtModuleℂ lam)
  exact (isRealForm_spechtModuleℂ lam).frobeniusSchurIndicator_eq_one

/-- Every bundled complex Specht module `spechtModuleℂ lam` has Frobenius–Schur indicator `1`. -/
theorem frobeniusSchurIndicator_spechtModuleℂ (lam : n.Partition) :
    FDRep.frobeniusSchurIndicator (spechtModuleℂ lam) = 1 := by
  rw [FDRep.frobeniusSchurIndicator_def, frobeniusSchurIndicator_spechtModuleℂ_ρ]

/-- Summing the integer Specht character `spechtChar lam` over all squares in $S_n$ yields $n!$. -/
theorem sum_spechtChar_sq (lam : n.Partition) :
    ∑ σ : Equiv.Perm (Fin n), spechtChar lam (σ ^ 2) = n.factorial := by
  apply Int.cast_injective (α := ℂ)
  have hfs := frobeniusSchurIndicator_spechtModuleℂ_ρ lam
  rw [TauCeti.Representation.frobeniusSchurIndicator_def] at hfs
  have hcard : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [hcard, inv_mul_eq_one₀ hne] at hfs
  push_cast
  simpa only [FDRep.character_ρ, character_spechtModuleℂ_intCast] using hfs.symm

/-- Every row of the complex character table of the symmetric group `Equiv.Perm (Fin n)` has
Frobenius–Schur indicator `1`, so every finite symmetric group is totally orthogonal. -/
@[simp, grind =]
theorem frobeniusSchurIndicatorRow_perm_eq_one
    (i : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin n))))) :
    frobeniusSchurIndicatorRow ℂ i = 1 := by
  rw [frobeniusSchurIndicatorRow_def]
  let X : FDRep ℂ (Equiv.Perm (Fin n)) := FDRep.of (irreducibleRepresentation ℂ i)
  have hX : _root_.Representation.IsIrreducible X.ρ := by
    rw [FDRep.of_ρ']
    infer_instance
  have : Simple X := FDRep.simple_of_isIrreducible X
  obtain ⟨lam, ⟨e⟩, -⟩ := existsUnique_nonempty_iso_spechtModuleℂ X
  have heq : (irreducibleRepresentation ℂ i).Equiv (spechtModuleℂ lam).ρ :=
    FDRep.of_ρ' (irreducibleRepresentation ℂ i) ▸ FDRep.isoToEquiv e
  rw [TauCeti.Representation.frobeniusSchurIndicator_eq_of_equiv heq,
    frobeniusSchurIndicator_spechtModuleℂ_ρ]

/-- The sum of the irreducible complex character degrees of `Equiv.Perm (Fin n)` equals the sum of
the dimensions of the rational Specht modules across all partitions of `n`. -/
theorem sum_characterDegree_perm_eq_sum_finrank_spechtModule (n : ℕ) :
    ∑ i : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin n)))),
        characterDegree ℂ (G := Equiv.Perm (Fin n)) i =
      ∑ lam : n.Partition, finrank ℚ (spechtModule (R := ℚ) lam) := by
  let G := Equiv.Perm (Fin n)
  let f : n.Partition → Fin (Nat.card (ConjClasses G)) := fun lam ↦
    (finEquivIrreducibleCharacters ℂ G).symm
      ⟨(spechtModuleℂ lam).character,
        FDRep.character_mem_irreducibleCharacters (spechtModuleℂ lam)⟩
  have hf_char (lam : n.Partition) :
      irreducibleCharacter ℂ (f lam) = (spechtModuleℂ lam).character := by
    rw [← coe_finEquivIrreducibleCharacters_apply]
    exact congrArg Subtype.val ((finEquivIrreducibleCharacters ℂ G).apply_symm_apply _)
  have hf_inj : Function.Injective f := fun lam mu h ↦
    spechtModuleℂ_character_injective
      (show (spechtModuleℂ lam).character = (spechtModuleℂ mu).character by
        rw [← hf_char lam, ← hf_char mu, h])
  have hf_bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hf_inj, ?_⟩
    rw [Fintype.card_fin, ← Fintype.card_eq_nat_card, card_conjClasses_perm]
  symm
  refine Fintype.sum_bijective f hf_bij _ _ fun lam ↦ ?_
  apply Nat.cast_injective (R := ℂ)
  rw [← irreducibleCharacter_one ℂ (f lam), hf_char, ← FDRep.character_ρ,
    _root_.Representation.char_one, finrank_spechtModuleℂ]

/-- Frobenius–Schur–Schensted involution identity (subtype cardinality form): for every `n : ℕ`,
the number of permutations `σ` of `Fin n` satisfying `σ * σ = 1` equals the sum of the dimensions
of the rational Specht modules across all partitions of `n`. -/
theorem card_squareRoot_one_perm_eq_sum_finrank_spechtModule (n : ℕ) :
    Nat.card {σ : Equiv.Perm (Fin n) // σ * σ = 1} =
      ∑ lam : n.Partition, finrank ℚ (spechtModule (R := ℚ) lam) := by
  rw [(card_squareRoot_one_eq_sum_characterDegree_iff ℂ (Equiv.Perm (Fin n))).mpr
    frobeniusSchurIndicatorRow_perm_eq_one,
    sum_characterDegree_perm_eq_sum_finrank_spechtModule]

/-- Frobenius–Schur–Schensted involution identity (standard Young tableau form): for every `n : ℕ`,
the number of permutations `σ` of `Fin n` satisfying `σ ^ 2 = 1` equals the total number of
standard Young tableaux across all partitions of `n`. -/
theorem card_filter_sq_eq_one_perm_eq_sum_card_standardYoungTableau (n : ℕ) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ ^ 2 = 1).card =
      ∑ lam : n.Partition, Nat.card (StandardYoungTableau (YoungDiagram.ofPartition lam)) := by
  have hlhs : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ ^ 2 = 1).card =
      Nat.card {σ : Equiv.Perm (Fin n) // σ * σ = 1} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg Finset.card (Finset.filter_congr fun σ _ ↦ by rw [sq])
  rw [hlhs, card_squareRoot_one_perm_eq_sum_finrank_spechtModule]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [finrank_spechtModule, standardCount_def, Nat.card_eq_fintype_card]

end TotalOrthogonality

/-! ### Conjugate-Transpose Isomorphism and Alternating Intertwining Dimensions -/

section AlternatingIntertwining

variable {n : ℕ}

/-- Explicit isomorphism in `FDRep ℚ (Equiv.Perm (Fin n))` between the sign-character twist of the
rational Specht module $S^\lambda$ and the conjugate-partition Specht module $S^{\lambda^t}$. -/
noncomputable def charTwistSpechtModuleConjugateIso (lam : n.Partition) :
    FDRep.of (_root_.Representation.charTwist (signLinearCharacter ℚ (Fin n))
      (spechtModule (R := ℚ) lam).ρ) ≅ spechtModule (R := ℚ) lam.conjugate :=
  let e := _root_.Representation.tprodOfLinearCharacterEquivCharTwist
    (signLinearCharacter ℚ (Fin n)) (spechtModule (R := ℚ) lam).ρ
  let eTwist : FDRep.of (_root_.Representation.charTwist (signLinearCharacter ℚ (Fin n))
        (spechtModule (R := ℚ) lam).ρ) ≅
      spechtModule (R := ℚ) lam ⊗
        FDRep.of (_root_.Representation.ofLinearCharacter (signLinearCharacter ℚ (Fin n))) :=
    e.symm.toLinearEquiv.toFDRepIso fun g x ↦ by
      rw [FDRep.tensor_ρ]
      exact LinearMap.congr_fun (e.symm.toIntertwiningMap.isIntertwining' g) x
  eTwist ≪≫ whiskerLeftIso (spechtModule (R := ℚ) lam)
    (eqToIso (FDRep.ofLinearCharacter_def (signLinearCharacter ℚ (Fin n))).symm) ≪≫
    spechtModuleTensorSignIso lam


/-- Explicit isomorphism in `FDRep ℚ (alternatingGroup (Fin n))` between the restrictions to $A_n$
of the rational Specht module $S^\lambda$ and of the conjugate-partition Specht module
$S^{\lambda^t}$. -/
noncomputable def resAlternatingSpechtModuleConjugateIso (lam : n.Partition) :
    (alternatingGroup (Fin n)).resFDRep (spechtModule (R := ℚ) lam) ≅
      (alternatingGroup (Fin n)).resFDRep (spechtModule (R := ℚ) lam.conjugate) :=
  (FDRep.resSignTwistAlternatingGroupIso (spechtModule (R := ℚ) lam)).symm ≪≫
    (Action.res (FGModuleCat ℚ) (alternatingGroup (Fin n)).subtype).mapIso
      (charTwistSpechtModuleConjugateIso lam)

/-- Definitional factorization of `TauCeti.resAlternatingSpechtModuleConjugateIso` through
`FDRep.resSignTwistAlternatingGroupIso` and `TauCeti.charTwistSpechtModuleConjugateIso`. -/
theorem resAlternatingSpechtModuleConjugateIso_def (lam : n.Partition) :
    resAlternatingSpechtModuleConjugateIso lam =
      (FDRep.resSignTwistAlternatingGroupIso (spechtModule (R := ℚ) lam)).symm ≪≫
        (Action.res (FGModuleCat ℚ) (alternatingGroup (Fin n)).subtype).mapIso
          (charTwistSpechtModuleConjugateIso lam) :=
  (rfl)

/-- The underlying `ℚ`-linear equivalence of `TauCeti.resAlternatingSpechtModuleConjugateIso lam`
coincides with that of `TauCeti.charTwistSpechtModuleConjugateIso lam`. -/
@[simp]
theorem isoToLinearEquiv_resAlternatingSpechtModuleConjugateIso (lam : n.Partition) :
    FDRep.isoToLinearEquiv (resAlternatingSpechtModuleConjugateIso lam) =
      FDRep.isoToLinearEquiv (charTwistSpechtModuleConjugateIso lam) := by
  ext x
  rw [resAlternatingSpechtModuleConjugateIso_def, FDRep.isoToLinearEquiv_trans,
    LinearEquiv.trans_apply]
  exact congrArg (FDRep.isoToLinearEquiv (charTwistSpechtModuleConjugateIso lam))
    (FDRep.resSignTwistAlternatingGroupIso_inv_apply (spechtModule (R := ℚ) lam) x)

/-- Restricting the rational Specht modules of `lam` and `lam.conjugate` to
`alternatingGroup (Fin n)` yields isomorphic representations over `ℚ`. -/
theorem nonempty_iso_resAlternating_spechtModule_conjugate (lam : n.Partition) :
    Nonempty ((alternatingGroup (Fin n)).resFDRep (spechtModule (R := ℚ) lam) ≅
      (alternatingGroup (Fin n)).resFDRep (spechtModule (R := ℚ) lam.conjugate)) :=
  ⟨resAlternatingSpechtModuleConjugateIso lam⟩

/-- Scalar extension from `ℚ` to `ℂ` commutes on objects with restriction of Specht modules to
`alternatingGroup (Fin n)`. -/
theorem baseChangeFDRep_resAlternating_spechtModule (lam : n.Partition) :
    (baseChangeFDRep ℂ).obj ((alternatingGroup (Fin n)).resFDRep (spechtModule (R := ℚ) lam)) =
      (alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam) := by
  rw [spechtModuleℂ_def, baseChangeFDRep_obj]
  change FDRep.of (_root_.Representation.baseChange ℂ
      ((spechtModule (R := ℚ) lam).ρ.comp (alternatingGroup (Fin n)).subtype)) =
    (Action.res (FGModuleCat ℂ) (alternatingGroup (Fin n)).subtype).obj
      (FDRep.of (_root_.Representation.baseChange ℂ (spechtModule (R := ℚ) lam).ρ))
  rw [_root_.Representation.baseChange_comp]
  rfl

/-- Explicit isomorphism in `FDRep ℂ (alternatingGroup (Fin n))` between the restrictions to $A_n$
of the complex Specht modules $S_{\mathbb{C}}^\lambda$ and $S_{\mathbb{C}}^{\lambda^t}$, obtained
by scalar extension from `TauCeti.resAlternatingSpechtModuleConjugateIso`. -/
noncomputable def resAlternatingSpechtModuleℂConjugateIso (lam : n.Partition) :
    (alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam) ≅
      (alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam.conjugate) :=
  eqToIso (baseChangeFDRep_resAlternating_spechtModule lam).symm ≪≫
    (baseChangeFDRep ℂ).mapIso (resAlternatingSpechtModuleConjugateIso lam) ≪≫
    eqToIso (baseChangeFDRep_resAlternating_spechtModule lam.conjugate)

/-- Definitional equation for `TauCeti.resAlternatingSpechtModuleℂConjugateIso`. -/
theorem resAlternatingSpechtModuleℂConjugateIso_def (lam : n.Partition) :
    resAlternatingSpechtModuleℂConjugateIso lam =
      eqToIso (baseChangeFDRep_resAlternating_spechtModule lam).symm ≪≫
        (baseChangeFDRep ℂ).mapIso (resAlternatingSpechtModuleConjugateIso lam) ≪≫
        eqToIso (baseChangeFDRep_resAlternating_spechtModule lam.conjugate) :=
  (rfl)

/-- Restricting the complex Specht modules of `lam` and `lam.conjugate` to
`alternatingGroup (Fin n)` yields isomorphic representations over `ℂ`. -/
theorem nonempty_iso_resAlternating_spechtModuleℂ_conjugate (lam : n.Partition) :
    Nonempty ((alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam) ≅
      (alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam.conjugate)) :=
  ⟨resAlternatingSpechtModuleℂConjugateIso lam⟩

/-- The space of `ℚ[S_n]`-equivariant morphisms between rational Specht modules has dimension `1`
when their indexing partitions coincide and `0` otherwise. -/
@[simp]
theorem finrank_hom_spechtModule (lam mu : n.Partition) :
    finrank ℚ (spechtModule (R := ℚ) lam ⟶ spechtModule (R := ℚ) mu) =
      if lam = mu then 1 else 0 := by
  have : _root_.Representation.IsIrreducible (spechtModule (R := ℚ) lam).ρ :=
    isIrreducible_spechtModule lam
  have : _root_.Representation.IsIrreducible (spechtModule (R := ℚ) mu).ρ :=
    isIrreducible_spechtModule mu
  by_cases h : lam = mu
  · subst h
    rw [ite_eq_left rfl, ← (End.linearEquiv (R := ℚ) (X := spechtModule (R := ℚ) lam)).finrank_eq,
      ((spechtModule (R := ℚ) lam).endIntertwiningAlgEquiv.trans
        (spechtModuleIntertwiningEndAlgEquiv lam)).toLinearEquiv.finrank_eq,
      Module.finrank_self]
  · rw [ite_eq_right h]
    have hsub : Subsingleton (spechtModule (R := ℚ) lam ⟶ spechtModule (R := ℚ) mu) :=
      ⟨fun f g ↦ sub_eq_zero.mp <| by
        by_contra hfg
        have := isIso_of_hom_simple hfg
        exact h ((spechtModule_iso_iff lam mu).mp ⟨asIso (f - g)⟩)⟩
    exact Module.finrank_zero_of_subsingleton

/-- The space of `ℂ[S_n]`-equivariant morphisms between complex Specht modules has dimension `1`
when their indexing partitions coincide and `0` otherwise. -/
theorem finrank_hom_spechtModuleℂ (lam mu : n.Partition) :
    finrank ℂ (spechtModuleℂ lam ⟶ spechtModuleℂ mu) =
      if lam = mu then 1 else 0 := by
  by_cases h : lam = mu <;> simp [FDRep.finrank_hom_simple_simple, spechtModuleℂ_iso_iff, h]

/-- For `2 ≤ n` and any partitions `lam` and `mu` of `n`, the space of `ℚ[A_n]`-equivariant linear
maps between the restricted rational Specht modules has dimension
`(if lam = mu then 1 else 0) + (if lam = mu.conjugate then 1 else 0)`. -/
theorem finrank_hom_resAlternating_spechtModule (hn : 2 ≤ n) (lam mu : n.Partition) :
    finrank ℚ ((alternatingGroup (Fin n)).resFDRep (spechtModule (R := ℚ) lam) ⟶
        (alternatingGroup (Fin n)).resFDRep (spechtModule (R := ℚ) mu)) =
      (if lam = mu then 1 else 0) + (if lam = mu.conjugate then 1 else 0) := by
  have := Fin.nontrivial_iff_two_le.mpr hn
  rw [FDRep.finrank_hom_resFDRep]
  let Y : Bool → FDRep ℚ (Equiv.Perm (Fin n)) := fun b ↦
    bif b then spechtModule (R := ℚ) mu else spechtModule (R := ℚ) mu.conjugate
  have hchar :
      (indFDRep ((alternatingGroup (Fin n)).resFDRep (spechtModule (R := ℚ) mu))).character =
        ∑ b : Bool, (1 : ℕ) • (Y b).character := by
    funext σ
    rw [FDRep.character_ind_res_alternatingGroup, Fintype.sum_bool]
    simp only [Y, Bool.cond_true, Bool.cond_false, one_smul, Pi.add_apply,
      coe_signLinearCharacter_apply, ← spechtChar_cast, spechtChar_conjugate, Int.cast_mul]
  rw [FDRep.finrank_hom_eq_sum_of_character_eq (spechtModule (R := ℚ) lam) hchar,
    Fintype.sum_bool]
  simp only [Y, Bool.cond_true, Bool.cond_false, one_mul, finrank_hom_spechtModule]

/-- For `2 ≤ n` and any partitions `lam` and `mu` of `n`, the space of `ℂ[A_n]`-equivariant linear
maps between the restricted complex Specht modules has dimension
`(if lam = mu then 1 else 0) + (if lam = mu.conjugate then 1 else 0)`. -/
theorem finrank_hom_resAlternating_spechtModuleℂ (hn : 2 ≤ n) (lam mu : n.Partition) :
    finrank ℂ ((alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam) ⟶
        (alternatingGroup (Fin n)).resFDRep (spechtModuleℂ mu)) =
      (if lam = mu then 1 else 0) + (if lam = mu.conjugate then 1 else 0) := by
  have := Fin.nontrivial_iff_two_le.mpr hn
  rw [FDRep.finrank_hom_resFDRep]
  let Y : Bool → FDRep ℂ (Equiv.Perm (Fin n)) := fun b ↦
    bif b then spechtModuleℂ mu else spechtModuleℂ mu.conjugate
  have hchar :
      (indFDRep ((alternatingGroup (Fin n)).resFDRep (spechtModuleℂ mu))).character =
        ∑ b : Bool, (1 : ℕ) • (Y b).character := by
    funext σ
    rw [FDRep.character_ind_res_alternatingGroup, Fintype.sum_bool]
    simp only [Y, Bool.cond_true, Bool.cond_false, one_smul, Pi.add_apply,
      coe_signLinearCharacter_apply, character_spechtModuleℂ_intCast, spechtChar_conjugate,
      Int.cast_mul]
  rw [FDRep.finrank_hom_eq_sum_of_character_eq (spechtModuleℂ lam) hchar,
    Fintype.sum_bool]
  simp only [Y, Bool.cond_true, Bool.cond_false, one_mul, finrank_hom_spechtModuleℂ]

end AlternatingIntertwining

/-! ### Frobenius's Restriction Dichotomy for $S_n \downarrow A_n$ -/

section FrobeniusRestriction

private theorem hom_id_ne_zero_of_nontrivial {k G : Type*} [CommRing k] [Monoid G]
    (A : FDRep k G) [Nontrivial A] : (𝟙 A : A ⟶ A) ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  intro h0
  exact ha (by simpa using congrArg (fun f : A ⟶ A ↦ f.hom.hom.hom a) h0)

private theorem finrank_hom_pos_of_iso {k G : Type*} [Field k] [Monoid G]
    {X Y : FDRep k G} [Nontrivial X] (e : X ≅ Y) : 0 < finrank k (X ⟶ Y) := by
  rw [Module.finrank_pos_iff_exists_ne_zero]
  refine ⟨e.hom, fun h0 ↦ hom_id_ne_zero_of_nontrivial X ?_⟩
  rw [← e.hom_inv_id, h0, zero_comp]

private theorem subsingleton_partition_of_le_one {n : ℕ} (hn : n ≤ 1) :
    Subsingleton n.Partition :=
  match n with
  | 0 => _root_.Nat.Partition.UniquePartitionZero.instSubsingleton
  | 1 => _root_.Nat.Partition.UniquePartitionOne.instSubsingleton
  | _ + 2 => by omega

variable {n : ℕ}

/-- Frobenius's sharp irreducibility criterion over `ℂ`: for any `n : ℕ` and any partition `lam`
of `n`, the restriction `(alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam)` is simple if and
only if `n ≤ 1` or `lam ≠ lam.conjugate`. -/
@[simp, grind =]
theorem simple_resAlternating_spechtModuleℂ_iff (lam : n.Partition) :
    Simple ((alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam)) ↔
      n ≤ 1 ∨ lam ≠ lam.conjugate := by
  by_cases hn : n ≤ 1
  · simp only [hn, true_or, iff_true]
    have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn
    have hsurj : Function.Surjective (alternatingGroup (Fin n)).subtype := fun σ ↦
      ⟨1, Subsingleton.elim _ _⟩
    rw [FDRep.simple_iff_isIrreducible]
    change _root_.Representation.IsIrreducible
      ((spechtModuleℂ lam).ρ.comp (alternatingGroup (Fin n)).subtype)
    rw [MonoidHom.isIrreducible_comp_surjective_iff _ hsurj]
    exact FDRep.isIrreducible_of_simple (spechtModuleℂ lam)
  · have hn2 : 2 ≤ n := by omega
    simp only [hn, false_or]
    constructor
    · intro hS
      have hdim : finrank ℂ ((alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam) ⟶
          (alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam)) = 1 := by
        rw [FDRep.finrank_hom_simple_simple, ite_eq_left ⟨Iso.refl _⟩]
      rw [finrank_hom_resAlternating_spechtModuleℂ hn2 lam lam, ite_eq_left rfl] at hdim
      intro heq
      rw [ite_eq_left heq] at hdim
      omega
    · intro hne
      have : NeZero (Nat.card (alternatingGroup (Fin n)) : ℂ) :=
        ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
      apply CategoryTheory.simple_of_finrank_end_eq_one ℂ _
        (fun _ f _ ↦ .mk' ⟨_, Injective.comp_factorThru (𝟙 _) f⟩)
      rw [finrank_hom_resAlternating_spechtModuleℂ hn2 lam lam, ite_eq_left rfl, ite_eq_right hne]

private theorem two_le_of_ne_conjugate {lam : n.Partition} (hlam : lam ≠ lam.conjugate) :
    2 ≤ n := by
  by_contra hn
  have := subsingleton_partition_of_le_one (show n ≤ 1 by omega)
  exact hlam (Subsingleton.elim _ _)

/-- For any non-self-conjugate partition `lam` of `n`, the `ℚ[A_n]`-endomorphism algebra of the
restricted rational Specht module has dimension `1` over `ℚ`. -/
theorem finrank_end_resAlternating_spechtModule_eq_one {lam : n.Partition}
    (hlam : lam ≠ lam.conjugate) :
    finrank ℚ (End ((alternatingGroup (Fin n)).resFDRep (spechtModule (R := ℚ) lam))) = 1 := by
  rw [(End.linearEquiv (R := ℚ)).finrank_eq,
    finrank_hom_resAlternating_spechtModule (two_le_of_ne_conjugate hlam) lam lam,
    ite_eq_left rfl, ite_eq_right hlam]

/-- For any non-self-conjugate partition `lam` of `n`, the restriction of the rational Specht
module `spechtModule (R := ℚ) lam` to `alternatingGroup (Fin n)` is simple in
`FDRep ℚ (alternatingGroup (Fin n))`. -/
theorem simple_resAlternating_spechtModule_of_ne_conjugate {lam : n.Partition}
    (hlam : lam ≠ lam.conjugate) :
    Simple ((alternatingGroup (Fin n)).resFDRep (spechtModule (R := ℚ) lam)) := by
  have : NeZero (Nat.card (alternatingGroup (Fin n)) : ℚ) :=
    ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  apply CategoryTheory.simple_of_finrank_end_eq_one ℚ _
    (fun _ f _ ↦ .mk' ⟨_, Injective.comp_factorThru (𝟙 _) f⟩)
  rw [finrank_hom_resAlternating_spechtModule (two_le_of_ne_conjugate hlam) lam lam,
    ite_eq_left rfl, ite_eq_right hlam]

/-- For any `n : ℕ` and any partitions `lam` and `mu` of `n`, the restrictions of the rational
Specht modules `spechtModule (R := ℚ) lam` and `spechtModule (R := ℚ) mu` to
`alternatingGroup (Fin n)` are isomorphic if and only if `lam = mu` or `lam = mu.conjugate`. -/
@[simp, grind =]
theorem nonempty_iso_resAlternating_spechtModule_iff (lam mu : n.Partition) :
    Nonempty ((alternatingGroup (Fin n)).resFDRep (spechtModule (R := ℚ) lam) ≅
        (alternatingGroup (Fin n)).resFDRep (spechtModule (R := ℚ) mu)) ↔
      lam = mu ∨ lam = mu.conjugate := by
  constructor
  · rintro ⟨e⟩
    by_cases hn : n ≤ 1
    · have := subsingleton_partition_of_le_one hn
      exact Or.inl (Subsingleton.elim _ _)
    · have hn2 : 2 ≤ n := by omega
      have : Nontrivial ((alternatingGroup (Fin n)).resFDRep (spechtModule (R := ℚ) lam)) :=
        Module.nontrivial_of_finrank_pos (R := ℚ) (M := spechtModule (R := ℚ) lam)
          (finrank_spechtModule_pos (R := ℚ) lam)
      have hpos := finrank_hom_pos_of_iso e
      rw [finrank_hom_resAlternating_spechtModule hn2 lam mu] at hpos
      by_contra! hne
      rw [ite_eq_right hne.1, ite_eq_right hne.2] at hpos
      omega
  · rintro (rfl | rfl)
    · exact ⟨Iso.refl _⟩
    · exact ⟨(resAlternatingSpechtModuleConjugateIso mu).symm⟩

/-- For any `n : ℕ` and any partitions `lam` and `mu` of `n`, the restrictions of the complex
Specht modules `spechtModuleℂ lam` and `spechtModuleℂ mu` to `alternatingGroup (Fin n)` are
isomorphic if and only if `lam = mu` or `lam = mu.conjugate`. -/
@[simp, grind =]
theorem nonempty_iso_resAlternating_spechtModuleℂ_iff (lam mu : n.Partition) :
    Nonempty ((alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam) ≅
        (alternatingGroup (Fin n)).resFDRep (spechtModuleℂ mu)) ↔
      lam = mu ∨ lam = mu.conjugate := by
  constructor
  · rintro ⟨e⟩
    by_cases hn : n ≤ 1
    · have := subsingleton_partition_of_le_one hn
      exact Or.inl (Subsingleton.elim _ _)
    · have hn2 : 2 ≤ n := by omega
      have : Nontrivial ((alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam)) :=
        Module.nontrivial_of_finrank_pos (R := ℂ) (M := spechtModuleℂ lam)
          ((finrank_spechtModuleℂ lam).symm ▸ finrank_spechtModule_pos (R := ℚ) lam)
      have hpos := finrank_hom_pos_of_iso e
      rw [finrank_hom_resAlternating_spechtModuleℂ hn2 lam mu] at hpos
      by_contra! hne
      rw [ite_eq_right hne.1, ite_eq_right hne.2] at hpos
      omega
  · rintro (rfl | rfl)
    · exact ⟨Iso.refl _⟩
    · exact ⟨(resAlternatingSpechtModuleℂConjugateIso mu).symm⟩

/-- Clifford splitting of self-conjugate complex Specht modules: when `2 ≤ n` and
`lam.conjugate = lam`, the restriction `(alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam)`
decomposes as `Wplus ⊞ Wminus` for two non-isomorphic simple `ℂ[A_n]`-modules `Wplus` and `Wminus`
such that every odd permutation `s ∉ alternatingGroup (Fin n)` conjugates `Wplus` to a module
isomorphic to `Wminus`, and both `Wplus` and `Wminus` have dimension half that of
`spechtModule lam`. -/
theorem exists_clifford_splitting_resAlternating_spechtModuleℂ (hn : 2 ≤ n)
    {lam : n.Partition} (hlam : lam.conjugate = lam) :
    ∃ Wplus Wminus : FDRep ℂ (alternatingGroup (Fin n)),
      Simple Wplus ∧ Simple Wminus ∧
      Nonempty ((alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam) ≅ Wplus ⊞ Wminus) ∧
      IsEmpty (Wplus ≅ Wminus) ∧
      (∀ s : Equiv.Perm (Fin n), s ∉ alternatingGroup (Fin n) →
        Nonempty (conjNormalFDRep s Wplus ≅ Wminus)) ∧
      2 * finrank ℂ Wplus = finrank ℚ (spechtModule (R := ℚ) lam) ∧
      2 * finrank ℂ Wminus = finrank ℚ (spechtModule (R := ℚ) lam) := by
  classical
  let N := alternatingGroup (Fin n)
  have hG : IsUnit (Nat.card (Equiv.Perm (Fin n)) : ℂ) :=
    IsUnit.mk0 _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have : Invertible (Nat.card N : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨V, hV, e, reps, he_ne, hreps, hchar⟩ :=
    clifford_restrict_character (N := N) hG (spechtModuleℂ lam)
  have hsimple_conj (g : Equiv.Perm (Fin n)) : Simple (conjNormalFDRep g V) := by
    change Simple ((conjNormalFDRepFunctor g).obj V)
    rw [← conjNormalFDRepEquiv_functor]
    exact CategoryTheory.simple_obj _ V
  have hpairwise {r t : Equiv.Perm (Fin n)} (hr : r ∈ reps) (ht : t ∈ reps) (hrt : r ≠ t) :
      IsEmpty (conjNormalFDRep r V ≅ conjNormalFDRep t V) := by
    refine ⟨fun iso ↦ hrt ?_⟩
    let iso' : conjNormalFDRep r⁻¹ (conjNormalFDRep r V) ≅
        conjNormalFDRep r⁻¹ (conjNormalFDRep t V) :=
      (conjNormalFDRepFunctor r⁻¹).mapIso iso
    have hmem : r⁻¹ * t ∈ inertia V := by
      rw [mem_inertia_iff]
      refine ⟨eqToIso (conjNormalFDRep_mul r⁻¹ t V) ≪≫ iso'.symm ≪≫
        eqToIso ((conjNormalFDRep_mul r⁻¹ r V).symm.trans ?_)⟩
      rw [inv_mul_cancel, conjNormalFDRep_one]
    exact (hreps r).unique ⟨hr, by simp [(inertia V).one_mem]⟩ ⟨ht, hmem⟩
  let X := N.resFDRep (spechtModuleℂ lam)
  have hXdim : finrank ℂ (X ⟶ X) = 2 := by
    rw [finrank_hom_resAlternating_spechtModuleℂ hn lam lam, ite_eq_left rfl,
      ite_eq_left hlam.symm]
  have hXchar : X.character = ∑ r : reps, e • (conjNormalFDRep r.val V).character := by
    funext x
    change (spechtModuleℂ lam).character (x : Equiv.Perm (Fin n)) = _
    rw [hchar x, Finset.mul_sum, ← Finset.sum_coe_sort reps]
    simp [nsmul_eq_mul]
  have hhom_r (r₀ : reps) : finrank ℂ (X ⟶ conjNormalFDRep r₀.val V) = e := by
    rw [FDRep.finrank_hom_comm,
      FDRep.finrank_hom_eq_sum_of_character_eq (conjNormalFDRep r₀.val V) hXchar,
      Finset.sum_eq_single r₀]
    · rw [FDRep.finrank_hom_simple_simple, ite_eq_left ⟨Iso.refl _⟩, mul_one]
    · intro r _ hrr₀
      have hne_val : r₀.val ≠ r.val := fun h ↦ hrr₀ (Subtype.ext h.symm)
      have := hpairwise r₀.property r.property hne_val
      rw [FDRep.finrank_hom_simple_simple, ite_eq_right (not_nonempty_iff.mpr this), mul_zero]
    · intro hnr
      exact absurd (Finset.mem_univ r₀) hnr
  have hcount : reps.card * (e * e) = 2 := by
    have hsum := FDRep.finrank_hom_eq_sum_of_character_eq X hXchar
    rw [hXdim] at hsum
    simp only [hhom_r, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at hsum
    exact hsum.symm
  have he1 : e = 1 := by
    rcases eq_or_ne e 1 with h1 | h1
    · exact h1
    · have he2 : 2 ≤ e := by omega
      have hee : 4 ≤ e * e := Nat.mul_le_mul he2 he2
      rcases hrc : reps.card with _ | c
      · rw [hrc, zero_mul] at hcount
        omega
      · rw [hrc] at hcount
        have : 1 * 4 ≤ (c + 1) * (e * e) := Nat.mul_le_mul (by omega) hee
        omega
  have hcard2 : reps.card = 2 := by subst he1; omega
  have hsign_notMem {g : Equiv.Perm (Fin n)} (hg : g ∉ N) : Equiv.Perm.sign g = -1 :=
    (Int.units_eq_one_or (Equiv.Perm.sign g)).resolve_left
      fun h ↦ hg (Equiv.Perm.mem_alternatingGroup.mpr h)
  have hinertia : inertia V = N := by
    refine le_antisymm (fun s hs ↦ ?_) (le_inertia V)
    by_contra hsN
    have hall (g : Equiv.Perm (Fin n)) : g ∈ inertia V := by
      by_cases hg : g ∈ N
      · exact le_inertia V hg
      · have hmem : s⁻¹ * g ∈ N := by
          rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hsign_notMem hsN,
            hsign_notMem hg]
          decide
        simpa using (inertia V).mul_mem hs (le_inertia V hmem)
    have hsub : reps.card ≤ 1 := Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦
      (hreps 1).unique ⟨hr₁, hall _⟩ ⟨hr₂, hall _⟩
    omega
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1]
  let s₀ : Equiv.Perm (Fin n) := Equiv.swap i0 i1
  have hs₀ : s₀ ∉ N := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap hi01]
    decide
  let Wplus : FDRep ℂ N := V
  let Wminus : FDRep ℂ N := conjNormalFDRep s₀ V
  have hodd_iso (s : Equiv.Perm (Fin n)) (hs : s ∉ N) :
      Nonempty (conjNormalFDRep s Wplus ≅ Wminus) := by
    have hmem : s₀⁻¹ * s ∈ N := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hsign_notMem hs₀, hsign_notMem hs]
      decide
    have hmul : s = s₀ * (s₀⁻¹ * s) := by group
    have hstep : conjNormalFDRep s Wplus =
        (conjNormalFDRepFunctor s₀).obj (conjNormalFDRep (s₀⁻¹ * s) V) :=
      (congrArg (fun g ↦ conjNormalFDRep g V) hmul).trans (conjNormalFDRep_mul s₀ (s₀⁻¹ * s) V)
    exact ⟨eqToIso hstep ≪≫
      (conjNormalFDRepFunctor s₀).mapIso (V.conjNormalIso ⟨s₀⁻¹ * s, hmem⟩)⟩
  have hisEmpty : IsEmpty (Wplus ≅ Wminus) := ⟨fun iso ↦ hs₀ <| by
    rw [← hinertia, mem_inertia_iff]
    exact ⟨iso.symm⟩⟩
  obtain ⟨r₁, ⟨hr₁, hr₁_in⟩, -⟩ := hreps 1
  obtain ⟨r₂, ⟨hr₂, hr₂_in⟩, -⟩ := hreps s₀
  rw [hinertia, inv_one, one_mul] at hr₁_in
  rw [hinertia] at hr₂_in
  have hr₂_not : r₂ ∉ N := fun h ↦ hs₀ <| by
    have hinv : s₀⁻¹ = s₀⁻¹ * r₂ * r₂⁻¹ := by group
    have : s₀⁻¹ ∈ N := hinv ▸ N.mul_mem hr₂_in (N.inv_mem h)
    simpa using N.inv_mem this
  have hr₁₂ : r₁ ≠ r₂ := fun h ↦ hr₂_not (h ▸ hr₁_in)
  have hreps_eq : reps = {r₁, r₂} := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [hcard2, Finset.card_pair hr₁₂]
  have hiso_res : Nonempty (X ≅ Wplus ⊞ Wminus) := by
    apply FDRep.nonempty_iso_of_character_eq
    funext x
    change (spechtModuleℂ lam).character (x : Equiv.Perm (Fin n)) = _
    rw [hchar x, he1, Nat.cast_one, one_mul, hreps_eq, Finset.sum_pair hr₁₂,
      FDRep.char_biprod, Pi.add_apply]
    obtain ⟨e₂⟩ := hodd_iso r₂ hr₂_not
    rw [FDRep.char_iso (V.conjNormalIso ⟨r₁, hr₁_in⟩), FDRep.char_iso e₂]
  rcases hiso_res with ⟨iso_split⟩
  have hdim_eq : finrank ℂ Wminus = finrank ℂ Wplus :=
    congrArg (fun M : FGModuleCat ℂ ↦ finrank ℂ M) (conjNormalFDRep_V s₀ V)
  have hdim_sum : finrank ℚ (spechtModule (R := ℚ) lam) = finrank ℂ Wplus + finrank ℂ Wminus := by
    apply Nat.cast_injective (R := ℂ)
    have h1 := congrFun (FDRep.char_iso iso_split) 1
    rw [FDRep.character_actionRes, map_one, ← FDRep.character_ρ,
      _root_.Representation.char_one, finrank_spechtModuleℂ, FDRep.char_biprod, Pi.add_apply,
      ← FDRep.character_ρ, ← FDRep.character_ρ, _root_.Representation.char_one,
      _root_.Representation.char_one, ← Nat.cast_add] at h1
    exact h1
  exact ⟨Wplus, Wminus, hV, hsimple_conj s₀, ⟨iso_split⟩, hisEmpty, hodd_iso,
    by omega, by omega⟩

/-- For `2 ≤ n`, the dimension $f^\lambda$ of the Specht module of any self-conjugate partition
`lam` of `n` is even. -/
theorem even_finrank_spechtModule_of_conjugate_eq (hn : 2 ≤ n)
    {lam : n.Partition} (hlam : lam.conjugate = lam) :
    2 ∣ finrank ℚ (spechtModule (R := ℚ) lam) := by
  obtain ⟨Wplus, -, -, -, -, -, -, hdim, -⟩ :=
    exists_clifford_splitting_resAlternating_spechtModuleℂ hn hlam
  exact ⟨finrank ℂ Wplus, hdim.symm⟩

end FrobeniusRestriction

/-! ### Irreducible vs. Reducible Restrictions on $S_3 \downarrow A_3$ -/

section SeparationThree

/-- The conjugate of the trivial single-row partition `(n)` is the single-column partition
`(1, ..., 1)`. -/
@[simp]
theorem conjugate_indiscrete (n : ℕ) :
    (_root_.Nat.Partition.indiscrete n).conjugate = Nat.Partition.ones n := by
  have hchar : (spechtModuleℂ (_root_.Nat.Partition.indiscrete n).conjugate).character =
      (spechtModuleℂ (Nat.Partition.ones n)).character := funext fun σ ↦ by
    rw [character_spechtModuleℂ_intCast, character_spechtModuleℂ_intCast,
      spechtChar_conjugate, spechtChar_indiscrete, mul_one, spechtChar_ones]
  exact spechtModuleℂ_character_injective hchar

/-- On $n = 3$, the trivial partition `(3)` is not self-conjugate. -/
theorem indiscrete_three_ne_conjugate :
    _root_.Nat.Partition.indiscrete 3 ≠ (_root_.Nat.Partition.indiscrete 3).conjugate := by
  rw [conjugate_indiscrete]
  intro h
  have hcard := congrArg (fun p : (3 : ℕ).Partition ↦ p.parts.card) h
  rw [_root_.Nat.Partition.indiscrete_parts (by decide : 3 ≠ 0), Nat.Partition.ones_parts] at hcard
  simp at hcard

/-- Restricting the trivial Specht module $S_{\mathbb{C}}^{(3)}$ of $S_3$ to $A_3$ yields a simple
object of `FDRep ℂ (alternatingGroup (Fin 3))`. -/
theorem simple_resAlternating_spechtModuleℂ_indiscrete_three :
    Simple ((alternatingGroup (Fin 3)).resFDRep
      (spechtModuleℂ (_root_.Nat.Partition.indiscrete 3))) :=
  (simple_resAlternating_spechtModuleℂ_iff _).mpr (Or.inr indiscrete_three_ne_conjugate)

/-- On $S_3 \downarrow A_3$, the restrictions of the trivial Specht module $S_{\mathbb{C}}^{(3)}$
and the sign Specht module $S_{\mathbb{C}}^{(1,1,1)}$ are isomorphic. -/
theorem nonempty_iso_resAlternating_spechtModuleℂ_indiscrete_ones_three :
    Nonempty ((alternatingGroup (Fin 3)).resFDRep
        (spechtModuleℂ (_root_.Nat.Partition.indiscrete 3)) ≅
      (alternatingGroup (Fin 3)).resFDRep (spechtModuleℂ (Nat.Partition.ones 3))) := by
  rw [nonempty_iso_resAlternating_spechtModuleℂ_iff]
  exact Or.inr (by rw [← conjugate_indiscrete, _root_.Nat.Partition.conjugate_conjugate])

private theorem multiset_sum_map_ite_singleton (m : Multiset ℕ) (hm : ∀ x ∈ m, x ≠ 0) :
    (m.map fun k ↦ if k = 0 then (0 : Multiset ℕ) else {k}).sum = m := by
  refine Multiset.induction_on m (fun _ ↦ by simp) (fun a s ih hm ↦ ?_) hm
  have ha : a ≠ 0 := hm a (Multiset.mem_cons_self a s)
  have hs : ∀ x ∈ s, x ≠ 0 := fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx)
  simp [ha, ih hs]

/-- The standard partition `(2, 1)` of `3` (`TauCeti.Nat.Partition.singletonSecondRow 1`) is
self-conjugate. -/
@[simp]
theorem conjugate_singletonSecondRow_one :
    (Nat.Partition.singletonSecondRow 1).conjugate = Nat.Partition.singletonSecondRow 1 := by
  apply _root_.Nat.Partition.ext
  have hsum := _root_.Nat.Partition.sum_map_conjugate_parts
    (Nat.Partition.singletonSecondRow 1) (fun k ↦ if k = 0 then (0 : Multiset ℕ) else {k})
    (by simp) (m := 2) (by
      intro i hi
      rw [Nat.Partition.singletonSecondRow_parts] at hi
      simp at hi
      omega)
  rw [multiset_sum_map_ite_singleton _ fun x hx ↦
      ((Nat.Partition.singletonSecondRow 1).conjugate.parts_pos hx).ne'] at hsum
  rw [hsum, Finset.sum_range_succ, Finset.sum_range_one, Nat.Partition.singletonSecondRow_parts]
  decide

/-- Restricting the standard Specht module $S_{\mathbb{C}}^{(2,1)}$ of $S_3$ to $A_3$ yields a
reducible (non-simple) object of `FDRep ℂ (alternatingGroup (Fin 3))`. -/
theorem not_simple_resAlternating_spechtModuleℂ_singletonSecondRow_one :
    ¬ Simple ((alternatingGroup (Fin 3)).resFDRep
      (spechtModuleℂ (Nat.Partition.singletonSecondRow 1))) := by
  rw [simple_resAlternating_spechtModuleℂ_iff, conjugate_singletonSecondRow_one]
  simp

/-- On $S_3 \downarrow A_3$, the restriction of the $2$-dimensional standard Specht module
$S_{\mathbb{C}}^{(2,1)}$ splits into two non-isomorphic $1$-dimensional simple summands in
`FDRep ℂ (alternatingGroup (Fin 3))`. -/
theorem exists_splitting_resAlternating_spechtModuleℂ_singletonSecondRow_one :
    ∃ Wplus Wminus : FDRep ℂ (alternatingGroup (Fin 3)),
      Simple Wplus ∧ Simple Wminus ∧
      Nonempty ((alternatingGroup (Fin 3)).resFDRep
        (spechtModuleℂ (Nat.Partition.singletonSecondRow 1)) ≅ Wplus ⊞ Wminus) ∧
      IsEmpty (Wplus ≅ Wminus) ∧
      finrank ℂ Wplus = 1 ∧ finrank ℂ Wminus = 1 := by
  obtain ⟨Wplus, Wminus, hWp, hWm, hiso, hempty, -, hdimp, hdimm⟩ :=
    exists_clifford_splitting_resAlternating_spechtModuleℂ (by decide : 2 ≤ 3)
      conjugate_singletonSecondRow_one
  rw [finrank_spechtModule_singletonSecondRow] at hdimp hdimm
  exact ⟨Wplus, Wminus, hWp, hWm, hiso, hempty, by omega, by omega⟩

end SeparationThree

end TauCeti
