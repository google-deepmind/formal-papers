module

public import PaperLib.Analysis.OperatorAlgebraClassification.CartanSubalgebra
public import PaperLib.Analysis.VonNeumannAlgebra.EndomorphismSector

/-!
# Irreducible Subfactors, Intermediate Lattices, and Minimal Left-Inverse Balance

Intermediate subfactor lattices for irreducible inclusions $N \le M$ of concrete von Neumann
algebras on a complex Hilbert space $H$, commutant duality between maximal and minimal proper
intermediate subfactors, irreducible unital $\ast$-endomorphisms and sectors, right Frobenius
reciprocity, and the minimal left-inverse intertwining balance equation
$d_1 \phi_1(m t) = d_2 \phi_2(t m)$ with sharpness counterexamples. All results are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `VonNeumannAlgebra.IsIrreducibleSubfactor`, `relCommutant_mono_left`, `relCommutant_commutant`,
  `center_le_relCommutant_of_mem_Icc`, `IsIrreducibleSubfactor.isFactor_of_mem_Icc`,
  `IsIrreducibleSubfactor.isIrreducibleSubfactor_left`, `isIrreducibleSubfactor_right`,
  `inf_mem_Icc`, `sup_mem_Icc`, `sInf_mem_Icc`, `sSup_mem_Icc`.
* `VonNeumannAlgebra.isIrreducibleSubfactor_commutant_iff`, `commutantIntervalOrderIso`,
  `maxIntermediateSet`, `minIntermediateSet`, `commutantMaxToMinEquiv`, `commutantMinToMaxEquiv`,
  `natCard_maxIntermediateSet_eq_natCard_minIntermediateSet_commutant`,
  `finrank_relCommutant_pos`.
* `VonNeumannAlgebra.not_isIrreducibleSubfactor_bot_top_fin_two`,
  `diagVonNeumannAlgebra_mem_maxIntermediateSet_bot_top`,
  `diagVonNeumannAlgebra_mem_minIntermediateSet_bot_top`,
  `diagVonNeumannAlgebra_mem_Icc_bot_top_and_not_isFactor`.
* `StarAlgHom.IsIrreducibleEndomorphism`, `intertwinerSubmoduleEquivOfUnitary`,
  `EndomorphismSector.IsIrreducible`, `isIrreducibleEndomorphism_id_of_isCentral`,
  `not_isIrreducibleEndomorphism_cuntzDirectSum`, `frobeniusReciprocityRightEquiv`,
  `finrank_intertwinerSubmodule_eq_of_unitarilyEquiv`, `finrank_intertwinerSubmodule_comp_left`,
  `finrank_intertwinerSubmodule_comp_right`.
* `StarAlgHom.IsLeftInverseBalanced`, `cuntzWeightedLeftInverse`, `cuntzDirectSumLeftInverse`,
  `isLeftInverseBalanced_cuntzWeighted_gen`, `isLeftInverseBalanced_cuntzWeighted_star_gen`,
  `isLeftInverseBalanced_cuntzWeighted_cross`, `cuntzDirectSumLeftInverse_eq_standardLeftInverse`,
  `isLeftInverseBalanced_cuntzDirectSum_matrixUnit`, `standardLeftInverse_map_unitary_mul`,
  `isLeftInverseBalanced_standardLeftInverse_unitary`,
  `exists_unbalanced_matrix_two_weighted_trace`, `exists_unbalanced_conjugateSolution_lp_two`.

## References

* D. Bisch, *A note on intermediate subfactors*, Pacific J. Math. **163** (1994), 201–216.
* M. Bischoff, Y. Kawahigashi, R. Longo, and K.-H. Rehren, *Tensor Categories and Endomorphisms of
  von Neumann Algebras*, Springer, 2015.
* V. F. R. Jones and V. S. Sunder, *Introduction to Subfactors*, Cambridge Univ. Press, 1997.
* R. Longo, *Index of subfactors and statistics of quantum fields. I*, Comm. Math. Phys. **126**
  (1989), 217–247.
* R. Longo, *A duality for Hopf algebras and for subfactors. I*, Comm. Math. Phys. **159** (1994),
  133–150.
* Y. Watatani, *Index for C*-subalgebras*, Mem. Amer. Math. Soc. **83** (1990), no. 424.
-/

public section

open scoped InnerProductSpace lp ComplexOrder

namespace VonNeumannAlgebra

section IrreducibleSubfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An inclusion $N \le M$ is an **irreducible subfactor** if $N \le M$ and $N' \cap M = \bot$. -/
@[expose]
def IsIrreducibleSubfactor (N M : VonNeumannAlgebra H) : Prop := N ≤ M ∧ M.relCommutant N = ⊥

theorem isIrreducibleSubfactor_def (N M : VonNeumannAlgebra H) :
    IsIrreducibleSubfactor N M = (N ≤ M ∧ M.relCommutant N = ⊥) := rfl

@[simp, grind =] theorem isIrreducibleSubfactor_iff {N M : VonNeumannAlgebra H} :
    IsIrreducibleSubfactor N M ↔ N ≤ M ∧ M.relCommutant N = ⊥ := Iff.rfl

/-- An irreducible subfactor inclusion satisfies `N ≤ M`. -/
theorem IsIrreducibleSubfactor.le {N M : VonNeumannAlgebra H}
    (h : IsIrreducibleSubfactor N M) : N ≤ M := h.1

/-- An irreducible subfactor inclusion has trivial relative commutant `M.relCommutant N = ⊥`. -/
theorem IsIrreducibleSubfactor.relCommutant_eq_bot {N M : VonNeumannAlgebra H}
    (h : IsIrreducibleSubfactor N M) : M.relCommutant N = ⊥ := h.2

/-- Relative commutants are monotone in the ambient algebra (left argument). -/
theorem relCommutant_mono_left {M₁ M₂ Q : VonNeumannAlgebra H} (h : M₁ ≤ M₂) :
    M₁.relCommutant Q ≤ M₂.relCommutant Q := inf_le_inf_right Q.commutant h

@[simp] theorem relCommutant_commutant (N M : VonNeumannAlgebra H) :
    N.commutant.relCommutant M.commutant = M.relCommutant N := by
  rw [relCommutant_def, relCommutant_def, commutant_commutant, inf_comm]

/-- For every intermediate algebra $K \in [N, M]$, $Z(K) \le N' \cap M$. -/
theorem center_le_relCommutant_of_mem_Icc {N M K : VonNeumannAlgebra H} (hK : K ∈ Set.Icc N M) :
    K.center ≤ M.relCommutant N :=
  inf_le_inf hK.2 (commutant_le_commutant hK.1)

/-- **Automatic factoriality**: every $K \in [N, M]$ for an irreducible subfactor is a factor. -/
theorem IsIrreducibleSubfactor.isFactor_of_mem_Icc {N M K : VonNeumannAlgebra H}
    (h : IsIrreducibleSubfactor N M) (hK : K ∈ Set.Icc N M) : K.IsFactor := by
  rw [isFactor_iff, ← le_bot_iff, ← h.relCommutant_eq_bot]
  exact center_le_relCommutant_of_mem_Icc hK

/-- In an irreducible subfactor $N \le M$, the smaller algebra $N$ is a factor. -/
theorem IsIrreducibleSubfactor.isFactor_left {N M : VonNeumannAlgebra H}
    (h : IsIrreducibleSubfactor N M) : N.IsFactor := h.isFactor_of_mem_Icc ⟨le_rfl, h.le⟩

/-- In an irreducible subfactor $N \le M$, the larger algebra $M$ is a factor. -/
theorem IsIrreducibleSubfactor.isFactor_right {N M : VonNeumannAlgebra H}
    (h : IsIrreducibleSubfactor N M) : M.IsFactor := h.isFactor_of_mem_Icc ⟨h.le, le_rfl⟩

/-- If $N \le M$ is irreducible and $N \le K \le M$, then $N \le K$ is irreducible. -/
theorem IsIrreducibleSubfactor.isIrreducibleSubfactor_left {N M K : VonNeumannAlgebra H}
    (h : IsIrreducibleSubfactor N M) (hK : K ∈ Set.Icc N M) : IsIrreducibleSubfactor N K :=
  ⟨hK.1, le_bot_iff.mp ((relCommutant_mono_left hK.2).trans h.relCommutant_eq_bot.le)⟩

/-- If $N \le M$ is irreducible and $N \le K \le M$, then $K \le M$ is irreducible. -/
theorem IsIrreducibleSubfactor.isIrreducibleSubfactor_right {N M K : VonNeumannAlgebra H}
    (h : IsIrreducibleSubfactor N M) (hK : K ∈ Set.Icc N M) : IsIrreducibleSubfactor K M :=
  ⟨hK.2, le_bot_iff.mp ((relCommutant_antitone_right hK.1).trans h.relCommutant_eq_bot.le)⟩

theorem isIrreducibleSubfactor_self_iff {M : VonNeumannAlgebra H} :
    IsIrreducibleSubfactor M M ↔ M.IsFactor := by
  rw [isIrreducibleSubfactor_iff, relCommutant_self_eq_center, isFactor_iff, and_iff_right le_rfl]

/-- The scalar algebra inclusion $\bot \le \bot$ is an irreducible subfactor. -/
theorem isIrreducibleSubfactor_bot_bot : IsIrreducibleSubfactor (⊥ : VonNeumannAlgebra H) ⊥ :=
  isIrreducibleSubfactor_self_iff.mpr isFactor_bot

/-- The full algebra inclusion $\top \le \top$ is an irreducible subfactor. -/
theorem isIrreducibleSubfactor_top_top : IsIrreducibleSubfactor (⊤ : VonNeumannAlgebra H) ⊤ :=
  isIrreducibleSubfactor_self_iff.mpr isFactor_top

/-- Binary meet closure of the intermediate interval `Set.Icc N M`. -/
theorem inf_mem_Icc {N M K₁ K₂ : VonNeumannAlgebra H}
    (h₁ : K₁ ∈ Set.Icc N M) (h₂ : K₂ ∈ Set.Icc N M) : K₁ ⊓ K₂ ∈ Set.Icc N M :=
  ⟨le_inf h₁.1 h₂.1, inf_le_left.trans h₁.2⟩

/-- Binary join closure of the intermediate interval `Set.Icc N M`. -/
theorem sup_mem_Icc {N M K₁ K₂ : VonNeumannAlgebra H}
    (h₁ : K₁ ∈ Set.Icc N M) (h₂ : K₂ ∈ Set.Icc N M) : K₁ ⊔ K₂ ∈ Set.Icc N M :=
  ⟨h₁.1.trans le_sup_left, sup_le h₁.2 h₂.2⟩

/-- Nonempty infimum closure of the intermediate interval `Set.Icc N M`. -/
theorem sInf_mem_Icc {N M : VonNeumannAlgebra H} {S : Set (VonNeumannAlgebra H)}
    (hne : S.Nonempty) (hS : S ⊆ Set.Icc N M) : sInf S ∈ Set.Icc N M :=
  let ⟨_, hK⟩ := hne; ⟨le_sInf fun _ hL ↦ (hS hL).1, (sInf_le hK).trans (hS hK).2⟩

/-- Nonempty supremum closure of the intermediate interval `Set.Icc N M`. -/
theorem sSup_mem_Icc {N M : VonNeumannAlgebra H} {S : Set (VonNeumannAlgebra H)}
    (hne : S.Nonempty) (hS : S ⊆ Set.Icc N M) : sSup S ∈ Set.Icc N M :=
  let ⟨_, hK⟩ := hne; ⟨(hS hK).1.trans (le_sSup hK), sSup_le fun _ hL ↦ (hS hL).2⟩

/-! ### Commutant Anti-Isomorphism and Extremal Intermediate Subfactors -/
/-- The commutant inclusion $M' \le N'$ is an irreducible subfactor iff $N \le M$ is. -/
theorem isIrreducibleSubfactor_commutant_iff {N M : VonNeumannAlgebra H} :
    IsIrreducibleSubfactor M.commutant N.commutant ↔ IsIrreducibleSubfactor N M := by
  rw [isIrreducibleSubfactor_iff, isIrreducibleSubfactor_iff, commutant_le_commutant_iff,
    relCommutant_commutant]

/-- Restriction of `VonNeumannAlgebra.commutantOrderIso` to
$[N, M] \simeq_o [M', N']^{\mathrm{op}}$, reversing order and exchanging meets and joins. -/
@[expose]
noncomputable def commutantIntervalOrderIso (N M : VonNeumannAlgebra H) :
    Set.Icc N M ≃o (Set.Icc M.commutant N.commutant)ᵒᵈ where
  toFun K := OrderDual.toDual
    ⟨K.val.commutant, commutant_le_commutant K.property.2, commutant_le_commutant K.property.1⟩
  invFun L := ⟨(OrderDual.ofDual L).val.commutant,
    by simpa only [commutant_commutant] using commutant_le_commutant
        (OrderDual.ofDual L).property.2,
    by simpa only [commutant_commutant] using commutant_le_commutant
        (OrderDual.ofDual L).property.1⟩
  left_inv K := Subtype.ext (commutant_commutant K.val)
  right_inv L :=
    OrderDual.ofDual.injective (Subtype.ext (commutant_commutant (OrderDual.ofDual L).val))
  map_rel_iff' := commutant_le_commutant_iff

@[simp, grind =] theorem coe_commutantIntervalOrderIso_apply (N M : VonNeumannAlgebra H)
    (K : Set.Icc N M) :
    ((OrderDual.ofDual (commutantIntervalOrderIso N M K) : Set.Icc M.commutant N.commutant) :
      VonNeumannAlgebra H) = K.val.commutant := rfl

@[simp, grind =] theorem coe_commutantIntervalOrderIso_symm_apply (N M : VonNeumannAlgebra H)
    (L : (Set.Icc M.commutant N.commutant)ᵒᵈ) :
    (((commutantIntervalOrderIso N M).symm L : Set.Icc N M) : VonNeumannAlgebra H) =
      (OrderDual.ofDual L).val.commutant := rfl

/-- The set of **maximal proper intermediate** von Neumann algebras between $N$ and $M$. -/
@[expose]
def maxIntermediateSet (N M : VonNeumannAlgebra H) : Set (VonNeumannAlgebra H) :=
  {K | N < K ∧ K < M ∧ ∀ K₁, K < K₁ → K₁ ≤ M → K₁ = M}

theorem maxIntermediateSet_def (N M : VonNeumannAlgebra H) :
    maxIntermediateSet N M = {K | N < K ∧ K < M ∧ ∀ K₁, K < K₁ → K₁ ≤ M → K₁ = M} := rfl

@[simp, grind =] theorem mem_maxIntermediateSet_iff {N M K : VonNeumannAlgebra H} :
    K ∈ maxIntermediateSet N M ↔ N < K ∧ K < M ∧ ∀ K₁, K < K₁ → K₁ ≤ M → K₁ = M := Iff.rfl

/-- Every maximal proper intermediate von Neumann algebra lies in `Set.Icc N M`. -/
theorem maxIntermediateSet_subset_Icc (N M : VonNeumannAlgebra H) :
    maxIntermediateSet N M ⊆ Set.Icc N M := fun _ hK ↦ ⟨hK.1.le, hK.2.1.le⟩

@[simp] theorem maxIntermediateSet_self (N : VonNeumannAlgebra H) :
    maxIntermediateSet N N = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨h₁, h₂, _⟩ ↦ lt_asymm h₁ h₂

/-- The set of **minimal proper intermediate** von Neumann algebras between $N$ and $M$. -/
@[expose]
def minIntermediateSet (N M : VonNeumannAlgebra H) : Set (VonNeumannAlgebra H) :=
  {K | N < K ∧ K < M ∧ ∀ K₁, N ≤ K₁ → K₁ < K → K₁ = N}

theorem minIntermediateSet_def (N M : VonNeumannAlgebra H) :
    minIntermediateSet N M = {K | N < K ∧ K < M ∧ ∀ K₁, N ≤ K₁ → K₁ < K → K₁ = N} := rfl

@[simp, grind =] theorem mem_minIntermediateSet_iff {N M K : VonNeumannAlgebra H} :
    K ∈ minIntermediateSet N M ↔ N < K ∧ K < M ∧ ∀ K₁, N ≤ K₁ → K₁ < K → K₁ = N := Iff.rfl

/-- Every minimal proper intermediate von Neumann algebra lies in `Set.Icc N M`. -/
theorem minIntermediateSet_subset_Icc (N M : VonNeumannAlgebra H) :
    minIntermediateSet N M ⊆ Set.Icc N M := fun _ hK ↦ ⟨hK.1.le, hK.2.1.le⟩

@[simp] theorem minIntermediateSet_self (N : VonNeumannAlgebra H) :
    minIntermediateSet N N = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨h₁, h₂, _⟩ ↦ lt_asymm h₁ h₂

@[simp] theorem commutant_lt_commutant_iff {A B : VonNeumannAlgebra H} :
    A.commutant < B.commutant ↔ B < A := by
  simp only [lt_iff_le_not_ge, commutant_le_commutant_iff]

/-- The commutant of a maximal proper intermediate subalgebra is minimal for $M' \le N'$. -/
theorem commutant_mem_minIntermediateSet {N M K : VonNeumannAlgebra H}
    (hK : K ∈ maxIntermediateSet N M) :
    K.commutant ∈ minIntermediateSet M.commutant N.commutant :=
  ⟨commutant_lt_commutant_iff.mpr hK.2.1, commutant_lt_commutant_iff.mpr hK.1, fun L hML hLK ↦ by
    rw [← commutant_commutant L, hK.2.2 L.commutant
      (by simpa only [commutant_commutant] using commutant_lt_commutant_iff.mpr hLK)
      (by simpa only [commutant_commutant] using commutant_le_commutant hML)]⟩

/-- The commutant of a minimal proper intermediate subalgebra is maximal for $M' \le N'$. -/
theorem commutant_mem_maxIntermediateSet {N M K : VonNeumannAlgebra H}
    (hK : K ∈ minIntermediateSet N M) :
    K.commutant ∈ maxIntermediateSet M.commutant N.commutant :=
  ⟨commutant_lt_commutant_iff.mpr hK.2.1, commutant_lt_commutant_iff.mpr hK.1, fun L hKL hLN ↦ by
    rw [← commutant_commutant L, hK.2.2 L.commutant
      (by simpa only [commutant_commutant] using commutant_le_commutant hLN)
      (by simpa only [commutant_commutant] using commutant_lt_commutant_iff.mpr hKL)]⟩

/-- Explicit bijection `maxIntermediateSet N M ≃ minIntermediateSet M' N'` via $K \mapsto K'$. -/
@[expose]
noncomputable def commutantMaxToMinEquiv (N M : VonNeumannAlgebra H) :
    maxIntermediateSet N M ≃ minIntermediateSet M.commutant N.commutant where
  toFun K := ⟨K.val.commutant, commutant_mem_minIntermediateSet K.property⟩
  invFun L := ⟨L.val.commutant, by
    simpa only [commutant_commutant] using commutant_mem_maxIntermediateSet L.property⟩
  left_inv K := Subtype.ext (commutant_commutant K.val)
  right_inv L := Subtype.ext (commutant_commutant L.val)

@[simp, grind =] theorem coe_commutantMaxToMinEquiv_apply (N M : VonNeumannAlgebra H)
    (K : maxIntermediateSet N M) :
    (commutantMaxToMinEquiv N M K : VonNeumannAlgebra H) = K.val.commutant := rfl

@[simp, grind =] theorem coe_commutantMaxToMinEquiv_symm_apply (N M : VonNeumannAlgebra H)
    (L : minIntermediateSet M.commutant N.commutant) :
    ((commutantMaxToMinEquiv N M).symm L : VonNeumannAlgebra H) = L.val.commutant := rfl

/-- Explicit bijection `minIntermediateSet N M ≃ maxIntermediateSet M' N'` via $K \mapsto K'$. -/
@[expose]
noncomputable def commutantMinToMaxEquiv (N M : VonNeumannAlgebra H) :
    minIntermediateSet N M ≃ maxIntermediateSet M.commutant N.commutant where
  toFun K := ⟨K.val.commutant, commutant_mem_maxIntermediateSet K.property⟩
  invFun L := ⟨L.val.commutant, by
    simpa only [commutant_commutant] using commutant_mem_minIntermediateSet L.property⟩
  left_inv K := Subtype.ext (commutant_commutant K.val)
  right_inv L := Subtype.ext (commutant_commutant L.val)

@[simp, grind =] theorem coe_commutantMinToMaxEquiv_apply (N M : VonNeumannAlgebra H)
    (K : minIntermediateSet N M) :
    (commutantMinToMaxEquiv N M K : VonNeumannAlgebra H) = K.val.commutant := rfl

@[simp, grind =] theorem coe_commutantMinToMaxEquiv_symm_apply (N M : VonNeumannAlgebra H)
    (L : maxIntermediateSet M.commutant N.commutant) :
    ((commutantMinToMaxEquiv N M).symm L : VonNeumannAlgebra H) = L.val.commutant := rfl

/-- Finiteness duality: `(minIntermediateSet M' N').Finite ↔ (maxIntermediateSet N M).Finite`. -/
theorem finite_minIntermediateSet_commutant_iff (N M : VonNeumannAlgebra H) :
    (minIntermediateSet M.commutant N.commutant).Finite ↔ (maxIntermediateSet N M).Finite := by
  simp only [Set.finite_coe_iff.symm]; exact (commutantMaxToMinEquiv N M).symm.finite_iff

/-- Finiteness duality: `(maxIntermediateSet M' N').Finite ↔ (minIntermediateSet N M).Finite`. -/
theorem finite_maxIntermediateSet_commutant_iff (N M : VonNeumannAlgebra H) :
    (maxIntermediateSet M.commutant N.commutant).Finite ↔ (minIntermediateSet N M).Finite := by
  simp only [Set.finite_coe_iff.symm]; exact (commutantMinToMaxEquiv N M).symm.finite_iff

/-- Commutant duality preserves cardinality: $|{\max}(N, M)| = |{\min}(M', N')|$. -/
theorem natCard_maxIntermediateSet_eq_natCard_minIntermediateSet_commutant
    (N M : VonNeumannAlgebra H) :
    Nat.card (maxIntermediateSet N M) = Nat.card (minIntermediateSet M.commutant N.commutant) :=
  Nat.card_congr (commutantMaxToMinEquiv N M)

/-- Commutant duality preserves cardinality: $|{\min}(N, M)| = |{\max}(M', N')|$. -/
theorem natCard_minIntermediateSet_eq_natCard_maxIntermediateSet_commutant
    (N M : VonNeumannAlgebra H) :
    Nat.card (minIntermediateSet N M) = Nat.card (maxIntermediateSet M.commutant N.commutant) :=
  Nat.card_congr (commutantMinToMaxEquiv N M)

private lemma nontrivial_of_nontrivial_hilbert' [Nontrivial H] (M : VonNeumannAlgebra H) :
    Nontrivial M := ⟨⟨0, 1, fun h ↦ by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  exact hv (by simpa using congrArg (fun T : H →L[ℂ] H ↦ T v) (congrArg Subtype.val h).symm)⟩⟩

/-- On a nontrivial Hilbert space $H$, every finite-dimensional relative commutant $N' \cap M_1$
has positive complex dimension. -/
theorem finrank_relCommutant_pos [Nontrivial H] (M₁ N : VonNeumannAlgebra H)
    [Module.Finite ℂ (M₁.relCommutant N)] : 0 < Module.finrank ℂ (M₁.relCommutant N) := by
  have := nontrivial_of_nontrivial_hilbert' (M₁.relCommutant N); exact Module.finrank_pos

end IrreducibleSubfactor

/-! ### Concrete Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℂ (Fin 2)` -/
section ConcreteTwoDim
/-- On `EuclideanSpace ℂ (Fin 2)`, $\bot \le \top$ is not an irreducible subfactor. -/
theorem not_isIrreducibleSubfactor_bot_top_fin_two :
    ¬ IsIrreducibleSubfactor (⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) ⊤ := by
  intro h
  have htop : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) = ⊥ := by
    simpa [relCommutant_def, commutant_bot] using h.relCommutant_eq_bot
  exact not_isFactor_diagVonNeumannAlgebra (isFactor_iff.mpr <| by
    rw [center_diagVonNeumannAlgebra]; exact le_bot_iff.mp (le_top.trans htop.le))

private lemma bot_lt_diagVonNeumannAlgebra :
    (⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) < diagVonNeumannAlgebra :=
  lt_of_le_of_ne bot_le fun h ↦ not_isFactor_diagVonNeumannAlgebra (h ▸ isFactor_bot)

private lemma diagVonNeumannAlgebra_lt_top :
    diagVonNeumannAlgebra < (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) :=
  lt_of_le_of_ne le_top fun h ↦ not_isAbelian_top_fin_two (h ▸ isAbelian_diagVonNeumannAlgebra)

/-- On `EuclideanSpace ℂ (Fin 2)`, `diagVonNeumannAlgebra` is a strict intermediate algebra between
$\bot$ and $\top$ that is not a factor, showing irreducibility is strictly needed. -/
theorem diagVonNeumannAlgebra_mem_Icc_bot_top_and_not_isFactor :
    (⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) < diagVonNeumannAlgebra ∧
      diagVonNeumannAlgebra < ⊤ ∧ ¬ diagVonNeumannAlgebra.IsFactor :=
  ⟨bot_lt_diagVonNeumannAlgebra, diagVonNeumannAlgebra_lt_top, not_isFactor_diagVonNeumannAlgebra⟩

/-- On `EuclideanSpace ℂ (Fin 2)`, `diagVonNeumannAlgebra` is a maximal proper intermediate von
Neumann algebra between $\bot$ and $\top$. -/
theorem diagVonNeumannAlgebra_mem_maxIntermediateSet_bot_top :
    diagVonNeumannAlgebra ∈
      maxIntermediateSet (⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) ⊤ := by
  refine ⟨bot_lt_diagVonNeumannAlgebra, diagVonNeumannAlgebra_lt_top, fun K₁ hlt _ ↦ ?_⟩
  have hcomm_le : K₁.commutant ≤ diagVonNeumannAlgebra := by
    rw [← commutant_diagVonNeumannAlgebra]; exact commutant_le_commutant hlt.le
  have hcomm_bot : K₁.commutant ≤ ⊥ := fun S hS ↦ by
    obtain ⟨d, hd⟩ := mem_diagVonNeumannAlgebra_iff.mp (hcomm_le hS)
    have hnot : ¬ K₁ ≤ diagVonNeumannAlgebra := not_le_of_gt hlt
    rw [le_iff_mem_imp_mem] at hnot; push Not at hnot
    obtain ⟨T, hTK, hTnD⟩ := hnot
    have hST := mem_commutant_iff.mp hS T hTK
    have hneq_off : T (PiLp.single 2 1 (1 : ℂ)) 0 ≠ 0 ∨ T (PiLp.single 2 0 (1 : ℂ)) 1 ≠ 0 := by
      by_contra hboth; push Not at hboth; apply hTnD; rw [mem_diagVonNeumannAlgebra_iff]
      refine ⟨fun i ↦ T (PiLp.single 2 i 1) i, fun v i ↦ ?_⟩
      have hv : v = v 0 • PiLp.single 2 0 (1 : ℂ) + v 1 • PiLp.single 2 1 (1 : ℂ) := by
        ext k; fin_cases k <;> simp
      conv_lhs => rw [hv]
      simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases i <;> simp [hboth.1, hboth.2, mul_comm]
    have hSe (j : Fin 2) : S (PiLp.single 2 j (1 : ℂ)) = d j • PiLp.single 2 j (1 : ℂ) := by
      ext k; fin_cases j <;> fin_cases k <;> simp [hd]
    have hd_eq : d 0 = d 1 := by
      rcases hneq_off with h01 | h10
      · have hc := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0)
          (DFunLike.congr_fun hST (PiLp.single 2 1 (1 : ℂ)))
        simp only [mul_apply_eq_comp, hSe 1, map_smul, PiLp.smul_apply, smul_eq_mul, hd] at hc
        exact (mul_right_cancel₀ h01 hc).symm
      · have hc := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1)
          (DFunLike.congr_fun hST (PiLp.single 2 0 (1 : ℂ)))
        simp only [mul_apply_eq_comp, hSe 0, map_smul, PiLp.smul_apply, smul_eq_mul, hd] at hc
        exact mul_right_cancel₀ h10 hc
    rw [mem_bot]; refine ⟨d 0, ?_⟩; ext v i
    have hdi : d i = d 0 := by fin_cases i <;> [rfl; exact hd_eq.symm]
    simp [Algebra.algebraMap_eq_smul_one, hd, hdi]
  have htop := commutant_le_commutant hcomm_bot
  rw [commutant_bot, commutant_commutant] at htop; exact eq_top_iff.mpr htop

/-- On `EuclideanSpace ℂ (Fin 2)`, `diagVonNeumannAlgebra` is also a minimal proper intermediate
von Neumann algebra between $\bot$ and $\top$. -/
theorem diagVonNeumannAlgebra_mem_minIntermediateSet_bot_top :
    diagVonNeumannAlgebra ∈
      minIntermediateSet (⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) ⊤ := by
  simpa only [commutant_top, commutant_bot, commutant_diagVonNeumannAlgebra] using
    commutant_mem_minIntermediateSet diagVonNeumannAlgebra_mem_maxIntermediateSet_bot_top

end ConcreteTwoDim

end VonNeumannAlgebra

/-! ### Irreducible Endomorphisms, Unitary Transfer, and Right Frobenius Reciprocity -/

namespace StarAlgHom
section IrreducibleEndomorphism
variable {R N : Type*} [CommSemiring R] [Semiring N] [Algebra R N] [Star N]
/-- A unital $\ast$-endomorphism $\rho : N \to N$ is an **irreducible endomorphism** if every
self-intertwiner $t \in \mathrm{Hom}(\rho, \rho)$ lies in $\mathrm{ran}(\mathrm{algebraMap}\, R\,
N)$. -/
@[expose]
def IsIrreducibleEndomorphism (ρ : N →⋆ₐ[R] N) : Prop :=
  ∀ t : N, IsIntertwiner ρ ρ t → t ∈ Set.range (algebraMap R N)

theorem isIrreducibleEndomorphism_def (ρ : N →⋆ₐ[R] N) :
    ρ.IsIrreducibleEndomorphism =
      (∀ t : N, IsIntertwiner ρ ρ t → t ∈ Set.range (algebraMap R N)) := rfl

@[simp, grind =] theorem isIrreducibleEndomorphism_iff {ρ : N →⋆ₐ[R] N} :
    ρ.IsIrreducibleEndomorphism ↔
      ∀ t : N, IsIntertwiner ρ ρ t → t ∈ Set.range (algebraMap R N) := Iff.rfl

/-- Every self-intertwiner of an irreducible endomorphism is of the form `algebraMap R N c`. -/
theorem IsIrreducibleEndomorphism.eq_algebraMap {ρ : N →⋆ₐ[R] N}
    (hρ : ρ.IsIrreducibleEndomorphism) {t : N} (ht : IsIntertwiner ρ ρ t) :
    ∃ c : R, t = algebraMap R N c :=
  let ⟨c, hc⟩ := hρ t ht; ⟨c, hc.symm⟩

/-- Every self-intertwiner of an irreducible endomorphism is a scalar multiple `c • 1`. -/
theorem IsIrreducibleEndomorphism.eq_smul_one {ρ : N →⋆ₐ[R] N}
    (hρ : ρ.IsIrreducibleEndomorphism) {t : N} (ht : IsIntertwiner ρ ρ t) :
    ∃ c : R, t = c • (1 : N) :=
  let ⟨c, hc⟩ := hρ.eq_algebraMap ht; ⟨c, hc.trans (Algebra.algebraMap_eq_smul_one c)⟩

/-- For any central algebra `N` over `R`, `StarAlgHom.id R N` is irreducible. -/
theorem isIrreducibleEndomorphism_id_of_isCentral [Algebra.IsCentral R N] :
    (StarAlgHom.id R N).IsIrreducibleEndomorphism := fun t ht ↦ by
  have hmem : t ∈ Subalgebra.center R N := by
    rw [Subalgebra.mem_center_iff]; intro a; exact (ht a).symm
  obtain ⟨c, hc⟩ := (Algebra.IsCentral.mem_center_iff (K := R) (D := N)).mp hmem
  exact ⟨c, hc.symm⟩

end IrreducibleEndomorphism
section UnitaryTransfer
variable {R N : Type*} [CommSemiring R] [Semiring N] [Algebra R N] [StarMul N]
/-- Explicit $R$-linear equivalence `Hom(ρ₁, σ₁) ≃ₗ[R] Hom(ρ₂, σ₂)` induced by unitary
intertwiners `u ∈ Hom(ρ₁, ρ₂)` and `v ∈ Hom(σ₁, σ₂)` via $T \mapsto v T u^*$. -/
@[expose]
def intertwinerSubmoduleEquivOfUnitary {ρ₁ ρ₂ σ₁ σ₂ : N →⋆ₐ[R] N}
    (u v : unitary N) (hu : IsIntertwiner ρ₁ ρ₂ (u : N)) (hv : IsIntertwiner σ₁ σ₂ (v : N)) :
    intertwinerSubmodule ρ₁ σ₁ ≃ₗ[R] intertwinerSubmodule ρ₂ σ₂ where
  toFun T := ⟨(v : N) * T.val * star (u : N), by
    rw [mem_intertwinerSubmodule_iff]
    intro a; simpa only [mul_assoc] using (hv.mul (T.property.mul hu.star_mem)) a⟩
  invFun S := ⟨star (v : N) * S.val * (u : N), by
    rw [mem_intertwinerSubmodule_iff]
    intro a; simpa only [mul_assoc] using (hv.star_mem.mul (S.property.mul hu)) a⟩
  left_inv T := Subtype.ext <| by
    obtain ⟨hv₁, _⟩ := Unitary.mem_iff.mp v.property; obtain ⟨hu₁, _⟩ :=
        Unitary.mem_iff.mp u.property
    calc star (v : N) * ((v : N) * T.val * star (u : N)) * (u : N)
      _ = (star (v : N) * (v : N)) * T.val * (star (u : N) * (u : N)) := by simp only [mul_assoc]
      _ = T.val := by rw [hv₁, hu₁, one_mul, mul_one]
  right_inv S := Subtype.ext <| by
    obtain ⟨_, hv₂⟩ := Unitary.mem_iff.mp v.property; obtain ⟨_, hu₂⟩ :=
        Unitary.mem_iff.mp u.property
    calc (v : N) * (star (v : N) * S.val * (u : N)) * star (u : N)
      _ = ((v : N) * star (v : N)) * S.val * ((u : N) * star (u : N)) := by simp only [mul_assoc]
      _ = S.val := by rw [hv₂, hu₂, one_mul, mul_one]
  map_add' _ _ := Subtype.ext <| by simp only [Submodule.coe_add, mul_add, add_mul]
  map_smul' _ _ := Subtype.ext <| by
    simp only [SetLike.val_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, RingHom.id_apply]

@[simp, grind =] theorem coe_intertwinerSubmoduleEquivOfUnitary_apply {ρ₁ ρ₂ σ₁ σ₂ : N →⋆ₐ[R] N}
    (u v : unitary N) (hu : IsIntertwiner ρ₁ ρ₂ (u : N)) (hv : IsIntertwiner σ₁ σ₂ (v : N))
    (T : intertwinerSubmodule ρ₁ σ₁) :
    (intertwinerSubmoduleEquivOfUnitary u v hu hv T : N) = (v : N) * T * star (u : N) := rfl

@[simp, grind =] theorem coe_intertwinerSubmoduleEquivOfUnitary_symm_apply
    {ρ₁ ρ₂ σ₁ σ₂ : N →⋆ₐ[R] N} (u v : unitary N) (hu : IsIntertwiner ρ₁ ρ₂ (u : N))
    (hv : IsIntertwiner σ₁ σ₂ (v : N)) (S : intertwinerSubmodule ρ₂ σ₂) :
    ((intertwinerSubmoduleEquivOfUnitary u v hu hv).symm S : N) =
      star (v : N) * S * (u : N) := rfl

/-- Irreducibility of an endomorphism is invariant under unitary equivalence. -/
theorem IsIrreducibleEndomorphism.of_unitarilyEquiv {ρ σ : N →⋆ₐ[R] N}
    (hρ : ρ.IsIrreducibleEndomorphism) (h : UnitarilyEquiv ρ σ) : σ.IsIrreducibleEndomorphism := by
  obtain ⟨u, hu⟩ := h; obtain ⟨_, hu₂⟩ := Unitary.mem_iff.mp u.property; intro t ht
  have ht' : IsIntertwiner ρ ρ (star (u : N) * t * (u : N)) := fun a ↦ by
    simpa only [mul_assoc] using (hu.star_mem.mul (ht.mul hu)) a
  obtain ⟨c, hc⟩ := hρ.eq_algebraMap ht'
  refine ⟨c, ?_⟩
  calc algebraMap R N c = (u : N) * algebraMap R N c * star (u : N) := by
        rw [← Algebra.commutes, mul_assoc, hu₂, mul_one]
    _ = ((u : N) * star (u : N)) * t * ((u : N) * star (u : N)) := by
        rw [← hc]; simp only [mul_assoc]
    _ = t := by rw [hu₂, one_mul, mul_one]

/-- Unitarily equivalent endomorphisms are simultaneously irreducible. -/
theorem isIrreducibleEndomorphism_congr {ρ σ : N →⋆ₐ[R] N} (h : UnitarilyEquiv ρ σ) :
    ρ.IsIrreducibleEndomorphism ↔ σ.IsIrreducibleEndomorphism :=
  ⟨fun hρ ↦ hρ.of_unitarilyEquiv h, fun hσ ↦ hσ.of_unitarilyEquiv h.symm⟩

/-- An **irreducible endomorphism sector** `[ρ]` is one represented by an irreducible unital
$\ast$-endomorphism `ρ`. -/
@[expose]
def EndomorphismSector.IsIrreducible (s : EndomorphismSector R N) : Prop :=
  Quotient.liftOn s IsIrreducibleEndomorphism
    (fun _ _ h ↦ propext (isIrreducibleEndomorphism_congr h))

@[simp, grind =] theorem EndomorphismSector.isIrreducible_mk_iff {ρ : N →⋆ₐ[R] N} :
    (EndomorphismSector.mk ρ).IsIrreducible ↔ ρ.IsIrreducibleEndomorphism := Iff.rfl

end UnitaryTransfer
section ReducibleDirectSum
variable {R N : Type*} [CommSemiring R] [Semiring N] [StarRing N] [Algebra R N]
/-- Any Cuntz direct sum of $k \ge 2$ copies of a unital $\ast$-endomorphism on a nontrivial ring
$N$ is reducible (not irreducible), since $w_0 w_0^*$ is a non-scalar self-intertwiner. -/
theorem not_isIrreducibleEndomorphism_cuntzDirectSum [Nontrivial N] {k : ℕ} (hk : 2 ≤ k)
    {w : Fin k → N} (hw : IsCuntzFamily w) (ρ₀ : N →⋆ₐ[R] N) :
    ¬ (cuntzDirectSum hw (fun _ ↦ ρ₀)).IsIrreducibleEndomorphism := by
  let i₀ : Fin k := ⟨0, by omega⟩; let i₁ : Fin k := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  have hint : IsIntertwiner (cuntzDirectSum hw (fun _ ↦ ρ₀)) (cuntzDirectSum hw (fun _ ↦ ρ₀))
      (w i₀ * star (w i₀)) :=
    (hw.isIntertwiner_cuntzDirectSum (fun _ ↦ ρ₀) i₀).mul
      (hw.isIntertwiner_cuntzDirectSum (fun _ ↦ ρ₀) i₀).star_mem
  intro hirr; obtain ⟨c, hc⟩ := hirr.eq_algebraMap hint
  have hconj (j : Fin k) : star (w j) * (w i₀ * star (w i₀)) * w j = algebraMap R N c := by
    rw [hc, ← Algebra.commutes, mul_assoc, hw.star_mul_self j, mul_one]
  have h0 : (1 : N) = algebraMap R N c := by
    rw [← hconj i₀]; simp only [← mul_assoc (star (w i₀)), hw.star_mul_self i₀, one_mul]
  have h1 : (0 : N) = algebraMap R N c := by
    rw [← hconj i₁]; simp only [← mul_assoc (star (w i₁)), hw.star_mul_of_ne hne.symm, zero_mul]
  exact zero_ne_one (h1.trans h0.symm)

end ReducibleDirectSum
section RightFrobeniusReciprocity
variable {K N : Type*} [CommSemiring K] [Semiring N] [StarRing N] [Algebra K N]
/-- **Right-hand Frobenius reciprocity** `Hom(ρ ∘ σ, τ) ≃ₗ[K] Hom(ρ, τ ∘ σbar)` given by
`T ↦ T * ρ Rbar` with inverse `S ↦ τ (star R) * S`. -/
@[expose]
def frobeniusReciprocityRightEquiv {σ σbar : N →⋆ₐ[K] N} {R Rbar : N}
    (h : IsConjugateSolution σ σbar R Rbar) (ρ τ : N →⋆ₐ[K] N) :
    intertwinerSubmodule (ρ.comp σ) τ ≃ₗ[K] intertwinerSubmodule ρ (τ.comp σbar) where
  toFun T := ⟨T.val * ρ Rbar, fun a ↦ by
    have hT : T.val * ρ (σ (σbar a)) = τ (σbar a) * T.val := T.property (σbar a)
    calc (T.val * ρ Rbar) * ρ a = T.val * ρ (Rbar * a) := by rw [mul_assoc, ← map_mul]
      _ = (T.val * ρ (σ (σbar a))) * ρ Rbar := by
          rw [h.intertwiner_left.id_left a, comp_apply, map_mul, mul_assoc]
      _ = τ (σbar a) * (T.val * ρ Rbar) := by rw [hT, mul_assoc]⟩
  invFun S := ⟨τ (star R) * S.val, fun a ↦ by
    have hS : S.val * ρ (σ a) = τ (σbar (σ a)) * S.val := S.property (σ a)
    have hR : star R * σbar (σ a) = a * star R := h.intertwiner_right.star_id_left a
    calc (τ (star R) * S.val) * ρ (σ a) = τ (star R * σbar (σ a)) * S.val := by
          rw [mul_assoc, hS, ← mul_assoc, ← map_mul]
      _ = τ a * (τ (star R) * S.val) := by rw [hR, map_mul, mul_assoc]⟩
  left_inv T := Subtype.ext <| by
    have hT : τ (star R) * T.val = T.val * ρ (σ (star R)) := (T.property (star R)).symm
    calc τ (star R) * (T.val * ρ Rbar) = T.val * ρ (σ (star R) * Rbar) := by
          rw [← mul_assoc, hT, mul_assoc, ← map_mul]
      _ = T.val := by rw [h.apply_star_right_mul, map_one, mul_one]
  right_inv S := Subtype.ext <| by
    have hS : S.val * ρ Rbar = τ (σbar Rbar) * S.val := S.property Rbar
    calc (τ (star R) * S.val) * ρ Rbar = τ (star R * σbar Rbar) * S.val := by
          rw [mul_assoc, hS, ← mul_assoc, ← map_mul]
      _ = S.val := by rw [h.star_right_mul_apply, map_one, one_mul]
  map_add' _ _ := Subtype.ext <| by simp only [Submodule.coe_add, add_mul]
  map_smul' _ _ := Subtype.ext <| by
    simp only [SetLike.val_smul, Algebra.smul_mul_assoc, RingHom.id_apply]

@[simp, grind =] theorem coe_frobeniusReciprocityRightEquiv_apply {σ σbar : N →⋆ₐ[K] N}
    {R Rbar : N} (h : IsConjugateSolution σ σbar R Rbar) (ρ τ : N →⋆ₐ[K] N)
    (T : intertwinerSubmodule (ρ.comp σ) τ) :
    (frobeniusReciprocityRightEquiv h ρ τ T : N) = T * ρ Rbar := rfl

@[simp, grind =] theorem coe_frobeniusReciprocityRightEquiv_symm_apply {σ σbar : N →⋆ₐ[K] N}
    {R Rbar : N} (h : IsConjugateSolution σ σbar R Rbar) (ρ τ : N →⋆ₐ[K] N)
    (S : intertwinerSubmodule ρ (τ.comp σbar)) :
    ((frobeniusReciprocityRightEquiv h ρ τ).symm S : N) = τ (star R) * S := rfl

/-- Unitary invariance of intertwiner dimension: `finrank K Hom(ρ₁, σ₁) = finrank K Hom(ρ₂, σ₂)`
whenever `ρ₁ ≅ ρ₂` and `σ₁ ≅ σ₂`. -/
theorem finrank_intertwinerSubmodule_eq_of_unitarilyEquiv {ρ₁ ρ₂ σ₁ σ₂ : N →⋆ₐ[K] N}
    (hρ : UnitarilyEquiv ρ₁ ρ₂) (hσ : UnitarilyEquiv σ₁ σ₂) :
    Module.finrank K (intertwinerSubmodule ρ₁ σ₁) =
      Module.finrank K (intertwinerSubmodule ρ₂ σ₂) :=
  let ⟨u, hu⟩ := hρ; let ⟨v, hv⟩ := hσ
  (intertwinerSubmoduleEquivOfUnitary u v hu hv).finrank_eq

/-- Left Frobenius reciprocity on dimensions:
`finrank K Hom(ρ ∘ α, β) = finrank K Hom(α, ρbar ∘ β)`. -/
theorem finrank_intertwinerSubmodule_comp_left {ρ ρbar : N →⋆ₐ[K] N} {R Rbar : N}
    (h : IsConjugateSolution ρ ρbar R Rbar) (α β : N →⋆ₐ[K] N) :
    Module.finrank K (intertwinerSubmodule (ρ.comp α) β) =
      Module.finrank K (intertwinerSubmodule α (ρbar.comp β)) :=
  (frobeniusReciprocityEquiv h α β).finrank_eq

/-- Right Frobenius reciprocity on dimensions:
`finrank K Hom(ρ ∘ σ, τ) = finrank K Hom(ρ, τ ∘ σbar)`. -/
theorem finrank_intertwinerSubmodule_comp_right {σ σbar : N →⋆ₐ[K] N} {R Rbar : N}
    (h : IsConjugateSolution σ σbar R Rbar) (ρ τ : N →⋆ₐ[K] N) :
    Module.finrank K (intertwinerSubmodule (ρ.comp σ) τ) =
      Module.finrank K (intertwinerSubmodule ρ (τ.comp σbar)) :=
  (frobeniusReciprocityRightEquiv h ρ τ).finrank_eq

end RightFrobeniusReciprocity

/-! ### Minimal Left-Inverse Balance Equation and Sharpness Counterexamples -/
section LeftInverseBalance
section Algebraic
variable {N : Type*} [Ring N] [Algebra ℂ N]
/-- Two $\mathbb{C}$-linear maps $\phi_1, \phi_2 : N \to N$ with weights $d_1, d_2 \in \mathbb{R}$
satisfy the **minimal left-inverse balance equation** for $t \in N$ if
$d_1 \phi_1(m t) = d_2 \phi_2(t m)$ for all $m \in N$. -/
@[expose]
def IsLeftInverseBalanced (d₁ d₂ : ℝ) (φ₁ φ₂ : N →ₗ[ℂ] N) (t : N) : Prop :=
  ∀ m : N, (d₁ : ℂ) • φ₁ (m * t) = (d₂ : ℂ) • φ₂ (t * m)

theorem isLeftInverseBalanced_def (d₁ d₂ : ℝ) (φ₁ φ₂ : N →ₗ[ℂ] N) (t : N) :
    IsLeftInverseBalanced d₁ d₂ φ₁ φ₂ t =
      (∀ m : N, (d₁ : ℂ) • φ₁ (m * t) = (d₂ : ℂ) • φ₂ (t * m)) := rfl

@[simp, grind =] theorem isLeftInverseBalanced_iff {d₁ d₂ : ℝ} {φ₁ φ₂ : N →ₗ[ℂ] N} {t : N} :
    IsLeftInverseBalanced d₁ d₂ φ₁ φ₂ t ↔
      ∀ m : N, (d₁ : ℂ) • φ₁ (m * t) = (d₂ : ℂ) • φ₂ (t * m) := Iff.rfl
variable [StarRing N]
/-- The **weighted Cuntz direct-sum left inverse**
$x \mapsto \bigl(\sum_i d_i\bigr)^{-1} \sum_i d_i \phi_i(w_i^* x w_i)$. -/
@[expose]
noncomputable def cuntzWeightedLeftInverse {k : ℕ} (w : Fin k → N) (d : Fin k → ℝ)
    (φ : Fin k → (N →ₗ[ℂ] N)) : N →ₗ[ℂ] N where
  toFun x := ((∑ i : Fin k, d i : ℝ) : ℂ)⁻¹ • ∑ i : Fin k, (d i : ℂ) • φ i (star (w i) * x * w i)
  map_add' x y := by
    rw [← smul_add, ← Finset.sum_add_distrib]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_add, ← map_add, mul_add, add_mul]
  map_smul' c x := by
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, map_smul, RingHom.id_apply]
    have h : ∑ i : Fin k, (d i : ℂ) • c • φ i (star (w i) * x * w i) =
        c • ∑ i : Fin k, (d i : ℂ) • φ i (star (w i) * x * w i) := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
    rw [h, smul_comm]

@[simp, grind =] theorem cuntzWeightedLeftInverse_apply {k : ℕ} (w : Fin k → N) (d : Fin k → ℝ)
    (φ : Fin k → (N →ₗ[ℂ] N)) (x : N) :
    cuntzWeightedLeftInverse w d φ x =
      ((∑ i : Fin k, d i : ℝ) : ℂ)⁻¹ •
        ∑ i : Fin k, (d i : ℂ) • φ i (star (w i) * x * w i) := rfl

/-- When `∑ i, d i ≠ 0` and each `φ i` is unital, `cuntzWeightedLeftInverse` is unital. -/
theorem cuntzWeightedLeftInverse_one {k : ℕ} {w : Fin k → N} (hw : IsCuntzFamily w)
    {d : Fin k → ℝ} (hd : ∑ i : Fin k, d i ≠ 0) {φ : Fin k → (N →ₗ[ℂ] N)}
    (hφ : ∀ i, φ i 1 = 1) : cuntzWeightedLeftInverse w d φ 1 = 1 := by
  have hsum : ((∑ i : Fin k, d i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  rw [cuntzWeightedLeftInverse_apply]
  calc ((∑ i : Fin k, d i : ℝ) : ℂ)⁻¹ • ∑ i : Fin k, (d i : ℂ) • φ i (star (w i) * 1 * w i)
    _ = ((∑ i : Fin k, d i : ℝ) : ℂ)⁻¹ • ((∑ i : Fin k, d i : ℝ) : ℂ) • (1 : N) := by
        rw [Complex.ofReal_sum, Finset.sum_smul]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_one, hw.star_mul_self i, hφ i]
    _ = 1 := by rw [smul_smul, inv_mul_cancel₀ hsum, one_smul]

/-- Two-sided bimodule retraction property of `cuntzWeightedLeftInverse` for `cuntzDirectSum`. -/
theorem cuntzWeightedLeftInverse_bimodule {k : ℕ} {w : Fin k → N} (hw : IsCuntzFamily w)
    (ρ : Fin k → N →⋆ₐ[ℂ] N) {d : Fin k → ℝ} {φ : Fin k → (N →ₗ[ℂ] N)}
    (hbi : ∀ i (a x b : N), φ i (ρ i a * x * ρ i b) = a * φ i x * b) (a x b : N) :
    cuntzWeightedLeftInverse w d φ (cuntzDirectSum hw ρ a * x * cuntzDirectSum hw ρ b) =
      a * cuntzWeightedLeftInverse w d φ x * b := by
  rw [cuntzWeightedLeftInverse_apply, cuntzWeightedLeftInverse_apply]
  have hterm (i : Fin k) :
      star (w i) * (cuntzDirectSum hw ρ a * x * cuntzDirectSum hw ρ b) * w i =
        ρ i a * (star (w i) * x * w i) * ρ i b := by
    have hL := (hw.isIntertwiner_cuntzDirectSum ρ i).star_mem a
    have hR := ((hw.isIntertwiner_cuntzDirectSum ρ i) b).symm
    calc star (w i) * (cuntzDirectSum hw ρ a * x * cuntzDirectSum hw ρ b) * w i
      _ = (star (w i) * cuntzDirectSum hw ρ a) * x * (cuntzDirectSum hw ρ b * w i) := by
          simp only [mul_assoc]
      _ = ρ i a * (star (w i) * x * w i) * ρ i b := by rw [hL, hR]; simp only [mul_assoc]
  simp only [hterm, hbi, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Finset.mul_sum,
    Finset.sum_mul]

/-- **Minimal left-inverse balance for Cuntz inclusion intertwiners** $w_j$. -/
theorem isLeftInverseBalanced_cuntzWeighted_gen {k : ℕ} {w : Fin k → N} (hw : IsCuntzFamily w)
    {d : Fin k → ℝ} (hd : ∑ i : Fin k, d i ≠ 0) (φ : Fin k → (N →ₗ[ℂ] N)) (j : Fin k) :
    IsLeftInverseBalanced (d j) (∑ i : Fin k, d i)
      (φ j) (cuntzWeightedLeftInverse w d φ) (w j) := fun m ↦ by
  rw [cuntzWeightedLeftInverse_apply, smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hd), one_smul, Finset.sum_eq_single j]
  · rw [← mul_assoc, hw.star_mul_self j, one_mul]
  · intro i _ hij
    rw [show star (w i) * (w j * m) * w i = 0 by
      rw [← mul_assoc (star (w i)), hw.star_mul_of_ne hij, zero_mul, zero_mul], map_zero, smul_zero]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

/-- **Minimal left-inverse balance for Cuntz projection intertwiners** $w_j^*$. -/
theorem isLeftInverseBalanced_cuntzWeighted_star_gen {k : ℕ} {w : Fin k → N} (hw : IsCuntzFamily w)
    {d : Fin k → ℝ} (hd : ∑ i : Fin k, d i ≠ 0) (φ : Fin k → (N →ₗ[ℂ] N)) (j : Fin k) :
    IsLeftInverseBalanced (∑ i : Fin k, d i) (d j)
      (cuntzWeightedLeftInverse w d φ) (φ j) (star (w j)) := fun m ↦ by
  rw [cuntzWeightedLeftInverse_apply, smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hd), one_smul, Finset.sum_eq_single j]
  · rw [show star (w j) * (m * star (w j)) * w j = star (w j) * m by
      simp only [mul_assoc, hw.star_mul_self j, mul_one]]
  · intro i _ hij
    rw [show star (w i) * (m * star (w j)) * w i = 0 by
      simp only [mul_assoc, hw.star_mul_of_ne hij.symm, mul_zero], map_zero, smul_zero]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

/-- **Minimal left-inverse balance for cross-summand intertwiners** $t = w_j s w_l^*$. -/
theorem isLeftInverseBalanced_cuntzWeighted_cross {k : ℕ} {w : Fin k → N} (hw : IsCuntzFamily w)
    {d : Fin k → ℝ} (hd : ∑ i : Fin k, d i ≠ 0) (φ : Fin k → (N →ₗ[ℂ] N)) {j l : Fin k} {s : N}
    (hs : IsLeftInverseBalanced (d l) (d j) (φ l) (φ j) s) :
    IsLeftInverseBalanced (∑ i : Fin k, d i) (∑ i : Fin k, d i)
      (cuntzWeightedLeftInverse w d φ) (cuntzWeightedLeftInverse w d φ)
      (w j * s * star (w l)) := fun m ↦ by
  simp only [cuntzWeightedLeftInverse_apply, smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hd), one_smul]
  rw [Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single j]
    · rw [show star (w l) * (m * (w j * s * star (w l))) * w l = (star (w l) * m * w j) * s by
            simp only [mul_assoc, hw.star_mul_self l, mul_one],
          show star (w j) * (w j * s * star (w l) * m) * w j = s * (star (w l) * m * w j) by
            simp only [← mul_assoc (star (w j)) (w j), hw.star_mul_self j, one_mul, mul_assoc]]
      exact hs (star (w l) * m * w j)
    · intro i _ hij
      rw [show star (w i) * (w j * s * star (w l) * m) * w i = 0 by
        simp only [← mul_assoc, hw.star_mul_of_ne hij, zero_mul], map_zero, smul_zero]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  · intro i _ hil
    rw [show star (w i) * (m * (w j * s * star (w l))) * w i = 0 by
      simp only [mul_assoc, hw.star_mul_of_ne hil.symm, mul_zero], map_zero, smul_zero]
  · exact fun hl ↦ absurd (Finset.mem_univ l) hl

/-- The **balanced Cuntz direct-sum left inverse** $x \mapsto k^{-1} \sum_i w_i^* x w_i$. -/
@[expose]
noncomputable def cuntzDirectSumLeftInverse {k : ℕ} (w : Fin k → N) : N →ₗ[ℂ] N :=
  cuntzWeightedLeftInverse w (fun _ ↦ 1) (fun _ ↦ LinearMap.id)

@[simp, grind =] theorem cuntzDirectSumLeftInverse_apply {k : ℕ} (w : Fin k → N) (x : N) :
    cuntzDirectSumLeftInverse w x = (k : ℂ)⁻¹ • ∑ i : Fin k, star (w i) * x * w i := by
  simp only [cuntzDirectSumLeftInverse, cuntzWeightedLeftInverse_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Complex.ofReal_natCast,
    Complex.ofReal_one, one_smul, LinearMap.id_apply]

/-- For a Cuntz family $w : \mathrm{Fin}\, k \to N$, `cuntzDirectSumLeftInverse w` satisfies
the left-inverse balance equation for every matrix-unit intertwiner $w_j w_l^*$. -/
theorem isLeftInverseBalanced_cuntzDirectSum_matrixUnit {k : ℕ} {w : Fin k → N}
    (hw : IsCuntzFamily w) (j l : Fin k) :
    IsLeftInverseBalanced (k : ℝ) (k : ℝ)
      (cuntzDirectSumLeftInverse w) (cuntzDirectSumLeftInverse w) (w j * star (w l)) := by
  have hk : ∑ _i : Fin k, (1 : ℝ) ≠ 0 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact Nat.cast_ne_zero.mpr (by have := hw.one_le; omega)
  have hs : IsLeftInverseBalanced 1 1 (LinearMap.id : N →ₗ[ℂ] N) LinearMap.id 1 := fun m ↦ by
    simp only [mul_one, one_mul]
  simpa only [cuntzDirectSumLeftInverse, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] using
    isLeftInverseBalanced_cuntzWeighted_cross hw hk (fun _ ↦ LinearMap.id) (j := j) (l := l) hs

/-- Transporting `R₁ ∈ Hom(id, ρbar₁ ∘ ρ₁)` across a unitary `u ∈ Hom(ρ₁, ρ₂)` yields
`ρbar₁ u * R₁ ∈ Hom(id, ρbar₁ ∘ ρ₂)`. -/
theorem isIntertwiner_map_unitary_mul {ρ₁ ρ₂ ρbar₁ : N →⋆ₐ[ℂ] N} {R₁ : N} (u : unitary N)
    (hu : IsIntertwiner ρ₁ ρ₂ (u : N))
    (hR₁ : IsIntertwiner (StarAlgHom.id ℂ N) (ρbar₁.comp ρ₁) R₁) :
    IsIntertwiner (StarAlgHom.id ℂ N) (ρbar₁.comp ρ₂) (ρbar₁ (u : N) * R₁) := fun a ↦ by
  calc (ρbar₁ (u : N) * R₁) * a = ρbar₁ (u : N) * (ρbar₁ (ρ₁ a) * R₁) := by
        rw [mul_assoc, hR₁.id_left a]; rfl
    _ = ρbar₁ ((u : N) * ρ₁ a) * R₁ := by rw [← mul_assoc, ← map_mul]
    _ = ρbar₁ (ρ₂ a) * (ρbar₁ (u : N) * R₁) := by rw [hu a, map_mul, mul_assoc]

/-- Transporting `R₁` by a unitary `u` preserves `star R₁ * R₁ = d • 1`. -/
theorem star_map_unitary_mul_self {ρbar₁ : N →⋆ₐ[ℂ] N} {R₁ : N} {d : ℝ} (u : unitary N)
    (hnorm : star R₁ * R₁ = (d : ℂ) • 1) :
    star (ρbar₁ (u : N) * R₁) * (ρbar₁ (u : N) * R₁) = (d : ℂ) • 1 := by
  obtain ⟨hu₁, _⟩ := Unitary.mem_iff.mp u.property
  calc star (ρbar₁ (u : N) * R₁) * (ρbar₁ (u : N) * R₁)
    _ = star R₁ * (ρbar₁ (star (u : N) * (u : N)) * R₁) := by
        rw [star_mul, ← map_star, map_mul]; simp only [mul_assoc]
    _ = (d : ℂ) • 1 := by rw [hu₁, map_one, one_mul, hnorm]

end Algebraic
section CStarStandard
variable {N : Type*} [CStarAlgebra N] [PartialOrder N] [StarOrderedRing N]
/-- For the canonical symmetric conjugate solution $R = \sum_i w_i^2$ of a Cuntz family $w$,
`standardLeftInverse` coincides with `cuntzDirectSumLeftInverse`. -/
theorem cuntzDirectSumLeftInverse_eq_standardLeftInverse {k : ℕ} {w : Fin k → N}
    (hw : IsCuntzFamily w) :
    let ρ := cuntzDirectSum hw (fun _ ↦ StarAlgHom.id ℂ N)
    let R := ∑ i : Fin k, w i ^ 2
    have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hw.one_le)
    ∀ x : N, standardLeftInverse ρ R hk x = cuntzDirectSumLeftInverse w x := by
  intro ρ R hk x
  have hwiR (i : Fin k) : star (w i) * R = w i := by
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [sq, ← mul_assoc, hw.star_mul_self i, one_mul]
    · intro l _ hli; rw [sq, ← mul_assoc, hw.star_mul_of_ne hli.symm, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hRwj (j : Fin k) : star R * w j = star (w j) := by
    rw [show star R * w j = star (star (w j) * R) by rw [star_mul, star_star], hwiR j]
  rw [standardLeftInverse_apply, cuntzDirectSumLeftInverse_apply, Complex.ofReal_natCast]
  congr 1
  have hρx : ρ x = ∑ j : Fin k, w j * x * star (w j) := rfl
  have hmul : star R * (∑ j : Fin k, w j * x * star (w j)) =
      ∑ j : Fin k, star R * (w j * x * star (w j)) := Finset.mul_sum _ _ _
  calc star R * ρ x * R = (∑ j : Fin k, star R * (w j * x * star (w j))) * R := by rw [hρx, hmul]
    _ = ∑ j : Fin k, (star R * w j) * x * (star (w j) * R) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [mul_assoc]
    _ = ∑ j : Fin k, star (w j) * x * w j := Finset.sum_congr rfl fun j _ ↦ by
        rw [hRwj j, hwiR j]

/-- Conjugation formula for `standardLeftInverse` under unitary transport `R₂ = ρbar₁ u * R₁`. -/
theorem standardLeftInverse_map_unitary_mul (ρbar₁ : N →⋆ₐ[ℂ] N) (R₁ : N) {d : ℝ} (hd : 0 < d)
    (u : unitary N) (x : N) :
    standardLeftInverse ρbar₁ (ρbar₁ (u : N) * R₁) hd x =
      standardLeftInverse ρbar₁ R₁ hd (star (u : N) * x * (u : N)) := by
  simp only [standardLeftInverse_apply, star_mul, ← map_star, map_mul, mul_assoc]

/-- **Minimal left-inverse balance for unitary intertwiners**: `ϕ₁(m * u) = ϕ₂(u * m)`. -/
theorem standardLeftInverse_unitary_intertwining (ρbar₁ : N →⋆ₐ[ℂ] N) (R₁ : N) {d : ℝ}
    (hd : 0 < d) (u : unitary N) (m : N) :
    standardLeftInverse ρbar₁ R₁ hd (m * (u : N)) =
      standardLeftInverse ρbar₁ (ρbar₁ (u : N) * R₁) hd ((u : N) * m) := by
  obtain ⟨hu₁, _⟩ := Unitary.mem_iff.mp u.property
  rw [standardLeftInverse_map_unitary_mul]; congr 1
  calc m * (u : N) = (star (u : N) * (u : N)) * m * (u : N) := by rw [hu₁, one_mul]
    _ = star (u : N) * ((u : N) * m) * (u : N) := by simp only [mul_assoc]

/-- Bundled `IsLeftInverseBalanced` statement for `standardLeftInverse` under unitary transport. -/
theorem isLeftInverseBalanced_standardLeftInverse_unitary (ρbar₁ : N →⋆ₐ[ℂ] N) (R₁ : N) {d : ℝ}
    (hd : 0 < d) (u : unitary N) :
    IsLeftInverseBalanced d d
      (standardLeftInverse ρbar₁ R₁ hd).toLinearMap
      (standardLeftInverse ρbar₁ (ρbar₁ (u : N) * R₁) hd).toLinearMap (u : N) := fun m ↦ by
  change (d : ℂ) • standardLeftInverse ρbar₁ R₁ hd (m * (u : N)) =
    (d : ℂ) • standardLeftInverse ρbar₁ (ρbar₁ (u : N) * R₁) hd ((u : N) * m)
  rw [standardLeftInverse_unitary_intertwining]

end CStarStandard

/-! ### Sharpness Counterexamples for Unbalanced Left Inverses -/
section SharpnessCounterexamples
/-- **Sharpness counterexample on $M_2(\mathbb{C})$**: the unital weighted diagonal expectation
$\phi_w(X) = (\frac{1}{3} X_{00} + \frac{2}{3} X_{11}) I_2$ satisfies $\phi_w(1) = 1$, yet fails
$\phi_w(m t) = \phi_w(t m)$ for $t = E_{01}$ and $m = E_{10}$ ($\frac{2}{3} \ne \frac{1}{3}$). -/
theorem exists_unbalanced_matrix_two_weighted_trace :
    ∃ (φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
      (t m : Matrix (Fin 2) (Fin 2) ℂ), φ 1 = 1 ∧ φ (m * t) ≠ φ (t * m) := by
  let φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun X ↦ ((1 / 3 : ℂ) * X 0 0 + (2 / 3 : ℂ) * X 1 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      map_add' := fun X Y ↦ by simp only [Matrix.add_apply, mul_add, ← add_smul]; congr 1; ring
      map_smul' := fun c X ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul]; congr 1; ring }
  let t : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let m : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨φ, t, m, ?_, fun heq ↦ ?_⟩
  · ext i j; simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, mul_one, smul_eq_mul]; norm_num
  · have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
    have hmt00 : (m * t) 0 0 = 0 := by simp [m, t, Matrix.mul_apply]
    have hmt11 : (m * t) 1 1 = 1 := by simp [m, t, Matrix.mul_apply]
    have htm00 : (t * m) 0 0 = 1 := by simp [m, t, Matrix.mul_apply]
    have htm11 : (t * m) 1 1 = 0 := by simp [m, t, Matrix.mul_apply]
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, hmt00, hmt11, htm00, htm11] at h00
    norm_num at h00

private lemma weighted_cuntz_two_spec {N : Type*} [Ring N] [StarRing N] [Algebra ℂ N]
    [StarModule ℂ N] {s0 s1 : N} (h00 : star s0 * s0 = 1) (h11 : star s1 * s1 = 1)
    (h01 : star s0 * s1 = 0) (h10 : star s1 * s0 = 0)
    (ρ : N →⋆ₐ[ℂ] N) (hρ : ∀ a, ρ a = s0 * a * star s0 + s1 * a * star s1) (c₀ c₁ : ℝ) :
    let X := (c₀ : ℂ) • (s0 * s0) + (c₁ : ℂ) • (s1 * s1)
    IsIntertwiner (StarAlgHom.id ℂ N) (ρ.comp ρ) X ∧
      star s0 * X = (c₀ : ℂ) • s0 ∧ star s1 * X = (c₁ : ℂ) • s1 ∧
      star X * s0 = (c₀ : ℂ) • star s0 ∧ star X * s1 = (c₁ : ℂ) • star s1 ∧
      star X * X = ((c₀ ^ 2 + c₁ ^ 2 : ℝ) : ℂ) • 1 := by
  intro X
  have hL0 : star s0 * X = (c₀ : ℂ) • s0 := by
    simp only [X, mul_add, Algebra.mul_smul_comm, ← mul_assoc, h00, h01, one_mul, zero_mul,
      smul_zero, add_zero]
  have hL1 : star s1 * X = (c₁ : ℂ) • s1 := by
    simp only [X, mul_add, Algebra.mul_smul_comm, ← mul_assoc, h10, h11, one_mul, zero_mul,
      smul_zero, zero_add]
  have hS0 : star X * s0 = (c₀ : ℂ) • star s0 := by
    rw [show star X * s0 = star (star s0 * X) by rw [star_mul, star_star], hL0, star_smul]
    simp only [RCLike.star_def, Complex.conj_ofReal]
  have hS1 : star X * s1 = (c₁ : ℂ) • star s1 := by
    rw [show star X * s1 = star (star s1 * X) by rw [star_mul, star_star], hL1, star_smul]
    simp only [RCLike.star_def, Complex.conj_ofReal]
  have hint : IsIntertwiner (StarAlgHom.id ℂ N) (ρ.comp ρ) X := fun a ↦ by
    change X * a = ρ (ρ a) * X; symm
    have ha0 : ρ a * s0 = s0 * a := by
      rw [hρ a, add_mul, mul_assoc (s0 * a), mul_assoc (s1 * a), h00, h10]; simp
    have ha1 : ρ a * s1 = s1 * a := by
      rw [hρ a, add_mul, mul_assoc (s0 * a), mul_assoc (s1 * a), h01, h11]; simp
    calc ρ (ρ a) * X = s0 * ρ a * (star s0 * X) + s1 * ρ a * (star s1 * X) := by
          rw [hρ (ρ a), add_mul]; simp only [mul_assoc]
      _ = (c₀ : ℂ) • (s0 * (ρ a * s0)) + (c₁ : ℂ) • (s1 * (ρ a * s1)) := by
          rw [hL0, hL1]; simp only [Algebra.mul_smul_comm, mul_assoc]
      _ = X * a := by rw [ha0, ha1]; simp only [X, add_mul, Algebra.smul_mul_assoc, mul_assoc]
  have hnorm : star X * X = ((c₀ ^ 2 + c₁ ^ 2 : ℝ) : ℂ) • 1 := by
    have hXstar : star X = (c₀ : ℂ) • (star s0 * star s0) + (c₁ : ℂ) • (star s1 * star s1) := by
      simp only [X, star_add, star_smul, star_mul, RCLike.star_def, Complex.conj_ofReal]
    calc star X * X
      _ = (c₀ : ℂ) • (star s0 * (star s0 * X)) + (c₁ : ℂ) • (star s1 * (star s1 * X)) := by
          rw [hXstar, add_mul]; simp only [Algebra.smul_mul_assoc, mul_assoc]
      _ = ((c₀ : ℂ) * c₀) • 1 + ((c₁ : ℂ) * c₁) • 1 := by
          rw [hL0, hL1, Algebra.mul_smul_comm, Algebra.mul_smul_comm, h00, h11, smul_smul,
            smul_smul]
      _ = ((c₀ ^ 2 + c₁ ^ 2 : ℝ) : ℂ) • 1 := by rw [← add_smul]; push_cast; ring_nf
  exact ⟨hint, hL0, hL1, hS0, hS1, hnorm⟩

/-- **Sharpness counterexample for a non-standard conjugate solution on
$\mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$**: for $\rho(a) = S_0 a S_0^* + S_1 a S_1^*$ with
`![lp.evenShift, lp.oddShift]`, the unbalanced pair $R = S_0^2 + 2 S_1^2$,
$\bar{R} = S_0^2 + \frac{1}{2} S_1^2$ solves the conjugate equations with $R^* R = 5 \cdot 1$ and
$\bar{R}^* \bar{R} = \frac{5}{4} \cdot 1$, yet for $t = S_0 S_1^* \in \mathrm{Hom}(\rho, \rho)$ and
$m = S_1 S_0^*$, $\phi_R(m t) = \frac{4}{5} \cdot 1 \ne \frac{1}{5} \cdot 1 = \phi_R(t m)$. -/
theorem exists_unbalanced_conjugateSolution_lp_two :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let ρ : (H →L[ℂ] H) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
      cuntzDirectSum lp.isCuntzFamily_evenShift_oddShift (fun _ ↦ StarAlgHom.id ℂ (H →L[ℂ] H))
    ∃ (R Rbar t : H →L[ℂ] H),
      IsConjugateSolution ρ ρ R Rbar ∧
      star R * R = ((5 : ℝ) : ℂ) • 1 ∧
      star Rbar * Rbar = ((5 / 4 : ℝ) : ℂ) • 1 ∧
      IsIntertwiner ρ ρ t ∧
      ¬ IsLeftInverseBalanced 5 5
        (standardLeftInverse ρ R (by norm_num : (0 : ℝ) < 5)).toLinearMap
        (standardLeftInverse ρ R (by norm_num : (0 : ℝ) < 5)).toLinearMap t := by
  intro H ρ
  have hw := lp.isCuntzFamily_evenShift_oddShift
  let s0 : H →L[ℂ] H := lp.evenShift; let s1 : H →L[ℂ] H := lp.oddShift
  have h00 : star s0 * s0 = 1 := hw.star_mul_self 0
  have h11 : star s1 * s1 = 1 := hw.star_mul_self 1
  have h01 : star s0 * s1 = 0 := hw.star_mul_of_ne (i := 0) (j := 1) (by decide)
  have h10 : star s1 * s0 = 0 := hw.star_mul_of_ne (i := 1) (j := 0) (by decide)
  have hsum : s0 * star s0 + s1 * star s1 = 1 := by
    simpa [Fin.sum_univ_two, s0, s1] using hw.sum_mul_star
  have hρ_eq (a : H →L[ℂ] H) : ρ a = s0 * a * star s0 + s1 * a * star s1 := by
    simp [ρ, cuntzDirectSum_apply, Fin.sum_univ_two, s0, s1]
  let R : H →L[ℂ] H := ((1 : ℝ) : ℂ) • (s0 * s0) + ((2 : ℝ) : ℂ) • (s1 * s1)
  let Rbar : H →L[ℂ] H := ((1 : ℝ) : ℂ) • (s0 * s0) + ((2⁻¹ : ℝ) : ℂ) • (s1 * s1)
  obtain ⟨hR_int, hR0, hR1, hRS0, hRS1, hRnorm⟩ :=
    weighted_cuntz_two_spec h00 h11 h01 h10 ρ hρ_eq 1 2
  obtain ⟨hRb_int, hRb0, hRb1, hRbS0, hRbS1, hRbnorm⟩ :=
    weighted_cuntz_two_spec h00 h11 h01 h10 ρ hρ_eq 1 2⁻¹
  have hconj1 : star Rbar * ρ R = 1 := calc
    star Rbar * ρ R = (star Rbar * s0) * R * star s0 + (star Rbar * s1) * R * star s1 := by
        rw [hρ_eq R, mul_add]; simp only [mul_assoc]
    _ = 1 := by
        rw [hRbS0, hRbS1]; simp only [Algebra.smul_mul_assoc]
        rw [hR0, hR1]; simp only [Algebra.smul_mul_assoc, smul_smul]; norm_num; exact hsum
  have hconj2 : star R * ρ Rbar = 1 := calc
    star R * ρ Rbar = (star R * s0) * Rbar * star s0 + (star R * s1) * Rbar * star s1 := by
        rw [hρ_eq Rbar, mul_add]; simp only [mul_assoc]
    _ = 1 := by
        rw [hRS0, hRS1]; simp only [Algebra.smul_mul_assoc]
        rw [hRb0, hRb1]; simp only [Algebra.smul_mul_assoc, smul_smul]; norm_num; exact hsum
  let t : H →L[ℂ] H := s0 * star s1; let m : H →L[ℂ] H := s1 * star s0
  have ht_int : IsIntertwiner ρ ρ t :=
    (hw.isIntertwiner_cuntzDirectSum (fun _ ↦ StarAlgHom.id ℂ (H →L[ℂ] H)) 0).mul
      (hw.isIntertwiner_cuntzDirectSum (fun _ ↦ StarAlgHom.id ℂ (H →L[ℂ] H)) 1).star_mem
  refine ⟨R, Rbar, t, ⟨hR_int, hRb_int, hconj1, hconj2⟩,
    hRnorm.trans (congrArg (fun r : ℝ ↦ (r : ℂ) • (1 : H →L[ℂ] H)) (by norm_num)),
    hRbnorm.trans (congrArg (fun r : ℝ ↦ (r : ℂ) • (1 : H →L[ℂ] H)) (by norm_num)),
    ht_int, fun hbal ↦ ?_⟩
  have hm := hbal m
  change ((5 : ℝ) : ℂ) • standardLeftInverse ρ R (by norm_num : (0 : ℝ) < 5) (m * t) =
    ((5 : ℝ) : ℂ) • standardLeftInverse ρ R (by norm_num : (0 : ℝ) < 5) (t * m) at hm
  simp only [standardLeftInverse_apply, smul_smul] at hm
  rw [mul_inv_cancel₀ (by norm_num : ((5 : ℝ) : ℂ) ≠ 0), one_smul, one_smul] at hm
  have hval (x : H →L[ℂ] H) :
      star R * ρ x * R = star s0 * x * s0 + (4 : ℂ) • (star s1 * x * s1) := by
    have h1 := mul_add (star R) (s0 * x * star s0) (s1 * x * star s1)
    calc star R * ρ x * R
      _ = (star R * s0) * x * (star s0 * R) + (star R * s1) * x * (star s1 * R) := by
          rw [hρ_eq x, h1, add_mul]; simp only [mul_assoc]
      _ = star s0 * x * s0 + (4 : ℂ) • (star s1 * x * s1) := by
          rw [hRS0, hRS1, hR0, hR1]
          simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]; norm_num
  have hmt : m * t = s1 * star s1 := by
    rw [show m * t = s1 * (star s0 * s0) * star s1 by simp only [m, t, mul_assoc], h00, mul_one]
  have htm : t * m = s0 * star s0 := by
    rw [show t * m = s0 * (star s1 * s1) * star s0 by simp only [m, t, mul_assoc], h11, mul_one]
  have hlhs : star R * ρ (m * t) * R = (4 : ℂ) • 1 := by
    rw [hval, hmt]; simp only [← mul_assoc, h01, zero_mul, h11, one_mul, zero_add]
  have hrhs : star R * ρ (t * m) * R = 1 := by
    rw [hval, htm]; simp only [← mul_assoc, h00, one_mul, h10, zero_mul, smul_zero, add_zero]
  rw [hlhs, hrhs] at hm
  have h0 := congrArg (fun u : H ↦ u 0) (DFunLike.congr_fun hm (lp.single 2 0 (1 : ℂ)))
  simp only [smul_apply, one_apply_eq_self] at h0
  change ((4 : ℂ) • (lp.single 2 (0 : ℕ) (1 : ℂ) : H)) 0 = (lp.single 2 (0 : ℕ) (1 : ℂ) : H) 0 at h0
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply_self] at h0
  norm_num at h0

end SharpnessCounterexamples

end LeftInverseBalance

end StarAlgHom
