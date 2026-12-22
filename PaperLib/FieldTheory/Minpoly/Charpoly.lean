module

public import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.FieldTheory.Relrank
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

import TauCeti.FieldTheory.RatFunc.PowerTower
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.RingTheory.PowerBasis
/-!
# Left-Multiplication Characteristic Polynomials, Minimal-Polynomial Powers, and Relative Invariants

Let `R → S → L` be a tower of rings with `R` and `S` commutative, where `S` is finite free over `R`
and `L` is equipped with a finite `S`-basis. In the tower basis of `L` over `R`, left multiplication
by `algebraMap S L s` (`s : S`) acts by identical diagonal blocks equal to the left-multiplication
matrix of `s` on `S` over `R`, so its characteristic polynomial over `R` equals the characteristic
polynomial of `s` on `S` raised to the `S`-rank of `L`.

Specializing to the simple intermediate field `S = K⟮α⟯` inside an arbitrary finite-dimensional
field extension `L / K` — with no separability hypothesis — identifies the characteristic polynomial
of `Algebra.lmul K L α` with `minpoly K α ^ Module.finrank K⟮α⟯ L`. From this Characteristic-Power
Law we deduce divisibility of `[L : K]` by `(minpoly K α).natDegree`, ambient intermediate-field
restriction formulas (`IntermediateField.charpoly_lmul_coe` and
`IntermediateField.charpoly_lmul_aeval_gen`), root-set and root-multiset identities, separability
and irreducibility criteria for `(Algebra.lmul K L α).charpoly`, the four-way primitivity
equivalence (`IntermediateField.adjoin_simple_eq_top_tfae`), and relative norm and trace formulas
in terms of the constant and subleading coefficients of `minpoly K α`. Concrete `[Nontrivial]`
witnesses over `GaloisField 2 2 / ZMod 2` and the characteristic-`2` purely inseparable tower
`RatFunc (ZMod 2) / (ZMod 2)⟮X ^ 4⟯` exhibit both primitive and non-primitive regimes, including
inseparable characteristic-polynomial powers with vanishing trace.

## Main declarations

* `Matrix.charmatrix_blockDiagonal`, `Matrix.charmatrix_blockDiagonal'`,
  `Matrix.charpoly_blockDiagonal`: characteristic matrices and characteristic polynomials of
  block-diagonal matrices factor over the diagonal blocks (`Matrix.charpoly_blockDiagonal'` is
  provided upstream by `TauCeti.LinearAlgebra.Matrix.Charpoly.Block`).
* `Algebra.smulTower'_leftMulMatrix_algebraMap`,
  `Algebra.charpoly_leftMulMatrix_smulTower`, `Algebra.charpoly_leftMulMatrix_smulTower'`,
  `Algebra.charpoly_lmul_algebraMap_of_basis`, `Algebra.charpoly_lmul_algebraMap`: left
  multiplication by `algebraMap S L s` in a tower basis `bS.smulTower bL` (or `bS.smulTower' bL`)
  and the power law `(Algebra.lmul R L (algebraMap S L s)).charpoly =
  (Algebra.lmul R S s).charpoly ^ Module.finrank S L`.
* `Algebra.charpoly_lmul_eq_minpoly_pow`, `minpoly.natDegree_mul_finrank_adjoin`,
  `minpoly.natDegree_dvd_finrank`, `IntermediateField.finrank_adjoin_simple_coe`,
  `IntermediateField.charpoly_lmul_coe`, `IntermediateField.charpoly_lmul_aeval_gen`: for any
  finite field extension `L / K` and `α : L`,
  `(Algebra.lmul K L α).charpoly = minpoly K α ^ Module.finrank K⟮α⟯ L` and
  `(minpoly K α).natDegree * Module.finrank K⟮α⟯ L = Module.finrank K L`, together with ambient
  restriction to finite-dimensional intermediate fields `E : IntermediateField K L`.
* `Algebra.rootSet_charpoly_lmul`, `Algebra.aroots_charpoly_lmul`,
  `Algebra.card_aroots_charpoly_lmul`, `Algebra.separable_charpoly_lmul_iff`,
  `Algebra.irreducible_charpoly_lmul_iff`: root-set invariance, root-multiset multiplicity scaling
  by `[L : K⟮α⟯]`, and characterizations of when `(Algebra.lmul K L α).charpoly` is separable or
  irreducible.
* `Algebra.charpoly_lmul_eq_minpoly_iff`,
  `Algebra.charpoly_lmul_eq_minpoly_iff_adjoin_singleton_eq_top`,
  `Algebra.charpoly_lmul_eq_minpoly_iff_natDegree_eq`,
  `IntermediateField.adjoin_simple_eq_top_tfae`: four-way equivalence characterizing primitive
  elements `K⟮α⟯ = ⊤` via `Algebra.adjoin K {α} = ⊤`,
  `(minpoly K α).natDegree = Module.finrank K L`, and
  `(Algebra.lmul K L α).charpoly = minpoly K α` (for the algebra-generation degree criterion, see
  `TauCeti.Algebra.adjoin_singleton_eq_top_iff_minpoly_natDegree_eq`).
* `IntermediateField.AdjoinSimple.norm_gen_eq_coeff_zero_minpoly`,
  `IntermediateField.AdjoinSimple.norm_gen_eq_ite`,
  `Algebra.norm_eq_neg_one_pow_mul_coeff_zero_pow`,
  `Algebra.norm_eq_sign_mul_minpoly_coeff_zero_pow`,
  `Algebra.trace_eq_neg_finrank_adjoin_mul_coeff_minpoly`,
  `Algebra.trace_eq_zero_of_charP_dvd_finrank_adjoin`: relative norm and trace formulas in terms of
  the coefficients of `minpoly K α` and vanishing of `Algebra.trace K L α` when `char(K)` divides
  `[L : K⟮α⟯]`.
* `Algebra.charpoly_lmul_galoisField_two_witness`,
  `Algebra.charpoly_lmul_ratFunc_inseparable_witness`: concrete `[Nontrivial]` witnesses for
  separable primitive/non-primitive elements in `GaloisField 2 2 / ZMod 2` and an inseparable
  degree-`2` intermediate element in `RatFunc (ZMod 2) / (ZMod 2)⟮X ^ 4⟯` with
  `charpoly = minpoly ^ 2` and `trace = 0`.

## References

* Mohamed Ayad, Omar Kihel, *The paradox of the infinity*, arXiv:2106.01311 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Polynomial IntermediateField

/-! ### Characteristic Polynomials of Block-Diagonal Matrices -/

namespace Matrix

section BlockDiagonal

/-- The characteristic matrix of a homogeneous block-diagonal matrix `Matrix.blockDiagonal M` is
the block-diagonal matrix of the characteristic matrices of the blocks `M i`. -/
@[simp]
theorem charmatrix_blockDiagonal {m o R : Type*} [DecidableEq m] [Fintype m] [DecidableEq o]
    [Fintype o] [CommRing R] (M : o → Matrix m m R) :
    (Matrix.blockDiagonal M).charmatrix = Matrix.blockDiagonal fun i ↦ (M i).charmatrix := by
  refine Matrix.ext fun ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ ↦ ?_
  by_cases hij : i₁ = i₂
  · subst hij
    by_cases hjj : j₁ = j₂
    · subst hjj
      simp
    · have hne : (j₁, i₁) ≠ (j₂, i₁) := fun h ↦ hjj (Prod.mk.inj h).1
      simp [hne, hjj]
  · have hne : (j₁, i₁) ≠ (j₂, i₂) := fun h ↦ hij (Prod.mk.inj h).2
    rw [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.blockDiagonal_apply_ne _ _ _ hij,
      Matrix.blockDiagonal_apply_ne _ _ _ hij, map_zero, neg_zero]

/-- The characteristic polynomial of a homogeneous block-diagonal matrix `Matrix.blockDiagonal M`
is the product of the characteristic polynomials of its diagonal blocks `M i`. -/
@[simp]
theorem charpoly_blockDiagonal {m o R : Type*} [DecidableEq m] [Fintype m] [DecidableEq o]
    [Fintype o] [CommRing R] (M : o → Matrix m m R) :
    (Matrix.blockDiagonal M).charpoly = ∏ i, (M i).charpoly := by
  rw [Matrix.charpoly, charmatrix_blockDiagonal, Matrix.det_blockDiagonal]
  rfl

/-- The characteristic matrix of a dependent block-diagonal matrix `Matrix.blockDiagonal' M` is
the dependent block-diagonal matrix of the characteristic matrices of the blocks `M i`. -/
@[simp]
theorem charmatrix_blockDiagonal' {o R : Type*} {m : o → Type*} [Fintype o] [DecidableEq o]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] [CommRing R]
    (M : ∀ i, Matrix (m i) (m i) R) :
    (Matrix.blockDiagonal' M).charmatrix = Matrix.blockDiagonal' fun i ↦ (M i).charmatrix := by
  refine Matrix.ext fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ ?_
  by_cases hij : i₁ = i₂
  · subst hij
    by_cases hjj : j₁ = j₂
    · subst hjj
      simp
    · have hne : (⟨i₁, j₁⟩ : Σ i, m i) ≠ ⟨i₁, j₂⟩ :=
        fun h ↦ hjj (eq_of_heq (Sigma.mk.inj h).2)
      simp [hne, hjj]
  · have hne : (⟨i₁, j₁⟩ : Σ i, m i) ≠ ⟨i₂, j₂⟩ := fun h ↦ hij (Sigma.mk.inj h).1
    rw [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.blockDiagonal'_apply_ne _ _ _ hij,
      Matrix.blockDiagonal'_apply_ne _ _ _ hij, map_zero, neg_zero]

end BlockDiagonal

end Matrix

/-! ### Left-Multiplication Matrices and Characteristic Polynomials in Finite Free Towers -/

namespace Algebra

section TowerSemiring

variable {R S L : Type*} [CommSemiring R] [CommSemiring S] [Semiring L]
  [Algebra R S] [Algebra S L] [Algebra R L] [IsScalarTower R S L]

/-- In the transposed tower basis `bS.smulTower' bL` indexed by `κ × ι`, left multiplication by
`algebraMap S L s` is obtained by reindexing along `Equiv.prodComm ι κ` the block-diagonal matrix
with constant diagonal block `leftMulMatrix bS s`. Compare
`Algebra.smulTower_leftMulMatrix_algebraMap` for `bS.smulTower bL`. -/
theorem smulTower'_leftMulMatrix_algebraMap {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (bS : Module.Basis ι R S) (bL : Module.Basis κ S L) (s : S) :
    leftMulMatrix (bS.smulTower' bL) (algebraMap S L s) =
      Matrix.reindex (Equiv.prodComm ι κ) (Equiv.prodComm ι κ)
        (Matrix.blockDiagonal fun _ : κ ↦ leftMulMatrix bS s) := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
  simp only [Matrix.reindex_apply, Equiv.prodComm_symm, Matrix.submatrix_apply,
    Equiv.prodComm_apply, ← smulTower_leftMulMatrix_algebraMap bS bL s]
  simp only [leftMulMatrix_apply, LinearMap.toMatrix_apply, Prod.swap_prod_mk,
    Module.Basis.smulTower'_apply, Module.Basis.smulTower'_repr_mk,
    Module.Basis.smulTower_apply, Module.Basis.smulTower_repr_mk]

end TowerSemiring

section TowerRing

variable {R S L : Type*} [CommRing R] [CommRing S] [Ring L]
  [Algebra R S] [Algebra S L] [Algebra R L] [IsScalarTower R S L]

/-- In a scalar tower `R → S → L` with finite `R`-basis `bS` of `S` and finite `S`-basis `bL` of
`L` indexed by `κ`, the characteristic polynomial of `leftMulMatrix (bS.smulTower bL)` at
`algebraMap S L s` equals `(leftMulMatrix bS s).charpoly ^ Fintype.card κ`. -/
theorem charpoly_leftMulMatrix_smulTower {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (bS : Module.Basis ι R S) (bL : Module.Basis κ S L) (s : S) :
    (leftMulMatrix (bS.smulTower bL) (algebraMap S L s)).charpoly =
      (leftMulMatrix bS s).charpoly ^ Fintype.card κ := by
  rw [smulTower_leftMulMatrix_algebraMap, Matrix.charpoly_blockDiagonal, Finset.prod_const,
    Finset.card_univ]

/-- Transposed-index companion to `Algebra.charpoly_leftMulMatrix_smulTower` for the tower basis
`bS.smulTower' bL`. -/
theorem charpoly_leftMulMatrix_smulTower' {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (bS : Module.Basis ι R S) (bL : Module.Basis κ S L) (s : S) :
    (leftMulMatrix (bS.smulTower' bL) (algebraMap S L s)).charpoly =
      (leftMulMatrix bS s).charpoly ^ Fintype.card κ := by
  rw [smulTower'_leftMulMatrix_algebraMap, Matrix.charpoly_reindex,
    Matrix.charpoly_blockDiagonal, Finset.prod_const, Finset.card_univ]

/-- In a scalar tower `R → S → L` where `S` and `L` are finite and free over `R`, any finite
`S`-basis `bL : Module.Basis κ S L` exhibits the characteristic polynomial of left multiplication
by `algebraMap S L s` on `L` over `R` as the `Fintype.card κ`-th power of the characteristic
polynomial of left multiplication by `s` on `S` over `R`. -/
theorem charpoly_lmul_algebraMap_of_basis {κ : Type*} [Fintype κ]
    [Module.Free R S] [Module.Finite R S] [Module.Free R L] [Module.Finite R L]
    (bL : Module.Basis κ S L) (s : S) :
    (Algebra.lmul R L (algebraMap S L s)).charpoly =
      (Algebra.lmul R S s).charpoly ^ Fintype.card κ := by
  classical
  let bS := Module.Free.chooseBasis R S
  rw [← LinearMap.charpoly_toMatrix _ (bS.smulTower bL), ← leftMulMatrix_apply,
    charpoly_leftMulMatrix_smulTower, leftMulMatrix_apply, LinearMap.charpoly_toMatrix]

/-- In a finite free scalar tower `R → S → L` where `S` satisfies `StrongRankCondition`, left
multiplication by `algebraMap S L s` on `L` over `R` has characteristic polynomial equal to the
`Module.finrank S L`-th power of the characteristic polynomial of left multiplication by `s` on `S`
over `R`. -/
theorem charpoly_lmul_algebraMap [StrongRankCondition S]
    [Module.Free R S] [Module.Finite R S] [Module.Free S L] [Module.Finite S L]
    [Module.Free R L] [Module.Finite R L] (s : S) :
    (Algebra.lmul R L (algebraMap S L s)).charpoly =
      (Algebra.lmul R S s).charpoly ^ Module.finrank S L := by
  rw [charpoly_lmul_algebraMap_of_basis (Module.Free.chooseBasis S L),
    Module.finrank_eq_card_chooseBasisIndex]

end TowerRing

end Algebra

/-! ### Minimal-Polynomial Power Identity, Root Sets, and Separability/Irreducibility Criteria -/

section FieldExtensionCharpoly

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

section AmbientIntermediateField

/-- For any finite-dimensional intermediate field `E` of `L / K` and any `y : E`, the relative
degree `Module.finrank K⟮y⟯ E` inside `E` agrees with `K⟮(y : L)⟯.relfinrank E` in `L`. -/
theorem IntermediateField.finrank_adjoin_simple_coe (E : IntermediateField K L)
    [FiniteDimensional K E] (y : E) :
    Module.finrank K⟮y⟯ E = K⟮(y : L)⟯.relfinrank E := by
  have hy : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  have hcoe : (algebraMap E L y : L) = (y : L) := rfl
  have hyL : IsIntegral K (y : L) := hcoe ▸ hy.map E.val
  have hmin : minpoly K y = minpoly K (y : L) := by
    rw [← hcoe, minpoly.algebraMap_eq (algebraMap E L).injective]
  have hle : K⟮(y : L)⟯ ≤ E := adjoin_simple_le_iff.mpr y.property
  have h1 : Module.finrank K K⟮y⟯ * Module.finrank K⟮y⟯ E = Module.finrank K E :=
    Module.finrank_mul_finrank K K⟮y⟯ E
  have h2 : Module.finrank K K⟮(y : L)⟯ * K⟮(y : L)⟯.relfinrank E = Module.finrank K E := by
    rw [← relfinrank_bot_left K⟮(y : L)⟯, ← relfinrank_bot_left E]
    exact relfinrank_mul_relfinrank bot_le hle
  rw [adjoin.finrank hy, hmin] at h1
  rw [adjoin.finrank hyL] at h2
  exact Nat.eq_of_mul_eq_mul_left (minpoly.natDegree_pos hyL) (h1.trans h2.symm)

end AmbientIntermediateField

section FiniteExtensionCharpoly

variable [FiniteDimensional K L]

namespace Algebra

/-- **Minimal-polynomial power law for characteristic polynomials.** In any finite-dimensional
field extension `L / K` (with no separability assumption) and for any `α : L`, the characteristic
polynomial of left multiplication by `α` on `L` over `K` equals `minpoly K α` raised to the
relative degree `Module.finrank K⟮α⟯ L`. -/
theorem charpoly_lmul_eq_minpoly_pow (α : L) :
    (Algebra.lmul K L α).charpoly = minpoly K α ^ Module.finrank K⟮α⟯ L := by
  have hα : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  let pb := adjoin.powerBasis hα
  have hgen : algebraMap K⟮α⟯ L pb.gen = α := by
    rw [adjoin.powerBasis_gen hα, AdjoinSimple.algebraMap_gen]
  have hmin : minpoly K pb.gen = minpoly K α := by
    rw [adjoin.powerBasis_gen hα, minpoly_gen]
  calc
    (Algebra.lmul K L α).charpoly
      = (Algebra.lmul K L (algebraMap K⟮α⟯ L pb.gen)).charpoly := by rw [hgen]
    _ = (Algebra.lmul K K⟮α⟯ pb.gen).charpoly ^ Module.finrank K⟮α⟯ L :=
        charpoly_lmul_algebraMap pb.gen
    _ = minpoly K α ^ Module.finrank K⟮α⟯ L := by rw [pb.charpoly_lmul_gen, hmin]

end Algebra

namespace minpoly

/-- For any element `α` of a finite-dimensional field extension `L / K`, the product of the degree
of `minpoly K α` and the relative degree `[L : K⟮α⟯]` equals `[L : K]`. -/
theorem natDegree_mul_finrank_adjoin (α : L) :
    (minpoly K α).natDegree * Module.finrank K⟮α⟯ L = Module.finrank K L := by
  rw [← adjoin.finrank (Algebra.IsIntegral.isIntegral α), Module.finrank_mul_finrank]

/-- For any element `α` of a finite-dimensional field extension `L / K`, the degree of
`minpoly K α` divides `Module.finrank K L`. -/
theorem natDegree_dvd_finrank (α : L) :
    (minpoly K α).natDegree ∣ Module.finrank K L :=
  ⟨Module.finrank K⟮α⟯ L, (natDegree_mul_finrank_adjoin α).symm⟩

end minpoly

namespace Algebra

/-- For any finite-dimensional field extension `L / K`, any `α : L`, and any commutative domain `E`
over `K`, the root set of `(Algebra.lmul K L α).charpoly` in `E` coincides with the root set of
`minpoly K α` in `E`. -/
theorem rootSet_charpoly_lmul (E : Type*) [CommRing E] [IsDomain E] [Algebra K E] (α : L) :
    ((Algebra.lmul K L α).charpoly).rootSet E = (minpoly K α).rootSet E := by
  have hpos : 0 < Module.finrank K⟮α⟯ L := Module.finrank_pos
  have h0 : minpoly K α ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral α)
  have hpow0 : minpoly K α ^ Module.finrank K⟮α⟯ L ≠ 0 := pow_ne_zero _ h0
  rw [charpoly_lmul_eq_minpoly_pow]
  ext x
  simp only [mem_rootSet_of_ne hpow0, mem_rootSet_of_ne h0, map_pow, pow_eq_zero_iff hpos.ne']

/-- For any finite-dimensional field extension `L / K`, any `α : L`, and any commutative domain `E`
over `K`, the root multiset of `(Algebra.lmul K L α).charpoly` in `E` is `Module.finrank K⟮α⟯ L`
times the root multiset of `minpoly K α` in `E` (valid unconditionally, and counting all `[L : K]`
roots with multiplicity whenever `(minpoly K α).map (algebraMap K E)` splits). -/
theorem aroots_charpoly_lmul (E : Type*) [CommRing E] [IsDomain E] [Algebra K E] (α : L) :
    ((Algebra.lmul K L α).charpoly).aroots E =
      Module.finrank K⟮α⟯ L • (minpoly K α).aroots E := by
  rw [charpoly_lmul_eq_minpoly_pow, aroots_pow]

/-- When `(minpoly K α).map (algebraMap K E)` splits in a commutative domain `E` over `K`, the root
multiset of `(Algebra.lmul K L α).charpoly` in `E` has cardinality `Module.finrank K L`. -/
theorem card_aroots_charpoly_lmul {E : Type*} [CommRing E] [IsDomain E] [Algebra K E] {α : L}
    (hsplit : ((minpoly K α).map (algebraMap K E)).Splits) :
    ((Algebra.lmul K L α).charpoly.aroots E).card = Module.finrank K L := by
  have hα : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have := (algebraMap K E).domain_nontrivial
  rw [aroots_charpoly_lmul, Multiset.card_nsmul, aroots_def, hsplit.natDegree_eq_card_roots.symm,
    (minpoly.monic hα).natDegree_map, mul_comm, minpoly.natDegree_mul_finrank_adjoin]

/-- In a finite-dimensional field extension `L / K`, the characteristic polynomial of left
multiplication by `α : L` is separable if and only if `α` is separable over `K` and generates
`L / K` (`K⟮α⟯ = ⊤`). -/
theorem separable_charpoly_lmul_iff (α : L) :
    ((Algebra.lmul K L α).charpoly).Separable ↔ IsSeparable K α ∧ K⟮α⟯ = ⊤ := by
  have hα : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have hpos : 0 < Module.finrank K⟮α⟯ L := Module.finrank_pos
  have hnu : ¬ IsUnit (minpoly K α) := (minpoly.irreducible hα).not_isUnit
  rw [charpoly_lmul_eq_minpoly_pow]
  refine ⟨fun hsep ↦ ?_, fun ⟨hsep, htop⟩ ↦ ?_⟩
  · obtain ⟨hmsep, hm1⟩ := hsep.of_pow hnu hpos.ne'
    exact ⟨hmsep, IntermediateField.finrank_eq_one_iff_eq_top.mp hm1⟩
  · have hm1 : Module.finrank K⟮α⟯ L = 1 :=
      IntermediateField.finrank_eq_one_iff_eq_top.mpr htop
    rw [hm1, pow_one]
    exact hsep

/-- In a finite-dimensional field extension `L / K`, the characteristic polynomial of left
multiplication by `α : L` is irreducible in `K[X]` if and only if `α` generates `L / K`
(`K⟮α⟯ = ⊤`). -/
theorem irreducible_charpoly_lmul_iff (α : L) :
    Irreducible (Algebra.lmul K L α).charpoly ↔ K⟮α⟯ = ⊤ := by
  have hα : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  rw [charpoly_lmul_eq_minpoly_pow]
  refine ⟨fun hirr ↦ ?_, fun htop ↦ ?_⟩
  · have hm1 : Module.finrank K⟮α⟯ L = 1 := by
      by_contra hne
      exact not_irreducible_pow hne hirr
    exact IntermediateField.finrank_eq_one_iff_eq_top.mp hm1
  · have hm1 : Module.finrank K⟮α⟯ L = 1 :=
      IntermediateField.finrank_eq_one_iff_eq_top.mpr htop
    simpa [hm1] using minpoly.irreducible hα

end Algebra

end FiniteExtensionCharpoly

section IntermediateFieldRestriction

/-- In any field extension `L / K` (not assumed finite-dimensional) and any finite-dimensional
intermediate field `E : IntermediateField K L`, left multiplication on `E` over `K` by `y : E` has
characteristic polynomial `minpoly K (y : L) ^ (K⟮(y : L)⟯.relfinrank E)`. -/
theorem IntermediateField.charpoly_lmul_coe (E : IntermediateField K L) [FiniteDimensional K E]
    (y : E) :
    (Algebra.lmul K E y).charpoly = minpoly K (y : L) ^ (K⟮(y : L)⟯.relfinrank E) := by
  have hmin : minpoly K y = minpoly K (y : L) := by
    simpa only [IntermediateField.algebraMap_apply] using
      (minpoly.algebraMap_eq (algebraMap E L).injective y).symm
  rw [Algebra.charpoly_lmul_eq_minpoly_pow, hmin,
    IntermediateField.finrank_adjoin_simple_coe]

/-- For an element `α : L` with `K⟮α⟯` finite-dimensional over `K` (e.g. via
`adjoin.finiteDimensional hα`) and any polynomial `P : K[X]`, left multiplication on `K⟮α⟯` by
`aeval (AdjoinSimple.gen K α) P` has characteristic polynomial
`minpoly K (aeval α P) ^ (K⟮aeval α P⟯.relfinrank K⟮α⟯)`. -/
theorem IntermediateField.charpoly_lmul_aeval_gen (α : L) [FiniteDimensional K K⟮α⟯] (P : K[X]) :
    (Algebra.lmul K K⟮α⟯ (aeval (AdjoinSimple.gen K α) P)).charpoly =
      minpoly K (aeval α P) ^ (K⟮aeval α P⟯.relfinrank K⟮α⟯) := by
  have haeval : ((aeval (AdjoinSimple.gen K α) P : K⟮α⟯) : L) = aeval α P := by
    change K⟮α⟯.val (aeval (AdjoinSimple.gen K α) P) = aeval α P
    rw [← aeval_algHom_apply, coe_val, AdjoinSimple.coe_gen]
  rw [IntermediateField.charpoly_lmul_coe, haeval]

end IntermediateFieldRestriction

end FieldExtensionCharpoly

/-! ### Primitivity Equivalence and Relative Norm–Trace Coefficient Formulas -/

section PrimitivityAndInvariants

namespace IntermediateField

section GeneralExtension

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- For an element `x : L` integral over a base field `K`, the norm of the canonical generator
`AdjoinSimple.gen K x` of `K⟮x⟯` down to `K` equals
`(-1) ^ (minpoly K x).natDegree * (minpoly K x).coeff 0`. For non-integral `x`, see
`IntermediateField.AdjoinSimple.norm_gen_eq_one` and
`IntermediateField.AdjoinSimple.norm_gen_eq_ite`. -/
theorem AdjoinSimple.norm_gen_eq_coeff_zero_minpoly {x : L} (hx : IsIntegral K x) :
    Algebra.norm K (AdjoinSimple.gen K x) =
      (-1) ^ (minpoly K x).natDegree * (minpoly K x).coeff 0 := by
  let pb := adjoin.powerBasis hx
  have hgen : pb.gen = AdjoinSimple.gen K x := adjoin.powerBasis_gen hx
  have hdim : pb.dim = (minpoly K x).natDegree := adjoin.powerBasis_dim hx
  rw [← hgen, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hgen, hdim, minpoly_gen]

variable (K) in
/-- Totalized characterization of `Algebra.norm K (AdjoinSimple.gen K x)` for arbitrary `x : L` in
any field extension `L / K`, combining the integral formula
`(-1) ^ (minpoly K x).natDegree * (minpoly K x).coeff 0` with the transcendental boundary value `1`
(`IntermediateField.AdjoinSimple.norm_gen_eq_one`). -/
theorem AdjoinSimple.norm_gen_eq_ite [DecidablePred (IsIntegral K (A := L))] (x : L) :
    Algebra.norm K (AdjoinSimple.gen K x) =
      if IsIntegral K x then (-1) ^ (minpoly K x).natDegree * (minpoly K x).coeff 0 else 1 := by
  split_ifs with hx
  · exact AdjoinSimple.norm_gen_eq_coeff_zero_minpoly hx
  · exact AdjoinSimple.norm_gen_eq_one hx

end GeneralExtension

end IntermediateField

section FiniteExtension

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

namespace Algebra

/-- In a finite-dimensional field extension `L / K`, the characteristic polynomial of left
multiplication by `α : L` equals `minpoly K α` if and only if `K⟮α⟯ = ⊤`. -/
theorem charpoly_lmul_eq_minpoly_iff (α : L) :
    (Algebra.lmul K L α).charpoly = minpoly K α ↔ K⟮α⟯ = ⊤ := by
  have hα : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have hd : 0 < (minpoly K α).natDegree := minpoly.natDegree_pos hα
  rw [charpoly_lmul_eq_minpoly_pow, ← IntermediateField.finrank_eq_one_iff_eq_top]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, pow_one]⟩
  have hdeg := congrArg Polynomial.natDegree h
  rw [(minpoly.monic hα).natDegree_pow] at hdeg
  nlinarith

/-- In a finite-dimensional field extension `L / K`, `(Algebra.lmul K L α).charpoly = minpoly K α`
holds if and only if `Algebra.adjoin K ({α} : Set L) = ⊤`. -/
theorem charpoly_lmul_eq_minpoly_iff_adjoin_singleton_eq_top (α : L) :
    (Algebra.lmul K L α).charpoly = minpoly K α ↔ Algebra.adjoin K ({α} : Set L) = ⊤ := by
  rw [charpoly_lmul_eq_minpoly_iff, IntermediateField.adjoin_eq_top_iff]

/-- In a finite-dimensional field extension `L / K`, `(Algebra.lmul K L α).charpoly = minpoly K α`
holds if and only if `(minpoly K α).natDegree = Module.finrank K L`. -/
theorem charpoly_lmul_eq_minpoly_iff_natDegree_eq (α : L) :
    (Algebra.lmul K L α).charpoly = minpoly K α ↔
      (minpoly K α).natDegree = Module.finrank K L := by
  rw [charpoly_lmul_eq_minpoly_iff, Field.primitive_element_iff_minpoly_natDegree_eq]

end Algebra

namespace IntermediateField

/-- **Primitivity equivalence in finite field extensions.** For any finite-dimensional field
extension `L / K` and any `α : L`, the following four conditions are equivalent:
1. `K⟮α⟯ = ⊤` (`α` is a primitive element of `L / K`);
2. `Algebra.adjoin K ({α} : Set L) = ⊤` (the generated `K`-subalgebra `K[α]` equals `L`);
3. `(minpoly K α).natDegree = Module.finrank K L`;
4. `(Algebra.lmul K L α).charpoly = minpoly K α`. -/
theorem adjoin_simple_eq_top_tfae (α : L) :
    List.TFAE
      [K⟮α⟯ = ⊤,
       Algebra.adjoin K ({α} : Set L) = ⊤,
       (minpoly K α).natDegree = Module.finrank K L,
       (Algebra.lmul K L α).charpoly = minpoly K α] := by
  tfae_have 1 ↔ 2 := IntermediateField.adjoin_eq_top_iff
  tfae_have 1 ↔ 3 := Field.primitive_element_iff_minpoly_natDegree_eq K α
  tfae_have 4 ↔ 1 := Algebra.charpoly_lmul_eq_minpoly_iff α
  tfae_finish

end IntermediateField

namespace Algebra

/-- In any finite-dimensional field extension `L / K` and for any `α : L`, the field norm
`Algebra.norm K α` equals `((-1) ^ (minpoly K α).natDegree * (minpoly K α).coeff 0)` raised to the
relative degree `Module.finrank K⟮α⟯ L`. -/
theorem norm_eq_neg_one_pow_mul_coeff_zero_pow (α : L) :
    Algebra.norm K α =
      ((-1) ^ (minpoly K α).natDegree * (minpoly K α).coeff 0) ^ Module.finrank K⟮α⟯ L := by
  rw [Algebra.norm_eq_norm_adjoin K α,
    IntermediateField.AdjoinSimple.norm_gen_eq_coeff_zero_minpoly
      (Algebra.IsIntegral.isIntegral α)]

/-- In any finite-dimensional field extension `L / K` and for any `α : L`, the field norm
`Algebra.norm K α` equals
`(-1) ^ Module.finrank K L * (minpoly K α).coeff 0 ^ Module.finrank K⟮α⟯ L`. -/
theorem norm_eq_sign_mul_minpoly_coeff_zero_pow (α : L) :
    Algebra.norm K α =
      (-1) ^ Module.finrank K L * (minpoly K α).coeff 0 ^ Module.finrank K⟮α⟯ L := by
  rw [norm_eq_neg_one_pow_mul_coeff_zero_pow, mul_pow, ← pow_mul,
    minpoly.natDegree_mul_finrank_adjoin]

/-- Explicit subleading-coefficient form of `trace_eq_finrank_mul_minpoly_nextCoeff`: in any
finite-dimensional field extension `L / K` and for any `α : L`, `Algebra.trace K L α` equals
`-((Module.finrank K⟮α⟯ L : K) * (minpoly K α).coeff ((minpoly K α).natDegree - 1))`. Note that
`0 < (minpoly K α).natDegree` holds unconditionally via `minpoly.natDegree_pos`, so the subtraction
`(minpoly K α).natDegree - 1` never clamps at zero. -/
theorem trace_eq_neg_finrank_adjoin_mul_coeff_minpoly (α : L) :
    Algebra.trace K L α =
      -((Module.finrank K⟮α⟯ L : K) * (minpoly K α).coeff ((minpoly K α).natDegree - 1)) := by
  have hd : (minpoly K α).natDegree ≠ 0 :=
    (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)).ne'
  rw [trace_eq_finrank_mul_minpoly_nextCoeff, nextCoeff_of_natDegree_pos (Nat.pos_of_ne_zero hd),
    mul_neg]

/-- Over a field `K` of characteristic `p`, if `p` divides the relative degree
`Module.finrank K⟮α⟯ L` in a finite-dimensional extension `L / K`, then
`Algebra.trace K L α = 0`. -/
theorem trace_eq_zero_of_charP_dvd_finrank_adjoin (p : ℕ) [CharP K p] (α : L)
    (hp : p ∣ Module.finrank K⟮α⟯ L) :
    Algebra.trace K L α = 0 := by
  rw [trace_eq_finrank_mul_minpoly_nextCoeff, (CharP.cast_eq_zero_iff K p _).mpr hp, zero_mul]

end Algebra

end FiniteExtension

end PrimitivityAndInvariants

/-! ### Concrete Separable and Purely Inseparable Witnesses -/

namespace Algebra

section Witnesses

/-- Concrete `[Nontrivial]` separable witness on `GaloisField 2 2` over `ZMod 2`:
1. there exists a primitive element `α : GaloisField 2 2` with `(ZMod 2)⟮α⟯ = ⊤`,
   `(Algebra.lmul (ZMod 2) (GaloisField 2 2) α).charpoly = minpoly (ZMod 2) α`, and separable
   irreducible characteristic polynomial;
2. the element `(1 : GaloisField 2 2)` generates the proper subfield `(ZMod 2)⟮1⟯ < ⊤` of index
   `2`, so `(Algebra.lmul (ZMod 2) (GaloisField 2 2) 1).charpoly = (X - 1) ^ 2` is neither
   irreducible nor separable and has vanishing trace. -/
theorem charpoly_lmul_galoisField_two_witness :
    Nontrivial (ZMod 2) ∧
      Nontrivial (GaloisField 2 2) ∧
      Module.finrank (ZMod 2) (GaloisField 2 2) = 2 ∧
      (∃ α : GaloisField 2 2,
        (ZMod 2)⟮α⟯ = ⊤ ∧
          (Algebra.lmul (ZMod 2) (GaloisField 2 2) α).charpoly = minpoly (ZMod 2) α ∧
          ((Algebra.lmul (ZMod 2) (GaloisField 2 2) α).charpoly).Separable ∧
          Irreducible (Algebra.lmul (ZMod 2) (GaloisField 2 2) α).charpoly) ∧
      (ZMod 2)⟮(1 : GaloisField 2 2)⟯ < ⊤ ∧
      Module.finrank (ZMod 2)⟮(1 : GaloisField 2 2)⟯ (GaloisField 2 2) = 2 ∧
      (Algebra.lmul (ZMod 2) (GaloisField 2 2) (1 : GaloisField 2 2)).charpoly =
        minpoly (ZMod 2) (1 : GaloisField 2 2) ^ 2 ∧
      ¬ Irreducible (Algebra.lmul (ZMod 2) (GaloisField 2 2) (1 : GaloisField 2 2)).charpoly ∧
      ¬ ((Algebra.lmul (ZMod 2) (GaloisField 2 2) (1 : GaloisField 2 2)).charpoly).Separable ∧
      Algebra.trace (ZMod 2) (GaloisField 2 2) (1 : GaloisField 2 2) = 0 := by
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 (by norm_num)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (ZMod 2) (GaloisField 2 2)
  have hα_sep : IsSeparable (ZMod 2) α := Algebra.IsSeparable.isSeparable (ZMod 2) α
  have h1_bot : (ZMod 2)⟮(1 : GaloisField 2 2)⟯ = ⊥ := by
    rw [adjoin_simple_eq_bot_iff]
    exact one_mem ⊥
  have h1_fin : Module.finrank (ZMod 2)⟮(1 : GaloisField 2 2)⟯ (GaloisField 2 2) = 2 := by
    rw [h1_bot, IntermediateField.finrank_bot', hfin]
  have h1_lt : (ZMod 2)⟮(1 : GaloisField 2 2)⟯ < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have h1_eq : Module.finrank (ZMod 2)⟮(1 : GaloisField 2 2)⟯ (GaloisField 2 2) = 1 :=
      IntermediateField.finrank_eq_one_iff_eq_top.mpr htop
    omega
  refine ⟨inferInstance, inferInstance, hfin,
    ⟨α, hα, (charpoly_lmul_eq_minpoly_iff α).mpr hα,
      (separable_charpoly_lmul_iff α).mpr ⟨hα_sep, hα⟩,
      (irreducible_charpoly_lmul_iff α).mpr hα⟩,
    h1_lt, h1_fin, ?_, ?_, ?_, ?_⟩
  · rw [charpoly_lmul_eq_minpoly_pow, h1_fin]
  · rw [irreducible_charpoly_lmul_iff]
    exact h1_lt.ne
  · rw [separable_charpoly_lmul_iff]
    exact fun h ↦ h1_lt.ne h.2
  · exact trace_eq_zero_of_charP_dvd_finrank_adjoin 2 1 ⟨1, by omega⟩

/-- Concrete `[Nontrivial]` characteristic-`2` purely inseparable witness on
`L = RatFunc (ZMod 2)` over `K = (ZMod 2)⟮X ^ 4⟯`: the extension has degree `[L : K] = 4`, and the
purely inseparable intermediate element `α = X ^ 2 : L` satisfies `minpoly K α = X ^ 2 - C (X ^ 4)`
(not separable over `K`), `1 < [K⟮α⟯ : K] = 2`, `[L : K⟮α⟯] = 2` (`K⟮α⟯ < ⊤`),
`(Algebra.lmul K L α).charpoly = minpoly K α ^ 2`, and `Algebra.trace K L α = 0`. -/
theorem charpoly_lmul_ratFunc_inseparable_witness :
    let L := RatFunc (ZMod 2)
    let K : IntermediateField (ZMod 2) L := (ZMod 2)⟮(RatFunc.X : L) ^ 4⟯
    have : FiniteDimensional K L :=
      Module.finite_of_finrank_pos (by rw [TauCeti.RatFunc.finrank_adjoin_X_pow]; norm_num)
    let α : L := (RatFunc.X : L) ^ 2
    Nontrivial K ∧
      Nontrivial L ∧
      CharP K 2 ∧
      Module.finrank K L = 4 ∧
      (minpoly K α).natDegree = 2 ∧
      Module.finrank K⟮α⟯ L = 2 ∧
      K⟮α⟯ < ⊤ ∧
      ¬ IsSeparable K α ∧
      minpoly K α = X ^ 2 - C (AdjoinSimple.gen (ZMod 2) ((RatFunc.X : L) ^ 4)) ∧
      (Algebra.lmul K L α).charpoly = minpoly K α ^ 2 ∧
      ¬ Irreducible (Algebra.lmul K L α).charpoly ∧
      Algebra.trace K L α = 0 := by
  intro L K hfd α
  have hchar : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  have hfinKL : Module.finrank K L = 4 := TauCeti.RatFunc.finrank_adjoin_X_pow (ZMod 2) 4
  have hKα_eq : (K⟮α⟯).restrictScalars (ZMod 2) = (ZMod 2)⟮(RatFunc.X : L) ^ 2⟯ := by
    rw [IntermediateField.restrictScalars_adjoin_eq_sup, sup_eq_right,
      IntermediateField.adjoin_simple_le_iff]
    change (RatFunc.X : L) ^ 4 ∈ (ZMod 2)⟮(RatFunc.X : L) ^ 2⟯
    rw [show (RatFunc.X : L) ^ 4 = ((RatFunc.X : L) ^ 2) ^ 2 by ring]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self _ _) 2
  have hfinKαL : Module.finrank K⟮α⟯ L = 2 := by
    change Module.finrank ((K⟮α⟯).restrictScalars (ZMod 2)) L = 2
    rw [hKα_eq]
    exact TauCeti.RatFunc.finrank_adjoin_X_pow (ZMod 2) 2
  have hdeg : (minpoly K α).natDegree = 2 := by
    have hmul := minpoly.natDegree_mul_finrank_adjoin (K := K) α
    rw [hfinKαL, hfinKL] at hmul
    omega
  have hlt : K⟮α⟯ < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have h1 : Module.finrank K⟮α⟯ L = 1 :=
      IntermediateField.finrank_eq_one_iff_eq_top.mpr htop
    omega
  set P : K[X] := X ^ 2 - C (AdjoinSimple.gen (ZMod 2) ((RatFunc.X : L) ^ 4))
  have hP_monic : P.Monic := monic_X_pow_sub_C _ (by norm_num)
  have hP_deg : P.natDegree = 2 := natDegree_X_pow_sub_C (n := 2) _
  have hP_aeval : aeval α P = 0 := by
    simp only [P, map_sub, map_pow, aeval_X, aeval_C, IntermediateField.algebraMap_apply,
      AdjoinSimple.coe_gen]
    dsimp [α]
    ring
  have hmin : minpoly K α = P :=
    (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral α))
      hP_monic (minpoly.dvd K α hP_aeval) (by omega)).symm
  have hnsep : ¬ IsSeparable K α := by
    have hderiv : (minpoly K α).derivative = 0 := by
      rw [hmin]
      simp only [P, derivative_sub, derivative_X_pow, derivative_C, sub_zero, Nat.cast_ofNat]
      rw [show (2 : K) = 0 from CharP.cast_eq_zero K 2, map_zero, zero_mul]
    intro hsep
    have hcop : IsCoprime (minpoly K α) (minpoly K α).derivative := hsep
    rw [hderiv, isCoprime_zero_right] at hcop
    exact (minpoly.irreducible (Algebra.IsIntegral.isIntegral α)).not_isUnit hcop
  refine ⟨inferInstance, inferInstance, hchar, hfinKL, hdeg, hfinKαL, hlt, hnsep, hmin, ?_, ?_, ?_⟩
  · rw [charpoly_lmul_eq_minpoly_pow, hfinKαL]
  · rw [irreducible_charpoly_lmul_iff]
    exact hlt.ne
  · exact trace_eq_zero_of_charP_dvd_finrank_adjoin 2 α ⟨1, by omega⟩

end Witnesses

end Algebra

end
