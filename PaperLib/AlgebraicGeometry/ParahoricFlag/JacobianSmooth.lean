module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.FiniteBezout
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.Extension.Presentation.Submersive
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.KrullDimension.Localization
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.Smooth.Jacobian
import TauCeti.RingTheory.Smooth.Regular

/-!
# Jacobian Minors, Local Regularity, and Finite Counting Primitives

This module provides the algebraic and combinatorial infrastructure used by `BertiniCount`,
`FiniteBertini`, and `SchubertModel`:

1. **Jacobian minors and regularity**: defines `jacobianMinor`, `IsSmoothAtPoint`, and the
   complementary coordinate embedding `compEmb`/`extendEmb`, proves Laplace expansion along the
   added hypersurface (`jacobianMinor_snoc_extendEmb`), degree bounds for minors, gradient
   congruence stability, and local regularity at any prime omitting a Jacobian minor
   (`isRegularLocalRing_of_jacobianMinor_notMem`) via `PreSubmersivePresentation.naive` and
   `TauCeti.IsRegularRing.of_smooth`.
2. **Dehomogenization equivalence and characteristic-`p` differentiation**: establishes the linear
   equivalence `dehomogenizeEquivDegreeLE` between degree-`d` homogeneous polynomials and affine
   polynomials of total degree `≤ d`, and `pderiv` vanishing rules for `p`-th powers.
3. **Finite additive fiber counting, pure-`ℕ` asymptotics, and Krull dimension drop**: uniform
   fiber bounds for `AddMonoidHom`s from finite groups, geometric sum bounds, polynomial-vs-
   exponential domination in `ℕ`, finite union bounds (`card_biUnion_mul_le`), and principal
   quotient Krull dimension drop (`ringKrullDim_quotient_span_le_of_notMem_posDim`).
-/

public section

namespace AlgebraicGeometry.Parahoric

open MvPolynomial

universe u

variable {k : Type u} [Field k]

/-! ### 1. Jacobian Minors, Smoothness, and Local Regularity -/

section JacobianMinor

/-- The `c × c` Jacobian determinant of `fs : Fin c → k[Y₀, …, Y_{M-1}]` with respect to the
columns indexed by `col : Fin c ↪ Fin M`. -/
noncomputable def jacobianMinor {M c : ℕ} (fs : Fin c → MvPolynomial (Fin M) k)
    (col : Fin c ↪ Fin M) : MvPolynomial (Fin M) k :=
  (Matrix.of fun i j => pderiv (col i) (fs j)).det

theorem jacobianMinor_def {M c : ℕ} (fs : Fin c → MvPolynomial (Fin M) k)
    (col : Fin c ↪ Fin M) :
    jacobianMinor fs col = (Matrix.of fun i j => pderiv (col i) (fs j)).det :=
  (rfl)

@[simp]
theorem jacobianMinor_zero {M : ℕ} (fs : Fin 0 → MvPolynomial (Fin M) k)
    (col : Fin 0 ↪ Fin M) :
    jacobianMinor fs col = 1 := by
  simp [jacobianMinor]

@[simp]
theorem jacobianMinor_one {M : ℕ} (fs : Fin 1 → MvPolynomial (Fin M) k)
    (col : Fin 1 ↪ Fin M) :
    jacobianMinor fs col = pderiv (col 0) (fs 0) := by
  simp [jacobianMinor]

/-- Smoothness of the complete intersection cut out by `fs` at an ideal `m`: some `c × c` Jacobian
minor of `fs` lies outside `m`. -/
def IsSmoothAtPoint {M c : ℕ} (fs : Fin c → MvPolynomial (Fin M) k)
    (m : Ideal (MvPolynomial (Fin M) k)) : Prop :=
  ∃ col : Fin c ↪ Fin M, jacobianMinor fs col ∉ m

theorem isSmoothAtPoint_iff {M c : ℕ} (fs : Fin c → MvPolynomial (Fin M) k)
    (m : Ideal (MvPolynomial (Fin M) k)) :
    IsSmoothAtPoint fs m ↔ ∃ col : Fin c ↪ Fin M, jacobianMinor fs col ∉ m :=
  Iff.rfl

@[simp]
theorem isSmoothAtPoint_zero_iff {M : ℕ} (fs : Fin 0 → MvPolynomial (Fin M) k)
    (m : Ideal (MvPolynomial (Fin M) k)) :
    IsSmoothAtPoint fs m ↔ (1 : MvPolynomial (Fin M) k) ∉ m := by
  constructor
  · rintro ⟨col, hcol⟩; simpa using hcol
  · intro h1; exact ⟨⟨Fin.elim0, fun a => Fin.elim0 a⟩, by simpa using h1⟩

/-- If some `c × c` Jacobian minor of `fs` does not lie in the pullback of a prime ideal `q` of
`k[Y₀, …, Y_{M-1}] ⧸ (fs)`, then `(k[Y] ⧸ (fs))_q` is a regular local ring. -/
theorem isRegularLocalRing_of_jacobianMinor_notMem {M c : ℕ}
    (fs : Fin c → MvPolynomial (Fin M) k)
    (q : Ideal (MvPolynomial (Fin M) k ⧸ Ideal.span (Set.range fs))) [q.IsPrime]
    (col : Fin c ↪ Fin M)
    (hnot : jacobianMinor fs col ∉ q.comap (Ideal.Quotient.mk (Ideal.span (Set.range fs)))) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  let I := Ideal.span (Set.range fs)
  let S := MvPolynomial (Fin M) k ⧸ I
  let P := Algebra.PreSubmersivePresentation.naive (R := k) (v := fs) col col.injective
  have hjac_eq : P.jacobian = Ideal.Quotient.mk I (jacobianMinor fs col) := by
    rw [P.jacobian_eq_jacobiMatrix_det]
    have hmat : P.jacobiMatrix = Matrix.of fun i j => pderiv (col i) (fs j) :=
      Matrix.ext fun i j =>
        Algebra.PreSubmersivePresentation.jacobiMatrix_naive
          (R := k) (v := fs) col col.injective _ _ i j
    rw [hmat]
    change algebraMap P.Ring S (jacobianMinor fs col) = Ideal.Quotient.mk I (jacobianMinor fs col)
    rw [P.algebraMap_eq]
    have haeval : aeval P.val = Ideal.Quotient.mkₐ k I := by
      ext j
      simp only [aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      rfl
    exact AlgHom.congr_fun haeval (jacobianMinor fs col)
  have hjac_notMem : P.jacobian ∉ q := by
    rw [hjac_eq]
    exact hnot
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension P.dimension k
      (Localization.Away P.jacobian) :=
    P.isStandardSmoothOfRelativeDimension_localizationAway (Localization.Away P.jacobian)
  have _ : Algebra.IsStandardSmooth k (Localization.Away P.jacobian) := hstd.isStandardSmooth
  have _ : IsRegularRing (Localization.Away P.jacobian) := TauCeti.IsRegularRing.of_smooth (R := k)
  have hdisj : Disjoint (Submonoid.powers P.jacobian : Set S) (q : Set S) := by
    rwa [Ideal.disjoint_powers_iff_notMem_of_isPrime]
  let q' : Ideal (Localization.Away P.jacobian) :=
    q.map (algebraMap S (Localization.Away P.jacobian))
  have _ : q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ _ q ‹_› hdisj
  have hunder : q'.under S = q := IsLocalization.under_map_of_isPrime_disjoint _ _ ‹_› hdisj
  have _ : IsRegularLocalRing (Localization.AtPrime q') :=
    IsRegularRing.isRegularLocalRing_localization q'
  have _ : IsLocalization.AtPrime (Localization.AtPrime q') q := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (M := Submonoid.powers P.jacobian) (Localization.AtPrime q') q'
    exact hunder.symm
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q')
      (Localization.AtPrime q)).toRingEquiv

/-- Scaling the last column of a Jacobian minor modulo an ideal `m` scales the determinant by the
same factor modulo `m`. -/
theorem jacobianMinor_snoc_sub_mul_mem {M c : ℕ}
    (fs : Fin c → MvPolynomial (Fin M) k)
    (g₁ g₂ u : MvPolynomial (Fin M) k) (m : Ideal (MvPolynomial (Fin M) k))
    (hgrad : ∀ j : Fin M, pderiv j g₁ - u * pderiv j g₂ ∈ m)
    (col : Fin (c + 1) ↪ Fin M) :
    jacobianMinor (Fin.snoc fs g₁) col - u * jacobianMinor (Fin.snoc fs g₂) col ∈ m := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, sub_eq_zero]
  let π := Ideal.Quotient.mk m
  have hmat : ∀ (gs : Fin (c + 1) → MvPolynomial (Fin M) k),
      π (jacobianMinor gs col) =
        (Matrix.of fun i j => π (pderiv (col i) (gs j))).det := fun gs => by
    change π (Matrix.of fun i j => pderiv (col i) (gs j)).det = _
    rw [RingHom.map_det]
    rfl
  let fs₁ : Fin (c + 1) → MvPolynomial (Fin M) k :=
    Fin.snoc (α := fun _ => MvPolynomial (Fin M) k) fs g₁
  let fs₂ : Fin (c + 1) → MvPolynomial (Fin M) k :=
    Fin.snoc (α := fun _ => MvPolynomial (Fin M) k) fs g₂
  rw [hmat fs₁, hmat fs₂]
  let A₂ : Matrix (Fin (c + 1)) (Fin (c + 1)) (MvPolynomial (Fin M) k ⧸ m) :=
    Matrix.of fun i j => π (pderiv (col i) (fs₂ j))
  have hA₁ : (Matrix.of fun i j => π (pderiv (col i) (fs₁ j))) =
      A₂.updateCol (Fin.last c) (π u • fun i => A₂ i (Fin.last c)) := by
    ext i j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [Matrix.of_apply, Matrix.updateCol_self, Pi.smul_apply, smul_eq_mul,
        fs₁, fs₂, Fin.snoc_last, A₂]
      have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hgrad (col i))
      rw [map_sub, map_mul, sub_eq_zero] at h0
      exact h0
    · simp only [Matrix.of_apply, Matrix.updateCol_ne (Fin.castSucc_ne_last j'),
        fs₁, fs₂, Fin.snoc_castSucc, A₂]
  rw [hA₁, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]

/-- Gradient congruence modulo a prime ideal `m` by a non-member factor `u ∉ m` preserves
smoothness. -/
theorem isSmoothAtPoint_snoc_of_pderiv_congr {M c : ℕ}
    (fs : Fin c → MvPolynomial (Fin M) k)
    (g₁ g₂ u : MvPolynomial (Fin M) k) (m : Ideal (MvPolynomial (Fin M) k)) [hm : m.IsPrime]
    (hu : u ∉ m)
    (hgrad : ∀ j : Fin M, pderiv j g₁ - u * pderiv j g₂ ∈ m)
    (hsmooth : IsSmoothAtPoint (Fin.snoc fs g₂) m) :
    IsSmoothAtPoint (Fin.snoc fs g₁) m := by
  obtain ⟨col, hcol⟩ := hsmooth
  refine ⟨col, fun hmem => ?_⟩
  have hsub := jacobianMinor_snoc_sub_mul_mem fs g₁ g₂ u m hgrad col
  have hmul : u * jacobianMinor (Fin.snoc fs g₂) col ∈ m := by
    simpa using m.sub_mem hmem hsub
  exact (hm.mul_notMem hu hcol) hmul

/-- An embedding of `Fin (M - c)` onto the complement of `Set.range col` in `Fin M`. -/
noncomputable def compEmb {M c : ℕ} (col : Fin c ↪ Fin M) : Fin (M - c) ↪ Fin M := by
  classical
  have hcard : Fintype.card {j : Fin M // j ∉ Set.range col} = M - c := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Set.card_range_of_injective col.injective,
      Fintype.card_fin]
  exact (Fintype.equivFinOfCardEq hcard).symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem compEmb_notMem_range {M c : ℕ} (col : Fin c ↪ Fin M) (s : Fin (M - c)) :
    compEmb col s ∉ Set.range col := by
  classical
  have hcard : Fintype.card {j : Fin M // j ∉ Set.range col} = M - c := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Set.card_range_of_injective col.injective,
      Fintype.card_fin]
  exact ((Fintype.equivFinOfCardEq hcard).symm s).property

theorem compEmb_ne {M c : ℕ} (col : Fin c ↪ Fin M) (s : Fin (M - c)) (a : Fin c) :
    compEmb col s ≠ col a :=
  fun h => compEmb_notMem_range col s ⟨a, h.symm⟩

/-- Extending a column embedding `col : Fin c ↪ Fin M` by appending the `s`-th complementary
coordinate `compEmb col s`. -/
noncomputable def extendEmb {M c : ℕ} (col : Fin c ↪ Fin M) (s : Fin (M - c)) :
    Fin (c + 1) ↪ Fin M where
  toFun := Fin.snoc (α := fun _ => Fin M) col (compEmb col s)
  inj' := by
    intro i j hij
    revert hij
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases (fun _ => rfl) (fun j' hij => ?_) j
      rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
      exact absurd hij (compEmb_ne col s j')
    · refine Fin.lastCases (fun hij => ?_) (fun j' hij => ?_) j
      · rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
        exact absurd hij.symm (compEmb_ne col s i')
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
        exact congrArg Fin.castSucc (col.injective hij)

@[simp]
theorem extendEmb_castSucc {M c : ℕ} (col : Fin c ↪ Fin M) (s : Fin (M - c)) (i : Fin c) :
    extendEmb col s i.castSucc = col i :=
  Fin.snoc_castSucc (α := fun _ => Fin M) (compEmb col s) col i

@[simp]
theorem extendEmb_last {M c : ℕ} (col : Fin c ↪ Fin M) (s : Fin (M - c)) :
    extendEmb col s (Fin.last c) = compEmb col s :=
  Fin.snoc_last (α := fun _ => Fin M) (compEmb col s) col

/-- Cofactor polynomial multiplying `pderiv (col a) g` in the Laplace expansion of
`jacobianMinor (Fin.snoc fs g) (extendEmb col s)`. -/
noncomputable def transverseCoeff {M c : ℕ} (fs : Fin c → MvPolynomial (Fin M) k)
    (col : Fin c ↪ Fin M) (s : Fin (M - c)) (a : Fin c) : MvPolynomial (Fin M) k :=
  (-1 : MvPolynomial (Fin M) k) ^ ((a : ℕ) + c) *
    (Matrix.of fun (i j : Fin c) =>
      pderiv (extendEmb col s (a.castSucc.succAbove i)) (fs j)).det

/-- Laplace expansion along the last column of the extended Jacobian minor. -/
theorem jacobianMinor_snoc_extendEmb {M c : ℕ} (fs : Fin c → MvPolynomial (Fin M) k)
    (g : MvPolynomial (Fin M) k) (col : Fin c ↪ Fin M) (s : Fin (M - c)) :
    jacobianMinor (Fin.snoc fs g) (extendEmb col s) =
      pderiv (compEmb col s) g * jacobianMinor fs col +
        ∑ a : Fin c, pderiv (col a) g * transverseCoeff fs col s a := by
  let fsg : Fin (c + 1) → MvPolynomial (Fin M) k :=
    Fin.snoc (α := fun _ => MvPolynomial (Fin M) k) fs g
  let A : Matrix (Fin (c + 1)) (Fin (c + 1)) (MvPolynomial (Fin M) k) :=
    Matrix.of fun i j => pderiv (extendEmb col s i) (fsg j)
  change A.det = _
  rw [Matrix.det_succ_column A (Fin.last c), Fin.sum_univ_castSucc, add_comm]
  congr 1
  · simp only [A, fsg, Fin.val_last, Matrix.of_apply, extendEmb_last, Fin.snoc_last,
      Fin.succAbove_last]
    have hsign : (-1 : MvPolynomial (Fin M) k) ^ (c + c) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [hsign, one_mul]
    congr 1
    refine congrArg Matrix.det ?_
    ext i j
    simp [Matrix.submatrix_apply, extendEmb_castSucc]
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp only [A, fsg, Fin.val_castSucc, Fin.val_last, Matrix.of_apply, extendEmb_castSucc,
      Fin.snoc_last, Fin.succAbove_last, transverseCoeff]
    have hsub : (A.submatrix a.castSucc.succAbove Fin.castSucc) =
        Matrix.of fun (i j : Fin c) =>
          pderiv (extendEmb col s (a.castSucc.succAbove i)) (fs j) := by
      ext i j
      simp [A, fsg, Matrix.submatrix_apply]
    change (-1) ^ ((a : ℕ) + c) * pderiv (col a) g *
        (A.submatrix a.castSucc.succAbove Fin.castSucc).det = _
    rw [hsub]
    ring

/-- Partial differentiation does not increase total degree. -/
theorem totalDegree_pderiv_le {M : ℕ} (j : Fin M) (f : MvPolynomial (Fin M) k) :
    (pderiv j f).totalDegree ≤ f.totalDegree :=
  (MvPolynomial.totalDegree_pderiv_le j f).trans (Nat.sub_le _ _)

/-- Total-degree bound for the determinant of a polynomial matrix. -/
theorem totalDegree_det_le {M n : ℕ}
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin M) k))
    (B : Fin n → ℕ) (hB : ∀ i j, (A i j).totalDegree ≤ B j) :
    A.det.totalDegree ≤ ∑ j : Fin n, B j := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
  rw [Units.smul_def, zsmul_eq_mul]
  refine (totalDegree_mul _ _).trans ?_
  have hsign : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin M) k).totalDegree = 0 := by
    rw [← map_intCast (C : k →+* MvPolynomial (Fin M) k), totalDegree_C]
  rw [hsign, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  exact Finset.sum_le_sum fun j _ => hB (σ j) j

/-- Total-degree bound for `jacobianMinor (Fin.snoc fs g) col`. -/
theorem totalDegree_jacobianMinor_snoc_le {M c : ℕ}
    (fs : Fin c → MvPolynomial (Fin M) k) (g : MvPolynomial (Fin M) k)
    (col : Fin (c + 1) ↪ Fin M) :
    (jacobianMinor (Fin.snoc fs g) col).totalDegree ≤
      (∑ j : Fin c, (fs j).totalDegree) + g.totalDegree := by
  let A : Matrix (Fin (c + 1)) (Fin (c + 1)) (MvPolynomial (Fin M) k) :=
    Matrix.of fun i j => pderiv (col i) (Fin.snoc (α := fun _ => MvPolynomial (Fin M) k) fs g j)
  let B : Fin (c + 1) → ℕ :=
    Fin.snoc (α := fun _ => ℕ) (fun j => (fs j).totalDegree) g.totalDegree
  have hB : ∀ i j, (A i j).totalDegree ≤ B j := fun i j => by
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · change (pderiv (col i) (Fin.snoc (α := fun _ => MvPolynomial (Fin M) k) fs g
        (Fin.last c))).totalDegree ≤ B (Fin.last c)
      rw [Fin.snoc_last, show B (Fin.last c) = g.totalDegree from Fin.snoc_last _ _]
      exact (MvPolynomial.totalDegree_pderiv_le (col i) g).trans (Nat.sub_le _ _)
    · change (pderiv (col i) (Fin.snoc (α := fun _ => MvPolynomial (Fin M) k) fs g
        j'.castSucc)).totalDegree ≤ B j'.castSucc
      rw [Fin.snoc_castSucc, show B j'.castSucc = (fs j').totalDegree from Fin.snoc_castSucc _ _ _]
      exact (MvPolynomial.totalDegree_pderiv_le (col i) (fs j')).trans (Nat.sub_le _ _)
  have h := totalDegree_det_le A B hB
  have hsum : ∑ j : Fin (c + 1), B j = (∑ j : Fin c, (fs j).totalDegree) + g.totalDegree := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => Fin.snoc_castSucc _ _ _
    · exact Fin.snoc_last _ _
  exact hsum ▸ h

end JacobianMinor

/-! ### 2. Dehomogenization Equivalence and Characteristic-`p` Calculus -/

section DehomogAndCharP

/-- Linear equivalence between degree-`d` homogeneous polynomials in `M + 1` variables and affine
polynomials of total degree `≤ d` in `M` variables, induced by dehomogenization at coordinate `r`.
-/
noncomputable def dehomogenizeEquivDegreeLE (M : ℕ) (r : Fin (M + 1)) (d : ℕ) :
    homogeneousSubmodule (Fin (M + 1)) k d ≃ₗ[k] restrictTotalDegree (Fin M) k d := by
  let f : homogeneousSubmodule (Fin (M + 1)) k d →ₗ[k] restrictTotalDegree (Fin M) k d :=
    ((TauCeti.dehomogenize (R := k) r).toLinearMap.domRestrict _).codRestrict _ fun p =>
      (mem_restrictTotalDegree (Fin M) d _).mpr
        ((TauCeti.totalDegree_dehomogenize_le r p.val).trans p.property.totalDegree_le)
  have hbij : Function.Bijective f := by
    constructor
    · intro p q h
      apply Subtype.ext
      exact TauCeti.dehomogenize_injOn r d p.property q.property (congrArg Subtype.val h)
    · rintro ⟨g, hg⟩
      obtain ⟨p, hp, hdehom⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq r
        ((mem_restrictTotalDegree (Fin M) d g).mp hg)
      exact ⟨⟨p, hp⟩, Subtype.ext hdehom⟩
  exact LinearEquiv.ofBijective f hbij

@[simp]
theorem dehomogenizeEquivDegreeLE_apply {M : ℕ} (r : Fin (M + 1)) (d : ℕ)
    (p : homogeneousSubmodule (Fin (M + 1)) k d) :
    (dehomogenizeEquivDegreeLE (k := k) M r d p).val = TauCeti.dehomogenize r p.val :=
  (rfl)

private theorem pderiv_pow_char {M p : ℕ} [CharP k p] (j : Fin M) (f : MvPolynomial (Fin M) k) :
    pderiv j (f ^ p) = 0 := by
  rw [pderiv_pow, CharP.cast_eq_zero (MvPolynomial (Fin M) k) p, zero_mul, zero_mul]

private theorem pderiv_pow_mul_char {M p : ℕ} [CharP k p] (j : Fin M)
    (f : MvPolynomial (Fin M) k) (m : ℕ) :
    pderiv j (f ^ (p * m)) = 0 := by
  rw [pow_mul', pderiv_pow_char]

private theorem pderiv_pow_char_mul {M p : ℕ} [CharP k p] (j : Fin M)
    (f g : MvPolynomial (Fin M) k) :
    pderiv j (f ^ p * g) = f ^ p * pderiv j g := by
  rw [Derivation.leibniz, pderiv_pow_char, smul_zero, add_zero, smul_eq_mul]

theorem pderiv_pow_char_mul_X {M p : ℕ} [CharP k p] (j i : Fin M) (f : MvPolynomial (Fin M) k) :
    pderiv j (f ^ p * X i) = if j = i then f ^ p else 0 := by
  rw [pderiv_pow_char_mul, pderiv_X, Pi.single_apply]
  by_cases h : j = i
  · simp [h]
  · simp [h, Ne.symm h]

end DehomogAndCharP

/-! ### 3. Finite Additive Group Fiber Counting, Asymptotics, and Dimension Drop -/

section CountingLemmas

/-- Exact fiber-size identity for a surjective additive group homomorphism between finite groups.
-/
theorem card_fiber_mul_card_of_surjective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) (hsurj : Function.Surjective φ) (c : B) :
    Nat.card {a : A // φ a = c} * Nat.card B = Nat.card A := by
  obtain ⟨a₀, ha₀⟩ := hsurj c
  let eFib : {a : A // φ a = c} ≃ φ.ker :=
    { toFun := fun ⟨a, ha⟩ => ⟨a - a₀, by simp [map_sub, ha, ha₀]⟩
      invFun := fun ⟨x, hx⟩ => ⟨x + a₀, by
        have hx0 : φ x = 0 := hx
        simp [map_add, hx0, ha₀]⟩
      left_inv := fun ⟨a, _⟩ => Subtype.ext (sub_add_cancel a a₀)
      right_inv := fun ⟨x, _⟩ => Subtype.ext (add_sub_cancel_right x a₀) }
  have eQuot : (A ⧸ φ.ker) ≃+ B := QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj
  rw [Nat.card_congr eFib, ← Nat.card_congr eQuot.toEquiv]
  exact AddSubgroup.card_mul_index φ.ker

/-- Fiber-size bound for any additive homomorphism from a finite group into an arbitrary group. -/
theorem card_fiber_mul_card_range_le {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Finite A] (φ : A →+ B) (c : B) :
    Nat.card {a : A // φ a = c} * Nat.card φ.range ≤ Nat.card A := by
  have _ : Finite φ.range := Set.finite_coe_iff.mpr (Set.finite_range φ)
  by_cases hc : c ∈ φ.range
  · let e : {a : A // φ a = c} ≃ {a : A // φ.rangeRestrict a = ⟨c, hc⟩} :=
      { toFun := fun ⟨a, ha⟩ => ⟨a, Subtype.ext ha⟩
        invFun := fun ⟨a, ha⟩ => ⟨a, congrArg Subtype.val ha⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e]
    exact (card_fiber_mul_card_of_surjective φ.rangeRestrict
      φ.rangeRestrict_surjective ⟨c, hc⟩).le
  · have _ : IsEmpty {a : A // φ a = c} := ⟨fun ⟨a, ha⟩ => hc ⟨a, ha⟩⟩
    simp

/-- Geometric sum bound in `ℕ`: for `q ≥ 2` and `r₀ ≤ K`,
`∑ e ∈ Ioc r₀ K, q ^ (K - e) < q ^ (K - r₀)`. -/
theorem sum_pow_sub_lt {q : ℕ} (hq : 2 ≤ q) (r₀ K : ℕ) (h : r₀ ≤ K) :
    ∑ e ∈ Finset.Ioc r₀ K, q ^ (K - e) < q ^ (K - r₀) := by
  induction K, h using Nat.le_induction with
  | base =>
    simp
  | succ K hle ih =>
    have hsplit : Finset.Ioc r₀ (K + 1) = insert (K + 1) (Finset.Ioc r₀ K) := by
      ext e
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnotmem : K + 1 ∉ Finset.Ioc r₀ K := by simp
    rw [hsplit, Finset.sum_insert hnotmem, Nat.sub_self, pow_zero]
    have hsum : ∑ e ∈ Finset.Ioc r₀ K, q ^ (K + 1 - e) =
        q * ∑ e ∈ Finset.Ioc r₀ K, q ^ (K - e) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have heK : e ≤ K := (Finset.mem_Ioc.mp he).2
      have hsub : K + 1 - e = (K - e) + 1 := by omega
      rw [hsub, pow_succ']
    rw [hsum]
    have hsub0 : K + 1 - r₀ = (K - r₀) + 1 := by omega
    rw [hsub0, pow_succ']
    have h1 : 1 + q * ∑ e ∈ Finset.Ioc r₀ K, q ^ (K - e) ≤
        1 + q * (q ^ (K - r₀) - 1) := by
      refine Nat.add_le_add_left (Nat.mul_le_mul_left q ?_) 1
      omega
    have hpos : 1 ≤ q ^ (K - r₀) := Nat.one_le_pow _ _ (by omega)
    have hmul : q * (q ^ (K - r₀) - 1) + q = q * q ^ (K - r₀) := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hpos]
    omega

/-- Pure-`ℕ` polynomial-vs-exponential domination: `C * n ^ d < 2 ^ n` for all large `n`. -/
private theorem exists_mul_pow_lt_two_pow (d C : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C * n ^ d < 2 ^ n := by
  have hlin : ∀ m : ℕ, 3 ≤ m → 2 * m + 1 < 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [pow_succ']
      omega
  induction d generalizing C with
  | zero =>
    refine ⟨C + 1, fun n hn => ?_⟩
    have hlt : n < 2 ^ n := Nat.lt_two_pow_self
    simp only [pow_zero, mul_one]
    omega
  | succ d ih =>
    obtain ⟨N₀, hN₀⟩ := ih (C * 3 ^ d + 1)
    refine ⟨2 * max N₀ 3, fun n hn => ?_⟩
    let m := n / 2
    have hm_N₀ : N₀ ≤ m := by omega
    have hm_3 : 3 ≤ m := by omega
    have h2m_le : 2 * m ≤ n := by omega
    have hn_le_2m1 : n ≤ 2 * m + 1 := by omega
    have hn_lt_pow : n < 2 ^ m := lt_of_le_of_lt hn_le_2m1 (hlin m hm_3)
    have hn_le_3m : n ≤ 3 * m := by omega
    have hih := hN₀ m hm_N₀
    have h2pow : 2 ^ m * 2 ^ m ≤ 2 ^ n := by
      rw [← pow_add, ← two_mul]
      exact Nat.pow_le_pow_right (by decide) h2m_le
    calc C * n ^ (d + 1)
        = C * n ^ d * n := by ring
      _ ≤ C * (3 * m) ^ d * 2 ^ m := by
          refine Nat.mul_le_mul ?_ hn_lt_pow.le
          exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left hn_le_3m d)
      _ = C * 3 ^ d * m ^ d * 2 ^ m := by rw [mul_pow]; ring
      _ < (C * 3 ^ d + 1) * m ^ d * 2 ^ m := by
          have hm_pos : 0 < m ^ d := pow_pos (by omega) d
          have h2m_pos : 0 < 2 ^ m := pow_pos (by decide) m
          refine Nat.mul_lt_mul_of_pos_right ?_ h2m_pos
          refine Nat.mul_lt_mul_of_pos_right ?_ hm_pos
          omega
      _ < 2 ^ m * 2 ^ m := Nat.mul_lt_mul_of_pos_right hih (pow_pos (by decide) m)
      _ ≤ 2 ^ n := h2pow

/-- Pure-`ℕ` polynomial-vs-exponential domination with base `q ≥ 2` and affine argument. -/
theorem exists_poly_lt_pow {q : ℕ} (hq : 2 ≤ q) (C A B d : ℕ) :
    ∃ n : ℕ, C * (A * n + B) ^ d < q ^ n := by
  obtain ⟨N, hN⟩ := exists_mul_pow_lt_two_pow d (C * (A + 1) ^ d)
  let n := max N B
  refine ⟨n, ?_⟩
  have hBn : B ≤ n := le_max_right N B
  have hNn : N ≤ n := le_max_left N B
  have hlin : A * n + B ≤ (A + 1) * n := by nlinarith
  calc C * (A * n + B) ^ d
      ≤ C * ((A + 1) * n) ^ d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlin d)
    _ = C * (A + 1) ^ d * n ^ d := by rw [mul_pow]; ring
    _ < 2 ^ n := hN n hNn
    _ ≤ q ^ n := Nat.pow_le_pow_left hq n

/-- Cardinality bound for a finite union over a `Finset` of subsets. -/
theorem card_biUnion_mul_le {α ι : Type*} [Finite α] (s : Finset ι)
    (P : ι → α → Prop) (C N : ℕ)
    (h : ∀ i ∈ s, Nat.card {a : α // P i a} * N ≤ C) :
    Nat.card {a : α // ∃ i ∈ s, P i a} * N ≤ s.card * C := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]
  have hle : Fintype.card {a : α // ∃ i ∈ s, P i a} ≤
      ∑ i ∈ s, Fintype.card {a : α // P i a} := by
    rw [Fintype.card_subtype]
    calc (Finset.univ.filter fun a : α => ∃ i ∈ s, P i a).card
        = (s.biUnion fun i => Finset.univ.filter fun a : α => P i a).card := by
            congr 1; ext a; simp
      _ ≤ ∑ i ∈ s, (Finset.univ.filter fun a : α => P i a).card := Finset.card_biUnion_le
      _ = ∑ i ∈ s, Fintype.card {a : α // P i a} := by
            refine Finset.sum_congr rfl fun i _ => (Fintype.card_subtype _).symm
  calc Fintype.card {a : α // ∃ i ∈ s, P i a} * N
      ≤ (∑ i ∈ s, Fintype.card {a : α // P i a}) * N := Nat.mul_le_mul_right N hle
    _ = ∑ i ∈ s, Nat.card {a : α // P i a} * N := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [Nat.card_eq_fintype_card]
    _ ≤ ∑ _i ∈ s, C := Finset.sum_le_sum h
    _ = s.card * C := by simp

/-- Fubini-style cardinality bound over a product of finite types. -/
theorem card_prod_mul_le {α β : Type*} [Finite α] [Finite β]
    (P : α × β → Prop) (C N : ℕ)
    (h : ∀ a : α, Nat.card {b : β // P (a, b)} * N ≤ C * Nat.card β) :
    Nat.card {x : α × β // P x} * N ≤ C * Nat.card (α × β) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  let e : {x : α × β // P x} ≃ Σ a : α, {b : β // P (a, b)} :=
    { toFun := fun ⟨⟨a, b⟩, hab⟩ => ⟨a, ⟨b, hab⟩⟩
      invFun := fun ⟨a, ⟨b, hab⟩⟩ => ⟨(a, b), hab⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma, Finset.sum_mul]
  calc ∑ a : α, Fintype.card {b : β // P (a, b)} * N
      = ∑ a : α, Nat.card {b : β // P (a, b)} * N :=
          Finset.sum_congr rfl fun a _ => by rw [Nat.card_eq_fintype_card]
    _ ≤ ∑ _a : α, C * Nat.card β := Finset.sum_le_sum fun a _ => h a
    _ = C * Nat.card (α × β) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_prod]
          simp only [Nat.card_eq_fintype_card]
          ring

/-- If `x ∈ A` avoids every non-maximal minimal prime `Q` of `A` and `ringKrullDim A ≤ d + 1`,
then `ringKrullDim (A ⧸ Ideal.span {x}) ≤ d`. -/
theorem ringKrullDim_quotient_span_le_of_notMem_posDim {A : Type*} [CommRing A]
    {d : ℕ} (hdim : ringKrullDim A ≤ ((d + 1 : ℕ) : WithBot ℕ∞)) (x : A)
    (havoid : ∀ Q ∈ minimalPrimes A, ¬ Q.IsMaximal → x ∉ Q) :
    ringKrullDim (A ⧸ Ideal.span {x}) ≤ (d : WithBot ℕ∞) := by
  rw [ringKrullDim, Order.krullDim, iSup_le_iff]
  intro l
  by_cases hlen : l.length = 0
  · rw [hlen]
    exact_mod_cast Nat.zero_le d
  · have hpos : 0 < l.length := Nat.pos_of_ne_zero hlen
    let lift : PrimeSpectrum (A ⧸ Ideal.span {x}) → PrimeSpectrum A :=
      PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {x}))
    have hlift_mono : StrictMono lift :=
      (show Monotone lift from fun _ _ h => Ideal.comap_mono h).strictMono_of_injective
        (PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective)
    let P₀ : PrimeSpectrum A := lift (l 0)
    have hxP₀ : x ∈ P₀.asIdeal := by
      change Ideal.Quotient.mk (Ideal.span {x}) x ∈ (l 0).asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)]
      exact (l 0).asIdeal.zero_mem
    obtain ⟨Q, hQmin, hQP₀⟩ :=
      Ideal.exists_minimalPrimes_le (I := ⊥) (J := P₀.asIdeal) bot_le
    have hQ_notMax : ¬ Q.IsMaximal := by
      intro hmax
      have h1lt : 1 < l.length + 1 := Nat.succ_lt_succ hpos
      have hlt : lift (l 0) < lift (l ⟨1, h1lt⟩) :=
        hlift_mono (l.strictMono (show (0 : Fin (l.length + 1)) < ⟨1, h1lt⟩ from
          Fin.mk_lt_mk.mpr Nat.zero_lt_one))
      have hle1 : Q ≤ (lift (l ⟨1, h1lt⟩)).asIdeal :=
        hQP₀.trans hlt.le
      have heq1 := hmax.eq_of_le (lift (l ⟨1, h1lt⟩)).isPrime.ne_top hle1
      have heq0 := hmax.eq_of_le P₀.isPrime.ne_top hQP₀
      exact hlt.ne (PrimeSpectrum.ext (heq0.symm.trans heq1))
    have hx_notQ : x ∉ Q := havoid Q hQmin hQ_notMax
    have hQ_lt : (⟨Q, hQmin.1.1⟩ : PrimeSpectrum A) < P₀ :=
      lt_of_le_of_ne hQP₀ fun heq => hx_notQ (by
        have h : Q = P₀.asIdeal := congrArg PrimeSpectrum.asIdeal heq
        rwa [h])
    let l' : LTSeries (PrimeSpectrum A) :=
      (l.map lift hlift_mono).cons ⟨Q, hQmin.1.1⟩ hQ_lt
    have hl'_le : (l'.length : WithBot ℕ∞) ≤ ringKrullDim A :=
      le_iSup (fun s : LTSeries (PrimeSpectrum A) => (s.length : WithBot ℕ∞)) l'
    have hlen' : l'.length = l.length + 1 :=
      show 0 + l.length + 1 = l.length + 1 by omega
    have h1 : ((l.length + 1 : ℕ) : WithBot ℕ∞) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := by
      rw [← hlen']
      exact hl'_le.trans hdim
    have hnat : l.length + 1 ≤ d + 1 := by exact_mod_cast h1
    exact_mod_cast (show l.length ≤ d by omega)

end CountingLemmas

section LocalizationCounting

/-- Krull dimension of a localization of a quotient ring is at most the Krull dimension of
the quotient ring. -/
theorem ringKrullDim_localization_quot_le {M t : ℕ}
    (u : MvPolynomial (Fin M) k) (g : Fin t → MvPolynomial (Fin M) k) :
    ringKrullDim (Localization.Away u ⧸ Ideal.span (Set.range fun i : Fin t =>
        algebraMap (MvPolynomial (Fin M) k) (Localization.Away u) (g i))) ≤
      ringKrullDim (MvPolynomial (Fin M) k ⧸ Ideal.span (Set.range g)) := by
  have hmap : (Ideal.span (Set.range g)).map
      (algebraMap (MvPolynomial (Fin M) k) (Localization.Away u)) =
      Ideal.span (Set.range fun i : Fin t =>
        algebraMap (MvPolynomial (Fin M) k) (Localization.Away u) (g i)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [← hmap]
  exact TauCeti.ringKrullDim_quotient_map_algebraMap_le (.powers u) (Ideal.span (Set.range g))

/-- If a prime `Q` of `Localization.Away u ⧸ I` is not maximal, then the quotient of
`k[Y]` by its pullback prime `P_Q` is not finite-dimensional over `k`. -/
theorem not_finite_quotient_of_not_isMaximal_localization {M : ℕ}
    (u : MvPolynomial (Fin M) k) (I : Ideal (Localization.Away u))
    (Q : Ideal (Localization.Away u ⧸ I)) [hQp : Q.IsPrime] (hnotMax : ¬ Q.IsMaximal) :
    ¬ Module.Finite k (MvPolynomial (Fin M) k ⧸
        Q.comap ((Ideal.Quotient.mk I).comp (algebraMap (MvPolynomial (Fin M) k)
          (Localization.Away u)))) := by
  let R := MvPolynomial (Fin M) k
  let L := Localization.Away u
  let f : R →+* L ⧸ I := (Ideal.Quotient.mk I).comp (algebraMap R L)
  let P := Q.comap f
  have _ : P.IsPrime := Ideal.IsPrime.comap f
  intro hfin
  apply hnotMax
  have _ : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  have hfield_RP : IsField (R ⧸ P) :=
    { exists_pair_ne := ⟨0, 1, zero_ne_one⟩
      mul_comm := mul_comm
      mul_inv_cancel := fun {a} ha => by
        have hinj : Function.Injective (LinearMap.mulLeft k a) := fun x y h =>
          mul_left_cancel₀ ha h
        obtain ⟨b, hb⟩ := LinearMap.surjective_of_injective hinj 1
        exact ⟨b, hb⟩ }
  have hu_notP : u ∉ P := fun huP =>
    hQp.ne_top (Q.eq_top_of_isUnit_mem huP
      ((IsLocalization.Away.algebraMap_isUnit (S := L) u).map (Ideal.Quotient.mk I)))
  let ψ : R ⧸ P →+* (L ⧸ I) ⧸ Q :=
    Ideal.Quotient.lift P ((Ideal.Quotient.mk Q).comp f) fun _ hr =>
      Ideal.Quotient.eq_zero_iff_mem.mpr hr
  have hψ_surj : Function.Surjective ψ := by
    intro z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨⟨p, m⟩, rfl⟩ := IsLocalization.mk'_surjective (.powers u) y
    obtain ⟨n, hn⟩ := m.property
    have hspec : IsLocalization.mk' L p m * algebraMap R L (u ^ n) = algebraMap R L p := by
      change u ^ n = m.val at hn
      rw [mul_comm, hn]
      exact IsLocalization.mk'_spec' L p m
    have hu_ne : Ideal.Quotient.mk P u ≠ 0 := fun h =>
      hu_notP (Ideal.Quotient.eq_zero_iff_mem.mp h)
    obtain ⟨v, hv⟩ := hfield_RP.mul_inv_cancel hu_ne
    refine ⟨Ideal.Quotient.mk P p * v ^ n, ?_⟩
    have h1 := congrArg ((Ideal.Quotient.mk Q).comp (Ideal.Quotient.mk I)) hspec
    simp only [RingHom.comp_apply, map_mul, map_pow] at h1
    have hψ_v : ψ (Ideal.Quotient.mk P u) * ψ v = 1 := by rw [← map_mul, hv, map_one]
    rw [map_mul, map_pow]
    change Ideal.Quotient.mk Q (Ideal.Quotient.mk I (algebraMap R L p)) * ψ v ^ n = _
    rw [← h1, mul_assoc, ← mul_pow]
    change _ * (ψ (Ideal.Quotient.mk P u) * ψ v) ^ n = _
    rw [hψ_v, one_pow, mul_one]
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  have _ : IsDomain ((L ⧸ I) ⧸ Q) := Ideal.Quotient.isDomain Q
  refine
    { exists_pair_ne := ⟨0, 1, zero_ne_one⟩
      mul_comm := mul_comm
      mul_inv_cancel := fun {a} ha => ?_ }
  obtain ⟨x, rfl⟩ := hψ_surj a
  have hx_ne : x ≠ 0 := fun hx => ha (by rw [hx, map_zero])
  obtain ⟨y, hy⟩ := hfield_RP.mul_inv_cancel hx_ne
  exact ⟨ψ y, by rw [← map_mul, hy, map_one]⟩

/-- Uniform fiber bound for `v ↦ h₀ + c_u * (dehomogenize r v)^p ∈ P` over a prime ideal `P`
whose degree-`≤ K` quotient filtration has dimension `≥ K + 1`. -/
theorem card_homog_p_pow_mem_prime_mul_le [Finite k] {M p : ℕ} [CharP k p] [Fact p.Prime]
    (r : Fin (M + 1)) {deg K : ℕ} (hK : K ≤ deg)
    (P : Ideal (MvPolynomial (Fin M) k)) [hP : P.IsPrime]
    (hfin_ge : K + 1 ≤ Module.finrank k
      ((restrictTotalDegree (Fin M) k K).map (Ideal.Quotient.mkₐ k P).toLinearMap))
    (h₀ c_u : MvPolynomial (Fin M) k) (hc_u : c_u ∉ P) :
    Nat.card {v : homogeneousSubmodule (Fin (M + 1)) k deg //
        h₀ + c_u * (TauCeti.dehomogenize r v.val) ^ p ∈ P} *
      Nat.card k ^ (K + 1) ≤
      Nat.card (homogeneousSubmodule (Fin (M + 1)) k deg) := by
  let R := MvPolynomial (Fin M) k
  let A := R ⧸ P
  have _ : IsDomain A := Ideal.Quotient.isDomain P
  have _ : CharP A p := charP_of_injective_algebraMap (algebraMap k A).injective p
  have _ : Finite (homogeneousSubmodule (Fin (M + 1)) k deg) := Module.finite_of_finite k
  let φ : homogeneousSubmodule (Fin (M + 1)) k deg →+ A :=
    { toFun := fun v => Ideal.Quotient.mk P (c_u * (TauCeti.dehomogenize r v.val) ^ p)
      map_zero' := by simp [zero_pow (Nat.Prime.ne_zero Fact.out)]
      map_add' := fun a b => by simp [add_pow_char, mul_add] }
  let T1 := {v : homogeneousSubmodule (Fin (M + 1)) k deg //
      h₀ + c_u * (TauCeti.dehomogenize r v.val) ^ p ∈ P}
  let T2 := {v : homogeneousSubmodule (Fin (M + 1)) k deg // φ v = -(Ideal.Quotient.mk P h₀)}
  let emb : T1 → T2 := fun v =>
    ⟨v.val, by
      have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr v.property
      rw [map_add] at h0
      exact eq_neg_of_add_eq_zero_right h0⟩
  have hsub_inj : Function.Injective emb := fun _ _ h =>
    Subtype.ext (congrArg (fun x : T2 => x.val) h)
  let S := (restrictTotalDegree (Fin M) k K).map (Ideal.Quotient.mkₐ k P).toLinearMap
  have _ : Module.Finite k S := Module.Finite.map _ _
  have _ : Finite S := Module.finite_of_finite k
  have _ : Finite φ.range := Set.finite_coe_iff.mpr (Set.finite_range φ)
  let ι : S → φ.range := fun y =>
    ⟨Ideal.Quotient.mk P c_u * y.val ^ p, by
      obtain ⟨g, hg, hgy⟩ := Submodule.mem_map.mp y.property
      let v := (dehomogenizeEquivDegreeLE (k := k) M r deg).symm
        ⟨g, restrictTotalDegree_mono (Fin M) k hK hg⟩
      refine ⟨v, ?_⟩
      have hv : TauCeti.dehomogenize r v.val = g := by
        rw [← dehomogenizeEquivDegreeLE_apply r deg v]
        exact congrArg Subtype.val
          ((dehomogenizeEquivDegreeLE (k := k) M r deg).apply_symm_apply
            ⟨g, restrictTotalDegree_mono (Fin M) k hK hg⟩)
      change Ideal.Quotient.mk P (c_u * (TauCeti.dehomogenize r v.val) ^ p) = _
      rw [hv, map_mul, map_pow]
      exact congrArg (fun t => Ideal.Quotient.mk P c_u * t ^ p) hgy⟩
  have hι_inj : Function.Injective ι := fun x y h => by
    have hval : Ideal.Quotient.mk P c_u * x.val ^ p = Ideal.Quotient.mk P c_u * y.val ^ p :=
      congrArg Subtype.val h
    have hc_ne : Ideal.Quotient.mk P c_u ≠ 0 := fun h0 =>
      hc_u (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    exact Subtype.ext (frobenius_inj A p (mul_left_cancel₀ hc_ne hval))
  have hcard_S : Nat.card S = Nat.card k ^ Module.finrank k S := by
    rw [Nat.card_congr (Module.finBasis k S).equivFun.toEquiv, Nat.card_fun, Nat.card_fin]
  have hrange_ge : Nat.card k ^ (K + 1) ≤ Nat.card φ.range := by
    calc Nat.card k ^ (K + 1)
        ≤ Nat.card k ^ Module.finrank k S := Nat.pow_le_pow_right Nat.card_pos hfin_ge
      _ = Nat.card S := hcard_S.symm
      _ ≤ Nat.card φ.range := Nat.card_le_card_of_injective ι hι_inj
  calc Nat.card T1 * Nat.card k ^ (K + 1)
      ≤ Nat.card T2 * Nat.card φ.range :=
        Nat.mul_le_mul (Nat.card_le_card_of_injective emb hsub_inj) hrange_ge
    _ ≤ Nat.card (homogeneousSubmodule (Fin (M + 1)) k deg) :=
        card_fiber_mul_card_range_le φ _

end LocalizationCounting

end AlgebraicGeometry.Parahoric
