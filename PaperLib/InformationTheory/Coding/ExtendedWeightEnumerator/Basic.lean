module

public import PaperLib.InformationTheory.Coding.ExtendedWeightEnumerator.SupportedSubcode
public import PaperLib.InformationTheory.GeneralizedHammingWeight.Hierarchy
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.FinCases

/-!
# Extension Weight Distributions and Extended Weight Enumerators

This module develops degree-invariant extension weight distributions and Jurrius and Pellikaan's
three-variable extended weight enumerator $W_{\mathcal{C}}(X, Y, U) \in \mathbb{Z}[X, Y, U]$ on top
of the supported-subcode and extension-code theory in
`PaperLib.InformationTheory.Coding.ExtendedWeightEnumerator.SupportedSubcode`:

1. **Canonical degree-$m$ extension codes and extension weight distributions**:
   - `InformationTheory.instFactPrimeRingChar`: scoped `Fact (ringChar F).Prime` instance for finite
     fields `F`.
   - `TauCeti.LinearCode.fieldExtensionCode` and `TauCeti.LinearCode.extensionWeightDistribution`:
     canonical degree-$m$ extension code over `FiniteField.Extension F (ringChar F) m`, extension
     weight distribution $A_w^{(m)}(\mathcal{C})$ for all $m \in \mathbb{N}$, invariance across all
     degree-$m$ extensions (`TauCeti.LinearCode.weightDistribution_extensionCode_eq`), and
     row-codeword matrix column-support count
     (`TauCeti.LinearCode.extensionWeightDistribution_eq_natCard_rowCodewordSubmodule`).
2. **Extended weight enumerator and Jurrius--Pellikaan specialization**:
   - `TauCeti.LinearCode.supportWeightPoly`, `TauCeti.LinearCode.supportShellPoly`, and
     `TauCeti.LinearCode.extendedWeightEnumerator`: the univariate support polynomials $B_J(U)$,
     $B_t(U) \in \mathbb{Z}[U]$ and three-variable extended weight enumerator
     $W_{\mathcal{C}}(X, Y, U) \in \mathbb{Z}[X, Y, U]$, together with evaluations at $U = 1$,
     $X = Y = 1$, and closed forms on `⊥` and `⊤`.
   - `TauCeti.LinearCode.aeval_card_extendedWeightEnumerator` and
     `TauCeti.LinearCode.aeval_pow_card_extendedWeightEnumerator`: the Jurrius--Pellikaan
     extension-specialization identities specializing $U \mapsto |E|$ and $U \mapsto q^m$.
3. **Tensor-product and coordinate identifications, and higher-weight expansion**:
   - `TauCeti.LinearCode.extensionCodeEquivTensorProduct`,
     `TauCeti.LinearCode.extensionCodeEquivPi`, and
     `TauCeti.LinearCode.extensionCodeEquivPiOfBasis`: canonical linear equivalences identifying
     $\mathcal{C} \otimes_F E$ with $E \otimes_F \mathcal{C}$, $E^{\dim_F \mathcal{C}}$, and
     $\mathcal{C}^\kappa$.
   - `TauCeti.LinearCode.weightDistribution_extensionCode_eq_sum_subcodeSupport`,
     `TauCeti.LinearCode.extensionWeightDistribution_eq_sum_subcodeSupport`, and
     `TauCeti.LinearCode.extendedWeightEnumerator_eq_sum_subcodeSupport`: Jurrius's higher-weight
     formula expressing extension weight distributions and $W_{\mathcal{C}}(X, Y, U)$ in terms of
     subcode counts by dimension and support size.

## Main declarations

* `InformationTheory.instFactPrimeRingChar`, `TauCeti.LinearCode.fieldExtensionCode`,
  `TauCeti.LinearCode.extensionWeightDistribution`,
  `TauCeti.LinearCode.extensionWeightDistribution_def`,
  `TauCeti.LinearCode.extensionWeightDistribution_zero`,
  `TauCeti.LinearCode.extensionWeightDistribution_of_ne_zero`,
  `TauCeti.LinearCode.weightDistribution_extensionCode_eq`,
  `TauCeti.LinearCode.extensionWeightDistribution_eq_natCard_rowCodewordSubmodule`.
* `TauCeti.LinearCode.supportWeightPoly`, `TauCeti.LinearCode.supportShellPoly`,
  `TauCeti.LinearCode.extendedWeightEnumerator`,
  `TauCeti.LinearCode.aeval_one_right_extendedWeightEnumerator`,
  `TauCeti.LinearCode.aeval_one_one_extendedWeightEnumerator`,
  `TauCeti.LinearCode.extendedWeightEnumerator_bot`,
  `TauCeti.LinearCode.extendedWeightEnumerator_top`,
  `TauCeti.LinearCode.aeval_card_extendedWeightEnumerator`,
  `TauCeti.LinearCode.aeval_pow_card_extendedWeightEnumerator`.
* `TauCeti.LinearCode.extensionCodeEquivTensorProduct`,
  `TauCeti.LinearCode.extensionCodeEquivPi`,
  `TauCeti.LinearCode.extensionCodeEquivPiOfBasis`,
  `TauCeti.LinearCode.weightDistribution_extensionCode_eq_sum_subcodeSupport`,
  `TauCeti.LinearCode.extensionWeightDistribution_eq_sum_subcodeSupport`,
  `TauCeti.LinearCode.extendedWeightEnumerator_eq_sum_subcodeSupport`.

## Verification status

All declarations in this module are proved without `sorry` under standard Lean axioms.

## References

* Matteo Bertuzzo, Alberto Ravagnani, Eitan Yaakobi, *The DNA Coverage Depth Problem: Duality,
  Weight Distributions, and Applications*, arXiv:2603.06489 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Finset MvPolynomial Submodule
open scoped BigOperators

/-! ### 1. Canonical degree-`m` finite-field extension code and weight distribution -/

namespace InformationTheory

/-- For any finite field `F`, its characteristic `ringChar F` is prime (`Fact` instance). -/
scoped instance instFactPrimeRingChar (F : Type*) [Field F] [Finite F] :
    Fact (ringChar F).Prime :=
  ⟨CharP.char_is_prime F _⟩

end InformationTheory

namespace TauCeti.LinearCode

open TauCeti InformationTheory

section FieldExtensionCode

variable {F ι : Type*} [Field F] [Fintype F]

/-- The canonical degree-`m` finite-field extension code of `C : LinearCode F ι` over
`FiniteField.Extension F (ringChar F) m` (`m ≥ 1`). -/
noncomputable def fieldExtensionCode (C : LinearCode F ι) (m : ℕ) [NeZero m] :
    LinearCode (FiniteField.Extension F (ringChar F) m) ι :=
  C.extensionCode (FiniteField.Extension F (ringChar F) m)

/-- Definitional formula for `TauCeti.LinearCode.fieldExtensionCode`. -/
theorem fieldExtensionCode_def (C : LinearCode F ι) (m : ℕ) [NeZero m] :
    C.fieldExtensionCode m = C.extensionCode (FiniteField.Extension F (ringChar F) m) := (rfl)

end FieldExtensionCode

section ExtensionWeightDistribution

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]

private lemma weightDistribution_congr_decidable {α : Type*} [Zero α]
    (d₁ d₂ : DecidableEq α) (S : Set (ι → α)) (w : ℕ) :
    (let _ : DecidableEq α := d₁; S.weightDistribution w) =
      (let _ : DecidableEq α := d₂; S.weightDistribution w) := by
  dsimp only
  rw [let _ : DecidableEq α := d₁; Set.weightDistribution_def S w,
    let _ : DecidableEq α := d₂; Set.weightDistribution_def S w]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ and_congr_right' ?_)
  have hnorm : (let _ : DecidableEq α := d₁; hammingNorm x) =
      (let _ : DecidableEq α := d₂; hammingNorm x) := by
    dsimp only; simp only [hammingNorm]
  rw [hnorm]

/-- The degree-`m` extension weight distribution $A_w^{(m)}(\mathcal{C})$ of `C : LinearCode F ι`
for all `m, w : ℕ`: at `m = 0` it is the weight distribution of the zero code `⊥`, and for `m ≠ 0`
it is the weight distribution of `C.fieldExtensionCode m`. -/
noncomputable def extensionWeightDistribution (C : LinearCode F ι) (m w : ℕ) : ℕ :=
  if hm : m = 0 then
    let _ : DecidableEq F := Classical.decEq F
    ((⊥ : LinearCode F ι) : Set (ι → F)).weightDistribution w
  else
    let _ : NeZero m := ⟨hm⟩
    let _ : DecidableEq (FiniteField.Extension F (ringChar F) m) :=
      Classical.decEq (FiniteField.Extension F (ringChar F) m)
    (C.fieldExtensionCode m :
      Set (ι → FiniteField.Extension F (ringChar F) m)).weightDistribution w

/-- Definitional formula for `TauCeti.LinearCode.extensionWeightDistribution`. -/
theorem extensionWeightDistribution_def (C : LinearCode F ι) (m w : ℕ) :
    C.extensionWeightDistribution m w =
      if hm : m = 0 then
        let _ : DecidableEq F := Classical.decEq F
        ((⊥ : LinearCode F ι) : Set (ι → F)).weightDistribution w
      else
        let _ : NeZero m := ⟨hm⟩
        let _ : DecidableEq (FiniteField.Extension F (ringChar F) m) :=
          Classical.decEq (FiniteField.Extension F (ringChar F) m)
        (C.fieldExtensionCode m :
          Set (ι → FiniteField.Extension F (ringChar F) m)).weightDistribution w := (rfl)

/-- At `m = 0`, `C.extensionWeightDistribution 0 w` equals `1` if `w = 0` and `0` otherwise. -/
@[simp, grind =]
theorem extensionWeightDistribution_zero (C : LinearCode F ι) (w : ℕ) :
    C.extensionWeightDistribution 0 w = if w = 0 then 1 else 0 := by
  rw [extensionWeightDistribution_def, dite_eq_left_of_eq_true (eq_true rfl)]
  dsimp only
  let _ : DecidableEq F := Classical.decEq F
  have hfin : ((⊥ : LinearCode F ι) : Set (ι → F)).Finite := Set.toFinite _
  rw [weightDistribution_eq_of_constant_weight (d := 0) hfin (Submodule.zero_mem ⊥)
    (fun x hx hx0 ↦ absurd ((Submodule.mem_bot (R := F)).mp hx) hx0)]
  split_ifs <;> rfl

/-- For `m ≠ 0` (`[NeZero m]`), `C.extensionWeightDistribution m w` equals the weight distribution
of `C.fieldExtensionCode m`. -/
theorem extensionWeightDistribution_of_ne_zero (C : LinearCode F ι) (m : ℕ) [NeZero m]
    [inst : DecidableEq (FiniteField.Extension F (ringChar F) m)] (w : ℕ) :
    C.extensionWeightDistribution m w =
      (C.fieldExtensionCode m :
        Set (ι → FiniteField.Extension F (ringChar F) m)).weightDistribution w := by
  rw [extensionWeightDistribution_def, dite_eq_right_of_eq_false (eq_false (NeZero.ne m))]
  exact weightDistribution_congr_decidable (Classical.decEq _) inst _ w

omit [Fintype F] [Fintype ι] in
private lemma image_algEquiv_extensionCode_subset {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    [Algebra F K₁] [Algebra F K₂] (τ : K₁ ≃ₐ[F] K₂) (C : LinearCode F ι) :
    (fun (y : ι → K₁) i ↦ τ (y i)) '' (C.extensionCode K₁ : Set (ι → K₁)) ⊆
      (C.extensionCode K₂ : Set (ι → K₂)) := by
  rintro _ ⟨y, hy, rfl⟩
  rw [SetLike.mem_coe, extensionCode_def] at hy
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨x, hxC, rfl⟩
    change (fun i ↦ τ (algebraMap F K₁ (x i))) ∈ C.extensionCode K₂
    have hEq : (fun i ↦ τ (algebraMap F K₁ (x i))) = fun i ↦ algebraMap F K₂ (x i) :=
      funext fun i ↦ τ.commutes (x i)
    rw [hEq]; exact algebraMap_comp_mem_extensionCode K₂ hxC
  · change (fun _ : ι ↦ τ 0) ∈ C.extensionCode K₂
    have hEq : (fun _ : ι ↦ τ 0) = 0 := by ext i; simp
    rw [hEq]; exact (C.extensionCode K₂).zero_mem
  · intro y₁ y₂ _ _ ih₁ ih₂
    change (fun i ↦ τ ((y₁ + y₂) i)) ∈ C.extensionCode K₂
    have hEq : (fun i ↦ τ ((y₁ + y₂) i)) = (fun i ↦ τ (y₁ i)) + fun i ↦ τ (y₂ i) := by ext i; simp
    rw [hEq]; exact (C.extensionCode K₂).add_mem ih₁ ih₂
  · intro c z _ ih
    change (fun i ↦ τ ((c • z) i)) ∈ C.extensionCode K₂
    have hEq : (fun i ↦ τ ((c • z) i)) = τ c • fun i ↦ τ (z i) := by ext i; simp
    rw [hEq]; exact (C.extensionCode K₂).smul_mem (τ c) ih

omit [Fintype F] [Fintype ι] in
private lemma map_algEquiv_extensionCode {E₁ E₂ : Type*} [Field E₁] [Field E₂]
    [Algebra F E₁] [Algebra F E₂] (σ : E₁ ≃ₐ[F] E₂) (C : LinearCode F ι) :
    (fun (y : ι → E₁) i ↦ σ (y i)) '' (C.extensionCode E₁ : Set (ι → E₁)) =
      (C.extensionCode E₂ : Set (ι → E₂)) := by
  refine Set.Subset.antisymm (image_algEquiv_extensionCode_subset σ C) fun z hz ↦ ?_
  exact ⟨fun i ↦ σ.symm (z i), image_algEquiv_extensionCode_subset σ.symm C ⟨z, hz, rfl⟩,
    funext fun i ↦ σ.apply_symm_apply (z i)⟩

/-- **Extension-Field Degree Invariance**: for any finite field extension $E / F$ of degree
`Module.finrank F E = m`, the weight distribution of `C.extensionCode E` equals
`C.extensionWeightDistribution m`. -/
theorem weightDistribution_extensionCode_eq {E : Type*} [Field E] [Finite E] [DecidableEq E]
    [Algebra F E] (C : LinearCode F ι) {m : ℕ} (hm : Module.finrank F E = m) (w : ℕ) :
    (C.extensionCode E : Set (ι → E)).weightDistribution w =
      C.extensionWeightDistribution m w := by
  classical
  cases nonempty_fintype E
  have hm_pos : 0 < m := hm ▸ Module.finrank_pos (R := F) (M := E)
  let _ : NeZero m := ⟨hm_pos.ne'⟩
  let σ : E ≃ₐ[F] FiniteField.Extension F (ringChar F) m :=
    FiniteField.algEquivExtension F (ringChar F) m E hm
  let Φ : (ι → E) ≃ (ι → FiniteField.Extension F (ringChar F) m) :=
    Equiv.piCongrRight fun _ ↦ σ.toEquiv
  have hwt : ∀ x : ι → E, hammingNorm (Φ x) = hammingNorm x := fun x ↦ by
    simp only [hammingNorm, Φ, Equiv.piCongrRight_apply]; congr 1; ext i; simp
  rw [extensionWeightDistribution_of_ne_zero C m w, fieldExtensionCode_def,
    ← map_algEquiv_extensionCode σ C]
  exact (weightDistribution_image (C.extensionCode E : Set (ι → E)) Φ hwt w).symm

/-- **Matrix-Space Formula for `extensionWeightDistribution`**: for all `m, w : ℕ` (including
`m = 0`), `C.extensionWeightDistribution m w` equals the number of `m × ι` row-codeword matrices
over `F` having exactly `w` nonzero columns. -/
theorem extensionWeightDistribution_eq_natCard_rowCodewordSubmodule [DecidableEq F]
    (C : LinearCode F ι) (m w : ℕ) :
    C.extensionWeightDistribution m w =
      Nat.card {M : C.rowCodewordSubmodule (Fin m) //
        #{i : ι | ∃ r : Fin m, M.val r i ≠ 0} = w} := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [extensionWeightDistribution_zero]
    have hzero : ∀ M : C.rowCodewordSubmodule (Fin 0),
        #{i : ι | ∃ r : Fin 0, M.val r i ≠ 0} = 0 := fun _ ↦ by simp
    have _ : Unique (C.rowCodewordSubmodule (Fin 0)) :=
      { default := 0, uniq := fun M ↦ by ext r; exact r.elim0 }
    split_ifs with hw
    · subst hw; symm; rw [Nat.card_eq_one_iff_exists]
      exact ⟨⟨0, hzero 0⟩, fun x ↦ Subtype.ext (Subsingleton.elim x.val 0)⟩
    · symm; rw [Nat.card_eq_zero]
      exact .inl ⟨fun x ↦ hw (hzero x.val ▸ x.property).symm⟩
  · classical
    let _ : NeZero m := ⟨hm⟩
    let E := FiniteField.Extension F (ringChar F) m
    have hdim : Module.finrank F E = m := FiniteField.finrank_extension F (ringChar F) m
    let b : Module.Basis (Fin m) F E := (Module.finBasis F E).reindex (finCongr hdim)
    rw [extensionWeightDistribution_of_ne_zero C m w, Set.weightDistribution_def]
    let eSub : {x : ι → E // x ∈ C.fieldExtensionCode m ∧ hammingNorm x = w} ≃
        {y : C.extensionCode E // hammingNorm y.val = w} :=
      { toFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, x.property.2⟩
        invFun := fun y ↦ ⟨y.val.val, y.val.property, y.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    refine (Nat.card_congr eSub).trans (Nat.card_congr ?_)
    refine Equiv.subtypeEquiv (C.extensionCodeMatrixEquiv b).toEquiv fun y ↦ ?_
    have hcol : ∀ i : ι, y.val i ≠ 0 ↔
        ∃ r : Fin m, (C.extensionCodeMatrixEquiv b y).val r i ≠ 0 := fun i ↦ by
      rw [Ne, apply_eq_zero_iff_extensionCodeMatrixEquiv b y i, not_forall]
    have hcard : hammingNorm y.val =
        #{i : ι | ∃ r : Fin m, (C.extensionCodeMatrixEquiv b y).val r i ≠ 0} := by
      simp only [hammingNorm]; congr 1; ext i; simpa using hcol i
    rw [hcard]; rfl

end ExtensionWeightDistribution

/-! ### 2. The extended weight enumerator and Jurrius--Pellikaan specialization -/

section SupportWeightPoly

variable {F ι : Type*} [Field F]

/-- The univariate support weight polynomial
$B_J(U) = U^{\dim_F (\mathrm{shorten}\,\mathcal{C}\,J^{\mathsf{c}})} - 1 \in \mathbb{Z}[U]$ for a
coordinate subset `J : Finset ι`. -/
noncomputable def supportWeightPoly (C : LinearCode F ι) (J : Finset ι) : Polynomial ℤ :=
  Polynomial.X ^ Module.finrank F (TauCeti.shorten C (J : Set ι)ᶜ) - 1

/-- Definitional formula for `TauCeti.LinearCode.supportWeightPoly`. -/
theorem supportWeightPoly_def (C : LinearCode F ι) (J : Finset ι) :
    C.supportWeightPoly J =
      Polynomial.X ^ Module.finrank F (TauCeti.shorten C (J : Set ι)ᶜ) - 1 := (rfl)

end SupportWeightPoly

section ExtendedWeightEnumerator

variable {F ι : Type*} [Field F] [Fintype ι]

/-- The $t$-th univariate support shell polynomial
$B_t(U) = \sum_{J \in \binom{\iota}{t}} B_J(U) \in \mathbb{Z}[U]$. -/
noncomputable def supportShellPoly (C : LinearCode F ι) (t : ℕ) : Polynomial ℤ :=
  ∑ J ∈ (Finset.univ : Finset ι).powersetCard t, C.supportWeightPoly J

/-- Definitional formula for `TauCeti.LinearCode.supportShellPoly`. -/
theorem supportShellPoly_def (C : LinearCode F ι) (t : ℕ) :
    C.supportShellPoly t =
      ∑ J ∈ (Finset.univ : Finset ι).powersetCard t, C.supportWeightPoly J := (rfl)

/-- **Jurrius--Pellikaan Extended Weight Enumerator**
$W_{\mathcal{C}}(X, Y, U) \in \mathbb{Z}[X, Y, U]$, represented in `MvPolynomial (Fin 3) ℤ` with
`X 0` $= X$, `X 1` $= Y$, and `X 2` $= U$:
$$W_{\mathcal{C}}(X, Y, U) = X^n + \sum_{t=0}^n B_t(U) (X - Y)^t Y^{n - t}.$$ -/
noncomputable def extendedWeightEnumerator (C : LinearCode F ι) : MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.X 0 ^ Fintype.card ι +
    ∑ t ∈ Finset.range (Fintype.card ι + 1),
      Polynomial.aeval (MvPolynomial.X 2) (C.supportShellPoly t) *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ t *
        MvPolynomial.X 1 ^ (Fintype.card ι - t)

/-- Definitional formula for `TauCeti.LinearCode.extendedWeightEnumerator`. -/
theorem extendedWeightEnumerator_def (C : LinearCode F ι) :
    C.extendedWeightEnumerator =
      MvPolynomial.X 0 ^ Fintype.card ι +
        ∑ t ∈ Finset.range (Fintype.card ι + 1),
          Polynomial.aeval (MvPolynomial.X 2) (C.supportShellPoly t) *
            (MvPolynomial.X 0 - MvPolynomial.X 1) ^ t *
            MvPolynomial.X 1 ^ (Fintype.card ι - t) := (rfl)

private lemma aeval_comp_poly_X2 {R : Type*} [CommSemiring R] [Algebra ℤ R] (x y u : R)
    (P : Polynomial ℤ) :
    MvPolynomial.aeval ![x, y, u]
      (Polynomial.aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) P) =
      Polynomial.aeval u P := by
  have h := Polynomial.aeval_algHom_apply (MvPolynomial.aeval ![x, y, u])
    (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) P
  simpa using h.symm

/-- Evaluating `X 2` ($U$) at `1` in `C.extendedWeightEnumerator` collapses to `X 0 ^ |ι|`. -/
@[simp]
theorem aeval_one_right_extendedWeightEnumerator {R : Type*} [CommRing R] (x y : R)
    (C : LinearCode F ι) :
    MvPolynomial.aeval ![x, y, 1] C.extendedWeightEnumerator = x ^ Fintype.card ι := by
  rw [extendedWeightEnumerator_def, map_add, map_pow, map_sum, aeval_X, Matrix.cons_val_zero]
  have hzero : ∑ t ∈ Finset.range (Fintype.card ι + 1),
      MvPolynomial.aeval ![x, y, (1 : R)]
        (Polynomial.aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) (C.supportShellPoly t) *
          (MvPolynomial.X 0 - MvPolynomial.X 1) ^ t *
          MvPolynomial.X 1 ^ (Fintype.card ι - t)) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [map_mul, map_mul, aeval_comp_poly_X2, supportShellPoly_def, map_sum]
    have h0 : ∑ J ∈ (Finset.univ : Finset ι).powersetCard t,
        Polynomial.aeval (1 : R) (C.supportWeightPoly J) = 0 :=
      Finset.sum_eq_zero fun J _ ↦ by
        rw [supportWeightPoly_def, map_sub, map_pow, Polynomial.aeval_X, map_one, one_pow, sub_self]
    rw [h0, zero_mul, zero_mul]
  rw [hzero, add_zero]

/-- Evaluating `X 0 = X 1 = 1` in `C.extendedWeightEnumerator` yields `u ^ (dim C)`. -/
@[simp]
theorem aeval_one_one_extendedWeightEnumerator {R : Type*} [CommRing R] (u : R)
    (C : LinearCode F ι) :
    MvPolynomial.aeval ![1, 1, u] C.extendedWeightEnumerator = u ^ Module.finrank F C := by
  rw [extendedWeightEnumerator_def, map_add, map_pow, map_sum, aeval_X, Matrix.cons_val_zero,
    one_pow, Finset.sum_eq_single 0]
  · simp only [map_mul, map_pow, map_sub, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      aeval_comp_poly_X2, pow_zero, one_pow, mul_one, supportShellPoly_def,
      Finset.powersetCard_zero, Finset.sum_singleton, supportWeightPoly_def]
    have hdim : Module.finrank F (TauCeti.shorten C ((∅ : Finset ι) : Set ι)ᶜ) =
        Module.finrank F C := by
      rw [Finset.coe_empty, Set.compl_empty, ← finrank_supportedSubcode_eq_finrank_shorten,
        supportedSubcode_univ]
    rw [hdim, Polynomial.aeval_X, map_one]
    ring
  · intro t _ ht0
    simp only [map_mul, map_pow, map_sub, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_self, zero_pow ht0, mul_zero, zero_mul]
  · simp

/-- The extended weight enumerator of the zero code `⊥` is `X 0 ^ |ι|`. -/
@[simp]
theorem extendedWeightEnumerator_bot :
    (⊥ : LinearCode F ι).extendedWeightEnumerator = MvPolynomial.X 0 ^ Fintype.card ι := by
  have hdim : ∀ J : Finset ι,
      Module.finrank F (TauCeti.shorten (⊥ : LinearCode F ι) (J : Set ι)ᶜ) = 0 := fun J ↦ by
    rw [shorten_bot, finrank_bot]
  simp [extendedWeightEnumerator_def, supportShellPoly_def, supportWeightPoly_def, hdim]

/-- The extended weight enumerator of the full ambient word space `⊤` is
`(X 0 + (X 2 - 1) * X 1) ^ |ι|`. -/
@[simp]
theorem extendedWeightEnumerator_top :
    (⊤ : LinearCode F ι).extendedWeightEnumerator =
      (MvPolynomial.X 0 + (MvPolynomial.X 2 - 1) * MvPolynomial.X 1) ^ Fintype.card ι := by
  rw [extendedWeightEnumerator_def]
  have hshell : ∀ t ∈ Finset.range (Fintype.card ι + 1),
      Polynomial.aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ)
          ((⊤ : LinearCode F ι).supportShellPoly t) =
        ((Fintype.card ι).choose t : MvPolynomial (Fin 3) ℤ) *
          (MvPolynomial.X 2 ^ (Fintype.card ι - t) - 1) := by
    intro t _
    rw [supportShellPoly_def, map_sum]
    have hterm : ∀ J ∈ (Finset.univ : Finset ι).powersetCard t,
        Polynomial.aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ)
            ((⊤ : LinearCode F ι).supportWeightPoly J) =
          MvPolynomial.X 2 ^ (Fintype.card ι - t) - 1 := by
      intro J hJ
      have hJcard : J.card = t := (Finset.mem_powersetCard.mp hJ).2
      have hdim : Module.finrank F (TauCeti.shorten (⊤ : LinearCode F ι) (J : Set ι)ᶜ) =
          Fintype.card ι - t := by
        classical
        rw [shorten_top, finrank_top, Module.finrank_fintype_fun_eq_card,
          Fintype.card_eq_nat_card, ← Finset.coe_compl, Nat.card_coe_set_eq,
          Set.ncard_coe_finset, Finset.card_compl, hJcard]
      simp [supportWeightPoly_def, hdim]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      nsmul_eq_mul]
  have hsum :
      ∑ t ∈ Finset.range (Fintype.card ι + 1),
          Polynomial.aeval (MvPolynomial.X 2) ((⊤ : LinearCode F ι).supportShellPoly t) *
            (MvPolynomial.X 0 - MvPolynomial.X 1) ^ t *
            MvPolynomial.X 1 ^ (Fintype.card ι - t) =
        ∑ t ∈ Finset.range (Fintype.card ι + 1),
            (MvPolynomial.X (0 : Fin 3) - MvPolynomial.X 1) ^ t *
              (MvPolynomial.X 2 * MvPolynomial.X 1) ^ (Fintype.card ι - t) *
              ((Fintype.card ι).choose t : MvPolynomial (Fin 3) ℤ) -
          ∑ t ∈ Finset.range (Fintype.card ι + 1),
            (MvPolynomial.X (0 : Fin 3) - MvPolynomial.X 1) ^ t *
              MvPolynomial.X 1 ^ (Fintype.card ι - t) *
              ((Fintype.card ι).choose t : MvPolynomial (Fin 3) ℤ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [hshell t ht, mul_pow]; ring
  rw [hsum, ← add_pow, ← add_pow]
  ring

/-- **Jurrius--Pellikaan extension-specialization identity** (extension-code form): for any finite
field extension $E / F$, specializing `X 2` ($U$) to `|E|` in `C.extendedWeightEnumerator`
recovers the homogeneous weight enumerator of `C.extensionCode E`. -/
theorem aeval_card_extendedWeightEnumerator {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] [Algebra F E] (C : LinearCode F ι) :
    MvPolynomial.aeval
        ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.C (Fintype.card E : ℤ)]
        C.extendedWeightEnumerator =
      ((C.extensionCode E : Set (ι → E)).weightEnumerator) := by
  classical
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  cases nonempty_fintype F
  let D : LinearCode E ι := C.extensionCode E
  have hDfin : (D : Set (ι → E)).Finite := Set.toFinite _
  let Dpos : Finset (ι → E) := hDfin.toFinset.erase 0
  have hcomp : ∀ P : Polynomial ℤ,
      MvPolynomial.aeval
        ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1, MvPolynomial.C (Fintype.card E : ℤ)]
        (Polynomial.aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) P) =
      MvPolynomial.C (Polynomial.eval (Fintype.card E : ℤ) P) := fun P ↦ by
    rw [aeval_comp_poly_X2]
    refine Polynomial.induction_on' P
      (fun p q hp hq ↦ by rw [map_add, hp, hq, Polynomial.eval_add, map_add])
      (fun n a ↦ by simp [Polynomial.eval_monomial, Polynomial.aeval_monomial])
  have hBJ : ∀ J : Finset ι,
      Polynomial.eval (Fintype.card E : ℤ) (C.supportWeightPoly J) =
        (#{y ∈ Dpos | ∀ i ∈ J, y i = 0} : ℤ) := by
    intro J
    rw [supportWeightPoly_def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    have hcardE : Fintype.card E = Fintype.card F ^ Module.finrank F E := by
      let bE := Module.Basis.ofVectorSpace F E
      have _ : Finite (Module.Basis.ofVectorSpaceIndex F E) := Finite.of_injective bE bE.injective
      let _ : Fintype (Module.Basis.ofVectorSpaceIndex F E) := Fintype.ofFinite _
      have : Module.Finite F E := Module.Finite.of_basis bE
      exact Module.card_eq_pow_finrank (K := F) (V := E)
    have hcardD : Nat.card (D.supportedSubcode (J : Set ι)ᶜ) =
        Fintype.card E ^ Module.finrank F (TauCeti.shorten C (J : Set ι)ᶜ) := by
      rw [natCard_supportedSubcode_extensionCode C (J : Set ι)ᶜ,
        ← finrank_supportedSubcode_eq_finrank_shorten,
        Module.natCard_eq_pow_finrank (K := F) (V := C.supportedSubcode (J : Set ι)ᶜ),
        Nat.card_eq_fintype_card, ← pow_mul, mul_comm, pow_mul, ← hcardE]
    let subFinset : Finset (ι → E) :=
      (Finset.univ : Finset (D.supportedSubcode (J : Set ι)ᶜ)).map
        ⟨Subtype.val, Subtype.val_injective⟩
    have hfilter_eq : {y ∈ Dpos | ∀ i ∈ J, y i = 0} = subFinset.erase 0 := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase, Set.Finite.mem_toFinset, SetLike.mem_coe,
        Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and, Subtype.exists,
        mem_supportedSubcode, Set.mem_compl_iff, not_not, Dpos, subFinset]
      exact ⟨fun ⟨⟨hy0, hyD⟩, hyJ⟩ ↦ ⟨hy0, y, ⟨hyD, hyJ⟩, rfl⟩,
        fun ⟨hy0, _, ⟨hyD, hyJ⟩, hyEq⟩ ↦ ⟨⟨hy0, hyEq ▸ hyD⟩, hyEq ▸ hyJ⟩⟩
    have h0mem : (0 : ι → E) ∈ subFinset := by
      simp only [subFinset, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
        true_and, Subtype.exists]
      exact ⟨0, Submodule.zero_mem _, rfl⟩
    have hpos_card : #{y ∈ Dpos | ∀ i ∈ J, y i = 0} + 1 =
        Fintype.card E ^ Module.finrank F (TauCeti.shorten C (J : Set ι)ᶜ) := by
      rw [hfilter_eq, Finset.card_erase_add_one h0mem, Finset.card_map, Finset.card_univ,
        Fintype.card_eq_nat_card, hcardD]
    have hpos_int : (#{y ∈ Dpos | ∀ i ∈ J, y i = 0} : ℤ) + 1 =
        (Fintype.card E : ℤ) ^ Module.finrank F (TauCeti.shorten C (J : Set ι)ᶜ) := by
      exact_mod_cast hpos_card
    omega
  rw [extendedWeightEnumerator_def, map_add, map_pow, map_sum, aeval_X, Matrix.cons_val_zero]
  have hsum_powerset :
      ∑ t ∈ Finset.range (Fintype.card ι + 1),
          MvPolynomial.aeval
            ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1, MvPolynomial.C (Fintype.card E : ℤ)]
            (Polynomial.aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ)
                (C.supportShellPoly t) *
              (MvPolynomial.X 0 - MvPolynomial.X 1) ^ t *
              MvPolynomial.X 1 ^ (Fintype.card ι - t)) =
        ∑ J ∈ (Finset.univ : Finset ι).powerset,
          MvPolynomial.C (#{y ∈ Dpos | ∀ i ∈ J, y i = 0} : ℤ) *
            (MvPolynomial.X 0 - MvPolynomial.X 1) ^ J.card *
            MvPolynomial.X 1 ^ (Fintype.card ι - J.card) := by
    rw [Finset.sum_powerset, Finset.card_univ]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [map_mul, map_pow, map_sub, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      hcomp, supportShellPoly_def, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun J hJ ↦ by rw [hBJ J, (Finset.mem_powersetCard.mp hJ).2]
  rw [hsum_powerset]
  let X₀ : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  let X₁ : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  have hswap :
      ∑ J ∈ (Finset.univ : Finset ι).powerset,
          MvPolynomial.C (#{y ∈ Dpos | ∀ i ∈ J, y i = 0} : ℤ) *
            (X₀ - X₁) ^ J.card * X₁ ^ (Fintype.card ι - J.card) =
        ∑ y ∈ Dpos, X₀ ^ (Fintype.card ι - hammingNorm y) * X₁ ^ hammingNorm y := by
    have hcast_filter : ∀ J : Finset ι,
        MvPolynomial.C (#{y ∈ Dpos | ∀ i ∈ J, y i = 0} : ℤ) *
            (X₀ - X₁) ^ J.card * X₁ ^ (Fintype.card ι - J.card) =
          ∑ y ∈ Dpos, if ∀ i ∈ J, y i = 0 then
            (X₀ - X₁) ^ J.card * X₁ ^ (Fintype.card ι - J.card) else 0 := fun J ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, map_natCast, mul_assoc]
    simp_rw [hcast_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    let Z : Finset ι := Finset.univ.filter fun i ↦ y i = 0
    have hZcard : Z.card = Fintype.card ι - hammingNorm y := by
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset ι)) (p := fun i ↦ y i = 0)
      change Z.card + hammingNorm y = #(Finset.univ : Finset ι) at hadd
      rw [Finset.card_univ] at hadd; omega
    have hZpow :
        ∑ J ∈ (Finset.univ : Finset ι).powerset,
            (if ∀ i ∈ J, y i = 0 then
              (X₀ - X₁) ^ J.card * X₁ ^ (Fintype.card ι - J.card) else 0) =
          ∑ J ∈ Z.powerset,
            (X₀ - X₁) ^ J.card * X₁ ^ (Z.card - J.card) * X₁ ^ hammingNorm y := by
      rw [← Finset.sum_filter]
      have hpow_eq :
          {J ∈ (Finset.univ : Finset ι).powerset | ∀ i ∈ J, y i = 0} = Z.powerset := by
        ext J; simp [Z, Finset.subset_iff]
      rw [hpow_eq]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      have hJle : J.card ≤ Z.card := Finset.card_le_card (Finset.mem_powerset.mp hJ)
      have hy_le : hammingNorm y ≤ Fintype.card ι := hammingNorm_le_card_fintype
      have hexp : Fintype.card ι - J.card = Z.card - J.card + hammingNorm y := by omega
      rw [hexp, pow_add, mul_assoc]
    rw [hZpow, ← Finset.sum_mul, Finset.sum_powerset]
    have hbinom :
        ∑ t ∈ Finset.range (Z.card + 1),
            ∑ J ∈ Z.powersetCard t, (X₀ - X₁) ^ J.card * X₁ ^ (Z.card - J.card) =
          X₀ ^ Z.card := by
      have hinner : ∀ t ∈ Finset.range (Z.card + 1),
          ∑ J ∈ Z.powersetCard t, (X₀ - X₁) ^ J.card * X₁ ^ (Z.card - J.card) =
            (X₀ - X₁) ^ t * X₁ ^ (Z.card - t) *
              (Z.card.choose t : MvPolynomial (Fin 2) ℤ) := fun t _ ↦ by
        have hterm : ∀ J ∈ Z.powersetCard t,
            (X₀ - X₁) ^ J.card * X₁ ^ (Z.card - J.card) =
              (X₀ - X₁) ^ t * X₁ ^ (Z.card - t) :=
          fun J hJ ↦ by rw [(Finset.mem_powersetCard.mp hJ).2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
          mul_comm]
      rw [Finset.sum_congr rfl hinner, ← add_pow, sub_add_cancel]
    rw [hbinom, hZcard]
  rw [hswap, Set.weightEnumerator_eq_sum hDfin]
  have h0D : (0 : ι → E) ∈ hDfin.toFinset := by simp [D]
  rw [← Finset.add_sum_erase _ _ h0D]
  simp [Dpos, X₀, X₁]

/-- **Jurrius--Pellikaan extension-specialization identity** (degree-`m` form): for all `m : ℕ`,
specializing `X 2` ($U$) to `(|F| : ℤ) ^ m` in `C.extendedWeightEnumerator` yields the homogeneous
generating polynomial of `C.extensionWeightDistribution m` in `MvPolynomial (Fin 2) ℤ`. -/
theorem aeval_pow_card_extendedWeightEnumerator [Fintype F] (C : LinearCode F ι) (m : ℕ) :
    (MvPolynomial.aeval
        ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1,
          MvPolynomial.C ((Fintype.card F : ℤ) ^ m)]
        C.extendedWeightEnumerator : MvPolynomial (Fin 2) ℤ) =
      ∑ w ∈ Finset.range (Fintype.card ι + 1),
        MvPolynomial.C (C.extensionWeightDistribution m w : ℤ) *
          MvPolynomial.X 0 ^ (Fintype.card ι - w) * MvPolynomial.X 1 ^ w := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [pow_zero, MvPolynomial.C_1]
    have hLHS : (MvPolynomial.aeval
        ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1, (1 : MvPolynomial (Fin 2) ℤ)]
        C.extendedWeightEnumerator : MvPolynomial (Fin 2) ℤ) =
        MvPolynomial.X 0 ^ Fintype.card ι := by
      convert aeval_one_right_extendedWeightEnumerator
        (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X 1) C <;> exact Subsingleton.elim _ _
    rw [hLHS, Finset.sum_eq_single 0]
    · simp
    · intro w _ hw0; simp [hw0]
    · simp
  · classical
    let _ : NeZero m := ⟨hm⟩
    let E := FiniteField.Extension F (ringChar F) m
    let _ : Fintype E := Fintype.ofFinite E
    have hcardE : (Fintype.card E : ℤ) = (Fintype.card F : ℤ) ^ m := by
      rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card,
        Nat.cast_pow]
    have hdim : Module.finrank F E = m := FiniteField.finrank_extension F (ringChar F) m
    rw [← hcardE, aeval_card_extendedWeightEnumerator (E := E) C, Set.weightEnumerator_def]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [weightDistribution_extensionCode_eq C hdim w]

end ExtendedWeightEnumerator

/-! ### 3. Tensor-product and coordinate identifications for extension codes -/

section ExtensionCodeEquivs

open scoped TensorProduct

/-- Canonical `E`-linear equivalence identifying `E ⊗[F] C` with `C.extensionCode E` via
`e ⊗ₜ[F] c ↦ e • (fun i ↦ algebraMap F E (c.1 i))`. -/
noncomputable def extensionCodeEquivTensorProduct {F ι : Type*} [Field F]
    (E : Type*) [Field E] [Algebra F E] (C : LinearCode F ι) :
    (E ⊗[F] C) ≃ₗ[E] C.extensionCode E :=
  let b := Module.Free.chooseBasis F C
  (b.baseChange E).equiv (C.extensionCodeBasis E b) (Equiv.refl _)

/-- Action of `TauCeti.LinearCode.extensionCodeEquivTensorProduct` on a pure tensor `e ⊗ₜ[F] c`. -/
@[simp]
theorem extensionCodeEquivTensorProduct_tmul {F ι : Type*} [Field F]
    (E : Type*) [Field E] [Algebra F E] (C : LinearCode F ι) (e : E) (c : C) :
    ((C.extensionCodeEquivTensorProduct E (e ⊗ₜ[F] c) : C.extensionCode E) : ι → E) =
      e • (algebraMap F E ∘ c.val) := by
  classical
  let b := Module.Free.chooseBasis F C
  have hrep : c = ∑ j ∈ (b.repr c).support, b.repr c j • b j := by
    have h := (b.linearCombination_repr c).symm
    rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h
  have htmul : e ⊗ₜ[F] c =
      ∑ j ∈ (b.repr c).support, (e * algebraMap F E (b.repr c j)) • (b.baseChange E j) := by
    conv_lhs => rw [hrep]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Module.Basis.baseChange_apply, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  change (((b.baseChange E).equiv (C.extensionCodeBasis E b) (Equiv.refl _) (e ⊗ₜ[F] c) :
      C.extensionCode E) : ι → E) = _
  rw [htmul, map_sum, Submodule.coe_sum]
  ext i
  simp only [Finset.sum_apply, map_smul, Module.Basis.equiv_apply, Equiv.refl_apply,
    Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, coe_extensionCodeBasis_apply]
  have hci : c.val i = ∑ j ∈ (b.repr c).support, b.repr c j * (b j).val i := by
    conv_lhs => rw [hrep]
    simp [Finset.sum_apply]
  change _ = e * algebraMap F E (c.val i)
  rw [hci, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, mul_assoc]

/-- `E`-linear equivalence identifying `C.extensionCode E` with `Fin (Module.finrank F C) → E`
using `Module.finBasis F C`. -/
noncomputable def extensionCodeEquivPi {F ι : Type*} [Field F]
    (E : Type*) [Field E] [Algebra F E] [Finite ι] (C : LinearCode F ι) :
    C.extensionCode E ≃ₗ[E] (Fin (Module.finrank F C) → E) :=
  (C.extensionCodeBasis E (Module.finBasis F C)).equivFun

/-- Coordinate evaluation of `TauCeti.LinearCode.extensionCodeEquivPi`. -/
theorem extensionCodeEquivPi_apply {F ι : Type*} [Field F]
    (E : Type*) [Field E] [Algebra F E] [Finite ι] (C : LinearCode F ι)
    (y : C.extensionCode E) (j : Fin (Module.finrank F C)) :
    C.extensionCodeEquivPi E y j =
      (C.extensionCodeBasis E (Module.finBasis F C)).repr y j := by
  simp [extensionCodeEquivPi]

/-- Explicit expansion of `(C.extensionCodeEquivPi E).symm α` as an `E`-linear combination of
the lifted `F`-basis `Module.finBasis F C`. -/
theorem val_extensionCodeEquivPi_symm {F ι : Type*} [Field F]
    (E : Type*) [Field E] [Algebra F E] [Finite ι] (C : LinearCode F ι)
    (α : Fin (Module.finrank F C) → E) :
    ((C.extensionCodeEquivPi E).symm α : ι → E) =
      ∑ j : Fin (Module.finrank F C),
        α j • (algebraMap F E ∘ (Module.finBasis F C j).val) := by
  let b := Module.finBasis F C
  have hsymm : (C.extensionCodeBasis E b).equivFun.symm α =
      ∑ j, α j • C.extensionCodeBasis E b j :=
    (C.extensionCodeBasis E b).equivFun_symm_apply α
  change ((C.extensionCodeBasis E b).equivFun.symm α : ι → E) = _
  rw [hsymm, Submodule.coe_sum]
  ext i
  simp [Finset.sum_apply, b]

private def rowCodewordSubmoduleEquivPi {R ι κ : Type*} [Semiring R] (C : LinearCode R ι) :
    C.rowCodewordSubmodule κ ≃ₗ[R] (κ → C) where
  toFun M r := ⟨M.val.row r, mem_rowCodewordSubmodule.mp M.property r⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨Matrix.of fun r i ↦ (f r).val i, mem_rowCodewordSubmodule.mpr fun r ↦ (f r).property⟩
  left_inv M := by ext r i; rfl
  right_inv f := by ext r i; rfl

/-- Given a finite `F`-basis `B` of `E`, `C.extensionCode E` is `F`-linearly equivalent to
`κ → C` via basis coordinate projections. -/
noncomputable def extensionCodeEquivPiOfBasis {F E ι κ : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype κ] (B : Module.Basis κ F E) (C : LinearCode F ι) :
    C.extensionCode E ≃ₗ[F] (κ → C) :=
  (C.extensionCodeMatrixEquiv B).trans (C.rowCodewordSubmoduleEquivPi)

/-- Coordinate evaluation of `TauCeti.LinearCode.extensionCodeEquivPiOfBasis`. -/
@[simp, grind =]
theorem extensionCodeEquivPiOfBasis_apply {F E ι κ : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype κ] (B : Module.Basis κ F E) (C : LinearCode F ι)
    (y : C.extensionCode E) (s : κ) (i : ι) :
    ((C.extensionCodeEquivPiOfBasis B y s : C) : ι → F) i = B.coord s (y.val i) := by
  change (C.extensionCodeMatrixEquiv B y : Matrix κ ι F).row s i = B.coord s (y.val i)
  rw [Matrix.row_apply, coe_extensionCodeMatrixEquiv_apply, Module.Basis.coord_apply]

/-- Inverse formula for `TauCeti.LinearCode.extensionCodeEquivPiOfBasis`. -/
@[simp, grind =]
theorem coe_extensionCodeEquivPiOfBasis_symm {F E ι κ : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype κ] (B : Module.Basis κ F E) (C : LinearCode F ι)
    (f : κ → C) (i : ι) :
    (((C.extensionCodeEquivPiOfBasis B).symm f : C.extensionCode E) : ι → E) i =
      ∑ s : κ, (f s).val i • B s := by
  change ((C.extensionCodeMatrixEquiv B).symm (C.rowCodewordSubmoduleEquivPi.symm f) :
      ι → E) i = _
  rw [coe_extensionCodeMatrixEquiv_symm_apply]
  rfl

end ExtensionCodeEquivs

/-! ### 4. Higher-weight-count expansion of extension weights and extended weight enumerators -/

section HigherWeightExpansion

private def evalSubcodeLinearMap {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    (z : ι → E) : Module.Dual F E →ₗ[F] (ι → F) where
  toFun φ i := φ (z i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def evalSubcode {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    (z : ι → E) : LinearCode F ι :=
  LinearMap.range (evalSubcodeLinearMap (F := F) z)

private lemma evalSubcode_le_of_mem_extensionCode {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    {C : LinearCode F ι} {z : ι → E} (hz : z ∈ C.extensionCode E) :
    evalSubcode (F := F) z ≤ C := by
  rw [extensionCode_def] at hz
  rintro _ ⟨φ, rfl⟩
  revert φ
  refine Submodule.span_induction
    (p := fun w _ ↦ ∀ φ : Module.Dual F E, evalSubcodeLinearMap w φ ∈ C)
    (fun _ hx φ ↦ ?_)
    (fun φ ↦ (funext fun _ ↦ map_zero φ : evalSubcodeLinearMap (0 : ι → E) φ = 0) ▸ C.zero_mem)
    (fun w₁ w₂ _ _ hw₁ hw₂ φ ↦
      (funext fun i ↦ map_add φ (w₁ i) (w₂ i) :
        evalSubcodeLinearMap (w₁ + w₂) φ =
          evalSubcodeLinearMap w₁ φ + evalSubcodeLinearMap w₂ φ) ▸ C.add_mem (hw₁ φ) (hw₂ φ))
    (fun e w₀ _ hw₀ φ ↦ ?_) hz
  · rcases hx with ⟨x, hxC, rfl⟩
    have hlin : evalSubcodeLinearMap (fun i ↦ algebraMap F E (x i)) φ = φ 1 • x :=
      funext fun i ↦ by
        change φ (algebraMap F E (x i)) = φ 1 * x i
        rw [← mul_one (algebraMap F E (x i)), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    exact hlin ▸ C.smul_mem _ hxC
  · exact hw₀ { toFun := fun y ↦ φ (e * y)
                map_add' := fun y₁ y₂ ↦ by rw [mul_add, map_add]
                map_smul' := fun a y ↦ by dsimp; rw [mul_smul_comm, map_smul]; rfl }

private lemma support_eq_subcodeSupport_evalSubcode {F E ι : Type*} [Field F] [Field E]
    [Algebra F E] (z : ι → E) :
    Function.support z = TauCeti.subcodeSupport (evalSubcode (F := F) z) := by
  ext i
  rw [Function.mem_support, TauCeti.mem_subcodeSupport]
  refine ⟨fun hzi ↦ ?_, fun ⟨_, ⟨φ, rfl⟩, hφ⟩ hzi ↦ hφ (by simp [evalSubcodeLinearMap, hzi])⟩
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero F hzi
  exact ⟨evalSubcodeLinearMap z φ, ⟨φ, rfl⟩, hφ⟩

private lemma hammingNorm_eq_ncard_subcodeSupport_evalSubcode {F E ι : Type*} [Field F] [Field E]
    [DecidableEq E] [Algebra F E] [Fintype ι] (z : ι → E) :
    hammingNorm z = (TauCeti.subcodeSupport (evalSubcode (F := F) z)).ncard := by
  rw [TauCeti.hammingNorm_eq_ncard_support, support_eq_subcodeSupport_evalSubcode (F := F)]

private lemma mem_extensionCode_of_evalSubcode_le {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Module.Finite F E] {W : LinearCode F ι} {z : ι → E} (hWz : evalSubcode (F := F) z ≤ W) :
    z ∈ W.extensionCode E := by
  let b := Module.finBasis F E
  let f : Fin (Module.finrank F E) → W := fun s ↦
    ⟨fun i ↦ b.coord s (z i), hWz ⟨b.coord s, rfl⟩⟩
  have hmem := ((W.extensionCodeEquivPiOfBasis b).symm f).property
  have heq : (((W.extensionCodeEquivPiOfBasis b).symm f : W.extensionCode E) : ι → E) = z := by
    ext i
    rw [coe_extensionCodeEquivPiOfBasis_symm]
    exact b.sum_repr (z i)
  exact heq ▸ hmem

private lemma linearIndependent_iff_forall_exists_dual {F E : Type*} [Field F] [Field E]
    [Algebra F E] {r : ℕ} (α : Fin r → E) :
    LinearIndependent F α ↔
      ∀ y : Fin r → F, ∃ φ : Module.Dual F E, ∀ j : Fin r, φ (α j) = y j := by
  constructor
  · intro hli y
    let S : Submodule F E := Submodule.span F (Set.range α)
    let b : Module.Basis (Fin r) F S := Module.Basis.span hli
    refine ⟨Subspace.dualLift S (b.constr F y), fun j ↦ ?_⟩
    have hmem : α j ∈ S := Submodule.subset_span ⟨j, rfl⟩
    rw [Subspace.dualLift_of_mem hmem, (Module.Basis.span_apply hli j).symm,
      Module.Basis.constr_basis]
  · intro h
    rw [Fintype.linearIndependent_iff]
    intro c hc j₀
    obtain ⟨φ, hφ⟩ := h (fun j ↦ if j = j₀ then 1 else 0)
    have hsum : φ (∑ j : Fin r, c j • α j) = 0 := by rw [hc, map_zero]
    rw [map_sum] at hsum
    simpa [map_smul, smul_eq_mul, hφ] using hsum

private lemma evalSubcode_eq_iff_linearIndependent {F E ι : Type*} [Field F] [Field E]
    [Algebra F E] [Finite ι] (W : LinearCode F ι)
    (α : Fin (Module.finrank F W) → E) :
    evalSubcode (F := F) ((W.extensionCodeEquivPi E).symm α).val = W ↔ LinearIndependent F α := by
  let b := Module.finBasis F W
  let z := ((W.extensionCodeEquivPi E).symm α).val
  have hle : evalSubcode (F := F) z ≤ W :=
    evalSubcode_le_of_mem_extensionCode ((W.extensionCodeEquivPi E).symm α).property
  have hlin (φ : Module.Dual F E) :
      evalSubcodeLinearMap z φ = (b.equivFun.symm fun j ↦ φ (α j)).val := by
    have hz_eq : z = ∑ j, α j • (algebraMap F E ∘ (b j).val) :=
      val_extensionCodeEquivPi_symm E W α
    ext i
    rw [evalSubcodeLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hz_eq, Finset.sum_apply, map_sum,
      Module.Basis.equivFun_symm_apply, Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change φ (α j * algebraMap F E ((b j).val i)) = φ (α j) * (b j).val i
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  rw [le_antisymm_iff, and_iff_right hle, linearIndependent_iff_forall_exists_dual]
  constructor
  · intro hWle y
    obtain ⟨φ, hφ⟩ := hWle (b.equivFun.symm y).property
    exact ⟨φ, fun j ↦
      congrFun (b.equivFun.symm.injective (Subtype.ext ((hlin φ).symm.trans hφ))) j⟩
  · intro hdual x hx
    obtain ⟨φ, hφ⟩ := hdual (b.equivFun ⟨x, hx⟩)
    refine ⟨φ, ?_⟩
    have hfun : (fun j ↦ φ (α j)) = b.equivFun ⟨x, hx⟩ := funext hφ
    rw [hlin φ, hfun, b.equivFun.symm_apply_apply]

private noncomputable def evalSubcodeFiberEquiv {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Module.Finite F E] [Finite ι] {C W : LinearCode F ι} (hWC : W ≤ C) :
    {z : C.extensionCode E // evalSubcode (F := F) z.val = W} ≃
      {α : Fin (Module.finrank F W) → E // LinearIndependent F α} where
  toFun z :=
    ⟨W.extensionCodeEquivPi E ⟨z.val.val, mem_extensionCode_of_evalSubcode_le
        (le_of_eq z.property)⟩,
      (evalSubcode_eq_iff_linearIndependent W _).mp <| by
        simpa [(W.extensionCodeEquivPi E).symm_apply_apply] using z.property⟩
  invFun α :=
    let w := (W.extensionCodeEquivPi E).symm α.val
    ⟨⟨w.val, extensionCode_mono E hWC w.property⟩,
      (evalSubcode_eq_iff_linearIndependent W α.val).mpr α.property⟩
  left_inv z :=
    Subtype.ext (Subtype.ext (by simp [(W.extensionCodeEquivPi E).symm_apply_apply]))
  right_inv α :=
    Subtype.ext (funext fun j ↦ by simp [(W.extensionCodeEquivPi E).apply_symm_apply])

private lemma linearIndependent_snoc_iff {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    {r : ℕ} (α : Fin r → E) (x : E) :
    LinearIndependent F (Fin.snoc α x) ↔
      LinearIndependent F α ∧ x ∉ Submodule.span F (Set.range α) := by
  constructor
  · intro h
    have hα : LinearIndependent F α := by
      simpa [Function.comp_def] using h.comp Fin.castSucc (Fin.castSucc_injective r)
    refine ⟨hα, fun hx ↦ ?_⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx
    let d : Fin (r + 1) → F := Fin.snoc c (-1 : F)
    have hsum : ∑ i : Fin (r + 1), d i • (Fin.snoc α x : Fin (r + 1) → E) i = 0 := by
      rw [Fin.sum_univ_castSucc]; simp [d, hc]
    have hd := (Fintype.linearIndependent_iff.mp h) d hsum (Fin.last r)
    simp [d] at hd
  · rintro ⟨hα, hx⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_castSucc] at hc
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
    have hlast : c (Fin.last r) = 0 := by
      by_contra h0
      have hx_mem : x ∈ Submodule.span F (Set.range α) := by
        have hmul := congrArg (fun v ↦ (c (Fin.last r))⁻¹ • v) hc
        simp only [smul_add, smul_zero, smul_smul, inv_mul_cancel₀ h0, one_smul] at hmul
        rw [eq_neg_of_add_eq_zero_right hmul]
        exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))))
      exact hx hx_mem
    have hinit : ∑ j : Fin r, c j.castSucc • α j = 0 := by simpa [hlast] using hc
    exact Fin.lastCases hlast (Fintype.linearIndependent_iff.mp hα (fun j ↦ c j.castSucc) hinit)

private lemma card_linearIndependent_fin {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (r : ℕ) :
    Nat.card {α : Fin r → E // LinearIndependent F α} =
      ∏ i ∈ Finset.range r, (Fintype.card E - Fintype.card F ^ i) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  induction r with
  | zero =>
    have huniv : (Finset.univ.filter fun α : Fin 0 → E ↦ LinearIndependent F α) = Finset.univ := by
      ext α; simp
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero,
      Finset.prod_range_zero]
  | succ r ih =>
    let e : (Fin r → E) × E ≃ (Fin (r + 1) → E) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun β ↦ (fun j ↦ β j.castSucc, β (Fin.last r))
        left_inv := fun p ↦ Prod.ext (funext fun j ↦ by simp) (by simp)
        right_inv := fun β ↦ funext (Fin.lastCases (by simp) (by simp)) }
    let P : Finset ((Fin r → E) × E) :=
      Finset.univ.filter fun p ↦ LinearIndependent F p.1 ∧ p.2 ∉ Submodule.span F (Set.range p.1)
    have hcard_eq : (Finset.univ.filter fun β : Fin (r + 1) → E ↦ LinearIndependent F β).card =
        P.card := by
      refine Finset.card_equiv e.symm fun β ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, e, Equiv.coe_fn_symm_mk]
      have hβ : Fin.snoc (fun j ↦ β j.castSucc) (β (Fin.last r)) = β :=
        funext (Fin.lastCases (by simp) (by simp))
      conv_lhs => rw [← hβ]
      exact linearIndependent_snoc_iff (F := F) (fun j ↦ β j.castSucc) (β (Fin.last r))
    let S := Finset.univ.filter fun α : Fin r → E ↦ LinearIndependent F α
    have hP_fib : P.card =
        ∑ α ∈ S, (Finset.univ.filter fun x : E ↦ x ∉ Submodule.span F (Set.range α)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := P) (t := S)
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩)]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
      · intro p hp
        have h1 : p.1 = α := (Finset.mem_filter.mp hp).2
        have hx := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ hx⟩
      · intro p₁ hp₁ p₂ hp₂ h2
        exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h2
      · intro x hx
        exact ⟨(α, x), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hα).2, (Finset.mem_filter.mp hx).2⟩, rfl⟩, rfl⟩
    have hterm : ∀ α ∈ S,
        (Finset.univ.filter fun x : E ↦ x ∉ Submodule.span F (Set.range α)).card =
          Fintype.card E - Fintype.card F ^ r := by
      intro α hα
      let sα : Finset E := Finset.univ.filter fun x ↦ x ∈ Submodule.span F (Set.range α)
      have hsα_compl : (Finset.univ.filter fun x : E ↦ x ∉ Submodule.span F (Set.range α)) =
          Finset.univ \ sα := by ext x; simp [sα]
      have hsα_card : sα.card = Fintype.card F ^ r := by
        have hset : (sα : Set E) = (Submodule.span F (Set.range α) : Set E) := by ext x; simp [sα]
        have hcoe : sα.card = Nat.card (Submodule.span F (Set.range α)) := by
          rw [← Set.ncard_coe_finset, hset, ← Nat.card_coe_set_eq]; rfl
        have hdim : Module.finrank F (Submodule.span F (Set.range α)) = r := by
          rw [finrank_span_eq_card (Finset.mem_filter.mp hα).2, Fintype.card_fin]
        rw [hcoe, Module.natCard_eq_pow_finrank (K := F), hdim, Nat.card_eq_fintype_card]
      rw [hsα_compl, Finset.card_sdiff_of_subset (Finset.subset_univ sα), Finset.card_univ,
        hsα_card]
    rw [hcard_eq, hP_fib, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, ih,
      Finset.prod_range_succ]

/-- **Jurrius's higher-weight-count identity** (extension-code form): for every linear code
`C : LinearCode F ι` over a finite field `F`, finite field extension `E / F`, finite coordinate
set `ι`, and weight `w : ℕ`, `(C.extensionCode E : Set (ι → E)).weightDistribution w` equals
$\sum_{r = 0}^{\dim_F \mathcal{C}} A_w^{(r)}(\mathcal{C}) \prod_{i = 0}^{r - 1} (|E| - |F|^i)$. -/
theorem weightDistribution_extensionCode_eq_sum_subcodeSupport {F E ι : Type*}
    [Field F] [Fintype F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E] [Fintype ι]
    (C : LinearCode F ι) (w : ℕ) :
    (C.extensionCode E : Set (ι → E)).weightDistribution w =
      ∑ r ∈ Finset.range (Module.finrank F C + 1),
        Set.ncard {W : LinearCode F ι |
          W ≤ C ∧ Module.finrank F W = r ∧ (TauCeti.subcodeSupport W).ncard = w} *
          ∏ i ∈ Finset.range r, (Fintype.card E - Fintype.card F ^ i) := by
  classical
  let _ : Finite (LinearCode F ι) := Finite.of_injective SetLike.coe SetLike.coe_injective
  let _ : Fintype (LinearCode F ι) := Fintype.ofFinite _
  let Z : Finset (C.extensionCode E) := Finset.univ.filter fun z ↦ hammingNorm z.val = w
  have hZ : (C.extensionCode E : Set (ι → E)).weightDistribution w = Z.card := by
    rw [Set.weightDistribution_eq_card_filter (Set.toFinite _)]
    refine Finset.card_bij (fun x hx ↦ ⟨x, by simpa using (Finset.mem_filter.mp hx).1⟩)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun z hz ↦ ⟨z.val, Finset.mem_filter.mpr ⟨by simp, (Finset.mem_filter.mp hz).2⟩, rfl⟩)
  let subcodes : Finset (LinearCode F ι) :=
    Finset.univ.filter fun W ↦ W ≤ C ∧ (TauCeti.subcodeSupport W).ncard = w
  have hmaps : ∀ z ∈ Z, evalSubcode (F := F) z.val ∈ subcodes := by
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, evalSubcode_le_of_mem_extensionCode
        z.property, ?_⟩
    rw [← hammingNorm_eq_ncard_subcodeSupport_evalSubcode (F :=
        F) z.val, (Finset.mem_filter.mp hz).2]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun z : C.extensionCode E ↦ evalSubcode (F := F) z.val) (s := Z) (t := subcodes) hmaps
  have hfiber_card : ∀ W ∈ subcodes,
      (Z.filter fun z ↦ evalSubcode (F := F) z.val = W).card =
        ∏ i ∈ Finset.range (Module.finrank F W), (Fintype.card E - Fintype.card F ^ i) := by
    intro W hW
    obtain ⟨hWC, hsupp⟩ := (Finset.mem_filter.mp hW).2
    have hfilt : Z.filter (fun z ↦ evalSubcode (F := F) z.val = W) =
        Finset.univ.filter fun z : C.extensionCode E ↦ evalSubcode (F := F) z.val = W := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Z]
      refine ⟨fun h ↦ h.2, fun hzW ↦ ⟨?_, hzW⟩⟩
      rw [hammingNorm_eq_ncard_subcodeSupport_evalSubcode (F := F) z.val, hzW, hsupp]
    rw [hfilt, ← card_linearIndependent_fin (F := F) (E := E) (Module.finrank F W),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij
      (fun z hz ↦ (evalSubcodeFiberEquiv hWC ⟨z, (Finset.mem_filter.mp hz).2⟩).val)
      (fun z hz ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (evalSubcodeFiberEquiv hWC ⟨z, (Finset.mem_filter.mp hz).2⟩).property⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val ((evalSubcodeFiberEquiv hWC).injective (Subtype.ext h)))
      (fun α hα ↦ ⟨((evalSubcodeFiberEquiv hWC).symm ⟨α, (Finset.mem_filter.mp hα).2⟩).val,
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,
            ((evalSubcodeFiberEquiv hWC).symm ⟨α, (Finset.mem_filter.mp hα).2⟩).property⟩,
        congrArg Subtype.val ((evalSubcodeFiberEquiv hWC).apply_symm_apply
          ⟨α, (Finset.mem_filter.mp hα).2⟩)⟩)
  have hgroup := Finset.sum_fiberwise_of_maps_to
    (s := subcodes) (t := Finset.range (Module.finrank F C + 1)) (g := fun W ↦ Module.finrank F W)
    (f := fun W ↦ ∏ i ∈ Finset.range (Module.finrank F W), (Fintype.card E - Fintype.card F ^ i))
    (fun W hW ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Submodule.finrank_mono (Finset.mem_filter.mp hW).2.1)))
  rw [hZ, hfib, Finset.sum_congr rfl hfiber_card, ← hgroup]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsum_r :
      (∑ W ∈ subcodes.filter (fun W : LinearCode F ι ↦ Module.finrank F W = r),
        ∏ i ∈ Finset.range (Module.finrank F W), (Fintype.card E - Fintype.card F ^ i)) =
      (subcodes.filter fun W : LinearCode F ι ↦ Module.finrank F W = r).card *
        ∏ i ∈ Finset.range r, (Fintype.card E - Fintype.card F ^ i) := by
    rw [Finset.sum_congr rfl fun W hW ↦ by rw [(Finset.mem_filter.mp hW).2],
      Finset.sum_const, smul_eq_mul]
  rw [hsum_r]
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1; ext W; simp [subcodes]; tauto

/-- **Jurrius's higher-weight-count identity** (degree-`m` form, all `m : ℕ`):
`C.extensionWeightDistribution m w` equals
$\sum_{r = 0}^{\dim_F \mathcal{C}} A_w^{(r)}(\mathcal{C}) \prod_{i = 0}^{r - 1} (|F|^m - |F|^i)$. -/
theorem extensionWeightDistribution_eq_sum_subcodeSupport {F ι : Type*}
    [Field F] [Fintype F] [Fintype ι] (C : LinearCode F ι) (m w : ℕ) :
    C.extensionWeightDistribution m w =
      ∑ r ∈ Finset.range (Module.finrank F C + 1),
        Set.ncard {W : LinearCode F ι |
          W ≤ C ∧ Module.finrank F W = r ∧ (TauCeti.subcodeSupport W).ncard = w} *
          ∏ i ∈ Finset.range r, (Fintype.card F ^ m - Fintype.card F ^ i) := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [extensionWeightDistribution_zero, pow_zero, Finset.sum_eq_single 0]
    · simp only [Finset.prod_range_zero, mul_one]
      have hset : {W : LinearCode F ι |
          W ≤ C ∧ Module.finrank F W = 0 ∧ (TauCeti.subcodeSupport W).ncard = w} =
          if w = 0 then {(⊥ : LinearCode F ι)} else ∅ := by
        ext W
        simp only [Set.mem_ofPred_eq]
        by_cases hw : w = 0
        · subst hw
          simp only [ite_true, Set.mem_singleton_iff]
          exact ⟨fun ⟨_, hdim, _⟩ ↦ Submodule.finrank_eq_zero.mp hdim,
            fun hW ↦ hW ▸ ⟨bot_le, by simp, by simp⟩⟩
        · simp only [hw, ite_false, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, hdim, hsupp⟩
          have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hdim
          subst hbot
          simp at hsupp
          exact hw hsupp.symm
      rw [hset]
      split_ifs <;> simp
    · intro r _ hr0
      have hprod0 : ∏ i ∈ Finset.range r, (1 - Fintype.card F ^ i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hr0)) (by simp)
      rw [hprod0, mul_zero]
    · simp
  · classical
    let _ : NeZero m := ⟨hm⟩
    let E := FiniteField.Extension F (ringChar F) m
    let _ : Fintype E := Fintype.ofFinite E
    have hcardE : Fintype.card E = Fintype.card F ^ m := by
      rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
    have hdim : Module.finrank F E = m := FiniteField.finrank_extension F (ringChar F) m
    rw [← weightDistribution_extensionCode_eq (E := E) C hdim w,
      weightDistribution_extensionCode_eq_sum_subcodeSupport C w, hcardE]

/-- **Polynomial equivalence of Jurrius--Pellikaan and higher-weight extended weight enumerators**
in `MvPolynomial (Fin 3) ℤ` (`X 0` $= X$, `X 1` $= Y$, `X 2` $= U$). -/
theorem extendedWeightEnumerator_eq_sum_subcodeSupport {F ι : Type*}
    [Field F] [Fintype F] [Fintype ι] (C : LinearCode F ι) :
    C.extendedWeightEnumerator =
      ∑ w ∈ Finset.range (Fintype.card ι + 1),
        (∑ r ∈ Finset.range (Module.finrank F C + 1),
          MvPolynomial.C (Set.ncard {W : LinearCode F ι |
            W ≤ C ∧ Module.finrank F W = r ∧ (TauCeti.subcodeSupport W).ncard = w} : ℤ) *
          ∏ i ∈ Finset.range r,
            (MvPolynomial.X 2 - MvPolynomial.C ((Fintype.card F : ℤ) ^ i))) *
        MvPolynomial.X 0 ^ (Fintype.card ι - w) * MvPolynomial.X 1 ^ w := by
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  let R₂ := MvPolynomial (Fin 2) ℤ
  let toPoly : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] Polynomial R₂ :=
    MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
      Polynomial.X]
  let emb : R₂ →ₐ[ℤ] MvPolynomial (Fin 3) ℤ :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]
  let fromPoly : Polynomial R₂ →+* MvPolynomial (Fin 3) ℤ :=
    Polynomial.eval₂RingHom emb.toRingHom (MvPolynomial.X 2)
  have hleft_inv : fromPoly.comp toPoly.toRingHom = RingHom.id (MvPolynomial (Fin 3) ℤ) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [fromPoly, toPoly]
    · intro i
      fin_cases i <;> simp [fromPoly, toPoly, emb, R₂]
  have htoPoly_inj : Function.Injective toPoly := fun p₁ p₂ h ↦ by
    have h' := congrArg fromPoly h
    simpa using (RingHom.congr_fun hleft_inv p₁).symm.trans
      (h'.trans (RingHom.congr_fun hleft_inv p₂))
  have heval_toPoly : ∀ (u : R₂) (P : MvPolynomial (Fin 3) ℤ),
      Polynomial.eval u (toPoly P) =
        MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, u] P := by
    intro u P
    let h₁ : MvPolynomial (Fin 3) ℤ →+* R₂ := (Polynomial.evalRingHom u).comp toPoly.toRingHom
    let h₂ : MvPolynomial (Fin 3) ℤ →+* R₂ :=
      (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, u]).toRingHom
    have heq : h₁ = h₂ := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [h₁, h₂, toPoly]
      · intro i; fin_cases i <;> simp [h₁, h₂, toPoly]
    exact RingHom.congr_fun heq P
  apply htoPoly_inj
  set P := toPoly C.extendedWeightEnumerator
  set Q := toPoly
    (∑ w ∈ Finset.range (Fintype.card ι + 1),
      (∑ r ∈ Finset.range (Module.finrank F C + 1),
        MvPolynomial.C (Set.ncard {W : LinearCode F ι |
          W ≤ C ∧ Module.finrank F W = r ∧ (TauCeti.subcodeSupport W).ncard = w} : ℤ) *
        ∏ i ∈ Finset.range r,
          (MvPolynomial.X 2 - MvPolynomial.C ((q : ℤ) ^ i))) *
      MvPolynomial.X 0 ^ (Fintype.card ι - w) * MvPolynomial.X 1 ^ w)
  let pts : Fin (max P.natDegree Q.natDegree + 1) → R₂ :=
    fun m ↦ MvPolynomial.C ((q : ℤ) ^ (m : ℕ))
  have hpts_inj : Function.Injective pts := by
    intro m₁ m₂ h
    have hpow : (q : ℤ) ^ (m₁ : ℕ) = (q : ℤ) ^ (m₂ : ℕ) :=
      MvPolynomial.C_injective (Fin 2) ℤ h
    have hnat : q ^ (m₁ : ℕ) = q ^ (m₂ : ℕ) := by exact_mod_cast hpow
    exact Fin.ext (Nat.pow_right_injective hq hnat)
  have hprod_cast : ∀ (r m : ℕ),
      ((∏ i ∈ Finset.range r, (q ^ m - q ^ i) : ℕ) : ℤ) =
        ∏ i ∈ Finset.range r, ((q : ℤ) ^ m - (q : ℤ) ^ i) := by
    intro r m
    rcases le_or_gt r m with hrm | hmr
    · push_cast
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := (Finset.mem_range.mp hi).le.trans hrm
      rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega : 1 ≤ q) him), Nat.cast_pow, Nat.cast_pow]
    · have hnat0 : ∏ i ∈ Finset.range r, (q ^ m - q ^ i) = 0 :=
        Finset.prod_eq_zero (f := fun i ↦ q ^ m - q ^ i) (Finset.mem_range.mpr hmr) (Nat.sub_self _)
      have hint0 : ∏ i ∈ Finset.range r, ((q : ℤ) ^ m - (q : ℤ) ^ i) = 0 :=
        Finset.prod_eq_zero (f := fun i ↦ (q : ℤ) ^ m - (q : ℤ) ^ i)
          (Finset.mem_range.mpr hmr) (sub_self _)
      rw [hnat0, Nat.cast_zero, hint0]
  refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq P Q hpts_inj (fun m ↦ ?_) ?_
  · rw [heval_toPoly, heval_toPoly, aeval_pow_card_extendedWeightEnumerator C (m : ℕ)]
    simp only [pts, map_sum, map_mul, map_prod, map_sub, map_pow, aeval_X, aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.algebraMap_eq]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    congr 2
    rw [extensionWeightDistribution_eq_sum_subcodeSupport C (m : ℕ) w, Nat.cast_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Nat.cast_mul, hprod_cast r (m : ℕ), map_mul, map_prod]
    simp only [map_sub, map_pow, q]
    rfl
  · rw [Fintype.card_fin]
    exact Nat.lt_succ_self _

end HigherWeightExpansion

end TauCeti.LinearCode
