module

public import TauCeti.FieldTheory.RatFunc.Mobius

import TauCeti.FieldTheory.RatFunc.NumDenom
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Center.FinTwo

/-!
# Transpose-Möbius Action and Bruhat Cell Decomposition of `Aut(K(X)/K)`

This module develops two complementary descriptions of the $K$-automorphism group
$\mathrm{Aut}_K(K(X))$ of the univariate rational function field $K(X)$ over an arbitrary field $K$,
building on the Möbius action on `RatFunc K`:

1. **Transpose-Möbius homomorphism without inversion**: composing
   `Matrix.GeneralLinearGroup.mobiusAut` with `Matrix.GeneralLinearGroup.transposeMulEquiv` cancels
   the two contravariant reversals into a covariant surjective group homomorphism
   `RatFunc.mobiusTransposeAutHom : GL (Fin 2) K →* (RatFunc K ≃ₐ[K] RatFunc K)` with kernel
   `Subgroup.center (GL (Fin 2) K)`, descending to the group isomorphism
   `RatFunc.pglTransposeEquivAlgEquiv : PGL(2, K) ≃* (RatFunc K ≃ₐ[K] RatFunc K)`.
2. **Choice-free Bruhat cell decomposition**: reading off the canonical normalized numerator
   `(σ X).num` and monic denominator `(σ X).denom` produces an explicit bijection
   `RatFunc.autEquivAffineSumFrac` decomposing $\mathrm{Aut}_K(K(X))$ into the affine cell
   $\{(a, b) \in K^2 \mid a \ne 0\}$ (automorphisms $X \mapsto a X + b$) and the big fractional cell
   $\{(a, b, d) \in K^3 \mid a d \ne b\}$ (automorphisms $X \mapsto (a X + b)/(X + d)$), yielding
   the factored finite-field cardinality $(q + 1) q (q - 1)$, Bruhat cell summation splitting, and
   explicit evaluations on translations and inversion.

## Main declarations

- `RatFunc.mobiusTransposeAutHom`, `RatFunc.mobiusTransposeAutHom_def`,
  `RatFunc.mobiusTransposeAutHom_apply_X`, `RatFunc.ker_mobiusTransposeAutHom`,
  `RatFunc.mobiusTransposeAutHom_surjective`, `RatFunc.pglTransposeEquivAlgEquiv`,
  `RatFunc.pglTransposeEquivAlgEquiv_mk`: inversion-free transpose-Möbius homomorphism
  $\mathrm{GL}_2(K) \to \mathrm{Aut}_K(K(X))$, its kernel and surjectivity, and the induced
  isomorphism $\mathrm{PGL}_2(K) \xrightarrow{\sim} \mathrm{Aut}_K(K(X))$.
- `RatFunc.autEquivAffineSumFrac`, `RatFunc.autEquivAffineSumFrac_symm_inl_apply_X`,
  `RatFunc.autEquivAffineSumFrac_symm_inr_apply_X`,
  `RatFunc.autEquivAffineSumFrac_apply_eq_inl_iff`,
  `RatFunc.autEquivAffineSumFrac_apply_eq_inr_iff`: explicit choice-free Bruhat cell equivalence
  between $\mathrm{Aut}_K(K(X))$ and the disjoint union of the affine and fractional cells.
- `RatFunc.card_algEquiv_eq_mul`, `RatFunc.sum_aut_apply_X`: factored finite-field order
  $(q + 1) q (q - 1)$ and Bruhat cell decomposition of sums over $\mathrm{Aut}_K(K(X))$.
- `RatFunc.autEquivAffineSumFrac_translationAut`,
  `RatFunc.autEquivAffineSumFrac_branchPointAut_swap_zero_two`: explicit Bruhat cell images of
  translations $X \mapsto X + b$ and the inversion $X \mapsto X^{-1}$ over an arbitrary field $K$.
-/

public section

open scoped MatrixGroups Polynomial

namespace RatFunc

open TauCeti.RatFunc

section TransposeMobius

open Matrix.GeneralLinearGroup

variable {K : Type*} [Field K]

/-- The inversion-free transpose-Möbius homomorphism $\mathrm{GL}_2(K) \to \mathrm{Aut}_K(K(X))$
sending $A = \begin{pmatrix} a & c \\ b & d \end{pmatrix}$ to the automorphism
$X \mapsto (a X + b) / (c X + d)$ attached to $A^\top$. Composing the contravariant transpose
equivalence with the contravariant substitution action yields a covariant group homomorphism. -/
noncomputable def mobiusTransposeAutHom : GL (Fin 2) K →* (RatFunc K ≃ₐ[K] RatFunc K) where
  toFun A := mobiusAut (transposeMulEquiv (Fin 2) A).unop
  map_one' := algEquiv_ext (by simp)
  map_mul' A B := algEquiv_ext (by
    rw [AlgEquiv.mul_apply, mobiusAut_X, mobiusAut_X, mobiusAut_mobius, map_mul,
      MulOpposite.unop_mul])

/-- Definitional unfolding of `RatFunc.mobiusTransposeAutHom`. -/
theorem mobiusTransposeAutHom_def (A : GL (Fin 2) K) :
    mobiusTransposeAutHom A = mobiusAut (transposeMulEquiv (Fin 2) A).unop := by
  rfl

/-- Evaluation of `RatFunc.mobiusTransposeAutHom A` at the indeterminate $X$. -/
@[simp, grind =]
theorem mobiusTransposeAutHom_apply_X (A : GL (Fin 2) K) :
    mobiusTransposeAutHom A X =
      mobiusOf ((A : Matrix (Fin 2) (Fin 2) K) 0 0) ((A : Matrix (Fin 2) (Fin 2) K) 1 0)
        ((A : Matrix (Fin 2) (Fin 2) K) 0 1) ((A : Matrix (Fin 2) (Fin 2) K) 1 1) := by
  rw [mobiusTransposeAutHom_def, mobiusAut_X, mobius_def, coe_unop_transposeMulEquiv]
  rfl

/-- The kernel of `RatFunc.mobiusTransposeAutHom` is the center of $\mathrm{GL}_2(K)$, consisting
of the nonzero scalar matrices. -/
theorem ker_mobiusTransposeAutHom :
    (mobiusTransposeAutHom : GL (Fin 2) K →* (RatFunc K ≃ₐ[K] RatFunc K)).ker =
      Subgroup.center (GL (Fin 2) K) := by
  ext A
  rw [MonoidHom.mem_ker, mobiusTransposeAutHom_def, mobiusAut_eq_one_iff,
    mem_center_iff_entries, mem_center_iff_entries, coe_unop_transposeMulEquiv]
  simp only [Matrix.transpose_apply]
  tauto

/-- Every $K$-automorphism of $K(X)$ lies in the image of `RatFunc.mobiusTransposeAutHom`. -/
theorem mobiusTransposeAutHom_surjective :
    Function.Surjective
      (mobiusTransposeAutHom : GL (Fin 2) K →* (RatFunc K ≃ₐ[K] RatFunc K)) := by
  intro σ
  obtain ⟨a, b, c, d, hdet, hf⟩ := exists_mobiusOf_eq_of_adjoin_eq_top (adjoin_apply_X_eq_top σ)
  let M : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => c
    | 1, 0 => b
    | 1, 1 => d
  have hdetM : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simpa [M, mul_comm c b] using hdet
  refine ⟨mkOfDetNeZero M hdetM, algEquiv_ext ?_⟩
  rw [mobiusTransposeAutHom_apply_X]
  simpa [M] using hf

/-- The group isomorphism $\mathrm{PGL}_2(K) \xrightarrow{\sim} \mathrm{Aut}_K(K(X))$ induced by
the inversion-free transpose-Möbius homomorphism `RatFunc.mobiusTransposeAutHom`. -/
noncomputable def pglTransposeEquivAlgEquiv : PGL(2, K) ≃* (RatFunc K ≃ₐ[K] RatFunc K) :=
  (QuotientGroup.quotientMulEquivOfEq ker_mobiusTransposeAutHom.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ mobiusTransposeAutHom_surjective)

/-- Evaluating `RatFunc.pglTransposeEquivAlgEquiv` on the projective class of a matrix recovers
`RatFunc.mobiusTransposeAutHom`. -/
@[simp, grind =]
theorem pglTransposeEquivAlgEquiv_mk (A : GL (Fin 2) K) :
    pglTransposeEquivAlgEquiv (Matrix.ProjGenLinGroup.mk A) = mobiusTransposeAutHom A := by
  rfl

end TransposeMobius

section BruhatCell

variable {K : Type*} [Field K]

/-- Normalized numerator and denominator of a generator $f \in K(X)$ satisfy
$\max(\deg(f.\mathrm{num}), \deg(f.\mathrm{denom})) = 1$. -/
private lemma max_natDegree_num_denom_eq_one (σ : RatFunc K ≃ₐ[K] RatFunc K) :
    max (σ X).num.natDegree (σ X).denom.natDegree = 1 := by
  rw [← finrank_eq_max_natDegree (σ X)]
  exact IntermediateField.finrank_eq_one_iff_eq_top.mpr (adjoin_apply_X_eq_top σ)

/-- For any automorphism $\sigma$ of $K(X)$ with constant monic denominator, the denominator is $1$
and the degree-$1$ coefficient of $(\sigma X).\mathrm{num}$ is nonzero. -/
private lemma affine_cell_data (σ : RatFunc K ≃ₐ[K] RatFunc K)
    (hd : (σ X).denom.natDegree = 0) :
    (σ X).denom = 1 ∧ (σ X).num.coeff 1 ≠ 0 := by
  have hden_one : (σ X).denom = 1 :=
    Polynomial.eq_one_of_monic_natDegree_zero (monic_denom (σ X)) hd
  have hmax := max_natDegree_num_denom_eq_one σ
  rw [hd, max_eq_left (Nat.zero_le _)] at hmax
  have hnum_ne : (σ X).num ≠ 0 := fun h0 ↦ by simp [h0] at hmax
  have ha : (σ X).num.coeff 1 ≠ 0 := by
    rw [← hmax]
    exact Polynomial.leadingCoeff_ne_zero.mpr hnum_ne
  exact ⟨hden_one, ha⟩

/-- For any automorphism $\sigma$ of $K(X)$ with nonconstant monic denominator, the denominator has
degree $1$ (hence leading coefficient $1$) and $a d \ne b$ where
$(\sigma X).\mathrm{num} = a X + b$ and $(\sigma X).\mathrm{denom} = X + d$. -/
private lemma frac_cell_data (σ : RatFunc K ≃ₐ[K] RatFunc K)
    (hd : (σ X).denom.natDegree ≠ 0) :
    (σ X).denom.natDegree = 1 ∧
      (σ X).denom.coeff 1 = 1 ∧
      (σ X).num.coeff 1 * (σ X).denom.coeff 0 ≠ (σ X).num.coeff 0 := by
  have hmax := max_natDegree_num_denom_eq_one σ
  have hnumle : (σ X).num.natDegree ≤ 1 := le_of_max_le_left hmax.le
  have hdenle : (σ X).denom.natDegree ≤ 1 := le_of_max_le_right hmax.le
  have hd1 : (σ X).denom.natDegree = 1 := by omega
  have hc1 : (σ X).denom.coeff 1 = 1 := by
    rw [← hd1]
    exact (monic_denom (σ X)).leadingCoeff
  set a := (σ X).num.coeff 1
  set b := (σ X).num.coeff 0
  set d := (σ X).denom.coeff 0
  have hnum : (σ X).num = Polynomial.C a * Polynomial.X + Polynomial.C b :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hnumle
  have hden : (σ X).denom = Polynomial.X + Polynomial.C d := by
    have h := Polynomial.eq_X_add_C_of_natDegree_le_one hdenle
    rw [hc1, map_one, one_mul] at h
    exact h
  have hdet : a * d ≠ b := by
    intro heq
    have hkey : (σ X).num = Polynomial.C a * (σ X).denom := by
      rw [hnum, hden, mul_add, ← map_mul, heq]
    have hdvd : (σ X).denom ∣ (σ X).num := ⟨Polynomial.C a, by rw [hkey, mul_comm]⟩
    have hunit : IsUnit (σ X).denom := (isCoprime_num_denom (σ X)).symm.isUnit_of_dvd' dvd_rfl hdvd
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    omega
  exact ⟨hd1, hc1, hdet⟩

/-- Explicit algebraic rewriting of a linear polynomial $a X + b$ as a Möbius fraction with
$(c, d) = (0, 1)$. -/
private lemma mobiusOf_affine (a b : K) :
    mobiusOf a b 0 1 = C a * X + C b := by
  simp [mobiusOf_def]

/-- Explicit algebraic rewriting of a monic-denominator Möbius fraction with $c = 1$. -/
private lemma mobiusOf_frac (a b d : K) :
    mobiusOf a b 1 d = (C a * X + C b) / (X + C d) := by
  simp [mobiusOf_def]

/-- Normalized numerator and denominator of an affine image $a X + b$. -/
private lemma num_denom_affine (a b : K) :
    (C a * X + C b : RatFunc K).num = Polynomial.C a * Polynomial.X + Polynomial.C b ∧
      (C a * X + C b : RatFunc K).denom = 1 := by
  refine (num_eq_and_denom_eq_iff_eq_div isCoprime_one_right Polynomial.monic_one).mpr ?_
  simp [map_add, map_mul, algebraMap_C, algebraMap_X]

/-- Normalized numerator and denominator of a fractional image $(a X + b) / (X + d)$ with
$a d \ne b$. -/
private lemma num_denom_frac {a b d : K} (h : a * d ≠ b) :
    ((C a * X + C b) / (X + C d) : RatFunc K).num = Polynomial.C a * Polynomial.X + Polynomial.C b ∧
      ((C a * X + C b) / (X + C d) : RatFunc K).denom = Polynomial.X + Polynomial.C d := by
  have hmonic : (Polynomial.X + Polynomial.C d : K[X]).Monic := by
    simpa [sub_eq_add_neg, map_neg] using Polynomial.monic_X_sub_C (-d)
  have hcop : IsCoprime (Polynomial.C a * Polynomial.X + Polynomial.C b)
      (Polynomial.X + Polynomial.C d) := by
    have hdiff : b - a * d ≠ 0 := sub_ne_zero.mpr h.symm
    refine ⟨Polynomial.C (b - a * d)⁻¹, -(Polynomial.C ((b - a * d)⁻¹ * a)), ?_⟩
    have h1 : (b - a * d)⁻¹ * (b - a * d) = 1 := inv_mul_cancel₀ hdiff
    calc
      Polynomial.C (b - a * d)⁻¹ * (Polynomial.C a * Polynomial.X + Polynomial.C b) +
          -(Polynomial.C ((b - a * d)⁻¹ * a)) * (Polynomial.X + Polynomial.C d)
        = Polynomial.C ((b - a * d)⁻¹ * (b - a * d)) := by
            simp only [map_mul, map_sub]
            ring
      _ = 1 := by rw [h1, map_one]
  refine (num_eq_and_denom_eq_iff_eq_div hcop hmonic).mpr ?_
  simp [map_add, map_mul, algebraMap_C, algebraMap_X]

/-- **Choice-free Bruhat cell equivalence on `Aut(K(X)/K)`**: every $K$-automorphism $\sigma$ of
$K(X)$ is uniquely parameterized without choice by reading off the coefficients of the canonical
reduced numerator $(\sigma X).\mathrm{num}$ and monic denominator $(\sigma X).\mathrm{denom}$,
yielding a bijection with the disjoint union of the affine cell
$\{(a, b) \in K^2 \mid a \ne 0\}$ (representing $X \mapsto a X + b$) and the big fractional cell
$\{(a, b, d) \in K^3 \mid a d \ne b\}$ (representing $X \mapsto (a X + b) / (X + d)$). -/
noncomputable def autEquivAffineSumFrac :
    (RatFunc K ≃ₐ[K] RatFunc K) ≃
      {p : K × K // p.1 ≠ 0} ⊕ {p : K × K × K // p.1 * p.2.2 ≠ p.2.1} where
  toFun σ :=
    if hd : (σ X).denom.natDegree = 0 then
      Sum.inl ⟨((σ X).num.coeff 1, (σ X).num.coeff 0), (affine_cell_data σ hd).2⟩
    else
      Sum.inr ⟨((σ X).num.coeff 1, (σ X).num.coeff 0, (σ X).denom.coeff 0),
        (frac_cell_data σ hd).2.2⟩
  invFun
    | Sum.inl p => mobiusAutOf (a := p.val.1) (b := p.val.2) (c := 0) (d := 1)
        (by simpa using p.property)
    | Sum.inr p =>
        mobiusAutOf (a := p.val.1) (b := p.val.2.1) (c := 1) (d := p.val.2.2) (by
          simpa [sub_ne_zero] using p.property)
  left_inv σ := by
    set a := (σ X).num.coeff 1
    set b := (σ X).num.coeff 0
    set d := (σ X).denom.coeff 0
    by_cases hd : (σ X).denom.natDegree = 0
    · simp only [hd, ↓reduceDIte]
      refine algEquiv_ext ?_
      rw [mobiusAutOf_X, mobiusOf_affine]
      have hmax := max_natDegree_num_denom_eq_one σ
      have hnum : (σ X).num = Polynomial.C a * Polynomial.X + Polynomial.C b :=
        Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_max_le_left hmax.le)
      have hden1 := (affine_cell_data σ hd).1
      calc
        C a * X + C b = algebraMap K[X] (RatFunc K) (Polynomial.C a * Polynomial.X + Polynomial.C b)
            := by simp [map_add, map_mul, algebraMap_C, algebraMap_X]
        _ = algebraMap K[X] (RatFunc K) (σ X).num / algebraMap K[X] (RatFunc K) (σ X).denom
            := by rw [← hnum, hden1, map_one, div_one]
        _ = σ X := num_div_denom (σ X)
    · simp only [hd, ↓reduceDIte]
      refine algEquiv_ext ?_
      rw [mobiusAutOf_X, mobiusOf_frac]
      have hmax := max_natDegree_num_denom_eq_one σ
      have hnum : (σ X).num = Polynomial.C a * Polynomial.X + Polynomial.C b :=
        Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_max_le_left hmax.le)
      have hc1 := (frac_cell_data σ hd).2.1
      have hden : (σ X).denom = Polynomial.X + Polynomial.C d := by
        have h := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_max_le_right hmax.le)
        rw [hc1, map_one, one_mul] at h
        exact h
      calc
        (C a * X + C b) / (X + C d) =
            algebraMap K[X] (RatFunc K) (Polynomial.C a * Polynomial.X + Polynomial.C b) /
              algebraMap K[X] (RatFunc K) (Polynomial.X + Polynomial.C d)
            := by simp [map_add, map_mul, algebraMap_C, algebraMap_X]
        _ = algebraMap K[X] (RatFunc K) (σ X).num / algebraMap K[X] (RatFunc K) (σ X).denom
            := by rw [← hnum, ← hden]
        _ = σ X := num_div_denom (σ X)
  right_inv x := by
    rcases x with ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b, d⟩, habd⟩
    · have hX : mobiusAutOf (a := a) (b := b) (c := 0) (d := 1) (by simpa using hab) X =
          C a * X + C b := by
        rw [mobiusAutOf_X, mobiusOf_affine]
      obtain ⟨hnum, hden⟩ := num_denom_affine a b
      have hdeg0 : (mobiusAutOf (a := a) (b := b) (c := 0) (d := 1)
          (by simpa using hab) X).denom.natDegree = 0 := by
        rw [hX, hden, Polynomial.natDegree_one]
      simp only [hdeg0, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq]
      rw [hX, hnum]
      simp
    · have hX : mobiusAutOf (a := a) (b := b) (c := 1) (d := d)
          (by simpa [sub_ne_zero] using habd) X = (C a * X + C b) / (X + C d) := by
        rw [mobiusAutOf_X, mobiusOf_frac]
      obtain ⟨hnum, hden⟩ := num_denom_frac habd
      have hdeg_ne : (mobiusAutOf (a := a) (b := b) (c := 1) (d := d)
          (by simpa [sub_ne_zero] using habd) X).denom.natDegree ≠ 0 := by
        rw [hX, hden]
        have hdeg1 : (Polynomial.X + Polynomial.C d : K[X]).natDegree = 1 := by
          simp
        rw [hdeg1]
        exact one_ne_zero
      simp only [hdeg_ne, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq]
      rw [hX, hnum, hden]
      simp

/-- Evaluation at $X$ of the inverse Bruhat equivalence on the affine cell `Sum.inl p`. -/
@[simp, grind =]
theorem autEquivAffineSumFrac_symm_inl_apply_X (p : {p : K × K // p.1 ≠ 0}) :
    (autEquivAffineSumFrac.symm (Sum.inl p)) X = C p.val.1 * X + C p.val.2 := by
  change mobiusAutOf (a := p.val.1) (b := p.val.2) (c := 0) (d := 1)
    (by simpa using p.property) X = _
  rw [mobiusAutOf_X, mobiusOf_affine]

/-- Evaluation at $X$ of the inverse Bruhat equivalence on the fractional cell `Sum.inr p`. -/
@[simp, grind =]
theorem autEquivAffineSumFrac_symm_inr_apply_X (p : {p : K × K × K // p.1 * p.2.2 ≠ p.2.1}) :
    (autEquivAffineSumFrac.symm (Sum.inr p)) X =
      (C p.val.1 * X + C p.val.2.1) / (X + C p.val.2.2) := by
  change mobiusAutOf (a := p.val.1) (b := p.val.2.1) (c := 1) (d := p.val.2.2)
    (by simpa [sub_ne_zero] using p.property) X = _
  rw [mobiusAutOf_X, mobiusOf_frac]

/-- Characterization of the affine Bruhat cell: `autEquivAffineSumFrac σ = Sum.inl p` if and only
if $\sigma(X) = a X + b$. -/
theorem autEquivAffineSumFrac_apply_eq_inl_iff (σ : RatFunc K ≃ₐ[K] RatFunc K)
    (p : {p : K × K // p.1 ≠ 0}) :
    autEquivAffineSumFrac σ = Sum.inl p ↔ σ X = C p.val.1 * X + C p.val.2 := by
  rw [← Equiv.eq_symm_apply]
  refine ⟨fun h ↦ by rw [h, autEquivAffineSumFrac_symm_inl_apply_X], fun h ↦ algEquiv_ext ?_⟩
  rw [h, autEquivAffineSumFrac_symm_inl_apply_X]

/-- Characterization of the big fractional Bruhat cell: `autEquivAffineSumFrac σ = Sum.inr p` if
and only if $\sigma(X) = (a X + b) / (X + d)$. -/
theorem autEquivAffineSumFrac_apply_eq_inr_iff (σ : RatFunc K ≃ₐ[K] RatFunc K)
    (p : {p : K × K × K // p.1 * p.2.2 ≠ p.2.1}) :
    autEquivAffineSumFrac σ = Sum.inr p ↔
      σ X = (C p.val.1 * X + C p.val.2.1) / (X + C p.val.2.2) := by
  rw [← Equiv.eq_symm_apply]
  refine ⟨fun h ↦ by rw [h, autEquivAffineSumFrac_symm_inr_apply_X], fun h ↦ algEquiv_ext ?_⟩
  rw [h, autEquivAffineSumFrac_symm_inr_apply_X]

end BruhatCell

section FiniteCardAndSum

/-- Factored cardinality of $\mathrm{Aut}_K(K(X))$ over a finite field $K$ of order $q$:
$\lvert \mathrm{Aut}_K(K(X)) \rvert = (q + 1) q (q - 1)$. -/
theorem card_algEquiv_eq_mul {K : Type*} [Field K] [Fintype K] :
    Nat.card (RatFunc K ≃ₐ[K] RatFunc K) =
      (Fintype.card K + 1) * Fintype.card K * (Fintype.card K - 1) := by
  rw [card_algEquiv, Nat.card_eq_fintype_card]
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card K = m + 2 :=
    ⟨Fintype.card K - 2, by have hcard := Fintype.one_lt_card (α := K); omega⟩
  rw [hm]
  have hsub : m + 2 - 1 = m + 1 := by omega
  have hcube : (m + 2) ^ 3 = (m + 2 + 1) * (m + 2) * (m + 2 - 1) + (m + 2) := by
    rw [hsub]
    ring
  omega

/-- Bruhat cell decomposition of a finite sum $\sum_{\sigma \in \mathrm{Aut}_K(K(X))} f(\sigma(X))$
over a finite field $K$ into the affine cell sum over $\{(a, b) \in K^2 \mid a \ne 0\}$ and the
big fractional cell sum over $\{(a, b, d) \in K^3 \mid a d \ne b\}$. Polymorphic in the `Fintype`
instance on `RatFunc K ≃ₐ[K] RatFunc K` to avoid instance diamonds. -/
theorem sum_aut_apply_X {K M : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype (RatFunc K ≃ₐ[K] RatFunc K)] [AddCommMonoid M]
    (f : RatFunc K → M) :
    ∑ σ : RatFunc K ≃ₐ[K] RatFunc K, f (σ X) =
      (∑ p ∈ Finset.univ.filter (fun p : K × K ↦ p.1 ≠ 0), f (C p.1 * X + C p.2)) +
      (∑ p ∈ Finset.univ.filter (fun p : K × K × K ↦ p.1 * p.2.2 ≠ p.2.1),
        f ((C p.1 * X + C p.2.1) / (X + C p.2.2))) := by
  let e := autEquivAffineSumFrac (K := K)
  have h1 : ∑ σ : RatFunc K ≃ₐ[K] RatFunc K, f (σ X) =
      ∑ x : {p : K × K // p.1 ≠ 0} ⊕ {p : K × K × K // p.1 * p.2.2 ≠ p.2.1},
        f ((e.symm x) X) :=
    Fintype.sum_equiv e (fun σ ↦ f (σ X)) (fun x ↦ f ((e.symm x) X)) fun σ ↦ by simp
  rw [h1, Fintype.sum_sum_type]
  congr 1
  · trans ∑ p : {p : K × K // p.1 ≠ 0}, f (C p.val.1 * X + C p.val.2)
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [autEquivAffineSumFrac_symm_inl_apply_X]
    · exact (Finset.sum_subtype (Finset.univ.filter fun p : K × K ↦ p.1 ≠ 0)
        (fun p ↦ by simp) (fun p ↦ f (C p.1 * X + C p.2))).symm
  · trans ∑ p : {p : K × K × K // p.1 * p.2.2 ≠ p.2.1},
        f ((C p.val.1 * X + C p.val.2.1) / (X + C p.val.2.2))
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [autEquivAffineSumFrac_symm_inr_apply_X]
    · exact (Finset.sum_subtype
        (Finset.univ.filter fun p : K × K × K ↦ p.1 * p.2.2 ≠ p.2.1)
        (fun p ↦ by simp) (fun p ↦ f ((C p.1 * X + C p.2.1) / (X + C p.2.2)))).symm

end FiniteCardAndSum

/-- Evaluation of `RatFunc.autEquivAffineSumFrac` on the translation automorphism
$X \mapsto X + b$, which lies in the affine Bruhat cell at $(1, b)$. -/
theorem autEquivAffineSumFrac_translationAut {K : Type*} [Field K] (b : K) :
    autEquivAffineSumFrac (translationAut b) = Sum.inl ⟨(1, b), one_ne_zero⟩ := by
  rw [autEquivAffineSumFrac_apply_eq_inl_iff, translationAut_X, map_one, one_mul]

/-- Evaluation of `RatFunc.autEquivAffineSumFrac` on the inversion automorphism $X \mapsto X^{-1}$
swapping $0$ and $\infty$, which lies in the big fractional Bruhat cell at $(0, 1, 0)$. -/
theorem autEquivAffineSumFrac_branchPointAut_swap_zero_two {K : Type*} [Field K] :
    autEquivAffineSumFrac (branchPointAut K (Equiv.swap (0 : Fin 3) 2)) =
      Sum.inr ⟨(0, 1, 0), by simp⟩ := by
  rw [autEquivAffineSumFrac_apply_eq_inr_iff, branchPointAut_swap_zero_two_X]
  simp [one_div]

end RatFunc
