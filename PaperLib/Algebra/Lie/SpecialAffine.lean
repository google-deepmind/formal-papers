module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Algebra.Lie.SemiDirect
public import Mathlib.Algebra.Lie.Solvable
public import TauCeti.Algebra.Lie.Quotient
public import TauCeti.Algebra.Lie.SemiDirect.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.GeneralLinear.Finrank
import TauCeti.Algebra.Lie.GeneralLinear.Radical
import TauCeti.Algebra.Lie.Matrix.Single
import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.Algebra.Lie.SpecialLinear.Diagonal

/-!
# The Special Affine Lie Algebra $\mathfrak{saff}_\iota(R) = \mathfrak{sl}_\iota(R) \ltimes R^\iota$

This module constructs the special affine Lie algebra $\mathfrak{saff}_\iota(R) =
\mathfrak{sl}_\iota(R) \ltimes R^\iota$ over an arbitrary commutative ring `R` and finite index
type `ι`, built directly on Mathlib's `LieAlgebra.SemiDirectSum`, `LieAlgebra.SpecialLinear.sl`,
and the natural `Matrix`-module action `A *ᵥ v`.

1. **Action and semidirect product**:
   - `LieAlgebra.SpecialAffine.actionHom ι R` realizes the natural left action
     `A ↦ (v ↦ A.val *ᵥ v)` on the abelian Lie algebra `ι → R`.
   - `LieAlgebra.SpecialAffine ι R` is the semidirect sum `(ι → R) ⋊⁅actionHom ι R⁆ sl ι R`.
2. **Canonical ideal, Levi complement, and quotient isomorphism**:
   - `LieAlgebra.SpecialAffine.translationIdeal ι R` is the abelian ideal `ker (projSl)`.
   - `LieAlgebra.SpecialAffine.slSubalgebra ι R` is the complementary Levi subalgebra `range (inr)`.
   - `LieAlgebra.SpecialAffine.quotientTranslationEquiv ι R` is the Lie algebra isomorphism
     `SpecialAffine ι R ⧸ translationIdeal ι R ≃ₗ⁅R⁆ sl ι R`.
3. **Standard generators and exact bracket formulas**:
   - `pGen k`, `eGen hij`, `hSubGen i j`, and `hGen r` (for `Fin (n + 1)`) satisfying every
     generator bracket relation of $\mathfrak{saff}_{n+1}$:
     - `⁅hGen r, eGen hij⁆ = (δ_{r,i} - δ_{r,j} - δ_{r+1,i} + δ_{r+1,j}) • eGen hij`
     - `⁅eGen hab, eGen hij⁆` for transitivity, swap (`∑ r ∈ Icc ..., hGen r`), and disjoint indices
     - `⁅hGen r, pGen k⁆ = (δ_{r,k} - δ_{r+1,k}) • pGen k`
     - `⁅eGen hij, pGen k⁆ = if j = k then pGen i else 0`
     - `⁅pGen k, pGen l⁆ = 0` and `⁅hGen r, hGen s⁆ = 0`.
4. **Dimension, perfectness, and radical**:
   - `LieAlgebra.SpecialAffine.finrank_eq` and `finrank_fin_succ` (`n ^ 2 + 3 * n + 1`).
   - `LieAlgebra.SpecialAffine.derivedSeries_one_eq_top`: `SpecialAffine ι R` is perfect whenever
     `IsUnit (2 : R)` and `2 ≤ Fintype.card ι`.
   - `LieAlgebra.SpecialAffine.radical_eq_translationIdeal`: over a field `K` with `(2 : K) ≠ 0`
     and `Nonempty ι → (Fintype.card ι : K) ≠ 0`, the solvable radical of `SpecialAffine ι K`
     equals `translationIdeal ι K`.

## Main declarations

* `LieAlgebra.SpecialAffine.actionHom`, `LieAlgebra.SpecialAffine`,
  `LieAlgebra.SpecialAffine.inl`, `LieAlgebra.SpecialAffine.inr`,
  `LieAlgebra.SpecialAffine.projSl`, `LieAlgebra.SpecialAffine.projVec`,
  `LieAlgebra.SpecialAffine.translationIdeal`, `LieAlgebra.SpecialAffine.slSubalgebra`,
  `LieAlgebra.SpecialAffine.quotientTranslationEquiv`,
  `LieAlgebra.SpecialAffine.pGen`, `LieAlgebra.SpecialAffine.eGen`,
  `LieAlgebra.SpecialAffine.hSubGen`, `LieAlgebra.SpecialAffine.hGen`,
  `LieAlgebra.SpecialAffine.toProdLinearEquiv`,
  `LieAlgebra.SpecialAffine.finrank_eq`, `LieAlgebra.SpecialAffine.finrank_fin_succ`,
  `LieAlgebra.SpecialAffine.derivedSeries_one_eq_top`,
  `LieAlgebra.SpecialAffine.radical_eq_translationIdeal`,
  `LieAlgebra.SpecialAffine.not_isSolvable`.
-/

@[expose] public section

namespace LieAlgebra

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SpecialAffine

section Action

/-- Pointwise commutator Lie bracket on `ι → R` vanishes because `R` is commutative. -/
private theorem pi_lie_eq_zero {ι R : Type*} [CommRing R] (x y : ι → R) : ⁅x, y⁆ = 0 := by
  ext i
  change x i * y i - y i * x i = 0
  ring

variable (ι R : Type*) [CommRing R] [Fintype ι] [DecidableEq ι]

/-- The natural left action of `sl ι R` on the abelian Lie algebra `ι → R` by matrix-vector
multiplication, packaged as a Lie homomorphism into `LieDerivation R (ι → R) (ι → R)`. -/
def actionHom :
    SpecialLinear.sl ι R →ₗ⁅R⁆ LieDerivation R (ι → R) (ι → R) where
  toFun A :=
    { toLinearMap := Matrix.mulVecLin A.val
      leibniz' := fun x y ↦ by
        rw [pi_lie_eq_zero x y, map_zero, pi_lie_eq_zero, pi_lie_eq_zero, sub_self] }
  map_add' A B := by
    ext v i
    exact congrFun (Matrix.add_mulVec A.val B.val v) i
  map_smul' r A := by
    ext v i
    exact congrFun (Matrix.smul_mulVec r A.val v) i
  map_lie' {A B} := by
    ext v i
    rw [LieDerivation.commutator_apply]
    change ((A.val * B.val - B.val * A.val) *ᵥ v) i =
      (A.val *ᵥ (B.val *ᵥ v) - B.val *ᵥ (A.val *ᵥ v)) i
    rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

variable {ι R} in
/-- Pointwise evaluation of `LieAlgebra.SpecialAffine.actionHom`. -/
@[simp, grind =]
theorem actionHom_apply_apply (A : SpecialLinear.sl ι R) (v : ι → R) :
    actionHom ι R A v = A.val *ᵥ v := rfl

end Action

end SpecialAffine

/-- The special affine Lie algebra
$\mathfrak{saff}_\iota(R) = \mathfrak{sl}_\iota(R) \ltimes R^\iota$, realized as Mathlib's external
semidirect sum of the abelian Lie algebra `ι → R` and `LieAlgebra.SpecialLinear.sl ι R` under the
natural matrix-vector action. -/
abbrev SpecialAffine (ι R : Type*) [CommRing R] [Fintype ι] [DecidableEq ι] :=
  LieAlgebra.SemiDirectSum (ι → R) (SpecialLinear.sl ι R) (SpecialAffine.actionHom ι R)

namespace SpecialAffine

section Structure

variable (ι R : Type*) [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Canonical Lie inclusion of the abelian translation space `ι → R` into `SpecialAffine ι R`. -/
def inl : (ι → R) →ₗ⁅R⁆ SpecialAffine ι R :=
  SemiDirectSum.inl (actionHom ι R)

/-- Canonical Lie inclusion of the Levi subalgebra `sl ι R` into `SpecialAffine ι R`. -/
def inr : SpecialLinear.sl ι R →ₗ⁅R⁆ SpecialAffine ι R :=
  SemiDirectSum.inr (actionHom ι R)

/-- Canonical Lie projection `SpecialAffine ι R →ₗ⁅R⁆ sl ι R`. -/
def projSl : SpecialAffine ι R →ₗ⁅R⁆ SpecialLinear.sl ι R :=
  SemiDirectSum.projr (actionHom ι R)

/-- Canonical linear projection `SpecialAffine ι R →ₗ[R] (ι → R)`. -/
def projVec : SpecialAffine ι R →ₗ[R] (ι → R) :=
  SemiDirectSum.projl (actionHom ι R)

/-- The abelian translation ideal $V = R^\iota \trianglelefteq \mathfrak{saff}_\iota(R)$, defined as
the kernel of the canonical projection `projSl`. -/
def translationIdeal : LieIdeal R (SpecialAffine ι R) :=
  (projSl ι R).ker

/-- The complementary Levi subalgebra $\mathfrak{sl}_\iota(R) \le \mathfrak{saff}_\iota(R)$,
defined as the range of `inr`. -/
def slSubalgebra : LieSubalgebra R (SpecialAffine ι R) :=
  (inr ι R).range

variable {ι R}

@[simp, grind =]
theorem inl_left (v : ι → R) : (inl ι R v).left = v := rfl

@[simp, grind =]
theorem inl_right (v : ι → R) : (inl ι R v).right = 0 := rfl

@[simp, grind =]
theorem inr_left (A : SpecialLinear.sl ι R) : (inr ι R A).left = 0 := rfl

@[simp, grind =]
theorem inr_right (A : SpecialLinear.sl ι R) : (inr ι R A).right = A := rfl

@[simp, grind =]
theorem projSl_apply (x : SpecialAffine ι R) : projSl ι R x = x.right := rfl

@[simp, grind =]
theorem projVec_apply (x : SpecialAffine ι R) : projVec ι R x = x.left := rfl

/-- `inl ι R` is injective. -/
theorem inl_injective : Function.Injective (inl ι R) :=
  SemiDirectSum.inl_injective (actionHom ι R)

/-- `inr ι R` is injective. -/
theorem inr_injective : Function.Injective (inr ι R) := by
  intro A B h
  exact congrArg SemiDirectSum.right h

/-- `projSl ι R` is surjective. -/
theorem projSl_surjective : Function.Surjective (projSl ι R) :=
  SemiDirectSum.projr_surjective (actionHom ι R)

/-- Membership characterization for `LieAlgebra.SpecialAffine.translationIdeal`. -/
@[simp, grind =]
theorem mem_translationIdeal_iff {x : SpecialAffine ι R} :
    x ∈ translationIdeal ι R ↔ x.right = 0 := Iff.rfl

/-- Membership characterization for `LieAlgebra.SpecialAffine.slSubalgebra`. -/
@[simp, grind =]
theorem mem_slSubalgebra_iff {x : SpecialAffine ι R} :
    x ∈ slSubalgebra ι R ↔ x.left = 0 := by
  constructor
  · rintro ⟨A, rfl⟩; rfl
  · intro h
    refine ⟨x.right, ?_⟩
    ext1
    · exact h.symm
    · rfl

/-- Every element of `SpecialAffine ι R` decomposes as `inl ι R x.left + inr ι R x.right`. -/
theorem eq_inl_add_inr (x : SpecialAffine ι R) :
    x = inl ι R x.left + inr ι R x.right := by
  ext1 <;> simp

/-- Exact Lie bracket formula in `SpecialAffine ι R`. -/
theorem bracket_eq (x y : SpecialAffine ι R) :
    ⁅x, y⁆ = ⟨x.right.val *ᵥ y.left - y.right.val *ᵥ x.left, ⁅x.right, y.right⁆⟩ := by
  ext1
  · change ⁅x.left, y.left⁆ + actionHom ι R x.right y.left - actionHom ι R y.right x.left = _
    rw [pi_lie_eq_zero x.left y.left, zero_add, actionHom_apply_apply, actionHom_apply_apply]
  · rfl

/-- Bracket of an element of `sl ι R` with a vector in `ι → R`. -/
theorem lie_inr_inl (A : SpecialLinear.sl ι R) (v : ι → R) :
    ⁅inr ι R A, inl ι R v⁆ = inl ι R (A.val *ᵥ v) := by
  ext1 <;> simp

/-- Bracket of a vector in `ι → R` with an element of `sl ι R`. -/
theorem lie_inl_inr (v : ι → R) (A : SpecialLinear.sl ι R) :
    ⁅inl ι R v, inr ι R A⁆ = -inl ι R (A.val *ᵥ v) := by
  ext1 <;> simp

/-- Bracket of two vectors in the translation ideal vanishes. -/
theorem lie_inl_inl (u v : ι → R) :
    ⁅inl ι R u, inl ι R v⁆ = 0 := by
  rw [bracket_eq]
  ext1 <;> simp

/-- Bracket of two elements of `sl ι R` inside `SpecialAffine ι R`. -/
theorem lie_inr_inr (A B : SpecialLinear.sl ι R) :
    ⁅inr ι R A, inr ι R B⁆ = inr ι R ⁅A, B⁆ :=
  ((inr ι R).map_lie A B).symm

/-- The translation ideal `translationIdeal ι R` is abelian. -/
instance : IsLieAbelian (translationIdeal ι R) where
  trivial x y := by
    apply Subtype.ext
    have hx : x.val.right = 0 := mem_translationIdeal_iff.mp x.property
    have hy : y.val.right = 0 := mem_translationIdeal_iff.mp y.property
    change ⁅x.val, y.val⁆ = 0
    rw [bracket_eq, hx, hy]
    ext1 <;> simp

/-- `translationIdeal ι R` and `slSubalgebra ι R` are complementary submodules. -/
theorem isCompl_translationIdeal_slSubalgebra :
    IsCompl (translationIdeal ι R).toSubmodule (slSubalgebra ι R).toSubmodule :=
  SemiDirectSum.isCompl_ker_projr_range_inr (actionHom ι R)

variable (ι R)

/-- Canonical Lie algebra isomorphism `SpecialAffine ι R ⧸ translationIdeal ι R ≃ₗ⁅R⁆ sl ι R`. -/
noncomputable def quotientTranslationEquiv :
    (SpecialAffine ι R ⧸ translationIdeal ι R) ≃ₗ⁅R⁆ SpecialLinear.sl ι R :=
  LieHom.quotKerEquivOfSurjective (projSl ι R) projSl_surjective

/-- Evaluation of `quotientTranslationEquiv` on `LieSubmodule.Quotient.mk x`. -/
@[simp]
theorem quotientTranslationEquiv_mk (x : SpecialAffine ι R) :
    quotientTranslationEquiv ι R (LieSubmodule.Quotient.mk (N := translationIdeal ι R) x) =
      x.right :=
  LieHom.quotKerEquivOfSurjective_apply_mk (projSl ι R) projSl_surjective x

/-- Evaluation of `quotientTranslationEquiv` on `(translationIdeal ι R).mkQ x`. -/
theorem quotientTranslationEquiv_mkQ (x : SpecialAffine ι R) :
    quotientTranslationEquiv ι R ((translationIdeal ι R).mkQ x) = x.right :=
  quotientTranslationEquiv_mk ι R x

/-- Evaluation of `(quotientTranslationEquiv ι R).symm` on `A : sl ι R`. -/
@[simp]
theorem quotientTranslationEquiv_symm_apply (A : SpecialLinear.sl ι R) :
    (quotientTranslationEquiv ι R).symm A = (translationIdeal ι R).mkQ (inr ι R A) := by
  have h := LieHom.quotKerEquivOfSurjective_symm_apply (projSl ι R) projSl_surjective (inr ι R A)
  exact h

end Structure

/-! ### 2. Standard generators and exact bracket relations -/

section Generators

variable {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Standard translation basis vector $p_k = (e_k, 0) \in \mathfrak{saff}_\iota(R)$. -/
def pGen (k : ι) : SpecialAffine ι R :=
  inl ι R (Pi.single (M := fun _ : ι ↦ R) k 1)

/-- Standard root generator $e_{ij} = (0, E_{ij}) \in \mathfrak{saff}_\iota(R)$ for `i ≠ j`. -/
def eGen {i j : ι} (hij : i ≠ j) : SpecialAffine ι R :=
  inr ι R (SpecialLinear.single i j hij (1 : R))

/-- Standard diagonal Cartan element
$h_{i,j} = (0, E_{ii} - E_{jj}) \in \mathfrak{saff}_\iota(R)$. -/
def hSubGen (i j : ι) : SpecialAffine ι R :=
  inr ι R (SpecialLinear.singleSubSingle i j (1 : R))

/-- Simple coroot generator $h_r = (0, E_{r,r} - E_{r+1,r+1}) \in \mathfrak{saff}_{n+1}(R)$ for
`r : Fin n`. -/
def hGen {n : ℕ} (r : Fin n) : SpecialAffine (Fin (n + 1)) R :=
  hSubGen r.castSucc r.succ

@[simp, grind =]
theorem pGen_left (k : ι) : (pGen (R := R) k).left = Pi.single (M := fun _ : ι ↦ R) k 1 := rfl

@[simp, grind =]
theorem pGen_right (k : ι) : (pGen (R := R) k).right = 0 := rfl

@[simp, grind =]
theorem eGen_left {i j : ι} (hij : i ≠ j) : (eGen (R := R) hij).left = 0 := rfl

@[simp, grind =]
theorem eGen_right {i j : ι} (hij : i ≠ j) :
    (eGen (R := R) hij).right = SpecialLinear.single i j hij (1 : R) := rfl

@[simp, grind =]
theorem hSubGen_left (i j : ι) : (hSubGen (R := R) i j).left = 0 := rfl

@[simp, grind =]
theorem hSubGen_right (i j : ι) :
    (hSubGen (R := R) i j).right = SpecialLinear.singleSubSingle i j (1 : R) := rfl

/-- Unfolding identity `hGen r = hSubGen r.castSucc r.succ` for the `r`-th simple coroot
generator. -/
theorem hGen_def {n : ℕ} (r : Fin n) :
    hGen (R := R) r = hSubGen r.castSucc r.succ := rfl

/-- Every vector `inl ι R v` expands in the `pGen` basis as `∑ k, v k • pGen k`. -/
theorem inl_eq_sum_pGen (v : ι → R) :
    inl ι R v = ∑ k : ι, v k • pGen (R := R) k := by
  have hv : v = ∑ k : ι, v k • Pi.single (M := fun _ : ι ↦ R) k 1 := by
    ext m
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, pGen]

/-- `pGen k` belongs to `translationIdeal ι R`. -/
theorem pGen_mem_translationIdeal (k : ι) :
    pGen (R := R) k ∈ translationIdeal ι R := rfl

/-- `⁅pGen k, pGen l⁆ = 0`. -/
theorem lie_pGen_pGen (k l : ι) :
    ⁅pGen (R := R) k, pGen (R := R) l⁆ = 0 :=
  lie_inl_inl _ _

omit [Fintype ι] in
private theorem single_sub_single_isDiag (a b : ι) :
    (Matrix.single a a (1 : R) - Matrix.single b b (1 : R)).IsDiag := by
  intro p q hpq
  have ha : ¬(a = p ∧ a = q) := fun ⟨h1, h2⟩ ↦ hpq (h1.symm.trans h2)
  have hb : ¬(b = p ∧ b = q) := fun ⟨h1, h2⟩ ↦ hpq (h1.symm.trans h2)
  simp [ha, hb]

/-- `⁅hSubGen a b, hSubGen c d⁆ = 0`. -/
theorem lie_hSubGen_hSubGen (a b c d : ι) :
    ⁅hSubGen (R := R) a b, hSubGen (R := R) c d⁆ = 0 := by
  rw [hSubGen, hSubGen, lie_inr_inr]
  have h0 : ⁅SpecialLinear.singleSubSingle a b (1 : R),
      SpecialLinear.singleSubSingle c d (1 : R)⁆ = 0 := by
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket, SpecialLinear.val_singleSubSingle,
      SpecialLinear.val_singleSubSingle]
    exact TauCeti.lie_eq_zero_of_isDiag (single_sub_single_isDiag a b)
      (single_sub_single_isDiag c d)
  rw [h0, map_zero]

/-- `⁅hGen r, hGen s⁆ = 0`. -/
theorem lie_hGen_hGen {n : ℕ} (r s : Fin n) :
    ⁅hGen (R := R) r, hGen (R := R) s⁆ = 0 :=
  lie_hSubGen_hSubGen _ _ _ _

/-- `⁅eGen hij, pGen k⁆ = if j = k then pGen i else 0`. -/
theorem lie_eGen_pGen {i j : ι} (hij : i ≠ j) (k : ι) :
    ⁅eGen (R := R) hij, pGen (R := R) k⁆ =
      if j = k then pGen (R := R) i else 0 := by
  rw [eGen, pGen, lie_inr_inl]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl, pGen]
    congr 1
    ext a
    simp only [SpecialLinear.val_single, Matrix.mulVec, dotProduct, Matrix.single_apply,
      Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · by_cases hai : a = i
      · subst hai; simp
      · simp [hai, Ne.symm hai]
    · intro b _ hbj; simp [hbj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  · rw [ite_eq_right hjk]
    have h0 : (SpecialLinear.single i j hij (1 : R)).val *ᵥ
        Pi.single (M := fun _ : ι ↦ R) k 1 = 0 := by
      ext a
      simp only [SpecialLinear.val_single, Matrix.mulVec, dotProduct, Matrix.single_apply,
        Pi.single_apply, Pi.zero_apply]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hbk : b = k
      · subst hbk; simp [hjk]
      · simp [hbk]
    rw [h0, map_zero]

/-- `⁅eGen hij, pGen j⁆ = pGen i`. -/
theorem lie_eGen_pGen_same {i j : ι} (hij : i ≠ j) :
    ⁅eGen (R := R) hij, pGen (R := R) j⁆ = pGen (R := R) i := by
  rw [lie_eGen_pGen, ite_eq_left rfl]

/-- `⁅eGen hij, pGen k⁆ = 0` for `j ≠ k`. -/
theorem lie_eGen_pGen_ne {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) :
    ⁅eGen (R := R) hij, pGen (R := R) k⁆ = 0 := by
  rw [lie_eGen_pGen, ite_eq_right hjk]

/-- `⁅hSubGen a b, pGen k⁆ = (δ_{ak} - δ_{bk}) • pGen k`. -/
theorem lie_hSubGen_pGen (a b k : ι) :
    ⁅hSubGen (R := R) a b, pGen (R := R) k⁆ =
      ((if a = k then (1 : R) else 0) - (if b = k then 1 else 0)) • pGen (R := R) k := by
  rw [hSubGen, pGen, lie_inr_inl, ← map_smul]
  congr 1
  ext m
  rw [SpecialLinear.val_singleSubSingle, Matrix.sub_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.single_apply, Pi.single_apply]
  rw [Finset.sum_eq_single k, Finset.sum_eq_single k]
  · by_cases hmk : m = k
    · subst hmk; simp
    · have ha : ¬(a = m ∧ a = k) := fun ⟨h1, h2⟩ ↦ hmk (h1.symm.trans h2)
      have hb : ¬(b = m ∧ b = k) := fun ⟨h1, h2⟩ ↦ hmk (h1.symm.trans h2)
      simp [hmk, ha, hb]
  · intro c _ hck; simp [hck]
  · intro h; exact (h (Finset.mem_univ k)).elim
  · intro c _ hck; simp [hck]
  · intro h; exact (h (Finset.mem_univ k)).elim

/-- `⁅hGen r, pGen k⁆ = (δ_{r,k} - δ_{r+1,k}) • pGen k`. -/
theorem lie_hGen_pGen {n : ℕ} (r : Fin n) (k : Fin (n + 1)) :
    ⁅hGen (R := R) r, pGen (R := R) k⁆ =
      ((if r.castSucc = k then (1 : R) else 0) - (if r.succ = k then 1 else 0)) •
        pGen (R := R) k :=
  lie_hSubGen_pGen r.castSucc r.succ k

/-- `⁅hGen r, pGen r.castSucc⁆ = pGen r.castSucc`. -/
theorem lie_hGen_pGen_castSucc {n : ℕ} (r : Fin n) :
    ⁅hGen (R := R) r, pGen (R := R) r.castSucc⁆ = pGen (R := R) r.castSucc := by
  have hne : r.succ ≠ r.castSucc := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  rw [lie_hGen_pGen, ite_eq_left rfl, ite_eq_right hne, sub_zero, one_smul]

/-- `⁅hGen r, pGen r.succ⁆ = -pGen r.succ`. -/
theorem lie_hGen_pGen_succ {n : ℕ} (r : Fin n) :
    ⁅hGen (R := R) r, pGen (R := R) r.succ⁆ = -pGen (R := R) r.succ := by
  have hne : r.castSucc ≠ r.succ := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  rw [lie_hGen_pGen, ite_eq_right hne, ite_eq_left rfl, zero_sub, neg_one_smul]

/-- `⁅hSubGen a b, eGen hij⁆ = (δ_{ai} - δ_{aj} - δ_{bi} + δ_{bj}) • eGen hij`. -/
theorem lie_hSubGen_eGen (a b : ι) {i j : ι} (hij : i ≠ j) :
    ⁅hSubGen (R := R) a b, eGen (R := R) hij⁆ =
      ((if a = i then (1 : R) else 0) - (if a = j then 1 else 0) -
        (if b = i then 1 else 0) + (if b = j then 1 else 0)) • eGen (R := R) hij := by
  rw [hSubGen, eGen, lie_inr_inr, ← map_smul]
  congr 1
  have hdiag : ((SpecialLinear.singleSubSingle a b (1 : R) :
      SpecialLinear.sl ι R) : Matrix ι ι R).IsDiag := single_sub_single_isDiag a b
  rw [SpecialLinear.lie_single_of_isDiag hdiag hij 1]
  congr 1
  simp only [SpecialLinear.val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply, and_self]
  ring

/-- `⁅hGen r, eGen hij⁆ = (δ_{r,i} - δ_{r,j} - δ_{r+1,i} + δ_{r+1,j}) • eGen hij`. -/
theorem lie_hGen_eGen {n : ℕ} (r : Fin n) {i j : Fin (n + 1)} (hij : i ≠ j) :
    ⁅hGen (R := R) r, eGen (R := R) hij⁆ =
      ((if r.castSucc = i then (1 : R) else 0) - (if r.castSucc = j then 1 else 0) -
        (if r.succ = i then 1 else 0) + (if r.succ = j then 1 else 0)) • eGen (R := R) hij :=
  lie_hSubGen_eGen r.castSucc r.succ hij

/-- `⁅eGen hij, eGen hij.symm⁆ = hSubGen i j`. -/
theorem lie_eGen_eGen_swap {i j : ι} (hij : i ≠ j) :
    ⁅eGen (R := R) hij, eGen (R := R) hij.symm⁆ = hSubGen (R := R) i j := by
  rw [eGen, eGen, hSubGen, lie_inr_inr]
  congr 1
  apply Subtype.ext
  simp [LieSubalgebra.coe_bracket, Matrix.lie_single_single]

/-- Telescoping identity: for `i < j` in `Fin (n + 1)`,
`⁅eGen (ne_of_lt hij), eGen (ne_of_gt hij)⁆ = ∑ r ∈ Icc i' j', hGen r`. -/
theorem lie_eGen_eGen_swap_eq_sum_hGen {n : ℕ} {i j : Fin (n + 1)} (hij : i < j) :
    ⁅eGen (R := R) (ne_of_lt hij), eGen (R := R) (ne_of_gt hij)⁆ =
      ∑ r ∈ Finset.Icc (⟨i.val, by omega⟩ : Fin n) (⟨j.val - 1, by omega⟩ : Fin n),
        hGen (R := R) r := by
  rw [lie_eGen_eGen_swap]
  let i' : Fin n := ⟨i.val, by omega⟩
  let j' : Fin n := ⟨j.val - 1, by omega⟩
  have hij' : i' ≤ j' := by
    change i.val ≤ j.val - 1
    have : i.val < j.val := hij
    omega
  have hi : i'.castSucc = i := Fin.ext rfl
  have hj : j'.succ = j := Fin.ext (by
    change j.val - 1 + 1 = j.val
    have : i.val < j.val := hij
    omega)
  have hsum := TauCeti.sum_Icc_specialLinearCoroot n R i' j' hij'
  rw [hi, hj] at hsum
  have hinr : (inr (Fin (n + 1)) R) (∑ t ∈ Finset.Icc i' j',
      (TauCeti.specialLinearCorootBasis n R t).val) =
      ∑ t ∈ Finset.Icc i' j', hGen (R := R) t := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [TauCeti.specialLinearCorootBasis_apply]
    rfl
  rw [← hinr, hsum]
  rfl

/-- `⁅eGen hij, eGen hjk⁆ = eGen hik` for pairwise distinct `i, j, k`. -/
theorem lie_eGen_eGen_trans {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⁅eGen (R := R) hij, eGen (R := R) hjk⁆ = eGen (R := R) hik := by
  rw [eGen, eGen, eGen, lie_inr_inr]
  congr 1
  apply Subtype.ext
  simp [LieSubalgebra.coe_bracket, Matrix.lie_single_single, hik.symm]

/-- `⁅eGen hab, eGen hij⁆ = 0` when `b ≠ i` and `j ≠ a`. -/
theorem lie_eGen_eGen_disjoint {a b i j : ι} (hab : a ≠ b) (hij : i ≠ j)
    (hbi : b ≠ i) (hja : j ≠ a) :
    ⁅eGen (R := R) hab, eGen (R := R) hij⁆ = 0 := by
  rw [eGen, eGen, lie_inr_inr]
  have h0 : ⁅SpecialLinear.single a b hab (1 : R), SpecialLinear.single i j hij (1 : R)⁆ = 0 := by
    apply Subtype.ext
    simp [LieSubalgebra.coe_bracket, Matrix.lie_single_single, hbi, hja]
  rw [h0, map_zero]

end Generators

/-! ### 3. Finite rank, perfectness, and solvable radical -/

section FinrankAndStructure

variable (ι R : Type*) [CommRing R] [Fintype ι] [DecidableEq ι]

/-- `SpecialAffine ι R` is linearly equivalent to `(ι → R) × sl ι R`. -/
def toProdLinearEquiv :
    SpecialAffine ι R ≃ₗ[R] (ι → R) × SpecialLinear.sl ι R :=
  SemiDirectSum.toProdl (actionHom ι R)

/-- Pointwise evaluation of `toProdLinearEquiv`. -/
@[simp, grind =]
theorem toProdLinearEquiv_apply (x : SpecialAffine ι R) :
    toProdLinearEquiv ι R x = (x.left, x.right) := rfl

/-- `SpecialAffine ι R` is a finite free `R`-module. -/
instance : Module.Free R (SpecialAffine ι R) :=
  Module.Free.of_equiv (toProdLinearEquiv ι R).symm

/-- `SpecialAffine ι R` is a finite `R`-module. -/
instance : Module.Finite R (SpecialAffine ι R) :=
  Module.Finite.equiv (toProdLinearEquiv ι R).symm

/-- Rank formula: over a ring satisfying `StrongRankCondition`,
`finrank R (SpecialAffine ι R) = card ι + ((card ι) ^ 2 - 1)`. -/
theorem finrank_eq [StrongRankCondition R] :
    Module.finrank R (SpecialAffine ι R) =
      Fintype.card ι + ((Fintype.card ι) ^ 2 - 1) := by
  rw [(toProdLinearEquiv ι R).finrank_eq, Module.finrank_prod,
    Module.finrank_pi, TauCeti.finrank_sl]

/-- Exact rank formula for `SpecialAffine (Fin (n + 1)) R`: `n ^ 2 + 3 * n + 1`. -/
theorem finrank_fin_succ (n : ℕ) [StrongRankCondition R] :
    Module.finrank R (SpecialAffine (Fin (n + 1)) R) = n ^ 2 + 3 * n + 1 := by
  rw [finrank_eq, Fintype.card_fin]
  have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  rw [hsq]
  omega

/-- Decomposition of any `A : sl ι R` into off-diagonal matrix units and diagonal differences. -/
private theorem sl_eq_sum_single_add_singleSubSingle (i₀ : ι) (A : SpecialLinear.sl ι R) :
    A =
      ∑ t : {t : ι × ι // t.1 ≠ t.2},
        A.val t.val.1 t.val.2 • SpecialLinear.single t.val.1 t.val.2 t.property (1 : R) +
      ∑ k : ι, A.val k k • SpecialLinear.singleSubSingle k i₀ (1 : R) := by
  apply Subtype.ext
  have hrhs : ((∑ t : {t : ι × ι // t.1 ≠ t.2},
        A.val t.val.1 t.val.2 • SpecialLinear.single t.val.1 t.val.2 t.property (1 : R) +
      ∑ k : ι, A.val k k • SpecialLinear.singleSubSingle k i₀ (1 : R) :
        SpecialLinear.sl ι R)).val =
      ∑ t : {t : ι × ι // t.1 ≠ t.2},
        A.val t.val.1 t.val.2 • (SpecialLinear.single t.val.1 t.val.2 t.property (1 : R)).val +
      ∑ k : ι, A.val k k • (SpecialLinear.singleSubSingle k i₀ (1 : R)).val := by
    let f : SpecialLinear.sl ι R →ₗ[R] Matrix ι ι R := (SpecialLinear.sl ι R).incl.toLinearMap
    have hf : ∀ X : SpecialLinear.sl ι R, X.val = f X := fun _ ↦ rfl
    rw [hf]
    simp only [map_add, map_sum, map_smul, hf]
  rw [hrhs]
  ext r s
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, SpecialLinear.val_single,
    SpecialLinear.val_singleSubSingle, smul_eq_mul, Matrix.sub_apply, Matrix.single_apply]
  by_cases hrs : r = s
  · subst s
    have hoff : ∑ t : {t : ι × ι // t.1 ≠ t.2},
        A.val t.val.1 t.val.2 * (if t.val.1 = r ∧ t.val.2 = r then (1 : R) else 0) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have : ¬(t.val.1 = r ∧ t.val.2 = r) := fun ⟨h1, h2'⟩ ↦ t.property (h1.trans h2'.symm)
      simp [this]
    rw [hoff, zero_add]
    by_cases hri : r = i₀
    · subst hri
      have htr : ∑ k : ι, A.val k k = 0 := A.property
      have hsum : ∑ k : ι, A.val k k *
          ((if k = r ∧ k = r then (1 : R) else 0) -
            if r = r ∧ r = r then 1 else 0) =
          A.val r r - ∑ k : ι, A.val k k := by
        simp only [and_self, ↓reduceIte, mul_sub, mul_one, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hkr; simp [hkr]
        · intro habs; exact (habs (Finset.mem_univ r)).elim
      rw [hsum, htr, sub_zero]
    · have hsum : ∑ k : ι, A.val k k *
          ((if k = r ∧ k = r then (1 : R) else 0) -
            if i₀ = r ∧ i₀ = r then 1 else 0) = A.val r r := by
        simp [Ne.symm hri]
      exact hsum.symm
  · have hdiag0 : ∑ k : ι, A.val k k *
        ((if k = r ∧ k = s then (1 : R) else 0) -
          if i₀ = r ∧ i₀ = s then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have h1 : ¬(k = r ∧ k = s) := fun ⟨h1, h2'⟩ ↦ hrs (h1.symm.trans h2')
      have h2' : ¬(i₀ = r ∧ i₀ = s) := fun ⟨h1, h2'⟩ ↦ hrs (h1.symm.trans h2')
      simp [h1, h2']
    rw [hdiag0, add_zero]
    have hmem : (⟨(r, s), hrs⟩ : {t : ι × ι // t.1 ≠ t.2}) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨(r, s), hrs⟩]
    · simp
    · intro t _ ht
      have : ¬(t.val.1 = r ∧ t.val.2 = s) := fun ⟨h1, h2'⟩ ↦
        ht (Subtype.ext (Prod.ext h1 h2'))
      simp [this]
    · intro habs; exact (habs hmem).elim

/-- **Perfectness of `SpecialAffine ι R`**: whenever `2` is invertible in `R` and
`2 ≤ Fintype.card ι`, `derivedSeries R (SpecialAffine ι R) 1 = ⊤`. -/
theorem derivedSeries_one_eq_top (h2 : IsUnit (2 : R)) (hcard : 2 ≤ Fintype.card ι) :
    LieAlgebra.derivedSeries R (SpecialAffine ι R) 1 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [eq_inl_add_inr x]
  have hmem_p : ∀ k : ι, pGen (R := R) k ∈ LieAlgebra.derivedSeries R (SpecialAffine ι R) 1 := by
    intro k
    have h1 : 1 < Fintype.card ι := lt_of_lt_of_le (by norm_num) hcard
    obtain ⟨j, hjk⟩ := Fintype.exists_ne_of_one_lt_card h1 k
    rw [← lie_eGen_pGen_same (R := R) (i := k) (j := j) hjk.symm,
      LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  have hmem_inl : inl ι R x.left ∈ LieAlgebra.derivedSeries R (SpecialAffine ι R) 1 := by
    rw [inl_eq_sum_pGen x.left]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hmem_p k)
  have hmem_inr : inr ι R x.right ∈ LieAlgebra.derivedSeries R (SpecialAffine ι R) 1 := by
    have hsingle : ∀ (i j : ι) (hij : i ≠ j),
        eGen (R := R) hij ∈ LieAlgebra.derivedSeries R (SpecialAffine ι R) 1 := by
      intro i j hij
      obtain ⟨u, hu⟩ := h2
      have hbr : ⁅hSubGen (R := R) i j, eGen (R := R) hij⁆ =
          (2 : R) • eGen (R := R) hij := by
        rw [lie_hSubGen_eGen]
        simp only [↓reduceIte, hij, hij.symm]
        congr 1
        ring
      have hmem2 : (2 : R) • eGen (R := R) hij ∈
          LieAlgebra.derivedSeries R (SpecialAffine ι R) 1 := by
        rw [← hbr, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
          LieAlgebra.derivedSeriesOfIdeal_zero]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
      have hinv : (u⁻¹ : Rˣ) • ((2 : R) • eGen (R := R) hij) = eGen (R := R) hij := by
        rw [Units.smul_def, smul_smul, ← hu, Units.inv_mul, one_smul]
      rw [← hinv, Units.smul_def]
      exact Submodule.smul_mem _ _ hmem2
    have hdiag : ∀ (i j : ι),
        hSubGen (R := R) i j ∈ LieAlgebra.derivedSeries R (SpecialAffine ι R) 1 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        have h0 : hSubGen (R := R) i i = 0 := by
          rw [hSubGen]
          have hs0 : SpecialLinear.singleSubSingle i i (1 : R) = 0 := by
            apply Subtype.ext; simp [SpecialLinear.val_singleSubSingle]
          rw [hs0, map_zero]
        rw [h0]
        exact Submodule.zero_mem _
      · rw [← lie_eGen_eGen_swap (R := R) hij, LieAlgebra.derivedSeries_def,
          LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
    have hne : Nonempty ι := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by norm_num) hcard)
    obtain ⟨i₀⟩ := hne
    rw [sl_eq_sum_single_add_singleSubSingle ι R i₀ x.right, map_add, map_sum, map_sum]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun t _ ↦ ?_)
      (Submodule.sum_mem _ fun k _ ↦ ?_)
    · rw [map_smul]; exact Submodule.smul_mem _ _ (hsingle t.val.1 t.val.2 t.property)
    · rw [map_smul]; exact Submodule.smul_mem _ _ (hdiag k i₀)
  exact Submodule.add_mem _ hmem_inl hmem_inr

/-- **Solvable radical of `SpecialAffine ι K`**: over a field `K` with `(2 : K) ≠ 0` and
`Nonempty ι → (Fintype.card ι : K) ≠ 0`, the solvable radical of `SpecialAffine ι K` equals its
abelian translation ideal `translationIdeal ι K`. -/
theorem radical_eq_translationIdeal {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (hcard_ne : Nonempty ι → (Fintype.card ι : K) ≠ 0) :
    LieAlgebra.radical K (SpecialAffine ι K) = translationIdeal ι K := by
  have htriv_sl : LieAlgebra.HasTrivialRadical K (SpecialLinear.sl ι K) :=
    TauCeti.hasTrivialRadical_sl (K := K) (n := ι) h2 hcard_ne
  have htriv_q : LieAlgebra.HasTrivialRadical K
      (SpecialAffine ι K ⧸ translationIdeal ι K) := by
    let _ := htriv_sl
    exact LieAlgebra.hasTrivialRadical_of_equiv (quotientTranslationEquiv ι K).symm
  refine le_antisymm ?_
    ((LieIdeal.solvable_iff_le_radical K (SpecialAffine ι K) (translationIdeal ι K)).mp
      inferInstance)
  let _ := htriv_q
  exact LieAlgebra.radical_le_of_hasTrivialRadical_quotient (translationIdeal ι K)

/-- Over a nontrivial commutative ring in which `2` is invertible and `2 ≤ Fintype.card ι`,
`SpecialAffine ι R` is not solvable (positive non-vacuity / non-solvability witness). -/
theorem not_isSolvable [Nontrivial R] (h2 : IsUnit (2 : R)) (hcard : 2 ≤ Fintype.card ι) :
    ¬ LieAlgebra.IsSolvable (SpecialAffine ι R) := by
  intro hsolv
  rw [LieAlgebra.isSolvable_iff R] at hsolv
  obtain ⟨k, hk⟩ := hsolv
  have h1top : LieAlgebra.derivedSeriesOfIdeal R (SpecialAffine ι R) 1 ⊤ = ⊤ := by
    simpa only [LieAlgebra.derivedSeries_def] using derivedSeries_one_eq_top ι R h2 hcard
  have hperf : ∀ m : ℕ, LieAlgebra.derivedSeries R (SpecialAffine ι R) m = ⊤ := by
    intro m
    induction m with
    | zero =>
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_zero]
    | succ m ih =>
      rw [LieAlgebra.derivedSeries_def] at ih ⊢
      rw [LieAlgebra.derivedSeriesOfIdeal_succ, ih]
      rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero] at h1top
      exact h1top
  rw [hperf k] at hk
  have hpos : 0 < Fintype.card ι := lt_of_lt_of_le (by norm_num) hcard
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hpos
  have hmem : pGen (R := R) i₀ ∈ (⊤ : LieIdeal R (SpecialAffine ι R)) := trivial
  rw [hk, LieSubmodule.mem_bot] at hmem
  have h1 : (pGen (R := R) i₀).left i₀ = 0 := by rw [hmem]; rfl
  simp at h1

end FinrankAndStructure

end SpecialAffine

end LieAlgebra
