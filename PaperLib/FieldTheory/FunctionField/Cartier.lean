module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Order
public import TauCeti.FieldTheory.FunctionField.ArtinSchreier.Monomial
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
public import TauCeti.FieldTheory.FunctionField.Differential.ConstantExtension
public import TauCeti.FieldTheory.FunctionField.Differential.Equiv
public import TauCeti.FieldTheory.FunctionField.Differential.Regular
public import TauCeti.FieldTheory.FunctionField.Frobenius

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The Cartier Operator, Cartier Ranks, and the `a`-Number of Function Fields

Let `k` be a perfect field of prime characteristic `p` and `F / k` an algebraic function field.
This module develops the intrinsic Cartier operator on Weil differentials of `F / k`, proves its
explicit separating-coordinate formula, transports it to Kähler differentials `Ω[F⁄k]`, and
defines the higher Cartier iterates `C^r`, Cartier ranks `rk(C^r)`, kernel dimensions
`dim_k ker(C^r)`, Cartier–Manin matrices, and the `a`-number `a(F) = dim_k ker(C)` on global
regular differentials `Ω_F(0) = H^0(C, Ω^1)`.

## Main declarations

* `PaperLib.FunctionField.separatingPBasis`, `PaperLib.FunctionField.separatingPBasisCoeff`:
  `p`-basis `1, x, …, x^{p-1}` of `F` over `F^p` for a separating element `x`, with unique
  `p`-th root coordinate expansion.
* `PaperLib.FunctionField.repartitionFrobenius`, `PaperLib.FunctionField.weilCartier`,
  `PaperLib.FunctionField.regularCartier`, `PaperLib.FunctionField.kaehlerCartier`: Frobenius on
  repartitions and Cartier operators on `Ω_F`, `Ω_F(0)`, and `Ω[F⁄k]`, commuting with
  `weilDifferentialCotrace` and satisfying `C(φ dx) = φ_{p-1} dx`.
* `PaperLib.FunctionField.regularCartierIterate`, `PaperLib.FunctionField.cartierRank`,
  `PaperLib.FunctionField.cartierKerDim`, `PaperLib.FunctionField.aNumber`,
  `PaperLib.FunctionField.cartierMatrix`: iterates `C^r`, Cartier ranks, kernel dimensions,
  `a`-number, Cartier–Manin matrix, rank-nullity, isomorphism and constant-extension invariance.
* `PaperLib.FunctionField.cartierRank_ratFunc`,
  `PaperLib.FunctionField.ArtinSchreierMonomial.aNumber_functionField_three_two`,
  `PaperLib.FunctionField.ArtinSchreierMonomial.one_le_cartierRank_functionField_three_five`:
  concrete witnesses.

## References

* Vahid Nourozi, *Application of the Cartier Operator in Coding Theory*, arXiv:2401.01305 (2024)
  (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace PaperLib.FunctionField

open TauCeti Module KaehlerDifferential AlgebraicGeometry
open scoped _root_.IntermediateField WithZero

section SeparatingPBasis

variable {k F : Type*} [Field k] [PerfectField k] [Field F] [Algebra k F]

/-- Adjoining a separating element `x` to the Frobenius subfield `F^p` exhausts `F`. -/
theorem adjoin_fieldRange_frobenius_eq_top (hF : IsFunctionField k F) (p : ℕ) [Fact p.Prime]
    [CharP F p] {x : F} [Algebra.IsSeparable k⟮x⟯ F] :
    (frobenius F p).fieldRange⟮x⟯ = ⊤ := by
  have hx_not_mem := (hF.isSeparable_adjoin_iff_notMem_fieldRange_frobenius p x).mp inferInstance
  have hdeg : Module.finrank (frobenius F p).fieldRange F = p := hF.finrank_fieldRange_frobenius p
  let _ := Module.finite_of_finrank_pos (hdeg.symm ▸ (Fact.out : p.Prime).pos)
  have hmul : Module.finrank (frobenius F p).fieldRange (frobenius F p).fieldRange⟮x⟯ *
      Module.finrank (frobenius F p).fieldRange⟮x⟯ F = p :=
    (Module.finrank_mul_finrank (frobenius F p).fieldRange _ F).trans hdeg
  have hne1 : Module.finrank (frobenius F p).fieldRange (frobenius F p).fieldRange⟮x⟯ ≠ 1 :=
    fun h1 ↦ by
      have hmem : x ∈ (⊥ : IntermediateField (frobenius F p).fieldRange F) :=
        (IntermediateField.finrank_eq_one_iff.mp h1) ▸ IntermediateField.mem_adjoin_simple_self _ x
      obtain ⟨⟨_, y, rfl⟩, hy⟩ := IntermediateField.mem_bot.mp hmem
      exact hx_not_mem ⟨y, hy⟩
  rw [((Fact.out : p.Prime).eq_one_or_self_of_dvd _ ⟨_, hmul.symm⟩).resolve_left hne1] at hmul
  exact IntermediateField.finrank_eq_one_iff_eq_top.mp
    (Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos (hmul.trans (mul_one p).symm))

/-- The power basis `1, x, …, x^{p-1}` of `F` over `F^p` associated to a separating element `x`. -/
def separatingPBasis (hF : IsFunctionField k F) (p : ℕ) [Fact p.Prime] [CharP F p]
    {x : F} [Algebra.IsSeparable k⟮x⟯ F] : Basis (Fin p) (frobenius F p).fieldRange F :=
  have hdeg : Module.finrank (frobenius F p).fieldRange F = p := hF.finrank_fieldRange_frobenius p
  let _ := Module.finite_of_finrank_pos (hdeg.symm ▸ (Fact.out : p.Prime).pos)
  let pb := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral x)
    (adjoin_fieldRange_frobenius_eq_top hF p (x := x))
  pb.basis.reindex (finCongr (pb.finrank.symm.trans hdeg))

@[simp, grind =]
theorem separatingPBasis_apply (hF : IsFunctionField k F) (p : ℕ) [Fact p.Prime]
    [CharP F p] {x : F} [Algebra.IsSeparable k⟮x⟯ F] (s : Fin p) :
    separatingPBasis hF p (x := x) s = x ^ (s : ℕ) := by simp [separatingPBasis]

/-- The unique `p`-th root coefficients `(φ_0, …, φ_{p-1}) : Fin p → F` in the `p`-basis expansion
`z = ∑ s : Fin p, (φ_s)^p * x^s` relative to a separating element `x`. -/
def separatingPBasisCoeff (hF : IsFunctionField k F) (p : ℕ) [Fact p.Prime] [CharP k p]
    {x : F} [Algebra.IsSeparable k⟮x⟯ F] (z : F) (s : Fin p) : F :=
  let _ : CharP F p := charP_of_injective_algebraMap' k p
  (frobenius F p).rangeRestrictFieldEquiv.symm ((separatingPBasis hF p (x := x)).repr z s)

/-- Definitional unfolding of `separatingPBasisCoeff`. -/
theorem separatingPBasisCoeff_def (hF : IsFunctionField k F) (p : ℕ) [Fact p.Prime] [CharP k p]
    [CharP F p] {x : F} [Algebra.IsSeparable k⟮x⟯ F] (z : F) (s : Fin p) :
    separatingPBasisCoeff hF p (x := x) z s =
      (frobenius F p).rangeRestrictFieldEquiv.symm ((separatingPBasis hF p (x := x)).repr z s) := by
  unfold separatingPBasisCoeff; congr!

@[simp, grind =]
theorem separatingPBasisCoeff_pow_p (hF : IsFunctionField k F) (p : ℕ) [Fact p.Prime]
    [CharP k p] [CharP F p] {x : F} [Algebra.IsSeparable k⟮x⟯ F] (z : F) (s : Fin p) :
    (separatingPBasisCoeff hF p (x := x) z s) ^ p =
      ((separatingPBasis hF p (x := x)).repr z s : F) := by
  rw [separatingPBasisCoeff_def]; exact (frobenius F p).rangeRestrictFieldEquiv_apply_symm_apply _

/-- **Explicit `p`-basis expansion**: `z = ∑ s : Fin p, (φ_s)^p * x^s`. -/
theorem sum_separatingPBasisCoeff_pow_mul_eq (hF : IsFunctionField k F) (p : ℕ) [Fact p.Prime]
    [CharP k p] {x : F} [Algebra.IsSeparable k⟮x⟯ F] (z : F) :
    ∑ s : Fin p, (separatingPBasisCoeff hF p (x := x) z s) ^ p * x ^ (s : ℕ) = z := by
  let _ : CharP F p := charP_of_injective_algebraMap' k p
  conv_rhs => rw [← (separatingPBasis hF p (x := x)).sum_repr z]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [separatingPBasisCoeff_pow_p, separatingPBasis_apply, Subfield.smul_def, smul_eq_mul]

/-- **Uniqueness of the `p`-basis expansion**: if `z = ∑ s : Fin p, (φ s)^p * x^s`, then
`φ = separatingPBasisCoeff hF p z`. -/
theorem eq_separatingPBasisCoeff_of_sum_eq (hF : IsFunctionField k F) (p : ℕ) [Fact p.Prime]
    [CharP k p] {x : F} [Algebra.IsSeparable k⟮x⟯ F] {z : F} {φ : Fin p → F}
    (hφ : ∑ s : Fin p, (φ s) ^ p * x ^ (s : ℕ) = z) :
    φ = separatingPBasisCoeff hF p (x := x) z := by
  let _ : CharP F p := charP_of_injective_algebraMap' k p; funext s
  have hsum : ∑ i : Fin p, (frobenius F p).rangeRestrictField (φ i) •
      separatingPBasis hF p (x := x) i = z := by
    rw [← hφ]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [separatingPBasis_apply, Subfield.smul_def, RingHom.coe_rangeRestrictField, frobenius_def,
        smul_eq_mul]
  have hrepr := congrArg (fun v ↦ (separatingPBasis hF p (x := x)).repr v s) hsum
  rw [Basis.repr_sum_self] at hrepr; apply (frobenius F p).injective
  rw [frobenius_def, frobenius_def, separatingPBasisCoeff_pow_p, ← hrepr,
    RingHom.coe_rangeRestrictField, frobenius_def]

/-- **Existence and uniqueness of the separating `p`-basis expansion**. -/
theorem existsUnique_sum_pow_mul_pow_eq (hF : IsFunctionField k F) (p : ℕ) [Fact p.Prime]
    [CharP k p] {x : F} [Algebra.IsSeparable k⟮x⟯ F] (z : F) :
    ∃! φ : Fin p → F, ∑ s : Fin p, (φ s) ^ p * x ^ (s : ℕ) = z :=
  ⟨separatingPBasisCoeff hF p (x := x) z, sum_separatingPBasisCoeff_pow_mul_eq hF p z,
    fun _ hφ ↦ eq_separatingPBasisCoeff_of_sum_eq hF p hφ⟩

@[simp, grind =] theorem separatingPBasisCoeff_zero (hF : IsFunctionField k F) (p : ℕ)
    [Fact p.Prime] [CharP k p] {x : F} [Algebra.IsSeparable k⟮x⟯ F] (s : Fin p) :
    separatingPBasisCoeff hF p (x := x) 0 s = 0 := by simp [separatingPBasisCoeff]

@[simp, grind =] theorem separatingPBasisCoeff_add (hF : IsFunctionField k F) (p : ℕ) [Fact p.Prime]
    [CharP k p] {x : F} [Algebra.IsSeparable k⟮x⟯ F] (y z : F) (s : Fin p) :
    separatingPBasisCoeff hF p (x := x) (y + z) s =
      separatingPBasisCoeff hF p (x := x) y s + separatingPBasisCoeff hF p (x := x) z s := by
  simp [separatingPBasisCoeff]

@[simp, grind =] theorem separatingPBasisCoeff_neg (hF : IsFunctionField k F) (p : ℕ) [Fact p.Prime]
    [CharP k p] {x : F} [Algebra.IsSeparable k⟮x⟯ F] (z : F) (s : Fin p) :
    separatingPBasisCoeff hF p (x := x) (-z) s = -separatingPBasisCoeff hF p (x := x) z s := by
  simp [separatingPBasisCoeff]

@[simp, grind =] theorem separatingPBasisCoeff_sub (hF : IsFunctionField k F) (p : ℕ) [Fact p.Prime]
    [CharP k p] {x : F} [Algebra.IsSeparable k⟮x⟯ F] (y z : F) (s : Fin p) :
    separatingPBasisCoeff hF p (x := x) (y - z) s =
      separatingPBasisCoeff hF p (x := x) y s - separatingPBasisCoeff hF p (x := x) z s := by
  simp [separatingPBasisCoeff]

@[simp, grind =]
theorem separatingPBasisCoeff_pow_mul (hF : IsFunctionField k F) (p : ℕ) [Fact p.Prime]
    [CharP k p] {x : F} [Algebra.IsSeparable k⟮x⟯ F] (u z : F) (s : Fin p) :
    separatingPBasisCoeff hF p (x := x) (u ^ p * z) s =
      u * separatingPBasisCoeff hF p (x := x) z s := by
  have hsum : ∑ i : Fin p, (u * separatingPBasisCoeff hF p (x := x) z i) ^ p * x ^ (i : ℕ) =
      u ^ p * z := calc
    _ = ∑ i : Fin p, u ^ p * ((separatingPBasisCoeff hF p (x := x) z i) ^ p * x ^ (i : ℕ)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, mul_assoc]
    _ = u ^ p * ∑ i : Fin p, (separatingPBasisCoeff hF p (x := x) z i) ^ p * x ^ (i : ℕ) :=
          (Finset.mul_sum _ _ _).symm
    _ = u ^ p * z := by rw [sum_separatingPBasisCoeff_pow_mul_eq]
  exact congrFun (eq_separatingPBasisCoeff_of_sum_eq hF p hsum).symm s

@[simp, grind =]
theorem separatingPBasisCoeff_pow_x (hF : IsFunctionField k F) (p : ℕ) [Fact p.Prime] [CharP k p]
    {x : F} [Algebra.IsSeparable k⟮x⟯ F] (s s' : Fin p) :
    separatingPBasisCoeff hF p (x := x) (x ^ (s : ℕ)) s' = if s' = s then 1 else 0 := by
  classical
  have hsum : ∑ i : Fin p, (if i = s then (1 : F) else 0) ^ p * x ^ (i : ℕ) = x ^ (s : ℕ) := by
    rw [Finset.sum_eq_single s]
    · simp
    · intro i _ his; simp [his, zero_pow (Fact.out : p.Prime).ne_zero]
    · intro hs; exact (hs (Finset.mem_univ s)).elim
  exact congrFun (eq_separatingPBasisCoeff_of_sum_eq hF p hsum).symm s'

end SeparatingPBasis

section CartierOperator

section RepartitionAndWeil

variable {k F : Type*} [Field k] [PerfectField k] [Field F] [Algebra k F]

omit [PerfectField k] in
private lemma weilDifferentialSpaceModule_smul_eq (hF : IsFunctionField k F) (f : F)
    (ω : ↥(weilDifferentialSpace k F)) :
    let _ := weilDifferentialSpaceModule hF
    f • ω = weilDifferentialSpaceMul hF f ω := by
  let _ := weilDifferentialSpaceModule hF
  exact Subtype.ext ((coe_weilDifferentialSpaceModule_smul hF f ω).trans
    (coe_weilDifferentialSpaceMul_apply hF f ω).symm)

omit [PerfectField k] in
/-- Entrywise `p`-th powers preserve `repartitionSpace k F`. -/
theorem pow_mem_repartitionSpace (p : ℕ) {a : Place k F → F}
    (ha : a ∈ repartitionSpace k F) : (fun P ↦ a P ^ p) ∈ repartitionSpace k F := by
  rw [mem_repartitionSpace_iff] at ha ⊢
  exact ha.mono fun P hP ↦ by rw [map_pow]; exact pow_le_one hP p

/-- Entrywise `p`-th power on `A_F`, as a `frobeniusEquiv k p`-semilinear map. -/
def repartitionFrobenius (p : ℕ) [Fact p.Prime] [CharP k p] :
    ↥(repartitionSpace k F) →ₛₗ[(frobeniusEquiv k p : k →+* k)] ↥(repartitionSpace k F) where
  toFun a := ⟨fun P ↦ (a : Place k F → F) P ^ p, pow_mem_repartitionSpace p a.property⟩
  map_add' a b := by
    let _ : CharP F p := charP_of_injective_algebraMap' k p
    exact Subtype.ext <| funext fun P ↦ add_pow_char (a.val P) (b.val P) p
  map_smul' c a := Subtype.ext <| funext fun P ↦ by
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, Algebra.smul_def, mul_pow,
      RingHom.coe_coe, frobeniusEquiv_def, map_pow]

/-- Definitional unfolding of `repartitionFrobenius` at a place. -/
@[simp, grind =]
theorem coe_repartitionFrobenius_apply (p : ℕ) [Fact p.Prime] [CharP k p]
    (a : ↥(repartitionSpace k F)) (P : Place k F) :
    ((repartitionFrobenius p a : ↥(repartitionSpace k F)) : Place k F → F) P =
      (a : Place k F → F) P ^ p := (rfl)

@[simp, grind =]
theorem repartitionFrobenius_singleRepartition (p : ℕ) [Fact p.Prime] [CharP k p]
    (P : Place k F) (u : F) :
    repartitionFrobenius p (singleRepartition P u) = singleRepartition P (u ^ p) :=
  Subtype.ext <| funext fun Q ↦ by
    rcases eq_or_ne Q P with rfl | hQ <;>
      simp [*, singleRepartition_of_ne, zero_pow (Fact.out : p.Prime).ne_zero]

@[simp, grind =]
theorem repartitionFrobenius_repartitionMul (hF : IsFunctionField k F) (p : ℕ) [Fact p.Prime]
    [CharP k p] (z : F) (a : ↥(repartitionSpace k F)) :
    repartitionFrobenius p (repartitionMul hF z a) =
      repartitionMul hF (z ^ p) (repartitionFrobenius p a) :=
  Subtype.ext <| funext fun P ↦ by
    rw [coe_repartitionFrobenius_apply, coe_repartitionMul_apply, Pi.smul_apply, smul_eq_mul,
      mul_pow, coe_repartitionMul_apply, Pi.smul_apply, smul_eq_mul, coe_repartitionFrobenius_apply]

theorem repartitionFrobenius_mem_diagonalRepartitions (p : ℕ) [Fact p.Prime] [CharP k p]
    {a : ↥(repartitionSpace k F)} (ha : (a : Place k F → F) ∈ diagonalRepartitions k F) :
    ((repartitionFrobenius p a : ↥(repartitionSpace k F)) : Place k F → F) ∈
      diagonalRepartitions k F := by
  obtain ⟨f, hf⟩ := mem_diagonalRepartitions_iff.mp ha
  exact mem_diagonalRepartitions_iff.mpr ⟨f ^ p, funext fun P ↦ by simp [← hf]⟩

theorem repartitionFrobenius_mem_adeleFiltration (p : ℕ) [Fact p.Prime] [CharP k p]
    {D : Divisor k F} {a : ↥(repartitionSpace k F)}
    (ha : (a : Place k F → F) ∈ adeleFiltration D) :
    ((repartitionFrobenius p a : ↥(repartitionSpace k F)) : Place k F → F) ∈
      adeleFiltration ((p : ℤ) • D) := by
  rw [mem_adeleFiltration_iff] at ha ⊢; intro P
  rw [coe_repartitionFrobenius_apply, map_pow, WeilDivisor.coeff_zsmul, ← nsmul_eq_mul,
    WithZero.exp_nsmul]
  exact pow_le_pow_left (ha P) p

omit [PerfectField k] in
private lemma zsmul_inf_zero_le (p : ℕ) [Fact p.Prime] (D : Divisor k F) :
    (p : ℤ) • (D ⊓ 0) ≤ D := by
  rw [WeilDivisor.le_iff]; intro P
  rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_inf, WeilDivisor.coeff_zero]
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  rcases le_or_gt 0 (D.coeff P) with hP | hP
  · rw [min_eq_right hP, mul_zero]; exact hP
  · rw [min_eq_left hP.le]; nlinarith

/-- The `(frobeniusEquiv k p).symm`-semilinear transpose of `repartitionFrobenius p` on
`Dual k A_F`. -/
def repartitionDualCartier (p : ℕ) [Fact p.Prime] [CharP k p] :
    Module.Dual k ↥(repartitionSpace k F) →ₛₗ[((frobeniusEquiv k p).symm : k →+* k)]
      Module.Dual k ↥(repartitionSpace k F) where
  toFun ω := { toFun a := (frobeniusEquiv k p).symm (ω (repartitionFrobenius p a)),
               map_add' a b := by simp, map_smul' c a := by simp }
  map_add' ω η := LinearMap.ext fun a ↦ by simp
  map_smul' c ω := LinearMap.ext fun a ↦ by simp

@[simp, grind =] theorem repartitionDualCartier_apply_apply (p : ℕ) [Fact p.Prime] [CharP k p]
    (ω : Module.Dual k ↥(repartitionSpace k F)) (a : ↥(repartitionSpace k F)) :
    repartitionDualCartier p ω a = (frobeniusEquiv k p).symm (ω (repartitionFrobenius p a)) := (rfl)

theorem repartitionDualCartier_mem_weilDifferentialFiltration (p : ℕ) [Fact p.Prime] [CharP k p]
    {D : Divisor k F} {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hω : ω ∈ weilDifferentialFiltration D) :
    repartitionDualCartier p ω ∈ weilDifferentialFiltration (D ⊓ 0) := by
  refine mem_weilDifferentialFiltration_of_apply_eq_zero (fun a ha ↦ ?_) (fun a ha ↦ ?_)
  · have hmem := adeleFiltration_mono (zsmul_inf_zero_le p D)
      (repartitionFrobenius_mem_adeleFiltration p ha)
    rw [repartitionDualCartier_apply_apply,
      weilDifferentialFiltration_apply_eq_zero_of_mem_adeleFiltration hω _ hmem, map_zero]
  · rw [repartitionDualCartier_apply_apply,
      weilDifferentialFiltration_apply_eq_zero_of_mem_diagonalRepartitions hω _
        (repartitionFrobenius_mem_diagonalRepartitions p ha), map_zero]

theorem repartitionDualCartier_mem_weilDifferentialSpace (p : ℕ) [Fact p.Prime] [CharP k p]
    {ω : Module.Dual k ↥(repartitionSpace k F)} (hω : ω ∈ weilDifferentialSpace k F) :
    repartitionDualCartier p ω ∈ weilDifferentialSpace k F := by
  obtain ⟨D, hD⟩ := mem_weilDifferentialSpace_iff.mp hω
  exact weilDifferentialFiltration_le_weilDifferentialSpace (D ⊓ 0)
    (repartitionDualCartier_mem_weilDifferentialFiltration p hD)

/-- **The intrinsic Cartier operator on Weil differentials**: for `ω ∈ Ω_F` and `a ∈ A_F`,
`(weilCartier p ω) a = (frobeniusEquiv k p).symm (ω (repartitionFrobenius p a))`. -/
def weilCartier (p : ℕ) [Fact p.Prime] [CharP k p] :
    ↥(weilDifferentialSpace k F) →ₛₗ[((frobeniusEquiv k p).symm : k →+* k)]
      ↥(weilDifferentialSpace k F) where
  toFun ω := ⟨repartitionDualCartier p ω.val,
    repartitionDualCartier_mem_weilDifferentialSpace p ω.property⟩
  map_add' ω η := Subtype.ext (map_add (repartitionDualCartier p) ω.val η.val)
  map_smul' c ω := Subtype.ext (map_smulₛₗ (repartitionDualCartier p) c ω.val)

@[simp, grind =] theorem coe_weilCartier_apply (p : ℕ) [Fact p.Prime] [CharP k p]
    (ω : ↥(weilDifferentialSpace k F)) :
    (weilCartier p ω : Module.Dual k ↥(repartitionSpace k F)) =
      repartitionDualCartier p ω.val := (rfl)

/-- Definitional unfolding of `weilCartier` on a repartition. -/
@[grind =] theorem weilCartier_def (p : ℕ) [Fact p.Prime] [CharP k p]
    (ω : ↥(weilDifferentialSpace k F)) (a : ↥(repartitionSpace k F)) :
    (weilCartier p ω : Module.Dual k ↥(repartitionSpace k F)) a =
      (frobeniusEquiv k p).symm
        ((ω : Module.Dual k ↥(repartitionSpace k F)) (repartitionFrobenius p a)) := (rfl)

/-- If `ω ∈ Ω_F(D)`, then `weilCartier p ω ∈ Ω_F(D ⊓ 0)`. -/
theorem weilCartier_mem_weilDifferentialFiltration (p : ℕ) [Fact p.Prime] [CharP k p]
    {D : Divisor k F} (ω : ↥(weilDifferentialSpace k F))
    (hω : (ω : Module.Dual k ↥(repartitionSpace k F)) ∈ weilDifferentialFiltration D) :
    (weilCartier p ω : Module.Dual k ↥(repartitionSpace k F)) ∈
      weilDifferentialFiltration (D ⊓ 0) :=
  repartitionDualCartier_mem_weilDifferentialFiltration p hω

/-- **The regular Cartier operator** on global regular Weil differentials `Ω_F(0) = H^0(C, Ω^1)`. -/
def regularCartier (p : ℕ) [Fact p.Prime] [CharP k p] :
    ↥(weilDifferentialFiltration (0 : Divisor k F)) →ₛₗ[((frobeniusEquiv k p).symm : k →+* k)]
      ↥(weilDifferentialFiltration (0 : Divisor k F)) where
  toFun ω := ⟨repartitionDualCartier p ω.val,
    by simpa only [inf_idem] using
      repartitionDualCartier_mem_weilDifferentialFiltration p ω.property⟩
  map_add' ω η := Subtype.ext (map_add (repartitionDualCartier p) ω.val η.val)
  map_smul' c ω := Subtype.ext (map_smulₛₗ (repartitionDualCartier p) c ω.val)

@[simp, grind =] theorem coe_regularCartier_apply (p : ℕ) [Fact p.Prime] [CharP k p]
    (ω : ↥(weilDifferentialFiltration (0 : Divisor k F))) :
    (regularCartier p ω : Module.Dual k ↥(repartitionSpace k F)) =
      repartitionDualCartier p ω.val := (rfl)

/-- Definitional unfolding of `regularCartier` on a repartition. -/
@[grind =] theorem regularCartier_def (p : ℕ) [Fact p.Prime] [CharP k p]
    (ω : ↥(weilDifferentialFiltration (0 : Divisor k F))) (a : ↥(repartitionSpace k F)) :
    (regularCartier p ω : Module.Dual k ↥(repartitionSpace k F)) a =
      (frobeniusEquiv k p).symm
        ((ω : Module.Dual k ↥(repartitionSpace k F)) (repartitionFrobenius p a)) := (rfl)

@[grind =] theorem coe_weilCartier_of_mem_zero (p : ℕ) [Fact p.Prime] [CharP k p]
    (ω : ↥(weilDifferentialFiltration (0 : Divisor k F))) :
    (weilCartier p ⟨ω.val, weilDifferentialFiltration_le_weilDifferentialSpace 0 ω.property⟩ :
        Module.Dual k ↥(repartitionSpace k F)) =
      (regularCartier p ω : Module.Dual k ↥(repartitionSpace k F)) := by ext a; rfl

/-- **`p⁻¹`-semilinearity over `F`**: `weilCartier p (z ^ p · ω) = z · weilCartier p ω`. -/
@[grind =]
theorem weilCartier_weilDifferentialSpaceMul_pow (hF : IsFunctionField k F) (p : ℕ) [Fact p.Prime]
    [CharP k p] (z : F) (ω : ↥(weilDifferentialSpace k F)) :
    weilCartier p (weilDifferentialSpaceMul hF (z ^ p) ω) =
      weilDifferentialSpaceMul hF z (weilCartier p ω) := by
  refine Subtype.ext <| LinearMap.ext fun a ↦ ?_
  rw [coe_weilDifferentialSpaceMul_apply, repartitionDualMul_apply_apply, weilCartier_def,
    weilCartier_def, coe_weilDifferentialSpaceMul_apply, repartitionDualMul_apply_apply,
    repartitionFrobenius_repartitionMul]

/-- **Local component formula for `weilCartier`**:
`(weilCartier p ω)_P (u) = (frobeniusEquiv k p).symm (ω_P (u ^ p))`. -/
@[grind =]
theorem repartitionDualComponent_weilCartier (p : ℕ) [Fact p.Prime] [CharP k p]
    (ω : ↥(weilDifferentialSpace k F)) (P : Place k F) (u : F) :
    repartitionDualComponent (weilCartier p ω : Module.Dual k ↥(repartitionSpace k F)) P u =
      (frobeniusEquiv k p).symm
        (repartitionDualComponent (ω : Module.Dual k ↥(repartitionSpace k F)) P (u ^ p)) := by
  rw [repartitionDualComponent_apply, weilCartier_def, repartitionFrobenius_singleRepartition,
    repartitionDualComponent_apply]

end RepartitionAndWeil

section TraceAndCotrace

/-- In prime characteristic `p`, the field trace of a finite separable extension commutes with
`p`-th powers: `Tr_{L/E}(x ^ p) = (Tr_{L/E}(x)) ^ p`. -/
theorem trace_pow_char_of_isSeparable {E L : Type*} [Field E] [Field L] [Algebra E L]
    [FiniteDimensional E L] [Algebra.IsSeparable E L] (p : ℕ) [Fact p.Prime] [CharP E p]
    (x : L) : Algebra.trace E L (x ^ p) = (Algebra.trace E L x) ^ p := by
  let Ω := AlgebraicClosure E
  let _ : CharP Ω p := charP_of_injective_algebraMap' E p
  apply (algebraMap E Ω).injective
  rw [RingHom.map_pow, trace_eq_sum_embeddings Ω (x := x ^ p),
    trace_eq_sum_embeddings Ω (x := x), ← frobenius_def (R := Ω), map_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [frobenius_def, map_pow]

/-- **Commutation of `weilCartier` with `weilDifferentialCotrace`** along any finite separable
extension `(F / k) ⊆ (F' / k')` over perfect constant fields of characteristic `p`. -/
theorem weilCartier_weilDifferentialCotrace {k k' F F' : Type*} [Field k] [PerfectField k]
    [Field k'] [PerfectField k'] [Field F] [Field F'] {p : ℕ} [Fact p.Prime]
    [CharP k p] [CharP k' p] [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F']
    [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F']
    [FiniteDimensional k k'] [Algebra.IsSeparable k k']
    (hF : IsFunctionField k F) (hF' : IsFunctionField k' F')
    (ω : ↥(weilDifferentialSpace k F)) :
    weilCartier p (weilDifferentialCotrace k' F' hF hF' ω) =
      weilDifferentialCotrace k' F' hF hF' (weilCartier p ω) := by
  let _ : CharP F p := charP_of_injective_algebraMap' k p
  refine Subtype.ext <| eq_of_trace_apply_relativeRepartitionPullback_eq (k := k) (F := F) hF'
    (weilCartier p (weilDifferentialCotrace k' F' hF hF' ω)).property
    (weilDifferentialCotrace k' F' hF hF' (weilCartier p ω)).property fun β ↦ ?_
  let βp : ↥(relativeRepartitionSpace k F F') := ⟨fun P ↦ (β : Place k F → F') P ^ p,
    mem_relativeRepartitionSpace_iff.mpr
      ((mem_relativeRepartitionSpace_iff.mp β.property).mono fun _ hP ↦ hP.pow p)⟩
  have hpull : repartitionFrobenius p (relativeRepartitionPullback k k' F F' β) =
      relativeRepartitionPullback k k' F F' βp := Subtype.ext <| funext fun P' ↦ by simp [βp]
  have htr : repartitionTrace k F F' hF βp =
      repartitionFrobenius p (repartitionTrace k F F' hF β) :=
    Subtype.ext <| funext fun P ↦ by
      simp [βp, repartitionTrace_apply, trace_pow_char_of_isSeparable p]
  have htr_frob (c : k') : Algebra.trace k k' ((frobeniusEquiv k' p).symm c) =
      (frobeniusEquiv k p).symm (Algebra.trace k k' c) := (frobeniusEquiv k p).injective <| by
    rw [RingEquiv.apply_symm_apply, frobeniusEquiv_def, ← trace_pow_char_of_isSeparable p,
      frobeniusEquiv_symm_pow_p]
  rw [weilCartier_def, hpull, htr_frob, trace_weilDifferentialCotrace_apply,
    trace_weilDifferentialCotrace_apply, weilCartier_def, htr]

end TraceAndCotrace

section SeparatingFormulaAndKaehler

variable {k F : Type*} [Field k] [PerfectField k] [Field F] [Algebra k F]

private lemma ratFunc_weilCartier_mem_filtration (p : ℕ) [Fact p.Prime] [CharP k p]
    (s : Fin p) {n : ℤ} (hn : (s : ℕ) + 2 ≤ n * p) :
    (weilCartier p (weilDifferentialSpaceMul (IsFunctionField.ratFunc k)
        ((RatFunc.X : RatFunc k) ^ (s : ℕ))
        ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩) :
        Module.Dual k ↥(repartitionSpace k (RatFunc k))) ∈
      weilDifferentialFiltration ((-n) • WeilDivisor.ofPoint (Place.infty k)) := by
  set ωs := weilCartier p (weilDifferentialSpaceMul (IsFunctionField.ratFunc k)
    ((RatFunc.X : RatFunc k) ^ (s : ℕ)) ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩)
  rw [mem_weilDifferentialFiltration_iff_repartitionDualComponent_eq_zero ωs.property]; intro P u hu
  rw [repartitionDualComponent_weilCartier, coe_weilDifferentialSpaceMul_apply,
    repartitionDualComponent_repartitionDualMul]
  refine (RingEquiv.map_eq_zero_iff (frobeniusEquiv k p).symm).mpr
    (repartitionDualComponent_apply_eq_zero_of_le (isGreatest_ratFuncWeilDifferential k).1 P ?_)
  by_cases hP : P = Place.infty k
  · subst hP; rcases eq_or_ne u 0 with rfl | hu0
    · simp [zero_pow (Fact.out : p.Prime).ne_zero]
    · rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one,
        (Place.infty k).valuation_eq_exp_neg_ord hu0, WithZero.exp_le_exp] at hu
      have hne := mul_ne_zero (pow_ne_zero (s : ℕ) (RatFunc.X_ne_zero (K := k))) (pow_ne_zero p hu0)
      rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one,
        (Place.infty k).valuation_eq_exp_neg_ord hne, WithZero.exp_le_exp,
        (Place.infty k).ord_mul (pow_ne_zero _ RatFunc.X_ne_zero) (pow_ne_zero _ hu0),
        Place.ord_pow, Place.ord_pow, Place.ord_infty, RatFunc.intDegree_X]
      have hp0 : (0 : ℤ) ≤ p := by positivity
      nlinarith
  · rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hP, mul_zero,
      WithZero.exp_zero] at hu ⊢
    have hXint := not_not.mp (Place.X_notMem_integers_iff_eq_infty.not.mpr hP)
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one (pow_le_one (P.mem_integers_iff.mp hXint) _) (pow_le_one hu _)

/-- On `RatFunc k`, `weilCartier p (X ^ s · η)` equals `η` if `s = p - 1` and `0` otherwise. -/
theorem weilCartier_pow_X_ratFuncWeilDifferential (p : ℕ) [Fact p.Prime] [CharP k p] (s : Fin p) :
    weilCartier p (weilDifferentialSpaceMul (IsFunctionField.ratFunc k)
        ((RatFunc.X : RatFunc k) ^ (s : ℕ))
        ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩) =
      if (s : ℕ) = p - 1 then ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩
      else 0 := by
  let hFrat := IsFunctionField.ratFunc k
  set ωs := weilCartier p (weilDifferentialSpaceMul hFrat ((RatFunc.X : RatFunc k) ^ (s : ℕ))
    ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩)
  have hhp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hs_le : (s : ℕ) ≤ p - 1 := Nat.le_sub_one_of_lt s.isLt
  split_ifs with hs
  · have hmem2 := ratFunc_weilCartier_mem_filtration (k := k) p s (n := 2) (by omega)
    have hnorm : repartitionDualComponent (ωs : Module.Dual k ↥(repartitionSpace k (RatFunc k)))
        (Place.infty k) (RatFunc.X : RatFunc k)⁻¹ = -1 := by
      rw [repartitionDualComponent_weilCartier, coe_weilDifferentialSpaceMul_apply,
        repartitionDualComponent_repartitionDualMul]
      have hmul : (RatFunc.X : RatFunc k) ^ (s : ℕ) * ((RatFunc.X : RatFunc k)⁻¹) ^ p =
          (RatFunc.X : RatFunc k)⁻¹ := by
        rw [hs, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
          ← zpow_add₀ RatFunc.X_ne_zero, ← zpow_neg_one]; congr 1; omega
      rw [hmul, repartitionDualComponent_ratFuncWeilDifferential_inv_X, map_neg, map_one]
    have hωs0 : (ωs : Module.Dual k ↥(repartitionSpace k (RatFunc k))) ≠ 0 := fun h0 ↦ by
      rw [h0, repartitionDualComponent_apply, LinearMap.zero_apply] at hnorm
      exact one_ne_zero (neg_eq_zero.mp hnorm.symm)
    have hgreat : IsGreatest {D | (ωs : Module.Dual k _) ∈ weilDifferentialFiltration D}
        ((-2 : ℤ) • WeilDivisor.ofPoint (Place.infty k)) := by
      have hgreatW := isGreatest_weilDifferentialDivisor hFrat isIntegrallyClosedIn_ratFunc
        ωs.property hωs0
      have hdegW : Divisor.degree
          (weilDifferentialDivisor hFrat isIntegrallyClosedIn_ratFunc ωs.property hωs0) = -2 := by
        simpa [genus_ratFunc] using
          degree_weilDifferentialDivisor hFrat isIntegrallyClosedIn_ratFunc ωs.property hωs0
      have hdeg2 : Divisor.degree ((-2 : ℤ) • WeilDivisor.ofPoint (Place.infty k)) = -2 := by
        rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, Place.degree_infty]; norm_num
      rwa [Divisor.eq_of_le_of_degree_eq hFrat (hgreatW.2 hmem2) (hdeg2.trans hdegW.symm)]
    exact Subtype.ext (eq_ratFuncWeilDifferential hgreat hnorm)
  · have hmem1 := ratFunc_weilCartier_mem_filtration (k := k) p s (n := 1) (by omega)
    have hbot :
        weilDifferentialFiltration ((-1 : ℤ) • WeilDivisor.ofPoint (Place.infty k)) = ⊥ := by
      rw [weilDifferentialFiltration_eq_bot_iff_indexOfSpecialty_eq_zero hFrat
        isIntegrallyClosedIn_ratFunc, Divisor.indexOfSpecialty_def, genus_ratFunc]
      have hlt : ((-1 : ℤ) • WeilDivisor.ofPoint (Place.infty k)) < 0 := by
        rw [neg_one_zsmul, neg_lt_zero]
        refine lt_of_le_of_ne (WeilDivisor.ofPoint_nonneg _) fun h0 ↦ ?_
        have := congrArg Divisor.degree h0
        rw [Divisor.degree_zero, Divisor.degree_ofPoint, Place.degree_infty] at this; omega
      rw [Divisor.dim_eq_zero_of_lt_zero hFrat hlt, Divisor.degree_zsmul, Divisor.degree_ofPoint,
        Place.degree_infty]; norm_num
    rw [hbot, Submodule.mem_bot] at hmem1; exact Subtype.ext hmem1

/-- **Cartier's basis monomial formula on Weil differentials**: for any separating element `x` of
`F / k` and `s : Fin p`, `C(x ^ s · dx) = dx` if `s = p - 1` and `0` otherwise. -/
theorem weilCartier_pow_weilDifferentialOfSeparating (hF : IsFunctionField k F)
    (p : ℕ) [Fact p.Prime] [CharP k p] {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] (s : Fin p) :
    weilCartier p (weilDifferentialSpaceMul hF (x ^ (s : ℕ)) (weilDifferentialOfSeparating hF hx)) =
      if (s : ℕ) = p - 1 then weilDifferentialOfSeparating hF hx else 0 := by
  let _ := ratFuncAlgebraOfTranscendental hx
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental hx
  let _ := isFunctionField_iff_functionField.mp hF
  let _ := isSeparable_ratFuncAlgebraOfTranscendental hx
  let _ := weilDifferentialSpaceModule (IsFunctionField.ratFunc k)
  let _ := weilDifferentialSpaceModule hF
  have hX : algebraMap (RatFunc k) F ((RatFunc.X : RatFunc k) ^ (s : ℕ)) = x ^ (s : ℕ) := by
    rw [map_pow, algebraMap_ratFuncAlgebraOfTranscendental_X]
  rw [← weilDifferentialSpaceModule_smul_eq hF, weilDifferentialOfSeparating_def, ← hX,
    ← weilDifferentialCotrace_smul (IsFunctionField.ratFunc k) hF,
    weilCartier_weilDifferentialCotrace (IsFunctionField.ratFunc k) hF,
    weilDifferentialSpaceModule_smul_eq (IsFunctionField.ratFunc k),
    weilCartier_pow_X_ratFuncWeilDifferential]
  split_ifs <;> simp

/-- **Cartier's separating-coordinate formula (`eq-C2`) on Weil differentials**: for any
separating element `x` of `F / k` and any `φ : F`,
`C(φ · dx) = φ_{p-1} · dx`, where `φ = ∑_{s=0}^{p-1} φ_s^p x^s`. -/
theorem weilCartier_weilDifferentialSpaceMul_weilDifferentialOfSeparating
    (hF : IsFunctionField k F) (p : ℕ) [Fact p.Prime] [CharP k p] {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] (φ : F) :
    weilCartier p (weilDifferentialSpaceMul hF φ (weilDifferentialOfSeparating hF hx)) =
      weilDifferentialSpaceMul hF (separatingPBasisCoeff hF p (x := x) φ
        ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩)
        (weilDifferentialOfSeparating hF hx) := by
  let sMax : Fin p := ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩
  conv_lhs => rw [← sum_separatingPBasisCoeff_pow_mul_eq hF p (x := x) φ]
  rw [map_sum, LinearMap.sum_apply, map_sum, Finset.sum_eq_single sMax]
  · rw [map_mul, mul_apply_eq_comp, weilCartier_weilDifferentialSpaceMul_pow,
      weilCartier_pow_weilDifferentialOfSeparating]; simp [sMax]
  · intro s _ hs; have hs_ne : (s : ℕ) ≠ p - 1 := fun h ↦ hs (Fin.ext h)
    rw [map_mul, mul_apply_eq_comp, weilCartier_weilDifferentialSpaceMul_pow,
      weilCartier_pow_weilDifferentialOfSeparating]; simp [hs_ne]
  · intro h; exact (h (Finset.mem_univ sMax)).elim

/-- **Cartier's monomial power formula (`eq-C2`)**: for `m : ℕ` and separating `x`,
`C(x ^ m · dx) = x ^ ((m + 1) / p - 1) · dx` if `m % p = p - 1`, and `0` otherwise. -/
theorem weilCartier_pow_nat_weilDifferentialOfSeparating (hF : IsFunctionField k F)
    (p : ℕ) [Fact p.Prime] [CharP k p] {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] (m : ℕ) :
    weilCartier p (weilDifferentialSpaceMul hF (x ^ m) (weilDifferentialOfSeparating hF hx)) =
      if m % p = p - 1 then
        weilDifferentialSpaceMul hF (x ^ ((m + 1) / p - 1)) (weilDifferentialOfSeparating hF hx)
      else 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let r : Fin p := ⟨m % p, Nat.mod_lt m hp_pos⟩
  have hxpow : x ^ m = (x ^ (m / p)) ^ p * x ^ (r : ℕ) := by
    conv_lhs => rw [← Nat.div_add_mod m p]
    rw [pow_add, mul_comm p (m / p), pow_mul]
  rw [hxpow, map_mul, mul_apply_eq_comp, weilCartier_weilDifferentialSpaceMul_pow,
    weilCartier_pow_weilDifferentialOfSeparating, show (r : ℕ) = m % p from rfl]
  split_ifs with hmod
  · have hm1 : m + 1 = p * (m / p + 1) := by
      have := Nat.sub_add_cancel (Fact.out : p.Prime).one_le; nlinarith [Nat.div_add_mod m p]
    rw [hm1, Nat.mul_div_right _ hp_pos, Nat.add_sub_cancel]
  · rw [map_zero]

/-- The `(p - 1)`-st `p`-basis coefficient of `derivativeOfSeparating hx z` vanishes. -/
theorem separatingPBasisCoeff_pred_derivativeOfSeparating_eq_zero (hF : IsFunctionField k F)
    (p : ℕ) [Fact p.Prime] [CharP k p] {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] (z : F) :
    separatingPBasisCoeff hF p (x := x) (derivativeOfSeparating hx z)
      ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩ = 0 := by
  let _ : CharP F p := charP_of_injective_algebraMap' k p
  let sMax : Fin p := ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩
  have hder_pow_p (u : F) : derivativeOfSeparating hx (u ^ p) = 0 := by
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul]
  have hder : derivativeOfSeparating hx z =
      ∑ s : Fin p, (separatingPBasisCoeff hF p (x := x) z s) ^ p *
        ((s : ℕ) : F) * x ^ ((s : ℕ) - 1) := by
    conv_lhs => rw [← sum_separatingPBasisCoeff_pow_mul_eq hF p (x := x) z]
    rw [map_sum]; exact Finset.sum_congr rfl fun s _ ↦ by
      rw [Derivation.leibniz, hder_pow_p, smul_zero, add_zero, Derivation.leibniz_pow,
        derivativeOfSeparating_self, ← Nat.cast_smul_eq_nsmul F, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, mul_one, mul_assoc]
  rw [hder]
  refine Finset.sum_induction _ (fun y ↦ separatingPBasisCoeff hF p (x := x) y sMax = 0)
    (fun a b ha hb ↦ by rw [separatingPBasisCoeff_add, ha, hb, add_zero])
    (separatingPBasisCoeff_zero hF p sMax) fun s _ ↦ ?_
  rcases Nat.eq_zero_or_pos (s : ℕ) with hs0 | hs_pos
  · rw [hs0, Nat.cast_zero, mul_zero, zero_mul, separatingPBasisCoeff_zero]
  · let s' : Fin p := ⟨(s : ℕ) - 1, by omega⟩
    have hs_cast : ((s : ℕ) : F) = (algebraMap k F ((frobeniusEquiv k p).symm (s : k))) ^ p := by
      rw [← map_pow, frobeniusEquiv_symm_pow_p, map_natCast]
    rw [hs_cast, ← mul_pow, show x ^ ((s : ℕ) - 1) = x ^ (s' : ℕ) from rfl,
      separatingPBasisCoeff_pow_mul, separatingPBasisCoeff_pow_x]
    have hne : sMax ≠ s' := fun heq ↦ by
      have := congrArg Fin.val heq; dsimp [sMax, s'] at this; omega
    simp [hne]

/-- **Vanishing of `weilCartier` on exact differentials**: `C(dz) = C((dz/dx) · dx) = 0`. -/
@[simp, grind =]
theorem weilCartier_derivativeOfSeparating_eq_zero (hF : IsFunctionField k F)
    (p : ℕ) [Fact p.Prime] [CharP k p] {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] (z : F) :
    weilCartier p (weilDifferentialSpaceMul hF (derivativeOfSeparating hx z)
      (weilDifferentialOfSeparating hF hx)) = 0 := by
  rw [weilCartier_weilDifferentialSpaceMul_weilDifferentialOfSeparating,
    separatingPBasisCoeff_pred_derivativeOfSeparating_eq_zero, map_zero, LinearMap.zero_apply]

/-- **Logarithmic power identity on Weil differentials**: `C((z^{p-1} dz/dx) · dx) = (dz/dx) · dx`,
i.e. `C(z^{p-1} dz) = dz`. -/
@[grind =]
theorem weilCartier_pow_pred_mul_derivativeOfSeparating (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (p : ℕ) [Fact p.Prime] [CharP k p]
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] (z : F) :
    weilCartier p (weilDifferentialSpaceMul hF (z ^ (p - 1) * derivativeOfSeparating hx z)
      (weilDifferentialOfSeparating hF hx)) =
      weilDifferentialSpaceMul hF (derivativeOfSeparating hx z)
        (weilDifferentialOfSeparating hF hx) := by
  let _ := weilDifferentialSpaceModule hF
  let _ : CharP F p := charP_of_injective_algebraMap' k p
  by_cases hz : z ∈ (frobenius F p).fieldRange
  · obtain ⟨u, rfl⟩ := hz
    have hdz : derivativeOfSeparating hx (frobenius F p u) = 0 := by
      rw [frobenius_def, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F,
        CharP.cast_eq_zero, zero_smul]
    rw [hdz, mul_zero, map_zero, LinearMap.zero_apply, map_zero]
  · obtain ⟨hztr, hzsep⟩ :=
      hF.transcendental_and_isSeparable_adjoin_of_notMem_fieldRange_frobenius p hz
    let _ := hzsep
    have hchain := (weilDifferentialOfSeparating_eq_derivativeOfSeparating_smul hF hex hx
      hztr).trans (weilDifferentialSpaceModule_smul_eq hF _ _)
    rw [map_mul, mul_apply_eq_comp, ← hchain]
    let sMax : Fin p := ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩
    change weilCartier p (weilDifferentialSpaceMul hF (z ^ (sMax : ℕ))
      (weilDifferentialOfSeparating hF hztr)) = _
    rw [weilCartier_pow_weilDifferentialOfSeparating, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      hchain]

/-- **The Cartier operator on Kähler differentials `Ω[F⁄k]`**: when `k` is exact in `F`,
conjugating `weilCartier p` across `kaehlerDifferentialEquivWeilDifferentialOfSeparating`. -/
def kaehlerCartier (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    Ω[F⁄k] →ₛₗ[((frobeniusEquiv k p).symm : k →+* k)] Ω[F⁄k] :=
  let _ := weilDifferentialSpaceModule hF
  let _ := isScalarTower_weilDifferentialSpace hF
  let hx := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField.choose_spec.1
  let _ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField.choose_spec.2
  let e := kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx
  (e.symm.toLinearMap.restrictScalars k).comp
    ((weilCartier p).comp (e.toLinearMap.restrictScalars k))

/-- Characterization of `kaehlerCartier` via any separating element `x` of `F / k`. -/
theorem kaehlerDifferentialEquivWeilDifferentialOfSeparating_kaehlerCartier
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (p : ℕ) [Fact p.Prime] [CharP k p]
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] (ω : Ω[F⁄k]) :
    kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx (kaehlerCartier hF hex p ω) =
      weilCartier p (kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx ω) := by
  let _ := weilDifferentialSpaceModule hF
  let _ := isScalarTower_weilDifferentialSpace hF
  let hx₀ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField.choose_spec.1
  let _ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField.choose_spec.2
  have heq := kaehlerDifferentialEquivWeilDifferentialOfSeparating_eq hF hex hx hx₀
  change kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx
    ((kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx₀).symm
      (weilCartier p (kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx₀ ω))) = _
  rw [← heq, LinearEquiv.apply_symm_apply]

/-- Definitional unfolding of `kaehlerCartier` via any separating element `x`. -/
theorem kaehlerCartier_def (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (p : ℕ) [Fact p.Prime] [CharP k p] {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] (ω : Ω[F⁄k]) :
    kaehlerCartier hF hex p ω =
      (kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx).symm
        (weilCartier p (kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx ω)) := by
  let _ := weilDifferentialSpaceModule hF
  apply (kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx).injective
  rw [kaehlerDifferentialEquivWeilDifferentialOfSeparating_kaehlerCartier,
    LinearEquiv.apply_symm_apply]

/-- **`p⁻¹`-semilinearity of `kaehlerCartier` over `F`**. -/
@[simp, grind =]
theorem kaehlerCartier_pow_smul (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (p : ℕ) [Fact p.Prime] [CharP k p] (z : F) (ω : Ω[F⁄k]) :
    kaehlerCartier hF hex p (z ^ p • ω) = z • kaehlerCartier hF hex p ω := by
  let _ := weilDifferentialSpaceModule hF
  obtain ⟨x, hx, hsep⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  let _ := hsep
  apply (kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx).injective
  rw [kaehlerDifferentialEquivWeilDifferentialOfSeparating_kaehlerCartier, LinearEquiv.map_smul,
    LinearEquiv.map_smul, kaehlerDifferentialEquivWeilDifferentialOfSeparating_kaehlerCartier,
    weilDifferentialSpaceModule_smul_eq hF, weilDifferentialSpaceModule_smul_eq hF]
  exact weilCartier_weilDifferentialSpaceMul_pow hF p z _

/-- **Separating-coordinate formula for `kaehlerCartier`**:
`kaehlerCartier (φ • D k F x) = φ_{p-1} • D k F x`. -/
@[simp, grind =]
theorem kaehlerCartier_smul_D_ofSeparating (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (p : ℕ) [Fact p.Prime] [CharP k p]
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] (φ : F) :
    kaehlerCartier hF hex p (φ • D k F x) =
      separatingPBasisCoeff hF p (x := x) φ
        ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩ • D k F x := by
  let _ := weilDifferentialSpaceModule hF
  apply (kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx).injective
  rw [kaehlerDifferentialEquivWeilDifferentialOfSeparating_kaehlerCartier, LinearEquiv.map_smul,
    LinearEquiv.map_smul, kaehlerDifferentialEquivWeilDifferentialOfSeparating_D_self,
    weilDifferentialSpaceModule_smul_eq hF, weilDifferentialSpaceModule_smul_eq hF]
  exact weilCartier_weilDifferentialSpaceMul_weilDifferentialOfSeparating hF p hx φ

/-- **Exact Kähler differentials lie in the kernel of `kaehlerCartier`**. -/
@[simp, grind =]
theorem kaehlerCartier_D_eq_zero (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (p : ℕ) [Fact p.Prime] [CharP k p] (z : F) :
    kaehlerCartier hF hex p (D k F z) = 0 := by
  obtain ⟨x, hx, hsep⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  let _ := hsep
  rw [← derivativeOfSeparating_smul_D hx z, kaehlerCartier_smul_D_ofSeparating hF hex p hx,
    separatingPBasisCoeff_pred_derivativeOfSeparating_eq_zero, zero_smul]

/-- **Logarithmic power identity for `kaehlerCartier`**:
`kaehlerCartier (z ^ (p - 1) • D k F z) = D k F z`. -/
@[simp, grind =]
theorem kaehlerCartier_pow_pred_smul_D (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (p : ℕ) [Fact p.Prime] [CharP k p] (z : F) :
    kaehlerCartier hF hex p (z ^ (p - 1) • D k F z) = D k F z := by
  let _ := weilDifferentialSpaceModule hF
  obtain ⟨x, hx, hsep⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  let _ := hsep
  apply (kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx).injective
  rw [kaehlerDifferentialEquivWeilDifferentialOfSeparating_kaehlerCartier, LinearEquiv.map_smul,
    kaehlerDifferentialEquivWeilDifferentialOfSeparating_D, smul_smul,
    weilDifferentialSpaceModule_smul_eq hF, weilDifferentialSpaceModule_smul_eq hF]
  exact weilCartier_pow_pred_mul_derivativeOfSeparating hF hex p hx z

end SeparatingFormulaAndKaehler

end CartierOperator

section CartierInvariants

section SemilinearLinearAlgebra

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

private theorem finrank_eq_of_semilinearEquiv {k k' V W : Type*} [Field k] [Field k']
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k' W]
    {σ : k ≃+* k'} (e : V ≃ₛₗ[(σ : k →+* k')] W) : Module.finrank k V = Module.finrank k' W := by
  have h := lift_rank_eq_of_equiv_equiv σ e.toAddEquiv σ.bijective fun r v ↦ e.map_smulₛₗ r v
  simpa [Module.finrank] using congrArg Cardinal.toNat h

private theorem finrank_range_add_finrank_ker_semilinear {k k' V W : Type*} [Field k] [Field k']
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k' W] [FiniteDimensional k V]
    {σ : k ≃+* k'} (f : V →ₛₗ[(σ : k →+* k')] W) :
    Module.finrank k' (LinearMap.range f) + Module.finrank k (LinearMap.ker f) =
      Module.finrank k V := by
  let fbar : (V ⧸ LinearMap.ker f) →ₛₗ[(σ : k →+* k')] LinearMap.range f :=
    (LinearMap.ker f).liftQ f.rangeRestrict fun v hv ↦ by simp [LinearMap.mem_ker.mp hv]
  have hbij : Function.Bijective fbar := by
    refine ⟨fun x y hxy ↦ ?_, fun ⟨_, u, hu⟩ ↦ ⟨Submodule.Quotient.mk u, Subtype.ext hu⟩⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [Submodule.Quotient.eq, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact congrArg Subtype.val hxy
  rw [← finrank_eq_of_semilinearEquiv (LinearEquiv.ofBijective fbar hbij),
    Submodule.finrank_quotient_add_finrank]

end SemilinearLinearAlgebra

section IteratesAndRanks

/-- The `r`-th iterate `C^r` of the regular Cartier operator on `Ω_F(0) = H^0(C, Ω^1)`,
semilinear with respect to `(frobeniusEquiv k p).symm ^ r`. -/
def regularCartierIterate {k F : Type*} [Field k] [PerfectField k] [Field F] [Algebra k F]
    (p : ℕ) [Fact p.Prime] [CharP k p] : (r : ℕ) →
      ↥(weilDifferentialFiltration (0 : Divisor k F)) →ₛₗ[
        (((frobeniusEquiv k p).symm ^ r : k ≃+* k) : k →+* k)]
      ↥(weilDifferentialFiltration (0 : Divisor k F))
  | 0 => LinearMap.id
  | r + 1 =>
    { toFun ω := regularCartier p (regularCartierIterate p r ω)
      map_add' ω η := by rw [map_add, map_add]
      map_smul' c ω := by
        rw [map_smulₛₗ, map_smulₛₗ]; congr 1
        change ((frobeniusEquiv k p).symm (((frobeniusEquiv k p).symm ^ r) c)) =
          (((frobeniusEquiv k p).symm ^ (r + 1)) c)
        rw [pow_succ']; rfl }

/-- The **`r`-th Cartier rank** `rk(C^r) = dim_k(im(C^r))` of `F / k`. -/
def cartierRank (k F : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [Field F] [Algebra k F] (r : ℕ) : ℕ :=
  Module.finrank k (LinearMap.range (regularCartierIterate (k := k) (F := F) p r))

/-- Definitional unfolding of `cartierRank`. -/
theorem cartierRank_def (k F : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [Field F] [Algebra k F] (r : ℕ) : cartierRank k F p r =
      Module.finrank k (LinearMap.range (regularCartierIterate (k := k) (F := F) p r)) := (rfl)

/-- The **dimension of the kernel of `C^r`** on `Ω_F(0)`: `dim_k(ker(C^r))`. -/
def cartierKerDim (k F : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [Field F] [Algebra k F] (r : ℕ) : ℕ :=
  Module.finrank k (LinearMap.ker (regularCartierIterate (k := k) (F := F) p r))

/-- Definitional unfolding of `cartierKerDim`. -/
theorem cartierKerDim_def (k F : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime]
    [CharP k p] [Field F] [Algebra k F] (r : ℕ) : cartierKerDim k F p r =
      Module.finrank k (LinearMap.ker (regularCartierIterate (k := k) (F := F) p r)) := (rfl)

/-- The **`a`-number** of a function field `F / k`: `a(F) = dim_k(ker(C))` on `H^0(C, Ω^1)`. -/
def aNumber (k F : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [Field F] [Algebra k F] : ℕ :=
  Module.finrank k (LinearMap.ker (regularCartier (k := k) (F := F) p))

/-- Definitional unfolding of `aNumber`. -/
theorem aNumber_def (k F : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [Field F] [Algebra k F] :
    aNumber k F p = Module.finrank k (LinearMap.ker (regularCartier (k := k) (F := F) p)) := (rfl)

/-- `aNumber k F p = cartierKerDim k F p 1`. -/
theorem aNumber_eq_cartierKerDim_one (k F : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime]
    [CharP k p] [Field F] [Algebra k F] : aNumber k F p = cartierKerDim k F p 1 := by
  have hker : LinearMap.ker (regularCartier (k := k) (F := F) p) =
      LinearMap.ker (regularCartierIterate (k := k) (F := F) p 1) := by ext ω; rfl
  rw [aNumber_def, cartierKerDim_def, hker]

@[simp, grind =]
theorem cartierKerDim_zero (k F : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime]
    [CharP k p] [Field F] [Algebra k F] : cartierKerDim k F p 0 = 0 := by
  rw [cartierKerDim_def, show LinearMap.ker (regularCartierIterate (k := k) (F := F) p 0) = ⊥ from
    LinearMap.ker_id, finrank_bot]

section Implicit

variable {k F : Type*} [Field k] [PerfectField k] [Field F] [Algebra k F]

@[simp, grind =] theorem regularCartierIterate_zero_apply (p : ℕ) [Fact p.Prime] [CharP k p]
    (ω : ↥(weilDifferentialFiltration (0 : Divisor k F))) : regularCartierIterate p 0 ω = ω := (rfl)

@[simp, grind =] theorem regularCartierIterate_succ_apply (p : ℕ) [Fact p.Prime] [CharP k p]
    (r : ℕ) (ω : ↥(weilDifferentialFiltration (0 : Divisor k F))) :
    regularCartierIterate p (r + 1) ω = regularCartier p (regularCartierIterate p r ω) := (rfl)

@[grind =] theorem regularCartierIterate_one_apply (p : ℕ) [Fact p.Prime] [CharP k p]
    (ω : ↥(weilDifferentialFiltration (0 : Divisor k F))) :
    regularCartierIterate p 1 ω = regularCartier p ω := (rfl)

theorem regularCartierIterate_add_apply (p : ℕ) [Fact p.Prime] [CharP k p] (r s : ℕ)
    (ω : ↥(weilDifferentialFiltration (0 : Divisor k F))) :
    regularCartierIterate p (r + s) ω =
      regularCartierIterate p r (regularCartierIterate p s ω) := by
  induction r with
  | zero => rw [Nat.zero_add, regularCartierIterate_zero_apply]
  | succ r ih =>
    rw [Nat.succ_add, regularCartierIterate_succ_apply, ih, regularCartierIterate_succ_apply]

/-- Definitional unfolding of `regularCartierIterate`: applying `C^r` agrees with iterating
`regularCartier p` `r` times. -/
theorem regularCartierIterate_def (p : ℕ) [Fact p.Prime] [CharP k p] (r : ℕ)
    (ω : ↥(weilDifferentialFiltration (0 : Divisor k F))) :
    regularCartierIterate p r ω = (regularCartier p)^[r] ω := by
  induction r with
  | zero => rfl
  | succ r ih => rw [regularCartierIterate_succ_apply, ih, Function.iterate_succ_apply']

/-- `rk(C^0) = dim_k Ω_F(0) = g(F)` when `k` is exact in `F`. -/
@[simp, grind =] theorem cartierRank_zero (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (p : ℕ) [Fact p.Prime] [CharP k p] :
    cartierRank k F p 0 = genus k F := by
  rw [cartierRank_def, LinearMap.range_eq_top.mpr fun ω ↦ ⟨ω, rfl⟩, finrank_top,
    finrank_weilDifferentialFiltration_zero hF hex]

/-- **Rank-nullity for `C^r`**: `rk(C^r) + dim_k ker(C^r) = g(F)`. -/
theorem cartierRank_add_cartierKerDim (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (p : ℕ) [Fact p.Prime] [CharP k p] (r : ℕ) :
    cartierRank k F p r + cartierKerDim k F p r = genus k F := by
  let _ := finiteDimensional_weilDifferentialFiltration hF (0 : Divisor k F)
  rw [cartierRank_def, cartierKerDim_def,
    finrank_range_add_finrank_ker_semilinear (regularCartierIterate (k := k) (F := F) p r),
    finrank_weilDifferentialFiltration_zero hF hex]

/-- **Rank-nullity for the `a`-number**: `a(F) + rk(C) = g(F)`. -/
theorem aNumber_add_cartierRank_one (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (p : ℕ) [Fact p.Prime] [CharP k p] : aNumber k F p + cartierRank k F p 1 = genus k F := by
  rw [aNumber_eq_cartierKerDim_one, add_comm, cartierRank_add_cartierKerDim hF hex p 1]

/-- **Proposition 2.4 formula**: `a(F) = g(F) - rk(C)`. -/
theorem aNumber_eq_genus_sub_cartierRank_one (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (p : ℕ) [Fact p.Prime] [CharP k p] :
    aNumber k F p = genus k F - cartierRank k F p 1 := by
  have := aNumber_add_cartierRank_one hF hex p; omega

theorem aNumber_le_genus (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (p : ℕ) [Fact p.Prime] [CharP k p] : aNumber k F p ≤ genus k F := by
  have := aNumber_add_cartierRank_one hF hex p; omega

theorem cartierRank_le_genus (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (p : ℕ) [Fact p.Prime] [CharP k p] (r : ℕ) : cartierRank k F p r ≤ genus k F := by
  have := cartierRank_add_cartierKerDim hF hex p r; omega

/-- **Monotonicity of Cartier ranks**: `r ≤ s → rk(C^s) ≤ rk(C^r)`. -/
theorem cartierRank_antitone (hF : IsFunctionField k F) (p : ℕ) [Fact p.Prime] [CharP k p] :
    Antitone (cartierRank k F p) := by
  let _ := finiteDimensional_weilDifferentialFiltration hF (0 : Divisor k F)
  intro r s hrs; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
  exact Submodule.finrank_mono fun _ ⟨ω, hω⟩ ↦
    ⟨regularCartierIterate p d ω, (regularCartierIterate_add_apply p r d ω).symm.trans hω⟩

/-- **Monotonicity of kernel dimensions**: `r ≤ s → dim ker(C^r) ≤ dim ker(C^s)`. -/
theorem cartierKerDim_mono (hF : IsFunctionField k F) (p : ℕ) [Fact p.Prime] [CharP k p] :
    Monotone (cartierKerDim k F p) := by
  let _ := finiteDimensional_weilDifferentialFiltration hF (0 : Divisor k F)
  intro r s hrs; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
  refine Submodule.finrank_mono fun ω hω ↦ ?_
  rw [LinearMap.mem_ker] at hω ⊢; rw [add_comm, regularCartierIterate_add_apply, hω, map_zero]

theorem cartierRank_eq_zero_iff (hF : IsFunctionField k F) (p : ℕ) [Fact p.Prime] [CharP k p]
    (r : ℕ) : cartierRank k F p r = 0 ↔ regularCartierIterate (k := k) (F := F) p r = 0 := by
  let _ := finiteDimensional_weilDifferentialFiltration hF (0 : Divisor k F)
  rw [cartierRank_def, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]

theorem cartierKerDim_eq_genus_iff (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (p : ℕ) [Fact p.Prime] [CharP k p] (r : ℕ) :
    cartierKerDim k F p r = genus k F ↔ regularCartierIterate (k := k) (F := F) p r = 0 := by
  have := cartierRank_add_cartierKerDim hF hex p r; rw [← cartierRank_eq_zero_iff hF p r]; omega

theorem aNumber_eq_genus_iff (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    aNumber k F p = genus k F ↔ regularCartier (k := k) (F := F) p = 0 := by
  rw [aNumber_eq_cartierKerDim_one, cartierKerDim_eq_genus_iff hF hex p 1]
  exact ⟨fun h ↦ LinearMap.ext (LinearMap.congr_fun h),
    fun h ↦ LinearMap.ext (LinearMap.congr_fun h)⟩
end Implicit
end IteratesAndRanks

section CartierMatrix

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {k F : Type*} [Field k] [PerfectField k] [Field F] [Algebra k F]

/-- The **Cartier–Manin matrix** of `C^r` in a `k`-basis `b` of `Ω_F(0)`: the `(i, j)`-entry is
the `i`-th coordinate of `C^r (b j)` in the basis `b`. -/
def cartierMatrix {ι : Type*} (b : Basis ι k ↥(weilDifferentialFiltration (0 : Divisor k F)))
    (p : ℕ) [Fact p.Prime] [CharP k p] (r : ℕ) : Matrix ι ι k :=
  Matrix.of fun i j ↦ b.repr (regularCartierIterate (k := k) (F := F) p r (b j)) i

/-- Definitional unfolding of `cartierMatrix`. -/
@[grind =]
theorem cartierMatrix_def {ι : Type*}
    (b : Basis ι k ↥(weilDifferentialFiltration (0 : Divisor k F)))
    (p : ℕ) [Fact p.Prime] [CharP k p] (r : ℕ) (i j : ι) :
    cartierMatrix b p r i j =
      b.repr (regularCartierIterate (k := k) (F := F) p r (b j)) i := (rfl)

@[simp, grind =]
theorem cartierMatrix_zero {ι : Type*} [DecidableEq ι]
    (b : Basis ι k ↥(weilDifferentialFiltration (0 : Divisor k F)))
    (p : ℕ) [Fact p.Prime] [CharP k p] : cartierMatrix b p 0 = 1 := by
  ext i j
  simp [cartierMatrix_def, Matrix.one_apply, Basis.repr_self, Finsupp.single_apply]

/-- Semilinear matrix product recurrence: `M(C^{r+1}) = M(C) * M(C^r)^{[1/p]}`. -/
theorem cartierMatrix_succ {ι : Type*} [Fintype ι]
    (b : Basis ι k ↥(weilDifferentialFiltration (0 : Divisor k F)))
    (p : ℕ) [Fact p.Prime] [CharP k p] (r : ℕ) :
    cartierMatrix b p (r + 1) =
      cartierMatrix b p 1 * (cartierMatrix b p r).map (frobeniusEquiv k p).symm := by
  ext i j; rw [cartierMatrix_def, regularCartierIterate_succ_apply, Matrix.mul_apply]
  conv_lhs => rw [← b.sum_repr (regularCartierIterate p r (b j))]
  rw [map_sum, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smulₛₗ, map_smul, smul_apply, smul_eq_mul, Matrix.map_apply, cartierMatrix_def,
    cartierMatrix_def, regularCartierIterate_one_apply, mul_comm]; rfl

/-- **Rank of the Cartier–Manin matrix**: `(cartierMatrix b p r).rank = cartierRank k F p r`. -/
theorem rank_cartierMatrix {ι : Type*} [Finite ι]
    (b : Basis ι k ↥(weilDifferentialFiltration (0 : Divisor k F)))
    (p : ℕ) [Fact p.Prime] [CharP k p] (r : ℕ) :
    (cartierMatrix b p r).rank = cartierRank k F p r := by
  have := Fintype.ofFinite ι
  let σ := ((frobeniusEquiv k p).symm ^ r : k ≃+* k)
  let σPi : (ι → k) ≃ₛₗ[(σ : k →+* k)] (ι → k) :=
    { toFun v i := σ (v i), invFun v i := σ.symm (v i),
      left_inv v := funext fun i ↦ σ.symm_apply_apply (v i),
      right_inv v := funext fun i ↦ σ.apply_symm_apply (v i),
      map_add' u v := funext fun i ↦ map_add σ (u i) (v i),
      map_smul' c v := funext fun i ↦ map_mul σ c (v i) }
  have hmulVec (v : ι → k) : (cartierMatrix b p r).mulVecLin (σPi v) =
      b.equivFun (regularCartierIterate p r (b.equivFun.symm v)) := by
    ext i; rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Basis.equivFun_apply,
      Basis.equivFun_symm_apply, map_sum, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smulₛₗ, map_smul, smul_apply, smul_eq_mul, cartierMatrix_def, mul_comm]; rfl
  have hrange : LinearMap.range (cartierMatrix b p r).mulVecLin =
      (LinearMap.range (regularCartierIterate (k := k) (F := F) p r)).map
        b.equivFun.toLinearMap := by
    ext w; simp only [LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨regularCartierIterate p r (b.equivFun.symm (σPi.symm u)), ⟨_, rfl⟩,
        by simpa only [LinearEquiv.apply_symm_apply] using (hmulVec (σPi.symm u)).symm⟩
    · rintro ⟨_, ⟨ω, rfl⟩, rfl⟩
      exact ⟨σPi (b.equivFun ω),
        by simpa only [LinearEquiv.symm_apply_apply] using hmulVec (b.equivFun ω)⟩
  rw [← Matrix.finrank_range_mulVecLin, hrange, LinearEquiv.finrank_map_eq, cartierRank_def]

end CartierMatrix

section RingEquivInvariance

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {k k' F F' : Type*} [Field k] [PerfectField k] [Field k'] [PerfectField k']
  [Field F] [Field F'] [Algebra k F] [Algebra k' F']

private lemma ringEquiv_frobeniusEquiv_symm (σ : k ≃+* k') (p : ℕ) [Fact p.Prime] [CharP k p]
    [CharP k' p] (c : k) : σ ((frobeniusEquiv k p).symm c) = (frobeniusEquiv k' p).symm (σ c) := by
  apply (frobeniusEquiv k' p).injective
  rw [RingEquiv.apply_symm_apply, frobeniusEquiv_def, ← map_pow, frobeniusEquiv_symm_pow_p]

/-- `repartitionDualEquivOfRingEquiv` commutes with `repartitionDualCartier p`. -/
theorem repartitionDualEquivOfRingEquiv_repartitionDualCartier (σ : k ≃+* k') (τ : F ≃+* F')
    (h : ∀ c, τ (algebraMap k F c) = algebraMap k' F' (σ c)) (p : ℕ) [Fact p.Prime]
    [CharP k p] [CharP k' p] (ω : Module.Dual k ↥(repartitionSpace k F)) :
    repartitionDualEquivOfRingEquiv σ τ h (repartitionDualCartier p ω) =
      repartitionDualCartier p (repartitionDualEquivOfRingEquiv σ τ h ω) := by
  ext b; obtain ⟨a, rfl⟩ := (repartitionSpaceEquivOfRingEquiv σ τ h).surjective b
  have hrep : repartitionSpaceEquivOfRingEquiv σ τ h (repartitionFrobenius p a) =
      repartitionFrobenius p (repartitionSpaceEquivOfRingEquiv σ τ h a) :=
    Subtype.ext <| funext fun Q ↦ by
      rw [coe_repartitionSpaceEquivOfRingEquiv_apply, coe_repartitionFrobenius_apply,
        coe_repartitionFrobenius_apply, coe_repartitionSpaceEquivOfRingEquiv_apply, map_pow]
  rw [repartitionDualEquivOfRingEquiv_apply_apply, LinearEquiv.symm_apply_apply,
    repartitionDualCartier_apply_apply, repartitionDualCartier_apply_apply, ← hrep,
    repartitionDualEquivOfRingEquiv_apply_apply, LinearEquiv.symm_apply_apply,
    ringEquiv_frobeniusEquiv_symm σ p]

/-- Semilinear isomorphism transport `Ω_F(0) ≃ₛₗ[σ] Ω_{F'}(0)` of global regular differentials. -/
def regularDifferentialEquivOfRingEquiv (σ : k ≃+* k') (τ : F ≃+* F')
    (h : ∀ c, τ (algebraMap k F c) = algebraMap k' F' (σ c)) :
    ↥(weilDifferentialFiltration (0 : Divisor k F)) ≃ₛₗ[(σ : k →+* k')]
      ↥(weilDifferentialFiltration (0 : Divisor k' F')) :=
  have h0 : Finsupp.domCongr (Place.equivOfRingEquiv σ τ h) (0 : Divisor k F) = 0 := map_zero _
  (repartitionDualEquivOfRingEquiv σ τ h).ofSubmodules _ _ <| by
    ext η; obtain ⟨ω, rfl⟩ := (repartitionDualEquivOfRingEquiv σ τ h).surjective η
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, ← h0,
      repartitionDualEquivOfRingEquiv_mem_weilDifferentialFiltration_iff]

/-- **Semilinear isomorphism transport of regular differentials** intertwines `C^r`. -/
theorem regularDifferentialEquivOfRingEquiv_regularCartierIterate (σ : k ≃+* k') (τ : F ≃+* F')
    (h : ∀ c, τ (algebraMap k F c) = algebraMap k' F' (σ c)) (p : ℕ) [Fact p.Prime]
    [CharP k p] [CharP k' p] (r : ℕ) (ω : ↥(weilDifferentialFiltration (0 : Divisor k F))) :
    regularDifferentialEquivOfRingEquiv σ τ h (regularCartierIterate p r ω) =
      regularCartierIterate p r (regularDifferentialEquivOfRingEquiv σ τ h ω) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    refine Subtype.ext ?_
    change repartitionDualEquivOfRingEquiv σ τ h
        (repartitionDualCartier p (regularCartierIterate p r ω).val) =
      repartitionDualCartier p (regularCartierIterate p r _).val
    rw [repartitionDualEquivOfRingEquiv_repartitionDualCartier σ τ h p, ← ih]; rfl

/-- **Isomorphism invariance of Cartier ranks**. -/
theorem cartierRank_eq_of_ringEquiv (σ : k ≃+* k') (τ : F ≃+* F')
    (h : ∀ c, τ (algebraMap k F c) = algebraMap k' F' (σ c)) (p : ℕ) [Fact p.Prime]
    [CharP k p] [CharP k' p] (r : ℕ) : cartierRank k' F' p r = cartierRank k F p r := by
  let e0 := regularDifferentialEquivOfRingEquiv σ τ h
  have he_comm (ω) := regularDifferentialEquivOfRingEquiv_regularCartierIterate σ τ h p r ω
  let erange : LinearMap.range (regularCartierIterate (k := k) (F := F) p r) ≃ₛₗ[(σ : k →+* k')]
      LinearMap.range (regularCartierIterate (k := k') (F := F') p r) :=
    e0.ofSubmodules _ _ <| by
      ext η; obtain ⟨ω, rfl⟩ := e0.surjective η
      rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
      refine ⟨fun ⟨ξ, hξ⟩ ↦ ⟨e0 ξ, by rw [← he_comm, hξ]⟩, fun ⟨ξ', hξ'⟩ ↦ ?_⟩
      obtain ⟨ξ, rfl⟩ := e0.surjective ξ'; rw [← he_comm] at hξ'; exact ⟨ξ, e0.injective hξ'⟩
  exact (finrank_eq_of_semilinearEquiv erange).symm

/-- **Isomorphism invariance of Cartier kernel dimensions**. -/
theorem cartierKerDim_eq_of_ringEquiv (σ : k ≃+* k') (τ : F ≃+* F')
    (h : ∀ c, τ (algebraMap k F c) = algebraMap k' F' (σ c)) (p : ℕ) [Fact p.Prime]
    [CharP k p] [CharP k' p] (r : ℕ) : cartierKerDim k' F' p r = cartierKerDim k F p r := by
  let e0 := regularDifferentialEquivOfRingEquiv σ τ h
  have he_comm (ω) := regularDifferentialEquivOfRingEquiv_regularCartierIterate σ τ h p r ω
  let eker : LinearMap.ker (regularCartierIterate (k := k) (F := F) p r) ≃ₛₗ[(σ : k →+* k')]
      LinearMap.ker (regularCartierIterate (k := k') (F := F') p r) :=
    e0.ofSubmodules _ _ <| by
      ext η; obtain ⟨ω, rfl⟩ := e0.surjective η
      rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker,
        LinearMap.mem_ker, ← he_comm, map_eq_zero_iff e0 e0.injective]
  exact (finrank_eq_of_semilinearEquiv eker).symm

/-- **Isomorphism invariance of the `a`-number**. -/
theorem aNumber_eq_of_ringEquiv (σ : k ≃+* k') (τ : F ≃+* F')
    (h : ∀ c, τ (algebraMap k F c) = algebraMap k' F' (σ c)) (p : ℕ) [Fact p.Prime]
    [CharP k p] [CharP k' p] : aNumber k' F' p = aNumber k F p := by
  rw [aNumber_eq_cartierKerDim_one, aNumber_eq_cartierKerDim_one]
  exact cartierKerDim_eq_of_ringEquiv σ τ h p 1

end RingEquivInvariance

section ConstantExtensionInvariance

variable {k k' F F' : Type*} [Field k] [PerfectField k] [Field k'] [PerfectField k']
  [Field F] [Field F'] [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
  [IsScalarTower k k' F'] [IsScalarTower k F F']

omit [PerfectField k'] in
/-- Along a finite constant field extension `F' = F · k'`, `weilDifferentialCotrace` maps regular
Weil differentials `Ω_F(0)` into `Ω_{F'}(0)`. -/
theorem weilDifferentialCotrace_mem_weilDifferentialFiltration_zero [FiniteDimensional k k']
    (hF : IsFunctionField k F) (h : constantCompositum F k' F' = ⊤)
    (ω : ↥(weilDifferentialFiltration (0 : Divisor k F))) :
    let _ := finiteDimensional_of_constantCompositum_eq_top (k := k) h
    let _ := isSeparable_of_constantCompositum_eq_top (k := k) h
    (weilDifferentialCotrace k' F' hF (hF.of_constantCompositum_eq_top h)
        ⟨ω.val, weilDifferentialFiltration_le_weilDifferentialSpace 0 ω.property⟩ :
        Module.Dual k' ↥(repartitionSpace k' F')) ∈
      weilDifferentialFiltration (0 : Divisor k' F') := by
  let _ := finiteDimensional_of_constantCompositum_eq_top (k := k) h
  let _ := isSeparable_of_constantCompositum_eq_top (k := k) h
  have hmem := weilDifferentialCotrace_mem_weilDifferentialFiltration hF
    (hF.of_constantCompositum_eq_top h)
    ⟨ω.val, weilDifferentialFiltration_le_weilDifferentialSpace 0 ω.property⟩ ω.property
  have hzero : Divisor.conorm k' F' (0 : Divisor k F) + Divisor.different k' F' hF = 0 := by
    rw [map_zero, zero_add]; refine WeilDivisor.ext fun P' ↦ ?_
    rw [Divisor.coeff_different, WeilDivisor.coeff_zero,
      Place.differentExponent_eq_zero_of_constantCompositum_eq_top (k := k) h P', Nat.cast_zero]
  rwa [hzero] at hmem

/-- **Invariance of Cartier ranks under finite constant field extension**: if `k` is exact in `F`
and `F' = F · k'` for a finite extension `k' / k` of perfect fields of characteristic `p`, then
`rk_{F'}(C^r) = rk_F(C^r)`. -/
theorem cartierRank_eq_of_constantCompositum_eq_top [FiniteDimensional k k']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (h : constantCompositum F k' F' = ⊤) (p : ℕ) [Fact p.Prime] [CharP k p] [CharP k' p] (r : ℕ) :
    cartierRank k' F' p r = cartierRank k F p r := by
  let _ := finiteDimensional_of_constantCompositum_eq_top (k := k) h
  let _ := isSeparable_of_constantCompositum_eq_top (k := k) h
  let hF' := hF.of_constantCompositum_eq_top h; let hex' := hex.of_constantCompositum_eq_top h
  let _ := finiteDimensional_weilDifferentialFiltration hF (0 : Divisor k F)
  let _ := finiteDimensional_weilDifferentialFiltration hF' (0 : Divisor k' F')
  let _ := weilDifferentialSpaceModule hF; let _ := weilDifferentialSpaceModule hF'
  let toSp : ↥(weilDifferentialFiltration (0 : Divisor k F)) →ₗ[k] ↥(weilDifferentialSpace k F) :=
    Submodule.inclusion (weilDifferentialFiltration_le_weilDifferentialSpace 0)
  let cotr0 : ↥(weilDifferentialFiltration (0 : Divisor k F)) →ₗ[k]
      ↥(weilDifferentialFiltration (0 : Divisor k' F')) :=
    (((weilDifferentialSpace k' F').subtype.restrictScalars k).comp
      ((weilDifferentialCotrace k' F' hF hF').comp toSp)).codRestrict
      ((weilDifferentialFiltration (0 : Divisor k' F')).restrictScalars k)
      (weilDifferentialCotrace_mem_weilDifferentialFiltration_zero hF h)
  have hcotr_comm (ω) :
      regularCartierIterate p r (cotr0 ω) = cotr0 (regularCartierIterate p r ω) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [regularCartierIterate_succ_apply, ih, regularCartierIterate_succ_apply]
      refine Subtype.ext <| (congrArg Subtype.val (weilCartier_weilDifferentialCotrace hF hF'
        (toSp (regularCartierIterate p r ω)))).trans ?_
      change _ = (weilDifferentialCotrace k' F' hF hF'
        (toSp (regularCartier p (regularCartierIterate p r ω))) :
          Module.Dual k' ↥(repartitionSpace k' F'))
      congr 1
  let b := Module.finBasis k ↥(weilDifferentialFiltration (0 : Divisor k F))
  let ι := Fin (Module.finrank k ↥(weilDifferentialFiltration (0 : Divisor k F)))
  obtain ⟨ω₀_raw, hω₀mem, hω₀ne⟩ := (Submodule.ne_bot_iff _).mp (weilDifferentialSpace_ne_bot hF)
  let ω₀ : ↥(weilDifferentialSpace k F) := ⟨ω₀_raw, hω₀mem⟩
  have hω₀ : ω₀ ≠ 0 := fun h0 ↦ hω₀ne (congrArg Subtype.val h0)
  choose f hf using fun i : ι ↦ exists_repartitionDualMul_eq hF hex hω₀mem hω₀ne
    (weilDifferentialFiltration_le_weilDifferentialSpace 0 (b i).property)
  have hf_li : LinearIndependent k f := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    have hsum : ∑ j : ι, g j • b j = 0 := Subtype.ext <| by
      rw [ZeroMemClass.coe_zero, Submodule.coe_sum]
      calc
        _ = ∑ j : ι, repartitionDualMulRight hF ω₀.val (g j • f j) := Finset.sum_congr rfl fun j _ ↦
              by rw [SetLike.val_smul, ← hf j, map_smul, repartitionDualMulRight_apply]
        _ = repartitionDualMulRight hF ω₀.val (∑ j : ι, g j • f j) := (map_sum _ _ _).symm
        _ = 0 := by rw [hg, map_zero]
    exact Fintype.linearIndependent_iff.mp b.linearIndependent g hsum i
  have hf'_li : LinearIndependent k' (algebraMap F F' ∘ f) :=
    linearIndependent_algebraMap_comp_of_isIntegrallyClosedIn_of_isSeparable hex hf_li
  have hcotr_ne : (weilDifferentialCotrace k' F' hF hF' ω₀ :
      Module.Dual k' ↥(repartitionSpace k' F')) ≠ 0 := by simpa [ZeroMemClass.coe_eq_zero] using hω₀
  have hb'_li : LinearIndependent k' (fun i : ι ↦ cotr0 (b i)) :=
    Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      have hsum : ∑ j : ι, g j • algebraMap F F' (f j) = 0 := by
        apply repartitionDualMulRight_injective hF' hcotr_ne; rw [map_zero, map_sum]
        have hterm (j : ι) :
            repartitionDualMulRight hF' (weilDifferentialCotrace k' F' hF hF' ω₀).val
              (g j • algebraMap F F' (f j)) = (g j • cotr0 (b j)).val := by
          rw [map_smul, repartitionDualMulRight_apply, SetLike.val_smul]; congr 1
          have hbi : toSp (b j) = f j • ω₀ :=
            Subtype.ext ((hf j).symm.trans (coe_weilDifferentialSpaceModule_smul hF (f j) ω₀).symm)
          rw [← coe_weilDifferentialSpaceModule_smul hF', ← weilDifferentialCotrace_smul hF hF',
            ← hbi]; rfl
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Submodule.coe_sum, hg, ZeroMemClass.coe_zero]
      exact Fintype.linearIndependent_iff.mp hf'_li g hsum i
  have hcard : Fintype.card ι =
      Module.finrank k' ↥(weilDifferentialFiltration (0 : Divisor k' F')) := by
    rw [Fintype.card_fin, finrank_weilDifferentialFiltration_zero hF hex,
      finrank_weilDifferentialFiltration_zero hF' hex',
      genus_eq_genus_of_constantCompositum_eq_top hF hex h]
  let b' := basisOfLinearIndependentOfCardEqFinrank' (fun i ↦ cotr0 (b i)) hb'_li hcard
  have hb'_apply (i : ι) : b' i = cotr0 (b i) :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' (fun i ↦ cotr0 (b i)) hb'_li hcard) i
  have hmat : cartierMatrix b' p r = (cartierMatrix b p r).map (algebraMap k k') := by
    ext i j; rw [cartierMatrix_def, Matrix.map_apply, cartierMatrix_def, hb'_apply, hcotr_comm]
    have hexp : cotr0 (regularCartierIterate p r (b j)) =
        ∑ l : ι, algebraMap k k' (b.repr (regularCartierIterate p r (b j)) l) • b' l := by
      conv_lhs => rw [← b.sum_repr (regularCartierIterate p r (b j))]
      rw [map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, hb'_apply, algebraMap_smul]
    rw [hexp, map_sum, sum_apply, Finset.sum_eq_single i]
    · rw [LinearEquiv.map_smul, Basis.repr_self, smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    · intro l _ hli; rw [LinearEquiv.map_smul, Basis.repr_self, smul_apply,
        Finsupp.single_eq_of_ne hli.symm, smul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [← rank_cartierMatrix b' p r, hmat, Matrix.rank_map, rank_cartierMatrix b p r]

/-- **Invariance of Cartier kernel dimensions under finite constant field extension**. -/
theorem cartierKerDim_eq_of_constantCompositum_eq_top [FiniteDimensional k k']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (h : constantCompositum F k' F' = ⊤) (p : ℕ) [Fact p.Prime] [CharP k p] [CharP k' p] (r : ℕ) :
    cartierKerDim k' F' p r = cartierKerDim k F p r := by
  have := cartierRank_add_cartierKerDim hF hex p r
  have := cartierRank_add_cartierKerDim (hF.of_constantCompositum_eq_top h)
    (hex.of_constantCompositum_eq_top h) p r
  have := genus_eq_genus_of_constantCompositum_eq_top hF hex h
  have := cartierRank_eq_of_constantCompositum_eq_top hF hex h p r; omega

/-- **Invariance of the `a`-number under finite constant field extension**. -/
theorem aNumber_eq_of_constantCompositum_eq_top [FiniteDimensional k k']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (h : constantCompositum F k' F' = ⊤) (p : ℕ) [Fact p.Prime] [CharP k p] [CharP k' p] :
    aNumber k' F' p = aNumber k F p := by
  rw [aNumber_eq_cartierKerDim_one, aNumber_eq_cartierKerDim_one]
  exact cartierKerDim_eq_of_constantCompositum_eq_top hF hex h p 1

end ConstantExtensionInvariance
end CartierInvariants

section CartierWitnesses
section RatFuncWitness

variable (k : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- On the rational function field `RatFunc k` (`g = 0`), every Cartier rank vanishes. -/
@[simp, grind =] theorem cartierRank_ratFunc (r : ℕ) : cartierRank k (RatFunc k) p r = 0 := by
  have h := cartierRank_le_genus (IsFunctionField.ratFunc k) isIntegrallyClosedIn_ratFunc p r
  rw [genus_ratFunc] at h; omega

/-- On the rational function field `RatFunc k` (`g = 0`), the `a`-number is `0`. -/
@[simp, grind =] theorem aNumber_ratFunc : aNumber k (RatFunc k) p = 0 := by
  have h := aNumber_le_genus (IsFunctionField.ratFunc k) isIntegrallyClosedIn_ratFunc p
  rw [genus_ratFunc] at h; omega

end RatFuncWitness
section ArtinSchreierWitness

local instance instFactNotThreeDvdTwo : Fact (¬ 3 ∣ 2) := ⟨by decide⟩

local instance instFactNotThreeDvdFive : Fact (¬ 3 ∣ 5) := ⟨by decide⟩

private theorem ArtinSchreierMonomial.weilDifferentialDivisor_cotrace_ratFunc
    (k : Type*) [Field k] (p m : ℕ) [Fact p.Prime] [CharP k p] [Fact (¬ p ∣ m)]
    {Pinf : Place k (ArtinSchreierMonomial.FunctionField k p m)}
    (hPinf : Pinf.restrict k (RatFunc k) = Place.infty k) :
    weilDifferentialDivisor (ArtinSchreierMonomial.isFunctionField k p m)
        (ArtinSchreierMonomial.isIntegrallyClosedIn k p m)
        (weilDifferentialCotrace k (ArtinSchreierMonomial.FunctionField k p m)
          (IsFunctionField.ratFunc k) (ArtinSchreierMonomial.isFunctionField k p m)
          ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩).property
        (weilDifferentialCotrace_ratFuncWeilDifferential_ne_zero
          (ArtinSchreierMonomial.isFunctionField k p m)) =
      (((p - 1) * (m + 1) : ℕ) - 2 * (p : ℤ)) • WeilDivisor.ofPoint Pinf := by
  let F := ArtinSchreierMonomial.FunctionField k p m
  let hF := ArtinSchreierMonomial.isFunctionField k p m
  rw [weilDifferentialDivisor_weilDifferentialCotrace_ratFuncWeilDifferential hF
      (ArtinSchreierMonomial.isIntegrallyClosedIn k p m),
    ArtinSchreierMonomial.different_eq k p m hPinf]
  obtain ⟨_, -, -, huniq⟩ := ArtinSchreierMonomial.existsUnique_restrict_eq_infty k p m
  refine WeilDivisor.ext fun Q ↦ ?_
  rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_zsmul, ← Divisor.conorm_poles k F (IsFunctionField.ratFunc k) hF,
    Divisor.coeff_conorm]
  by_cases hQ : Q.restrict k (RatFunc k) = Place.infty k
  · obtain rfl : Q = Pinf := (huniq Q hQ).trans (huniq Pinf hPinf).symm
    rw [WeilDivisor.coeff_ofPoint_self, mul_one,
      ArtinSchreierMonomial.ramificationIdx_eq_of_restrict_eq_infty hPinf, hPinf,
      Divisor.coeff_poles, Units.val_mk0, Place.ord_infty, RatFunc.intDegree_X]; simp; ring
  · rw [WeilDivisor.coeff_ofPoint_of_ne (fun h0 : Q = Pinf ↦ hQ (h0 ▸ hPinf)), mul_zero, mul_zero,
      add_zero, Divisor.coeff_poles]
    have hord : 0 ≤ (Q.restrict k (RatFunc k)).ord (RatFunc.X : RatFunc k) :=
      (Place.mem_integers_iff_ord_nonneg _).mp
        (not_not.mp (Place.X_notMem_integers_iff_eq_infty.not.mpr hQ))
    simp [max_eq_right (show -(Q.restrict k (RatFunc k)).ord RatFunc.X ≤ 0 by omega)]

/-- **Supersingular genus-`1` witness**: `y^3 - y = x^2` in characteristic `3` has genus `1`. -/
theorem ArtinSchreierMonomial.genus_functionField_three_two (k : Type*) [Field k] [CharP k 3] :
    genus k (ArtinSchreierMonomial.FunctionField k 3 2) = 1 := by
  have h := ArtinSchreierMonomial.two_mul_genus k 3 2; omega

/-- **Supersingular Cartier witness**: on `y^3 - y = x^2` in characteristic `3`, the regular
Cartier operator vanishes identically on the `1`-dimensional space `H^0(C, Ω^1) = k · dx`. -/
theorem ArtinSchreierMonomial.regularCartier_functionField_three_two (k : Type*) [Field k]
    [PerfectField k] [CharP k 3] :
    regularCartier (k := k) (F := ArtinSchreierMonomial.FunctionField k 3 2) 3 = 0 := by
  let F := ArtinSchreierMonomial.FunctionField k 3 2
  let hF := ArtinSchreierMonomial.isFunctionField k 3 2
  let hex := ArtinSchreierMonomial.isIntegrallyClosedIn k 3 2
  let _ := finiteDimensional_weilDifferentialFiltration hF (0 : Divisor k F)
  let ωx := weilDifferentialCotrace k F (IsFunctionField.ratFunc k) hF
    ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩
  have hωx_ne := weilDifferentialCotrace_ratFuncWeilDifferential_ne_zero hF
  obtain ⟨Pinf, hPinf, -, -⟩ := ArtinSchreierMonomial.existsUnique_restrict_eq_infty k 3 2
  have hdiv : weilDifferentialDivisor hF hex ωx.property hωx_ne = 0 := by
    rw [ArtinSchreierMonomial.weilDifferentialDivisor_cotrace_ratFunc k 3 2 hPinf]; norm_num
  let ω₀ : ↥(weilDifferentialFiltration (0 : Divisor k F)) := ⟨ωx.val,
    (mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor hF hex ωx.property hωx_ne 0).mpr
      hdiv.ge⟩
  have hω₀_ne : ω₀ ≠ 0 := fun h0 ↦ hωx_ne (congrArg Subtype.val h0)
  have hCω₀ : regularCartier 3 ω₀ = 0 := Subtype.ext <| by
    rw [ZeroMemClass.coe_zero, ← coe_weilCartier_of_mem_zero]
    have hC0 := weilCartier_pow_X_ratFuncWeilDifferential (k := k) 3 ⟨0, by decide⟩
    simp only [pow_zero, map_one, one_apply_eq_self, show (0 : ℕ) ≠ 3 - 1 by decide,
      ↓reduceIte] at hC0
    have hCw : weilCartier 3 ωx = 0 := by
      rw [show ωx = weilDifferentialCotrace k F (IsFunctionField.ratFunc k) hF _ from rfl,
        weilCartier_weilDifferentialCotrace (IsFunctionField.ratFunc k) hF, hC0, map_zero]
    exact congrArg Subtype.val hCw
  have hspan : Submodule.span k ({ω₀} : Set _) = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    rw [finrank_span_singleton hω₀_ne, finrank_weilDifferentialFiltration_zero hF hex,
      ArtinSchreierMonomial.genus_functionField_three_two k]
  refine LinearMap.ext fun ω ↦ ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : ω ∈ _)
  rw [map_smulₛₗ, hCω₀, smul_zero, LinearMap.zero_apply]

/-- On `y^3 - y = x^2` in characteristic `3`, `cartierRank _ _ 3 1 = 0`. -/
theorem ArtinSchreierMonomial.cartierRank_functionField_three_two (k : Type*) [Field k]
    [PerfectField k] [CharP k 3] :
    cartierRank k (ArtinSchreierMonomial.FunctionField k 3 2) 3 1 = 0 := by
  rw [cartierRank_eq_zero_iff (ArtinSchreierMonomial.isFunctionField k 3 2) 3 1]
  exact LinearMap.ext (LinearMap.congr_fun
    (ArtinSchreierMonomial.regularCartier_functionField_three_two k))

/-- **Non-vacuity witness for positive `a`-number**: on `y^3 - y = x^2` in characteristic `3`,
`a(F) = 1 = g(F)`. -/
theorem ArtinSchreierMonomial.aNumber_functionField_three_two (k : Type*) [Field k]
    [PerfectField k] [CharP k 3] :
    aNumber k (ArtinSchreierMonomial.FunctionField k 3 2) 3 = 1 := by
  rw [aNumber_eq_genus_sub_cartierRank_one (ArtinSchreierMonomial.isFunctionField k 3 2)
      (ArtinSchreierMonomial.isIntegrallyClosedIn k 3 2) 3,
    ArtinSchreierMonomial.genus_functionField_three_two k,
    ArtinSchreierMonomial.cartierRank_functionField_three_two k]

/-- **Non-vacuity witness for positive Cartier rank**: on `y^3 - y = x^5` in characteristic `3`
(`g = 4`), `x^2 · dx ∈ Ω_F(0)` satisfies `C(x^2 · dx) = dx ≠ 0`, so `1 ≤ cartierRank _ _ 3 1`. -/
theorem ArtinSchreierMonomial.one_le_cartierRank_functionField_three_five (k : Type*) [Field k]
    [PerfectField k] [CharP k 3] :
    1 ≤ cartierRank k (ArtinSchreierMonomial.FunctionField k 3 5) 3 1 := by
  let F := ArtinSchreierMonomial.FunctionField k 3 5
  let hF := ArtinSchreierMonomial.isFunctionField k 3 5
  let hex := ArtinSchreierMonomial.isIntegrallyClosedIn k 3 5
  let _ := weilDifferentialSpaceModule hF
  let _ := weilDifferentialSpaceModule (IsFunctionField.ratFunc k)
  let ωx := weilDifferentialCotrace k F (IsFunctionField.ratFunc k) hF
    ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩
  have hωx_ne := weilDifferentialCotrace_ratFuncWeilDifferential_ne_zero hF
  obtain ⟨Pinf, hPinf, -, huniq⟩ := ArtinSchreierMonomial.existsUnique_restrict_eq_infty k 3 5
  have hdiv_ωx :
      weilDifferentialDivisor hF hex ωx.property hωx_ne = (6 : ℤ) • WeilDivisor.ofPoint Pinf := by
    rw [ArtinSchreierMonomial.weilDifferentialDivisor_cotrace_ratFunc k 3 5 hPinf]; norm_num
  let x : F := ArtinSchreierMonomial.genX k 3 5
  have hx2_ne : x ^ 2 ≠ 0 := by
    rw [show x = algebraMap (RatFunc k) F RatFunc.X from ArtinSchreierMonomial.genX_def k 3 5]
    exact pow_ne_zero 2 ((map_ne_zero _).mpr RatFunc.X_ne_zero)
  have hx2ωx_ne : (x ^ 2 • ωx).val ≠ 0 := by
    rw [coe_weilDifferentialSpaceModule_smul]; exact repartitionDualMul_ne_zero hF hx2_ne hωx_ne
  have hx2ωx_reg : (x ^ 2 • ωx).val ∈ weilDifferentialFiltration (0 : Divisor k F) := by
    rw [mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor hF hex (x ^ 2 • ωx).property
      hx2ωx_ne, WeilDivisor.le_iff]; intro Q
    rw [WeilDivisor.coeff_zero, coeff_weilDifferentialDivisor,
      weilDifferentialOrder_eq_ord_add_of_eq_repartitionDualMul hF hex
        (x ^ 2 • ωx).property hx2ωx_ne
        ωx.property hωx_ne (coe_weilDifferentialSpaceModule_smul hF (x ^ 2) ωx) Q,
      ← coeff_weilDifferentialDivisor, hdiv_ωx, WeilDivisor.coeff_zsmul, Place.ord_pow,
      show x = algebraMap (RatFunc k) F RatFunc.X from ArtinSchreierMonomial.genX_def k 3 5,
      Place.ord_algebraMap_restrict k (RatFunc k) Q RatFunc.X]
    by_cases hQ : Q.restrict k (RatFunc k) = Place.infty k
    · obtain rfl : Q = Pinf := huniq Q hQ
      rw [WeilDivisor.coeff_ofPoint_self, mul_one,
        ArtinSchreierMonomial.ramificationIdx_eq_of_restrict_eq_infty hPinf, hPinf,
        Place.ord_infty, RatFunc.intDegree_X]; norm_num
    · rw [WeilDivisor.coeff_ofPoint_of_ne (fun h0 : Q = Pinf ↦ hQ (h0 ▸ hPinf)), mul_zero, add_zero]
      have hord := (Place.mem_integers_iff_ord_nonneg _).mp
        (not_not.mp (Place.X_notMem_integers_iff_eq_infty.not.mpr hQ))
      positivity
  have hne0 : regularCartier (k := k) (F := F) 3 ⟨(x ^ 2 • ωx).val, hx2ωx_reg⟩ ≠ 0 := by
    intro h0; have hval := congrArg Subtype.val h0
    rw [ZeroMemClass.coe_zero, ← coe_weilCartier_of_mem_zero] at hval
    have hC2 := weilCartier_pow_X_ratFuncWeilDifferential (k := k) 3 ⟨2, by decide⟩
    simp only [show (2 : ℕ) = 3 - 1 by decide, ↓reduceIte] at hC2
    have hCw : weilCartier 3 (x ^ 2 • ωx) = ωx := by
      have hX2 : x ^ 2 = algebraMap (RatFunc k) F ((RatFunc.X : RatFunc k) ^ 2) := by
        rw [map_pow]; exact congrArg (· ^ 2) (ArtinSchreierMonomial.genX_def k 3 5)
      rw [hX2, show ωx = weilDifferentialCotrace k F (IsFunctionField.ratFunc k) hF _ from rfl,
        ← weilDifferentialCotrace_smul (IsFunctionField.ratFunc k) hF,
        weilCartier_weilDifferentialCotrace (IsFunctionField.ratFunc k) hF,
        weilDifferentialSpaceModule_smul_eq (IsFunctionField.ratFunc k), hC2]
    exact hωx_ne ((congrArg Subtype.val hCw).symm.trans hval)
  by_contra hlt
  have hzero := (cartierRank_eq_zero_iff hF 3 1).mp (Nat.eq_zero_of_not_pos fun hp ↦ hlt hp)
  exact hne0 (LinearMap.congr_fun hzero ⟨(x ^ 2 • ωx).val, hx2ωx_reg⟩)
end ArtinSchreierWitness
end CartierWitnesses
end PaperLib.FunctionField
