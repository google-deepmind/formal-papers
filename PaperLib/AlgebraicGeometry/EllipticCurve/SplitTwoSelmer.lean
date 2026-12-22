module

public import PaperLib.AlgebraicGeometry.EllipticCurve.LocalTwoDescent
public import PaperLib.AlgebraicGeometry.EllipticCurve.SplitTwoDescent
public import Mathlib.GroupTheory.Torsion
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.Squarefree
import TauCeti.Data.Rat.SquarefreePart
import TauCeti.NumberTheory.LocalField.Squares
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.UnitFiltration

/-!
# Split-Cubic Two-Selmer Coordinates and Homogeneous Spaces

When an elliptic Weierstrass curve $W = \mathrm{splitCubic}(e_1, e_2, e_3) :
y^2 = (x - e_1)(x - e_2)(x - e_3)$ has all three $2$-torsion roots in the base field $K$
($\mathrm{char}(K) \ne 2$), its cubic étale algebra $W.A = K[X]/(f)$ splits as $K \times K \times K$
and the norm-trivial square-class subgroup $\ker(\mathrm{normM}) \le W.M$ is parameterized by pairs
$(b_1, b_2) \in (K^\times / (K^\times)^2)^2$ representing $(b_1, b_2, b_1 b_2)$.

In these coordinates, membership in the image of the explicit $x - T$ descent map $\mu$ corresponds
to solvability of the pair of diagonal quadrics
\[
  b_1 z_1^2 - b_2 z_2^2 = e_2 - e_1, \qquad
  b_1 z_1^2 - b_1 b_2 z_3^2 = e_3 - e_1.
\]
Over $\mathbb{Q}$, this bridges TauCeti's cohomological and explicit $2$-Selmer group
`WeierstrassCurve.Affine.selmerGroup₂` directly to local solvability in $\mathbb{Q}_p$ and
$\mathbb{R}$, good-prime unramifiedness away from $2$ and the root differences $e_i - e_j$, and
the $4$-element rational $2$-torsion image when none of $(e_i, 0)$ lies in $2 \cdot W(\mathbb{Q})$.

## Main declarations

- `WeierstrassCurve.splitCubicEquivProd₃`, `WeierstrassCurve.splitCubicAlgEquivProd₃`,
  `WeierstrassCurve.algebra_norm_splitCubic_eq`: splitting $W.A \simeq K \times K \times K$ and
  product formula for the algebra norm.
- `WeierstrassCurve.splitCubicMEquiv`, `WeierstrassCurve.splitCubicKerNormMEquiv`,
  `WeierstrassCurve.splitCubicPair`: square-class coordinates $(b_1, b_2)$ on
  $\ker(\mathrm{normM}) \le W.M$ together with evaluation of $\mu$ at all affine and $2$-torsion
  points.
- `WeierstrassCurve.SplitCubicHomogSol`,
  `WeierstrassCurve.splitCubicPair_mem_range_μ_of_homogSol`,
  `WeierstrassCurve.exists_homogSol_or_isSquare_of_mem_range_μ`,
  `WeierstrassCurve.exists_homogSol_iff_mem_range_μ_of_one`: general equivalence between
  local descent membership and solvability of the homogeneous space when $(1, 1)$ is solvable.
- `WeierstrassCurve.exists_splitCubicHomogSol_one_real`,
  `WeierstrassCurve.exists_splitCubicHomogSol_one_padic`,
  `WeierstrassCurve.mem_localCondition_adicCompletion_iff_padic`,
  `WeierstrassCurve.mem_localCondition_infinitePlace_iff_real`: exact local-condition bridges over
  $\mathbb{Q}_p$ and $\mathbb{R}$.
- `WeierstrassCurve.splitCubic_badPrimes_dvd`,
  `WeierstrassCurve.mem_selmerGroupA_splitCubic_of_prime_dvd`,
  `WeierstrassCurve.mem_localCondition_adicCompletion_of_not_dvd`,
  `WeierstrassCurve.dvd_of_mem_selmerGroup₂_splitCubic`,
  `WeierstrassCurve.exists_squarefree_pair_of_mem_ker_normM`,
  `WeierstrassCurve.map_torsion_splitCubic_eq`,
  `WeierstrassCurve.card_map_torsion_splitCubic`: global bad-prime support, good-prime local
  solvability, squarefree coordinates, and $2$-torsion image over $\mathbb{Q}$.

## References

* Debopam Chakraborty, Vinodkumar Ghale, *Heronian elliptic curves and the size of the
  $2$-Selmer group*, arXiv:2301.08099 (2023) (source licensed under CC BY 4.0).
-/

public section

open Polynomial IsDedekindDomain NumberField TauCeti PaperLib.WeierstrassCurve
open scoped NumberField

namespace WeierstrassCurve

/-! ### Split-cubic étale algebra and square-class coordinates -/

section SplitCubicEtale

variable {K : Type*} [Field K]

/-- Over any commutative ring, the synthetic cofactor of `splitCubic e₁ e₂ e₃` at `e₁` factors
as `(X - C e₂) * (X - C e₃)`. -/
theorem splitCubic_fCofactor_eq {R : Type*} [CommRing R] (e₁ e₂ e₃ : R) :
    (splitCubic e₁ e₂ e₃).toAffine.fCofactor e₁ = (X - C e₂) * (X - C e₃) :=
  Affine.fCofactor_eq_of_f_eq_mul _ (by rw [splitCubic_f_eq]; ring)

/-- The quadratic cofactor algebra `A' e₁` splits as `K × K` when `e₂ ≠ e₃`. -/
private noncomputable def splitCubicA'EquivProd {e₁ e₂ e₃ : K} (h₂₃ : e₂ ≠ e₃) :
    (splitCubic e₁ e₂ e₃).toAffine.A' e₁ ≃+* K × K :=
  let eA : (splitCubic e₁ e₂ e₃).toAffine.A' e₁ ≃+*
      K[X] ⧸ (Ideal.span {X - C e₂} * Ideal.span {X - C e₃}) :=
    Ideal.quotEquivOfEq <| by
      rw [Ideal.span_singleton_mul_span_singleton, ← splitCubic_fCofactor_eq]
  have hcop : IsCoprime (Ideal.span {X - C e₂}) (Ideal.span {X - C e₃}) :=
    (Ideal.isCoprime_span_singleton_iff _ _).mpr ⟨C (e₃ - e₂)⁻¹, -C (e₃ - e₂)⁻¹, by
      rw [show C (e₃ - e₂)⁻¹ * (X - C e₂) + -C (e₃ - e₂)⁻¹ * (X - C e₃) =
        C ((e₃ - e₂)⁻¹ * (e₃ - e₂)) by simp only [map_mul, map_sub]; ring,
        inv_mul_cancel₀ (sub_ne_zero.mpr h₂₃.symm), map_one]⟩
  eA.trans <|
    (Ideal.quotientMulEquivQuotientProd (Ideal.span {X - C e₂}) (Ideal.span {X - C e₃}) hcop).trans
      <| RingEquiv.prodCongr (Polynomial.quotientSpanXSubCAlgEquiv e₂).toRingEquiv
        (Polynomial.quotientSpanXSubCAlgEquiv e₃).toRingEquiv

@[simp]
private lemma splitCubicA'EquivProd_mk {e₁ e₂ e₃ : K} (h₂₃ : e₂ ≠ e₃) (p : K[X]) :
    splitCubicA'EquivProd h₂₃ (AdjoinRoot.mk ((splitCubic e₁ e₂ e₃).toAffine.fCofactor e₁) p) =
      (p.eval e₂, p.eval e₃) :=
  rfl

/-- **Splitting of the cubic étale algebra**: for pairwise distinct roots $e_1, e_2, e_3 \in K$
with $\mathrm{char}(K) \ne 2$, `splitCubic e₁ e₂ e₃` has étale algebra isomorphic to
$K \times K \times K$ via evaluation at $e_1, e_2, e_3$. -/
noncomputable def splitCubicEquivProd₃ (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    (splitCubic e₁ e₂ e₃).toAffine.A ≃+* K × K × K :=
  let _ : (splitCubic e₁ e₂ e₃).IsElliptic := isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃
  let he₁ : (splitCubic e₁ e₂ e₃).toAffine.f.eval e₁ = 0 := by rw [splitCubic_eval_f]; ring
  ((splitCubic e₁ e₂ e₃).toAffine.equivProdA' he₁).trans
    (RingEquiv.prodCongr (RingEquiv.refl K) (splitCubicA'EquivProd h₂₃))

/-- Evaluation formula for `splitCubicEquivProd₃` on polynomial classes. -/
@[simp, grind =]
theorem splitCubicEquivProd₃_mk (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) (p : K[X]) :
    splitCubicEquivProd₃ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ (AdjoinRoot.mk _ p) =
      (p.eval e₁, p.eval e₂, p.eval e₃) := by
  rw [splitCubicEquivProd₃, RingEquiv.trans_apply, Affine.equivProdA'_apply,
    RingEquiv.prodCongr_apply, Prod.map_apply, RingEquiv.refl_apply, splitCubicA'EquivProd_mk]

/-- `splitCubicEquivProd₃` sends scalars `algebraMap K W.A c` to diagonal triples `(c, c, c)`. -/
private theorem splitCubicEquivProd₃_algebraMap (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) (c : K) :
    splitCubicEquivProd₃ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ (algebraMap K _ c) = (c, c, c) := by
  simp only [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, splitCubicEquivProd₃_mk, eval_C]

/-- `K`-algebra equivalence splitting `(splitCubic e₁ e₂ e₃).toAffine.A ≃ₐ[K] K × K × K`. -/
noncomputable def splitCubicAlgEquivProd₃ (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    (splitCubic e₁ e₂ e₃).toAffine.A ≃ₐ[K] K × K × K :=
  AlgEquiv.ofCommutes (splitCubicEquivProd₃ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃)
    (splitCubicEquivProd₃_algebraMap e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃)

@[simp]
theorem splitCubicAlgEquivProd₃_apply (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) (a : (splitCubic e₁ e₂ e₃).toAffine.A) :
    splitCubicAlgEquivProd₃ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ a =
      splitCubicEquivProd₃ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ a := by
  rw [splitCubicAlgEquivProd₃]; rfl

private theorem algebra_norm_prod₃ (x : K × K × K) : Algebra.norm K x = x.1 * x.2.1 * x.2.2 := by
  let f : (K × K × K) ≃ₗ[K] (Fin 3 → K) :=
    { toFun := fun v i ↦ match i with | 0 => v.1 | 1 => v.2.1 | 2 => v.2.2
      invFun := fun v ↦ (v 0, v 1, v 2), left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun v ↦ by funext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by funext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by funext i; fin_cases i <;> rfl }
  let B : Module.Basis (Fin 3) K (K × K × K) := (Pi.basisFun K (Fin 3)).map f.symm
  have hmat : Algebra.leftMulMatrix B x = Matrix.diagonal ![x.1, x.2.1, x.2.2] := by
    ext i j
    simp only [Algebra.leftMulMatrix_eq_repr_mul, B, Module.Basis.map_repr, Pi.basisFun_repr,
      LinearEquiv.trans_apply]; fin_cases i <;> fin_cases j <;> simp [f, Matrix.diagonal]
  rw [Algebra.norm_eq_matrix_det B x, hmat, Matrix.det_diagonal]
  simp [Fin.prod_univ_three, mul_assoc]

/-- **Product formula for the algebra norm on a split cubic**: under `splitCubicEquivProd₃`,
the algebra norm of `a` equals the product of its three coordinates. -/
theorem algebra_norm_splitCubic_eq (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (a : (splitCubic e₁ e₂ e₃).toAffine.A) :
    Algebra.norm K a =
      (splitCubicEquivProd₃ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ a).1 *
        (splitCubicEquivProd₃ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ a).2.1 *
        (splitCubicEquivProd₃ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ a).2.2 := by
  rw [← Algebra.norm_eq_of_algEquiv (splitCubicAlgEquivProd₃ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃) a,
    algebra_norm_prod₃]; rfl

private noncomputable def prodQuotientSqEquiv (G H : Type*) [CommGroup G] [CommGroup H] :
    (G × H) ⧸ (powMonoidHom 2 : G × H →* G × H).range ≃*
      (G ⧸ (powMonoidHom 2 : G →* G).range) × (H ⧸ (powMonoidHom 2 : H →* H).range) where
  toFun := QuotientGroup.lift _ (MonoidHom.prod ((QuotientGroup.mk' _).comp (MonoidHom.fst G H))
    ((QuotientGroup.mk' _).comp (MonoidHom.snd G H))) (by rintro _ ⟨⟨g, h⟩, rfl⟩; ext <;> simp)
  invFun := MonoidHom.coprod
    (QuotientGroup.lift _ ((QuotientGroup.mk' _).comp (MonoidHom.inl G H))
      (by rintro _ ⟨g, rfl⟩; exact (QuotientGroup.eq_one_iff _).mpr ⟨(g, 1), by simp⟩))
    (QuotientGroup.lift _ ((QuotientGroup.mk' _).comp (MonoidHom.inr G H))
      (by rintro _ ⟨h, rfl⟩; exact (QuotientGroup.eq_one_iff _).mpr ⟨(1, h), by simp⟩))
  map_mul' := map_mul _
  left_inv q := by
    obtain ⟨⟨g, h⟩, rfl⟩ := QuotientGroup.mk_surjective q; simp [← QuotientGroup.mk_mul]
  right_inv := fun ⟨q₁, q₂⟩ ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q₂; ext <;> simp

private noncomputable def splitCubicAUnitsEquiv (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    (splitCubic e₁ e₂ e₃).toAffine.Aˣ ≃* Kˣ × Kˣ × Kˣ :=
  (Units.mapEquiv (splitCubicEquivProd₃ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃).toMulEquiv).trans
    (MulEquiv.prodUnits.trans (MulEquiv.prodCongr (MulEquiv.refl Kˣ) MulEquiv.prodUnits))

private lemma splitCubicAUnitsEquiv_eq (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (u : (splitCubic e₁ e₂ e₃).toAffine.Aˣ) {a₁ a₂ a₃ : K}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    (hu : splitCubicEquivProd₃ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ (u : _) = (a₁, a₂, a₃)) :
    splitCubicAUnitsEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ u =
      (Units.mk0 a₁ ha₁, Units.mk0 a₂ ha₂, Units.mk0 a₃ ha₃) :=
  Prod.ext (Units.ext (congrArg Prod.fst hu)) (Prod.ext (Units.ext (congrArg (fun t ↦ t.2.1) hu))
    (Units.ext (congrArg (fun t ↦ t.2.2) hu)))

/-- **Square-class decomposition of a split cubic**:
`W.M ≃* (Kˣ ⧸ sq) × (Kˣ ⧸ sq) × (Kˣ ⧸ sq)`. -/
noncomputable def splitCubicMEquiv (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    (splitCubic e₁ e₂ e₃).toAffine.M ≃*
      (Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) ×
      (Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) ×
      (Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) :=
  (QuotientGroup.congrRangePowMonoidHom
    (splitCubicAUnitsEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃) 2).trans <|
    (prodQuotientSqEquiv Kˣ (Kˣ × Kˣ)).trans <|
      MulEquiv.prodCongr (MulEquiv.refl _) (prodQuotientSqEquiv Kˣ Kˣ)

/-- Extract the three unit coordinates `(a₁, a₂, a₃)` from `u : W.Aˣ` under `splitCubicMEquiv`. -/
theorem splitCubicMEquiv_mk (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (u : (splitCubic e₁ e₂ e₃).toAffine.Aˣ)
    {a₁ a₂ a₃ : K} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    (hu : splitCubicEquivProd₃ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ (u : _) = (a₁, a₂, a₃)) :
    splitCubicMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ (QuotientGroup.mk u) =
      (QuotientGroup.mk (Units.mk0 a₁ ha₁),
       QuotientGroup.mk (Units.mk0 a₂ ha₂),
       QuotientGroup.mk (Units.mk0 a₃ ha₃)) := by
  rw [splitCubicMEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    QuotientGroup.congrRangePowMonoidHom_mk,
    splitCubicAUnitsEquiv_eq e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ u ha₁ ha₂ ha₃ hu]
  rfl

/-- Under `splitCubicMEquiv`, `W.normM m` is the product of the three component square classes. -/
theorem normM_eq_of_splitCubicMEquiv (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (m : (splitCubic e₁ e₂ e₃).toAffine.M) :
    (splitCubic e₁ e₂ e₃).toAffine.normM m =
      (splitCubicMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ m).1 *
        (splitCubicMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ m).2.1 *
        (splitCubicMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ m).2.2 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m
  have hU : IsUnit (splitCubicEquivProd₃ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ (u : _)) :=
    u.isUnit.map (splitCubicEquivProd₃ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃).toRingHom
  obtain ⟨hu₁, hu₂₃⟩ := Prod.isUnit_iff.mp hU
  obtain ⟨hu₂, hu₃⟩ := Prod.isUnit_iff.mp hu₂₃
  rw [Affine.normM_mk, splitCubicMEquiv_mk e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ u
      hu₁.ne_zero hu₂.ne_zero hu₃.ne_zero rfl, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  exact congrArg QuotientGroup.mk
    (Units.ext (algebra_norm_splitCubic_eq e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ _))

/-- The square class in `(splitCubic e₁ e₂ e₃).toAffine.M` corresponding to the pair
`(b₁, b₂)` (having components `(b₁, b₂, b₁ * b₂)`). -/
noncomputable def splitCubicPair (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) {b₁ b₂ : K}
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) : (splitCubic e₁ e₂ e₃).toAffine.M :=
  (splitCubicMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃).symm
    (QuotientGroup.mk (Units.mk0 b₁ hb₁),
     QuotientGroup.mk (Units.mk0 b₂ hb₂),
     QuotientGroup.mk (Units.mk0 (b₁ * b₂) (mul_ne_zero hb₁ hb₂)))

@[simp]
theorem splitCubicMEquiv_splitCubicPair (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) {b₁ b₂ : K}
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    splitCubicMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃
      (splitCubicPair e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ hb₁ hb₂) =
      (QuotientGroup.mk (Units.mk0 b₁ hb₁),
       QuotientGroup.mk (Units.mk0 b₂ hb₂),
       QuotientGroup.mk (Units.mk0 (b₁ * b₂) (mul_ne_zero hb₁ hb₂))) :=
  MulEquiv.apply_symm_apply _ _

/-- Every `splitCubicPair` lies in `ker normM`. -/
@[simp]
theorem normM_splitCubicPair (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) {b₁ b₂ : K}
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    (splitCubic e₁ e₂ e₃).toAffine.normM
      (splitCubicPair e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ hb₁ hb₂) = 1 := by
  rw [normM_eq_of_splitCubicMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃, splitCubicMEquiv_splitCubicPair,
    ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
  exact ⟨b₁ * b₂, by simp [pow_two]⟩

private lemma sqClass_mul_self (x : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) : x * x = 1 := by
  simpa only [sq] using QuotientGroup.pow_eq_one_quotient_range_powMonoidHom 2 x

/-- **Norm-kernel equivalence on a split cubic**:
`ker(normM) ≃* (Kˣ ⧸ sq) × (Kˣ ⧸ sq)` via projection onto the first two square-class
coordinates `(b₁, b₂)`. -/
noncomputable def splitCubicKerNormMEquiv (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    (Affine.normM (W := (splitCubic e₁ e₂ e₃).toAffine)).ker ≃*
      (Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) ×
      (Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) where
  toFun m := let t := splitCubicMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ (m : _); (t.1, t.2.1)
  invFun p :=
    ⟨(splitCubicMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃).symm (p.1, p.2, p.1 * p.2), by
      rw [MonoidHom.mem_ker, normM_eq_of_splitCubicMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃,
        MulEquiv.apply_symm_apply]
      dsimp only
      rw [mul_assoc, mul_left_comm p.2 p.1 p.2, ← mul_assoc p.1 p.1,
        sqClass_mul_self p.1, one_mul, sqClass_mul_self p.2]⟩
  map_mul' _ _ := by ext <;> simp
  left_inv m := by
    apply Subtype.ext ((splitCubicMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃).injective ?_)
    rw [MulEquiv.apply_symm_apply]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    have hker : (splitCubic e₁ e₂ e₃).toAffine.normM (m : _) = 1 := m.property
    rw [normM_eq_of_splitCubicMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃] at hker
    let t := splitCubicMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ (m : _)
    change t.1 * t.2.1 = t.2.2
    rw [← mul_one (t.1 * t.2.1), ← sqClass_mul_self t.2.2, ← mul_assoc,
      show t.1 * t.2.1 * t.2.2 = 1 from hker, one_mul]
  right_inv _ := by ext <;> simp

@[simp]
theorem splitCubicKerNormMEquiv_apply (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (m : (Affine.normM (W := (splitCubic e₁ e₂ e₃).toAffine)).ker) :
    splitCubicKerNormMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ m =
      ((splitCubicMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ (m : _)).1,
       (splitCubicMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ (m : _)).2.1) := by
  rw [splitCubicKerNormMEquiv]; rfl

@[simp]
theorem coe_splitCubicKerNormMEquiv_symm (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (p : (Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) ×
      (Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range)) :
    ((splitCubicKerNormMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃).symm p : _) =
      (splitCubicMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃).symm (p.1, p.2, p.1 * p.2) := by
  rw [splitCubicKerNormMEquiv]; rfl

theorem splitCubicKerNormMEquiv_symm_mk (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) {b₁ b₂ : K} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    ((splitCubicKerNormMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃).symm
      (QuotientGroup.mk (Units.mk0 b₁ hb₁), QuotientGroup.mk (Units.mk0 b₂ hb₂)) : _) =
      splitCubicPair e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ hb₁ hb₂ := by
  rw [coe_splitCubicKerNormMEquiv_symm, splitCubicPair, ← QuotientGroup.mk_mul]
  exact congrArg (splitCubicMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃).symm
    (Prod.ext rfl (Prod.ext rfl (congrArg QuotientGroup.mk (Units.ext rfl))))

@[simp]
theorem splitCubicPair_one_one (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    splitCubicPair e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ (one_ne_zero (α := K)) one_ne_zero = 1 := by
  apply (splitCubicMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃).injective
  rw [splitCubicMEquiv_splitCubicPair, map_one]
  exact Prod.ext (congrArg QuotientGroup.mk (Units.ext rfl))
    (Prod.ext (congrArg QuotientGroup.mk (Units.ext rfl))
      (congrArg QuotientGroup.mk (Units.ext (one_mul _))))

theorem splitCubicPair_mul (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    {b₁ b₂ c₁ c₂ : K} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    splitCubicPair e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ hb₁ hb₂ *
        splitCubicPair e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ hc₁ hc₂ =
      splitCubicPair e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ (mul_ne_zero hb₁ hc₁) (mul_ne_zero hb₂ hc₂) := by
  apply (splitCubicMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃).injective
  simp only [map_mul, splitCubicMEquiv_splitCubicPair, Prod.mk_mul_mk, ← QuotientGroup.mk_mul]
  exact Prod.ext (congrArg QuotientGroup.mk (Units.ext rfl))
    (Prod.ext (congrArg QuotientGroup.mk (Units.ext rfl))
      (congrArg QuotientGroup.mk (Units.ext (by dsimp; ring))))

private theorem sqClass_mk_eq_iff {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (QuotientGroup.mk (Units.mk0 x hx) : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) =
        QuotientGroup.mk (Units.mk0 y hy) ↔
      IsSquare (x * y) := by
  rw [eq_comm, QuotientGroup.eq, MonoidHom.mem_range]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨y * (v : K), ?_⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  · have hv' := congrArg Units.val hv
    simp only [powMonoidHom_apply, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val, Units.val_mk0] at hv'
    have hvy : (v : K) ^ 2 * y = x := by
      rw [hv', mul_comm, ← mul_assoc, mul_inv_cancel₀ hy, one_mul]
    linear_combination -y * hvy
  · have hz0 : z ≠ 0 := fun h0 ↦ mul_ne_zero hx hy (by rw [h0, mul_zero] at hz; exact hz)
    refine ⟨Units.mk0 (z / y) (div_ne_zero hz0 hy), Units.ext ?_⟩
    simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0,
      Units.val_mul, Units.val_inv_eq_inv_val]
    rw [div_pow, show z ^ 2 = x * y by rw [sq, hz]]; field_simp

theorem splitCubicPair_eq_iff (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    {b₁ b₂ c₁ c₂ : K} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    splitCubicPair e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ hb₁ hb₂ =
        splitCubicPair e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ hc₁ hc₂ ↔
      IsSquare (b₁ * c₁) ∧ IsSquare (b₂ * c₂) := by
  rw [← (splitCubicMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃).injective.eq_iff,
    splitCubicMEquiv_splitCubicPair, splitCubicMEquiv_splitCubicPair]
  simp only [Prod.mk.injEq, sqClass_mk_eq_iff]
  exact ⟨fun ⟨h₁, h₂, _⟩ ↦ ⟨h₁, h₂⟩, fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦
    ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨u * v, by linear_combination (b₂ * c₂) * hu + (u * u) * hv⟩⟩⟩

/-- `splitCubicPair ... b₁ b₂ = 1` iff both `b₁` and `b₂` are squares in `K`. -/
@[simp]
theorem splitCubicPair_eq_one_iff (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) {b₁ b₂ : K} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    splitCubicPair e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ hb₁ hb₂ = 1 ↔ IsSquare b₁ ∧ IsSquare b₂ := by
  rw [← splitCubicPair_one_one e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃, splitCubicPair_eq_iff]
  simp only [mul_one]

/-- On any element of `ker normM`, equality with `splitCubicPair` reads off the first two
coordinates. -/
theorem eq_splitCubicPair_iff (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    {m : (splitCubic e₁ e₂ e₃).toAffine.M} {b₁ b₂ : K} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    m = splitCubicPair e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ hb₁ hb₂ ↔
      (splitCubic e₁ e₂ e₃).toAffine.normM m = 1 ∧
      (splitCubicMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ m).1 =
        QuotientGroup.mk (Units.mk0 b₁ hb₁) ∧
      (splitCubicMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ m).2.1 =
        QuotientGroup.mk (Units.mk0 b₂ hb₂) := by
  refine ⟨fun hm ↦ hm ▸ ⟨normM_splitCubicPair _ _ _ _ _ _ _ _ _, by simp, by simp⟩, ?_⟩
  rintro ⟨hm_norm, h1, h2⟩
  exact congrArg Subtype.val ((splitCubicKerNormMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃).injective
    (Prod.ext (by simp [h1]) (by simp [h2]) :
      splitCubicKerNormMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ ⟨m, hm_norm⟩ =
        splitCubicKerNormMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃
          ⟨splitCubicPair e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ hb₁ hb₂, normM_splitCubicPair ..⟩))

/-- Coordinate evaluation of `μX x` off `{e₁, e₂, e₃}` under `splitCubicMEquiv`. -/
theorem splitCubicMEquiv_μX_of_ne (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) {x : K}
    (hx₁ : x ≠ e₁) (hx₂ : x ≠ e₂) (hx₃ : x ≠ e₃) :
    splitCubicMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃
      (@Affine.μX K _ (splitCubic e₁ e₂ e₃).toAffine _
        (isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃) x) =
      (QuotientGroup.mk (Units.mk0 (x - e₁) (sub_ne_zero.mpr hx₁)),
       QuotientGroup.mk (Units.mk0 (x - e₂) (sub_ne_zero.mpr hx₂)),
       QuotientGroup.mk (Units.mk0 (x - e₃) (sub_ne_zero.mpr hx₃))) := by
  let _ : (splitCubic e₁ e₂ e₃).toAffine.IsElliptic :=
    isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃
  let W := (splitCubic e₁ e₂ e₃).toAffine
  have hf : W.f.eval x ≠ 0 := by
    rw [splitCubic_eval_f]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx₁) (sub_ne_zero.mpr hx₂))
      (sub_ne_zero.mpr hx₃)
  rw [W.μX_of_eval_f_ne_zero hf]
  refine splitCubicMEquiv_mk e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ _
    (sub_ne_zero.mpr hx₁) (sub_ne_zero.mpr hx₂) (sub_ne_zero.mpr hx₃) ?_
  rw [IsUnit.unit_spec, splitCubicEquivProd₃_mk]
  simp only [eval_sub, eval_C, eval_X]

/-- On any affine point `(x, y)` of `splitCubic e₁ e₂ e₃` with `x ∉ {e₁, e₂, e₃}`,
`μ₀ (.some x y h) = splitCubicPair ... (x - e₁) (x - e₂)`. -/
theorem μ₀_some_eq_splitCubicPair_of_ne (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) {x y : K}
    (h : (splitCubic e₁ e₂ e₃).toAffine.Nonsingular x y)
    (hx₁ : x ≠ e₁) (hx₂ : x ≠ e₂) (hx₃ : x ≠ e₃) :
    @Affine.μ₀ K _ (splitCubic e₁ e₂ e₃).toAffine _
      (isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃) (.some x y h) =
      splitCubicPair e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃
        (sub_ne_zero.mpr hx₁) (sub_ne_zero.mpr hx₂) := by
  let _ : (splitCubic e₁ e₂ e₃).toAffine.IsElliptic :=
    isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃
  rw [Affine.μ₀_some]
  refine (eq_splitCubicPair_iff e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ _ _).mpr ⟨Affine.normM_μX_eq_one h.1,
    ?_, ?_⟩ <;> rw [splitCubicMEquiv_μX_of_ne _ _ _ _ _ _ _ hx₁ hx₂ hx₃]

private lemma μX_root_aux (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) {e r₁ r₂ a₁ a₂ a₃ : K}
    (he : (splitCubic e₁ e₂ e₃).toAffine.f.eval e = 0)
    (hcof : (splitCubic e₁ e₂ e₃).toAffine.fCofactor e = (X - C r₁) * (X - C r₂))
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    (h1 : (e - e₁) + (e₁ - r₁) * (e₁ - r₂) = a₁)
    (h2 : (e - e₂) + (e₂ - r₁) * (e₂ - r₂) = a₂)
    (h3 : (e - e₃) + (e₃ - r₁) * (e₃ - r₂) = a₃) :
    @Affine.μX K _ (splitCubic e₁ e₂ e₃).toAffine _
        (isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃) e =
      splitCubicPair e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ ha₁ ha₂ := by
  let _ : (splitCubic e₁ e₂ e₃).toAffine.IsElliptic :=
    isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃
  let W := (splitCubic e₁ e₂ e₃).toAffine
  have hns : W.Nonsingular e 0 :=
    (nonsingular_splitCubic_iff hchar h₁₂ h₁₃ h₂₃ e 0).mpr (by rw [← splitCubic_eval_f, he]; ring)
  have hmeq : splitCubicMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ (W.μX e) =
      (QuotientGroup.mk (Units.mk0 a₁ ha₁),
       QuotientGroup.mk (Units.mk0 a₂ ha₂),
       QuotientGroup.mk (Units.mk0 a₃ ha₃)) := by
    rw [W.μX_of_eval_f_eq_zero he]
    refine splitCubicMEquiv_mk e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ _ ha₁ ha₂ ha₃ ?_
    rw [IsUnit.unit_spec, splitCubicEquivProd₃_mk]
    dsimp only [W]; rw [hcof]
    simp only [eval_add, eval_sub, eval_C, eval_X, eval_mul, h1, h2, h3]
  refine (eq_splitCubicPair_iff e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ ha₁ ha₂).mpr
    ⟨Affine.normM_μX_eq_one hns.1, ?_, ?_⟩ <;> rw [hmeq]

/-- Value of `μX e₁` on the first `2`-torsion root `e₁`. -/
theorem μX_root₁ (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    @Affine.μX K _ (splitCubic e₁ e₂ e₃).toAffine _
        (isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃) e₁ =
      splitCubicPair e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃
        (mul_ne_zero (sub_ne_zero.mpr h₁₂) (sub_ne_zero.mpr h₁₃)) (sub_ne_zero.mpr h₁₂) :=
  μX_root_aux e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ (e := e₁) (r₁ := e₂) (r₂ := e₃)
    (by rw [splitCubic_eval_f]; ring) (splitCubic_fCofactor_eq e₁ e₂ e₃)
    _ _ (sub_ne_zero.mpr h₁₃) (by ring) (by ring) (by ring)

/-- Value of `μX e₂` on the second `2`-torsion root `e₂`. -/
theorem μX_root₂ (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    @Affine.μX K _ (splitCubic e₁ e₂ e₃).toAffine _
        (isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃) e₂ =
      splitCubicPair e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ (sub_ne_zero.mpr h₁₂.symm)
        (mul_ne_zero (sub_ne_zero.mpr h₁₂.symm) (sub_ne_zero.mpr h₂₃)) :=
  μX_root_aux e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ (e := e₂) (r₁ := e₁) (r₂ := e₃)
    (by rw [splitCubic_eval_f]; ring)
    (Affine.fCofactor_eq_of_f_eq_mul _ (by rw [splitCubic_f_eq]; ring))
    _ _ (sub_ne_zero.mpr h₂₃) (by ring) (by ring) (by ring)

/-- Value of `μX e₃` on the third `2`-torsion root `e₃`. -/
theorem μX_root₃ (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    @Affine.μX K _ (splitCubic e₁ e₂ e₃).toAffine _
        (isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃) e₃ =
      splitCubicPair e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃
        (sub_ne_zero.mpr h₁₃.symm) (sub_ne_zero.mpr h₂₃.symm) :=
  μX_root_aux e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ (e := e₃) (r₁ := e₁) (r₂ := e₂)
    (by rw [splitCubic_eval_f]; ring) (Affine.fCofactor_eq_of_f_eq_mul _ (splitCubic_f_eq e₁ e₂ e₃))
    _ _ (mul_ne_zero (sub_ne_zero.mpr h₁₃.symm) (sub_ne_zero.mpr h₂₃.symm))
    (by ring) (by ring) (by ring)

/-- On any split cubic, `μX e₁ * μX e₂ = μX e₃`. -/
theorem μX_root₁_mul_μX_root₂ (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    @Affine.μX K _ (splitCubic e₁ e₂ e₃).toAffine _
        (isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃) e₁ *
      @Affine.μX K _ (splitCubic e₁ e₂ e₃).toAffine _
        (isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃) e₂ =
      @Affine.μX K _ (splitCubic e₁ e₂ e₃).toAffine _
        (isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃) e₃ := by
  rw [μX_root₁ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃, μX_root₂ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃,
    μX_root₃ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃, splitCubicPair_mul,
    splitCubicPair_eq_iff e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃]
  exact ⟨⟨(e₁ - e₂) * (e₃ - e₁), by ring⟩, ⟨(e₁ - e₂) * (e₃ - e₂), by ring⟩⟩

end SplitCubicEtale

/-! ### Homogeneous spaces and local descent equivalence -/

section HomogSpace

/-- **Split-cubic 2-descent homogeneous space equations**: a triple `(z₁, z₂, z₃)` solves the
diagonal quadric pair associated to `(b₁, b₂)` for `splitCubic e₁ e₂ e₃` when
$b_1 z_1^2 - b_2 z_2^2 = e_2 - e_1$ and $b_1 z_1^2 - b_1 b_2 z_3^2 = e_3 - e_1$. -/
def SplitCubicHomogSol {R : Type*} [CommRing R] (e₁ e₂ e₃ b₁ b₂ z₁ z₂ z₃ : R) : Prop :=
  b₁ * z₁ ^ 2 - b₂ * z₂ ^ 2 = e₂ - e₁ ∧ b₁ * z₁ ^ 2 - b₁ * b₂ * z₃ ^ 2 = e₃ - e₁

/-- Definitional unfolding of `SplitCubicHomogSol`. -/
theorem splitCubicHomogSol_def {R : Type*} [CommRing R] (e₁ e₂ e₃ b₁ b₂ z₁ z₂ z₃ : R) :
    SplitCubicHomogSol e₁ e₂ e₃ b₁ b₂ z₁ z₂ z₃ ↔
      b₁ * z₁ ^ 2 - b₂ * z₂ ^ 2 = e₂ - e₁ ∧ b₁ * z₁ ^ 2 - b₁ * b₂ * z₃ ^ 2 = e₃ - e₁ :=
  Iff.rfl

/-- Ring homomorphisms preserve solutions of `SplitCubicHomogSol`. -/
theorem SplitCubicHomogSol.map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {e₁ e₂ e₃ b₁ b₂ z₁ z₂ z₃ : R} (h : SplitCubicHomogSol e₁ e₂ e₃ b₁ b₂ z₁ z₂ z₃) :
    SplitCubicHomogSol (φ e₁) (φ e₂) (φ e₃) (φ b₁) (φ b₂) (φ z₁) (φ z₂) (φ z₃) :=
  ⟨by simpa [map_sub, map_mul, map_pow] using congrArg φ h.1,
   by simpa [map_sub, map_mul, map_pow] using congrArg φ h.2⟩

/-- Rescaling a solution of `SplitCubicHomogSol` by square roots `(u, v)` of `(b₁, b₂)` relates
`(1, 1)` to `(b₁, b₂)`. -/
theorem SplitCubicHomogSol.of_one {K : Type*} [Field K] {e₁ e₂ e₃ b₁ b₂ w₁ w₂ w₃ u v : K}
    (hu : u ^ 2 = b₁) (hv : v ^ 2 = b₂) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hw : SplitCubicHomogSol e₁ e₂ e₃ 1 1 w₁ w₂ w₃) :
    SplitCubicHomogSol e₁ e₂ e₃ b₁ b₂ (w₁ / u) (w₂ / v) (w₃ / (u * v)) := by
  refine ⟨?_, ?_⟩
  · rw [div_pow, div_pow, hu, hv, mul_div_cancel₀ _ hb₁, mul_div_cancel₀ _ hb₂]
    simpa [one_mul] using hw.1
  · rw [div_pow, div_pow, mul_pow, hu, hv, mul_div_cancel₀ _ hb₁,
      mul_div_cancel₀ _ (mul_ne_zero hb₁ hb₂)]
    simpa [one_mul] using hw.2

/-- Over any field of characteristic different from `2` with pairwise distinct `e₁, e₂, e₃`, a
solution of `SplitCubicHomogSol` places `splitCubicPair ... b₁ b₂` in the range of `μ`. -/
theorem splitCubicPair_mem_range_μ_of_homogSol {K : Type*} [Field K] [DecidableEq K]
    (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    {b₁ b₂ : K} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) {z₁ z₂ z₃ : K}
    (hsol : SplitCubicHomogSol e₁ e₂ e₃ b₁ b₂ z₁ z₂ z₃) :
    splitCubicPair e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ hb₁ hb₂ ∈
      (@Affine.μ K _ (splitCubic e₁ e₂ e₃).toAffine _ _
        (isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃)).range := by
  let _ : (splitCubic e₁ e₂ e₃).toAffine.IsElliptic :=
    isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃
  let x : K := e₁ + b₁ * z₁ ^ 2
  have hx₁ : x - e₁ = b₁ * z₁ ^ 2 := by dsimp only [x]; ring
  have hx₂ : x - e₂ = b₂ * z₂ ^ 2 := by dsimp only [x]; linear_combination hsol.1
  have hx₃ : x - e₃ = b₁ * b₂ * z₃ ^ 2 := by dsimp only [x]; linear_combination hsol.2
  have hns : (splitCubic e₁ e₂ e₃).toAffine.Nonsingular x (b₁ * b₂ * z₁ * z₂ * z₃) := by
    rw [nonsingular_splitCubic_iff hchar h₁₂ h₁₃ h₂₃, hx₁, hx₂, hx₃]; ring
  refine ⟨.ofAdd (.some x _ hns), ?_⟩
  rw [Affine.μ_apply]
  by_cases hz₁ : z₁ = 0
  · have hxe₁ : x = e₁ := by simp [x, hz₁]
    have h12 : e₁ - e₂ = b₂ * z₂ ^ 2 := by linear_combination hx₂ - hxe₁
    have h13 : e₁ - e₃ = b₁ * b₂ * z₃ ^ 2 := by linear_combination hx₃ - hxe₁
    rw [Affine.μ₀_some, hxe₁, μX_root₁ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃,
      splitCubicPair_eq_iff e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃]
    exact ⟨⟨b₁ * b₂ * z₂ * z₃, by rw [h12, h13]; ring⟩, ⟨b₂ * z₂, by rw [h12]; ring⟩⟩
  · have hxne₁ : x ≠ e₁ := fun h0 ↦
      mul_ne_zero hb₁ (pow_ne_zero 2 hz₁) (by linear_combination h0 - hx₁)
    by_cases hz₂ : z₂ = 0
    · have hxe₂ : x = e₂ := sub_eq_zero.mp (by rw [hx₂, hz₂]; ring)
      rw [Affine.μ₀_some, hxe₂, μX_root₂ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃,
        splitCubicPair_eq_iff e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃]
      exact ⟨⟨b₁ * z₁, by rw [show e₂ - e₁ = b₁ * z₁ ^ 2 by linear_combination hx₁ - hxe₂]; ring⟩,
        ⟨b₁ * b₂ * z₁ * z₃, by rw [show e₂ - e₁ = b₁ * z₁ ^ 2 by linear_combination hx₁ - hxe₂,
          show e₂ - e₃ = b₁ * b₂ * z₃ ^ 2 by linear_combination hx₃ - hxe₂]; ring⟩⟩
    · have hxne₂ : x ≠ e₂ := fun h0 ↦
        mul_ne_zero hb₂ (pow_ne_zero 2 hz₂) (by linear_combination h0 - hx₂)
      by_cases hz₃ : z₃ = 0
      · have hxe₃ : x = e₃ := sub_eq_zero.mp (by rw [hx₃, hz₃]; ring)
        rw [Affine.μ₀_some, hxe₃, μX_root₃ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃,
          splitCubicPair_eq_iff e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃]
        exact ⟨⟨b₁ * z₁, by rw [show e₃ - e₁ = b₁ * z₁ ^ 2 by linear_combination hx₁ - hxe₃]; ring⟩,
          ⟨b₂ * z₂, by rw [show e₃ - e₂ = b₂ * z₂ ^ 2 by linear_combination hx₂ - hxe₃]; ring⟩⟩
      · have hxne₃ : x ≠ e₃ := fun h0 ↦
          mul_ne_zero (mul_ne_zero hb₁ hb₂) (pow_ne_zero 2 hz₃) (by linear_combination h0 - hx₃)
        rw [μ₀_some_eq_splitCubicPair_of_ne e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ hns hxne₁ hxne₂ hxne₃,
          splitCubicPair_eq_iff e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃]
        exact ⟨⟨b₁ * z₁, by rw [hx₁]; ring⟩, ⟨b₂ * z₂, by rw [hx₂]; ring⟩⟩

/-- Conversely, over any field of characteristic different from `2`, any element in the range of
`μ` either represents `(1, 1)` (`IsSquare b₁ ∧ IsSquare b₂`) or solves `SplitCubicHomogSol`. -/
theorem exists_homogSol_or_isSquare_of_mem_range_μ {K : Type*} [Field K] [DecidableEq K]
    (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    {b₁ b₂ : K} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hm : splitCubicPair e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ hb₁ hb₂ ∈
      (@Affine.μ K _ (splitCubic e₁ e₂ e₃).toAffine _ _
        (isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃)).range) :
    (IsSquare b₁ ∧ IsSquare b₂) ∨
      ∃ z₁ z₂ z₃ : K, SplitCubicHomogSol e₁ e₂ e₃ b₁ b₂ z₁ z₂ z₃ := by
  let _ : (splitCubic e₁ e₂ e₃).toAffine.IsElliptic :=
    isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃
  obtain ⟨P', hP'⟩ := hm
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P'
  rw [Affine.μ_apply] at hP'
  have hdiv {a b u : K} (hb : b ≠ 0) (hu : a * b = u * u) : b * (u / b) ^ 2 = a := by
    rw [div_pow, sq, ← hu]; field_simp
  match P with
  | 0 =>
    left; rw [Affine.μ₀_zero, eq_comm, splitCubicPair_eq_one_iff] at hP'; exact hP'
  | .some x y hns =>
    right
    by_cases hx₁ : x = e₁
    · rw [Affine.μ₀_some, hx₁, μX_root₁ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃,
        splitCubicPair_eq_iff e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃] at hP'
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hP'
      have hv0 : v ≠ 0 := fun h ↦ mul_ne_zero (sub_ne_zero.mpr h₁₂) hb₂ (by rw [hv, h, mul_zero])
      have h2 := hdiv hb₂ hv
      have h3 : b₁ * b₂ * (u / (b₁ * v)) ^ 2 = e₁ - e₃ := by
        rw [div_pow, mul_pow, pow_two u, pow_two v, ← hu, ← hv]
        have he₁₂0 : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr h₁₂; field_simp
      refine ⟨0, v / b₂, u / (b₁ * v), by linear_combination -h2, by linear_combination -h3⟩
    · by_cases hx₂ : x = e₂
      · rw [Affine.μ₀_some, hx₂, μX_root₂ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃,
          splitCubicPair_eq_iff e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃] at hP'
        obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hP'
        have hu0 : u ≠ 0 := fun h ↦
          mul_ne_zero (sub_ne_zero.mpr h₁₂.symm) hb₁ (by rw [hu, h, mul_zero])
        have h1 := hdiv hb₁ hu
        have h3 : b₁ * b₂ * (v / (b₂ * u)) ^ 2 = e₂ - e₃ := by
          rw [div_pow, mul_pow, pow_two u, pow_two v, ← hu, ← hv]
          have he₂₁0 : e₂ - e₁ ≠ 0 := sub_ne_zero.mpr h₁₂.symm; field_simp
        refine ⟨u / b₁, 0, v / (b₂ * u),
          by simpa [zero_pow two_ne_zero] using h1, by linear_combination h1 - h3⟩
      · by_cases hx₃ : x = e₃
        · rw [Affine.μ₀_some, hx₃, μX_root₃ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃,
            splitCubicPair_eq_iff e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃] at hP'
          obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hP'
          have h1 := hdiv hb₁ hu; have h2 := hdiv hb₂ hv
          refine ⟨u / b₁, v / b₂, 0, by linear_combination h1 - h2,
            by simpa [zero_pow two_ne_zero] using h1⟩
        · rw [μ₀_some_eq_splitCubicPair_of_ne e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ hns hx₁ hx₂ hx₃,
            splitCubicPair_eq_iff e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃] at hP'
          obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hP'
          have hu0 : u ≠ 0 := fun h ↦
            mul_ne_zero (sub_ne_zero.mpr hx₁) hb₁ (by rw [hu, h, mul_zero])
          have hv0 : v ≠ 0 := fun h ↦
            mul_ne_zero (sub_ne_zero.mpr hx₂) hb₂ (by rw [hv, h, mul_zero])
          have heq : y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃) :=
            (splitCubic_equation_iff e₁ e₂ e₃ x y).mp hns.1
          have h1 := hdiv hb₁ hu; have h2 := hdiv hb₂ hv
          have h3 : b₁ * b₂ * (y / (u * v)) ^ 2 = x - e₃ := by
            rw [div_pow, mul_pow, heq, pow_two u, pow_two v, ← hu, ← hv]; field_simp
          refine ⟨u / b₁, v / b₂, y / (u * v),
            by linear_combination h1 - h2, by linear_combination h1 - h3⟩

/-- Whenever the trivial class `(1, 1)` admits an affine solution in `K`, membership in
`(μ W).range` is equivalent to solvability of `SplitCubicHomogSol`. -/
theorem exists_homogSol_iff_mem_range_μ_of_one {K : Type*} [Field K] [DecidableEq K]
    (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (hone : ∃ w₁ w₂ w₃ : K, SplitCubicHomogSol e₁ e₂ e₃ 1 1 w₁ w₂ w₃)
    {b₁ b₂ : K} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    splitCubicPair e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ hb₁ hb₂ ∈
        (@Affine.μ K _ (splitCubic e₁ e₂ e₃).toAffine _ _
          (isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃)).range ↔
      ∃ z₁ z₂ z₃ : K, SplitCubicHomogSol e₁ e₂ e₃ b₁ b₂ z₁ z₂ z₃ := by
  refine ⟨fun hm ↦ ?_, fun ⟨z₁, z₂, z₃, hsol⟩ ↦
    splitCubicPair_mem_range_μ_of_homogSol e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ hb₁ hb₂ hsol⟩
  rcases exists_homogSol_or_isSquare_of_mem_range_μ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ hb₁ hb₂ hm with
    ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ | hsol
  · obtain ⟨w₁, w₂, w₃, hw⟩ := hone
    exact ⟨w₁ / u, w₂ / v, w₃ / (u * v), hw.of_one (by rw [sq, hu]) (by rw [sq, hv]) hb₁ hb₂⟩
  · exact hsol

/-- Over `ℝ`, the trivial homogeneous space `(1, 1)` always admits a solution. -/
theorem exists_splitCubicHomogSol_one_real (e₁ e₂ e₃ : ℝ) :
    ∃ z₁ z₂ z₃ : ℝ, SplitCubicHomogSol e₁ e₂ e₃ 1 1 z₁ z₂ z₃ := by
  let M : ℝ := max (|e₂ - e₁|) (|e₃ - e₁|) + 1
  have h1 : 0 ≤ M - (e₂ - e₁) := by
    linarith [le_abs_self (e₂ - e₁), le_max_left |e₂ - e₁| |e₃ - e₁|]
  have h2 : 0 ≤ M - (e₃ - e₁) := by
    linarith [le_abs_self (e₃ - e₁), le_max_right |e₂ - e₁| |e₃ - e₁|]
  refine ⟨Real.sqrt M, Real.sqrt (M - (e₂ - e₁)), Real.sqrt (M - (e₃ - e₁)), ?_, ?_⟩
  · rw [one_mul, one_mul, Real.sq_sqrt (by positivity), Real.sq_sqrt h1]; ring
  · rw [one_mul, one_mul, Real.sq_sqrt (by positivity), Real.sq_sqrt h2]; ring

/-- Over `ℚ_[p]` for any prime `p`, the trivial homogeneous space `(1, 1)` always admits a
solution (via deep-unit square lifting near `1`). -/
theorem exists_splitCubicHomogSol_one_padic (p : ℕ) [hp : Fact p.Prime] (e₁ e₂ e₃ : ℚ_[p]) :
    ∃ z₁ z₂ z₃ : ℚ_[p], SplitCubicHomogSol e₁ e₂ e₃ 1 1 z₁ z₂ z₃ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have htend : Filter.Tendsto (fun k : ℕ ↦ ((p : ℝ)⁻¹) ^ (2 * k)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)).comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
  let R : ℝ := max ‖e₂ - e₁‖ ‖e₃ - e₁‖ + 1
  have hR : 0 < R := by positivity
  obtain ⟨k, hk⟩ := (htend.eventually
    (Iic_mem_nhds (by positivity : (0 : ℝ) < (p : ℝ) ^ (-(3 : ℤ)) / R))).exists
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hsq_near (d : ℚ_[p]) (hd : ‖d‖ ≤ R) : IsSquare (1 - d * (p : ℚ_[p]) ^ (2 * k)) := by
    have hnorm : ‖(1 - d * (p : ℚ_[p]) ^ (2 * k)) - 1‖ ≤ (p : ℝ) ^ (-(3 : ℤ)) := by
      rw [sub_sub_cancel_left, norm_neg, norm_mul, norm_pow, Padic.norm_p]
      calc ‖d‖ * ((p : ℝ)⁻¹) ^ (2 * k) ≤ R * ((p : ℝ)⁻¹) ^ (2 * k) :=
            mul_le_mul_of_nonneg_right hd (by positivity)
        _ ≤ R * ((p : ℝ) ^ (-(3 : ℤ)) / R) := mul_le_mul_of_nonneg_left hk hR.le
        _ = (p : ℝ) ^ (-(3 : ℤ)) := mul_div_cancel₀ _ hR.ne'
    have hne : 1 - d * (p : ℚ_[p]) ^ (2 * k) ≠ 0 := fun h0 ↦ by
      have h1 : (p : ℝ) ^ (-(3 : ℤ)) < 1 := zpow_lt_one_of_neg₀ hp1 (by norm_num)
      rw [h0, zero_sub, norm_neg, norm_one] at hnorm; linarith
    have hval2 : TauCeti.natCastValuation ℚ_[p] 2 two_ne_zero ≤ 1 := by
      by_cases hp2 : p = 2
      · subst hp2; rw [Padic.natCastValuation_self]
      · rw [Padic.natCastValuation_two p hp2]; norm_num
    have hdepth : 2 * TauCeti.natCastValuation ℚ_[p] 2 (two_ne_zero (α := ℚ_[p])) + 1 ≤ 3 := by
      omega
    obtain ⟨u, hu⟩ := TauCeti.unitFiltration_le_range_powMonoidHom_two (two_ne_zero (α := ℚ_[p]))
      (TauCeti.unitFiltration_antitone hdepth
        ((Padic.mem_unitFiltration_iff_norm_sub_one_le (x := Units.mk0 _ hne)
          (by norm_num)).mpr hnorm))
    exact ⟨(u : ℚ_[p]), by simpa [← pow_two] using (congrArg Units.val hu).symm⟩
  obtain ⟨w₂, hw₂⟩ := hsq_near (e₂ - e₁) (by linarith [le_max_left ‖e₂ - e₁‖ ‖e₃ - e₁‖])
  obtain ⟨w₃, hw₃⟩ := hsq_near (e₃ - e₁) (by linarith [le_max_right ‖e₂ - e₁‖ ‖e₃ - e₁‖])
  let z₁ : ℚ_[p] := ((p : ℚ_[p]) ^ k)⁻¹
  have hz1sq : z₁ ^ 2 * (p : ℚ_[p]) ^ (2 * k) = 1 := by
    rw [inv_pow, ← pow_mul, mul_comm k 2, inv_mul_cancel₀ (pow_ne_zero _ hp0)]
  rw [← pow_two] at hw₂ hw₃
  refine ⟨z₁, w₂ * z₁, w₃ * z₁, ?_, ?_⟩
  · rw [one_mul, one_mul, mul_pow, ← hw₂]; linear_combination (e₂ - e₁) * hz1sq
  · rw [one_mul, one_mul, mul_pow, ← hw₃]; linear_combination (e₃ - e₁) * hz1sq

private theorem splitCubicPair_mem_localCondition_iff_of_one {K L : Type*} [Field K] [Field L]
    [Algebra K L] (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    {b₁ b₂ : K} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hone : ∃ w₁ w₂ w₃ : L, SplitCubicHomogSol (algebraMap K L e₁) (algebraMap K L e₂)
      (algebraMap K L e₃) 1 1 w₁ w₂ w₃) :
    splitCubicPair e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ hb₁ hb₂ ∈
        @Affine.localCondition K _ (splitCubic e₁ e₂ e₃).toAffine L _ _
          (isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃) _ ↔
      ∃ z₁ z₂ z₃ : L, SplitCubicHomogSol (algebraMap K L e₁) (algebraMap K L e₂)
        (algebraMap K L e₃) (algebraMap K L b₁) (algebraMap K L b₂) z₁ z₂ z₃ := by
  classical
  let W := splitCubic e₁ e₂ e₃
  let _ : W.toAffine.IsElliptic := isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃
  rw [Affine.mem_localCondition_iff]
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (splitCubicPair e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ hb₁ hb₂)
  rw [← hu, Affine.localRes_mk]
  have hcharL : ringChar L ≠ 2 := Algebra.ringChar_eq K L ▸ hchar
  have h₁₂L : algebraMap K L e₁ ≠ algebraMap K L e₂ := fun h ↦ h₁₂ ((algebraMap K L).injective h)
  have h₁₃L : algebraMap K L e₁ ≠ algebraMap K L e₃ := fun h ↦ h₁₃ ((algebraMap K L).injective h)
  have h₂₃L : algebraMap K L e₂ ≠ algebraMap K L e₃ := fun h ↦ h₂₃ ((algebraMap K L).injective h)
  have aux : ∀ (W' : WeierstrassCurve L) [W'.toAffine.IsElliptic] [W'.toAffine.IsCharNeTwoNF]
      (hEq : W' = splitCubic (algebraMap K L e₁) (algebraMap K L e₂) (algebraMap K L e₃))
      (ψ : W.toAffine.A →+* W'.toAffine.A)
      (hψ : ∀ p : K[X], ψ (AdjoinRoot.mk (splitCubic e₁ e₂ e₃).toAffine.f p) =
        AdjoinRoot.mk W'.toAffine.f (p.map (algebraMap K L))),
      (QuotientGroup.mk (Units.map ψ.toMonoidHom u) : W'.toAffine.M) ∈
          (Affine.μ (W := W'.toAffine)).range ↔
        ∃ z₁ z₂ z₃ : L, SplitCubicHomogSol (algebraMap K L e₁) (algebraMap K L e₂)
          (algebraMap K L e₃) (algebraMap K L b₁) (algebraMap K L b₂) z₁ z₂ z₃ := by
    intro W' _ _ hEq ψ hψ; subst hEq
    have hU : IsUnit (splitCubicEquivProd₃ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ (u : _)) :=
      u.isUnit.map (splitCubicEquivProd₃ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃).toRingHom
    obtain ⟨ha₁, ha₂₃⟩ := Prod.isUnit_iff.mp hU; obtain ⟨ha₂, ha₃⟩ := Prod.isUnit_iff.mp ha₂₃
    set t := splitCubicEquivProd₃ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ (u : _)
    have hu_prod := congrArg (splitCubicMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃) hu
    rw [splitCubicMEquiv_mk e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ u
        ha₁.ne_zero ha₂.ne_zero ha₃.ne_zero rfl, splitCubicMEquiv_splitCubicPair] at hu_prod
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (u : W.toAffine.A)
    have hvals : splitCubicEquivProd₃ (algebraMap K L e₁) (algebraMap K L e₂)
        (algebraMap K L e₃) hcharL h₁₂L h₁₃L h₂₃L (ψ (u : _)) =
        (algebraMap K L t.1, algebraMap K L t.2.1, algebraMap K L t.2.2) := by
      simp only [t, ← hp]; rw [hψ, splitCubicEquivProd₃_mk, splitCubicEquivProd₃_mk]
      simp only [Polynomial.eval_map, Polynomial.eval₂_at_apply]
    have hLne : ∀ {x : K}, x ≠ 0 → algebraMap K L x ≠ 0 := (map_ne_zero (algebraMap K L)).mpr
    have hmap_sq : ∀ {x y : K} (hx : x ≠ 0) (hy : y ≠ 0),
        (QuotientGroup.mk (Units.mk0 x hx) : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) =
          QuotientGroup.mk (Units.mk0 y hy) →
        (QuotientGroup.mk (Units.mk0 (algebraMap K L x) (hLne hx)) :
          Lˣ ⧸ (powMonoidHom 2 : Lˣ →* Lˣ).range) =
          QuotientGroup.mk (Units.mk0 (algebraMap K L y) (hLne hy)) := by
      intro x y hx hy hxy; rw [sqClass_mk_eq_iff] at hxy ⊢
      obtain ⟨r, hr⟩ := hxy
      exact ⟨algebraMap K L r, by simpa only [map_mul] using congrArg (algebraMap K L) hr⟩
    have hu_pair : (QuotientGroup.mk (Units.map ψ.toMonoidHom u) :
        (splitCubic (algebraMap K L e₁) (algebraMap K L e₂) (algebraMap K L e₃)).toAffine.M) =
        splitCubicPair (algebraMap K L e₁) (algebraMap K L e₂) (algebraMap K L e₃)
          hcharL h₁₂L h₁₃L h₂₃L (hLne hb₁) (hLne hb₂) := by
      refine (eq_splitCubicPair_iff (algebraMap K L e₁) (algebraMap K L e₂) (algebraMap K L e₃)
        hcharL h₁₂L h₁₃L h₂₃L _ _).mpr ⟨?_, ?_, ?_⟩
      · have hnormu : W.toAffine.normM (QuotientGroup.mk u) = 1 := hu ▸ normM_splitCubicPair ..
        rw [Affine.normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at hnormu ⊢
        obtain ⟨y, hy⟩ := hnormu; refine ⟨algebraMap K L y, ?_⟩
        have hψu : ((Units.map ψ.toMonoidHom u : _) : _) = ψ (u : _) := rfl
        rw [Units.coe_map, hψu, algebra_norm_splitCubic_eq (algebraMap K L e₁)
          (algebraMap K L e₂) (algebraMap K L e₃) hcharL h₁₂L h₁₃L h₂₃L, hvals]
        rw [Units.coe_map, algebra_norm_splitCubic_eq e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃] at hy
        simpa only [map_mul, map_pow] using congrArg (algebraMap K L) hy
      · rw [splitCubicMEquiv_mk _ _ _ hcharL h₁₂L h₁₃L h₂₃L (Units.map ψ.toMonoidHom u)
          (hLne ha₁.ne_zero) (hLne ha₂.ne_zero) (hLne ha₃.ne_zero) hvals]
        exact hmap_sq ha₁.ne_zero hb₁ (congrArg Prod.fst hu_prod)
      · rw [splitCubicMEquiv_mk _ _ _ hcharL h₁₂L h₁₃L h₂₃L (Units.map ψ.toMonoidHom u)
          (hLne ha₁.ne_zero) (hLne ha₂.ne_zero) (hLne ha₃.ne_zero) hvals]
        exact hmap_sq ha₂.ne_zero hb₂ (congrArg (fun z ↦ z.2.1) hu_prod)
    rw [hu_pair]
    exact exists_homogSol_iff_mem_range_μ_of_one (algebraMap K L e₁) (algebraMap K L e₂)
      (algebraMap K L e₃) hcharL h₁₂L h₁₃L h₂₃L hone _ _
  exact aux (W.baseChange L) (baseChange_splitCubic e₁ e₂ e₃)
    (W.toAffine.mapA L) (W.toAffine.mapA_mk L)

private lemma mem_localCondition_iff_of_ringEquiv {L M : Type*} [Field L] [Field M] [Algebra ℚ L]
    (eqv : L ≃+* M) (heqv : ∀ q : ℚ, eqv (algebraMap ℚ L q) = (q : M))
    (e₁ e₂ e₃ : ℚ) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    {b₁ b₂ : ℚ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hone : ∃ w₁ w₂ w₃ : M, SplitCubicHomogSol (e₁ : M) e₂ e₃ 1 1 w₁ w₂ w₃) :
    splitCubicPair e₁ e₂ e₃ (by simp) h₁₂ h₁₃ h₂₃ hb₁ hb₂ ∈
        @Affine.localCondition ℚ _ (splitCubic e₁ e₂ e₃).toAffine L _ _
          (isElliptic_splitCubic_of_ne (by simp) h₁₂ h₁₃ h₂₃) _ ↔
      ∃ z₁ z₂ z₃ : M, SplitCubicHomogSol (e₁ : M) e₂ e₃ b₁ b₂ z₁ z₂ z₃ := by
  have hsymm (q : ℚ) : eqv.symm (q : M) = algebraMap ℚ L q := by
    rw [← heqv q, RingEquiv.symm_apply_apply]
  obtain ⟨w₁, w₂, w₃, hw⟩ := hone
  rw [splitCubicPair_mem_localCondition_iff_of_one e₁ e₂ e₃ (by simp) h₁₂ h₁₃ h₂₃ hb₁ hb₂
    ⟨eqv.symm w₁, eqv.symm w₂, eqv.symm w₃, by simpa [hsymm] using hw.map eqv.symm.toRingHom⟩]
  exact ⟨fun ⟨z₁, z₂, z₃, hz⟩ ↦ ⟨eqv z₁, eqv z₂, eqv z₃,
      by simpa [heqv] using hz.map eqv.toRingHom⟩,
    fun ⟨z₁, z₂, z₃, hz⟩ ↦ ⟨eqv.symm z₁, eqv.symm z₂, eqv.symm z₃,
      by simpa [hsymm] using hz.map eqv.symm.toRingHom⟩⟩

/-- **Local-condition bridge at finite places of `ℚ`**: at any `v : HeightOneSpectrum (𝓞 ℚ)`
corresponding to the prime `p = Rat.HeightOneSpectrum.natGenerator v`, `splitCubicPair` over `ℚ`
satisfies the local condition at `v.adicCompletion ℚ` if and only if `SplitCubicHomogSol` has a
solution in `ℚ_[p]`. -/
theorem mem_localCondition_adicCompletion_iff_padic
    (e₁ e₂ e₃ : ℚ) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    {b₁ b₂ : ℚ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (v : HeightOneSpectrum (𝓞 ℚ)) {p : ℕ} [Fact p.Prime]
    (hv : Rat.HeightOneSpectrum.natGenerator v = p) :
    splitCubicPair e₁ e₂ e₃ (by simp) h₁₂ h₁₃ h₂₃ hb₁ hb₂ ∈
        @Affine.localCondition ℚ _ (splitCubic e₁ e₂ e₃).toAffine (v.adicCompletion ℚ) _ _
          (isElliptic_splitCubic_of_ne (by simp) h₁₂ h₁₃ h₂₃) _ ↔
      ∃ z₁ z₂ z₃ : ℚ_[p], SplitCubicHomogSol (e₁ : ℚ_[p]) e₂ e₃ b₁ b₂ z₁ z₂ z₃ := by
  subst hv
  exact mem_localCondition_iff_of_ringEquiv
    (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv
    (fun q ↦ (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).commutes q) e₁ e₂ e₃ h₁₂ h₁₃
    h₂₃ hb₁ hb₂ (exists_splitCubicHomogSol_one_padic (Rat.HeightOneSpectrum.natGenerator v) _ _ _)

/-- **Local-condition bridge at the infinite place of `ℚ`**: `splitCubicPair` over `ℚ`
satisfies the local condition at any infinite place `w : InfinitePlace ℚ` if and only if
`SplitCubicHomogSol` has a solution in `ℝ`. -/
theorem mem_localCondition_infinitePlace_iff_real
    (e₁ e₂ e₃ : ℚ) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    {b₁ b₂ : ℚ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (w : InfinitePlace ℚ) :
    splitCubicPair e₁ e₂ e₃ (by simp) h₁₂ h₁₃ h₂₃ hb₁ hb₂ ∈
        @Affine.localCondition ℚ _ (splitCubic e₁ e₂ e₃).toAffine w.Completion _ _
          (isElliptic_splitCubic_of_ne (by simp) h₁₂ h₁₃ h₂₃) _ ↔
      ∃ z₁ z₂ z₃ : ℝ, SplitCubicHomogSol (e₁ : ℝ) e₂ e₃ b₁ b₂ z₁ z₂ z₃ :=
  mem_localCondition_iff_of_ringEquiv (InfinitePlace.Completion.ringEquivRealOfIsReal
    (Subsingleton.elim w Rat.infinitePlace ▸ Rat.isReal_infinitePlace)) (fun _ ↦ by simp)
    e₁ e₂ e₃ h₁₂ h₁₃ h₂₃ hb₁ hb₂ (exists_splitCubicHomogSol_one_real (e₁ : ℝ) e₂ e₃)

/-- Over `ℝ`, if `e₃ < e₁ < e₂`, solvability of `SplitCubicHomogSol` forces `b₁` and `b₂` to have
the same sign. -/
theorem sign_eq_of_splitCubicHomogSol_real {e₁ e₂ e₃ b₁ b₂ z₁ z₂ z₃ : ℝ}
    (he₁₂ : e₁ < e₂) (he₃₁ : e₃ < e₁) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hsol : SplitCubicHomogSol e₁ e₂ e₃ b₁ b₂ z₁ z₂ z₃) :
    (0 < b₁ ∧ 0 < b₂) ∨ (b₁ < 0 ∧ b₂ < 0) := by
  rcases lt_or_gt_of_ne hb₁ with hb₁n | hb₁p <;> rcases lt_or_gt_of_ne hb₂ with hb₂n | hb₂p
  · exact Or.inr ⟨hb₁n, hb₂n⟩
  · exfalso; have : b₁ * z₁ ^ 2 - b₂ * z₂ ^ 2 ≤ 0 := by nlinarith [sq_nonneg z₁, sq_nonneg z₂]
    linarith [hsol.1]
  · exfalso; have : 0 ≤ -(b₁ * b₂) * z₃ ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg z₃)
    have : 0 ≤ b₁ * z₁ ^ 2 := mul_nonneg hb₁p.le (sq_nonneg z₁); linarith [hsol.2]
  · exact Or.inl ⟨hb₁p, hb₂p⟩

end HomogSpace

/-! ### Global bad-prime support, good primes, and `2`-torsion over `ℚ` -/

section GlobalSplitCubic

private theorem valuation_intCast_ne_one_iff_dvd (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    v.valuation ℚ (n : ℚ) ≠ 1 ↔ (Rat.HeightOneSpectrum.natGenerator v : ℤ) ∣ n := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ), v.valuation_of_algebraMap (K := ℚ), ne_eq,
    IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff, not_not,
    Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator v, Ideal.mem_span_singleton,
    ← map_dvd_iff Rat.ringOfIntegersEquiv]
  simp

/-- **Bad-prime support of `splitCubic` over `ℚ`**: every height-one prime `v` in
`(splitCubic (e₁ : ℚ) e₂ e₃).toAffine.badPrimes (𝓞 ℚ)` has rational prime dividing `2` or one of
the root differences `e₁ - e₂`, `e₂ - e₃`, `e₃ - e₁`. -/
theorem splitCubic_badPrimes_dvd {e₁ e₂ e₃ : ℤ} (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v ∈ (splitCubic (e₁ : ℚ) e₂ e₃).toAffine.badPrimes (𝓞 ℚ)) :
    let p := Rat.HeightOneSpectrum.natGenerator v
    p = 2 ∨ (p : ℤ) ∣ e₁ - e₂ ∨ (p : ℤ) ∣ e₂ - e₃ ∨ (p : ℤ) ∣ e₃ - e₁ := by
  let W := (splitCubic (e₁ : ℚ) e₂ e₃).toAffine
  have ha_le (z : ℤ) : v.valuation ℚ (z : ℚ) ≤ 1 := by
    rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ), v.valuation_of_algebraMap (K := ℚ)]
    exact v.intValuation_le_one _
  have h2nat (h : Rat.HeightOneSpectrum.natGenerator v ∣ 2) :
      Rat.HeightOneSpectrum.natGenerator v = 2 :=
    ((Nat.dvd_prime Nat.prime_two).mp h).resolve_left
      (Rat.HeightOneSpectrum.prime_natGenerator v).ne_one
  rw [Affine.mem_badPrimes_iff] at hv
  rcases hv with h2 | hΔ | ha2 | ha4 | ha6
  · exact Or.inl (h2nat (by
      exact_mod_cast (valuation_intCast_ne_one_iff_dvd v 2).mp (by simpa using h2)))
  · have hΔeq : W.Δ = ((16 * ((e₁ - e₂) * (e₂ - e₃) * (e₃ - e₁)) ^ 2 : ℤ) : ℚ) := by
      change (splitCubic (e₁ : ℚ) e₂ e₃).Δ = _; rw [splitCubic_Δ]; push_cast; ring
    rw [hΔeq, valuation_intCast_ne_one_iff_dvd] at hΔ
    have hpInt := Nat.prime_iff_prime_int.mp (Rat.HeightOneSpectrum.prime_natGenerator v)
    rcases hpInt.dvd_or_dvd hΔ with h16 | hsq
    · exact Or.inl (h2nat ((Rat.HeightOneSpectrum.prime_natGenerator v).dvd_of_dvd_pow
        (by exact_mod_cast h16 : Rat.HeightOneSpectrum.natGenerator v ∣ 2 ^ 4)))
    · rcases hpInt.dvd_or_dvd (hpInt.dvd_of_dvd_pow hsq) with h123 | h31
      · exact (hpInt.dvd_or_dvd h123).elim (fun h ↦ Or.inr (Or.inl h))
          (fun h ↦ Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr h31))
  · exact absurd ha2 (not_lt.mpr
      ((show W.a₂ = ((-(e₁ + e₂ + e₃) : ℤ) : ℚ) by simp [W, splitCubic_a₂]) ▸ ha_le _))
  · exact absurd ha4 (not_lt.mpr
      ((show W.a₄ = ((e₁ * e₂ + e₂ * e₃ + e₃ * e₁ : ℤ) : ℚ) by simp [W, splitCubic_a₄]) ▸ ha_le _))
  · exact absurd ha6 (not_lt.mpr
      ((show W.a₆ = ((-(e₁ * e₂ * e₃) : ℤ) : ℚ) by simp [W, splitCubic_a₆]) ▸ ha_le _))

private lemma splitCubic_factor_eq (e₁ e₂ e₃ : ℚ)
    (p : (splitCubic e₁ e₂ e₃).toAffine.f.Factors) :
    (p : ℚ[X]) = X - C e₁ ∨ (p : ℚ[X]) = X - C e₂ ∨ (p : ℚ[X]) = X - C e₃ := by
  have hdvd : (p : ℚ[X]) ∣ (X - C e₁) * (X - C e₂) * (X - C e₃) := by
    rw [← splitCubic_f_eq]; exact p.dvd
  have hlin (e : ℚ) (h : (p : ℚ[X]) ∣ X - C e) : (p : ℚ[X]) = X - C e :=
    eq_of_monic_of_associated p.monic (monic_X_sub_C e)
      (p.irreducible.associated_of_dvd (irreducible_X_sub_C e) h)
  rcases p.irreducible.prime.dvd_or_dvd hdvd with h12 | h3
  · exact (p.irreducible.prime.dvd_or_dvd h12).elim (fun h ↦ Or.inl (hlin e₁ h))
      (fun h ↦ Or.inr (Or.inl (hlin e₂ h)))
  · exact Or.inr (Or.inr (hlin e₃ h3))

/-- Over `ℚ`, `splitCubic (e₁ : ℚ) e₂ e₃` is elliptic whenever the integer roots `e₁, e₂, e₃` are
pairwise distinct. -/
theorem isElliptic_splitCubic_intCast (e₁ e₂ e₃ : ℤ)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    (splitCubic (e₁ : ℚ) e₂ e₃).toAffine.IsElliptic :=
  isElliptic_splitCubic_of_ne (by simp)
    (Int.cast_injective.ne h₁₂) (Int.cast_injective.ne h₁₃) (Int.cast_injective.ne h₂₃)

private noncomputable def splitCubicPairUnit {K : Type*} [Field K] (e₁ e₂ e₃ : K)
    (hchar : ringChar K ≠ 2) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    {b₁ b₂ : K} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) : (splitCubic e₁ e₂ e₃).toAffine.Aˣ :=
  Units.map (splitCubicEquivProd₃ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃).symm.toMonoidHom
    ⟨(b₁, b₂, b₁ * b₂), (b₁⁻¹, b₂⁻¹, (b₁ * b₂)⁻¹),
      Prod.ext (mul_inv_cancel₀ hb₁) (Prod.ext (mul_inv_cancel₀ hb₂)
        (mul_inv_cancel₀ (mul_ne_zero hb₁ hb₂))),
      Prod.ext (inv_mul_cancel₀ hb₁) (Prod.ext (inv_mul_cancel₀ hb₂)
        (inv_mul_cancel₀ (mul_ne_zero hb₁ hb₂)))⟩

private lemma mk_splitCubicPairUnit {K : Type*} [Field K] (e₁ e₂ e₃ : K)
    (hchar : ringChar K ≠ 2) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    {b₁ b₂ : K} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    (QuotientGroup.mk (splitCubicPairUnit e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ hb₁ hb₂) :
      (splitCubic e₁ e₂ e₃).toAffine.M) =
      splitCubicPair e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ hb₁ hb₂ := by
  have heval : splitCubicEquivProd₃ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃
      (splitCubicPairUnit e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ hb₁ hb₂ : _) = (b₁, b₂, b₁ * b₂) :=
    RingEquiv.apply_symm_apply _ _
  apply (splitCubicMEquiv e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃).injective
  rw [splitCubicMEquiv_mk e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ _ hb₁ hb₂ (mul_ne_zero hb₁ hb₂) heval,
    splitCubicMEquiv_splitCubicPair]

/-- On an integer split cubic `splitCubic (e₁ : ℚ) e₂ e₃`, if every prime dividing `b₁` or `b₂`
belongs to `S_primes`, then `splitCubicPair ... b₁ b₂` belongs to `W.selmerGroupA (𝓞 ℚ) S`. -/
theorem mem_selmerGroupA_splitCubic_of_prime_dvd (e₁ e₂ e₃ : ℤ)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    {b₁ b₂ : ℤ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (S_primes : Set ℕ)
    (hb₁S : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ b₁ → p ∈ S_primes)
    (hb₂S : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ b₂ → p ∈ S_primes) :
    splitCubicPair (e₁ : ℚ) e₂ e₃ (by simp)
        (Int.cast_injective.ne h₁₂) (Int.cast_injective.ne h₁₃) (Int.cast_injective.ne h₂₃)
        (Int.cast_ne_zero.mpr hb₁) (Int.cast_ne_zero.mpr hb₂) ∈
      @Affine.selmerGroupA ℚ _ (splitCubic (e₁ : ℚ) e₂ e₃).toAffine
        (isElliptic_splitCubic_intCast e₁ e₂ e₃ h₁₂ h₁₃ h₂₃)
        _ (𝓞 ℚ) _ _ _ _ {v | Rat.HeightOneSpectrum.natGenerator v ∈ S_primes} := by
  let _ := isElliptic_splitCubic_intCast e₁ e₂ e₃ h₁₂ h₁₃ h₂₃
  let W := (splitCubic (e₁ : ℚ) e₂ e₃).toAffine
  let S : Set (HeightOneSpectrum (𝓞 ℚ)) := {v | Rat.HeightOneSpectrum.natGenerator v ∈ S_primes}
  let u₀ := splitCubicPairUnit (e₁ : ℚ) e₂ e₃ (by simp)
    (Int.cast_injective.ne h₁₂) (Int.cast_injective.ne h₁₃) (Int.cast_injective.ne h₂₃)
    (Int.cast_ne_zero.mpr hb₁) (Int.cast_ne_zero.mpr hb₂)
  rw [← mk_splitCubicPairUnit (e₁ : ℚ) e₂ e₃ (by simp)
    (Int.cast_injective.ne h₁₂) (Int.cast_injective.ne h₁₃) (Int.cast_injective.ne h₂₃)]
  refine (W.mem_selmerGroupA_iff (𝓞 ℚ) S _).mpr fun p ↦ ?_
  rw [AdjoinRoot.modPowEquivPiFactors_mk, W.mem_selmerGroupFactor_unit_iff (𝓞 ℚ) S p]
  intro w hw; rw [HeightOneSpectrum.mem_primesAbove_iff] at hw
  have heval : splitCubicEquivProd₃ (e₁ : ℚ) e₂ e₃ (by simp)
      (Int.cast_injective.ne h₁₂) (Int.cast_injective.ne h₁₃) (Int.cast_injective.ne h₂₃)
      (u₀ : W.A) = ((b₁ : ℚ), (b₂ : ℚ), (b₁ : ℚ) * (b₂ : ℚ)) := RingEquiv.apply_symm_apply _ _
  obtain ⟨P, hP⟩ := AdjoinRoot.mk_surjective (u₀ : W.A)
  rw [← hP, splitCubicEquivProd₃_mk] at heval
  have eval_eq (e c : ℚ) (hpe : P.eval e = c) (hpq : (p : ℚ[X]) = X - C e) :
      AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p (u₀ : W.A) =
        algebraMap ℚ (AdjoinRoot (p : ℚ[X])) c := by
    rw [← hP, AdjoinRoot.projFactor_mk,
      show algebraMap ℚ (AdjoinRoot (p : ℚ[X])) c = AdjoinRoot.mk (p : ℚ[X]) (C c) from rfl,
      ← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero, hpq, ← hpe]
    exact Polynomial.X_sub_C_dvd_sub_C_eval
  obtain ⟨z, hzmem, hproj⟩ : ∃ z : ℤ, (z = b₁ ∨ z = b₂ ∨ z = b₁ * b₂) ∧
      AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p (u₀ : W.A) =
        algebraMap ℚ (AdjoinRoot (p : ℚ[X])) (z : ℚ) := by
    rcases splitCubic_factor_eq (e₁ : ℚ) e₂ e₃ p with h1 | h2 | h3
    · exact ⟨b₁, Or.inl rfl, eval_eq e₁ b₁ (congrArg Prod.fst heval) h1⟩
    · exact ⟨b₂, Or.inr (Or.inl rfl), eval_eq e₂ b₂ (congrArg (fun t ↦ t.2.1) heval) h2⟩
    · exact ⟨b₁ * b₂, Or.inr (Or.inr rfl), eval_eq e₃ _
        (by simpa only [Int.cast_mul] using congrArg (fun t ↦ t.2.2) heval) h3⟩
  let v := HeightOneSpectrum.under (𝓞 ℚ) w
  have hq := Rat.HeightOneSpectrum.prime_natGenerator v
  have hndvd : ¬ (Rat.HeightOneSpectrum.natGenerator v : ℤ) ∣ z := by
    rcases hzmem with rfl | rfl | rfl
    · exact fun h ↦ hw (hb₁S _ hq h)
    · exact fun h ↦ hw (hb₂S _ hq h)
    · exact fun h ↦ ((Nat.prime_iff_prime_int.mp hq).dvd_or_dvd h).elim
        (fun h1 ↦ hw (hb₁S _ hq h1)) (fun h2 ↦ hw (hb₂S _ hq h2))
  have hw1 : w.valuation (AdjoinRoot (p : ℚ[X]))
      (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p (u₀ : W.A)) = 1 :=
    hproj ▸ W.valuation_algebraMap_eq_one (𝓞 ℚ) p
      (not_not.mp ((valuation_intCast_ne_one_iff_dvd v z).not.mpr hndvd))
  rw [(HeightOneSpectrum.valuationOfNeZero_eq_one_iff _ _).mpr hw1, toAdd_one]
  exact dvd_zero 2

/-- **Good-prime local condition on `splitCubic` over `ℚ`**: if the rational prime `p` of `v`
is odd and divides none of the root differences `e₁ - e₂`, `e₂ - e₃`, `e₃ - e₁`, `b₁`, `b₂`, then
`splitCubicPair ... b₁ b₂` satisfies the local condition at `v.adicCompletion ℚ`. -/
theorem mem_localCondition_adicCompletion_of_not_dvd (e₁ e₂ e₃ : ℤ)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    {b₁ b₂ : ℤ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (v : HeightOneSpectrum (𝓞 ℚ))
    (hp2 : Rat.HeightOneSpectrum.natGenerator v ≠ 2)
    (hp12 : ¬ (Rat.HeightOneSpectrum.natGenerator v : ℤ) ∣ e₁ - e₂)
    (hp23 : ¬ (Rat.HeightOneSpectrum.natGenerator v : ℤ) ∣ e₂ - e₃)
    (hp31 : ¬ (Rat.HeightOneSpectrum.natGenerator v : ℤ) ∣ e₃ - e₁)
    (hpb₁ : ¬ (Rat.HeightOneSpectrum.natGenerator v : ℤ) ∣ b₁)
    (hpb₂ : ¬ (Rat.HeightOneSpectrum.natGenerator v : ℤ) ∣ b₂) :
    splitCubicPair (e₁ : ℚ) e₂ e₃ (by simp)
        (Int.cast_injective.ne h₁₂) (Int.cast_injective.ne h₁₃) (Int.cast_injective.ne h₂₃)
        (Int.cast_ne_zero.mpr hb₁) (Int.cast_ne_zero.mpr hb₂) ∈
      @Affine.localCondition ℚ _ (splitCubic (e₁ : ℚ) e₂ e₃).toAffine (v.adicCompletion ℚ) _ _
        (isElliptic_splitCubic_intCast e₁ e₂ e₃ h₁₂ h₁₃ h₂₃) _ := by
  let _ := isElliptic_splitCubic_intCast e₁ e₂ e₃ h₁₂ h₁₃ h₂₃
  let W := (splitCubic (e₁ : ℚ) e₂ e₃).toAffine
  let S_primes : Set ℕ := {q : ℕ | q.Prime ∧ ((q : ℤ) ∣ b₁ ∨ (q : ℤ) ∣ b₂)}
  have hvS : v ∉ {w | Rat.HeightOneSpectrum.natGenerator w ∈ S_primes} :=
    fun h ↦ h.2.elim hpb₁ hpb₂
  have hvBad : v ∉ W.badPrimes (𝓞 ℚ) := fun hbad ↦ by
    rcases splitCubic_badPrimes_dvd v hbad with h | h | h | h
    · exact hp2 h
    · exact hp12 h
    · exact hp23 h
    · exact hp31 h
  exact W.mem_localCondition_of_selmerGroupA_of_notMem_badPrimes hvS hvBad
    (mem_selmerGroupA_splitCubic_of_prime_dvd e₁ e₂ e₃ h₁₂ h₁₃ h₂₃ hb₁ hb₂ S_primes
      (fun q hq h ↦ ⟨hq, Or.inl h⟩) (fun q hq h ↦ ⟨hq, Or.inr h⟩))
    (normM_splitCubicPair _ _ _ _ _ _ _ _ _)

private lemma padic_norm_intCast_eq_one {p : ℕ} [Fact p.Prime] {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    ‖(a : ℚ_[p])‖ = 1 :=
  (PadicInt.norm_def (z := (a : ℤ_[p]))).symm.trans
    (PadicInt.isUnit_iff.mp (PadicInt.isUnit_intCast_iff.mpr ha))

private lemma padic_norm_intCast_eq_inv {p : ℕ} [Fact p.Prime] {a : ℤ}
    (ha : (p : ℤ) ∣ a) (hasf : Squarefree a) : ‖(a : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
  obtain ⟨k, rfl⟩ := ha
  have hk : ¬ (p : ℤ) ∣ k := fun ⟨m, hm⟩ ↦
    (Nat.prime_iff_prime_int.mp Fact.out).not_isUnit (hasf p ⟨m, by rw [hm]; ring⟩)
  push_cast; rw [norm_mul, Padic.norm_p, padic_norm_intCast_eq_one hk, mul_one]

private lemma padic_norm_odd_mul_sq {p : ℕ} [hp : Fact p.Prime] {c : ℚ_[p]}
    (hc : ‖c‖ = (p : ℝ)⁻¹) (z : ℚ_[p]) :
    c * z ^ 2 = 0 ∨ ∃ e : ℤ, ‖c * z ^ 2‖ = (p : ℝ) ^ (2 * e - 1) := by
  rcases eq_or_ne z 0 with rfl | hz; · exact Or.inl (by simp)
  refine Or.inr ⟨-z.valuation, ?_⟩
  rw [norm_mul, norm_pow, hc, Padic.norm_eq_zpow_neg_valuation hz, ← zpow_neg_one,
    ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
  congr 1; push_cast; ring

private lemma padic_norm_even_mul_sq {p : ℕ} [hp : Fact p.Prime] {c : ℚ_[p]}
    (hc : ‖c‖ = 1 ∨ ‖c‖ = (p : ℝ) ^ (-(2 : ℤ))) (z : ℚ_[p]) :
    c * z ^ 2 = 0 ∨ ∃ e : ℤ, ‖c * z ^ 2‖ = (p : ℝ) ^ (2 * e) := by
  rcases eq_or_ne z 0 with rfl | hz; · exact Or.inl (by simp)
  rcases hc with h1 | h2
  · refine Or.inr ⟨-z.valuation, ?_⟩
    rw [norm_mul, norm_pow, h1, one_mul, Padic.norm_eq_zpow_neg_valuation hz, ← zpow_natCast,
      ← zpow_mul]; congr 1; push_cast; ring
  · refine Or.inr ⟨-z.valuation - 1, ?_⟩
    rw [norm_mul, norm_pow, h2, Padic.norm_eq_zpow_neg_valuation hz, ← zpow_natCast,
      ← zpow_mul, ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]; congr 1; push_cast; ring

private lemma padic_norm_sq_parity {p : ℕ} [hp : Fact p.Prime] {u v c : ℚ_[p]}
    (hu : u = 0 ∨ ∃ e : ℤ, ‖u‖ = (p : ℝ) ^ (2 * e - 1))
    (hv : v = 0 ∨ ∃ e : ℤ, ‖v‖ = (p : ℝ) ^ (2 * e))
    (hc : ‖c‖ = 1) (h : u - v = c ∨ v - u = c) : ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 := by
  have huv : ‖u - v‖ = 1 := h.elim (fun h1 ↦ h1 ▸ hc) (fun h2 ↦ by rw [← norm_neg, neg_sub, h2, hc])
  rcases eq_or_ne u 0 with rfl | hu0; · exact ⟨by simp, by simpa using huv.le⟩
  rcases eq_or_ne v 0 with rfl | hv0; · exact ⟨by simpa using huv.le, by simp⟩
  obtain ⟨e₁, he₁⟩ := hu.resolve_left hu0; obtain ⟨e₂, he₂⟩ := hv.resolve_left hv0
  have hne : ‖u‖ ≠ ‖-v‖ := by
    rw [norm_neg, he₁, he₂]; intro heq
    have := (zpow_right_strictMono₀ (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p)).injective heq
    omega
  have hmax : max ‖u‖ ‖v‖ = 1 := by
    simpa only [norm_neg] using (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne).symm.trans
      (by simpa [sub_eq_add_neg] using huv)
  exact ⟨(le_max_left _ _).trans_eq hmax, (le_max_right _ _).trans_eq hmax⟩

private lemma padic_norm_le_one_of_odd_mul_sq {p : ℕ} [hp : Fact p.Prime] {a : ℚ_[p]}
    (ha : ‖a‖ = (p : ℝ)⁻¹) {z : ℚ_[p]} (hle : ‖a * z ^ 2‖ ≤ 1) : ‖z‖ ≤ 1 := by
  rcases eq_or_ne z 0 with rfl | hz0; · simp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  rw [norm_mul, norm_pow, ha, Padic.norm_eq_zpow_neg_valuation hz0,
    ← zpow_neg_one, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by positivity),
    ← zpow_zero (p : ℝ), (zpow_right_strictMono₀ hp1).le_iff_le] at hle
  rw [Padic.norm_eq_zpow_neg_valuation hz0, ← zpow_zero (p : ℝ),
    (zpow_right_strictMono₀ hp1).le_iff_le]; omega

private lemma padic_norm_le_one_of_sq_sub {p : ℕ} [Fact p.Prime] {a b c : ℚ_[p]}
    (ha : ‖a‖ = (p : ℝ)⁻¹) (hb : ‖b‖ = 1 ∨ ‖b‖ = (p : ℝ) ^ (-(2 : ℤ)))
    (hc : ‖c‖ = 1) {z w : ℚ_[p]}
    (h : a * z ^ 2 - b * w ^ 2 = c ∨ b * w ^ 2 - a * z ^ 2 = c) : ‖z‖ ≤ 1 :=
  padic_norm_le_one_of_odd_mul_sq ha
    (padic_norm_sq_parity (padic_norm_odd_mul_sq ha z) (padic_norm_even_mul_sq hb w) hc h).1

private lemma padic_norm_sub_mul_sq_lt_one {p : ℕ} [hp : Fact p.Prime] {a b u v c : ℚ_[p]}
    (ha : ‖a‖ ≤ (p : ℝ)⁻¹) (hb : ‖b‖ ≤ (p : ℝ)⁻¹) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hc : ‖c‖ = 1) (heq : a * u ^ 2 - b * v ^ 2 = c) : False := by
  have hlt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hterm {t w : ℚ_[p]} (ht : ‖t‖ ≤ (p : ℝ)⁻¹) (hw : ‖w‖ ≤ 1) : ‖t * w ^ 2‖ ≤ (p : ℝ)⁻¹ := by
    rw [norm_mul, norm_pow]
    calc ‖t‖ * ‖w‖ ^ 2 ≤ (p : ℝ)⁻¹ * 1 ^ 2 :=
          mul_le_mul ht (pow_le_pow_left₀ (norm_nonneg _) hw 2) (by positivity) (by positivity)
      _ = (p : ℝ)⁻¹ := by ring
  have hmax : ‖a * u ^ 2 - b * v ^ 2‖ ≤ max ‖a * u ^ 2‖ ‖b * v ^ 2‖ := by
    rw [sub_eq_add_neg]; simpa only [norm_neg] using
      IsUltrametricDist.norm_add_le_max (a * u ^ 2) (-(b * v ^ 2))
  linarith [hc ▸ heq ▸ hmax.trans (max_le (hterm ha hu) (hterm hb hv))]

/-- **Bad-prime support of Selmer coordinates**: if `splitCubicPair ... b₁ b₂` with squarefree
integers `b₁, b₂` belongs to `selmerGroup₂ (𝓞 ℚ) Loc`, every prime dividing `b₁` or `b₂` either
equals `2` or divides one of `e₁ - e₂`, `e₂ - e₃`, `e₃ - e₁`. -/
theorem dvd_of_mem_selmerGroup₂_splitCubic {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)]
    (e₁ e₂ e₃ : ℤ) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    {b₁ b₂ : ℤ} (hb₁ : Squarefree b₁) (hb₂ : Squarefree b₂)
    (hm : splitCubicPair (e₁ : ℚ) e₂ e₃ (by simp)
        (Int.cast_injective.ne h₁₂) (Int.cast_injective.ne h₁₃) (Int.cast_injective.ne h₂₃)
        (Int.cast_ne_zero.mpr hb₁.ne_zero) (Int.cast_ne_zero.mpr hb₂.ne_zero) ∈
      @Affine.selmerGroup₂ ℚ _ (splitCubic (e₁ : ℚ) e₂ e₃).toAffine
        (isElliptic_splitCubic_intCast e₁ e₂ e₃ h₁₂ h₁₃ h₂₃)
        _ (𝓞 ℚ) _ _ _ _ _ Loc _ _)
    {p : ℕ} (hp : p.Prime) (hdvd : (p : ℤ) ∣ b₁ ∨ (p : ℤ) ∣ b₂) :
    p = 2 ∨ (p : ℤ) ∣ e₁ - e₂ ∨ (p : ℤ) ∣ e₂ - e₃ ∨ (p : ℤ) ∣ e₃ - e₁ := by
  by_contra hnot; push Not at hnot; rcases hnot with ⟨_, hp12, hp23, hp31⟩
  let _ := isElliptic_splitCubic_intCast e₁ e₂ e₃ h₁₂ h₁₃ h₂₃
  let W := (splitCubic (e₁ : ℚ) e₂ e₃).toAffine
  have : Fact p.Prime := ⟨hp⟩
  let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩
  have hv_gen : Rat.HeightOneSpectrum.natGenerator v = p :=
    congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p, hp⟩)
  have hvLoc := ((W.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).2.1 v
  rw [mem_localCondition_adicCompletion_iff_padic (e₁ : ℚ) e₂ e₃
    (Int.cast_injective.ne h₁₂) (Int.cast_injective.ne h₁₃) (Int.cast_injective.ne h₂₃)
    (Int.cast_ne_zero.mpr hb₁.ne_zero) (Int.cast_ne_zero.mpr hb₂.ne_zero) v hv_gen] at hvLoc
  obtain ⟨z₁, z₂, z₃, h1, h2⟩ := hvLoc; push_cast at h1 h2
  have h1' : (b₁ : ℚ_[p]) * z₁ ^ 2 - (b₂ : ℚ_[p]) * z₂ ^ 2 = ((e₂ - e₁ : ℤ) : ℚ_[p]) := by
    push_cast; exact h1
  have h2' : (b₁ : ℚ_[p]) * z₁ ^ 2 - ((b₁ : ℚ_[p]) * b₂) * z₃ ^ 2 = ((e₃ - e₁ : ℤ) : ℚ_[p]) := by
    push_cast; exact h2
  have h3 : ((b₁ : ℚ_[p]) * b₂) * z₃ ^ 2 - (b₂ : ℚ_[p]) * z₂ ^ 2 = ((e₂ - e₃ : ℤ) : ℚ_[p]) := by
    push_cast; linear_combination h1 - h2
  have hc₁ : ‖((e₂ - e₁ : ℤ) : ℚ_[p])‖ = 1 :=
    padic_norm_intCast_eq_one fun h ↦ hp12 (by simpa only [dvd_sub_comm] using h)
  have hc₂ : ‖((e₃ - e₁ : ℤ) : ℚ_[p])‖ = 1 := padic_norm_intCast_eq_one hp31
  have hc₃ : ‖((e₂ - e₃ : ℤ) : ℚ_[p])‖ = 1 := padic_norm_intCast_eq_one hp23
  by_cases hpb₁ : (p : ℤ) ∣ b₁
  · have hb₁n := padic_norm_intCast_eq_inv hpb₁ hb₁
    by_cases hpb₂ : (p : ℤ) ∣ b₂
    · have hb₂n := padic_norm_intCast_eq_inv hpb₂ hb₂
      have hpn2 : ‖(b₁ : ℚ_[p]) * b₂‖ = (p : ℝ) ^ (-(2 : ℤ)) := by
        rw [norm_mul, hb₁n, hb₂n, ← zpow_neg_one, ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.ne_zero)]
        norm_num
      exact padic_norm_sub_mul_sq_lt_one hb₁n.le hb₂n.le
        (padic_norm_le_one_of_sq_sub hb₁n (Or.inr hpn2) hc₂ (Or.inl h2'))
        (padic_norm_le_one_of_sq_sub hb₂n (Or.inr hpn2) hc₃ (Or.inr h3)) hc₁ h1'
    · have hb₂n := padic_norm_intCast_eq_one hpb₂
      have hprodn : ‖(b₁ : ℚ_[p]) * b₂‖ = (p : ℝ)⁻¹ := by rw [norm_mul, hb₁n, hb₂n, mul_one]
      exact padic_norm_sub_mul_sq_lt_one hb₁n.le hprodn.le
        (padic_norm_le_one_of_sq_sub hb₁n (Or.inl hb₂n) hc₁ (Or.inl h1'))
        (padic_norm_le_one_of_sq_sub hprodn (Or.inl hb₂n) hc₃ (Or.inl h3)) hc₂ h2'
  · have hb₁n := padic_norm_intCast_eq_one hpb₁
    have hb₂n := padic_norm_intCast_eq_inv (hdvd.resolve_left hpb₁) hb₂
    have hprodn : ‖(b₁ : ℚ_[p]) * b₂‖ = (p : ℝ)⁻¹ := by rw [norm_mul, hb₁n, hb₂n, one_mul]
    exact padic_norm_sub_mul_sq_lt_one hprodn.le hb₂n.le
      (padic_norm_le_one_of_sq_sub hprodn (Or.inl hb₁n) hc₂ (Or.inr h2'))
      (padic_norm_le_one_of_sq_sub hb₂n (Or.inl hb₁n) hc₁ (Or.inr h1')) hc₃ h3

/-- Every class in `ker(normM)` over `ℚ` is represented by `splitCubicPair` with squarefree
integers `(b₁, b₂)`. -/
theorem exists_squarefree_pair_of_mem_ker_normM (e₁ e₂ e₃ : ℚ) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃)
    (h₂₃ : e₂ ≠ e₃) {m : (splitCubic e₁ e₂ e₃).toAffine.M}
    (hm : (splitCubic e₁ e₂ e₃).toAffine.normM m = 1) :
    ∃ (b₁ b₂ : ℤ) (hb₁ : Squarefree b₁) (hb₂ : Squarefree b₂),
      m = splitCubicPair e₁ e₂ e₃ (by simp) h₁₂ h₁₃ h₂₃
        (Int.cast_ne_zero.mpr hb₁.ne_zero) (Int.cast_ne_zero.mpr hb₂.ne_zero) := by
  obtain ⟨u₁, hu₁⟩ := QuotientGroup.mk_surjective
    (splitCubicKerNormMEquiv e₁ e₂ e₃ (by simp) h₁₂ h₁₃ h₂₃ ⟨m, hm⟩).1
  obtain ⟨u₂, hu₂⟩ := QuotientGroup.mk_surjective
    (splitCubicKerNormMEquiv e₁ e₂ e₃ (by simp) h₁₂ h₁₃ h₂₃ ⟨m, hm⟩).2
  set b₁ : ℤ := Rat.squarefreePart (u₁ : ℚ)
  have hb₁ : Squarefree b₁ := Rat.squarefree_squarefreePart u₁.ne_zero
  obtain ⟨c₁, _, hq₁⟩ := Rat.exists_eq_squarefreePart_mul_sq u₁.ne_zero
  set b₂ : ℤ := Rat.squarefreePart (u₂ : ℚ)
  have hb₂ : Squarefree b₂ := Rat.squarefree_squarefreePart u₂.ne_zero
  obtain ⟨c₂, _, hq₂⟩ := Rat.exists_eq_squarefreePart_mul_sq u₂.ne_zero
  have hcl (u : ℚˣ) {b : ℤ} {c : ℚ} (hb : Squarefree b) (hq : (u : ℚ) = b * c ^ 2) :
      (QuotientGroup.mk u : ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) =
        QuotientGroup.mk (Units.mk0 (b : ℚ) (Int.cast_ne_zero.mpr hb.ne_zero)) := by
    rw [show u = Units.mk0 (u : ℚ) u.ne_zero from Units.ext rfl, sqClass_mk_eq_iff]
    exact ⟨b * c, by rw [hq]; ring⟩
  exact ⟨b₁, b₂, hb₁, hb₂, (eq_splitCubicPair_iff e₁ e₂ e₃ (by simp) h₁₂ h₁₃ h₂₃ _ _).mpr
    ⟨hm, by simpa [hcl u₁ hb₁ hq₁] using hu₁.symm, by simpa [hcl u₂ hb₂ hq₂] using hu₂.symm⟩⟩

end GlobalSplitCubic

/-! ### Image of torsion points and concrete witnesses -/

section TorsionImage

private lemma exists_two_torsion_map_eq_of_isOfFinAddOrder {A M : Type*}
    [AddCommGroup A] [CommGroup M] (hM2 : ∀ x : M, x * x = 1) (φ : Multiplicative A →* M)
    (hno4 : ∀ R : A, 2 • R = 0 → R ≠ 0 → ¬ ∃ Q : A, R = 2 • Q)
    {P : A} (hP : IsOfFinAddOrder P) : ∃ R : A, 2 • R = 0 ∧ φ (.ofAdd P) = φ (.ofAdd R) := by
  have hord : 0 < addOrderOf P := hP.addOrderOf_pos
  have h4 : ¬ 4 ∣ addOrderOf P := by
    rintro ⟨n, hn⟩
    refine hno4 ((2 * n) • P)
      (by rw [← mul_nsmul, show 2 * n * 2 = addOrderOf P by omega, addOrderOf_nsmul_eq_zero])
      (fun h0 ↦ by have := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h0); omega)
      ⟨n • P, by rw [← mul_nsmul, mul_comm n 2]⟩
  by_cases h2 : 2 ∣ addOrderOf P
  · obtain ⟨m, hm⟩ := h2; obtain ⟨k, hk⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    refine ⟨m • P, by rw [← mul_nsmul, mul_comm m 2, ← hm, addOrderOf_nsmul_eq_zero], ?_⟩
    rw [ofAdd_nsmul, map_pow, hk, pow_add, pow_one, pow_mul, sq, hM2, one_pow, one_mul]
  · obtain ⟨k, hk⟩ : ∃ k, addOrderOf P = 2 * k + 1 := ⟨addOrderOf P / 2, by omega⟩
    have h1 : φ (.ofAdd ((addOrderOf P) • P)) = 1 := by
      rw [addOrderOf_nsmul_eq_zero, ofAdd_zero, map_one]
    rw [ofAdd_nsmul, map_pow, hk, pow_add, pow_one, pow_mul, sq, hM2, one_pow, one_mul] at h1
    exact ⟨0, by simp, by simp [h1]⟩

/-- Over a field `K` (`ringChar K ≠ 2`) with pairwise distinct `e₁, e₂, e₃`, if none of
`(e₁, 0), (e₂, 0), (e₃, 0)` maps to `1` under `μ` (equivalently none lies in `2 • W(K)`), then
the image of `W(K)_tors` under `μ` equals `Subgroup.closure {W.μX e₁, W.μX e₂}`. -/
theorem map_torsion_splitCubic_eq {K : Type*} [Field K] [DecidableEq K]
    (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (hμ₁ : @Affine.μX K _ (splitCubic e₁ e₂ e₃).toAffine _
      (isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃) e₁ ≠ 1)
    (hμ₂ : @Affine.μX K _ (splitCubic e₁ e₂ e₃).toAffine _
      (isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃) e₂ ≠ 1)
    (hμ₃ : @Affine.μX K _ (splitCubic e₁ e₂ e₃).toAffine _
      (isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃) e₃ ≠ 1) :
    (AddCommGroup.torsion (splitCubic e₁ e₂ e₃).toAffine.Point).toSubgroup.map
        (@Affine.μ K _ (splitCubic e₁ e₂ e₃).toAffine _ _
          (isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃)) =
      Subgroup.closure
        {@Affine.μX K _ (splitCubic e₁ e₂ e₃).toAffine _
          (isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃) e₁,
         @Affine.μX K _ (splitCubic e₁ e₂ e₃).toAffine _
          (isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃) e₂} := by
  let _ : (splitCubic e₁ e₂ e₃).toAffine.IsElliptic :=
    isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃
  let W := (splitCubic e₁ e₂ e₃).toAffine
  have h2tor : ∀ P : W.Point, 2 • P = 0 →
      P = 0 ∨ ∃ x : K, (x = e₁ ∨ x = e₂ ∨ x = e₃) ∧
        ∃ h : W.Nonsingular x 0, P = .some x 0 h := by
    rintro (_ | ⟨x, y, h⟩) hP; · exact Or.inl rfl
    right
    obtain rfl : y = 0 :=
      (Affine.Point.two_nsmul_some_eq_zero_iff (Ring.two_ne_zero hchar) h).mp hP
    have hf : (x - e₁) * (x - e₂) * (x - e₃) = 0 :=
      ((splitCubic_equation_iff e₁ e₂ e₃ x 0).mp h.1).symm.trans (by ring)
    rcases mul_eq_zero.mp hf with h12 | h3
    · exact (mul_eq_zero.mp h12).elim (fun h1 ↦ ⟨x, Or.inl (sub_eq_zero.mp h1), h, rfl⟩)
        (fun h2 ↦ ⟨x, Or.inr (Or.inl (sub_eq_zero.mp h2)), h, rfl⟩)
    · exact ⟨x, Or.inr (Or.inr (sub_eq_zero.mp h3)), h, rfl⟩
  have hno4 : ∀ R : W.Point, 2 • R = 0 → R ≠ 0 → ¬ ∃ Q : W.Point, R = 2 • Q := by
    intro R hR hRne ⟨Q, hQ⟩
    rcases h2tor R hR with rfl | ⟨x, hx, hns, rfl⟩; · exact hRne rfl
    have hμR : W.μX x = 1 := by
      rw [← Affine.μ₀_some (W := W) (y := 0) hns, hQ, Affine.μ₀_two_nsmul]
    rcases hx with rfl | rfl | rfl <;> exact absurd hμR ‹_›
  apply le_antisymm
  · rintro m ⟨P', hP', rfl⟩
    obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P'
    obtain ⟨R, hR2, hReq⟩ := exists_two_torsion_map_eq_of_isOfFinAddOrder
      Affine.M.mul_self W.μ hno4 ((AddCommGroup.mem_torsion P).mp hP')
    rw [hReq]; rcases h2tor R hR2 with rfl | ⟨x, hx, hns, rfl⟩; · simp
    rw [Affine.μ_apply, Affine.μ₀_some]
    rcases hx with hx1 | hx2 | hx3
    · rw [hx1]; exact Subgroup.subset_closure (by simp)
    · rw [hx2]; exact Subgroup.subset_closure (by simp)
    · rw [hx3, ← μX_root₁_mul_μX_root₂ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃]
      exact Subgroup.mul_mem _
        (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  · rw [Subgroup.closure_le]
    rintro m (rfl | rfl)
    · refine ⟨.ofAdd (.some e₁ 0 ((nonsingular_splitCubic_iff hchar h₁₂ h₁₃ h₂₃ e₁ 0).mpr
        (by ring))), isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, two_pos, by
          rw [two_nsmul]; exact Affine.Point.add_self_of_Y_eq (by simp)⟩, by simp⟩
    · refine ⟨.ofAdd (.some e₂ 0 ((nonsingular_splitCubic_iff hchar h₁₂ h₁₃ h₂₃ e₂ 0).mpr
        (by ring))), isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, two_pos, by
          rw [two_nsmul]; exact Affine.Point.add_self_of_Y_eq (by simp)⟩, by simp⟩

/-- **Exact cardinality of the `2`-torsion descent image**: under the hypotheses of
`map_torsion_splitCubic_eq`, `Nat.card ((AddCommGroup.torsion W.Point).toSubgroup.map μ) = 4`. -/
theorem card_map_torsion_splitCubic {K : Type*} [Field K] [DecidableEq K]
    (e₁ e₂ e₃ : K) (hchar : ringChar K ≠ 2) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (hμ₁ : @Affine.μX K _ (splitCubic e₁ e₂ e₃).toAffine _
      (isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃) e₁ ≠ 1)
    (hμ₂ : @Affine.μX K _ (splitCubic e₁ e₂ e₃).toAffine _
      (isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃) e₂ ≠ 1)
    (hμ₃ : @Affine.μX K _ (splitCubic e₁ e₂ e₃).toAffine _
      (isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃) e₃ ≠ 1) :
    Nat.card ((AddCommGroup.torsion (splitCubic e₁ e₂ e₃).toAffine.Point).toSubgroup.map
      (@Affine.μ K _ (splitCubic e₁ e₂ e₃).toAffine _ _
        (isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃))) = 4 := by
  let _ : (splitCubic e₁ e₂ e₃).toAffine.IsElliptic :=
    isElliptic_splitCubic_of_ne hchar h₁₂ h₁₃ h₂₃
  let W := (splitCubic e₁ e₂ e₃).toAffine
  rw [map_torsion_splitCubic_eq e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃ hμ₁ hμ₂ hμ₃]
  have hmul := μX_root₁_mul_μX_root₂ e₁ e₂ e₃ hchar h₁₂ h₁₃ h₂₃
  have h13 : W.μX e₁ * W.μX e₃ = W.μX e₂ := by
    rw [← hmul, ← mul_assoc, Affine.M.mul_self, one_mul]
  have h23 : W.μX e₂ * W.μX e₃ = W.μX e₁ := by
    rw [← hmul, mul_comm (W.μX e₁), ← mul_assoc, Affine.M.mul_self, one_mul]
  let S : Subgroup W.M :=
    { carrier := {1, W.μX e₁, W.μX e₂, W.μX e₃}, one_mem' := by simp
      mul_mem' := fun ha hb ↦ by
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
          simp [hmul, h13, h23, mul_comm (W.μX e₂), mul_comm (W.μX e₃)]
      inv_mem' := fun {a} ha ↦ by simpa [Affine.M.inv_eq_self] using ha }
  have hsub : Subgroup.closure {W.μX e₁, W.μX e₂} = S := by
    refine le_antisymm ((Subgroup.closure_le S).mpr (by rintro x (rfl | rfl) <;> simp [S])) ?_
    rintro x (rfl | rfl | rfl | rfl); · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
    · rw [← hmul]
      exact Subgroup.mul_mem _
        (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  rw [hsub]
  change Nat.card ({1, W.μX e₁, W.μX e₂, W.μX e₃} : Set W.M) = 4
  rw [Nat.card_coe_set_eq]
  have hn12 : W.μX e₁ ≠ W.μX e₂ := fun h ↦ by
    rw [h, Affine.M.mul_self] at hmul; exact hμ₃ hmul.symm
  have hn13 : W.μX e₁ ≠ W.μX e₃ := fun h ↦
    hμ₂ (mul_left_cancel (a := W.μX e₁) (by rw [mul_one, hmul, ← h]))
  have hn23 : W.μX e₂ ≠ W.μX e₃ := fun h ↦
    hμ₁ (mul_left_cancel (a := W.μX e₂) (by rw [mul_one, mul_comm, hmul, ← h]))
  rw [Set.ncard_insert_of_notMem (by simp [hμ₁.symm, hμ₂.symm, hμ₃.symm]),
    Set.ncard_insert_of_notMem (by simp [hn12, hn13]),
    Set.ncard_insert_of_notMem (by simp [hn23]), Set.ncard_singleton]

end TorsionImage

/-! ### Concrete split-cubic Selmer witnesses over `ℚ` -/

section ConcreteWitnesses

private lemma zmod3_neg_sq_ne_one (x : ZMod 3) : -x ^ 2 ≠ 1 := by revert x; decide

/-- Positive witness: on `splitCubic (0 : ℚ) 1 (-9)` (`y² = x(x - 1)(x + 9)`), the pair
`(1, 5)` lies in `selmerGroup₂` via the rational point `(9/4, 27/8)` (`z = (3/2, 1/2, 3/2)`). -/
theorem splitCubic_zero_one_neg_nine_one_five_mem_selmerGroup₂ :
    splitCubicPair (0 : ℚ) 1 (-9) (by simp) (by norm_num) (by norm_num) (by norm_num)
        (b₁ := 1) (b₂ := 5) one_ne_zero (by norm_num) ∈
      @Affine.selmerGroup₂ ℚ _ (splitCubic (0 : ℚ) 1 (-9)).toAffine
        (isElliptic_splitCubic_of_ne (by simp) (by norm_num) (by norm_num) (by norm_num))
        _ (𝓞 ℚ) _ _ _ _ _ (fun w : InfinitePlace ℚ ↦ w.Completion) _ _ := by
  let _ : (splitCubic (0 : ℚ) 1 (-9)).toAffine.IsElliptic :=
    isElliptic_splitCubic_of_ne (by simp) (by norm_num) (by norm_num) (by norm_num)
  have hsol : SplitCubicHomogSol (0 : ℚ) 1 (-9) 1 5 (3 / 2) (1 / 2) (3 / 2) := by
    constructor <;> norm_num
  exact (splitCubic (0 : ℚ) 1 (-9)).toAffine.range_μ_le_selmerGroup₂ (𝓞 ℚ)
    (fun w : InfinitePlace ℚ ↦ w.Completion)
    (@splitCubicPair_mem_range_μ_of_homogSol ℚ _ (Classical.decEq ℚ) 0 1 (-9) (by simp)
      (by norm_num) (by norm_num) (by norm_num) 1 5 one_ne_zero (by norm_num) _ _ _ hsol)

/-- Negative witness: on `splitCubic (0 : ℚ) 1 (-9)`, the pair `(3, 1)` does not belong to
`selmerGroup₂` because `3 * z₁² - z₂² = 1` has no solution in `ℚ_[3]`. -/
theorem splitCubic_zero_one_neg_nine_three_one_notMem_selmerGroup₂ :
    splitCubicPair (0 : ℚ) 1 (-9) (by simp) (by norm_num) (by norm_num) (by norm_num)
        (b₁ := 3) (b₂ := 1) (by norm_num) one_ne_zero ∉
      @Affine.selmerGroup₂ ℚ _ (splitCubic (0 : ℚ) 1 (-9)).toAffine
        (isElliptic_splitCubic_of_ne (by simp) (by norm_num) (by norm_num) (by norm_num))
        _ (𝓞 ℚ) _ _ _ _ _ (fun w : InfinitePlace ℚ ↦ w.Completion) _ _ := by
  intro hm
  let _ : (splitCubic (0 : ℚ) 1 (-9)).toAffine.IsElliptic :=
    isElliptic_splitCubic_of_ne (by simp) (by norm_num) (by norm_num) (by norm_num)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm ⟨3, Nat.prime_three⟩
  have hv_gen : Rat.HeightOneSpectrum.natGenerator v = 3 :=
    congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨3, Nat.prime_three⟩)
  have hvLoc := (((splitCubic (0 : ℚ) 1 (-9)).toAffine.mem_selmerGroup₂_iff (𝓞 ℚ)
    (fun w : InfinitePlace ℚ ↦ w.Completion)).mp hm).2.1 v
  rw [mem_localCondition_adicCompletion_iff_padic (0 : ℚ) 1 (-9)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_ne_zero v hv_gen] at hvLoc
  obtain ⟨z₁, z₂, -, h1, -⟩ := hvLoc
  have h1' : (3 : ℚ_[3]) * z₁ ^ 2 - (1 : ℚ_[3]) * z₂ ^ 2 = 1 := by simpa using h1
  have h3n : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 3)
  have hle := padic_norm_sq_parity (padic_norm_odd_mul_sq h3n z₁)
    (padic_norm_even_mul_sq (Or.inl (norm_one (α := ℚ_[3]))) z₂)
    (norm_one (α := ℚ_[3])) (Or.inl h1')
  have hz₁le : ‖z₁‖ ≤ 1 := padic_norm_le_one_of_odd_mul_sq h3n hle.1
  have hz₂le : ‖z₂‖ ≤ 1 := by
    nlinarith [norm_nonneg z₂, show ‖z₂‖ ^ 2 ≤ 1 by simpa [norm_pow] using hle.2]
  have hZ : (3 : ℤ_[3]) * Padic.lift z₁ hz₁le ^ 2 - Padic.lift z₂ hz₂le ^ 2 = 1 :=
    PadicInt.ext (by change (3 : ℚ_[3]) * z₁ ^ 2 - z₂ ^ 2 = 1; linear_combination h1')
  have h3z : PadicInt.toZMod (3 : ℤ_[3]) = 0 := by
    rw [show (3 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) by norm_num, map_natCast, ZMod.natCast_self]
  exact zmod3_neg_sq_ne_one _
    (by simpa [map_sub, map_mul, map_pow, map_one, h3z] using congrArg PadicInt.toZMod hZ)

end ConcreteWitnesses

end WeierstrassCurve
