module

public import PaperLib.NumberTheory.ModularForms.HilbertNewform

import PaperLib.NumberTheory.GaloisDeformation.EllipticTorsionFrobenius
import PaperLib.NumberTheory.GaloisDeformation.PotentialGoodInertia
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.DivisionField
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AdicCompletion
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Classification
import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.SplitMultiplicative
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Curve
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.JInvariant
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Reduction
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Torsion.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Torsion.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.GoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Inertia
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Unramified
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.NumberTheory.LocalField.NormedField
import TauCeti.NumberTheory.LocalField.RootsOfUnity.Unramified
import TauCeti.NumberTheory.LocalField.Unramified.Existence
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.NumberTheory.RamificationInertia.Unramified

/-!
# Tame Inertia and Minkowski Descent for Semistable Elliptic Curves

Two foundational results for a nontrivial proper `Gal(ℚ̄/ℚ)`-invariant `p`-torsion subgroup `H`
of a semistable elliptic curve `E / ℚ`, proved under standard Lean axioms:

1. Tame local inertia triviality on `H` and `E[p] / H` at semistable primes `v ∤ p`.
2. Global Minkowski descent: trivial inertia on `H` (or `E[p] / H`) at all finite primes implies
   trivial global `Gal(ℚ̄/ℚ)`-action on `H` (respectively `E[p] / H`).

## Main results

- `PaperLib.NumberTheory.tame_inertia_trivial_on_galoisInvariant_subgroup`
- `PaperLib.NumberTheory.global_trivial_on_sub_or_quot_of_forall_inertia_trivial`

## References

- J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*,
  Invent. Math. 15 (1972), 259–331. DOI: `10.1007/bf01405086`.
- J.-P. Serre and J. Tate, *Good reduction of abelian varieties*, Ann. of Math. (2) 88 (1968),
  no. 3, 492–517. DOI: `10.2307/1970722`.
- J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, Springer
  (1994). DOI: `10.1007/978-1-4612-0851-8`.
- J. Neukirch, *Algebraic Number Theory*, Springer (1999). DOI: `10.1007/978-3-662-03983-0`.
-/

public section

open scoped NumberField
open IsDedekindDomain (HeightOneSpectrum)
open WeierstrassCurve TauCeti

universe u

namespace PaperLib.NumberTheory

/-! ### Section 1: `ZMod p` linear algebra and unipotent operator helpers -/

private def addSubgroupToZModSubmodule {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] (H : AddSubgroup V) : Submodule (ZMod p) V where
  carrier := H; add_mem' := H.add_mem; zero_mem' := H.zero_mem
  smul_mem' c x hx := by
    have : c • x = c.val • x := by
      conv_lhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
    rw [this]; exact H.nsmul_mem hx c.val

private lemma finrank_addSubgroupToZModSubmodule_eq_one {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] (hdim : Module.finrank (ZMod p) V = 2)
    {H : AddSubgroup V} (hH_bot : H ≠ ⊥) (hH_top : H ≠ ⊤) :
    Module.finrank (ZMod p) (addSubgroupToZModSubmodule (p := p) H) = 1 := by
  have _ : FiniteDimensional (ZMod p) V := Module.finite_of_finrank_pos (by omega)
  let S := addSubgroupToZModSubmodule (p := p) H
  have hS_bot : S ≠ ⊥ := fun h ↦ hH_bot (by
    ext x; simpa [S, addSubgroupToZModSubmodule] using SetLike.ext_iff.mp h x)
  have hS_top : S ≠ ⊤ := fun h ↦ hH_top (by
    ext x; simpa [S, addSubgroupToZModSubmodule] using SetLike.ext_iff.mp h x)
  have hpos : 0 < Module.finrank (ZMod p) S := by
    by_contra h0; exact hS_bot (Submodule.finrank_eq_zero.mp (by omega))
  have hlt := Submodule.finrank_lt hS_top; change Module.finrank (ZMod p) S = 1; omega

private lemma exists_basis_vec_of_finrank_eq_one {k W : Type*} [Field k] [AddCommGroup W]
    [Module k W] (hdim : Module.finrank k W = 1) :
    ∃ v₀ : W, v₀ ≠ 0 ∧ ∀ x : W, ∃ c : k, c • v₀ = x := by
  have _ : FiniteDimensional k W := Module.finite_of_finrank_pos (by omega)
  obtain ⟨v₀, hv₀⟩ : ∃ v : W, v ≠ 0 := by
    by_contra h; push Not at h
    have _ : Subsingleton W := ⟨fun a b ↦ by rw [h a, h b]⟩
    have := Module.finrank_zero_of_subsingleton (R := k) (M := W); omega
  have hspan : Submodule.span k {v₀} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv₀, hdim])
  exact ⟨v₀, hv₀, fun x ↦ Submodule.mem_span_singleton.mp (by rw [hspan]; trivial)⟩

private lemma end_eq_id_of_finrank_eq_one_of_sub_id_sq_eq_zero {k W : Type*} [Field k]
    [AddCommGroup W] [Module k W] (hdim : Module.finrank k W = 1) (f : Module.End k W)
    (hsq : (f - 1) ^ 2 = 0) (w : W) : f w = w := by
  obtain ⟨v₀, hv₀_ne, hmem⟩ := exists_basis_vec_of_finrank_eq_one hdim
  obtain ⟨c, hc⟩ := hmem (f v₀)
  have hsub1 : (f - 1) v₀ = (c - 1) • v₀ := by
    rw [LinearMap.sub_apply, one_apply_eq_self, hc.symm, sub_smul, one_smul]
  have h0 : (((f - 1) ^ 2 : Module.End k W)) v₀ = 0 := by rw [hsq]; rfl
  rw [sq, mul_apply_eq_comp, hsub1, map_smul, hsub1, smul_smul, ← sq, smul_eq_zero] at h0
  have hfv₀ : f v₀ = v₀ := by
    rw [hc.symm, sub_eq_zero.mp (sq_eq_zero_iff.mp (h0.resolve_right hv₀_ne)), one_smul]
  obtain ⟨a, rfl⟩ := hmem w; rw [map_smul, hfv₀]

private lemma unipotent_sq_eq_zero_sub_and_quot {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] (hdim : Module.finrank (ZMod p) V = 2)
    {H : AddSubgroup V} (hH_bot : H ≠ ⊥) (hH_top : H ≠ ⊤)
    (T : Module.End (ZMod p) V) (hinv : ∀ x ∈ H, T x ∈ H) (hsq : (T - 1) ^ 2 = 0) :
    (∀ x ∈ H, T x = x) ∧ (∀ x : V, T x - x ∈ H) := by
  have _ : FiniteDimensional (ZMod p) V := Module.finite_of_finrank_pos (by omega)
  let S := addSubgroupToZModSubmodule (p := p) H
  have hS_dim : Module.finrank (ZMod p) S = 1 :=
    finrank_addSubgroupToZModSubmodule_eq_one hdim hH_bot hH_top
  have hQ_dim : Module.finrank (ZMod p) (V ⧸ S) = 1 := by
    have := Submodule.finrank_quotient_add_finrank S; omega
  have hstep : ∀ x : V, T (T x - x) - (T x - x) = 0 := fun x ↦ by
    have h0 : (((T - 1) ^ 2 : Module.End (ZMod p) V)) x = 0 := by rw [hsq]; rfl
    simpa [sq, mul_apply_eq_comp, LinearMap.sub_apply] using h0
  refine ⟨fun x hx ↦ congrArg Subtype.val
      (end_eq_id_of_finrank_eq_one_of_sub_id_sq_eq_zero hS_dim (T.restrict hinv)
        (by ext ⟨y, hy⟩; exact hstep y) ⟨x, hx⟩),
    fun x ↦ (Submodule.Quotient.eq S).mp ((Submodule.mapQ_apply S S T x).symm.trans <|
      end_eq_id_of_finrank_eq_one_of_sub_id_sq_eq_zero hQ_dim (S.mapQ S T hinv)
        (by ext y; change S.mkQ (T (T y - y) - (T y - y)) = 0; rw [hstep y, map_zero]) (S.mkQ x))⟩

private lemma sub_id_sq_eq_zero_of_intertwine {p : ℕ} [Fact p.Prime] {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module (ZMod p) V₁] [AddCommGroup V₂] [Module (ZMod p) V₂]
    (f : V₁ →+ V₂) (hf : Function.Injective f) (T₁ : Module.End (ZMod p) V₁)
    (T₂ : Module.End (ZMod p) V₂) (hint : ∀ x, f (T₁ x) = T₂ (f x))
    (hsq : (T₂ - 1) ^ 2 = 0) : (T₁ - 1) ^ 2 = 0 := by
  refine LinearMap.ext fun P ↦ hf ?_; rw [LinearMap.zero_apply, map_zero]
  have h0 : (((T₂ - 1) ^ 2 : Module.End (ZMod p) V₂)) (f P) = 0 := by rw [hsq]; rfl
  have hcalc : f ((((T₁ - 1) ^ 2 : Module.End (ZMod p) V₁)) P) =
      (((T₂ - 1) ^ 2 : Module.End (ZMod p) V₂)) (f P) := by
    simp only [sq, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, map_sub, hint]
  rw [hcalc, h0]

private def liftTorsionMap {A B : Type*} [AddCommGroup A] [AddCommGroup B] {p : ℕ}
    (f : A →+ B) : AddSubgroup.torsionBy A (p : ℤ) →+ AddSubgroup.torsionBy B (p : ℤ) where
  toFun P := ⟨f P.1, AddSubgroup.torsionBy.nsmul_iff.mpr (by
    rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.2, map_zero])⟩
  map_zero' := Subtype.ext (map_zero f); map_add' P Q := Subtype.ext (map_add f P.1 Q.1)

private lemma liftTorsionMap_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B] {p : ℕ}
    {f : A →+ B} (hf : Function.Injective f) : Function.Injective (liftTorsionMap (p := p) f) :=
  fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h))

/-! ### Section 2: Tame local inertia triviality at semistable primes -/

private def pointCast {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : Affine F} (h : W₁ = W₂) : W₁.Point ≃+ W₂.Point := h ▸ AddEquiv.refl _

private lemma map_pointCast_eq {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K]
    {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) (f : K →ₐ[F] K)
    (P : (W₁.baseChange K).toAffine.Point) :
    Affine.Point.map (W' := W₂.toAffine) f
      (pointCast (congrArg (fun E : WeierstrassCurve F ↦ (E.baseChange K).toAffine) h) P) =
    pointCast (congrArg (fun E : WeierstrassCurve F ↦ (E.baseChange K).toAffine) h)
      (Affine.Point.map (W' := W₁.toAffine) f P) := by subst h; rfl

private lemma nodePolynomial_disc_identity {A : Type*} [CommRing A] (W : WeierstrassCurve A) :
    W.a₁ ^ 2 * W.c₄ - 4 * W.nodePolynomial.coeff 0 = -W.c₆ := by
  rw [WeierstrassCurve.nodePolynomial_coeff_zero]; simp only [c₄, c₆, b₂, b₄, b₆]; ring

private lemma quadratic_elem_eq_trace_norm {L M : Type*} [Field L] [Field M] [Algebra L M]
    [Algebra.IsQuadraticExtension L M] {θ : M} (hθ : θ ∉ Set.range (algebraMap L M)) :
    θ ^ 2 - algebraMap L M (Algebra.trace L M θ) * θ + algebraMap L M (Algebra.norm L θ) = 0 := by
  have hfin := Algebra.IsQuadraticExtension.finrank_eq_two L M
  let b := quadraticExtensionBasis L M hθ hfin
  have hb0 := quadraticExtensionBasis_zero L M hθ hfin
  have hb1 := quadraticExtensionBasis_one L M hθ hfin
  have hθ2 : θ ^ 2 = algebraMap L M (b.repr (θ ^ 2) 0) + algebraMap L M (b.repr (θ ^ 2) 1) * θ := by
    have hsum := (b.sum_repr (θ ^ 2)).symm
    rw [Fin.sum_univ_two, hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one] at hsum; exact hsum
  have hA00 : Algebra.leftMulMatrix b θ 0 0 = 0 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb0, mul_one, ← hb1, b.repr_self,
      Finsupp.single_eq_of_ne (by decide)]
  have hA10 : Algebra.leftMulMatrix b θ 1 0 = 1 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb0, mul_one, ← hb1, b.repr_self, Finsupp.single_eq_same]
  have hA01 : Algebra.leftMulMatrix b θ 0 1 = b.repr (θ ^ 2) 0 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb1, ← sq]
  have hA11 : Algebra.leftMulMatrix b θ 1 1 = b.repr (θ ^ 2) 1 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb1, ← sq]
  rw [Algebra.trace_eq_matrix_trace b, Matrix.trace_fin_two, hA00, hA11, zero_add,
    Algebra.norm_eq_matrix_det b, Matrix.det_fin_two, hA00, hA11, hA01, hA10]
  simp only [zero_mul, mul_one, zero_sub, map_neg]; linear_combination hθ2

private lemma isUnit_integralModel_c₆_of_hasMultiplicativeReduction {R : Type*} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] {L : Type*} [Field L] [Algebra R L]
    [IsFractionRing R L] {W : WeierstrassCurve L} [W.IsIntegral R]
    (hmult : W.HasMultiplicativeReduction R) : IsUnit (W.integralModel R).c₆ := by
  have hred : (IsLocalRing.residue R) (W.integralModel R).c₆ ≠ 0 := by
    have h := hmult.reduction_c₆_ne_zero R; rwa [reduction, map_c₆] at h
  exact IsLocalRing.notMem_maximalIdeal.mp fun hm ↦ hred ((Ideal.Quotient.eq_zero_iff_mem).mpr hm)

private lemma c₄_c₆_ne_zero_of_hasMultiplicativeReduction {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {L : Type*} [Field L] [Algebra R L] [IsFractionRing R L]
    {W : WeierstrassCurve L} (hmult : W.HasMultiplicativeReduction R) : W.c₄ ≠ 0 ∧ W.c₆ ≠ 0 := by
  have _ : W.IsIntegral R := by simpa [one_smul] using hmult.toIsMinimal.val_Δ_maximal.1
  have hu₄ :=
    ((hasMultiplicativeReduction_iff_not_isUnit_integralModel_Δ_and_isUnit_c₄ R W).mp hmult).2
  have hu₆ := isUnit_integralModel_c₆_of_hasMultiplicativeReduction hmult
  have hmap := baseChange_integralModel_eq R W
  refine ⟨?_, ?_⟩
  · have : algebraMap R L (W.integralModel R).c₄ = W.c₄ := by
      rw [← map_c₄]; exact congrArg c₄ hmap
    rw [← this]; exact (hu₄.map (algebraMap R L)).ne_zero
  · have : algebraMap R L (W.integralModel R).c₆ = W.c₆ := by
      rw [← map_c₆]; exact congrArg c₆ hmap
    rw [← this]; exact (hu₆.map (algebraMap R L)).ne_zero

private lemma isSquare_neg_c₆_div_c₄_of_hasSplitMultiplicativeReduction
    {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] (W : WeierstrassCurve L)
    (hsplit : W.HasSplitMultiplicativeReduction (↥(ValuativeRel.valuation L).integer)) :
    IsSquare (-W.c₆ / W.c₄) := by
  let O_L := ↥(ValuativeRel.valuation L).integer
  have _ : HenselianLocalRing O_L := henselianLocalRing_integer L
  have hmult := hsplit.toHasMultiplicativeReduction
  have _ : W.IsIntegral O_L := by simpa [one_smul] using hmult.toIsMinimal.val_Δ_maximal.1
  let W_int := W.integralModel O_L
  have hc₄_unit : IsUnit W_int.c₄ :=
    ((hasMultiplicativeReduction_iff_not_isUnit_integralModel_Δ_and_isUnit_c₄ O_L W).mp hmult).2
  have hc₆_unit := isUnit_integralModel_c₆_of_hasMultiplicativeReduction hmult
  let c₄_inv : O_L := ↑(hc₄_unit.unit⁻¹)
  have hc₄_mul_inv : W_int.c₄ * c₄_inv = 1 := hc₄_unit.mul_val_inv
  let n_int : O_L := W_int.nodePolynomial.coeff 0 * c₄_inv
  let P : Polynomial O_L :=
    Polynomial.X ^ 2 + Polynomial.C W_int.a₁ * Polynomial.X + Polynomial.C n_int
  have hdeg_lin : (Polynomial.C W_int.a₁ * Polynomial.X + Polynomial.C n_int).degree <
      (Polynomial.X ^ 2 : Polynomial O_L).degree := by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt
      (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by norm_num))
      (lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)))
  have hP_monic : P.Monic := by
    simpa [P, add_assoc] using (Polynomial.monic_X_pow (R := O_L) 2).add_of_left hdeg_lin
  have hP_res_deg : (P.map (IsLocalRing.residue O_L)).natDegree = 2 := by
    rw [hP_monic.natDegree_map]
    have hdeg : P.degree = (Polynomial.X ^ 2 : Polynomial O_L).degree := by
      simpa [P, add_assoc] using Polynomial.degree_add_eq_left_of_degree_lt hdeg_lin
    rw [Polynomial.degree_X_pow] at hdeg; exact Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have hCP : Polynomial.C W_int.c₄ * P = W_int.nodePolynomial := by
    rw [nodePolynomial_def]
    have hcn : W_int.c₄ * n_int =
        -(54 * W_int.b₆ - 3 * W_int.b₂ * W_int.b₄ + W_int.a₂ * W_int.c₄) := by
      dsimp only [n_int]; rw [WeierstrassCurve.nodePolynomial_coeff_zero]
      linear_combination
        -(54 * W_int.b₆ - 3 * W_int.b₂ * W_int.b₄ + W_int.a₂ * W_int.c₄) * hc₄_mul_inv
    dsimp only [P]; rw [mul_add, mul_add, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul, hcn,
      mul_comm W_int.c₄ W_int.a₁, map_neg, ← sub_eq_add_neg]
  have hP_splits_res : (P.map (IsLocalRing.residue O_L)).Splits := by
    have hnode_splits := (hmult.splits_nodePolynomial_reduction_iff O_L).mpr hsplit
    have hmap_node : W_int.nodePolynomial.map (IsLocalRing.residue O_L) =
        (W.reduction O_L).nodePolynomial := by
      simp only [nodePolynomial_def, reduction, W_int, Polynomial.map_sub, Polynomial.map_add,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_ofNat, map_a₁, map_a₂, map_b₂, map_b₄, map_b₆, map_c₄, map_mul, map_sub,
        map_add, map_ofNat]
    rw [← hmap_node, ← hCP, Polynomial.map_mul, Polynomial.map_C] at hnode_splits
    have hc₄_res_ne : (IsLocalRing.residue O_L) W_int.c₄ ≠ 0 :=
      fun h0 ↦ (IsLocalRing.notMem_maximalIdeal.mpr hc₄_unit) (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    exact Polynomial.Splits.of_dvd hnode_splits (fun h0 ↦ by
      have hdeg := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_zero, Polynomial.natDegree_C_mul hc₄_res_ne, hP_res_deg] at hdeg
      omega)
      (dvd_mul_left _ _)
  obtain ⟨r, hr⟩ := hP_splits_res.exists_eval_eq_zero (by
    rw [Polynomial.degree_eq_natDegree (hP_monic.map _).ne_zero, hP_res_deg]; decide)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
  have hdisc_int : W_int.a₁ ^ 2 - 4 * n_int = -W_int.c₆ * c₄_inv := by
    calc W_int.a₁ ^ 2 - 4 * n_int
        = (W_int.a₁ ^ 2 * W_int.c₄ - 4 * W_int.nodePolynomial.coeff 0) * c₄_inv := by
            dsimp only [n_int]; linear_combination -W_int.a₁ ^ 2 * hc₄_mul_inv
      _ = -W_int.c₆ * c₄_inv := by rw [nodePolynomial_disc_identity]
  have hPa_mem : P.eval a ∈ IsLocalRing.maximalIdeal O_L := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]; change (IsLocalRing.residue O_L) (P.eval a) = 0
    rw [← Polynomial.eval_map_apply]; exact hr
  have hP'_eval : P.derivative.eval a = 2 * a + W_int.a₁ := by
    have hder : P.derivative = Polynomial.C (2 : O_L) * Polynomial.X + Polynomial.C W_int.a₁ := by
      simp [P, Polynomial.derivative_add, Polynomial.C_ofNat, one_add_one_eq_two]
    rw [hder]; simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hP'_unit : IsUnit (P.derivative.eval a) := by
    have hsq_unit : IsUnit ((P.derivative.eval a) ^ 2) := by
      rw [show (P.derivative.eval a) ^ 2 = 4 * P.eval a + (-W_int.c₆ * c₄_inv) by
        rw [hP'_eval, ← hdisc_int]; simp [P]; ring]
      have hu : IsUnit (-W_int.c₆ * c₄_inv) := hc₆_unit.neg.mul hc₄_unit.unit⁻¹.isUnit
      rw [← IsLocalRing.notMem_maximalIdeal] at hu ⊢
      exact fun hm ↦ hu ((Ideal.add_mem_iff_right _ (Ideal.mul_mem_left _ 4 hPa_mem)).mp hm)
    rw [sq] at hsq_unit; exact isUnit_of_mul_isUnit_left hsq_unit
  obtain ⟨α, hα_root, -⟩ := HenselianLocalRing.is_henselian P hP_monic a hPa_mem hP'_unit
  have hα_sq : (2 * α + W_int.a₁) ^ 2 = -W_int.c₆ * c₄_inv := by
    have h0 : α ^ 2 + W_int.a₁ * α + n_int = 0 := by simpa [P, Polynomial.IsRoot] using hα_root
    rw [← hdisc_int]; linear_combination 4 * h0
  refine ⟨algebraMap O_L L (2 * α + W_int.a₁), ?_⟩; rw [← sq, ← map_pow, hα_sq, map_mul, map_neg]
  have hmap_W := baseChange_integralModel_eq O_L W
  have hc₄_eq : algebraMap O_L L W_int.c₄ = W.c₄ := by rw [← map_c₄]; exact congrArg c₄ hmap_W
  have hc₆_eq : algebraMap O_L L W_int.c₆ = W.c₆ := by rw [← map_c₆]; exact congrArg c₆ hmap_W
  have hc₄_ne := (c₄_c₆_ne_zero_of_hasMultiplicativeReduction hmult).1
  have hc₄_inv_eq : algebraMap O_L L c₄_inv = W.c₄⁻¹ := mul_left_cancel₀ hc₄_ne (by
    rw [mul_inv_cancel₀ hc₄_ne, ← hc₄_eq, ← map_mul, hc₄_mul_inv, map_one])
  rw [hc₆_eq, hc₄_inv_eq, div_eq_mul_inv]

private lemma exists_smul_eq_of_hasSplitMultiplicativeReduction_of_j_eq
    {L : Type u} [Field L] [CharZero L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] (W₁ W₂ : WeierstrassCurve L) [W₁.IsElliptic] [W₂.IsElliptic]
    (h1 : W₁.HasSplitMultiplicativeReduction (↥(ValuativeRel.valuation L).integer))
    (h2 : W₂.HasSplitMultiplicativeReduction (↥(ValuativeRel.valuation L).integer))
    (hj : W₁.j = W₂.j) : ∃ VC : VariableChange L, VC • W₁ = W₂ := by
  let O_L := ↥(ValuativeRel.valuation L).integer
  have hnot_int := h2.toHasMultiplicativeReduction.not_isInteger_j O_L
  rcases exists_smul_eq_or_exists_smul_eq_quadraticTwist_of_j_eq
      W₂ (Ω := SeparableClosure L) (fun h ↦ hnot_int (h ▸ ⟨0, map_zero _⟩))
      (fun h ↦ hnot_int (h ▸ ⟨1728, map_ofNat _ 1728⟩)) W₁ hj with ⟨VC, hC⟩ | ⟨M, _, VC, hC⟩
  · exact ⟨VC, hC⟩
  · exfalso; obtain ⟨θ, hθ_not, htw⟩ := exists_quadraticTwist_eq M W₂
    set t : L := Algebra.trace L M θ; set n : L := Algebra.norm L θ
    have hC' : VC • W₁ = W₂.quadraticTwistOf t n := hC.trans htw
    obtain ⟨r₁, hr₁⟩ := isSquare_neg_c₆_div_c₄_of_hasSplitMultiplicativeReduction W₁ h1
    obtain ⟨r₂, hr₂⟩ := isSquare_neg_c₆_div_c₄_of_hasSplitMultiplicativeReduction W₂ h2
    have hc₄_1_ne := (c₄_c₆_ne_zero_of_hasMultiplicativeReduction h1.toHasMultiplicativeReduction).1
    obtain ⟨hc₄_2_ne, hc₆_2_ne⟩ :=
      c₄_c₆_ne_zero_of_hasMultiplicativeReduction h2.toHasMultiplicativeReduction
    have hd_ne : t ^ 2 - 4 * n ≠ 0 := fun hd0 ↦ by
      have hΔ : (W₂.quadraticTwistOf t n).Δ = 0 := by
        rw [Δ_quadraticTwistOf, hd0, zero_pow (by norm_num), zero_mul]
      rw [← hC', variableChange_Δ] at hΔ
      exact ((VC.u⁻¹.isUnit.pow 12).mul (inferInstance : W₁.IsElliptic).isUnit).ne_zero hΔ
    set u_inv : L := (↑(VC.u⁻¹) : L)
    have hratio : (t ^ 2 - 4 * n) * (-W₂.c₆ / W₂.c₄) = u_inv ^ 2 * (-W₁.c₆ / W₁.c₄) := by
      have hc4_eq : u_inv ^ 4 * W₁.c₄ = (t ^ 2 - 4 * n) ^ 2 * W₂.c₄ := by
        have h := congrArg c₄ hC'; rwa [variableChange_c₄, c₄_quadraticTwistOf] at h
      have hc6_eq : u_inv ^ 6 * W₁.c₆ = (t ^ 2 - 4 * n) ^ 3 * W₂.c₆ := by
        have h := congrArg c₆ hC'; rwa [variableChange_c₆, c₆_quadraticTwistOf] at h
      have h2' : (t ^ 2 - 4 * n) ^ 2 * u_inv ^ 4 *
          ((t ^ 2 - 4 * n) * W₂.c₆ * W₁.c₄ - u_inv ^ 2 * W₁.c₆ * W₂.c₄) = 0 := by
        linear_combination (t ^ 2 - 4 * n) ^ 3 * W₂.c₆ * hc4_eq -
          (t ^ 2 - 4 * n) ^ 2 * W₂.c₄ * hc6_eq
      have hdiff := (mul_eq_zero.mp h2').resolve_left
        (mul_ne_zero (pow_ne_zero 2 hd_ne) (pow_ne_zero 4 (Units.ne_zero VC.u⁻¹)))
      field_simp [hc₄_1_ne, hc₄_2_ne]; linear_combination -hdiff
    have hr₂_ne : r₂ ≠ 0 := fun h0 ↦
      (div_ne_zero (neg_ne_zero.mpr hc₆_2_ne) hc₄_2_ne) (by rw [h0, mul_zero] at hr₂; exact hr₂)
    let w : L := u_inv * r₁ * r₂⁻¹
    have hw_sq : t ^ 2 - 4 * n = w ^ 2 := mul_right_cancel₀ (mul_ne_zero hr₂_ne hr₂_ne) (by
      rw [show (t ^ 2 - 4 * n) * (r₂ * r₂) = u_inv ^ 2 * (r₁ * r₁) by
        rw [← hr₁, ← hr₂]; exact hratio]; dsimp [w]; field_simp [hr₂_ne])
    have hfactor : (2 * θ - algebraMap L M t - algebraMap L M w) *
        (2 * θ - algebraMap L M t + algebraMap L M w) = 0 := by
      have hsq_M := congrArg (algebraMap L M) hw_sq
      simp only [map_sub, map_pow, map_mul, map_ofNat] at hsq_M
      linear_combination 4 * quadratic_elem_eq_trace_norm hθ_not + hsq_M
    have h2M : (2 : M) ≠ 0 := by norm_num
    rcases mul_eq_zero.mp hfactor with h | h
    · exact hθ_not ⟨(t + w) / 2, mul_left_cancel₀ h2M (by
        rw [map_div₀, map_add, map_ofNat, mul_div_cancel₀ _ h2M]; linear_combination -h)⟩
    · exact hθ_not ⟨(t - w) / 2, mul_left_cancel₀ h2M (by
        rw [map_div₀, map_sub, map_ofNat, mul_div_cancel₀ _ h2M]; linear_combination -h)⟩

private lemma splits_map_of_natDegree_eq_two_finite_quadratic {k₁ k₂ : Type*}
    [Field k₁] [Finite k₁] [Field k₂] [Finite k₂] [Algebra k₁ k₂]
    (hdeg : Module.finrank k₁ k₂ = 2) {f : Polynomial k₁} (hf : f.natDegree = 2) :
    (f.map (algebraMap k₁ k₂)).Splits := by
  have _ : Fintype k₁ := Fintype.ofFinite k₁; have _ : Fintype k₂ := Fintype.ofFinite k₂
  have hf_ne : f ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hf; omega
  by_cases hroot : ∃ r : k₁, f.eval r = 0
  · obtain ⟨r, hr⟩ := hroot; obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    have hgn : g ≠ 0 := fun h0 ↦ hf_ne (by rw [hg, h0, mul_zero])
    have hg_deg : g.natDegree = 1 := by
      have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hgn
      rw [← hg, hf, Polynomial.natDegree_X_sub_C] at this; omega
    have hf_sp : f.Splits := by
      rw [hg]
      exact (Polynomial.Splits.X_sub_C r).mul (Polynomial.Splits.of_natDegree_le_one (by omega))
    exact hf_sp.map (algebraMap k₁ k₂)
  · push Not at hroot
    have hirr : Irreducible f := ⟨fun hu ↦ by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ by
      have ha_ne : a ≠ 0 := fun h0 ↦ hf_ne (by rw [hab, h0, zero_mul])
      have hb_ne : b ≠ 0 := fun h0 ↦ hf_ne (by rw [hab, h0, mul_zero])
      have hsum : a.natDegree + b.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, hf]
      by_cases ha0 : a.natDegree = 0
      · exact Or.inl (by rw [Polynomial.isUnit_iff_degree_eq_zero,
          Polynomial.degree_eq_natDegree ha_ne, ha0]; rfl)
      · by_cases hb0 : b.natDegree = 0
        · exact Or.inr (by rw [Polynomial.isUnit_iff_degree_eq_zero,
            Polynomial.degree_eq_natDegree hb_ne, hb0]; rfl)
        · obtain ⟨r, hr⟩ := (Polynomial.Splits.of_natDegree_le_one (f := a)
            (by omega)).exists_eval_eq_zero
            (by rw [Polynomial.degree_eq_natDegree ha_ne]; exact Nat.cast_ne_zero.mpr ha0)
          exact absurd (by rw [hab, Polynomial.eval_mul, hr, zero_mul]) (hroot r)⟩
    have _ : Fact (Irreducible f) := ⟨hirr⟩
    have hfinK' : Module.finrank k₁ (AdjoinRoot f) = 2 := by
      rw [PowerBasis.finrank (AdjoinRoot.powerBasis hf_ne), AdjoinRoot.powerBasis_dim, hf]
    have _ : FiniteDimensional k₁ (AdjoinRoot f) := Module.finite_of_finrank_pos (by omega)
    have _ : Finite (AdjoinRoot f) := Module.finite_of_finite k₁
    set q2 : ℕ := Nat.card k₁ ^ 2
    have hq1 : 1 < q2 := by have : 1 < Nat.card k₁ := Finite.one_lt_card; dsimp [q2]; nlinarith
    have hroot_pow : (AdjoinRoot.root f) ^ q2 = AdjoinRoot.root f := by
      have _ : Fintype (AdjoinRoot f) := Fintype.ofFinite (AdjoinRoot f)
      have hq : Fintype.card (AdjoinRoot f) = q2 := by
        rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := k₁), hfinK']
      simpa [hq] using FiniteField.pow_card (AdjoinRoot.root f)
    have hdvd_f : f ∣ Polynomial.X ^ q2 - Polynomial.X := by
      rw [← AdjoinRoot.mk_eq_zero]; simp [map_sub, map_pow, AdjoinRoot.mk_X, hroot_pow]
    have hq_k₂ : Fintype.card k₂ = q2 := by
      rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := k₁), hdeg]
    have hbig_splits : (Polynomial.X ^ q2 - Polynomial.X : Polynomial k₂).Splits := by
      rw [Polynomial.splits_iff_card_roots, ← hq_k₂, FiniteField.roots_X_pow_card_sub_X,
        Polynomial.natDegree_X_pow_sub_X (hq_k₂ ▸ hq1)]; exact Finset.card_univ
    exact Polynomial.Splits.of_dvd hbig_splits (fun h0 ↦ by
      have := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_zero, Polynomial.natDegree_X_pow_sub_X hq1] at this; omega)
      (by simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] using
        Polynomial.map_dvd (algebraMap k₁ k₂) hdvd_f)

private lemma natCard_torsionBy_of_divisionField_map_le
    {L : Type u} [Field L] [CharZero L] (W : WeierstrassCurve L) [W.IsElliptic]
    {p : ℕ} (hp : p.Prime) (M : IntermediateField L (AlgebraicClosure L)) [DecidableEq M]
    (hdiv_le : IntermediateField.map (separableClosure L (AlgebraicClosure L)).val
      (W.divisionField p) ≤ M) :
    Nat.card (AddSubgroup.torsionBy (W.baseChange M).toAffine.Point (p : ℤ)) = p ^ 2 := by
  let Ω := AlgebraicClosure L; let _ : DecidableEq Ω := Classical.decEq _
  let hmap : AddSubgroup.torsionBy (W.baseChange M).toAffine.Point (p : ℤ) →+ W.torsionPoints L p :=
    liftTorsionMap (p := p) (Affine.Point.map (W' := W.toAffine) M.val)
  have hmap_inj : Function.Injective hmap :=
    liftTorsionMap_injective (Affine.Point.map_injective (W' := W.toAffine) M.val)
  have hcard_Ω := natCard_torsionPoints_eq W hp.ne_zero
  have _ : Finite (W.torsionPoints L p) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_Ω]; exact pow_ne_zero 2 hp.ne_zero)
  have _ : Finite (AddSubgroup.torsionBy (W.baseChange M).toAffine.Point (p : ℤ)) :=
    Finite.of_injective hmap hmap_inj
  have hle1 : p ^ 2 ≤ Nat.card (AddSubgroup.torsionBy (W.baseChange M).toAffine.Point (p : ℤ)) := by
    let j_div : W.divisionField p →ₐ[L] M := (IntermediateField.inclusion hdiv_le).comp
      (IntermediateField.equivMap (W.divisionField p) (separableClosure L Ω).val).toAlgHom
    classical
    rw [← natCard_torsionBy_of_divisionField_le (W := W) (m := p)
      (by exact_mod_cast hp.ne_zero) (le_refl _)]
    exact Nat.card_le_card_of_injective
      (liftTorsionMap (p := p) (Affine.Point.map (W' := W.toAffine) j_div))
      (liftTorsionMap_injective (Affine.Point.map_injective j_div))
  have hle2 : Nat.card (AddSubgroup.torsionBy (W.baseChange M).toAffine.Point (p : ℤ)) ≤
      Nat.card (W.torsionPoints L p) := Nat.card_le_card_of_injective hmap hmap_inj
  omega

private lemma tate_sub_id_sq_eq_zero_local
    {L : Type u} [Field L] [CharZero L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [DecidableEq (AlgebraicClosure L)]
    {p : ℕ} (hp : p.Prime)
    (hp_res : (p : IsLocalRing.ResidueField ↥(ValuativeRel.valuation L).integer) ≠ 0)
    (q : Lˣ) (hq : @Norm.norm L (normalizedNormedField L).toNorm (q : L) < 1)
    (σ : Field.absoluteGaloisGroup L) (hσ : σ ∈ inertiaSubgroup L) :
    let E := @tateCurveAt L (normalizedNormedField L).toNormedCommRing
      (normalizedNormedField_completeSpace L) (normalizedNormedField_isUltrametricDist L) q hq
    let _ : Fact p.Prime := ⟨hp⟩
    (modPGaloisRepEnd L E p σ - 1) ^ 2 = 0 := by
  let _ : NormedField L := normalizedNormedField L
  have _ : CompleteSpace L := normalizedNormedField_completeSpace L
  have _ : IsUltrametricDist L := normalizedNormedField_isUltrametricDist L
  let E := tateCurveAt q hq; have _ : E.IsElliptic := isElliptic_tateCurveAt q hq
  have _ : Fact p.Prime := ⟨hp⟩; have _ : NeZero p := ⟨hp.ne_zero⟩; let Ω := AlgebraicClosure L
  have hcop_char : p.Coprime
      (ringChar (IsLocalRing.ResidueField ↥(ValuativeRel.valuation L).integer)) := by
    let k_L := IsLocalRing.ResidueField ↥(ValuativeRel.valuation L).integer
    have _ : CharP k_L (ringChar k_L) := ringChar.charP k_L
    have hrc_prime : (ringChar k_L).Prime :=
      (CharP.char_is_prime_or_zero k_L (ringChar k_L)).resolve_right fun h0 ↦ by
        have _ : CharP k_L 0 := h0 ▸ ringChar.charP k_L
        have _ : CharZero k_L := CharP.charP_to_charZero k_L
        have _ : Infinite k_L := CharZero.infinite k_L; exact not_finite k_L
    refine hp.coprime_iff_not_dvd.mpr fun hd ↦ hp_res ?_
    rw [(Nat.prime_dvd_prime_iff_eq hp hrc_prime).mp hd]; exact ringChar.Nat.cast_ringChar
  let M_div : IntermediateField L Ω :=
    IntermediateField.map (separableClosure L Ω).val (E.divisionField p)
  have _ : FiniteDimensional L (E.divisionField p) := finiteDimensional_divisionField E p
  have _ : FiniteDimensional L M_div := Module.Finite.equiv
    (IntermediateField.equivMap (E.divisionField p) (separableClosure L Ω).val).toLinearEquiv
  let M : IntermediateField L Ω := IntermediateField.normalClosure L M_div Ω
  have _ : FiniteDimensional L M := normalClosure.is_finiteDimensional L M_div Ω
  have _ : Normal L M := normalClosure.normal L M_div Ω; let _ : DecidableEq M := Classical.decEq _
  let _ : ValuativeRel M := algebraicExtensionValuativeRel L M
  have _ : ValuativeExtension L M := algebraicExtension_valuativeExtension L M
  let N_L : NormedField L := normalizedNormedField L
  let N_M : NormedField M := algebraicExtensionNormedField L M
  let hNA_LM : @NormedAlgebra L M N_L N_M.toNormedDivisionRing.toNormedRing.toSeminormedRing :=
    { norm_smul_le := fun r x ↦ by
        let _ : NormedField M := N_M
        rw [Algebra.smul_def, norm_mul, algebraicExtensionNormedField_norm_algebraMap,
          normalizedNormedField_norm_def] }
  let hmap : AddSubgroup.torsionBy (E.baseChange M).toAffine.Point (p : ℤ) →+ E.torsionPoints L p :=
    liftTorsionMap (p := p) (Affine.Point.map (W' := E.toAffine) M.val)
  have hmap_inj : Function.Injective hmap :=
    liftTorsionMap_injective (Affine.Point.map_injective (W' := E.toAffine) M.val)
  have hcard_Ω := natCard_torsionPoints_eq E hp.ne_zero
  have hcard_M :=
    natCard_torsionBy_of_divisionField_map_le E hp M (IntermediateField.le_normalClosure M_div)
  have _ : Finite (E.torsionPoints L p) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_Ω]; exact pow_ne_zero 2 hp.ne_zero)
  have _ : Finite (AddSubgroup.torsionBy (E.baseChange M).toAffine.Point (p : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_M]; exact pow_ne_zero 2 hp.ne_zero)
  let e_tor :
      AddSubgroup.torsionBy (E.baseChange M).toAffine.Point (p : ℤ) ≃+ E.torsionPoints L p :=
    AddEquiv.ofBijective hmap (hmap_inj.bijective_of_nat_card_le (by rw [hcard_M, hcard_Ω]))
  let σM : Gal(M/L) := σ.restrictNormal M
  have hcont : @Continuous M M N_M.toUniformSpace.toTopologicalSpace
      N_M.toUniformSpace.toTopologicalSpace σM :=
    @AlgEquiv.continuous_of_valuativeExtension L _ _ _ _ M _ _ _ _ _
      (algebraicExtensionNormedFieldTopology L M) (algebraicExtension_isValuativeTopology L M) σM
  have hfix_μ : ∀ ζ : rootsOfUnity p M, restrictRootsOfUnity σM.toAlgHom p ζ = ζ := fun ζ ↦ by
    apply Subtype.ext; apply Units.ext; apply Subtype.ext
    have hpow : (((ζ : Mˣ) : M) : Ω) ^ p = 1 := by
      have h1 : (ζ : Mˣ) ^ p = 1 := (mem_rootsOfUnity p _).mp ζ.2
      simpa [Units.val_pow_eq_pow_val] using
        (show (((((ζ : Mˣ) ^ p : Mˣ) : M) : Ω)) = 1 by rw [h1]; simp)
    exact (σ.restrictNormal_commutes M ((ζ : Mˣ) : M)).trans
      (apply_eq_self_of_mem_inertiaSubgroup_of_pow_eq_one hσ hcop_char hpow)
  let fσ : Module.End ℤ (Submodule.torsionBy ℤ (E.baseChange M).toAffine.Point (p : ℤ)) :=
    torsionByMap (p : ℤ) (Affine.Point.map (W' := E.toAffine) σM.toAlgHom).toIntLinearMap
  have hsq_M : (fσ - 1) ^ 2 = 0 :=
    @torsionByMap_tateCurveAt_sub_id_sq_eq_zero L N_L (normalizedNormedField_completeSpace L)
      (normalizedNormedField_isUltrametricDist L) M N_M hNA_LM
      (algebraicExtensionNormedField_completeSpace L M)
      (algebraicExtensionNormedField_isUltrametricDist L M) _ q hq p σM.toAlgHom hcont hfix_μ
  have hstep : ∀ P : AddSubgroup.torsionBy (E.baseChange M).toAffine.Point (p : ℤ),
      modPGaloisRepEnd L E p σ (e_tor P) = e_tor (fσ P) := fun P ↦ by
    apply Subtype.ext; rw [modPGaloisRepEnd_apply, coe_modPGaloisRep_apply]
    change Affine.Point.map (W' := E.toAffine) (σ : Gal(AlgebraicClosure L/L)).toAlgHom
        (Affine.Point.map (W' := E.toAffine) M.val P.1) =
      Affine.Point.map (W' := E.toAffine) M.val (fσ P).1
    rw [coe_torsionByMap_apply]
    change Affine.Point.map (W' := E.toAffine) (σ : Gal(AlgebraicClosure L/L)).toAlgHom
        (Affine.Point.map (W' := E.toAffine) M.val P.1) =
      Affine.Point.map (W' := E.toAffine) M.val
        (Affine.Point.map (W' := E.toAffine) σM.toAlgHom P.1)
    rw [Affine.Point.map_map, Affine.Point.map_map]
    have hcomm : (σ : Gal(AlgebraicClosure L/L)).toAlgHom.comp M.val = M.val.comp σM.toAlgHom := by
      ext x; exact (σ.restrictNormal_commutes M x).symm
    rw [hcomm]
  refine LinearMap.ext fun Q ↦ ?_; obtain ⟨P, rfl⟩ := e_tor.surjective Q
  have h0 : (((fσ - 1) ^ 2 :
      Module.End ℤ (Submodule.torsionBy ℤ (E.baseChange M).toAffine.Point (p : ℤ)))) P = 0 := by
    rw [hsq_M]; rfl
  change (((modPGaloisRepEnd L E p σ - 1) ^ 2 : Module.End (ZMod p) (E.torsionPoints L p)))
      (e_tor P) = 0
  rw [sq, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, LinearMap.sub_apply,
    one_apply_eq_self, hstep, ← map_sub, hstep, ← map_sub]
  have h1 : fσ (fσ P - P) - (fσ P - P) = (((fσ - 1) ^ 2 :
      Module.End ℤ (Submodule.torsionBy ℤ (E.baseChange M).toAffine.Point (p : ℤ)))) P := by
    rw [sq, mul_apply_eq_comp]; simp [LinearMap.sub_apply]
  rw [h1, h0, map_zero]

private lemma hasSplitMultiplicativeReduction_subring_congr {L : Type*} [Field L]
    {S₁ S₂ : Subring L} (h : S₁ = S₂) [IsDiscreteValuationRing S₁] [IsDiscreteValuationRing S₂]
    [IsFractionRing S₁ L] [IsFractionRing S₂ L] {W : WeierstrassCurve L}
    (hs : W.HasSplitMultiplicativeReduction S₁) : W.HasSplitMultiplicativeReduction S₂ := by
  subst h; exact hs

private lemma splitMultiplicative_sub_id_sq_eq_zero_local
    {L : Type u} [Field L] [CharZero L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [DecidableEq (AlgebraicClosure L)]
    (W : WeierstrassCurve L) [W.IsElliptic] {p : ℕ} (hp : p.Prime)
    (hp_res : (p : IsLocalRing.ResidueField ↥(ValuativeRel.valuation L).integer) ≠ 0)
    (hsplit : W.HasSplitMultiplicativeReduction (↥(ValuativeRel.valuation L).integer))
    (τ : Field.absoluteGaloisGroup L) (hτ : τ ∈ inertiaSubgroup L) :
    let _ : Fact p.Prime := ⟨hp⟩
    (modPGaloisRepEnd L W p τ - 1) ^ 2 = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩; let O_L := ↥(ValuativeRel.valuation L).integer
  let _ : NontriviallyNormedField L := normalizedNontriviallyNormedField L
  have _ : CompleteSpace L := normalizedNormedField_completeSpace L
  have _ : IsUltrametricDist L := normalizedNormedField_isUltrametricDist L
  let _ : Valued L NNReal := NormedField.toValued
  have hj_gt : 1 < ‖W.j‖ := by
    have hnotint : ¬ W.j ∈ (ValuativeRel.valuation L).integer := fun hmem ↦
      hsplit.toHasMultiplicativeReduction.not_isInteger_j O_L ⟨⟨W.j, hmem⟩, rfl⟩
    rw [mem_integer_iff_normalizedAbsoluteValue_le_one, not_le] at hnotint
    rw [normalizedNormedField_norm_def]; exact_mod_cast hnotint
  let q_L : Lˣ := tateParameterOfJ W.j hj_gt
  have hq_L : ‖(q_L : L)‖ < 1 := norm_tateParameterOfJ_lt_one W.j hj_gt
  let E_tate := tateCurveAt q_L hq_L; have _ : E_tate.IsElliptic := isElliptic_tateCurveAt q_L hq_L
  have hring : (Valued.integer L : Subring L) = (ValuativeRel.valuation L).integer := by
    ext x
    have h1 : x ∈ Valued.integer L ↔ ‖x‖ ≤ 1 := by
      change (‖x‖₊ : NNReal) ≤ 1 ↔ ‖x‖ ≤ 1; exact_mod_cast Iff.rfl
    have h2 : x ∈ (ValuativeRel.valuation L).integer ↔ ‖x‖ ≤ 1 := by
      rw [mem_integer_iff_normalizedAbsoluteValue_le_one, normalizedNormedField_norm_def]
      exact_mod_cast Iff.rfl
    exact h1.trans h2.symm
  have hsplit_tate : E_tate.HasSplitMultiplicativeReduction O_L := by
    have _ : IsDiscreteValuationRing ↥(Valued.integer L) := hring.symm ▸ inferInstance
    exact hasSplitMultiplicativeReduction_subring_congr hring
      (hasSplitMultiplicativeReduction_tateCurveAt q_L hq_L)
  obtain ⟨C_L, hC_L⟩ := exists_smul_eq_of_hasSplitMultiplicativeReduction_of_j_eq W E_tate
    hsplit hsplit_tate (j_tateCurveAt_tateParameterOfJ W.j hj_gt).symm
  let e_pt : (W.baseChange (AlgebraicClosure L)).toAffine.Point ≃+
      (E_tate.baseChange (AlgebraicClosure L)).toAffine.Point :=
    (W.pointEquivVariableChange (AlgebraicClosure L) C_L).symm.trans
      (pointCast (congrArg (fun E : WeierstrassCurve L ↦
        (E.baseChange (AlgebraicClosure L)).toAffine) hC_L))
  refine sub_id_sq_eq_zero_of_intertwine (liftTorsionMap (p := p) e_pt.toAddMonoidHom)
    (liftTorsionMap_injective e_pt.injective) _ _ (fun P ↦ ?_)
    (tate_sub_id_sq_eq_zero_local hp hp_res q_L hq_L τ hτ)
  apply Subtype.ext; rw [modPGaloisRepEnd_apply, modPGaloisRepEnd_apply, coe_modPGaloisRep_apply]
  change e_pt ((Multiplicative.toAdd (W.modPGaloisRep L p τ) P : W.torsionPoints L p) :
      (W.baseChange (AlgebraicClosure L)).toAffine.Point) =
    Affine.Point.map τ.toAlgHom (e_pt P.1)
  rw [coe_modPGaloisRep_apply]; dsimp [e_pt]
  rw [map_pointCast_eq hC_L τ.toAlgHom, map_pointEquivVariableChange_symm]

private lemma hasSplitMultiplicativeReduction_baseChange_unramifiedQuadratic
    {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (W : WeierstrassCurve F)
    (hmult : W.HasMultiplicativeReduction (↥(ValuativeRel.valuation F).integer))
    {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L]
    (hunr : IsUnramified F L) (hdeg : Module.finrank F L = 2) :
    (W.baseChange L).HasSplitMultiplicativeReduction (↥(ValuativeRel.valuation L).integer) := by
  let O_F := ↥(ValuativeRel.valuation F).integer; let O_L := ↥(ValuativeRel.valuation L).integer
  have _ : W.IsIntegral O_F := by simpa [one_smul] using hmult.toIsMinimal.val_Δ_maximal.1
  have hcomm_O : (algebraMap O_L L).comp (algebraMap O_F O_L) =
      (algebraMap F L).comp (algebraMap O_F F) := by ext x; rfl
  have hmult_L := (hasMultiplicativeReduction_baseChange_iff O_F O_L hcomm_O W).mpr hmult
  rw [← hmult_L.splits_nodePolynomial_reduction_iff O_L]
  let k_F := IsLocalRing.ResidueField O_F; let k_L := IsLocalRing.ResidueField O_L
  have hnode_eq : ((W.baseChange L).reduction O_L).nodePolynomial =
      (W.reduction O_F).nodePolynomial.map (algebraMap k_F k_L) := by
    rw [reduction_baseChange O_F O_L hcomm_O W]
    change ((W.reduction O_F).map (algebraMap k_F k_L)).nodePolynomial = _
    simp only [nodePolynomial_def, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat, map_a₁,
      map_a₂, map_b₂, map_b₄, map_b₆, map_c₄, map_mul, map_sub, map_add, map_ofNat]
  rw [hnode_eq]
  have hk_fin : Module.finrank k_F k_L = 2 := by
    change Module.finrank (IsLocalRing.ResidueField ↥(ValuativeRel.valuation F).integer)
      (IsLocalRing.ResidueField ↥(ValuativeRel.valuation L).integer) = 2
    rw [← inertiaDegree_def F L, hunr.inertiaDegree_eq_finrank, hdeg]
  have hnode_deg : (W.reduction O_F).nodePolynomial.natDegree = 2 := by
    let W_red := W.reduction O_F; have hc4_ne := hmult.reduction_c₄_ne_zero O_F
    have hdeg_lt : (Polynomial.C (W_red.a₁ * W_red.c₄) * Polynomial.X -
        Polynomial.C (54 * W_red.b₆ - 3 * W_red.b₂ * W_red.b₄ + W_red.a₂ * W_red.c₄)).degree <
        (Polynomial.C W_red.c₄ * Polynomial.X ^ 2).degree := by
      rw [Polynomial.degree_C_mul_X_pow 2 hc4_ne]
      exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt
        (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by norm_num))
        (lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)))
    have hdeg_eq :
        W_red.nodePolynomial.degree = (Polynomial.C W_red.c₄ * Polynomial.X ^ 2).degree := by
      rw [nodePolynomial_def, add_sub_assoc]
      exact Polynomial.degree_add_eq_left_of_degree_lt hdeg_lt
    rw [Polynomial.degree_C_mul_X_pow 2 hc4_ne] at hdeg_eq
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg_eq
  exact splits_map_of_natDegree_eq_two_finite_quadratic hk_fin hnode_deg

private lemma algebraicClosure_equiv_of_finiteExtension
    {F L : Type u} [Field F] [Field L] [Algebra F L]
    (ι : L →ₐ[F] AlgebraicClosure F) :
    let _ : Algebra L (AlgebraicClosure F) := ι.toAlgebra
    Nonempty (AlgebraicClosure F ≃ₐ[L] AlgebraicClosure L) := by
  let _ : Algebra L (AlgebraicClosure F) := ι.toAlgebra
  have _ : IsScalarTower F L (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
  have _ : Algebra.IsAlgebraic L (AlgebraicClosure F) := Algebra.IsAlgebraic.tower_top (K := F) L
  let f : AlgebraicClosure F →ₐ[L] AlgebraicClosure L := IsAlgClosed.lift
  refine ⟨AlgEquiv.ofBijective f ⟨f.injective, fun y ↦ ?_⟩⟩
  have hy_int : IsIntegral L y := Algebra.IsIntegral.isIntegral y
  have hy_int' : IsIntegral f.fieldRange y := IsIntegral.tower_top hy_int
  have _ : IsAlgClosed f.fieldRange := IsAlgClosed.of_ringEquiv (AlgebraicClosure F) f.fieldRange
    (AlgEquiv.ofInjectiveField f).toRingEquiv
  have hdeg_eq : (minpoly f.fieldRange y).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hy_int')
  have hdeg1 : (minpoly f.fieldRange y).natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some hdeg_eq
  have hroot := minpoly.aeval f.fieldRange y
  rw [Polynomial.eq_X_add_C_of_degree_le_one (le_of_eq hdeg_eq),
    (show (minpoly f.fieldRange y).coeff 1 = 1 by
      rw [← hdeg1]; exact (minpoly.monic hy_int').leadingCoeff),
    Polynomial.C_1, one_mul, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
    add_eq_zero_iff_eq_neg] at hroot
  rw [hroot]; exact f.fieldRange.neg_mem ((minpoly f.fieldRange y).coeff 0).2

private lemma sub_id_sq_eq_zero_of_unramified_split
    {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [DecidableEq (AlgebraicClosure F)]
    (W : WeierstrassCurve F) [W.IsElliptic] {p : ℕ} (hp : p.Prime)
    (hp_res : (p : IsLocalRing.ResidueField ↥(ValuativeRel.valuation F).integer) ≠ 0)
    (L_field : IntermediateField F (AlgebraicClosure F))
    [ValuativeRel ↥L_field] [TopologicalSpace ↥L_field] [IsNonarchimedeanLocalField ↥L_field]
    [ValuativeExtension F ↥L_field]
    (hunr : IsUnramified F ↥L_field)
    (hsplit : (W.baseChange ↥L_field).HasSplitMultiplicativeReduction
      (↥(ValuativeRel.valuation ↥L_field).integer)) (σ : inertiaSubgroup F) :
    let _ : Fact p.Prime := ⟨hp⟩
    (modPGaloisRepEnd F W p σ.1 - 1) ^ 2 = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩; let L := ↥L_field
  let O_F := ↥(ValuativeRel.valuation F).integer; let O_L := ↥(ValuativeRel.valuation L).integer
  let _ : DecidableEq (AlgebraicClosure L) := Classical.decEq _
  have _ : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have hI_le_fix := (inertiaSubgroup_le_fixingSubgroup_iff L_field).mpr hunr
  obtain ⟨e_alg⟩ := algebraicClosure_equiv_of_finiteExtension L_field.val
  have hp_res_L : (p : IsLocalRing.ResidueField O_L) ≠ 0 := fun h0 ↦ hp_res <|
    (algebraMap (IsLocalRing.ResidueField O_F) (IsLocalRing.ResidueField O_L)).injective (by
      simpa [map_natCast] using h0)
  let σ_L : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure F :=
    { σ.1.toRingEquiv with commutes' := fun x ↦
        (IntermediateField.mem_fixingSubgroup_iff _ _).mp (hI_le_fix σ.2) x.1 x.2 }
  let τ : Field.absoluteGaloisGroup L := e_alg.symm.trans (σ_L.trans e_alg)
  have hτ_mem : τ ∈ inertiaSubgroup L := by
    rw [mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self]
    let k_F := IsLocalRing.ResidueField O_F; let k_L := IsLocalRing.ResidueField O_L
    have _ : Module.Finite k_F k_L := Module.Finite.of_finite
    set d := inertiaDegree F L; have hd_pos : 0 < d := inertiaDegree_pos
    have hcard_kL : Nat.card k_L = Nat.card k_F ^ d := by
      rw [show d = Module.finrank k_F k_L from inertiaDegree_def F L]
      exact Module.natCard_eq_pow_finrank (K := k_F) (V := k_L)
    intro y f hf hy
    have hσy : σ.1.toAlgHom (e_alg.symm y) = e_alg.symm y :=
      mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self.mp σ.2 (e_alg.symm y)
        (d * f) (mul_ne_zero (Nat.ne_of_gt hd_pos) hf)
        (by rw [← map_pow, pow_mul, ← hcard_kL, hy])
    change e_alg (σ.1.toAlgHom (e_alg.symm y)) = y; rw [hσy, e_alg.apply_symm_apply]
  have heq_FL : W.toAffine.baseChange (AlgebraicClosure L) =
      ((W.baseChange L).baseChange (AlgebraicClosure L)).toAffine := by
    change W.toAffine.map (algebraMap F (AlgebraicClosure L)) =
      ((W.map (algebraMap F L)).map (algebraMap L (AlgebraicClosure L))).toAffine
    rw [map_map, ← IsScalarTower.algebraMap_eq F L (AlgebraicClosure L)]
  let f_FL : (W.baseChange (AlgebraicClosure F)).toAffine.Point →+
      ((W.baseChange L).baseChange (AlgebraicClosure L)).toAffine.Point :=
    (pointCast heq_FL).toAddMonoidHom.comp
      (Affine.Point.map (W' := W.toAffine) (e_alg.toAlgHom.restrictScalars F))
  refine sub_id_sq_eq_zero_of_intertwine (liftTorsionMap (p := p) f_FL)
    (liftTorsionMap_injective ((pointCast heq_FL).injective.comp (Affine.Point.map_injective _)))
    _ _ (fun P ↦ ?_)
    (splitMultiplicative_sub_id_sq_eq_zero_local (W.baseChange L) hp hp_res_L hsplit τ hτ_mem)
  apply Subtype.ext; rw [modPGaloisRepEnd_apply, modPGaloisRepEnd_apply, coe_modPGaloisRep_apply]
  change f_FL ((Multiplicative.toAdd (W.modPGaloisRep F p σ.1) P : W.torsionPoints F p) :
      (W.baseChange (AlgebraicClosure F)).toAffine.Point) =
    Affine.Point.map τ.toAlgHom (f_FL P.1)
  rw [coe_modPGaloisRep_apply]; dsimp [f_FL]
  have hcomm_e : (τ.toAlgHom.restrictScalars F).comp (e_alg.toAlgHom.restrictScalars F) =
      (e_alg.toAlgHom.restrictScalars F).comp σ.1.toAlgHom := by
    ext x; change e_alg (σ.1.toAlgHom (e_alg.symm (e_alg x))) = e_alg (σ.1.toAlgHom x)
    rw [e_alg.symm_apply_apply]
  have hpc1 : ∀ Q : (W.toAffine.baseChange (AlgebraicClosure L)).Point,
      Affine.Point.map (W' := (W.baseChange L).toAffine) τ.toAlgHom (pointCast heq_FL Q) =
      pointCast heq_FL (Affine.Point.map (W' := W.toAffine) (τ.toAlgHom.restrictScalars F) Q) := by
    intro Q; cases Q with | zero => cases heq_FL; rfl | some h => cases heq_FL; rfl
  rw [hpc1, Affine.Point.map_map, Affine.Point.map_map, hcomm_e]

private lemma localization_to_adicCompletion_integer
    {K : Type u} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    let R_v := Localization.AtPrime v.asIdeal; let F := v.adicCompletion K
    let O_F := ↥(ValuativeRel.valuation F).integer
    ∃ f : R_v →+* O_F, IsLocalHom f ∧
      (algebraMap O_F F).comp f = (algebraMap K F).comp (algebraMap R_v K) := by
  let R_v := Localization.AtPrime v.asIdeal; let F := v.adicCompletion K
  let O_F := ↥(ValuativeRel.valuation F).integer
  have heq := ValuativeRel.isEquiv (Valued.v (R := F)) (ValuativeRel.valuation F)
  have hval_eq_v : ∀ x : K, Valued.v (algebraMap K F x) = v.valuation K x :=
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v
  have hval_le_iff : ∀ x : K, (ValuativeRel.valuation F) (algebraMap K F x) ≤ 1 ↔
      v.valuation K x ≤ 1 := fun x ↦ by
    rw [← map_one (ValuativeRel.valuation F), ← heq, map_one, hval_eq_v]
  have hval_eq_iff : ∀ x : K, (ValuativeRel.valuation F) (algebraMap K F x) = 1 ↔
      v.valuation K x = 1 := fun x ↦ by
    have h2 : 1 ≤ (ValuativeRel.valuation F) (algebraMap K F x) ↔ 1 ≤ v.valuation K x := by
      rw [← map_one (ValuativeRel.valuation F), ← heq, map_one, hval_eq_v]
    exact ⟨fun h ↦ le_antisymm ((hval_le_iff x).mp h.le) (h2.mp h.ge),
      fun h ↦ le_antisymm ((hval_le_iff x).mpr h.le) (h2.mpr h.ge)⟩
  let g : 𝓞 K →+* O_F :=
    { toFun := fun a ↦ ⟨algebraMap K F (algebraMap (𝓞 K) K a), by
        rw [Valuation.mem_integer_iff, hval_le_iff, HeightOneSpectrum.valuation_of_algebraMap]
        exact v.intValuation_le_one a⟩
      map_one' := Subtype.ext (by simp only [map_one]; rfl)
      map_mul' := fun a b ↦ Subtype.ext (by simp only [map_mul]; rfl)
      map_zero' := Subtype.ext (by simp only [map_zero]; rfl)
      map_add' := fun a b ↦ Subtype.ext (by simp only [map_add]; rfl) }
  have hg_unit : ∀ s : v.asIdeal.primeCompl, IsUnit (g s.1) := fun s ↦ by
    have hs1 : (ValuativeRel.valuation F) (algebraMap K F (algebraMap (𝓞 K) K s.1)) = 1 := by
      rw [hval_eq_iff, HeightOneSpectrum.valuation_of_algebraMap]
      exact HeightOneSpectrum.intValuation_eq_one_iff.mpr s.2
    refine isUnit_iff_exists_inv.mpr ⟨⟨(algebraMap K F (algebraMap (𝓞 K) K s.1))⁻¹, by
      rw [Valuation.mem_integer_iff, map_inv₀, hs1, inv_one]⟩, Subtype.ext ?_⟩
    change algebraMap K F (algebraMap (𝓞 K) K s.1) *
      (algebraMap K F (algebraMap (𝓞 K) K s.1))⁻¹ = 1
    exact mul_inv_cancel₀ (fun h0 ↦ by rw [h0, map_zero] at hs1; exact zero_ne_one hs1)
  let f : R_v →+* O_F := IsLocalization.lift hg_unit
  refine ⟨f, ⟨fun r hr ↦ ?_⟩, ?_⟩
  · induction r using Localization.induction_on with
    | H p =>
      have hspec : g p.1 = g p.2 * f (Localization.mk p.1 p.2) := by
        rw [Localization.mk_eq_mk']; exact (IsLocalization.lift_mk'_spec hg_unit p.1 _ p.2).mp rfl
      have hgp_u : IsUnit (g p.1) := hspec ▸ (hg_unit p.2).mul hr
      have hv1 : v.intValuation p.1 = 1 := by
        have h1 : (ValuativeRel.valuation F) (algebraMap K F (algebraMap (𝓞 K) K p.1)) = 1 := by
          have hle1 : (ValuativeRel.valuation F) (g p.1 : F) ≤ 1 := (g p.1).2
          have hle2 : (ValuativeRel.valuation F) (↑(hgp_u.unit⁻¹) : F) ≤ 1 :=
            (↑(hgp_u.unit⁻¹) : O_F).2
          have hmul : (ValuativeRel.valuation F) (g p.1 : F) *
              (ValuativeRel.valuation F) (↑(hgp_u.unit⁻¹) : F) = 1 := by
            rw [← map_mul, ← Subring.coe_mul, hgp_u.mul_val_inv, Subring.coe_one, map_one]
          exact le_antisymm hle1 (by
            by_contra hlt
            have hprod := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
              (lt_of_le_of_ne hle1 (fun e ↦ hlt e.symm.le)) hle2 zero_le zero_lt_one
            rw [hmul, one_mul] at hprod; exact lt_irrefl _ hprod)
        rwa [hval_eq_iff, HeightOneSpectrum.valuation_of_algebraMap] at h1
      have hp1 := HeightOneSpectrum.intValuation_eq_one_iff.mp hv1
      refine isUnit_iff_exists_inv.mpr ⟨Localization.mk p.2.1 ⟨p.1, hp1⟩, ?_⟩
      rw [Localization.mk_mul, mul_comm p.1]; exact Localization.mk_self (p.2 * ⟨p.1, hp1⟩)
  · apply IsLocalization.ringHom_ext v.asIdeal.primeCompl; refine RingHom.ext fun a ↦ ?_
    simp only [RingHom.comp_apply, f, IsLocalization.lift_eq]
    change algebraMap K F (algebraMap (𝓞 K) K a) =
      algebraMap K F (algebraMap R_v K (algebraMap (𝓞 K) R_v a))
    rw [← IsScalarTower.algebraMap_apply (𝓞 K) R_v K]

private lemma tame_inertia_trivial_on_galoisInvariant_subgroup_nf
    {K : Type u} [Field K] [NumberField K] [DecidableEq (AlgebraicClosure K)]
    (E : WeierstrassCurve K) [E.IsElliptic] {p : ℕ} (hp : p.Prime)
    {H : AddSubgroup (E.torsionPoints K p)} (hH_bot : H ≠ ⊥) (hH_top : H ≠ ⊤)
    (hH_inv : ∀ σ : Field.absoluteGaloisGroup K, ∀ P ∈ H,
      Multiplicative.toAdd (E.modPGaloisRep K p σ) P ∈ H)
    (v : HeightOneSpectrum (𝓞 K)) (hvp : (p : 𝓞 K) ∉ v.asIdeal)
    (hsemi : E.algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤ 1) :
    (∀ σ : inertiaSubgroup (v.adicCompletion K), ∀ P ∈ H,
      Multiplicative.toAdd (E.modPGaloisRep K p (restrictInertiaHom K v σ)) P = P) ∧
    (∀ σ : inertiaSubgroup (v.adicCompletion K), ∀ P : E.torsionPoints K p,
      Multiplicative.toAdd (E.modPGaloisRep K p (restrictInertiaHom K v σ)) P - P ∈ H) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let R_v := Localization.AtPrime v.asIdeal; let F := v.adicCompletion K
  let O_F := ↥(ValuativeRel.valuation F).integer
  let _ : DecidableEq (AlgebraicClosure F) := Classical.decEq _
  have hp_res := natCast_ne_zero_residueField_adicCompletion v hvp
  obtain ⟨f_RO, hloc_RO, hcomm_RO⟩ := localization_to_adicCompletion_integer v
  let _ : Algebra R_v O_F := f_RO.toAlgebra; have _ : IsLocalHom (algebraMap R_v O_F) := hloc_RO
  let ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure F := IsAlgClosed.lift
  have heq_F : E.toAffine.baseChange (AlgebraicClosure F) =
      ((E.baseChange F).baseChange (AlgebraicClosure F)).toAffine := by
    change E.toAffine.map (algebraMap K (AlgebraicClosure F)) =
      ((E.map (algebraMap K F)).map (algebraMap F (AlgebraicClosure F))).toAffine
    rw [map_map, ← IsScalarTower.algebraMap_eq K F (AlgebraicClosure F)]
  let f_pt : (E.baseChange (AlgebraicClosure K)).toAffine.Point →+
      ((E.baseChange F).baseChange (AlgebraicClosure F)).toAffine.Point :=
    (pointCast heq_F).toAddMonoidHom.comp (Affine.Point.map (W' := E.toAffine) ι)
  let hmap_F : E.torsionPoints K p →+ (E.baseChange F).torsionPoints F p := liftTorsionMap f_pt
  have hmap_F_inj : Function.Injective hmap_F := liftTorsionMap_injective
    ((pointCast heq_F).injective.comp (Affine.Point.map_injective (W' := E.toAffine) ι))
  have hmap_F_intertwine : ∀ (σ : inertiaSubgroup F) (P : E.torsionPoints K p),
      hmap_F (Multiplicative.toAdd (E.modPGaloisRep K p (restrictInertiaHom K v σ)) P) =
        Multiplicative.toAdd ((E.baseChange F).modPGaloisRep F p σ.1) (hmap_F P) := fun σ P ↦ by
    apply Subtype.ext; rw [coe_modPGaloisRep_apply]
    change f_pt ((Multiplicative.toAdd (E.modPGaloisRep K p (restrictInertiaHom K v σ)) P :
          E.torsionPoints K p) : (E.baseChange (AlgebraicClosure K)).toAffine.Point) =
      Affine.Point.map σ.1.toAlgHom (f_pt P.1)
    rw [coe_modPGaloisRep_apply]
    have hcomm : (σ.1.toAlgHom.restrictScalars K).comp ι =
        ι.comp ((restrictInertiaHom K v σ) : Gal(AlgebraicClosure K/K)).toAlgHom := by
      ext x; exact (restrictInertiaHom_commutes K v σ x).symm
    have hpc : ∀ Q : (E.toAffine.baseChange (AlgebraicClosure F)).Point,
        Affine.Point.map (W' := (E.baseChange F).toAffine) σ.1.toAlgHom (pointCast heq_F Q) =
        pointCast heq_F
          (Affine.Point.map (W' := E.toAffine) (σ.1.toAlgHom.restrictScalars K) Q) := by
      intro Q; cases Q with | zero => cases heq_F; rfl | some h => cases heq_F; rfl
    dsimp [f_pt]; rw [hpc, Affine.Point.map_map, Affine.Point.map_map, hcomm]
  obtain ⟨VC, hC⟩ := exists_smul_eq_minimal R_v E; let W_min := E.minimal R_v
  let CF : VariableChange F := VC.map (algebraMap K F)
  have hCF : CF • E.baseChange F = W_min.baseChange F := by
    change VC.map (algebraMap K F) • E.map (algebraMap K F) = W_min.map (algebraMap K F)
    rw [map_variableChange E VC (algebraMap K F), hC]
  let eC : ((E.baseChange F).baseChange (AlgebraicClosure F)).toAffine.Point ≃+
      ((W_min.baseChange F).baseChange (AlgebraicClosure F)).toAffine.Point :=
    ((E.baseChange F).pointEquivVariableChange (AlgebraicClosure F) CF).symm.trans
      (pointCast (congrArg (fun W : WeierstrassCurve F ↦
        (W.baseChange (AlgebraicClosure F)).toAffine) hCF))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsemi with h0 | h1
  · have hgood_F : (W_min.baseChange F).HasGoodReduction O_F :=
      ((E.algorithmicOggExponent_eq_zero_iff (R := R_v)).mp h0).baseChange R_v O_F hcomm_RO
    have _ : (W_min.baseChange F).IsIntegral O_F := by
      simpa [one_smul] using hgood_F.toIsMinimal.val_Δ_maximal.1
    have _ : ((W_min.baseChange F).integralModel O_F).IsElliptic :=
      IsElliptic.mk ((hasGoodReduction_iff_isUnit_integralModel_Δ O_F _).mp hgood_F)
    have htriv : ∀ (σ : inertiaSubgroup F) (P : E.torsionPoints K p),
        Multiplicative.toAdd (E.modPGaloisRep K p (restrictInertiaHom K v σ)) P = P := fun σ P ↦ by
      apply hmap_F_inj; rw [hmap_F_intertwine]; apply Subtype.ext; rw [coe_modPGaloisRep_apply]
      have hpQ : p • eC (hmap_F P).1 = 0 := by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp (hmap_F P).2, map_zero]
      have hfixQ := Affine.Point.map_eq_self_of_mem_inertiaSubgroup_algebraicClosure
        hp_res σ.2 (by rw [hpQ, map_zero])
      have hcomm_C : Affine.Point.map σ.1.toAlgHom (eC (hmap_F P).1) =
          eC (Affine.Point.map σ.1.toAlgHom (hmap_F P).1) := by
        dsimp [eC]; rw [map_pointCast_eq hCF σ.1.toAlgHom, map_pointEquivVariableChange_symm]
      rw [hcomm_C] at hfixQ; exact eC.injective hfixQ
    exact ⟨fun σ P _ ↦ htriv σ P, fun σ P ↦ by rw [htriv σ P, sub_self]; exact H.zero_mem⟩
  · have hmult_R := (E.algorithmicOggExponent_eq_one_iff (R := R_v)).mp h1
    have _ : W_min.IsIntegral R_v := by simpa [one_smul] using hmult_R.toIsMinimal.val_Δ_maximal.1
    have hmult_F := (hasMultiplicativeReduction_baseChange_iff R_v O_F hcomm_RO W_min).mpr hmult_R
    let L_field := unramifiedExtension F (AlgebraicClosure F) 2
    have hdeg_L : Module.finrank F L_field = 2 := finrank_unramifiedExtension (by decide : 2 ≠ 0)
    have _ : FiniteDimensional F L_field := Module.finite_of_finrank_pos (by omega)
    let _ : ValuativeRel L_field := algebraicExtensionValuativeRel F L_field
    let _ : TopologicalSpace L_field := algebraicExtensionNormedFieldTopology F L_field
    have _ : ValuativeExtension F L_field := algebraicExtension_valuativeExtension F L_field
    have _ : IsNonarchimedeanLocalField L_field :=
      finiteExtension_isNonarchimedeanLocalField F L_field
    have hunr_L : IsUnramified F L_field := isUnramified_unramifiedExtension
    have hsplit_L := hasSplitMultiplicativeReduction_baseChange_unramifiedQuadratic
      (W_min.baseChange F) hmult_F hunr_L hdeg_L
    let hmap_tot := (liftTorsionMap (p := p) eC.toAddMonoidHom).comp hmap_F
    have hpair : ∀ σ : inertiaSubgroup F,
        (∀ P ∈ H, Multiplicative.toAdd (E.modPGaloisRep K p (restrictInertiaHom K v σ)) P = P) ∧
        (∀ P : E.torsionPoints K p,
          Multiplicative.toAdd
            (E.modPGaloisRep K p (restrictInertiaHom K v σ)) P - P ∈ H) := fun σ ↦ by
      have hsq : (modPGaloisRepEnd K E p (restrictInertiaHom K v σ) - 1) ^ 2 = 0 := by
        refine sub_id_sq_eq_zero_of_intertwine hmap_tot
          ((liftTorsionMap_injective eC.injective).comp hmap_F_inj) _ _ (fun P ↦ ?_)
          (sub_id_sq_eq_zero_of_unramified_split (W_min.baseChange F) hp hp_res
            L_field hunr_L hsplit_L σ)
        apply Subtype.ext
        rw [modPGaloisRepEnd_apply, modPGaloisRepEnd_apply, coe_modPGaloisRep_apply]
        change eC (hmap_F
            (Multiplicative.toAdd (E.modPGaloisRep K p (restrictInertiaHom K v σ)) P)).1 =
          Affine.Point.map σ.1.toAlgHom (eC (hmap_F P).1)
        rw [hmap_F_intertwine, coe_modPGaloisRep_apply]; dsimp [eC]
        rw [map_pointCast_eq hCF σ.1.toAlgHom, map_pointEquivVariableChange_symm]
      have hres := unipotent_sq_eq_zero_sub_and_quot (torsionPoints_zmod_finrank E) hH_bot hH_top
        (modPGaloisRepEnd K E p (restrictInertiaHom K v σ))
        (fun x hx ↦ by rw [modPGaloisRepEnd_apply]; exact hH_inv _ x hx) hsq
      exact ⟨fun P hP ↦ by simpa [modPGaloisRepEnd_apply] using hres.1 P hP,
        fun P ↦ by simpa [modPGaloisRepEnd_apply] using hres.2 P⟩
    exact ⟨fun σ ↦ (hpair σ).1, fun σ ↦ (hpair σ).2⟩

/-- **Tame inertia triviality on a Galois-invariant `p`-torsion subgroup and its quotient**:
for a semistable prime `v ∤ p` of an elliptic curve `E / ℚ` (`f_v(E) ≤ 1`) and a nontrivial proper
`Gal(ℚ̄/ℚ)`-invariant subgroup `H ⊂ E[p]`, every element of the local inertia group `I_v` acts
trivially both on `H` and on `E[p] / H`. -/
theorem tame_inertia_trivial_on_galoisInvariant_subgroup
    [DecidableEq (AlgebraicClosure ℚ)]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : ℕ} (hp : p.Prime)
    {H : AddSubgroup (E.torsionPoints ℚ p)} (hH_bot : H ≠ ⊥) (hH_top : H ≠ ⊤)
    (hH_inv : ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ P ∈ H,
      Multiplicative.toAdd (E.modPGaloisRep ℚ p σ) P ∈ H)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (hvp : (p : 𝓞 ℚ) ∉ v.asIdeal)
    (hsemi : E.algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤ 1) :
    (∀ σ : TauCeti.inertiaSubgroup (v.adicCompletion ℚ), ∀ P ∈ H,
      Multiplicative.toAdd
        (E.modPGaloisRep ℚ p (WeierstrassCurve.restrictInertiaHom ℚ v σ)) P = P) ∧
    (∀ σ : TauCeti.inertiaSubgroup (v.adicCompletion ℚ), ∀ P : E.torsionPoints ℚ p,
      Multiplicative.toAdd
        (E.modPGaloisRep ℚ p (WeierstrassCurve.restrictInertiaHom ℚ v σ)) P - P ∈ H) :=
  tame_inertia_trivial_on_galoisInvariant_subgroup_nf E hp hH_bot hH_top hH_inv v hvp hsemi

/-! ### Section 3: Global Minkowski descent for unramified mod-`p` torsion characters -/

private lemma exists_char_of_finrank_eq_one {G k W : Type*} [Group G] [Field k] [AddCommGroup W]
    [Module k W] (hdim : Module.finrank k W = 1) (ρ : G →* Module.End k W) :
    ∃ χ : G →* kˣ, ∀ σ : G, χ σ = 1 ↔ ∀ w : W, ρ σ w = w := by
  obtain ⟨v₀, hv₀_ne, hmem⟩ := exists_basis_vec_of_finrank_eq_one hdim
  let cfun : G → k := fun σ ↦ (hmem (ρ σ v₀)).choose
  have hcfun : ∀ σ : G, cfun σ • v₀ = ρ σ v₀ := fun σ ↦ (hmem (ρ σ v₀)).choose_spec
  have hcfun_one : cfun 1 = 1 := smul_left_injective k hv₀_ne (by
    dsimp only; rw [hcfun 1, map_one, one_apply_eq_self, one_smul])
  have hcfun_mul : ∀ σ τ : G, cfun (σ * τ) = cfun σ * cfun τ := fun σ τ ↦
    smul_left_injective k hv₀_ne (by
      dsimp only
      rw [hcfun, map_mul, mul_apply_eq_comp, ← hcfun τ, map_smul, ← hcfun σ, smul_smul, mul_comm])
  have hcfun_ne : ∀ σ : G, cfun σ ≠ 0 := fun σ h0 ↦ one_ne_zero (by
    have h := hcfun_mul σ σ⁻¹; rwa [mul_inv_cancel, hcfun_one, h0, zero_mul] at h)
  refine ⟨⟨⟨fun σ ↦ Units.mk0 (cfun σ) (hcfun_ne σ), Units.ext hcfun_one⟩,
    fun σ τ ↦ Units.ext (hcfun_mul σ τ)⟩, fun σ ↦ ⟨fun h1 w ↦ ?_, fun hall ↦ Units.ext ?_⟩⟩
  · obtain ⟨a, rfl⟩ := hmem w
    rw [map_smul, ← hcfun σ, show cfun σ = 1 from congrArg Units.val h1, one_smul]
  · exact smul_left_injective k hv₀_ne ((hcfun σ).trans ((hall v₀).trans (one_smul k v₀).symm))

private lemma ramificationIdx_eq_one_of_inertia_fixes_adicCompletion
    {K K_sub : Type} [Field K] [NumberField K] [Field K_sub] [NumberField K_sub]
    [Algebra K K_sub] [Normal K K_sub] (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 K_sub)) [w.asIdeal.LiesOver v.asIdeal]
    {π : 𝓞 K} (hπ_ne : π ≠ 0) (hv_span : v.asIdeal = Ideal.span {π})
    (hfix_I : ∀ (σ : inertiaSubgroup (v.adicCompletion K)) (x : K_sub)
      (e_w : w.adicCompletion K_sub →+* AlgebraicClosure (v.adicCompletion K)),
      e_w.comp (HeightOneSpectrum.adicCompletionExtension (R := 𝓞 K) K (B := 𝓞 K_sub) K_sub v w) =
        algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K)) →
      σ.1.toAlgHom (e_w (algebraMap K_sub (w.adicCompletion K_sub) x)) =
        e_w (algebraMap K_sub (w.adicCompletion K_sub) x)) :
    v.asIdeal.ramificationIdx' w.asIdeal = 1 := by
  let F := v.adicCompletion K; let L := w.adicCompletion K_sub
  let _ : Algebra F L := HeightOneSpectrum.adicCompletionExtensionAlgebra
    (R := 𝓞 K) K (B := 𝓞 K_sub) K_sub v w
  have he_pos : 0 < v.asIdeal.ramificationIdx' w.asIdeal := by
    have hne0 : Ideal.map (algebraMap (𝓞 K) (𝓞 K_sub)) v.asIdeal ≠ ⊥ := by
      rw [ne_eq, Ideal.map_eq_bot_iff_of_injective
        (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 K_sub))]; exact v.ne_bot
    exact Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero hne0 w.isPrime
      (Ideal.map_le_iff_le_comap.mpr (Ideal.LiesOver.over (P := w.asIdeal) (p := v.asIdeal)).le))
  have hVE : ValuativeExtension F L :=
    { vle_iff_vle := fun {x y} ↦ by
        rw [Valuation.vle_iff_le (Valued.v (R := L)), Valuation.vle_iff_le (Valued.v (R := F)),
          HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra
            (R := 𝓞 K) K (B := 𝓞 K_sub) K_sub v w,
          HeightOneSpectrum.valued_adicCompletionExtension,
          HeightOneSpectrum.valued_adicCompletionExtension]
        exact pow_le_pow_iff_left₀ zero_le zero_le he_pos.ne' }
  have _ : FiniteDimensional F L := by
    have _ : IsGalois K K_sub := ⟨⟩
    have hcard := HeightOneSpectrum.card_stabilizer_eq_finrank_adicCompletion v w
    exact Module.finite_of_finrank_pos (by rw [← hcard]; exact Nat.card_pos)
  have hTF_FL : Module.IsTorsionFree F L := Module.IsTorsionFree.of_smul_eq_zero fun {c x} h ↦ by
    rw [Algebra.smul_def, mul_eq_zero] at h; exact h.imp (map_eq_zero (algebraMap F L)).mp id
  let e_w : L →ₐ[F] AlgebraicClosure F :=
    @IsAlgClosed.lift (AlgebraicClosure F) _ _ F _ _ L _ _ _ _ hTF_FL inferInstance
      (Algebra.IsAlgebraic.of_finite F L)
  let E_v : IntermediateField F (AlgebraicClosure F) := e_w.fieldRange
  let e_w_equiv : L ≃ₐ[F] E_v := AlgEquiv.ofInjectiveField e_w
  have _ : FiniteDimensional F E_v := Module.Finite.equiv e_w_equiv.toLinearEquiv
  let _ : ValuativeRel E_v := algebraicExtensionValuativeRel F E_v
  let _ : TopologicalSpace E_v := algebraicExtensionNormedFieldTopology F E_v
  have _ : ValuativeExtension F E_v := algebraicExtension_valuativeExtension F E_v
  have _ : IsNonarchimedeanLocalField E_v := finiteExtension_isNonarchimedeanLocalField F E_v
  have hI_fix_Ev : inertiaSubgroup F ≤ E_v.fixingSubgroup := by
    intro σ hσ; refine (IntermediateField.mem_fixingSubgroup_iff E_v σ).mpr ?_
    let S_span : Submodule F L := Submodule.span F (Set.range (algebraMap K_sub L))
    have hS_closed : IsClosed (S_span : Set L) := by
      let N_F : NontriviallyNormedField F := normalizedNontriviallyNormedField F
      have hcs : @CompleteSpace F N_F.toUniformSpace := normalizedNormedField_completeSpace F
      have hsmul : @ContinuousSMul F L _ N_F.toUniformSpace.toTopologicalSpace _ := by
        have htop : N_F.toUniformSpace.toTopologicalSpace =
            (HeightOneSpectrum.adicCompletion.instUniformSpace K v).toTopologicalSpace :=
          normalizedNormedField_topology_eq F
        rw [htop]
        refine ⟨?_⟩
        have hcont_ext := HeightOneSpectrum.continuous_adicCompletionExtension
          (R := 𝓞 K) K (B := 𝓞 K_sub) K_sub v w
        have hsmul_eq : (fun p : F × L ↦ p.1 • p.2) =
            (fun p : F × L ↦ (HeightOneSpectrum.adicCompletionExtension
              (R := 𝓞 K) K (B := 𝓞 K_sub) K_sub v w p.1) * p.2) := by
          ext ⟨c, y⟩
          rw [Algebra.smul_def, HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
        rw [hsmul_eq]
        exact (hcont_ext.comp continuous_fst).mul continuous_snd
      exact @Submodule.isClosed_of_finiteDimensional F L N_F hcs _ _ _ _ hsmul _ S_span _
    have hS_top : S_span = ⊤ := Submodule.ext fun y ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
      have hcl := ((HeightOneSpectrum.denseRange_algebraMap K_sub w).mono
        Submodule.subset_span : Dense (S_span : Set L)).closure_eq
      rw [hS_closed.closure_eq] at hcl; exact (Set.ext_iff.mp hcl y).mpr trivial⟩
    have hew_comp : e_w.toRingHom.comp (HeightOneSpectrum.adicCompletionExtension
        (R := 𝓞 K) K (B := 𝓞 K_sub) K_sub v w) = algebraMap F (AlgebraicClosure F) := by
      ext z; rw [RingHom.comp_apply, ← HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
      exact e_w.commutes z
    let σA : AlgebraicClosure F →ₐ[F] AlgebraicClosure F := σ.toAlgHom
    have hfix_all : ∀ y : L, σA (e_w.toRingHom y) = e_w.toRingHom y := fun y ↦ by
      have hy : y ∈ S_span := hS_top ▸ trivial
      induction hy using Submodule.span_induction with
      | mem a ha => obtain ⟨x, rfl⟩ := ha; exact hfix_I ⟨σ, hσ⟩ x e_w.toRingHom hew_comp
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
      | smul c a _ ha =>
        change σA (e_w (c • a)) = e_w (c • a); change σA (e_w a) = e_w a at ha
        rw [Algebra.smul_def, map_mul, e_w.commutes, map_mul, σA.commutes, ha]
    rintro z ⟨y, rfl⟩; exact hfix_all y
  have he1_L : ramificationIndex F L = 1 :=
    (@ramificationIndex_eq_of_algEquiv F L _ _ _ _ _ _ _ _ _ hVE E_v _ _ _ _ _ _ e_w_equiv).trans
      ((inertiaSubgroup_le_fixingSubgroup_iff E_v).mp hI_fix_Ev).ramificationIndex_eq_one
  let πK : K := algebraMap (𝓞 K) K π
  have hπK_ne : πK ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hπ_ne
  let πK_sub : K_sub := algebraMap K K_sub πK
  have hπKs_ne : πK_sub ≠ 0 := (map_ne_zero_iff _ (algebraMap K K_sub).injective).mpr hπK_ne
  let uπ_F : Fˣ := Units.mk0 (algebraMap K F πK)
    ((map_ne_zero_iff _ (algebraMap K F).injective).mpr hπK_ne)
  have hvπ : v.valuation K πK = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_apply,
      HeightOneSpectrum.intValuationDef_if_neg _ hπ_ne, ← hv_span]
    have hirr : Irreducible (Associates.mk v.asIdeal) := Associates.irreducible_mk.mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mpr
        (Ideal.prime_of_isPrime v.ne_bot v.isPrime))
    rw [Associates.factors_self hirr, Associates.count_some hirr]; simp
  have hmap_π : HeightOneSpectrum.adicCompletionExtension
      (R := 𝓞 K) K (B := 𝓞 K_sub) K_sub v w (algebraMap K F πK) = algebraMap K_sub L πK_sub := by
    have h := HeightOneSpectrum.adicCompletionExtension_algebraMap
      (R := 𝓞 K) K (B := 𝓞 K_sub) K_sub v w π
    have hL : algebraMap (𝓞 K) F π = algebraMap K F πK := IsScalarTower.algebraMap_apply (𝓞 K) K F π
    have hR : algebraMap (𝓞 K_sub) L (algebraMap (𝓞 K) (𝓞 K_sub) π) =
        algebraMap K_sub L πK_sub := by
      rw [IsScalarTower.algebraMap_apply (𝓞 K_sub) K_sub L,
        ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 K_sub) K_sub,
        IsScalarTower.algebraMap_apply (𝓞 K) K K_sub]
    rw [← hL, ← hR]; exact h
  have hord_w : (w.valuation K_sub).ord πK_sub = 1 := by
    have hord_F : Multiplicative.toAdd (normalizedValuation F uπ_F) = 1 := by
      rw [toAdd_normalizedValuation_adicCompletion_algebraMap v hπK_ne, Valuation.ord_def, hvπ]
      simp
    have hL := @toAdd_normalizedValuation_algebraMap F L _ _ _ _ _ _ _ _ _ hVE uπ_F
    rw [he1_L, hord_F, Nat.cast_one, one_mul] at hL
    have hcomm_u : Units.map (algebraMap F L : F →* L) uπ_F =
        Units.mk0 (algebraMap K_sub L πK_sub)
          ((map_ne_zero_iff _ (algebraMap K_sub L).injective).mpr hπKs_ne) := by
      apply Units.ext; simp only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_mk0, uπ_F]
      rw [HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]; exact hmap_π
    rwa [hcomm_u, toAdd_normalizedValuation_adicCompletion_algebraMap w hπKs_ne] at hL
  have hw_eq : w.valuation K_sub πK_sub =
      (v.valuation K πK) ^ v.asIdeal.ramificationIdx' w.asIdeal := by
    have h1 := HeightOneSpectrum.valued_adicCompletionExtension
      (R := 𝓞 K) K (B := 𝓞 K_sub) K_sub v w (algebraMap K F πK)
    have h2 : Valued.v (algebraMap K_sub L πK_sub) = w.valuation K_sub πK_sub :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w πK_sub
    have h3 : Valued.v (algebraMap K F πK) = v.valuation K πK :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v πK
    rw [hmap_π, h2, h3] at h1; exact h1
  have hexp :
      WithZero.exp (-(v.asIdeal.ramificationIdx' w.asIdeal : ℤ)) = WithZero.exp (-1 : ℤ) := by
    have h1 : w.valuation K_sub πK_sub = WithZero.exp (-(1 : ℤ)) := by
      rw [← hord_w, Valuation.ord_def, neg_neg]
      exact (WithZero.exp_log (by rw [map_ne_zero]; exact hπKs_ne)).symm
    rw [hvπ, ← WithZero.exp_nsmul] at hw_eq; simpa [smul_eq_mul] using hw_eq.symm.trans h1
  have hneg : -(v.asIdeal.ramificationIdx' w.asIdeal : ℤ) = -1 := WithZero.exp_injective hexp; omega

private noncomputable def adicCompletionAlgClosureLiftRingHom {K : Type u} [Field K]
    [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    AlgebraicClosure K →+* AlgebraicClosure (v.adicCompletion K) :=
  (IsAlgClosed.lift (R := K) (S := AlgebraicClosure K)
    (M := AlgebraicClosure (v.adicCompletion K))).toRingHom

private lemma adicCompletionAlgClosureLiftRingHom_commutes {K : Type u} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (σ : inertiaSubgroup (v.adicCompletion K))
    (x : AlgebraicClosure K) :
    adicCompletionAlgClosureLiftRingHom v
        ((restrictInertiaHom K v σ).toAlgHom x) =
      σ.1.toAlgHom (adicCompletionAlgClosureLiftRingHom v x) :=
  restrictInertiaHom_commutes K v σ x

private lemma global_char_trivial_of_factor_finite_of_forall_inertia_trivial
    {G : Type*} [Group G] (M : IntermediateField ℚ (AlgebraicClosure ℚ))
    [FiniteDimensional ℚ M] [Normal ℚ M] (χ : Field.absoluteGaloisGroup ℚ →* G)
    (hfac : ∀ σ : Field.absoluteGaloisGroup ℚ,
      (σ : Gal(AlgebraicClosure ℚ/ℚ)) ∈ M.fixingSubgroup → χ σ = 1)
    (hinert : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (σ : inertiaSubgroup (v.adicCompletion ℚ)),
      χ (restrictInertiaHom ℚ v σ) = 1) : ∀ σ : Field.absoluteGaloisGroup ℚ, χ σ = 1 := by
  have _ : IsGalois ℚ M := ⟨⟩
  let resM : Field.absoluteGaloisGroup ℚ →* Gal(M/ℚ) := AlgEquiv.restrictNormalHom M
  have hres_surj : Function.Surjective resM :=
    AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := M) (E := AlgebraicClosure ℚ)
  have hres_ker : resM.ker ≤ χ.ker := fun σ hσ ↦ MonoidHom.mem_ker.mpr <| hfac σ <|
    (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx ↦ by
      have hcomm := σ.restrictNormal_commutes M ⟨x, hx⟩
      have h1 : σ.restrictNormal M = 1 := MonoidHom.mem_ker.mp hσ
      rw [h1, AlgEquiv.one_apply] at hcomm; exact hcomm.symm
  let χM : Gal(M/ℚ) →* G :=
    { toFun := fun τ ↦ χ (hres_surj τ).choose
      map_one' := MonoidHom.mem_ker.mp (hres_ker (MonoidHom.mem_ker.mpr (hres_surj 1).choose_spec))
      map_mul' := fun τ₁ τ₂ ↦ by
        have hdiff : (hres_surj (τ₁ * τ₂)).choose *
            ((hres_surj τ₁).choose * (hres_surj τ₂).choose)⁻¹ ∈ resM.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, (hres_surj (τ₁ * τ₂)).choose_spec,
            (hres_surj τ₁).choose_spec, (hres_surj τ₂).choose_spec, mul_inv_cancel]
        have h0 := MonoidHom.mem_ker.mp (hres_ker hdiff)
        rw [map_mul, map_inv, map_mul, mul_inv_eq_one] at h0; exact h0 }
  have hχM_res : ∀ σ : Field.absoluteGaloisGroup ℚ, χM (resM σ) = χ σ := fun σ ↦ by
    have hdiff : (hres_surj (resM σ)).choose * σ⁻¹ ∈ resM.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, (hres_surj (resM σ)).choose_spec, mul_inv_cancel]
    have h0 := MonoidHom.mem_ker.mp (hres_ker hdiff)
    rw [map_mul, map_inv, mul_inv_eq_one] at h0; exact h0
  let K_sub : IntermediateField ℚ M := IntermediateField.fixedField χM.ker
  have _ : FiniteDimensional ℚ K_sub :=
    Module.Finite.of_injective K_sub.val.toLinearMap K_sub.val.injective
  have _ : NumberField K_sub := ⟨⟩; have hNormK : Normal ℚ K_sub := inferInstance
  have hfin1 : Module.finrank ℚ K_sub = 1 := by
    by_contra hne1
    obtain ⟨ℓ, hℓ_mem⟩ := (NumberField.ramifiedPrimes_nonempty_iff (K := K_sub)).mpr hne1
    obtain ⟨hℓ_prime, hℓ_ram⟩ := NumberField.mem_ramifiedPrimes_iff.mp hℓ_mem
    have hnot_all : ¬ ∀ (P : Ideal (𝓞 K_sub)) [P.IsPrime],
        P.LiesOver (Ideal.span {(ℓ : ℤ)}) → P.ramificationIdx ℤ = 1 := fun hall ↦
      hℓ_ram (Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr hall)
    push Not at hnot_all; obtain ⟨P, hP_prime, hP_over, hP_ram_ne⟩ := hnot_all
    have hℓ_memP : (ℓ : 𝓞 K_sub) ∈ P := by
      have hmemZ : (ℓ : ℤ) ∈ Ideal.span {(ℓ : ℤ)} := Ideal.subset_span rfl
      rw [hP_over.over, Ideal.mem_comap] at hmemZ; simpa using hmemZ
    have hP_ne_bot : P ≠ ⊥ := fun hbot ↦
      hℓ_prime.ne_zero (Nat.cast_eq_zero.mp (Ideal.mem_bot.mp (hbot ▸ hℓ_memP)))
    let w : HeightOneSpectrum (𝓞 K_sub) := ⟨P, hP_prime, hP_ne_bot⟩
    let v_ideal : Ideal (𝓞 ℚ) := Ideal.span {(ℓ : 𝓞 ℚ)}
    have hv_prime : v_ideal.IsPrime := by
      have hirrO : Prime (ℓ : 𝓞 ℚ) := by
        have h1 : Rat.ringOfIntegersEquiv.toMulEquiv (ℓ : 𝓞 ℚ) = (ℓ : ℤ) := by simp
        rw [← MulEquiv.prime_iff Rat.ringOfIntegersEquiv.toMulEquiv, h1]
        exact Nat.prime_iff_prime_int.mp hℓ_prime
      exact (Ideal.span_singleton_prime hirrO.ne_zero).mpr hirrO
    have hv_ne_bot : v_ideal ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hℓ_prime.ne_zero
    let v : HeightOneSpectrum (𝓞 ℚ) := ⟨v_ideal, hv_prime, hv_ne_bot⟩
    have hw_over_v : w.asIdeal.LiesOver v.asIdeal := ⟨v.isMaximal.eq_of_le
      (hP_prime.comap _).ne_top
      (by rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]; simpa using hℓ_memP)⟩
    have hram_v : v.asIdeal.ramificationIdx' w.asIdeal = 1 := by
      refine ramificationIdx_eq_one_of_inertia_fixes_adicCompletion v w
        (Nat.cast_ne_zero.mpr hℓ_prime.ne_zero) rfl fun σ x e_w _ ↦ ?_
      let F := v.adicCompletion ℚ; let L := w.adicCompletion K_sub
      let ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure F :=
        RingHom.toRatAlgHom (adicCompletionAlgClosureLiftRingHom v)
      let j₁ : K_sub →ₐ[ℚ] AlgebraicClosure F := RingHom.toRatAlgHom (e_w.comp (algebraMap K_sub L))
      let j₂ : K_sub →ₐ[ℚ] AlgebraicClosure F := ι.comp (M.val.comp K_sub.val)
      have hsplits : ((minpoly ℚ x).map (algebraMap ℚ K_sub)).Splits := hNormK.splits x
      obtain ⟨y, hy⟩ : ∃ y : K_sub, j₂ y = j₁ x := by
        have hmem_roots : j₁ x ∈
            (((minpoly ℚ x).map (algebraMap ℚ K_sub)).map j₂.toRingHom).roots := by
          rw [Polynomial.mem_roots ((Polynomial.map_ne_zero_iff j₂.injective).mpr
            ((Polynomial.map_ne_zero_iff (algebraMap ℚ K_sub).injective).mpr
              (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)))),
            Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_map]
          have hcomp2 : j₂.toRingHom.comp (algebraMap ℚ K_sub) =
              algebraMap ℚ (AlgebraicClosure F) := j₂.comp_algebraMap
          rw [hcomp2, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply,
            minpoly.aeval, map_zero]
        have hroots_eq := Polynomial.roots_map_of_injective_of_card_eq_natDegree
          (f := j₂.toRingHom) j₂.injective (Polynomial.splits_iff_card_roots.mp hsplits)
        rw [← hroots_eq, Multiset.mem_map] at hmem_roots
        obtain ⟨y, _, hy⟩ := hmem_roots; exact ⟨y, hy⟩
      let σF : Gal(AlgebraicClosure F/F) := σ.1
      change σF (j₁ x) = j₁ x; rw [← hy]
      let τg : Field.absoluteGaloisGroup ℚ := restrictInertiaHom ℚ v σ
      have hres_mem : resM τg ∈ χM.ker := by rw [MonoidHom.mem_ker, hχM_res, hinert v σ]
      have hy_fix : τg.restrictNormal M y.1 = y.1 := y.2 ⟨resM τg, hres_mem⟩
      have hfix_y_bar : τg.toAlgHom (M.val y.1) = M.val y.1 := by
        have hcomm := τg.restrictNormal_commutes M y.1
        rw [hy_fix] at hcomm
        exact hcomm.symm
      have hcomm_I := (adicCompletionAlgClosureLiftRingHom_commutes v σ (M.val y.1)).symm
      exact hcomm_I.trans (congrArg (adicCompletionAlgClosureLiftRingHom v) hfix_y_bar)
    have hram_Z : P.ramificationIdx ℤ = v.asIdeal.ramificationIdx' w.asIdeal := by
      have hmap_eq : Ideal.map (algebraMap ℤ (𝓞 K_sub)) (Ideal.span {(ℓ : ℤ)}) =
          Ideal.map (algebraMap (𝓞 ℚ) (𝓞 K_sub)) v.asIdeal := by
        change Ideal.map (algebraMap ℤ (𝓞 K_sub)) (Ideal.span {(ℓ : ℤ)}) =
          Ideal.map (algebraMap (𝓞 ℚ) (𝓞 K_sub)) (Ideal.span {(ℓ : 𝓞 ℚ)})
        rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
          map_natCast, map_natCast]
      have hne0 : Ideal.map (algebraMap ℤ (𝓞 K_sub)) (Ideal.span {(ℓ : ℤ)}) ≠ ⊥ := by
        rw [Ideal.map_span, Set.image_singleton, map_natCast, ne_eq, Ideal.span_singleton_eq_bot]
        exact Nat.cast_ne_zero.mpr hℓ_prime.ne_zero
      rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot,
        Ideal.IsDedekindDomain.ramificationIdx_eq_factors_count (Ideal.span {(ℓ : ℤ)}) P hne0,
        Ideal.IsDedekindDomain.ramificationIdx_eq_factors_count v.asIdeal w.asIdeal
          (hmap_eq ▸ hne0), hmap_eq]
    exact hP_ram_ne (hram_Z.trans hram_v)
  have hker_top : χM.ker = ⊤ := by
    have hcard_ker : Nat.card χM.ker = Nat.card Gal(M/ℚ) := by
      rw [← IntermediateField.finrank_fixedField_eq_card χM.ker, IsGalois.card_aut_eq_finrank ℚ M]
      change Module.finrank K_sub M = Module.finrank ℚ M
      have := Module.finrank_mul_finrank ℚ K_sub M; rw [hfin1, one_mul] at this; exact this
    exact Subgroup.eq_top_of_card_eq χM.ker (by simpa [Nat.card_eq_fintype_card] using hcard_ker)
  intro σ; rw [← hχM_res σ]; exact MonoidHom.mem_ker.mp (hker_top ▸ trivial)

/-- **Global Minkowski descent for unramified mod-`p` torsion characters**: if a nontrivial proper
`Gal(ℚ̄/ℚ)`-invariant subgroup `H ⊂ E[p]` has trivial inertia action on `H` at every finite prime
(or on `E[p] / H` at every finite prime), then `Gal(ℚ̄/ℚ)` acts globally trivially on `H`
(respectively on `E[p] / H`). -/
theorem global_trivial_on_sub_or_quot_of_forall_inertia_trivial
    [DecidableEq (AlgebraicClosure ℚ)]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : ℕ} (hp : p.Prime)
    {H : AddSubgroup (E.torsionPoints ℚ p)} (hH_bot : H ≠ ⊥) (hH_top : H ≠ ⊤)
    (hH_inv : ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ P ∈ H,
      Multiplicative.toAdd (E.modPGaloisRep ℚ p σ) P ∈ H)
    (hinert :
      (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
        ∀ σ : TauCeti.inertiaSubgroup (v.adicCompletion ℚ), ∀ P ∈ H,
          Multiplicative.toAdd
            (E.modPGaloisRep ℚ p (WeierstrassCurve.restrictInertiaHom ℚ v σ)) P = P) ∨
      (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
        ∀ σ : TauCeti.inertiaSubgroup (v.adicCompletion ℚ), ∀ P : E.torsionPoints ℚ p,
          Multiplicative.toAdd
            (E.modPGaloisRep ℚ p (WeierstrassCurve.restrictInertiaHom ℚ v σ)) P - P ∈ H)) :
    (∀ σ : Field.absoluteGaloisGroup ℚ, ∀ P ∈ H,
      Multiplicative.toAdd (E.modPGaloisRep ℚ p σ) P = P) ∨
    (∀ σ : Field.absoluteGaloisGroup ℚ, ∀ P : E.torsionPoints ℚ p,
      Multiplicative.toAdd (E.modPGaloisRep ℚ p σ) P - P ∈ H) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hdim : Module.finrank (ZMod p) (E.torsionPoints ℚ p) = 2 := torsionPoints_zmod_finrank E
  let S := addSubgroupToZModSubmodule (p := p) H
  have hS_dim : Module.finrank (ZMod p) S = 1 :=
    finrank_addSubgroupToZModSubmodule_eq_one hdim hH_bot hH_top
  have hQ_dim : Module.finrank (ZMod p) (E.torsionPoints ℚ p ⧸ S) = 1 := by
    have _ : FiniteDimensional (ZMod p) (E.torsionPoints ℚ p) :=
      Module.finite_of_finrank_pos (by omega)
    have := Submodule.finrank_quotient_add_finrank S; omega
  let M_div : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.map (separableClosure ℚ (AlgebraicClosure ℚ)).val (E.divisionField p)
  have _ : FiniteDimensional ℚ (E.divisionField p) := finiteDimensional_divisionField E p
  have _ : FiniteDimensional ℚ M_div := Module.Finite.equiv
    (IntermediateField.equivMap (E.divisionField p)
      (separableClosure ℚ (AlgebraicClosure ℚ)).val).toLinearEquiv
  let M : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.normalClosure ℚ M_div (AlgebraicClosure ℚ)
  have _ : FiniteDimensional ℚ M := normalClosure.is_finiteDimensional ℚ M_div (AlgebraicClosure ℚ)
  have _ : Normal ℚ M := normalClosure.normal ℚ M_div (AlgebraicClosure ℚ)
  have hfix_triv : ∀ σ : Field.absoluteGaloisGroup ℚ,
      (σ : Gal(AlgebraicClosure ℚ/ℚ)) ∈ M.fixingSubgroup → E.modPGaloisRep ℚ p σ = 1 := by
    intro σ hσ; let _ : DecidableEq M := Classical.decEq _
    let hmap : AddSubgroup.torsionBy (E.baseChange M).toAffine.Point (p : ℤ) →+
        E.torsionPoints ℚ p := liftTorsionMap (Affine.Point.map (W' := E.toAffine) M.val)
    have hmap_inj : Function.Injective hmap :=
      liftTorsionMap_injective (Affine.Point.map_injective (W' := E.toAffine) M.val)
    have hcard_Ω := natCard_torsionPoints_eq E hp.ne_zero
    have hcard_M :=
      natCard_torsionBy_of_divisionField_map_le E hp M (IntermediateField.le_normalClosure M_div)
    have _ : Finite (E.torsionPoints ℚ p) :=
      Nat.finite_of_card_ne_zero (by rw [hcard_Ω]; exact pow_ne_zero 2 hp.ne_zero)
    have _ : Finite (AddSubgroup.torsionBy (E.baseChange M).toAffine.Point (p : ℤ)) :=
      Nat.finite_of_card_ne_zero (by rw [hcard_M]; exact pow_ne_zero 2 hp.ne_zero)
    apply Multiplicative.toAdd.injective; apply AddEquiv.ext; intro P
    obtain ⟨Q, rfl⟩ := (hmap_inj.bijective_of_nat_card_le (by rw [hcard_M, hcard_Ω])).2 P
    apply Subtype.ext; rw [coe_modPGaloisRep_apply, toAdd_one, AddAut.zero_apply]
    change Affine.Point.map (W' := E.toAffine) σ.toAlgHom
        (Affine.Point.map (W' := E.toAffine) M.val Q.1) =
      Affine.Point.map (W' := E.toAffine) M.val Q.1
    rw [Affine.Point.map_map]
    have hcomp : σ.toAlgHom.comp M.val = M.val := by
      ext x; exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ x.1 x.2
    rw [hcomp]
  have hS_inv : ∀ σ : Field.absoluteGaloisGroup ℚ,
      S ≤ Submodule.comap (modPGaloisRepEnd ℚ E p σ) S := fun σ x hx ↦ by
    rw [Submodule.mem_comap, modPGaloisRepEnd_apply]; exact hH_inv σ x hx
  rcases hinert with hsub | hquot
  · left
    let ρS : Field.absoluteGaloisGroup ℚ →* Module.End (ZMod p) S :=
      { toFun := fun σ ↦ (modPGaloisRepEnd ℚ E p σ).restrict (hS_inv σ)
        map_one' := by ext ⟨x, hx⟩; simp
        map_mul' := fun σ τ ↦ by ext ⟨x, hx⟩; simp [mul_apply_eq_comp] }
    obtain ⟨χ, hχ⟩ := exists_char_of_finrank_eq_one hS_dim ρS
    have hχ_all := global_char_trivial_of_factor_finite_of_forall_inertia_trivial M χ
      (fun σ hσ ↦ (hχ σ).mpr fun ⟨P, hP⟩ ↦ Subtype.ext (by
        change modPGaloisRepEnd ℚ E p σ P = P
        rw [modPGaloisRepEnd_apply, hfix_triv σ hσ, toAdd_one, AddAut.zero_apply]))
      (fun v σ ↦ (hχ _).mpr fun ⟨P, hP⟩ ↦ Subtype.ext (by
        change modPGaloisRepEnd ℚ E p (restrictInertiaHom ℚ v σ) P = P
        rw [modPGaloisRepEnd_apply]; exact hsub v σ P hP))
    intro σ P hP
    simpa [ρS, modPGaloisRepEnd_apply] using congrArg Subtype.val ((hχ σ).mp (hχ_all σ) ⟨P, hP⟩)
  · right
    let ρQ : Field.absoluteGaloisGroup ℚ →* Module.End (ZMod p) (E.torsionPoints ℚ p ⧸ S) :=
      { toFun := fun σ ↦ S.mapQ S (modPGaloisRepEnd ℚ E p σ) (hS_inv σ)
        map_one' := by ext x; simp
        map_mul' := fun σ τ ↦ by ext x; simp [mul_apply_eq_comp] }
    obtain ⟨χ, hχ⟩ := exists_char_of_finrank_eq_one hQ_dim ρQ
    have hχ_all := global_char_trivial_of_factor_finite_of_forall_inertia_trivial M χ
      (fun σ hσ ↦ (hχ σ).mpr fun q ↦ by
        obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective S q
        change (S.mapQ S (modPGaloisRepEnd ℚ E p σ) (hS_inv σ)) (Submodule.Quotient.mk P) =
          Submodule.Quotient.mk P
        rw [Submodule.mapQ_apply, modPGaloisRepEnd_apply, hfix_triv σ hσ, toAdd_one,
          AddAut.zero_apply])
      (fun v σ ↦ (hχ _).mpr fun q ↦ by
        obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective S q
        change (S.mapQ S (modPGaloisRepEnd ℚ E p (restrictInertiaHom ℚ v σ)) (hS_inv _))
          (Submodule.Quotient.mk P) = Submodule.Quotient.mk P
        rw [Submodule.mapQ_apply]
        exact (Submodule.Quotient.eq S).mpr (by rw [modPGaloisRepEnd_apply]; exact hquot v σ P))
    intro σ P
    have h1 := (hχ σ).mp (hχ_all σ) (Submodule.Quotient.mk P)
    change (S.mapQ S (modPGaloisRepEnd ℚ E p σ) (hS_inv σ)) (Submodule.Quotient.mk P) =
      Submodule.Quotient.mk P at h1
    rw [Submodule.mapQ_apply] at h1
    simpa [S, addSubgroupToZModSubmodule, modPGaloisRepEnd_apply] using
      (Submodule.Quotient.eq S).mp h1

end PaperLib.NumberTheory
