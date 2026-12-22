module

public import PaperLib.AlgebraicGeometry.Singularity.InvertiblePolynomial
public import PaperLib.AlgebraicGeometry.SingularityTheory.WeightedJacobian

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# General Monomial-Basis Infrastructure for Invertible Milnor Algebras

Reusable infrastructure for constructing monomial `Module.Basis` objects on polynomial Milnor
algebras `MvPolynomial.MilnorAlgebra` and weighted-homogeneous Jacobian pieces
`MvPolynomial.weightedJacobianPiece`, transporting bases across variable renamings and matrix
transposition, and proving linear independence via confluent monomial-projection functionals.

## Main declarations

- `MvPolynomial.prod_X_pow_eq_monomial_equivFun`, `MvPolynomial.monomial_equivFun_mul_X_pow`.
- `MvPolynomial.milnorRenameAlgEquiv`, `MvPolynomial.milnorRenameAlgEquiv_mkMilnor`,
  `MvPolynomial.milnorRenameAlgEquiv_symm_mkMilnor`.
- `MvPolynomial.milnorCongrAlgEquiv`, `MvPolynomial.milnorCongrAlgEquiv_mkMilnor`,
  `MvPolynomial.milnorCongrAlgEquiv_symm_mkMilnor`.
- `MvPolynomial.weightedJacobianPiece_eq_span_of_monomialBasis`,
  `MvPolynomial.monomialWeightedJacobianBasis`,
  `MvPolynomial.coe_monomialWeightedJacobianBasis_apply`,
  `MvPolynomial.finrank_weightedJacobianPiece_of_monomialBasis`.
- `MvPolynomial.linearIndependent_mkMilnor_of_monomialProj`.
- `MvPolynomial.transposeMonomialMilnorBasis`,
  `MvPolynomial.transposeMonomialMilnorBasis_apply`.
- `MvPolynomial.brieskorn23_monomialWeightedJacobian_witness`.

## References

* Alexander Belavin, Vladimir Belavin, Gleb Koshevoy, *Periods of the multiple
  Berglund–Hübsch–Krawitz mirrors*, arXiv:2012.03320 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace MvPolynomial

open scoped Matrix

section MonomialEncoding

/-- Identification of the monomial product $\prod_{i \in \sigma} X_i^{\mu_i}$ with
`monomial (Finsupp.equivFunOnFinite.symm μ) 1` on any finite variable type $\sigma$. -/
theorem prod_X_pow_eq_monomial_equivFun {K σ : Type*} [CommSemiring K] [Fintype σ]
    (μ : σ → ℕ) :
    (∏ i : σ, (X i : MvPolynomial σ K) ^ μ i) =
      monomial (Finsupp.equivFunOnFinite.symm μ) 1 := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
    (fun _ _ ↦ pow_zero _)]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Finsupp.equivFunOnFinite_symm_apply_apply]

/-- Multiplying a unit-coefficient monomial by a single variable power $X_i^e$ adds $e$ at
coordinate $i$ of its exponent tuple. -/
theorem monomial_equivFun_mul_X_pow {K σ : Type*} [CommSemiring K] [Finite σ] [DecidableEq σ]
    (ν : σ → ℕ) (i : σ) (e : ℕ) :
    (monomial (Finsupp.equivFunOnFinite.symm ν) (1 : K)) * X i ^ e =
      monomial (Finsupp.equivFunOnFinite.symm fun k ↦ ν k + if k = i then e else 0) 1 := by
  classical
  let _ := Fintype.ofFinite σ
  rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  congr 2; ext k
  simp [Finsupp.single_apply, eq_comm]

end MonomialEncoding

section RenameAndCongr

/-- Canonical $K$-algebra isomorphism $M(f) \simeq_K M(\mathrm{rename}\;e\;f)$ induced by a
bijection of variable index sets $e : \sigma \simeq \tau$. -/
noncomputable def milnorRenameAlgEquiv {K σ τ : Type*} [CommRing K] (e : σ ≃ τ)
    (f : MvPolynomial σ K) : MilnorAlgebra f ≃ₐ[K] MilnorAlgebra (rename e f) := by
  have hfwd : ∀ i : σ, (rename e) (pderiv i f) ∈ jacobianIdeal (rename e f) := fun i ↦ by
    rw [← pderiv_rename e.injective]
    exact RingTheory.derivation_mem_jacobianIdeal (MvPolynomial.pderiv (R := K)) _ (e i)
  have hbwd : ∀ j : τ, (rename e.symm) (pderiv j (rename e f)) ∈ jacobianIdeal f := fun j ↦ by
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [pderiv_rename e.injective, rename_rename, Equiv.symm_comp_self, rename_id_apply]
    exact RingTheory.derivation_mem_jacobianIdeal (MvPolynomial.pderiv (R := K)) f i
  refine AlgEquiv.ofAlgHom (steenbrinkRestrictionMap f (rename e f) (rename e) hfwd)
    (steenbrinkRestrictionMap (rename e f) f (rename e.symm) hbwd)
    (RingTheory.milnorAlgebra_algHom_ext (algHom_ext fun j ↦ by simp))
    (RingTheory.milnorAlgebra_algHom_ext (algHom_ext fun i ↦ by simp))

/-- Action of `MvPolynomial.milnorRenameAlgEquiv` on quotient classes `mkMilnor f p`. -/
@[simp, grind =]
theorem milnorRenameAlgEquiv_mkMilnor {K σ τ : Type*} [CommRing K] (e : σ ≃ τ)
    (f p : MvPolynomial σ K) :
    milnorRenameAlgEquiv e f (mkMilnor f p) = mkMilnor (rename e f) (rename e p) :=
  steenbrinkRestrictionMap_mkMilnor _ _ _ _ p

/-- Action of `(MvPolynomial.milnorRenameAlgEquiv e f).symm` on quotient classes. -/
@[simp]
theorem milnorRenameAlgEquiv_symm_mkMilnor {K σ τ : Type*} [CommRing K] (e : σ ≃ τ)
    (f : MvPolynomial σ K) (q : MvPolynomial τ K) :
    (milnorRenameAlgEquiv e f).symm (mkMilnor (rename e f) q) = mkMilnor f (rename e.symm q) :=
  steenbrinkRestrictionMap_mkMilnor _ _ _ _ q

/-- Congruence $K$-algebra isomorphism $M(f) \simeq_K M(g)$ induced by $f = g$. -/
noncomputable def milnorCongrAlgEquiv {K σ : Type*} [CommRing K]
    {f g : MvPolynomial σ K} (h : f = g) : MilnorAlgebra f ≃ₐ[K] MilnorAlgebra g :=
  h ▸ AlgEquiv.refl

/-- Action of `MvPolynomial.milnorCongrAlgEquiv` on quotient classes `mkMilnor f p`. -/
@[simp]
theorem milnorCongrAlgEquiv_mkMilnor {K σ : Type*} [CommRing K]
    {f g : MvPolynomial σ K} (h : f = g) (p : MvPolynomial σ K) :
    milnorCongrAlgEquiv h (mkMilnor f p) = mkMilnor g p := by
  subst h; rfl

/-- Action of `(MvPolynomial.milnorCongrAlgEquiv h).symm` on quotient classes `mkMilnor g p`. -/
@[simp]
theorem milnorCongrAlgEquiv_symm_mkMilnor {K σ : Type*} [CommRing K]
    {f g : MvPolynomial σ K} (h : f = g) (p : MvPolynomial σ K) :
    (milnorCongrAlgEquiv h).symm (mkMilnor g p) = mkMilnor f p := by
  subst h; rfl

end RenameAndCongr

section WeightedJacobianPieces

/-- Spanning property of a monomial basis of `MilnorAlgebra W` restricted to the
weighted-homogeneous Jacobian piece `weightedJacobianPiece w W m`. -/
theorem weightedJacobianPiece_eq_span_of_monomialBasis {K σ : Type*} [Field K] [Fintype σ]
    {P : (σ → ℕ) → Prop} {W : MvPolynomial σ K} {w : σ → ℕ} {D : ℕ}
    (hW : W.IsWeightedHomogeneous w D)
    (B : Module.Basis { μ : σ → ℕ // P μ } K (MilnorAlgebra W))
    (hB : ∀ μ : { μ : σ → ℕ // P μ }, B μ = mkMilnor W (∏ i : σ, X i ^ μ.val i))
    (m : ℕ) :
    weightedJacobianPiece w W m = Submodule.span K
      (Set.range fun μ : { μ : σ → ℕ // P μ ∧ ∑ i : σ, w i * μ i = m } ↦
        B ⟨μ.val, μ.property.1⟩) := by
  classical
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · rcases mem_weightedJacobianPiece_iff.mp hx with ⟨p, hp, rfl⟩
    let c := B.repr (mkMilnor W p)
    let Q : MvPolynomial σ K := ∑ μ ∈ c.support, C (c μ) * ∏ i : σ, X i ^ μ.val i
    have hmkQ : mkMilnor W Q = mkMilnor W p := by
      have hr := B.linearCombination_repr (mkMilnor W p)
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hr
      simpa [Q, map_sum, map_mul, ← algebraMap_eq, Algebra.smul_def, hB] using hr
    have hcompJ := weightedHomogeneousComponent_mem_jacobianIdeal_of_mem hW
      (RingTheory.mkMilnor_eq_zero_iff.mp
        (show mkMilnor W (Q - p) = 0 from by rw [map_sub, hmkQ, sub_self])) m
    rw [map_sub, weightedHomogeneousComponent_of_mem hp] at hcompJ
    simp only [↓reduceIte] at hcompJ
    have h0 : mkMilnor W p = mkMilnor W (weightedHomogeneousComponent w m Q) := by
      have hm := RingTheory.mkMilnor_eq_zero_iff.mpr hcompJ
      rw [map_sub, sub_eq_zero] at hm; exact hm.symm
    rw [h0, show weightedHomogeneousComponent w m Q = ∑ μ ∈ c.support,
        if m = ∑ i : σ, w i * μ.val i then C (c μ) * ∏ i : σ, X i ^ μ.val i else 0 by
      refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun μ _ ↦
        weightedHomogeneousComponent_of_mem ?_)
      rw [mem_weightedHomogeneousSubmodule, prod_X_pow_eq_monomial_equivFun, C_mul_monomial,
        mul_one]
      exact isWeightedHomogeneous_monomial w (Finsupp.equivFunOnFinite.symm μ.val) (c μ) (by
        rw [Finsupp.weight_eq_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, mul_comm]), map_sum]
    refine Submodule.sum_mem _ fun μ _ ↦ ?_
    split_ifs with hwm
    · rw [map_mul, ← algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def, ← hB μ]
      exact Submodule.smul_mem _ (c μ) (Submodule.subset_span ⟨⟨μ.val, μ.property, hwm.symm⟩, rfl⟩)
    · rw [map_zero]; exact Submodule.zero_mem _
  · rintro _ ⟨⟨μ, hP, hwm⟩, rfl⟩; dsimp only; rw [hB ⟨μ, hP⟩]
    exact mkMilnor_mem_weightedJacobianPiece (hwm ▸ by
      simpa [smul_eq_mul, mul_comm] using IsWeightedHomogeneous.prod Finset.univ
        (fun i : σ ↦ (X i : MvPolynomial σ K) ^ μ i) (fun i ↦ μ i • w i)
        fun i _ ↦ (isWeightedHomogeneous_X K w i).pow (μ i))

/-- Canonical monomial $K$-basis of `weightedJacobianPiece w W m` induced by any monomial
`Module.Basis` of `MilnorAlgebra W` when $W$ is $w$-homogeneous of degree $D$. -/
noncomputable def monomialWeightedJacobianBasis {K σ : Type*} [Field K] [Fintype σ]
    {P : (σ → ℕ) → Prop} {W : MvPolynomial σ K} {w : σ → ℕ} {D : ℕ}
    (hW : W.IsWeightedHomogeneous w D)
    (B : Module.Basis { μ : σ → ℕ // P μ } K (MilnorAlgebra W))
    (hB : ∀ μ : { μ : σ → ℕ // P μ }, B μ = mkMilnor W (∏ i : σ, X i ^ μ.val i))
    (m : ℕ) :
    Module.Basis { μ : σ → ℕ // P μ ∧ ∑ i : σ, w i * μ i = m } K
      (weightedJacobianPiece w W m) :=
  (Module.Basis.span (B.linearIndependent.comp
    (fun μ : { μ : σ → ℕ // P μ ∧ ∑ i : σ, w i * μ i = m } ↦ ⟨μ.val, μ.property.1⟩)
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : { μ : σ → ℕ // P μ } → _) h))).map
    (LinearEquiv.ofEq _ _ (weightedJacobianPiece_eq_span_of_monomialBasis hW B hB m).symm)

/-- Coercion to `MilnorAlgebra W` of `MvPolynomial.monomialWeightedJacobianBasis`. -/
@[simp, grind =]
theorem coe_monomialWeightedJacobianBasis_apply {K σ : Type*} [Field K] [Fintype σ]
    {P : (σ → ℕ) → Prop} {W : MvPolynomial σ K} {w : σ → ℕ} {D : ℕ}
    (hW : W.IsWeightedHomogeneous w D)
    (B : Module.Basis { μ : σ → ℕ // P μ } K (MilnorAlgebra W))
    (hB : ∀ μ : { μ : σ → ℕ // P μ }, B μ = mkMilnor W (∏ i : σ, X i ^ μ.val i))
    (m : ℕ) (μ : { μ : σ → ℕ // P μ ∧ ∑ i : σ, w i * μ i = m }) :
    (monomialWeightedJacobianBasis hW B hB m μ : MilnorAlgebra W) =
      mkMilnor W (∏ i : σ, X i ^ μ.val i) := by
  simp [monomialWeightedJacobianBasis, hB]

/-- Dimension formula for `weightedJacobianPiece w W m` from a monomial basis of `MilnorAlgebra W`.
-/
theorem finrank_weightedJacobianPiece_of_monomialBasis {K σ : Type*} [Field K] [Fintype σ]
    {P : (σ → ℕ) → Prop} {W : MvPolynomial σ K} {w : σ → ℕ} {D : ℕ}
    (hW : W.IsWeightedHomogeneous w D)
    (B : Module.Basis { μ : σ → ℕ // P μ } K (MilnorAlgebra W))
    (hB : ∀ μ : { μ : σ → ℕ // P μ }, B μ = mkMilnor W (∏ i : σ, X i ^ μ.val i))
    (m : ℕ) :
    Module.finrank K (weightedJacobianPiece w W m) =
      Nat.card { μ : σ → ℕ // P μ ∧ ∑ i : σ, w i * μ i = m } :=
  Module.finrank_eq_nat_card_basis (monomialWeightedJacobianBasis hW B hB m)

end WeightedJacobianPieces

section MonomialProjectionAndTranspose

/-- Linear independence of standard monomial classes $\{ [X^\mu] \mid P(\mu) \}$ in
`MilnorAlgebra W`, deduced from a section functional $g : (\sigma \to \mathbb{N}) \to
\{\mu \mid P(\mu)\} \to_0 K$ that is the identity on $P$-exponents and annihilates every
$X^\nu \partial_{X_j} W$. -/
theorem linearIndependent_mkMilnor_of_monomialProj {K σ : Type*} [CommRing K] [Fintype σ]
    {P : (σ → ℕ) → Prop} {W : MvPolynomial σ K}
    (g : (σ → ℕ) → ({ μ : σ → ℕ // P μ } →₀ K))
    (hg_id : ∀ μ : { μ : σ → ℕ // P μ }, g μ.val = Finsupp.single μ 1)
    (hg_pd : ∀ (ν : σ → ℕ) (j : σ),
      (basisMonomials σ K).constr K (fun e : σ →₀ ℕ ↦ g e)
        (monomial (Finsupp.equivFunOnFinite.symm ν) 1 * pderiv j W) = 0) :
    LinearIndependent K
      (fun μ : { μ : σ → ℕ // P μ } ↦ mkMilnor W (∏ i : σ, X i ^ μ.val i)) := by
  classical
  let Φ : MvPolynomial σ K →ₗ[K] ({ μ : σ → ℕ // P μ } →₀ K) :=
    (basisMonomials σ K).constr K (fun e : σ →₀ ℕ ↦ g e)
  let Jann : Ideal (MvPolynomial σ K) :=
    { carrier := { p | ∀ q : MvPolynomial σ K, Φ (q * p) = 0 }
      zero_mem' := fun q ↦ by rw [mul_zero, map_zero]
      add_mem' := fun ha hb q ↦ by rw [mul_add, map_add, ha q, hb q, add_zero]
      smul_mem' := fun r {a} ha q ↦ by change Φ (q * (r * a)) = 0; rw [← mul_assoc]; exact ha _ }
  have hle : jacobianIdeal W ≤ Jann := RingTheory.jacobianIdeal_le_iff.mpr fun j q ↦ by
    induction q using MvPolynomial.induction_on' with
    | monomial e r =>
      rw [show monomial e r * pderiv j W =
        r • (monomial (Finsupp.equivFunOnFinite.symm (e : σ → ℕ)) 1 * pderiv j W) by
          rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]; congr 3; ext i; simp,
        map_smul, hg_pd (e : σ → ℕ) j, smul_zero]
    | add _ _ ih₁ ih₂ => rw [add_mul, map_add, ih₁, ih₂, add_zero]
  let Ψ := RingTheory.liftMilnorLinear (MvPolynomial.pderiv (R := K)) W Φ
    (fun p hp ↦ by simpa only [one_mul] using hle hp 1)
  refine linearIndependent_iff'.mpr fun s c hc μ hμs ↦ ?_
  have h0 := congrArg (FunLike.evalLinearMap K _ μ ∘ Ψ) hc
  dsimp only [Function.comp_apply] at h0; rw [map_zero, map_zero, map_sum, map_sum] at h0
  have hterm : ∀ ν ∈ s,
      (FunLike.evalLinearMap K _ μ) (Ψ (c ν • mkMilnor W (∏ i, X i ^ ν.val i))) =
        if ν = μ then c μ else 0 := fun ν _ ↦ by
    rw [map_smul, prod_X_pow_eq_monomial_equivFun, RingTheory.liftMilnorLinear_mkMilnor,
      show (monomial (Finsupp.equivFunOnFinite.symm ν.val) (1 : K)) =
        basisMonomials σ K (Finsupp.equivFunOnFinite.symm ν.val) by simp,
      Module.Basis.constr_basis,
      show ((Finsupp.equivFunOnFinite.symm ν.val : σ →₀ ℕ) : σ → ℕ) = ν.val from
        funext fun k ↦ Finsupp.equivFunOnFinite_symm_apply_apply ν.val k,
      hg_id ν, FunLike.evalLinearMap_apply, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply]
    by_cases hν : ν = μ
    · subst hν; rfl
    · simp [hν, Ne.symm hν]
  rwa [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s μ,
    ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hμs)] at h0

/-- Transport a monomial `Module.Basis` of `MilnorAlgebra (invertiblePoly K B)` to
`MilnorAlgebra (invertiblePoly K Aᵀ)` along an index-reversal equivalence `Matrix.reindex
Fin.revPerm Fin.revPerm Aᵀ = B`. -/
noncomputable def transposeMonomialMilnorBasis {K : Type*} [Field K] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℕ} (hAB : Matrix.reindex Fin.revPerm Fin.revPerm Aᵀ = B)
    {P Q : (Fin n → ℕ) → Prop} (hPQ : ∀ μ : Fin n → ℕ, P μ ↔ Q (μ ∘ Fin.rev))
    (B_base : Module.Basis { ν : Fin n → ℕ // Q ν } K (MilnorAlgebra (invertiblePoly K B))) :
    Module.Basis { μ : Fin n → ℕ // P μ } K (MilnorAlgebra (invertiblePoly K Aᵀ)) :=
  let hW : rename Fin.revPerm (invertiblePoly K Aᵀ) = invertiblePoly K B := by
    rw [← invertiblePoly_reindex, hAB]
  let eIdx : { ν : Fin n → ℕ // Q ν } ≃ { μ : Fin n → ℕ // P μ } :=
    { toFun := fun ν ↦ ⟨ν.val ∘ Fin.rev, (hPQ _).mpr (by
        rw [show (ν.val ∘ Fin.rev) ∘ Fin.rev = ν.val by ext i; simp]; exact ν.property)⟩
      invFun := fun μ ↦ ⟨μ.val ∘ Fin.rev, (hPQ μ.val).mp μ.property⟩
      left_inv := fun _ ↦ Subtype.ext (by ext i; simp)
      right_inv := fun _ ↦ Subtype.ext (by ext i; simp) }
  (B_base.reindex eIdx).map (((milnorRenameAlgEquiv Fin.revPerm (invertiblePoly K Aᵀ)).trans
    (milnorCongrAlgEquiv hW)).symm.toLinearEquiv)

/-- Evaluation of `MvPolynomial.transposeMonomialMilnorBasis` on an admissible exponent tuple. -/
@[simp, grind =]
theorem transposeMonomialMilnorBasis_apply {K : Type*} [Field K] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℕ} (hAB : Matrix.reindex Fin.revPerm Fin.revPerm Aᵀ = B)
    {P Q : (Fin n → ℕ) → Prop} (hPQ : ∀ μ : Fin n → ℕ, P μ ↔ Q (μ ∘ Fin.rev))
    (B_base : Module.Basis { ν : Fin n → ℕ // Q ν } K (MilnorAlgebra (invertiblePoly K B)))
    (hB : ∀ ν, B_base ν = mkMilnor (invertiblePoly K B) (∏ i : Fin n, X i ^ ν.val i))
    (μ : { μ : Fin n → ℕ // P μ }) :
    transposeMonomialMilnorBasis hAB hPQ B_base μ =
      mkMilnor (invertiblePoly K Aᵀ) (∏ i : Fin n, X i ^ μ.val i) := by
  simp only [transposeMonomialMilnorBasis, Module.Basis.map_apply, Module.Basis.reindex_apply,
    AlgEquiv.toLinearEquiv_apply, AlgEquiv.symm_trans_apply, Equiv.coe_fn_symm_mk]
  rw [hB, milnorCongrAlgEquiv_symm_mkMilnor, milnorRenameAlgEquiv_symm_mkMilnor]; congr 1
  rw [map_prod]; simp only [map_pow, Fin.revPerm_symm, Fin.revPerm_apply, rename_X]
  exact Equiv.prod_comp Fin.revPerm (fun i : Fin n ↦ (X i : MvPolynomial (Fin n) K) ^ μ.val i)

end MonomialProjectionAndTranspose

section Witness

/-- Non-vacuity witness for `MvPolynomial.monomialWeightedJacobianBasis` and
`MvPolynomial.milnorRenameAlgEquiv` on the Brieskorn--Pham $A_2$ polynomial $X_0^2 + X_1^3$
(`Matrix.brieskorn23Matrix`): with weights $w = (3, 2)$ of degree $6$, the degree-$2$ weighted
Jacobian piece has dimension $1$. -/
theorem brieskorn23_monomialWeightedJacobian_witness (K : Type*) [Field K] [CharZero K] :
    let w : Fin 2 → ℕ := fun i ↦ if i = 0 then 3 else 2
    let W := invertiblePoly K Matrix.brieskorn23Matrix
    Module.finrank K (weightedJacobianPiece w W 2) = 1 ∧
      Nonempty (MilnorAlgebra W ≃ₐ[K] MilnorAlgebra (rename (Equiv.swap (0 : Fin 2) 1) W)) := by
  intro w W
  let a : Fin 2 → ℕ := fun i ↦ if i = 0 then 2 else 3
  have ha : ∀ i : Fin 2, (a i : K) ≠ 0 := fun i ↦ Nat.cast_ne_zero.mpr (by fin_cases i <;> decide)
  have hWdiag : W = brieskornPham (σ := Fin 2) (k := K) a := by
    dsimp [W, a]; rw [Matrix.brieskorn23Matrix_def, invertiblePoly_diagonal]
  have hW : W.IsWeightedHomogeneous w 6 := by
    rw [hWdiag, brieskornPham_def]
    refine Submodule.sum_mem (weightedHomogeneousSubmodule K w 6) fun i _ ↦ ?_
    rw [X_pow_eq_monomial]
    refine isWeightedHomogeneous_monomial w (Finsupp.single i (a i)) (1 : K) ?_
    rw [Finsupp.weight_single, smul_eq_mul]
    fin_cases i <;> decide
  let P : (Fin 2 → ℕ) → Prop := fun μ ↦ ∀ i : Fin 2, μ i < a i - 1
  let eBox : (∀ i : Fin 2, Fin (a i - 1)) ≃ { μ : Fin 2 → ℕ // P μ } :=
    { toFun := fun f ↦ ⟨fun i ↦ (f i).val, fun i ↦ (f i).isLt⟩
      invFun := fun μ i ↦ ⟨μ.val i, μ.property i⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let B : Module.Basis { μ : Fin 2 → ℕ // P μ } K (MilnorAlgebra W) :=
    ((brieskornPhamMilnorBasis a ha).reindex eBox).map
      (milnorCongrAlgEquiv hWdiag.symm).toLinearEquiv
  have hB : ∀ μ : { μ : Fin 2 → ℕ // P μ }, B μ = mkMilnor W (∏ i : Fin 2, X i ^ μ.val i) :=
    fun μ ↦ by simp [B, brieskornPhamMilnorBasis_apply, eBox]
  refine ⟨?_, ⟨milnorRenameAlgEquiv (Equiv.swap (0 : Fin 2) 1) W⟩⟩
  rw [finrank_weightedJacobianPiece_of_monomialBasis hW B hB 2]
  let e1 : { μ : Fin 2 → ℕ // P μ ∧ ∑ i : Fin 2, w i * μ i = 2 } ≃
      { f : Fin 1 × Fin 2 // 3 * f.1.val + 2 * f.2.val = 2 } :=
    { toFun := fun μ ↦ ⟨(⟨μ.val 0, μ.property.1 0⟩, ⟨μ.val 1, μ.property.1 1⟩), by
        simpa [w, Fin.sum_univ_two] using μ.property.2⟩
      invFun := fun f ↦ ⟨fun i ↦ if i = 0 then f.val.1.val else f.val.2.val,
        ⟨fun i ↦ by fin_cases i <;> [exact f.val.1.isLt; exact f.val.2.isLt], by
          simpa [w, Fin.sum_univ_two] using f.property⟩⟩
      left_inv := fun μ ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl)) }
  rw [Nat.card_congr e1, Nat.card_eq_fintype_card]; decide

end Witness

end MvPolynomial
