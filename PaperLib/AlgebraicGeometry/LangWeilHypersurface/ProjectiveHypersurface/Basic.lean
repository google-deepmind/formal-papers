module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.Data.Fin.Tuple.Basic
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Projective Zero Sets, Coordinate-Zero Restrictions, Cone Formula, and Chart Stratification

For a commutative semiring or ring $R$, a field $L$ over $R$, and a polynomial
$F \in R[X_\alpha : \alpha \in \sigma]$ (or homogeneous $F \in R[X_0, \dots, X_n]$ of degree $d$),
this module defines the projective zero set $V_{\mathbb{P}}(F)(L) \subseteq \mathbb{P}_L(L^\sigma)$,
the projective zero locus $V_{\mathbb{P}}(S)(L) = \bigcap_{F \in S} V_{\mathbb{P}}(F)(L)$,
invariance under invertible linear coordinate substitutions in $\mathrm{GL}_\sigma(R)$, and the
coordinate-zero restriction homomorphism
$\rho_i : R[X_0, \dots, X_n] \to R[Y_0, \dots, Y_{n-1}]$ dual to `TauCeti.dehomogenize`.
For homogeneous polynomials, we also establish the affine-cone decomposition
$\{v \in L^\sigma : F(v) = 0\} \simeq \{*\} \sqcup (V_{\mathbb{P}}(F)(L) \times L^\times)$ (with
the finite-field formula $1 + (q - 1)\lvert V_{\mathbb{P}}(F)(L) \rvert$) and the standard affine
chart plus hyperplane-at-infinity stratification.

## Main declarations

- `MvPolynomial.projectiveZeroSet`, `MvPolynomial.projectiveZeroLocus`,
  `MvPolynomial.IsHomogeneous.mem_projectiveZeroSet_mk_iff`,
  `MvPolynomial.IsHomogeneous.mem_projectiveZeroSet_iff_aeval_rep`,
  `MvPolynomial.IsHomogeneous.projectiveZeroSet_mul`,
  `MvPolynomial.generalLinearProjectivizationEquiv`,
  `MvPolynomial.projectiveZeroSetLinearSubstEquiv`,
  `MvPolynomial.projectiveZeroSetLinearSubstEquivOfIsUnitDet`.
- `TauCeti.restrictCoordZero`, `MvPolynomial.IsHomogeneous.restrictCoordZero`,
  `TauCeti.restrictCoordZero_eq_zero_iff_X_dvd`.
- `MvPolynomial.nonZeroAffineZeroEquivProjectiveZeroSetProdUnits`,
  `MvPolynomial.IsHomogeneous.affineZeroEquivUnitSumProjectiveZeroSetProdUnits`,
  `MvPolynomial.IsHomogeneous.natCard_affineZero_eq`,
  `MvPolynomial.IsHomogeneous.card_affineZero_eq`,
  `MvPolynomial.insertNth_zero_ne_zero`,
  `MvPolynomial.IsHomogeneous.chartStratificationEquiv`,
  `MvPolynomial.IsHomogeneous.natCard_projectiveZeroSet_eq_add`.

## References

* Adriano De Santana, Rene Baltazar, Robson Vinciguerra, Wilian De Araujo, *On Isotropy Groups
  of Quantum Plane*, arXiv:2505.19295 (2025) (source licensed under CC BY 4.0).
-/

public section

open MvPolynomial
open scoped Matrix

/-! ### 1. Projective zero sets and coordinate-zero restrictions -/

namespace MvPolynomial

section ProjectiveZeroSet
variable (L : Type*) [Field L] {R σ : Type*} [CommSemiring R] [Algebra R L]

/-- The projective zero set $V_{\mathbb{P}}(F)(L) \subseteq \mathbb{P}_L(L^\sigma)$ of
$F \in R[X_\alpha : \alpha \in \sigma]$ over a field $L$ over $R$: points $x$ with
$\mathrm{ev}_v(F) = 0$ for every nonzero $v$ satisfying $[v] = x$. -/
@[expose] def projectiveZeroSet (F : MvPolynomial σ R) : Set (Projectivization L (σ → L)) :=
  {x | ∀ (v : σ → L) (hv : v ≠ 0), Projectivization.mk L v hv = x → aeval v F = 0}

/-- Unfolding formula for `MvPolynomial.projectiveZeroSet`. -/
theorem projectiveZeroSet_def (F : MvPolynomial σ R) : F.projectiveZeroSet L =
    {x | ∀ (v : σ → L) (hv : v ≠ 0), Projectivization.mk L v hv = x → aeval v F = 0} := rfl

@[simp, grind =] theorem mem_projectiveZeroSet_iff {F : MvPolynomial σ R}
    {x : Projectivization L (σ → L)} : x ∈ F.projectiveZeroSet L ↔
      ∀ (v : σ → L) (hv : v ≠ 0), Projectivization.mk L v hv = x → aeval v F = 0 := Iff.rfl

/-- The projective zero locus $V_{\mathbb{P}}(S)(L) := \bigcap_{F \in S} V_{\mathbb{P}}(F)(L)$ of a
subset $S \subseteq R[X_\alpha : \alpha \in \sigma]$ over $L$. -/
@[expose] def projectiveZeroLocus (S : Set (MvPolynomial σ R)) : Set (Projectivization L (σ → L)) :=
  ⋂ F ∈ S, F.projectiveZeroSet L

/-- Unfolding formula for `MvPolynomial.projectiveZeroLocus`. -/
theorem projectiveZeroLocus_def (S : Set (MvPolynomial σ R)) :
    projectiveZeroLocus L S = ⋂ F ∈ S, F.projectiveZeroSet L := rfl

@[simp, grind =] theorem mem_projectiveZeroLocus_iff {S : Set (MvPolynomial σ R)}
    {x : Projectivization L (σ → L)} :
    x ∈ projectiveZeroLocus L S ↔ ∀ F ∈ S, x ∈ F.projectiveZeroSet L := Set.mem_iInter₂

@[simp, grind =] theorem projectiveZeroLocus_singleton (F : MvPolynomial σ R) :
    projectiveZeroLocus L ({F} : Set (MvPolynomial σ R)) = F.projectiveZeroSet L :=
  Set.biInter_singleton F (fun G ↦ G.projectiveZeroSet L)

@[simp, grind =] theorem projectiveZeroLocus_empty :
    projectiveZeroLocus L (∅ : Set (MvPolynomial σ R)) = Set.univ := Set.biInter_empty _

/-- The projective zero locus of a union is the intersection of the projective zero loci. -/
theorem projectiveZeroLocus_union (S T : Set (MvPolynomial σ R)) :
    projectiveZeroLocus L (S ∪ T) = projectiveZeroLocus L S ∩ projectiveZeroLocus L T :=
  Set.biInter_union S T _

/-- Larger polynomial subsets cut out smaller projective zero loci. -/
theorem projectiveZeroLocus_anti {S T : Set (MvPolynomial σ R)} (hST : S ⊆ T) :
    projectiveZeroLocus L T ⊆ projectiveZeroLocus L S := Set.biInter_subset_biInter_left hST

@[simp, grind =] theorem projectiveZeroSet_zero :
    (0 : MvPolynomial σ R).projectiveZeroSet L = Set.univ :=
  Set.eq_univ_of_forall fun _ _ _ _ ↦ map_zero _

/-- If `algebraMap R L c ≠ 0`, the constant polynomial `C c` has empty projective zero set. -/
theorem projectiveZeroSet_C_of_ne_zero {c : R} (hc : algebraMap R L c ≠ 0) :
    (C c : MvPolynomial σ R).projectiveZeroSet L = ∅ :=
  Set.eq_empty_of_forall_notMem fun x hx ↦ hc (by simpa using hx x.rep x.rep_ne_zero x.mk_rep)

/-- Scalar change along a compatible ring homomorphism preserves `projectiveZeroSet`. -/
theorem projectiveZeroSet_map {R' : Type*} [CommSemiring R'] [Algebra R' L]
    (φ : R →+* R') (hφ : (algebraMap R' L).comp φ = algebraMap R L) (F : MvPolynomial σ R) :
    (F.map φ).projectiveZeroSet L = F.projectiveZeroSet L := by
  ext x; simp only [mem_projectiveZeroSet_iff, aeval_def, eval₂_map, hφ]

@[simp] theorem projectiveZeroSet_algebraMap (F : MvPolynomial σ R) :
    (F.map (algebraMap R L)).projectiveZeroSet L = F.projectiveZeroSet L :=
  projectiveZeroSet_map L (algebraMap R L) (RingHom.id_comp _) F

variable {L}

/-- Representative-independence under homogeneity: for homogeneous `F` of degree `d` and `v ≠ 0`,
`Projectivization.mk L v hv ∈ F.projectiveZeroSet L ↔ aeval v F = 0`. -/
theorem IsHomogeneous.mem_projectiveZeroSet_mk_iff {F : MvPolynomial σ R} {d : ℕ}
    (hF : F.IsHomogeneous d) {v : σ → L} (hv : v ≠ 0) :
    Projectivization.mk L v hv ∈ F.projectiveZeroSet L ↔ _root_.MvPolynomial.aeval v F = 0 := by
  refine ⟨fun h ↦ h v hv rfl, fun hvF w hw hwx ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (Projectivization.mk_eq_mk_iff L w v hw hv).mp hwx
  rw [Units.smul_def, hF.aeval_smul_of_algebra v (c : L), hvF, smul_zero]

/-- For homogeneous `F` of degree `d`, `x ∈ F.projectiveZeroSet L ↔ aeval x.rep F = 0`. -/
theorem IsHomogeneous.mem_projectiveZeroSet_iff_aeval_rep {F : MvPolynomial σ R} {d : ℕ}
    (hF : F.IsHomogeneous d) (x : Projectivization L (σ → L)) :
    x ∈ F.projectiveZeroSet L ↔ _root_.MvPolynomial.aeval x.rep F = 0 := by
  conv_lhs => rw [← x.mk_rep]
  exact hF.mem_projectiveZeroSet_mk_iff x.rep_ne_zero

variable (L) in
/-- Over a field `L`, the projective zero set of a product of two homogeneous polynomials is the
union of their projective zero sets. -/
theorem IsHomogeneous.projectiveZeroSet_mul {F₁ F₂ : MvPolynomial σ R} {d₁ d₂ : ℕ}
    (hF₁ : F₁.IsHomogeneous d₁) (hF₂ : F₂.IsHomogeneous d₂) :
    (F₁ * F₂).projectiveZeroSet L = F₁.projectiveZeroSet L ∪ F₂.projectiveZeroSet L := by
  ext x
  rw [(hF₁.mul hF₂).mem_projectiveZeroSet_iff_aeval_rep, Set.mem_union,
    hF₁.mem_projectiveZeroSet_iff_aeval_rep, hF₂.mem_projectiveZeroSet_iff_aeval_rep,
    map_mul, mul_eq_zero]

end ProjectiveZeroSet

section LinearSubst
variable (L : Type*) [Field L] {R σ : Type*} [CommSemiring R] [Algebra R L] [Fintype σ]

/-- An invertible matrix `M : Matrix.GeneralLinearGroup σ R` induces an equivalence of
`Projectivization L (σ → L)` via `v ↦ M *ᵥ v`. -/
@[expose] noncomputable def generalLinearProjectivizationEquiv [DecidableEq σ]
    (M : Matrix.GeneralLinearGroup σ R) :
    Projectivization L (σ → L) ≃ Projectivization L (σ → L) :=
  let ML : Matrix.GeneralLinearGroup σ L :=
    Units.map (RingHom.mapMatrix (m := σ) (algebraMap R L)).toMonoidHom M
  let eL : (σ → L) ≃ₗ[L] (σ → L) := (Matrix.GeneralLinearGroup.toLin ML).toLinearEquiv
  { toFun := Projectivization.map eL.toLinearMap eL.injective
    invFun := Projectivization.map eL.symm.toLinearMap eL.symm.injective
    left_inv := fun x ↦ by
      induction x using Projectivization.ind with | h _ _ => simp [Projectivization.map_mk]
    right_inv := fun x ↦ by
      induction x using Projectivization.ind with | h _ _ => simp [Projectivization.map_mk] }

@[simp, grind =] theorem generalLinearProjectivizationEquiv_mk [DecidableEq σ]
    (M : Matrix.GeneralLinearGroup σ R) {v : σ → L} (hv : v ≠ 0) :
    generalLinearProjectivizationEquiv L M (Projectivization.mk L v hv) =
      Projectivization.mk L ((M.val.map (algebraMap R L)) *ᵥ v) (by
        let ML := Units.map (RingHom.mapMatrix (m := σ) (algebraMap R L)).toMonoidHom M
        let eL := (Matrix.GeneralLinearGroup.toLin ML).toLinearEquiv
        exact map_zero eL.toLinearMap ▸ eL.injective.ne hv) := rfl

@[simp, grind =] theorem generalLinearProjectivizationEquiv_symm_mk [DecidableEq σ]
    (M : Matrix.GeneralLinearGroup σ R) {v : σ → L} (hv : v ≠ 0) :
    (generalLinearProjectivizationEquiv L M).symm (Projectivization.mk L v hv) =
      generalLinearProjectivizationEquiv L M⁻¹ (Projectivization.mk L v hv) := rfl

/-- An invertible linear change of variables `M ∈ GL_σ(R)` induces a canonical bijection
`(linearSubst M F).projectiveZeroSet L ≃ F.projectiveZeroSet L` via `v ↦ M *ᵥ v`. -/
@[expose] noncomputable def projectiveZeroSetLinearSubstEquiv [DecidableEq σ]
    (M : Matrix.GeneralLinearGroup σ R) (F : MvPolynomial σ R) :
    (linearSubst (M : Matrix σ σ R) F).projectiveZeroSet L ≃ F.projectiveZeroSet L := by
  refine Equiv.subtypeEquiv (generalLinearProjectivizationEquiv L M) fun x ↦ ?_
  induction x using Projectivization.ind with | h v hv =>
  rw [generalLinearProjectivizationEquiv_mk]
  let ML := Units.map (RingHom.mapMatrix (m := σ) (algebraMap R L)).toMonoidHom M
  have hA_eq : (M : Matrix σ σ R).map (algebraMap R L) = ML.val := rfl
  have hM_inv (w : σ → L) : ML⁻¹.val *ᵥ (ML.val *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, ML.inv_mul, Matrix.one_mulVec]
  have hM_inv' (w : σ → L) : ML.val *ᵥ (ML⁻¹.val *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, ML.mul_inv, Matrix.one_mulVec]
  refine ⟨fun hx w hw hwx ↦ ?_, fun hx w hw hwx ↦ ?_⟩
  · have hne : ML⁻¹.val *ᵥ w ≠ 0 := fun h0 ↦ hw <| by rw [← hM_inv' w, h0, Matrix.mulVec_zero]
    have hmk : Projectivization.mk L (ML⁻¹.val *ᵥ w) hne = Projectivization.mk L v hv :=
      (generalLinearProjectivizationEquiv L M).injective <| by
        rw [generalLinearProjectivizationEquiv_mk, generalLinearProjectivizationEquiv_mk]
        exact Eq.trans ((Projectivization.mk_eq_mk_iff' L _ _ _ hw).mpr
          ⟨1, by rw [one_smul, hA_eq]; exact (hM_inv' w).symm⟩) hwx
    have hv0 := hx _ hne hmk
    rwa [aeval_linearSubst, hA_eq, hM_inv'] at hv0
  · rw [aeval_linearSubst, hA_eq]
    have hne : ML.val *ᵥ w ≠ 0 := fun h0 ↦ hw <| by rw [← hM_inv w, h0, Matrix.mulVec_zero]
    have hmk : Projectivization.mk L (ML.val *ᵥ w) hne =
        generalLinearProjectivizationEquiv L M (Projectivization.mk L v hv) := by
      rw [← hwx, generalLinearProjectivizationEquiv_mk]; rfl
    rw [generalLinearProjectivizationEquiv_mk] at hmk
    exact hx _ hne hmk

@[simp, grind =] theorem coe_projectiveZeroSetLinearSubstEquiv_apply [DecidableEq σ]
    (M : Matrix.GeneralLinearGroup σ R) (F : MvPolynomial σ R)
    (x : (linearSubst (M : Matrix σ σ R) F).projectiveZeroSet L) :
    (projectiveZeroSetLinearSubstEquiv L M F x : Projectivization L (σ → L)) =
      generalLinearProjectivizationEquiv L M x.val := rfl

@[simp, grind =] theorem coe_projectiveZeroSetLinearSubstEquiv_symm_apply [DecidableEq σ]
    (M : Matrix.GeneralLinearGroup σ R) (F : MvPolynomial σ R) (y : F.projectiveZeroSet L) :
    ((projectiveZeroSetLinearSubstEquiv L M F).symm y : Projectivization L (σ → L)) =
      (generalLinearProjectivizationEquiv L M).symm y.val := rfl

end LinearSubst

/-- Under an invertible matrix `M : Matrix σ σ R` (`IsUnit M.det`) over a commutative ring `R`,
linear substitution preserves `projectiveZeroSet` up to canonical equivalence. -/
@[expose] noncomputable def projectiveZeroSetLinearSubstEquivOfIsUnitDet (L : Type*) [Field L]
    {R σ : Type*} [CommRing R] [Algebra R L] [Fintype σ] [DecidableEq σ]
    {M : Matrix σ σ R} (hM : IsUnit M.det) (F : MvPolynomial σ R) :
    (linearSubst M F).projectiveZeroSet L ≃ F.projectiveZeroSet L :=
  projectiveZeroSetLinearSubstEquiv L (Matrix.GeneralLinearGroup.mk'' M hM) F

/-- Unfolding formula for `projectiveZeroSetLinearSubstEquivOfIsUnitDet`. -/
theorem projectiveZeroSetLinearSubstEquivOfIsUnitDet_def (L : Type*) [Field L]
    {R σ : Type*} [CommRing R] [Algebra R L] [Fintype σ] [DecidableEq σ]
    {M : Matrix σ σ R} (hM : IsUnit M.det) (F : MvPolynomial σ R) :
    projectiveZeroSetLinearSubstEquivOfIsUnitDet L hM F =
      projectiveZeroSetLinearSubstEquiv L (Matrix.GeneralLinearGroup.mk'' M hM) F := rfl

@[simp, grind =] theorem coe_projectiveZeroSetLinearSubstEquivOfIsUnitDet_apply (L : Type*)
    [Field L] {R σ : Type*} [CommRing R] [Algebra R L] [Fintype σ] [DecidableEq σ]
    {M : Matrix σ σ R} (hM : IsUnit M.det) (F : MvPolynomial σ R)
    (x : (linearSubst M F).projectiveZeroSet L) :
    (projectiveZeroSetLinearSubstEquivOfIsUnitDet L hM F x : Projectivization L (σ → L)) =
      generalLinearProjectivizationEquiv L (Matrix.GeneralLinearGroup.mk'' M hM) x.val := rfl

@[simp, grind =] theorem coe_projectiveZeroSetLinearSubstEquivOfIsUnitDet_symm_apply (L : Type*)
    [Field L] {R σ : Type*} [CommRing R] [Algebra R L] [Fintype σ] [DecidableEq σ]
    {M : Matrix σ σ R} (hM : IsUnit M.det) (F : MvPolynomial σ R) (y : F.projectiveZeroSet L) :
    ((projectiveZeroSetLinearSubstEquivOfIsUnitDet L hM F).symm y : Projectivization L (σ → L)) =
      (generalLinearProjectivizationEquiv L (Matrix.GeneralLinearGroup.mk'' M hM)).symm y.val := rfl

end MvPolynomial

namespace TauCeti

section RestrictCoordZero
variable {n : ℕ} {R : Type*} [CommSemiring R]

/-- The `i`-th coordinate-zero restriction (hyperplane-at-infinity homomorphism)
`ρ_i : R[X_0, …, X_n] →ₐ[R] R[Y_0, …, Y_{n-1}]` setting `X_i ↦ 0` and sending the remaining
coordinates in order-preserving bijection to `Y_0, …, Y_{n-1}`, dual to `TauCeti.dehomogenize i`. -/
@[expose] noncomputable def restrictCoordZero (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R := aeval (i.insertNth 0 X)

/-- Unfolding formula for `TauCeti.restrictCoordZero`. -/
theorem restrictCoordZero_def (i : Fin (n + 1)) :
    restrictCoordZero (R := R) i = aeval (i.insertNth 0 X) := rfl

@[simp, grind =] theorem restrictCoordZero_X (i j : Fin (n + 1)) :
    restrictCoordZero (R := R) i (X j) =
      Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin n) R) i 0 X j := aeval_X _ j

@[simp] theorem restrictCoordZero_rename_succAbove (i : Fin (n + 1)) (p : MvPolynomial (Fin n) R) :
    restrictCoordZero i (rename i.succAbove p) = p := by
  rw [restrictCoordZero_def, aeval_rename, Fin.insertNth_comp_succAbove, aeval_X_left_apply]

/-- Restricting a monomial at `X_i = 0` vanishes if `s i ≠ 0` and drops the `i`-th exponent
otherwise. -/
theorem restrictCoordZero_monomial (i : Fin (n + 1)) (s : Fin (n + 1) →₀ ℕ) (c : R) :
    restrictCoordZero i (monomial s c) =
      if s i = 0 then monomial (Finsupp.equivFunOnFinite.symm (s ∘ i.succAbove)) c else 0 := by
  rw [monomial_eq, map_mul, restrictCoordZero_def, algHom_C,
    Finsupp.prod_fintype _ _ (by simp), map_prod, Fin.prod_univ_succAbove _ i]
  simp only [map_pow, aeval_X, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  split_ifs with hsi
  · rw [hsi, pow_zero, one_mul, monomial_eq, Finsupp.prod_fintype _ _ (by simp)]; rfl
  · rw [zero_pow hsi, zero_mul, mul_zero]

@[simp, grind =] theorem aeval_restrictCoordZero {S : Type*} [CommSemiring S] [Algebra R S]
    (i : Fin (n + 1)) (p : MvPolynomial (Fin (n + 1)) R) (b : Fin n → S) :
    aeval b (restrictCoordZero i p) = aeval (i.insertNth 0 b) p :=
  AlgHom.congr_fun (show (aeval b).comp (restrictCoordZero (R := R) i) = aeval (i.insertNth 0 b)
    from algHom_ext fun j ↦ Fin.succAboveCases i (by simp) (fun _ ↦ by simp) j) p

@[simp, grind =] theorem eval_restrictCoordZero (i : Fin (n + 1))
    (p : MvPolynomial (Fin (n + 1)) R) (b : Fin n → R) :
    eval b (restrictCoordZero i p) = eval (i.insertNth 0 b) p := aeval_restrictCoordZero i p b

@[simp] theorem map_restrictCoordZero {S : Type*} [CommSemiring S] (f : R →+* S) (i : Fin (n + 1))
    (p : MvPolynomial (Fin (n + 1)) R) :
    MvPolynomial.map f (restrictCoordZero i p) = restrictCoordZero i (MvPolynomial.map f p) := by
  simp only [restrictCoordZero_def, aeval_def, algebraMap_eq]; rw [map_eval₂]; congr 1
  ext l; exact Fin.succAboveCases i (by simp) (fun _ ↦ by simp) l

/-- Coordinate-zero restriction does not increase total degree. -/
theorem totalDegree_restrictCoordZero_le (i : Fin (n + 1)) (p : MvPolynomial (Fin (n + 1)) R) :
    (restrictCoordZero i p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]; refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [restrictCoordZero_monomial]; split_ifs with hsi
  · refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hs))
    simp [Finsupp.sum_fintype, Fin.sum_univ_succAbove _ i, hsi]
  · simp

/-- Coordinate-zero restriction preserves homogeneity of any degree `d`. -/
theorem _root_.MvPolynomial.IsHomogeneous.restrictCoordZero {p : MvPolynomial (Fin (n + 1)) R}
    {d : ℕ} (hp : p.IsHomogeneous d) (i : Fin (n + 1)) :
    (TauCeti.restrictCoordZero i p).IsHomogeneous d := by
  rw [restrictCoordZero_def, ← one_mul d]
  exact hp.aeval _ fun j ↦ Fin.succAboveCases i (by simpa using isHomogeneous_zero (Fin n) R 1)
    (fun l ↦ by simpa using isHomogeneous_X R l) j

private lemma rename_succAbove_restrictCoordZero (i : Fin (n + 1))
    (F : MvPolynomial (Fin (n + 1)) R) :
    rename i.succAbove (restrictCoordZero i F) =
      MvPolynomial.modMonomial F (Finsupp.single i 1) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [restrictCoordZero_monomial]
    by_cases hsi : s i = 0
    · have hnotle : ¬Finsupp.single i 1 ≤ s := by simp [Finsupp.single_le_iff, hsi]
      have hs_eq : (Finsupp.equivFunOnFinite.symm (s ∘ i.succAbove)).mapDomain i.succAbove = s := by
        ext l; refine Fin.succAboveCases i ?_ (fun j ↦ ?_) l
        · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp), hsi]
        · rw [Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective]; simp
      simp only [hsi, ↓reduceIte, rename_monomial, hs_eq]; ext t
      by_cases hts : t = s
      · subst hts; rw [coeff_modMonomial_of_not_le _ hnotle]
      · by_cases hle : Finsupp.single i 1 ≤ t
        · rw [coeff_modMonomial_of_le _ hle, coeff_monomial, ite_eq_right hts]
        · rw [coeff_modMonomial_of_not_le _ hle]
    · simp only [hsi, ↓reduceIte, map_zero]; ext t
      by_cases hle : Finsupp.single i 1 ≤ t
      · rw [coeff_modMonomial_of_le _ hle]; simp
      · rw [coeff_modMonomial_of_not_le _ hle, coeff_monomial]
        have hts : t ≠ s := fun h ↦
          hle (h.symm ▸ Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hsi))
        simp [hts]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]; ext t; by_cases hle : Finsupp.single i 1 ≤ t <;> simp [hle]

/-- Coordinate-zero restriction vanishes if and only if `X i` divides `F`. -/
theorem restrictCoordZero_eq_zero_iff_X_dvd (i : Fin (n + 1)) (F : MvPolynomial (Fin (n + 1)) R) :
    restrictCoordZero i F = 0 ↔ X i ∣ F := by
  rw [X_dvd_iff_modMonomial_eq_zero, ← rename_succAbove_restrictCoordZero i F]
  exact ⟨fun h ↦ by rw [h, map_zero],
    fun h ↦ rename_injective _ Fin.succAbove_right_injective (h.trans (map_zero _).symm)⟩

end RestrictCoordZero

end TauCeti

/-! ### 2. Affine cone formula and chart–hyperplane stratification -/

namespace MvPolynomial

section AffineConeAndStratification

/-- Nonzero zeros of homogeneous `F` in `L^σ \ {0}` stand in canonical bijection with
`(F.projectiveZeroSet L) × Lˣ`. -/
@[expose] noncomputable def nonZeroAffineZeroEquivProjectiveZeroSetProdUnits (L : Type*) [Field L]
    {R σ : Type*} [CommSemiring R] [Algebra R L] {F : MvPolynomial σ R} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    {v : σ → L // v ≠ 0 ∧ _root_.MvPolynomial.aeval v F = 0} ≃ F.projectiveZeroSet L × Lˣ where
  toFun v :=
    (⟨Projectivization.mk L v.val v.property.1,
      (hF.mem_projectiveZeroSet_mk_iff v.property.1).mpr v.property.2⟩,
      (Classical.choose (Projectivization.exists_smul_eq_mk_rep L v.val v.property.1))⁻¹)
  invFun xc :=
    ⟨xc.2 • xc.1.val.rep, smul_ne_zero xc.2.ne_zero xc.1.val.rep_ne_zero, by
      rw [Units.smul_def, hF.aeval_smul_of_algebra,
        (hF.mem_projectiveZeroSet_iff_aeval_rep xc.1.val).mp xc.1.property, smul_zero]⟩
  left_inv v := by
    apply Subtype.ext
    set c := Classical.choose (Projectivization.exists_smul_eq_mk_rep L v.val v.property.1)
    have hc : c • v.val = (Projectivization.mk L v.val v.property.1).rep :=
      Classical.choose_spec (Projectivization.exists_smul_eq_mk_rep L v.val v.property.1)
    change c⁻¹ • (Projectivization.mk L v.val v.property.1).rep = v.val; rw [← hc, inv_smul_smul]
  right_inv := by
    rintro ⟨⟨x, hx⟩, u⟩
    have hne : u • x.rep ≠ 0 := smul_ne_zero u.ne_zero x.rep_ne_zero
    have hmk : Projectivization.mk L (u • x.rep) hne = x := by
      conv_rhs => rw [← x.mk_rep]
      exact (Projectivization.mk_eq_mk_iff L _ _ _ _).mpr ⟨u, rfl⟩
    refine Prod.ext (Subtype.ext hmk) ?_
    set c := Classical.choose (Projectivization.exists_smul_eq_mk_rep L (u • x.rep) hne)
    have hc : c • (u • x.rep) = (Projectivization.mk L (u • x.rep) hne).rep :=
      Classical.choose_spec (Projectivization.exists_smul_eq_mk_rep L (u • x.rep) hne)
    change c⁻¹ = u; rw [hmk, smul_smul] at hc
    have h1 : (((c * u : Lˣ) : L) - 1) • x.rep = 0 := by
      rw [sub_smul, one_smul, ← Units.smul_def, hc, sub_self]
    exact inv_eq_of_mul_eq_one_right (Units.ext
      (sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right x.rep_ne_zero)))

@[simp, grind =] theorem coe_fst_nonZeroAffineZeroEquivProjectiveZeroSetProdUnits_apply
    (L : Type*) [Field L] {R σ : Type*} [CommSemiring R] [Algebra R L] {F : MvPolynomial σ R}
    {d : ℕ} (hF : F.IsHomogeneous d)
    (v : {v : σ → L // v ≠ 0 ∧ _root_.MvPolynomial.aeval v F = 0}) :
    ((nonZeroAffineZeroEquivProjectiveZeroSetProdUnits L hF v).1 : Projectivization L (σ → L)) =
      Projectivization.mk L v.val v.property.1 := rfl

@[simp, grind =] theorem coe_nonZeroAffineZeroEquivProjectiveZeroSetProdUnits_symm_apply
    (L : Type*) [Field L] {R σ : Type*} [CommSemiring R] [Algebra R L] {F : MvPolynomial σ R}
    {d : ℕ} (hF : F.IsHomogeneous d) (xc : F.projectiveZeroSet L × Lˣ) :
    ((nonZeroAffineZeroEquivProjectiveZeroSetProdUnits L hF).symm xc : σ → L) =
      xc.2 • xc.1.val.rep := rfl

/-- For homogeneous `F` of positive degree `d > 0`, `{v : σ → L // aeval v F = 0}` decomposes into
`Unit ⊕ (F.projectiveZeroSet L) × Lˣ`. -/
@[expose] noncomputable def IsHomogeneous.affineZeroEquivUnitSumProjectiveZeroSetProdUnits
    (L : Type*) [Field L] {R σ : Type*} [CommSemiring R] [Algebra R L] {F : MvPolynomial σ R}
    {d : ℕ} (hF : F.IsHomogeneous d) (hd : 0 < d) :
    {v : σ → L // _root_.MvPolynomial.aeval v F = 0} ≃ Unit ⊕ F.projectiveZeroSet L × Lˣ := by
  have h0 : _root_.MvPolynomial.aeval (0 : σ → L) F = 0 := by
    have hsmul := hF.aeval_smul_of_algebra (0 : σ → L) (0 : L)
    rwa [zero_smul, zero_pow hd.ne', zero_smul] at hsmul
  exact Equiv.trans
    { toFun := fun v ↦
        have := Classical.propDecidable (v.val = 0)
        if hv0 : v.val = 0 then Sum.inl () else Sum.inr ⟨v.val, hv0, v.property⟩
      invFun := Sum.elim (fun _ ↦ ⟨0, h0⟩) (fun v ↦ ⟨v.val, v.property.2⟩)
      left_inv := fun v ↦ Subtype.ext (by by_cases hv0 : v.val = 0 <;> simp [hv0])
      right_inv := by
        rintro (⟨⟩ | ⟨v, hv0, _⟩)
        · simp
        · simp [hv0] }
    (Equiv.sumCongr (Equiv.refl Unit) (nonZeroAffineZeroEquivProjectiveZeroSetProdUnits L hF))

/-- The inverse of `affineZeroEquivUnitSumProjectiveZeroSetProdUnits` sends `Sum.inl u` to `0`. -/
@[simp, grind =]
theorem IsHomogeneous.coe_affineZeroEquivUnitSumProjectiveZeroSetProdUnits_symm_inl
    (L : Type*) [Field L] {R σ : Type*} [CommSemiring R] [Algebra R L] {F : MvPolynomial σ R}
    {d : ℕ} (hF : F.IsHomogeneous d) (hd : 0 < d) (u : Unit) :
    ((hF.affineZeroEquivUnitSumProjectiveZeroSetProdUnits L hd).symm (Sum.inl u) : σ → L) = 0 := rfl

/-- The inverse of `affineZeroEquivUnitSumProjectiveZeroSetProdUnits` sends `Sum.inr (x, c)` to
`c • x.rep`. -/
@[simp, grind =]
theorem IsHomogeneous.coe_affineZeroEquivUnitSumProjectiveZeroSetProdUnits_symm_inr
    (L : Type*) [Field L] {R σ : Type*} [CommSemiring R] [Algebra R L] {F : MvPolynomial σ R}
    {d : ℕ} (hF : F.IsHomogeneous d) (hd : 0 < d) (xc : F.projectiveZeroSet L × Lˣ) :
    ((hF.affineZeroEquivUnitSumProjectiveZeroSetProdUnits L hd).symm (Sum.inr xc) : σ → L) =
      xc.2 • xc.1.val.rep := rfl

/-- `affineZeroEquivUnitSumProjectiveZeroSetProdUnits` maps the origin `0` to `Sum.inl ()`. -/
@[simp, grind =]
theorem IsHomogeneous.affineZeroEquivUnitSumProjectiveZeroSetProdUnits_zero
    (L : Type*) [Field L] {R σ : Type*} [CommSemiring R] [Algebra R L] {F : MvPolynomial σ R}
    {d : ℕ} (hF : F.IsHomogeneous d) (hd : 0 < d)
    (h0 : _root_.MvPolynomial.aeval (0 : σ → L) F = 0) :
    hF.affineZeroEquivUnitSumProjectiveZeroSetProdUnits L hd ⟨0, h0⟩ = Sum.inl () := by
  simp [affineZeroEquivUnitSumProjectiveZeroSetProdUnits]

/-- `affineZeroEquivUnitSumProjectiveZeroSetProdUnits` maps a nonzero affine zero `v` into the
`Sum.inr` branch via `nonZeroAffineZeroEquivProjectiveZeroSetProdUnits`. -/
theorem IsHomogeneous.affineZeroEquivUnitSumProjectiveZeroSetProdUnits_of_ne_zero
    (L : Type*) [Field L] {R σ : Type*} [CommSemiring R] [Algebra R L] {F : MvPolynomial σ R}
    {d : ℕ} (hF : F.IsHomogeneous d) (hd : 0 < d)
    {v : {v : σ → L // _root_.MvPolynomial.aeval v F = 0}} (hv : v.val ≠ 0) :
    hF.affineZeroEquivUnitSumProjectiveZeroSetProdUnits L hd v =
      Sum.inr (nonZeroAffineZeroEquivProjectiveZeroSetProdUnits L hF ⟨v.val, hv, v.property⟩) := by
  simp [affineZeroEquivUnitSumProjectiveZeroSetProdUnits, hv]

/-- **Affine cone vs. projective zero set (`Nat.card` form).** Over a finite field `L` and a finite
index set `σ`, any homogeneous `F` of positive degree `d > 0` satisfies
`Nat.card {v : σ → L // aeval v F = 0} = 1 + (Nat.card L - 1) * Nat.card (F.projectiveZeroSet L)`.
-/
theorem IsHomogeneous.natCard_affineZero_eq (L : Type*) [Field L] [Finite L]
    {R σ : Type*} [CommSemiring R] [Algebra R L] [Finite σ] {F : MvPolynomial σ R} {d : ℕ}
    (hF : F.IsHomogeneous d) (hd : 0 < d) :
    Nat.card {v : σ → L // _root_.MvPolynomial.aeval v F = 0} =
      1 + (Nat.card L - 1) * Nat.card (F.projectiveZeroSet L) := by
  classical
  have : Fintype L := Fintype.ofFinite L
  have : Fintype σ := Fintype.ofFinite σ
  rw [Nat.card_congr (hF.affineZeroEquivUnitSumProjectiveZeroSetProdUnits L hd),
    Nat.card_sum, Nat.card_unique, Nat.card_prod, mul_comm]; congr 2
  rw [← Fintype.card_eq_nat_card, Fintype.card_units, Fintype.card_eq_nat_card]

/-- **Affine cone vs. projective zero set (`Fintype.card` form).** -/
theorem IsHomogeneous.card_affineZero_eq {L σ : Type*} [Field L] [Fintype L] [DecidableEq L]
    [Fintype σ] [DecidableEq σ] {F : MvPolynomial σ L} {d : ℕ} (hF : F.IsHomogeneous d)
    (hd : 0 < d) [Fintype (F.projectiveZeroSet L)] :
    Fintype.card {v : σ → L // eval v F = 0} =
      1 + (Fintype.card L - 1) * Fintype.card (F.projectiveZeroSet L) := by
  simpa only [aeval_eq_eval, Fintype.card_eq_nat_card] using hF.natCard_affineZero_eq L hd

/-- Inserting `0` at coordinate `i` into a nonzero tuple `b` yields a nonzero tuple. -/
theorem insertNth_zero_ne_zero {L : Type*} [Zero L] {n : ℕ} (i : Fin (n + 1))
    {b : Fin n → L} (hb : b ≠ 0) : Fin.insertNth (α := fun _ ↦ L) i 0 b ≠ 0 :=
  fun h0 ↦ hb (_root_.funext fun j ↦ by simpa using congr_fun h0 (i.succAbove j))

/-- **Chart–hyperplane stratification equivalence.** For any homogeneous polynomial
`F ∈ R[X_0, …, X_n]` of degree `d` (any `d : ℕ`) and any `i : Fin (n + 1)`, inserting `1`
(respectively `0`) at coordinate `i` gives a canonical equivalence between the `i`-th affine chart
zeros disjoint union the hyperplane-at-infinity projective zeros and `F.projectiveZeroSet L`. -/
@[expose]
noncomputable def IsHomogeneous.chartStratificationEquiv {R : Type*} [CommSemiring R] {n d : ℕ}
    {F : MvPolynomial (Fin (n + 1)) R} (hF : F.IsHomogeneous d) (L : Type*) [Field L]
    [Algebra R L] (i : Fin (n + 1)) :
    {a : Fin n → L // _root_.MvPolynomial.aeval a (TauCeti.dehomogenize i F) = 0} ⊕
        (TauCeti.restrictCoordZero i F).projectiveZeroSet L ≃
      F.projectiveZeroSet L where
  toFun
    | Sum.inl a => ⟨Projectivization.mk L (Fin.insertNth (α := fun _ ↦ L) i 1 a.val)
        (Fin.insertNth_one_ne_zero i a.val),
        (hF.mem_projectiveZeroSet_mk_iff _).mpr (by
          rw [← TauCeti.aeval_dehomogenize]; exact a.property)⟩
    | Sum.inr y => ⟨Projectivization.mk L (Fin.insertNth (α := fun _ ↦ L) i 0 y.val.rep)
        (insertNth_zero_ne_zero i y.val.rep_ne_zero),
        (hF.mem_projectiveZeroSet_mk_iff _).mpr (by
          rw [← TauCeti.aeval_restrictCoordZero]
          exact ((hF.restrictCoordZero i).mem_projectiveZeroSet_iff_aeval_rep y.val).mp y.property)⟩
  invFun x :=
    have := Classical.propDecidable (x.val.rep i = 0)
    if hxi : x.val.rep i = 0 then
      have hb_ne : (fun j : Fin n ↦ x.val.rep (i.succAbove j)) ≠ 0 := fun hb0 ↦
        x.val.rep_ne_zero <| _root_.funext fun l ↦
          Fin.succAboveCases i hxi (fun j ↦ congr_fun hb0 j) l
      have hins : Fin.insertNth (α := fun _ ↦ L) i 0 (fun j ↦ x.val.rep (i.succAbove j)) =
          x.val.rep := _root_.funext fun l ↦
        Fin.succAboveCases i (by simp [hxi]) (fun j ↦ Fin.insertNth_apply_succAbove i 0 _ j) l
      Sum.inr ⟨Projectivization.mk L (fun j ↦ x.val.rep (i.succAbove j)) hb_ne,
        ((hF.restrictCoordZero i).mem_projectiveZeroSet_mk_iff hb_ne).mpr (by
          rw [TauCeti.aeval_restrictCoordZero, hins]
          exact (hF.mem_projectiveZeroSet_iff_aeval_rep x.val).mp x.property)⟩
    else
      Sum.inl ⟨fun j ↦ x.val.rep (i.succAbove j) / x.val.rep i, by
        rw [TauCeti.aeval_dehomogenize, Fin.insertNth_one_div_eq_inv_smul i x.val.rep hxi,
          hF.aeval_smul_of_algebra, (hF.mem_projectiveZeroSet_iff_aeval_rep x.val).mp x.property,
            smul_zero]⟩
  left_inv := by
    rintro (a | y) <;> dsimp only
    · obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep L
        (Fin.insertNth (α := fun _ ↦ L) i 1 a.val) (Fin.insertNth_one_ne_zero i a.val)
      have hci : (Projectivization.mk L (Fin.insertNth (α := fun _ ↦ L) i 1 a.val)
          (Fin.insertNth_one_ne_zero i a.val)).rep i = (c : L) := by
        simpa [Units.smul_def] using congr_fun hc.symm i
      have hxi : (Projectivization.mk L (Fin.insertNth (α := fun _ ↦ L) i 1 a.val)
          (Fin.insertNth_one_ne_zero i a.val)).rep i ≠ 0 := hci ▸ c.ne_zero
      split_ifs with h0
      · exact (hxi h0).elim
      · congr 1; apply Subtype.ext; apply _root_.funext; intro j
        change (Projectivization.mk L (Fin.insertNth (α := fun _ ↦ L) i 1 a.val)
            (Fin.insertNth_one_ne_zero i a.val)).rep (i.succAbove j) /
            (Projectivization.mk L (Fin.insertNth (α := fun _ ↦ L) i 1 a.val)
            (Fin.insertNth_one_ne_zero i a.val)).rep i = a.val j
        have hcj : (Projectivization.mk L (Fin.insertNth (α := fun _ ↦ L) i 1 a.val)
            (Fin.insertNth_one_ne_zero i a.val)).rep (i.succAbove j) = (c : L) * a.val j := by
          simpa [Units.smul_def] using congr_fun hc.symm (i.succAbove j)
        rw [hcj, hci, mul_div_cancel_left₀ _ c.ne_zero]
    · have hb_ne := insertNth_zero_ne_zero i y.val.rep_ne_zero
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep L
        (Fin.insertNth (α := fun _ ↦ L) i 0 y.val.rep) hb_ne
      have hxi : (Projectivization.mk L (Fin.insertNth (α := fun _ ↦ L) i 0 y.val.rep)
          hb_ne).rep i = 0 := by simpa [Units.smul_def] using congr_fun hc.symm i
      split_ifs with h0
      · congr 1; apply Subtype.ext; change Projectivization.mk L _ _ = y.val
        conv_rhs => rw [← y.val.mk_rep]
        refine (Projectivization.mk_eq_mk_iff L _ _ _ _).mpr ⟨c, _root_.funext fun j ↦ ?_⟩
        simpa using congr_fun hc (i.succAbove j)
      · exact (h0 hxi).elim
  right_inv := by
    rintro ⟨x, hx⟩; dsimp only
    split_ifs with hxi <;> dsimp only <;> apply Subtype.ext <;> change Projectivization.mk L _ _ = x
    · set b : Fin n → L := fun j ↦ x.rep (i.succAbove j)
      have hb_ne : b ≠ 0 := fun hb0 ↦ x.rep_ne_zero <| _root_.funext fun l ↦
        Fin.succAboveCases i hxi (fun j ↦ congr_fun hb0 j) l
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep L b hb_ne
      conv_rhs => rw [← x.mk_rep]
      refine (Projectivization.mk_eq_mk_iff L _ _ _ _).mpr ⟨c, _root_.funext fun l ↦ ?_⟩
      exact Fin.succAboveCases i (by simp [hxi]) (fun j ↦ by simpa [b] using congr_fun hc j) l
    · conv_rhs => rw [← x.mk_rep]
      exact (Projectivization.mk_eq_mk_iff' L _ _ _ x.rep_ne_zero).mpr
        ⟨(x.rep i)⁻¹, (Fin.insertNth_one_div_eq_inv_smul i x.rep hxi).symm⟩

@[simp, grind =] theorem IsHomogeneous.coe_chartStratificationEquiv_apply_inl {R : Type*}
    [CommSemiring R] {n d : ℕ} {F : MvPolynomial (Fin (n + 1)) R} (hF : F.IsHomogeneous d)
    (L : Type*) [Field L] [Algebra R L] (i : Fin (n + 1))
    (a : {a : Fin n → L // _root_.MvPolynomial.aeval a (TauCeti.dehomogenize i F) = 0}) :
    (hF.chartStratificationEquiv L i (Sum.inl a) : Projectivization L (Fin (n + 1) → L)) =
      Projectivization.mk L (Fin.insertNth (α := fun _ ↦ L) i 1 a.val)
        (Fin.insertNth_one_ne_zero i a.val) := rfl

@[simp, grind =] theorem IsHomogeneous.coe_chartStratificationEquiv_apply_inr {R : Type*}
    [CommSemiring R] {n d : ℕ} {F : MvPolynomial (Fin (n + 1)) R} (hF : F.IsHomogeneous d)
    (L : Type*) [Field L] [Algebra R L] (i : Fin (n + 1))
    (y : (TauCeti.restrictCoordZero i F).projectiveZeroSet L) :
    (hF.chartStratificationEquiv L i (Sum.inr y) : Projectivization L (Fin (n + 1) → L)) =
      Projectivization.mk L (Fin.insertNth (α := fun _ ↦ L) i 0 y.val.rep)
        (insertNth_zero_ne_zero i y.val.rep_ne_zero) := rfl

/-- Evaluation of `chartStratificationEquiv` on an explicit representative `[b]` at infinity. -/
theorem IsHomogeneous.coe_chartStratificationEquiv_apply_inr_mk {R : Type*}
    [CommSemiring R] {n d : ℕ} {F : MvPolynomial (Fin (n + 1)) R} (hF : F.IsHomogeneous d)
    (L : Type*) [Field L] [Algebra R L] (i : Fin (n + 1)) {b : Fin n → L} (hb : b ≠ 0)
    (hbF : _root_.MvPolynomial.aeval b (TauCeti.restrictCoordZero i F) = 0) :
    (hF.chartStratificationEquiv L i (Sum.inr ⟨Projectivization.mk L b hb,
        ((hF.restrictCoordZero i).mem_projectiveZeroSet_mk_iff hb).mpr hbF⟩) :
        Projectivization L (Fin (n + 1) → L)) =
      Projectivization.mk L (Fin.insertNth (α := fun _ ↦ L) i 0 b)
        (insertNth_zero_ne_zero i hb) := by
  rw [coe_chartStratificationEquiv_apply_inr]
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep L b hb
  refine (Projectivization.mk_eq_mk_iff L _ _ _ _).mpr ⟨c, _root_.funext fun l ↦ ?_⟩
  exact Fin.succAboveCases i (by simp) (fun j ↦ by simpa using congr_fun hc j) l

/-- Inverse of `chartStratificationEquiv` on a projective zero `[v]` with `v i ≠ 0` (standard
affine chart `D_+(X_i)`). -/
theorem IsHomogeneous.chartStratificationEquiv_symm_mk_of_ne_zero {R : Type*} [CommSemiring R]
    {n d : ℕ} {F : MvPolynomial (Fin (n + 1)) R} (hF : F.IsHomogeneous d) (L : Type*) [Field L]
    [Algebra R L] (i : Fin (n + 1)) {v : Fin (n + 1) → L} (hv : v ≠ 0) (hvi : v i ≠ 0)
    (hvF : _root_.MvPolynomial.aeval v F = 0) :
    (hF.chartStratificationEquiv L i).symm
        ⟨Projectivization.mk L v hv, (hF.mem_projectiveZeroSet_mk_iff hv).mpr hvF⟩ =
      Sum.inl ⟨fun j ↦ v (i.succAbove j) / v i, by
        rw [TauCeti.aeval_dehomogenize, Fin.insertNth_one_div_eq_inv_smul i v hvi,
          hF.aeval_smul_of_algebra, hvF, smul_zero]⟩ := by
  apply (hF.chartStratificationEquiv L i).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  rw [coe_chartStratificationEquiv_apply_inl]
  exact ((Projectivization.mk_eq_mk_iff' L _ _ _ hv).mpr
    ⟨(v i)⁻¹, (Fin.insertNth_one_div_eq_inv_smul i v hvi).symm⟩).symm

/-- Inverse of `chartStratificationEquiv` on a projective zero `[v]` with `v i = 0` (hyperplane at
infinity `X_i = 0`). -/
theorem IsHomogeneous.chartStratificationEquiv_symm_mk_of_eq_zero {R : Type*} [CommSemiring R]
    {n d : ℕ} {F : MvPolynomial (Fin (n + 1)) R} (hF : F.IsHomogeneous d) (L : Type*) [Field L]
    [Algebra R L] (i : Fin (n + 1)) {v : Fin (n + 1) → L} (hv : v ≠ 0) (hvi : v i = 0)
    (hvF : _root_.MvPolynomial.aeval v F = 0) :
    (hF.chartStratificationEquiv L i).symm
        ⟨Projectivization.mk L v hv, (hF.mem_projectiveZeroSet_mk_iff hv).mpr hvF⟩ =
      Sum.inr ⟨Projectivization.mk L (fun j ↦ v (i.succAbove j)) (fun hb0 ↦ hv <|
          _root_.funext fun l ↦ Fin.succAboveCases i hvi (fun j ↦ congr_fun hb0 j) l),
        ((hF.restrictCoordZero i).mem_projectiveZeroSet_mk_iff _).mpr (by
          rw [TauCeti.aeval_restrictCoordZero, show Fin.insertNth (α := fun _ ↦ L) i 0
            (fun j ↦ v (i.succAbove j)) = v from _root_.funext fun l ↦
              Fin.succAboveCases i (by simp [hvi])
                (fun j ↦ Fin.insertNth_apply_succAbove i 0 _ j) l]
          exact hvF)⟩ := by
  have hins : Fin.insertNth (α := fun _ ↦ L) i 0 (fun j ↦ v (i.succAbove j)) = v :=
    _root_.funext fun l ↦
      Fin.succAboveCases i (by simp [hvi]) (fun j ↦ Fin.insertNth_apply_succAbove i 0 _ j) l
  have hbF : _root_.MvPolynomial.aeval (fun j ↦ v (i.succAbove j))
      (TauCeti.restrictCoordZero i F) = 0 := by
    rw [TauCeti.aeval_restrictCoordZero, hins]
    exact hvF
  apply (hF.chartStratificationEquiv L i).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  rw [coe_chartStratificationEquiv_apply_inr_mk (hbF := hbF)]
  exact ((Projectivization.mk_eq_mk_iff' L _ _ _ hv).mpr
    ⟨1, by rw [one_smul, hins]⟩).symm

/-- **Chart–hyperplane cardinality decomposition.** Over a finite field `L`, for any homogeneous
`F ∈ R[X_0, …, X_n]` of degree `d` and any `i : Fin (n + 1)`, `Nat.card (F.projectiveZeroSet L)`
equals the sum of the `i`-th affine chart point count and the hyperplane-at-infinity point count. -/
theorem IsHomogeneous.natCard_projectiveZeroSet_eq_add {R : Type*} [CommSemiring R] {n d : ℕ}
    {F : MvPolynomial (Fin (n + 1)) R} (hF : F.IsHomogeneous d) (L : Type*) [Field L] [Finite L]
    [Algebra R L] (i : Fin (n + 1)) :
    Nat.card (F.projectiveZeroSet L) =
      Nat.card {a : Fin n → L // _root_.MvPolynomial.aeval a (TauCeti.dehomogenize i F) = 0} +
        Nat.card ((TauCeti.restrictCoordZero i F).projectiveZeroSet L) := by
  rw [← Nat.card_congr (hF.chartStratificationEquiv L i), Nat.card_sum]

end AffineConeAndStratification

end MvPolynomial
