module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RepresentationTheory.ExteriorPower
public import TauCeti.RingTheory.MvPolynomial.Finrank

import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RepresentationTheory.Character
import TauCeti.LinearAlgebra.ExtensionBasis
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.RingTheory.MvPolynomial.LinearSubst
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import TauCeti.RingTheory.PowerSeries.Geometric.Subst

/-!
# Exterior-Power Trace Identities and Bigraded and Trigraded Solomon–Molien Series

This module proves the exterior-power trace generating polynomial over arbitrary commutative rings,
constructs the `Finset.finsuppAntidiag`-indexed monomial basis and pullback endomorphisms on
homogeneous polynomial submodules, proves the single-endomorphism formal Molien trace series over
algebraically closed fields for arbitrary endomorphisms via upper-triangularization, and derives
single-element character series and group-averaged $G$-invariant Hilbert series for the
Solomon–Molien bigraded (untwisted and $U$-twisted) and Orlik–Solomon–Terao trigraded
representations. This complements `TauCeti.RepresentationTheory.SymmetricAlgebra.Molien` (ungraded
symmetric-algebra Molien formula for finite-order operators) by handling arbitrary endomorphisms on
`MvPolynomial.homogeneousSubmodule` alongside `TauCeti.LinearAlgebra.ExteriorPower.Basis` and
`TauCeti.RepresentationTheory.ExteriorPower`.

## Main declarations

- `trace_exteriorPower_map_eq_coeff_det`, `sum_pow_mul_trace_exteriorPower_map`,
  `sum_pow_mul_trace_exteriorPower_map_finrank`: exterior-power trace generating polynomial.
- `homogeneousMonomialBasis`, `pullbackHomogeneousEnd`, `molienDenomSeries`, `molienSeries`,
  `mk_trace_pullbackHomogeneousEnd_eq_molienSeries`,
  `trace_pullbackHomogeneousEnd_eq_coeff_molienSeries`: homogeneous monomial basis and formal Molien
  trace series.
- `repInvariants`, `polyHomogeneousRep`, `bigradedRep`, `trigradedRep`,
  `finrank_repInvariants_eq_trace_sum`, `mk_bigraded_character_eq`,
  `mk_bigraded_tprod_character_eq`, `mk_trigraded_character_eq`,
  `mk_bigraded_invariants_finrank_eq`, `mk_bigraded_tprod_invariants_finrank_eq`,
  `mk_trigraded_invariants_finrank_eq`, `finTwoSwapRep`: Solomon–Molien and Orlik–Solomon–Terao
  series and rank-$2$ witness.
-/

@[expose] public section

namespace ComplexReflectionGroup

open scoped Polynomial PowerSeries TensorProduct

section ExteriorPowerTraces

/-- Over any commutative ring $R$, for a finite linearly ordered basis $b : \mathrm{Basis}\,I\,R\,M$
and $f : M \to_R M$, $\mathrm{tr}_R(\bigwedge^k f) = [X^k]\,\det(1 + X \cdot A_b(f))$. -/
theorem trace_exteriorPower_map_eq_coeff_det {R M I : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [LinearOrder I] [Fintype I] [DecidableEq I]
    (b : Module.Basis I R M) (f : M →ₗ[R] M) (k : ℕ) :
    LinearMap.trace R (⋀[R]^k M) (exteriorPower.map k f) =
      (Matrix.det (1 + (Polynomial.X : R[X]) •
        (LinearMap.toMatrix b b f).map Polynomial.C)).coeff k := by
  have hdec : ‹DecidableEq I› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  subst hdec
  rw [LinearMap.trace_eq_matrix_trace R (b.exteriorPower k) (exteriorPower.map k f),
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  change (∑ s : Set.powersetCard I k,
    LinearMap.toMatrix (b.exteriorPower k) (b.exteriorPower k) (exteriorPower.map k f) s s) = _
  refine Finset.sum_bij (fun (s : Set.powersetCard I k) _ ↦ s.val)
    (fun s _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.prop⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun t ht ↦ ⟨⟨t, (Finset.mem_powersetCard.mp ht).2⟩, Finset.mem_univ _, rfl⟩) fun s _ ↦ ?_
  rw [b.toMatrix_exteriorPower_map b k f s s]
  let e : Fin k ≃ s.val := (s.val.orderIsoOfFin s.prop).toEquiv
  have he : ∀ i : Fin k, (Set.powersetCard.ofFinEmbEquiv.symm s i : I) = (e i : I) := fun _ ↦ rfl
  simp_rw [he]; rw [← Matrix.det_transpose]
  have hmat : Matrix.transpose (Matrix.of fun i j : Fin k ↦
      LinearMap.toMatrix b b f (e j : I) (e i : I)) =
      ((LinearMap.toMatrix b b f).submatrix (Subtype.val : s.val → I) Subtype.val).submatrix e e :=
    Matrix.ext fun _ _ ↦ rfl
  rw [hmat, Matrix.det_submatrix_equiv_self]

private lemma sum_pow_mul_trace_exteriorPower_map_of_linearOrder {R M I : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [LinearOrder I] [Fintype I]
    (b : Module.Basis I R M) (f : M →ₗ[R] M) (t : R) :
    ∑ k ∈ Finset.range (Fintype.card I + 1),
      t ^ k * LinearMap.trace R (⋀[R]^k M) (exteriorPower.map k f) =
      LinearMap.det (LinearMap.id + t • f) := by
  simp_rw [trace_exteriorPower_map_eq_coeff_det b f]
  set P : R[X] :=
    Matrix.det (1 + (Polynomial.X : R[X]) • (LinearMap.toMatrix b b f).map Polynomial.C)
  have hdeg : P.natDegree ≤ Fintype.card I := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    fun m hm ↦ by
      rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
        Finset.powersetCard_eq_empty.mpr (by simpa using hm), Finset.sum_empty]
  calc
    ∑ k ∈ Finset.range (Fintype.card I + 1), t ^ k * P.coeff k
      = ∑ k ∈ Finset.range (Fintype.card I + 1), P.coeff k * t ^ k :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = P.eval t := (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) t).symm
    _ = Matrix.det (1 + t • LinearMap.toMatrix b b f) := by
        dsimp only [P]; rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
        congr 1; ext i j; by_cases hij : i = j <;> simpa [hij] using mul_comm _ t
    _ = LinearMap.det (LinearMap.id + t • f) := by
        rw [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id, map_smul]

/-- Over any commutative ring $R$, for any finite basis $b : \mathrm{Basis}\,I\,R\,M$ (with no
ordering or decidability assumption on $I$), $\sum_{k=0}^{|I|} t^k \mathrm{tr}_R(\bigwedge^k f) =
\det_R(\mathrm{id}_M + t f)$. -/
theorem sum_pow_mul_trace_exteriorPower_map {R M I : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Fintype I] (b : Module.Basis I R M) (f : M →ₗ[R] M) (t : R) :
    ∑ k ∈ Finset.range (Fintype.card I + 1),
      t ^ k * LinearMap.trace R (⋀[R]^k M) (exteriorPower.map k f) =
      LinearMap.det (LinearMap.id + t • f) := by
  simpa only [Fintype.card_fin] using
    sum_pow_mul_trace_exteriorPower_map_of_linearOrder (b.reindex (Fintype.equivFin I)) f t

/-- Basis-free exterior-power trace generating identity on any finite free $R$-module $M$:
$\sum_{k=0}^{\mathrm{finrank}_R M} t^k \mathrm{tr}_R(\bigwedge^k f) =
\det_R(\mathrm{id}_M + t f)$. -/
theorem sum_pow_mul_trace_exteriorPower_map_finrank {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Free R M] [Module.Finite R M] (f : M →ₗ[R] M) (t : R) :
    ∑ k ∈ Finset.range (Module.finrank R M + 1),
      t ^ k * LinearMap.trace R (⋀[R]^k M) (exteriorPower.map k f) =
      LinearMap.det (LinearMap.id + t • f) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · simpa only [Fintype.card_fin] using
      sum_pow_mul_trace_exteriorPower_map (Module.finBasis R M) f t

private lemma det_id_add_smul_transpose {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Finite I] (b : Module.Basis I R M) (f : M →ₗ[R] M) (t : R) :
    LinearMap.det (LinearMap.id + t • Module.Dual.transpose (R := R) f) =
      LinearMap.det (LinearMap.id + t • f) := by
  classical
  cases nonempty_fintype I
  have hmat : Matrix.transpose (LinearMap.toMatrix b.dualBasis b.dualBasis
      (LinearMap.id + t • Module.Dual.transpose (R := R) f)) =
      LinearMap.toMatrix b b (LinearMap.id + t • f) := by
    ext i j; rw [map_add, LinearMap.toMatrix_id, map_smul, map_add, LinearMap.toMatrix_id, map_smul]
    by_cases hij : i = j
    · subst hij
      simp [LinearMap.toMatrix_apply, Module.Dual.transpose_apply, Module.Basis.coord_apply]
    · simp [hij, Ne.symm hij, LinearMap.toMatrix_apply, Module.Dual.transpose_apply,
        Module.Basis.coord_apply]
  rw [← LinearMap.det_toMatrix b.dualBasis, ← Matrix.det_transpose, hmat, LinearMap.det_toMatrix]

end ExteriorPowerTraces

section HomogeneousPolynomialPullback

open MvPolynomial

section MonomialBasis
variable {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]

/-- Monomial basis of `MvPolynomial.homogeneousSubmodule ι R m` indexed by
`(Finset.univ : Finset ι).finsuppAntidiag m`, reindexing `TauCeti.homogeneousMonomialBasis`. -/
noncomputable def homogeneousMonomialBasis (m : ℕ) :
    Module.Basis ((Finset.univ : Finset ι).finsuppAntidiag m) R (homogeneousSubmodule ι R m) :=
  (TauCeti.homogeneousMonomialBasis m).reindex (Equiv.subtypeEquiv (Equiv.refl _) fun d ↦ by
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum])

lemma homogeneousMonomialBasis_def (m : ℕ) : homogeneousMonomialBasis (R := R) (ι := ι) m =
    (TauCeti.homogeneousMonomialBasis m).reindex (Equiv.subtypeEquiv (Equiv.refl _) fun d ↦ by
      simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]) := rfl

@[simp, grind =]
lemma coe_homogeneousMonomialBasis_apply (m : ℕ) (d : (Finset.univ : Finset ι).finsuppAntidiag m) :
    ((homogeneousMonomialBasis (R := R) m d : homogeneousSubmodule ι R m) : MvPolynomial ι R) =
      monomial d.val 1 := by simp [homogeneousMonomialBasis_def]

@[simp, grind =]
lemma homogeneousMonomialBasis_repr_apply (m : ℕ) (p : homogeneousSubmodule ι R m)
    (d : (Finset.univ : Finset ι).finsuppAntidiag m) :
    (homogeneousMonomialBasis m).repr p d = p.val.coeff d.val := by
      simp [homogeneousMonomialBasis_def]
end MonomialBasis

private noncomputable def pullbackPolyAlgHom {R V W ι₁ ι₂ : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ R V) (b₂ : Module.Basis ι₂ R W) (f : W →ₗ[R] V) :
    MvPolynomial ι₁ R →ₐ[R] MvPolynomial ι₂ R :=
  aeval fun i ↦ ∑ j : ι₂, C (b₁.coord i (f (b₂ j))) * X j

private lemma pullbackPolyAlgHom_X {R V W ι₁ ι₂ : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ R V) (b₂ : Module.Basis ι₂ R W) (f : W →ₗ[R] V) (i : ι₁) :
    pullbackPolyAlgHom b₁ b₂ f (X i) = ∑ j : ι₂, C (b₁.coord i (f (b₂ j))) * X j := aeval_X _ i

private lemma pullbackPolyAlgHom_id {R V ι : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    [Fintype ι] (b : Module.Basis ι R V) :
    pullbackPolyAlgHom b b LinearMap.id = AlgHom.id R (MvPolynomial ι R) := by
  classical
  refine algHom_ext fun i ↦ ?_
  rw [pullbackPolyAlgHom_X, AlgHom.id_apply, Finset.sum_eq_single i]
  · simp [Module.Basis.coord_apply]
  · intro j _ hji; simp [Module.Basis.coord_apply, Finsupp.single_eq_of_ne hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma pullbackPolyAlgHom_comp {R U V W ι₁ ι₂ ι₃ : Type*} [CommSemiring R]
    [AddCommMonoid U] [Module R U] [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    [Fintype ι₂] [Fintype ι₃] (b₁ : Module.Basis ι₁ R U) (b₂ : Module.Basis ι₂ R V)
    (b₃ : Module.Basis ι₃ R W) (f : V →ₗ[R] U) (g : W →ₗ[R] V) :
    pullbackPolyAlgHom b₁ b₃ (f.comp g) =
      (pullbackPolyAlgHom b₂ b₃ g).comp (pullbackPolyAlgHom b₁ b₂ f) := by
  refine algHom_ext fun i ↦ ?_
  rw [pullbackPolyAlgHom_X, AlgHom.comp_apply, pullbackPolyAlgHom_X, map_sum]
  simp_rw [map_mul, algHom_C, algebraMap_eq, pullbackPolyAlgHom_X, Finset.mul_sum, ← mul_assoc,
    ← C_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, ← map_sum]; congr 2; rw [LinearMap.comp_apply]
  have hrepr := congrArg (fun v ↦ b₁.coord i (f v)) (b₂.sum_repr (g (b₃ j))).symm
  simpa only [map_sum, map_smul, Module.Basis.coord_apply, smul_eq_mul, mul_comm] using hrepr

private noncomputable def pullbackHomogeneousMap {R V ι₁ ι₂ : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ R V) (b₂ : Module.Basis ι₂ R V) (m : ℕ) :
    homogeneousSubmodule ι₁ R m →ₗ[R] homogeneousSubmodule ι₂ R m where
  toFun p := ⟨pullbackPolyAlgHom b₁ b₂ LinearMap.id p.val, (mem_homogeneousSubmodule m _).mpr <| by
    simpa only [pullbackPolyAlgHom, one_mul] using
      ((mem_homogeneousSubmodule m p.val).mp p.property).aeval _ fun _ ↦
        IsHomogeneous.sum _ _ _ fun _ _ ↦ isHomogeneous_C_mul_X _ _⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

section PullbackEnd
variable {R V ι : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] [Fintype ι]

/-- Restricted $R$-linear endomorphism $S^m(\alpha^*)$ on `MvPolynomial.homogeneousSubmodule ι R m`
induced by pulling back along $\alpha : V \to_R V$ with respect to a finite basis $b$ of $V$. -/
noncomputable def pullbackHomogeneousEnd (b : Module.Basis ι R V) (α : V →ₗ[R] V) (m : ℕ) :
    Module.End R (homogeneousSubmodule ι R m) where
  toFun p := ⟨aeval (fun i ↦ ∑ j : ι, C (b.coord i (α (b j))) * X j) p.val,
    (mem_homogeneousSubmodule m _).mpr <| by
      simpa only [one_mul] using ((mem_homogeneousSubmodule m p.val).mp p.property).aeval _ fun _ ↦
        IsHomogeneous.sum _ _ _ fun _ _ ↦ isHomogeneous_C_mul_X _ _⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

lemma pullbackHomogeneousEnd_def (b : Module.Basis ι R V) (α : V →ₗ[R] V) (m : ℕ) :
    pullbackHomogeneousEnd b α m =
      { toFun := fun p ↦ ⟨aeval (fun i ↦ ∑ j : ι, C (b.coord i (α (b j))) * X j) p.val,
          (pullbackHomogeneousEnd b α m p).property⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) } := rfl

@[simp, grind =]
lemma coe_pullbackHomogeneousEnd_apply (b : Module.Basis ι R V) (α : V →ₗ[R] V) (m : ℕ)
    (p : homogeneousSubmodule ι R m) : (pullbackHomogeneousEnd b α m p : MvPolynomial ι R) =
      aeval (fun i ↦ ∑ j : ι, C (b.coord i (α (b j))) * X j) p.val := rfl

@[simp]
lemma pullbackHomogeneousEnd_id (b : Module.Basis ι R V) (m : ℕ) :
    pullbackHomogeneousEnd b LinearMap.id m = LinearMap.id := by
  ext p : 1; apply Subtype.ext; exact DFunLike.congr_fun (pullbackPolyAlgHom_id b) p.val

/-- Contravariant composition law $S^m((\alpha \circ \beta)^*) = S^m(\beta^*) \circ S^m(\alpha^*)$
for `ComplexReflectionGroup.pullbackHomogeneousEnd`. -/
theorem pullbackHomogeneousEnd_comp (b : Module.Basis ι R V) (α β : V →ₗ[R] V) (m : ℕ) :
    pullbackHomogeneousEnd b (α.comp β) m =
      (pullbackHomogeneousEnd b β m).comp (pullbackHomogeneousEnd b α m) := by
  ext p : 1; apply Subtype.ext; exact DFunLike.congr_fun (pullbackPolyAlgHom_comp b b b α β) p.val
end PullbackEnd

/-- Over any commutative ring $R$, the trace of `pullbackHomogeneousEnd b α m` is independent of
the choice of finite basis $b$ of $V$. -/
theorem trace_pullbackHomogeneousEnd_eq {R V ι₁ ι₂ : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [Fintype ι₁] [Fintype ι₂] (b₁ : Module.Basis ι₁ R V) (b₂ : Module.Basis ι₂ R V)
    (α : V →ₗ[R] V) (m : ℕ) :
    LinearMap.trace R (homogeneousSubmodule ι₁ R m) (pullbackHomogeneousEnd b₁ α m) =
      LinearMap.trace R (homogeneousSubmodule ι₂ R m) (pullbackHomogeneousEnd b₂ α m) := by
  let e : homogeneousSubmodule ι₁ R m ≃ₗ[R] homogeneousSubmodule ι₂ R m :=
    LinearEquiv.ofLinearMap (pullbackHomogeneousMap b₁ b₂ m) (pullbackHomogeneousMap b₂ b₁ m)
      (LinearMap.ext fun q ↦ Subtype.ext <| by
        simpa [pullbackHomogeneousMap, pullbackPolyAlgHom_id] using
          DFunLike.congr_fun
            (pullbackPolyAlgHom_comp b₂ b₁ b₂ LinearMap.id LinearMap.id).symm q.val)
      (LinearMap.ext fun p ↦ Subtype.ext <| by
        simpa [pullbackHomogeneousMap, pullbackPolyAlgHom_id] using
          DFunLike.congr_fun
            (pullbackPolyAlgHom_comp b₁ b₂ b₁ LinearMap.id LinearMap.id).symm p.val)
  have hconj : e.symm.conj (pullbackHomogeneousEnd b₂ α m) = pullbackHomogeneousEnd b₁ α m := by
    ext p : 1; apply Subtype.ext
    have hcomp := DFunLike.congr_fun
      ((pullbackPolyAlgHom_comp b₁ b₂ b₁ α LinearMap.id).symm.trans (by rw [LinearMap.comp_id]))
      p.val
    rw [AlgHom.comp_apply, ← LinearMap.id_comp α,
      pullbackPolyAlgHom_comp b₁ b₂ b₂ LinearMap.id α, AlgHom.comp_apply] at hcomp
    exact hcomp
  rw [← hconj, LinearMap.trace_conj' (pullbackHomogeneousEnd b₂ α m) e.symm]

end HomogeneousPolynomialPullback

section MolienDenomAndInverse
variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Fintype ι] [DecidableEq ι]

/-- Molien denominator formal power series $D_b(\alpha; X) := \det(1 - X \cdot A_b(\alpha))$. -/
noncomputable def molienDenomSeries (b : Module.Basis ι R V) (α : V →ₗ[R] V) : R⟦X⟧ :=
  Matrix.det (1 - (PowerSeries.X : R⟦X⟧) • (LinearMap.toMatrix b b α).map PowerSeries.C)

lemma molienDenomSeries_def (b : Module.Basis ι R V) (α : V →ₗ[R] V) : molienDenomSeries b α =
    Matrix.det (1 - (PowerSeries.X : R⟦X⟧) • (LinearMap.toMatrix b b α).map PowerSeries.C) := rfl

@[simp, grind =]
theorem constantCoeff_molienDenomSeries (b : Module.Basis ι R V) (α : V →ₗ[R] V) :
    PowerSeries.constantCoeff (molienDenomSeries b α) = 1 := by
  rw [molienDenomSeries_def, RingHom.map_det]
  have hm : (PowerSeries.constantCoeff (R := R)).mapMatrix
      (1 - (PowerSeries.X : R⟦X⟧) • (LinearMap.toMatrix b b α).map PowerSeries.C) = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [hm, Matrix.det_one]

/-- Formal Molien series $M_b(\alpha; X) := D_b(\alpha; X)^{-1} \in R⟦X⟧$. -/
noncomputable def molienSeries (b : Module.Basis ι R V) (α : V →ₗ[R] V) : R⟦X⟧ :=
  PowerSeries.invOfUnit (molienDenomSeries b α) 1

lemma molienSeries_def (b : Module.Basis ι R V) (α : V →ₗ[R] V) :
    molienSeries b α = PowerSeries.invOfUnit (molienDenomSeries b α) 1 := rfl

@[simp, grind =]
theorem constantCoeff_molienSeries (b : Module.Basis ι R V) (α : V →ₗ[R] V) :
    PowerSeries.constantCoeff (molienSeries b α) = 1 := by simp [molienSeries_def]

@[simp]
theorem molienDenomSeries_mul_molienSeries (b : Module.Basis ι R V) (α : V →ₗ[R] V) :
    molienDenomSeries b α * molienSeries b α = 1 :=
  PowerSeries.mul_invOfUnit (molienDenomSeries b α) 1 (constantCoeff_molienDenomSeries b α)

@[simp]
theorem molienSeries_mul_molienDenomSeries (b : Module.Basis ι R V) (α : V →ₗ[R] V) :
    molienSeries b α * molienDenomSeries b α = 1 := by
  rw [mul_comm, molienDenomSeries_mul_molienSeries]
end MolienDenomAndInverse

section MolienTraceSeries

open MvPolynomial

private lemma coeff_molienDenomSeries_eq_trace {R V ι : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R V) (α : V →ₗ[R] V) (k : ℕ) :
    PowerSeries.coeff k (molienDenomSeries b α) =
      LinearMap.trace R (⋀[R]^k V) (exteriorPower.map k (-α)) := by
  let e := Fintype.equivFin ι
  let b' := b.reindex e
  have hreind : molienDenomSeries b α = molienDenomSeries b' α := by
    rw [molienDenomSeries_def, molienDenomSeries_def, ← Matrix.det_submatrix_equiv_self e.symm]
    congr 1; ext i j; by_cases hij : i = j <;> simp [b', hij, LinearMap.toMatrix_apply]
  have hpoly : molienDenomSeries b' α = Polynomial.coeToPowerSeries.ringHom (Matrix.det
      (1 + (Polynomial.X : R[X]) • (LinearMap.toMatrix b' b' (-α)).map Polynomial.C)) := by
    rw [molienDenomSeries_def, RingHom.map_det]
    congr 1; ext i j; by_cases hij : i = j <;> simpa [hij, sub_eq_add_neg] using mul_comm _ _
  rw [hreind, hpoly, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
    ← trace_exteriorPower_map_eq_coeff_det b' (-α) k]

/-- Over any commutative ring $R$, `molienDenomSeries` is independent of the finite basis of $V$. -/
theorem molienDenomSeries_eq_of_basis {R V ι₁ ι₂ : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (b₁ : Module.Basis ι₁ R V) (b₂ : Module.Basis ι₂ R V) (α : V →ₗ[R] V) :
    molienDenomSeries b₁ α = molienDenomSeries b₂ α := by
  ext k; rw [coeff_molienDenomSeries_eq_trace, coeff_molienDenomSeries_eq_trace]

/-- Over any commutative ring $R$, `molienSeries` is independent of the finite basis of $V$. -/
theorem molienSeries_eq_of_basis {R V ι₁ ι₂ : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (b₁ : Module.Basis ι₁ R V) (b₂ : Module.Basis ι₂ R V) (α : V →ₗ[R] V) :
    molienSeries b₁ α = molienSeries b₂ α := by
  rw [molienSeries_def, molienSeries_def, molienDenomSeries_eq_of_basis b₁ b₂ α]

/-- Over a field $K$, `molienSeries b α` agrees with `(molienDenomSeries b α)⁻¹` in $K⟦X⟧$. -/
theorem molienSeries_eq_inv {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V) (α : V →ₗ[K] V) :
    molienSeries b α = (molienDenomSeries b α)⁻¹ :=
  PowerSeries.invOfUnit_eq' (molienDenomSeries b α) 1 (by simp)

private lemma coeff_linearSubst_monomial_of_isUpperTriangular {R : Type*} [CommSemiring R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsUpperTriangular) (d : Fin n →₀ ℕ) :
    (MvPolynomial.linearSubst A (monomial d 1)).coeff d = ∏ i : Fin n, A i i ^ d i := by
  rw [MvPolynomial.coeff_linearSubst_eq_coeff_rescale_of_least_weight (monomial d 1) A Fin.val
      (fun i j hij hne ↦ (lt_trichotomy i j).resolve_right fun h ↦
        h.elim hij fun hgt ↦ hne (hA hgt))
      d (fun β hβ ↦ by rw [Finset.mem_singleton.mp (support_monomial_subset hβ)]),
    MvPolynomial.coeff_rescale, coeff_monomial, ite_eq_left rfl, mul_one,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]

private lemma exists_basis_isUpperTriangular {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {n : ℕ}
    (hn : Module.finrank K V = n) (f : Module.End K V) :
    ∃ b : Module.Basis (Fin n) K V, (LinearMap.toMatrix b b f).IsUpperTriangular := by
  induction n generalizing V with
  | zero =>
    have : Subsingleton V := Module.finrank_zero_iff.mp hn
    exact ⟨Module.Basis.empty V, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    have : Nontrivial V := (Module.finrank_pos_iff (R := K)).mp (by omega)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
    obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
    rw [Module.End.mem_eigenspace_iff] at hv₀_mem
    let L : Submodule K V := K ∙ v₀
    have hL_dim : Module.finrank K L = 1 := finrank_span_singleton hv₀_ne
    have hQ_dim : Module.finrank K (V ⧸ L) = m := by
      have := Submodule.finrank_quotient_add_finrank L; omega
    have hfL : L ≤ L.comap f := by
      rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_comap, hv₀_mem]
      exact Submodule.smul_mem L μ (Submodule.subset_span rfl)
    obtain ⟨bQ, hbQ⟩ := ih hQ_dim (L.mapQ L f hfL)
    let bL : Module.Basis (Fin 1) K L :=
      (Module.Basis.singleton (Fin 1) K).map (LinearEquiv.toSpanNonzeroSingleton K V v₀ hv₀_ne)
    have hbL : (LinearMap.toMatrixAlgEquiv bL
        (f.restrict fun _ hx ↦ Submodule.mem_comap.mp (hfL hx))).IsUpperTriangular :=
      fun i j hij ↦ absurd hij (by fin_cases i; fin_cases j; simp)
    let eFin : Fin (1 + m) ≃o Fin (m + 1) := Fin.castOrderIso (Nat.add_comm 1 m)
    refine ⟨(TauCeti.extensionBasis L bL bQ).reindex eFin.toEquiv, fun i j hij ↦ ?_⟩
    simpa [LinearMap.toMatrix_apply, LinearMap.toMatrixAlgEquiv_apply] using
      TauCeti.toMatrixAlgEquiv_extensionBasis_isUpperTriangular L bL bQ hfL hbL hbQ
        (eFin.symm.lt_iff_lt.mpr hij)

/-- Over an algebraically closed field $K$, for any finite basis $b : \mathrm{Basis}\,\iota\,K\,V$
with decidable index equality and any $K$-linear endomorphism $\alpha : V \to_K V$ (not assumed
semisimple), $\sum_{m=0}^\infty \mathrm{tr}_K(S^m(\alpha^*)) X^m = M_b(\alpha; X)$. -/
theorem mk_trace_pullbackHomogeneousEnd_eq_molienSeries {K V ι : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K V) (α : V →ₗ[K] V) :
    PowerSeries.mk (fun m ↦
      LinearMap.trace K (homogeneousSubmodule ι K m) (pullbackHomogeneousEnd b α m)) =
      molienSeries b α := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  obtain ⟨bFin, hbFin_ut⟩ := exists_basis_isUpperTriangular (Module.finrank_eq_card_basis b) α
  let n := Fintype.card ι
  set A := LinearMap.toMatrix bFin bFin α
  have hsubst : aeval (fun i : Fin n ↦ ∑ j : Fin n, C (bFin.coord i (α (bFin j))) * X j) =
      MvPolynomial.linearSubst A := by
    rw [MvPolynomial.linearSubst_eq_aeval]; congr 1; funext i
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [A, LinearMap.toMatrix_apply, Module.Basis.coord_apply]
  have hmk : PowerSeries.mk (fun m ↦
      LinearMap.trace K (homogeneousSubmodule ι K m) (pullbackHomogeneousEnd b α m)) =
      ∏ i : Fin n, PowerSeries.mk (fun k ↦ A i i ^ k) := by
    ext m
    rw [PowerSeries.coeff_mk, trace_pullbackHomogeneousEnd_eq b bFin α m,
      LinearMap.trace_eq_matrix_trace K (homogeneousMonomialBasis m)
        (pullbackHomogeneousEnd bFin α m),
      Matrix.trace, PowerSeries.coeff_prod]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, homogeneousMonomialBasis_repr_apply,
      coe_pullbackHomogeneousEnd_apply, coe_homogeneousMonomialBasis_apply, PowerSeries.coeff_mk]
    rw [← Finset.sum_coe_sort (s := (Finset.univ : Finset (Fin n)).finsuppAntidiag m)]
    exact Finset.sum_congr rfl fun d _ ↦ DFunLike.congr_fun hsubst (monomial d.val 1) ▸
      coeff_linearSubst_monomial_of_isUpperTriangular hbFin_ut d.val
  have hdenom_ut : molienDenomSeries bFin α =
      ∏ i : Fin n, (1 - PowerSeries.C (A i i) * PowerSeries.X) := by
    have hut : (1 - (PowerSeries.X : K⟦X⟧) • A.map PowerSeries.C).IsUpperTriangular :=
      fun i j hij ↦ by have hij_ne : (i : Fin n) ≠ j := ne_of_gt hij; simp [hij_ne, hbFin_ut hij]
    rw [molienDenomSeries_def, Matrix.det_of_isUpperTriangular hut]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [PowerSeries.X_mul]
  have hmul1 : (∏ i : Fin n, PowerSeries.mk (fun k ↦ A i i ^ k)) * molienDenomSeries b α = 1 := by
    rw [molienDenomSeries_eq_of_basis b bFin α, hdenom_ut, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦
      TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (A i i)
  rw [hmk, ← mul_one (∏ i : Fin n, _), ← molienDenomSeries_mul_molienSeries b α, ← mul_assoc,
    hmul1, one_mul]

/-- Degree-$m$ coefficient form of Molien's trace identity over an algebraically closed field $K$:
$\mathrm{tr}_K(S^m(\alpha^*)) = [X^m]\, M_b(\alpha; X)$. -/
theorem trace_pullbackHomogeneousEnd_eq_coeff_molienSeries {K V ι : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K V) (α : V →ₗ[K] V) (m : ℕ) :
    LinearMap.trace K (homogeneousSubmodule ι K m) (pullbackHomogeneousEnd b α m) =
      PowerSeries.coeff m (molienSeries b α) := by
  rw [← mk_trace_pullbackHomogeneousEnd_eq_molienSeries b α, PowerSeries.coeff_mk]

end MolienTraceSeries

section RepInvariantsAndGradedReps

open MvPolynomial

/-- $G$-invariant submodule $\{w \in W \mid \forall g \in G,\; \rho(g)(w) = w\}$ of an $R$-linear
representation $\rho : \mathrm{Representation}\,R\,G\,W$ over a semiring $R$, agreeing with
`Representation.invariants` (`repInvariants_eq_invariants`) while avoiding `AddCommMonoid` diamond
synthesis on tensor products with `MvPolynomial.homogeneousSubmodule`. -/
def repInvariants {R G W : Type*} [Semiring R] [Monoid G] [AddCommMonoid W] [Module R W]
    (ρ : Representation R G W) : Submodule R W where
  carrier := {w | ∀ g : G, ρ g w = w}
  zero_mem' g := map_zero (ρ g)
  add_mem' {x y} hx hy g := by rw [map_add, hx g, hy g]
  smul_mem' c {x} hx g := by rw [map_smul, hx g]

lemma repInvariants_def {R G W : Type*} [Semiring R] [Monoid G] [AddCommMonoid W] [Module R W]
    (ρ : Representation R G W) : (repInvariants ρ : Set W) = {w | ∀ g : G, ρ g w = w} := rfl

@[simp, grind =]
lemma mem_repInvariants_iff {R G W : Type*} [Semiring R] [Monoid G] [AddCommMonoid W] [Module R W]
    (ρ : Representation R G W) (w : W) : w ∈ repInvariants ρ ↔ ∀ g : G, ρ g w = w := Iff.rfl

/-- Agreement of `ComplexReflectionGroup.repInvariants` with `Representation.invariants`. -/
theorem repInvariants_eq_invariants {R G W : Type*} [CommRing R] [Group G] [AddCommGroup W]
    [Module R W] (ρ : Representation R G W) : repInvariants ρ = ρ.invariants := by
  ext w; simp [Representation.mem_invariants]

variable {R G V ι : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V] [Fintype ι]

/-- Degree-$m$ homogeneous polynomial representation of $G$ on `homogeneousSubmodule ι R m`, where
$g \in G$ acts via $S^m(\rho(g^{-1})^*)$. -/
noncomputable def polyHomogeneousRep (b : Module.Basis ι R V) (ρ : Representation R G V) (m : ℕ) :
    Representation R G (homogeneousSubmodule ι R m) where
  toFun g := pullbackHomogeneousEnd b (ρ g⁻¹) m
  map_one' := by rw [inv_one, map_one, Module.End.one_eq_id, pullbackHomogeneousEnd_id]; rfl
  map_mul' g h := by
    rw [mul_inv_rev, map_mul, Module.End.mul_eq_comp, pullbackHomogeneousEnd_comp]; rfl

lemma polyHomogeneousRep_def (b : Module.Basis ι R V) (ρ : Representation R G V) (m : ℕ) :
    polyHomogeneousRep b ρ m =
      { toFun := fun g ↦ pullbackHomogeneousEnd b (ρ g⁻¹) m,
        map_one' := (polyHomogeneousRep b ρ m).map_one',
        map_mul' := (polyHomogeneousRep b ρ m).map_mul' } := rfl

@[simp, grind =]
lemma polyHomogeneousRep_apply (b : Module.Basis ι R V) (ρ : Representation R G V) (m : ℕ)
    (g : G) : polyHomogeneousRep b ρ m g = pullbackHomogeneousEnd b (ρ g⁻¹) m := rfl

/-- Bigraded $(m, j)$-component representation $S^m(V^*) \otimes_R \bigwedge_R^j V^*$ of $G$,
built via `Representation.exteriorPower` on `ρ.dual`. -/
noncomputable def bigradedRep (b : Module.Basis ι R V) (ρ : Representation R G V) (m j : ℕ) :
    Representation R G ((homogeneousSubmodule ι R m) ⊗[R] (⋀[R]^j (Module.Dual R V))) :=
  (polyHomogeneousRep b ρ m).tprod (ρ.dual.exteriorPower j)

lemma bigradedRep_def (b : Module.Basis ι R V) (ρ : Representation R G V) (m j : ℕ) :
    bigradedRep b ρ m j = (polyHomogeneousRep b ρ m).tprod (ρ.dual.exteriorPower j) := rfl

@[simp, grind =]
lemma bigradedRep_apply_tmul (b : Module.Basis ι R V) (ρ : Representation R G V) (m j : ℕ) (g : G)
    (p : homogeneousSubmodule ι R m) (ω : ⋀[R]^j (Module.Dual R V)) :
    bigradedRep b ρ m j g (p ⊗ₜ[R] ω) = pullbackHomogeneousEnd b (ρ g⁻¹) m p ⊗ₜ[R]
      exteriorPower.map j (Module.Dual.transpose (R := R) (ρ g⁻¹)) ω := by simp [bigradedRep_def]

/-- Trigraded $(m, j, k)$-component Orlik–Solomon–Terao representation
$S^m(V^*) \otimes_R \bigl(\bigwedge_R^j V^* \otimes_R \bigwedge_R^k V\bigr)$ of $G$. -/
noncomputable def trigradedRep (b : Module.Basis ι R V) (ρ : Representation R G V) (m j k : ℕ) :
    Representation R G
      ((homogeneousSubmodule ι R m) ⊗[R] ((⋀[R]^j (Module.Dual R V)) ⊗[R] (⋀[R]^k V))) :=
  (polyHomogeneousRep b ρ m).tprod ((ρ.dual.exteriorPower j).tprod (ρ.exteriorPower k))

lemma trigradedRep_def (b : Module.Basis ι R V) (ρ : Representation R G V) (m j k : ℕ) :
    trigradedRep b ρ m j k =
      (polyHomogeneousRep b ρ m).tprod ((ρ.dual.exteriorPower j).tprod (ρ.exteriorPower k)) := rfl

@[simp, grind =]
lemma trigradedRep_apply_tmul (b : Module.Basis ι R V) (ρ : Representation R G V) (m j k : ℕ)
    (g : G) (p : homogeneousSubmodule ι R m) (ω : ⋀[R]^j (Module.Dual R V)) (η : ⋀[R]^k V) :
    trigradedRep b ρ m j k g (p ⊗ₜ[R] (ω ⊗ₜ[R] η)) = pullbackHomogeneousEnd b (ρ g⁻¹) m p ⊗ₜ[R]
      (exteriorPower.map j (Module.Dual.transpose (R := R) (ρ g⁻¹)) ω ⊗ₜ[R]
        exteriorPower.map k (ρ g) η) := by simp [trigradedRep_def]

end RepInvariantsAndGradedReps

section SolomonMolienAndOSTSeries

open MvPolynomial

private noncomputable def conjRep {R G W U : Type*} [Semiring R] [Monoid G]
    [AddCommMonoid W] [Module R W] [AddCommMonoid U] [Module R U]
    (e : W ≃ₗ[R] U) (ρ : Representation R G W) : Representation R G U where
  toFun g := e.toLinearMap ∘ₗ ρ g ∘ₗ e.symm.toLinearMap
  map_one' := by ext u; simp
  map_mul' g h := by ext u; simp

/-- Reynolds trace-averaging dimension identity: for a finite group $G$ with
`IsUnit (Fintype.card G : K)`, any finite free $K$-linear representation $\rho$ satisfies
$\dim_K W^G = |G|^{-1} \sum_{g \in G} \mathrm{tr}_K(\rho(g))$. -/
theorem finrank_repInvariants_eq_trace_sum {K G W : Type*} [Field K] [Group G] [Fintype G]
    [AddCommMonoid W] [Module K W] [Module.Free K W] [Module.Finite K W]
    (hG : IsUnit (Fintype.card G : K)) (ρ : Representation K G W) :
    (Module.finrank K (repInvariants ρ) : K) =
      (Fintype.card G : K)⁻¹ * ∑ g : G, LinearMap.trace K W (ρ g) := by
  classical
  let bW := Module.Free.chooseBasis K W
  have : Fintype (Module.Free.ChooseBasisIndex K W) :=
    Fintype.ofFinite (Module.Free.ChooseBasisIndex K W)
  have heq : Module.finrank K (repInvariants (conjRep bW.repr ρ)) =
      Module.finrank K (repInvariants ρ) :=
    LinearEquiv.finrank_eq
      { toFun := fun u ↦ ⟨bW.repr.symm u.val, fun g ↦ by
          simpa [conjRep] using congrArg bW.repr.symm (u.property g)⟩
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp
        invFun := fun w ↦ ⟨bW.repr w.val, fun g ↦ by simp [conjRep, w.property g]⟩
        left_inv := fun _ ↦ by ext; simp
        right_inv := fun _ ↦ by ext; simp }
  have hchar := @Representation.card_inv_mul_sum_char_eq_finrank G K _ _ _ _ _ _
    (conjRep bW.repr ρ) _ (invertibleOfNonzero (by rw [Nat.card_eq_fintype_card]; exact hG.ne_zero))
  rw [← heq, repInvariants_eq_invariants, ← hchar, Nat.card_eq_fintype_card]
  congr 1; refine Finset.sum_congr rfl fun g _ ↦ ?_
  let bStd : Module.Basis (Module.Free.ChooseBasisIndex K W) K
      (Module.Free.ChooseBasisIndex K W →₀ K) := Finsupp.basisSingleOne
  dsimp only [Representation.character]
  rw [LinearMap.trace_eq_matrix_trace K bStd (conjRep bW.repr ρ g),
    LinearMap.trace_eq_matrix_trace K bW (ρ g)]
  exact congrArg Matrix.trace
    (Matrix.ext fun _ _ ↦ by simp [conjRep, bStd, LinearMap.toMatrix_apply])

private lemma finiteDimensional_exteriorPower {K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] [FiniteDimensional K M] (j : ℕ) : FiniteDimensional K (⋀[K]^j M) :=
  Module.Finite.of_basis ((Module.finBasis K M).exteriorPower j)

private lemma finiteDimensional_dualExteriorPower {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Finite ι] (b : Module.Basis ι K V) (j : ℕ) :
    FiniteDimensional K (⋀[K]^j (Module.Dual K V)) := by
  have : FiniteDimensional K V := Module.Finite.of_basis b; exact finiteDimensional_exteriorPower j

section TraceTprod
variable {K G W₁ W₂ W₃ : Type*} [Field K] [Monoid G]
  [AddCommGroup W₁] [Module K W₁] [Module.Free K W₁] [Module.Finite K W₁]
  [AddCommGroup W₂] [Module K W₂] [Module.Free K W₂] [Module.Finite K W₂]
  [AddCommGroup W₃] [Module K W₃] [Module.Free K W₃] [Module.Finite K W₃]

private lemma trace_tprod (ρ₁ : Representation K G W₁) (ρ₂ : Representation K G W₂) (g : G) :
    LinearMap.trace K (W₁ ⊗[K] W₂) ((ρ₁.tprod ρ₂) g) =
      LinearMap.trace K W₁ (ρ₁ g) * LinearMap.trace K W₂ (ρ₂ g) :=
  LinearMap.trace_tensorProduct' (ρ₁ g) (ρ₂ g)

private lemma trace_tprod_left (ρ₁ : Representation K G W₁) (ρ₂ : Representation K G W₂)
    (ρ₃ : Representation K G W₃) (g : G) :
    LinearMap.trace K ((W₁ ⊗[K] W₂) ⊗[K] W₃) (((ρ₁.tprod ρ₂).tprod ρ₃) g) =
      LinearMap.trace K (W₁ ⊗[K] W₂) ((ρ₁.tprod ρ₂) g) * LinearMap.trace K W₃ (ρ₃ g) :=
  LinearMap.trace_tensorProduct' (M := W₁ ⊗[K] W₂) ((ρ₁.tprod ρ₂) g) (ρ₃ g)

private lemma trace_tprod_right (ρ₁ : Representation K G W₁) (ρ₂ : Representation K G W₂)
    (ρ₃ : Representation K G W₃) (g : G) :
    LinearMap.trace K (W₁ ⊗[K] (W₂ ⊗[K] W₃)) ((ρ₁.tprod (ρ₂.tprod ρ₃)) g) =
      LinearMap.trace K (W₁ ⊗[K] W₂) ((ρ₁.tprod ρ₂) g) * LinearMap.trace K W₃ (ρ₃ g) := by
  rw [Representation.tprod_apply, LinearMap.trace_tensorProduct', Representation.tprod_apply,
    LinearMap.trace_tensorProduct', Representation.tprod_apply, LinearMap.trace_tensorProduct',
    mul_assoc]
end TraceTprod

private lemma sum_mul_const_swap {R : Type*} [CommRing R] (n : ℕ) (a c : ℕ → R) (b : R) :
    (∑ j ∈ Finset.range n, a j * (b * c j)) = (∑ j ∈ Finset.range n, a j * c j) * b := by
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_mul_const_right {R : Type*} [CommRing R] (n : ℕ) (a c : ℕ → R) (b : R) :
    (∑ j ∈ Finset.range n, a j * (c j * b)) = b * ∑ j ∈ Finset.range n, a j * c j := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum₂_mul_factor {R : Type*} [CommRing R] (n : ℕ) (a b c d : ℕ → R) :
    (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, a j * b k * (c j * d k)) =
      (∑ j ∈ Finset.range n, a j * c j) * ∑ k ∈ Finset.range n, b k * d k := by
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

section CharacterSeries
variable {K G V ι : Type*} [Field K] [IsAlgClosed K] [Group G]
  [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]

/-- Single-element Solomon–Molien bigraded character generating series over an algebraically closed
field $K$: $\sum_{m \ge 0} (\sum_{j=0}^{|\iota|} y^j \mathrm{tr}_K(g \mid B_{m, j})) X^m =
\det_K(\mathrm{id}_V + y \rho(g^{-1})) M_b(\rho(g^{-1}); X)$. -/
theorem mk_bigraded_character_eq (b : Module.Basis ι K V) (ρ : Representation K G V)
    (g : G) (y : K) : PowerSeries.mk (fun m ↦ ∑ j ∈ Finset.range (Fintype.card ι + 1),
      y ^ j * LinearMap.trace K ((homogeneousSubmodule ι K m) ⊗[K] (⋀[K]^j (Module.Dual K V)))
        (bigradedRep b ρ m j g)) =
      PowerSeries.C (LinearMap.det (LinearMap.id + y • ρ g⁻¹)) * molienSeries b (ρ g⁻¹) := by
  ext m
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
    ← trace_pullbackHomogeneousEnd_eq_coeff_molienSeries b (ρ g⁻¹) m]
  have hchar (j : ℕ) : LinearMap.trace K _ (bigradedRep b ρ m j g) =
      LinearMap.trace K _ (pullbackHomogeneousEnd b (ρ g⁻¹) m) *
      LinearMap.trace K _ (exteriorPower.map j (Module.Dual.transpose (R := K) (ρ g⁻¹))) := by
    have := finiteDimensional_dualExteriorPower b j
    simpa only [bigradedRep_def, polyHomogeneousRep_apply, Representation.exteriorPower_apply,
      Representation.dual_apply] using trace_tprod (polyHomogeneousRep b ρ m)
        (ρ.dual.exteriorPower j) g
  simp_rw [hchar]
  rw [sum_mul_const_swap, sum_pow_mul_trace_exteriorPower_map b.dualBasis,
    det_id_add_smul_transpose b]

/-- Single-element $U$-twisted Solomon–Molien bigraded character generating series over an
algebraically closed field $K$. -/
theorem mk_bigraded_tprod_character_eq {U : Type*} [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] (b : Module.Basis ι K V) (ρ : Representation K G V)
    (ρU : Representation K G U) (g : G) (y : K) :
    PowerSeries.mk (fun m ↦ ∑ j ∈ Finset.range (Fintype.card ι + 1),
      y ^ j * LinearMap.trace K
        (((homogeneousSubmodule ι K m) ⊗[K] (⋀[K]^j (Module.Dual K V))) ⊗[K] U)
        (((bigradedRep b ρ m j).tprod ρU) g)) =
      PowerSeries.C (LinearMap.trace K U (ρU g) *
        LinearMap.det (LinearMap.id + y • ρ g⁻¹)) * molienSeries b (ρ g⁻¹) := by
  ext m
  have hbig := congrArg (PowerSeries.coeff m) (mk_bigraded_character_eq b ρ g y)
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul] at hbig ⊢
  have hchar (j : ℕ) : LinearMap.trace K _ (((bigradedRep b ρ m j).tprod ρU) g) =
      LinearMap.trace K _ (bigradedRep b ρ m j g) * LinearMap.trace K U (ρU g) := by
    have := finiteDimensional_dualExteriorPower b j
    exact trace_tprod_left (polyHomogeneousRep b ρ m) (ρ.dual.exteriorPower j) ρU g
  simp_rw [hchar]; rw [sum_mul_const_right, hbig, mul_assoc]

/-- Single-element Orlik–Solomon–Terao trigraded character generating series over an algebraically
closed field $K$. -/
theorem mk_trigraded_character_eq (b : Module.Basis ι K V) (ρ : Representation K G V)
    (g : G) (y z : K) : PowerSeries.mk (fun m ↦ ∑ j ∈ Finset.range (Fintype.card ι + 1),
      ∑ k ∈ Finset.range (Fintype.card ι + 1), y ^ j * z ^ k * LinearMap.trace K
        ((homogeneousSubmodule ι K m) ⊗[K] ((⋀[K]^j (Module.Dual K V)) ⊗[K] (⋀[K]^k V)))
        (trigradedRep b ρ m j k g)) =
      PowerSeries.C (LinearMap.det (LinearMap.id + y • ρ g⁻¹) *
        LinearMap.det (LinearMap.id + z • ρ g)) * molienSeries b (ρ g⁻¹) := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  ext m
  have hbig := congrArg (PowerSeries.coeff m) (mk_bigraded_character_eq b ρ g y)
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul] at hbig ⊢
  have hchar (j k : ℕ) : LinearMap.trace K _ (trigradedRep b ρ m j k g) =
      LinearMap.trace K _ (bigradedRep b ρ m j g) *
      LinearMap.trace K (⋀[K]^k V) (exteriorPower.map k (ρ g)) := by
    have := finiteDimensional_dualExteriorPower b j
    have : FiniteDimensional K (⋀[K]^k V) := finiteDimensional_exteriorPower k
    rw [trigradedRep_def,
      trace_tprod_right (polyHomogeneousRep b ρ m) (ρ.dual.exteriorPower j) (ρ.exteriorPower k) g,
      ← bigradedRep_def, Representation.exteriorPower_apply]
  simp_rw [hchar]; rw [sum₂_mul_factor, hbig, sum_pow_mul_trace_exteriorPower_map b]; ring
end CharacterSeries

private lemma mk_sum_finrank_repInvariants_eq {K G α : Type*} [Field K] [Group G] [Fintype G]
    (W : ℕ → α → Type*) [∀ m a, AddCommMonoid (W m a)] [∀ m a, Module K (W m a)]
    (σ : ∀ m a, Representation K G (W m a)) (S : Finset α) (w : α → K) (F : G → K⟦X⟧)
    (hlhs : ∀ m a, (Module.finrank K (repInvariants (σ m a)) : K) =
      (Fintype.card G : K)⁻¹ * ∑ g : G, LinearMap.trace K (W m a) (σ m a g))
    (hF : ∀ g : G, PowerSeries.mk (fun m ↦
      ∑ a ∈ S, w a * LinearMap.trace K (W m a) (σ m a g)) = F g⁻¹) :
    PowerSeries.mk (fun m ↦ ∑ a ∈ S, w a * (Module.finrank K (repInvariants (σ m a)) : K)) =
      PowerSeries.C (Fintype.card G : K)⁻¹ * ∑ g : G, F g := by
  rw [(Equiv.sum_comp (Equiv.inv G) F).symm]; ext m
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, map_sum]
  have hrhs : (∑ g : G, (PowerSeries.coeff m) (F (Equiv.inv G g))) =
      ∑ g : G, ∑ a ∈ S, w a * LinearMap.trace K (W m a) (σ m a g) :=
    Finset.sum_congr rfl fun g _ ↦ by rw [Equiv.inv_apply, ← hF g, PowerSeries.coeff_mk]
  rw [hrhs]
  calc
    ∑ a ∈ S, w a * (Module.finrank K (repInvariants (σ m a)) : K)
      = ∑ a ∈ S, ∑ g : G, (Fintype.card G : K)⁻¹ * (w a * LinearMap.trace K (W m a) (σ m a g)) :=
        Finset.sum_congr rfl fun a _ ↦ by
          rw [hlhs m a, ← mul_assoc, mul_comm (w a), Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ g : G, ∑ a ∈ S, (Fintype.card G : K)⁻¹ * (w a * LinearMap.trace K (W m a) (σ m a g)) :=
        Finset.sum_comm
    _ = (Fintype.card G : K)⁻¹ * ∑ g : G, ∑ a ∈ S, w a * LinearMap.trace K (W m a) (σ m a g) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

section GroupAveragedHilbertSeries
variable {K G V ι : Type*} [Field K] [IsAlgClosed K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]

/-- Group-averaged Solomon–Molien bigraded $G$-invariant Hilbert series over an algebraically closed
field $K$ when `IsUnit (Fintype.card G : K)`. -/
theorem mk_bigraded_invariants_finrank_eq (hG : IsUnit (Fintype.card G : K))
    (b : Module.Basis ι K V) (ρ : Representation K G V) (y : K) :
    PowerSeries.mk (fun m ↦ ∑ j ∈ Finset.range (Fintype.card ι + 1),
      y ^ j * (Module.finrank K (repInvariants (bigradedRep b ρ m j)) : K)) =
      PowerSeries.C (Fintype.card G : K)⁻¹ *
        ∑ g : G, PowerSeries.C (LinearMap.det (LinearMap.id + y • ρ g)) * molienSeries b (ρ g) := by
  have : ∀ j, FiniteDimensional K (⋀[K]^j (Module.Dual K V)) :=
    finiteDimensional_dualExteriorPower b
  exact mk_sum_finrank_repInvariants_eq
    (fun m j ↦ (homogeneousSubmodule ι K m) ⊗[K] (⋀[K]^j (Module.Dual K V)))
    (fun m j ↦ bigradedRep b ρ m j) (Finset.range (Fintype.card ι + 1)) (y ^ ·)
    (fun g ↦ PowerSeries.C (LinearMap.det (LinearMap.id + y • ρ g)) * molienSeries b (ρ g))
    (fun _ _ ↦ finrank_repInvariants_eq_trace_sum hG _) (fun g ↦ mk_bigraded_character_eq b ρ g y)

/-- Group-averaged $U$-twisted Solomon–Molien bigraded $G$-invariant Hilbert series over an
algebraically closed field $K$ when `IsUnit (Fintype.card G : K)`. -/
theorem mk_bigraded_tprod_invariants_finrank_eq {U : Type*} [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] (hG : IsUnit (Fintype.card G : K))
    (b : Module.Basis ι K V) (ρ : Representation K G V) (ρU : Representation K G U) (y : K) :
    PowerSeries.mk (fun m ↦ ∑ j ∈ Finset.range (Fintype.card ι + 1),
      y ^ j * (Module.finrank K (repInvariants ((bigradedRep b ρ m j).tprod ρU)) : K)) =
      PowerSeries.C (Fintype.card G : K)⁻¹ * ∑ g : G,
        PowerSeries.C (LinearMap.trace K U (ρU g⁻¹) * LinearMap.det (LinearMap.id + y • ρ g)) *
          molienSeries b (ρ g) := by
  have : ∀ j, FiniteDimensional K (⋀[K]^j (Module.Dual K V)) :=
    finiteDimensional_dualExteriorPower b
  exact mk_sum_finrank_repInvariants_eq
    (fun m j ↦ ((homogeneousSubmodule ι K m) ⊗[K] (⋀[K]^j (Module.Dual K V))) ⊗[K] U)
    (fun m j ↦ (bigradedRep b ρ m j).tprod ρU) (Finset.range (Fintype.card ι + 1)) (y ^ ·)
    (fun g ↦ PowerSeries.C (LinearMap.trace K U (ρU g⁻¹) *
      LinearMap.det (LinearMap.id + y • ρ g)) * molienSeries b (ρ g))
    (fun _ _ ↦ finrank_repInvariants_eq_trace_sum hG _)
    (fun g ↦ by simpa only [inv_inv] using mk_bigraded_tprod_character_eq b ρ ρU g y)

/-- Group-averaged Orlik–Solomon–Terao trigraded $G$-invariant Hilbert series over an algebraically
closed field $K$ when `IsUnit (Fintype.card G : K)`. -/
theorem mk_trigraded_invariants_finrank_eq (hG : IsUnit (Fintype.card G : K))
    (b : Module.Basis ι K V) (ρ : Representation K G V) (y z : K) :
    PowerSeries.mk (fun m ↦ ∑ j ∈ Finset.range (Fintype.card ι + 1),
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        y ^ j * z ^ k * (Module.finrank K (repInvariants (trigradedRep b ρ m j k)) : K)) =
      PowerSeries.C (Fintype.card G : K)⁻¹ * ∑ g : G,
        PowerSeries.C (LinearMap.det (LinearMap.id + y • ρ g) *
          LinearMap.det (LinearMap.id + z • ρ g⁻¹)) * molienSeries b (ρ g) := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have : ∀ j, FiniteDimensional K (⋀[K]^j (Module.Dual K V)) :=
    finiteDimensional_dualExteriorPower b
  have : ∀ k, FiniteDimensional K (⋀[K]^k V) := finiteDimensional_exteriorPower
  have hprod := mk_sum_finrank_repInvariants_eq
    (fun m (jk : ℕ × ℕ) ↦
      (homogeneousSubmodule ι K m) ⊗[K] ((⋀[K]^jk.1 (Module.Dual K V)) ⊗[K] (⋀[K]^jk.2 V)))
    (fun m jk ↦ trigradedRep b ρ m jk.1 jk.2)
    (Finset.range (Fintype.card ι + 1) ×ˢ Finset.range (Fintype.card ι + 1))
    (fun jk ↦ y ^ jk.1 * z ^ jk.2)
    (fun g ↦ PowerSeries.C (LinearMap.det (LinearMap.id + y • ρ g) *
      LinearMap.det (LinearMap.id + z • ρ g⁻¹)) * molienSeries b (ρ g))
    (fun _ _ ↦ finrank_repInvariants_eq_trace_sum hG _)
    (fun g ↦ by
      simp_rw [Finset.sum_product]; rw [inv_inv]; exact mk_trigraded_character_eq b ρ g y z)
  simp_rw [Finset.sum_product] at hprod; exact hprod
end GroupAveragedHilbertSeries

end SolomonMolienAndOSTSeries

section FinTwoRatSwapWitness

/-- Coordinate-permutation representation of `Equiv.Perm (Fin 2)` on `Fin 2 → ℚ`. -/
def finTwoSwapRep : Representation ℚ (Equiv.Perm (Fin 2)) (Fin 2 → ℚ) where
  toFun σ := LinearMap.funLeft ℚ ℚ (σ⁻¹ : Equiv.Perm (Fin 2))
  map_one' := by ext v i; simp
  map_mul' σ τ := by ext v i; simp

lemma finTwoSwapRep_def : finTwoSwapRep =
    { toFun := fun σ ↦ LinearMap.funLeft ℚ ℚ (σ⁻¹ : Equiv.Perm (Fin 2))
      map_one' := finTwoSwapRep.map_one', map_mul' := finTwoSwapRep.map_mul' } := rfl

@[simp, grind =]
lemma finTwoSwapRep_apply (σ : Equiv.Perm (Fin 2)) (v : Fin 2 → ℚ) (i : Fin 2) :
    finTwoSwapRep σ v i = v ((σ⁻¹ : Equiv.Perm (Fin 2)) i) := rfl

/-- Positive `[Nontrivial]` non-vacuity witness: `finTwoSwapRep` admits a nonzero invariant vector
$(1, 1) \in (\text{`Fin 2 → ℚ`})^G$. -/
theorem exists_nontrivial_mem_repInvariants_finTwoSwapRep :
    ∃ v : Fin 2 → ℚ, v ≠ 0 ∧ v ∈ repInvariants finTwoSwapRep := by
  refine ⟨fun _ ↦ 1, fun h0 ↦ ?_, fun σ ↦ by ext i; simp⟩
  have h00 := congrFun h0 0; norm_num at h00

/-- Negative `[Nontrivial]` non-tautology witness: `Pi.single 0 1` in `Fin 2 → ℚ` is not invariant
under `finTwoSwapRep`. -/
theorem exists_not_mem_repInvariants_finTwoSwapRep :
    ∃ v : Fin 2 → ℚ, v ∉ repInvariants finTwoSwapRep := by
  refine ⟨Pi.single 0 1, fun h ↦ ?_⟩
  have hswap := congrFun (h (Equiv.swap 0 1)) 0; simp at hswap

/-- On `Fin 2 → ℚ`, the Molien denominator series of `Equiv.swap 0 1` equals $1 - X^2$. -/
theorem molienDenomSeries_finTwoSwapRep_swap :
    molienDenomSeries (Pi.basisFun ℚ (Fin 2)) (finTwoSwapRep (Equiv.swap 0 1)) =
      1 - (PowerSeries.X : ℚ⟦X⟧) ^ 2 := by
  rw [molienDenomSeries_def, Matrix.det_fin_two]
  have hA (i j : Fin 2) : LinearMap.toMatrix (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 2))
      (finTwoSwapRep (Equiv.swap 0 1)) i j = if i = j then 0 else 1 := by
    fin_cases i <;> fin_cases j <;> simp
  have h1 (i j : Fin 2) : (1 : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) i j = if i = j then 1 else 0 := rfl
  simp only [Matrix.sub_apply, h1, Matrix.smul_apply, Matrix.map_apply, hA, ↓reduceIte,
    (by decide : ¬((0 : Fin 2) = 1)), (by decide : ¬((1 : Fin 2) = 0)), map_zero, map_one,
    smul_eq_mul]
  ring

/-- Active Reynolds-averaging witness on `Fin 2 → ℚ`: $\dim_{\mathbb{Q}} V^G = 1$. -/
theorem finrank_repInvariants_finTwoSwapRep :
    Module.finrank ℚ (repInvariants finTwoSwapRep) = 1 := by
  have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by decide
  have hunit : IsUnit (Fintype.card (Equiv.Perm (Fin 2)) : ℚ) := by rw [hcard]; norm_num
  have hcast := finrank_repInvariants_eq_trace_sum hunit finTwoSwapRep
  have htr1 : LinearMap.trace ℚ (Fin 2 → ℚ) (finTwoSwapRep 1) = 2 := by
    rw [map_one, Module.End.one_eq_id, LinearMap.trace_id, Module.finrank_fin_fun]; norm_num
  have htr_swap : LinearMap.trace ℚ (Fin 2 → ℚ) (finTwoSwapRep (Equiv.swap 0 1)) = 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ (Fin 2)), Matrix.trace_fin_two]; simp
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [huniv, Finset.sum_pair (by decide), htr1, htr_swap, hcard] at hcast
  norm_num at hcast; exact_mod_cast hcast

end FinTwoRatSwapWitness

end ComplexReflectionGroup
