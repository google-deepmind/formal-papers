module

public import PaperLib.Algebra.AlgebraVariety.FamilyDegeneration
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Borel

import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import TauCeti.Algebra.AlgebraicGroup.Borel.BaseChange

/-!
# Borel Subgroups of `GL_n`, Closed Orbit Sweeps, and Grunewald–O'Halloran Stability

Theory of Borel subgroups of `GL_n(K)` and Grunewald–O'Halloran Borel stability for degenerations
and family degenerations of finite-dimensional algebras `AlgStruct K n`:
1. Borel subgroups `IsBorelSubgroup` of `GL (Fin n) K` over any field `K` via `TauCeti.HopfIdeal`,
   conjugation invariance, `TauCeti.upperTriangularGroup` and `lowerTriangularGroup`, and
   classification over `[IsAlgClosed K]` as conjugates of `TauCeti.upperTriangularGroup (Fin n) K`.
2. Projective elimination (`isZariskiClosed_iUnion_conjAction_of_isBorelSubgroup`): over any
   algebraically closed field `K`, if `ℛ ⊆ AlgStruct K n` is Zariski-closed and `B`-stable for a
   Borel subgroup `B`, then `⋃ g, conjAction g '' ℛ` is Zariski-closed via `Proj.toSpecZero`.
3. Grunewald–O'Halloran stability (`exists_mem_of_degeneratesTo_of_borelStable` and
   `exists_mem_of_familyDegeneratesTo_of_borelStable`) and `tailFlagVariety`.
4. Concrete `[IsAlgClosed K]` non-vacuity and obstruction witnesses on `AlgStruct K 3`.

## Main declarations

- `AlgebraVariety.IsBorelSubgroup`, `AlgebraVariety.isBorelSubgroup_upperTriangularGroup`,
  `AlgebraVariety.isBorelSubgroup_conjugate_iff`,
  `AlgebraVariety.isBorelSubgroup_iff_exists_conj_upperTriangularGroup`,
  `AlgebraVariety.exists_conj_eq_of_isBorelSubgroup`, `AlgebraVariety.lowerTriangularGroup`,
  `AlgebraVariety.revPermGL`, `AlgebraVariety.lowerTriangularGroup_eq_conj_upperTriangularGroup`,
  `AlgebraVariety.isBorelSubgroup_lowerTriangularGroup`
- `AlgebraVariety.iUnion_conjAction_image_eq_setOf_isomorphic`,
  `AlgebraVariety.isZariskiClosed_iUnion_conjAction_of_isBorelSubgroup`,
  `AlgebraVariety.isZariskiClosed_setOf_exists_isomorphic_of_isBorelSubgroup`
- `AlgebraVariety.exists_mem_of_degeneratesTo_of_borelStable`,
  `AlgebraVariety.exists_mem_of_familyDegeneratesTo_of_borelStable`,
  `AlgebraVariety.FamilyDegeneratesTo.exists_mem_of_borelStable`, `AlgebraVariety.tailFlagVariety`,
  `AlgebraVariety.isZariskiClosed_tailFlagVariety`,
  `AlgebraVariety.conjAction_mem_tailFlagVariety_of_mem_lowerTriangularGroup`
- `AlgebraVariety.strictUpperThreeStruct`, `AlgebraVariety.coordProdStruct`,
  `AlgebraVariety.borelStability_witness_three`,
  `AlgebraVariety.not_degeneratesTo_strictUpperThreeStruct_coordProdStruct`

## References

* Jobir Adashev, Ivan Kaygorodov, Abror Khudoyberdiyev, Aloberdi Sattarov, *The algebraic and
  geometric classification of nilpotent left-symmetric algebras*, arXiv:2106.00336 (2021)
  (source licensed under CC0 1.0).
-/

public section
open scoped Matrix Pointwise
namespace AlgebraVariety
universe u

/-! ### 1. Borel Subgroups of `GL_n(K)` -/
section BorelOverField
open TauCeti
variable {K : Type u} [Field K] {n : ℕ}

/-- A subgroup `B` of `GL_n(K)` over a field `K` is a Borel subgroup if it is the group of
`K`-rational points cut out by a Borel Hopf ideal of `O(GL_n/K)` (`TauCeti.HopfIdeal.IsBorel`). -/
def IsBorelSubgroup (B : Subgroup (GL (Fin n) K)) : Prop :=
  ∃ I : HopfIdeal K (GeneralLinear.coordinateHopfAlgebra K n),
    HopfIdeal.IsBorel K (GeneralLinear.coordinateHopfAlgebra K n) I ∧
      B = GeneralLinear.hopfIdealPointsSubgroup n I K

/-- Definitional unfolding of `IsBorelSubgroup`. -/
theorem isBorelSubgroup_def {B : Subgroup (GL (Fin n) K)} :
    IsBorelSubgroup B ↔ ∃ I : HopfIdeal K (GeneralLinear.coordinateHopfAlgebra K n),
      HopfIdeal.IsBorel K (GeneralLinear.coordinateHopfAlgebra K n) I ∧
        B = GeneralLinear.hopfIdealPointsSubgroup n I K := by unfold IsBorelSubgroup; rfl

/-- Characterization of `IsBorelSubgroup` via Hopf-coordinate Borel ideals of `O(GL_n/K)`. -/
@[grind =] theorem isBorelSubgroup_iff {B : Subgroup (GL (Fin n) K)} :
    IsBorelSubgroup B ↔ ∃ I : HopfIdeal K (GeneralLinear.coordinateHopfAlgebra K n),
      HopfIdeal.IsBorel K (GeneralLinear.coordinateHopfAlgebra K n) I ∧
        B = GeneralLinear.hopfIdealPointsSubgroup n I K := isBorelSubgroup_def

/-- Over any field `K`, `TauCeti.upperTriangularGroup (Fin n) K` is a Borel subgroup. -/
@[simp, grind .] theorem isBorelSubgroup_upperTriangularGroup :
    IsBorelSubgroup (upperTriangularGroup (Fin n) K) :=
  ⟨GeneralLinear.UpperTriangular.definingHopfIdeal K n,
    GeneralLinear.UpperTriangular.isBorel_definingHopfIdeal K n,
    (GeneralLinear.UpperTriangular.hopfIdealPointsSubgroup_eq K n).symm⟩

private lemma hopfIdealPointsSubgroup_conjugate
    (I : HopfIdeal K (GeneralLinear.coordinateHopfAlgebra K n)) (g : GL (Fin n) K) :
    GeneralLinear.hopfIdealPointsSubgroup n
        (I.conjugate ((GeneralLinear.pointsMulEquiv (R := K) (A := K) n).symm g)) K =
      MulAut.conj g • GeneralLinear.hopfIdealPointsSubgroup n I K := by
  let H := GeneralLinear.coordinateHopfAlgebra K n
  let e := GeneralLinear.pointsMulEquiv (R := K) (A := K) n; let p := e.symm g; ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def, MulAut.conj_apply,
    inv_inv, GeneralLinear.mem_hopfIdealPointsSubgroup_iff,
    GeneralLinear.mem_hopfIdealPointsSubgroup_iff,
    ← CommHopfAlgCat.mem_quotientPointsSubgroup_iff H _ (CommAlgCat.of K K),
    ← CommHopfAlgCat.mem_quotientPointsSubgroup_iff H I (CommAlgCat.of K K)]
  have hmap : e.symm (g⁻¹ * x * g) = p⁻¹ * e.symm x * p := by simp only [p, map_mul, map_inv]
  have hconj := CommHopfAlgCat.pointConjugation_mem_conjugate_iff I p
    (CommAlgCat.of K K) (p⁻¹ * e.symm x * p)
  simp only [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply] at hconj
  have hcancel : p * (p⁻¹ * e.symm x * p) * p⁻¹ = e.symm x := by group
  rw [hcancel] at hconj; rwa [hmap]

/-- Conjugating a Borel subgroup of `GL_n(K)` by `g ∈ GL_n(K)` yields a Borel subgroup. -/
theorem IsBorelSubgroup.conjugate {B : Subgroup (GL (Fin n) K)} (hB : IsBorelSubgroup B)
    (g : GL (Fin n) K) : IsBorelSubgroup (MulAut.conj g • B) := by
  rcases hB with ⟨I, hI, rfl⟩; let p := (GeneralLinear.pointsMulEquiv (R := K) (A := K) n).symm g
  exact ⟨I.conjugate p, hI.conjugate p, (hopfIdealPointsSubgroup_conjugate I g).symm⟩

/-- Over any field `K`, `IsBorelSubgroup` is invariant under inner conjugation in `GL_n(K)`. -/
@[simp, grind =] theorem isBorelSubgroup_conjugate_iff (g : GL (Fin n) K)
    {B : Subgroup (GL (Fin n) K)} : IsBorelSubgroup (MulAut.conj g • B) ↔ IsBorelSubgroup B :=
  ⟨fun h ↦ by simpa [← mul_smul] using h.conjugate g⁻¹, fun h ↦ h.conjugate g⟩
end BorelOverField

section BorelOverAlgClosed
open TauCeti
variable {K : Type u} [Field K] [IsAlgClosed K] {n : ℕ}

private lemma isBorelOverAlgClosed_of_isBorel
    {I : HopfIdeal K (GeneralLinear.coordinateHopfAlgebra K n)}
    (hI : HopfIdeal.IsBorel K (GeneralLinear.coordinateHopfAlgebra K n) I) :
    HopfIdeal.IsBorelOverAlgClosed K
      (FiniteTypeCommHopfAlgCat.of K (GeneralLinear.coordinateHopfAlgebra K n)) I := by
  rw [HopfIdeal.isBorelOverAlgClosed_iff]
  refine ⟨inferInstance, hI.isBorelCandidate, fun J hJ hJI ↦ ?_⟩
  have hIbar := (HopfIdeal.isBorelOverAlgClosed_iff _ _ _).mp
    ((HopfIdeal.isBorel_iff_isBorelOverAlgClosed_baseChange K
      (GeneralLinear.coordinateHopfAlgebra K n) I).mp hI)
  exact (CommHopfAlgCat.baseChangeHopfIdeal_le_iff_of_faithfullyFlat
    (K := AlgebraicClosure K) I J).mp (hIbar.2.2 hJ.baseChange
      ((CommHopfAlgCat.baseChangeHopfIdeal_le_iff_of_faithfullyFlat
        (K := AlgebraicClosure K) J I).mpr hJI))

/-- Over `[IsAlgClosed K]`, `B` is Borel iff conjugate to `TauCeti.upperTriangularGroup`. -/
theorem isBorelSubgroup_iff_exists_conj_upperTriangularGroup {B : Subgroup (GL (Fin n) K)} :
    IsBorelSubgroup B ↔ ∃ g : GL (Fin n) K, B = MulAut.conj g • upperTriangularGroup (Fin n) K := by
  refine ⟨?_, fun ⟨g, hg⟩ ↦ hg ▸ isBorelSubgroup_upperTriangularGroup.conjugate g⟩
  rintro ⟨I, hI, rfl⟩; obtain ⟨p, rfl⟩ :=
    (GeneralLinear.UpperTriangular.isBorelOverAlgClosed_iff_exists_eq_conjugate I).mp
      (isBorelOverAlgClosed_of_isBorel hI)
  let e := GeneralLinear.pointsMulEquiv (R := K) (A := K) n
  have hp : p = e.symm (e p) := (e.symm_apply_apply p).symm
  refine ⟨e p, ?_⟩; nth_rw 1 [hp]
  rw [hopfIdealPointsSubgroup_conjugate, GeneralLinear.UpperTriangular.hopfIdealPointsSubgroup_eq]

/-- Over an algebraically closed field `K`, any two Borel subgroups of `GL_n(K)` are conjugate. -/
theorem exists_conj_eq_of_isBorelSubgroup {B₁ B₂ : Subgroup (GL (Fin n) K)}
    (hB₁ : IsBorelSubgroup B₁) (hB₂ : IsBorelSubgroup B₂) :
    ∃ g : GL (Fin n) K, MulAut.conj g • B₁ = B₂ := by
  obtain ⟨g₁, rfl⟩ := isBorelSubgroup_iff_exists_conj_upperTriangularGroup.mp hB₁
  obtain ⟨g₂, rfl⟩ := isBorelSubgroup_iff_exists_conj_upperTriangularGroup.mp hB₂
  exact ⟨g₂ * g₁⁻¹, by simp [← mul_smul]⟩
end BorelOverAlgClosed

section LowerTriangular
variable (R : Type u) [CommRing R] (n : ℕ)
/-- The subgroup of invertible lower-triangular matrices in `GL_n(R)`. -/
def lowerTriangularGroup : Subgroup (GL (Fin n) R) where
  carrier := {g | (g : Matrix (Fin n) (Fin n) R).BlockTriangular OrderDual.toDual}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' {_ _} hg hh := hg.mul hh
  inv_mem' {_} hg := by simpa only [Set.mem_ofPred_eq, Matrix.coe_units_inv] using
    Matrix.blockTriangular_inv_of_blockTriangular hg

/-- Underlying carrier of `lowerTriangularGroup R n`. -/
theorem lowerTriangularGroup_carrier : (lowerTriangularGroup R n : Set (GL (Fin n) R)) =
    {g : GL (Fin n) R | (g : Matrix (Fin n) (Fin n) R).BlockTriangular OrderDual.toDual} := by
  unfold lowerTriangularGroup; rfl

variable {R n} in
@[simp, grind =] theorem mem_lowerTriangularGroup_iff {g : GL (Fin n) R} :
    g ∈ lowerTriangularGroup R n ↔ ∀ i j : Fin n, i < j → g.val i j = 0 := by
  rw [← SetLike.mem_coe, lowerTriangularGroup_carrier]; simp [Matrix.BlockTriangular]

private lemma revPermMat_mul_self :
    (Matrix.of fun i j : Fin n ↦ if j.rev = i then (1 : R) else 0) *
      (Matrix.of fun i j : Fin n ↦ if j.rev = i then (1 : R) else 0) = 1 := by
  ext i j; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have hterm (k : Fin n) : (if k.rev = i then (1 : R) else 0) * (if j.rev = k then 1 else 0) =
      if k = i.rev then if i = j then 1 else 0 else 0 := by
    by_cases hk : k = i.rev
    · subst hk; simp [Fin.rev_rev, Fin.rev_eq_iff, eq_comm]
    · simp [hk, show k.rev ≠ i from fun h ↦ hk (Fin.rev_eq_iff.mp h)]
  simp_rw [hterm]; simp

/-- The order-reversing permutation matrix `e_j ↦ e_{n - 1 - j}` in `GL_n(R)`. -/
def revPermGL : GL (Fin n) R :=
  ⟨Matrix.of fun i j ↦ if j.rev = i then 1 else 0, Matrix.of fun i j ↦ if j.rev = i then 1 else 0,
    revPermMat_mul_self R n, revPermMat_mul_self R n⟩

/-- Underlying matrix of `revPermGL R n`. -/
theorem revPermGL_val : (revPermGL R n).val = Matrix.of fun i j ↦ if j.rev = i then 1 else 0 := by
  unfold revPermGL; rfl

@[simp, grind =] theorem revPermGL_val_apply (i j : Fin n) :
    (revPermGL R n).val i j = if j.rev = i then 1 else 0 := by rw [revPermGL_val, Matrix.of_apply]

@[simp] theorem revPermGL_inv : (revPermGL R n)⁻¹ = revPermGL R n := by
  unfold revPermGL; exact Units.ext rfl

/-- Over any commutative ring `R`, `lowerTriangularGroup R n` is the conjugate of
`TauCeti.upperTriangularGroup (Fin n) R` by `revPermGL R n`. -/
theorem lowerTriangularGroup_eq_conj_upperTriangularGroup : lowerTriangularGroup R n =
    MulAut.conj (revPermGL R n) • TauCeti.upperTriangularGroup (Fin n) R := by
  ext g; rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
    MulAut.conj_apply, inv_inv, revPermGL_inv, TauCeti.UpperTriangularGroup.mem_iff,
    mem_lowerTriangularGroup_iff]
  have hleft (a r : Fin n) : (revPermGL R n * g).val a r = g.val a.rev r := by
    rw [Units.val_mul, Matrix.mul_apply]; have ht (k : Fin n) :
        (revPermGL R n).val a k * g.val k r = if k = a.rev then g.val a.rev r else 0 := by
      by_cases hk : k = a.rev
      · subst hk; simp [Fin.rev_rev]
      · simp [hk, show k.rev ≠ a from fun h ↦ hk (Fin.rev_eq_iff.mp h)]
    simp_rw [ht]; simp
  have hentry (a b : Fin n) : (revPermGL R n * g * revPermGL R n).val a b = g.val a.rev b.rev := by
    rw [Units.val_mul, Matrix.mul_apply]; simp_rw [hleft, revPermGL_val_apply, mul_ite, mul_one,
      mul_zero]; simp
  refine ⟨fun hg i j hji ↦ by rw [hentry, hg i.rev j.rev (Fin.rev_lt_rev.mpr hji)], fun hg i j hij ↦
    by have h : (revPermGL R n * g * revPermGL R n).val i.rev j.rev = 0 :=
         hg (Fin.rev_lt_rev.mpr hij); rwa [hentry i.rev j.rev, Fin.rev_rev, Fin.rev_rev] at h⟩
end LowerTriangular

/-- Over any field `K`, `lowerTriangularGroup K n` is a Borel subgroup of `GL_n(K)`. -/
@[simp, grind .] theorem isBorelSubgroup_lowerTriangularGroup {K : Type u} [Field K] {n : ℕ} :
    IsBorelSubgroup (lowerTriangularGroup K n) := by
  rw [lowerTriangularGroup_eq_conj_upperTriangularGroup]
  exact isBorelSubgroup_upperTriangularGroup.conjugate (revPermGL K n)

/-! ### 2. Projective Elimination and the Borel Closed-Sweep Theorem -/
section ProjectiveElimination
section ProjHelpers
open AlgebraicGeometry HomogeneousLocalization MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
private lemma mem_toSpecZero_asIdeal_iff {R₀ A : Type u} [CommRing R₀] [CommRing A] [Algebra R₀ A]
    (𝒜 : ℕ → Submodule R₀ A) [GradedAlgebra 𝒜] (p : Proj 𝒜) (r : 𝒜 0) :
    r ∈ ((Proj.toSpecZero 𝒜) p).asIdeal ↔ (r : A) ∈ p.asHomogeneousIdeal := by
  classical
  obtain ⟨f, d, hf, hd, hfp⟩ :
      ∃ (f : A) (d : ℕ) (_ : f ∈ 𝒜 d) (_ : 0 < d), f ∉ p.asHomogeneousIdeal := by
    by_contra! hall; refine p.not_irrelevant_le fun z hz ↦ ?_
    rw [← DirectSum.sum_support_decompose 𝒜 z]
    refine p.asHomogeneousIdeal.toIdeal.sum_mem fun k _ ↦ ?_; by_cases hk0 : k = 0
    · subst hk0; rw [show (DirectSum.decompose 𝒜 z 0 : A) = 0 from hz]; exact zero_mem _
    · exact hall _ k (SetLike.coe_mem _) (Nat.pos_of_ne_zero hk0)
  obtain ⟨q, rfl⟩ : p ∈ (Proj.awayι 𝒜 f hf hd).opensRange := by
    rw [Proj.opensRange_awayι]; exact hfp
  have hspec : (Proj.toSpecZero 𝒜) (Proj.awayι 𝒜 f hf hd q) =
      Spec.map (CommRingCat.ofHom (fromZeroRingHom 𝒜 (.powers f))) q := by
    rw [← Scheme.Hom.comp_apply, Proj.awayι_toSpecZero]
  have hrf : (r : A) * f ∈ 𝒜 d := by
      simpa only [zero_add] using SetLike.mul_mem_graded r.property hf
  have hpre : Proj.awayι 𝒜 f hf hd q ∈ Proj.basicOpen 𝒜 ((r : A) * f) ↔
      q ∈ PrimeSpectrum.basicOpen (Away.isLocalizationElem hf hrf) := by
    change q ∈ (Proj.awayι 𝒜 f hf hd ⁻¹ᵁ Proj.basicOpen 𝒜 ((r : A) * f) : Set _) ↔ _
    rw [Proj.awayι_preimage_basicOpen 𝒜 hf hd hrf hd]; rfl
  have helem : Away.isLocalizationElem hf hrf = (fromZeroRingHom 𝒜 (.powers f) r) ^ d := by
    apply HomogeneousLocalization.val_injective; rw [val_pow]
    change Localization.mk ((↑r * f) ^ d) ⟨f ^ d, _⟩ = (Localization.mk r.val ⟨1, _⟩) ^ d
    rw [Localization.mk_pow, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [mul_pow, mul_comm]⟩
  rw [hspec, Spec.map_apply]; change fromZeroRingHom 𝒜 (.powers f) r ∈ q.asIdeal ↔ _
  have hmem : Away.isLocalizationElem hf hrf ∉ q.asIdeal ↔
      q ∈ PrimeSpectrum.basicOpen (Away.isLocalizationElem hf hrf) := Iff.rfl
  rw [← q.isPrime.pow_mem_iff_mem d hd, ← helem, ← not_iff_not, hmem, ← hpre, Proj.mem_basicOpen]
  exact not_congr ⟨fun hmul ↦ ((Proj.awayι 𝒜 f hf hd q).isPrime.mem_or_mem hmul).resolve_right hfp,
    fun hr ↦ (Proj.awayι 𝒜 f hf hd q).asHomogeneousIdeal.toIdeal.mul_mem_right f hr⟩
section HomogPoly
variable {R₀ K : Type u} [CommRing R₀] [Field K] {N : ℕ}
private noncomputable def homogAway (i : Fin N) (P : MvPolynomial (Fin N) R₀) :
    MvPolynomial (Fin N) R₀ :=
  ∑ d ∈ P.support, monomial d (P.coeff d) * (X i) ^ (P.totalDegree + 1 - d.degree)

private lemma degree_le_totalDegree_of_mem_support {P : MvPolynomial (Fin N) R₀} {d : Fin N →₀ ℕ}
    (hd : d ∈ P.support) : d.degree ≤ P.totalDegree := by
  rw [Finsupp.degree_apply, totalDegree]
  exact Finset.le_sup (f := fun s : Fin N →₀ ℕ ↦ ∑ x ∈ s.support, s x) hd

private lemma homogAway_isHomogeneous (i : Fin N) (P : MvPolynomial (Fin N) R₀) :
    (homogAway i P).IsHomogeneous (P.totalDegree + 1) := IsHomogeneous.sum _ _ _ fun d hd ↦ by
  simpa only [Nat.add_sub_cancel' ((degree_le_totalDegree_of_mem_support hd).trans
    (Nat.le_succ _))] using (isHomogeneous_monomial (P.coeff d) (d := d) rfl).mul
      (isHomogeneous_X_pow (R := R₀) i (P.totalDegree + 1 - d.degree))

private lemma homogAway_mem_of_X_mem {i : Fin N} (P : MvPolynomial (Fin N) R₀)
    {J : Ideal (MvPolynomial (Fin N) R₀)} (hX : X i ∈ J) : homogAway i P ∈ J :=
  J.sum_mem fun d hd ↦ by
    have hle := degree_le_totalDegree_of_mem_support hd
    rw [show P.totalDegree + 1 - d.degree = (P.totalDegree - d.degree) + 1 by omega, pow_succ,
      ← mul_assoc]; exact J.mul_mem_left _ hX

private lemma eval₂Hom_homogAway_of_ne_zero (ev : R₀ →+* K) {i : Fin N} {v : Fin N → K}
    (hvi : v i ≠ 0) (P : MvPolynomial (Fin N) R₀) : eval₂Hom ev v (homogAway i P) =
      (v i) ^ (P.totalDegree + 1) * eval₂Hom ev (fun k ↦ v k / v i) P := by
  classical
  have hP : eval₂Hom ev (fun k ↦ v k / v i) P = ∑ d ∈ P.support,
      eval₂Hom ev (fun k ↦ v k / v i) (monomial d (P.coeff d)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [homogAway, map_sum, hP, Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hle := degree_le_totalDegree_of_mem_support hd
  simp only [map_mul, map_pow, coe_eval₂Hom, eval₂_monomial, eval₂_X, Finsupp.prod]
  have hv_prod : (∏ k ∈ d.support, v k ^ d k) =
      (∏ k ∈ d.support, (v k / v i) ^ d k) * (v i) ^ d.degree := by
    have hsplit (k : Fin N) : v k ^ d k = (v k / v i) ^ d k * (v i) ^ d k := by
      rw [← mul_pow, div_mul_cancel₀ _ hvi]
    simp_rw [hsplit]; rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [hv_prod, mul_assoc (ev (P.coeff d)), mul_assoc _ ((v i) ^ d.degree), ← pow_add,
    show d.degree + (P.totalDegree + 1 - d.degree) = P.totalDegree + 1 by omega]
  generalize (∏ k ∈ d.support, (v k / v i) ^ d k) = pr; ring

private lemma eval_smul_of_isHomogeneous {deg : ℕ} {F : MvPolynomial (Fin N) K}
    (hF : F.IsHomogeneous deg) (c : K) (u : Fin N → K) : eval (c • u) F = c ^ deg * eval u F := by
  classical conv_lhs => rw [F.as_sum, map_sum]
  conv_rhs => rw [F.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : ∑ k ∈ d.support, d k = deg := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hF (mem_support_iff.mp hd)
  simp only [eval_monomial, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]; ring

private noncomputable def lineEvalHom (ev : R₀ →+* K) (v : Fin N → K) :
    MvPolynomial (Fin N) R₀ →+* Polynomial K :=
  eval₂Hom (Polynomial.C.comp ev) (fun k ↦ Polynomial.C (v k) * Polynomial.X)

private lemma lineEvalHom_of_isHomogeneous {deg : ℕ} (ev : R₀ →+* K) (v : Fin N → K)
    {Q : MvPolynomial (Fin N) R₀} (hQ : Q.IsHomogeneous deg) :
    lineEvalHom ev v Q = Polynomial.C (eval₂Hom ev v Q) * Polynomial.X ^ deg := by
  classical conv_lhs => rw [Q.as_sum, map_sum]
  conv_rhs => rw [Q.as_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : ∑ k ∈ d.support, d k = deg := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hQ (mem_support_iff.mp hd)
  simp only [lineEvalHom, coe_eval₂Hom, eval₂_monomial, RingHom.coe_comp, Function.comp_apply,
    Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg, map_mul,
    map_prod, map_pow]; ring

private noncomputable def projPointOfVec (ev : R₀ →+* K) {v : Fin N → K} {i₀ : Fin N}
    (hvi₀ : v i₀ ≠ 0) : ProjectiveSpectrum (homogeneousSubmodule (Fin N) R₀) := by
  let 𝒜 := homogeneousSubmodule (Fin N) R₀; let ψ := lineEvalHom ev v
  have hhom : (RingHom.ker ψ).IsHomogeneous 𝒜 := by
    intro n Q hQ; rw [RingHom.mem_ker] at hQ ⊢
    rw [show (DirectSum.decompose 𝒜 Q n : MvPolynomial (Fin N) R₀) = homogeneousComponent n Q from
        decomposition.decompose'_apply Q n,
      lineEvalHom_of_isHomogeneous ev v (homogeneousComponent_isHomogeneous n Q)]
    by_cases hn : Q.totalDegree < n
    · rw [homogeneousComponent_eq_zero n Q hn, map_zero, map_zero, zero_mul]
    · push Not at hn
      have hsum : ψ (∑ m ∈ Finset.range (Q.totalDegree + 1), homogeneousComponent m Q) = 0 := by
        rwa [sum_homogeneousComponent]
      have hcoeff := congrArg (Polynomial.lcoeff K n) hsum
      simp only [map_sum, map_zero, Polynomial.lcoeff_apply] at hcoeff
      have hterm (m : ℕ) : (ψ (homogeneousComponent m Q)).coeff n =
          if n = m then eval₂Hom ev v (homogeneousComponent m Q) else 0 := by
        rw [lineEvalHom_of_isHomogeneous ev v (homogeneousComponent_isHomogeneous m Q),
          Polynomial.coeff_C_mul_X_pow]
      simp_rw [hterm] at hcoeff
      rw [Finset.sum_ite_eq _ _ (fun m ↦ eval₂Hom ev v (homogeneousComponent m Q))] at hcoeff
      simp only [Finset.mem_range.mpr (Nat.lt_succ_of_le hn), ↓reduceIte] at hcoeff
      rw [hcoeff, map_zero, zero_mul]
  have hrel : ¬ HomogeneousIdeal.irrelevant 𝒜 ≤ ⟨RingHom.ker ψ, hhom⟩ := fun hle ↦ by
    have hXmem : (X i₀ : MvPolynomial (Fin N) R₀) ∈ HomogeneousIdeal.irrelevant 𝒜 := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        show (DirectSum.decompose 𝒜 (X i₀) 0 : MvPolynomial (Fin N) R₀) =
          homogeneousComponent 0 (X i₀) from decomposition.decompose'_apply _ 0,
        homogeneousComponent_of_mem (isHomogeneous_X R₀ i₀)]; simp
    have hval : (ψ (X i₀)).coeff 1 = v i₀ := by simp [ψ, lineEvalHom]
    rw [show ψ (X i₀) = 0 from hle hXmem, Polynomial.coeff_zero] at hval; exact hvi₀ hval.symm
  exact ⟨⟨RingHom.ker ψ, hhom⟩, RingHom.ker_isPrime ψ, hrel⟩

private lemma mem_projPointOfVec_iff_of_isHomogeneous {deg : ℕ} (ev : R₀ →+* K) {v : Fin N → K}
    {i₀ : Fin N} (hvi₀ : v i₀ ≠ 0) {Q : MvPolynomial (Fin N) R₀} (hQ : Q.IsHomogeneous deg) :
    Q ∈ (projPointOfVec ev hvi₀).asHomogeneousIdeal ↔ eval₂Hom ev v Q = 0 := by
  change lineEvalHom ev v Q = 0 ↔ _; rw [lineEvalHom_of_isHomogeneous ev v hQ]
  exact ⟨fun h ↦ by simpa using congrArg (fun p : Polynomial K ↦ p.coeff deg) h,
    fun h ↦ by rw [h, map_zero, zero_mul]⟩

private lemma exists_vec_of_mem_proj_fiber [IsAlgClosed K] [Algebra K R₀] (ev : R₀ →ₐ[K] K)
    (p : ProjectiveSpectrum (homogeneousSubmodule (Fin N) R₀))
    (hpC : ∀ r : R₀, (C r : MvPolynomial (Fin N) R₀) ∈ p.asHomogeneousIdeal ↔ ev r = 0) :
    ∃ (i₀ : Fin N) (v : Fin N → K), v i₀ = 1 ∧
      ∀ Q ∈ p.asHomogeneousIdeal, eval₂Hom ev.toRingHom v Q = 0 := by
  classical let 𝒜 := homogeneousSubmodule (Fin N) R₀
  obtain ⟨i₀, hXi₀⟩ : ∃ i₀ : Fin N, (X i₀ : MvPolynomial (Fin N) R₀) ∉ p.asHomogeneousIdeal := by
    by_contra! hall; refine p.not_irrelevant_le fun z hz ↦ ?_
    rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
      show (DirectSum.decompose 𝒜 z 0 : MvPolynomial (Fin N) R₀) = homogeneousComponent 0 z from
        decomposition.decompose'_apply z 0, homogeneousComponent_zero] at hz
    have hz0 : z.coeff 0 = 0 := by simpa using congrArg constantCoeff hz
    rw [z.as_sum]; refine p.asHomogeneousIdeal.toIdeal.sum_mem fun d hd ↦ ?_
    have hdne : d ≠ 0 := fun h0 ↦ (mem_support_iff.mp hd) (h0 ▸ hz0)
    have ⟨k, hk⟩ : ∃ k : Fin N, d k ≠ 0 := by by_contra! hk0; exact hdne (Finsupp.ext hk0)
    have hd_split : d = Finsupp.single k 1 + (d - Finsupp.single k 1) := by
      ext j; rw [add_apply, Finsupp.tsub_apply]; by_cases hjk : j = k
      · subst hjk; simp; omega
      · rw [Finsupp.single_eq_of_ne hjk]; omega
    rw [hd_split, add_comm (Finsupp.single k 1), monomial_add_single, pow_one]
    exact p.asHomogeneousIdeal.toIdeal.mul_mem_left _ (hall k)
  let τ := {k : Fin N // k ≠ i₀}; let setOne : MvPolynomial (Fin N) K →+* MvPolynomial τ K :=
    eval₂Hom C (fun k ↦ if hk : k = i₀ then 1 else X ⟨k, hk⟩)
  let dehomog : MvPolynomial (Fin N) R₀ →+* MvPolynomial τ K := setOne.comp (map ev.toRingHom)
  have hsurj : Function.Surjective dehomog := fun G ↦ by
    induction G using MvPolynomial.induction_on with
    | C c => exact ⟨C (algebraMap K R₀ c), by simp [dehomog, setOne]⟩
    | add _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨q₁, hq₁⟩; rcases ih₂ with ⟨q₂, hq₂⟩; exact ⟨q₁ + q₂, by simp [hq₁, hq₂]⟩
    | mul_X _ t ih =>
      rcases ih with ⟨q, hq⟩; refine ⟨q * X t.val, ?_⟩; rw [map_mul, hq]; congr 1
      simp [dehomog, setOne, t.property]
  let J_aff : Ideal (MvPolynomial τ K) := Ideal.map dehomog p.asHomogeneousIdeal.toIdeal
  have hJ_ne_top : J_aff ≠ ⊤ := fun htop ↦ by
    obtain ⟨Q, hQp, hQ1⟩ := (Ideal.mem_map_iff_of_surjective dehomog hsurj).mp
      (htop ▸ Submodule.mem_top : (1 : MvPolynomial τ K) ∈ J_aff)
    let D := Q.totalDegree; let Q_hom : MvPolynomial (Fin N) R₀ :=
      ∑ n ∈ Finset.range (D + 1), homogeneousComponent n Q * (X i₀) ^ (D - n)
    have hQhom_mem : Q_hom ∈ p.asHomogeneousIdeal.toIdeal :=
      p.asHomogeneousIdeal.toIdeal.sum_mem fun n _ ↦ p.asHomogeneousIdeal.toIdeal.mul_mem_right _
        (homogeneousComponent_mem_of_mem p.asHomogeneousIdeal.isHomogeneous hQp n)
    have hQhom_deg : Q_hom.IsHomogeneous D := IsHomogeneous.sum _ _ _ fun n hn ↦ by
      simpa only [Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.mp hn))] using
        (homogeneousComponent_isHomogeneous n Q).mul (isHomogeneous_X_pow i₀ (D - n))
    have hQhom_dehomog : dehomog Q_hom = 1 := by
      have hX1 : dehomog (X i₀) = 1 := by simp [dehomog, setOne]
      calc dehomog Q_hom = ∑ n ∈ Finset.range (D + 1),
              dehomog (homogeneousComponent n Q) * 1 ^ (D - n) := by
            simp only [Q_hom, map_sum, map_mul, map_pow, hX1]
        _ = dehomog (∑ n ∈ Finset.range (D + 1), homogeneousComponent n Q) := by simp [map_sum]
        _ = 1 := by rw [sum_homogeneousComponent, hQ1]
    let F : MvPolynomial (Fin N) K := map ev.toRingHom Q_hom
    have hF_deg : F.IsHomogeneous D := hQhom_deg.map ev.toRingHom
    have hF_eq : F = (X i₀) ^ D := by
      let G : MvPolynomial (Fin N) K := X i₀ * (F - (X i₀) ^ D)
      have hG_deg : G.IsHomogeneous (1 + D) :=
        (isHomogeneous_X K i₀).mul (hF_deg.sub (isHomogeneous_X_pow i₀ D))
      have hG_zero : G = 0 := hG_deg.eq_zero_of_forall_eval_eq_zero fun v ↦ by
        simp only [G, map_mul, map_sub, map_pow, eval_X]; by_cases hv : v i₀ = 0
        · rw [hv, zero_mul]
        · let u : Fin N → K := fun k ↦ v k / v i₀
          have hv_eq : v = v i₀ • u := funext fun k ↦ (mul_div_cancel₀ (v k) hv).symm
          have hcomp : eval (fun t : τ ↦ u t.val) (setOne F) = eval u F := by
            change ((eval₂Hom (RingHom.id K) (fun t : τ ↦ u t.val)).comp setOne) F =
              eval₂Hom (RingHom.id K) u F
            congr 1; ext k; · simp [setOne]
            · by_cases hk : k = i₀
              · subst hk; simp [setOne, u, div_self hv]
              · simp [setOne, hk]
          rw [hv_eq, eval_smul_of_isHomogeneous hF_deg, ← hcomp,
            show setOne F = 1 from hQhom_dehomog, map_one, mul_one]; simp [u, div_self hv]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hG_zero).resolve_left (X_ne_zero i₀))
    have hdiff_mem : Q_hom - map (algebraMap K R₀) F ∈ p.asHomogeneousIdeal.toIdeal := by
      have hQsum : Q_hom - map (algebraMap K R₀) F = ∑ d ∈ Q_hom.support,
          (monomial d (Q_hom.coeff d) -
            monomial d (algebraMap K R₀ (ev.toRingHom (Q_hom.coeff d)))) := by
        dsimp only [F]; conv_lhs => rw [Q_hom.as_sum]
        simp only [map_sum, map_monomial, ← Finset.sum_sub_distrib]
      rw [hQsum]; refine p.asHomogeneousIdeal.toIdeal.sum_mem fun d _ ↦ ?_
      rw [← map_sub, ← mul_one (Q_hom.coeff d - algebraMap K R₀ (ev.toRingHom (Q_hom.coeff d))),
        ← C_mul_monomial]
      exact p.asHomogeneousIdeal.toIdeal.mul_mem_right _ ((hpC _).mpr (by simp))
    have hmapF_mem : map (algebraMap K R₀) F ∈ p.asHomogeneousIdeal.toIdeal := by
      simpa using p.asHomogeneousIdeal.toIdeal.sub_mem hQhom_mem hdiff_mem
    rw [hF_eq, map_pow, map_X] at hmapF_mem; by_cases hD0 : D = 0
    · rw [hD0, pow_zero] at hmapF_mem
      exact p.isPrime.ne_top (p.asHomogeneousIdeal.toIdeal.eq_top_iff_one.mpr hmapF_mem)
    · exact hXi₀ (p.isPrime.mem_of_pow_mem D hmapF_mem)
  obtain ⟨𝔪, h𝔪_max, hJ_le⟩ := Ideal.exists_le_maximal J_aff hJ_ne_top
  obtain ⟨w₀, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal K h𝔪_max
  let v : Fin N → K := fun k ↦ if hk : k = i₀ then 1 else w₀ ⟨k, hk⟩
  refine ⟨i₀, v, by simp [v], fun Q hQ ↦ ?_⟩
  have haeval : aeval w₀ (dehomog Q) = 0 :=
    (mem_vanishingIdeal_singleton_iff w₀ (dehomog Q)).mp (hJ_le (Ideal.mem_map_of_mem dehomog hQ))
  have hcomp : (aeval w₀).toRingHom.comp dehomog = eval₂Hom ev.toRingHom v := by
    ext k; · simp [dehomog, setOne]
    · by_cases hk : k = i₀
      · subst hk; simp [dehomog, setOne, v]
      · simp [dehomog, setOne, v, hk]
  exact (RingHom.congr_fun hcomp Q).symm.trans haeval
end HomogPoly
end ProjHelpers
section MatrixEliminationHelpers
open Matrix MvPolynomial
section RingMatrices
variable {S : Type*} [CommRing S] {m : ℕ}

private def blockDiag1Mat (A : Matrix (Fin m) (Fin m) S) : Matrix (Fin (m + 1)) (Fin (m + 1)) S :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ A i' j') j) i

private lemma blockDiag1Mat_one : blockDiag1Mat (1 : Matrix (Fin m) (Fin m) S) = 1 := by
  ext i j; cases i using Fin.cases with
  | zero => cases j using Fin.cases <;> simp [blockDiag1Mat, Matrix.one_apply,
      (Fin.succ_ne_zero _).symm]
  | succ i' => cases j using Fin.cases <;> simp [blockDiag1Mat, Matrix.one_apply, Fin.succ_ne_zero]

private lemma blockDiag1Mat_mul (A B : Matrix (Fin m) (Fin m) S) :
    blockDiag1Mat (A * B) = blockDiag1Mat A * blockDiag1Mat B := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [blockDiag1Mat, Matrix.mul_apply, Fin.sum_univ_succ]

private def blockDiag1 : GL (Fin m) S →* GL (Fin (m + 1)) S :=
  Units.map ⟨⟨blockDiag1Mat, blockDiag1Mat_one⟩, blockDiag1Mat_mul⟩

private lemma blockDiag1_val (g : GL (Fin m) S) : (blockDiag1 g).val = blockDiag1Mat g.val := rfl

private lemma map_blockDiag1 {T : Type*} [CommRing T] (φ : S →+* T) (g : GL (Fin m) S) :
    GeneralLinearGroup.map φ (blockDiag1 g) = blockDiag1 (GeneralLinearGroup.map φ g) := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [blockDiag1_val, blockDiag1Mat]

private def unipCol0 (w : Fin m → S) : Matrix (Fin (m + 1)) (Fin (m + 1)) S :=
  Matrix.of fun i j ↦ Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
    (fun i' ↦ Fin.cases (w i') (fun j' ↦ (1 : Matrix (Fin m) (Fin m) S) i' j') j) i

private lemma unipCol0_zero : unipCol0 (0 : Fin m → S) = 1 := by
  ext i j; cases i using Fin.cases with
  | zero => cases j using Fin.cases <;> simp [unipCol0, Matrix.one_apply, (Fin.succ_ne_zero _).symm]
  | succ i' => cases j using Fin.cases <;> simp [unipCol0, Matrix.one_apply, Fin.succ_ne_zero]

private lemma unipCol0_add (w₁ w₂ : Fin m → S) :
    unipCol0 (w₁ + w₂) = unipCol0 w₁ * unipCol0 w₂ := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [unipCol0, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, ite_mul]

private def unipCol0GL (w : Fin m → S) : GL (Fin (m + 1)) S :=
  ⟨unipCol0 w, unipCol0 (-w), by rw [← unipCol0_add, add_neg_cancel, unipCol0_zero],
    by rw [← unipCol0_add, neg_add_cancel, unipCol0_zero]⟩

private def swapMat (i : Fin (m + 1)) : Matrix (Fin (m + 1)) (Fin (m + 1)) S :=
  Matrix.of fun k l ↦ if Equiv.swap 0 i l = k then 1 else 0

private lemma swapMat_mul_self (i : Fin (m + 1)) : swapMat (S := S) i * swapMat (S := S) i = 1 := by
  ext k l; simp only [swapMat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have hterm (r : Fin (m + 1)) :
      (if Equiv.swap 0 i r = k then (1 : S) else 0) * (if Equiv.swap 0 i l = r then 1 else 0) =
        if r = Equiv.swap 0 i l then if k = l then 1 else 0 else 0 := by
    by_cases hr : r = Equiv.swap 0 i l
    · subst hr; simp [Equiv.swap_apply_self, eq_comm]
    · simp [hr, Ne.symm hr]
  simp_rw [hterm]; simp

private def swapGL (i : Fin (m + 1)) : GL (Fin (m + 1)) S :=
  ⟨swapMat i, swapMat i, swapMat_mul_self i, swapMat_mul_self i⟩

private def shearGL (i : Fin (m + 1)) (u : Fin (m + 1) → S) : GL (Fin (m + 1)) S :=
  swapGL i * unipCol0GL (fun k' : Fin m ↦ u (Equiv.swap 0 i k'.succ))

private lemma map_shearGL {T : Type*} [CommRing T] (φ : S →+* T) (i : Fin (m + 1))
    (u : Fin (m + 1) → S) : GeneralLinearGroup.map φ (shearGL i u) = shearGL i (φ ∘ u) := by
  ext k l; simp only [shearGL, map_mul, Units.val_mul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h1 : (GeneralLinearGroup.map φ (swapGL i)).val k r = (swapGL i).val k r := by
    change φ (swapMat i k r) = swapMat i k r; simp [swapMat, apply_ite φ]
  have h2 : (GeneralLinearGroup.map φ
      (unipCol0GL (fun k' ↦ u (Equiv.swap 0 i k'.succ)))).val r l =
      (unipCol0GL (fun k' ↦ (φ ∘ u) (Equiv.swap 0 i k'.succ))).val r l := by
    change φ (unipCol0 _ r l) = unipCol0 _ r l
    cases r using Fin.cases <;> cases l using Fin.cases <;>
      simp [unipCol0, Matrix.one_apply, apply_ite φ]
  rw [h1, h2]

private lemma shearGL_col0 (i : Fin (m + 1)) {u : Fin (m + 1) → S} (hui : u i = 1)
    (k : Fin (m + 1)) : (shearGL i u).val k 0 = u k := by
  let w : Fin m → S := fun k' ↦ u (Equiv.swap 0 i k'.succ)
  change ∑ r : Fin (m + 1), swapMat i k r * unipCol0 w r 0 = u k
  have hterm (r : Fin (m + 1)) : swapMat i k r * unipCol0 w r 0 =
      if r = Equiv.swap 0 i k then unipCol0 w (Equiv.swap 0 i k) 0 else 0 := by
    by_cases hr : r = Equiv.swap 0 i k
    · subst hr; simp [swapMat, Equiv.swap_apply_self]
    · simp [swapMat, hr, show Equiv.swap 0 i r ≠ k from fun h ↦ hr (by
        rw [← h, Equiv.swap_apply_self])]
  simp_rw [hterm]; rw [Finset.sum_ite_eq' Finset.univ (Equiv.swap 0 i k)]
  simp only [Finset.mem_univ, ↓reduceIte]; generalize hr : Equiv.swap 0 i k = r
  have hk : k = Equiv.swap 0 i r := by rw [← hr, Equiv.swap_apply_self]
  subst hk; cases r using Fin.cases with
  | zero => simp [unipCol0, hui]
  | succ r' => simp [unipCol0, w]
end RingMatrices
section FieldParabolic
open AlgebraicGeometry
variable {K : Type u} [Field K] {m : ℕ}
private lemma blockDiag1_mem_upperTriangularGroup {b : GL (Fin m) K}
    (hb : b ∈ TauCeti.upperTriangularGroup (Fin m) K) :
    blockDiag1 b ∈ TauCeti.upperTriangularGroup (Fin (m + 1)) K := by
  rw [TauCeti.UpperTriangularGroup.mem_iff] at hb ⊢; intro i j hji; cases i using Fin.cases with
  | zero => exact absurd hji (Fin.not_lt_zero j)
  | succ i' => cases j using Fin.cases with
    | zero => simp [blockDiag1_val, blockDiag1Mat]
    | succ j' => simpa [blockDiag1_val, blockDiag1Mat] using hb (Fin.succ_lt_succ_iff.mp hji)

private def IsParabolic1 (p : GL (Fin (m + 1)) K) : Prop := ∀ i : Fin m, p.val i.succ 0 = 0

private lemma isParabolic1_mul {p₁ p₂ : GL (Fin (m + 1)) K} (h₁ : IsParabolic1 p₁)
    (h₂ : IsParabolic1 p₂) : IsParabolic1 (p₁ * p₂) := fun i ↦ by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_succ, h₁ i, zero_mul, zero_add]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [h₂ k, mul_zero]

private lemma isParabolic1_blockDiag1 (g' : GL (Fin m) K) : IsParabolic1 (blockDiag1 g') :=
  fun _ ↦ rfl

private lemma exists_blockDiag1_mul_upperTriangular_of_isParabolic1 {p : GL (Fin (m + 1)) K}
    (hp : IsParabolic1 p) : ∃ (g' : GL (Fin m) K) (b : GL (Fin (m + 1)) K),
      b ∈ TauCeti.upperTriangularGroup (Fin (m + 1)) K ∧ p = blockDiag1 g' * b := by
  let A : Matrix (Fin m) (Fin m) K := p.val.submatrix Fin.succ Fin.succ
  have hpdet : p.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det p.val).mp p.isUnit |>.ne_zero
  have hdet_eq : p.val.det = p.val 0 0 * A.det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hsum0 : (∑ i : Fin m, (-1 : K) ^ (i.succ : ℕ) * p.val i.succ 0 *
        (p.val.submatrix i.succ.succAbove Fin.succ).det) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hp i, mul_zero, zero_mul]
    rw [hsum0, add_zero]; simp [A]
  have hAdet : A.det ≠ 0 := right_ne_zero_of_mul (hdet_eq ▸ hpdet)
  let g' : GL (Fin m) K := ⟨A, A.det⁻¹ • A.adjugate,
    by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hAdet, one_smul],
    by rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hAdet, one_smul]⟩
  let b : GL (Fin (m + 1)) K := blockDiag1 g'⁻¹ * p
  have hb : b ∈ TauCeti.upperTriangularGroup (Fin (m + 1)) K := by
    rw [TauCeti.UpperTriangularGroup.mem_iff]; intro i j hji; cases i using Fin.cases with
    | zero => exact absurd hji (Fin.not_lt_zero j)
    | succ i' => cases j using Fin.cases with
      | zero =>
        change ((blockDiag1 g'⁻¹).val * p.val) i'.succ 0 = 0
        rw [Matrix.mul_apply, Fin.sum_univ_succ, blockDiag1_val,
          show blockDiag1Mat (g'⁻¹).val i'.succ 0 = 0 from rfl, zero_mul, zero_add]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [hp k, mul_zero]
      | succ j' =>
        have hij_ne : i' ≠ j' := (Fin.succ_lt_succ_iff.mp hji).ne'
        change ((blockDiag1 g'⁻¹).val * p.val) i'.succ j'.succ = 0
        rw [Matrix.mul_apply, Fin.sum_univ_succ, blockDiag1_val,
          show blockDiag1Mat (g'⁻¹).val i'.succ 0 = 0 from rfl, zero_mul, zero_add,
          show ∑ k : Fin m, blockDiag1Mat (g'⁻¹).val i'.succ k.succ * p.val k.succ j'.succ =
            ((g'⁻¹).val * g'.val) i' j' from rfl, Units.inv_mul, Matrix.one_apply_ne hij_ne]
  exact ⟨g', b, hb, by simp only [b]; rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]⟩

private lemma isParabolic1_inv_mul_of_col0_smul {g₁ g₂ : GL (Fin (m + 1)) K} {c : K}
    (hcol : ∀ k : Fin (m + 1), g₁.val k 0 = c * g₂.val k 0) : IsParabolic1 (g₂⁻¹ * g₁) := by
  intro i; rw [Units.val_mul, Matrix.mul_apply]; simp_rw [hcol, mul_left_comm _ c, ← Finset.mul_sum]
  rw [show ∑ k : Fin (m + 1), (g₂⁻¹).val i.succ k * g₂.val k 0 = (g₂⁻¹ * g₂).val i.succ 0 from rfl,
    inv_mul_cancel, Units.val_one, Matrix.one_apply_ne (Fin.succ_ne_zero i), mul_zero]

private lemma isClosed_setOf_exists_inv_act_mem_of_parabolic1 [IsAlgClosed K] {σ : Type}
    (actR : ∀ {R : Type u} [CommRing R], GL (Fin (m + 1)) R → (σ → R) → (σ → R))
    (hmul : ∀ g₁ g₂ : GL (Fin (m + 1)) K, ∀ x : σ → K, actR (g₁ * g₂) x = actR g₁ (actR g₂ x))
    (hmap : ∀ {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (g : GL (Fin (m + 1)) R)
      (x : σ → R), actR (GeneralLinearGroup.map φ g) (φ ∘ x) = φ ∘ actR g x)
    {W : Set (σ → K)} (hW_closed : (zariskiClosure K).IsClosed W)
    (hP1_mem : ∀ {p : GL (Fin (m + 1)) K}, IsParabolic1 p → ∀ {x : σ → K}, x ∈ W → actR p x ∈ W) :
    (zariskiClosure K).IsClosed {x : σ → K | ∃ g : GL (Fin (m + 1)) K, actR g⁻¹ x ∈ W} := by
  let R₀ := MvPolynomial σ K; let A := MvPolynomial (Fin (m + 1)) R₀
  let 𝒜 := homogeneousSubmodule (Fin (m + 1)) R₀; let _ : GradedAlgebra 𝒜 := gradedAlgebra
  let toZero : R₀ →+* 𝒜 0 := algebraMap R₀ (𝒜 0)
  let ofZero : 𝒜 0 →+* R₀ := constantCoeff.comp (algebraMap (𝒜 0) A)
  have hto_of (r : 𝒜 0) : toZero (ofZero r) = r := by
    apply Subtype.ext; have hcomp := homogeneousComponent_eq_self r.property
    rw [homogeneousComponent_zero] at hcomp
    change C (constantCoeff r.val) = r.val; rw [constantCoeff_eq]; exact hcomp
  have hof_to (r : R₀) : ofZero (toZero r) = r := by
    change constantCoeff (C r : A) = r; simp [constantCoeff_eq]
  have _ : IsScalarTower R₀ (𝒜 0) A := IsScalarTower.of_algebraMap_eq' rfl
  have _ : Algebra.FiniteType (𝒜 0) A := Algebra.FiniteType.of_restrictScalars_finiteType R₀ (𝒜 0) A
  let uPoly (i : Fin (m + 1)) : Fin (m + 1) → A := fun k ↦ if k = i then 1 else X k
  let xBase : σ → A := fun s ↦ C (X s)
  let pPoly (i : Fin (m + 1)) (f : R₀) : A := aeval (actR (shearGL i (uPoly i))⁻¹ xBase) f
  have hpPoly_eval (x : σ → K) (i : Fin (m + 1)) (w : Fin (m + 1) → K) (hwi : w i = 1) (f : R₀) :
      eval₂Hom (aeval x).toRingHom w (pPoly i f) = aeval (actR (shearGL i w)⁻¹ x) f := by
    let φ : A →+* K := eval₂Hom (aeval x).toRingHom w
    let φAlg : A →ₐ[K] K :=
      { toRingHom := φ
        commutes' := fun c ↦ by change eval₂ (aeval x).toRingHom w (C (C c)) = c; simp }
    have hcomp : φ (pPoly i f) = aeval (φ ∘ actR (shearGL i (uPoly i))⁻¹ xBase) f := by
      change φAlg (aeval _ f) = _; rw [comp_aeval_apply]; rfl
    rw [hcomp, ← hmap φ (shearGL i (uPoly i))⁻¹ xBase]
    have hx : φ ∘ xBase = x := funext fun s ↦ by
      change eval₂ (aeval x).toRingHom w (C (X s)) = x s; simp
    have hu : φ ∘ uPoly i = w := funext fun k ↦ by
      by_cases hki : k = i
      · subst hki; simp [φ, uPoly, hwi]
      · simp only [Function.comp_apply, uPoly, hki, ↓reduceIte]; exact eval₂_X _ w k
    rw [hx, map_inv, map_shearGL, hu]
  let S_hom := {h : A | ∃ (i : Fin (m + 1)) (f : R₀), f ∈ vanishingIdeal K W ∧
    h = homogAway i (pPoly i f)}
  let Z_proj : Set (Proj 𝒜) := ProjectiveSpectrum.zeroLocus 𝒜 S_hom
  have hImg_closed : IsClosed ((Proj.toSpecZero 𝒜) '' Z_proj) :=
    (Scheme.Hom.isClosedMap (Proj.toSpecZero 𝒜)) Z_proj
      (ProjectiveSpectrum.isClosed_zeroLocus 𝒜 S_hom)
  obtain ⟨J₀, hJ₀⟩ :=
    (PrimeSpectrum.isClosed_iff_zeroLocus_ideal ((Proj.toSpecZero 𝒜) '' Z_proj)).mp hImg_closed
  let I_target : Ideal R₀ := J₀.comap toZero
  rw [zariskiClosure_isClosed_iff]; refine ⟨I_target, ?_⟩; ext x
  let evAlg : R₀ →ₐ[K] K := aeval x; let ev0 : 𝒜 0 →+* K := evAlg.toRingHom.comp ofZero
  let q_x : Spec (CommRingCat.of (𝒜 0)) :=
    (⟨RingHom.ker ev0, RingHom.ker_isPrime ev0⟩ : PrimeSpectrum (𝒜 0))
  have hto_val (s : R₀) : (toZero s : A) = C s := rfl
  have hqx_mem : x ∈ zeroLocus K I_target ↔ q_x ∈ (Proj.toSpecZero 𝒜) '' Z_proj :=
    (show x ∈ zeroLocus K I_target ↔ q_x ∈ PrimeSpectrum.zeroLocus (J₀ : Set (𝒜 0)) from
      ⟨fun hx r hrJ ↦ hx (ofZero r) (by simpa [I_target, Ideal.mem_comap, hto_of r] using hrJ),
        fun hq r hrI ↦ by
          have h0 : evAlg (ofZero (toZero r)) = 0 := hq hrI; rwa [hof_to] at h0⟩).trans
      (Set.ext_iff.mp hJ₀ q_x).symm
  refine hqx_mem.trans ⟨fun ⟨p, hpZ, hpq⟩ ↦ ?_, fun ⟨g, hgW⟩ ↦ ?_⟩
  · have hpC (r : R₀) : (C r : A) ∈ p.asHomogeneousIdeal ↔ evAlg r = 0 := by
      have hr := mem_toSpecZero_asIdeal_iff 𝒜 p (toZero r); rw [hpq, hto_val] at hr
      simpa [q_x, ev0, hof_to] using hr.symm
    obtain ⟨i₀, v, hvi₀, hp_eval⟩ := exists_vec_of_mem_proj_fiber evAlg p hpC
    refine ⟨shearGL i₀ v, ?_⟩; rw [← hW_closed.closure_eq, zariskiClosure_apply, mem_zeroLocus_iff]
    intro f hfW; have hev0 := hp_eval _ (hpZ ⟨i₀, f, hfW, rfl⟩)
    rw [eval₂Hom_homogAway_of_ne_zero evAlg.toRingHom (by rw [hvi₀]; exact one_ne_zero), hvi₀,
      one_pow, one_mul, show (fun k ↦ v k / 1) = v from funext fun k ↦ div_one (v k),
      hpPoly_eval x i₀ v hvi₀ f] at hev0; exact hev0
  · let v : Fin (m + 1) → K := fun k ↦ g.val k 0
    obtain ⟨i₀, hvi₀⟩ : ∃ i₀ : Fin (m + 1), v i₀ ≠ 0 := by
      by_contra! hv0
      have hmul0 : ((g⁻¹ * g).val 0 0) = 0 := by
        rw [Units.val_mul, Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by simp [v, hv0 k]
      rw [inv_mul_cancel, Units.val_one, Matrix.one_apply_eq] at hmul0; exact one_ne_zero hmul0
    let p : Proj 𝒜 := projPointOfVec evAlg.toRingHom hvi₀; refine ⟨p, ?_, ?_⟩
    · rintro _ ⟨i, f, hfW, rfl⟩
      change homogAway i (pPoly i f) ∈ (projPointOfVec evAlg.toRingHom hvi₀).asHomogeneousIdeal
      rw [mem_projPointOfVec_iff_of_isHomogeneous evAlg.toRingHom hvi₀
        (homogAway_isHomogeneous i (pPoly i f))]
      by_cases hvi : v i = 0
      · exact homogAway_mem_of_X_mem (pPoly i f)
          (J := RingHom.ker (eval₂Hom evAlg.toRingHom v)) (by simp [hvi])
      · rw [eval₂Hom_homogAway_of_ne_zero evAlg.toRingHom hvi,
          hpPoly_eval x i (fun k ↦ v k / v i) (div_self hvi) f]
        have hpar : IsParabolic1 ((shearGL i (fun l ↦ v l / v i))⁻¹ * g) :=
          isParabolic1_inv_mul_of_col0_smul fun k ↦ by
            rw [shearGL_col0 i (div_self hvi) k, mul_div_cancel₀ _ hvi]
        have hsW : actR (shearGL i (fun l ↦ v l / v i))⁻¹ x ∈ W := by
          have hact : actR ((shearGL i (fun l ↦ v l / v i))⁻¹ * g) (actR g⁻¹ x) =
              actR (shearGL i (fun l ↦ v l / v i))⁻¹ x := by
            rw [← hmul, mul_assoc, mul_inv_cancel, mul_one]
          rw [← hact]; exact hP1_mem hpar hgW
        rw [(mem_vanishingIdeal_iff.mp hfW) _ hsW, mul_zero]
    · apply PrimeSpectrum.ext; ext r; rw [mem_toSpecZero_asIdeal_iff 𝒜 p r]
      change (r : A) ∈ (projPointOfVec evAlg.toRingHom hvi₀).asHomogeneousIdeal ↔ _
      rw [mem_projPointOfVec_iff_of_isHomogeneous evAlg.toRingHom hvi₀ r.property,
        congrArg Subtype.val (hto_of r).symm, hto_val]; simp [q_x, ev0]
end FieldParabolic

private theorem isClosed_iUnion_naturalGLAction_of_upperTriangularStable
    {K : Type u} [Field K] [IsAlgClosed K] {σ : Type} [Finite σ] :
    ∀ (m : ℕ) (actR : ∀ {R : Type u} [CommRing R], GL (Fin m) R → (σ → R) → (σ → R)),
      (∀ x : σ → K, actR (1 : GL (Fin m) K) x = x) →
      (∀ g₁ g₂ : GL (Fin m) K, ∀ x : σ → K, actR (g₁ * g₂) x = actR g₁ (actR g₂ x)) →
      (∀ {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (g : GL (Fin m) R) (x : σ → R),
        actR (GeneralLinearGroup.map φ g) (φ ∘ x) = φ ∘ actR g x) →
      ∀ {Z : Set (σ → K)}, (zariskiClosure K).IsClosed Z →
        (∀ b ∈ TauCeti.upperTriangularGroup (Fin m) K, ∀ x ∈ Z, actR b x ∈ Z) →
        (zariskiClosure K).IsClosed (⋃ g : GL (Fin m) K, actR g '' Z)
  | 0, actR, h1, _, _, Z, hZ, _ => by
      have hsub : ∀ g : GL (Fin 0) K, g = 1 := fun g ↦ Units.ext (Matrix.ext fun i ↦ Fin.elim0 i)
      have heq : (⋃ g : GL (Fin 0) K, actR g '' Z) = Z := by
        ext x; simp only [Set.mem_iUnion, Set.mem_image]
        exact ⟨fun ⟨g, y, hy, hxy⟩ ↦ by rw [hsub g, h1] at hxy; exact hxy ▸ hy,
          fun hx ↦ ⟨1, x, hx, h1 x⟩⟩
      rwa [heq]
  | m + 1, actR, h1, hmul, hmap, Z, hZ, hstab => by
      let actR' : ∀ {R : Type u} [CommRing R], GL (Fin m) R → (σ → R) → (σ → R) :=
        fun g' x ↦ actR (blockDiag1 g') x
      have hW_closed : (zariskiClosure K).IsClosed (⋃ g' : GL (Fin m) K, actR' g' '' Z) :=
        isClosed_iUnion_naturalGLAction_of_upperTriangularStable m actR'
          (fun x ↦ by simp [actR', map_one, h1]) (fun g₁ g₂ x ↦ by simp [actR', map_mul, hmul])
          (fun φ g x ↦ by simp only [actR', ← map_blockDiag1, hmap]) hZ
          (fun b' hb' x hx ↦ hstab (blockDiag1 b') (blockDiag1_mem_upperTriangularGroup hb') x hx)
      let W : Set (σ → K) := ⋃ g' : GL (Fin m) K, actR' g' '' Z
      have hZW : Z ⊆ W := fun x hx ↦ Set.mem_iUnion.mpr ⟨1, x, hx, by simp [actR', map_one, h1]⟩
      have hP1_mem :
          ∀ {p : GL (Fin (m + 1)) K}, IsParabolic1 p → ∀ {x : σ → K}, x ∈ W → actR p x ∈ W := by
        rintro p hp _ ⟨_, ⟨g', rfl⟩, z, hz, rfl⟩
        obtain ⟨h', b, hb, hfac⟩ := exists_blockDiag1_mul_upperTriangular_of_isParabolic1
          (isParabolic1_mul hp (isParabolic1_blockDiag1 g'))
        rw [← hmul, hfac, hmul]; exact Set.mem_iUnion.mpr ⟨h', actR b z, hstab b hb z hz, rfl⟩
      have hTarget_eq : (⋃ g : GL (Fin (m + 1)) K, actR g '' Z) =
          {x : σ → K | ∃ g : GL (Fin (m + 1)) K, actR g⁻¹ x ∈ W} := by
        ext x; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
        refine ⟨fun ⟨g, z, hz, hx⟩ ↦ ⟨g, by rw [← hx, ← hmul, inv_mul_cancel, h1]; exact hZW hz⟩,
          fun ⟨g, hgW⟩ ↦ ?_⟩
        rcases Set.mem_iUnion.mp hgW with ⟨g', z, hz, hgz⟩; refine ⟨g * blockDiag1 g', z, hz, ?_⟩
        rw [hmul]; change actR g (actR' g' z) = x; rw [hgz, ← hmul, mul_inv_cancel, h1]
      rw [hTarget_eq]
      exact isClosed_setOf_exists_inv_act_mem_of_parabolic1 actR hmul hmap hW_closed hP1_mem
end MatrixEliminationHelpers
private lemma map_conjAction {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (g : GL (Fin n) R) (c : AlgStruct R n) :
    conjAction (Matrix.GeneralLinearGroup.map φ g) (φ ∘ c) = φ ∘ conjAction g c := by
  ext ⟨i, j, k⟩; simp only [Function.comp_apply, conjAction_apply,
    (map_inv (Matrix.GeneralLinearGroup.map φ) g).symm, Matrix.GeneralLinearGroup.val_map_apply,
    Matrix.map_apply, map_sum, map_mul]

/-- For `ℛ ⊆ AlgStruct R n`, `⋃ g, conjAction g '' ℛ = {c | ∃ d ∈ ℛ, Isomorphic c d}`. -/
theorem iUnion_conjAction_image_eq_setOf_isomorphic {R : Type*} [CommRing R] {n : ℕ}
    (ℛ : Set (AlgStruct R n)) :
    (⋃ g : GL (Fin n) R, conjAction g '' ℛ) = {c : AlgStruct R n | ∃ d ∈ ℛ, Isomorphic c d} := by
  ext c; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨g, d, hd, hgd⟩ ↦ ⟨d, hd, Isomorphic.symm (hgd ▸ ⟨g, rfl⟩)⟩,
    fun ⟨d, hd, hcd⟩ ↦ by rcases Isomorphic.symm hcd with ⟨g, rfl⟩; exact ⟨g, d, hd, rfl⟩⟩
section ClosedSweep
variable {K : Type u} [Field K] [IsAlgClosed K] {n : ℕ}
/-- **Borel Closed-Sweep Theorem**: over `[IsAlgClosed K]`, if `B` is Borel and `ℛ ⊆ AlgStruct K n`
is Zariski-closed and `B`-stable, then `⋃ g, conjAction g '' ℛ` is Zariski-closed. -/
theorem isZariskiClosed_iUnion_conjAction_of_isBorelSubgroup {B : Subgroup (GL (Fin n) K)}
    (hB : IsBorelSubgroup B) {ℛ : Set (AlgStruct K n)} (hℛ : IsZariskiClosed ℛ)
    (hstab : ∀ b ∈ B, ∀ c ∈ ℛ, conjAction b c ∈ ℛ) :
    IsZariskiClosed (⋃ g : GL (Fin n) K, conjAction g '' ℛ) := by
  obtain ⟨g₀, rfl⟩ := isBorelSubgroup_iff_exists_conj_upperTriangularGroup.mp hB
  let ℛ' : Set (AlgStruct K n) := conjAction g₀⁻¹ '' ℛ
  have hℛ'_closed : (MvPolynomial.zariskiClosure K).IsClosed ℛ' :=
    MvPolynomial.zariskiClosure_isClosed_iff.mpr
      (isZariskiClosed_iff_exists_ideal.mp ((isZariskiClosed_image_conjAction_iff g₀⁻¹).mpr hℛ))
  have hℛ'_stab :
      ∀ b₀ ∈ TauCeti.upperTriangularGroup (Fin n) K, ∀ c' ∈ ℛ', conjAction b₀ c' ∈ ℛ' := by
    rintro b₀ hb₀ _ ⟨c, hc, rfl⟩
    have hbB := Subgroup.smul_mem_pointwise_smul b₀ (MulAut.conj g₀) _ hb₀
    refine ⟨conjAction (MulAut.conj g₀ b₀) c, hstab _ hbB c hc, ?_⟩
    simp only [MulAut.conj_apply, ← conjAction_mul]; congr 1; group
  have hSweep' := isClosed_iUnion_naturalGLAction_of_upperTriangularStable n conjAction
    conjAction_one conjAction_mul map_conjAction hℛ'_closed hℛ'_stab
  have hSweep_eq :
      (⋃ g : GL (Fin n) K, conjAction g '' ℛ') = (⋃ g : GL (Fin n) K, conjAction g '' ℛ) := by
    ext x; simp only [ℛ', Set.mem_iUnion, Set.mem_image]
    exact ⟨fun ⟨g, _, ⟨c, hc, rfl⟩, hx⟩ ↦ ⟨g * g₀⁻¹, c, hc, hx ▸ conjAction_mul g g₀⁻¹ c⟩,
      fun ⟨g, c, hc, hx⟩ ↦ ⟨g * g₀, conjAction g₀⁻¹ c, ⟨c, hc, rfl⟩, by
        rw [← hx, ← conjAction_mul, mul_assoc, mul_inv_cancel, mul_one]⟩⟩
  rw [← hSweep_eq]
  exact isZariskiClosed_iff_exists_ideal.mpr (MvPolynomial.zariskiClosure_isClosed_iff.mp hSweep')

/-- Set-builder formulation of `isZariskiClosed_iUnion_conjAction_of_isBorelSubgroup`. -/
theorem isZariskiClosed_setOf_exists_isomorphic_of_isBorelSubgroup {B : Subgroup (GL (Fin n) K)}
    (hB : IsBorelSubgroup B) {ℛ : Set (AlgStruct K n)} (hℛ : IsZariskiClosed ℛ)
    (hstab : ∀ b ∈ B, ∀ c ∈ ℛ, conjAction b c ∈ ℛ) :
    IsZariskiClosed {c : AlgStruct K n | ∃ d ∈ ℛ, Isomorphic c d} := by
  rw [← iUnion_conjAction_image_eq_setOf_isomorphic]
  exact isZariskiClosed_iUnion_conjAction_of_isBorelSubgroup hB hℛ hstab
end ClosedSweep
end ProjectiveElimination
/-! ### 3. Grunewald–O'Halloran Borel Stability Corollaries and Flag Subvarieties -/
section GrunewaldOHalloran

section BorelCorollaries
variable {K : Type u} [Field K] [IsAlgClosed K] {n : ℕ}
/-- **Grunewald–O'Halloran Borel Stability Lemma (single degeneration)**: if `ℛ` is Zariski-closed
and `B`-stable for a Borel subgroup `B`, `DegeneratesTo c₁ c₂`, and `c₁` is isomorphic to an
element of `ℛ`, then `c₂` is isomorphic to an element of `ℛ`. -/
theorem exists_mem_of_degeneratesTo_of_borelStable {B : Subgroup (GL (Fin n) K)}
    (hB : IsBorelSubgroup B) {ℛ : Set (AlgStruct K n)} (hℛ : IsZariskiClosed ℛ)
    (hstab : ∀ b ∈ B, ∀ d ∈ ℛ, conjAction b d ∈ ℛ) {c₁ c₂ : AlgStruct K n}
    (hdeg : DegeneratesTo c₁ c₂) (h₁ : ∃ d ∈ ℛ, Isomorphic c₁ d) : ∃ d ∈ ℛ, Isomorphic c₂ d := by
  have hS := isZariskiClosed_setOf_exists_isomorphic_of_isBorelSubgroup hB hℛ hstab
  refine hdeg.mem_of_isZariskiClosed hS (fun g c ⟨d, hd, hcd⟩ ↦ ?_) h₁
  exact ⟨d, hd, (isomorphic_iff.mpr ⟨g, rfl⟩ : Isomorphic c (conjAction g c)).symm.trans hcd⟩

/-- **Grunewald–O'Halloran Borel Stability Lemma (parametric family degeneration)**: over
`[IsAlgClosed K]`, if `B` is Borel, `ℛ` is Zariski-closed and `B`-stable, `c` lies in the Zariski
closure of `⋃ α ∈ I, orbit (μ α)`, and every `μ α` (`α ∈ I`) is isomorphic to an element of `ℛ`,
then `c` is isomorphic to an element of `ℛ`. -/
theorem exists_mem_of_familyDegeneratesTo_of_borelStable {ι : Type*} {B : Subgroup (GL (Fin n) K)}
    (hB : IsBorelSubgroup B) {ℛ : Set (AlgStruct K n)} (hℛ : IsZariskiClosed ℛ)
    (hstab : ∀ b ∈ B, ∀ d ∈ ℛ, conjAction b d ∈ ℛ) {I : Set ι} {μ : ι → AlgStruct K n}
    {c : AlgStruct K n} (hdeg : c ∈ MvPolynomial.zariskiClosure K (⋃ α ∈ I, orbit (μ α)))
    (hμ : ∀ α ∈ I, ∃ d ∈ ℛ, Isomorphic (μ α) d) : ∃ d ∈ ℛ, Isomorphic c d := by
  have hS_closed : (MvPolynomial.zariskiClosure K).IsClosed {x | ∃ d ∈ ℛ, Isomorphic x d} :=
    MvPolynomial.zariskiClosure_isClosed_iff.mpr (isZariskiClosed_iff_exists_ideal.mp
      (isZariskiClosed_setOf_exists_isomorphic_of_isBorelSubgroup hB hℛ hstab))
  refine (hS_closed.closure_le_iff.mpr fun x hx ↦ ?_) hdeg
  rcases Set.mem_iUnion₂.mp hx with ⟨α, hα, hiso⟩; rcases hμ α hα with ⟨d, hd, hμd⟩
  exact ⟨d, hd, (isomorphic_iff.mpr (mem_orbit_iff.mp hiso)).symm.trans hμd⟩

/-- Dot-notation wrapper of `exists_mem_of_familyDegeneratesTo_of_borelStable`. -/
theorem FamilyDegeneratesTo.exists_mem_of_borelStable {ι : Type*} {μ : ι → AlgStruct K n}
    {I : Set ι} {c : AlgStruct K n} (hdeg : FamilyDegeneratesTo μ I c)
    {B : Subgroup (GL (Fin n) K)} (hB : IsBorelSubgroup B) {ℛ : Set (AlgStruct K n)}
    (hℛ : IsZariskiClosed ℛ) (hstab : ∀ b ∈ B, ∀ d ∈ ℛ, conjAction b d ∈ ℛ)
    (hμ : ∀ α ∈ I, ∃ d ∈ ℛ, Isomorphic (μ α) d) : ∃ d ∈ ℛ, Isomorphic c d := by
  rw [familyDegeneratesTo_def, orbitUnion_def] at hdeg
  exact exists_mem_of_familyDegeneratesTo_of_borelStable hB hℛ hstab hdeg hμ
end BorelCorollaries
/-- Descending-flag subvariety `A_p * A_q ⊆ A_r` (`c (i, j, k) = 0` for `p ≤ i`, `q ≤ j`, `k < r`).
-/
def tailFlagVariety (R : Type u) [CommRing R] (n p q r : ℕ) : Set (AlgStruct R n) :=
  {c | ∀ i j k : Fin n, p ≤ i.val → q ≤ j.val → k.val < r → c (i, j, k) = 0}

/-- Definitional unfolding of `tailFlagVariety`. -/
theorem tailFlagVariety_def (R : Type u) [CommRing R] (n p q r : ℕ) : tailFlagVariety R n p q r =
    {c | ∀ i j k : Fin n, p ≤ i.val → q ≤ j.val → k.val < r → c (i, j, k) = 0} := by
  unfold tailFlagVariety; rfl

@[simp, grind =] theorem mem_tailFlagVariety_iff {R : Type u} [CommRing R] {n p q r : ℕ}
    {c : AlgStruct R n} : c ∈ tailFlagVariety R n p q r ↔
      ∀ i j k : Fin n, p ≤ i.val → q ≤ j.val → k.val < r → c (i, j, k) = 0 := by
  rw [tailFlagVariety_def]; rfl

/-- Every descending-flag subvariety `tailFlagVariety K n p q r` is Zariski-closed. -/
theorem isZariskiClosed_tailFlagVariety (K : Type u) [Field K] (n p q r : ℕ) :
    IsZariskiClosed (tailFlagVariety K n p q r) := by
  let S : Set (MvPolynomial (Fin n × Fin n × Fin n) K) :=
    {f | ∃ i j k : Fin n, p ≤ i.val ∧ q ≤ j.val ∧ k.val < r ∧ f = MvPolynomial.X (i, j, k)}
  refine isZariskiClosed_iff_exists_ideal.mpr ⟨Ideal.span S, ?_⟩
  rw [MvPolynomial.zeroLocus_span]; ext c; simp only [Set.mem_ofPred_eq, mem_tailFlagVariety_iff]
  exact ⟨fun hc i j k hi hj hk ↦ by simpa using hc _ ⟨i, j, k, hi, hj, hk, rfl⟩,
    fun hc f ⟨i, j, k, hi, hj, hk, hf⟩ ↦ by subst hf; simp [hc i j k hi hj hk]⟩

/-- Every `tailFlagVariety R n p q r` is stable under `lowerTriangularGroup R n`. -/
theorem conjAction_mem_tailFlagVariety_of_mem_lowerTriangularGroup {R : Type u} [CommRing R]
    {n p q r : ℕ} {b : GL (Fin n) R} (hb : b ∈ lowerTriangularGroup R n) {c : AlgStruct R n}
    (hc : c ∈ tailFlagVariety R n p q r) : conjAction b c ∈ tailFlagVariety R n p q r := by
  have hbinv : b⁻¹ ∈ lowerTriangularGroup R n := (lowerTriangularGroup R n).inv_mem hb
  rw [mem_lowerTriangularGroup_iff] at hb hbinv; rw [mem_tailFlagVariety_iff] at hc ⊢
  intro i j k hi hj hk; rw [conjAction_apply]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
  by_cases hai : a < i
  · rw [hbinv a i hai, mul_zero, zero_mul, zero_mul]
  · by_cases hdj : d < j
    · rw [hbinv d j hdj, mul_zero, zero_mul]
    · by_cases hks : k < s
      · rw [hb k s hks, zero_mul, zero_mul, zero_mul]
      · rw [hc a d s (by omega) (by omega) (by omega), mul_zero]
end GrunewaldOHalloran

/-! ### 4. Concrete `[IsAlgClosed K]` Non-Vacuity and Obstruction Witnesses on `Fin 3` -/

section Witnesses
/-- The 3D non-abelian nilpotent associative algebra (`e_0 * e_1 = e_2`, other products zero). -/
def strictUpperThreeStruct (R : Type u) [CommRing R] : AlgStruct R 3 :=
  fun p ↦ if p.1 = 0 ∧ p.2.1 = 1 ∧ p.2.2 = 2 then 1 else 0

/-- Definitional unfolding of `strictUpperThreeStruct`. -/
theorem strictUpperThreeStruct_def (R : Type u) [CommRing R] :
    strictUpperThreeStruct R = fun p ↦ if p.1 = 0 ∧ p.2.1 = 1 ∧ p.2.2 = 2 then 1 else 0 := by
  unfold strictUpperThreeStruct; rfl

@[simp, grind =] theorem strictUpperThreeStruct_apply (R : Type u) [CommRing R] (i j k : Fin 3) :
    strictUpperThreeStruct R (i, j, k) = if i = 0 ∧ j = 1 ∧ k = 2 then 1 else 0 := by
  rw [strictUpperThreeStruct_def]

/-- The 3D coordinatewise-product structure (`e_i * e_i = e_i`, off-diagonal products zero). -/
def coordProdStruct (R : Type u) [CommRing R] : AlgStruct R 3 :=
  fun p ↦ if p.1 = p.2.1 ∧ p.2.1 = p.2.2 then 1 else 0

/-- Definitional unfolding of `coordProdStruct`. -/
theorem coordProdStruct_def (R : Type u) [CommRing R] :
    coordProdStruct R = fun p ↦ if p.1 = p.2.1 ∧ p.2.1 = p.2.2 then 1 else 0 := by
  unfold coordProdStruct; rfl

@[simp, grind =] theorem coordProdStruct_apply (R : Type u) [CommRing R] (i j k : Fin 3) :
    coordProdStruct R (i, j, k) = if i = j ∧ j = k then 1 else 0 := by rw [coordProdStruct_def]

/-- `strictUpperThreeStruct R` lies in `tailFlagVariety R 3 1 1 2`, while its `revPermGL` conjugate
does not when `[Nontrivial R]`. -/
theorem strictUpperThreeStruct_mem_tailFlagVariety_and_not_invariant
    (R : Type u) [CommRing R] [Nontrivial R] :
    strictUpperThreeStruct R ∈ tailFlagVariety R 3 1 1 2 ∧
      conjAction (revPermGL R 3) (strictUpperThreeStruct R) ∉ tailFlagVariety R 3 1 1 2 := by
  refine ⟨by rw [mem_tailFlagVariety_iff]; intro i j k _ _ _; fin_cases i <;> fin_cases j <;>
    fin_cases k <;> simp_all, fun hbad ↦ ?_⟩
  have hmem := (mem_tailFlagVariety_iff.mp hbad) 2 1 0 (by decide) (by decide) (by decide)
  rw [conjAction_apply, revPermGL_inv] at hmem
  have hval : (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 3,
      (revPermGL R 3).val 0 r * (revPermGL R 3).val a 2 * (revPermGL R 3).val b 1 *
        strictUpperThreeStruct R (a, b, r)) = 1 := by simp [Fin.sum_univ_three]
  exact one_ne_zero (hval ▸ hmem)

/-- `coordProdStruct K` is not isomorphic to any structure in `tailFlagVariety K 3 1 1 2`. -/
theorem not_exists_mem_tailFlagVariety_isomorphic_coordProdStruct {K : Type u} [Field K] :
    ¬ ∃ d ∈ tailFlagVariety K 3 1 1 2, Isomorphic (coordProdStruct K) d := by
  rintro ⟨d, hd, hiso⟩; obtain ⟨e⟩ := isomorphic_iff_nonempty_algEquiv.mp hiso.symm
  have hmul_coord (u v : (coordProdStruct K).Alg) (k : Fin 3) :
      (u * v).val k = u.val k * v.val k := by
    change ∑ i : Fin 3, ∑ j : Fin 3, u.val i * v.val j * coordProdStruct K (i, j, k) = _
    fin_cases k <;> simp [Fin.sum_univ_three]
  have hd_prod (i j : Fin 3) (hi : 1 ≤ i.val) (hj : 1 ≤ j.val) :
      d.basisElem i * d.basisElem j = d (i, j, 2) • d.basisElem 2 := by
    rw [d.basisElem_mul_basisElem, Fin.sum_univ_three,
      mem_tailFlagVariety_iff.mp hd i j 0 hi hj (by decide),
      mem_tailFlagVariety_iff.mp hd i j 1 hi hj (by decide), zero_smul, zero_smul, zero_add,
      zero_add]
  let x : Fin 3 → K := (e (d.basisElem 1)).val; let y : Fin 3 → K := (e (d.basisElem 2)).val
  have hy_ne : y ≠ 0 := fun hy0 ↦ by
    have he0 : e (d.basisElem 2) = 0 := by ext k; exact congrFun hy0 k
    have h10 := congrFun (congrArg LinearMap.BilinAlg.val
      (e.injective (he0.trans (map_zero e).symm))) 2; simp at h10
  have hij (i j : Fin 3) (hi : 1 ≤ i.val) (hj : 1 ≤ j.val) (k : Fin 3) :
      (e (d.basisElem i)).val k * (e (d.basisElem j)).val k = d (i, j, 2) * y k := by
    have hm := congrFun (congrArg LinearMap.BilinAlg.val
      (map_mul e (d.basisElem i) (d.basisElem j))) k
    rw [hmul_coord, hd_prod i j hi hj, map_smul e] at hm; exact hm.symm
  obtain ⟨k₀, hyk₀⟩ : ∃ k₀ : Fin 3, y k₀ ≠ 0 := Function.ne_iff.mp hy_ne
  have hα_ne : d (2, 2, 2) ≠ 0 :=
    (mul_right_cancel₀ hyk₀ (hij 2 2 (by decide) (by decide) k₀).symm).symm ▸ hyk₀
  have hdep : x = (d (1, 2, 2) / d (2, 2, 2)) • y := by
    ext k; simp only [Pi.smul_apply, smul_eq_mul]; by_cases hyk : y k = 0
    · have hxk0 : x k = 0 :=
        mul_self_eq_zero.mp (by rw [hij 1 1 (by decide) (by decide) k, hyk, mul_zero])
      rw [hxk0, hyk, mul_zero]
    · dsimp only [x, y]; rw [mul_right_cancel₀ hyk (hij 1 2 (by decide) (by decide) k),
        mul_right_cancel₀ hyk (hij 2 2 (by decide) (by decide) k), div_mul_cancel₀ _ hα_ne]
  have helin : e (d.basisElem 1) = e ((d (1, 2, 2) / d (2, 2, 2)) • d.basisElem 2) := by
    rw [map_smul e]; ext k; exact congrFun hdep k
  have hblin := congrFun (congrArg LinearMap.BilinAlg.val (e.injective helin)) 1; simp at hblin

/-- Over `[IsAlgClosed K]`, `strictUpperThreeStruct K` does not degenerate to `coordProdStruct K`.
-/
theorem not_degeneratesTo_strictUpperThreeStruct_coordProdStruct {K : Type u} [Field K]
    [IsAlgClosed K] : ¬ DegeneratesTo (strictUpperThreeStruct K) (coordProdStruct K) := fun hdeg ↦
  not_exists_mem_tailFlagVariety_isomorphic_coordProdStruct
    (exists_mem_of_degeneratesTo_of_borelStable isBorelSubgroup_lowerTriangularGroup
      (isZariskiClosed_tailFlagVariety K 3 1 1 2)
      (fun _ hb _ hc ↦ conjAction_mem_tailFlagVariety_of_mem_lowerTriangularGroup hb hc) hdeg
      ⟨strictUpperThreeStruct K, (strictUpperThreeStruct_mem_tailFlagVariety_and_not_invariant K).1,
        Isomorphic.refl _⟩)

/-- Comprehensive `[IsAlgClosed K]` witness on `Fin 3` exercising `IsBorelSubgroup`, Zariski
closedness of the `GL_3(K)`-sweep of `tailFlagVariety K 3 1 1 2`, strict Borel-stability, and
non-degeneration of `tailFlagVariety K 3 1 1 2` families to `coordProdStruct K`. -/
theorem borelStability_witness_three (K : Type u) [Field K] [IsAlgClosed K] :
    IsBorelSubgroup (lowerTriangularGroup K 3) ∧
      IsZariskiClosed (⋃ g : GL (Fin 3) K, conjAction g '' tailFlagVariety K 3 1 1 2) ∧
      conjAction (revPermGL K 3) (strictUpperThreeStruct K) ∉ tailFlagVariety K 3 1 1 2 ∧
      ¬ FamilyDegeneratesTo (fun t : K ↦ t • strictUpperThreeStruct K)
          (Set.univ : Set K) (coordProdStruct K) := by
  refine ⟨isBorelSubgroup_lowerTriangularGroup,
    isZariskiClosed_iUnion_conjAction_of_isBorelSubgroup isBorelSubgroup_lowerTriangularGroup
      (isZariskiClosed_tailFlagVariety K 3 1 1 2)
      (fun _ hb _ hc ↦ conjAction_mem_tailFlagVariety_of_mem_lowerTriangularGroup hb hc),
    (strictUpperThreeStruct_mem_tailFlagVariety_and_not_invariant K).2, fun hfam ↦ ?_⟩
  refine not_exists_mem_tailFlagVariety_isomorphic_coordProdStruct
    (hfam.exists_mem_of_borelStable isBorelSubgroup_lowerTriangularGroup
      (isZariskiClosed_tailFlagVariety K 3 1 1 2)
      (fun _ hb _ hc ↦ conjAction_mem_tailFlagVariety_of_mem_lowerTriangularGroup hb hc) ?_)
  intro t _; refine ⟨t • strictUpperThreeStruct K, ?_, Isomorphic.refl _⟩
  rw [mem_tailFlagVariety_iff]; intro i j k hi hj hk; simp [mem_tailFlagVariety_iff.mp
    (strictUpperThreeStruct_mem_tailFlagVariety_and_not_invariant K).1 i j k hi hj hk]
end Witnesses
end AlgebraVariety
