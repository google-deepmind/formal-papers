module

public import PaperLib.LinearAlgebra.QuadraticForm.Similitude
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Basic

import Mathlib.Tactic.NormNum.IsSquare
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Round

/-!
# Similarity Factors, Round Forms, `n`-Fold Pfister Roundness, and Pfister Neighbors

For a scalar quadratic form `Q : QuadraticForm R M` over a commutative semiring `R`, the subgroup
`QuadraticMap.similarityFactorGroup Q` of units `u : Rˣ` for which `(u : R) • Q` is isometric to
`Q` equals the image `(QuadraticMap.similitudeMultiplier Q).range` of the multiplier character on
the general orthogonal group `QuadraticMap.generalOrthogonalGroup Q`. A quadratic form `Q` is
*round* (`QuadraticMap.IsRound Q`) when `similarityFactorGroup Q` coincides as a subset of `Rˣ`
with the represented-unit value set `QuadraticMap.unitValueSet Q`.

## Main declarations

- `QuadraticMap.similarityFactorGroup`, `QuadraticMap.IsRound`,
  `QuadraticMap.IsRound.unitValueSubgroup`, `QuadraticForm.IsPfisterNeighborOf`.
- `QuadraticForm.similarityFactorGroup_eq_of_equivalent_hyperbolicPresentation_prod`,
  `QuadraticForm.isRound_iff_similarityFactorGroup_eq_top_of_not_anisotropic`,
  `QuadraticForm.isRound_weightedSumSquares_one_one_rat`,
  `QuadraticForm.not_isRound_weightedSumSquares_one_one_one_rat`.
- `QuadraticForm.isRound_pfisterForm`, `QuadraticForm.pfisterFormClass_isotropic_tfae`,
  `QuadraticForm.pfisterForm_isotropic_tfae`,
  `QuadraticForm.IsPfisterNeighborOf.exists_equivalent_prod`,
  `QuadraticForm.IsPfisterNeighborOf.isotropic_tfae`,
  `QuadraticForm.isPfisterNeighborOf_weightedSumSquares_one_one_one_rat`,
  `QuadraticForm.not_isPfisterNeighborOf_weightedSumSquares_one_one_one_rat`.

## References

* Priyabrata Mandal, *Norm Principles for ${\rm Go}(q)$ and ${\rm Spin}(q)$*, arXiv:2608.28286
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open QuadraticMap

namespace QuadraticMap

section CommSemiring

variable {R M M₁ M₂ : Type*} [CommSemiring R]
  [AddCommMonoid M] [AddCommMonoid M₁] [AddCommMonoid M₂]
  [Module R M] [Module R M₁] [Module R M₂]

/-- The *similarity factor group* $G(Q) \le R^\times$ of a quadratic form $Q : M \to R$, consisting
of units $u \in R^\times$ for which $(u \cdot Q)$ is isometrically equivalent to $Q$. -/
def similarityFactorGroup (Q : QuadraticForm R M) : Subgroup Rˣ where
  carrier := {u : Rˣ | ((u : R) • Q).Equivalent Q}
  one_mem' := by
    rw [Set.mem_ofPred_eq, Units.val_one, one_smul]
  mul_mem' hu hv := IsSimilarWith.trans hu hv
  inv_mem' hu := IsSimilarWith.symm hu

/-- Carrier characterization of `QuadraticMap.similarityFactorGroup`. -/
theorem similarityFactorGroup_def (Q : QuadraticForm R M) :
    (similarityFactorGroup Q : Set Rˣ) = {u : Rˣ | ((u : R) • Q).Equivalent Q} :=
  rfl

/-- Membership in `similarityFactorGroup Q` means `(u : R) • Q` is equivalent to `Q`. -/
@[simp, grind =]
theorem mem_similarityFactorGroup_iff {Q : QuadraticForm R M} {u : Rˣ} :
    u ∈ similarityFactorGroup Q ↔ ((u : R) • Q).Equivalent Q :=
  Iff.rfl

/-- Membership in `similarityFactorGroup Q` is equivalent to `IsSimilarWith Q Q u`. -/
theorem mem_similarityFactorGroup_iff_isSimilarWith {Q : QuadraticForm R M} {u : Rˣ} :
    u ∈ similarityFactorGroup Q ↔ IsSimilarWith Q Q u :=
  Iff.rfl

/-- The similarity factor group $G(Q)$ coincides with the range of the multiplier character
$\mu_Q : \mathrm{GO}(Q) \to R^\times$. -/
theorem similarityFactorGroup_eq_range_similitudeMultiplier (Q : QuadraticForm R M) :
    similarityFactorGroup Q = (similitudeMultiplier Q).range := by
  ext u
  exact mem_range_similitudeMultiplier_iff.symm

/-- As subsets of `Rˣ`, `similarityFactorGroup Q` equals `(similitudeMultiplier Q).range`. -/
@[simp]
theorem coe_similarityFactorGroup_eq_range_similitudeMultiplier (Q : QuadraticForm R M) :
    (similarityFactorGroup Q : Set Rˣ) = ((similitudeMultiplier Q).range : Set Rˣ) :=
  congrArg SetLike.coe (similarityFactorGroup_eq_range_similitudeMultiplier Q)

/-- Every square of a unit $u^2 \in (R^\times)^2$ belongs to `Q.similarityFactorGroup`. -/
theorem sq_mem_similarityFactorGroup (Q : QuadraticForm R M) (u : Rˣ) :
    u ^ 2 ∈ similarityFactorGroup Q :=
  isSimilarWith_sq Q u

/-- Isometric quadratic forms have the same similarity factor group. -/
theorem Equivalent.similarityFactorGroup_eq {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
    (h : Q₁.Equivalent Q₂) : similarityFactorGroup Q₁ = similarityFactorGroup Q₂ := by
  obtain ⟨e⟩ := h
  ext u
  rw [mem_similarityFactorGroup_iff_isSimilarWith, mem_similarityFactorGroup_iff_isSimilarWith,
    isSimilarWith_iff_exists_linearEquiv, isSimilarWith_iff_exists_linearEquiv]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨(e.symm.toLinearEquiv.trans f).trans e.toLinearEquiv, fun x ↦ ?_⟩,
    fun ⟨f, hf⟩ ↦ ⟨(e.toLinearEquiv.trans f).trans e.symm.toLinearEquiv, fun x ↦ ?_⟩⟩
  · change Q₂ (e (f (e.symm x))) = (u : R) • Q₂ x
    rw [e.map_app, hf.apply_equiv, e.symm.map_app]
  · change Q₁ (e.symm (f (e x))) = (u : R) • Q₁ x
    rw [e.symm.map_app, hf.apply_equiv, e.map_app]

/-- Equivalent scalar multiplication preserves `unitValueSet`: if $g \in G(Q)$ and $u \in D^*(Q)$,
then $g u \in D^*(Q)$. -/
theorem mul_mem_unitValueSet_of_mem_similarityFactorGroup {Q : QuadraticForm R M} {g u : Rˣ}
    (hg : g ∈ similarityFactorGroup Q) (hu : u ∈ unitValueSet Q) :
    g * u ∈ unitValueSet Q := by
  obtain ⟨e, he⟩ := isSimilarWith_iff_exists_linearEquiv.mp hg
  obtain ⟨x, hx⟩ := (represents_iff Q (u : R)).mp (mem_unitValueSet.mp hu)
  refine mem_unitValueSet.mpr ((represents_iff Q _).mpr ⟨e x, ?_⟩)
  rw [he.apply_equiv, smul_eq_mul, hx, Units.val_mul]

/-- If $Q$ represents $1$, then every unit similarity factor of $Q$ is represented by $Q$:
$G(Q) \subseteq D^*(Q)$. -/
theorem coe_similarityFactorGroup_subset_unitValueSet_of_one_mem {Q : QuadraticForm R M}
    (h1 : (1 : Rˣ) ∈ unitValueSet Q) :
    (similarityFactorGroup Q : Set Rˣ) ⊆ unitValueSet Q := by
  intro g hg
  simpa only [mul_one] using mul_mem_unitValueSet_of_mem_similarityFactorGroup hg h1

/-- A quadratic form $Q : M \to R$ is *round* (in the sense of Witt) when its similarity factor
group $G(Q)$ coincides as a subset of $R^\times$ with its represented-unit value set $D^*(Q)$. -/
def IsRound (Q : QuadraticForm R M) : Prop :=
  (similarityFactorGroup Q : Set Rˣ) = unitValueSet Q

/-- Definitional characterization of `QuadraticMap.IsRound`. -/
theorem isRound_def (Q : QuadraticForm R M) :
    Q.IsRound = ((similarityFactorGroup Q : Set Rˣ) = unitValueSet Q) :=
  rfl

/-- Pointwise characterization of `QuadraticMap.IsRound`: every unit `u` is a similarity factor of
`Q` if and only if `Q` represents `u`. -/
@[grind =]
theorem isRound_iff {Q : QuadraticForm R M} :
    Q.IsRound ↔ ∀ u : Rˣ, ((u : R) • Q).Equivalent Q ↔ u ∈ unitValueSet Q :=
  Set.ext_iff

/-- For a round form `Q`, membership in `similarityFactorGroup Q` coincides with membership in
`unitValueSet Q`. -/
theorem IsRound.mem_similarityFactorGroup_iff {Q : QuadraticForm R M} (hQ : Q.IsRound) {u : Rˣ} :
    u ∈ similarityFactorGroup Q ↔ u ∈ unitValueSet Q :=
  isRound_iff.mp hQ u

/-- Roundness is invariant under isometric equivalence of quadratic forms. -/
theorem Equivalent.isRound_iff {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
    (h : Q₁.Equivalent Q₂) : Q₁.IsRound ↔ Q₂.IsRound := by
  rw [isRound_def, isRound_def, h.similarityFactorGroup_eq, h.unitValueSet_eq]

/-- Every round quadratic form represents $1 \in R^\times$. -/
theorem IsRound.one_mem_unitValueSet {Q : QuadraticForm R M} (hQ : Q.IsRound) :
    (1 : Rˣ) ∈ unitValueSet Q :=
  hQ.mem_similarityFactorGroup_iff.mp (similarityFactorGroup Q).one_mem

/-- For a round quadratic form $Q$, the represented-unit set $D^*(Q)$ forms a subgroup of $R^\times$
equal to $G(Q)$. -/
def IsRound.unitValueSubgroup {Q : QuadraticForm R M} (hQ : Q.IsRound) : Subgroup Rˣ where
  carrier := unitValueSet Q
  one_mem' := hQ.one_mem_unitValueSet
  mul_mem' hu hv :=
    mul_mem_unitValueSet_of_mem_similarityFactorGroup
      (hQ.mem_similarityFactorGroup_iff.mpr hu) hv
  inv_mem' hu :=
    hQ.mem_similarityFactorGroup_iff.mp
      ((similarityFactorGroup Q).inv_mem (hQ.mem_similarityFactorGroup_iff.mpr hu))

/-- The underlying set of `hQ.unitValueSubgroup` is `unitValueSet Q`. -/
@[simp, grind =]
theorem IsRound.coe_unitValueSubgroup {Q : QuadraticForm R M} (hQ : Q.IsRound) :
    (hQ.unitValueSubgroup : Set Rˣ) = unitValueSet Q :=
  rfl

/-- Membership in `hQ.unitValueSubgroup` coincides with membership in `unitValueSet Q`. -/
@[simp, grind =]
theorem IsRound.mem_unitValueSubgroup_iff {Q : QuadraticForm R M} (hQ : Q.IsRound) {u : Rˣ} :
    u ∈ hQ.unitValueSubgroup ↔ u ∈ unitValueSet Q :=
  Iff.rfl

/-- As subgroups of `Rˣ`, `hQ.unitValueSubgroup` equals `similarityFactorGroup Q`. -/
theorem IsRound.unitValueSubgroup_eq_similarityFactorGroup {Q : QuadraticForm R M}
    (hQ : Q.IsRound) : hQ.unitValueSubgroup = similarityFactorGroup Q :=
  SetLike.ext' hQ.symm

/-- If $1 \in D^*(Q)$, then $Q$ is round if and only if $D^*(Q) \subseteq G(Q)$. -/
theorem isRound_iff_unitValueSet_subset_of_one_mem {Q : QuadraticForm R M}
    (h1 : (1 : Rˣ) ∈ unitValueSet Q) :
    Q.IsRound ↔ unitValueSet Q ⊆ (similarityFactorGroup Q : Set Rˣ) :=
  ⟨fun hQ ↦ hQ.symm.subset, fun hsub ↦
    Set.Subset.antisymm (coe_similarityFactorGroup_subset_unitValueSet_of_one_mem h1) hsub⟩

end CommSemiring

end QuadraticMap

namespace QuadraticForm

open TauCeti

section CommRing

variable {R : Type*} [CommRing R]

/-- Over any commutative ring `R`, the one-fold Pfister form `⟨1, -a⟩` is round. -/
@[simp]
theorem isRound_weightedSumSquares_one_neg (a : R) :
    (weightedSumSquares R ![1, -a]).IsRound :=
  QuadraticMap.isRound_iff.mpr (TauCeti.oneFoldPfister_smul_equivalent_iff a)

/-- Over any commutative ring `R`, the two-fold Pfister form `⟨1, -a, -b, a * b⟩` is round. -/
@[simp]
theorem isRound_weightedSumSquares_twoFoldPfister (a b : R) :
    (weightedSumSquares R ![1, -a, -b, a * b]).IsRound :=
  QuadraticMap.isRound_iff.mpr (TauCeti.twoFoldPfister_smul_equivalent_iff a b)

end CommRing

section UniversalIsotropic

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Every nondegenerate isotropic quadratic form over a field is universal on `Kˣ`: its
represented-unit value set is `Set.univ`. -/
theorem unitValueSet_eq_univ_of_nondegenerate_of_not_anisotropic {Q : QuadraticForm K V}
    (hQ : Q.Nondegenerate) (hiso : ¬ Q.Anisotropic) :
    unitValueSet Q = Set.univ :=
  Set.eq_univ_of_forall fun u ↦
    mem_unitValueSet.mpr (represents_of_nondegenerate_of_not_anisotropic Q hQ hiso (u : K))

end UniversalIsotropic

section HyperbolicStabilization

variable {K : Type*} [Field K] [Invertible (2 : K)]

private lemma mk_rankOne_mul_nsmul_hyperbolicClass (u : Kˣ) (m : ℕ) :
    Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ u⟩ * (m • hyperbolicClass K) =
      m • hyperbolicClass K := by
  rw [nsmul_eq_mul, mul_left_comm, RegularFormClass.mk_rankOne_mul_hyperbolicClass]

/-- For a diagonal presentation `p`, a unit `u` lies in `similarityFactorGroup (presentedForm p)`
if and only if `⟨u⟩ * [p] = [p]` in `RegularFormClass K`. -/
theorem mem_similarityFactorGroup_presentedForm_iff (p : RegularFormPresentation K) (u : Kˣ) :
    u ∈ (presentedForm p).similarityFactorGroup ↔
      Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ u⟩ *
          Quotient.mk (regularFormSetoid K) p =
        Quotient.mk (regularFormSetoid K) p := by
  rw [QuadraticMap.mem_similarityFactorGroup_iff,
    ← formClass_eq_iff ((u : K) • presentedForm p)
      ((QuadraticMap.nondegenerate_smul_iff u.isUnit _).mpr (nondegenerate_presentedForm p))
      (presentedForm p) (nondegenerate_presentedForm p),
    formClass_smul u (presentedForm p) (nondegenerate_presentedForm p), formClass_presentedForm]

/-- For every `m : ℕ`, the orthogonal sum `m • ℍ` (`presentedForm (hyperbolicPresentation K m)`)
has similarity factor group `⊤`. -/
@[simp]
theorem similarityFactorGroup_hyperbolicPresentation (m : ℕ) :
    (presentedForm (hyperbolicPresentation K m)).similarityFactorGroup = ⊤ := by
  ext u
  simp only [Subgroup.mem_top, iff_true, mem_similarityFactorGroup_presentedForm_iff,
    mk_hyperbolicPresentation]
  exact mk_rankOne_mul_nsmul_hyperbolicClass u m

/-- For `1 ≤ m`, the orthogonal sum `m • ℍ` (`presentedForm (hyperbolicPresentation K m)`) is
universal on `Kˣ`: `unitValueSet = Set.univ`. -/
@[simp]
theorem unitValueSet_hyperbolicPresentation {m : ℕ} (hm : 1 ≤ m) :
    unitValueSet (presentedForm (hyperbolicPresentation K m)) = Set.univ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  refine unitValueSet_eq_univ_of_nondegenerate_of_not_anisotropic
    (nondegenerate_presentedForm (hyperbolicPresentation K (1 + k))) ?_
  rw [← RegularFormClass.anisotropic_mk, mk_hyperbolicPresentation, add_comm 1 k]
  simpa only [add_zero] using
    not_anisotropic_succ_nsmul_hyperbolicClass_add k (0 : RegularFormClass K)

/-- For `1 ≤ m`, the orthogonal sum `m • ℍ` (`presentedForm (hyperbolicPresentation K m)`) is round.
-/
theorem isRound_hyperbolicPresentation {m : ℕ} (hm : 1 ≤ m) :
    (presentedForm (hyperbolicPresentation K m)).IsRound := by
  rw [QuadraticMap.isRound_def, similarityFactorGroup_hyperbolicPresentation, Subgroup.coe_top,
    unitValueSet_hyperbolicPresentation hm]

/-- **Hyperbolic stabilization of similarity factors**: adjoining any finite-dimensional hyperbolic
summand `m • ℍ` does not change `similarityFactorGroup` (by Witt cancellation). -/
@[simp]
theorem similarityFactorGroup_hyperbolicPresentation_prod {W : Type*} [AddCommGroup W]
    [Module K W] (m : ℕ) (Q₀ : QuadraticForm K W) :
    ((presentedForm (hyperbolicPresentation K m)).prod Q₀).similarityFactorGroup =
      Q₀.similarityFactorGroup := by
  ext u
  simp only [QuadraticMap.mem_similarityFactorGroup_iff, QuadraticMap.smul_prod]
  have huH : (((u : K) • presentedForm (hyperbolicPresentation K m))).Equivalent
      (presentedForm (hyperbolicPresentation K m)) := by
    have hmem : u ∈ (presentedForm (hyperbolicPresentation K m)).similarityFactorGroup := by
      simp only [similarityFactorGroup_hyperbolicPresentation, Subgroup.mem_top]
    exact QuadraticMap.mem_similarityFactorGroup_iff.mp hmem
  refine ⟨fun h ↦ ?_, fun h ↦ huH.prod h⟩
  exact equivalent_of_equivalent_prod (nondegenerate_presentedForm (hyperbolicPresentation K m))
    ((huH.symm.prod (QuadraticMap.Equivalent.refl ((u : K) • Q₀))).trans h)

/-- If `Q` is isometric to `m • ℍ ⊥ Q_an`, then `Q` and `Q_an` have the exact same group of unit
similarity factors: `G(Q) = G(Q_an)`. -/
theorem similarityFactorGroup_eq_of_equivalent_hyperbolicPresentation_prod
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {Q : QuadraticForm K V} {Q_an : QuadraticForm K W} {m : ℕ}
    (hdecomp : Q.Equivalent ((presentedForm (hyperbolicPresentation K m)).prod Q_an)) :
    Q.similarityFactorGroup = Q_an.similarityFactorGroup := by
  rw [hdecomp.similarityFactorGroup_eq, similarityFactorGroup_hyperbolicPresentation_prod]

/-- On `RegularFormClass K`, multiplying a class `c` by a rank-one unit class `⟨u⟩` fixes `c` if and
only if it fixes `c.anisotropicPart`. -/
theorem mk_rankOne_mul_eq_self_iff_anisotropicPart (c : RegularFormClass K) (u : Kˣ) :
    Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ u⟩ * c = c ↔
      Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ u⟩ * c.anisotropicPart =
        c.anisotropicPart := by
  conv_lhs => rw [c.wittDecomposition]
  rw [mul_add, mk_rankOne_mul_nsmul_hyperbolicClass, add_left_cancel_iff]

/-- **Roundness criterion for isotropic regular forms**: if `Q` is a nondegenerate isotropic
quadratic form on a `K`-vector space and `Q ≅ m • ℍ ⊥ Q_an`, then `Q` is round if and only if
`G(Q_an) = ⊤`. -/
theorem isRound_iff_similarityFactorGroup_eq_top_of_not_anisotropic
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) (hiso : ¬ Q.Anisotropic)
    {Q_an : QuadraticForm K W} {m : ℕ}
    (hdecomp : Q.Equivalent ((presentedForm (hyperbolicPresentation K m)).prod Q_an)) :
    Q.IsRound ↔ Q_an.similarityFactorGroup = ⊤ := by
  rw [QuadraticMap.isRound_def,
    similarityFactorGroup_eq_of_equivalent_hyperbolicPresentation_prod hdecomp,
    unitValueSet_eq_univ_of_nondegenerate_of_not_anisotropic hQ hiso,
    ← Subgroup.coe_top, SetLike.coe_set_eq]

/-- Bridging `QuadraticMap.similarityFactorGroup` on a regular finite-dimensional form `Q` with
multiplication by `⟨u⟩` in `TauCeti.RegularFormClass K`. -/
theorem mem_similarityFactorGroup_iff_formClass_eq {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) (u : Kˣ) :
    u ∈ Q.similarityFactorGroup ↔
      Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ u⟩ * formClass Q hQ = formClass Q hQ := by
  rw [QuadraticMap.mem_similarityFactorGroup_iff,
    ← formClass_eq_iff ((u : K) • Q)
      ((QuadraticMap.nondegenerate_smul_iff u.isUnit Q).mpr hQ) Q hQ,
    formClass_smul]

end HyperbolicStabilization

section RationalWitnesses

/-- Positive witness over `ℚ`: the binary sum of two squares `Q₂(x₁, x₂) = x₁² + x₂²`
(`weightedSumSquares ℚ ![1, 1]`) is round. -/
theorem isRound_weightedSumSquares_one_one_rat :
    (weightedSumSquares ℚ ![(1 : ℚ), 1]).IsRound := by
  have heq : (![(1 : ℚ), 1] : Fin 2 → ℚ) = ![1, -(-1 : ℚ)] := by
    ext i
    fin_cases i <;> norm_num
  rw [heq]
  exact isRound_weightedSumSquares_one_neg (-1 : ℚ)

/-- Over `ℚ`, the ternary sum of three squares `Q₃(x₁, x₂, x₃) = x₁² + x₂² + x₃²` represents the
unit `2 ∈ ℚˣ` via `(1, 1, 0)`. -/
theorem two_mem_unitValueSet_weightedSumSquares_one_one_one_rat :
    Units.mk0 (2 : ℚ) two_ne_zero ∈
      unitValueSet (weightedSumSquares ℚ ![(1 : ℚ), 1, 1]) := by
  rw [mem_unitValueSet, represents_iff, Set.mem_range]
  refine ⟨![1, 1, 0], ?_⟩
  simp [weightedSumSquares_apply, Fin.sum_univ_three]
  norm_num

/-- `2 : ℚ` is not a square in `ℚ`. -/
theorem not_isSquare_two_rat : ¬ IsSquare (2 : ℚ) := by norm_num

/-- Over `ℚ`, the unit `2 ∈ ℚˣ` is not a similarity factor of `Q₃(x₁, x₂, x₃) = x₁² + x₂² + x₃²`. -/
theorem two_notMem_similarityFactorGroup_weightedSumSquares_one_one_one_rat :
    Units.mk0 (2 : ℚ) two_ne_zero ∉
      (weightedSumSquares ℚ ![(1 : ℚ), 1, 1]).similarityFactorGroup := by
  intro hmem
  let Q₃ : QuadraticForm ℚ (Fin 3 → ℚ) := weightedSumSquares ℚ ![(1 : ℚ), 1, 1]
  let : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  let b : Module.Basis (Fin 3) ℚ (Fin 3 → ℚ) := Pi.basisFun ℚ (Fin 3)
  let p₃ : RegularFormPresentation ℚ := ⟨3, ![1, 1, 1]⟩
  have hQ₃_pres : Q₃ = presentedForm p₃ := by
    ext x
    rw [presentedForm_apply, weightedSumSquares_apply]
    simp [p₃, Fin.sum_univ_three]
  have hnd : Q₃.Nondegenerate := hQ₃_pres ▸ nondegenerate_presentedForm p₃
  have hnd_polar : Q₃.polarBilin.Nondegenerate :=
    QuadraticMap.nondegenerate_polar_iff.mpr hnd
  have hdet_ne : (LinearMap.BilinForm.toMatrix b Q₃.polarBilin).det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hnd_polar
  have hodd : Odd (Module.finrank ℚ (Fin 3 → ℚ)) := by
    rw [Module.finrank_fin_fun]
    exact ⟨1, rfl⟩
  have hsq : IsSquare ((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ) :=
    QuadraticMap.IsSimilarWith.isSquare_coe_of_odd_finrank_of_det_ne_zero b hdet_ne hodd hmem
  exact not_isSquare_two_rat hsq

/-- Negative witness over `ℚ`: the positive-definite ternary form `weightedSumSquares ℚ ![1, 1, 1]`
represents `2` while `2 ∉ G(Q₃)`, so `Q₃` is not round. -/
theorem not_isRound_weightedSumSquares_one_one_one_rat :
    ¬ (weightedSumSquares ℚ ![(1 : ℚ), 1, 1]).IsRound := by
  intro hround
  exact two_notMem_similarityFactorGroup_weightedSumSquares_one_one_one_rat
    (hround.mem_similarityFactorGroup_iff.mpr
      two_mem_unitValueSet_weightedSumSquares_one_one_one_rat)

end RationalWitnesses

section PfisterUnitOne

variable {K : Type*} [Field K]

private lemma sigma_snd_eq_of_eq {p₁ p₂ : RegularFormPresentation K} (h : p₁ = p₂)
    (i : Fin p₁.1) : p₁.2 i = p₂.2 (Fin.cast (congrArg Sigma.fst h) i) := by
  subst h
  rfl

/-- The first diagonal weight of any `n`-fold Pfister form `pfisterForm a` is `1`. -/
@[simp]
theorem pfisterForm_zero_idx {n : ℕ} (a : Fin n → Kˣ) :
    pfisterForm a (0 : Fin (2 ^ n)) = 1 := by
  induction n with
  | zero => rw [pfisterForm_zero]
  | succ n ih =>
    let p : RegularFormPresentation K := ⟨2 ^ n, pfisterForm (Fin.tail a)⟩
    let q : RegularFormPresentation K := ⟨2, ![1, -(a 0)]⟩
    have hcons := pfisterPresentation_cons a
    change (⟨2 ^ (n + 1), pfisterForm a⟩ : RegularFormPresentation K).2 0 = 1
    rw [sigma_snd_eq_of_eq hcons 0]
    have hidx : Fin.cast (congrArg Sigma.fst hcons) 0 =
        Fin.cast (RegularFormPresentation.fst_tmul p q).symm
          (finProdFinEquiv ((0 : Fin (2 ^ n)), (0 : Fin 2))) :=
      Fin.ext (by simp [p, q, finProdFinEquiv])
    rw [hidx, RegularFormPresentation.tmul_apply]
    change pfisterForm (Fin.tail a) 0 * ![1, -(a 0)] 0 = 1
    rw [ih (Fin.tail a), Matrix.cons_val_zero, mul_one]

/-- Every `n`-fold Pfister form represents `1 ∈ Kˣ`. -/
theorem one_mem_unitValueSet_pfisterForm {n : ℕ} (a : Fin n → Kˣ) :
    (1 : Kˣ) ∈ unitValueSet (presentedForm ⟨2 ^ n, pfisterForm a⟩) := by
  rw [mem_unitValueSet, represents_iff, Set.mem_range]
  refine ⟨Pi.single (0 : Fin (2 ^ n)) 1, ?_⟩
  rw [presentedForm_apply, Fintype.sum_eq_single (0 : Fin (2 ^ n))]
  · simp
  · intro j hji
    simp [Pi.single_eq_of_ne hji]

end PfisterUnitOne

section PfisterRoundAndHyperbolic

variable {K : Type*} [Field K] [Invertible (2 : K)]

/-- Inductive decomposition of `presentedForm ⟨2 ^ (n + 1), pfisterForm a⟩` as the orthogonal sum
`φ ⊥ (-a 0) • φ`, where `φ = presentedForm ⟨2 ^ n, pfisterForm (Fin.tail a)⟩`. -/
theorem equivalent_pfisterForm_succ {n : ℕ} (a : Fin (n + 1) → Kˣ) :
    (presentedForm ⟨2 ^ (n + 1), pfisterForm a⟩).Equivalent
      ((presentedForm ⟨2 ^ n, pfisterForm (Fin.tail a)⟩).prod
        ((-(a 0 : K)) • presentedForm ⟨2 ^ n, pfisterForm (Fin.tail a)⟩)) := by
  let φ : RegularFormPresentation K := ⟨2 ^ n, pfisterForm (Fin.tail a)⟩
  have hnd_smul : ((-(a 0 : K)) • presentedForm φ).Nondegenerate :=
    (QuadraticMap.nondegenerate_smul_iff (-a 0).isUnit _).mpr (nondegenerate_presentedForm φ)
  have hsmul : formClass ((-(a 0 : K)) • presentedForm φ) hnd_smul =
      Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ -(a 0)⟩ *
        Quotient.mk (regularFormSetoid K) φ := by
    have hcoe : (-(a 0 : K)) = ((-a 0 : Kˣ) : K) := by simp
    have h1 := formClass_smul (-a 0) (presentedForm φ) (nondegenerate_presentedForm φ)
    rw [formClass_presentedForm] at h1
    simpa only [← hcoe] using h1
  rw [← formClass_eq_iff (presentedForm ⟨2 ^ (n + 1), pfisterForm a⟩)
      (nondegenerate_presentedForm _) _ ((nondegenerate_presentedForm φ).prod hnd_smul),
    formClass_presentedForm,
    formClass_prod (presentedForm φ) (nondegenerate_presentedForm φ) _ hnd_smul,
    formClass_presentedForm, hsmul,
    ← pfisterFormClass_eq_mk, ← Fin.cons_self_tail a, pfisterFormClass_cons, Fin.cons_self_tail,
    add_mul, one_mul, pfisterFormClass_eq_mk]

/-- **Witt–Pfister theorem**: over any field `K` of characteristic different from `2`, every
`n`-fold Pfister form `presentedForm ⟨2 ^ n, pfisterForm a⟩` (`n : ℕ`, `a : Fin n → Kˣ`) is round.
-/
@[simp]
theorem isRound_pfisterForm {n : ℕ} (a : Fin n → Kˣ) :
    (presentedForm ⟨2 ^ n, pfisterForm a⟩).IsRound := by
  refine (QuadraticMap.isRound_iff_unitValueSet_subset_of_one_mem
    (one_mem_unitValueSet_pfisterForm a)).mpr ?_
  induction n with
  | zero =>
    intro u hu
    rw [SetLike.mem_coe, mem_similarityFactorGroup_presentedForm_iff]
    obtain ⟨v, hv⟩ := (represents_iff _ (u : K)).mp (mem_unitValueSet.mp hu)
    rw [presentedForm_apply] at hv
    have hv' : v 0 * v 0 = (u : K) := by
      rw [← Fin.sum_univ_one fun i ↦ v i * v i]
      refine Eq.trans ?_ hv
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [pfisterForm_zero]
    have hv0 : v 0 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hv'
      exact u.ne_zero hv'.symm
    let w : Kˣ := Units.mk0 (v 0) hv0
    have hu_sq : u = w ^ 2 := by
      ext
      simpa [w, pow_two] using hv'.symm
    have hsq_mem : w ^ 2 ∈ (presentedForm ⟨2 ^ 0, pfisterForm a⟩).similarityFactorGroup :=
      QuadraticMap.sq_mem_similarityFactorGroup _ w
    rw [← hu_sq] at hsq_mem
    exact (mem_similarityFactorGroup_presentedForm_iff _ u).mp hsq_mem
  | succ n ih =>
    intro u hu
    let b : Kˣ := a 0
    let φ_pres : RegularFormPresentation K := ⟨2 ^ n, pfisterForm (Fin.tail a)⟩
    have hsplit := equivalent_pfisterForm_succ a
    rw [hsplit.unitValueSet_eq] at hu
    obtain ⟨⟨x, y⟩, hxy⟩ := (represents_iff _ (u : K)).mp (mem_unitValueSet.mp hu)
    simp only [QuadraticMap.prod_apply, smul_apply, smul_eq_mul] at hxy
    have hxy' : presentedForm φ_pres x + -(b : K) * presentedForm φ_pres y = (u : K) := hxy
    rw [SetLike.mem_coe, mem_similarityFactorGroup_presentedForm_iff,
      ← pfisterFormClass_eq_mk, ← Fin.cons_self_tail a, pfisterFormClass_cons]
    set ψ : RegularFormClass K := pfisterFormClass (Fin.tail a)
    have hψ_mk : ψ = Quotient.mk (regularFormSetoid K) φ_pres :=
      pfisterFormClass_eq_mk (Fin.tail a)
    have ih' : ∀ v : Kˣ, v ∈ unitValueSet (presentedForm φ_pres) →
        Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ v⟩ * ψ = ψ := fun v hv ↦ by
      rw [hψ_mk, ← mem_similarityFactorGroup_presentedForm_iff]
      exact ih (Fin.tail a) hv
    have hpair (c d : Kˣ) :
        Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ c⟩ +
            Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ d⟩ =
          Quotient.mk (regularFormSetoid K) ⟨2, ![c, d]⟩ := by
      rw [RegularFormClass.mk_succ_eq_mk_rankOne_add ![c, d]]
      congr 2
      refine RegularFormPresentation.ext rfl fun i ↦ ?_
      fin_cases i
      rfl
    by_cases hx0 : presentedForm φ_pres x = 0
    · have hy_ne : presentedForm φ_pres y ≠ 0 := by
        intro hy0
        rw [hx0, hy0, mul_zero, add_zero] at hxy'
        exact u.ne_zero hxy'.symm
      let y₀ : Kˣ := Units.mk0 (presentedForm φ_pres y) hy_ne
      have hy₀_sim : Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ y₀⟩ * ψ = ψ :=
        ih' y₀ (mem_unitValueSet.mpr ((represents_iff _ _).mpr ⟨y, rfl⟩))
      have hu_eq : u = (-b) * y₀ := by
        ext
        rw [Units.val_mul, Units.val_neg]
        simpa only [hx0, zero_add, y₀, Units.val_mk0] using hxy'.symm
      have h1fold : Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ -b⟩ *
          (1 + Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ -b⟩) =
          1 + Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ -b⟩ := by
        rw [← RegularFormClass.mk_rankOne_one, hpair 1 (-b),
          ← mem_similarityFactorGroup_presentedForm_iff, presentedForm_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one, Units.val_neg]
        rw [QuadraticMap.mem_similarityFactorGroup_iff, TauCeti.oneFoldPfister_smul_equivalent_iff,
          mem_unitValueSet, represents_iff, Set.mem_range]
        exact ⟨![0, 1], by simp [weightedSumSquares_apply, Fin.sum_univ_two]⟩
      rw [hu_eq, ← RegularFormClass.mk_rankOne_mul_mk_rankOne]
      calc
        (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ -b⟩ *
            Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ y₀⟩) *
            ((1 + Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ -b⟩) * ψ)
          = (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ -b⟩ *
              (1 + Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ -b⟩)) *
              (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ y₀⟩ * ψ) := by ring
        _ = (1 + Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ -b⟩) * ψ := by
          rw [h1fold, hy₀_sim]
    · by_cases hy0 : presentedForm φ_pres y = 0
      · have hu_val : presentedForm φ_pres x = (u : K) := by
          simpa only [hy0, mul_zero, add_zero] using hxy'
        have hu_mem : u ∈ unitValueSet (presentedForm φ_pres) :=
          mem_unitValueSet.mpr ((represents_iff _ _).mpr ⟨x, hu_val⟩)
        have hu_sim : Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ u⟩ * ψ = ψ := ih' u hu_mem
        calc
          Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ u⟩ *
              ((1 + Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ -b⟩) * ψ)
            = (1 + Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ -b⟩) *
                (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ u⟩ * ψ) := by ring
          _ = (1 + Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ -b⟩) * ψ := by rw [hu_sim]
      · let x₀ : Kˣ := Units.mk0 (presentedForm φ_pres x) hx0
        let y₀ : Kˣ := Units.mk0 (presentedForm φ_pres y) hy0
        have hx₀_sim : Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ x₀⟩ * ψ = ψ :=
          ih' x₀ (mem_unitValueSet.mpr ((represents_iff _ _).mpr ⟨x, rfl⟩))
        have hy₀_sim : Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ y₀⟩ * ψ = ψ :=
          ih' y₀ (mem_unitValueSet.mpr ((represents_iff _ _).mpr ⟨y, rfl⟩))
        have hxy₀_sim : Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ x₀ * y₀⟩ * ψ = ψ := by
          rw [← RegularFormClass.mk_rankOne_mul_mk_rankOne, mul_assoc, hy₀_sim, hx₀_sim]
        have hbin_mem :
            u ∈ unitValueSet (weightedSumSquares K ![(x₀ : K), ((-b * y₀ : Kˣ) : K)]) := by
          rw [mem_unitValueSet, represents_iff, Set.mem_range]
          refine ⟨![1, 1], ?_⟩
          simp only [weightedSumSquares_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, smul_eq_mul, mul_one, Units.val_mul, Units.val_neg]
          exact hxy'
        have hbin_equiv : (weightedSumSquares K ![(x₀ : K), ((-b * y₀ : Kˣ) : K)]).Equivalent
            (weightedSumSquares K ![(u : K), (x₀ : K) * ((-b * y₀ : Kˣ) : K) * u]) :=
          (TauCeti.mem_unitValueSet_binary_iff_equivalent _ _ u).mp hbin_mem
        have hbin_class :
            Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ x₀⟩ +
                Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ -b * y₀⟩ =
              Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ u⟩ +
                Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ x₀ * (-b * y₀) * u⟩ := by
          rw [hpair, hpair, RegularFormClass.mk_eq_mk_iff, presentedForm_two, presentedForm_two]
          simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mul] using hbin_equiv
        have hstep1 :
            (1 + Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ -b⟩) * ψ =
              (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ x₀⟩ +
                Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ -b * y₀⟩) * ψ := by
          rw [add_mul, one_mul, add_mul, ← RegularFormClass.mk_rankOne_mul_mk_rankOne (-b) y₀,
            mul_assoc, hy₀_sim, hx₀_sim]
        have hcoeff : x₀ * (-b * y₀) * u = u * -b * (x₀ * y₀) := by
          ext
          simp only [Units.val_mul, Units.val_neg]
          ring
        have hstep2 :
            (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ u⟩ +
                Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ x₀ * (-b * y₀) * u⟩) * ψ =
              Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ u⟩ *
                ((1 + Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ -b⟩) * ψ) := by
          rw [hcoeff, add_mul, ← RegularFormClass.mk_rankOne_mul_mk_rankOne (u * -b) (x₀ * y₀),
            mul_assoc, hxy₀_sim, ← RegularFormClass.mk_rankOne_mul_mk_rankOne u (-b)]
          ring
        rw [← hstep2, ← hbin_class, ← hstep1]

/-- For every `n : ℕ`, `a : Fin n → Kˣ`, and `u : Kˣ`, `u` is a similarity factor of the `n`-fold
Pfister form `presentedForm ⟨2 ^ n, pfisterForm a⟩` if and only if the Pfister form represents `u`.
-/
theorem mem_similarityFactorGroup_pfisterForm_iff {n : ℕ} (a : Fin n → Kˣ) (u : Kˣ) :
    u ∈ (presentedForm ⟨2 ^ n, pfisterForm a⟩).similarityFactorGroup ↔
      u ∈ unitValueSet (presentedForm ⟨2 ^ n, pfisterForm a⟩) :=
  (isRound_pfisterForm a).mem_similarityFactorGroup_iff

/-- Class-level **Witt–Pfister theorem**: in `RegularFormClass K`, `⟨u⟩ * pfisterFormClass a =
pfisterFormClass a` if and only if `u` is represented by `presentedForm ⟨2 ^ n, pfisterForm a⟩`. -/
theorem mk_rankOne_mul_pfisterFormClass_eq_iff {n : ℕ} (a : Fin n → Kˣ) (u : Kˣ) :
    Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ u⟩ * pfisterFormClass a = pfisterFormClass a ↔
      u ∈ unitValueSet (presentedForm ⟨2 ^ n, pfisterForm a⟩) := by
  rw [pfisterFormClass_eq_mk, ← mem_similarityFactorGroup_presentedForm_iff,
    mem_similarityFactorGroup_pfisterForm_iff]

/-- Key induction step: every isotropic `n`-fold Pfister form class has `1 ≤ n` and equals
`2 ^ (n - 1) • hyperbolicClass K`. -/
private theorem pfisterFormClass_eq_hyperbolic_of_not_anisotropic {n : ℕ} (a : Fin n → Kˣ)
    (hiso : ¬ (pfisterFormClass a).Anisotropic) :
    1 ≤ n ∧ pfisterFormClass a = 2 ^ (n - 1) • hyperbolicClass K := by
  induction n with
  | zero =>
    exfalso
    apply hiso
    apply RegularFormClass.anisotropic_of_rank_le_one
    rw [rank_pfisterFormClass]
    norm_num
  | succ m ih =>
    refine ⟨Nat.succ_pos m, ?_⟩
    simp only [Nat.add_sub_cancel]
    by_cases hφ : (pfisterFormClass (Fin.tail a)).Anisotropic
    · let φ := presentedForm ⟨2 ^ m, pfisterForm (Fin.tail a)⟩
      have hφ_form : φ.Anisotropic := by
        rwa [pfisterFormClass_eq_mk, RegularFormClass.anisotropic_mk] at hφ
      have hiso_form : ¬ (presentedForm ⟨2 ^ (m + 1), pfisterForm a⟩).Anisotropic := by
        rwa [pfisterFormClass_eq_mk, RegularFormClass.anisotropic_mk] at hiso
      have hiso_prod : ¬ (φ.prod ((-(a 0 : K)) • φ)).Anisotropic :=
        fun h ↦ hiso_form ((equivalent_pfisterForm_succ a).anisotropic_iff.mpr h)
      obtain ⟨⟨x, y⟩, hxy_ne, hxy_zero⟩ := (not_anisotropic_iff_exists _).mp hiso_prod
      simp only [QuadraticMap.prod_apply, smul_apply, smul_eq_mul] at hxy_zero
      have hy_ne : y ≠ 0 := by
        intro hy0
        have hx0_val : φ x = 0 := by simpa [hy0] using hxy_zero
        have hx0 : x = 0 := hφ_form x hx0_val
        exact hxy_ne (Prod.ext hx0 hy0)
      have hφy_ne : φ y ≠ 0 := fun h0 ↦ hy_ne (hφ_form y h0)
      have hφx_eq : φ x = (a 0 : K) * φ y := by linear_combination hxy_zero
      have hφx_ne : φ x ≠ 0 := by
        rw [hφx_eq]
        exact mul_ne_zero (a 0).ne_zero hφy_ne
      let ux : Kˣ := Units.mk0 (φ x) hφx_ne
      let uy : Kˣ := Units.mk0 (φ y) hφy_ne
      have ha0_eq : a 0 = ux * uy⁻¹ := by
        ext
        have huy_inv : ((uy⁻¹ : Kˣ) : K) = (φ y)⁻¹ := Units.val_inv_eq_inv_val uy
        simp only [Units.val_mul, ux, Units.val_mk0, huy_inv]
        rw [hφx_eq, mul_assoc, mul_inv_cancel₀ hφy_ne, mul_one]
      have hux_mem : ux ∈ φ.similarityFactorGroup :=
        (mem_similarityFactorGroup_pfisterForm_iff (Fin.tail a) ux).mpr
          (mem_unitValueSet.mpr ((represents_iff _ _).mpr ⟨x, rfl⟩))
      have huy_mem : uy ∈ φ.similarityFactorGroup :=
        (mem_similarityFactorGroup_pfisterForm_iff (Fin.tail a) uy).mpr
          (mem_unitValueSet.mpr ((represents_iff _ _).mpr ⟨y, rfl⟩))
      have ha0_mem : a 0 ∈ φ.similarityFactorGroup := by
        rw [ha0_eq]
        exact φ.similarityFactorGroup.mul_mem hux_mem (φ.similarityFactorGroup.inv_mem huy_mem)
      have ha0_class :
          Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a 0⟩ * pfisterFormClass (Fin.tail a) =
            pfisterFormClass (Fin.tail a) := by
        rw [pfisterFormClass_eq_mk]
        exact (mem_similarityFactorGroup_presentedForm_iff _ (a 0)).mp ha0_mem
      rw [← Fin.cons_self_tail a, pfisterFormClass_cons, add_mul, one_mul]
      have hneg_a0 : Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ -(a 0)⟩ =
          Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ (-1 : Kˣ)⟩ *
            Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a 0⟩ := by
        rw [RegularFormClass.mk_rankOne_mul_mk_rankOne, neg_one_mul]
      rw [hneg_a0, mul_assoc, ha0_class, RegularFormClass.add_neg_one_mul, rank_pfisterFormClass]
    · obtain ⟨hm1, hφ_hyp⟩ := ih (Fin.tail a) hφ
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm1
      simp only [Nat.add_sub_cancel_left] at hφ_hyp
      rw [← Fin.cons_self_tail a, pfisterFormClass_cons, hφ_hyp, nsmul_eq_mul, mul_left_comm,
        RegularFormClass.mul_hyperbolicClass, ← nsmul_eq_mul]
      have hrank2 :
          RegularFormClass.rank (1 + Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ -(a 0)⟩) =
            2 := by
        rw [RegularFormClass.rank_add, RegularFormClass.rank_one, RegularFormClass.rank_mk]
        rfl
      rw [hrank2, ← mul_nsmul', pow_add, pow_one, mul_comm (2 ^ k) 2]

/-- **Isotropic `n`-fold Pfister form classes are hyperbolic** (for arbitrary `n : ℕ` and
`a : Fin n → Kˣ`): the following are equivalent:
1. `pfisterFormClass a` is isotropic (`¬ (pfisterFormClass a).Anisotropic`);
2. `1 ≤ n` and `pfisterFormClass a = 2 ^ (n - 1) • hyperbolicClass K`;
3. `pfisterClass a = 0` in `WittRing K`. -/
theorem pfisterFormClass_isotropic_tfae {n : ℕ} (a : Fin n → Kˣ) :
    [¬ (pfisterFormClass a).Anisotropic,
      1 ≤ n ∧ pfisterFormClass a = 2 ^ (n - 1) • hyperbolicClass K,
      pfisterClass a = 0].TFAE := by
  tfae_have 1 → 2 := pfisterFormClass_eq_hyperbolic_of_not_anisotropic a
  tfae_have 2 → 3 := by
    rintro ⟨_, hhyp⟩
    rw [← wittClass_pfisterFormClass, hhyp, map_nsmul, wittClass_hyperbolicClass, smul_zero]
  tfae_have 3 → 1 := fun h hani ↦ by
    rw [← wittClass_pfisterFormClass, wittClass_eq_zero_iff,
      RegularFormClass.anisotropicPart_eq_self hani] at h
    have hrank := rank_pfisterFormClass a
    rw [h, RegularFormClass.rank_zero] at hrank
    exact (by positivity : (2 ^ n : ℕ) ≠ 0) hrank.symm
  tfae_finish

/-- An `n`-fold Pfister form class is isotropic if and only if `1 ≤ n` and it equals
`2 ^ (n - 1) • hyperbolicClass K`. -/
theorem not_anisotropic_pfisterFormClass_iff {n : ℕ} (a : Fin n → Kˣ) :
    ¬ (pfisterFormClass a).Anisotropic ↔
      1 ≤ n ∧ pfisterFormClass a = 2 ^ (n - 1) • hyperbolicClass K :=
  (pfisterFormClass_isotropic_tfae a).out 1 2

/-- The Witt class `pfisterClass a` vanishes in `WittRing K` if and only if `pfisterFormClass a` is
isotropic. -/
@[simp]
theorem pfisterClass_eq_zero_iff_not_anisotropic {n : ℕ} (a : Fin n → Kˣ) :
    pfisterClass a = 0 ↔ ¬ (pfisterFormClass a).Anisotropic :=
  (pfisterFormClass_isotropic_tfae a).out 3 1

/-- Form-level **TFAE for isotropic `n`-fold Pfister forms** (`n : ℕ`, `a : Fin n → Kˣ`):
1. `presentedForm ⟨2 ^ n, pfisterForm a⟩` is isotropic;
2. `1 ≤ n` and `presentedForm ⟨2 ^ n, pfisterForm a⟩` is isometric to `2 ^ (n - 1)` hyperbolic
   planes (`presentedForm (hyperbolicPresentation K (2 ^ (n - 1)))`);
3. `pfisterClass a = 0` in `WittRing K`. -/
theorem pfisterForm_isotropic_tfae {n : ℕ} (a : Fin n → Kˣ) :
    [¬ (presentedForm ⟨2 ^ n, pfisterForm a⟩).Anisotropic,
      1 ≤ n ∧ (presentedForm ⟨2 ^ n, pfisterForm a⟩).Equivalent
        (presentedForm (hyperbolicPresentation K (2 ^ (n - 1)))),
      pfisterClass a = 0].TFAE := by
  have h1 : (¬ (presentedForm ⟨2 ^ n, pfisterForm a⟩).Anisotropic) ↔
      ¬ (pfisterFormClass a).Anisotropic := by
    rw [pfisterFormClass_eq_mk, RegularFormClass.anisotropic_mk]
  have h2 : (1 ≤ n ∧ (presentedForm ⟨2 ^ n, pfisterForm a⟩).Equivalent
        (presentedForm (hyperbolicPresentation K (2 ^ (n - 1))))) ↔
      (1 ≤ n ∧ pfisterFormClass a = 2 ^ (n - 1) • hyperbolicClass K) := by
    rw [← RegularFormClass.mk_eq_mk_iff, ← pfisterFormClass_eq_mk, mk_hyperbolicPresentation]
  tfae_have 1 ↔ 3 := h1.trans (pfisterClass_eq_zero_iff_not_anisotropic a).symm
  tfae_have 2 ↔ 3 :=
    h2.trans ((not_anisotropic_pfisterFormClass_iff a).symm.trans
      (pfisterClass_eq_zero_iff_not_anisotropic a).symm)
  tfae_finish

/-- Form-level equivalence: `presentedForm ⟨2 ^ n, pfisterForm a⟩` is isotropic if and only if
`pfisterClass a = 0`. -/
theorem not_anisotropic_pfisterForm_iff_pfisterClass_eq_zero {n : ℕ} (a : Fin n → Kˣ) :
    ¬ (presentedForm ⟨2 ^ n, pfisterForm a⟩).Anisotropic ↔ pfisterClass a = 0 :=
  (pfisterForm_isotropic_tfae a).out 1 3

end PfisterRoundAndHyperbolic

section PfisterNeighborDefs

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A quadratic form `Q` on a `K`-vector space `V` is a *Pfister neighbor* of the `n`-fold Pfister
form `⟨⟨a₁, …, aₙ⟩⟩` (`a : Fin n → Kˣ`) when `Q` is nondegenerate, `2 ^ n < 2 * Module.finrank K V`,
and `Q` is represented by `(c : K) • ⟨⟨a₁, …, aₙ⟩⟩` for some unit `c : Kˣ`. -/
def IsPfisterNeighborOf {n : ℕ} (Q : QuadraticForm K V) (a : Fin n → Kˣ) : Prop :=
  Q.Nondegenerate ∧ 2 ^ n < 2 * Module.finrank K V ∧
    ∃ c : Kˣ, Q.IsRepresentedBy ((c : K) • presentedForm ⟨2 ^ n, pfisterForm a⟩)

/-- Definitional characterization of `QuadraticForm.IsPfisterNeighborOf`. -/
theorem isPfisterNeighborOf_def {n : ℕ} (Q : QuadraticForm K V) (a : Fin n → Kˣ) :
    Q.IsPfisterNeighborOf a =
      (Q.Nondegenerate ∧ 2 ^ n < 2 * Module.finrank K V ∧
        ∃ c : Kˣ, Q.IsRepresentedBy ((c : K) • presentedForm ⟨2 ^ n, pfisterForm a⟩)) :=
  rfl

/-- Characterization of `QuadraticForm.IsPfisterNeighborOf`. -/
@[simp, grind =]
theorem isPfisterNeighborOf_iff {n : ℕ} {Q : QuadraticForm K V} {a : Fin n → Kˣ} :
    Q.IsPfisterNeighborOf a ↔
      Q.Nondegenerate ∧ 2 ^ n < 2 * Module.finrank K V ∧
        ∃ c : Kˣ, Q.IsRepresentedBy ((c : K) • presentedForm ⟨2 ^ n, pfisterForm a⟩) :=
  Iff.rfl

/-- Every Pfister neighbor is nondegenerate. -/
theorem IsPfisterNeighborOf.nondegenerate {n : ℕ} {Q : QuadraticForm K V} {a : Fin n → Kˣ}
    (h : Q.IsPfisterNeighborOf a) : Q.Nondegenerate :=
  h.1

/-- Every Pfister neighbor of an `n`-fold Pfister form satisfies `2 ^ n < 2 * finrank K V`. -/
theorem IsPfisterNeighborOf.two_pow_lt_two_mul_finrank {n : ℕ} {Q : QuadraticForm K V}
    {a : Fin n → Kˣ} (h : Q.IsPfisterNeighborOf a) : 2 ^ n < 2 * Module.finrank K V :=
  h.2.1

/-- Every Pfister neighbor of an `n`-fold Pfister form has `finrank` at most `2 ^ n` (and is
automatically finite-dimensional). -/
theorem IsPfisterNeighborOf.finrank_le {n : ℕ} {Q : QuadraticForm K V}
    {a : Fin n → Kˣ} (h : Q.IsPfisterNeighborOf a) : Module.finrank K V ≤ 2 ^ n := by
  obtain ⟨_, _, c, hrep⟩ := h
  obtain ⟨f, hf, _⟩ := (isRepresentedBy_iff Q _).mp hrep
  have hle := LinearMap.finrank_le_finrank_of_injective hf
  simpa only [Module.finrank_fin_fun] using hle

end PfisterNeighborDefs

section PfisterNeighborTheory

variable {K V : Type*} [Field K] [Invertible (2 : K)]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Complementary splitting of a Pfister neighbor**: if `Q` is a Pfister neighbor of `⟨⟨a⟩⟩`,
there exist `c : Kˣ` and a subspace `P` of `Fin (2 ^ n) → K` such that the restriction `Q_comp` of
`(c : K) • ⟨⟨a⟩⟩` to `P` is nondegenerate, `dim_K P = 2 ^ n - dim_K V < dim_K V`, and
`(c : K) • ⟨⟨a⟩⟩ ≅ Q ⊥ Q_comp`. -/
theorem IsPfisterNeighborOf.exists_equivalent_prod {n : ℕ} {Q : QuadraticForm K V}
    {a : Fin n → Kˣ} (h : Q.IsPfisterNeighborOf a) :
    ∃ (c : Kˣ) (P : Submodule K (Fin (2 ^ n) → K)),
      (((c : K) • presentedForm ⟨2 ^ n, pfisterForm a⟩).restrict P).Nondegenerate ∧
      Module.finrank K P = 2 ^ n - Module.finrank K V ∧
      Module.finrank K P < Module.finrank K V ∧
      ((c : K) • presentedForm ⟨2 ^ n, pfisterForm a⟩).Equivalent
        (Q.prod (((c : K) • presentedForm ⟨2 ^ n, pfisterForm a⟩).restrict P)) := by
  obtain ⟨hQ, hgt, c, hrep⟩ := h
  have hcπ : ((c : K) • presentedForm ⟨2 ^ n, pfisterForm a⟩).Nondegenerate :=
    (QuadraticMap.nondegenerate_smul_iff c.isUnit _).mpr (nondegenerate_presentedForm _)
  obtain ⟨P, hP_nd, hequiv⟩ := hrep.exists_equivalent_prod hQ hcπ
  have hdim_sum : 2 ^ n = Module.finrank K V + Module.finrank K P := by
    obtain ⟨e⟩ := hequiv
    have hlin := e.toLinearEquiv.finrank_eq
    simpa only [Module.finrank_fin_fun, Module.finrank_prod] using hlin
  have hdim_P : Module.finrank K P = 2 ^ n - Module.finrank K V := by omega
  have hlt_P : Module.finrank K P < Module.finrank K V := by omega
  exact ⟨c, P, hP_nd, hdim_P, hlt_P, hequiv⟩

/-- Equivalence of `IsPfisterNeighborOf` with the `RegularFormClass` complementary splitting
characterization: `Q` is a Pfister neighbor of `⟨⟨a⟩⟩` if and only if `Q` is nondegenerate,
`2 ^ n < 2 * dim_K V`, and there exist `c : Kˣ` and `q : RegularFormClass K` with
`⟨c⟩ * pfisterFormClass a = formClass Q hQ + q`. -/
theorem isPfisterNeighborOf_iff_exists_formClass_add {n : ℕ} (Q : QuadraticForm K V)
    (a : Fin n → Kˣ) :
    Q.IsPfisterNeighborOf a ↔
      ∃ hQ : Q.Nondegenerate, 2 ^ n < 2 * Module.finrank K V ∧
        ∃ (c : Kˣ) (q : RegularFormClass K),
          Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ c⟩ * pfisterFormClass a =
            formClass Q hQ + q := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨c, P, hP_nd, _, _, hequiv⟩ := h.exists_equivalent_prod
    have hcπ : ((c : K) • presentedForm ⟨2 ^ n, pfisterForm a⟩).Nondegenerate :=
      (QuadraticMap.nondegenerate_smul_iff c.isUnit _).mpr (nondegenerate_presentedForm _)
    refine ⟨h.nondegenerate, h.two_pow_lt_two_mul_finrank, c,
      formClass (((c : K) • presentedForm ⟨2 ^ n, pfisterForm a⟩).restrict P) hP_nd, ?_⟩
    have hcl := (formClass_eq_iff _ hcπ _ (h.nondegenerate.prod hP_nd)).mpr hequiv
    rw [formClass_smul c _ (nondegenerate_presentedForm _), formClass_presentedForm,
      ← pfisterFormClass_eq_mk, formClass_prod Q h.nondegenerate _ hP_nd] at hcl
    exact hcl
  · rintro ⟨hQ, hgt, c, q, hcl⟩
    refine ⟨hQ, hgt, c, ?_⟩
    obtain ⟨r, rfl⟩ := Quotient.exists_rep q
    have hcπ : ((c : K) • presentedForm ⟨2 ^ n, pfisterForm a⟩).Nondegenerate :=
      (QuadraticMap.nondegenerate_smul_iff c.isUnit _).mpr (nondegenerate_presentedForm _)
    have hprod_eq : formClass ((c : K) • presentedForm ⟨2 ^ n, pfisterForm a⟩) hcπ =
        formClass (Q.prod (presentedForm r)) (hQ.prod (nondegenerate_presentedForm r)) := by
      rw [formClass_smul c _ (nondegenerate_presentedForm _), formClass_presentedForm,
        ← pfisterFormClass_eq_mk, hcl,
        formClass_prod Q hQ (presentedForm r) (nondegenerate_presentedForm r),
        formClass_presentedForm]
    have hequiv : ((c : K) • presentedForm ⟨2 ^ n, pfisterForm a⟩).Equivalent
        (Q.prod (presentedForm r)) :=
      (formClass_eq_iff _ hcπ _ (hQ.prod (nondegenerate_presentedForm r))).mp hprod_eq
    exact (QuadraticMap.isRepresentedBy_prod_left Q (presentedForm r)).trans
      hequiv.symm.isRepresentedBy

/-- **Pfister neighbor isotropy transfer**: a Pfister neighbor `Q` of `⟨⟨a₁, …, aₙ⟩⟩` is isotropic
if and only if `⟨⟨a₁, …, aₙ⟩⟩` is isotropic. -/
theorem IsPfisterNeighborOf.not_anisotropic_iff {n : ℕ} {Q : QuadraticForm K V}
    {a : Fin n → Kˣ} (h : Q.IsPfisterNeighborOf a) :
    ¬ Q.Anisotropic ↔ ¬ (presentedForm ⟨2 ^ n, pfisterForm a⟩).Anisotropic := by
  obtain ⟨c, P, hP_nd, _, hlt_P, hequiv⟩ := h.exists_equivalent_prod
  let π := presentedForm ⟨2 ^ n, pfisterForm a⟩
  have hsmul_ani : ((c : K) • π).Anisotropic ↔ π.Anisotropic := by
    simp only [QuadraticMap.Anisotropic, smul_apply, c.isUnit.smul_eq_zero]
  refine ⟨fun hQ_iso ↦ ?_, fun hπ_iso hQ_ani ↦ ?_⟩
  · have hcπ_iso : ¬ ((c : K) • π).Anisotropic := fun hc ↦
      (QuadraticMap.isRepresentedBy_prod_left Q _).not_anisotropic hQ_iso
        (hequiv.anisotropic_iff.mp hc)
    exact fun hπ_ani ↦ hcπ_iso (hsmul_ani.mpr hπ_ani)
  · have hp0 : pfisterClass a = 0 :=
      (not_anisotropic_pfisterForm_iff_pfisterClass_eq_zero a).mp hπ_iso
    have hcπ : ((c : K) • π).Nondegenerate :=
      (QuadraticMap.nondegenerate_smul_iff c.isUnit _).mpr (nondegenerate_presentedForm _)
    have hcl : Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ c⟩ * pfisterFormClass a =
        formClass Q h.nondegenerate + formClass (((c : K) • π).restrict P) hP_nd := by
      have heq := (formClass_eq_iff _ hcπ _ (h.nondegenerate.prod hP_nd)).mpr hequiv
      rwa [formClass_smul c π (nondegenerate_presentedForm _), formClass_presentedForm,
        ← pfisterFormClass_eq_mk, formClass_prod Q h.nondegenerate _ hP_nd] at heq
    let negComp : RegularFormClass K :=
      Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ (-1 : Kˣ)⟩ *
        formClass (((c : K) • π).restrict P) hP_nd
    have hwitt : wittClass (formClass Q h.nondegenerate) = wittClass negComp := by
      have hsum0 : wittClass (formClass Q h.nondegenerate) +
          wittClass (formClass (((c : K) • π).restrict P) hP_nd) = 0 := by
        rw [← map_add, ← hcl, map_mul, wittClass_pfisterFormClass, hp0, mul_zero]
      have hneg : wittClass negComp =
          -wittClass (formClass (((c : K) • π).restrict P) hP_nd) := by
        rw [eq_neg_iff_add_eq_zero, add_comm, ← map_add, RegularFormClass.add_neg_one_mul,
          map_nsmul, wittClass_hyperbolicClass, smul_zero]
      rw [hneg]
      exact eq_neg_of_add_eq_zero_left hsum0
    have hQ_cl_ani : (formClass Q h.nondegenerate).Anisotropic :=
      (anisotropic_formClass Q h.nondegenerate).mpr hQ_ani
    have han_eq : formClass Q h.nondegenerate = RegularFormClass.anisotropicPart negComp := by
      rw [← RegularFormClass.anisotropicPart_eq_self hQ_cl_ani]
      exact wittClass_eq_iff_anisotropicPart_eq.mp hwitt
    have hr1 := congrArg RegularFormClass.rank han_eq
    rw [rank_formClass] at hr1
    have hr2 := RegularFormClass.rank_eq_two_mul_wittIndex_add negComp
    have hr3 : negComp.rank = Module.finrank K P := by
      simp only [negComp, RegularFormClass.rank_mul, RegularFormClass.rank_mk, one_mul,
        rank_formClass]
    omega

/-- A Pfister neighbor `Q` of `⟨⟨a₁, …, aₙ⟩⟩` is isotropic if and only if `pfisterClass a = 0` in
`WittRing K`. -/
theorem IsPfisterNeighborOf.not_anisotropic_iff_pfisterClass_eq_zero {n : ℕ}
    {Q : QuadraticForm K V} {a : Fin n → Kˣ} (h : Q.IsPfisterNeighborOf a) :
    ¬ Q.Anisotropic ↔ pfisterClass a = 0 :=
  h.not_anisotropic_iff.trans (not_anisotropic_pfisterForm_iff_pfisterClass_eq_zero a)

/-- **TFAE for isotropy of a Pfister neighbor**: if `Q` is a Pfister neighbor of `⟨⟨a₁, …, aₙ⟩⟩`,
the following are equivalent:
1. `Q` is isotropic (`¬ Q.Anisotropic`);
2. `presentedForm ⟨2 ^ n, pfisterForm a⟩` is isotropic;
3. `pfisterClass a = 0` in `WittRing K`. -/
theorem IsPfisterNeighborOf.isotropic_tfae {n : ℕ} {Q : QuadraticForm K V} {a : Fin n → Kˣ}
    (h : Q.IsPfisterNeighborOf a) :
    [¬ Q.Anisotropic,
      ¬ (presentedForm ⟨2 ^ n, pfisterForm a⟩).Anisotropic,
      pfisterClass a = 0].TFAE := by
  tfae_have 1 ↔ 2 := h.not_anisotropic_iff
  tfae_have 2 ↔ 3 := not_anisotropic_pfisterForm_iff_pfisterClass_eq_zero a
  tfae_finish

end PfisterNeighborTheory

section PfisterNeighborWitnesses

/-- Positive witness over `ℚ`: the ternary sum of three squares `weightedSumSquares ℚ ![1, 1, 1]`
on `Fin 3 → ℚ` is a Pfister neighbor of the `2`-fold Pfister form `⟨⟨-1, -1⟩⟩ = ⟨1, 1, 1, 1⟩`. -/
theorem isPfisterNeighborOf_weightedSumSquares_one_one_one_rat :
    IsPfisterNeighborOf (weightedSumSquares ℚ ![(1 : ℚ), 1, 1]) ![-1, -1] := by
  let p₃ : RegularFormPresentation ℚ := ⟨3, ![1, 1, 1]⟩
  have hQ₃ : weightedSumSquares ℚ ![(1 : ℚ), 1, 1] = presentedForm p₃ := by
    ext x
    rw [presentedForm_apply, weightedSumSquares_apply]
    simp [p₃, Fin.sum_univ_three]
  refine ⟨hQ₃ ▸ nondegenerate_presentedForm p₃, by rw [Module.finrank_fin_fun]; norm_num, 1, ?_⟩
  rw [isRepresentedBy_iff]
  let f : (Fin 3 → ℚ) →ₗ[ℚ] (Fin (2 ^ 2) → ℚ) :=
    { toFun := fun x ↦ ![x 0, x 1, x 2, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }
  refine ⟨f, fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · ext i
    fin_cases i
    · exact congrFun hxy 0
    · exact congrFun hxy 1
    · exact congrFun hxy 2
  · rw [smul_apply, Units.val_one, one_smul, presentedForm_apply,
      weightedSumSquares_apply, pfisterForm_two]
    simp [f, Fin.sum_univ_three, Fin.sum_univ_four]

/-- Negative witness over `ℚ`: the positive-definite ternary form `weightedSumSquares ℚ ![1, 1, 1]`
on `Fin 3 → ℚ` is not a Pfister neighbor of the isotropic `2`-fold Pfister form `⟨⟨1, 1⟩⟩`, even
though it is nondegenerate and satisfies `2 ^ 2 < 2 * Module.finrank ℚ (Fin 3 → ℚ)`. -/
theorem not_isPfisterNeighborOf_weightedSumSquares_one_one_one_rat :
    ¬ IsPfisterNeighborOf (weightedSumSquares ℚ ![(1 : ℚ), 1, 1]) ![1, 1] := by
  intro h
  let : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  have hani : (weightedSumSquares ℚ ![(1 : ℚ), 1, 1]).Anisotropic := by
    intro x hx
    rw [weightedSumSquares_apply] at hx
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      smul_eq_mul, one_mul] at hx
    have h0 : 0 ≤ x 0 * x 0 := mul_self_nonneg (x 0)
    have h1 : 0 ≤ x 1 * x 1 := mul_self_nonneg (x 1)
    have h2 : 0 ≤ x 2 * x 2 := mul_self_nonneg (x 2)
    have h01_2 := (add_eq_zero_iff_of_nonneg (add_nonneg h0 h1) h2).mp hx
    have h0_1 := (add_eq_zero_iff_of_nonneg h0 h1).mp h01_2.1
    ext i
    fin_cases i
    · exact mul_self_eq_zero.mp h0_1.1
    · exact mul_self_eq_zero.mp h0_1.2
    · exact mul_self_eq_zero.mp h01_2.2
  have hiso : ¬ (presentedForm ⟨2 ^ 2, pfisterForm ![(1 : ℚˣ), 1]⟩).Anisotropic := by
    intro hπ
    have hzero : presentedForm ⟨2 ^ 2, pfisterForm ![(1 : ℚˣ), 1]⟩ ![1, 1, 0, 0] = 0 := by
      rw [presentedForm_apply, pfisterForm_two]
      simp [Fin.sum_univ_four]
    have hvec : (![1, 1, 0, 0] : Fin (2 ^ 2) → ℚ) = 0 := hπ _ hzero
    exact one_ne_zero (congrFun hvec 0)
  exact (h.not_anisotropic_iff.mpr hiso) hani

end PfisterNeighborWitnesses

end QuadraticForm
