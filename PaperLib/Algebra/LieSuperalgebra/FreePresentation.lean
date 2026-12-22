module

public import PaperLib.Algebra.LieSuperalgebra.HomQuotient
public import Mathlib.Algebra.FreeNonUnitalNonAssocAlgebra

/-!
# Free Lie Superalgebras, Bracket Ideals, Free Presentations, and Hopf's Formula

Construction of free Lie superalgebras over an arbitrary commutative ring `R`, bracket ideals
`[L, I]`, free presentations, Hopf's invariant formula `M(L) = ([F, F] ∩ R) ⧸ [F, R]` for the
Schur multiplier of a Lie superalgebra, and canonical presentation invariance `schurMultiplierIso`.

## Main declarations

- `LieSuperalgebra.FreeLieSuperalgebra`, `LieSuperalgebra.freeLieSuperGrading`,
  `LieSuperalgebra.FreeLieSuperalgebra.ofEven`, `LieSuperalgebra.FreeLieSuperalgebra.ofOdd`,
  `LieSuperalgebra.FreeLieSuperalgebra.ofEven_mem_grading`,
  `LieSuperalgebra.FreeLieSuperalgebra.ofOdd_mem_grading`,
  `LieSuperalgebra.FreeLieSuperalgebra.hom_ext`, `LieSuperalgebra.FreeLieSuperalgebra.lift`,
  `LieSuperalgebra.FreeLieSuperalgebra.lift_ofEven_apply`,
  `LieSuperalgebra.FreeLieSuperalgebra.lift_ofOdd_apply`,
  `LieSuperalgebra.FreeLieSuperalgebra.lift_unique`: free Lie superalgebras on `ZMod 2`-graded
  generator sets and their universal property.
- `LieSuperalgebra.bracketIdeal`, `LieSuperalgebra.isGradedIdeal_bracketIdeal`,
  `LieSuperalgebra.bracketIdeal_le_derivedSubmodule_inf`, `LieSuperalgebra.bracketIdeal_mono`,
  `LieSuperalgebra.bracketIdeal_eq_bot_of_le_center`: bracket ideals `[L, I]` of graded ideals.
- `LieSuperalgebra.FreePresentation`, `LieSuperalgebra.FreePresentation.canonical`,
  `LieSuperalgebra.FreePresentation.quotient`, `LieSuperalgebra.schurMultiplier`,
  `LieSuperalgebra.schurMultiplier.mk`, `LieSuperalgebra.schurMultiplierIso`: free presentations
  and presentation-invariance of the Schur multiplier.

## References

* Ibrahem Yakzan Hasan, Rudra Narayan Padhan, *Finite-dimensional nilpotent Lie superalgebras of
  class two and skew-supersymmetric bilinear maps*, arXiv:2303.15088 (2023) (source licensed
  under CC0 1.0).
-/

public section

namespace LieSuperalgebra

universe u

open Superalgebra
open scoped TensorProduct

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [_root_.Module R M]
    [AddCommGroup N] [_root_.Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) =
      u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-! ### Free Lie superalgebras on `ZMod 2`-graded generators -/

namespace FreeLieSuperalgebra

/-- Canonical `ZMod 2`-degree on words of `FreeMagma (X₀ ⊕ X₁)` assigning `0` to `X₀` and `1`
to `X₁`. -/
def wordDegree {X₀ X₁ : Type*} : FreeMagma (X₀ ⊕ X₁) → ZMod 2
  | FreeMagma.of (Sum.inl _) => 0
  | FreeMagma.of (Sum.inr _) => 1
  | FreeMagma.mul w₁ w₂ => wordDegree w₁ + wordDegree w₂

/-- The `ZMod 2`-grading on `FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁)`. -/
def ambientGrading (R X₀ X₁ : Type*) [CommRing R] (i : ZMod 2) :
    Submodule R (FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁)) where
  carrier := {a | ∀ w ∈ a.coeff.support, wordDegree w = i}
  zero_mem' w hw := by simp at hw
  add_mem' {a b} ha hb w hw := by
    classical
    rw [MonoidAlgebra.coeff_add] at hw
    rcases Finset.mem_union.mp (Finsupp.support_add hw) with hwa | hwb
    · exact ha w hwa
    · exact hb w hwb
  smul_mem' r {a} ha w hw := by
    rw [MonoidAlgebra.coeff_smul] at hw
    exact ha w (Finsupp.support_smul hw)

/-- Homogeneous projection onto degree `i` in `FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁)`. -/
noncomputable def ambientProj (R X₀ X₁ : Type*) [CommRing R] (i : ZMod 2) :
    FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁) →ₗ[R]
      FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁) where
  toFun a :=
    let _ := Classical.decPred (fun w : FreeMagma (X₀ ⊕ X₁) ↦ wordDegree w = i)
    MonoidAlgebra.ofCoeff (a.coeff.filter (fun w ↦ wordDegree w = i))
  map_add' a b := by
    apply MonoidAlgebra.coeff_injective
    ext w
    simp only [MonoidAlgebra.coeff_add, add_apply, Finsupp.filter_apply]
    split_ifs <;> simp
  map_smul' r a := by
    apply MonoidAlgebra.coeff_injective
    ext w
    simp only [MonoidAlgebra.coeff_smul, smul_apply, Finsupp.filter_apply, RingHom.id_apply]
    split_ifs <;> simp

/-- Every element in the image of `ambientProj R X₀ X₁ i` is homogeneous of degree `i`. -/
theorem ambientProj_mem (R X₀ X₁ : Type*) [CommRing R] (i : ZMod 2)
    (a : FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁)) :
    ambientProj R X₀ X₁ i a ∈ ambientGrading R X₀ X₁ i := by
  intro w hw
  rw [Finsupp.mem_support_iff] at hw
  simp only [ambientProj, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply] at hw
  split_ifs at hw with h
  · exact h
  · exact absurd rfl hw

private lemma ambientProj_of_mem {R X₀ X₁ : Type*} [CommRing R] {i : ZMod 2}
    {a : FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁)} (ha : a ∈ ambientGrading R X₀ X₁ i) :
    ambientProj R X₀ X₁ i a = a := by
  apply MonoidAlgebra.coeff_injective
  ext w
  simp only [ambientProj, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply]
  split_ifs with h
  · rfl
  · symm
    rw [← Finsupp.notMem_support_iff]
    exact fun hw ↦ h (ha w hw)

private lemma ambientProj_of_mem_ne {R X₀ X₁ : Type*} [CommRing R] {i j : ZMod 2}
    {a : FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁)} (ha : a ∈ ambientGrading R X₀ X₁ i)
    (hij : i ≠ j) :
    ambientProj R X₀ X₁ j a = 0 := by
  apply MonoidAlgebra.coeff_injective
  ext w
  simp only [ambientProj, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply,
    MonoidAlgebra.coeff_zero, zero_apply]
  split_ifs with h
  · rw [← Finsupp.notMem_support_iff]
    exact fun hw ↦ hij ((ha w hw).symm.trans h)
  · rfl

private lemma ambientProj_zero_add_one (R X₀ X₁ : Type*) [CommRing R]
    (a : FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁)) :
    ambientProj R X₀ X₁ 0 a + ambientProj R X₀ X₁ 1 a = a := by
  apply MonoidAlgebra.coeff_injective
  ext w
  simp only [ambientProj, LinearMap.coe_mk, AddHom.coe_mk, MonoidAlgebra.coeff_add,
    add_apply, Finsupp.filter_apply]
  rcases eq_zero_or_eq_one (wordDegree w) with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma ambient_mul_mem_grading {R X₀ X₁ : Type*} [CommRing R] {i j : ZMod 2}
    {a b : FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁)}
    (ha : a ∈ ambientGrading R X₀ X₁ i) (hb : b ∈ ambientGrading R X₀ X₁ j) :
    a * b ∈ ambientGrading R X₀ X₁ (i + j) := by
  classical
  intro w hw
  rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_mul] at hw
  obtain ⟨w₁, hw₁, hw'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  obtain ⟨w₂, hw₂, hw''⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw'
  dsimp only at hw''
  split_ifs at hw'' with hmul
  · subst hmul
    change wordDegree w₁ + wordDegree w₂ = i + j
    rw [ha w₁ hw₁, hb w₂ hw₂]
  · exact absurd rfl hw''

private lemma ambientProj_mul {R X₀ X₁ : Type*} [CommRing R] (d : ZMod 2)
    (a b : FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁)) :
    ambientProj R X₀ X₁ d (a * b) =
      ambientProj R X₀ X₁ 0 a * ambientProj R X₀ X₁ d b +
        ambientProj R X₀ X₁ 1 a * ambientProj R X₀ X₁ (d + 1) b := by
  have ha : a = ambientProj R X₀ X₁ 0 a + ambientProj R X₀ X₁ 1 a :=
    (ambientProj_zero_add_one R X₀ X₁ a).symm
  have hb : b = ambientProj R X₀ X₁ 0 b + ambientProj R X₀ X₁ 1 b :=
    (ambientProj_zero_add_one R X₀ X₁ b).symm
  conv_lhs => rw [ha, hb, add_mul, mul_add, mul_add]
  simp only [map_add]
  have h00 := ambient_mul_mem_grading (ambientProj_mem R X₀ X₁ 0 a) (ambientProj_mem R X₀ X₁ 0 b)
  have h01 := ambient_mul_mem_grading (ambientProj_mem R X₀ X₁ 0 a) (ambientProj_mem R X₀ X₁ 1 b)
  have h10 := ambient_mul_mem_grading (ambientProj_mem R X₀ X₁ 1 a) (ambientProj_mem R X₀ X₁ 0 b)
  have h11 := ambient_mul_mem_grading (ambientProj_mem R X₀ X₁ 1 a) (ambientProj_mem R X₀ X₁ 1 b)
  rcases eq_zero_or_eq_one d with rfl | rfl
  · rw [show (0 : ZMod 2) + 0 = 0 from by decide] at h00
    rw [show (0 : ZMod 2) + 1 = 1 from by decide] at h01
    rw [show (1 : ZMod 2) + 0 = 1 from by decide] at h10
    rw [show (1 : ZMod 2) + 1 = 0 from by decide] at h11
    rw [ambientProj_of_mem h00, ambientProj_of_mem_ne h01 (by decide),
      ambientProj_of_mem_ne h10 (by decide), ambientProj_of_mem h11]
    simp
  · rw [show (0 : ZMod 2) + 0 = 0 from by decide] at h00
    rw [show (0 : ZMod 2) + 1 = 1 from by decide] at h01
    rw [show (1 : ZMod 2) + 0 = 1 from by decide] at h10
    rw [show (1 : ZMod 2) + 1 = 0 from by decide] at h11
    rw [ambientProj_of_mem_ne h00 (by decide), ambientProj_of_mem h01,
      ambientProj_of_mem h10, ambientProj_of_mem_ne h11 (by decide)]
    simp [show (1 : ZMod 2) + 1 = 0 by decide]

/-- Inductive membership predicate for the two-sided ideal of
`FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁)` generated by the graded skew-symmetry and graded
Jacobi relations. -/
inductive InRelIdeal (R X₀ X₁ : Type*) [CommRing R] :
    FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁) → Prop
  | zero : InRelIdeal R X₀ X₁ 0
  | add {u v} : InRelIdeal R X₀ X₁ u → InRelIdeal R X₀ X₁ v → InRelIdeal R X₀ X₁ (u + v)
  | smul (r : R) {u} : InRelIdeal R X₀ X₁ u → InRelIdeal R X₀ X₁ (r • u)
  | mul_left (a) {u} : InRelIdeal R X₀ X₁ u → InRelIdeal R X₀ X₁ (a * u)
  | mul_right {u} (b) : InRelIdeal R X₀ X₁ u → InRelIdeal R X₀ X₁ (u * b)
  | skew {i j a b} : a ∈ ambientGrading R X₀ X₁ i → b ∈ ambientGrading R X₀ X₁ j →
      InRelIdeal R X₀ X₁ (a * b + koszulSign i j • (b * a))
  | jacobi {i j a b} (c) : a ∈ ambientGrading R X₀ X₁ i → b ∈ ambientGrading R X₀ X₁ j →
      InRelIdeal R X₀ X₁ (a * (b * c) - ((a * b) * c + koszulSign i j • (b * (a * c))))

/-- The graded two-sided ideal of Lie superalgebra relations inside
`FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁)`. -/
@[expose] def relIdeal (R X₀ X₁ : Type*) [CommRing R] :
    Submodule R (FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁)) where
  carrier := {u | InRelIdeal R X₀ X₁ u}
  zero_mem' := .zero
  add_mem' := .add
  smul_mem' := .smul

/-- Every homogeneous component of an element in `relIdeal R X₀ X₁` remains in `relIdeal`. -/
theorem ambientProj_mem_relIdeal {R X₀ X₁ : Type*} [CommRing R] (d : ZMod 2)
    {u : FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁)} (hu : u ∈ relIdeal R X₀ X₁) :
    ambientProj R X₀ X₁ d u ∈ relIdeal R X₀ X₁ := by
  change InRelIdeal R X₀ X₁ (ambientProj R X₀ X₁ d u)
  have hrel : InRelIdeal R X₀ X₁ u := hu
  clear hu
  induction hrel generalizing d with
  | zero => simp only [map_zero]; exact .zero
  | add _ _ ih₁ ih₂ => simp only [map_add]; exact .add (ih₁ d) (ih₂ d)
  | smul r _ ih => simp only [map_smul]; exact .smul r (ih d)
  | mul_left a _ ih =>
    rw [ambientProj_mul]
    exact .add (.mul_left _ (ih d)) (.mul_left _ (ih (d + 1)))
  | mul_right b _ ih =>
    rw [ambientProj_mul]
    exact .add (.mul_right _ (ih 0)) (.mul_right _ (ih 1))
  | @skew i j a b ha hb =>
    have hab : a * b ∈ ambientGrading R X₀ X₁ (i + j) := ambient_mul_mem_grading ha hb
    have hba : koszulSign i j • (b * a) ∈ ambientGrading R X₀ X₁ (i + j) := by
      rw [add_comm i j, Units.smul_def]
      exact zsmul_mem (ambient_mul_mem_grading hb ha) _
    have hsum := add_mem hab hba
    by_cases hd : i + j = d
    · rw [ambientProj_of_mem (hd ▸ hsum)]
      exact .skew ha hb
    · rw [ambientProj_of_mem_ne hsum hd]
      exact .zero
  | @jacobi i j a b c ha hb =>
    have hc : c = ambientProj R X₀ X₁ 0 c + ambientProj R X₀ X₁ 1 c :=
      (ambientProj_zero_add_one R X₀ X₁ c).symm
    let rel (z : FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁)) :=
      a * (b * z) - ((a * b) * z + koszulSign i j • (b * (a * z)))
    have hsplit : a * (b * c) - ((a * b) * c + koszulSign i j • (b * (a * c))) =
        rel (ambientProj R X₀ X₁ 0 c) + rel (ambientProj R X₀ X₁ 1 c) := by
      dsimp only [rel]
      conv_lhs => rw [hc]
      simp only [mul_add, smul_add]
      abel
    have hdeg (k : ZMod 2) :
        rel (ambientProj R X₀ X₁ k c) ∈ ambientGrading R X₀ X₁ (i + j + k) := by
      have hk := ambientProj_mem R X₀ X₁ k c
      refine sub_mem ?_ (add_mem ?_ ?_)
      · simpa only [add_assoc] using ambient_mul_mem_grading ha (ambient_mul_mem_grading hb hk)
      · exact ambient_mul_mem_grading (ambient_mul_mem_grading ha hb) hk
      · have h1 := ambient_mul_mem_grading hb (ambient_mul_mem_grading ha hk)
        have hidx : j + (i + k) = i + j + k := by abel
        rw [Units.smul_def]
        exact zsmul_mem (hidx ▸ h1) _
    rw [hsplit, map_add]
    refine .add ?_ ?_
    · by_cases hd0 : i + j + 0 = d
      · rw [ambientProj_of_mem (hd0 ▸ hdeg 0)]; exact .jacobi _ ha hb
      · rw [ambientProj_of_mem_ne (hdeg 0) hd0]; exact .zero
    · by_cases hd1 : i + j + 1 = d
      · rw [ambientProj_of_mem (hd1 ▸ hdeg 1)]; exact .jacobi _ ha hb
      · rw [ambientProj_of_mem_ne (hdeg 1) hd1]; exact .zero

end FreeLieSuperalgebra

/-- The free Lie superalgebra over `R` on even generators `X₀` and odd generators `X₁`,
defined as the quotient of `FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁)` by the graded two-sided
ideal `FreeLieSuperalgebra.relIdeal R X₀ X₁`. -/
@[expose] def FreeLieSuperalgebra (R : Type*) (X₀ : Type*) (X₁ : Type*) [CommRing R] : Type _ :=
  FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁) ⧸ FreeLieSuperalgebra.relIdeal R X₀ X₁

noncomputable instance instAddCommGroupFreeLieSuperalgebra (R X₀ X₁ : Type*) [CommRing R] :
    AddCommGroup (FreeLieSuperalgebra R X₀ X₁) :=
  inferInstanceAs (AddCommGroup
    (FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁) ⧸ FreeLieSuperalgebra.relIdeal R X₀ X₁))

noncomputable instance instModuleFreeLieSuperalgebra (R X₀ X₁ : Type*) [CommRing R] :
    _root_.Module R (FreeLieSuperalgebra R X₀ X₁) :=
  inferInstanceAs (_root_.Module R
    (FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁) ⧸ FreeLieSuperalgebra.relIdeal R X₀ X₁))

/-- The canonical `ZMod 2`-grading on `FreeLieSuperalgebra R X₀ X₁`. -/
@[expose] noncomputable def freeLieSuperGrading (R : Type*) (X₀ : Type*) (X₁ : Type*)
    [CommRing R] (i : ZMod 2) : Submodule R (FreeLieSuperalgebra R X₀ X₁) :=
  (FreeLieSuperalgebra.ambientGrading R X₀ X₁ i).map
    (FreeLieSuperalgebra.relIdeal R X₀ X₁).mkQ

/-- Definitional unfolding of `freeLieSuperGrading R X₀ X₁ i`. -/
theorem freeLieSuperGrading_def (R X₀ X₁ : Type*) [CommRing R] (i : ZMod 2) :
    freeLieSuperGrading R X₀ X₁ i =
      (FreeLieSuperalgebra.ambientGrading R X₀ X₁ i).map
        (FreeLieSuperalgebra.relIdeal R X₀ X₁).mkQ := rfl

namespace FreeLieSuperalgebra

/-- Canonical quotient map onto `FreeLieSuperalgebra R X₀ X₁`. -/
@[expose] noncomputable def mk (R X₀ X₁ : Type*) [CommRing R] :
    FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁) →ₗ[R] FreeLieSuperalgebra R X₀ X₁ :=
  (relIdeal R X₀ X₁).mkQ

private lemma mk_surjective (R X₀ X₁ : Type*) [CommRing R] :
    Function.Surjective (mk R X₀ X₁) :=
  Submodule.mkQ_surjective (relIdeal R X₀ X₁)

noncomputable instance instDecompositionFreeLieSuperGrading (R X₀ X₁ : Type*) [CommRing R] :
    DirectSum.Decomposition (freeLieSuperGrading R X₀ X₁) :=
  let projMap (i : ZMod 2) :
      FreeLieSuperalgebra R X₀ X₁ →ₗ[R] ↥(freeLieSuperGrading R X₀ X₁ i) :=
    ((relIdeal R X₀ X₁).liftQ
        ((mk R X₀ X₁).comp (ambientProj R X₀ X₁ i)) fun _ hu ↦
      (LinearMap.mem_ker).mpr
        ((Submodule.Quotient.mk_eq_zero _).mpr (ambientProj_mem_relIdeal i hu))).codRestrict
      (freeLieSuperGrading R X₀ X₁ i) fun q ↦
        Submodule.Quotient.induction_on (relIdeal R X₀ X₁) q fun a ↦
          ⟨ambientProj R X₀ X₁ i a, ambientProj_mem R X₀ X₁ i a, rfl⟩
  have projMap_mk (i : ZMod 2) (a : FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁)) :
      (projMap i (mk R X₀ X₁ a) : FreeLieSuperalgebra R X₀ X₁) =
        mk R X₀ X₁ (ambientProj R X₀ X₁ i a) := rfl
  DirectSum.Decomposition.ofLinearMap (freeLieSuperGrading R X₀ X₁)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(freeLieSuperGrading R X₀ X₁ i)) 0).comp (projMap 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(freeLieSuperGrading R X₀ X₁ i)) 1).comp (projMap 1))
    (LinearMap.ext fun q ↦ by
      rcases mk_surjective R X₀ X₁ q with ⟨a, rfl⟩
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, projMap_mk, LinearMap.id_apply]
      rw [← map_add, ambientProj_zero_add_one])
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      rcases y with ⟨_, a, ha, rfl⟩
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      change (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(freeLieSuperGrading R X₀ X₁ i)) 0)
          (projMap 0 (mk R X₀ X₁ a)) +
        (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(freeLieSuperGrading R X₀ X₁ i)) 1)
          (projMap 1 (mk R X₀ X₁ a)) =
        (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(freeLieSuperGrading R X₀ X₁ i)) i)
          ⟨mk R X₀ X₁ a, ⟨a, ha, rfl⟩⟩
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have h0 : projMap 0 (mk R X₀ X₁ a) = ⟨mk R X₀ X₁ a, ⟨a, ha, rfl⟩⟩ :=
          Subtype.ext ((projMap_mk 0 a).trans (congrArg _ (ambientProj_of_mem ha)))
        have h1 : projMap 1 (mk R X₀ X₁ a) = 0 :=
          Subtype.ext ((projMap_mk 1 a).trans
            (by rw [ambientProj_of_mem_ne ha (by decide : (0 : ZMod 2) ≠ 1), map_zero]; rfl))
        rw [h0, h1, map_zero, add_zero]
      · have h0 : projMap 0 (mk R X₀ X₁ a) = 0 :=
          Subtype.ext ((projMap_mk 0 a).trans
            (by rw [ambientProj_of_mem_ne ha (by decide : (1 : ZMod 2) ≠ 0), map_zero]; rfl))
        have h1 : projMap 1 (mk R X₀ X₁ a) = ⟨mk R X₀ X₁ a, ⟨a, ha, rfl⟩⟩ :=
          Subtype.ext ((projMap_mk 1 a).trans (congrArg _ (ambientProj_of_mem ha)))
        rw [h0, h1, map_zero, zero_add])

noncomputable instance instLieSuperalgebraFreeLieSuperGrading (R X₀ X₁ : Type*) [CommRing R] :
    LieSuperalgebra R (freeLieSuperGrading R X₀ X₁) :=
  let rightBr (a : FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁)) :
      FreeLieSuperalgebra R X₀ X₁ →ₗ[R] FreeLieSuperalgebra R X₀ X₁ :=
    (relIdeal R X₀ X₁).liftQ
      ((mk R X₀ X₁).comp (LinearMap.mulLeft R a)) fun _ hu ↦
        (LinearMap.mem_ker).mpr ((Submodule.Quotient.mk_eq_zero _).mpr (InRelIdeal.mul_left a hu))
  { bracket := (relIdeal R X₀ X₁).liftQ
      { toFun := rightBr
        map_add' := fun a₁ a₂ ↦ LinearMap.ext fun q ↦
          Submodule.Quotient.induction_on (relIdeal R X₀ X₁) q fun b ↦
            congrArg (mk R X₀ X₁) (add_mul a₁ a₂ b)
        map_smul' := fun r a ↦ LinearMap.ext fun q ↦
          Submodule.Quotient.induction_on (relIdeal R X₀ X₁) q fun b ↦
            congrArg (mk R X₀ X₁) (smul_mul_assoc r a b) }
      fun a ha ↦ (LinearMap.mem_ker).mpr (LinearMap.ext fun q ↦
        Submodule.Quotient.induction_on (relIdeal R X₀ X₁) q fun b ↦
          (Submodule.Quotient.mk_eq_zero _).mpr (InRelIdeal.mul_right b ha))
    bracket_mem_grading := by
      rintro i j _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a * b, ambient_mul_mem_grading ha hb, rfl⟩
    bracket_skew := by
      rintro i j _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      have hrel : (mk R X₀ X₁) (a * b + koszulSign i j • (b * a)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (InRelIdeal.skew ha hb)
      rw [map_add, map_units_smul] at hrel
      exact eq_neg_of_add_eq_zero_left hrel
    bracket_jacobi := by
      rintro i j _ _ qc ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      refine Submodule.Quotient.induction_on (relIdeal R X₀ X₁) qc fun c ↦ ?_
      have hrel : (mk R X₀ X₁)
          (a * (b * c) - ((a * b) * c + koszulSign i j • (b * (a * c)))) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (InRelIdeal.jacobi c ha hb)
      rw [map_sub, map_add, map_units_smul] at hrel
      exact sub_eq_zero.mp hrel }

/-- Canonical inclusion of the even generator set `X₀` into `FreeLieSuperalgebra R X₀ X₁`. -/
noncomputable def ofEven (R : Type*) {X₀ X₁ : Type*} [CommRing R] (x : X₀) :
    FreeLieSuperalgebra R X₀ X₁ :=
  mk R X₀ X₁ (FreeNonUnitalNonAssocAlgebra.of R (Sum.inl x))

/-- Canonical inclusion of the odd generator set `X₁` into `FreeLieSuperalgebra R X₀ X₁`. -/
noncomputable def ofOdd (R : Type*) {X₀ X₁ : Type*} [CommRing R] (y : X₁) :
    FreeLieSuperalgebra R X₀ X₁ :=
  mk R X₀ X₁ (FreeNonUnitalNonAssocAlgebra.of R (Sum.inr y))

/-- Every even generator `ofEven R x` lies in degree `0`. -/
theorem ofEven_mem_grading (R : Type*) {X₀ X₁ : Type*} [CommRing R] (x : X₀) :
    ofEven R (X₁ := X₁) x ∈ freeLieSuperGrading R X₀ X₁ 0 := by
  classical
  refine ⟨FreeNonUnitalNonAssocAlgebra.of R (Sum.inl x), ?_, rfl⟩
  intro w hw
  rw [Finsupp.mem_support_iff, FreeNonUnitalNonAssocAlgebra.of, Function.comp_apply,
    MonoidAlgebra.ofMagma_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hw
  split_ifs at hw with h
  · subst h; rfl
  · exact absurd rfl hw

/-- Every odd generator `ofOdd R y` lies in degree `1`. -/
theorem ofOdd_mem_grading (R : Type*) {X₀ X₁ : Type*} [CommRing R] (y : X₁) :
    ofOdd R (X₀ := X₀) y ∈ freeLieSuperGrading R X₀ X₁ 1 := by
  classical
  refine ⟨FreeNonUnitalNonAssocAlgebra.of R (Sum.inr y), ?_, rfl⟩
  intro w hw
  rw [Finsupp.mem_support_iff, FreeNonUnitalNonAssocAlgebra.of, Function.comp_apply,
    MonoidAlgebra.ofMagma_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hw
  split_ifs at hw with h
  · subst h; rfl
  · exact absurd rfl hw

/-- When `2` is invertible in `R`, every even generator satisfies `[x, x] = 0`. -/
theorem bracket_ofEven_self (R : Type*) {X₀ X₁ : Type*} [CommRing R] [Invertible (2 : R)]
    (x : X₀) :
    bracket (freeLieSuperGrading R X₀ X₁) (ofEven R x) (ofEven R x) = 0 :=
  bracket_self_eq_zero_of_mem_zero (freeLieSuperGrading R X₀ X₁) (ofEven_mem_grading R x)

private structure BracketAlgebra (R L : Type*) [CommRing R] [AddCommGroup L] [_root_.Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] where
  val : L

private instance {R L : Type*} [CommRing R] [AddCommGroup L] [_root_.Module R L]
    {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    AddCommGroup (BracketAlgebra R L ℒ) :=
  _root_.Equiv.addCommGroup
    { toFun := fun x ↦ x.val
      invFun := fun x ↦ ⟨x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private instance {R L : Type*} [CommRing R] [AddCommGroup L] [_root_.Module R L]
    {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    _root_.Module R (BracketAlgebra R L ℒ) :=
  AddEquiv.module R
    { toFun := fun x ↦ x.val
      invFun := fun x ↦ ⟨x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

private instance {R L : Type*} [CommRing R] [AddCommGroup L] [_root_.Module R L]
    {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    NonUnitalNonAssocRing (BracketAlgebra R L ℒ) where
  mul x y := ⟨bracket ℒ x.val y.val⟩
  left_distrib x y z := by
    change (⟨bracket ℒ x.val (y.val + z.val)⟩ : BracketAlgebra R L ℒ) =
      ⟨bracket ℒ x.val y.val + bracket ℒ x.val z.val⟩
    rw [map_add]
  right_distrib x y z := by
    change (⟨bracket ℒ (x.val + y.val) z.val⟩ : BracketAlgebra R L ℒ) =
      ⟨bracket ℒ x.val z.val + bracket ℒ y.val z.val⟩
    rw [map_add, LinearMap.add_apply]
  zero_mul x := by
    change (⟨bracket ℒ 0 x.val⟩ : BracketAlgebra R L ℒ) = ⟨0⟩
    simp
  mul_zero x := by
    change (⟨bracket ℒ x.val 0⟩ : BracketAlgebra R L ℒ) = ⟨0⟩
    simp

private instance {R L : Type*} [CommRing R] [AddCommGroup L] [_root_.Module R L]
    {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    IsScalarTower R (BracketAlgebra R L ℒ) (BracketAlgebra R L ℒ) where
  smul_assoc r x y := by
    change (⟨bracket ℒ (r • x.val) y.val⟩ : BracketAlgebra R L ℒ) = ⟨r • bracket ℒ x.val y.val⟩
    simp

private instance {R L : Type*} [CommRing R] [AddCommGroup L] [_root_.Module R L]
    {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    SMulCommClass R (BracketAlgebra R L ℒ) (BracketAlgebra R L ℒ) where
  smul_comm r x y := by
    change (⟨r • bracket ℒ x.val y.val⟩ : BracketAlgebra R L ℒ) = ⟨bracket ℒ x.val (r • y.val)⟩
    simp

/-- Two Lie superalgebra homomorphisms out of `FreeLieSuperalgebra R X₀ X₁` are equal iff they
agree on all even generators `ofEven R x` and all odd generators `ofOdd R y`. -/
theorem hom_ext {R X₀ X₁ L : Type*} [CommRing R] [AddCommGroup L] [_root_.Module R L]
    {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {f g : Hom _ (freeLieSuperGrading R X₀ X₁) ℒ}
    (h₀ : ∀ x : X₀, f (ofEven R x) = g (ofEven R x))
    (h₁ : ∀ y : X₁, f (ofOdd R y) = g (ofOdd R y)) : f = g := by
  apply Hom.ext
  intro q
  rcases mk_surjective R X₀ X₁ q with ⟨a, rfl⟩
  let φ₁ : FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁) →ₙₐ[R] BracketAlgebra R L ℒ :=
    { toFun := fun u ↦ ⟨f (mk R X₀ X₁ u)⟩
      map_zero' := by change (⟨f 0⟩ : BracketAlgebra R L ℒ) = ⟨0⟩; rw [map_zero]
      map_add' := fun u v ↦ by
        change (⟨f (mk R X₀ X₁ (u + v))⟩ : BracketAlgebra R L ℒ) =
          ⟨f (mk R X₀ X₁ u) + f (mk R X₀ X₁ v)⟩
        rw [map_add, map_add]
      map_smul' := fun r u ↦ by
        change (⟨f (mk R X₀ X₁ (r • u))⟩ : BracketAlgebra R L ℒ) = ⟨r • f (mk R X₀ X₁ u)⟩
        rw [map_smul, map_smul]
      map_mul' := fun u v ↦ by
        change (⟨f (mk R X₀ X₁ (u * v))⟩ : BracketAlgebra R L ℒ) =
          ⟨bracket ℒ (f (mk R X₀ X₁ u)) (f (mk R X₀ X₁ v))⟩
        exact congrArg BracketAlgebra.mk (f.map_bracket (mk R X₀ X₁ u) (mk R X₀ X₁ v)) }
  let φ₂ : FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁) →ₙₐ[R] BracketAlgebra R L ℒ :=
    { toFun := fun u ↦ ⟨g (mk R X₀ X₁ u)⟩
      map_zero' := by change (⟨g 0⟩ : BracketAlgebra R L ℒ) = ⟨0⟩; rw [map_zero]
      map_add' := fun u v ↦ by
        change (⟨g (mk R X₀ X₁ (u + v))⟩ : BracketAlgebra R L ℒ) =
          ⟨g (mk R X₀ X₁ u) + g (mk R X₀ X₁ v)⟩
        rw [map_add, map_add]
      map_smul' := fun r u ↦ by
        change (⟨g (mk R X₀ X₁ (r • u))⟩ : BracketAlgebra R L ℒ) = ⟨r • g (mk R X₀ X₁ u)⟩
        rw [map_smul, map_smul]
      map_mul' := fun u v ↦ by
        change (⟨g (mk R X₀ X₁ (u * v))⟩ : BracketAlgebra R L ℒ) =
          ⟨bracket ℒ (g (mk R X₀ X₁ u)) (g (mk R X₀ X₁ v))⟩
        exact congrArg BracketAlgebra.mk (g.map_bracket (mk R X₀ X₁ u) (mk R X₀ X₁ v)) }
  have hφ : φ₁ = φ₂ := by
    apply FreeNonUnitalNonAssocAlgebra.hom_ext
    rintro (x | y)
    · exact congrArg BracketAlgebra.mk (h₀ x)
    · exact congrArg BracketAlgebra.mk (h₁ y)
  exact congrArg BracketAlgebra.val (DFunLike.congr_fun hφ a)

/-- **Universal property of the free Lie superalgebra**: any pair of maps `f₀ : X₀ → ↥(ℒ 0)`
and `f₁ : X₁ → ↥(ℒ 1)` into the even and odd components of a Lie superalgebra `(L, ℒ)` extends
uniquely to a Lie superalgebra homomorphism `FreeLieSuperalgebra R X₀ X₁ → (L, ℒ)`. -/
noncomputable def lift {R X₀ X₁ L : Type*} [CommRing R] [AddCommGroup L] [_root_.Module R L]
    {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (f₀ : X₀ → ↥(ℒ 0)) (f₁ : X₁ → ↥(ℒ 1)) :
    Hom _ (freeLieSuperGrading R X₀ X₁) ℒ :=
  let fAlg : FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁) →ₙₐ[R] BracketAlgebra R L ℒ :=
    FreeNonUnitalNonAssocAlgebra.lift R
      (Sum.elim (fun x ↦ ⟨(f₀ x : L)⟩) (fun y ↦ ⟨(f₁ y : L)⟩))
  let fLin : FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁) →ₗ[R] L :=
    { toFun := fun u ↦ (fAlg u).val
      map_add' := fun u v ↦ congrArg BracketAlgebra.val (map_add fAlg u v)
      map_smul' := fun r u ↦ congrArg BracketAlgebra.val (map_smul fAlg r u) }
  have hword : ∀ w : FreeMagma (X₀ ⊕ X₁),
      fLin (MonoidAlgebra.ofMagma R _ w) ∈ ℒ (wordDegree w) := by
    intro w
    refine FreeMagma.recOnMul w (fun g ↦ ?_) (fun w₁ w₂ ih₁ ih₂ ↦ ?_)
    · rcases g with x | y
      · have hval : fLin (FreeNonUnitalNonAssocAlgebra.of R (Sum.inl x)) = (f₀ x : L) :=
          congrArg BracketAlgebra.val
            (FreeNonUnitalNonAssocAlgebra.lift_of_apply R _ (Sum.inl x))
        rw [FreeNonUnitalNonAssocAlgebra.of, Function.comp_apply] at hval
        rw [hval]; exact (f₀ x).property
      · have hval : fLin (FreeNonUnitalNonAssocAlgebra.of R (Sum.inr y)) = (f₁ y : L) :=
          congrArg BracketAlgebra.val
            (FreeNonUnitalNonAssocAlgebra.lift_of_apply R _ (Sum.inr y))
        rw [FreeNonUnitalNonAssocAlgebra.of, Function.comp_apply] at hval
        rw [hval]; exact (f₁ y).property
    · have hmul : MonoidAlgebra.ofMagma R _ (w₁ * w₂) =
          MonoidAlgebra.ofMagma R _ w₁ * MonoidAlgebra.ofMagma R _ w₂ :=
        map_mul (MonoidAlgebra.ofMagma R _) w₁ w₂
      rw [hmul]
      have hmap : fLin (MonoidAlgebra.ofMagma R _ w₁ * MonoidAlgebra.ofMagma R _ w₂) =
          bracket ℒ (fLin (MonoidAlgebra.ofMagma R _ w₁))
            (fLin (MonoidAlgebra.ofMagma R _ w₂)) :=
        congrArg BracketAlgebra.val (map_mul fAlg _ _)
      rw [hmap]
      exact bracket_mem_grading ih₁ ih₂
  have hgrad : ∀ {i : ZMod 2} {u : FreeNonUnitalNonAssocAlgebra R (X₀ ⊕ X₁)},
      u ∈ ambientGrading R X₀ X₁ i → fLin u ∈ ℒ i := by
    classical
    intro i u hu
    have hcoeff : u = ∑ w ∈ u.coeff.support, u.coeff w • MonoidAlgebra.ofMagma R _ w := by
      apply MonoidAlgebra.coeff_injective
      calc u.coeff = ∑ w ∈ u.coeff.support, Finsupp.single w (u.coeff w) :=
            (Finsupp.sum_single u.coeff).symm
        _ = (∑ w ∈ u.coeff.support, u.coeff w • MonoidAlgebra.ofMagma R _ w).coeff := by
            simp [MonoidAlgebra.ofMagma_apply]
    rw [hcoeff, map_sum]
    refine sum_mem fun w hw ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [← hu w hw]
    exact hword w
  have hker : relIdeal R X₀ X₁ ≤ LinearMap.ker fLin := by
    intro u hu
    rw [LinearMap.mem_ker]
    have hrel : InRelIdeal R X₀ X₁ u := hu
    clear hu
    induction hrel with
    | zero => exact map_zero fLin
    | add _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
    | smul r _ ih => rw [map_smul, ih, smul_zero]
    | @mul_left a v _ ih =>
      have hmul : fLin (a * v) = bracket ℒ (fLin a) (fLin v) :=
        congrArg BracketAlgebra.val (map_mul fAlg a v)
      rw [hmul, ih, map_zero]
    | @mul_right v b _ ih =>
      have hmul : fLin (v * b) = bracket ℒ (fLin v) (fLin b) :=
        congrArg BracketAlgebra.val (map_mul fAlg v b)
      rw [hmul, ih, map_zero, LinearMap.zero_apply]
    | @skew i j a b ha hb =>
      have hmul₁ : fLin (a * b) = bracket ℒ (fLin a) (fLin b) :=
        congrArg BracketAlgebra.val (map_mul fAlg a b)
      have hmul₂ : fLin (b * a) = bracket ℒ (fLin b) (fLin a) :=
        congrArg BracketAlgebra.val (map_mul fAlg b a)
      rw [map_add, map_units_smul, hmul₁, hmul₂, bracket_skew (hgrad ha) (hgrad hb),
        neg_add_cancel]
    | @jacobi i j a b c ha hb =>
      have hm1 : fLin (a * (b * c)) = bracket ℒ (fLin a) (bracket ℒ (fLin b) (fLin c)) := by
        calc fLin (a * (b * c)) = bracket ℒ (fLin a) (fLin (b * c)) :=
              congrArg BracketAlgebra.val (map_mul fAlg a (b * c))
          _ = bracket ℒ (fLin a) (bracket ℒ (fLin b) (fLin c)) := by
              rw [show fLin (b * c) = bracket ℒ (fLin b) (fLin c) from
                congrArg BracketAlgebra.val (map_mul fAlg b c)]
      have hm2 : fLin ((a * b) * c) = bracket ℒ (bracket ℒ (fLin a) (fLin b)) (fLin c) := by
        calc fLin ((a * b) * c) = bracket ℒ (fLin (a * b)) (fLin c) :=
              congrArg BracketAlgebra.val (map_mul fAlg (a * b) c)
          _ = bracket ℒ (bracket ℒ (fLin a) (fLin b)) (fLin c) := by
              rw [show fLin (a * b) = bracket ℒ (fLin a) (fLin b) from
                congrArg BracketAlgebra.val (map_mul fAlg a b)]
      have hm3 : fLin (b * (a * c)) = bracket ℒ (fLin b) (bracket ℒ (fLin a) (fLin c)) := by
        calc fLin (b * (a * c)) = bracket ℒ (fLin b) (fLin (a * c)) :=
              congrArg BracketAlgebra.val (map_mul fAlg b (a * c))
          _ = bracket ℒ (fLin b) (bracket ℒ (fLin a) (fLin c)) := by
              rw [show fLin (a * c) = bracket ℒ (fLin a) (fLin c) from
                congrArg BracketAlgebra.val (map_mul fAlg a c)]
      rw [map_sub, map_add, map_units_smul, hm1, hm2, hm3,
        bracket_jacobi (fLin c) (hgrad ha) (hgrad hb), sub_self]
  { toLinearMap := (relIdeal R X₀ X₁).liftQ fLin hker
    map_mem' := LieSuperalgebra.map_mem_of_add_zero <| by
      rintro i _ ⟨u, hu, rfl⟩
      rw [add_zero]
      exact hgrad hu
    map_bracket' := fun q₁ q₂ ↦
      Submodule.Quotient.induction_on (relIdeal R X₀ X₁) q₁ fun u ↦
        Submodule.Quotient.induction_on (relIdeal R X₀ X₁) q₂ fun v ↦
          congrArg BracketAlgebra.val (map_mul fAlg u v) }

/-- Evaluation of `FreeLieSuperalgebra.lift` on an even generator `ofEven R x`. -/
@[simp, grind =] theorem lift_ofEven_apply {R X₀ X₁ L : Type*} [CommRing R] [AddCommGroup L]
    [_root_.Module R L] {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℒ] (f₀ : X₀ → ↥(ℒ 0)) (f₁ : X₁ → ↥(ℒ 1)) (x : X₀) :
    lift f₀ f₁ (ofEven R x) = f₀ x :=
  congrArg BracketAlgebra.val
    (FreeNonUnitalNonAssocAlgebra.lift_of_apply R _ (Sum.inl x))

/-- Evaluation of `FreeLieSuperalgebra.lift` on an odd generator `ofOdd R y`. -/
@[simp, grind =] theorem lift_ofOdd_apply {R X₀ X₁ L : Type*} [CommRing R] [AddCommGroup L]
    [_root_.Module R L] {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℒ] (f₀ : X₀ → ↥(ℒ 0)) (f₁ : X₁ → ↥(ℒ 1)) (y : X₁) :
    lift f₀ f₁ (ofOdd R y) = f₁ y :=
  congrArg BracketAlgebra.val
    (FreeNonUnitalNonAssocAlgebra.lift_of_apply R _ (Sum.inr y))

/-- Uniqueness in the universal property of `FreeLieSuperalgebra.lift`. -/
theorem lift_unique {R X₀ X₁ L : Type*} [CommRing R] [AddCommGroup L] [_root_.Module R L]
    {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (f₀ : X₀ → ↥(ℒ 0)) (f₁ : X₁ → ↥(ℒ 1)) (g : Hom _ (freeLieSuperGrading R X₀ X₁) ℒ)
    (h₀ : ∀ x : X₀, g (ofEven R x) = f₀ x) (h₁ : ∀ y : X₁, g (ofOdd R y) = f₁ y) :
    g = lift f₀ f₁ :=
  hom_ext (fun x ↦ (h₀ x).trans (lift_ofEven_apply f₀ f₁ x).symm)
    (fun y ↦ (h₁ y).trans (lift_ofOdd_apply f₀ f₁ y).symm)

end FreeLieSuperalgebra

/-! ### Bracket ideals, free presentations, and the Schur multiplier -/

section BracketIdeal
variable {R L : Type*} [CommRing R] [AddCommGroup L] [_root_.Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- The bracket submodule `[L, I]` spanned by all superbrackets `bracket ℒ x y` with `x ∈ L` and
`y ∈ I`. -/
def bracketIdeal (I : Submodule R L) : Submodule R L :=
  Submodule.span R {z | ∃ x : L, ∃ y ∈ I, bracket ℒ x y = z}

/-- Definitional unfolding of `bracketIdeal ℒ I`. -/
theorem bracketIdeal_def (I : Submodule R L) :
    bracketIdeal ℒ I = Submodule.span R {z | ∃ x : L, ∃ y ∈ I, bracket ℒ x y = z} := by rfl

/-- Characterization of `bracketIdeal ℒ I ≤ T`. -/
@[simp, grind =] theorem bracketIdeal_le_iff {I T : Submodule R L} :
    bracketIdeal ℒ I ≤ T ↔ ∀ x : L, ∀ y ∈ I, bracket ℒ x y ∈ T := by
  rw [bracketIdeal_def, Submodule.span_le]
  exact ⟨fun h x y hy ↦ h ⟨x, y, hy, rfl⟩, fun h _ ⟨x, y, hy, hz⟩ ↦ hz ▸ h x y hy⟩

/-- Every superbracket `bracket ℒ x y` with `y ∈ I` lies in `bracketIdeal ℒ I`. -/
theorem bracket_mem_bracketIdeal {I : Submodule R L} (x : L) {y : L} (hy : y ∈ I) :
    bracket ℒ x y ∈ bracketIdeal ℒ I :=
  Submodule.subset_span ⟨x, y, hy, rfl⟩

/-- When `I` is a graded submodule, `bracket ℒ x y ∈ bracketIdeal ℒ I` for `x ∈ I` and `y : L`. -/
theorem bracket_mem_bracketIdeal_right {I : Submodule R L} (hI : IsGradedSubmodule ℒ I)
    {x : L} (hx : x ∈ I) (y : L) :
    bracket ℒ x y ∈ bracketIdeal ℒ I := by
  have hhom : ∀ {i j : ZMod 2} {a b : L}, a ∈ ℒ i → a ∈ I → b ∈ ℒ j →
      bracket ℒ a b ∈ bracketIdeal ℒ I := fun {i j a b} ha haI hb ↦ by
    rw [bracket_skew ha hb, Units.smul_def]
    exact neg_mem (zsmul_mem (bracket_mem_bracketIdeal ℒ b haI) _)
  rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
  simp only [map_add, LinearMap.add_apply]
  refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_) <;>
    exact hhom (proj_mem ℒ _ _) (hI _ _ hx) (proj_mem ℒ _ _)

/-- For a graded submodule `I`, `bracketIdeal ℒ I` is a graded submodule. -/
theorem isGradedSubmodule_bracketIdeal {I : Submodule R L} (hI : IsGradedSubmodule ℒ I) :
    IsGradedSubmodule ℒ (bracketIdeal ℒ I) := by
  intro i
  change bracketIdeal ℒ I ≤ (bracketIdeal ℒ I).comap (proj ℒ i)
  rw [bracketIdeal_le_iff]
  intro x y hy
  have hhom : ∀ {p q : ZMod 2} {a b : L}, a ∈ ℒ p → b ∈ ℒ q → b ∈ I →
      proj ℒ i (bracket ℒ a b) ∈ bracketIdeal ℒ I := fun {p q a b} ha hb hbI ↦ by
    by_cases h : p + q = i
    · rw [proj_of_mem_same ℒ (h ▸ bracket_mem_grading ha hb)]
      exact bracket_mem_bracketIdeal ℒ a hbI
    · rw [proj_of_mem_ne ℒ (bracket_mem_grading ha hb) h]; exact zero_mem _
  change proj ℒ i (bracket ℒ x y) ∈ bracketIdeal ℒ I
  rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
  simp only [map_add, LinearMap.add_apply]
  refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_) <;>
    exact hhom (proj_mem ℒ _ _) (proj_mem ℒ _ _) (hI _ _ hy)

/-- For a graded ideal `I`, `bracketIdeal ℒ I` is a graded ideal of `(L, ℒ)`. -/
theorem isGradedIdeal_bracketIdeal {I : Submodule R L} (hI : IsGradedIdeal ℒ I) :
    IsGradedIdeal ℒ (bracketIdeal ℒ I) := by
  have hle : bracketIdeal ℒ I ≤ I :=
    (bracketIdeal_le_iff ℒ).mpr fun x _ hy ↦ hI.bracket_mem_right x hy
  exact (isGradedIdeal_iff ℒ).mpr
    ⟨isGradedSubmodule_bracketIdeal ℒ hI.isGradedSubmodule,
     fun _ hx y ↦ bracket_mem_bracketIdeal_right ℒ hI.isGradedSubmodule (hle hx) y⟩

/-- For a graded ideal `I`, `bracketIdeal ℒ I ≤ derivedSubmodule ℒ ⊓ I`. -/
theorem bracketIdeal_le_derivedSubmodule_inf {I : Submodule R L} (hI : IsGradedIdeal ℒ I) :
    bracketIdeal ℒ I ≤ derivedSubmodule ℒ ⊓ I :=
  (bracketIdeal_le_iff ℒ).mpr fun x _ hy ↦
    ⟨bracket_mem_derivedSubmodule ℒ x _, hI.bracket_mem_right x hy⟩

/-- Monotonicity of `bracketIdeal` in `I`. -/
theorem bracketIdeal_mono {I J : Submodule R L} (hIJ : I ≤ J) :
    bracketIdeal ℒ I ≤ bracketIdeal ℒ J :=
  (bracketIdeal_le_iff ℒ).mpr fun x _ hy ↦ bracket_mem_bracketIdeal ℒ x (hIJ hy)

/-- When `I ≤ centerSubmodule ℒ`, `bracketIdeal ℒ I = ⊥`. -/
theorem bracketIdeal_eq_bot_of_le_center {I : Submodule R L} (hI : I ≤ centerSubmodule ℒ) :
    bracketIdeal ℒ I = ⊥ :=
  le_bot_iff.mp ((bracketIdeal_le_iff ℒ).mpr fun x y hy ↦ by
    have hhom : ∀ {i j : ZMod 2} {a b : L}, a ∈ ℒ i → b ∈ ℒ j → b ∈ centerSubmodule ℒ →
        bracket ℒ a b = 0 := fun {i j a b} ha hb hbZ ↦ by
      rw [bracket_skew ha hb, (mem_centerSubmodule_iff ℒ).mp hbZ a, smul_zero, neg_zero]
    rw [Submodule.mem_bot, ← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
    simp only [map_add, LinearMap.add_apply]
    rw [hhom (proj_mem ℒ 0 x) (proj_mem ℒ 0 y) (isGradedSubmodule_centerSubmodule ℒ 0 y (hI hy)),
      hhom (proj_mem ℒ 0 x) (proj_mem ℒ 1 y) (isGradedSubmodule_centerSubmodule ℒ 1 y (hI hy)),
      hhom (proj_mem ℒ 1 x) (proj_mem ℒ 0 y) (isGradedSubmodule_centerSubmodule ℒ 0 y (hI hy)),
      hhom (proj_mem ℒ 1 x) (proj_mem ℒ 1 y) (isGradedSubmodule_centerSubmodule ℒ 1 y (hI hy))]
    simp)

end BracketIdeal

section HomBracketIdeal
variable {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁] [_root_.Module R L₁]
  [AddCommGroup L₂] [_root_.Module R L₂]
variable {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂}
variable [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
variable [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂]

/-- A Lie superalgebra homomorphism maps `derivedSubmodule ℒ₁` into `derivedSubmodule ℒ₂`. -/
theorem Hom.map_derivedSubmodule_le (f : Hom _ ℒ₁ ℒ₂) :
    (derivedSubmodule ℒ₁).map f.toLinearMap ≤ derivedSubmodule ℒ₂ :=
  Submodule.map_le_iff_le_comap.mpr ((derivedSubmodule_le_iff ℒ₁).mpr fun x y ↦ by
    rw [Submodule.mem_comap, Hom.toLinearMap_apply, f.map_bracket]
    exact bracket_mem_derivedSubmodule ℒ₂ (f x) (f y))

/-- A surjective Lie superalgebra homomorphism maps `derivedSubmodule ℒ₁` onto
`derivedSubmodule ℒ₂`. -/
theorem Hom.map_derivedSubmodule_eq_of_surjective (f : Hom _ ℒ₁ ℒ₂) (hf : Function.Surjective f) :
    (derivedSubmodule ℒ₁).map f.toLinearMap = derivedSubmodule ℒ₂ :=
  le_antisymm f.map_derivedSubmodule_le ((derivedSubmodule_le_iff ℒ₂).mpr fun x₂ y₂ ↦ by
    rcases hf x₂ with ⟨x₁, rfl⟩
    rcases hf y₂ with ⟨y₁, rfl⟩
    exact ⟨bracket ℒ₁ x₁ y₁, bracket_mem_derivedSubmodule ℒ₁ x₁ y₁, f.map_bracket x₁ y₁⟩)

/-- A Lie superalgebra homomorphism maps `bracketIdeal ℒ₁ I` into `bracketIdeal ℒ₂ J` whenever
`I.map f.toLinearMap ≤ J`. -/
theorem Hom.map_bracketIdeal_le (f : Hom _ ℒ₁ ℒ₂) {I : Submodule R L₁} {J : Submodule R L₂}
    (hIJ : I.map f.toLinearMap ≤ J) :
    (bracketIdeal ℒ₁ I).map f.toLinearMap ≤ bracketIdeal ℒ₂ J :=
  Submodule.map_le_iff_le_comap.mpr ((bracketIdeal_le_iff ℒ₁).mpr fun x y hy ↦ by
    rw [Submodule.mem_comap, Hom.toLinearMap_apply, f.map_bracket]
    exact bracket_mem_bracketIdeal ℒ₂ (f x) (hIJ ⟨y, hy, rfl⟩))

/-- A surjective Lie superalgebra homomorphism maps `bracketIdeal ℒ₁ I` onto
`bracketIdeal ℒ₂ (I.map f.toLinearMap)`. -/
theorem Hom.map_bracketIdeal_eq_of_surjective (f : Hom _ ℒ₁ ℒ₂) (hf : Function.Surjective f)
    (I : Submodule R L₁) :
    (bracketIdeal ℒ₁ I).map f.toLinearMap = bracketIdeal ℒ₂ (I.map f.toLinearMap) :=
  le_antisymm (f.map_bracketIdeal_le le_rfl)
    ((bracketIdeal_le_iff ℒ₂).mpr fun x₂ _ ⟨y₁, hy₁, hy⟩ ↦ by
      rcases hf x₂ with ⟨x₁, rfl⟩
      refine ⟨bracket ℒ₁ x₁ y₁, bracket_mem_bracketIdeal ℒ₁ x₁ hy₁, ?_⟩
      rw [Hom.toLinearMap_apply, f.map_bracket, ← hy]
      rfl)

end HomBracketIdeal

section FreePresentationDefs

/-- A free presentation of a Lie superalgebra `(L, ℒ)` over `R`: a Lie superalgebra `(F, ℱ)`
equipped with a surjective homomorphism `π : Hom ℱ ℒ` satisfying the lifting property against all
surjective Lie superalgebra homomorphisms into `(L, ℒ)`. -/
structure FreePresentation {R L F : Type*} [CommRing R] [AddCommGroup L] [_root_.Module R L]
    [AddCommGroup F] [_root_.Module R F]
    (ℒ : ZMod 2 → Submodule R L) (ℱ : ZMod 2 → Submodule R F)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    [DirectSum.Decomposition ℱ] [LieSuperalgebra R ℱ] where
  /-- Presentation surjection onto `(L, ℒ)`. -/
  π : Hom _ ℱ ℒ
  /-- Surjectivity of `π`. -/
  surjective : Function.Surjective π
  /-- Universal lifting property against any surjective homomorphism onto `(L, ℒ)`. -/
  lifting : ∀ {E : Type*} [AddCommGroup E] [_root_.Module R E] (ℰ : ZMod 2 → Submodule R E)
    [DirectSum.Decomposition ℰ] [LieSuperalgebra R ℰ] (p : Hom _ ℰ ℒ),
    Function.Surjective p → ∃ lift : Hom _ ℱ ℰ, p.comp lift = π

/-- Canonical free presentation of `(L, ℒ)` generated by the homogeneous elements `↥(ℒ 0)` and
`↥(ℒ 1)`. -/
noncomputable def FreePresentation.canonical {R L : Type*} [CommRing R] [AddCommGroup L]
    [_root_.Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℒ] :
    FreePresentation ℒ (freeLieSuperGrading R ↥(ℒ 0) ↥(ℒ 1)) where
  π := FreeLieSuperalgebra.lift (fun x ↦ x) (fun y ↦ y)
  surjective l := by
    refine ⟨FreeLieSuperalgebra.ofEven R ⟨proj ℒ 0 l, proj_mem ℒ 0 l⟩ +
      FreeLieSuperalgebra.ofOdd R ⟨proj ℒ 1 l, proj_mem ℒ 1 l⟩, ?_⟩
    rw [map_add, FreeLieSuperalgebra.lift_ofEven_apply, FreeLieSuperalgebra.lift_ofOdd_apply,
      proj_zero_add_proj_one]
  lifting {E} _ _ ℰ _ _ p hp := by
    have h₀ : ∀ x : ↥(ℒ 0), ∃ e : E, p e = x.val := fun x ↦ hp x.val
    have h₁ : ∀ y : ↥(ℒ 1), ∃ e : E, p e = y.val := fun y ↦ hp y.val
    choose e₀ he₀ using h₀
    choose e₁ he₁ using h₁
    refine ⟨FreeLieSuperalgebra.lift
      (fun x ↦ ⟨proj ℰ 0 (e₀ x), proj_mem ℰ 0 (e₀ x)⟩)
      (fun y ↦ ⟨proj ℰ 1 (e₁ y), proj_mem ℰ 1 (e₁ y)⟩), ?_⟩
    apply FreeLieSuperalgebra.hom_ext
    · intro x
      rw [Hom.comp_apply, FreeLieSuperalgebra.lift_ofEven_apply,
        FreeLieSuperalgebra.lift_ofEven_apply, ← p.proj_map 0 (e₀ x), he₀ x,
        proj_of_mem_same ℒ x.property]
    · intro y
      rw [Hom.comp_apply, FreeLieSuperalgebra.lift_ofOdd_apply,
        FreeLieSuperalgebra.lift_ofOdd_apply, ← p.proj_map 1 (e₁ y), he₁ y,
        proj_of_mem_same ℒ y.property]

/-- Induced free presentation of `L ⧸ H` with the same free carrier `(F, ℱ)` and projection
`(mkQ ℒ hH).comp P.π`. -/
def FreePresentation.quotient {R L F : Type*} [CommRing R] [AddCommGroup L] [_root_.Module R L]
    [AddCommGroup F] [_root_.Module R F]
    {ℒ : ZMod 2 → Submodule R L} {ℱ : ZMod 2 → Submodule R F}
    [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    [DirectSum.Decomposition ℱ] [LieSuperalgebra R ℱ]
    (P : FreePresentation ℒ ℱ) {H : Submodule R L} (hH : IsGradedIdeal ℒ H) :
    let _ := decompositionQuotientGrading ℒ hH.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hH
    FreePresentation (quotientGrading ℒ H) ℱ :=
  let _ := decompositionQuotientGrading ℒ hH.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hH
  { π := (mkQ ℒ hH).comp P.π
    surjective := fun q ↦ by
      rcases mkQ_surjective ℒ hH q with ⟨l, rfl⟩
      rcases P.surjective l with ⟨x, rfl⟩
      exact ⟨x, Hom.comp_apply (mkQ ℒ hH) P.π x⟩
    lifting := fun {E} _ _ ℰ _ _ p hp ↦ by
      let _ := decompositionDirectProdGrading ℒ ℰ
      let _ := prod ℒ ℰ
      let f₁ : Hom _ (TauCeti.Graded.prod ℒ ℰ) (quotientGrading ℒ H) :=
        (mkQ ℒ hH).comp (fst ℒ ℰ)
      let f₂ : Hom _ (TauCeti.Graded.prod ℒ ℰ) (quotientGrading ℒ H) :=
        p.comp (snd ℒ ℰ)
      let Q : Submodule R (L × E) := f₁.toLinearMap.eqLocus f₂.toLinearMap
      have hQ_graded : IsGradedSubmodule (TauCeti.Graded.prod ℒ ℰ) Q := fun i x hx ↦ by
        change f₁ (proj (TauCeti.Graded.prod ℒ ℰ) i x) = f₂ (proj (TauCeti.Graded.prod ℒ ℰ) i x)
        rw [← f₁.proj_map i x, ← f₂.proj_map i x, show f₁ x = f₂ x from hx]
      have hQ_br : ∀ x ∈ Q, ∀ y ∈ Q, (prod ℒ ℰ).bracket x y ∈ Q := fun x hx y hy ↦ by
        change f₁ ((prod ℒ ℰ).bracket x y) = f₂ ((prod ℒ ℰ).bracket x y)
        rw [f₁.map_bracket, f₂.map_bracket, show f₁ x = f₂ x from hx, show f₁ y = f₂ y from hy]
      let _ := decompositionSubGrading (TauCeti.Graded.prod ℒ ℰ) hQ_graded
      let _ := subalgebra (TauCeti.Graded.prod ℒ ℰ) hQ_graded hQ_br
      let fstQ : Hom _ (subGrading (TauCeti.Graded.prod ℒ ℰ) Q) ℒ :=
        { toLinearMap := (fst ℒ ℰ).toLinearMap.comp Q.subtype
          map_mem' := fun _ _ hx ↦ by
            change fst ℒ ℰ _ ∈ _; rw [fst_apply]; exact (TauCeti.Graded.mem_prod.mp hx).1
          map_bracket' := fun x y ↦ by
            change fst ℒ ℰ (bracket (TauCeti.Graded.prod ℒ ℰ) x.val y.val) =
              bracket ℒ (fst ℒ ℰ x.val) (fst ℒ ℰ y.val)
            exact (fst ℒ ℰ).map_bracket x.val y.val }
      let sndQ : Hom _ (subGrading (TauCeti.Graded.prod ℒ ℰ) Q) ℰ :=
        { toLinearMap := (snd ℒ ℰ).toLinearMap.comp Q.subtype
          map_mem' := fun _ _ hx ↦ by
            change snd ℒ ℰ _ ∈ _; rw [snd_apply]; exact (TauCeti.Graded.mem_prod.mp hx).2
          map_bracket' := fun x y ↦ by
            change snd ℒ ℰ (bracket (TauCeti.Graded.prod ℒ ℰ) x.val y.val) =
              bracket ℰ (snd ℒ ℰ x.val) (snd ℒ ℰ y.val)
            exact (snd ℒ ℰ).map_bracket x.val y.val }
      have hfstQ_surj : Function.Surjective fstQ := fun l ↦ by
        rcases hp (mkQ ℒ hH l) with ⟨e, he⟩
        refine ⟨⟨(l, e), LinearMap.mem_eqLocus.mpr ?_⟩, fst_apply ℒ ℰ (l, e)⟩
        simp only [f₁, f₂, Hom.toLinearMap_apply, Hom.comp_apply, fst_apply, snd_apply, he]
      rcases P.lifting (subGrading (TauCeti.Graded.prod ℒ ℰ) Q) fstQ hfstQ_surj with ⟨φ, hφ⟩
      refine ⟨sndQ.comp φ, Hom.ext fun x ↦ ?_⟩
      have hmem : (φ x).val.1 = P.π x := by
        have h1 := congrArg (fun g : Hom _ ℱ ℒ ↦ g x) hφ
        rw [Hom.comp_apply] at h1
        exact (fst_apply ℒ ℰ (φ x).val).symm.trans h1
      have heq : mkQ ℒ hH (φ x).val.1 = p (φ x).val.2 := by
        have h2 : f₁ (φ x).val = f₂ (φ x).val := (φ x).property
        simpa only [f₁, f₂, Hom.comp_apply, fst_apply, snd_apply] using h2
      rw [Hom.comp_apply p (sndQ.comp φ) x, Hom.comp_apply sndQ φ x,
        Hom.comp_apply (mkQ ℒ hH) P.π x, ← hmem, heq]
      exact congrArg p (snd_apply ℒ ℰ (φ x).val) }

/-- Evaluation of `(P.quotient hH).π` on `x : F`. -/
@[simp] theorem FreePresentation.quotient_π_apply {R L F : Type*} [CommRing R] [AddCommGroup L]
    [_root_.Module R L] [AddCommGroup F] [_root_.Module R F]
    {ℒ : ZMod 2 → Submodule R L} {ℱ : ZMod 2 → Submodule R F}
    [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    [DirectSum.Decomposition ℱ] [LieSuperalgebra R ℱ]
    (P : FreePresentation ℒ ℱ) {H : Submodule R L} (hH : IsGradedIdeal ℒ H) (x : F) :
    let _ := decompositionQuotientGrading ℒ hH.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hH
    (P.quotient hH).π x = mkQ ℒ hH (P.π x) := by
  intro _ _
  exact Hom.comp_apply (mkQ ℒ hH) P.π x

/-- The **Schur multiplier** `M(L) = ([F, F] ∩ R) ⧸ [F, R]` associated to a free presentation
`P : FreePresentation ℒ ℱ` of `(L, ℒ)`. -/
@[expose] def schurMultiplier {R L F : Type*} [CommRing R] [AddCommGroup L] [_root_.Module R L]
    [AddCommGroup F] [_root_.Module R F]
    {ℒ : ZMod 2 → Submodule R L} {ℱ : ZMod 2 → Submodule R F}
    [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    [DirectSum.Decomposition ℱ] [LieSuperalgebra R ℱ]
    (P : FreePresentation ℒ ℱ) : Type _ :=
  ↥(derivedSubmodule ℱ ⊓ P.π.kerSubmodule) ⧸
    (bracketIdeal ℱ P.π.kerSubmodule).comap (derivedSubmodule ℱ ⊓ P.π.kerSubmodule).subtype

section SchurMultiplierAPI
variable {R L F F₁ F₂ F₃ : Type*} [CommRing R] [AddCommGroup L] [_root_.Module R L]
  [AddCommGroup F] [_root_.Module R F] [AddCommGroup F₁] [_root_.Module R F₁]
  [AddCommGroup F₂] [_root_.Module R F₂] [AddCommGroup F₃] [_root_.Module R F₃]
  {ℒ : ZMod 2 → Submodule R L} {ℱ : ZMod 2 → Submodule R F}
  {ℱ₁ : ZMod 2 → Submodule R F₁} {ℱ₂ : ZMod 2 → Submodule R F₂} {ℱ₃ : ZMod 2 → Submodule R F₃}
  [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
  [DirectSum.Decomposition ℱ] [LieSuperalgebra R ℱ]
  [DirectSum.Decomposition ℱ₁] [LieSuperalgebra R ℱ₁]
  [DirectSum.Decomposition ℱ₂] [LieSuperalgebra R ℱ₂]
  [DirectSum.Decomposition ℱ₃] [LieSuperalgebra R ℱ₃]

instance schurMultiplier.instAddCommGroup (P : FreePresentation ℒ ℱ) :
    AddCommGroup (schurMultiplier P) :=
  inferInstanceAs (AddCommGroup (↥(derivedSubmodule ℱ ⊓ P.π.kerSubmodule) ⧸
    (bracketIdeal ℱ P.π.kerSubmodule).comap (derivedSubmodule ℱ ⊓ P.π.kerSubmodule).subtype))

instance schurMultiplier.instModule (P : FreePresentation ℒ ℱ) :
    _root_.Module R (schurMultiplier P) :=
  inferInstanceAs (_root_.Module R (↥(derivedSubmodule ℱ ⊓ P.π.kerSubmodule) ⧸
    (bracketIdeal ℱ P.π.kerSubmodule).comap (derivedSubmodule ℱ ⊓ P.π.kerSubmodule).subtype))

/-- Canonical quotient projection from `derivedSubmodule ℱ ⊓ P.π.kerSubmodule` onto
`schurMultiplier P`. -/
def schurMultiplier.mk (P : FreePresentation ℒ ℱ)
    (x : ↥(derivedSubmodule ℱ ⊓ P.π.kerSubmodule)) : schurMultiplier P :=
  Submodule.Quotient.mk x

/-- Definitional unfolding of `schurMultiplier.mk P`. -/
theorem schurMultiplier.mk_def (P : FreePresentation ℒ ℱ)
    (x : ↥(derivedSubmodule ℱ ⊓ P.π.kerSubmodule)) :
    schurMultiplier.mk P x = Submodule.Quotient.mk x := by
  rfl

/-- Surjectivity of `schurMultiplier.mk P`. -/
theorem schurMultiplier.mk_surjective (P : FreePresentation ℒ ℱ) :
    Function.Surjective (schurMultiplier.mk P) :=
  Submodule.mkQ_surjective _

/-- Equality criterion in `schurMultiplier P`. -/
theorem schurMultiplier.mk_eq_iff (P : FreePresentation ℒ ℱ)
    (x y : ↥(derivedSubmodule ℱ ⊓ P.π.kerSubmodule)) :
    schurMultiplier.mk P x = schurMultiplier.mk P y ↔
      x.val - y.val ∈ bracketIdeal ℱ P.π.kerSubmodule :=
  Submodule.Quotient.eq _

/-- Zero criterion in `schurMultiplier P`. -/
@[simp] theorem schurMultiplier.mk_eq_zero_iff (P : FreePresentation ℒ ℱ)
    (x : ↥(derivedSubmodule ℱ ⊓ P.π.kerSubmodule)) :
    schurMultiplier.mk P x = 0 ↔ x.val ∈ bracketIdeal ℱ P.π.kerSubmodule :=
  Submodule.Quotient.mk_eq_zero _

/-- Zero preservation of `schurMultiplier.mk P`. -/
theorem schurMultiplier.mk_zero (P : FreePresentation ℒ ℱ) :
    schurMultiplier.mk P 0 = 0 :=
  Submodule.Quotient.mk_zero _

/-- Additivity of `schurMultiplier.mk P`. -/
theorem schurMultiplier.mk_add (P : FreePresentation ℒ ℱ)
    (x y : ↥(derivedSubmodule ℱ ⊓ P.π.kerSubmodule)) :
    schurMultiplier.mk P (x + y) = schurMultiplier.mk P x + schurMultiplier.mk P y :=
  Submodule.Quotient.mk_add _

/-- Subtraction preservation of `schurMultiplier.mk P`. -/
theorem schurMultiplier.mk_sub (P : FreePresentation ℒ ℱ)
    (x y : ↥(derivedSubmodule ℱ ⊓ P.π.kerSubmodule)) :
    schurMultiplier.mk P (x - y) = schurMultiplier.mk P x - schurMultiplier.mk P y :=
  Submodule.Quotient.mk_sub _

/-- Scalar multiplication preservation of `schurMultiplier.mk P`. -/
theorem schurMultiplier.mk_smul (P : FreePresentation ℒ ℱ) (r : R)
    (x : ↥(derivedSubmodule ℱ ⊓ P.π.kerSubmodule)) :
    schurMultiplier.mk P (r • x) = r • schurMultiplier.mk P x :=
  Submodule.Quotient.mk_smul _ r x

private lemma schurMultiplierMap_mem (P₁ : FreePresentation ℒ ℱ₁) (P₂ : FreePresentation ℒ ℱ₂)
    (φ : Hom _ ℱ₁ ℱ₂) (hφ : P₂.π.comp φ = P₁.π)
    (x : ↥(derivedSubmodule ℱ₁ ⊓ P₁.π.kerSubmodule)) :
    φ x.val ∈ derivedSubmodule ℱ₂ ⊓ P₂.π.kerSubmodule :=
  ⟨φ.map_derivedSubmodule_le ⟨x.val, x.property.1, rfl⟩,
   P₂.π.mem_kerSubmodule_iff.mpr ((Hom.comp_apply P₂.π φ x.val).symm.trans
     ((congrArg (fun g : Hom _ ℱ₁ ℒ ↦ g x.val) hφ).trans
       (P₁.π.mem_kerSubmodule_iff.mp x.property.2)))⟩

private def schurMultiplierMap (P₁ : FreePresentation ℒ ℱ₁) (P₂ : FreePresentation ℒ ℱ₂)
    (φ : Hom _ ℱ₁ ℱ₂) (hφ : P₂.π.comp φ = P₁.π) :
    schurMultiplier P₁ →ₗ[R] schurMultiplier P₂ :=
  Submodule.mapQ
    ((bracketIdeal ℱ₁ P₁.π.kerSubmodule).comap (derivedSubmodule ℱ₁ ⊓ P₁.π.kerSubmodule).subtype)
    ((bracketIdeal ℱ₂ P₂.π.kerSubmodule).comap (derivedSubmodule ℱ₂ ⊓ P₂.π.kerSubmodule).subtype)
    ((φ.toLinearMap.comp (derivedSubmodule ℱ₁ ⊓ P₁.π.kerSubmodule).subtype).codRestrict
      (derivedSubmodule ℱ₂ ⊓ P₂.π.kerSubmodule) (schurMultiplierMap_mem P₁ P₂ φ hφ))
    (fun x hx ↦ by
      change φ x.val ∈ bracketIdeal ℱ₂ P₂.π.kerSubmodule
      refine φ.map_bracketIdeal_le ?_ ⟨x.val, hx, rfl⟩
      rintro _ ⟨r, hr, rfl⟩
      exact P₂.π.mem_kerSubmodule_iff.mpr ((Hom.comp_apply P₂.π φ r).symm.trans
        ((congrArg (fun g : Hom _ ℱ₁ ℒ ↦ g r) hφ).trans (P₁.π.mem_kerSubmodule_iff.mp hr))))

private lemma schurMultiplierMap_mk (P₁ : FreePresentation ℒ ℱ₁) (P₂ : FreePresentation ℒ ℱ₂)
    (φ : Hom _ ℱ₁ ℱ₂) (hφ : P₂.π.comp φ = P₁.π)
    (x : ↥(derivedSubmodule ℱ₁ ⊓ P₁.π.kerSubmodule)) :
    schurMultiplierMap P₁ P₂ φ hφ (schurMultiplier.mk P₁ x) =
      schurMultiplier.mk P₂ ⟨φ x.val, schurMultiplierMap_mem P₁ P₂ φ hφ x⟩ := rfl

private lemma schurMultiplierMap_eq_of_comp_eq (P₁ : FreePresentation ℒ ℱ₁)
    (P₂ : FreePresentation ℒ ℱ₂) (φ ψ : Hom _ ℱ₁ ℱ₂)
    (hφ : P₂.π.comp φ = P₁.π) (hψ : P₂.π.comp ψ = P₁.π) :
    schurMultiplierMap P₁ P₂ φ hφ = schurMultiplierMap P₁ P₂ ψ hψ := by
  apply LinearMap.ext
  intro q
  rcases schurMultiplier.mk_surjective P₁ q with ⟨x, rfl⟩
  rw [schurMultiplierMap_mk, schurMultiplierMap_mk]
  refine (schurMultiplier.mk_eq_iff P₂ _ _).mpr ?_
  change φ x.val - ψ x.val ∈ bracketIdeal ℱ₂ P₂.π.kerSubmodule
  have hdiff : ∀ y : F₁, φ y - ψ y ∈ P₂.π.kerSubmodule := fun y ↦ by
    rw [Hom.mem_kerSubmodule_iff, map_sub, ← Hom.comp_apply, hφ, ← Hom.comp_apply, hψ, sub_self]
  have hder : ∀ z ∈ derivedSubmodule ℱ₁, φ z - ψ z ∈ bracketIdeal ℱ₂ P₂.π.kerSubmodule := by
    intro z hz
    rw [derivedSubmodule_def] at hz
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
      rw [map_add, map_add, add_sub_add_comm]; exact add_mem ha hb)
      (fun r a _ ha ↦ by rw [map_smul, map_smul, ← smul_sub]; exact Submodule.smul_mem _ r ha) hz
    rintro _ ⟨a, b, rfl⟩
    rw [φ.map_bracket, ψ.map_bracket]
    have hsplit : bracket ℱ₂ (φ a) (φ b) - bracket ℱ₂ (ψ a) (ψ b) =
        bracket ℱ₂ (φ a - ψ a) (φ b) + bracket ℱ₂ (ψ a) (φ b - ψ b) := by
      rw [map_sub, LinearMap.sub_apply, map_sub]; abel
    rw [hsplit]
    exact add_mem
      (bracket_mem_bracketIdeal_right ℱ₂ P₂.π.isGradedIdeal_kerSubmodule.isGradedSubmodule
        (hdiff a) (φ b))
      (bracket_mem_bracketIdeal ℱ₂ (ψ a) (hdiff b))
  exact hder x.val x.property.1

private lemma schurMultiplierMap_id (P : FreePresentation ℒ ℱ) :
    schurMultiplierMap P P (Hom.id _ ℱ) (Hom.comp_id P.π) = LinearMap.id := by
  ext q
  rcases schurMultiplier.mk_surjective P q with ⟨x, rfl⟩
  rw [schurMultiplierMap_mk, LinearMap.id_apply]
  exact congrArg (schurMultiplier.mk P) (Subtype.ext (Hom.id_apply x.val))

private lemma schurMultiplierMap_comp (P₁ : FreePresentation ℒ ℱ₁) (P₂ : FreePresentation ℒ ℱ₂)
    (P₃ : FreePresentation ℒ ℱ₃) (φ : Hom _ ℱ₁ ℱ₂) (ψ : Hom _ ℱ₂ ℱ₃)
    (hφ : P₂.π.comp φ = P₁.π) (hψ : P₃.π.comp ψ = P₂.π) :
    (schurMultiplierMap P₂ P₃ ψ hψ).comp (schurMultiplierMap P₁ P₂ φ hφ) =
      schurMultiplierMap P₁ P₃ (ψ.comp φ) (by rw [← Hom.comp_assoc, hψ, hφ]) := by
  ext q
  rcases schurMultiplier.mk_surjective P₁ q with ⟨x, rfl⟩
  rw [LinearMap.comp_apply, schurMultiplierMap_mk, schurMultiplierMap_mk, schurMultiplierMap_mk]
  exact congrArg (schurMultiplier.mk P₃) (Subtype.ext (Hom.comp_apply ψ φ x.val).symm)

/-- **Hopf's Formula / Presentation Invariance**: the Schur multiplier `schurMultiplier P` is
canonically isomorphic across any two free presentations `P₁` and `P₂` of `(L, ℒ)`. -/
noncomputable def schurMultiplierIso (P₁ : FreePresentation ℒ ℱ₁) (P₂ : FreePresentation ℒ ℱ₂) :
    schurMultiplier P₁ ≃ₗ[R] schurMultiplier P₂ :=
  let φ := Classical.choose (P₁.lifting ℱ₂ P₂.π P₂.surjective)
  have hφ : P₂.π.comp φ = P₁.π := Classical.choose_spec (P₁.lifting ℱ₂ P₂.π P₂.surjective)
  let ψ := Classical.choose (P₂.lifting ℱ₁ P₁.π P₁.surjective)
  have hψ : P₁.π.comp ψ = P₂.π := Classical.choose_spec (P₂.lifting ℱ₁ P₁.π P₁.surjective)
  LinearEquiv.ofLinearMap (schurMultiplierMap P₁ P₂ φ hφ) (schurMultiplierMap P₂ P₁ ψ hψ)
    (by
      rw [schurMultiplierMap_comp,
        schurMultiplierMap_eq_of_comp_eq P₂ P₂ (φ.comp ψ) (Hom.id _ ℱ₂) _ (Hom.comp_id P₂.π),
        schurMultiplierMap_id])
    (by
      rw [schurMultiplierMap_comp,
        schurMultiplierMap_eq_of_comp_eq P₁ P₁ (ψ.comp φ) (Hom.id _ ℱ₁) _ (Hom.comp_id P₁.π),
        schurMultiplierMap_id])

/-- Evaluation of `schurMultiplierIso P₁ P₂` on `schurMultiplier.mk P₁ x` using the chosen lift
`φ = Classical.choose (P₁.lifting ℱ₂ P₂.π P₂.surjective)`. -/
theorem schurMultiplierIso_mk (P₁ : FreePresentation ℒ ℱ₁) (P₂ : FreePresentation ℒ ℱ₂)
    (x : ↥(derivedSubmodule ℱ₁ ⊓ P₁.π.kerSubmodule)) :
    let φ := Classical.choose (P₁.lifting ℱ₂ P₂.π P₂.surjective)
    let hφ : P₂.π.comp φ = P₁.π := Classical.choose_spec (P₁.lifting ℱ₂ P₂.π P₂.surjective)
    schurMultiplierIso P₁ P₂ (schurMultiplier.mk P₁ x) =
      schurMultiplier.mk P₂ ⟨φ x.val,
        ⟨φ.map_derivedSubmodule_le ⟨x.val, x.property.1, rfl⟩,
         P₂.π.mem_kerSubmodule_iff.mpr ((Hom.comp_apply P₂.π φ x.val).symm.trans
           ((congrArg (fun g : Hom _ ℱ₁ ℒ ↦ g x.val) hφ).trans
             (P₁.π.mem_kerSubmodule_iff.mp x.property.2)))⟩⟩ := by
  rfl

end SchurMultiplierAPI
end FreePresentationDefs

end LieSuperalgebra


