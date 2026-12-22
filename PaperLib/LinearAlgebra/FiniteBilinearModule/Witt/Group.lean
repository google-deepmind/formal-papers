module

public import PaperLib.LinearAlgebra.FiniteBilinearModule.Witt.Equivalence

import PaperLib.LinearAlgebra.FiniteBilinearModule.Adjoint
import PaperLib.LinearAlgebra.FiniteBilinearModule.Hyperbolic
import TauCeti.LinearAlgebra.FiniteBilinearModule.Decomposition
import TauCeti.LinearAlgebra.FiniteBilinearModule.Dyadic.GaussSum
import TauCeti.LinearAlgebra.FiniteBilinearModule.Dyadic.Relations
import TauCeti.LinearAlgebra.FiniteBilinearModule.OddCyclic.Metabolic
import TauCeti.LinearAlgebra.FiniteBilinearModule.OddCyclic.Relations

/-!
# The Witt group of finite quadratic modules, exponent `8`, and the Gauss-sign homomorphism

Transporting arbitrary nondegenerate finite quadratic modules to `Type 0` via `smallModel`, we
construct the abelian Witt group `WittGroup` as the quotient of
`{ A : FiniteQuadraticModule.{0} // A.IsNondegenerate }` by `WittEquiv` (`wittSetoid`), prove that
orthogonal sums, form negation, orthogonal quotients, anisotropic cores, and finite indexed sums
descend cleanly to `WittGroup`, establish that `WittGroup` has exponent `8` (and exponent `4` on
odd-order modules), descend `gaussSign` to a surjective homomorphism
`gaussSignHom : WittGroup →+ ZMod 8` attaining `1` on the order-`8` class of `q_1^{(2)}(2)`, and
show that Nikulin's anisotropic module `q_2^{(5)}(5)` defines an element of exact order `2` in
`ker gaussSignHom`.

## Main declarations

* `wittSetoid`, `wittSetoid_rel_iff`, `WittGroup`, `instZeroWittGroup`, `instNegWittGroup`,
  `instAddWittGroup`, `instAddCommGroupWittGroup`, `wittClass`, `wittClass_def`,
  `wittClass_eq_iff`, `wittClass_zero`, `wittClass_eq_zero_iff`, `Isometry.wittClass_eq`,
  `wittClass_prod`, `wittClass_neg`, `wittClass_orthogonalQuotient`, `wittClass_anisotropicCore`,
  `wittClass_pi`, `exists_wittClass_eq`, `exists_anisotropic_wittClass_eq`,
  `WittGroup.induction_on`: the abelian Witt group and its quotient calculus.
* `wittClass_dyadicU`, `two_nsmul_wittClass_dyadicV`, `four_nsmul_wittClass_oddCyclic`,
  `eight_nsmul_wittClass_dyadicCyclic`, `eight_nsmul_eq_zero`, `eight_zsmul_eq_zero`,
  `four_nsmul_wittClass_eq_zero_of_odd`: exponent `8` of `WittGroup` and exponent `4` on odd-order
  modules.
* `gaussSignHom`, `gaussSignHom_def`, `gaussSignHom_wittClass`, `gaussSign_dyadicCyclic_one_one`,
  `gaussSignHom_surjective`, `addOrderOf_wittClass_dyadicCyclic_one_one`, `instNontrivialWittGroup`,
  `isNondegenerate_oddCyclic_five_two`, `isAnisotropic_oddCyclic_five_two`,
  `gaussSign_oddCyclic_five_two`, `oddCyclicFiveTwoNegIsometry`,
  `gaussSignHom_wittClass_oddCyclic_five_two`, `wittClass_oddCyclic_five_two_ne_zero`,
  `addOrderOf_wittClass_oddCyclic_five_two`, `ker_gaussSignHom_ne_bot`: surjective modulo-`8`
  Gauss-sign homomorphism and sharp order-`8` and order-`2` kernel witnesses.

## References

* Shaul Zemel, *Integral Bases and Invariant Vectors for Weil Representations*, arXiv:2106.03247
  (2021) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace TauCeti.FiniteQuadraticModule

/-! ## The Witt group `WittGroup`, exponent `8`, and surjective `gaussSignHom` -/

section WittGroup

/-- The Witt equivalence setoid on `{ A : FiniteQuadraticModule.{0} // A.IsNondegenerate }`. -/
@[expose] def wittSetoid : Setoid { A : FiniteQuadraticModule.{0} // A.IsNondegenerate } where
  r X Y := WittEquiv X.val Y.val
  iseqv :=
    { refl := fun X ↦ X.property.wittEquiv_refl
      symm := fun h ↦ wittEquiv_symm h
      trans := fun {X Y Z} hXY hYZ ↦ X.property.wittEquiv_trans Y.property Z.property hXY hYZ }

/-- Equivalence relation of `wittSetoid` unfolded to `WittEquiv`. -/
@[simp]
theorem wittSetoid_rel_iff (X Y : { A : FiniteQuadraticModule.{0} // A.IsNondegenerate }) :
    wittSetoid X Y ↔ WittEquiv X.val Y.val := Iff.rfl

/-- **The Witt group** of nondegenerate finite quadratic modules, defined as the quotient of
`{ A : FiniteQuadraticModule.{0} // A.IsNondegenerate }` by `WittEquiv`. -/
@[expose] def WittGroup : Type 1 :=
  Quotient wittSetoid

/-- Zero element `[zero]` of `WittGroup`. -/
instance instZeroWittGroup : Zero WittGroup where
  zero := Quotient.mk wittSetoid ⟨zero, isNondegenerate_zero⟩

/-- Negation `-[A] := [A.neg]` on `WittGroup`. -/
noncomputable instance instNegWittGroup : Neg WittGroup where
  neg := Quotient.lift
    (fun X : { A : FiniteQuadraticModule.{0} // A.IsNondegenerate } ↦
      Quotient.mk wittSetoid ⟨X.val.neg, X.val.isNondegenerate_neg.mpr X.property⟩)
    fun X Y (h : WittEquiv X.val Y.val) ↦ Quotient.sound ((wittEquiv_neg_iff X.val Y.val).mpr h)

/-- Addition `[A] + [B] := [A.prod B]` on `WittGroup`. -/
noncomputable instance instAddWittGroup : Add WittGroup where
  add := Quotient.lift₂
    (fun (X Y : { A : FiniteQuadraticModule.{0} // A.IsNondegenerate }) ↦
      Quotient.mk wittSetoid
        ⟨X.val.prod Y.val, (X.val.isNondegenerate_prod Y.val).mpr ⟨X.property, Y.property⟩⟩)
    fun _ _ _ _ (hX : WittEquiv _ _) (hY : WittEquiv _ _) ↦ Quotient.sound (hX.prod hY)

/-- Abelian group structure on `WittGroup` induced by orthogonal sums and form negation. -/
noncomputable instance instAddCommGroupWittGroup : AddCommGroup WittGroup where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := Quotient.inductionOn₃ x y z fun X Y Z ↦
    Quotient.sound (X.property.wittEquiv_prod_assoc Y.property Z.property)
  zero_add x := Quotient.inductionOn x fun X ↦ Quotient.sound <|
    Isometry.wittEquiv (prodSubsingletonLeftIsometry zero X.val)
      ((zero.isNondegenerate_prod X.val).mpr ⟨isNondegenerate_zero, X.property⟩)
  add_zero x := Quotient.inductionOn x fun X ↦ Quotient.sound <|
    Isometry.wittEquiv (prodSubsingletonRightIsometry X.val zero)
      ((X.val.isNondegenerate_prod zero).mpr ⟨X.property, isNondegenerate_zero⟩)
  neg_add_cancel x := Quotient.inductionOn x fun X ↦ Quotient.sound <| by
    change WittEquiv (X.val.neg.prod X.val) zero
    rw [wittEquiv_zero_iff]
    have hmet : (X.val.neg.prod X.val.neg.neg).IsMetabolic :=
      (X.val.isNondegenerate_neg.mpr X.property).isMetabolic_prod_neg
    rwa [neg_neg] at hmet
  add_comm x y := Quotient.inductionOn₂ x y fun X Y ↦ Quotient.sound <|
    Isometry.wittEquiv (QuadraticMap.IsometryEquiv.prodComm X.val.quadratic Y.val.quadratic)
      ((X.val.isNondegenerate_prod Y.val).mpr ⟨X.property, Y.property⟩)

/-- The Witt class `[A] ∈ WittGroup` of a nondegenerate finite quadratic module `A`. -/
@[expose] noncomputable def wittClass (A : FiniteQuadraticModule.{u}) (hA : A.IsNondegenerate) :
    WittGroup :=
  Quotient.mk wittSetoid ⟨A.smallModel, hA.smallModel⟩

/-- Explicit quotient-projection formula for `wittClass`. -/
theorem wittClass_def (A : FiniteQuadraticModule.{u}) (hA : A.IsNondegenerate) :
    A.wittClass hA = Quotient.mk wittSetoid ⟨A.smallModel, hA.smallModel⟩ := rfl

private theorem mk_wittSetoid_eq_wittClass
    (X : { A : FiniteQuadraticModule.{0} // A.IsNondegenerate }) :
    Quotient.mk wittSetoid X = X.val.wittClass X.property :=
  Quotient.sound (Isometry.wittEquiv X.val.smallModelIsometry.symm X.property)

/-- Two nondegenerate modules have equal Witt classes if and only if they are Witt equivalent. -/
@[simp]
theorem wittClass_eq_iff {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}
    (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) :
    A.wittClass hA = B.wittClass hB ↔ WittEquiv A B :=
  Quotient.eq.trans (Isometry.wittEquiv_iff A.smallModelIsometry B.smallModelIsometry)

/-- The Witt class of the canonical trivial module `zero` is `0` in `WittGroup`. -/
@[simp]
theorem wittClass_zero : zero.wittClass isNondegenerate_zero = 0 :=
  (mk_wittSetoid_eq_wittClass ⟨zero, isNondegenerate_zero⟩).symm

/-- A nondegenerate finite quadratic module has zero Witt class if and only if it is metabolic. -/
@[simp]
theorem wittClass_eq_zero_iff {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) :
    A.wittClass hA = 0 ↔ A.IsMetabolic := by
  rw [← wittClass_zero, wittClass_eq_iff, wittEquiv_zero_iff]

/-- Isometric nondegenerate finite quadratic modules have equal Witt classes. -/
theorem Isometry.wittClass_eq {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}
    (e : Isometry A B) (hA : A.IsNondegenerate) :
    A.wittClass hA = B.wittClass (e.isNondegenerate hA) :=
  (wittClass_eq_iff hA (e.isNondegenerate hA)).mpr (Isometry.wittEquiv e hA)

/-- Orthogonal direct sums correspond to addition in `WittGroup`. -/
@[simp]
theorem wittClass_prod {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}
    (hAB : (A.prod B).IsNondegenerate) :
    (A.prod B).wittClass hAB =
      A.wittClass ((A.isNondegenerate_prod B).mp hAB).1 +
        B.wittClass ((A.isNondegenerate_prod B).mp hAB).2 :=
  Quotient.sound <| Isometry.wittEquiv
    ((A.prod B).smallModelIsometry.trans (A.smallModelIsometry.prod B.smallModelIsometry).symm)
    hAB.smallModel

private def negCongrIsometry {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}
    (e : Isometry A B) : Isometry A.neg B.neg where
  toLinearEquiv := e.toLinearEquiv
  map_app' x := congrArg Neg.neg (e.map_app x)

/-- Form negation corresponds to negation in `WittGroup`. -/
@[simp]
theorem wittClass_neg {A : FiniteQuadraticModule.{u}} (hA : A.neg.IsNondegenerate) :
    A.neg.wittClass hA = -A.wittClass (A.isNondegenerate_neg.mp hA) :=
  Quotient.sound <| Isometry.wittEquiv
    (A.neg.smallModelIsometry.trans (negCongrIsometry A.smallModelIsometry).symm) hA.smallModel

/-- Passing to an orthogonal quotient `H⊥ / H` preserves the Witt class. -/
@[simp]
theorem wittClass_orthogonalQuotient {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H : AddSubgroup A} (hH : A.IsIsotropic H) :
    (A.orthogonalQuotient H hH).wittClass (hA.isNondegenerate_orthogonalQuotient hH) =
      A.wittClass hA :=
  (wittClass_eq_iff (hA.isNondegenerate_orthogonalQuotient hH) hA).mpr
    (wittEquiv_symm (hA.wittEquiv_orthogonalQuotient hH))

/-- Passing to the anisotropic core preserves the Witt class. -/
@[simp]
theorem wittClass_anisotropicCore {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) :
    A.anisotropicCore.wittClass hA.isNondegenerate_anisotropicCore = A.wittClass hA :=
  wittClass_orthogonalQuotient hA A.isIsotropic_maximalIsotropicSubgroup

private theorem wittClass_pi_fin : ∀ {n : ℕ} (B : Fin n → FiniteQuadraticModule.{u})
    (hB : (pi B).IsNondegenerate),
    (pi B).wittClass hB = ∑ i, (B i).wittClass ((isNondegenerate_pi_iff B).mp hB i)
  | 0, B, hB => by
    rw [Finset.univ_eq_empty, Finset.sum_empty, wittClass_eq_zero_iff]
    exact isMetabolic_of_subsingleton (pi B)
  | n + 1, B, hB => by
    let e : Isometry (pi B) ((B 0).prod (pi (Fin.tail B))) :=
      (QuadraticMap.IsometryEquiv.consPi fun i ↦ (B i).quadratic).symm
    rw [Isometry.wittClass_eq e hB, wittClass_prod, wittClass_pi_fin (Fin.tail B),
      Fin.sum_univ_succ]
    rfl

/-- Finite indexed orthogonal sums correspond to finite sums in `WittGroup`. -/
@[simp]
theorem wittClass_pi {ι : Type v} [Fintype ι] (B : ι → FiniteQuadraticModule.{u})
    (hB : (pi B).IsNondegenerate) :
    (pi B).wittClass hB = ∑ i, (B i).wittClass ((isNondegenerate_pi_iff B).mp hB i) := by
  let e := Fintype.equivFin ι
  let f : Isometry (pi B) (pi fun j ↦ B (e.symm j)) :=
    (QuadraticMap.IsometryEquiv.piCongrLeft (fun i ↦ (B i).quadratic) e.symm).symm
  rw [Isometry.wittClass_eq f hB, wittClass_pi_fin]
  exact e.symm.sum_comp fun i ↦ (B i).wittClass ((isNondegenerate_pi_iff B).mp hB i)

/-- Every element of `WittGroup` is represented by a small nondegenerate module. -/
theorem exists_wittClass_eq (x : WittGroup) :
    ∃ (A : FiniteQuadraticModule.{0}) (hA : A.IsNondegenerate), A.wittClass hA = x :=
  Quotient.inductionOn x fun X ↦ ⟨X.val, X.property, (mk_wittSetoid_eq_wittClass X).symm⟩

/-- Every element of `WittGroup` is represented by a small anisotropic nondegenerate module. -/
theorem exists_anisotropic_wittClass_eq (x : WittGroup) :
    ∃ (A : FiniteQuadraticModule.{0}) (hA : A.IsNondegenerate),
      A.IsAnisotropic ∧ A.wittClass hA = x := by
  obtain ⟨B, hB, rfl⟩ := exists_wittClass_eq x
  exact ⟨B.anisotropicCore, hB.isNondegenerate_anisotropicCore, B.isAnisotropic_anisotropicCore,
    wittClass_anisotropicCore hB⟩

/-- Induction principle for `WittGroup` along `wittClass`. -/
@[elab_as_elim]
theorem WittGroup.induction_on {motive : WittGroup → Prop} (x : WittGroup)
    (mk : ∀ (A : FiniteQuadraticModule.{0}) (hA : A.IsNondegenerate), motive (A.wittClass hA)) :
    motive x := by
  obtain ⟨A, hA, rfl⟩ := exists_wittClass_eq x
  exact mk A hA

/-! ### Exponent `8` of `WittGroup` and odd-order exponent `4` -/

/-- Every dyadic hyperbolic plane `u^{(2)}(2^k)` has zero Witt class. -/
@[simp]
theorem wittClass_dyadicU (k : ℕ) :
    (dyadicU k).wittClass (isNondegenerate_dyadicU k) = 0 :=
  (wittClass_eq_zero_iff _).mpr (isMetabolic_dyadicU k)

/-- Every dyadic elliptic plane `v^{(2)}(2^k)` has Witt class of order dividing `2`. -/
theorem two_nsmul_wittClass_dyadicV (k : ℕ) :
    2 • (dyadicV k).wittClass (isNondegenerate_dyadicV k) = 0 := by
  have he := Isometry.wittClass_eq (dyadicUProdSelfIsometryDyadicVProdSelf k)
    (((dyadicU k).isNondegenerate_prod (dyadicU k)).mpr
      ⟨isNondegenerate_dyadicU k, isNondegenerate_dyadicU k⟩)
  rw [wittClass_prod, wittClass_prod, wittClass_dyadicU, add_zero, ← two_nsmul] at he
  exact he.symm

private noncomputable def oddCyclicNegCoeffIsometry (m : ℕ) (hm : Odd m) (θ : ℤ) :
    Isometry (oddCyclic m hm (-θ)) (oddCyclic m hm θ).neg where
  toLinearEquiv := LinearEquiv.refl ℤ (ZMod m)
  map_app' x := by
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective x
    change -(oddCyclic m hm θ).quadratic (j : ZMod m) = (oddCyclic m hm (-θ)).quadratic (j : ZMod m)
    rw [oddCyclic_quadratic_intCast, oddCyclic_quadratic_intCast, ← AddCircle.coe_neg]
    congr 1; push_cast; ring

private noncomputable def dyadicCyclicNegCoeffIsometry (k : ℕ) [NeZero k] (θ : ℤ) :
    Isometry (dyadicCyclic k (-θ)) (dyadicCyclic k θ).neg where
  toLinearEquiv := LinearEquiv.refl ℤ (ZMod (2 ^ k))
  map_app' x := by
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective x
    change -(dyadicCyclic k θ).quadratic (j : ZMod (2 ^ k)) =
      (dyadicCyclic k (-θ)).quadratic (j : ZMod (2 ^ k))
    rw [dyadicCyclic_quadratic_intCast, dyadicCyclic_quadratic_intCast, ← AddCircle.coe_neg]
    congr 1; push_cast; ring

/-- Every nondegenerate odd prime-power cyclic generator has Witt class killed by `4`. -/
theorem four_nsmul_wittClass_oddCyclic {m : ℕ} (hm : Odd m) {θ : ℤ}
    (hmp : IsPrimePow m) (hθ : IsCoprime (m : ℤ) θ) :
    4 • (oddCyclic m hm θ).wittClass ((isNondegenerate_oddCyclic_iff m hm θ).mpr hθ) = 0 := by
  obtain ⟨p, k, hp_irr, hk, rfl⟩ := hmp
  have hp : p.Prime := Nat.prime_iff.mpr hp_irr
  have : Fact p.Prime := ⟨hp⟩
  have hpOdd : Odd p := hp.odd_of_ne_two fun hp2 ↦
    Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr (hp2 ▸ dvd_pow_self p hk.ne'))
  have hrel := Isometry.wittClass_eq (oddCyclicProdSelfIsometry p k hpOdd hθ hθ.neg_right)
    (((oddCyclic (p ^ k) hpOdd.pow θ).isNondegenerate_prod _).mpr
      ⟨(isNondegenerate_oddCyclic_iff _ _ _).mpr hθ,
        (isNondegenerate_oddCyclic_iff _ _ _).mpr hθ⟩)
  rw [wittClass_prod, wittClass_prod] at hrel
  have hneg := Isometry.wittClass_eq (oddCyclicNegCoeffIsometry (p ^ k) hpOdd.pow θ)
    ((isNondegenerate_oddCyclic_iff _ _ _).mpr hθ.neg_right)
  rw [wittClass_neg] at hneg
  set q := (oddCyclic (p ^ k) hpOdd.pow θ).wittClass
    ((isNondegenerate_oddCyclic_iff _ _ _).mpr hθ)
  have h2 : q + q = -q + -q := by simpa only [hneg] using hrel
  calc
    4 • q = (q + q) + (q + q) := by rw [show (4 : ℕ) = 2 + 2 from rfl, add_nsmul, two_nsmul]
    _ = (q + q) + (-q + -q) := congrArg ((q + q) + ·) h2
    _ = 0 := by abel

/-- Every nondegenerate dyadic cyclic generator `q_η^{(2)}(2^K)` has Witt class killed by `8`. -/
theorem eight_nsmul_wittClass_dyadicCyclic (K : ℕ) [NeZero K] {η : ℤ} (hη : Odd η) :
    8 • (dyadicCyclic K η).wittClass ((isNondegenerate_dyadicCyclic_iff K η).mpr hη) = 0 := by
  have h5η : Odd (-5 * η) := (by decide : Odd (-5 : ℤ)).mul hη
  have h3η : Odd (3 * η) := (by decide : Odd (3 : ℤ)).mul hη
  let c (θ : ℤ) (hθ : Odd θ) : WittGroup :=
    (dyadicCyclic K θ).wittClass ((isNondegenerate_dyadicCyclic_iff K θ).mpr hθ)
  let v : WittGroup := (dyadicV K).wittClass (isNondegenerate_dyadicV K)
  have hrel₁ := Isometry.wittClass_eq
    (dyadicCyclicProdSelfProdIsometryVProdNegFiveMul K hη (Int.ModEq.refl η))
    ((((dyadicCyclic K η).prod (dyadicCyclic K η)).isNondegenerate_prod _).mpr
      ⟨((dyadicCyclic K η).isNondegenerate_prod _).mpr
        ⟨(isNondegenerate_dyadicCyclic_iff K η).mpr hη,
          (isNondegenerate_dyadicCyclic_iff K η).mpr hη⟩,
        (isNondegenerate_dyadicCyclic_iff K η).mpr hη⟩)
  rw [wittClass_prod, wittClass_prod, wittClass_prod] at hrel₁
  have h53 : c (-5 * η) h5η = c (3 * η) h3η :=
    Isometry.wittClass_eq
      (dyadicCyclicIsometryOfModEqEight K h5η (Int.modEq_iff_dvd.mpr ⟨η, by ring⟩)) _
  have h3c : 3 • c η hη = v + c (3 * η) h3η := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul]
    exact hrel₁.trans (congrArg (v + ·) h53)
  have h6c : 6 • c η hη = 2 • c (3 * η) h3η := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, mul_nsmul', h3c, smul_add,
      two_nsmul_wittClass_dyadicV K, zero_add]
  have hrel₂ := Isometry.wittClass_eq
    (dyadicCyclicProdSelfProdIsometryUProdNeg K h3η (Int.modEq_iff_dvd.mpr ⟨-η, by ring⟩))
    ((((dyadicCyclic K (3 * η)).prod (dyadicCyclic K (3 * η))).isNondegenerate_prod _).mpr
      ⟨((dyadicCyclic K (3 * η)).isNondegenerate_prod _).mpr
        ⟨(isNondegenerate_dyadicCyclic_iff K _).mpr h3η,
          (isNondegenerate_dyadicCyclic_iff K _).mpr h3η⟩,
        (isNondegenerate_dyadicCyclic_iff K η).mpr hη⟩)
  rw [wittClass_prod, wittClass_prod, wittClass_prod, wittClass_dyadicU, zero_add] at hrel₂
  have hneg : c (-η) hη.neg = -c η hη := by
    have hn := Isometry.wittClass_eq (dyadicCyclicNegCoeffIsometry K η)
      ((isNondegenerate_dyadicCyclic_iff K (-η)).mpr hη.neg)
    rwa [wittClass_neg] at hn
  have hrel₂' : (c (3 * η) h3η + c (3 * η) h3η) + c η hη = -c η hη := hrel₂.trans hneg
  rw [show (8 : ℕ) = 6 + 2 from rfl, add_nsmul, h6c, two_nsmul, two_nsmul,
    show (c (3 * η) h3η + c (3 * η) h3η) + (c η hη + c η hη) =
      ((c (3 * η) h3η + c (3 * η) h3η) + c η hη) + c η hη by abel,
    hrel₂', neg_add_cancel]

private theorem exists_four_nsmul_wittClass_eq_sum_dyadicCyclic {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) :
    ∃ (b : ℕ) (k : Fin b → ℕ) (η : Fin b → ℤ) (hη : ∀ i, Odd (η i)),
      (Fin b → Even (Nat.card A)) ∧
        4 • A.wittClass hA =
          ∑ i : Fin b, 4 • (dyadicCyclic (k i + 1) (η i)).wittClass
            ((isNondegenerate_dyadicCyclic_iff _ _).mpr (hη i)) := by
  obtain ⟨a, m, hm, θ, b, k, η, c, ku, d, kv, hmθ, hη, ⟨e⟩⟩ :=
    exists_isometry_prod_pi_generators A hA
  refine ⟨b, k, η, hη, fun i ↦ even_iff_two_dvd.mpr ?_, ?_⟩
  · have hcard := Nat.card_congr e.toLinearEquiv.toEquiv
    have hdvd_mem : Nat.card (dyadicCyclic (k i + 1) (η i)) ∣
        ∏ j : Fin b, Nat.card (dyadicCyclic (k j + 1) (η j)) :=
      Finset.dvd_prod_of_mem (fun j : Fin b ↦ Nat.card (dyadicCyclic (k j + 1) (η j)))
        (Finset.mem_univ i)
    rw [natCard_dyadicCyclic] at hdvd_mem
    have hdvd_pi : 2 ∣ Nat.card (pi fun j : Fin b ↦ dyadicCyclic (k j + 1) (η j)) := by
      rw [Nat.card_pi]; exact dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero (k i))) hdvd_mem
    rw [← hcard, Nat.card_prod, Nat.card_prod]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdvd_pi _) _
  · rw [Isometry.wittClass_eq e.symm hA, wittClass_prod, wittClass_prod, wittClass_prod,
      wittClass_pi, wittClass_pi, wittClass_pi, wittClass_pi]
    simp only [smul_add, Finset.smul_sum, wittClass_dyadicU, Finset.sum_const_zero, zero_add]
    have hs1 : ∑ i : Fin a, 4 • (oddCyclic (m i) (hm i) (θ i)).wittClass
        ((isNondegenerate_oddCyclic_iff _ _ _).mpr (hmθ i).2) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ four_nsmul_wittClass_oddCyclic (hm i) (hmθ i).1 (hmθ i).2
    have hs4 : ∑ i : Fin d, 4 • (dyadicV (kv i + 1)).wittClass
        (isNondegenerate_dyadicV (kv i + 1)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [show (4 : ℕ) = 2 * 2 from rfl, mul_nsmul', two_nsmul_wittClass_dyadicV, smul_zero]
    rw [hs1, hs4, zero_add, add_zero]

/-- **Exponent `8` of the Witt group (`ℕ`-action).** Every `x ∈ WittGroup` satisfies `8 • x = 0`. -/
theorem eight_nsmul_eq_zero (x : WittGroup) : 8 • x = 0 := by
  induction x using WittGroup.induction_on with
  | mk A hA =>
    obtain ⟨b, k, η, hη, _, h4⟩ := exists_four_nsmul_wittClass_eq_sum_dyadicCyclic hA
    rw [show (8 : ℕ) = 2 * 4 from rfl, mul_nsmul', h4, Finset.smul_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [← mul_nsmul', eight_nsmul_wittClass_dyadicCyclic (k i + 1) (hη i)]

/-- **Exponent `8` of the Witt group (`ℤ`-action).** Every `x ∈ WittGroup` satisfies
`(8 : ℤ) • x = 0`. -/
theorem eight_zsmul_eq_zero (x : WittGroup) : (8 : ℤ) • x = 0 := by
  rw [show (8 : ℤ) = ((8 : ℕ) : ℤ) from rfl, natCast_zsmul]
  exact eight_nsmul_eq_zero x

/-- **Exponent `4` for odd-order finite quadratic modules.** Whenever `A` is nondegenerate of odd
order `|A|`, its Witt class satisfies `4 • A.wittClass hA = 0`. -/
theorem four_nsmul_wittClass_eq_zero_of_odd {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) (hodd : Odd (Nat.card A)) :
    4 • A.wittClass hA = 0 := by
  obtain ⟨b, k, η, hη, heven, h4⟩ := exists_four_nsmul_wittClass_eq_sum_dyadicCyclic hA
  rw [h4]
  exact Finset.sum_eq_zero fun i _ ↦ False.elim (Nat.not_even_iff_odd.mpr hodd (heven i))

/-! ### The modulo-`8` Gauss-sign homomorphism and sharp torsion witnesses -/

/-- **The modulo-`8` Gauss-sign homomorphism** `WittGroup →+ ZMod 8`, descending `A.gaussSign` along
Witt equivalence. -/
@[expose] noncomputable def gaussSignHom : WittGroup →+ ZMod 8 where
  toFun := Quotient.lift
    (fun X : { A : FiniteQuadraticModule.{0} // A.IsNondegenerate } ↦ X.val.gaussSign)
    fun X Y (h : WittEquiv X.val Y.val) ↦ h.gaussSign_eq X.property Y.property
  map_zero' := gaussSign_zero
  map_add' x y := Quotient.inductionOn₂ x y fun X Y ↦ gaussSign_prod X.property Y.property

/-- Action of `gaussSignHom` on quotient representatives. -/
theorem gaussSignHom_def (X : { A : FiniteQuadraticModule.{0} // A.IsNondegenerate }) :
    gaussSignHom (Quotient.mk wittSetoid X) = X.val.gaussSign := rfl

/-- `gaussSignHom` evaluates on `A.wittClass hA` to `A.gaussSign`. -/
@[simp, grind =]
theorem gaussSignHom_wittClass {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) :
    gaussSignHom (A.wittClass hA) = A.gaussSign :=
  gaussSign_smallModel A

/-- Nikulin's order-`2` dyadic cyclic generator `q_1^{(2)}(2)` has Gauss sign `1`. -/
theorem gaussSign_dyadicCyclic_one_one : (dyadicCyclic 1 1).gaussSign = 1 := by
  rw [gaussSign_dyadicCyclic 1 odd_one]; decide

/-- `gaussSignHom : WittGroup →+ ZMod 8` is surjective, attaining `1` on `q_1^{(2)}(2)`. -/
theorem gaussSignHom_surjective : Function.Surjective gaussSignHom := fun k ↦ by
  refine ⟨k.val • (dyadicCyclic 1 1).wittClass ((isNondegenerate_dyadicCyclic_iff 1 1).mpr odd_one),
    ?_⟩
  rw [map_nsmul, gaussSignHom_wittClass, gaussSign_dyadicCyclic_one_one, nsmul_one,
    ZMod.natCast_zmod_val]

/-- The Witt class of `dyadicCyclic 1 1` (`q_1^{(2)}(2)`) has exact additive order `8`. -/
theorem addOrderOf_wittClass_dyadicCyclic_one_one :
    addOrderOf ((dyadicCyclic 1 1).wittClass
      ((isNondegenerate_dyadicCyclic_iff 1 1).mpr odd_one)) = 8 := by
  set c₁ := (dyadicCyclic 1 1).wittClass ((isNondegenerate_dyadicCyclic_iff 1 1).mpr odd_one)
  refine Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (eight_nsmul_eq_zero c₁)) ?_
  rw [← ZMod.natCast_eq_zero_iff]
  have hmap : gaussSignHom (addOrderOf c₁ • c₁) = 0 := by rw [addOrderOf_nsmul_eq_zero, map_zero]
  rwa [map_nsmul, gaussSignHom_wittClass, gaussSign_dyadicCyclic_one_one, nsmul_one] at hmap

/-- `WittGroup` is nontrivial, since `[dyadicCyclic 1 1] ≠ 0`. -/
instance instNontrivialWittGroup : Nontrivial WittGroup := by
  refine ⟨⟨0, (dyadicCyclic 1 1).wittClass ((isNondegenerate_dyadicCyclic_iff 1 1).mpr odd_one),
    fun h ↦ ?_⟩⟩
  have h0 := congrArg gaussSignHom h
  rw [map_zero, gaussSignHom_wittClass, gaussSign_dyadicCyclic_one_one] at h0
  exact (by decide : (0 : ZMod 8) ≠ 1) h0

/-- Nikulin's order-`5` cyclic module `q_2^{(5)}(5)` (`oddCyclic 5 _ 2`) is nondegenerate. -/
theorem isNondegenerate_oddCyclic_five_two :
    (oddCyclic 5 (by decide) 2).IsNondegenerate :=
  isNondegenerate_and_gaussSign_eq_zero_and_not_isMetabolic_oddCyclic_five.1

/-- Nikulin's order-`5` cyclic module `q_2^{(5)}(5)` is anisotropic. -/
theorem isAnisotropic_oddCyclic_five_two :
    (oddCyclic 5 (by decide) 2).IsAnisotropic :=
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  isAnisotropic_oddCyclic_prime (p := 5) (by decide) (by decide)

/-- Nikulin's order-`5` cyclic module `q_2^{(5)}(5)` has vanishing modulo-`8` Gauss sign. -/
@[simp]
theorem gaussSign_oddCyclic_five_two :
    (oddCyclic 5 (by decide) 2).gaussSign = 0 :=
  isNondegenerate_and_gaussSign_eq_zero_and_not_isMetabolic_oddCyclic_five.2.1

/-- Self-anti-isometry `(oddCyclic 5 _ 2).neg ≅ oddCyclic 5 _ 2` via `2² ≡ -1 (mod 5)` and
`twistSqIsometry`. -/
noncomputable def oddCyclicFiveTwoNegIsometry :
    Isometry (oddCyclic 5 (by decide) 2).neg (oddCyclic 5 (by decide) 2) := by
  have hu : IsCoprime (2 : ℤ) (Nat.card (oddCyclic 5 (by decide) 2) : ℤ) := by
    rw [natCard_oddCyclic]; decide
  let eneg : Isometry (oddCyclic 5 (by decide) 2).neg ((oddCyclic 5 (by decide) 2).twist (2 ^ 2)) :=
    { toLinearEquiv := LinearEquiv.refl ℤ (oddCyclic 5 (by decide) 2)
      map_app' := fun x ↦ by
        change (2 ^ 2 : ℤ) • (oddCyclic 5 (by decide) 2).quadratic x =
          -(oddCyclic 5 (by decide) 2).quadratic x
        have h5 := (oddCyclic 5 (by decide) 2).natCard_nsmul_quadratic_of_odd
          (by rw [natCard_oddCyclic]; decide) x
        rw [natCard_oddCyclic] at h5
        refine eq_neg_of_add_eq_zero_left ?_
        calc
          (2 ^ 2 : ℤ) • (oddCyclic 5 (by decide) 2).quadratic x +
              (oddCyclic 5 (by decide) 2).quadratic x =
              (4 : ℕ) • (oddCyclic 5 (by decide) 2).quadratic x +
                1 • (oddCyclic 5 (by decide) 2).quadratic x := by rw [one_nsmul]; rfl
          _ = 5 • (oddCyclic 5 (by decide) 2).quadratic x :=
              (add_nsmul ((oddCyclic 5 (by decide) 2).quadratic x) 4 1).symm
          _ = 0 := h5 }
  exact eneg.trans (twistSqIsometry (oddCyclic 5 (by decide) 2) hu)

/-- The Witt class of `q_2^{(5)}(5)` lies in the kernel of `gaussSignHom`. -/
theorem gaussSignHom_wittClass_oddCyclic_five_two :
    gaussSignHom
      ((oddCyclic 5 (by decide) 2).wittClass isNondegenerate_oddCyclic_five_two) = 0 := by
  rw [gaussSignHom_wittClass, gaussSign_oddCyclic_five_two]

/-- The Witt class of `q_2^{(5)}(5)` is nonzero in `WittGroup`. -/
theorem wittClass_oddCyclic_five_two_ne_zero :
    (oddCyclic 5 (by decide) 2).wittClass isNondegenerate_oddCyclic_five_two ≠ 0 := by
  rw [Ne, wittClass_eq_zero_iff]
  exact isNondegenerate_and_gaussSign_eq_zero_and_not_isMetabolic_oddCyclic_five.2.2

/-- The Witt class of `q_2^{(5)}(5)` has exact additive order `2` in `WittGroup`. -/
theorem addOrderOf_wittClass_oddCyclic_five_two :
    addOrderOf ((oddCyclic 5 (by decide) 2).wittClass isNondegenerate_oddCyclic_five_two) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set w₅ := (oddCyclic 5 (by decide) 2).wittClass isNondegenerate_oddCyclic_five_two
  have hneg : -w₅ = w₅ := by
    have he := Isometry.wittClass_eq oddCyclicFiveTwoNegIsometry
      ((oddCyclic 5 (by decide) 2).isNondegenerate_neg.mpr isNondegenerate_oddCyclic_five_two)
    rwa [wittClass_neg] at he
  have h2 : 2 • w₅ = 0 := by
    calc
      2 • w₅ = w₅ + w₅ := two_nsmul w₅
      _ = -w₅ + w₅ := congrArg (· + w₅) hneg.symm
      _ = 0 := neg_add_cancel w₅
  exact addOrderOf_eq_prime h2 wittClass_oddCyclic_five_two_ne_zero

/-- The kernel of `gaussSignHom : WittGroup →+ ZMod 8` is nontrivial (`ker gaussSignHom ≠ ⊥`),
witnessed by `q_2^{(5)}(5)`. -/
theorem ker_gaussSignHom_ne_bot : gaussSignHom.ker ≠ ⊥ := by
  intro hbot
  have hmem : (oddCyclic 5 (by decide) 2).wittClass isNondegenerate_oddCyclic_five_two ∈
      gaussSignHom.ker :=
    AddMonoidHom.mem_ker.mpr gaussSignHom_wittClass_oddCyclic_five_two
  rw [hbot, AddSubgroup.mem_bot] at hmem
  exact wittClass_oddCyclic_five_two_ne_zero hmem

end WittGroup

end TauCeti.FiniteQuadraticModule
