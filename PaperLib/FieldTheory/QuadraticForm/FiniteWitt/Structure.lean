module

public import Mathlib.Algebra.DualNumber
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Discriminant

import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.UInvariant
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Hyperbolic

/-!
# Complete Ring Structure and Isomorphism Classification of Finite-Field Witt Rings

This module establishes the rank–discriminant classification of regular quadratic forms and the
complete ring structure and isomorphism classification of `TauCeti.WittRing K` over finite fields
$K$ of odd characteristic: vanishing of two-fold Pfister classes and `I(K)^2`, finiteness and exact
cardinality `Nat.card (WittRing K) = 4`, the explicit group-algebra isomorphism
$(\mathbb{Z}/2\mathbb{Z})[K^\times / (K^\times)^2] \simeq_{+\ast} W(K)$ and dual-number
isomorphism $(\mathbb{Z}/2\mathbb{Z})[\varepsilon]/(\varepsilon^2) \simeq_{+\ast} W(K)$ when
$-1 \in (K^\times)^2$, the explicit ring isomorphism $\mathbb{Z}/4\mathbb{Z} \simeq_{+\ast} W(K)$
when $-1 \notin (K^\times)^2$, and concrete separating witnesses over `ZMod 3` and `ZMod 5`.

## Main declarations

- `TauCeti.natCard_squareClassGroup_of_finite`,
  `TauCeti.natCard_multiplicativeSquareClassGroup_of_finite`,
  `TauCeti.pfisterClass_two_eq_zero_of_finite`, `TauCeti.fundamentalIdeal_sq_eq_bot_of_finite`,
  `TauCeti.WittRing.eq_iff_dimMod2_eq_and_signedDiscr_eq_of_finite`,
  `TauCeti.RegularFormClass.eq_iff_rank_eq_and_discr_eq_of_finite`,
  `QuadraticForm.equivalent_iff_finrank_eq_and_discr_eq_of_finite`,
  `TauCeti.WittRing.instFiniteOfFinite`, `TauCeti.WittRing.natCard_of_finite`: order-$2$
  square-class groups, vanishing of two-fold Pfister classes and `I(K)^2`, rank–discriminant
  classification of regular forms, finiteness, and exact cardinality `Nat.card (WittRing K) = 4`.
- `TauCeti.WittRing.two_eq_zero_of_isSquare_neg_one`,
  `TauCeti.WittRing.charP_two_of_isSquare_neg_one`, `TauCeti.WittRing.squareClassToWittHom`,
  `TauCeti.WittRing.groupAlgebraEquivOfIsSquareNegOne`,
  `TauCeti.WittRing.dualNumberEquivOfNotIsSquare`: characteristic-$2$ structure and explicit
  group-algebra and dual-number ring isomorphisms when `IsSquare (-1 : K)`.
- `TauCeti.WittRing.two_eq_oneFoldPfisterClass_neg_one`,
  `TauCeti.WittRing.two_ne_zero_of_not_isSquare_neg_one`, `TauCeti.WittRing.four_eq_zero_of_finite`,
  `TauCeti.WittRing.charP_four_of_not_isSquare_neg_one`,
  `TauCeti.WittRing.addOrderOf_one_of_not_isSquare_neg_one`,
  `TauCeti.WittRing.zmodFourEquivOfNotIsSquareNegOne`: additive order $4$ and the explicit ring
  isomorphism `ZMod 4 ≃+* WittRing K` when `¬ IsSquare (-1 : K)`.
- `TauCeti.WittRing.zmodThreeEquivZModFour`, `TauCeti.WittRing.zmodFiveEquivDualNumberZModTwo`,
  `TauCeti.WittRing.not_nonempty_ringEquiv_zmod_three_zmod_five`: concrete witnesses over `ZMod 3`
  and `ZMod 5` separating the two Witt-ring isomorphism classes.

## References

* Habibul Islam, Anna-Lena Horlemann, *Galois Hull Dimensions of Gabidulin Codes*,
  arXiv:2211.05068 (2022) (source licensed under CC BY 4.0).
-/

public section

open QuadraticMap TauCeti

/-! ### Complete structure of the Witt ring of a finite field -/

section FiniteFieldWittRing

private lemma ringChar_ne_two_of_invertible_two {K : Type*} [Field K] [Invertible (2 : K)] :
    ringChar K ≠ 2 :=
  fun h ↦ not_ringChar_dvd_of_invertible (R := K) (t := 2) h.dvd

private lemma multEquiv_symm_ofAdd_squareClass {K : Type*} [Field K] (a : Kˣ) :
    multiplicativeSquareClassEquiv.symm (Multiplicative.ofAdd (squareClass a)) =
      squareClassHom a :=
  multiplicativeSquareClassEquiv.injective <| by
    rw [MulEquiv.apply_symm_apply, squareClassHom_apply, multiplicativeSquareClassEquiv_mk]

section GeneralWittIdentities

variable {K : Type*} [Field K] [Invertible (2 : K)]

/-- In the Witt ring of any field with $2 \in K^\times$, $2 \cdot 1_{W(K)}$ equals the one-fold
Pfister class $\langle\langle -1 \rangle\rangle$. -/
theorem TauCeti.WittRing.two_eq_oneFoldPfisterClass_neg_one :
    (2 : WittRing K) = oneFoldPfisterClass (-1 : Kˣ) := by
  rw [oneFoldPfisterClass_neg_one, two_nsmul]; norm_num

/-- If $-1$ is a square in $K$, then $2 = 0$ in the Witt ring $W(K)$. -/
theorem TauCeti.WittRing.two_eq_zero_of_isSquare_neg_one (h : IsSquare (-1 : K)) :
    (2 : WittRing K) = 0 := by
  rw [WittRing.two_eq_oneFoldPfisterClass_neg_one, oneFoldPfisterClass_eq_zero_iff]
  exact Units.isSquare_coe_iff.mp (by simpa using h)

/-- If $-1$ is not a square in $K$, then $2 \neq 0$ in the Witt ring $W(K)$. -/
theorem TauCeti.WittRing.two_ne_zero_of_not_isSquare_neg_one (h : ¬ IsSquare (-1 : K)) :
    (2 : WittRing K) ≠ 0 := by
  rw [WittRing.two_eq_oneFoldPfisterClass_neg_one, Ne, oneFoldPfisterClass_eq_zero_iff,
    ← Units.isSquare_coe_iff]
  simpa using h

/-- If $-1$ is a square in $K$, the Witt ring $W(K)$ has characteristic $2$. -/
theorem TauCeti.WittRing.charP_two_of_isSquare_neg_one (h : IsSquare (-1 : K)) :
    CharP (WittRing K) 2 := by
  refine ⟨fun n ↦ ?_⟩
  have h2 : (2 : WittRing K) = 0 := WittRing.two_eq_zero_of_isSquare_neg_one h
  have h1 : (1 : WittRing K) ≠ 0 := fun h10 ↦ by simpa using congrArg WittRing.dimMod2 h10
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simp [Nat.cast_mul, h2]
  · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, Nat.cast_one, zero_add]
    exact ⟨fun hc ↦ absurd hc h1, fun hdvd ↦ by omega⟩

private lemma wittClass_rankOne_eq_add_oneFoldPfisterClass (h : IsSquare (-1 : K)) (a : Kˣ) :
    wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩) =
      1 + oneFoldPfisterClass a := by
  have h1 : Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ (-1 : Kˣ)⟩ =
      (1 : RegularFormClass K) :=
    RegularFormClass.mk_rankOne_eq_one_of_isSquare (Units.isSquare_coe_iff.mp (by simpa using h))
  have heq_neg : Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ -a⟩ =
      Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩ := by
    rw [show (fun _ : Fin 1 ↦ -a) = fun _ ↦ (-1 : Kˣ) * a by simp,
      ← RegularFormClass.mk_rankOne_mul_mk_rankOne, h1, one_mul]
  rw [oneFoldPfisterClass_eq, heq_neg, ← add_assoc, ← two_mul,
    WittRing.two_eq_zero_of_isSquare_neg_one h, zero_mul, zero_add]

private noncomputable def rankOneUnitsHom : Kˣ →* (WittRing K)ˣ where
  toFun a :=
    { val := wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩)
      inv := wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩)
      val_inv := by simpa only [pow_two] using WittRing.wittClass_rankOne_sq a
      inv_val := by simpa only [pow_two] using WittRing.wittClass_rankOne_sq a }
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [← map_mul]

/-- The canonical multiplicative homomorphism $K^\times / (K^\times)^2 \to W(K)$ sending the
square class $[a]$ of a unit $a \in K^\times$ to the rank-one Witt class $\langle a \rangle$. -/
noncomputable def TauCeti.WittRing.squareClassToWittHom :
    MultiplicativeSquareClassGroup K →* WittRing K :=
  (Units.coeHom (WittRing K)).comp <|
    QuotientGroup.lift (Subgroup.square Kˣ) rankOneUnitsHom fun a ha ↦ by
      rw [Subgroup.mem_square] at ha
      ext
      simp [rankOneUnitsHom, RegularFormClass.mk_rankOne_eq_one_of_isSquare ha]

/-- Evaluation of `TauCeti.WittRing.squareClassToWittHom` on `squareClassHom a`. -/
@[simp, grind =]
theorem TauCeti.WittRing.squareClassToWittHom_apply (a : Kˣ) :
    WittRing.squareClassToWittHom (squareClassHom a) =
      wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩) := by
  rw [squareClassHom_apply, WittRing.squareClassToWittHom]; rfl

private noncomputable def zmodTwoToWittHom (h : IsSquare (-1 : K)) : ZMod 2 →+* WittRing K :=
  @ZMod.castHom 2 2 dvd_rfl (WittRing K) _ (WittRing.charP_two_of_isSquare_neg_one h)

private noncomputable def groupAlgebraToWittHom (h : IsSquare (-1 : K)) :
    MonoidAlgebra (ZMod 2) (MultiplicativeSquareClassGroup K) →+* WittRing K :=
  MonoidAlgebra.liftNCRingHom (zmodTwoToWittHom h) WittRing.squareClassToWittHom
    fun _ _ ↦ Commute.all _ _

private noncomputable def wittToGroupAlgebraFun (x : WittRing K) :
    MonoidAlgebra (ZMod 2) (MultiplicativeSquareClassGroup K) :=
  MonoidAlgebra.single 1 (WittRing.dimMod2 x + 1) +
    MonoidAlgebra.single
      (multiplicativeSquareClassEquiv.symm (Multiplicative.ofAdd (WittRing.signedDiscr x))) 1

private noncomputable def dualNumberToWittHom (h : IsSquare (-1 : K)) (u : Kˣ) :
    DualNumber (ZMod 2) →+* WittRing K :=
  let φ : ZMod 2 →+* WittRing K := zmodTwoToWittHom h
  let _ : Algebra (ZMod 2) (WittRing K) := φ.toAlgebra
  (DualNumber.lift
    ⟨(Algebra.ofId (ZMod 2) (WittRing K), oneFoldPfisterClass u),
     by
       change oneFoldPfisterClass u * oneFoldPfisterClass u = 0
       have hpf := oneFoldPfisterClass_mul u u
       have h2 : oneFoldPfisterClass u + oneFoldPfisterClass u = 0 := by
         rw [← two_mul, WittRing.two_eq_zero_of_isSquare_neg_one h, zero_mul]
       rw [oneFoldPfisterClass_eq_zero_iff.mpr ⟨u, rfl⟩, h2, zero_sub] at hpf
       exact neg_eq_zero.mp hpf.symm,
     fun _ ↦ Commute.all _ _⟩).toRingHom

private noncomputable def wittToDualNumberFun (x : WittRing K) : DualNumber (ZMod 2) :=
  TrivSqZeroExt.inl (WittRing.dimMod2 x) +
    @ite _ (WittRing.signedDiscr x = 0) (Classical.propDecidable _) 0 DualNumber.eps

private noncomputable def wittToZModFourFun (x : WittRing K) : ZMod 4 :=
  (if WittRing.dimMod2 x = 0 then 0 else 1) +
    @ite _ (WittRing.signedDiscr x = 0) (Classical.propDecidable _) 0 2

private lemma signedDiscr_one_add_oneFoldPfisterClass (a : Kˣ) :
    WittRing.signedDiscr (1 + oneFoldPfisterClass a) = squareClass a := by
  rw [add_comm, WittRing.signedDiscr_add_of_mem_fundamentalIdeal
    (oneFoldPfisterClass_mem_fundamentalIdeal a),
    WittRing.signedDiscr_oneFoldPfisterClass, WittRing.signedDiscr_one,
    add_zero (M := SquareClassGroup K)]

end GeneralWittIdentities

section FiniteOddWittStructure

variable {K : Type*} [Field K] [Finite K] [Invertible (2 : K)]

private lemma exists_nonsquare_unit : ∃ u : Kˣ, ¬ IsSquare (u : K) := by
  obtain ⟨c, hc⟩ :=
    _root_.FiniteField.exists_nonsquare (ringChar_ne_two_of_invertible_two (K := K))
  exact ⟨Units.mk0 c (by rintro rfl; exact hc .zero), hc⟩

omit [Invertible (2 : K)] in
private lemma squareClass_eq_zero_or_eq_of_not_isSquare {u : Kˣ} (hu : ¬ IsSquare (u : K))
    (s : SquareClassGroup K) :
    s = 0 ∨ s = squareClass u := by
  cases nonempty_fintype K
  classical
  obtain ⟨v, rfl⟩ : ∃ v : Kˣ, squareClass v = s := ⟨_, squareClass_toMul_out s⟩
  by_cases hv : IsSquare v
  · exact Or.inl ((squareClass_eq_zero_iff v).mpr hv)
  · right
    rw [squareClass_eq_iff_isSquare_mul, ← Units.isSquare_coe_iff,
      ← quadraticChar_one_iff_isSquare (v * u).ne_zero, Units.val_mul, map_mul,
      quadraticChar_neg_one_iff_not_isSquare.mpr (by rwa [Units.isSquare_coe_iff]),
      quadraticChar_neg_one_iff_not_isSquare.mpr hu]
    norm_num

/-- Over a finite field $K$ with $2 \in K^\times$, the additive square-class group
`TauCeti.SquareClassGroup K` has exact cardinality $2$. -/
@[simp]
theorem TauCeti.natCard_squareClassGroup_of_finite :
    Nat.card (SquareClassGroup K) = 2 := by
  obtain ⟨u, hu⟩ := exists_nonsquare_unit (K := K)
  refine Nat.card_eq_two_iff.mpr ⟨0, squareClass u, ?_, ?_⟩
  · rw [ne_comm, Ne, squareClass_eq_zero_iff, ← Units.isSquare_coe_iff]; exact hu
  · exact Set.eq_univ_of_forall fun s ↦ by
      simpa using squareClass_eq_zero_or_eq_of_not_isSquare hu s

/-- Over a finite field $K$ with $2 \in K^\times$, the multiplicative square-class group
`TauCeti.MultiplicativeSquareClassGroup K` has exact cardinality $2$. -/
@[simp]
theorem TauCeti.natCard_multiplicativeSquareClassGroup_of_finite :
    Nat.card (MultiplicativeSquareClassGroup K) = 2 := by
  rw [natCard_multiplicativeSquareClassGroup, natCard_squareClassGroup_of_finite]

/-- Over a finite field $K$ with $2 \in K^\times$, every two-fold Pfister class
$\langle\langle a, b \rangle\rangle$ vanishes in $W(K)$. -/
theorem TauCeti.pfisterClass_two_eq_zero_of_finite (a b : Kˣ) :
    pfisterClass ![a, b] = 0 := by
  have hiso : ¬ (pfisterFormClass ![a, b]).Anisotropic := by
    rw [pfisterFormClass_two, RegularFormClass.anisotropic_mk]
    obtain ⟨x, y, hxy⟩ := FiniteField.exists_mul_sq_add_mul_sq_eq 1 (-a) (b : K)
    simp only [Units.val_one, Units.val_neg, one_mul, neg_mul] at hxy
    intro hani
    have hzero : presentedForm ⟨4, ![1, -a, -b, a * b]⟩ ![x, y, 1, 0] = 0 := by
      rw [presentedForm_apply, Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Units.val_one,
        Units.val_neg]
      linear_combination hxy
    exact one_ne_zero (congrFun (hani ![x, y, 1, 0] hzero) 2)
  rw [← wittClass_pfisterFormClass, (not_anisotropic_pfisterFormClass_two_iff a b).mp hiso,
    map_nsmul, wittClass_hyperbolicClass, smul_zero]

/-- Over a finite field $K$ with $2 \in K^\times$, the square of the fundamental ideal vanishes:
$I(K)^2 = 0$. -/
@[simp]
theorem TauCeti.fundamentalIdeal_sq_eq_bot_of_finite :
    fundamentalIdeal K ^ 2 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hx' : x ∈ AddSubgroup.closure (Set.range (pfisterClass (K := K) (n := 2))) := by
    rw [← fundamentalIdeal_sq_eq_addClosure, Submodule.mem_toAddSubgroup]; exact hx
  clear hx
  induction hx' using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨w, rfl⟩ := h
    have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    rw [hw, pfisterClass_two_eq_zero_of_finite]; exact Submodule.zero_mem _
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ih1 ih2 => rw [Submodule.mem_bot] at ih1 ih2 ⊢; rw [ih1, ih2, add_zero]
  | neg _ _ ih => rw [Submodule.mem_bot] at ih ⊢; rw [ih, neg_zero]

/-- Over a finite field $K$ with $2 \in K^\times$, two Witt classes are equal if and only if they
have the same dimension modulo $2$ and the same signed discriminant. -/
theorem TauCeti.WittRing.eq_iff_dimMod2_eq_and_signedDiscr_eq_of_finite (x y : WittRing K) :
    x = y ↔ WittRing.dimMod2 x = WittRing.dimMod2 y ∧
      WittRing.signedDiscr x = WittRing.signedDiscr y := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hdim, hsd⟩ ↦ ?_⟩
  have hmem : x - y ∈ fundamentalIdeal K := by
    rw [mem_fundamentalIdeal_iff, map_sub, hdim, sub_self]
  have hsd_sub : WittRing.signedDiscr (x - y) = 0 := by
    have hadd := WittRing.signedDiscr_add_of_mem_fundamentalIdeal hmem y
    rw [sub_add_cancel, hsd] at hadd
    have := congrArg (· + WittRing.signedDiscr y) hadd
    rw [add_assoc, ZModModule.add_self (WittRing.signedDiscr y),
      add_zero (M := SquareClassGroup K)] at this
    exact this.symm
  have hsq : x - y ∈ fundamentalIdeal K ^ 2 := mem_fundamentalIdeal_sq_iff.mpr ⟨hmem, hsd_sub⟩
  rw [fundamentalIdeal_sq_eq_bot_of_finite, Submodule.mem_bot] at hsq
  exact sub_eq_zero.mp hsq

/-- **Classification of Regular Form Classes over Finite Fields**: Over a finite field $K$ with
$2 \in K^\times$, two regular-form classes are equal if and only if they have the same rank and the
same discriminant in $K^\times / (K^\times)^2$. -/
theorem TauCeti.RegularFormClass.eq_iff_rank_eq_and_discr_eq_of_finite
    (x y : RegularFormClass K) :
    x = y ↔ x.rank = y.rank ∧ RegularFormClass.discr x = RegularFormClass.discr y := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hrank, hdiscr⟩ ↦ ?_⟩
  have hsd : RegularFormClass.signedDiscr x = RegularFormClass.signedDiscr y := by
    have hx := RegularFormClass.discr_eq_sign_add_signedDiscr x
    rw [hrank, hdiscr, RegularFormClass.discr_eq_sign_add_signedDiscr y] at hx
    exact add_left_cancel hx.symm
  have hwitt : wittClass x = wittClass y :=
    (WittRing.eq_iff_dimMod2_eq_and_signedDiscr_eq_of_finite _ _).mpr
      ⟨by rw [WittRing.dimMod2_wittClass, WittRing.dimMod2_wittClass, hrank],
       by rw [WittRing.signedDiscr_wittClass, WittRing.signedDiscr_wittClass, hsd]⟩
  have han : RegularFormClass.anisotropicPart x = RegularFormClass.anisotropicPart y :=
    wittClass_eq_iff_anisotropicPart_eq.mp hwitt
  have hrx := RegularFormClass.rank_eq_two_mul_wittIndex_add x
  have hry := RegularFormClass.rank_eq_two_mul_wittIndex_add y
  rw [hrank, han] at hrx
  have hidx : RegularFormClass.wittIndex x = RegularFormClass.wittIndex y := by omega
  rw [RegularFormClass.wittDecomposition x, RegularFormClass.wittDecomposition y, hidx, han]

/-- **Classification of Regular Quadratic Forms over Finite Fields**: Over a finite field $K$ with
$2 \in K^\times$, two regular finite-dimensional quadratic forms $Q_1$ and $Q_2$ are isometric if
and only if their underlying spaces have the same dimension and their discriminants agree in
`TauCeti.SquareClassGroup K`. -/
theorem QuadraticForm.equivalent_iff_finrank_eq_and_discr_eq_of_finite {V W : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (Q₁ : QuadraticForm K V) (hQ₁ : Q₁.Nondegenerate)
    (Q₂ : QuadraticForm K W) (hQ₂ : Q₂.Nondegenerate) :
    Q₁.Equivalent Q₂ ↔
      Module.finrank K V = Module.finrank K W ∧
        RegularFormClass.discr (formClass Q₁ hQ₁) = RegularFormClass.discr (formClass Q₂ hQ₂) := by
  rw [← formClass_eq_iff Q₁ hQ₁ Q₂ hQ₂,
    RegularFormClass.eq_iff_rank_eq_and_discr_eq_of_finite, rank_formClass, rank_formClass]

private noncomputable def wittRingEquivProd : WittRing K ≃ ZMod 2 × SquareClassGroup K where
  toFun x := (WittRing.dimMod2 x, WittRing.signedDiscr x)
  invFun p :=
    oneFoldPfisterClass (Additive.toMul (Quotient.out p.2)) + if p.1 = 0 then 0 else 1
  left_inv x := by
    have hs := squareClass_toMul_out (WittRing.signedDiscr x)
    refine (WittRing.eq_iff_dimMod2_eq_and_signedDiscr_eq_of_finite _ _).mpr ⟨?_, ?_⟩
    · rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (WittRing.dimMod2 x) with hd | hd <;>
        simp [hd]
    · rw [WittRing.signedDiscr_add_of_mem_fundamentalIdeal
        (oneFoldPfisterClass_mem_fundamentalIdeal _),
        WittRing.signedDiscr_oneFoldPfisterClass, hs]
      split_ifs <;> simp [add_zero (M := SquareClassGroup K)]
  right_inv p := by
    rcases p with ⟨d, s⟩
    have hs := squareClass_toMul_out s
    ext
    · rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) d with rfl | rfl <;> simp
    · dsimp only
      rw [WittRing.signedDiscr_add_of_mem_fundamentalIdeal
        (oneFoldPfisterClass_mem_fundamentalIdeal _),
        WittRing.signedDiscr_oneFoldPfisterClass, hs]
      split_ifs <;> simp [add_zero (M := SquareClassGroup K)]

namespace TauCeti.WittRing

/-- Over a finite field $K$ with $2 \in K^\times$, the Witt ring `TauCeti.WittRing K` is finite. -/
instance instFiniteOfFinite : Finite (WittRing K) := by
  have : Finite (SquareClassGroup K) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_squareClassGroup_of_finite]; decide)
  exact (wittRingEquivProd (K := K)).finite_iff.mpr inferInstance

end TauCeti.WittRing

/-- Over a finite field $K$ with $2 \in K^\times$, the Witt ring `TauCeti.WittRing K` has exact
cardinality $4$. -/
@[simp]
theorem TauCeti.WittRing.natCard_of_finite : Nat.card (WittRing K) = 4 := by
  rw [Nat.card_congr (wittRingEquivProd (K := K)), Nat.card_prod, Nat.card_zmod,
    natCard_squareClassGroup_of_finite]

private lemma exists_eq_oneFoldPfisterClass_or_add_one (x : WittRing K) :
    ∃ a : Kˣ, x = oneFoldPfisterClass a ∨ x = 1 + oneFoldPfisterClass a := by
  obtain ⟨a, ha⟩ : ∃ a : Kˣ, squareClass a = WittRing.signedDiscr x :=
    ⟨_, squareClass_toMul_out _⟩
  refine ⟨a, ?_⟩
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (WittRing.dimMod2 x) with hd | hd
  · left
    exact (WittRing.eq_iff_dimMod2_eq_and_signedDiscr_eq_of_finite _ _).mpr
      ⟨by simp [hd], by simp [ha]⟩
  · right
    exact (WittRing.eq_iff_dimMod2_eq_and_signedDiscr_eq_of_finite _ _).mpr
      ⟨by simp [hd], by simp [signedDiscr_one_add_oneFoldPfisterClass, ha]⟩

/-- **Group-Algebra Isomorphism of `WittRing K` when `-1` is a Square**: Over a finite field $K$
with $2 \in K^\times$ and $-1 \in (K^\times)^2$, extending $[a] \mapsto \langle a \rangle$ defines
an explicit ring isomorphism
$(\mathbb{Z}/2\mathbb{Z})[K^\times / (K^\times)^2] \simeq_{+\ast} W(K)$. -/
noncomputable def TauCeti.WittRing.groupAlgebraEquivOfIsSquareNegOne (h : IsSquare (-1 : K)) :
    MonoidAlgebra (ZMod 2) (MultiplicativeSquareClassGroup K) ≃+* WittRing K := by
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  have hleft : Function.LeftInverse wittToGroupAlgebraFun (groupAlgebraToWittHom h) := fun f ↦ by
    obtain ⟨u, hu⟩ := exists_nonsquare_unit (K := K)
    have hu_ne : squareClassHom u ≠ 1 := by
      rw [Ne, squareClassHom_eq_one_iff, ← Units.isSquare_coe_iff]; exact hu
    have hf_decomp : f = MonoidAlgebra.single 1 (f.coeff 1) +
        MonoidAlgebra.single (squareClassHom u) (f.coeff (squareClassHom u)) := by
      ext g
      obtain ⟨v, rfl⟩ := squareClassHom_surjective g
      rcases squareClass_eq_zero_or_eq_of_not_isSquare hu (squareClass v) with hv | hv
      · have hg1 : squareClassHom v = 1 := by
          rw [← squareClass_one, ← squareClassHom_eq_iff, map_one] at hv; exact hv
        rw [hg1]; simp [hu_ne]
      · rw [(squareClassHom_eq_iff v u).mpr hv]; simp [hu_ne.symm]
    conv_rhs => rw [hf_decomp]
    conv_lhs => rw [hf_decomp]
    have hmap : (groupAlgebraToWittHom h)
        (MonoidAlgebra.single 1 (f.coeff 1) +
          MonoidAlgebra.single (squareClassHom u) (f.coeff (squareClassHom u))) =
        zmodTwoToWittHom h (f.coeff 1) * 1 +
          zmodTwoToWittHom h (f.coeff (squareClassHom u)) * (1 + oneFoldPfisterClass u) := by
      simp [groupAlgebraToWittHom, wittClass_rankOne_eq_add_oneFoldPfisterClass h]
    rw [hmap]
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (f.coeff 1) with c0 | c0 <;>
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1)
          (f.coeff (squareClassHom u)) with c1 | c1 <;>
      rw [c0, c1]
    · simp only [map_zero, zero_mul, add_zero, wittToGroupAlgebraFun, WittRing.signedDiscr_zero,
        ofAdd_zero, map_one, zero_add, MonoidAlgebra.single_zero, ← MonoidAlgebra.single_add, h11]
    · simp only [map_zero, zero_mul, zero_add, map_one, one_mul, wittToGroupAlgebraFun, map_add,
        WittRing.dimMod2_oneFoldPfisterClass, add_zero, signedDiscr_one_add_oneFoldPfisterClass,
        multEquiv_symm_ofAdd_squareClass, h11, MonoidAlgebra.single_zero]
    · simp only [map_one, one_mul, map_zero, zero_mul, add_zero, wittToGroupAlgebraFun,
        WittRing.signedDiscr_one, ofAdd_zero, MonoidAlgebra.single_zero, h11, zero_add]
    · have hsum_eq : (1 : WittRing K) + (1 + oneFoldPfisterClass u) = oneFoldPfisterClass u := by
        rw [← add_assoc, ← two_mul, WittRing.two_eq_zero_of_isSquare_neg_one h, zero_mul, zero_add]
      simp only [map_one, one_mul, hsum_eq, wittToGroupAlgebraFun,
        WittRing.dimMod2_oneFoldPfisterClass, zero_add, WittRing.signedDiscr_oneFoldPfisterClass,
        multEquiv_symm_ofAdd_squareClass]
  have hsurj : Function.Surjective (groupAlgebraToWittHom h) := fun x ↦ by
    obtain ⟨a, rfl | rfl⟩ := exists_eq_oneFoldPfisterClass_or_add_one x
    · refine ⟨MonoidAlgebra.single 1 1 + MonoidAlgebra.single (squareClassHom a) 1, ?_⟩
      simp only [groupAlgebraToWittHom, map_add, MonoidAlgebra.liftNCRingHom_single, map_one,
        one_mul, mul_one, WittRing.squareClassToWittHom_apply,
        wittClass_rankOne_eq_add_oneFoldPfisterClass h]
      rw [← add_assoc, ← two_mul, WittRing.two_eq_zero_of_isSquare_neg_one h, zero_mul, zero_add]
    · refine ⟨MonoidAlgebra.single (squareClassHom a) 1, ?_⟩
      simp [groupAlgebraToWittHom, wittClass_rankOne_eq_add_oneFoldPfisterClass h]
  exact
    { groupAlgebraToWittHom h with
      toFun := groupAlgebraToWittHom h
      invFun := wittToGroupAlgebraFun
      left_inv := hleft
      right_inv := fun x ↦ by obtain ⟨f, rfl⟩ := hsurj x; rw [hleft f] }

/-- Evaluation of `groupAlgebraEquivOfIsSquareNegOne` on a single monomial `c • [a]` yields `0`
when `c = 0` and the rank-one Witt class `⟨a⟩` otherwise. -/
@[simp, grind =]
theorem TauCeti.WittRing.groupAlgebraEquivOfIsSquareNegOne_single (h : IsSquare (-1 : K))
    (a : Kˣ) (c : ZMod 2) :
    WittRing.groupAlgebraEquivOfIsSquareNegOne h (MonoidAlgebra.single (squareClassHom a) c) =
      (if c = 0 then 0 else wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩)) := by
  change groupAlgebraToWittHom h (MonoidAlgebra.single (squareClassHom a) c) = _
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl <;>
    simp [groupAlgebraToWittHom]

/-- Evaluating `groupAlgebraEquivOfIsSquareNegOne` on the basis element `[a]` yields `⟨a⟩`. -/
theorem TauCeti.WittRing.groupAlgebraEquivOfIsSquareNegOne_single_one (h : IsSquare (-1 : K))
    (a : Kˣ) :
    WittRing.groupAlgebraEquivOfIsSquareNegOne h (MonoidAlgebra.single (squareClassHom a) 1) =
      wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩) := by
  simp

/-- Explicit formula for the inverse `(groupAlgebraEquivOfIsSquareNegOne h).symm` in terms of
`WittRing.dimMod2` and `WittRing.signedDiscr`. -/
@[simp]
theorem TauCeti.WittRing.groupAlgebraEquivOfIsSquareNegOne_symm_apply (h : IsSquare (-1 : K))
    (x : WittRing K) :
    (WittRing.groupAlgebraEquivOfIsSquareNegOne h).symm x =
      MonoidAlgebra.single 1 (WittRing.dimMod2 x + 1) +
        MonoidAlgebra.single
          (multiplicativeSquareClassEquiv.symm (Multiplicative.ofAdd (WittRing.signedDiscr x)))
          1 := by
  rfl

/-- Under `(groupAlgebraEquivOfIsSquareNegOne h).symm`, a rank-one Witt class `⟨a⟩` maps to the
basis element `MonoidAlgebra.single (squareClassHom a) 1`. -/
theorem TauCeti.WittRing.groupAlgebraEquivOfIsSquareNegOne_symm_rankOne (h : IsSquare (-1 : K))
    (a : Kˣ) :
    (WittRing.groupAlgebraEquivOfIsSquareNegOne h).symm
        (wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩)) =
      MonoidAlgebra.single (squareClassHom a) 1 :=
  (WittRing.groupAlgebraEquivOfIsSquareNegOne h).symm_apply_eq.mpr
    (WittRing.groupAlgebraEquivOfIsSquareNegOne_single_one h a).symm

/-- **Dual-Number Isomorphism of `WittRing K` when `-1` is a Square**: Over a finite field $K$
with $2 \in K^\times$ and $-1 \in (K^\times)^2$, for any nonsquare $u \in K^\times$, sending
$c_0 + c_1 \varepsilon \mapsto c_0 \cdot 1 + c_1 \cdot \langle\langle u \rangle\rangle$ defines an
explicit ring isomorphism
$(\mathbb{Z}/2\mathbb{Z})[\varepsilon] / (\varepsilon^2) \simeq_{+\ast} W(K)$. -/
noncomputable def TauCeti.WittRing.dualNumberEquivOfNotIsSquare (h : IsSquare (-1 : K)) {u : Kˣ}
    (hu : ¬ IsSquare (u : K)) : DualNumber (ZMod 2) ≃+* WittRing K := by
  have hsc_ne : squareClass u ≠ 0 := by
    rw [Ne, squareClass_eq_zero_iff, ← Units.isSquare_coe_iff]; exact hu
  have hinl : ∀ r : ZMod 2, dualNumberToWittHom h u (TrivSqZeroExt.inl r) =
      zmodTwoToWittHom h r := fun r ↦ by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) r with rfl | rfl <;>
      simp [dualNumberToWittHom]
  have heps : dualNumberToWittHom h u DualNumber.eps = oneFoldPfisterClass u := by
    simp [dualNumberToWittHom]
  have hleft : Function.LeftInverse wittToDualNumberFun (dualNumberToWittHom h u) := fun z ↦ by
    have hz : z = TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inl z.snd * DualNumber.eps := by
      rw [TrivSqZeroExt.inl_mul_eq_smul, ← DualNumber.inr_eq_smul_eps,
        TrivSqZeroExt.inl_fst_add_inr_snd_eq]
    have hmap : dualNumberToWittHom h u z =
        zmodTwoToWittHom h z.fst + zmodTwoToWittHom h z.snd * oneFoldPfisterClass u := by
      conv_lhs => rw [hz]
      rw [map_add, map_mul, hinl, hinl, heps]
    rw [hmap]
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z.fst with hf | hf <;>
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z.snd with hs | hs
    · ext <;> simp [wittToDualNumberFun, hf, hs]
    · ext <;> simp [wittToDualNumberFun, hf, hs, hsc_ne]
    · ext <;> simp [wittToDualNumberFun, hf, hs]
    · ext <;> simp [wittToDualNumberFun, hf, hs, signedDiscr_one_add_oneFoldPfisterClass, hsc_ne]
  have hsurj : Function.Surjective (dualNumberToWittHom h u) := fun x ↦ by
    obtain ⟨a, rfl | rfl⟩ := exists_eq_oneFoldPfisterClass_or_add_one x
    · rcases squareClass_eq_zero_or_eq_of_not_isSquare hu (squareClass a) with ha | ha
      · exact ⟨0, by rw [map_zero, eq_comm, oneFoldPfisterClass_eq_zero_iff,
          ← squareClass_eq_zero_iff, ha]⟩
      · refine ⟨DualNumber.eps, ?_⟩
        rw [heps]; exact (WittRing.eq_iff_dimMod2_eq_and_signedDiscr_eq_of_finite _ _).mpr
          ⟨by simp, by simp [ha]⟩
    · rcases squareClass_eq_zero_or_eq_of_not_isSquare hu (squareClass a) with ha | ha
      · refine ⟨1, ?_⟩
        have ha0 : oneFoldPfisterClass a = 0 :=
          oneFoldPfisterClass_eq_zero_iff.mpr (squareClass_eq_zero_iff a |>.mp ha)
        rw [map_one, ha0, add_zero]
      · refine ⟨1 + DualNumber.eps, ?_⟩
        rw [map_add, map_one, heps]
        exact (WittRing.eq_iff_dimMod2_eq_and_signedDiscr_eq_of_finite _ _).mpr
          ⟨by simp, by simp [signedDiscr_one_add_oneFoldPfisterClass, ha]⟩
  exact
    { dualNumberToWittHom h u with
      toFun := dualNumberToWittHom h u
      invFun := wittToDualNumberFun
      left_inv := hleft
      right_inv := fun x ↦ by obtain ⟨z, rfl⟩ := hsurj x; rw [hleft z] }

/-- Evaluation of `dualNumberEquivOfNotIsSquare` on a scalar `TrivSqZeroExt.inl c`. -/
@[simp, grind =]
theorem TauCeti.WittRing.dualNumberEquivOfNotIsSquare_inl (h : IsSquare (-1 : K)) {u : Kˣ}
    (hu : ¬ IsSquare (u : K)) (c : ZMod 2) :
    WittRing.dualNumberEquivOfNotIsSquare h hu (TrivSqZeroExt.inl c) =
      if c = 0 then 0 else 1 := by
  change dualNumberToWittHom h u (TrivSqZeroExt.inl c) = _
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl <;>
    simp [dualNumberToWittHom]

/-- Evaluation of `dualNumberEquivOfNotIsSquare` on `DualNumber.eps`. -/
@[simp, grind =]
theorem TauCeti.WittRing.dualNumberEquivOfNotIsSquare_eps (h : IsSquare (-1 : K)) {u : Kˣ}
    (hu : ¬ IsSquare (u : K)) :
    WittRing.dualNumberEquivOfNotIsSquare h hu DualNumber.eps = oneFoldPfisterClass u := by
  change dualNumberToWittHom h u DualNumber.eps = oneFoldPfisterClass u
  simp [dualNumberToWittHom]

/-- Explicit expansion of `dualNumberEquivOfNotIsSquare` on any `z : DualNumber (ZMod 2)`. -/
theorem TauCeti.WittRing.dualNumberEquivOfNotIsSquare_def (h : IsSquare (-1 : K)) {u : Kˣ}
    (hu : ¬ IsSquare (u : K)) (z : DualNumber (ZMod 2)) :
    WittRing.dualNumberEquivOfNotIsSquare h hu z =
      (if z.fst = 0 then 0 else 1) +
        (if z.snd = 0 then 0 else 1) * oneFoldPfisterClass u := by
  have hz : z = TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inl z.snd * DualNumber.eps := by
    rw [TrivSqZeroExt.inl_mul_eq_smul, ← DualNumber.inr_eq_smul_eps,
      TrivSqZeroExt.inl_fst_add_inr_snd_eq]
  conv_lhs => rw [hz]
  rw [map_add, map_mul, WittRing.dualNumberEquivOfNotIsSquare_inl,
    WittRing.dualNumberEquivOfNotIsSquare_inl, WittRing.dualNumberEquivOfNotIsSquare_eps]

/-- Explicit formula for the inverse `(dualNumberEquivOfNotIsSquare h hu).symm` in terms of
`WittRing.dimMod2` and `WittRing.signedDiscr`. -/
@[simp]
theorem TauCeti.WittRing.dualNumberEquivOfNotIsSquare_symm_apply (h : IsSquare (-1 : K)) {u : Kˣ}
    (hu : ¬ IsSquare (u : K)) (x : WittRing K) :
    (WittRing.dualNumberEquivOfNotIsSquare h hu).symm x =
      TrivSqZeroExt.inl (WittRing.dimMod2 x) +
        @ite _ (WittRing.signedDiscr x = 0) (Classical.propDecidable _) 0 DualNumber.eps := by
  rfl

/-- Under `(dualNumberEquivOfNotIsSquare h hu).symm`, the one-fold Pfister class `⟨⟨u⟩⟩` maps to
`DualNumber.eps`. -/
theorem TauCeti.WittRing.dualNumberEquivOfNotIsSquare_symm_oneFoldPfisterClass
    (h : IsSquare (-1 : K)) {u : Kˣ} (hu : ¬ IsSquare (u : K)) :
    (WittRing.dualNumberEquivOfNotIsSquare h hu).symm (oneFoldPfisterClass u) =
      DualNumber.eps :=
  (WittRing.dualNumberEquivOfNotIsSquare h hu).symm_apply_eq.mpr
    (WittRing.dualNumberEquivOfNotIsSquare_eps h hu).symm

/-- Over any finite field $K$ with $2 \in K^\times$, $4 = 0$ in the Witt ring $W(K)$. -/
@[simp]
theorem TauCeti.WittRing.four_eq_zero_of_finite : (4 : WittRing K) = 0 := by
  rcases Ring.stufe_of_finite_eq_one_or_two (K := K) with ⟨hsq, _⟩ | ⟨_, hs⟩
  · rw [show (4 : WittRing K) = 2 * 2 by norm_num,
      WittRing.two_eq_zero_of_isSquare_neg_one hsq, zero_mul]
  · simpa using WittRing.two_pow_succ_nsmul_eq_zero_of_stufe_eq (k := 1) (by simpa using hs) 1

/-- Over a finite field $K$ with $2 \in K^\times$ and $-1 \notin (K^\times)^2$, the Witt ring
$W(K)$ has characteristic $4$. -/
theorem TauCeti.WittRing.charP_four_of_not_isSquare_neg_one (h : ¬ IsSquare (-1 : K)) :
    CharP (WittRing K) 4 := by
  have h4 : (4 : WittRing K) = 0 := WittRing.four_eq_zero_of_finite
  have h2 : (2 : WittRing K) ≠ 0 := WittRing.two_ne_zero_of_not_isSquare_neg_one h
  have h1 : (1 : WittRing K) ≠ 0 := fun h10 ↦ by simpa using congrArg WittRing.dimMod2 h10
  have h3 : (3 : WittRing K) ≠ 0 := fun h30 ↦ by
    have hd := congrArg WittRing.dimMod2 h30
    rw [show (3 : WittRing K) = 1 + 1 + 1 by norm_num, map_add, map_add, map_one, map_zero] at hd
    exact absurd hd (by decide)
  refine ⟨fun n ↦ ?_⟩
  have hmod : (n : WittRing K) = ((n % 4 : ℕ) : WittRing K) := by
    conv_lhs => rw [← Nat.div_add_mod n 4]
    simp [Nat.cast_add, Nat.cast_mul, h4]
  rw [hmod]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases hr : n % 4 <;> simp [Nat.dvd_iff_mod_eq_zero, hr, h1, h2, h3]

/-- Over a finite field $K$ with $2 \in K^\times$ and $-1 \notin (K^\times)^2$, the multiplicative
identity $1_{W(K)}$ has additive order $4$ in $W(K)$. -/
theorem TauCeti.WittRing.addOrderOf_one_of_not_isSquare_neg_one (h : ¬ IsSquare (-1 : K)) :
    addOrderOf (1 : WittRing K) = 4 :=
  CharP.eq (WittRing K) (CharP.addOrderOf_one (WittRing K))
    (WittRing.charP_four_of_not_isSquare_neg_one h)

private noncomputable def zmodFourToWittHom (h : ¬ IsSquare (-1 : K)) : ZMod 4 →+* WittRing K :=
  @ZMod.castHom 4 4 dvd_rfl (WittRing K) _ (WittRing.charP_four_of_not_isSquare_neg_one h)

/-- **`\mathbb{Z}/4\mathbb{Z}` Isomorphism of `WittRing K` when `-1` is a Nonsquare**: Over a
finite field $K$ with $2 \in K^\times$ and $-1 \notin (K^\times)^2$, the canonical integer quotient
homomorphism is a ring isomorphism $\mathbb{Z}/4\mathbb{Z} \simeq_{+\ast} W(K)$. -/
noncomputable def TauCeti.WittRing.zmodFourEquivOfNotIsSquareNegOne (h : ¬ IsSquare (-1 : K)) :
    ZMod 4 ≃+* WittRing K := by
  have hneg1 : ¬ IsSquare ((-1 : Kˣ) : K) := by simpa using h
  have hsc_ne : squareClass (-1 : Kˣ) ≠ 0 := by
    rw [Ne, squareClass_eq_zero_iff, ← Units.isSquare_coe_iff]; exact hneg1
  have hcast2 : zmodFourToWittHom h 2 = oneFoldPfisterClass (-1 : Kˣ) := by
    rw [show (2 : ZMod 4) = 1 + 1 by decide, map_add, map_one,
      oneFoldPfisterClass_neg_one, two_nsmul]
  have hcast3 : zmodFourToWittHom h 3 = 1 + oneFoldPfisterClass (-1 : Kˣ) := by
    rw [show (3 : ZMod 4) = 1 + 2 by decide, map_add, map_one, hcast2]
  have hleft : Function.LeftInverse wittToZModFourFun (zmodFourToWittHom h) := fun z ↦ by
    rw [← ZMod.natCast_zmod_val z]
    have hz := z.val_lt
    interval_cases z.val
    · simp [wittToZModFourFun]
    · simp [wittToZModFourFun]
    · simp [wittToZModFourFun, hcast2, hsc_ne]
    · simpa [wittToZModFourFun, hcast3, signedDiscr_one_add_oneFoldPfisterClass, hsc_ne] using
        (by decide : (1 : ZMod 4) + 2 = 3)
  have hsurj : Function.Surjective (zmodFourToWittHom h) := fun x ↦ by
    obtain ⟨a, rfl | rfl⟩ := exists_eq_oneFoldPfisterClass_or_add_one x
    · rcases squareClass_eq_zero_or_eq_of_not_isSquare hneg1 (squareClass a) with ha | ha
      · exact ⟨0, by rw [map_zero, eq_comm, oneFoldPfisterClass_eq_zero_iff,
          ← squareClass_eq_zero_iff, ha]⟩
      · refine ⟨2, ?_⟩
        rw [hcast2]; exact (WittRing.eq_iff_dimMod2_eq_and_signedDiscr_eq_of_finite _ _).mpr
          ⟨by simp, by simp [ha]⟩
    · rcases squareClass_eq_zero_or_eq_of_not_isSquare hneg1 (squareClass a) with ha | ha
      · refine ⟨1, ?_⟩
        have ha0 : oneFoldPfisterClass a = 0 :=
          oneFoldPfisterClass_eq_zero_iff.mpr (squareClass_eq_zero_iff a |>.mp ha)
        rw [map_one, ha0, add_zero]
      · refine ⟨3, ?_⟩
        rw [hcast3]
        exact (WittRing.eq_iff_dimMod2_eq_and_signedDiscr_eq_of_finite _ _).mpr
          ⟨by simp, by simp [signedDiscr_one_add_oneFoldPfisterClass, ha]⟩
  exact
    { zmodFourToWittHom h with
      toFun := zmodFourToWittHom h
      invFun := wittToZModFourFun
      left_inv := hleft
      right_inv := fun x ↦ by obtain ⟨z, rfl⟩ := hsurj x; rw [hleft z] }

/-- `zmodFourEquivOfNotIsSquareNegOne` commutes with natural-number casts. -/
theorem TauCeti.WittRing.zmodFourEquivOfNotIsSquareNegOne_natCast (h : ¬ IsSquare (-1 : K))
    (n : ℕ) :
    WittRing.zmodFourEquivOfNotIsSquareNegOne h (n : ZMod 4) = (n : WittRing K) :=
  map_natCast (zmodFourToWittHom h) n

/-- Explicit value of `zmodFourEquivOfNotIsSquareNegOne` on any `z : ZMod 4`. -/
theorem TauCeti.WittRing.zmodFourEquivOfNotIsSquareNegOne_def (h : ¬ IsSquare (-1 : K))
    (z : ZMod 4) :
    WittRing.zmodFourEquivOfNotIsSquareNegOne h z = (z.val : WittRing K) := by
  simpa only [ZMod.natCast_zmod_val] using
    WittRing.zmodFourEquivOfNotIsSquareNegOne_natCast h z.val

/-- Explicit formula for the inverse `(zmodFourEquivOfNotIsSquareNegOne h).symm` in terms of
`WittRing.dimMod2` and `WittRing.signedDiscr`. -/
@[simp]
theorem TauCeti.WittRing.zmodFourEquivOfNotIsSquareNegOne_symm_apply (h : ¬ IsSquare (-1 : K))
    (x : WittRing K) :
    (WittRing.zmodFourEquivOfNotIsSquareNegOne h).symm x =
      (if WittRing.dimMod2 x = 0 then 0 else 1) +
        @ite _ (WittRing.signedDiscr x = 0) (Classical.propDecidable _) 0 2 := by
  rfl

/-- Under `(zmodFourEquivOfNotIsSquareNegOne h).symm`, the one-fold Pfister class `⟨⟨-1⟩⟩` maps to
`2 : ZMod 4`. -/
theorem TauCeti.WittRing.zmodFourEquivOfNotIsSquareNegOne_symm_oneFoldPfisterClass_neg_one
    (h : ¬ IsSquare (-1 : K)) :
    (WittRing.zmodFourEquivOfNotIsSquareNegOne h).symm (oneFoldPfisterClass (-1 : Kˣ)) = 2 := by
  refine (WittRing.zmodFourEquivOfNotIsSquareNegOne h).symm_apply_eq.mpr ?_
  have h2 := WittRing.zmodFourEquivOfNotIsSquareNegOne_natCast h 2
  rw [Nat.cast_ofNat, Nat.cast_ofNat, WittRing.two_eq_oneFoldPfisterClass_neg_one] at h2
  exact h2.symm

end FiniteOddWittStructure

end FiniteFieldWittRing

/-! ### Non-vacuity and separating finite-field witnesses (`ZMod 3`, `ZMod 5`) -/

section ConcreteWitnesses

/-- Concrete ring isomorphism `WittRing (ZMod 3) ≃+* ZMod 4` ($3 \equiv 3 \pmod{4}$, so $-1$ is a
nonsquare in $\mathbb{F}_3$). -/
noncomputable def TauCeti.WittRing.zmodThreeEquivZModFour :
    let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
    WittRing (ZMod 3) ≃+* ZMod 4 :=
  let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
  (WittRing.zmodFourEquivOfNotIsSquareNegOne (K := ZMod 3) (by decide)).symm

/-- Definitional expansion of `TauCeti.WittRing.zmodThreeEquivZModFour`. -/
theorem TauCeti.WittRing.zmodThreeEquivZModFour_def :
    let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
    WittRing.zmodThreeEquivZModFour =
      (WittRing.zmodFourEquivOfNotIsSquareNegOne (K := ZMod 3) (by decide)).symm := by
  rfl

/-- Evaluation of `zmodThreeEquivZModFour.symm` on natural-number casts. -/
theorem TauCeti.WittRing.zmodThreeEquivZModFour_symm_natCast (n : ℕ) :
    let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
    WittRing.zmodThreeEquivZModFour.symm (n : ZMod 4) = (n : WittRing (ZMod 3)) :=
  let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
  WittRing.zmodFourEquivOfNotIsSquareNegOne_natCast (K := ZMod 3) (by decide) n

/-- Concrete ring isomorphism `WittRing (ZMod 5) ≃+* DualNumber (ZMod 2)` ($5 \equiv 1 \pmod{4}$,
so $-1 = 2^2$ is a square while $2$ is a nonsquare in $\mathbb{F}_5$). -/
noncomputable def TauCeti.WittRing.zmodFiveEquivDualNumberZModTwo :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Invertible (2 : ZMod 5) := ⟨3, by decide, by decide⟩
    WittRing (ZMod 5) ≃+* DualNumber (ZMod 2) :=
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Invertible (2 : ZMod 5) := ⟨3, by decide, by decide⟩
  (WittRing.dualNumberEquivOfNotIsSquare (K := ZMod 5) ⟨2, by decide⟩
    (u := Units.mk0 (2 : ZMod 5) (by decide))
    (by change ¬ IsSquare (2 : ZMod 5); decide)).symm

/-- Definitional expansion of `TauCeti.WittRing.zmodFiveEquivDualNumberZModTwo`. -/
theorem TauCeti.WittRing.zmodFiveEquivDualNumberZModTwo_def :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Invertible (2 : ZMod 5) := ⟨3, by decide, by decide⟩
    WittRing.zmodFiveEquivDualNumberZModTwo =
      (WittRing.dualNumberEquivOfNotIsSquare (K := ZMod 5) ⟨2, by decide⟩
        (u := Units.mk0 (2 : ZMod 5) (by decide))
        (by change ¬ IsSquare (2 : ZMod 5); decide)).symm := by
  rfl

/-- Evaluation of `zmodFiveEquivDualNumberZModTwo.symm` on `DualNumber.eps`. -/
@[simp]
theorem TauCeti.WittRing.zmodFiveEquivDualNumberZModTwo_symm_eps :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Invertible (2 : ZMod 5) := ⟨3, by decide, by decide⟩
    WittRing.zmodFiveEquivDualNumberZModTwo.symm DualNumber.eps =
      oneFoldPfisterClass (Units.mk0 (2 : ZMod 5) (by decide)) :=
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Invertible (2 : ZMod 5) := ⟨3, by decide, by decide⟩
  WittRing.dualNumberEquivOfNotIsSquare_eps (K := ZMod 5) ⟨2, by decide⟩
    (by change ¬ IsSquare (2 : ZMod 5); decide)

/-- Separating witness: `WittRing (ZMod 3)` and `WittRing (ZMod 5)` both have cardinality $4$, yet
they are not ring-isomorphic because $2 \neq 0$ in `WittRing (ZMod 3)` whereas $2 = 0$ in
`WittRing (ZMod 5)`. -/
theorem TauCeti.WittRing.not_nonempty_ringEquiv_zmod_three_zmod_five :
    let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Invertible (2 : ZMod 5) := ⟨3, by decide, by decide⟩
    ¬ Nonempty (WittRing (ZMod 3) ≃+* WittRing (ZMod 5)) := by
  intro _ _ _
  rintro ⟨e⟩
  have h2_five : (2 : WittRing (ZMod 5)) = 0 :=
    WittRing.two_eq_zero_of_isSquare_neg_one ⟨2, by decide⟩
  have h2_three : (2 : WittRing (ZMod 3)) ≠ 0 :=
    WittRing.two_ne_zero_of_not_isSquare_neg_one (by decide)
  exact h2_three (e.injective (by rw [map_ofNat, map_zero, h2_five]))

end ConcreteWitnesses

end
