/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.AsymptoticRigidity.Nilprogression
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Prod

import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Schreier

/-!
# Lower Central Series Factor Ranks and Bass–Guivarc'h Step Sums

This module develops the rational torsion-free rank API for abelian and commutative groups, the
lower central series factor quotients $\gamma_k(G) / \gamma_{k+1}(G)$, the Bass–Guivarc'h
homogeneous step-rank sum
$D_{\mathrm{BG}}(G, s) = \sum_{k=1}^s k \cdot \mathrm{rk}_0(\gamma_k(G)/\gamma_{k+1}(G))$, the
canonical bi-multiplicative commutator pairing on lower central factors, concrete evaluations
including $\mathrm{Heis}(\mathbb{Z})$ ($D_{\mathrm{BG}} = 4$), and the unconditional low-degree
nilpotent algebraic structure theorems up to the sharp threshold $D_{\mathrm{BG}}(G, s) \le 3$,
all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.AddCommGroup.torsionFreeRank`, `PaperLib.AddCommGroup.ratTensorFinIntEquiv`,
  `PaperLib.AddCommGroup.torsionFreeRank_eq_of_injective_of_nsmul_mem`:
  rational torsion-free rank $\dim_{\mathbb{Q}}(\mathbb{Q} \otimes_{\mathbb{Z}} A)$ and
  finite-cokernel invariance.
* `PaperLib.Group.mulTorsionFreeRank`,
  `PaperLib.Group.mulTorsionFreeRank_eq_of_injective_of_finite_quotient`,
  `PaperLib.Group.exists_mulEquiv_pi_int_prod_finite`,
  `PaperLib.Group.finite_iff_mulTorsionFreeRank_eq_zero`,
  `PaperLib.Group.finite_of_forall_pow_eq_one_of_commGroup`: multiplicative torsion-free rank and
  calibrated structure theorem for finitely generated commutative groups.
* `PaperLib.Group.LowerCentralFactor`, `PaperLib.Group.commGroupLowerCentralFactor`,
  `PaperLib.Group.lowerCentralSubgroupEquiv`, `PaperLib.Group.LowerCentralFactor.mapEquiv`,
  `PaperLib.Group.lowerCentralFactorRank`, `PaperLib.Group.bassGuivarchStepSum`,
  `PaperLib.Group.bassGuivarchNilpotentDegree`,
  `PaperLib.Group.lowerCentralFactorOneEquivOfCommGroup`,
  `PaperLib.Group.bassGuivarchStepSum_heisenbergGroup_int`,
  `PaperLib.Group.bassGuivarchNilpotentDegree_heisenbergGroup_int`: lower central factor quotients,
  Bass–Guivarc'h step sums, and concrete degree computations.
* `PaperLib.Group.lowerCentralRightHom`, `PaperLib.Group.lowerCentralPairing`,
  `PaperLib.Group.closure_range_lowerCentralPairing`, `PaperLib.Group.fg_lowerCentralFactor`,
  `PaperLib.Group.finite_lowerCentralFactor_succ_of_finite`,
  `PaperLib.Group.finite_lowerCentralFactor_of_ge`,
  `PaperLib.Group.finite_lowerCentralFactor_two_of_rank_one_le_one`: bi-multiplicative commutator
  pairing and finiteness propagation along the lower central series.
* `PaperLib.Subgroup.finiteIndex_map_subtype`,
  `PaperLib.Group.finite_lowerCentralSeriesOne_of_forall_finite_factor`,
  `PaperLib.Group.finite_of_isNilpotentOfStep_of_bassGuivarchStepSum_eq_zero`,
  `PaperLib.Group.finite_lowerCentralSeriesOne_two_of_bassGuivarchStepSum_le_three`,
  `PaperLib.Group.finite_lowerCentralSeriesOne_two_of_bassGuivarchStepSum_le_two`,
  `PaperLib.Group.lowerCentralFactorRank_one_eq_bassGuivarchStepSum_of_le_three`,
  `PaperLib.Group.infinite_lowerCentralSeriesOne_two_heisenbergGroup_int`,
  `PaperLib.Group.pow_conj_eq_comm_pow_mul_of_mem_center`,
  `PaperLib.Group.finiteIndex_center_of_comm_mem_center_and_pow_eq_one`,
  `PaperLib.Group.exists_finiteIndex_mulEquiv_pi_int_of_finite_lowerCentralSeriesOne_two`,
  `PaperLib.Group.exists_finiteIndex_mulEquiv_pi_int_of_bassGuivarchStepSum_le_three`: sharp
  low-degree ($D \le 3$) finite-commutator and virtual $\mathbb{Z}^{r_1(G)}$ structure theorems.

## References

* H. Bass, *The Degree of Polynomial Growth of Finitely Generated Nilpotent Groups*,
  Proc. London Math. Soc. (3) **25** (1972), 603–614, doi:10.1112/plms/s3-25.4.603.
* Y. Guivarc'h, *Croissance polynomiale et périodes des fonctions harmoniques*,
  Bull. Soc. Math. France **101** (1973), 333–379, doi:10.24033/bsmf.1764.
* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics,
  vol. 80, Springer-Verlag, New York, 1996, doi:10.1007/978-1-4419-8594-1.
* T. Tao, *Hilbert's Fifth Problem and Related Topics*, Graduate Studies in Mathematics, vol. 153,
  Amer. Math. Soc., Providence, RI, 2014, doi:10.1090/gsm/153.
-/

public section

namespace PaperLib

/-! ### Rational Torsion-Free Rank for Abelian and Commutative Groups -/

section TorsionFreeRank
open scoped TensorProduct

namespace AddCommGroup

/-- The rational torsion-free rank
$\mathrm{rk}_0(A) = \dim_{\mathbb{Q}}(\mathbb{Q} \otimes_{\mathbb{Z}} A)$ of an additive
commutative group `A`. -/
@[expose] noncomputable def torsionFreeRank (A : Type*) [AddCommGroup A] : ℕ :=
  Module.finrank ℚ (ℚ ⊗[ℤ] A)

/-- Definitional unfolding of `PaperLib.AddCommGroup.torsionFreeRank`. -/
theorem torsionFreeRank_def (A : Type*) [AddCommGroup A] :
    torsionFreeRank A = Module.finrank ℚ (ℚ ⊗[ℤ] A) := by
  rw [torsionFreeRank]

/-- Additive group isomorphism invariance of `PaperLib.AddCommGroup.torsionFreeRank`. -/
theorem torsionFreeRank_congr {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    torsionFreeRank A = torsionFreeRank B :=
  LinearEquiv.finrank_eq
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ) e.toIntLinearEquiv)

/-- If `A` is a torsion additive commutative group (`IsAddTorsion`), then $\mathbb{Q}
\otimes_{\mathbb{Z}} A$ is a subsingleton. -/
theorem subsingleton_ratTensor_of_isAddTorsion {A : Type*} [AddCommGroup A]
    (htor : IsAddTorsion A) : Subsingleton (ℚ ⊗[ℤ] A) := by
  refine (subsingleton_iff_forall_eq 0).mpr fun z ↦
    TensorProduct.inductionOn z (fun q a ↦ ?_) (fun _ _ ihx ihy ↦ by rw [ihx, ihy, add_zero])
  obtain ⟨n, hn_pos, hna⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (htor a)
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  calc q ⊗ₜ[ℤ] a = ((q / (n : ℚ)) * (n : ℚ)) ⊗ₜ[ℤ] a := by rw [div_mul_cancel₀ q hn_ne]
    _ = ((n : ℤ) • (q / (n : ℚ))) ⊗ₜ[ℤ] a := by simp [zsmul_eq_mul, mul_comm]
    _ = (q / (n : ℚ)) ⊗ₜ[ℤ] ((n : ℤ) • a) := TensorProduct.smul_tmul (n : ℤ) _ a
    _ = 0 := by rw [natCast_zsmul, hna, TensorProduct.tmul_zero]

/-- Every torsion abelian group `A` satisfies $\mathrm{rk}_0(A) = 0$. -/
theorem torsionFreeRank_eq_zero_of_isAddTorsion {A : Type*} [AddCommGroup A]
    (htor : IsAddTorsion A) : torsionFreeRank A = 0 := by
  have : Subsingleton (ℚ ⊗[ℤ] A) := subsingleton_ratTensor_of_isAddTorsion htor
  exact Module.finrank_zero_of_subsingleton

/-- Every finite abelian group `A` has torsion-free rank `0`. -/
@[simp] theorem torsionFreeRank_eq_zero_of_finite (A : Type*) [AddCommGroup A] [Finite A] :
    torsionFreeRank A = 0 :=
  torsionFreeRank_eq_zero_of_isAddTorsion isAddTorsion_of_finite

/-- Taking the direct product with a finite abelian group preserves
`PaperLib.AddCommGroup.torsionFreeRank`. -/
theorem torsionFreeRank_prod_of_finite_right (A B : Type*) [AddCommGroup A] [AddCommGroup B]
    [Finite B] : torsionFreeRank (A × B) = torsionFreeRank A := by
  have : Subsingleton (ℚ ⊗[ℤ] B) :=
    subsingleton_ratTensor_of_isAddTorsion isAddTorsion_of_finite
  let e₂ : ((ℚ ⊗[ℤ] A) × (ℚ ⊗[ℤ] B)) ≃ₗ[ℚ] ℚ ⊗[ℤ] A :=
    { toFun := Prod.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun x ↦ (x, 0), left_inv := fun ⟨_, y⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 y)
      right_inv := fun _ ↦ rfl }
  exact LinearEquiv.finrank_eq ((TensorProduct.prodRight ℤ ℚ ℚ A B).trans e₂)

private def finSuccSplitLinearEquiv (r : ℕ) :
    (Fin (r + 1) → ℤ) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ)) where
  toFun f := (f 0, Fin.tail f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := Fin.cons p.1 p.2
  left_inv f := Fin.cons_self_tail f
  right_inv := fun ⟨_, _⟩ ↦ by simp

private theorem finSuccSplitLinearEquiv_apply (r : ℕ) (f : Fin (r + 1) → ℤ) :
    finSuccSplitLinearEquiv r f = (f 0, Fin.tail f) := rfl

private theorem finSuccSplitLinearEquiv_symm_apply (r : ℕ) (p : ℤ × (Fin r → ℤ)) :
    (finSuccSplitLinearEquiv r).symm p = Fin.cons p.1 p.2 := rfl

/-- Canonical $\mathbb{Q}$-linear isomorphism
$\mathbb{Q} \otimes_{\mathbb{Z}} \mathbb{Z}^r \simeq_{\mathbb{Q}} \mathbb{Q}^r$. -/
noncomputable def ratTensorFinIntEquiv : (r : ℕ) → (ℚ ⊗[ℤ] (Fin r → ℤ)) ≃ₗ[ℚ] (Fin r → ℚ)
  | 0 =>
    have : Subsingleton (ℚ ⊗[ℤ] (Fin 0 → ℤ)) :=
      subsingleton_ratTensor_of_isAddTorsion isAddTorsion_of_finite
    { toFun := fun _ ↦ Fin.elim0, map_add' := fun _ _ ↦ Subsingleton.elim _ _
      map_smul' := fun _ _ ↦ Subsingleton.elim _ _, invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ Subsingleton.elim _ _ }
  | r + 1 =>
    let mergeQ : (ℚ × (Fin r → ℚ)) ≃ₗ[ℚ] (Fin (r + 1) → ℚ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
        map_smul' := fun _ ⟨_, _⟩ ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
        invFun := fun f ↦ (f 0, Fin.tail f), left_inv := fun ⟨_, _⟩ ↦ by simp
        right_inv := fun f ↦ Fin.cons_self_tail f }
    ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ)
        (finSuccSplitLinearEquiv r)).trans
      (TensorProduct.prodRight ℤ ℚ ℚ ℤ (Fin r → ℤ))).trans
      (((TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ).prodCongr
        (ratTensorFinIntEquiv r)).trans mergeQ)

/-- Coordinate evaluation of `PaperLib.AddCommGroup.ratTensorFinIntEquiv` on a pure tensor. -/
@[simp] theorem ratTensorFinIntEquiv_tmul_apply (r : ℕ) (q : ℚ) (f : Fin r → ℤ) (i : Fin r) :
    ratTensorFinIntEquiv r (q ⊗ₜ[ℤ] f) i = q * (f i : ℚ) := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [ratTensorFinIntEquiv, finSuccSplitLinearEquiv_apply, mul_comm]
    · rw [show f j.succ = Fin.tail f j from rfl]
      simpa [ratTensorFinIntEquiv, finSuccSplitLinearEquiv_apply] using ih (Fin.tail f) j

/-- The free abelian group $\mathbb{Z}^r$ has rational torsion-free rank `r`. -/
@[simp] theorem torsionFreeRank_pi_int (r : ℕ) : torsionFreeRank (Fin r → ℤ) = r := by
  rw [torsionFreeRank_def, LinearEquiv.finrank_eq (ratTensorFinIntEquiv r), Module.finrank_fin_fun]

/-- The infinite cyclic group $\mathbb{Z}$ has rational torsion-free rank `1`. -/
@[simp] theorem torsionFreeRank_int : torsionFreeRank ℤ = 1 := by
  rw [torsionFreeRank_def, LinearEquiv.finrank_eq (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ),
    Module.finrank_self]

/-- If $f \colon A \to+ B$ is injective and every $m \cdot b$ ($m > 0$) lies in the image of $f$,
then $A$ and $B$ have the same rational torsion-free rank. -/
theorem torsionFreeRank_eq_of_injective_of_nsmul_mem {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Injective f) {m : ℕ} (hm : 0 < m)
    (hsurj : ∀ b : B, ∃ a : A, f a = m • b) : torsionFreeRank A = torsionFreeRank B := by
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let aOf : B → A := fun b ↦ (hsurj b).choose
  have haOf_spec : ∀ b : B, f (aOf b) = m • b := fun b ↦ (hsurj b).choose_spec
  have haOf_add : ∀ b₁ b₂ : B, aOf (b₁ + b₂) = aOf b₁ + aOf b₂ := fun b₁ b₂ ↦ hf <| by
    rw [haOf_spec, map_add, haOf_spec, haOf_spec, smul_add]
  have haOf_apply : ∀ a : A, aOf (f a) = m • a := fun a ↦ hf <| by rw [haOf_spec, map_nsmul]
  let invAdd : B →+ (ℚ ⊗[ℤ] A) :=
    { toFun := fun b ↦ (m : ℚ)⁻¹ ⊗ₜ[ℤ] aOf b
      map_zero' := by
        rw [show aOf 0 = 0 from hf (by rw [haOf_spec, smul_zero, map_zero]),
          TensorProduct.tmul_zero]
      map_add' := fun b₁ b₂ ↦ by rw [haOf_add, TensorProduct.tmul_add] }
  let fwd : (ℚ ⊗[ℤ] A) →ₗ[ℚ] (ℚ ⊗[ℤ] B) :=
    TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℚ →ₗ[ℚ] ℚ) f.toIntLinearMap
  let bwd : (ℚ ⊗[ℤ] B) →ₗ[ℚ] (ℚ ⊗[ℤ] A) := TensorProduct.AlgebraTensorModule.lift
    { toFun := fun q ↦ q • invAdd.toIntLinearMap
      map_add' := fun _ _ ↦ by ext b; simp [add_smul]
      map_smul' := fun _ _ ↦ by ext b; simp [mul_smul] }
  have hleft : ∀ x : ℚ ⊗[ℤ] A, bwd (fwd x) = x := fun x ↦
    TensorProduct.inductionOn x (fun q a ↦ by
      simp only [fwd, bwd, TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_coe, id_eq,
        AddMonoidHom.coe_toIntLinearMap, TensorProduct.AlgebraTensorModule.lift_tmul]
      change q • ((m : ℚ)⁻¹ ⊗ₜ[ℤ] aOf (f a)) = q ⊗ₜ[ℤ] a
      rw [haOf_apply, ← natCast_zsmul, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul',
        zsmul_eq_mul, smul_eq_mul, Int.cast_natCast, mul_inv_cancel₀ hm_ne, mul_one])
      (fun _ _ hu hv ↦ by rw [map_add, map_add, hu, hv])
  have hright : ∀ y : ℚ ⊗[ℤ] B, fwd (bwd y) = y := fun y ↦
    TensorProduct.inductionOn y (fun q b ↦ by
      simp only [bwd, TensorProduct.AlgebraTensorModule.lift_tmul]
      change fwd (q • ((m : ℚ)⁻¹ ⊗ₜ[ℤ] aOf b)) = q ⊗ₜ[ℤ] b
      rw [map_smul]
      simp only [fwd, TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_coe, id_eq,
        AddMonoidHom.coe_toIntLinearMap, haOf_spec]
      rw [← natCast_zsmul, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', zsmul_eq_mul,
        smul_eq_mul, Int.cast_natCast, mul_inv_cancel₀ hm_ne, mul_one])
      (fun _ _ hu hv ↦ by rw [map_add, map_add, hu, hv])
  exact LinearEquiv.finrank_eq
    (LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hright) (LinearMap.ext hleft))

end AddCommGroup

namespace Group

/-- Multiplicative rational torsion-free rank
$\mathrm{rk}_0(Q) = \dim_{\mathbb{Q}}(\mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{Additive}(Q))$ of a
commutative group `Q`. -/
@[expose] noncomputable def mulTorsionFreeRank (Q : Type*) [CommGroup Q] : ℕ :=
  AddCommGroup.torsionFreeRank (Additive Q)

/-- Definitional unfolding of `PaperLib.Group.mulTorsionFreeRank`. -/
theorem mulTorsionFreeRank_def (Q : Type*) [CommGroup Q] :
    mulTorsionFreeRank Q = Module.finrank ℚ (ℚ ⊗[ℤ] Additive Q) := by
  rw [mulTorsionFreeRank, AddCommGroup.torsionFreeRank_def]

/-- Group isomorphism invariance of `PaperLib.Group.mulTorsionFreeRank`. -/
theorem mulTorsionFreeRank_congr {Q₁ Q₂ : Type*} [CommGroup Q₁] [CommGroup Q₂] (e : Q₁ ≃* Q₂) :
    mulTorsionFreeRank Q₁ = mulTorsionFreeRank Q₂ :=
  AddCommGroup.torsionFreeRank_congr (MulEquiv.toAdditive e)

/-- Every finite commutative group `Q` has multiplicative torsion-free rank `0`. -/
@[simp] theorem mulTorsionFreeRank_eq_zero_of_finite (Q : Type*) [CommGroup Q] [Finite Q] :
    mulTorsionFreeRank Q = 0 :=
  AddCommGroup.torsionFreeRank_eq_zero_of_finite (Additive Q)

/-- The $r$-fold product of `Multiplicative ℤ` over `Fin r` has multiplicative torsion-free rank
`r`. -/
@[simp] theorem mulTorsionFreeRank_pi_multiplicative_int (r : ℕ) :
    mulTorsionFreeRank (Fin r → Multiplicative ℤ) = r := by
  have e : Additive (Fin r → Multiplicative ℤ) ≃+ (Fin r → ℤ) :=
    (AddEquiv.piAdditive fun _ : Fin r ↦ Multiplicative ℤ).trans
      ((AddEquiv.additiveMultiplicative ℤ).arrowCongr (Equiv.refl (Fin r)))
  rw [mulTorsionFreeRank, AddCommGroup.torsionFreeRank_congr e,
    AddCommGroup.torsionFreeRank_pi_int]

/-- The infinite cyclic group `Multiplicative ℤ` has multiplicative torsion-free rank `1`. -/
@[simp] theorem mulTorsionFreeRank_multiplicative_int :
    mulTorsionFreeRank (Multiplicative ℤ) = 1 := by
  rw [mulTorsionFreeRank, AddCommGroup.torsionFreeRank_congr (AddEquiv.additiveMultiplicative ℤ),
    AddCommGroup.torsionFreeRank_int]

/-- An injective homomorphism $\varphi \colon H \to^* Q$ between commutative groups whose cokernel
$Q / \mathrm{im}(\varphi)$ is finite preserves `PaperLib.Group.mulTorsionFreeRank`. -/
theorem mulTorsionFreeRank_eq_of_injective_of_finite_quotient {H Q : Type*} [CommGroup H]
    [CommGroup Q] (φ : H →* Q) (hφ : Function.Injective φ) [Finite (Q ⧸ φ.range)] :
    mulTorsionFreeRank H = mulTorsionFreeRank Q := by
  let m : ℕ := Nat.card (Q ⧸ φ.range)
  refine AddCommGroup.torsionFreeRank_eq_of_injective_of_nsmul_mem (MonoidHom.toAdditive φ) hφ
    (Nat.card_pos (α := Q ⧸ φ.range)) fun b ↦ ?_
  have hmem : (Additive.toMul b) ^ m ∈ φ.range := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]; exact pow_card_eq_one'
  rcases hmem with ⟨a, ha⟩
  exact ⟨Additive.ofMul a, Additive.toMul.injective (by simpa [toMul_nsmul] using ha)⟩

/-- Structure theorem calibrated by `PaperLib.Group.mulTorsionFreeRank`: every finitely generated
commutative group `Q` decomposes as $\mathbb{Z}^{\mathrm{rk}_0(Q)} \times T$ for a finite
commutative group `T` in `Type`. -/
theorem exists_mulEquiv_pi_int_prod_finite (Q : Type*) [CommGroup Q] [Group.FG Q] :
    ∃ (T : Type) (_ : CommGroup T) (_ : Finite T),
      Nonempty (Q ≃* (Fin (mulTorsionFreeRank Q) → Multiplicative ℤ) × T) := by
  have : AddGroup.FG (Additive Q) := AddGroup.fg_iff_mul_fg.mpr inferInstance
  obtain ⟨n, ι, fι, p, hp, e, ⟨f⟩⟩ :=
    _root_.AddCommGroup.equiv_free_prod_directSum_zmod (Additive Q)
  have hne : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  let T_add : Type := DirectSum ι fun i ↦ ZMod (p i ^ e i)
  have hfinT : Finite T_add := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  let f_pi : Additive Q ≃+ (Fin n → ℤ) × T_add :=
    f.trans (Finsupp.addEquivFunOnFinite.prodCongr (AddEquiv.refl T_add))
  have hrk : mulTorsionFreeRank Q = n := by
    rw [mulTorsionFreeRank, AddCommGroup.torsionFreeRank_congr f_pi,
      AddCommGroup.torsionFreeRank_prod_of_finite_right, AddCommGroup.torsionFreeRank_pi_int]
  subst hrk
  let T : Type := Multiplicative T_add
  have : Finite T := Finite.of_equiv T_add Multiplicative.ofAdd
  let g_free : Multiplicative (Fin (mulTorsionFreeRank Q) → ℤ) ≃*
      (Fin (mulTorsionFreeRank Q) → Multiplicative ℤ) := MulEquiv.piMultiplicative fun _ ↦ ℤ
  exact ⟨T, inferInstance, inferInstance, ⟨(MulEquiv.toAdditive.symm f_pi).trans
    ((MulEquiv.prodMultiplicative _ _).trans (g_free.prodCongr (MulEquiv.refl T)))⟩⟩

/-- A finitely generated commutative group `Q` is finite iff
`PaperLib.Group.mulTorsionFreeRank Q = 0`. -/
theorem finite_iff_mulTorsionFreeRank_eq_zero (Q : Type*) [CommGroup Q] [Group.FG Q] :
    Finite Q ↔ mulTorsionFreeRank Q = 0 := by
  refine ⟨fun _ ↦ mulTorsionFreeRank_eq_zero_of_finite Q, fun h0 ↦ ?_⟩
  obtain ⟨T, _, _, ⟨e⟩⟩ := exists_mulEquiv_pi_int_prod_finite Q
  rw [h0] at e; exact Finite.of_equiv _ e.symm.toEquiv

/-- Every finitely generated commutative group of bounded positive exponent $m > 0$ is finite. -/
theorem finite_of_forall_pow_eq_one_of_commGroup {Q : Type*} [CommGroup Q] [Group.FG Q] {m : ℕ}
    (hm : 0 < m) (hexp : ∀ x : Q, x ^ m = 1) : Finite Q :=
  (finite_iff_mulTorsionFreeRank_eq_zero Q).mpr
    (AddCommGroup.torsionFreeRank_eq_zero_of_isAddTorsion fun a ↦
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm,
        Additive.toMul.injective (by simpa [toMul_nsmul] using hexp (Additive.toMul a))⟩)

end Group
end TorsionFreeRank

/-! ### Lower Central Factors and Bass–Guivarc'h Step Sums -/

section LowerCentralFactor
open _root_.Group
open scoped commutatorElement

namespace Group

/-- The $k$-th lower central series factor quotient $\gamma_k(G) / \gamma_{k+1}(G)$ of a group
`G`. -/
abbrev LowerCentralFactor (G : Type*) [Group G] (k : ℕ) : Type _ :=
  ↥(lowerCentralSeriesOne G k) ⧸
    (lowerCentralSeriesOne G (k + 1)).subgroupOf (lowerCentralSeriesOne G k)

/-- Canonical commutative group structure on $\gamma_k(G) / \gamma_{k+1}(G)$. -/
@[instance_reducible]
scoped instance commGroupLowerCentralFactor (G : Type*) [Group G] (k : ℕ) :
    CommGroup (LowerCentralFactor G k) :=
  { (inferInstance : Group (LowerCentralFactor G k)) with
    mul_comm := by
      rintro ⟨x⟩ ⟨y⟩; apply QuotientGroup.eq.mpr
      simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
      cases k with
      | zero => exact mem_lowerCentralSeriesOne_one _
      | succ m =>
        have hmem : ⁅(y⁻¹ : G), (x⁻¹ : G)⁆ ∈ lowerCentralSeriesOne G (m + 1 + 1) := by
          rw [lowerCentralSeriesOne_succ_eq_commutator G (Nat.succ_pos m)]
          exact Subgroup.commutator_mem_commutator (inv_mem y.property) (Subgroup.mem_top _)
        simpa [commutatorElement_def, mul_assoc] using hmem }

/-- Isomorphism $\gamma_k(G) \simeq^* \gamma_k(H)$ induced by $e \colon G \simeq^* H$. -/
@[expose] def lowerCentralSubgroupEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (k : ℕ) :
    ↥(lowerCentralSeriesOne G k) ≃* ↥(lowerCentralSeriesOne H k) :=
  (e.subgroupMap (lowerCentralSeriesOne G k)).trans
    (MulEquiv.subgroupCongr (map_lowerCentralSeriesOne_eq_of_surjective (f := e.toMonoidHom)
      e.surjective k))

/-- Underlying value of `PaperLib.Group.lowerCentralSubgroupEquiv` under coercion to `H`. -/
@[simp] theorem coe_lowerCentralSubgroupEquiv_apply {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (k : ℕ) (x : ↥(lowerCentralSeriesOne G k)) : ↑(lowerCentralSubgroupEquiv e k x) = e x := rfl

/-- The inverse of `PaperLib.Group.lowerCentralSubgroupEquiv e k` is
`PaperLib.Group.lowerCentralSubgroupEquiv e.symm k`. -/
@[simp] theorem lowerCentralSubgroupEquiv_symm {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (k : ℕ) : (lowerCentralSubgroupEquiv e k).symm = lowerCentralSubgroupEquiv e.symm k := by
  ext x : 1; refine (lowerCentralSubgroupEquiv e k).symm_apply_eq.mpr ?_; ext; simp

/-- Functorial isomorphism $\gamma_k(G)/\gamma_{k+1}(G) \simeq^* \gamma_k(H)/\gamma_{k+1}(H)$
induced by $e \colon G \simeq^* H$. -/
def LowerCentralFactor.mapEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (k : ℕ) :
    LowerCentralFactor G k ≃* LowerCentralFactor H k :=
  QuotientGroup.congr
    ((lowerCentralSeriesOne G (k + 1)).subgroupOf (lowerCentralSeriesOne G k))
    ((lowerCentralSeriesOne H (k + 1)).subgroupOf (lowerCentralSeriesOne H k))
    (lowerCentralSubgroupEquiv e k) <| by
      have hmap_succ :
          (lowerCentralSeriesOne G (k + 1)).map e.toMonoidHom = lowerCentralSeriesOne H (k + 1) :=
        map_lowerCentralSeriesOne_eq_of_surjective (f := e.toMonoidHom) e.surjective (k + 1)
      ext ⟨y, hy⟩; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
      constructor
      · rintro ⟨⟨x, _⟩, hx1, hxy⟩
        have heq : e x = y := Subtype.ext_iff.mp hxy
        rw [← heq, ← hmap_succ]; exact ⟨x, hx1, rfl⟩
      · intro hy1; rw [← hmap_succ] at hy1; rcases hy1 with ⟨x, hx1, rfl⟩
        exact ⟨⟨x, lowerCentralSeriesOne_antitone G (Nat.le_succ k) hx1⟩, hx1, Subtype.ext rfl⟩

/-- Evaluation of `PaperLib.Group.LowerCentralFactor.mapEquiv` on a coset representative. -/
theorem LowerCentralFactor.mapEquiv_mk {G H : Type*} [Group G] [Group H] (e : G ≃* H) (k : ℕ)
    (x : ↥(lowerCentralSeriesOne G k)) :
    LowerCentralFactor.mapEquiv e k (QuotientGroup.mk x) =
      QuotientGroup.mk (lowerCentralSubgroupEquiv e k x) := by
  rw [LowerCentralFactor.mapEquiv]; rfl

/-- The inverse of `PaperLib.Group.LowerCentralFactor.mapEquiv e k` is
`PaperLib.Group.LowerCentralFactor.mapEquiv e.symm k`. -/
@[simp] theorem LowerCentralFactor.mapEquiv_symm {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (k : ℕ) : (LowerCentralFactor.mapEquiv e k).symm = LowerCentralFactor.mapEquiv e.symm k := by
  refine MulEquiv.ext fun q ↦ QuotientGroup.induction_on q fun x ↦
    (LowerCentralFactor.mapEquiv e k).symm_apply_eq.mpr ?_
  rw [LowerCentralFactor.mapEquiv_mk, LowerCentralFactor.mapEquiv_mk,
    ← lowerCentralSubgroupEquiv_symm, MulEquiv.apply_symm_apply]

/-- The rational torsion-free rank $\mathrm{rk}_0(\gamma_k(G) / \gamma_{k+1}(G))$ of the $k$-th
lower central series factor of `G`. -/
@[expose] noncomputable def lowerCentralFactorRank (G : Type*) [Group G] (k : ℕ) : ℕ :=
  mulTorsionFreeRank (LowerCentralFactor G k)

/-- Definitional unfolding of `PaperLib.Group.lowerCentralFactorRank`. -/
theorem lowerCentralFactorRank_def (G : Type*) [Group G] (k : ℕ) :
    lowerCentralFactorRank G k = mulTorsionFreeRank (LowerCentralFactor G k) := by
  rw [lowerCentralFactorRank]

/-- Group isomorphism invariance of `PaperLib.Group.lowerCentralFactorRank`. -/
theorem lowerCentralFactorRank_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) (k : ℕ) :
    lowerCentralFactorRank G k = lowerCentralFactorRank H k :=
  mulTorsionFreeRank_congr (LowerCentralFactor.mapEquiv e k)

/-- If $\gamma_k(G) = \bot$, then `PaperLib.Group.lowerCentralFactorRank G k = 0`. -/
theorem lowerCentralFactorRank_eq_zero_of_eq_bot {G : Type*} [Group G] {k : ℕ}
    (hbot : lowerCentralSeriesOne G k = ⊥) : lowerCentralFactorRank G k = 0 := by
  have : Subsingleton ↥(lowerCentralSeriesOne G k) := by rw [hbot]; infer_instance
  have : Finite (LowerCentralFactor G k) := inferInstance
  exact mulTorsionFreeRank_eq_zero_of_finite (LowerCentralFactor G k)

/-- The step-$s$ Bass–Guivarc'h homogeneous rank sum
$D_{\mathrm{BG}}(G, s) = \sum_{k=1}^s k \cdot \mathrm{rk}_0(\gamma_k(G) / \gamma_{k+1}(G))$. -/
noncomputable def bassGuivarchStepSum (G : Type*) [Group G] (s : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 s, k * lowerCentralFactorRank G k

/-- Definitional unfolding of `PaperLib.Group.bassGuivarchStepSum`. -/
theorem bassGuivarchStepSum_def (G : Type*) [Group G] (s : ℕ) :
    bassGuivarchStepSum G s = ∑ k ∈ Finset.Icc 1 s, k * lowerCentralFactorRank G k := by
  rw [bassGuivarchStepSum]

/-- Intrinsic Bass–Guivarc'h degree $D_{\mathrm{BG}}(G)$ of a group `G`, evaluated at its
nilpotency class `Group.nilpotencyClass G`. -/
noncomputable def bassGuivarchNilpotentDegree (G : Type*) [Group G] : ℕ :=
  bassGuivarchStepSum G (Group.nilpotencyClass G)

/-- Definitional unfolding of `PaperLib.Group.bassGuivarchNilpotentDegree`. -/
theorem bassGuivarchNilpotentDegree_def (G : Type*) [Group G] :
    bassGuivarchNilpotentDegree G = bassGuivarchStepSum G (Group.nilpotencyClass G) := by
  rw [bassGuivarchNilpotentDegree]

/-- Group isomorphism invariance of `PaperLib.Group.bassGuivarchStepSum`. -/
theorem bassGuivarchStepSum_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) (s : ℕ) :
    bassGuivarchStepSum G s = bassGuivarchStepSum H s :=
  Finset.sum_congr rfl fun k _ ↦ by rw [lowerCentralFactorRank_congr e k]

/-- Step-independence of `PaperLib.Group.bassGuivarchStepSum` for step-`s` and step-`t` nilpotent
`G`. -/
theorem bassGuivarchStepSum_eq_of_isNilpotentOfStep {G : Type*} [Group G] {s t : ℕ}
    (hs : IsNilpotentOfStep G s) (ht : IsNilpotentOfStep G t) :
    bassGuivarchStepSum G s = bassGuivarchStepSum G t := by
  have heq : ∀ u v : ℕ, u ≤ v → IsNilpotentOfStep G u →
      bassGuivarchStepSum G u = bassGuivarchStepSum G v := fun u v huv hu ↦
    Finset.sum_subset (Finset.Icc_subset_Icc_right huv) fun k hk hku ↦ by
      have hgt : u + 1 ≤ k := by rw [Finset.mem_Icc] at hk hku; omega
      rw [lowerCentralFactorRank_eq_zero_of_eq_bot
        (eq_bot_iff.mpr ((lowerCentralSeriesOne_antitone G hgt).trans hu.le)), mul_zero]
  rcases le_total s t with hst | hts
  · exact heq s t hst hs
  · exact (heq t s hts ht).symm

/-- Whenever `G` is nilpotent of step at most `s`, `PaperLib.Group.bassGuivarchStepSum G s` agrees
with `PaperLib.Group.bassGuivarchNilpotentDegree G`. -/
theorem bassGuivarchStepSum_eq_bassGuivarchNilpotentDegree {G : Type*} [Group G] {s : ℕ}
    (hs : IsNilpotentOfStep G s) : bassGuivarchStepSum G s = bassGuivarchNilpotentDegree G := by
  have : IsNilpotent G := hs.isNilpotent
  exact bassGuivarchStepSum_eq_of_isNilpotentOfStep hs
    ((isNilpotentOfStep_iff_lowerCentralSeries_eq_bot G (Group.nilpotencyClass G)).mpr
      Subgroup.lowerCentralSeries_nilpotencyClass)

/-- Every finite group `G` has Bass–Guivarc'h step sum `0` for every $s \in \mathbb{N}$. -/
@[simp] theorem bassGuivarchStepSum_eq_zero_of_finite (G : Type*) [Group G] [Finite G] (s : ℕ) :
    bassGuivarchStepSum G s = 0 :=
  Finset.sum_eq_zero fun k _ ↦ by
    rw [lowerCentralFactorRank_def, mulTorsionFreeRank_eq_zero_of_finite, mul_zero]

/-- Every finite group `G` has Bass–Guivarc'h nilpotent degree `0`. -/
@[simp] theorem bassGuivarchNilpotentDegree_eq_zero_of_finite (G : Type*) [Group G] [Finite G] :
    bassGuivarchNilpotentDegree G = 0 :=
  bassGuivarchStepSum_eq_zero_of_finite G (Group.nilpotencyClass G)

/-- For a commutative group `G`, $\gamma_1(G) / \gamma_2(G)$ is canonically isomorphic to `G`. -/
noncomputable def lowerCentralFactorOneEquivOfCommGroup (G : Type*) [CommGroup G] :
    LowerCentralFactor G 1 ≃* G :=
  (QuotientGroup.quotientMulEquivOfEq (by
      have h2 : lowerCentralSeriesOne G 2 = ⊥ :=
        isNilpotentOfStep_iff.mp (isNilpotentOfStep_one_of_commGroup G)
      ext ⟨x, _⟩
      rw [Subgroup.mem_subgroupOf, h2, Subgroup.mem_bot, MonoidHom.mem_ker,
        Subgroup.coe_subtype])).trans
    (QuotientGroup.quotientKerEquivOfSurjective (lowerCentralSeriesOne G 1).subtype
      fun g ↦ ⟨⟨g, mem_lowerCentralSeriesOne_one g⟩, rfl⟩)

/-- Evaluation of `PaperLib.Group.lowerCentralFactorOneEquivOfCommGroup` on a coset
representative. -/
theorem lowerCentralFactorOneEquivOfCommGroup_mk {G : Type*} [CommGroup G]
    (x : ↥(lowerCentralSeriesOne G 1)) :
    lowerCentralFactorOneEquivOfCommGroup G (QuotientGroup.mk x) = ↑x := by
  rw [lowerCentralFactorOneEquivOfCommGroup]; rfl

/-- Inverse evaluation of `PaperLib.Group.lowerCentralFactorOneEquivOfCommGroup` on an element of
`G`. -/
@[simp] theorem lowerCentralFactorOneEquivOfCommGroup_symm_apply {G : Type*} [CommGroup G]
    (g : G) :
    (lowerCentralFactorOneEquivOfCommGroup G).symm g =
      QuotientGroup.mk ⟨g, mem_lowerCentralSeriesOne_one g⟩ :=
  (lowerCentralFactorOneEquivOfCommGroup G).symm_apply_eq.mpr rfl

/-- For any commutative group `G`, `bassGuivarchStepSum G 1 = mulTorsionFreeRank G`. -/
theorem bassGuivarchStepSum_one_of_commGroup (G : Type*) [CommGroup G] :
    bassGuivarchStepSum G 1 = mulTorsionFreeRank G := by
  rw [bassGuivarchStepSum_def, Finset.Icc_self, Finset.sum_singleton, one_mul,
    lowerCentralFactorRank_def,
    mulTorsionFreeRank_congr (lowerCentralFactorOneEquivOfCommGroup G)]

/-- `Fin r → Multiplicative ℤ` has step-`1` Bass–Guivarc'h sum `r`. -/
@[simp] theorem bassGuivarchStepSum_pi_multiplicative_int (r : ℕ) :
    bassGuivarchStepSum (Fin r → Multiplicative ℤ) 1 = r := by
  rw [bassGuivarchStepSum_one_of_commGroup, mulTorsionFreeRank_pi_multiplicative_int]

/-- `Fin r → Multiplicative ℤ` has Bass–Guivarc'h nilpotent degree `r`. -/
@[simp] theorem bassGuivarchNilpotentDegree_pi_multiplicative_int (r : ℕ) :
    bassGuivarchNilpotentDegree (Fin r → Multiplicative ℤ) = r := by
  rw [← bassGuivarchStepSum_eq_bassGuivarchNilpotentDegree
      (isNilpotentOfStep_one_of_commGroup (Fin r → Multiplicative ℤ)),
    bassGuivarchStepSum_pi_multiplicative_int]

/-- `Multiplicative ℤ` has Bass–Guivarc'h nilpotent degree `1`. -/
@[simp] theorem bassGuivarchNilpotentDegree_multiplicative_int :
    bassGuivarchNilpotentDegree (Multiplicative ℤ) = 1 := by
  rw [← bassGuivarchStepSum_eq_bassGuivarchNilpotentDegree
      (isNilpotentOfStep_one_of_commGroup (Multiplicative ℤ)),
    bassGuivarchStepSum_one_of_commGroup, mulTorsionFreeRank_multiplicative_int]

/-- First lower central factor rank of `TauCeti.HeisenbergGroup ℤ` equals `2`. -/
@[simp] theorem lowerCentralFactorRank_heisenbergGroup_int_one :
    lowerCentralFactorRank (TauCeti.HeisenbergGroup ℤ) 1 = 2 := by
  let H := TauCeti.HeisenbergGroup ℤ
  let φ : ↥(lowerCentralSeriesOne H 1) →* (Fin 2 → Multiplicative ℤ) :=
    { toFun := fun a i ↦ Fin.cases (Multiplicative.ofAdd a.val.x)
        (fun _ ↦ Multiplicative.ofAdd a.val.y) i
      map_one' := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
      map_mul' := fun _ _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
  have hφ0 : ∀ a, φ a 0 = Multiplicative.ofAdd a.val.x := fun _ ↦ rfl
  have hφ1 : ∀ a, φ a 1 = Multiplicative.ofAdd a.val.y := fun _ ↦ rfl
  have hsurj : Function.Surjective φ := fun f ↦
    ⟨⟨⟨Multiplicative.toAdd (f 0), Multiplicative.toAdd (f 1), 0⟩,
      mem_lowerCentralSeriesOne_one _⟩,
      funext fun i ↦ Fin.cases rfl (fun j ↦ by rw [Fin.eq_zero j]; rfl) i⟩
  have hker : (lowerCentralSeriesOne H 2).subgroupOf (lowerCentralSeriesOne H 1) = φ.ker := by
    ext ⟨a, ha⟩
    rw [Subgroup.mem_subgroupOf, lowerCentralSeriesOne_two_eq_commutator,
      TauCeti.HeisenbergGroup.commutator_eq_zAxis, TauCeti.HeisenbergGroup.mem_zAxis_iff,
      MonoidHom.mem_ker, funext_iff]
    refine ⟨fun ⟨hx, hy⟩ i ↦ Fin.cases (by rw [hφ0, hx]; rfl)
        (fun j ↦ by rw [Fin.eq_zero j, show (0 : Fin 1).succ = (1 : Fin 2) from rfl, hφ1, hy]; rfl)
        i,
      fun h ↦ ⟨Multiplicative.ofAdd.injective (hφ0 ⟨a, ha⟩ ▸ h 0),
        Multiplicative.ofAdd.injective (hφ1 ⟨a, ha⟩ ▸ h 1)⟩⟩
  rw [lowerCentralFactorRank_def, mulTorsionFreeRank_congr
      ((QuotientGroup.quotientMulEquivOfEq hker).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)),
    mulTorsionFreeRank_pi_multiplicative_int]

/-- Second lower central factor rank of `TauCeti.HeisenbergGroup ℤ` equals `1`. -/
@[simp] theorem lowerCentralFactorRank_heisenbergGroup_int_two :
    lowerCentralFactorRank (TauCeti.HeisenbergGroup ℤ) 2 = 1 := by
  let H := TauCeti.HeisenbergGroup ℤ
  have h2 : lowerCentralSeriesOne H 2 = TauCeti.HeisenbergGroup.zAxis :=
    (lowerCentralSeriesOne_two_eq_commutator H).trans TauCeti.HeisenbergGroup.commutator_eq_zAxis
  have h3 : lowerCentralSeriesOne H 3 = ⊥ :=
    isNilpotentOfStep_iff.mp (isNilpotentOfStep_two_heisenbergGroup ℤ)
  let ψ : ↥(lowerCentralSeriesOne H 2) →* Multiplicative ℤ :=
    { toFun := fun a ↦ Multiplicative.ofAdd a.val.z, map_one' := rfl
      map_mul' := fun a b ↦ by
        have ha : a.val.x = 0 ∧ a.val.y = 0 :=
            TauCeti.HeisenbergGroup.mem_zAxis_iff.mp (h2 ▸ a.property)
        change Multiplicative.ofAdd (a.val.z + b.val.z + a.val.x * b.val.y) =
          Multiplicative.ofAdd (a.val.z + b.val.z)
        rw [ha.1, zero_mul, add_zero] }
  have hsurj : Function.Surjective ψ := fun m ↦
    ⟨⟨⟨0, 0, Multiplicative.toAdd m⟩,
      h2.symm ▸ TauCeti.HeisenbergGroup.mem_zAxis_iff.mpr ⟨rfl, rfl⟩⟩, rfl⟩
  have hker : (lowerCentralSeriesOne H 3).subgroupOf (lowerCentralSeriesOne H 2) = ψ.ker := by
    ext ⟨a, ha⟩
    have hax : a.x = 0 ∧ a.y = 0 := TauCeti.HeisenbergGroup.mem_zAxis_iff.mp (h2 ▸ ha)
    simp only [Subgroup.mem_subgroupOf, h3, Subgroup.mem_bot, MonoidHom.mem_ker]
    refine ⟨fun h1 ↦ by change Multiplicative.ofAdd a.z = 1; rw [h1]; rfl,
      fun hz ↦ TauCeti.HeisenbergGroup.ext hax.1 hax.2 (Multiplicative.ofAdd.injective hz)⟩
  rw [lowerCentralFactorRank_def, mulTorsionFreeRank_congr
      ((QuotientGroup.quotientMulEquivOfEq hker).trans
        (QuotientGroup.quotientKerEquivOfSurjective ψ hsurj)),
    mulTorsionFreeRank_multiplicative_int]

/-- Non-abelian step-`2` witness: `TauCeti.HeisenbergGroup ℤ` has step-`2` Bass–Guivarc'h sum
$1 \cdot 2 + 2 \cdot 1 = 4$. -/
@[simp] theorem bassGuivarchStepSum_heisenbergGroup_int :
    bassGuivarchStepSum (TauCeti.HeisenbergGroup ℤ) 2 = 4 := by
  rw [bassGuivarchStepSum_def, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
    Finset.sum_pair (by decide), lowerCentralFactorRank_heisenbergGroup_int_one,
    lowerCentralFactorRank_heisenbergGroup_int_two]

/-- Non-abelian step-`2` witness: `TauCeti.HeisenbergGroup ℤ` has Bass–Guivarc'h degree `4`. -/
@[simp] theorem bassGuivarchNilpotentDegree_heisenbergGroup_int :
    bassGuivarchNilpotentDegree (TauCeti.HeisenbergGroup ℤ) = 4 := by
  rw [← bassGuivarchStepSum_eq_bassGuivarchNilpotentDegree
      (isNilpotentOfStep_two_heisenbergGroup ℤ),
    bassGuivarchStepSum_heisenbergGroup_int]

end Group
end LowerCentralFactor

/-! ### Bi-Multiplicative Commutator Pairing on Lower Central Factors -/

section LowerCentralCommutatorPairing
open _root_.Group
open scoped commutatorElement

namespace Group
variable {G : Type*} [Group G]

/-- Commutator membership $[a, y] \in \gamma_{k+1}(G)$ for $a \in G$ and $y \in \gamma_k(G)$. -/
theorem comm_mem_lowerCentralSeriesOne_succ {k : ℕ} (a : G) {y : G}
    (hy : y ∈ lowerCentralSeriesOne G k) : ⁅a, y⁆ ∈ lowerCentralSeriesOne G (k + 1) := by
  have hle := commutator_lowerCentralSeriesOne_le G 1 k
  rw [Nat.add_comm 1 k] at hle
  exact hle (Subgroup.commutator_mem_commutator (mem_lowerCentralSeriesOne_one a) hy)

/-- Right-multiplicativity of $[a, -]$ modulo $\gamma_{k+2}(G)$ on elements of $\gamma_k(G)$
($k \ge 1$). -/
theorem comm_mul_right_rel_lowerCentralSeriesOne {k : ℕ} (hk : 1 ≤ k) (a : G) {y₁ y₂ : G}
    (hy₁ : y₁ ∈ lowerCentralSeriesOne G k) (hy₂ : y₂ ∈ lowerCentralSeriesOne G k) :
    (⁅a, y₁ * y₂⁆)⁻¹ * (⁅a, y₁⁆ * ⁅a, y₂⁆) ∈ lowerCentralSeriesOne G (k + 2) := by
  have hid : (⁅a, y₁ * y₂⁆)⁻¹ * (⁅a, y₁⁆ * ⁅a, y₂⁆) = ⁅y₁, (⁅a, y₂⁆)⁻¹⁆ := by
    simp [commutatorElement_def, mul_assoc]
  rw [hid]
  have hle := commutator_lowerCentralSeriesOne_le G 1 (k + 1)
  rw [show 1 + (k + 1) = k + 2 by omega] at hle
  exact hle (Subgroup.commutator_mem_commutator (lowerCentralSeriesOne_antitone G hk hy₁)
    (inv_mem (comm_mem_lowerCentralSeriesOne_succ a hy₂)))

/-- Left-multiplicativity of $[-, y]$ modulo $\gamma_{k+2}(G)$ for $y \in \gamma_k(G)$. -/
theorem comm_mul_left_rel_lowerCentralSeriesOne {k : ℕ} (a₁ a₂ : G) {y : G}
    (hy : y ∈ lowerCentralSeriesOne G k) :
    (⁅a₁ * a₂, y⁆)⁻¹ * (⁅a₂, y⁆ * ⁅a₁, y⁆) ∈ lowerCentralSeriesOne G (k + 2) := by
  have hid : (⁅a₁ * a₂, y⁆)⁻¹ * (⁅a₂, y⁆ * ⁅a₁, y⁆) =
      (⁅a₁, y⁆)⁻¹ * ⁅a₁, (⁅a₂, y⁆)⁻¹⁆ * (⁅a₁, y⁆)⁻¹⁻¹ := by
    simp [commutatorElement_def, mul_assoc]
  rw [hid]
  have hle := commutator_lowerCentralSeriesOne_le G 1 (k + 1)
  rw [show 1 + (k + 1) = k + 2 by omega] at hle
  exact (instNormalLowerCentralSeriesOne G (k + 2)).conj_mem _
    (hle (Subgroup.commutator_mem_commutator (mem_lowerCentralSeriesOne_one a₁)
      (inv_mem (comm_mem_lowerCentralSeriesOne_succ a₂ hy)))) (⁅a₁, y⁆)⁻¹

/-- Right-hand commutator homomorphism
$\gamma_k(G)/\gamma_{k+1}(G) \to \gamma_{k+1}(G)/\gamma_{k+2}(G)$ induced by $y \mapsto [a, y]$ for
fixed $a \in G$ and $k \ge 1$. -/
def lowerCentralRightHom {k : ℕ} (hk : 1 ≤ k) (a : G) :
    LowerCentralFactor G k →* LowerCentralFactor G (k + 1) :=
  QuotientGroup.lift ((lowerCentralSeriesOne G (k + 1)).subgroupOf (lowerCentralSeriesOne G k))
    { toFun := fun y ↦
        QuotientGroup.mk ⟨⁅a, (y : G)⁆, comm_mem_lowerCentralSeriesOne_succ a y.property⟩
      map_one' := by
        rw [show (⟨⁅a, (1 : ↥(lowerCentralSeriesOne G k))⁆,
            comm_mem_lowerCentralSeriesOne_succ a (1 : ↥(lowerCentralSeriesOne G k)).property⟩ :
            ↥(lowerCentralSeriesOne G (k + 1))) = 1 from
              Subtype.ext (commutatorElement_one_right a),
          QuotientGroup.mk_one]
      map_mul' := fun y₁ y₂ ↦ QuotientGroup.eq.mpr
        (comm_mul_right_rel_lowerCentralSeriesOne hk a y₁.property y₂.property) }
    (fun y hy ↦ by
      apply QuotientGroup.eq.mpr
      rw [Subgroup.mem_subgroupOf] at hy ⊢
      rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_one, mul_one]
      exact inv_mem (comm_mem_lowerCentralSeriesOne_succ a hy))

/-- Evaluation of `PaperLib.Group.lowerCentralRightHom` on a coset representative. -/
theorem lowerCentralRightHom_mk {k : ℕ} (hk : 1 ≤ k) (a : G) (y : ↥(lowerCentralSeriesOne G k)) :
    lowerCentralRightHom hk a (QuotientGroup.mk y) =
      QuotientGroup.mk ⟨⁅a, y.val⁆, comm_mem_lowerCentralSeriesOne_succ a y.property⟩ :=
  QuotientGroup.lift_mk _ _ y

variable (G) in
/-- Canonical bi-multiplicative commutator pairing
$(G / \gamma_2(G)) \to \mathrm{Hom}(\gamma_k(G)/\gamma_{k+1}(G), \gamma_{k+1}(G)/\gamma_{k+2}(G))$
for $k \ge 1$. -/
def lowerCentralPairing {k : ℕ} (hk : 1 ≤ k) :
    LowerCentralFactor G 1 →* (LowerCentralFactor G k →* LowerCentralFactor G (k + 1)) :=
  QuotientGroup.lift ((lowerCentralSeriesOne G 2).subgroupOf (lowerCentralSeriesOne G 1))
    { toFun := fun x ↦ lowerCentralRightHom hk (x : G)
      map_one' := MonoidHom.ext fun q ↦ QuotientGroup.induction_on q fun y ↦ by
        rw [lowerCentralRightHom_mk, MonoidHom.one_apply,
          show (⟨⁅((1 : ↥(lowerCentralSeriesOne G 1)) : G), y.val⁆,
              comm_mem_lowerCentralSeriesOne_succ _ y.property⟩ : ↥(lowerCentralSeriesOne G (k +
                  1))) = 1
            from Subtype.ext (commutatorElement_one_left y.val),
          QuotientGroup.mk_one]
      map_mul' := fun x₁ x₂ ↦ MonoidHom.ext fun q ↦ QuotientGroup.induction_on q fun y ↦ by
        rw [MonoidHom.mul_apply, mul_comm (lowerCentralRightHom hk (x₁ : G) _),
          Subgroup.coe_mul, lowerCentralRightHom_mk, lowerCentralRightHom_mk,
          lowerCentralRightHom_mk, ← QuotientGroup.mk_mul]
        exact QuotientGroup.eq.mpr (comm_mul_left_rel_lowerCentralSeriesOne (x₁ : G)
            (x₂ : G) y.property) }
    (fun x hx ↦ by
      rw [Subgroup.mem_subgroupOf] at hx
      refine MonoidHom.ext fun q ↦ QuotientGroup.induction_on q fun y ↦ ?_
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, lowerCentralRightHom_mk, MonoidHom.one_apply]
      apply QuotientGroup.eq.mpr
      rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_one, mul_one]
      have hle := commutator_lowerCentralSeriesOne_le G 2 k
      rw [Nat.add_comm 2 k] at hle
      exact inv_mem (hle (Subgroup.commutator_mem_commutator hx y.property)))

/-- Evaluation of `PaperLib.Group.lowerCentralPairing` on coset representatives. -/
theorem lowerCentralPairing_mk_mk {k : ℕ} (hk : 1 ≤ k) (x : ↥(lowerCentralSeriesOne G 1))
    (y : ↥(lowerCentralSeriesOne G k)) :
    lowerCentralPairing G hk (QuotientGroup.mk x) (QuotientGroup.mk y) =
      QuotientGroup.mk ⟨⁅x.val, y.val⁆, comm_mem_lowerCentralSeriesOne_succ x.val y.property⟩ :=
  (DFunLike.congr_fun (QuotientGroup.lift_mk _ _ x) (QuotientGroup.mk y)).trans
    (lowerCentralRightHom_mk hk x.val y)

/-- Self-pairing vanishing $B(u, u) = 1$ for $u \in G / \gamma_2(G)$ under
`PaperLib.Group.lowerCentralPairing`. -/
@[simp] theorem lowerCentralPairing_one_self (u : LowerCentralFactor G 1) :
    lowerCentralPairing G le_rfl u u = 1 :=
  QuotientGroup.induction_on u fun x ↦ by
    rw [lowerCentralPairing_mk_mk,
      show (⟨⁅x.val, x.val⁆, comm_mem_lowerCentralSeriesOne_succ x.val x.property⟩ :
          ↥(lowerCentralSeriesOne G 2)) = 1 from Subtype.ext (commutatorElement_self x.val),
      QuotientGroup.mk_one]

/-- The subgroup generated by all commutator pairing values $B(u, v)$ equals the full factor
$\gamma_{k+1}(G) / \gamma_{k+2}(G)$ ($k \ge 1$). -/
theorem closure_range_lowerCentralPairing {k : ℕ} (hk : 1 ≤ k) :
    Subgroup.closure
      {w : LowerCentralFactor G (k + 1) |
        ∃ (u : LowerCentralFactor G 1) (v : LowerCentralFactor G k),
          lowerCentralPairing G hk u v = w} = ⊤ := by
  refine top_unique fun q _ ↦ QuotientGroup.induction_on q fun ⟨g, hg⟩ ↦ ?_
  have hg' : g ∈ ⁅lowerCentralSeriesOne G k, (⊤ : Subgroup G)⁆ := by
    rwa [← lowerCentralSeriesOne_succ_eq_commutator G hk]
  refine Subgroup.closure_induction (p := fun g hg_mem ↦
      (QuotientGroup.mk ⟨g, by rwa [lowerCentralSeriesOne_succ_eq_commutator G hk]⟩ :
        LowerCentralFactor G (k + 1)) ∈ _)
    (fun z hz ↦ ?_) (one_mem _) (fun _ _ _ _ iha ihb ↦ mul_mem iha ihb)
    (fun _ _ iha ↦ inv_mem iha) hg'
  rcases hz with ⟨y, hy, a, -, rfl⟩
  let ux : ↥(lowerCentralSeriesOne G 1) := ⟨a, mem_lowerCentralSeriesOne_one a⟩
  let vy : ↥(lowerCentralSeriesOne G k) := ⟨y, hy⟩
  have heq : (QuotientGroup.mk ⟨⁅y, a⁆, by
        rw [lowerCentralSeriesOne_succ_eq_commutator G hk]
        exact Subgroup.commutator_mem_commutator hy (Subgroup.mem_top a)⟩ :
      LowerCentralFactor G (k + 1)) =
    (lowerCentralPairing G hk (QuotientGroup.mk ux) (QuotientGroup.mk vy))⁻¹ := by
    rw [lowerCentralPairing_mk_mk, ← QuotientGroup.mk_inv]
    apply QuotientGroup.eq.mpr
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv,
      show (⁅y, a⁆)⁻¹ * (⁅(ux : G), (vy : G)⁆)⁻¹ = 1 by simp [ux, vy, commutatorElement_def,
        mul_assoc]]
    exact one_mem _
  rw [heq]; exact inv_mem (Subgroup.subset_closure ⟨QuotientGroup.mk ux, QuotientGroup.mk vy, rfl⟩)

section FG
variable [Group.FG G]

variable (G) in
/-- For every finitely generated group `G` and every $k \ge 1$, the lower central series factor
$\gamma_k(G) / \gamma_{k+1}(G)$ is finitely generated. -/
theorem fg_lowerCentralFactor : ∀ {k : ℕ}, 1 ≤ k → Group.FG (LowerCentralFactor G k)
  | 0, hk => absurd hk (Nat.not_succ_le_zero 0)
  | 1, _ => by
    let φ : G →* LowerCentralFactor G 1 :=
      (QuotientGroup.mk' _).comp
        { toFun := fun g ↦ ⟨g, mem_lowerCentralSeriesOne_one g⟩
          map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    exact Group.fg_of_surjective (f := φ) fun q ↦ QuotientGroup.induction_on q fun ⟨g, _⟩ ↦ ⟨g, rfl⟩
  | m + 1 + 1, _ => by
    have hk : 1 ≤ m + 1 := Nat.succ_pos m
    have hfg1 : Group.FG (LowerCentralFactor G 1) := fg_lowerCentralFactor le_rfl
    have hfgk : Group.FG (LowerCentralFactor G (m + 1)) := fg_lowerCentralFactor hk
    classical
    obtain ⟨_, S₁, -, hS₁⟩ := Group.fg_iff'.mp hfg1
    obtain ⟨_, Sₖ, -, hSₖ⟩ := Group.fg_iff'.mp hfgk
    let B := lowerCentralPairing G hk
    let S_next : Finset (LowerCentralFactor G (m + 1 + 1)) :=
      (S₁ ×ˢ Sₖ).image fun p ↦ B p.1 p.2
    refine Group.fg_iff'.mpr ⟨S_next.card, S_next, rfl, top_unique ?_⟩
    rw [← closure_range_lowerCentralPairing hk, Subgroup.closure_le]
    rintro _ ⟨u, v, rfl⟩
    let H := Subgroup.closure (S_next : Set (LowerCentralFactor G (m + 1 + 1)))
    have hv_fixed : ∀ s₁ ∈ S₁, B s₁ v ∈ H := fun s₁ hs₁ ↦
      (show (⊤ : Subgroup (LowerCentralFactor G (m + 1))) ≤ H.comap (B s₁) by
        rw [← hSₖ, Subgroup.closure_le]; intro s₂ hs₂
        exact Subgroup.subset_closure (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨(s₁, s₂), Finset.mem_product.mpr ⟨hs₁, hs₂⟩, rfl⟩))) trivial
    exact (show (⊤ : Subgroup (LowerCentralFactor G 1)) ≤ H.comap ((MonoidHom.eval v).comp B) by
      rw [← hS₁, Subgroup.closure_le]; exact hv_fixed) trivial

/-- If `G` is finitely generated and every pairing value $B(u, v) \in
\gamma_{k+1}(G)/\gamma_{k+2}(G)$ has exponent dividing $m > 0$, then
$\gamma_{k+1}(G)/\gamma_{k+2}(G)$ is finite. -/
theorem finite_lowerCentralFactor_succ_of_forall_pow_eq_one {k m : ℕ} (hk : 1 ≤ k) (hm : 0 < m)
    (hgen : ∀ (u : LowerCentralFactor G 1) (v : LowerCentralFactor G k),
      (lowerCentralPairing G hk u v) ^ m = 1) : Finite (LowerCentralFactor G (k + 1)) := by
  have : Group.FG (LowerCentralFactor G (k + 1)) := fg_lowerCentralFactor G (by omega)
  let φ : LowerCentralFactor G (k + 1) →* LowerCentralFactor G (k + 1) :=
    ⟨⟨fun w ↦ w ^ m, one_pow m⟩, fun x y ↦ mul_pow x y m⟩
  have htop : (⊤ : Subgroup (LowerCentralFactor G (k + 1))) ≤ φ.ker := by
    rw [← closure_range_lowerCentralPairing hk, Subgroup.closure_le]
    rintro _ ⟨u, v, rfl⟩; exact hgen u v
  exact finite_of_forall_pow_eq_one_of_commGroup hm fun w ↦ htop trivial

/-- If `G` is finitely generated and $\gamma_k(G) / \gamma_{k+1}(G)$ is finite ($k \ge 1$), then
$\gamma_{k+1}(G) / \gamma_{k+2}(G)$ is also finite. -/
theorem finite_lowerCentralFactor_succ_of_finite {k : ℕ} (hk : 1 ≤ k)
    [Finite (LowerCentralFactor G k)] : Finite (LowerCentralFactor G (k + 1)) :=
  finite_lowerCentralFactor_succ_of_forall_pow_eq_one hk
    (Nat.card_pos (α := LowerCentralFactor G k)) fun _ _ ↦ by
      rw [← map_pow, pow_card_eq_one', map_one]

/-- If `G` is finitely generated and $\gamma_j(G) / \gamma_{j+1}(G)$ is finite ($1 \le j \le k$),
then $\gamma_k(G) / \gamma_{k+1}(G)$ is finite. -/
theorem finite_lowerCentralFactor_of_ge {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k)
    (hfin : Finite (LowerCentralFactor G j)) : Finite (LowerCentralFactor G k) := by
  induction k, hjk using Nat.le_induction with
  | base => exact hfin
  | succ n hjn _ => exact finite_lowerCentralFactor_succ_of_finite (hj.trans hjn)

/-- If `G` is finitely generated and $\mathrm{rk}_0(G / \gamma_2(G)) \le 1$, then
$\gamma_2(G) / \gamma_3(G)$ is finite because $[z, z] = 1$ kills the infinite cyclic summand of
$G / \gamma_2(G)$ under `PaperLib.Group.lowerCentralPairing`. -/
theorem finite_lowerCentralFactor_two_of_rank_one_le_one (hrk : lowerCentralFactorRank G 1 ≤ 1) :
    Finite (LowerCentralFactor G 2) := by
  have : Group.FG (LowerCentralFactor G 1) := fg_lowerCentralFactor G le_rfl
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hrk with h0 | h1
  · have : Finite (LowerCentralFactor G 1) :=
      (finite_iff_mulTorsionFreeRank_eq_zero (LowerCentralFactor G 1)).mpr h0
    exact finite_lowerCentralFactor_succ_of_finite le_rfl
  · obtain ⟨T, _, _, ⟨e⟩⟩ := exists_mulEquiv_pi_int_prod_finite (LowerCentralFactor G 1)
    have h1' : mulTorsionFreeRank (LowerCentralFactor G 1) = 1 := h1
    rw [h1'] at e
    let z : LowerCentralFactor G 1 := e.symm (fun _ ↦ Multiplicative.ofAdd 1, 1)
    let ι : T →* LowerCentralFactor G 1 :=
      e.symm.toMonoidHom.comp (MonoidHom.inr (Fin 1 → Multiplicative ℤ) T)
    let m : ℕ := Nat.card T
    have hdecomp : ∀ u : LowerCentralFactor G 1, ∃ (a : ℤ) (t : T), u = z ^ a * ι t := fun u ↦ by
      refine ⟨Multiplicative.toAdd ((e u).1 0), (e u).2, e.injective ?_⟩
      refine Prod.ext (funext fun i ↦ ?_) (by simp [z, ι])
      rw [Fin.eq_zero i]; exact Multiplicative.toAdd.injective (by simp [z, ι])
    refine finite_lowerCentralFactor_succ_of_forall_pow_eq_one le_rfl (Nat.card_pos (α := T))
      fun u v ↦ ?_
    obtain ⟨a, t₁, rfl⟩ := hdecomp u; obtain ⟨b, t₂, rfl⟩ := hdecomp v
    let B := lowerCentralPairing G le_rfl
    have ht_pow : ∀ t : T, (ι t) ^ m = 1 := fun t ↦ by rw [← map_pow, pow_card_eq_one', map_one]
    have hB_za_zb : B (z ^ a) (z ^ b) = 1 := by
      rw [map_zpow (B (z ^ a)), map_zpow B, MonoidHom.zpow_apply, lowerCentralPairing_one_self,
        one_zpow, one_zpow]
    have hB_t_zb : (B (ι t₁) (z ^ b)) ^ m = 1 := by
      change ((MonoidHom.eval (z ^ b)).comp B) (ι t₁) ^ m = 1
      rw [← map_pow, ht_pow, map_one]
    have hexpand : B (z ^ a * ι t₁) (z ^ b * ι t₂) =
        B (z ^ a) (z ^ b) * (B (ι t₁) (z ^ b) * (B (z ^ a) (ι t₂) * B (ι t₁) (ι t₂))) := by
      rw [map_mul (B (z ^ a * ι t₁)), map_mul B, MonoidHom.mul_apply, MonoidHom.mul_apply,
        mul_assoc]
    rw [hexpand, hB_za_zb, one_mul, mul_pow, mul_pow, hB_t_zb, ← map_pow (B (z ^ a)),
      ← map_pow (B (ι t₁)), ht_pow, map_one, map_one, mul_one, one_mul]

end FG
end Group
end LowerCentralCommutatorPairing

/-! ### Low-Degree Nilpotent Algebraic Structure and Virtual Free Abelian Splitting -/

section VirtualFreeAbelianStructure
open _root_.Group
open scoped commutatorElement

/-- Pushing forward a finite-index subgroup `K ≤ H` along the inclusion `H.subtype` of a
finite-index subgroup `H ≤ G` yields a finite-index subgroup of `G`. -/
theorem Subgroup.finiteIndex_map_subtype {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex]
    (K : Subgroup H) [K.FiniteIndex] : (K.map H.subtype).FiniteIndex := by
  have hmap : (K.map H.subtype).IsFiniteRelIndex ((⊤ : Subgroup H).map H.subtype) :=
    (Subgroup.isFiniteRelIndex_top_iff.mpr inferInstance).map H.subtype
  rw [show (⊤ : Subgroup H).map H.subtype = H by ext; simp] at hmap
  exact Subgroup.isFiniteRelIndex_top_iff.mp
    (hmap.trans (Subgroup.isFiniteRelIndex_top_iff.mpr inferInstance))

namespace Group
variable {G : Type*} [Group G]

/-- Upward finiteness induction along the lower central series: if `G` is nilpotent of step at most
`s` and $\gamma_k(G) / \gamma_{k+1}(G)$ is finite for every $k \ge j$, then $\gamma_j(G)$ is
finite. -/
theorem finite_lowerCentralSeriesOne_of_forall_finite_factor {j s : ℕ}
    (hs : IsNilpotentOfStep G s) (hfac : ∀ k : ℕ, j ≤ k → Finite (LowerCentralFactor G k)) :
    Finite ↥(lowerCentralSeriesOne G j) := by
  rcases le_or_gt (s + 1) j with hge | hlt
  · rw [eq_bot_iff.mpr ((lowerCentralSeriesOne_antitone G hge).trans hs.le)]; infer_instance
  · have hind : ∀ d k : ℕ, j ≤ k → k + d = s + 1 → Finite ↥(lowerCentralSeriesOne G k) := by
      intro d; induction d with
      | zero =>
        intro k _ hkd; rw [Nat.add_zero] at hkd
        rw [hkd, isNilpotentOfStep_iff.mp hs]; infer_instance
      | succ d ih =>
        intro k hjk hkd
        have hfin_succ : Finite ↥(lowerCentralSeriesOne G (k + 1)) :=
          ih (k + 1) (Nat.le_succ_of_le hjk) (by omega)
        let K := (lowerCentralSeriesOne G (k + 1)).subgroupOf (lowerCentralSeriesOne G k)
        have : Finite K := Finite.of_injective
          (fun x : K ↦ (⟨x.val.val, x.property⟩ : ↥(lowerCentralSeriesOne G (k + 1)))) fun _ _ hab ↦
            Subtype.ext (Subtype.ext (congrArg
              (fun z : ↥(lowerCentralSeriesOne G (k + 1)) ↦ z.val) hab))
        have : Finite (↥(lowerCentralSeriesOne G k) ⧸ K) := hfac k hjk
        exact Finite.of_subgroup_quotient K
    exact hind (s + 1 - j) j le_rfl (by omega)

/-- Any finitely generated step-`s` nilpotent group with `bassGuivarchStepSum G s = 0` is finite. -/
theorem finite_of_isNilpotentOfStep_of_bassGuivarchStepSum_eq_zero [Group.FG G] {s : ℕ}
    (hs : IsNilpotentOfStep G s) (hsum : bassGuivarchStepSum G s = 0) : Finite G := by
  let t : ℕ := max s 1
  have ht : IsNilpotentOfStep G t := hs.mono (le_max_left s 1)
  have hsum_t : bassGuivarchStepSum G t = 0 :=
    (bassGuivarchStepSum_eq_of_isNilpotentOfStep ht hs).trans hsum
  have hrk1 : lowerCentralFactorRank G 1 = 0 := by
    simpa using (Finset.sum_eq_zero_iff.mp hsum_t) 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_max_right s 1⟩)
  have : Group.FG (LowerCentralFactor G 1) := fg_lowerCentralFactor G le_rfl
  have hfin1 : Finite (LowerCentralFactor G 1) :=
    (finite_iff_mulTorsionFreeRank_eq_zero (LowerCentralFactor G 1)).mpr hrk1
  have hfin_top : Finite ↥(lowerCentralSeriesOne G 1) :=
    finite_lowerCentralSeriesOne_of_forall_finite_factor ht fun k hk ↦
      finite_lowerCentralFactor_of_ge le_rfl hk hfin1
  rw [lowerCentralSeriesOne_one] at hfin_top
  exact Finite.of_equiv _ Subgroup.topEquiv.toEquiv

/-- Sharp low-degree commutator finiteness: if `G` is finitely generated, nilpotent of step at most
`s`, and satisfies `PaperLib.Group.bassGuivarchStepSum G s ≤ 3`, then $\gamma_2(G)$ is finite.
(Sharp at $D = 4$ by `TauCeti.HeisenbergGroup ℤ`.) -/
theorem finite_lowerCentralSeriesOne_two_of_bassGuivarchStepSum_le_three [Group.FG G] {s : ℕ}
    (hs : IsNilpotentOfStep G s) (hsum : bassGuivarchStepSum G s ≤ 3) :
    Finite ↥(lowerCentralSeriesOne G 2) := by
  let t : ℕ := max s 2
  have ht : IsNilpotentOfStep G t := hs.mono (le_max_left s 2)
  have hsum_t : bassGuivarchStepSum G t ≤ 3 := by
    rwa [bassGuivarchStepSum_eq_of_isNilpotentOfStep ht hs]
  have hfin2 : Finite (LowerCentralFactor G 2) := by
    rcases le_or_gt (lowerCentralFactorRank G 1) 1 with hrk1 | hrk2
    · exact finite_lowerCentralFactor_two_of_rank_one_le_one hrk1
    · have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 t := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        · exact Finset.mem_singleton.mp hx2 ▸ Finset.mem_Icc.mpr ⟨by omega, le_max_right s 2⟩
      have hle_pair := (Finset.sum_pair (f := fun k ↦ k * lowerCentralFactorRank G k)
        (by decide)).symm.le.trans (Finset.sum_le_sum_of_subset hsub)
      rw [← bassGuivarchStepSum_def] at hle_pair
      have hrk_two_zero : lowerCentralFactorRank G 2 = 0 := by omega
      have : Group.FG (LowerCentralFactor G 2) := fg_lowerCentralFactor G (by decide)
      exact (finite_iff_mulTorsionFreeRank_eq_zero (LowerCentralFactor G 2)).mpr hrk_two_zero
  exact finite_lowerCentralSeriesOne_of_forall_finite_factor ht fun k hk ↦
    finite_lowerCentralFactor_of_ge (by decide) hk hfin2

/-- If `G` is finitely generated, nilpotent of step at most `s`, and satisfies
`PaperLib.Group.bassGuivarchStepSum G s ≤ 2`, then the derived subgroup $\gamma_2(G)$ is
finite. -/
theorem finite_lowerCentralSeriesOne_two_of_bassGuivarchStepSum_le_two [Group.FG G] {s : ℕ}
    (hs : IsNilpotentOfStep G s) (hsum : bassGuivarchStepSum G s ≤ 2) :
    Finite ↥(lowerCentralSeriesOne G 2) :=
  finite_lowerCentralSeriesOne_two_of_bassGuivarchStepSum_le_three hs (hsum.trans (by decide))

/-- Whenever `G` is nilpotent of step at most `s` and $\gamma_2(G)$ is finite, every higher lower
central factor has rank `0`, so $r_1(G) = D_{\mathrm{BG}}(G, s)$. -/
theorem lowerCentralFactorRank_one_eq_bassGuivarchStepSum_of_finite_lowerCentralSeriesOne_two
    {s : ℕ} (hs : IsNilpotentOfStep G s) (hfin2 : Finite ↥(lowerCentralSeriesOne G 2)) :
    lowerCentralFactorRank G 1 = bassGuivarchStepSum G s := by
  let t : ℕ := max s 1
  have ht : IsNilpotentOfStep G t := hs.mono (le_max_left s 1)
  rw [← bassGuivarchStepSum_eq_of_isNilpotentOfStep ht hs, bassGuivarchStepSum_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, le_max_right s 1⟩), one_mul]
  have herase : ∑ k ∈ (Finset.Icc 1 t).erase 1, k * lowerCentralFactorRank G k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hk_ne : k ≠ 1 := (Finset.mem_erase.mp hk).1
      have hk_ge1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2).1
      have hle : lowerCentralSeriesOne G k ≤ lowerCentralSeriesOne G 2 :=
        lowerCentralSeriesOne_antitone G (by omega)
      have : Finite ↥(lowerCentralSeriesOne G k) :=
        Finite.of_injective (fun x : ↥(lowerCentralSeriesOne G k) ↦
          (⟨x.val, hle x.property⟩ : ↥(lowerCentralSeriesOne G 2))) fun _ _ h ↦
          Subtype.ext (congrArg (Subtype.val : ↥(lowerCentralSeriesOne G 2) → G) h)
      have : Finite (LowerCentralFactor G k) := inferInstance
      rw [lowerCentralFactorRank_def, mulTorsionFreeRank_eq_zero_of_finite, mul_zero]
  rw [herase, add_zero]

/-- For a finitely generated step-`s` nilpotent group with
`PaperLib.Group.bassGuivarchStepSum G s ≤ 3`,
`PaperLib.Group.lowerCentralFactorRank G 1 = PaperLib.Group.bassGuivarchStepSum G s`. -/
theorem lowerCentralFactorRank_one_eq_bassGuivarchStepSum_of_le_three [Group.FG G] {s : ℕ}
    (hs : IsNilpotentOfStep G s) (hsum : bassGuivarchStepSum G s ≤ 3) :
    lowerCentralFactorRank G 1 = bassGuivarchStepSum G s :=
  lowerCentralFactorRank_one_eq_bassGuivarchStepSum_of_finite_lowerCentralSeriesOne_two hs
    (finite_lowerCentralSeriesOne_two_of_bassGuivarchStepSum_le_three hs hsum)

/-- Sharpness witness at $D = 4$: the derived subgroup $\gamma_2(\mathrm{Heis}(\mathbb{Z}))$ of
the integer Heisenberg group is infinite, even though $D_{\mathrm{BG}}(\mathrm{Heis}(\mathbb{Z}))
= 4$. -/
theorem infinite_lowerCentralSeriesOne_two_heisenbergGroup_int :
    Infinite ↥(lowerCentralSeriesOne (TauCeti.HeisenbergGroup ℤ) 2) := by
  have h2 : lowerCentralSeriesOne (TauCeti.HeisenbergGroup ℤ) 2 = TauCeti.HeisenbergGroup.zAxis :=
    (lowerCentralSeriesOne_two_eq_commutator _).trans TauCeti.HeisenbergGroup.commutator_eq_zAxis
  exact Infinite.of_injective (fun n : ℤ ↦
      (⟨⟨0, 0, n⟩, h2.symm ▸ TauCeti.HeisenbergGroup.mem_zAxis_iff.mpr ⟨rfl, rfl⟩⟩ :
        ↥(lowerCentralSeriesOne (TauCeti.HeisenbergGroup ℤ) 2))) fun _ _ h ↦
    congrArg (fun x : ↥(lowerCentralSeriesOne (TauCeti.HeisenbergGroup ℤ) 2) ↦ x.val.z) h

/-- Central commutator conjugation identity $x^k y x^{-k} = [x, y]^k y$ when $[x, y] \in Z(H)$. -/
theorem pow_conj_eq_comm_pow_mul_of_mem_center {H : Type*} [Group H] {x y : H}
    (hc : ⁅x, y⁆ ∈ Subgroup.center H) : ∀ k : ℕ, x ^ k * y * (x ^ k)⁻¹ = ⁅x, y⁆ ^ k * y
  | 0 => by simp
  | k + 1 => by
    have hcomm_x : x * ⁅x, y⁆ ^ k = ⁅x, y⁆ ^ k * x := Subgroup.mem_center_iff.mp (pow_mem hc k) x
    calc x ^ (k + 1) * y * (x ^ (k + 1))⁻¹
        = x * (x ^ k * y * (x ^ k)⁻¹) * x⁻¹ := by rw [pow_succ', mul_inv_rev]; group
      _ = x * (⁅x, y⁆ ^ k * y) * x⁻¹ := by rw [pow_conj_eq_comm_pow_mul_of_mem_center hc k]
      _ = ⁅x, y⁆ ^ k * (x * y * x⁻¹) := by rw [← mul_assoc x, hcomm_x]; group
      _ = ⁅x, y⁆ ^ (k + 1) * y := by
            rw [show x * y * x⁻¹ = ⁅x, y⁆ * y by simp [commutatorElement_def, mul_assoc],
              ← mul_assoc, ← pow_succ]

/-- If `H` is finitely generated and every commutator $[x, y]$ lies in $Z(H)$ with $[x, y]^m = 1$
($m > 0$), then $Z(H)$ has finite index in `H`. -/
theorem finiteIndex_center_of_comm_mem_center_and_pow_eq_one {H : Type*} [Group H] [Group.FG H]
    {m : ℕ} (hm : 0 < m)
    (hcomm : ∀ x y : H, ⁅x, y⁆ ∈ Subgroup.center H ∧ ⁅x, y⁆ ^ m = 1) :
    (Subgroup.center H).FiniteIndex := by
  have hpow_mem : ∀ x : H, x ^ m ∈ Subgroup.center H := fun x ↦
    Subgroup.mem_center_iff.mpr fun y ↦ by
      have hconj := pow_conj_eq_comm_pow_mul_of_mem_center (hcomm x y).1 m
      rw [(hcomm x y).2, one_mul] at hconj
      exact eq_mul_inv_iff_mul_eq.mp hconj.symm
  let Q := H ⧸ Subgroup.center H
  let instComm : CommGroup Q :=
    { (inferInstance : Group Q) with
      mul_comm := by
        rintro ⟨a⟩ ⟨b⟩; apply QuotientGroup.eq.mpr
        rw [show (a * b)⁻¹ * (b * a) = ⁅b⁻¹, a⁻¹⁆ by simp [commutatorElement_def, mul_assoc]]
        exact (hcomm b⁻¹ a⁻¹).1 }
  have hfgQ : @Group.FG Q instComm.toGroup :=
    Group.fg_of_surjective (QuotientGroup.mk'_surjective (Subgroup.center H))
  have hfinQ : Finite Q :=
    @finite_of_forall_pow_eq_one_of_commGroup Q instComm hfgQ m hm fun q ↦
      QuotientGroup.induction_on q fun x ↦ by
        rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff (x ^ m)).mpr (hpow_mem x)
  exact Subgroup.finiteIndex_of_finite_quotient

private lemma rank_eq_lowerCentralFactorRank_one_of_finiteIndex_mulEquiv_pi_int
    (hfin2 : Finite ↥(lowerCentralSeriesOne G 2)) {H : Subgroup G} [H.FiniteIndex] {r : ℕ}
    (eH : H ≃* (Fin r → Multiplicative ℤ)) : r = lowerCentralFactorRank G 1 := by
  let N := lowerCentralSeriesOne G 2; have : Finite N := hfin2
  let m : ℕ := Nat.card N; have hm : 0 < m := Nat.card_pos
  let instCommH : CommGroup H :=
    { (inferInstance : Group H) with
      mul_comm := fun a b ↦ eH.injective (by rw [map_mul, map_mul, mul_comm]) }
  let π₁ : G →* LowerCentralFactor G 1 :=
    (QuotientGroup.mk' _).comp
      { toFun := fun g ↦ ⟨g, mem_lowerCentralSeriesOne_one g⟩
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hπ₁_surj : Function.Surjective π₁ := fun q ↦
    QuotientGroup.induction_on q fun ⟨g, _⟩ ↦ ⟨g, rfl⟩
  let φ : H →* LowerCentralFactor G 1 := π₁.comp H.subtype
  have hφ_inj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp <| by
    rw [eq_bot_iff]; intro h hh; rw [MonoidHom.mem_ker] at hh
    have hmemN : (h : G) ∈ N :=
      (QuotientGroup.eq_one_iff (⟨(h : G), mem_lowerCentralSeriesOne_one (h : G)⟩ :
        ↥(lowerCentralSeriesOne G 1))).mp hh
    have hpowG : (h : G) ^ m = 1 :=
      congrArg Subtype.val (pow_card_eq_one' (x := (⟨(h : G), hmemN⟩ : N)))
    have hpowH : h ^ m = 1 := Subtype.ext (by simpa using hpowG)
    have heH1 : eH h = 1 := funext fun i ↦ by
      have hi : (eH h i) ^ m = 1 := by simpa [map_pow] using congrFun (congrArg eH hpowH) i
      have hadd : (m : ℤ) * Multiplicative.toAdd (eH h i) = 0 := by
        simpa [toAdd_pow, nsmul_eq_mul] using congrArg Multiplicative.toAdd hi
      exact Multiplicative.toAdd.injective
        ((mul_eq_zero.mp hadd).resolve_left (Int.natCast_ne_zero.mpr hm.ne'))
    exact Subgroup.mem_bot.mpr (eH.injective (by rw [heH1, map_one]))
  have hfin_quot : Finite (LowerCentralFactor G 1 ⧸ φ.range) := by
    have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
    let ψ : G ⧸ H → LowerCentralFactor G 1 ⧸ φ.range := fun q ↦
      Quotient.liftOn' q (fun g ↦ QuotientGroup.mk (π₁ g)) fun g₁ g₂ hrel ↦ by
        apply QuotientGroup.eq.mpr; rw [QuotientGroup.leftRel_apply] at hrel
        exact ⟨⟨g₁⁻¹ * g₂, hrel⟩, by simp [φ]⟩
    refine Finite.of_surjective ψ fun q ↦ ?_
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨g, rfl⟩ := hπ₁_surj u
    exact ⟨QuotientGroup.mk g, rfl⟩
  rw [lowerCentralFactorRank_def,
    ← @mulTorsionFreeRank_eq_of_injective_of_finite_quotient H (LowerCentralFactor G 1)
      instCommH (commGroupLowerCentralFactor G 1) φ hφ_inj hfin_quot,
    @mulTorsionFreeRank_congr H (Fin r → Multiplicative ℤ) instCommH inferInstance eH,
    mulTorsionFreeRank_pi_multiplicative_int]

/-- Every finitely generated group `G` whose derived subgroup $\gamma_2(G)$ is finite contains a
finite-index subgroup $H \le G$ isomorphic to $\mathbb{Z}^{r_1(G)}$
(`Fin (lowerCentralFactorRank G 1) → Multiplicative ℤ`). -/
theorem exists_finiteIndex_mulEquiv_pi_int_of_finite_lowerCentralSeriesOne_two [Group.FG G]
    (hfin2 : Finite ↥(lowerCentralSeriesOne G 2)) :
    ∃ H : Subgroup G, H.FiniteIndex ∧
      Nonempty (H ≃* (Fin (lowerCentralFactorRank G 1) → Multiplicative ℤ)) := by
  let N := lowerCentralSeriesOne G 2; have : Finite N := hfin2
  have : Finite (MulAut N) := Finite.of_injective _ DFunLike.coe_injective
  let G₁ : Subgroup G := (MulAut.conjNormal (H := N)).ker
  have : G₁.FiniteIndex := inferInstance; have : Group.FG G₁ := inferInstance
  let m : ℕ := Nat.card N
  have hcomm : ∀ x y : G₁, ⁅x, y⁆ ∈ Subgroup.center G₁ ∧ ⁅x, y⁆ ^ m = 1 := fun x y ↦ by
    have hcoe : (↑⁅x, y⁆ : G) = ⁅(x : G), (y : G)⁆ := by simp [commutatorElement_def]
    have hmemN : ⁅(x : G), (y : G)⁆ ∈ N :=
      comm_mem_lowerCentralSeriesOne_succ (x : G) (mem_lowerCentralSeriesOne_one (y : G))
    refine ⟨Subgroup.mem_center_iff.mpr fun z ↦ Subtype.ext ?_, ?_⟩
    · simp only [Subgroup.coe_mul, hcoe]
      have happ := congrArg Subtype.val
        (DFunLike.congr_fun (z.property : MulAut.conjNormal (H := N) (z : G) = 1)
          ⟨⁅(x : G), (y : G)⁆, hmemN⟩)
      rw [MulAut.conjNormal_apply, MulAut.one_apply] at happ
      exact (eq_mul_inv_iff_mul_eq.mp happ.symm).symm
    · have hpowN : (⟨⁅(x : G), (y : G)⁆, hmemN⟩ : N) ^ m = 1 := pow_card_eq_one'
      exact Subtype.ext (by simpa [hcoe] using congrArg Subtype.val hpowN)
  let A : Subgroup G₁ := Subgroup.center G₁
  have : A.FiniteIndex := finiteIndex_center_of_comm_mem_center_and_pow_eq_one Nat.card_pos hcomm
  have : Group.FG A := inferInstance
  let instCommA : CommGroup A :=
    { (inferInstance : Group A) with
      mul_comm := fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp b.property a.val) }
  obtain ⟨T, _, _, ⟨e⟩⟩ := @exists_mulEquiv_pi_int_prod_finite A instCommA inferInstance
  set r : ℕ := @mulTorsionFreeRank A instCommA
  let π₂ : A →* T := (MonoidHom.snd (Fin r → Multiplicative ℤ) T).comp e.toMonoidHom
  let H₀ : Subgroup A := π₂.ker; have : H₀.FiniteIndex := inferInstance
  let e₀ : H₀ ≃* (Fin r → Multiplicative ℤ) :=
    { toFun := fun h ↦ (e h.val).1
      invFun := fun f ↦ ⟨e.symm (f, 1), MonoidHom.mem_ker.mpr (by simp [π₂])⟩
      left_inv := fun h ↦ by
        have hh2 : (e h.val).2 = 1 := h.property
        exact Subtype.ext (e.injective (Prod.ext (by simp) (by simp [hh2])))
      right_inv := fun _ ↦ by simp, map_mul' := fun _ _ ↦ by simp }
  let H₁ : Subgroup G₁ := H₀.map A.subtype
  have : H₁.FiniteIndex := Subgroup.finiteIndex_map_subtype A H₀
  let e₁ : H₁ ≃* H₀ := (Subgroup.equivMapOfInjective H₀ A.subtype Subtype.val_injective).symm
  let H : Subgroup G := H₁.map G₁.subtype
  have hH_fi : H.FiniteIndex := Subgroup.finiteIndex_map_subtype G₁ H₁
  let eH : H ≃* (Fin r → Multiplicative ℤ) :=
    ((Subgroup.equivMapOfInjective H₁ G₁.subtype Subtype.val_injective).symm.trans e₁).trans e₀
  have hr_eq : r = lowerCentralFactorRank G 1 :=
    rank_eq_lowerCentralFactorRank_one_of_finiteIndex_mulEquiv_pi_int hfin2 eH
  exact ⟨H, hH_fi, ⟨hr_eq ▸ eH⟩⟩

/-- Sharp low-degree virtual free-abelian splitting: every finitely generated step-`s` nilpotent
group with `PaperLib.Group.bassGuivarchStepSum G s ≤ 3` contains a finite-index subgroup isomorphic
to $\mathbb{Z}^{D_{\mathrm{BG}}(G, s)}$. -/
theorem exists_finiteIndex_mulEquiv_pi_int_of_bassGuivarchStepSum_le_three [Group.FG G] {s : ℕ}
    (hs : IsNilpotentOfStep G s) (hsum : bassGuivarchStepSum G s ≤ 3) :
    ∃ H : Subgroup G, H.FiniteIndex ∧
      Nonempty (H ≃* (Fin (bassGuivarchStepSum G s) → Multiplicative ℤ)) := by
  rw [← lowerCentralFactorRank_one_eq_bassGuivarchStepSum_of_le_three hs hsum]
  exact exists_finiteIndex_mulEquiv_pi_int_of_finite_lowerCentralSeriesOne_two
    (finite_lowerCentralSeriesOne_two_of_bassGuivarchStepSum_le_three hs hsum)

end Group
end VirtualFreeAbelianStructure

end PaperLib
