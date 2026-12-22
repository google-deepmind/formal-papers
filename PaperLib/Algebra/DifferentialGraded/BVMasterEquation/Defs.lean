module

public import PaperLib.Algebra.Superalgebra.SuperCDGA
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Odd Cotangent BV Algebras and Darboux Superderivations

Defines even and odd partial superderivations `evenPDeriv` and `oddPDeriv` on
`Superalgebra.SemiFreeAlgebra R α β`, proves superderivation uniqueness on generators, and
constructs the odd cotangent superspace `BVAlgebra R ι₀ ι₁` (`T^*[1]W`) with its Darboux
coordinates and partial superderivations.

## Main declarations

- `DifferentialGraded.evenPDeriv`, `DifferentialGraded.oddPDeriv`,
  `DifferentialGraded.isSuperderivation_evenPDeriv`,
  `DifferentialGraded.isSuperderivation_oddPDeriv`,
  `DifferentialGraded.eq_of_isSuperderivation_semiFree`:
  partial superderivations and uniqueness on `Superalgebra.SemiFreeAlgebra`.
- `DifferentialGraded.BVAlgebra`, `DifferentialGraded.bvGrading`,
  `DifferentialGraded.bvEvenField`, `DifferentialGraded.bvEvenAntifield`,
  `DifferentialGraded.bvOddField`, `DifferentialGraded.bvOddAntifield`:
  odd cotangent superalgebra `T^*[1]W` and Darboux generators.
- `DifferentialGraded.bvDerivFieldEven`, `DifferentialGraded.bvDerivAntifieldEven`,
  `DifferentialGraded.bvDerivFieldOdd`, `DifferentialGraded.bvDerivAntifieldOdd`,
  `DifferentialGraded.bvCoordParity`, `DifferentialGraded.bvCoord`,
  `DifferentialGraded.bvAnti`, `DifferentialGraded.bvDerivCoord`,
  `DifferentialGraded.bvDerivAnti`:
  Darboux superderivations and unified coordinate/antifield evaluators.

## References

* Andrey Losev, Dmitrii Sheptunov, Xin Geng, *On induced L-infinity action of diffeomorphisms on
  Cochains*, arXiv:2406.17922 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct

namespace DifferentialGraded

open TauCeti Superalgebra

/-! ### 1. Partial superderivations on `SemiFreeAlgebra` -/

section SemiFreePartialDeriv

variable {R : Type*} [CommRing R] {α β : Type*}

private theorem semiFreeGrading_induction (ι₀ ι₁ : Type*)
    {i : ZMod 2} (P : SemiFreeAlgebra R ι₀ ι₁ → Prop)
    (htmul : ∀ (p : MvPolynomial ι₀ R) (w : ExteriorAlgebra R (ι₁ →₀ R)),
      w ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (ι₁ →₀ R)) i → P (p ⊗ₜ[R] w))
    (hadd : ∀ x y, P x → P y → P (x + y))
    {a : SemiFreeAlgebra R ι₀ ι₁} (ha : a ∈ semiFreeGrading R ι₀ ι₁ i) : P a := by
  rw [semiFreeGrading_def] at ha
  obtain ⟨t, rfl⟩ := Submodule.toBaseChange_surjective' _ _ ha
  clear ha
  induction t using TensorProduct.inductionOn with
  | tmul p w => rw [Submodule.coe_toBaseChange_tmul]; exact htmul p w.val w.property
  | add _ _ hx hy => rw [map_add, Submodule.coe_add]; exact hadd _ _ hx hy

/-- Even partial superderivation `∂ / ∂x_i` (`ZMod 2`-degree `0`) on `SemiFreeAlgebra R α β`
acting on polynomial variables via `MvPolynomial.pderiv i`. -/
noncomputable def evenPDeriv (i : α) :
    SemiFreeAlgebra R α β →ₗ[R] SemiFreeAlgebra R α β :=
  TensorProduct.map (MvPolynomial.pderiv i).toLinearMap LinearMap.id

/-- Definitional formula for `evenPDeriv`. -/
theorem evenPDeriv_def (i : α) :
    evenPDeriv (R := R) (β := β) i =
      TensorProduct.map (MvPolynomial.pderiv i).toLinearMap LinearMap.id := rfl

/-- Evaluation of `evenPDeriv i` on a pure tensor `p ⊗ₜ w`. -/
@[simp, grind =]
theorem evenPDeriv_tmul (i : α) (p : MvPolynomial α R) (w : ExteriorAlgebra R (β →₀ R)) :
    evenPDeriv i (p ⊗ₜ[R] w) = MvPolynomial.pderiv i p ⊗ₜ[R] w := rfl

/-- `evenPDeriv i` sends `evenGen i` to `1`. -/
@[simp, grind =]
theorem evenPDeriv_evenGen_self (i : α) :
    evenPDeriv (R := R) (β := β) i (evenGen i) = 1 := by
  rw [evenGen_def, evenPDeriv_tmul, MvPolynomial.pderiv_X_self]; rfl

/-- `evenPDeriv i` kills `evenGen i'` whenever `i' ≠ i`. -/
@[simp, grind =]
theorem evenPDeriv_evenGen_of_ne {i i' : α} (h : i' ≠ i) :
    evenPDeriv (R := R) (β := β) i (evenGen i') = 0 := by
  rw [evenGen_def, evenPDeriv_tmul, MvPolynomial.pderiv_X_of_ne h, TensorProduct.zero_tmul]

/-- `evenPDeriv i` kills every odd generator `oddGen j`. -/
@[simp, grind =]
theorem evenPDeriv_oddGen (i : α) (j : β) :
    evenPDeriv (R := R) i (oddGen j) = 0 := by
  rw [oddGen_def, evenPDeriv_tmul, MvPolynomial.pderiv_one, TensorProduct.zero_tmul]

/-- `evenPDeriv i` is an even (`ZMod 2`-degree `0`) superderivation on `SemiFreeAlgebra R α β`. -/
theorem isSuperderivation_evenPDeriv (i : α) :
    IsSuperderivation (semiFreeGrading R α β) 0 (evenPDeriv i) := by
  rw [isSuperderivation_iff]
  refine ⟨LinearMap.isHomogeneous_def.mpr fun k x hx ↦ ?_, fun k x hx y ↦ ?_⟩
  · refine semiFreeGrading_induction α β (fun z ↦ evenPDeriv i z ∈ semiFreeGrading R α β (k + 0))
      (fun p w hw ↦ ?_) (fun _ _ hx₁ hx₂ ↦ by rw [map_add]; exact add_mem hx₁ hx₂) hx
    rw [evenPDeriv_tmul, add_zero]
    exact tmul_mem_semiFreeGrading R α β _ hw
  · refine semiFreeGrading_induction α β
      (fun z ↦ evenPDeriv i (z * y) = evenPDeriv i z * y + koszulSign 0 k • (z * evenPDeriv i y))
      (fun p₁ w₁ _ ↦ ?_)
      (fun _ _ hx₁ hx₂ ↦ by
        rw [add_mul, map_add, hx₁, hx₂, map_add, add_mul, add_mul, smul_add]; abel) hx
    induction y using TensorProduct.inductionOn with
    | tmul p₂ w₂ =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, evenPDeriv_tmul, MvPolynomial.pderiv_mul,
        TensorProduct.add_tmul, koszulSign_zero_left, one_smul]
    | add _ _ hy₁ hy₂ =>
      simp only [mul_add, map_add, smul_add, hy₁, hy₂]; abel

/-- Commutativity of even partial superderivations `evenPDeriv`. -/
theorem evenPDeriv_comm (i₁ i₂ : α) (x : SemiFreeAlgebra R α β) :
    evenPDeriv i₁ (evenPDeriv i₂ x) = evenPDeriv i₂ (evenPDeriv i₁ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul p w => simp only [evenPDeriv_tmul, MvPolynomial.pderiv_comm]
  | add _ _ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]

/-- Odd partial superderivation `∂ / ∂θ_j` (`ZMod 2`-degree `1`) on `SemiFreeAlgebra R α β`
acting on the exterior tensor factor via left interior contraction against
`FunLike.evalLinearMap R (β →₀ R) j`. -/
noncomputable def oddPDeriv (j : β) :
    SemiFreeAlgebra R α β →ₗ[R] SemiFreeAlgebra R α β :=
  TensorProduct.map LinearMap.id
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (β →₀ R)))
      (FunLike.evalLinearMap R (β →₀ R) j))

/-- Definitional formula for `oddPDeriv`. -/
theorem oddPDeriv_def (j : β) :
    oddPDeriv (R := R) (α := α) j =
      TensorProduct.map LinearMap.id
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (β →₀ R)))
          (FunLike.evalLinearMap R (β →₀ R) j)) := rfl

/-- Evaluation of `oddPDeriv j` on a pure tensor `p ⊗ₜ w`. -/
@[simp, grind =]
theorem oddPDeriv_tmul (j : β) (p : MvPolynomial α R) (w : ExteriorAlgebra R (β →₀ R)) :
    oddPDeriv j (p ⊗ₜ[R] w) =
      p ⊗ₜ[R] CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (β →₀ R)))
        (FunLike.evalLinearMap R (β →₀ R) j) w := rfl

/-- `oddPDeriv j` kills every even generator `evenGen i`. -/
@[simp, grind =]
theorem oddPDeriv_evenGen (j : β) (i : α) :
    oddPDeriv (R := R) j (evenGen i) = 0 := by
  rw [evenGen_def, oddPDeriv_tmul, CliffordAlgebra.contractLeft_one, TensorProduct.tmul_zero]

/-- `oddPDeriv j` sends `oddGen j` to `1`. -/
@[simp, grind =]
theorem oddPDeriv_oddGen_self (j : β) :
    oddPDeriv (R := R) (α := α) j (oddGen j) = 1 := by
  rw [oddGen_def, oddPDeriv_tmul,
    CliffordAlgebra.contractLeft_ι (0 : QuadraticForm R (β →₀ R)), FunLike.evalLinearMap_apply,
    Finsupp.single_eq_same, map_one]; rfl

/-- `oddPDeriv j` kills `oddGen j'` whenever `j' ≠ j`. -/
@[simp, grind =]
theorem oddPDeriv_oddGen_of_ne {j j' : β} (h : j' ≠ j) :
    oddPDeriv (R := R) (α := α) j (oddGen j') = 0 := by
  rw [oddGen_def, oddPDeriv_tmul,
    CliffordAlgebra.contractLeft_ι (0 : QuadraticForm R (β →₀ R)), FunLike.evalLinearMap_apply,
    Finsupp.single_eq_of_ne h.symm, map_zero, TensorProduct.tmul_zero]

/-- `oddPDeriv j` is an odd (`ZMod 2`-degree `1`) superderivation on `SemiFreeAlgebra R α β`. -/
theorem isSuperderivation_oddPDeriv (j : β) :
    IsSuperderivation (semiFreeGrading R α β) 1 (oddPDeriv j) := by
  rw [isSuperderivation_iff]
  refine ⟨LinearMap.isHomogeneous_def.mpr fun k x hx ↦ ?_, fun k x hx y ↦ ?_⟩
  · refine semiFreeGrading_induction α β (fun z ↦ oddPDeriv j z ∈ semiFreeGrading R α β (k + 1))
      (fun p _ hw ↦ tmul_mem_semiFreeGrading R α β p
        ((isSuperderivation_contractLeft _).map_mem hw))
      (fun _ _ hx₁ hx₂ ↦ by rw [map_add]; exact add_mem hx₁ hx₂) hx
  · refine semiFreeGrading_induction α β
      (fun z ↦ oddPDeriv j (z * y) = oddPDeriv j z * y + koszulSign 1 k • (z * oddPDeriv j y))
      (fun p₁ w₁ hw₁ ↦ ?_)
      (fun _ _ hx₁ hx₂ ↦ by
        rw [add_mul, map_add, hx₁, hx₂, map_add, add_mul, add_mul, smul_add]; abel) hx
    induction y using TensorProduct.inductionOn with
    | tmul p₂ w₂ =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, oddPDeriv_tmul]
      rw [(isSuperderivation_contractLeft _).leibniz hw₁ w₂, TensorProduct.tmul_add]
      congr 1
      rcases Int.units_eq_one_or (koszulSign 1 k) with h | h <;>
        simp [h, TensorProduct.tmul_neg]
    | add _ _ hy₁ hy₂ =>
      simp only [mul_add, map_add, smul_add, hy₁, hy₂]; abel

/-- Odd partial superderivations square to zero. -/
@[simp, grind =]
theorem oddPDeriv_comp_self (j : β) (x : SemiFreeAlgebra R α β) :
    oddPDeriv j (oddPDeriv j x) = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ =>
    simp only [oddPDeriv_tmul, CliffordAlgebra.contractLeft_contractLeft, TensorProduct.tmul_zero]
  | add _ _ hx₁ hx₂ => simp only [map_add, hx₁, hx₂, add_zero]

/-- Distinct odd partial superderivations anticommute. -/
theorem oddPDeriv_comm (j₁ j₂ : β) (x : SemiFreeAlgebra R α β) :
    oddPDeriv j₁ (oddPDeriv j₂ x) = -oddPDeriv j₂ (oddPDeriv j₁ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ =>
    rw [oddPDeriv_tmul, oddPDeriv_tmul, oddPDeriv_tmul, oddPDeriv_tmul,
      CliffordAlgebra.contractLeft_comm, TensorProduct.tmul_neg]
  | add _ _ hx₁ hx₂ => simp only [map_add, hx₁, hx₂, neg_add]

/-- Even and odd partial superderivations commute. -/
theorem evenPDeriv_oddPDeriv_comm (i : α) (j : β) (x : SemiFreeAlgebra R α β) :
    evenPDeriv i (oddPDeriv j x) = oddPDeriv j (evenPDeriv i x) := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => simp only [evenPDeriv_tmul, oddPDeriv_tmul]
  | add _ _ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]

/-- Uniqueness of superderivations on `SemiFreeAlgebra R α β`: two superderivations of the same
parity `d` agreeing on all `evenGen` and `oddGen` generators are equal. -/
theorem eq_of_isSuperderivation_semiFree {d : ZMod 2}
    {D₁ D₂ : SemiFreeAlgebra R α β →ₗ[R] SemiFreeAlgebra R α β}
    (hD₁ : IsSuperderivation (semiFreeGrading R α β) d D₁)
    (hD₂ : IsSuperderivation (semiFreeGrading R α β) d D₂)
    (h0 : ∀ i : α, D₁ (evenGen i) = D₂ (evenGen i))
    (h1 : ∀ j : β, D₁ (oddGen j) = D₂ (oddGen j)) : D₁ = D₂ := by
  rw [← sub_eq_zero]
  have hsub := hD₁.sub hD₂
  have hgen0 : ∀ i : α, (D₁ - D₂) (evenGen i) = 0 := fun i ↦ sub_eq_zero.mpr (h0 i)
  have hgen1 : ∀ j : β, (D₁ - D₂) (oddGen j) = 0 := fun j ↦ sub_eq_zero.mpr (h1 j)
  have heven : ∀ p : MvPolynomial α R,
      (D₁ - D₂) (semiFreeEvenIncl R α β p) = 0 := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C r =>
      have hC : semiFreeEvenIncl R α β (MvPolynomial.C r) =
          algebraMap R (SemiFreeAlgebra R α β) r := by
        simp [Algebra.TensorProduct.algebraMap_apply]
      rw [hC, hsub.map_algebraMap]
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp =>
      rw [map_mul, semiFreeEvenIncl_X,
        hsub.leibniz (semiFreeEvenIncl_mem_zero R α β p) (evenGen i), hp, zero_mul, zero_add,
        hgen0 i, mul_zero, smul_zero]
  have hoddVec : ∀ m : β →₀ R,
      (D₁ - D₂) ((1 : MvPolynomial α R) ⊗ₜ[R] ExteriorAlgebra.ι R m) = 0 := fun m ↦ by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add _ _ hm₁ hm₂ => rw [map_add, TensorProduct.tmul_add, map_add, hm₁, hm₂, add_zero]
    | single j r =>
      rw [show Finsupp.single j r = r • Finsupp.single j (1 : R) by simp,
        map_smul, TensorProduct.tmul_smul, map_smul, ← oddGen_def, hgen1 j, smul_zero]
  have hodd : ∀ w : ExteriorAlgebra R (β →₀ R),
      (D₁ - D₂) ((1 : MvPolynomial α R) ⊗ₜ[R] w) = 0 := fun w ↦ by
    induction w using CliffordAlgebra.left_induction with
    | algebraMap r =>
      have hr : ((1 : MvPolynomial α R) ⊗ₜ[R] algebraMap R _ r : SemiFreeAlgebra R α β) =
          algebraMap R _ r := by
        simp [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]; rfl
      rw [hr, hsub.map_algebraMap]
    | add _ _ hw₁ hw₂ => rw [TensorProduct.tmul_add, map_add, hw₁, hw₂, add_zero]
    | ι_mul w m hw =>
      have hm1 : ((1 : MvPolynomial α R) ⊗ₜ[R] ExteriorAlgebra.ι R m :
          SemiFreeAlgebra R α β) ∈ semiFreeGrading R α β 1 :=
        tmul_mem_semiFreeGrading R α β 1 (CliffordAlgebra.ι_mem_evenOdd_one _ m)
      rw [show (1 : MvPolynomial α R) ⊗ₜ[R] (ExteriorAlgebra.ι R m * w) =
            ((1 : MvPolynomial α R) ⊗ₜ[R] ExteriorAlgebra.ι R m) *
              ((1 : MvPolynomial α R) ⊗ₜ[R] w) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul],
        hsub.leibniz hm1, hoddVec m, zero_mul, zero_add, hw, mul_zero, smul_zero]
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.zero_apply]
  induction x using TensorProduct.inductionOn with
  | add _ _ hx₁ hx₂ => rw [map_add, hx₁, hx₂, add_zero]
  | tmul p w =>
    rw [show (p ⊗ₜ[R] w : SemiFreeAlgebra R α β) =
          semiFreeEvenIncl R α β p * ((1 : MvPolynomial α R) ⊗ₜ[R] w) by
        rw [semiFreeEvenIncl_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul],
      hsub.leibniz (semiFreeEvenIncl_mem_zero R α β p), heven p, zero_mul, zero_add,
      hodd w, mul_zero, smul_zero]

end SemiFreePartialDeriv

/-! ### 2. Odd cotangent BV superalgebra `T^*[1]W` and Darboux superderivations -/

section BVDef

/-- Canonical odd cotangent BV superalgebra `T^*[1]W` on even fields `ι₀` (`φ^i`, antifields
`φ_i^*`) and odd fields `ι₁` (`c^a`, antifields `c_a^*`). -/
abbrev BVAlgebra (R : Type*) [CommRing R] (ι₀ ι₁ : Type*) : Type _ :=
  SemiFreeAlgebra R (ι₀ ⊕ ι₁) (ι₁ ⊕ ι₀)

variable (R : Type*) [CommRing R] (ι₀ ι₁ : Type*)

/-- Canonical `ZMod 2`-grading on `BVAlgebra R ι₀ ι₁`. -/
noncomputable abbrev bvGrading (k : ZMod 2) : Submodule R (BVAlgebra R ι₀ ι₁) :=
  semiFreeGrading R (ι₀ ⊕ ι₁) (ι₁ ⊕ ι₀) k

/-- Definitional formula for `bvGrading`. -/
theorem bvGrading_def (k : ZMod 2) :
    bvGrading R ι₀ ι₁ k = semiFreeGrading R (ι₀ ⊕ ι₁) (ι₁ ⊕ ι₀) k := rfl

variable {R ι₀ ι₁}

/-- Even field coordinate `φ^i` (`ZMod 2`-degree `0`) of `BVAlgebra R ι₀ ι₁`. -/
noncomputable def bvEvenField (i : ι₀) : BVAlgebra R ι₀ ι₁ := evenGen (.inl i)

theorem bvEvenField_def (i : ι₀) : bvEvenField (R := R) (ι₁ := ι₁) i = evenGen (.inl i) := rfl

theorem bvEvenField_mem_zero (i : ι₀) : bvEvenField (R := R) (ι₁ := ι₁) i ∈ bvGrading R ι₀ ι₁ 0 :=
  evenGen_mem_zero (R := R) (ι₀ := ι₀ ⊕ ι₁) (ι₁ := ι₁ ⊕ ι₀) (Sum.inl i)

/-- Odd antifield coordinate `φ_i^*` (`ZMod 2`-degree `1`) dual to an even field `φ^i`. -/
noncomputable def bvEvenAntifield (i : ι₀) : BVAlgebra R ι₀ ι₁ := oddGen (.inr i)

theorem bvEvenAntifield_def (i : ι₀) :
    bvEvenAntifield (R := R) (ι₁ := ι₁) i = oddGen (.inr i) := rfl

theorem bvEvenAntifield_mem_one (i : ι₀) :
    bvEvenAntifield (R := R) (ι₁ := ι₁) i ∈ bvGrading R ι₀ ι₁ 1 :=
  oddGen_mem_one (R := R) (ι₀ := ι₀ ⊕ ι₁) (ι₁ := ι₁ ⊕ ι₀) (Sum.inr i)

@[simp, grind =] theorem bvEvenAntifield_sq (i : ι₀) :
    bvEvenAntifield (R := R) (ι₁ := ι₁) i ^ 2 = 0 := by
  rw [bvEvenAntifield_def, oddGen_sq]

/-- Odd field coordinate `c^a` (`ZMod 2`-degree `1`) of `BVAlgebra R ι₀ ι₁`. -/
noncomputable def bvOddField (a : ι₁) : BVAlgebra R ι₀ ι₁ := oddGen (.inl a)

theorem bvOddField_def (a : ι₁) : bvOddField (R := R) (ι₀ := ι₀) a = oddGen (.inl a) := rfl

theorem bvOddField_mem_one (a : ι₁) : bvOddField (R := R) (ι₀ := ι₀) a ∈ bvGrading R ι₀ ι₁ 1 :=
  oddGen_mem_one (R := R) (ι₀ := ι₀ ⊕ ι₁) (ι₁ := ι₁ ⊕ ι₀) (Sum.inl a)

@[simp, grind =] theorem bvOddField_sq (a : ι₁) : bvOddField (R := R) (ι₀ := ι₀) a ^ 2 = 0 := by
  rw [bvOddField_def, oddGen_sq]

/-- Even antifield coordinate `c_a^*` (`ZMod 2`-degree `0`) dual to an odd field `c^a`. -/
noncomputable def bvOddAntifield (a : ι₁) : BVAlgebra R ι₀ ι₁ := evenGen (.inr a)

theorem bvOddAntifield_def (a : ι₁) :
    bvOddAntifield (R := R) (ι₀ := ι₀) a = evenGen (.inr a) := rfl

theorem bvOddAntifield_mem_zero (a : ι₁) :
    bvOddAntifield (R := R) (ι₀ := ι₀) a ∈ bvGrading R ι₀ ι₁ 0 :=
  evenGen_mem_zero (R := R) (ι₀ := ι₀ ⊕ ι₁) (ι₁ := ι₁ ⊕ ι₀) (Sum.inr a)

/-- Darboux derivative `∂ / ∂φ^i` (`ZMod 2`-degree `0`) on `BVAlgebra R ι₀ ι₁`. -/
noncomputable def bvDerivFieldEven (i : ι₀) : BVAlgebra R ι₀ ι₁ →ₗ[R] BVAlgebra R ι₀ ι₁ :=
  evenPDeriv (.inl i)

theorem bvDerivFieldEven_def (i : ι₀) :
    bvDerivFieldEven (R := R) (ι₁ := ι₁) i = evenPDeriv (.inl i) := rfl

/-- Darboux derivative `∂ / ∂φ_i^*` (`ZMod 2`-degree `1`) on `BVAlgebra R ι₀ ι₁`. -/
noncomputable def bvDerivAntifieldEven (i : ι₀) : BVAlgebra R ι₀ ι₁ →ₗ[R] BVAlgebra R ι₀ ι₁ :=
  oddPDeriv (.inr i)

theorem bvDerivAntifieldEven_def (i : ι₀) :
    bvDerivAntifieldEven (R := R) (ι₁ := ι₁) i = oddPDeriv (.inr i) := rfl

/-- Darboux derivative `∂ / ∂c^a` (`ZMod 2`-degree `1`) on `BVAlgebra R ι₀ ι₁`. -/
noncomputable def bvDerivFieldOdd (a : ι₁) : BVAlgebra R ι₀ ι₁ →ₗ[R] BVAlgebra R ι₀ ι₁ :=
  oddPDeriv (.inl a)

theorem bvDerivFieldOdd_def (a : ι₁) :
    bvDerivFieldOdd (R := R) (ι₀ := ι₀) a = oddPDeriv (.inl a) := rfl

/-- Darboux derivative `∂ / ∂c_a^*` (`ZMod 2`-degree `0`) on `BVAlgebra R ι₀ ι₁`. -/
noncomputable def bvDerivAntifieldOdd (a : ι₁) : BVAlgebra R ι₀ ι₁ →ₗ[R] BVAlgebra R ι₀ ι₁ :=
  evenPDeriv (.inr a)

theorem bvDerivAntifieldOdd_def (a : ι₁) :
    bvDerivAntifieldOdd (R := R) (ι₀ := ι₀) a = evenPDeriv (.inr a) := rfl

theorem isSuperderivation_bvDerivFieldEven (i : ι₀) :
    IsSuperderivation (bvGrading R ι₀ ι₁) 0 (bvDerivFieldEven i) :=
  isSuperderivation_evenPDeriv (R := R) (α := ι₀ ⊕ ι₁) (β := ι₁ ⊕ ι₀) (Sum.inl i)

theorem isSuperderivation_bvDerivAntifieldEven (i : ι₀) :
    IsSuperderivation (bvGrading R ι₀ ι₁) 1 (bvDerivAntifieldEven i) :=
  isSuperderivation_oddPDeriv (R := R) (α := ι₀ ⊕ ι₁) (β := ι₁ ⊕ ι₀) (Sum.inr i)

theorem isSuperderivation_bvDerivFieldOdd (a : ι₁) :
    IsSuperderivation (bvGrading R ι₀ ι₁) 1 (bvDerivFieldOdd a) :=
  isSuperderivation_oddPDeriv (R := R) (α := ι₀ ⊕ ι₁) (β := ι₁ ⊕ ι₀) (Sum.inl a)

theorem isSuperderivation_bvDerivAntifieldOdd (a : ι₁) :
    IsSuperderivation (bvGrading R ι₀ ι₁) 0 (bvDerivAntifieldOdd a) :=
  isSuperderivation_evenPDeriv (R := R) (α := ι₀ ⊕ ι₁) (β := ι₁ ⊕ ι₀) (Sum.inr a)

@[simp, grind =] theorem bvDerivFieldEven_evenField_self (i : ι₀) :
    bvDerivFieldEven (R := R) (ι₁ := ι₁) i (bvEvenField i) = 1 := by
  rw [bvDerivFieldEven_def, bvEvenField_def, evenPDeriv_evenGen_self]

@[simp, grind =] theorem bvDerivFieldEven_evenField_of_ne {i i' : ι₀} (h : i' ≠ i) :
    bvDerivFieldEven (R := R) (ι₁ := ι₁) i (bvEvenField i') = 0 := by
  rw [bvDerivFieldEven_def, bvEvenField_def]
  exact evenPDeriv_evenGen_of_ne (fun h' ↦ h (Sum.inl.inj h'))

@[simp, grind =] theorem bvDerivFieldEven_evenAntifield (i i' : ι₀) :
    bvDerivFieldEven (R := R) (ι₁ := ι₁) i (bvEvenAntifield i') = 0 := by
  rw [bvDerivFieldEven_def, bvEvenAntifield_def, evenPDeriv_oddGen]

@[simp, grind =] theorem bvDerivFieldEven_oddField (i : ι₀) (a : ι₁) :
    bvDerivFieldEven (R := R) (ι₁ := ι₁) i (bvOddField a) = 0 := by
  rw [bvDerivFieldEven_def, bvOddField_def, evenPDeriv_oddGen]

@[simp, grind =] theorem bvDerivFieldEven_oddAntifield (i : ι₀) (a : ι₁) :
    bvDerivFieldEven (R := R) (ι₁ := ι₁) i (bvOddAntifield a) = 0 := by
  rw [bvDerivFieldEven_def, bvOddAntifield_def]; exact evenPDeriv_evenGen_of_ne (by simp)

@[simp, grind =] theorem bvDerivAntifieldEven_evenField (i i' : ι₀) :
    bvDerivAntifieldEven (R := R) (ι₁ := ι₁) i (bvEvenField i') = 0 := by
  rw [bvDerivAntifieldEven_def, bvEvenField_def, oddPDeriv_evenGen]

@[simp, grind =] theorem bvDerivAntifieldEven_evenAntifield_self (i : ι₀) :
    bvDerivAntifieldEven (R := R) (ι₁ := ι₁) i (bvEvenAntifield i) = 1 := by
  rw [bvDerivAntifieldEven_def, bvEvenAntifield_def, oddPDeriv_oddGen_self]

@[simp, grind =] theorem bvDerivAntifieldEven_evenAntifield_of_ne {i i' : ι₀} (h : i' ≠ i) :
    bvDerivAntifieldEven (R := R) (ι₁ := ι₁) i (bvEvenAntifield i') = 0 := by
  rw [bvDerivAntifieldEven_def, bvEvenAntifield_def]
  exact oddPDeriv_oddGen_of_ne (fun h' ↦ h (Sum.inr.inj h'))

@[simp, grind =] theorem bvDerivAntifieldEven_oddField (i : ι₀) (a : ι₁) :
    bvDerivAntifieldEven (R := R) (ι₁ := ι₁) i (bvOddField a) = 0 := by
  rw [bvDerivAntifieldEven_def, bvOddField_def]; exact oddPDeriv_oddGen_of_ne (by simp)

@[simp, grind =] theorem bvDerivAntifieldEven_oddAntifield (i : ι₀) (a : ι₁) :
    bvDerivAntifieldEven (R := R) (ι₁ := ι₁) i (bvOddAntifield a) = 0 := by
  rw [bvDerivAntifieldEven_def, bvOddAntifield_def, oddPDeriv_evenGen]

@[simp, grind =] theorem bvDerivFieldOdd_evenField (a : ι₁) (i : ι₀) :
    bvDerivFieldOdd (R := R) (ι₀ := ι₀) a (bvEvenField i) = 0 := by
  rw [bvDerivFieldOdd_def, bvEvenField_def, oddPDeriv_evenGen]

@[simp, grind =] theorem bvDerivFieldOdd_evenAntifield (a : ι₁) (i : ι₀) :
    bvDerivFieldOdd (R := R) (ι₀ := ι₀) a (bvEvenAntifield i) = 0 := by
  rw [bvDerivFieldOdd_def, bvEvenAntifield_def]; exact oddPDeriv_oddGen_of_ne (by simp)

@[simp, grind =] theorem bvDerivFieldOdd_oddField_self (a : ι₁) :
    bvDerivFieldOdd (R := R) (ι₀ := ι₀) a (bvOddField a) = 1 := by
  rw [bvDerivFieldOdd_def, bvOddField_def, oddPDeriv_oddGen_self]

@[simp, grind =] theorem bvDerivFieldOdd_oddField_of_ne {a a' : ι₁} (h : a' ≠ a) :
    bvDerivFieldOdd (R := R) (ι₀ := ι₀) a (bvOddField a') = 0 := by
  rw [bvDerivFieldOdd_def, bvOddField_def]
  exact oddPDeriv_oddGen_of_ne (fun h' ↦ h (Sum.inl.inj h'))

@[simp, grind =] theorem bvDerivFieldOdd_oddAntifield (a a' : ι₁) :
    bvDerivFieldOdd (R := R) (ι₀ := ι₀) a (bvOddAntifield a') = 0 := by
  rw [bvDerivFieldOdd_def, bvOddAntifield_def, oddPDeriv_evenGen]

@[simp, grind =] theorem bvDerivAntifieldOdd_evenField (a : ι₁) (i : ι₀) :
    bvDerivAntifieldOdd (R := R) (ι₀ := ι₀) a (bvEvenField i) = 0 := by
  rw [bvDerivAntifieldOdd_def, bvEvenField_def]; exact evenPDeriv_evenGen_of_ne (by simp)

@[simp, grind =] theorem bvDerivAntifieldOdd_evenAntifield (a : ι₁) (i : ι₀) :
    bvDerivAntifieldOdd (R := R) (ι₀ := ι₀) a (bvEvenAntifield i) = 0 := by
  rw [bvDerivAntifieldOdd_def, bvEvenAntifield_def, evenPDeriv_oddGen]

@[simp, grind =] theorem bvDerivAntifieldOdd_oddField (a a' : ι₁) :
    bvDerivAntifieldOdd (R := R) (ι₀ := ι₀) a (bvOddField a') = 0 := by
  rw [bvDerivAntifieldOdd_def, bvOddField_def, evenPDeriv_oddGen]

@[simp, grind =] theorem bvDerivAntifieldOdd_oddAntifield_self (a : ι₁) :
    bvDerivAntifieldOdd (R := R) (ι₀ := ι₀) a (bvOddAntifield a) = 1 := by
  rw [bvDerivAntifieldOdd_def, bvOddAntifield_def, evenPDeriv_evenGen_self]

@[simp, grind =] theorem bvDerivAntifieldOdd_oddAntifield_of_ne {a a' : ι₁} (h : a' ≠ a) :
    bvDerivAntifieldOdd (R := R) (ι₀ := ι₀) a (bvOddAntifield a') = 0 := by
  rw [bvDerivAntifieldOdd_def, bvOddAntifield_def]
  exact evenPDeriv_evenGen_of_ne (fun h' ↦ h (Sum.inr.inj h'))

/-- Parity of a combined coordinate index `ι₀ ⊕ ι₁` (`0` for even fields, `1` for odd fields). -/
def bvCoordParity : ι₀ ⊕ ι₁ → ZMod 2
  | .inl _ => 0
  | .inr _ => 1

@[simp, grind =] theorem bvCoordParity_inl (i : ι₀) : bvCoordParity (ι₁ := ι₁) (.inl i) = 0 := rfl

@[simp, grind =] theorem bvCoordParity_inr (a : ι₁) : bvCoordParity (ι₀ := ι₀) (.inr a) = 1 := rfl

/-- Unified field coordinate on `BVAlgebra R ι₀ ι₁` indexed by `ι₀ ⊕ ι₁`. -/
noncomputable def bvCoord : ι₀ ⊕ ι₁ → BVAlgebra R ι₀ ι₁
  | .inl i => bvEvenField i
  | .inr a => bvOddField a

@[simp, grind =] theorem bvCoord_inl (i : ι₀) :
    bvCoord (R := R) (ι₁ := ι₁) (.inl i) = bvEvenField i := rfl

@[simp, grind =] theorem bvCoord_inr (a : ι₁) :
    bvCoord (R := R) (ι₀ := ι₀) (.inr a) = bvOddField a := rfl

theorem bvCoord_mem (x : ι₀ ⊕ ι₁) : bvCoord (R := R) x ∈ bvGrading R ι₀ ι₁ (bvCoordParity x) := by
  cases x with
  | inl i => exact bvEvenField_mem_zero i
  | inr a => exact bvOddField_mem_one a

/-- Unified antifield coordinate on `BVAlgebra R ι₀ ι₁` indexed by `ι₀ ⊕ ι₁`. -/
noncomputable def bvAnti : ι₀ ⊕ ι₁ → BVAlgebra R ι₀ ι₁
  | .inl i => bvEvenAntifield i
  | .inr a => bvOddAntifield a

@[simp, grind =] theorem bvAnti_inl (i : ι₀) :
    bvAnti (R := R) (ι₁ := ι₁) (.inl i) = bvEvenAntifield i := rfl

@[simp, grind =] theorem bvAnti_inr (a : ι₁) :
    bvAnti (R := R) (ι₀ := ι₀) (.inr a) = bvOddAntifield a := rfl

theorem bvAnti_mem (x : ι₀ ⊕ ι₁) :
    bvAnti (R := R) x ∈ bvGrading R ι₀ ι₁ (bvCoordParity x + 1) := by
  cases x with
  | inl i => exact bvEvenAntifield_mem_one i
  | inr a =>
    rw [bvCoordParity_inr, show (1 : ZMod 2) + 1 = 0 by decide]
    exact bvOddAntifield_mem_zero a

/-- Unified coordinate Darboux derivative `∂ / ∂ξ^x` of parity `bvCoordParity x`. -/
noncomputable def bvDerivCoord : ι₀ ⊕ ι₁ → BVAlgebra R ι₀ ι₁ →ₗ[R] BVAlgebra R ι₀ ι₁
  | .inl i => bvDerivFieldEven i
  | .inr a => bvDerivFieldOdd a

@[simp, grind =] theorem bvDerivCoord_inl (i : ι₀) :
    bvDerivCoord (R := R) (ι₁ := ι₁) (.inl i) = bvDerivFieldEven i := rfl

@[simp, grind =] theorem bvDerivCoord_inr (a : ι₁) :
    bvDerivCoord (R := R) (ι₀ := ι₀) (.inr a) = bvDerivFieldOdd a := rfl

theorem isSuperderivation_bvDerivCoord (x : ι₀ ⊕ ι₁) :
    IsSuperderivation (bvGrading R ι₀ ι₁) (bvCoordParity x) (bvDerivCoord x) := by
  cases x with
  | inl i => exact isSuperderivation_bvDerivFieldEven i
  | inr a => exact isSuperderivation_bvDerivFieldOdd a

/-- Unified antifield Darboux derivative `∂ / ∂ξ_x^*` of parity `bvCoordParity x + 1`. -/
noncomputable def bvDerivAnti : ι₀ ⊕ ι₁ → BVAlgebra R ι₀ ι₁ →ₗ[R] BVAlgebra R ι₀ ι₁
  | .inl i => bvDerivAntifieldEven i
  | .inr a => bvDerivAntifieldOdd a

@[simp, grind =] theorem bvDerivAnti_inl (i : ι₀) :
    bvDerivAnti (R := R) (ι₁ := ι₁) (.inl i) = bvDerivAntifieldEven i := rfl

@[simp, grind =] theorem bvDerivAnti_inr (a : ι₁) :
    bvDerivAnti (R := R) (ι₀ := ι₀) (.inr a) = bvDerivAntifieldOdd a := rfl

theorem isSuperderivation_bvDerivAnti (x : ι₀ ⊕ ι₁) :
    IsSuperderivation (bvGrading R ι₀ ι₁) (bvCoordParity x + 1) (bvDerivAnti x) := by
  cases x with
  | inl i => exact isSuperderivation_bvDerivAntifieldEven i
  | inr a =>
    rw [bvCoordParity_inr, show (1 : ZMod 2) + 1 = 0 by decide]
    exact isSuperderivation_bvDerivAntifieldOdd a

@[simp, grind =] theorem bvDerivCoord_bvCoord_self (x : ι₀ ⊕ ι₁) :
    bvDerivCoord (R := R) x (bvCoord x) = 1 := by
  cases x <;> simp

@[simp, grind =] theorem bvDerivCoord_bvCoord_of_ne {x y : ι₀ ⊕ ι₁} (h : y ≠ x) :
    bvDerivCoord (R := R) x (bvCoord y) = 0 := by
  cases x <;> cases y <;> simp_all

@[simp, grind =] theorem bvDerivCoord_bvAnti (x y : ι₀ ⊕ ι₁) :
    bvDerivCoord (R := R) x (bvAnti y) = 0 := by
  cases x <;> cases y <;> simp

@[simp, grind =] theorem bvDerivAnti_bvCoord (x y : ι₀ ⊕ ι₁) :
    bvDerivAnti (R := R) x (bvCoord y) = 0 := by
  cases x <;> cases y <;> simp

@[simp, grind =] theorem bvDerivAnti_bvAnti_self (x : ι₀ ⊕ ι₁) :
    bvDerivAnti (R := R) x (bvAnti x) = 1 := by
  cases x <;> simp

@[simp, grind =] theorem bvDerivAnti_bvAnti_of_ne {x y : ι₀ ⊕ ι₁} (h : y ≠ x) :
    bvDerivAnti (R := R) x (bvAnti y) = 0 := by
  cases x <;> cases y <;> simp_all

end BVDef

end DifferentialGraded
