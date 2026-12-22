module

public import PaperLib.Algebra.Coalgebra.Cotensor.Power
public import PaperLib.Algebra.Coalgebra.Pointed
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Finset.NatAntidiagonal

import Mathlib.LinearAlgebra.DirectSum.TensorProduct

/-!
# The Cotensor Coalgebra `Coalgebra.CotensorCoalgebra`

This module constructs the cotensor coalgebra `Coalgebra.CotensorCoalgebra K S M` over a field `K`
for an `(S, S)`-bicomodule `M` over a `K`-coalgebra `S`, together with its canonical grading,
pointedness when `S = G →₀ K`, coalgebra retraction onto `S`, and induced `(S, S)`-bicomodule
structure:

1. **Carrier, grading, and coalgebra structure**:
   - `Coalgebra.CotensorCoalgebra K S M`: structure wrapping `⨁ n : ℕ, cotensorPower K S M n`,
     equipped with `AddCommGroup`, `Module K`, inclusions `Coalgebra.cotensorIncl n`, projections
     `Coalgebra.cotensorProj n`, and graded subspaces `Coalgebra.cotensorGrade n`.
   - `Coalgebra.instCoalgebraCotensorCoalgebra`: deconcatenation coalgebra structure with
     comultiplication on degree `n` given by summing `(cotensorIncl ij.1 ⊗ cotensorIncl ij.2)`
     applied to `cotensorSplit K S M ij.1 ij.2` over `Finset.antidiagonal n`, and counit supported
     in degree `0` via `Coalgebra.counit ∘ cotensorPowerZeroEquiv`.
2. **Retraction, pointedness, and induced `(S, S)`-bicomodule structure**:
   - `Coalgebra.cotensorInclZero : S →ₗc[K] CotensorCoalgebra K S M` and
     `Coalgebra.cotensorRetract : CotensorCoalgebra K S M →ₗc[K] S` with
     `cotensorRetract.comp cotensorInclZero = CoalgHom.id K S`, plus
     `Coalgebra.cotensorProjOne : CotensorCoalgebra K S M →ₗ[K] M`.
   - `Coalgebra.isPointed_cotensorCoalgebra_finsupp`: `CotensorCoalgebra K (G →₀ K) M` is pointed.
   - `Coalgebra.cotensorLeftComodule`, `Coalgebra.cotensorRightComodule`,
     `Coalgebra.cotensorBicomodule`: induced `(S, S)`-bicomodule structure via `cotensorRetract`,
     matching the degreewise coactions on `cotensorPower K S M n`.

Kernel conilpotency of `cotensorRetract`, the Nichols–Radford universal property of
`Coalgebra.CotensorCoalgebra`, and rational non-vacuity witnesses are developed in
`PaperLib.Algebra.Coalgebra.Cotensor.Cofree`.

## Main declarations

- `Coalgebra.CotensorCoalgebra`, `Coalgebra.cotensorIncl`, `Coalgebra.cotensorProj`,
  `Coalgebra.instCoalgebraCotensorCoalgebra`, `Coalgebra.cotensorComul_cotensorIncl`,
  `Coalgebra.cotensorCounit_cotensorIncl`.
- `Coalgebra.cotensorInclZero`, `Coalgebra.cotensorRetract`,
  `Coalgebra.cotensorRetract_comp_cotensorInclZero`, `Coalgebra.cotensorProjOne`,
  `Coalgebra.cotensorGrade`, `Coalgebra.cotensorGrade_zero`, `Coalgebra.iSup_cotensorGrade_eq_top`,
  `Coalgebra.comul_mem_cotensorGrade`, `Coalgebra.isPointed_cotensorCoalgebra_finsupp`.
- `Coalgebra.cotensorLeftCoact`, `Coalgebra.cotensorRightCoact`, `Coalgebra.cotensorLeftComodule`,
  `Coalgebra.cotensorRightComodule`, `Coalgebra.cotensorBicomodule`,
  `Coalgebra.cotensorIncl_lcoact`, `Coalgebra.cotensorIncl_coact`,
  `Coalgebra.cotensorProj_lcoact`, `Coalgebra.cotensorProj_coact`.

## References

* Yang Mo, *The structure of simply colored coalgebras*, arXiv:2301.08462 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct DirectSum

namespace Coalgebra

universe u v w x y

section Helpers

private lemma lTensor_rTensor_assoc {R : Type*} [CommSemiring R] (A B C : Type*) {D : Type*}
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D] (f : B →ₗ[R] D) :
    (f.rTensor C).lTensor A ∘ₗ (_root_.TensorProduct.assoc R A B C).toLinearMap =
      (_root_.TensorProduct.assoc R A D C).toLinearMap ∘ₗ (f.lTensor A).rTensor C :=
  _root_.TensorProduct.map_map_comp_assoc_eq
    (LinearMap.id : A →ₗ[R] A) f (LinearMap.id : C →ₗ[R] C)

private lemma lTensor_lTensor_assoc {R : Type*} [CommSemiring R] (A B : Type*) {C D : Type*}
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D] (f : C →ₗ[R] D) :
    (f.lTensor B).lTensor A ∘ₗ (_root_.TensorProduct.assoc R A B C).toLinearMap =
      (_root_.TensorProduct.assoc R A B D).toLinearMap ∘ₗ f.lTensor (A ⊗[R] B) := by
  simpa only [LinearMap.lTensor_def, _root_.TensorProduct.map_id] using
    _root_.TensorProduct.map_map_comp_assoc_eq
      (LinearMap.id : A →ₗ[R] A) (LinearMap.id : B →ₗ[R] B) f

private lemma rTensor_rTensor_assoc {R : Type*} [CommSemiring R] (B C : Type*) {A D : Type*}
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D] (f : A →ₗ[R] D) :
    f.rTensor (B ⊗[R] C) ∘ₗ (_root_.TensorProduct.assoc R A B C).toLinearMap =
      (_root_.TensorProduct.assoc R D B C).toLinearMap ∘ₗ (f.rTensor B).rTensor C :=
  _root_.TensorProduct.ext_threefold fun _ _ _ ↦ rfl

end Helpers

/-! ### 1. Carrier, degree inclusions/projections, and `Coalgebra` structure -/

section Carrier

variable (K : Type u) (S : Type v) (M : Type w)
  [Field K] [AddCommGroup S] [Module K S] [Coalgebra K S]
  [AddCommGroup M] [Module K M] [LeftComodule K S M] [TauCeti.Comodule K S M]
  [Bicomodule K S S M]

/-- The direct-sum cotensor coalgebra `⨁ n : ℕ, cotensorPower K S M n` associated to an
`(S, S)`-bicomodule `M` over a `K`-coalgebra `S`. -/
@[ext] structure CotensorCoalgebra where
  /-- Underlying `ℕ`-graded direct-sum element in `⨁ n : ℕ, cotensorPower K S M n`. -/
  toDirectSum : ⨁ n : ℕ, cotensorPower K S M n

namespace CotensorCoalgebra

variable {K S M}

/-- Wrap an element of `⨁ n : ℕ, cotensorPower K S M n` in `CotensorCoalgebra K S M`. -/
abbrev ofDirectSum (x : ⨁ n : ℕ, cotensorPower K S M n) : CotensorCoalgebra K S M := ⟨x⟩

@[simp] theorem toDirectSum_ofDirectSum (x : ⨁ n : ℕ, cotensorPower K S M n) :
    (ofDirectSum x).toDirectSum = x := (rfl)

@[simp] theorem ofDirectSum_toDirectSum (x : CotensorCoalgebra K S M) :
    ofDirectSum x.toDirectSum = x := by
  cases x; rfl

noncomputable instance instZero : Zero (CotensorCoalgebra K S M) := ⟨⟨0⟩⟩

noncomputable instance instAdd : Add (CotensorCoalgebra K S M) :=
    ⟨fun x y ↦ ⟨x.toDirectSum + y.toDirectSum⟩⟩

noncomputable instance instNeg : Neg (CotensorCoalgebra K S M) := ⟨fun x ↦ ⟨-x.toDirectSum⟩⟩

noncomputable instance instSub : Sub (CotensorCoalgebra K S M) :=
    ⟨fun x y ↦ ⟨x.toDirectSum - y.toDirectSum⟩⟩

noncomputable instance instSMulNat : SMul ℕ (CotensorCoalgebra K S M) :=
    ⟨fun n x ↦ ⟨n • x.toDirectSum⟩⟩

noncomputable instance instSMulInt : SMul ℤ (CotensorCoalgebra K S M) :=
    ⟨fun n x ↦ ⟨n • x.toDirectSum⟩⟩

noncomputable instance instSMulK : SMul K (CotensorCoalgebra K S M) :=
    ⟨fun r x ↦ ⟨r • x.toDirectSum⟩⟩

@[simp] theorem toDirectSum_zero : (0 : CotensorCoalgebra K S M).toDirectSum = 0 := (rfl)

@[simp] theorem toDirectSum_add (x y : CotensorCoalgebra K S M) :
    (x + y).toDirectSum = x.toDirectSum + y.toDirectSum := (rfl)

@[simp] theorem toDirectSum_neg (x : CotensorCoalgebra K S M) :
    (-x).toDirectSum = -x.toDirectSum := (rfl)

@[simp] theorem toDirectSum_sub (x y : CotensorCoalgebra K S M) :
    (x - y).toDirectSum = x.toDirectSum - y.toDirectSum := (rfl)

@[simp] theorem toDirectSum_smul (r : K) (x : CotensorCoalgebra K S M) :
    (r • x).toDirectSum = r • x.toDirectSum := (rfl)

noncomputable instance instAddCommGroup : AddCommGroup (CotensorCoalgebra K S M) where
  add := (· + ·)
  add_assoc a b c := by ext i; exact add_assoc _ _ _
  zero := 0
  zero_add a := by ext i; exact zero_add _
  add_zero a := by ext i; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero a := by apply CotensorCoalgebra.ext; exact zero_nsmul _
  nsmul_succ n a := by apply CotensorCoalgebra.ext; exact succ_nsmul _ _
  neg := (-·)
  sub := (· - ·)
  sub_eq_add_neg a b := by apply CotensorCoalgebra.ext; exact sub_eq_add_neg _ _
  zsmul := (· • ·)
  zsmul_zero' a := by apply CotensorCoalgebra.ext; exact zero_zsmul _
  zsmul_succ' n a := by
    apply CotensorCoalgebra.ext; exact SubNegMonoid.zsmul_succ' n a.toDirectSum
  zsmul_neg' n a := by
    apply CotensorCoalgebra.ext; exact SubNegMonoid.zsmul_neg' n a.toDirectSum
  neg_add_cancel a := by apply CotensorCoalgebra.ext; exact neg_add_cancel _
  add_comm a b := by apply CotensorCoalgebra.ext; exact add_comm _ _

noncomputable instance instModule : Module K (CotensorCoalgebra K S M) where
  smul := (· • ·)
  one_smul a := by apply CotensorCoalgebra.ext; exact one_smul K _
  mul_smul r s a := by apply CotensorCoalgebra.ext; exact mul_smul r s _
  smul_zero r := by apply CotensorCoalgebra.ext; exact smul_zero r
  smul_add r a b := by apply CotensorCoalgebra.ext; exact smul_add r _ _
  add_smul r s a := by apply CotensorCoalgebra.ext; exact add_smul r s _
  zero_smul a := by apply CotensorCoalgebra.ext; exact zero_smul K _

variable (K S M)

/-- Canonical `K`-linear equivalence
`CotensorCoalgebra K S M ≃ₗ[K] ⨁ n : ℕ, cotensorPower K S M n`. -/
noncomputable def toDirectSumEquiv :
    CotensorCoalgebra K S M ≃ₗ[K] ⨁ n : ℕ, cotensorPower K S M n where
  toFun := toDirectSum
  invFun := ofDirectSum
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toDirectSumEquiv_apply (x : CotensorCoalgebra K S M) :
    toDirectSumEquiv K S M x = x.toDirectSum := (rfl)

@[simp] theorem toDirectSumEquiv_symm_apply (x : ⨁ n : ℕ, cotensorPower K S M n) :
    (toDirectSumEquiv K S M).symm x = ofDirectSum x := (rfl)

end CotensorCoalgebra

/-- Degree-`n` inclusion `cotensorPower K S M n →ₗ[K] CotensorCoalgebra K S M`. -/
noncomputable def cotensorIncl (n : ℕ) :
    cotensorPower K S M n →ₗ[K] CotensorCoalgebra K S M :=
  (CotensorCoalgebra.toDirectSumEquiv K S M).symm.toLinearMap ∘ₗ
    DirectSum.lof K ℕ (cotensorPower K S M) n

/-- Degree-`n` projection `CotensorCoalgebra K S M →ₗ[K] cotensorPower K S M n`. -/
noncomputable def cotensorProj (n : ℕ) :
    CotensorCoalgebra K S M →ₗ[K] cotensorPower K S M n :=
  DirectSum.component K ℕ (cotensorPower K S M) n ∘ₗ
    (CotensorCoalgebra.toDirectSumEquiv K S M).toLinearMap

variable {K S M}

theorem cotensorIncl_def (n : ℕ) :
    cotensorIncl K S M n =
      (CotensorCoalgebra.toDirectSumEquiv K S M).symm.toLinearMap ∘ₗ
        DirectSum.lof K ℕ (cotensorPower K S M) n := (rfl)

theorem cotensorProj_def (n : ℕ) :
    cotensorProj K S M n =
      DirectSum.component K ℕ (cotensorPower K S M) n ∘ₗ
        (CotensorCoalgebra.toDirectSumEquiv K S M).toLinearMap := (rfl)

@[simp] theorem cotensorProj_cotensorIncl_self (n : ℕ) (x : cotensorPower K S M n) :
    cotensorProj K S M n (cotensorIncl K S M n x) = x :=
  DirectSum.component.lof_self K n x

@[simp] theorem cotensorProj_comp_cotensorIncl_self (n : ℕ) :
    cotensorProj K S M n ∘ₗ cotensorIncl K S M n = LinearMap.id :=
  LinearMap.ext (cotensorProj_cotensorIncl_self n)

theorem cotensorProj_cotensorIncl_of_ne {m n : ℕ} (hmn : m ≠ n) (x : cotensorPower K S M m) :
    cotensorProj K S M n (cotensorIncl K S M m x) = 0 := by
  change (DirectSum.lof K ℕ (cotensorPower K S M) m x) n = 0
  rw [DirectSum.lof_eq_of]
  exact DirectSum.of_eq_of_ne m n x hmn.symm

theorem cotensorIncl_injective (n : ℕ) : Function.Injective (cotensorIncl K S M n) :=
  Function.LeftInverse.injective (cotensorProj_cotensorIncl_self n)

theorem cotensorProj_ext {x y : CotensorCoalgebra K S M}
    (h : ∀ n : ℕ, cotensorProj K S M n x = cotensorProj K S M n y) : x = y := by
  apply (CotensorCoalgebra.toDirectSumEquiv K S M).injective
  exact DirectSum.ext_component K h

@[ext] theorem cotensorLinearMap_ext {N : Type*} [AddCommMonoid N] [Module K N]
    {f g : CotensorCoalgebra K S M →ₗ[K] N}
    (h : ∀ n : ℕ, f ∘ₗ cotensorIncl K S M n = g ∘ₗ cotensorIncl K S M n) : f = g := by
  let e := (CotensorCoalgebra.toDirectSumEquiv K S M).symm
  have hcomp : f ∘ₗ e.toLinearMap = g ∘ₗ e.toLinearMap := by
    apply DirectSum.linearMap_ext K
    intro n
    simpa only [e, cotensorIncl, LinearMap.comp_assoc] using h n
  calc
    f = (f ∘ₗ e.toLinearMap) ∘ₗ e.symm.toLinearMap := by
        ext x; simp
    _ = (g ∘ₗ e.toLinearMap) ∘ₗ e.symm.toLinearMap := by rw [hcomp]
    _ = g := by ext x; simp

theorem cotensorProj_support_finite (x : CotensorCoalgebra K S M) :
    ∃ N : ℕ, ∀ n ≥ N, cotensorProj K S M n x = 0 := by
  classical
  refine ⟨x.toDirectSum.support.sup id + 1, fun n hn ↦ ?_⟩
  by_contra hne
  have hmem : n ∈ x.toDirectSum.support := DFinsupp.mem_support_iff.mpr hne
  have hle : n ≤ x.toDirectSum.support.sup id := Finset.le_sup (f := id) hmem
  omega

theorem cotensorCoalgebra_eq_sum_cotensorIncl (x : CotensorCoalgebra K S M) {N : ℕ}
    (hN : ∀ n ≥ N, cotensorProj K S M n x = 0) :
    x = ∑ n ∈ Finset.range N, cotensorIncl K S M n (cotensorProj K S M n x) := by
  apply cotensorProj_ext
  intro m
  rw [map_sum]
  by_cases hm : m < N
  · rw [Finset.sum_eq_single m]
    · exact (cotensorProj_cotensorIncl_self (K := K) (S := S) (M := M) m _).symm
    · intro n _ hnm; exact cotensorProj_cotensorIncl_of_ne hnm _
    · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
  · rw [hN m (not_lt.mp hm)]
    refine (Finset.sum_eq_zero fun n hn ↦
      cotensorProj_cotensorIncl_of_ne (fun hnm ↦ ?_) _).symm
    have hlt := Finset.mem_range.mp hn
    omega

/-- Universal `K`-linear map out of `CotensorCoalgebra K S M` defined on homogeneous components. -/
noncomputable def cotensorLinearMap {N : Type*} [AddCommMonoid N] [Module K N]
    (φ : ∀ n : ℕ, cotensorPower K S M n →ₗ[K] N) :
    CotensorCoalgebra K S M →ₗ[K] N :=
  DirectSum.toModule K ℕ N φ ∘ₗ (CotensorCoalgebra.toDirectSumEquiv K S M).toLinearMap

@[simp] theorem cotensorLinearMap_cotensorIncl {N : Type*} [AddCommMonoid N] [Module K N]
    (φ : ∀ n : ℕ, cotensorPower K S M n →ₗ[K] N) (n : ℕ) (x : cotensorPower K S M n) :
    cotensorLinearMap φ (cotensorIncl K S M n x) = φ n x := by
  simp only [cotensorLinearMap, cotensorIncl, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    CotensorCoalgebra.toDirectSumEquiv_apply, CotensorCoalgebra.toDirectSumEquiv_symm_apply,
    DirectSum.toModule_lof]

/-- Degree-`(i, j)` bilinear projection on
`CotensorCoalgebra K S M ⊗[K] CotensorCoalgebra K S M`. -/
noncomputable def cotensorTensorProj (i j : ℕ) :
    CotensorCoalgebra K S M ⊗[K] CotensorCoalgebra K S M →ₗ[K]
      cotensorPower K S M i ⊗[K] cotensorPower K S M j :=
  _root_.TensorProduct.map (cotensorProj K S M i) (cotensorProj K S M j)

theorem cotensorTensorProj_def (i j : ℕ) :
    cotensorTensorProj (K := K) (S := S) (M := M) i j =
      _root_.TensorProduct.map (cotensorProj K S M i) (cotensorProj K S M j) := (rfl)

private lemma cotensorTensorProj_eq_zero_or_apply (i j p q : ℕ)
    (t : cotensorPower K S M p ⊗[K] cotensorPower K S M q) :
    cotensorTensorProj (K := K) (S := S) (M := M) i j
        (_root_.TensorProduct.map (cotensorIncl K S M p) (cotensorIncl K S M q) t) =
      if hp : p = i then
        if hq : q = j then
          _root_.TensorProduct.map (cotensorPowerCongr K S M hp).toLinearMap
            (cotensorPowerCongr K S M hq).toLinearMap t
        else 0
      else 0 := by
  induction t using _root_.TensorProduct.inductionOn with
  | tmul a b =>
    simp only [cotensorTensorProj, _root_.TensorProduct.map_tmul]
    by_cases hp : p = i
    · subst hp
      by_cases hq : q = j
      · subst hq
        simp [cotensorProj_cotensorIncl_self, cotensorPowerCongr_self]
      · simp [hq, cotensorProj_cotensorIncl_of_ne hq]
    · simp [hp, cotensorProj_cotensorIncl_of_ne hp]
  | add t₁ t₂ h₁ h₂ =>
    simp only [map_add, h₁, h₂]
    split_ifs <;> simp

private lemma cotensorTensor_ext_comp {N : Type*} [AddCommGroup N] [Module K N]
    {f g : CotensorCoalgebra K S M ⊗[K] CotensorCoalgebra K S M →ₗ[K] N}
    (h : ∀ (p q : ℕ) (x : cotensorPower K S M p) (y : cotensorPower K S M q),
      f (cotensorIncl K S M p x ⊗ₜ[K] cotensorIncl K S M q y) =
        g (cotensorIncl K S M p x ⊗ₜ[K] cotensorIncl K S M q y)) : f = g := by
  apply _root_.TensorProduct.ext'
  intro u v
  obtain ⟨Nu, hNu⟩ := cotensorProj_support_finite u
  obtain ⟨Nv, hNv⟩ := cotensorProj_support_finite v
  rw [cotensorCoalgebra_eq_sum_cotensorIncl u hNu, cotensorCoalgebra_eq_sum_cotensorIncl v hNv,
    _root_.TensorProduct.sum_tmul]
  simp only [_root_.TensorProduct.tmul_sum, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ h p q _ _

private lemma cotensorThree_ext_comp {N : Type*} [AddCommGroup N] [Module K N]
    {f g : CotensorCoalgebra K S M ⊗[K]
        (CotensorCoalgebra K S M ⊗[K] CotensorCoalgebra K S M) →ₗ[K] N}
    (h : ∀ (p q r : ℕ) (x : cotensorPower K S M p) (y : cotensorPower K S M q)
        (z : cotensorPower K S M r),
      f (cotensorIncl K S M p x ⊗ₜ[K] (cotensorIncl K S M q y ⊗ₜ[K] cotensorIncl K S M r z)) =
        g (cotensorIncl K S M p x ⊗ₜ[K]
          (cotensorIncl K S M q y ⊗ₜ[K] cotensorIncl K S M r z))) : f = g := by
  apply _root_.TensorProduct.ext'
  intro u t
  obtain ⟨Nu, hNu⟩ := cotensorProj_support_finite u
  rw [cotensorCoalgebra_eq_sum_cotensorIncl u hNu, _root_.TensorProduct.sum_tmul, map_sum,
    map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  induction t using _root_.TensorProduct.inductionOn with
  | tmul v w =>
    obtain ⟨Nv, hNv⟩ := cotensorProj_support_finite v
    obtain ⟨Nw, hNw⟩ := cotensorProj_support_finite w
    rw [cotensorCoalgebra_eq_sum_cotensorIncl v hNv, cotensorCoalgebra_eq_sum_cotensorIncl w hNw,
      _root_.TensorProduct.sum_tmul, _root_.TensorProduct.tmul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [_root_.TensorProduct.tmul_sum, _root_.TensorProduct.tmul_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ h p q r _ _ _
  | add t₁ t₂ h₁ h₂ => simp only [_root_.TensorProduct.tmul_add, map_add, h₁, h₂]

/-- Degreewise tensor extensionality on `CotensorCoalgebra K S M ⊗[K] CotensorCoalgebra K S M`:
two tensors are equal iff all their degree-`(i, j)` projections `cotensorTensorProj K S M i j`
coincide. -/
theorem cotensorTensor_ext
    {t₁ t₂ : CotensorCoalgebra K S M ⊗[K] CotensorCoalgebra K S M}
    (h : ∀ i j : ℕ, cotensorTensorProj (K := K) (S := S) (M := M) i j t₁ =
      cotensorTensorProj (K := K) (S := S) (M := M) i j t₂) : t₁ = t₂ := by
  let F₂ : ℕ × ℕ → Type _ := fun ij ↦ cotensorPower K S M ij.1 ⊗[K] cotensorPower K S M ij.2
  let e : CotensorCoalgebra K S M ⊗[K] CotensorCoalgebra K S M ≃ₗ[K] ⨁ ij : ℕ × ℕ, F₂ ij :=
    (_root_.TensorProduct.congr (CotensorCoalgebra.toDirectSumEquiv K S M)
      (CotensorCoalgebra.toDirectSumEquiv K S M)).trans
      (_root_.TensorProduct.directSum K K (cotensorPower K S M) (cotensorPower K S M))
  apply e.injective
  apply DirectSum.ext_component K
  rintro ⟨i, j⟩
  suffices hcomp : DirectSum.component K (ℕ × ℕ) F₂ (i, j) ∘ₗ e.toLinearMap =
      cotensorTensorProj (K := K) (S := S) (M := M) i j from
    (LinearMap.congr_fun hcomp t₁).trans ((h i j).trans (LinearMap.congr_fun hcomp t₂).symm)
  refine cotensorTensor_ext_comp fun p q x y ↦ ?_
  have hL : cotensorProj K S M i (cotensorIncl K S M p x) =
      if hp : p = i then cotensorPowerCongr K S M hp x else 0 := by
    by_cases hp : p = i
    · subst hp; simp [cotensorProj_cotensorIncl_self, cotensorPowerCongr_self]
    · simp [hp, cotensorProj_cotensorIncl_of_ne hp]
  have hR : cotensorProj K S M j (cotensorIncl K S M q y) =
      if hq : q = j then cotensorPowerCongr K S M hq y else 0 := by
    by_cases hq : q = j
    · subst hq; simp [cotensorProj_cotensorIncl_self, cotensorPowerCongr_self]
    · simp [hq, cotensorProj_cotensorIncl_of_ne hq]
  have he : e (cotensorIncl K S M p x ⊗ₜ[K] cotensorIncl K S M q y) =
      DirectSum.lof K (ℕ × ℕ) F₂ (p, q) (x ⊗ₜ[K] y) := by
    change _root_.TensorProduct.directSum K K (cotensorPower K S M) (cotensorPower K S M)
        (DirectSum.lof K ℕ (cotensorPower K S M) p x ⊗ₜ[K]
          DirectSum.lof K ℕ (cotensorPower K S M) q y) = _
    rw [_root_.TensorProduct.directSum_lof_tmul_lof]
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he]
  change DirectSum.component K (ℕ × ℕ) F₂ (i, j)
      (DirectSum.lof K (ℕ × ℕ) F₂ (p, q) (x ⊗ₜ[K] y)) =
    cotensorProj K S M i (cotensorIncl K S M p x) ⊗ₜ[K]
      cotensorProj K S M j (cotensorIncl K S M q y)
  rw [hL, hR]
  by_cases hp : p = i <;> by_cases hq : q = j
  · subst hp; subst hq
    simp [DirectSum.component.lof_self, cotensorPowerCongr_self]
  · simp [hp, hq, DirectSum.component.of]
  · simp [hp, hq, DirectSum.component.of]
  · simp [hp, hq, DirectSum.component.of]

private noncomputable def cotensorThreeProj (i j k : ℕ) :
    CotensorCoalgebra K S M ⊗[K] (CotensorCoalgebra K S M ⊗[K] CotensorCoalgebra K S M) →ₗ[K]
      cotensorPower K S M i ⊗[K] (cotensorPower K S M j ⊗[K] cotensorPower K S M k) :=
  _root_.TensorProduct.map (cotensorProj K S M i)
    (_root_.TensorProduct.map (cotensorProj K S M j) (cotensorProj K S M k))

private lemma cotensorThree_ext
    {t₁ t₂ : CotensorCoalgebra K S M ⊗[K] (CotensorCoalgebra K S M ⊗[K] CotensorCoalgebra K S M)}
    (h : ∀ i j k : ℕ, cotensorThreeProj (K := K) (S := S) (M := M) i j k t₁ =
      cotensorThreeProj (K := K) (S := S) (M := M) i j k t₂) : t₁ = t₂ := by
  let F₂ : ℕ × ℕ → Type _ := fun jk ↦ cotensorPower K S M jk.1 ⊗[K] cotensorPower K S M jk.2
  let F₃ : ℕ × (ℕ × ℕ) → Type _ :=
    fun ijk ↦ cotensorPower K S M ijk.1 ⊗[K] F₂ ijk.2
  let e₂ : CotensorCoalgebra K S M ⊗[K] CotensorCoalgebra K S M ≃ₗ[K] ⨁ jk : ℕ × ℕ, F₂ jk :=
    (_root_.TensorProduct.congr (CotensorCoalgebra.toDirectSumEquiv K S M)
      (CotensorCoalgebra.toDirectSumEquiv K S M)).trans
      (_root_.TensorProduct.directSum K K (cotensorPower K S M) (cotensorPower K S M))
  let e₃ : CotensorCoalgebra K S M ⊗[K] (CotensorCoalgebra K S M ⊗[K] CotensorCoalgebra K S M) ≃ₗ[K]
      ⨁ ijk : ℕ × (ℕ × ℕ), F₃ ijk :=
    (_root_.TensorProduct.congr (CotensorCoalgebra.toDirectSumEquiv K S M) e₂).trans
      (_root_.TensorProduct.directSum K K (cotensorPower K S M) F₂)
  apply e₃.injective
  apply DirectSum.ext_component K
  rintro ⟨i, ⟨j, k⟩⟩
  suffices hcomp : DirectSum.component K (ℕ × (ℕ × ℕ)) F₃ (i, (j, k)) ∘ₗ e₃.toLinearMap =
      cotensorThreeProj (K := K) (S := S) (M := M) i j k from
    (LinearMap.congr_fun hcomp t₁).trans ((h i j k).trans (LinearMap.congr_fun hcomp t₂).symm)
  refine cotensorThree_ext_comp fun p q r x y z ↦ ?_
  have he₂ : e₂ (cotensorIncl K S M q y ⊗ₜ[K] cotensorIncl K S M r z) =
      DirectSum.lof K (ℕ × ℕ) F₂ (q, r) (y ⊗ₜ[K] z) := by
    change _root_.TensorProduct.directSum K K (cotensorPower K S M) (cotensorPower K S M)
        (DirectSum.lof K ℕ (cotensorPower K S M) q y ⊗ₜ[K]
          DirectSum.lof K ℕ (cotensorPower K S M) r z) = _
    rw [_root_.TensorProduct.directSum_lof_tmul_lof]
  have he₃ : e₃ (cotensorIncl K S M p x ⊗ₜ[K]
        (cotensorIncl K S M q y ⊗ₜ[K] cotensorIncl K S M r z)) =
      DirectSum.lof K (ℕ × (ℕ × ℕ)) F₃ (p, (q, r)) (x ⊗ₜ[K] (y ⊗ₜ[K] z)) := by
    change _root_.TensorProduct.directSum K K (cotensorPower K S M) F₂
        (DirectSum.lof K ℕ (cotensorPower K S M) p x ⊗ₜ[K]
          e₂ (cotensorIncl K S M q y ⊗ₜ[K] cotensorIncl K S M r z)) = _
    rw [he₂, _root_.TensorProduct.directSum_lof_tmul_lof]
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he₃]
  have h1 : cotensorProj K S M i (cotensorIncl K S M p x) =
      if hp : p = i then cotensorPowerCongr K S M hp x else 0 := by
    by_cases hp : p = i
    · subst hp; simp [cotensorProj_cotensorIncl_self, cotensorPowerCongr_self]
    · simp [hp, cotensorProj_cotensorIncl_of_ne hp]
  have h2 : cotensorProj K S M j (cotensorIncl K S M q y) =
      if hq : q = j then cotensorPowerCongr K S M hq y else 0 := by
    by_cases hq : q = j
    · subst hq; simp [cotensorProj_cotensorIncl_self, cotensorPowerCongr_self]
    · simp [hq, cotensorProj_cotensorIncl_of_ne hq]
  have h3 : cotensorProj K S M k (cotensorIncl K S M r z) =
      if hr : r = k then cotensorPowerCongr K S M hr z else 0 := by
    by_cases hr : r = k
    · subst hr; simp [cotensorProj_cotensorIncl_self, cotensorPowerCongr_self]
    · simp [hr, cotensorProj_cotensorIncl_of_ne hr]
  change DirectSum.component K (ℕ × (ℕ × ℕ)) F₃ (i, (j, k))
      (DirectSum.lof K (ℕ × (ℕ × ℕ)) F₃ (p, (q, r)) (x ⊗ₜ[K] (y ⊗ₜ[K] z))) =
    cotensorProj K S M i (cotensorIncl K S M p x) ⊗ₜ[K]
      (cotensorProj K S M j (cotensorIncl K S M q y) ⊗ₜ[K]
        cotensorProj K S M k (cotensorIncl K S M r z))
  rw [h1, h2, h3]
  by_cases hp : p = i <;> by_cases hq : q = j <;> by_cases hr : r = k
  · subst hp; subst hq; subst hr
    simp [DirectSum.component.lof_self, cotensorPowerCongr_self]
  · simp [hp, hq, hr, DirectSum.component.of]
  · simp [hp, hq, hr, DirectSum.component.of]
  · simp [hp, hq, hr, DirectSum.component.of]
  · simp [hp, hq, hr, DirectSum.component.of]
  · simp [hp, hq, hr, DirectSum.component.of]
  · simp [hp, hq, hr, DirectSum.component.of]
  · simp [hp, hq, hr, DirectSum.component.of]

/-- `CoalgebraStruct` on `CotensorCoalgebra K S M` with deconcatenation comultiplication and
degree-`0` counit. -/
noncomputable instance instCoalgebraStructCotensorCoalgebra :
    CoalgebraStruct K (CotensorCoalgebra K S M) where
  comul := cotensorLinearMap fun n ↦ ∑ ij ∈ Finset.antidiagonal n,
    if hij : ij.1 + ij.2 = n then
      _root_.TensorProduct.map (cotensorIncl K S M ij.1) (cotensorIncl K S M ij.2) ∘ₗ
        cotensorSplit K S M ij.1 ij.2 ∘ₗ
        (cotensorPowerCongr K S M hij.symm).toLinearMap
    else 0
  counit := cotensorLinearMap fun
    | 0 => Coalgebra.counit (R := K) (A := S) ∘ₗ (cotensorPowerZeroEquiv K S M).toLinearMap
    | _ + 1 => 0

@[simp] theorem cotensorComul_cotensorIncl (n : ℕ) (x : cotensorPower K S M n) :
    Coalgebra.comul (R := K) (cotensorIncl K S M n x) =
      ∑ ij ∈ Finset.antidiagonal n,
        if hij : ij.1 + ij.2 = n then
          _root_.TensorProduct.map (cotensorIncl K S M ij.1) (cotensorIncl K S M ij.2)
            (cotensorSplit K S M ij.1 ij.2 (cotensorPowerCongr K S M hij.symm x))
        else 0 := by
  change cotensorLinearMap _ (cotensorIncl K S M n x) = _
  rw [cotensorLinearMap_cotensorIncl]
  simp only [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  split_ifs <;> rfl

@[simp] theorem cotensorCounit_cotensorIncl_zero (x : cotensorPower K S M 0) :
    Coalgebra.counit (R := K) (cotensorIncl K S M 0 x) =
      Coalgebra.counit (R := K) (cotensorPowerZeroEquiv K S M x) := by
  change cotensorLinearMap _ (cotensorIncl K S M 0 x) = _
  rw [cotensorLinearMap_cotensorIncl]
  rfl

@[simp] theorem cotensorCounit_cotensorIncl_succ (n : ℕ) (x : cotensorPower K S M (n + 1)) :
    Coalgebra.counit (R := K) (cotensorIncl K S M (n + 1) x) = 0 := by
  change cotensorLinearMap _ (cotensorIncl K S M (n + 1) x) = _
  rw [cotensorLinearMap_cotensorIncl]
  rfl

/-- The degree-`(i, j)` tensor projection on the comultiplication of `cotensorIncl K S M n x`
vanishes unless `i + j = n`, where it equals `cotensorSplit K S M i j`. -/
theorem cotensorTensorProj_comul_cotensorIncl (n i j : ℕ) (x : cotensorPower K S M n) :
    cotensorTensorProj (K := K) (S := S) (M := M) i j
        (Coalgebra.comul (R := K) (cotensorIncl K S M n x)) =
      if hij : i + j = n then
        cotensorSplit K S M i j (cotensorPowerCongr K S M hij.symm x)
      else 0 := by
  rw [cotensorComul_cotensorIncl, map_sum]
  by_cases hij : i + j = n
  · simp only [hij, ↓reduceDIte]
    have hmem : (i, j) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr hij
    rw [Finset.sum_eq_single (i, j)]
    · simp only [hij, ↓reduceDIte, cotensorTensorProj_eq_zero_or_apply]
      have hid : _root_.TensorProduct.map
          (cotensorPowerCongr K S M (rfl : i = i)).toLinearMap
          (cotensorPowerCongr K S M (rfl : j = j)).toLinearMap = LinearMap.id := by
        apply _root_.TensorProduct.ext'; intro a b
        simp only [_root_.TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
          cotensorPowerCongr_self, LinearMap.id_apply]
      exact LinearMap.congr_fun hid _
    · rintro ⟨a, b⟩ hab hne
      have hab' : a + b = n := Finset.mem_antidiagonal.mp hab
      simp only [hab', ↓reduceDIte, cotensorTensorProj_eq_zero_or_apply]
      split_ifs with ha hb
      · subst ha; subst hb; exact absurd rfl hne
      · rfl
      · rfl
    · intro hnot; exact absurd hmem hnot
  · simp only [hij, ↓reduceDIte]
    refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
    have hab' : a + b = n := Finset.mem_antidiagonal.mp hab
    simp only [hab', ↓reduceDIte, cotensorTensorProj_eq_zero_or_apply]
    split_ifs with ha hb
    · subst ha; subst hb; exact absurd hab' hij
    · rfl
    · rfl

/-- The degree-`(i, j)` tensor projection of `Coalgebra.comul x` equals `cotensorSplit K S M i j`
applied to the degree-`(i + j)` projection of `x`. -/
theorem cotensorTensorProj_comul (i j : ℕ) (x : CotensorCoalgebra K S M) :
    cotensorTensorProj (K := K) (S := S) (M := M) i j (Coalgebra.comul (R := K) x) =
      cotensorSplit K S M i j (cotensorProj K S M (i + j) x) := by
  obtain ⟨N, hN⟩ := cotensorProj_support_finite x
  conv_lhs => rw [cotensorCoalgebra_eq_sum_cotensorIncl x hN, map_sum, map_sum]
  simp_rw [cotensorTensorProj_comul_cotensorIncl]
  by_cases hlt : i + j < N
  · rw [Finset.sum_eq_single (i + j)]
    · simp [cotensorPowerCongr_self]
    · intro n _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
  · rw [hN (i + j) (not_lt.mp hlt), map_zero]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn' := Finset.mem_range.mp hn
    have hne : ¬ (i + j = n) := by omega
    simp [hne]

/-- `Coalgebra K (CotensorCoalgebra K S M)`: the direct sum of iterated cotensor powers forms a
`K`-coalgebra under deconcatenation. -/
noncomputable instance instCoalgebraCotensorCoalgebra :
    Coalgebra K (CotensorCoalgebra K S M) where
  coassoc := by
    apply cotensorLinearMap_ext; intro n
    apply LinearMap.ext; intro x
    apply cotensorThree_ext
    intro i j k
    have hLcomp :
        cotensorThreeProj (K := K) (S := S) (M := M) i j k ∘ₗ
            (_root_.TensorProduct.assoc K (CotensorCoalgebra K S M)
              (CotensorCoalgebra K S M) (CotensorCoalgebra K S M)).toLinearMap ∘ₗ
            (Coalgebra.comul (R := K) (A := CotensorCoalgebra K S M)).rTensor _ =
          (_root_.TensorProduct.assoc K (cotensorPower K S M i) (cotensorPower K S M j)
            (cotensorPower K S M k)).toLinearMap ∘ₗ
            _root_.TensorProduct.map
              (cotensorTensorProj (K := K) (S := S) (M := M) i j ∘ₗ
                Coalgebra.comul (R := K) (A := CotensorCoalgebra K S M))
              (cotensorProj K S M k) := by
      have hassoc :
          cotensorThreeProj (K := K) (S := S) (M := M) i j k ∘ₗ
              (_root_.TensorProduct.assoc K (CotensorCoalgebra K S M)
                (CotensorCoalgebra K S M) (CotensorCoalgebra K S M)).toLinearMap =
            (_root_.TensorProduct.assoc K (cotensorPower K S M i) (cotensorPower K S M j)
              (cotensorPower K S M k)).toLinearMap ∘ₗ
              _root_.TensorProduct.map (cotensorTensorProj (K := K) (S := S) (M := M) i j)
                (cotensorProj K S M k) :=
        _root_.TensorProduct.map_map_comp_assoc_eq
          (cotensorProj K S M i) (cotensorProj K S M j) (cotensorProj K S M k)
      rw [← LinearMap.comp_assoc, hassoc, LinearMap.comp_assoc, LinearMap.rTensor_def,
        ← _root_.TensorProduct.map_comp, LinearMap.comp_id]
    have hRcomp :
        cotensorThreeProj (K := K) (S := S) (M := M) i j k ∘ₗ
            (Coalgebra.comul (R := K) (A := CotensorCoalgebra K S M)).lTensor _ =
          _root_.TensorProduct.map (cotensorProj K S M i)
            (cotensorTensorProj (K := K) (S := S) (M := M) j k ∘ₗ
              Coalgebra.comul (R := K) (A := CotensorCoalgebra K S M)) := by
      apply _root_.TensorProduct.ext'; intro a b
      simp [cotensorThreeProj, cotensorTensorProj]
    have hLproj : ∀ (a : ℕ) (y : cotensorPower K S M a),
        cotensorTensorProj (K := K) (S := S) (M := M) i j
            (Coalgebra.comul (R := K) (cotensorIncl K S M a y)) =
          if hij : i + j = a then
            cotensorSplit K S M i j (cotensorPowerCongr K S M hij.symm y)
          else 0 := fun a y ↦ cotensorTensorProj_comul_cotensorIncl a i j y
    have hLHS :
        cotensorThreeProj (K := K) (S := S) (M := M) i j k
            (_root_.TensorProduct.assoc K (CotensorCoalgebra K S M)
              (CotensorCoalgebra K S M) (CotensorCoalgebra K S M)
              ((Coalgebra.comul (R := K) (A := CotensorCoalgebra K S M)).rTensor
                (CotensorCoalgebra K S M)
                (Coalgebra.comul (R := K) (cotensorIncl K S M n x)))) =
          if hijk : (i + j) + k = n then
            _root_.TensorProduct.assoc K (cotensorPower K S M i) (cotensorPower K S M j)
              (cotensorPower K S M k)
              ((cotensorSplit K S M i j).rTensor (cotensorPower K S M k)
                (cotensorSplit K S M (i + j) k (cotensorPowerCongr K S M hijk.symm x)))
          else 0 := by
      have happ := LinearMap.congr_fun hLcomp (Coalgebra.comul (R := K) (cotensorIncl K S M n x))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at happ
      rw [happ, cotensorComul_cotensorIncl, map_sum, map_sum]
      by_cases hijk : (i + j) + k = n
      · simp only [hijk, ↓reduceDIte]
        have hmem : (i + j, k) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr hijk
        rw [Finset.sum_eq_single (i + j, k)]
        · simp only [hijk, ↓reduceDIte, ← LinearMap.comp_apply]
          have h1 : (cotensorTensorProj (K := K) (S := S) (M := M) i j ∘ₗ
              Coalgebra.comul (R := K) (A := CotensorCoalgebra K S M)) ∘ₗ
              cotensorIncl K S M (i + j) = cotensorSplit K S M i j := by
            ext y
            simp only [LinearMap.comp_apply, hLproj, ↓reduceDIte, cotensorPowerCongr_self]
          have hcomp :
              _root_.TensorProduct.map
                  (cotensorTensorProj (K := K) (S := S) (M := M) i j ∘ₗ
                    Coalgebra.comul (R := K) (A := CotensorCoalgebra K S M))
                  (cotensorProj K S M k) ∘ₗ
                _root_.TensorProduct.map
                  (cotensorIncl K S M (i + j)) (cotensorIncl K S M k) =
              _root_.TensorProduct.map (cotensorSplit K S M i j) LinearMap.id := by
            rw [← _root_.TensorProduct.map_comp, h1, cotensorProj_comp_cotensorIncl_self]
          rw [← LinearMap.comp_assoc, hcomp, ← LinearMap.rTensor_def]
        · rintro ⟨a, b⟩ hab hne
          have hab' : a + b = n := Finset.mem_antidiagonal.mp hab
          simp only [hab', ↓reduceDIte, ← LinearMap.comp_apply]
          rw [← LinearMap.comp_assoc, ← _root_.TensorProduct.map_comp]
          by_cases hbk : b = k
          · subst hbk
            have hij : ¬ (i + j = a) := fun h ↦ hne (Prod.ext h.symm rfl)
            have h0 : (cotensorTensorProj (K := K) (S := S) (M := M) i j ∘ₗ
                Coalgebra.comul (R := K) (A := CotensorCoalgebra K S M)) ∘ₗ
                cotensorIncl K S M a = 0 := by
              ext y
              change cotensorTensorProj i j (Coalgebra.comul (cotensorIncl K S M a y)) = 0
              rw [hLproj]; simp [hij]
            rw [h0, _root_.TensorProduct.map_zero_left, LinearMap.zero_comp, LinearMap.zero_apply,
              map_zero]
          · have h0 : cotensorProj K S M k ∘ₗ cotensorIncl K S M b = 0 :=
              LinearMap.ext (cotensorProj_cotensorIncl_of_ne hbk)
            rw [h0, _root_.TensorProduct.map_zero_right, LinearMap.zero_comp, LinearMap.zero_apply,
              map_zero]
        · intro hnot; exact absurd hmem hnot
      · simp only [hijk, ↓reduceDIte]
        refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
        have hab' : a + b = n := Finset.mem_antidiagonal.mp hab
        simp only [hab', ↓reduceDIte, ← LinearMap.comp_apply]
        rw [← LinearMap.comp_assoc, ← _root_.TensorProduct.map_comp]
        by_cases hbk : b = k
        · subst hbk
          have hij : ¬ (i + j = a) := fun h ↦ hijk (h.symm ▸ hab')
          have h0 : (cotensorTensorProj (K := K) (S := S) (M := M) i j ∘ₗ
              Coalgebra.comul (R := K) (A := CotensorCoalgebra K S M)) ∘ₗ
              cotensorIncl K S M a = 0 := by
            ext y
            change cotensorTensorProj i j (Coalgebra.comul (cotensorIncl K S M a y)) = 0
            rw [hLproj]; simp [hij]
          rw [h0, _root_.TensorProduct.map_zero_left, LinearMap.zero_comp, LinearMap.zero_apply,
            map_zero]
        · have h0 : cotensorProj K S M k ∘ₗ cotensorIncl K S M b = 0 :=
            LinearMap.ext (cotensorProj_cotensorIncl_of_ne hbk)
          rw [h0, _root_.TensorProduct.map_zero_right, LinearMap.zero_comp, LinearMap.zero_apply,
            map_zero]
    have hRHS :
        cotensorThreeProj (K := K) (S := S) (M := M) i j k
            ((Coalgebra.comul (R := K) (A := CotensorCoalgebra K S M)).lTensor
              (CotensorCoalgebra K S M)
              (Coalgebra.comul (R := K) (cotensorIncl K S M n x))) =
          if hijk : i + (j + k) = n then
            (cotensorSplit K S M j k).lTensor (cotensorPower K S M i)
              (cotensorSplit K S M i (j + k) (cotensorPowerCongr K S M hijk.symm x))
          else 0 := by
      have happ := LinearMap.congr_fun hRcomp (Coalgebra.comul (R := K) (cotensorIncl K S M n x))
      simp only [LinearMap.comp_apply] at happ
      rw [happ, cotensorComul_cotensorIncl, map_sum]
      by_cases hijk : i + (j + k) = n
      · simp only [hijk, ↓reduceDIte]
        have hmem : (i, j + k) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr hijk
        rw [Finset.sum_eq_single (i, j + k)]
        · simp only [hijk, ↓reduceDIte, ← LinearMap.comp_apply]
          have h1 : (cotensorTensorProj (K := K) (S := S) (M := M) j k ∘ₗ
              Coalgebra.comul (R := K) (A := CotensorCoalgebra K S M)) ∘ₗ
              cotensorIncl K S M (j + k) = cotensorSplit K S M j k := by
            ext y
            simp only [LinearMap.comp_apply, cotensorTensorProj_comul_cotensorIncl, ↓reduceDIte,
              cotensorPowerCongr_self]
          have hcomp :
              _root_.TensorProduct.map (cotensorProj K S M i)
                  (cotensorTensorProj (K := K) (S := S) (M := M) j k ∘ₗ
                    Coalgebra.comul (R := K) (A := CotensorCoalgebra K S M)) ∘ₗ
                _root_.TensorProduct.map (cotensorIncl K S M i) (cotensorIncl K S M (j + k)) =
              _root_.TensorProduct.map LinearMap.id (cotensorSplit K S M j k) := by
            rw [← _root_.TensorProduct.map_comp, h1, cotensorProj_comp_cotensorIncl_self]
          rw [← LinearMap.comp_assoc, hcomp, ← LinearMap.lTensor_def]
        · rintro ⟨a, b⟩ hab hne
          have hab' : a + b = n := Finset.mem_antidiagonal.mp hab
          simp only [hab', ↓reduceDIte, ← LinearMap.comp_apply]
          rw [← LinearMap.comp_assoc, ← _root_.TensorProduct.map_comp]
          by_cases hai : a = i
          · subst hai
            have hjk : ¬ (j + k = b) := fun h ↦ hne (Prod.ext rfl h.symm)
            have h0 : (cotensorTensorProj (K := K) (S := S) (M := M) j k ∘ₗ
                Coalgebra.comul (R := K) (A := CotensorCoalgebra K S M)) ∘ₗ
                cotensorIncl K S M b = 0 := by
              ext y
              change cotensorTensorProj j k (Coalgebra.comul (cotensorIncl K S M b y)) = 0
              rw [cotensorTensorProj_comul_cotensorIncl]; simp [hjk]
            rw [h0, _root_.TensorProduct.map_zero_right, LinearMap.zero_comp, LinearMap.zero_apply]
          · have h0 : cotensorProj K S M i ∘ₗ cotensorIncl K S M a = 0 :=
              LinearMap.ext (cotensorProj_cotensorIncl_of_ne hai)
            rw [h0, _root_.TensorProduct.map_zero_left, LinearMap.zero_comp, LinearMap.zero_apply]
        · intro hnot; exact absurd hmem hnot
      · simp only [hijk, ↓reduceDIte]
        refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
        have hab' : a + b = n := Finset.mem_antidiagonal.mp hab
        simp only [hab', ↓reduceDIte, ← LinearMap.comp_apply]
        rw [← LinearMap.comp_assoc, ← _root_.TensorProduct.map_comp]
        by_cases hai : a = i
        · subst hai
          have hjk : ¬ (j + k = b) := fun h ↦ hijk (h.symm ▸ hab')
          have h0 : (cotensorTensorProj (K := K) (S := S) (M := M) j k ∘ₗ
              Coalgebra.comul (R := K) (A := CotensorCoalgebra K S M)) ∘ₗ
              cotensorIncl K S M b = 0 := by
            ext y
            change cotensorTensorProj j k (Coalgebra.comul (cotensorIncl K S M b y)) = 0
            rw [cotensorTensorProj_comul_cotensorIncl]; simp [hjk]
          rw [h0, _root_.TensorProduct.map_zero_right, LinearMap.zero_comp, LinearMap.zero_apply]
        · have h0 : cotensorProj K S M i ∘ₗ cotensorIncl K S M a = 0 :=
            LinearMap.ext (cotensorProj_cotensorIncl_of_ne hai)
          rw [h0, _root_.TensorProduct.map_zero_left, LinearMap.zero_comp, LinearMap.zero_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hLHS, hRHS]
    by_cases hL : (i + j) + k = n
    · have hR : i + (j + k) = n := (Nat.add_assoc i j k).symm.trans hL
      simp only [hL, hR, ↓reduceDIte]
      rw [cotensorSplit_coassoc_apply, cotensorPowerCongr_trans]
    · have hR : ¬ (i + (j + k) = n) := fun h ↦ hL ((Nat.add_assoc i j k).trans h)
      simp [hL, hR]
  rTensor_counit_comp_comul := by
    apply cotensorLinearMap_ext; intro n
    apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, _root_.TensorProduct.mk_apply]
    change (Coalgebra.counit (R := K)).rTensor (CotensorCoalgebra K S M)
        (Coalgebra.comul (R := K) (cotensorIncl K S M n x)) = 1 ⊗ₜ[K] cotensorIncl K S M n x
    rw [cotensorComul_cotensorIncl, map_sum]
    have h0n : (0, n) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (Nat.zero_add n)
    rw [Finset.sum_eq_single (0, n)]
    · simp only [Nat.zero_add, ↓reduceDIte, ← LinearMap.comp_apply]
      have hc0 : Coalgebra.counit (R := K) ∘ₗ cotensorIncl K S M 0 =
          Coalgebra.counit (R := K) (A := S) ∘ₗ (cotensorPowerZeroEquiv K S M).toLinearMap :=
        LinearMap.ext cotensorCounit_cotensorIncl_zero
      rw [← LinearMap.comp_assoc, LinearMap.rTensor_comp_map, hc0]
      have hfactor :
          _root_.TensorProduct.map
              (Coalgebra.counit (R := K) (A := S) ∘ₗ (cotensorPowerZeroEquiv K S M).toLinearMap)
              (cotensorIncl K S M n) =
            (cotensorIncl K S M n).lTensor K ∘ₗ
              (Coalgebra.counit (R := K) (A := S) ∘ₗ
                (cotensorPowerZeroEquiv K S M).toLinearMap).rTensor (cotensorPower K S M n) := by
        apply _root_.TensorProduct.ext'; intro a b; simp
      rw [hfactor]
      simp only [LinearMap.comp_apply]
      have hlid : ∀ t : K ⊗[K] cotensorPower K S M n,
          (cotensorIncl K S M n).lTensor K t =
            (1 : K) ⊗ₜ[K] cotensorIncl K S M n (_root_.TensorProduct.lid K _ t) := fun t ↦ by
        induction t using _root_.TensorProduct.inductionOn with
        | tmul r y =>
          rw [LinearMap.lTensor_tmul, _root_.TensorProduct.lid_tmul, map_smul,
            _root_.TensorProduct.tmul_smul, _root_.TensorProduct.smul_tmul']
          simp
        | add t₁ t₂ h₁ h₂ =>
          rw [map_add, map_add, map_add, _root_.TensorProduct.tmul_add, h₁, h₂]
      rw [hlid, lid_counit_cotensorSplit_zero, cotensorPowerCongr_trans, cotensorPowerCongr_self]
    · rintro ⟨a, b⟩ hab hne
      have hab' : a + b = n := Finset.mem_antidiagonal.mp hab
      simp only [hab', ↓reduceDIte]
      cases a with
      | zero =>
        have hb : b = n := by omega
        subst hb; exact absurd rfl hne
      | succ a =>
        have hc : Coalgebra.counit (R := K) ∘ₗ cotensorIncl K S M (a + 1) = 0 :=
          LinearMap.ext (cotensorCounit_cotensorIncl_succ a)
        rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_map, hc,
          _root_.TensorProduct.map_zero_left, LinearMap.zero_apply]
    · intro hnot; exact absurd h0n hnot
  lTensor_counit_comp_comul := by
    apply cotensorLinearMap_ext; intro n
    apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, _root_.TensorProduct.mk_apply]
    change (Coalgebra.counit (R := K)).lTensor (CotensorCoalgebra K S M)
        (Coalgebra.comul (R := K) (cotensorIncl K S M n x)) = cotensorIncl K S M n x ⊗ₜ[K] 1
    rw [cotensorComul_cotensorIncl, map_sum]
    have hn0 : (n, 0) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (Nat.add_zero n)
    rw [Finset.sum_eq_single (n, 0)]
    · simp only [Nat.add_zero, ↓reduceDIte, ← LinearMap.comp_apply]
      have hc0 : Coalgebra.counit (R := K) ∘ₗ cotensorIncl K S M 0 =
          Coalgebra.counit (R := K) (A := S) ∘ₗ (cotensorPowerZeroEquiv K S M).toLinearMap :=
        LinearMap.ext cotensorCounit_cotensorIncl_zero
      rw [← LinearMap.comp_assoc, LinearMap.lTensor_comp_map, hc0]
      have hfactor :
          _root_.TensorProduct.map (cotensorIncl K S M n)
              (Coalgebra.counit (R := K) (A := S) ∘ₗ (cotensorPowerZeroEquiv K S M).toLinearMap) =
            (cotensorIncl K S M n).rTensor K ∘ₗ
              (Coalgebra.counit (R := K) (A := S) ∘ₗ
                (cotensorPowerZeroEquiv K S M).toLinearMap).lTensor (cotensorPower K S M n) := by
        apply _root_.TensorProduct.ext'; intro a b; simp
      rw [hfactor]
      simp only [LinearMap.comp_apply]
      have hrid : ∀ t : cotensorPower K S M n ⊗[K] K,
          (cotensorIncl K S M n).rTensor K t =
            cotensorIncl K S M n (_root_.TensorProduct.rid K _ t) ⊗ₜ[K] (1 : K) := fun t ↦ by
        induction t using _root_.TensorProduct.inductionOn with
        | tmul y r =>
          rw [LinearMap.rTensor_tmul, _root_.TensorProduct.rid_tmul, map_smul,
            _root_.TensorProduct.smul_tmul, smul_eq_mul, mul_one]
        | add t₁ t₂ h₁ h₂ =>
          rw [map_add, map_add, map_add, _root_.TensorProduct.add_tmul, h₁, h₂]
      rw [hrid]
      have hsplit : (cotensorSplit K S M n 0) ((cotensorPowerCongr K S M (Nat.add_zero n).symm) x) =
          cotensorSplit K S M n 0 x := by
        rw [cotensorPowerCongr_self]
      rw [hsplit, rid_counit_cotensorSplit_zero]
    · rintro ⟨a, b⟩ hab hne
      have hab' : a + b = n := Finset.mem_antidiagonal.mp hab
      simp only [hab', ↓reduceDIte]
      cases b with
      | zero =>
        have ha : a = n := by omega
        subst ha; exact absurd rfl hne
      | succ b =>
        have hc : Coalgebra.counit (R := K) ∘ₗ cotensorIncl K S M (b + 1) = 0 :=
          LinearMap.ext (cotensorCounit_cotensorIncl_succ b)
        rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_map, hc,
          _root_.TensorProduct.map_zero_right, LinearMap.zero_apply]
    · intro hnot; exact absurd hn0 hnot

end Carrier

/-! ### 2. Retraction, grading, pointedness, induced bicomodule, and conilpotency -/

section StructureAndRetraction

variable (K : Type u) (S : Type v) (M : Type w)
  [Field K] [AddCommGroup S] [Module K S] [Coalgebra K S]
  [AddCommGroup M] [Module K M] [LeftComodule K S M] [TauCeti.Comodule K S M]
  [Bicomodule K S S M]

/-- Canonical coalgebra inclusion `cotensorInclZero : S →ₗc[K] CotensorCoalgebra K S M` onto
the degree-`0` summand. -/
noncomputable def cotensorInclZero : S →ₗc[K] CotensorCoalgebra K S M where
  toLinearMap := cotensorIncl K S M 0 ∘ₗ (cotensorPowerZeroEquiv K S M).symm.toLinearMap
  counit_comp := by
    ext s
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      cotensorCounit_cotensorIncl_zero, LinearEquiv.apply_symm_apply]
  map_comp_comul := by
    ext s
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [cotensorComul_cotensorIncl, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [↓reduceDIte, cotensorPowerCongr_self, cotensorSplit_zero]
    rw [← cotensorPowerZeroEquiv_symm_lcoact s]
    have hcomm :
        _root_.TensorProduct.map (cotensorIncl K S M 0) (cotensorIncl K S M 0) ∘ₗ
          (cotensorPowerZeroEquiv K S M).symm.toLinearMap.rTensor (cotensorPower K S M 0) ∘ₗ
          (cotensorPowerZeroEquiv K S M).symm.toLinearMap.lTensor S =
        _root_.TensorProduct.map
          (cotensorIncl K S M 0 ∘ₗ (cotensorPowerZeroEquiv K S M).symm.toLinearMap)
          (cotensorIncl K S M 0 ∘ₗ (cotensorPowerZeroEquiv K S M).symm.toLinearMap) := by
      apply _root_.TensorProduct.ext'; intro a b; simp
    exact (LinearMap.congr_fun hcomm (Coalgebra.comul (R := K) s)).symm

/-- Canonical coalgebra retraction `cotensorRetract : CotensorCoalgebra K S M →ₗc[K] S`
projecting onto degree `0`. -/
noncomputable def cotensorRetract : CotensorCoalgebra K S M →ₗc[K] S where
  toLinearMap := (cotensorPowerZeroEquiv K S M).toLinearMap ∘ₗ cotensorProj K S M 0
  counit_comp := by
    apply cotensorLinearMap_ext; intro n
    apply LinearMap.ext; intro x
    cases n with
    | zero =>
      simp [cotensorCounit_cotensorIncl_zero, cotensorProj_cotensorIncl_self]
    | succ n =>
      simp [cotensorCounit_cotensorIncl_succ, cotensorProj_cotensorIncl_of_ne]
  map_comp_comul := by
    apply cotensorLinearMap_ext; intro n
    apply LinearMap.ext; intro x
    cases n with
    | zero =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        cotensorProj_cotensorIncl_self]
      rw [cotensorComul_cotensorIncl, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      simp only [↓reduceDIte, cotensorPowerCongr_self, cotensorSplit_zero,
        ← LinearMap.comp_apply]
      rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← _root_.TensorProduct.map_comp,
        LinearMap.comp_assoc _ (cotensorProj K S M 0), cotensorProj_comp_cotensorIncl_self,
        LinearMap.comp_id]
      have hcomm :
          _root_.TensorProduct.map (cotensorPowerZeroEquiv K S M).toLinearMap
              (cotensorPowerZeroEquiv K S M).toLinearMap ∘ₗ
            (cotensorPowerZeroEquiv K S M).symm.toLinearMap.rTensor (cotensorPower K S M 0) =
          (cotensorPowerZeroEquiv K S M).toLinearMap.lTensor S := by
        apply _root_.TensorProduct.ext'; intro a b; simp
      rw [LinearMap.comp_apply, hcomm, cotensorPowerZeroEquiv_lcoact]
    | succ n =>
      simp only [LinearMap.comp_apply, cotensorProj_cotensorIncl_of_ne (Nat.succ_ne_zero n),
        map_zero]
      rw [cotensorComul_cotensorIncl, map_sum]
      refine Finset.sum_eq_zero fun ⟨i, j⟩ hij ↦ ?_
      have hij_sum : i + j = n + 1 := Finset.mem_antidiagonal.mp hij
      simp only [hij_sum, ↓reduceDIte, ← LinearMap.comp_apply]
      rw [← LinearMap.comp_assoc, ← _root_.TensorProduct.map_comp]
      cases i with
      | zero =>
        have hj0 : j ≠ 0 := by omega
        have h0 : ((cotensorPowerZeroEquiv K S M).toLinearMap ∘ₗ cotensorProj K S M 0) ∘ₗ
            cotensorIncl K S M j = 0 := by
          ext y; simp [cotensorProj_cotensorIncl_of_ne hj0]
        rw [h0, _root_.TensorProduct.map_zero_right, LinearMap.zero_comp, LinearMap.zero_apply]
      | succ i =>
        have hi0 : i + 1 ≠ 0 := Nat.succ_ne_zero i
        have h0 : ((cotensorPowerZeroEquiv K S M).toLinearMap ∘ₗ cotensorProj K S M 0) ∘ₗ
            cotensorIncl K S M (i + 1) = 0 := by
          ext y; simp [cotensorProj_cotensorIncl_of_ne hi0]
        rw [h0, _root_.TensorProduct.map_zero_left, LinearMap.zero_comp, LinearMap.zero_apply]

/-- Degree-`1` projection `cotensorProjOne : CotensorCoalgebra K S M →ₗ[K] M`. -/
noncomputable def cotensorProjOne : CotensorCoalgebra K S M →ₗ[K] M :=
  (cotensorPowerOneEquiv K S M).toLinearMap ∘ₗ cotensorProj K S M 1

/-- Homogeneous degree-`n` submodule of `CotensorCoalgebra K S M`. -/
noncomputable def cotensorGrade (n : ℕ) : Submodule K (CotensorCoalgebra K S M) :=
  LinearMap.range (cotensorIncl K S M n)

variable {K S M}

@[simp] theorem cotensorInclZero_apply (s : S) :
    cotensorInclZero K S M s = cotensorIncl K S M 0 ((cotensorPowerZeroEquiv K S M).symm s) :=
  (rfl)

@[simp] theorem cotensorRetract_apply (x : CotensorCoalgebra K S M) :
    cotensorRetract K S M x = cotensorPowerZeroEquiv K S M (cotensorProj K S M 0 x) := (rfl)

@[simp] theorem cotensorProjOne_apply (x : CotensorCoalgebra K S M) :
    cotensorProjOne K S M x = cotensorPowerOneEquiv K S M (cotensorProj K S M 1 x) := (rfl)

theorem cotensorRetract_cotensorInclZero (s : S) :
    cotensorRetract K S M (cotensorInclZero K S M s) = s := by
  simp [cotensorRetract_apply, cotensorInclZero_apply, cotensorProj_cotensorIncl_self]

@[simp] theorem cotensorRetract_comp_cotensorInclZero :
    (cotensorRetract K S M).comp (cotensorInclZero K S M) = CoalgHom.id K S :=
  CoalgHom.ext cotensorRetract_cotensorInclZero

theorem cotensorProjOne_cotensorInclZero (s : S) :
    cotensorProjOne K S M (cotensorInclZero K S M s) = 0 := by
  simp [cotensorProjOne_apply, cotensorInclZero_apply, cotensorProj_cotensorIncl_of_ne]

theorem cotensorProjOne_cotensorIncl_one (x : cotensorPower K S M 1) :
    cotensorProjOne K S M (cotensorIncl K S M 1 x) = cotensorPowerOneEquiv K S M x := by
  simp [cotensorProjOne_apply, cotensorProj_cotensorIncl_self]

theorem cotensorIncl_mem_cotensorGrade (n : ℕ) (x : cotensorPower K S M n) :
    cotensorIncl K S M n x ∈ cotensorGrade K S M n :=
  ⟨x, rfl⟩

theorem mem_cotensorGrade_iff {n : ℕ} {x : CotensorCoalgebra K S M} :
    x ∈ cotensorGrade K S M n ↔ ∃ y : cotensorPower K S M n, cotensorIncl K S M n y = x :=
  Iff.rfl

theorem cotensorGrade_zero :
    cotensorGrade K S M 0 = LinearMap.range (cotensorInclZero K S M).toLinearMap := by
  ext x
  simp only [cotensorGrade, LinearMap.mem_range]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨cotensorPowerZeroEquiv K S M y, ?_⟩,
    fun ⟨s, hs⟩ ↦ ⟨(cotensorPowerZeroEquiv K S M).symm s, ?_⟩⟩
  · change cotensorInclZero K S M (cotensorPowerZeroEquiv K S M y) = x
    simpa [cotensorInclZero_apply] using hy
  · change cotensorInclZero K S M s = x at hs
    simpa [cotensorInclZero_apply] using hs

theorem iSup_cotensorGrade_eq_top :
    (⨆ n : ℕ, cotensorGrade K S M n) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨N, hN⟩ := cotensorProj_support_finite x
  rw [cotensorCoalgebra_eq_sum_cotensorIncl x hN]
  exact Submodule.sum_mem _ fun n _ ↦
    Submodule.mem_iSup_of_mem n (cotensorIncl_mem_cotensorGrade n _)

theorem comul_mem_cotensorGrade {n : ℕ} {x : CotensorCoalgebra K S M}
    (hx : x ∈ cotensorGrade K S M n) :
    Coalgebra.comul (R := K) x ∈
      ∑ ij ∈ Finset.antidiagonal n,
        LinearMap.range
          (_root_.TensorProduct.mapIncl (cotensorGrade K S M ij.1) (cotensorGrade K S M ij.2)) := by
  classical
  obtain ⟨y, rfl⟩ := hx
  rw [cotensorComul_cotensorIncl]
  refine Submodule.sum_mem _ fun ⟨i, j⟩ hij ↦ ?_
  have hij_sum : i + j = n := Finset.mem_antidiagonal.mp hij
  simp only [hij_sum, ↓reduceDIte]
  rw [← Finset.add_sum_erase (s := Finset.antidiagonal n)
    (fun ij : ℕ × ℕ ↦ LinearMap.range (_root_.TensorProduct.mapIncl
      (cotensorGrade K S M ij.1) (cotensorGrade K S M ij.2))) hij,
    Submodule.add_eq_sup]
  refine Submodule.mem_sup_left ?_
  let f : cotensorPower K S M i →ₗ[K] cotensorGrade K S M i :=
    (cotensorIncl K S M i).codRestrict (cotensorGrade K S M i) (cotensorIncl_mem_cotensorGrade i)
  let g : cotensorPower K S M j →ₗ[K] cotensorGrade K S M j :=
    (cotensorIncl K S M j).codRestrict (cotensorGrade K S M j) (cotensorIncl_mem_cotensorGrade j)
  refine ⟨_root_.TensorProduct.map f g
    (cotensorSplit K S M i j (cotensorPowerCongr K S M hij_sum.symm y)), ?_⟩
  rw [_root_.TensorProduct.mapIncl, ← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp]
  rfl

end StructureAndRetraction

section PointedFinsupp

variable {K : Type u} [Field K]

/-- For any index type `G` and any `(G →₀ K, G →₀ K)`-bicomodule `M`, the cotensor coalgebra
`CotensorCoalgebra K (G →₀ K) M` is pointed. -/
theorem isPointed_cotensorCoalgebra_finsupp (G : Type v) (M : Type w)
    [AddCommGroup M] [Module K M] [LeftComodule K (G →₀ K) M] [TauCeti.Comodule K (G →₀ K) M]
    [Bicomodule K (G →₀ K) (G →₀ K) M] :
    IsPointed K (CotensorCoalgebra K (G →₀ K) M) := by
  refine IsPointed.of_graded (cotensorGrade K (G →₀ K) M) iSup_cotensorGrade_eq_top ?_
    (fun n _ hx ↦ comul_mem_cotensorGrade hx)
  rw [cotensorGrade_zero]
  rintro _ ⟨s, rfl⟩
  change cotensorInclZero K (G →₀ K) M s ∈
    (TauCeti.Subcoalgebra.groupLikeSetSpan
      (Set.univ : Set (GroupLike K (CotensorCoalgebra K (G →₀ K) M)))).toSubmodule
  refine Finsupp.induction_linear s (by rw [map_zero]; exact zero_mem _)
    (fun a b ha hb ↦ by rw [map_add]; exact add_mem ha hb) fun g r ↦ ?_
  have hsing : Finsupp.single g r = r • Finsupp.single g (1 : K) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsing, map_smul]
  refine SMulMemClass.smul_mem r ?_
  exact TauCeti.Subcoalgebra.groupLike_mem_groupLikeSetSpan
    (g := ⟨cotensorInclZero K (G →₀ K) M (Finsupp.single g 1),
      (Finsupp.isGroupLikeElem_single_one K g).map (cotensorInclZero K (G →₀ K) M)⟩) trivial

end PointedFinsupp

/-! ### 3. Induced `(S, S)`-bicomodule structure -/

section InducedBicomodule

variable (K : Type u) (S : Type v) (M : Type w)
  [Field K] [AddCommGroup S] [Module K S] [Coalgebra K S]
  [AddCommGroup M] [Module K M] [LeftComodule K S M] [TauCeti.Comodule K S M]
  [Bicomodule K S S M]

/-- Left `S`-coaction on `CotensorCoalgebra K S M` induced by `cotensorRetract`:
`(cotensorRetract ⊗ id) ∘ Δ`. -/
noncomputable def cotensorLeftCoact :
    CotensorCoalgebra K S M →ₗ[K] S ⊗[K] CotensorCoalgebra K S M :=
  (cotensorRetract K S M).toLinearMap.rTensor (CotensorCoalgebra K S M) ∘ₗ
    Coalgebra.comul (R := K)

/-- Right `S`-coaction on `CotensorCoalgebra K S M` induced by `cotensorRetract`:
`(id ⊗ cotensorRetract) ∘ Δ`. -/
noncomputable def cotensorRightCoact :
    CotensorCoalgebra K S M →ₗ[K] CotensorCoalgebra K S M ⊗[K] S :=
  (cotensorRetract K S M).toLinearMap.lTensor (CotensorCoalgebra K S M) ∘ₗ
    Coalgebra.comul (R := K)

variable {K S M}

theorem cotensorLeftCoact_def :
    cotensorLeftCoact K S M =
      (cotensorRetract K S M).toLinearMap.rTensor (CotensorCoalgebra K S M) ∘ₗ
        Coalgebra.comul (R := K) := (rfl)

theorem cotensorRightCoact_def :
    cotensorRightCoact K S M =
      (cotensorRetract K S M).toLinearMap.lTensor (CotensorCoalgebra K S M) ∘ₗ
        Coalgebra.comul (R := K) := (rfl)

/-- The degree-`n` inclusion `cotensorIncl K S M n` intertwines the degreewise left `S`-coaction
on `cotensorPower K S M n` with `cotensorLeftCoact K S M`. -/
theorem cotensorIncl_lcoact (n : ℕ) (x : cotensorPower K S M n) :
    cotensorLeftCoact K S M (cotensorIncl K S M n x) =
      (cotensorIncl K S M n).lTensor S (LeftComodule.lcoact (R := K) (C := S) x) := by
  rw [cotensorLeftCoact_def, LinearMap.comp_apply, cotensorComul_cotensorIncl, map_sum]
  have h0n : (0, n) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (Nat.zero_add n)
  rw [Finset.sum_eq_single (0, n)]
  · simp only [Nat.zero_add, ↓reduceDIte]
    have hret0 :
        (cotensorRetract K S M).toLinearMap ∘ₗ cotensorIncl K S M 0 =
          (cotensorPowerZeroEquiv K S M).toLinearMap := by
      ext y; simp [cotensorRetract_apply, cotensorProj_cotensorIncl_self]
    rw [← LinearMap.comp_apply ((cotensorRetract K S M).toLinearMap.rTensor _),
      LinearMap.rTensor_comp_map, hret0]
    have hfac :
        _root_.TensorProduct.map (cotensorPowerZeroEquiv K S M).toLinearMap
            (cotensorIncl K S M n) =
          (cotensorIncl K S M n).lTensor S ∘ₗ
            (cotensorPowerZeroEquiv K S M).toLinearMap.rTensor (cotensorPower K S M n) := by
      apply _root_.TensorProduct.ext'; intro a b; simp
    rw [hfac, LinearMap.comp_apply, cotensorSplit_zero, cotensorPowerCongr_trans,
      cotensorPowerCongr_self]
    congr 1
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    have hid :
        (cotensorPowerZeroEquiv K S M).toLinearMap ∘ₗ
            (cotensorPowerZeroEquiv K S M).symm.toLinearMap =
          LinearMap.id :=
      LinearMap.ext (cotensorPowerZeroEquiv K S M).apply_symm_apply
    rw [hid, LinearMap.rTensor_id, LinearMap.id_apply]
  · rintro ⟨a, b⟩ hab hne
    have hab' : a + b = n := Finset.mem_antidiagonal.mp hab
    simp only [hab', ↓reduceDIte]
    cases a with
    | zero =>
      have hb : b = n := by omega
      subst hb; exact absurd rfl hne
    | succ a =>
      have h0 : (cotensorRetract K S M).toLinearMap ∘ₗ cotensorIncl K S M (a + 1) = 0 := by
        ext y; simp [cotensorRetract_apply, cotensorProj_cotensorIncl_of_ne]
      rw [← LinearMap.comp_apply ((cotensorRetract K S M).toLinearMap.rTensor _),
        LinearMap.rTensor_comp_map, h0, _root_.TensorProduct.map_zero_left, LinearMap.zero_apply]
  · intro hnot; exact absurd h0n hnot

/-- The degree-`n` inclusion `cotensorIncl K S M n` intertwines the degreewise right `S`-coaction
on `cotensorPower K S M n` with `cotensorRightCoact K S M`. -/
theorem cotensorIncl_coact (n : ℕ) (x : cotensorPower K S M n) :
    cotensorRightCoact K S M (cotensorIncl K S M n x) =
      (cotensorIncl K S M n).rTensor S (TauCeti.Comodule.coact (R := K) (C := S) x) := by
  rw [cotensorRightCoact_def, LinearMap.comp_apply, cotensorComul_cotensorIncl, map_sum]
  have hn0 : (n, 0) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (Nat.add_zero n)
  rw [Finset.sum_eq_single (n, 0)]
  · simp only [Nat.add_zero, ↓reduceDIte]
    have hret0 :
        (cotensorRetract K S M).toLinearMap ∘ₗ cotensorIncl K S M 0 =
          (cotensorPowerZeroEquiv K S M).toLinearMap := by
      ext y; simp [cotensorRetract_apply, cotensorProj_cotensorIncl_self]
    rw [← LinearMap.comp_apply ((cotensorRetract K S M).toLinearMap.lTensor _),
      LinearMap.lTensor_comp_map, hret0]
    have hfac :
        _root_.TensorProduct.map (cotensorIncl K S M n)
            (cotensorPowerZeroEquiv K S M).toLinearMap =
          (cotensorIncl K S M n).rTensor S ∘ₗ
            (cotensorPowerZeroEquiv K S M).toLinearMap.lTensor (cotensorPower K S M n) := by
      apply _root_.TensorProduct.ext'; intro a b; simp
    rw [hfac, LinearMap.comp_apply, cotensorPowerCongr_self]
    congr 1
    cases n with
    | zero =>
      rw [cotensorSplit_zero, cotensorPowerCongr_self, ← LinearMap.comp_apply,
        LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply,
        cotensorPowerZeroEquiv_lcoact, cotensorPowerZeroEquiv_symm_coact,
        LinearEquiv.symm_apply_apply]
    | succ n =>
      rw [cotensorSplit_succ_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
      have hid :
          (cotensorPowerZeroEquiv K S M).toLinearMap ∘ₗ
              (cotensorPowerZeroEquiv K S M).symm.toLinearMap =
            LinearMap.id :=
        LinearMap.ext (cotensorPowerZeroEquiv K S M).apply_symm_apply
      rw [hid, LinearMap.lTensor_id, LinearMap.id_apply]
  · rintro ⟨a, b⟩ hab hne
    have hab' : a + b = n := Finset.mem_antidiagonal.mp hab
    simp only [hab', ↓reduceDIte]
    cases b with
    | zero =>
      have ha : a = n := by omega
      subst ha; exact absurd rfl hne
    | succ b =>
      have h0 : (cotensorRetract K S M).toLinearMap ∘ₗ cotensorIncl K S M (b + 1) = 0 := by
        ext y; simp [cotensorRetract_apply, cotensorProj_cotensorIncl_of_ne]
      rw [← LinearMap.comp_apply ((cotensorRetract K S M).toLinearMap.lTensor _),
        LinearMap.lTensor_comp_map, h0, _root_.TensorProduct.map_zero_right, LinearMap.zero_apply]
  · intro hnot; exact absurd hn0 hnot

variable (K S M)

/-- Left `S`-comodule structure on `CotensorCoalgebra K S M` induced by `cotensorRetract`. -/
noncomputable instance cotensorLeftComodule :
    LeftComodule K S (CotensorCoalgebra K S M) where
  lcoact := cotensorLeftCoact K S M
  lcoassoc := by
    apply LinearMap.ext; intro x
    have h2 := congrArg (_root_.TensorProduct.map (cotensorRetract K S M).toLinearMap
      (_root_.TensorProduct.map (cotensorRetract K S M).toLinearMap LinearMap.id))
      (Coalgebra.coassoc_apply (R := K) x)
    have hL :
        _root_.TensorProduct.map (cotensorRetract K S M).toLinearMap
            (_root_.TensorProduct.map (cotensorRetract K S M).toLinearMap LinearMap.id)
            (_root_.TensorProduct.assoc K (CotensorCoalgebra K S M) (CotensorCoalgebra K S M)
              (CotensorCoalgebra K S M) (Coalgebra.comul.rTensor _ (Coalgebra.comul x))) =
          _root_.TensorProduct.assoc K S S (CotensorCoalgebra K S M)
            ((Coalgebra.comul (R := K) (A := S)).rTensor (CotensorCoalgebra K S M)
              (cotensorLeftCoact K S M x)) := by
      have hcomp :
          _root_.TensorProduct.map (cotensorRetract K S M).toLinearMap
              (_root_.TensorProduct.map (cotensorRetract K S M).toLinearMap LinearMap.id) ∘ₗ
              (_root_.TensorProduct.assoc K (CotensorCoalgebra K S M) (CotensorCoalgebra K S M)
                (CotensorCoalgebra K S M)).toLinearMap ∘ₗ
              (Coalgebra.comul (R := K) (A := CotensorCoalgebra K S M)).rTensor
                (CotensorCoalgebra K S M) =
            (_root_.TensorProduct.assoc K S S (CotensorCoalgebra K S M)).toLinearMap ∘ₗ
              (Coalgebra.comul (R := K) (A := S)).rTensor (CotensorCoalgebra K S M) ∘ₗ
              (cotensorRetract K S M).toLinearMap.rTensor (CotensorCoalgebra K S M) := by
        rw [← LinearMap.comp_assoc,
          _root_.TensorProduct.map_map_comp_assoc_eq (cotensorRetract K S M).toLinearMap
            (cotensorRetract K S M).toLinearMap
            (LinearMap.id : CotensorCoalgebra K S M →ₗ[K] CotensorCoalgebra K S M),
          LinearMap.comp_assoc, ← LinearMap.rTensor_def, ← LinearMap.rTensor_comp,
          (cotensorRetract K S M).map_comp_comul, LinearMap.rTensor_comp]
      exact LinearMap.congr_fun hcomp (Coalgebra.comul x)
    have hR :
        _root_.TensorProduct.map (cotensorRetract K S M).toLinearMap
            (_root_.TensorProduct.map (cotensorRetract K S M).toLinearMap LinearMap.id)
            (Coalgebra.comul.lTensor _ (Coalgebra.comul x)) =
          (cotensorLeftCoact K S M).lTensor S (cotensorLeftCoact K S M x) := by
      have hcomp :
          _root_.TensorProduct.map (cotensorRetract K S M).toLinearMap
              (_root_.TensorProduct.map (cotensorRetract K S M).toLinearMap LinearMap.id) ∘ₗ
              (Coalgebra.comul (R := K) (A := CotensorCoalgebra K S M)).lTensor
                (CotensorCoalgebra K S M) =
            (cotensorLeftCoact K S M).lTensor S ∘ₗ
              (cotensorRetract K S M).toLinearMap.rTensor (CotensorCoalgebra K S M) := by
        apply _root_.TensorProduct.ext'; intro a b; rfl
      exact LinearMap.congr_fun hcomp (Coalgebra.comul x)
    exact hL.symm.trans (h2.trans hR)
  lcounit := by
    apply LinearMap.ext; intro x
    change (Coalgebra.counit (R := K) (A := S)).rTensor (CotensorCoalgebra K S M)
      ((cotensorRetract K S M).toLinearMap.rTensor _ (Coalgebra.comul x)) = 1 ⊗ₜ[K] x
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, (cotensorRetract K S M).counit_comp,
      Coalgebra.rTensor_counit_comul]

/-- Right `S`-comodule structure on `CotensorCoalgebra K S M` induced by `cotensorRetract`. -/
noncomputable instance cotensorRightComodule :
    TauCeti.Comodule K S (CotensorCoalgebra K S M) where
  coact := cotensorRightCoact K S M
  coassoc := by
    apply LinearMap.ext; intro x
    have h2 := congrArg (_root_.TensorProduct.map LinearMap.id
      (_root_.TensorProduct.map (cotensorRetract K S M).toLinearMap
        (cotensorRetract K S M).toLinearMap)) (Coalgebra.coassoc_apply (R := K) x)
    have hL :
        _root_.TensorProduct.map LinearMap.id
            (_root_.TensorProduct.map (cotensorRetract K S M).toLinearMap
              (cotensorRetract K S M).toLinearMap)
            (_root_.TensorProduct.assoc K (CotensorCoalgebra K S M) (CotensorCoalgebra K S M)
              (CotensorCoalgebra K S M) (Coalgebra.comul.rTensor _ (Coalgebra.comul x))) =
          _root_.TensorProduct.assoc K (CotensorCoalgebra K S M) S S
            ((cotensorRightCoact K S M).rTensor S (cotensorRightCoact K S M x)) := by
      have hcomp :
          _root_.TensorProduct.map LinearMap.id
              (_root_.TensorProduct.map (cotensorRetract K S M).toLinearMap
                (cotensorRetract K S M).toLinearMap) ∘ₗ
              (_root_.TensorProduct.assoc K (CotensorCoalgebra K S M) (CotensorCoalgebra K S M)
                (CotensorCoalgebra K S M)).toLinearMap ∘ₗ
              (Coalgebra.comul (R := K) (A := CotensorCoalgebra K S M)).rTensor
                (CotensorCoalgebra K S M) =
            (_root_.TensorProduct.assoc K (CotensorCoalgebra K S M) S S).toLinearMap ∘ₗ
              (cotensorRightCoact K S M).rTensor S ∘ₗ
              (cotensorRetract K S M).toLinearMap.lTensor (CotensorCoalgebra K S M) := by
        rw [← LinearMap.comp_assoc,
          _root_.TensorProduct.map_map_comp_assoc_eq
            (LinearMap.id : CotensorCoalgebra K S M →ₗ[K] CotensorCoalgebra K S M)
            (cotensorRetract K S M).toLinearMap (cotensorRetract K S M).toLinearMap,
          LinearMap.comp_assoc, LinearMap.rTensor_def, LinearMap.rTensor_def, LinearMap.lTensor_def,
          ← _root_.TensorProduct.map_comp, ← _root_.TensorProduct.map_comp,
          LinearMap.comp_id, LinearMap.comp_id, LinearMap.id_comp, ← LinearMap.lTensor_def,
          cotensorRightCoact_def]
      exact LinearMap.congr_fun hcomp (Coalgebra.comul x)
    have hR :
        _root_.TensorProduct.map LinearMap.id
            (_root_.TensorProduct.map (cotensorRetract K S M).toLinearMap
              (cotensorRetract K S M).toLinearMap)
            (Coalgebra.comul.lTensor _ (Coalgebra.comul x)) =
          (Coalgebra.comul (R := K) (A := S)).lTensor (CotensorCoalgebra K S M)
            (cotensorRightCoact K S M x) := by
      have hcomp :
          _root_.TensorProduct.map LinearMap.id
              (_root_.TensorProduct.map (cotensorRetract K S M).toLinearMap
                (cotensorRetract K S M).toLinearMap) ∘ₗ
              (Coalgebra.comul (R := K) (A := CotensorCoalgebra K S M)).lTensor
                (CotensorCoalgebra K S M) =
            (Coalgebra.comul (R := K) (A := S)).lTensor (CotensorCoalgebra K S M) ∘ₗ
              (cotensorRetract K S M).toLinearMap.lTensor (CotensorCoalgebra K S M) := by
        apply _root_.TensorProduct.ext'; intro a b
        have hret :
            _root_.TensorProduct.map (cotensorRetract K S M).toLinearMap
                (cotensorRetract K S M).toLinearMap (Coalgebra.comul b) =
              Coalgebra.comul (cotensorRetract K S M b) :=
          LinearMap.congr_fun (cotensorRetract K S M).map_comp_comul b
        change a ⊗ₜ[K] _root_.TensorProduct.map (cotensorRetract K S M).toLinearMap
            (cotensorRetract K S M).toLinearMap (Coalgebra.comul b) =
          a ⊗ₜ[K] Coalgebra.comul (cotensorRetract K S M b)
        rw [hret]
      exact LinearMap.congr_fun hcomp (Coalgebra.comul x)
    exact hL.symm.trans (h2.trans hR)
  lTensor_counit_comp_coact := by
    apply LinearMap.ext; intro x
    change (Coalgebra.counit (R := K) (A := S)).lTensor (CotensorCoalgebra K S M)
      ((cotensorRetract K S M).toLinearMap.lTensor _ (Coalgebra.comul x)) = x ⊗ₜ[K] 1
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, (cotensorRetract K S M).counit_comp,
      Coalgebra.lTensor_counit_comul]

/-- `(S, S)`-bicomodule structure on `CotensorCoalgebra K S M`. -/
noncomputable instance cotensorBicomodule :
    Bicomodule K S S (CotensorCoalgebra K S M) where
  bicomodule_compat := by
    apply LinearMap.ext; intro x
    have h2 := congrArg (_root_.TensorProduct.map (cotensorRetract K S M).toLinearMap
      (_root_.TensorProduct.map LinearMap.id (cotensorRetract K S M).toLinearMap))
      (Coalgebra.coassoc_apply (R := K) x)
    have hL :
        _root_.TensorProduct.map (cotensorRetract K S M).toLinearMap
            (_root_.TensorProduct.map LinearMap.id (cotensorRetract K S M).toLinearMap)
            (_root_.TensorProduct.assoc K (CotensorCoalgebra K S M) (CotensorCoalgebra K S M)
              (CotensorCoalgebra K S M) (Coalgebra.comul.rTensor _ (Coalgebra.comul x))) =
          _root_.TensorProduct.assoc K S (CotensorCoalgebra K S M) S
            ((cotensorLeftCoact K S M).rTensor S (cotensorRightCoact K S M x)) := by
      have hcomp :
          _root_.TensorProduct.map (cotensorRetract K S M).toLinearMap
              (_root_.TensorProduct.map LinearMap.id (cotensorRetract K S M).toLinearMap) ∘ₗ
              (_root_.TensorProduct.assoc K (CotensorCoalgebra K S M) (CotensorCoalgebra K S M)
                (CotensorCoalgebra K S M)).toLinearMap ∘ₗ
              (Coalgebra.comul (R := K) (A := CotensorCoalgebra K S M)).rTensor
                (CotensorCoalgebra K S M) =
            (_root_.TensorProduct.assoc K S (CotensorCoalgebra K S M) S).toLinearMap ∘ₗ
              (cotensorLeftCoact K S M).rTensor S ∘ₗ
              (cotensorRetract K S M).toLinearMap.lTensor (CotensorCoalgebra K S M) := by
        rw [← LinearMap.comp_assoc,
          _root_.TensorProduct.map_map_comp_assoc_eq (cotensorRetract K S M).toLinearMap
            (LinearMap.id : CotensorCoalgebra K S M →ₗ[K] CotensorCoalgebra K S M)
            (cotensorRetract K S M).toLinearMap,
          LinearMap.comp_assoc, LinearMap.rTensor_def, LinearMap.rTensor_def, LinearMap.lTensor_def,
          ← _root_.TensorProduct.map_comp, ← _root_.TensorProduct.map_comp,
          LinearMap.comp_id, LinearMap.comp_id, LinearMap.id_comp, ← LinearMap.rTensor_def,
          cotensorLeftCoact_def]
      exact LinearMap.congr_fun hcomp (Coalgebra.comul x)
    have hR :
        _root_.TensorProduct.map (cotensorRetract K S M).toLinearMap
            (_root_.TensorProduct.map LinearMap.id (cotensorRetract K S M).toLinearMap)
            (Coalgebra.comul.lTensor _ (Coalgebra.comul x)) =
          (cotensorRightCoact K S M).lTensor S (cotensorLeftCoact K S M x) := by
      have hcomp :
          _root_.TensorProduct.map (cotensorRetract K S M).toLinearMap
              (_root_.TensorProduct.map LinearMap.id (cotensorRetract K S M).toLinearMap) ∘ₗ
              (Coalgebra.comul (R := K) (A := CotensorCoalgebra K S M)).lTensor
                (CotensorCoalgebra K S M) =
            (cotensorRightCoact K S M).lTensor S ∘ₗ
              (cotensorRetract K S M).toLinearMap.rTensor (CotensorCoalgebra K S M) := by
        apply _root_.TensorProduct.ext'; intro a b; rfl
      exact LinearMap.congr_fun hcomp (Coalgebra.comul x)
    exact hL.symm.trans (h2.trans hR)

variable {K S M}

/-- `cotensorProj K S M n` intertwines the induced left `S`-coaction on `CotensorCoalgebra K S M`
with the left `S`-coaction on `cotensorPower K S M n`. -/
theorem cotensorProj_lcoact (n : ℕ) (x : CotensorCoalgebra K S M) :
    (cotensorProj K S M n).lTensor S (LeftComodule.lcoact (R := K) (C := S) x) =
      LeftComodule.lcoact (R := K) (C := S) (cotensorProj K S M n x) := by
  obtain ⟨N, hN⟩ := cotensorProj_support_finite x
  conv_lhs => rw [cotensorCoalgebra_eq_sum_cotensorIncl x hN]
  conv_rhs => rw [cotensorCoalgebra_eq_sum_cotensorIncl x hN]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 : LeftComodule.lcoact (R := K) (C := S)
      (cotensorIncl K S M m (cotensorProj K S M m x)) =
    cotensorLeftCoact K S M (cotensorIncl K S M m (cotensorProj K S M m x)) := rfl
  rw [h1, cotensorIncl_lcoact, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  by_cases hmn : m = n
  · subst hmn; simp [cotensorProj_comp_cotensorIncl_self, cotensorProj_cotensorIncl_self]
  · have h0 : cotensorProj K S M n ∘ₗ cotensorIncl K S M m = 0 :=
      LinearMap.ext (cotensorProj_cotensorIncl_of_ne hmn)
    rw [h0, LinearMap.lTensor_zero, LinearMap.zero_apply, cotensorProj_cotensorIncl_of_ne hmn,
      map_zero]

/-- `cotensorProj K S M n` intertwines the induced right `S`-coaction on `CotensorCoalgebra K S M`
with the right `S`-coaction on `cotensorPower K S M n`. -/
theorem cotensorProj_coact (n : ℕ) (x : CotensorCoalgebra K S M) :
    (cotensorProj K S M n).rTensor S (TauCeti.Comodule.coact (R := K) (C := S) x) =
      TauCeti.Comodule.coact (R := K) (C := S) (cotensorProj K S M n x) := by
  obtain ⟨N, hN⟩ := cotensorProj_support_finite x
  conv_lhs => rw [cotensorCoalgebra_eq_sum_cotensorIncl x hN]
  conv_rhs => rw [cotensorCoalgebra_eq_sum_cotensorIncl x hN]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 : TauCeti.Comodule.coact (R := K) (C := S)
      (cotensorIncl K S M m (cotensorProj K S M m x)) =
    cotensorRightCoact K S M (cotensorIncl K S M m (cotensorProj K S M m x)) := rfl
  rw [h1, cotensorIncl_coact, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  by_cases hmn : m = n
  · subst hmn; simp [cotensorProj_comp_cotensorIncl_self, cotensorProj_cotensorIncl_self]
  · have h0 : cotensorProj K S M n ∘ₗ cotensorIncl K S M m = 0 :=
      LinearMap.ext (cotensorProj_cotensorIncl_of_ne hmn)
    rw [h0, LinearMap.rTensor_zero, LinearMap.zero_apply, cotensorProj_cotensorIncl_of_ne hmn,
      map_zero]

end InducedBicomodule

end Coalgebra
