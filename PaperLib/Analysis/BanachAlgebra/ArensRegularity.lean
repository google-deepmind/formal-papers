module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Analysis.Normed.Algebra.Arens.ApproximateUnit

import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.Dual.Goldstine

/-!
# Arens Regularity, Topological Centers, and Annihilator Banach Algebras

This module builds the foundational theory of Arens regularity, strong Arens irregularity (SAI),
left and right topological centers, dual module actions, and annihilator Banach algebras on top of
`TauCeti.arensMul` ($\Box$) and `TauCeti.arensMulRev` ($\diamond$).

For a (possibly non-unital) normed algebra `A` over a nontrivially normed field `𝕜`, the canonical
left and right module actions of `A` on its dual `StrongDual 𝕜 A` are
`(dualRightAction 𝕜 A f a) x = f (a * x)` (written $f_a = (L_a)^*(f)$ in Gupta–Singh) and
`(dualLeftAction 𝕜 A a f) x = f (x * a)` (written ${}_a f = (R_a)^*(f)$), while the induced
bidual-to-dual maps are `(bidualRightAction 𝕜 A f φ) a = φ (dualLeftAction 𝕜 A a f)` ($f_\varphi$)
and `(bidualLeftAction 𝕜 A φ f) a = φ (dualRightAction 𝕜 A f a)` (${}_\varphi f$).

## Main declarations

- `BanachAlgebra.dualRightAction`, `BanachAlgebra.dualLeftAction`,
  `BanachAlgebra.bidualRightAction`, `BanachAlgebra.bidualLeftAction`: explicit Arens-stage actions
  with exact norm bounds and equations linking them to `TauCeti.arensMul` and `TauCeti.arensMulRev`.
- `BanachAlgebra.leftTopologicalCenter`, `BanachAlgebra.rightTopologicalCenter`: left and right
  topological centers $Z_t^{(l)}(A^{**})$ and $Z_t^{(r)}(A^{**})$ as `Submodule 𝕜` of the bidual.
- `BanachAlgebra.IsArensRegular`, `BanachAlgebra.IsLeftStronglyArensIrregular`,
  `BanachAlgebra.IsRightStronglyArensIrregular`, `BanachAlgebra.IsStronglyArensIrregular`:
  Arens regularity and left/right/two-sided strong Arens irregularity predicates.
- `BanachAlgebra.isArensRegular_iff_leftTopologicalCenter_eq_top`,
  `BanachAlgebra.isArensRegular_iff_rightTopologicalCenter_eq_top`,
  `BanachAlgebra.isArensRegular_iff_topologicalCenters_eq_top`,
  `BanachAlgebra.isArensRegular_and_isStronglyArensIrregular_iff_surjective`:
  standard characterizations of Arens regularity and reflexivity via topological centers.
- `BanachAlgebra.tendsto_eval_arensMul_of_tendsto_weakDual`,
  `BanachAlgebra.arensMulRev_apply_eq_of_tendsto_weakDual`,
  `BanachAlgebra.tendsto_eval_arensMulRev_right_of_tendsto_weakDual`,
  `BanachAlgebra.arensMul_apply_right_eq_of_tendsto_weakDual`:
  filter/ultrafilter limit formulas for $\phi \diamond \psi$, $\phi \Box \psi$,
  $\psi \Box \phi$, and $\psi \diamond \phi$ when $\phi$ is a weak*-limit of canonical images
  `inclusionInDoubleDual 𝕜 A (x i)`.
- `BanachAlgebra.ArensLeftBidual`, `BanachAlgebra.ArensRightBidual`:
  the bidual equipped with the first ($\Box$) and second ($\diamond$) Arens products as genuine
  `NonUnitalNormedRing` / `CompleteSpace` Banach algebras.
- `BanachAlgebra.leftAnnihilator`, `BanachAlgebra.rightAnnihilator`,
  `BanachAlgebra.IsAnnihilatorBanachAlgebra`: left and right annihilator ideals and the Rickart
  annihilator Banach algebra predicate, together with invariance under continuous algebra
  equivalences and concrete witnesses on `ℂ`.

## References

* Ved Prakash Gupta, Lav Kumar Singh, *On strong Arens irregularity of projective tensor product
  of Hilbert-Schmidt space*, arXiv:2108.13946 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Topology Metric NormedSpace ContinuousLinearMap

namespace BanachAlgebra

section Actions

variable (𝕜 A : Type*) [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A]
  [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

attribute [local instance] ContinuousLinearMap.strongDualSeminormedAddCommGroup
  ContinuousLinearMap.strongDualNormedSpace
  ContinuousLinearMap.strongBidualSeminormedAddCommGroup
  ContinuousLinearMap.strongBidualNormedSpace

/-- Right module action of `A` on `A*`: `(dualRightAction 𝕜 A f a) x = f (a * x)`.
In Gupta–Singh (2022), this functional is written $f_a = (L_a)^*(f)$. -/
def dualRightAction (f : StrongDual 𝕜 A) (a : A) : StrongDual 𝕜 A :=
  (ContinuousLinearMap.mul 𝕜 A).bilinearTranspose f a

/-- Left module action of `A` on `A*`: `(dualLeftAction 𝕜 A a f) x = f (x * a)`.
In Gupta–Singh (2022), this functional is written ${}_a f = (R_a)^*(f)$. -/
def dualLeftAction (a : A) (f : StrongDual 𝕜 A) : StrongDual 𝕜 A :=
  (ContinuousLinearMap.mul 𝕜 A).flip.bilinearTranspose f a

/-- Left bidual-to-dual map: `(bidualLeftAction 𝕜 A φ f) a = φ (dualRightAction 𝕜 A f a)`.
In Gupta–Singh (2022), this functional is written ${}_\varphi f \in A^*$. -/
def bidualLeftAction (φ : StrongDual 𝕜 (StrongDual 𝕜 A)) (f : StrongDual 𝕜 A) : StrongDual 𝕜 A :=
  (ContinuousLinearMap.mul 𝕜 A).bilinearTranspose.bilinearTranspose φ f

/-- Right bidual-to-dual map: `(bidualRightAction 𝕜 A f φ) a = φ (dualLeftAction 𝕜 A a f)`.
In Gupta–Singh (2022), this functional is written $f_\varphi \in A^*$. -/
def bidualRightAction (f : StrongDual 𝕜 A) (φ : StrongDual 𝕜 (StrongDual 𝕜 A)) : StrongDual 𝕜 A :=
  (ContinuousLinearMap.mul 𝕜 A).flip.bilinearTranspose.bilinearTranspose φ f

variable {𝕜 A}

theorem dualRightAction_def (f : StrongDual 𝕜 A) (a : A) :
    dualRightAction 𝕜 A f a = (ContinuousLinearMap.mul 𝕜 A).bilinearTranspose f a := rfl

theorem dualLeftAction_def (a : A) (f : StrongDual 𝕜 A) :
    dualLeftAction 𝕜 A a f = (ContinuousLinearMap.mul 𝕜 A).flip.bilinearTranspose f a := rfl

theorem bidualLeftAction_def (φ : StrongDual 𝕜 (StrongDual 𝕜 A)) (f : StrongDual 𝕜 A) :
    bidualLeftAction 𝕜 A φ f =
      (ContinuousLinearMap.mul 𝕜 A).bilinearTranspose.bilinearTranspose φ f := rfl

theorem bidualRightAction_def (f : StrongDual 𝕜 A) (φ : StrongDual 𝕜 (StrongDual 𝕜 A)) :
    bidualRightAction 𝕜 A f φ =
      (ContinuousLinearMap.mul 𝕜 A).flip.bilinearTranspose.bilinearTranspose φ f := rfl

@[simp, grind =]
theorem dualRightAction_apply (f : StrongDual 𝕜 A) (a x : A) :
    dualRightAction 𝕜 A f a x = f (a * x) := by
  simp [dualRightAction]

@[simp, grind =]
theorem dualLeftAction_apply (a : A) (f : StrongDual 𝕜 A) (x : A) :
    dualLeftAction 𝕜 A a f x = f (x * a) := by
  simp [dualLeftAction]

@[simp, grind =]
theorem bidualLeftAction_apply (φ : StrongDual 𝕜 (StrongDual 𝕜 A)) (f : StrongDual 𝕜 A) (a : A) :
    bidualLeftAction 𝕜 A φ f a = φ (dualRightAction 𝕜 A f a) := by
  simp [bidualLeftAction, dualRightAction]

@[simp, grind =]
theorem bidualRightAction_apply (f : StrongDual 𝕜 A) (φ : StrongDual 𝕜 (StrongDual 𝕜 A)) (a : A) :
    bidualRightAction 𝕜 A f φ a = φ (dualLeftAction 𝕜 A a f) := by
  simp [bidualRightAction, dualLeftAction]

/-- Evaluation of the first Arens product $\varphi \Box \psi$ via `bidualLeftAction`. -/
theorem arensMul_apply_eq_bidualLeftAction
    (φ ψ : StrongDual 𝕜 (StrongDual 𝕜 A)) (f : StrongDual 𝕜 A) :
    TauCeti.arensMul 𝕜 A φ ψ f = φ (bidualLeftAction 𝕜 A ψ f) := by
  simp [TauCeti.arensMul_apply, bidualLeftAction_def]

/-- Evaluation of the second Arens product $\varphi \diamond \psi$ via `bidualRightAction`. -/
theorem arensMulRev_apply_eq_bidualRightAction
    (φ ψ : StrongDual 𝕜 (StrongDual 𝕜 A)) (f : StrongDual 𝕜 A) :
    TauCeti.arensMulRev 𝕜 A φ ψ f = ψ (bidualRightAction 𝕜 A f φ) := by
  simp [TauCeti.arensMulRev_apply, bidualRightAction_def]

/-- Norm bound `‖dualRightAction 𝕜 A f a‖ ≤ ‖f‖ * ‖a‖`. -/
theorem norm_dualRightAction_le (f : StrongDual 𝕜 A) (a : A) :
    ‖dualRightAction 𝕜 A f a‖ ≤ ‖f‖ * ‖a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  calc
    ‖dualRightAction 𝕜 A f a x‖ = ‖f (a * x)‖ := by rw [dualRightAction_apply]
    _ ≤ ‖f‖ * ‖a * x‖ := f.le_opNorm _
    _ ≤ ‖f‖ * (‖a‖ * ‖x‖) := by gcongr; exact norm_mul_le a x
    _ = ‖f‖ * ‖a‖ * ‖x‖ := by ring

/-- Norm bound `‖dualLeftAction 𝕜 A a f‖ ≤ ‖f‖ * ‖a‖`. -/
theorem norm_dualLeftAction_le (a : A) (f : StrongDual 𝕜 A) :
    ‖dualLeftAction 𝕜 A a f‖ ≤ ‖f‖ * ‖a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  calc
    ‖dualLeftAction 𝕜 A a f x‖ = ‖f (x * a)‖ := by rw [dualLeftAction_apply]
    _ ≤ ‖f‖ * ‖x * a‖ := f.le_opNorm _
    _ ≤ ‖f‖ * (‖x‖ * ‖a‖) := by gcongr; exact norm_mul_le x a
    _ = ‖f‖ * ‖a‖ * ‖x‖ := by ring

/-- Norm bound `‖bidualLeftAction 𝕜 A φ f‖ ≤ ‖φ‖ * ‖f‖`. -/
theorem norm_bidualLeftAction_le (φ : StrongDual 𝕜 (StrongDual 𝕜 A)) (f : StrongDual 𝕜 A) :
    ‖bidualLeftAction 𝕜 A φ f‖ ≤ ‖φ‖ * ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ ?_
  calc
    ‖bidualLeftAction 𝕜 A φ f a‖ = ‖φ (dualRightAction 𝕜 A f a)‖ := by rw [bidualLeftAction_apply]
    _ ≤ ‖φ‖ * ‖dualRightAction 𝕜 A f a‖ := φ.le_opNorm _
    _ ≤ ‖φ‖ * (‖f‖ * ‖a‖) := by gcongr; exact norm_dualRightAction_le f a
    _ = ‖φ‖ * ‖f‖ * ‖a‖ := by ring

/-- Norm bound `‖bidualRightAction 𝕜 A f φ‖ ≤ ‖φ‖ * ‖f‖`. -/
theorem norm_bidualRightAction_le (f : StrongDual 𝕜 A) (φ : StrongDual 𝕜 (StrongDual 𝕜 A)) :
    ‖bidualRightAction 𝕜 A f φ‖ ≤ ‖φ‖ * ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ ?_
  calc
    ‖bidualRightAction 𝕜 A f φ a‖ = ‖φ (dualLeftAction 𝕜 A a f)‖ := by rw [bidualRightAction_apply]
    _ ≤ ‖φ‖ * ‖dualLeftAction 𝕜 A a f‖ := φ.le_opNorm _
    _ ≤ ‖φ‖ * (‖f‖ * ‖a‖) := by gcongr; exact norm_dualLeftAction_le a f
    _ = ‖φ‖ * ‖f‖ * ‖a‖ := by ring

end Actions

/-! ### Topological Centers and Arens Regularity -/

section TopologicalCenters

variable (𝕜 A : Type*) [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A]
  [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

attribute [local instance] ContinuousLinearMap.strongDualSeminormedAddCommGroup
  ContinuousLinearMap.strongDualNormedSpace
  ContinuousLinearMap.strongBidualSeminormedAddCommGroup
  ContinuousLinearMap.strongBidualNormedSpace

/-- The **left topological center** $Z_t^{(l)}(A^{**})$ of a normed algebra `A`: the submodule of
elements $\varphi \in A^{**}$ satisfying $\varphi \Box \psi = \varphi \diamond \psi$ for all
$\psi \in A^{**}$. -/
def leftTopologicalCenter : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 A)) where
  carrier := {φ | ∀ ψ, TauCeti.arensMul 𝕜 A φ ψ = TauCeti.arensMulRev 𝕜 A φ ψ}
  add_mem' {φ₁ φ₂} h₁ h₂ ψ := by simp [h₁ ψ, h₂ ψ]
  zero_mem' ψ := by simp
  smul_mem' c {φ} h ψ := by simp [h ψ]

/-- The **right topological center** $Z_t^{(r)}(A^{**})$ of a normed algebra `A`: the submodule of
elements $\varphi \in A^{**}$ satisfying $\psi \Box \varphi = \psi \diamond \varphi$ for all
$\psi \in A^{**}$. -/
def rightTopologicalCenter : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 A)) where
  carrier := {φ | ∀ ψ, TauCeti.arensMul 𝕜 A ψ φ = TauCeti.arensMulRev 𝕜 A ψ φ}
  add_mem' {φ₁ φ₂} h₁ h₂ ψ := by simp [h₁ ψ, h₂ ψ]
  zero_mem' ψ := by simp
  smul_mem' c {φ} h ψ := by simp [h ψ]

/-- A normed algebra `A` is **Arens regular** if the two Arens products $\Box$ and $\diamond$
agree on $A^{**}$. -/
def IsArensRegular : Prop :=
  ∀ φ ψ : StrongDual 𝕜 (StrongDual 𝕜 A),
    TauCeti.arensMul 𝕜 A φ ψ = TauCeti.arensMulRev 𝕜 A φ ψ

/-- A normed algebra `A` is **left strongly Arens irregular** if its left topological center equals
the canonical image $J(A)$ in $A^{**}$. -/
def IsLeftStronglyArensIrregular : Prop :=
  leftTopologicalCenter 𝕜 A = (inclusionInDoubleDual 𝕜 A).range

/-- A normed algebra `A` is **right strongly Arens irregular** if its right topological center
equals the canonical image $J(A)$ in $A^{**}$. -/
def IsRightStronglyArensIrregular : Prop :=
  rightTopologicalCenter 𝕜 A = (inclusionInDoubleDual 𝕜 A).range

/-- A normed algebra `A` is **strongly Arens irregular** (SAI) if it is both left and right
strongly Arens irregular. -/
def IsStronglyArensIrregular : Prop :=
  IsLeftStronglyArensIrregular 𝕜 A ∧ IsRightStronglyArensIrregular 𝕜 A

variable {𝕜 A}

@[simp, grind =]
theorem mem_leftTopologicalCenter_iff {φ : StrongDual 𝕜 (StrongDual 𝕜 A)} :
    φ ∈ leftTopologicalCenter 𝕜 A ↔
      ∀ ψ, TauCeti.arensMul 𝕜 A φ ψ = TauCeti.arensMulRev 𝕜 A φ ψ := Iff.rfl

@[simp, grind =]
theorem mem_rightTopologicalCenter_iff {φ : StrongDual 𝕜 (StrongDual 𝕜 A)} :
    φ ∈ rightTopologicalCenter 𝕜 A ↔
      ∀ ψ, TauCeti.arensMul 𝕜 A ψ φ = TauCeti.arensMulRev 𝕜 A ψ φ := Iff.rfl

theorem isArensRegular_def :
    IsArensRegular 𝕜 A =
      ∀ φ ψ : StrongDual 𝕜 (StrongDual 𝕜 A),
        TauCeti.arensMul 𝕜 A φ ψ = TauCeti.arensMulRev 𝕜 A φ ψ := rfl

@[grind =]
theorem isArensRegular_iff :
    IsArensRegular 𝕜 A ↔
      ∀ φ ψ : StrongDual 𝕜 (StrongDual 𝕜 A),
        TauCeti.arensMul 𝕜 A φ ψ = TauCeti.arensMulRev 𝕜 A φ ψ := Iff.rfl

theorem isLeftStronglyArensIrregular_def :
    IsLeftStronglyArensIrregular 𝕜 A =
      (leftTopologicalCenter 𝕜 A = (inclusionInDoubleDual 𝕜 A).range) := rfl

@[grind =]
theorem isLeftStronglyArensIrregular_iff :
    IsLeftStronglyArensIrregular 𝕜 A ↔
      leftTopologicalCenter 𝕜 A = (inclusionInDoubleDual 𝕜 A).range := Iff.rfl

theorem isRightStronglyArensIrregular_def :
    IsRightStronglyArensIrregular 𝕜 A =
      (rightTopologicalCenter 𝕜 A = (inclusionInDoubleDual 𝕜 A).range) := rfl

@[grind =]
theorem isRightStronglyArensIrregular_iff :
    IsRightStronglyArensIrregular 𝕜 A ↔
      rightTopologicalCenter 𝕜 A = (inclusionInDoubleDual 𝕜 A).range := Iff.rfl

theorem isStronglyArensIrregular_def :
    IsStronglyArensIrregular 𝕜 A =
      (IsLeftStronglyArensIrregular 𝕜 A ∧ IsRightStronglyArensIrregular 𝕜 A) := rfl

@[grind =]
theorem isStronglyArensIrregular_iff :
    IsStronglyArensIrregular 𝕜 A ↔
      IsLeftStronglyArensIrregular 𝕜 A ∧ IsRightStronglyArensIrregular 𝕜 A := Iff.rfl

/-- Every element of $J(A)$ lies in the left topological center $Z_t^{(l)}(A^{**})$. -/
theorem inclusionInDoubleDual_mem_leftTopologicalCenter (a : A) :
    inclusionInDoubleDual 𝕜 A a ∈ leftTopologicalCenter 𝕜 A :=
  fun ψ ↦ TauCeti.arensMul_inclusionInDoubleDual_left_eq_arensMulRev a ψ

/-- Every element of $J(A)$ lies in the right topological center $Z_t^{(r)}(A^{**})$. -/
theorem inclusionInDoubleDual_mem_rightTopologicalCenter (a : A) :
    inclusionInDoubleDual 𝕜 A a ∈ rightTopologicalCenter 𝕜 A :=
  fun ψ ↦ TauCeti.arensMul_inclusionInDoubleDual_right_eq_arensMulRev ψ a

/-- The canonical image $J(A)$ is contained in $Z_t^{(l)}(A^{**}) \cap Z_t^{(r)}(A^{**})$. -/
theorem range_inclusionInDoubleDual_le_inf_topologicalCenters :
    (inclusionInDoubleDual 𝕜 A).range ≤
      leftTopologicalCenter 𝕜 A ⊓ rightTopologicalCenter 𝕜 A := by
  rintro _ ⟨a, rfl⟩
  exact ⟨inclusionInDoubleDual_mem_leftTopologicalCenter a,
    inclusionInDoubleDual_mem_rightTopologicalCenter a⟩

/-- `A` is Arens regular iff $Z_t^{(l)}(A^{**}) = A^{**}$. -/
theorem isArensRegular_iff_leftTopologicalCenter_eq_top :
    IsArensRegular 𝕜 A ↔ leftTopologicalCenter 𝕜 A = ⊤ := by
  simp [IsArensRegular, Submodule.eq_top_iff']

/-- `A` is Arens regular iff $Z_t^{(r)}(A^{**}) = A^{**}$. -/
theorem isArensRegular_iff_rightTopologicalCenter_eq_top :
    IsArensRegular 𝕜 A ↔ rightTopologicalCenter 𝕜 A = ⊤ := by
  simp only [IsArensRegular, Submodule.eq_top_iff', mem_rightTopologicalCenter_iff]
  exact ⟨fun h ψ φ ↦ h φ ψ, fun h φ ψ ↦ h ψ φ⟩

/-- `A` is Arens regular iff both topological centers equal $A^{**}$. -/
theorem isArensRegular_iff_topologicalCenters_eq_top :
    IsArensRegular 𝕜 A ↔
      leftTopologicalCenter 𝕜 A = ⊤ ∧ rightTopologicalCenter 𝕜 A = ⊤ :=
  ⟨fun h ↦ ⟨isArensRegular_iff_leftTopologicalCenter_eq_top.mp h,
    isArensRegular_iff_rightTopologicalCenter_eq_top.mp h⟩,
   fun h ↦ isArensRegular_iff_leftTopologicalCenter_eq_top.mpr h.1⟩

/-- A normed algebra is both Arens regular and strongly Arens irregular if and only if
the canonical bidual map $J : A \to A^{**}$ is surjective (i.e., $A$ is reflexive). -/
theorem isArensRegular_and_isStronglyArensIrregular_iff_surjective :
    (IsArensRegular 𝕜 A ∧ IsStronglyArensIrregular 𝕜 A) ↔
      Function.Surjective (inclusionInDoubleDual 𝕜 A) := by
  constructor
  · rintro ⟨hreg, hl, -⟩
    rw [isArensRegular_iff_leftTopologicalCenter_eq_top] at hreg
    rw [isLeftStronglyArensIrregular_iff, hreg] at hl
    exact LinearMap.range_eq_top.mp hl.symm
  · intro hsurj
    have hrange : (inclusionInDoubleDual 𝕜 A).range = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hinf := range_inclusionInDoubleDual_le_inf_topologicalCenters (𝕜 := 𝕜) (A := A)
    rw [hrange, top_le_iff, inf_eq_top_iff] at hinf
    exact ⟨isArensRegular_iff_leftTopologicalCenter_eq_top.mpr hinf.1,
      by simp [IsLeftStronglyArensIrregular, hinf.1, hrange],
      by simp [IsRightStronglyArensIrregular, hinf.2, hrange]⟩

/-- If there exists $\varphi \in Z_t^{(l)}(A^{**}) \setminus J(A)$, then `A` is not left strongly
Arens irregular (hence not strongly Arens irregular). -/
theorem not_isLeftStronglyArensIrregular_of_exists
    (h : ∃ φ ∈ leftTopologicalCenter 𝕜 A, φ ∉ (inclusionInDoubleDual 𝕜 A).range) :
    ¬ IsLeftStronglyArensIrregular 𝕜 A := by
  rcases h with ⟨φ, hφ_mem, hφ_not⟩
  intro hSAI
  rw [isLeftStronglyArensIrregular_iff] at hSAI
  exact hφ_not (hSAI ▸ hφ_mem)

/-- If there exists $\varphi \in Z_t^{(r)}(A^{**}) \setminus J(A)$, then `A` is not right strongly
Arens irregular (hence not strongly Arens irregular). -/
theorem not_isRightStronglyArensIrregular_of_exists
    (h : ∃ φ ∈ rightTopologicalCenter 𝕜 A, φ ∉ (inclusionInDoubleDual 𝕜 A).range) :
    ¬ IsRightStronglyArensIrregular 𝕜 A := by
  rcases h with ⟨φ, hφ_mem, hφ_not⟩
  intro hSAI
  rw [isRightStronglyArensIrregular_iff] at hSAI
  exact hφ_not (hSAI ▸ hφ_mem)

end TopologicalCenters

/-! ### Weak-Star Density of Dense Subsets of `A` in Topological Centers -/

section WeakStarDensity

variable {𝕜 A : Type*} [RCLike 𝕜] [SeminormedAddCommGroup A] [NormedSpace 𝕜 A]

/-- Any norm-dense subset `S` of `A` has weak*-dense canonical image in $A^{**}$ (by Goldstine's
theorem), hence its image is weak*-dense inside both $Z_t^{(l)}(A^{**})$ and
$Z_t^{(r)}(A^{**})$. -/
theorem dense_image_inclusionInDoubleDualWeak_of_dense {S : Set A} (hS : Dense S) :
    Dense (inclusionInDoubleDualWeak 𝕜 A '' (toWeakSpace 𝕜 A '' S)) := by
  have hcont : Continuous (toWeakSpace 𝕜 A) := (toWeakSpaceCLM 𝕜 A).continuous
  have h1 : Dense (toWeakSpace 𝕜 A '' S) :=
    DenseRange.dense_image (toWeakSpace 𝕜 A).surjective.denseRange hcont hS
  rw [dense_iff_closure_eq]
  refine Set.eq_univ_of_forall fun φ ↦ ?_
  have hsub : inclusionInDoubleDualWeak 𝕜 A '' closure (toWeakSpace 𝕜 A '' S) ⊆
      closure (inclusionInDoubleDualWeak 𝕜 A '' (toWeakSpace 𝕜 A '' S)) :=
    image_closure_subset_closure_image (inclusionInDoubleDualWeak 𝕜 A).continuous
  rw [h1.closure_eq, Set.image_univ] at hsub
  have hcl : closure (Set.range (inclusionInDoubleDualWeak 𝕜 A)) ⊆
      closure (inclusionInDoubleDualWeak 𝕜 A '' (toWeakSpace 𝕜 A '' S)) :=
    closure_minimal hsub isClosed_closure
  exact hcl ((NormedSpace.denseRange_inclusionInDoubleDualWeak (𝕜 := 𝕜) (E := A)).closure_eq ▸
    Set.mem_univ φ)

end WeakStarDensity

/-! ### Filter and Ultrafilter Limit Formulas for Arens Products -/

section FilterLimits

variable {𝕜 A ι : Type*} [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A]
  [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

attribute [local instance] ContinuousLinearMap.strongDualSeminormedAddCommGroup
  ContinuousLinearMap.strongDualNormedSpace
  ContinuousLinearMap.strongBidualSeminormedAddCommGroup
  ContinuousLinearMap.strongBidualNormedSpace

/-- If `J (x i) → φ` weak* in $A^{**}$ along a filter `l`, then for every `f : A*` and
`ψ : A**`, `(φ □ ψ) f` is the limit along `l` of `ψ (dualRightAction 𝕜 A f (x i))`. -/
theorem tendsto_eval_arensMul_of_tendsto_weakDual {l : Filter ι} {x : ι → A}
    {φ : StrongDual 𝕜 (StrongDual 𝕜 A)}
    (hφ : Tendsto (fun i ↦ StrongDual.toWeakDual (inclusionInDoubleDual 𝕜 A (x i))) l
      (𝓝 (StrongDual.toWeakDual φ)))
    (ψ : StrongDual 𝕜 (StrongDual 𝕜 A)) (f : StrongDual 𝕜 A) :
    Tendsto (fun i ↦ ψ (dualRightAction 𝕜 A f (x i))) l (𝓝 (TauCeti.arensMul 𝕜 A φ ψ f)) := by
  rw [arensMul_apply_eq_bidualLeftAction]
  simpa using (WeakDual.tendsto_iff_forall_eval_tendsto.mp hφ) (bidualLeftAction 𝕜 A ψ f)

/-- If `J (x i) → φ` weak* in $A^{**}$ along a filter `l` and `dualRightAction 𝕜 A f (x i) → g`
weak* in $A^*$, then `bidualRightAction 𝕜 A f φ = g`. -/
theorem bidualRightAction_eq_of_tendsto_weakDual {l : Filter ι} [l.NeBot] {x : ι → A}
    {φ : StrongDual 𝕜 (StrongDual 𝕜 A)}
    (hφ : Tendsto (fun i ↦ StrongDual.toWeakDual (inclusionInDoubleDual 𝕜 A (x i))) l
      (𝓝 (StrongDual.toWeakDual φ)))
    {f g : StrongDual 𝕜 A}
    (hg : Tendsto (fun i ↦ StrongDual.toWeakDual (dualRightAction 𝕜 A f (x i))) l
      (𝓝 (StrongDual.toWeakDual g))) :
    bidualRightAction 𝕜 A f φ = g := by
  ext a
  have h1 : Tendsto (fun i ↦ f (x i * a)) l (𝓝 (bidualRightAction 𝕜 A f φ a)) := by
    simpa [bidualRightAction_apply] using
      (WeakDual.tendsto_iff_forall_eval_tendsto.mp hφ) (dualLeftAction 𝕜 A a f)
  have h2 : Tendsto (fun i ↦ f (x i * a)) l (𝓝 (g a)) := by
    simpa using (WeakDual.tendsto_iff_forall_eval_tendsto.mp hg) a
  exact tendsto_nhds_unique h1 h2

/-- Second Arens product formula from weak*-convergence of `J (x i) → φ` and
`dualRightAction 𝕜 A f (x i) → g`: `(φ ◇ ψ) f = ψ g`. -/
theorem arensMulRev_apply_eq_of_tendsto_weakDual {l : Filter ι} [l.NeBot] {x : ι → A}
    {φ : StrongDual 𝕜 (StrongDual 𝕜 A)}
    (hφ : Tendsto (fun i ↦ StrongDual.toWeakDual (inclusionInDoubleDual 𝕜 A (x i))) l
      (𝓝 (StrongDual.toWeakDual φ)))
    (ψ : StrongDual 𝕜 (StrongDual 𝕜 A)) {f g : StrongDual 𝕜 A}
    (hg : Tendsto (fun i ↦ StrongDual.toWeakDual (dualRightAction 𝕜 A f (x i))) l
      (𝓝 (StrongDual.toWeakDual g))) :
    TauCeti.arensMulRev 𝕜 A φ ψ f = ψ g := by
  rw [arensMulRev_apply_eq_bidualRightAction, bidualRightAction_eq_of_tendsto_weakDual hφ hg]

/-- Symmetric formula for the second Arens product on the right: if `J (x i) → φ` weak* in $A^{**}$
along `l`, then `ψ (dualLeftAction 𝕜 A (x i) f) → (ψ ◇ φ) f`. -/
theorem tendsto_eval_arensMulRev_right_of_tendsto_weakDual {l : Filter ι} {x : ι → A}
    {φ : StrongDual 𝕜 (StrongDual 𝕜 A)}
    (hφ : Tendsto (fun i ↦ StrongDual.toWeakDual (inclusionInDoubleDual 𝕜 A (x i))) l
      (𝓝 (StrongDual.toWeakDual φ)))
    (ψ : StrongDual 𝕜 (StrongDual 𝕜 A)) (f : StrongDual 𝕜 A) :
    Tendsto (fun i ↦ ψ (dualLeftAction 𝕜 A (x i) f)) l (𝓝 (TauCeti.arensMulRev 𝕜 A ψ φ f)) := by
  rw [arensMulRev_apply_eq_bidualRightAction]
  simpa using (WeakDual.tendsto_iff_forall_eval_tendsto.mp hφ) (bidualRightAction 𝕜 A f ψ)

/-- Symmetric formula for `bidualLeftAction`: if `J (x i) → φ` weak* in $A^{**}$ and
`dualLeftAction 𝕜 A (x i) f → g` weak* in $A^*$ along `l`, then `bidualLeftAction 𝕜 A φ f = g`. -/
theorem bidualLeftAction_eq_of_tendsto_weakDual {l : Filter ι} [l.NeBot] {x : ι → A}
    {φ : StrongDual 𝕜 (StrongDual 𝕜 A)}
    (hφ : Tendsto (fun i ↦ StrongDual.toWeakDual (inclusionInDoubleDual 𝕜 A (x i))) l
      (𝓝 (StrongDual.toWeakDual φ)))
    {f g : StrongDual 𝕜 A}
    (hg : Tendsto (fun i ↦ StrongDual.toWeakDual (dualLeftAction 𝕜 A (x i) f)) l
      (𝓝 (StrongDual.toWeakDual g))) :
    bidualLeftAction 𝕜 A φ f = g := by
  ext a
  have h1 : Tendsto (fun i ↦ f (a * x i)) l (𝓝 (bidualLeftAction 𝕜 A φ f a)) := by
    simpa [bidualLeftAction_apply] using
      (WeakDual.tendsto_iff_forall_eval_tendsto.mp hφ) (dualRightAction 𝕜 A f a)
  have h2 : Tendsto (fun i ↦ f (a * x i)) l (𝓝 (g a)) := by
    simpa using (WeakDual.tendsto_iff_forall_eval_tendsto.mp hg) a
  exact tendsto_nhds_unique h1 h2

/-- Symmetric first Arens product formula on the right: if `J (x i) → φ` weak* in $A^{**}$ and
`dualLeftAction 𝕜 A (x i) f → g` weak* in $A^*$ along `l`, then `(ψ □ φ) f = ψ g`. -/
theorem arensMul_apply_right_eq_of_tendsto_weakDual {l : Filter ι} [l.NeBot] {x : ι → A}
    {φ : StrongDual 𝕜 (StrongDual 𝕜 A)}
    (hφ : Tendsto (fun i ↦ StrongDual.toWeakDual (inclusionInDoubleDual 𝕜 A (x i))) l
      (𝓝 (StrongDual.toWeakDual φ)))
    (ψ : StrongDual 𝕜 (StrongDual 𝕜 A)) {f g : StrongDual 𝕜 A}
    (hg : Tendsto (fun i ↦ StrongDual.toWeakDual (dualLeftAction 𝕜 A (x i) f)) l
      (𝓝 (StrongDual.toWeakDual g))) :
    TauCeti.arensMul 𝕜 A ψ φ f = ψ g := by
  rw [arensMul_apply_eq_bidualLeftAction, bidualLeftAction_eq_of_tendsto_weakDual hφ hg]

end FilterLimits

/-! ### Bidual Banach Algebras for the First and Second Arens Products -/

section BidualDefs

variable (𝕜 A : Type*) [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup A] [NormedSpace 𝕜 A]

/-- The bidual $A^{**}$ equipped with the first Arens product $\Box$ (`TauCeti.arensMul`). -/
@[ext]
structure ArensLeftBidual where
  /-- The underlying continuous bidual functional. -/
  toStrongDual : StrongDual 𝕜 (StrongDual 𝕜 A)

/-- The bidual $A^{**}$ equipped with the second Arens product $\diamond$ (`TauCeti.arensMulRev`).
-/
@[ext]
structure ArensRightBidual where
  /-- The underlying continuous bidual functional. -/
  toStrongDual : StrongDual 𝕜 (StrongDual 𝕜 A)

end BidualDefs

namespace ArensLeftBidual

section VectorSpace

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup A] [NormedSpace 𝕜 A]

theorem toStrongDual_injective :
    Function.Injective (toStrongDual : ArensLeftBidual 𝕜 A → StrongDual 𝕜 (StrongDual 𝕜 A)) :=
  fun _ _ ↦ ArensLeftBidual.ext

instance : Zero (ArensLeftBidual 𝕜 A) := ⟨⟨0⟩⟩

instance : Add (ArensLeftBidual 𝕜 A) := ⟨fun x y ↦ ⟨x.toStrongDual + y.toStrongDual⟩⟩

instance : Neg (ArensLeftBidual 𝕜 A) := ⟨fun x ↦ ⟨-x.toStrongDual⟩⟩

instance : Sub (ArensLeftBidual 𝕜 A) := ⟨fun x y ↦ ⟨x.toStrongDual - y.toStrongDual⟩⟩

instance {R : Type*} [SMul R (StrongDual 𝕜 (StrongDual 𝕜 A))] : SMul R (ArensLeftBidual 𝕜 A) :=
  ⟨fun c x ↦ ⟨c • x.toStrongDual⟩⟩

@[simp, grind =] theorem toStrongDual_zero : (0 : ArensLeftBidual 𝕜 A).toStrongDual = 0 := rfl

@[simp, grind =] theorem toStrongDual_add (x y : ArensLeftBidual 𝕜 A) :
    (x + y).toStrongDual = x.toStrongDual + y.toStrongDual := rfl

@[simp, grind =] theorem toStrongDual_neg (x : ArensLeftBidual 𝕜 A) :
    (-x).toStrongDual = -x.toStrongDual := rfl

@[simp, grind =] theorem toStrongDual_sub (x y : ArensLeftBidual 𝕜 A) :
    (x - y).toStrongDual = x.toStrongDual - y.toStrongDual := rfl

@[simp, grind =] theorem toStrongDual_smul {R : Type*} [SMul R (StrongDual 𝕜 (StrongDual 𝕜 A))]
    (c : R) (x : ArensLeftBidual 𝕜 A) :
    (c • x).toStrongDual = c • x.toStrongDual := rfl

instance : AddCommGroup (ArensLeftBidual 𝕜 A) :=
  toStrongDual_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module 𝕜 (ArensLeftBidual 𝕜 A) :=
  toStrongDual_injective.module 𝕜
    { toFun := toStrongDual, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    fun _ _ ↦ rfl

/-- The norm on `ArensLeftBidual 𝕜 A` as an `AddGroupNorm`. -/
def addGroupNorm : AddGroupNorm (ArensLeftBidual 𝕜 A) where
  toFun x := ‖x.toStrongDual‖
  map_zero' := by simp
  add_le' x y := norm_add_le x.toStrongDual y.toStrongDual
  neg' x := norm_neg x.toStrongDual
  eq_zero_of_map_eq_zero' x hx := ArensLeftBidual.ext <| by
    rw [toStrongDual_zero]
    ext f
    have h0 : ‖x.toStrongDual f‖ ≤ 0 := by simpa [hx] using x.toStrongDual.le_opNorm f
    exact norm_le_zero_iff.mp h0

instance : NormedAddCommGroup (ArensLeftBidual 𝕜 A) :=
  addGroupNorm.toNormedAddCommGroup

@[simp, grind =] theorem norm_eq (x : ArensLeftBidual 𝕜 A) : ‖x‖ = ‖x.toStrongDual‖ := rfl

instance : NormedSpace 𝕜 (ArensLeftBidual 𝕜 A) where
  norm_smul_le c x := by
    rw [norm_eq, norm_eq, toStrongDual_smul]
    exact norm_smul_le c x.toStrongDual

/-- Linear isometric equivalence between `ArensLeftBidual 𝕜 A` and `StrongDual 𝕜 (StrongDual 𝕜 A)`.
-/
def toStrongDualEquiv : ArensLeftBidual 𝕜 A ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 A) where
  toFun := toStrongDual
  invFun := mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

@[simp, grind =] theorem toStrongDualEquiv_apply (x : ArensLeftBidual 𝕜 A) :
    toStrongDualEquiv x = x.toStrongDual := rfl

@[simp, grind =] theorem toStrongDualEquiv_symm_apply (φ : StrongDual 𝕜 (StrongDual 𝕜 A)) :
    toStrongDualEquiv.symm φ = ⟨φ⟩ := rfl

instance [CompleteSpace 𝕜] : CompleteSpace (ArensLeftBidual 𝕜 A) :=
  (completeSpace_congr (e := toStrongDualEquiv.toEquiv)
    toStrongDualEquiv.isometry.isUniformEmbedding).mpr inferInstance

end VectorSpace

section Algebra

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A]
  [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

attribute [local instance] ContinuousLinearMap.strongDualSeminormedAddCommGroup
  ContinuousLinearMap.strongDualNormedSpace
  ContinuousLinearMap.strongBidualSeminormedAddCommGroup
  ContinuousLinearMap.strongBidualNormedSpace

instance : Mul (ArensLeftBidual 𝕜 A) :=
  ⟨fun x y ↦ ⟨TauCeti.arensMul 𝕜 A x.toStrongDual y.toStrongDual⟩⟩

@[simp, grind =] theorem toStrongDual_mul (x y : ArensLeftBidual 𝕜 A) :
    (x * y).toStrongDual = TauCeti.arensMul 𝕜 A x.toStrongDual y.toStrongDual := rfl

instance : NonUnitalRing (ArensLeftBidual 𝕜 A) where
  mul_assoc x y z := ArensLeftBidual.ext (TauCeti.arensMul_assoc _ _ _)
  left_distrib x y z := ArensLeftBidual.ext (map_add _ _ _)
  right_distrib x y z := ArensLeftBidual.ext (by
    simp only [toStrongDual_mul, toStrongDual_add, map_add, add_apply])
  zero_mul x := ArensLeftBidual.ext (by simp)
  mul_zero x := ArensLeftBidual.ext (by simp)

instance : IsScalarTower 𝕜 (ArensLeftBidual 𝕜 A) (ArensLeftBidual 𝕜 A) where
  smul_assoc c x y := ArensLeftBidual.ext (by simp)

instance : SMulCommClass 𝕜 (ArensLeftBidual 𝕜 A) (ArensLeftBidual 𝕜 A) where
  smul_comm c x y := ArensLeftBidual.ext (by simp)

instance : NonUnitalNormedRing (ArensLeftBidual 𝕜 A) where
  dist_eq x y := by rw [dist_eq_norm_sub, norm_sub_rev, sub_eq_add_neg, add_comm]
  norm_mul_le x y := by
    simpa only [norm_eq, toStrongDual_mul] using
      TauCeti.norm_arensMul_le x.toStrongDual y.toStrongDual

end Algebra

end ArensLeftBidual

namespace ArensRightBidual

section VectorSpace

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup A] [NormedSpace 𝕜 A]

theorem toStrongDual_injective :
    Function.Injective (toStrongDual : ArensRightBidual 𝕜 A → StrongDual 𝕜 (StrongDual 𝕜 A)) :=
  fun _ _ ↦ ArensRightBidual.ext

instance : Zero (ArensRightBidual 𝕜 A) := ⟨⟨0⟩⟩

instance : Add (ArensRightBidual 𝕜 A) := ⟨fun x y ↦ ⟨x.toStrongDual + y.toStrongDual⟩⟩

instance : Neg (ArensRightBidual 𝕜 A) := ⟨fun x ↦ ⟨-x.toStrongDual⟩⟩

instance : Sub (ArensRightBidual 𝕜 A) := ⟨fun x y ↦ ⟨x.toStrongDual - y.toStrongDual⟩⟩

instance {R : Type*} [SMul R (StrongDual 𝕜 (StrongDual 𝕜 A))] : SMul R (ArensRightBidual 𝕜 A) :=
  ⟨fun c x ↦ ⟨c • x.toStrongDual⟩⟩

@[simp, grind =] theorem toStrongDual_zero : (0 : ArensRightBidual 𝕜 A).toStrongDual = 0 := rfl

@[simp, grind =] theorem toStrongDual_add (x y : ArensRightBidual 𝕜 A) :
    (x + y).toStrongDual = x.toStrongDual + y.toStrongDual := rfl

@[simp, grind =] theorem toStrongDual_neg (x : ArensRightBidual 𝕜 A) :
    (-x).toStrongDual = -x.toStrongDual := rfl

@[simp, grind =] theorem toStrongDual_sub (x y : ArensRightBidual 𝕜 A) :
    (x - y).toStrongDual = x.toStrongDual - y.toStrongDual := rfl

@[simp, grind =] theorem toStrongDual_smul {R : Type*} [SMul R (StrongDual 𝕜 (StrongDual 𝕜 A))]
    (c : R) (x : ArensRightBidual 𝕜 A) :
    (c • x).toStrongDual = c • x.toStrongDual := rfl

instance : AddCommGroup (ArensRightBidual 𝕜 A) :=
  toStrongDual_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module 𝕜 (ArensRightBidual 𝕜 A) :=
  toStrongDual_injective.module 𝕜
    { toFun := toStrongDual, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    fun _ _ ↦ rfl

/-- The norm on `ArensRightBidual 𝕜 A` as an `AddGroupNorm`. -/
def addGroupNorm : AddGroupNorm (ArensRightBidual 𝕜 A) where
  toFun x := ‖x.toStrongDual‖
  map_zero' := by simp
  add_le' x y := norm_add_le x.toStrongDual y.toStrongDual
  neg' x := norm_neg x.toStrongDual
  eq_zero_of_map_eq_zero' x hx := ArensRightBidual.ext <| by
    rw [toStrongDual_zero]
    ext f
    have h0 : ‖x.toStrongDual f‖ ≤ 0 := by simpa [hx] using x.toStrongDual.le_opNorm f
    exact norm_le_zero_iff.mp h0

instance : NormedAddCommGroup (ArensRightBidual 𝕜 A) :=
  addGroupNorm.toNormedAddCommGroup

@[simp, grind =] theorem norm_eq (x : ArensRightBidual 𝕜 A) : ‖x‖ = ‖x.toStrongDual‖ := rfl

instance : NormedSpace 𝕜 (ArensRightBidual 𝕜 A) where
  norm_smul_le c x := by
    rw [norm_eq, norm_eq, toStrongDual_smul]
    exact norm_smul_le c x.toStrongDual

/-- Linear isometric equivalence between `ArensRightBidual 𝕜 A` and `StrongDual 𝕜 (StrongDual 𝕜 A)`.
-/
def toStrongDualEquiv : ArensRightBidual 𝕜 A ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 A) where
  toFun := toStrongDual
  invFun := mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

@[simp, grind =] theorem toStrongDualEquiv_apply (x : ArensRightBidual 𝕜 A) :
    toStrongDualEquiv x = x.toStrongDual := rfl

@[simp, grind =] theorem toStrongDualEquiv_symm_apply (φ : StrongDual 𝕜 (StrongDual 𝕜 A)) :
    toStrongDualEquiv.symm φ = ⟨φ⟩ := rfl

instance [CompleteSpace 𝕜] : CompleteSpace (ArensRightBidual 𝕜 A) :=
  (completeSpace_congr (e := toStrongDualEquiv.toEquiv)
    toStrongDualEquiv.isometry.isUniformEmbedding).mpr inferInstance

end VectorSpace

section Algebra

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A]
  [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

attribute [local instance] ContinuousLinearMap.strongDualSeminormedAddCommGroup
  ContinuousLinearMap.strongDualNormedSpace
  ContinuousLinearMap.strongBidualSeminormedAddCommGroup
  ContinuousLinearMap.strongBidualNormedSpace

instance : Mul (ArensRightBidual 𝕜 A) :=
  ⟨fun x y ↦ ⟨TauCeti.arensMulRev 𝕜 A x.toStrongDual y.toStrongDual⟩⟩

@[simp, grind =] theorem toStrongDual_mul (x y : ArensRightBidual 𝕜 A) :
    (x * y).toStrongDual = TauCeti.arensMulRev 𝕜 A x.toStrongDual y.toStrongDual := rfl

instance : NonUnitalRing (ArensRightBidual 𝕜 A) where
  mul_assoc x y z := ArensRightBidual.ext (TauCeti.arensMulRev_assoc _ _ _)
  left_distrib x y z := ArensRightBidual.ext (map_add _ _ _)
  right_distrib x y z := ArensRightBidual.ext (by
    simp only [toStrongDual_mul, toStrongDual_add, map_add, add_apply])
  zero_mul x := ArensRightBidual.ext (by simp)
  mul_zero x := ArensRightBidual.ext (by simp)

instance : IsScalarTower 𝕜 (ArensRightBidual 𝕜 A) (ArensRightBidual 𝕜 A) where
  smul_assoc c x y := ArensRightBidual.ext (by simp)

instance : SMulCommClass 𝕜 (ArensRightBidual 𝕜 A) (ArensRightBidual 𝕜 A) where
  smul_comm c x y := ArensRightBidual.ext (by simp)

instance : NonUnitalNormedRing (ArensRightBidual 𝕜 A) where
  dist_eq x y := by rw [dist_eq_norm_sub, norm_sub_rev, sub_eq_add_neg, add_comm]
  norm_mul_le x y := by
    simpa only [norm_eq, toStrongDual_mul] using
      TauCeti.norm_arensMulRev_le x.toStrongDual y.toStrongDual

end Algebra

end ArensRightBidual

/-! ### Annihilator Ideals and Annihilator Banach Algebras -/

section LeftAnnihilator

variable (𝕜 : Type*) {B : Type*} [NormedField 𝕜] [NonUnitalSeminormedRing B]
  [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B]

/-- The **left annihilator** $\mathcal{A}^l_B(S) = \{x \in B : \forall s \in S,\, x s = 0\}$ of a
subset `S` of a normed algebra `B`, as a `Submodule 𝕜 B`. -/
def leftAnnihilator (S : Set B) : Submodule 𝕜 B where
  carrier := {x | ∀ s ∈ S, x * s = 0}
  add_mem' {x y} hx hy s hs := by rw [add_mul, hx s hs, hy s hs, add_zero]
  zero_mem' s _ := zero_mul s
  smul_mem' c {x} hx s hs := by rw [smul_mul_assoc, hx s hs, smul_zero]

variable {𝕜}

@[simp, grind =]
theorem mem_leftAnnihilator_iff {S : Set B} {x : B} :
    x ∈ leftAnnihilator 𝕜 S ↔ ∀ s ∈ S, x * s = 0 := Iff.rfl

/-- `leftAnnihilator 𝕜 S` is closed under left multiplication by elements of `B` (it is a left
ideal). -/
theorem mul_mem_leftAnnihilator {S : Set B} {x : B} (b : B) (hx : x ∈ leftAnnihilator 𝕜 S) :
    b * x ∈ leftAnnihilator 𝕜 S := fun s hs ↦ by
  rw [mul_assoc, hx s hs, mul_zero]

end LeftAnnihilator

section RightAnnihilator

variable (𝕜 : Type*) {B : Type*} [NormedField 𝕜] [NonUnitalSeminormedRing B]
  [NormedSpace 𝕜 B] [SMulCommClass 𝕜 B B]

/-- The **right annihilator** $\mathcal{A}^r_B(S) = \{x \in B : \forall s \in S,\, s x = 0\}$ of a
subset `S` of a normed algebra `B`, as a `Submodule 𝕜 B`. -/
def rightAnnihilator (S : Set B) : Submodule 𝕜 B where
  carrier := {x | ∀ s ∈ S, s * x = 0}
  add_mem' {x y} hx hy s hs := by rw [mul_add, hx s hs, hy s hs, add_zero]
  zero_mem' s _ := mul_zero s
  smul_mem' c {x} hx s hs := by rw [mul_smul_comm, hx s hs, smul_zero]

variable {𝕜}

@[simp, grind =]
theorem mem_rightAnnihilator_iff {S : Set B} {x : B} :
    x ∈ rightAnnihilator 𝕜 S ↔ ∀ s ∈ S, s * x = 0 := Iff.rfl

/-- `rightAnnihilator 𝕜 S` is closed under right multiplication by elements of `B` (it is a right
ideal). -/
theorem mul_mem_rightAnnihilator {S : Set B} {x : B} (hx : x ∈ rightAnnihilator 𝕜 S) (b : B) :
    x * b ∈ rightAnnihilator 𝕜 S := fun s hs ↦ by
  rw [← mul_assoc, hx s hs, zero_mul]

end RightAnnihilator

section Annihilator

variable {𝕜 B : Type*} [NormedField 𝕜] [NonUnitalSeminormedRing B]
  [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]

/-- A subset `I : Submodule 𝕜 B` is a **closed left ideal** if it is closed and stable under left
multiplication by `B`. -/
def IsClosedLeftIdeal (I : Submodule 𝕜 B) : Prop :=
  IsClosed (I : Set B) ∧ ∀ b : B, ∀ x ∈ I, b * x ∈ I

/-- A subset `J : Submodule 𝕜 B` is a **closed right ideal** if it is closed and stable under right
multiplication by `B`. -/
def IsClosedRightIdeal (J : Submodule 𝕜 B) : Prop :=
  IsClosed (J : Set B) ∧ ∀ x ∈ J, ∀ b : B, x * b ∈ J

variable (𝕜 B) in
/-- A normed algebra `B` over `𝕜` is an **annihilator Banach algebra** (Rickart 1960; Palmer
1994; Gupta–Singh 2022 §3.3) if:
1. $\mathcal{A}^l_B(B) = (0)$ and $\mathcal{A}^r_B(B) = (0)$,
2. for every proper closed left ideal $I \subsetneq B$, $\mathcal{A}^r_B(I) \ne (0)$, and
3. for every proper closed right ideal $J \subsetneq B$, $\mathcal{A}^l_B(J) \ne (0)$. -/
def IsAnnihilatorBanachAlgebra : Prop :=
  leftAnnihilator 𝕜 (Set.univ : Set B) = ⊥ ∧
    rightAnnihilator 𝕜 (Set.univ : Set B) = ⊥ ∧
    (∀ I : Submodule 𝕜 B, IsClosedLeftIdeal I → I ≠ ⊤ → rightAnnihilator 𝕜 (I : Set B) ≠ ⊥) ∧
    (∀ J : Submodule 𝕜 B, IsClosedRightIdeal J → J ≠ ⊤ → leftAnnihilator 𝕜 (J : Set B) ≠ ⊥)

variable (𝕜 B) in
theorem isAnnihilatorBanachAlgebra_def :
    IsAnnihilatorBanachAlgebra 𝕜 B =
      (leftAnnihilator 𝕜 (Set.univ : Set B) = ⊥ ∧
        rightAnnihilator 𝕜 (Set.univ : Set B) = ⊥ ∧
        (∀ I : Submodule 𝕜 B, IsClosedLeftIdeal I → I ≠ ⊤ → rightAnnihilator 𝕜 (I : Set B) ≠ ⊥) ∧
        (∀ J : Submodule 𝕜 B, IsClosedRightIdeal J → J ≠ ⊤ → leftAnnihilator 𝕜 (J : Set B) ≠ ⊥)) :=
  rfl

/-- If there is a nonzero element `x : B` whose right annihilator is all of `B` (i.e. `x * y = 0`
for all `y : B`), then `B` is not an annihilator Banach algebra. -/
theorem not_isAnnihilatorBanachAlgebra_of_exists_left_annihilator
    (h : ∃ x : B, x ≠ 0 ∧ rightAnnihilator 𝕜 ({x} : Set B) = ⊤) :
    ¬ IsAnnihilatorBanachAlgebra 𝕜 B := by
  rcases h with ⟨x, hx0, htop⟩
  intro hAnn
  have hx_mem : x ∈ leftAnnihilator 𝕜 (Set.univ : Set B) := fun y _ ↦ by
    have hy : y ∈ rightAnnihilator 𝕜 ({x} : Set B) := htop.symm ▸ Submodule.mem_top
    exact hy x (Set.mem_singleton x)
  rw [hAnn.1, Submodule.mem_bot] at hx_mem
  exact hx0 hx_mem

/-- If there is a nonzero element `x : B` whose left annihilator is all of `B` (i.e. `y * x = 0`
for all `y : B`), then `B` is not an annihilator Banach algebra. -/
theorem not_isAnnihilatorBanachAlgebra_of_exists_right_annihilator
    (h : ∃ x : B, x ≠ 0 ∧ leftAnnihilator 𝕜 ({x} : Set B) = ⊤) :
    ¬ IsAnnihilatorBanachAlgebra 𝕜 B := by
  rcases h with ⟨x, hx0, htop⟩
  intro hAnn
  have hx_mem : x ∈ rightAnnihilator 𝕜 (Set.univ : Set B) := fun y _ ↦ by
    have hy : y ∈ leftAnnihilator 𝕜 ({x} : Set B) := htop.symm ▸ Submodule.mem_top
    exact hy x (Set.mem_singleton x)
  rw [hAnn.2.1, Submodule.mem_bot] at hx_mem
  exact hx0 hx_mem

end Annihilator

/-! ### Invariance Under Continuous Algebra Equivalences -/

section InvarianceHelpers

variable {𝕜 A B : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup A] [NormedSpace 𝕜 A]
  [SeminormedAddCommGroup B] [NormedSpace 𝕜 B]

private lemma precomp_precomp_inclusionInDoubleDual (T : A →L[𝕜] B) (a : A) :
    precomp 𝕜 (precomp 𝕜 T) (inclusionInDoubleDual 𝕜 A a) =
      inclusionInDoubleDual 𝕜 B (T a) := by
  ext f; simp

private lemma precomp_precomp_left_inv (e : A ≃L[𝕜] B)
    (φ : StrongDual 𝕜 (StrongDual 𝕜 A)) :
    precomp 𝕜 (precomp 𝕜 (e.symm : B →L[𝕜] A))
      (precomp 𝕜 (precomp 𝕜 (e : A →L[𝕜] B)) φ) = φ := by
  ext f
  change φ ((f ∘L (e.symm : B →L[𝕜] A)) ∘L (e : A →L[𝕜] B)) = φ f
  congr 1; ext a; simp

private lemma precomp_precomp_right_inv (e : A ≃L[𝕜] B)
    (ψ : StrongDual 𝕜 (StrongDual 𝕜 B)) :
    precomp 𝕜 (precomp 𝕜 (e : A →L[𝕜] B))
      (precomp 𝕜 (precomp 𝕜 (e.symm : B →L[𝕜] A)) ψ) = ψ := by
  ext g
  change ψ ((g ∘L (e : A →L[𝕜] B)) ∘L (e.symm : B →L[𝕜] A)) = ψ g
  congr 1; ext b; simp

private lemma precomp_precomp_injective (e : A ≃L[𝕜] B) :
    Function.Injective
      (precomp 𝕜 (precomp 𝕜 (e : A →L[𝕜] B)) :
        StrongDual 𝕜 (StrongDual 𝕜 A) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 B)) :=
  Function.LeftInverse.injective (precomp_precomp_left_inv e)

end InvarianceHelpers

section Invariance

variable {𝕜 A B : Type*} [NontriviallyNormedField 𝕜]
  [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NonUnitalSeminormedRing B] [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]

attribute [local instance] ContinuousLinearMap.strongDualSeminormedAddCommGroup
  ContinuousLinearMap.strongDualNormedSpace
  ContinuousLinearMap.strongBidualSeminormedAddCommGroup
  ContinuousLinearMap.strongBidualNormedSpace

/-- Arens regularity is invariant under multiplicative continuous linear equivalences. -/
theorem isArensRegular_iff_of_equiv (e : A ≃L[𝕜] B) (he : ∀ x y, e (x * y) = e x * e y) :
    IsArensRegular 𝕜 A ↔ IsArensRegular 𝕜 B := by
  have he_symm : ∀ x y, e.symm (x * y) = e.symm x * e.symm y := fun x y ↦ by
    apply e.injective; simp [he]
  constructor
  · intro hA φ ψ
    apply precomp_precomp_injective e.symm
    rw [ContinuousLinearMap.precomp_precomp_arensMul (e.symm : B →L[𝕜] A) he_symm,
      ContinuousLinearMap.precomp_precomp_arensMulRev (e.symm : B →L[𝕜] A) he_symm]
    exact hA _ _
  · intro hB φ ψ
    apply precomp_precomp_injective e
    rw [ContinuousLinearMap.precomp_precomp_arensMul (e : A →L[𝕜] B) he,
      ContinuousLinearMap.precomp_precomp_arensMulRev (e : A →L[𝕜] B) he]
    exact hB _ _

/-- Left strong Arens irregularity is invariant under multiplicative continuous linear
equivalences. -/
theorem isLeftStronglyArensIrregular_iff_of_equiv (e : A ≃L[𝕜] B)
    (he : ∀ x y, e (x * y) = e x * e y) :
    IsLeftStronglyArensIrregular 𝕜 A ↔ IsLeftStronglyArensIrregular 𝕜 B := by
  have he_symm : ∀ x y, e.symm (x * y) = e.symm x * e.symm y := fun x y ↦ by
    apply e.injective; simp [he]
  have hcenterA : ∀ φ, φ ∈ leftTopologicalCenter 𝕜 A ↔
      precomp 𝕜 (precomp 𝕜 (e : A →L[𝕜] B)) φ ∈ leftTopologicalCenter 𝕜 B := by
    intro φ
    constructor
    · intro hφ ψ
      apply precomp_precomp_injective e.symm
      rw [ContinuousLinearMap.precomp_precomp_arensMul (e.symm : B →L[𝕜] A) he_symm,
        ContinuousLinearMap.precomp_precomp_arensMulRev (e.symm : B →L[𝕜] A) he_symm,
        precomp_precomp_left_inv e]
      exact hφ _
    · intro hφ ψ
      apply precomp_precomp_injective e
      rw [ContinuousLinearMap.precomp_precomp_arensMul (e : A →L[𝕜] B) he,
        ContinuousLinearMap.precomp_precomp_arensMulRev (e : A →L[𝕜] B) he]
      exact hφ _
  have hrangeA : ∀ φ, φ ∈ (inclusionInDoubleDual 𝕜 A).range ↔
      precomp 𝕜 (precomp 𝕜 (e : A →L[𝕜] B)) φ ∈ (inclusionInDoubleDual 𝕜 B).range := by
    intro φ
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨e a, (precomp_precomp_inclusionInDoubleDual (e : A →L[𝕜] B) a).symm⟩
    · rintro ⟨b, hb⟩
      refine ⟨e.symm b, ?_⟩
      apply precomp_precomp_injective e
      simpa using (precomp_precomp_inclusionInDoubleDual (e : A →L[𝕜] B) (e.symm b)).trans
        (by simpa using hb)
  constructor
  · intro hA
    rw [isLeftStronglyArensIrregular_iff] at hA ⊢
    ext ψ
    have := SetLike.ext_iff.mp hA (precomp 𝕜 (precomp 𝕜 (e.symm : B →L[𝕜] A)) ψ)
    rw [hcenterA, hrangeA, precomp_precomp_right_inv e] at this
    exact this
  · intro hB
    rw [isLeftStronglyArensIrregular_iff] at hB ⊢
    ext φ
    rw [hcenterA, hrangeA]
    exact SetLike.ext_iff.mp hB (precomp 𝕜 (precomp 𝕜 (e : A →L[𝕜] B)) φ)

/-- Right strong Arens irregularity is invariant under multiplicative continuous linear
equivalences. -/
theorem isRightStronglyArensIrregular_iff_of_equiv (e : A ≃L[𝕜] B)
    (he : ∀ x y, e (x * y) = e x * e y) :
    IsRightStronglyArensIrregular 𝕜 A ↔ IsRightStronglyArensIrregular 𝕜 B := by
  have he_symm : ∀ x y, e.symm (x * y) = e.symm x * e.symm y := fun x y ↦ by
    apply e.injective; simp [he]
  have hcenterA : ∀ φ, φ ∈ rightTopologicalCenter 𝕜 A ↔
      precomp 𝕜 (precomp 𝕜 (e : A →L[𝕜] B)) φ ∈ rightTopologicalCenter 𝕜 B := by
    intro φ
    constructor
    · intro hφ ψ
      apply precomp_precomp_injective e.symm
      rw [ContinuousLinearMap.precomp_precomp_arensMul (e.symm : B →L[𝕜] A) he_symm,
        ContinuousLinearMap.precomp_precomp_arensMulRev (e.symm : B →L[𝕜] A) he_symm,
        precomp_precomp_left_inv e]
      exact hφ _
    · intro hφ ψ
      apply precomp_precomp_injective e
      rw [ContinuousLinearMap.precomp_precomp_arensMul (e : A →L[𝕜] B) he,
        ContinuousLinearMap.precomp_precomp_arensMulRev (e : A →L[𝕜] B) he]
      exact hφ _
  have hrangeA : ∀ φ, φ ∈ (inclusionInDoubleDual 𝕜 A).range ↔
      precomp 𝕜 (precomp 𝕜 (e : A →L[𝕜] B)) φ ∈ (inclusionInDoubleDual 𝕜 B).range := by
    intro φ
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨e a, (precomp_precomp_inclusionInDoubleDual (e : A →L[𝕜] B) a).symm⟩
    · rintro ⟨b, hb⟩
      refine ⟨e.symm b, ?_⟩
      apply precomp_precomp_injective e
      simpa using (precomp_precomp_inclusionInDoubleDual (e : A →L[𝕜] B) (e.symm b)).trans
        (by simpa using hb)
  constructor
  · intro hA
    rw [isRightStronglyArensIrregular_iff] at hA ⊢
    ext ψ
    have := SetLike.ext_iff.mp hA (precomp 𝕜 (precomp 𝕜 (e.symm : B →L[𝕜] A)) ψ)
    rw [hcenterA, hrangeA, precomp_precomp_right_inv e] at this
    exact this
  · intro hB
    rw [isRightStronglyArensIrregular_iff] at hB ⊢
    ext φ
    rw [hcenterA, hrangeA]
    exact SetLike.ext_iff.mp hB (precomp 𝕜 (precomp 𝕜 (e : A →L[𝕜] B)) φ)

/-- Strong Arens irregularity is invariant under multiplicative continuous linear equivalences. -/
theorem isStronglyArensIrregular_iff_of_equiv (e : A ≃L[𝕜] B)
    (he : ∀ x y, e (x * y) = e x * e y) :
    IsStronglyArensIrregular 𝕜 A ↔ IsStronglyArensIrregular 𝕜 B :=
  and_congr (isLeftStronglyArensIrregular_iff_of_equiv e he)
    (isRightStronglyArensIrregular_iff_of_equiv e he)

end Invariance

/-! ### Concrete Witnesses -/

section Witnesses

/-- `ℂ` is both Arens regular and strongly Arens irregular (as a reflexive Banach algebra). -/
theorem isArensRegular_and_isStronglyArensIrregular_complex :
    IsArensRegular ℂ ℂ ∧ IsStronglyArensIrregular ℂ ℂ := by
  rw [isArensRegular_and_isStronglyArensIrregular_iff_surjective]
  intro φ
  refine ⟨φ (ContinuousLinearMap.id ℂ ℂ), ?_⟩
  ext f
  have hf : f = (f 1) • ContinuousLinearMap.id ℂ ℂ := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    have hz : f z = f (z • (1 : ℂ)) := by simp
    rw [hz, map_smul, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  conv_lhs => rw [hf]
  conv_rhs => rw [hf]
  simp

/-- `ℂ` is an annihilator Banach algebra over `ℂ`. -/
theorem isAnnihilatorBanachAlgebra_complex : IsAnnihilatorBanachAlgebra ℂ ℂ := by
  have hsub_bot : ∀ I : Submodule ℂ ℂ, I ≠ ⊤ → I = ⊥ := fun I hne ↦ by
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    apply hne
    rw [Submodule.eq_top_iff']
    intro y
    simpa [smul_eq_mul, div_mul_cancel₀ y hx0] using I.smul_mem (y / x) hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x; simp only [mem_leftAnnihilator_iff, Set.mem_univ, forall_const, Submodule.mem_bot]
    exact ⟨fun h ↦ by simpa using h 1, fun h _ ↦ by simp [h]⟩
  · ext x; simp only [mem_rightAnnihilator_iff, Set.mem_univ, forall_const, Submodule.mem_bot]
    exact ⟨fun h ↦ by simpa using h 1, fun h _ ↦ by simp [h]⟩
  · intro I _ hne
    rw [hsub_bot I hne]
    intro hbot
    have h1 : (1 : ℂ) ∈ rightAnnihilator ℂ ((⊥ : Submodule ℂ ℂ) : Set ℂ) := by
      intro s hs
      rw [SetLike.mem_coe, Submodule.mem_bot] at hs
      simp [hs]
    rw [hbot, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  · intro J _ hne
    rw [hsub_bot J hne]
    intro hbot
    have h1 : (1 : ℂ) ∈ leftAnnihilator ℂ ((⊥ : Submodule ℂ ℂ) : Set ℂ) := by
      intro s hs
      rw [SetLike.mem_coe, Submodule.mem_bot] at hs
      simp [hs]
    rw [hbot, Submodule.mem_bot] at h1
    exact one_ne_zero h1

end Witnesses

end BanachAlgebra
