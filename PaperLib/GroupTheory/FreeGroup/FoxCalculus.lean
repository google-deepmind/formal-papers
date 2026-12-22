module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Nilpotent
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Quotient

import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Fox Free Differential Calculus

This module formalizes Ralph H. Fox's free differential calculus on integral free group rings
$\mathbb{Z}[\mathrm{FreeGroup}\,\alpha]$. We bridge `TauCeti.MonoidAlgebra.augmentation` on
$\mathbb{Z}[\mathrm{FreeGroup}\,\alpha]$ to the bialgebra counit `Bialgebra.counitAlgHom`,
construct the Fox semidirect product $\mathbb{Z}[F_\alpha] \rtimes F_\alpha$ and universal lift
`FreeGroup.foxSemidirectLift`, define the word and $\mathbb{Z}$-linear Fox partial derivatives
`FreeGroup.foxGroupDeriv` and `FreeGroup.foxDeriv` without decidability assumptions on $\alpha$,
prove the 1-cocycle, inverse, twisted Leibniz, uniqueness, conjugation, natural and integer power,
generator-injection functoriality, subgroup-closure support, isolated-occurrence, and substitution
chain rules, and establish Fox's fundamental augmentation identity together with its evaluation on
relators and concrete `[Nontrivial]` witnesses on `FreeGroup (Fin 2)`.

## Main declarations

* `FreeGroup.augmentation_eq_counitAlgHom`, `FreeGroup.augmentation_apply_eq_counit`,
  `FreeGroup.augmentation_of`: identification of `TauCeti.MonoidAlgebra.augmentation` on
  `MonoidAlgebra ℤ (FreeGroup α)` with `Bialgebra.counitAlgHom` and `Coalgebra.counit`.
* `FreeGroup.FoxSemidirect`, `FreeGroup.FoxSemidirect.wordHom`, `FreeGroup.foxSemidirectLift`,
  `FreeGroup.foxGroupDeriv`, `FreeGroup.foxDeriv`: Fox semidirect product group and word and
  $\mathbb{Z}$-linear Fox partial derivatives.
* `FreeGroup.foxGroupDeriv_mul`, `FreeGroup.foxGroupDeriv_inv`, `FreeGroup.foxGroupDeriv_of_inv`,
  `FreeGroup.foxDeriv_mul`, `FreeGroup.foxGroupDeriv_unique`, `FreeGroup.foxDeriv_unique`:
  1-cocycle rule, inverse rule, twisted Leibniz rule, and uniqueness of Fox derivations.
* `FreeGroup.foxGroupDeriv_conj`, `FreeGroup.foxGroupDeriv_conj_inv`,
  `FreeGroup.map_foxGroupDeriv_conj_of_map_eq_one`, `FreeGroup.foxGroupDeriv_pow`,
  `FreeGroup.foxGroupDeriv_inv_pow`, `FreeGroup.foxGroupDeriv_zpow_pos`,
  `FreeGroup.foxGroupDeriv_zpow_neg`, `FreeGroup.mul_foxGroupDeriv_zpow_neg`,
  `FreeGroup.foxGroupDeriv_map_of_injective`,
  `FreeGroup.foxGroupDeriv_map_eq_zero_of_notMem_range`, `FreeGroup.foxGroupDeriv_lift`,
  `FreeGroup.foxGroupDeriv_eq_zero_of_mem_closure`, `FreeGroup.foxGroupDeriv_mul_of_mul`,
  `FreeGroup.foxGroupDeriv_mul_of_inv_mul`, `FreeGroup.foxGroupDeriv_mul_of_mul_of_inv_mul`:
  conjugation, power, functoriality, chain rule, subgroup support, and isolated-occurrence formulas.
* `FreeGroup.exists_finset_foxGroupDeriv_eq_zero`,
  `FreeGroup.sum_foxGroupDeriv_mul_sub_one_of_subset`,
  `FreeGroup.sum_foxGroupDeriv_mul_sub_one`, `FreeGroup.sum_foxDeriv_mul_sub_one`,
  `FreeGroup.sum_map_foxGroupDeriv_mul_sub_one`,
  `FreeGroup.sum_map_foxGroupDeriv_mul_sub_one_eq_zero`,
  `FreeGroup.foxGroupDeriv_commutator_finTwo_zero`,
  `FreeGroup.foxGroupDeriv_commutator_finTwo_zero_ne_zero`: finite generator support, Fox's
  fundamental identity, vanishing on relators, and rank-$2$ non-vacuity witnesses.
-/

public section

open scoped commutatorElement

namespace FreeGroup

section AugmentationBridge

variable {α : Type*}

/-- On the integral group ring $\mathbb{Z}[\mathrm{FreeGroup}\,\alpha]$,
`TauCeti.MonoidAlgebra.augmentation` coincides with the underlying ring homomorphism of the
bialgebra counit `Bialgebra.counitAlgHom`. -/
theorem augmentation_eq_counitAlgHom :
    MonoidAlgebra.augmentation ℤ (FreeGroup α) =
      (Bialgebra.counitAlgHom ℤ (MonoidAlgebra ℤ (FreeGroup α))).toRingHom := by
  refine MonoidAlgebra.ringHom_ext (fun c ↦ ?_) (fun g ↦ ?_) <;> simp

/-- Evaluating `TauCeti.MonoidAlgebra.augmentation` on
$u \in \mathbb{Z}[\mathrm{FreeGroup}\,\alpha]$ coincides with `Coalgebra.counit`. -/
theorem augmentation_apply_eq_counit (u : MonoidAlgebra ℤ (FreeGroup α)) :
    MonoidAlgebra.augmentation ℤ (FreeGroup α) u = Coalgebra.counit (R := ℤ) u :=
  RingHom.congr_fun augmentation_eq_counitAlgHom u

/-- The integral augmentation sends every free-group basis element `MonoidAlgebra.of ℤ _ g` to
$1$. -/
@[grind =]
theorem augmentation_of (g : FreeGroup α) :
    MonoidAlgebra.augmentation ℤ (FreeGroup α)
      (MonoidAlgebra.of ℤ (FreeGroup α) g) = 1 := by
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.augmentation_single]

end AugmentationBridge

section SemidirectAndDerivatives

/-- The Fox semidirect product
$\mathbb{Z}[\mathrm{FreeGroup}\,\alpha] \rtimes \mathrm{FreeGroup}\,\alpha$, encoding left
$1$-cocycles $F_\alpha \to \mathbb{Z}[F_\alpha]$ as group homomorphisms. -/
@[ext]
structure FoxSemidirect (α : Type*) where
  /-- The group-ring derivative component in $\mathbb{Z}[\mathrm{FreeGroup}\,\alpha]$. -/
  deriv : MonoidAlgebra ℤ (FreeGroup α)
  /-- The underlying group word in $\mathrm{FreeGroup}\,\alpha$. -/
  word : FreeGroup α

namespace FoxSemidirect

variable {α : Type*}

/-- Identity element $(0, 1)$ of `FreeGroup.FoxSemidirect`. -/
noncomputable instance instOne : One (FoxSemidirect α) := ⟨⟨0, 1⟩⟩

/-- Twisted semidirect multiplication $(u, g) \cdot (v, h) = (u + g \cdot v, g h)$ on
`FreeGroup.FoxSemidirect`. -/
noncomputable instance instMul : Mul (FoxSemidirect α) :=
  ⟨fun a b ↦ ⟨a.deriv + MonoidAlgebra.of ℤ (FreeGroup α) a.word * b.deriv, a.word * b.word⟩⟩

/-- Group inverse $(u, g)^{-1} = (-g^{-1} \cdot u, g^{-1})$ on `FreeGroup.FoxSemidirect`. -/
noncomputable instance instInv : Inv (FoxSemidirect α) :=
  ⟨fun a ↦ ⟨-(MonoidAlgebra.of ℤ (FreeGroup α) a.word⁻¹ * a.deriv), a.word⁻¹⟩⟩

/-- The derivative component of the identity element `1 : FoxSemidirect α` is `0`. -/
@[simp, grind =]
theorem one_deriv : (1 : FoxSemidirect α).deriv = 0 := by rfl

/-- The word component of the identity element `1 : FoxSemidirect α` is `1`. -/
@[simp, grind =]
theorem one_word : (1 : FoxSemidirect α).word = 1 := by rfl

/-- The derivative component of `a * b` in `FoxSemidirect α` is `a.deriv + a.word * b.deriv`. -/
@[simp, grind =]
theorem mul_deriv (a b : FoxSemidirect α) :
    (a * b).deriv = a.deriv + MonoidAlgebra.of ℤ (FreeGroup α) a.word * b.deriv := by rfl

/-- The word component of `a * b` in `FoxSemidirect α` is `a.word * b.word`. -/
@[simp, grind =]
theorem mul_word (a b : FoxSemidirect α) : (a * b).word = a.word * b.word := by rfl

/-- The derivative component of `a⁻¹` in `FoxSemidirect α` is `-a.word⁻¹ * a.deriv`. -/
@[simp, grind =]
theorem inv_deriv (a : FoxSemidirect α) :
    a⁻¹.deriv = -(MonoidAlgebra.of ℤ (FreeGroup α) a.word⁻¹ * a.deriv) := by rfl

/-- The word component of `a⁻¹` in `FoxSemidirect α` is `a.word⁻¹`. -/
@[simp, grind =]
theorem inv_word (a : FoxSemidirect α) : a⁻¹.word = a.word⁻¹ := by rfl

/-- Group structure on `FreeGroup.FoxSemidirect` under the left-action semidirect product law. -/
noncomputable instance instGroup : Group (FoxSemidirect α) where
  mul_assoc a b c := by ext <;> simp [mul_add, add_assoc, mul_assoc]
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by ext <;> simp

/-- Second-coordinate projection homomorphism
$\mathbb{Z}[F_\alpha] \rtimes F_\alpha \to F_\alpha$. -/
def wordHom : FoxSemidirect α →* FreeGroup α where
  toFun := word
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `FreeGroup.FoxSemidirect.wordHom`. -/
theorem wordHom_def :
    (wordHom : FoxSemidirect α →* FreeGroup α) =
      { toFun := word, map_one' := rfl, map_mul' := fun _ _ ↦ rfl } := by
  rw [wordHom]

/-- Applying `FreeGroup.FoxSemidirect.wordHom` projects onto the `.word` field. -/
@[simp, grind =]
theorem wordHom_apply (a : FoxSemidirect α) : wordHom a = a.word := by
  rw [wordHom]; rfl

end FoxSemidirect

variable {α : Type*}

/-- Universal homomorphism $\Phi_i : \mathrm{FreeGroup}\,\alpha \to \mathrm{FoxSemidirect}\,\alpha$
sending each generator $x_j$ to $(\delta_{j,i}, x_j)$. -/
noncomputable def foxSemidirectLift (i : α) : FreeGroup α →* FoxSemidirect α :=
  FreeGroup.lift fun j ↦ ⟨by classical exact if j = i then 1 else 0, FreeGroup.of j⟩

/-- Definitional unfolding of `FreeGroup.foxSemidirectLift`. -/
theorem foxSemidirectLift_def (i : α) :
    foxSemidirectLift i =
      FreeGroup.lift fun j ↦ ⟨by classical exact if j = i then 1 else 0, FreeGroup.of j⟩ := by
  rw [foxSemidirectLift]

/-- The word component of `FreeGroup.foxSemidirectLift` at $(i, w)$ recovers $w$. -/
@[simp, grind =]
theorem foxSemidirectLift_word (i : α) (w : FreeGroup α) :
    (foxSemidirectLift i w).word = w :=
  DFunLike.congr_fun
    (FreeGroup.ext_hom (FoxSemidirect.wordHom.comp (foxSemidirectLift i))
      (MonoidHom.id (FreeGroup α)) fun _ ↦ by
        simp [FoxSemidirect.wordHom_apply, foxSemidirectLift]) w

/-- Group-word Fox partial derivative $\frac{\partial w}{\partial x_i} \in
\mathbb{Z}[\mathrm{FreeGroup}\,\alpha]$. -/
noncomputable def foxGroupDeriv (i : α) (w : FreeGroup α) : MonoidAlgebra ℤ (FreeGroup α) :=
  (foxSemidirectLift i w).deriv

/-- Definitional unfolding of `FreeGroup.foxGroupDeriv`. -/
theorem foxGroupDeriv_def (i : α) (w : FreeGroup α) :
    foxGroupDeriv i w = (foxSemidirectLift i w).deriv := by
  rw [foxGroupDeriv]

/-- $\mathbb{Z}$-linear Fox partial derivative
$\frac{\partial}{\partial x_i} : \mathbb{Z}[\mathrm{FreeGroup}\,\alpha] \to_{\mathbb{Z}}
\mathbb{Z}[\mathrm{FreeGroup}\,\alpha]$. -/
noncomputable def foxDeriv (i : α) :
    MonoidAlgebra ℤ (FreeGroup α) →ₗ[ℤ] MonoidAlgebra ℤ (FreeGroup α) :=
  AddMonoidHom.toIntLinearMap
    (MonoidAlgebra.liftNC (Int.castAddHom (MonoidAlgebra ℤ (FreeGroup α))) (foxGroupDeriv i))

/-- Definitional unfolding of `FreeGroup.foxDeriv`. -/
theorem foxDeriv_def (i : α) :
    foxDeriv i =
      AddMonoidHom.toIntLinearMap
        (MonoidAlgebra.liftNC (Int.castAddHom (MonoidAlgebra ℤ (FreeGroup α)))
          (foxGroupDeriv i)) := by
  rw [foxDeriv]

/-- Evaluation of `FreeGroup.foxDeriv` on a single monomial `MonoidAlgebra.single w c`. -/
@[simp, grind =]
theorem foxDeriv_single (i : α) (w : FreeGroup α) (c : ℤ) :
    foxDeriv i (MonoidAlgebra.single w c) = c • foxGroupDeriv i w := by
  simp [foxDeriv]

/-- Evaluating `FreeGroup.foxDeriv` on a group basis element `MonoidAlgebra.of ℤ _ w` recovers
`FreeGroup.foxGroupDeriv i w`. -/
@[grind =]
theorem foxDeriv_of (i : α) (w : FreeGroup α) :
    foxDeriv i (MonoidAlgebra.of ℤ (FreeGroup α) w) = foxGroupDeriv i w := by
  rw [MonoidAlgebra.of_apply, foxDeriv_single, one_smul]

/-- The group-word Fox partial derivative of `1` vanishes. -/
@[simp, grind =]
theorem foxGroupDeriv_one (i : α) : foxGroupDeriv i 1 = 0 := by
  simp [foxGroupDeriv]

/-- Kronecker-delta formula for `FreeGroup.foxGroupDeriv` on generators when `[DecidableEq α]` is
available. -/
theorem foxGroupDeriv_of [DecidableEq α] (i j : α) :
    foxGroupDeriv i (FreeGroup.of j) = if j = i then 1 else 0 := by
  simp only [foxGroupDeriv, foxSemidirectLift, FreeGroup.lift_apply_of]
  split_ifs <;> rfl

/-- The group-word Fox partial derivative of generator `FreeGroup.of i` with respect to itself
is `1`. -/
@[simp, grind =]
theorem foxGroupDeriv_of_self (i : α) : foxGroupDeriv i (FreeGroup.of i) = 1 := by
  classical
  simp [foxGroupDeriv_of]

/-- The group-word Fox partial derivative of generator `FreeGroup.of j` with respect to a distinct
generator `i` vanishes. -/
@[simp, grind =]
theorem foxGroupDeriv_of_ne {i j : α} (h : j ≠ i) : foxGroupDeriv i (FreeGroup.of j) = 0 := by
  classical
  simp [foxGroupDeriv_of, h]

/-- Group-word $1$-cocycle rule
$\frac{\partial(h k)}{\partial x_i} = \frac{\partial h}{\partial x_i} +
h \frac{\partial k}{\partial x_i}$. -/
@[simp, grind =]
theorem foxGroupDeriv_mul (i : α) (h k : FreeGroup α) :
    foxGroupDeriv i (h * k) =
      foxGroupDeriv i h + MonoidAlgebra.of ℤ (FreeGroup α) h * foxGroupDeriv i k := by
  simp [foxGroupDeriv, foxSemidirectLift_word]

/-- Group-word inverse rule
$\frac{\partial(r^{-1})}{\partial x_i} = -r^{-1} \frac{\partial r}{\partial x_i}$. -/
@[simp, grind =]
theorem foxGroupDeriv_inv (i : α) (r : FreeGroup α) :
    foxGroupDeriv i r⁻¹ = -MonoidAlgebra.of ℤ (FreeGroup α) r⁻¹ * foxGroupDeriv i r := by
  simp [foxGroupDeriv, foxSemidirectLift_word, neg_mul]

/-- Inverse-generator rule $\frac{\partial(x_j^{-1})}{\partial x_i} = -\delta_{j,i}\,x_j^{-1}$
when `[DecidableEq α]` is available. -/
theorem foxGroupDeriv_of_inv [DecidableEq α] (i j : α) :
    foxGroupDeriv i (FreeGroup.of j)⁻¹ =
      if j = i then -MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j)⁻¹ else 0 := by
  rw [foxGroupDeriv_inv, foxGroupDeriv_of]
  split_ifs <;> simp

/-- The group-word Fox partial derivative of `(FreeGroup.of i)⁻¹` with respect to `i` is
`-(FreeGroup.of i)⁻¹`. -/
theorem foxGroupDeriv_of_inv_self (i : α) :
    foxGroupDeriv i (FreeGroup.of i)⁻¹ =
      -MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of i)⁻¹ := by
  simp

/-- The group-word Fox partial derivative of `(FreeGroup.of j)⁻¹` with respect to a distinct
generator `i` vanishes. -/
theorem foxGroupDeriv_of_inv_ne {i j : α} (h : j ≠ i) :
    foxGroupDeriv i (FreeGroup.of j)⁻¹ = 0 := by
  simp [h]

/-- The linear Fox partial derivative vanishes on `1 : MonoidAlgebra ℤ (FreeGroup α)`. -/
@[simp, grind =]
theorem foxDeriv_one (i : α) : foxDeriv i 1 = 0 := by
  rw [← _root_.map_one (MonoidAlgebra.of ℤ (FreeGroup α)), foxDeriv_of, foxGroupDeriv_one]

/-- Kronecker-delta formula for `FreeGroup.foxDeriv` on embedded generators when `[DecidableEq α]`
is available. -/
theorem foxDeriv_of_generator [DecidableEq α] (i j : α) :
    foxDeriv i (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j)) = if j = i then 1 else 0 := by
  rw [foxDeriv_of, foxGroupDeriv_of]

/-- The linear Fox partial derivative of embedded generator `FreeGroup.of i` with respect to `i`
is `1`. -/
theorem foxDeriv_of_self (i : α) :
    foxDeriv i (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of i)) = 1 := by
  simp

/-- The linear Fox partial derivative of embedded generator `FreeGroup.of j` with respect to a
distinct generator `i` vanishes. -/
theorem foxDeriv_of_ne {i j : α} (h : j ≠ i) :
    foxDeriv i (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j)) = 0 := by
  simp [h]

/-- Group-word $1$-cocycle rule for `FreeGroup.foxDeriv` on embedded products `h * k`. -/
theorem foxDeriv_of_mul (i : α) (h k : FreeGroup α) :
    foxDeriv i (MonoidAlgebra.of ℤ (FreeGroup α) (h * k)) =
      foxDeriv i (MonoidAlgebra.of ℤ (FreeGroup α) h) +
        MonoidAlgebra.of ℤ (FreeGroup α) h * foxDeriv i (MonoidAlgebra.of ℤ (FreeGroup α) k) := by
  simp

/-- Group-word inverse rule for `FreeGroup.foxDeriv` on embedded inverses `r⁻¹`. -/
theorem foxDeriv_of_inv (i : α) (r : FreeGroup α) :
    foxDeriv i (MonoidAlgebra.of ℤ (FreeGroup α) r⁻¹) =
      -MonoidAlgebra.of ℤ (FreeGroup α) r⁻¹ * foxDeriv i (MonoidAlgebra.of ℤ (FreeGroup α) r) := by
  simp

/-- Right-multiplication formula for `FreeGroup.foxDeriv` by a group basis element. -/
theorem foxDeriv_mul_of (i : α) (u : MonoidAlgebra ℤ (FreeGroup α)) (k : FreeGroup α) :
    foxDeriv i (u * MonoidAlgebra.of ℤ (FreeGroup α) k) =
      foxDeriv i u + u * foxGroupDeriv i k := by
  induction u using MonoidAlgebra.induction_on with
  | of h => rw [← _root_.map_mul, foxDeriv_of_mul, foxDeriv_of, foxDeriv_of]
  | add u₁ u₂ hu₁ hu₂ =>
    rw [add_mul, _root_.map_add, _root_.map_add, hu₁, hu₂, add_mul]; abel
  | smul c u hu =>
    rw [smul_mul_assoc, _root_.map_smul, _root_.map_smul, hu, smul_add, smul_mul_assoc]

/-- **Twisted Leibniz Rule**: for all $u, v \in \mathbb{Z}[\mathrm{FreeGroup}\,\alpha]$,
$\frac{\partial(u v)}{\partial x_i} = \varepsilon(v) \frac{\partial u}{\partial x_i} +
u \frac{\partial v}{\partial x_i}$. -/
theorem foxDeriv_mul (i : α) (u v : MonoidAlgebra ℤ (FreeGroup α)) :
    foxDeriv i (u * v) =
      MonoidAlgebra.augmentation ℤ (FreeGroup α) v • foxDeriv i u + u * foxDeriv i v := by
  induction v using MonoidAlgebra.induction_on with
  | of k => rw [augmentation_of, one_smul, foxDeriv_of, foxDeriv_mul_of]
  | add v₁ v₂ hv₁ hv₂ =>
    rw [mul_add, _root_.map_add, _root_.map_add, _root_.map_add, hv₁, hv₂, add_smul, mul_add]
    abel
  | smul c v hv =>
    have haug : MonoidAlgebra.augmentation ℤ (FreeGroup α) (c • v) =
        c * MonoidAlgebra.augmentation ℤ (FreeGroup α) v := by
      simp [zsmul_eq_mul]
    rw [mul_smul_comm, _root_.map_smul, hv, haug, _root_.map_smul, mul_smul, smul_add,
      mul_smul_comm]

/-- **Uniqueness of Word Fox Derivations**: any map $d : F_\alpha \to \mathbb{Z}[F_\alpha]$
taking Kronecker-delta values on free generators and satisfying the left $1$-cocycle rule coincides
with `FreeGroup.foxGroupDeriv i`. -/
theorem foxGroupDeriv_unique (i : α) (d : FreeGroup α → MonoidAlgebra ℤ (FreeGroup α))
    (hof_self : d (FreeGroup.of i) = 1)
    (hof_ne : ∀ j : α, j ≠ i → d (FreeGroup.of j) = 0)
    (hmul : ∀ h k : FreeGroup α,
      d (h * k) = d h + MonoidAlgebra.of ℤ (FreeGroup α) h * d k) :
    d = foxGroupDeriv i := by
  have h1 : d 1 = 0 := by
    have h11 := hmul 1 1
    rw [mul_one, _root_.map_one, one_mul] at h11
    exact left_eq_add.mp h11
  funext w
  induction w using FreeGroup.induction_on with
  | one => rw [h1, foxGroupDeriv_one]
  | of j =>
    classical
    by_cases hji : j = i
    · subst hji; rw [hof_self, foxGroupDeriv_of_self]
    · rw [hof_ne j hji, foxGroupDeriv_of_ne hji]
  | inv_of j ih =>
    have hc := hmul (FreeGroup.of j)⁻¹ (FreeGroup.of j)
    rw [inv_mul_cancel, h1] at hc
    rw [eq_neg_iff_add_eq_zero.mpr hc.symm, ← neg_mul, ih, foxGroupDeriv_inv]
  | mul h k ihh ihk => rw [hmul, ihh, ihk, foxGroupDeriv_mul]

/-- **Uniqueness of Linear Fox Derivations**: any $\mathbb{Z}$-linear endomorphism of
$\mathbb{Z}[\mathrm{FreeGroup}\,\alpha]$ taking Kronecker-delta values on free generators and
satisfying the word $1$-cocycle rule coincides with `FreeGroup.foxDeriv i`. -/
theorem foxDeriv_unique (i : α)
    (D : MonoidAlgebra ℤ (FreeGroup α) →ₗ[ℤ] MonoidAlgebra ℤ (FreeGroup α))
    (hof_self : D (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of i)) = 1)
    (hof_ne : ∀ j : α, j ≠ i → D (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j)) = 0)
    (hmul : ∀ h k : FreeGroup α,
      D (MonoidAlgebra.of ℤ (FreeGroup α) (h * k)) =
        D (MonoidAlgebra.of ℤ (FreeGroup α) h) +
          MonoidAlgebra.of ℤ (FreeGroup α) h * D (MonoidAlgebra.of ℤ (FreeGroup α) k)) :
    D = foxDeriv i := by
  have hd := foxGroupDeriv_unique i (fun w ↦ D (MonoidAlgebra.of ℤ (FreeGroup α) w))
    hof_self hof_ne hmul
  refine LinearMap.ext fun u ↦ ?_
  induction u using MonoidAlgebra.induction_on with
  | of w => exact (congr_fun hd w).trans (foxDeriv_of i w).symm
  | add u₁ u₂ hu₁ hu₂ => rw [_root_.map_add, _root_.map_add, hu₁, hu₂]
  | smul c u hu => rw [_root_.map_smul, _root_.map_smul, hu]

end SemidirectAndDerivatives

section ConjugationPowerAndFunctoriality

variable {α β R : Type*} [Ring R]

/-- Conjugation formula
$\frac{\partial(w r w^{-1})}{\partial x_i} = (1 - w r w^{-1})\frac{\partial w}{\partial x_i} +
w \frac{\partial r}{\partial x_i}$. -/
theorem foxGroupDeriv_conj (i : α) (w r : FreeGroup α) :
    foxGroupDeriv i (w * r * w⁻¹) =
      (1 - MonoidAlgebra.of ℤ (FreeGroup α) (w * r * w⁻¹)) * foxGroupDeriv i w +
        MonoidAlgebra.of ℤ (FreeGroup α) w * foxGroupDeriv i r := by
  rw [foxGroupDeriv_mul, foxGroupDeriv_mul, foxGroupDeriv_inv]
  simp only [_root_.map_mul, sub_mul, one_mul, neg_mul, mul_neg, ← mul_assoc]
  abel

/-- Inverse-relator conjugation formula
$\frac{\partial(w r^{-1} w^{-1})}{\partial x_i} =
(1 - w r^{-1} w^{-1})\frac{\partial w}{\partial x_i} - w r^{-1}\frac{\partial r}{\partial x_i}$. -/
theorem foxGroupDeriv_conj_inv (i : α) (w r : FreeGroup α) :
    foxGroupDeriv i (w * r⁻¹ * w⁻¹) =
      (1 - MonoidAlgebra.of ℤ (FreeGroup α) (w * r⁻¹ * w⁻¹)) * foxGroupDeriv i w -
        MonoidAlgebra.of ℤ (FreeGroup α) (w * r⁻¹) * foxGroupDeriv i r := by
  rw [foxGroupDeriv_conj, foxGroupDeriv_inv]
  simp only [_root_.map_mul, neg_mul, mul_neg, ← mul_assoc, sub_eq_add_neg]

/-- Under a ring homomorphism $\rho : \mathbb{Z}[F_\alpha] \to R$ killing a relator $r$
($\rho(r) = 1$), $\rho(\frac{\partial(w r w^{-1})}{\partial x_i}) =
\rho(w)\,\rho(\frac{\partial r}{\partial x_i})$. -/
theorem map_foxGroupDeriv_conj_of_map_eq_one (ρ : MonoidAlgebra ℤ (FreeGroup α) →+* R) (i : α)
    (w r : FreeGroup α) (hr : ρ (MonoidAlgebra.of ℤ _ r) = 1) :
    ρ (foxGroupDeriv i (w * r * w⁻¹)) =
      ρ (MonoidAlgebra.of ℤ _ w) * ρ (foxGroupDeriv i r) := by
  have hwrw : ρ (MonoidAlgebra.of ℤ _ (w * r * w⁻¹)) = 1 := by
    rw [_root_.map_mul, _root_.map_mul, _root_.map_mul, _root_.map_mul, hr, mul_one,
      ← _root_.map_mul, ← _root_.map_mul, mul_inv_cancel, _root_.map_one, _root_.map_one]
  rw [foxGroupDeriv_conj, _root_.map_add, _root_.map_mul, _root_.map_sub, _root_.map_one, hwrw,
    sub_self, zero_mul, zero_add, _root_.map_mul]

/-- Under a ring homomorphism $\rho : \mathbb{Z}[F_\alpha] \to R$ with $\rho(r) = 1$,
$\rho(\frac{\partial(w r^{-1} w^{-1})}{\partial x_i}) =
-\rho(w)\,\rho(\frac{\partial r}{\partial x_i})$. -/
theorem map_foxGroupDeriv_conj_inv_of_map_eq_one (ρ : MonoidAlgebra ℤ (FreeGroup α) →+* R) (i : α)
    (w r : FreeGroup α) (hr : ρ (MonoidAlgebra.of ℤ _ r) = 1) :
    ρ (foxGroupDeriv i (w * r⁻¹ * w⁻¹)) =
      -(ρ (MonoidAlgebra.of ℤ _ w) * ρ (foxGroupDeriv i r)) := by
  have hrinv : ρ (MonoidAlgebra.of ℤ _ r⁻¹) = 1 := by
    have hmul : ρ (MonoidAlgebra.of ℤ _ r⁻¹) * ρ (MonoidAlgebra.of ℤ _ r) = 1 := by
      rw [← _root_.map_mul, ← _root_.map_mul, inv_mul_cancel, _root_.map_one, _root_.map_one]
    rwa [hr, mul_one] at hmul
  rw [map_foxGroupDeriv_conj_of_map_eq_one ρ i w r⁻¹ hrinv, foxGroupDeriv_inv, _root_.map_mul,
    _root_.map_neg, hrinv, neg_one_mul, mul_neg]

/-- Product-of-relators rule: if $\rho(r_1) = 1$, then
$\rho(\frac{\partial(r_1 r_2)}{\partial x_i}) =
\rho(\frac{\partial r_1}{\partial x_i}) + \rho(\frac{\partial r_2}{\partial x_i})$. -/
theorem map_foxGroupDeriv_mul_of_map_left_eq_one (ρ : MonoidAlgebra ℤ (FreeGroup α) →+* R) (i : α)
    (r₁ r₂ : FreeGroup α) (hr₁ : ρ (MonoidAlgebra.of ℤ _ r₁) = 1) :
    ρ (foxGroupDeriv i (r₁ * r₂)) = ρ (foxGroupDeriv i r₁) + ρ (foxGroupDeriv i r₂) := by
  rw [foxGroupDeriv_mul, _root_.map_add, _root_.map_mul, hr₁, one_mul]

/-- Natural-power formula
$\frac{\partial(w^n)}{\partial x_i} = (\sum_{k=0}^{n-1} w^k)\frac{\partial w}{\partial x_i}$. -/
theorem foxGroupDeriv_pow (i : α) (w : FreeGroup α) (n : ℕ) :
    foxGroupDeriv i (w ^ n) =
      (∑ k ∈ Finset.range n, MonoidAlgebra.of ℤ (FreeGroup α) (w ^ k)) * foxGroupDeriv i w := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, foxGroupDeriv_mul, ih, Finset.sum_range_succ, add_mul]

/-- Inverse natural-power formula
$\frac{\partial((w^{-1})^n)}{\partial x_i} =
-(\sum_{k=0}^{n-1} w^{-(k+1)})\frac{\partial w}{\partial x_i}$. -/
theorem foxGroupDeriv_inv_pow (i : α) (w : FreeGroup α) (n : ℕ) :
    foxGroupDeriv i ((w⁻¹) ^ n) =
      -(∑ k ∈ Finset.range n, MonoidAlgebra.of ℤ (FreeGroup α) ((w⁻¹) ^ (k + 1))) *
        foxGroupDeriv i w := by
  rw [foxGroupDeriv_pow, foxGroupDeriv_inv]
  simp only [pow_succ, _root_.map_mul, Finset.sum_mul, neg_mul, mul_neg, ← mul_assoc]

/-- Nonnegative integer power formula for `FreeGroup.foxGroupDeriv`. -/
theorem foxGroupDeriv_zpow_pos (i : α) (w : FreeGroup α) (n : ℕ) :
    foxGroupDeriv i (w ^ (n : ℤ)) =
      (∑ k ∈ Finset.range n, MonoidAlgebra.of ℤ (FreeGroup α) (w ^ k)) * foxGroupDeriv i w := by
  rw [zpow_natCast, foxGroupDeriv_pow]

/-- Nonpositive integer power formula for `FreeGroup.foxGroupDeriv`. -/
theorem foxGroupDeriv_zpow_neg (i : α) (w : FreeGroup α) (n : ℕ) :
    foxGroupDeriv i (w ^ (-(n : ℤ))) =
      -(∑ k ∈ Finset.range n, MonoidAlgebra.of ℤ (FreeGroup α) ((w⁻¹) ^ (k + 1))) *
        foxGroupDeriv i w := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, foxGroupDeriv_inv_pow]

/-- Integer-power inversion identity
$w^z \frac{\partial(w^{-z})}{\partial x_i} = -\frac{\partial(w^z)}{\partial x_i}$. -/
theorem mul_foxGroupDeriv_zpow_neg (i : α) (w : FreeGroup α) (z : ℤ) :
    MonoidAlgebra.of ℤ (FreeGroup α) (w ^ z) * foxGroupDeriv i (w ^ (-z)) =
      -foxGroupDeriv i (w ^ z) := by
  rw [zpow_neg, foxGroupDeriv_inv, neg_mul, mul_neg, ← mul_assoc, ← _root_.map_mul, mul_inv_cancel,
    _root_.map_one, one_mul]

/-- Functoriality of `FreeGroup.foxGroupDeriv` along an injective generator map
$f : \alpha \to \beta$. -/
theorem foxGroupDeriv_map_of_injective {f : α → β} (hf : Function.Injective f) (i : α)
    (w : FreeGroup α) :
    foxGroupDeriv (f i) (FreeGroup.map f w) =
      MonoidAlgebra.mapDomainRingHom ℤ (FreeGroup.map f) (foxGroupDeriv i w) := by
  classical
  induction w using FreeGroup.induction_on with
  | one => simp
  | of j =>
    rw [FreeGroup.map.of, foxGroupDeriv_of, foxGroupDeriv_of, hf.eq_iff]
    split_ifs <;> simp
  | inv_of j ih =>
    rw [_root_.map_inv, foxGroupDeriv_inv, ih, foxGroupDeriv_inv, _root_.map_mul, _root_.map_neg]
    congr 2
    simp [MonoidAlgebra.of_apply]
  | mul h k ihh ihk =>
    rw [_root_.map_mul, foxGroupDeriv_mul, ihh, ihk, foxGroupDeriv_mul, _root_.map_add,
      _root_.map_mul]
    congr 2
    simp [MonoidAlgebra.of_apply]

/-- For $y \notin \mathrm{Set.range}\,f$, `FreeGroup.foxGroupDeriv y` vanishes on
`FreeGroup.map f w`. -/
theorem foxGroupDeriv_map_eq_zero_of_notMem_range {f : α → β} {y : β} (hy : y ∉ Set.range f)
    (w : FreeGroup α) : foxGroupDeriv y (FreeGroup.map f w) = 0 := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of j => simp [foxGroupDeriv_of_ne fun h : f j = y ↦ hy ⟨j, h⟩]
  | inv_of j ih => rw [_root_.map_inv, foxGroupDeriv_inv, ih, mul_zero]
  | mul h k ihh ihk => rw [_root_.map_mul, foxGroupDeriv_mul, ihh, ihk, mul_zero, add_zero]

/-- Functoriality of `FreeGroup.foxGroupDeriv` along `Fin.castSucc : Fin m → Fin (m + 1)`. -/
@[simp, grind =]
theorem foxGroupDeriv_castSucc_self {m : ℕ} (j : Fin m) (w : FreeGroup (Fin m)) :
    foxGroupDeriv (Fin.castSucc j) (FreeGroup.map Fin.castSucc w) =
      MonoidAlgebra.mapDomainRingHom ℤ (FreeGroup.map Fin.castSucc) (foxGroupDeriv j w) :=
  foxGroupDeriv_map_of_injective (Fin.castSucc_injective m) j w

/-- The Fox partial derivative with respect to the last generator `Fin.last m` vanishes on words
embedded along `Fin.castSucc : Fin m → Fin (m + 1)`. -/
@[simp, grind =]
theorem foxGroupDeriv_castSucc_last {m : ℕ} (w : FreeGroup (Fin m)) :
    foxGroupDeriv (Fin.last m) (FreeGroup.map Fin.castSucc w) = 0 :=
  foxGroupDeriv_map_eq_zero_of_notMem_range
    (by rintro ⟨j, hj⟩; exact Fin.ne_of_lt (Fin.castSucc_lt_last j) hj) w

/-- If $w$ belongs to the subgroup generated by `FreeGroup.of '' S` and $i \notin S$, then
`FreeGroup.foxGroupDeriv i w = 0`. -/
theorem foxGroupDeriv_eq_zero_of_mem_closure {S : Set α} {i : α} (hi : i ∉ S) {w : FreeGroup α}
    (hw : w ∈ Subgroup.closure (FreeGroup.of '' S)) : foxGroupDeriv i w = 0 := by
  induction hw using Subgroup.closure_induction with
  | mem u hu =>
    rcases hu with ⟨j, hj, rfl⟩
    exact foxGroupDeriv_of_ne fun h ↦ hi (h ▸ hj)
  | one => exact foxGroupDeriv_one i
  | mul u v _ _ ihu ihv => rw [foxGroupDeriv_mul, ihu, ihv, mul_zero, add_zero]
  | inv u _ ihu => rw [foxGroupDeriv_inv, ihu, mul_zero]

/-- Isolated positive generator occurrence: if $\frac{\partial a}{\partial x_i} =
\frac{\partial b}{\partial x_i} = 0$, then $\frac{\partial(a x_i b)}{\partial x_i} = a$. -/
theorem foxGroupDeriv_mul_of_mul (i : α) {a b : FreeGroup α}
    (ha : foxGroupDeriv i a = 0) (hb : foxGroupDeriv i b = 0) :
    foxGroupDeriv i (a * FreeGroup.of i * b) = MonoidAlgebra.of ℤ (FreeGroup α) a := by
  simp [ha, hb]

/-- Isolated inverse generator occurrence: if $\frac{\partial a}{\partial x_i} =
\frac{\partial b}{\partial x_i} = 0$, then
$\frac{\partial(a x_i^{-1} b)}{\partial x_i} = -a x_i^{-1}$. -/
theorem foxGroupDeriv_mul_of_inv_mul (i : α) {a b : FreeGroup α}
    (ha : foxGroupDeriv i a = 0) (hb : foxGroupDeriv i b = 0) :
    foxGroupDeriv i (a * (FreeGroup.of i)⁻¹ * b) =
      -MonoidAlgebra.of ℤ (FreeGroup α) (a * (FreeGroup.of i)⁻¹) := by
  simp [ha, hb]

/-- Paired occurrence formula: if
$\frac{\partial a}{\partial x_i} = \frac{\partial b}{\partial x_i} =
\frac{\partial c}{\partial x_i} = 0$, then
$\frac{\partial(a x_i b x_i^{-1} c)}{\partial x_i} = a - a x_i b x_i^{-1}$. -/
theorem foxGroupDeriv_mul_of_mul_of_inv_mul (i : α) {a b c : FreeGroup α}
    (ha : foxGroupDeriv i a = 0) (hb : foxGroupDeriv i b = 0) (hc : foxGroupDeriv i c = 0) :
    foxGroupDeriv i (a * FreeGroup.of i * b * (FreeGroup.of i)⁻¹ * c) =
      MonoidAlgebra.of ℤ (FreeGroup α) a -
        MonoidAlgebra.of ℤ (FreeGroup α) (a * FreeGroup.of i * b * (FreeGroup.of i)⁻¹) := by
  rw [foxGroupDeriv_mul, hc, mul_zero, add_zero, foxGroupDeriv_mul,
    foxGroupDeriv_mul_of_mul i ha hb, foxGroupDeriv_of_inv_self, mul_neg, ← _root_.map_mul,
    sub_eq_add_neg]

/-- For every word $w \in \mathrm{FreeGroup}\,\alpha$, `FreeGroup.foxGroupDeriv j w` vanishes
outside a finite subset of $\alpha$. -/
theorem exists_finset_foxGroupDeriv_eq_zero (w : FreeGroup α) :
    ∃ S : Finset α, ∀ j ∉ S, foxGroupDeriv j w = 0 := by
  classical
  induction w using FreeGroup.induction_on with
  | one => exact ⟨∅, fun j _ ↦ foxGroupDeriv_one j⟩
  | of i => exact ⟨{i}, fun j hj ↦ foxGroupDeriv_of_ne (Finset.notMem_singleton.mp hj).symm⟩
  | inv_of i ih =>
    rcases ih with ⟨S, hS⟩
    exact ⟨S, fun j hj ↦ by rw [foxGroupDeriv_inv, hS j hj, mul_zero]⟩
  | mul u v ihu ihv =>
    rcases ihu with ⟨Su, hSu⟩
    rcases ihv with ⟨Sv, hSv⟩
    refine ⟨Su ∪ Sv, fun j hj ↦ ?_⟩
    rw [Finset.mem_union, not_or] at hj
    rw [foxGroupDeriv_mul, hSu j hj.1, hSv j hj.2, mul_zero, add_zero]

/-- **Fox's Fundamental Identity (Finite-Support Form)**: if $\frac{\partial r}{\partial x_j} = 0$
for all $j \notin S$, then $\sum_{j \in S} \frac{\partial r}{\partial x_j}(x_j - 1) = r - 1$. -/
theorem sum_foxGroupDeriv_mul_sub_one_of_subset (r : FreeGroup α) (S : Finset α)
    (hS : ∀ j ∉ S, foxGroupDeriv j r = 0) :
    (∑ j ∈ S, foxGroupDeriv j r * (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j) - 1)) =
      MonoidAlgebra.of ℤ (FreeGroup α) r - 1 := by
  classical
  revert S hS
  induction r using FreeGroup.induction_on with
  | one =>
    intro S _
    rw [_root_.map_one, sub_self]
    simp
  | of i =>
    intro S hS
    by_cases hi : i ∈ S
    · rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [foxGroupDeriv_of_ne hji.symm, zero_mul])
        (fun hi' ↦ (hi' hi).elim), foxGroupDeriv_of_self, one_mul]
    · exact absurd (hS i hi) (by rw [foxGroupDeriv_of_self]; exact one_ne_zero)
  | inv_of i ih =>
    intro S hS
    by_cases hi : i ∈ S
    · simp_rw [foxGroupDeriv_inv, mul_assoc, ← Finset.mul_sum]
      rw [ih S fun j hj ↦ foxGroupDeriv_of_ne (ne_of_mem_of_not_mem hi hj),
        mul_sub, neg_mul, ← _root_.map_mul, inv_mul_cancel, _root_.map_one, mul_one]
      abel
    · have h := hS i hi
      rw [foxGroupDeriv_of_inv_self, neg_eq_zero, MonoidAlgebra.of_apply] at h
      exact absurd (MonoidAlgebra.single_eq_zero.mp h) one_ne_zero
  | mul u v ihu ihv =>
    intro S hS
    obtain ⟨Su, hSu⟩ := exists_finset_foxGroupDeriv_eq_zero u
    obtain ⟨Sv, hSv⟩ := exists_finset_foxGroupDeriv_eq_zero v
    let T := S ∪ Su ∪ Sv
    have hST : S ⊆ T := Finset.subset_union_left.trans Finset.subset_union_left
    have hSuT : Su ⊆ T := Finset.subset_union_right.trans Finset.subset_union_left
    have hSvT : Sv ⊆ T := Finset.subset_union_right
    rw [Finset.sum_subset hST fun j _ hjS ↦ by rw [hS j hjS, zero_mul]]
    simp_rw [foxGroupDeriv_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [ihu T fun j hj ↦ hSu j fun h ↦ hj (hSuT h),
      ihv T fun j hj ↦ hSv j fun h ↦ hj (hSvT h), mul_sub, ← _root_.map_mul, mul_one]
    abel

end ConjugationPowerAndFunctoriality

section FiniteAlphabetAndFundamentalIdentity

variable {α R : Type*} [Fintype α] [Ring R]

/-- **Fox Derivative Chain Rule**: for a finite generator alphabet $\alpha$ and substitution
homomorphism `FreeGroup.lift w`,
$\frac{\partial(\mathrm{lift}\,w\,u)}{\partial y_j} =
\sum_{k \in \alpha} (\mathrm{lift}\,w)_*(\frac{\partial u}{\partial x_k})
\frac{\partial(w_k)}{\partial y_j}$. -/
theorem foxGroupDeriv_lift {β : Type*} (w : α → FreeGroup β) (u : FreeGroup α) (j : β) :
    foxGroupDeriv j (FreeGroup.lift w u) =
      ∑ k : α, MonoidAlgebra.mapDomainRingHom ℤ (FreeGroup.lift w) (foxGroupDeriv k u) *
        foxGroupDeriv j (w k) := by
  classical
  induction u using FreeGroup.induction_on with
  | one => simp
  | of i => simp [foxGroupDeriv_of, ite_mul]
  | inv_of i ih =>
    rw [_root_.map_inv, foxGroupDeriv_inv, ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [foxGroupDeriv_inv, _root_.map_mul, _root_.map_neg, mul_assoc]
    congr 1
    simp [MonoidAlgebra.mapDomainRingHom, MonoidAlgebra.of_apply]
  | mul h₁ h₂ ih₁ ih₂ =>
    rw [_root_.map_mul, foxGroupDeriv_mul, ih₁, ih₂, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [foxGroupDeriv_mul, _root_.map_add, _root_.map_mul, add_mul, mul_assoc]
    congr 2
    simp [MonoidAlgebra.mapDomainRingHom, MonoidAlgebra.of_apply]

/-- **Fox's Fundamental Identity (Word Form)**: for `[Fintype α]` and
$r \in \mathrm{FreeGroup}\,\alpha$,
$\sum_{j \in \alpha} \frac{\partial r}{\partial x_j}(x_j - 1) = r - 1$. -/
theorem sum_foxGroupDeriv_mul_sub_one (r : FreeGroup α) :
    (∑ j : α, foxGroupDeriv j r * (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j) - 1)) =
      MonoidAlgebra.of ℤ (FreeGroup α) r - 1 :=
  sum_foxGroupDeriv_mul_sub_one_of_subset r Finset.univ fun _ hj ↦ (hj (Finset.mem_univ _)).elim

/-- **Fox's Fundamental Identity (Group-Ring Form)**: for `[Fintype α]` and
$u \in \mathbb{Z}[\mathrm{FreeGroup}\,\alpha]$,
$\sum_{j \in \alpha} \frac{\partial u}{\partial x_j}(x_j - 1) = u - \varepsilon(u)\cdot 1$. -/
theorem sum_foxDeriv_mul_sub_one (u : MonoidAlgebra ℤ (FreeGroup α)) :
    (∑ j : α, foxDeriv j u * (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j) - 1)) =
      u - MonoidAlgebra.augmentation ℤ (FreeGroup α) u • 1 := by
  induction u using MonoidAlgebra.induction_on with
  | of r =>
    simp_rw [foxDeriv_of, augmentation_of, one_smul]
    exact sum_foxGroupDeriv_mul_sub_one r
  | add u₁ u₂ hu₁ hu₂ =>
    simp_rw [_root_.map_add, add_mul, Finset.sum_add_distrib, hu₁, hu₂, add_smul]
    abel
  | smul c u hu =>
    have haug : MonoidAlgebra.augmentation ℤ (FreeGroup α) (c • u) =
        c * MonoidAlgebra.augmentation ℤ (FreeGroup α) u := by
      simp [zsmul_eq_mul]
    simp_rw [_root_.map_smul, smul_mul_assoc, ← Finset.smul_sum, hu, haug, mul_smul, smul_sub]

/-- Image of Fox's fundamental identity under a ring homomorphism
$\rho : \mathbb{Z}[\mathrm{FreeGroup}\,\alpha] \to R$. -/
theorem sum_map_foxGroupDeriv_mul_sub_one (ρ : MonoidAlgebra ℤ (FreeGroup α) →+* R)
    (r : FreeGroup α) :
    (∑ j : α, ρ (foxGroupDeriv j r) * (ρ (MonoidAlgebra.of ℤ _ (FreeGroup.of j)) - 1)) =
      ρ (MonoidAlgebra.of ℤ _ r) - 1 := by
  simpa [_root_.map_sum, _root_.map_mul, _root_.map_sub] using
    congrArg ρ (sum_foxGroupDeriv_mul_sub_one r)

/-- Vanishing of the evaluated Fox fundamental sum on a relator ($\rho(r) = 1$). -/
theorem sum_map_foxGroupDeriv_mul_sub_one_eq_zero (ρ : MonoidAlgebra ℤ (FreeGroup α) →+* R)
    (r : FreeGroup α) (hr : ρ (MonoidAlgebra.of ℤ _ r) = 1) :
    (∑ j : α, ρ (foxGroupDeriv j r) * (ρ (MonoidAlgebra.of ℤ _ (FreeGroup.of j)) - 1)) = 0 := by
  rw [sum_map_foxGroupDeriv_mul_sub_one, hr, sub_self]

end FiniteAlphabetAndFundamentalIdentity

section NonVacuityWitnesses

/-- Explicit evaluation of `FreeGroup.foxGroupDeriv` with respect to generator $0$ on the basic
commutator $[x_0, x_1] \in \mathrm{FreeGroup}(\mathrm{Fin}\,2)$. -/
theorem foxGroupDeriv_commutator_finTwo_zero :
    foxGroupDeriv (0 : Fin 2) ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆ =
      1 - MonoidAlgebra.of ℤ (FreeGroup (Fin 2))
        (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹) := by
  rw [commutatorElement_def]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h1 : foxGroupDeriv (0 : Fin 2) (FreeGroup.of 1) = 0 := foxGroupDeriv_of_ne h10
  have h1inv : foxGroupDeriv (0 : Fin 2) (FreeGroup.of 1)⁻¹ = 0 := foxGroupDeriv_of_inv_ne h10
  have hpair := foxGroupDeriv_mul_of_mul_of_inv_mul (0 : Fin 2) (foxGroupDeriv_one 0) h1 h1inv
  simpa only [one_mul, _root_.map_one] using hpair

/-- Non-vacuity witness on the `[Nontrivial]` group `FreeGroup (Fin 2)`: the Fox partial derivative
$\frac{\partial [x_0, x_1]}{\partial x_0}$ is non-zero, whereas
$\frac{\partial x_1}{\partial x_0} = 0$. -/
theorem foxGroupDeriv_commutator_finTwo_zero_ne_zero :
    foxGroupDeriv (0 : Fin 2) ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆ ≠ 0 ∧
      foxGroupDeriv (0 : Fin 2) (FreeGroup.of 1) = 0 := by
  refine ⟨fun h ↦ ?_, foxGroupDeriv_of_ne (by decide)⟩
  rw [foxGroupDeriv_commutator_finTwo_zero, sub_eq_zero] at h
  have hne : (1 : FreeGroup (Fin 2)) ≠ FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ := by
    intro heq
    have hconj : (1 : FreeGroup (Fin 2)) = FreeGroup.of (1 : Fin 2) := by
      calc (1 : FreeGroup (Fin 2))
        _ = (FreeGroup.of 0)⁻¹ * 1 * FreeGroup.of 0 := by simp
        _ = (FreeGroup.of 0)⁻¹ * (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹) *
              FreeGroup.of 0 := by rw [← heq]
        _ = FreeGroup.of 1 := by simp [mul_assoc]
    exact FreeGroup.one_ne_of (1 : Fin 2) hconj
  have hcoeff := congrArg (fun u : MonoidAlgebra ℤ (FreeGroup (Fin 2)) ↦ u.coeff 1) h
  rw [MonoidAlgebra.one_def, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_single, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hcoeff
  omega

end NonVacuityWitnesses


end FreeGroup
