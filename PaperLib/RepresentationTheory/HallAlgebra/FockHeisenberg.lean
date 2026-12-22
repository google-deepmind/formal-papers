module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Module.Rat
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Polynomial Bosonic Fock Space, Divided-Power Exponentials, and Normal-Ordered Vertex Modes

This module constructs the polynomial bosonic Fock-space Weyl–Heisenberg algebra over $\mathbb{Q}$,
divided-power Heisenberg exponential sequences together with their Cauchy convolution, scalar
derivation, and bosonic exchange identities in any unital associative $\mathbb{Q}$-algebra, and
degree-filtered normal-ordered vertex-operator modes in $\mathrm{End}_{\mathbb{Q}}(\mathcal{F})$.

## Main declarations

- `FockSpaceHeisenberg.FockSpace`, `FockSpaceHeisenberg.fockLowerEnd`,
  `FockSpaceHeisenberg.fockRaiseEnd`, `FockSpaceHeisenberg.fockWeight`,
  `FockSpaceHeisenberg.HasFockShift`: polynomial Fock space $(\mathbb{N} \to_0 \mathbb{N}) \to
  \mathbb{Q}$, lowering and raising Weyl–Heisenberg endomorphisms, multi-index weighted degree, and
  degree-shift locality.
- `FockSpaceHeisenberg.fockLowerEnd_comm`, `FockSpaceHeisenberg.fockRaiseEnd_comm`,
  `FockSpaceHeisenberg.fockLowerEnd_fockRaiseEnd_comm`: canonical Weyl–Heisenberg commutation
  relations on the polynomial Fock space.
- `FockSpaceHeisenberg.fockExpAux`, `FockSpaceHeisenberg.fockExp`,
  `FockSpaceHeisenberg.fockExp_zero_seq`, `FockSpaceHeisenberg.fockExp_scale`,
  `FockSpaceHeisenberg.fockExp_mul_add`, `FockSpaceHeisenberg.lie_fockExp_of_scalar`,
  `FockSpaceHeisenberg.lie_fockExp_right_of_scalar`, `FockSpaceHeisenberg.fockExp_exchange`,
  `FockSpaceHeisenberg.fockExp_sq_one_sub_pow`: divided-power Heisenberg exponential sequences in a
  $\mathbb{Q}$-algebra, scaling, Cauchy convolution, scalar derivations, bosonic exchange, and
  closed-form rational evaluation of $\exp\bigl(\sum_{m \ge 1} (1 - x^m)^2 z^m / m\bigr)$.
- `FockSpaceHeisenberg.fockVertexTrunc`, `FockSpaceHeisenberg.fockVertexMode`,
  `FockSpaceHeisenberg.lie_fockVertexMode_of_commute_left`,
  `FockSpaceHeisenberg.lie_fockVertexMode_of_commute_right`: truncated and degree-stabilized
  normal-ordered vertex-operator modes and their Lie brackets with finite-shift operators.
-/

@[expose] public section

namespace FockSpaceHeisenberg

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Polynomial bosonic Fock space and Weyl–Heisenberg endomorphisms -/

section WeylHeisenbergFockSpace

/-- The polynomial Fock space $\mathcal{F}$ over $\mathbb{Q}$ is the $\mathbb{Q}$-vector space of
functions on finitely supported multi-indices $\mathbb{N} \to_0 \mathbb{N}$ with values in
$\mathbb{Q}$. -/
abbrev FockSpace : Type := (ℕ →₀ ℕ) → ℚ

/-- For $m \in \mathbb{N}$, `FockSpaceHeisenberg.fockLowerEnd` at mode $m$ is the
$\mathbb{Q}$-linear lowering endomorphism $\partial_m$ on `FockSpaceHeisenberg.FockSpace` sending
$f$ at multi-index $\alpha$ to $(\alpha_m + 1) f(\alpha + e_m)$. -/
noncomputable def fockLowerEnd (m : ℕ) : Module.End ℚ FockSpace where
  toFun f α := ((α m : ℚ) + 1) * f (α.update m (α m + 1))
  map_add' _ _ := funext fun α ↦ mul_add ((α m : ℚ) + 1) _ _
  map_smul' c _ := funext fun α ↦ mul_left_comm ((α m : ℚ) + 1) c _

/-- Definitional equality for `FockSpaceHeisenberg.fockLowerEnd`. -/
theorem fockLowerEnd_def (m : ℕ) :
    fockLowerEnd m = ⟨⟨fun f α ↦ ((α m : ℚ) + 1) * f (α.update m (α m + 1)),
      fun _ _ ↦ funext fun α ↦ mul_add ((α m : ℚ) + 1) _ _⟩,
      fun c _ ↦ funext fun α ↦ mul_left_comm ((α m : ℚ) + 1) c _⟩ := rfl

/-- Pointwise evaluation of `FockSpaceHeisenberg.fockLowerEnd`. -/
@[simp, grind =] theorem fockLowerEnd_apply (m : ℕ) (f : FockSpace) (α : ℕ →₀ ℕ) :
    fockLowerEnd m f α = ((α m : ℚ) + 1) * f (α.update m (α m + 1)) := rfl

/-- For $m \in \mathbb{N}$, `FockSpaceHeisenberg.fockRaiseEnd` at mode $m$ is the
$\mathbb{Q}$-linear raising endomorphism $\xi_m$ on `FockSpaceHeisenberg.FockSpace` sending $f$ at
multi-index $\alpha$ to $f(\alpha - e_m)$ when $\alpha_m \neq 0$ and to $0$ when $\alpha_m = 0$. -/
noncomputable def fockRaiseEnd (m : ℕ) : Module.End ℚ FockSpace where
  toFun f α := if α m = 0 then 0 else f (α.update m (α m - 1))
  map_add' f g := funext fun α ↦ by by_cases h : α m = 0 <;> simp [h]
  map_smul' c f := funext fun α ↦ by by_cases h : α m = 0 <;> simp [h]

/-- Pointwise evaluation of `FockSpaceHeisenberg.fockRaiseEnd`. -/
@[simp, grind =] theorem fockRaiseEnd_apply (m : ℕ) (f : FockSpace) (α : ℕ →₀ ℕ) :
    fockRaiseEnd m f α = if α m = 0 then 0 else f (α.update m (α m - 1)) := rfl

/-- Lowering endomorphisms on the polynomial Fock space commute pairwise. -/
theorem fockLowerEnd_comm (m m' : ℕ) : ⁅fockLowerEnd m, fockLowerEnd m'⁆ = 0 := by
  ext f α
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.zero_apply,
    Pi.sub_apply, Pi.zero_apply, fockLowerEnd_apply, Finsupp.coe_update]
  by_cases h : m = m'
  · subst h; simp
  · rw [Function.update_of_ne (Ne.symm h), Function.update_of_ne h, Finsupp.update_comm α h]; ring

/-- Raising endomorphisms on the polynomial Fock space commute pairwise. -/
theorem fockRaiseEnd_comm (m m' : ℕ) : ⁅fockRaiseEnd m, fockRaiseEnd m'⁆ = 0 := by
  ext f α
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.zero_apply,
    Pi.sub_apply, Pi.zero_apply, fockRaiseEnd_apply]
  by_cases h : m = m'
  · subst h; simp
  · have h' : m' ≠ m := Ne.symm h
    have hupd : (α.update m (α m - 1)).update m' (α m' - 1) =
        (α.update m' (α m' - 1)).update m (α m - 1) := Finsupp.update_comm α h _ _
    by_cases hm : α m = 0 <;> by_cases hm' : α m' = 0
    · simp [hm, hm']
    · simp [hm, hm', Function.update_of_ne h]
    · simp [hm, hm', Function.update_of_ne h']
    · simp [hm, hm', Function.update_of_ne h, Function.update_of_ne h', hupd]

/-- On the polynomial Fock space, the Lie bracket $[\partial_m, \xi_{m'}]$ equals $\mathrm{id}$
when $m = m'$ and $0$ when $m \neq m'$. -/
theorem fockLowerEnd_fockRaiseEnd_comm (m m' : ℕ) :
    ⁅fockLowerEnd m, fockRaiseEnd m'⁆ = if m = m' then 1 else 0 := by
  ext f α
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply,
    fockLowerEnd_apply, fockRaiseEnd_apply]
  by_cases h : m = m'
  · subst h
    simp only [↓reduceIte, one_apply_eq_self, Finsupp.coe_update, Function.update_self,
      Nat.succ_ne_zero, Nat.add_sub_cancel, Finsupp.update_idem, Finsupp.update_self]
    by_cases hm : α m = 0
    · simp [hm]
    · have hsub : α m - 1 + 1 = α m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)
      have hcast : ((α m - 1 : ℕ) : ℚ) + 1 = (α m : ℚ) := by rw [← Nat.cast_add_one, hsub]
      simp only [hm, ↓reduceIte, hsub, Finsupp.update_self, hcast]; ring
  · have h' : m' ≠ m := Ne.symm h
    simp only [h, ↓reduceIte, LinearMap.zero_apply, Pi.zero_apply, Finsupp.coe_update,
      Function.update_of_ne h']
    by_cases hm' : α m' = 0
    · simp [hm']
    · simp only [hm', ↓reduceIte, Function.update_of_ne h, Finsupp.update_comm α h']; ring

/-- Non-degeneracy witness: on `FockSpace`, the canonical Weyl–Heisenberg commutator
$[\partial_m, \xi_m]$ is non-zero for every mode $m \in \mathbb{N}$. -/
theorem fockLowerEnd_fockRaiseEnd_comm_ne_zero (m : ℕ) :
    ⁅fockLowerEnd m, fockRaiseEnd m⁆ ≠ 0 := by
  simp only [fockLowerEnd_fockRaiseEnd_comm, ↓reduceIte]
  intro h
  have h1 := congr_fun (DFunLike.congr_fun h (fun _ ↦ 1)) 0
  simp at h1

/-- The weighted degree $\mathrm{wt}(\alpha)$ of a Fock multi-index
$\alpha : \mathbb{N} \to_0 \mathbb{N}$ is the sum $\sum_i i \cdot \alpha_i \in \mathbb{N}$. -/
def fockWeight (α : ℕ →₀ ℕ) : ℕ := α.sum fun i c ↦ i * c

/-- Definitional equality for `FockSpaceHeisenberg.fockWeight`. -/
theorem fockWeight_def (α : ℕ →₀ ℕ) : fockWeight α = α.sum fun i c ↦ i * c := rfl

/-- The zero multi-index has Fock weight $0$. -/
@[simp, grind =] theorem fockWeight_zero : fockWeight 0 = 0 := rfl

/-- The single multi-index $c \cdot e_m$ has Fock weight $m \cdot c$. -/
@[simp, grind =] theorem fockWeight_single (m c : ℕ) :
    fockWeight (Finsupp.single m c) = m * c := Finsupp.sum_single_index (Nat.mul_zero m)

/-- Additivity of `FockSpaceHeisenberg.fockWeight` on multi-indices. -/
@[simp, grind =] theorem fockWeight_add (α β : ℕ →₀ ℕ) :
    fockWeight (α + β) = fockWeight α + fockWeight β :=
  Finsupp.sum_add_index' (fun _ ↦ Nat.mul_zero _) (fun _ _ _ ↦ Nat.mul_add _ _ _)

/-- Incrementing coordinate $m$ of $\alpha$ by $1$ adds $m$ to `fockWeight`. -/
theorem fockWeight_update_add_one (α : ℕ →₀ ℕ) (m : ℕ) :
    fockWeight (α.update m (α m + 1)) = fockWeight α + m := by
  have heq : α.update m (α m + 1) = α + Finsupp.single m 1 := by
    ext i; simp only [Finsupp.coe_update, FunLike.coe_add, Pi.add_apply]
    by_cases h : i = m
    · subst h; simp
    · simp [h]
  rw [heq, fockWeight_add, fockWeight_single, Nat.mul_one]

/-- Decrementing a non-zero coordinate $m$ of $\alpha$ by $1$ subtracts $m$ from `fockWeight`. -/
theorem fockWeight_update_sub_one (α : ℕ →₀ ℕ) (m : ℕ) (hm : α m ≠ 0) :
    fockWeight (α.update m (α m - 1)) + m = fockWeight α := by
  set β := α.update m (α m - 1)
  have hβm : β m = α m - 1 := by simp [β]
  have hα : α = β.update m (β m + 1) := by
    simp [β, hβm, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)]
  conv_rhs => rw [hα]
  exact (fockWeight_update_add_one β m).symm

/-- An endomorphism $T$ of the polynomial Fock space has degree shift $\delta \in \mathbb{Z}$ if
$(T f)(\alpha)$ depends only on values $f(\beta)$ at multi-indices of weight
$\mathrm{wt}(\beta) + \delta = \mathrm{wt}(\alpha)$. -/
def HasFockShift (T : Module.End ℚ FockSpace) (δ : ℤ) : Prop :=
  ∀ (f g : FockSpace) (α : ℕ →₀ ℕ),
    (∀ β, (fockWeight β : ℤ) + δ = (fockWeight α : ℤ) → f β = g β) → T f α = T g α

/-- Unfolded characterization of `FockSpaceHeisenberg.HasFockShift`. -/
@[simp, grind =] theorem hasFockShift_iff (T : Module.End ℚ FockSpace) (δ : ℤ) :
    HasFockShift T δ ↔ ∀ (f g : FockSpace) (α : ℕ →₀ ℕ),
      (∀ β, (fockWeight β : ℤ) + δ = (fockWeight α : ℤ) → f β = g β) → T f α = T g α := Iff.rfl

/-- An operator of Fock degree shift $\delta$ vanishes at every multi-index $\alpha$ of weight
strictly below $\delta$. -/
theorem HasFockShift.apply_eq_zero {T : Module.End ℚ FockSpace} {δ : ℤ} (hT : HasFockShift T δ)
    (f : FockSpace) (α : ℕ →₀ ℕ) (h : (fockWeight α : ℤ) < δ) : T f α = 0 := by
  rw [hT f 0 α (fun β _ ↦ by omega), map_zero]; rfl

/-- The identity endomorphism on `FockSpace` has Fock degree shift $0$. -/
theorem hasFockShift_one : HasFockShift 1 0 := fun _ _ α h ↦ h α (add_zero _)

/-- The zero endomorphism on `FockSpace` has every Fock degree shift $\delta \in \mathbb{Z}$. -/
theorem hasFockShift_zero (δ : ℤ) : HasFockShift 0 δ := fun _ _ _ _ ↦ rfl

/-- Operators of common Fock degree shift $\delta$ are closed under addition. -/
theorem HasFockShift.add {S T : Module.End ℚ FockSpace} {δ : ℤ}
    (hS : HasFockShift S δ) (hT : HasFockShift T δ) : HasFockShift (S + T) δ :=
  fun f g α h ↦ by simp only [LinearMap.add_apply, Pi.add_apply, hS f g α h, hT f g α h]

/-- Operators of Fock degree shift $\delta$ are closed under rational scalar multiplication. -/
theorem HasFockShift.smul (c : ℚ) {T : Module.End ℚ FockSpace} {δ : ℤ}
    (hT : HasFockShift T δ) : HasFockShift (c • T) δ :=
  fun f g α h ↦ by simp only [LinearMap.smul_apply, Pi.smul_apply, hT f g α h]

/-- Finite sums of operators of common Fock degree shift $\delta$ have Fock degree shift
$\delta$. -/
theorem HasFockShift.sum {ι : Type*} (s : Finset ι) (F : ι → Module.End ℚ FockSpace) (δ : ℤ)
    (hF : ∀ i ∈ s, HasFockShift (F i) δ) : HasFockShift (∑ i ∈ s, F i) δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hasFockShift_zero δ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Composition of operators adds their Fock degree shifts. -/
theorem HasFockShift.mul {S T : Module.End ℚ FockSpace} {δ₁ δ₂ : ℤ}
    (hS : HasFockShift S δ₁) (hT : HasFockShift T δ₂) : HasFockShift (S * T) (δ₁ + δ₂) :=
  fun f g α h ↦ hS (T f) (T g) α fun β _ ↦ hT f g β fun γ _ ↦ h γ (by omega)

/-- For every $m \in \mathbb{N}$, the lowering endomorphism $\partial_m$ on the polynomial Fock
space has degree shift $-m$. -/
theorem hasFockShift_fockLowerEnd (m : ℕ) : HasFockShift (fockLowerEnd m) (-(m : ℤ)) := by
  intro f g α h; simp only [fockLowerEnd_apply]; congr 1
  have hw := fockWeight_update_add_one α m; exact h _ (by omega)

/-- For every $m \in \mathbb{N}$, the raising endomorphism $\xi_m$ on the polynomial Fock space
has degree shift $m$. -/
theorem hasFockShift_fockRaiseEnd (m : ℕ) : HasFockShift (fockRaiseEnd m) (m : ℤ) := by
  intro f g α h; simp only [fockRaiseEnd_apply]; split_ifs with hm
  · rfl
  · have hw := fockWeight_update_sub_one α m hm; exact h _ (by omega)

/-- The non-zero raising operator $\xi_1$ has degree shift $1$ on the polynomial Fock space. -/
theorem exists_hasFockShift : ∃ T : Module.End ℚ FockSpace, T ≠ 0 ∧ HasFockShift T 1 := by
  refine ⟨fockRaiseEnd 1, fun h ↦ ?_, hasFockShift_fockRaiseEnd 1⟩
  have h1 := congr_fun (DFunLike.congr_fun h (fun _ ↦ 1)) (Finsupp.single 1 1)
  simp [fockRaiseEnd_apply] at h1

/-- The identity operator on the polynomial Fock space does not have degree shift $1$. -/
theorem exists_not_hasFockShift : ∃ T : Module.End ℚ FockSpace, ¬ HasFockShift T 1 := by
  refine ⟨1, fun h ↦ ?_⟩
  have h0 : (1 : Module.End ℚ FockSpace) (fun _ ↦ 1) 0 = (1 : Module.End ℚ FockSpace) 0 0 :=
    (hasFockShift_iff _ _).mp h (fun _ ↦ 1) 0 0 fun β _ ↦ by have := fockWeight_zero; omega
  simp at h0

end WeylHeisenbergFockSpace

/-! ### Divided-power exponential sequences in a $\mathbb{Q}$-algebra -/

section DividedPowerExponentials

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- For a sequence $M : \mathbb{N} \to A$ in a $\mathbb{Q}$-algebra,
`FockSpaceHeisenberg.fockExpAux` at fuel bound $\mathrm{fuel}$ and degree $d$ is the fuel-bounded
auxiliary recursion for the divided-power exponential sequence
$\exp\bigl(\sum_{m \ge 1} M_m z^m / m\bigr)$. -/
def fockExpAux (M : ℕ → A) : ℕ → ℕ → A
  | _, 0 => 1
  | 0, _ + 1 => 0
  | fuel + 1, d + 1 =>
    ((d + 1 : ℕ) : ℚ)⁻¹ • ∑ m ∈ Finset.Icc 1 (d + 1), M m * fockExpAux M fuel (d + 1 - m)

/-- Degree-$0$ evaluation of `FockSpaceHeisenberg.fockExpAux`. -/
@[simp, grind =] theorem fockExpAux_zero_right (M : ℕ → A) (fuel : ℕ) :
    fockExpAux M fuel 0 = 1 := by cases fuel <;> rfl

/-- Zero-fuel evaluation of `FockSpaceHeisenberg.fockExpAux` at positive degree $d + 1$. -/
@[simp, grind =] theorem fockExpAux_zero_left (M : ℕ → A) (d : ℕ) :
    fockExpAux M 0 (d + 1) = 0 := rfl

/-- Recursive step evaluation of `FockSpaceHeisenberg.fockExpAux` at positive fuel and degree. -/
@[simp, grind =] theorem fockExpAux_succ (M : ℕ → A) (fuel d : ℕ) :
    fockExpAux M (fuel + 1) (d + 1) =
      ((d + 1 : ℕ) : ℚ)⁻¹ • ∑ m ∈ Finset.Icc 1 (d + 1), M m * fockExpAux M fuel (d + 1 - m) := rfl

/-- For a sequence $M : \mathbb{N} \to A$ in a $\mathbb{Q}$-algebra, `FockSpaceHeisenberg.fockExp`
at degree $d$ is the divided-power exponential coefficient $E_d(M)$ defined by $E_0(M) = 1$ and
$(d + 1) E_{d + 1}(M) = \sum_{m = 1}^{d + 1} M_m E_{d + 1 - m}(M)$. -/
def fockExp (M : ℕ → A) (d : ℕ) : A := fockExpAux M d d

/-- Definitional equality for `FockSpaceHeisenberg.fockExp`. -/
theorem fockExp_def (M : ℕ → A) (d : ℕ) : fockExp M d = fockExpAux M d d := rfl

private theorem fockExpAux_eq_of_le (M : ℕ → A) :
    ∀ d f₁ f₂, d ≤ f₁ → d ≤ f₂ → fockExpAux M f₁ d = fockExpAux M f₂ d
  | 0, _, _, _, _ => by simp
  | d + 1, 0, _, h₁, _ => absurd h₁ (Nat.not_succ_le_zero d)
  | d + 1, _ + 1, 0, _, h₂ => absurd h₂ (Nat.not_succ_le_zero d)
  | d + 1, f₁ + 1, f₂ + 1, h₁, h₂ => by
    simp only [fockExpAux_succ]; congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [fockExpAux_eq_of_le M (d + 1 - m) f₁ f₂ (by omega) (by omega)]

/-- Degree-$0$ evaluation $E_0(M) = 1$ of `FockSpaceHeisenberg.fockExp`. -/
@[simp, grind =] theorem fockExp_zero (M : ℕ → A) : fockExp M 0 = 1 := rfl

/-- Recursive step formula for `FockSpaceHeisenberg.fockExp` at degree $d + 1$. -/
theorem fockExp_succ (M : ℕ → A) (d : ℕ) :
    fockExp M (d + 1) =
      ((d + 1 : ℕ) : ℚ)⁻¹ • ∑ m ∈ Finset.Icc 1 (d + 1), M m * fockExp M (d + 1 - m) := by
  simp only [fockExp_def, fockExpAux_succ]; congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [fockExpAux_eq_of_le M (d + 1 - m) d (d + 1 - m) (by omega) le_rfl]

/-- Denominator-cleared recursion $(d + 1) E_{d + 1}(M) = \sum_{m = 1}^{d + 1} M_m E_{d + 1 - m}(M)$
for `FockSpaceHeisenberg.fockExp`. -/
theorem fockExp_mul_natCast (M : ℕ → A) (d : ℕ) :
    ((d + 1 : ℕ) : ℚ) • fockExp M (d + 1) =
      ∑ m ∈ Finset.Icc 1 (d + 1), M m * fockExp M (d + 1 - m) := by
  have hd : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [fockExp_succ, smul_smul, mul_inv_cancel₀ hd, one_smul]

/-- Uniform convolution identity $\sum_{m = 1}^k M_m E_{k - m}(M) = k E_k(M)$ for all
$k \in \mathbb{N}$ (including $k = 0$). -/
theorem sum_Icc_mul_fockExp (M : ℕ → A) (k : ℕ) :
    ∑ m ∈ Finset.Icc 1 k, M m * fockExp M (k - m) = (k : ℚ) • fockExp M k := by
  rcases eq_zero_or_pos k with rfl | hpos
  · simp
  · obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
    exact (fockExp_mul_natCast M r).symm

/-- If each mode $M_m$ ($m \ge 1$) has Fock degree shift $s m$, then $E_d(M)$ has Fock degree shift
$s d$ for every $d \in \mathbb{N}$. -/
theorem hasFockShift_fockExp (M : ℕ → Module.End ℚ FockSpace) (s : ℤ)
    (hM : ∀ m, 1 ≤ m → HasFockShift (M m) (s * (m : ℤ))) (d : ℕ) :
    HasFockShift (fockExp M d) (s * (d : ℤ)) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases d with _ | d
    · simp only [Nat.cast_zero, mul_zero, fockExp_zero]; exact hasFockShift_one
    · rw [fockExp_succ]
      refine HasFockShift.smul _ (HasFockShift.sum _ _ _ fun m hm ↦ ?_)
      rw [Finset.mem_Icc] at hm
      have hsh := (hM m hm.1).mul (ih (d + 1 - m) (by omega))
      have hdeg : s * (m : ℤ) + s * ((d + 1 - m : ℕ) : ℤ) = s * ((d + 1 : ℕ) : ℤ) := by
        rw [← mul_add]; congr 1; omega
      rwa [hdeg] at hsh

/-- Any element $x \in A$ commuting with $M_m$ for all $m \ge 1$ commutes with $E_d(M)$. -/
theorem commute_fockExp_of_commute {M : ℕ → A} {x : A}
    (hx : ∀ m, 1 ≤ m → Commute x (M m)) (d : ℕ) : Commute x (fockExp M d) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases d with _ | d
    · rw [fockExp_zero]; exact Commute.one_right x
    · rw [fockExp_succ]
      refine Commute.smul_right (Commute.sum_right _ _ _ fun m hm ↦ ?_) _
      rw [Finset.mem_Icc] at hm
      exact (hx m hm.1).mul_right (ih (d + 1 - m) (by omega))

/-- Divided-power exponentials of mutually commuting sequences commute at all degrees. -/
theorem commute_fockExp {M N : ℕ → A}
    (hMN : ∀ i j, 1 ≤ i → 1 ≤ j → Commute (M i) (N j)) (d e : ℕ) :
    Commute (fockExp M d) (fockExp N e) :=
  commute_fockExp_of_commute (fun j hj ↦
    (commute_fockExp_of_commute (fun i hi ↦ (hMN i j hi hj).symm) d).symm) e

/-- For the identically zero sequence in a $\mathbb{Q}$-algebra $A$, `FockSpaceHeisenberg.fockExp`
at degree $d$ equals $1$ at $d = 0$ and $0$ for $d \ge 1$. -/
theorem fockExp_zero_seq (d : ℕ) : fockExp (0 : ℕ → A) d = if d = 0 then 1 else 0 := by
  rcases d with _ | d
  · rfl
  · simp [fockExp_succ]

/-- Scaling each mode $M_m$ by $c^m$ ($c \in \mathbb{Q}$) scales the degree-$d$ divided-power
exponential `FockSpaceHeisenberg.fockExp` by $c^d$. -/
theorem fockExp_scale (M : ℕ → A) (c : ℚ) (d : ℕ) :
    fockExp (fun m ↦ c ^ m • M m) d = c ^ d • fockExp M d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases d with _ | d
    · simp
    · rw [fockExp_succ, fockExp_succ, smul_comm]
      congr 1; rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      rw [ih (d + 1 - m) (by omega), smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add,
        Nat.add_sub_of_le hm.2]

private theorem sum_range_sum_Icc {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → M) (n : ℕ) :
    (∑ u ∈ Finset.range (n + 1), ∑ m ∈ Finset.Icc 1 (u + 1), F m (u + 1 - m)) =
      ∑ m ∈ Finset.Icc 1 (n + 1), ∑ v ∈ Finset.range (n + 2 - m), F m v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 2),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 2)]
    have htop : n + 1 + 2 - (n + 2) = 1 := by omega
    rw [Nat.sub_self, htop, Finset.range_one, Finset.sum_singleton, ← add_assoc,
      ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [show n + 1 + 2 - m = (n + 2 - m) + 1 by omega, Finset.sum_range_succ]

private theorem fockExp_deriv_conv_left (X G : ℕ → A) (n : ℕ) :
    (∑ u ∈ Finset.range (n + 2), ((u : ℚ) • fockExp X u) * G (n + 1 - u)) =
      ∑ m ∈ Finset.Icc 1 (n + 1),
        X m * ∑ v ∈ Finset.range (n + 2 - m), fockExp X v * G (n + 1 - m - v) := by
  rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_smul, zero_mul, add_zero]
  have hstep : ∀ u ∈ Finset.range (n + 1),
      (((u + 1 : ℕ) : ℚ) • fockExp X (u + 1)) * G (n + 1 - (u + 1)) =
      ∑ m ∈ Finset.Icc 1 (u + 1),
        X m * (fockExp X (u + 1 - m) * G (n + 1 - m - (u + 1 - m))) := fun u hu ↦ by
    rw [Finset.mem_range] at hu
    rw [fockExp_mul_natCast, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [show n + 1 - (u + 1) = n + 1 - m - (u + 1 - m) by omega, mul_assoc]
  rw [Finset.sum_congr rfl hstep,
    sum_range_sum_Icc (fun m v ↦ X m * (fockExp X v * G (n + 1 - m - v))) n]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

/-- For commuting sequences $X, Y : \mathbb{N} \to A$ in a $\mathbb{Q}$-algebra, the degree-$n$
Cauchy convolution $\sum_{u = 0}^n E_u(X) E_{n - u}(Y)$ equals $E_n(X + Y)$. -/
theorem fockExp_mul_add {X Y : ℕ → A}
    (hXY : ∀ i j, 1 ≤ i → 1 ≤ j → Commute (X i) (Y j)) (n : ℕ) :
    (∑ u ∈ Finset.range (n + 1), fockExp X u * fockExp Y (n - u)) = fockExp (X + Y) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simp
    · suffices hmul : ((n + 1 : ℕ) : ℚ) • ∑ u ∈ Finset.range (n + 2),
          fockExp X u * fockExp Y (n + 1 - u) =
          ∑ m ∈ Finset.Icc 1 (n + 1), (X m + Y m) * fockExp (X + Y) (n + 1 - m) by
        rw [fockExp_succ]; simp only [Pi.add_apply]
        exact (eq_inv_smul_iff₀ (by positivity : ((n + 1 : ℕ) : ℚ) ≠ 0)).mpr hmul
      have hsplit : ((n + 1 : ℕ) : ℚ) • ∑ u ∈ Finset.range (n + 2),
          fockExp X u * fockExp Y (n + 1 - u) =
          (∑ u ∈ Finset.range (n + 2), ((u : ℚ) • fockExp X u) * fockExp Y (n + 1 - u)) +
          (∑ w ∈ Finset.range (n + 2), ((w : ℚ) • fockExp Y w) * fockExp X (n + 1 - w)) := by
        rw [← Finset.sum_range_reflect (fun w ↦ ((w : ℚ) • fockExp Y w) * fockExp X (n + 1 - w)),
          ← Finset.sum_add_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [Finset.mem_range] at hu
        rw [show n + 2 - 1 - u = n + 1 - u by omega, show n + 1 - (n + 1 - u) = u by omega,
          ((commute_fockExp hXY u (n + 1 - u)).symm.smul_left _).eq,
          smul_mul_assoc, mul_smul_comm, ← add_smul]
        congr 1; exact_mod_cast (Nat.add_sub_of_le (Nat.le_of_lt_succ hu)).symm
      rw [hsplit, fockExp_deriv_conv_left X (fockExp Y) n,
        fockExp_deriv_conv_left Y (fockExp X) n, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      have hlen : n + 2 - m = (n + 1 - m) + 1 := by omega
      have hcommY : (∑ v ∈ Finset.range (n + 2 - m), fockExp Y v * fockExp X (n + 1 - m - v)) =
          ∑ u ∈ Finset.range ((n + 1 - m) + 1), fockExp X u * fockExp Y (n + 1 - m - u) := by
        rw [hlen, ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [Finset.mem_range] at hu
        rw [show n + 1 - m + 1 - 1 - u = n + 1 - m - u by omega,
          show n + 1 - m - (n + 1 - m - u) = u by omega,
          (commute_fockExp hXY u (n + 1 - m - u)).eq]
      rw [hcommY, hlen, ih (n + 1 - m) (by omega), ← add_mul]

private theorem sum_Icc_if_le_sub {M : Type*} [AddCommMonoid M] (G : ℕ → ℕ → M) (N k : ℕ) :
    (∑ x ∈ Finset.Icc 1 N, if k ≤ N - x then G x (N - k - x) else 0) =
      if k ≤ N then ∑ x ∈ Finset.Icc 1 (N - k), G x (N - k - x) else 0 := by
  by_cases hk : k ≤ N
  · simp only [hk, ↓reduceIte]
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : N - k ≤ N))]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_Icc] at hx; simp [show k ≤ N - x by omega]
    · intro x hx hnot
      rw [Finset.mem_Icc] at hx hnot; simp [show ¬ k ≤ N - x by omega]
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_Icc] at hx; simp [show ¬ k ≤ N - x by omega]

/-- If $y \in A$ satisfies $[y, X_j] = \delta_{j, m} m s \cdot 1$ for all $j \ge 1$ ($m \ge 1$,
$s \in \mathbb{Q}$), then $[y, E_d(X)] = s E_{d - m}(X)$ when $m \le d$ and $0$ otherwise. -/
theorem lie_fockExp_of_scalar (X : ℕ → A) {y : A} {m : ℕ} (hm : 1 ≤ m) (s : ℚ)
    (hyX : ∀ j, 1 ≤ j → ⁅y, X j⁆ = if j = m then ((m : ℚ) * s) • (1 : A) else 0) (d : ℕ) :
    ⁅y, fockExp X d⁆ = if m ≤ d then s • fockExp X (d - m) else 0 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases d with _ | d
    · simp [show ¬ m ≤ 0 by omega, Ring.lie_def]
    · rw [fockExp_succ, lie_smul, lie_sum]
      have hterm : ∀ j ∈ Finset.Icc 1 (d + 1), ⁅y, X j * fockExp X (d + 1 - j)⁆ =
          (if j = m then ((m : ℚ) * s) • fockExp X (d + 1 - m) else 0) +
            (if m ≤ d + 1 - j then s • (X j * fockExp X (d + 1 - m - j)) else 0) := fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        have hleib : ⁅y, X j * fockExp X (d + 1 - j)⁆ =
            ⁅y, X j⁆ * fockExp X (d + 1 - j) + X j * ⁅y, fockExp X (d + 1 - j)⁆ := by
          simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]; abel
        rw [hleib, hyX j hj.1, ih (d + 1 - j) (by omega)]
        congr 1
        · split_ifs with hjm <;> simp [hjm]
        · split_ifs with hmj
          · rw [mul_smul_comm, Nat.sub_right_comm]
          · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
        sum_Icc_if_le_sub (fun x v ↦ s • (X x * fockExp X v)) (d + 1) m]
      by_cases hmd : m ≤ d + 1
      · have hm_mem : m ∈ Finset.Icc 1 (d + 1) := Finset.mem_Icc.mpr ⟨hm, hmd⟩
        simp only [hmd, hm_mem, ↓reduceIte, ← Finset.smul_sum]
        rw [sum_Icc_mul_fockExp X (d + 1 - m), smul_comm s, mul_smul, ← add_smul,
          show (m : ℚ) + ((d + 1 - m : ℕ) : ℚ) = ((d + 1 : ℕ) : ℚ) by
            exact_mod_cast Nat.add_sub_of_le hmd,
          inv_smul_smul₀ (by positivity : ((d + 1 : ℕ) : ℚ) ≠ 0)]
      · simp [hmd, show m ∉ Finset.Icc 1 (d + 1) from fun h ↦ hmd (Finset.mem_Icc.mp h).2]

/-- If $y \in A$ satisfies $[y, M_j] = \delta_{j, m} m s \cdot 1$ for all $j \ge 1$ ($m \ge 1$,
$s \in \mathbb{Q}$), then $[E_d(M), y] = -s E_{d - m}(M)$ when $m \le d$ and $0$ otherwise. -/
theorem lie_fockExp_right_of_scalar (M : ℕ → A) {y : A} {m : ℕ} (hm : 1 ≤ m) (s : ℚ)
    (hyM : ∀ j, 1 ≤ j → ⁅y, M j⁆ = if j = m then ((m : ℚ) * s) • (1 : A) else 0) (d : ℕ) :
    ⁅fockExp M d, y⁆ = if m ≤ d then (-s) • fockExp M (d - m) else 0 := by
  rw [← lie_skew, lie_fockExp_of_scalar M hm s hyM d]
  split_ifs <;> simp [neg_smul]

private theorem fockExp_exchange_term_expand {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (γ : ℕ → ℚ) (H : ℕ → M) (e d m : ℕ) (hme : m ≤ e + 1) :
    (if m ≤ d then ∑ x ∈ Finset.range (d - m + 1),
        if x ≤ e + 1 - m then (γ m * fockExp γ x) • H (m + x) else 0 else 0) =
      ∑ r ∈ Finset.range (d + 1),
        if m ≤ r ∧ r ≤ e + 1 then (γ m * fockExp γ (r - m)) • H r else 0 := by
  by_cases hmd : m ≤ d
  · simp only [hmd, ↓reduceIte]
    have hzero : (∑ x ∈ Finset.range m,
        if m ≤ x ∧ x ≤ e + 1 then (γ m * fockExp γ (x - m)) • H x else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_range] at hx; simp [show ¬ (m ≤ x ∧ x ≤ e + 1) by omega]
    symm
    rw [show d + 1 = m + (d - m + 1) by omega, Finset.sum_range_add, hzero, zero_add]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [show (m + x ≤ e + 1) ↔ (x ≤ e + 1 - m) by omega]
  · simp only [hmd, ↓reduceIte]; symm
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [Finset.mem_range] at hr; simp [show ¬ (m ≤ r ∧ r ≤ e + 1) by omega]

private theorem fockExp_exchange_sum_aux {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (γ : ℕ → ℚ) (H : ℕ → M) (e d : ℕ) :
    (∑ m ∈ Finset.Icc 1 (e + 1), if m ≤ d then
        ∑ x ∈ Finset.range (d - m + 1),
          if x ≤ e + 1 - m then (γ m * fockExp γ x) • H (m + x) else 0 else 0) =
      ∑ r ∈ Finset.range (d + 1), if r ≤ e + 1 then ((r : ℚ) * fockExp γ r) • H r else 0 := by
  rw [Finset.sum_congr rfl fun m hm ↦
    fockExp_exchange_term_expand γ H e d m (Finset.mem_Icc.mp hm).2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rcases r with _ | r
  · simp
  · by_cases hre : r + 1 ≤ e + 1
    · simp only [hre, and_true, ↓reduceIte]
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hre)]
      · have hcongr : (∑ x ∈ Finset.Icc 1 (r + 1),
            if x ≤ r + 1 then (γ x * fockExp γ (r + 1 - x)) • H (r + 1) else 0) =
            (∑ x ∈ Finset.Icc 1 (r + 1), γ x * fockExp γ (r + 1 - x)) • H (r + 1) := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Finset.mem_Icc] at hx; simp [hx.2]
        have hrec := sum_Icc_mul_fockExp γ (r + 1)
        simp only [smul_eq_mul] at hrec; rw [hcongr, hrec]
      · intro x hx hnot
        rw [Finset.mem_Icc] at hx hnot; simp [show ¬ x ≤ r + 1 by omega]
    · simp [hre]

private theorem fockExp_exchange_step_term {X Y : ℕ → A} {γ : ℕ → ℚ}
    (hYY : ∀ i j, 1 ≤ i → 1 ≤ j → Commute (Y i) (Y j))
    (hYX : ∀ m j, 1 ≤ m → 1 ≤ j → ⁅Y m, X j⁆ = if j = m then ((m : ℚ) * γ m) • (1 : A) else 0)
    (e d m : ℕ) (hm : m ∈ Finset.Icc 1 (e + 1))
    (ih : ∀ e' < e + 1, ∀ d', fockExp Y e' * fockExp X d' = ∑ r ∈ Finset.range (d' + 1),
      if r ≤ e' then fockExp γ r • (fockExp X (d' - r) * fockExp Y (e' - r)) else 0) :
    Y m * fockExp Y (e + 1 - m) * fockExp X d =
      (if m ≤ d then ∑ x ∈ Finset.range (d - m + 1), if x ≤ e + 1 - m then
          (γ m * fockExp γ x) • (fockExp X (d - (m + x)) * fockExp Y (e + 1 - (m + x)))
        else 0 else 0) +
      ∑ r ∈ Finset.range (d + 1), if r ≤ e + 1 - m then
          fockExp γ r • (fockExp X (d - r) * (Y m * fockExp Y (e + 1 - r - m))) else 0 := by
  rw [Finset.mem_Icc] at hm
  have hbr : Y m * fockExp X d = ⁅Y m, fockExp X d⁆ + fockExp X d * Y m := by
    rw [Ring.lie_def, sub_add_cancel]
  rw [(commute_fockExp_of_commute (fun j hj ↦ hYY m j hm.1 hj) (e + 1 - m)).eq, mul_assoc,
    hbr, mul_add, lie_fockExp_of_scalar X hm.1 (γ m) (hYX m · hm.1) d]
  congr 1
  · split_ifs with hmd
    · rw [mul_smul_comm, ih (e + 1 - m) (by omega) (d - m), Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs with hxe
      · rw [smul_smul, Nat.sub_sub, Nat.sub_sub]
      · simp
    · simp
  · rw [← mul_assoc, ih (e + 1 - m) (by omega) d, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with hre
    · rw [smul_mul_assoc, mul_assoc,
        (commute_fockExp_of_commute (fun j hj ↦ hYY m j hm.1 hj) (e + 1 - m - r)).symm.eq,
        Nat.sub_right_comm]
    · simp

/-- If $Y$ commutes pairwise and $[Y_m, X_j] = \delta_{j, m} m \gamma_m \cdot 1$ for $m, j \ge 1$,
then $E_e(Y) E_d(X) = \sum_{r = 0}^d \mathbf{1}_{r \le e} E_r(\gamma) E_{d - r}(X) E_{e - r}(Y)$. -/
theorem fockExp_exchange {X Y : ℕ → A} {γ : ℕ → ℚ}
    (hYY : ∀ i j, 1 ≤ i → 1 ≤ j → Commute (Y i) (Y j))
    (hYX : ∀ m j, 1 ≤ m → 1 ≤ j → ⁅Y m, X j⁆ = if j = m then ((m : ℚ) * γ m) • (1 : A) else 0)
    (e d : ℕ) :
    fockExp Y e * fockExp X d = ∑ r ∈ Finset.range (d + 1),
      if r ≤ e then fockExp γ r • (fockExp X (d - r) * fockExp Y (e - r)) else 0 := by
  induction e using Nat.strong_induction_on generalizing d with
  | ind e ih =>
    rcases e with _ | e
    · rw [Finset.sum_range_succ']; simp
    · have he1 : ((e + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      suffices hmul : ((e + 1 : ℕ) : ℚ) • (fockExp Y (e + 1) * fockExp X d) =
          ((e + 1 : ℕ) : ℚ) • ∑ r ∈ Finset.range (d + 1),
            if r ≤ e + 1 then fockExp γ r • (fockExp X (d - r) * fockExp Y (e + 1 - r)) else 0 by
        rw [← inv_smul_smul₀ he1 (fockExp Y (e + 1) * fockExp X d), hmul, inv_smul_smul₀ he1]
      rw [← smul_mul_assoc, fockExp_mul_natCast, Finset.sum_mul,
        Finset.sum_congr rfl fun m hm ↦ fockExp_exchange_step_term hYY hYX e d m hm ih,
        Finset.sum_add_distrib,
        fockExp_exchange_sum_aux γ (fun r ↦ fockExp X (d - r) * fockExp Y (e + 1 - r)) e d,
        Finset.sum_comm (s := Finset.Icc 1 (e + 1)), ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [sum_Icc_if_le_sub (fun m v ↦ fockExp γ r • (fockExp X (d - r) * (Y m * fockExp Y v)))
        (e + 1) r]
      by_cases hre : r ≤ e + 1
      · simp only [hre, ↓reduceIte, ← Finset.smul_sum, ← Finset.mul_sum]
        rw [sum_Icc_mul_fockExp Y (e + 1 - r), mul_smul_comm, ← smul_assoc, ← smul_assoc,
          smul_eq_mul, smul_eq_mul, ← add_smul,
          ← (by exact_mod_cast Nat.add_sub_of_le hre :
            (r : ℚ) + ((e + 1 - r : ℕ) : ℚ) = ((e + 1 : ℕ) : ℚ))]
        congr 1; ring
      · simp [hre]

private theorem fockExp_sq_one_sub_pow_step (x : ℚ) (hx1 : x ≠ 1) (hxneg : 1 + x ≠ 0) (r : ℕ) :
    ((r + 1 : ℕ) : ℚ)⁻¹ * (((1 - x) / (1 + x)) * ((r : ℚ) * (1 - (x ^ 2) ^ (r + 1)) +
          2 * ((∑ k ∈ Finset.range r, x ^ (r + 2 + k)) - ∑ j ∈ Finset.range r, x ^ (j + 1))) +
        (1 - x ^ (r + 1)) ^ 2) = ((1 - x) / (1 + x)) * (1 - (x ^ 2) ^ (r + 1)) := by
  have hgeom1 : (∑ j ∈ Finset.range r, x ^ (j + 1)) * (x - 1) = x * (x ^ r - 1) := by
    simp_rw [pow_succ', ← Finset.mul_sum, mul_assoc, geom_sum_mul]
  have hgeom2 : (∑ k ∈ Finset.range r, x ^ (r + 2 + k)) * (x - 1) = x ^ (r + 2) * (x ^ r - 1) := by
    simp_rw [pow_add, ← Finset.mul_sum, mul_assoc, geom_sum_mul]
  have hxm1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hr1 : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  apply mul_right_cancel₀ hxm1
  generalize ∑ k ∈ Finset.range r, x ^ (r + 2 + k) = S₂ at hgeom2 ⊢
  generalize ∑ j ∈ Finset.range r, x ^ (j + 1) = S₁ at hgeom1 ⊢
  have hdiff : (S₂ - S₁) * (x - 1) = (x ^ (r + 2) - x) * (x ^ r - 1) := by
    linear_combination hgeom2 - hgeom1
  have hmul_eq : (((1 - x) / (1 + x)) * ((r : ℚ) * (1 - (x ^ 2) ^ (r + 1)) + 2 * (S₂ - S₁)) +
      (1 - x ^ (r + 1)) ^ 2) * (x - 1) =
      ((r + 1 : ℕ) : ℚ) * (((1 - x) / (1 + x)) * (1 - (x ^ 2) ^ (r + 1))) * (x - 1) := by
    push_cast; apply mul_right_cancel₀ hxneg
    have hdiv : ((1 - x) / (1 + x)) * (1 + x) = 1 - x := div_mul_cancel₀ _ hxneg
    linear_combination
      ((r : ℚ) * (1 - (x ^ 2) ^ (r + 1)) + 2 * (S₂ - S₁)) * (x - 1) * hdiv +
      2 * (1 - x) * hdiff - ((r : ℚ) + 1) * (1 - (x ^ 2) ^ (r + 1)) * (x - 1) * hdiv
  rw [mul_assoc, hmul_eq, mul_assoc ((r + 1 : ℕ) : ℚ), inv_mul_cancel_left₀ hr1]

private theorem fockExp_sq_one_sub_pow_term (x : ℚ) (r j : ℕ) (hj : j < r) :
    (1 - x ^ (j + 1)) ^ 2 * (((1 - x) / (1 + x)) * (1 - (x ^ 2) ^ (r - j))) =
      ((1 - x) / (1 + x)) *
        (((1 - (x ^ 2) ^ (r + 1)) + ((x ^ 2) ^ (j + 1) - (x ^ 2) ^ (r - j))) +
          2 * (x ^ (r + 2 + (r - 1 - j)) - x ^ (j + 1))) := by
  have hexp1 : (x ^ (j + 1)) ^ 2 = (x ^ 2) ^ (j + 1) := by ring
  have hexp2 : x ^ (j + 1) * (x ^ 2) ^ (r - j) = x ^ (r + 2 + (r - 1 - j)) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have hexp3 : (x ^ 2) ^ (j + 1) * (x ^ 2) ^ (r - j) = (x ^ 2) ^ (r + 1) := by
    rw [← pow_add]; congr 1; omega
  linear_combination ((1 - x) / (1 + x)) * (1 - (x ^ 2) ^ (r - j)) * hexp1 +
    2 * ((1 - x) / (1 + x)) * hexp2 - ((1 - x) / (1 + x)) * hexp3

/-- For $x \in \mathbb{Q}$ with $x \neq 1$ and $1 + x \neq 0$, the divided-power exponential
$E_r\bigl((1 - x^\bullet)^2\bigr)$ equals $1$ at $r = 0$ and $\frac{1 - x}{1 + x}(1 - x^{2 r})$
for $r \ge 1$. -/
theorem fockExp_sq_one_sub_pow (x : ℚ) (hx1 : x ≠ 1) (hxneg : 1 + x ≠ 0) (r : ℕ) :
    fockExp (fun m ↦ (1 - x ^ m) ^ 2) r =
      if r = 0 then 1 else ((1 - x) / (1 + x)) * (1 - (x ^ 2) ^ r) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | r
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, fockExp_succ, smul_eq_mul]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1)]
      simp only [Nat.sub_self, fockExp_zero, mul_one]
      have hIcc : Finset.Icc 1 r = (Finset.range r).map ⟨(· + 1), add_left_injective 1⟩ := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        exact ⟨fun hk ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, hjk⟩ ↦ by omega⟩
      rw [hIcc, Finset.sum_map]; simp only [Function.Embedding.coeFn_mk]
      have hcongr : ∀ j ∈ Finset.range r,
          (1 - x ^ (j + 1)) ^ 2 * fockExp (fun k ↦ (1 - x ^ k) ^ 2) (r + 1 - (j + 1)) =
            ((1 - x) / (1 + x)) *
              (((1 - (x ^ 2) ^ (r + 1)) + ((x ^ 2) ^ (j + 1) - (x ^ 2) ^ (r - j))) +
                2 * (x ^ (r + 2 + (r - 1 - j)) - x ^ (j + 1))) := fun j hj ↦ by
        rw [Finset.mem_range] at hj
        rw [ih (r + 1 - (j + 1)) (by omega)]
        simp only [show r + 1 - (j + 1) = r - j by omega, show r - j ≠ 0 by omega, ↓reduceIte]
        exact fockExp_sq_one_sub_pow_term x r j hj
      have hcancel1 : (∑ j ∈ Finset.range r, ((x ^ 2) ^ (j + 1) - (x ^ 2) ^ (r - j))) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_range_reflect (fun j ↦ (x ^ 2) ^ (j + 1)) r,
          sub_eq_zero]; symm
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj; congr 1; omega
      rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_add_distrib, hcancel1, add_zero, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_range_reflect (fun k ↦ x ^ (r + 2 + k)) r]
      exact fockExp_sq_one_sub_pow_step x hx1 hxneg r

end DividedPowerExponentials

/-! ### Normal-ordered vertex-operator modes -/

section NormalOrderedVertexModes

/-- Given raising and lowering endomorphism sequences $E^+, E^- : \mathbb{N} \to
\mathrm{End}_{\mathbb{Q}}(\mathcal{F})$, `FockSpaceHeisenberg.fockVertexTrunc` at mode $k$ and
cutoff $N$ is the truncated normal-ordered vertex-operator mode
$\sum_{d = 0}^N \mathbf{1}_{k \le d} E^+_d E^-_{d - k}$. -/
noncomputable def fockVertexTrunc (Ep En : ℕ → Module.End ℚ FockSpace) (k : ℤ) (N : ℕ) :
    Module.End ℚ FockSpace :=
  ∑ d ∈ Finset.range (N + 1), if k ≤ (d : ℤ) then Ep d * En (d - k).toNat else 0

/-- Definitional equality for `FockSpaceHeisenberg.fockVertexTrunc`. -/
theorem fockVertexTrunc_def (Ep En : ℕ → Module.End ℚ FockSpace) (k : ℤ) (N : ℕ) :
    fockVertexTrunc Ep En k N =
      ∑ d ∈ Finset.range (N + 1), if k ≤ (d : ℤ) then Ep d * En (d - k).toNat else 0 := rfl

/-- At cutoff $N = 0$, `FockSpaceHeisenberg.fockVertexTrunc` retains only the $d = 0$ term when
$k \le 0$ and vanishes for $k > 0$. -/
@[simp, grind =] theorem fockVertexTrunc_zero (Ep En : ℕ → Module.End ℚ FockSpace) (k : ℤ) :
    fockVertexTrunc Ep En k 0 = if k ≤ 0 then Ep 0 * En (-k).toNat else 0 := by
  simp [fockVertexTrunc_def]

/-- Given raising and lowering endomorphism sequences $E^+, E^- : \mathbb{N} \to
\mathrm{End}_{\mathbb{Q}}(\mathcal{F})$, `FockSpaceHeisenberg.fockVertexMode` at mode $k$ is the
normal-ordered vertex-operator mode acting on $f$ at multi-index $\alpha$ via
`FockSpaceHeisenberg.fockVertexTrunc` at truncation bound $\mathrm{wt}(\alpha)$. -/
noncomputable def fockVertexMode (Ep En : ℕ → Module.End ℚ FockSpace) (k : ℤ) :
    Module.End ℚ FockSpace where
  toFun f α := fockVertexTrunc Ep En k (fockWeight α) f α
  map_add' f g := funext fun α ↦ congrFun (map_add (fockVertexTrunc Ep En k (fockWeight α)) f g) α
  map_smul' c f :=
    funext fun α ↦ congrFun (map_smul (fockVertexTrunc Ep En k (fockWeight α)) c f) α

/-- Pointwise evaluation of `FockSpaceHeisenberg.fockVertexMode`. -/
@[simp, grind =] theorem fockVertexMode_apply (Ep En : ℕ → Module.End ℚ FockSpace) (k : ℤ)
    (f : FockSpace) (α : ℕ →₀ ℕ) :
    fockVertexMode Ep En k f α = fockVertexTrunc Ep En k (fockWeight α) f α := rfl

/-- If $E^+_d$ has Fock degree shift $+d$ and $E^-_e$ has shift $-e$, then every truncation
`fockVertexTrunc Ep En k N` has Fock degree shift $k$. -/
theorem hasFockShift_fockVertexTrunc {Ep En : ℕ → Module.End ℚ FockSpace}
    (hEp : ∀ d, HasFockShift (Ep d) (d : ℤ)) (hEn : ∀ e, HasFockShift (En e) (-(e : ℤ)))
    (k : ℤ) (N : ℕ) : HasFockShift (fockVertexTrunc Ep En k N) k := by
  refine HasFockShift.sum _ _ k fun d _ ↦ ?_
  split_ifs with hkd
  · have hsh := (hEp d).mul (hEn (d - k).toNat)
    rwa [show (d : ℤ) + -(((d - k).toNat : ℕ) : ℤ) = k by omega] at hsh
  · exact hasFockShift_zero k

/-- At any multi-index $\alpha$ of weight $\mathrm{wt}(\alpha) \le N$, `fockVertexMode Ep En k`
agrees with `fockVertexTrunc Ep En k N`. -/
theorem fockVertexMode_apply_eq_trunc {Ep En : ℕ → Module.End ℚ FockSpace}
    (hEp : ∀ d, HasFockShift (Ep d) (d : ℤ)) (k : ℤ) (N : ℕ) (f : FockSpace)
    (α : ℕ →₀ ℕ) (hN : fockWeight α ≤ N) :
    fockVertexMode Ep En k f α = fockVertexTrunc Ep En k N f α := by
  simp only [fockVertexMode_apply, fockVertexTrunc_def, LinearMap.sum_apply, Finset.sum_apply]
  symm
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN))]
  intro d hd hnot; rw [Finset.mem_range] at hd hnot
  split_ifs with hkd
  · exact (hEp d).apply_eq_zero _ α (by omega)
  · rfl

/-- Evaluating the Lie bracket $[V_k(E^+, E^-), T]$ with a finite-shift operator $T$ at $\alpha$
stabilizes at any cutoff $C \ge \mathrm{wt}(\alpha) + |\delta|$. -/
theorem lie_fockVertexMode_eq_trunc {Ep En : ℕ → Module.End ℚ FockSpace}
    (hEp : ∀ d, HasFockShift (Ep d) (d : ℤ)) (k : ℤ) {T : Module.End ℚ FockSpace} {δ : ℤ}
    (hT : HasFockShift T δ) (f : FockSpace) (α : ℕ →₀ ℕ)
    (C : ℕ) (hC : fockWeight α + δ.natAbs ≤ C) :
    ⁅fockVertexMode Ep En k, T⁆ f α = ⁅fockVertexTrunc Ep En k C, T⁆ f α := by
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply]
  rw [fockVertexMode_apply_eq_trunc hEp k C (T f) α (by omega)]
  congr 1; symm
  exact hT (fockVertexTrunc Ep En k C f) (fockVertexMode Ep En k f) α fun β _ ↦
    (fockVertexMode_apply_eq_trunc hEp k C f β (by omega)).symm

/-- If $y$ has Fock degree shift $+m$, commutes with $E^+_d$, and satisfies
$[E^-_e, y] = \mathbf{1}_{m \le e} s E^-_{e - m}$, then
$[V_k(E^+, E^-), y] = s V_{k + m}(E^+, E^-)$. -/
theorem lie_fockVertexMode_of_commute_left {Ep En : ℕ → Module.End ℚ FockSpace}
    (hEp : ∀ d, HasFockShift (Ep d) (d : ℤ))
    {y : Module.End ℚ FockSpace} {m : ℕ} (hy : HasFockShift y (m : ℤ)) (s : ℚ)
    (hEpy : ∀ d, Commute (Ep d) y)
    (hEny : ∀ e, ⁅En e, y⁆ = if m ≤ e then s • En (e - m) else 0) (k : ℤ) :
    ⁅fockVertexMode Ep En k, y⁆ = s • fockVertexMode Ep En (k + (m : ℤ)) := by
  ext f α
  set C := fockWeight α + m
  rw [lie_fockVertexMode_eq_trunc hEp k hy f α C (by simp [C]), LinearMap.smul_apply,
    Pi.smul_apply, fockVertexMode_apply_eq_trunc hEp (k + (m : ℤ)) C f α (by omega)]
  have hlie_sum : ⁅fockVertexTrunc Ep En k C, y⁆ = s • fockVertexTrunc Ep En (k + (m : ℤ)) C := by
    rw [fockVertexTrunc_def, fockVertexTrunc_def, sum_lie, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hkd : k ≤ (d : ℤ)
    · have hcomm : ⁅Ep d * En (d - k).toNat, y⁆ = Ep d * ⁅En (d - k).toNat, y⁆ := by
        rw [Ring.lie_def, Ring.lie_def, mul_sub, mul_assoc, ← mul_assoc y, ← (hEpy d).eq, mul_assoc]
      simp only [hkd, ↓reduceIte, hcomm, hEny (d - k).toNat]
      by_cases hkm : k + (m : ℤ) ≤ (d : ℤ)
      · simp [hkm, show m ≤ (d - k).toNat by omega,
          show (d - k).toNat - m = (d - (k + (m : ℤ))).toNat by omega]
      · simp [hkm, show ¬ m ≤ (d - k).toNat by omega]
    · simp [hkd, show ¬ k + (m : ℤ) ≤ (d : ℤ) by omega]
  rw [hlie_sum]; rfl

/-- If $y$ has Fock degree shift $-m$, commutes with $E^-_e$, and satisfies
$[E^+_d, y] = \mathbf{1}_{m \le d} s E^+_{d - m}$, then
$[V_k(E^+, E^-), y] = s V_{k - m}(E^+, E^-)$. -/
theorem lie_fockVertexMode_of_commute_right {Ep En : ℕ → Module.End ℚ FockSpace}
    (hEp : ∀ d, HasFockShift (Ep d) (d : ℤ))
    {y : Module.End ℚ FockSpace} {m : ℕ} (hy : HasFockShift y (-(m : ℤ))) (s : ℚ)
    (hEpy : ∀ d, ⁅Ep d, y⁆ = if m ≤ d then s • Ep (d - m) else 0)
    (hEny : ∀ e, Commute (En e) y) (k : ℤ) :
    ⁅fockVertexMode Ep En k, y⁆ = s • fockVertexMode Ep En (k - (m : ℤ)) := by
  ext f α
  set w := fockWeight α
  rw [lie_fockVertexMode_eq_trunc hEp k hy f α (m + w) (by omega), LinearMap.smul_apply,
    Pi.smul_apply, fockVertexMode_apply]
  have hlie : ⁅fockVertexTrunc Ep En k (m + w), y⁆ = s • fockVertexTrunc Ep En (k - (m : ℤ)) w := by
    rw [fockVertexTrunc_def, fockVertexTrunc_def, sum_lie,
      show m + w + 1 = m + (w + 1) by omega, Finset.sum_range_add]
    have hzero : (∑ d ∈ Finset.range m,
        ⁅if k ≤ (d : ℤ) then Ep d * En (d - k).toNat else 0, y⁆) = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [Finset.mem_range] at hd
      by_cases hkd : k ≤ (d : ℤ)
      · simp only [hkd, ↓reduceIte, Ring.lie_def]
        rw [mul_assoc (Ep d), (hEny (d - k).toNat).eq, ← mul_assoc (Ep d), ← mul_assoc y,
          ← sub_mul, ← Ring.lie_def, hEpy d]
        simp [show ¬ m ≤ d by omega]
      · simp [hkd]
    rw [hzero, zero_add, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d' _ ↦ ?_
    by_cases hk' : k - (m : ℤ) ≤ (d' : ℤ)
    · have hkd' : k ≤ (m : ℤ) + (d' : ℤ) := by omega
      have hsub2' : ((m : ℤ) + (d' : ℤ) - k).toNat = (d' - (k - (m : ℤ))).toNat := by omega
      simp only [Nat.cast_add, hkd', hk', ↓reduceIte, Ring.lie_def]
      rw [mul_assoc (Ep (m + d')), (hEny _).eq, ← mul_assoc (Ep (m + d')), ← mul_assoc y,
        ← sub_mul, ← Ring.lie_def, hEpy (m + d'), hsub2']
      simp [Nat.le_add_right m d']
    · simp [Nat.cast_add, show ¬ k ≤ (m : ℤ) + (d' : ℤ) by omega, hk']
  rw [hlie]; rfl

/-- Non-degeneracy witness for `FockSpaceHeisenberg.fockVertexMode`: on divided-power exponentials
of mode-$1$ raising and lowering operators, the zero mode $V_0$ is non-zero while the mode-$1$
operator vanishes on the vacuum multi-index $0$. -/
theorem exists_fockVertexMode_nondegenerate :
    ∃ Ep En : ℕ → Module.End ℚ FockSpace,
      fockVertexMode Ep En 0 ≠ 0 ∧ fockVertexMode Ep En 1 (fun _ ↦ 1) 0 = 0 := by
  let Ep := fockExp (fun m ↦ if m = 1 then fockRaiseEnd 1 else 0)
  let En := fockExp (fun m ↦ if m = 1 then fockLowerEnd 1 else 0)
  refine ⟨Ep, En, fun h ↦ ?_, by simp [Ep, En]⟩
  have h0 := congr_fun (DFunLike.congr_fun h (fun _ ↦ 1)) 0
  simp [Ep, En] at h0

end NormalOrderedVertexModes

end FockSpaceHeisenberg
