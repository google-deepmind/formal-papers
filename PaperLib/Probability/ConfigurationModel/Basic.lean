module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Configuration Model Foundations

Domain-agnostic Layer 3 formalization of the finite configuration model $\mathbb{CM}(\mathbf{d})$
on a finite vertex type `V` with stub-count sequence `d : V → ℕ`: pairing counts and double
factorials, fixed-point-free involutions with exact sequential-matching decomposition and
prescribed-pair probabilities, stubs, configurations, the erased simple graph with edge-loss
bound, uniform probability `configProb`, and concrete non-vacuity witnesses.

## Main declarations

- `pairingCount`, `pairingCount_pos`, `pairingCount_mul_two_pow_mul_factorial`,
  `pairingCount_eq_factorial_div`, `pairingCount_eq_doubleFactorial`, `cast_pairingCount`,
  `pairingCount_eq_mul_prod_Icc`, `pairingCount_sub_div_pairingCount_eq_inv_prod`,
  `pairingCount_sub_div_pairingCount_le`.
- `FixedPointFreeInvolution`, `FixedPointFreeInvolution.ofFun`,
  `FixedPointFreeInvolution.even_card`, `FixedPointFreeInvolution.card_of_card_eq_two_mul`,
  `FixedPointFreeInvolution.peelEquiv`, `FixedPointFreeInvolution.extendPair`,
  `sum_fixedPointFreeInvolution_eq_sum_partner`, `pairEndpoints`,
  `FixedPointFreeInvolution.card_filter_prescribed_pairs`,
  `FixedPointFreeInvolution.prob_prescribed_pairs_eq`,
  `FixedPointFreeInvolution.prob_prescribed_pairs_le`.
- `degreeSequenceSum`, `Stub`, `card_filter_stub_fst_mem`, `Configuration`,
  `card_configuration_eq_pairingCount`, `Configuration.nonempty_of_even`,
  `Configuration.toSimpleGraph`, `Configuration.degree_toSimpleGraph_le`,
  `Configuration.card_edgeFinset_toSimpleGraph_le`, `Configuration.erasedEdgeLoss`,
  `Configuration.isLostStub`, `Configuration.two_mul_erasedEdgeLoss_le_card_isLostStub`,
  `configProb`, `configProb_nonneg`, `configProb_le_one`, `configProb_compl`, `configProb_mono`,
  `configProb_union_le`, `configProb_biUnion_le`, `configProb_prescribed_pairs_le`,
  `configProb_pair_eq`.
-/

@[expose] public section

namespace ProbabilityTheory.ConfigurationModel

open Finset
open scoped Nat

/-! ### 1. Pairing Counts and Double Factorials -/

/-- Pairing count $\mathcal{F}(2m) = (2m - 1)!! = \frac{(2m)!}{2^m m!}$. -/
def pairingCount : ℕ → ℕ
  | 0 => 1
  | m + 1 => (2 * m + 1) * pairingCount m

@[simp] theorem pairingCount_zero : pairingCount 0 = 1 := rfl

@[simp] theorem pairingCount_succ (m : ℕ) :
    pairingCount (m + 1) = (2 * m + 1) * pairingCount m := rfl

/-- For every $m \in \mathbb{N}$, $\mathcal{F}(2m) > 0$. -/
theorem pairingCount_pos (m : ℕ) : 0 < pairingCount m := by
  induction m with
  | zero => exact Nat.zero_lt_one
  | succ m ih => exact Nat.mul_pos (Nat.succ_pos _) ih

/-- Fundamental factorial identity $\mathcal{F}(2m) \cdot 2^m m! = (2m)!$. -/
theorem pairingCount_mul_two_pow_mul_factorial (m : ℕ) :
    pairingCount m * (2 ^ m * m.factorial) = (2 * m).factorial := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pairingCount_succ, pow_succ, Nat.factorial_succ,
      show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m)]
    calc (2 * m + 1) * pairingCount m * (2 ^ m * 2 * ((m + 1) * m.factorial))
        = (2 * m + 1 + 1) * (2 * m + 1) * (pairingCount m * (2 ^ m * m.factorial)) := by ring
      _ = (2 * m + 1 + 1) * ((2 * m + 1) * (2 * m).factorial) := by rw [ih, mul_assoc]

/-- Exact integer division formula $\mathcal{F}(2m) = \frac{(2m)!}{2^m m!}$. -/
theorem pairingCount_eq_factorial_div (m : ℕ) :
    pairingCount m = (2 * m).factorial / (2 ^ m * m.factorial) := by
  rw [← pairingCount_mul_two_pow_mul_factorial m,
    Nat.mul_div_cancel _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.factorial_pos m))]

/-- Double factorial representation $\mathcal{F}(2m) = (2m - 1)!!$. -/
theorem pairingCount_eq_doubleFactorial (m : ℕ) : pairingCount m = (2 * m - 1)‼ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pairingCount_succ, show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.doubleFactorial_add_one]
    rcases m with _ | m <;> [rfl; rw [ih, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]]

/-- Real-cast identity $\mathcal{F}(2m) = \frac{(2m)!}{2^m m!}$. -/
theorem cast_pairingCount (m : ℕ) :
    (pairingCount m : ℝ) = ((2 * m).factorial : ℝ) / ((2 : ℝ) ^ m * (m.factorial : ℝ)) := by
  rw [eq_div_iff (by positivity : (2 : ℝ) ^ m * (m.factorial : ℝ) ≠ 0)]
  exact_mod_cast pairingCount_mul_two_pow_mul_factorial m

/-- Falling odd-factor product identity
$\mathcal{F}(2m) = \mathcal{F}(2m - 2x) \prod_{i=1}^{x} (2m - 2i + 1)$ for $x \le m$. -/
theorem pairingCount_eq_mul_prod_Icc {m x : ℕ} (hx : x ≤ m) :
    pairingCount m = pairingCount (m - x) * ∏ i ∈ Finset.Icc 1 x, (2 * m - 2 * i + 1) := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ x + 1), ih (Nat.le_of_succ_le hx),
      show m - x = (m - (x + 1)) + 1 by omega, pairingCount_succ,
      show 2 * (m - (x + 1)) + 1 = 2 * m - 2 * (x + 1) + 1 by omega]; ring

/-- Exact pairing ratio identity for $x \le m$. -/
theorem pairingCount_sub_div_pairingCount_eq_inv_prod {m x : ℕ} (hx : x ≤ m) :
    (pairingCount (m - x) : ℝ) / (pairingCount m : ℝ) =
      (∏ i ∈ Finset.Icc 1 x, (2 * (m : ℝ) - 2 * (i : ℝ) + 1))⁻¹ := by
  have hprod_cast : ((∏ i ∈ Finset.Icc 1 x, (2 * m - 2 * i + 1) : ℕ) : ℝ) =
      ∏ i ∈ Finset.Icc 1 x, (2 * (m : ℝ) - 2 * (i : ℝ) + 1) := by
    rw [Nat.cast_prod]; refine Finset.prod_congr rfl fun i hi ↦ ?_
    have him : 2 * i ≤ 2 * m := by have := (Finset.mem_Icc.mp hi).2; omega
    rw [Nat.cast_add, Nat.cast_sub him, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hnat : (pairingCount m : ℝ) =
      (pairingCount (m - x) : ℝ) * ∏ i ∈ Finset.Icc 1 x, (2 * (m : ℝ) - 2 * (i : ℝ) + 1) := by
    rw [← hprod_cast]; exact_mod_cast pairingCount_eq_mul_prod_Icc hx
  rw [hnat, div_mul_eq_div_div,
    div_self (Nat.cast_ne_zero.mpr (pairingCount_pos (m - x)).ne'), one_div]

/-- Upper bound $\frac{\mathcal{F}(2m - 2x)}{\mathcal{F}(2m)} \le (2m - 2x + 1)^{-x}$ for
$x \le m$. -/
theorem pairingCount_sub_div_pairingCount_le {m x : ℕ} (hx : x ≤ m) :
    (pairingCount (m - x) : ℝ) / (pairingCount m : ℝ) ≤
      ((2 * (m : ℝ) - 2 * (x : ℝ) + 1) ^ x)⁻¹ := by
  rw [pairingCount_sub_div_pairingCount_eq_inv_prod hx]
  have hbase_pos : 0 < 2 * (m : ℝ) - 2 * (x : ℝ) + 1 := by
    have : (x : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hx; linarith
  refine inv_anti₀ (pow_pos hbase_pos x) ?_
  calc (2 * (m : ℝ) - 2 * (x : ℝ) + 1) ^ x
      = ∏ _i ∈ Finset.Icc 1 x, (2 * (m : ℝ) - 2 * (x : ℝ) + 1) := by rw [Finset.prod_const]; simp
    _ ≤ ∏ i ∈ Finset.Icc 1 x, (2 * (m : ℝ) - 2 * (i : ℝ) + 1) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ hbase_pos.le) fun i hi ↦ ?_
      have : (i : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hi).2; linarith

/-! ### 2. Fixed-Point-Free Involutions -/

/-- A **fixed-point-free involution** on $\alpha$: a bijection $\pi : \alpha \simeq \alpha$ with
$\pi(\pi(x)) = x$ and $\pi(x) \ne x$ for all $x \in \alpha$. -/
structure FixedPointFreeInvolution (α : Type*) where
  /-- The underlying bijection on $\alpha$. -/
  toEquiv : α ≃ α
  /-- Applying the involution twice returns the original element. -/
  involutive : ∀ x : α, toEquiv (toEquiv x) = x
  /-- No element is fixed by the involution. -/
  no_fixed_point : ∀ x : α, toEquiv x ≠ x

namespace FixedPointFreeInvolution

variable {α : Type*}

/-- Coercion of a `FixedPointFreeInvolution` to its underlying function via `FunLike`. -/
instance instFunLike : FunLike (FixedPointFreeInvolution α) α α where
  coe σ := σ.toEquiv
  coe_injective σ τ h := by cases σ; cases τ; congr; exact Equiv.coe_fn_injective h

@[ext] theorem ext {σ τ : FixedPointFreeInvolution α} (h : ∀ x : α, σ x = τ x) : σ = τ :=
  DFunLike.ext σ τ h

@[simp] theorem toEquiv_apply (σ : FixedPointFreeInvolution α) (x : α) : σ.toEquiv x = σ x := rfl

@[simp] theorem apply_apply (σ : FixedPointFreeInvolution α) (x : α) : σ (σ x) = x :=
  σ.involutive x

@[simp] theorem toEquiv_symm_apply (σ : FixedPointFreeInvolution α) (x : α) :
    σ.toEquiv.symm x = σ x := by
  calc σ.toEquiv.symm x = σ.toEquiv.symm (σ.toEquiv (σ.toEquiv x)) := by rw [σ.involutive]
    _ = σ x := σ.toEquiv.symm_apply_apply (σ.toEquiv x)

theorem apply_ne_self (σ : FixedPointFreeInvolution α) (x : α) : σ x ≠ x := σ.no_fixed_point x

theorem apply_eq_iff (σ : FixedPointFreeInvolution α) {x y : α} : σ x = y ↔ σ y = x :=
  ⟨fun h ↦ by rw [← h, σ.apply_apply], fun h ↦ by rw [← h, σ.apply_apply]⟩

theorem injective (σ : FixedPointFreeInvolution α) : Function.Injective σ := σ.toEquiv.injective

/-- Construct a `FixedPointFreeInvolution` from an involutive, fixed-point-free function. -/
def ofFun (f : α → α) (hinv : ∀ x, f (f x) = x) (hfp : ∀ x, f x ≠ x) :
    FixedPointFreeInvolution α where
  toEquiv := ⟨f, f, hinv, hinv⟩
  involutive := hinv
  no_fixed_point := hfp

@[simp] theorem ofFun_apply (f : α → α) (hinv : ∀ x, f (f x) = x) (hfp : ∀ x, f x ≠ x) (x : α) :
    ofFun f hinv hfp x = f x := rfl

instance instDecidableEq [Fintype α] [DecidableEq α] :
    DecidableEq (FixedPointFreeInvolution α) :=
  fun σ τ ↦ decidable_of_iff (∀ x : α, σ x = τ x) FixedPointFreeInvolution.ext_iff.symm

instance instFintype [Fintype α] [DecidableEq α] : Fintype (FixedPointFreeInvolution α) :=
  Fintype.ofEquiv {f : α → α // (∀ x, f (f x) = x) ∧ (∀ x, f x ≠ x)}
    { toFun := fun ⟨f, h1, h2⟩ ↦ ofFun f h1 h2
      invFun := fun σ ↦ ⟨σ, σ.apply_apply, σ.apply_ne_self⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun _ ↦ ext fun _ ↦ rfl }

instance instUniqueOfIsEmpty [IsEmpty α] : Unique (FixedPointFreeInvolution α) where
  default := ofFun isEmptyElim isEmptyElim isEmptyElim
  uniq _ := ext fun x ↦ isEmptyElim x

/-- Extend a fixed-point-free involution $\tau$ on $\alpha \setminus \{a, b\}$ to $\alpha$ by
pairing $a$ with $b$. -/
def extendPair [DecidableEq α] (a b : α) (hab : b ≠ a)
    (τ : FixedPointFreeInvolution {x : α // x ≠ a ∧ x ≠ b}) : FixedPointFreeInvolution α :=
  ofFun (fun x ↦ if hxa : x = a then b else if hxb : x = b then a else (τ ⟨x, hxa, hxb⟩).val)
    (fun x ↦ by
      by_cases hxa : x = a
      · rw [hxa]; simp [hab]
      · by_cases hxb : x = b
        · rw [hxb]; simp [hab]
        · simp [hxa, hxb, (τ ⟨x, hxa, hxb⟩).property.1, (τ ⟨x, hxa, hxb⟩).property.2])
    (fun x ↦ by
      by_cases hxa : x = a
      · simp only [hxa, ↓reduceDIte]; exact hab
      · by_cases hxb : x = b
        · simp only [hxb, ↓reduceDIte]
          exact fun h ↦ hab (by rw [← h]; split_ifs with hba <;> simp [hba])
        · simp only [hxa, hxb, ↓reduceDIte]
          exact fun h ↦ τ.apply_ne_self ⟨x, hxa, hxb⟩ (Subtype.ext h))

@[simp] theorem extendPair_apply_left [DecidableEq α] (a b : α) (hab : b ≠ a)
    (τ : FixedPointFreeInvolution {x : α // x ≠ a ∧ x ≠ b}) : extendPair a b hab τ a = b := by
  simp [extendPair]

@[simp] theorem extendPair_apply_right [DecidableEq α] (a b : α) (hab : b ≠ a)
    (τ : FixedPointFreeInvolution {x : α // x ≠ a ∧ x ≠ b}) : extendPair a b hab τ b = a := by
  simp [extendPair, hab]

@[simp] theorem extendPair_apply_of_ne [DecidableEq α] (a b : α) (hab : b ≠ a)
    (τ : FixedPointFreeInvolution {x : α // x ≠ a ∧ x ≠ b})
    {x : α} (hx : x ≠ a ∧ x ≠ b) : extendPair a b hab τ x = (τ ⟨x, hx⟩).val := by
  simp [extendPair, hx.1, hx.2]

/-- Peeling equivalence decomposing a fixed-point-free involution on $\alpha$ into the partner
$b \ne a_0$ of $a_0$ and a fixed-point-free involution on $\alpha \setminus \{a_0, b\}$. -/
def peelEquiv [DecidableEq α] (a₀ : α) :
    FixedPointFreeInvolution α ≃
      Σ b : {x : α // x ≠ a₀}, FixedPointFreeInvolution {x : α // x ≠ a₀ ∧ x ≠ b.val} where
  toFun σ := ⟨⟨σ a₀, σ.apply_ne_self a₀⟩,
    ofFun (fun x ↦ ⟨σ x.val, ⟨fun h ↦ x.property.2 (σ.apply_eq_iff.mp h).symm,
        fun h ↦ x.property.1 (σ.injective h)⟩⟩)
      (fun x ↦ Subtype.ext (σ.apply_apply x.val))
      (fun x h ↦ σ.apply_ne_self x.val (congrArg Subtype.val h))⟩
  invFun := fun ⟨b, τ⟩ ↦ extendPair a₀ b.val b.property τ
  left_inv σ := by
    ext x; by_cases hx0 : x = a₀
    · subst hx0; simp
    · by_cases hxb : x = σ a₀
      · subst hxb; simp [σ.apply_apply]
      · simp [hx0, hxb]
  right_inv := fun ⟨b, τ⟩ ↦ by
    refine Sigma.ext (Subtype.ext (by simp)) ?_
    have hheq : ∀ {P Q : α → Prop} (hPQ : P = Q)
        (σ₁ : FixedPointFreeInvolution {x : α // P x})
        (σ₂ : FixedPointFreeInvolution {x : α // Q x}),
        (∀ x hxP hxQ, (σ₁ ⟨x, hxP⟩).val = (σ₂ ⟨x, hxQ⟩).val) → σ₁ ≍ σ₂ := by
      intro P Q hPQ σ₁ σ₂ hval; subst hPQ
      exact heq_of_eq (ext fun ⟨x, hx⟩ ↦ Subtype.ext (hval x hx hx))
    refine hheq (by simp) _ _ fun x hxP hxQ ↦ ?_
    simp only [ofFun_apply]; exact extendPair_apply_of_ne a₀ b.val b.property τ hxQ

@[simp] theorem peelEquiv_symm_apply [DecidableEq α] (a₀ : α)
    (b : {x : α // x ≠ a₀}) (τ : FixedPointFreeInvolution {x : α // x ≠ a₀ ∧ x ≠ b.val}) :
    (peelEquiv a₀).symm ⟨b, τ⟩ = extendPair a₀ b.val b.property τ := rfl

private theorem card_subtype_ne [Fintype α] [DecidableEq α] (a₀ : α) :
    Fintype.card {x : α // x ≠ a₀} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- Cardinality of $\alpha \setminus \{a_0, b\}$. -/
theorem card_compl_pair [Fintype α] [DecidableEq α] (a₀ : α) (b : {x : α // x ≠ a₀}) :
    Fintype.card {x : α // x ≠ a₀ ∧ x ≠ b.val} = Fintype.card α - 2 := by
  rw [Fintype.card_congr
      ({ toFun := fun ⟨x, hx0, hxb⟩ ↦ ⟨⟨x, hx0⟩, fun h ↦ hxb (congrArg Subtype.val h)⟩
         invFun := fun ⟨⟨x, hx0⟩, hxb⟩ ↦ ⟨x, hx0, fun h ↦ hxb (Subtype.ext h)⟩
         left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl } :
        {x : α // x ≠ a₀ ∧ x ≠ b.val} ≃ {y : {x : α // x ≠ a₀} // y ≠ b}),
    card_subtype_ne, card_subtype_ne, Nat.sub_sub]

/-- On any finite type $\alpha$ of size $2m$, the number of fixed-point-free involutions equals
$\mathcal{F}(2m)$. -/
theorem card_of_card_eq_two_mul (m : ℕ) {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 2 * m) :
    Fintype.card (FixedPointFreeInvolution α) = pairingCount m := by
  induction m generalizing α with
  | zero =>
    have hempty : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
    exact @Fintype.card_unique (FixedPointFreeInvolution α) (@instUniqueOfIsEmpty α hempty) _
  | succ m ih =>
    obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
    rw [Fintype.card_congr (peelEquiv a₀), Fintype.card_sigma]
    simp_rw [show ∀ b : {x : α // x ≠ a₀},
        Fintype.card (FixedPointFreeInvolution {x : α // x ≠ a₀ ∧ x ≠ b.val}) = pairingCount m from
        fun b ↦ ih (by rw [card_compl_pair, hcard]; omega),
      sum_const, card_univ, smul_eq_mul, card_subtype_ne, hcard]
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, pairingCount_succ]

/-- Any finite type admitting a fixed-point-free involution has even cardinality. -/
theorem even_card [Fintype α] (σ : FixedPointFreeInvolution α) : Even (Fintype.card α) := by
  classical
  revert σ
  suffices h : ∀ n, Fintype.card α = n → FixedPointFreeInvolution α → Even n from
    h (Fintype.card α) rfl
  intro n; induction n using Nat.strong_induction_on generalizing α with
  | ind n ih =>
    intro hn τ; rcases eq_or_ne n 0 with rfl | hne
    · exact Even.zero
    · obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
      let p := peelEquiv a₀ τ
      have hge : 2 ≤ n := by
        have := Fintype.card_pos_iff.mpr ⟨p.1⟩; rw [card_subtype_ne, hn] at this; omega
      obtain ⟨k, hk⟩ := ih (n - 2) (by omega) (by rw [card_compl_pair, hn]) p.2
      exact ⟨k + 1, by omega⟩

end FixedPointFreeInvolution

/-- Exact sequential-matching sum decomposition over partners $b \in \mathrm{univ} \setminus \{a\}$
and remaining involutions $\tau$ on $\alpha \setminus \{a, b\}$. -/
theorem sum_fixedPointFreeInvolution_eq_sum_partner {α M : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid M] (a : α) (f : FixedPointFreeInvolution α → M) :
    ∑ σ : FixedPointFreeInvolution α, f σ =
      ∑ b ∈ (Finset.univ.erase a).attach,
        ∑ τ : FixedPointFreeInvolution {x : α // x ≠ a ∧ x ≠ b.val},
          f (FixedPointFreeInvolution.extendPair a b.val (Finset.ne_of_mem_erase b.property) τ)
            := by
  have h1 : ∑ σ : FixedPointFreeInvolution α, f σ =
      ∑ b : {x : α // x ≠ a}, ∑ τ : FixedPointFreeInvolution {x : α // x ≠ a ∧ x ≠ b.val},
        f (FixedPointFreeInvolution.extendPair a b.val b.property τ) := by
    rw [← (Fintype.sum_equiv (FixedPointFreeInvolution.peelEquiv a) (fun σ ↦ f σ)
      (fun p ↦ f ((FixedPointFreeInvolution.peelEquiv a).symm p)) (fun σ ↦ by simp)).symm,
      Fintype.sum_sigma]; rfl
  have h2 : ∑ b : {x : α // x ≠ a},
      ∑ τ : FixedPointFreeInvolution {x : α // x ≠ a ∧ x ≠ b.val},
        f (FixedPointFreeInvolution.extendPair a b.val b.property τ) =
      ∑ b : ↥(Finset.univ.erase a),
        ∑ τ : FixedPointFreeInvolution {x : α // x ≠ a ∧ x ≠ b.val},
          f (FixedPointFreeInvolution.extendPair a b.val (Finset.ne_of_mem_erase b.property) τ) :=
    Fintype.sum_equiv
      ({ toFun := fun b ↦ ⟨b.val, Finset.mem_erase.mpr ⟨b.property, Finset.mem_univ _⟩⟩
         invFun := fun b ↦ ⟨b.val, Finset.ne_of_mem_erase b.property⟩
         left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl } :
        {x : α // x ≠ a} ≃ ↥(Finset.univ.erase a)) _ _ fun ⟨_, _⟩ ↦ rfl
  rw [h1, h2, Finset.univ_eq_attach]

/-! ### Prescribed-Pairs Restriction Counting -/

/-- Combined endpoint map $\iota \oplus \iota \to \alpha$. -/
def pairEndpoints {ι α : Type*} (f : ι → α × α) : ι ⊕ ι → α :=
  Sum.elim (fun i ↦ (f i).1) (fun i ↦ (f i).2)

theorem pairEndpoints_def {ι α : Type*} (f : ι → α × α) :
    pairEndpoints f = Sum.elim (fun i ↦ (f i).1) (fun i ↦ (f i).2) := rfl

@[simp] theorem pairEndpoints_inl {ι α : Type*} (f : ι → α × α) (i : ι) :
    pairEndpoints f (Sum.inl i) = (f i).1 := rfl

@[simp] theorem pairEndpoints_inr {ι α : Type*} (f : ι → α × α) (i : ι) :
    pairEndpoints f (Sum.inr i) = (f i).2 := rfl

/-- Characterization of pairwise distinct endpoints for $f : \iota \to \alpha \times \alpha$. -/
theorem injective_pairEndpoints_iff {ι α : Type*} (f : ι → α × α) :
    Function.Injective (pairEndpoints f) ↔ Function.Injective (fun i ↦ (f i).1) ∧
      Function.Injective (fun i ↦ (f i).2) ∧ ∀ i j : ι, (f i).1 ≠ (f j).2 := by
  refine ⟨fun hf ↦ ⟨fun _ _ h ↦ Sum.inl.inj (hf h), fun _ _ h ↦ Sum.inr.inj (hf h),
      fun _ _ h ↦ Sum.inl_ne_inr (hf h)⟩, ?_⟩
  rintro ⟨h1, h2, h12⟩ (i | i) (j | j) hxy <;>
    first | exact congrArg Sum.inl (h1 hxy) | exact (h12 i j hxy).elim |
      exact (h12 j i hxy.symm).elim | exact congrArg Sum.inr (h2 hxy)

namespace FixedPointFreeInvolution

section PrescribedPairs

variable {ι α : Type*}

/-- Bijection between fixed-point-free involutions extending pairwise disjoint prescribed pairs
$f : \iota \to \alpha \times \alpha$ and fixed-point-free involutions on the complement. -/
noncomputable def restrictPrescribedEquiv [Fintype ι] [DecidableEq α]
    (f : ι → α × α) (hf : Function.Injective (pairEndpoints f)) :
    {σ : FixedPointFreeInvolution α // ∀ i : ι, σ (f i).1 = (f i).2} ≃
      FixedPointFreeInvolution {a : α // ∀ i : ι, a ≠ (f i).1 ∧ a ≠ (f i).2} where
  toFun := fun ⟨σ, hσ⟩ ↦
    ofFun (fun a ↦ ⟨σ a.val, fun i ↦
        ⟨fun h ↦ (a.property i).2 (by rw [← hσ i, ← h, σ.apply_apply]),
         fun h ↦ (a.property i).1 (σ.injective (h.trans (hσ i).symm))⟩⟩)
      (fun a ↦ Subtype.ext (σ.apply_apply a.val))
      (fun a h ↦ σ.apply_ne_self a.val (congrArg Subtype.val h))
  invFun τ :=
    let g : α → α := fun a ↦
      if h1 : ∃ i : ι, a = (f i).1 then (f h1.choose).2
      else if h2 : ∃ i : ι, a = (f i).2 then (f h2.choose).1
      else (τ ⟨a, fun i ↦ ⟨fun h ↦ h1 ⟨i, h⟩, fun h ↦ h2 ⟨i, h⟩⟩⟩).val
    have ⟨hf1, hf2, hf12⟩ := (injective_pairEndpoints_iff f).mp hf
    have hg1 : ∀ i, g (f i).1 = (f i).2 := fun i ↦ by
      have h1 : ∃ j, (f i).1 = (f j).1 := ⟨i, rfl⟩
      simp only [g, h1, ↓reduceDIte]; rw [hf1 h1.choose_spec.symm]
    have hg2 : ∀ i, g (f i).2 = (f i).1 := fun i ↦ by
      have h1 : ¬ ∃ j, (f i).2 = (f j).1 := fun ⟨j, hj⟩ ↦ hf12 j i hj.symm
      have h2 : ∃ j, (f i).2 = (f j).2 := ⟨i, rfl⟩
      simp only [g, h1, h2, ↓reduceDIte]; rw [hf2 h2.choose_spec.symm]
    have hg3 : ∀ a ha, g a = (τ ⟨a, ha⟩).val := fun a ha ↦ by
      simp only [g, show ¬ ∃ i, a = (f i).1 from fun ⟨i, hi⟩ ↦ (ha i).1 hi,
        show ¬ ∃ i, a = (f i).2 from fun ⟨i, hi⟩ ↦ (ha i).2 hi, ↓reduceDIte]
    ⟨ofFun g (fun a ↦ by
        by_cases h1 : ∃ i, a = (f i).1
        · obtain ⟨i, rfl⟩ := h1; rw [hg1, hg2]
        · by_cases h2 : ∃ i, a = (f i).2
          · obtain ⟨i, rfl⟩ := h2; rw [hg2, hg1]
          · have ha : ∀ i, a ≠ (f i).1 ∧ a ≠ (f i).2 :=
              fun i ↦ ⟨fun h ↦ h1 ⟨i, h⟩, fun h ↦ h2 ⟨i, h⟩⟩
            rw [hg3 a ha, hg3 _ (τ ⟨a, ha⟩).property]; exact congrArg Subtype.val (τ.apply_apply ⟨a,
              ha⟩))
      (fun a ↦ by
        by_cases h1 : ∃ i, a = (f i).1
        · obtain ⟨i, rfl⟩ := h1; rw [hg1]; exact (hf12 i i).symm
        · by_cases h2 : ∃ i, a = (f i).2
          · obtain ⟨i, rfl⟩ := h2; rw [hg2]; exact hf12 i i
          · have ha : ∀ i, a ≠ (f i).1 ∧ a ≠ (f i).2 :=
              fun i ↦ ⟨fun h ↦ h1 ⟨i, h⟩, fun h ↦ h2 ⟨i, h⟩⟩
            rw [hg3 a ha]; exact fun h ↦ τ.apply_ne_self ⟨a, ha⟩ (Subtype.ext h)), hg1⟩
  left_inv := fun ⟨σ, hσ⟩ ↦ by
    apply Subtype.ext; ext a; simp only [ofFun_apply]
    obtain ⟨hf1, hf2, _⟩ := (injective_pairEndpoints_iff f).mp hf
    by_cases h1 : ∃ i, a = (f i).1
    · rcases h1 with ⟨i, rfl⟩; have h1' : ∃ j, (f i).1 = (f j).1 := ⟨i, rfl⟩
      simp only [h1', ↓reduceDIte]; rw [hf1 h1'.choose_spec.symm, hσ i]
    · by_cases h2 : ∃ i, a = (f i).2
      · rcases h2 with ⟨i, rfl⟩; have h2' : ∃ j, (f i).2 = (f j).2 := ⟨i, rfl⟩
        simp only [h1, h2', ↓reduceDIte]; rw [hf2 h2'.choose_spec.symm, ← hσ i, σ.apply_apply]
      · simp [h1, h2]
  right_inv τ := by
    ext ⟨a, ha⟩
    simp [show ¬ ∃ i, a = (f i).1 from fun ⟨i, hi⟩ ↦ (ha i).1 hi,
      show ¬ ∃ i, a = (f i).2 from fun ⟨i, hi⟩ ↦ (ha i).2 hi]

private theorem card_compl_prescribed [Fintype ι] [Fintype α] [DecidableEq α]
    (f : ι → α × α) (hf : Function.Injective (pairEndpoints f)) :
    Fintype.card {a : α // ∀ i : ι, a ≠ (f i).1 ∧ a ≠ (f i).2} =
      Fintype.card α - 2 * Fintype.card ι := by
  have heq : {a : α // ∀ i : ι, a ≠ (f i).1 ∧ a ≠ (f i).2} ≃
      {a : α // a ∉ Finset.univ.image (pairEndpoints f)} :=
    { toFun := fun ⟨a, ha⟩ ↦ ⟨a, by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        rintro (i | i) hi <;> [exact (ha i).1 hi.symm; exact (ha i).2 hi.symm]⟩
      invFun := fun ⟨a, ha⟩ ↦ ⟨a, fun i ↦
        ⟨fun h ↦ ha (Finset.mem_image.mpr ⟨Sum.inl i, Finset.mem_univ _, h.symm⟩),
         fun h ↦ ha (Finset.mem_image.mpr ⟨Sum.inr i, Finset.mem_univ _, h.symm⟩)⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_subtype_compl, Fintype.card_coe,
    Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_sum, two_mul]

/-- Exact prescribed-pairs counting lemma: $\mathcal{F}(2(m - |\iota|))$ involutions extend
$|\iota| \le m$ pairwise disjoint prescribed pairs. -/
theorem card_filter_prescribed_pairs [Fintype ι] [Fintype α] [DecidableEq α]
    {m : ℕ} (hcard : Fintype.card α = 2 * m) (hx : Fintype.card ι ≤ m)
    (f : ι → α × α) (hf : Function.Injective (pairEndpoints f)) :
    #(Finset.univ.filter (fun σ : FixedPointFreeInvolution α ↦ ∀ i : ι, σ (f i).1 = (f i).2)) =
      pairingCount (m - Fintype.card ι) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (restrictPrescribedEquiv f hf)]
  exact card_of_card_eq_two_mul _ (by rw [card_compl_prescribed f hf, hcard]; omega)

/-- Exact uniform probability of containing $|\iota| \le m$ pairwise disjoint prescribed pairs. -/
theorem prob_prescribed_pairs_eq [Fintype ι] [Fintype α] [DecidableEq α]
    {m : ℕ} (hcard : Fintype.card α = 2 * m) (hx : Fintype.card ι ≤ m)
    (f : ι → α × α) (hf : Function.Injective (pairEndpoints f)) :
    (#(Finset.univ.filter (fun σ : FixedPointFreeInvolution α ↦
        ∀ i : ι, σ (f i).1 = (f i).2)) : ℝ) /
      (Fintype.card (FixedPointFreeInvolution α) : ℝ) =
      (∏ i ∈ Finset.Icc 1 (Fintype.card ι), (2 * (m : ℝ) - 2 * (i : ℝ) + 1))⁻¹ := by
  rw [card_filter_prescribed_pairs hcard hx f hf, card_of_card_eq_two_mul m hcard]
  exact pairingCount_sub_div_pairingCount_eq_inv_prod hx

/-- Upper bound $(2m - 2|\iota| + 1)^{-|\iota|}$ on the probability of $|\iota| \le m$ pairwise
disjoint prescribed pairs. -/
theorem prob_prescribed_pairs_le [Fintype ι] [Fintype α] [DecidableEq α]
    {m : ℕ} (hcard : Fintype.card α = 2 * m) (hx : Fintype.card ι ≤ m)
    (f : ι → α × α) (hf : Function.Injective (pairEndpoints f)) :
    (#(Finset.univ.filter (fun σ : FixedPointFreeInvolution α ↦
        ∀ i : ι, σ (f i).1 = (f i).2)) : ℝ) /
      (Fintype.card (FixedPointFreeInvolution α) : ℝ) ≤
      ((2 * (m : ℝ) - 2 * (Fintype.card ι : ℝ) + 1) ^ (Fintype.card ι))⁻¹ := by
  rw [card_filter_prescribed_pairs hcard hx f hf, card_of_card_eq_two_mul m hcard]
  exact pairingCount_sub_div_pairingCount_le hx

end PrescribedPairs

end FixedPointFreeInvolution

/-! ### 3. Stubs, Configurations, Erased Simple Graph, and Uniform Probability -/

/-- Total stub count (sum of degrees) $\sum_{v \in V} d(v)$. -/
def degreeSequenceSum {V : Type*} [Fintype V] (d : V → ℕ) : ℕ := ∑ v : V, d v

theorem degreeSequenceSum_def {V : Type*} [Fintype V] (d : V → ℕ) :
    degreeSequenceSum d = ∑ v : V, d v := rfl

theorem degreeSequenceSum_nonneg {V : Type*} [Fintype V] (d : V → ℕ) :
    0 ≤ degreeSequenceSum d := Nat.zero_le _

/-- A **stub** (half-edge) for stub-count sequence $\mathbf{d} : V \to \mathbb{N}$. -/
abbrev Stub {V : Type*} (d : V → ℕ) : Type _ := Σ v : V, Fin (d v)

/-- The total number of stubs in $\mathbb{CM}(\mathbf{d})$ equals `degreeSequenceSum d`. -/
theorem card_stub {V : Type*} [Fintype V] (d : V → ℕ) :
    Fintype.card (Stub d) = degreeSequenceSum d := by simp [Stub, degreeSequenceSum]

/-- Number of stubs belonging to vertices in `S`. -/
theorem card_filter_stub_fst_mem {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℕ) (S : Finset V) :
    #(Finset.univ.filter (fun x : Stub d ↦ x.1 ∈ S)) = ∑ v ∈ S, d v := by
  have hpart : Finset.univ.filter (fun x : Stub d ↦ x.1 ∈ S) =
      S.biUnion (fun v ↦ Finset.univ.image (fun s : Fin (d v) ↦ (⟨v, s⟩ : Stub d))) := by
    ext ⟨v, s⟩; simp
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2),
      Finset.card_univ, Fintype.card_fin]
  · intro v₁ _ v₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨_, _⟩ h1 h2
    obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
    exact hne ((congrArg Sigma.fst h1').trans (congrArg Sigma.fst h2').symm)

/-- A **configuration** $C \in \mathbb{CM}(\mathbf{d})$ is a fixed-point-free involution on
`Stub d`. -/
abbrev Configuration {V : Type*} (d : V → ℕ) : Type _ := FixedPointFreeInvolution (Stub d)

/-- When $\sum_{v \in V} d(v) = 2m$, $|\mathbb{CM}(\mathbf{d})| = \mathcal{F}(2m)$. -/
theorem card_configuration_eq_pairingCount {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} {m : ℕ} (hd : degreeSequenceSum d = 2 * m) :
    Fintype.card (Configuration d) = pairingCount m :=
  FixedPointFreeInvolution.card_of_card_eq_two_mul m (by rw [card_stub, hd])

namespace Configuration

variable {V : Type*} {d : V → ℕ}

/-- Whenever $\sum_{v \in V} d(v)$ is even, $\mathbb{CM}(\mathbf{d})$ is nonempty. -/
theorem nonempty_of_even [Fintype V] (hd : Even (degreeSequenceSum d)) :
    Nonempty (Configuration d) := by
  classical
  obtain ⟨m, hm⟩ := hd; rw [← two_mul] at hm
  rw [← Fintype.card_pos_iff, card_configuration_eq_pairingCount hm]; exact pairingCount_pos m

/-- The erased simple graph $G(C)$ of $C \in \mathbb{CM}(\mathbf{d})$: distinct vertices
$u \ne v$ are adjacent iff some stub of $u$ is paired with a stub of $v$. -/
def toSimpleGraph (C : Configuration d) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ s : Fin (d u), (C ⟨u, s⟩).1 = v
  symm := ⟨fun _ _ ↦ by
    rintro ⟨huv, s, rfl⟩
    exact ⟨huv.symm, (C ⟨_, s⟩).2, congrArg Sigma.fst (C.apply_apply ⟨_, s⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp] theorem toSimpleGraph_adj (C : Configuration d) (u v : V) :
    (toSimpleGraph C).Adj u v ↔ u ≠ v ∧ ∃ s : Fin (d u), (C ⟨u, s⟩).1 = v := Iff.rfl

instance instDecidableRelToSimpleGraphAdj [DecidableEq V] (C : Configuration d) :
    DecidableRel (toSimpleGraph C).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ ∃ s : Fin (d u), (C ⟨u, s⟩).1 = v)
    (toSimpleGraph_adj C u v).symm

/-- Every vertex $v$ has degree at most $d(v)$ in the erased graph $G(C)$. -/
theorem degree_toSimpleGraph_le [Fintype V] [DecidableEq V] (C : Configuration d) (v : V) :
    (toSimpleGraph C).degree v ≤ d v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (toSimpleGraph C).neighborFinset v ⊆
      Finset.univ.image (fun s : Fin (d v) ↦ (C ⟨v, s⟩).1) := by
    intro w hw
    obtain ⟨_, s, hs⟩ := (toSimpleGraph_adj C v w).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
    exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs⟩
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_image_le).trans (by rw [Finset.card_univ, Fintype.card_fin]))

/-- Twice the number of edges of $G(C)$ is at most $\sum_{v \in V} d(v)$. -/
theorem card_edgeFinset_toSimpleGraph_le [Fintype V] [DecidableEq V] (C : Configuration d) :
    2 * (toSimpleGraph C).edgeFinset.card ≤ degreeSequenceSum d := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  exact Finset.sum_le_sum fun v _ ↦ degree_toSimpleGraph_le C v

/-- Number of edges lost when erasing self-loops and parallel edges from $C$. -/
def erasedEdgeLoss [Fintype V] [DecidableEq V] (C : Configuration d) : ℕ :=
  degreeSequenceSum d / 2 - (toSimpleGraph C).edgeFinset.card

theorem erasedEdgeLoss_def [Fintype V] [DecidableEq V] (C : Configuration d) :
    erasedEdgeLoss C = degreeSequenceSum d / 2 - (toSimpleGraph C).edgeFinset.card := rfl

/-- A stub $x$ is **lost** in $C$ if it forms a self-loop or shares its target vertex with another
stub at the same vertex. -/
def isLostStub (C : Configuration d) (x : Stub d) : Prop :=
  (C x).1 = x.1 ∨ ∃ s' : Fin (d x.1), s' ≠ x.2 ∧ (C ⟨x.1, s'⟩).1 = (C x).1

@[simp] theorem isLostStub_iff (C : Configuration d) (x : Stub d) :
    isLostStub C x ↔
      (C x).1 = x.1 ∨ ∃ s' : Fin (d x.1), s' ≠ x.2 ∧ (C ⟨x.1, s'⟩).1 = (C x).1 := Iff.rfl

instance instDecidablePredIsLostStub [DecidableEq V] (C : Configuration d) :
    DecidablePred (isLostStub C) :=
  fun x ↦ decidable_of_iff
    ((C x).1 = x.1 ∨ ∃ s' : Fin (d x.1), s' ≠ x.2 ∧ (C ⟨x.1, s'⟩).1 = (C x).1)
    (isLostStub_iff C x).symm

/-- Twice the erased edge loss is at most the number of lost stubs. -/
theorem two_mul_erasedEdgeLoss_le_card_isLostStub [Fintype V] [DecidableEq V]
    (C : Configuration d) :
    2 * erasedEdgeLoss C ≤ #(Finset.univ.filter (fun x : Stub d ↦ isLostStub C x)) := by
  let good : Finset (Stub d) := Finset.univ.filter (fun x : Stub d ↦ ¬ isLostStub C x)
  let bad : Finset (Stub d) := Finset.univ.filter (fun x : Stub d ↦ isLostStub C x)
  let dirEdges : Finset (V × V) :=
    Finset.univ.filter (fun p : V × V ↦ (toSimpleGraph C).Adj p.1 p.2)
  have hsum_gb : #good + #bad = degreeSequenceSum d := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun x : Stub d ↦ isLostStub C x)
    rw [Finset.card_univ, card_stub] at h; change #bad + #good = _ at h; omega
  have hgood_le : #good ≤ #dirEdges := by
    refine Finset.card_le_card_of_injOn (fun x ↦ (x.1, (C x).1)) ?_ ?_
    · intro x hx
      have hnl := (Finset.mem_filter.mp hx).2; rw [isLostStub_iff, not_or] at hnl
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (toSimpleGraph_adj C x.1 (C x).1).mpr ⟨Ne.symm hnl.1, x.2, rfl⟩⟩)
    · intro x hx y hy hxy
      have hnl := (Finset.mem_filter.mp hx).2; rw [isLostStub_iff, not_or] at hnl
      obtain ⟨h1, h2⟩ := Prod.mk.inj hxy; rcases x with ⟨v, sx⟩; rcases y with ⟨w, sy⟩
      dsimp only at h1 h2; subst h1
      by_cases hs : sy = sx; · subst hs; rfl
      · exact absurd ⟨sy, hs, h2.symm⟩ hnl.2
  have hdirEdges : #dirEdges = 2 * (toSimpleGraph C).edgeFinset.card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    have hdir : dirEdges =
        Finset.univ.biUnion (fun u : V ↦ ((toSimpleGraph C).neighborFinset u).image (u, ·)) := by
      ext ⟨u, v⟩; simp [dirEdges]
    rw [hdir, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun u _ ↦ by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
          SimpleGraph.card_neighborFinset_eq_degree]
    · intro u₁ _ u₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨_, _⟩ h1 h2
      obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
  obtain ⟨m, hm⟩ := show Even (degreeSequenceSum d) by rw [← card_stub]; exact C.even_card
  have hm' : degreeSequenceSum d = 2 * m := by omega
  have hedg : 2 * (toSimpleGraph C).edgeFinset.card ≤ 2 * m :=
    hm' ▸ card_edgeFinset_toSimpleGraph_le C
  rw [erasedEdgeLoss_def, hm', Nat.mul_div_right _ (by decide : 0 < 2)]
  change 2 * (m - #(toSimpleGraph C).edgeFinset) ≤ #bad; omega

end Configuration

section UniformProbability

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Uniform probability $\Pr_{\mathbb{CM}(\mathbf{d})}(P)$ of an event $P$ in
$\mathbb{CM}(\mathbf{d})$. -/
noncomputable def configProb (d : V → ℕ) (P : Configuration d → Prop) [DecidablePred P] : ℝ :=
  (#(Finset.univ.filter P) : ℝ) / (Fintype.card (Configuration d) : ℝ)

theorem configProb_def (d : V → ℕ) (P : Configuration d → Prop) [DecidablePred P] :
    configProb d P = (#(Finset.univ.filter P) : ℝ) / (Fintype.card (Configuration d) : ℝ) := rfl

theorem configProb_nonneg (d : V → ℕ) (P : Configuration d → Prop) [DecidablePred P] :
    0 ≤ configProb d P := by rw [configProb_def]; positivity

theorem configProb_le_one (d : V → ℕ) (P : Configuration d → Prop) [DecidablePred P] :
    configProb d P ≤ 1 := by
  rw [configProb_def]
  rcases Nat.eq_zero_or_pos (Fintype.card (Configuration d)) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)

theorem configProb_compl (d : V → ℕ) (P : Configuration d → Prop) [DecidablePred P]
    (hne : Nonempty (Configuration d)) :
    configProb d (fun C ↦ ¬ P C) = 1 - configProb d P := by
  rw [configProb_def, configProb_def, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq
    (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hne).ne')]
  norm_cast
  rw [add_comm, Finset.card_filter_add_card_filter_not (s := Finset.univ) P, Finset.card_univ]

theorem configProb_mono {d : V → ℕ} {P Q : Configuration d → Prop}
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ C, P C → Q C) :
    configProb d P ≤ configProb d Q := by
  rw [configProb_def, configProb_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun C hC ↦
    mem_filter.mpr ⟨mem_univ C, hPQ C (mem_filter.mp hC).2⟩)) (Nat.cast_nonneg _)

theorem configProb_union_le (d : V → ℕ) (P Q : Configuration d → Prop)
    [DecidablePred P] [DecidablePred Q] :
    configProb d (fun C ↦ P C ∨ Q C) ≤ configProb d P + configProb d Q := by
  rw [configProb_def, configProb_def, configProb_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  norm_cast
  calc #(Finset.univ.filter (fun C ↦ P C ∨ Q C))
      = #(Finset.univ.filter P ∪ Finset.univ.filter Q) := by congr 1; ext C; simp
    _ ≤ #(Finset.univ.filter P) + #(Finset.univ.filter Q) := Finset.card_union_le _ _

theorem configProb_biUnion_le {ι : Type*} (s : Finset ι) (d : V → ℕ)
    (P : ι → Configuration d → Prop) [∀ i, DecidablePred (P i)]
    [DecidablePred (fun C ↦ ∃ i ∈ s, P i C)] :
    configProb d (fun C ↦ ∃ i ∈ s, P i C) ≤ ∑ i ∈ s, configProb d (P i) := by
  rw [configProb_def]; simp_rw [configProb_def, div_eq_mul_inv, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  norm_cast
  calc #(Finset.univ.filter (fun C ↦ ∃ i ∈ s, P i C))
      = #(s.biUnion fun i ↦ Finset.univ.filter (P i)) := by congr 1; ext C; simp
    _ ≤ ∑ i ∈ s, #(Finset.univ.filter (P i)) := Finset.card_biUnion_le

/-- Exact prescribed-pairs probability in $\mathbb{CM}(\mathbf{d})$ for $\sum d(v) = 2m$,
$|\iota| \le m$. -/
theorem configProb_prescribed_pairs_eq {ι : Type*} [Fintype ι]
    {d : V → ℕ} {m : ℕ} (hd : degreeSequenceSum d = 2 * m) (hx : Fintype.card ι ≤ m)
    (f : ι → Stub d × Stub d) (hf : Function.Injective (pairEndpoints f)) :
    configProb d (fun C ↦ ∀ i : ι, C (f i).1 = (f i).2) =
      (∏ i ∈ Finset.Icc 1 (Fintype.card ι), (2 * (m : ℝ) - 2 * (i : ℝ) + 1))⁻¹ :=
  FixedPointFreeInvolution.prob_prescribed_pairs_eq (by rw [card_stub, hd]) hx f hf

/-- Upper bound $(2m - 2|\iota| + 1)^{-|\iota|}$ on prescribed-pairs probability in
$\mathbb{CM}(\mathbf{d})$. -/
theorem configProb_prescribed_pairs_le {ι : Type*} [Fintype ι]
    {d : V → ℕ} {m : ℕ} (hd : degreeSequenceSum d = 2 * m) (hx : Fintype.card ι ≤ m)
    (f : ι → Stub d × Stub d) (hf : Function.Injective (pairEndpoints f)) :
    configProb d (fun C ↦ ∀ i : ι, C (f i).1 = (f i).2) ≤
      ((2 * (m : ℝ) - 2 * (Fintype.card ι : ℝ) + 1) ^ (Fintype.card ι))⁻¹ :=
  FixedPointFreeInvolution.prob_prescribed_pairs_le (by rw [card_stub, hd]) hx f hf

/-- Exact single-pair probability $\Pr_{\mathbb{CM}(\mathbf{d})}(C(x) = y) = \frac{1}{2m - 1}$ for
distinct stubs $x \ne y$ when $\sum_{v \in V} d(v) = 2m$. -/
theorem configProb_pair_eq {d : V → ℕ} {m : ℕ} (hd : degreeSequenceSum d = 2 * m)
    {x y : Stub d} (hxy : x ≠ y) :
    configProb d (fun C ↦ C x = y) = 1 / (2 * (m : ℝ) - 1) := by
  have hm : 1 ≤ m := by
    have h2 : 2 ≤ Fintype.card (Stub d) := Fintype.one_lt_card_iff.mpr ⟨x, y, hxy⟩
    rw [card_stub, hd] at h2; omega
  have h := configProb_prescribed_pairs_eq hd (by simpa using hm) (fun _ : Fin 1 ↦ (x, y))
    ((injective_pairEndpoints_iff _).mpr ⟨fun i j _ ↦ Subsingleton.elim i j,
      fun i j _ ↦ Subsingleton.elim i j, fun _ _ ↦ hxy⟩)
  simpa [one_div, show (2 : ℝ) * m - 2 + 1 = 2 * m - 1 by ring] using h

end UniformProbability

/-! ### 4. Non-Vacuity Witnesses -/

private def fin2LoopConfig : Configuration (fun _ : Fin 2 ↦ 2) :=
  FixedPointFreeInvolution.ofFun (fun ⟨i, s⟩ ↦ ⟨i, 1 - s⟩)
    (fun ⟨i, s⟩ ↦ by fin_cases i <;> fin_cases s <;> rfl)
    (fun ⟨i, s⟩ ↦ by fin_cases i <;> fin_cases s <;> decide)

/-- Non-vacuity witness on $\mathrm{Fin}\,2$ with $d = (1, 1)$ and
$|\mathbb{CM}(\mathbf{d})| = 1$. -/
theorem exists_config_fin_two :
    ∃ C : Configuration (fun _ : Fin 2 ↦ 1),
      (C.toSimpleGraph).Adj 0 1 ∧ Fintype.card (Configuration (fun _ : Fin 2 ↦ 1)) = 1 := by
  refine ⟨FixedPointFreeInvolution.ofFun (fun ⟨i, _⟩ ↦ ⟨1 - i, ⟨0, Nat.zero_lt_one⟩⟩)
    (fun ⟨i, s⟩ ↦ by fin_cases i <;> fin_cases s <;> rfl)
    (fun ⟨i, s⟩ ↦ by fin_cases i <;> fin_cases s <;> decide), ?_, ?_⟩
  · rw [Configuration.toSimpleGraph_adj]; decide
  · rw [card_configuration_eq_pairingCount (m := 1) (by decide)]; rfl

/-- Non-vacuity witness for erased edge loss on $\mathrm{Fin}\,2$ with $d = (2, 2)$: the
double-loop configuration has `erasedEdgeLoss = 2` and `4` lost stubs. -/
theorem exists_erasedEdgeLoss_pos_fin_two :
    ∃ C : Configuration (fun _ : Fin 2 ↦ 2), 0 < C.erasedEdgeLoss ∧
      2 * C.erasedEdgeLoss ≤ #(Finset.univ.filter (fun x : Stub (fun _ : Fin 2 ↦ 2) ↦
        C.isLostStub x)) :=
  ⟨fin2LoopConfig, by decide,
    Configuration.two_mul_erasedEdgeLoss_le_card_isLostStub fin2LoopConfig⟩

/-- Non-vacuity witness on $\mathrm{Fin}\,4$: for $d = (2, 2, 2, 2)$,
$|\mathbb{CM}(\mathbf{d})| = \mathcal{F}(8) = 105$ and the $4$-cycle has zero edge loss. -/
theorem exists_config_fin_four :
    ∃ C : Configuration (fun _ : Fin 4 ↦ 2),
      C.erasedEdgeLoss = 0 ∧ Fintype.card (Configuration (fun _ : Fin 4 ↦ 2)) = 105 := by
  refine ⟨FixedPointFreeInvolution.ofFun
    (fun ⟨v, s⟩ ↦ if s = 0 then ⟨v + 1, 1⟩ else ⟨v - 1, 0⟩)
    (fun ⟨v, s⟩ ↦ by fin_cases v <;> fin_cases s <;> rfl)
    (fun ⟨v, s⟩ ↦ by fin_cases v <;> fin_cases s <;> decide), by decide, ?_⟩
  rw [card_configuration_eq_pairingCount (m := 4) (by decide)]; rfl

/-- Concrete witness for the prescribed-pairs counting lemma on $\mathrm{Fin}\,4$. -/
theorem card_filter_prescribed_pairs_fin_four_example :
    #(Finset.univ.filter (fun σ : FixedPointFreeInvolution (Fin 4) ↦
        ∀ i : Fin 1, σ ((fun _ : Fin 1 ↦ ((0 : Fin 4), (1 : Fin 4))) i).1 =
          ((fun _ : Fin 1 ↦ ((0 : Fin 4), (1 : Fin 4))) i).2)) = 1 := by
  simpa using FixedPointFreeInvolution.card_filter_prescribed_pairs
    (α := Fin 4) (m := 2) (Fintype.card_fin 4) (by simp)
    (fun _ : Fin 1 ↦ ((0 : Fin 4), (1 : Fin 4)))
    ((injective_pairEndpoints_iff _).mpr ⟨fun i j _ ↦ Subsingleton.elim i j,
      fun i j _ ↦ Subsingleton.elim i j, fun _ _ ↦ by decide⟩)

end ProbabilityTheory.ConfigurationModel
