module

public import PaperLib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Sum.Interval
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.Binomial

import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Data.Finset.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Poset Constructions, Exponent-Lattice Möbius Bridges, and Stanley's Zeta Polynomials

This module develops closed Möbius formulas on canonical order-theoretic constructions and
Stanley's polynomial interpolation of convolution powers $\zeta^n$ over $\mathbb{Q}$:

- **Indexed finite products, linear orders, and disjoint sums**: `IncidenceAlgebra.pi`, product
  convolution and Möbius formulas, linear-order evaluations (`mu_linearOrder_apply`,
  `mu_nat_apply`), and disjoint-sum restriction on $\alpha \oplus \beta$.
- **Rota–Hall bounded suspension and prime-exponent lattices**: ray-finite `WithTop`/`WithBot`
  interval instances, boundary ray formulas and Euler characteristic on `WithBot (WithTop α)`, and
  closed `ι →₀ ℕ` Möbius evaluation bridged to `ArithmeticFunction.moebius` via `Nat.factorization`.
- **Stanley's zeta-power polynomial and reciprocity**: `IncidenceAlgebra.zetaPowerPoly` in
  $\mathbb{Q}[X]$ and `IncidenceAlgebra.zetaRatPow`, degree bound, $\mathbb{N}$-power and
  multichain interpolation, uniqueness, reciprocity $Z(a, b; -1) = \mu_{\mathbb{Q}}(a, b)$,
  group law $\zeta^{(r + s)} = \zeta^{(r)} * \zeta^{(s)}$, product multiplicativity, and
  Boolean closed form $Z(s, t; X) = X^{|t \setminus s|}$.

## Main declarations

- `IncidenceAlgebra.pi`, `IncidenceAlgebra.pi_mul_pi`, `IncidenceAlgebra.mu_pi`,
  `IncidenceAlgebra.mu_linearOrder_apply`, `IncidenceAlgebra.mu_nat_apply`,
  `IncidenceAlgebra.mu_inl_inl`, `IncidenceAlgebra.mu_inr_inr`: products, chains, disjoint sums.
- `WithTop.instLocallyFiniteOrderOfLocallyFiniteOrderTop`,
  `WithBot.instLocallyFiniteOrderOfLocallyFiniteOrderBot`,
  `IncidenceAlgebra.mu_withBot_withTop_bot_coe`, `IncidenceAlgebra.mu_withBot_withTop_coe_top`,
  `IncidenceAlgebra.eulerChar_withBot_withTop`: Rota–Hall bounded suspension formulas.
- `IncidenceAlgebra.mu_finsupp_nat_apply`, `IncidenceAlgebra.mu_factorization_eq_moebius`,
  `IncidenceAlgebra.mu_zero_factorization_eq_moebius`: natural-exponent and factorization bridge.
- `IncidenceAlgebra.zetaPowerPoly`, `IncidenceAlgebra.zetaRatPow`,
  `IncidenceAlgebra.degree_zetaPowerPoly_le`, `IncidenceAlgebra.eval_natCast_zetaPowerPoly`,
  `IncidenceAlgebra.eval_neg_one_zetaPowerPoly`, `IncidenceAlgebra.zetaRatPow_add`,
  `IncidenceAlgebra.zetaPowerPoly_prod`, `IncidenceAlgebra.zetaPowerPoly_finset_of_subset`:
  Stanley's zeta-power polynomial, reciprocity, group law, and Boolean closed form.
-/

@[expose] public section

open Finset Polynomial

/-! ### Indexed product incidence algebras -/

namespace IncidenceAlgebra

section PiPreorder

/-- The indexed tensor product $\bigotimes_{i \in \iota} f_i \in I(\prod_i \alpha_i, \mathbb{k})$
of a finite family of incidence-algebra elements, evaluated coordinatewise by
$(\bigotimes_i f_i)(x, y) = \prod_i f_i(x_i, y_i)$. -/
protected def pi {ι 𝕜 : Type*} {α : ι → Type*} [Fintype ι] [CommSemiring 𝕜]
    [∀ i, Preorder (α i)] (f : ∀ i, IncidenceAlgebra 𝕜 (α i)) :
    IncidenceAlgebra 𝕜 (∀ i, α i) where
  toFun x y := ∏ i, f i (x i) (y i)
  eq_zero_of_not_le' x y hxy := by
    rw [Pi.le_def, not_forall] at hxy
    obtain ⟨i, hi⟩ := hxy
    exact prod_eq_zero (mem_univ i) (apply_eq_zero_of_not_le hi _)

/-- Function-level unfolding equation for `IncidenceAlgebra.pi`. -/
theorem pi_def {ι 𝕜 : Type*} {α : ι → Type*} [Fintype ι] [CommSemiring 𝕜]
    [∀ i, Preorder (α i)] (f : ∀ i, IncidenceAlgebra 𝕜 (α i)) :
    ⇑(IncidenceAlgebra.pi f) = fun x y ↦ ∏ i, f i (x i) (y i) := rfl

/-- Pointwise evaluation of `IncidenceAlgebra.pi`. -/
@[simp, grind =]
theorem pi_apply {ι 𝕜 : Type*} {α : ι → Type*} [Fintype ι] [CommSemiring 𝕜]
    [∀ i, Preorder (α i)] (f : ∀ i, IncidenceAlgebra 𝕜 (α i)) (x y : ∀ i, α i) :
    IncidenceAlgebra.pi f x y = ∏ i, f i (x i) (y i) := rfl

/-- The indexed product of identity elements `1` is `1` in the product incidence algebra. -/
@[simp]
theorem pi_one {ι 𝕜 : Type*} {α : ι → Type*} [Fintype ι] [CommSemiring 𝕜]
    [∀ i, Preorder (α i)] [∀ i, DecidableEq (α i)] :
    IncidenceAlgebra.pi (fun i ↦ (1 : IncidenceAlgebra 𝕜 (α i))) = 1 := by
  ext x y _
  simp only [pi_apply, one_apply]
  split_ifs with hxy
  · subst y; simp
  · rw [funext_iff, not_forall] at hxy
    obtain ⟨i, hi⟩ := hxy
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- The indexed product of `zeta` elements is `zeta` in the product incidence algebra. -/
@[simp]
theorem pi_zeta {ι 𝕜 : Type*} {α : ι → Type*} [Fintype ι] [CommSemiring 𝕜]
    [∀ i, Preorder (α i)] [∀ i, DecidableLE (α i)] [DecidableLE (∀ i, α i)] :
    IncidenceAlgebra.pi (fun i ↦ (zeta 𝕜 : IncidenceAlgebra 𝕜 (α i))) = zeta 𝕜 := by
  ext x y hxy
  rw [pi_apply, zeta_of_le hxy]
  exact prod_eq_one fun i _ ↦ zeta_of_le (hxy i)

end PiPreorder

section PiPartialOrder

/-- Multiplicativity of `IncidenceAlgebra.pi` with respect to interval convolution over a
commutative semiring. -/
@[simp]
theorem pi_mul_pi {ι 𝕜 : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι] [CommSemiring 𝕜]
    [∀ i, PartialOrder (α i)] [∀ i, LocallyFiniteOrder (α i)] [∀ i, DecidableEq (α i)]
    (f g : ∀ i, IncidenceAlgebra 𝕜 (α i)) :
    IncidenceAlgebra.pi f * IncidenceAlgebra.pi g =
      IncidenceAlgebra.pi (fun i ↦ f i * g i) := by
  ext x y _
  simp only [mul_apply, pi_apply, Pi.Icc_eq]
  rw [prod_univ_sum]
  exact sum_congr rfl fun _ _ ↦ prod_mul_distrib.symm

/-- On a finite indexed product of locally finite partial orders over a commutative ring, the
Möbius element is the indexed tensor product of the factor Möbius elements. -/
@[simp]
theorem mu_pi {ι 𝕜 : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι] [CommRing 𝕜]
    [∀ i, PartialOrder (α i)] [∀ i, LocallyFiniteOrder (α i)] [∀ i, DecidableEq (α i)] :
    IncidenceAlgebra.pi (fun i ↦ (mu 𝕜 : IncidenceAlgebra 𝕜 (α i))) = mu 𝕜 := by
  classical
  refine left_inv_eq_right_inv ?_ zeta_mul_mu
  rw [← pi_zeta, pi_mul_pi]
  simp_rw [mu_mul_zeta]
  exact pi_one

/-- Coordinatewise product formula for the Möbius function of a finite indexed product of locally
finite partial orders. -/
theorem mu_pi_apply {ι 𝕜 : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι] [CommRing 𝕜]
    [∀ i, PartialOrder (α i)] [∀ i, LocallyFiniteOrder (α i)] [∀ i, DecidableEq (α i)]
    (x y : ∀ i, α i) :
    mu 𝕜 x y = ∏ i, mu 𝕜 (x i) (y i) := by
  rw [← mu_pi, pi_apply]

/-- Multiplicativity of `eulerChar` across finite indexed products of locally finite bounded
partial orders. -/
@[simp]
theorem eulerChar_pi {ι 𝕜 : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι] [CommRing 𝕜]
    [∀ i, PartialOrder (α i)] [∀ i, BoundedOrder (α i)] [∀ i, LocallyFiniteOrder (α i)]
    [∀ i, DecidableEq (α i)] :
    eulerChar 𝕜 (∀ i, α i) = ∏ i, eulerChar 𝕜 (α i) :=
  mu_pi_apply ⊥ ⊤

end PiPartialOrder
/-! ### Locally finite linear orders and disjoint poset sums -/

section LinearOrderAndSum

/-- Closed Möbius formula for any locally finite linear order: $\mu(a, b)$ equals $1$ when
$a = b$, $-1$ when $a \lessdot b$, and $0$ otherwise. -/
theorem mu_linearOrder_apply {𝕜 α : Type*} [AddCommGroup 𝕜] [One 𝕜]
    [LinearOrder α] [LocallyFiniteOrder α] [DecidableRel (α := α) (· ⋖ ·)] (a b : α) :
    mu 𝕜 a b = if a = b then 1 else if a ⋖ b then -1 else 0 := by
  split_ifs with hab hcov
  · subst b; simp
  · exact mu_eq_neg_one_of_covBy 𝕜 hcov
  · by_cases hle : a ≤ b
    · have hlt : a < b := hle.lt_of_ne hab
      have ⟨c, hac, hcb⟩ : ∃ c, a < c ∧ c < b := by
        by_contra! h
        exact hcov ⟨hlt, fun c hac hcb ↦ not_lt.2 (h c hac) hcb⟩
      exact mu_eq_zero_of_lt_of_lt hac hcb
    · exact apply_eq_zero_of_not_le hle _

/-- Closed Möbius formula on $(\mathbb{N}, \le)$: $\mu(m, n)$ equals $1$ when $m = n$, $-1$ when
$n = m + 1$, and $0$ otherwise. -/
theorem mu_nat_apply {𝕜 : Type*} [AddCommGroup 𝕜] [One 𝕜] (m n : ℕ) :
    mu 𝕜 m n = if m = n then 1 else if n = m + 1 then -1 else 0 := by
  classical
  rw [mu_linearOrder_apply]
  have hcov : m ⋖ n ↔ n = m + 1 :=
    ⟨fun h ↦ by
      have hlt := h.1
      by_contra hne
      exact h.2 (Nat.lt_succ_self m) (by omega),
     fun h ↦ h ▸ ⟨Nat.lt_succ_self m, fun _ _ _ ↦ by omega⟩⟩
  simp [hcov]

/-- On the disjoint sum $\alpha \oplus \beta$ of locally finite partial orders, $\mu$ restricts to
$\mu_\alpha$ on the left summand. -/
@[simp]
theorem mu_inl_inl {𝕜 α β : Type*} [AddCommGroup 𝕜] [One 𝕜]
    [PartialOrder α] [PartialOrder β] [LocallyFiniteOrder α] [LocallyFiniteOrder β]
    [DecidableEq α] [DecidableEq β] (a₁ a₂ : α) :
    mu 𝕜 (Sum.inl a₁ : α ⊕ β) (Sum.inl a₂) = mu 𝕜 a₁ a₂ := by
  induction hn : #(Icc a₁ a₂) using Nat.strong_induction_on generalizing a₂ with
  | _ n ih =>
    by_cases ha : a₁ = a₂
    · subst a₂; simp
    rw [mu_eq_neg_sum_Ico_of_ne (Sum.inl_injective.ne ha), mu_eq_neg_sum_Ico_of_ne ha,
      Sum.Ico_inl_inl, sum_map]
    refine congrArg Neg.neg (sum_congr rfl fun x hx ↦ ?_)
    have hx' := mem_Ico.1 hx
    exact ih _ (hn ▸ card_lt_card (Icc_ssubset_Icc_right (hx'.1.trans hx'.2.le) le_rfl hx'.2)) x rfl

/-- On the disjoint sum $\alpha \oplus \beta$ of locally finite partial orders, $\mu$ restricts to
$\mu_\beta$ on the right summand. -/
@[simp]
theorem mu_inr_inr {𝕜 α β : Type*} [AddCommGroup 𝕜] [One 𝕜]
    [PartialOrder α] [PartialOrder β] [LocallyFiniteOrder α] [LocallyFiniteOrder β]
    [DecidableEq α] [DecidableEq β] (b₁ b₂ : β) :
    mu 𝕜 (Sum.inr b₁ : α ⊕ β) (Sum.inr b₂) = mu 𝕜 b₁ b₂ := by
  induction hn : #(Icc b₁ b₂) using Nat.strong_induction_on generalizing b₂ with
  | _ n ih =>
    by_cases hb : b₁ = b₂
    · subst b₂; simp
    rw [mu_eq_neg_sum_Ico_of_ne (Sum.inr_injective.ne hb), mu_eq_neg_sum_Ico_of_ne hb,
      Sum.Ico_inr_inr, sum_map]
    refine congrArg Neg.neg (sum_congr rfl fun x hx ↦ ?_)
    have hx' := mem_Ico.1 hx
    exact ih _ (hn ▸ card_lt_card (Icc_ssubset_Icc_right (hx'.1.trans hx'.2.le) le_rfl hx'.2)) x rfl

/-- Cross-summand vanishing $\mu(\mathrm{inl}\,a, \mathrm{inr}\,b) = 0$ on a disjoint poset sum. -/
@[simp]
theorem mu_inl_inr {𝕜 α β : Type*} [AddCommGroup 𝕜] [One 𝕜]
    [Preorder α] [Preorder β] [LocallyFiniteOrder α] [LocallyFiniteOrder β]
    [DecidableEq α] [DecidableEq β] (a : α) (b : β) :
    mu 𝕜 (Sum.inl a : α ⊕ β) (Sum.inr b) = 0 :=
  apply_eq_zero_of_not_le Sum.not_inl_le_inr _

/-- Cross-summand vanishing $\mu(\mathrm{inr}\,b, \mathrm{inl}\,a) = 0$ on a disjoint poset sum. -/
@[simp]
theorem mu_inr_inl {𝕜 α β : Type*} [AddCommGroup 𝕜] [One 𝕜]
    [Preorder α] [Preorder β] [LocallyFiniteOrder α] [LocallyFiniteOrder β]
    [DecidableEq α] [DecidableEq β] (b : β) (a : α) :
    mu 𝕜 (Sum.inr b : α ⊕ β) (Sum.inl a) = 0 :=
  apply_eq_zero_of_not_le Sum.not_inr_le_inl _

end LinearOrderAndSum
end IncidenceAlgebra

/-! ### Rota–Hall bounded suspension formula -/

namespace WithTop

/-- Adjoining `⊤` to a locally finite partial order with locally finite upper rays produces a
locally finite partial order. -/
instance instLocallyFiniteOrderOfLocallyFiniteOrderTop {α : Type*} [PartialOrder α]
    [LocallyFiniteOrder α] [LocallyFiniteOrderTop α] : LocallyFiniteOrder (WithTop α) where
  finsetIcc
    | ⊤, ⊤ => {⊤}
    | ⊤, (_ : α) => ∅
    | (a : α), ⊤ => insertTop (Finset.Ici a)
    | (a : α), (b : α) => (Finset.Icc a b).map Function.Embedding.coeWithTop
  finsetIco
    | ⊤, _ => ∅
    | (a : α), ⊤ => (Finset.Ici a).map Function.Embedding.coeWithTop
    | (a : α), (b : α) => (Finset.Ico a b).map Function.Embedding.coeWithTop
  finsetIoc
    | ⊤, _ => ∅
    | (a : α), ⊤ => insertTop (Finset.Ioi a)
    | (a : α), (b : α) => (Finset.Ioc a b).map Function.Embedding.coeWithTop
  finsetIoo
    | ⊤, _ => ∅
    | (a : α), ⊤ => (Finset.Ioi a).map Function.Embedding.coeWithTop
    | (a : α), (b : α) => (Finset.Ioo a b).map Function.Embedding.coeWithTop
  finset_mem_Icc a b x := by cases a <;> cases b <;> cases x <;> simp
  finset_mem_Ico a b x := by cases a <;> cases b <;> cases x <;> simp
  finset_mem_Ioc a b x := by cases a <;> cases b <;> cases x <;> simp
  finset_mem_Ioo a b x := by cases a <;> cases b <;> cases x <;> simp

/-- Adjoining `⊤` to a finite preorder with locally finite lower rays preserves locally finite
lower rays. -/
instance instLocallyFiniteOrderBot {α : Type*} [Preorder α] [Fintype α]
    [LocallyFiniteOrderBot α] : LocallyFiniteOrderBot (WithTop α) where
  finsetIic
    | ⊤ => insertTop Finset.univ
    | (b : α) => (Finset.Iic b).map Function.Embedding.coeWithTop
  finsetIio
    | ⊤ => Finset.univ.map Function.Embedding.coeWithTop
    | (b : α) => (Finset.Iio b).map Function.Embedding.coeWithTop
  finset_mem_Iic b x := by cases b <;> cases x <;> simp
  finset_mem_Iio b x := by cases b <;> cases x <;> simp

end WithTop

namespace WithBot

/-- Adjoining `⊥` to a locally finite partial order with locally finite lower rays produces a
locally finite partial order. -/
instance instLocallyFiniteOrderOfLocallyFiniteOrderBot {α : Type*} [PartialOrder α]
    [LocallyFiniteOrder α] [LocallyFiniteOrderBot α] : LocallyFiniteOrder (WithBot α) where
  finsetIcc
    | ⊥, ⊥ => {⊥}
    | (_ : α), ⊥ => ∅
    | ⊥, (b : α) => insertBot (Finset.Iic b)
    | (a : α), (b : α) => (Finset.Icc a b).map Function.Embedding.coeWithBot
  finsetIco
    | _, ⊥ => ∅
    | ⊥, (b : α) => insertBot (Finset.Iio b)
    | (a : α), (b : α) => (Finset.Ico a b).map Function.Embedding.coeWithBot
  finsetIoc
    | _, ⊥ => ∅
    | ⊥, (b : α) => (Finset.Iic b).map Function.Embedding.coeWithBot
    | (a : α), (b : α) => (Finset.Ioc a b).map Function.Embedding.coeWithBot
  finsetIoo
    | _, ⊥ => ∅
    | ⊥, (b : α) => (Finset.Iio b).map Function.Embedding.coeWithBot
    | (a : α), (b : α) => (Finset.Ioo a b).map Function.Embedding.coeWithBot
  finset_mem_Icc a b x := by cases a <;> cases b <;> cases x <;> simp
  finset_mem_Ico a b x := by cases a <;> cases b <;> cases x <;> simp
  finset_mem_Ioc a b x := by cases a <;> cases b <;> cases x <;> simp
  finset_mem_Ioo a b x := by cases a <;> cases b <;> cases x <;> simp

/-- Adjoining `⊥` to a finite preorder with locally finite upper rays preserves locally finite
upper rays. -/
instance instLocallyFiniteOrderTop {α : Type*} [Preorder α] [Fintype α]
    [LocallyFiniteOrderTop α] : LocallyFiniteOrderTop (WithBot α) where
  finsetIci
    | ⊥ => insertBot Finset.univ
    | (a : α) => (Finset.Ici a).map Function.Embedding.coeWithBot
  finsetIoi
    | ⊥ => Finset.univ.map Function.Embedding.coeWithBot
    | (a : α) => (Finset.Ioi a).map Function.Embedding.coeWithBot
  finset_mem_Ici a x := by cases a <;> cases x <;> simp
  finset_mem_Ioi a x := by cases a <;> cases x <;> simp

end WithBot

namespace IncidenceAlgebra

section Suspension

/-- Interior Möbius invariance under adjoining a strict top element `WithTop α`. -/
@[simp]
theorem mu_withTop_coe {𝕜 α : Type*} [AddCommGroup 𝕜] [One 𝕜] [PartialOrder α]
    [LocallyFiniteOrder α] [LocallyFiniteOrderTop α] [DecidableEq α] (x y : α) :
    mu 𝕜 (x : WithTop α) (y : WithTop α) = mu 𝕜 x y := by
  induction hn : #(Icc x y) using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    by_cases hxy : x = y
    · subst y; simp
    rw [mu_eq_neg_sum_Ico_of_ne (WithTop.coe_injective.ne hxy), mu_eq_neg_sum_Ico_of_ne hxy,
      show Ico (x : WithTop α) (y : WithTop α) = (Ico x y).map Function.Embedding.coeWithTop from
        rfl, sum_map]
    refine congrArg Neg.neg (sum_congr rfl fun z hz ↦ ?_)
    have hz' := mem_Ico.1 hz
    exact ih _ (hn ▸ card_lt_card (Icc_ssubset_Icc_right (hz'.1.trans hz'.2.le) le_rfl hz'.2)) z rfl

/-- Upper boundary Möbius formula in `WithTop α`: $\mu(y, \top) = -\sum_{z \ge y} \mu(y, z)$. -/
theorem mu_withTop_coe_top {𝕜 α : Type*} [AddCommGroup 𝕜] [One 𝕜] [PartialOrder α]
    [LocallyFiniteOrder α] [LocallyFiniteOrderTop α] [DecidableEq α] (y : α) :
    mu 𝕜 (y : WithTop α) (⊤ : WithTop α) = -∑ z ∈ Ici y, mu 𝕜 y z := by
  rw [mu_eq_neg_sum_Ico_of_ne WithTop.coe_ne_top,
    show Ico (y : WithTop α) (⊤ : WithTop α) = (Ici y).map Function.Embedding.coeWithTop from rfl,
    sum_map]
  exact congrArg Neg.neg (sum_congr rfl fun z _ ↦ mu_withTop_coe y z)

/-- Interior Möbius invariance under adjoining a strict bottom element `WithBot α`. -/
@[simp]
theorem mu_withBot_coe {𝕜 α : Type*} [AddCommGroup 𝕜] [One 𝕜] [PartialOrder α]
    [LocallyFiniteOrder α] [LocallyFiniteOrderBot α] [DecidableEq α] (x y : α) :
    mu 𝕜 (x : WithBot α) (y : WithBot α) = mu 𝕜 x y := by
  induction hn : #(Icc x y) using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    by_cases hxy : x = y
    · subst y; simp
    rw [mu_eq_neg_sum_Ico_of_ne (WithBot.coe_injective.ne hxy), mu_eq_neg_sum_Ico_of_ne hxy,
      show Ico (x : WithBot α) (y : WithBot α) = (Ico x y).map Function.Embedding.coeWithBot from
        rfl, sum_map]
    refine congrArg Neg.neg (sum_congr rfl fun z hz ↦ ?_)
    have hz' := mem_Ico.1 hz
    exact ih _ (hn ▸ card_lt_card (Icc_ssubset_Icc_right (hz'.1.trans hz'.2.le) le_rfl hz'.2)) z rfl

/-- Lower boundary Möbius formula in `WithBot α`: $\mu(\bot, y) = -\sum_{x \le y} \mu(x, y)$. -/
theorem mu_withBot_bot_coe {𝕜 α : Type*} [Ring 𝕜] [PartialOrder α]
    [LocallyFiniteOrder α] [LocallyFiniteOrderBot α] [DecidableEq α] (y : α) :
    mu 𝕜 (⊥ : WithBot α) (y : WithBot α) = -∑ x ∈ Iic y, mu 𝕜 x y := by
  rw [mu_eq_neg_sum_Ioc_of_ne WithBot.bot_ne_coe,
    show Ioc (⊥ : WithBot α) (y : WithBot α) = (Iic y).map Function.Embedding.coeWithBot from rfl,
    sum_map]
  exact congrArg Neg.neg (sum_congr rfl fun x _ ↦ mu_withBot_coe x y)

/-- Interior Möbius invariance on the bounded suspension `WithBot (WithTop α)`:
$\mu_{\widehat{\alpha}}(x, y) = \mu_\alpha(x, y)$ for all $x, y \in \alpha$. -/
theorem mu_withBot_withTop_coe {𝕜 α : Type*} [AddCommGroup 𝕜] [One 𝕜] [PartialOrder α]
    [Fintype α] [LocallyFiniteOrder α] [LocallyFiniteOrderBot α] [LocallyFiniteOrderTop α]
    [DecidableEq α] (x y : α) :
    mu 𝕜 ((x : WithTop α) : WithBot (WithTop α)) ((y : WithTop α) : WithBot (WithTop α)) =
      mu 𝕜 x y :=
  (mu_withBot_coe (x : WithTop α) (y : WithTop α)).trans (mu_withTop_coe x y)

/-- Lower boundary Möbius formula on the bounded suspension `WithBot (WithTop α)`:
$\mu_{\widehat{\alpha}}(\bot, y) = -\sum_{x \le y} \mu_\alpha(x, y)$ for every $y \in \alpha$. -/
theorem mu_withBot_withTop_bot_coe {𝕜 α : Type*} [Ring 𝕜] [PartialOrder α]
    [Fintype α] [LocallyFiniteOrder α] [LocallyFiniteOrderBot α] [LocallyFiniteOrderTop α]
    [DecidableEq α] (y : α) :
    mu 𝕜 (⊥ : WithBot (WithTop α)) ((y : WithTop α) : WithBot (WithTop α)) =
      -∑ x ∈ Iic y, mu 𝕜 x y := by
  rw [mu_withBot_bot_coe,
    show Iic (y : WithTop α) = (Iic y).map Function.Embedding.coeWithTop from rfl, sum_map]
  exact congrArg Neg.neg (sum_congr rfl fun x _ ↦ mu_withTop_coe x y)

/-- Upper boundary Möbius formula on the bounded suspension `WithBot (WithTop α)`:
$\mu_{\widehat{\alpha}}(y, \top) = -\sum_{z \ge y} \mu_\alpha(y, z)$ for every $y \in \alpha$. -/
theorem mu_withBot_withTop_coe_top {𝕜 α : Type*} [AddCommGroup 𝕜] [One 𝕜] [PartialOrder α]
    [Fintype α] [LocallyFiniteOrder α] [LocallyFiniteOrderBot α] [LocallyFiniteOrderTop α]
    [DecidableEq α] (y : α) :
    mu 𝕜 ((y : WithTop α) : WithBot (WithTop α)) (⊤ : WithBot (WithTop α)) =
      -∑ z ∈ Ici y, mu 𝕜 y z :=
  (mu_withBot_coe (y : WithTop α) (⊤ : WithTop α)).trans (mu_withTop_coe_top y)

/-- **Rota–Hall bounded suspension Euler characteristic identity**: adjoining a strict least
element `⊥` and a strict greatest element `⊤` to a finite partial order `α` yields
`eulerChar 𝕜 (WithBot (WithTop α)) = -1 + ∑ x : α, ∑ y : α, mu 𝕜 x y`. -/
theorem eulerChar_withBot_withTop {𝕜 α : Type*} [Ring 𝕜] [PartialOrder α]
    [Fintype α] [LocallyFiniteOrder α] [LocallyFiniteOrderBot α] [LocallyFiniteOrderTop α]
    [DecidableEq α] :
    eulerChar 𝕜 (WithBot (WithTop α)) = -1 + ∑ x : α, ∑ y : α, mu 𝕜 x y := by
  change mu 𝕜 (⊥ : WithBot (WithTop α)) (⊤ : WithBot (WithTop α)) = _
  have hne : (⊥ : WithBot (WithTop α)) ≠ (⊤ : WithBot (WithTop α)) := WithBot.bot_ne_coe
  have hIco : Ico (⊥ : WithBot (WithTop α)) (⊤ : WithBot (WithTop α)) =
      cons ⊥ ((univ.map Function.Embedding.coeWithTop).map Function.Embedding.coeWithBot)
        (by simp) := rfl
  rw [mu_eq_neg_sum_Ico_of_ne hne, hIco, sum_cons, mu_self, neg_add_rev, add_comm, sum_map,
    sum_map, ← sum_neg_distrib]
  congr 1
  have hsum : ∑ y : α,
      -mu 𝕜 (⊥ : WithBot (WithTop α))
        (Function.Embedding.coeWithBot (Function.Embedding.coeWithTop y)) =
      ∑ y : α, ∑ x ∈ Iic y, mu 𝕜 x y := sum_congr rfl fun y _ ↦ by
    change -mu 𝕜 (⊥ : WithBot (WithTop α)) ((y : WithTop α) : WithBot (WithTop α)) = _
    rw [mu_withBot_withTop_bot_coe, neg_neg]
  rw [hsum, sum_comm' (t' := univ) (s' := fun x ↦ Ici x) (by simp)]
  exact sum_congr rfl fun x _ ↦
    sum_subset (subset_univ _) fun y _ hy ↦ apply_eq_zero_of_not_le (by simpa using hy) _

end Suspension
/-! ### Finitely supported natural-exponent lattices and the arithmetic Möbius bridge -/

section FinsuppArithmetic

private lemma forall_le_add_one_iff {ι : Type*} (f g : ι →₀ ℕ) :
    (∀ i, g i ≤ f i + 1) ↔ ∀ i ∈ g.support, g i ≤ f i + 1 := by
  classical
  exact ⟨fun h i _ ↦ h i, fun h i ↦
    if hi : i ∈ g.support then h i hi else (Finsupp.notMem_support_iff.1 hi).symm ▸ Nat.zero_le _⟩

private lemma sum_single_one_apply {ι : Type*} [DecidableEq ι] (t : Finset ι) (i : ι) :
    (t.sum (fun j ↦ Finsupp.single j (1 : ℕ))) i = if i ∈ t then 1 else 0 := by
  rw [sum_apply]
  simp [Finsupp.single_apply]

/-- Closed Möbius formula on the finitely supported exponent lattice $\iota \to_0 \mathbb{N}$
over any ring $\mathbb{k}$: $\mu(f, g) = (-1)^{|\mathrm{supp}(g - f)|}$ when $f \le g$ and
$g(i) \le f(i) + 1$ for all $i \in \iota$, and $0$ otherwise. -/
theorem mu_finsupp_nat_apply {ι 𝕜 : Type*} [DecidableEq ι] [Ring 𝕜]
    (f g : ι →₀ ℕ) [Decidable (∀ i, g i ≤ f i + 1)] :
    mu 𝕜 f g = if f ≤ g ∧ ∀ i, g i ≤ f i + 1 then (-1 : 𝕜) ^ #(g - f).support else 0 := by
  let ν : IncidenceAlgebra 𝕜 (ι →₀ ℕ) :=
    ⟨fun a b ↦ if a ≤ b ∧ ∀ i ∈ b.support, b i ≤ a i + 1 then (-1 : 𝕜) ^ #(b - a).support else 0,
     fun _ _ h ↦ ite_eq_right fun hh ↦ h hh.1⟩
  have hν : ν * zeta 𝕜 = 1 := by
    ext a b hab
    change ∑ h ∈ Icc a b,
      (if a ≤ h ∧ ∀ i ∈ h.support, h i ≤ a i + 1 then (-1 : 𝕜) ^ #(h - a).support else 0) *
        zeta 𝕜 h b = if a = b then 1 else 0
    let S : Finset ι := (b - a).support
    let emb : Finset ι ↪ (ι →₀ ℕ) :=
      ⟨fun t ↦ a + t.sum (fun i ↦ Finsupp.single i (1 : ℕ)), fun t₁ t₂ ht ↦ by
        have ht' := add_left_cancel ht
        ext i
        have hi := DFunLike.congr_fun ht' i
        rw [sum_single_one_apply, sum_single_one_apply] at hi
        split_ifs at hi <;> simp_all⟩
    have hemb_apply (t : Finset ι) (i : ι) : emb t i = a i + if i ∈ t then 1 else 0 := by
      change ((a + t.sum (fun j ↦ Finsupp.single j (1 : ℕ)) : ι →₀ ℕ)) i = _
      rw [_root_.add_apply, sum_single_one_apply]
    have hsub : S.powerset.map emb ⊆ Icc a b := fun h hh ↦ by
      rcases mem_map.1 hh with ⟨t, ht, rfl⟩
      refine mem_Icc.2 ⟨fun i ↦ by rw [hemb_apply]; omega, fun i ↦ ?_⟩
      rw [hemb_apply]
      split_ifs with hit
      · have hlt : 0 < b i - a i :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 ((mem_powerset.1 ht) hit))
        omega
      · simp [hab i]
    rw [← sum_subset hsub]
    · rw [sum_map]
      have hcongr : ∑ t ∈ S.powerset,
          (if a ≤ emb t ∧ ∀ i ∈ (emb t).support, emb t i ≤ a i + 1
            then (-1 : 𝕜) ^ #(emb t - a).support else 0) * zeta 𝕜 (emb t) b =
          ∑ t ∈ S.powerset, (-1 : 𝕜) ^ #t := sum_congr rfl fun t ht ↦ by
        obtain ⟨h1, h2⟩ := mem_Icc.1 (hsub (mem_map_of_mem _ ht))
        have hstep : ∀ i ∈ (emb t).support, emb t i ≤ a i + 1 := fun i _ ↦ by
          rw [hemb_apply]; split_ifs <;> omega
        have hsupp : (emb t - a).support = t := by
          ext i; rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, hemb_apply]
          split_ifs with hit <;> simp [hit]
        rw [ite_eq_left ⟨h1, hstep⟩, zeta_of_le h2, mul_one, hsupp]
      rw [hcongr, sum_powerset_neg_one_pow_card_of_ring]
      have heq : (S = ∅) ↔ (a = b) := by
        rw [eq_empty_iff_forall_notMem]
        simp only [S, Finsupp.mem_support_iff, Finsupp.tsub_apply, not_not, tsub_eq_zero_iff_le]
        exact ⟨fun h ↦ Finsupp.ext fun i ↦ le_antisymm (hab i) (h i), fun h i ↦ h ▸ le_rfl⟩
      simp [heq]
    · intro h hh hnot
      obtain ⟨hah, hhb⟩ := mem_Icc.1 hh
      by_cases hstep : ∀ i ∈ h.support, h i ≤ a i + 1
      · exfalso; apply hnot; rw [mem_map]
        have hstep' : ∀ i, h i ≤ a i + 1 := (forall_le_add_one_iff a h).2 hstep
        refine ⟨(h - a).support, mem_powerset.2 fun i hi ↦ ?_, ?_⟩
        · rw [Finsupp.mem_support_iff, Finsupp.tsub_apply] at hi ⊢
          have hhi := hhb i; omega
        · ext i; rw [hemb_apply]
          have h1 := hah i; have h2 := hstep' i
          split_ifs with hit
          · have hit' := Finsupp.mem_support_iff.1 hit; rw [Finsupp.tsub_apply] at hit'; omega
          · have hit' := Finsupp.notMem_support_iff.1 hit; rw [Finsupp.tsub_apply] at hit'; omega
      · rw [ite_eq_right (fun hc ↦ hstep hc.2), zero_mul]
  have heq : ν = mu 𝕜 := left_inv_eq_right_inv hν (zeta_mul_mu (𝕜 := 𝕜) (α := ι →₀ ℕ))
  rw [(congr_fun (DFunLike.congr_fun heq f) g).symm]
  exact if_congr (and_congr_right' (forall_le_add_one_iff f g).symm) rfl rfl

/-- **Arithmetic Möbius bridge**: for nonzero integers $a, b \in \mathbb{N} \setminus \{0\}$,
evaluating the incidence-algebra Möbius function of $\mathbb{N} \to_0 \mathbb{N}$ on prime
factorizations recovers `ArithmeticFunction.moebius (b / a)` when $a \mid b$ and $0$ otherwise. -/
theorem mu_factorization_eq_moebius {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    mu ℤ a.factorization b.factorization =
      if a ∣ b then ArithmeticFunction.moebius (b / a) else 0 := by
  classical
  rw [mu_finsupp_nat_apply]
  by_cases hdvd : a ∣ b
  · have hle : a.factorization ≤ b.factorization := (Nat.factorization_le_iff_dvd ha hb).2 hdvd
    have hq0 : b / a ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hb.bot_lt hdvd) ha.bot_lt).ne'
    have hfac : b.factorization = a.factorization + (b / a).factorization := by
      rw [← Nat.factorization_mul ha hq0, Nat.mul_div_cancel' hdvd]
    have hsq : (∀ p, b.factorization p ≤ a.factorization p + 1) ↔ Squarefree (b / a) := by
      rw [Nat.squarefree_iff_factorization_le_one hq0, hfac]
      exact forall_congr' fun p ↦ by rw [_root_.add_apply]; omega
    simp only [hdvd, hle, true_and, ↓reduceIte, hsq]
    split_ifs with hsqf
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsqf, ← Nat.factorization_div hdvd,
        Nat.support_factorization]
      change (-1 : ℤ) ^ ArithmeticFunction.cardDistinctFactors (b / a) = _
      rw [(ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hq0).2 hsqf]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsqf]
  · simp [hdvd, mt (Nat.factorization_le_iff_dvd ha hb).1 hdvd]

/-- Specialization of `mu_factorization_eq_moebius` at $a = 1$: for every nonzero natural number
$n$, $\mu(0, \mathrm{factorization}(n)) = \mu_{\mathrm{arith}}(n)$. -/
theorem mu_zero_factorization_eq_moebius {n : ℕ} (hn : n ≠ 0) :
    mu ℤ (0 : ℕ →₀ ℕ) n.factorization = ArithmeticFunction.moebius n := by
  simpa using mu_factorization_eq_moebius one_ne_zero hn

end FinsuppArithmetic
/-! ### Stanley's zeta-power polynomial and combinatorial reciprocity -/

section ZetaPolynomial

private lemma eval_choose_X (k : ℕ) (r : ℚ) :
    (Ring.choose (X : ℚ[X]) k).eval r = Ring.choose r k := by
  simpa using Ring.map_choose (evalRingHom r) (X : ℚ[X]) k

private lemma degree_choose_X (k : ℕ) : (Ring.choose (X : ℚ[X]) k).degree = k := by
  have hsm : (descPochhammer ℤ k).smeval (X : ℚ[X]) = descPochhammer ℚ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, smeval_mul, ih, descPochhammer_succ_right,
        smeval_sub, smeval_X, smeval_natCast, pow_one, pow_zero, nsmul_eq_mul, mul_one]
  have h1 : (k.factorial : ℚ) • Ring.choose (X : ℚ[X]) k = descPochhammer ℚ k := by
    rw [Nat.cast_smul_eq_nsmul, ← Ring.descPochhammer_eq_factorial_smul_choose, hsm]
  have hne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  have hch : Ring.choose (X : ℚ[X]) k = C ((k.factorial : ℚ)⁻¹) * descPochhammer ℚ k := by
    rw [← smul_eq_C_mul, ← h1, inv_smul_smul₀ hne]
  rw [hch, degree_C_mul (inv_ne_zero hne), TauCeti.descPochhammer_degree]

private lemma eq_of_forall_eval_natCast_eq {p q : ℚ[X]}
    (h : ∀ n : ℕ, p.eval (n : ℚ) = q.eval (n : ℚ)) : p = q :=
  eq_of_infinite_eval_eq p q (Set.infinite_of_injective_forall_mem
    (f := (Nat.cast : ℕ → ℚ)) Nat.cast_injective fun n ↦ by simpa using h n)

private lemma sum_incidence_apply {ι 𝕜 α : Type*} [AddCommMonoid 𝕜] [LE α] (s : Finset ι)
    (f : ι → IncidenceAlgebra 𝕜 α) (a b : α) :
    (∑ i ∈ s, f i) a b = ∑ i ∈ s, f i a b := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, add_apply, ih]

/-- **Stanley's interval zeta-power polynomial** $Z_\alpha(a, b; X) \in \mathbb{Q}[X]$ of a locally
finite partial order, defined as $\sum_{k=0}^{|(a, b]|} \eta^k(a, b) \binom{X}{k}$ using
`IncidenceAlgebra.strictZeta` and `Ring.choose (X : ℚ[X]) k`. -/
noncomputable def zetaPowerPoly {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] (a b : α) : ℚ[X] :=
  ∑ k ∈ range (#(Ioc a b) + 1),
    C (((strictZeta ℚ : IncidenceAlgebra ℚ α) ^ k) a b) * Ring.choose (X : ℚ[X]) k

/-- Explicit sum expansion for `IncidenceAlgebra.zetaPowerPoly`. -/
theorem zetaPowerPoly_def {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] (a b : α) :
    zetaPowerPoly a b =
      ∑ k ∈ range (#(Ioc a b) + 1),
        C (((strictZeta ℚ : IncidenceAlgebra ℚ α) ^ k) a b) * Ring.choose (X : ℚ[X]) k := rfl

/-- When $a \not\le b$, the interval zeta-power polynomial `zetaPowerPoly a b` vanishes. -/
theorem zetaPowerPoly_of_not_le {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] {a b : α} (h : ¬ a ≤ b) :
    zetaPowerPoly a b = 0 := by
  simp [zetaPowerPoly_def, Ioc_eq_empty (fun hh ↦ h hh.le), show a ≠ b from fun hh ↦ h hh.le]

/-- On the diagonal $a = b$, the interval zeta-power polynomial `zetaPowerPoly a a` equals $1$. -/
@[simp]
theorem zetaPowerPoly_self {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] (a : α) :
    zetaPowerPoly a a = 1 := by
  simp [zetaPowerPoly_def]

/-- Degree bound for `IncidenceAlgebra.zetaPowerPoly`: $\deg Z_\alpha(a, b; X) \le |(a, b]|$. -/
theorem degree_zetaPowerPoly_le {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] (a b : α) :
    (zetaPowerPoly a b).degree ≤ #(Ioc a b) := by
  refine (degree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ (degree_mul_le _ _).trans ?_)
  have hk_le : (k : WithBot ℕ) ≤ #(Ioc a b) :=
    WithBot.coe_le_coe.2 (Nat.lt_succ_iff.1 (mem_range.1 hk))
  simpa using (add_le_add degree_C_le (degree_choose_X k).le).trans (by simpa using hk_le)

/-- **Rational-exponent zeta element** $\zeta^{(r)} \in I(\alpha, \mathbb{Q})$ for
$r \in \mathbb{Q}$, defined pointwise by evaluating `zetaPowerPoly a b` at $r$. -/
noncomputable def zetaRatPow {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] (r : ℚ) : IncidenceAlgebra ℚ α where
  toFun a b := (zetaPowerPoly a b).eval r
  eq_zero_of_not_le' _ _ h := by rw [zetaPowerPoly_of_not_le h, eval_zero]

/-- Function-level unfolding equation for `IncidenceAlgebra.zetaRatPow`. -/
theorem zetaRatPow_def {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] (r : ℚ) :
    ⇑(zetaRatPow r : IncidenceAlgebra ℚ α) = fun a b ↦ (zetaPowerPoly a b).eval r := rfl

/-- Pointwise evaluation of `IncidenceAlgebra.zetaRatPow`. -/
@[simp, grind =]
theorem zetaRatPow_apply {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] (r : ℚ) (a b : α) :
    zetaRatPow r a b = (zetaPowerPoly a b).eval r := rfl

/-- **Natural-number power interpolation**: for every $n \in \mathbb{N}$, evaluating
`zetaPowerPoly a b` at $n$ recovers the $n$-th convolution power $(\zeta_{\mathbb{Q}}^n)(a, b)$. -/
@[simp]
theorem eval_natCast_zetaPowerPoly {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] [DecidableLE α] (a b : α) (n : ℕ) :
    (zetaPowerPoly a b).eval (n : ℚ) = ((zeta ℚ : IncidenceAlgebra ℚ α) ^ n) a b := by
  set η : IncidenceAlgebra ℚ α := strictZeta ℚ
  have hpow : (zeta ℚ : IncidenceAlgebra ℚ α) ^ n =
      ∑ k ∈ range (n + 1), n.choose k • η ^ k := by
    rw [← strictZeta_add_one, (Commute.one_right η).add_pow]
    exact sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, ← nsmul_eq_mul']
  rw [hpow, sum_incidence_apply]
  simp only [zetaPowerPoly_def, eval_finsetSum, eval_mul, eval_C, eval_choose_X,
    Ring.choose_natCast]
  set M := max (#(Ioc a b)) n
  have h1 : ∑ k ∈ range (#(Ioc a b) + 1), ((η ^ k) a b) * (n.choose k : ℚ) =
      ∑ k ∈ range (M + 1), ((η ^ k) a b) * (n.choose k : ℚ) := by
    refine sum_subset (range_mono (Nat.add_le_add_right (le_max_left _ _) 1)) fun k _ hk ↦ ?_
    have hlt : #(Ioc a b) < k := by rw [mem_range] at hk; omega
    rw [strictZeta_pow_apply_eq_zero_of_card_Ioc_lt hlt, zero_mul]
  have h2 : ∑ k ∈ range (n + 1), (n.choose k • η ^ k) a b =
      ∑ k ∈ range (M + 1), ((η ^ k) a b) * (n.choose k : ℚ) := by
    rw [← sum_subset (range_mono (Nat.add_le_add_right (le_max_right _ _) 1))]
    · exact sum_congr rfl fun k _ ↦ by rw [constSMul_apply, nsmul_eq_mul, mul_comm]
    · intro k _ hk
      have hlt : n < k := by rw [mem_range] at hk; omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
  rw [h1, h2]

/-- Evaluating `zetaPowerPoly a b` at $0$ gives `(1 : IncidenceAlgebra ℚ α) a b`. -/
@[simp]
theorem eval_zero_zetaPowerPoly {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] (a b : α) :
    (zetaPowerPoly a b).eval 0 = (1 : IncidenceAlgebra ℚ α) a b := by
  let : DecidableLE α := Classical.decRel _
  simpa using eval_natCast_zetaPowerPoly a b 0

/-- Evaluating `zetaPowerPoly a b` at $1$ gives `zeta ℚ a b`. -/
@[simp]
theorem eval_one_zetaPowerPoly {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] [DecidableLE α] (a b : α) :
    (zetaPowerPoly a b).eval 1 = zeta ℚ a b := by
  simpa using eval_natCast_zetaPowerPoly a b 1

/-- **Multichain interpolation**: for every $k \in \mathbb{N}$, evaluating `zetaPowerPoly a b` at
$k + 1$ counts $k$-step interval multichains $a \le x_0 \le \dots \le x_{k-1} \le b$. -/
theorem eval_succ_zetaPowerPoly {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] [DecidableLE α] (a b : α) (k : ℕ) :
    (zetaPowerPoly a b).eval (k + 1 : ℚ) = #(intervalMultichains a b k) := by
  rw [← Nat.cast_add_one, eval_natCast_zetaPowerPoly, zeta_pow_succ_apply]

/-- **Uniqueness of the zeta-power polynomial**: any polynomial $P \in \mathbb{Q}[X]$ whose
evaluations on $\mathbb{N}$ agree with $(\zeta_{\mathbb{Q}}^n)(a, b)$ equals `zetaPowerPoly a b`. -/
theorem eq_zetaPowerPoly_of_eval_natCast_eq {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] [DecidableLE α] {a b : α} {P : ℚ[X]}
    (hP : ∀ n : ℕ, P.eval (n : ℚ) = ((zeta ℚ : IncidenceAlgebra ℚ α) ^ n) a b) :
    P = zetaPowerPoly a b :=
  eq_of_forall_eval_natCast_eq fun n ↦ (hP n).trans (eval_natCast_zetaPowerPoly a b n).symm

/-- **Stanley's combinatorial reciprocity**: evaluating `zetaPowerPoly a b` at $-1$ recovers the
rational Möbius value `mu ℚ a b`. -/
@[simp]
theorem eval_neg_one_zetaPowerPoly {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] (a b : α) :
    (zetaPowerPoly a b).eval (-1 : ℚ) = mu ℚ a b := by
  have hchoose (k : ℕ) : Ring.choose (-1 : ℚ) k = (-1 : ℚ) ^ k := by
    have hneg : ((Int.negOnePow k : ℤ) : ℚ) = (-1 : ℚ) ^ k := by
      rw [Int.coe_negOnePow, Int.natAbs_natCast]
    rw [Ring.choose_neg' (1 : ℚ) k, Ring.multichoose_one, Units.smul_def, zsmul_one, hneg]
  rw [zetaPowerPoly_def, eval_finsetSum, mu_apply_eq_sum_strictZeta_pow (Nat.lt_succ_self _)]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C, eval_choose_X, hchoose, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, mul_comm]

/-- At exponent $0$, `zetaRatPow 0` is the multiplicative identity `1`. -/
@[simp]
theorem zetaRatPow_zero {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] :
    (zetaRatPow 0 : IncidenceAlgebra ℚ α) = 1 := by
  ext a b _; exact eval_zero_zetaPowerPoly a b

/-- At exponent $-1$, `zetaRatPow (-1)` equals the Möbius element `mu ℚ`. -/
@[simp]
theorem zetaRatPow_neg_one {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] :
    (zetaRatPow (-1) : IncidenceAlgebra ℚ α) = mu ℚ := by
  ext a b _; exact eval_neg_one_zetaPowerPoly a b

/-- Pointwise Chu–Vandermonde convolution identity for `IncidenceAlgebra.zetaPowerPoly` at
rational arguments $r, s \in \mathbb{Q}$. -/
theorem eval_add_zetaPowerPoly {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] (a b : α) (r s : ℚ) :
    (zetaPowerPoly a b).eval (r + s) =
      ∑ c ∈ Icc a b, (zetaPowerPoly a c).eval r * (zetaPowerPoly c b).eval s := by
  let : DecidableLE α := Classical.decRel _
  have hstep1 (n : ℕ) :
      (zetaPowerPoly a b).eval (r + (n : ℚ)) =
        ∑ c ∈ Icc a b, (zetaPowerPoly a c).eval r * (zetaPowerPoly c b).eval (n : ℚ) := by
    have hpoly :
        (zetaPowerPoly a b).comp (X + C (n : ℚ)) =
          ∑ c ∈ Icc a b, zetaPowerPoly a c * C ((zetaPowerPoly c b).eval (n : ℚ)) := by
      refine eq_of_forall_eval_natCast_eq fun m ↦ ?_
      simp only [eval_comp, eval_add, eval_X, eval_C, eval_finsetSum, eval_mul]
      rw [← Nat.cast_add, eval_natCast_zetaPowerPoly, pow_add, mul_apply]
      exact sum_congr rfl fun c _ ↦ by rw [eval_natCast_zetaPowerPoly, eval_natCast_zetaPowerPoly]
    simpa [eval_comp, eval_finsetSum] using congr_arg (eval r) hpoly
  have hpoly2 :
      (zetaPowerPoly a b).comp (C r + X) =
        ∑ c ∈ Icc a b, C ((zetaPowerPoly a c).eval r) * zetaPowerPoly c b :=
    eq_of_forall_eval_natCast_eq fun n ↦ by simpa [eval_comp, eval_finsetSum] using hstep1 n
  simpa [eval_comp, eval_finsetSum] using congr_arg (eval s) hpoly2

/-- **Rational-exponent convolution group law**: $\zeta^{(r + s)} = \zeta^{(r)} * \zeta^{(s)}$ in
`IncidenceAlgebra ℚ α` for all $r, s \in \mathbb{Q}$. -/
theorem zetaRatPow_add {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] (r s : ℚ) :
    (zetaRatPow (r + s) : IncidenceAlgebra ℚ α) = zetaRatPow r * zetaRatPow s := by
  ext a b _; exact eval_add_zetaPowerPoly a b r s

/-- Right inverse identity $\zeta^{(r)} * \zeta^{(-r)} = 1$ in `IncidenceAlgebra ℚ α`. -/
@[simp]
theorem zetaRatPow_mul_neg {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] (r : ℚ) :
    (zetaRatPow r * zetaRatPow (-r) : IncidenceAlgebra ℚ α) = 1 := by
  rw [← zetaRatPow_add, add_neg_cancel, zetaRatPow_zero]

/-- Left inverse identity $\zeta^{(-r)} * \zeta^{(r)} = 1$ in `IncidenceAlgebra ℚ α`. -/
@[simp]
theorem zetaRatPow_neg_mul {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] (r : ℚ) :
    (zetaRatPow (-r) * zetaRatPow r : IncidenceAlgebra ℚ α) = 1 := by
  rw [← zetaRatPow_add, neg_add_cancel, zetaRatPow_zero]

/-- Every rational-exponent zeta element `zetaRatPow r` is a two-sided unit in
`IncidenceAlgebra ℚ α` with inverse `zetaRatPow (-r)`. -/
theorem isUnit_zetaRatPow {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] (r : ℚ) :
    IsUnit (zetaRatPow r : IncidenceAlgebra ℚ α) :=
  ⟨⟨zetaRatPow r, zetaRatPow (-r), zetaRatPow_mul_neg r, zetaRatPow_neg_mul r⟩, rfl⟩

/-- **Negative integer power evaluation**: for every $m \in \mathbb{N}$, evaluating
`zetaPowerPoly a b` at $-m$ recovers the $m$-th convolution power $(\mu_{\mathbb{Q}}^m)(a, b)$. -/
theorem eval_neg_natCast_zetaPowerPoly {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] (a b : α) (m : ℕ) :
    (zetaPowerPoly a b).eval (-(m : ℚ)) = ((mu ℚ : IncidenceAlgebra ℚ α) ^ m) a b := by
  have hpow : (zetaRatPow (-(m : ℚ)) : IncidenceAlgebra ℚ α) = (mu ℚ) ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_add_one, neg_add, zetaRatPow_add, ih, zetaRatPow_neg_one, pow_succ]
  exact congr_fun (DFunLike.congr_fun hpow a) b

/-- **Product multiplicativity of the zeta-power polynomial**: on $\alpha \times \beta$,
$Z_{\alpha \times \beta}((a_1, b_1), (a_2, b_2); X) = Z_\alpha(a_1, a_2; X)\, Z_\beta(b_1, b_2; X)$.
-/
theorem zetaPowerPoly_prod {α β : Type*} [PartialOrder α] [PartialOrder β]
    [LocallyFiniteOrder α] [LocallyFiniteOrder β]
    [DecidableEq α] [DecidableEq β] [DecidableLE α] [DecidableLE β]
    [DecidableLT α] [DecidableLT β] [DecidableLT (α × β)] (p q : α × β) :
    zetaPowerPoly p q = zetaPowerPoly p.1 q.1 * zetaPowerPoly p.2 q.2 := by
  refine eq_of_forall_eval_natCast_eq fun n ↦ ?_
  rw [eval_mul, eval_natCast_zetaPowerPoly, eval_natCast_zetaPowerPoly, eval_natCast_zetaPowerPoly]
  have hpow : ((zeta ℚ : IncidenceAlgebra ℚ (α × β)) ^ n) =
      ((zeta ℚ : IncidenceAlgebra ℚ α) ^ n).prod ((zeta ℚ : IncidenceAlgebra ℚ β) ^ n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, pow_succ, ih, ← zeta_prod_zeta, prod_mul_prod]
  rw [hpow, prod_apply]

/-- **Boolean closed form of the zeta-power polynomial**: for comparable finite sets
$s \subseteq t$ of any index type $\iota$, $Z(s, t; X) = X^{|t \setminus s|}$. -/
theorem zetaPowerPoly_finset_of_subset {ι : Type*} [DecidableEq ι]
    {s t : Finset ι} (hst : s ⊆ t) :
    zetaPowerPoly s t = X ^ #(t \ s) := by
  refine eq_of_forall_eval_natCast_eq fun n ↦ ?_
  rw [eval_natCast_zetaPowerPoly, eval_pow, eval_X]
  induction n generalizing s with
  | zero =>
    rw [pow_zero, one_apply, Nat.cast_zero]
    have heq : (s = t) ↔ (#(t \ s) = 0) :=
      ⟨fun h ↦ card_eq_zero.2 (sdiff_eq_empty_iff_subset.2 (h ▸ Subset.rfl)),
       fun h ↦ Subset.antisymm hst (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h))⟩
    by_cases h : s = t
    · rw [ite_eq_left h, heq.1 h, pow_zero]
    · rw [ite_eq_right h, zero_pow (mt heq.2 h)]
  | succ n ih =>
    rw [pow_succ', mul_apply]
    have hsum : ∑ u ∈ Icc s t,
        (zeta ℚ : IncidenceAlgebra ℚ (Finset ι)) s u *
          ((zeta ℚ : IncidenceAlgebra ℚ (Finset ι)) ^ n) u t =
        ∑ v ∈ (t \ s).powerset, (1 : ℚ) ^ #v * (n : ℚ) ^ #((t \ s) \ v) := by
      refine sum_nbij' (fun u ↦ u \ s) (fun v ↦ s ∪ v)
        (fun u hu ↦ mem_powerset.2 (sdiff_subset_sdiff (mem_Icc.1 hu).2 Subset.rfl))
        (fun v hv ↦ mem_Icc.2 ⟨subset_union_left,
          union_subset hst ((mem_powerset.1 hv).trans sdiff_subset)⟩)
        (fun u hu ↦ union_sdiff_of_subset (mem_Icc.1 hu).1)
        (fun v hv ↦ union_sdiff_cancel_left (disjoint_sdiff.mono_right (mem_powerset.1 hv)))
        (fun u hu ↦ ?_)
      obtain ⟨hsu, hut⟩ := mem_Icc.1 hu
      rw [zeta_of_le hsu, one_mul, ih hut, one_pow, one_mul]
      have hsdiff : t \ u = (t \ s) \ (u \ s) := by
        ext x; simp only [mem_sdiff]
        exact ⟨fun ⟨hxt, hxu⟩ ↦ ⟨⟨hxt, fun hxs ↦ hxu (hsu hxs)⟩, fun hxus ↦ hxu hxus.1⟩,
          fun ⟨⟨hxt, hxs⟩, hxus⟩ ↦ ⟨hxt, fun hxu ↦ hxus ⟨hxu, hxs⟩⟩⟩
      rw [hsdiff]
    have hprod := Finset.prod_add (fun _ : ι ↦ (1 : ℚ)) (fun _ : ι ↦ (n : ℚ)) (t \ s)
    simp only [prod_const] at hprod
    rw [hsum, ← hprod, Nat.cast_add, Nat.cast_one, add_comm]

end ZetaPolynomial
/-! ### Domain-authentic non-vacuity witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on the bounded suspension `WithBot (WithTop (Fin 2))` and on
`Fin 2 ⊕ Fin 2`, exhibiting $\chi(\widehat{\mathrm{Fin}\,2}) = 0$ and
$\chi(\widehat{\mathrm{Fin}\,2 \oplus \mathrm{Fin}\,2}) = 1$. -/
theorem withBot_withTop_fin2_and_disjoint_witness :
    eulerChar ℤ (WithBot (WithTop (Fin 2))) = 0 ∧
      eulerChar ℤ (WithBot (WithTop (Fin 2 ⊕ Fin 2))) = 1 := by
  have hfin2 : ∑ x : Fin 2, ∑ y : Fin 2, mu ℤ x y = 1 := by
    rw [Fin.sum_univ_two]; simp only [Fin.sum_univ_two, mu_self]
    have h01 : mu ℤ (0 : Fin 2) 1 = -1 :=
      mu_eq_neg_one_of_covBy ℤ ⟨by decide, fun c h0 h1 ↦ by fin_cases c <;> simp_all⟩
    have h10 : mu ℤ (1 : Fin 2) 0 = 0 := apply_eq_zero_of_not_le (by decide) _
    rw [h01, h10]; norm_num
  refine ⟨by rw [eulerChar_withBot_withTop, hfin2]; norm_num, ?_⟩
  rw [eulerChar_withBot_withTop, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, mu_inl_inl, mu_inl_inr, mu_inr_inl, mu_inr_inr,
    sum_const_zero, add_zero, zero_add, hfin2]
  norm_num

/-- Concrete non-vacuity witness for the prime-factorization Möbius bridge on `ℕ →₀ ℕ` over `ℤ`,
exhibiting values $+1$ at $b = 6$, $-1$ at $b = 2$, and $0$ at $b = 12$. -/
theorem factorization_moebius_witness :
    mu ℤ (1 : ℕ).factorization (6 : ℕ).factorization = 1 ∧
      mu ℤ (1 : ℕ).factorization (2 : ℕ).factorization = -1 ∧
      mu ℤ (1 : ℕ).factorization (12 : ℕ).factorization = 0 := by
  have h6 : ArithmeticFunction.moebius 6 = 1 := by
    change ArithmeticFunction.moebius (2 * 3) = 1
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide),
      ArithmeticFunction.moebius_apply_prime Nat.prime_two,
      ArithmeticFunction.moebius_apply_prime Nat.prime_three]
    norm_num
  have h2 : ArithmeticFunction.moebius 2 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have h12 : ArithmeticFunction.moebius 12 = 0 := by
    refine ArithmeticFunction.moebius_eq_zero_of_not_squarefree ?_
    rw [Nat.squarefree_iff_prime_squarefree]; push Not
    exact ⟨2, Nat.prime_two, by decide⟩
  exact ⟨by rw [mu_factorization_eq_moebius (by decide) (by decide), ite_eq_left (one_dvd 6),
    Nat.div_one, h6],
    by rw [mu_factorization_eq_moebius (by decide) (by decide), ite_eq_left (one_dvd 2),
      Nat.div_one, h2],
    by rw [mu_factorization_eq_moebius (by decide) (by decide), ite_eq_left (one_dvd 12),
      Nat.div_one, h12]⟩

/-- Concrete non-vacuity witness for Stanley's zeta-power polynomial and rational-exponent zeta
elements on `Finset (Fin 3)`, exhibiting `eval (-1) = -1` and `zetaRatPow (1 / 2) ∅ univ = 1 / 8`.
-/
theorem zetaPowerPoly_finset_fin3_witness :
    (zetaPowerPoly (∅ : Finset (Fin 3)) univ).eval (-1 : ℚ) = -1 ∧
      zetaRatPow (1 / 2 : ℚ) (∅ : Finset (Fin 3)) univ = 1 / 8 ∧
      (zetaRatPow (1 / 2 : ℚ) * zetaRatPow (1 / 2 : ℚ) :
        IncidenceAlgebra ℚ (Finset (Fin 3))) ∅ univ = 1 := by
  have hcard : #((univ : Finset (Fin 3)) \ ∅) = 3 := by decide
  have hpoly : zetaPowerPoly (∅ : Finset (Fin 3)) univ = X ^ 3 := by
    rw [zetaPowerPoly_finset_of_subset (empty_subset univ), hcard]
  refine ⟨by rw [hpoly, eval_pow, eval_X]; norm_num,
    by rw [zetaRatPow_apply, hpoly, eval_pow, eval_X]; norm_num, ?_⟩
  have hhalf : (1 / 2 : ℚ) + 1 / 2 = 1 := by norm_num
  rw [← zetaRatPow_add, hhalf, zetaRatPow_apply, eval_one_zetaPowerPoly,
    zeta_of_le (empty_subset univ)]

end Witnesses
end IncidenceAlgebra
