module

public import PaperLib.SetTheory.Ordinal.CantorNormalForm
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Hessenberg Natural Sum and Natural Product on Ordinals

This module formalizes the Hessenberg natural sum $\alpha \# \beta$ (`Ordinal.nadd`), the
finite-list natural sum (`Ordinal.naddList`), the monoid-algebra convolution of base-$\omega$
Cantor normal forms (`Ordinal.cnfMul`), and the Hessenberg natural product $\alpha \otimes \beta$
(`Ordinal.nmul`) on ordinals, together with their commutative semiring laws, strict monotonicity
and cancellation properties, principal $\omega$-power closure, and upper-bound comparisons with
standard ordinal addition and multiplication (`Ordinal.add_le_nadd`, `Ordinal.mul_le_nmul`).

## Main declarations

- `Ordinal.nadd`: Hessenberg natural sum $\alpha \# \beta$ on `Ordinal`.
- `Ordinal.naddList`: finite-list Hessenberg natural sum on `List Ordinal`.
- `Ordinal.nadd_comm`, `Ordinal.nadd_assoc`, `Ordinal.nadd_zero`, `Ordinal.zero_nadd`,
  `Ordinal.strictMono_nadd_right`, `Ordinal.strictMono_nadd_left`, `Ordinal.add_le_nadd`:
  commutative monoid, strict monotonicity, and upper-bound properties of `Ordinal.nadd`.
- `Ordinal.cnfMul`: convolution of base-$\omega$ Cantor normal forms with respect to
  `Ordinal.nadd`.
- `Ordinal.nmul`: Hessenberg natural product $\alpha \otimes \beta$ on `Ordinal`.
- `Ordinal.nmul_comm`, `Ordinal.nmul_assoc`, `Ordinal.nmul_one`, `Ordinal.one_nmul`,
  `Ordinal.nmul_zero`, `Ordinal.zero_nmul`, `Ordinal.nadd_nmul`, `Ordinal.nmul_nadd`,
  `Ordinal.nmul_lt_nmul_of_pos_left`, `Ordinal.nmul_lt_nmul_of_pos_right`, `Ordinal.mul_le_nmul`:
  commutative semiring, strict monotonicity, and upper-bound properties of `Ordinal.nmul`.

## References

* Labib Haddad, *A propos des nombres de Conway: Lettre à un ami*, arXiv:2101.11790 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

section HessenbergNaturalSum

/- Explicit universe `u` fixes a single ordinal universe `Ordinal.{u} : Type (u + 1)`. -/
universe u

namespace Ordinal

/-- The Hessenberg natural sum (commutative sum) $\alpha \# \beta$ of two ordinals $\alpha$ and
$\beta$, defined by adding their base-$\omega$ Cantor normal form coefficient functions
pointwise. -/
noncomputable def nadd (α β : Ordinal.{u}) : Ordinal.{u} :=
  cnfEval (cnfCoeff α + cnfCoeff β)

/-- Unfolding identity for `Ordinal.nadd`. -/
lemma nadd_def (α β : Ordinal.{u}) : nadd α β = cnfEval (cnfCoeff α + cnfCoeff β) := rfl

/-- The base-$\omega$ Cantor normal form coefficient function of $\alpha \# \beta$ is the pointwise
sum of the coefficient functions of $\alpha$ and $\beta$. -/
@[simp, grind =]
lemma cnfCoeff_nadd (α β : Ordinal.{u}) :
    cnfCoeff (nadd α β) = cnfCoeff α + cnfCoeff β := by
  simp [nadd]

/-- Evaluating the pointwise sum of two coefficient functions $f_1 + f_2$ equals the Hessenberg
natural sum of their evaluations. -/
@[simp, grind =]
lemma cnfEval_add_eq_nadd (f₁ f₂ : Ordinal.{u} →₀ ℕ) :
    cnfEval (f₁ + f₂) = nadd (cnfEval f₁) (cnfEval f₂) := by
  simp [nadd]

/-- The Hessenberg natural sum is commutative: $\alpha \# \beta = \beta \# \alpha$. -/
theorem nadd_comm (α β : Ordinal.{u}) : nadd α β = nadd β α := by
  simp only [nadd, add_comm]

/-- The Hessenberg natural sum is associative:
$(\alpha \# \beta) \# \gamma = \alpha \# (\beta \# \gamma)$. -/
theorem nadd_assoc (α β γ : Ordinal.{u}) : nadd (nadd α β) γ = nadd α (nadd β γ) := by
  simp only [nadd, cnfCoeff_cnfEval, add_assoc]

/-- Right identity for the Hessenberg natural sum: $\alpha \# 0 = \alpha$. -/
@[simp, grind =]
theorem nadd_zero (α : Ordinal.{u}) : nadd α 0 = α := by
  simp [nadd]

/-- Left identity for the Hessenberg natural sum: $0 \# \alpha = \alpha$. -/
@[simp, grind =]
theorem zero_nadd (α : Ordinal.{u}) : nadd 0 α = α := by
  simp [nadd]

/-- Left commutativity for the Hessenberg natural sum:
$\alpha \# (\beta \# \gamma) = \beta \# (\alpha \# \gamma)$. -/
theorem nadd_left_comm (α β γ : Ordinal.{u}) : nadd α (nadd β γ) = nadd β (nadd α γ) := by
  rw [← nadd_assoc, nadd_comm α β, nadd_assoc]

/-- Right commutativity for the Hessenberg natural sum:
$(\alpha \# \beta) \# \gamma = (\alpha \# \gamma) \# \beta$. -/
theorem nadd_right_comm (α β γ : Ordinal.{u}) : nadd (nadd α β) γ = nadd (nadd α γ) β := by
  rw [nadd_assoc, nadd_comm β γ, ← nadd_assoc]

/-- For every ordinal $\alpha$, the map $\beta \mapsto \alpha \# \beta$ is strictly monotone. -/
theorem strictMono_nadd_right (α : Ordinal.{u}) : StrictMono (nadd α) := by
  intro β γ hlt
  obtain ⟨e₀, he₀, heq⟩ := lt_iff_exists_cnfCoeff_lt.mp hlt
  rw [lt_iff_exists_cnfCoeff_lt]
  refine ⟨e₀, ?_, fun e he ↦ ?_⟩
  · simp only [cnfCoeff_nadd, add_apply]
    omega
  · simp only [cnfCoeff_nadd, add_apply, heq e he]

/-- For every ordinal $\beta$, the map $\alpha \mapsto \alpha \# \beta$ is strictly monotone. -/
theorem strictMono_nadd_left (β : Ordinal.{u}) : StrictMono (fun α : Ordinal.{u} ↦ nadd α β) := by
  intro α₁ α₂ hlt
  dsimp only
  rw [nadd_comm α₁ β, nadd_comm α₂ β]
  exact strictMono_nadd_right β hlt

/-- Left strict-inequality cancellation for the Hessenberg natural sum:
$\alpha \# \beta < \alpha \# \gamma \iff \beta < \gamma$. -/
@[simp, grind =]
lemma nadd_lt_nadd_iff_left (α : Ordinal.{u}) {β γ : Ordinal.{u}} :
    nadd α β < nadd α γ ↔ β < γ :=
  (strictMono_nadd_right α).lt_iff_lt

/-- Right strict-inequality cancellation for the Hessenberg natural sum:
$\alpha_1 \# \beta < \alpha_2 \# \beta \iff \alpha_1 < \alpha_2$. -/
@[simp, grind =]
lemma nadd_lt_nadd_iff_right (β : Ordinal.{u}) {α₁ α₂ : Ordinal.{u}} :
    nadd α₁ β < nadd α₂ β ↔ α₁ < α₂ :=
  (strictMono_nadd_left β).lt_iff_lt

/-- Left weak-inequality cancellation for the Hessenberg natural sum:
$\alpha \# \beta \le \alpha \# \gamma \iff \beta \le \gamma$. -/
@[simp, grind =]
lemma nadd_le_nadd_iff_left (α : Ordinal.{u}) {β γ : Ordinal.{u}} :
    nadd α β ≤ nadd α γ ↔ β ≤ γ :=
  (strictMono_nadd_right α).le_iff_le

/-- Right weak-inequality cancellation for the Hessenberg natural sum:
$\alpha_1 \# \beta \le \alpha_2 \# \beta \iff \alpha_1 \le \alpha_2$. -/
@[simp, grind =]
lemma nadd_le_nadd_iff_right (β : Ordinal.{u}) {α₁ α₂ : Ordinal.{u}} :
    nadd α₁ β ≤ nadd α₂ β ↔ α₁ ≤ α₂ :=
  (strictMono_nadd_left β).le_iff_le

/-- Left equality cancellation for the Hessenberg natural sum:
$\alpha \# \beta = \alpha \# \gamma \iff \beta = \gamma$. -/
@[simp, grind =]
lemma nadd_inj_left (α : Ordinal.{u}) {β γ : Ordinal.{u}} :
    nadd α β = nadd α γ ↔ β = γ :=
  (strictMono_nadd_right α).injective.eq_iff

/-- Right equality cancellation for the Hessenberg natural sum:
$\alpha_1 \# \beta = \alpha_2 \# \beta \iff \alpha_1 = \alpha_2$. -/
@[simp, grind =]
lemma nadd_inj_right (β : Ordinal.{u}) {α₁ α₂ : Ordinal.{u}} :
    nadd α₁ β = nadd α₂ β ↔ α₁ = α₂ :=
  (strictMono_nadd_left β).injective.eq_iff

/-- Joint monotonicity of the Hessenberg natural sum: if $\alpha_1 \le \alpha_2$ and
$\beta_1 \le \beta_2$, then $\alpha_1 \# \beta_1 \le \alpha_2 \# \beta_2$. -/
lemma nadd_le_nadd {α₁ α₂ β₁ β₂ : Ordinal.{u}} (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂) :
    nadd α₁ β₁ ≤ nadd α₂ β₂ :=
  ((strictMono_nadd_left β₁).monotone hα).trans ((strictMono_nadd_right α₂).monotone hβ)

/-- Strict-left, weak-right monotonicity of the Hessenberg natural sum: if $\alpha_1 < \alpha_2$
and $\beta_1 \le \beta_2$, then $\alpha_1 \# \beta_1 < \alpha_2 \# \beta_2$. -/
lemma nadd_lt_nadd_of_lt_of_le {α₁ α₂ β₁ β₂ : Ordinal.{u}} (hα : α₁ < α₂) (hβ : β₁ ≤ β₂) :
    nadd α₁ β₁ < nadd α₂ β₂ :=
  (strictMono_nadd_left β₁ hα).trans_le ((strictMono_nadd_right α₂).monotone hβ)

/-- Weak-left, strict-right monotonicity of the Hessenberg natural sum: if $\alpha_1 \le \alpha_2$
and $\beta_1 < \beta_2$, then $\alpha_1 \# \beta_1 < \alpha_2 \# \beta_2$. -/
lemma nadd_lt_nadd_of_le_of_lt {α₁ α₂ β₁ β₂ : Ordinal.{u}} (hα : α₁ ≤ α₂) (hβ : β₁ < β₂) :
    nadd α₁ β₁ < nadd α₂ β₂ :=
  ((strictMono_nadd_left β₁).monotone hα).trans_lt (strictMono_nadd_right α₂ hβ)

/-- Every ordinal $\alpha$ is bounded above by $\alpha \# \beta$. -/
@[simp]
lemma le_nadd_right (α β : Ordinal.{u}) : α ≤ nadd α β := by
  simpa using (strictMono_nadd_right α).monotone (zero_le (a := β))

/-- Every ordinal $\beta$ is bounded above by $\alpha \# \beta$. -/
@[simp]
lemma le_nadd_left (α β : Ordinal.{u}) : β ≤ nadd α β := by
  simpa using (strictMono_nadd_left β).monotone (zero_le (a := α))

/-- The Hessenberg natural sum $\alpha \# \beta$ equals $0$ if and only if $\alpha = 0$ and
$\beta = 0$. -/
@[simp, grind =]
lemma nadd_eq_zero_iff {α β : Ordinal.{u}} : nadd α β = 0 ↔ α = 0 ∧ β = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hα, hβ⟩ ↦ by rw [hα, hβ, nadd_zero]⟩
  exact ⟨le_antisymm (h ▸ le_nadd_right α β) zero_le,
    le_antisymm (h ▸ le_nadd_left α β) zero_le⟩

/-- The Hessenberg natural sum $\alpha \# \beta$ is strictly positive if and only if $0 < \alpha$
or $0 < \beta$. -/
@[simp, grind =]
lemma nadd_pos_iff {α β : Ordinal.{u}} : 0 < nadd α β ↔ 0 < α ∨ 0 < β := by
  rw [pos_iff_ne_zero, pos_iff_ne_zero, pos_iff_ne_zero, ne_eq, nadd_eq_zero_iff, not_and_or]

/-- Standard ordinal addition is bounded above by the Hessenberg natural sum:
$\alpha + \beta \le \alpha \# \beta$. -/
theorem add_le_nadd (α β : Ordinal.{u}) : α + β ≤ nadd α β := by
  induction β using Ordinal.limitRecOn with
  | zero => simp
  | add_one β ih =>
    rw [← add_assoc, Order.add_one_le_iff]
    exact ih.trans_lt (strictMono_nadd_right α (lt_add_one β))
  | limit β hβ ih =>
    rw [(isNormal_add_right α).apply_of_isSuccLimit hβ, Ordinal.iSup_le_iff]
    intro ⟨γ, hγ⟩
    exact (ih γ hγ).trans ((strictMono_nadd_right α).monotone hγ.le)

/-- The Hessenberg natural sum of two base-$\omega$ monomials with the same exponent $e$ adds
their natural number coefficients:
$(\omega^e \cdot c_1) \# (\omega^e \cdot c_2) = \omega^e \cdot (c_1 + c_2)$. -/
lemma nadd_omega0_opow_mul_natCast (e : Ordinal.{u}) (c₁ c₂ : ℕ) :
    nadd (ω ^ e * (c₁ : Ordinal.{u})) (ω ^ e * (c₂ : Ordinal.{u})) =
      ω ^ e * (Nat.cast (c₁ + c₂) : Ordinal.{u}) := by
  rw [nadd, cnfCoeff_omega0_opow_mul_natCast, cnfCoeff_omega0_opow_mul_natCast,
    ← Finsupp.single_add, cnfEval_single]

/-- Adding a natural number $n$ on the right via the Hessenberg natural sum agrees with standard
ordinal addition $\alpha + n$. -/
@[simp, grind =]
lemma nadd_natCast (α : Ordinal.{u}) (n : ℕ) :
    nadd α (Nat.cast n : Ordinal.{u}) = α + (Nat.cast n : Ordinal.{u}) := by
  rw [nadd, cnfCoeff_natCast, cnfEval_add fun e₁ _ e₂ he₂ ↦ by
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset he₂)]; exact zero_le]
  simp

/-- Adding a natural number $n$ on the left via the Hessenberg natural sum equals $\alpha + n$. -/
@[simp, grind =]
lemma natCast_nadd (n : ℕ) (α : Ordinal.{u}) :
    nadd (Nat.cast n : Ordinal.{u}) α = α + (Nat.cast n : Ordinal.{u}) := by
  rw [nadd_comm, nadd_natCast]

/-- Right natural sum with $1$ equals the ordinal successor $\alpha + 1$. -/
@[simp, grind =]
lemma nadd_one (α : Ordinal.{u}) : nadd α 1 = α + 1 := by
  simpa using nadd_natCast α 1

/-- Left natural sum with $1$ equals the ordinal successor $\alpha + 1$. -/
@[simp, grind =]
lemma one_nadd (α : Ordinal.{u}) : nadd 1 α = α + 1 := by
  simpa using natCast_nadd 1 α

/-- Principal closure of $\omega^a$ under the Hessenberg natural sum: if $\alpha < \omega^a$ and
$\beta < \omega^a$, then $\alpha \# \beta < \omega^a$. -/
lemma nadd_lt_omega0_opow {a α β : Ordinal.{u}} (hα : α < ω ^ a) (hβ : β < ω ^ a) :
    nadd α β < ω ^ a := by
  rw [lt_omega0_opow_iff_forall_mem_support_cnfCoeff_lt] at hα hβ ⊢
  intro e he
  rw [cnfCoeff_nadd] at he
  rcases Finset.mem_union.mp (Finsupp.support_add he) with heα | heβ
  · exact hα e heα
  · exact hβ e heβ

/-- The finite-list Hessenberg natural sum $\sum \boldsymbol{\alpha}$ of a list of ordinals
$\boldsymbol{\alpha} = [\alpha_1, \dots, \alpha_k]$, defined as `αs.foldr nadd 0` with additive
identity `naddList [] = 0`. -/
noncomputable def naddList (αs : List Ordinal.{u}) : Ordinal.{u} :=
  αs.foldr nadd 0

/-- Unfolding identity for `Ordinal.naddList`. -/
lemma naddList_def (αs : List Ordinal.{u}) : naddList αs = αs.foldr nadd 0 := rfl

/-- The finite-list natural sum of the empty list is $0$. -/
@[simp, grind =]
lemma naddList_nil : naddList ([] : List Ordinal.{u}) = 0 := rfl

/-- The finite-list natural sum on `α :: αs` splits off the head via `nadd`. -/
@[simp, grind =]
lemma naddList_cons (α : Ordinal.{u}) (αs : List Ordinal.{u}) :
    naddList (α :: αs) = nadd α (naddList αs) := rfl

/-- The finite-list natural sum of a singleton list $[\alpha]$ is $\alpha$. -/
lemma naddList_singleton (α : Ordinal.{u}) : naddList [α] = α := by
  simp

/-- The finite-list natural sum is a monoid homomorphism with respect to list concatenation and
`nadd`. -/
@[simp, grind =]
lemma naddList_append (αs βs : List Ordinal.{u}) :
    naddList (αs ++ βs) = nadd (naddList αs) (naddList βs) := by
  induction αs with
  | nil => simp
  | cons α αs ih => simp [ih, nadd_assoc]

/-- Every member $\alpha$ of a list `αs` is bounded above by `naddList αs`. -/
lemma le_naddList_of_mem {α : Ordinal.{u}} {αs : List Ordinal.{u}} (h : α ∈ αs) :
    α ≤ naddList αs := by
  induction αs with
  | nil => simp at h
  | cons β αs ih =>
    rw [naddList_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact le_nadd_right α _
    · exact (ih hmem).trans (le_nadd_left β _)

/-- The finite-list natural sum $\sum \boldsymbol{\alpha}$ equals $0$ if and only if every entry of
$\boldsymbol{\alpha}$ equals $0$. -/
@[simp, grind =]
theorem naddList_eq_zero_iff {αs : List Ordinal.{u}} :
    naddList αs = 0 ↔ ∀ α ∈ αs, α = 0 := by
  induction αs with
  | nil => simp
  | cons α αs ih => simp [ih]

/-- The finite-list natural sum $\sum \boldsymbol{\alpha}$ is strictly positive if and only if at
least one entry of $\boldsymbol{\alpha}$ is strictly positive. -/
theorem naddList_pos_iff {αs : List Ordinal.{u}} :
    0 < naddList αs ↔ ∃ α ∈ αs, 0 < α := by
  induction αs with
  | nil => simp
  | cons α αs ih => simp [ih]

/-- If $\boldsymbol{\alpha}$ is nonempty and every ordinal in $\boldsymbol{\alpha}$ is strictly
positive, then $0 < \sum \boldsymbol{\alpha}$. -/
theorem naddList_pos {αs : List Ordinal.{u}} (hne : αs ≠ []) (h : ∀ α ∈ αs, 0 < α) :
    0 < naddList αs := by
  rcases List.exists_mem_of_ne_nil αs hne with ⟨α, hα⟩
  exact naddList_pos_iff.mpr ⟨α, hα, h α hα⟩

end Ordinal

end HessenbergNaturalSum

section HessenbergNaturalProduct

/- Explicit universe `u` fixes a single ordinal universe `Ordinal.{u} : Type (u + 1)`. -/
universe u

namespace Ordinal

/-- Convolution of two base-$\omega$ Cantor normal form coefficient functions
`f₁, f₂ : Ordinal →₀ ℕ` with respect to the Hessenberg natural sum `Ordinal.nadd` on exponents. -/
noncomputable def cnfMul (f₁ f₂ : Ordinal.{u} →₀ ℕ) : Ordinal.{u} →₀ ℕ :=
  f₁.sum fun e₁ c₁ ↦ f₂.sum fun e₂ c₂ ↦ Finsupp.single (nadd e₁ e₂) (c₁ * c₂)

/-- Unfolding identity for `Ordinal.cnfMul`. -/
lemma cnfMul_def (f₁ f₂ : Ordinal.{u} →₀ ℕ) :
    cnfMul f₁ f₂ =
      f₁.sum fun e₁ c₁ ↦ f₂.sum fun e₂ c₂ ↦ Finsupp.single (nadd e₁ e₂) (c₁ * c₂) := rfl

/-- Right convolution with the zero coefficient function is $0$. -/
@[simp, grind =]
lemma cnfMul_zero (f : Ordinal.{u} →₀ ℕ) : cnfMul f 0 = 0 := by
  simp [cnfMul]

/-- Left convolution with the zero coefficient function is $0$. -/
@[simp, grind =]
lemma zero_cnfMul (f : Ordinal.{u} →₀ ℕ) : cnfMul 0 f = 0 := by
  simp [cnfMul]

/-- Convolution of two single monomials `Finsupp.single e₁ c₁` and `Finsupp.single e₂ c₂` yields
`Finsupp.single (nadd e₁ e₂) (c₁ * c₂)`. -/
@[simp, grind =]
lemma cnfMul_single_single (e₁ e₂ : Ordinal.{u}) (c₁ c₂ : ℕ) :
    cnfMul (Finsupp.single e₁ c₁) (Finsupp.single e₂ c₂) =
      Finsupp.single (nadd e₁ e₂) (c₁ * c₂) := by
  simp [cnfMul]

/-- Right distributivity of `cnfMul` over pointwise addition on `Ordinal →₀ ℕ`. -/
lemma add_cnfMul (f₁ f₂ g : Ordinal.{u} →₀ ℕ) :
    cnfMul (f₁ + f₂) g = cnfMul f₁ g + cnfMul f₂ g := by
  simp only [cnfMul]
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun a b₁ b₂ ↦ ?_)
  simp [add_mul, Finsupp.single_add, Finsupp.sum_add]

/-- Commutativity of `cnfMul` on `Ordinal →₀ ℕ`. -/
lemma cnfMul_comm (f₁ f₂ : Ordinal.{u} →₀ ℕ) : cnfMul f₁ f₂ = cnfMul f₂ f₁ := by
  simp only [cnfMul]
  rw [Finsupp.sum_comm]
  refine Finsupp.sum_congr fun e₂ _ ↦ Finsupp.sum_congr fun e₁ _ ↦ ?_
  rw [nadd_comm, mul_comm]

/-- Left distributivity of `cnfMul` over pointwise addition on `Ordinal →₀ ℕ`. -/
lemma cnfMul_add (f g₁ g₂ : Ordinal.{u} →₀ ℕ) :
    cnfMul f (g₁ + g₂) = cnfMul f g₁ + cnfMul f g₂ := by
  rw [cnfMul_comm, add_cnfMul, cnfMul_comm g₁, cnfMul_comm g₂]

/-- Associativity of `cnfMul` on `Ordinal →₀ ℕ`. -/
lemma cnfMul_assoc (f₁ f₂ f₃ : Ordinal.{u} →₀ ℕ) :
    cnfMul (cnfMul f₁ f₂) f₃ = cnfMul f₁ (cnfMul f₂ f₃) := by
  induction f₁ using Finsupp.induction_linear with
  | zero => simp
  | add g₁ g₂ hg₁ hg₂ => simp [add_cnfMul, hg₁, hg₂]
  | single e₁ c₁ =>
    induction f₂ using Finsupp.induction_linear with
    | zero => simp
    | add h₁ h₂ hh₁ hh₂ => simp [cnfMul_add, add_cnfMul, hh₁, hh₂]
    | single e₂ c₂ =>
      induction f₃ using Finsupp.induction_linear with
      | zero => simp
      | add k₁ k₂ hk₁ hk₂ =>
        rw [cnfMul_add, hk₁, hk₂, ← cnfMul_add, ← cnfMul_add]
      | single e₃ c₃ => simp [nadd_assoc, mul_assoc]

/-- Right unit law for `cnfMul` with `Finsupp.single 0 1`. -/
@[simp, grind =]
lemma cnfMul_single_zero_one (f : Ordinal.{u} →₀ ℕ) :
    cnfMul f (Finsupp.single 0 1) = f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add g₁ g₂ hg₁ hg₂ => simp [add_cnfMul, hg₁, hg₂]
  | single e c => simp

/-- Left unit law for `cnfMul` with `Finsupp.single 0 1`. -/
@[simp, grind =]
lemma single_zero_one_cnfMul (f : Ordinal.{u} →₀ ℕ) :
    cnfMul (Finsupp.single 0 1) f = f := by
  rw [cnfMul_comm, cnfMul_single_zero_one]

/-- Pointwise evaluation formula for `cnfMul f g e` summed over `f.support` and any finite superset
$S \supseteq \mathrm{supp}(g)$. -/
lemma cnfMul_apply_of_subset (f g : Ordinal.{u} →₀ ℕ) {S : Finset Ordinal.{u}}
    (hS : g.support ⊆ S) (e : Ordinal.{u}) :
    cnfMul f g e =
      ∑ a ∈ f.support, ∑ b ∈ S, if nadd a b = e then f a * g b else 0 := by
  simp only [cnfMul, Finsupp.sum_apply]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finsupp.sum_of_support_subset g hS _ (fun _ _ ↦ by simp)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp [Finsupp.single_apply, eq_comm]

/-- If $f \ne 0$, $g_1(e_2) < g_2(e_2)$, and $g_1(b) = g_2(b)$ for all $b > e_2$, then there
exists an exponent $e_0$ such that $(\mathrm{cnfMul}\; f\; g_1)(e_0) <
(\mathrm{cnfMul}\; f\; g_2)(e_0)$ and $(\mathrm{cnfMul}\; f\; g_1)(e) =
(\mathrm{cnfMul}\; f\; g_2)(e)$ for all $e > e_0$. -/
lemma exists_coeff_lt_cnfMul {f g₁ g₂ : Ordinal.{u} →₀ ℕ} (hf : f ≠ 0) {e₂ : Ordinal.{u}}
    (hlt : g₁ e₂ < g₂ e₂) (heq : ∀ b > e₂, g₁ b = g₂ b) :
    ∃ e₀, cnfMul f g₁ e₀ < cnfMul f g₂ e₀ ∧
      ∀ e > e₀, cnfMul f g₁ e = cnfMul f g₂ e := by
  classical
  have hf_supp : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf
  let e₁ := f.support.max' hf_supp
  have he₁_mem : e₁ ∈ f.support := Finset.max'_mem f.support hf_supp
  have he₁_pos : 0 < f e₁ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he₁_mem)
  have he₁_max : ∀ a ∈ f.support, a ≤ e₁ := fun a ha ↦ Finset.le_max' f.support a ha
  let S := g₁.support ∪ g₂.support
  have hS₁ : g₁.support ⊆ S := Finset.subset_union_left
  have hS₂ : g₂.support ⊆ S := Finset.subset_union_right
  have he₂_mem : e₂ ∈ S := Finset.mem_union_right _
    (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt hlt)))
  refine ⟨nadd e₁ e₂, ?_, ?_⟩
  · rw [cnfMul_apply_of_subset f g₁ hS₁, cnfMul_apply_of_subset f g₂ hS₂]
    refine Finset.sum_lt_sum (fun a ha ↦ Finset.sum_le_sum fun b _ ↦ ?_) ⟨e₁, he₁_mem, ?_⟩
    · split_ifs with hab
      · gcongr
        have heb : e₂ ≤ b := by
          rw [← (strictMono_nadd_right e₁).le_iff_le, ← hab]
          exact (strictMono_nadd_left b).monotone (he₁_max a ha)
        rcases heb.eq_or_lt with rfl | hlt_b
        · exact hlt.le
        · exact (heq b hlt_b).le
      · rfl
    · refine Finset.sum_lt_sum (fun b _ ↦ ?_) ⟨e₂, he₂_mem, ?_⟩
      · split_ifs with hab
        · have hb_eq : b = e₂ := (strictMono_nadd_right e₁).injective hab
          subst hb_eq
          exact Nat.mul_le_mul_left _ hlt.le
        · rfl
      · simp [Nat.mul_lt_mul_left he₁_pos, hlt]
  · intro e he
    rw [cnfMul_apply_of_subset f g₁ hS₁, cnfMul_apply_of_subset f g₂ hS₂]
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs with hab
    · have heb : e₂ < b := by
        rw [← (strictMono_nadd_right e₁).lt_iff_lt]
        exact he.trans_le (hab ▸ (strictMono_nadd_left b).monotone (he₁_max a ha))
      rw [heq b heb]
    · rfl

/-- The Hessenberg natural product $\alpha \otimes \beta$ of two ordinals $\alpha$ and $\beta$,
defined by evaluating the convolution of their base-$\omega$ Cantor normal form coefficient
functions with respect to the Hessenberg natural sum of exponents. -/
noncomputable def nmul (α β : Ordinal.{u}) : Ordinal.{u} :=
  cnfEval (cnfMul (cnfCoeff α) (cnfCoeff β))

/-- Unfolding identity for `Ordinal.nmul`. -/
lemma nmul_def (α β : Ordinal.{u}) : nmul α β = cnfEval (cnfMul (cnfCoeff α) (cnfCoeff β)) := rfl

/-- The base-$\omega$ Cantor normal form coefficient function of $\alpha \otimes \beta$ is the
convolution `cnfMul (cnfCoeff α) (cnfCoeff β)`. -/
@[simp, grind =]
lemma cnfCoeff_nmul (α β : Ordinal.{u}) :
    cnfCoeff (nmul α β) = cnfMul (cnfCoeff α) (cnfCoeff β) := by
  simp [nmul]

/-- The Hessenberg natural product is commutative: $\alpha \otimes \beta = \beta \otimes \alpha$. -/
theorem nmul_comm (α β : Ordinal.{u}) : nmul α β = nmul β α := by
  simp only [nmul, cnfMul_comm]

/-- The Hessenberg natural product is associative:
$(\alpha \otimes \beta) \otimes \gamma = \alpha \otimes (\beta \otimes \gamma)$. -/
theorem nmul_assoc (α β γ : Ordinal.{u}) : nmul (nmul α β) γ = nmul α (nmul β γ) := by
  simp only [nmul, cnfCoeff_cnfEval, cnfMul_assoc]

/-- Right zero law for the Hessenberg natural product: $\alpha \otimes 0 = 0$. -/
@[simp, grind =]
theorem nmul_zero (α : Ordinal.{u}) : nmul α 0 = 0 := by
  simp [nmul, cnfMul_zero]

/-- Left zero law for the Hessenberg natural product: $0 \otimes \alpha = 0$. -/
@[simp, grind =]
theorem zero_nmul (α : Ordinal.{u}) : nmul 0 α = 0 := by
  simp [nmul, zero_cnfMul]

/-- Right identity for the Hessenberg natural product: $\alpha \otimes 1 = \alpha$. -/
@[simp, grind =]
theorem nmul_one (α : Ordinal.{u}) : nmul α 1 = α := by
  simp [nmul, cnfCoeff_one, cnfMul_single_zero_one]

/-- Left identity for the Hessenberg natural product: $1 \otimes \alpha = \alpha$. -/
@[simp, grind =]
theorem one_nmul (α : Ordinal.{u}) : nmul 1 α = α := by
  simp [nmul, cnfCoeff_one, single_zero_one_cnfMul]

/-- Right distributivity of the Hessenberg natural product over the Hessenberg natural sum:
$(\alpha \# \beta) \otimes \gamma = (\alpha \otimes \gamma) \# (\beta \otimes \gamma)$. -/
theorem nadd_nmul (α β γ : Ordinal.{u}) :
    nmul (nadd α β) γ = nadd (nmul α γ) (nmul β γ) := by
  simp [nmul, add_cnfMul]

/-- Left distributivity of the Hessenberg natural product over the Hessenberg natural sum:
$\alpha \otimes (\beta \# \gamma) = (\alpha \otimes \beta) \# (\alpha \otimes \gamma)$. -/
theorem nmul_nadd (α β γ : Ordinal.{u}) :
    nmul α (nadd β γ) = nadd (nmul α β) (nmul α γ) := by
  simp [nmul, cnfMul_add]

/-- The Hessenberg natural product of two base-$\omega$ monomials $\omega^{e_1} \cdot c_1$ and
$\omega^{e_2} \cdot c_2$ is $\omega^{e_1 \# e_2} \cdot (c_1 \cdot c_2)$. -/
lemma nmul_omega0_opow_mul_natCast (e₁ e₂ : Ordinal.{u}) (c₁ c₂ : ℕ) :
    nmul (ω ^ e₁ * (c₁ : Ordinal.{u})) (ω ^ e₂ * (c₂ : Ordinal.{u})) =
      ω ^ (nadd e₁ e₂) * (Nat.cast (c₁ * c₂) : Ordinal.{u}) := by
  rw [nmul, cnfCoeff_omega0_opow_mul_natCast, cnfCoeff_omega0_opow_mul_natCast,
    cnfMul_single_single, cnfEval_single]

/-- If $0 < \alpha$ and $\beta < \gamma$, then $\alpha \otimes \beta < \alpha \otimes \gamma$. -/
theorem nmul_lt_nmul_of_pos_left {α β γ : Ordinal.{u}} (hα : 0 < α) (hβγ : β < γ) :
    nmul α β < nmul α γ := by
  have hf : cnfCoeff α ≠ 0 := by simpa [cnfCoeff_eq_zero_iff] using hα.ne'
  obtain ⟨e₂, hlt, heq⟩ := lt_iff_exists_cnfCoeff_lt.mp hβγ
  obtain ⟨e₀, hlt₀, heq₀⟩ := exists_coeff_lt_cnfMul hf hlt heq
  exact cnfEval_lt_of_coeff_lt hlt₀ heq₀

/-- If $0 < \alpha$ and $\beta < \gamma$, then $\beta \otimes \alpha < \gamma \otimes \alpha$. -/
theorem nmul_lt_nmul_of_pos_right {α β γ : Ordinal.{u}} (hα : 0 < α) (hβγ : β < γ) :
    nmul β α < nmul γ α := by
  rw [nmul_comm β α, nmul_comm γ α]
  exact nmul_lt_nmul_of_pos_left hα hβγ

/-- For any strictly positive ordinal $0 < \alpha$, the map $\beta \mapsto \alpha \otimes \beta$
is strictly monotone. -/
lemma strictMono_nmul_right {α : Ordinal.{u}} (hα : 0 < α) : StrictMono (nmul α) :=
  fun _ _ h ↦ nmul_lt_nmul_of_pos_left hα h

/-- For any strictly positive ordinal $0 < \alpha$, the map $\beta \mapsto \beta \otimes \alpha$
is strictly monotone. -/
lemma strictMono_nmul_left {α : Ordinal.{u}} (hα : 0 < α) :
    StrictMono (fun β : Ordinal.{u} ↦ nmul β α) :=
  fun _ _ h ↦ nmul_lt_nmul_of_pos_right hα h

/-- For any ordinal $\alpha$, the map $\beta \mapsto \alpha \otimes \beta$ is monotone. -/
lemma monotone_nmul_right (α : Ordinal.{u}) : Monotone (nmul α) := by
  rcases eq_zero_or_pos α with rfl | hα
  · intro _ _ _
    simp
  · exact (strictMono_nmul_right hα).monotone

/-- For any ordinal $\alpha$, the map $\beta \mapsto \beta \otimes \alpha$ is monotone. -/
lemma monotone_nmul_left (α : Ordinal.{u}) : Monotone (fun β : Ordinal.{u} ↦ nmul β α) := by
  intro β₁ β₂ h
  dsimp only
  rw [nmul_comm β₁ α, nmul_comm β₂ α]
  exact monotone_nmul_right α h

/-- Left-multiplied monotonicity for the Hessenberg natural product: if $\beta \le \gamma$, then
$\alpha \otimes \beta \le \alpha \otimes \gamma$. -/
lemma nmul_le_nmul_left (α : Ordinal.{u}) {β γ : Ordinal.{u}} (h : β ≤ γ) :
    nmul α β ≤ nmul α γ :=
  monotone_nmul_right α h

/-- Right-multiplied monotonicity for the Hessenberg natural product: if $\beta \le \gamma$, then
$\beta \otimes \alpha \le \gamma \otimes \alpha$. -/
lemma nmul_le_nmul_right (α : Ordinal.{u}) {β γ : Ordinal.{u}} (h : β ≤ γ) :
    nmul β α ≤ nmul γ α :=
  monotone_nmul_left α h

/-- Joint monotonicity of the Hessenberg natural product: if $\alpha_1 \le \alpha_2$ and
$\beta_1 \le \beta_2$, then $\alpha_1 \otimes \beta_1 \le \alpha_2 \otimes \beta_2$. -/
lemma nmul_le_nmul {α₁ α₂ β₁ β₂ : Ordinal.{u}} (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂) :
    nmul α₁ β₁ ≤ nmul α₂ β₂ :=
  (nmul_le_nmul_right β₁ hα).trans (nmul_le_nmul_left α₂ hβ)

/-- The Hessenberg natural product of two strictly positive ordinals is strictly positive. -/
lemma nmul_pos {α β : Ordinal.{u}} (hα : 0 < α) (hβ : 0 < β) : 0 < nmul α β := by
  simpa using nmul_lt_nmul_of_pos_left hα hβ

/-- Standard ordinal multiplication is bounded above by the Hessenberg natural product:
$\alpha \cdot \beta \le \alpha \otimes \beta$. -/
theorem mul_le_nmul (α β : Ordinal.{u}) : α * β ≤ nmul α β := by
  induction β using Ordinal.limitRecOn with
  | zero => simp
  | add_one β ih =>
    rw [mul_add_one, ← nadd_one β, nmul_nadd, nmul_one]
    exact (by gcongr : α * β + α ≤ nmul α β + α).trans (add_le_nadd (nmul α β) α)
  | limit β hβ ih =>
    rcases eq_zero_or_pos α with rfl | hα
    · simp
    · rw [(isNormal_mul_right hα).apply_of_isSuccLimit hβ, Ordinal.iSup_le_iff]
      intro ⟨γ, hγ⟩
      exact (ih γ hγ).trans (nmul_le_nmul_left α hγ.le)

/-- Every exponent $e$ in the support of `cnfMul f₁ f₂` decomposes as $e_1 \# e_2 = e$ for some
$e_1 \in \mathrm{supp}(f_1)$ and $e_2 \in \mathrm{supp}(f_2)$. -/
lemma mem_support_cnfMul {f₁ f₂ : Ordinal.{u} →₀ ℕ} {e : Ordinal.{u}}
    (he : e ∈ (cnfMul f₁ f₂).support) :
    ∃ e₁ ∈ f₁.support, ∃ e₂ ∈ f₂.support, nadd e₁ e₂ = e := by
  classical
  simp only [cnfMul] at he
  obtain ⟨e₁, he₁, he'⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum he)
  obtain ⟨e₂, he₂, he''⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum he')
  exact ⟨e₁, he₁, e₂, he₂, (Finset.mem_singleton.mp (Finsupp.support_single_subset he'')).symm⟩

end Ordinal

end HessenbergNaturalProduct
