module

public import PaperLib.SetTheory.Ordinal.CantorNormalForm
public import PaperLib.SetTheory.Ordinal.Hessenberg
public import Mathlib.SetTheory.Ordinal.Veblen

import Mathlib.SetTheory.Ordinal.Principal

/-!
# Ketonen–Solovay Fundamental Sequences and Short Cantor Normal Forms

This module formalizes Cantor normal form exponent separation, short Cantor normal forms, and
Ketonen–Solovay fundamental sequences below $\varepsilon_0$:

1. **Cantor normal form exponent separation**: `Ordinal.CNFSeparated` ($\beta \gg \alpha$) and
   its equivalence with equality between ordinary ordinal addition and the Hessenberg natural sum
   (`Ordinal.cnfSeparated_iff_add_eq_nadd`).
2. **Short Cantor normal forms**: `Ordinal.shortCNFBase` and `Ordinal.shortCNFExp`, decomposing
   every nonzero ordinal $\alpha < \varepsilon_0$ uniquely as $\alpha = \beta + \omega^\gamma$ with
   $\beta \gg \omega^\gamma$ (`Ordinal.shortCNF_eq`, `Ordinal.cnfSeparated_shortCNF`,
   `Ordinal.shortCNF_unique`).
3. **Ketonen–Solovay fundamental sequences**: `Ordinal.ksFundSeq` ($\{\alpha\}(x)$) on
   $[0, \varepsilon_0)$, including successor, $\omega^{\gamma+1}$, and $\omega^\gamma$ ($\gamma$
   limit) evaluation rules, mesh evaluation (`Ordinal.ksFundSeq_of_cnfSeparated`), strict descent
   (`Ordinal.ksFundSeq_lt`), and closure below $\varepsilon_0$ (`Ordinal.ksFundSeq_lt_epsilon0`).

## Main declarations

- `Ordinal.CNFSeparated`: Cantor normal form exponent separation $\beta \gg \alpha$.
- `Ordinal.shortCNFBase`, `Ordinal.shortCNFExp`: short Cantor normal form
  $\alpha = \beta + \omega^\gamma$.
- `Ordinal.ksFundSeq`: Ketonen–Solovay fundamental sequence $\{\alpha\}(x)$ below $\varepsilon_0$.
- `Ordinal.cnfSeparated_iff_add_eq_nadd`: equivalence of $\beta \gg \alpha$ with
  $\beta + \alpha = \mathrm{nadd}(\beta, \alpha)$.
- `Ordinal.ksFundSeq_of_cnfSeparated`: Ketonen–Solovay mesh evaluation
  $\{\beta + \alpha\}(x) = \beta + \{\alpha\}(x)$ for $\beta \gg \alpha > 0$.
- `Ordinal.ksFundSeq_lt`: strict descent $\{\alpha\}(x) < \alpha$ for $0 < \alpha < \varepsilon_0$.

## References

* Quentin Le Houérou, Ludovic Patey, *Partition theorems for Ketonen-Solovay largeness:
  Hardy-like version*, arXiv:2602.08778 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

section FundamentalSequences

universe u

namespace Ordinal

/-- Decrease the base-$\omega$ Cantor normal form coefficient at exponent $\gamma$ by `1`
(truncated at `0`). -/
noncomputable def cnfDecAt (f : Ordinal.{u} →₀ ℕ) (γ : Ordinal.{u}) : Ordinal.{u} →₀ ℕ :=
  Finsupp.onFinset f.support (fun e ↦ if e = γ then f e - 1 else f e) fun e he ↦ by
    by_cases h : e = γ
    · subst h
      rw [Finsupp.mem_support_iff]
      simp only [↓reduceIte, ne_eq] at he
      omega
    · rw [Finsupp.mem_support_iff]
      simp only [h, ↓reduceIte, ne_eq] at he
      exact he

@[simp]
lemma cnfDecAt_apply (f : Ordinal.{u} →₀ ℕ) (γ e : Ordinal.{u}) :
    cnfDecAt f γ e = if e = γ then f e - 1 else f e := by
  simp [cnfDecAt]

private lemma cnfDecAt_add_single {f : Ordinal.{u} →₀ ℕ} {γ : Ordinal.{u}} (hγ : 1 ≤ f γ) :
    cnfDecAt f γ + Finsupp.single γ 1 = f := by
  ext e
  simp only [add_apply, cnfDecAt_apply]
  by_cases h : e = γ
  · subst h; simp; omega
  · simp [h, Finsupp.single_eq_of_ne h]

private lemma cnfDecAt_add_single_right (f : Ordinal.{u} →₀ ℕ) (γ : Ordinal.{u}) :
    cnfDecAt (f + Finsupp.single γ 1) γ = f := by
  ext e
  simp only [cnfDecAt_apply, add_apply]
  by_cases h : e = γ
  · subst h; simp
  · simp [h, Finsupp.single_eq_of_ne h]

private lemma cnfEval_single_le_self (α e : Ordinal.{u}) :
    cnfEval (Finsupp.single e (cnfCoeff α e)) ≤ α := by
  by_cases h0 : cnfCoeff α e = 0
  · simp [h0]
  · have hsum : Finsupp.single e (cnfCoeff α e) +
        Finsupp.onFinset (cnfCoeff α).support (fun x ↦ if x = e then 0 else cnfCoeff α x)
          (fun x hx ↦ by
            by_cases hxe : x = e
            · simp [hxe] at hx
            · rw [Finsupp.mem_support_iff]; simp only [hxe, ↓reduceIte, ne_eq] at hx; exact hx) =
        cnfCoeff α := by
      ext x
      simp only [add_apply, Finsupp.onFinset_apply]
      by_cases hx : x = e
      · subst hx; simp
      · simp [hx, Finsupp.single_eq_of_ne hx]
    calc cnfEval (Finsupp.single e (cnfCoeff α e))
        ≤ nadd (cnfEval (Finsupp.single e (cnfCoeff α e))) _ := le_nadd_right _ _
      _ = cnfEval (Finsupp.single e (cnfCoeff α e) + _) := (cnfEval_add_eq_nadd _ _).symm
      _ = α := by rw [hsum, cnfEval_cnfCoeff]

/-- Predecessor of a successor ordinal (`δ` when `γ = δ + 1`, and `0` otherwise). -/
noncomputable def ordPred (γ : Ordinal.{u}) : Ordinal.{u} := by
  classical
  exact if h : ∃ δ, γ = δ + 1 then Classical.choose h else 0

@[simp]
lemma ordPred_add_one (δ : Ordinal.{u}) : ordPred (δ + 1) = δ := by
  classical
  have hex : ∃ d, δ + 1 = d + 1 := ⟨δ, rfl⟩
  rw [ordPred]
  split_ifs
  exact Order.succ_injective (by simp [Order.succ_eq_add_one])

/-- Cantor normal form exponent separation $\beta \gg \alpha$: either $\alpha = 0$, or $\beta = 0$,
or every exponent in the base-$\omega$ Cantor normal form of $\beta$ is greater than or equal to
every exponent in that of $\alpha$. -/
def CNFSeparated (β α : Ordinal.{u}) : Prop :=
  α = 0 ∨ β = 0 ∨ ∀ e₁ ∈ (cnfCoeff β).support, ∀ e₂ ∈ (cnfCoeff α).support, e₂ ≤ e₁

/-- Unfolding identity for `Ordinal.CNFSeparated`. -/
lemma cnfSeparated_def (β α : Ordinal.{u}) :
    CNFSeparated β α ↔
      α = 0 ∨ β = 0 ∨ ∀ e₁ ∈ (cnfCoeff β).support, ∀ e₂ ∈ (cnfCoeff α).support, e₂ ≤ e₁ :=
  Iff.rfl

/-- Every ordinal is separated on the left of `0`. -/
@[simp]
lemma cnfSeparated_zero_right (β : Ordinal.{u}) : CNFSeparated β 0 :=
  Or.inl rfl

/-- `0` is separated on the left of every ordinal. -/
@[simp]
lemma cnfSeparated_zero_left (α : Ordinal.{u}) : CNFSeparated 0 α :=
  Or.inr (Or.inl rfl)

/-- Separation of $\beta$ above a single power $\omega^\gamma$: $\beta \gg \omega^\gamma$ holds if
and only if $\beta = 0$ or every exponent in the Cantor normal form of $\beta$ is at least
$\gamma$. -/
lemma cnfSeparated_opow_right_iff {β γ : Ordinal.{u}} :
    CNFSeparated β (ω ^ γ) ↔ β = 0 ∨ ∀ e ∈ (cnfCoeff β).support, γ ≤ e := by
  have h1 : (ω ^ γ : Ordinal.{u}) = ω ^ γ * (Nat.cast 1 : Ordinal.{u}) := by simp
  have hsupp : (cnfCoeff (ω ^ γ)).support = {γ} := by
    rw [h1, cnfCoeff_omega0_opow_mul_natCast]
    exact Finsupp.support_single γ Nat.one_ne_zero
  simp [CNFSeparated, hsupp]

/-- Base-$\omega$ exponent separation $\beta \gg \alpha$ holds if and only if ordinary ordinal
addition $\beta + \alpha$ coincides with the Hessenberg natural sum `nadd β α`. -/
theorem cnfSeparated_iff_add_eq_nadd {β α : Ordinal.{u}} :
    CNFSeparated β α ↔ β + α = nadd β α := by
  classical
  constructor
  · rintro (rfl | rfl | hsep)
    · simp
    · simp
    · rw [nadd_def, cnfEval_add hsep, cnfEval_cnfCoeff, cnfEval_cnfCoeff]
  · intro heq
    by_contra hnot
    simp only [CNFSeparated, not_or, not_forall, not_le] at hnot
    rcases hnot with ⟨hα0, hβ0, e₁, he₁, e₂, he₂, hlt⟩
    let fge : Ordinal.{u} →₀ ℕ :=
      Finsupp.onFinset (cnfCoeff β).support (fun e ↦ if e₂ ≤ e then cnfCoeff β e else 0)
        fun e he ↦ by
          by_cases h : e₂ ≤ e
          · rw [Finsupp.mem_support_iff]; simp only [h, ↓reduceIte, ne_eq] at he; exact he
          · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at he
    let flt : Ordinal.{u} →₀ ℕ :=
      Finsupp.onFinset (cnfCoeff β).support (fun e ↦ if e₂ ≤ e then 0 else cnfCoeff β e)
        fun e he ↦ by
          by_cases h : e₂ ≤ e
          · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at he
          · rw [Finsupp.mem_support_iff]; simp only [h, ↓reduceIte, ne_eq] at he; exact he
    have hfβ : cnfCoeff β = fge + flt := by
      ext e
      simp only [fge, flt, add_apply, Finsupp.onFinset_apply]
      split_ifs <;> omega
    have hsep_ge_lt : ∀ a ∈ fge.support, ∀ b ∈ flt.support, b ≤ a := by
      intro a ha b hb
      rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at ha hb
      have ha' : e₂ ≤ a := by
        by_contra h; simp [h] at ha
      have hb' : ¬ e₂ ≤ b := by
        by_contra h; simp [h] at hb
      exact ((lt_of_not_ge hb').trans_le ha').le
    have hβ_split : β = cnfEval fge + cnfEval flt := by
      conv_lhs => rw [← cnfEval_cnfCoeff β, hfβ, cnfEval_add hsep_ge_lt]
    have hflt_pos : 0 < cnfEval flt := by
      rw [pos_iff_ne_zero, ne_eq, cnfEval_eq_zero_iff]
      intro h0
      have hval := DFunLike.congr_fun h0 e₁
      simp only [flt, Finsupp.onFinset_apply, not_le.mpr hlt, ↓reduceIte, zero_apply]
        at hval
      exact Finsupp.mem_support_iff.mp he₁ hval
    have hflt_lt : cnfEval flt < ω ^ e₂ := by
      refine cnfEval_lt_opow fun b hb ↦ ?_
      rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hb
      by_contra hle
      simp [hle] at hb
    have hω_le_α : ω ^ e₂ ≤ α := by
      have hc : 1 ≤ cnfCoeff α e₂ :=
        Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he₂))
      calc ω ^ e₂ = ω ^ e₂ * (Nat.cast 1 : Ordinal.{u}) := by simp
        _ ≤ ω ^ e₂ * (Nat.cast (cnfCoeff α e₂) : Ordinal.{u}) := by gcongr
        _ = cnfEval (Finsupp.single e₂ (cnfCoeff α e₂)) := (cnfEval_single _ _).symm
        _ ≤ α := cnfEval_single_le_self α e₂
    have habs : cnfEval flt + α = α :=
      add_of_omega0_opow_le hflt_lt hω_le_α
    have hβ_nadd : nadd (cnfEval fge) (cnfEval flt) = β := by
      rw [← cnfEval_add_eq_nadd, ← hfβ, cnfEval_cnfCoeff]
    have hlt_nadd : β + α < nadd β α := by
      calc β + α = cnfEval fge + (cnfEval flt + α) := by rw [hβ_split, add_assoc]
        _ = cnfEval fge + α := by rw [habs]
        _ ≤ nadd (cnfEval fge) α := add_le_nadd _ _
        _ < nadd (nadd (cnfEval fge) (cnfEval flt)) α :=
            strictMono_nadd_left α (by simpa using strictMono_nadd_right (cnfEval fge) hflt_pos)
        _ = nadd β α := by rw [hβ_nadd]
    exact hlt_nadd.ne heq

/-- If $\beta \not\gg \alpha$, then $\beta + \alpha < \mathrm{nadd}(\beta, \alpha)$. -/
theorem add_lt_nadd_of_not_cnfSeparated {β α : Ordinal.{u}} (h : ¬ CNFSeparated β α) :
    β + α < nadd β α :=
  lt_of_le_of_ne (add_le_nadd β α) (mt cnfSeparated_iff_add_eq_nadd.mpr h)

/-- The least exponent $\gamma$ in the short Cantor normal form $\alpha = \beta + \omega^\gamma$
for $\alpha > 0$ (and `0` when $\alpha = 0$). -/
noncomputable def shortCNFExp (α : Ordinal.{u}) : Ordinal.{u} :=
  if h : (cnfCoeff α).support.Nonempty then (cnfCoeff α).support.min' h else 0

/-- The prefix $\beta$ in the short Cantor normal form $\alpha = \beta + \omega^\gamma$ for
$\alpha > 0$ (and `0` when $\alpha = 0$). -/
noncomputable def shortCNFBase (α : Ordinal.{u}) : Ordinal.{u} :=
  cnfEval (cnfDecAt (cnfCoeff α) (shortCNFExp α))

/-- Unfolding identity for `Ordinal.shortCNFBase`. -/
lemma shortCNFBase_def (α : Ordinal.{u}) :
    shortCNFBase α = cnfEval (cnfDecAt (cnfCoeff α) (shortCNFExp α)) :=
  rfl

/-- Base-$\omega$ Cantor normal form coefficients of `Ordinal.shortCNFBase α`. -/
@[simp, grind =]
lemma cnfCoeff_shortCNFBase (α : Ordinal.{u}) :
    cnfCoeff (shortCNFBase α) = cnfDecAt (cnfCoeff α) (shortCNFExp α) := by
  rw [shortCNFBase_def, cnfCoeff_cnfEval]

@[simp, grind =]
lemma shortCNFExp_zero : shortCNFExp (0 : Ordinal.{u}) = 0 := by
  simp [shortCNFExp]

@[simp, grind =]
lemma shortCNFBase_zero : shortCNFBase (0 : Ordinal.{u}) = 0 := by
  rw [shortCNFBase, cnfEval_eq_zero_iff]
  ext e
  simp [cnfDecAt_apply]

/-- For every nonzero ordinal $\alpha$, the support of `cnfCoeff α` is nonempty and
`shortCNFExp α` is its minimum element. -/
lemma shortCNFExp_mem_support {α : Ordinal.{u}} (hα : 0 < α) :
    shortCNFExp α ∈ (cnfCoeff α).support := by
  have hne : (cnfCoeff α).support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty, ne_eq, Finsupp.support_eq_empty, cnfCoeff_eq_zero_iff]
    exact hα.ne'
  rw [shortCNFExp]
  split_ifs
  exact Finset.min'_mem _ hne

/-- Every exponent in the Cantor normal form of $\alpha > 0$ is at least `shortCNFExp α`. -/
lemma shortCNFExp_le_of_mem_support {α e : Ordinal.{u}} (he : e ∈ (cnfCoeff α).support) :
    shortCNFExp α ≤ e := by
  have hne : (cnfCoeff α).support.Nonempty := ⟨e, he⟩
  rw [shortCNFExp]
  split_ifs
  exact Finset.min'_le _ e he

/-- Short Cantor normal form decomposition: every nonzero ordinal $\alpha$ decomposes as
`shortCNFBase α + ω ^ shortCNFExp α`. -/
theorem shortCNF_eq {α : Ordinal.{u}} (hα : 0 < α) :
    α = shortCNFBase α + ω ^ shortCNFExp α := by
  set γ := shortCNFExp α
  have hγ_mem : γ ∈ (cnfCoeff α).support := shortCNFExp_mem_support hα
  have hγ_pos : 1 ≤ cnfCoeff α γ :=
    Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hγ_mem))
  have hdecomp : cnfDecAt (cnfCoeff α) γ + Finsupp.single γ 1 = cnfCoeff α :=
    cnfDecAt_add_single hγ_pos
  have hsep : ∀ e₁ ∈ (cnfDecAt (cnfCoeff α) γ).support,
      ∀ e₂ ∈ (Finsupp.single γ 1 : Ordinal.{u} →₀ ℕ).support, e₂ ≤ e₁ := by
    intro e₁ he₁ e₂ he₂
    rw [Finsupp.support_single γ Nat.one_ne_zero, Finset.mem_singleton] at he₂
    subst he₂
    have he₁' : e₁ ∈ (cnfCoeff α).support := by
      rw [Finsupp.mem_support_iff] at he₁ ⊢
      rw [cnfDecAt_apply] at he₁
      split_ifs at he₁ <;> omega
    exact shortCNFExp_le_of_mem_support he₁'
  conv_lhs => rw [← cnfEval_cnfCoeff α, ← hdecomp, cnfEval_add hsep, cnfEval_single]
  simp [shortCNFBase, γ]

/-- In the short Cantor normal form $\alpha = \beta + \omega^\gamma$, $\beta \gg \omega^\gamma$. -/
theorem cnfSeparated_shortCNF (α : Ordinal.{u}) :
    CNFSeparated (shortCNFBase α) (ω ^ shortCNFExp α) := by
  rw [cnfSeparated_opow_right_iff]
  simp only [shortCNFBase, cnfCoeff_cnfEval]
  right
  intro e he
  have he' : e ∈ (cnfCoeff α).support := by
    rw [Finsupp.mem_support_iff] at he ⊢
    rw [cnfDecAt_apply] at he
    split_ifs at he <;> omega
  exact shortCNFExp_le_of_mem_support he'

/-- Uniqueness of the short Cantor normal form $\alpha = \beta + \omega^\gamma$ with
$\beta \gg \omega^\gamma$. -/
theorem shortCNF_unique {α β γ : Ordinal.{u}}
    (hβ : CNFSeparated β (ω ^ γ)) (heq : β + ω ^ γ = α) :
    β = shortCNFBase α ∧ γ = shortCNFExp α := by
  have hα : 0 < α := by
    rw [← heq]
    exact lt_of_lt_of_le (opow_pos γ omega0_pos) le_add_self
  have h1 : (ω ^ γ : Ordinal.{u}) = ω ^ γ * (Nat.cast 1 : Ordinal.{u}) := by simp
  have hcoeff_α : cnfCoeff α = cnfCoeff β + Finsupp.single γ 1 := by
    rw [← heq, cnfSeparated_iff_add_eq_nadd.mp hβ, cnfCoeff_nadd, h1,
      cnfCoeff_omega0_opow_mul_natCast]
  have hγ_eq : γ = shortCNFExp α := by
    apply le_antisymm
    · have hmem := shortCNFExp_mem_support hα
      rw [hcoeff_α] at hmem
      rcases Finset.mem_union.mp (Finsupp.support_add hmem) with heβ | heγ
      · rcases cnfSeparated_opow_right_iff.mp hβ with rfl | hsep
        · simp at heβ
        · exact hsep _ heβ
      · rw [Finsupp.support_single γ Nat.one_ne_zero, Finset.mem_singleton] at heγ
        exact heγ.ge
    · apply shortCNFExp_le_of_mem_support
      rw [hcoeff_α, Finsupp.mem_support_iff, add_apply, Finsupp.single_eq_same]
      omega
  subst hγ_eq
  refine ⟨?_, rfl⟩
  rw [shortCNFBase, hcoeff_α, cnfDecAt_add_single_right, cnfEval_cnfCoeff]

/-- Short Cantor normal form of a successor ordinal $\beta + 1$. -/
lemma shortCNF_add_one (β : Ordinal.{u}) :
    shortCNFBase (β + 1) = β ∧ shortCNFExp (β + 1) = 0 := by
  have hsep : CNFSeparated β (ω ^ (0 : Ordinal.{u})) := by
    rw [cnfSeparated_opow_right_iff]
    exact Or.inr fun e _ ↦ zero_le (a := e)
  have heq : β + ω ^ (0 : Ordinal.{u}) = β + 1 := by simp
  exact (shortCNF_unique hsep heq).imp Eq.symm Eq.symm

/-- Short Cantor normal form of a single power $\omega^\gamma$. -/
lemma shortCNF_omega0_opow (γ : Ordinal.{u}) :
    shortCNFBase (ω ^ γ) = 0 ∧ shortCNFExp (ω ^ γ) = γ := by
  have hsep : CNFSeparated (0 : Ordinal.{u}) (ω ^ γ) := cnfSeparated_zero_left _
  have heq : (0 : Ordinal.{u}) + ω ^ γ = ω ^ γ := zero_add _
  exact (shortCNF_unique hsep heq).imp Eq.symm Eq.symm

/-- $\varepsilon_0$ is a limit ordinal. -/
lemma isSuccLimit_epsilon0 : Order.IsSuccLimit (epsilon.{u} 0) := by
  rw [← omega0_opow_epsilon 0]
  exact isSuccLimit_opow_left isSuccLimit_omega0 (ne_of_gt (epsilon_pos 0))

/-- Adding `1` to an ordinal strictly below $\varepsilon_0$ stays strictly below $\varepsilon_0$. -/
lemma add_one_lt_epsilon0 {α : Ordinal.{u}} (hα : α < epsilon.{u} 0) :
    α + 1 < epsilon.{u} 0 :=
  isSuccLimit_epsilon0.add_one_lt hα

/-- Closure of $[0, \varepsilon_0)$ under ordinary ordinal addition. -/
lemma add_lt_epsilon0 {α β : Ordinal.{u}}
    (hα : α < epsilon.{u} 0) (hβ : β < epsilon.{u} 0) :
    α + β < epsilon.{u} 0 := by
  have hprin := isPrincipal_add_omega0_opow (epsilon.{u} 0)
  rw [omega0_opow_epsilon 0] at hprin
  exact hprin hα hβ

/-- Closure of $[0, \varepsilon_0)$ under base-$\omega$ exponentiation. -/
lemma omega0_opow_lt_epsilon0 {γ : Ordinal.{u}} (hγ : γ < epsilon.{u} 0) :
    ω ^ γ < epsilon.{u} 0 := by
  calc ω ^ γ < ω ^ epsilon.{u} 0 := (opow_lt_opow_iff_right one_lt_omega0).mpr hγ
    _ = epsilon.{u} 0 := omega0_opow_epsilon 0

/-- For every nonzero $\alpha < \varepsilon_0$, the short Cantor normal form exponent satisfies
`shortCNFExp α < α`. -/
theorem shortCNFExp_lt_of_lt_epsilon0 {α : Ordinal.{u}}
    (hα0 : 0 < α) (hα : α < epsilon.{u} 0) :
    shortCNFExp α < α := by
  by_contra! hle
  have h1 : α ≤ ω ^ shortCNFExp α := hle.trans (right_le_opow _ one_lt_omega0)
  have h2 : ω ^ shortCNFExp α ≤ α := by
    conv_rhs => rw [shortCNF_eq hα0]
    exact le_add_self
  have hfix : ω ^ α ≤ α := by
    have heq : ω ^ shortCNFExp α = α := le_antisymm h2 h1
    have hexp : shortCNFExp α = α := le_antisymm (h2.trans' (right_le_opow _ one_lt_omega0)) hle
    rw [hexp] at heq
    exact heq.le
  exact hα.not_ge (epsilon_zero_le_of_omega0_opow_le hfix)

/-- For every nonzero ordinal $\alpha$, `shortCNFBase α < α`. -/
lemma shortCNFBase_lt {α : Ordinal.{u}} (hα0 : 0 < α) : shortCNFBase α < α := by
  conv_rhs => rw [shortCNF_eq hα0]
  exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)

/-- Ketonen–Solovay fundamental sequence $\{\alpha\}(x)$ for $\alpha < \varepsilon_0$ and
$x \in \mathbb{N}$, defined by well-founded recursion on $\alpha$. -/
noncomputable def ksFundSeq : Ordinal.{u} → ℕ → Ordinal.{u} :=
  WellFounded.fix wellFounded_lt fun α rec x ↦ by
    classical
    exact if hα : 0 < α then
      let β := shortCNFBase α
      let γ := shortCNFExp α
      if hγ : γ < α then
        if γ = 0 then
          β
        else if Order.IsSuccLimit γ then
          β + ω ^ (rec γ hγ x)
        else
          β + ω ^ (ordPred γ) * (Nat.cast x : Ordinal.{u})
      else 0
    else 0

/-- Evaluating `ksFundSeq` at `0` gives `0`. -/
@[simp, grind =]
lemma ksFundSeq_zero (x : ℕ) : ksFundSeq (0 : Ordinal.{u}) x = 0 := by
  rw [ksFundSeq, WellFounded.fix_eq]
  simp

/-- Unfolding `ksFundSeq` when the short Cantor normal form exponent is `0` (successor case). -/
lemma ksFundSeq_of_shortCNFExp_eq_zero {α : Ordinal.{u}}
    (hα0 : 0 < α) (hα : α < epsilon.{u} 0) (hγ0 : shortCNFExp α = 0) (x : ℕ) :
    ksFundSeq α x = shortCNFBase α := by
  classical
  have hγ : shortCNFExp α < α := shortCNFExp_lt_of_lt_epsilon0 hα0 hα
  rw [ksFundSeq, WellFounded.fix_eq]
  simp [hα0, hγ0]

/-- Unfolding `ksFundSeq` when the short Cantor normal form exponent is a limit ordinal. -/
lemma ksFundSeq_of_isSuccLimit_shortCNFExp {α : Ordinal.{u}}
    (hα0 : 0 < α) (hα : α < epsilon.{u} 0) (hlim : Order.IsSuccLimit (shortCNFExp α)) (x : ℕ) :
    ksFundSeq α x = shortCNFBase α + ω ^ (ksFundSeq (shortCNFExp α) x) := by
  classical
  have hγ : shortCNFExp α < α := shortCNFExp_lt_of_lt_epsilon0 hα0 hα
  have hne0 : shortCNFExp α ≠ 0 := hlim.ne_bot
  rw [ksFundSeq, WellFounded.fix_eq]
  simp [hα0, hγ, hne0, hlim]

/-- Unfolding `ksFundSeq` when the short Cantor normal form exponent is a successor ordinal. -/
lemma ksFundSeq_of_succ_shortCNFExp {α : Ordinal.{u}}
    (hα0 : 0 < α) (hα : α < epsilon.{u} 0)
    (hγ0 : shortCNFExp α ≠ 0) (hlim : ¬ Order.IsSuccLimit (shortCNFExp α)) (x : ℕ) :
    ksFundSeq α x =
      shortCNFBase α + ω ^ (ordPred (shortCNFExp α)) * (Nat.cast x : Ordinal.{u}) := by
  classical
  have hγ : shortCNFExp α < α := shortCNFExp_lt_of_lt_epsilon0 hα0 hα
  rw [ksFundSeq, WellFounded.fix_eq]
  simp [hα0, hγ, hγ0, hlim]

/-- Fundamental sequence of a successor ordinal $\alpha + 1 < \varepsilon_0$ is $\alpha$. -/
@[simp, grind =]
theorem ksFundSeq_add_one {α : Ordinal.{u}} (hα : α < epsilon.{u} 0) (x : ℕ) :
    ksFundSeq (α + 1) x = α := by
  have hα1_0 : 0 < α + 1 := zero_lt_one.trans_le le_add_self
  have hα1 : α + 1 < epsilon.{u} 0 := add_one_lt_epsilon0 hα
  rw [ksFundSeq_of_shortCNFExp_eq_zero hα1_0 hα1 (shortCNF_add_one α).2, (shortCNF_add_one α).1]

private lemma not_isSuccLimit_add_one (γ : Ordinal.{u}) : ¬ Order.IsSuccLimit (γ + 1) := by
  rw [← Order.succ_eq_add_one]
  exact Order.not_isSuccLimit_succ (a := γ)

/-- Fundamental sequence of $\omega^{\gamma + 1}$ is $\omega^\gamma \cdot x$. -/
@[grind =]
theorem ksFundSeq_opow_succ {γ : Ordinal.{u}} (hγ : γ < epsilon.{u} 0) (x : ℕ) :
    ksFundSeq (ω ^ (γ + 1)) x = ω ^ γ * (Nat.cast x : Ordinal.{u}) := by
  have hpos : 0 < (ω ^ (γ + 1) : Ordinal.{u}) := opow_pos _ omega0_pos
  have hlt : (ω ^ (γ + 1) : Ordinal.{u}) < epsilon.{u} 0 :=
    omega0_opow_lt_epsilon0 (add_one_lt_epsilon0 hγ)
  have hne0 : shortCNFExp (ω ^ (γ + 1)) ≠ 0 := by
    rw [(shortCNF_omega0_opow (γ + 1)).2]; simp
  have hnlim : ¬ Order.IsSuccLimit (shortCNFExp (ω ^ (γ + 1))) := by
    rw [(shortCNF_omega0_opow (γ + 1)).2]; exact not_isSuccLimit_add_one γ
  rw [ksFundSeq_of_succ_shortCNFExp hpos hlt hne0 hnlim, (shortCNF_omega0_opow (γ + 1)).1,
    (shortCNF_omega0_opow (γ + 1)).2, ordPred_add_one, zero_add]

/-- Fundamental sequence of $\omega^\gamma$ for a limit ordinal $\gamma < \varepsilon_0$ is
$\omega^{\{\gamma\}(x)}$. -/
theorem ksFundSeq_opow_limit {γ : Ordinal.{u}} (hγ : γ < epsilon.{u} 0)
    (hlim : Order.IsSuccLimit γ) (x : ℕ) :
    ksFundSeq (ω ^ γ) x = ω ^ (ksFundSeq γ x) := by
  have hpos : 0 < (ω ^ γ : Ordinal.{u}) := opow_pos _ omega0_pos
  have hlt : (ω ^ γ : Ordinal.{u}) < epsilon.{u} 0 := omega0_opow_lt_epsilon0 hγ
  have hlim' : Order.IsSuccLimit (shortCNFExp (ω ^ γ)) := by
    rwa [(shortCNF_omega0_opow γ).2]
  rw [ksFundSeq_of_isSuccLimit_shortCNFExp hpos hlt hlim', (shortCNF_omega0_opow γ).1,
    (shortCNF_omega0_opow γ).2, zero_add]

/-- Mesh evaluation (Ketonen–Solovay 1981): if $\beta \gg \alpha$ and $0 < \alpha < \varepsilon_0$
with $\beta < \varepsilon_0$, then $\{\beta + \alpha\}(x) = \beta + \{\alpha\}(x)$. -/
theorem ksFundSeq_of_cnfSeparated {β α : Ordinal.{u}}
    (hβ : β < epsilon.{u} 0) (hα : α < epsilon.{u} 0)
    (hsep : CNFSeparated β α) (hα0 : 0 < α) (x : ℕ) :
    ksFundSeq (β + α) x = β + ksFundSeq α x := by
  classical
  have hβα0 : 0 < β + α := lt_of_lt_of_le hα0 le_add_self
  have hβα : β + α < epsilon.{u} 0 := add_lt_epsilon0 hβ hα
  have hshort_α : shortCNFBase α + ω ^ shortCNFExp α = α := (shortCNF_eq hα0).symm
  have hsep_α : CNFSeparated (shortCNFBase α) (ω ^ shortCNFExp α) := cnfSeparated_shortCNF α
  have hsep_sum : CNFSeparated (β + shortCNFBase α) (ω ^ shortCNFExp α) := by
    rw [cnfSeparated_opow_right_iff] at hsep_α ⊢
    rcases eq_or_ne (β + shortCNFBase α) 0 with h0 | hne
    · exact Or.inl h0
    · right
      intro e he
      rcases eq_or_ne β 0 with rfl | hβ0
      · rw [zero_add] at he
        rcases hsep_α with hb0 | hb
        · rw [hb0, cnfCoeff_zero, Finsupp.support_zero] at he
          exact (Finset.notMem_empty _ he).elim
        · exact hb e he
      · have hsep_b : CNFSeparated β (shortCNFBase α) := by
          rcases eq_or_ne (shortCNFBase α) 0 with hb0 | hbne
          · rw [hb0]; exact cnfSeparated_zero_right β
          · right; right
            intro e₁ he₁ e₂ he₂
            rcases hsep with rfl | rfl | hsep'
            · exact (hα0.ne' rfl).elim
            · exact (hβ0 rfl).elim
            · refine hsep' e₁ he₁ e₂ ?_
              rw [shortCNFBase, cnfCoeff_cnfEval] at he₂
              rw [Finsupp.mem_support_iff] at he₂ ⊢
              rw [cnfDecAt_apply] at he₂
              split_ifs at he₂ <;> omega
        rw [cnfSeparated_iff_add_eq_nadd.mp hsep_b, cnfCoeff_nadd] at he
        rcases Finset.mem_union.mp (Finsupp.support_add he) with he₁ | he₂
        · rcases hsep with rfl | rfl | hsep'
          · exact (hα0.ne' rfl).elim
          · exact (hβ0 rfl).elim
          · exact hsep' e he₁ (shortCNFExp α) (shortCNFExp_mem_support hα0)
        · rcases hsep_α with hb0 | hb
          · rw [hb0, cnfCoeff_zero, Finsupp.support_zero] at he₂
            exact (Finset.notMem_empty _ he₂).elim
          · exact hb e he₂
  have heq_sum : (β + shortCNFBase α) + ω ^ shortCNFExp α = β + α := by
    rw [add_assoc, hshort_α]
  obtain ⟨hbase_eq, hexp_eq⟩ := shortCNF_unique hsep_sum heq_sum
  by_cases hγ0 : shortCNFExp α = 0
  · have hγ0' : shortCNFExp (β + α) = 0 := hexp_eq ▸ hγ0
    rw [ksFundSeq_of_shortCNFExp_eq_zero hβα0 hβα hγ0',
      ksFundSeq_of_shortCNFExp_eq_zero hα0 hα hγ0, ← hbase_eq]
  · by_cases hlim : Order.IsSuccLimit (shortCNFExp α)
    · have hlim' : Order.IsSuccLimit (shortCNFExp (β + α)) := hexp_eq ▸ hlim
      rw [ksFundSeq_of_isSuccLimit_shortCNFExp hβα0 hβα hlim',
        ksFundSeq_of_isSuccLimit_shortCNFExp hα0 hα hlim, ← hbase_eq, ← hexp_eq, add_assoc]
    · have hγ0' : shortCNFExp (β + α) ≠ 0 := hexp_eq ▸ hγ0
      have hlim' : ¬ Order.IsSuccLimit (shortCNFExp (β + α)) := hexp_eq ▸ hlim
      rw [ksFundSeq_of_succ_shortCNFExp hβα0 hβα hγ0' hlim',
        ksFundSeq_of_succ_shortCNFExp hα0 hα hγ0 hlim, ← hbase_eq, ← hexp_eq, add_assoc]

/-- Strict descent of Ketonen–Solovay fundamental sequences: for $0 < \alpha < \varepsilon_0$ and
$x \in \mathbb{N}$, $\{\alpha\}(x) < \alpha$. -/
theorem ksFundSeq_lt {α : Ordinal.{u}} (hα0 : 0 < α) (hα : α < epsilon.{u} 0) (x : ℕ) :
    ksFundSeq α x < α := by
  classical
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    have hγ_lt : shortCNFExp α < α := shortCNFExp_lt_of_lt_epsilon0 hα0 hα
    have hγ_eps : shortCNFExp α < epsilon.{u} 0 := hγ_lt.trans hα
    by_cases hγ0 : shortCNFExp α = 0
    · rw [ksFundSeq_of_shortCNFExp_eq_zero hα0 hα hγ0]
      exact shortCNFBase_lt hα0
    · by_cases hlim : Order.IsSuccLimit (shortCNFExp α)
      · rw [ksFundSeq_of_isSuccLimit_shortCNFExp hα0 hα hlim]
        conv_rhs => rw [shortCNF_eq hα0]
        refine (isNormal_add_right _).strictMono ((opow_lt_opow_iff_right one_lt_omega0).mpr ?_)
        exact ih (shortCNFExp α) hγ_lt hlim.pos hγ_eps
      · rw [ksFundSeq_of_succ_shortCNFExp hα0 hα hγ0 hlim]
        conv_rhs => rw [shortCNF_eq hα0]
        refine (isNormal_add_right _).strictMono ?_
        have hsucc : ordPred (shortCNFExp α) + 1 = shortCNFExp α := by
          induction hγ : shortCNFExp α using Ordinal.limitRecOn with
          | zero => exact (hγ0 hγ).elim
          | add_one δ _ => rw [ordPred_add_one]
          | limit δ hlim' _ => exact (hlim (hγ ▸ hlim')).elim
        calc ω ^ ordPred (shortCNFExp α) * (Nat.cast x : Ordinal.{u})
            < ω ^ ordPred (shortCNFExp α) * ω :=
              (isNormal_mul_right (opow_pos _ omega0_pos)).strictMono (natCast_lt_omega0 x)
          _ = ω ^ (ordPred (shortCNFExp α) + 1) := (opow_add_one _ _).symm
          _ = ω ^ shortCNFExp α := by rw [hsucc]

/-- Closure of $[0, \varepsilon_0)$ under `ksFundSeq`. -/
lemma ksFundSeq_lt_epsilon0 {α : Ordinal.{u}} (hα : α < epsilon.{u} 0) (x : ℕ) :
    ksFundSeq α x < epsilon.{u} 0 := by
  rcases eq_or_lt_of_le (zero_le (a := α)) with h0 | hα0
  · rw [← h0, ksFundSeq_zero]; exact epsilon_pos 0
  · exact (ksFundSeq_lt hα0 hα x).trans hα

end Ordinal

end FundamentalSequences
