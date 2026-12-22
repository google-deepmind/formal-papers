module

public import PaperLib.Combinatorics.Additive.Sidon
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Sym

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.DivisibleHull
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Higher Sidon Sets, Representation Counts, and Higher Additive and Multiplicative Energies

This module develops the theory of higher-order multiplicative and additive Sidon sets
($B_h^\times[g]$ and $B_h^+[g]$ sets), higher representation functions $m_s(A; n)$ and
$r_s(A; n)$, higher energies $M_{s,k}(A)$ and $E_{s,k}(A)$, and their fundamental Cauchy–Schwarz,
energy-monotonicity, and multilinear Hölder inequalities.

## Main declarations

* `Set.IsMulSidonOfOrder`, `Set.IsAddSidonOfOrder`, `Set.isMulSidonOfOrder_def`,
  `Set.isAddSidonOfOrder_def`, `Set.isMulSidonOfOrder_iff`, `Set.isAddSidonOfOrder_iff`,
  `Set.IsMulSidonOfOrder.mono`, `Set.IsMulSidonOfOrder.mono_bound`,
  `Set.isMulSidonOfOrder_zero`, `Set.IsMulSidonOfOrder.instDecidable`:
  higher-order Sidon sets $B_h^\times[g]$ and $B_h^+[g]$ via `Sym α h`, monotonicity, and
  decidability.
* `Set.isMulSidonOfOrder_two_one_iff_isMulSidon`, `Set.isAddSidonOfOrder_two_one_iff_isAddSidon`,
  `Set.exists_isAddSidonOfOrder_int`, `Set.exists_not_isAddSidonOfOrder_int`:
  bridges to `Set.IsMulSidon`/`Set.IsAddSidon` and integer witnesses.
* `Finset.mulRepCount`, `Finset.addRepCount`, `Finset.mulRepCount_def`,
  `Finset.mulRepCount_eq_card_filter`, `Finset.sum_mulRepCount`,
  `Finset.mulRepCount_le_card_pow`, `Finset.mulRepCount_two_eq_convolution`,
  `Finset.mulRepCount_le_mul_factorial_of_isMulSidonOfOrder` (and `@[to_additive]` counterparts):
  ordered $s$-tuple representation counts and upper bounds from higher Sidon properties.
* `Finset.mulHigherEnergy`, `Finset.addHigherEnergy`, `Finset.mulHigherEnergy_def`,
  `Finset.mulHigherEnergy_eq_sum_filter`, `Finset.mulHigherEnergy_two_eq_card_filter`,
  `Finset.mulHigherEnergy_two_two_eq_mulEnergy`, `Finset.mulHigherEnergy_le_card_pow`,
  `Finset.mulHigherEnergy_smul`, `Finset.mulHigherEnergy_eq_addHigherEnergy_log`,
  `Finset.card_pow_le_card_image_mul_mulHigherEnergy` (and `@[to_additive]` counterparts):
  higher energies, invariances, log bridge, and Cauchy–Schwarz bounds.
* `Finset.mulHigherEnergy_le_card_pow_mul_mulHigherEnergy`,
  `Finset.addHigherEnergy_le_card_pow_mul_addHigherEnergy`,
  `Finset.card_filter_sum_eq_sum_le_prod_addHigherEnergy_rpow`,
  `Finset.mulRepCount_two_mul_le_mulHigherEnergy`,
  `Finset.addRepCount_two_mul_le_addHigherEnergy`:
  energy monotonicity, multilinear Hölder bound, and even-order representation bounds.

## References

* Melvyn B. Nathanson, *Sidon sets for linear forms*, arXiv:2101.01034 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped Pointwise Combinatorics.Additive

namespace Set

/-! ### Higher Sidon Sets $B_h^\times[g]$ and $B_h^+[g]$ -/

section CommMonoid

variable {α : Type*} [CommMonoid α]

/-- A subset `S` of a commutative monoid `α` is a multiplicative $B_h[g]$ set (higher Sidon set
of order `h` and multiplicity bound `g`) if for every `p : α`, at most `g` unordered `h`-multisets
`m : Sym α h` with entries in `S` have product `p`. -/
@[to_additive
/-- A subset `S` of an additive commutative monoid `α` is an additive $B_h[g]$ set (higher Sidon
set of order `h` and multiplicity bound `g`) if for every `p : α`, at most `g` unordered
`h`-multisets `m : Sym α h` with entries in `S` have sum `p`. -/]
def IsMulSidonOfOrder (S : Set α) (h g : ℕ) : Prop :=
  ∀ p : α, ∀ F : Finset (Sym α h),
    (∀ m ∈ F, (∀ a ∈ m, a ∈ S) ∧ (m : Multiset α).prod = p) → F.card ≤ g

/-- Definitional equality unfolding `Set.IsMulSidonOfOrder`. -/
@[to_additive
/-- Definitional equality unfolding `Set.IsAddSidonOfOrder`. -/]
theorem isMulSidonOfOrder_def (S : Set α) (h g : ℕ) :
    IsMulSidonOfOrder S h g =
      (∀ p : α, ∀ F : Finset (Sym α h),
        (∀ m ∈ F, (∀ a ∈ m, a ∈ S) ∧ (m : Multiset α).prod = p) → F.card ≤ g) :=
  rfl

/-- Logical characterization of `Set.IsMulSidonOfOrder` in terms of unordered `h`-multisets. -/
@[to_additive (attr := grind =)
/-- Logical characterization of `Set.IsAddSidonOfOrder` in terms of unordered `h`-multisets. -/]
theorem isMulSidonOfOrder_iff {S : Set α} {h g : ℕ} :
    IsMulSidonOfOrder S h g ↔
      ∀ p : α, ∀ F : Finset (Sym α h),
        (∀ m ∈ F, (∀ a ∈ m, a ∈ S) ∧ (m : Multiset α).prod = p) → F.card ≤ g :=
  Iff.rfl

/-- Finite-set fiber characterization of `Set.IsMulSidonOfOrder` for `A : Finset α`. -/
@[to_additive
/-- Finite-set fiber characterization of `Set.IsAddSidonOfOrder` for `A : Finset α`. -/]
theorem isMulSidonOfOrder_coe_iff_card_filter_le [DecidableEq α]
    {A : Finset α} {h g : ℕ} :
    IsMulSidonOfOrder (A : Set α) h g ↔
      ∀ p ∈ (A.sym h).image (fun m : Sym α h ↦ (m : Multiset α).prod),
        ((A.sym h).filter fun m : Sym α h ↦ (m : Multiset α).prod = p).card ≤ g := by
  refine ⟨fun hS p _ ↦ hS p _ fun m hm ↦ ?_, fun hF p F hFp ↦ ?_⟩
  · rw [mem_filter, mem_sym_iff] at hm
    exact ⟨fun a ha ↦ mem_coe.mpr (hm.1 a ha), hm.2⟩
  · rcases F.eq_empty_or_nonempty with rfl | ⟨m₀, hm₀⟩
    · simp
    · have hm₀' := hFp m₀ hm₀
      have hp : p ∈ (A.sym h).image (fun m : Sym α h ↦ (m : Multiset α).prod) :=
        Finset.mem_image.mpr ⟨m₀, mem_sym_iff.mpr fun a ha ↦ mem_coe.mp (hm₀'.1 a ha), hm₀'.2⟩
      refine (Finset.card_le_card fun m hm ↦ ?_).trans (hF p hp)
      rw [mem_filter, mem_sym_iff]
      exact ⟨fun a ha ↦ mem_coe.mp ((hFp m hm).1 a ha), (hFp m hm).2⟩

/-- Decidability of `Set.IsMulSidonOfOrder` on coerced finite sets `A : Finset α`. -/
@[to_additive
/-- Decidability of `Set.IsAddSidonOfOrder` on coerced finite sets `A : Finset α`. -/]
instance IsMulSidonOfOrder.instDecidable [DecidableEq α] {A : Finset α} {h g : ℕ} :
    Decidable (IsMulSidonOfOrder (A : Set α) h g) :=
  decidable_of_iff _ isMulSidonOfOrder_coe_iff_card_filter_le.symm

/-- Subsets of multiplicative $B_h[g]$ sets are multiplicative $B_h[g]$ sets. -/
@[to_additive
/-- Subsets of additive $B_h[g]$ sets are additive $B_h[g]$ sets. -/]
theorem IsMulSidonOfOrder.mono {S T : Set α} {h g : ℕ} (hST : S ⊆ T)
    (hT : IsMulSidonOfOrder T h g) : IsMulSidonOfOrder S h g :=
  fun p F hF ↦ hT p F fun m hm ↦ ⟨fun a ha ↦ hST ((hF m hm).1 a ha), (hF m hm).2⟩

/-- Enlarging the multiplicity bound preserves the multiplicative $B_h[g]$ property. -/
@[to_additive
/-- Enlarging the multiplicity bound preserves the additive $B_h[g]$ property. -/]
theorem IsMulSidonOfOrder.mono_bound {S : Set α} {h g₁ g₂ : ℕ} (hg : g₁ ≤ g₂)
    (hS : IsMulSidonOfOrder S h g₁) : IsMulSidonOfOrder S h g₂ :=
  fun p F hF ↦ (hS p F hF).trans hg

/-- At order `h = 0`, a subset is a multiplicative $B_0[g]$ set if and only if `1 ≤ g`. -/
@[to_additive (attr := simp)
/-- At order `h = 0`, a subset is an additive $B_0[g]$ set if and only if `1 ≤ g`. -/]
theorem isMulSidonOfOrder_zero_iff {S : Set α} {g : ℕ} :
    IsMulSidonOfOrder S 0 g ↔ 1 ≤ g := by
  refine ⟨fun hS ↦ ?_, fun hg _ F _ ↦ ?_⟩
  · have h1 := hS 1 {Sym.nil} (by simp)
    simpa using h1
  · have hF : F.card ≤ 1 := Finset.card_le_one.mpr fun m₁ _ m₂ _ ↦
      (Sym.eq_nil_of_card_zero m₁).trans (Sym.eq_nil_of_card_zero m₂).symm
    exact hF.trans hg

/-- Every subset is a multiplicative $B_0[g]$ set when `1 ≤ g`. -/
@[to_additive
/-- Every subset is an additive $B_0[g]$ set when `1 ≤ g`. -/]
theorem isMulSidonOfOrder_zero {S : Set α} {g : ℕ} (hg : 1 ≤ g) :
    IsMulSidonOfOrder S 0 g :=
  isMulSidonOfOrder_zero_iff.mpr hg

/-- For `1 ≤ h`, the empty subset is a multiplicative $B_h[g]$ set for every `g`. -/
@[to_additive
/-- For `1 ≤ h`, the empty subset is an additive $B_h[g]$ set for every `g`. -/]
theorem isMulSidonOfOrder_empty {h g : ℕ} (hh : 1 ≤ h) :
    IsMulSidonOfOrder (∅ : Set α) h g := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hh) with ⟨h', rfl⟩
  intro p F hF
  rcases F.eq_empty_or_nonempty with rfl | ⟨m, hm⟩
  · simp
  · obtain ⟨a, ha⟩ := Sym.exists_mem m
    exact ((hF m hm).1 a ha).elim

/-- For `1 ≤ h`, `S` is a multiplicative $B_h[0]$ set if and only if `S = ∅`. -/
@[to_additive
/-- For `1 ≤ h`, `S` is an additive $B_h[0]$ set if and only if `S = ∅`. -/]
theorem isMulSidonOfOrder_zero_bound_iff {S : Set α} {h : ℕ} (hh : 1 ≤ h) :
    IsMulSidonOfOrder S h 0 ↔ S = ∅ := by
  refine ⟨fun hS ↦ ?_, fun hS ↦ hS ▸ isMulSidonOfOrder_empty hh⟩
  by_contra hne
  obtain ⟨a, ha⟩ := ne_empty_iff_nonempty.mp hne
  let m : Sym α h := Sym.replicate h a
  simpa using hS (m : Multiset α).prod {m} (by simp [m, ha])

/-- Every subset of a commutative monoid is a multiplicative $B_1[g]$ set when `1 ≤ g`. -/
@[to_additive isAddSidonOfOrder_one
/-- Every subset of an additive commutative monoid is an additive $B_1[g]$ set when `1 ≤ g`. -/]
theorem isMulSidonOfOrder_one {S : Set α} {g : ℕ} (hg : 1 ≤ g) :
    IsMulSidonOfOrder S 1 g := by
  intro p F hF
  refine (Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_).trans hg
  obtain ⟨a₁, s₁, rfl⟩ := Sym.exists_eq_cons_of_succ m₁
  obtain ⟨a₂, s₂, rfl⟩ := Sym.exists_eq_cons_of_succ m₂
  rw [Sym.eq_nil_of_card_zero s₁, Sym.eq_nil_of_card_zero s₂]
  have hp₁ : a₁ = p := by
    simpa [Sym.eq_nil_of_card_zero s₁, Sym.coe_cons, Sym.coe_nil] using (hF _ hm₁).2
  have hp₂ : a₂ = p := by
    simpa [Sym.eq_nil_of_card_zero s₂, Sym.coe_cons, Sym.coe_nil] using (hF _ hm₂).2
  rw [hp₁, hp₂]

/-- Every subsingleton subset is a multiplicative $B_h[g]$ set whenever `1 ≤ g`. -/
@[to_additive
/-- Every subsingleton subset is an additive $B_h[g]$ set whenever `1 ≤ g`. -/]
theorem Subsingleton.isMulSidonOfOrder {S : Set α} (hS : S.Subsingleton) {h g : ℕ}
    (hg : 1 ≤ g) : IsMulSidonOfOrder S h g := by
  intro p F hF
  refine (Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_).trans hg
  rcases eq_or_ne h 0 with rfl | hh
  · exact (Sym.eq_nil_of_card_zero m₁).trans (Sym.eq_nil_of_card_zero m₂).symm
  · rcases Nat.exists_eq_succ_of_ne_zero hh with ⟨h', rfl⟩
    obtain ⟨a₁, s₁, hs₁⟩ := Sym.exists_eq_cons_of_succ m₁
    have ha₁S : a₁ ∈ S := (hF m₁ hm₁).1 a₁ (hs₁ ▸ Sym.mem_cons_self a₁ s₁)
    exact (Sym.eq_replicate.mpr fun b hb ↦ hS ((hF m₁ hm₁).1 b hb) ha₁S).trans
      (Sym.eq_replicate.mpr fun b hb ↦ hS ((hF m₂ hm₂).1 b hb) ha₁S).symm

/-- For `1 ≤ h`, every multiplicative $B_{h+1}[g]$ set is also a multiplicative $B_h[g]$ set. -/
@[to_additive
/-- For `1 ≤ h`, every additive $B_{h+1}[g]$ set is also an additive $B_h[g]$ set. -/]
theorem IsMulSidonOfOrder.of_succ {S : Set α} {h g : ℕ} (hh : 1 ≤ h)
    (hS : IsMulSidonOfOrder S (h + 1) g) : IsMulSidonOfOrder S h g := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · exact isMulSidonOfOrder_empty hh
  · intro p F hF
    rw [← Finset.card_image_of_injective F
      (fun m₁ m₂ hcons ↦ (Sym.cons_inj_right a₀ m₁ m₂).mp hcons)]
    refine hS (a₀ * p) (F.image (Sym.cons a₀)) fun m' hm' ↦ ?_
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hm'
    exact ⟨fun a ha ↦ (Sym.mem_cons.mp ha).elim (fun h ↦ h ▸ ha₀) ((hF m hm).1 a),
      by simp only [Sym.coe_cons, Multiset.prod_cons, (hF m hm).2]⟩

/-- **Bridge to `Set.IsMulSidon`**: a subset `S` of a commutative monoid is a multiplicative
$B_2[1]$ set if and only if `S` is a multiplicative Sidon set. -/
@[to_additive isAddSidonOfOrder_two_one_iff_isAddSidon
/-- **Bridge to `Set.IsAddSidon`**: a subset `S` of an additive commutative monoid is an additive
$B_2[1]$ set if and only if `S` is an additive Sidon set. -/]
theorem isMulSidonOfOrder_two_one_iff_isMulSidon {S : Set α} :
    IsMulSidonOfOrder S 2 1 ↔ IsMulSidon S := by
  classical
  refine ⟨fun hS a ha b hb c hc d hd habcd ↦ ?_, fun hS p F hF ↦ ?_⟩
  · let m₁ : Sym α 2 := a ::ₛ b ::ₛ Sym.nil
    let m₂ : Sym α 2 := c ::ₛ d ::ₛ Sym.nil
    have hm₁ : (∀ x ∈ m₁, x ∈ S) ∧ (m₁ : Multiset α).prod = a * b :=
      ⟨fun x hx ↦ by
        simp only [m₁, Sym.mem_cons, Sym.notMem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption,
        by simp [m₁, Sym.coe_cons, Sym.coe_nil]⟩
    have hm₂ : (∀ x ∈ m₂, x ∈ S) ∧ (m₂ : Multiset α).prod = a * b :=
      ⟨fun x hx ↦ by
        simp only [m₂, Sym.mem_cons, Sym.notMem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption,
        by simp [m₂, Sym.coe_cons, Sym.coe_nil, habcd]⟩
    have hcard := hS (a * b) {m₁, m₂} fun m hm ↦
      (Finset.mem_insert.mp hm).elim (· ▸ hm₁) fun hm' ↦ (Finset.mem_singleton.mp hm') ▸ hm₂
    have hm_eq : m₁ = m₂ := by
      by_contra hne; have h2 : ({m₁, m₂} : Finset (Sym α 2)).card = 2 := card_pair hne; omega
    have hmult : (a ::ₘ {b} : Multiset α) = c ::ₘ {d} := by
      simpa [m₁, m₂, Sym.coe_cons, Sym.coe_nil] using congrArg Sym.toMultiset hm_eq
    rw [Multiset.cons_eq_cons] at hmult
    rcases hmult with ⟨rfl, hbd⟩ | ⟨_, u, hu1, hu2⟩
    · exact Or.inl ⟨rfl, Multiset.singleton_inj.mp hbd⟩
    · have hcardu : u.card = 0 := by simpa using congrArg Multiset.card hu1
      rw [Multiset.card_eq_zero.mp hcardu] at hu1 hu2
      exact Or.inr ⟨(Multiset.singleton_inj.mp hu2).symm, Multiset.singleton_inj.mp hu1⟩
  · refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
    obtain ⟨a, s₁, rfl⟩ := Sym.exists_eq_cons_of_succ m₁
    obtain ⟨b, t₁, rfl⟩ := Sym.exists_eq_cons_of_succ s₁
    rw [Sym.eq_nil_of_card_zero t₁]
    obtain ⟨c, s₂, rfl⟩ := Sym.exists_eq_cons_of_succ m₂
    obtain ⟨d, t₂, rfl⟩ := Sym.exists_eq_cons_of_succ s₂
    rw [Sym.eq_nil_of_card_zero t₂]
    have ha : a ∈ S := (hF _ hm₁).1 a (Sym.mem_cons_self _ _)
    have hb : b ∈ S := (hF _ hm₁).1 b (Sym.mem_cons_of_mem (Sym.mem_cons_self _ _))
    have hc : c ∈ S := (hF _ hm₂).1 c (Sym.mem_cons_self _ _)
    have hd : d ∈ S := (hF _ hm₂).1 d (Sym.mem_cons_of_mem (Sym.mem_cons_self _ _))
    have hab : a * b = p := by
      have hp1 := (hF _ hm₁).2; rw [Sym.eq_nil_of_card_zero t₁] at hp1
      simpa [Sym.coe_cons, Sym.coe_nil] using hp1
    have hcd : c * d = p := by
      have hp2 := (hF _ hm₂).2; rw [Sym.eq_nil_of_card_zero t₂] at hp2
      simpa [Sym.coe_cons, Sym.coe_nil] using hp2
    rcases hS ha hb hc hd (hab.trans hcd.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym.cons_swap a b Sym.nil

end CommMonoid

section Witnesses

/-- Non-vacuity witness: `{0, 1, 5}` is a $3$-element additive $B_3[1]$ set in `ℤ`. -/
theorem exists_isAddSidonOfOrder_int :
    ∃ A : Finset ℤ, 3 ≤ #A ∧ Set.IsAddSidonOfOrder (A : Set ℤ) 3 1 :=
  ⟨{0, 1, 5}, by decide⟩

/-- Non-tautology witness: `{0, 1, 2}` is a $3$-element subset of `ℤ` that is not an additive
$B_3[1]$ set. -/
theorem exists_not_isAddSidonOfOrder_int :
    ∃ A : Finset ℤ, #A = 3 ∧ ¬ Set.IsAddSidonOfOrder (A : Set ℤ) 3 1 :=
  ⟨{0, 1, 2}, by decide⟩

end Witnesses

end Set

/-! ### Higher Representation Counts and Higher Energies -/

namespace Finset

section TupleSymHelper

private def tupleToSym {β : Type*} (h : ℕ) (a : Fin h → β) : Sym β h :=
  ⟨↑(List.ofFn a), by simp⟩

private lemma tupleToSym_mem_sym {β : Type*} [DecidableEq β] {h : ℕ} {B : Finset β}
    {a : Fin h → β} (ha : a ∈ Fintype.piFinset fun _ : Fin h ↦ B) :
    tupleToSym h a ∈ B.sym h := by
  rw [mem_sym_iff]
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (by simpa [tupleToSym] using hx)
  exact Fintype.mem_piFinset.mp ha i

@[to_additive]
private lemma tupleToSym_coe_prod {α : Type*} [CommMonoid α] {h : ℕ} (a : Fin h → α) :
    ((tupleToSym h a : Sym α h) : Multiset α).prod = ∏ i, a i := by
  change ((List.ofFn a : Multiset α)).prod = ∏ i, a i
  rw [Multiset.prod_coe, List.prod_ofFn]

private lemma card_filter_tupleToSym_eq_le_factorial {β : Type*} [DecidableEq β]
    (h : ℕ) (S : Finset (Fin h → β)) (m : Sym β h) :
    #{a ∈ S | tupleToSym h a = m} ≤ h.factorial := by
  let l : List β := Quotient.out (m : Multiset β)
  have hl_coe : (l : Multiset β) = (m : Multiset β) := Quotient.out_eq _
  have hl_len : l.length = h := by simpa using congrArg Multiset.card hl_coe
  calc #{a ∈ S | tupleToSym h a = m}
      ≤ #(l.permutations.toFinset) := by
        refine card_le_card_of_injOn List.ofFn (fun a ha ↦ ?_)
          (fun _ _ _ _ hfn ↦ List.ofFn_injective hfn)
        rw [mem_coe, mem_filter] at ha
        rw [mem_coe, List.mem_toFinset, List.mem_permutations, ← Multiset.coe_eq_coe, hl_coe]
        exact congrArg Sym.toMultiset ha.2
    _ ≤ l.permutations.length := List.toFinset_card_le _
    _ = h.factorial := by rw [List.length_permutations, hl_len]

end TupleSymHelper

section RepCountCommMonoid

variable {α : Type*} [CommMonoid α] [DecidableEq α]

/-- The ordered `s`-tuple multiplicative representation count `m_s(A; n)`: the number of
`s`-tuples `a : Fin s → α` with entries in `A` whose product equals `n`. -/
@[to_additive
/-- The ordered `s`-tuple additive representation count `r_s(A; n)`: the number of `s`-tuples
`a : Fin s → α` with entries in `A` whose sum equals `n`. -/]
def mulRepCount (s : ℕ) (A : Finset α) (n : α) : ℕ :=
  ((Fintype.piFinset fun _ : Fin s ↦ A).filter fun a ↦ ∏ i, a i = n).card

/-- Definitional equality unfolding `Finset.mulRepCount`. -/
@[to_additive
/-- Definitional equality unfolding `Finset.addRepCount`. -/]
theorem mulRepCount_def (s : ℕ) (A : Finset α) (n : α) :
    mulRepCount s A n =
      ((Fintype.piFinset fun _ : Fin s ↦ A).filter fun a ↦ ∏ i, a i = n).card :=
  rfl

/-- Filter-cardinality expression for `Finset.mulRepCount`. -/
@[to_additive
/-- Filter-cardinality expression for `Finset.addRepCount`. -/]
theorem mulRepCount_eq_card_filter (s : ℕ) (A : Finset α) (n : α) :
    mulRepCount s A n = #{a ∈ Fintype.piFinset fun _ : Fin s ↦ A | ∏ i, a i = n} :=
  rfl

/-- At `s = 0`, `mulRepCount 0 A n` is `1` if `n = 1` and `0` otherwise. -/
@[to_additive (attr := simp)
/-- At `s = 0`, `addRepCount 0 A n` is `1` if `n = 0` and `0` otherwise. -/]
theorem mulRepCount_zero (A : Finset α) (n : α) :
    mulRepCount 0 A n = if (1 : α) = n then 1 else 0 := by
  rw [mulRepCount_def]
  split_ifs with h
  · rw [filter_eq_self.mpr fun _ _ ↦ by simpa using h]; simp
  · rw [filter_eq_empty_iff.mpr fun _ _ ↦ by simpa using h]; simp

/-- For `1 ≤ s`, the representation count of `∅` vanishes identically. -/
@[to_additive (attr := simp)
/-- For `1 ≤ s`, the additive representation count of `∅` vanishes identically. -/]
theorem mulRepCount_empty {s : ℕ} (hs : 1 ≤ s) (n : α) :
    mulRepCount s (∅ : Finset α) n = 0 := by
  rw [mulRepCount_def, card_eq_zero, filter_eq_empty_iff]
  exact fun a ha ↦ (notMem_empty _ (Fintype.mem_piFinset.mp ha ⟨0, hs⟩)).elim

/-- At `s = 1`, `mulRepCount 1 A n` is `1` if `n ∈ A` and `0` otherwise. -/
@[to_additive (attr := simp) addRepCount_one
/-- At `s = 1`, `addRepCount 1 A n` is `1` if `n ∈ A` and `0` otherwise. -/]
theorem mulRepCount_one (A : Finset α) (n : α) :
    mulRepCount 1 A n = if n ∈ A then 1 else 0 := by
  rw [mulRepCount_def]
  split_ifs with hn
  · refine card_eq_one.mpr ⟨fun _ ↦ n, ?_⟩
    ext a
    simp only [mem_filter, Fintype.mem_piFinset, Fin.prod_univ_one, mem_singleton]
    exact ⟨fun ⟨_, ha⟩ ↦ funext fun i ↦ by fin_cases i; exact ha,
      fun h ↦ ⟨fun _ ↦ h ▸ hn, by simp [h]⟩⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro a ha hprod
    rw [Fintype.mem_piFinset] at ha; rw [Fin.prod_univ_one] at hprod
    exact hn (hprod ▸ ha 0)

/-- Monotonicity of `Finset.mulRepCount` under subset inclusion. -/
@[to_additive
/-- Monotonicity of `Finset.addRepCount` under subset inclusion. -/]
theorem mulRepCount_mono {s : ℕ} {A B : Finset α} (hAB : A ⊆ B) (n : α) :
    mulRepCount s A n ≤ mulRepCount s B n :=
  card_le_card (filter_subset_filter _ fun _ ha ↦
    Fintype.mem_piFinset.mpr fun i ↦ hAB (Fintype.mem_piFinset.mp ha i))

/-- `mulRepCount s A n` is positive if and only if `n` lies in the `s`-fold product image. -/
@[to_additive
/-- `addRepCount s A n` is positive if and only if `n` lies in the `s`-fold sum image. -/]
theorem mulRepCount_pos_iff {s : ℕ} {A : Finset α} {n : α} :
    0 < mulRepCount s A n ↔
      n ∈ (Fintype.piFinset fun _ : Fin s ↦ A).image fun a ↦ ∏ i, a i := by
  rw [mulRepCount_def, card_pos]; simp [Finset.Nonempty]

/-- `mulRepCount s A n` vanishes if and only if `n` does not lie in the `s`-fold product image. -/
@[to_additive
/-- `addRepCount s A n` vanishes if and only if `n` does not lie in the `s`-fold sum image. -/]
theorem mulRepCount_eq_zero_iff {s : ℕ} {A : Finset α} {n : α} :
    mulRepCount s A n = 0 ↔
      n ∉ (Fintype.piFinset fun _ : Fin s ↦ A).image fun a ↦ ∏ i, a i := by
  rw [← not_ne_iff, Nat.ne_zero_iff_zero_lt, mulRepCount_pos_iff]

/-- Summing `mulRepCount s A n` over the `s`-fold product image yields `#A ^ s`. -/
@[to_additive
/-- Summing `addRepCount s A n` over the `s`-fold sum image yields `#A ^ s`. -/]
theorem sum_mulRepCount (s : ℕ) (A : Finset α) :
    ∑ n ∈ (Fintype.piFinset fun _ : Fin s ↦ A).image (fun a ↦ ∏ i, a i),
      mulRepCount s A n = #A ^ s := by
  simp_rw [mulRepCount_def]
  rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr, Fintype.card_piFinset_const]
  exact fun a ha ↦ mem_image_of_mem _ ha

/-- If `(B : Set α)` is a multiplicative $B_h[g]$ set, then every `n` has at most `g * h!` ordered
`h`-tuple representations in `B`. -/
@[to_additive addRepCount_le_mul_factorial_of_isAddSidonOfOrder
/-- If `(B : Set α)` is an additive $B_h[g]$ set, then every `n` has at most `g * h!` ordered
`h`-tuple representations in `B`. -/]
theorem mulRepCount_le_mul_factorial_of_isMulSidonOfOrder {h g : ℕ} {B : Finset α}
    (hB : Set.IsMulSidonOfOrder (B : Set α) h g) (n : α) :
    mulRepCount h B n ≤ g * h.factorial := by
  rw [mulRepCount_def]
  set S : Finset (Fin h → α) :=
    (Fintype.piFinset fun _ : Fin h ↦ B).filter fun a ↦ ∏ i, a i = n
  set F : Finset (Sym α h) := S.image (tupleToSym h)
  have hF_card : F.card ≤ g := by
    refine hB n F fun m hm ↦ ?_
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hm
    have ha' := mem_filter.mp ha
    exact ⟨fun x hx ↦ mem_coe.mpr (mem_sym_iff.mp (tupleToSym_mem_sym ha'.1) x hx),
      by rw [tupleToSym_coe_prod, ha'.2]⟩
  have hfib_sum : #S = ∑ m ∈ F, #{a ∈ S | tupleToSym h a = m} := by
    rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
    exact fun a ha ↦ mem_image_of_mem _ ha
  calc #S = ∑ m ∈ F, #{a ∈ S | tupleToSym h a = m} := hfib_sum
    _ ≤ ∑ _m ∈ F, h.factorial := sum_le_sum fun m _ ↦
        card_filter_tupleToSym_eq_le_factorial h S m
    _ = F.card * h.factorial := by rw [sum_const, smul_eq_mul]
    _ ≤ g * h.factorial := Nat.mul_le_mul_right _ hF_card

end RepCountCommMonoid

section RepCountCancel

variable {α : Type*} [CancelCommMonoid α] [DecidableEq α]

/-- In a cancellative commutative monoid, `mulRepCount s A n ≤ #A ^ (s - 1)` for every
`1 ≤ s`. -/
@[to_additive addRepCount_le_card_pow
/-- In a cancellative additive commutative monoid, `addRepCount s A n ≤ #A ^ (s - 1)` for every
`1 ≤ s`. -/]
theorem mulRepCount_le_card_pow {s : ℕ} (hs : 1 ≤ s) (A : Finset α) (n : α) :
    mulRepCount s A n ≤ #A ^ (s - 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hs) with ⟨s', rfl⟩
  rw [mulRepCount_def, Nat.succ_sub_one, ← Fintype.card_piFinset_const A s']
  refine card_le_card_of_injOn (fun a i ↦ a i.succ)
    (fun a ha ↦ Fintype.mem_piFinset.mpr fun i ↦
      Fintype.mem_piFinset.mp (mem_filter.mp (mem_coe.mp ha)).1 i.succ)
    (fun a ha b hb hab ↦ ?_)
  rw [mem_coe, mem_filter] at ha hb
  have hprod_a : a 0 * ∏ i : Fin s', a i.succ = n := by simpa [Fin.prod_univ_succ] using ha.2
  have hprod_b : b 0 * ∏ i : Fin s', b i.succ = n := by simpa [Fin.prod_univ_succ] using hb.2
  have htail : (∏ i : Fin s', a i.succ) = ∏ i : Fin s', b i.succ :=
    prod_congr rfl fun i _ ↦ congrFun hab i
  exact funext (Fin.cases (mul_right_cancel (hprod_a.trans (htail ▸ hprod_b.symm)))
    (fun j ↦ congrFun hab j))

end RepCountCancel

section RepCountGroup

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- At `s = 2`, `mulRepCount 2 A n` equals the self-convolution `A.convolution A n`. -/
@[to_additive addRepCount_two_eq_addConvolution
/-- At `s = 2`, `addRepCount 2 A n` equals the additive self-convolution
`A.addConvolution A n`. -/]
theorem mulRepCount_two_eq_convolution (A : Finset G) (n : G) :
    mulRepCount 2 A n = A.convolution A n := by
  rw [mulRepCount_def, convolution]
  refine card_nbij' (fun a ↦ (a 0, a 1)) (fun p ↦ ![p.1, p.2]) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro a ha
    rw [mem_coe, mem_filter, Fintype.mem_piFinset, Fin.prod_univ_two] at ha
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨ha.1 0, ha.1 1⟩, ha.2⟩)
  · intro p hp
    rw [mem_coe, mem_filter, mem_product] at hp
    rw [mem_coe, mem_filter, Fintype.mem_piFinset, Fin.prod_univ_two]
    exact ⟨fun i ↦ by fin_cases i <;> simp [hp.1.1, hp.1.2], hp.2⟩
  · intro a _; ext i; fin_cases i <;> rfl

/-- Translation/dilation equivariance of `Finset.mulRepCount` in a commutative group. -/
@[to_additive (attr := simp)
/-- Translation equivariance of `Finset.addRepCount` in an additive commutative group. -/]
theorem mulRepCount_smul (s : ℕ) (x : G) (A : Finset G) (n : G) :
    mulRepCount s (x • A) (x ^ s * n) = mulRepCount s A n := by
  rw [mulRepCount_def, mulRepCount_def]
  refine card_nbij' (fun a i ↦ x⁻¹ * a i) (fun b i ↦ x * b i) ?_ ?_
    (fun _ _ ↦ by ext i; simp) (fun _ _ ↦ by ext i; simp)
  · intro a ha
    rw [mem_coe, mem_filter, Fintype.mem_piFinset] at ha ⊢
    refine ⟨fun i ↦ ?_, ?_⟩
    · obtain ⟨y, hy, hyx⟩ := mem_smul_finset.mp (ha.1 i)
      simpa [smul_eq_mul, ← hyx] using hy
    · rw [prod_mul_distrib, prod_const, card_fin, ha.2, ← mul_assoc, ← mul_pow, inv_mul_cancel,
        one_pow, one_mul]
  · intro b hb
    rw [mem_coe, mem_filter, Fintype.mem_piFinset] at hb ⊢
    exact ⟨fun i ↦ mem_smul_finset.mpr ⟨b i, hb.1 i, rfl⟩,
      by rw [prod_mul_distrib, prod_const, card_fin, hb.2]⟩

/-- Inversion invariance of `Finset.mulRepCount` in a commutative group. -/
@[to_additive (attr := simp)
/-- Negation invariance of `Finset.addRepCount` in an additive commutative group. -/]
theorem mulRepCount_inv (s : ℕ) (A : Finset G) (n : G) :
    mulRepCount s A⁻¹ n⁻¹ = mulRepCount s A n := by
  rw [mulRepCount_def, mulRepCount_def]
  refine card_nbij' (fun a i ↦ (a i)⁻¹) (fun b i ↦ (b i)⁻¹) ?_ ?_
    (fun _ _ ↦ by ext i; simp) (fun _ _ ↦ by ext i; simp)
  · intro a ha
    rw [mem_coe, mem_filter, Fintype.mem_piFinset] at ha ⊢
    refine ⟨fun i ↦ mem_inv'.mp (ha.1 i), ?_⟩
    dsimp only; rw [prod_inv_distrib, ha.2, inv_inv]
  · intro b hb
    rw [mem_coe, mem_filter, Fintype.mem_piFinset] at hb ⊢
    refine ⟨fun i ↦ mem_inv'.mpr (by simpa using hb.1 i), ?_⟩
    dsimp only; rw [prod_inv_distrib, hb.2]

end RepCountGroup

section HigherEnergyCommMonoid

variable {α : Type*} [CommMonoid α] [DecidableEq α]

/-- The `(s, k)`-higher multiplicative energy `M_{s,k}(A)` of a finite set `A`, defined as
`∑ n ∈ A^{(s)}, m_s(A; n)^k`. -/
@[to_additive
/-- The `(s, k)`-higher additive energy `E_{s,k}(A)` of a finite set `A`, defined as
`∑ n ∈ sA, r_s(A; n)^k`. -/]
def mulHigherEnergy (s k : ℕ) (A : Finset α) : ℕ :=
  ∑ n ∈ (Fintype.piFinset fun _ : Fin s ↦ A).image (fun a ↦ ∏ i, a i),
    (mulRepCount s A n) ^ k

/-- Definitional equality unfolding `Finset.mulHigherEnergy`. -/
@[to_additive
/-- Definitional equality unfolding `Finset.addHigherEnergy`. -/]
theorem mulHigherEnergy_def (s k : ℕ) (A : Finset α) :
    mulHigherEnergy s k A =
      ∑ n ∈ (Fintype.piFinset fun _ : Fin s ↦ A).image (fun a ↦ ∏ i, a i),
        (mulRepCount s A n) ^ k :=
  rfl

/-- At `k = 0`, `mulHigherEnergy s 0 A` equals the cardinality of the `s`-fold product set. -/
@[to_additive (attr := simp)
/-- At `k = 0`, `addHigherEnergy s 0 A` equals the cardinality of the `s`-fold sumset. -/]
theorem mulHigherEnergy_zero_right (s : ℕ) (A : Finset α) :
    mulHigherEnergy s 0 A =
      #((Fintype.piFinset fun _ : Fin s ↦ A).image fun a ↦ ∏ i, a i) := by
  simp [mulHigherEnergy_def]

/-- At `k = 1`, `mulHigherEnergy s 1 A` equals `#A ^ s`. -/
@[to_additive (attr := simp) addHigherEnergy_one_right
/-- At `k = 1`, `addHigherEnergy s 1 A` equals `#A ^ s`. -/]
theorem mulHigherEnergy_one_right (s : ℕ) (A : Finset α) :
    mulHigherEnergy s 1 A = #A ^ s := by
  simpa [mulHigherEnergy_def] using sum_mulRepCount s A

/-- For `1 ≤ s`, the higher multiplicative energy of `∅` vanishes. -/
@[to_additive (attr := simp)
/-- For `1 ≤ s`, the higher additive energy of `∅` vanishes. -/]
theorem mulHigherEnergy_empty {s : ℕ} (hs : 1 ≤ s) (k : ℕ) :
    mulHigherEnergy s k (∅ : Finset α) = 0 := by
  rw [mulHigherEnergy_def]
  have hempty : (Fintype.piFinset fun _ : Fin s ↦ (∅ : Finset α)) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    exact fun a ha ↦ notMem_empty _ (Fintype.mem_piFinset.mp ha ⟨0, hs⟩)
  simp [hempty]

/-- Solution-counting characterization of `mulHigherEnergy s k A` for `0 < k`: it counts
`k`-tuples of `s`-tuples in `A` having equal products. -/
@[to_additive
/-- Solution-counting characterization of `addHigherEnergy s k A` for `0 < k`: it counts
`k`-tuples of `s`-tuples in `A` having equal sums. -/]
theorem mulHigherEnergy_eq_sum_filter {s k : ℕ} (hk : 0 < k) (A : Finset α) :
    mulHigherEnergy s k A =
      #{a ∈ Fintype.piFinset (fun _ : Fin k ↦ Fintype.piFinset fun _ : Fin s ↦ A) |
        ∀ i : Fin k, ∏ j, a i j = ∏ j, a ⟨0, hk⟩ j} := by
  let P := Fintype.piFinset fun _ : Fin s ↦ A
  let img := P.image fun u ↦ ∏ j, u j
  let Q := (Fintype.piFinset fun _ : Fin k ↦ P).filter fun a ↦
    ∀ i : Fin k, ∏ j, a i j = ∏ j, a ⟨0, hk⟩ j
  have hfib : ∀ n ∈ img, #{a ∈ Q | ∏ j, a ⟨0, hk⟩ j = n} = (mulRepCount s A n) ^ k := by
    intro n _
    rw [mulRepCount_def, ← Fintype.card_piFinset_const _ k]
    refine card_nbij' (fun a i ↦ a i) (fun b i ↦ b i) ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · intro a ha
      rw [mem_coe, mem_filter] at ha
      have haQ := mem_filter.mp ha.1
      rw [mem_coe, Fintype.mem_piFinset]
      exact fun i ↦ mem_filter.mpr ⟨Fintype.mem_piFinset.mp haQ.1 i, (haQ.2 i).trans ha.2⟩
    · intro b hb
      rw [mem_coe, Fintype.mem_piFinset] at hb
      rw [mem_coe, mem_filter, mem_filter, Fintype.mem_piFinset]
      exact ⟨⟨fun i ↦ (mem_filter.mp (hb i)).1,
        fun i ↦ (mem_filter.mp (hb i)).2.trans (mem_filter.mp (hb ⟨0, hk⟩)).2.symm⟩,
        (mem_filter.mp (hb ⟨0, hk⟩)).2⟩
  rw [mulHigherEnergy_def, ← sum_congr rfl hfib, sum_card_fiberwise_eq_card_filter,
    filter_eq_self.mpr]
  exact fun a ha ↦ mem_image_of_mem _ (Fintype.mem_piFinset.mp (mem_filter.mp ha).1 ⟨0, hk⟩)

/-- Pair-of-tuples filter characterization of `mulHigherEnergy s 2 A`. -/
@[to_additive
/-- Pair-of-tuples filter characterization of `addHigherEnergy s 2 A`. -/]
theorem mulHigherEnergy_two_eq_card_filter (s : ℕ) (A : Finset α) :
    mulHigherEnergy s 2 A =
      #{ab ∈ (Fintype.piFinset fun _ : Fin s ↦ A) ×ˢ
          (Fintype.piFinset fun _ : Fin s ↦ A) | ∏ i, ab.1 i = ∏ i, ab.2 i} := by
  let P := Fintype.piFinset fun _ : Fin s ↦ A
  let img := P.image fun u ↦ ∏ i, u i
  let Q := (P ×ˢ P).filter fun ab ↦ ∏ i, ab.1 i = ∏ i, ab.2 i
  have hfib : ∀ n ∈ img, #{ab ∈ Q | ∏ i, ab.1 i = n} = (mulRepCount s A n) ^ 2 := by
    intro n _
    rw [mulRepCount_def, sq, ← card_product]
    refine card_nbij' (fun ab ↦ ab) (fun pq ↦ pq) ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · intro ab hab
      simp only [Q, mem_coe, mem_filter, mem_product] at hab ⊢
      exact ⟨⟨hab.1.1.1, hab.2⟩, ⟨hab.1.1.2, hab.1.2.symm.trans hab.2⟩⟩
    · intro pq hpq
      simp only [Q, mem_coe, mem_product, mem_filter] at hpq ⊢
      exact ⟨⟨⟨hpq.1.1, hpq.2.1⟩, hpq.1.2.trans hpq.2.2.symm⟩, hpq.1.2⟩
  rw [mulHigherEnergy_def, ← sum_congr rfl hfib, sum_card_fiberwise_eq_card_filter,
    filter_eq_self.mpr]
  exact fun ab hab ↦ mem_image_of_mem _ (mem_product.mp (mem_filter.mp hab).1).1

/-- At `s = 2, k = 2`, `mulHigherEnergy 2 2 A` coincides with `Finset.mulEnergy A A`. -/
@[to_additive
/-- At `s = 2, k = 2`, `addHigherEnergy 2 2 A` coincides with `Finset.addEnergy A A`. -/]
theorem mulHigherEnergy_two_two_eq_mulEnergy (A : Finset α) :
    mulHigherEnergy 2 2 A = Eₘ[A] := by
  rw [mulHigherEnergy_two_eq_card_filter, mulEnergy_eq_card_filter]
  refine card_nbij' (fun ab ↦ ((ab.1 0, ab.1 1), (ab.2 0, ab.2 1)))
    (fun q ↦ (![q.1.1, q.1.2], ![q.2.1, q.2.2])) ?_ ?_
    (fun _ _ ↦ by ext i <;> fin_cases i <;> rfl) (fun _ _ ↦ rfl)
  · intro ab hab
    rw [mem_coe, mem_filter, mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset,
      Fin.prod_univ_two, Fin.prod_univ_two] at hab
    exact mem_coe.mpr (mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_product.mpr ⟨hab.1.1 0, hab.1.1 1⟩,
        mem_product.mpr ⟨hab.1.2 0, hab.1.2 1⟩⟩, hab.2⟩)
  · intro q hq
    rw [mem_coe, mem_filter, mem_product, mem_product, mem_product] at hq
    rw [mem_coe, mem_filter, mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset,
      Fin.prod_univ_two, Fin.prod_univ_two]
    exact ⟨⟨fun i ↦ by fin_cases i <;> simp [hq.1.1.1, hq.1.1.2],
      fun i ↦ by fin_cases i <;> simp [hq.1.2.1, hq.1.2.2]⟩, hq.2⟩

/-- Monotonicity of `Finset.mulHigherEnergy` under subset inclusion. -/
@[to_additive
/-- Monotonicity of `Finset.addHigherEnergy` under subset inclusion. -/]
theorem mulHigherEnergy_mono {s k : ℕ} {A B : Finset α} (hAB : A ⊆ B) :
    mulHigherEnergy s k A ≤ mulHigherEnergy s k B := by
  rw [mulHigherEnergy_def, mulHigherEnergy_def]
  have himg : (Fintype.piFinset fun _ : Fin s ↦ A).image (fun a ↦ ∏ i, a i) ⊆
      (Fintype.piFinset fun _ : Fin s ↦ B).image (fun a ↦ ∏ i, a i) :=
    image_subset_image fun a ha ↦
      Fintype.mem_piFinset.mpr fun i ↦ hAB (Fintype.mem_piFinset.mp ha i)
  exact (sum_le_sum fun n _ ↦ Nat.pow_le_pow_left (mulRepCount_mono hAB n) k).trans
    (sum_le_sum_of_subset himg)

/-- Cauchy–Schwarz lower bound on `mulHigherEnergy s 2 A`: `#A ^ (2 * s)` is at most the
product of the cardinality of the `s`-fold product set and `mulHigherEnergy s 2 A`. -/
@[to_additive card_pow_le_card_image_add_addHigherEnergy
/-- Cauchy–Schwarz lower bound on `addHigherEnergy s 2 A`: `#A ^ (2 * s)` is at most the
product of the cardinality of the `s`-fold sumset and `addHigherEnergy s 2 A`. -/]
theorem card_pow_le_card_image_mul_mulHigherEnergy (s : ℕ) (A : Finset α) :
    #A ^ (2 * s) ≤
      #((Fintype.piFinset fun _ : Fin s ↦ A).image fun a ↦ ∏ i, a i) *
        mulHigherEnergy s 2 A := by
  have hcs := sum_mul_sq_le_sq_mul_sq
    ((Fintype.piFinset fun _ : Fin s ↦ A).image fun a ↦ ∏ i, a i) 1 (mulRepCount s A)
  simp only [Pi.one_apply, one_mul, one_pow, sum_const, smul_eq_mul, mul_one,
    sum_mulRepCount] at hcs
  rw [mulHigherEnergy_def, mul_comm 2 s, pow_mul]
  exact hcs

end HigherEnergyCommMonoid

section HigherEnergyCancel

variable {α : Type*} [CancelCommMonoid α] [DecidableEq α]

/-- Trivial upper bound on higher multiplicative energy in a cancellative commutative monoid:
for `1 ≤ s` and `1 ≤ k`, `mulHigherEnergy s k A ≤ #A ^ (s * k - k + 1)`. -/
@[to_additive addHigherEnergy_le_card_pow
/-- Trivial upper bound on higher additive energy in a cancellative additive commutative monoid:
for `1 ≤ s` and `1 ≤ k`, `addHigherEnergy s k A ≤ #A ^ (s * k - k + 1)`. -/]
theorem mulHigherEnergy_le_card_pow {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (A : Finset α) :
    mulHigherEnergy s k A ≤ #A ^ (s * k - k + 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk) with ⟨k', rfl⟩
  rw [mulHigherEnergy_def]
  have h1 : (s - 1) * k' + k' = s * k' := by
    calc (s - 1) * k' + k' = (s - 1 + 1) * k' := by ring
    _ = s * k' := by rw [Nat.sub_add_cancel hs]
  have hexp : s * k'.succ - k'.succ + 1 = (s - 1) * k' + s := by
    rw [Nat.succ_eq_add_one, Nat.mul_add_one, ← h1]
    omega
  calc
    ∑ n ∈ (Fintype.piFinset fun _ : Fin s ↦ A).image (fun a ↦ ∏ i, a i),
        (mulRepCount s A n) ^ k'.succ
      = ∑ n ∈ (Fintype.piFinset fun _ : Fin s ↦ A).image (fun a ↦ ∏ i, a i),
          (mulRepCount s A n) ^ k' * mulRepCount s A n :=
          sum_congr rfl fun n _ ↦ pow_succ _ _
    _ ≤ ∑ n ∈ (Fintype.piFinset fun _ : Fin s ↦ A).image (fun a ↦ ∏ i, a i),
          (#A ^ (s - 1)) ^ k' * mulRepCount s A n :=
          sum_le_sum fun n _ ↦ Nat.mul_le_mul_right _
            (Nat.pow_le_pow_left (mulRepCount_le_card_pow hs A n) k')
    _ = (#A ^ (s - 1)) ^ k' * #A ^ s := by rw [← mul_sum, sum_mulRepCount]
    _ = #A ^ (s * k'.succ - k'.succ + 1) := by rw [← pow_mul, ← pow_add, hexp]

end HigherEnergyCancel

section HigherEnergyGroup

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- Dilation/translation invariance of `Finset.mulHigherEnergy` in a commutative group. -/
@[to_additive (attr := simp)
/-- Translation invariance of `Finset.addHigherEnergy` in an additive commutative group. -/]
theorem mulHigherEnergy_smul (s k : ℕ) (x : G) (A : Finset G) :
    mulHigherEnergy s k (x • A) = mulHigherEnergy s k A := by
  rw [mulHigherEnergy_def, mulHigherEnergy_def]
  refine sum_nbij' (fun n ↦ x⁻¹ ^ s * n) (fun m ↦ x ^ s * m) ?_ ?_
    (fun _ _ ↦ by rw [← mul_assoc, ← mul_pow, mul_inv_cancel, one_pow, one_mul])
    (fun _ _ ↦ by rw [← mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, one_mul]) ?_
  · intro n hn
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hn
    refine mem_image.mpr ⟨fun i ↦ x⁻¹ * a i, Fintype.mem_piFinset.mpr fun i ↦ ?_,
      by simp [prod_mul_distrib, inv_pow]⟩
    obtain ⟨y, hy, hyx⟩ := mem_smul_finset.mp (Fintype.mem_piFinset.mp ha i)
    simpa [smul_eq_mul, ← hyx] using hy
  · intro m hm
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨fun i ↦ x * b i,
      Fintype.mem_piFinset.mpr fun i ↦ mem_smul_finset.mpr ⟨b i, Fintype.mem_piFinset.mp hb i, rfl⟩,
      by simp [prod_mul_distrib]⟩
  · intro m _
    congr 1
    rw [← mulRepCount_smul s x A (x⁻¹ ^ s * m), ← mul_assoc, ← mul_pow, mul_inv_cancel,
      one_pow, one_mul]

/-- Inversion invariance of `Finset.mulHigherEnergy` in a commutative group. -/
@[to_additive (attr := simp)
/-- Negation invariance of `Finset.addHigherEnergy` in an additive commutative group. -/]
theorem mulHigherEnergy_inv (s k : ℕ) (A : Finset G) :
    mulHigherEnergy s k A⁻¹ = mulHigherEnergy s k A := by
  rw [mulHigherEnergy_def, mulHigherEnergy_def]
  refine sum_nbij' Inv.inv Inv.inv ?_ ?_ (fun _ _ ↦ inv_inv _) (fun _ _ ↦ inv_inv _) ?_
  · intro n hn
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hn
    exact mem_image.mpr ⟨fun i ↦ (a i)⁻¹,
      Fintype.mem_piFinset.mpr fun i ↦ mem_inv'.mp (Fintype.mem_piFinset.mp ha i),
      by simp [prod_inv_distrib]⟩
  · intro m hm
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨fun i ↦ (b i)⁻¹,
      Fintype.mem_piFinset.mpr fun i ↦ mem_inv'.mpr (by simpa using Fintype.mem_piFinset.mp hb i),
      by simp [prod_inv_distrib]⟩
  · intro m _
    congr 1
    simpa using mulRepCount_inv s A m⁻¹

end HigherEnergyGroup

section LogBridge

/-- On positive real numbers `A ⊆ (0, ∞)`, higher multiplicative energy equals higher additive
energy of `A.image Real.log`. -/
theorem mulHigherEnergy_eq_addHigherEnergy_log (s k : ℕ) {A : Finset ℝ}
    (hA : ∀ x ∈ A, (0 : ℝ) < x) :
    mulHigherEnergy s k A = addHigherEnergy s k (A.image Real.log) := by
  rw [mulHigherEnergy_def, addHigherEnergy_def]
  have hrep : ∀ n ∈ (Fintype.piFinset fun _ : Fin s ↦ A).image (fun a ↦ ∏ i, a i),
      (mulRepCount s A n) ^ k = (addRepCount s (A.image Real.log) (Real.log n)) ^ k := by
    intro n hn
    congr 1
    obtain ⟨a₀, ha₀, rfl⟩ := mem_image.mp hn
    have hnpos : 0 < ∏ i : Fin s, a₀ i :=
      prod_pos fun i _ ↦ hA _ (Fintype.mem_piFinset.mp ha₀ i)
    rw [mulRepCount_def, addRepCount_def]
    refine card_nbij' (fun a i ↦ Real.log (a i)) (fun b i ↦ Real.exp (b i)) ?_ ?_ ?_
      (fun _ _ ↦ by ext i; exact Real.log_exp _)
    · intro a ha
      rw [mem_coe, mem_filter, Fintype.mem_piFinset] at ha ⊢
      exact ⟨fun i ↦ mem_image_of_mem _ (ha.1 i),
        by rw [← Real.log_prod fun i _ ↦ (hA _ (ha.1 i)).ne', ha.2]⟩
    · intro b hb
      rw [mem_coe, mem_filter, Fintype.mem_piFinset] at hb ⊢
      refine ⟨fun i ↦ ?_, by rw [← Real.exp_sum, hb.2, Real.exp_log hnpos]⟩
      obtain ⟨x, hx, hlog⟩ := mem_image.mp (hb.1 i)
      dsimp only; rwa [← hlog, Real.exp_log (hA x hx)]
    · intro a ha
      rw [mem_coe, mem_filter, Fintype.mem_piFinset] at ha
      ext i; exact Real.exp_log (hA _ (ha.1 i))
  refine sum_nbij' Real.log Real.exp ?_ ?_ ?_ (fun _ _ ↦ Real.log_exp _) hrep
  · intro n hn
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hn
    exact mem_image.mpr ⟨fun i ↦ Real.log (a i),
      Fintype.mem_piFinset.mpr fun i ↦ mem_image_of_mem _ (Fintype.mem_piFinset.mp ha i),
      (Real.log_prod fun i _ ↦ (hA _ (Fintype.mem_piFinset.mp ha i)).ne').symm⟩
  · intro m hm
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hm
    have hpre : ∀ i : Fin s, ∃ x ∈ A, Real.log x = b i :=
      fun i ↦ mem_image.mp (Fintype.mem_piFinset.mp hb i)
    choose a haA ha_log using hpre
    refine mem_image.mpr ⟨a, Fintype.mem_piFinset.mpr haA, ?_⟩
    rw [Real.exp_sum]
    exact prod_congr rfl fun i _ ↦ by rw [← ha_log i, Real.exp_log (hA _ (haA i))]
  · intro n hn
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hn
    exact Real.exp_log (prod_pos fun i _ ↦ hA _ (Fintype.mem_piFinset.mp ha i))

end LogBridge

/-! ### Energy Monotonicity, Multilinear Hölder Inequality, and Even Representation Bounds -/

section FinSplitHelper

private def finSplitEquiv {β : Type*} {l s : ℕ} (hls : l ≤ s) :
    (Fin s → β) ≃ (Fin l → β) × (Fin (s - l) → β) where
  toFun f :=
    (fun j ↦ f (Fin.cast (Nat.add_sub_of_le hls) (j.castAdd (s - l))),
     fun k ↦ f (Fin.cast (Nat.add_sub_of_le hls) (Fin.natAdd l k)))
  invFun ux i := Fin.addCases ux.1 ux.2 (Fin.cast (Nat.add_sub_of_le hls).symm i)
  left_inv f := by
    ext i
    set j : Fin (l + (s - l)) := Fin.cast (Nat.add_sub_of_le hls).symm i
    have hij : i = Fin.cast (Nat.add_sub_of_le hls) j := rfl
    rw [hij]
    exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) j
  right_inv ux := by ext j <;> simp

private lemma mem_piFinset_finSplitEquiv {β : Type*} {l s : ℕ} (hls : l ≤ s)
    (A : Finset β) (f : Fin s → β) :
    f ∈ Fintype.piFinset (fun _ : Fin s ↦ A) ↔
      (finSplitEquiv hls f).1 ∈ Fintype.piFinset (fun _ : Fin l ↦ A) ∧
      (finSplitEquiv hls f).2 ∈ Fintype.piFinset (fun _ : Fin (s - l) ↦ A) := by
  simp only [Fintype.mem_piFinset, finSplitEquiv, Equiv.coe_fn_mk]
  refine ⟨fun h ↦ ⟨fun j ↦ h _, fun k ↦ h _⟩, fun ⟨h1, h2⟩ i ↦ ?_⟩
  set j : Fin (l + (s - l)) := Fin.cast (Nat.add_sub_of_le hls).symm i
  have hij : i = Fin.cast (Nat.add_sub_of_le hls) j := rfl
  rw [hij]
  exact Fin.addCases h1 h2 j

@[to_additive]
private lemma prod_finSplitEquiv {α : Type*} [CommMonoid α] {l s : ℕ} (hls : l ≤ s)
    (f : Fin s → α) :
    ∏ i : Fin s, f i =
      (∏ j : Fin l, (finSplitEquiv hls f).1 j) *
        (∏ k : Fin (s - l), (finSplitEquiv hls f).2 k) := by
  have h1 : ∏ i : Fin s, f i =
      ∏ i : Fin (l + (s - l)), f (Fin.cast (Nat.add_sub_of_le hls) i) :=
    Fintype.prod_equiv (Fin.castOrderIso (Nat.add_sub_of_le hls)).symm.toEquiv f
      (fun i ↦ f (Fin.cast (Nat.add_sub_of_le hls) i)) fun _ ↦ rfl
  rw [h1, Fin.prod_univ_add]
  rfl

end FinSplitHelper

section EnergyMonotonicity

variable {α : Type*} [CancelCommMonoid α] [DecidableEq α]

/-- **Energy monotonicity across tuple lengths**: in any cancellative commutative monoid, for
`l ≤ s`, `mulHigherEnergy s 2 A ≤ #A ^ (2 * (s - l)) * mulHigherEnergy l 2 A`. -/
@[to_additive addHigherEnergy_le_card_pow_mul_addHigherEnergy
/-- **Energy monotonicity across tuple lengths**: in any cancellative additive commutative monoid,
for `l ≤ s`, `addHigherEnergy s 2 A ≤ #A ^ (2 * (s - l)) * addHigherEnergy l 2 A`. -/]
theorem mulHigherEnergy_le_card_pow_mul_mulHigherEnergy {s l : ℕ} (hls : l ≤ s) (A : Finset α) :
    mulHigherEnergy s 2 A ≤ #A ^ (2 * (s - l)) * mulHigherEnergy l 2 A := by
  let P_s := Fintype.piFinset fun _ : Fin s ↦ A
  let P_l := Fintype.piFinset fun _ : Fin l ↦ A
  let P_d := Fintype.piFinset fun _ : Fin (s - l) ↦ A
  let img_l := P_l.image fun u ↦ ∏ j, u j
  have h_pair_bound : ∀ p q : α,
      #((P_l ×ˢ P_l).filter fun uv ↦ (∏ j, uv.1 j) * p = (∏ j, uv.2 j) * q) ≤
        mulHigherEnergy l 2 A := by
    intro p q
    let S_pq := (P_l ×ˢ P_l).filter fun uv ↦ (∏ j, uv.1 j) * p = (∏ j, uv.2 j) * q
    let Z := S_pq.image fun uv ↦ (∏ j, uv.1 j) * p
    have hS_sum : #S_pq = ∑ z ∈ Z,
        #{u ∈ P_l | (∏ j, u j) * p = z} * #{v ∈ P_l | (∏ j, v j) * q = z} := by
      have hfib : ∀ z ∈ Z, #{uv ∈ S_pq | (∏ j, uv.1 j) * p = z} =
          #{u ∈ P_l | (∏ j, u j) * p = z} * #{v ∈ P_l | (∏ j, v j) * q = z} := by
        intro z _
        rw [← card_product]
        refine card_nbij' (fun uv ↦ uv) (fun uv ↦ uv) ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        · intro uv huv
          simp only [S_pq, mem_coe, mem_filter, mem_product] at huv ⊢
          exact ⟨⟨huv.1.1.1, huv.2⟩, ⟨huv.1.1.2, huv.1.2.symm.trans huv.2⟩⟩
        · intro uv huv
          simp only [S_pq, mem_coe, mem_product, mem_filter] at huv ⊢
          exact ⟨⟨⟨huv.1.1, huv.2.1⟩, huv.1.2.trans huv.2.2.symm⟩, huv.1.2⟩
      rw [← sum_congr rfl hfib, sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
      exact fun uv huv ↦ mem_image_of_mem _ huv
    have hcs := sum_mul_sq_le_sq_mul_sq Z
      (fun z ↦ #{u ∈ P_l | (∏ j, u j) * p = z})
      (fun z ↦ #{v ∈ P_l | (∏ j, v j) * q = z})
    rw [← hS_sum] at hcs
    have hshift : ∀ r : α, ∀ Z' : Finset α,
        (∀ z ∈ Z', z ∈ img_l.image (· * r)) →
        ∑ z ∈ Z', #{u ∈ P_l | (∏ j, u j) * r = z} ^ 2 ≤ mulHigherEnergy l 2 A := by
      intro r Z' hZ'
      calc
        ∑ z ∈ Z', #{u ∈ P_l | (∏ j, u j) * r = z} ^ 2
          ≤ ∑ z ∈ img_l.image (· * r), #{u ∈ P_l | (∏ j, u j) * r = z} ^ 2 :=
            sum_le_sum_of_subset hZ'
        _ = ∑ n ∈ img_l, #{u ∈ P_l | (∏ j, u j) * r = n * r} ^ 2 :=
            sum_image fun _ _ _ _ hn ↦ mul_right_cancel hn
        _ = ∑ n ∈ img_l, (mulRepCount l A n) ^ 2 := by
            refine sum_congr rfl fun n _ ↦ ?_
            have hset : {u ∈ P_l | (∏ j, u j) * r = n * r} = {u ∈ P_l | ∏ j, u j = n} := by
              ext u; simp only [mem_filter]
              exact and_congr_right fun _ ↦ mul_right_cancel_iff (G := α)
            rw [hset, mulRepCount_def]
        _ = mulHigherEnergy l 2 A := (mulHigherEnergy_def l 2 A).symm
    have hleft : ∑ z ∈ Z, #{u ∈ P_l | (∏ j, u j) * p = z} ^ 2 ≤ mulHigherEnergy l 2 A := by
      refine hshift p Z fun z hz ↦ ?_
      obtain ⟨uv, huv, rfl⟩ := mem_image.mp hz
      exact mem_image_of_mem _ (mem_image_of_mem _ (mem_product.mp (mem_filter.mp huv).1).1)
    have hright : ∑ z ∈ Z, #{v ∈ P_l | (∏ j, v j) * q = z} ^ 2 ≤ mulHigherEnergy l 2 A := by
      refine hshift q Z fun z hz ↦ ?_
      obtain ⟨uv, huv, rfl⟩ := mem_image.mp hz
      have huvS := mem_filter.mp huv
      rw [huvS.2]
      exact mem_image_of_mem _ (mem_image_of_mem _ (mem_product.mp huvS.1).2)
    have hsq : #S_pq ^ 2 ≤ mulHigherEnergy l 2 A ^ 2 := by
      rw [sq (mulHigherEnergy l 2 A)]
      exact hcs.trans (Nat.mul_le_mul hleft hright)
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
  rw [mulHigherEnergy_two_eq_card_filter]
  let Q := (P_s ×ˢ P_s).filter fun ab ↦ ∏ i, ab.1 i = ∏ i, ab.2 i
  let proj : (Fin s → α) × (Fin s → α) → (Fin (s - l) → α) × (Fin (s - l) → α) :=
    fun ab ↦ ((finSplitEquiv hls ab.1).2, (finSplitEquiv hls ab.2).2)
  have hQ_sum : #Q = ∑ xy ∈ P_d ×ˢ P_d, #{ab ∈ Q | proj ab = xy} := by
    rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
    intro ab hab
    have habP := mem_product.mp (mem_filter.mp hab).1
    exact mem_product.mpr ⟨(mem_piFinset_finSplitEquiv hls A ab.1).mp habP.1 |>.2,
      (mem_piFinset_finSplitEquiv hls A ab.2).mp habP.2 |>.2⟩
  have hQ_fib : ∀ xy ∈ P_d ×ˢ P_d, #{ab ∈ Q | proj ab = xy} ≤ mulHigherEnergy l 2 A := by
    intro xy hxy
    have hxyP := mem_product.mp hxy
    refine le_trans ?_ (h_pair_bound (∏ k, xy.1 k) (∏ k, xy.2 k))
    refine le_of_eq (card_nbij' (fun ab ↦ ((finSplitEquiv hls ab.1).1, (finSplitEquiv hls ab.2).1))
      (fun uv ↦ ((finSplitEquiv hls).symm (uv.1, xy.1), (finSplitEquiv hls).symm (uv.2, xy.2)))
      ?_ ?_ ?_ fun _ _ ↦ by simp)
    · intro ab hab
      rw [mem_coe, mem_filter] at hab
      have habQ := mem_filter.mp hab.1
      have habP := mem_product.mp habQ.1
      have hprod := habQ.2
      have hpx : (finSplitEquiv hls ab.1).2 = xy.1 := congrArg Prod.fst hab.2
      have hpy : (finSplitEquiv hls ab.2).2 = xy.2 := congrArg Prod.snd hab.2
      rw [prod_finSplitEquiv hls ab.1, prod_finSplitEquiv hls ab.2, hpx, hpy] at hprod
      rw [mem_coe, mem_filter, mem_product]
      exact ⟨⟨((mem_piFinset_finSplitEquiv hls A ab.1).mp habP.1).1,
        ((mem_piFinset_finSplitEquiv hls A ab.2).mp habP.2).1⟩, hprod⟩
    · intro uv huv
      rw [mem_coe, mem_filter, mem_product] at huv
      rw [mem_coe, mem_filter, mem_filter, mem_product]
      refine ⟨⟨⟨(mem_piFinset_finSplitEquiv hls A _).mpr (by simp [P_l, P_d, huv.1.1, hxyP.1]),
        (mem_piFinset_finSplitEquiv hls A _).mpr (by simp [P_l, P_d, huv.1.2, hxyP.2])⟩, ?_⟩, ?_⟩
      · rw [prod_finSplitEquiv hls, prod_finSplitEquiv hls]; simp [huv.2]
      · simp [proj]
    · intro ab hab
      have hproj := (mem_filter.mp (mem_coe.mp hab)).2
      exact Prod.ext
        (by rw [← congrArg Prod.fst hproj]; exact (finSplitEquiv hls).left_inv ab.1)
        (by rw [← congrArg Prod.snd hproj]; exact (finSplitEquiv hls).left_inv ab.2)
  calc
    #Q = ∑ xy ∈ P_d ×ˢ P_d, #{ab ∈ Q | proj ab = xy} := hQ_sum
    _ ≤ ∑ _xy ∈ P_d ×ˢ P_d, mulHigherEnergy l 2 A := sum_le_sum hQ_fib
    _ = #(P_d ×ˢ P_d) * mulHigherEnergy l 2 A := by rw [sum_const, smul_eq_mul]
    _ = #A ^ (2 * (s - l)) * mulHigherEnergy l 2 A := by
        rw [card_product, Fintype.card_piFinset_const, ← pow_add, ← two_mul]

/-- **Even-order representation bound**: in any cancellative commutative monoid,
`mulRepCount (2 * t) A n ≤ mulHigherEnergy t 2 A`. -/
@[to_additive addRepCount_two_mul_le_addHigherEnergy
/-- **Even-order representation bound**: in any cancellative additive commutative monoid,
`addRepCount (2 * t) A n ≤ addHigherEnergy t 2 A`. -/]
theorem mulRepCount_two_mul_le_mulHigherEnergy (t : ℕ) (A : Finset α) (n : α) :
    mulRepCount (2 * t) A n ≤ mulHigherEnergy t 2 A := by
  have hts : t ≤ 2 * t := Nat.le_mul_of_pos_left t (by decide)
  have hsub : 2 * t - t = t := by omega
  let P_t := Fintype.piFinset fun _ : Fin t ↦ A
  let img_t := P_t.image fun u ↦ ∏ j, u j
  let S_n := (P_t ×ˢ P_t).filter fun uv ↦ (∏ j, uv.1 j) * (∏ j, uv.2 j) = n
  have hcard : mulRepCount (2 * t) A n = #S_n := by
    rw [mulRepCount_def]
    refine card_nbij' (fun a ↦ ((finSplitEquiv hts a).1,
        fun k ↦ (finSplitEquiv hts a).2 (Fin.cast hsub.symm k)))
      (fun uv ↦ (finSplitEquiv hts).symm (uv.1, fun k ↦ uv.2 (Fin.cast hsub k)))
      ?_ ?_ ?_ fun _ _ ↦ by ext j <;> simp
    · intro a ha
      rw [mem_coe, mem_filter] at ha
      have ha12 := (mem_piFinset_finSplitEquiv hts A a).mp ha.1
      rw [mem_coe, mem_filter, mem_product]
      refine ⟨⟨ha12.1, Fintype.mem_piFinset.mpr fun k ↦ Fintype.mem_piFinset.mp ha12.2 _⟩, ?_⟩
      have hprod := ha.2; rw [prod_finSplitEquiv hts a] at hprod
      have h2 : ∏ k : Fin t, (finSplitEquiv hts a).2 (Fin.cast hsub.symm k) =
          ∏ k : Fin (2 * t - t), (finSplitEquiv hts a).2 k :=
        (Fintype.prod_equiv (Fin.castOrderIso hsub).toEquiv _ _ fun _ ↦ by simp).symm
      rwa [h2]
    · intro uv huv
      rw [mem_coe, mem_filter, mem_product] at huv
      rw [mem_coe, mem_filter]
      refine ⟨(mem_piFinset_finSplitEquiv hts A _).mpr ?_, ?_⟩
      · simp only [Equiv.apply_symm_apply]
        exact ⟨huv.1.1, Fintype.mem_piFinset.mpr fun k ↦ Fintype.mem_piFinset.mp huv.1.2 _⟩
      · rw [prod_finSplitEquiv hts]; simp only [Equiv.apply_symm_apply]
        have h2 : ∏ k : Fin (2 * t - t), uv.2 (Fin.cast hsub k) = ∏ j : Fin t, uv.2 j :=
          Fintype.prod_equiv (Fin.castOrderIso hsub).toEquiv _ _ fun _ ↦ by simp
        rw [h2, huv.2]
    · intro a _
      dsimp only
      have hfun : (fun k ↦ (finSplitEquiv hts a).2 (Fin.cast hsub.symm (Fin.cast hsub k))) =
          (finSplitEquiv hts a).2 := funext fun k ↦ by simp
      rw [hfun, Prod.mk.eta]
      exact (finSplitEquiv hts).left_inv a
  have hfib : ∀ x ∈ img_t, #{uv ∈ S_n | ∏ j, uv.1 j = x} =
      mulRepCount t A x * #{v ∈ P_t | x * ∏ j, v j = n} := by
    intro x _
    rw [mulRepCount_def, ← card_product]
    refine card_nbij' (fun uv ↦ uv) (fun uv ↦ uv) ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · intro uv huv
      simp only [S_n, mem_coe, mem_filter, mem_product] at huv ⊢
      exact ⟨⟨huv.1.1.1, huv.2⟩, ⟨huv.1.1.2, huv.2 ▸ huv.1.2⟩⟩
    · intro uv huv
      simp only [S_n, mem_coe, mem_product, mem_filter] at huv ⊢
      exact ⟨⟨⟨huv.1.1, huv.2.1⟩, huv.1.2.symm ▸ huv.2.2⟩, huv.1.2⟩
  have hsum : mulRepCount (2 * t) A n =
      ∑ x ∈ img_t, mulRepCount t A x * #{v ∈ P_t | x * ∏ j, v j = n} := by
    calc mulRepCount (2 * t) A n = #S_n := hcard
      _ = ∑ x ∈ img_t, #{uv ∈ S_n | ∏ j, uv.1 j = x} := by
          rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
          exact fun uv huv ↦ mem_image_of_mem _ (mem_product.mp (mem_filter.mp huv).1).1
      _ = ∑ x ∈ img_t, mulRepCount t A x * #{v ∈ P_t | x * ∏ j, v j = n} := sum_congr rfl hfib
  have hcs := sum_mul_sq_le_sq_mul_sq img_t (mulRepCount t A)
    (fun x ↦ #{v ∈ P_t | x * ∏ j, v j = n})
  rw [← hsum, (mulHigherEnergy_def t 2 A).symm] at hcs
  let img_act := img_t.filter fun x ↦ ∃ v ∈ P_t, x * ∏ j, v j = n
  have hright : ∑ x ∈ img_t, #{v ∈ P_t | x * ∏ j, v j = n} ^ 2 ≤ mulHigherEnergy t 2 A := by
    have hsub_sum : ∑ x ∈ img_t, #{v ∈ P_t | x * ∏ j, v j = n} ^ 2 =
        ∑ x ∈ img_act, #{v ∈ P_t | x * ∏ j, v j = n} ^ 2 := by
      refine (sum_subset (filter_subset _ _) fun x hx hnx ↦ ?_).symm
      simp only [mem_filter, hx, true_and, not_exists, not_and] at hnx
      simp [filter_eq_empty_iff.mpr fun v hv hmul ↦ hnx v hv hmul]
    rw [hsub_sum]
    let pairSet := img_t.filter fun y ↦ ∃ x ∈ img_act, x * y = n
    have hmap : ∑ x ∈ img_act, #{v ∈ P_t | x * ∏ j, v j = n} ^ 2 ≤
        ∑ y ∈ pairSet, (mulRepCount t A y) ^ 2 := by
      refine le_of_eq (sum_bij (fun x hx ↦ ∏ j, (mem_filter.mp hx).2.choose j)
        (fun x hx ↦ mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hx).2.choose_spec.1,
          ⟨x, hx, (mem_filter.mp hx).2.choose_spec.2⟩⟩)
        (fun x₁ hx₁ x₂ hx₂ heq ↦ by
          have h1 := (mem_filter.mp hx₁).2.choose_spec.2
          rw [heq] at h1
          exact mul_right_cancel (h1.trans (mem_filter.mp hx₂).2.choose_spec.2.symm))
        (fun y hy ↦ by
          obtain ⟨x, hx, hxy⟩ := (mem_filter.mp hy).2
          exact ⟨x, hx, mul_left_cancel ((mem_filter.mp hx).2.choose_spec.2.trans hxy.symm)⟩)
        (fun x hx ↦ by
          have hspec := (mem_filter.mp hx).2.choose_spec.2
          have hset : {v ∈ P_t | x * ∏ j, v j = n} =
              {v ∈ P_t | ∏ j, v j = ∏ j, (mem_filter.mp hx).2.choose j} := by
            ext v; simp only [mem_filter]
            exact and_congr_right fun _ ↦
              ⟨fun hv ↦ mul_left_cancel (hv.trans hspec.symm), fun hv ↦ hv ▸ hspec⟩
          rw [hset, mulRepCount_def]))
    exact hmap.trans (sum_le_sum_of_subset (filter_subset _ _))
  have hsq : mulRepCount (2 * t) A n ^ 2 ≤ mulHigherEnergy t 2 A ^ 2 := by
    rw [sq (mulHigherEnergy t 2 A)]; exact hcs.trans (Nat.mul_le_mul_left _ hright)
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq

/-- Even-order representation bound written using `Even s`. -/
@[to_additive
/-- Even-order representation bound written using `Even s`. -/]
theorem mulRepCount_le_mulHigherEnergy_of_even {s : ℕ} (hs : Even s) (A : Finset α) (n : α) :
    mulRepCount s A n ≤ mulHigherEnergy (s / 2) 2 A := by
  obtain ⟨t, rfl⟩ := hs
  rw [← two_mul, Nat.mul_div_right t (by decide)]
  exact mulRepCount_two_mul_le_mulHigherEnergy t A n

end EnergyMonotonicity

section MultilinearHolder

private lemma addChar_map_sum {G : Type*} [AddCommGroup G] {ι : Type*} (ψ : AddChar G ℂ)
    (s : Finset ι) (f : ι → G) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, ψ.map_add_eq_mul, ih]

private lemma sum_prod_le_prod_sum_rpow {ι Ω : Type*} (S : Finset Ω) (I : Finset ι)
    (hI : I.Nonempty) (f : ι → Ω → ℝ) (hf : ∀ i ∈ I, ∀ x ∈ S, 0 ≤ f i x) :
    ∑ x ∈ S, ∏ i ∈ I, f i x ≤
      ∏ i ∈ I, (∑ x ∈ S, (f i x) ^ (#I : ℝ)) ^ (1 / (#I : ℝ)) := by
  have hm_pos : (0 : ℝ) < (#I : ℝ) := Nat.cast_pos.mpr hI.card_pos
  have hm_ne : (#I : ℝ) ≠ 0 := hm_pos.ne'
  by_cases hzero : ∃ i₀ ∈ I, ∑ x ∈ S, (f i₀ x) ^ (#I : ℝ) = 0
  · obtain ⟨i₀, hi₀, hsum0⟩ := hzero
    have hf0 : ∀ x ∈ S, f i₀ x = 0 := fun x hx ↦
      (Real.rpow_eq_zero (hf i₀ hi₀ x hx) hm_ne).mp
        ((sum_eq_zero_iff_of_nonneg fun y hy ↦ Real.rpow_nonneg (hf i₀ hi₀ y hy) _).mp hsum0 x hx)
    rw [sum_eq_zero fun x hx ↦ prod_eq_zero hi₀ (hf0 x hx)]
    exact prod_nonneg fun i hi ↦ Real.rpow_nonneg
      (sum_nonneg fun x hx ↦ Real.rpow_nonneg (hf i hi x hx) _) _
  · push Not at hzero
    have hN_pos : ∀ i ∈ I, 0 < ∑ x ∈ S, (f i x) ^ (#I : ℝ) := fun i hi ↦
      lt_of_le_of_ne (sum_nonneg fun x hx ↦ Real.rpow_nonneg (hf i hi x hx) _) (hzero i hi).symm
    let N : ι → ℝ := fun i ↦ ∑ x ∈ S, (f i x) ^ (#I : ℝ)
    let M : ι → ℝ := fun i ↦ (N i) ^ (1 / (#I : ℝ))
    have hMprod_pos : 0 < ∏ i ∈ I, M i := prod_pos fun i hi ↦ Real.rpow_pos_of_pos (hN_pos i hi) _
    have hpt : ∀ x ∈ S, ∏ i ∈ I, (f i x / M i) ≤
        ∑ i ∈ I, (1 / (#I : ℝ)) * ((f i x) ^ (#I : ℝ) / N i) := by
      intro x hx
      have hgm := Real.geom_mean_le_arith_mean_weighted I (fun _ ↦ 1 / (#I : ℝ))
        (fun i ↦ (f i x) ^ (#I : ℝ) / N i) (fun _ _ ↦ by positivity)
        (by rw [sum_const, nsmul_eq_mul, mul_one_div_cancel hm_ne])
        (fun i hi ↦ div_nonneg (Real.rpow_nonneg (hf i hi x hx) _) (hN_pos i hi).le)
      refine le_trans (le_of_eq (prod_congr rfl fun i hi ↦ ?_)) hgm
      rw [Real.div_rpow (Real.rpow_nonneg (hf i hi x hx) _) (hN_pos i hi).le,
        ← Real.rpow_mul (hf i hi x hx), mul_one_div_cancel hm_ne, Real.rpow_one]
    have hsum_le : ∑ x ∈ S, ∏ i ∈ I, (f i x / M i) ≤ 1 := by
      calc ∑ x ∈ S, ∏ i ∈ I, (f i x / M i)
          ≤ ∑ x ∈ S, ∑ i ∈ I, (1 / (#I : ℝ)) * ((f i x) ^ (#I : ℝ) / N i) := sum_le_sum hpt
        _ = ∑ i ∈ I, (1 / (#I : ℝ)) * ((∑ x ∈ S, (f i x) ^ (#I : ℝ)) / N i) := by
            rw [sum_comm]; exact sum_congr rfl fun i _ ↦ by rw [← mul_sum, ← sum_div]
        _ = ∑ i ∈ I, (1 / (#I : ℝ)) * 1 :=
            sum_congr rfl fun i hi ↦ by rw [div_self (hN_pos i hi).ne']
        _ = 1 := by simp only [mul_one, sum_const, nsmul_eq_mul, mul_one_div_cancel hm_ne]
    simp_rw [prod_div_distrib, ← sum_div] at hsum_le
    exact (div_le_one hMprod_pos).mp hsum_le

private lemma exists_zmod_sum_equiv {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    (S : Finset G) (s : ℕ) :
    ∃ (d P : ℕ) (_ : NeZero P) (zMod : G → Fin d → ZMod P),
      ∀ u v : Fin s → G, (∀ i, u i ∈ S) → (∀ i, v i ∈ S) →
        (∑ i, u i = ∑ i, v i ↔ ∑ i, zMod (u i) = ∑ i, zMod (v i)) := by
  classical
  let φ : G →+ DivisibleHull G := DivisibleHull.coeAddMonoidHom G
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by
    obtain ⟨u, hu⟩ := DivisibleHull.mk_eq_mk.mp hab
    simp only [PNat.val_ofNat, one_smul] at hu
    exact IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute u.ne_zero (AddCommute.all a b) hu
  let W : Submodule ℚ (DivisibleHull G) :=
    Submodule.span ℚ ((S.image φ : Finset (DivisibleHull G)) : Set (DivisibleHull G))
  have hW_fin : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ (Finset.finite_toSet _)
  let d : ℕ := Module.finrank ℚ W
  let b : Module.Basis (Fin d) ℚ W := @Module.finBasis ℚ W _ _ _ inferInstance inferInstance hW_fin
  have hmem_W : ∀ x ∈ S, φ x ∈ W := fun x hx ↦
    Submodule.subset_span (mem_coe.mpr (mem_image_of_mem _ hx))
  let D : ℕ := ∏ p ∈ S.attach ×ˢ (univ : Finset (Fin d)),
    (b.repr ⟨φ p.1.val, hmem_W p.1.val p.1.property⟩ p.2).den
  have hD_pos : 0 < D := prod_pos fun _ _ ↦ Rat.pos _
  let zInt : G → Fin d → ℤ := fun x j ↦
    if hx : x ∈ S then
      let q := b.repr ⟨φ x, hmem_W x hx⟩ j
      ((D / q.den : ℕ) : ℤ) * q.num
    else 0
  have hzInt_eq : ∀ (x) (hx : x ∈ S), ∀ j : Fin d,
      ((zInt x j : ℤ) : ℚ) = (D : ℚ) * b.repr ⟨φ x, hmem_W x hx⟩ j := by
    intro x hx j
    have hz_def : zInt x j =
        ((D / (b.repr ⟨φ x, hmem_W x hx⟩ j).den : ℕ) : ℤ) *
          (b.repr ⟨φ x, hmem_W x hx⟩ j).num := by dsimp only [zInt]; split_ifs; rfl
    rw [hz_def]
    set q : ℚ := b.repr ⟨φ x, hmem_W x hx⟩ j
    have hdvd : (b.repr ⟨φ x, hmem_W x hx⟩ j).den ∣ D := Finset.dvd_prod_of_mem
      (fun p : {x // x ∈ S} × Fin d ↦ (b.repr ⟨φ p.1.val, hmem_W p.1.val p.1.property⟩ p.2).den)
      (show ((⟨x, hx⟩ : {x // x ∈ S}), j) ∈ S.attach ×ˢ univ from
        mem_product.mpr ⟨mem_attach S ⟨x, hx⟩, mem_univ j⟩)
    change q.den ∣ D at hdvd
    have hq_den_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hq_den_ne, div_mul_eq_mul_div,
      mul_div_assoc, Rat.num_div_den q]
  let M : ℕ := (S ×ˢ (univ : Finset (Fin d))).sup fun p ↦ (zInt p.1 p.2).natAbs
  let P : ℕ := 2 * s * M + 1
  let zMod : G → Fin d → ZMod P := fun x j ↦ (zInt x j : ZMod P)
  refine ⟨d, P, ⟨Nat.succ_ne_zero _⟩, zMod, fun u v hu hv ↦ ?_⟩
  have hz_int : ∑ i, u i = ∑ i, v i ↔ ∑ i, zInt (u i) = ∑ i, zInt (v i) := by
    have h1 : ∑ i, u i = ∑ i, v i ↔ (∑ i, φ (u i) : DivisibleHull G) = ∑ i, φ (v i) := by
      rw [← map_sum φ, ← map_sum φ, hφ_inj.eq_iff]
    have h2 : (∑ i, φ (u i) : DivisibleHull G) = ∑ i, φ (v i) ↔
        (∑ i, (⟨φ (u i), hmem_W _ (hu i)⟩ : W)) = ∑ i, ⟨φ (v i), hmem_W _ (hv i)⟩ := by
      simp [Subtype.ext_iff]
    have h3 : (∑ i, (⟨φ (u i), hmem_W _ (hu i)⟩ : W)) = ∑ i, ⟨φ (v i), hmem_W _ (hv i)⟩ ↔
        ∑ i, b.repr ⟨φ (u i), hmem_W _ (hu i)⟩ = ∑ i, b.repr ⟨φ (v i), hmem_W _ (hv i)⟩ := by
      rw [← map_sum b.repr, ← map_sum b.repr, b.repr.injective.eq_iff]
    have h4 : ∑ i, b.repr ⟨φ (u i), hmem_W _ (hu i)⟩ = ∑ i, b.repr ⟨φ (v i), hmem_W _ (hv i)⟩ ↔
        ∑ i, zInt (u i) = ∑ i, zInt (v i) := by
      rw [DFunLike.ext_iff, funext_iff]
      refine forall_congr' fun j ↦ ?_
      simp only [sum_apply, Finset.sum_apply]
      have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
      rw [← mul_right_inj' hD_ne, mul_sum, mul_sum]
      simp_rw [← hzInt_eq _ (hu _) j, ← hzInt_eq _ (hv _) j, ← Int.cast_sum, Int.cast_inj]
    exact h1.trans (h2.trans (h3.trans h4))
  rw [hz_int]
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ ?_⟩
  · have hj : ∑ i, zInt (u i) j = ∑ i, zInt (v i) j := by
      simpa [Finset.sum_apply] using congrFun h j
    simp only [Finset.sum_apply, zMod, ← Int.cast_sum]; rw [hj]
  · ext j
    have hmod : ((∑ i, zInt (u i) j - ∑ i, zInt (v i) j : ℤ) : ZMod P) = 0 := by
      have hj := congrFun h j
      simp only [Finset.sum_apply, zMod, ← Int.cast_sum] at hj
      rw [Int.cast_sub, hj, sub_self]
    have hnat_dvd : P ∣ (∑ i, zInt (u i) j - ∑ i, zInt (v i) j).natAbs := by
      exact_mod_cast Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mp hmod)
    have hbound : (∑ i, zInt (u i) j - ∑ i, zInt (v i) j).natAbs < P := by
      have hle_M : ∀ x ∈ S, (zInt x j).natAbs ≤ M := fun x hx ↦
        le_sup (f := fun p : G × Fin d ↦ (zInt p.1 p.2).natAbs)
          (show (x, j) ∈ S ×ˢ univ from mem_product.mpr ⟨hx, mem_univ j⟩)
      calc (∑ i : Fin s, zInt (u i) j - ∑ i : Fin s, zInt (v i) j).natAbs
          ≤ (∑ i : Fin s, zInt (u i) j).natAbs + (∑ i : Fin s, zInt (v i) j).natAbs :=
            Int.natAbs_sub_le _ _
        _ ≤ (∑ i : Fin s, (zInt (u i) j).natAbs) + ∑ i : Fin s, (zInt (v i) j).natAbs :=
            Nat.add_le_add (Int.natAbs_sum_le _ _) (Int.natAbs_sum_le _ _)
        _ ≤ (∑ _i : Fin s, M) + ∑ _i : Fin s, M :=
            Nat.add_le_add (sum_le_sum fun i _ ↦ hle_M _ (hu i))
              (sum_le_sum fun i _ ↦ hle_M _ (hv i))
        _ = 2 * s * M := by simp only [sum_const, card_fin, smul_eq_mul]; ring
        _ < P := Nat.lt_succ_self _
    simpa [Finset.sum_apply] using sub_eq_zero.mp
      (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hnat_dvd hbound))

private lemma sum_norm_charSum_pow_two_mul {G G' : Type*} [AddCommGroup G'] [Fintype G']
    [AddCommGroup G] [DecidableEq G] {s : ℕ} (z : G → G') (A : Finset G)
    (hz : ∀ u v : Fin s → G, (∀ i, u i ∈ A) → (∀ i, v i ∈ A) →
      (∑ i, u i = ∑ i, v i ↔ ∑ i, z (u i) = ∑ i, z (v i))) :
    ∑ ψ : AddChar G' ℂ, ‖∑ a ∈ A, ψ (z a)‖ ^ (2 * s) =
      (Fintype.card G' : ℝ) * (addHigherEnergy s 2 A : ℝ) := by
  classical
  let F : AddChar G' ℂ → ℂ := fun ψ ↦ ∑ a ∈ A, ψ (z a)
  apply Complex.ofReal_injective
  push_cast
  have hterm : ∀ ψ : AddChar G' ℂ, (‖F ψ‖ : ℂ) ^ (2 * s) =
      ∑ uv ∈ (Fintype.piFinset fun _ : Fin s ↦ A) ×ˢ (Fintype.piFinset fun _ : Fin s ↦ A),
        ψ (∑ i, z (uv.1 i) - ∑ i, z (uv.2 i)) := by
    intro ψ
    have hsq : (‖F ψ‖ : ℂ) ^ 2 = F ψ * star (F ψ) := by
      simpa using (Complex.mul_conj' (F ψ)).symm
    calc (‖F ψ‖ : ℂ) ^ (2 * s) = ((‖F ψ‖ : ℂ) ^ 2) ^ s := pow_mul _ _ _
      _ = (F ψ * star (F ψ)) ^ s := by rw [hsq]
      _ = (F ψ) ^ s * (star (F ψ)) ^ s := mul_pow _ _ _
      _ = (∑ u ∈ Fintype.piFinset fun _ : Fin s ↦ A, ψ (∑ i, z (u i))) *
            (∑ v ∈ Fintype.piFinset fun _ : Fin s ↦ A, ψ (-∑ i, z (v i))) := by
          congr 1
          · rw [show F ψ = ∑ a ∈ A, ψ (z a) from rfl, sum_pow']
            exact sum_congr rfl fun u _ ↦ (addChar_map_sum ψ univ _).symm
          · have hstar : star (F ψ) = ∑ a ∈ A, ψ (-z a) := by
              simp only [F, star_sum]
              exact sum_congr rfl fun a _ ↦ (ψ.map_neg_eq_conj (z a)).symm
            rw [hstar, sum_pow']
            exact sum_congr rfl fun v _ ↦ by rw [← sum_neg_distrib, addChar_map_sum]
      _ = ∑ uv ∈ (Fintype.piFinset fun _ : Fin s ↦ A) ×ˢ (Fintype.piFinset fun _ : Fin s ↦ A),
            ψ (∑ i, z (uv.1 i) - ∑ i, z (uv.2 i)) := by
          rw [sum_mul]; simp_rw [mul_sum, ← sum_product']
          exact sum_congr rfl fun uv _ ↦ by rw [← ψ.map_add_eq_mul, sub_eq_add_neg]
  change ∑ ψ : AddChar G' ℂ, (‖F ψ‖ : ℂ) ^ (2 * s) = _
  simp_rw [hterm]
  rw [sum_comm]
  have hinner : ∀ uv ∈ (Fintype.piFinset fun _ : Fin s ↦ A) ×ˢ
      (Fintype.piFinset fun _ : Fin s ↦ A),
      ∑ ψ : AddChar G' ℂ, ψ (∑ i, z (uv.1 i) - ∑ i, z (uv.2 i)) =
        if ∑ i, uv.1 i = ∑ i, uv.2 i then (Fintype.card G' : ℂ) else 0 := by
    intro uv huv
    have huv' := mem_product.mp huv
    rw [AddChar.sum_apply_eq_ite]
    refine if_congr ?_ rfl rfl
    rw [sub_eq_zero,
      hz uv.1 uv.2 (Fintype.mem_piFinset.mp huv'.1) (Fintype.mem_piFinset.mp huv'.2)]
  rw [sum_congr rfl hinner, sum_ite, sum_const, nsmul_eq_mul, sum_const_zero, add_zero,
    mul_comm, addHigherEnergy_two_eq_card_filter]

/-- **Multilinear energy Hölder bound**: in any torsion-free additive
abelian group `G` (in particular `ℝ` or `ℤ`), for any `2s` finite sets `A : Fin (2 * s) → Finset G`,
the number of solutions `a ∈ ∏ᵢ Aᵢ` to `∑ i : Fin s, a i = ∑ i : Fin s, a (s + i)` is at most
`∏ i, addHigherEnergy s 2 (A i) ^ (1 / (2 * s))`. -/
theorem card_filter_sum_eq_sum_le_prod_addHigherEnergy_rpow
    {G : Type*} [AddCommGroup G] [IsAddTorsionFree G] [DecidableEq G]
    {s : ℕ} (A : Fin (2 * s) → Finset G) :
    (#((Fintype.piFinset A).filter fun a ↦
        ∑ i : Fin s, a ((i.castAdd s).cast (two_mul s).symm) =
          ∑ i : Fin s, a ((Fin.natAdd s i).cast (two_mul s).symm)) : ℝ) ≤
      ∏ i : Fin (2 * s), (addHigherEnergy s 2 (A i) : ℝ) ^ (1 / (2 * s : ℝ)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · have hcard : #((Fintype.piFinset A).filter fun a ↦
        ∑ i : Fin 0, a ((i.castAdd 0).cast (two_mul 0).symm) =
          ∑ i : Fin 0, a ((Fin.natAdd 0 i).cast (two_mul 0).symm)) = 1 := by
      rw [filter_eq_self.mpr fun _ _ ↦ by simp]; simp
    rw [hcard]; simp
  have h2s_pos : (0 : ℝ) < (2 * s : ℝ) := by positivity
  let S : Finset G := (univ : Finset (Fin (2 * s))).biUnion A
  obtain ⟨d, P, hP, z, hz⟩ := exists_zmod_sum_equiv S s
  let G' := Fin d → ZMod P
  have hS_sub : ∀ i : Fin (2 * s), A i ⊆ S := fun i ↦ subset_biUnion_of_mem A (mem_univ i)
  let F : Fin (2 * s) → AddChar G' ℂ → ℂ := fun i ψ ↦ ∑ a ∈ A i, ψ (z a)
  let idxL : Fin s → Fin (2 * s) := fun j ↦ (j.castAdd s).cast (two_mul s).symm
  let idxR : Fin s → Fin (2 * s) := fun j ↦ (Fin.natAdd s j).cast (two_mul s).symm
  let split2s : (Fin s → G) × (Fin s → G) → (Fin (2 * s) → G) :=
    fun uv i ↦ Fin.addCases uv.1 uv.2 (i.cast (two_mul s))
  have horth : (Fintype.card G' : ℂ) *
      (#((Fintype.piFinset A).filter fun a ↦
        ∑ i : Fin s, a (idxL i) = ∑ i : Fin s, a (idxR i)) : ℂ) =
      ∑ ψ : AddChar G' ℂ,
        (∏ j : Fin s, F (idxL j) ψ) * (∏ j : Fin s, star (F (idxR j) ψ)) := by
    have hprod_eq : ∀ ψ : AddChar G' ℂ,
        (∏ j : Fin s, F (idxL j) ψ) * (∏ j : Fin s, star (F (idxR j) ψ)) =
          ∑ a ∈ Fintype.piFinset A,
            ψ (∑ j : Fin s, z (a (idxL j)) - ∑ j : Fin s, z (a (idxR j))) := by
      intro ψ
      have h1 : ∏ j : Fin s, F (idxL j) ψ =
          ∑ u ∈ Fintype.piFinset (fun j : Fin s ↦ A (idxL j)), ψ (∑ j : Fin s, z (u j)) := by
        dsimp only [F]; rw [prod_univ_sum]
        exact sum_congr rfl fun u _ ↦ (addChar_map_sum ψ univ _).symm
      have h2 : ∏ j : Fin s, star (F (idxR j) ψ) =
          ∑ v ∈ Fintype.piFinset (fun j : Fin s ↦ A (idxR j)), ψ (-∑ j : Fin s, z (v j)) := by
        have hstar : ∀ j : Fin s, star (F (idxR j) ψ) = ∑ b ∈ A (idxR j), ψ (-z b) := fun j ↦ by
          simp only [F, star_sum]; exact sum_congr rfl fun b _ ↦ (ψ.map_neg_eq_conj (z b)).symm
        simp_rw [hstar]; rw [prod_univ_sum]
        exact sum_congr rfl fun v _ ↦ by rw [← sum_neg_distrib, addChar_map_sum]
      rw [h1, h2, sum_mul]; simp_rw [mul_sum]; rw [← sum_product']
      refine sum_nbij' split2s (fun a ↦ (fun j ↦ a (idxL j), fun j ↦ a (idxR j))) ?_ ?_ ?_ ?_ ?_
      · intro uv huv
        rw [mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at huv
        rw [Fintype.mem_piFinset]
        intro i
        set k : Fin (s + s) := i.cast (two_mul s)
        have hik : i = k.cast (two_mul s).symm := rfl
        rw [hik]
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k
        · simpa [split2s, idxL] using huv.1 j
        · dsimp only [split2s]
          rw [Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_right]
          convert huv.2 j using 2
      · intro a ha
        rw [Fintype.mem_piFinset] at ha
        rw [mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
        exact ⟨fun j ↦ ha _, fun j ↦ ha _⟩
      · intro uv _
        ext j
        · simp only [split2s, idxL, Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_left]
        · dsimp only [split2s, idxR]; rw [Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_right]
      · intro a _
        ext i
        set k : Fin (s + s) := i.cast (two_mul s)
        have hik : i = k.cast (two_mul s).symm := rfl
        rw [hik]
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k
        · simp only [split2s, idxL, Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_left]
        · dsimp only [split2s, idxR]; rw [Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_right]
      · intro uv _
        have hL : (fun j ↦ z (split2s uv (idxL j))) = fun j ↦ z (uv.1 j) := funext fun j ↦ by
          simp only [split2s, idxL, Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_left]
        have hR : (fun j ↦ z (split2s uv (idxR j))) = fun j ↦ z (uv.2 j) := funext fun j ↦ by
          dsimp only [split2s, idxR]; rw [Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_right]
        rw [hL, hR, ← ψ.map_add_eq_mul, sub_eq_add_neg]
    simp_rw [hprod_eq]; rw [sum_comm]
    have hinner : ∀ a ∈ Fintype.piFinset A,
        ∑ ψ : AddChar G' ℂ, ψ (∑ j : Fin s, z (a (idxL j)) - ∑ j : Fin s, z (a (idxR j))) =
          if ∑ j : Fin s, a (idxL j) = ∑ j : Fin s, a (idxR j)
            then (Fintype.card G' : ℂ) else 0 := by
      intro a ha
      rw [Fintype.mem_piFinset] at ha
      rw [AddChar.sum_apply_eq_ite]; refine if_congr ?_ rfl rfl
      rw [sub_eq_zero, hz (fun j ↦ a (idxL j)) (fun j ↦ a (idxR j))
        (fun j ↦ hS_sub _ (ha _)) (fun j ↦ hS_sub _ (ha _))]
    rw [sum_congr rfl hinner, sum_ite, sum_const, nsmul_eq_mul, sum_const_zero, add_zero, mul_comm]
  have hnorm_le : (Fintype.card G' : ℝ) *
      (#((Fintype.piFinset A).filter fun a ↦
        ∑ i : Fin s, a (idxL i) = ∑ i : Fin s, a (idxR i)) : ℝ) ≤
      ∑ ψ : AddChar G' ℂ, ∏ i : Fin (2 * s), ‖F i ψ‖ := by
    have hnorm_lhs : ‖(Fintype.card G' : ℂ) *
        (#((Fintype.piFinset A).filter fun a ↦
          ∑ i : Fin s, a (idxL i) = ∑ i : Fin s, a (idxR i)) : ℂ)‖ =
        (Fintype.card G' : ℝ) *
          (#((Fintype.piFinset A).filter fun a ↦
            ∑ i : Fin s, a (idxL i) = ∑ i : Fin s, a (idxR i)) : ℝ) := by
      rw [← Nat.cast_mul, Complex.norm_natCast, Nat.cast_mul]
    rw [← hnorm_lhs, horth]
    calc ‖∑ ψ : AddChar G' ℂ,
          (∏ j : Fin s, F (idxL j) ψ) * (∏ j : Fin s, star (F (idxR j) ψ))‖
        ≤ ∑ ψ : AddChar G' ℂ,
            ‖(∏ j : Fin s, F (idxL j) ψ) * (∏ j : Fin s, star (F (idxR j) ψ))‖ := norm_sum_le _ _
      _ = ∑ ψ : AddChar G' ℂ, ∏ i : Fin (2 * s), ‖F i ψ‖ := by
          refine sum_congr rfl fun ψ _ ↦ ?_
          rw [norm_mul, norm_prod, norm_prod]; simp only [norm_star]
          have hcast : ∏ i : Fin (2 * s), ‖F i ψ‖ =
              ∏ i : Fin (s + s), ‖F (i.cast (two_mul s).symm) ψ‖ :=
            Fintype.prod_equiv (Fin.castOrderIso (two_mul s)).toEquiv
              (fun i ↦ ‖F i ψ‖) (fun i ↦ ‖F (i.cast (two_mul s).symm) ψ‖) fun _ ↦ rfl
          rw [hcast, Fin.prod_univ_add]
  have hholder := sum_prod_le_prod_sum_rpow (univ : Finset (AddChar G' ℂ))
    (univ : Finset (Fin (2 * s))) ⟨⟨0, by omega⟩, mem_univ _⟩ (fun i ψ ↦ ‖F i ψ‖)
    (fun _ _ _ _ ↦ norm_nonneg _)
  simp only [card_univ, Fintype.card_fin] at hholder
  have henergy : ∀ i : Fin (2 * s),
      ∑ ψ : AddChar G' ℂ, ‖F i ψ‖ ^ ((2 * s : ℕ) : ℝ) =
        (Fintype.card G' : ℝ) * (addHigherEnergy s 2 (A i) : ℝ) := fun i ↦ by
    simp_rw [Real.rpow_natCast]
    exact sum_norm_charSum_pow_two_mul z (A i) fun u v hu hv ↦
      hz u v (fun j ↦ hS_sub i (hu j)) (fun j ↦ hS_sub i (hv j))
  have hG'_pos : (0 : ℝ) < Fintype.card G' := Nat.cast_pos.mpr Fintype.card_pos
  have hbound : (Fintype.card G' : ℝ) *
      (#((Fintype.piFinset A).filter fun a ↦
        ∑ i : Fin s, a (idxL i) = ∑ i : Fin s, a (idxR i)) : ℝ) ≤
      (Fintype.card G' : ℝ) *
        ∏ i : Fin (2 * s), (addHigherEnergy s 2 (A i) : ℝ) ^ (1 / (2 * s : ℝ)) := by
    calc (Fintype.card G' : ℝ) *
          (#((Fintype.piFinset A).filter fun a ↦
            ∑ i : Fin s, a (idxL i) = ∑ i : Fin s, a (idxR i)) : ℝ)
        ≤ ∏ i : Fin (2 * s),
            (∑ ψ : AddChar G' ℂ, ‖F i ψ‖ ^ ((2 * s : ℕ) : ℝ)) ^ (1 / ((2 * s : ℕ) : ℝ)) :=
          hnorm_le.trans hholder
      _ = ∏ i : Fin (2 * s),
            ((Fintype.card G' : ℝ) ^ (1 / (2 * s : ℝ)) *
              (addHigherEnergy s 2 (A i) : ℝ) ^ (1 / (2 * s : ℝ))) := by
          refine prod_congr rfl fun i _ ↦ ?_
          rw [henergy i, show ((2 * s : ℕ) : ℝ) = (2 * s : ℝ) by push_cast; rfl,
            Real.mul_rpow hG'_pos.le (Nat.cast_nonneg _)]
      _ = (Fintype.card G' : ℝ) *
            ∏ i : Fin (2 * s), (addHigherEnergy s 2 (A i) : ℝ) ^ (1 / (2 * s : ℝ)) := by
          rw [prod_mul_distrib, prod_const, card_fin, ← Real.rpow_natCast,
            ← Real.rpow_mul hG'_pos.le]
          congr 1
          rw [show ((2 * s : ℕ) : ℝ) = (2 * s : ℝ) by push_cast; rfl,
            one_div_mul_cancel h2s_pos.ne', Real.rpow_one]
  exact le_of_mul_le_mul_left hbound hG'_pos

end MultilinearHolder

end Finset
