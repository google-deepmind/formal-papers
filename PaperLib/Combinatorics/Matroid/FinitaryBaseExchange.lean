module

public import PaperLib.Combinatorics.InfiniteMatching.TransfiniteString
public import Mathlib.Combinatorics.Matroid.Circuit

import PaperLib.Combinatorics.InfiniteMatching.Wojciechowski
import PaperLib.Combinatorics.InfiniteMatroid.Finitarization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Hall.Basic

/-!
# Aharoni–Pouzet Base Exchange Theorem for Finitary Matroids

This module establishes the **Aharoni–Pouzet Base Exchange Theorem** for arbitrary (possibly
infinite) finitary matroids under standard Lean axioms: for any two bases `B₀` and `B₁` of a
finitary matroid `M`, there exists a bijection `f : B₀ ≃ B₁` (and `f : ↑(B₀ \ B₁) ≃ ↑(B₁ \ B₀)`)
such that `insert (f x) (B₀ \ {x})` is a base for every `x`.

The proof proceeds by:
1. Defining the bipartite base exchange graph `Matroid.baseExchangeGraph M B₀ B₁` with adjacency
   `M.IsBase (insert y.1 (B₀ \ {x.1}))`, characterizing it via `M.fundCircuit y.1 B₀`, and
   deriving finite bottom degrees from `[M.Finitary]`.
2. In the disjoint full-ground case (`Disjoint B₀ B₁`, `B₀ ∪ B₁ = M.E`), obtaining an injective
   neighbor selection `B₁ → B₀` from Hall's marriage theorem and proving `IsMuAdmissible` by
   transfinite induction on `Ordinal` to obtain an injective neighbor selection `B₀ → B₁` via
   Wojciechowski's criterion, then combining them via bipartite Cantor–Bernstein.
3. Reducing arbitrary bases `(B₀, B₁)` to `(M ／ (B₀ ∩ B₁)) ↾ ((B₀ \ B₁) ∪ (B₁ \ B₀))`,
   deriving forward and reverse base exchange bijections, and constructing an infinite witness
   on `ℕ`.

## Main declarations

- `Matroid.baseExchangeGraph`, `Matroid.baseExchangeGraph_adj_iff_mem_fundCircuit`,
  `Matroid.baseExchangeGraph_botNeighborSet_finite`, `Matroid.baseExchangeGraph_isMuAdmissible`:
  the bipartite base exchange graph, fundamental-circuit adjacency, finite bottom degrees, and
  $\mu$-admissibility.
- `Matroid.IsBase.exists_sdiff_exchange_equiv_of_finitary`,
  `Matroid.IsBase.exists_exchange_equiv_of_finitary`,
  `Matroid.IsBase.exists_reverse_exchange_equiv_of_finitary`: the Aharoni–Pouzet bijective base
  exchange theorems for arbitrary finitary matroids.
- `Matroid.exists_finitary_infinite_disjoint_bases_exchange_witness`: concrete infinite
  non-vacuity witness on `ℕ` using a countable direct sum of rank-`1` uniform matroids.

## References

* Attila Joó, *A Note on Matching Variables to Equations*, arXiv:2401.00724 (2024) (source
  licensed under CC BY 4.0).
-/

public section

universe u

namespace Matroid

open Set

/-! ### 1. Bipartite Base Exchange Graph and Finite Bottom Degrees -/

section BaseExchangeGraph

variable {α : Type*} {M : Matroid α} {B₀ B₁ : Set α}

/-- The bipartite base exchange graph of `M` between `B₀` and `B₁`, joining `x : B₀` to `y : B₁`
precisely when `insert y.1 (B₀ \ {x.1})` is a base of `M`. -/
@[expose] def baseExchangeGraph (M : Matroid α) (B₀ B₁ : Set α) : BipartiteGraph B₀ B₁ :=
  BipartiteGraph.ofAdj fun x y ↦ M.IsBase (insert y.val (B₀ \ {x.val}))

/-- Unfolded definition of `Matroid.baseExchangeGraph`. -/
theorem baseExchangeGraph_def (M : Matroid α) (B₀ B₁ : Set α) :
    baseExchangeGraph M B₀ B₁ =
      BipartiteGraph.ofAdj fun x y ↦ M.IsBase (insert y.val (B₀ \ {x.val})) := rfl

/-- Adjacency in `Matroid.baseExchangeGraph M B₀ B₁`. -/
@[simp, grind =] theorem baseExchangeGraph_adj (M : Matroid α) (B₀ B₁ : Set α)
    (x : B₀) (y : B₁) :
    (baseExchangeGraph M B₀ B₁).Adj x y ↔ M.IsBase (insert y.val (B₀ \ {x.val})) := Iff.rfl

/-- Characterization of adjacency in `baseExchangeGraph M B₀ B₁` via fundamental circuits of
`B₀`. -/
theorem baseExchangeGraph_adj_iff_mem_fundCircuit (hB₀ : M.IsBase B₀) {x : B₀} {y : B₁}
    (hyE : y.val ∈ M.E) :
    (baseExchangeGraph M B₀ B₁).Adj x y ↔ x.val ∈ M.fundCircuit y.val B₀ := by
  by_cases hyB₀ : y.val ∈ B₀
  · rw [fundCircuit_eq_of_mem hyB₀, baseExchangeGraph_adj, mem_singleton_iff]
    by_cases hxy : x.val = y.val
    · simp [hxy, insert_sdiff_self_of_mem (hxy ▸ x.property), hB₀]
    · rw [iff_false_intro hxy, iff_false]
      intro hbas
      have hins : insert y.val (B₀ \ {x.val}) = B₀ \ {x.val} := insert_eq_of_mem ⟨hyB₀, Ne.symm hxy⟩
      rw [hins] at hbas
      have heq := hbas.eq_of_subset_isBase hB₀ sdiff_subset
      have hx_mem : x.val ∈ B₀ \ {x.val} := heq.symm ▸ x.property
      exact hx_mem.2 rfl
  · rw [baseExchangeGraph_adj,
      hB₀.indep.mem_fundCircuit_iff (hB₀.closure_eq.symm ▸ hyE) hyB₀]
    have hne : y.val ≠ x.val := fun h ↦ hyB₀ (h ▸ x.property)
    rw [← insert_sdiff_singleton_comm hne]
    exact ⟨fun h ↦ h.indep, hB₀.exchange_isBase_of_indep hyB₀⟩

/-- In a finitary matroid `M`, every vertex `y : B₁` (`y.1 ∈ M.E`) has finite neighborhood in
`baseExchangeGraph M B₀ B₁`. -/
theorem baseExchangeGraph_botNeighborSet_finite [M.Finitary] (hB₀ : M.IsBase B₀) {y : B₁}
    (hyE : y.val ∈ M.E) :
    ((baseExchangeGraph M B₀ B₁).botNeighborSet y).Finite := by
  have hpre :
      (baseExchangeGraph M B₀ B₁).botNeighborSet y = Subtype.val ⁻¹' M.fundCircuit y.val B₀ := by
    ext x
    rw [BipartiteGraph.mem_botNeighborSet, Set.mem_preimage,
      baseExchangeGraph_adj_iff_mem_fundCircuit hB₀ hyE]
  rw [hpre]
  refine Set.Finite.preimage Subtype.val_injective.injOn ?_
  by_cases hyB₀ : y.val ∈ B₀
  · rw [fundCircuit_eq_of_mem hyB₀]
    exact Set.finite_singleton y.val
  · exact (hB₀.fundCircuit_isCircuit hyE hyB₀).finite

end BaseExchangeGraph

/-! ### 2. Extended-Integer Margin and Ordinal Filtering Infrastructure -/

section MarginLemmas

open scoped Ordinal

private lemma eint_add_comm (x y : EInt) : x + y = y + x := by
  induction x using WithBotTop.rec <;> induction y using WithBotTop.rec <;>
    first | rfl | (change (((_ + _ : ℤ)) : EInt) = (((_ + _ : ℤ)) : EInt); congr 1; omega)

private lemma eint_add_assoc (x y z : EInt) : x + y + z = x + (y + z) := by
  induction x using WithBotTop.rec <;> induction y using WithBotTop.rec <;>
    induction z using WithBotTop.rec <;>
    first | rfl |
      (change (((_ + _ + _ : ℤ)) : EInt) = (((_ + (_ + _) : ℤ)) : EInt); congr 1; omega)

private lemma eint_add_le_add {a b c d : EInt} (h₁ : a ≤ b) (h₂ : c ≤ d) : a + c ≤ b + d := by
  refine (add_le_add_left h₁ c).trans ?_
  rw [eint_add_comm b c, eint_add_comm b d]
  exact add_le_add_left h₂ b

private lemma eint_le_add_one (x : EInt) : x ≤ x + ((1 : ℤ) : EInt) := by
  induction x using WithBotTop.rec with
  | bot => rfl
  | coe z =>
    change ((z : ℤ) : EInt) ≤ ((z + 1 : ℤ) : EInt)
    rw [WithBotTop.coe_le_coe]
    omega
  | top => rfl

private lemma eint_coe_add (a b : ℤ) :
    ((a : ℤ) : EInt) + ((b : ℤ) : EInt) = ((a + b : ℤ) : EInt) := rfl

private lemma mu_restrictLe_congr {S T : Type*} {α β γ : Ordinal.{u}}
    (f : Set.Iio α → S ⊕ T) (hβ : β ≤ α) (hγ : γ ≤ α) (hEq : β = γ) :
    BipartiteGraph.mu (BipartiteGraph.restrictLe f hβ) =
      BipartiteGraph.mu (BipartiteGraph.restrictLe f hγ) := by
  subst hEq; rfl

private def iioEqIso {a b : Ordinal.{u}} (h : a = b) : Set.Iio a ≃o Set.Iio b where
  toFun x := ⟨x.val, h ▸ x.property⟩
  invFun y := ⟨y.val, h.symm ▸ y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def subIioEmb {γ θ β : Ordinal.{u}} (ι : Set.Iio γ ↪o Set.Iio θ)
    {γ' : Ordinal.{u}} (hγ' : γ' ≤ γ)
    (hβ : ∀ y : Set.Iio γ', (ι ⟨y.val, y.property.out.trans_le hγ'⟩).val < β) :
    Set.Iio γ' ↪o Set.Iio β where
  toFun y := ⟨(ι ⟨y.val, y.property.out.trans_le hγ'⟩).val, hβ y⟩
  inj' _ _ hEq := Subtype.ext (Subtype.mk.inj (ι.injective (Subtype.ext (Subtype.mk.inj hEq))))
  map_rel_iff' {y₁ y₂} :=
    ι.le_iff_le (a := ⟨y₁.val, y₁.property.out.trans_le hγ'⟩) (b :=
        ⟨y₂.val, y₂.property.out.trans_le hγ'⟩)

private lemma eq_zero_or_exists_add_one_or_isSuccLimit (γ : Ordinal.{u}) :
    γ = 0 ∨ (∃ γ₀ : Ordinal.{u}, γ = γ₀ + 1) ∨ Order.IsSuccLimit γ := by
  induction γ using Ordinal.limitRecOn with
  | zero => exact Or.inl rfl
  | add_one β _ => exact Or.inr (Or.inl ⟨β, rfl⟩)
  | limit o ho _ => exact Or.inr (Or.inr ho)

private lemma mu_le_of_all_inr_above {S T : Type*} :
    ∀ (θ : Ordinal.{u}) (f : Set.Iio θ → S ⊕ T) {θ₀ : Ordinal.{u}} (hθ₀ : θ₀ ≤ θ),
      (∀ ξ : Set.Iio θ, θ₀ ≤ ξ.val → ∃ t : T, f ξ = Sum.inr t) →
      BipartiteGraph.mu (BipartiteGraph.restrictLe f hθ₀) ≤ BipartiteGraph.mu f := by
  intro θ
  induction θ using Ordinal.limitRecOn with
  | zero =>
    intro f θ₀ hθ₀ _
    obtain rfl : θ₀ = 0 := nonpos_iff_eq_zero.mp hθ₀
    simp
  | add_one β ih =>
    intro f θ₀ hθ₀ h_inr
    rcases hθ₀.eq_or_lt with rfl | hlt
    · simp
    · have hθ₀β : θ₀ ≤ β := Order.lt_add_one_iff.mp hlt
      obtain ⟨t, ht⟩ := h_inr ⟨β, lt_add_one β⟩ hθ₀β
      rw [BipartiteGraph.mu_add_one_inr ht]
      have ih' := ih (BipartiteGraph.restrictLe f (lt_add_one β).le) hθ₀β fun ξ hξ ↦
        h_inr ⟨ξ.val, ξ.property.out.trans (lt_add_one β)⟩ hξ
      rw [BipartiteGraph.restrictLe_restrictLe] at ih'
      exact ih'.trans (eint_le_add_one _)
  | limit θ hθ ih =>
    intro f θ₀ hθ₀ h_inr
    rcases hθ₀.eq_or_lt with rfl | hlt
    · simp
    · rw [BipartiteGraph.mu_limit_eq_iSup_iInf hθ f]
      refine le_iSup_of_le ⟨θ₀, hlt⟩ (le_iInf₂ fun β hβ ↦ ?_)
      have ih' := ih β.val β.property.out (BipartiteGraph.restrictLe f β.property.out.le)
        (Subtype.mk_le_mk.mp hβ) fun ξ hξ ↦ h_inr ⟨ξ.val, ξ.property.out.trans β.property.out⟩ hξ
      rwa [BipartiteGraph.restrictLe_restrictLe] at ih'

private lemma mu_le_of_orderEmbedding_inl {S T : Type*} :
    ∀ (θ : Ordinal.{u}) (f : Set.Iio θ → S ⊕ T) {γ : Ordinal.{u}}
      (ι : Set.Iio γ ↪o Set.Iio θ),
      (∀ ξ : Set.Iio θ, (∃ s : S, f ξ = Sum.inl s) → ξ ∈ Set.range ι) →
      BipartiteGraph.mu (f ∘ ι) ≤ BipartiteGraph.mu f := by
  intro θ
  induction θ using Ordinal.limitRecOn with
  | zero =>
    intro f γ ι _
    have hγ0 : γ = 0 := by
      by_contra hne
      exact not_lt_bot (ι ⟨0, pos_iff_ne_zero.mpr hne⟩).property.out
    subst hγ0; simp
  | add_one β ih =>
    intro f γ ι h_inl
    let topβ : Set.Iio (β + 1) := ⟨β, lt_add_one β⟩
    by_cases htop : topβ ∈ Set.range ι
    · obtain ⟨x₀, hx₀⟩ := htop
      have hmax : ∀ y : Set.Iio γ, y ≤ x₀ := fun y ↦ by
        rw [← ι.le_iff_le, hx₀]
        exact Subtype.mk_le_mk.mpr (Order.lt_add_one_iff.mp (ι y).property.out)
      have hγ_eq : γ = x₀.val + 1 := by
        refine le_antisymm ?_ (Order.add_one_le_of_lt x₀.property.out)
        by_contra hnot
        exact (lt_add_one x₀.val).not_ge
          (Subtype.mk_le_mk.mp (hmax ⟨x₀.val + 1, lt_of_not_ge hnot⟩))
      let eγ : Set.Iio (x₀.val + 1) ≃o Set.Iio γ := iioEqIso hγ_eq.symm
      let ι' : Set.Iio x₀.val ↪o Set.Iio β := subIioEmb ι x₀.property.out.le fun y ↦ by
        have hlt : ι ⟨y.val, y.property.out.trans x₀.property.out⟩ < ι x₀ :=
          ι.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr y.property.out)
        rw [hx₀] at hlt
        exact Subtype.mk_lt_mk.mp hlt
      have hrest :
          BipartiteGraph.restrictLe ((f ∘ ι) ∘ eγ) (lt_add_one x₀.val).le =
            BipartiteGraph.restrictLe f (lt_add_one β).le ∘ ι' := by ext y; rfl
      have h_inl' : ∀ ξ : Set.Iio β,
          (∃ s : S, BipartiteGraph.restrictLe f (lt_add_one β).le ξ = Sum.inl s) →
          ξ ∈ Set.range ι' := by
        intro ξ hs
        obtain ⟨z, hz⟩ := h_inl ⟨ξ.val, ξ.property.out.trans (lt_add_one β)⟩ hs
        have hzx : z < x₀ := by
          rw [← ι.lt_iff_lt, hz, hx₀]; exact Subtype.mk_lt_mk.mpr ξ.property.out
        exact ⟨⟨z.val, Subtype.mk_lt_mk.mp hzx⟩,
          Subtype.ext (congrArg (Subtype.val : Set.Iio (β + 1) → _) hz)⟩
      have hih := ih (BipartiteGraph.restrictLe f (lt_add_one β).le) ι' h_inl'
      rw [← BipartiteGraph.mu_comp_orderIso (f ∘ ι) eγ]
      have hlast_eq : ((f ∘ ι) ∘ eγ) ⟨x₀.val, lt_add_one x₀.val⟩ = f topβ := by
        simp only [Function.comp_apply, eγ, iioEqIso]
        exact congrArg f ((congrArg ι (Subtype.ext rfl)).trans hx₀)
      rcases hlast : f topβ with s | t
      · rw [BipartiteGraph.mu_add_one_inl (hlast_eq.trans hlast),
          BipartiteGraph.mu_add_one_inl hlast, hrest]
        exact eint_add_le_add hih le_rfl
      · rw [BipartiteGraph.mu_add_one_inr (hlast_eq.trans hlast),
          BipartiteGraph.mu_add_one_inr hlast, hrest]
        exact eint_add_le_add hih le_rfl
    · let ι' : Set.Iio γ ↪o Set.Iio β := subIioEmb ι le_rfl fun y ↦
        (Order.lt_add_one_iff.mp (ι y).property.out).lt_of_ne fun hEq ↦ htop ⟨y, Subtype.ext hEq⟩
      have hcomp : f ∘ ι = BipartiteGraph.restrictLe f (lt_add_one β).le ∘ ι' := by ext y; rfl
      have h_inl' : ∀ ξ : Set.Iio β,
          (∃ s : S, BipartiteGraph.restrictLe f (lt_add_one β).le ξ = Sum.inl s) →
          ξ ∈ Set.range ι' := fun ξ hs ↦ by
        obtain ⟨y, hy⟩ := h_inl ⟨ξ.val, ξ.property.out.trans (lt_add_one β)⟩ hs
        exact ⟨y, Subtype.ext (congrArg (Subtype.val : Set.Iio (β + 1) → _) hy)⟩
      have hih := ih (BipartiteGraph.restrictLe f (lt_add_one β).le) ι' h_inl'
      rcases hlast : f topβ with s | t
      · exact False.elim (htop (h_inl topβ ⟨s, hlast⟩))
      · rw [hcomp, BipartiteGraph.mu_add_one_inr hlast]
        exact hih.trans (eint_le_add_one _)
  | limit θ hθ ih =>
    intro f γ ι h_inl
    rcases eq_zero_or_exists_add_one_or_isSuccLimit γ with rfl | ⟨γ₀, rfl⟩ | hγ
    · have h_inr : ∀ ξ : Set.Iio θ, (0 : Ordinal.{u}) ≤ ξ.val → ∃ t : T, f ξ = Sum.inr t := by
        intro ξ _
        rcases hfx : f ξ with s | t
        · exact False.elim (not_lt_bot (h_inl ξ ⟨s, hfx⟩).choose.property.out)
        · exact ⟨t, rfl⟩
      simpa [BipartiteGraph.mu_zero] using mu_le_of_all_inr_above θ f bot_le h_inr
    · let x₀ : Set.Iio (γ₀ + 1) := ⟨γ₀, lt_add_one γ₀⟩
      let θ₁ : Ordinal.{u} := (ι x₀).val + 1
      have hθ₁_lt : θ₁ < θ := hθ.add_one_lt (ι x₀).property.out
      have hlt_θ₁ : ∀ y : Set.Iio (γ₀ + 1), (ι y).val < θ₁ := fun y ↦
        Order.lt_add_one_iff.mpr (Subtype.mk_le_mk.mp
          (ι.monotone (Subtype.mk_le_mk.mpr (Order.lt_add_one_iff.mp y.property.out))))
      let ι' : Set.Iio (γ₀ + 1) ↪o Set.Iio θ₁ := subIioEmb ι le_rfl hlt_θ₁
      have hcomp : f ∘ ι = BipartiteGraph.restrictLe f hθ₁_lt.le ∘ ι' := by ext y; rfl
      have h_inl' : ∀ ξ : Set.Iio θ₁,
          (∃ s : S, BipartiteGraph.restrictLe f hθ₁_lt.le ξ = Sum.inl s) →
          ξ ∈ Set.range ι' := fun ξ hs ↦ by
        obtain ⟨y, hy⟩ := h_inl ⟨ξ.val, ξ.property.out.trans hθ₁_lt⟩ hs
        exact ⟨y, Subtype.ext (congrArg (Subtype.val : Set.Iio θ → _) hy)⟩
      have h1 := ih θ₁ hθ₁_lt (BipartiteGraph.restrictLe f hθ₁_lt.le) ι' h_inl'
      have h_inr : ∀ ξ : Set.Iio θ, θ₁ ≤ ξ.val → ∃ t : T, f ξ = Sum.inr t := by
        intro ξ hξ
        rcases hfx : f ξ with s | t
        · obtain ⟨y, hy⟩ := h_inl ξ ⟨s, hfx⟩
          exact False.elim ((hy ▸ hlt_θ₁ y).not_ge hξ)
        · exact ⟨t, rfl⟩
      rw [hcomp]
      exact h1.trans (mu_le_of_all_inr_above θ f hθ₁_lt.le h_inr)
    · by_cases hbdd : ∃ β₀ : Set.Iio θ, ∀ y : Set.Iio γ, (ι y).val < β₀.val
      · obtain ⟨β₀, hβ₀⟩ := hbdd
        rw [BipartiteGraph.mu_limit_eq_iSup_iInf hθ f]
        refine le_iSup_of_le β₀ (le_iInf₂ fun β hβ ↦ ?_)
        let ι_β : Set.Iio γ ↪o Set.Iio β.val := subIioEmb ι le_rfl fun y ↦
          lt_of_lt_of_le (hβ₀ y) (Subtype.mk_le_mk.mp hβ)
        have hcomp : f ∘ ι = BipartiteGraph.restrictLe f β.property.out.le ∘ ι_β := by ext y; rfl
        have h_inl' : ∀ ξ : Set.Iio β.val,
            (∃ s : S, BipartiteGraph.restrictLe f β.property.out.le ξ = Sum.inl s) →
            ξ ∈ Set.range ι_β := fun ξ hs ↦ by
          obtain ⟨y, hy⟩ := h_inl ⟨ξ.val, ξ.property.out.trans β.property.out⟩ hs
          exact ⟨y, Subtype.ext (congrArg (Subtype.val : Set.Iio θ → _) hy)⟩
        rw [hcomp]
        exact ih β.val β.property.out (BipartiteGraph.restrictLe f β.property.out.le) ι_β h_inl'
      · push Not at hbdd
        rw [BipartiteGraph.mu_limit_eq_iSup_iInf hγ (f ∘ ι),
          BipartiteGraph.mu_limit_eq_iSup_iInf hθ f]
        refine iSup_le fun x₀ ↦ le_iSup_of_le (ι x₀) (le_iInf₂ fun β hβ ↦ ?_)
        let P : Set Ordinal.{u} := {u | ∃ hu : u < γ, β.val ≤ (ι ⟨u, hu⟩).val}
        have hP_ne : P.Nonempty := let ⟨y, hy⟩ := hbdd β; ⟨y.val, y.property.out, hy⟩
        let x : Set.Iio γ := ⟨wellFounded_lt.min P hP_ne, (wellFounded_lt.min_mem P hP_ne).1⟩
        have hβx₁ : β.val ≤ (ι x).val := (wellFounded_lt.min_mem P hP_ne).2
        have hx₀x : x₀ ≤ x := by
          by_contra hlt
          have hι : ι x < ι x₀ := ι.lt_iff_lt.mpr (lt_of_not_ge hlt)
          exact ((Subtype.mk_lt_mk.mp hι).trans_le (Subtype.mk_le_mk.mp hβ)).not_ge hβx₁
        let ι_x : Set.Iio x.val ↪o Set.Iio β.val := subIioEmb ι x.property.out.le fun y ↦ by
          by_contra hge
          exact wellFounded_lt.not_lt_min P ⟨y.property.out.trans x.property.out, not_lt.mp hge⟩
              y.property.out
        have hcomp : BipartiteGraph.restrictLe (f ∘ ι) x.property.out.le =
            BipartiteGraph.restrictLe f β.property.out.le ∘ ι_x := by ext y; rfl
        have h_inl' : ∀ ξ : Set.Iio β.val,
            (∃ s : S, BipartiteGraph.restrictLe f β.property.out.le ξ = Sum.inl s) →
            ξ ∈ Set.range ι_x := fun ξ hs ↦ by
          obtain ⟨y, hy⟩ := h_inl ⟨ξ.val, ξ.property.out.trans β.property.out⟩ hs
          have hyx : y < x := by
            rw [← ι.lt_iff_lt]
            refine Subtype.mk_lt_mk.mpr ?_
            exact (congrArg (Subtype.val : Set.Iio θ → _) hy) ▸ ξ.property.out.trans_le hβx₁
          exact ⟨⟨y.val, Subtype.mk_lt_mk.mp hyx⟩,
            Subtype.ext (congrArg (Subtype.val : Set.Iio θ → _) hy)⟩
        exact (iInf₂_le x hx₀x).trans
          (hcomp ▸ ih β.val β.property.out
              (BipartiteGraph.restrictLe f β.property.out.le) ι_x h_inl')

private noncomputable def concatStr {X : Type*} {α β : Ordinal.{u}}
    (f : Set.Iio α → X) (g : Set.Iio β → X) : Set.Iio (α + β) → X :=
  fun ξ ↦ by
    classical
    exact if h : ξ.val < α then f ⟨ξ.val, h⟩
      else g ⟨ξ.val - α, (Ordinal.sub_lt_of_le (not_lt.mp h)).mpr ξ.property.out⟩

private lemma concatStr_apply_lt {X : Type*} {α β : Ordinal.{u}}
    (f : Set.Iio α → X) (g : Set.Iio β → X) {ξ : Set.Iio (α + β)} (h : ξ.val < α) :
    concatStr f g ξ = f ⟨ξ.val, h⟩ := by
  classical
  dsimp only [concatStr]
  simp only [h, ↓reduceDIte]

private lemma concatStr_apply_not_lt {X : Type*} {α β : Ordinal.{u}}
    (f : Set.Iio α → X) (g : Set.Iio β → X) {ξ : Set.Iio (α + β)} (h : ¬ ξ.val < α) :
    concatStr f g ξ = g ⟨ξ.val - α, (Ordinal.sub_lt_of_le (not_lt.mp h)).mpr ξ.property.out⟩ := by
  classical
  dsimp only [concatStr]
  simp only [h, ↓reduceDIte]

private lemma concatStr_apply_add {X : Type*} {α β : Ordinal.{u}}
    (f : Set.Iio α → X) (g : Set.Iio β → X) (η : Set.Iio β) :
    concatStr f g ⟨α + η.val, (add_lt_add_iff_left α).mpr η.property.out⟩ = g η := by
  rw [concatStr_apply_not_lt f g (not_lt_of_ge le_self_add)]
  congr 1; ext; exact Ordinal.add_sub_cancel α η.val

private lemma injective_concatStr {X : Type*} {α β : Ordinal.{u}}
    {f : Set.Iio α → X} {g : Set.Iio β → X}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hdisj : ∀ ξ η, f ξ ≠ g η) :
    Function.Injective (concatStr f g) := by
  intro ξ₁ ξ₂ hEq
  by_cases h₁ : ξ₁.val < α <;> by_cases h₂ : ξ₂.val < α
  · rw [concatStr_apply_lt f g h₁, concatStr_apply_lt f g h₂] at hEq
    exact Subtype.ext (Subtype.mk.inj (hf hEq))
  · rw [concatStr_apply_lt f g h₁, concatStr_apply_not_lt f g h₂] at hEq
    exact False.elim (hdisj _ _ hEq)
  · rw [concatStr_apply_not_lt f g h₁, concatStr_apply_lt f g h₂] at hEq
    exact False.elim (hdisj _ _ hEq.symm)
  · rw [concatStr_apply_not_lt f g h₁, concatStr_apply_not_lt f g h₂] at hEq
    exact Subtype.ext (by
      rw [← Ordinal.add_sub_cancel_of_le (not_lt.mp h₁),
        ← Ordinal.add_sub_cancel_of_le (not_lt.mp h₂), Subtype.mk.inj (hg hEq)])

private noncomputable def ordToNatLt {n : ℕ} {ξ : Ordinal.{u}} (hξ : ξ < (n : Ordinal.{u})) :
    {k : ℕ // (k : Ordinal.{u}) = ξ ∧ k < n} := by
  classical
  have hex := Ordinal.lt_omega0.mp (hξ.trans (Ordinal.natCast_lt_omega0 n))
  exact ⟨hex.choose, hex.choose_spec.symm, Nat.cast_lt.mp (hex.choose_spec ▸ hξ)⟩

private noncomputable def iioNatCastEquiv (n : ℕ) : Set.Iio (n : Ordinal.{u}) ≃o Fin n where
  toFun ξ := ⟨(ordToNatLt ξ.property.out).val, (ordToNatLt ξ.property.out).property.2⟩
  invFun i := ⟨(i.val : Ordinal.{u}), Set.mem_Iio.mpr (Nat.cast_lt.mpr i.isLt)⟩
  left_inv ξ := Subtype.ext (ordToNatLt ξ.property.out).property.1
  right_inv i :=
    Fin.ext (Nat.cast_inj.mp (ordToNatLt (Nat.cast_lt.mpr i.isLt)).property.1)
  map_rel_iff' {ξ₁ ξ₂} := by
    change (ordToNatLt ξ₁.property.out).val ≤ (ordToNatLt ξ₂.property.out).val ↔ ξ₁.val ≤ ξ₂.val
    rw [← Nat.cast_le (α := Ordinal.{u}), (ordToNatLt ξ₁.property.out).property.1,
      (ordToNatLt ξ₂.property.out).property.1]

private lemma ord_coe_iioNatCastEquiv {n : ℕ} (ξ : Set.Iio (n : Ordinal.{u})) :
    ((iioNatCastEquiv n ξ).val : Ordinal.{u}) = ξ.val := by
  dsimp only [iioNatCastEquiv]
  exact (ordToNatLt ξ.property.out).property.1

private noncomputable def finToStr {X : Type*} {n : ℕ} (v : Fin n → X) :
    Set.Iio (n : Ordinal.{u}) → X :=
  fun ξ ↦ v (iioNatCastEquiv n ξ)

private lemma finToStr_apply_cast {X : Type*} {n : ℕ} (v : Fin n → X) (i : Fin n) :
    finToStr v ⟨(i.val : Ordinal.{u}), Set.mem_Iio.mpr (Nat.cast_lt.mpr i.isLt)⟩ = v i := by
  dsimp only [finToStr]
  exact congrArg v (Fin.ext (Nat.cast_inj.mp (ord_coe_iioNatCastEquiv
    ⟨(i.val : Ordinal.{u}), Set.mem_Iio.mpr (Nat.cast_lt.mpr i.isLt)⟩)))

private lemma injective_finToStr {X : Type*} {n : ℕ} {v : Fin n → X}
    (hv : Function.Injective v) : Function.Injective (finToStr.{u} v) :=
  hv.comp (iioNatCastEquiv n).injective

private lemma mu_concatStr_finToStr {S T : Type*} {θ : Ordinal.{u}}
    (f : Set.Iio θ → S ⊕ T) :
    ∀ (n : ℕ) (v : Fin n → S ⊕ T),
      BipartiteGraph.mu (concatStr f (finToStr v)) =
        BipartiteGraph.mu f +
          ((((Finset.univ.filter fun i ↦ (v i).isRight).card : ℤ) -
            ((Finset.univ.filter fun i ↦ (v i).isLeft).card : ℤ) : ℤ) : EInt) := by
  intro n
  induction n with
  | zero =>
    intro v
    have hθ0 : θ = θ + ((0 : ℕ) : Ordinal.{u}) := by simp
    let e := iioEqIso hθ0
    have hcomp : concatStr f (finToStr v) ∘ e = f := by
      ext ξ
      simp only [Function.comp_apply, e, iioEqIso]
      exact concatStr_apply_lt _ _ ξ.property.out
    rw [← BipartiteGraph.mu_comp_orderIso _ e, hcomp, Finset.filter_eq_empty_iff.mpr (by simp),
      Finset.filter_eq_empty_iff.mpr (by simp), Finset.card_empty]
    change BipartiteGraph.mu f = BipartiteGraph.mu f + ((0 : ℤ) : EInt)
    rw [eint_add_comm]
    induction BipartiteGraph.mu f using WithBotTop.rec with
    | bot => rfl
    | coe z => change ((z : ℤ) : EInt) = ((0 + z : ℤ) : EInt); congr 1; omega
    | top => rfl
  | succ k ih =>
    intro v
    have hord : θ + ((k + 1 : ℕ) : Ordinal.{u}) = (θ + (k : Ordinal.{u})) + 1 := by
      rw [Nat.cast_add_one, add_assoc]
    let e := iioEqIso hord.symm
    let v' : Fin k → S ⊕ T := fun i ↦ v i.castSucc
    have hrest :
        BipartiteGraph.restrictLe (concatStr f (finToStr v) ∘ e)
            (lt_add_one (θ + (k : Ordinal.{u}))).le =
          concatStr f (finToStr v') := by
      ext ξ
      rw [BipartiteGraph.restrictLe_apply, Function.comp_apply]
      have he : e ⟨ξ.val, lt_of_lt_of_le ξ.property.out (lt_add_one _).le⟩ =
          ⟨ξ.val, hord ▸ lt_of_lt_of_le ξ.property.out (lt_add_one _).le⟩ := rfl
      rw [he]
      by_cases hξ : ξ.val < θ
      · have hξ' : (⟨ξ.val, hord ▸ lt_of_lt_of_le ξ.property.out (lt_add_one _).le⟩ :
            Set.Iio (θ + ((k + 1 : ℕ) : Ordinal.{u}))).val < θ := hξ
        rw [concatStr_apply_lt f (finToStr v) hξ', concatStr_apply_lt f (finToStr v') hξ]
      · have hξ' : ¬ (⟨ξ.val, hord ▸ lt_of_lt_of_le ξ.property.out (lt_add_one _).le⟩ :
            Set.Iio (θ + ((k + 1 : ℕ) : Ordinal.{u}))).val < θ := hξ
        rw [concatStr_apply_not_lt f (finToStr v) hξ', concatStr_apply_not_lt f (finToStr v') hξ]
        dsimp only [finToStr, v']
        refine congrArg v (Fin.ext ?_)
        exact Nat.cast_inj.mp
          ((ord_coe_iioNatCastEquiv _).trans (ord_coe_iioNatCastEquiv _).symm)
    have hlast :
        (concatStr f (finToStr v) ∘ e) ⟨θ + (k : Ordinal.{u}),
            lt_add_one (θ + (k : Ordinal.{u}))⟩ =
          v (Fin.last k) := by
      have he_last :
          e ⟨θ + (k : Ordinal.{u}), Set.mem_Iio.mpr (lt_add_one (θ + (k : Ordinal.{u})))⟩ =
            ⟨θ + (k : Ordinal.{u}), Set.mem_Iio.mpr
              ((add_lt_add_iff_left θ).mpr (Nat.cast_lt.mpr (Nat.lt_succ_self k)))⟩ := rfl
      rw [Function.comp_apply, he_last,
        concatStr_apply_add f (finToStr v)
          ⟨(k : Ordinal.{u}), Set.mem_Iio.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self k))⟩]
      exact finToStr_apply_cast v (Fin.last k)
    have hR : (Finset.univ.filter fun i : Fin (k + 1) ↦ (v i).isRight).card =
        (Finset.univ.filter fun i : Fin k ↦ (v' i).isRight).card +
          if (v (Fin.last k)).isRight then 1 else 0 := by
      simp only [Finset.card_filter, Fin.sum_univ_castSucc, v']
    have hL : (Finset.univ.filter fun i : Fin (k + 1) ↦ (v i).isLeft).card =
        (Finset.univ.filter fun i : Fin k ↦ (v' i).isLeft).card +
          if (v (Fin.last k)).isLeft then 1 else 0 := by
      simp only [Finset.card_filter, Fin.sum_univ_castSucc, v']
    rw [← BipartiteGraph.mu_comp_orderIso _ e]
    rcases hvlast : v (Fin.last k) with s | t
    · rw [BipartiteGraph.mu_add_one_inl (hlast.trans hvlast), hrest, ih v', eint_add_assoc,
        eint_coe_add, hR, hL]
      congr 2
      simp [hvlast, Sum.isLeft, Sum.isRight]
      omega
    · rw [BipartiteGraph.mu_add_one_inr (hlast.trans hvlast), hrest, ih v', eint_add_assoc,
        eint_coe_add, hR, hL]
      congr 2
      simp [hvlast, Sum.isLeft, Sum.isRight]
      omega

private lemma mu_concatStr_finToStr_inr {S T : Type*} {θ : Ordinal.{u}}
    (f : Set.Iio θ → S ⊕ T) {n : ℕ} (v : Fin n → T) :
    BipartiteGraph.mu (concatStr f (finToStr fun i ↦ Sum.inr (v i))) =
      BipartiteGraph.mu f + ((n : ℤ) : EInt) := by
  rw [mu_concatStr_finToStr f n]
  simp

private lemma mu_concatStr_finToStr_inl {S T : Type*} {θ : Ordinal.{u}}
    (f : Set.Iio θ → S ⊕ T) {n : ℕ} (v : Fin n → S) :
    BipartiteGraph.mu (concatStr f (finToStr fun i ↦ Sum.inl (v i))) =
      BipartiteGraph.mu f + ((-(n : ℤ) : ℤ) : EInt) := by
  rw [mu_concatStr_finToStr f n]
  simp

private lemma ncard_topRange_fin {S T : Type*} {n : ℕ} {v : Fin n → S ⊕ T}
    (hv : Function.Injective v) :
    (BipartiteGraph.topRange v).ncard = (Finset.univ.filter fun i ↦ (v i).isLeft).card := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter fun i ↦ (v i).isLeft
  have himg : Sum.inl '' BipartiteGraph.topRange v = v '' (A : Set (Fin n)) := by
    ext x
    constructor
    · rintro ⟨s, ⟨i, hi⟩, rfl⟩
      exact ⟨i, by simp [A, hi], hi⟩
    · rintro ⟨i, hi, rfl⟩
      rcases hvi : v i with s | t
      · exact ⟨s, ⟨i, hvi⟩, rfl⟩
      · simp [A, hvi] at hi
  rw [← Set.ncard_image_of_injective _ Sum.inl_injective, himg,
    Set.ncard_image_of_injective _ hv, Set.ncard_coe_finset]

private lemma ncard_botRange_fin {S T : Type*} {n : ℕ} {v : Fin n → S ⊕ T}
    (hv : Function.Injective v) :
    (BipartiteGraph.botRange v).ncard = (Finset.univ.filter fun i ↦ (v i).isRight).card := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter fun i ↦ (v i).isRight
  have himg : Sum.inr '' BipartiteGraph.botRange v = v '' (A : Set (Fin n)) := by
    ext x
    constructor
    · rintro ⟨t, ⟨i, hi⟩, rfl⟩
      exact ⟨i, by simp [A, hi], hi⟩
    · rintro ⟨i, hi, rfl⟩
      rcases hvi : v i with s | t
      · simp [A, hvi] at hi
      · exact ⟨t, ⟨i, hvi⟩, rfl⟩
  rw [← Set.ncard_image_of_injective _ Sum.inr_injective, himg,
    Set.ncard_image_of_injective _ hv, Set.ncard_coe_finset]

private lemma isSuccLimit_add_natCast_lt {lam : Ordinal.{u}} (hlam : Order.IsSuccLimit lam)
    {δ : Ordinal.{u}} (hδ : δ < lam) : ∀ n : ℕ, δ + (n : Ordinal.{u}) < lam := by
  intro n
  induction n with
  | zero => simpa using hδ
  | succ k ih =>
    rw [Nat.cast_add_one, ← add_assoc]
    exact hlam.add_one_lt ih

private lemma exists_lt_limit_subset_botRange {S T : Type*} {α lam : Ordinal.{u}}
    (hlam : Order.IsSuccLimit lam) (hlam_le : lam ≤ α) (f : Set.Iio α → S ⊕ T)
    {U : Set T} (hU_fin : U.Finite)
    (hU_sub : U ⊆ BipartiteGraph.botRange (BipartiteGraph.restrictLe f hlam_le)) :
    ∃ (η : Ordinal.{u}) (hη : η < lam),
      U ⊆ BipartiteGraph.botRange (BipartiteGraph.restrictLe f (hη.le.trans hlam_le)) := by
  refine Set.Finite.induction_on (motive := fun V _ ↦
    V ⊆ BipartiteGraph.botRange (BipartiteGraph.restrictLe f hlam_le) →
    ∃ (η : Ordinal.{u}) (hη : η < lam),
      V ⊆ BipartiteGraph.botRange (BipartiteGraph.restrictLe f (hη.le.trans hlam_le)))
    U hU_fin (fun _ ↦ ⟨0, hlam.bot_lt, by simp⟩) (fun {t V} _ _ ihV hsub ↦ ?_) hU_sub
  obtain ⟨η₁, hη₁, hV⟩ := ihV ((Set.subset_insert t V).trans hsub)
  obtain ⟨ξ, hξ⟩ := hsub (Set.mem_insert t V)
  let η₂ : Ordinal.{u} := ξ.val + 1
  have hη₂ : η₂ < lam := hlam.add_one_lt ξ.property.out
  refine ⟨max η₁ η₂, max_lt hη₁ hη₂, Set.insert_subset ?_ ?_⟩
  · exact ⟨⟨ξ.val, lt_of_lt_of_le (lt_add_one ξ.val) (le_max_right η₁ η₂)⟩, hξ⟩
  · exact hV.trans fun _ ⟨ζ, hζ⟩ ↦
      ⟨⟨ζ.val, lt_of_lt_of_le ζ.property.out (le_max_left η₁ η₂)⟩, hζ⟩

private noncomputable def filterPrefixEmb (δ : Ordinal.{u}) (P : Set.Iio δ → Prop) :
    Σ' (δ' : Ordinal.{u}) (ι : Set.Iio δ' ↪o Set.Iio δ),
      δ' ≤ δ ∧ (∀ η, P (ι η)) ∧ (∀ ξ, P ξ → ξ ∈ Set.range ι) :=
  let J : Set δ.ToType := {u | P (Ordinal.ToType.mk.symm u)}
  let δ' : Ordinal.{u} := typeLT J
  let eJ : Set.Iio δ' ≃o J := OrderIso.ofRelIsoLT (@Ordinal.enum J (· < ·) inferInstance)
  let ι : Set.Iio δ' ↪o Set.Iio δ :=
    (eJ.toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ J))).trans
      Ordinal.ToType.mk.symm.toOrderEmbedding
  ⟨δ', ι, (Ordinal.type_set_le J).trans_eq (Ordinal.type_toType δ),
    fun η ↦ by
      have h : (eJ η).val ∈ J := (eJ η).property
      dsimp only [J] at h
      exact h,
    fun ξ hξ ↦ ⟨eJ.symm ⟨Ordinal.ToType.mk ξ, by simpa [J] using hξ⟩, by
      simp [ι, eJ.apply_symm_apply]⟩⟩

end MarginLemmas

/-! ### 3. Disjoint Full-Ground Case via Hall and Wojciechowski -/

section DisjointFullGround

private lemma exists_bot_to_top_inj_of_disjoint {β : Type*} {M : Matroid β} [M.Finitary]
    {B₀ B₁ : Set β} (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁) (hdj : Disjoint B₀ B₁) :
    ∃ ψ : B₁ → B₀, Function.Injective ψ ∧
      ∀ y : B₁, (baseExchangeGraph M B₀ B₁).Adj (ψ y) y := by
  classical
  let G := baseExchangeGraph M B₀ B₁
  have hfin : ∀ y : B₁, (G.botNeighborSet y).Finite := fun y ↦
    baseExchangeGraph_botNeighborSet_finite hB₀ (hB₁.subset_ground y.property)
  let t : B₁ → Finset B₀ := fun y ↦ (hfin y).toFinset
  have hHall : ∀ s : Finset B₁, s.card ≤ (s.biUnion t).card := by
    intro s
    let Ys : Set β := Subtype.val '' (s : Set B₁)
    let Xs : Set β := Subtype.val '' ((s.biUnion t : Finset B₀) : Set B₀)
    have hYs_ind : M.Indep Ys := hB₁.indep.subset (by rintro _ ⟨y, _, rfl⟩; exact y.property)
    have hYs_cl : Ys ⊆ M.closure Xs := by
      rintro _ ⟨y, hy_s, rfl⟩
      have hyE : y.val ∈ M.E := hB₁.subset_ground y.property
      have hyB₀ : y.val ∉ B₀ := Set.disjoint_left.mp hdj.symm y.property
      have hC : M.IsCircuit (M.fundCircuit y.val B₀) := hB₀.fundCircuit_isCircuit hyE hyB₀
      have hsub : M.fundCircuit y.val B₀ \ {y.val} ⊆ Xs := by
        intro z ⟨hzC, hzy⟩
        have hzB₀ : z ∈ B₀ :=
          (M.fundCircuit_subset_insert y.val B₀ hzC).elim (fun h ↦ False.elim (hzy h)) id
        have hadj : G.Adj ⟨z, hzB₀⟩ y :=
          (baseExchangeGraph_adj_iff_mem_fundCircuit hB₀ hyE).mpr hzC
        refine ⟨⟨z, hzB₀⟩, ?_, rfl⟩
        rw [Finset.mem_coe, Finset.mem_biUnion]
        exact ⟨y, hy_s, (hfin y).mem_toFinset.mpr hadj⟩
      exact M.closure_subset_closure hsub
        (hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit y.val B₀))
    have hcard_le : (s.card : ℕ∞) ≤ ((s.biUnion t).card : ℕ∞) := by
      calc (s.card : ℕ∞)
          = (s : Set B₁).encard := (Set.encard_coe_eq_coe_finsetCard s).symm
        _ = Ys.encard := (Subtype.val_injective.encard_image _).symm
        _ = M.eRk Ys := hYs_ind.eRk_eq_encard.symm
        _ ≤ M.eRk (M.closure Xs) := M.eRk_mono hYs_cl
        _ = M.eRk Xs := M.eRk_closure_eq Xs
        _ ≤ Xs.encard := M.eRk_le_encard Xs
        _ = ((s.biUnion t : Finset B₀) : Set B₀).encard := Subtype.val_injective.encard_image _
        _ = ((s.biUnion t).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    exact Nat.cast_le.mp hcard_le
  obtain ⟨ψ, hψ_inj, hψ_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  exact ⟨ψ, hψ_inj, fun y ↦ (hfin y).mem_toFinset.mp (hψ_mem y)⟩

private lemma sdiff_botRange_subset_closure_sdiff_topRange {β : Type*} {M : Matroid β}
    {B₀ B₁ : Set β} (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁) (hdj : Disjoint B₀ B₁)
    {α : Ordinal.{u}} {f : Set.Iio α → B₀ ⊕ B₁}
    (hf_sat : (baseExchangeGraph M B₀ B₁).IsSaturated f) :
    B₁ \ (Subtype.val '' BipartiteGraph.botRange f) ⊆
      M.closure (B₀ \ (Subtype.val '' BipartiteGraph.topRange f)) := by
  intro y ⟨hyB₁, hyT⟩
  have hyE : y ∈ M.E := hB₁.subset_ground hyB₁
  have hyB₀ : y ∉ B₀ := Set.disjoint_left.mp hdj.symm hyB₁
  have hC : M.IsCircuit (M.fundCircuit y B₀) := hB₀.fundCircuit_isCircuit hyE hyB₀
  refine M.closure_subset_closure ?_
    (hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit y B₀))
  intro x ⟨hxC, hxy⟩
  have hxB₀ : x ∈ B₀ :=
    (M.fundCircuit_subset_insert y B₀ hxC).elim (fun h ↦ False.elim (hxy h)) id
  refine ⟨hxB₀, ?_⟩
  rintro ⟨x', hx'_top, rfl⟩
  have hadj : (baseExchangeGraph M B₀ B₁).Adj x' ⟨y, hyB₁⟩ :=
    (baseExchangeGraph_adj_iff_mem_fundCircuit hB₀ hyE).mpr hxC
  exact hyT ⟨⟨y, hyB₁⟩, hf_sat.topNeighborSet_subset_botRange hx'_top hadj, rfl⟩

private lemma contract_sdiff_isBase_and_spanning {β : Type*} {M : Matroid β}
    {B₀ B₁ S T : Set β} (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁) (hdj : Disjoint B₀ B₁)
    (hS : S ⊆ B₀) (hT : T ⊆ B₁) (hcl : B₁ \ T ⊆ M.closure (T ∪ (B₀ \ S))) :
    (M ／ (B₀ \ S)).IsBase S ∧ (M ／ (B₀ \ S)).Spanning T := by
  let R := B₀ \ S
  have hR_ind : M.Indep R := hB₀.indep.subset sdiff_subset
  have hS_base : (M ／ R).IsBase S := by
    rw [hR_ind.contract_isBase_iff]
    refine ⟨?_, disjoint_sdiff_right⟩
    rwa [union_sdiff_cancel hS]
  have hT_span : (M ／ R).Spanning T := by
    rw [M.contract_spanning_iff hR_ind.subset_ground]
    refine ⟨⟨?_, union_subset (hT.trans hB₁.subset_ground) hR_ind.subset_ground⟩,
      hdj.symm.mono hT sdiff_subset⟩
    refine (M.closure_subset_ground _).antisymm ?_
    have hB₁_cl : B₁ ⊆ M.closure (T ∪ R) := by
      intro b hb
      by_cases hbT : b ∈ T
      · exact M.mem_closure_of_mem' (Or.inl hbT) (hB₁.subset_ground hb)
      · exact hcl ⟨hb, hbT⟩
    rw [← hB₁.closure_eq]
    exact M.closure_subset_closure_of_subset_closure hB₁_cl
  exact ⟨hS_base, hT_span⟩

private lemma minor_baseExchangeGraph_setup {β : Type*} {M : Matroid β}
    {B₀ B₁ B₀' B₁' : Set β} (hB₀ : M.IsBase B₀) (hdj : Disjoint B₀ B₁)
    (hB₀' : B₀' ⊆ B₀) (hB₁' : B₁' ⊆ B₁)
    (hB₀'_N : (M ／ (B₀ \ B₀')).IsBase B₀') (hB₁'_N : (M ／ (B₀ \ B₀')).IsBase B₁') :
    let N' := (M ／ (B₀ \ B₀')) ↾ (B₀' ∪ B₁')
    N'.IsBase B₀' ∧ N'.IsBase B₁' ∧
      ∀ (x : B₀') (y : B₁'),
        (baseExchangeGraph N' B₀' B₁').Adj x y ↔
          (baseExchangeGraph M B₀ B₁).Adj ⟨x.val, hB₀' x.property⟩ ⟨y.val, hB₁' y.property⟩ := by
  let R := B₀ \ B₀'
  let N := M ／ R
  let N' := N ↾ (B₀' ∪ B₁')
  have hN_span : N.Spanning (B₀' ∪ B₁') :=
    hB₀'_N.spanning_of_superset subset_union_left
      (union_subset hB₀'_N.subset_ground hB₁'_N.subset_ground)
  refine ⟨hN_span.isBase_restrict_iff.mpr ⟨hB₀'_N, subset_union_left⟩,
    hN_span.isBase_restrict_iff.mpr ⟨hB₁'_N, subset_union_right⟩, fun x y ↦ ?_⟩
  rw [baseExchangeGraph_adj, baseExchangeGraph_adj, hN_span.isBase_restrict_iff,
    and_iff_left (insert_subset (Or.inr y.property) (sdiff_subset.trans subset_union_left)),
    (hB₀.indep.subset sdiff_subset).contract_isBase_iff]
  have hdj_ins : Disjoint (insert y.val (B₀' \ {x.val})) R := by
    rw [disjoint_insert_left]
    exact ⟨Set.disjoint_left.mp hdj.symm (hB₁' y.property) ∘ fun h ↦ h.1,
      disjoint_sdiff_right.mono_left sdiff_subset⟩
  rw [and_iff_left hdj_ins]
  have hunion : insert y.val (B₀' \ {x.val}) ∪ R = insert y.val (B₀ \ {x.val}) := by
    ext z
    simp only [mem_union, mem_insert_iff, mem_sdiff, mem_singleton_iff, R]
    by_cases hzx : z = x.val
    · subst hzx
      have hxB' : x.val ∈ B₀' := x.property
      have hxy : x.val ≠ y.val :=
          fun h ↦ Set.disjoint_left.mp hdj (hB₀' x.property) (h ▸ hB₁' y.property)
      exact iff_of_false (by tauto) (by tauto)
    · constructor
      · rintro ((rfl | ⟨hz, _⟩) | ⟨hz, _⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hB₀' hz, hzx⟩
        · exact Or.inr ⟨hz, hzx⟩
      · rintro (rfl | ⟨hz, _⟩)
        · exact Or.inl (Or.inl rfl)
        · by_cases hz' : z ∈ B₀'
          · exact Or.inl (Or.inr ⟨hz', hzx⟩)
          · exact Or.inr ⟨hz, hz'⟩
  rw [hunion]

private lemma baseExchangeGraph_mu_nonneg_aux :
    ∀ α : Ordinal.{u},
      ∀ {β : Type u} {M : Matroid β} [M.Finitary] {B₀ B₁ : Set β},
        M.IsBase B₀ → M.IsBase B₁ → Disjoint B₀ B₁ → B₀ ∪ B₁ = M.E →
        ∀ (f : Set.Iio α → B₀ ⊕ B₁),
          Function.Injective f → (baseExchangeGraph M B₀ B₁).IsSaturated f →
          0 ≤ BipartiteGraph.mu f := by
  intro α
  refine (@wellFounded_lt Ordinal.{u} _ _).induction (C := fun α : Ordinal.{u} ↦
    ∀ {β : Type u} {M : Matroid β} [M.Finitary] {B₀ B₁ : Set β},
      M.IsBase B₀ → M.IsBase B₁ → Disjoint B₀ B₁ → B₀ ∪ B₁ = M.E →
      ∀ (f : Set.Iio α → B₀ ⊕ B₁),
        Function.Injective f → (baseExchangeGraph M B₀ B₁).IsSaturated f →
        0 ≤ BipartiteGraph.mu f) α fun α ih ↦ ?_
  intro β M _ B₀ B₁ hB₀ hB₁ hdj hE f hf_inj hf_sat
  rcases lt_or_ge α Ordinal.omega0 with hlt_ω | hω_le
  · let S_f : Set β := Subtype.val '' BipartiteGraph.topRange f
    let T_f : Set β := Subtype.val '' BipartiteGraph.botRange f
    have hS_sub : S_f ⊆ B₀ := by rintro _ ⟨x, _, rfl⟩; exact x.property
    have hT_sub : T_f ⊆ B₁ := by rintro _ ⟨y, _, rfl⟩; exact y.property
    have hfin_top := BipartiteGraph.finite_topRange_of_lt_omega0 hlt_ω f
    have hfin_bot := BipartiteGraph.finite_botRange_of_lt_omega0 hlt_ω f
    obtain ⟨hS_base, hT_span⟩ := contract_sdiff_isBase_and_spanning hB₀ hB₁ hdj hS_sub hT_sub
      ((sdiff_botRange_subset_closure_sdiff_topRange hB₀ hB₁ hdj hf_sat).trans
        (M.closure_subset_closure subset_union_right))
    obtain ⟨B₁', hB₁', hB₁'T⟩ := hT_span.exists_isBase_subset
    have hcard : S_f.encard ≤ T_f.encard :=
      (hS_base.encard_eq_encard_of_isBase hB₁').symm ▸ encard_mono hB₁'T
    have hncard : (BipartiteGraph.topRange f).ncard ≤ (BipartiteGraph.botRange f).ncard := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective,
        ← Set.ncard_image_of_injective _ Subtype.val_injective]
      rw [← (hfin_bot.image Subtype.val).cast_ncard_eq,
        ← (hfin_top.image Subtype.val).cast_ncard_eq] at hcard
      exact Nat.cast_le.mp hcard
    rw [BipartiteGraph.mu_eq_ncard_sub_of_lt_omega0 hlt_ω hf_inj]
    change ((0 : ℤ) : EInt) ≤ _
    rw [WithBotTop.coe_le_coe]
    omega
  · by_contra hnot_nn
    have hmu_neg : BipartiteGraph.mu f < 0 := lt_of_not_ge hnot_nn
    let lam : Ordinal.{u} := Ordinal.omega0 * (α / Ordinal.omega0)
    have hdiv_ne : α / Ordinal.omega0 ≠ 0 := fun h0 ↦
      (by
        rw [← Ordinal.div_add_mod α Ordinal.omega0, h0, mul_zero, zero_add]
        exact Ordinal.mod_lt α Ordinal.omega0_ne_zero : α < Ordinal.omega0).not_ge hω_le
    have hlam : Order.IsSuccLimit lam :=
      Ordinal.isSuccLimit_iff.mpr
        ⟨mul_ne_zero Ordinal.omega0_ne_zero hdiv_ne,
          Ordinal.isSuccPrelimit_iff_omega0_dvd.mpr ⟨α / Ordinal.omega0, rfl⟩⟩
    obtain ⟨k, hk_mod⟩ := Ordinal.lt_omega0.mp (Ordinal.mod_lt α Ordinal.omega0_ne_zero)
    have hα_eq : lam + (k : Ordinal.{u}) = α := by
      rw [← hk_mod]; exact Ordinal.div_add_mod α Ordinal.omega0
    have hlam_le : lam ≤ α := hα_eq ▸ le_self_add
    let f_lam := BipartiteGraph.restrictLe f hlam_le
    have hlam_lt : lam < α := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exfalso
        have hlam_eq : lam = α := by simpa using hα_eq
        have hα_lim : Order.IsSuccLimit α := hlam_eq ▸ hlam
        rw [BipartiteGraph.mu_limit_eq_iSup_iInf hα_lim f] at hmu_neg
        have h0_le : (0 : EInt) ≤
            ⨆ γ : Set.Iio α, ⨅ β ∈ Set.Ici γ,
              BipartiteGraph.mu (BipartiteGraph.restrictLe f β.property.out.le) :=
          le_iSup_of_le ⟨0, hα_lim.bot_lt⟩ (le_iInf₂ fun β _ ↦
            ih β.val β.property.out hB₀ hB₁ hdj hE (BipartiteGraph.restrictLe f β.property.out.le)
              (BipartiteGraph.injective_restrictLe hf_inj β.property.out.le)
              (hf_sat.restrictLe β.property.out.le))
        exact hmu_neg.not_ge h0_le
      · exact hα_eq ▸ lt_add_of_pos_right lam
          (pos_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hk_pos.ne'))
    have hfin_lam : ∀ θ : Set.Iio lam,
        0 ≤ BipartiteGraph.mu (BipartiteGraph.restrictLe f_lam θ.property.out.le) ∧
        BipartiteGraph.mu (BipartiteGraph.restrictLe f_lam θ.property.out.le) ≠ ⊤ := fun θ ↦ by
      have hnn : 0 ≤ BipartiteGraph.mu (BipartiteGraph.restrictLe f_lam θ.property.out.le) := by
        rw [BipartiteGraph.restrictLe_restrictLe]
        exact ih θ.val (θ.property.out.trans hlam_lt) hB₀ hB₁ hdj hE _
          (BipartiteGraph.injective_restrictLe hf_inj _) (hf_sat.restrictLe _)
      refine ⟨hnn, fun htop ↦ ?_⟩
      rw [BipartiteGraph.restrictLe_restrictLe] at htop
      exact (hmu_neg.trans_le le_top).ne
        (BipartiteGraph.mu_eq_top_of_restrictLe_eq_top (θ.property.out.le.trans hlam_le) htop)
    have hne_top_lam : BipartiteGraph.mu f_lam ≠ ⊤ := fun htop ↦
      (hmu_neg.trans_le le_top).ne
        (BipartiteGraph.mu_eq_top_of_restrictLe_eq_top hlam_le htop)
    obtain ⟨⟨m, hm_eq⟩, hcof⟩ :=
      BipartiteGraph.exists_lt_mu_restrictLe_eq_of_limit hlam hfin_lam hne_top_lam
    let tailIdx : Fin k → Set.Iio α := fun i ↦
      ⟨lam + i.val, hα_eq ▸ (add_lt_add_iff_left lam).mpr (Nat.cast_lt.mpr i.isLt)⟩
    let tail : Fin k → B₀ ⊕ B₁ := fun i ↦ f (tailIdx i)
    have htail_inj : Function.Injective tail := fun i j hEq ↦
      Fin.ext (Nat.cast_inj.mp (add_left_cancel (Subtype.mk.inj (hf_inj hEq))))
    have hf_concat : f ∘ iioEqIso hα_eq = concatStr f_lam (finToStr tail) := by
      ext ξ
      have hξ_coe : (iioEqIso hα_eq ξ).val = ξ.val := rfl
      rw [Function.comp_apply]
      by_cases hξ : ξ.val < lam
      · rw [concatStr_apply_lt f_lam (finToStr tail) hξ]
        exact congrArg f (Subtype.ext hξ_coe)
      · rw [concatStr_apply_not_lt f_lam (finToStr tail) hξ]
        dsimp only [finToStr, tail]
        refine congrArg f (Subtype.ext ?_)
        dsimp only [tailIdx]
        rw [hξ_coe, ord_coe_iioNatCastEquiv, Ordinal.add_sub_cancel_of_le (not_lt.mp hξ)]
    let topCount := (Finset.univ.filter fun i : Fin k ↦ (tail i).isLeft).card
    let botCount := (Finset.univ.filter fun i : Fin k ↦ (tail i).isRight).card
    have hmu_f_formula : BipartiteGraph.mu f =
        ((((m : ℤ) + (botCount : ℤ) - (topCount : ℤ) : ℤ) : EInt)) := by
      rw [← BipartiteGraph.mu_comp_orderIso f (iioEqIso hα_eq), hf_concat,
        mu_concatStr_finToStr, hm_eq, eint_coe_add]
      congr 1; omega
    let S' : Set β := Subtype.val '' BipartiteGraph.topRange tail
    let T' : Set β := Subtype.val '' BipartiteGraph.botRange tail
    have hS'_fin : S'.Finite :=
      ((Set.finite_range tail).preimage Sum.inl_injective.injOn).image Subtype.val
    have hT'_fin : T'.Finite :=
      ((Set.finite_range tail).preimage Sum.inr_injective.injOn).image Subtype.val
    have hS'_card : S'.ncard = topCount := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, ncard_topRange_fin htail_inj]
    have hT'_card : T'.ncard = botCount := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, ncard_botRange_fin htail_inj]
    have hS'_sub_B₀ : S' ⊆ B₀ := by rintro _ ⟨x, _, rfl⟩; exact x.property
    have hT'_sub_B₁ : T' ⊆ B₁ := by rintro _ ⟨y, _, rfl⟩; exact y.property
    let S_all : Set β := Subtype.val '' BipartiteGraph.topRange f
    let T_all : Set β := Subtype.val '' BipartiteGraph.botRange f
    have hS'_sub_all : S' ⊆ S_all := by
      rintro _ ⟨x, ⟨i, hi⟩, rfl⟩; exact ⟨x, ⟨tailIdx i, hi⟩, rfl⟩
    have hT'_sub_all : T' ⊆ T_all := by
      rintro _ ⟨y, ⟨i, hi⟩, rfl⟩; exact ⟨y, ⟨tailIdx i, hi⟩, rfl⟩
    have hS'_closure : S' ⊆ M.closure ((B₀ \ S_all) ∪ T_all) := by
      have hB₁_cl : B₁ ⊆ M.closure ((B₀ \ S_all) ∪ T_all) := by
        intro b hb
        by_cases hbT : b ∈ T_all
        · exact M.mem_closure_of_mem' (Or.inr hbT) (hB₁.subset_ground hb)
        · exact M.closure_subset_closure subset_union_left
            (sdiff_botRange_subset_closure_sdiff_topRange hB₀ hB₁ hdj hf_sat ⟨hb, hbT⟩)
      exact (hS'_sub_B₀.trans hB₀.subset_ground).trans
        (hB₁.closure_eq ▸ M.closure_subset_closure_of_subset_closure hB₁_cl)
    obtain ⟨F, hF_sub, hF_fin, _, hS'_F⟩ :=
      exists_subset_finite_closure_of_subset_closure hS'_fin hS'_closure
    let F_T : Set β := F ∩ T_all
    have hS'_FT : S' ⊆ M.closure ((B₀ \ S_all) ∪ F_T) :=
      hS'_F.trans (M.closure_subset_closure fun z hz ↦
        (hF_sub hz).elim Or.inl fun hzT ↦ Or.inr ⟨hz, hzT⟩)
    have hFT_lam_pre_fin :
        ((Subtype.val : B₁ → β) ⁻¹'
          (F_T ∩ (Subtype.val '' BipartiteGraph.botRange f_lam))).Finite :=
      ((hF_fin.inter_of_left T_all).inter_of_left _).preimage Subtype.val_injective.injOn
    obtain ⟨η, hη, hFT_η⟩ := exists_lt_limit_subset_botRange hlam hlam_le f hFT_lam_pre_fin
      (fun y hy ↦ by
        obtain ⟨y', hy', hEq⟩ := hy.2
        exact Subtype.ext hEq ▸ hy')
    obtain ⟨δ, hδ, hηδ, hmu_δ⟩ := hcof η hη
    have hδ_le : δ ≤ α := hδ.le.trans hlam_le
    let f_δ := BipartiteGraph.restrictLe f hδ_le
    have hmu_δ' : BipartiteGraph.mu f_δ = ((m : ℤ) : EInt) := by rwa [← hm_eq]
    let S_δ : Set β := Subtype.val '' BipartiteGraph.topRange f_δ
    let T_δ : Set β := Subtype.val '' BipartiteGraph.botRange f_δ
    have hS_δ_sub : S_δ ⊆ B₀ := by rintro _ ⟨x, _, rfl⟩; exact x.property
    have hT_δ_sub : T_δ ⊆ B₁ := by rintro _ ⟨y, _, rfl⟩; exact y.property
    have hFT_δ : F_T ⊆ T_δ ∪ T' := by
      intro t ht
      obtain ⟨y, ⟨ξ, hξ⟩, rfl⟩ := ht.2
      by_cases hξ_lam : ξ.val < lam
      · left
        have hy_bot := hFT_η ⟨ht, ⟨y, ⟨⟨ξ.val, hξ_lam⟩, hξ⟩, rfl⟩⟩
        obtain ⟨ζ, hζ⟩ := hy_bot
        exact ⟨y, ⟨⟨ζ.val, lt_of_lt_of_le ζ.property.out hηδ⟩, hζ⟩, rfl⟩
      · right
        have hsub_lt : ξ.val - lam < (k : Ordinal.{u}) :=
          (Ordinal.sub_lt_of_le (not_lt.mp hξ_lam)).mpr (hα_eq.symm ▸ ξ.property.out)
        let i : Fin k := iioNatCastEquiv k ⟨ξ.val - lam, hsub_lt⟩
        have hξ_eq : (tailIdx i).val = ξ.val := by
          dsimp only [tailIdx, i]
          rw [ord_coe_iioNatCastEquiv, Ordinal.add_sub_cancel_of_le (not_lt.mp hξ_lam)]
        exact ⟨y, ⟨i, (congrArg f (Subtype.ext hξ_eq)).trans hξ⟩, rfl⟩
    let B₀' : Set β := S_δ ∪ S'
    let R : Set β := B₀ \ B₀'
    have hB₀'_sub : B₀' ⊆ B₀ := union_subset hS_δ_sub hS'_sub_B₀
    have hB₀'_sub_all : B₀' ⊆ S_all := union_subset
      (Set.image_mono (BipartiteGraph.topRange_restrictLe_subset f hδ_le)) hS'_sub_all
    have hS'_R : S' ⊆ M.closure (R ∪ (T_δ ∪ T')) :=
      hS'_FT.trans (M.closure_subset_closure (union_subset
        ((sdiff_subset_sdiff_right hB₀'_sub_all).trans subset_union_left)
        (hFT_δ.trans subset_union_right)))
    have hB₀_δ_cl : B₁ \ (T_δ ∪ T') ⊆ M.closure ((T_δ ∪ T') ∪ R) := by
      refine (sdiff_subset_sdiff_right subset_union_left).trans
        ((sdiff_botRange_subset_closure_sdiff_topRange hB₀ hB₁ hdj
          (hf_sat.restrictLe hδ_le)).trans (M.closure_subset_closure_of_subset_closure ?_))
      intro x ⟨hxB₀, hxSδ⟩
      by_cases hxS' : x ∈ S'
      · exact union_comm (T_δ ∪ T') R ▸ hS'_R hxS'
      · exact M.mem_closure_of_mem' (Or.inr ⟨hxB₀, fun h ↦ h.elim hxSδ hxS'⟩)
          (hB₀.subset_ground hxB₀)
    obtain ⟨hB₀'_N, hspan_N⟩ := contract_sdiff_isBase_and_spanning hB₀ hB₁ hdj hB₀'_sub
      (union_subset hT_δ_sub hT'_sub_B₁) hB₀_δ_cl
    obtain ⟨B₁', hB₁'_N, hB₁'_sub_T⟩ := hspan_N.exists_isBase_subset
    have hB₁'_sub : B₁' ⊆ B₁ := hB₁'_sub_T.trans (union_subset hT_δ_sub hT'_sub_B₁)
    let N' : Matroid β := (M ／ R) ↾ (B₀' ∪ B₁')
    have hN'_fin : N'.Finitary := inferInstance
    obtain ⟨hB₀'_N', hB₁'_N', hAdj_iff⟩ :=
      minor_baseExchangeGraph_setup hB₀ hdj hB₀'_sub hB₁'_sub hB₀'_N hB₁'_N
    have hdj' : Disjoint B₀' B₁' := hdj.mono hB₀'_sub hB₁'_sub
    let P : Set.Iio δ → Prop := fun ξ ↦
      match f_δ ξ with
      | Sum.inl _ => True
      | Sum.inr y => y.val ∈ B₁'
    obtain ⟨δ', ι, hδ'_le, hι_mem, hι_range⟩ := filterPrefixEmb δ P
    let g₀ : Set.Iio δ' → B₀' ⊕ B₁' := fun η ↦
      match h : f_δ (ι η) with
      | Sum.inl x => Sum.inl ⟨x.val, Or.inl ⟨x, ⟨ι η, h⟩, rfl⟩⟩
      | Sum.inr y => Sum.inr ⟨y.val, by simpa [P, h] using hι_mem η⟩
    have hg₀_lift : Sum.map (fun x : B₀' ↦ (⟨x.val, hB₀'_sub x.property⟩ : B₀))
        (fun y : B₁' ↦ (⟨y.val, hB₁'_sub y.property⟩ : B₁)) ∘ g₀ = f_δ ∘ ι := by
      ext η
      dsimp only [Function.comp_apply, g₀]
      split
      · next x h => exact (congrArg Sum.inl (Subtype.ext rfl)).trans h.symm
      · next y h => exact (congrArg Sum.inr (Subtype.ext rfl)).trans h.symm
    have hmu_g₀ : BipartiteGraph.mu g₀ ≤ ((m : ℤ) : EInt) := by
      have h_inl : ∀ ξ : Set.Iio δ, (∃ s : B₀, f_δ ξ = Sum.inl s) → ξ ∈ Set.range ι :=
        fun ξ ⟨s, hs⟩ ↦ hι_range ξ (by simp [P, hs])
      rw [← BipartiteGraph.mu_comp_sumMap (fun x : B₀' ↦ (⟨x.val, hB₀'_sub x.property⟩ : B₀))
        (fun y : B₁' ↦ (⟨y.val, hB₁'_sub y.property⟩ : B₁)) g₀, hg₀_lift, ← hmu_δ']
      exact mu_le_of_orderEmbedding_inl δ f_δ ι h_inl
    let T_extra : Set β := B₁' ∩ T'
    classical
    let T_extra_fin : Finset β := (hT'_fin.inter_of_right B₁').toFinset
    let S'_fin : Finset β := hS'_fin.toFinset
    let r : ℕ := T_extra_fin.card
    let s : ℕ := S'_fin.card
    let eT_fin : Fin r ≃ T_extra_fin := (Finset.equivFin T_extra_fin).symm
    let eS_fin : Fin s ≃ S'_fin := (Finset.equivFin S'_fin).symm
    let vT : Fin r → B₁' := fun i ↦
      ⟨(eT_fin i).val, ((hT'_fin.inter_of_right B₁').mem_toFinset.mp (eT_fin i).property).1⟩
    let vS : Fin s → B₀' := fun i ↦
      ⟨(eS_fin i).val, Or.inr (hS'_fin.mem_toFinset.mp (eS_fin i).property)⟩
    let g₁ := concatStr g₀ (finToStr fun i ↦ Sum.inr (vT i))
    let g := concatStr g₁ (finToStr fun i ↦ Sum.inl (vS i))
    have hlen_lt : (δ' + (r : Ordinal.{u})) + (s : Ordinal.{u}) < α :=
      (isSuccLimit_add_natCast_lt hlam
        (isSuccLimit_add_natCast_lt hlam (lt_of_le_of_lt hδ'_le hδ) r) s).trans_le hlam_le
    have hS_disj : Disjoint S_δ S' := by
      rw [Set.disjoint_left]
      rintro x ⟨x₁, ⟨ξ₁, hξ₁⟩, rfl⟩ ⟨x₂, ⟨i, hi⟩, hEq_x⟩
      have hEq : f ⟨ξ₁.val, lt_of_lt_of_le ξ₁.property.out hδ_le⟩ = f (tailIdx i) :=
        hξ₁.trans ((congrArg Sum.inl (Subtype.ext hEq_x.symm)).trans hi.symm)
      have hlt : ξ₁.val < (tailIdx i).val := lt_of_lt_of_le (ξ₁.property.out.trans hδ) le_self_add
      exact hlt.ne (Subtype.mk.inj (hf_inj hEq))
    have hT_disj : Disjoint T_δ T' := by
      rw [Set.disjoint_left]
      rintro y ⟨y₁, ⟨ξ₁, hξ₁⟩, rfl⟩ ⟨y₂, ⟨i, hi⟩, hEq_y⟩
      have hEq : f ⟨ξ₁.val, lt_of_lt_of_le ξ₁.property.out hδ_le⟩ = f (tailIdx i) :=
        hξ₁.trans ((congrArg Sum.inr (Subtype.ext hEq_y.symm)).trans hi.symm)
      have hlt : ξ₁.val < (tailIdx i).val := lt_of_lt_of_le (ξ₁.property.out.trans hδ) le_self_add
      exact hlt.ne (Subtype.mk.inj (hf_inj hEq))
    have hg₀_inj : Function.Injective g₀ := fun η₁ η₂ hEq ↦ by
      have hEq' : Sum.map (fun x : B₀' ↦ (⟨x.val, hB₀'_sub x.property⟩ : B₀))
          (fun y : B₁' ↦ (⟨y.val, hB₁'_sub y.property⟩ : B₁)) (g₀ η₁) =
          Sum.map (fun x : B₀' ↦ (⟨x.val, hB₀'_sub x.property⟩ : B₀))
          (fun y : B₁' ↦ (⟨y.val, hB₁'_sub y.property⟩ : B₁)) (g₀ η₂) := by rw [hEq]
      have h1 := congrFun hg₀_lift η₁
      have h2 := congrFun hg₀_lift η₂
      dsimp only [Function.comp_apply] at h1 h2
      rw [h1, h2] at hEq'
      exact ι.injective ((BipartiteGraph.injective_restrictLe hf_inj hδ_le) hEq')
    have hg₁_inj : Function.Injective g₁ := by
      refine injective_concatStr hg₀_inj (injective_finToStr fun i₁ i₂ h ↦
        eT_fin.injective (Subtype.ext (Subtype.mk.inj (Sum.inr.inj h)))) fun η ζ hEq ↦ ?_
      dsimp only [finToStr] at hEq
      have hv_mem : (vT (iioNatCastEquiv r ζ)).val ∈ T' :=
        ((hT'_fin.inter_of_right B₁').mem_toFinset.mp (eT_fin _).property).2
      dsimp only [g₀] at hEq
      split at hEq
      · cases hEq
      · next y h =>
          have hval : y.val = (vT (iioNatCastEquiv r ζ)).val :=
              congrArg Subtype.val (Sum.inr.inj hEq)
          exact Set.disjoint_left.mp hT_disj ⟨y, ⟨ι η, h⟩, rfl⟩ (hval ▸ hv_mem)
    have hg_inj : Function.Injective g := by
      refine injective_concatStr hg₁_inj (injective_finToStr fun i₁ i₂ h ↦
        eS_fin.injective (Subtype.ext (Subtype.mk.inj (Sum.inl.inj h)))) fun η ζ hEq ↦ ?_
      dsimp only [finToStr] at hEq
      have hv_mem : (vS (iioNatCastEquiv s ζ)).val ∈ S' :=
        hS'_fin.mem_toFinset.mp (eS_fin _).property
      dsimp only [g₁] at hEq
      by_cases hη : η.val < δ'
      · rw [concatStr_apply_lt _ _ hη] at hEq
        dsimp only [g₀] at hEq
        split at hEq
        · next x h =>
            have hval : x.val = (vS (iioNatCastEquiv s ζ)).val :=
              congrArg Subtype.val (Sum.inl.inj hEq)
            exact Set.disjoint_left.mp hS_disj ⟨x, ⟨ι ⟨η.val, hη⟩, h⟩, rfl⟩ (hval ▸ hv_mem)
        · cases hEq
      · rw [concatStr_apply_not_lt _ _ hη] at hEq
        simp [finToStr] at hEq
    have hg_sat : (baseExchangeGraph N' B₀' B₁').IsSaturated g := by
      rw [BipartiteGraph.isSaturated_def]
      intro ζ x hx y hy_adj
      have hy_adj_M := (hAdj_iff x y).mp hy_adj
      dsimp only [g] at hx
      by_cases hζ₁ : ζ.val < δ' + (r : Ordinal.{u})
      · rw [concatStr_apply_lt _ _ hζ₁] at hx
        dsimp only [g₁] at hx
        by_cases hζ₀ : ζ.val < δ'
        · rw [concatStr_apply_lt _ _ hζ₀] at hx
          dsimp only [g₀] at hx
          split at hx
          · next x₀ hfx =>
              have hx₀ : x₀.val = x.val := congrArg Subtype.val (Sum.inl.inj hx)
              have hxeq : (⟨x.val, hB₀'_sub x.property⟩ : B₀) = x₀ := Subtype.ext hx₀.symm
              have hf_sat_δ := (hf_sat.restrictLe hδ_le) (ι ⟨ζ.val, hζ₀⟩) x₀ hfx
                (hxeq ▸ hy_adj_M)
              obtain ⟨ξ₀, hξ₀⟩ := BipartiteGraph.mem_botRange_iff.mp hf_sat_δ
              rw [BipartiteGraph.restrictLe_apply] at hξ₀
              let ξ₀' : Set.Iio δ := ⟨ξ₀.val, ξ₀.property.out.trans (ι ⟨ζ.val, hζ₀⟩).property.out⟩
              have hPξ₀ : P ξ₀' := by
                have : f_δ ξ₀' = Sum.inr ⟨y.val, hB₁'_sub y.property⟩ := hξ₀
                simp [P, this]
              obtain ⟨η, hη⟩ := hι_range ξ₀' hPξ₀
              have hη_lt : η.val < ζ.val := by
                have hι_lt : ι η < ι ⟨ζ.val, hζ₀⟩ := by
                  rw [hη]
                  exact Subtype.mk_lt_mk.mpr ξ₀.property.out
                exact Subtype.mk_lt_mk.mp (ι.lt_iff_lt.mp hι_lt)
              refine BipartiteGraph.mem_botRange_iff.mpr ⟨⟨η.val, hη_lt⟩, ?_⟩
              rw [BipartiteGraph.restrictLe_apply]
              change g ⟨η.val, _⟩ = Sum.inr y
              dsimp only [g, g₁]
              rw [concatStr_apply_lt _ _ (η.property.out.trans_le le_self_add),
                concatStr_apply_lt _ _ η.property.out]
              dsimp only [g₀]
              have hfy : f_δ (ι η) = Sum.inr ⟨y.val, hB₁'_sub y.property⟩ := hη ▸ hξ₀
              split
              next h => cases h.symm.trans hfy
              next z h =>
                exact congrArg Sum.inr (Subtype.ext
                  (congrArg (Subtype.val : B₁ → β) (Sum.inr.inj (h.symm.trans hfy))))
          · cases hx
        · rw [concatStr_apply_not_lt _ _ hζ₀] at hx; simp [finToStr] at hx
      · rcases hB₁'_sub_T y.property with ⟨y₀, ⟨ξ₀, hξ₀⟩, hy₀_eq⟩ | hy_T'
        · have hPξ₀ : P ξ₀ := by
            have : f_δ ξ₀ = Sum.inr y₀ := hξ₀
            simp [P, this, hy₀_eq]
          obtain ⟨η, hη⟩ := hι_range ξ₀ hPξ₀
          have hη_lt : η.val < ζ.val :=
            η.property.out.trans_le (le_self_add.trans (not_lt.mp hζ₁))
          refine BipartiteGraph.mem_botRange_iff.mpr ⟨⟨η.val, hη_lt⟩, ?_⟩
          rw [BipartiteGraph.restrictLe_apply]
          change g ⟨η.val, _⟩ = Sum.inr y
          dsimp only [g, g₁]
          rw [concatStr_apply_lt _ _ (η.property.out.trans_le le_self_add),
            concatStr_apply_lt _ _ η.property.out]
          dsimp only [g₀]
          have hfy : f_δ (ι η) = Sum.inr y₀ := hη ▸ hξ₀
          split
          next h => cases h.symm.trans hfy
          next z h =>
            exact congrArg Sum.inr (Subtype.ext
              ((congrArg Subtype.val (Sum.inr.inj (h.symm.trans hfy))).trans hy₀_eq))
        · let y_extra : T_extra_fin :=
            ⟨y.val, (hT'_fin.inter_of_right B₁').mem_toFinset.mpr ⟨y.property, hy_T'⟩⟩
          let i : Fin r := eT_fin.symm y_extra
          have hlt1 : δ' + (i.val : Ordinal.{u}) < δ' + (r : Ordinal.{u}) :=
            (add_lt_add_iff_left δ').mpr (Nat.cast_lt.mpr i.isLt)
          refine BipartiteGraph.mem_botRange_iff.mpr
            ⟨⟨δ' + i.val, hlt1.trans_le (not_lt.mp hζ₁)⟩, ?_⟩
          rw [BipartiteGraph.restrictLe_apply]
          change g ⟨δ' + i.val, _⟩ = Sum.inr y
          dsimp only [g, g₁]
          rw [concatStr_apply_lt _ _ hlt1]
          have hsub : concatStr g₀ (finToStr fun j ↦ Sum.inr (vT j))
              ⟨(⟨δ' + (i.val : Ordinal.{u}), hlt1.trans_le (not_lt.mp hζ₁)⟩ : Set.Iio ζ.val).val,
                hlt1⟩ =
              (finToStr fun j ↦ Sum.inr (vT j))
                ⟨(i.val : Ordinal.{u}), Set.mem_Iio.mpr (Nat.cast_lt.mpr i.isLt)⟩ :=
            concatStr_apply_add g₀ (finToStr fun j ↦ Sum.inr (vT j))
              ⟨(i.val : Ordinal.{u}), Set.mem_Iio.mpr (Nat.cast_lt.mpr i.isLt)⟩
          rw [hsub, finToStr_apply_cast]
          exact congrArg Sum.inr (Subtype.ext (show (vT i).val = y.val from
            congrArg (Subtype.val : T_extra_fin → β) (eT_fin.apply_symm_apply y_extra)))
    have hmu_g₁ : BipartiteGraph.mu g₁ ≤ ((m : ℤ) + (r : ℤ) : EInt) := by
      dsimp only [g₁]; rw [mu_concatStr_finToStr_inr]; exact eint_add_le_add hmu_g₀ le_rfl
    have hmu_g : BipartiteGraph.mu g ≤ (((m : ℤ) + (r : ℤ) - (s : ℤ) : ℤ) : EInt) := by
      dsimp only [g]; rw [mu_concatStr_finToStr_inl]
      have hstep := eint_add_le_add hmu_g₁ (le_refl ((-(s : ℤ) : ℤ) : EInt))
      rwa [eint_coe_add, eint_coe_add] at hstep
    have hr_le : r ≤ botCount := by
      rw [← hT'_card]
      dsimp only [r]
      rw [← Set.ncard_coe_finset, (hT'_fin.inter_of_right B₁').coe_toFinset]
      exact Set.ncard_le_ncard inter_subset_right hT'_fin
    have hs_eq : s = topCount := by
      rw [← hS'_card]
      dsimp only [s]
      rw [← Set.ncard_coe_finset, hS'_fin.coe_toFinset]
    have hmu_g_lt_zero : BipartiteGraph.mu g < 0 := by
      rw [hmu_f_formula] at hmu_neg
      change ((_ : ℤ) : EInt) < ((0 : ℤ) : EInt) at hmu_neg
      rw [WithBotTop.coe_lt_coe] at hmu_neg
      exact hmu_g.trans_lt (WithBotTop.coe_lt_coe.mpr (by omega))
    exact hmu_g_lt_zero.not_ge (ih ((δ' + (r : Ordinal.{u})) + (s : Ordinal.{u})) hlen_lt
      hB₀'_N' hB₁'_N' hdj' rfl g hg_inj hg_sat)

private lemma baseExchangeGraph_isMuAdmissible_of_disjoint {β : Type*} {M : Matroid β}
    [M.Finitary] {B₀ B₁ : Set β} (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁)
    (hdj : Disjoint B₀ B₁) (hE : B₀ ∪ B₁ = M.E) :
    (baseExchangeGraph M B₀ B₁).IsMuAdmissible := by
  rw [BipartiteGraph.isMuAdmissible_def]
  intro α f hf_inj hf_sat
  exact baseExchangeGraph_mu_nonneg_aux α hB₀ hB₁ hdj hE f hf_inj hf_sat

private lemma exists_bijective_adj_of_disjoint {β : Type*} {M : Matroid β} [M.Finitary]
    {B₀ B₁ : Set β} (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁)
    (hdj : Disjoint B₀ B₁) (hE : B₀ ∪ B₁ = M.E) :
    ∃ χ : B₀ → B₁, Function.Bijective χ ∧
      ∀ x : B₀, (baseExchangeGraph M B₀ B₁).Adj x (χ x) := by
  have hdeg : ∀ y : B₁, ((baseExchangeGraph M B₀ B₁).botNeighborSet y).Countable := fun y ↦
    (baseExchangeGraph_botNeighborSet_finite hB₀ (hB₁.subset_ground y.property)).countable
  have h1 : ∃ φ : B₀ → B₁, Function.Injective φ ∧
      ∀ x : B₀, (baseExchangeGraph M B₀ B₁).Adj x (φ x) :=
    (BipartiteGraph.exists_injective_adj_iff_isMuAdmissible hdeg).mpr
      (baseExchangeGraph_isMuAdmissible_of_disjoint hB₀ hB₁ hdj hE)
  have h2 : ∃ ψ : B₁ → B₀, Function.Injective ψ ∧
      ∀ y : B₁, (baseExchangeGraph M B₀ B₁).Adj (ψ y) y :=
    exists_bot_to_top_inj_of_disjoint hB₀ hB₁ hdj
  exact BipartiteGraph.exists_bijective_adj_of_injective h1 h2

end DisjointFullGround

/-! ### 4. The Aharoni–Pouzet Base Exchange Theorems -/

section MainTheorems

variable {α : Type*} {M : Matroid α} {B₀ B₁ : Set α}

/-- **Aharoni–Pouzet Base Exchange Theorem** (`B₀ \ B₁` vs `B₁ \ B₀` bijection): for any two
bases `B₀` and `B₁` of a finitary matroid `M`, there exists a bijection
`f : ↑(B₀ \ B₁) ≃ ↑(B₁ \ B₀)` such that `insert (f x) (B₀ \ {x})` is a base of `M` for every
`x : ↑(B₀ \ B₁)`. -/
theorem IsBase.exists_sdiff_exchange_equiv_of_finitary [M.Finitary] (hB₀ : M.IsBase B₀)
    (hB₁ : M.IsBase B₁) :
    ∃ f : ↑(B₀ \ B₁) ≃ ↑(B₁ \ B₀),
      ∀ x : ↑(B₀ \ B₁), M.IsBase (insert (f x : α) (B₀ \ {(x : α)})) := by
  let I : Set α := B₀ ∩ B₁
  let D₀ : Set α := B₀ \ B₁
  let D₁ : Set α := B₁ \ B₀
  let N : Matroid α := M ／ I
  let M' : Matroid α := N ↾ (D₀ ∪ D₁)
  have hI_ind : M.Indep I := hB₀.indep.inter_right B₁
  have hD₀_N : N.IsBase D₀ := by
    rw [hI_ind.contract_isBase_iff]
    refine ⟨?_, disjoint_of_subset_right inter_subset_right disjoint_sdiff_left⟩
    rwa [sdiff_union_inter]
  have hD₁_N : N.IsBase D₁ := by
    rw [hI_ind.contract_isBase_iff]
    refine ⟨?_, disjoint_of_subset_right inter_subset_left disjoint_sdiff_left⟩
    dsimp only [D₁, I]
    rwa [inter_comm B₀ B₁, sdiff_union_inter]
  have hM'_minor : M' ≤m M := by
    refine ⟨I, N.E \ (D₀ ∪ D₁), ?_⟩
    rw [delete_eq_restrict, contract_ground, Set.sdiff_sdiff_right_self,
      inter_eq_self_of_subset_right]
    refine union_subset (subset_sdiff.mpr ⟨sdiff_subset.trans hB₀.subset_ground, ?_⟩)
      (subset_sdiff.mpr ⟨sdiff_subset.trans hB₁.subset_ground, ?_⟩)
    · exact disjoint_of_subset_right inter_subset_right disjoint_sdiff_left
    · exact disjoint_of_subset_right inter_subset_left disjoint_sdiff_left
  have hM'_fin : M'.Finitary := hM'_minor.finitary
  have hN_span : N.Spanning (D₀ ∪ D₁) :=
    hD₀_N.spanning_of_superset subset_union_left
      (union_subset hD₀_N.subset_ground hD₁_N.subset_ground)
  have hD₀_M' : M'.IsBase D₀ := hN_span.isBase_restrict_iff.mpr ⟨hD₀_N, subset_union_left⟩
  have hD₁_M' : M'.IsBase D₁ := hN_span.isBase_restrict_iff.mpr ⟨hD₁_N, subset_union_right⟩
  obtain ⟨χ, hχ_bij, hχ_adj⟩ :=
    exists_bijective_adj_of_disjoint hD₀_M' hD₁_M' disjoint_sdiff_sdiff rfl
  refine ⟨Equiv.ofBijective χ hχ_bij, fun x ↦ ?_⟩
  have hbas_M' : M'.IsBase (insert (χ x : α) (D₀ \ {(x : α)})) :=
    (baseExchangeGraph_adj M' D₀ D₁ x (χ x)).mp (hχ_adj x)
  have hbas_N : N.IsBase (insert (χ x : α) (D₀ \ {(x : α)})) :=
    (hN_span.isBase_restrict_iff.mp hbas_M').1
  have hbas_M := (hI_ind.contract_isBase_iff.mp hbas_N).1
  convert hbas_M using 1
  ext z
  simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff, mem_union, mem_inter_iff, D₀, I]
  by_cases hzx : z = (x : α)
  · subst hzx
    have hxB₁ : (x : α) ∉ B₁ := x.property.2
    simp [hxB₁]
  · tauto

/-- **Aharoni–Pouzet Base Exchange Theorem** (full forward form): for any two bases `B₀` and `B₁`
of a finitary matroid `M`, there exists a bijection `f : B₀ ≃ B₁` such that
`insert (f x) (B₀ \ {x})` is a base of `M` for every `x : B₀`. -/
theorem IsBase.exists_exchange_equiv_of_finitary [M.Finitary] (hB₀ : M.IsBase B₀)
    (hB₁ : M.IsBase B₁) :
    ∃ f : B₀ ≃ B₁, ∀ x : B₀, M.IsBase (insert (f x : α) (B₀ \ {(x : α)})) := by
  classical
  obtain ⟨e, he⟩ := hB₀.exists_sdiff_exchange_equiv_of_finitary hB₁
  let toFun : B₀ → B₁ := fun x ↦
    if hx : x.val ∈ B₁ then ⟨x.val, hx⟩ else ⟨(e ⟨x.val, x.property, hx⟩).val,
        (e ⟨x.val, x.property, hx⟩).property.1⟩
  let invFun : B₁ → B₀ := fun y ↦
    if hy : y.val ∈ B₀ then ⟨y.val, hy⟩
    else ⟨(e.symm ⟨y.val, y.property, hy⟩).val, (e.symm ⟨y.val, y.property, hy⟩).property.1⟩
  let f : B₀ ≃ B₁ :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ by
        dsimp only [toFun, invFun]
        by_cases hx : x.val ∈ B₁
        · simp [hx, x.property]
        · have hy_not : (e ⟨x.val, x.property, hx⟩).val ∉ B₀ :=
            (e ⟨x.val, x.property, hx⟩).property.2
          simp only [hx, ↓reduceDIte, hy_not]
          exact Subtype.ext (by
            change (e.symm (e ⟨x.val, x.property, hx⟩)).val = x.val
            rw [e.symm_apply_apply])
      right_inv := fun y ↦ by
        dsimp only [toFun, invFun]
        by_cases hy : y.val ∈ B₀
        · simp [hy, y.property]
        · have hx_not : (e.symm ⟨y.val, y.property, hy⟩).val ∉ B₁ :=
            (e.symm ⟨y.val, y.property, hy⟩).property.2
          simp only [hy, ↓reduceDIte, hx_not]
          exact Subtype.ext (by
            change (e (e.symm ⟨y.val, y.property, hy⟩)).val = y.val
            rw [e.apply_symm_apply]) }
  refine ⟨f, fun x ↦ ?_⟩
  dsimp only [f, Equiv.coe_fn_mk, toFun]
  by_cases hx : x.val ∈ B₁
  · simp only [hx, ↓reduceDIte]
    rwa [insert_sdiff_self_of_mem x.property]
  · simp only [hx, ↓reduceDIte]
    exact he ⟨x.val, x.property, hx⟩

/-- **Aharoni–Pouzet Base Exchange Theorem** (full reverse form): for any two bases `B₀` and `B₁`
of a finitary matroid `M`, there exists a bijection `f : B₀ ≃ B₁` such that
`insert x (B₁ \ {f x})` is a base of `M` for every `x : B₀`. -/
theorem IsBase.exists_reverse_exchange_equiv_of_finitary [M.Finitary] (hB₀ : M.IsBase B₀)
    (hB₁ : M.IsBase B₁) :
    ∃ f : B₀ ≃ B₁, ∀ x : B₀, M.IsBase (insert (x : α) (B₁ \ {(f x : α)})) := by
  obtain ⟨g, hg⟩ := hB₁.exists_exchange_equiv_of_finitary hB₀
  refine ⟨g.symm, fun x ↦ ?_⟩
  simpa using hg (g.symm x)

/-- For any two bases `B₀` and `B₁` of a finitary matroid `M`, `baseExchangeGraph M B₀ B₁` is
$\mu$-admissible. -/
theorem baseExchangeGraph_isMuAdmissible [M.Finitary] (hB₀ : M.IsBase B₀)
    (hB₁ : M.IsBase B₁) :
    (baseExchangeGraph M B₀ B₁).IsMuAdmissible := by
  obtain ⟨f, hf⟩ := hB₀.exists_exchange_equiv_of_finitary hB₁
  exact BipartiteGraph.isMuAdmissible_of_exists_isMatching_coversTop_univ
    ((BipartiteGraph.exists_isMatching_coversTop_univ_iff _).mpr ⟨f, f.injective, hf⟩)

end MainTheorems

/-! ### 5. Infinite Non-Vacuity Witness on `ℕ` -/

section InfiniteWitness

open scoped Function

/-- Concrete infinite non-vacuity witness for the Aharoni–Pouzet Base Exchange Theorem on `ℕ`:
the countable disjoint sum of rank-`1` uniform matroids on `{2 * n, 2 * n + 1}` is finitary and
admits disjoint infinite bases `B₀` and `B₁` satisfying the difference, forward, and reverse
bijective base exchange properties. -/
theorem exists_finitary_infinite_disjoint_bases_exchange_witness :
    ∃ (M : Matroid ℕ) (B₀ B₁ : Set ℕ),
      M.Finitary ∧ B₀.Infinite ∧ B₁.Infinite ∧ Disjoint B₀ B₁ ∧
      M.IsBase B₀ ∧ M.IsBase B₁ ∧
      (∃ f : ↑(B₀ \ B₁) ≃ ↑(B₁ \ B₀),
        ∀ x : ↑(B₀ \ B₁), M.IsBase (insert (f x : ℕ) (B₀ \ {(x : ℕ)}))) ∧
      (∃ f : B₀ ≃ B₁, ∀ x : B₀, M.IsBase (insert (f x : ℕ) (B₀ \ {(x : ℕ)}))) ∧
      (∃ g : B₀ ≃ B₁, ∀ x : B₀, M.IsBase (insert (x : ℕ) (B₁ \ {(g x : ℕ)}))) := by
  let F : ℕ → Matroid ℕ := fun n ↦ unifOn ({2 * n, 2 * n + 1} : Set ℕ) 1
  have hdjF : Pairwise (Disjoint on fun n ↦ (F n).E) := by
    intro m n hmn
    simp only [Function.onFun, F, unifOn_ground]
    rw [Set.disjoint_left]
    intro x hxm hxn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxm hxn
    omega
  let M : Matroid ℕ := Matroid.disjointSigma F hdjF
  have hMfin : M.Finitary := by
    refine ⟨fun I hI ↦ disjointSigma_indep_iff.mpr ⟨fun i ↦ ?_, fun x hxI ↦ ?_⟩⟩
    · refine indep_of_forall_finite_subset_indep _ fun J hJI hJfin ↦ ?_
      have hJ := (disjointSigma_indep_iff.mp (hI J (hJI.trans inter_subset_left) hJfin)).1 i
      rwa [inter_eq_self_of_subset_left (hJI.trans inter_subset_right)] at hJ
    · exact (disjointSigma_indep_iff.mp (hI {x} (singleton_subset_iff.mpr hxI)
        (finite_singleton x))).2 (mem_singleton x)
  let B₀ : Set ℕ := Set.range (2 * ·)
  let B₁ : Set ℕ := Set.range (2 * · + 1)
  have hB₀_inf : B₀.Infinite := Set.infinite_range_of_injective fun a b hab ↦ by omega
  have hB₁_inf : B₁.Infinite := Set.infinite_range_of_injective fun a b hab ↦ by omega
  have hdj : Disjoint B₀ B₁ := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    dsimp only at hb
    omega
  have h1le : ∀ n : ℕ, (1 : ℕ∞) ≤ ({2 * n, 2 * n + 1} : Set ℕ).encard := fun n ↦ by
    rw [Set.encard_pair (by omega : 2 * n ≠ 2 * n + 1)]
    simp
  have hB₀_base : M.IsBase B₀ := by
    rw [disjointSigma_isBase_iff]
    refine ⟨fun n ↦ ?_, ?_⟩
    · simp only [F, unifOn_ground]
      have hinter : B₀ ∩ {2 * n, 2 * n + 1} = {2 * n} := by
        ext x
        simp only [mem_inter_iff, mem_range, mem_insert_iff, mem_singleton_iff, B₀]
        constructor
        · rintro ⟨⟨a, ha⟩, h | h⟩
          · exact h
          · rw [h] at ha; omega
        · rintro rfl
          exact ⟨⟨n, rfl⟩, Or.inl rfl⟩
      rw [hinter, unifOn_isBase_iff_of_le (h1le n)]
      exact ⟨singleton_subset_iff.mpr (Or.inl rfl), encard_singleton _⟩
    · rintro _ ⟨n, rfl⟩
      exact mem_iUnion.mpr ⟨n, by simp [F]⟩
  have hB₁_base : M.IsBase B₁ := by
    rw [disjointSigma_isBase_iff]
    refine ⟨fun n ↦ ?_, ?_⟩
    · simp only [F, unifOn_ground]
      have hinter : B₁ ∩ {2 * n, 2 * n + 1} = {2 * n + 1} := by
        ext x
        simp only [mem_inter_iff, mem_range, mem_insert_iff, mem_singleton_iff, B₁]
        constructor
        · rintro ⟨⟨a, ha⟩, h | h⟩
          · rw [h] at ha; omega
          · exact h
        · rintro rfl
          exact ⟨⟨n, rfl⟩, Or.inr rfl⟩
      rw [hinter, unifOn_isBase_iff_of_le (h1le n)]
      exact ⟨singleton_subset_iff.mpr (Or.inr rfl), encard_singleton _⟩
    · rintro _ ⟨n, rfl⟩
      exact mem_iUnion.mpr ⟨n, by simp [F]⟩
  exact ⟨M, B₀, B₁, hMfin, hB₀_inf, hB₁_inf, hdj, hB₀_base, hB₁_base,
    hB₀_base.exists_sdiff_exchange_equiv_of_finitary hB₁_base,
    hB₀_base.exists_exchange_equiv_of_finitary hB₁_base,
    hB₀_base.exists_reverse_exchange_equiv_of_finitary hB₁_base⟩

end InfiniteWitness

end Matroid
