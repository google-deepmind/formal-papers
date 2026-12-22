module

public import PaperLib.Algebra.LieSuperalgebra.EnvelopingAlgebra
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Order.Sum.Order

import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.Data.Finsupp.Multiset
import TauCeti.Data.Finsupp.Order
import TauCeti.Data.Multiset.Sort

/-!
# Super-Poincaré--Birkhoff--Witt Basis Theorem

Proves the Super-Poincaré--Birkhoff--Witt (Super-PBW) basis theorem for the universal enveloping
superalgebra `EnvelopingSuperalgebra K ℒ` over any field `K` of characteristic zero and deduces
injectivity of the canonical Lie superalgebra embedding `envelopingι K ℒ`.

## Main declarations

- `LieSuperalgebra.wordProd`, `LieSuperalgebra.IsSuperExponent`, `LieSuperalgebra.pbwMonomial`,
  `LieSuperalgebra.pbwSuperMonomial`: ordered PBW monomials and super-exponent vectors.
- `LieSuperalgebra.pbwUnifiedBasis`, `LieSuperalgebra.pbwBasis`,
  `LieSuperalgebra.pbwSuperMonomial_linearIndependent`: unified and parity-split Super-PBW bases
  over `[Field K] [CharZero K]`.
- `LieSuperalgebra.envelopingι_injective`: injectivity of `envelopingι K ℒ : L →ₗ[K] U(L)`.

## References

* Minoru Wakimoto, *On the characters of a certain series of N=4 superconformal modules*,
  arXiv:2301.04028 (2023) (source licensed under CC0 1.0).
-/

public section

namespace LieSuperalgebra

open Superalgebra
open scoped DirectSum TensorProduct
private lemma units_smul_alg (R : Type*) [CommRing R] {A B : Type*} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (u : ℤˣ) (a : A) : φ (u • a) = u • φ a := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp


/-! ### Super-Poincaré--Birkhoff--Witt theorem over characteristic-zero fields -/

section SuperPBWDefs

/-- An exponent vector `f : ι →₀ ℕ` respects parity `p` if every odd index has exponent `≤ 1`. -/
def IsSuperExponent {ι : Type*} (p : ι → ZMod 2) (f : ι →₀ ℕ) : Prop := ∀ i, p i = 1 → f i ≤ 1

theorem isSuperExponent_def {ι : Type*} (p : ι → ZMod 2) (f : ι →₀ ℕ) :
    IsSuperExponent p f = (∀ i, p i = 1 → f i ≤ 1) := (rfl)

@[simp, grind =] theorem isSuperExponent_iff {ι : Type*} {p : ι → ZMod 2} {f : ι →₀ ℕ} :
    IsSuperExponent p f ↔ ∀ i, p i = 1 → f i ≤ 1 := (Iff.rfl)

private abbrev SuperExp {ι : Type*} (p : ι → ZMod 2) := {f : ι →₀ ℕ // IsSuperExponent p f}

private lemma IsSuperExponent.zero {ι : Type*} (p : ι → ZMod 2) :
    IsSuperExponent p (0 : ι →₀ ℕ) := by simp

private lemma IsSuperExponent.sub {ι : Type*} {p : ι → ZMod 2} {f g : ι →₀ ℕ}
    (hf : IsSuperExponent p f) : IsSuperExponent p (f - g) := fun i hi ↦
  (Nat.sub_le _ _).trans (hf i hi)

private lemma IsSuperExponent.add_single {ι : Type*} {p : ι → ZMod 2}
    {f : ι →₀ ℕ} {l : ι} (hf : IsSuperExponent p f) (hl : p l = 0 ∨ f l = 0) :
    IsSuperExponent p (Finsupp.single l 1 + f) := by
  classical intro i hi; by_cases h : i = l
  · subst h; rcases hl with hl0 | hl0
    · exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) (hi.symm.trans hl0))
    · simp [hl0]
  · rw [add_apply, Finsupp.single_eq_of_ne h, zero_add]; exact hf i hi

variable (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- Product of canonical generators `envelopingι R ℒ (e i)` along a list `w : List ι`. -/
def wordProd {ι : Type*} (e : ι → L) (w : List ι) : EnvelopingSuperalgebra R ℒ :=
  (w.map fun i ↦ envelopingι R ℒ (e i)).prod

theorem wordProd_def {ι : Type*} (e : ι → L) (w : List ι) :
    wordProd R ℒ e w = (w.map fun i ↦ envelopingι R ℒ (e i)).prod := (rfl)

@[simp, grind =] theorem wordProd_nil {ι : Type*} (e : ι → L) : wordProd R ℒ e [] = 1 := (rfl)

@[simp, grind =] theorem wordProd_cons {ι : Type*} (e : ι → L) (i : ι) (w : List ι) :
    wordProd R ℒ e (i :: w) = envelopingι R ℒ (e i) * wordProd R ℒ e w := by simp [wordProd_def]

@[simp, grind =] theorem wordProd_append {ι : Type*} (e : ι → L) (w₁ w₂ : List ι) :
    wordProd R ℒ e (w₁ ++ w₂) = wordProd R ℒ e w₁ * wordProd R ℒ e w₂ := by simp [wordProd_def]

/-- Ordered monomial `pbwMonomial R ℒ e f` multiplying `envelopingι R ℒ (e i)` in weakly
increasing order of `i`. -/
noncomputable def pbwMonomial {ι : Type*} [LinearOrder ι] (e : ι → L) (f : ι →₀ ℕ) :
    EnvelopingSuperalgebra R ℒ :=
  wordProd R ℒ e (f.toMultiset.sort (· ≤ ·))

theorem pbwMonomial_def {ι : Type*} [LinearOrder ι] (e : ι → L) (f : ι →₀ ℕ) :
    pbwMonomial R ℒ e f = wordProd R ℒ e (f.toMultiset.sort (· ≤ ·)) := (rfl)

@[simp, grind =] theorem pbwMonomial_zero {ι : Type*} [LinearOrder ι] (e : ι → L) :
    pbwMonomial R ℒ e 0 = 1 := by simp [pbwMonomial_def]

private lemma pbwMonomial_add_single_of_forall_le {ι : Type*} [LinearOrder ι] (e : ι → L)
    {i : ι} {g : ι →₀ ℕ} (hg : ∀ j ∈ g.support, i ≤ j) :
    pbwMonomial R ℒ e (Finsupp.single i 1 + g) = envelopingι R ℒ (e i) * pbwMonomial R ℒ e g := by
  rw [pbwMonomial_def, pbwMonomial_def, ← wordProd_cons]; congr 1; symm
  rw [Multiset.eq_sort_iff]
  refine ⟨List.pairwise_cons.2 ⟨fun j hj ↦ ?_, Multiset.pairwise_sort _ _⟩, ?_⟩
  · rw [Multiset.mem_sort, Finsupp.mem_toMultiset] at hj; exact hg j hj
  · rw [add_comm, Finsupp.toMultiset_add_single_one, ← Multiset.cons_coe, Multiset.sort_eq]

/-- Ordered PBW super-monomial with even factors weakly increasing in `ι₀` and odd factors
strictly increasing in `s₁ : Finset ι₁`. -/
noncomputable def pbwSuperMonomial {ι₀ ι₁ : Type*} [LinearOrder ι₀] [LinearOrder ι₁]
    (b₀ : ι₀ → ℒ 0) (b₁ : ι₁ → ℒ 1) (m : (ι₀ →₀ ℕ) × Finset ι₁) : EnvelopingSuperalgebra R ℒ :=
  wordProd R ℒ (fun i ↦ (b₀ i : L)) (m.1.toMultiset.sort (· ≤ ·)) *
    wordProd R ℒ (fun j ↦ (b₁ j : L)) (m.2.sort (· ≤ ·))

theorem pbwSuperMonomial_def {ι₀ ι₁ : Type*} [LinearOrder ι₀] [LinearOrder ι₁]
    (b₀ : ι₀ → ℒ 0) (b₁ : ι₁ → ℒ 1) (m : (ι₀ →₀ ℕ) × Finset ι₁) :
    pbwSuperMonomial R ℒ b₀ b₁ m =
      wordProd R ℒ (fun i ↦ (b₀ i : L)) (m.1.toMultiset.sort (· ≤ ·)) *
        wordProd R ℒ (fun j ↦ (b₁ j : L)) (m.2.sort (· ≤ ·)) := (rfl)

@[simp, grind =] theorem pbwSuperMonomial_zero {ι₀ ι₁ : Type*} [LinearOrder ι₀] [LinearOrder ι₁]
    (b₀ : ι₀ → ℒ 0) (b₁ : ι₁ → ℒ 1) : pbwSuperMonomial R ℒ b₀ b₁ (0, ∅) = 1 := by
  simp [pbwSuperMonomial_def]

end SuperPBWDefs

section PBWRep

section LieBasisHelpers

variable {K L ι : Type*} [Field K] [AddCommGroup L] [Module K L]
variable (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]

omit [LieSuperalgebra K ℒ] in
private lemma basis_repr_eq_zero_of_mem_of_ne (p : ι → ZMod 2) (b : Module.Basis ι K L)
    (hb : ∀ i, b i ∈ ℒ (p i)) {q : ZMod 2} {x : L} (hx : x ∈ ℒ q) {k : ι} (hk : p k ≠ q) :
    b.repr x k = 0 := by
  classical
  let g : ι →₀ K := (b.repr x).filter fun m ↦ p m = q + 1
  have hg : b.repr.symm g = 0 := by
    have hproj : proj ℒ (q + 1) x = 0 := proj_of_mem_ne ℒ hx (by
      rcases eq_zero_or_eq_one q with rfl | rfl <;> decide)
    rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply]
    have hsum : (g.sum fun m c ↦ c • b m) = (b.repr x).sum fun m c ↦ proj ℒ (q + 1) (c • b m) := by
      rw [Finsupp.sum, Finsupp.sum,
        show g.support = (b.repr x).support.filter (fun m ↦ p m = q + 1) from
          Finsupp.support_filter _ _, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [g]; rw [map_smul, Finsupp.filter_apply]; split_ifs with hm
      · rw [proj_of_mem_same ℒ (hm ▸ hb m)]
      · rw [proj_of_mem_ne ℒ (hb m) hm, smul_zero]
    rw [hsum, ← map_finsuppSum, ← Finsupp.linearCombination_apply, b.linearCombination_repr, hproj]
  have hk' : p k = q + 1 := by
    rcases eq_zero_or_eq_one (p k) with h1 | h1 <;>
      rcases eq_zero_or_eq_one q with h2 | h2 <;> rw [h1, h2] at hk ⊢ <;>
      first | exact absurd rfl hk | decide
  simpa [g, hk'] using DFunLike.congr_fun (b.repr.symm.map_eq_zero_iff.mp hg) k

private lemma bracket_self_self_self_eq_zero [CharZero K] {x : L} (hx : x ∈ ℒ 1) :
    bracket ℒ x (bracket ℒ x x) = 0 := by
  have hj := bracket_jacobi (ℒ := ℒ) x hx hx
  rw [koszulSign_one_one, Units.neg_smul, one_smul] at hj
  have hbr : bracket ℒ (bracket ℒ x x) x = -bracket ℒ x (bracket ℒ x x) :=
    bracket_skew_of_mem_zero_left ℒ ((by decide : (1 : ZMod 2) + 1 = 0) ▸
      bracket_mem_grading hx hx) x
  rw [hbr] at hj
  have h3 : (3 : K) • bracket ℒ x (bracket ℒ x x) = 0 := by
    rw [show (3 : K) = (1 + 1 + 1 : K) by norm_num, add_smul, add_smul, one_smul]
    conv_lhs => lhs; lhs; rw [hj]
    abel
  exact (smul_eq_zero.mp h3).resolve_left (by norm_num)

private lemma bracket_jacobi_odd_pair {x : L} (y : L) (hx : x ∈ ℒ 1) :
    (2 : K) • bracket ℒ x (bracket ℒ x y) + bracket ℒ y (bracket ℒ x x) = 0 := by
  have hj := bracket_jacobi (ℒ := ℒ) y hx hx
  rw [koszulSign_one_one, Units.neg_smul, one_smul] at hj
  have hbr : bracket ℒ (bracket ℒ x x) y = -bracket ℒ y (bracket ℒ x x) :=
    bracket_skew_of_mem_zero_left ℒ ((by decide : (1 : ZMod 2) + 1 = 0) ▸
      bracket_mem_grading hx hx) y
  rw [hbr] at hj; rw [two_smul]; conv_lhs => lhs; lhs; rw [hj]
  abel

end LieBasisHelpers

section PBWStepConstruction

section PBWStepCore

variable {K ι : Type*} [Field K] (p : ι → ZMod 2)

private noncomputable def eVec (α : SuperExp p) : SuperExp p →₀ K := by
  classical exact Finsupp.single α 1

private lemma eVec_apply_self (α : SuperExp p) : eVec (K := K) p α α = 1 := by
  classical change Finsupp.single α (1 : K) α = 1; simp

private lemma eVec_ne_zero {α β : SuperExp p} (h : eVec (K := K) p α β ≠ 0) : β = α := by
  classical change Finsupp.single α (1 : K) β ≠ 0 at h
  by_contra hne; exact h (Finsupp.single_eq_of_ne hne)

private lemma finsupp_sum_smul_ne_zero {α β : Type*} {u : α →₀ K} {f : α → β →₀ K} {y : β}
    (h : (u.sum fun a c ↦ c • f a) y ≠ 0) : ∃ a ∈ u.support, f a y ≠ 0 := by
  rw [Finsupp.sum_apply] at h; by_contra hnone; push Not at hnone
  exact h (Finset.sum_eq_zero fun a ha ↦ by simp [hnone a ha])

private lemma finsupp_add_ne_zero {α : Type*} {u v : α →₀ K} {β : α}
    (h : (u + v) β ≠ 0) : u β ≠ 0 ∨ v β ≠ 0 := by
  rw [add_apply] at h; by_cases hu : u β = 0
  · right; intro hv; exact h (by simp [hu, hv])
  · exact Or.inl hu

private structure PBWStep (d : ℕ) where
  act : ι → (α : SuperExp p) → α.val.degree ≤ d → (SuperExp p →₀ K)
  deg_le : ∀ l α hα β, act l α hα β ≠ 0 → β.val.degree ≤ α.val.degree + 1
  top_eq : ∀ l α hα β, act l α hα β ≠ 0 → β.val.degree = α.val.degree + 1 →
    β.val = Finsupp.single l 1 + α.val

private lemma degree_add_single (f : ι →₀ ℕ) (l : ι) :
    (Finsupp.single l 1 + f).degree = f.degree + 1 := by
  rw [map_add, Finsupp.degree_single, add_comm]

private lemma degree_sub_single {f : ι →₀ ℕ} {l : ι} (hl : l ∈ f.support) :
    (f - Finsupp.single l 1).degree + 1 = f.degree := by
  have heq : f = Finsupp.single l 1 + (f - Finsupp.single l 1) := by
    rw [add_comm, Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.1 hl)]
  conv_rhs => rw [heq]
  exact (degree_add_single _ l).symm

private lemma eq_zero_of_degree_le_zero {f : ι →₀ ℕ} (hf : f.degree ≤ 0) : f = 0 := by
  classical
  refine Finsupp.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem fun i hi ↦ ?_)
  have h1 : 1 ≤ f i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have h2 : f i ≤ f.degree := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi; omega

private noncomputable def stepZero : PBWStep (K := K) p 0 where
  act l α hα := eVec p ⟨Finsupp.single l 1 + α.val,
    α.property.add_single (Or.inr (by simp [eq_zero_of_degree_le_zero hα]))⟩
  deg_le _ _ _ _ hβ := by rw [eVec_ne_zero p hβ, degree_add_single]
  top_eq _ _ _ _ hβ _ := by rw [eVec_ne_zero p hβ]

private noncomputable def applyMinStep {p : ι → ZMod 2} {d : ℕ} (step : PBWStep (K := K) p d)
    (μ : ι) (v : SuperExp p →₀ K) : SuperExp p →₀ K := by
  classical
  exact v.sum fun β c ↦ c • if hβ : β.val.degree ≤ d then step.act μ β hβ
    else if hβ' : p μ = 0 ∨
        β.val μ = 0 then eVec p ⟨Finsupp.single μ 1 + β.val, β.property.add_single hβ'⟩
    else 0

private lemma applyMinStep_deg_le {p : ι → ZMod 2} {d : ℕ} {step : PBWStep (K := K) p d}
    {μ : ι} {v : SuperExp p →₀ K} (hv : ∀ γ ∈ v.support, γ.val.degree ≤ d + 1)
    {β : SuperExp p} (hβ : applyMinStep step μ v β ≠ 0) : β.val.degree ≤ d + 2 := by
  classical
  obtain ⟨γ, hγ, hγβ⟩ := finsupp_sum_smul_ne_zero hβ; have hγ_deg := hv γ hγ
  split_ifs at hγβ with hγd hγ'
  · have := step.deg_le μ γ hγd β hγβ; omega
  · rw [congrArg Subtype.val (eVec_ne_zero p hγβ), degree_add_single]; omega
  · simp at hγβ

private lemma applyMinStep_top_eq {p : ι → ZMod 2} {d : ℕ} {step : PBWStep (K := K) p d}
    {μ : ι} {v : SuperExp p →₀ K} (hv : ∀ γ ∈ v.support, γ.val.degree ≤ d + 1)
    {β : SuperExp p} (hβ : applyMinStep step μ v β ≠ 0) (hdeg : β.val.degree = d + 2) :
    ∃ γ ∈ v.support, γ.val.degree = d + 1 ∧ β.val = Finsupp.single μ 1 + γ.val := by
  classical
  obtain ⟨γ, hγ, hγβ⟩ := finsupp_sum_smul_ne_zero hβ; have hγ_deg := hv γ hγ
  split_ifs at hγβ with hγd hγ'
  · have := step.deg_le μ γ hγd β hγβ; omega
  · have hβeq := congrArg Subtype.val (eVec_ne_zero p hγβ)
    have hgd : β.val.degree = γ.val.degree + 1 := by rw [hβeq, degree_add_single]
    exact ⟨γ, hγ, by omega, hβeq⟩
  · simp at hγβ

private lemma support_nonempty_of_not_forall_le [LinearOrder ι]
    {f : ι →₀ ℕ} {l : ι} (hmin : ¬ ∀ j ∈ f.support, l ≤ j) : f.support.Nonempty := by
  by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
  exact hmin fun j hj ↦ absurd (hempty ▸ hj) (Finset.notMem_empty j)

end PBWStepCore

section PBWStepRec

variable {K L ι : Type*} [Field K] [AddCommGroup L] [Module K L]
variable (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
variable [LinearOrder ι] (p : ι → ZMod 2) (b : Module.Basis ι K L)

private noncomputable def stepSucc {d : ℕ} (step : PBWStep (K := K) p d) :
    PBWStep (K := K) p (d + 1) where
  act l α hα :=
    if hd : α.val.degree ≤ d then step.act l α hd
    else if hmin : ∀ j ∈ α.val.support, l ≤ j then
      if hodd : p l = 0 ∨
          α.val l = 0 then eVec p ⟨Finsupp.single l 1 + α.val, α.property.add_single hodd⟩
      else
        let hl : l ∈ α.val.support := Finsupp.mem_support_iff.2 fun h0 ↦ hodd (Or.inr h0)
        let α' : SuperExp p := ⟨α.val - Finsupp.single l 1, α.property.sub⟩
        let hα' : α'.val.degree ≤ d := Nat.le_of_succ_le_succ ((degree_sub_single hl).trans_le hα)
        (2 : K)⁻¹ • (b.repr (bracket ℒ (b l) (b l))).sum fun k c ↦ c • step.act k α' hα'
    else
      let hne := support_nonempty_of_not_forall_le hmin
      let μ := α.val.support.min' hne; let hμ : μ ∈ α.val.support := Finset.min'_mem _ hne
      let α' : SuperExp p := ⟨α.val - Finsupp.single μ 1, α.property.sub⟩
      let hα' : α'.val.degree ≤ d := Nat.le_of_succ_le_succ ((degree_sub_single hμ).trans_le hα)
      koszulSign (p l) (p μ) • applyMinStep step μ (step.act l α' hα') +
        (b.repr (bracket ℒ (b l) (b μ))).sum fun k c ↦ c • step.act k α' hα'
  deg_le l α hα β hβ := by
    classical dsimp only at hβ; split_ifs at hβ with hd hmin hodd
    · exact step.deg_le l α hd β hβ
    · rw [eVec_ne_zero p hβ, degree_add_single]
    · have hl : l ∈ α.val.support := Finsupp.mem_support_iff.2 fun h0 ↦ hodd (Or.inr h0)
      obtain ⟨k, _, hk⟩ := finsupp_sum_smul_ne_zero
        (fun h0 ↦ hβ (by rw [smul_apply, h0, smul_zero]))
      have := step.deg_le k _ _ β hk; have hsub := degree_sub_single hl
      change (⟨α.val - Finsupp.single l 1, α.property.sub⟩ : SuperExp p).val.degree + 1 =
          α.val.degree at hsub
      omega
    · set μ := α.val.support.min' (support_nonempty_of_not_forall_le hmin)
      have hμ : μ ∈ α.val.support := Finset.min'_mem _ _
      set α' : SuperExp p := ⟨α.val - Finsupp.single μ 1, α.property.sub⟩
      have hα' : α'.val.degree ≤ d := Nat.le_of_succ_le_succ ((degree_sub_single hμ).trans_le hα)
      have := degree_sub_single hμ
      rcases finsupp_add_ne_zero hβ with h1 | h2
      · have h0 : applyMinStep step μ (step.act l α' hα') β ≠ 0 := fun hne ↦ h1 (by
          change (koszulSign (p l) (p μ)) • applyMinStep step μ (step.act l α' hα') β = 0
          rw [hne, smul_zero])
        have := applyMinStep_deg_le (fun γ hγ ↦ by
          have := step.deg_le l α' hα' γ (Finsupp.mem_support_iff.mp hγ); omega) h0; omega
      · obtain ⟨k, _, hk⟩ := finsupp_sum_smul_ne_zero h2
        have := step.deg_le k α' hα' β hk; omega
  top_eq l α hα β hβ hdeg := by
    classical dsimp only at hβ; split_ifs at hβ with hd hmin hodd
    · exact step.top_eq l α hd β hβ hdeg
    · rw [eVec_ne_zero p hβ]
    · have hl : l ∈ α.val.support := Finsupp.mem_support_iff.2 fun h0 ↦ hodd (Or.inr h0)
      obtain ⟨k, _, hk⟩ := finsupp_sum_smul_ne_zero
        (fun h0 ↦ hβ (by rw [smul_apply, h0, smul_zero]))
      have := step.deg_le k _ _ β hk; have hsub := degree_sub_single hl
      change (⟨α.val - Finsupp.single l 1, α.property.sub⟩ : SuperExp p).val.degree + 1 =
          α.val.degree at hsub
      omega
    · set μ := α.val.support.min' (support_nonempty_of_not_forall_le hmin)
      have hμ : μ ∈ α.val.support := Finset.min'_mem _ _
      set α' : SuperExp p := ⟨α.val - Finsupp.single μ 1, α.property.sub⟩
      have hα' : α'.val.degree ≤ d := Nat.le_of_succ_le_succ ((degree_sub_single hμ).trans_le hα)
      have hsub := degree_sub_single hμ; change α'.val.degree + 1 = α.val.degree at hsub
      rcases finsupp_add_ne_zero hβ with h1 | h2
      · have hsup : ∀ γ ∈ (step.act l α' hα').support, γ.val.degree ≤ d + 1 := fun γ hγ ↦ by
          have := step.deg_le l α' hα' γ (Finsupp.mem_support_iff.mp hγ); omega
        obtain ⟨γ, hγ, hγdeg, hβeq⟩ := applyMinStep_top_eq hsup
          (fun h0 ↦ h1 (by rw [smul_apply, h0, smul_zero])) (by omega)
        have hγtop := step.top_eq l α' hα' γ (Finsupp.mem_support_iff.mp hγ) (by omega)
        rw [hβeq, hγtop, add_left_comm, add_comm (Finsupp.single μ 1)]
        change Finsupp.single l 1 + (α.val - Finsupp.single μ 1 + Finsupp.single μ 1) = _
        rw [Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.1 hμ)]
      · obtain ⟨k, _, hk⟩ := finsupp_sum_smul_ne_zero h2
        have := step.deg_le k α' hα' β hk; omega

private noncomputable def pbwStep : ∀ d : ℕ, PBWStep (K := K) p d
  | 0 => stepZero p | d + 1 => stepSucc ℒ p b (pbwStep d)

private lemma pbwStep_act_congr {d₁ d₂ : ℕ} (hd : d₁ = d₂) (l : ι)
    (α : SuperExp p) (h₁ : α.val.degree ≤ d₁) (h₂ : α.val.degree ≤ d₂) :
    (pbwStep ℒ p b d₁).act l α h₁ = (pbwStep ℒ p b d₂).act l α h₂ := by subst hd; rfl

private noncomputable def pbwAct (l : ι) (α : SuperExp p) : SuperExp p →₀ K :=
  (pbwStep ℒ p b α.val.degree).act l α le_rfl

private lemma pbwStep_act_eq :
    ∀ (d : ℕ) (l : ι) (α : SuperExp p) (h : α.val.degree ≤ d),
      (pbwStep ℒ p b d).act l α h = pbwAct ℒ p b l α
  | 0, l, α, h => pbwStep_act_congr ℒ p b (Nat.eq_zero_of_le_zero h).symm l α h le_rfl
  | d + 1, l, α, h => by
    by_cases hd : α.val.degree ≤ d
    · have hs : (pbwStep ℒ p b (d + 1)).act l α h = (pbwStep ℒ p b d).act l α hd := by
        dsimp only [pbwStep, stepSucc]; exact dite_eq_left_of_eq_true (eq_true hd)
      rw [hs, pbwStep_act_eq d l α hd]
    · exact pbwStep_act_congr ℒ p b (by omega) l α h le_rfl

private lemma pbwAct_deg_le {l : ι} {α β : SuperExp p} (h : pbwAct ℒ p b l α β ≠ 0) :
    β.val.degree ≤ α.val.degree + 1 := (pbwStep ℒ p b α.val.degree).deg_le l α le_rfl β h

private lemma pbwAct_top_eq {l : ι} {α β : SuperExp p} (h : pbwAct ℒ p b l α β ≠ 0)
    (hdeg : β.val.degree = α.val.degree + 1) : β.val = Finsupp.single l 1 + α.val :=
  (pbwStep ℒ p b α.val.degree).top_eq l α le_rfl β h hdeg

private noncomputable def pbwActEnd (l : ι) : (SuperExp p →₀ K) →ₗ[K] (SuperExp p →₀ K) :=
  Finsupp.linearCombination K (pbwAct ℒ p b l)

private lemma pbwActEnd_eVec (l : ι) (α : SuperExp p) :
    pbwActEnd ℒ p b l (eVec p α) = pbwAct ℒ p b l α := by
  classical change Finsupp.linearCombination K (pbwAct ℒ p b l) (Finsupp.single α 1) = _; simp

private noncomputable def pbwActL : L →ₗ[K] Module.End K (SuperExp p →₀ K) :=
  (Finsupp.linearCombination K (pbwActEnd ℒ p b)).comp b.repr.toLinearMap

private lemma pbwActL_basis (l : ι) : pbwActL ℒ p b (b l) = pbwActEnd ℒ p b l := by simp [pbwActL]

private lemma pbwActL_apply (x : L) (v : SuperExp p →₀ K) :
    pbwActL ℒ p b x v = (b.repr x).sum fun k c ↦ c • pbwActEnd ℒ p b k v := by
  simp only [pbwActL, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Finsupp.linearCombination_apply,
    Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]

private lemma pbwAct_caseA {l : ι} {α : SuperExp p} (hmin : ∀ j ∈ α.val.support, l ≤ j)
    (hodd : p l = 0 ∨ α.val l = 0) :
    pbwAct ℒ p b l α = eVec p ⟨Finsupp.single l 1 + α.val, α.property.add_single hodd⟩ := by
  rcases hdeg : α.val.degree with _ | d
  · rw [pbwAct, pbwStep_act_congr ℒ p b hdeg l α le_rfl hdeg.le]; rfl
  · rw [pbwAct, pbwStep_act_congr ℒ p b hdeg l α le_rfl hdeg.le]
    dsimp only [pbwStep, stepSucc]
    rw [dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_left_of_eq_true (eq_true hmin),
      dite_eq_left_of_eq_true (eq_true hodd)]

private lemma pbwAct_caseB {l : ι} {α : SuperExp p} (hmin : ∀ j ∈ α.val.support, l ≤ j)
    (hp : p l = 1) (hl0 : α.val l ≠ 0) :
    pbwAct ℒ p b l α =
      (2 : K)⁻¹ • pbwActL ℒ p b (bracket ℒ (b l) (b l))
        (eVec p ⟨α.val - Finsupp.single l 1, α.property.sub⟩) := by
  have hl : l ∈ α.val.support := Finsupp.mem_support_iff.2 hl0
  have hdeg : α.val.degree = (α.val - Finsupp.single l 1).degree + 1 := (degree_sub_single hl).symm
  have hno : ¬ (p l = 0 ∨ α.val l = 0) := by
    rintro (h0 | h0)
    · exact (by decide : (1 : ZMod 2) ≠ 0) (hp.symm.trans h0)
    · exact hl0 h0
  rw [pbwAct, pbwStep_act_congr ℒ p b hdeg l α le_rfl hdeg.le]
  dsimp only [pbwStep, stepSucc]
  rw [dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_left_of_eq_true (eq_true hmin),
    dite_eq_right_of_eq_false (eq_false hno), pbwActL_apply]
  simp only [pbwActEnd_eVec]; rfl

private lemma pbwAct_caseC {l : ι} {α : SuperExp p} (hmin : ¬ ∀ j ∈ α.val.support, l ≤ j) :
    let μ := α.val.support.min' (support_nonempty_of_not_forall_le hmin)
    let α' : SuperExp p := ⟨α.val - Finsupp.single μ 1, α.property.sub⟩
    pbwAct ℒ p b l α = koszulSign (p l) (p μ) • pbwActEnd ℒ p b μ (pbwAct ℒ p b l α') +
      pbwActL ℒ p b (bracket ℒ (b l) (b μ)) (eVec p α') := by
  classical
  set hne := support_nonempty_of_not_forall_le hmin; set μ := α.val.support.min' hne
  have hμ : μ ∈ α.val.support := Finset.min'_mem _ hne
  set α' : SuperExp p := ⟨α.val - Finsupp.single μ 1, α.property.sub⟩
  have hdeg : α.val.degree = α'.val.degree + 1 := (degree_sub_single hμ).symm
  have hμlt : μ < l := by
    push Not at hmin; obtain ⟨j, hj, hjl⟩ := hmin; exact lt_of_le_of_lt (Finset.min'_le _ j hj) hjl
  rw [pbwAct, pbwStep_act_congr ℒ p b hdeg l α le_rfl hdeg.le]
  dsimp only [pbwStep, stepSucc]
  rw [dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_right_of_eq_false (eq_false hmin),
    pbwStep_act_eq ℒ p b _ l α' le_rfl, pbwActL_apply]
  simp only [pbwActEnd_eVec]; congr 2
  dsimp only [applyMinStep, pbwActEnd, Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun β hβ ↦ ?_; congr 1
  by_cases hβd : β.val.degree ≤ α'.val.degree
  · simp only [hβd, ↓reduceDIte]; exact pbwStep_act_eq ℒ p b _ μ β hβd
  · simp only [hβd, ↓reduceDIte]
    have hβ1 := pbwAct_deg_le ℒ p b (Finsupp.mem_support_iff.mp hβ)
    have hβtop := pbwAct_top_eq ℒ p b (Finsupp.mem_support_iff.mp hβ) (by omega)
    have hminβ : ∀ j ∈ β.val.support, μ ≤ j := fun j hj ↦ by
      rw [hβtop] at hj
      rcases Finset.mem_union.mp (Finsupp.support_add hj) with hjl | hjα
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hjl)]; exact hμlt.le
      · exact Finset.min'_le _ j (Finsupp.mem_support_iff.mpr fun h0 ↦
          Finsupp.mem_support_iff.mp hjα (by simp [α', h0]))
    have hoddβ : p μ = 0 ∨ β.val μ = 0 := by
      rcases eq_or_ne (p μ) 0 with hp0 | hp1
      · exact Or.inl hp0
      · right; have hp1' : p μ = 1 := (eq_zero_or_eq_one (p μ)).resolve_left hp1
        have hαeq1 : α.val μ = 1 := le_antisymm (α.property μ hp1')
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hμ))
        rw [hβtop, add_apply, Finsupp.single_eq_of_ne hμlt.ne, zero_add]
        dsimp only [α']; rw [Finsupp.tsub_apply, Finsupp.single_eq_same, hαeq1, Nat.sub_self]
    rw [dite_eq_left_of_eq_true (eq_true hoddβ)]; exact (pbwAct_caseA ℒ p b hminβ hoddβ).symm

end PBWStepRec

end PBWStepConstruction

section PBWBracket

variable {K L ι : Type*} [Field K] [CharZero K] [AddCommGroup L] [Module K L]
variable (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
variable [LinearOrder ι] (p : ι → ZMod 2) (b : Module.Basis ι K L)

private def Rel (n : ℕ) : Prop :=
  ∀ {α : SuperExp p}, α.val.degree ≤ n → ∀ l m : ι,
    pbwActEnd ℒ p b l (pbwAct ℒ p b m α) -
      koszulSign (p l) (p m) • pbwActEnd ℒ p b m (pbwAct ℒ p b l α) =
        pbwActL ℒ p b (bracket ℒ (b l) (b m)) (eVec p α)

omit [CharZero K] [LinearOrder ι] in
private lemma finsupp_eq_sum_eVec {v : SuperExp p →₀ K} : v = v.sum fun α c ↦ c • eVec p α := by
  classical conv_lhs => rw [← Finsupp.sum_single v]
  refine Finsupp.sum_congr fun α _ ↦ ?_
  change Finsupp.single α (v α) = v α • Finsupp.single α 1
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

omit [CharZero K] in
private lemma actEnd_units_smul (l : ι) (u : ℤˣ) (v : SuperExp p →₀ K) :
    pbwActEnd ℒ p b l (u • v) = u • pbwActEnd ℒ p b l v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

omit [CharZero K] in
private lemma pbwActL_units_smul (u : ℤˣ) (x : L) (v : SuperExp p →₀ K) :
    pbwActL ℒ p b (u • x) v = u • pbwActL ℒ p b x v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

omit [CharZero K] [LinearOrder ι] in
private lemma sub_min_odd_or_zero {α : SuperExp p} {μ : ι} (hμ : μ ∈ α.val.support) :
    p μ = 0 ∨ (α.val - Finsupp.single μ 1 : ι →₀ ℕ) μ = 0 := by
  classical
  rcases eq_zero_or_eq_one (p μ) with hp0 | hp1
  · exact Or.inl hp0
  · right; have h1 : α.val μ = 1 := le_antisymm (α.property μ hp1)
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hμ)); simp [h1]

omit [CharZero K] [LinearOrder ι] in
private lemma add_single_sub_eq {α : SuperExp p} {μ : ι} (hμ : μ ∈ α.val.support)
    (hodd : p μ = 0 ∨ (α.val - Finsupp.single μ 1 : ι →₀ ℕ) μ = 0) :
    (⟨Finsupp.single μ 1 +
        (α.val - Finsupp.single μ 1), α.property.sub.add_single hodd⟩ : SuperExp p) =
      α := by
  apply Subtype.ext; dsimp only
  rw [add_comm, Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.1 hμ)]

omit [CharZero K] in
private lemma pbwAct_caseC_add_single {l μ : ι} (hμl : μ < l) {α : SuperExp p}
    (hmin : ∀ j ∈ α.val.support, μ ≤ j) (hodd : p μ = 0 ∨ α.val μ = 0) :
    pbwActEnd ℒ p b l (eVec p ⟨Finsupp.single μ 1 + α.val, α.property.add_single hodd⟩) -
      koszulSign (p l) (p μ) • pbwActEnd ℒ p b μ (pbwAct ℒ p b l α) =
        pbwActL ℒ p b (bracket ℒ (b l) (b μ)) (eVec p α) := by
  classical
  set γ : SuperExp p := ⟨Finsupp.single μ 1 + α.val, α.property.add_single hodd⟩
  have hμγ : μ ∈ γ.val.support := by rw [Finsupp.mem_support_iff]; simp [γ]
  have hnotl : ¬ ∀ j ∈ γ.val.support, l ≤ j := fun h ↦ not_le.mpr hμl (h μ hμγ)
  have hmin_eq : γ.val.support.min' (support_nonempty_of_not_forall_le hnotl) = μ :=
    le_antisymm (Finset.min'_le _ μ hμγ) (Finset.le_min' _ _ _ fun j hj ↦ by
      rcases Finset.mem_union.mp (Finsupp.support_add hj) with hj1 | hj2
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hj1)]
      · exact hmin j hj2)
  have hc := pbwAct_caseC ℒ p b (l := l) (α := γ) hnotl
  dsimp only at hc; rw [hmin_eq] at hc
  have hrem : (⟨γ.val - Finsupp.single μ 1, γ.property.sub⟩ : SuperExp p) = α := by ext; simp [γ]
  rw [hrem] at hc; rw [pbwActEnd_eVec, hc, add_sub_cancel_left]

omit [CharZero K] in
private lemma rel_swap (hb : ∀ i, b i ∈ ℒ (p i)) {α : SuperExp p} {l m : ι}
    (h : pbwActEnd ℒ p b m (pbwAct ℒ p b l α) -
      koszulSign (p m) (p l) • pbwActEnd ℒ p b l (pbwAct ℒ p b m α) =
        pbwActL ℒ p b (bracket ℒ (b m) (b l)) (eVec p α)) :
    pbwActEnd ℒ p b l (pbwAct ℒ p b m α) -
      koszulSign (p l) (p m) • pbwActEnd ℒ p b m (pbwAct ℒ p b l α) =
        pbwActL ℒ p b (bracket ℒ (b l) (b m)) (eVec p α) := by
  have h2 := congrArg (fun v ↦ -(koszulSign (p l) (p m) • v)) h
  rw [smul_sub, smul_smul, koszulSign_comm (p l) (p m), koszulSign_mul_self, one_smul,
    neg_sub, koszulSign_comm (p m) (p l)] at h2
  rw [h2, bracket_skew (hb l) (hb m), map_neg, LinearMap.neg_apply]
  rcases Int.units_eq_one_or (koszulSign (p l) (p m)) with hu | hu <;> simp [hu]

omit [CharZero K] in
private lemma rel_hom (hb : ∀ i, b i ∈ ℒ (p i)) {n : ℕ} (hrel : Rel ℒ p b n) {i j : ZMod 2}
    {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) {v : SuperExp p →₀ K}
    (hv : ∀ α ∈ v.support, α.val.degree ≤ n) :
    pbwActL ℒ p b x (pbwActL ℒ p b y v) -
      koszulSign i j • pbwActL ℒ p b y (pbwActL ℒ p b x v) =
        pbwActL ℒ p b (bracket ℒ x y) v := by
  have heVec : ∀ {α : SuperExp p}, α.val.degree ≤ n →
      pbwActL ℒ p b x (pbwActL ℒ p b y (eVec p α)) -
        koszulSign i j • pbwActL ℒ p b y (pbwActL ℒ p b x (eVec p α)) =
          pbwActL ℒ p b (bracket ℒ x y) (eVec p α) := fun {α} hα ↦ by
    have hx_eq : x = (b.repr x).sum fun l a ↦ a • b l := by
      rw [← Finsupp.linearCombination_apply, b.linearCombination_repr]
    have hy_eq : y = (b.repr y).sum fun m c ↦ c • b m := by
      rw [← Finsupp.linearCombination_apply, b.linearCombination_repr]
    conv_lhs => rw [hx_eq, hy_eq]
    conv_rhs => rw [hx_eq, hy_eq]
    simp only [Finsupp.sum, map_sum, LinearMap.map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      pbwActL_basis, pbwActEnd_eVec, Finset.smul_sum]
    rw [Finset.sum_comm (s := (b.repr x).support), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hpl : p l = i := by_contra fun hne ↦
      Finsupp.mem_support_iff.mp hl (basis_repr_eq_zero_of_mem_of_ne ℒ p b hb hx hne)
    have hpm : p m = j := by_contra fun hne ↦
      Finsupp.mem_support_iff.mp hm (basis_repr_eq_zero_of_mem_of_ne ℒ p b hb hy hne)
    rw [smul_comm (koszulSign i j) ((b.repr y) m), smul_comm (koszulSign i j) ((b.repr x) l),
      smul_smul, smul_smul, mul_comm ((b.repr y) m), ← smul_sub, ← hpl, ← hpm, hrel hα l m,
      ← smul_smul]
  conv_lhs => rw [finsupp_eq_sum_eVec (K := K) p (v := v)]
  conv_rhs => rw [finsupp_eq_sum_eVec (K := K) p (v := v)]
  simp only [Finsupp.sum, map_sum, LinearMap.map_smul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [smul_comm (koszulSign i j), ← smul_sub, heVec (hv α hα)]

omit [CharZero K] in
private lemma rel_hom_eVec (hb : ∀ i, b i ∈ ℒ (p i)) {n : ℕ} (hrel : Rel ℒ p b n) {i j : ZMod 2}
    {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) {α : SuperExp p} (hα : α.val.degree ≤ n) :
    pbwActL ℒ p b x (pbwActL ℒ p b y (eVec p α)) -
      koszulSign i j • pbwActL ℒ p b y (pbwActL ℒ p b x (eVec p α)) =
        pbwActL ℒ p b (bracket ℒ x y) (eVec p α) :=
  rel_hom ℒ p b hb hrel hx hy fun β hβ ↦ by
    rw [eVec_ne_zero p (Finsupp.mem_support_iff.mp hβ)]; exact hα

private lemma self_odd_top (hb : ∀ i, b i ∈ ℒ (p i)) {d : ℕ} (hrel : Rel ℒ p b d) {μ : ι}
    (hp : p μ = 1) {γ : SuperExp p} (hγd : γ.val.degree ≤ d + 1)
    (hminγ : γ.val.degree = d + 1 → ∀ j ∈ γ.val.support, μ ≤ j) :
    pbwActEnd ℒ p b μ (pbwAct ℒ p b μ γ) =
      (2 : K)⁻¹ • pbwActL ℒ p b (bracket ℒ (b μ) (b μ)) (eVec p γ) := by
  by_cases hle : γ.val.degree ≤ d
  · have h := hrel hle μ μ
    rw [hp, koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add, ← two_smul K] at h
    rw [← h, inv_smul_smul₀ (by norm_num : (2 : K) ≠ 0)]
  · have hmin := hminγ (by omega)
    by_cases hγμ : γ.val μ = 0
    · rw [pbwAct_caseA ℒ p b hmin (Or.inr hγμ), pbwActEnd_eVec]
      set γ₁ : SuperExp p := ⟨Finsupp.single μ 1 + γ.val, γ.property.add_single (Or.inr hγμ)⟩
      have hmin₁ : ∀ j ∈ γ₁.val.support, μ ≤ j := fun j hj ↦ by
        rcases Finset.mem_union.mp (Finsupp.support_add hj) with hj1 | hj2
        · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hj1)]
        · exact hmin j hj2
      rw [pbwAct_caseB ℒ p b hmin₁ hp (by simp [γ₁, hγμ])]; congr 2; ext; simp [γ₁]
    · rw [pbwAct_caseB ℒ p b hmin hp hγμ, LinearMap.map_smul]
      have hμ : μ ∈ γ.val.support := Finsupp.mem_support_iff.2 hγμ
      set γ' : SuperExp p := ⟨γ.val - Finsupp.single μ 1, γ.property.sub⟩
      have hγ'd : γ'.val.degree ≤ d := Nat.le_of_succ_le_succ ((degree_sub_single hμ).trans_le hγd)
      have hbr0 : bracket ℒ (b μ) (b μ) ∈ ℒ 0 :=
        (by decide : (1 : ZMod 2) + 1 = 0) ▸ bracket_mem_grading (hp ▸ hb μ) (hp ▸ hb μ)
      have hr := rel_hom_eVec ℒ p b hb hrel (hp ▸ hb μ) hbr0 hγ'd
      rw [pbwActL_basis, pbwActEnd_eVec, koszulSign_zero_right, one_smul,
        bracket_self_self_self_eq_zero ℒ (hp ▸ hb μ), map_zero, LinearMap.zero_apply] at hr
      have hmin' : ∀ j ∈ γ'.val.support, μ ≤ j := fun j hj ↦
        hmin j (Finsupp.mem_support_iff.mpr fun h0 ↦
          Finsupp.mem_support_iff.mp hj (by simp [γ', h0]))
      rw [sub_eq_zero.mp hr, pbwAct_caseA ℒ p b hmin' (sub_min_odd_or_zero p hμ),
        add_single_sub_eq p hμ (sub_min_odd_or_zero p hμ)]

private lemma rel_of_odd_min (hb : ∀ i, b i ∈ ℒ (p i)) {d : ℕ} (hrel : Rel ℒ p b d) {l μ : ι}
    (hμl : μ < l) (hpμ : p μ = 1) {α : SuperExp p} (hαd : α.val.degree = d + 1)
    (hμ : μ ∈ α.val.support) (hmin : ∀ j ∈ α.val.support, μ ≤ j) :
    pbwActEnd ℒ p b l (pbwAct ℒ p b μ α) -
      koszulSign (p l) (p μ) • pbwActEnd ℒ p b μ (pbwAct ℒ p b l α) =
        pbwActL ℒ p b (bracket ℒ (b l) (b μ)) (eVec p α) := by
  classical
  have hnotl : ¬ ∀ j ∈ α.val.support, l ≤ j := fun h ↦ not_le.mpr hμl (h μ hμ)
  have hmin_eq : α.val.support.min' (support_nonempty_of_not_forall_le hnotl) = μ :=
    le_antisymm (Finset.min'_le _ μ hμ) (Finset.le_min' _ _ _ hmin)
  set α' : SuperExp p := ⟨α.val - Finsupp.single μ 1, α.property.sub⟩
  have hα'd : α'.val.degree ≤ d := Nat.le_of_succ_le_succ ((degree_sub_single hμ).trans_le hαd.le)
  have hmin' : ∀ j ∈ α'.val.support, μ ≤ j := fun j hj ↦
    hmin j (Finsupp.mem_support_iff.mpr fun h0 ↦ Finsupp.mem_support_iff.mp hj (by simp [α', h0]))
  have hc := pbwAct_caseC ℒ p b (l := l) (α := α) hnotl
  dsimp only at hc; rw [hmin_eq] at hc
  change pbwAct ℒ p b l α = koszulSign (p l) (p μ) • pbwActEnd ℒ p b μ (pbwAct ℒ p b l α') +
    pbwActL ℒ p b (bracket ℒ (b l) (b μ)) (eVec p α') at hc
  rw [pbwAct_caseB ℒ p b hmin hpμ (Finsupp.mem_support_iff.mp hμ), LinearMap.map_smul, hc, map_add,
    actEnd_units_smul, smul_add, smul_smul, koszulSign_mul_self, one_smul]
  have hbr0 : bracket ℒ (b μ) (b μ) ∈ ℒ 0 :=
    (by decide : (1 : ZMod 2) + 1 = 0) ▸ bracket_mem_grading (hpμ ▸ hb μ) (hpμ ▸ hb μ)
  have hr1 := rel_hom_eVec ℒ p b hb hrel (hb l) hbr0 hα'd
  rw [pbwActL_basis, pbwActEnd_eVec, koszulSign_zero_right, one_smul] at hr1
  have hself : pbwActEnd ℒ p b μ (pbwActEnd ℒ p b μ (pbwAct ℒ p b l α')) =
      (2 : K)⁻¹ • pbwActL ℒ p b (bracket ℒ (b μ) (b μ)) (pbwAct ℒ p b l α') := by
    conv_lhs => rw [finsupp_eq_sum_eVec (K := K) p (v := pbwAct ℒ p b l α')]
    conv_rhs => rw [finsupp_eq_sum_eVec (K := K) p (v := pbwAct ℒ p b l α')]
    simp only [Finsupp.sum, map_sum, LinearMap.map_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rw [pbwActEnd_eVec, smul_comm (2 : K)⁻¹]; congr 1
    have hγle := pbwAct_deg_le ℒ p b (Finsupp.mem_support_iff.mp hγ)
    refine self_odd_top ℒ p b hb hrel hpμ (γ := γ) (by omega) fun hγeq j hj ↦ ?_
    rw [pbwAct_top_eq ℒ p b (Finsupp.mem_support_iff.mp hγ) (by omega)] at hj
    rcases Finset.mem_union.mp (Finsupp.support_add hj) with hj1 | hj2
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hj1)]; exact hμl.le
    · exact hmin' j hj2
  have hr2 := rel_hom_eVec ℒ p b hb hrel (hpμ ▸ hb μ) (bracket_mem_grading (hb l) (hb μ)) hα'd
  rw [pbwActL_basis, pbwActEnd_eVec, pbwAct_caseA ℒ p b hmin' (sub_min_odd_or_zero p hμ),
    add_single_sub_eq p hμ (sub_min_odd_or_zero p hμ)] at hr2
  change (2 : K)⁻¹ • pbwActEnd ℒ p b l (pbwActL ℒ p b (bracket ℒ (b μ) (b μ)) (eVec p α')) - _ = _
  rw [hself, sub_eq_iff_eq_add.mp hr1, sub_eq_iff_eq_add.mp hr2, smul_add, smul_add, smul_smul]
  have hks : koszulSign (p l) (p μ) * koszulSign (p μ) (p l + p μ) = -1 := by
    rw [hpμ]; rcases eq_zero_or_eq_one (p l) with h | h <;> rw [h] <;> decide
  have hbr_eq : (2 : K)⁻¹ • bracket ℒ (b l) (bracket ℒ (b μ) (b μ)) -
      koszulSign (p l) (p μ) • bracket ℒ (b μ) (bracket ℒ (b l) (b μ)) = 0 := by
    have h2' : (2 : K) • ((2 : K)⁻¹ • bracket ℒ (b l) (bracket ℒ (b μ) (b μ)) -
        koszulSign (p l) (p μ) • bracket ℒ (b μ) (bracket ℒ (b l) (b μ))) = 0 := by
      rw [smul_sub, smul_inv_smul₀ (by norm_num : (2 : K) ≠ 0), smul_comm,
        ← bracket_jacobi_odd_pair ℒ (b l) (hpμ ▸ hb μ), add_comm, bracket_skew (hb l) (hb μ),
        map_neg, smul_neg]
      rcases Int.units_eq_one_or (koszulSign (p l) (p μ)) with hu | hu <;>
        [simp [hu]; simp [hu, map_neg, smul_neg]]
    exact (smul_eq_zero.mp h2').resolve_left (by norm_num)
  rw [hpμ] at hks hbr_eq ⊢; rw [hks, Units.neg_smul, one_smul]
  have hlin : (2 : K)⁻¹ • pbwActL ℒ p b (bracket ℒ (b l) (bracket ℒ (b μ) (b μ))) (eVec p α') -
      koszulSign (p l) 1 • pbwActL ℒ p b (bracket ℒ (b μ) (bracket ℒ (b l) (b μ)))
        (eVec p α') = 0 := by
    rw [← LinearMap.smul_apply, ← LinearMap.map_smul, ← pbwActL_units_smul, ← LinearMap.sub_apply,
      ← map_sub, hbr_eq, map_zero, LinearMap.zero_apply]
  rw [← sub_eq_zero, ← hlin]; abel

private lemma comm_min_step (hb : ∀ i, b i ∈ ℒ (p i)) {d : ℕ} (hrel : Rel ℒ p b d) {μ m : ι}
    (hμm : μ < m) {β : SuperExp p} (hβd : β.val.degree ≤ d + 1)
    (hminβ : β.val.degree = d + 1 → ∀ j ∈ β.val.support, μ ≤ j) :
    pbwActEnd ℒ p b m (pbwAct ℒ p b μ β) -
      koszulSign (p m) (p μ) • pbwActEnd ℒ p b μ (pbwAct ℒ p b m β) =
        pbwActL ℒ p b (bracket ℒ (b m) (b μ)) (eVec p β) := by
  by_cases hle : β.val.degree ≤ d
  · exact hrel hle m μ
  · have hdeg : β.val.degree = d + 1 := by omega
    have hmin := hminβ hdeg
    by_cases hodd : p μ = 0 ∨ β.val μ = 0
    · rw [pbwAct_caseA ℒ p b hmin hodd]; exact pbwAct_caseC_add_single ℒ p b hμm hmin hodd
    · push Not at hodd
      exact rel_of_odd_min ℒ p b hb hrel hμm ((eq_zero_or_eq_one (p μ)).resolve_left hodd.1)
        hdeg (Finsupp.mem_support_iff.2 hodd.2) hmin

private lemma comm_min_act (hb : ∀ i, b i ∈ ℒ (p i)) {d : ℕ} (hrel : Rel ℒ p b d) {μ k r : ι}
    (hμk : μ < k) (hμr : μ < r) {α' : SuperExp p} (hα'd : α'.val.degree ≤ d)
    (hmin' : ∀ j ∈ α'.val.support, μ ≤ j) :
    pbwActEnd ℒ p b k (pbwActEnd ℒ p b μ (pbwAct ℒ p b r α')) =
      koszulSign (p k) (p μ) • pbwActEnd ℒ p b μ (pbwActEnd ℒ p b k (pbwAct ℒ p b r α')) +
        pbwActL ℒ p b (bracket ℒ (b k) (b μ)) (pbwAct ℒ p b r α') := by
  conv_lhs => rw [finsupp_eq_sum_eVec (K := K) p (v := pbwAct ℒ p b r α')]
  conv_rhs => rw [finsupp_eq_sum_eVec (K := K) p (v := pbwAct ℒ p b r α')]
  simp only [Finsupp.sum, map_sum, LinearMap.map_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  rw [smul_comm (koszulSign (p k) (p μ)), ← smul_add]; congr 1
  have hγle := pbwAct_deg_le ℒ p b (Finsupp.mem_support_iff.mp hγ)
  have hc' := comm_min_step ℒ p b hb hrel hμk (β := γ) (by omega) fun hγeq j hj ↦ by
    rw [pbwAct_top_eq ℒ p b (Finsupp.mem_support_iff.mp hγ) (by omega)] at hj
    rcases Finset.mem_union.mp (Finsupp.support_add hj) with hj1 | hj2
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hj1)]; exact hμr.le
    · exact hmin' j hj2
  rw [← pbwActEnd_eVec ℒ p b μ γ, ← pbwActEnd_eVec ℒ p b k γ] at hc'
  exact (sub_eq_iff_eq_add.mp hc').trans (add_comm _ _)

private lemma rel_zero (hb : ∀ i, b i ∈ ℒ (p i)) : Rel ℒ p b 0 := by
  classical
  have h2inv : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  have hle : ∀ {α : SuperExp p}, α.val.degree ≤ 0 → ∀ {l m : ι}, l ≤ m →
      pbwActEnd ℒ p b l (pbwAct ℒ p b m α) -
        koszulSign (p l) (p m) • pbwActEnd ℒ p b m (pbwAct ℒ p b l α) =
          pbwActL ℒ p b (bracket ℒ (b l) (b m)) (eVec p α) := fun {α} hα0 {l m} hlm ↦ by
    have hα : α.val = 0 := eq_zero_of_degree_le_zero hα0
    have hl0 : p l = 0 ∨ α.val l = 0 := Or.inr (by simp [hα])
    have hm0 : p m = 0 ∨ α.val m = 0 := Or.inr (by simp [hα])
    rw [pbwAct_caseA ℒ p b (by simp [hα]) hm0, pbwAct_caseA ℒ p b (by simp [hα]) hl0,
      pbwActEnd_eVec, pbwActEnd_eVec]
    set γm : SuperExp p := ⟨Finsupp.single m 1 + α.val, α.property.add_single hm0⟩
    set γl : SuperExp p := ⟨Finsupp.single l 1 + α.val, α.property.add_single hl0⟩
    rcases eq_or_lt_of_le hlm with rfl | hlt
    · rcases eq_zero_or_eq_one (p l) with hp0 | hp1
      · rw [hp0, koszulSign_zero_left, one_smul, sub_self,
          bracket_self_eq_zero_of_mem_zero ℒ (hp0 ▸ hb l), map_zero, LinearMap.zero_apply]
      · have hmin1 : ∀ j ∈ γl.val.support, l ≤ j := fun j hj ↦
          (by simpa [γl, hα] using hj : j = l) ▸ le_rfl
        rw [pbwAct_caseB ℒ p b hmin1 hp1 (by simp [γl, hα]), hp1, koszulSign_one_one,
          Units.neg_smul, one_smul, sub_neg_eq_add, ← two_smul K,
          smul_inv_smul₀ (by norm_num : (2 : K) ≠ 0)]
        congr 2; ext; simp [γl, hα]
    · have hmin1 : ∀ j ∈ γm.val.support, l ≤ j := fun j hj ↦
        (by simpa [γm, hα] using hj : j = m) ▸ hlt.le
      have hlm0 : p l = 0 ∨ γm.val l = 0 := Or.inr (by simp [γm, hα, hlt.ne])
      have hc := pbwAct_caseC_add_single ℒ p b hlt (by simp [hα]) hl0
      rw [pbwActEnd_eVec, pbwAct_caseA ℒ p b (by simp [hα]) hm0, pbwActEnd_eVec] at hc
      have heq : (⟨Finsupp.single l 1 + γm.val, γm.property.add_single hlm0⟩ : SuperExp p) =
          ⟨Finsupp.single m 1 +
              γl.val, γl.property.add_single (Or.inr (by simp [γl, hα, hlt.ne']))⟩ := by
        ext; simp [γm, γl, add_left_comm]
      change pbwAct ℒ p b l γm - koszulSign (p l) (p m) • pbwAct ℒ p b m γl = _
      rw [(sub_eq_iff_eq_add.mp hc).trans (add_comm _ _), pbwAct_caseA ℒ p b hmin1 hlm0, heq,
        smul_add, smul_smul, koszulSign_comm (p l) (p m), koszulSign_mul_self, one_smul,
        sub_add_eq_sub_sub, sub_self, zero_sub, bracket_skew (hb l) (hb m), map_neg,
        LinearMap.neg_apply, koszulSign_comm (p m) (p l)]
      rcases Int.units_eq_one_or (koszulSign (p l) (p m)) with hu | hu <;> simp [hu]
  intro α hα0 l m
  rcases le_total l m with hlm | hml
  · exact hle hα0 hlm
  · exact rel_swap ℒ p b hb (hle hα0 hml)

private lemma rel_lt (hb : ∀ i, b i ∈ ℒ (p i)) {d : ℕ} (ih : Rel ℒ p b d)
    {α : SuperExp p} (hdeg : α.val.degree = d + 1) {l m : ι} (hml : m < l) :
    pbwActEnd ℒ p b l (pbwAct ℒ p b m α) -
      koszulSign (p l) (p m) • pbwActEnd ℒ p b m (pbwAct ℒ p b l α) =
        pbwActL ℒ p b (bracket ℒ (b l) (b m)) (eVec p α) := by
  classical
  have hne : α.val.support.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have : α.val.degree = 0 := by simp [Finsupp.degree_apply, hempty]
    omega
  set μ := α.val.support.min' hne
  have hμ : μ ∈ α.val.support := Finset.min'_mem _ hne
  have hmin : ∀ j ∈ α.val.support, μ ≤ j := fun j hj ↦ Finset.min'_le _ j hj
  set α' : SuperExp p := ⟨α.val - Finsupp.single μ 1, α.property.sub⟩
  have hα'd : α'.val.degree ≤ d := Nat.le_of_succ_le_succ ((degree_sub_single hμ).trans_le hdeg.le)
  have hmin' : ∀ j ∈ α'.val.support, μ ≤ j := fun j hj ↦
    hmin j (Finsupp.mem_support_iff.mpr fun h0 ↦ Finsupp.mem_support_iff.mp hj (by simp [α', h0]))
  rcases lt_trichotomy m μ with hm_lt | rfl | hμ_lt
  · have hm_not : α.val m = 0 := Finsupp.notMem_support_iff.mp fun hm ↦ not_le.mpr hm_lt (hmin m hm)
    have hmin_m : ∀ j ∈ α.val.support, m ≤ j := fun j hj ↦ hm_lt.le.trans (hmin j hj)
    rw [pbwAct_caseA ℒ p b hmin_m (Or.inr hm_not)]
    exact pbwAct_caseC_add_single ℒ p b hml hmin_m (Or.inr hm_not)
  · by_cases hodd : p μ = 0 ∨ α.val μ = 0
    · rw [pbwAct_caseA ℒ p b hmin hodd]; exact pbwAct_caseC_add_single ℒ p b hml hmin hodd
    · push Not at hodd
      exact rel_of_odd_min ℒ p b hb ih hml ((eq_zero_or_eq_one (p μ)).resolve_left hodd.1)
        hdeg hμ hmin
  · have hμl : μ < l := hμ_lt.trans hml
    have hnotl : ¬ ∀ j ∈ α.val.support, l ≤ j := fun h ↦ not_le.mpr hμl (h μ hμ)
    have hnotm : ¬ ∀ j ∈ α.val.support, m ≤ j := fun h ↦ not_le.mpr hμ_lt (h μ hμ)
    have hmin_l : α.val.support.min' (support_nonempty_of_not_forall_le hnotl) = μ :=
      le_antisymm (Finset.min'_le _ μ hμ) (Finset.le_min' _ _ _ hmin)
    have hmin_m : α.val.support.min' (support_nonempty_of_not_forall_le hnotm) = μ :=
      le_antisymm (Finset.min'_le _ μ hμ) (Finset.le_min' _ _ _ hmin)
    have hcl := pbwAct_caseC ℒ p b (l := l) (α := α) hnotl
    have hcm := pbwAct_caseC ℒ p b (l := m) (α := α) hnotm
    dsimp only at hcl hcm; rw [hmin_l] at hcl; rw [hmin_m] at hcm
    change pbwAct ℒ p b l α = koszulSign (p l) (p μ) • pbwActEnd ℒ p b μ (pbwAct ℒ p b l α') +
      pbwActL ℒ p b (bracket ℒ (b l) (b μ)) (eVec p α') at hcl
    change pbwAct ℒ p b m α = koszulSign (p m) (p μ) • pbwActEnd ℒ p b μ (pbwAct ℒ p b m α') +
      pbwActL ℒ p b (bracket ℒ (b m) (b μ)) (eVec p α') at hcm
    have hr_m := rel_hom_eVec ℒ p b hb ih (hb l) (bracket_mem_grading (hb m) (hb μ)) hα'd
    have hr_l := rel_hom_eVec ℒ p b hb ih (hb m) (bracket_mem_grading (hb l) (hb μ)) hα'd
    have hr_μ := rel_hom_eVec ℒ p b hb ih (hb μ) (bracket_mem_grading (hb l) (hb m)) hα'd
    rw [pbwActL_basis, pbwActEnd_eVec] at hr_m hr_l hr_μ
    rw [pbwAct_caseA ℒ p b hmin' (sub_min_odd_or_zero p hμ),
      add_single_sub_eq p hμ (sub_min_odd_or_zero p hμ)] at hr_μ
    rw [hcm, hcl, map_add, actEnd_units_smul, map_add, actEnd_units_smul,
      comm_min_act ℒ p b hb ih hμl hμ_lt hα'd hmin', comm_min_act ℒ p b hb ih hμ_lt hμl hα'd hmin',
      sub_eq_iff_eq_add.mp hr_m, sub_eq_iff_eq_add.mp hr_l, sub_eq_iff_eq_add.mp (ih hα'd l m),
      map_add, actEnd_units_smul, sub_eq_iff_eq_add.mp hr_μ]
    simp only [smul_add, smul_smul]
    have hbr_j : bracket ℒ (b l) (bracket ℒ (b m) (b μ)) -
        koszulSign (p l) (p m) • bracket ℒ (b m) (bracket ℒ (b l) (b μ)) +
        koszulSign (p μ) (p l + p m) • bracket ℒ (b μ) (bracket ℒ (b l) (b m)) = 0 := by
      rw [bracket_jacobi (ℒ := ℒ) (b μ) (hb l) (hb m),
        bracket_skew (bracket_mem_grading (hb l) (hb m)) (hb μ), koszulSign_comm (p l + p m) (p μ)]
      abel
    have hj_lin : pbwActL ℒ p b (bracket ℒ (b l) (bracket ℒ (b m) (b μ))) (eVec p α') -
        koszulSign (p l) (p m) • pbwActL ℒ p b (bracket ℒ (b m) (bracket ℒ (b l) (b μ)))
          (eVec p α') + koszulSign (p μ) (p l + p m) •
          pbwActL ℒ p b (bracket ℒ (b μ) (bracket ℒ (b l) (b m))) (eVec p α') = 0 := by
      rw [← pbwActL_units_smul, ← pbwActL_units_smul, ← LinearMap.sub_apply, ← map_sub,
        ← LinearMap.add_apply, ← map_add, hbr_j, map_zero, LinearMap.zero_apply]
    rcases eq_zero_or_eq_one (p l) with hpl | hpl <;>
      rcases eq_zero_or_eq_one (p m) with hpm | hpm <;>
      rcases eq_zero_or_eq_one (p μ) with hpμ | hpμ <;>
      simp only [hpl, hpm, hpμ, show (0 : ZMod 2) + 0 = 0 by decide,
        show (0 : ZMod 2) + 1 = 1 by decide, show (1 : ZMod 2) + 0 = 1 by decide,
        show (1 : ZMod 2) + 1 = 0 by decide, koszulSign_zero_left, koszulSign_zero_right,
        koszulSign_one_one, mul_one, mul_neg, neg_neg, Units.neg_smul, one_smul] at hj_lin ⊢ <;>
      (rw [← sub_eq_zero, ← hj_lin]; abel)

private lemma rel_succ (hb : ∀ i, b i ∈ ℒ (p i)) {d : ℕ} (ih : Rel ℒ p b d) :
    Rel ℒ p b (d + 1) := by
  classical
  have h2inv : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  intro α hα l m
  by_cases hle : α.val.degree ≤ d
  · exact ih hle l m
  · have hdeg : α.val.degree = d + 1 := by omega
    rcases lt_trichotomy l m with hlm | rfl | hml
    · exact rel_swap ℒ p b hb (rel_lt ℒ p b hb ih hdeg hlm)
    · rcases eq_zero_or_eq_one (p l) with hp0 | hp1
      · rw [hp0, koszulSign_zero_left, one_smul, sub_self,
          bracket_self_eq_zero_of_mem_zero ℒ (hp0 ▸ hb l), map_zero, LinearMap.zero_apply]
      · rw [hp1, koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add, ← two_smul K]
        by_cases hmin : ∀ j ∈ α.val.support, l ≤ j
        · rw [self_odd_top ℒ p b hb ih hp1 hα (fun _ ↦ hmin),
            smul_inv_smul₀ (by norm_num : (2 : K) ≠ 0)]
        · set μ := α.val.support.min' (support_nonempty_of_not_forall_le hmin)
          have hμ : μ ∈ α.val.support := Finset.min'_mem _ _
          have hμlt : μ < l := by
            push Not at hmin; obtain ⟨j, hj, hjl⟩ := hmin
            exact lt_of_le_of_lt (Finset.min'_le _ j hj) hjl
          set α' : SuperExp p := ⟨α.val - Finsupp.single μ 1, α.property.sub⟩
          have hα'd : α'.val.degree ≤ d :=
              Nat.le_of_succ_le_succ ((degree_sub_single hμ).trans_le hα)
          have hmin' : ∀ j ∈ α'.val.support, μ ≤ j := fun j hj ↦ Finset.min'_le _ j
            (Finsupp.mem_support_iff.mpr fun h0 ↦ Finsupp.mem_support_iff.mp hj (by simp [α', h0]))
          have hc := pbwAct_caseC ℒ p b (l := l) (α := α) hmin
          dsimp only at hc
          change pbwAct ℒ p b l α = koszulSign (p l) (p μ) •
            pbwActEnd ℒ p b μ (pbwAct ℒ p b l α') +
              pbwActL ℒ p b (bracket ℒ (b l) (b μ)) (eVec p α') at hc
          rw [hc, map_add, actEnd_units_smul]
          have hll := ih hα'd l l
          rw [hp1, koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add,
            ← two_smul K] at hll
          have hll' : pbwActEnd ℒ p b l (pbwAct ℒ p b l α') =
              (2 : K)⁻¹ • pbwActL ℒ p b (bracket ℒ (b l) (b l)) (eVec p α') := by
            rw [← hll, inv_smul_smul₀ (by norm_num : (2 : K) ≠ 0)]
          have hbr0 : bracket ℒ (b l) (b l) ∈ ℒ 0 :=
            (by decide : (1 : ZMod 2) + 1 = 0) ▸ bracket_mem_grading (hp1 ▸ hb l) (hp1 ▸ hb l)
          have hr1 := rel_hom_eVec ℒ p b hb ih (hb μ) hbr0 hα'd
          have hr2 := rel_hom_eVec ℒ p b hb ih (hp1 ▸ hb l) (bracket_mem_grading (hb l) (hb μ)) hα'd
          rw [pbwActL_basis, pbwActEnd_eVec, koszulSign_zero_right, one_smul,
            pbwAct_caseA ℒ p b hmin' (sub_min_odd_or_zero p hμ),
            add_single_sub_eq p hμ (sub_min_odd_or_zero p hμ)] at hr1
          rw [pbwActL_basis, pbwActEnd_eVec] at hr2
          rw [comm_min_act ℒ p b hb ih hμlt hμlt hα'd hmin', hll', LinearMap.map_smul,
            sub_eq_iff_eq_add.mp hr1, sub_eq_iff_eq_add.mp hr2, smul_add, smul_add, smul_add,
            smul_smul, koszulSign_mul_self, one_smul]
          have hks_cancel : ∀ v : SuperExp p →₀ K,
              koszulSign (p l) (p μ) • v + koszulSign 1 (p l + p μ) • v = 0 := fun v ↦ by
            rw [hp1]; rcases eq_zero_or_eq_one (p μ) with h | h <;> rw [h]
            · rw [show (1 : ZMod 2) + 0 = 1 by decide, koszulSign_zero_right,
                koszulSign_one_one, one_smul, Units.neg_smul, one_smul, add_neg_cancel]
            · rw [show (1 : ZMod 2) + 1 = 0 by decide, koszulSign_one_one,
                koszulSign_zero_right, Units.neg_smul, neg_add_cancel]
          have hj_lin : (2 : K) • pbwActL ℒ p b (bracket ℒ (b l) (bracket ℒ (b l) (b μ)))
              (eVec p α') +
              pbwActL ℒ p b (bracket ℒ (b μ) (bracket ℒ (b l) (b l))) (eVec p α') = 0 := by
            rw [← LinearMap.smul_apply, ← map_smul, ← LinearMap.add_apply, ← map_add,
              bracket_jacobi_odd_pair ℒ (b μ) (hp1 ▸ hb l), map_zero, LinearMap.zero_apply]
          rw [smul_inv_smul₀ (by norm_num : (2 : K) ≠ 0), smul_add]
          have hcancel2 := congrArg ((2 : K) • ·)
            (hks_cancel (pbwActL ℒ p b (bracket ℒ (b l) (b μ)) (pbwAct ℒ p b l α')))
          rw [smul_add, smul_zero] at hcancel2
          calc
            pbwActL ℒ p b (bracket ℒ (b μ) (bracket ℒ (b l) (b l))) (eVec p α') +
                pbwActL ℒ p b (bracket ℒ (b l) (b l)) (eVec p α) +
                (2 : K) • koszulSign (p l) (p μ) •
                  pbwActL ℒ p b (bracket ℒ (b l) (b μ)) (pbwAct ℒ p b l α') +
                ((2 : K) • pbwActL ℒ p b (bracket ℒ (b l) (bracket ℒ (b l) (b μ))) (eVec p α') +
                  (2 : K) • koszulSign 1 (p l + p μ) •
                    pbwActL ℒ p b (bracket ℒ (b l) (b μ)) (pbwAct ℒ p b l α')) =
                pbwActL ℒ p b (bracket ℒ (b l) (b l)) (eVec p α) +
                  ((2 : K) • pbwActL ℒ p b (bracket ℒ (b l) (bracket ℒ (b l) (b μ))) (eVec p α') +
                    pbwActL ℒ p b (bracket ℒ (b μ) (bracket ℒ (b l) (b l))) (eVec p α')) +
                  ((2 : K) • koszulSign (p l) (p μ) •
                      pbwActL ℒ p b (bracket ℒ (b l) (b μ)) (pbwAct ℒ p b l α') +
                    (2 : K) • koszulSign 1 (p l + p μ) •
                      pbwActL ℒ p b (bracket ℒ (b l) (b μ)) (pbwAct ℒ p b l α')) := by abel
            _ = pbwActL ℒ p b (bracket ℒ (b l) (b l)) (eVec p α) := by
                rw [hj_lin, hcancel2, add_zero, add_zero]
    · exact rel_lt ℒ p b hb ih hdeg hml

private theorem pbwActL_bracket (hb : ∀ i, b i ∈ ℒ (p i)) {i j : ZMod 2} {x y : L}
    (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    supercommutator i j (pbwActL ℒ p b x) (pbwActL ℒ p b y) = pbwActL ℒ p b (bracket ℒ x y) := by
  have hall : ∀ n, Rel ℒ p b n := Nat.rec (rel_zero ℒ p b hb) (fun _ ih ↦ rel_succ ℒ p b hb ih)
  refine LinearMap.ext fun v ↦ ?_
  have h1 := rel_hom ℒ p b hb (hall _) hx hy (v := v) fun α hα ↦
    Finset.le_sup (f := fun β : SuperExp p ↦ β.val.degree) hα
  rcases Int.units_eq_one_or (koszulSign i j) with hu | hu <;>
    simpa [supercommutator_def, hu, mul_apply_eq_comp] using h1

private noncomputable def pbwRep (hb : ∀ i, b i ∈ ℒ (p i)) :
    EnvelopingSuperalgebra K ℒ →ₐ[K] Module.End K (SuperExp p →₀ K) :=
  envelopingLiftAlgHom K ℒ (pbwActL ℒ p b) fun _ _ _ _ hx hy ↦ pbwActL_bracket ℒ p b hb hx hy

private lemma pbwRep_ι (hb : ∀ i, b i ∈ ℒ (p i)) (l : ι) (v : SuperExp p →₀ K) :
    pbwRep ℒ p b hb (envelopingι K ℒ (b l)) v = pbwActEnd ℒ p b l v := by
  have h : pbwRep ℒ p b hb (envelopingι K ℒ (b l)) = pbwActL ℒ p b (b l) :=
    envelopingLiftAlgHom_ι K ℒ (pbwActL ℒ p b) _ (b l)
  rw [h, pbwActL_basis]

private lemma pbwRep_wordProd_sorted (hb : ∀ i, b i ∈ ℒ (p i)) :
    ∀ (w : List ι), w.Pairwise (· ≤ ·) →
      ∀ (h : IsSuperExponent p (Multiset.toFinsupp (w : Multiset ι))),
        pbwRep ℒ p b hb (wordProd K ℒ b w) (eVec p ⟨0, IsSuperExponent.zero p⟩) =
          eVec p ⟨Multiset.toFinsupp (w : Multiset ι), h⟩
  | [], _, _ => by simp only [wordProd_nil, map_one, one_apply_eq_self]; congr 1
  | l :: t, hw, h => by
    have ht : t.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hw).2
    have hlt : ∀ j ∈ t, l ≤ j := (List.pairwise_cons.mp hw).1
    have hsub : IsSuperExponent p (Multiset.toFinsupp (t : Multiset ι)) := fun i hi ↦ by
      have hle : Multiset.toFinsupp (t : Multiset ι) i ≤
          Multiset.toFinsupp ((l :: t : List ι) : Multiset ι) i := by
        simp only [Multiset.toFinsupp_apply, Multiset.coe_count, List.count_cons]
        split_ifs <;> omega
      exact hle.trans (h i hi)
    rw [wordProd_cons, map_mul, mul_apply_eq_comp, pbwRep_wordProd_sorted hb t ht hsub,
      pbwRep_ι, pbwActEnd_eVec]
    have hmin : ∀ j ∈ (Multiset.toFinsupp (t : Multiset ι)).support, l ≤ j := fun j hj ↦ by
      rw [Finsupp.mem_support_iff, Multiset.toFinsupp_apply, Multiset.coe_count] at hj
      exact hlt j (List.count_pos_iff.mp (Nat.pos_of_ne_zero hj))
    have hodd : p l = 0 ∨ Multiset.toFinsupp (t : Multiset ι) l = 0 := by
      rcases eq_zero_or_eq_one (p l) with hp0 | hp1
      · exact Or.inl hp0
      · right; have h1 := h l hp1
        simp only [Multiset.toFinsupp_apply, ← Multiset.cons_coe, Multiset.count_cons_self,
          Multiset.coe_count] at h1 ⊢; omega
    rw [pbwAct_caseA ℒ p b hmin hodd]; congr 1; apply Subtype.ext; dsimp only
    rw [← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.toFinsupp_add,
      Multiset.toFinsupp_singleton]

private theorem pbwMonomial_linearIndependent (hb : ∀ i, b i ∈ ℒ (p i)) :
    LinearIndependent K (fun α : SuperExp p ↦ pbwMonomial K ℒ b α.val) := by
  rw [_root_.linearIndependent_iff]; intro c hc
  have hev := congrArg (fun u ↦ pbwRep ℒ p b hb u (eVec (K := K) p ⟨0, IsSuperExponent.zero p⟩)) hc
  rw [map_zero, LinearMap.zero_apply, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
    LinearMap.sum_apply] at hev
  simp only [map_smul] at hev
  ext α
  have hα := congrArg (fun v ↦ v α) hev
  have hsum_eval : ∀ (s : Finset (SuperExp p)) (g : SuperExp p → SuperExp p →₀ K),
      (∑ x ∈ s, g x) α = ∑ x ∈ s, g x α := fun s g ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
  rw [zero_apply, hsum_eval, Finset.sum_eq_single α] at hα
  · rw [LinearMap.smul_apply, smul_apply, pbwMonomial_def,
      pbwRep_wordProd_sorted ℒ p b hb (α.val.toMultiset.sort (· ≤ ·)) (Multiset.pairwise_sort _ _)
        (by simpa [Multiset.sort_eq, Finsupp.toMultiset_toFinsupp] using α.property)] at hα
    have heq : (⟨Multiset.toFinsupp ((α.val.toMultiset.sort (· ≤ ·) : List ι) : Multiset ι),
        by simpa [Multiset.sort_eq, Finsupp.toMultiset_toFinsupp] using α.property⟩ : SuperExp p)
            = α := by
      apply Subtype.ext; simp [Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]
    rw [heq, eVec_apply_self, smul_eq_mul, mul_one] at hα; exact hα
  · intro β _ hβα
    rw [LinearMap.smul_apply, smul_apply, pbwMonomial_def,
      pbwRep_wordProd_sorted ℒ p b hb (β.val.toMultiset.sort (· ≤ ·)) (Multiset.pairwise_sort _ _)
        (by simpa [Multiset.sort_eq, Finsupp.toMultiset_toFinsupp] using β.property)]
    have hne : (⟨Multiset.toFinsupp ((β.val.toMultiset.sort (· ≤ ·) : List ι) : Multiset ι),
        by simpa [Multiset.sort_eq, Finsupp.toMultiset_toFinsupp] using β.property⟩ : SuperExp p)
            ≠ α :=
      fun h ↦ hβα (Subtype.ext (by
        simpa [Multiset.sort_eq, Finsupp.toMultiset_toFinsupp] using congrArg Subtype.val h))
    rw [show eVec (K := K) p _ α = 0 from by_contra fun h0 ↦ hne (eVec_ne_zero p h0).symm,
      smul_zero]
  · intro hnot
    rw [Finsupp.notMem_support_iff.mp hnot, zero_smul, LinearMap.zero_apply, zero_apply]

end PBWBracket

end PBWRep

section PBWSpanning

private def wordInvs {ι : Type*} [LinearOrder ι] : List ι → ℕ
  | [] => 0
  | i :: t => t.countP (fun j ↦ decide (j < i)) + wordInvs t

private lemma exists_adj_lt_of_not_pairwise {ι : Type*} [LinearOrder ι] :
    ∀ {w : List ι}, ¬ w.Pairwise (· ≤ ·) → ∃ u a b v, w = u ++ a :: b :: v ∧ b < a
  | [], hw => absurd List.Pairwise.nil hw
  | [_], hw => absurd (List.pairwise_singleton _ _) hw
  | a :: b :: t, hw => by
    by_cases hab : a ≤ b
    · have hnt : ¬ (b :: t).Pairwise (· ≤ ·) := fun ht ↦ hw (List.pairwise_cons.mpr ⟨fun c hc ↦ by
        rcases List.mem_cons.mp hc with rfl | hct
        · exact hab
        · exact hab.trans ((List.pairwise_cons.mp ht).1 c hct), ht⟩)
      obtain ⟨u, x, y, v, heq, hxy⟩ := exists_adj_lt_of_not_pairwise hnt
      exact ⟨a :: u, x, y, v, by simp [heq], hxy⟩
    · exact ⟨[], a, b, t, rfl, lt_of_not_ge hab⟩

private lemma wordInvs_swap_lt {ι : Type*} [LinearOrder ι] (u : List ι) {a b : ι} (v : List ι)
    (hba : b < a) : wordInvs (u ++ b :: a :: v) < wordInvs (u ++ a :: b :: v) := by
  induction u with
  | nil =>
    have hcnt : v.countP (fun j ↦ decide (j < b)) ≤ v.countP (fun j ↦ decide (j < a)) :=
      List.countP_mono_left fun j _ hj ↦ decide_eq_true ((of_decide_eq_true hj).trans hba)
    simp only [List.nil_append, wordInvs, List.countP_cons, decide_eq_true hba,
      decide_eq_false (not_lt.mpr hba.le), ↓reduceIte, Bool.false_eq_true]; omega
  | cons c u ih =>
    simp only [List.cons_append, wordInvs]
    rw [(List.Perm.append_left u (List.Perm.swap a b v)).countP_eq]; omega

private lemma exists_adj_dup_of_pairwise {ι : Type*} [LinearOrder ι] {p : ι → ZMod 2} :
    ∀ {w : List ι}, w.Pairwise (· ≤ ·) → ¬ IsSuperExponent p (Multiset.toFinsupp (w : Multiset ι)) →
      ∃ u a v, w = u ++ a :: a :: v ∧ p a = 1
  | [], _, hne => absurd (by simp) hne
  | [_], _, hne => absurd (fun _ _ ↦ by
      simp only [Multiset.toFinsupp_apply, Multiset.coe_count, List.count_cons, List.count_nil]
      split_ifs <;> omega) hne
  | a :: b :: t, hw, hne => by
    by_cases hdup : a = b ∧ p a = 1
    · exact ⟨[], a, t, by simp [hdup.1], hdup.2⟩
    · have ht : (b :: t).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hw).2
      have hnt : ¬ IsSuperExponent p (Multiset.toFinsupp ((b :: t : List ι) : Multiset ι)) :=
        fun hsub ↦ hne fun i hi ↦ by
          by_cases hia : i = a
          · subst hia; by_cases hab : i = b
            · exact absurd ⟨hab, hi⟩ hdup
            · have hnot : i ∉ b :: t := fun hm ↦ by
                rcases List.mem_cons.mp hm with rfl | hmt
                · exact hab rfl
                · exact hab (le_antisymm ((List.pairwise_cons.mp hw).1 b List.mem_cons_self)
                    ((List.pairwise_cons.mp ht).1 i hmt))
              simp [Multiset.toFinsupp_apply, List.count_eq_zero.mpr hnot]
          · simpa [Multiset.toFinsupp_apply, List.count_cons_of_ne (Ne.symm hia)] using hsub i hi
      obtain ⟨u, c, v, heq, hpc⟩ := exists_adj_dup_of_pairwise ht hnt
      exact ⟨a :: u, c, v, by simp [heq], hpc⟩

variable {K L ι : Type*} [Field K] [CharZero K] [AddCommGroup L] [Module K L]
variable (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
variable [LinearOrder ι] (p : ι → ZMod 2) (b : Module.Basis ι K L)

private noncomputable def pbwSpan : Submodule K (EnvelopingSuperalgebra K ℒ) :=
  Submodule.span K (Set.range fun α : SuperExp p ↦ pbwMonomial K ℒ b α.val)

omit [CharZero K] in
private lemma wordProd_linear_mem {u v : List ι} {d : ℕ}
    (ih : ∀ w : List ι, w.length ≤ d → wordProd K ℒ b w ∈ pbwSpan ℒ p b)
    (hlen : u.length + v.length < d) (x : L) :
    wordProd K ℒ b u * envelopingι K ℒ x * wordProd K ℒ b v ∈ pbwSpan ℒ p b := by
  have hx : x = (b.repr x).sum fun k c ↦ c • b k := by
    rw [← Finsupp.linearCombination_apply, b.linearCombination_repr]
  rw [hx, Finsupp.sum, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  refine Submodule.smul_mem _ _ ?_
  rw [show wordProd K ℒ b u * envelopingι K ℒ (b k) * wordProd K ℒ b v =
    wordProd K ℒ b (u ++ k :: v) by rw [wordProd_append, wordProd_cons, mul_assoc]]
  exact ih (u ++ k :: v) (by simp; omega)

private lemma wordProd_mem_pbwSpan (hb : ∀ i, b i ∈ ℒ (p i)) :
    ∀ (d inv : ℕ) (w : List ι), w.length ≤ d → wordInvs w ≤ inv →
      wordProd K ℒ b w ∈ pbwSpan ℒ p b
  | 0, _, w, hd, _ => by
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hd), wordProd_nil]
    exact Submodule.subset_span ⟨⟨0, IsSuperExponent.zero p⟩, pbwMonomial_zero K ℒ b⟩
  | d + 1, inv, w, hd, hinv => by
    by_cases hlen : w.length ≤ d
    · exact wordProd_mem_pbwSpan hb d (wordInvs w) w hlen le_rfl
    · by_cases hpw : w.Pairwise (· ≤ ·)
      · by_cases hsup : IsSuperExponent p (Multiset.toFinsupp (w : Multiset ι))
        · have hsort : (Multiset.toFinsupp (w : Multiset ι)).toMultiset.sort (· ≤ ·) = w := by
            rw [Multiset.toFinsupp_toMultiset]
            exact ((Multiset.eq_sort_iff (r := (· ≤ ·))).mpr ⟨hpw, rfl⟩).symm
          rw [show wordProd K ℒ b w = pbwMonomial K ℒ b (Multiset.toFinsupp (w : Multiset ι)) by
            rw [pbwMonomial_def, hsort]]
          exact Submodule.subset_span ⟨⟨_, hsup⟩, rfl⟩
        · obtain ⟨u, a, v, rfl, hpa⟩ := exists_adj_dup_of_pairwise hpw hsup
          have hsq : envelopingι K ℒ (b a) * envelopingι K ℒ (b a) =
              (2 : K)⁻¹ • envelopingι K ℒ (bracket ℒ (b a) (b a)) := by
            have hr := envelopingι_supercommutator K ℒ (hpa ▸ hb a) (hpa ▸ hb a)
            rw [koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add, ← two_smul K] at hr
            rw [← hr, inv_smul_smul₀ (by norm_num : (2 : K) ≠ 0)]
          rw [show wordProd K ℒ b (u ++ a :: a :: v) = (2 : K)⁻¹ • (wordProd K ℒ b u *
              envelopingι K ℒ (bracket ℒ (b a) (b a)) * wordProd K ℒ b v) by
            rw [wordProd_append, wordProd_cons, wordProd_cons, ← mul_assoc (envelopingι K ℒ (b a)),
              hsq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← mul_assoc]]
          exact Submodule.smul_mem _ _ (wordProd_linear_mem ℒ p b
            (fun w' hw' ↦ wordProd_mem_pbwSpan hb d (wordInvs w') w' hw' le_rfl)
            (by simp at hd; omega) _)
      · obtain ⟨u, x, y, v, rfl, hyx⟩ := exists_adj_lt_of_not_pairwise hpw
        cases inv with
        | zero => have := wordInvs_swap_lt u v hyx; omega
        | succ inv' =>
          have hcomm : envelopingι K ℒ (b x) * envelopingι K ℒ (b y) =
              koszulSign (p x) (p y) • (envelopingι K ℒ (b y) * envelopingι K ℒ (b x)) +
                envelopingι K ℒ (bracket ℒ (b x) (b y)) :=
            sub_eq_iff_eq_add'.mp (envelopingι_supercommutator K ℒ (hb x) (hb y))
          have hw : wordProd K ℒ b (u ++ x :: y :: v) =
              koszulSign (p x) (p y) • wordProd K ℒ b (u ++ y :: x :: v) +
                wordProd K ℒ b u * envelopingι K ℒ (bracket ℒ (b x) (b y)) *
                  wordProd K ℒ b v := by
            rw [wordProd_append, wordProd_append, wordProd_cons, wordProd_cons, wordProd_cons,
              wordProd_cons, ← mul_assoc (envelopingι K ℒ (b x)),
              ← mul_assoc (envelopingι K ℒ (b y)), hcomm, add_mul, mul_add]
            rcases Int.units_eq_one_or (koszulSign (p x) (p y)) with hu | hu <;>
              simp [hu, mul_assoc]
          rw [hw]; refine add_mem ?_ ?_
          · have hm := wordProd_mem_pbwSpan hb (d + 1) inv' (u ++ y :: x :: v)
              (by simp at hd ⊢; omega) (by have := wordInvs_swap_lt u v hyx; omega)
            rcases Int.units_eq_one_or (koszulSign (p x) (p y)) with hu | hu <;>
              [simpa [hu] using hm; simpa [hu] using neg_mem hm]
          · exact wordProd_linear_mem ℒ p b
              (fun w' hw' ↦ wordProd_mem_pbwSpan hb d (wordInvs w') w' hw' le_rfl)
              (by simp at hd; omega) _

private lemma pbwSpan_eq_top (hb : ∀ i, b i ∈ ℒ (p i)) : pbwSpan ℒ p b = ⊤ := by
  rw [eq_top_iff]
  have hmul : ∀ w : List ι, ∀ u ∈ pbwSpan ℒ p b, wordProd K ℒ b w * u ∈ pbwSpan ℒ p b := by
    intro w u hu
    induction hu using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨α, rfl⟩ := hy; dsimp only; rw [pbwMonomial_def, ← wordProd_append]
      exact wordProd_mem_pbwSpan ℒ p b hb _ _ _ le_rfl le_rfl
    | zero => simp
    | add _ _ _ _ ha hb' => rw [mul_add]; exact add_mem ha hb'
    | smul c _ _ ha => rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c ha
  suffices hall : ∀ u : EnvelopingSuperalgebra K ℒ, u ∈ pbwSpan ℒ p b from fun u _ ↦ hall u
  intro u; induction u using enveloping_induction K ℒ with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨⟨0, IsSuperExponent.zero p⟩,
      pbwMonomial_zero K ℒ b⟩)
  | ι x =>
    have hx : x = (b.repr x).sum fun k c ↦ c • b k := by
      rw [← Finsupp.linearCombination_apply, b.linearCombination_repr]
    rw [hx, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [map_smul]; refine Submodule.smul_mem _ _ ?_
    rw [show envelopingι K ℒ (b k) = wordProd K ℒ b [k] by simp]
    exact wordProd_mem_pbwSpan ℒ p b hb 1 _ [k] le_rfl le_rfl
  | add _ _ ha hb' => exact add_mem ha hb'
  | mul a c ha hc =>
    induction ha using Submodule.span_induction with
    | mem _ hy => obtain ⟨α, rfl⟩ := hy; exact hmul _ c hc
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
    | smul r _ _ h1 => rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ r h1

/-- **Super-PBW Basis Theorem (unified basis)**: for any ordered homogeneous `K`-basis `b` of a
Lie superalgebra `(L, ℒ)` over `[Field K] [CharZero K]`, `pbwMonomial K ℒ b α.1` indexed by
`{f : ι →₀ ℕ // IsSuperExponent p f}` form a `K`-basis of `EnvelopingSuperalgebra K ℒ`. -/
noncomputable def pbwUnifiedBasis (hb : ∀ i, b i ∈ ℒ (p i)) :
    Module.Basis {f : ι →₀ ℕ // IsSuperExponent p f} K (EnvelopingSuperalgebra K ℒ) :=
  Module.Basis.mk (pbwMonomial_linearIndependent ℒ p b hb)
    (by rw [← pbwSpan, pbwSpan_eq_top ℒ p b hb])

@[simp, grind =] theorem pbwUnifiedBasis_apply (hb : ∀ i, b i ∈ ℒ (p i))
    (α : {f : ι →₀ ℕ // IsSuperExponent p f}) :
    pbwUnifiedBasis ℒ p b hb α = pbwMonomial K ℒ b α.val :=
  Module.Basis.mk_apply _ _ α

end PBWSpanning

section SuperPBWTheorems

variable {K L : Type*} [Field K] [CharZero K] [AddCommGroup L] [Module K L]
variable (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]

private noncomputable def splitBasis {ι₀ ι₁ : Type*} (b₀ : Module.Basis ι₀ K ↥(ℒ 0))
    (b₁ : Module.Basis ι₁ K ↥(ℒ 1)) : Module.Basis (ι₀ ⊕ₗ ι₁) K L :=
  ((b₀.prod b₁).map (Submodule.prodEquivOfIsCompl (ℒ 0) (ℒ 1) (Superalgebra.isCompl ℒ))).reindex
    toLex

omit [CharZero K] [LieSuperalgebra K ℒ] in
private lemma splitBasis_inl {ι₀ ι₁ : Type*} (b₀ : Module.Basis ι₀ K ↥(ℒ 0))
    (b₁ : Module.Basis ι₁ K ↥(ℒ 1)) (i : ι₀) : splitBasis ℒ b₀ b₁ (Sum.inlₗ i) = (b₀ i : L) := by
  simp only [splitBasis, Module.Basis.coe_reindex, toLex_symm_eq, Function.comp_apply, ofLex_toLex,
    Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inl, Sum.elim_inl]
  rw [Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero]

omit [CharZero K] [LieSuperalgebra K ℒ] in
private lemma splitBasis_inr {ι₀ ι₁ : Type*} (b₀ : Module.Basis ι₀ K ↥(ℒ 0))
    (b₁ : Module.Basis ι₁ K ↥(ℒ 1)) (j : ι₁) : splitBasis ℒ b₀ b₁ (Sum.inrₗ j) = (b₁ j : L) := by
  simp only [splitBasis, Module.Basis.coe_reindex, toLex_symm_eq, Function.comp_apply, ofLex_toLex,
    Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inr, Sum.elim_inr]
  rw [Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, zero_add]

private def splitParity {ι₀ ι₁ : Type*} (x : ι₀ ⊕ₗ ι₁) : ZMod 2 :=
  Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) (ofLex x)

omit [CharZero K] [LieSuperalgebra K ℒ] in
private lemma splitBasis_mem {ι₀ ι₁ : Type*} (b₀ : Module.Basis ι₀ K ↥(ℒ 0))
    (b₁ : Module.Basis ι₁ K ↥(ℒ 1)) (x : ι₀ ⊕ₗ ι₁) :
    splitBasis ℒ b₀ b₁ x ∈ ℒ (splitParity x) := by
  obtain ⟨i | j, rfl⟩ := toLex.surjective x
  · rw [splitBasis_inl]; exact (b₀ i).property
  · rw [splitBasis_inr]; exact (b₁ j).property

private noncomputable def finsetIndicatorEquiv (ι₁ : Type*) :
    Finset ι₁ ≃ {g : ι₁ →₀ ℕ // ∀ j, g j ≤ 1} where
  toFun s := by
    classical
    refine ⟨Multiset.toFinsupp (s.val : Multiset ι₁), fun j ↦ ?_⟩
    rw [Multiset.toFinsupp_apply]
    by_cases hj : j ∈ s
    · rw [Multiset.count_eq_one_of_mem s.nodup hj]
    · rw [Multiset.count_eq_zero.mpr hj]; exact Nat.zero_le 1
  invFun g := g.val.support
  left_inv s := by
    classical
    ext j
    rw [Finsupp.mem_support_iff, Multiset.toFinsupp_apply, ne_eq, Multiset.count_eq_zero]
    exact not_not
  right_inv g := by
    classical
    apply Subtype.ext; ext j; dsimp only; rw [Multiset.toFinsupp_apply]
    by_cases hj : j ∈ g.val.support
    · have h1 : g.val j = 1 :=
        le_antisymm (g.property j) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
      rw [h1, Multiset.count_eq_one_of_mem g.val.support.nodup (Finset.mem_val.mp hj)]
    · rw [Finsupp.notMem_support_iff.mp hj, Multiset.count_eq_zero.mpr hj]

private noncomputable def sumLexFinsuppEquiv (ι₀ ι₁ : Type*) :
    ((ι₀ →₀ ℕ) × (ι₁ →₀ ℕ)) ≃ (ι₀ ⊕ₗ ι₁ →₀ ℕ) :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm.trans (Finsupp.domCongr toLex).toEquiv

private lemma sumLexFinsuppEquiv_apply {ι₀ ι₁ : Type*} (f₀ : ι₀ →₀ ℕ) (f₁ : ι₁ →₀ ℕ) :
    sumLexFinsuppEquiv ι₀ ι₁ (f₀, f₁) = f₀.mapDomain Sum.inlₗ + f₁.mapDomain Sum.inrₗ := by
  classical
  ext x; obtain ⟨i | j, rfl⟩ := toLex.surjective x <;>
    simp [sumLexFinsuppEquiv, Finsupp.mapDomain_of_notMem_range,
      Finsupp.mapDomain_apply_of_injective (f := Sum.inlₗ (β := ι₁))
        (toLex.injective.comp Sum.inl_injective),
      Finsupp.mapDomain_apply_of_injective (f := Sum.inrₗ (α := ι₀))
        (toLex.injective.comp Sum.inr_injective)]

private lemma sumLexFinsuppEquiv_inl {ι₀ ι₁ : Type*} (f₀ : ι₀ →₀ ℕ) (f₁ : ι₁ →₀ ℕ) (i : ι₀) :
    sumLexFinsuppEquiv ι₀ ι₁ (f₀, f₁) (Sum.inlₗ i) = f₀ i := by simp [sumLexFinsuppEquiv]

private lemma sumLexFinsuppEquiv_inr {ι₀ ι₁ : Type*} (f₀ : ι₀ →₀ ℕ) (f₁ : ι₁ →₀ ℕ) (j : ι₁) :
    sumLexFinsuppEquiv ι₀ ι₁ (f₀, f₁) (Sum.inrₗ j) = f₁ j := by simp [sumLexFinsuppEquiv]

private noncomputable def splitExpEquiv (ι₀ ι₁ : Type*) :
    ((ι₀ →₀ ℕ) × Finset ι₁) ≃ SuperExp (splitParity (ι₀ := ι₀) (ι₁ := ι₁)) :=
  let e1 : ((ι₀ →₀ ℕ) × Finset ι₁) ≃ {q : (ι₀ →₀ ℕ) × (ι₁ →₀ ℕ) // ∀ j, q.2 j ≤ 1} :=
    { toFun := fun m ↦ ⟨(m.1, (finsetIndicatorEquiv ι₁ m.2).val),
        (finsetIndicatorEquiv ι₁ m.2).property⟩
      invFun := fun q ↦ (q.val.1, (finsetIndicatorEquiv ι₁).symm ⟨q.val.2, q.property⟩)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> simp }
  e1.trans ((sumLexFinsuppEquiv ι₀ ι₁).subtypeEquiv fun ⟨_, _⟩ ↦
    ⟨fun h x hx ↦ by
      obtain ⟨i | j, rfl⟩ := toLex.surjective x
      · exact False.elim ((by decide : (0 : ZMod 2) ≠ 1) hx)
      · rw [sumLexFinsuppEquiv_inr]; exact h j,
    fun h j ↦ by simpa only [sumLexFinsuppEquiv_inr] using h (Sum.inrₗ j) rfl⟩)

/-- **Super-Poincaré--Birkhoff--Witt Theorem**: given ordered bases `b₀` of `ℒ 0` and `b₁` of `ℒ 1`
over `[Field K] [CharZero K]`, `pbwSuperMonomial K ℒ b₀ b₁` is a `K`-basis of
`EnvelopingSuperalgebra K ℒ`. -/
noncomputable def pbwBasis {ι₀ ι₁ : Type*} [LinearOrder ι₀] [LinearOrder ι₁]
    (b₀ : Module.Basis ι₀ K ↥(ℒ 0)) (b₁ : Module.Basis ι₁ K ↥(ℒ 1)) :
    Module.Basis ((ι₀ →₀ ℕ) × Finset ι₁) K (EnvelopingSuperalgebra K ℒ) :=
  (pbwUnifiedBasis ℒ splitParity (splitBasis ℒ b₀ b₁) (splitBasis_mem ℒ b₀ b₁)).reindex
    (splitExpEquiv ι₀ ι₁).symm

@[simp, grind =] theorem pbwBasis_apply {ι₀ ι₁ : Type*} [LinearOrder ι₀] [LinearOrder ι₁]
    (b₀ : Module.Basis ι₀ K ↥(ℒ 0)) (b₁ : Module.Basis ι₁ K ↥(ℒ 1))
    (m : (ι₀ →₀ ℕ) × Finset ι₁) : pbwBasis ℒ b₀ b₁ m = pbwSuperMonomial K ℒ b₀ b₁ m := by
  classical
  rw [pbwBasis, Module.Basis.reindex_apply, Equiv.symm_symm, pbwUnifiedBasis_apply, pbwMonomial_def,
    pbwSuperMonomial_def]
  have hval : (splitExpEquiv ι₀ ι₁ m).val =
      m.1.mapDomain Sum.inlₗ + (finsetIndicatorEquiv ι₁ m.2).val.mapDomain Sum.inrₗ := by
    simpa [splitExpEquiv] using sumLexFinsuppEquiv_apply m.1 (finsetIndicatorEquiv ι₁ m.2).val
  have h1 : ((splitExpEquiv ι₀ ι₁ m).val).toMultiset =
      m.1.toMultiset.map Sum.inlₗ + m.2.val.map Sum.inrₗ := by
    rw [hval, Finsupp.toMultiset_add, ← Finsupp.toMultiset_map, ← Finsupp.toMultiset_map]
    have hm2 : (finsetIndicatorEquiv ι₁ m.2).val.toMultiset = m.2.val := by
      ext j
      rw [Finsupp.count_toMultiset]
      simp only [finsetIndicatorEquiv, Equiv.coe_fn_mk, Multiset.toFinsupp_apply]
      congr!
    rw [hm2]
  have hle : ∀ a ∈ m.1.toMultiset.map Sum.inlₗ, ∀ c ∈ m.2.val.map (Sum.inrₗ (α := ι₀)), a ≤ c := by
    simp only [Multiset.mem_map]; rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩; exact Sum.Lex.inl_le_inr i j
  have hsort : ((splitExpEquiv ι₀ ι₁ m).val).toMultiset.sort (· ≤ ·) =
      (m.1.toMultiset.sort (· ≤ ·)).map Sum.inlₗ ++ (m.2.sort (· ≤ ·)).map Sum.inrₗ := by
    rw [h1, Multiset.sort_add _ hle,
      ← Multiset.map_sort Sum.inlₗ m.1.toMultiset (fun a c : ι₀ ↦ a ≤ c)
        (fun a c : ι₀ ⊕ₗ ι₁ ↦ a ≤ c) (fun _ _ _ _ ↦ Sum.Lex.inl_le_inl_iff.symm),
      Finset.sort, ← Multiset.map_sort Sum.inrₗ m.2.val (fun a c : ι₁ ↦ a ≤ c)
        (fun a c : ι₀ ⊕ₗ ι₁ ↦ a ≤ c) (fun _ _ _ _ ↦ Sum.Lex.inr_le_inr_iff.symm)]
  rw [hsort, wordProd_append]
  congr 1 <;> simp [wordProd_def, List.map_map, Function.comp_def, splitBasis_inl, splitBasis_inr]

/-- Linear independence of ordered PBW super-monomials over `[Field K] [CharZero K]`. -/
theorem pbwSuperMonomial_linearIndependent {ι₀ ι₁ : Type*} [LinearOrder ι₀] [LinearOrder ι₁]
    (b₀ : Module.Basis ι₀ K ↥(ℒ 0)) (b₁ : Module.Basis ι₁ K ↥(ℒ 1)) :
    LinearIndependent K (pbwSuperMonomial K ℒ b₀ b₁) :=
  (funext fun m ↦ (pbwBasis_apply ℒ b₀ b₁ m).symm) ▸ (pbwBasis ℒ b₀ b₁).linearIndependent

/-- **Injectivity of `envelopingι`** over any characteristic-zero field `K`. -/
theorem envelopingι_injective : Function.Injective (envelopingι K ℒ) := by
  classical
  let ι₀ := Module.Basis.ofVectorSpaceIndex K ↥(ℒ 0)
  let ι₁ := Module.Basis.ofVectorSpaceIndex K ↥(ℒ 1)
  let _ : LinearOrder ι₀ := IsWellOrder.linearOrder WellOrderingRel
  let _ : LinearOrder ι₁ := IsWellOrder.linearOrder WellOrderingRel
  let b := splitBasis ℒ (Module.Basis.ofVectorSpace K ↥(ℒ 0)) (Module.Basis.ofVectorSpace K ↥(ℒ 1))
  let pbw := pbwUnifiedBasis ℒ splitParity b (splitBasis_mem ℒ _ _)
  let proj₁ : EnvelopingSuperalgebra K ℒ →ₗ[K] L :=
    pbw.constr K fun α ↦ if h : ∃ i, α.val = Finsupp.single i 1 then b (Classical.choose h) else 0
  have hleft : proj₁.comp (envelopingι K ℒ) = LinearMap.id := b.ext fun i ↦ by
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    have hmon : envelopingι K ℒ (b i) = pbw ⟨Finsupp.single i 1, fun k _ ↦ by
        by_cases hki : k = i <;> simp [hki]⟩ := by
      have h1 := pbwMonomial_add_single_of_forall_le K ℒ b (i := i) (g := 0) (by simp)
      rw [add_zero, pbwMonomial_zero, mul_one] at h1; rw [pbwUnifiedBasis_apply, h1]
    rw [hmon]; dsimp only [proj₁]; rw [Module.Basis.constr_basis]
    have hex : ∃ j, (Finsupp.single i 1 : ι₀ ⊕ₗ ι₁ →₀ ℕ) = Finsupp.single j 1 := ⟨i, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hij : Classical.choose hex = i := by_contra fun hne ↦ by
      simpa [Finsupp.single_eq_of_ne (Ne.symm hne)] using
        DFunLike.congr_fun (Classical.choose_spec hex) i
    rw [hij]
  intro x y hxy
  simpa using (LinearMap.congr_fun hleft x).symm.trans
    ((congrArg proj₁ hxy).trans (LinearMap.congr_fun hleft y))

end SuperPBWTheorems


end LieSuperalgebra
