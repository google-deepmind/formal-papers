module

public import PaperLib.Combinatorics.Analytic.ImplicitTreeSeries
public import PaperLib.RingTheory.MvPowerSeries.Rational
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Multivariate Hyper-Catalan Numbers and Implicit Generating Series

This module defines the multivariate Hyper-Catalan numbers `Nat.hyperCatalan` and formal
power series `MvPowerSeries.hyperCatalanSeries` solving the arity-indexed implicit equation
$S = 1 + \sum_{i \in \sigma} X_i S^{p(i)}$ unconditionally for every index type $\sigma$ and
arity map $p : \sigma \to \mathbb{N}$ over any commutative semiring $R$, together with the shared
degree-truncation and restriction helpers needed for the closed-form and Geode developments.

## Main declarations

- `MvPowerSeries.linearVarSum`, `MvPowerSeries.coeff_linearVarSum`,
  `MvPowerSeries.linearVarSum_eq_sum`, `MvPowerSeries.map_linearVarSum`: formal linear sum
  $\sum_{i \in \sigma} X_i$ and its finite specialization.
- `Nat.hyperCatalan`, `Nat.hyperCatalan_zero`, `Nat.hyperCatalan_def`,
  `Nat.hyperCatalan_eq_sum_support`: constructive total-degree recursive definition and
  unfolding identities.
- `MvPowerSeries.hyperCatalanSeries`, `MvPowerSeries.coeff_hyperCatalanSeries`,
  `MvPowerSeries.constantCoeff_hyperCatalanSeries`, `MvPowerSeries.map_hyperCatalanSeries`,
  `MvPowerSeries.hyperCatalanSeries_eq_of_finite`,
  `MvPowerSeries.eq_hyperCatalanSeries_of_finite_iff`: multivariate generating series, implicit
  functional equation over finite variable types, and uniqueness.

## References

* Tewodros Amdeberhan, Doron Zeilberger, *Proofs Of Three Geode Conjectures*, arXiv:2506.17862
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset PowerSeries

namespace MvPowerSeries

/-! ### Degree-truncation helpers and linear variable sum -/

section DegreeHelpers

variable {σ R : Type*}

/-- Right multiplication preserves agreement of multivariate power series up to total degree `n`. -/
theorem coeff_mul_eq_of_le_degree [Semiring R] {f₁ f₂ : MvPowerSeries σ R} {n : ℕ}
    (hf : ∀ e : σ →₀ ℕ, e.degree ≤ n → coeff e f₁ = coeff e f₂) (H : MvPowerSeries σ R) :
    ∀ e : σ →₀ ℕ, e.degree ≤ n → coeff e (H * f₁) = coeff e (H * f₂) := by
  classical
  intro e he
  simp only [coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' : p.1 + p.2 = e := by rwa [← Finset.HasAntidiagonal.mem_antidiagonal]
  have h2 : p.2.degree ≤ n := by
    have hdeg := map_add (Finsupp.degree : (σ →₀ ℕ) →+ ℕ) p.1 p.2
    rw [hp'] at hdeg
    omega
  rw [hf p.2 h2]

/-- Taking the `k`-th power preserves agreement of multivariate power series up to total degree
`n`. -/
theorem coeff_pow_eq_of_le_degree [CommSemiring R] {f g : MvPowerSeries σ R} {n : ℕ}
    (h : ∀ e : σ →₀ ℕ, e.degree ≤ n → coeff e f = coeff e g) (k : ℕ) :
    ∀ e : σ →₀ ℕ, e.degree ≤ n → coeff e (f ^ k) = coeff e (g ^ k) := by
  classical
  induction k with
  | zero => intro e _; simp
  | succ k ih =>
    intro e he
    simp only [pow_succ, coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp' : p.1 + p.2 = e := by rwa [← Finset.HasAntidiagonal.mem_antidiagonal]
    have hdeg := map_add (Finsupp.degree : (σ →₀ ℕ) →+ ℕ) p.1 p.2
    rw [hp'] at hdeg
    rw [ih p.1 (by omega), h p.2 (by omega)]

/-- Coefficient extraction for multiplication on the left by a single indeterminate `X i`. -/
theorem coeff_X_mul_eq [Semiring R] (i : σ) (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    coeff d (X i * f) = if d i = 0 then 0 else coeff (d - Finsupp.single i 1) f := by
  classical
  rw [coeff_mul]
  by_cases hi : d i = 0
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [coeff_X]
    split_ifs with h
    · exfalso; have := congrArg (· i) hp; simp [h] at this; omega
    · exact zero_mul _
  · simp only [hi, ↓reduceIte]
    have hsub : Finsupp.single i 1 + (d - Finsupp.single i 1) = d := by
      ext j
      by_cases hji : j = i
      · subst hji; simp; omega
      · simp [Finsupp.single_eq_of_ne hji]
    rw [Finset.sum_eq_single (Finsupp.single i 1, d - Finsupp.single i 1)]
    · rw [coeff_X, ite_eq_left rfl, one_mul]
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      rw [coeff_X]
      split_ifs with ha
      · exfalso; apply hne; subst ha; refine Prod.ext rfl ?_
        rw [← hab, add_tsub_cancel_left]
      · exact zero_mul _
    · intro hmem; exfalso; apply hmem
      rwa [Finset.HasAntidiagonal.mem_antidiagonal]

/-- Subtracting one from a coordinate in `d.support` strictly decreases total degree. -/
theorem degree_sub_single_one_lt {d : σ →₀ ℕ} {i : σ} (hi : i ∈ d.support) :
    (d - Finsupp.single i 1).degree < d.degree := by
  classical
  have hadd : (d - Finsupp.single i 1) + Finsupp.single i 1 = d :=
    Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi)
  have hdeg := map_add (Finsupp.degree : (σ →₀ ℕ) →+ ℕ) (d - Finsupp.single i 1)
    (Finsupp.single i 1)
  rw [hadd, Finsupp.degree_single] at hdeg
  omega

/-- Subtracting one from a coordinate in `d.support` decreases total degree by `1`. -/
theorem degree_sub_single_one_eq {d : σ →₀ ℕ} {i : σ} (hi : i ∈ d.support) :
    (d - Finsupp.single i 1).degree = d.degree - 1 := by
  classical
  have hadd : (d - Finsupp.single i 1) + Finsupp.single i 1 = d :=
    Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi)
  have hdeg := map_add (Finsupp.degree : (σ →₀ ℕ) →+ ℕ) (d - Finsupp.single i 1)
    (Finsupp.single i 1)
  rw [hadd, Finsupp.degree_single] at hdeg
  omega

private lemma single_one_mem_degree_one {d : σ →₀ ℕ} (hd : d.degree = 1) :
    ∃ i : σ, Finsupp.single i 1 = d := by
  have hset := Set.ext_iff.mp (Finsupp.range_single_one (σ := σ)) d
  simpa [Set.mem_range] using hset.mpr hd

/-- The formal linear sum $\sum_{i \in \sigma} X_i$ of all indeterminates in `MvPowerSeries σ R`,
defined coefficientwise for arbitrary variable types $\sigma$. -/
noncomputable def linearVarSum (σ R : Type*) [Semiring R] : MvPowerSeries σ R :=
  fun d ↦ if d.degree = 1 then 1 else 0

/-- Unfolding formula for `MvPowerSeries.linearVarSum`. -/
theorem linearVarSum_def (σ R : Type*) [Semiring R] :
    linearVarSum σ R = fun d ↦ if d.degree = 1 then 1 else 0 :=
  rfl

/-- Coefficient extraction for `MvPowerSeries.linearVarSum`. -/
@[simp, grind =]
theorem coeff_linearVarSum (σ R : Type*) [Semiring R] (d : σ →₀ ℕ) :
    coeff d (linearVarSum σ R) = if d.degree = 1 then 1 else 0 :=
  rfl

/-- Over a finite index type `σ`, `MvPowerSeries.linearVarSum σ R` equals `∑ i : σ, X i`. -/
@[simp]
theorem linearVarSum_eq_sum (σ R : Type*) [Fintype σ] [Semiring R] :
    linearVarSum σ R = ∑ i : σ, (X i : MvPowerSeries σ R) := by
  classical
  ext d
  rw [coeff_linearVarSum, map_sum]
  by_cases h1 : d.degree = 1
  · simp only [h1, ↓reduceIte]
    rcases single_one_mem_degree_one h1 with ⟨i, rfl⟩
    rw [Finset.sum_eq_single i]
    · simp [coeff_X]
    · intro j _ hji
      rw [coeff_X, ite_eq_right]
      intro hEq
      exact hji ((Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp hEq.symm)
    · simp
  · simp only [h1, ↓reduceIte]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    rw [coeff_X, ite_eq_right]
    rintro rfl
    exact h1 (Finsupp.degree_single i 1)

/-- Applying a ring homomorphism to coefficients preserves `MvPowerSeries.linearVarSum`. -/
@[simp]
theorem map_linearVarSum {S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    (linearVarSum σ R).map f = linearVarSum σ S := by
  ext d
  rw [coeff_map, coeff_linearVarSum, coeff_linearVarSum]
  split_ifs <;> simp

/-- Coefficient of `linearVarSum σ R * F` at multi-index `d`. -/
theorem coeff_linearVarSum_mul [Semiring R] (F : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    coeff d (linearVarSum σ R * F) =
      by classical exact ∑ i ∈ d.support, coeff (d - Finsupp.single i 1) F := by
  classical
  rw [coeff_mul]
  have hstep :
      ∑ p ∈ Finset.antidiagonal d, coeff p.1 (linearVarSum σ R) * coeff p.2 F =
        ∑ p ∈ (Finset.antidiagonal d).filter (fun p ↦ p.1.degree = 1), coeff p.2 F := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coeff_linearVarSum]
    split_ifs with hp1
    · rw [one_mul]
    · rw [zero_mul]
  rw [hstep]
  refine Finset.sum_bij
    (fun p hp ↦ Classical.choose (single_one_mem_degree_one (Finset.mem_filter.mp hp).2))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_) (fun i hi ↦ ?_) (fun p hp ↦ ?_)
  · have hp' := Finset.mem_filter.mp hp
    have hadd : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp'.1
    let i := Classical.choose (single_one_mem_degree_one hp'.2)
    have hi : Finsupp.single i 1 = p.1 := Classical.choose_spec (single_one_mem_degree_one hp'.2)
    change i ∈ d.support
    rw [Finsupp.mem_support_iff, ← hadd, add_apply, ← hi, Finsupp.single_eq_same]
    omega
  · have hp₁' := Finset.mem_filter.mp hp₁
    have hp₂' := Finset.mem_filter.mp hp₂
    have hi₁ : Finsupp.single (Classical.choose (single_one_mem_degree_one hp₁'.2)) 1 = p₁.1 :=
      Classical.choose_spec (single_one_mem_degree_one hp₁'.2)
    have hi₂ : Finsupp.single (Classical.choose (single_one_mem_degree_one hp₂'.2)) 1 = p₂.1 :=
      Classical.choose_spec (single_one_mem_degree_one hp₂'.2)
    have h1 : p₁.1 = p₂.1 := by rw [← hi₁, ← hi₂, hEq]
    have hadd₁ : p₁.1 + p₁.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp₁'.1
    have hadd₂ : p₂.1 + p₂.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp₂'.1
    exact Prod.ext h1 (add_left_cancel (hadd₁.trans (by rw [← hadd₂, h1])))
  · refine ⟨(Finsupp.single i 1, d - Finsupp.single i 1), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      have hadd := Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi)
      rw [add_comm] at hadd
      exact ⟨hadd, Finsupp.degree_single i 1⟩
    · dsimp only
      exact (Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp
        (Classical.choose_spec (single_one_mem_degree_one (Finsupp.degree_single i 1)))
  · have hp' := Finset.mem_filter.mp hp
    have hadd : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp'.1
    have hi : Finsupp.single (Classical.choose (single_one_mem_degree_one hp'.2)) 1 = p.1 :=
      Classical.choose_spec (single_one_mem_degree_one hp'.2)
    have hp2 : p.2 = d - Finsupp.single (Classical.choose (single_one_mem_degree_one hp'.2)) 1 := by
      rw [hi, ← hadd, add_tsub_cancel_left]
    rw [hp2]

/-- Canonical subtype embedding `s ↪ σ` for a finite subset `s : Finset σ`. -/
noncomputable def embSub (s : Finset σ) : s ↪ σ := ⟨Subtype.val, Subtype.val_injective⟩

/-- Unfolding formula for `MvPowerSeries.embSub`. -/
theorem embSub_def (s : Finset σ) :
    (embSub s : s → σ) = Subtype.val := rfl

/-- Evaluating `Finsupp.embDomain (embSub s) e` inside `s` returns `e`. -/
theorem embSub_apply_coe (s : Finset σ) (e : s →₀ ℕ) (x : σ) (hx : x ∈ s) :
    Finsupp.embDomain (embSub s) e x = e ⟨x, hx⟩ :=
  Finsupp.embDomain_apply_self (embSub s) e ⟨x, hx⟩

/-- Embedding `u.subtypeDomain (· ∈ s)` back into `σ →₀ ℕ` recovers `u` when `u.support ⊆ s`. -/
theorem embSub_subtypeDomain {s : Finset σ} {u : σ →₀ ℕ} (hu : u.support ⊆ s) :
    Finsupp.embDomain (embSub s) (u.subtypeDomain (· ∈ s)) = u := by
  ext a
  by_cases ha : a ∈ s
  · exact embSub_apply_coe s _ a ha
  · rw [Finsupp.notMem_support_iff.mp fun hmem ↦ ha (hu hmem),
      Finsupp.embDomain_of_notMem_range]
    rintro ⟨⟨b, hb⟩, rfl⟩
    exact ha hb

/-- Embedding along `embSub s` preserves total degree. -/
theorem degree_embSub (s : Finset σ) (e : s →₀ ℕ) :
    (Finsupp.embDomain (embSub s) e).degree = e.degree := by
  classical
  rw [Finsupp.degree_apply, Finsupp.degree_apply, Finsupp.support_embDomain, Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact Finsupp.embDomain_apply_self (embSub s) e x

/-- Ring homomorphism restricting a multivariate power series in `σ` to the finite subset `s` of
variables (setting all variables outside `s` to `0`). -/
noncomputable def restrictSeries [Semiring R] (s : Finset σ) :
    MvPowerSeries σ R →+* MvPowerSeries s R where
  toFun F e := F (Finsupp.embDomain (embSub s) e)
  map_one' := by
    classical
    ext e
    change coeff (Finsupp.embDomain (embSub s) e) (1 : MvPowerSeries σ R) =
      coeff e (1 : MvPowerSeries s R)
    rw [coeff_one, coeff_one]
    have he0 : Finsupp.embDomain (embSub s) e = 0 ↔ e = 0 := Finsupp.embDomain_eq_zero
    by_cases h : e = 0
    · rw [ite_eq_left h, ite_eq_left (he0.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (mt he0.mp h)]
  map_mul' F G := by
    classical
    let F' : MvPowerSeries s R := fun u ↦ F (Finsupp.embDomain (embSub s) u)
    let G' : MvPowerSeries s R := fun u ↦ G (Finsupp.embDomain (embSub s) u)
    ext e
    change coeff (Finsupp.embDomain (embSub s) e) (F * G) = coeff e (F' * G')
    rw [coeff_mul, coeff_mul]
    have hmem_emb : ∀ u v : σ →₀ ℕ, u + v = Finsupp.embDomain (embSub s) e →
        u.support ⊆ s := fun u v huv a ha ↦ by
      have hle : u ≤ Finsupp.embDomain (embSub s) e := le_iff_exists_add.mpr ⟨v, huv.symm⟩
      have hsup := Finsupp.support_mono hle ha
      rw [Finsupp.support_embDomain, Finset.mem_map] at hsup
      rcases hsup with ⟨⟨b, hb⟩, _, rfl⟩
      exact hb
    refine Finset.sum_bij (fun p _ ↦
        (p.1.subtypeDomain (· ∈ s), p.2.subtypeDomain (· ∈ s)))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
    · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
      rw [← Finsupp.subtypeDomain_add, hp]
      ext ⟨x, hx⟩
      exact embSub_apply_coe s e x hx
    · have hp₁' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp₁
      have hp₂' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp₂
      rcases Prod.mk.inj hEq with ⟨hEq1, hEq2⟩
      have h1 : p₁.1 = p₂.1 := by
        rw [← embSub_subtypeDomain (hmem_emb p₁.1 p₁.2 hp₁'),
          ← embSub_subtypeDomain (hmem_emb p₂.1 p₂.2 hp₂'), hEq1]
      have h2 : p₁.2 = p₂.2 := by
        rw [← embSub_subtypeDomain (hmem_emb p₁.2 p₁.1 (add_comm p₁.1 p₁.2 ▸ hp₁')),
          ← embSub_subtypeDomain (hmem_emb p₂.2 p₂.1 (add_comm p₂.1 p₂.2 ▸ hp₂')), hEq2]
      exact Prod.ext h1 h2
    · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      refine ⟨(Finsupp.embDomain (embSub s) q.1, Finsupp.embDomain (embSub s) q.2), ?_, ?_⟩
      · rw [Finset.HasAntidiagonal.mem_antidiagonal, ← Finsupp.embDomain_add, hq]
      · ext x <;> exact embSub_apply_coe s _ x.val x.property
    · have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      change coeff p.1 F * coeff p.2 G =
        F (Finsupp.embDomain (embSub s) (p.1.subtypeDomain (· ∈ s))) *
          G (Finsupp.embDomain (embSub s) (p.2.subtypeDomain (· ∈ s)))
      rw [embSub_subtypeDomain (hmem_emb p.1 p.2 hp'),
        embSub_subtypeDomain (hmem_emb p.2 p.1 (add_comm p.1 p.2 ▸ hp'))]
      rfl
  map_zero' := by ext e; rfl
  map_add' F G := by ext e; rfl

/-- Coefficient extraction for `MvPowerSeries.restrictSeries`. -/
theorem coeff_restrictSeries [Semiring R] (s : Finset σ) (F : MvPowerSeries σ R)
    (e : s →₀ ℕ) : coeff e (restrictSeries s F) = coeff (Finsupp.embDomain (embSub s) e) F :=
  rfl

/-- Restricting `linearVarSum σ R` to `s` yields `linearVarSum s R`. -/
theorem restrictSeries_linearVarSum [Semiring R] (s : Finset σ) :
    restrictSeries s (linearVarSum σ R) = linearVarSum s R := by
  ext e
  rw [coeff_restrictSeries, coeff_linearVarSum, coeff_linearVarSum, degree_embSub]

end DegreeHelpers

end MvPowerSeries

/-! ### Hyper-Catalan numbers and series -/

namespace Nat

/-- The multivariate Hyper-Catalan number $C_p[d] \in \mathbb{N}$ attached to an arity family
$p : \sigma \to \mathbb{N}$ and multi-index $d : \sigma \to_0 \mathbb{N}$, defined by strong
recursion on `d.degree` from the tree recurrence $S = 1 + \sum_i X_i S^{p(i)}$. -/
noncomputable def hyperCatalan {σ : Type*} (p : σ → ℕ) (d : σ →₀ ℕ) : ℕ :=
  if hdeg : d.degree = 0 then 1
  else
    let f : MvPowerSeries σ ℕ := fun e ↦ if _ : e.degree < d.degree then hyperCatalan p e else 0
    ∑ i ∈ d.support, MvPowerSeries.coeff (d - Finsupp.single i 1) (f ^ p i)
termination_by d.degree

/-- Unfolding formula for `Nat.hyperCatalan` at `0`. -/
@[simp, grind =]
theorem hyperCatalan_zero {σ : Type*} (p : σ → ℕ) : hyperCatalan p 0 = 1 := by
  rw [hyperCatalan, dite_eq_left (by simp)]

end Nat

namespace MvPowerSeries

section HyperCatalanSeries

variable {σ R : Type*}

/-- The multivariate Hyper-Catalan generating series $\mathbf{S}_p \in R\llbracket X_\sigma
\rrbracket$ for an arity map $p : \sigma \to \mathbb{N}$ over a commutative semiring $R$. -/
noncomputable def hyperCatalanSeries (p : σ → ℕ) (R : Type*) [CommSemiring R] :
    MvPowerSeries σ R :=
  fun d ↦ (Nat.hyperCatalan p d : R)

/-- Unfolding formula for `MvPowerSeries.hyperCatalanSeries`. -/
theorem hyperCatalanSeries_def (p : σ → ℕ) (R : Type*) [CommSemiring R] :
    hyperCatalanSeries p R = fun d ↦ (Nat.hyperCatalan p d : R) :=
  rfl

/-- Coefficient extraction for `MvPowerSeries.hyperCatalanSeries`. -/
@[simp, grind =]
theorem coeff_hyperCatalanSeries (p : σ → ℕ) (R : Type*) [CommSemiring R] (d : σ →₀ ℕ) :
    coeff d (hyperCatalanSeries p R) = (Nat.hyperCatalan p d : R) :=
  rfl

/-- The constant coefficient of `MvPowerSeries.hyperCatalanSeries p R` is `1`. -/
@[simp, grind =]
theorem constantCoeff_hyperCatalanSeries (p : σ → ℕ) (R : Type*) [CommSemiring R] :
    constantCoeff (hyperCatalanSeries p R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_hyperCatalanSeries, Nat.hyperCatalan_zero,
    Nat.cast_one]

/-- Base change on coefficients commutes with `MvPowerSeries.hyperCatalanSeries`. -/
@[simp]
theorem map_hyperCatalanSeries {S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : σ → ℕ) :
    (hyperCatalanSeries p R).map f = hyperCatalanSeries p S := by
  ext d
  simp

/-- Definitional formula for `Nat.hyperCatalan`. -/
theorem _root_.Nat.hyperCatalan_def (p : σ → ℕ) (d : σ →₀ ℕ) :
    Nat.hyperCatalan p d =
      by classical
      exact if d = 0 then 1
      else ∑ i ∈ d.support,
        coeff (d - Finsupp.single i 1) (hyperCatalanSeries p ℕ ^ p i) := by
  classical
  by_cases hd : d = 0
  · subst hd; simp
  · rw [ite_eq_right hd]
    have hdeg_pos : 0 < d.degree :=
      Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff d).mp hd)
    conv_lhs => rw [Nat.hyperCatalan]
    rw [dite_eq_right hdeg_pos.ne']
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    refine coeff_pow_eq_of_le_degree ?_ (p i) (d - Finsupp.single i 1) le_rfl
    intro e he
    change (if _ : e.degree < d.degree then Nat.hyperCatalan p e else 0) = Nat.hyperCatalan p e
    rw [dite_eq_left (Nat.lt_of_le_of_lt he (degree_sub_single_one_lt hi))]

/-- Recurrence formula for `Nat.hyperCatalan p d` when `d ≠ 0`. -/
theorem _root_.Nat.hyperCatalan_eq_sum_support (p : σ → ℕ) {d : σ →₀ ℕ} (hd : d ≠ 0) :
    Nat.hyperCatalan p d =
      ∑ i ∈ d.support, coeff (d - Finsupp.single i 1) (hyperCatalanSeries p ℕ ^ p i) := by
  rw [Nat.hyperCatalan_def, ite_eq_right hd]

/-- Restricting `hyperCatalanSeries p ℕ` to a finite subset `s` gives the Hyper-Catalan series
for the restricted arity family `fun i : s ↦ p i.1`. -/
theorem restrictSeries_hyperCatalanSeries (s : Finset σ) (p : σ → ℕ) :
    restrictSeries s (hyperCatalanSeries p ℕ) = hyperCatalanSeries (fun i : s ↦ p i.val) ℕ := by
  classical
  ext e
  induction hn : e.degree using Nat.strong_induction_on generalizing e with
  | ind n ih =>
    by_cases he : e = 0
    · subst he
      rw [coeff_restrictSeries, Finsupp.embDomain_zero]
      simp
    · have hemb_ne : Finsupp.embDomain (embSub s) e ≠ 0 :=
        mt Finsupp.embDomain_eq_zero.mp he
      rw [coeff_restrictSeries, coeff_hyperCatalanSeries, coeff_hyperCatalanSeries]
      rw [Nat.hyperCatalan_eq_sum_support p hemb_ne,
        Nat.hyperCatalan_eq_sum_support (fun i : s ↦ p i.val) he, Finsupp.support_embDomain,
        Finset.sum_map]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hsub_eq : Finsupp.embDomain (embSub s) e - Finsupp.single i.val 1 =
          Finsupp.embDomain (embSub s) (e - Finsupp.single i 1) := by
        ext a
        rw [Finsupp.coe_tsub, Pi.sub_apply]
        by_cases ha : a ∈ s
        · by_cases hia : a = i.val
          · subst hia
            rw [Finsupp.single_eq_same, embSub_apply_coe s e i.val i.property,
              embSub_apply_coe s _ i.val i.property, Finsupp.coe_tsub, Pi.sub_apply,
              Finsupp.single_eq_same]
          · have hne : (⟨a, ha⟩ : s) ≠ i := fun h ↦ hia (congrArg Subtype.val h)
            rw [Finsupp.single_eq_of_ne hia, embSub_apply_coe s e a ha,
              embSub_apply_coe s _ a ha, Finsupp.coe_tsub, Pi.sub_apply,
              Finsupp.single_eq_of_ne hne]
        · have hnot : a ∉ Set.range (embSub s) := by
            rintro ⟨⟨b, hb⟩, rfl⟩
            exact ha hb
          have hia : a ≠ i.val := fun h ↦ ha (h ▸ i.property)
          rw [Finsupp.single_eq_of_ne hia,
            Finsupp.embDomain_of_notMem_range _ _ _ hnot,
            Finsupp.embDomain_of_notMem_range _ _ _ hnot, tsub_zero]
      have hdeg_lt : (e - Finsupp.single i 1).degree < n := by
        rw [← hn]
        exact degree_sub_single_one_lt hi
      change coeff (Finsupp.embDomain (embSub s) e - Finsupp.single i.val 1)
          (hyperCatalanSeries p ℕ ^ p i.val) =
        coeff (e - Finsupp.single i 1) (hyperCatalanSeries (fun j : s ↦ p j.val) ℕ ^ p i.val)
      rw [hsub_eq]
      have hrm : coeff (Finsupp.embDomain (embSub s) (e - Finsupp.single i 1))
          (hyperCatalanSeries p ℕ ^ p i.val) =
          coeff (e - Finsupp.single i 1) (restrictSeries s (hyperCatalanSeries p ℕ) ^ p i.val) := by
        rw [← coeff_restrictSeries, map_pow]
      rw [hrm]
      refine coeff_pow_eq_of_le_degree ?_ (p i.val) (e - Finsupp.single i 1) le_rfl
      intro u hu
      exact ih u.degree (Nat.lt_of_le_of_lt hu hdeg_lt) u rfl

/-- Over a finite variable type $\sigma$, `MvPowerSeries.hyperCatalanSeries p R` satisfies the
defining implicit polynomial equation $S = 1 + \sum_{i \in \sigma} X_i S^{p(i)}$. -/
theorem hyperCatalanSeries_eq_of_finite [Fintype σ] [CommSemiring R] (p : σ → ℕ) :
    hyperCatalanSeries p R =
      1 + ∑ i : σ, (X i : MvPowerSeries σ R) * hyperCatalanSeries p R ^ p i := by
  classical
  have hnat : hyperCatalanSeries p ℕ =
      1 + ∑ i : σ, (X i : MvPowerSeries σ ℕ) * hyperCatalanSeries p ℕ ^ p i := by
    ext d
    by_cases hd : d = 0
    · subst hd
      simp [coeff_zero_eq_constantCoeff, map_sum]
    · rw [coeff_hyperCatalanSeries, Nat.hyperCatalan_eq_sum_support p hd, map_add, coeff_one,
        ite_eq_right hd, zero_add, map_sum]
      have hsupp :
          ∑ i : σ, coeff d ((X i : MvPowerSeries σ ℕ) * hyperCatalanSeries p ℕ ^ p i) =
            ∑ i ∈ d.support,
              coeff (d - Finsupp.single i 1) (hyperCatalanSeries p ℕ ^ p i) := by
        rw [← Finset.sum_filter_of_ne (p := fun i ↦ i ∈ d.support)]
        · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [coeff_X_mul_eq, ite_eq_right (Finsupp.mem_support_iff.mp hi)]
        · intro i _ hne
          rw [coeff_X_mul_eq] at hne
          by_cases hdi : d i = 0
          · simp [hdi] at hne
          · exact Finsupp.mem_support_iff.mpr hdi
      exact hsupp.symm
  have hmap := congrArg (MvPowerSeries.map (Nat.castRingHom R)) hnat
  simpa [map_add, map_one, map_sum, map_mul, map_X, map_pow, map_hyperCatalanSeries] using hmap

/-- Uniqueness of the multivariate Hyper-Catalan series over a finite index type $\sigma$ and any
commutative semiring $R$. -/
theorem eq_hyperCatalanSeries_of_finite_iff [Fintype σ] [CommSemiring R] (p : σ → ℕ)
    {F : MvPowerSeries σ R} :
    F = hyperCatalanSeries p R ↔
      F = 1 + ∑ i : σ, (X i : MvPowerSeries σ R) * F ^ p i := by
  classical
  refine ⟨by rintro rfl; exact hyperCatalanSeries_eq_of_finite p, fun hF ↦ ?_⟩
  ext d
  induction hn : d.degree using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    cases n with
    | zero =>
      have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).mp hn
      subst hd0
      have hF0 : coeff 0 F = 1 := by
        have hc := congrArg (coeff 0) hF
        simpa [coeff_zero_eq_constantCoeff, map_sum] using hc
      rw [hF0, coeff_hyperCatalanSeries, Nat.hyperCatalan_zero, Nat.cast_one]
    | succ m =>
      have hdne : d ≠ 0 := fun hd0 ↦ by simp [hd0] at hn
      rw [hF, hyperCatalanSeries_eq_of_finite p]
      simp only [map_add, coeff_one, ite_eq_right hdne, zero_add, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coeff_X_mul_eq, coeff_X_mul_eq]
      split_ifs with hdi
      · rfl
      · have hdeg : (d - Finsupp.single i 1).degree ≤ m := by
          rw [degree_sub_single_one_eq (Finsupp.mem_support_iff.mpr hdi), hn]
          exact Nat.le_refl m
        refine coeff_pow_eq_of_le_degree (fun e he ↦ ih e.degree (by omega) e rfl) (p i) _ hdeg

end HyperCatalanSeries

end MvPowerSeries
