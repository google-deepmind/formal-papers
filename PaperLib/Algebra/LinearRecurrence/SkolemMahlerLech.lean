/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.LinearRecurrence.Basic
public import Mathlib.FieldTheory.RatFunc.Basic

import PaperLib.NumberTheory.Padics.BinomialPowerSeries
import PaperLib.NumberTheory.Padics.CasselsEmbedding
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The Skolem–Mahler–Lech Theorem

This module proves the **Skolem–Mahler–Lech theorem** over arbitrary fields of characteristic zero:
for every C-finite sequence $u : \mathbb{N} \to K$ (equivalently, every solution of a homogeneous
constant-coefficient linear recurrence over $K$), the zero set $\{n \in \mathbb{N} : u(n) = 0\}$ is
the union of a finite set and finitely many infinite arithmetic progressions
(`LinearRecurrence.IsSkolemZeroSet`).

The proof follows Lech's $p$-adic method (Skolem 1934, Mahler 1935, Lech 1953) via three Layer 2–3
pillars:
1. **Closed form** (`PaperLib.Algebra.LinearRecurrence.Basic`): passing to `AlgebraicClosure K`,
   express $u(n) = \sum_{\theta \in R} P_\theta(n) \theta^n$ for all $n \ge m_0$ with finite
   $R \subseteq \overline{K}^\times$.
2. **Cassels' $p$-adic embedding** (`PaperLib.NumberTheory.Padics.CasselsEmbedding`): embed the
   finitely generated subfield $\mathbb{Q}(T \cup R) \hookrightarrow \mathbb{Q}_p$ for an odd prime
   $p > 2$ so that all polynomial coefficients lie in $\mathbb{Z}_p$ and every root $\theta \in R$
   maps into $\mathbb{Z}_p^\times$.
3. **Binomial power series and Strassmann's theorem**
   (`PaperLib.NumberTheory.Padics.BinomialPowerSeries`,
   `TauCeti.RingTheory.PowerSeries.Weierstrass.Strassmann`): with $M = p - 1$, Fermat's little
   theorem gives $|\psi(\theta)^M - 1|_p \le p^{-1}$, so each residue-class subsequence
   $k \mapsto \psi(u(m_0 + r + M k))$ is interpolated by a restricted power series
   $F_r \in \mathbb{Q}_p\llbracket X \rrbracket$, which either vanishes identically or has finitely
   many zeros in $\mathbb{Z}_p$.

We also establish the common-modulus dichotomy for Skolem zero sets, a Dirichlet prime-progression
corollary showing that a C-finite sequence vanishing at all but finitely many odd primes must
vanish along $\{1 + M k : k \ge K_0\}$ for some $M > 0$, a concrete positive witness over `ℚ`, and
Lech's positive-characteristic counterexample $u(n) = (1 + X)^n + X^n + 1$ over `(ZMod 2)⟮X⟯` whose
zero set is $\{2^k : k \in \mathbb{N}\}$, proving sharpness of the characteristic-zero hypothesis.

## Main declarations

* `LinearRecurrence.arithProg`, `LinearRecurrence.arithProg_def`,
  `LinearRecurrence.mem_arithProg_iff`: infinite arithmetic progression
  $\{a + d k : k \in \mathbb{N}\}$.
* `LinearRecurrence.IsSkolemZeroSet`, `LinearRecurrence.isSkolemZeroSet_iff`,
  `LinearRecurrence.isSkolemZeroSet_finite`, `LinearRecurrence.isSkolemZeroSet_arithProg`,
  `LinearRecurrence.IsSkolemZeroSet.union`, `LinearRecurrence.IsSkolemZeroSet.of_eventually_eq`:
  Skolem zero-set predicate and structural API.
* `LinearRecurrence.IsSkolemZeroSet.exists_common_modulus_dichotomy`: common-modulus eventual
  periodicity dichotomy for Skolem zero sets.
* `LinearRecurrence.IsSolution.isSkolemZeroSet_zeroSet`,
  `LinearRecurrence.IsCFinite.isSkolemZeroSet_zeroSet`: the Skolem–Mahler–Lech theorem over any
  field of characteristic zero.
* `LinearRecurrence.IsCFinite.exists_common_modulus_dichotomy`: common-modulus dichotomy for the
  zero set of a C-finite sequence.
* `IsCFinite.exists_pos_modulus_eventually_one_add_mul_eq_zero_of_cofinite_odd_prime`:
  Dirichlet-progression corollary for C-finite sequences vanishing at all but finitely many odd
  primes.
* `LinearRecurrence.alternating_isCFinite_and_zeroSet_eq_arithProg`: positive witness over `ℚ`.
* `LinearRecurrence.exists_isCFinite_ratFunc_zmod_two_not_isSkolemZeroSet`: positive-characteristic
  sharpness counterexample over `(ZMod 2)⟮X⟯`.

## References

* Olivier Carton, Jean-Michel Couvreur, Martin Delacourt, Nicolas Ollinger, *Linear Recurrence
  Sequence Automata and the Addition of Abstract Numeration Systems*, arXiv:2406.09868 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Polynomial

namespace LinearRecurrence

/-! ### 1. Arithmetic progressions and Skolem zero sets -/

/-- The infinite arithmetic progression `{a + d * k | k : ℕ}` in `ℕ`. -/
def arithProg (a d : ℕ) : Set ℕ :=
  {n : ℕ | ∃ k : ℕ, n = a + d * k}

/-- Definitional unfolding of `LinearRecurrence.arithProg`. -/
theorem arithProg_def (a d : ℕ) :
    arithProg a d = {n : ℕ | ∃ k : ℕ, n = a + d * k} :=
  rfl

/-- Membership characterization for `LinearRecurrence.arithProg`. -/
@[simp, grind =]
theorem mem_arithProg_iff {a d n : ℕ} :
    n ∈ arithProg a d ↔ ∃ k : ℕ, n = a + d * k :=
  Iff.rfl

/-- A subset `S ⊆ ℕ` is a *Skolem zero set* if it is the union of a finite set `F` and finitely
many arithmetic progressions `arithProg p.1 p.2` with positive common differences `0 < p.2`. -/
def IsSkolemZeroSet (S : Set ℕ) : Prop :=
  ∃ (F : Finset ℕ) (P : Finset (ℕ × ℕ)),
    (∀ p ∈ P, 0 < p.2) ∧ S = (F : Set ℕ) ∪ ⋃ p ∈ P, arithProg p.1 p.2

/-- Defining characterization of `LinearRecurrence.IsSkolemZeroSet`. -/
theorem isSkolemZeroSet_iff (S : Set ℕ) :
    IsSkolemZeroSet S ↔
      ∃ (F : Finset ℕ) (P : Finset (ℕ × ℕ)),
        (∀ p ∈ P, 0 < p.2) ∧ S = (F : Set ℕ) ∪ ⋃ p ∈ P, arithProg p.1 p.2 :=
  Iff.rfl

/-- Every finite subset of `ℕ` is a Skolem zero set. -/
theorem isSkolemZeroSet_finite {S : Set ℕ} (hS : S.Finite) : IsSkolemZeroSet S :=
  ⟨hS.toFinset, ∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp⟩

/-- Every arithmetic progression with positive common difference is a Skolem zero set. -/
theorem isSkolemZeroSet_arithProg (a : ℕ) {d : ℕ} (hd : 0 < d) :
    IsSkolemZeroSet (arithProg a d) :=
  ⟨∅, {(a, d)}, fun p hp ↦ by simpa [Finset.mem_singleton.mp hp] using hd, by simp⟩

/-- The union of two Skolem zero sets is a Skolem zero set. -/
theorem IsSkolemZeroSet.union {S₁ S₂ : Set ℕ}
    (h₁ : IsSkolemZeroSet S₁) (h₂ : IsSkolemZeroSet S₂) :
    IsSkolemZeroSet (S₁ ∪ S₂) := by
  classical
  obtain ⟨F₁, P₁, hP₁, rfl⟩ := h₁
  obtain ⟨F₂, P₂, hP₂, rfl⟩ := h₂
  refine ⟨F₁ ∪ F₂, P₁ ∪ P₂, fun p hp ↦ (Finset.mem_union.mp hp).elim (hP₁ p) (hP₂ p), ?_⟩
  ext n
  simp only [Set.mem_union, Finset.mem_coe, Finset.mem_union, Set.mem_iUnion]
  exact ⟨by rintro ((h | ⟨p, hp, hn⟩) | (h | ⟨p, hp, hn⟩)) <;>
      first | exact Or.inl (Or.inl h) | exact Or.inl (Or.inr h) |
        exact Or.inr ⟨p, Or.inl hp, hn⟩ | exact Or.inr ⟨p, Or.inr hp, hn⟩,
    by rintro ((h | h) | ⟨p, hp | hp, hn⟩) <;>
      first | exact Or.inl (Or.inl h) | exact Or.inr (Or.inl h) |
        exact Or.inl (Or.inr ⟨p, hp, hn⟩) | exact Or.inr (Or.inr ⟨p, hp, hn⟩)⟩

/-- A finite union of Skolem zero sets is a Skolem zero set. -/
theorem isSkolemZeroSet_biUnion {ι : Type*} (s : Finset ι) {f : ι → Set ℕ}
    (hf : ∀ i ∈ s, IsSkolemZeroSet (f i)) :
    IsSkolemZeroSet (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isSkolemZeroSet_finite (Set.finite_empty (α := ℕ))
  | @insert a s _ ih =>
    simpa [Set.biUnion_insert] using (hf a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- A subset of `ℕ` that agrees with a Skolem zero set from some threshold `N₀` onward is itself
a Skolem zero set. -/
theorem IsSkolemZeroSet.of_eventually_eq {S T : Set ℕ} (hS : IsSkolemZeroSet S)
    {N₀ : ℕ} (hST : ∀ n, N₀ ≤ n → (n ∈ S ↔ n ∈ T)) :
    IsSkolemZeroSet T := by
  classical
  obtain ⟨F, P, hP, rfl⟩ := hS
  let F_tail : Finset ℕ := (P.biUnion fun p ↦ (Finset.range N₀).image fun k ↦ p.1 + p.2 * k).filter
    (N₀ ≤ ·)
  refine ⟨((Finset.range N₀).filter (· ∈ T)) ∪ (F.filter (N₀ ≤ ·)) ∪ F_tail,
    P.image fun p ↦ (p.1 + p.2 * N₀, p.2), ?_, ?_⟩
  · rintro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; exact hP p hp
  · ext n
    simp only [Set.mem_union, Finset.mem_coe, Finset.mem_union, Finset.mem_filter,
      Finset.mem_range, Finset.mem_biUnion, Finset.mem_image, Set.mem_iUnion, mem_arithProg_iff,
      F_tail]
    constructor
    · intro hnT
      by_cases hn : n < N₀
      · exact Or.inl (Or.inl (Or.inl ⟨hn, hnT⟩))
      · push Not at hn
        rcases (hST n hn).mpr hnT with hnF | hnP
        · exact Or.inl (Or.inl (Or.inr ⟨hnF, hn⟩))
        · obtain ⟨p, hp, k, rfl⟩ := by simpa only [Set.mem_iUnion, mem_arithProg_iff] using hnP
          by_cases hk : k < N₀
          · exact Or.inl (Or.inr ⟨⟨p, hp, k, hk, rfl⟩, hn⟩)
          · refine Or.inr ⟨(p.1 + p.2 * N₀, p.2), ⟨p, hp, rfl⟩, k - N₀, ?_⟩
            have := Nat.add_sub_cancel' (Nat.le_of_not_lt hk)
            nlinarith
    · rintro ((((⟨-, hnT⟩ | ⟨hnF, hn⟩) | ⟨⟨p, hp, k, -, rfl⟩, hn⟩)) | ⟨_, ⟨p, hp, rfl⟩, k, rfl⟩)
      · exact hnT
      · exact (hST n hn).mp (Set.mem_union_left _ hnF)
      · exact (hST _ hn).mp (Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨p, hp, ⟨k, rfl⟩⟩))
      · have hge : N₀ ≤ p.1 + p.2 * N₀ + p.2 * k := by nlinarith [hP p hp]
        exact (hST _ hge).mp (Set.mem_union_right _
          (Set.mem_iUnion₂.mpr ⟨p, hp, ⟨N₀ + k, by ring⟩⟩))

/-- **Common-modulus dichotomy for Skolem zero sets.** If `S ⊆ ℕ` is a Skolem zero set, then there
exist a positive modulus `M > 0` and a threshold `N₀ : ℕ` such that every residue class `r < M` is
eventually either wholly contained in `S` or wholly disjoint from `S` past `N₀`. -/
theorem IsSkolemZeroSet.exists_common_modulus_dichotomy {S : Set ℕ} (hS : IsSkolemZeroSet S) :
    ∃ M N₀ : ℕ, 0 < M ∧
      ∀ r < M,
        (∀ k : ℕ, N₀ ≤ r + M * k → r + M * k ∈ S) ∨
        (∀ k : ℕ, N₀ ≤ r + M * k → r + M * k ∉ S) := by
  classical
  obtain ⟨F, P, hP, rfl⟩ := hS
  let M : ℕ := ∏ p ∈ P, p.2
  have hM_pos : 0 < M := Finset.prod_pos fun p hp ↦ hP p hp
  let N₀ : ℕ := max (F.sup id + 1) (P.sup Prod.fst)
  refine ⟨M, N₀, hM_pos, fun r _ ↦ ?_⟩
  by_cases hex : ∃ p ∈ P, p.1 ≡ r [MOD p.2]
  · left
    obtain ⟨p, hp, hmod⟩ := hex
    obtain ⟨c, hc⟩ : p.2 ∣ M := Finset.dvd_prod_of_mem Prod.snd hp
    intro k hk
    have hge_p1 : p.1 ≤ r + M * k := by
      have : p.1 ≤ P.sup Prod.fst := Finset.le_sup (f := Prod.fst) hp; omega
    have hmod' : p.1 ≡ r + M * k [MOD p.2] :=
      hmod.trans (by rw [hc, mul_assoc, Nat.ModEq, Nat.add_mul_mod_self_left])
    obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hge_p1).mp hmod'
    exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨p, hp, ⟨m, by omega⟩⟩)
  · right
    intro k hk hmem
    rcases hmem with hF | hU
    · have : r + M * k ≤ F.sup id := Finset.le_sup (f := id) hF; omega
    · obtain ⟨p, hp, m, hm⟩ := by simpa only [Set.mem_iUnion, mem_arithProg_iff] using hU
      obtain ⟨c, hc⟩ : p.2 ∣ M := Finset.dvd_prod_of_mem Prod.snd hp
      have h1 : p.1 ≡ r + M * k [MOD p.2] := by rw [hm, Nat.ModEq, Nat.add_mul_mod_self_left]
      have h2 : r + M * k ≡ r [MOD p.2] := by
        rw [hc, mul_assoc, Nat.ModEq, Nat.add_mul_mod_self_left]
      exact hex ⟨p, hp, h1.trans h2⟩

/-! ### 2. $p$-adic Fermat congruence and Skolem–Mahler–Lech theorem -/

private lemma padic_isLogExpConvergent_pow_sub_one {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {z : ℚ_[p]} (hz : ‖z‖ = 1) :
    Padic.IsLogExpConvergent (z ^ (p - 1) - 1) := by
  refine Padic.isLogExpConvergent_of_norm_le_inv hp2 ?_
  let u : ℤ_[p] := ⟨z, hz.le⟩
  have hu_ne : PadicInt.toZMod u ≠ 0 := fun h0 ↦ by
    have hlt : ‖u‖ < 1 := by
      rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton,
        ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
      exact h0
    have : ‖u‖ = 1 := hz
    linarith
  have hdvd : (p : ℤ_[p]) ∣ (u ^ (p - 1) - 1) := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, map_sub, map_pow, map_one, ZMod.pow_card_sub_one_eq_one hu_ne, sub_self]
  obtain ⟨w, hw⟩ := hdvd
  have hcoe : z ^ (p - 1) - 1 = (p : ℚ_[p]) * (w : ℚ_[p]) := by
    have h := congrArg PadicInt.Coe.ringHom hw
    rwa [map_sub, map_pow, map_one, map_mul, map_natCast] at h
  rw [hcoe, norm_mul, Padic.norm_p]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one w)

private lemma isRestricted_one_sum_poly_mul_oneAddPowSeries {p : ℕ} [Fact p.Prime]
    {ι : Type*} (s : Finset ι) (Q : ι → Polynomial ℚ_[p]) (c a : ι → ℚ_[p])
    (ha : ∀ θ ∈ s, Padic.IsLogExpConvergent (a θ)) :
    (∑ θ ∈ s, ((Q θ : PowerSeries ℚ_[p]) * PowerSeries.C (c θ) *
      Padic.oneAddPowSeries (a θ))).IsRestricted 1 :=
  MvPowerSeries.IsRestricted.sum fun θ hθ ↦
    ((TauCeti.PowerSeries.isRestricted_polynomial (Q θ)).mul
      (PowerSeries.isRestricted_C 1 (c θ))).mul (Padic.isRestricted_one_oneAddPowSeries (ha θ hθ))

private lemma evalAt_sum_poly_mul_oneAddPowSeries_natCast {p : ℕ} [Fact p.Prime]
    {ι : Type*} (s : Finset ι) (Q : ι → Polynomial ℚ_[p]) (c a : ι → ℚ_[p])
    (ha : ∀ θ ∈ s, Padic.IsLogExpConvergent (a θ)) (k : ℕ) :
    (∑ θ ∈ s, ((Q θ : PowerSeries ℚ_[p]) * PowerSeries.C (c θ) *
      Padic.oneAddPowSeries (a θ))).evalAt (k : ℚ_[p]) =
      ∑ θ ∈ s, (Q θ).eval (k : ℚ_[p]) * c θ * (1 + a θ) ^ k := by
  have hk : ‖(k : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) (k : ℤ)
  rw [PowerSeries.IsRestricted.evalAt_sum s (fun θ hθ ↦
    ((TauCeti.PowerSeries.isRestricted_polynomial (Q θ)).mul
      (PowerSeries.isRestricted_C 1 (c θ))).mul
      (Padic.isRestricted_one_oneAddPowSeries (ha θ hθ))) hk]
  refine Finset.sum_congr rfl fun θ hθ ↦ ?_
  have h1 : (Q θ : PowerSeries ℚ_[p]).IsRestricted 1 :=
    TauCeti.PowerSeries.isRestricted_polynomial (Q θ)
  have h2 : (PowerSeries.C (c θ)).IsRestricted 1 := PowerSeries.isRestricted_C 1 (c θ)
  have h12 : ((Q θ : PowerSeries ℚ_[p]) * PowerSeries.C (c θ)).IsRestricted 1 := h1.mul h2
  have h3 : (Padic.oneAddPowSeries (a θ)).IsRestricted 1 :=
    Padic.isRestricted_one_oneAddPowSeries (ha θ hθ)
  rw [PowerSeries.IsRestricted.evalAt_mul h12 h3 hk, PowerSeries.IsRestricted.evalAt_mul h1 h2 hk,
    PowerSeries.evalAt_coe, PowerSeries.evalAt_C, Padic.evalAt_oneAddPowSeries_natCast (ha θ hθ) k,
    Polynomial.coe_aeval_eq_eval, Algebra.algebraMap_self_apply]

/-- **The Skolem–Mahler–Lech theorem** (fixed recurrence form). Over any field `K` of
characteristic zero, the zero set `{n : ℕ | u n = 0}` of every solution `u` of a linear recurrence
`E` is a Skolem zero set (the union of a finite set and finitely many arithmetic progressions of
positive common difference). -/
theorem IsSolution.isSkolemZeroSet_zeroSet {K : Type*} [Field K] [CharZero K]
    {E : LinearRecurrence K} {u : ℕ → K} (hu : E.IsSolution u) :
    IsSkolemZeroSet {n : ℕ | u n = 0} := by
  classical
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  let E_L : LinearRecurrence L := E.map ι
  let u_L : ℕ → L := ι ∘ u
  have hu_L : E_L.IsSolution u_L := hu.map ι
  have hzero_eq : {n : ℕ | u n = 0} = {n : ℕ | u_L n = 0} := by
    ext n; simp only [Set.mem_ofPred_eq, u_L, Function.comp_apply]
    exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ ι.injective (by rwa [map_zero])⟩
  rw [hzero_eq]
  obtain ⟨P, -, hPeq⟩ := (isSolution_iff_exists_eq_sum_eval_mul_pow_of_ge_rootMultiplicity_zero
    E_L (IsAlgClosed.splits E_L.charPoly)).mp hu_L
  set m₀ : ℕ := E_L.charPoly.rootMultiplicity 0
  set R : Finset L := E_L.charPoly.roots.toFinset.erase 0
  have hR_ne : ∀ θ ∈ R, θ ≠ 0 := fun θ hθ ↦ (Finset.mem_erase.mp hθ).1
  let T : Finset L := R ∪ R.biUnion fun θ ↦ (P θ).support.image (P θ).coeff
  obtain ⟨p, hp_fact, hp_gt2, ψ, -, hψR⟩ := Padic.exists_prime_gt_and_fieldHom_padic T R hR_ne 2
  have hp2 : p ≠ 2 := by omega
  let F_sub : IntermediateField ℚ L := IntermediateField.adjoin ℚ ((T ∪ R : Finset L) : Set L)
  have hθ_mem : ∀ θ ∈ R, θ ∈ F_sub := fun θ hθ ↦
    IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr (Finset.mem_union_right T hθ))
  have hcoeff_mem : ∀ θ ∈ R, ∀ j : ℕ, (P θ).coeff j ∈ F_sub := fun θ hθ j ↦ by
    by_cases hj : j ∈ (P θ).support
    · exact IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr
        (Finset.mem_union_left R (Finset.mem_union_right R
          (Finset.mem_biUnion.mpr ⟨θ, hθ, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩))))
    · rw [Polynomial.notMem_support_iff.mp hj]; exact zero_mem F_sub
  let θ_sub : R → F_sub := fun θ ↦ ⟨θ.val, hθ_mem θ.val θ.property⟩
  let z : R → ℚ_[p] := fun θ ↦ ψ (θ_sub θ)
  let M : ℕ := p - 1
  have hM_pos : 0 < M := by omega
  have hconv : ∀ θ : R, Padic.IsLogExpConvergent (z θ ^ M - 1) := fun θ ↦
    padic_isLogExpConvergent_pow_sub_one hp2 (hψR θ.val θ.property)
  let P_sub : R → Polynomial F_sub := fun θ ↦
    ∑ j ∈ (P θ.val).support, Polynomial.monomial j ⟨(P θ.val).coeff j, hcoeff_mem θ.val θ.property
        j⟩
  have hP_sub_map : ∀ θ : R, (P_sub θ).map (algebraMap F_sub L) = P θ.val := fun θ ↦ by
    ext j; simp only [P_sub, Polynomial.coeff_map, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial]
    by_cases hj : j ∈ (P θ.val).support
    · rw [Finset.sum_eq_single j (fun b _ hbj ↦ by simp [hbj]) (fun h ↦ (h hj).elim)]; simp
    · rw [Finset.sum_eq_zero (fun b hb ↦ by simp [show b ≠ j from fun h ↦ hj (h ▸ hb)]),
        map_zero, Polynomial.notMem_support_iff.mp hj]
  let P_ψ : R → Polynomial ℚ_[p] := fun θ ↦ (P_sub θ).map ψ
  have hP_eval_coe : ∀ (θ : R) (n : ℕ),
      (P θ.val).eval (n : L) = algebraMap F_sub L ((P_sub θ).eval (n : F_sub)) := fun θ n ↦ by
    rw [← hP_sub_map θ, Polynomial.eval_map, ← map_natCast (algebraMap F_sub L) n]
    exact (Polynomial.hom_eval₂ (P_sub θ) (RingHom.id F_sub)
      (algebraMap F_sub L) (n : F_sub)).symm
  have h_u_mem : ∀ n ≥ m₀, u_L n ∈ F_sub := fun n hn ↦ by
    rw [hPeq n hn]
    exact sum_mem fun θ hθ ↦ mul_mem (by rw [hP_eval_coe ⟨θ, hθ⟩ n]; exact
        ((P_sub _).eval _).property)
      (pow_mem (hθ_mem θ hθ) n)
  have hψ_eval : ∀ (n : ℕ) (hn : m₀ ≤ n),
      ψ ⟨u_L n, h_u_mem n hn⟩ = ∑ θ : R, (P_ψ θ).eval (n : ℚ_[p]) * z θ ^ n := fun n hn ↦ by
    have hval : (⟨u_L n, h_u_mem n hn⟩ : F_sub) =
        ∑ θ : R, (P_sub θ).eval (n : F_sub) * θ_sub θ ^ n := by
      apply Subtype.ext
      rw [show (⟨u_L n, h_u_mem n hn⟩ : F_sub).val = u_L n from rfl,
        show (∑ θ : R, (P_sub θ).eval (n : F_sub) * θ_sub θ ^ n : F_sub).val =
          algebraMap F_sub L (∑ θ : R, (P_sub θ).eval (n : F_sub) * θ_sub θ ^ n) from rfl,
        map_sum, hPeq n hn, ← Finset.sum_coe_sort R]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      rw [map_mul, map_pow, hP_eval_coe θ n]; rfl
    rw [hval, map_sum]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [map_mul, map_pow]
    have hev : ψ ((P_sub θ).eval (n : F_sub)) = (P_ψ θ).eval (n : ℚ_[p]) := by
      rw [Polynomial.eval_map, ← map_natCast ψ n]
      exact Polynomial.hom_eval₂ (P_sub θ) (RingHom.id F_sub) ψ (n : F_sub)
    rw [hev]
  have hresidue : ∀ r ∈ Finset.range M,
      IsSkolemZeroSet {n : ℕ | ∃ k : ℕ, n = m₀ + r + M * k ∧ u_L n = 0} := fun r _ ↦ by
    let aff : Polynomial ℚ_[p] :=
      Polynomial.C ((m₀ + r : ℕ) : ℚ_[p]) + Polynomial.C (M : ℚ_[p]) * Polynomial.X
    let Q : R → Polynomial ℚ_[p] := fun θ ↦ (P_ψ θ).comp aff
    let F_r : PowerSeries ℚ_[p] := ∑ θ : R, ((Q θ : PowerSeries ℚ_[p]) *
      PowerSeries.C (z θ ^ (m₀ + r)) * Padic.oneAddPowSeries (z θ ^ M - 1))
    have hF_rest : F_r.IsRestricted 1 :=
      isRestricted_one_sum_poly_mul_oneAddPowSeries Finset.univ Q _ _ fun θ _ ↦ hconv θ
    have hF_eval : ∀ k : ℕ,
        F_r.evalAt (k : ℚ_[p]) = ψ ⟨u_L (m₀ + r + M * k), h_u_mem _ (by omega)⟩ := fun k ↦ by
      rw [evalAt_sum_poly_mul_oneAddPowSeries_natCast Finset.univ Q _ _ (fun θ _ ↦ hconv θ) k,
        hψ_eval (m₀ + r + M * k) (by omega)]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      rw [show (Q θ).eval (k : ℚ_[p]) = (P_ψ θ).eval ((m₀ + r + M * k : ℕ) : ℚ_[p]) by
        simp [Q, aff, Polynomial.eval_comp], mul_assoc, add_sub_cancel, ← pow_mul, ← pow_add]
    by_cases hF0 : F_r = 0
    · have hset : {n : ℕ | ∃ k : ℕ, n = m₀ + r + M * k ∧ u_L n = 0} = arithProg (m₀ + r) M := by
        ext n; simp only [Set.mem_ofPred_eq, mem_arithProg_iff]
        refine ⟨fun ⟨k, h, _⟩ ↦ ⟨k, h⟩, ?_⟩
        rintro ⟨k, rfl⟩
        have h0 : ψ ⟨u_L (m₀ + r + M * k), h_u_mem _ (by omega)⟩ = 0 := by
          rw [← hF_eval k, hF0, PowerSeries.evalAt_zero]
        exact ⟨k, rfl, congrArg Subtype.val (ψ.injective (by rwa [map_zero]) :
          (⟨u_L (m₀ + r + M * k), h_u_mem _ (by omega)⟩ : F_sub) = 0)⟩
      exact hset ▸ isSkolemZeroSet_arithProg (m₀ + r) hM_pos
    · have hfin_k : {k : ℕ | u_L (m₀ + r + M * k) = 0}.Finite :=
        ((hF_rest.finite_setOf_norm_le_and_evalAt_eq_zero hF0).preimage
          (f := fun k : ℕ ↦ (k : ℚ_[p])) Nat.cast_injective.injOn).subset fun k hk ↦
            ⟨by simpa using Padic.norm_int_le_one (p := p) (k : ℤ), by
              rw [hF_eval k, show (⟨u_L (m₀ + r + M * k), h_u_mem _ (by omega)⟩ : F_sub) = 0 from
                Subtype.ext hk, map_zero]⟩
      exact isSkolemZeroSet_finite ((hfin_k.image fun k ↦ m₀ + r + M * k).subset
        (by rintro _ ⟨k, rfl, hk⟩; exact ⟨k, hk, rfl⟩))
  have hsmall : IsSkolemZeroSet {n : ℕ | n < m₀ ∧ u_L n = 0} :=
    isSkolemZeroSet_finite ((Set.finite_lt_nat m₀).subset fun _ h ↦ h.1)
  have hunion : {n : ℕ | u_L n = 0} =
      {n : ℕ | n < m₀ ∧ u_L n = 0} ∪
        ⋃ r ∈ Finset.range M, {n : ℕ | ∃ k : ℕ, n = m₀ + r + M * k ∧ u_L n = 0} := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Finset.mem_range]
    refine ⟨fun hn ↦ ?_, by rintro (⟨-, hn⟩ | ⟨_, -, _, rfl, hn⟩) <;> exact hn⟩
    by_cases hlt : n < m₀
    · exact Or.inl ⟨hlt, hn⟩
    · refine Or.inr ⟨(n - m₀) % M, Nat.mod_lt _ hM_pos, (n - m₀) / M, ?_, hn⟩
      have := Nat.mod_add_div (n - m₀) M; omega
  exact hunion ▸ hsmall.union (isSkolemZeroSet_biUnion (Finset.range M) hresidue)

/-- **The Skolem–Mahler–Lech theorem** (C-finite form). Over any field `K` of characteristic zero,
the zero set of every C-finite sequence `u : ℕ → K` is a Skolem zero set. -/
theorem IsCFinite.isSkolemZeroSet_zeroSet {K : Type*} [Field K] [CharZero K]
    {u : ℕ → K} (hu : IsCFinite u) :
    IsSkolemZeroSet {n : ℕ | u n = 0} := by
  obtain ⟨E, hE⟩ := (isCFinite_iff u).mp hu
  exact hE.isSkolemZeroSet_zeroSet

/-! ### 3. Common-modulus dichotomy and prime-progression corollaries -/

/-- **Common-modulus dichotomy for C-finite sequences.** For every C-finite sequence `u : ℕ → K`
over a characteristic-zero field `K`, there exist `M > 0` and `N₀ : ℕ` such that every residue class
modulo `M` is eventually either wholly zero or wholly nonzero past `N₀`. -/
theorem IsCFinite.exists_common_modulus_dichotomy {K : Type*} [Field K] [CharZero K]
    {u : ℕ → K} (hu : IsCFinite u) :
    ∃ M N₀ : ℕ, 0 < M ∧
      ∀ r < M,
        (∀ k : ℕ, N₀ ≤ r + M * k → u (r + M * k) = 0) ∨
        (∀ k : ℕ, N₀ ≤ r + M * k → u (r + M * k) ≠ 0) :=
  hu.isSkolemZeroSet_zeroSet.exists_common_modulus_dichotomy

/-- **Dirichlet prime-progression corollary of Skolem–Mahler–Lech.** If a C-finite sequence
`u : ℕ → K` over a characteristic-zero field `K` vanishes at all but finitely many odd primes, then
there exist `M > 0` and `K₀ : ℕ` such that `u (1 + M * k) = 0` for all `k ≥ K₀`. -/
theorem IsCFinite.exists_pos_modulus_eventually_one_add_mul_eq_zero_of_cofinite_odd_prime
    {K : Type*} [Field K] [CharZero K] {u : ℕ → K} (hu : IsCFinite u)
    (hfin : {p : ℕ | p.Prime ∧ Odd p ∧ u p ≠ 0}.Finite) :
    ∃ M : ℕ, 0 < M ∧ ∃ K₀ : ℕ, ∀ k, K₀ ≤ k → u (1 + M * k) = 0 := by
  classical
  obtain ⟨M, N₀, hM_pos, hdich⟩ := hu.exists_common_modulus_dichotomy
  let B : ℕ := max (max N₀ 2) (hfin.toFinset.sup id)
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq B hM_pos.ne' (Nat.coprime_one_left M)
  have hup0 : u p = 0 := by
    by_contra hne
    have hle : p ≤ hfin.toFinset.sup id := Finset.le_sup (f := id)
      (hfin.mem_toFinset.mpr ⟨hp_prime, hp_prime.odd_of_ne_two (by omega), hne⟩)
    omega
  let r : ℕ := 1 % M
  have hp_eq : p = r + M * (p / M) := by
    have hrem : p % M = r := hp_mod; have := Nat.mod_add_div p M; omega
  have hall_zero : ∀ k : ℕ, N₀ ≤ r + M * k → u (r + M * k) = 0 :=
    (hdich r (Nat.mod_lt 1 hM_pos)).resolve_right fun hnz ↦ hnz (p / M) (by omega) (hp_eq ▸ hup0)
  refine ⟨M, hM_pos, N₀ + 1, fun k hk ↦ ?_⟩
  have h1_repr : 1 + M * k = r + M * (k + 1 / M) := by
    have : r + M * (1 / M) = 1 := Nat.mod_add_div 1 M; nlinarith
  rw [h1_repr]
  exact hall_zero (k + 1 / M) (by nlinarith)

/-! ### 4. Concrete positive witness and characteristic-`p` sharpness counterexample -/

/-- Positive witness: the alternating rational sequence `u n = 1 + (-1) ^ n` is C-finite and its
zero set is the infinite arithmetic progression `arithProg 1 2` (the odd natural numbers). -/
theorem alternating_isCFinite_and_zeroSet_eq_arithProg :
    let u : ℕ → ℚ := fun n ↦ 1 + (-1 : ℚ) ^ n
    IsCFinite u ∧ {n : ℕ | u n = 0} = arithProg 1 2 ∧ IsSkolemZeroSet {n : ℕ | u n = 0} := by
  intro u
  have hsol : (⟨2, ![1, 0]⟩ : LinearRecurrence ℚ).IsSolution u := by
    intro n
    simp only [u, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
      Fin.val_one, add_zero, one_mul, zero_mul, pow_add]
    norm_num
  have hzero : {n : ℕ | u n = 0} = arithProg 1 2 := by
    ext n
    simp only [Set.mem_ofPred_eq, mem_arithProg_iff, u]
    constructor
    · intro h
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h1 : (-1 : ℚ) ^ (k + k) = 1 := by
          rw [← two_mul, pow_mul]
          norm_num
        rw [h1] at h
        norm_num at h
      · exact ⟨k, by omega⟩
    · rintro ⟨k, rfl⟩
      rw [pow_add, pow_mul]
      norm_num
  exact ⟨hsol.isCFinite, hzero, hzero ▸ isSkolemZeroSet_arithProg 1 (by omega)⟩

private lemma not_isSkolemZeroSet_powers_of_two :
    ¬ IsSkolemZeroSet {n : ℕ | ∃ k : ℕ, n = 2 ^ k} := by
  intro hS
  obtain ⟨F, P, hP, hEq⟩ := hS
  by_cases hP_empty : P = ∅
  · subst hP_empty
    have hinf : ({n : ℕ | ∃ k : ℕ, n = 2 ^ k} : Set ℕ).Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 ^ k) ?_ (fun k ↦ ⟨k, rfl⟩)
      intro a b hab
      exact Nat.pow_right_injective (by omega : 2 ≤ 2) hab
    have hfin : ({n : ℕ | ∃ k : ℕ, n = 2 ^ k} : Set ℕ).Finite := by
      rw [hEq]
      simp
    exact hinf hfin
  · obtain ⟨p, hp⟩ := Finset.ne_empty_iff_nonempty.mp hP_empty
    have hd_pos : 0 < p.2 := hP p hp
    have hmem : ∀ m : ℕ, ∃ k : ℕ, p.1 + p.2 * m = 2 ^ k := fun m ↦ by
      have : p.1 + p.2 * m ∈ ({n : ℕ | ∃ k : ℕ, n = 2 ^ k} : Set ℕ) := by
        rw [hEq]
        exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨p, hp, ⟨m, rfl⟩⟩)
      exact this
    obtain ⟨k₁, hk₁⟩ := hmem (p.2 + 1)
    obtain ⟨k₂, hk₂⟩ := hmem (p.2 + 2)
    have hstep : 2 ^ k₂ = 2 ^ k₁ + p.2 := by nlinarith
    have hlt : 2 ^ k₁ < 2 ^ k₂ := by omega
    have hk_lt : k₁ < k₂ := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
    have hdouble : 2 ^ k₁ + 2 ^ k₁ ≤ 2 ^ k₂ := by
      have hle : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by omega) hk_lt
      rw [pow_succ] at hle
      omega
    have hgt : p.2 < 2 ^ k₁ := by nlinarith
    omega

private lemma add_one_pow_eq_pow_add_one_zmod_two_iff (n : ℕ) :
    ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ n = Polynomial.X ^ n + 1) ↔
      ∃ k : ℕ, n = 2 ^ k := by
  constructor
  · intro h
    by_cases hn0 : n = 0
    · subst hn0
      simp only [pow_zero] at h
      have h0 := congrArg (fun f : Polynomial (ZMod 2) ↦ f.coeff 0) h
      simp at h0
    · obtain ⟨k, m, hm_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn0
      have hm1 : m = 1 := by
        by_contra hm_ne
        have hm3 : 3 ≤ m := by
          obtain ⟨j, rfl⟩ := hm_odd
          omega
        have hbin : ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ k * m)).coeff (2 ^ k) =
            ((m : ℕ) : ZMod 2) := by
          rw [pow_mul, add_pow_char_pow (Polynomial.X : Polynomial (ZMod 2)) 1 2 k, one_pow,
            add_pow]
          simp only [one_pow, mul_one, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_natCast,
            ← pow_mul, Polynomial.coeff_X_pow]
          rw [Finset.sum_eq_single 1]
          · simp [Nat.choose_one_right]
          · intro b _ hb1
            simp [hb1]
          · intro h1
            exact (h1 (Finset.mem_range.mpr (by omega))).elim
        have hrhs : ((Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ k * m) + 1).coeff (2 ^ k) = 0 := by
          rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
          have hne1 : 2 ^ k ≠ 2 ^ k * m := by
            have := Nat.pow_pos (a := 2) (n := k) (by omega)
            nlinarith
          simp [hne1]
        have hcoeff := congrArg (fun f : Polynomial (ZMod 2) ↦ f.coeff (2 ^ k)) h
        rw [hbin, hrhs] at hcoeff
        have hdvd : 2 ∣ m := (ZMod.natCast_eq_zero_iff m 2).mp hcoeff
        obtain ⟨j, hj⟩ := hm_odd
        omega
      exact ⟨k, by simp [hm1]⟩
  · rintro ⟨k, rfl⟩
    rw [add_pow_char_pow (Polynomial.X : Polynomial (ZMod 2)) 1 2 k, one_pow]

/-- **Sharpness of the characteristic-zero hypothesis (Lech 1953).** Over the characteristic-`2`
function field `(ZMod 2)⟮X⟯`, the order-`3` C-finite sequence
`u n = (X + 1) ^ n + X ^ n + 1` has zero set `{2 ^ k | k : ℕ}`, which is not a Skolem zero set. -/
theorem exists_isCFinite_ratFunc_zmod_two_not_isSkolemZeroSet :
    ∃ u : ℕ → RatFunc (ZMod 2), IsCFinite u ∧ ¬ IsSkolemZeroSet {n : ℕ | u n = 0} := by
  let x : RatFunc (ZMod 2) := RatFunc.X
  let u : ℕ → RatFunc (ZMod 2) := fun n ↦ (x + 1) ^ n + x ^ n + 1
  have hu_cfin : IsCFinite u := by
    let P : Polynomial (RatFunc (ZMod 2)) :=
      (Polynomial.X - Polynomial.C (x + 1)) *
        (Polynomial.X - Polynomial.C x) * (Polynomial.X - 1)
    have hP_monic : P.Monic :=
      ((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)).mul
        (Polynomial.monic_X_sub_C 1)
    refine (isCFinite_iff u).mpr ⟨ofMonic P, (isSolution_ofMonic_iff hP_monic).mpr ?_⟩
    set S : (ℕ → RatFunc (ZMod 2)) →ₗ[RatFunc (ZMod 2)] (ℕ → RatFunc (ZMod 2)) :=
      LinearMap.funLeft (RatFunc (ZMod 2)) (RatFunc (ZMod 2)) Nat.succ
    have hgeom : ∀ (a : RatFunc (ZMod 2)),
        Polynomial.aeval S (Polynomial.X - Polynomial.C a) (fun n ↦ a ^ n) = 0 := by
      intro a
      ext n
      simp [S, pow_succ']
    have hgeom_sum :
        u = (fun n ↦ (x + 1) ^ n) + (fun n ↦ x ^ n) + (fun n ↦ (1 : RatFunc (ZMod 2)) ^ n) := by
      ext n
      simp [u]
    rw [hgeom_sum, map_add, map_add]
    have h1 : Polynomial.aeval S P (fun n ↦ (x + 1) ^ n) = 0 := by
      have hfac : P = ((Polynomial.X - Polynomial.C x) * (Polynomial.X - 1)) *
          (Polynomial.X - Polynomial.C (x + 1)) := by
        dsimp only [P]; ring
      rw [hfac, map_mul, mul_apply_eq_comp, hgeom (x + 1), map_zero]
    have h2 : Polynomial.aeval S P (fun n ↦ x ^ n) = 0 := by
      have hfac : P = ((Polynomial.X - Polynomial.C (x + 1)) * (Polynomial.X - 1)) *
          (Polynomial.X - Polynomial.C x) := by
        dsimp only [P]; ring
      rw [hfac, map_mul, mul_apply_eq_comp, hgeom x, map_zero]
    have h3 : Polynomial.aeval S P (fun n ↦ (1 : RatFunc (ZMod 2)) ^ n) = 0 := by
      have hfac : P = ((Polynomial.X - Polynomial.C (x + 1)) * (Polynomial.X - Polynomial.C x)) *
          (Polynomial.X - Polynomial.C 1) := by
        dsimp only [P]; simp
      rw [hfac, map_mul, mul_apply_eq_comp, hgeom 1, map_zero]
    rw [h1, h2, h3, add_zero, add_zero]
  have hzero : {n : ℕ | u n = 0} = {n : ℕ | ∃ k : ℕ, n = 2 ^ k} := by
    ext n
    simp only [Set.mem_ofPred_eq]
    rw [← add_one_pow_eq_pow_add_one_zmod_two_iff n]
    have hinj : Function.Injective (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2))) :=
      IsFractionRing.injective (Polynomial (ZMod 2)) (RatFunc (ZMod 2))
    have hX : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) Polynomial.X = x := rfl
    have hchar2 : ∀ a : RatFunc (ZMod 2), a + a = 0 := fun a ↦ CharTwo.add_self_eq_zero a
    have hu_eq : u n = 0 ↔ (x + 1) ^ n = x ^ n + 1 := by
      constructor
      · intro h
        have h1 : (x + 1) ^ n + (x ^ n + 1) = 0 := by simpa [u, add_assoc] using h
        calc (x + 1) ^ n = (x + 1) ^ n + ((x ^ n + 1) + (x ^ n + 1)) := by
              rw [hchar2, add_zero]
          _ = ((x + 1) ^ n + (x ^ n + 1)) + (x ^ n + 1) := by ring
          _ = x ^ n + 1 := by rw [h1, zero_add]
      · intro h
        calc u n = ((x + 1) ^ n + (x ^ n + 1)) := by simp [u, add_assoc]
          _ = (x ^ n + 1) + (x ^ n + 1) := by rw [h]
          _ = 0 := hchar2 _
    rw [hu_eq]
    constructor
    · intro h
      apply hinj
      simpa only [map_add, map_pow, map_one, hX] using h
    · intro h
      have h' := congrArg (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2))) h
      simpa only [map_add, map_pow, map_one, hX] using h'
  exact ⟨u, hu_cfin, hzero ▸ not_isSkolemZeroSet_powers_of_two⟩

end LinearRecurrence
