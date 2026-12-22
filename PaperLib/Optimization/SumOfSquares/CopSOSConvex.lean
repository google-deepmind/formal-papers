module

public import PaperLib.Optimization.SumOfSquares.FlatTruncation

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Copositive-SOS-Convex Polynomials, Orthant Quadratic Modules, and Moment Jensen Inequalities

Develops `IsCopSOSConvex` and `IsNonnegOrthantQMod`: zero-locus criteria, degree-exactness over `ℝ`,
Riesz–Lasserre positivity, cone rules, Helton–Nie orthant remainder & moment Jensen inequalities,
variable-restriction invariance, sum degree-exactness, cubic equivalence, and `Fin 2` witnesses.

## Main declarations

`Optimization.SumOfSquares.eq_zero_of_forall_pos_eval_eq_zero`,
`Optimization.SumOfSquares.eq_zero_of_eval_grid_eq_zero`,
`Optimization.SumOfSquares.IsNonnegOrthantQMod`, `Optimization.SumOfSquares.IsCopSOSConvex`,
`Optimization.SumOfSquares.convex_setOf_isNonnegOrthantQMod`,
`Optimization.SumOfSquares.isBoundedDegreeSOS_pred_of_isSumSq_of_X_mul_totalDegree_le`,
`Optimization.SumOfSquares.totalDegree_le_of_eq_sum_isSumSq_add_X_mul`,
`Optimization.SumOfSquares.isNonnegOrthantQMod_of_totalDegree_le`,
`Optimization.SumOfSquares.rieszLinearMap_nonneg_of_isNonnegOrthantQMod`,
`Optimization.SumOfSquares.convex_setOf_isCopSOSConvex`,
`Optimization.SumOfSquares.IsSOSConvex.isCopSOSConvex`,
`Optimization.SumOfSquares.isCopSOSConvex_X_pow`,
`Optimization.SumOfSquares.isCopSOSConvex_quadForm`,
`Optimization.SumOfSquares.IsCopSOSConvex.posSemidef_hessianMatrix_eval`,
`Optimization.SumOfSquares.IsCopSOSConvex.firstOrder_ineq_nonnegOrthant`,
`Optimization.SumOfSquares.IsCopSOSConvex.convexOn_nonnegOrthant`,
`Optimization.SumOfSquares.IsCopSOSConvex.isNonnegOrthantQMod_firstOrderRemainder`,
`Optimization.SumOfSquares.IsCopSOSConvex.eval_firstMoment_le`,
`Optimization.SumOfSquares.IsCopSOSConvex.eval_firstMoment_le_truncatedRieszMap`,
`Optimization.SumOfSquares.isCopSOSConvex_rename_iff`,
`Optimization.SumOfSquares.totalDegree_le_of_sum_isCopSOSConvex`,
`Optimization.SumOfSquares.cubic_isCopSOSConvex_iff_convexOn_nonnegOrthant`,
`Optimization.SumOfSquares.isCopSOSConvex_X_zero_cube_add_X_one_sq`,
`Optimization.SumOfSquares.not_isSOSConvex_X_zero_cube_add_X_one_sq`,
`Optimization.SumOfSquares.not_isCopSOSConvex_neg_X_zero_cube`,
`Optimization.SumOfSquares.not_isCopSOSConvex_X_zero_sq_add_X_zero_mul_X_one_sq`.

## References

* Suhan Zhong, Jinling Zhou, Jiawang Nie, Xindong Tang, *Sparse Copositive Polynomial
  Optimization*, arXiv:2604.00180 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MvPolynomial
open scoped Matrix

namespace Optimization.SumOfSquares

section ZeroLocus

/-- A real polynomial vanishing on `{x : σ → ℝ | ∀ i, 0 < x i}` is identically zero. -/
theorem eq_zero_of_forall_pos_eval_eq_zero {σ : Type*} {p : MvPolynomial σ ℝ}
    (h : ∀ x : σ → ℝ, (∀ i, 0 < x i) → eval x p = 0) : p = 0 :=
  MvPolynomial.funext_set (fun _ ↦ Set.Ioi 0) (fun _ ↦ Set.Ioi_infinite 0) fun x hx ↦
    h x fun i ↦ hx i (Set.mem_univ i)

private lemma eq_zero_of_eval_grid_eq_zero_fin :
    ∀ {n k : ℕ} {a : Fin n → Fin (k + 1) → ℝ}, (∀ i, Function.Injective (a i)) →
      ∀ {p : MvPolynomial (Fin n) ℝ}, (∀ i, p.degreeOf i ≤ k) →
        (∀ r : Fin n → Fin (k + 1), eval (fun i ↦ a i (r i)) p = 0) → p = 0
  | 0, _, _, _, p, _, hgrid => by
    have hp := p.eq_C_of_isEmpty; have hev := hgrid fun i ↦ i.elim0
    rw [hp, eval_C] at hev; rw [hp, hev, map_zero]
  | n + 1, k, a, ha, p, hdeg, hgrid => by
    let q := finSuccEquiv ℝ n p; refine (finSuccEquiv ℝ n).injective ?_
    rw [map_zero]; refine AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_); rw [Polynomial.coeff_zero]
    refine eq_zero_of_eval_grid_eq_zero_fin (fun i ↦ ha i.succ)
      (fun i ↦ (degreeOf_coeff_finSuccEquiv p i m).trans (hdeg i.succ)) fun r' ↦ ?_
    let x' : Fin n → ℝ := fun i ↦ a i.succ (r' i); let qx := q.map (eval x')
    have hqx_deg : qx.natDegree ≤ k :=
      Polynomial.natDegree_map_le.trans ((natDegree_finSuccEquiv p).symm ▸ hdeg 0)
    have hqx_zero : qx = 0 := by
      by_contra hne
      have hS_sub : Finset.univ.image (a 0) ⊆ qx.roots.toFinset := fun y hy ↦ by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot,
          ← eval_eq_eval_mv_eval']
        have hcons : Fin.cons (a 0 j) x' =
            fun i : Fin (n + 1) ↦ a i (Fin.cons (α := fun _ ↦ Fin (k + 1)) j r' i) := by
          ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
        rw [hcons]; exact hgrid (Fin.cons j r')
      have hcard := (Finset.card_image_of_injective Finset.univ (ha 0)).trans
        (Finset.card_fin (k + 1))
      have := (Finset.card_le_card hS_sub).trans (qx.roots.toFinset_card_le.trans qx.card_roots')
      omega
    simpa [qx] using congrArg (fun f : Polynomial ℝ ↦ f.coeff m) hqx_zero

/-- A real polynomial in finitely many variables with `p.degreeOf i ≤ k` vanishing on a
`(k + 1)`-point grid `∏ i, a i '' Finset.univ` (`a i` injective) is zero. -/
theorem eq_zero_of_eval_grid_eq_zero {σ : Type*} [Finite σ] {k : ℕ}
    {a : σ → Fin (k + 1) → ℝ} (ha : ∀ i, Function.Injective (a i))
    {p : MvPolynomial σ ℝ} (hdeg : ∀ i, p.degreeOf i ≤ k)
    (hgrid : ∀ r : (i : σ) → Fin (k + 1), eval (fun i ↦ a i (r i)) p = 0) : p = 0 := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  refine (renameEquiv ℝ e).injective ?_; rw [map_zero]
  refine eq_zero_of_eval_grid_eq_zero_fin (fun i ↦ ha (e.symm i)) (fun i ↦ ?_) (fun r ↦ ?_)
  · rw [renameEquiv_apply]; have hd := degreeOf_rename_of_injective (p := p) e.injective (e.symm i)
    rw [e.apply_symm_apply] at hd; exact hd ▸ hdeg (e.symm i)
  · simp only [renameEquiv_apply, eval_rename]
    rw [show (fun i ↦ a (e.symm i) (r i)) ∘ e = fun j ↦ a j (r (e j)) by ext j; simp]
    exact hgrid fun j ↦ r (e j)

end ZeroLocus

section NonnegOrthantQMod

variable {σ : Type*} [Fintype σ]

/-- Degree-`d` quadratic module of `{x : σ → ℝ | ∀ i, 0 ≤ x i}`: `p = s₀ + ∑ i, X i * s i` with
`IsBoundedDegreeSOS d s₀` and `(1 ≤ d ∧ IsBoundedDegreeSOS (d - 1) (s i)) ∨ s i = 0`. -/
def IsNonnegOrthantQMod (d : ℕ) (p : MvPolynomial σ ℝ) : Prop :=
  ∃ (s₀ : MvPolynomial σ ℝ) (s : σ → MvPolynomial σ ℝ), IsBoundedDegreeSOS d s₀ ∧
    (∀ i, (1 ≤ d ∧ IsBoundedDegreeSOS (d - 1) (s i)) ∨ s i = 0) ∧ p = s₀ + ∑ i, X i * s i

/-- Definitional formula for `Optimization.SumOfSquares.IsNonnegOrthantQMod`. -/
theorem isNonnegOrthantQMod_def (d : ℕ) (p : MvPolynomial σ ℝ) : IsNonnegOrthantQMod d p =
    (∃ (s₀ : MvPolynomial σ ℝ) (s : σ → MvPolynomial σ ℝ), IsBoundedDegreeSOS d s₀ ∧
      (∀ i, (1 ≤ d ∧ IsBoundedDegreeSOS (d - 1) (s i)) ∨ s i = 0) ∧
        p = s₀ + ∑ i, X i * s i) := rfl

@[simp, grind =] theorem isNonnegOrthantQMod_iff {d : ℕ} {p : MvPolynomial σ ℝ} :
    IsNonnegOrthantQMod d p ↔ ∃ (s₀ : MvPolynomial σ ℝ) (s : σ → MvPolynomial σ ℝ),
      IsBoundedDegreeSOS d s₀ ∧ (∀ i, (1 ≤ d ∧ IsBoundedDegreeSOS (d - 1) (s i)) ∨ s i = 0) ∧
        p = s₀ + ∑ i, X i * s i := Iff.rfl

/-- Zero belongs to `IsNonnegOrthantQMod d` for every `d : ℕ`. -/
theorem isNonnegOrthantQMod_zero (d : ℕ) : IsNonnegOrthantQMod d (0 : MvPolynomial σ ℝ) :=
  ⟨0, fun _ ↦ 0, isBoundedDegreeSOS_zero d, fun _ ↦ Or.inr rfl, by simp⟩

/-- Every `IsBoundedDegreeSOS d` polynomial belongs to `IsNonnegOrthantQMod d`. -/
theorem isNonnegOrthantQMod_of_isBoundedDegreeSOS {d : ℕ} {p : MvPolynomial σ ℝ}
    (hp : IsBoundedDegreeSOS d p) : IsNonnegOrthantQMod d p :=
  ⟨p, fun _ ↦ 0, hp, fun _ ↦ Or.inr rfl, by simp⟩

/-- For `1 ≤ d`, `X i * q` belongs to `IsNonnegOrthantQMod d` when
`IsBoundedDegreeSOS (d - 1) q`. -/
theorem isNonnegOrthantQMod_X_mul_of_isBoundedDegreeSOS {d : ℕ} (hd : 1 ≤ d) (i : σ)
    {q : MvPolynomial σ ℝ} (hq : IsBoundedDegreeSOS (d - 1) q) :
    IsNonnegOrthantQMod d (X i * q) := by
  classical
  refine ⟨0, fun j ↦ if j = i then q else 0, isBoundedDegreeSOS_zero d, fun j ↦ ?_, by
    simp [apply_ite]⟩
  dsimp only; split_ifs
  · exact Or.inl ⟨hd, hq⟩
  · exact Or.inr rfl

/-- `IsNonnegOrthantQMod d` is closed under addition. -/
theorem IsNonnegOrthantQMod.add {d : ℕ} {p q : MvPolynomial σ ℝ}
    (hp : IsNonnegOrthantQMod d p) (hq : IsNonnegOrthantQMod d q) :
    IsNonnegOrthantQMod d (p + q) := by
  obtain ⟨s₀, s, hs₀, hs, rfl⟩ := hp; obtain ⟨t₀, t, ht₀, ht, rfl⟩ := hq
  refine ⟨s₀ + t₀, fun i ↦ s i + t i, hs₀.add ht₀, fun i ↦ ?_, by
    simp only [mul_add, Finset.sum_add_distrib]; abel⟩
  dsimp only; rcases hs i with ⟨hd, hsi⟩ | hsi <;> rcases ht i with ⟨hd', hti⟩ | hti
  · exact Or.inl ⟨hd, hsi.add hti⟩
  · rw [hti, add_zero]; exact Or.inl ⟨hd, hsi⟩
  · rw [hsi, zero_add]; exact Or.inl ⟨hd', hti⟩
  · rw [hsi, hti, add_zero]; exact Or.inr rfl

/-- `IsNonnegOrthantQMod d` is closed under nonnegative real scaling. -/
theorem IsNonnegOrthantQMod.smul {d : ℕ} {c : ℝ} (hc : 0 ≤ c) {p : MvPolynomial σ ℝ}
    (hp : IsNonnegOrthantQMod d p) : IsNonnegOrthantQMod d (c • p) := by
  obtain ⟨s₀, s, hs₀, hs, rfl⟩ := hp
  refine ⟨c • s₀, fun i ↦ c • s i, hs₀.smul hc, fun i ↦ ?_, by
    simp only [smul_add, Finset.smul_sum, mul_smul_comm]⟩
  dsimp only; rcases hs i with ⟨hd, hsi⟩ | hsi
  · exact Or.inl ⟨hd, hsi.smul hc⟩
  · rw [hsi, smul_zero]; exact Or.inr rfl

/-- Finite sums of elements in `IsNonnegOrthantQMod d` stay in `IsNonnegOrthantQMod d`. -/
theorem IsNonnegOrthantQMod.sum {κ : Type*} {d : ℕ} {u : Finset κ}
    {f : κ → MvPolynomial σ ℝ} (hf : ∀ k ∈ u, IsNonnegOrthantQMod d (f k)) :
    IsNonnegOrthantQMod d (∑ k ∈ u, f k) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isNonnegOrthantQMod_zero d
  | insert a u ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).add (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Monotonicity of `IsNonnegOrthantQMod` in the half-degree `d`. -/
theorem IsNonnegOrthantQMod.mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {p : MvPolynomial σ ℝ}
    (hp : IsNonnegOrthantQMod d₁ p) : IsNonnegOrthantQMod d₂ p := by
  obtain ⟨s₀, s, hs₀, hs, rfl⟩ := hp; refine ⟨s₀, s, hs₀.mono hd, fun i ↦ ?_, rfl⟩
  rcases hs i with ⟨hd₁, hsi⟩ | hsi
  · exact Or.inl ⟨hd₁.trans hd, hsi.mono (Nat.sub_le_sub_right hd 1)⟩
  · exact Or.inr hsi

/-- Every polynomial in `IsNonnegOrthantQMod d` has total degree at most `2 * d`. -/
theorem IsNonnegOrthantQMod.totalDegree_le {d : ℕ} {p : MvPolynomial σ ℝ}
    (hp : IsNonnegOrthantQMod d p) : p.totalDegree ≤ 2 * d := by
  obtain ⟨s₀, s, hs₀, hs, rfl⟩ := hp
  refine (totalDegree_add _ _).trans
    (max_le hs₀.totalDegree_le (totalDegree_finsetSum_le fun i _ ↦ ?_))
  rcases hs i with ⟨hd, hsi⟩ | hsi
  · exact (totalDegree_mul _ _).trans (by have := hsi.totalDegree_le; rw [totalDegree_X]; omega)
  · simp [hsi]

/-- Every polynomial in `IsNonnegOrthantQMod d` evaluates nonnegatively on `{x | ∀ i, 0 ≤ x i}`. -/
theorem IsNonnegOrthantQMod.eval_nonneg {d : ℕ} {p : MvPolynomial σ ℝ}
    (hp : IsNonnegOrthantQMod d p) {x : σ → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 ≤ eval x p := by
  obtain ⟨s₀, s, hs₀, hs, rfl⟩ := hp; rw [map_add, map_sum]
  refine add_nonneg (hs₀.eval_nonneg x) (Finset.sum_nonneg fun i _ ↦ ?_)
  rw [map_mul, eval_X]; rcases hs i with ⟨_, hsi⟩ | hsi
  · exact mul_nonneg (hx i) (hsi.eval_nonneg x)
  · simp [hsi]

end NonnegOrthantQMod

/-- For every `d : ℕ`, `{p : MvPolynomial σ ℝ | IsNonnegOrthantQMod d p}` is a convex cone. -/
theorem convex_setOf_isNonnegOrthantQMod (σ : Type*) [Fintype σ] (d : ℕ) :
    Convex ℝ {p : MvPolynomial σ ℝ | IsNonnegOrthantQMod d p} :=
  fun _ hp _ hq _ _ ha hb _ ↦ (hp.smul ha).add (hq.smul hb)

section OrthantDegreeExact

variable {σ : Type*}

private lemma eq_zero_of_degree_eq_zero {α : σ →₀ ℕ} (hdeg : α.degree = 0) : α = 0 := by
  ext s; by_cases hs : α s = 0; · exact hs
  have hle : α s ≤ α.degree :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hs)
  omega

private lemma totalDegree_X_mul_of_ne_zero (i : σ) {q : MvPolynomial σ ℝ} (hq : q ≠ 0) :
    (X i * q).totalDegree = q.totalDegree + 1 := by
  obtain ⟨s, hs, hsdeg⟩ :=
    Finset.exists_mem_eq_sup q.support (support_nonempty.mpr hq) Finsupp.degree
  change q.totalDegree = s.degree at hsdeg
  refine le_antisymm ((totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)) ?_
  have hle : (Finsupp.single i 1 + s).degree ≤ (X i * q).totalDegree :=
    le_totalDegree (mem_support_iff.mpr <| by rw [coeff_X_mul]; exact mem_support_iff.mp hs)
  rw [map_add, Finsupp.degree_single] at hle; omega

private lemma homogeneousComponent_sq_of_le {M : ℕ} {h : MvPolynomial σ ℝ}
    (hh : h.totalDegree ≤ M) :
    homogeneousComponent (2 * M) (h ^ 2) = homogeneousComponent M h ^ 2 := by
  classical
  ext d; rw [coeff_homogeneousComponent, sq, sq, coeff_mul, coeff_mul]
  by_cases hd : d.degree = 2 * M
  · simp only [hd, ↓reduceIte]; refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hdeg_sum : x.1.degree + x.2.degree = 2 * M := by
      rw [← map_add, Finset.mem_antidiagonal.mp hx, hd]
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h1 : x.1.degree = M
    · simp [h1, show x.2.degree = M by omega]
    · by_cases h1lt : M < x.1.degree
      · simp [h1, coeff_eq_zero_of_totalDegree_lt (hh.trans_lt h1lt)]
      · simp [h1, ne_of_gt (by omega : M < x.2.degree),
          coeff_eq_zero_of_totalDegree_lt (hh.trans_lt (by omega : M < x.2.degree))]
  · simp only [hd, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h1 : x.1.degree = M
    · simp [show x.2.degree ≠ M from fun h2 ↦
        hd (by rw [← Finset.mem_antidiagonal.mp hx, map_add, h1, h2, two_mul])]
    · simp [h1]

private lemma totalDegree_sq (h : MvPolynomial σ ℝ) : (h ^ 2).totalDegree = 2 * h.totalDegree := by
  by_cases hh : h = 0; · simp [hh]
  refine le_antisymm ((totalDegree_pow h 2).trans (by omega)) ?_
  obtain ⟨s, hs, hsdeg⟩ :=
    Finset.exists_mem_eq_sup h.support (support_nonempty.mpr hh) Finsupp.degree
  change h.totalDegree = s.degree at hsdeg
  have hhom_ne : homogeneousComponent h.totalDegree h ≠ 0 := fun h0 ↦
    mem_support_iff.mp hs <| by
      simpa [coeff_homogeneousComponent, hsdeg] using
        congrArg (fun p : MvPolynomial σ ℝ ↦ p.coeff s) h0
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero (show homogeneousComponent (2 * h.totalDegree) (h ^ 2) ≠ 0
    by rw [homogeneousComponent_sq_of_le le_rfl]; exact pow_ne_zero 2 hhom_ne)
  rw [coeff_homogeneousComponent] at hd
  by_cases hdeq : d.degree = 2 * h.totalDegree
  · simp only [hdeq, ↓reduceIte] at hd; exact hdeq ▸ le_totalDegree (mem_support_iff.mpr hd)
  · simp [hdeq] at hd

private lemma isBoundedDegreeSOS_pred_of_isSumSq_of_totalDegree_lt {d : ℕ}
    {q : MvPolynomial σ ℝ} (hd : 1 ≤ d) (hq : IsSumSq q) (hdeg : q.totalDegree < 2 * d) :
    IsBoundedDegreeSOS (d - 1) q := by
  obtain ⟨k, h, hle, rfl⟩ := isBoundedDegreeSOS_of_isSumSq_of_totalDegree_le hq hdeg.le
  have hsum_hom : ∑ j : Fin k, homogeneousComponent d (h j) ^ 2 = 0 := by
    rw [← Finset.sum_congr rfl fun j _ ↦ homogeneousComponent_sq_of_le (hle j), ← map_sum]
    exact homogeneousComponent_eq_zero (2 * d) _ hdeg
  have hhom_zero : ∀ j : Fin k, homogeneousComponent d (h j) = 0 := fun j ↦
    MvPolynomial.funext fun x ↦ by
      have hev := congrArg (eval x) hsum_hom; simp only [map_sum, map_pow, map_zero] at hev
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        hev j (Finset.mem_univ j))
  refine ⟨k, h, fun j ↦ Finset.sup_le fun s hs ↦ ?_, rfl⟩
  have hsle : s.degree ≤ d := (le_totalDegree hs).trans (hle j)
  have hsne : s.degree ≠ d := fun hsd ↦ mem_support_iff.mp hs <| by
    simpa [coeff_homogeneousComponent, hsd] using
      congrArg (fun p : MvPolynomial σ ℝ ↦ p.coeff s) (hhom_zero j)
  change s.degree ≤ d - 1; omega

/-- **Orthant Degree-Exactness (Multiplier Case)**: over `ℝ`, if `1 ≤ d`, `IsSumSq q`, and
`(X i * q).totalDegree ≤ 2 * d`, then `IsBoundedDegreeSOS (d - 1) q`. -/
theorem isBoundedDegreeSOS_pred_of_isSumSq_of_X_mul_totalDegree_le {d : ℕ} {i : σ}
    {q : MvPolynomial σ ℝ} (hd : 1 ≤ d) (hq : IsSumSq q)
    (hdeg : (X i * q).totalDegree ≤ 2 * d) : IsBoundedDegreeSOS (d - 1) q := by
  by_cases hq0 : q = 0
  · simpa [hq0] using isBoundedDegreeSOS_zero (σ := σ) (d - 1)
  · have := totalDegree_X_mul_of_ne_zero i hq0
    exact isBoundedDegreeSOS_pred_of_isSumSq_of_totalDegree_lt hd hq (by omega)

private lemma homogeneousComponent_isSumSq {m : ℕ} {s : MvPolynomial σ ℝ}
    (hs : IsSumSq s) (hdeg : s.totalDegree ≤ m) : IsSumSq (homogeneousComponent m s) := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul] at hdeg ⊢
    obtain ⟨n, h, hle, rfl⟩ := isBoundedDegreeSOS_of_isSumSq_of_totalDegree_le hs hdeg
    rw [map_sum, Finset.sum_congr rfl fun j _ ↦ homogeneousComponent_sq_of_le (hle j)]
    exact IsSumSq.sum_sq Finset.univ _
  · have hpred := isBoundedDegreeSOS_pred_of_isSumSq_of_totalDegree_lt (by omega : 1 ≤ k + 1) hs
      (by omega)
    rw [homogeneousComponent_eq_zero _ _ (by have := hpred.totalDegree_le; omega)]
    exact IsSumSq.zero

private lemma homogeneousComponent_X_mul {D : ℕ} (hD : 1 ≤ D) (i : σ) (q : MvPolynomial σ ℝ) :
    homogeneousComponent D (X i * q) = X i * homogeneousComponent (D - 1) q := by
  classical
  ext d; rw [coeff_homogeneousComponent, coeff_X_mul', coeff_X_mul']
  by_cases hd : d.degree = D <;> by_cases hi : i ∈ d.support
  · have hsingle :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
    have hsub : (d - Finsupp.single i 1).degree = D - 1 := by
      have h := congrArg Finsupp.degree (tsub_add_cancel_of_le hsingle)
      rw [map_add, Finsupp.degree_single, hd] at h; omega
    simp [hd, hi, coeff_homogeneousComponent, hsub]
  · simp [hd, hi]
  · have hsingle :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
    have hne : (d - Finsupp.single i 1).degree ≠ D - 1 := fun hsub ↦ hd <| by
      have h := congrArg Finsupp.degree (tsub_add_cancel_of_le hsingle)
      rw [map_add, Finsupp.degree_single, hsub] at h; omega
    simp [hd, hi, coeff_homogeneousComponent, hne]
  · simp [hd, hi]

private lemma eq_zero_of_sum_isSumSq_add_X_mul_eq_zero
    {κ κ' : Type*} [Fintype κ] [Fintype κ']
    {s₀ : κ → MvPolynomial σ ℝ} (hs₀ : ∀ a, IsSumSq (s₀ a))
    {j : κ' → σ} {s₁ : κ' → MvPolynomial σ ℝ} (hs₁ : ∀ b, IsSumSq (s₁ b))
    (hsum : ∑ a, s₀ a + ∑ b, X (j b) * s₁ b = 0) : (∀ a, s₀ a = 0) ∧ ∀ b, s₁ b = 0 := by
  have hnn : ∀ x : σ → ℝ, (∀ i, 0 < x i) →
      (∀ a, eval x (s₀ a) = 0) ∧ ∀ b, eval x (s₁ b) = 0 := fun x hx ↦ by
    have hev := congrArg (eval x) hsum
    simp only [map_add, map_sum, map_mul, eval_X, map_zero] at hev
    have ha_nn : ∀ a, 0 ≤ eval x (s₀ a) := fun a ↦ isSumSq_eval_nonneg (hs₀ a) x
    have hb_nn : ∀ b, 0 ≤ x (j b) * eval x (s₁ b) :=
      fun b ↦ mul_nonneg (hx (j b)).le (isSumSq_eval_nonneg (hs₁ b) x)
    have hsum_a0 : ∑ a, eval x (s₀ a) = 0 := by
      have := Finset.sum_nonneg (s := Finset.univ) fun b _ ↦ hb_nn b; linarith [
        Finset.sum_nonneg (s := Finset.univ) fun a _ ↦ ha_nn a]
    refine ⟨fun a ↦ (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦ ha_nn a').mp hsum_a0 a
        (Finset.mem_univ a), fun b ↦ ?_⟩
    exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦ hb_nn b').mp
      (by linarith) b (Finset.mem_univ b))).resolve_left (hx (j b)).ne'
  exact ⟨fun a ↦ eq_zero_of_forall_pos_eval_eq_zero fun x hx ↦ (hnn x hx).1 a,
    fun b ↦ eq_zero_of_forall_pos_eval_eq_zero fun x hx ↦ (hnn x hx).2 b⟩

/-- **Degree-Exactness of Orthant Sum-of-Squares Decompositions over `ℝ`**. -/
theorem totalDegree_le_of_eq_sum_isSumSq_add_X_mul
    {κ κ' : Type*} [Fintype κ] [Fintype κ']
    {s₀ : κ → MvPolynomial σ ℝ} (hs₀ : ∀ a, IsSumSq (s₀ a))
    {j : κ' → σ} {s₁ : κ' → MvPolynomial σ ℝ} (hs₁ : ∀ b, IsSumSq (s₁ b))
    {p : MvPolynomial σ ℝ} {M : ℕ}
    (hp : p = ∑ a, s₀ a + ∑ b, X (j b) * s₁ b) (hdeg : p.totalDegree ≤ M) :
    (∀ a, (s₀ a).totalDegree ≤ M) ∧ ∀ b, (X (j b) * s₁ b).totalDegree ≤ M := by
  let D₀ := Finset.univ.sup fun a : κ ↦ (s₀ a).totalDegree
  let D₁ := Finset.univ.sup fun b : κ' ↦ (X (j b) * s₁ b).totalDegree
  let D := max D₀ D₁
  have hD_le : D ≤ M := by
    by_contra hlt; push Not at hlt; have hD_pos : 1 ≤ D := by omega
    have hs₁_le : ∀ b, (s₁ b).totalDegree ≤ D - 1 := fun b ↦ by
      have hxb := (Finset.le_sup (f := fun b ↦ (X (j b) * s₁ b).totalDegree)
        (Finset.mem_univ b)).trans (le_max_right D₀ D₁)
      by_cases hb0 : s₁ b = 0
      · simp [hb0]
      · rw [totalDegree_X_mul_of_ne_zero (j b) hb0] at hxb; omega
    obtain ⟨hzero₀, hzero₁⟩ := eq_zero_of_sum_isSumSq_add_X_mul_eq_zero
      (fun a ↦ homogeneousComponent_isSumSq (hs₀ a) <|
        (Finset.le_sup (f := fun a ↦ (s₀ a).totalDegree) (Finset.mem_univ a)).trans
          (le_max_left _ _))
      (fun b ↦ homogeneousComponent_isSumSq (hs₁ b) (hs₁_le b)) (by
        rw [Finset.sum_congr rfl fun b _ ↦ (homogeneousComponent_X_mul hD_pos (j b) (s₁ b)).symm,
          ← map_sum, ← map_sum, ← map_add, ← hp]
        exact homogeneousComponent_eq_zero D p (hdeg.trans_lt hlt))
    have hhom_ne : ∀ {q : MvPolynomial σ ℝ}, 1 ≤ q.totalDegree →
        homogeneousComponent q.totalDegree q ≠ 0 := fun {q} hq h0 ↦ by
      have hne : q.support.Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty, support_eq_empty] at he; simp [he] at hq
      obtain ⟨s, hs, hsdeg⟩ := Finset.exists_mem_eq_sup q.support hne Finsupp.degree
      change q.totalDegree = s.degree at hsdeg
      exact mem_support_iff.mp hs <| by
        simpa [coeff_homogeneousComponent, hsdeg] using
          congrArg (fun r : MvPolynomial σ ℝ ↦ r.coeff s) h0
    rcases le_max_iff.mp (le_refl D) with hD0 | hD1
    · rcases isEmpty_or_nonempty κ with _ | _
      · have h0 : D₀ = 0 := by simp [D₀]
        omega
      · obtain ⟨a₀, -, ha₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset κ)
          Finset.univ_nonempty fun a ↦ (s₀ a).totalDegree
        have hdeg_a₀ : (s₀ a₀).totalDegree = D :=
          ha₀.symm.trans (le_antisymm hD0 (le_max_left _ _)).symm
        exact hhom_ne (hdeg_a₀ ▸ hD_pos) (hdeg_a₀ ▸ hzero₀ a₀)
    · rcases isEmpty_or_nonempty κ' with _ | _
      · have h0 : D₁ = 0 := by simp [D₁]
        omega
      · obtain ⟨b₀, -, hb₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset κ')
          Finset.univ_nonempty fun b ↦ (X (j b) * s₁ b).totalDegree
        have hdeg_b₀ : (X (j b₀) * s₁ b₀).totalDegree = D :=
          hb₀.symm.trans (le_antisymm hD1 (le_max_right _ _)).symm
        exact hhom_ne (hdeg_b₀ ▸ hD_pos) (hdeg_b₀ ▸ by
          rw [homogeneousComponent_X_mul hD_pos, hzero₁ b₀, mul_zero])
  exact ⟨fun a ↦ (Finset.le_sup (f := fun a ↦ (s₀ a).totalDegree) (Finset.mem_univ a)).trans
      ((le_max_left _ _).trans hD_le),
    fun b ↦ (Finset.le_sup (f := fun b ↦ (X (j b) * s₁ b).totalDegree) (Finset.mem_univ b)).trans
      ((le_max_right _ _).trans hD_le)⟩

/-- **Degree-Exact Orthant Quadratic Module Membership over `ℝ`**. -/
theorem isNonnegOrthantQMod_of_totalDegree_le [Fintype σ] {d : ℕ}
    {p s₀ : MvPolynomial σ ℝ} {s : σ → MvPolynomial σ ℝ}
    (hs₀ : IsSumSq s₀) (hs : ∀ i, IsSumSq (s i))
    (hp : p = s₀ + ∑ i, X i * s i) (hdeg : p.totalDegree ≤ 2 * d) :
    IsNonnegOrthantQMod d p := by
  have hp' : p = (∑ _ : Unit, s₀) + ∑ i : σ, X i * s i := by simpa using hp
  obtain ⟨hdeg₀, hdeg₁⟩ := totalDegree_le_of_eq_sum_isSumSq_add_X_mul
    (fun _ : Unit ↦ hs₀) hs hp' hdeg
  refine ⟨s₀, s, isBoundedDegreeSOS_of_isSumSq_of_totalDegree_le hs₀ (hdeg₀ ()), fun i ↦ ?_, hp⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · right; by_contra hsi; have h1 := totalDegree_X_mul_of_ne_zero i hsi; have h2 := hdeg₁ i; omega
  · exact Or.inl ⟨hd, isBoundedDegreeSOS_pred_of_isSumSq_of_X_mul_totalDegree_le hd (hs i)
      (hdeg₁ i)⟩

/-- **Riesz–Lasserre Positivity for the Orthant Quadratic Module**. -/
theorem rieszLinearMap_nonneg_of_isNonnegOrthantQMod [Fintype σ] {d : ℕ}
    {p : MvPolynomial σ ℝ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hp : IsNonnegOrthantQMod d p) (hM : (momentMatrix d L).PosSemidef)
    (hL : 1 ≤ d → ∀ i, (localizingMatrix (d - 1) (X i) L).PosSemidef) : 0 ≤ L p := by
  obtain ⟨s₀, s, hs₀, hs, rfl⟩ := hp; rw [map_add, map_sum]
  refine add_nonneg (posSemidef_momentMatrix_iff.mp hM s₀ hs₀) (Finset.sum_nonneg fun i _ ↦ ?_)
  rcases hs i with ⟨hd, hsi⟩ | hsi
  · exact posSemidef_localizingMatrix_iff.mp (hL hd i) (s i) hsi
  · simp [hsi]

end OrthantDegreeExact

private lemma pderiv_X_ite {σ : Type*} [DecidableEq σ] (a i : σ) :
    pderiv a (X i : MvPolynomial σ ℝ) = if i = a then 1 else 0 := by
  by_cases h : i = a
  · subst h; simp
  · simp [pderiv_X_of_ne h, h]

section CopSOSConvexBasic

variable {σ : Type*} [Fintype σ]

/-- A polynomial `p : MvPolynomial σ ℝ` is *cop-SOS-convex* if
`hessianMatrix p = M₀ + ∑ i, (X i : MvPolynomial σ ℝ) • M i` for SOS polynomial matrices `M₀`,
`M i`. -/
def IsCopSOSConvex (p : MvPolynomial σ ℝ) : Prop :=
  ∃ (M₀ : Matrix σ σ (MvPolynomial σ ℝ)) (M : σ → Matrix σ σ (MvPolynomial σ ℝ)),
    IsSOSMatrix M₀ ∧ (∀ i, IsSOSMatrix (M i)) ∧
      hessianMatrix p = M₀ + ∑ i : σ, (X i : MvPolynomial σ ℝ) • M i

/-- Definitional formula for `Optimization.SumOfSquares.IsCopSOSConvex`. -/
theorem isCopSOSConvex_def (p : MvPolynomial σ ℝ) : IsCopSOSConvex p =
    (∃ (M₀ : Matrix σ σ (MvPolynomial σ ℝ)) (M : σ → Matrix σ σ (MvPolynomial σ ℝ)),
      IsSOSMatrix M₀ ∧ (∀ i, IsSOSMatrix (M i)) ∧
        hessianMatrix p = M₀ + ∑ i : σ, (X i : MvPolynomial σ ℝ) • M i) := rfl

@[simp, grind =] theorem isCopSOSConvex_iff {p : MvPolynomial σ ℝ} : IsCopSOSConvex p ↔
    ∃ (M₀ : Matrix σ σ (MvPolynomial σ ℝ)) (M : σ → Matrix σ σ (MvPolynomial σ ℝ)),
      IsSOSMatrix M₀ ∧ (∀ i, IsSOSMatrix (M i)) ∧
        hessianMatrix p = M₀ + ∑ i : σ, (X i : MvPolynomial σ ℝ) • M i := Iff.rfl

/-- Every SOS-convex polynomial is cop-SOS-convex. -/
theorem IsSOSConvex.isCopSOSConvex {p : MvPolynomial σ ℝ} (hp : IsSOSConvex p) :
    IsCopSOSConvex p := ⟨hessianMatrix p, fun _ ↦ 0, hp, fun _ ↦ isSOSMatrix_zero, by simp⟩

/-- Zero is cop-SOS-convex. -/
theorem isCopSOSConvex_zero : IsCopSOSConvex (0 : MvPolynomial σ ℝ) :=
  isSOSConvex_zero.isCopSOSConvex

/-- Every constant polynomial is cop-SOS-convex. -/
theorem isCopSOSConvex_C (c : ℝ) : IsCopSOSConvex (C c : MvPolynomial σ ℝ) :=
  (isSOSConvex_C c).isCopSOSConvex

/-- Every coordinate linear form `X i` is cop-SOS-convex. -/
theorem isCopSOSConvex_X (i : σ) : IsCopSOSConvex (X i : MvPolynomial σ ℝ) :=
  (isSOSConvex_X i).isCopSOSConvex

/-- Cop-SOS-convex polynomials are closed under addition. -/
theorem IsCopSOSConvex.add {p q : MvPolynomial σ ℝ} (hp : IsCopSOSConvex p)
    (hq : IsCopSOSConvex q) : IsCopSOSConvex (p + q) := by
  obtain ⟨M₀, M, hM₀, hM, hHp⟩ := hp; obtain ⟨N₀, N, hN₀, hN, hHq⟩ := hq
  refine ⟨M₀ + N₀, fun i ↦ M i + N i, hM₀.add hN₀, fun i ↦ (hM i).add (hN i), ?_⟩
  rw [hessianMatrix_add, hHp, hHq]; simp only [smul_add, Finset.sum_add_distrib]; abel

/-- Cop-SOS-convex polynomials are closed under nonnegative real scaling. -/
theorem IsCopSOSConvex.smul {c : ℝ} (hc : 0 ≤ c) {p : MvPolynomial σ ℝ}
    (hp : IsCopSOSConvex p) : IsCopSOSConvex (c • p) := by
  obtain ⟨M₀, M, hM₀, hM, hH⟩ := hp
  refine ⟨c • M₀, fun i ↦ c • M i, hM₀.smul hc, fun i ↦ (hM i).smul hc, ?_⟩
  rw [hessianMatrix_smul, hH, smul_add, Finset.smul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [smul_comm])

/-- Finite sums of cop-SOS-convex polynomials are cop-SOS-convex. -/
theorem IsCopSOSConvex.sum {κ : Type*} {s : Finset κ} {f : κ → MvPolynomial σ ℝ}
    (hf : ∀ k ∈ s, IsCopSOSConvex (f k)) : IsCopSOSConvex (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isCopSOSConvex_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Every coordinate monomial power `(X i) ^ k` (`k : ℕ`) is cop-SOS-convex. -/
theorem isCopSOSConvex_X_pow (i : σ) (k : ℕ) : IsCopSOSConvex ((X i : MvPolynomial σ ℝ) ^ k) := by
  classical
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simpa only [two_mul] using (isSOSConvex_X_pow_even i m).isCopSOSConvex
  · cases m with
    | zero => simpa using isCopSOSConvex_X i
    | succ r =>
      let coeff : ℝ := (2 * r + 3 : ℝ) * (2 * r + 2 : ℝ)
      have hcoeff : 0 ≤ coeff := by positivity
      let V : Matrix (Fin 1) σ (MvPolynomial σ ℝ) := Matrix.of fun _ j ↦
        if j = i then C (Real.sqrt coeff) * (X i : MvPolynomial σ ℝ) ^ r else 0
      refine ⟨0, fun l ↦ if l = i then Vᵀ * V else 0, isSOSMatrix_zero, fun l ↦ ?_, ?_⟩
      · by_cases hli : l = i <;> [exact (by simp only [hli, ↓reduceIte]; exact ⟨1, V, rfl⟩);
          exact (by simp only [hli, ↓reduceIte]; exact isSOSMatrix_zero)]
      · have hp1 : ∀ c : σ, pderiv c ((X i : MvPolynomial σ ℝ) ^ (2 * (r + 1) + 1)) =
            if i = c then C ((2 * r + 3 : ℕ) : ℝ) * (X i : MvPolynomial σ ℝ) ^ (2 * r + 2)
            else 0 := fun c ↦ by
          rw [pderiv_pow, pderiv_X_ite]; by_cases hci : i = c
          · simp only [hci, ↓reduceIte, mul_one, show 2 * (r + 1) + 1 - 1 = 2 * r + 2 by omega,
              ← C_eq_natCast]; congr 2
          · simp [hci]
        refine Matrix.ext fun a b ↦ ?_
        simp only [hessianMatrix_apply, hp1, Matrix.add_apply, Matrix.zero_apply, zero_add,
          Matrix.smul_apply, smul_eq_mul, smul_ite, smul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply,
          V, Matrix.of_apply]
        by_cases hbi : b = i
        · subst hbi; simp only [↓reduceIte, pderiv_C_mul, pderiv_pow, pderiv_X_ite]
          by_cases hai : a = b
          · subst hai; simp only [↓reduceIte, mul_one]
            rw [show X a * ((C (Real.sqrt coeff) * X a ^ r) * (C (Real.sqrt coeff) * X a ^ r)) =
                (C (Real.sqrt coeff) * C (Real.sqrt coeff)) * (X a * (X a ^ r * X a ^ r)) by ring,
              show C (σ := σ) (Real.sqrt coeff) * C (Real.sqrt coeff) = C coeff by
                rw [← map_mul, Real.mul_self_sqrt hcoeff],
              show (X a : MvPolynomial σ ℝ) ^ r * (X a : MvPolynomial σ ℝ) ^ r =
                (X a : MvPolynomial σ ℝ) ^ (2 * r) by rw [← pow_add, two_mul],
              ← pow_succ', show 2 * r + 2 - 1 = 2 * r + 1 by omega, ← C_eq_natCast, ← mul_assoc,
              ← map_mul]
            congr 2; dsimp [coeff]; push_cast; ring
          · simp [hai, Ne.symm hai]
        · simp [hbi, Ne.symm hbi]

/-- Every quadratic form for a positive semidefinite matrix `Q` is cop-SOS-convex. -/
theorem isCopSOSConvex_quadForm {Q : Matrix σ σ ℝ} (hQ : Q.PosSemidef) :
    IsCopSOSConvex (∑ i : σ, ∑ j : σ, C (Q i j) * (X i : MvPolynomial σ ℝ) * X j) :=
  (isSOSConvex_quadForm hQ).isCopSOSConvex

/-- The Hessian of a cop-SOS-convex polynomial is PSD everywhere on `{x | ∀ i, 0 ≤ x i}`. -/
theorem IsCopSOSConvex.posSemidef_hessianMatrix_eval {p : MvPolynomial σ ℝ}
    (hp : IsCopSOSConvex p) {x : σ → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ((hessianMatrix p).map (eval x)).PosSemidef := by
  obtain ⟨M₀, M, hM₀, hM, hH⟩ := hp
  have hmap : (hessianMatrix p).map (eval x) =
      M₀.map (eval x) + ∑ i : σ, x i • (M i).map (eval x) := Matrix.ext fun a b ↦ by
    simp [hH, Matrix.sum_apply, Matrix.smul_apply]
  rw [hmap]; refine (hM₀.posSemidef_eval x).add ?_; classical
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Matrix.PosSemidef.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]; exact (((hM i).posSemidef_eval x).smul (hx i)).add ih

end CopSOSConvexBasic

/-- `{p : MvPolynomial σ ℝ | IsCopSOSConvex p}` is a convex cone. -/
theorem convex_setOf_isCopSOSConvex (σ : Type*) [Fintype σ] :
    Convex ℝ {p : MvPolynomial σ ℝ | IsCopSOSConvex p} :=
  fun _ hp _ hq _ _ ha hb _ ↦ (hp.smul ha).add (hq.smul hb)

section BetaAndAffLine

variable {σ : Type*}

private noncomputable def weightIntegral (μ : ℕ → ℝ) :
    Polynomial (MvPolynomial σ ℝ) →+ MvPolynomial σ ℝ where
  toFun f := f.sum fun k a ↦ C (μ k) * a
  map_zero' := by simp
  map_add' _ _ := Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)

private lemma weightIntegral_monomial (μ : ℕ → ℝ) (k : ℕ) (a : MvPolynomial σ ℝ) :
    weightIntegral μ (Polynomial.monomial k a) = C (μ k) * a := by
  simp [weightIntegral, Polynomial.sum_monomial_index]

private lemma weightIntegral_C_mul (μ : ℕ → ℝ) (c : MvPolynomial σ ℝ)
    (f : Polynomial (MvPolynomial σ ℝ)) :
    weightIntegral μ (Polynomial.C c * f) = c * weightIntegral μ f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [mul_add, map_add, hp, hq]
  | monomial k a =>
    rw [Polynomial.C_mul_monomial, weightIntegral_monomial, weightIntegral_monomial]; ring

private noncomputable def μ₀ (k : ℕ) : ℝ := 1 / ((k + 1 : ℝ) * (k + 2 : ℝ))

private noncomputable def μ₁ (k : ℕ) : ℝ := 2 / ((k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ))

private noncomputable def μ₂ (k : ℕ) : ℝ := 1 / ((k + 2 : ℝ) * (k + 3 : ℝ))

private lemma μ₀_sub_succ (k : ℕ) : μ₀ k - μ₀ (k + 1) = μ₁ k := by
  dsimp [μ₀, μ₁]; have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity;
  have h3 : (k : ℝ) + 3 ≠ 0 := by positivity
  push_cast; field_simp [h1, h2, h3]; ring

private lemma weightIntegral_one_sub_X (f : Polynomial (MvPolynomial σ ℝ)) :
    weightIntegral μ₀ ((1 - Polynomial.X) * f) = weightIntegral μ₁ f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [mul_add, map_add, hp, hq]
  | monomial k a =>
    rw [sub_mul, one_mul, show Polynomial.X * Polynomial.monomial k a =
        Polynomial.monomial (k + 1) a by
      rw [← Polynomial.monomial_one_one_eq_X, Polynomial.monomial_mul_monomial, one_mul, add_comm],
      map_sub, weightIntegral_monomial, weightIntegral_monomial, weightIntegral_monomial,
      ← sub_mul, ← map_sub, μ₀_sub_succ]

private lemma weightIntegral_X_mul (f : Polynomial (MvPolynomial σ ℝ)) :
    weightIntegral μ₀ (Polynomial.X * f) = weightIntegral μ₂ f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [mul_add, map_add, hp, hq]
  | monomial k a =>
    rw [show Polynomial.X * Polynomial.monomial k a = Polynomial.monomial (k + 1) a by
      rw [← Polynomial.monomial_one_one_eq_X, Polynomial.monomial_mul_monomial, one_mul, add_comm],
      weightIntegral_monomial, weightIntegral_monomial,
      show μ₀ (k + 1) = μ₂ k by dsimp [μ₀, μ₂]; push_cast; ring]

private lemma weightIntegral_μ₀_derivative_derivative (g : Polynomial (MvPolynomial σ ℝ)) :
    weightIntegral μ₀ (Polynomial.derivative (Polynomial.derivative g)) =
      g.eval 1 - g.eval 0 - (Polynomial.derivative g).eval 0 := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]; ring
  | monomial n a => match n with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have hne : ((k + 1 : ℝ) * (k + 2 : ℝ)) ≠ 0 := by positivity
      rw [show Polynomial.derivative (Polynomial.derivative (Polynomial.monomial (k + 2) a)) =
          Polynomial.monomial k (C ((k + 1 : ℝ) * (k + 2 : ℝ)) * a) by
        rw [Polynomial.derivative_monomial, Polynomial.derivative_monomial,
          show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega]
        congr 1; rw [← C_eq_natCast, ← C_eq_natCast]; push_cast; rw [RingHom.map_mul]; ring,
        weightIntegral_monomial, show C (μ₀ k) * (C ((k + 1 : ℝ) * (k + 2 : ℝ)) * a) = a by
          dsimp [μ₀]; rw [← mul_assoc, ← map_mul, one_div_mul_cancel hne, map_one, one_mul],
        Polynomial.eval_monomial, one_pow, mul_one, Polynomial.eval_monomial, zero_pow (by omega),
        mul_zero, Polynomial.derivative_monomial, show k + 2 - 1 = k + 1 by omega,
        Polynomial.eval_monomial, zero_pow (by omega), mul_zero, sub_zero, sub_zero]

private lemma isSumSq_weightIntegral_sq {μ : ℕ → ℝ} {ρ : ℝ → ℝ}
    (hρ_cont : Continuous ρ) (hρ_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ρ t)
    (hμ : ∀ k : ℕ, μ k = ∫ t in (0 : ℝ)..1, ρ t * t ^ k)
    (w : Polynomial (MvPolynomial σ ℝ)) : IsSumSq (weightIntegral μ (w ^ 2)) := by
  classical
  let N : ℕ := w.natDegree + 1
  have hsq : w ^ 2 = ∑ a : Fin N, ∑ b : Fin N,
      Polynomial.monomial (a.val + b.val) (w.coeff a.val * w.coeff b.val) := by
    conv_lhs => rw [sq, show w = ∑ a : Fin N, Polynomial.monomial a.val (w.coeff a.val) by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ Polynomial.monomial k (w.coeff k))]
      exact w.as_sum_range]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Polynomial.monomial_mul_monomial]
  let M : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun a b ↦ μ (a.val + b.val)
  have hM : M.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr <| Matrix.ext fun a b ↦ by
      simp only [M, Matrix.transpose_apply, Matrix.of_apply, add_comm b.val a.val]) fun v ↦ by
      have hexp : (fun t : ℝ ↦ ρ t * (∑ a : Fin N, v a * t ^ a.val) ^ 2) =
          fun t : ℝ ↦ ∑ a : Fin N, ∑ b : Fin N, (v a * v b) * (ρ t * t ^ (a.val + b.val)) := by
        ext t; rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [pow_add]; ring
      rw [show star v ⬝ᵥ (M *ᵥ v) = ∫ t in (0 : ℝ)..1, ρ t * (∑ a : Fin N, v a * t ^ a.val) ^ 2 by
        rw [hexp, intervalIntegral.integral_finsetSum (fun a _ ↦
          Continuous.intervalIntegrable (by fun_prop) 0 1)]
        simp only [star_trivial, dotProduct, Matrix.mulVec, M, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [intervalIntegral.integral_finsetSum (fun b _ ↦
          (hρ_cont.mul (continuous_pow (a.val + b.val))).intervalIntegrable 0 1 |>.const_mul _)]
        exact Finset.sum_congr rfl fun b _ ↦ by
          rw [intervalIntegral.integral_const_mul, ← hμ (a.val + b.val)]; ring]
      exact intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
        mul_nonneg (hρ_nonneg t ht) (sq_nonneg _)
  open scoped MatrixOrder in
  let R := CFC.sqrt M
  have hR_symm : ∀ a b, R a b = R b a := fun a b ↦ by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using
      congrFun (congrFun (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian b) a
  have hRR : R * R = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have hM_entry : ∀ a b : Fin N, μ (a.val + b.val) = ∑ l : Fin N, R l a * R l b := fun a b ↦ by
    have h := congrFun (congrFun hRR a) b
    simp only [M, Matrix.mul_apply, Matrix.of_apply] at h; rw [← h]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hR_symm a l]
  rw [show weightIntegral μ (w ^ 2) = ∑ l : Fin N, (∑ a : Fin N, C (R l a) * w.coeff a.val) ^ 2 by
    rw [hsq, map_sum]
    have h1 : ∑ a : Fin N, weightIntegral μ (∑ b : Fin N,
          Polynomial.monomial (a.val + b.val) (w.coeff a.val * w.coeff b.val)) =
        ∑ a : Fin N, ∑ b : Fin N, ∑ l : Fin N, C (R l a * R l b) *
            (w.coeff a.val * w.coeff b.val) :=
      Finset.sum_congr rfl fun a _ ↦ by
        rw [map_sum]; exact Finset.sum_congr rfl fun b _ ↦ by
          rw [weightIntegral_monomial, hM_entry a b, map_sum, Finset.sum_mul]
    rw [h1, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by rw [map_mul]; ring]
  exact IsSumSq.sum_sq Finset.univ _

private lemma integral_one_sub_mul_pow (k : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) * t ^ k = μ₀ k := by
  rw [show (fun t : ℝ ↦ (1 - t) * t ^ k) = fun t : ℝ ↦ t ^ k - t ^ (k + 1) by ext t; ring,
    intervalIntegral.integral_sub ((continuous_pow k).intervalIntegrable 0 1)
      ((continuous_pow (k + 1)).intervalIntegrable 0 1), integral_pow, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity;
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  dsimp [μ₀]; push_cast; field_simp [h1, h2]; ring

private lemma isSumSq_weightIntegral_μ₀ (w : Polynomial (MvPolynomial σ ℝ)) :
    IsSumSq (weightIntegral μ₀ (w ^ 2)) :=
  isSumSq_weightIntegral_sq (ρ := fun t ↦ 1 - t) (by fun_prop)
    (fun t ht ↦ sub_nonneg.mpr ht.2) (fun k ↦ (integral_one_sub_mul_pow k).symm) w

private lemma isSumSq_weightIntegral_μ₁ (w : Polynomial (MvPolynomial σ ℝ)) :
    IsSumSq (weightIntegral μ₁ (w ^ 2)) :=
  isSumSq_weightIntegral_sq (ρ := fun t ↦ (1 - t) ^ 2) (by fun_prop) (fun _ _ ↦ sq_nonneg _)
    (fun k ↦ by
      rw [show (fun t : ℝ ↦ (1 - t) ^ 2 * t ^ k) =
          fun t : ℝ ↦ (1 - t) * t ^ k - (1 - t) * t ^ (k + 1) by ext t; ring,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1),
        integral_one_sub_mul_pow, integral_one_sub_mul_pow, μ₀_sub_succ]) w

private lemma isSumSq_weightIntegral_μ₂ (w : Polynomial (MvPolynomial σ ℝ)) :
    IsSumSq (weightIntegral μ₂ (w ^ 2)) :=
  isSumSq_weightIntegral_sq (ρ := fun t ↦ (1 - t) * t) (by fun_prop)
    (fun t ht ↦ mul_nonneg (sub_nonneg.mpr ht.2) ht.1) (fun k ↦ by
      rw [show (fun t : ℝ ↦ (1 - t) * t * t ^ k) = fun t : ℝ ↦ (1 - t) * t ^ (k + 1) by
        ext t; ring, integral_one_sub_mul_pow]
      dsimp [μ₀, μ₂]; push_cast; ring) w

private noncomputable def affLine {A : Type*} [CommRing A] [Algebra ℝ A] (a b : σ → A) :
    MvPolynomial σ ℝ →ₐ[ℝ] Polynomial A :=
  aeval fun i : σ ↦ Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)

private lemma eval_zero_affLine {A : Type*} [CommRing A] [Algebra ℝ A]
    (a b : σ → A) (q : MvPolynomial σ ℝ) : (affLine a b q).eval 0 = aeval a q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [affLine] | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [affLine, map_mul, Polynomial.eval_mul, aeval_X, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, zero_mul, add_zero] at hp ⊢; rw [hp]

private lemma eval_one_affLine {A : Type*} [CommRing A] [Algebra ℝ A]
    (a b : σ → A) (q : MvPolynomial σ ℝ) : (affLine a b q).eval 1 = aeval (a + b) q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [affLine] | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [affLine, map_mul, Polynomial.eval_mul, aeval_X, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, one_mul, Pi.add_apply] at hp ⊢; rw [hp]

private lemma derivative_affLine [Fintype σ] {A : Type*} [CommRing A] [Algebra ℝ A]
    (a b : σ → A) (q : MvPolynomial σ ℝ) :
    Polynomial.derivative (affLine a b q) =
      ∑ i : σ, affLine a b (pderiv i q) * Polynomial.C (b i) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C r => simp [affLine]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, show Polynomial.derivative (affLine a b (X j)) =
      Polynomial.C (b j) by simp [affLine], Finset.sum_mul]
    simp_rw [fun i : σ ↦ show affLine a b (pderiv i (p * X j)) * Polynomial.C (b i) =
        affLine a b (pderiv i p) * Polynomial.C (b i) * affLine a b (X j) +
          (if j = i then affLine a b p * Polynomial.C (b i) else 0) by
      rw [pderiv_mul, pderiv_X_ite]; split_ifs <;> simp [map_add, map_mul] <;> ring]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ j), add_comm]

private lemma isSumSq_finset_sum {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial σ ℝ)
    (hf : ∀ k ∈ s, IsSumSq (f k)) : IsSumSq (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsSumSq.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

end BetaAndAffLine

section CopSOSRemainderAndJensen

variable {σ : Type*} [Fintype σ]

private lemma quad_affLine_sos {m : ℕ} (z : σ → ℝ)
    (W : Matrix (Fin m) σ (MvPolynomial σ ℝ)) :
    let φ := affLine (fun i ↦ C (z i)) (fun i ↦ X i - C (z i))
    ∑ i : σ, ∑ j : σ, φ ((Wᵀ * W) j i) *
        Polynomial.C (X j - C (z j)) * Polynomial.C (X i - C (z i)) =
      ∑ r : Fin m, (∑ j : σ, φ (W r j) * Polynomial.C (X j - C (z j))) ^ 2 := by
  intro φ
  simp only [Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma exists_orthant_isSumSq_firstOrderRemainder {p : MvPolynomial σ ℝ}
    (hp : IsCopSOSConvex p) {z : σ → ℝ} (hz : ∀ i, 0 ≤ z i) :
    ∃ (s₀ : MvPolynomial σ ℝ) (s : σ → MvPolynomial σ ℝ),
      IsSumSq s₀ ∧ (∀ i, IsSumSq (s i)) ∧ firstOrderRemainder p z = s₀ + ∑ i, X i * s i := by
  obtain ⟨M₀, M, ⟨n₀, V₀, rfl⟩, hM, hH⟩ := hp
  have hM_fac : ∀ k : σ, ∃ (n : ℕ) (V : Matrix (Fin n) σ (MvPolynomial σ ℝ)), M k = Vᵀ * V := hM
  choose n V hV using hM_fac
  let a : σ → MvPolynomial σ ℝ := fun i ↦ C (z i)
  let b : σ → MvPolynomial σ ℝ := fun i ↦ X i - C (z i); let φ := affLine a b
  have hae0 : ∀ q : MvPolynomial σ ℝ, aeval a q = C (eval z q) := fun q ↦ by
    induction q using MvPolynomial.induction_on with
    | C r => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂] | mul_X _ i h₁ => simp [a, map_mul, h₁]
  have hrem_eq : firstOrderRemainder p z =
      weightIntegral μ₀ (Polynomial.derivative (Polynomial.derivative (φ p))) := by
    rw [weightIntegral_μ₀_derivative_derivative, eval_one_affLine, eval_zero_affLine,
      show aeval (a + b) = AlgHom.id ℝ (MvPolynomial σ ℝ) by ext i; simp [a, b],
      AlgHom.id_apply, hae0, show (Polynomial.derivative (φ p)).eval 0 =
        ∑ i : σ, C (eval z (pderiv i p)) * b i by
      rw [derivative_affLine]; change Polynomial.evalRingHom 0 _ = _; rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (φ (pderiv i p) * Polynomial.C (b i)).eval 0 = _
      rw [Polynomial.eval_mul, eval_zero_affLine, Polynomial.eval_C, hae0], firstOrderRemainder_def]
  let w₀ := fun r : Fin n₀ ↦ ∑ j : σ, φ (V₀ r j) * Polynomial.C (b j)
  let w := fun (k : σ) (r : Fin (n k)) ↦ ∑ j : σ, φ (V k r j) * Polynomial.C (b j)
  have hderiv2 : Polynomial.derivative (Polynomial.derivative (φ p)) = (∑ r : Fin n₀, w₀ r ^ 2) +
      ∑ k : σ, Polynomial.C (C (z k)) * ((1 - Polynomial.X) * ∑ r : Fin (n k), w k r ^ 2) +
      ∑ k : σ, Polynomial.C (X k) * (Polynomial.X * ∑ r : Fin (n k), w k r ^ 2) := by
    rw [derivative_affLine, map_sum, show ∑ i : σ, Polynomial.derivative (φ (pderiv i p) *
        Polynomial.C (b i)) = ∑ i : σ, ∑ j : σ, φ (hessianMatrix p j i) * Polynomial.C (b j) *
        Polynomial.C (b i) from Finset.sum_congr rfl fun i _ ↦ by
      rw [Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero,
        derivative_affLine, Finset.sum_mul]; rfl]
    simp_rw [fun i j : σ ↦ show φ (hessianMatrix p j i) =
        φ ((V₀ᵀ * V₀) j i) + ∑ k : σ, φ (X k) * φ (M k j i) by
      have hentry := congrFun (congrFun hH j) i
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hentry
      rw [hentry, map_add, map_sum]
      exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ map_mul _ _ _),
      add_mul, Finset.sum_add_distrib]
    have hrew : ∑ i : σ, ∑ j : σ, (∑ k : σ, φ (X k) * φ (M k j i)) *
          Polynomial.C (b j) * Polynomial.C (b i) =
        ∑ k : σ, φ (X k) * ∑ i : σ, ∑ j : σ, φ (M k j i) *
          Polynomial.C (b j) * Polynomial.C (b i) := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [quad_affLine_sos z V₀, hrew, show ∑ k : σ, φ (X k) * ∑ i : σ, ∑ j : σ, φ (M k j i) *
        Polynomial.C (b j) * Polynomial.C (b i) =
        ∑ k : σ, Polynomial.C (C (z k)) * ((1 - Polynomial.X) * ∑ r : Fin (n k), w k r ^ 2) +
          ∑ k : σ, Polynomial.C (X k) * (Polynomial.X * ∑ r : Fin (n k), w k r ^ 2) by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hV k, quad_affLine_sos z (V k), show φ (X k) =
        Polynomial.C (C (z k)) * (1 - Polynomial.X) + Polynomial.C (X k) * Polynomial.X by
          simp only [φ, affLine, aeval_X, a, b, map_sub]; ring]; ring]; ring
  let s₀ := (∑ r : Fin n₀, weightIntegral μ₀ (w₀ r ^ 2)) +
    ∑ k : σ, C (z k) * ∑ r : Fin (n k), weightIntegral μ₁ (w k r ^ 2)
  refine ⟨s₀, fun k ↦ ∑ r : Fin (n k), weightIntegral μ₂ (w k r ^ 2),
    (isSumSq_finset_sum Finset.univ _ fun r _ ↦ isSumSq_weightIntegral_μ₀ (w₀ r)).add
      (isSumSq_finset_sum Finset.univ _ fun k _ ↦ ((show (C (z k) : MvPolynomial σ ℝ) =
        C (Real.sqrt (z k)) ^ 2 by rw [← map_pow, Real.sq_sqrt (hz k)]) ▸
        (IsSquare.sq _).isSumSq).mul (isSumSq_finset_sum Finset.univ _ fun r _ ↦
          isSumSq_weightIntegral_μ₁ (w k r))),
    fun k ↦ isSumSq_finset_sum Finset.univ _ fun r _ ↦ isSumSq_weightIntegral_μ₂ (w k r), ?_⟩
  rw [hrem_eq, hderiv2, map_add, map_add, map_sum, map_sum, map_sum]; dsimp only [s₀]; congr 1
  · congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [weightIntegral_C_mul, weightIntegral_one_sub_X, map_sum]
  · exact Finset.sum_congr rfl fun k _ ↦ by
      rw [weightIntegral_C_mul, weightIntegral_X_mul, map_sum]

/-- **First-order supporting hyperplane inequality on the nonnegative orthant**. -/
theorem IsCopSOSConvex.firstOrder_ineq_nonnegOrthant {p : MvPolynomial σ ℝ}
    (hp : IsCopSOSConvex p) {z x : σ → ℝ} (hz : ∀ i, 0 ≤ z i) (hx : ∀ i, 0 ≤ x i) :
    eval z p + ∑ i : σ, eval z (pderiv i p) * (x i - z i) ≤ eval x p := by
  obtain ⟨s₀, s, hs₀, hs, hrem⟩ := exists_orthant_isSumSq_firstOrderRemainder hp hz
  have hev : 0 ≤ eval x (firstOrderRemainder p z) := by
    rw [hrem, map_add, map_sum]
    refine add_nonneg (isSumSq_eval_nonneg hs₀ x) (Finset.sum_nonneg fun i _ ↦ ?_)
    rw [map_mul, eval_X]; exact mul_nonneg (hx i) (isSumSq_eval_nonneg (hs i) x)
  rw [eval_firstOrderRemainder] at hev; linarith

/-- Every cop-SOS-convex polynomial defines a convex function on `{x : σ → ℝ | ∀ i, 0 ≤ x i}`. -/
theorem IsCopSOSConvex.convexOn_nonnegOrthant {p : MvPolynomial σ ℝ} (hp : IsCopSOSConvex p) :
    ConvexOn ℝ {x : σ → ℝ | ∀ i, 0 ≤ x i} (fun x ↦ eval x p) := by
  refine ⟨fun x hx y hy a b ha hb _ i ↦ add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)),
    fun x hx y hy a b ha hb hab ↦ ?_⟩
  let z := a • x + b • y
  have hz : ∀ i, 0 ≤ z i := fun i ↦ add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  have hmulx := mul_le_mul_of_nonneg_left (hp.firstOrder_ineq_nonnegOrthant hz hx) ha
  have hmuly := mul_le_mul_of_nonneg_left (hp.firstOrder_ineq_nonnegOrthant hz hy) hb
  have hcancel : a * (∑ i : σ, eval z (pderiv i p) * (x i - z i)) +
      b * (∑ i : σ, eval z (pderiv i p) * (y i - z i)) = 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ by
      have hlin : a * (x i - z i) + b * (y i - z i) = 0 := by
        have : z i = a * x i + b * y i := rfl
        calc a * (x i - z i) + b * (y i - z i) = (a * x i + b * y i) - (a + b) * z i := by ring
          _ = 0 := by rw [← this, hab]; ring
      calc a * (eval z (pderiv i p) * (x i - z i)) + b * (eval z (pderiv i p) * (y i - z i))
          = eval z (pderiv i p) * (a * (x i - z i) + b * (y i - z i)) := by ring
        _ = 0 := by rw [hlin, mul_zero]
  have hsum : (a + b) * eval z p ≤ a * eval x p + b * eval y p := by linarith
  rw [hab, one_mul] at hsum; simpa only [smul_eq_mul] using hsum

/-- For cop-SOS-convex `p` with `p.totalDegree ≤ 2 * d` and `z ≥ 0`,
`firstOrderRemainder p z` lies in `IsNonnegOrthantQMod d`. -/
theorem IsCopSOSConvex.isNonnegOrthantQMod_firstOrderRemainder {d : ℕ}
    {p : MvPolynomial σ ℝ} (hp : IsCopSOSConvex p) (hdeg : p.totalDegree ≤ 2 * d)
    {z : σ → ℝ} (hz : ∀ i, 0 ≤ z i) : IsNonnegOrthantQMod d (firstOrderRemainder p z) := by
  obtain ⟨s₀, s, hs₀, hs, hrem⟩ := exists_orthant_isSumSq_firstOrderRemainder hp hz
  exact isNonnegOrthantQMod_of_totalDegree_le hs₀ hs hrem
    (firstOrderRemainder_totalDegree_le hdeg z)

/-- **Cop-SOS-Convex Jensen Inequality for Riesz Functionals**. -/
theorem IsCopSOSConvex.eval_firstMoment_le {d : ℕ} {p : MvPolynomial σ ℝ}
    (hp : IsCopSOSConvex p) (hdeg : p.totalDegree ≤ 2 * d)
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hL1 : L 1 = 1) (hM : (momentMatrix d L).PosSemidef)
    (hL : 1 ≤ d → ∀ i, (localizingMatrix (d - 1) (X i) L).PosSemidef) :
    eval (fun i ↦ L (X i)) p ≤ L p := by
  have hLC : ∀ r : ℝ, L (C r) = r := fun r ↦ by
    rw [C_eq_smul_one, map_smul, hL1, smul_eq_mul, mul_one]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg), eval_C, hLC]
  · have hnonneg := rieszLinearMap_nonneg_of_isNonnegOrthantQMod
      (hp.isNonnegOrthantQMod_firstOrderRemainder hdeg fun i ↦ by
        simpa only [mul_one] using
          posSemidef_localizingMatrix_iff.mp (hL hd i) 1 (isBoundedDegreeSOS_one (d - 1))) hM hL
    rw [firstOrderRemainder_def, map_sub, map_sub, hLC, map_sum,
      Finset.sum_eq_zero fun i _ ↦ by rw [← smul_eq_C_mul, map_smul, map_sub, hLC]; simp,
      sub_zero] at hnonneg
    linarith

/-- **Cop-SOS-Convex Jensen Inequality for Truncated Moment Sequences**. -/
theorem IsCopSOSConvex.eval_firstMoment_le_truncatedRieszMap {d : ℕ} {p : MvPolynomial σ ℝ}
    (hp : IsCopSOSConvex p) (hdeg : p.totalDegree ≤ 2 * d)
    {y : BoundedDegreeIndex σ (2 * d) → ℝ} (hy0 : y ⟨0, by simp⟩ = 1)
    (hM : (momentMatrix d (truncatedRieszMap d y)).PosSemidef)
    (hL : 1 ≤ d → ∀ i, (localizingMatrix (d - 1) (X i) (truncatedRieszMap d y)).PosSemidef) :
    eval (fun i ↦ truncatedRieszMap d y (X i)) p ≤ truncatedRieszMap d y p :=
  hp.eval_firstMoment_le hdeg (by rw [truncatedRieszMap_one, hy0]) hM hL

end CopSOSRemainderAndJensen

section RenameAndStructure

private lemma pderiv_rename_eq_zero_of_notMem_range {σ τ : Type*} {ι : τ → σ}
    (q : MvPolynomial τ ℝ) {a : σ} (ha : a ∉ Set.range ι) :
    pderiv a (MvPolynomial.rename ι q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C r => rw [rename_C, pderiv_C]
  | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
  | mul_X p₁ j h₁ =>
    rw [map_mul, rename_X, pderiv_mul, h₁, zero_mul, zero_add,
      pderiv_X_of_ne (fun heq ↦ ha ⟨j, heq⟩), mul_zero]

private lemma killCompl_pderiv {σ τ : Type*} {ι : τ → σ} (hι : Function.Injective ι)
    (u : τ) (p : MvPolynomial σ ℝ) : killCompl hι (pderiv (ι u) p) = pderiv u (killCompl hι p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simp | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X p₁ j h₁ =>
    rw [pderiv_mul, map_add, map_mul, map_mul, h₁, map_mul, pderiv_mul]
    by_cases hj : j ∈ Set.range ι
    · obtain ⟨v, rfl⟩ := hj
      rw [show killCompl hι (X (ι v) : MvPolynomial σ ℝ) = X v by
        simpa only [rename_X] using killCompl_rename_app hι (X v : MvPolynomial τ ℝ),
        pderiv_X_ite, pderiv_X_ite]
      by_cases hvu : v = u; · subst hvu; simp
      · simp [hvu, show ι v ≠ ι u from fun heq ↦ hvu (hι heq)]
    · simp [pderiv_X_of_ne (fun heq ↦ hj ⟨u, heq.symm⟩),
        show killCompl hι (X j : MvPolynomial σ ℝ) = 0 by
          dsimp only [killCompl]; rw [aeval_X, dite_eq_right fun h ↦ absurd h hj]]

/-- **Variable-Restriction Invariance**: for injective `ι : τ → σ`,
`IsCopSOSConvex (MvPolynomial.rename ι q) ↔ IsCopSOSConvex q`. -/
theorem isCopSOSConvex_rename_iff {σ τ : Type*} [Fintype σ] [Fintype τ]
    {ι : τ → σ} (hι : Function.Injective ι) {q : MvPolynomial τ ℝ} :
    IsCopSOSConvex (MvPolynomial.rename ι q) ↔ IsCopSOSConvex q := by
  classical
  refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
  · obtain ⟨M₀, M, ⟨s₀, V₀, rfl⟩, hM, hH⟩ := hq
    have hM_fac : ∀ i : σ, ∃ (s : ℕ) (V : Matrix (Fin s) σ (MvPolynomial σ ℝ)), M i = Vᵀ * V := hM
    choose s V hV using hM_fac
    let W₀ := (V₀.submatrix id ι).map (killCompl hι)
    let W := fun k : τ ↦ ((V (ι k)).submatrix id ι).map (killCompl hι)
    refine ⟨W₀ᵀ * W₀, fun k ↦ (W k)ᵀ * W k, ⟨s₀, W₀, rfl⟩, fun k ↦ ⟨s (ι k), W k, rfl⟩, ?_⟩
    refine Matrix.ext fun u v ↦ ?_
    rw [show hessianMatrix q u v = killCompl hι (hessianMatrix (MvPolynomial.rename ι q)
      (ι u) (ι v)) by simp only [hessianMatrix_apply, killCompl_pderiv, killCompl_rename_app],
      hH, Matrix.add_apply, map_add, Matrix.sum_apply, map_sum, Matrix.add_apply,
      Matrix.sum_apply]
    congr 1; · simp [W₀, Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_mul]
    rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image ι)),
      Finset.sum_eq_zero (fun i hi ↦ by
        have hnot : i ∉ Set.range ι := fun ⟨k, hk⟩ ↦
          (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
        simp [Matrix.smul_apply, smul_eq_mul, map_mul, show killCompl hι (X i : MvPolynomial σ ℝ) =
          0 by dsimp only [killCompl]; rw [aeval_X, dite_eq_right fun h ↦ absurd h hnot]]),
      zero_add, Finset.sum_image (fun a _ b _ hab ↦ hι hab)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul,
      show killCompl hι (X (ι k) : MvPolynomial σ ℝ) = X k by
        simpa only [rename_X] using killCompl_rename_app hι (X k : MvPolynomial τ ℝ),
      show killCompl hι (M (ι k) (ι u) (ι v)) = ((W k)ᵀ * W k) u v by
        rw [hV (ι k)]; simp [W, Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_mul]]
  · obtain ⟨M₀, M, ⟨s₀, V₀, rfl⟩, hM, hH⟩ := hq
    have hM_fac : ∀ k : τ, ∃ (s : ℕ) (V : Matrix (Fin s) τ (MvPolynomial τ ℝ)), M k = Vᵀ * V := hM
    choose s V hV using hM_fac
    let liftV : ∀ {m : ℕ}, Matrix (Fin m) τ (MvPolynomial τ ℝ) →
        Matrix (Fin m) σ (MvPolynomial σ ℝ) := fun {_} U ↦ Matrix.of fun r a ↦
      if h : a ∈ Set.range ι then MvPolynomial.rename ι (U r ((Equiv.ofInjective ι hι).symm ⟨a, h⟩))
      else 0
    let W₀ := liftV V₀
    let N : σ → Matrix σ σ (MvPolynomial σ ℝ) := fun i ↦
      if h : i ∈ Set.range ι then
        (liftV (V ((Equiv.ofInjective ι hι).symm ⟨i, h⟩)))ᵀ *
          liftV (V ((Equiv.ofInjective ι hι).symm ⟨i, h⟩))
      else 0
    refine ⟨W₀ᵀ * W₀, N, ⟨s₀, W₀, rfl⟩, fun i ↦ ?_, ?_⟩
    · by_cases hi : i ∈ Set.range ι
      · simp only [N, hi, ↓reduceDIte, isSOSMatrix_iff]; exact ⟨_, _, rfl⟩
      · simp only [N, hi, ↓reduceDIte]; exact isSOSMatrix_zero
    · have hlift_mul : ∀ {m : ℕ} (U : Matrix (Fin m) τ (MvPolynomial τ ℝ)) (a b : σ),
          ((liftV U)ᵀ * liftV U) a b =
            if ha : a ∈ Set.range ι then if hb : b ∈ Set.range ι then MvPolynomial.rename ι
              ((Uᵀ * U) ((Equiv.ofInjective ι hι).symm ⟨a, ha⟩)
                ((Equiv.ofInjective ι hι).symm ⟨b, hb⟩)) else 0 else 0 := fun U a b ↦ by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, liftV, Matrix.of_apply]
        split_ifs <;> simp [map_sum, map_mul]
      have hN_zero : ∀ i a b : σ, (a ∉ Set.range ι ∨ b ∉ Set.range ι) → N i a b = 0 := by
        intro i a b hab; dsimp only [N]; split_ifs with hi
        · rw [hlift_mul]; rcases hab with ha | hb
          · rw [dite_eq_right fun h ↦ absurd h ha]
          · by_cases ha' : a ∈ Set.range ι <;> simp [ha', hb]
        · rfl
      refine Matrix.ext fun a b ↦ ?_
      by_cases h : a ∈ Set.range ι ∧ b ∈ Set.range ι
      · obtain ⟨u, rfl⟩ := h.1; obtain ⟨v, rfl⟩ := h.2
        rw [show hessianMatrix (MvPolynomial.rename ι q) (ι u) (ι v) =
            MvPolynomial.rename ι (hessianMatrix q u v) by
          simp only [hessianMatrix_apply, pderiv_rename hι],
          hH, Matrix.add_apply, Matrix.sum_apply, map_add, map_sum, Matrix.add_apply,
          show (W₀ᵀ * W₀) (ι u) (ι v) = MvPolynomial.rename ι ((V₀ᵀ * V₀) u v) by
            dsimp only [W₀]; rw [hlift_mul, dite_eq_left ⟨u, rfl⟩, dite_eq_left ⟨v, rfl⟩,
              Equiv.ofInjective_symm_apply, Equiv.ofInjective_symm_apply]]
        congr 1
        rw [Matrix.sum_apply, ← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image ι))]
        have hcomp0 : ∑ i ∈ Finset.univ \ Finset.univ.image ι,
            ((X i : MvPolynomial σ ℝ) • N i) (ι u) (ι v) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hnot : i ∉ Set.range ι := fun ⟨k, hk⟩ ↦
              (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
            dsimp only [Matrix.smul_apply, smul_eq_mul, N]
            rw [dite_eq_right fun h ↦ absurd h hnot, Matrix.zero_apply, mul_zero]
        rw [hcomp0, zero_add, Finset.sum_image (fun x _ y _ hxy ↦ hι hxy)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Matrix.smul_apply, smul_eq_mul, show N (ι k) (ι u) (ι v) =
          MvPolynomial.rename ι (M k u v) by
            dsimp only [N]; rw [dite_eq_left ⟨k, rfl⟩, Equiv.ofInjective_symm_apply, hlift_mul,
              dite_eq_left ⟨u, rfl⟩, dite_eq_left ⟨v, rfl⟩,
              Equiv.ofInjective_symm_apply, Equiv.ofInjective_symm_apply, hV k],
          map_mul, rename_X]
      · rcases not_and_or.mp h with ha | hb
        · rw [show hessianMatrix (MvPolynomial.rename ι q) a b = 0 by
            rw [hessianMatrix_apply, pderiv_comm, pderiv_rename_eq_zero_of_notMem_range q ha,
              map_zero], Matrix.add_apply, hlift_mul, dite_eq_right (fun h ↦ absurd h ha),
            zero_add, Matrix.sum_apply]
          exact (Finset.sum_eq_zero fun i _ ↦ by
            simp [Matrix.smul_apply, hN_zero i a b (Or.inl ha)]).symm
        · have h0 : (W₀ᵀ * W₀) a b = 0 := by
            dsimp only [W₀]; rw [hlift_mul]; by_cases ha' : a ∈ Set.range ι <;> simp [ha', hb]
          rw [show hessianMatrix (MvPolynomial.rename ι q) a b = 0 by
            rw [hessianMatrix_apply, pderiv_rename_eq_zero_of_notMem_range q hb, map_zero],
            Matrix.add_apply, h0, zero_add, Matrix.sum_apply]
          exact (Finset.sum_eq_zero fun i _ ↦ by
            simp [Matrix.smul_apply, hN_zero i a b (Or.inr hb)]).symm

private lemma totalDegree_pderiv_le {σ : Type*} (i : σ) (p : MvPolynomial σ ℝ) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  refine Finset.sup_le fun m hm ↦ ?_; rw [mem_support_iff, coeff_pderiv] at hm
  have hle := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hm))
  change (m + Finsupp.single i 1).degree ≤ p.totalDegree at hle
  rw [map_add, Finsupp.degree_single] at hle; change m.degree ≤ p.totalDegree - 1; omega

private lemma exists_pderiv_pderiv_coeff_ne_zero {σ : Type*} {q : MvPolynomial σ ℝ}
    (hq : 2 ≤ q.totalDegree) : ∃ (u v : σ) (m : σ →₀ ℕ),
      (pderiv u (pderiv v q)).coeff m ≠ 0 ∧ m.degree + 2 = q.totalDegree := by
  have hne : q.support.Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty, support_eq_empty] at he; simp [he] at hq
  obtain ⟨s, hs, hsdeg⟩ := Finset.exists_mem_eq_sup q.support hne Finsupp.degree
  change q.totalDegree = s.degree at hsdeg
  have hnz : ∀ {t : σ →₀ ℕ}, 1 ≤ t.degree → ∃ w : σ, t w ≠ 0 := fun {t} ht ↦ by
    by_contra hall; push Not at hall; rw [show t = 0 from Finsupp.ext hall, map_zero] at ht; omega
  obtain ⟨v, hv⟩ := hnz (by omega : 1 ≤ s.degree); let s' := s - Finsupp.single v 1
  have hs'_add : s' + Finsupp.single v 1 = s :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hv))
  have hs'_deg : s'.degree = q.totalDegree - 1 := by
    have h := congrArg Finsupp.degree hs'_add
    rw [map_add, Finsupp.degree_single, ← hsdeg] at h; omega
  obtain ⟨u, hu⟩ := hnz (by omega : 1 ≤ s'.degree); let m := s' - Finsupp.single u 1
  have hm_add : m + Finsupp.single u 1 = s' :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hu))
  have hm_deg : m.degree + 2 = q.totalDegree := by
    have h := congrArg Finsupp.degree hm_add
    rw [map_add, Finsupp.degree_single, hs'_deg] at h; omega
  refine ⟨u, v, m, ?_, hm_deg⟩; rw [coeff_pderiv, coeff_pderiv, hm_add, hs'_add]
  exact mul_ne_zero (mul_ne_zero (mem_support_iff.mp hs) (by positivity)) (by positivity)

private lemma totalDegree_le_add_two_of_pderiv_pderiv_le {σ : Type*} {q : MvPolynomial σ ℝ}
    {B : ℕ} (hB : ∀ u v : σ, (pderiv u (pderiv v q)).totalDegree ≤ B) : q.totalDegree ≤ B + 2 := by
  by_cases hlt : q.totalDegree < 2; · omega
  push Not at hlt; obtain ⟨u, v, m, hm, hm_deg⟩ := exists_pderiv_pderiv_coeff_ne_zero hlt
  have hle : m.degree ≤ (pderiv u (pderiv v q)).totalDegree :=
    le_totalDegree (mem_support_iff.mpr hm)
  have := hle.trans (hB u v); omega

private lemma isSOSMatrix_eq_zero_of_diag_eq_zero {σ : Type*} {M : Matrix σ σ (MvPolynomial σ ℝ)}
    (hM : IsSOSMatrix M) (hdiag : ∀ u : σ, M u u = 0) : M = 0 := by
  obtain ⟨s, V, rfl⟩ := hM
  have hV0 : ∀ r : Fin s, ∀ u : σ, V r u = 0 := fun r u ↦ MvPolynomial.funext fun x ↦ by
    have hev : ∑ r' : Fin s, eval x (V r' u) ^ 2 = 0 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using congrArg (eval x) (hdiag u)
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hev r
      (Finset.mem_univ r))
  refine Matrix.ext fun u v ↦ ?_; simp [Matrix.mul_apply, hV0 _ u]

private lemma isSOSMatrix_totalDegree_apply_le_of_diag {σ : Type*}
    {M : Matrix σ σ (MvPolynomial σ ℝ)} (hM : IsSOSMatrix M) {B : ℕ}
    (hdiag : ∀ u : σ, (M u u).totalDegree ≤ B) (u v : σ) : (M u v).totalDegree ≤ B := by
  obtain ⟨s, V, rfl⟩ := hM
  have hV_deg : ∀ (r : Fin s) (w : σ), 2 * (V r w).totalDegree ≤ B := fun r w ↦ by
    have hsq_sum : (Vᵀ * V) w w = (∑ r' : Fin s, V r' w ^ 2) +
        ∑ b : Empty, X (Empty.elim b) * Empty.elim b := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, sq]
    have hle := (totalDegree_le_of_eq_sum_isSumSq_add_X_mul (σ := σ) (κ := Fin s) (κ' := Empty)
      (fun _ ↦ (IsSquare.sq _).isSumSq) (j := Empty.elim) (s₁ := Empty.elim)
      (fun b ↦ b.elim) hsq_sum (hdiag w)).1 r
    rwa [totalDegree_sq] at hle
  rw [Matrix.mul_apply]; refine totalDegree_finsetSum_le fun r _ ↦ ?_; rw [Matrix.transpose_apply]
  exact (totalDegree_mul _ _).trans (by have := hV_deg r u; have := hV_deg r v; omega)

private lemma isSOSMatrix_totalDegree_X_mul_apply_le_of_diag {σ : Type*}
    {M : Matrix σ σ (MvPolynomial σ ℝ)} (hM : IsSOSMatrix M) {i : σ} {B : ℕ}
    (hdiag : ∀ u : σ, (X i * M u u).totalDegree ≤ B) (u v : σ) :
    (X i * M u v).totalDegree ≤ B := by
  obtain ⟨s, V, rfl⟩ := hM
  have hXV_deg : ∀ (r : Fin s) (w : σ), (X i * V r w ^ 2).totalDegree ≤ B := fun r w ↦ by
    have hsq_sum : X i * (Vᵀ * V) w w = (∑ a : Empty, Empty.elim a) +
        ∑ r' : Fin s, X i * V r' w ^ 2 := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, sq, Finset.mul_sum]
    exact (totalDegree_le_of_eq_sum_isSumSq_add_X_mul (σ := σ) (κ := Empty) (κ' := Fin s)
      (s₀ := Empty.elim) (fun a ↦ a.elim) (fun _ ↦ (IsSquare.sq _).isSumSq) hsq_sum
      (hdiag w)).2 r
  rw [Matrix.mul_apply, Finset.mul_sum]; refine totalDegree_finsetSum_le fun r _ ↦ ?_
  rw [Matrix.transpose_apply]
  by_cases hru : V r u = 0; · simp [hru]
  by_cases hrv : V r v = 0; · simp [hrv]
  have h1 := hXV_deg r u; have h2 := hXV_deg r v
  rw [totalDegree_X_mul_of_ne_zero i (pow_ne_zero 2 hru), totalDegree_sq] at h1
  rw [totalDegree_X_mul_of_ne_zero i (pow_ne_zero 2 hrv), totalDegree_sq] at h2
  have hmul1 := totalDegree_mul (X i) (V r u * V r v); have hmul2 := totalDegree_mul (V r u) (V r v)
  rw [totalDegree_X] at hmul1; omega

private lemma isSOSMatrix_diag_isSumSq {σ : Type*} {M : Matrix σ σ (MvPolynomial σ ℝ)}
    (hM : IsSOSMatrix M) (u : σ) : IsSumSq (M u u) := by
  obtain ⟨s, V, rfl⟩ := hM; rw [Matrix.mul_apply]
  exact isSumSq_finset_sum Finset.univ _ fun r _ ↦ by
    rw [Matrix.transpose_apply, ← sq]; exact (IsSquare.sq _).isSumSq

/-- **Degree-Exactness of Sums of Cop-SOS-Convex Polynomials**. -/
theorem totalDegree_le_of_sum_isCopSOSConvex {σ : Type*} [Fintype σ]
    {κ : Type*} [Fintype κ] {f : κ → MvPolynomial σ ℝ}
    (hf : ∀ a, IsCopSOSConvex (f a)) (a : κ) :
    (f a).totalDegree ≤ max (∑ b, f b).totalDegree 1 := by
  have hfac : ∀ b : κ, ∃ (M₀ : Matrix σ σ (MvPolynomial σ ℝ))
      (M : σ → Matrix σ σ (MvPolynomial σ ℝ)), IsSOSMatrix M₀ ∧ (∀ i, IsSOSMatrix (M i)) ∧
        hessianMatrix (f b) = M₀ + ∑ i : σ, (X i : MvPolynomial σ ℝ) • M i := fun b ↦ hf b
  choose M₀ M hM₀ hM hH using hfac; let D : ℕ := (∑ b, f b).totalDegree
  rcases le_or_gt D 1 with hD1 | hD2
  · have hH_sum0 : hessianMatrix (∑ b, f b) = 0 := Matrix.ext fun u v ↦ by
      rw [hessianMatrix_apply, totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero
        ((totalDegree_pderiv_le v _).trans (by omega))), pderiv_C, Matrix.zero_apply]
    have hdiag_zero : ∀ u : σ, (∀ b : κ, M₀ b u u = 0) ∧ ∀ p : κ × σ, M p.1 p.2 u u = 0 :=
      fun u ↦ eq_zero_of_sum_isSumSq_add_X_mul_eq_zero (κ := κ) (κ' := κ × σ)
        (fun b ↦ isSOSMatrix_diag_isSumSq (hM₀ b) u)
        (fun p ↦ isSOSMatrix_diag_isSumSq (hM p.1 p.2) u) (by
          have h1 : hessianMatrix (∑ b, f b) u u = 0 := by rw [hH_sum0]; rfl
          rw [hessianMatrix_sum, Matrix.sum_apply] at h1
          simp_rw [hH, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h1
          rw [Finset.sum_add_distrib] at h1
          rwa [Fintype.sum_prod_type (f := fun p : κ × σ ↦ X p.2 * M p.1 p.2 u u)])
    have hHa0 : hessianMatrix (f a) = 0 := by
      rw [hH a, isSOSMatrix_eq_zero_of_diag_eq_zero (hM₀ a) fun u ↦ (hdiag_zero u).1 a, zero_add]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [isSOSMatrix_eq_zero_of_diag_eq_zero (hM a i) fun u ↦ (hdiag_zero u).2 (a, i), smul_zero]
    have hle1 : (f a).totalDegree ≤ 1 := by
      by_contra hlt; push Not at hlt
      obtain ⟨u, v, m, hm, _⟩ := exists_pderiv_pderiv_coeff_ne_zero hlt
      have h0 : (hessianMatrix (f a) u v).coeff m = 0 := by rw [hHa0]; simp
      rw [hessianMatrix_apply] at h0; exact hm h0
    exact hle1.trans (le_max_right D 1)
  · have hdiag_deg : ∀ u : σ, (∀ b : κ, (M₀ b u u).totalDegree ≤ D - 2) ∧
        ∀ p : κ × σ, (X p.2 * M p.1 p.2 u u).totalDegree ≤ D - 2 := fun u ↦
      totalDegree_le_of_eq_sum_isSumSq_add_X_mul (κ := κ) (κ' := κ × σ)
        (fun b ↦ isSOSMatrix_diag_isSumSq (hM₀ b) u)
        (fun p ↦ isSOSMatrix_diag_isSumSq (hM p.1 p.2) u) (by
          rw [← hessianMatrix_apply, hessianMatrix_sum, Matrix.sum_apply]
          simp_rw [hH, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          rw [Finset.sum_add_distrib,
            Fintype.sum_prod_type (f := fun p : κ × σ ↦ X p.2 * M p.1 p.2 u u)])
        ((totalDegree_pderiv_le u _).trans (Nat.sub_le_sub_right (totalDegree_pderiv_le u _) 1))
    exact (totalDegree_le_add_two_of_pderiv_pderiv_le fun u v ↦ by
      rw [← hessianMatrix_apply, hH a, Matrix.add_apply, Matrix.sum_apply]
      refine (totalDegree_add _ _).trans (max_le
        (isSOSMatrix_totalDegree_apply_le_of_diag (hM₀ a) (fun w ↦ (hdiag_deg w).1 a) u v)
        (totalDegree_finsetSum_le fun i _ ↦ by
          rw [Matrix.smul_apply, smul_eq_mul]
          exact isSOSMatrix_totalDegree_X_mul_apply_le_of_diag (hM a i)
            (fun w ↦ (hdiag_deg w).2 (a, i)) u v))).trans
      (by rw [Nat.sub_add_cancel hD2]; exact le_max_left D 1)

private lemma natDegree_affLine_real_le {σ : Type*} (x v : σ → ℝ) (p : MvPolynomial σ ℝ) :
    (affLine x v p).natDegree ≤ p.totalDegree := by
  let g : σ → Polynomial ℝ := fun i ↦ Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i)
  have hg_deg : ∀ i : σ, (g i).natDegree ≤ 1 := fun i ↦
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      (Polynomial.natDegree_mul_le.trans (by simp)))
  conv_lhs => rw [p.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
  rw [affLine, aeval_monomial, Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  exact (Finset.sum_le_sum fun i _ ↦ (Polynomial.natDegree_pow_le.trans
    (Nat.mul_le_mul_left _ (hg_deg i))).trans (by simp)).trans (le_totalDegree hs)

private lemma eval_affLine_real {σ : Type*} (x v : σ → ℝ) (p : MvPolynomial σ ℝ) (t : ℝ) :
    (affLine x v p).eval t = eval (x + t • v) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [affLine] | add p₁ p₂ h₁ h₂ => simp only [map_add, Polynomial.eval_add, h₁, h₂]
  | mul_X p₁ i h₁ =>
    simp only [affLine, map_mul, Polynomial.eval_mul, aeval_X, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [affLine] at h₁; rw [h₁]

private lemma cubic_eval_add_eval_neg_sub_two_eval_zero {q : Polynomial ℝ}
    (hq : q.natDegree ≤ 3) (h : ℝ) : q.eval h + q.eval (-h) - 2 * q.eval 0 =
      (Polynomial.derivative (Polynomial.derivative q)).eval 0 * h ^ 2 := by
  rw [show q = Polynomial.C (q.coeff 0) + Polynomial.C (q.coeff 1) * Polynomial.X +
      Polynomial.C (q.coeff 2) * Polynomial.X ^ 2 + Polynomial.C (q.coeff 3) * Polynomial.X ^ 3 by
    conv_lhs => rw [q.as_sum_range' (n := 4) (Nat.lt_succ_of_le hq)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      ← Polynomial.C_mul_X_pow_eq_monomial, pow_one]; ring]
  simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_C_mul_X,
    Polynomial.derivative_C_mul_X_pow, zero_add, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]; ring

private lemma eq_C_add_sum_X_of_totalDegree_le_one {σ : Type*} [Fintype σ]
    {q : MvPolynomial σ ℝ} (hq : q.totalDegree ≤ 1) :
    q = C (q.coeff 0) + ∑ k : σ, X k * C (q.coeff (Finsupp.single k 1)) := by
  classical
  let q' := C (q.coeff 0) + ∑ k : σ, X k * C (q.coeff (Finsupp.single k 1))
  have hq'_deg : q'.totalDegree ≤ 1 := (totalDegree_add _ _).trans <| max_le (by simp) <|
    totalDegree_finsetSum_le fun k _ ↦ (totalDegree_mul _ _).trans (by simp [totalDegree_X])
  ext m; rcases Nat.lt_trichotomy m.degree 1 with hm0 | hm1 | hm2
  · have hmz := eq_zero_of_degree_eq_zero (Nat.lt_one_iff.mp hm0); subst hmz
    have h0 : ∑ k : σ, (X k * C (q.coeff (Finsupp.single k 1))).coeff 0 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [coeff_X_mul']; simp
    exact (show q'.coeff 0 = q.coeff 0 by simp [q', h0]).symm
  · obtain ⟨k, hk⟩ : ∃ k : σ, m k ≠ 0 := by
      by_contra hall; push Not at hall
      rw [show m = 0 from Finsupp.ext hall, map_zero] at hm1; omega
    have hsingle := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hk)
    have hsub : (m - Finsupp.single k 1).degree = 0 := by
      have h := congrArg Finsupp.degree (tsub_add_cancel_of_le hsingle)
      rw [map_add, Finsupp.degree_single, hm1] at h; omega
    rw [show m = Finsupp.single k 1 by
      rw [← tsub_add_cancel_of_le hsingle, eq_zero_of_degree_eq_zero hsub, zero_add]]
    change q.coeff (Finsupp.single k 1) = q'.coeff (Finsupp.single k 1)
    rw [show q'.coeff (Finsupp.single k 1) = (C (q.coeff 0) : MvPolynomial σ ℝ).coeff
        (Finsupp.single k 1) +
        ∑ l : σ, (X l * C (q.coeff (Finsupp.single l 1))).coeff (Finsupp.single k 1) by simp [q'],
      coeff_C, ite_eq_right (fun h ↦ absurd h (fun h0 ↦ by
        have := congrArg (fun f : σ →₀ ℕ ↦ f k) h0; simp at this)),
      zero_add, Finset.sum_eq_single k]
    · rw [coeff_X_mul']; simp
    · intro l _ hlk; rw [coeff_X_mul', ite_eq_right fun h ↦ absurd (by
        simpa [Finsupp.single_apply] using h) hlk]
    · intro hk'; exact absurd (Finset.mem_univ k) hk'
  · change q.coeff m = q'.coeff m
    rw [coeff_eq_zero_of_totalDegree_lt (hq.trans_lt hm2),
      coeff_eq_zero_of_totalDegree_lt (hq'_deg.trans_lt hm2)]

private lemma nonneg_of_forall_pos_add_mul {a b : ℝ} (h : ∀ t : ℝ, 0 < t → 0 ≤ a + t * b) :
    0 ≤ a ∧ 0 ≤ b := by
  refine ⟨?_, ?_⟩
  · by_contra ha; push Not at ha; let t : ℝ := (-a) / (2 * (|b| + 1))
    have ht : 0 < t := div_pos (by linarith) (by positivity)
    have h1 : (|b| + 1 : ℝ) ≠ 0 := by positivity
    have heq : t * (|b| + 1) = (-a) / 2 := by dsimp [t]; field_simp
    linarith [h t ht, (mul_le_mul_of_nonneg_left (le_abs_self b) ht.le).trans
      ((mul_le_mul_of_nonneg_left (by linarith) ht.le).trans heq.le)]
  · by_contra hb; push Not at hb; let t : ℝ := (|a| + 1) / (-b)
    have ht : 0 < t := div_pos (by positivity) (by linarith)
    have hne : b ≠ 0 := hb.ne; have heq : t * b = -(|a| + 1) := by dsimp [t]; field_simp [hne]
    have h2 := h t ht; rw [heq] at h2; linarith [le_abs_self a]

/-- **Exact Cubic Characterization**: a real polynomial of total degree `≤ 3` is cop-SOS-convex
if and only if `x ↦ eval x p` is convex on `{x : σ → ℝ | ∀ i, 0 ≤ x i}`. -/
theorem cubic_isCopSOSConvex_iff_convexOn_nonnegOrthant {σ : Type*} [Fintype σ]
    {p : MvPolynomial σ ℝ} (hdeg : p.totalDegree ≤ 3) :
    IsCopSOSConvex p ↔ ConvexOn ℝ {x : σ → ℝ | ∀ i, 0 ≤ x i} (fun x ↦ eval x p) := by
  classical
  refine ⟨fun hp ↦ hp.convexOn_nonnegOrthant, fun hconv ↦ ?_⟩
  rcases isEmpty_or_nonempty σ with hemp | hne
  · exact ⟨0, fun i ↦ IsEmpty.elim hemp i, isSOSMatrix_zero, fun i ↦ IsEmpty.elim hemp i,
      Matrix.ext fun i ↦ IsEmpty.elim hemp i⟩
  · have hpos_psd : ∀ (x : σ → ℝ) (hx : ∀ i, 0 < x i) (v : σ → ℝ),
        0 ≤ v ⬝ᵥ (((hessianMatrix p).map (eval x)) *ᵥ v) := fun x hx v ↦ by
      have huniv : (Finset.univ : Finset σ).Nonempty := @Finset.univ_nonempty σ _ hne
      let h : ℝ := Finset.univ.inf' huniv fun i ↦ x i / (|v i| + 1)
      have hh_pos : 0 < h := (Finset.lt_inf'_iff huniv).mpr fun i _ ↦ div_pos (hx i) (by positivity)
      have hbd : ∀ i, h * |v i| ≤ x i := fun i ↦ by
        have hle := (le_div_iff₀ (by positivity)).mp
          (Finset.inf'_le (fun i ↦ x i / (|v i| + 1)) (Finset.mem_univ i)); nlinarith
      have hplus : ∀ i, 0 ≤ (x + h • v) i := fun i ↦ by
        have := mul_le_mul_of_nonneg_left (neg_abs_le (v i)) hh_pos.le
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *; linarith [hbd i]
      have hminus : ∀ i, 0 ≤ (x + (-h) • v) i := fun i ↦ by
        have := mul_le_mul_of_nonneg_left (le_abs_self (v i)) hh_pos.le
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *; linarith [hbd i]
      let q := affLine x v p
      have hineq := hconv.2 hplus hminus (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      dsimp only at hineq
      rw [show (1 / 2 : ℝ) • (x + h • v) + (1 / 2 : ℝ) • (x + (-h) • v) = x by
          ext i; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
        show eval x p = eval (x + (0 : ℝ) • v) p by simp, ← eval_affLine_real x v p 0,
        ← eval_affLine_real x v p h, ← eval_affLine_real x v p (-h)] at hineq
      simp only [smul_eq_mul] at hineq
      have hdiff : 0 ≤ q.eval h + q.eval (-h) - 2 * q.eval 0 := by linarith
      rw [cubic_eval_add_eval_neg_sub_two_eval_zero
        ((natDegree_affLine_real_le x v p).trans hdeg) h, show
          (Polynomial.derivative (Polynomial.derivative q)).eval 0 =
            v ⬝ᵥ (((hessianMatrix p).map (eval x)) *ᵥ v) by
        dsimp [q]; rw [derivative_affLine, map_sum]
        simp_rw [fun i : σ ↦ show Polynomial.derivative (affLine x v (pderiv i p) *
            Polynomial.C (v i)) = (∑ j : σ, affLine x v (pderiv j (pderiv i p)) *
            Polynomial.C (v j)) * Polynomial.C (v i) by
          rw [Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero,
            derivative_affLine]]
        change Polynomial.evalRingHom 0 _ = _; rw [map_sum]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
        simp_rw [fun r : MvPolynomial σ ℝ ↦ show
            (∑ j : σ, affLine x v (pderiv j r) * Polynomial.C (v j)).eval 0 =
              ∑ j : σ, eval x (pderiv j r) * v j by
          change Polynomial.evalRingHom 0 _ = _; rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change (affLine x v (pderiv j r) * Polynomial.C (v j)).eval 0 = _
          rw [Polynomial.eval_mul, eval_zero_affLine, Polynomial.eval_C, aeval_eq_eval]]
        simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, hessianMatrix_apply, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by rw [pderiv_comm]; ring] at hdiff
      exact nonneg_of_mul_nonneg_left hdiff (sq_pos_of_pos hh_pos)
    let A₀ : Matrix σ σ ℝ := Matrix.of fun i j ↦ (hessianMatrix p i j).coeff 0
    let A : σ → Matrix σ σ ℝ := fun k ↦
      Matrix.of fun i j ↦ (hessianMatrix p i j).coeff (Finsupp.single k 1)
    have hH_decomp : hessianMatrix p = A₀.map C + ∑ k : σ, (X k : MvPolynomial σ ℝ) • (A k).map C :=
      Matrix.ext fun i j ↦ by
        have h1 := totalDegree_pderiv_le i (pderiv j p); have h2 := totalDegree_pderiv_le j p
        have hij_deg : (hessianMatrix p i j).totalDegree ≤ 1 := by rw [hessianMatrix_apply]; omega
        rw [Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply]
        (conv_lhs => rw [eq_C_add_sum_X_of_totalDegree_le_one hij_deg]); rfl
    have hH_eval : ∀ x : σ → ℝ, (hessianMatrix p).map (eval x) = A₀ + ∑ k : σ, x k • A k :=
      fun x ↦ Matrix.ext fun i j ↦ by simp [hH_decomp, Matrix.sum_apply, Matrix.smul_apply]
    have hA₀_psd : A₀.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr <| Matrix.ext fun i j ↦ by
        simp [A₀, hessianMatrix_apply, pderiv_comm]) fun v ↦ by
      rw [star_trivial]
      refine (nonneg_of_forall_pos_add_mul (b := ∑ k : σ, v ⬝ᵥ (A k *ᵥ v)) fun ε hε ↦ ?_).1
      have h1 := hpos_psd (fun _ ↦ ε) (fun _ ↦ hε) v
      rw [hH_eval, Matrix.add_mulVec, dotProduct_add] at h1
      simpa [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
        ← Finset.mul_sum] using h1
    have hA_psd : ∀ k : σ, (A k).PosSemidef := fun k ↦
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr <|
        Matrix.ext fun i j ↦ by simp [A, hessianMatrix_apply, pderiv_comm]) fun v ↦ by
        rw [star_trivial]
        refine (nonneg_of_forall_pos_add_mul
          (a := v ⬝ᵥ (A₀ *ᵥ v) + ∑ i ∈ Finset.univ.erase k, v ⬝ᵥ (A i *ᵥ v)) fun t ht ↦ ?_).2
        let x : σ → ℝ := fun i ↦ if i = k then t else 1
        have h1 := hpos_psd x (fun i ↦ by dsimp [x]; split_ifs <;> linarith) v
        rw [hH_eval, Matrix.add_mulVec, dotProduct_add] at h1
        rw [show v ⬝ᵥ ((∑ i : σ, x i • A i) *ᵥ v) = t * (v ⬝ᵥ (A k *ᵥ v)) +
            ∑ i ∈ Finset.univ.erase k, v ⬝ᵥ (A i *ᵥ v) by
          simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
            smul_eq_mul]
          rw [← Finset.add_sum_erase Finset.univ (fun i ↦ x i * (v ⬝ᵥ (A i *ᵥ v)))
            (Finset.mem_univ k)]
          simp only [x, ↓reduceIte]; congr 1
          exact Finset.sum_congr rfl fun i hi ↦ by
            simp only [Finset.ne_of_mem_erase hi, ↓reduceIte, one_mul]] at h1; linarith
    exact ⟨A₀.map C, fun k ↦ (A k).map C, isSOSMatrix_map_C_of_posSemidef hA₀_psd,
      fun k ↦ isSOSMatrix_map_C_of_posSemidef (hA_psd k), hH_decomp⟩

end RenameAndStructure

section Witnesses

/-- Positive and separation witness on `Fin 2`: `X 0 ^ 3 + X 1 ^ 2` is cop-SOS-convex. -/
theorem isCopSOSConvex_X_zero_cube_add_X_one_sq :
    IsCopSOSConvex ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 3 + X 1 ^ 2) :=
  (isCopSOSConvex_X_pow (0 : Fin 2) 3).add (isCopSOSConvex_X_pow (1 : Fin 2) 2)

/-- Separation witness on `Fin 2`: `X 0 ^ 3 + X 1 ^ 2` is not SOS-convex. -/
theorem not_isSOSConvex_X_zero_cube_add_X_one_sq :
    ¬ IsSOSConvex ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 3 + X 1 ^ 2) := fun h ↦ by
  have hineq := h.firstOrder_ineq (fun _ ↦ 0) ![-1, 0]
  simp only [show eval (fun _ : Fin 2 ↦ (0 : ℝ)) ((X (0 : Fin 2) :
      MvPolynomial (Fin 2) ℝ) ^ 3 + X 1 ^ 2) = 0 by simp, show eval (![-1, 0] : Fin 2 → ℝ)
      ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 3 + X 1 ^ 2) = -1 by norm_num,
    show ∀ i : Fin 2, eval (fun _ : Fin 2 ↦ (0 : ℝ)) (pderiv i ((X (0 : Fin 2) :
      MvPolynomial (Fin 2) ℝ) ^ 3 + X 1 ^ 2)) = 0 from fun i ↦ by fin_cases i <;> simp [map_add],
    zero_mul, Finset.sum_const_zero, add_zero] at hineq; linarith

/-- Negative witness on `Fin 2`: `-(X 0 ^ 3)` is not cop-SOS-convex. -/
theorem not_isCopSOSConvex_neg_X_zero_cube :
    ¬ IsCopSOSConvex (-((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 3)) := fun h ↦ by
  have hineq := h.firstOrder_ineq_nonnegOrthant (z := fun _ ↦ 0) (x := ![1, 0])
    (fun _ ↦ le_rfl) fun i ↦ by fin_cases i <;> norm_num
  simp only [show eval (fun _ : Fin 2 ↦ (0 : ℝ)) (-((X (0 : Fin 2) :
      MvPolynomial (Fin 2) ℝ) ^ 3)) = 0 by simp, show eval (![1, 0] : Fin 2 → ℝ)
      (-((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 3)) = -1 by norm_num,
    show ∀ i : Fin 2, eval (fun _ : Fin 2 ↦ (0 : ℝ)) (pderiv i (-((X (0 : Fin 2) :
      MvPolynomial (Fin 2) ℝ) ^ 3))) = 0 from fun i ↦ by fin_cases i <;> simp [map_neg],
    zero_mul, Finset.sum_const_zero, add_zero] at hineq; linarith

/-- Negative witness on `Fin 2`: `X 0 ^ 2 + X 0 * X 1 ^ 2` is not cop-SOS-convex. -/
theorem not_isCopSOSConvex_X_zero_sq_add_X_zero_mul_X_one_sq :
    ¬ IsCopSOSConvex ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 + X 0 * X 1 ^ 2) := fun h ↦ by
  have hnonneg := (h.posSemidef_hessianMatrix_eval (x := ![0, 1]) fun i ↦ by
    fin_cases i <;> norm_num).dotProduct_mulVec_nonneg ![1, -2]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.map_apply,
    hessianMatrix_apply, map_add, pderiv_pow, pderiv_mul] at hnonneg
  norm_num [pderiv_X_ite] at hnonneg

end Witnesses

end Optimization.SumOfSquares
