module

public import PaperLib.Algebra.Order.RealNullstellensatz
public import PaperLib.Optimization.SumOfSquares.FlatTruncation

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Moment–SOS Convergence and Flat Truncation on Finite Real Varieties

This module proves finite-order convergence, exactness, infeasibility detection, and Curto–Fialkow
flat truncation of the Lasserre moment–SOS hierarchy when the equality-constraint real variety
$Z(\Phi) \subseteq \mathbb{R}^\sigma$ is finite, using only standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Order-`k` moment and SOS relaxations**: `Optimization.SumOfSquares.IsMomentOrderRel`,
   `Optimization.SumOfSquares.IsOrderIdealMem`, `Optimization.SumOfSquares.IsOrderQModMem`,
   `Optimization.SumOfSquares.localizingMatrix_eq_zero_iff_forall_mul_eq_zero`, and weak
   duality (`Optimization.SumOfSquares.weakDuality_orderRelaxation`).
2. **PSD moment-kernel power cascade**: if $M_k(L) \succeq 0$ and $L(h^{2m}) = 0$ for $m \ge 1$,
   then for $k$ above the explicit cascade threshold $(2^{\lceil \log_2 m \rceil + 1} - m) \deg(h)$,
   Cauchy–Schwarz positivity forces $L(h) = 0$
   (`Optimization.SumOfSquares.truncatedRieszMap_eq_zero_of_pow_sq_eq_zero`).
3. **Finite-variety Lagrange interpolation and rank formula**: explicit Lagrange interpolants on
   any finite set of points (`Optimization.SumOfSquares.exists_lagrangeInterpolants_of_finite`)
   and exact matrix-rank counting for positive convex combinations of point-evaluation moment
   matrices (`Optimization.SumOfSquares.rank_momentMatrix_eq_card_pos_weights`).
4. **Finite-variety Moment–SOS convergence and flat truncation**: combining the Real
   Nullstellensatz (`MvPolynomial.vanishingIdeal_zeroLocus_eq_realRadical` and
   `MvPolynomial.zeroLocus_eq_empty_iff_exists_isSumSq_one_add_mem`) with finite-dimensional basis
   elimination on the vanishing subspace of degree $\le 2 T_0$ proves
   `Optimization.SumOfSquares.exists_finiteVariety_moment_convergence`:
   - If $Z(\Phi) \cap S(\Psi) = \emptyset$, the order-`k` moment relaxation is infeasible for all
     sufficiently large `k`.
   - If $Z(\Phi) \cap S(\Psi) \ne \emptyset$, every order-`k` feasible moment sequence agrees up to
     degree `2 * T₀` with a convex combination supported on $Z(\Phi) \cap S(\Psi)$, achieves
     exact relaxation equality (`sInf ≤ L f`), satisfies flat truncation `IsFlatMomentMatrix T₀ s L`
     (matching `rank M_{T₀}(L) = rank M_{T₀ - d₀}(L)` whenever `1 ≤ d₀`), and recovers the unique
     minimizer $z^*$ via first-order moments $L(X_j) = z^*_j$ and rank `1`.
5. **Nontrivial `Fin 1` / `Fin 2` witnesses**: positive finite-variety witness and negative
   infinite-variety non-flatness witness (`isMomentOrderRel_finiteBox_fin2`,
   `not_isFlatMomentMatrix_three_atoms_order_one`).

## Main declarations

- `Optimization.SumOfSquares.IsMomentOrderRel`,
  `Optimization.SumOfSquares.IsOrderIdealMem`, `Optimization.SumOfSquares.IsOrderQModMem`,
  `Optimization.SumOfSquares.weakDuality_orderRelaxation`.
- `Optimization.SumOfSquares.localizingMatrix_eq_zero_iff_forall_mul_eq_zero`,
  `Optimization.SumOfSquares.truncatedRieszMap_mul_eq_zero_of_psd_of_sq_eq_zero`,
  `Optimization.SumOfSquares.truncatedRieszMap_eq_zero_of_pow_sq_eq_zero`.
- `Optimization.SumOfSquares.exists_lagrangeInterpolants_of_finite`,
  `Optimization.SumOfSquares.rank_momentMatrix_eq_card_pos_weights`,
  `Optimization.SumOfSquares.exists_finiteVariety_moment_convergence`.
- `Optimization.SumOfSquares.isMomentOrderRel_finiteBox_fin2`,
  `Optimization.SumOfSquares.not_isFlatMomentMatrix_three_atoms_order_one`.

## References

* Jiyoung Choi, Jiawang Nie, Xindong Tang, Suhan Zhong, *Generalized Nash equilibrium problems
  with quasi-linear constraints*, arXiv:2405.03926 (2026) (source licensed under CC BY 4.0).
-/

public section

open MvPolynomial Set
open scoped Matrix BigOperators

namespace Optimization.SumOfSquares

section Helpers

private lemma eq_zero_of_degree_eq_zero_fv {σ : Type*} {α : σ →₀ ℕ} (hdeg : α.degree = 0) :
    α = 0 := by
  ext s
  by_cases hs : α s = 0
  · exact hs
  · have hle : α s ≤ α.degree :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hs)
    omega

private lemma exists_peel_exponent_fv {σ : Type*} {m : ℕ} {α : σ →₀ ℕ} (hdeg : α.degree = m + 1) :
    ∃ (s : σ) (β : σ →₀ ℕ), Finsupp.single s 1 + β = α ∧ β.degree = m := by
  classical
  have hne : α ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hdeg; exact Nat.zero_ne_add_one m hdeg
  obtain ⟨s, hs⟩ : ∃ s : σ, α s ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
  have hadd : Finsupp.single s 1 + (α - Finsupp.single s 1) = α := by
    ext t; by_cases hts : t = s
    · subst hts; simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    · simp [Finsupp.single_eq_of_ne hts]
  have h := congrArg Finsupp.degree hadd; rw [map_add, Finsupp.degree_single, hdeg] at h
  exact ⟨s, α - Finsupp.single s 1, hadd, by omega⟩

private lemma exists_add_of_degree_le_two_mul_fv {σ : Type*} {d : ℕ} :
    ∀ m : ℕ, ∀ α : σ →₀ ℕ, α.degree = m → m ≤ 2 * d →
      ∃ β γ : σ →₀ ℕ, α = β + γ ∧ β.degree ≤ d ∧ γ.degree ≤ d := by
  intro m; induction m with
  | zero =>
    intro α hdeg _
    exact ⟨0, 0, by simp [eq_zero_of_degree_eq_zero_fv hdeg], by simp, by simp⟩
  | succ m ih =>
    intro α hdeg hle
    obtain ⟨s, α', hadd, hdeg'⟩ := exists_peel_exponent_fv hdeg
    obtain ⟨β, γ, hEq, hβ, hγ⟩ := ih α' hdeg' (by omega)
    have hsum : β.degree + γ.degree = m := by rw [← map_add, ← hEq, hdeg']
    by_cases hβlt : β.degree < d
    · exact ⟨β + Finsupp.single s 1, γ, by rw [← hadd, hEq]; abel,
        by rw [map_add, Finsupp.degree_single]; omega, hγ⟩
    · exact ⟨β, γ + Finsupp.single s 1, by rw [← hadd, hEq]; abel,
        hβ, by rw [map_add, Finsupp.degree_single]; omega⟩

private lemma totalDegree_X_le_fv {σ : Type*} (s : σ) :
    (X s : MvPolynomial σ ℝ).totalDegree ≤ 1 := by
  rw [MvPolynomial.totalDegree_X]

private lemma totalDegree_finset_sum_le_fv {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) {n : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ n) :
    (∑ i ∈ s, f i).totalDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans <|
      max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma totalDegree_finset_prod_le_fv {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) (hdeg : ∀ i ∈ s, (f i).totalDegree ≤ 1) :
    (∏ i ∈ s, f i).totalDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    exact ((MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (hdeg a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hdeg i (Finset.mem_insert_of_mem hi)))).trans_eq (Nat.add_comm 1 s.card)

private noncomputable def polyOfCoeffsLin {σ : Type*} [Fintype σ] (d : ℕ) :
    (BoundedDegreeIndex σ d → ℝ) →ₗ[ℝ] MvPolynomial σ ℝ where
  toFun c := ∑ α : BoundedDegreeIndex σ d, C (c α) * monomial α.val 1
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [smul_eq_C_mul, map_mul, mul_assoc]

private lemma polyOfCoeffsLin_totalDegree_le {σ : Type*} [Fintype σ] (d : ℕ)
    (c : BoundedDegreeIndex σ d → ℝ) : (polyOfCoeffsLin d c).totalDegree ≤ d := by
  refine totalDegree_finset_sum_le_fv Finset.univ _ fun α _ ↦ ?_
  exact (MvPolynomial.totalDegree_mul _ _).trans <| by
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_monomial_le α.val 1).trans α.property

private lemma mem_range_polyOfCoeffsLin_iff {σ : Type*} [Fintype σ] (d : ℕ)
    {p : MvPolynomial σ ℝ} :
    p ∈ LinearMap.range (polyOfCoeffsLin d) ↔ p.totalDegree ≤ d := by
  classical
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨c, rfl⟩
    exact polyOfCoeffsLin_totalDegree_le d c
  · refine ⟨fun α ↦ p.coeff α.val, ?_⟩
    let sEmb : BoundedDegreeIndex σ d ↪ σ →₀ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    have hsub : p.support ⊆ (Finset.univ : Finset (BoundedDegreeIndex σ d)).map sEmb := fun s hs ↦
      Finset.mem_map.mpr ⟨⟨s, (MvPolynomial.le_totalDegree hs).trans hp⟩, Finset.mem_univ _, rfl⟩
    calc polyOfCoeffsLin d (fun α ↦ p.coeff α.val)
        = ∑ s ∈ (Finset.univ : Finset (BoundedDegreeIndex σ d)).map sEmb,
            monomial s (p.coeff s) := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun α _ ↦ by simp [C_mul_monomial, sEmb]
      _ = ∑ s ∈ p.support, monomial s (p.coeff s) :=
          (Finset.sum_subset hsub fun s _ hs ↦ by
            rw [notMem_support_iff.mp hs, monomial_zero]).symm
      _ = p := p.as_sum.symm

end Helpers

section MomentRelaxationDefs

variable {σ : Type*} [Fintype σ]

/-- Feasibility of a truncated multi-sequence `y : BoundedDegreeIndex σ (2 * k) → ℝ` for the
order-`k` moment relaxation with equality constraints `Φ` and inequality constraints `Ψ`. -/
def IsMomentOrderRel (Φ Ψ : Finset (MvPolynomial σ ℝ)) (k : ℕ)
    (y : BoundedDegreeIndex σ (2 * k) → ℝ) : Prop :=
  let L := truncatedRieszMap k y
  L 1 = 1 ∧ (momentMatrix k L).PosSemidef ∧
    (∀ p ∈ Φ, polyHalfDegree p ≤ k ∧ localizingMatrix (k - polyHalfDegree p) p L = 0) ∧
    (∀ q ∈ Ψ, polyHalfDegree q ≤ k ∧ (localizingMatrix (k - polyHalfDegree q) q L).PosSemidef)

/-- Characterization of `Optimization.SumOfSquares.IsMomentOrderRel`. -/
@[simp, grind =]
theorem isMomentOrderRel_iff {Φ Ψ : Finset (MvPolynomial σ ℝ)} {k : ℕ}
    {y : BoundedDegreeIndex σ (2 * k) → ℝ} :
    IsMomentOrderRel Φ Ψ k y ↔
      truncatedRieszMap k y 1 = 1 ∧ (momentMatrix k (truncatedRieszMap k y)).PosSemidef ∧
        (∀ p ∈ Φ, polyHalfDegree p ≤ k ∧
          localizingMatrix (k - polyHalfDegree p) p (truncatedRieszMap k y) = 0) ∧
        (∀ q ∈ Ψ, polyHalfDegree q ≤ k ∧
          (localizingMatrix (k - polyHalfDegree q) q (truncatedRieszMap k y)).PosSemidef) := Iff.rfl

/-- Definitional unfolding of `Optimization.SumOfSquares.IsMomentOrderRel`. -/
theorem isMomentOrderRel_def (Φ Ψ : Finset (MvPolynomial σ ℝ)) (k : ℕ)
    (y : BoundedDegreeIndex σ (2 * k) → ℝ) :
    IsMomentOrderRel Φ Ψ k y =
      (truncatedRieszMap k y 1 = 1 ∧ (momentMatrix k (truncatedRieszMap k y)).PosSemidef ∧
        (∀ p ∈ Φ, polyHalfDegree p ≤ k ∧
          localizingMatrix (k - polyHalfDegree p) p (truncatedRieszMap k y) = 0) ∧
        (∀ q ∈ Ψ, polyHalfDegree q ≤ k ∧
          (localizingMatrix (k - polyHalfDegree q) q (truncatedRieszMap k y)).PosSemidef)) :=
  propext isMomentOrderRel_iff

end MomentRelaxationDefs

section SOSRelaxationDefs

variable {σ : Type*}

/-- Membership in the degree-`(2 * k)` truncated ideal $\mathrm{Ideal}[\Phi]_{2k}$. -/
def IsOrderIdealMem (Φ : Finset (MvPolynomial σ ℝ)) (k : ℕ) (h : MvPolynomial σ ℝ) : Prop :=
  ∃ u : MvPolynomial σ ℝ → MvPolynomial σ ℝ,
    (∀ p ∈ Φ, u p = 0 ∨ (polyHalfDegree p ≤ k ∧ (u p).totalDegree ≤ 2 * (k - polyHalfDegree p))) ∧
      h = ∑ p ∈ Φ, u p * p

/-- Characterization of `Optimization.SumOfSquares.IsOrderIdealMem`. -/
@[simp, grind =]
theorem isOrderIdealMem_iff {Φ : Finset (MvPolynomial σ ℝ)} {k : ℕ} {h : MvPolynomial σ ℝ} :
    IsOrderIdealMem Φ k h ↔
      ∃ u : MvPolynomial σ ℝ → MvPolynomial σ ℝ,
        (∀ p ∈ Φ, u p = 0 ∨
          (polyHalfDegree p ≤ k ∧ (u p).totalDegree ≤ 2 * (k - polyHalfDegree p))) ∧
          h = ∑ p ∈ Φ, u p * p := Iff.rfl

/-- Definitional unfolding of `Optimization.SumOfSquares.IsOrderIdealMem`. -/
theorem isOrderIdealMem_def (Φ : Finset (MvPolynomial σ ℝ)) (k : ℕ) (h : MvPolynomial σ ℝ) :
    IsOrderIdealMem Φ k h =
      (∃ u : MvPolynomial σ ℝ → MvPolynomial σ ℝ,
        (∀ p ∈ Φ, u p = 0 ∨
          (polyHalfDegree p ≤ k ∧ (u p).totalDegree ≤ 2 * (k - polyHalfDegree p))) ∧
          h = ∑ p ∈ Φ, u p * p) :=
  propext isOrderIdealMem_iff

/-- Membership in the degree-`(2 * k)` truncated quadratic module $\mathrm{QM}[\Psi]_{2k}$. -/
def IsOrderQModMem (Ψ : Finset (MvPolynomial σ ℝ)) (k : ℕ) (h : MvPolynomial σ ℝ) : Prop :=
  ∃ (s₀ : MvPolynomial σ ℝ) (s : MvPolynomial σ ℝ → MvPolynomial σ ℝ),
    IsBoundedDegreeSOS k s₀ ∧
      (∀ q ∈ Ψ, s q = 0 ∨
        (polyHalfDegree q ≤ k ∧ IsBoundedDegreeSOS (k - polyHalfDegree q) (s q))) ∧
      h = s₀ + ∑ q ∈ Ψ, q * s q

/-- Characterization of `Optimization.SumOfSquares.IsOrderQModMem`. -/
@[simp, grind =]
theorem isOrderQModMem_iff {Ψ : Finset (MvPolynomial σ ℝ)} {k : ℕ} {h : MvPolynomial σ ℝ} :
    IsOrderQModMem Ψ k h ↔
      ∃ (s₀ : MvPolynomial σ ℝ) (s : MvPolynomial σ ℝ → MvPolynomial σ ℝ),
        IsBoundedDegreeSOS k s₀ ∧
          (∀ q ∈ Ψ, s q = 0 ∨
            (polyHalfDegree q ≤ k ∧ IsBoundedDegreeSOS (k - polyHalfDegree q) (s q))) ∧
          h = s₀ + ∑ q ∈ Ψ, q * s q := Iff.rfl

/-- Definitional unfolding of `Optimization.SumOfSquares.IsOrderQModMem`. -/
theorem isOrderQModMem_def (Ψ : Finset (MvPolynomial σ ℝ)) (k : ℕ) (h : MvPolynomial σ ℝ) :
    IsOrderQModMem Ψ k h =
      (∃ (s₀ : MvPolynomial σ ℝ) (s : MvPolynomial σ ℝ → MvPolynomial σ ℝ),
        IsBoundedDegreeSOS k s₀ ∧
          (∀ q ∈ Ψ, s q = 0 ∨
            (polyHalfDegree q ≤ k ∧ IsBoundedDegreeSOS (k - polyHalfDegree q) (s q))) ∧
          h = s₀ + ∑ q ∈ Ψ, q * s q) :=
  propext isOrderQModMem_iff

end SOSRelaxationDefs

section LocalizingZeroAndCascade

/-- Vanishing of the localizing matrix `localizingMatrix t p L` is equivalent to `L (p * q) = 0` for
every polynomial `q` of total degree at most `2 * t`. -/
theorem localizingMatrix_eq_zero_iff_forall_mul_eq_zero {σ : Type*} {t : ℕ}
    {p : MvPolynomial σ ℝ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} :
    localizingMatrix t p L = 0 ↔
      ∀ q : MvPolynomial σ ℝ, q.totalDegree ≤ 2 * t → L (p * q) = 0 := by
  refine ⟨fun hloc ↦ ?_, fun hq ↦ ?_⟩
  · rw [forall_mul_eq_zero_iff_monomial]
    intro γ
    obtain ⟨α, β, hsum, hα, hβ⟩ :=
      exists_add_of_degree_le_two_mul_fv γ.val.degree γ.val rfl γ.property
    have h0 := congrFun (congrFun hloc ⟨α, hα⟩) ⟨β, hβ⟩
    simpa only [localizingMatrix_apply, Matrix.zero_apply, ← hsum] using h0
  · ext α β
    simp only [localizingMatrix_apply, Matrix.zero_apply]
    refine hq (monomial (α.val + β.val) 1) ?_
    have hdeg : (α.val + β.val).degree ≤ 2 * t := by
      rw [map_add]; have := α.property; have := β.property; omega
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans hdeg

/-- **Weak duality for order-`k` Moment–SOS relaxations**: if `y` is feasible for
`IsMomentOrderRel Φ Ψ k y` and `f - C γ ∈ Ideal[Φ]_{2k} + QM[Ψ]_{2k}`, then
`γ ≤ truncatedRieszMap k y f`. -/
theorem weakDuality_orderRelaxation {σ : Type*} [Fintype σ]
    {Φ Ψ : Finset (MvPolynomial σ ℝ)} {k : ℕ} {y : BoundedDegreeIndex σ (2 * k) → ℝ}
    {f h g : MvPolynomial σ ℝ} {γ : ℝ} (hy : IsMomentOrderRel Φ Ψ k y)
    (hdec : f - C γ = h + g) (hh : IsOrderIdealMem Φ k h) (hg : IsOrderQModMem Ψ k g) :
    γ ≤ truncatedRieszMap k y f := by
  let L := truncatedRieszMap k y
  obtain ⟨h1, hM, hΦ, hΨ⟩ := hy
  obtain ⟨u, hu_deg, rfl⟩ := hh
  obtain ⟨s₀, s, hs₀, hs_deg, rfl⟩ := hg
  have hLh : L (∑ p ∈ Φ, u p * p) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rcases hu_deg p hp with hu0 | ⟨hpk, hudeg⟩
    · simp [hu0]
    · rw [mul_comm]
      exact (localizingMatrix_eq_zero_iff_forall_mul_eq_zero.mp (hΦ p hp).2) (u p) hudeg
  have hLg : 0 ≤ L (s₀ + ∑ q ∈ Ψ, q * s q) := by
    rw [map_add, map_sum]
    refine add_nonneg ((posSemidef_momentMatrix_iff.mp hM) s₀ hs₀) ?_
    refine Finset.sum_nonneg fun q hq ↦ ?_
    rcases hs_deg q hq with hs0 | ⟨hqk, hssos⟩
    · simp [hs0]
    · exact (posSemidef_localizingMatrix_iff.mp (hΨ q hq).2) (s q) hssos
  have hLsub : L (f - C γ) = L f - γ := by
    rw [map_sub, show (C γ : MvPolynomial σ ℝ) = γ • (1 : MvPolynomial σ ℝ) by
      rw [smul_eq_C_mul, mul_one], map_smul, h1, smul_eq_mul, mul_one]
  have hLeq : L (f - C γ) = L (∑ p ∈ Φ, u p * p) + L (s₀ + ∑ q ∈ Ψ, q * s q) := by
    rw [hdec, map_add]
  change γ ≤ L f
  linarith

/-- **PSD moment-kernel Cauchy–Schwarz lemma**: if `(momentMatrix k L).PosSemidef`,
`f.totalDegree ≤ k`, `g.totalDegree ≤ k`, and `L (f ^ 2) = 0`, then `L (f * g) = 0`. -/
theorem truncatedRieszMap_mul_eq_zero_of_psd_of_sq_eq_zero {σ : Type*} [Finite σ] {k : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hM : (momentMatrix k L).PosSemidef)
    {f g : MvPolynomial σ ℝ} (hf : f.totalDegree ≤ k) (hg : g.totalDegree ≤ k)
    (hf0 : L (f ^ 2) = 0) : L (f * g) = 0 := by
  by_contra hfg
  let t : ℝ := - (L (g ^ 2) + 1) / (2 * L (f * g))
  let q : MvPolynomial σ ℝ := t • f + g
  have hq_deg : q.totalDegree ≤ k :=
    (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_smul_le _ _).trans hf) hg)
  have hq_sos : IsBoundedDegreeSOS k (q ^ 2) := isBoundedDegreeSOS_sq hq_deg
  have hnonneg : 0 ≤ L (q ^ 2) := (posSemidef_momentMatrix_iff.mp hM) (q ^ 2) hq_sos
  have hexpand : q ^ 2 = (t ^ 2) • (f ^ 2) + (2 * t) • (f * g) + g ^ 2 := by
    simp only [q, smul_eq_C_mul, map_mul, map_pow, map_ofNat]; ring
  rw [hexpand, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hf0, mul_zero,
    zero_add] at hnonneg
  have hcalc : 2 * t * L (f * g) = -(L (g ^ 2) + 1) := by
    dsimp only [t]
    field_simp [hfg]
  linarith

/-- **PSD power cascade**: if `(momentMatrix k L).PosSemidef`, `1 ≤ m`, `L (h ^ (2 * m)) = 0`, and
`(2 ^ (Nat.clog 2 m + 1) - m) * h.totalDegree ≤ k`, then `L h = 0`. -/
theorem truncatedRieszMap_eq_zero_of_pow_sq_eq_zero {σ : Type*} [Finite σ] {k m : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hM : (momentMatrix k L).PosSemidef) (hm : 1 ≤ m)
    {h : MvPolynomial σ ℝ}
    (hk : (2 ^ (Nat.clog 2 m + 1) - m) * h.totalDegree ≤ k)
    (hpow : L (h ^ (2 * m)) = 0) : L h = 0 := by
  let e := Nat.clog 2 m
  have hm_le_pow : m ≤ 2 ^ e := Nat.le_pow_clog (by decide : 1 < 2) m
  have hpow_lt_two_mul : 2 ^ e < 2 * m := by
    by_cases hm1 : m = 1
    · subst hm1; simp [e]
    · have hm_gt : 1 < m := by omega
      have hlt : 2 ^ (e - 1) < m := Nat.pow_pred_clog_lt_self 2 hm_gt
      have he_pos : 1 ≤ e := Nat.clog_pos (by decide : 1 < 2) hm_gt
      calc 2 ^ e = 2 * 2 ^ (e - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel he_pos]
        _ < 2 * m := Nat.mul_lt_mul_of_pos_left hlt (by decide)
  have hm_le_rem : m ≤ 2 ^ (e + 1) - m := by
    rw [pow_succ']; omega
  have hpow_le_rem : 2 ^ e ≤ 2 ^ (e + 1) - m := by
    rw [pow_succ']; omega
  have hdeg_m : (h ^ m).totalDegree ≤ k :=
    (MvPolynomial.totalDegree_pow h m).trans ((Nat.mul_le_mul_right _ hm_le_rem).trans hk)
  have hdeg_rem : (h ^ (2 ^ (e + 1) - m)).totalDegree ≤ k :=
    (MvPolynomial.totalDegree_pow h _).trans hk
  have hsq_m : L ((h ^ m) ^ 2) = 0 := by
    rwa [← pow_mul, mul_comm m 2]
  have hmul : L (h ^ m * h ^ (2 ^ (e + 1) - m)) = 0 :=
    truncatedRieszMap_mul_eq_zero_of_psd_of_sq_eq_zero hM hdeg_m hdeg_rem hsq_m
  have hpow_e : L ((h ^ (2 ^ e)) ^ 2) = 0 := by
    have hexp : (h ^ (2 ^ e)) ^ 2 = h ^ m * h ^ (2 ^ (e + 1) - m) := by
      rw [← pow_mul, ← pow_add, pow_succ, Nat.add_sub_of_le (by omega)]
    rwa [hexp]
  have hdown : ∀ j : ℕ, j ≤ e → L ((h ^ (2 ^ j)) ^ 2) = 0 → L h = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ hj0
      have hk1 : h.totalDegree ≤ k := by
        simpa only [one_mul] using
          (Nat.mul_le_mul_right h.totalDegree (le_trans hm hm_le_rem)).trans hk
      rw [pow_zero, pow_one] at hj0
      simpa only [mul_one] using
        truncatedRieszMap_mul_eq_zero_of_psd_of_sq_eq_zero hM hk1 (g := 1) (by simp) hj0
    | succ j ih =>
      intro hj_le hj0
      apply ih (Nat.le_of_succ_le hj_le)
      have hle_e : 2 ^ (j + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hj_le
      have hdeg_j1 : (h ^ (2 ^ (j + 1))).totalDegree ≤ k :=
        (MvPolynomial.totalDegree_pow h _).trans
          ((Nat.mul_le_mul_right _ (hle_e.trans hpow_le_rem)).trans hk)
      have hsq_j : L (h ^ (2 ^ (j + 1)) * 1) = 0 :=
        truncatedRieszMap_mul_eq_zero_of_psd_of_sq_eq_zero hM hdeg_j1 (g := 1) (by simp) hj0
      rw [mul_one, pow_succ, pow_mul] at hsq_j
      exact hsq_j
  exact hdown e le_rfl hpow_e

end LocalizingZeroAndCascade

section LagrangeAndRank

/-- Explicit multivariate Lagrange interpolants on any finite injective family of points
`z : Fin r → σ → ℝ`, with degree bounded by `r - 1`. -/
theorem exists_lagrangeInterpolants_of_finite {σ : Type*} {r : ℕ} (z : Fin r → (σ → ℝ))
    (hz : Function.Injective z) :
    ∃ interp : Fin r → MvPolynomial σ ℝ,
      (∀ i, (interp i).totalDegree ≤ r - 1) ∧
      (∀ i j, eval (z j) (interp i) = if j = i then 1 else 0) := by
  classical
  have hsep : ∀ i j : Fin r, i ≠ j → ∃ s : σ, z i s ≠ z j s := fun i j hij ↦ by
    by_contra hall
    push Not at hall
    exact hij (hz (funext hall))
  choose pick hpick using hsep
  let factor : Fin r → Fin r → MvPolynomial σ ℝ := fun i j ↦
    if hij : i = j then 1 else C ((z i (pick i j hij) - z j (pick i j hij))⁻¹) *
      (X (pick i j hij) - C (z j (pick i j hij)))
  let interp : Fin r → MvPolynomial σ ℝ := fun i ↦ ∏ j ∈ Finset.univ.erase i, factor i j
  refine ⟨interp, fun i ↦ ?_, fun i j ↦ ?_⟩
  · have hdeg1 : ∀ j ∈ Finset.univ.erase i, (factor i j).totalDegree ≤ 1 := fun j hj ↦ by
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp only [factor, hij, ↓reduceDIte]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (totalDegree_X_le_fv _) (by simp))
    exact (totalDegree_finset_prod_le_fv _ _ hdeg1).trans (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin])
  · by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      rw [show eval (z j) (interp j) =
        ∏ k ∈ Finset.univ.erase j, eval (z j) (factor j k) by simp [interp, map_prod]]
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
      simp only [factor, hjk, ↓reduceDIte, map_mul, map_sub, eval_C, eval_X]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr (hpick j k hjk))
    · simp only [hji, ↓reduceIte]
      rw [show eval (z j) (interp i) =
        ∏ k ∈ Finset.univ.erase i, eval (z j) (factor i k) by simp [interp, map_prod]]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) ?_
      have hij : i ≠ j := Ne.symm hji
      simp [factor, hij]

/-- Exact matrix rank of a truncated moment matrix equal to a nonnegative combination of point
evaluations that admit degree-`d` Lagrange interpolants: the rank equals the number of strictly
positive weights. -/
theorem rank_momentMatrix_eq_card_pos_weights {σ : Type*} [Finite σ] {d r : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {z : Fin r → (σ → ℝ)} {w : Fin r → ℝ}
    (hw : ∀ i, 0 ≤ w i)
    (hrep : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * d → L p = ∑ i, w i * eval (z i) p)
    {interp : Fin r → MvPolynomial σ ℝ} (hdeg : ∀ i, (interp i).totalDegree ≤ d)
    (heval : ∀ i j, eval (z j) (interp i) = if j = i then 1 else 0) :
    (momentMatrix d L).rank = (Finset.univ.filter fun i : Fin r ↦ 0 < w i).card := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  let I : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ 0 < w i
  let B : Matrix I (BoundedDegreeIndex σ d) ℝ :=
    Matrix.of fun i α ↦ Real.sqrt (w i.val) * monomialVec d (z i.val) α
  have hM_eq : momentMatrix d L = Bᵀ * B := by
    ext α β
    rw [momentMatrix_apply]
    have hdeg_ab : (monomial (α.val + β.val) (1 : ℝ)).totalDegree ≤ 2 * d :=
      (MvPolynomial.totalDegree_monomial_le _ _).trans
        (show (α.val + β.val).degree ≤ 2 * d by
          rw [map_add]; have := α.property; have := β.property; omega)
    rw [hrep (monomial (α.val + β.val) 1) hdeg_ab]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hsum_I : (∑ i : Fin r, w i * eval (z i) (monomial (α.val + β.val) 1)) =
        ∑ i ∈ I, w i * eval (z i) (monomial (α.val + β.val) 1) := by
      refine (Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun i _ hi ↦ ?_).symm
      have hi0 : w i = 0 := le_antisymm (by
        by_contra hpos
        push Not at hpos
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩))
        (hw i)
      simp [hi0]
    rw [hsum_I, ← Finset.sum_coe_sort I fun i ↦ w i * eval (z i) (monomial (α.val + β.val) 1)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : eval (z i.val) (monomial (α.val + β.val) 1) =
        monomialVec d (z i.val) α * monomialVec d (z i.val) β := by
      rw [← eval_monomial_eq_monomialVec (z i.val) α, ← eval_monomial_eq_monomialVec (z i.val) β,
        ← map_mul, monomial_mul_monomial, one_mul]
    rw [hmul]
    simp only [B, Matrix.of_apply]
    calc w i.val * (monomialVec d (z i.val) α * monomialVec d (z i.val) β)
        = (Real.sqrt (w i.val) * Real.sqrt (w i.val)) *
            (monomialVec d (z i.val) α * monomialVec d (z i.val) β) := by
          rw [Real.mul_self_sqrt (hw i.val)]
      _ = Real.sqrt (w i.val) * monomialVec d (z i.val) α *
            (Real.sqrt (w i.val) * monomialVec d (z i.val) β) := by ring
  let Cmat : Matrix (BoundedDegreeIndex σ d) I ℝ :=
    Matrix.of fun α j ↦ (interp j.val).coeff α.val / Real.sqrt (w j.val)
  have hBC : B * Cmat = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hi_pos : 0 < w i.val := (Finset.mem_filter.mp i.property).2
    have hcoeff_sum : ∑ α : BoundedDegreeIndex σ d,
        monomialVec d (z i.val) α * (interp j.val).coeff α.val =
          eval (z i.val) (interp j.val) := by
      have hpeq : interp j.val = ∑ α : BoundedDegreeIndex σ d,
          C ((interp j.val).coeff α.val) * monomial α.val 1 := by
        let sEmb : BoundedDegreeIndex σ d ↪ σ →₀ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
        have hsub : (interp j.val).support ⊆
            (Finset.univ : Finset (BoundedDegreeIndex σ d)).map sEmb := fun s hs ↦
          Finset.mem_map.mpr
            ⟨⟨s, (MvPolynomial.le_totalDegree hs).trans (hdeg j.val)⟩, Finset.mem_univ _, rfl⟩
        calc interp j.val = ∑ s ∈ (interp j.val).support, monomial s ((interp j.val).coeff s) :=
              (interp j.val).as_sum
          _ = ∑ s ∈ (Finset.univ : Finset (BoundedDegreeIndex σ d)).map sEmb,
                monomial s ((interp j.val).coeff s) :=
              Finset.sum_subset hsub fun s _ hs ↦ by
                rw [notMem_support_iff.mp hs, monomial_zero]
          _ = ∑ α : BoundedDegreeIndex σ d,
                C ((interp j.val).coeff α.val) * monomial α.val 1 := by
              rw [Finset.sum_map]
              exact Finset.sum_congr rfl fun α _ ↦ by simp [sEmb, C_mul_monomial]
      conv_rhs => rw [hpeq, map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [map_mul, eval_C, eval_monomial_eq_monomialVec, mul_comm]
    calc ∑ α : BoundedDegreeIndex σ d, B i α * Cmat α j
        = ∑ α : BoundedDegreeIndex σ d,
            (Real.sqrt (w i.val) / Real.sqrt (w j.val)) *
              (monomialVec d (z i.val) α * (interp j.val).coeff α.val) := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          simp only [B, Cmat, Matrix.of_apply]; ring
      _ = (Real.sqrt (w i.val) / Real.sqrt (w j.val)) *
            ∑ α : BoundedDegreeIndex σ d,
              monomialVec d (z i.val) α * (interp j.val).coeff α.val :=
          (Finset.mul_sum _ _ _).symm
      _ = (Real.sqrt (w i.val) / Real.sqrt (w j.val)) * eval (z i.val) (interp j.val) := by
          rw [hcoeff_sum]
      _ = if i = j then 1 else 0 := by
          rw [heval j.val i.val]
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte, div_self (Real.sqrt_pos.mpr hi_pos).ne', mul_one]
          · have hij' : i.val ≠ j.val := fun h ↦ hij (Subtype.ext h)
            simp only [hij, hij', ↓reduceIte, mul_zero]
  have hr_eq : (momentMatrix d L).rank = B.rank := by
    rw [hM_eq, Matrix.rank_transpose_mul_self]
  have hle : B.rank ≤ I.card := by simpa only [Fintype.card_coe] using B.rank_le_card_height
  have hge : I.card ≤ B.rank := by
    have h1 : (1 : Matrix I I ℝ).rank = I.card := by simp
    rw [← hBC] at h1
    exact h1.symm.le.trans (Matrix.rank_mul_le_left B Cmat)
  exact hr_eq.trans (le_antisymm hle hge)

end LagrangeAndRank

section FiniteVarietyConvergence

private lemma exists_order_vanishing_single_fv {σ : Type*} [Fintype σ]
    (Φ Ψ : Finset (MvPolynomial σ ℝ))
    (hZ_ne : ({x : σ → ℝ | ∀ p ∈ Φ, eval x p = 0}).Nonempty)
    {h : MvPolynomial σ ℝ}
    (hh_Z : ∀ x : σ → ℝ, (∀ p ∈ Φ, eval x p = 0) → eval x h = 0) :
    ∃ k₀ : ℕ, ∀ {k : ℕ} {y : BoundedDegreeIndex σ (2 * k) → ℝ},
      k₀ ≤ k → IsMomentOrderRel Φ Ψ k y → truncatedRieszMap k y h = 0 := by
  classical
  let IΦ : Ideal (MvPolynomial σ ℝ) := Ideal.span (Φ : Set (MvPolynomial σ ℝ))
  have hh_van : h ∈ MvPolynomial.vanishingIdeal ℝ (MvPolynomial.zeroLocus ℝ IΦ) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff, MvPolynomial.zeroLocus_span]
    intro x hx
    rw [aeval_eq_eval]
    exact hh_Z x fun p hp ↦ by simpa only [aeval_eq_eval] using hx p hp
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_realRadical, Ideal.mem_realRadical_iff] at hh_van
  obtain ⟨m, s, hs, hmem⟩ := hh_van
  obtain ⟨_, nq, q, -, rfl⟩ := isSumSq_iff_exists_isBoundedDegreeSOS.mp hs
  obtain ⟨u, -, hu_smul⟩ := Submodule.mem_span_finset.mp hmem
  have hu_eq : ∑ p ∈ Φ, u p * p = h ^ (2 * m) + ∑ j : Fin nq, q j ^ 2 := by
    simpa only [smul_eq_mul] using hu_smul
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    obtain ⟨z₀, hz₀⟩ := hZ_ne
    have hz₀_ev : eval z₀ (h ^ (2 * m) + ∑ j : Fin nq, q j ^ 2) = 0 := by
      rw [← hu_eq, map_sum]
      exact Finset.sum_eq_zero fun p hp ↦ by rw [map_mul, hz₀ p hp, mul_zero]
    rw [hm_eq, mul_zero, pow_zero, map_add, map_one, map_sum] at hz₀_ev
    have hs_nn : 0 ≤ ∑ j : Fin nq, eval z₀ (q j ^ 2) :=
      Finset.sum_nonneg fun j _ ↦ by rw [map_pow]; exact sq_nonneg _
    linarith
  let k₀ : ℕ := max ((2 ^ (Nat.clog 2 m + 1) - m) * h.totalDegree)
    (max (Finset.univ.sup fun j ↦ (q j).totalDegree)
      (Φ.sup fun p ↦ polyHalfDegree p + polyHalfDegree (u p)))
  refine ⟨k₀, fun {k y} hk₀ hy ↦ ?_⟩
  let L := truncatedRieszMap k y
  obtain ⟨_, hM, hΦ, _⟩ := isMomentOrderRel_iff.mp hy
  have hk_cas : (2 ^ (Nat.clog 2 m + 1) - m) * h.totalDegree ≤ k :=
    (le_max_left _ _).trans hk₀
  have hk_q : ∀ j : Fin nq, (q j).totalDegree ≤ k := fun j ↦
    (Finset.le_sup (Finset.mem_univ j)).trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans hk₀))
  have hk_u : ∀ p ∈ Φ, polyHalfDegree p + polyHalfDegree (u p) ≤ k := fun p hp ↦
    (Finset.le_sup hp).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hk₀))
  have hL_ideal : L (h ^ (2 * m) + ∑ j : Fin nq, q j ^ 2) = 0 := by
    rw [← hu_eq, map_sum]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [mul_comm]
    refine (localizingMatrix_eq_zero_iff_forall_mul_eq_zero.mp (hΦ p hp).2) (u p) ?_
    have hpu := hk_u p hp
    have hdeg_u := totalDegree_le_two_mul_polyHalfDegree (u p)
    omega
  have hL_pow_nn : 0 ≤ L (h ^ (2 * m)) := by
    have hdeg_hm : (h ^ m).totalDegree ≤ k := by
      have hm_le_pow : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by decide : 1 < 2) m
      have hpow_lt : 2 ^ Nat.clog 2 m < 2 * m := by
        by_cases hm1 : m = 1
        · rw [hm1]; simp
        · have hlt : 2 ^ (Nat.clog 2 m - 1) < m := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < m)
          have he_pos : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < m)
          calc 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel he_pos]
            _ < 2 * m := Nat.mul_lt_mul_of_pos_left hlt (by decide)
      have hrem : m ≤ 2 ^ (Nat.clog 2 m + 1) - m := by rw [pow_succ']; omega
      exact (MvPolynomial.totalDegree_pow h m).trans
        ((Nat.mul_le_mul_right _ hrem).trans hk_cas)
    rw [show h ^ (2 * m) = (h ^ m) ^ 2 by rw [← pow_mul, mul_comm m 2]]
    exact (posSemidef_momentMatrix_iff.mp hM) ((h ^ m) ^ 2) (isBoundedDegreeSOS_sq hdeg_hm)
  have hL_s_nn : 0 ≤ L (∑ j : Fin nq, q j ^ 2) := by
    rw [map_sum]
    exact Finset.sum_nonneg fun j _ ↦
      (posSemidef_momentMatrix_iff.mp hM) (q j ^ 2) (isBoundedDegreeSOS_sq (hk_q j))
  rw [map_add] at hL_ideal
  exact truncatedRieszMap_eq_zero_of_pow_sq_eq_zero hM hm_pos hk_cas (by linarith)

private lemma exists_order_vanishing_on_subspace_fv {σ : Type*} [Fintype σ]
    (Φ Ψ : Finset (MvPolynomial σ ℝ))
    (hZ_ne : ({x : σ → ℝ | ∀ p ∈ Φ, eval x p = 0}).Nonempty)
    (degBound : ℕ) :
    ∃ K₀ : ℕ, ∀ {k : ℕ} {y : BoundedDegreeIndex σ (2 * k) → ℝ},
      K₀ ≤ k → IsMomentOrderRel Φ Ψ k y →
      ∀ h : MvPolynomial σ ℝ, h.totalDegree ≤ degBound →
        (∀ x : σ → ℝ, (∀ p ∈ Φ, eval x p = 0) → eval x h = 0) →
        truncatedRieszMap k y h = 0 := by
  classical
  let Z : Set (σ → ℝ) := {x : σ → ℝ | ∀ p ∈ Φ, eval x p = 0}
  let V : Submodule ℝ (MvPolynomial σ ℝ) := LinearMap.range (polyOfCoeffsLin degBound)
  let W : Submodule ℝ V :=
    (MvPolynomial.vanishingIdeal ℝ Z).restrictScalars ℝ |>.comap V.subtype
  let dW := Module.finrank ℝ W
  let b : Module.Basis (Fin dW) ℝ W := Module.finBasis ℝ W
  have hb_ex : ∀ idx : Fin dW, ∃ k₀ : ℕ, ∀ {k : ℕ} {y : BoundedDegreeIndex σ (2 * k) → ℝ},
      k₀ ≤ k → IsMomentOrderRel Φ Ψ k y → truncatedRieszMap k y (b idx).val.val = 0 := by
    intro idx
    refine exists_order_vanishing_single_fv Φ Ψ hZ_ne fun x hx ↦ ?_
    have hmem : (b idx).val.val ∈ MvPolynomial.vanishingIdeal ℝ Z := (b idx).property
    simpa only [aeval_eq_eval] using (MvPolynomial.mem_vanishingIdeal_iff.mp hmem) x hx
  choose kb hkb_van using hb_ex
  refine ⟨Finset.univ.sup kb, fun {k y} hk hy h hh_deg hh_Z ↦ ?_⟩
  have hhV : h ∈ V := (mem_range_polyOfCoeffsLin_iff degBound).mpr hh_deg
  have hhW : (⟨h, hhV⟩ : V) ∈ W := by
    change h ∈ MvPolynomial.vanishingIdeal ℝ Z
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    simpa only [aeval_eq_eval] using hh_Z x hx
  have hrepr : (⟨⟨h, hhV⟩, hhW⟩ : W) = ∑ idx : Fin dW, b.repr ⟨⟨h, hhV⟩, hhW⟩ idx • b idx :=
    (b.sum_repr ⟨⟨h, hhV⟩, hhW⟩).symm
  have hpoly : h = ∑ idx : Fin dW, b.repr ⟨⟨h, hhV⟩, hhW⟩ idx • (b idx).val.val := by
    have h1 := congrArg (V.subtype.comp W.subtype) hrepr
    simpa only [map_sum, map_smul, LinearMap.comp_apply, Submodule.coe_subtype] using h1
  rw [hpoly, map_sum]
  exact Finset.sum_eq_zero fun idx _ ↦ by
    have hle : kb idx ≤ k := (Finset.le_sup (Finset.mem_univ idx)).trans hk
    rw [map_smul, hkb_van idx hle hy, smul_zero]

/-- **Finite-Variety Moment–SOS Convergence and Flat Truncation Theorem**:
Let `Φ Ψ : Finset (MvPolynomial σ ℝ)` on finitely many variables `[Fintype σ]` such that the real
variety $Z(\Phi) = \{x \in \mathbb{R}^\sigma \mid \forall p \in \Phi, p(x) = 0\}$ is finite, and let
`f : MvPolynomial σ ℝ` with `d₀ := max (Φ.sup polyHalfDegree) (Ψ.sup polyHalfDegree)` and
`d₁ := max (polyHalfDegree f) d₀`. Then there exist `T₀ ≥ max d₁ 1` and `K ≥ T₀` such that for all
relaxation orders `k ≥ K`:
1. (**Infeasibility detection**) If $Z(\Phi) \cap S(\Psi) = \emptyset$, then
   `IsMomentOrderRel Φ Ψ k` is empty (the `k`-th order moment relaxation is infeasible).
2. (**Feasible exactness, flat truncation, and unique minimizer extraction**) If
   $Z(\Phi) \cap S(\Psi) \ne \emptyset$, then every `y` with `IsMomentOrderRel Φ Ψ k y` (letting
   `L := truncatedRieszMap k y`) satisfies:
   - `L` agrees on all polynomials of total degree `≤ 2 * T₀` with a finite convex combination of
     point evaluations in $Z(\Phi) \cap S(\Psi)$,
   - `sInf ((eval · f) '' {x | (∀ p ∈ Φ, eval x p = 0) ∧ (∀ q ∈ Ψ, 0 ≤ eval x q)}) ≤ L f`,
   - `IsFlatMomentMatrix T₀ (max d₀ 1) L` (with `d₁ ≤ T₀ ≤ k`, so when `1 ≤ d₀` we have
     `(momentMatrix T₀ L).rank = (momentMatrix (T₀ - d₀) L).rank`),
   - if `zStar` is the unique minimizer of `f` on $Z(\Phi) \cap S(\Psi)$ and `L f ≤ eval zStar f`,
     then `L p = eval zStar p` for every `p` with `p.totalDegree ≤ 2 * T₀` (in particular
     `L (X j) = zStar j` for all `j : σ`) and `(momentMatrix T₀ L).rank = 1`. -/
theorem exists_finiteVariety_moment_convergence {σ : Type*} [Fintype σ]
    (Φ Ψ : Finset (MvPolynomial σ ℝ))
    (hZ_fin : ({x : σ → ℝ | ∀ p ∈ Φ, eval x p = 0}).Finite)
    (f : MvPolynomial σ ℝ) :
    let d₀ := max (Φ.sup polyHalfDegree) (Ψ.sup polyHalfDegree)
    let d₁ := max (polyHalfDegree f) d₀
    ∃ T₀ ≥ max d₁ 1, ∃ K ≥ T₀, ∀ k ≥ K,
      (({x : σ → ℝ | (∀ p ∈ Φ, eval x p = 0) ∧ (∀ q ∈ Ψ, 0 ≤ eval x q)} = ∅) →
        ∀ y, ¬ IsMomentOrderRel Φ Ψ k y) ∧
      (∀ y, IsMomentOrderRel Φ Ψ k y →
        let L := truncatedRieszMap k y
        let feas := {x : σ → ℝ | (∀ p ∈ Φ, eval x p = 0) ∧ (∀ q ∈ Ψ, 0 ≤ eval x q)}
        (∃ (m : ℕ) (pts : Fin m → (σ → ℝ)) (w : Fin m → ℝ),
          (∀ i, pts i ∈ feas) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
          (∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * T₀ → L p = ∑ i, w i * eval (pts i) p)) ∧
        (feas.Nonempty → sInf ((fun x ↦ eval x f) '' feas) ≤ L f) ∧
        IsFlatMomentMatrix T₀ (max d₀ 1) L ∧
        (∀ zStar ∈ feas, (∀ z ∈ feas, z ≠ zStar → eval zStar f < eval z f) →
          L f ≤ eval zStar f →
          (∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * T₀ → L p = eval zStar p) ∧
            (∀ j : σ, L (X j) = zStar j) ∧ (momentMatrix T₀ L).rank = 1)) := by
  classical
  intro d₀ d₁
  let Z : Set (σ → ℝ) := {x : σ → ℝ | ∀ p ∈ Φ, eval x p = 0}
  by_cases hZ_ne : Z.Nonempty
  · let r := hZ_fin.toFinset.card
    let eFin : Fin r ≃ hZ_fin.toFinset := hZ_fin.toFinset.equivFin.symm
    let z : Fin r → (σ → ℝ) := fun i ↦ (eFin i).val
    have hz_inj : Function.Injective z := fun i j hij ↦
      eFin.injective (Subtype.ext hij)
    have hz_mem : ∀ i, z i ∈ Z := fun i ↦ (hZ_fin.mem_toFinset).mp (eFin i).property
    have hmem_z : ∀ x ∈ Z, ∃ i, z i = x := fun x hx ↦
      let y : hZ_fin.toFinset := ⟨x, hZ_fin.mem_toFinset.mpr hx⟩
      ⟨eFin.symm y, by simp [z, y]⟩
    obtain ⟨interp, hinterp_deg, hinterp_eval⟩ := exists_lagrangeInterpolants_of_finite z hz_inj
    let D : ℕ := r - 1
    let T₀ : ℕ := max d₁ (max d₀ 1 + D)
    have hT₀_ge' : max d₁ 1 ≤ T₀ := by omega
    obtain ⟨K₀, hK₀⟩ := exists_order_vanishing_on_subspace_fv Φ Ψ hZ_ne (2 * T₀)
    let K : ℕ := max T₀ K₀
    refine ⟨T₀, hT₀_ge', K, le_max_left _ _, fun k hk ↦ ?_⟩
    have hT₀_le : T₀ ≤ k := (le_max_left _ _).trans hk
    have hK₀_le : K₀ ≤ k := (le_max_right _ _).trans hk
    let feas := {x : σ → ℝ | (∀ p ∈ Φ, eval x p = 0) ∧ (∀ q ∈ Ψ, 0 ≤ eval x q)}
    have hmain : ∀ y, IsMomentOrderRel Φ Ψ k y →
        let L := truncatedRieszMap k y
        (∃ (m : ℕ) (pts : Fin m → (σ → ℝ)) (w : Fin m → ℝ),
          (∀ i, pts i ∈ feas) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
          (∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * T₀ → L p = ∑ i, w i * eval (pts i) p)) ∧
        (feas.Nonempty → sInf ((fun x ↦ eval x f) '' feas) ≤ L f) ∧
        IsFlatMomentMatrix T₀ (max d₀ 1) L ∧
        (∀ zStar ∈ feas, (∀ z ∈ feas, z ≠ zStar → eval zStar f < eval z f) →
          L f ≤ eval zStar f →
          (∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * T₀ → L p = eval zStar p) ∧
            (∀ j : σ, L (X j) = zStar j) ∧ (momentMatrix T₀ L).rank = 1) := by
      intro y hy
      let L := truncatedRieszMap k y
      obtain ⟨hy1, hyM, _, hyΨ⟩ := isMomentOrderRel_iff.mp hy
      have hvan_W : ∀ h : MvPolynomial σ ℝ, h.totalDegree ≤ 2 * T₀ →
          (∀ x ∈ Z, eval x h = 0) → L h = 0 :=
        fun h hh_deg hh_Z ↦ hK₀ hK₀_le hy h hh_deg hh_Z
      let w : Fin r → ℝ := fun i ↦ L (interp i ^ 2)
      have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ by
        have hdeg_i : (interp i).totalDegree ≤ k :=
          (hinterp_deg i).trans (by omega)
        exact (posSemidef_momentMatrix_iff.mp hyM) (interp i ^ 2) (isBoundedDegreeSOS_sq hdeg_i)
      have hsum_w : ∑ i : Fin r, w i = 1 := by
        have hvan1 : L (1 - ∑ i : Fin r, interp i ^ 2) = 0 := by
          refine hvan_W _ ?_ fun x hx ↦ ?_
          · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
            exact totalDegree_finset_sum_le_fv _ _ fun i _ ↦
              (MvPolynomial.totalDegree_pow _ 2).trans (by have := hinterp_deg i; omega)
          · obtain ⟨i₀, rfl⟩ := hmem_z x hx
            simp [hinterp_eval]
        rw [map_sub, map_sum, hy1] at hvan1
        linarith
      have hrep_T₀ : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * T₀ →
          L p = ∑ i : Fin r, w i * eval (z i) p := by
        intro p hp
        have hvanp : L (p - ∑ i : Fin r, C (eval (z i) p) * interp i ^ 2) = 0 := by
          refine hvan_W _ ?_ fun x hx ↦ ?_
          · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le hp ?_)
            refine totalDegree_finset_sum_le_fv _ _ fun i _ ↦ ?_
            exact (MvPolynomial.totalDegree_mul _ _).trans (by
              rw [MvPolynomial.totalDegree_C, zero_add]
              exact (MvPolynomial.totalDegree_pow _ 2).trans (by
                have := hinterp_deg i; omega))
          · obtain ⟨i₀, rfl⟩ := hmem_z x hx
            simp [hinterp_eval]
        rw [map_sub, map_sum] at hvanp
        have hsum_rhs : ∑ i : Fin r, L (C (eval (z i) p) * interp i ^ 2) =
            ∑ i : Fin r, w i * eval (z i) p := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [show C (eval (z i) p) * interp i ^ 2 = eval (z i) p • interp i ^ 2 by
            simp [smul_eq_C_mul], map_smul, smul_eq_mul, mul_comm]
        linarith
      have hpos_feas : ∀ i : Fin r, 0 < w i → z i ∈ feas := by
        intro i hi_pos
        refine ⟨hz_mem i, fun q hq ↦ ?_⟩
        have hdeg_q : q.totalDegree ≤ 2 * d₀ :=
          (totalDegree_le_two_mul_polyHalfDegree q).trans
            (Nat.mul_le_mul_left 2 ((Finset.le_sup hq).trans (le_max_right _ _)))
        have hdeg_prod : (q * interp i ^ 2).totalDegree ≤ 2 * T₀ :=
          (MvPolynomial.totalDegree_mul _ _).trans (by
            have := (MvPolynomial.totalDegree_pow (interp i) 2).trans
              (Nat.mul_le_mul_left 2 (hinterp_deg i))
            omega)
        have hL_q_nn : 0 ≤ L (q * interp i ^ 2) := by
          have hq_mem := hyΨ q hq
          have hdeg_i : (interp i).totalDegree ≤ k - polyHalfDegree q := by
            have := hinterp_deg i
            have : polyHalfDegree q ≤ d₀ := (Finset.le_sup hq).trans (le_max_right _ _)
            omega
          exact (posSemidef_localizingMatrix_iff.mp hq_mem.2) (interp i ^ 2)
            (isBoundedDegreeSOS_sq hdeg_i)
        rw [hrep_T₀ (q * interp i ^ 2) hdeg_prod, Finset.sum_eq_single i] at hL_q_nn
        · simp only [map_mul, map_pow, hinterp_eval i i, ↓reduceIte, one_pow, mul_one] at hL_q_nn
          exact nonneg_of_mul_nonneg_right hL_q_nn hi_pos
        · intro j _ hji
          simp [hinterp_eval i j, hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      let posIdx : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ 0 < w i
      let m := posIdx.card
      let ePos : Fin m ≃ posIdx := posIdx.equivFin.symm
      let pts_pos : Fin m → (σ → ℝ) := fun i ↦ z (ePos i).val
      let w_pos : Fin m → ℝ := fun i ↦ w (ePos i).val
      have hsum_pos : ∀ (g : Fin r → ℝ),
          (∑ i : Fin r, w i * g i) = ∑ i : Fin m, w_pos i * g (ePos i).val := by
        intro g
        have hsub : ∑ i : Fin r, w i * g i = ∑ i ∈ posIdx, w i * g i := by
          refine (Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun i _ hi ↦ ?_).symm
          have hi0 : w i = 0 := le_antisymm (by
            by_contra hpos
            push Not at hpos
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩))
            (hw_nn i)
          simp [hi0]
        rw [hsub, ← Finset.sum_coe_sort posIdx fun i ↦ w i * g i]
        exact (Equiv.sum_comp ePos fun x ↦ w x.val * g x.val).symm
      have hs1 : ∑ i : Fin m, w_pos i = 1 := by
        have h1 := hsum_pos (fun _ ↦ 1)
        simp only [mul_one] at h1
        exact h1.symm.trans hsum_w
      refine ⟨⟨m, pts_pos, w_pos,
          fun i ↦ hpos_feas (ePos i).val (Finset.mem_filter.mp (ePos i).property).2,
          fun i ↦ hw_nn (ePos i).val, hs1, fun p hp ↦ ?_⟩,
        fun hfeas_ne ↦ ?_, ?_, fun zStar hzStar_mem hzStar_uniq hLf_le ↦ ?_⟩
      · rw [hrep_T₀ p hp]; exact hsum_pos fun i ↦ eval (z i) p
      · have hbdd : BddBelow ((fun x ↦ eval x f) '' feas) := by
          have hfeas_fin : feas.Finite := hZ_fin.subset fun _ hx ↦ hx.1
          exact (hfeas_fin.image _).bddBelow
        have hf_deg : f.totalDegree ≤ 2 * T₀ :=
          (totalDegree_le_two_mul_polyHalfDegree f).trans (by
            have : polyHalfDegree f ≤ d₁ := le_max_left _ _
            omega)
        rw [hrep_T₀ f hf_deg, hsum_pos fun i ↦ eval (z i) f]
        have hge : ∀ i : Fin m, sInf ((fun x ↦ eval x f) '' feas) ≤ eval (pts_pos i) f := fun i ↦
          csInf_le hbdd ⟨pts_pos i, hpos_feas _ (Finset.mem_filter.mp (ePos i).property).2, rfl⟩
        calc sInf ((fun x ↦ eval x f) '' feas)
            = ∑ i : Fin m, w_pos i * sInf ((fun x ↦ eval x f) '' feas) := by
              rw [← Finset.sum_mul, hs1, one_mul]
          _ ≤ ∑ i : Fin m, w_pos i * eval (pts_pos i) f :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hge i) (hw_nn (ePos i).val)
      · refine ⟨le_max_right _ _, by omega, ?_⟩
        have hdeg_low : ∀ i : Fin r, (interp i).totalDegree ≤ T₀ - max d₀ 1 := fun i ↦
          (hinterp_deg i).trans (by omega)
        have hdeg_hi : ∀ i : Fin r, (interp i).totalDegree ≤ T₀ := fun i ↦
          (hdeg_low i).trans (Nat.sub_le _ _)
        have hrep_low : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * (T₀ - max d₀ 1) →
            L p = ∑ i : Fin r, w i * eval (z i) p := fun p hp ↦
          hrep_T₀ p (hp.trans (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)))
        rw [rank_momentMatrix_eq_card_pos_weights hw_nn hrep_T₀ hdeg_hi hinterp_eval,
          rank_momentMatrix_eq_card_pos_weights hw_nn hrep_low hdeg_low hinterp_eval]
      · have hf_deg : f.totalDegree ≤ 2 * T₀ :=
          (totalDegree_le_two_mul_polyHalfDegree f).trans (by
            have : polyHalfDegree f ≤ d₁ := le_max_left _ _
            omega)
        have hdiff_sum : ∑ i : Fin m, w_pos i * (eval (pts_pos i) f - eval zStar f) ≤ 0 := by
          calc ∑ i : Fin m, w_pos i * (eval (pts_pos i) f - eval zStar f)
              = (∑ i : Fin m, w_pos i * eval (pts_pos i) f) -
                  (∑ i : Fin m, w_pos i) * eval zStar f := by
                simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
            _ = L f - eval zStar f := by
                rw [hs1, one_mul, hrep_T₀ f hf_deg, hsum_pos fun i ↦ eval (z i) f]
            _ ≤ 0 := sub_nonpos.mpr hLf_le
        have hterm_nn : ∀ i : Fin m, 0 ≤ w_pos i * (eval (pts_pos i) f - eval zStar f) := fun i ↦
          mul_nonneg (hw_nn (ePos i).val) <| sub_nonneg.mpr <| by
            by_cases hiz : pts_pos i = zStar
            · rw [hiz]
            · exact (hzStar_uniq (pts_pos i)
                (hpos_feas _ (Finset.mem_filter.mp (ePos i).property).2) hiz).le
        have hterm_zero : ∀ i : Fin m, w_pos i * (eval (pts_pos i) f - eval zStar f) = 0 :=
          fun i ↦ le_antisymm ((Finset.single_le_sum (fun j _ ↦ hterm_nn j)
            (Finset.mem_univ i)).trans hdiff_sum) (hterm_nn i)
        have hall_eq : ∀ i : Fin m, pts_pos i = zStar := fun i ↦ by
          by_contra hne
          have hw_pos_i : 0 < w_pos i := (Finset.mem_filter.mp (ePos i).property).2
          have hlt := hzStar_uniq (pts_pos i)
            (hpos_feas _ (Finset.mem_filter.mp (ePos i).property).2) hne
          have hgt : 0 < w_pos i * (eval (pts_pos i) f - eval zStar f) :=
            mul_pos hw_pos_i (sub_pos.mpr hlt)
          linarith [hterm_zero i]
        have hm_pos : 1 ≤ m := by
          by_contra hm0
          have hempty : (Finset.univ : Finset (Fin m)) = ∅ :=
            Finset.eq_empty_of_forall_notMem fun i _ ↦ by have := i.isLt; omega
          have h0 : ∑ i : Fin m, w_pos i = 0 := by rw [hempty, Finset.sum_empty]
          linarith
        have hm_le1 : m ≤ 1 := by
          by_contra hm_gt
          have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ :=
            fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
          have hinj : Function.Injective pts_pos := fun a b hab ↦
            ePos.injective (Subtype.ext (hz_inj hab))
          exact h01 (hinj ((hall_eq ⟨0, by omega⟩).trans (hall_eq ⟨1, by omega⟩).symm))
        have hm_eq1 : m = 1 := le_antisymm hm_le1 hm_pos
        have hL_eval : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * T₀ → L p = eval zStar p := by
          intro p hp
          rw [hrep_T₀ p hp, hsum_pos fun i ↦ eval (z i) p]
          calc ∑ i : Fin m, w_pos i * eval (pts_pos i) p
              = ∑ i : Fin m, w_pos i * eval zStar p :=
                Finset.sum_congr rfl fun i _ ↦ by rw [hall_eq i]
            _ = (∑ i : Fin m, w_pos i) * eval zStar p := (Finset.sum_mul _ _ _).symm
            _ = eval zStar p := by rw [hs1, one_mul]
        have hdeg_hi : ∀ i : Fin r, (interp i).totalDegree ≤ T₀ := fun i ↦
          (hinterp_deg i).trans (by omega)
        refine ⟨hL_eval, fun j ↦ ?_, ?_⟩
        · have hXj : (X j : MvPolynomial σ ℝ).totalDegree ≤ 2 * T₀ :=
            (totalDegree_X_le_fv j).trans (by omega)
          simpa only [eval_X] using hL_eval (X j) hXj
        · rw [rank_momentMatrix_eq_card_pos_weights hw_nn hrep_T₀ hdeg_hi hinterp_eval]
          exact hm_eq1
    refine ⟨fun hfeas_empty y hy ↦ ?_, hmain⟩
    obtain ⟨⟨m, pts, w, hpts, _, hsum1, _⟩, -⟩ := hmain y hy
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hempty : (Finset.univ : Finset (Fin m)) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun i _ ↦ by have := i.isLt; omega
      have h0 : ∑ i : Fin m, w i = 0 := by rw [hempty, Finset.sum_empty]
      linarith
    have hne_feas : feas.Nonempty := ⟨pts ⟨0, hm_pos⟩, hpts ⟨0, hm_pos⟩⟩
    exact hne_feas.ne_empty hfeas_empty
  · let IΦ : Ideal (MvPolynomial σ ℝ) := Ideal.span (Φ : Set (MvPolynomial σ ℝ))
    have hloc_empty : MvPolynomial.zeroLocus ℝ IΦ = ∅ := by
      rw [MvPolynomial.zeroLocus_span]
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, aeval_eq_eval]
      exact fun hx ↦ hZ_ne ⟨x, hx⟩
    obtain ⟨s, hs, h1s⟩ :=
      (MvPolynomial.zeroLocus_eq_empty_iff_exists_isSumSq_one_add_mem IΦ).mp hloc_empty
    obtain ⟨_, nq, q, -, hq_eq⟩ := isSumSq_iff_exists_isBoundedDegreeSOS.mp hs
    obtain ⟨u, -, hu_smul⟩ := Submodule.mem_span_finset.mp h1s
    have hu_eq : ∑ p ∈ Φ, u p * p = 1 + s := by simpa only [smul_eq_mul] using hu_smul
    let T₀ : ℕ := max d₁ 1
    let K : ℕ := max T₀ (max (Finset.univ.sup fun j ↦ (q j).totalDegree)
      (Φ.sup fun p ↦ polyHalfDegree p + polyHalfDegree (u p)))
    refine ⟨T₀, le_rfl, K, le_max_left _ _, fun k hk ↦ ?_⟩
    have hno : ∀ y, ¬ IsMomentOrderRel Φ Ψ k y := by
      intro y hy
      let L := truncatedRieszMap k y
      obtain ⟨h1, hM, hΦ, _⟩ := isMomentOrderRel_iff.mp hy
      have hk_q : ∀ j : Fin nq, (q j).totalDegree ≤ k := fun j ↦
        (Finset.le_sup (Finset.mem_univ j)).trans ((le_max_left _ _).trans
          ((le_max_right _ _).trans hk))
      have hk_u : ∀ p ∈ Φ, polyHalfDegree p + polyHalfDegree (u p) ≤ k := fun p hp ↦
        (Finset.le_sup hp).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hk))
      have hL_ideal : L (1 + s) = 0 := by
        rw [← hu_eq, map_sum]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        rw [mul_comm]
        refine (localizingMatrix_eq_zero_iff_forall_mul_eq_zero.mp (hΦ p hp).2) (u p) ?_
        have hpu := hk_u p hp
        have hdeg_u := totalDegree_le_two_mul_polyHalfDegree (u p)
        omega
      have hL_s_nn : 0 ≤ L s := by
        rw [hq_eq, map_sum]
        exact Finset.sum_nonneg fun j _ ↦
          (posSemidef_momentMatrix_iff.mp hM) (q j ^ 2) (isBoundedDegreeSOS_sq (hk_q j))
      rw [map_add, h1] at hL_ideal
      linarith
    exact ⟨fun _ ↦ hno, fun y hy ↦ False.elim (hno y hy)⟩

end FiniteVarietyConvergence

section Witnesses

/-- Positive witness on `Fin 2`: on the finite variety
$Z(X_0^2 - 1, X_1^2 - 1) = \{(\pm 1, \pm 1)\}$ with inequality constraint $X_0 + X_1 \ge 0$, the
point-evaluation moment vector at `(1, -1)` satisfies `IsMomentOrderRel Φ Ψ 1 y`, achieves the
exact constrained minimum `0` of `X 0 + X 1` (excluding `(-1, -1)` via `Ψ`), and satisfies flat
truncation `IsFlatMomentMatrix 1 1 (truncatedRieszMap 1 y)` of rank `1`. -/
theorem isMomentOrderRel_finiteBox_fin2 :
    let Φ : Finset (MvPolynomial (Fin 2) ℝ) := {X 0 ^ 2 - 1, X 1 ^ 2 - 1}
    let Ψ : Finset (MvPolynomial (Fin 2) ℝ) := {X 0 + X 1}
    let y : BoundedDegreeIndex (Fin 2) 2 → ℝ :=
      fun α ↦ eval (![1, -1] : Fin 2 → ℝ) (monomial α.val 1)
    IsMomentOrderRel Φ Ψ 1 y ∧
      truncatedRieszMap 1 y (X 0 + X 1) = 0 ∧
      IsFlatMomentMatrix 1 1 (truncatedRieszMap 1 y) := by
  classical
  intro Φ Ψ y
  let x₀ : Fin 2 → ℝ := ![1, -1]
  have hL_eq : ∀ p : MvPolynomial (Fin 2) ℝ, p.totalDegree ≤ 2 →
      truncatedRieszMap 1 y p = eval x₀ p := fun p hp ↦ by
    rw [truncatedRieszMap_apply]
    let sEmb : BoundedDegreeIndex (Fin 2) 2 ↪ Fin 2 →₀ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    have hsub : p.support ⊆ (Finset.univ : Finset (BoundedDegreeIndex (Fin 2) 2)).map sEmb :=
      fun s hs ↦ Finset.mem_map.mpr
        ⟨⟨s, (MvPolynomial.le_totalDegree hs).trans hp⟩, Finset.mem_univ _, rfl⟩
    have hsum_p : ∑ α : BoundedDegreeIndex (Fin 2) 2,
        p.coeff α.val * eval x₀ (monomial α.val 1) = eval x₀ p := by
      calc ∑ α : BoundedDegreeIndex (Fin 2) 2, p.coeff α.val * eval x₀ (monomial α.val 1)
          = ∑ α : BoundedDegreeIndex (Fin 2) 2, eval x₀ (monomial α.val (p.coeff α.val)) :=
            Finset.sum_congr rfl fun α _ ↦ by simp [eval_monomial]
        _ = ∑ s ∈ (Finset.univ : Finset (BoundedDegreeIndex (Fin 2) 2)).map sEmb,
              eval x₀ (monomial s (p.coeff s)) := by rw [Finset.sum_map]; rfl
        _ = ∑ s ∈ p.support, eval x₀ (monomial s (p.coeff s)) :=
            (Finset.sum_subset hsub fun s _ hs ↦ by
              rw [notMem_support_iff.mp hs, monomial_zero, map_zero]).symm
        _ = eval x₀ p := by rw [← map_sum, ← p.as_sum]
    simpa only [y] using hsum_p
  have hM1 : (momentMatrix 1 (truncatedRieszMap 1 y)).PosSemidef := by
    rw [posSemidef_momentMatrix_iff]
    intro p hp
    rw [hL_eq p hp.totalDegree_le]
    exact hp.eval_nonneg x₀
  have hdeg_q01_le : (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (totalDegree_X_le_fv 0) (totalDegree_X_le_fv 1))
  have hdeg_q01_ge : 1 ≤ (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) ℝ).totalDegree := by
    have hmem : Finsupp.single (0 : Fin 2) 1 ∈
        (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) ℝ).support := by
      have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := by
        intro h
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
        simp at this
      rw [mem_support_iff]
      simp [coeff_X, hne]
    simpa using MvPolynomial.le_totalDegree hmem
  have hhalf_q01 : polyHalfDegree (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) ℝ) = 1 := by
    have hdeg_eq : (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) ℝ).totalDegree = 1 :=
      le_antisymm hdeg_q01_le hdeg_q01_ge
    rw [polyHalfDegree_def, hdeg_eq]
  refine ⟨⟨?_, hM1, ?_, ?_⟩, ?_, ?_⟩
  · rw [hL_eq 1 (by simp), map_one]
  · intro p hp
    simp only [Φ, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · have hhalf : polyHalfDegree (X (0 : Fin 2) ^ 2 - 1 : MvPolynomial (Fin 2) ℝ) ≤ 1 := by
        rw [polyHalfDegree_le_iff]
        exact (MvPolynomial.totalDegree_sub _ _).trans (max_le
          ((MvPolynomial.totalDegree_pow _ 2).trans (Nat.mul_le_mul_left 2
            (totalDegree_X_le_fv 0))) (by simp))
      refine ⟨hhalf, localizingMatrix_eq_zero_iff_forall_mul_eq_zero.mpr fun q hq ↦ ?_⟩
      have hdeg_pq : ((X (0 : Fin 2) ^ 2 - 1) * q).totalDegree ≤ 2 :=
        (MvPolynomial.totalDegree_mul _ _).trans (by
          have hp2 := totalDegree_le_two_mul_polyHalfDegree
            (X (0 : Fin 2) ^ 2 - 1 : MvPolynomial (Fin 2) ℝ)
          omega)
      rw [hL_eq _ hdeg_pq, map_mul, map_sub, map_pow, eval_X, map_one]
      simp [x₀]
    · have hhalf : polyHalfDegree (X (1 : Fin 2) ^ 2 - 1 : MvPolynomial (Fin 2) ℝ) ≤ 1 := by
        rw [polyHalfDegree_le_iff]
        exact (MvPolynomial.totalDegree_sub _ _).trans (max_le
          ((MvPolynomial.totalDegree_pow _ 2).trans (Nat.mul_le_mul_left 2
            (totalDegree_X_le_fv 1))) (by simp))
      refine ⟨hhalf, localizingMatrix_eq_zero_iff_forall_mul_eq_zero.mpr fun q hq ↦ ?_⟩
      have hdeg_pq : ((X (1 : Fin 2) ^ 2 - 1) * q).totalDegree ≤ 2 :=
        (MvPolynomial.totalDegree_mul _ _).trans (by
          have hp2 := totalDegree_le_two_mul_polyHalfDegree
            (X (1 : Fin 2) ^ 2 - 1 : MvPolynomial (Fin 2) ℝ)
          omega)
      rw [hL_eq _ hdeg_pq, map_mul, map_sub, map_pow, eval_X, map_one]
      simp [x₀]
  · intro q hq
    simp only [Ψ, Finset.mem_singleton] at hq
    subst hq
    refine ⟨hhalf_q01.le, posSemidef_localizingMatrix_iff.mpr fun p hp ↦ ?_⟩
    have hdeg_pq : ((X (0 : Fin 2) + X 1) * p).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_mul _ _).trans (by
        have hp2 := hp.totalDegree_le
        rw [hhalf_q01] at hp2
        omega)
    rw [hL_eq _ hdeg_pq, map_mul, map_add, eval_X, eval_X]
    exact mul_nonneg (by simp [x₀]) (hp.eval_nonneg x₀)
  · rw [hL_eq (X 0 + X 1) (hdeg_q01_le.trans (by decide))]
    simp [x₀]
  · have hinterp : ∀ (i : Fin 1), (1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 0 := fun _ ↦ by simp
    have hinterp1 : ∀ (i j : Fin 1), eval x₀ (1 : MvPolynomial (Fin 2) ℝ) =
        if j = i then 1 else 0 := fun i j ↦ by
      have : j = i := Subsingleton.elim j i
      simp [this]
    have hrep1 : ∀ p : MvPolynomial (Fin 2) ℝ, p.totalDegree ≤ 2 * 1 →
        truncatedRieszMap 1 y p = ∑ _ : Fin 1, (1 : ℝ) * eval x₀ p := fun p hp ↦ by
      simpa using hL_eq p hp
    have hrep0 : ∀ p : MvPolynomial (Fin 2) ℝ, p.totalDegree ≤ 2 * 0 →
        truncatedRieszMap 1 y p = ∑ _ : Fin 1, (1 : ℝ) * eval x₀ p := fun p hp ↦
      hrep1 p (hp.trans (by decide))
    refine ⟨le_rfl, le_rfl, ?_⟩
    rw [rank_momentMatrix_eq_card_pos_weights (z := fun _ : Fin 1 ↦ x₀) (w := fun _ : Fin 1 ↦ 1)
      (fun _ ↦ zero_le_one) hrep1 (fun _ ↦ by simp) hinterp1,
      rank_momentMatrix_eq_card_pos_weights (z := fun _ : Fin 1 ↦ x₀) (w := fun _ : Fin 1 ↦ 1)
      (fun _ ↦ zero_le_one) hrep0 hinterp hinterp1]

/-- Negative sharpness witness: on an unconstrained (infinite real variety
$Z(\emptyset) = \mathbb{R}$) problem in `Fin 1`, the equal-weight three-atom functional
`L = (1/3)(δ_0 + δ_1 + δ_2)` has `IsMomentOrderRel ∅ ∅ 1` yet fails `IsFlatMomentMatrix 1 1 L`
because `rank M_1(L) = 2 ≠ 1 = rank M_0(L)`. -/
theorem not_isFlatMomentMatrix_three_atoms_order_one :
    let pts : Fin 3 → (Fin 1 → ℝ) := ![fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2]
    let y : BoundedDegreeIndex (Fin 1) 2 → ℝ := fun α ↦
      ∑ i : Fin 3, (1 / 3 : ℝ) * eval (pts i) (monomial α.val 1)
    IsMomentOrderRel (∅ : Finset (MvPolynomial (Fin 1) ℝ)) ∅ 1 y ∧
      ¬ IsFlatMomentMatrix 1 1 (truncatedRieszMap 1 y) := by
  classical
  intro pts y
  have hrep : ∀ d ≤ 1, ∀ p : MvPolynomial (Fin 1) ℝ, p.totalDegree ≤ 2 * d →
      truncatedRieszMap 1 y p = ∑ i : Fin 3, (1 / 3 : ℝ) * eval (pts i) p := by
    intro d hd p hp
    rw [truncatedRieszMap_apply]
    let sEmb : BoundedDegreeIndex (Fin 1) 2 ↪ Fin 1 →₀ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    have hsub : p.support ⊆ (Finset.univ : Finset (BoundedDegreeIndex (Fin 1) 2)).map sEmb :=
      fun s hs ↦ Finset.mem_map.mpr
        ⟨⟨s, (MvPolynomial.le_totalDegree hs).trans (hp.trans (by omega))⟩, Finset.mem_univ _, rfl⟩
    calc ∑ α : BoundedDegreeIndex (Fin 1) 2,
            p.coeff α.val * ∑ i : Fin 3, (1 / 3 : ℝ) * eval (pts i) (monomial α.val 1)
        = ∑ i : Fin 3, (1 / 3 : ℝ) *
            ∑ α : BoundedDegreeIndex (Fin 1) 2,
              p.coeff α.val * eval (pts i) (monomial α.val 1) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i : Fin 3, (1 / 3 : ℝ) * eval (pts i) p := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          calc ∑ α : BoundedDegreeIndex (Fin 1) 2,
                  p.coeff α.val * eval (pts i) (monomial α.val 1)
              = ∑ α : BoundedDegreeIndex (Fin 1) 2,
                  eval (pts i) (monomial α.val (p.coeff α.val)) :=
                Finset.sum_congr rfl fun α _ ↦ by simp [eval_monomial]
            _ = ∑ s ∈ (Finset.univ : Finset (BoundedDegreeIndex (Fin 1) 2)).map sEmb,
                  eval (pts i) (monomial s (p.coeff s)) := by rw [Finset.sum_map]; rfl
            _ = ∑ s ∈ p.support, eval (pts i) (monomial s (p.coeff s)) :=
                (Finset.sum_subset hsub fun s _ hs ↦ by
                  rw [notMem_support_iff.mp hs, monomial_zero, map_zero]).symm
            _ = eval (pts i) p := by rw [← map_sum, ← p.as_sum]
  have hM1 : (momentMatrix 1 (truncatedRieszMap 1 y)).PosSemidef := by
    rw [posSemidef_momentMatrix_iff]
    intro p hp
    rw [hrep 1 le_rfl p hp.totalDegree_le]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (by norm_num) (hp.eval_nonneg (pts i))
  refine ⟨⟨?_, hM1, by simp, by simp⟩, ?_⟩
  · rw [hrep 1 le_rfl 1 (by simp)]
    norm_num
  · intro hflat
    have hr1 : (momentMatrix 1 (truncatedRieszMap 1 y)).rank = 2 := by
      let α₀ : BoundedDegreeIndex (Fin 1) 1 := ⟨0, by simp⟩
      let α₁ : BoundedDegreeIndex (Fin 1) 1 := ⟨Finsupp.single 0 1, by simp⟩
      have hsub_det : ((momentMatrix 1 (truncatedRieszMap 1 y)).submatrix
          ![α₀, α₁] ![α₀, α₁]).det ≠ 0 := by
        have hm00 : momentMatrix 1 (truncatedRieszMap 1 y) α₀ α₀ = 1 := by
          rw [momentMatrix_apply, show monomial (α₀.val + α₀.val) (1 : ℝ) = 1 by simp [α₀],
            hrep 1 le_rfl 1 (by simp)]; norm_num
        have hm01 : momentMatrix 1 (truncatedRieszMap 1 y) α₀ α₁ = 1 := by
          rw [momentMatrix_apply, show α₀.val + α₁.val = Finsupp.single 0 1 by simp [α₀, α₁],
            ← X, hrep 1 le_rfl (X 0) (by simp)]
          simp [pts, Fin.sum_univ_three]; norm_num
        have hm11 : momentMatrix 1 (truncatedRieszMap 1 y) α₁ α₁ = 5 / 3 := by
          rw [momentMatrix_apply,
            show monomial (α₁.val + α₁.val) (1 : ℝ) = X 0 ^ 2 by
              simp [α₁, X, pow_two, monomial_mul_monomial],
            hrep 1 le_rfl (X 0 ^ 2) (by simp)]
          simp [pts, Fin.sum_univ_three]; norm_num
        have hm10 : momentMatrix 1 (truncatedRieszMap 1 y) α₁ α₀ = 1 := by
          rw [← momentMatrix_isSymm 1 (truncatedRieszMap 1 y), Matrix.transpose_apply] at hm01
          exact hm01
        rw [Matrix.det_fin_two]
        simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        rw [hm00, hm01, hm10, hm11]
        norm_num
      have hge2 : 2 ≤ (momentMatrix 1 (truncatedRieszMap 1 y)).rank := by
        have hr_sub :
            ((momentMatrix 1 (truncatedRieszMap 1 y)).submatrix ![α₀, α₁] ![α₀, α₁]).rank = 2 := by
          simpa using Matrix.rank_of_isUnit _
            ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hsub_det))
        exact hr_sub ▸ Matrix.rank_submatrix_le _ _ _
      have hle2 : (momentMatrix 1 (truncatedRieszMap 1 y)).rank ≤ 2 := by
        refine (Matrix.rank_le_card_height _).trans ?_
        have hcard : Fintype.card (BoundedDegreeIndex (Fin 1) 1) = 2 := by
          rw [card_boundedDegreeIndex]; simp
        exact hcard.le
      exact le_antisymm hle2 hge2
    have hr0 : (momentMatrix 0 (truncatedRieszMap 1 y)).rank = 1 := by
      have hle1 : (momentMatrix 0 (truncatedRieszMap 1 y)).rank ≤ 1 := by
        refine (Matrix.rank_le_card_height _).trans ?_
        have hcard : Fintype.card (BoundedDegreeIndex (Fin 1) 0) = 1 := by
          rw [card_boundedDegreeIndex]; simp
        exact hcard.le
      have hge1 : 1 ≤ (momentMatrix 0 (truncatedRieszMap 1 y)).rank :=
        one_le_rank_momentMatrix_of_map_one (by rw [hrep 1 le_rfl 1 (by simp)]; norm_num)
      exact le_antisymm hle1 hge1
    have hflat_eq := hflat.2.2
    rw [hr1, hr0] at hflat_eq
    norm_num at hflat_eq

end Witnesses

end Optimization.SumOfSquares
