/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.SumOfSquares.ThetaBody
public import PaperLib.RingTheory.Groebner.InitialIdealDim
public import PaperLib.RingTheory.Groebner.MatrixOrder.Basic
public import PaperLib.RingTheory.StanleyReisner.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import TauCeti.Data.Finsupp.MonomialOrder.DegRevLex
public import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Basic

import PaperLib.Optimization.IntegerProgramming.Basic
import PaperLib.RingTheory.Groebner.RevlexPulling
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fintype.Order
import Mathlib.LinearAlgebra.AffineSpace.Centroid
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projection
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Combination

/-!
# Polar Facet Two-Valuedness and the Sturmfels–Sullivant Theorem

Building on `PaperLib.RingTheory.Groebner.RevlexPulling`, this module proves under standard Lean
axioms that universal squarefreeness of graded reverse-lexicographic initial ideals of a
homogeneous complex toric ideal forces every facet functional of the centered polar polytope to
take at most two values on the configuration, establishing the Sturmfels–Sullivant 2-levelness
theorem:

1. **Two-valuedness of extreme polar functionals (`facet_functional_two_values`)**: for any extreme
   point `y` of the polar polytope `Q`, the active set `F = {i : ψ(aR i) = 0}` spans the ambient
   reduced space `ℝ^d`. If `ψ` attained two distinct positive values `0 < m₁ = ψ(aR p) < ψ(aR q)`
   with `p` minimal outside `F`, pulling along an ordering placing `p` penultimate and `q` last
   produces a single Stanley–Reisner face `σ` containing `q` whose intersection `τ = σ ∩ F` spans
   `ℝ^d`, and floor-reducing the rational combination of `aR p` over `insert q τ` contradicts
   squarefreeness of `in_{≺_e}(toricIdeal ℂ a)`.
2. **Polar bipolarity and 2-levelness synthesis (`isTwoLevel_of_forall_revlex_squarefree`)**:
   centering `V = Set.range aR` at its centroid inside `affineSpan ℝ V` identifies `V` with a
   full-dimensional finite configuration `V'` in `ℝ^d` containing `0` in the interior of its convex
   hull, so Krein–Milman and geometric Hahn–Banach cut out `convexHull ℝ V` by affine equations for
   `affineSpan ℝ V` together with the finitely many two-valued extreme polar inequalities.

## Main results

- `PaperLib.MvPolynomial.facet_functional_two_values`
- `PaperLib.MvPolynomial.isTwoLevel_of_forall_revlex_squarefree`

## References

- B. Sturmfels, *Gröbner Bases and Convex Polytopes*, Univ. Lecture Ser. **8**, American
  Mathematical Society, Providence, RI, 1996, doi:10.1090/ulect/008, Corollary 8.9.
- S. Sullivant, *Compressed polytopes and statistical disclosure limitation*, Tohoku Math. J.
  **58** (2006), 433–445, doi:10.2748/tmj/1163775139, Corollary 2.5.
* J. A. De Loera, C. Hillar, P. N. Malkin, M. Omar, *Recognizing Graph Theoretic Properties with
  Polynomial Ideals*, arXiv:1002.4435 (2010) (source licensed under CC BY 3.0).
-/

public section

open _root_.MvPolynomial PaperLib.MvPolynomial
open scoped Matrix MonomialOrder

namespace PaperLib.MvPolynomial

/-! ### 1. Private affine-barycentric, denominator-clearing, and polar-inequality helpers -/

private theorem affineMap_sum_smul_of_sum_eq_one {E₁ E₂ ι : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    (Ψ : E₁ →ᵃ[ℝ] E₂) {s : Finset ι} {c : ι → ℝ} {u : ι → E₁}
    (hc : ∑ i ∈ s, c i = 1) :
    Ψ (∑ i ∈ s, c i • u i) = ∑ i ∈ s, c i • Ψ (u i) := by
  have hvadd (x : E₁) : Ψ x = Ψ 0 + Ψ.linear x := by
    simpa [vadd_eq_add, add_comm] using Ψ.map_vadd 0 x
  rw [hvadd, map_sum]
  calc
    Ψ 0 + ∑ i ∈ s, Ψ.linear (c i • u i)
      = (∑ i ∈ s, c i) • Ψ 0 + ∑ i ∈ s, c i • Ψ.linear (u i) := by
        rw [hc, one_smul]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ map_smul Ψ.linear (c i) (u i)
    _ = ∑ i ∈ s, c i • (Ψ 0 + Ψ.linear (u i)) := by
        rw [Finset.sum_smul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (smul_add (c i) (Ψ 0) (Ψ.linear (u i))).symm
    _ = ∑ i ∈ s, c i • Ψ (u i) := by
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← hvadd (u i)]

private theorem tendsto_atTop_of_injective_nat {g : ℕ → ℕ} (hg : Function.Injective g) :
    Filter.Tendsto g Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  classical
  by_cases hB : B = 0
  · exact ⟨0, fun _ _ ↦ hB ▸ Nat.zero_le _⟩
  · let pre : Set ℕ := g ⁻¹' (Finset.range B : Set ℕ)
    have hfin : pre.Finite := (Finset.range B).finite_toSet.preimage hg.injOn
    refine ⟨(hfin.toFinset.sup id) + 1, fun n hn ↦ ?_⟩
    by_contra! hlt
    have hmem : n ∈ hfin.toFinset :=
      hfin.mem_toFinset.mpr (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt))
    have hle : n ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
    omega

private theorem natScale_rat_cast_eq {r : ℚ} (hr : 0 ≤ r) {D : ℕ} (hdvd : r.den ∣ D) :
    (((r.num.toNat * (D / r.den) : ℕ) : ℚ)) = (D : ℚ) * r := by
  have hnum_nn : 0 ≤ r.num := Rat.num_nonneg.mpr hr
  have hnum_eq : ((r.num.toNat : ℤ) : ℚ) = (r.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum_nn
  have hmul_den : r.den * (D / r.den) = D := Nat.mul_div_cancel' hdvd
  have hr_eq : (r.num : ℚ) = r * (r.den : ℚ) := by
    rw [Rat.mul_den_eq_num]
  calc
    (((r.num.toNat * (D / r.den) : ℕ) : ℚ))
      = ((r.num.toNat : ℤ) : ℚ) * ((D / r.den : ℕ) : ℚ) := by
          rw [Nat.cast_mul, Int.cast_natCast]
    _ = r * ((r.den : ℚ) * ((D / r.den : ℕ) : ℚ)) := by rw [hnum_eq, hr_eq, mul_assoc]
    _ = r * ((r.den * (D / r.den) : ℕ) : ℚ) := by rw [Nat.cast_mul]
    _ = (D : ℚ) * r := by rw [hmul_den, mul_comm]

private theorem natScale_rat_pos {r : ℚ} (hr : 0 < r) {D : ℕ} (hD : 0 < D) (hdvd : r.den ∣ D) :
    1 ≤ r.num.toNat * (D / r.den) := by
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr
  have h1 : 1 ≤ r.num.toNat := by omega
  have hdiv_pos : 0 < D / r.den := Nat.div_pos (Nat.le_of_dvd hD hdvd) r.den_pos
  exact Nat.mul_le_mul h1 hdiv_pos

private theorem totalDegree_neg_le {σ : Type*} (p : MvPolynomial σ ℝ) :
    (-p).totalDegree ≤ p.totalDegree :=
  (neg_one_smul ℝ p) ▸ totalDegree_smul_le (-1) p

private theorem totalDegree_sub_le {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree :=
  (sub_eq_add_neg p q).symm ▸
    (totalDegree_add p (-q)).trans (max_le_max_left _ (totalDegree_neg_le q))

private theorem isTwoLevel_of_fintype {ι σ : Type*} [Finite ι] {V : Set (σ → ℝ)}
    (g : ι → MvPolynomial σ ℝ) (hdeg : ∀ j, (g j).totalDegree ≤ 1)
    (hconv : convexHull ℝ V = {x : σ → ℝ | ∀ j, 0 ≤ eval x (g j)})
    (htwo : ∀ j, ∃ α : ℝ, ∀ x ∈ V, eval x (g j) = 0 ∨ eval x (g j) = α) :
    Optimization.SumOfSquares.IsTwoLevel V := by
  let _ := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  refine Optimization.SumOfSquares.isTwoLevel_iff.mpr
    ⟨Fintype.card ι, fun j ↦ g (e.symm j), fun j ↦ hdeg _, ?_, fun j ↦ htwo _⟩
  rw [hconv]
  ext x
  simpa only [Set.mem_ofPred_eq] using e.symm.forall_congr_right.symm

private theorem isTwoLevel_empty {σ : Type*} :
    Optimization.SumOfSquares.IsTwoLevel (∅ : Set (σ → ℝ)) := by
  refine Optimization.SumOfSquares.isTwoLevel_iff.mpr
    ⟨1, fun _ ↦ -1, fun _ ↦ (totalDegree_neg_le 1).trans (by simp), ?_,
      fun _ ↦ ⟨0, fun _ hx ↦ False.elim hx⟩⟩
  rw [convexHull_empty]
  ext x
  simp [show ¬ ((0 : ℝ) ≤ -1) by norm_num]

private theorem isTwoLevel_singleton {σ : Type*} [Finite σ] (v₀ : σ → ℝ) :
    Optimization.SumOfSquares.IsTwoLevel ({v₀} : Set (σ → ℝ)) := by
  classical
  cases nonempty_fintype σ
  let g : σ ⊕ σ → MvPolynomial σ ℝ :=
    Sum.elim (fun i ↦ X i - C (v₀ i)) (fun i ↦ C (v₀ i) - X i)
  refine isTwoLevel_of_fintype g (fun j ↦ ?_) ?_ (fun j ↦ ⟨0, fun v hv ↦ ?_⟩)
  · rcases j with i | i
    · exact (totalDegree_sub_le _ _).trans (by simp [totalDegree_X])
    · exact (totalDegree_sub_le _ _).trans (by simp [totalDegree_X])
  · rw [convexHull_singleton]
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨fun hx j ↦ ?_, fun hx ↦ funext fun i ↦ ?_⟩
    · subst hx
      rcases j with i | i
      · simp [g]
      · simp [g]
    · have h1 := hx (Sum.inl i)
      have h2 := hx (Sum.inr i)
      simp only [g, Sum.elim_inl, Sum.elim_inr, map_sub, eval_X, eval_C] at h1 h2
      linarith
  · rw [Set.mem_singleton_iff] at hv
    subst hv
    left
    rcases j with i | i
    · simp [g]
    · simp [g]

private theorem exists_mvPolynomial_of_affineMap {σ : Type*} [Finite σ]
    (φ : (σ → ℝ) →ᵃ[ℝ] ℝ) :
    ∃ p : MvPolynomial σ ℝ, p.totalDegree ≤ 1 ∧ ∀ x : σ → ℝ, eval x p = φ x := by
  classical
  cases nonempty_fintype σ
  refine ⟨C (φ 0) + ∑ i : σ, C (φ.linear (Pi.single i 1)) * X i, ?_, fun x ↦ ?_⟩
  · exact (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_finsetSum_le fun i _ ↦
      (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X i, zero_add])))
  · have hvadd : φ x = φ 0 + φ.linear x := by
      simpa [vadd_eq_add, add_comm] using φ.map_vadd 0 x
    rw [hvadd]
    simp only [map_add, map_mul, eval_C, eval_X, map_sum]
    congr 1
    have hx : x = ∑ i : σ, x i • Pi.single i (1 : ℝ) := by
      ext i
      simp [Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]

private theorem convex_nonneg_eval_of_totalDegree_le_one {σ : Type*}
    {g : MvPolynomial σ ℝ} (hg : g.totalDegree ≤ 1) :
    Convex ℝ {x : σ → ℝ | 0 ≤ eval x g} := by
  classical
  intro x hx y hy a b ha hb hab
  change 0 ≤ eval (a • x + b • y) g
  have hev : eval (a • x + b • y) g = a * eval x g + b * eval y g := by
    conv_lhs => rw [g.as_sum]
    conv_rhs => rw [g.as_sum]
    simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_le : (d.sum fun _ e ↦ e) ≤ 1 := (_root_.MvPolynomial.le_totalDegree hd).trans hg
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd_le with h0 | h1
    · have hd0 : d = 0 := by
        ext s
        by_contra hs
        have hle := Finset.single_le_sum (f := (d : σ → ℕ)) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hs)
        change d s ≤ d.sum fun _ e ↦ e at hle
        rw [h0] at hle
        exact hs (Nat.eq_zero_of_le_zero hle)
      subst hd0
      simp only [monomial_zero', eval_C]
      linear_combination (g.coeff 0) * hab.symm
    · have hex1 : ∃ i : σ, d = Finsupp.single i 1 := by
        have hne0 : ∃ i : σ, d i ≠ 0 := by
          by_contra! hall
          have hd0 : d = 0 := Finsupp.ext hall
          rw [hd0, Finsupp.sum_zero_index] at h1
          omega
        obtain ⟨i, hi⟩ := hne0
        have hle : d i ≤ d.sum fun _ e ↦ e := Finset.single_le_sum (f := (d : σ → ℕ))
          (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
        refine ⟨i, Finsupp.ext fun j ↦ ?_⟩
        by_cases hji : j = i
        · subst hji
          rw [Finsupp.single_eq_same]
          omega
        · rw [Finsupp.single_eq_of_ne hji]
          by_contra hj0
          have hpair : {i, j} ⊆ d.support := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzj
            · exact Finsupp.mem_support_iff.mpr hi
            · rw [Finset.mem_singleton.mp hzj]
              exact Finsupp.mem_support_iff.mpr hj0
          have h := Finset.sum_le_sum_of_subset (f := (d : σ → ℕ)) hpair
          rw [Finset.sum_pair (Ne.symm hji)] at h
          change d i + d j ≤ d.sum fun _ e ↦ e at h
          omega
      obtain ⟨i, rfl⟩ := hex1
      rw [← _root_.MvPolynomial.C_mul_X_eq_monomial]
      simp only [map_mul, eval_C, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  rw [hev]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

private theorem convex_dotProduct_le {d : Type*} [Fintype d] (w : d → ℝ) (c : ℝ) :
    Convex ℝ {x : d → ℝ | x ⬝ᵥ w ≤ c} := fun x hx y hy a b ha hb hab ↦ by
  change (a • x + b • y) ⬝ᵥ w ≤ c
  change x ⬝ᵥ w ≤ c at hx
  change y ⬝ᵥ w ≤ c at hy
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  calc
    a * (x ⬝ᵥ w) + b * (y ⬝ᵥ w) ≤ a * c + b * c :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = c := by rw [← add_mul, hab, one_mul]

private theorem affineSubspace_eq_zeroSet_of_nonempty {σ : Type*} [Finite σ]
    (L : AffineSubspace ℝ (σ → ℝ)) (hL : (L : Set (σ → ℝ)).Nonempty) :
    ∃ (r : ℕ) (a : Fin r → MvPolynomial σ ℝ), (∀ i, (a i).totalDegree ≤ 1) ∧
      (L : Set (σ → ℝ)) = {x : σ → ℝ | ∀ i, eval x (a i) = 0} := by
  classical
  cases nonempty_fintype σ
  obtain ⟨v₀, hv₀⟩ := hL
  obtain ⟨F_sub, hcompl⟩ := L.direction.exists_isCompl
  let pF := F_sub.projectionOnto L.direction hcompl.symm
  let bF := Module.finBasis ℝ F_sub
  let φ : Fin (Module.finrank ℝ F_sub) → ((σ → ℝ) →ᵃ[ℝ] ℝ) := fun i ↦
    { toFun := fun x ↦ (bF.coord i) (pF (x - v₀))
      linear := (bF.coord i).comp pF
      map_vadd' := fun v p ↦ by simp [vadd_eq_add, add_sub_assoc] }
  choose a_eq ha_deg ha_eval using fun i ↦ exists_mvPolynomial_of_affineMap (φ i)
  refine ⟨Module.finrank ℝ F_sub, a_eq, ha_deg, ?_⟩
  ext x
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq, ha_eval, φ, AffineMap.coe_mk]
  rw [show x ∈ L ↔ x - v₀ ∈ L.direction from ⟨fun hx ↦ AffineSubspace.vsub_mem_direction hx hv₀,
    fun hx ↦ by
      simpa only [vadd_eq_add, sub_add_cancel] using
        AffineSubspace.vadd_mem_of_mem_direction hx hv₀⟩,
    ← Submodule.projectionOnto_apply_eq_zero_iff hcompl.symm]
  exact ⟨fun h0 i ↦ by rw [h0, map_zero],
    fun hc ↦ bF.repr.injective (Finsupp.ext fun i ↦ by
      simpa [Module.Basis.coord_apply] using hc i)⟩

/-! ### 2. Two-valuedness of extreme polar facet functionals -/

/-- **Two-valuedness of extreme polar functionals**: if `a : I → (S →₀ ℕ)` lies on a hyperplane
`∑ j, w j * a i j = 1` and every graded reverse-lexicographic initial ideal of `toricIdeal ℂ a` is
squarefree, then for every extreme point `y` of the reduced polar polytope, the slack functional
`ψ x = 1 - Φ_aff x ⬝ᵥ y` takes at most one nonzero value on `{a i : i ∈ I}`. -/
theorem facet_functional_two_values {I S : Type*} [Fintype I] [Fintype S]
    {a : I → (S →₀ ℕ)} {w : S → ℝ}
    (hw : ∀ i : I, ∑ j : S, w j * ((a i j : ℕ) : ℝ) = 1)
    (hsq : ∀ e : I ≃ Fin (Fintype.card I),
      IsSquarefreeMonomialIdeal
        ((TauCeti.MonomialOrder.degRevLex.comapEquiv e).initialIdeal (TauCeti.toricIdeal ℂ a)))
    {d : ℕ} [NeZero d]
    (Φ_aff : (S → ℝ) →ᵃ[ℝ] (Fin d → ℝ))
    (Ψ : (Fin d → ℝ) →ᵃ[ℝ] (S → ℝ))
    (hΨ : ∀ i : I, Ψ (Φ_aff (fun j ↦ ((a i j : ℕ) : ℝ))) = fun j ↦ ((a i j : ℕ) : ℝ))
    {y : Fin d → ℝ}
    (hy_le : ∀ i : I, Φ_aff (fun j ↦ ((a i j : ℕ) : ℝ)) ⬝ᵥ y ≤ 1)
    (hy_ext : ∀ u : Fin d → ℝ,
      (∀ i : I, Φ_aff (fun j ↦ ((a i j : ℕ) : ℝ)) ⬝ᵥ y = 1 →
        Φ_aff (fun j ↦ ((a i j : ℕ) : ℝ)) ⬝ᵥ u = 0) → u = 0)
    (ψ : (S → ℝ) →ᵃ[ℝ] ℝ)
    (hψ_apply : ∀ x : S → ℝ, ψ x = 1 - Φ_aff x ⬝ᵥ y) :
    ∃ α : ℝ, ∀ i : I,
      ψ (fun j ↦ ((a i j : ℕ) : ℝ)) = 0 ∨ ψ (fun j ↦ ((a i j : ℕ) : ℝ)) = α := by
  classical
  let aR : I → (S → ℝ) := fun i j ↦ ((a i j : ℕ) : ℝ)
  let v' : I → (Fin d → ℝ) := fun i ↦ Φ_aff (aR i)
  have hψ_nonneg : ∀ i : I, 0 ≤ ψ (aR i) := fun i ↦ by
    rw [hψ_apply]
    exact sub_nonneg.mpr (hy_le i)
  let F : Finset I := Finset.univ.filter fun i : I ↦ ψ (aR i) = 0
  have hspan_F : Submodule.span ℝ (v' '' (F : Set I)) = ⊤ := by
    by_contra hne_top
    have hex_z : ∃ z₀ : Fin d → ℝ, z₀ ∉ Submodule.span ℝ (v' '' (F : Set I)) := by
      by_contra! hall
      exact hne_top (eq_top_iff.mpr fun z _ ↦ hall z)
    obtain ⟨z₀, hz₀⟩ := hex_z
    obtain ⟨f, hfz₀, hf_ker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hz₀ inferInstance
    let u : Fin d → ℝ := fun r ↦ f (Pi.single r 1)
    have hdot_f (z : Fin d → ℝ) : z ⬝ᵥ u = f z := by
      have hz_sum : z = ∑ r : Fin d, z r • Pi.single r (1 : ℝ) := by
        ext r
        simp [Pi.single_apply]
      conv_rhs => rw [hz_sum, map_sum]
      simp only [dotProduct, u, map_smul, smul_eq_mul]
    have hu0 : u = 0 := hy_ext u fun i hi1 ↦ by
      have hiF : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by
        rw [hψ_apply]
        change 1 - v' i ⬝ᵥ y = 0
        linarith⟩
      have hmem_span : v' i ∈ Submodule.span ℝ (v' '' (F : Set I)) :=
        Submodule.subset_span ⟨i, Finset.mem_coe.mpr hiF, rfl⟩
      rw [hdot_f]
      exact (Submodule.eq_bot_iff _).mp hf_ker (f (v' i)) ⟨v' i, hmem_span, rfl⟩
    have hfz₀_zero : f z₀ = 0 := by
      rw [← hdot_f z₀, hu0, dotProduct_zero]
    exact hfz₀ hfz₀_zero
  have hF_ne : F.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hF_emp
    rw [hF_emp, Finset.coe_empty, Set.image_empty, Submodule.span_empty] at hspan_F
    let r₀ : Fin d := ⟨0, NeZero.pos d⟩
    have hmem_bot : (fun _ : Fin d ↦ (1 : ℝ)) ∈ (⊥ : Submodule ℝ (Fin d → ℝ)) := by
      rw [hspan_F]
      exact Submodule.mem_top
    rw [Submodule.mem_bot] at hmem_bot
    exact one_ne_zero (congrFun hmem_bot r₀)
  by_cases hNF : (Finset.univ \ F).Nonempty
  · obtain ⟨p, hp_sdiff, hp_min⟩ :=
      Finset.exists_min_image (Finset.univ \ F) (fun i ↦ ψ (aR i)) hNF
    have hp_notF : p ∉ F := (Finset.mem_sdiff.mp hp_sdiff).2
    have hp_ne0 : ψ (aR p) ≠ 0 := fun h0 ↦
      hp_notF (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h0⟩)
    let m₁ : ℝ := ψ (aR p)
    have hm₁_pos : 0 < m₁ := lt_of_le_of_ne (hψ_nonneg p) hp_ne0.symm
    refine ⟨m₁, fun q ↦ ?_⟩
    by_contra! hq_bad
    obtain ⟨hq_ne0, hq_nem₁⟩ := hq_bad
    have hq_notF : q ∉ F := fun hqF ↦ hq_ne0 (Finset.mem_filter.mp hqF).2
    have hq_sdiff : q ∈ Finset.univ \ F :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hq_notF⟩
    have hm₁_lt_hq : m₁ < ψ (aR q) := lt_of_le_of_ne (hp_min q hq_sdiff) hq_nem₁.symm
    let hq_val : ℝ := ψ (aR q)
    have hhq_pos : 0 < hq_val := lt_trans hm₁_pos hm₁_lt_hq
    have hpq : p ≠ q := fun h ↦ by
      subst h
      exact lt_irrefl m₁ hm₁_lt_hq
    obtain ⟨e, hq_max, hp_pen⟩ := exists_equiv_fin_penultimate_last hpq
    let m : MonomialOrder I := TauCeti.MonomialOrder.degRevLex.comapEquiv e
    have hm_sq : IsSquarefreeMonomialIdeal (m.initialIdeal (TauCeti.toricIdeal ℂ a)) := hsq e
    let Wset : Finset (Submodule ℝ (Fin d → ℝ)) :=
      (Finset.univ.filter fun τ : Finset I ↦
        Submodule.span ℝ (v' '' (τ : Set I)) ≠ ⊤).image
          fun τ : Finset I ↦ Submodule.span ℝ (v' '' (τ : Set I))
    have hWset_ne : ∀ W ∈ Wset, W ≠ ⊤ := by
      intro W hW
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hW
      exact (Finset.mem_filter.mp hτ).2
    obtain ⟨c, hc_pos, hc_avoid⟩ := exists_nat_combo_notMem_subspaces hspan_F Wset hWset_ne
    let C : ℕ := ∑ i ∈ F, c i
    have hC_pos_nat : 0 < C := by
      obtain ⟨i₀, hi₀⟩ := hF_ne
      exact lt_of_lt_of_le Nat.zero_lt_one
        (le_trans (hc_pos i₀ hi₀) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi₀))
    have hC_pos : 0 < (C : ℝ) := Nat.cast_pos.mpr hC_pos_nat
    let z : S → ℝ := ∑ i ∈ F, ((c i : ℝ) / (C : ℝ)) • aR i
    have hc_sum_one : ∑ i ∈ F, (c i : ℝ) / (C : ℝ) = 1 := by
      rw [← Finset.sum_div, ← Nat.cast_sum, div_self hC_pos.ne']
    have hΦz : (C : ℝ) • Φ_aff z = ∑ i ∈ F, (c i : ℝ) • v' i := by
      rw [affineMap_sum_smul_of_sum_eq_one Φ_aff hc_sum_one, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, mul_div_cancel₀ _ hC_pos.ne']
    have hψz : ψ z = 0 := by
      rw [affineMap_sum_smul_of_sum_eq_one ψ hc_sum_one]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2, smul_zero]
    let u₀ : I →₀ ℕ := ∑ i ∈ F, c i • Finsupp.single i 1
    let u_seq : ℕ → (I →₀ ℕ) := fun k ↦ (k + 1) • u₀ + Finsupp.single q 1
    choose w_seq hw_lin hw_le hw_sr using fun k : ℕ ↦
      exists_minimal_mem_stanleyReisner a m (u_seq k)
    let D_seq : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) * (C : ℝ) + 1
    let x_seq : ℕ → (S → ℝ) := fun k ↦
      ((((k + 1 : ℕ) : ℝ) * (C : ℝ)) / D_seq k) • z + (1 / D_seq k) • aR q
    have hu₀_deg : u₀.degree = C := by
      simp [u₀, C]
    have hu_seq_deg (k : ℕ) : ((u_seq k).degree : ℝ) = D_seq k := by
      have hd : (u_seq k).degree = (k + 1) * C + 1 := by
        simp [u_seq, hu₀_deg]
      rw [hd]
      dsimp [D_seq]
      push_cast
      ring
    have hq_mem_supp (k : ℕ) : q ∈ (w_seq k).support := by
      have hdeg_eq : (w_seq k).degree = (u_seq k).degree :=
        degree_eq_of_linearCombination_eq hw (hw_lin k)
      have huq_pos : 1 ≤ u_seq k q := by
        simp only [u_seq, add_apply, Finsupp.single_eq_same]
        exact Nat.le_add_left 1 _
      have hwq_pos : 1 ≤ w_seq k q :=
        le_trans huq_pos (le_apply_of_comapEquiv_degRevLex_le_max e hq_max hdeg_eq (hw_le k))
      exact Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hwq_pos)
    have hx_mem_conv (k : ℕ) :
        x_seq k ∈ convexHull ℝ (aR '' ((w_seq k).support : Set I)) := by
      have hDk_pos : 0 < D_seq k := by
        dsimp [D_seq]
        positivity
      have hw_deg_R : ∑ i ∈ (w_seq k).support, (w_seq k i : ℝ) / D_seq k = 1 := by
        rw [← Finset.sum_div]
        have hsum_w : ∑ i ∈ (w_seq k).support, (w_seq k i : ℝ) = D_seq k := by
          have hd1 := degree_eq_of_linearCombination_eq hw (hw_lin k)
          rw [← Nat.cast_sum, ← Finsupp.degree_apply, hd1, hu_seq_deg k]
        rw [hsum_w, div_self hDk_pos.ne']
      have hx_eq : x_seq k = ∑ i ∈ (w_seq k).support, ((w_seq k i : ℝ) / D_seq k) • aR i := by
        ext j
        simp only [x_seq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        have hcoord := sum_natCast_mul_coord_eq (hw_lin k) j
        have hlhs_w :
            ∑ i ∈ (w_seq k).support, (w_seq k i : ℝ) * aR i j =
              ∑ i : I, (w_seq k i : ℝ) * aR i j :=
          Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
            rw [Finsupp.notMem_support_iff.mp hi, Nat.cast_zero, zero_mul]
        have hrhs_u :
            ∑ i : I, (u_seq k i : ℝ) * aR i j =
              ((k + 1 : ℕ) : ℝ) * (C : ℝ) * z j + aR q j := by
          have hu₀_j : ∑ i : I, (u₀ i : ℝ) * aR i j = (C : ℝ) * z j := by
            have hu₀_app (i : I) : u₀ i = if i ∈ F then c i else 0 := by
              simp [u₀, sum_apply, Finsupp.single_apply]
            simp_rw [hu₀_app]
            have h2 : ∑ i ∈ F, ((if i ∈ F then c i else 0 : ℕ) : ℝ) * aR i j =
                ∑ i ∈ F, (c i : ℝ) * aR i j :=
              Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_left hi]
            calc
              ∑ i : I, ((if i ∈ F then c i else 0 : ℕ) : ℝ) * aR i j
                = ∑ i ∈ F, ((if i ∈ F then c i else 0 : ℕ) : ℝ) * aR i j :=
                    (Finset.sum_subset (Finset.subset_univ F) fun i _ hi ↦ by
                      rw [ite_eq_right hi, Nat.cast_zero, zero_mul]).symm
              _ = ∑ i ∈ F, (c i : ℝ) * aR i j := h2
              _ = (C : ℝ) * z j := by
                    simp only [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    rw [← mul_assoc, mul_div_cancel₀ _ hC_pos.ne']
          have hu_app (i : I) :
              (u_seq k i : ℝ) = ((k + 1 : ℕ) : ℝ) * (u₀ i : ℝ) +
                ((Finsupp.single q (1 : ℕ) i : ℕ) : ℝ) := by
            simp [u_seq, Nat.cast_add, Nat.cast_mul]
          simp_rw [hu_app, add_mul]
          rw [Finset.sum_add_distrib]
          congr 1
          · calc
              ∑ x : I, ((k + 1 : ℕ) : ℝ) * (u₀ x : ℝ) * aR x j
                = ((k + 1 : ℕ) : ℝ) * ∑ x : I, (u₀ x : ℝ) * aR x j := by
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun x _ ↦ mul_assoc _ _ _
              _ = ((k + 1 : ℕ) : ℝ) * (C : ℝ) * z j := by rw [hu₀_j, mul_assoc]
          · rw [Finset.sum_eq_single q]
            · simp
            · intro i _ hiq
              rw [Finsupp.single_eq_of_ne hiq, Nat.cast_zero, zero_mul]
            · intro hnot
              exact absurd (Finset.mem_univ q) hnot
        have hcomb :
            ∑ i ∈ (w_seq k).support, ((w_seq k i : ℝ) / D_seq k) * aR i j =
              (∑ i ∈ (w_seq k).support, (w_seq k i : ℝ) * aR i j) / D_seq k := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ ↦ div_mul_eq_mul_div _ _ _
        rw [hcomb, hlhs_w, hcoord, hrhs_u]
        field_simp [hDk_pos.ne']
      rw [hx_eq]
      exact (convex_convexHull ℝ _).sum_mem
        (fun i _ ↦ div_nonneg (Nat.cast_nonneg _) hDk_pos.le) hw_deg_R
        fun i hi ↦ subset_convexHull ℝ _ ⟨i, Finset.mem_coe.mpr hi, rfl⟩
    have hD_tendsto : Filter.Tendsto D_seq Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_add_const_right Filter.atTop 1 ?_
      refine Filter.Tendsto.atTop_mul_const hC_pos ?_
      exact (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
    have hinv_tendsto : Filter.Tendsto (fun k ↦ 1 / D_seq k) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hD_tendsto
    have hcoef1_tendsto :
        Filter.Tendsto (fun k ↦ (((k + 1 : ℕ) : ℝ) * (C : ℝ)) / D_seq k)
          Filter.atTop (nhds 1) := by
      have heq : (fun k ↦ (((k + 1 : ℕ) : ℝ) * (C : ℝ)) / D_seq k) =
          fun k ↦ (1 : ℝ) - 1 / D_seq k := by
        ext k
        have hDk_pos : 0 < D_seq k := by
          dsimp [D_seq]
          positivity
        dsimp [D_seq]
        field_simp [hDk_pos.ne']
        ring
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv_tendsto
      rw [sub_zero] at hsub
      rwa [heq]
    have hx_tendsto : Filter.Tendsto x_seq Filter.atTop (nhds z) := by
      rw [show z = (1 : ℝ) • z + (0 : ℝ) • aR q by simp]
      exact (hcoef1_tendsto.smul_const z).add (hinv_tendsto.smul_const (aR q))
    obtain ⟨σ, hσ_inf⟩ := Finite.exists_infinite_fiber fun k : ℕ ↦ (w_seq k).support
    let emb := Set.Infinite.natEmbedding _ (Set.infinite_coe_iff.mp hσ_inf)
    have hσ_eq (n : ℕ) : (w_seq (emb n).val).support = σ := (emb n).property
    have hσ_sr : (σ : Set I) ∈
        stanleyReisnerComplex (m.initialIdeal (TauCeti.toricIdeal ℂ a)) :=
      hσ_eq 0 ▸ hw_sr (emb 0).val
    have hq_σ : q ∈ σ := hσ_eq 0 ▸ hq_mem_supp (emb 0).val
    have hemb_inj : Function.Injective fun n : ℕ ↦ (emb n).val :=
      Subtype.val_injective.comp emb.injective
    have hz_conv_σ : z ∈ convexHull ℝ (aR '' (σ : Set I)) :=
      ((σ.finite_toSet.image aR).isClosed_convexHull ℝ).mem_of_tendsto
        (hx_tendsto.comp (tendsto_atTop_of_injective_nat hemb_inj))
        (Filter.Eventually.of_forall fun n ↦ by
          have hm := hx_mem_conv (emb n).val
          rwa [hσ_eq n] at hm)
    let τ : Finset I := σ ∩ F
    have hspan_τ : Submodule.span ℝ (v' '' (τ : Set I)) = ⊤ := by
      obtain ⟨κ, _, wt, pt, hwt_nn, hwt_sum, hpt_mem, hpt_eq⟩ :=
        mem_convexHull_iff_exists_fintype.mp hz_conv_σ
      have hψ_sum : ∑ r : κ, wt r * ψ (pt r) = 0 := by
        have h := affineMap_sum_smul_of_sum_eq_one ψ (s := Finset.univ) hwt_sum (u := pt)
        rw [hpt_eq, hψz] at h
        exact h.symm
      have hpt_nonneg : ∀ r : κ, 0 ≤ wt r * ψ (pt r) := fun r ↦ by
        obtain ⟨i, _, hpi⟩ := hpt_mem r
        rw [← hpi]
        exact mul_nonneg (hwt_nn r) (hψ_nonneg i)
      have hΦz_mem : Φ_aff z ∈ Submodule.span ℝ (v' '' (τ : Set I)) := by
        have hΦ_eq := affineMap_sum_smul_of_sum_eq_one Φ_aff (s := Finset.univ) hwt_sum (u := pt)
        rw [hpt_eq] at hΦ_eq
        rw [hΦ_eq]
        refine Submodule.sum_mem _ fun r _ ↦ ?_
        by_cases hwr : wt r = 0
        · rw [hwr, zero_smul]
          exact Submodule.zero_mem _
        · have hprod0 : wt r * ψ (pt r) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hpt_nonneg x).mp hψ_sum r
              (Finset.mem_univ r)
          have hψ0 : ψ (pt r) = 0 := (mul_eq_zero.mp hprod0).resolve_left hwr
          obtain ⟨i, hiσ, hpi⟩ := hpt_mem r
          have hiF : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpi ▸ hψ0⟩
          have hiτ : i ∈ τ := Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hiσ, hiF⟩
          rw [← hpi]
          exact Submodule.smul_mem _ (wt r)
            (Submodule.subset_span ⟨i, Finset.mem_coe.mpr hiτ, rfl⟩)
      have hc_mem : ∑ i ∈ F, (c i : ℝ) • v' i ∈ Submodule.span ℝ (v' '' (τ : Set I)) :=
        hΦz ▸ Submodule.smul_mem _ (C : ℝ) hΦz_mem
      by_contra hτ_ne_top
      have hτ_filt : τ ∈ Finset.univ.filter
          (fun s : Finset I ↦ Submodule.span ℝ (v' '' (s : Set I)) ≠ ⊤) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτ_ne_top⟩
      have hW_mem : Submodule.span ℝ (v' '' (τ : Set I)) ∈ Wset :=
        Finset.mem_image.mpr ⟨τ, hτ_filt, rfl⟩
      exact hc_avoid _ hW_mem hc_mem
    have hq_not_τ : q ∉ τ := fun hqτ ↦ hq_notF (Finset.mem_inter.mp hqτ).2
    have hp_span_R : aR p ∈ Submodule.span ℝ (aR '' ((insert q τ : Finset I) : Set I)) := by
      have hu_mem : v' p - (m₁ / hq_val) • v' q ∈ Submodule.span ℝ (v' '' (τ : Set I)) := by
        rw [hspan_τ]
        exact Submodule.mem_top
      rw [Submodule.mem_span_image_finset_iff_exists_fun] at hu_mem
      obtain ⟨lam, hlam⟩ := hu_mem
      have hy_i (i : τ) : v' i.val ⬝ᵥ y = 1 := by
        have hiF : i.val ∈ F := (Finset.mem_inter.mp i.property).2
        have h0 : ψ (aR i.val) = 0 := (Finset.mem_filter.mp hiF).2
        rw [hψ_apply] at h0
        change 1 - v' i.val ⬝ᵥ y = 0 at h0
        linarith
      have hy_p : v' p ⬝ᵥ y = 1 - m₁ := by
        have h0 := hψ_apply (aR p)
        change m₁ = 1 - v' p ⬝ᵥ y at h0
        linarith
      have hy_q : v' q ⬝ᵥ y = 1 - hq_val := by
        have h0 := hψ_apply (aR q)
        change hq_val = 1 - v' q ⬝ᵥ y at h0
        linarith
      have hlam_sum : ∑ i : τ, lam i = 1 - m₁ / hq_val := by
        have hdot := congrArg (fun u : Fin d → ℝ ↦ u ⬝ᵥ y) hlam
        simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, sub_dotProduct,
          hy_i, mul_one, hy_p, hy_q] at hdot
        rw [hdot]
        field_simp [hhq_pos.ne']
        ring
      let coef : I → ℝ := fun i ↦
        if i = q then m₁ / hq_val else if hi : i ∈ τ then lam ⟨i, hi⟩ else 0
      have hcoef_sum : ∑ i ∈ insert q τ, coef i = 1 := by
        rw [Finset.sum_insert hq_not_τ]
        have h1 : coef q = m₁ / hq_val := by simp [coef]
        have h2 : ∑ i ∈ τ, coef i = ∑ i : τ, lam i := by
          rw [← Finset.sum_attach τ]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hiq : i.val ≠ q := fun h ↦ hq_not_τ (h ▸ i.property)
          simp [coef, hiq, i.property]
        rw [h1, h2, hlam_sum]
        ring
      have hv'_eq : ∑ i ∈ insert q τ, coef i • v' i = v' p := by
        rw [Finset.sum_insert hq_not_τ]
        have h1 : coef q • v' q = (m₁ / hq_val) • v' q := by simp [coef]
        have h2 : ∑ i ∈ τ, coef i • v' i = ∑ i : τ, lam i • v' i.val := by
          rw [← Finset.sum_attach τ]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hiq : i.val ≠ q := fun h ↦ hq_not_τ (h ▸ i.property)
          simp [coef, hiq, i.property]
        rw [h1, h2, hlam, add_sub_cancel]
      have haR_eq : aR p = ∑ i ∈ insert q τ, coef i • aR i := by
        have hp_eq : aR p = Ψ (v' p) := (hΨ p).symm
        rw [hp_eq, ← hv'_eq, affineMap_sum_smul_of_sum_eq_one Ψ hcoef_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact congrArg (coef i • ·) (hΨ i)
      rw [haR_eq]
      exact Submodule.sum_mem _ fun i hi ↦
        Submodule.smul_mem _ (coef i)
          (Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩)
    obtain ⟨μ, hμ⟩ := exists_rat_linearCombination_of_mem_real_span (insert q τ) hp_span_R
    have hμ_sum_one : ∑ i ∈ insert q τ, (μ i : ℝ) = 1 := by
      have h1 : ∑ j : S, w j * aR p j =
          ∑ j : S, w j * ∑ i ∈ insert q τ, (μ i : ℝ) * aR i j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        have hj := congrArg (Rat.cast : ℚ → ℝ) (hμ j)
        simpa [aR, Rat.cast_sum, Rat.cast_mul] using hj
      rw [hw p] at h1
      have hrhs : ∑ j : S, w j * ∑ i ∈ insert q τ, (μ i : ℝ) * aR i j =
          ∑ i ∈ insert q τ, (μ i : ℝ) := by
        calc
          ∑ j : S, w j * ∑ i ∈ insert q τ, (μ i : ℝ) * aR i j
            = ∑ j : S, ∑ i ∈ insert q τ, (μ i : ℝ) * (w j * aR i j) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ = ∑ i ∈ insert q τ, (μ i : ℝ) * ∑ j : S, w j * aR i j := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
          _ = ∑ i ∈ insert q τ, (μ i : ℝ) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [hw i, mul_one]
      linarith
    have haR_μ : aR p = ∑ i ∈ insert q τ, (μ i : ℝ) • aR i := by
      ext j
      have hj := congrArg (Rat.cast : ℚ → ℝ) (hμ j)
      simpa [aR, Rat.cast_sum, Rat.cast_mul, Finset.sum_apply] using hj
    have hμq_eq : (μ q : ℝ) = m₁ / hq_val := by
      have hψ_eq : ψ (aR p) = ∑ i ∈ insert q τ, (μ i : ℝ) • ψ (aR i) := by
        conv_lhs => rw [haR_μ]
        exact affineMap_sum_smul_of_sum_eq_one ψ hμ_sum_one
      rw [Finset.sum_insert hq_not_τ] at hψ_eq
      have hτ0 : ∑ i ∈ τ, (μ i : ℝ) • ψ (aR i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [(Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2, smul_zero]
      rw [hτ0, add_zero, smul_eq_mul] at hψ_eq
      change m₁ = (μ q : ℝ) * hq_val at hψ_eq
      exact eq_div_of_mul_eq hhq_pos.ne' hψ_eq.symm
    have hμq_pos : 0 < μ q := by
      have hpos_R : (0 : ℝ) < (μ q : ℝ) := by
        rw [hμq_eq]
        exact div_pos hm₁_pos hhq_pos
      exact_mod_cast hpos_R
    let τ_neg : Finset I := τ.filter fun i ↦ ⌊μ i⌋ < 0
    let τ_pos : Finset I := τ.filter fun i ↦ 0 ≤ ⌊μ i⌋
    let D : ℕ := (μ q).den * ∏ i ∈ τ, (Int.fract (μ i)).den
    have hD_pos : 0 < D :=
      Nat.mul_pos (μ q).den_pos (Finset.prod_pos fun i _ ↦ (Int.fract (μ i)).den_pos)
    have hdvd_q : (μ q).den ∣ D := dvd_mul_right _ _
    have hdvd_τ (i : I) (hi : i ∈ τ) : (Int.fract (μ i)).den ∣ D :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _
    let k_q : ℕ := (μ q).num.toNat * (D / (μ q).den)
    let k_fr : I → ℕ := fun i ↦
      (Int.fract (μ i)).num.toNat * (D / (Int.fract (μ i)).den)
    let u_tilde : I →₀ ℕ :=
      Finsupp.single p 1 + ∑ i ∈ τ_neg, (-⌊μ i⌋).toNat • Finsupp.single i 1
    let w_rhs : I →₀ ℕ :=
      k_q • Finsupp.single q 1 +
        ∑ i ∈ τ, k_fr i • Finsupp.single i 1 +
        ∑ i ∈ τ_pos, (D * ⌊μ i⌋.toNat) • Finsupp.single i 1
    have hlin_Dw :
        Finsupp.linearCombination ℕ a (D • u_tilde) = Finsupp.linearCombination ℕ a w_rhs := by
      ext j
      apply Nat.cast_injective (R := ℚ)
      have hlhs :
          (((Finsupp.linearCombination ℕ a (D • u_tilde)) j : ℕ) : ℚ) =
            (D : ℚ) * ((a p j : ℕ) : ℚ) +
              ∑ i ∈ τ_neg, (D : ℚ) * ((-⌊μ i⌋ : ℤ) : ℚ) * ((a i j : ℕ) : ℚ) := by
        simp only [u_tilde, smul_add, Finset.smul_sum, smul_smul, map_add, map_sum,
          map_nsmul, Finsupp.linearCombination_single, one_smul, FunLike.coe_add,
          FunLike.coe_smul, Pi.add_apply, sum_apply,
          Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hneg : 0 ≤ -⌊μ i⌋ := by
          have hlt := (Finset.mem_filter.mp hi).2
          omega
        have htoNat : (((-⌊μ i⌋).toNat : ℕ) : ℚ) = ((-⌊μ i⌋ : ℤ) : ℚ) := by
          exact_mod_cast Int.toNat_of_nonneg hneg
        rw [htoNat, mul_assoc]
      have hrhs :
          (((Finsupp.linearCombination ℕ a w_rhs) j : ℕ) : ℚ) =
            (D : ℚ) * μ q * ((a q j : ℕ) : ℚ) +
              ∑ i ∈ τ, (D : ℚ) * Int.fract (μ i) * ((a i j : ℕ) : ℚ) +
              ∑ i ∈ τ_pos, (D : ℚ) * (⌊μ i⌋ : ℚ) * ((a i j : ℕ) : ℚ) := by
        simp only [w_rhs, map_add, map_sum, map_nsmul, Finsupp.linearCombination_single,
          one_smul, FunLike.coe_add, FunLike.coe_smul,
          Pi.add_apply, sum_apply, Pi.smul_apply, smul_eq_mul,
          Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
        congr 1
        · congr 1
          · rw [show (k_q : ℚ) = (D : ℚ) * μ q from
              natScale_rat_cast_eq hμq_pos.le hdvd_q]
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [show (k_fr i : ℚ) = (D : ℚ) * Int.fract (μ i) from
              natScale_rat_cast_eq (Int.fract_nonneg _) (hdvd_τ i hi)]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hnn : 0 ≤ ⌊μ i⌋ := (Finset.mem_filter.mp hi).2
          have htoNat : ((⌊μ i⌋.toNat : ℕ) : ℚ) = (⌊μ i⌋ : ℚ) := by
            exact_mod_cast Int.toNat_of_nonneg hnn
          rw [htoNat, mul_assoc]
      rw [hlhs, hrhs]
      have hsplit_floor :
          ∑ i ∈ τ_pos, (D : ℚ) * (⌊μ i⌋ : ℚ) * ((a i j : ℕ) : ℚ) -
            ∑ i ∈ τ_neg, (D : ℚ) * ((-⌊μ i⌋ : ℤ) : ℚ) * ((a i j : ℕ) : ℚ) =
            ∑ i ∈ τ, (D : ℚ) * (⌊μ i⌋ : ℚ) * ((a i j : ℕ) : ℚ) := by
        have hpart : τ = τ_pos ∪ τ_neg := by
          ext i
          simp only [τ_pos, τ_neg, Finset.mem_union, Finset.mem_filter]
          exact ⟨fun hi ↦ by
            rcases lt_or_ge ⌊μ i⌋ 0 with h | h
            · exact Or.inr ⟨hi, h⟩
            · exact Or.inl ⟨hi, h⟩, fun h ↦ h.elim And.left And.left⟩
        have hdisj : Disjoint τ_pos τ_neg := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
          have ha1 := (Finset.mem_filter.mp h1).2
          have ha2 := (Finset.mem_filter.mp h2).2
          omega
        conv_rhs => rw [hpart, Finset.sum_union hdisj]
        have hneg_sum :
            -∑ i ∈ τ_neg, (D : ℚ) * ((-⌊μ i⌋ : ℤ) : ℚ) * ((a i j : ℕ) : ℚ) =
              ∑ i ∈ τ_neg, (D : ℚ) * (⌊μ i⌋ : ℚ) * ((a i j : ℕ) : ℚ) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          push_cast
          ring
        linarith
      have hτ_comb :
          ∑ i ∈ τ, (D : ℚ) * Int.fract (μ i) * ((a i j : ℕ) : ℚ) +
            ∑ i ∈ τ, (D : ℚ) * (⌊μ i⌋ : ℚ) * ((a i j : ℕ) : ℚ) =
            (D : ℚ) * ∑ i ∈ τ, μ i * ((a i j : ℕ) : ℚ) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfl := Int.floor_add_fract (μ i)
        calc
          (D : ℚ) * Int.fract (μ i) * ((a i j : ℕ) : ℚ) +
              (D : ℚ) * (⌊μ i⌋ : ℚ) * ((a i j : ℕ) : ℚ)
            = (D : ℚ) * ((⌊μ i⌋ : ℚ) + Int.fract (μ i)) * ((a i j : ℕ) : ℚ) := by ring
          _ = (D : ℚ) * (μ i * ((a i j : ℕ) : ℚ)) := by rw [hfl, mul_assoc]
      have hμ_ins := hμ j
      rw [Finset.sum_insert hq_not_τ] at hμ_ins
      have hmul_D :
          (D : ℚ) * ((a p j : ℕ) : ℚ) =
            (D : ℚ) * μ q * ((a q j : ℕ) : ℚ) +
              (D : ℚ) * ∑ i ∈ τ, μ i * ((a i j : ℕ) : ℚ) := by
        rw [hμ_ins, mul_add, mul_assoc]
      linarith
    have hDu_q : (D • u_tilde) q = 0 := by
      simp only [u_tilde, FunLike.coe_smul, FunLike.coe_add,
        Pi.smul_apply, Pi.add_apply, sum_apply, smul_eq_mul,
        Finsupp.single_eq_of_ne hpq.symm, zero_add]
      have h0 : ∑ i ∈ τ_neg, (-⌊μ i⌋).toNat * Finsupp.single i 1 q = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hiτ : i ∈ τ := (Finset.mem_filter.mp hi).1
          have hiq : i ≠ q := fun h ↦ hq_not_τ (h ▸ hiτ)
          rw [Finsupp.single_eq_of_ne hiq.symm, mul_zero]
      rw [h0, mul_zero]
    have hw_q_pos : (D • u_tilde) q < w_rhs q := by
      rw [hDu_q]
      have hkq_pos : 1 ≤ k_q := natScale_rat_pos hμq_pos hD_pos hdvd_q
      simp only [w_rhs, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Finsupp.single_eq_same, mul_one]
      omega
    have hw_lt_Du : w_rhs ≺[m] D • u_tilde :=
      comapEquiv_degRevLex_lt_of_max e hq_max
        (degree_eq_of_linearCombination_eq hw hlin_Dw) hw_q_pos
    have hDu_mem : monomial (D • u_tilde) (1 : ℂ) ∈ m.initialIdeal (TauCeti.toricIdeal ℂ a) :=
      leadingTerm_monomial_sub_monomial (R := ℂ) m hw_lt_Du ▸
        MonomialOrder.leadingTerm_mem_initialIdeal
          (TauCeti.monomial_sub_monomial_mem_toricIdeal hlin_Dw)
    have hDu_supp_sub : (D • u_tilde).support ⊆ insert p τ_neg := by
      intro i hi
      have hne0 : (D • u_tilde) i ≠ 0 := Finsupp.mem_support_iff.mp hi
      by_contra hnot
      have hip : i ≠ p := fun h ↦ hnot (h ▸ Finset.mem_insert_self p τ_neg)
      have hi_not_neg : i ∉ τ_neg := fun h ↦ hnot (Finset.mem_insert_of_mem h)
      have hzero : (D • u_tilde) i = 0 := by
        simp only [u_tilde, FunLike.coe_smul, FunLike.coe_add,
          Pi.smul_apply, Pi.add_apply, sum_apply, smul_eq_mul,
          Finsupp.single_eq_of_ne hip, zero_add]
        have hs0 : ∑ x ∈ τ_neg, (-⌊μ x⌋).toNat * Finsupp.single x 1 i = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            have hxi : x ≠ i := fun h ↦ hi_not_neg (h ▸ hx)
            rw [Finsupp.single_eq_of_ne hxi.symm, mul_zero]
        rw [hs0, mul_zero]
      exact hne0 hzero
    have hsf_Du : squarefreeMonomial ℂ (D • u_tilde).support ∈
        m.initialIdeal (TauCeti.toricIdeal ℂ a) :=
      squarefreeMonomial_support_mem_of_isSquarefree hm_sq hDu_mem
    obtain ⟨q_div, hq_div⟩ := squarefreeMonomial_dvd_of_subset ℂ hDu_supp_sub
    have hsf_ins : squarefreeMonomial ℂ (insert p τ_neg) ∈
        m.initialIdeal (TauCeti.toricIdeal ℂ a) :=
      hq_div ▸ Ideal.mul_mem_right q_div _ hsf_Du
    rw [squarefreeMonomial_eq_monomial] at hsf_ins
    obtain ⟨α, β, hβ_le, hαβ_lin, hαβ_lt⟩ :=
      exists_lt_of_monomial_mem_initialIdeal_toric hsf_ins
    have hp_not_τneg : p ∉ τ_neg := fun hpτ ↦
      hp_notF (Finset.mem_inter.mp (Finset.mem_filter.mp hpτ).1).2
    have hβ_bound (i : I) :
        (∑ x ∈ insert p τ_neg, Finsupp.single x (1 : ℕ)) i =
          if i ∈ insert p τ_neg then 1 else 0 := by
      simp [sum_apply, Finsupp.single_apply]
    have hβp_le1 : β p ≤ 1 := by
      have h := hβ_le p
      simpa [hβ_bound p] using h
    have hβ_out (i : I) (hi : i ∉ insert p τ_neg) : β i = 0 := by
      have h := hβ_le i
      rw [hβ_bound i, ite_eq_right hi] at h
      exact Nat.eq_zero_of_le_zero h
    have hsum_α_ψ : ∑ i : I, (α i : ℝ) * ψ (aR i) = (β p : ℝ) * m₁ := by
      rw [sum_affineMap_eq_of_linearCombination_eq hw ψ hαβ_lin]
      have hsplit : ∑ i : I, (β i : ℝ) * ψ (aR i) =
          ∑ i ∈ insert p τ_neg, (β i : ℝ) * ψ (aR i) :=
        (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
          rw [hβ_out i hi, Nat.cast_zero, zero_mul]).symm
      rw [hsplit, Finset.sum_insert hp_not_τneg]
      have hτ0 : ∑ i ∈ τ_neg, (β i : ℝ) * ψ (aR i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hiF : i ∈ F := (Finset.mem_inter.mp (Finset.mem_filter.mp hi).1).2
          rw [(Finset.mem_filter.mp hiF).2, mul_zero]
      rw [hτ0, add_zero]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hβp_le1 with hβp0 | hβp1
    · have hβ_sub_σ : (β.support : Set I) ⊆ (σ : Set I) := by
        intro i hi
        have hbi : β i ≠ 0 := Finsupp.mem_support_iff.mp hi
        have hins : i ∈ insert p τ_neg := by
          by_contra hnot
          exact hbi (hβ_out i hnot)
        rcases Finset.mem_insert.mp hins with rfl | hi_neg
        · exact absurd hβp0 hbi
        · exact Finset.mem_coe.mpr (Finset.mem_inter.mp (Finset.mem_filter.mp hi_neg).1).1
      exact not_lt_of_support_subset_stanleyReisner hm_sq hσ_sr hβ_sub_σ hαβ_lin hαβ_lt
    · rw [hβp1, Nat.cast_one, one_mul] at hsum_α_ψ
      let S_pos : Finset I := Finset.univ.filter fun i : I ↦ i ∉ F ∧ α i ≠ 0
      have hS_pos_ne : S_pos.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        have h0 : ∑ i : I, (α i : ℝ) * ψ (aR i) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            by_cases hiF : i ∈ F
            · rw [(Finset.mem_filter.mp hiF).2, mul_zero]
            · by_cases hαi : α i = 0
              · rw [hαi, Nat.cast_zero, zero_mul]
              · have hmem : i ∈ S_pos :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiF, hαi⟩
                rw [hemp] at hmem
                exact False.elim (Finset.notMem_empty i hmem)
        linarith
      obtain ⟨p', hp'_mem⟩ := hS_pos_ne
      obtain ⟨_, hp'_notF, hp'_α_ne0⟩ := Finset.mem_filter.mp hp'_mem
      have hp'_ge1 : 1 ≤ α p' := Nat.pos_of_ne_zero hp'_α_ne0
      have hp'_ψ_ge : m₁ ≤ ψ (aR p') :=
        hp_min p' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p', hp'_notF⟩)
      have hall_other0 : ∀ x : I, x ∉ F → x ≠ p' → α x = 0 := by
        intro x hx_notF hxp'
        by_contra hx_ne0
        have hx_ge1 : 1 ≤ α x := Nat.pos_of_ne_zero hx_ne0
        have hx_ψ_ge : m₁ ≤ ψ (aR x) :=
          hp_min x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_notF⟩)
        have hpair_sub := Finset.sum_le_sum_of_subset_of_nonneg (s := ({p', x} : Finset I))
          (t := Finset.univ) (f := fun i : I ↦ (α i : ℝ) * ψ (aR i))
          (Finset.subset_univ _) fun i _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hψ_nonneg i)
        rw [Finset.sum_pair hxp'.symm] at hpair_sub
        have h1 : m₁ ≤ (α p' : ℝ) * ψ (aR p') := by
          calc
            m₁ = 1 * m₁ := (one_mul m₁).symm
            _ ≤ (α p' : ℝ) * ψ (aR p') :=
              mul_le_mul (by exact_mod_cast hp'_ge1) hp'_ψ_ge hm₁_pos.le (Nat.cast_nonneg _)
        have h2 : m₁ ≤ (α x : ℝ) * ψ (aR x) := by
          calc
            m₁ = 1 * m₁ := (one_mul m₁).symm
            _ ≤ (α x : ℝ) * ψ (aR x) :=
              mul_le_mul (by exact_mod_cast hx_ge1) hx_ψ_ge hm₁_pos.le (Nat.cast_nonneg _)
        linarith
      have hα_p'_eq1 : α p' = 1 := by
        by_contra hne1
        have hge2 : 2 ≤ α p' := by omega
        have hsingle : (α p' : ℝ) * ψ (aR p') ≤ ∑ i : I, (α i : ℝ) * ψ (aR i) :=
          Finset.single_le_sum (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hψ_nonneg i))
            (Finset.mem_univ p')
        have h2m : 2 * m₁ ≤ (α p' : ℝ) * ψ (aR p') :=
          mul_le_mul (by exact_mod_cast hge2) hp'_ψ_ge hm₁_pos.le (by positivity)
        linarith
      have hψ_p'_eq : ψ (aR p') = m₁ := by
        have hsingle : (α p' : ℝ) * ψ (aR p') ≤ ∑ i : I, (α i : ℝ) * ψ (aR i) :=
          Finset.single_le_sum (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hψ_nonneg i))
            (Finset.mem_univ p')
        rw [hα_p'_eq1, Nat.cast_one, one_mul, hsum_α_ψ] at hsingle
        exact le_antisymm hsingle hp'_ψ_ge
      have hp'q : p' ≠ q := fun h ↦ by
        subst h
        exact hm₁_lt_hq.ne hψ_p'_eq.symm
      have hαq0 : α q = 0 := hall_other0 q hq_notF hp'q.symm
      have hβq0 : β q = 0 := hβ_out q fun hq_ins ↦ by
        rcases Finset.mem_insert.mp hq_ins with hqp | hq_neg
        · exact hpq hqp.symm
        · exact hq_not_τ (Finset.mem_filter.mp hq_neg).1
      by_cases hp'p : p' = p
      · have hα_p_eq1 : α p = 1 := hp'p ▸ hα_p'_eq1
        have hsp_α : Finsupp.single p 1 ≤ α := fun i ↦ by
          by_cases hip : i = p
          · rw [hip, Finsupp.single_eq_same, hα_p_eq1]
          · rw [Finsupp.single_eq_of_ne hip]
            exact Nat.zero_le _
        have hsp_β : Finsupp.single p 1 ≤ β := fun i ↦ by
          by_cases hip : i = p
          · rw [hip, Finsupp.single_eq_same, hβp1]
          · rw [Finsupp.single_eq_of_ne hip]
            exact Nat.zero_le _
        obtain ⟨α₀, hα₀⟩ := le_iff_exists_add.mp hsp_α
        obtain ⟨β₀, hβ₀⟩ := le_iff_exists_add.mp hsp_β
        have hlin₀ : Finsupp.linearCombination ℕ a α₀ = Finsupp.linearCombination ℕ a β₀ := by
          have h := hαβ_lin
          rw [hα₀, hβ₀, map_add, map_add] at h
          exact add_left_cancel h
        have hlt₀ : α₀ ≺[m] β₀ := by
          have h : m.toSyn α < m.toSyn β := hαβ_lt
          rw [hα₀, hβ₀, map_add, map_add] at h
          exact lt_of_add_lt_add_left h
        have hβ₀_p : β₀ p = 0 := by
          have h := congrArg (fun f : I →₀ ℕ ↦ f p) hβ₀
          simp only [add_apply, Finsupp.single_eq_same] at h
          omega
        have hβ₀_sub_σ : (β₀.support : Set I) ⊆ (σ : Set I) := by
          intro i hi
          have hbi : β₀ i ≠ 0 := Finsupp.mem_support_iff.mp hi
          have hip : i ≠ p := fun h ↦ hbi (h ▸ hβ₀_p)
          have hβi_ne : β i ≠ 0 := by
            rw [hβ₀, add_apply, Finsupp.single_eq_of_ne hip, zero_add]
            exact hbi
          have hins : i ∈ insert p τ_neg := by
            by_contra hnot
            exact hβi_ne (hβ_out i hnot)
          rcases Finset.mem_insert.mp hins with h_eq | hi_neg
          · exact absurd h_eq hip
          · exact Finset.mem_coe.mpr (Finset.mem_inter.mp (Finset.mem_filter.mp hi_neg).1).1
        exact not_lt_of_support_subset_stanleyReisner hm_sq hσ_sr hβ₀_sub_σ hlin₀ hlt₀
      · have hαp0 : α p = 0 := hall_other0 p hp_notF (Ne.symm hp'p)
        have hαp_lt_βp : α p < β p := by
          rw [hαp0, hβp1]
          exact Nat.zero_lt_one
        have hαq_eq_βq : α q = β q := by
          rw [hαq0, hβq0]
        have hβ_lt_α : β ≺[m] α :=
          comapEquiv_degRevLex_lt_of_penultimate e hp_pen
            (degree_eq_of_linearCombination_eq hw hαβ_lin)
            hαq_eq_βq hαp_lt_βp
        exact lt_asymm hαβ_lt hβ_lt_α
  · rw [Finset.not_nonempty_iff_eq_empty] at hNF
    refine ⟨0, fun i ↦ Or.inl ?_⟩
    have hiF : i ∈ F := by
      by_contra hnotF
      have hmem : i ∈ Finset.univ \ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnotF⟩
      rw [hNF] at hmem
      exact Finset.notMem_empty i hmem
    exact (Finset.mem_filter.mp hiF).2

/-! ### 3. Polar bipolarity and Sturmfels–Sullivant 2-levelness synthesis -/

/-- **Sturmfels–Sullivant 2-levelness theorem**: an injective finite lattice-point configuration
`a : I → (S →₀ ℕ)` lying in a hyperplane `∑ j, w j * a i j = 1` whose graded reverse-lexicographic
initial ideals of `TauCeti.toricIdeal ℂ a` are all squarefree monomial ideals has a 2-level real
point set. -/
theorem isTwoLevel_of_forall_revlex_squarefree
    {I S : Type*} [Fintype I] [Fintype S]
    {a : I → (S →₀ ℕ)} (hinj : Function.Injective a)
    (hw : ∃ w : S → ℝ, ∀ i : I, ∑ j : S, w j * ((a i j : ℕ) : ℝ) = 1)
    (hsq : ∀ e : I ≃ Fin (Fintype.card I),
      _root_.MvPolynomial.IsSquarefreeMonomialIdeal
        ((TauCeti.MonomialOrder.degRevLex.comapEquiv e).initialIdeal (TauCeti.toricIdeal ℂ a))) :
    Optimization.SumOfSquares.IsTwoLevel (Set.range fun i j ↦ ((a i j : ℕ) : ℝ)) := by
  classical
  let aR : I → (S → ℝ) := fun i j ↦ ((a i j : ℕ) : ℝ)
  have haR_inj : Function.Injective aR := fun i₁ i₂ h ↦
    hinj (Finsupp.ext fun j ↦ Nat.cast_injective (congrFun h j))
  let pts : Finset (S → ℝ) := Finset.univ.map ⟨aR, haR_inj⟩
  let V : Set (S → ℝ) := Set.range aR
  have hpts_coe : (pts : Set (S → ℝ)) = V := by
    ext x
    simp [pts, V]
  by_cases hI : Nonempty I
  · obtain ⟨i₀⟩ := hI
    obtain ⟨w, hw_sum⟩ := hw
    let E₀ : Submodule ℝ (S → ℝ) := vectorSpan ℝ V
    have hE₀_dir : (affineSpan ℝ V).direction = E₀ := direction_affineSpan ℝ V
    let d : ℕ := Module.finrank ℝ E₀
    by_cases hd0 : d = 0
    · have hV_sing : V = {aR i₀} := Set.Subset.antisymm (fun x hx ↦ by
        have hdiff : x - aR i₀ ∈ E₀ := vsub_mem_vectorSpan ℝ hx ⟨i₀, rfl⟩
        rwa [Submodule.finrank_eq_zero.mp hd0, Submodule.mem_bot, sub_eq_zero] at hdiff)
        (Set.singleton_subset_iff.mpr ⟨i₀, rfl⟩)
      change Optimization.SumOfSquares.IsTwoLevel V
      rw [hV_sing]
      exact isTwoLevel_singleton (aR i₀)
    · have : NeZero d := ⟨hd0⟩
      have hpts_ne : pts.Nonempty := ⟨aR i₀, Finset.mem_coe.mp (hpts_coe.symm ▸ ⟨i₀, rfl⟩)⟩
      let v_avg : S → ℝ := pts.centroid ℝ id
      have hv_avg_conv : v_avg ∈ convexHull ℝ V := hpts_coe ▸ pts.centroid_mem_convexHull hpts_ne
      have hv_avg_span : v_avg ∈ affineSpan ℝ V := convexHull_subset_affineSpan V hv_avg_conv
      obtain ⟨F_compl, hcompl⟩ := E₀.exists_isCompl
      let pE₀ := E₀.projectionOnto F_compl hcompl
      let e₀ := (Module.finBasis ℝ E₀).equivFun
      let Φ : (S → ℝ) →ₗ[ℝ] (Fin d → ℝ) := e₀.toLinearMap.comp pE₀
      have hΦ_E₀ (y : S → ℝ) (hy : y ∈ E₀) : Φ y = e₀ ⟨y, hy⟩ :=
        congrArg e₀ (E₀.projectionOnto_apply_of_mem_left hcompl hy)
      have hv_sub_E₀ : ∀ v ∈ V, v - v_avg ∈ E₀ := fun v hv ↦
        hE₀_dir ▸ AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ V hv) hv_avg_span
      let f_aff : (S → ℝ) → (Fin d → ℝ) := fun v ↦ Φ (v - v_avg)
      let Φ_aff : (S → ℝ) →ᵃ[ℝ] (Fin d → ℝ) :=
        { toFun := f_aff
          linear := Φ
          map_vadd' := fun v p ↦ by
            rw [vadd_eq_add, vadd_eq_add]
            simp only [f_aff, add_sub_assoc, map_add] }
      let V' : Finset (Fin d → ℝ) := pts.image f_aff
      have hV'_img : (V' : Set (Fin d → ℝ)) = Φ_aff '' V := by
        rw [← hpts_coe]
        simp [V', Φ_aff]
      have hspan_top : affineSpan ℝ (Φ_aff '' V) = ⊤ := by
        have hΦ_mem : ∀ y ∈ E₀, Φ y ∈ vectorSpan ℝ (Φ_aff '' V) := fun y hy ↦ by
          dsimp [E₀] at hy
          rw [vectorSpan_def] at hy
          induction hy using Submodule.span_induction with
          | mem _ hz =>
            obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := hz
            rw [← show Φ_aff v₁ -ᵥ Φ_aff v₂ = Φ (v₁ -ᵥ v₂) by
              simp only [Φ_aff, f_aff, vsub_eq_sub, ← map_sub, AffineMap.coe_mk,
                sub_sub_sub_cancel_right]]
            exact Submodule.subset_span ⟨Φ_aff v₁, ⟨v₁, hv₁, rfl⟩, Φ_aff v₂, ⟨v₂, hv₂, rfl⟩, rfl⟩
          | zero => simpa only [map_zero] using Submodule.zero_mem _
          | add _ _ _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
          | smul c _ _ hx => simpa only [map_smul] using Submodule.smul_mem _ c hx
        have h0_aff : (0 : Fin d → ℝ) ∈ affineSpan ℝ (Φ_aff '' V) :=
          convexHull_subset_affineSpan _ (by
            rw [← Φ_aff.image_convexHull]
            exact ⟨v_avg, hv_avg_conv, by simp [Φ_aff, f_aff]⟩)
        rw [eq_top_iff]
        intro u _
        have hu_dir : u ∈ (affineSpan ℝ (Φ_aff '' V)).direction := by
          rw [direction_affineSpan]
          have hy := hΦ_mem (e₀.symm u).val (e₀.symm u).property
          rwa [hΦ_E₀ _ (e₀.symm u).property, e₀.apply_symm_apply] at hy
        simpa only [vadd_eq_add, add_zero] using
          AffineSubspace.vadd_mem_of_mem_direction hu_dir h0_aff
      have h0_int : (0 : Fin d → ℝ) ∈ interior (convexHull ℝ (V' : Set (Fin d → ℝ))) := by
        obtain ⟨z₀, hz₀⟩ := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
          (hV'_img ▸ hspan_top)
        have hz₀' : z₀ ∈ Φ_aff '' convexHull ℝ (pts : Set (S → ℝ)) := by
          rw [Φ_aff.image_convexHull, hpts_coe, ← hV'_img]
          exact interior_subset hz₀
        obtain ⟨p, hp_conv, rfl⟩ := hz₀'
        obtain ⟨ε, hε, hq⟩ := pts.exists_lineMap_centroid_mem_convexHull
          (convexHull_subset_affineSpan _ hp_conv)
        have hy_mem : (-ε) • Φ_aff p ∈ convexHull ℝ (V' : Set (Fin d → ℝ)) := by
          rw [hV'_img, ← hpts_coe, ← Φ_aff.image_convexHull]
          refine ⟨AffineMap.lineMap p v_avg (1 + ε), hq, ?_⟩
          rw [Φ_aff.apply_lineMap, show Φ_aff v_avg = 0 by simp [Φ_aff, f_aff],
            AffineMap.lineMap_apply_module']
          module
        have h0_eq : (ε / (1 + ε)) • Φ_aff p + (1 / (1 + ε)) • ((-ε) • Φ_aff p) = 0 := by
          have h1e : (1 : ℝ) + ε ≠ 0 := by linarith
          have hsum0 : ε / (1 + ε) + 1 / (1 + ε) * -ε = 0 := by
            field_simp [h1e]
            ring
          rw [smul_smul, ← add_smul, hsum0, zero_smul]
        have h1e : (1 : ℝ) + ε ≠ 0 := by linarith
        have hsum1 : ε / (1 + ε) + 1 / (1 + ε) = 1 := by
          field_simp [h1e]
          ring
        exact h0_eq ▸ (convex_convexHull ℝ _).combo_interior_self_mem_interior hz₀ hy_mem
          (by positivity) (by positivity) hsum1
      obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
      let A_mat : Matrix V' (Fin d) ℝ := Matrix.of fun v' k ↦ v'.val k
      let b_vec : V' → ℝ := fun _ ↦ 1
      let Q : Set (Fin d → ℝ) := A_mat.halfspacePolyhedron b_vec
      have hQ_mem (y : Fin d → ℝ) : y ∈ Q ↔ ∀ v' : V', v'.val ⬝ᵥ y ≤ 1 := by
        simp [Q, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Matrix.mulVec, A_mat, b_vec]
      have hQ_compact : IsCompact Q := by
        refine (isCompact_closedBall (0 : Fin d → ℝ) (ε / 2)⁻¹).of_isClosed_subset
          (A_mat.isClosed_halfspacePolyhedron b_vec) fun y hy ↦ ?_
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
        intro k
        have hconv_sub := convexHull_min (fun v' hv' ↦ (hQ_mem y).mp hy ⟨v', hv'⟩)
          (convex_dotProduct_le y 1)
        have hpm (s : ℝ) (hs : |s| ≤ 1) : ((s * (ε / 2)) • Pi.single k (1 : ℝ)) ⬝ᵥ y ≤ 1 :=
          hconv_sub (hε_ball (Metric.mem_ball.mpr (by
            rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_mul,
              abs_of_pos (half_pos hε_pos), Pi.norm_single, norm_one, mul_one]
            exact (mul_le_of_le_one_left (half_pos hε_pos).le hs).trans_lt (half_lt_self hε_pos))))
        have hpos1 := hpm 1 (by norm_num)
        have hneg1 := hpm (-1) (by norm_num)
        simp only [one_mul, neg_mul, smul_dotProduct, smul_eq_mul,
          single_dotProduct] at hpos1 hneg1
        have hmul : |(ε / 2) * y k| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [abs_mul, abs_of_pos (half_pos hε_pos)] at hmul
        simpa only [Real.norm_eq_abs, ← one_div] using (le_div_iff₀' (half_pos hε_pos)).mpr hmul
      let E_Q : Set (Fin d → ℝ) := Q.extremePoints ℝ
      let act : E_Q → Finset V' := fun y ↦
        Finset.univ.filter fun v' ↦ (A_mat *ᵥ y.val) v' = b_vec v'
      have hact_inj : Function.Injective act := fun y₁ y₂ hact ↦ by
        have hzero (v' : V') (hv' : (A_mat *ᵥ y₁.val) v' = b_vec v') :
            (A_mat *ᵥ (y₁.val - y₂.val)) v' = 0 := by
          have hv2 : v' ∈ act y₂ := hact ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v', hv'⟩
          rw [Matrix.mulVec_sub, Pi.sub_apply, hv', (Finset.mem_filter.mp hv2).2, sub_self]
        exact Subtype.ext (sub_eq_zero.mp
          ((Matrix.mem_extremePoints_halfspacePolyhedron_iff.mp y₁.property).2
            (y₁.val - y₂.val) hzero))
      have hEQ_fin : E_Q.Finite := Set.finite_coe_iff.mp (Finite.of_injective act hact_inj)
      let _ : Fintype E_Q := hEQ_fin.fintype
      have hEQ_eq : convexHull ℝ E_Q = Q := by
        rw [← (hEQ_fin.isClosed_convexHull ℝ).closure_eq]
        exact closure_convexHull_extremePoints hQ_compact (A_mat.convex_halfspacePolyhedron b_vec)
      have hbipolar :
          convexHull ℝ (V' : Set (Fin d → ℝ)) = {u : Fin d → ℝ | ∀ y ∈ E_Q, u ⬝ᵥ y ≤ 1} := by
        refine Set.Subset.antisymm (fun u hu y hy ↦ convexHull_min (fun v' hv' ↦ (hQ_mem y).mp
          (extremePoints_subset hy) ⟨v', hv'⟩) (convex_dotProduct_le y 1) hu) (fun u hu ↦ ?_)
        by_contra hu_not
        obtain ⟨L, s, hLs, hLu⟩ := geometric_hahn_banach_closed_point
          (convex_convexHull ℝ (V' : Set (Fin d → ℝ)))
          (V'.finite_toSet.isClosed_convexHull ℝ) hu_not
        have hs_pos : 0 < s := by
          simpa only [map_zero] using hLs 0 (interior_subset h0_int)
        let y : Fin d → ℝ := fun k ↦ s⁻¹ * L (Pi.single k 1)
        have hy_dot (x : Fin d → ℝ) : x ⬝ᵥ y = s⁻¹ * L x := by
          have hx : x = ∑ k : Fin d, x k • Pi.single k (1 : ℝ) := by
            ext k
            simp [Pi.single_apply]
          conv_rhs => rw [hx, map_sum]
          simp only [dotProduct, y, map_smul, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        have hyQ : y ∈ Q := (hQ_mem y).mpr fun v' ↦ by
          rw [hy_dot]
          exact (inv_mul_le_one₀ hs_pos).mpr (hLs v'.val (subset_convexHull ℝ _ v'.property)).le
        have hconv_u : convexHull ℝ E_Q ⊆ {z : Fin d → ℝ | u ⬝ᵥ z ≤ 1} := convexHull_min
          (fun z hz ↦ hu z hz) (by simpa only [dotProduct_comm] using convex_dotProduct_le u 1)
        have hy_le : u ⬝ᵥ y ≤ 1 := hconv_u (hEQ_eq ▸ hyQ)
        rw [hy_dot] at hy_le
        have h1 : 1 < s⁻¹ * L u := (one_lt_inv_mul₀ hs_pos).mpr hLu
        linarith
      let Ψ : (Fin d → ℝ) →ᵃ[ℝ] (S → ℝ) :=
        { toFun := fun u ↦ v_avg + (e₀.symm u).val
          linear := E₀.subtype.comp e₀.symm.toLinearMap
          map_vadd' := fun v p ↦ by
            simp only [vadd_eq_add, map_add, Submodule.coe_add, LinearMap.comp_apply,
              LinearEquiv.coe_toLinearMap, Submodule.coe_subtype]
            ring }
      have hΨ_inv (x : S → ℝ) (hx : x - v_avg ∈ E₀) : Ψ (Φ_aff x) = x := by
        change v_avg + (e₀.symm (Φ (x - v_avg))).val = x
        rw [hΦ_E₀ _ hx, e₀.symm_apply_apply]
        ring
      let ψ (y : E_Q) : (S → ℝ) →ᵃ[ℝ] ℝ :=
        { toFun := fun x ↦ 1 - Φ_aff x ⬝ᵥ y.val
          linear :=
            { toFun := fun v ↦ -(Φ v ⬝ᵥ y.val)
              map_add' := fun u v ↦ by
                simp only [map_add, add_dotProduct]
                ring
              map_smul' := fun c u ↦ by
                simp only [map_smul, smul_dotProduct, smul_eq_mul, RingHom.id_apply]
                ring }
          map_vadd' := fun v p ↦ by
            rw [vadd_eq_add, vadd_eq_add]
            simp only [Φ_aff, f_aff, AffineMap.coe_mk, add_sub_assoc, map_add, add_dotProduct,
              LinearMap.coe_mk, AddHom.coe_mk]
            ring }
      choose g_y hg_deg hg_eval using fun y : E_Q ↦ exists_mvPolynomial_of_affineMap (ψ y)
      have hg_nonneg (y : E_Q) : ∀ v ∈ V, 0 ≤ eval v (g_y y) := fun v hv ↦ by
        rw [hg_eval]
        have hv' : Φ_aff v ∈ V' := Finset.mem_coe.mp (hV'_img.symm ▸ ⟨v, hv, rfl⟩)
        have hle := (hQ_mem y.val).mp (extremePoints_subset y.property) ⟨Φ_aff v, hv'⟩
        change 0 ≤ 1 - Φ_aff v ⬝ᵥ y.val
        exact sub_nonneg.mpr hle
      have hg_two (y : E_Q) : ∃ α : ℝ, ∀ v ∈ V, eval v (g_y y) = 0 ∨ eval v (g_y y) = α := by
        have hy_le : ∀ i : I, Φ_aff (aR i) ⬝ᵥ y.val ≤ 1 := fun i ↦ by
          have hv' : Φ_aff (aR i) ∈ V' :=
            Finset.mem_coe.mp (hV'_img.symm ▸ ⟨aR i, ⟨i, rfl⟩, rfl⟩)
          exact (hQ_mem y.val).mp (extremePoints_subset y.property) ⟨Φ_aff (aR i), hv'⟩
        have hy_ext : ∀ u : Fin d → ℝ,
            (∀ i : I, Φ_aff (aR i) ⬝ᵥ y.val = 1 → Φ_aff (aR i) ⬝ᵥ u = 0) → u = 0 := by
          intro u hu
          refine (Matrix.mem_extremePoints_halfspacePolyhedron_iff.mp y.property).2 u
            fun v' hv' ↦ ?_
          have hv'_mem : (v' : Fin d → ℝ) ∈ Φ_aff '' V := hV'_img ▸ v'.property
          obtain ⟨_, ⟨i, rfl⟩, hv'_eq⟩ := hv'_mem
          have h1 : Φ_aff (aR i) ⬝ᵥ y.val = 1 := by
            have hm : (A_mat *ᵥ y.val) v' = b_vec v' := hv'
            simpa [A_mat, b_vec, Matrix.mulVec, ← hv'_eq] using hm
          have h0 := hu i h1
          simpa [A_mat, Matrix.mulVec, ← hv'_eq] using h0
        obtain ⟨α, hα⟩ := facet_functional_two_values hw_sum hsq Φ_aff Ψ
          (fun i ↦ hΨ_inv (aR i) (hv_sub_E₀ (aR i) ⟨i, rfl⟩)) hy_le hy_ext (ψ y)
          (fun _ ↦ rfl)
        refine ⟨α, ?_⟩
        rintro _ ⟨i, rfl⟩
        rw [hg_eval]
        exact hα i
      obtain ⟨r_eq, a_eq, ha_deg, ha_L⟩ :=
        affineSubspace_eq_zeroSet_of_nonempty (affineSpan ℝ V) ⟨v_avg, hv_avg_span⟩
      have ha_van (i : Fin r_eq) {v : S → ℝ} (hv : v ∈ V) : eval v (a_eq i) = 0 :=
        (ha_L ▸ subset_affineSpan ℝ V hv) i
      let G_idx := Sum.elim a_eq (Sum.elim (fun i ↦ -(a_eq i)) g_y)
      have hG_deg : ∀ j, (G_idx j).totalDegree ≤ 1 := fun j ↦ by
        rcases j with i | i | y
        · exact ha_deg i
        · exact (totalDegree_neg_le _).trans (ha_deg i)
        · exact hg_deg y
      refine isTwoLevel_of_fintype G_idx hG_deg ?_ fun j ↦ ?_
      · refine Set.Subset.antisymm
          (convexHull_min (fun v hv j ↦ ?_) (fun x hx y hy a b ha hb hab j ↦
            convex_nonneg_eval_of_totalDegree_le_one (hG_deg j) (hx j) (hy j) ha hb hab))
          fun x hx ↦ ?_
        · rcases j with i | i | y
          · simp [G_idx, ha_van i hv]
          · simp [G_idx, ha_van i hv]
          · exact hg_nonneg y v hv
        · have hx_span : x ∈ affineSpan ℝ V := by
            change x ∈ (affineSpan ℝ V : Set (S → ℝ))
            rw [ha_L]
            intro i
            have h1 := hx (Sum.inl i)
            have h2 := hx (Sum.inr (Sum.inl i))
            simp only [G_idx, Sum.elim_inl, Sum.elim_inr, map_neg] at h1 h2
            linarith
          have hx_E₀ : x - v_avg ∈ E₀ :=
            hE₀_dir ▸ AffineSubspace.vsub_mem_direction hx_span hv_avg_span
          have hΦx : Φ_aff x ∈ convexHull ℝ (V' : Set (Fin d → ℝ)) := by
            rw [hbipolar]
            intro y hy
            have hgy := hx (Sum.inr (Sum.inr ⟨y, hy⟩))
            simp only [G_idx, Sum.elim_inr, hg_eval, ψ, AffineMap.coe_mk] at hgy
            linarith
          rw [hV'_img, ← Φ_aff.image_convexHull] at hΦx
          obtain ⟨x', hx'_conv, hx'_eq⟩ := hΦx
          have hx'_E₀ : x' - v_avg ∈ E₀ := hE₀_dir ▸ AffineSubspace.vsub_mem_direction
            (convexHull_subset_affineSpan V hx'_conv) hv_avg_span
          have hxx' : x' = x := by
            rw [← hΨ_inv x' hx'_E₀, ← hΨ_inv x hx_E₀, hx'_eq]
          rwa [← hxx']
      · rcases j with i | i | y
        · exact ⟨0, fun v hv ↦ Or.inl (ha_van i hv)⟩
        · exact ⟨0, fun v hv ↦ Or.inl (by simp [G_idx, ha_van i hv])⟩
        · exact hg_two y
  · have hV_emp : (Set.range aR) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro _ ⟨i, rfl⟩
      exact hI ⟨i⟩
    change Optimization.SumOfSquares.IsTwoLevel (Set.range aR)
    rw [hV_emp]
    exact isTwoLevel_empty

end PaperLib.MvPolynomial

end
