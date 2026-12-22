module

public import PaperLib.NumericalAnalysis.SimplexSpline.PiecewiseSpline
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Finsupp.Fin
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Calculus.IteratedFDeriv.Mul
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Billera's Smoothing Cofactor Criterion and Hereditary Simplicial Complexes

This module defines hereditary geometric simplicial complexes, proves existence and scalar
uniqueness of ridge-defining affine functionals, establishes unconditional necessity and Leibniz
sufficiency of polynomial smoothing cofactors across interior $(k - 1)$-ridges, proves Billera's
multivariate smoothing cofactor characterization of $S^r_d(\Delta)$ on finite pure hereditary
complexes in every ambient dimension $k \in \mathbb{N}$, and constructs the planar bow-tie
complex demonstrating sharpness when the hereditary hypothesis is omitted, under standard Lean
axioms.

## Main declarations

* `Geometry.SimplicialComplex.IsHereditary`, `Geometry.SimplicialComplex.exists_ridge_affineMap`,
  `Geometry.SimplicialComplex.ridge_affineMap_eq_smul_of_ker`
* `Geometry.SimplicialComplex.exists_ridge_cofactor_of_iteratedFDeriv_eq`,
  `Geometry.SimplicialComplex.exists_ridge_cofactor_of_mem_splineSpace`
* `Geometry.SimplicialComplex.mem_range_facetPolyLM_iff_ridge_cofactor`,
  `Geometry.SimplicialComplex.mem_range_facetPolyLM_iff_exists_ridge_cofactor`
* `Geometry.SimplicialComplex.bowTieComplex`,
  `Geometry.SimplicialComplex.not_isHereditary_bowTieComplex`,
  `Geometry.SimplicialComplex.bowTieComplex_cofactor_counterexample_c0`,
  `Geometry.SimplicialComplex.bowTieComplex_cofactor_counterexample_c1`

## References

* Maritza Sirvent, Tatyana Sorokina, Nelly Villamizar, Beihui Yuan, *Multivariate polynomial
  splines on generalized oranges*, arXiv:2307.09627 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Geometry.SimplicialComplex

/-! ### 1. Hereditary Simplicial Complexes -/

section Hereditary
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A geometric simplicial complex $\Delta$ in $E$ is **hereditary** of dimension $k$ if any two
facets containing a face $\eta \in \Delta$ are linked by a facet chain containing $\eta$ whose
consecutive intersections have cardinality $k$. -/
def IsHereditary (Δ : Geometry.SimplicialComplex ℝ E) (k : ℕ) : Prop :=
  ∀ η ∈ Δ.faces, ∀ σ ∈ Δ.facets, ∀ σ' ∈ Δ.facets, η ⊆ σ → η ⊆ σ' →
    ∃ l : List (Finset E), l.head? = some σ ∧ l.getLast? = some σ' ∧
      (∀ τ ∈ l, τ ∈ Δ.facets ∧ η ⊆ τ) ∧
      l.IsChain fun τ₁ τ₂ : Finset E ↦ ((τ₁ : Set E) ∩ (τ₂ : Set E)).ncard = k

theorem isHereditary_def (Δ : Geometry.SimplicialComplex ℝ E) (k : ℕ) :
    Δ.IsHereditary k = (∀ η ∈ Δ.faces, ∀ σ ∈ Δ.facets, ∀ σ' ∈ Δ.facets, η ⊆ σ → η ⊆ σ' →
      ∃ l : List (Finset E), l.head? = some σ ∧ l.getLast? = some σ' ∧
        (∀ τ ∈ l, τ ∈ Δ.facets ∧ η ⊆ τ) ∧
        l.IsChain fun τ₁ τ₂ : Finset E ↦ ((τ₁ : Set E) ∩ (τ₂ : Set E)).ncard = k) := by rfl

@[simp, grind =]
theorem isHereditary_iff {Δ : Geometry.SimplicialComplex ℝ E} {k : ℕ} :
    Δ.IsHereditary k ↔ ∀ η ∈ Δ.faces, ∀ σ ∈ Δ.facets, ∀ σ' ∈ Δ.facets, η ⊆ σ → η ⊆ σ' →
      ∃ l : List (Finset E), l.head? = some σ ∧ l.getLast? = some σ' ∧
        (∀ τ ∈ l, τ ∈ Δ.facets ∧ η ⊆ τ) ∧
        l.IsChain fun τ₁ τ₂ : Finset E ↦ ((τ₁ : Set E) ∩ (τ₂ : Set E)).ncard = k := by rfl

omit [AddCommGroup E] [Module ℝ E] in
/-- Set-theoretic intersection cardinality `ncard` coincides with `Finset.card` of `τ₁ ∩ τ₂`. -/
theorem ncard_inter_eq_iff_card_inter_eq [DecidableEq E] (τ₁ τ₂ : Finset E) (k : ℕ) :
    ((τ₁ : Set E) ∩ (τ₂ : Set E)).ncard = k ↔ (τ₁ ∩ τ₂).card = k := by
  rw [← Finset.coe_inter, Set.ncard_coe_finset]

end Hereditary

/-! ### 2. Hyperplane Functionals on $(k - 1)$-Ridges and Forward Cofactor Existence -/

section RidgeCofactor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma affineMap_sub_eq_linear (ℓ : E →ᵃ[ℝ] ℝ) (a b : E) : ℓ a - ℓ b = ℓ.linear (a - b) := by
  have h := ℓ.map_vadd b (a - b); simp only [vadd_eq_add, sub_add_cancel] at h; linarith

omit [FiniteDimensional ℝ E] in
private lemma affineMap_eq_zero_of_mem_affineSpan {s : Set E} {ℓ : E →ᵃ[ℝ] ℝ}
    (h0 : ∀ v ∈ s, ℓ v = 0) {x : E} (hx : x ∈ affineSpan ℝ s) : ℓ x = 0 := by
  let H : AffineSubspace ℝ E := ((⊥ : Submodule ℝ ℝ).toAffineSubspace).comap ℓ
  have hsub : s ⊆ (H : Set E) := fun v hv ↦ by
    change ℓ v ∈ (⊥ : Submodule ℝ ℝ).toAffineSubspace; simp [h0 v hv]
  simpa [H, AffineSubspace.mem_comap] using affineSpan_le.mpr hsub hx

private lemma contDiff_affineMap_local (ℓ : E →ᵃ[ℝ] ℝ) : ContDiff ℝ ⊤ ℓ := by
  have heq : (ℓ : E → ℝ) = fun x ↦ (ℓ.linear.toContinuousLinearMap : E →L[ℝ] ℝ) x + ℓ 0 := by
    ext x; have h := affineMap_sub_eq_linear ℓ x 0
    rw [sub_zero] at h; change ℓ x = ℓ.linear x + ℓ 0; linarith
  rw [heq]; exact ℓ.linear.toContinuousLinearMap.contDiff.add contDiff_const

/-- Existence of a nontrivial affine functional vanishing on an affinely independent vertex set
$\tau \subseteq E$ of cardinality $k \ge 1$ in $k$-dimensional real space. -/
theorem exists_ridge_affineMap {k : ℕ} (hk : 1 ≤ k) (hdim : Module.finrank ℝ E = k)
    {τ : Finset E} (hτ : AffineIndependent ℝ ((↑) : τ → E)) (hcard : τ.card = k) :
    ∃ ℓ : E →ᵃ[ℝ] ℝ, ℓ.linear ≠ 0 ∧ ∀ v ∈ τ, ℓ v = 0 := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  let eτ : Fin (n + 1) ≃ τ := (τ.equivFinOfCardEq hcard).symm
  let Sτ : Affine.Simplex ℝ E n := ⟨fun i ↦ (eτ i : E), hτ.comp_embedding eτ.toEmbedding⟩
  let v₀ : E := Sτ.points (Fin.last n); let u : Fin n → E := fun j ↦ Sτ.points (Fin.castSucc j) - v₀
  have hu_li : LinearIndependent ℝ u := Sτ.linearIndependent_edgeVectors
  have hlt : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) < Module.finrank ℝ E := by
    rw [finrank_span_eq_card hu_li, Fintype.card_fin, hdim]; omega
  obtain ⟨w, hw⟩ : ∃ w : E, w ∉ Submodule.span ℝ (Set.range u) := by
    by_contra! hall
    have htop : Submodule.span ℝ (Set.range u) = ⊤ := eq_top_iff.mpr fun x _ ↦ hall x
    rw [htop, finrank_top] at hlt; omega
  have hw_u_li : LinearIndependent ℝ (Fin.cons w u) :=
    LinearIndependent.finCons' w u hu_li fun c y hy hcy ↦ by
      by_contra hc0
      have hwy : w = (-c⁻¹) • y := by
        rw [← inv_smul_smul₀ hc0 w, eq_neg_of_add_eq_zero_left hcy, smul_neg, neg_smul]
      exact hw (hwy ▸ Submodule.smul_mem _ _ hy)
  let B : Module.Basis (Fin (n + 1)) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank' (Fin.cons w u) hw_u_li (by simp [hdim])
  let ℓ : E →ᵃ[ℝ] ℝ :=
    { toFun := fun x ↦ B.coord 0 (x - v₀), linear := B.coord 0
      map_vadd' := fun p v ↦ by simp only [vadd_eq_add]; rw [← map_add]; congr 1; abel }
  refine ⟨ℓ, fun h0 ↦ ?_, fun v hv ↦ ?_⟩
  · have hb0 : B 0 = w := by simp [B]
    have hw1 : (B.coord 0) w = 1 := by
      rw [← hb0, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
    linarith [show (B.coord 0) w = 0 by simpa [ℓ] using LinearMap.congr_fun h0 w]
  · obtain ⟨i, rfl⟩ : ∃ i : Fin (n + 1), Sτ.points i = v := ⟨eτ.symm ⟨v, hv⟩, by simp [Sτ]⟩
    cases i using Fin.lastCases with
    | last => simp [ℓ, v₀]
    | cast j =>
      have hbj : B j.succ = Sτ.points (Fin.castSucc j) - v₀ := by simp [B, u]
      change B.coord 0 (Sτ.points (Fin.castSucc j) - v₀) = 0
      rw [← hbj, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne (Fin.succ_ne_zero j).symm]

private lemma exists_ridge_chart {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    {τ : Finset E} (hτ : AffineIndependent ℝ ((↑) : τ → E)) (hcard : τ.card = n + 1)
    {ℓ : E →ᵃ[ℝ] ℝ} (hℓne : ℓ.linear ≠ 0) (hℓ0 : ∀ x ∈ τ, ℓ x = 0) :
    ∃ (w v₀ : E) (Φ : (Fin (n + 1) → ℝ) ≃ᵃ[ℝ] E), ℓ.linear w = 1 ∧ ℓ v₀ = 0 ∧
      (∀ t : ℝ, ∀ z : Fin n → ℝ, Φ (Fin.cons t z) = Φ (Fin.cons 0 z) + t • w) ∧
      (∀ x : E, (Φ.symm x) 0 = ℓ x) ∧ (∀ z : Fin n → ℝ, Φ (Fin.cons 0 z) ∈ affineSpan ℝ (τ : Set E))
      ∧ ∀ z : Fin n → ℝ, (∀ j, 0 < z j) → ∑ j, z j < 1 → Φ (Fin.cons 0 z) ∈ convexHull ℝ (τ : Set E)
    := by
  classical
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : E, ℓ.linear w₀ ≠ 0 := by by_contra! h; exact hℓne (LinearMap.ext h)
  let w : E := (ℓ.linear w₀)⁻¹ • w₀
  have hℓw : ℓ.linear w = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw₀]
  let eτ : Fin (n + 1) ≃ τ := (τ.equivFinOfCardEq hcard).symm
  let Sτ : Affine.Simplex ℝ E n := ⟨fun i ↦ (eτ i : E), hτ.comp_embedding eτ.toEmbedding⟩
  let v₀ : E := Sτ.points (Fin.last n); let u : Fin n → E := fun j ↦ Sτ.points (Fin.castSucc j) - v₀
  have hℓv₀ : ℓ v₀ = 0 := hℓ0 _ (eτ (Fin.last n)).property
  have hℓu : ∀ j : Fin n, ℓ.linear (u j) = 0 := fun j ↦ by
    linarith [affineMap_sub_eq_linear ℓ (Sτ.points (Fin.castSucc j)) v₀, hℓ0 _
        (eτ j.castSucc).property,
      hℓv₀]
  have hw_u_li : LinearIndependent ℝ (Fin.cons w u) :=
    LinearIndependent.finCons' w u Sτ.linearIndependent_edgeVectors fun c y hy hcy ↦ by
      have hℓy : ℓ.linear y = 0 := Submodule.span_induction (p := fun y _ ↦ ℓ.linear y = 0)
        (by rintro _ ⟨j, rfl⟩; exact hℓu j) (by simp)
        (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
        (fun _ _ _ hx ↦ by rw [map_smul, hx, smul_zero]) hy
      simpa [hℓw, hℓy] using congrArg ℓ.linear hcy
  let B : Module.Basis (Fin (n + 1)) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank' (Fin.cons w u) hw_u_li (by simp [hdim])
  let Φ : (Fin (n + 1) → ℝ) ≃ᵃ[ℝ] E :=
    B.equivFun.symm.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ v₀)
  have hΦ_apply : ∀ y : Fin (n + 1) → ℝ, Φ y = v₀ + y 0 • w + ∑ j : Fin n, y j.succ • u j :=
    fun y ↦ by
      rw [AffineEquiv.trans_apply, AffineEquiv.vaddConst_apply, LinearEquiv.coe_toAffineEquiv,
        Module.Basis.equivFun_symm_apply, vadd_eq_add, add_comm, add_assoc]
      congr 1; rw [Fin.sum_univ_succ]
      simp only [B, coe_basisOfLinearIndependentOfCardEqFinrank', Fin.cons_zero, Fin.cons_succ]
  have hℓΦ : ∀ y : Fin (n + 1) → ℝ, ℓ (Φ y) = y 0 := fun y ↦ by
    have hdiff := affineMap_sub_eq_linear ℓ (Φ y) v₀
    rw [show Φ y - v₀ = y 0 • w + ∑ j : Fin n, y j.succ • u j by rw [hΦ_apply]; abel, map_add,
      map_smul, map_sum, smul_eq_mul, hℓw, mul_one,
      Finset.sum_eq_zero fun j _ ↦ by simp [hℓu j], add_zero, hℓv₀] at hdiff; linarith
  let wt : (Fin n → ℝ) → Fin (n + 1) → ℝ := fun z ↦ Fin.snoc (α := fun _ ↦ ℝ) z (1 - ∑ j, z j)
  have hwt_sum : ∀ z : Fin n → ℝ, ∑ i : Fin (n + 1), wt z i = 1 := fun z ↦ by
    rw [Fin.sum_univ_castSucc]; simp [wt]
  have hcomb : ∀ z : Fin n → ℝ, Φ (Fin.cons 0 z) = ∑ i : Fin (n + 1), wt z i • Sτ.points i :=
    fun z ↦ by
      rw [hΦ_apply, Fin.sum_univ_castSucc]; simp only [Fin.cons_zero, zero_smul, add_zero,
        Fin.cons_succ, wt, Fin.snoc_castSucc, Fin.snoc_last, u, v₀, sub_smul, one_smul,
        Finset.sum_smul, smul_sub, Finset.sum_sub_distrib]; abel
  refine ⟨w, v₀, Φ, hℓw, hℓv₀, fun t z ↦ ?_, fun x ↦ ?_, fun z ↦ ?_, fun z hzpos hzsum ↦ ?_⟩
  · rw [hΦ_apply, hΦ_apply]; simp only [Fin.cons_zero, Fin.cons_succ, zero_smul, add_zero]; abel
  · simpa only [AffineEquiv.apply_symm_apply] using (hℓΦ (Φ.symm x)).symm
  · have hrng : Set.range Sτ.points ⊆ (τ : Set E) := by rintro _ ⟨i, rfl⟩; exact (eτ i).property
    have haff : Finset.univ.affineCombination ℝ Sτ.points (wt z) = Φ (Fin.cons 0 z) := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ (hwt_sum z), hcomb]
    exact (affineSpan_mono ℝ hrng) (haff ▸ affineCombination_mem_affineSpan (hwt_sum z) Sτ.points)
  · rw [hcomb]; refine (convex_convexHull ℝ (τ : Set E)).sum_mem (fun i _ ↦ ?_) (hwt_sum z)
      fun i _ ↦ subset_convexHull ℝ (τ : Set E) (eτ i).property
    cases i using Fin.lastCases with
    | last => simp [wt]; linarith
    | cast j => simp [wt, le_of_lt (hzpos j)]

/-- Any two nontrivial affine functionals vanishing on an affinely independent vertex set
$\tau \subseteq E$ of cardinality $k \ge 1$ in $k$-space differ by a nonzero scalar multiple. -/
theorem ridge_affineMap_eq_smul_of_ker {k : ℕ} (hk : 1 ≤ k) (hdim : Module.finrank ℝ E = k)
    {τ : Finset E} (hτ : AffineIndependent ℝ ((↑) : τ → E)) (hcard : τ.card = k)
    {ℓ₁ ℓ₂ : E →ᵃ[ℝ] ℝ} (hℓ₁ : ℓ₁.linear ≠ 0) (hℓ₂ : ℓ₂.linear ≠ 0)
    (hker₁ : ∀ v ∈ τ, ℓ₁ v = 0) (hker₂ : ∀ v ∈ τ, ℓ₂ v = 0) : ∃ c : ℝ, c ≠ 0 ∧ ℓ₂ = c • ℓ₁ := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  obtain ⟨w, _, Φ, _, _, hΦ_shift, hΦ_zero, hΦ_aff, _⟩ := exists_ridge_chart hdim hτ hcard hℓ₁ hker₁
  let c : ℝ := ℓ₂.linear w
  have heq : ∀ x : E, ℓ₂ x = c * ℓ₁ x := fun x ↦ by
    let y := Φ.symm x; have hy0 : y 0 = ℓ₁ x := hΦ_zero x
    have hx : x = Φ (Fin.cons 0 (Fin.tail y)) + y 0 • w := by
      calc x = Φ (Fin.cons (y 0) (Fin.tail y)) := by rw [Fin.cons_self_tail y, Φ.apply_symm_apply]
        _ = Φ (Fin.cons 0 (Fin.tail y)) + y 0 • w := hΦ_shift (y 0) (Fin.tail y)
    have hbase := affineMap_eq_zero_of_mem_affineSpan hker₂ (hΦ_aff (Fin.tail y))
    have hdiff := affineMap_sub_eq_linear ℓ₂ x (Φ (Fin.cons 0 (Fin.tail y)))
    rw [show x - Φ (Fin.cons 0 (Fin.tail y)) = y 0 • w by rw [hx]; abel, hbase, sub_zero,
      map_smul, smul_eq_mul, hy0] at hdiff; linarith
  have hc0 : c ≠ 0 := fun hc ↦ hℓ₂ <| LinearMap.ext fun v ↦ by
    have hv := affineMap_sub_eq_linear ℓ₂ v 0
    rw [sub_zero, heq v, heq 0, hc, zero_mul, zero_mul, sub_zero] at hv; exact hv.symm
  exact ⟨c, hc0, AffineMap.ext fun x ↦ by simp [heq x]⟩

private lemma mem_restrictTotalDegree_finSucc_mul_X_zero {n r d : ℕ}
    {P : MvPolynomial (Fin (n + 1)) ℝ} (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin (n + 1)) ℝ d)
    (hdvd : ∀ j ≤ r, (MvPolynomial.finSuccEquiv ℝ n P).coeff j = 0) :
    ∃ Q ∈ MvPolynomial.restrictTotalDegree (Fin (n + 1)) ℝ (d - (r + 1)),
      (d ≤ r → Q = 0) ∧ P = Q * MvPolynomial.X 0 ^ (r + 1) := by
  classical
  obtain ⟨qPoly, hqPoly⟩ :=
    Polynomial.X_pow_dvd_iff.mpr fun j hj ↦ hdvd j (Nat.lt_succ_iff.mp hj)
  let Q := (MvPolynomial.finSuccEquiv ℝ n).symm qPoly
  have hqPoly_comm : MvPolynomial.finSuccEquiv ℝ n P = qPoly * Polynomial.X ^ (r + 1) := by
    rw [hqPoly, mul_comm]
  have hPQ : P = Q * MvPolynomial.X 0 ^ (r + 1) := (MvPolynomial.finSuccEquiv ℝ n).injective <| by
    simpa [map_mul, map_pow, MvPolynomial.finSuccEquiv_X_zero, Q] using hqPoly_comm
  have hPd : P.totalDegree ≤ d := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hP
  have hdeg_bound : ∀ α ∈ Q.support, α.sum (fun _ e ↦ e) + (r + 1) ≤ d := fun α hα ↦ by
    have h1 := MvPolynomial.finSuccEquiv_coeff_coeff (Finsupp.tail α) Q (α 0)
    rw [Finsupp.cons_tail, AlgEquiv.apply_symm_apply] at h1
    have hPcoeff : ((MvPolynomial.finSuccEquiv ℝ n P).coeff (α 0 + (r + 1))).coeff
        (Finsupp.tail α) ≠ 0 := by
      rw [hqPoly_comm, Polynomial.coeff_mul_X_pow, h1]; exact MvPolynomial.mem_support_iff.mp hα
    have hPnz : (MvPolynomial.finSuccEquiv ℝ n P).coeff (α 0 + (r + 1)) ≠ 0 :=
      fun hz ↦ by simp [hz] at hPcoeff
    have htd := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P (α 0 + (r + 1)) hPnz
    have htail := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hPcoeff)
    have hsum : α.sum (fun _ e ↦ e) = (Finsupp.tail α).sum (fun _ e ↦ e) + α 0 := by
      conv_lhs => rw [← Finsupp.cons_tail α]
      rw [Finsupp.sum_cons, add_comm]
    omega
  refine ⟨Q, ?_, fun hdr ↦ ?_, hPQ⟩
  · rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro α hα; have := hdeg_bound α hα; omega
  · by_contra hQne; obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hQne
    have := hdeg_bound α hα; omega

/-- **Forward Ridge Cofactor Existence and Uniqueness** (jet form): matching jets up to order $r$ on
$\mathrm{conv}(\tau)$ yield a unique cofactor $c \in \mathbb{P}_{d - (r + 1)}(E)$ ($c = 0$ if
$d \le r$) with $p_1 - p_2 = c \cdot \ell^{r + 1}$. -/
theorem exists_ridge_cofactor_of_iteratedFDeriv_eq {k : ℕ} (hk : 1 ≤ k)
    (hdim : Module.finrank ℝ E = k) {τ : Finset E} (hτ : AffineIndependent ℝ ((↑) : τ → E))
    (hcard : τ.card = k) {ℓ : E →ᵃ[ℝ] ℝ} (hℓne : ℓ.linear ≠ 0) (hℓ0 : ∀ v ∈ τ, ℓ v = 0)
    {r d : ℕ} {p₁ p₂ : Module.polyFunSubmodule E d} (hjet : ∀ x ∈ convexHull ℝ (τ : Set E),
      ∀ m ≤ r, iteratedFDeriv ℝ m p₁.val x = iteratedFDeriv ℝ m p₂.val x) :
    ∃! c : E → ℝ, c ∈ Module.polyFunSubmodule E (d - (r + 1)) ∧
      (d ≤ r → c = 0) ∧ ∀ x : E, p₁.val x - p₂.val x = c x * (ℓ x) ^ (r + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  obtain ⟨w, v₀, Φ, hℓw, hℓv₀, hΦ_shift, hΦ_zero, _, hΦ_hull⟩ :=
    exists_ridge_chart hdim hτ hcard hℓne hℓ0
  let q : E → ℝ := p₁.val - p₂.val; have hq_mem := Submodule.sub_mem _ p₁.property p₂.property
  have hq_smooth : ContDiff ℝ ⊤ q := Module.contDiff_of_mem_polyFunSubmodule hq_mem
  obtain ⟨P, hP_deg, hP_eval⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv Φ.symm).mp hq_mem
  have hdvd : ∀ m ≤ r, (MvPolynomial.finSuccEquiv ℝ n P).coeff m = 0 := fun m hm ↦ by
    let Pm : MvPolynomial (Fin n) ℝ := (MvPolynomial.finSuccEquiv ℝ n P).coeff m
    have hPm_deg : Pm ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d := by
      rcases eq_or_ne Pm 0 with hz | hnz; · simp [hz]
      rw [MvPolynomial.mem_restrictTotalDegree]
      exact (Nat.le_add_right _ m).trans ((MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P m
        hnz).trans ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hP_deg))
    let fm : (Fin n → ℝ) → ℝ := fun z ↦ MvPolynomial.eval z Pm
    have hfm_poly : fm ∈ Module.polyFunSubmodule (Fin n → ℝ) d :=
      (Module.mem_polyFunSubmodule_iff_of_affineEquiv (AffineEquiv.refl ℝ (Fin n → ℝ))).mpr
        ⟨Pm, hPm_deg, fun _ ↦ rfl⟩
    let W : Set (Fin n → ℝ) := (⋂ j ∈ (Set.univ : Set (Fin n)), {z : Fin n → ℝ | 0 < z j}) ∩
      {z : Fin n → ℝ | ∑ j, z j < 1}
    have hW_open : IsOpen W := (Set.Finite.isOpen_biInter (Set.toFinite _)
      fun j _ ↦ isOpen_lt continuous_const (continuous_apply j)).inter
      (isOpen_lt (by fun_prop) continuous_const)
    have hW_ne : W.Nonempty := ⟨fun _ ↦ 1 / ((n : ℝ) + 1),
      ⟨Set.mem_iInter₂.mpr fun _ _ ↦ by dsimp; positivity, by
        change (∑ _ : Fin n, (1 : ℝ) / ((n : ℝ) + 1)) < 1
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_one_div, div_lt_one (by positivity)]; linarith⟩⟩
    have hfm_zero_W : Set.EqOn fm 0 W := fun z hz ↦ by
      have hxz_mem : Φ (Fin.cons 0 z) ∈ convexHull ℝ (τ : Set E) :=
        hΦ_hull z (fun j ↦ Set.mem_iInter₂.mp hz.1 j trivial) hz.2
      have hq_jet0 : iteratedFDeriv ℝ m q (Φ (Fin.cons 0 z)) = 0 := by
        have hp1 : ContDiffAt ℝ (m : ℕ∞) p₁.val (Φ (Fin.cons 0 z)) :=
          ((Module.contDiff_of_mem_polyFunSubmodule p₁.property).contDiffAt).of_le le_top
        have hp2 : ContDiffAt ℝ (m : ℕ∞) p₂.val (Φ (Fin.cons 0 z)) :=
          ((Module.contDiff_of_mem_polyFunSubmodule p₂.property).contDiffAt).of_le le_top
        change iteratedFDeriv ℝ m (p₁.val - p₂.val) (Φ (Fin.cons 0 z)) = 0
        rw [iteratedFDeriv_sub_apply hp1 hp2, hjet _ hxz_mem m hm, sub_self]
      let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w
      let g : ℝ → ℝ := fun t ↦ ((MvPolynomial.finSuccEquiv ℝ n P).map (MvPolynomial.eval z)).eval t
      have hg_eq : g = (fun y : E ↦ q (Φ (Fin.cons 0 z) + y)) ∘ L := by
        ext t; dsimp only [g, Function.comp_apply]
        rw [show L t = t • w by simp [L], ← MvPolynomial.eval_eq_eval_mv_eval', ← hΦ_shift t z]
        simpa only [AffineEquiv.symm_apply_apply] using (hP_eval (Φ (Fin.cons t z))).symm
      have hderiv_g : iteratedDeriv m g 0 = 0 := by
        rw [hg_eq, iteratedDeriv_eq_iteratedFDeriv]
        have hsh : ContDiff ℝ (m : ℕ∞) (fun y : E ↦ q (Φ (Fin.cons 0 z) + y)) :=
          (hq_smooth.comp (contDiff_const.add contDiff_id)).of_le le_top
        rw [L.iteratedFDeriv_comp_right hsh 0 le_rfl, iteratedFDeriv_comp_add_left]
        simp [L, hq_jet0]
      have hpoly_deriv := Polynomial.iteratedDeriv_eval_zero
        ((MvPolynomial.finSuccEquiv ℝ n P).map (MvPolynomial.eval z)) m
      change iteratedDeriv m g 0 = _ at hpoly_deriv
      rw [hderiv_g, Polynomial.coeff_map] at hpoly_deriv
      exact (mul_eq_zero.mp hpoly_deriv.symm).resolve_left
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
    have hfm_zero :=
      Module.eq_zero_of_mem_polyFunSubmodule_of_eqOn_open hW_open hW_ne hfm_poly hfm_zero_W
    exact MvPolynomial.funext fun z ↦ by simpa [fm] using congrFun hfm_zero z
  obtain ⟨Q, hQ_deg, hQ_zero, hPQ⟩ := mem_restrictTotalDegree_finSucc_mul_X_zero hP_deg hdvd
  let c : E → ℝ := fun x ↦ MvPolynomial.eval (Φ.symm x) Q
  have hc_mem : c ∈ Module.polyFunSubmodule E (d - (r + 1)) :=
    (Module.mem_polyFunSubmodule_iff_of_affineEquiv Φ.symm).mpr ⟨Q, hQ_deg, fun _ ↦ rfl⟩
  have hc_eq : ∀ x : E, p₁.val x - p₂.val x = c x * (ℓ x) ^ (r + 1) := fun x ↦ by
    change (p₁.val - p₂.val) x = _
    rw [hP_eval x, hPQ, map_mul, map_pow, MvPolynomial.eval_X, hΦ_zero x]
  refine ⟨c, ⟨hc_mem, fun hdr ↦ by ext x; simp [c, hQ_zero hdr], hc_eq⟩,
    fun c' ⟨hc'_mem, _, hc'_eq⟩ ↦ ?_⟩
  have hU_open : IsOpen {x : E | 0 < ℓ x} :=
    isOpen_lt continuous_const (contDiff_affineMap_local ℓ).continuous
  have hU_ne : ({x : E | 0 < ℓ x}).Nonempty := ⟨v₀ + w, by
    have hdiff := affineMap_sub_eq_linear ℓ (v₀ + w) v₀
    rw [add_sub_cancel_left, hℓw, hℓv₀, sub_zero] at hdiff; change 0 < ℓ (v₀ + w); linarith⟩
  exact Module.eq_of_mem_polyFunSubmodule_of_eqOn_open hU_open hU_ne hc'_mem hc_mem fun x hx ↦
    mul_right_cancel₀ (pow_ne_zero _ (ne_of_gt hx)) ((hc'_eq x).symm.trans (hc_eq x))

private lemma ncard_inter_ne_zero_of_finrank_zero (Δ : Geometry.SimplicialComplex ℝ E)
    (hdim : Module.finrank ℝ E = 0) (σ σ' : Δ.facets) :
    ((σ.val : Set E) ∩ (σ'.val : Set E)).ncard ≠ 0 := by
  have _ : Subsingleton E := Module.finrank_zero_iff.mp hdim
  obtain ⟨a, ha⟩ := Δ.nonempty_of_mem_faces σ.property.1; obtain ⟨b, hb⟩ :=
      Δ.nonempty_of_mem_faces σ'.property.1
  have hne : ((σ.val : Set E) ∩ (σ'.val : Set E)).Nonempty := ⟨a, ha, Subsingleton.elim a b ▸ hb⟩
  exact ((Set.ncard_pos (σ.val.finite_toSet.subset Set.inter_subset_left)).mpr hne).ne'

/-- **Forward Ridge Cofactor Existence on Spline Spaces**: any $f \in S^r_d(\Delta)$ induces a
unique polynomial cofactor $c \in \mathbb{P}_{d - (r + 1)}(E)$ across every $(k - 1)$-ridge. -/
theorem exists_ridge_cofactor_of_mem_splineSpace (Δ : Geometry.SimplicialComplex ℝ E)
    {k : ℕ} (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k) (hdim : Module.finrank ℝ E = k)
    (hk : 1 ≤ k) {r d : ℕ} (f : Δ.splineSpace r d) {σ σ' : Finset E}
    (hσ : σ ∈ Δ.facets) (hσ' : σ' ∈ Δ.facets) (hridge : ((σ : Set E) ∩ (σ' : Set E)).ncard = k)
    {ℓ : E →ᵃ[ℝ] ℝ} (hℓne : ℓ.linear ≠ 0) (hℓ0 : ∀ v ∈ (σ : Set E) ∩ (σ' : Set E), ℓ v = 0) :
    ∃! c : E → ℝ, c ∈ Module.polyFunSubmodule E (d - (r + 1)) ∧ (d ≤ r → c = 0) ∧
      ∀ x : E, (Δ.facetPoly hpure hdim f ⟨σ, hσ⟩ : E → ℝ) x -
        (Δ.facetPoly hpure hdim f ⟨σ', hσ'⟩ : E → ℝ) x = c x * (ℓ x) ^ (r + 1) := by
  classical
  have hcard : (σ ∩ σ').card = k := by rwa [← Set.ncard_coe_finset, Finset.coe_inter]
  refine exists_ridge_cofactor_of_iteratedFDeriv_eq hk hdim
    ((Δ.indep hσ.1).mono Finset.inter_subset_left) hcard hℓne
    (fun v hv ↦ hℓ0 v (Finset.coe_inter σ σ' ▸ Finset.mem_coe.mpr hv)) fun x hx m hm ↦ ?_
  have hx_inter : x ∈ convexHull ℝ (σ : Set E) ∩ convexHull ℝ (σ' : Set E) := by
    rwa [Δ.convexHull_inter_convexHull hσ.1 hσ'.1, ← Finset.coe_inter]
  exact Δ.iteratedFDeriv_facetPoly_eq hpure hdim f ⟨σ, hσ⟩ ⟨σ', hσ'⟩ hx_inter hm

end RidgeCofactor

/-! ### 3. Billera's Multivariate Smoothing Cofactor Criterion -/

section BilleraCriterion
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma iteratedFDeriv_affineMap_pow_eq_zero (ℓ : E →ᵃ[ℝ] ℝ) {x₀ : E} (hℓ0 : ℓ x₀ = 0) :
    ∀ {s i : ℕ}, i < s → iteratedFDeriv ℝ i (fun x ↦ (ℓ x) ^ s) x₀ = 0
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | s + 1, i, hi => by
    have hℓ_sm : ContDiff ℝ ⊤ ℓ := contDiff_affineMap_local ℓ
    have h1 : ∀ j < 1, iteratedFDeriv ℝ j (fun x ↦ ℓ x) x₀ = 0 := fun j hj ↦ by
      obtain rfl := Nat.lt_one_iff.mp hj; ext v; simp [hℓ0]
    rw [show (fun x ↦ (ℓ x) ^ (s + 1)) = fun x ↦ (ℓ x) ^ s * ℓ x by ext x; rw [pow_succ]]
    exact TauCeti.iteratedFDeriv_mul_eq_zero_of_lt_add (N := ⊤)
      (hℓ_sm.pow s).contDiffAt hℓ_sm.contDiffAt
      (fun j hj ↦ iteratedFDeriv_affineMap_pow_eq_zero ℓ hℓ0 hj) h1 hi le_top

/-- **Leibniz Vanishing on a Ridge Hyperplane**: if $c$ is smooth and $\ell(x_0) = 0$, all iterated
Fréchet derivatives of $x \mapsto c(x)\, \ell(x)^{r + 1}$ up to order $r$ vanish at $x_0$. -/
theorem iteratedFDeriv_mul_affineMap_pow_eq_zero {r : ℕ} (c : E → ℝ) (hc : ContDiff ℝ ⊤ c)
    (ℓ : E →ᵃ[ℝ] ℝ) {x₀ : E} (hℓ0 : ℓ x₀ = 0) {m : ℕ} (hm : m ≤ r) :
    iteratedFDeriv ℝ m (fun x ↦ c x * (ℓ x) ^ (r + 1)) x₀ = 0 :=
  TauCeti.iteratedFDeriv_mul_eq_zero_of_lt_add (N := ⊤)
    hc.contDiffAt ((contDiff_affineMap_local ℓ).pow (r + 1)).contDiffAt (m := 0) (n := r + 1)
    (fun _ hi ↦ absurd hi (Nat.not_lt_zero _))
    (fun i hi ↦ iteratedFDeriv_affineMap_pow_eq_zero ℓ hℓ0 hi) (by omega) le_top

/-- **Billera's Smoothing Cofactor Criterion** (universal ridge-functional form) on any finite pure
$k$-dimensional hereditary simplicial complex $\Delta$ in $k$-space ($k \in \mathbb{N}$). -/
theorem mem_range_facetPolyLM_iff_ridge_cofactor (Δ : Geometry.SimplicialComplex ℝ E)
    {k : ℕ} (hfin : Δ.faces.Finite) (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k)
    (hdim : Module.finrank ℝ E = k) (hhered : Δ.IsHereditary k) (r d : ℕ)
    {p : Δ.facets → Module.polyFunSubmodule E d} :
    p ∈ LinearMap.range (Δ.facetPolyLM hpure hdim r d) ↔
      ∀ (σ σ' : Δ.facets), ((σ.val : Set E) ∩ (σ'.val : Set E)).ncard = k →
        ∀ ℓ : E →ᵃ[ℝ] ℝ, ℓ.linear ≠ 0 → (∀ v ∈ (σ.val : Set E) ∩ (σ'.val : Set E), ℓ v = 0) →
          ∃ c ∈ Module.polyFunSubmodule E (d - (r + 1)), (d ≤ r → c = 0) ∧
            ∀ x : E, (p σ).val x - (p σ').val x = c x * (ℓ x) ^ (r + 1) := by
  cases k with
  | zero =>
    have _ : Subsingleton E := Module.finrank_zero_iff.mp hdim
    rw [Δ.mem_range_facetPolyLM_iff hfin hpure hdim r d]
    refine ⟨fun _ σ σ' hncard ↦ absurd hncard (ncard_inter_ne_zero_of_finrank_zero Δ hdim σ σ'),
      fun _ σ σ' _ _ _ _ ↦ ?_⟩
    have hσσ' : σ = σ' := Subtype.ext <| Finset.ext fun x ↦ by
      obtain ⟨a, ha⟩ := Δ.nonempty_of_mem_faces σ.property.1
      obtain ⟨b, hb⟩ := Δ.nonempty_of_mem_faces σ'.property.1
      exact ⟨fun _ ↦ Subsingleton.elim b x ▸ hb, fun _ ↦ Subsingleton.elim a x ▸ ha⟩
    rw [hσσ']
  | succ n =>
    have hk : 1 ≤ n + 1 := Nat.succ_pos n
    refine ⟨?_, fun hcof ↦ ?_⟩
    · rintro ⟨f, rfl⟩ σ σ' hridge ℓ hℓne hℓ0
      obtain ⟨c, ⟨hc_mem, hc_zero, hc_eq⟩, _⟩ :=
        Δ.exists_ridge_cofactor_of_mem_splineSpace hpure hdim hk f σ.property σ'.property hridge
            hℓne hℓ0
      exact ⟨c, hc_mem, hc_zero, fun x ↦ by simpa only [Δ.facetPolyLM_apply] using hc_eq x⟩
    · rw [Δ.mem_range_facetPolyLM_iff hfin hpure hdim r d]; intro σ σ' x hx
      obtain ⟨η, hη_face, hη_hull⟩ :=
          (Δ.disjoint_or_exists_inter_eq_convexHull σ.property.1 σ'.property.1
        ).resolve_left (Set.not_disjoint_iff.mpr ⟨x, hx.1, hx.2⟩)
      have hxη : x ∈ convexHull ℝ (η : Set E) := hη_hull ▸ hx
      have hησ := (Δ.face_subset_face_iff hη_face σ.property.1).mp (hη_hull ▸ Set.inter_subset_left)
      have hησ' := (Δ.face_subset_face_iff hη_face σ'.property.1).mp
          (hη_hull ▸ Set.inter_subset_right)
      obtain ⟨l, hhead, hlast, hmem, hchain⟩ :=
          hhered η hη_face σ.val σ.property σ'.val σ'.property hησ hησ'
      have hstep : ∀ {τ₁ τ₂ : Finset E}, τ₁ ∈ l → τ₂ ∈ l →
          ((τ₁ : Set E) ∩ (τ₂ : Set E)).ncard = n + 1 → ∀ (hτ₁ : τ₁ ∈ Δ.facets)
          (hτ₂ : τ₂ ∈ Δ.facets) {m : ℕ}, m ≤ r →
            iteratedFDeriv ℝ m (p ⟨τ₁, hτ₁⟩).val x = iteratedFDeriv ℝ m (p ⟨τ₂, hτ₂⟩).val x := by
        classical
        intro τ₁ τ₂ hτ₁l hτ₂l hncard hτ₁ hτ₂ m hm
        have hcard : (τ₁ ∩ τ₂).card = n + 1 := by rwa [← Set.ncard_coe_finset, Finset.coe_inter]
        obtain ⟨ℓ, hℓne, hℓ0_fin⟩ :=
          exists_ridge_affineMap hk hdim ((Δ.indep hτ₁.1).mono Finset.inter_subset_left) hcard
        have hℓ0 : ∀ v ∈ (τ₁ : Set E) ∩ (τ₂ : Set E), ℓ v = 0 :=
          fun v hv ↦ hℓ0_fin v (Finset.mem_coe.mp (Finset.coe_inter τ₁ τ₂ ▸ hv))
        obtain ⟨c, hc_mem, _, hc_eq⟩ := hcof ⟨τ₁, hτ₁⟩ ⟨τ₂, hτ₂⟩ hncard ℓ hℓne hℓ0
        have hℓx : ℓ x = 0 := affineMap_eq_zero_of_mem_affineSpan hℓ0
          (convexHull_subset_affineSpan _
            (convexHull_mono (Set.subset_inter (hmem τ₁ hτ₁l).2 (hmem τ₂ hτ₂l).2) hxη))
        have hp1 : ContDiffAt ℝ (m : ℕ∞) (p ⟨τ₁, hτ₁⟩).val x :=
          ((Module.contDiff_of_mem_polyFunSubmodule (p ⟨τ₁, hτ₁⟩).property).contDiffAt).of_le le_top
        have hp2 : ContDiffAt ℝ (m : ℕ∞) (p ⟨τ₂, hτ₂⟩).val x :=
          ((Module.contDiff_of_mem_polyFunSubmodule (p ⟨τ₂, hτ₂⟩).property).contDiffAt).of_le le_top
        have hzero : iteratedFDeriv ℝ m ((p ⟨τ₁, hτ₁⟩).val - (p ⟨τ₂, hτ₂⟩).val) x = 0 := by
          rw [show (p ⟨τ₁, hτ₁⟩).val - (p ⟨τ₂, hτ₂⟩).val = fun y ↦ c y * (ℓ y) ^ (r + 1) from
            funext hc_eq]
          exact iteratedFDeriv_mul_affineMap_pow_eq_zero c
            (Module.contDiff_of_mem_polyFunSubmodule hc_mem) ℓ hℓx hm
        rw [iteratedFDeriv_sub_apply hp1 hp2] at hzero; exact sub_eq_zero.mp hzero
      let P : Finset E → Prop := fun τ ↦ ∃ hτ : τ ∈ Δ.facets,
        ∀ m ≤ r, iteratedFDeriv ℝ m (p σ).val x = iteratedFDeriv ℝ m (p ⟨τ, hτ⟩).val x
      have hall : ∀ τ ∈ l, P τ := List.IsChain.induction P l (List.IsChain.iff_mem.mp hchain)
        (fun τ₁ τ₂ hrel ih ↦ ⟨(hmem τ₂ hrel.2.1).1, fun m hm ↦
          (ih.2 m hm).trans (hstep hrel.1 hrel.2.1 hrel.2.2 ih.1 (hmem τ₂ hrel.2.1).1 hm)⟩)
        (fun hne ↦ by
          rw [Option.some.inj ((List.head?_eq_some_head hne).symm.trans hhead)]
          exact ⟨σ.property, fun _ _ ↦ rfl⟩)
      exact (hall σ'.val (List.mem_of_getLast? hlast)).2

/-- **Billera's Smoothing Cofactor Criterion** (existential ridge-functional form) on any finite
pure $k$-dimensional hereditary simplicial complex $\Delta$ in $k$-space ($k \in \mathbb{N}$). -/
theorem mem_range_facetPolyLM_iff_exists_ridge_cofactor (Δ : Geometry.SimplicialComplex ℝ E)
    {k : ℕ} (hfin : Δ.faces.Finite) (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k)
    (hdim : Module.finrank ℝ E = k) (hhered : Δ.IsHereditary k) (r d : ℕ)
    {p : Δ.facets → Module.polyFunSubmodule E d} :
    p ∈ LinearMap.range (Δ.facetPolyLM hpure hdim r d) ↔
      ∀ (σ σ' : Δ.facets), ((σ.val : Set E) ∩ (σ'.val : Set E)).ncard = k →
        ∃ ℓ : E →ᵃ[ℝ] ℝ, ℓ.linear ≠ 0 ∧ (∀ v ∈ (σ.val : Set E) ∩ (σ'.val : Set E), ℓ v = 0) ∧
          ∃ c ∈ Module.polyFunSubmodule E (d - (r + 1)), (d ≤ r → c = 0) ∧
            ∀ x : E, (p σ).val x - (p σ').val x = c x * (ℓ x) ^ (r + 1) := by
  rw [Δ.mem_range_facetPolyLM_iff_ridge_cofactor hfin hpure hdim hhered r d]
  cases k with
  | zero => exact ⟨fun _ σ σ' h ↦ absurd h (ncard_inter_ne_zero_of_finrank_zero Δ hdim σ σ'),
      fun _ σ σ' h ↦ absurd h (ncard_inter_ne_zero_of_finrank_zero Δ hdim σ σ')⟩
  | succ n =>
    classical
    refine ⟨fun huniv σ σ' hncard ↦ ?_, fun hex σ σ' hncard ℓ hℓne hℓ0 ↦ ?_⟩
    · have hcard : (σ.val ∩ σ'.val).card = n + 1 := by
        rwa [← Set.ncard_coe_finset, Finset.coe_inter]
      obtain ⟨ℓ, hℓne, hℓ0_fin⟩ := exists_ridge_affineMap (Nat.succ_pos n) hdim
        ((Δ.indep σ.property.1).mono Finset.inter_subset_left) hcard
      have hℓ0 : ∀ v ∈ (σ.val : Set E) ∩ (σ'.val : Set E), ℓ v = 0 :=
        fun v hv ↦ hℓ0_fin v (Finset.mem_coe.mp (Finset.coe_inter σ.val σ'.val ▸ hv))
      exact ⟨ℓ, hℓne, hℓ0, huniv σ σ' hncard ℓ hℓne hℓ0⟩
    · obtain ⟨ℓ₀, hℓ₀ne, hℓ₀0, c₀, hc₀_mem, hc₀_zero, hc₀_eq⟩ := hex σ σ' hncard
      have hcard : (σ.val ∩ σ'.val).card = n + 1 := by
          rwa [← Set.ncard_coe_finset, Finset.coe_inter]
      obtain ⟨a, _, ha_eq⟩ := ridge_affineMap_eq_smul_of_ker (Nat.succ_pos n) hdim
        ((Δ.indep σ.property.1).mono Finset.inter_subset_left) hcard hℓne hℓ₀ne
        (fun v hv ↦ hℓ0 v (Finset.coe_inter σ.val σ'.val ▸ Finset.mem_coe.mpr hv))
        (fun v hv ↦ hℓ₀0 v (Finset.coe_inter σ.val σ'.val ▸ Finset.mem_coe.mpr hv))
      refine ⟨(a ^ (r + 1)) • c₀, Submodule.smul_mem _ _ hc₀_mem,
        fun hdr ↦ by simp [hc₀_zero hdr], fun x ↦ ?_⟩
      rw [hc₀_eq x, ha_eq]; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

end BilleraCriterion

/-! ### 4. Planar Bow-Tie Complex and Non-Hereditary Sharpness Counterexamples -/

section BowTieCounterexample
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

private def bt10 : E₂ := WithLp.toLp 2 ![1, 0]

private def bt01 : E₂ := WithLp.toLp 2 ![0, 1]

private def btPts : Fin 3 → E₂ := ![0, bt10, bt01]

private lemma bt10_ne_zero : bt10 ≠ 0 := fun h ↦ by
  have := congrArg (fun x : E₂ ↦ x 0) h; simp [bt10] at this

private lemma btPts_injective : Function.Injective btPts := fun i j h ↦ by
  have h0 := congrArg (fun x : E₂ ↦ x 0) h; have h1 := congrArg (fun x : E₂ ↦ x 1) h
  fin_cases i <;> fin_cases j <;> simp [btPts, bt10, bt01] at h0 h1 ⊢

/-- Positive-quadrant triangle $\{(0, 0), (1, 0), (0, 1)\}$ of the planar bow-tie complex. -/
def bowTieFacetPos : Finset E₂ := Finset.univ.map ⟨btPts, btPts_injective⟩

theorem bowTieFacetPos_def :
    (bowTieFacetPos : Set E₂) = {0, WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]} := by
  ext x; simp only [bowTieFacetPos, Finset.coe_map, Finset.coe_univ, Set.image_univ,
    Function.Embedding.coeFn_mk, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [btPts, bt10, bt01], ?_⟩
  rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- Negative-quadrant triangle $\{(0, 0), (-1, 0), (0, -1)\}$ of the planar bow-tie complex. -/
def bowTieFacetNeg : Finset E₂ := bowTieFacetPos.map ⟨Neg.neg, neg_injective⟩

theorem bowTieFacetNeg_def :
    (bowTieFacetNeg : Set E₂) = {0, -WithLp.toLp 2 ![1, 0], -WithLp.toLp 2 ![0, 1]} := by
  ext x; simp only [bowTieFacetNeg, Finset.coe_map, Function.Embedding.coeFn_mk,
    bowTieFacetPos_def, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨by rintro ⟨_, rfl | rfl | rfl, rfl⟩ <;> simp, ?_⟩
  rintro (rfl | rfl | rfl)
  exacts [⟨0, Or.inl rfl, neg_zero⟩, ⟨_, Or.inr (Or.inl rfl), rfl⟩, ⟨_, Or.inr (Or.inr rfl), rfl⟩]

private lemma card_bowTieFacetPos : bowTieFacetPos.card = 3 := by simp [bowTieFacetPos]

private lemma card_bowTieFacetNeg : bowTieFacetNeg.card = 3 := by
  simp [bowTieFacetNeg, bowTieFacetPos]

private lemma affineIndependent_btPts : AffineIndependent ℝ btPts := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ btPts (Fin.last 2)]
  have heq : (fun i : {x : Fin 3 // x ≠ Fin.last 2} ↦ btPts i -ᵥ btPts (Fin.last 2)) ∘
      finSuccAboveEquiv (Fin.last 2) = ![(-bt01 : E₂), bt10 - bt01] := by
    ext j i; fin_cases j <;> simp [btPts, vsub_eq_sub, finSuccAboveEquiv_apply, Fin.succAbove]
  rw [← linearIndependent_equiv (finSuccAboveEquiv (Fin.last 2)), heq]
  refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_; rw [Fin.sum_univ_two] at hg
  have hc0 := congrArg (fun x : E₂ ↦ x 0) hg; have hc1 := congrArg (fun x : E₂ ↦ x 1) hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.add_apply,
    PiLp.smul_apply, PiLp.neg_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul, bt10, bt01]
    at hc0 hc1; fin_cases j <;> dsimp at hc0 hc1 ⊢ <;> linarith

private lemma affineIndependent_bowTieFacetPos : AffineIndependent ℝ ((↑) : bowTieFacetPos → E₂) :=
  affineIndependent_btPts.range.mono (by simp [bowTieFacetPos])

private lemma affineIndependent_bowTieFacetNeg :
    AffineIndependent ℝ ((↑) : bowTieFacetNeg → E₂) := by
  let negEquiv : E₂ ≃ᵃ[ℝ] E₂ := (LinearEquiv.neg ℝ).toAffineEquiv
  refine ((AffineMap.affineIndependent_iff negEquiv.toAffineMap negEquiv.injective).mpr
    affineIndependent_btPts).range.mono fun x hx ↦ ?_
  obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hy; exact ⟨i, by simpa [negEquiv, ← hi] using hyx⟩

private lemma bowTie_pos_nonneg {x : E₂} (hx : x ∈ convexHull ℝ (bowTieFacetPos : Set E₂)) :
    0 ≤ x 0 ∧ 0 ≤ x 1 :=
  convexHull_min (t := {y : E₂ | 0 ≤ y 0 ∧ 0 ≤ y 1})
    (fun y hy ↦ by rw [bowTieFacetPos_def] at hy; rcases hy with rfl | rfl | rfl <;> simp)
    (fun _ ha _ hb _ _ _ _ _ ↦ ⟨by simp [PiLp.add_apply, PiLp.smul_apply]; nlinarith [ha.1, hb.1],
      by simp [PiLp.add_apply, PiLp.smul_apply]; nlinarith [ha.2, hb.2]⟩) hx

private lemma bowTie_neg_nonpos {x : E₂} (hx : x ∈ convexHull ℝ (bowTieFacetNeg : Set E₂)) :
    x 0 ≤ 0 ∧ x 1 ≤ 0 :=
  convexHull_min (t := {y : E₂ | y 0 ≤ 0 ∧ y 1 ≤ 0})
    (fun y hy ↦ by rw [bowTieFacetNeg_def] at hy; rcases hy with rfl | rfl | rfl <;> simp)
    (fun _ ha _ hb _ _ _ _ _ ↦ ⟨by simp [PiLp.add_apply, PiLp.smul_apply]; nlinarith [ha.1, hb.1],
      by simp [PiLp.add_apply, PiLp.smul_apply]; nlinarith [ha.2, hb.2]⟩) hx

private lemma eq_zero_of_mem_convexHull_bowTie {x : E₂}
    (hp : x ∈ convexHull ℝ (bowTieFacetPos : Set E₂))
    (hn : x ∈ convexHull ℝ (bowTieFacetNeg : Set E₂)) : x = 0 := by
  have hp' := bowTie_pos_nonneg hp; have hn' := bowTie_neg_nonpos hn
  ext i; fin_cases i <;> simp <;> linarith

private lemma zero_mem_of_zero_mem_convexHull_sub_pos {s : Finset E₂} (hs : s ⊆ bowTieFacetPos)
    (h0 : (0 : E₂) ∈ convexHull ℝ (s : Set E₂)) : (0 : E₂) ∈ s := by
  by_contra hnot; have hconv : Convex ℝ {y : E₂ | 1 ≤ y 0 + y 1} := fun _ ha _ hb _ _ _ _ _ ↦ by
    change 1 ≤ _ at ha hb ⊢; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
  have hsub : (s : Set E₂) ⊆ {y | 1 ≤ y 0 + y 1} := fun y hy ↦ by
    have hyP : y ∈ (bowTieFacetPos : Set E₂) := hs hy; rw [bowTieFacetPos_def] at hyP
    rcases hyP with rfl | rfl | rfl
    exacts [absurd hy hnot, by change 1 ≤ _; simp, by change 1 ≤ _; simp]
  have h1 : 1 ≤ (0 : E₂) 0 + (0 : E₂) 1 := convexHull_min hsub hconv h0; simp at h1; linarith

private lemma zero_mem_of_zero_mem_convexHull_sub_neg {s : Finset E₂} (hs : s ⊆ bowTieFacetNeg)
    (h0 : (0 : E₂) ∈ convexHull ℝ (s : Set E₂)) : (0 : E₂) ∈ s := by
  by_contra hnot; have hconv : Convex ℝ {y : E₂ | y 0 + y 1 ≤ -1} := fun _ ha _ hb _ _ _ _ _ ↦ by
    change _ ≤ -1 at ha hb ⊢; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
  have hsub : (s : Set E₂) ⊆ {y | y 0 + y 1 ≤ -1} := fun y hy ↦ by
    have hyN : y ∈ (bowTieFacetNeg : Set E₂) := hs hy; rw [bowTieFacetNeg_def] at hyN
    rcases hyN with rfl | rfl | rfl
    exacts [absurd hy hnot, by change _ ≤ -1; simp, by change _ ≤ -1; simp]
  have h1 : (0 : E₂) 0 + (0 : E₂) 1 ≤ -1 := convexHull_min hsub hconv h0; simp at h1; linarith

private lemma bowTie_inter_pos_neg {s t : Finset E₂}
    (hs : s ⊆ bowTieFacetPos) (ht : t ⊆ bowTieFacetNeg) :
    convexHull ℝ (s : Set E₂) ∩ convexHull ℝ (t : Set E₂) ⊆
      convexHull ℝ ((s : Set E₂) ∩ (t : Set E₂)) := fun x ⟨hxs, hxt⟩ ↦ by
  have hx0 := eq_zero_of_mem_convexHull_bowTie (convexHull_mono hs hxs) (convexHull_mono ht hxt)
  exact hx0 ▸ subset_convexHull ℝ _ ⟨zero_mem_of_zero_mem_convexHull_sub_pos hs (hx0 ▸ hxs),
    zero_mem_of_zero_mem_convexHull_sub_neg ht (hx0 ▸ hxt)⟩

private lemma bowTie_inter_subset {s t : Finset E₂}
    (hs : s ⊆ bowTieFacetPos ∨ s ⊆ bowTieFacetNeg)
    (ht : t ⊆ bowTieFacetPos ∨ t ⊆ bowTieFacetNeg) :
    convexHull ℝ (s : Set E₂) ∩ convexHull ℝ (t : Set E₂) ⊆
      convexHull ℝ ((s : Set E₂) ∩ (t : Set E₂)) := by
  rcases hs with hs | hs <;> rcases ht with ht | ht
  exacts [(affineIndependent_bowTieFacetPos.convexHull_inter hs ht).symm.subset,
    bowTie_inter_pos_neg hs ht, by simpa only [Set.inter_comm] using bowTie_inter_pos_neg ht hs,
    (affineIndependent_bowTieFacetNeg.convexHull_inter hs ht).symm.subset]

/-- The planar **bow-tie simplicial complex** in $\mathbb{R}^2$, generated by
$\{(0, 0), (1, 0), (0, 1)\}$ and $\{(0, 0), (-1, 0), (0, -1)\}$. -/
def bowTieComplex : Geometry.SimplicialComplex ℝ E₂ where
  faces := {s : Finset E₂ | s.Nonempty ∧ (s ⊆ bowTieFacetPos ∨ s ⊆ bowTieFacetNeg)}
  isRelLowerSet_faces := fun _ hs ↦ ⟨hs.1, fun _ hts ht ↦ ⟨ht, hs.2.imp hts.trans hts.trans⟩⟩
  indep := fun hs ↦ hs.2.elim (fun h ↦ affineIndependent_bowTieFacetPos.mono h)
    (fun h ↦ affineIndependent_bowTieFacetNeg.mono h)
  inter_subset_convexHull := fun hs ht ↦ bowTie_inter_subset hs.2 ht.2

theorem bowTieComplex_def {s : Finset E₂} :
    s ∈ bowTieComplex.faces ↔ s.Nonempty ∧ (s ⊆ bowTieFacetPos ∨ s ⊆ bowTieFacetNeg) := by rfl

private lemma bowTieFacetPos_mem_faces : bowTieFacetPos ∈ bowTieComplex.faces :=
  bowTieComplex_def.mpr ⟨⟨0, by simp [← Finset.mem_coe, bowTieFacetPos_def]⟩,
    Or.inl Finset.Subset.rfl⟩

private lemma bowTieFacetNeg_mem_faces : bowTieFacetNeg ∈ bowTieComplex.faces :=
  bowTieComplex_def.mpr ⟨⟨0, by simp [← Finset.mem_coe, bowTieFacetNeg_def]⟩,
    Or.inr Finset.Subset.rfl⟩

/-- The bow-tie complex has finitely many faces. -/
theorem finite_faces_bowTieComplex : bowTieComplex.faces.Finite := by
  classical
  exact ((bowTieFacetPos.powerset.finite_toSet).union
    (bowTieFacetNeg.powerset.finite_toSet)).subset fun _ hs ↦
      (bowTieComplex_def.mp hs).2.imp Finset.mem_powerset.mpr Finset.mem_powerset.mpr

private lemma bowTie_inter_eq_singleton_zero :
    (bowTieFacetPos : Set E₂) ∩ (bowTieFacetNeg : Set E₂) = {0} := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hp, hn⟩ ↦
      eq_zero_of_mem_convexHull_bowTie (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hn),
    fun hx ↦ by subst hx; exact ⟨by simp [bowTieFacetPos_def], by simp [bowTieFacetNeg_def]⟩⟩

private lemma bowTieFacetPos_ne_bowTieFacetNeg : bowTieFacetPos ≠ bowTieFacetNeg := fun heq ↦ by
  have hmem : bt10 ∈ (bowTieFacetPos : Set E₂) := by simp [bowTieFacetPos_def, bt10]
  have hmem' : bt10 ∈ (bowTieFacetPos : Set E₂) ∩ (bowTieFacetNeg : Set E₂) := ⟨hmem, heq ▸ hmem⟩
  rw [bowTie_inter_eq_singleton_zero, Set.mem_singleton_iff] at hmem'; exact bt10_ne_zero hmem'

/-- The facets of `bowTieComplex` are precisely `bowTieFacetPos` and `bowTieFacetNeg`. -/
theorem facets_bowTieComplex : bowTieComplex.facets = {bowTieFacetPos, bowTieFacetNeg} := by
  ext s; rw [mem_facets]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hs, hmax⟩ ↦ (bowTieComplex_def.mp hs).2.imp
    (hmax _ bowTieFacetPos_mem_faces) (hmax _ bowTieFacetNeg_mem_faces), ?_⟩
  rintro (rfl | rfl)
  · refine ⟨bowTieFacetPos_mem_faces, fun t ht hsub ↦ (bowTieComplex_def.mp ht).2.elim
      (Finset.Subset.antisymm hsub) fun htN ↦ ?_⟩
    have h10 : bt10 ∈ (bowTieFacetPos : Set E₂) ∩ (bowTieFacetNeg : Set E₂) :=
      ⟨by simp [bowTieFacetPos_def, bt10],
        htN (hsub (by simp [← Finset.mem_coe, bowTieFacetPos_def, bt10]))⟩
    rw [bowTie_inter_eq_singleton_zero, Set.mem_singleton_iff] at h10; exact absurd h10 bt10_ne_zero
  · refine ⟨bowTieFacetNeg_mem_faces, fun t ht hsub ↦ (bowTieComplex_def.mp ht).2.elim
      (fun htP ↦ ?_) (Finset.Subset.antisymm hsub)⟩
    have h10 : (-bt10 : E₂) ∈ (bowTieFacetPos : Set E₂) ∩ (bowTieFacetNeg : Set E₂) :=
      ⟨htP (hsub (by simp [← Finset.mem_coe, bowTieFacetNeg_def, bt10])),
        by simp [bowTieFacetNeg_def, bt10]⟩
    rw [bowTie_inter_eq_singleton_zero, Set.mem_singleton_iff] at h10
    exact absurd h10 (neg_ne_zero.mpr bt10_ne_zero)

/-- The bow-tie complex is pure of dimension $2$. -/
theorem isPure_bowTieComplex : bowTieComplex.toPreAbstractSimplicialComplex.IsPure 2 := by
  rw [PreAbstractSimplicialComplex.isPure_iff]; intro s hs
  exact (bowTieComplex_def.mp hs).2.elim
    (fun hsP ↦ ⟨bowTieFacetPos, bowTieFacetPos_mem_faces, hsP, card_bowTieFacetPos⟩)
    (fun hsN ↦ ⟨bowTieFacetNeg, bowTieFacetNeg_mem_faces, hsN, card_bowTieFacetNeg⟩)

/-- No two facets of `bowTieComplex` intersect in cardinality $2$. -/
theorem ncard_inter_ne_two_of_mem_facets_bowTieComplex {σ σ' : Finset E₂}
    (hσ : σ ∈ bowTieComplex.facets) (hσ' : σ' ∈ bowTieComplex.facets) :
    ((σ : Set E₂) ∩ (σ' : Set E₂)).ncard ≠ 2 := by
  rw [facets_bowTieComplex] at hσ hσ'
  rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
  exacts [by rw [Set.inter_self, Set.ncard_coe_finset, card_bowTieFacetPos]; omega,
    by rw [bowTie_inter_eq_singleton_zero, Set.ncard_singleton]; omega,
    by rw [Set.inter_comm, bowTie_inter_eq_singleton_zero, Set.ncard_singleton]; omega,
    by rw [Set.inter_self, Set.ncard_coe_finset, card_bowTieFacetNeg]; omega]

/-- The planar bow-tie complex is **not** hereditary of dimension $2$. -/
theorem not_isHereditary_bowTieComplex : ¬ bowTieComplex.IsHereditary 2 := by
  intro hhered
  have h0P : ({0} : Finset E₂) ⊆ bowTieFacetPos := fun x hx ↦ by
    rw [Finset.mem_singleton.mp hx, ← Finset.mem_coe, bowTieFacetPos_def]; exact Or.inl rfl
  have h0N : ({0} : Finset E₂) ⊆ bowTieFacetNeg := fun x hx ↦ by
    rw [Finset.mem_singleton.mp hx, ← Finset.mem_coe, bowTieFacetNeg_def]; exact Or.inl rfl
  obtain ⟨l, hhead, hlast, hmem, hchain⟩ := hhered {0}
    (bowTieComplex_def.mpr ⟨Finset.singleton_nonempty 0, Or.inl h0P⟩) bowTieFacetPos
    (by simp [facets_bowTieComplex]) bowTieFacetNeg (by simp [facets_bowTieComplex]) h0P h0N
  have hall : ∀ τ ∈ l, τ = bowTieFacetPos :=
    List.IsChain.induction (fun τ ↦ τ = bowTieFacetPos) l (List.IsChain.iff_mem.mp hchain)
      (fun τ₁ τ₂ hrel _ ↦ absurd hrel.2.2 (ncard_inter_ne_two_of_mem_facets_bowTieComplex
        (hmem τ₁ hrel.1).1 (hmem τ₂ hrel.2.1).1))
      (fun hne ↦ Option.some.inj ((List.head?_eq_some_head hne).symm.trans hhead))
  exact bowTieFacetPos_ne_bowTieFacetNeg (hall bowTieFacetNeg (List.mem_of_getLast? hlast)).symm

/-- **Non-Hereditary Sharpness ($r = 0, d = 0$)**: assigning $1$ on `bowTieFacetPos` and $0$ on
`bowTieFacetNeg` vacuously satisfies ridge cofactors yet fails $S^0_0(\Delta_{\mathrm{bow}})$. -/
theorem bowTieComplex_cofactor_counterexample_c0 :
    ∃ p : bowTieComplex.facets → Module.polyFunSubmodule E₂ 0,
      (∀ (σ σ' : bowTieComplex.facets), ((σ.val : Set E₂) ∩ (σ'.val : Set E₂)).ncard = 2 →
        ∀ ℓ : E₂ →ᵃ[ℝ] ℝ, ℓ.linear ≠ 0 → (∀ v ∈ (σ.val : Set E₂) ∩ (σ'.val : Set E₂), ℓ v = 0) →
          ∃ c ∈ Module.polyFunSubmodule E₂ 0, c = 0 ∧ ∀ x : E₂, (p σ).val x - (p σ').val x =
            c x * (ℓ x) ^ 1) ∧ p ∉ LinearMap.range (bowTieComplex.facetPolyLM isPure_bowTieComplex
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) 0 0) := by
  classical
  let p : bowTieComplex.facets → Module.polyFunSubmodule E₂ 0 := fun σ ↦
    if σ.val = bowTieFacetPos then ⟨fun _ ↦ 1, Module.mem_polyFunSubmodule_zero_iff.mpr ⟨1, rfl⟩⟩
    else 0
  refine ⟨p, fun σ σ' h ↦ absurd h
      (ncard_inter_ne_two_of_mem_facets_bowTieComplex σ.property σ'.property),
    fun hmem ↦ ?_⟩
  have heq := ((bowTieComplex.mem_range_facetPolyLM_zero_iff finite_faces_bowTieComplex
    isPure_bowTieComplex (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) 0).mp hmem)
    ⟨bowTieFacetPos, by simp [facets_bowTieComplex]⟩
    ⟨bowTieFacetNeg, by simp [facets_bowTieComplex]⟩ 0
    ⟨subset_convexHull ℝ _ (by simp [bowTieFacetPos_def]),
      subset_convexHull ℝ _ (by simp [bowTieFacetNeg_def])⟩
  simp [p, bowTieFacetPos_ne_bowTieFacetNeg.symm] at heq

/-- **Non-Hereditary Sharpness ($r = 1, d = 1$)**: assigning $x_1$ on `bowTieFacetPos` and $0$ on
`bowTieFacetNeg` lies in $S^0_1(\Delta_{\mathrm{bow}})$ and vacuously satisfies $C^1$ ridge
cofactors, yet fails to lie in $S^1_1(\Delta_{\mathrm{bow}})$. -/
theorem bowTieComplex_cofactor_counterexample_c1 :
    ∃ p : bowTieComplex.facets → Module.polyFunSubmodule E₂ 1,
      p ∈ LinearMap.range (bowTieComplex.facetPolyLM isPure_bowTieComplex
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) 0 1) ∧
      (∀ (σ σ' : bowTieComplex.facets), ((σ.val : Set E₂) ∩ (σ'.val : Set E₂)).ncard = 2 →
        ∀ ℓ : E₂ →ᵃ[ℝ] ℝ, ℓ.linear ≠ 0 → (∀ v ∈ (σ.val : Set E₂) ∩ (σ'.val : Set E₂), ℓ v = 0) →
          ∃ c ∈ Module.polyFunSubmodule E₂ 0, c = 0 ∧ ∀ x : E₂, (p σ).val x - (p σ').val x =
            c x * (ℓ x) ^ 2) ∧ p ∉ LinearMap.range (bowTieComplex.facetPolyLM isPure_bowTieComplex
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) 1 1) := by
  classical
  have hx0_mem : (fun x : E₂ ↦ x 0) ∈ Module.polyFunSubmodule E₂ 1 := by
    rw [Module.mem_polyFunSubmodule_euclidean_iff]; refine ⟨MvPolynomial.X 0, ?_, fun x ↦ by simp⟩
    rw [MvPolynomial.X]; exact MvPolynomial.monomial_mem_restrictTotalDegree (by simp) 1
  let p : bowTieComplex.facets → Module.polyFunSubmodule E₂ 1 :=
    fun σ ↦ if σ.val = bowTieFacetPos then ⟨fun x ↦ x 0, hx0_mem⟩ else 0
  have hP_fac : bowTieFacetPos ∈ bowTieComplex.facets := by simp [facets_bowTieComplex]
  have hN_fac : bowTieFacetNeg ∈ bowTieComplex.facets := by simp [facets_bowTieComplex]
  refine ⟨p, ?_, fun σ σ' h ↦ absurd h
      (ncard_inter_ne_two_of_mem_facets_bowTieComplex σ.property σ'.property),
    fun hmem ↦ ?_⟩
  · rw [bowTieComplex.mem_range_facetPolyLM_zero_iff finite_faces_bowTieComplex
      isPure_bowTieComplex (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) 1]
    rintro ⟨σ, hσ⟩ ⟨σ', hσ'⟩ x ⟨hxσ, hxσ'⟩
    have hσc := hσ; have hσ'c := hσ'; rw [facets_bowTieComplex] at hσc hσ'c
    rcases hσc with rfl | rfl <;> rcases hσ'c with rfl | rfl
    exacts [rfl,
      by simp [p, eq_zero_of_mem_convexHull_bowTie hxσ hxσ', bowTieFacetPos_ne_bowTieFacetNeg.symm],
      by simp [p, eq_zero_of_mem_convexHull_bowTie hxσ' hxσ, bowTieFacetPos_ne_bowTieFacetNeg.symm],
      rfl]
  · have hmatch := (bowTieComplex.mem_range_facetPolyLM_iff finite_faces_bowTieComplex
      isPure_bowTieComplex (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) 1 1).mp hmem
    have heq := congrArg (fun L ↦ L (fun _ ↦ bt10)) (hmatch ⟨bowTieFacetPos, hP_fac⟩
      ⟨bowTieFacetNeg, hN_fac⟩ 0 ⟨subset_convexHull ℝ _ (by simp [bowTieFacetPos_def]),
        subset_convexHull ℝ _ (by simp [bowTieFacetNeg_def])⟩ 1 le_rfl)
    let clm0 : E₂ →L[ℝ] ℝ := EuclideanSpace.proj 0; let clmZ : E₂ →L[ℝ] ℝ := 0
    have hpP : (p ⟨bowTieFacetPos, hP_fac⟩).val = clm0 := by ext x; simp [p, clm0]
    have hpN : (p ⟨bowTieFacetNeg, hN_fac⟩).val = clmZ := by
      ext x; simp [p, clmZ, bowTieFacetPos_ne_bowTieFacetNeg.symm]
    rw [hpP, hpN, iteratedFDeriv_one_apply, iteratedFDeriv_one_apply, clm0.fderiv, clmZ.fderiv]
      at heq; simp [clm0, clmZ, bt10] at heq

end BowTieCounterexample

end Geometry.SimplicialComplex
