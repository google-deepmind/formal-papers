/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding

import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Sobolev Embedding on Bounded Open Lipschitz Domains

Under standard Lean axioms, this module establishes the Rellich--Sobolev embedding and norm
inequalities on bounded open Lipschitz domains in finite-dimensional real inner product spaces and
Euclidean spaces `EuclideanSpace ℝ (Fin N)`:

1. **Canonical Euclidean coordinate-split isometries**:
   `EuclideanSpace.finSuccSplitEquiv` and `EuclideanSpace.finSplitEquiv` identify
   `EuclideanSpace ℝ (Fin (n + 1))` and `EuclideanSpace ℝ (Fin N)` ($N \ge 1$) linearly and
   isometrically with `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))` and
   `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))`.
2. **Real-exponent Sobolev conjugate identities**:
   `MeasureTheory.sobolevConjugateExponent_pos`,
   `MeasureTheory.one_le_ofReal_sobolevConjugateExponent`, and
   `MeasureTheory.inv_ofReal_sobolevConjugateExponent_add_inv_eq` convert the real subcritical
   Sobolev exponent $p^* = np/(n - p)$ ($1 \le p < n$) into the extended-real relation
   $(p^*)^{-1} + n^{-1} = p^{-1}$.
3. **Sobolev embedding and positive-constant norm inequalities on bounded Lipschitz domains**:
   `TauCeti.W1p.exists_sobolevEmbeddingL_of_isLipschitzDomainWith_image`,
   `TauCeti.W1p.memLp_value_of_isLipschitzDomainWith_image`,
   `TauCeti.W1p.exists_pos_eLpNorm_toReal_value_le_of_isLipschitzDomainWith_image`, and
   `TauCeti.W1p.exists_pos_eLpNorm_toReal_value_le_norm_of_isLipschitzDomainWith_image` transport
   the continuous linear embedding $W^{1,p}(\Omega) \to L^{p^*}(\Omega)$ and positive-constant
   Sobolev estimates along any affine isometry equivalence
   $F \simeq^{\mathrm{ai}} \mathbb{R} \times E$, with direct real-exponent specializations
   (`TauCeti.W1p.exists_pos_sobolev_ineq_of_isLipschitzDomainWith`,
   `TauCeti.W1p.exists_pos_sobolev_ineq_euclidean_of_isLipschitzDomainWith`) and a unit-disk
   specialization (`TauCeti.W1p.exists_pos_sobolev_ineq_unitBall_fin_two`).

## Main declarations

* `EuclideanSpace.finSuccSplitEquiv`, `EuclideanSpace.finSuccSplitEquiv_def`,
  `EuclideanSpace.fst_finSuccSplitEquiv`, `EuclideanSpace.snd_finSuccSplitEquiv`,
  `EuclideanSpace.finSuccSplitEquiv_symm_apply`, `EuclideanSpace.finSplitEquiv`,
  `EuclideanSpace.finSplitEquiv_def`, `EuclideanSpace.fst_finSplitEquiv`,
  `EuclideanSpace.snd_finSplitEquiv`.
* `MeasureTheory.sobolevConjugateExponent_pos`,
  `MeasureTheory.one_le_ofReal_sobolevConjugateExponent`,
  `MeasureTheory.inv_ofReal_sobolevConjugateExponent_add_inv_eq`.
* `TauCeti.W1p.exists_sobolevEmbeddingL_of_isLipschitzDomainWith_image`,
  `TauCeti.W1p.memLp_value_of_isLipschitzDomainWith_image`,
  `TauCeti.W1p.exists_pos_eLpNorm_toReal_value_le_of_isLipschitzDomainWith_image`,
  `TauCeti.W1p.exists_pos_eLpNorm_toReal_value_le_norm_of_isLipschitzDomainWith_image`,
  `TauCeti.W1p.memLp_value_realExponent_of_isLipschitzDomainWith`,
  `TauCeti.W1p.exists_pos_sobolev_ineq_of_isLipschitzDomainWith`,
  `TauCeti.W1p.exists_pos_sobolev_norm_ineq_of_isLipschitzDomainWith`,
  `TauCeti.W1p.memLp_value_euclidean_of_isLipschitzDomainWith`,
  `TauCeti.W1p.exists_sobolevEmbeddingL_euclidean_of_isLipschitzDomainWith`,
  `TauCeti.W1p.exists_pos_sobolev_ineq_euclidean_of_isLipschitzDomainWith`,
  `TauCeti.W1p.exists_pos_sobolev_norm_ineq_euclidean_of_isLipschitzDomainWith`,
  `TauCeti.W1p.exists_pos_sobolev_ineq_unitBall_fin_two`.

## References

* S. L. Sobolev, On a theorem of functional analysis, Mat. Sb. 4 (1938), 471--497.
* T. Aubin, Espaces de Sobolev sur les variétés riemanniennes, Bull. Sci. Math. 100 (1976),
  149--173.
* L. C. Evans, Partial Differential Equations, 2nd ed., Section 5.6.1, Theorem 2.
* Tiziano Granucci, *On the local everywhere H\"older continuity for weak solutions of a class
  of not convex vectorial problems of the Calculus of Variations*, arXiv:2302.02387 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace EuclideanSpace

/-- Canonical linear isometry equivalence identifying `EuclideanSpace ℝ (Fin (n + 1))` with
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))` by separating the zeroth coordinate from the tail. -/
@[expose] def finSuccSplitEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) where
  toFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 fun i : Fin n ↦ x i.succ)
  invFun z := WithLp.toLp 2 (Fin.cons z.fst fun i : Fin n ↦ z.snd i)
  left_inv x := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv z := by
    apply WithLp.ofLp_injective 2
    ext1
    · simp
    · ext j
      simp
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    ext1
    · simp
    · ext j
      simp
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    ext1
    · simp
    · ext j
      simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]

/-- Definitional unfolding of `EuclideanSpace.finSuccSplitEquiv`. -/
theorem finSuccSplitEquiv_def (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    finSuccSplitEquiv n x = WithLp.toLp 2 (x 0, WithLp.toLp 2 fun i : Fin n ↦ x i.succ) :=
  rfl

/-- The normal coordinate of `EuclideanSpace.finSuccSplitEquiv` is the zeroth coordinate. -/
@[simp, grind =]
theorem fst_finSuccSplitEquiv (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (finSuccSplitEquiv n x).fst = x 0 :=
  rfl

/-- The tangential component of `EuclideanSpace.finSuccSplitEquiv` is the tail vector. -/
@[simp, grind =]
theorem snd_finSuccSplitEquiv (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (finSuccSplitEquiv n x).snd = WithLp.toLp 2 fun i : Fin n ↦ x i.succ :=
  rfl

/-- Inverse evaluation of `EuclideanSpace.finSuccSplitEquiv`. -/
@[simp, grind =]
theorem finSuccSplitEquiv_symm_apply (n : ℕ) (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    (finSuccSplitEquiv n).symm z = WithLp.toLp 2 (Fin.cons z.fst fun i : Fin n ↦ z.snd i) :=
  rfl

private def finCongrEquiv {m k : ℕ} (h : m = k) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun x := WithLp.toLp 2 fun i : Fin k ↦ x (finCongr h.symm i)
  invFun y := WithLp.toLp 2 fun i : Fin m ↦ y (finCongr h i)
  left_inv x := by
    ext i
    simp
  right_inv y := by
    ext i
    simp
  map_add' x y := by
    ext i
    simp
  map_smul' c x := by
    ext i
    simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    exact Equiv.sum_comp (finCongr h.symm) fun j ↦ x j ^ 2

/-- Canonical linear isometry equivalence identifying `EuclideanSpace ℝ (Fin N)` ($N \ge 1$) with
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))` by separating the zeroth coordinate. -/
def finSplitEquiv {N : ℕ} (hN : 1 ≤ N) :
    EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))) :=
  (finCongrEquiv (Nat.sub_add_cancel hN).symm).trans (finSuccSplitEquiv (N - 1))

/-- Definitional unfolding of `EuclideanSpace.finSplitEquiv`. -/
theorem finSplitEquiv_def {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    finSplitEquiv hN x =
      WithLp.toLp 2
        (x ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩,
          WithLp.toLp 2 fun i : Fin (N - 1) ↦ x ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) := by
  apply WithLp.ofLp_injective 2
  ext1
  · simp [finSplitEquiv, finCongrEquiv, finSuccSplitEquiv]
    rfl
  · ext j
    simp [finSplitEquiv, finCongrEquiv, finSuccSplitEquiv]
    rfl

/-- The normal coordinate of `EuclideanSpace.finSplitEquiv` is the zeroth coordinate. -/
@[simp, grind =]
theorem fst_finSplitEquiv {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    (finSplitEquiv hN x).fst = x ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩ := by
  simp [finSplitEquiv_def]

/-- The tangential component of `EuclideanSpace.finSplitEquiv` is the tail vector. -/
@[simp, grind =]
theorem snd_finSplitEquiv {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    (finSplitEquiv hN x).snd =
      WithLp.toLp 2 fun i : Fin (N - 1) ↦ x ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ := by
  simp [finSplitEquiv_def]

end EuclideanSpace

namespace MeasureTheory

/-- Positivity of the critical Sobolev conjugate exponent $p^* = np / (n - p)$ for $1 \le p < n$. -/
theorem sobolevConjugateExponent_pos {n : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpn : p < n) :
    0 < (n : ℝ) * p / ((n : ℝ) - p) := by
  have hp : 0 < p := zero_lt_one.trans_le hp1
  have hn : 0 < (n : ℝ) := hp.trans hpn
  have hsub : 0 < (n : ℝ) - p := sub_pos.2 hpn
  positivity

/-- For $1 \le p < n$, the critical Sobolev conjugate $p^* = np/(n - p)$ satisfies
$1 \le \mathrm{ofReal}(p^*)$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem one_le_ofReal_sobolevConjugateExponent {n : ℕ} {p pstar : ℝ}
    (hp1 : 1 ≤ p) (hpn : p < n) (hpstar : pstar = (n : ℝ) * p / ((n : ℝ) - p)) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal pstar := by
  refine ENNReal.one_le_ofReal.2 ?_
  have hp : 0 < p := zero_lt_one.trans_le hp1
  have hsub : 0 < (n : ℝ) - p := sub_pos.2 hpn
  rw [hpstar, le_div_iff₀ hsub]
  nlinarith

/-- For $1 \le p < n$ and $p^* = np/(n - p)$, the extended-real exponents satisfy
$(p^*)^{-1} + n^{-1} = p^{-1}$. -/
theorem inv_ofReal_sobolevConjugateExponent_add_inv_eq {n : ℕ} {p pstar : ℝ}
    (hp1 : 1 ≤ p) (hpn : p < n) (hpstar : pstar = (n : ℝ) * p / ((n : ℝ) - p)) :
    (ENNReal.ofReal pstar)⁻¹ + (n : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹ := by
  have hp : 0 < p := zero_lt_one.trans_le hp1
  have hn : 0 < (n : ℝ) := hp.trans hpn
  have hsub : 0 < (n : ℝ) - p := sub_pos.2 hpn
  have hpstar_pos : 0 < pstar := hpstar ▸ sobolevConjugateExponent_pos hp1 hpn
  have hreal : pstar⁻¹ + (n : ℝ)⁻¹ = p⁻¹ := by
    rw [hpstar, inv_div]
    field_simp [hn.ne', hp.ne']
    ring
  rw [← ENNReal.ofReal_inv_of_pos hpstar_pos, ← ENNReal.ofReal_natCast n,
    ← ENNReal.ofReal_inv_of_pos hn, ← ENNReal.ofReal_add (inv_nonneg.2 hpstar_pos.le)
      (inv_nonneg.2 hn.le), hreal, ENNReal.ofReal_inv_of_pos hp]

end MeasureTheory

namespace TauCeti.W1p

section AffineIsometryDomain

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens F} {L : ℝ≥0} {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Sobolev embedding on bounded open Lipschitz domains via affine isometry.** If
$g : F \simeq^{\mathrm{ai}} \mathbb{R} \times E$ maps a bounded open domain $\Omega \subseteq F$
onto a Lipschitz domain, $1 \le p$, and $(p^*)^{-1} + (\dim F)^{-1} = p^{-1}$ with $p^* < \infty$,
then inclusion defines a continuous linear operator $W^{1,p}(\Omega) \to L^{p^*}(\Omega)$. -/
theorem exists_sobolevEmbeddingL_of_isLipschitzDomainWith_image
    (g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (Module.finrank ℝ F : ℝ≥0∞)⁻¹ = p⁻¹)
    (hΩ : (g '' (Ω : Set F)).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set F)) :
    let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
    ∃ S : W1p volume Ω p →L[ℝ] Lp ℝ pstar (volume.restrict (Ω : Set F)),
      ∀ u, S u =ᵐ[volume.restrict (Ω : Set F)] W1p.value u := by
  let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
  let Ω' : Opens (WithLp 2 (ℝ × E)) := ⟨g '' (Ω : Set F), g.toHomeomorph.isOpen_image.2 Ω.isOpen⟩
  have hfinrank : Module.finrank ℝ F = Module.finrank ℝ (WithLp 2 (ℝ × E)) :=
    g.linearIsometryEquiv.toLinearEquiv.finrank_eq
  have hexp' : pstar⁻¹ + (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹ = p⁻¹ := by
    rwa [← hfinrank]
  have hb' : IsBounded (Ω' : Set (WithLp 2 (ℝ × E))) :=
    g.isometry.lipschitzWith.isBounded_image hb
  obtain ⟨S', hS'⟩ := W1p.exists_sobolevEmbeddingL_of_isLipschitzDomainWith hpstar hexp' hΩ hb'
  have hΩ'Ω : (Ω' : Set (WithLp 2 (ℝ × E))) = g.symm ⁻¹' (Ω : Set F) :=
    congrFun (Set.image_eq_preimage_of_inverse g.left_inv g.right_inv) (Ω : Set F)
  have hΩΩ' : (Ω : Set F) = g ⁻¹' (Ω' : Set (WithLp 2 (ℝ × E))) :=
    (Set.preimage_image_eq _ g.injective).symm
  let Ψ : W1p volume Ω p →L[ℝ] W1p volume Ω' p := W1p.compAffineIsometryEquivL g.symm hΩ'Ω
  have hmp : MeasurePreserving g (volume.restrict (Ω : Set F))
      (volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))) := by
    have h := g.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
    rwa [← hΩΩ'] at h
  let Φ : Lp ℝ pstar (volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))) →L[ℝ]
      Lp ℝ pstar (volume.restrict (Ω : Set F)) :=
    (Lp.compMeasurePreservingₗᵢ ℝ g hmp).toContinuousLinearMap
  refine ⟨Φ.comp (S'.comp Ψ), fun u ↦ ?_⟩
  have h1 : (Φ (S' (Ψ u)) : F → ℝ) =ᵐ[volume.restrict (Ω : Set F)] fun x ↦ S' (Ψ u) (g x) :=
    Lp.coeFn_compMeasurePreserving (S' (Ψ u)) hmp
  have h2 : (fun x ↦ S' (Ψ u) (g x)) =ᵐ[volume.restrict (Ω : Set F)]
      fun x ↦ W1p.value (Ψ u) (g x) :=
    hmp.quasiMeasurePreserving.ae_eq_comp (hS' (Ψ u))
  have h3 : (fun x ↦ W1p.value (Ψ u) (g x)) =ᵐ[volume.restrict (Ω : Set F)]
      fun x ↦ W1p.value u (g.symm (g x)) :=
    hmp.quasiMeasurePreserving.ae_eq_comp (W1p.value_compAffineIsometryEquivL_ae g.symm hΩ'Ω u)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hx1, hx2, hx3,
    g.symm_apply_apply]

/-- **Critical Sobolev integrability on bounded open Lipschitz domains via affine isometry.** -/
theorem memLp_value_of_isLipschitzDomainWith_image
    (g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (Module.finrank ℝ F : ℝ≥0∞)⁻¹ = p⁻¹)
    (hΩ : (g '' (Ω : Set F)).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set F)) (u : W1p volume Ω p) :
    MemLp (W1p.value u : F → ℝ) pstar (volume.restrict (Ω : Set F)) := by
  let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
  obtain ⟨S, hS⟩ := exists_sobolevEmbeddingL_of_isLipschitzDomainWith_image g hpstar hexp hΩ hb
  exact (Lp.memLp (S u)).ae_eq (hS u)

/-- **Positive-constant Sobolev norm inequality on bounded open Lipschitz domains via affine
isometry.** There exists $C > 0$ depending only on $F, E, g, p, \Omega$ such that
$\|u\|_{L^{p^*}(\Omega)} \le C \|u\|_{W^{1,p}(\Omega)}$ for all $u \in W^{1,p}(\Omega)$. -/
theorem exists_pos_eLpNorm_toReal_value_le_norm_of_isLipschitzDomainWith_image
    (g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (Module.finrank ℝ F : ℝ≥0∞)⁻¹ = p⁻¹)
    (hΩ : (g '' (Ω : Set F)).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set F)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume Ω p,
      (eLpNorm (W1p.value u : F → ℝ) pstar (volume.restrict (Ω : Set F))).toReal ≤ C * ‖u‖ := by
  let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
  obtain ⟨S, hS⟩ := exists_sobolevEmbeddingL_of_isLipschitzDomainWith_image g hpstar hexp hΩ hb
  refine ⟨‖S‖ + 1, by positivity, fun u ↦ ?_⟩
  have heq :
      (eLpNorm (W1p.value u : F → ℝ) pstar (volume.restrict (Ω : Set F))).toReal = ‖S u‖ := by
    rw [← eLpNorm_congr_ae (hS u), ← Lp.norm_def]
  rw [heq]
  calc ‖S u‖ ≤ ‖S‖ * ‖u‖ := S.le_opNorm u
    _ ≤ (‖S‖ + 1) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg u)

/-- **Positive-constant Rellich--Sobolev immersion inequality on bounded open Lipschitz domains via
affine isometry.** There exists $C > 0$ depending only on $F, E, g, p, \Omega$ such that
$\|u\|_{L^{p^*}(\Omega)} \le C (\|u\|_{L^p(\Omega)} + \|\nabla u\|_{L^p(\Omega)})$ for all
$u \in W^{1,p}(\Omega)$. -/
theorem exists_pos_eLpNorm_toReal_value_le_of_isLipschitzDomainWith_image
    (g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (Module.finrank ℝ F : ℝ≥0∞)⁻¹ = p⁻¹)
    (hΩ : (g '' (Ω : Set F)).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set F)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume Ω p,
      (eLpNorm (W1p.value u : F → ℝ) pstar (volume.restrict (Ω : Set F))).toReal ≤
        C * (‖W1p.value u‖ + ‖W1p.gradient u‖) := by
  obtain ⟨C, hCpos, hC⟩ :=
    exists_pos_eLpNorm_toReal_value_le_norm_of_isLipschitzDomainWith_image g hpstar hexp hΩ hb
  refine ⟨C, hCpos, fun u ↦ (hC u).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (W1p.norm_le_norm_value_add_norm_gradient u) hCpos.le

end AffineIsometryDomain

section RealExponentProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}

/-- **Critical Sobolev integrability with real exponents on bounded Lipschitz domains.** For
$1 \le p < \dim(\mathbb{R} \times E)$ and $p^* = np / (n - p)$, every
$u \in W^{1,p}(\Omega)$ lies in $L^{p^*}(\Omega)$. -/
theorem memLp_value_realExponent_of_isLipschitzDomainWith
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {p pstar : ℝ} (hp1 : 1 ≤ p) (hpn : p < Module.finrank ℝ (WithLp 2 (ℝ × E)))
    (hpstar : pstar = (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) * p /
      ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) - p)) :
    let _ := Fact.mk (ENNReal.one_le_ofReal.2 hp1)
    ∀ u : W1p volume Ω (ENNReal.ofReal p),
      MemLp (W1p.value u : WithLp 2 (ℝ × E) → ℝ) (ENNReal.ofReal pstar)
        (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) := by
  intro _ u
  have hΩ' : ((AffineIsometryEquiv.refl ℝ (WithLp 2 (ℝ × E))) ''
      (Ω : Set (WithLp 2 (ℝ × E)))).IsLipschitzDomainWith L := by
    simpa using hΩ
  exact memLp_value_of_isLipschitzDomainWith_image (AffineIsometryEquiv.refl ℝ _)
    ENNReal.ofReal_ne_top (inv_ofReal_sobolevConjugateExponent_add_inv_eq hp1 hpn hpstar)
    hΩ' hb u

/-- **Positive-constant Sobolev norm inequality with real exponents on bounded Lipschitz
domains.** For $1 \le p < \dim(\mathbb{R} \times E)$ and $p^* = np / (n - p)$, there exists
$C > 0$ such that $\|u\|_{L^{p^*}(\Omega)} \le C \|u\|_{W^{1,p}(\Omega)}$ for all
$u \in W^{1,p}(\Omega)$. -/
theorem exists_pos_sobolev_norm_ineq_of_isLipschitzDomainWith
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {p pstar : ℝ} (hp1 : 1 ≤ p) (hpn : p < Module.finrank ℝ (WithLp 2 (ℝ × E)))
    (hpstar : pstar = (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) * p /
      ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) - p)) :
    let _ := Fact.mk (ENNReal.one_le_ofReal.2 hp1)
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume Ω (ENNReal.ofReal p),
      (eLpNorm (W1p.value u : WithLp 2 (ℝ × E) → ℝ) (ENNReal.ofReal pstar)
        (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))).toReal ≤ C * ‖u‖ := by
  let _ := Fact.mk (ENNReal.one_le_ofReal.2 hp1)
  have hΩ' : ((AffineIsometryEquiv.refl ℝ (WithLp 2 (ℝ × E))) ''
      (Ω : Set (WithLp 2 (ℝ × E)))).IsLipschitzDomainWith L := by
    simpa using hΩ
  exact exists_pos_eLpNorm_toReal_value_le_norm_of_isLipschitzDomainWith_image
    (AffineIsometryEquiv.refl ℝ _) ENNReal.ofReal_ne_top
    (inv_ofReal_sobolevConjugateExponent_add_inv_eq hp1 hpn hpstar) hΩ' hb

/-- **Positive-constant Rellich--Sobolev immersion inequality on bounded Lipschitz domains.** For
$1 \le p < \dim(\mathbb{R} \times E)$ and $p^* = np / (n - p)$, there exists $C > 0$ such that
$\|u\|_{L^{p^*}(\Omega)} \le C (\|u\|_{L^p(\Omega)} + \|\nabla u\|_{L^p(\Omega)})$ for all
$u \in W^{1,p}(\Omega)$. -/
theorem exists_pos_sobolev_ineq_of_isLipschitzDomainWith
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {p pstar : ℝ} (hp1 : 1 ≤ p) (hpn : p < Module.finrank ℝ (WithLp 2 (ℝ × E)))
    (hpstar : pstar = (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) * p /
      ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) - p)) :
    let _ := Fact.mk (ENNReal.one_le_ofReal.2 hp1)
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume Ω (ENNReal.ofReal p),
      (eLpNorm (W1p.value u : WithLp 2 (ℝ × E) → ℝ) (ENNReal.ofReal pstar)
        (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))).toReal ≤
          C * (‖W1p.value u‖ + ‖W1p.gradient u‖) := by
  let _ := Fact.mk (ENNReal.one_le_ofReal.2 hp1)
  have hΩ' : ((AffineIsometryEquiv.refl ℝ (WithLp 2 (ℝ × E))) ''
      (Ω : Set (WithLp 2 (ℝ × E)))).IsLipschitzDomainWith L := by
    simpa using hΩ
  exact exists_pos_eLpNorm_toReal_value_le_of_isLipschitzDomainWith_image
    (AffineIsometryEquiv.refl ℝ _) ENNReal.ofReal_ne_top
    (inv_ofReal_sobolevConjugateExponent_add_inv_eq hp1 hpn hpstar) hΩ' hb

end RealExponentProductSpace

section EuclideanSpaceCorollaries

variable {N : ℕ} (hN : 1 ≤ N) {Ω : Opens (EuclideanSpace ℝ (Fin N))} {L : ℝ≥0}

private lemma inv_ofReal_sobolevConjugateExponent_add_inv_euclidean_eq
    {p pstar : ℝ} (hp1 : 1 ≤ p) (hpn : p < N)
    (hpstar : pstar = (N : ℝ) * p / ((N : ℝ) - p)) :
    (ENNReal.ofReal pstar)⁻¹ + (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ≥0∞)⁻¹ =
      (ENNReal.ofReal p)⁻¹ := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := by simp
  have hpn' : p < Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by rwa [hfin]
  have hpstar' : pstar = (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) * p /
      ((Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) - p) := by rwa [hfin]
  exact inv_ofReal_sobolevConjugateExponent_add_inv_eq hp1 hpn' hpstar'

/-- **Critical Sobolev integrability on bounded Lipschitz domains in $\mathbb{R}^N$ ($N \ge 1$).**
For $1 \le p < N$ and $p^* = Np / (N - p)$, every $u \in W^{1,p}(\Omega)$ lies in
$L^{p^*}(\Omega)$. -/
theorem memLp_value_euclidean_of_isLipschitzDomainWith
    (hΩ : ((EuclideanSpace.finSplitEquiv hN) ''
      (Ω : Set (EuclideanSpace ℝ (Fin N)))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p pstar : ℝ} (hp1 : 1 ≤ p) (hpn : p < N)
    (hpstar : pstar = (N : ℝ) * p / ((N : ℝ) - p)) :
    let _ := Fact.mk (ENNReal.one_le_ofReal.2 hp1)
    ∀ u : W1p volume Ω (ENNReal.ofReal p),
      MemLp (W1p.value u : EuclideanSpace ℝ (Fin N) → ℝ) (ENNReal.ofReal pstar)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  intro _ u
  exact memLp_value_of_isLipschitzDomainWith_image
    (EuclideanSpace.finSplitEquiv hN).toAffineIsometryEquiv ENNReal.ofReal_ne_top
    (inv_ofReal_sobolevConjugateExponent_add_inv_euclidean_eq hp1 hpn hpstar) hΩ hb u

/-- **Continuous linear Sobolev embedding on bounded Lipschitz domains in $\mathbb{R}^N$
($N \ge 1$).** For $1 \le p < N$ and $p^* = Np / (N - p)$, inclusion defines a bounded linear
operator $W^{1,p}(\Omega) \to L^{p^*}(\Omega)$. -/
theorem exists_sobolevEmbeddingL_euclidean_of_isLipschitzDomainWith
    (hΩ : ((EuclideanSpace.finSplitEquiv hN) ''
      (Ω : Set (EuclideanSpace ℝ (Fin N)))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p pstar : ℝ} (hp1 : 1 ≤ p) (hpn : p < N)
    (hpstar : pstar = (N : ℝ) * p / ((N : ℝ) - p)) :
    let _ := Fact.mk (ENNReal.one_le_ofReal.2 hp1)
    let _ := Fact.mk (one_le_ofReal_sobolevConjugateExponent hp1 hpn hpstar)
    ∃ S : W1p volume Ω (ENNReal.ofReal p) →L[ℝ]
      Lp ℝ (ENNReal.ofReal pstar) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))),
      ∀ u, S u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] W1p.value u := by
  let _ := Fact.mk (ENNReal.one_le_ofReal.2 hp1)
  exact exists_sobolevEmbeddingL_of_isLipschitzDomainWith_image
    (EuclideanSpace.finSplitEquiv hN).toAffineIsometryEquiv ENNReal.ofReal_ne_top
    (inv_ofReal_sobolevConjugateExponent_add_inv_euclidean_eq hp1 hpn hpstar) hΩ hb

/-- **Positive-constant Sobolev norm inequality on bounded Lipschitz domains in $\mathbb{R}^N$
($N \ge 1$).** For $1 \le p < N$ and $p^* = Np / (N - p)$, there exists $C > 0$ such that
$\|u\|_{L^{p^*}(\Omega)} \le C \|u\|_{W^{1,p}(\Omega)}$ for all $u \in W^{1,p}(\Omega)$. -/
theorem exists_pos_sobolev_norm_ineq_euclidean_of_isLipschitzDomainWith
    (hΩ : ((EuclideanSpace.finSplitEquiv hN) ''
      (Ω : Set (EuclideanSpace ℝ (Fin N)))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p pstar : ℝ} (hp1 : 1 ≤ p) (hpn : p < N)
    (hpstar : pstar = (N : ℝ) * p / ((N : ℝ) - p)) :
    let _ := Fact.mk (ENNReal.one_le_ofReal.2 hp1)
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume Ω (ENNReal.ofReal p),
      (eLpNorm (W1p.value u : EuclideanSpace ℝ (Fin N) → ℝ) (ENNReal.ofReal pstar)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).toReal ≤ C * ‖u‖ := by
  let _ := Fact.mk (ENNReal.one_le_ofReal.2 hp1)
  exact exists_pos_eLpNorm_toReal_value_le_norm_of_isLipschitzDomainWith_image
    (EuclideanSpace.finSplitEquiv hN).toAffineIsometryEquiv ENNReal.ofReal_ne_top
    (inv_ofReal_sobolevConjugateExponent_add_inv_euclidean_eq hp1 hpn hpstar) hΩ hb

/-- **Positive-constant Rellich--Sobolev immersion inequality on bounded Lipschitz domains in
$\mathbb{R}^N$ ($N \ge 1$).** For $1 \le p < N$ and $p^* = Np / (N - p)$, there exists $C > 0$
such that $\|u\|_{L^{p^*}(\Omega)} \le C (\|u\|_{L^p(\Omega)} + \|\nabla u\|_{L^p(\Omega)})$
for all $u \in W^{1,p}(\Omega)$. -/
theorem exists_pos_sobolev_ineq_euclidean_of_isLipschitzDomainWith
    (hΩ : ((EuclideanSpace.finSplitEquiv hN) ''
      (Ω : Set (EuclideanSpace ℝ (Fin N)))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p pstar : ℝ} (hp1 : 1 ≤ p) (hpn : p < N)
    (hpstar : pstar = (N : ℝ) * p / ((N : ℝ) - p)) :
    let _ := Fact.mk (ENNReal.one_le_ofReal.2 hp1)
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume Ω (ENNReal.ofReal p),
      (eLpNorm (W1p.value u : EuclideanSpace ℝ (Fin N) → ℝ) (ENNReal.ofReal pstar)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).toReal ≤
          C * (‖W1p.value u‖ + ‖W1p.gradient u‖) := by
  let _ := Fact.mk (ENNReal.one_le_ofReal.2 hp1)
  exact exists_pos_eLpNorm_toReal_value_le_of_isLipschitzDomainWith_image
    (EuclideanSpace.finSplitEquiv hN).toAffineIsometryEquiv ENNReal.ofReal_ne_top
    (inv_ofReal_sobolevConjugateExponent_add_inv_euclidean_eq hp1 hpn hpstar) hΩ hb

end EuclideanSpaceCorollaries

section UnitBall

/-- **Sobolev inequality on the two-dimensional open unit disk.** On
$\Omega = B_1(0) \subset \mathbb{R} \times \mathbb{R}$ with $p = 1$ and $p^* = 2$, there exists
$C > 0$ such that $\|u\|_{L^2(\Omega)} \le C (\|u\|_{L^1(\Omega)} + \|\nabla u\|_{L^1(\Omega)})$
for every $u \in W^{1,1}(\Omega)$. -/
theorem exists_pos_sobolev_ineq_unitBall_fin_two :
    let Ω : Opens (WithLp 2 (ℝ × ℝ)) := ⟨ball (0 : WithLp 2 (ℝ × ℝ)) 1, isOpen_ball⟩
    let _ := Fact.mk (ENNReal.one_le_ofReal.2 (le_rfl : (1 : ℝ) ≤ 1))
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume Ω (ENNReal.ofReal 1),
      (eLpNorm (W1p.value u : WithLp 2 (ℝ × ℝ) → ℝ) (ENNReal.ofReal 2)
        (volume.restrict (Ω : Set (WithLp 2 (ℝ × ℝ))))).toReal ≤
          C * (‖W1p.value u‖ + ‖W1p.gradient u‖) := by
  intro Ω
  have hdim : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod]
    norm_num
  refine exists_pos_sobolev_ineq_of_isLipschitzDomainWith (L := 1)
    (TauCeti.isLipschitzDomainWith_ball (0 : WithLp 2 (ℝ × ℝ)) zero_lt_one zero_lt_one)
    isBounded_ball le_rfl ?_ ?_
  · rw [hdim]
    norm_num
  · rw [hdim]
    norm_num

end UnitBall

end TauCeti.W1p

end
