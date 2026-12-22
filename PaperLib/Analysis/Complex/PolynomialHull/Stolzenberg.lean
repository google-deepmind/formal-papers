/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.PolynomialHull.DegreeOne

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Stolzenberg's Oka Characterization of Polynomial Hulls

This module proves Stolzenberg's Oka characterization of polynomial hulls in $\mathbb{C}^\iota$
for finite $\iota$: for any compact set $K \subseteq \mathbb{C}^\iota$,
$$
  \mathcal{P}(K) = \mathcal{P}_\infty(K) = \mathcal{P}^g_\infty(K)
  = \mathcal{P}^{\mathrm{Oka}}_\infty(K)
  = \bigcap_{d \in \mathbb{N}} \mathcal{P}_d(K)
  = \bigcap_{d \in \mathbb{N}} \mathcal{P}^g_d(K)
  = \bigcap_{d \in \mathbb{N}} \mathcal{P}^{\mathrm{Oka}}_d(K).
$$
In particular, $K$ is polynomially convex if and only if every $z_0 \notin K$ lies on a curve of
algebraic hypersurfaces tending to infinity in the complement of $K$.

The proof uses Gelfand character theory (`WeakDual.CharacterSpace.exists_apply_eq_zero`) on the
uniform Banach algebra $A = \overline{\mathrm{poly}(K)} \subseteq C(K, \mathbb{C})$ together with
clopenness along the connected ray $[s, \infty)$.

## Main results

* `Complex.polyHullDeg_iInter`: $\bigcap_{d \in \mathbb{N}} \mathcal{P}_d(K) = \mathcal{P}(K)$.
* `Complex.isCompact_polynomialHull`: the classical polynomial hull of a compact set is compact.
* `Complex.okaPolyHullDeg_top`, `Complex.geomPolyHullDeg_top`: Stolzenberg's equality
  $\mathcal{P}^{\mathrm{Oka}}_\infty(K) = \mathcal{P}^g_\infty(K) = \mathcal{P}(K)$ for compact $K$.
* `Complex.okaPolyHullDeg_iInter`, `Complex.geomPolyHullDeg_iInter`: countable intersection
  identities over $d \in \mathbb{N}$ for the Oka and geometric degree-bounded hulls.
* `Complex.isPolynomiallyConvex_iff_oka`: Oka characterization of polynomial convexity for compact
  subsets of $\mathbb{C}^\iota$.
* `Complex.okaPolyHullDeg₁_top`, `Complex.polyHullDeg₁_iInter`,
  `Complex.filledHull_subset_polyHullDeg₁`,
  `Complex.okaPolyHullDeg₁_one_eq_self_of_isPolynomiallyConvexDeg₁_top`:
  planar specializations on $\mathbb{C}$.

## References

* G. Stolzenberg, *Polynomially and rationally convex sets*, Acta Math. **109** (1963), 259–289,
  `doi:10.1007/bf02391815`.
* G. Stolzenberg, *Uniform approximation on smooth curves*, Acta Math. **115** (1966), 185–198,
  `doi:10.1007/bf02392207`.
* K. Oka, *Sur les fonctions analytiques de plusieurs variables. II. Domaines d'holomorphie*,
  J. Sci. Hiroshima Univ. Ser. A **7** (1937), 115–130, `doi:10.32917/hmj/1558576819`.
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, North-Holland, 1973,
  `doi:10.1016/s0924-6509(08)x7016-3`.
* J. Wermer, *Banach Algebras and Several Complex Variables*, 2nd ed., Springer, 1976,
  `doi:10.1007/978-1-4757-3878-0`, ISBN 978-1-4757-3880-3.
* Marko Slapar, *Polynomial convexity with degree bounds*, arXiv:2403.14529 (2024) (source
  licensed under CC BY 4.0).

## Tags

polynomial hull, polynomial convexity, Oka principle, Banach algebra, Gelfand theory
-/

public section

open Metric MvPolynomial Set Topology
open scoped ContinuousMap

namespace Complex

section General

/-- Countable intersection identity
$\bigcap_{d \in \mathbb{N}} \mathcal{P}_d(K) = \mathcal{P}(K)$. -/
theorem polyHullDeg_iInter {ι : Type*} (K : Set (ι → ℂ)) :
    (⋂ d : ℕ, polyHullDeg (d : ℕ∞) K) = TauCeti.polynomialHull K := by
  ext z
  simp only [mem_iInter, mem_polyHullDeg_iff, TauCeti.mem_polynomialHull_iff]
  exact ⟨fun h P c hc ↦ h P.totalDegree P le_rfl c hc, fun h _ P _ c hc ↦ h P c hc⟩

/-- Evaluation of multivariate polynomials as an algebra homomorphism into $C(K, \mathbb{C})$. -/
private noncomputable def polyEvalAlgHom {ι : Type*} [Finite ι] (K : Set (ι → ℂ)) :
    MvPolynomial ι ℂ →ₐ[ℂ] C(K, ℂ) where
  toFun P :=
    have := Fintype.ofFinite ι
    ⟨fun w ↦ eval w.val P, (MvPolynomial.continuous_eval P).comp continuous_subtypeVal⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  commutes' _ := by ext; simp

/-- The classical polynomial hull of a compact subset $K \subseteq \mathbb{C}^\iota$ is compact. -/
theorem isCompact_polynomialHull {ι : Type*} [Finite ι] {K : Set (ι → ℂ)} (hK : IsCompact K) :
    IsCompact (TauCeti.polynomialHull K) := by
  cases nonempty_fintype ι
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ι → ℂ)
  refine (isCompact_closedBall (0 : ι → ℂ) R).of_isClosed_subset
    (TauCeti.isClosed_polynomialHull K) ?_
  calc TauCeti.polynomialHull K
      ⊆ TauCeti.polynomialHull (closedBall 0 R) := TauCeti.polynomialHull.monotone hR
    _ ⊆ closedBall 0 R := TauCeti.isPolynomiallyConvex_iff.mp
        (TauCeti.isPolynomiallyConvex_closedBall 0 R)

/-- Gelfand-theory step for Stolzenberg's lemma: if $K \subseteq \mathbb{C}^\iota$ is compact and
nonempty, and a polynomial $Q$ has no zeros on $\mathcal{P}(K)$, then $1 / Q$ can be uniformly
approximated on $K$ by polynomials. -/
private lemma exists_poly_approx_inv_of_nonvanishing {ι : Type*} [Finite ι]
    {K : Set (ι → ℂ)} (hK : IsCompact K) (hKne : K.Nonempty)
    {Q : MvPolynomial ι ℂ} (hQ_nz : ∀ z ∈ TauCeti.polynomialHull K, eval z Q ≠ 0)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ R : MvPolynomial ι ℂ, ∀ w ∈ K, ‖(eval w Q)⁻¹ - eval w R‖ < θ := by
  cases nonempty_fintype ι
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : Nonempty K := ⟨⟨hKne.some, hKne.some_mem⟩⟩
  let R₀ : Subalgebra ℂ C(K, ℂ) := (polyEvalAlgHom K).range
  let A : Subalgebra ℂ C(K, ℂ) := R₀.topologicalClosure
  have : CompleteSpace A := R₀.isClosed_topologicalClosure.completeSpace_coe
  let memA : ∀ P : MvPolynomial ι ℂ, polyEvalAlgHom K P ∈ A := fun P ↦
    R₀.le_topologicalClosure ⟨P, rfl⟩
  let toA : MvPolynomial ι ℂ →ₐ[ℂ] A := (polyEvalAlgHom K).codRestrict A memA
  -- Step 1: Every character of `A` arises from evaluation at a point `w₀ ∈ polynomialHull K`,
  -- so `Q|_K` cannot vanish under any character and is therefore a unit in `A`.
  have hqA_unit : IsUnit (toA Q) := by
    by_contra hnot
    obtain ⟨φ, hφ0⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero hnot
    let w₀ : ι → ℂ := fun i ↦ φ (toA (X i))
    have hw₀_eval : ∀ P : MvPolynomial ι ℂ, φ (toA P) = eval w₀ P := by
      have halg : (WeakDual.CharacterSpace.toAlgHom φ).comp toA =
          MvPolynomial.aeval (R := ℂ) (S₁ := ℂ) w₀ := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [w₀]
      intro P
      have hP := DFunLike.congr_fun halg P
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_def, Algebra.algebraMap_self] at hP
      exact hP
    have hw₀_hull : w₀ ∈ TauCeti.polynomialHull K := by
      rw [TauCeti.mem_polynomialHull_iff]
      intro P c hc
      have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc hKne.some hKne.some_mem)
      have hspec : φ (toA P) ∈ spectrum ℂ (toA P) :=
        WeakDual.CharacterSpace.apply_mem_spectrum φ (toA P)
      have hnorm_le : ‖φ (toA P)‖ ≤ ‖toA P‖ := spectrum.norm_le_norm_of_mem hspec
      have hpA_le : ‖toA P‖ ≤ c := by
        change ‖polyEvalAlgHom K P‖ ≤ c
        rw [ContinuousMap.norm_le _ hc0]
        intro x
        exact hc x.val x.property
      rw [← hw₀_eval P]
      exact hnorm_le.trans hpA_le
    exact hQ_nz w₀ hw₀_hull (hw₀_eval Q ▸ hφ0)
  -- Step 2: Approximate the inverse of `toA Q` in `A` by a polynomial `R`.
  obtain ⟨u, hu⟩ := hqA_unit
  let gA : A := ↑u⁻¹
  have hmul_one : toA Q * gA = 1 := hu ▸ Units.mul_inv u
  have hgC_eq : ∀ x : K, (gA : C(K, ℂ)) x = (eval x.val Q)⁻¹ := fun x ↦ by
    have hx1 : (polyEvalAlgHom K Q) x * (gA : C(K, ℂ)) x = 1 := by
      simpa [toA] using congrArg (fun f : A ↦ (f : C(K, ℂ)) x) hmul_one
    exact eq_inv_of_mul_eq_one_right hx1
  have hg_mem_cl : (gA : C(K, ℂ)) ∈ closure (Set.range (polyEvalAlgHom K)) := by
    have hmem : (gA : C(K, ℂ)) ∈ (R₀.topologicalClosure : Set C(K, ℂ)) := gA.property
    rwa [Subalgebra.topologicalClosure_coe, AlgHom.coe_range] at hmem
  obtain ⟨fR, hfR, hdist⟩ := Metric.mem_closure_iff.mp hg_mem_cl θ hθ
  obtain ⟨R, rfl⟩ := hfR
  have hdiff_norm : ‖(gA : C(K, ℂ)) - polyEvalAlgHom K R‖ < θ := by rwa [dist_eq_norm] at hdist
  refine ⟨R, fun w hw ↦ ?_⟩
  rw [← hgC_eq ⟨w, hw⟩]
  exact (ContinuousMap.norm_coe_le_norm ((gA : C(K, ℂ)) - polyEvalAlgHom K R) ⟨w, hw⟩).trans_lt
    hdiff_norm

/-- Key uniform-algebra lower bound: if $K \subseteq \mathbb{C}^\iota$ is compact and a polynomial
$Q$ has no zeros on $\mathcal{P}(K)$ and satisfies $|Q| \ge \delta > 0$ on $K$, then
$|Q| \ge \delta$ on $\mathcal{P}(K)$. -/
private lemma norm_eval_ge_on_polynomialHull_of_nonvanishing {ι : Type*} [Finite ι]
    {K : Set (ι → ℂ)} (hK : IsCompact K)
    {Q : MvPolynomial ι ℂ} (hQ_nz : ∀ z ∈ TauCeti.polynomialHull K, eval z Q ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (hQ_K : ∀ w ∈ K, δ ≤ ‖eval w Q‖)
    {z : ι → ℂ} (hz : z ∈ TauCeti.polynomialHull K) :
    δ ≤ ‖eval z Q‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp at hz
  by_contra! hlt
  set Mz : ℝ := ‖eval z Q‖
  have hMz_pos : 0 < Mz := norm_pos_iff.mpr (hQ_nz z hz)
  obtain ⟨B, hB⟩ := hK.bddAbove_image (MvPolynomial.continuous_eval Q).norm.continuousOn
  let B' : ℝ := max B 0
  have hB'_nn : 0 ≤ B' := le_max_right B 0
  set D : ℝ := 2 * (Mz * δ + B' * δ + 1)
  have hD_pos : 0 < D := by positivity
  set θ : ℝ := (δ - Mz) / D
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hlt) hD_pos
  obtain ⟨R, hR_approx⟩ :=
    exists_poly_approx_inv_of_nonvanishing hK hKne hQ_nz hθ_pos
  -- Step 1: Bound `‖eval w R‖` and `‖eval w (1 - Q * R)‖` on `K`, and transfer to `z`.
  have hR_K : ∀ w ∈ K, ‖eval w R‖ ≤ δ⁻¹ + θ := fun w hw ↦ by
    have hinv_le : ‖(eval w Q)⁻¹‖ ≤ δ⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ hδ (hQ_K w hw)
    have hdiff : ‖eval w R - (eval w Q)⁻¹‖ < θ := by
      rw [norm_sub_rev]
      exact hR_approx w hw
    have hid : eval w R = (eval w Q)⁻¹ + (eval w R - (eval w Q)⁻¹) := by ring
    calc ‖eval w R‖ = ‖(eval w Q)⁻¹ + (eval w R - (eval w Q)⁻¹)‖ := by rw [← hid]
      _ ≤ ‖(eval w Q)⁻¹‖ + ‖eval w R - (eval w Q)⁻¹‖ := norm_add_le _ _
      _ ≤ δ⁻¹ + θ := by linarith
  have hz' := TauCeti.mem_polynomialHull_iff.mp hz
  have hRz : ‖eval z R‖ ≤ δ⁻¹ + θ := hz' R (δ⁻¹ + θ) hR_K
  have h1QR_K : ∀ w ∈ K, ‖eval w (1 - Q * R)‖ ≤ B' * θ := fun w hw ↦ by
    have hQw_ne : eval w Q ≠ 0 := by
      intro h0
      have := hQ_K w hw
      rw [h0, norm_zero] at this
      linarith
    have hid : eval w (1 - Q * R) = eval w Q * ((eval w Q)⁻¹ - eval w R) := by
      rw [map_sub, map_one, map_mul, mul_sub, mul_inv_cancel₀ hQw_ne]
    rw [hid, norm_mul]
    have h1 : ‖eval w Q‖ ≤ B' := (hB (mem_image_of_mem _ hw)).trans (le_max_left B 0)
    exact mul_le_mul h1 (hR_approx w hw).le (norm_nonneg _) hB'_nn
  have h1QR_z : ‖eval z (1 - Q * R)‖ ≤ B' * θ := hz' (1 - Q * R) (B' * θ) h1QR_K
  -- Step 2: Combine `1 = Q(z) R(z) + (1 - Q R)(z)` to contradict `Mz < δ`.
  have htri : (1 : ℝ) ≤ Mz * (δ⁻¹ + θ) + B' * θ := by
    have hid : (1 : ℂ) = eval z Q * eval z R + eval z (1 - Q * R) := by
      rw [map_sub, map_one, map_mul]; ring
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ ≤ ‖eval z Q * eval z R‖ + ‖eval z (1 - Q * R)‖ := hid ▸ norm_add_le _ _
      _ = Mz * ‖eval z R‖ + ‖eval z (1 - Q * R)‖ := by rw [norm_mul]
      _ ≤ Mz * (δ⁻¹ + θ) + B' * θ := add_le_add (mul_le_mul_of_nonneg_left hRz hMz_pos.le) h1QR_z
  have hmul_δ : δ ≤ Mz + (Mz * δ + B' * δ) * θ := by
    have h := mul_le_mul_of_nonneg_left htri hδ.le
    have hMzδ : δ * (Mz * δ⁻¹) = Mz := by field_simp
    linarith [show δ * (Mz * (δ⁻¹ + θ) + B' * θ) = Mz + (Mz * δ + B' * δ) * θ by
      calc δ * (Mz * (δ⁻¹ + θ) + B' * θ)
          = δ * (Mz * δ⁻¹) + (Mz * δ + B' * δ) * θ := by ring
        _ = Mz + (Mz * δ + B' * δ) * θ := by rw [hMzδ]]
  have hθ_bound : (Mz * δ + B' * δ) * θ < δ - Mz := by
    have hnum : (Mz * δ + B' * δ) < D := by
      dsimp [D]
      nlinarith [mul_pos hMz_pos hδ, mul_nonneg hB'_nn hδ.le]
    calc (Mz * δ + B' * δ) * θ
        < D * θ := mul_lt_mul_of_pos_right hnum hθ_pos
      _ = δ - Mz := mul_div_cancel₀ _ hD_pos.ne'
  linarith

/-- Uniform continuity of an algebraic hypersurface curve $F$ in $t$ uniformly over a compact
subset $L \subseteq \mathbb{C}^\iota$. -/
private lemma exists_radius_uniform_approx_on_compact {ι : Type*} [Finite ι]
    {d : ℕ∞} {s : ℝ} {F : ℝ → (ι → ℂ) → ℂ}
    (hF : IsAlgebraicHypersurfaceCurve d s F) {L : Set (ι → ℂ)} (hL : IsCompact L)
    (hL_ne : L.Nonempty) (t : ↥(Set.Ici s)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ t' : ↥(Set.Ici s), dist t' t < r → ∀ w ∈ L, ‖F t'.val w - F t.val w‖ < ε := by
  cases nonempty_fintype ι
  have hjoint : ∀ z : ↥L, ∃ rz > 0, ∀ t' : ↥(Set.Ici s), dist t' t < rz →
      ∀ w ∈ Metric.ball z.val rz, ‖F t'.val w - F t.val z.val‖ < ε / 2 := fun z ↦ by
    have hcont_at : ContinuousWithinAt (fun p : ℝ × (ι → ℂ) ↦ F p.1 p.2)
        (Set.Ici s ×ˢ Set.univ) (t.val, z.val) := hF.1 (t.val, z.val) ⟨t.property, mem_univ z.val⟩
    obtain ⟨δz, hδz_pos, hδz⟩ := Metric.continuousWithinAt_iff.mp hcont_at (ε / 2) (by positivity)
    refine ⟨δz, hδz_pos, fun t' ht' w hw ↦ ?_⟩
    have hdist_prod : dist (t'.val, w) (t.val, z.val) < δz := by
      rw [Prod.dist_eq]
      exact max_lt ht' (mem_ball.mp hw)
    simpa [dist_eq_norm] using hδz ⟨t'.property, mem_univ w⟩ hdist_prod
  choose rz hrz_pos hbound_z using hjoint
  have hcov : L ⊆ ⋃ z : ↥L, Metric.ball z.val (rz z) := fun z hz ↦
    mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hrz_pos ⟨z, hz⟩)⟩
  obtain ⟨fin, hfin_cov⟩ := hL.elim_finite_subcover (fun z : ↥L ↦ Metric.ball z.val (rz z))
    (fun _ ↦ isOpen_ball) hcov
  have hfin_ne : fin.Nonempty := by
    obtain ⟨z₁, hz₁⟩ := hL_ne
    obtain ⟨z, hzfin, _⟩ := mem_iUnion₂.mp (hfin_cov hz₁)
    exact ⟨z, hzfin⟩
  let r : ℝ := fin.inf' hfin_ne rz
  have hr_pos : 0 < r := (Finset.lt_inf'_iff hfin_ne).mpr fun z _ ↦ hrz_pos z
  refine ⟨r, hr_pos, fun t' ht' w hw ↦ ?_⟩
  obtain ⟨z, hzfin, hw_ball⟩ := mem_iUnion₂.mp (hfin_cov hw)
  have ht'_rz : dist t' t < rz z := lt_of_lt_of_le ht' (Finset.inf'_le rz hzfin)
  have h1 : ‖F t'.val w - F t.val z.val‖ < ε / 2 := hbound_z z t' ht'_rz w hw_ball
  have h2 : ‖F t.val w - F t.val z.val‖ < ε / 2 := hbound_z z t (by simp [hrz_pos z]) w hw_ball
  have hid : F t'.val w - F t.val w =
      (F t'.val w - F t.val z.val) - (F t.val w - F t.val z.val) := by ring
  calc ‖F t'.val w - F t.val w‖ ≤ ‖F t'.val w - F t.val z.val‖ + ‖F t.val w - F t.val z.val‖ :=
        hid ▸ norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Each time slice of an algebraic hypersurface curve is continuous on $\mathbb{C}^\iota$. -/
private lemma continuous_slice_of_isAlgebraicHypersurfaceCurve {ι : Type*} [Finite ι]
    {d : ℕ∞} {s : ℝ} {F : ℝ → (ι → ℂ) → ℂ}
    (hF : IsAlgebraicHypersurfaceCurve d s F) {t : ℝ} (ht : s ≤ t) :
    Continuous (fun z : ι → ℂ ↦ F t z) := by
  cases nonempty_fintype ι
  obtain ⟨P, -, hFt⟩ := hF.2 t ht
  rw [hFt]
  exact MvPolynomial.continuous_eval P

end General

section FintypeOka

variable {ι : Type*} [Fintype ι]

/-- **Stolzenberg's Oka characterization of polynomial hulls**: for any compact subset
$K \subseteq \mathbb{C}^\iota$, $\mathcal{P}^{\mathrm{Oka}}_\infty(K) = \mathcal{P}(K)$. -/
theorem okaPolyHullDeg_top {K : Set (ι → ℂ)} (hK : IsCompact K) :
    okaPolyHullDeg ⊤ K = TauCeti.polynomialHull K := by
  refine Subset.antisymm ?_ ?_
  · rw [← polyHullDeg_top]
    exact okaPolyHullDeg_subset_polyHullDeg ⊤ K
  · intro z₀ hz₀ s F hF hFs hinf
    by_contra! hdisj
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp at hz₀
    let PK : Set (ι → ℂ) := TauCeti.polynomialHull K
    have hPK_compact : IsCompact PK := isCompact_polynomialHull hK
    have hPK_ne : PK.Nonempty := hKne.mono (TauCeti.polynomialHull.le_closure K)
    let U : Set ↥(Set.Ici s) := {t | ∀ z ∈ PK, F t.val z ≠ 0}
    -- Step 1: `U` is open in `[s, ∞)` by compactness of `PK` and uniform continuity in `t`.
    have hU_open : IsOpen U := by
      rw [Metric.isOpen_iff]
      intro t ht
      have hFt_cont := continuous_slice_of_isAlgebraicHypersurfaceCurve hF t.property
      obtain ⟨w_min, hw_min, hmin⟩ :=
        hPK_compact.exists_isMinOn hPK_ne hFt_cont.norm.continuousOn
      set η : ℝ := ‖F t.val w_min‖
      have hη_pos : 0 < η := norm_pos_iff.mpr (ht w_min hw_min)
      obtain ⟨r, hr_pos, hr⟩ :=
        exists_radius_uniform_approx_on_compact hF hPK_compact hPK_ne t (half_pos hη_pos)
      refine ⟨r, hr_pos, fun t' ht' w hw hF0 ↦ ?_⟩
      have hdiff := hr t' (mem_ball.mp ht') w hw
      rw [hF0, zero_sub, norm_neg] at hdiff
      have hge : η ≤ ‖F t.val w‖ := hmin hw
      linarith
    -- Step 2: `U` is closed in `[s, ∞)` using the uniform-algebra lower bound on `PK`.
    have hU_closed : IsClosed U := by
      rw [← closure_subset_iff_isClosed]
      intro t ht_cl
      have hFt_cont := continuous_slice_of_isAlgebraicHypersurfaceCurve hF t.property
      have hFt_nz_K : ∀ x ∈ K, F t.val x ≠ 0 := fun x hx h0 ↦
        Set.eq_empty_iff_forall_notMem.mp (hdisj t.val t.property) x ⟨h0, hx⟩
      obtain ⟨x_min, hx_min, hmin_K⟩ := hK.exists_isMinOn hKne hFt_cont.norm.continuousOn
      set δ : ℝ := ‖F t.val x_min‖
      have hδ_pos : 0 < δ := norm_pos_iff.mpr (hFt_nz_K x_min hx_min)
      obtain ⟨r, hr_pos, hr⟩ :=
        exists_radius_uniform_approx_on_compact hF hPK_compact hPK_ne t (by positivity : 0 < δ / 3)
      obtain ⟨t', ht'_U, ht'_dist⟩ := Metric.mem_closure_iff.mp ht_cl r hr_pos
      have ht'_dist' : dist t' t < r := by rwa [dist_comm]
      obtain ⟨Qt', -, hQt'⟩ := hF.2 t'.val t'.property
      have hQt'_nz : ∀ z ∈ PK, eval z Qt' ≠ 0 := fun z hz ↦ by
        have := ht'_U z hz
        rwa [hQt'] at this
      have hQt'_K : ∀ x ∈ K, 2 * δ / 3 ≤ ‖eval x Qt'‖ := fun x hx ↦ by
        have hdiff := hr t' ht'_dist' x (TauCeti.polynomialHull.le_closure K hx)
        have hge : δ ≤ ‖F t.val x‖ := hmin_K hx
        have htri : ‖F t.val x‖ ≤ ‖F t'.val x - F t.val x‖ + ‖F t'.val x‖ := by
          have hid : F t.val x = -(F t'.val x - F t.val x) + F t'.val x := by ring
          calc ‖F t.val x‖ = ‖-(F t'.val x - F t.val x) + F t'.val x‖ := by rw [← hid]
            _ ≤ ‖-(F t'.val x - F t.val x)‖ + ‖F t'.val x‖ := norm_add_le _ _
            _ = ‖F t'.val x - F t.val x‖ + ‖F t'.val x‖ := by rw [norm_neg]
        have hge' : 2 * δ / 3 ≤ ‖F t'.val x‖ := by linarith
        rwa [hQt'] at hge'
      intro z hz hFz0
      have hQt'_z : 2 * δ / 3 ≤ ‖eval z Qt'‖ :=
        norm_eval_ge_on_polynomialHull_of_nonvanishing hK hQt'_nz (by positivity) hQt'_K hz
      have hFt'_z : 2 * δ / 3 ≤ ‖F t'.val z‖ := by rwa [hQt']
      have hdiff := hr t' ht'_dist' z hz
      rw [hFz0, sub_zero] at hdiff
      linarith
    -- Step 3: `U` is nonempty for large `t` since `PK` is bounded and the curve goes to infinity.
    obtain ⟨R, hR⟩ := hPK_compact.isBounded.subset_closedBall (0 : ι → ℂ)
    obtain ⟨T, hTs, hT⟩ := hinf (max R 0 + 1)
    have hT_U : ⟨T, hTs⟩ ∈ U := fun z hz hFTz ↦ by
      have hgt := hT T le_rfl z hFTz
      have hle : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp (hR hz)
      linarith [le_max_left R 0]
    -- Step 4: Connectedness of `[s, ∞)` forces `s ∈ U`, contradicting `F s z₀ = 0`.
    have : PreconnectedSpace ↥(Set.Ici s) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
    have hU_univ : U = Set.univ := IsClopen.eq_univ ⟨hU_closed, hU_open⟩ ⟨⟨T, hTs⟩, hT_U⟩
    have hs_U : ⟨s, le_rfl⟩ ∈ U := hU_univ ▸ mem_univ _
    exact hs_U z₀ hz₀ hFs

/-- Countable intersection identity
$\bigcap_{d \in \mathbb{N}} \mathcal{P}^{\mathrm{Oka}}_d(K) = \mathcal{P}(K)$ for compact
$K \subseteq \mathbb{C}^\iota$. -/
theorem okaPolyHullDeg_iInter {K : Set (ι → ℂ)} (hK : IsCompact K) :
    (⋂ d : ℕ, okaPolyHullDeg (d : ℕ∞) K) = TauCeti.polynomialHull K := by
  refine Subset.antisymm ?_ ?_
  · rw [← polyHullDeg_iInter K]
    exact iInter_mono fun d ↦ okaPolyHullDeg_subset_polyHullDeg (d : ℕ∞) K
  · rw [← okaPolyHullDeg_top hK]
    exact subset_iInter fun d ↦ okaPolyHullDeg_anti le_top K

/-- **Stolzenberg's Oka criterion for polynomial convexity**: a compact set
$K \subseteq \mathbb{C}^\iota$ is polynomially convex if and only if for every
$z_0 \in \mathbb{C}^\iota \setminus K$ there exists a curve of algebraic hypersurfaces
$(H_t)_{t \ge s}$ tending to infinity such that $z_0 \in H_s$ and $H_t \cap K = \emptyset$ for all
$t \ge s$. -/
theorem isPolynomiallyConvex_iff_oka {K : Set (ι → ℂ)} (hK : IsCompact K) :
    TauCeti.IsPolynomiallyConvex K ↔
      ∀ z₀ ∉ K, ∃ (s : ℝ) (F : ℝ → (ι → ℂ) → ℂ),
        IsAlgebraicHypersurfaceCurve ⊤ s F ∧ F s z₀ = 0 ∧
        CurveTendsToInfinity (fun t ↦ {z | F t z = 0}) s ∧
        ∀ t ≥ s, {z | F t z = 0} ∩ K = ∅ := by
  rw [TauCeti.isPolynomiallyConvex_iff, ← okaPolyHullDeg_top hK]
  constructor
  · intro hsub z₀ hz₀
    have hnot : z₀ ∉ okaPolyHullDeg ⊤ K := fun h ↦ hz₀ (hsub h)
    rw [mem_okaPolyHullDeg_iff] at hnot
    push Not at hnot
    exact hnot
  · intro h z₀ hz₀
    by_contra hz₀K
    obtain ⟨s, F, hF, hFs, hinf, hdisj⟩ := h z₀ hz₀K
    obtain ⟨t, ht, w, hw⟩ := hz₀ s F hF hFs hinf
    exact Set.eq_empty_iff_forall_notMem.mp (hdisj t ht) w hw

end FintypeOka

section FiniteGeom

variable {ι : Type*} [Finite ι]

/-- For any compact subset $K \subseteq \mathbb{C}^\iota$,
$\mathcal{P}^g_\infty(K) = \mathcal{P}(K)$. -/
theorem geomPolyHullDeg_top {K : Set (ι → ℂ)} (hK : IsCompact K) :
    geomPolyHullDeg ⊤ K = TauCeti.polynomialHull K := by
  cases nonempty_fintype ι
  refine Subset.antisymm ?_ ?_
  · rw [← polyHullDeg_top]
    exact geomPolyHullDeg_subset_polyHullDeg ⊤ K
  · rw [← okaPolyHullDeg_top hK]
    exact okaPolyHullDeg_subset_geomPolyHullDeg ⊤ K

/-- Countable intersection identity $\bigcap_{d \in \mathbb{N}} \mathcal{P}^g_d(K) = \mathcal{P}(K)$
for compact $K \subseteq \mathbb{C}^\iota$. -/
theorem geomPolyHullDeg_iInter {K : Set (ι → ℂ)} (hK : IsCompact K) :
    (⋂ d : ℕ, geomPolyHullDeg (d : ℕ∞) K) = TauCeti.polynomialHull K := by
  refine Subset.antisymm ?_ ?_
  · rw [← polyHullDeg_iInter K]
    exact iInter_mono fun d ↦ geomPolyHullDeg_subset_polyHullDeg (d : ℕ∞) K
  · rw [← geomPolyHullDeg_top hK]
    exact subset_iInter fun d ↦ geomPolyHullDeg_anti le_top K

end FiniteGeom

section PlanarStolzenberg

/-- Planar specialization: $\bigcap_{d \in \mathbb{N}} \mathcal{P}_d(K) = \mathcal{P}_\infty(K)$
in $\mathbb{C}$. -/
theorem polyHullDeg₁_iInter (K : Set ℂ) :
    (⋂ d : ℕ, polyHullDeg₁ (d : ℕ∞) K) = polyHullDeg₁ ⊤ K := by
  ext z
  simp only [mem_iInter, mem_polyHullDeg₁_iff]
  exact ⟨fun h P _ c hc ↦ h P.natDegree P le_rfl c hc, fun h _ P _ c hc ↦ h P le_top c hc⟩

/-- Planar specialization: $\mathcal{P}^{\mathrm{Oka}}_\infty(K) = \mathcal{P}_\infty(K)$ for
compact $K \subseteq \mathbb{C}$. -/
theorem okaPolyHullDeg₁_top {K : Set ℂ} (hK : IsCompact K) :
    okaPolyHullDeg₁ ⊤ K = polyHullDeg₁ ⊤ K := by
  ext z
  rw [mem_okaPolyHullDeg₁_iff, okaPolyHullDeg_top (hK.image continuous_toFinOne),
    ← polyHullDeg_top, mem_polyHullDeg_toFinOne_iff]

/-- For any compact subset $K \subseteq \mathbb{C}$ and any $d \in \mathbb{N} \cup \{\infty\}$,
the filled hull $\widehat{K} = \mathbb{C} \setminus V$ lies inside $\mathcal{P}_d(K)$ by the
maximum modulus principle on the bounded complementary components $\widehat{K} \setminus K$. -/
theorem filledHull_subset_polyHullDeg₁ {K : Set ℂ} (hK : IsCompact K) (d : ℕ∞) :
    TauCeti.filledHull K ⊆ polyHullDeg₁ d K := by
  intro z hz
  by_cases hzK : z ∈ K
  · exact subset_polyHullDeg₁ d K hzK
  intro P _ c hc
  let U : Set ℂ := TauCeti.filledHull K \ K
  have hU_bdd : Bornology.IsBounded U := by
    have hcompact : IsCompact {x : ℂ | IsCompact (closure (connectedComponentIn Kᶜ x))} :=
      hK.isCompact_setOf_isCompact_closure_connectedComponentIn_compl fun x hc_x ↦ by
        have hconn : connectedComponent x = (Set.univ : Set ℂ) :=
          Subset.antisymm (subset_univ _)
            (isPreconnected_univ.subset_connectedComponent (mem_univ x))
        rw [hconn] at hc_x
        obtain ⟨R, hR⟩ := hc_x.isBounded.subset_closedBall (0 : ℂ)
        have hm : ((max R 0 + 1 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) R := hR (mem_univ _)
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hm
        linarith [le_max_left R 0]
    refine hcompact.isBounded.subset fun x hx ↦ ?_
    exact (TauCeti.mem_filledHull_iff.mp hx.1).isCompact_closure
  have hd : DiffContOnCl ℂ (fun w ↦ P.eval w) U := P.differentiable.diffContOnCl
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hd
    (fun w hw ↦ hc w (hK.isClosed.frontier_filledHull_sdiff_subset hw))
    (subset_closure ⟨hz, hzK⟩)

/-- Planar specialization: if $K \subseteq \mathbb{C}$ is compact and polynomially convex
($\mathcal{P}_\infty(K) \subseteq K$), then $\mathcal{P}^{\mathrm{Oka}}_1(K) = K$. -/
theorem okaPolyHullDeg₁_one_eq_self_of_isPolynomiallyConvexDeg₁_top {K : Set ℂ}
    (hK : IsCompact K) (hconv : IsPolynomiallyConvexDeg₁ ⊤ K) :
    okaPolyHullDeg₁ 1 K = K := by
  rw [okaPolyHullDeg₁_one_eq_filledHull hK]
  exact Subset.antisymm
    ((filledHull_subset_polyHullDeg₁ hK ⊤).trans hconv) TauCeti.subset_filledHull

/-- Compatibility alias for `okaPolyHullDeg₁_one_eq_self_of_isPolynomiallyConvexDeg₁_top`. -/
theorem isOkaPolynomiallyConvexDeg₁_one_of_isPolynomiallyConvexDeg₁_top {K : Set ℂ}
    (hK : IsCompact K) (hconv : IsPolynomiallyConvexDeg₁ ⊤ K) :
    okaPolyHullDeg₁ 1 K = K :=
  okaPolyHullDeg₁_one_eq_self_of_isPolynomiallyConvexDeg₁_top hK hconv

end PlanarStolzenberg

end Complex
