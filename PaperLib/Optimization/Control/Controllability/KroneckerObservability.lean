module

public import PaperLib.Optimization.Control.Controllability.LinObservability
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Kronecker-Product Structural Observability over Sensor Networks

This module develops composite structural observability for Kronecker-product systems
`(W ⊗ₖ A, D_H)` coupling a sensor-network matrix `W` supported on `G_N` with a plant matrix `A`
supported on `G` under standard Lean axioms:

- **Kronecker product of digraphs**: `Digraph.kroneckerProd` (+ `_def`, `_adj`),
  `Matrix.isSupportedOnDigraph_kronecker`, and `Digraph.IsStructurallyFullRank.kroneckerProd`.
- **Fixed-network lifting**: `Matrix.isObservable_kronecker_of_forall_isObservable_single` lifts
  single-sensor observability of a nonsingular network matrix `W` and reachability of a reflexive
  plant digraph `G` to a nonsingular realization `A` making `(W ⊗ₖ A, D_H)` observable.
- **Strongly connected networks**: `Matrix.exists_kronecker_isObservable_of_isStronglyConnected`
  uses multivariate polynomial nonvanishing together with Lin-type observability to obtain
  simultaneous nonsingular realizations `(W, A)` making `(W ⊗ₖ A, D_H)` observable.
- **Necessity criteria**: `Matrix.not_isObservable_kronecker_of_sink_scc_unreach` and
  `Matrix.not_isObservable_kronecker_of_unreach_sink_scc`.
- **Concrete witness**: `Matrix.exists_kronecker_observable_fin_two`.

## References

* Mohammadreza Doostmohammadian, Themistoklis Charalambous, Miadreza Shafie-khah, Nader Meskin,
  Usman A. Khan, *Simultaneous Distributed Estimation and Attack Detection/Isolation in Social
  Networks: Structural Observability, Kronecker-Product Network, and Chi-Square Detector*,
  arXiv:2105.10639 (2021) (source licensed under CC BY 4.0).
-/

open scoped Kronecker

public section

namespace Digraph

/-- The Kronecker (direct) product of two digraphs `G_N` and `G` has an arc `(i₁, u) → (i₂, v)`
whenever `G_N.Adj i₁ i₂` and `G.Adj u v`. -/
def kroneckerProd {S V : Type*} (G_N : Digraph S) (G : Digraph V) : Digraph (S × V) :=
  ⟨fun p q ↦ G_N.Adj p.1 q.1 ∧ G.Adj p.2 q.2⟩

/-- Definitional unfolding of `Digraph.kroneckerProd`. -/
theorem kroneckerProd_def {S V : Type*} (G_N : Digraph S) (G : Digraph V) :
    G_N.kroneckerProd G = ⟨fun p q ↦ G_N.Adj p.1 q.1 ∧ G.Adj p.2 q.2⟩ := by rfl

/-- Adjacency characterization for `Digraph.kroneckerProd`. -/
@[simp]
theorem kroneckerProd_adj {S V : Type*} (G_N : Digraph S) (G : Digraph V) (p q : S × V) :
    (G_N.kroneckerProd G).Adj p q ↔ G_N.Adj p.1 q.1 ∧ G.Adj p.2 q.2 := .rfl

/-- The Kronecker product of two structurally full-rank digraphs is structurally full-rank. -/
theorem IsStructurallyFullRank.kroneckerProd {S V : Type*} {G_N : Digraph S} {G : Digraph V}
    (hN : G_N.IsStructurallyFullRank) (hG : G.IsStructurallyFullRank) :
    (G_N.kroneckerProd G).IsStructurallyFullRank :=
  let ⟨σN, hσN⟩ := Digraph.isStructurallyFullRank_iff.mp hN
  let ⟨σ, hσ⟩ := Digraph.isStructurallyFullRank_iff.mp hG
  Digraph.isStructurallyFullRank_iff.mpr ⟨Equiv.prodCongr σN σ, fun ⟨i, v⟩ ↦ ⟨hσN i, hσ v⟩⟩

end Digraph

namespace Matrix

/-- The Kronecker product of matrices supported on `G_N` and `G` is supported on the Kronecker
product digraph `G_N.kroneckerProd G`. -/
theorem isSupportedOnDigraph_kronecker {S V R : Type*} [MulZeroClass R]
    {G_N : Digraph S} {G : Digraph V} {W : Matrix S S R} {A : Matrix V V R}
    (hW : W.IsSupportedOnDigraph G_N) (hA : A.IsSupportedOnDigraph G) :
    (W ⊗ₖ A).IsSupportedOnDigraph (G_N.kroneckerProd G) :=
  isSupportedOnDigraph_iff.mpr fun ⟨i₁, u⟩ ⟨i₂, v⟩ hne ↦ by
    simp only [kronecker_apply] at hne
    exact ⟨isSupportedOnDigraph_iff.mp hW i₁ i₂ (left_ne_zero_of_mul hne),
      isSupportedOnDigraph_iff.mp hA u v (right_ne_zero_of_mul hne)⟩

private lemma det_ne_zero_of_mulVec_injective {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    {A : Matrix V V K} (hinj : Function.Injective A.mulVec) : A.det ≠ 0 := fun hdet ↦ by
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv (hinj (by rw [hAv, Matrix.mulVec_zero]))

private lemma norm_mulVec_le_entrySum {S : Type*} [Fintype S] (B : Matrix S S ℂ) (v : S → ℂ) :
    ‖B *ᵥ v‖ ≤ (∑ i : S, ∑ j : S, ‖B i j‖) * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (norm_nonneg v))).mpr fun i ↦ ?_
  calc ‖(B *ᵥ v) i‖ ≤ ∑ j : S, ‖B i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ j : S, ‖B i j‖ * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)
    _ = (∑ j : S, ‖B i j‖) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun i' ↦ ∑ j : S, ‖B i' j‖)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
          (norm_nonneg v)

private lemma isObservable_real_iff_det_gram_ne_zero {S : Type*} [Fintype S] [DecidableEq S]
    {W : Matrix S S ℝ} {C : Matrix Unit S ℝ} :
    W.IsObservable C ↔ ((observabilityMatrix W C)ᵀ * observabilityMatrix W C).det ≠ 0 := by
  rw [← Matrix.observabilityRank_eq_card_iff_isObservable,
    Matrix.observabilityRank_eq_card_iff_mulVec_injective]
  let O := observabilityMatrix W C
  constructor
  · intro hinj; refine det_ne_zero_of_mulVec_injective fun x y hxy ↦ ?_
    have hsub : (Oᵀ * O) *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    have hdot : dotProduct (O *ᵥ (x - y)) (O *ᵥ (x - y)) = 0 :=
      calc dotProduct (O *ᵥ (x - y)) (O *ᵥ (x - y))
          = dotProduct ((x - y) ᵥ* Oᵀ) (O *ᵥ (x - y)) := by rw [Matrix.vecMul_transpose]
        _ = dotProduct (x - y) (Oᵀ *ᵥ (O *ᵥ (x - y))) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = dotProduct (x - y) ((Oᵀ * O) *ᵥ (x - y)) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hsub, dotProduct_zero]
    have hOx : O *ᵥ (x - y) = 0 := funext fun k ↦ mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp
        hdot k (Finset.mem_univ k))
    exact sub_eq_zero.mp (hinj (by rw [hOx, Matrix.mulVec_zero]))
  · intro hdet x y hxy
    have hsub : (Oᵀ * O) *ᵥ (x - y) = 0 := by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hxy, sub_self, Matrix.mulVec_zero]
    by_contra hne
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x - y, sub_ne_zero.mpr hne, hsub⟩)

/-- Fixed-network composite observability lifting: given any nonsingular matrix `W` that is
observable from every single coordinate sensor, and any reflexive digraph `G` in which every vertex
reaches a sensed vertex of `H`, there exists a nonsingular matrix `A` supported on `G` such that
the Kronecker-product system `(W ⊗ₖ A, D_H)` is observable. -/
theorem isObservable_kronecker_of_forall_isObservable_single
    {S V : Type*} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    {G : Digraph V} {H : Matrix S V ℝ} (hrefl : G.IsReflexive)
    (hreach : ∀ v : V, ∃ u ∈ sensedVertices H, Relation.ReflTransGen G.Adj v u)
    {W : Matrix S S ℝ} (hWdet : W.det ≠ 0)
    (hWobs : ∀ i : S,
      W.IsObservable (Matrix.of fun (_ : Unit) j ↦ if j = i then (1 : ℝ) else 0)) :
    ∃ A : Matrix V V ℝ, A.IsSupportedOnDigraph G ∧ A.det ≠ 0 ∧
      Matrix.IsObservable (W ⊗ₖ A)
        (Matrix.of fun (i₁, u) (i₂, v) ↦ if i₁ = i₂ then H i₁ u * H i₁ v else 0) := by
  classical
  obtain ⟨F⟩ := G.exists_reachabilityForest (sensedVertices H) hreach
  let Wℂ : Matrix S S ℂ := W.map (algebraMap ℝ ℂ)
  have hWℂdet : Wℂ.det ≠ 0 := by
    change ((algebraMap ℝ ℂ).mapMatrix W).det ≠ 0
    rw [← RingHom.map_det]; exact Complex.ofReal_ne_zero.mpr hWdet
  have hWℂinv : Wℂ⁻¹ * Wℂ = 1 := Matrix.nonsing_inv_mul Wℂ (isUnit_iff_ne_zero.mpr hWℂdet)
  let KW : ℝ := ∑ i : S, ∑ j : S, ‖Wℂ i j‖
  let KW' : ℝ := ∑ i : S, ∑ j : S, ‖Wℂ⁻¹ i j‖
  have hKW_nn : 0 ≤ KW :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hKW'_nn : 0 ≤ KW' :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let M : ℝ := KW * KW' + 2; have hM_gt : KW * KW' < M := by linarith
  have hM_gt1 : 1 < M := by nlinarith
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let d : V → ℝ := fun v ↦ M ^ (eV v : ℕ)
  have hd_pos : ∀ v : V, 0 < d v := fun v ↦ pow_pos (by linarith) _
  have hd0 : ∀ v : V, d v ≠ 0 := fun v ↦ (hd_pos v).ne'
  let A := reflexiveForestMatrix F d
  refine ⟨A, reflexiveForestMatrix_isSupportedOnDigraph F hrefl d,
    reflexiveForestMatrix_det_ne_zero F hd0, Matrix.isObservable_real_iff_pbh.mpr ?_⟩
  intro lam z hz heig
  let U := sensedVertices H; let Z : V → (S → ℂ) := fun v i ↦ z (i, v)
  have hZne : Z ≠ 0 := fun h0 ↦ hz (funext fun ⟨i, v⟩ ↦ congr_fun (congr_fun h0 v) i)
  have hslice : ∀ u : V, (d u : ℂ) • (Wℂ *ᵥ Z u) +
      ∑ v : V, (reflexiveForestEdgeWeight F u v : ℂ) • (Wℂ *ᵥ Z v) = lam • Z u := fun u ↦ by
    ext i; have he := congr_fun heig (i, u)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.add_apply] at he ⊢
    rw [Fintype.sum_prod_type_right] at he
    rw [show ∑ v : V, ∑ j : S, (((W ⊗ₖ A) (i, u) (j, v) : ℝ) : ℂ) * z (j, v) =
        ∑ v : V, (A u v : ℂ) * (Wℂ *ᵥ Z v) i from Finset.sum_congr rfl fun v _ ↦ by
      simp only [Matrix.mulVec, dotProduct, Wℂ, Z, Matrix.map_apply, Complex.coe_algebraMap,
        Matrix.kroneckerMap_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Complex.ofReal_mul]; ring] at he
    rw [show ∑ v : V, (A u v : ℂ) * (Wℂ *ᵥ Z v) i = (d u : ℂ) * (Wℂ *ᵥ Z u) i +
        ∑ v : V, (reflexiveForestEdgeWeight F u v : ℂ) * (Wℂ *ᵥ Z v) i by
      simp only [A, reflexiveForestMatrix_apply, Complex.ofReal_add, add_mul,
        Finset.sum_add_distrib]
      congr 1; rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hvu; simp [Ne.symm hvu]
      · intro hu; exact absurd (Finset.mem_univ u) hu] at he
    exact he
  have heig_bounds : ∀ (nu : ℂ) (y : S → ℂ), y ≠ 0 → Wℂ *ᵥ y = nu • y →
      ‖nu‖ ≤ KW ∧ 1 ≤ ‖nu‖ * KW' := fun nu y hy hWy ↦ by
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have h1 : ‖nu‖ * ‖y‖ ≤ KW * ‖y‖ :=
      (by rw [hWy, norm_smul] : ‖nu‖ * ‖y‖ = ‖Wℂ *ᵥ y‖).trans_le (norm_mulVec_le_entrySum Wℂ y)
    have hinv_y : y = nu • (Wℂ⁻¹ *ᵥ y) := by
      rw [← Matrix.mulVec_smul, ← hWy, Matrix.mulVec_mulVec, hWℂinv, Matrix.one_mulVec]
    have h2 : ‖y‖ ≤ ‖nu‖ * KW' * ‖y‖ :=
      calc ‖y‖ = ‖nu • (Wℂ⁻¹ *ᵥ y)‖ := congrArg norm hinv_y
        _ = ‖nu‖ * ‖Wℂ⁻¹ *ᵥ y‖ := norm_smul _ _
        _ ≤ ‖nu‖ * (KW' * ‖y‖) := mul_le_mul_of_nonneg_left
              (norm_mulVec_le_entrySum Wℂ⁻¹ y) (norm_nonneg nu)
        _ = ‖nu‖ * KW' * ‖y‖ := by ring
    exact ⟨le_of_mul_le_mul_right h1 hny, by nlinarith⟩
  obtain ⟨u₀, hZu₀, hmax⟩ := F.exists_max_dist_support hZne
  let mu : ℂ := lam / (d u₀ : ℂ)
  have hWZu₀ : Wℂ *ᵥ Z u₀ = mu • Z u₀ := by
    have hs := hslice u₀
    rw [reflexiveForestEdgeWeight_sum_eq_zero F u₀ (fun v ↦ Wℂ *ᵥ Z v) fun v hv hp ↦ by
      have hZv : Z v = 0 := by
        by_contra hvne; have hd := F.dist_parent hv
        rw [hp] at hd; have := hmax v hvne; omega
      rw [hZv, Matrix.mulVec_zero], add_zero] at hs
    have h1 := congrArg ((d u₀ : ℂ)⁻¹ • ·) hs
    simp only [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hd0 u₀)), one_smul] at h1
    simpa [mu, div_eq_inv_mul] using h1
  have hmu_bounds := heig_bounds mu (Z u₀) hZu₀ hWZu₀
  have hlam_eq : lam = (d u₀ : ℂ) * mu := by
    simp only [mu]; exact (mul_div_cancel₀ lam (Complex.ofReal_ne_zero.mpr (hd0 u₀))).symm
  have hsep : ∀ {w : V} (y : S → ℂ), w ≠ u₀ → (d w : ℂ) • (Wℂ *ᵥ y) = lam • y → y = 0 := by
    intro w y hw hy; by_contra hyne
    have hWy : Wℂ *ᵥ y = (lam / (d w : ℂ)) • y := by
      have h1 := congrArg ((d w : ℂ)⁻¹ • ·) hy
      simp only [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hd0 w)), one_smul] at h1
      simpa [div_eq_inv_mul] using h1
    have hnu := heig_bounds (lam / (d w : ℂ)) y hyne hWy
    have hnorm_nu : ‖lam / (d w : ℂ)‖ = (d u₀ / d w) * ‖mu‖ := by
      rw [hlam_eq, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hd_pos u₀).le, Real.norm_of_nonneg (hd_pos w).le]; ring
    rw [hnorm_nu] at hnu
    rcases lt_or_gt_of_ne
        (fun h : (eV w : ℕ) = (eV u₀ : ℕ) ↦ hw (eV.injective (Fin.ext h))) with hlt | hgt
    · have hratio : M ≤ d u₀ / d w := by
        rw [le_div_iff₀ (hd_pos w),
          show M * d w = M ^ ((eV w : ℕ) + 1) by simp only [d, pow_succ']]
        exact pow_le_pow_right₀ hM_gt1.le (Nat.succ_le_of_lt hlt)
      have h1 : M * ‖mu‖ ≤ KW :=
        le_trans (mul_le_mul_of_nonneg_right hratio (norm_nonneg mu)) hnu.1
      have h2 : M * (‖mu‖ * KW') ≤ KW * KW' := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hKW'_nn
      nlinarith
    · have hratio : M * d u₀ ≤ d w := by
        rw [show M * d u₀ = M ^ ((eV u₀ : ℕ) + 1) by simp only [d, pow_succ']]
        exact pow_le_pow_right₀ hM_gt1.le (Nat.succ_le_of_lt hgt)
      have h1 : d u₀ / d w * ‖mu‖ * KW' ≤ d u₀ / d w * (KW * KW') := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmu_bounds.1
          (div_nonneg (hd_pos u₀).le (hd_pos w).le)) hKW'_nn
        linarith
      have h2 : d u₀ / d w * (KW * KW') < d u₀ / d w * M :=
        mul_lt_mul_of_pos_left hM_gt (div_pos (hd_pos u₀) (hd_pos w))
      have h3 : d u₀ / d w * M ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one (hd_pos w)]; linarith
      linarith [hnu.2]
  have hoff : ∀ w : V, w ∉ F.path u₀ → Z w = 0 :=
    F.downward_induction u₀ (fun w ↦ Z w = 0) fun w hw hchildren ↦ by
      have hs := hslice w
      rw [reflexiveForestEdgeWeight_sum_eq_zero F w (fun v ↦ Wℂ *ᵥ Z v) fun v hv hp ↦ by
        rw [hchildren v hv hp, Matrix.mulVec_zero], add_zero] at hs
      exact hsep (Z w) (fun h ↦ by subst h; exact hw (F.self_mem_path w)) hs
  have hon : ∀ j ≤ F.dist u₀, ∃ α : ℂ, α ≠ 0 ∧ Z (F.parent^[j] u₀) = α • Z u₀ := by
    intro j; induction j with
    | zero => intro _; exact ⟨1, one_ne_zero, by simp⟩
    | succ j ih =>
      intro hj; obtain ⟨α, hα, hZprev⟩ := ih (Nat.le_of_succ_le hj)
      let w := F.parent^[j + 1] u₀
      have hw_ne : w ≠ u₀ := fun h ↦ by
        have hdj := F.dist_iterate_parent u₀ (j + 1) hj
        change F.dist w + (j + 1) = F.dist u₀ at hdj
        rw [h] at hdj; omega
      have hs := hslice w
      rw [reflexiveForestEdgeWeight_sum_eq_single_on_path F hj (fun v ↦ Wℂ *ᵥ Z v)
        (fun v hv ↦ by rw [hoff v hv, Matrix.mulVec_zero]), hZprev, Matrix.mulVec_smul,
        hWZu₀] at hs
      have hdiff_ne : (d u₀ : ℂ) - (d w : ℂ) ≠ 0 := fun h0 ↦
        hw_ne (eV.injective (Fin.ext ((StrictMono.injective (pow_right_strictMono₀ hM_gt1))
          (Complex.ofReal_injective (sub_eq_zero.mp h0)).symm)))
      let β : ℂ := ((d u₀ : ℂ) - (d w : ℂ))⁻¹ * α
      have hsub : (d w : ℂ) • (Wℂ *ᵥ (Z w - β • Z u₀)) = lam • (Z w - β • Z u₀) := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hWZu₀, smul_sub, smul_sub]
        have haux : (d w : ℂ) • (β • (mu • Z u₀)) + α • (mu • Z u₀) = lam • (β • Z u₀) := by
          rw [hlam_eq, smul_smul, smul_smul, smul_smul, smul_smul, ← add_smul]
          congr 1; simp only [β]; field_simp [hdiff_ne]; ring
        rw [eq_sub_of_add_eq hs, ← haux]; abel
      exact ⟨β, mul_ne_zero (inv_ne_zero hdiff_ne) hα,
        sub_eq_zero.mp (hsep (Z w - β • Z u₀) hw_ne hsub)⟩
  let r := F.parent^[F.dist u₀] u₀
  obtain ⟨α, hα, hZr⟩ := hon _ le_rfl
  obtain ⟨i₀, hi₀⟩ := mem_sensedVertices_iff.mp (F.iterate_parent_mem u₀)
  have hZu₀_i₀ : Z u₀ i₀ ≠ 0 := fun h0 ↦ by
    apply (Matrix.isObservable_real_iff_pbh.mp (hWobs i₀)) mu (Z u₀) hZu₀ hWZu₀
    ext ⟨⟩; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
      Complex.coe_algebraMap, Pi.zero_apply]
    rw [Finset.sum_eq_single i₀]
    · simp [h0]
    · intro j _ hji; simp [hji]
    · intro hm; exact absurd (Finset.mem_univ i₀) hm
  intro hDz; have h0 := congr_fun hDz (i₀, r)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
    Complex.coe_algebraMap, Pi.zero_apply] at h0
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i₀] at h0
  · rw [Finset.sum_eq_single r] at h0
    · simp only [↓reduceIte, Complex.ofReal_mul] at h0
      rw [show z (i₀, r) = α * Z u₀ i₀ from congr_fun hZr i₀] at h0
      exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hi₀)
        (Complex.ofReal_ne_zero.mpr hi₀)) (mul_ne_zero hα hZu₀_i₀) h0
    · intro v _ hvr; simp only [↓reduceIte]
      by_cases hvU : v ∈ U
      · rw [show z (i₀, v) = 0 from congr_fun (hoff v fun hm ↦
          hvr (F.eq_root_of_mem_target_of_mem_path hvU hm)) i₀, mul_zero]
      · have hHv : H i₀ v = 0 := by
          by_contra hne; exact hvU (mem_sensedVertices_iff.mpr ⟨i₀, hne⟩)
        simp [hHv]
    · intro hm; exact absurd (Finset.mem_univ r) hm
  · intro i₂ _ hi₂; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hi₂]
  · intro hm; exact absurd (Finset.mem_univ i₀) hm

/-- **Composite Kronecker-product structural observability**: if `G_N` is strongly connected and
structurally full-rank, and `G` is reflexive with every vertex reaching a sensed vertex of `H`,
then there exist nonsingular real matrices `W` supported on `G_N` and `A` supported on `G` such
that `(W ⊗ₖ A, D_H)` is observable. -/
theorem exists_kronecker_isObservable_of_isStronglyConnected
    {S V : Type*} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    {G_N : Digraph S} {G : Digraph V} {H : Matrix S V ℝ} (hrefl : G.IsReflexive)
    (hreach : ∀ v : V, ∃ u ∈ sensedVertices H, Relation.ReflTransGen G.Adj v u)
    (hrankN : G_N.IsStructurallyFullRank) (hscN : G_N.IsStronglyConnected) :
    ∃ (W : Matrix S S ℝ) (A : Matrix V V ℝ), W.IsSupportedOnDigraph G_N ∧ W.det ≠ 0 ∧
      A.IsSupportedOnDigraph G ∧ A.det ≠ 0 ∧ Matrix.IsObservable (W ⊗ₖ A)
        (Matrix.of fun (i₁, u) (i₂, v) ↦ if i₁ = i₂ then H i₁ u * H i₁ v else 0) := by
  classical
  let E := {e : S × S // G_N.Adj e.2 e.1}
  let W_sym : Matrix S S (MvPolynomial E ℝ) := Matrix.of fun i j ↦
    if h : G_N.Adj j i then MvPolynomial.X ⟨(i, j), h⟩ else 0
  let W_eval : (E → ℝ) → Matrix S S ℝ := fun x ↦ W_sym.map (MvPolynomial.eval x)
  have hWeval_supp : ∀ x : E → ℝ, (W_eval x).IsSupportedOnDigraph G_N := fun x ↦
    isSupportedOnDigraph_iff.mpr fun i j hij ↦ by
      by_contra hnot; apply hij
      simp only [W_eval, W_sym, Matrix.map_apply, Matrix.of_apply, hnot, ↓reduceDIte, map_zero]
  have hWeval_surj : ∀ W : Matrix S S ℝ, W.IsSupportedOnDigraph G_N →
      ∃ x : E → ℝ, W_eval x = W := fun W hW ↦ ⟨fun e ↦ W e.val.1 e.val.2, by
    ext i j; simp only [W_eval, W_sym, Matrix.map_apply, Matrix.of_apply]
    split_ifs with h
    · simp
    · rw [map_zero]; symm; by_contra hne; exact h (isSupportedOnDigraph_iff.mp hW i j hne)⟩
  let P_det : MvPolynomial E ℝ := W_sym.det
  have hPdet_ne : P_det ≠ 0 := fun h0 ↦ by
    obtain ⟨W₀, hW₀supp, hW₀det⟩ :=
      (Digraph.isStructurallyFullRank_iff_exists_det_ne_zero G_N).mp hrankN
    obtain ⟨x₀, hx₀⟩ := hWeval_surj W₀ hW₀supp
    apply hW₀det; have hev := congrArg (MvPolynomial.eval x₀) h0
    rw [map_zero] at hev; rw [← hx₀]; simpa [P_det, W_eval, RingHom.map_det] using hev
  let eRow_sym : S → Matrix Unit S (MvPolynomial E ℝ) :=
    fun i ↦ Matrix.of fun _ j ↦ if j = i then 1 else 0
  let eRow : S → Matrix Unit S ℝ := fun i ↦ Matrix.of fun _ j ↦ if j = i then 1 else 0
  have heRow_map : ∀ (x : E → ℝ) (i : S), (eRow_sym i).map (MvPolynomial.eval x) = eRow i :=
    fun x i ↦ by
      ext ⟨⟩ j; simp only [eRow_sym, eRow, Matrix.map_apply, Matrix.of_apply]
      split_ifs <;> simp
  let P_obs : S → MvPolynomial E ℝ := fun i ↦
    ((observabilityMatrix W_sym (eRow_sym i))ᵀ * observabilityMatrix W_sym (eRow_sym i)).det
  have hPobs_eval : ∀ (x : E → ℝ) (i : S), MvPolynomial.eval x (P_obs i) =
      ((observabilityMatrix (W_eval x) (eRow i))ᵀ *
        observabilityMatrix (W_eval x) (eRow i)).det := fun x i ↦ by
    dsimp only [P_obs, W_eval]; rw [RingHom.map_det]; congr 1
    have hmul : ((observabilityMatrix W_sym (eRow_sym i))ᵀ *
        observabilityMatrix W_sym (eRow_sym i)).map (MvPolynomial.eval x) =
        (observabilityMatrix W_sym (eRow_sym i))ᵀ.map (MvPolynomial.eval x) *
          (observabilityMatrix W_sym (eRow_sym i)).map (MvPolynomial.eval x) := by
      ext a b; simp [Matrix.mul_apply]
    exact hmul.trans (by rw [Matrix.transpose_map, ← Matrix.observabilityMatrix_map, heRow_map])
  have hPobs_ne : ∀ i : S, P_obs i ≠ 0 := fun i h0 ↦ by
    obtain ⟨W_i, hWi_supp, _, hWi_obs⟩ :=
      exists_det_ne_zero_isObservable_of_isStructurallyFullRank_of_reachable (H := eRow i) hrankN
        fun j ↦ ⟨i, mem_sensedVertices_iff.mpr ⟨(), by simp [eRow]⟩, hscN.reflTransGen j i⟩
    obtain ⟨x_i, hx_i⟩ := hWeval_surj W_i hWi_supp
    have hev := congrArg (MvPolynomial.eval x_i) h0
    rw [hPobs_eval, hx_i, map_zero] at hev
    exact isObservable_real_iff_det_gram_ne_zero.mp hWi_obs hev
  let P : MvPolynomial E ℝ := P_det * ∏ i : S, P_obs i
  have hP_ne : P ≠ 0 := mul_ne_zero hPdet_ne (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hPobs_ne i)
  obtain ⟨x, hx⟩ : ∃ x : E → ℝ, MvPolynomial.eval x P ≠ 0 := by
    by_contra hall; push Not at hall
    exact hP_ne (MvPolynomial.funext_iff.mpr fun x ↦ by simp [hall x])
  have hWdet : (W_eval x).det ≠ 0 := fun h0 ↦ hx (by
    have : MvPolynomial.eval x P_det = 0 := by simpa [P_det, W_eval, RingHom.map_det] using h0
    simp [P, this])
  have hWobs : ∀ i : S, (W_eval x).IsObservable (eRow i) := fun i ↦ by
    rw [isObservable_real_iff_det_gram_ne_zero, ← hPobs_eval]
    intro h0; apply hx
    have hprod0 : MvPolynomial.eval x (∏ j : S, P_obs j) = 0 := by
      rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) h0
    simp [P, hprod0]
  obtain ⟨A, hAsupp, hAdet, hobs⟩ :=
    isObservable_kronecker_of_forall_isObservable_single hrefl hreach hWdet hWobs
  exact ⟨W_eval x, A, hWeval_supp x, hWdet, hAsupp, hAdet, hobs⟩

/-- Necessity for Kronecker-product observability: if a sink strongly connected component `C` of
`G` contains no sensed vertex of `H` and `S` is nonempty, then `(W ⊗ₖ A, D_H)` is not observable
for any `W` and any `A` supported on `G`. -/
theorem not_isObservable_kronecker_of_sink_scc_unreach
    {S V R : Type*} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype V] [DecidableEq V]
    [CommRing R] [Nontrivial R] {G : Digraph V} {H : Matrix S V R} {W : Matrix S S R}
    {A : Matrix V V R} (hA : A.IsSupportedOnDigraph G) {C : G.SCC} (hC : C.IsSink)
    (hunsensed : Disjoint C.carrier (sensedVertices H)) :
    ¬ Matrix.IsObservable (W ⊗ₖ A)
        (Matrix.of fun (i₁, u) (i₂, v) ↦ if i₁ = i₂ then H i₁ u * H i₁ v else 0) := fun hobs ↦ by
  rw [Matrix.isObservable_iff_forall_eq_zero] at hobs
  obtain ⟨i₀⟩ := ‹Nonempty S›; obtain ⟨v₀, hv₀⟩ := C.carrier_nonempty
  let z : S × V → R := Pi.single (i₀, v₀) 1
  have hinv : ∀ k : ℕ, ∀ p : S × V, p.2 ∉ C.carrier → (((W ⊗ₖ A) ^ k) *ᵥ z) p = 0 := by
    intro k; induction k with
    | zero =>
      intro p hp; simp only [pow_zero, Matrix.one_mulVec, z]
      exact Pi.single_eq_of_ne (fun h ↦ hp (by rw [h]; exact hv₀)) 1
    | succ k ih =>
      intro ⟨i₁, u⟩ hu; rw [pow_succ', ← Matrix.mulVec_mulVec]
      change ∑ p : S × V, (W ⊗ₖ A) (i₁, u) p * (((W ⊗ₖ A) ^ k) *ᵥ z) p = 0
      refine Finset.sum_eq_zero fun ⟨i₂, v⟩ _ ↦ ?_
      by_cases hv : v ∈ C.carrier
      · have hA0 : A u v = 0 := by
          by_contra hne
          exact hu (hC.mem_carrier_of_adj hv (isSupportedOnDigraph_iff.mp hA u v hne))
        simp [Matrix.kroneckerMap_apply, hA0]
      · rw [ih (i₂, v) hv, mul_zero]
  have hzero : ∀ k : ℕ,
      ((Matrix.of fun (i₁, u) (i₂, v) ↦ if i₁ = i₂ then H i₁ u * H i₁ v else 0) *
        (W ⊗ₖ A) ^ k) *ᵥ z = 0 := fun k ↦ by
    ext ⟨i₁, u⟩; rw [← Matrix.mulVec_mulVec, Pi.zero_apply]
    change ∑ p : S × V, (if i₁ = p.1 then H i₁ u * H i₁ p.2 else 0) *
      (((W ⊗ₖ A) ^ k) *ᵥ z) p = 0
    refine Finset.sum_eq_zero fun ⟨i₂, v⟩ _ ↦ ?_
    by_cases hv : v ∈ C.carrier
    · have hHv : H i₁ v = 0 := by
        by_contra hne; exact Set.disjoint_left.mp hunsensed hv (mem_sensedVertices_iff.mpr ⟨i₁,
          hne⟩)
      split_ifs <;> simp [hHv]
    · rw [hinv k (i₂, v) hv, mul_zero]
  have h10 := congr_fun (hobs z hzero) (i₀, v₀)
  simp only [z, Pi.single_eq_same, Pi.zero_apply] at h10; exact one_ne_zero h10

/-- Joint network-plant necessity for Kronecker-product observability: if `C` is a sink strongly
connected component of `G` and `j₀ : S` cannot reach in `G_N` any sensor `i` observing a vertex
of `C`, then `(W ⊗ₖ A, D_H)` is not observable for any `W` supported on `G_N` and `A` supported on
`G`. -/
theorem not_isObservable_kronecker_of_unreach_sink_scc
    {S V R : Type*} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    [CommRing R] [Nontrivial R] {G_N : Digraph S} {G : Digraph V} {H : Matrix S V R}
    {W : Matrix S S R} {A : Matrix V V R}
    (hW : W.IsSupportedOnDigraph G_N) (hA : A.IsSupportedOnDigraph G)
    {C : G.SCC} (hC : C.IsSink) (j₀ : S)
    (hunreach : ∀ i u, u ∈ C.carrier → H i u ≠ 0 → ¬ Relation.ReflTransGen G_N.Adj j₀ i) :
    ¬ Matrix.IsObservable (W ⊗ₖ A)
        (Matrix.of fun (i₁, u) (i₂, v) ↦ if i₁ = i₂ then H i₁ u * H i₁ v else 0) := fun hobs ↦ by
  rw [Matrix.isObservable_iff_forall_eq_zero] at hobs
  obtain ⟨v₀, hv₀⟩ := C.carrier_nonempty
  let z : S × V → R := Pi.single (j₀, v₀) 1
  have hinv : ∀ k : ℕ, ∀ p : S × V,
      (¬ Relation.ReflTransGen G_N.Adj j₀ p.1 ∨ p.2 ∉ C.carrier) →
        (((W ⊗ₖ A) ^ k) *ᵥ z) p = 0 := by
    intro k; induction k with
    | zero =>
      intro p hp; simp only [pow_zero, Matrix.one_mulVec, z]
      refine Pi.single_eq_of_ne (fun h ↦ ?_) 1
      rw [h] at hp; exact hp.elim (fun h1 ↦ h1 .refl) (fun h2 ↦ h2 hv₀)
    | succ k ih =>
      intro ⟨i₁, u⟩ hu; rw [pow_succ', ← Matrix.mulVec_mulVec]
      change ∑ p : S × V, (W ⊗ₖ A) (i₁, u) p * (((W ⊗ₖ A) ^ k) *ᵥ z) p = 0
      refine Finset.sum_eq_zero fun ⟨i₂, v⟩ _ ↦ ?_
      by_cases hreach : Relation.ReflTransGen G_N.Adj j₀ i₂ ∧ v ∈ C.carrier
      · rcases hu with hi₁ | huC
        · have hW0 : W i₁ i₂ = 0 := by
            by_contra hne
            exact hi₁ (hreach.1.tail (isSupportedOnDigraph_iff.mp hW i₁ i₂ hne))
          simp [Matrix.kroneckerMap_apply, hW0]
        · have hA0 : A u v = 0 := by
            by_contra hne
            exact huC (hC.mem_carrier_of_adj hreach.2 (isSupportedOnDigraph_iff.mp hA u v hne))
          simp [Matrix.kroneckerMap_apply, hA0]
      · rw [ih (i₂, v) (not_and_or.mp hreach), mul_zero]
  have hzero : ∀ k : ℕ,
      ((Matrix.of fun (i₁, u) (i₂, v) ↦ if i₁ = i₂ then H i₁ u * H i₁ v else 0) *
        (W ⊗ₖ A) ^ k) *ᵥ z = 0 := fun k ↦ by
    ext ⟨i₁, u⟩; rw [← Matrix.mulVec_mulVec, Pi.zero_apply]
    change ∑ p : S × V, (if i₁ = p.1 then H i₁ u * H i₁ p.2 else 0) *
      (((W ⊗ₖ A) ^ k) *ᵥ z) p = 0
    refine Finset.sum_eq_zero fun ⟨i₂, v⟩ _ ↦ ?_
    by_cases hreach : Relation.ReflTransGen G_N.Adj j₀ i₂ ∧ v ∈ C.carrier
    · by_cases heq : i₁ = i₂
      · subst heq
        have hHv : H i₁ v = 0 := by
          by_contra hne; exact hunreach i₁ v hreach.2 hne hreach.1
        simp [hHv]
      · simp [heq]
    · rw [hinv k (i₂, v) (not_and_or.mp hreach), mul_zero]
  have h10 := congr_fun (hobs z hzero) (j₀, v₀)
  simp only [z, Pi.single_eq_same, Pi.zero_apply] at h10; exact one_ne_zero h10

/-! ### Concrete Witness -/

/-- Concrete witness: on the non-reflexive directed `2`-cycle `G_N` and the reflexive `2`-vertex
digraph `G` (`0 → 1` with self-loops) sensed only at vertex `1` by sensor `0`, there exist
nonsingular supported realizations `W` and `A` making `(W ⊗ₖ A, D_H)` observable. -/
theorem exists_kronecker_observable_fin_two :
    ∃ (G_N G : Digraph (Fin 2)) (H W A : Matrix (Fin 2) (Fin 2) ℝ),
      ¬ G_N.IsReflexive ∧ G_N.IsStronglyConnected ∧ G_N.IsStructurallyFullRank ∧
      G.IsReflexive ∧ W.IsSupportedOnDigraph G_N ∧ W.det ≠ 0 ∧
      A.IsSupportedOnDigraph G ∧ A.det ≠ 0 ∧
      Matrix.IsObservable (W ⊗ₖ A)
        (Matrix.of fun (i₁, u) (i₂, v) ↦ if i₁ = i₂ then H i₁ u * H i₁ v else 0) := by
  let G_N : Digraph (Fin 2) := ⟨fun i j ↦ i ≠ j⟩
  let G : Digraph (Fin 2) := ⟨fun u v ↦ u ≤ v⟩
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i v ↦ if i = 0 ∧ v = 1 then 1 else 0
  have hnotreflN : ¬ G_N.IsReflexive := fun h ↦ h.adj_self 0 rfl
  have hscN : G_N.IsStronglyConnected := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact .refl
    · exact .single (by decide : G_N.Adj 0 1)
    · exact .single (by decide : G_N.Adj 1 0)
    · exact .refl
  have hrankN : G_N.IsStructurallyFullRank :=
    Digraph.isStructurallyFullRank_iff.mpr ⟨Equiv.swap 0 1, fun i ↦ by fin_cases i <;> decide⟩
  have hrefl : G.IsReflexive := fun _ ↦ le_rfl
  have hreach : ∀ v : Fin 2, ∃ u ∈ sensedVertices H, Relation.ReflTransGen G.Adj v u := fun v ↦
    ⟨1, mem_sensedVertices_iff.mpr ⟨0, by simp [H]⟩, by
      fin_cases v
      · exact .single (by decide)
      · exact .refl⟩
  obtain ⟨W, A, hWsupp, hWdet, hAsupp, hAdet, hobs⟩ :=
    exists_kronecker_isObservable_of_isStronglyConnected hrefl hreach hrankN hscN
  exact ⟨G_N, G, H, W, A, hnotreflN, hscN, hrankN, hrefl, hWsupp, hWdet, hAsupp, hAdet, hobs⟩

end Matrix

end
