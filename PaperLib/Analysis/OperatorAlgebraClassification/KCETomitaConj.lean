module

public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.DominatedConvergence

/-!
# Tomita–Takesaki Real Subspaces and Bounded Modular Operators

This module implements the bounded Rieffel–van Daele construction for Tomita–Takesaki modular
theory on a complex Hilbert space `K` with a von Neumann algebra `M` and cyclic separating
vector `Ω`:

* Real subspaces $K_r = \overline{M_{\mathrm{sa}}\Omega}$ and
  $K'_r = \overline{M'_{\mathrm{sa}}\Omega}$, with $K'_r = (i K_r)^{\perp_{\mathbb{R}}}$.
* Bounded modular operators $P, Q, H = 1 + P - Q, T = P + Q - 1, R = \sqrt{H(2-H)}$, and
  antiunitary involution $J$ satisfying $J R = T$, $J H = (2 - H) J$, and
  $\sqrt{2 - H}(x \Omega) = \sqrt{H} J (x^* \Omega)$ for $x \in M$.

## Main declarations

* `VonNeumannAlgebra.realOrthProj`, `VonNeumannAlgebra.diagProdCLM`,
  `VonNeumannAlgebra.blockProj_mem_commutant`
* `VonNeumannAlgebra.tomitaRealSubspace`, `VonNeumannAlgebra.tomitaRealSubspace_commutant_iff`
* `VonNeumannAlgebra.tomitaP`, `VonNeumannAlgebra.tomitaQ`, `VonNeumannAlgebra.tomitaH`,
  `VonNeumannAlgebra.tomitaT`, `VonNeumannAlgebra.tomitaR`
* `VonNeumannAlgebra.tomitaJSemilinear`, `VonNeumannAlgebra.tomitaJ`,
  `VonNeumannAlgebra.tomitaConjByJ`, `VonNeumannAlgebra.tomitaConjByJ_involutive`
* `VonNeumannAlgebra.tomita_sqrt_mem`, `VonNeumannAlgebra.tomita_sqrt_mem_commutant`
-/

@[expose] public section
noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Topology
open Filter MeasureTheory TauCeti

namespace VonNeumannAlgebra

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-! ### Real Orthogonal Projections and Block Projections in $K \oplus_2 K$ -/

section RealProjAndBlock

/-- The real orthogonal projection onto a closed `ℝ`-submodule of a complex Hilbert space `K`,
with respect to the real inner product `Re ⟪x, y⟫_ℂ`. -/
def realOrthProj (S : Submodule ℝ K) (hS : IsClosed (S : Set K)) : K →L[ℝ] K :=
  let _ : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K
  have _ : CompleteSpace S := hS.completeSpace_coe
  S.starProjection

/-- The real orthogonal projection of any vector lies in the target closed `ℝ`-submodule `S`. -/
lemma realOrthProj_mem (S : Submodule ℝ K) (hS : IsClosed (S : Set K)) (x : K) :
    realOrthProj S hS x ∈ S := by
  let _ : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K
  have _ : CompleteSpace S := hS.completeSpace_coe
  exact (S.orthogonalProjectionOnto x).property

/-- The real orthogonal projection onto `S` fixes every vector `x ∈ S`. -/
lemma realOrthProj_eq_self {S : Submodule ℝ K} (hS : IsClosed (S : Set K)) {x : K} (hx : x ∈ S) :
    realOrthProj S hS x = x := by
  let _ : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K
  have _ : CompleteSpace S := hS.completeSpace_coe
  exact S.starProjection_eq_self_iff.mpr hx

/-- A vector is fixed by the real orthogonal projection onto `S` iff it belongs to `S`. -/
lemma realOrthProj_eq_self_iff {S : Submodule ℝ K} (hS : IsClosed (S : Set K)) (x : K) :
    realOrthProj S hS x = x ↔ x ∈ S :=
  ⟨fun h ↦ h ▸ realOrthProj_mem S hS x, realOrthProj_eq_self hS⟩

/-- The real orthogonal projection onto `S` is idempotent. -/
lemma realOrthProj_idem (S : Submodule ℝ K) (hS : IsClosed (S : Set K)) (x : K) :
    realOrthProj S hS (realOrthProj S hS x) = realOrthProj S hS x :=
  realOrthProj_eq_self hS (realOrthProj_mem S hS x)

/-- The real orthogonal projection onto `S` is symmetric for the real inner product `Re ⟪·, ·⟫`. -/
lemma realOrthProj_re_inner (S : Submodule ℝ K) (hS : IsClosed (S : Set K)) (x y : K) :
    (⟪realOrthProj S hS x, y⟫_ℂ).re = (⟪x, realOrthProj S hS y⟫_ℂ).re := by
  let _ : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K
  have _ : CompleteSpace S := hS.completeSpace_coe
  change ⟪S.starProjection x, y⟫_ℝ = ⟪x, S.starProjection y⟫_ℝ
  exact S.inner_starProjection_left_eq_right x y

/-- The real orthogonal projection of `x` onto `S` vanishes iff `x` is real-orthogonal to `S`. -/
lemma realOrthProj_eq_zero_iff (S : Submodule ℝ K) (hS : IsClosed (S : Set K)) (x : K) :
    realOrthProj S hS x = 0 ↔ ∀ y ∈ S, (⟪y, x⟫_ℂ).re = 0 := by
  let _ : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K
  have _ : CompleteSpace S := hS.completeSpace_coe
  change S.starProjection x = 0 ↔ ∀ y ∈ S, ⟪y, x⟫_ℝ = 0
  rw [S.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]

/-- Real inner product identity `Re ⟪x, P_S x⟫ = ‖P_S x‖ ^ 2` for a real orthogonal projection. -/
lemma realOrthProj_re_inner_self (S : Submodule ℝ K) (hS : IsClosed (S : Set K)) (x : K) :
    (⟪x, realOrthProj S hS x⟫_ℂ).re = ‖realOrthProj S hS x‖ ^ 2 := by
  have h1 : (⟪realOrthProj S hS x, realOrthProj S hS x⟫_ℂ).re =
      (⟪x, realOrthProj S hS (realOrthProj S hS x)⟫_ℂ).re :=
    realOrthProj_re_inner S hS x (realOrthProj S hS x)
  rw [realOrthProj_idem, inner_self_eq_norm_sq_to_K] at h1
  simpa [sq, Complex.mul_re] using h1.symm

/-- Real inner product identity `Re ⟪x, x - P_S x⟫ = ‖x - P_S x‖ ^ 2`. -/
lemma realOrthProj_re_inner_sub_self (S : Submodule ℝ K) (hS : IsClosed (S : Set K)) (x : K) :
    (⟪x, x - realOrthProj S hS x⟫_ℂ).re = ‖x - realOrthProj S hS x‖ ^ 2 := by
  have h1 : (⟪realOrthProj S hS x, x - realOrthProj S hS x⟫_ℂ).re = 0 := by
    rw [realOrthProj_re_inner, map_sub, realOrthProj_idem, sub_self, inner_zero_right,
      Complex.zero_re]
  have h2 : (⟪x - realOrthProj S hS x, x - realOrthProj S hS x⟫_ℂ).re =
      ‖x - realOrthProj S hS x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp [sq, Complex.mul_re]
  rw [← h2, inner_sub_left, Complex.sub_re, h1, sub_zero]

private lemma nonneg_of_isSelfAdjoint_re_inner_clm {A : K →L[ℂ] K}
    (hA : IsSelfAdjoint A) (h : ∀ v : K, 0 ≤ (⟪v, A v⟫_ℂ).re) : 0 ≤ A := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro v; refine ⟨hA.isSymmetric.coe_re_inner_apply_self v, ?_⟩
  have heq : ⟪A v, v⟫_ℂ = ⟪v, A v⟫_ℂ := hA.isSymmetric v v
  rw [heq]; exact h v

/-- Any positive bounded operator `0 ≤ A` satisfies `0 ≤ Re ⟪v, A v⟫` for every vector `v`. -/
lemma re_inner_nonneg_of_nonneg_clm {A : K →L[ℂ] K} (hA : 0 ≤ A) (v : K) :
    0 ≤ (⟪v, A v⟫_ℂ).re := by
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  rw [ContinuousLinearMap.isPositive_iff_complex] at hpos
  have hv := (hpos v).2
  have heq : ⟪A v, v⟫_ℂ = ⟪v, A v⟫_ℂ := hA.isSelfAdjoint.isSymmetric v v
  rwa [heq] at hv

/-- Diagonal action of `a : K →L[ℂ] K` on `WithLp 2 (K × K)`. -/
def diagProdCLM (a : K →L[ℂ] K) : WithLp 2 (K × K) →L[ℂ] WithLp 2 (K × K) :=
  ((WithLp.linearEquiv 2 ℂ (K × K)).symm.toLinearMap.comp
    ((a.prodMap a).toLinearMap.comp (WithLp.linearEquiv 2 ℂ (K × K)).toLinearMap)).mkContinuous
      ‖a‖ fun v ↦ by
    have hsq : ‖WithLp.toLp 2 (a v.ofLp.1, a v.ofLp.2)‖ ^ 2 ≤ (‖a‖ * ‖v‖) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
      calc ‖a v.fst‖ ^ 2 + ‖a v.snd‖ ^ 2
        _ ≤ (‖a‖ * ‖v.fst‖) ^ 2 + (‖a‖ * ‖v.snd‖) ^ 2 :=
            add_le_add (pow_le_pow_left₀ (norm_nonneg _) (a.le_opNorm _) 2)
              (pow_le_pow_left₀ (norm_nonneg _) (a.le_opNorm _) 2)
        _ = ‖a‖ ^ 2 * (‖v.fst‖ ^ 2 + ‖v.snd‖ ^ 2) := by ring
    exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg a) (norm_nonneg v))

private lemma diagProdCLM_star (a : K →L[ℂ] K) : star (diagProdCLM a) = diagProdCLM (star a) := by
  ext1 v; apply ext_inner_left ℂ; intro u
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪a u.ofLp.1, v.ofLp.1⟫_ℂ + ⟪a u.ofLp.2, v.ofLp.2⟫_ℂ =
    ⟪u.ofLp.1, (star a) v.ofLp.1⟫_ℂ + ⟪u.ofLp.2, (star a) v.ofLp.2⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right]

/-- The 2×2 operator matrix of the orthogonal projection onto a closed `M`-invariant subspace
`L ⊆ K ⊕₂ K` has entries in `M.commutant`. -/
lemma blockProj_mem_commutant (M : VonNeumannAlgebra K)
    (L : Submodule ℂ (WithLp 2 (K × K))) (hL : IsClosed (L : Set (WithLp 2 (K × K))))
    (hinv : ∀ a ∈ M, ∀ v ∈ L, diagProdCLM a v ∈ L) :
    ∃ (e11 e12 e22 : K →L[ℂ] K),
      e11 ∈ M.commutant ∧ e12 ∈ M.commutant ∧ e22 ∈ M.commutant ∧
      IsSelfAdjoint e11 ∧ 0 ≤ e11 ∧ e11 ≤ 1 ∧
      IsSelfAdjoint e22 ∧ 0 ≤ e22 ∧ e22 ≤ 1 ∧
      e12 * star e12 = e11 * (1 - e11) ∧
      (∀ x y : K, WithLp.toLp 2 (x, y) ∈ L →
        e11 x + e12 y = x ∧ (star e12) x + e22 y = y) ∧
      (∀ x y : K, WithLp.toLp 2 (x, y) ∈ Lᗮ →
        e11 x + e12 y = 0 ∧ (star e12) x + e22 y = 0) := by
  have _ : CompleteSpace L := hL.completeSpace_coe
  let P : WithLp 2 (K × K) →L[ℂ] WithLp 2 (K × K) := L.starProjection
  let inl : K →L[ℂ] WithLp 2 (K × K) :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ WithLp.toLp 2 (x, (0 : K))
        map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 (by simp)
        map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 (by simp) }
      1 fun x ↦ by
        rw [one_mul]
        exact le_of_sq_le_sq (by rw [WithLp.prod_norm_sq_eq_of_L2]; simp) (norm_nonneg x)
  let inr : K →L[ℂ] WithLp 2 (K × K) :=
    LinearMap.mkContinuous
      { toFun := fun y ↦ WithLp.toLp 2 ((0 : K), y)
        map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 (by simp)
        map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 (by simp) }
      1 fun y ↦ by
        rw [one_mul]
        exact le_of_sq_le_sq (by rw [WithLp.prod_norm_sq_eq_of_L2]; simp) (norm_nonneg y)
  let fst : WithLp 2 (K × K) →L[ℂ] K :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ v.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 fun v ↦ by
        rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg v)
        change ‖v.fst‖ ^ 2 ≤ ‖v‖ ^ 2
        rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖v.snd‖]
  let snd : WithLp 2 (K × K) →L[ℂ] K :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ v.snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 fun v ↦ by
        rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg v)
        change ‖v.snd‖ ^ 2 ≤ ‖v‖ ^ 2
        rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖v.fst‖]
  have hP_comm (a : K →L[ℂ] K) (ha : a ∈ M) : P * diagProdCLM a = diagProdCLM a * P := by
    have hinv_orth (v : WithLp 2 (K × K)) (hv : v ∈ Lᗮ) : diagProdCLM a v ∈ Lᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      have hstar : star (diagProdCLM a) u ∈ L := by
        rw [diagProdCLM_star]; exact hinv (star a) (M.star_mem' ha) u hu
      have h0 : ⟪star (diagProdCLM a) u, v⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hv _ hstar
      rwa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left] at h0
    ext1 v
    have hsplit : v = P v + (v - P v) := (add_sub_cancel _ _).symm
    have h1 : diagProdCLM a (P v) ∈ L := hinv a ha (P v) (L.orthogonalProjectionOnto v).property
    have h2 : diagProdCLM a (v - P v) ∈ Lᗮ :=
      hinv_orth (v - P v) (L.sub_starProjection_mem_orthogonal v)
    change P (diagProdCLM a v) = diagProdCLM a (P v)
    conv_lhs => rw [hsplit, map_add, map_add]
    rw [L.starProjection_eq_self_iff.mpr h1, L.starProjection_apply_eq_zero_iff.mpr h2, add_zero]
  let e11 : K →L[ℂ] K := fst.comp (P.comp inl)
  let e12 : K →L[ℂ] K := fst.comp (P.comp inr)
  let e21 : K →L[ℂ] K := snd.comp (P.comp inl)
  let e22 : K →L[ℂ] K := snd.comp (P.comp inr)
  have hfst_inner (v : WithLp 2 (K × K)) (x : K) : ⟪inl x, v⟫_ℂ = ⟪x, fst v⟫_ℂ := by
    rw [WithLp.prod_inner_apply]
    change ⟪x, v.fst⟫_ℂ + ⟪(0 : K), v.snd⟫_ℂ = ⟪x, v.fst⟫_ℂ; simp
  have hsnd_inner (v : WithLp 2 (K × K)) (y : K) : ⟪inr y, v⟫_ℂ = ⟪y, snd v⟫_ℂ := by
    rw [WithLp.prod_inner_apply]
    change ⟪(0 : K), v.fst⟫_ℂ + ⟪y, v.snd⟫_ℂ = ⟪y, v.snd⟫_ℂ; simp
  have hP_symm (u v : WithLp 2 (K × K)) : ⟪P u, v⟫_ℂ = ⟪u, P v⟫_ℂ :=
    L.inner_starProjection_left_eq_right u v
  have hP_idem (v : WithLp 2 (K × K)) : P (P v) = P v :=
    L.starProjection_eq_self_iff.mpr (L.orthogonalProjectionOnto v).property
  have he21_eq : e21 = star e12 := by
    ext1 x; apply ext_inner_left ℂ; intro y
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    change ⟪y, snd (P (inl x))⟫_ℂ = ⟪fst (P (inr y)), x⟫_ℂ
    rw [← hsnd_inner, ← hP_symm, ← inner_conj_symm (P (inr y)), hfst_inner, inner_conj_symm]
  have hdecomp (x y : K) : (P (WithLp.toLp 2 (x, y))).ofLp =
      (e11 x + e12 y, (star e12) x + e22 y) := by
    have hxy : WithLp.toLp 2 (x, y) = inl x + inr y := WithLp.ofLp_injective 2 (by simp [inl, inr])
    rw [hxy, map_add, WithLp.ofLp_add, ← he21_eq]; rfl
  have hdiag (inc : K →L[ℂ] WithLp 2 (K × K)) (prj : WithLp 2 (K × K) →L[ℂ] K)
      (hinner : ∀ v x, ⟪inc x, v⟫_ℂ = ⟪x, prj v⟫_ℂ) (hnorm : ∀ x, ‖inc x‖ ≤ ‖x‖) :
      let e := prj.comp (P.comp inc)
      IsSelfAdjoint e ∧ 0 ≤ e ∧ e ≤ 1 := by
    intro e
    have hsa : IsSelfAdjoint e := by
      rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
      ext1 x; apply ext_inner_left ℂ; intro y
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ⟪prj (P (inc y)), x⟫_ℂ = ⟪y, prj (P (inc x))⟫_ℂ
      rw [← hinner, ← inner_conj_symm, ← hinner, ← hP_symm, inner_conj_symm]
    have hnn : 0 ≤ e := nonneg_of_isSelfAdjoint_re_inner_clm hsa fun x ↦ by
      change 0 ≤ (⟪x, prj (P (inc x))⟫_ℂ).re
      rw [← hinner, ← hP_idem (inc x), ← hP_symm, inner_self_eq_norm_sq_to_K]
      simpa [sq, Complex.mul_re] using sq_nonneg ‖P (inc x)‖
    have hle : e ≤ 1 := by
      rw [← sub_nonneg]
      refine nonneg_of_isSelfAdjoint_re_inner_clm (IsSelfAdjoint.sub (IsSelfAdjoint.one _) hsa)
        fun x ↦ ?_
      rw [sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re]
      change 0 ≤ (⟪x, x⟫_ℂ).re - (⟪x, prj (P (inc x))⟫_ℂ).re
      rw [← hinner, ← hP_idem (inc x), ← hP_symm, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K]
      have h1 : ‖P (inc x)‖ ≤ ‖x‖ :=
        ((P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
          L.starProjection_norm_le)).trans (hnorm x)
      simpa [sq, Complex.mul_re] using sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) h1 2)
    exact ⟨hsa, hnn, hle⟩
  obtain ⟨he11_sa, he11_nn, he11_le⟩ := hdiag inl fst hfst_inner fun x ↦
    le_of_sq_le_sq (by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [inl]) (norm_nonneg x)
  obtain ⟨he22_sa, he22_nn, he22_le⟩ := hdiag inr snd hsnd_inner fun x ↦
    le_of_sq_le_sq (by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [inr]) (norm_nonneg x)
  have hcomm_entry (a : K →L[ℂ] K) (ha : a ∈ M) :
      e11 * a = a * e11 ∧ e12 * a = a * e12 ∧ e22 * a = a * e22 := by
    have hPa := hP_comm a ha
    have hinl (x : K) : diagProdCLM a (inl x) = inl (a x) :=
      WithLp.ofLp_injective 2 (by simp [diagProdCLM, inl])
    have hinr (x : K) : diagProdCLM a (inr x) = inr (a x) :=
      WithLp.ofLp_injective 2 (by simp [diagProdCLM, inr])
    refine ⟨?_, ?_, ?_⟩ <;> ext1 x
    · have h1 := congrArg (fun v : WithLp 2 (K × K) ↦ v.fst) (congr($hPa (inl x)))
      change (P (diagProdCLM a (inl x))).fst = (diagProdCLM a (P (inl x))).fst at h1
      rwa [hinl] at h1
    · have h1 := congrArg (fun v : WithLp 2 (K × K) ↦ v.fst) (congr($hPa (inr x)))
      change (P (diagProdCLM a (inr x))).fst = (diagProdCLM a (P (inr x))).fst at h1
      rwa [hinr] at h1
    · have h1 := congrArg (fun v : WithLp 2 (K × K) ↦ v.snd) (congr($hPa (inr x)))
      change (P (diagProdCLM a (inr x))).snd = (diagProdCLM a (P (inr x))).snd at h1
      rwa [hinr] at h1
  have hmul_id : e12 * star e12 = e11 * (1 - e11) := by
    ext1 x
    have h1 : P (P (inl x)) = P (inl x) := hP_idem (inl x)
    have h2 : P (inl x) = WithLp.toLp 2 (e11 x, (star e12) x) := WithLp.ofLp_injective 2 <| by
      have hd := hdecomp x 0; simp only [map_zero, add_zero] at hd; exact hd
    rw [h2] at h1
    have h3 := congrArg (fun v : WithLp 2 (K × K) ↦ v.ofLp.1) h1
    rw [hdecomp] at h3; dsimp only at h3
    change e12 ((star e12) x) = e11 (x - e11 x)
    rw [map_sub]; exact eq_sub_of_add_eq' h3
  refine ⟨e11, e12, e22,
    M.mem_commutant_iff.mpr fun a ha ↦ (hcomm_entry a ha).1.symm,
    M.mem_commutant_iff.mpr fun a ha ↦ (hcomm_entry a ha).2.1.symm,
    M.mem_commutant_iff.mpr fun a ha ↦ (hcomm_entry a ha).2.2.symm,
    he11_sa, he11_nn, he11_le, he22_sa, he22_nn, he22_le, hmul_id, ?_, ?_⟩
  · intro x y hxy
    have h1 := congrArg WithLp.ofLp (L.starProjection_eq_self_iff.mpr hxy)
    rw [hdecomp] at h1; exact Prod.mk.inj h1
  · intro x y hxy
    have h1 := congrArg WithLp.ofLp (L.starProjection_apply_eq_zero_iff.mpr hxy)
    rw [hdecomp] at h1; exact Prod.mk.inj h1

/-- The closed real subspace `K_r(M, Ω) = closure (span_ℝ {a Ω | a ∈ M, a* = a})`. -/
def tomitaRealSubspace (M : VonNeumannAlgebra K) (Ω : K) : Submodule ℝ K :=
  (Submodule.span ℝ {v : K | ∃ a ∈ M, IsSelfAdjoint a ∧ v = a Ω}).topologicalClosure

/-- The Tomita real subspace `tomitaRealSubspace M Ω` is closed in `K`. -/
lemma isClosed_tomitaRealSubspace (M : VonNeumannAlgebra K) (Ω : K) :
    IsClosed (tomitaRealSubspace M Ω : Set K) := isClosed_closure

/-- For any self-adjoint `a ∈ M`, the vector `a Ω` belongs to `tomitaRealSubspace M Ω`. -/
lemma mem_tomitaRealSubspace_of_sa {M : VonNeumannAlgebra K} {Ω : K} {a : K →L[ℂ] K}
    (ha : a ∈ M) (hsa : IsSelfAdjoint a) : a Ω ∈ tomitaRealSubspace M Ω :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, ha, hsa, rfl⟩)

/-- The vector `Ω` belongs to `tomitaRealSubspace M Ω`. -/
lemma omega_mem_tomitaRealSubspace (M : VonNeumannAlgebra K) (Ω : K) :
    Ω ∈ tomitaRealSubspace M Ω := by
  simpa using mem_tomitaRealSubspace_of_sa (M := M) (Ω := Ω) M.one_mem (IsSelfAdjoint.one _)

/-- Decompose any element of a von Neumann algebra as `a₁ + i a₂` with `a₁, a₂` self-adjoint. -/
lemma sa_decomp (M : VonNeumannAlgebra K) {a : K →L[ℂ] K} (ha : a ∈ M) :
    ∃ a₁ a₂ : K →L[ℂ] K, a₁ ∈ M ∧ a₂ ∈ M ∧ IsSelfAdjoint a₁ ∧ IsSelfAdjoint a₂ ∧
      a = a₁ + Complex.I • a₂ ∧ star a = a₁ - Complex.I • a₂ := by
  let a₁ := ((2 : ℂ)⁻¹) • (a + star a)
  let a₂ := (-(Complex.I * (2 : ℂ)⁻¹)) • (a - star a)
  have ha₁ : a₁ ∈ M := M.smul_mem (M.add_mem ha (M.star_mem' ha)) _
  have ha₂ : a₂ ∈ M := M.smul_mem (M.sub_mem ha (M.star_mem' ha)) _
  have hsa₁ : IsSelfAdjoint a₁ := by
    rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]
    congr 1; simp
  have hsa₂ : IsSelfAdjoint a₂ := by
    rw [IsSelfAdjoint, star_smul, star_sub, star_star]
    have hconj : star (-(Complex.I * (2 : ℂ)⁻¹)) = Complex.I * (2 : ℂ)⁻¹ := by
      simp [RCLike.star_def]
    rw [hconj, ← neg_sub, smul_neg, ← neg_smul]
  have hI2 : Complex.I * -(Complex.I * (2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
  refine ⟨a₁, a₂, ha₁, ha₂, hsa₁, hsa₂, ?_, ?_⟩
  · ext1 v; simp only [a₁, a₂, add_apply, sub_apply, smul_apply]
    rw [smul_smul, hI2, ← smul_add,
      show a v + (star a) v + (a v - (star a) v) = (2 : ℂ) • a v by rw [two_smul]; abel,
      smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  · ext1 v; simp only [a₁, a₂, add_apply, sub_apply, smul_apply]
    rw [smul_smul, hI2, ← smul_sub,
      show a v + (star a) v - (a v - (star a) v) = (2 : ℂ) • (star a) v by rw [two_smul]; abel,
      smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- Rieffel–van Daele real-subspace duality: for a cyclic vector `Ω` of `M`,
`K'_r = (i K_r)^{\perp_ℝ}`. -/
theorem tomitaRealSubspace_commutant_iff (M : VonNeumannAlgebra K) (Ω : K)
    (hΩ_cyc : M.IsCyclicVector Ω) (ξ : K) :
    ξ ∈ tomitaRealSubspace M.commutant Ω ↔
      ∀ η ∈ tomitaRealSubspace M Ω, (⟪Complex.I • η, ξ⟫_ℂ).re = 0 := by
  have hfwd : ∀ ξ' ∈ tomitaRealSubspace M.commutant Ω,
      ∀ η ∈ tomitaRealSubspace M Ω, (⟪Complex.I • η, ξ'⟫_ℂ).re = 0 := by
    intro ξ' hξ' η hη
    let T₁ : Submodule ℝ K :=
      { carrier := {w : K | ∀ u ∈ tomitaRealSubspace M Ω, (⟪Complex.I • u, w⟫_ℂ).re = 0}
        add_mem' := fun {w₁ w₂} h1 h2 u hu ↦ by
          rw [inner_add_right, Complex.add_re, h1 u hu, h2 u hu, add_zero]
        zero_mem' := fun u _ ↦ by simp
        smul_mem' := fun r {w} hw u hu ↦ by
          rw [show r • w = (r : ℂ) • w from rfl, inner_smul_right, Complex.re_ofReal_mul,
            hw u hu, mul_zero] }
    have hcl₁ : IsClosed (T₁ : Set K) := by
      have hset : (T₁ : Set K) =
          ⋂ u ∈ tomitaRealSubspace M Ω, {w : K | (⟪Complex.I • u, w⟫_ℂ).re = 0} := by
        ext w; simp [T₁]
      rw [hset]
      exact isClosed_iInter fun u ↦ isClosed_iInter fun _ ↦
        isClosed_eq (Complex.continuous_re.comp (continuous_const.inner continuous_id))
          continuous_const
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hcl₁ hξ' η hη
    rintro _ ⟨b', hb', hb'_sa, rfl⟩ u hu
    let T₂ : Submodule ℝ K :=
      { carrier := {v : K | (⟪Complex.I • v, b' Ω⟫_ℂ).re = 0}
        add_mem' := fun {v₁ v₂} h1 h2 ↦ by
          change (⟪Complex.I • (v₁ + v₂), b' Ω⟫_ℂ).re = 0
          rw [smul_add, inner_add_left, Complex.add_re, h1, h2, add_zero]
        zero_mem' := by simp
        smul_mem' := fun r {v} hv ↦ by
          change (⟪Complex.I • (r • v), b' Ω⟫_ℂ).re = 0
          rw [smul_comm, show r • (Complex.I • v) = (r : ℂ) • (Complex.I • v) from rfl,
            inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, hv, mul_zero] }
    have hcl₂ : IsClosed (T₂ : Set K) :=
      isClosed_eq (Complex.continuous_re.comp
        ((continuous_const.smul continuous_id).inner continuous_const)) continuous_const
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hcl₂ hu
    rintro _ ⟨a, ha, ha_sa, rfl⟩
    have hsa : IsSelfAdjoint (b' * a) := by
      rw [IsSelfAdjoint, star_mul, ha_sa.star_eq, hb'_sa.star_eq]
      exact M.mem_commutant_iff.mp hb' a ha
    have him : (⟪a Ω, b' Ω⟫_ℂ).im = 0 := by
      have heq : ⟪a Ω, b' Ω⟫_ℂ = ⟪(b' * a) Ω, Ω⟫_ℂ := by
        change ⟪a Ω, b' Ω⟫_ℂ = ⟪b' (a Ω), Ω⟫_ℂ
        conv_lhs => rw [← hb'_sa.star_eq, ContinuousLinearMap.star_eq_adjoint]
        rw [ContinuousLinearMap.adjoint_inner_right]
      rw [heq]
      have him_eq := congrArg Complex.im (hsa.isSymmetric.coe_re_inner_apply_self Ω)
      simpa using him_eq.symm
    change (⟪Complex.I • a Ω, b' Ω⟫_ℂ).re = 0
    rw [inner_smul_left, show (starRingEnd ℂ) Complex.I = -Complex.I by simp,
      neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg, him]
  refine ⟨hfwd ξ, fun horth ↦ ?_⟩
  let Q := realOrthProj (tomitaRealSubspace M.commutant Ω) (isClosed_tomitaRealSubspace _ _)
  let ζ : K := ξ - Q ξ
  have hζ_orth_M : ∀ η ∈ tomitaRealSubspace M Ω, (⟪Complex.I • η, ζ⟫_ℂ).re = 0 := by
    intro η hη
    rw [inner_sub_right, Complex.sub_re, horth η hη,
      hfwd (Q ξ) (realOrthProj_mem _ _ ξ) η hη, sub_zero]
  have hζ_orth_M' : ∀ η' ∈ tomitaRealSubspace M.commutant Ω, (⟪η', ζ⟫_ℂ).re = 0 := by
    intro η' hη'
    rw [← realOrthProj_eq_self (isClosed_tomitaRealSubspace _ _) hη',
      realOrthProj_re_inner, map_sub, realOrthProj_idem, sub_self, inner_zero_right,
      Complex.zero_re]
  suffices hζ0 : ζ = 0 by
    have hξQ : ξ = Q ξ := sub_eq_zero.mp hζ0
    rw [hξQ]; exact realOrthProj_mem _ _ ξ
  have hinner_eq (b : K →L[ℂ] K) (hb : b ∈ M) : ⟪b Ω, ζ⟫_ℂ = ⟪ζ, (star b) Ω⟫_ℂ := by
    obtain ⟨a₁, a₂, ha₁, ha₂, hsa₁, hsa₂, rfl, hstar⟩ := sa_decomp M hb
    have hsym (a : K →L[ℂ] K) (ha : a ∈ M) (hsa : IsSelfAdjoint a) : ⟪a Ω, ζ⟫_ℂ = ⟪ζ, a Ω⟫_ℂ := by
      have h0 := hζ_orth_M (a Ω) (mem_tomitaRealSubspace_of_sa ha hsa)
      rw [inner_smul_left, show (starRingEnd ℂ) Complex.I = -Complex.I by simp,
        neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] at h0
      rw [← inner_conj_symm ζ (a Ω)]; exact (Complex.conj_eq_iff_im.mpr h0).symm
    rw [hstar]; simp only [add_apply, sub_apply, smul_apply, inner_add_left, inner_smul_left,
      inner_sub_right, inner_smul_right, hsym a₁ ha₁ hsa₁, hsym a₂ ha₂ hsa₂,
      show (starRingEnd ℂ) Complex.I = -Complex.I by simp]
    ring
  let L0 : Submodule ℂ (WithLp 2 (K × K)) :=
    { carrier := {v | ∃ a ∈ M, v = WithLp.toLp 2 (a Ω, a ζ)}
      add_mem' := fun ⟨a, ha, h1⟩ ⟨b, hb, h2⟩ ↦
        ⟨a + b, M.add_mem ha hb, h1 ▸ h2 ▸ WithLp.ofLp_injective 2 (by simp)⟩
      zero_mem' := ⟨0, M.zero_mem, WithLp.ofLp_injective 2 rfl⟩
      smul_mem' := fun c _ ⟨a, ha, h1⟩ ↦
        ⟨c • a, M.smul_mem ha c, h1 ▸ WithLp.ofLp_injective 2 (by simp)⟩ }
  let L : Submodule ℂ (WithLp 2 (K × K)) := L0.topologicalClosure
  have hinv (a : K →L[ℂ] K) (ha : a ∈ M) (v : WithLp 2 (K × K)) (hv : v ∈ L) :
      diagProdCLM a v ∈ L :=
    closure_minimal (by
      rintro _ ⟨b, hb, rfl⟩
      exact Submodule.le_topologicalClosure _ ⟨a * b, M.mul_mem ha hb, rfl⟩)
      (isClosed_closure.preimage (diagProdCLM a).continuous) hv
  obtain ⟨e11, e12, e22, he11, he12, -, he11_sa, he11_nn, -, he22_sa, -, he22_le, hmul,
    hmemL, horthL⟩ := blockProj_mem_commutant M L isClosed_closure hinv
  have h1 : e11 Ω + e12 ζ = Ω ∧ (star e12) Ω + e22 ζ = ζ :=
    hmemL Ω ζ (Submodule.le_topologicalClosure _ ⟨1, M.one_mem, by simp⟩)
  have h2 : e11 ζ + e12 (-Ω) = 0 ∧ (star e12) ζ + e22 (-Ω) = 0 := by
    refine horthL ζ (-Ω) ((Submodule.mem_orthogonal _ _).mpr fun v hv ↦ closure_minimal ?_
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hv)
    rintro _ ⟨a, ha, rfl⟩
    change ⟪WithLp.toLp 2 (a Ω, a ζ), WithLp.toLp 2 (ζ, -Ω)⟫_ℂ = 0
    rw [WithLp.prod_inner_apply]
    change ⟪a Ω, ζ⟫_ℂ + ⟪a ζ, -Ω⟫_ℂ = 0
    rw [inner_neg_right, hinner_eq a ha,
      show ⟪ζ, (star a) Ω⟫_ℂ = ⟪a ζ, Ω⟫_ℂ by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]]
    ring
  have heq_sum : (e12 + star e12) Ω = (e11 + (1 - e22)) ζ := by
    have ha : e12 Ω = e11 ζ := by
      have := h2.1; rw [map_neg, ← sub_eq_add_neg, sub_eq_zero] at this; exact this.symm
    have hb : (star e12) Ω = (1 - e22) ζ := by
      rw [sub_apply, one_apply_eq_self]; exact eq_sub_of_add_eq h1.2
    rw [add_apply, add_apply, ha, hb]
  have hsum_sa : IsSelfAdjoint (e12 + star e12) := by
    rw [IsSelfAdjoint, star_add, star_star, add_comm]
  have hsum_orth : (⟪(e12 + star e12) Ω, ζ⟫_ℂ).re = 0 :=
    hζ_orth_M' _ (mem_tomitaRealSubspace_of_sa
      (M.commutant.add_mem he12 (M.commutant.star_mem' he12)) hsum_sa)
  rw [heq_sum, add_apply, inner_add_left, Complex.add_re] at hsum_orth
  have hnn1 : 0 ≤ (⟪e11 ζ, ζ⟫_ℂ).re := by
    rw [show ⟪e11 ζ, ζ⟫_ℂ = ⟪ζ, e11 ζ⟫_ℂ from he11_sa.isSymmetric ζ ζ]
    exact re_inner_nonneg_of_nonneg_clm he11_nn ζ
  have hnn2 : 0 ≤ (⟪(1 - e22) ζ, ζ⟫_ℂ).re := by
    rw [show ⟪(1 - e22) ζ, ζ⟫_ℂ = ⟪ζ, (1 - e22) ζ⟫_ℂ from
      (IsSelfAdjoint.sub (IsSelfAdjoint.one _) he22_sa).isSymmetric ζ ζ]
    exact re_inner_nonneg_of_nonneg_clm (sub_nonneg.mpr he22_le) ζ
  have he11_inner0 : (⟪ζ, e11 ζ⟫_ℂ).re = 0 := by
    rw [← show ⟪e11 ζ, ζ⟫_ℂ = ⟪ζ, e11 ζ⟫_ℂ from he11_sa.isSymmetric ζ ζ]; linarith
  have he11_ζ : e11 ζ = 0 := by
    obtain ⟨Q1, hQ1⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp he11_nn
    have hnorm0 : ‖Q1 ζ‖ ^ 2 = 0 := by
      have hq : ⟪ζ, e11 ζ⟫_ℂ = ⟪Q1 ζ, Q1 ζ⟫_ℂ := by
        rw [hQ1]; change ⟪ζ, (star Q1) (Q1 ζ)⟫_ℂ = _
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      rw [hq, inner_self_eq_norm_sq_to_K] at he11_inner0
      simpa [sq, Complex.mul_re] using he11_inner0
    have hQ1ζ : Q1 ζ = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (Q1 ζ)])
    rw [hQ1]; change (star Q1) (Q1 ζ) = 0; rw [hQ1ζ, map_zero]
  let p : K →L[ℂ] K := (LinearMap.ker e11.toLinearMap).starProjection
  have hp_mem : p ∈ M.commutant := by
    have hsum : p + (LinearMap.ker e11.toLinearMap)ᗮ.starProjection = 1 := by
      ext1 v; exact Submodule.starProjection_add_starProjection_orthogonal v
    rw [show p = 1 - (LinearMap.ker e11.toLinearMap)ᗮ.starProjection from eq_sub_of_add_eq hsum]
    exact M.commutant.sub_mem M.commutant.one_mem
      (M.commutant.starProjection_ker_orthogonal_mem he11)
  have hp_e11 : p * e11 = 0 := by
    have he11_p : e11 * p = 0 := by
      ext1 v
      exact LinearMap.mem_ker.mp
          ((LinearMap.ker e11.toLinearMap).orthogonalProjectionOnto v).property
    have hp_sa : IsSelfAdjoint p := by
      rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
      ext1 u; apply ext_inner_left ℂ; intro v
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact (LinearMap.ker e11.toLinearMap).inner_starProjection_left_eq_right v u
    rw [show p * e11 = star (e11 * p) by rw [star_mul, hp_sa.star_eq, he11_sa.star_eq],
      he11_p, star_zero]
  have hp_e12 : p * e12 = 0 := by
    have h0 : p * e12 * star (p * e12) = 0 := by
      calc p * e12 * star (p * e12)
        _ = p * (e12 * star e12) * star p := by rw [star_mul]; noncomm_ring
        _ = (p * e11) * (1 - e11) * star p := by rw [hmul]; noncomm_ring
        _ = 0 := by rw [hp_e11, zero_mul, zero_mul]
    have h := CStarRing.norm_star_mul_self (x := star (p * e12))
    rw [star_star, h0, norm_zero, norm_star] at h
    exact norm_eq_zero.mp (mul_self_eq_zero.mp h.symm)
  have hp_Ω : p Ω = 0 := by
    rw [← h1.1, map_add]; change (p * e11) Ω + (p * e12) ζ = 0; rw [hp_e11, hp_e12]; simp
  have hp_zero : p = 0 :=
    (M.isCyclicVector_iff_isSeparatingVector_commutant.mp hΩ_cyc) hp_mem hp_Ω
  have hpζ : p ζ = ζ := (LinearMap.ker e11.toLinearMap).starProjection_eq_self_iff.mpr he11_ζ
  rw [hp_zero, zero_apply] at hpζ; exact hpζ.symm

end RealProjAndBlock

/-! ### Bounded Modular Operators `P, Q, H, T, R, J` and Bounded Identities -/

section BoundedModularOperators

/-- Real orthogonal projection `P` onto `K_r = tomitaRealSubspace M Ω`. -/
def tomitaP (M : VonNeumannAlgebra K) (Ω : K) : K →L[ℝ] K :=
  realOrthProj (tomitaRealSubspace M Ω) (isClosed_tomitaRealSubspace M Ω)

/-- Real orthogonal projection `Q` onto `K'_r = tomitaRealSubspace M.commutant Ω`. -/
def tomitaQ (M : VonNeumannAlgebra K) (Ω : K) : K →L[ℝ] K :=
  realOrthProj (tomitaRealSubspace M.commutant Ω) (isClosed_tomitaRealSubspace M.commutant Ω)

/-- The real orthogonal projection `tomitaP M Ω` is idempotent. -/
lemma tomitaP_idem (M : VonNeumannAlgebra K) (Ω : K) (x : K) :
    tomitaP M Ω (tomitaP M Ω x) = tomitaP M Ω x := realOrthProj_idem _ _ x

/-- The real orthogonal projection `tomitaQ M Ω` is idempotent. -/
lemma tomitaQ_idem (M : VonNeumannAlgebra K) (Ω : K) (x : K) :
    tomitaQ M Ω (tomitaQ M Ω x) = tomitaQ M Ω x := realOrthProj_idem _ _ x

/-- The real orthogonal projection `tomitaP M Ω` fixes `Ω`. -/
lemma tomitaP_omega (M : VonNeumannAlgebra K) (Ω : K) :
    tomitaP M Ω Ω = Ω := realOrthProj_eq_self _ (omega_mem_tomitaRealSubspace M Ω)

/-- The real orthogonal projection `tomitaQ M Ω` fixes `Ω`. -/
lemma tomitaQ_omega (M : VonNeumannAlgebra K) (Ω : K) :
    tomitaQ M Ω Ω = Ω := realOrthProj_eq_self _ (omega_mem_tomitaRealSubspace M.commutant Ω)

/-- Passing to the commutant turns `tomitaQ` into `tomitaP`: `Q(M', Ω) = P(M, Ω)`. -/
lemma tomitaQ_commutant (M : VonNeumannAlgebra K) (Ω : K) :
    tomitaQ M.commutant Ω = tomitaP M Ω := by
  simp [tomitaP, tomitaQ, M.commutant_commutant]

/-- Commutation relation `i • Q x = i • x - P (i • x)` between `i`, `P`, and `Q`. -/
lemma tomitaI_Q (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) (x : K) :
    Complex.I • tomitaQ M Ω x = Complex.I • x - tomitaP M Ω (Complex.I • x) := by
  let S := tomitaRealSubspace M Ω
  let S' := tomitaRealSubspace M.commutant Ω
  have hP := isClosed_tomitaRealSubspace M Ω
  have hQ := isClosed_tomitaRealSubspace M.commutant Ω
  have hmem1 : tomitaQ M Ω x ∈ S' := realOrthProj_mem S' hQ x
  have horth1 : ∀ η ∈ S, (⟪η, Complex.I • tomitaQ M Ω x⟫_ℂ).re = 0 := by
    intro η hη
    have h0 := (tomitaRealSubspace_commutant_iff M Ω hΩ_cyc (tomitaQ M Ω x)).mp hmem1 η hη
    rw [inner_smul_left, show (starRingEnd ℂ) Complex.I = -Complex.I by simp,
      neg_mul, Complex.neg_re, neg_eq_zero] at h0
    rw [inner_smul_right]; exact h0
  have hmem2 : Complex.I • (x - tomitaQ M Ω x) ∈ S := by
    have horth2 : ∀ η' ∈ S', (⟪Complex.I • η', Complex.I • (x - tomitaQ M Ω x)⟫_ℂ).re = 0 := by
      intro η' hη'
      rw [inner_smul_left, inner_smul_right, show (starRingEnd ℂ) Complex.I = -Complex.I by simp,
        ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      change (⟪η', x - realOrthProj S' hQ x⟫_ℂ).re = 0
      rw [← realOrthProj_eq_self hQ hη', realOrthProj_re_inner, map_sub, realOrthProj_idem,
        sub_self, inner_zero_right, Complex.zero_re]
    have hmem2' := (tomitaRealSubspace_commutant_iff M.commutant Ω hΩ_sep _).mpr horth2
    simpa [S, M.commutant_commutant] using hmem2'
  have hsplit : Complex.I • x =
      Complex.I • (x - tomitaQ M Ω x) + Complex.I • tomitaQ M Ω x := by
    rw [smul_sub, sub_add_cancel]
  have hP_apply : tomitaP M Ω (Complex.I • x) = Complex.I • (x - tomitaQ M Ω x) := by
    conv_lhs => rw [hsplit, map_add]
    change realOrthProj S hP (Complex.I • (x - tomitaQ M Ω x)) +
      realOrthProj S hP (Complex.I • tomitaQ M Ω x) = _
    rw [realOrthProj_eq_self hP hmem2, (realOrthProj_eq_zero_iff S hP _).mpr horth1, add_zero]
  rw [hP_apply, smul_sub, sub_sub_cancel]

/-- Commutation relation `i • P x = i • x - Q (i • x)` between `i`, `P`, and `Q`. -/
lemma tomitaI_P (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) (x : K) :
    Complex.I • tomitaP M Ω x = Complex.I • x - tomitaQ M Ω (Complex.I • x) := by
  have h := tomitaI_Q M.commutant Ω hΩ_sep (by rwa [M.commutant_commutant]) x
  simpa [tomitaP, tomitaQ, M.commutant_commutant] using h

/-- The bounded positive modular operator `H = 1 + P - Q : K →L[ℂ] K`. -/
def tomitaH (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) : K →L[ℂ] K :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x + tomitaP M Ω x - tomitaQ M Ω x
      map_add' := fun x y ↦ by simp only [map_add]; abel
      map_smul' := fun c x ↦ by
        have hI (v : K) : Complex.I • (v + tomitaP M Ω v - tomitaQ M Ω v) =
            Complex.I • v + tomitaP M Ω (Complex.I • v) - tomitaQ M Ω (Complex.I • v) := by
          rw [smul_sub, smul_add, tomitaI_P M Ω hΩ_cyc hΩ_sep v, tomitaI_Q M Ω hΩ_cyc hΩ_sep v]
          abel
        have hdecomp (v : K) : c • v = c.re • v + c.im • (Complex.I • v) := by
          have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
          conv_lhs => rw [hc, add_smul, mul_smul]
          simp [Complex.coe_smul]
        simp only [RingHom.id_apply]
        rw [hdecomp x, hdecomp (x + tomitaP M Ω x - tomitaQ M Ω x), hI x]
        simp only [map_add, map_smul, smul_add, smul_sub]
        abel }
    3 fun x ↦ by
      have hnorm (S : Submodule ℝ K) (hS : IsClosed (S : Set K)) : ‖realOrthProj S hS x‖ ≤ ‖x‖ := by
        let _ : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K
        have _ : CompleteSpace S := hS.completeSpace_coe
        exact (S.starProjection.le_opNorm x).trans
          (mul_le_of_le_one_left (norm_nonneg x) S.starProjection_norm_le)
      have hP : ‖tomitaP M Ω x‖ ≤ ‖x‖ := hnorm _ _
      have hQ : ‖tomitaQ M Ω x‖ ≤ ‖x‖ := hnorm _ _
      calc ‖x + tomitaP M Ω x - tomitaQ M Ω x‖
        _ ≤ ‖x + tomitaP M Ω x‖ + ‖tomitaQ M Ω x‖ := norm_sub_le _ _
        _ ≤ ‖x‖ + ‖tomitaP M Ω x‖ + ‖tomitaQ M Ω x‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ 3 * ‖x‖ := by linarith

/-- Pointwise formula `H x = x + P x - Q x` for the bounded modular operator `tomitaH`. -/
lemma tomitaH_apply (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) (x : K) :
    tomitaH M Ω hΩ_cyc hΩ_sep x = x + tomitaP M Ω x - tomitaQ M Ω x := rfl

/-- The bounded modular operator `tomitaH` is self-adjoint. -/
lemma tomitaH_isSelfAdjoint (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) :
    IsSelfAdjoint (tomitaH M Ω hΩ_cyc hΩ_sep) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  ext1 y; apply ext_inner_left ℂ; intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hre (u v : K) : (⟪tomitaH M Ω hΩ_cyc hΩ_sep u, v⟫_ℂ).re =
      (⟪u, tomitaH M Ω hΩ_cyc hΩ_sep v⟫_ℂ).re := by
    simp only [tomitaH_apply, inner_sub_left, inner_add_left, inner_sub_right, inner_add_right,
      Complex.sub_re, Complex.add_re]
    change (⟪u, v⟫_ℂ).re + (⟪realOrthProj _ _ u, v⟫_ℂ).re - (⟪realOrthProj _ _ u, v⟫_ℂ).re =
      (⟪u, v⟫_ℂ).re + (⟪u, realOrthProj _ _ v⟫_ℂ).re - (⟪u, realOrthProj _ _ v⟫_ℂ).re
    rw [realOrthProj_re_inner (tomitaRealSubspace M Ω),
      realOrthProj_re_inner (tomitaRealSubspace M.commutant Ω)]
  apply Complex.ext
  · exact hre x y
  · have hI := hre x (Complex.I • y)
    rw [map_smul, inner_smul_right, inner_smul_right, Complex.I_mul_re, Complex.I_mul_re] at hI
    linarith

/-- The bounded modular operator `tomitaH` is positive (`0 ≤ H`). -/
lemma tomitaH_nonneg (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) :
    0 ≤ tomitaH M Ω hΩ_cyc hΩ_sep := by
  refine nonneg_of_isSelfAdjoint_re_inner_clm (tomitaH_isSelfAdjoint M Ω hΩ_cyc hΩ_sep) fun x ↦ ?_
  rw [tomitaH_apply, show x + tomitaP M Ω x - tomitaQ M Ω x =
    tomitaP M Ω x + (x - tomitaQ M Ω x) by abel, inner_add_right, Complex.add_re]
  change 0 ≤ (⟪x, realOrthProj _ _ x⟫_ℂ).re + (⟪x, x - realOrthProj _ _ x⟫_ℂ).re
  rw [realOrthProj_re_inner_self, realOrthProj_re_inner_sub_self]
  positivity

/-- The bounded modular operator `tomitaH` satisfies the upper bound `H ≤ 2 • 1`. -/
lemma tomitaH_le_two (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) :
    tomitaH M Ω hΩ_cyc hΩ_sep ≤ (2 : ℝ) • (1 : K →L[ℂ] K) := by
  rw [← sub_nonneg]
  have hsa2 : IsSelfAdjoint ((2 : ℝ) • (1 : K →L[ℂ] K)) := by
    rw [IsSelfAdjoint, star_smul, star_trivial, star_one]
  refine nonneg_of_isSelfAdjoint_re_inner_clm
    (IsSelfAdjoint.sub hsa2 (tomitaH_isSelfAdjoint M Ω hΩ_cyc hΩ_sep)) fun x ↦ ?_
  have heq : ((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep) x =
      (x - tomitaP M Ω x) + tomitaQ M Ω x := by
    rw [sub_apply, smul_apply, one_apply_eq_self, tomitaH_apply, two_smul]; abel
  rw [heq, inner_add_right, Complex.add_re]
  change 0 ≤ (⟪x, x - realOrthProj _ _ x⟫_ℂ).re + (⟪x, realOrthProj _ _ x⟫_ℂ).re
  rw [realOrthProj_re_inner_sub_self, realOrthProj_re_inner_self]
  positivity

/-- The bounded modular operator `tomitaH` fixes the cyclic separating vector `Ω`. -/
lemma tomitaH_omega (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) :
    tomitaH M Ω hΩ_cyc hΩ_sep Ω = Ω := by
  rw [tomitaH_apply, tomitaP_omega, tomitaQ_omega, add_sub_cancel_right]

/-- The bounded modular operator `tomitaH` is injective. -/
lemma tomitaH_injective (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) :
    Function.Injective (tomitaH M Ω hΩ_cyc hΩ_sep) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  have hre : (⟪x, tomitaH M Ω hΩ_cyc hΩ_sep x⟫_ℂ).re = 0 := by rw [hx, inner_zero_right]; rfl
  rw [tomitaH_apply, show x + tomitaP M Ω x - tomitaQ M Ω x =
    tomitaP M Ω x + (x - tomitaQ M Ω x) by abel, inner_add_right, Complex.add_re] at hre
  have hre' : ‖tomitaP M Ω x‖ ^ 2 + ‖x - tomitaQ M Ω x‖ ^ 2 = 0 := by
    have h1 := realOrthProj_re_inner_self (tomitaRealSubspace M Ω)
      (isClosed_tomitaRealSubspace M Ω) x
    have h2 := realOrthProj_re_inner_sub_self (tomitaRealSubspace M.commutant Ω)
      (isClosed_tomitaRealSubspace M.commutant Ω) x
    change (⟪x, tomitaP M Ω x⟫_ℂ).re = ‖tomitaP M Ω x‖ ^ 2 at h1
    change (⟪x, x - tomitaQ M Ω x⟫_ℂ).re = ‖x - tomitaQ M Ω x‖ ^ 2 at h2
    linarith
  have hP0 : tomitaP M Ω x = 0 := by
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖tomitaP M Ω x‖, sq_nonneg ‖x - tomitaQ M Ω x‖,
      norm_nonneg (tomitaP M Ω x)]
  have hQx : tomitaQ M Ω x = x := by
    apply Eq.symm; apply sub_eq_zero.mp; apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖tomitaP M Ω x‖, sq_nonneg ‖x - tomitaQ M Ω x‖,
      norm_nonneg (x - tomitaQ M Ω x)]
  have h1 : ∀ η ∈ tomitaRealSubspace M Ω, (⟪η, x⟫_ℂ).re = 0 :=
    (realOrthProj_eq_zero_iff _ _ x).mp hP0
  have h2 : ∀ η ∈ tomitaRealSubspace M Ω, (⟪Complex.I • η, x⟫_ℂ).re = 0 :=
    (tomitaRealSubspace_commutant_iff M Ω hΩ_cyc x).mp ((realOrthProj_eq_self_iff _ x).mp hQx)
  have hperp : ∀ a ∈ M, ⟪a Ω, x⟫_ℂ = 0 := by
    intro a ha
    obtain ⟨a₁, a₂, ha₁, ha₂, hsa₁, hsa₂, rfl, -⟩ := sa_decomp M ha
    have hzero (b : K →L[ℂ] K) (hb : b ∈ M) (hsb : IsSelfAdjoint b) : ⟪b Ω, x⟫_ℂ = 0 := by
      apply Complex.ext
      · exact h1 (b Ω) (mem_tomitaRealSubspace_of_sa hb hsb)
      · have hi := h2 (b Ω) (mem_tomitaRealSubspace_of_sa hb hsb)
        rw [inner_smul_left, show (starRingEnd ℂ) Complex.I = -Complex.I by simp,
          neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] at hi
        exact hi
    simp only [add_apply, smul_apply, inner_add_left,
      inner_smul_left, hzero a₁ ha₁ hsa₁, hzero a₂ ha₂ hsa₂, mul_zero, add_zero]
  have hx_orth : x ∈ (M.cyclicSubspace Ω)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro v hv
    have hcl : IsClosed {w : K | ⟪w, x⟫_ℂ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hv' : v ∈ (M.cyclicSubspace Ω : Set K) := hv
    rw [M.coe_cyclicSubspace] at hv'
    exact (closure_minimal (by rintro _ ⟨a, ha, rfl⟩; exact hperp a ha) hcl) hv'
  rw [hΩ_cyc, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hx_orth
  exact hx_orth

/-- Passing to the commutant replaces `H` by `2 - H`. -/
lemma two_sub_tomitaH_eq_commutant (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) :
    (2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep =
      tomitaH M.commutant Ω hΩ_sep (by rwa [M.commutant_commutant]) := by
  ext1 x
  rw [sub_apply, smul_apply, one_apply_eq_self, tomitaH_apply, tomitaH_apply, two_smul,
    tomitaQ_commutant]
  change x + x - (x + tomitaP M Ω x - tomitaQ M Ω x) = x + tomitaQ M Ω x - tomitaP M Ω x
  abel

/-- The complementary modular operator `2 - H` is injective. -/
lemma two_sub_tomitaH_injective (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) :
    Function.Injective ((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep) := by
  rw [two_sub_tomitaH_eq_commutant]
  exact tomitaH_injective M.commutant Ω hΩ_sep (by rwa [M.commutant_commutant])

/-- Every real spectral value of `tomitaH` lies in `[0, 2]`. -/
lemma tomitaH_spectrum_subset (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) {t : ℝ}
    (ht : t ∈ spectrum ℝ (tomitaH M Ω hΩ_cyc hΩ_sep)) : 0 ≤ t ∧ t ≤ 2 := by
  let H := tomitaH M Ω hΩ_cyc hΩ_sep
  have _ : IsSelfAdjoint H := tomitaH_isSelfAdjoint M Ω hΩ_cyc hΩ_sep
  refine ⟨spectrum_nonneg_of_nonneg (𝕜 := ℝ) (tomitaH_nonneg M Ω hΩ_cyc hΩ_sep) ht, ?_⟩
  have h2 := spectrum_nonneg_of_nonneg (𝕜 := ℝ) (sub_nonneg.mpr (tomitaH_le_two M Ω hΩ_cyc hΩ_sep))
  have hcfc : cfc (fun s : ℝ ↦ 2 - s) H = (2 : ℝ) • (1 : K →L[ℂ] K) - H := by
    rw [cfc_sub (f := fun _ : ℝ ↦ (2 : ℝ)) (g := fun s : ℝ ↦ s) H, cfc_const (2 : ℝ) H,
      cfc_id' ℝ H, Algebra.algebraMap_eq_smul_one]
  have hmem : 2 - t ∈ spectrum ℝ ((2 : ℝ) • (1 : K →L[ℂ] K) - H) := by
    rw [← hcfc, cfc_map_spectrum (f := fun s : ℝ ↦ 2 - s) (a := H)]; exact ⟨t, ht, rfl⟩
  linarith [h2 hmem]

/-- The bounded antilinear operator `T = P + Q - 1 : K →L[ℝ] K`. -/
def tomitaT (M : VonNeumannAlgebra K) (Ω : K) : K →L[ℝ] K :=
  tomitaP M Ω + tomitaQ M Ω - 1

/-- Pointwise formula `T x = P x + Q x - x` for the antilinear operator `tomitaT`. -/
lemma tomitaT_apply (M : VonNeumannAlgebra K) (Ω : K) (x : K) :
    tomitaT M Ω x = tomitaP M Ω x + tomitaQ M Ω x - x := rfl

/-- Complex conjugate-linearity of `tomitaT`: `T (c • x) = star c • T x`. -/
lemma tomitaT_smul (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) (c : ℂ) (x : K) :
    tomitaT M Ω (c • x) = star c • tomitaT M Ω x := by
  have hI (v : K) : tomitaT M Ω (Complex.I • v) = -Complex.I • tomitaT M Ω v := by
    rw [tomitaT_apply, tomitaT_apply, neg_smul, smul_sub, smul_add,
      tomitaI_P M Ω hΩ_cyc hΩ_sep v, tomitaI_Q M Ω hΩ_cyc hΩ_sep v]; abel
  have hdecomp (v : K) : c • v = c.re • v + c.im • (Complex.I • v) := by
    have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
    conv_lhs => rw [hc, add_smul, mul_smul]
    simp [Complex.coe_smul]
  have hdecomp_star (v : K) : star c • v = c.re • v - c.im • (Complex.I • v) := by
    have hsc : star c = (c.re : ℂ) - (c.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hsc, sub_smul, mul_smul]
    simp [Complex.coe_smul]
  rw [hdecomp x, hdecomp_star (tomitaT M Ω x), map_add, map_smul, map_smul, hI x,
    neg_smul, smul_neg, sub_eq_add_neg]

/-- Symmetry of `tomitaT` with respect to the real inner product `Re ⟪·, ·⟫`. -/
lemma tomitaT_re_inner (M : VonNeumannAlgebra K) (Ω : K) (x y : K) :
    (⟪tomitaT M Ω x, y⟫_ℂ).re = (⟪x, tomitaT M Ω y⟫_ℂ).re := by
  simp only [tomitaT_apply, inner_sub_left, inner_add_left, inner_sub_right, inner_add_right,
    Complex.sub_re, Complex.add_re]
  change (⟪realOrthProj _ _ x, y⟫_ℂ).re + (⟪realOrthProj _ _ x, y⟫_ℂ).re - (⟪x, y⟫_ℂ).re =
    (⟪x, realOrthProj _ _ y⟫_ℂ).re + (⟪x, realOrthProj _ _ y⟫_ℂ).re - (⟪x, y⟫_ℂ).re
  rw [realOrthProj_re_inner (tomitaRealSubspace M Ω),
    realOrthProj_re_inner (tomitaRealSubspace M.commutant Ω)]

/-- Antilinear symmetry of `tomitaT`: `⟪T x, y⟫ = ⟪T y, x⟫`. -/
lemma tomitaT_inner (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) (x y : K) :
    ⟪tomitaT M Ω x, y⟫_ℂ = ⟪tomitaT M Ω y, x⟫_ℂ := by
  apply Complex.ext
  · rw [tomitaT_re_inner, ← inner_conj_symm, Complex.conj_re]
  · have hI := tomitaT_re_inner M Ω x (Complex.I • y)
    rw [tomitaT_smul M Ω hΩ_cyc hΩ_sep, show star Complex.I = -Complex.I by simp,
      neg_smul, inner_smul_right, inner_neg_right, inner_smul_right,
      Complex.I_mul_re, Complex.neg_re, Complex.I_mul_re, ← inner_conj_symm x,
      Complex.conj_im] at hI
    linarith

/-- Square identity `T (T x) = (H * (2 - H)) x`. -/
lemma tomitaT_sq (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) (x : K) :
    tomitaT M Ω (tomitaT M Ω x) =
      (tomitaH M Ω hΩ_cyc hΩ_sep * ((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep)) x := by
  have h1 : tomitaT M Ω (tomitaT M Ω x) =
      tomitaP M Ω (tomitaQ M Ω x) + tomitaQ M Ω (tomitaP M Ω x) -
        tomitaP M Ω x - tomitaQ M Ω x + x := by
    simp only [tomitaT_apply, map_sub, map_add, tomitaP_idem, tomitaQ_idem]; abel
  have h2 : (tomitaH M Ω hΩ_cyc hΩ_sep *
      ((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep)) x =
      tomitaP M Ω (tomitaQ M Ω x) + tomitaQ M Ω (tomitaP M Ω x) -
        tomitaP M Ω x - tomitaQ M Ω x + x := by
    change tomitaH M Ω hΩ_cyc hΩ_sep
      (((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep) x) = _
    rw [sub_apply, smul_apply, one_apply_eq_self, two_smul, tomitaH_apply, tomitaH_apply]
    simp only [map_sub, map_add, tomitaP_idem, tomitaQ_idem]; abel
  rw [h1, h2]

/-- Intertwining identity `T (H x) = (2 - H) (T x)`. -/
lemma tomitaT_H (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) (x : K) :
    tomitaT M Ω (tomitaH M Ω hΩ_cyc hΩ_sep x) =
      ((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep) (tomitaT M Ω x) := by
  rw [sub_apply, smul_apply, one_apply_eq_self,
    two_smul, tomitaH_apply, tomitaH_apply, tomitaT_apply, tomitaT_apply]
  simp only [map_sub, map_add, tomitaP_idem, tomitaQ_idem]; abel

/-- The antilinear operator `tomitaT` fixes `Ω`. -/
lemma tomitaT_omega (M : VonNeumannAlgebra K) (Ω : K) : tomitaT M Ω Ω = Ω := by
  rw [tomitaT_apply, tomitaP_omega, tomitaQ_omega, add_sub_cancel_right]

/-- The positive operator `R = √(H (2 - H)) : K →L[ℂ] K`. -/
def tomitaR (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) : K →L[ℂ] K :=
  cfc Real.sqrt (tomitaH M Ω hΩ_cyc hΩ_sep *
    ((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep))

/-- Functional calculus expression `2 - H = cfc (fun t ↦ 2 - t) H`. -/
lemma two_sub_tomitaH_eq_cfc (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) :
    (2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep =
      cfc (fun t : ℝ ↦ 2 - t) (tomitaH M Ω hΩ_cyc hΩ_sep) := by
  let H := tomitaH M Ω hΩ_cyc hΩ_sep
  have _ : IsSelfAdjoint H := tomitaH_isSelfAdjoint M Ω hΩ_cyc hΩ_sep
  rw [cfc_sub (f := fun _ : ℝ ↦ (2 : ℝ)) (g := fun t : ℝ ↦ t) H, cfc_const (2 : ℝ) H,
    cfc_id' ℝ H, Algebra.algebraMap_eq_smul_one]

/-- Functional calculus expression `H * (2 - H) = cfc (fun t ↦ t * (2 - t)) H`. -/
lemma tomitaH_mul_two_sub_eq_cfc (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) :
    tomitaH M Ω hΩ_cyc hΩ_sep * ((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep) =
      cfc (fun t : ℝ ↦ t * (2 - t)) (tomitaH M Ω hΩ_cyc hΩ_sep) := by
  let H := tomitaH M Ω hΩ_cyc hΩ_sep
  have _ : IsSelfAdjoint H := tomitaH_isSelfAdjoint M Ω hΩ_cyc hΩ_sep
  rw [cfc_mul (f := fun t : ℝ ↦ t) (g := fun t : ℝ ↦ 2 - t) H, cfc_id' ℝ H,
    ← two_sub_tomitaH_eq_cfc M Ω hΩ_cyc hΩ_sep]

/-- Positivity of the product `H * (2 - H)`. -/
lemma tomitaH_mul_two_sub_nonneg (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) :
    0 ≤ tomitaH M Ω hΩ_cyc hΩ_sep * ((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep) := by
  rw [tomitaH_mul_two_sub_eq_cfc]
  exact cfc_nonneg fun t ht ↦
    mul_nonneg (tomitaH_spectrum_subset M Ω hΩ_cyc hΩ_sep ht).1
      (sub_nonneg.mpr (tomitaH_spectrum_subset M Ω hΩ_cyc hΩ_sep ht).2)

/-- The operator `tomitaR = √(H (2 - H))` is positive. -/
lemma tomitaR_nonneg (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) :
    0 ≤ tomitaR M Ω hΩ_cyc hΩ_sep :=
  cfc_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- Square identity `R * R = H * (2 - H)` for `tomitaR`. -/
lemma tomitaR_sq (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) :
    tomitaR M Ω hΩ_cyc hΩ_sep * tomitaR M Ω hΩ_cyc hΩ_sep =
      tomitaH M Ω hΩ_cyc hΩ_sep * ((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep) := by
  have hnn := tomitaH_mul_two_sub_nonneg M Ω hΩ_cyc hΩ_sep
  have _ : IsSelfAdjoint _ := hnn.isSelfAdjoint
  rw [tomitaR, ← cfc_mul (f := Real.sqrt) (g := Real.sqrt)]
  calc cfc (fun x : ℝ ↦ Real.sqrt x * Real.sqrt x) _
    _ = cfc (id : ℝ → ℝ) _ := cfc_congr fun x hx ↦
        Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hnn hx)
    _ = _ := cfc_id ℝ _

/-- Factorization `R = √H * √(2 - H)` in the continuous functional calculus. -/
lemma tomitaR_eq_sqrt_mul (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) :
    tomitaR M Ω hΩ_cyc hΩ_sep =
      cfc Real.sqrt (tomitaH M Ω hΩ_cyc hΩ_sep) *
        cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep) := by
  let H := tomitaH M Ω hΩ_cyc hΩ_sep
  have _ : IsSelfAdjoint H := tomitaH_isSelfAdjoint M Ω hΩ_cyc hΩ_sep
  rw [tomitaR, tomitaH_mul_two_sub_eq_cfc, two_sub_tomitaH_eq_cfc,
    ← cfc_comp (g := Real.sqrt) (f := fun t : ℝ ↦ t * (2 - t)) H,
    ← cfc_comp (g := Real.sqrt) (f := fun t : ℝ ↦ 2 - t) H,
    ← cfc_mul (f := Real.sqrt) (g := Real.sqrt ∘ fun t : ℝ ↦ 2 - t) H]
  exact cfc_congr fun t ht ↦ Real.sqrt_mul (tomitaH_spectrum_subset M Ω hΩ_cyc hΩ_sep ht).1 (2 - t)

/-- The positive operator `tomitaR` is injective. -/
lemma tomitaR_injective (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) :
    Function.Injective (tomitaR M Ω hΩ_cyc hΩ_sep) := by
  intro x y hxy
  have h2 : (tomitaR M Ω hΩ_cyc hΩ_sep * tomitaR M Ω hΩ_cyc hΩ_sep) x =
      (tomitaR M Ω hΩ_cyc hΩ_sep * tomitaR M Ω hΩ_cyc hΩ_sep) y := by
    change tomitaR M Ω hΩ_cyc hΩ_sep (tomitaR M Ω hΩ_cyc hΩ_sep x) =
      tomitaR M Ω hΩ_cyc hΩ_sep (tomitaR M Ω hΩ_cyc hΩ_sep y)
    rw [hxy]
  rw [tomitaR_sq] at h2
  exact two_sub_tomitaH_injective M Ω hΩ_cyc hΩ_sep (tomitaH_injective M Ω hΩ_cyc hΩ_sep h2)

/-- The positive operator `tomitaR` has dense range in `K`. -/
lemma tomitaR_denseRange (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) :
    DenseRange (tomitaR M Ω hΩ_cyc hΩ_sep) := by
  let R := tomitaR M Ω hΩ_cyc hΩ_sep
  have hcl : (LinearMap.range R.toLinearMap).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro v hv
    have h0 : R v = 0 := by
      apply ext_inner_left ℂ; intro u
      have hsym : ⟪R u, v⟫_ℂ = ⟪u, R v⟫_ℂ :=
        (tomitaR_nonneg M Ω hΩ_cyc hΩ_sep).isSelfAdjoint.isSymmetric u v
      rw [inner_zero_right, ← hsym]
      exact (Submodule.mem_orthogonal _ _).mp hv (R u)
        (Submodule.le_topologicalClosure _ ⟨u, rfl⟩)
    exact tomitaR_injective M Ω hΩ_cyc hΩ_sep (by simpa using h0)
  rw [DenseRange, dense_iff_closure_eq]
  ext v; simp only [Set.mem_univ, iff_true]
  have hv : v ∈ (LinearMap.range R.toLinearMap).topologicalClosure := by rw [hcl]; trivial
  exact hv

/-- Norm equality `‖T x‖ = ‖R x‖`, enabling the isometric extension defining `tomitaJ`. -/
lemma tomitaR_norm_eq_tomitaT_norm (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) (x : K) :
    ‖tomitaT M Ω x‖ = ‖tomitaR M Ω hΩ_cyc hΩ_sep x‖ := by
  have hsq : ‖tomitaT M Ω x‖ ^ 2 = ‖tomitaR M Ω hΩ_cyc hΩ_sep x‖ ^ 2 := by
    have h1 : (⟪tomitaT M Ω x, tomitaT M Ω x⟫_ℂ).re =
        (⟪tomitaR M Ω hΩ_cyc hΩ_sep x, tomitaR M Ω hΩ_cyc hΩ_sep x⟫_ℂ).re := by
      rw [tomitaT_re_inner, tomitaT_sq M Ω hΩ_cyc hΩ_sep, ← tomitaR_sq M Ω hΩ_cyc hΩ_sep]
      congr 1
      change ⟪x, tomitaR M Ω hΩ_cyc hΩ_sep (tomitaR M Ω hΩ_cyc hΩ_sep x)⟫_ℂ = _
      exact ((tomitaR_nonneg M Ω hΩ_cyc hΩ_sep).isSelfAdjoint.isSymmetric _ _).symm
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    simpa [sq, Complex.mul_re] using h1
  nlinarith [norm_nonneg (tomitaT M Ω x), norm_nonneg (tomitaR M Ω hΩ_cyc hΩ_sep x)]

/-- Semilinear isometry version of the modular conjugation `J : K →ₗᵢ⋆[ℂ] K`. -/
def tomitaJSemilinear (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) : K →ₗᵢ⋆[ℂ] K :=
  let f : K →ₗ⋆[ℂ] K :=
    { toFun := tomitaT M Ω
      map_add' := fun x y ↦ map_add (tomitaT M Ω) x y
      map_smul' := fun c x ↦ tomitaT_smul M Ω hΩ_cyc hΩ_sep c x }
  f.extendOfIsometry (e := (tomitaR M Ω hΩ_cyc hΩ_sep).toLinearMap)
    (tomitaR_denseRange M Ω hΩ_cyc hΩ_sep) (tomitaR_norm_eq_tomitaT_norm M Ω hΩ_cyc hΩ_sep)

/-- The modular conjugation `J : K →L[ℝ] K`, satisfying `J (R x) = T x`. -/
def tomitaJ (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) : K →L[ℝ] K :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ tomitaJSemilinear M Ω hΩ_cyc hΩ_sep x
      map_add' := fun x y ↦ map_add (tomitaJSemilinear M Ω hΩ_cyc hΩ_sep) x y
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply]
        change tomitaJSemilinear M Ω hΩ_cyc hΩ_sep ((r : ℂ) • x) = (r : ℂ) • _
        rw [map_smulₛₗ]; simp }
    1 fun x ↦ by
      rw [one_mul]; exact ((tomitaJSemilinear M Ω hΩ_cyc hΩ_sep).norm_map x).le

/-- Defining relation `J (R x) = T x` of the modular conjugation `tomitaJ`. -/
lemma tomitaJ_R (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) (x : K) :
    tomitaJ M Ω hΩ_cyc hΩ_sep (tomitaR M Ω hΩ_cyc hΩ_sep x) = tomitaT M Ω x := by
  change (tomitaJSemilinear M Ω hΩ_cyc hΩ_sep) (tomitaR M Ω hΩ_cyc hΩ_sep x) = tomitaT M Ω x
  exact LinearMap.extendOfIsometry_eq _ (tomitaR_denseRange M Ω hΩ_cyc hΩ_sep)
    (tomitaR_norm_eq_tomitaT_norm M Ω hΩ_cyc hΩ_sep) x

/-- Complex conjugate-linearity of the modular conjugation: `J (c • x) = star c • J x`. -/
lemma tomitaJ_smul (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) (c : ℂ) (x : K) :
    tomitaJ M Ω hΩ_cyc hΩ_sep (c • x) = star c • tomitaJ M Ω hΩ_cyc hΩ_sep x :=
  (tomitaJSemilinear M Ω hΩ_cyc hΩ_sep).map_smulₛₗ c x

/-- The modular conjugation `tomitaJ` is an isometry: `‖J x‖ = ‖x‖`. -/
lemma tomitaJ_norm (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) (x : K) :
    ‖tomitaJ M Ω hΩ_cyc hΩ_sep x‖ = ‖x‖ :=
  (tomitaJSemilinear M Ω hΩ_cyc hΩ_sep).norm_map x

/-- Antiunitarity of the modular conjugation: `⟪J x, J y⟫ = ⟪y, x⟫`. -/
lemma tomitaJ_inner (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) (x y : K) :
    ⟪tomitaJ M Ω hΩ_cyc hΩ_sep x, tomitaJ M Ω hΩ_cyc hΩ_sep y⟫_ℂ = ⟪y, x⟫_ℂ := by
  let J := tomitaJ M Ω hΩ_cyc hΩ_sep
  have hre (u v : K) : (⟪J u, J v⟫_ℂ).re = (⟪v, u⟫_ℂ).re := by
    have hnorm := tomitaJ_norm M Ω hΩ_cyc hΩ_sep (u + v)
    have hu := tomitaJ_norm M Ω hΩ_cyc hΩ_sep u
    have hv := tomitaJ_norm M Ω hΩ_cyc hΩ_sep v
    have hsq : ‖J u + J v‖ ^ 2 = ‖u + v‖ ^ 2 := by rw [← map_add, hnorm]
    rw [@norm_add_sq ℂ K _ _ _, @norm_add_sq ℂ K _ _ _, hu, hv] at hsq
    have hru : RCLike.re ⟪u, v⟫_ℂ = (⟪v, u⟫_ℂ).re := by
      rw [← inner_conj_symm u v]; exact Complex.conj_re _
    have hrj : RCLike.re ⟪J u, J v⟫_ℂ = (⟪J u, J v⟫_ℂ).re := rfl
    linarith
  apply Complex.ext
  · exact hre x y
  · have hI := hre x (Complex.I • y)
    rw [tomitaJ_smul, show star Complex.I = -Complex.I by simp, neg_smul,
      inner_neg_right, inner_smul_right, inner_smul_left,
      show (starRingEnd ℂ) Complex.I = -Complex.I by simp, neg_mul,
      Complex.neg_re, Complex.neg_re, Complex.I_mul_re, Complex.I_mul_re] at hI
    linarith

/-- Commutation identity `T (R x) = R (T x)`. -/
lemma tomitaT_R_comm (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) (x : K) :
    tomitaT M Ω (tomitaR M Ω hΩ_cyc hΩ_sep x) = tomitaR M Ω hΩ_cyc hΩ_sep (tomitaT M Ω x) := by
  let H := tomitaH M Ω hΩ_cyc hΩ_sep
  let A := H * ((2 : ℝ) • (1 : K →L[ℂ] K) - H)
  let T := tomitaT M Ω
  have hA_sa : IsSelfAdjoint A := (tomitaH_mul_two_sub_nonneg M Ω hΩ_cyc hΩ_sep).isSelfAdjoint
  have hTA (v : K) : T (A v) = A (T v) := by
    have h2 : T (((2 : ℝ) • (1 : K →L[ℂ] K) - H) v) = H (T v) := by
      rw [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul, tomitaT_H,
        sub_apply, smul_apply, one_apply_eq_self]; abel
    change T (H (((2 : ℝ) • (1 : K →L[ℂ] K) - H) v)) = H (((2 : ℝ) • (1 : K →L[ℂ] K) - H) (T v))
    rw [tomitaT_H, h2]
    change (((2 : ℝ) • (1 : K →L[ℂ] K) - H) * H) (T v) =
      (H * ((2 : ℝ) • (1 : K →L[ℂ] K) - H)) (T v)
    congr 1; noncomm_ring
  have hT_pow (n : ℕ) (w : K) : T ((A ^ n) w) = (A ^ n) (T w) := by
    induction n generalizing w with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]; change T ((A ^ n) (A w)) = (A ^ n) (A (T w)); rw [ih, hTA]
  have hT_poly (p : Polynomial ℝ) (w : K) : T (Polynomial.aeval A p w) =
      Polynomial.aeval A p (T w) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, add_apply, hp, hq]
    | monomial n r =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, smul_apply, map_smul, hT_pow]
  have hspec_A : ∀ s ∈ spectrum ℝ A, s ∈ Set.Icc (0 : ℝ) 1 := by
    intro s hs
    have _ : IsSelfAdjoint H := tomitaH_isSelfAdjoint M Ω hΩ_cyc hΩ_sep
    have hA_eq : A = cfc (fun t : ℝ ↦ t * (2 - t)) H :=
      tomitaH_mul_two_sub_eq_cfc M Ω hΩ_cyc hΩ_sep
    rw [hA_eq, cfc_map_spectrum (f := fun t : ℝ ↦ t * (2 - t)) (a := H)] at hs
    rcases hs with ⟨t, ht, rfl⟩
    have ⟨h0, h2⟩ := tomitaH_spectrum_subset M Ω hΩ_cyc hΩ_sep ht
    exact ⟨mul_nonneg h0 (sub_nonneg.mpr h2), by nlinarith [sq_nonneg (t - 1)]⟩
  have haeval_eq_cfc (p : Polynomial ℝ) : Polynomial.aeval A p = cfc (fun s : ℝ ↦ p.eval s) A := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, Polynomial.eval_add, hp, hq]
      rw [← cfc_add (f := fun s : ℝ ↦ p.eval s) (g := fun s : ℝ ↦ q.eval s) A]
    | monomial n r =>
      simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      rw [cfc_mul (f := fun _ : ℝ ↦ r) (g := fun s : ℝ ↦ s ^ n) A, cfc_const r A,
        cfc_pow_id (R := ℝ) A n, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  apply sub_eq_zero.mp; apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add; intro ε hε
  rw [zero_add]
  let δ : ℝ := ε / (2 * (‖T‖ + 1) * (‖x‖ + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 Real.sqrt
    Real.continuous_sqrt.continuousOn δ hδ
  have hnorm_diff : ‖tomitaR M Ω hΩ_cyc hΩ_sep - Polynomial.aeval A p‖ ≤ δ := by
    rw [tomitaR, haeval_eq_cfc p, ← cfc_sub (f := Real.sqrt) (g := fun s : ℝ ↦ p.eval s) A]
    refine norm_cfc_le hδ.le fun s hs ↦ ?_
    rw [Real.norm_eq_abs, abs_sub_comm]; exact (hp s (hspec_A s hs)).le
  have hsplit : T (tomitaR M Ω hΩ_cyc hΩ_sep x) - tomitaR M Ω hΩ_cyc hΩ_sep (T x) =
      T ((tomitaR M Ω hΩ_cyc hΩ_sep - Polynomial.aeval A p) x) -
        (tomitaR M Ω hΩ_cyc hΩ_sep - Polynomial.aeval A p) (T x) := by
    rw [sub_apply, sub_apply, map_sub, hT_poly p x]; abel
  rw [hsplit]
  calc ‖T ((tomitaR M Ω hΩ_cyc hΩ_sep - Polynomial.aeval A p) x) -
          (tomitaR M Ω hΩ_cyc hΩ_sep - Polynomial.aeval A p) (T x)‖
    _ ≤ ‖T ((tomitaR M Ω hΩ_cyc hΩ_sep - Polynomial.aeval A p) x)‖ +
        ‖(tomitaR M Ω hΩ_cyc hΩ_sep - Polynomial.aeval A p) (T x)‖ := norm_sub_le _ _
    _ ≤ ‖T‖ * (δ * ‖x‖) + δ * (‖T‖ * ‖x‖) := add_le_add
        ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.le_opNorm _ x).trans
            (mul_le_mul_of_nonneg_right hnorm_diff (norm_nonneg x))) (norm_nonneg T)))
        ((ContinuousLinearMap.le_opNorm _ (T x)).trans
          (mul_le_mul hnorm_diff (T.le_opNorm x) (norm_nonneg _) hδ.le))
    _ = 2 * ‖T‖ * ‖x‖ * δ := by ring
    _ ≤ 2 * (‖T‖ + 1) * (‖x‖ + 1) * δ := by
        have h1 : ‖T‖ * ‖x‖ ≤ (‖T‖ + 1) * (‖x‖ + 1) := by nlinarith [norm_nonneg T, norm_nonneg x]
        nlinarith [hδ]
    _ = ε := by dsimp only [δ]; field_simp

/-- The modular conjugation `J` commutes with `R`: `J (R x) = R (J x)`. -/
lemma tomitaJ_R_comm (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) (x : K) :
    tomitaJ M Ω hΩ_cyc hΩ_sep (tomitaR M Ω hΩ_cyc hΩ_sep x) =
      tomitaR M Ω hΩ_cyc hΩ_sep (tomitaJ M Ω hΩ_cyc hΩ_sep x) := by
  let J := tomitaJ M Ω hΩ_cyc hΩ_sep
  let R := tomitaR M Ω hΩ_cyc hΩ_sep
  have hcl : IsClosed {v : K | J (R v) = R (J v)} :=
    isClosed_eq (J.continuous.comp R.continuous) (R.continuous.comp J.continuous)
  have hmem : x ∈ closure (Set.range R) := by
    rw [(tomitaR_denseRange M Ω hΩ_cyc hΩ_sep).closure_eq]; trivial
  refine closure_minimal ?_ hcl hmem
  rintro _ ⟨y, rfl⟩
  change tomitaJ M Ω hΩ_cyc hΩ_sep (tomitaR M Ω hΩ_cyc hΩ_sep (tomitaR M Ω hΩ_cyc hΩ_sep y)) =
    tomitaR M Ω hΩ_cyc hΩ_sep (tomitaJ M Ω hΩ_cyc hΩ_sep (tomitaR M Ω hΩ_cyc hΩ_sep y))
  rw [tomitaJ_R, tomitaJ_R, tomitaT_R_comm]

/-- The modular conjugation `tomitaJ` is an involution: `J (J x) = x`. -/
lemma tomitaJ_involutive (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) (x : K) :
    tomitaJ M Ω hΩ_cyc hΩ_sep (tomitaJ M Ω hΩ_cyc hΩ_sep x) = x := by
  let J := tomitaJ M Ω hΩ_cyc hΩ_sep
  let R := tomitaR M Ω hΩ_cyc hΩ_sep
  have hcl : IsClosed {v : K | J (J v) = v} :=
    isClosed_eq (J.continuous.comp J.continuous) continuous_id
  have hmem : x ∈ closure (Set.range R) := by
    rw [(tomitaR_denseRange M Ω hΩ_cyc hΩ_sep).closure_eq]; trivial
  refine closure_minimal ?_ hcl hmem
  rintro _ ⟨y, rfl⟩
  apply tomitaR_injective M Ω hΩ_cyc hΩ_sep
  change tomitaR M Ω hΩ_cyc hΩ_sep (tomitaJ M Ω hΩ_cyc hΩ_sep
    (tomitaJ M Ω hΩ_cyc hΩ_sep (tomitaR M Ω hΩ_cyc hΩ_sep y))) =
    tomitaR M Ω hΩ_cyc hΩ_sep (tomitaR M Ω hΩ_cyc hΩ_sep y)
  rw [← tomitaJ_R_comm, tomitaJ_R, tomitaJ_R, tomitaT_sq, ← tomitaR_sq]; rfl

/-- The positive operators `tomitaR` and `tomitaH` commute: `R * H = H * R`. -/
lemma tomitaR_commute_H (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) :
    tomitaR M Ω hΩ_cyc hΩ_sep * tomitaH M Ω hΩ_cyc hΩ_sep =
      tomitaH M Ω hΩ_cyc hΩ_sep * tomitaR M Ω hΩ_cyc hΩ_sep := by
  let H := tomitaH M Ω hΩ_cyc hΩ_sep
  have _ : IsSelfAdjoint H := tomitaH_isSelfAdjoint M Ω hΩ_cyc hΩ_sep
  have hR_cfc : tomitaR M Ω hΩ_cyc hΩ_sep =
      cfc (fun t : ℝ ↦ Real.sqrt (t * (2 - t))) H := by
    rw [tomitaR, tomitaH_mul_two_sub_eq_cfc,
      ← cfc_comp (g := Real.sqrt) (f := fun t : ℝ ↦ t * (2 - t)) H]; rfl
  rw [hR_cfc]
  calc cfc (fun t : ℝ ↦ Real.sqrt (t * (2 - t))) H * H
    _ = cfc (fun t : ℝ ↦ Real.sqrt (t * (2 - t))) H * cfc (id : ℝ → ℝ) H := by rw [cfc_id ℝ H]
    _ = cfc (fun t : ℝ ↦ Real.sqrt (t * (2 - t)) * id t) H :=
        (cfc_mul (f := fun t : ℝ ↦ Real.sqrt (t * (2 - t))) (g := id) H).symm
    _ = cfc (fun t : ℝ ↦ id t * Real.sqrt (t * (2 - t))) H := cfc_congr fun t _ ↦ mul_comm _ _
    _ = cfc (id : ℝ → ℝ) H * cfc (fun t : ℝ ↦ Real.sqrt (t * (2 - t))) H :=
        cfc_mul (f := id) (g := fun t : ℝ ↦ Real.sqrt (t * (2 - t))) H
    _ = H * cfc (fun t : ℝ ↦ Real.sqrt (t * (2 - t))) H := by rw [cfc_id ℝ H]

/-- Conjugation identity `J (H x) = (2 - H) (J x)`. -/
lemma tomitaJ_H (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) (x : K) :
    tomitaJ M Ω hΩ_cyc hΩ_sep (tomitaH M Ω hΩ_cyc hΩ_sep x) =
      ((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep)
        (tomitaJ M Ω hΩ_cyc hΩ_sep x) := by
  let J := tomitaJ M Ω hΩ_cyc hΩ_sep
  let R := tomitaR M Ω hΩ_cyc hΩ_sep
  let H := tomitaH M Ω hΩ_cyc hΩ_sep
  have hcl : IsClosed {v : K | J (H v) = ((2 : ℝ) • (1 : K →L[ℂ] K) - H) (J v)} :=
    isClosed_eq (J.continuous.comp H.continuous)
      (((2 : ℝ) • (1 : K →L[ℂ] K) - H).continuous.comp J.continuous)
  have hmem : x ∈ closure (Set.range R) := by
    rw [(tomitaR_denseRange M Ω hΩ_cyc hΩ_sep).closure_eq]; trivial
  refine closure_minimal ?_ hcl hmem
  rintro _ ⟨y, rfl⟩
  have hcomm := (tomitaR_commute_H M Ω hΩ_cyc hΩ_sep).symm
  have hHR : H (R y) = R (H y) := congr($hcomm y)
  change tomitaJ M Ω hΩ_cyc hΩ_sep (H (R y)) =
    ((2 : ℝ) • (1 : K →L[ℂ] K) - H) (tomitaJ M Ω hΩ_cyc hΩ_sep (R y))
  rw [hHR, tomitaJ_R, tomitaJ_R, tomitaT_H]

/-- The positive operator `tomitaR` fixes the cyclic separating vector `Ω`. -/
lemma tomitaR_omega (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) :
    tomitaR M Ω hΩ_cyc hΩ_sep Ω = Ω := by
  let R := tomitaR M Ω hΩ_cyc hΩ_sep
  have hR2 : R (R Ω) = Ω := by
    change (R * R) Ω = Ω
    rw [tomitaR_sq]
    change tomitaH M Ω hΩ_cyc hΩ_sep
      (((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep) Ω) = Ω
    rw [sub_apply, smul_apply, one_apply_eq_self, tomitaH_omega, two_smul,
      add_sub_cancel_right, tomitaH_omega]
  have hv0 : (R + 1) (R Ω - Ω) = 0 := by
    rw [add_apply, one_apply_eq_self, map_sub, hR2]; abel
  have hre : (⟪R Ω - Ω, (R + 1) (R Ω - Ω)⟫_ℂ).re = 0 := by rw [hv0, inner_zero_right]; rfl
  rw [add_apply, one_apply_eq_self, inner_add_right,
    Complex.add_re, inner_self_eq_norm_sq_to_K] at hre
  have hnn : 0 ≤ (⟪R Ω - Ω, R (R Ω - Ω)⟫_ℂ).re :=
    re_inner_nonneg_of_nonneg_clm (tomitaR_nonneg M Ω hΩ_cyc hΩ_sep) _
  have hnorm0 : ‖R Ω - Ω‖ = 0 := by
    have hsq : (⟪R Ω - Ω, R (R Ω - Ω)⟫_ℂ).re + ‖R Ω - Ω‖ ^ 2 = 0 := by
      simpa [sq, Complex.mul_re] using hre
    nlinarith [norm_nonneg (R Ω - Ω)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- The modular conjugation `tomitaJ` fixes the cyclic separating vector `Ω`. -/
lemma tomitaJ_omega (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) :
    tomitaJ M Ω hΩ_cyc hΩ_sep Ω = Ω := by
  calc tomitaJ M Ω hΩ_cyc hΩ_sep Ω
    _ = tomitaJ M Ω hΩ_cyc hΩ_sep (tomitaR M Ω hΩ_cyc hΩ_sep Ω) :=
        congrArg (tomitaJ M Ω hΩ_cyc hΩ_sep) (tomitaR_omega M Ω hΩ_cyc hΩ_sep).symm
    _ = tomitaT M Ω Ω := tomitaJ_R M Ω hΩ_cyc hΩ_sep Ω
    _ = Ω := tomitaT_omega M Ω

/-- Conjugation by the modular conjugation `J`: `T ↦ J ∘ T ∘ J`, as an `ℝ`-`*`-algebra
homomorphism `(K →L[ℂ] K) →⋆ₐ[ℝ] (K →L[ℂ] K)`. -/
def tomitaConjByJ (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) : (K →L[ℂ] K) →⋆ₐ[ℝ] (K →L[ℂ] K) :=
  let J := tomitaJ M Ω hΩ_cyc hΩ_sep
  let mapCLM (A : K →L[ℂ] K) : K →L[ℂ] K :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ J (A (J x))
        map_add' := fun _ _ ↦ by simp only [map_add]
        map_smul' := fun c x ↦ by
          simp only [RingHom.id_apply, J, tomitaJ_smul, map_smul, star_star] }
      ‖A‖ fun x ↦ by
        change ‖J (A (J x))‖ ≤ ‖A‖ * ‖x‖
        rw [tomitaJ_norm]
        exact (A.le_opNorm _).trans (by rw [tomitaJ_norm])
  { toFun := mapCLM
    map_one' := by ext1 x; exact tomitaJ_involutive M Ω hΩ_cyc hΩ_sep x
    map_mul' := fun A B ↦ by
      ext1 x; change J (A (B (J x))) = J (A (J (J (B (J x)))))
      rw [tomitaJ_involutive]
    map_zero' := by ext1 x; simp [mapCLM]
    map_add' := fun A B ↦ by ext1 x; simp [mapCLM]
    commutes' := fun r ↦ by
      ext1 x; rw [Algebra.algebraMap_eq_smul_one]
      change J (r • J x) = r • x
      rw [map_smul, tomitaJ_involutive]
    map_star' := fun A ↦ by
      ext1 x; apply ext_inner_left ℂ; intro y
      conv_rhs => rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      change ⟪y, J ((star A) (J x))⟫_ℂ = ⟪J (A (J y)), x⟫_ℂ
      calc ⟪y, J ((star A) (J x))⟫_ℂ
        _ = ⟪J (J y), J ((star A) (J x))⟫_ℂ := by rw [tomitaJ_involutive]
        _ = ⟪(star A) (J x), J y⟫_ℂ := tomitaJ_inner M Ω hΩ_cyc hΩ_sep _ _
        _ = ⟪J x, A (J y)⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
        _ = ⟪J (A (J y)), J (J x)⟫_ℂ := (tomitaJ_inner M Ω hΩ_cyc hΩ_sep _ _).symm
        _ = ⟪J (A (J y)), x⟫_ℂ := by rw [tomitaJ_involutive] }

/-- Pointwise action `(tomitaConjByJ ... A) x = J (A (J x))`. -/
lemma tomitaConjByJ_apply (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) (A : K →L[ℂ] K) (x : K) :
    tomitaConjByJ M Ω hΩ_cyc hΩ_sep A x =
      tomitaJ M Ω hΩ_cyc hΩ_sep (A (tomitaJ M Ω hΩ_cyc hΩ_sep x)) := rfl

/-- Conjugation by `tomitaJ` is an involution: `J (J A J) J = A`. -/
@[simp] lemma tomitaConjByJ_involutive (M : VonNeumannAlgebra K) (Ω : K)
    (hΩ_cyc : M.IsCyclicVector Ω) (hΩ_sep : M.commutant.IsCyclicVector Ω) (A : K →L[ℂ] K) :
    tomitaConjByJ M Ω hΩ_cyc hΩ_sep (tomitaConjByJ M Ω hΩ_cyc hΩ_sep A) = A := by
  ext1 x; simp only [tomitaConjByJ_apply, tomitaJ_involutive]

/-- Complex conjugate-linearity of `tomitaConjByJ` on scalar multiples `c • A`. -/
lemma tomitaConjByJ_smul_complex (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) (c : ℂ) (A : K →L[ℂ] K) :
    tomitaConjByJ M Ω hΩ_cyc hΩ_sep (c • A) = star c • tomitaConjByJ M Ω hΩ_cyc hΩ_sep A := by
  ext1 x; simp only [tomitaConjByJ_apply, smul_apply, tomitaJ_smul]

/-- Conjugation of `tomitaH` by `tomitaJ` gives `2 - H`. -/
lemma tomitaConjByJ_H (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) :
    tomitaConjByJ M Ω hΩ_cyc hΩ_sep (tomitaH M Ω hΩ_cyc hΩ_sep) =
      (2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep := by
  ext1 x; rw [tomitaConjByJ_apply, tomitaJ_H, tomitaJ_involutive]

/-- Conjugation by `tomitaJ` is continuous in the operator norm topology. -/
lemma tomitaConjByJ_continuous (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) :
    Continuous (tomitaConjByJ M Ω hΩ_cyc hΩ_sep) := by
  refine AddMonoidHomClass.continuous_of_bound (tomitaConjByJ M Ω hΩ_cyc hΩ_sep) 1 fun A ↦ ?_
  rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  rw [tomitaConjByJ_apply, tomitaJ_norm]
  exact (A.le_opNorm _).trans (by rw [tomitaJ_norm])

/-- Intertwining of `tomitaJ` with continuous functional calculus of `H`:
`J (f(H) x) = f(2 - H) (J x)`. -/
lemma tomitaJ_cfc_H (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc 0 2)) (x : K) :
    tomitaJ M Ω hΩ_cyc hΩ_sep (cfc f (tomitaH M Ω hΩ_cyc hΩ_sep) x) =
      cfc f ((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep)
        (tomitaJ M Ω hΩ_cyc hΩ_sep x) := by
  have _ : IsSelfAdjoint (tomitaH M Ω hΩ_cyc hΩ_sep) := tomitaH_isSelfAdjoint M Ω hΩ_cyc hΩ_sep
  have hf_spec : ContinuousOn f (spectrum ℝ (tomitaH M Ω hΩ_cyc hΩ_sep)) :=
    hf.mono fun t ht ↦ tomitaH_spectrum_subset M Ω hΩ_cyc hΩ_sep ht
  have hmap := StarAlgHom.map_cfc (tomitaConjByJ M Ω hΩ_cyc hΩ_sep) f
    (tomitaH M Ω hΩ_cyc hΩ_sep) (hf := hf_spec) (hφ := tomitaConjByJ_continuous M Ω hΩ_cyc hΩ_sep)
  rw [tomitaConjByJ_H] at hmap
  have hx := congr($hmap (tomitaJ M Ω hΩ_cyc hΩ_sep x))
  simpa only [tomitaConjByJ_apply, tomitaJ_involutive] using hx

/-- Intertwining of `tomitaJ` with continuous functional calculus of `2 - H`:
`J (f(2 - H) x) = f(H) (J x)`. -/
lemma tomitaJ_cfc_two_sub_H (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc 0 2)) (x : K) :
    tomitaJ M Ω hΩ_cyc hΩ_sep
      (cfc f ((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep) x) =
      cfc f (tomitaH M Ω hΩ_cyc hΩ_sep) (tomitaJ M Ω hΩ_cyc hΩ_sep x) := by
  have h := congrArg (tomitaJ M Ω hΩ_cyc hΩ_sep)
    (tomitaJ_cfc_H M Ω hΩ_cyc hΩ_sep f hf (tomitaJ M Ω hΩ_cyc hΩ_sep x))
  simpa only [tomitaJ_involutive] using h.symm

/-- Decomposition `2 • P x = H x + J (R x)` of the projection `tomitaP`. -/
lemma two_smul_tomitaP (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) (x : K) :
    (2 : ℝ) • tomitaP M Ω x =
      tomitaH M Ω hΩ_cyc hΩ_sep x + tomitaJ M Ω hΩ_cyc hΩ_sep (tomitaR M Ω hΩ_cyc hΩ_sep x) := by
  rw [tomitaJ_R, tomitaH_apply, tomitaT_apply, two_smul]; abel

/-- Decomposition `2 • Q x = (2 - H) x + J (R x)` of the projection `tomitaQ`. -/
lemma two_smul_tomitaQ (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) (x : K) :
    (2 : ℝ) • tomitaQ M Ω x =
      ((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep) x +
        tomitaJ M Ω hΩ_cyc hΩ_sep (tomitaR M Ω hΩ_cyc hΩ_sep x) := by
  rw [tomitaJ_R, sub_apply, smul_apply,
    one_apply_eq_self, tomitaH_apply, tomitaT_apply, two_smul, two_smul]; abel

/-- Square identity `√H * √H = H` in the continuous functional calculus. -/
lemma cfc_sqrt_tomitaH_sq (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) :
    cfc Real.sqrt (tomitaH M Ω hΩ_cyc hΩ_sep) * cfc Real.sqrt (tomitaH M Ω hΩ_cyc hΩ_sep) =
      tomitaH M Ω hΩ_cyc hΩ_sep := by
  have _ : IsSelfAdjoint (tomitaH M Ω hΩ_cyc hΩ_sep) := tomitaH_isSelfAdjoint M Ω hΩ_cyc hΩ_sep
  rw [← cfc_mul (f := Real.sqrt) (g := Real.sqrt) (tomitaH M Ω hΩ_cyc hΩ_sep)]
  calc cfc (fun t : ℝ ↦ Real.sqrt t * Real.sqrt t) (tomitaH M Ω hΩ_cyc hΩ_sep)
    _ = cfc (id : ℝ → ℝ) (tomitaH M Ω hΩ_cyc hΩ_sep) := cfc_congr fun t ht ↦
        Real.mul_self_sqrt (tomitaH_spectrum_subset M Ω hΩ_cyc hΩ_sep ht).1
    _ = tomitaH M Ω hΩ_cyc hΩ_sep := cfc_id ℝ _

/-- Square identity `√(2 - H) * √(2 - H) = 2 - H` in the continuous functional calculus. -/
lemma cfc_sqrt_two_sub_tomitaH_sq (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) :
    cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep) *
        cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep) =
      (2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep := by
  rw [two_sub_tomitaH_eq_commutant]
  exact cfc_sqrt_tomitaH_sq M.commutant Ω hΩ_sep (by rwa [M.commutant_commutant])

/-- The positive square root `√(2 - H)` is injective. -/
lemma cfc_sqrt_two_sub_tomitaH_injective (M : VonNeumannAlgebra K) (Ω : K)
    (hΩ_cyc : M.IsCyclicVector Ω) (hΩ_sep : M.commutant.IsCyclicVector Ω) :
    Function.Injective
      (cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep) : K →L[ℂ] K) := by
  let B : K →L[ℂ] K := cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep)
  intro x y hxy
  apply two_sub_tomitaH_injective M Ω hΩ_cyc hΩ_sep
  have hsq : B * B = (2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep :=
    cfc_sqrt_two_sub_tomitaH_sq M Ω hΩ_cyc hΩ_sep
  calc ((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep) x
    _ = (B * B) x := by rw [hsq]
    _ = B (B x) := rfl
    _ = B (B y) := by rw [hxy]
    _ = (B * B) y := rfl
    _ = ((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep) y := by rw [hsq]

/-- Bounded Tomita identity on `M`: `√(2 - H) (x Ω) = √H J (x* Ω)`. -/
theorem tomita_sqrt_mem (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) {x : K →L[ℂ] K} (hx : x ∈ M) :
    cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep) (x Ω) =
      cfc Real.sqrt (tomitaH M Ω hΩ_cyc hΩ_sep) (tomitaJ M Ω hΩ_cyc hΩ_sep ((star x) Ω)) := by
  let H := tomitaH M Ω hΩ_cyc hΩ_sep
  let J := tomitaJ M Ω hΩ_cyc hΩ_sep
  let A := cfc Real.sqrt H
  let B := cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - H)
  have hsa_case (a : K →L[ℂ] K) (ha : a ∈ M) (hsa : IsSelfAdjoint a) :
      B (a Ω) = A (J (a Ω)) := by
    apply cfc_sqrt_two_sub_tomitaH_injective M Ω hΩ_cyc hΩ_sep
    have hP : tomitaP M Ω (a Ω) = a Ω :=
      realOrthProj_eq_self _ (mem_tomitaRealSubspace_of_sa ha hsa)
    have h2 : ((2 : ℝ) • (1 : K →L[ℂ] K) - H) (a Ω) = J (tomitaR M Ω hΩ_cyc hΩ_sep (a Ω)) := by
      have hp2 := two_smul_tomitaP M Ω hΩ_cyc hΩ_sep (a Ω)
      rw [hP] at hp2
      rw [sub_apply, smul_apply, one_apply_eq_self]
      exact (eq_sub_of_add_eq' hp2.symm).symm
    have hLHS : B (B (a Ω)) = ((2 : ℝ) • (1 : K →L[ℂ] K) - H) (a Ω) :=
      congr($(cfc_sqrt_two_sub_tomitaH_sq M Ω hΩ_cyc hΩ_sep) (a Ω))
    rw [hLHS, h2, tomitaR_eq_sqrt_mul]
    change J (A (B (a Ω))) = B (A (J (a Ω)))
    rw [tomitaJ_cfc_H _ _ _ _ _ Real.continuous_sqrt.continuousOn,
      tomitaJ_cfc_two_sub_H _ _ _ _ _ Real.continuous_sqrt.continuousOn]
  obtain ⟨a₁, a₂, ha₁, ha₂, hsa₁, hsa₂, rfl, hstar⟩ := sa_decomp M hx
  rw [hstar]; simp only [add_apply, sub_apply, smul_apply, map_add, map_sub, map_smul, tomitaJ_smul,
    show star Complex.I = -Complex.I by simp, neg_smul, sub_neg_eq_add]
  rw [hsa_case a₁ ha₁ hsa₁, hsa_case a₂ ha₂ hsa₂]

/-- Bounded Tomita identity on `M'`: `√H (y' Ω) = √(2 - H) J ((y')* Ω)`. -/
theorem tomita_sqrt_mem_commutant (M : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : M.IsCyclicVector Ω)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) {y' : K →L[ℂ] K} (hy' : y' ∈ M.commutant) :
    cfc Real.sqrt (tomitaH M Ω hΩ_cyc hΩ_sep) (y' Ω) =
      cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep)
        (tomitaJ M Ω hΩ_cyc hΩ_sep ((star y') Ω)) := by
  let H := tomitaH M Ω hΩ_cyc hΩ_sep
  let J := tomitaJ M Ω hΩ_cyc hΩ_sep
  let A := cfc Real.sqrt H
  let B := cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - H)
  have hA_inj : Function.Injective A := fun u v huv ↦ tomitaH_injective M Ω hΩ_cyc hΩ_sep <| by
    have hsq : A * A = H := cfc_sqrt_tomitaH_sq M Ω hΩ_cyc hΩ_sep
    change H u = H v; rw [← hsq]; change A (A u) = A (A v); rw [huv]
  have hsa_case (a' : K →L[ℂ] K) (ha' : a' ∈ M.commutant) (hsa' : IsSelfAdjoint a') :
      A (a' Ω) = B (J (a' Ω)) := by
    apply hA_inj
    have hQ : tomitaQ M Ω (a' Ω) = a' Ω :=
      realOrthProj_eq_self _ (mem_tomitaRealSubspace_of_sa ha' hsa')
    have h2 : H (a' Ω) = J (tomitaR M Ω hΩ_cyc hΩ_sep (a' Ω)) := by
      have hq2 := two_smul_tomitaQ M Ω hΩ_cyc hΩ_sep (a' Ω)
      rw [hQ, sub_apply, smul_apply, one_apply_eq_self] at hq2
      simpa using (eq_sub_of_add_eq' hq2.symm).symm
    have hLHS : A (A (a' Ω)) = H (a' Ω) := congr($(cfc_sqrt_tomitaH_sq M Ω hΩ_cyc hΩ_sep) (a' Ω))
    rw [hLHS, h2, tomitaR_eq_sqrt_mul]
    have hAB_comm : A * B = B * A := by
      have _ : IsSelfAdjoint H := tomitaH_isSelfAdjoint M Ω hΩ_cyc hΩ_sep
      have hB : B = cfc (fun t : ℝ ↦ Real.sqrt (2 - t)) H := by
        rw [show B = cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - H) from rfl,
          two_sub_tomitaH_eq_cfc, ← cfc_comp (g := Real.sqrt) (f := fun t : ℝ ↦ 2 - t) H]; rfl
      rw [hB, show A = cfc Real.sqrt H from rfl,
        ← cfc_mul (f := Real.sqrt) (g := fun t : ℝ ↦ Real.sqrt (2 - t)) H,
        ← cfc_mul (f := fun t : ℝ ↦ Real.sqrt (2 - t)) (g := Real.sqrt) H]
      exact cfc_congr fun t _ ↦ mul_comm _ _
    rw [hAB_comm]
    change J (B (A (a' Ω))) = A (B (J (a' Ω)))
    rw [tomitaJ_cfc_two_sub_H _ _ _ _ _ Real.continuous_sqrt.continuousOn,
      tomitaJ_cfc_H _ _ _ _ _ Real.continuous_sqrt.continuousOn]
  obtain ⟨a₁, a₂, ha₁, ha₂, hsa₁, hsa₂, rfl, hstar⟩ := sa_decomp M.commutant hy'
  rw [hstar]; simp only [add_apply, sub_apply, smul_apply, map_add, map_sub, map_smul, tomitaJ_smul,
    show star Complex.I = -Complex.I by simp, neg_smul, sub_neg_eq_add]
  rw [hsa_case a₁ ha₁ hsa₁, hsa_case a₂ ha₂ hsa₂]

end BoundedModularOperators

end VonNeumannAlgebra
