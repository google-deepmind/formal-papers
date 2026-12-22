module

public import PaperLib.Dynamics.NBody.Basic
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Moulton's Theorem on Collinear Central Configurations

F. R. Moulton's 1910 classification of collinear central configurations for the Newtonian $N$-body
problem with arbitrary particle count $N \ge 2$ and positive masses $m \in (0, \infty)^N$:
normalized permutation invariance, canonical sorting of collision-free tuples, positive-definite
collinear second-variation Hessian quadratic form, uniqueness and scaling on the strictly increasing
cone, explicit $N!$ bijections with `Equiv.Perm (Fin N)` (fixed multiplier and unit inertia sphere),
and closed-form $N = 2$ and Euler $N = 3$ equal-mass configurations.

## Main declarations

- `Dynamics.newtonianPotential_comp_equiv`, `Dynamics.massInner_comp_equiv`,
  `Dynamics.massNormSq_comp_equiv`, `Dynamics.massNorm_comp_equiv`,
  `Dynamics.sphericalNewtonianGrad_comp_equiv`, `Dynamics.isCentralConfiguration_comp_equiv_iff`,
  `Dynamics.isCollisionFree_iff_injective`, `Dynamics.IsCollisionFree.strictMono_comp_sort`,
  `Dynamics.IsCollisionFree.eq_sort_iff_strictMono`,
  `Dynamics.IsCollisionFree.existsUnique_strictMono_comp_perm`.
- `Dynamics.collinearHessianQuad`, `Dynamics.collinearHessianQuad_pos`,
  `Dynamics.collinearHessianQuad_eq_zero_iff`,
  `Dynamics.hasDerivAt_massInner_newtonianGrad_add_smul_real`.
- `Dynamics.eq_of_strictMono_isCentralConfigWith_real`,
  `Dynamics.existsUnique_strictMono_isCentralConfigWith_real`, `Dynamics.moultonConfig`,
  `Dynamics.strictMono_moultonConfig`, `Dynamics.barycenter_moultonConfig`,
  `Dynamics.isCentralConfigWith_moultonConfig`, `Dynamics.eq_moultonConfig_iff`,
  `Dynamics.moultonConfig_lam_scaling`, `Dynamics.moultonConfig_smul_mass`,
  `Dynamics.moultonConfig_comp_revPerm`, `Dynamics.eq_of_strictMono_isCentralConfiguration_real`,
  `Dynamics.existsUnique_strictMono_isCentralConfiguration_real`, `Dynamics.moultonSphereConfig`,
  `Dynamics.eq_moultonSphereConfig_iff`.
- `Dynamics.moultonCenteredEquiv`, `Dynamics.moultonSphereEquiv`,
  `Dynamics.finite_centered_isCentralConfigWith_real`,
  `Dynamics.card_centered_isCentralConfigWith_real`, `Dynamics.finite_isCentralConfiguration_real`,
  `Dynamics.card_isCentralConfiguration_real`.
- `Dynamics.isCentralConfigWith_triple_neg_zero_self`, `Dynamics.moultonConfig_const_fin_two`,
  `Dynamics.moultonSphereConfig_const_fin_two`, `Dynamics.moultonConfig_const_fin_three`,
  `Dynamics.moultonSphereConfig_const_fin_three`.

## References

* Małgorzata Moczurad, Piotr Zgliczyński, *Central configurations on the plane with $N$ heavy
  and $k$ light bodies*, arXiv:2109.09110 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open scoped InnerProductSpace

/-! ### Pairwise symmetrization, normalized permutation invariance, and canonical sorting -/

private lemma sum_add_swap_filter_lt {N : ℕ} (F : Fin N → Fin N → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), (F p.1 p.2 + F p.2 p.1) =
      ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, F a b := by
  rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
  have hswap : (∑ p : Fin N × Fin N, if p.1 < p.2 then F p.2 p.1 else 0) =
      ∑ p : Fin N × Fin N, if p.2 < p.1 then F p.1 p.2 else 0 :=
    Fintype.sum_equiv (Equiv.prodComm (Fin N) (Fin N)) _ _ fun _ ↦ rfl
  rw [hswap, ← Finset.sum_add_distrib]
  have htrich : (∑ x : Fin N × Fin N,
      ((if x.1 < x.2 then F x.1 x.2 else 0) + if x.2 < x.1 then F x.1 x.2 else 0)) =
      ∑ x : Fin N × Fin N, if x.1 ≠ x.2 then F x.1 x.2 else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases lt_trichotomy x.1 x.2 with hlt | heq | hgt
    · simp [hlt, lt_asymm hlt, ne_of_lt hlt]
    · simp [heq]
    · simp [hgt, lt_asymm hgt, ne_of_gt hgt]
  rw [htrich, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext b
  simp [ne_comm]

section PermutationSphere

variable {N : ℕ} {E : Type*}

/-- Permutation invariance of `Dynamics.newtonianPotential` under simultaneous relabeling of masses
and positions. -/
@[simp, grind =]
theorem newtonianPotential_comp_equiv [NormedAddCommGroup E] (σ : Fin N ≃ Fin N)
    (m : Fin N → ℝ) (q : Fin N → E) :
    newtonianPotential (m ∘ σ) (q ∘ σ) = newtonianPotential m q := by
  have hdouble : ∀ (m' : Fin N → ℝ) (q' : Fin N → E),
      2 * newtonianPotential m' q' =
        ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, m' a * m' b / ‖q' a - q' b‖ := by
    intro m' q'
    rw [newtonianPotential_def, Finset.mul_sum,
      ← sum_add_swap_filter_lt (fun a b ↦ m' a * m' b / ‖q' a - q' b‖)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [norm_sub_rev (q' p.2) (q' p.1), mul_comm (m' p.2) (m' p.1)]
    ring
  have hsum :
      (∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, (m ∘ σ) a * (m ∘ σ) b / ‖(q ∘ σ) a - (q ∘ σ) b‖) =
        ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, m a * m b / ‖q a - q b‖ := by
    refine Finset.sum_bij (fun a _ ↦ σ a) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun c _ ↦ ⟨σ.symm c, Finset.mem_univ _, σ.apply_symm_apply c⟩) fun a _ ↦ ?_
    refine Finset.sum_bij (fun b _ ↦ σ b) (fun b hb ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
      (fun d hd ↦ ⟨σ.symm d, ?_, σ.apply_symm_apply d⟩) fun _ _ ↦ rfl
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb ⊢
      exact σ.injective.ne hb
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hd ⊢
      exact fun h ↦ hd (by rw [← h, σ.apply_symm_apply])
  linarith [hdouble (m ∘ σ) (q ∘ σ), hdouble m q, hsum]

/-- Equivariance of `Dynamics.sphericalNewtonianGrad` under particle relabeling. -/
@[simp, grind =]
theorem sphericalNewtonianGrad_comp_equiv [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Fin N ≃ Fin N) (m : Fin N → ℝ) (s : Fin N → E) :
    sphericalNewtonianGrad (m ∘ σ) (s ∘ σ) = sphericalNewtonianGrad m s ∘ σ := by
  ext a
  simp only [sphericalNewtonianGrad_apply, newtonianGrad_comp_equiv, newtonianPotential_comp_equiv,
    Function.comp_apply]

section InnerProduct

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Invariance of `Dynamics.massInner` under simultaneous relabeling of masses and configurations.
-/
@[simp, grind =]
theorem massInner_comp_equiv (σ : Fin N ≃ Fin N) (m : Fin N → ℝ) (q w : Fin N → E) :
    massInner (m ∘ σ) (q ∘ σ) (w ∘ σ) = massInner m q w := by
  simpa [massInner_def, Function.comp_apply] using Equiv.sum_comp σ fun a ↦ m a * ⟪q a, w a⟫_ℝ

/-- Invariance of `Dynamics.massNormSq` under simultaneous relabeling of masses and configurations.
-/
@[simp, grind =]
theorem massNormSq_comp_equiv (σ : Fin N ≃ Fin N) (m : Fin N → ℝ) (q : Fin N → E) :
    massNormSq (m ∘ σ) (q ∘ σ) = massNormSq m q := by
  rw [massNormSq_def, massNormSq_def, massInner_comp_equiv]

/-- Invariance of `Dynamics.massNorm` under simultaneous relabeling of masses and configurations. -/
@[simp, grind =]
theorem massNorm_comp_equiv (σ : Fin N ≃ Fin N) (m : Fin N → ℝ) (q : Fin N → E) :
    massNorm (m ∘ σ) (q ∘ σ) = massNorm m q := by
  rw [massNorm_def, massNorm_def, massNormSq_comp_equiv]

/-- Permutation invariance of normalized central configurations `Dynamics.IsCentralConfiguration`.
-/
@[grind =]
theorem isCentralConfiguration_comp_equiv_iff (σ : Fin N ≃ Fin N) {m : Fin N → ℝ}
    {s : Fin N → E} :
    IsCentralConfiguration (m ∘ σ) (s ∘ σ) ↔ IsCentralConfiguration m s := by
  rw [isCentralConfiguration_iff, isCentralConfiguration_iff, isCollisionFree_comp_equiv_iff,
    massNorm_comp_equiv, sphericalNewtonianGrad_comp_equiv]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h ↦ funext fun a ↦ by simpa [Function.comp_apply] using congr_fun h (σ.symm a),
    fun h ↦ funext fun a ↦ by simp [Function.comp_apply, h]⟩

end InnerProduct

end PermutationSphere

section CollisionFreeSort

variable {N : ℕ}

/-- A configuration `q : Fin N → E` is collision-free if and only if it is injective. -/
theorem isCollisionFree_iff_injective {E : Type*} {q : Fin N → E} :
    IsCollisionFree q ↔ Function.Injective q := by
  rw [isCollisionFree_iff]
  exact ⟨fun h a b heq ↦ by_contra fun hab ↦ h a b hab heq, fun h a b hab heq ↦ hab (h heq)⟩

/-- Every collision-free configuration is injective. -/
lemma IsCollisionFree.injective {E : Type*} {q : Fin N → E} (hq : IsCollisionFree q) :
    Function.Injective q :=
  isCollisionFree_iff_injective.mp hq

section LinearOrder

variable {α : Type*} [LinearOrder α]

/-- Sorting any collision-free tuple `x : Fin N → α` by `Tuple.sort x` produces a strictly
increasing tuple `x ∘ Tuple.sort x`. -/
theorem IsCollisionFree.strictMono_comp_sort {x : Fin N → α} (hx : IsCollisionFree x) :
    StrictMono (x ∘ Tuple.sort x) :=
  (Tuple.monotone_sort x).strictMono_of_injective (hx.injective.comp (Tuple.sort x).injective)

/-- For a collision-free tuple `x : Fin N → α`, a permutation `σ : Equiv.Perm (Fin N)` equals
`Tuple.sort x` if and only if `x ∘ σ` is strictly increasing. -/
theorem IsCollisionFree.eq_sort_iff_strictMono {x : Fin N → α} (hx : IsCollisionFree x)
    {σ : Equiv.Perm (Fin N)} :
    σ = Tuple.sort x ↔ StrictMono (x ∘ σ) := by
  refine ⟨fun h ↦ h ▸ hx.strictMono_comp_sort, fun hσ ↦ ?_⟩
  have heq : x ∘ σ = x ∘ Tuple.sort x := Tuple.unique_monotone hσ.monotone (Tuple.monotone_sort x)
  exact Equiv.ext fun i ↦ hx.injective (congr_fun heq i)

/-- Every collision-free tuple `x : Fin N → α` into a linear order admits a unique permutation
`σ : Equiv.Perm (Fin N)` making `x ∘ σ` strictly increasing, namely `Tuple.sort x`. -/
theorem IsCollisionFree.existsUnique_strictMono_comp_perm {x : Fin N → α}
    (hx : IsCollisionFree x) :
    ∃! σ : Equiv.Perm (Fin N), StrictMono (x ∘ σ) :=
  ⟨Tuple.sort x, hx.strictMono_comp_sort, fun _ hσ ↦ hx.eq_sort_iff_strictMono.mpr hσ⟩

end LinearOrder

end CollisionFreeSort

/-! ### Collinear second-variation Hessian quadratic form and positive-definiteness -/

section CollinearHessian

variable {N : ℕ}

/-- Second-variation quadratic form
`λ ∑ i, m i * u i ^ 2 + 2 ∑_{i < j} (m i * m j / ‖x i - x j‖ ^ 3) * (u i - u j) ^ 2`
of the augmented collinear potential `x ↦ (λ / 2) ‖x‖_M ^ 2 + U_m(x)` along direction `u`. -/
noncomputable def collinearHessianQuad (m : Fin N → ℝ) (lam : ℝ) (x u : Fin N → ℝ) : ℝ :=
  lam * ∑ i, m i * u i ^ 2 +
    2 * ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
      m p.1 * m p.2 / ‖x p.1 - x p.2‖ ^ 3 * (u p.1 - u p.2) ^ 2

/-- Definitional expansion of `Dynamics.collinearHessianQuad`. -/
lemma collinearHessianQuad_def (m : Fin N → ℝ) (lam : ℝ) (x u : Fin N → ℝ) :
    collinearHessianQuad m lam x u =
      lam * ∑ i, m i * u i ^ 2 +
        2 * ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          m p.1 * m p.2 / ‖x p.1 - x p.2‖ ^ 3 * (u p.1 - u p.2) ^ 2 := by rfl

@[simp, grind =]
lemma collinearHessianQuad_zero_right (m : Fin N → ℝ) (lam : ℝ) (x : Fin N → ℝ) :
    collinearHessianQuad m lam x 0 = 0 := by
  simp [collinearHessianQuad_def]

@[simp, grind =]
lemma collinearHessianQuad_neg_right (m : Fin N → ℝ) (lam : ℝ) (x u : Fin N → ℝ) :
    collinearHessianQuad m lam x (-u) = collinearHessianQuad m lam x u := by
  rw [collinearHessianQuad_def, collinearHessianQuad_def]
  congr 2
  · exact Finset.sum_congr rfl fun i _ ↦ by simp
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    simp only [Pi.neg_apply]
    ring

/-- Quadratic homogeneity of `Dynamics.collinearHessianQuad` in the variation vector `u`. -/
theorem collinearHessianQuad_smul_right (m : Fin N → ℝ) (lam : ℝ) (x : Fin N → ℝ) (c : ℝ)
    (u : Fin N → ℝ) :
    collinearHessianQuad m lam x (c • u) = c ^ 2 * collinearHessianQuad m lam x u := by
  rw [collinearHessianQuad_def, collinearHessianQuad_def, mul_add]
  congr 1
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Nonnegativity of `Dynamics.collinearHessianQuad` for nonnegative masses and nonnegative
multiplier. -/
theorem collinearHessianQuad_nonneg {m : Fin N → ℝ} (hm : ∀ i, 0 ≤ m i) {lam : ℝ}
    (hlam : 0 ≤ lam) (x u : Fin N → ℝ) :
    0 ≤ collinearHessianQuad m lam x u := by
  rw [collinearHessianQuad_def]
  refine add_nonneg (mul_nonneg hlam (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hm i) (sq_nonneg _))) (mul_nonneg zero_le_two (Finset.sum_nonneg fun p _ ↦ ?_))
  exact mul_nonneg (div_nonneg (mul_nonneg (hm p.1) (hm p.2)) (pow_nonneg (norm_nonneg _) 3))
    (sq_nonneg _)

/-- **Positive-definiteness of the collinear Hessian quadratic form**: for strictly positive masses
`m`, strictly positive multiplier `lam > 0`, and any nonzero variation `u ≠ 0`,
`collinearHessianQuad m lam x u > 0`. -/
theorem collinearHessianQuad_pos {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) {lam : ℝ} (hlam : 0 < lam)
    (x : Fin N → ℝ) {u : Fin N → ℝ} (hu : u ≠ 0) :
    0 < collinearHessianQuad m lam x u := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
  rw [collinearHessianQuad_def]
  have h1 : 0 < lam * ∑ i, m i * u i ^ 2 := by
    refine mul_pos hlam (lt_of_lt_of_le (mul_pos (hm i₀) (sq_pos_of_ne_zero hi₀)) ?_)
    exact Finset.single_le_sum (f := fun i ↦ m i * u i ^ 2)
      (fun i _ ↦ mul_nonneg (hm i).le (sq_nonneg _)) (Finset.mem_univ i₀)
  have h2 : 0 ≤ 2 * ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
      m p.1 * m p.2 / ‖x p.1 - x p.2‖ ^ 3 * (u p.1 - u p.2) ^ 2 :=
    mul_nonneg zero_le_two (Finset.sum_nonneg fun p _ ↦
      mul_nonneg (div_nonneg (mul_nonneg (hm p.1).le (hm p.2).le) (pow_nonneg (norm_nonneg _) 3))
        (sq_nonneg _))
  linarith

/-- For strictly positive masses and `lam > 0`, `collinearHessianQuad m lam x u` vanishes if and
only if `u = 0`. -/
theorem collinearHessianQuad_eq_zero_iff {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) {lam : ℝ}
    (hlam : 0 < lam) (x u : Fin N → ℝ) :
    collinearHessianQuad m lam x u = 0 ↔ u = 0 :=
  ⟨fun h ↦ by_contra fun hu ↦ (collinearHessianQuad_pos hm hlam x hu).ne' h,
    fun h ↦ by simp [h]⟩

private lemma hasDerivAt_div_norm_cube_real {d : ℝ} (w : ℝ) (hd : d ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (d + t * w) / ‖d + t * w‖ ^ 3) (-2 * w / ‖d‖ ^ 3) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ d + t * w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add d
  have hsq : HasDerivAt (fun t : ℝ ↦ (d + t * w) ^ 2) (2 * d * w) 0 :=
    ((hlin.mul hlin).congr_of_eventuallyEq (.of_forall fun t ↦ sq (d + t * w))).congr_deriv
      (by ring)
  have hinv : HasDerivAt (fun t : ℝ ↦ ((d + t * w) ^ 2)⁻¹)
      (-(2 * d * w) / ((d + 0 * w) ^ 2) ^ 2) 0 :=
    hsq.inv (by simpa using pow_ne_zero 2 hd)
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have hev : (fun t : ℝ ↦ -(((d + t * w) ^ 2)⁻¹)) =ᶠ[nhds 0]
        fun t : ℝ ↦ (d + t * w) / ‖d + t * w‖ ^ 3 := by
      have hopen : IsOpen {t : ℝ | d + t * w < 0} :=
        isOpen_lt (continuous_const.add (continuous_id.mul continuous_const)) continuous_const
      filter_upwards [hopen.mem_nhds (by simpa using hneg)] with t ht
      have hne : d + t * w ≠ 0 := ht.ne
      rw [Real.norm_eq_abs, abs_of_neg ht]
      field_simp [hne]
    refine (hinv.neg.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    rw [Real.norm_eq_abs, abs_of_neg hneg]
    field_simp [hd]; ring
  · have hev : (fun t : ℝ ↦ ((d + t * w) ^ 2)⁻¹) =ᶠ[nhds 0]
        fun t : ℝ ↦ (d + t * w) / ‖d + t * w‖ ^ 3 := by
      have hopen : IsOpen {t : ℝ | 0 < d + t * w} :=
        isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
      filter_upwards [hopen.mem_nhds (by simpa using hpos)] with t ht
      have hne : d + t * w ≠ 0 := ht.ne'
      rw [Real.norm_eq_abs, abs_of_pos ht]
      field_simp [hne]
    refine (hinv.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    field_simp [hd]; ring

/-- **Second-variation derivative formula**: at any collision-free collinear configuration
`x : Fin N → ℝ`, the directional derivative at `t = 0` of the first-variation pairing
`t ↦ ⟨∇_M U_m(x + t u) + λ (x + t u), u⟩_M` equals `collinearHessianQuad m lam x u`. -/
theorem hasDerivAt_massInner_newtonianGrad_add_smul_real (m : Fin N → ℝ) (lam : ℝ)
    {x : Fin N → ℝ} (hx : IsCollisionFree x) (u : Fin N → ℝ) :
    HasDerivAt (fun t : ℝ ↦ massInner m (newtonianGrad m (x + t • u) + lam • (x + t • u)) u)
      (collinearHessianQuad m lam x u) 0 := by
  have hpair_id : ∀ y : Fin N → ℝ,
      massInner m (newtonianGrad m y) u =
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          -(m p.1 * m p.2 * (u p.1 - u p.2)) * ((y p.1 - y p.2) / ‖y p.1 - y p.2‖ ^ 3) := by
    intro y
    rw [massInner_def]
    have h1 : (∑ a : Fin N, m a * ⟪newtonianGrad m y a, u a⟫_ℝ) =
        ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a,
          m a * (m b / ‖y a - y b‖ ^ 3 * ((y b - y a) * u a)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [newtonianGrad_apply, sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [real_inner_smul_left, RCLike.inner_apply, conj_trivial]
      ring
    rw [h1, ← sum_add_swap_filter_lt
      (fun a b ↦ m a * (m b / ‖y a - y b‖ ^ 3 * ((y b - y a) * u a)))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [norm_sub_rev (y p.2) (y p.1)]
    ring
  have hgrad : HasDerivAt (fun t : ℝ ↦ massInner m (newtonianGrad m (x + t • u)) u)
      (2 * ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        m p.1 * m p.2 / ‖x p.1 - x p.2‖ ^ 3 * (u p.1 - u p.2) ^ 2) 0 := by
    have hsum := HasDerivAt.sum (u := Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2))
      fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact (hasDerivAt_div_norm_cube_real (u p.1 - u p.2)
          (hx.sub_ne_zero (ne_of_lt hp))).const_mul (-(m p.1 * m p.2 * (u p.1 - u p.2)))
    refine (hsum.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)).congr_deriv ?_
    · rw [Finset.sum_apply, hpair_id (x + t • u)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hsub : (x + t • u) p.1 - (x + t • u) p.2 = (x p.1 - x p.2) + t * (u p.1 - u p.2) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsub]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hlin_u : HasDerivAt (fun t : ℝ ↦ massInner m (lam • (x + t • u)) u)
      (lam * ∑ i, m i * u i ^ 2) 0 := by
    have hcurve : HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x).congr_deriv (one_smul ℝ u)
    have hconst : HasDerivAt (fun _ : ℝ ↦ u) 0 0 := hasDerivAt_const 0 u
    have hd := (hasDerivAt_massInner m hcurve hconst).const_mul lam
    refine (hd.congr_of_eventuallyEq (.of_forall fun t ↦ by
      simp only [massInner_smul_left])).congr_deriv ?_
    rw [massInner_zero_right, add_zero, massInner_def]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [RCLike.inner_apply, conj_trivial]
      ring
  refine ((hgrad.add hlin_u).congr_of_eventuallyEq (.of_forall fun t ↦ by
    simp only [Pi.add_apply, massInner_add_left])).congr_deriv ?_
  rw [collinearHessianQuad_def, add_comm]

end CollinearHessian

/-! ### Strict-monotonicity uniqueness, existence, and scaling on the ordered cone -/

section OrderedCone

variable {N : ℕ}

/-- **Uniqueness on the strictly increasing collinear cone**: for strictly positive masses `m` and
strictly positive multiplier `lam > 0`, any two strictly increasing centered central configurations
`x, y : Fin N → ℝ` with multiplier `lam` coincide. -/
theorem eq_of_strictMono_isCentralConfigWith_real {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) {lam : ℝ}
    (hlam : 0 < lam) {x y : Fin N → ℝ} (hx_mono : StrictMono x) (hy_mono : StrictMono y)
    (hx_bary : barycenter m x = 0) (hy_bary : barycenter m y = 0)
    (hx : IsCentralConfigWith m x lam) (hy : IsCentralConfigWith m y lam) :
    x = y := by
  have htotal :
      lam * ∑ i, m i * (x i - y i) ^ 2 +
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          m p.1 * m p.2 *
            (((y p.2 - y p.1) - (x p.2 - x p.1)) ^ 2 *
              ((y p.2 - y p.1) + (x p.2 - x p.1)) /
              ((x p.2 - x p.1) ^ 2 * (y p.2 - y p.1) ^ 2)) = 0 := by
    have hzero :
        (∑ i : Fin N, (x i - y i) *
          (m i • (newtonianGrad m x i + lam • (x i - barycenter m x)) -
            m i • (newtonianGrad m y i + lam • (y i - barycenter m y)))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hx.eq_zero i, hy.eq_zero i, smul_zero, sub_self, mul_zero]
    have hsplit :
        (∑ i : Fin N, (x i - y i) *
          (m i • (newtonianGrad m x i + lam • (x i - barycenter m x)) -
            m i • (newtonianGrad m y i + lam • (y i - barycenter m y)))) =
        lam * ∑ i, m i * (x i - y i) ^ 2 +
          ∑ i : Fin N, (x i - y i) * (m i • newtonianGrad m x i - m i • newtonianGrad m y i) := by
      rw [hx_bary, hy_bary, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [sub_zero, smul_eq_mul]
      ring
    rw [hsplit] at hzero
    have hpair :
        (∑ i : Fin N, (x i - y i) * (m i • newtonianGrad m x i - m i • newtonianGrad m y i)) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
            m p.1 * m p.2 *
              (((y p.2 - y p.1) - (x p.2 - x p.1)) ^ 2 *
                ((y p.2 - y p.1) + (x p.2 - x p.1)) /
                ((x p.2 - x p.1) ^ 2 * (y p.2 - y p.1) ^ 2)) := by
      have hexp :
          (∑ i : Fin N, (x i - y i) * (m i • newtonianGrad m x i - m i • newtonianGrad m y i)) =
            ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
              (x i - y i) * ((m i * m j / ‖x i - x j‖ ^ 3) * (x j - x i) -
                (m i * m j / ‖y i - y j‖ ^ 3) * (y j - y i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_newtonianGrad_apply, smul_newtonianGrad_apply, ← Finset.sum_sub_distrib,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [smul_eq_mul]
      rw [hexp, ← sum_add_swap_filter_lt (fun i j ↦
        (x i - y i) * ((m i * m j / ‖x i - x j‖ ^ 3) * (x j - x i) -
          (m i * m j / ‖y i - y j‖ ^ 3) * (y j - y i)))]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      set u := x p.2 - x p.1; set v := y p.2 - y p.1
      have hu : 0 < u := sub_pos.mpr (hx_mono hp)
      have hv : 0 < v := sub_pos.mpr (hy_mono hp)
      have hnx1 : ‖x p.1 - x p.2‖ = u := by
        rw [Real.norm_eq_abs, abs_of_neg (sub_neg.mpr (hx_mono hp)), neg_sub]
      have hny1 : ‖y p.1 - y p.2‖ = v := by
        rw [Real.norm_eq_abs, abs_of_neg (sub_neg.mpr (hy_mono hp)), neg_sub]
      rw [hnx1, norm_sub_rev (x p.2) (x p.1), hnx1, hny1, norm_sub_rev (y p.2) (y p.1), hny1]
      have hu0 : u ≠ 0 := hu.ne'; have hv0 : v ≠ 0 := hv.ne'
      have hsubx : x p.1 - x p.2 = -u := by grind
      have hsuby : y p.1 - y p.2 = -v := by grind
      have hdiff : (x p.1 - y p.1) - (x p.2 - y p.2) = v - u := by grind
      calc (x p.1 - y p.1) * (m p.1 * m p.2 / u ^ 3 * u - m p.1 * m p.2 / v ^ 3 * v) +
            (x p.2 - y p.2) * (m p.2 * m p.1 / u ^ 3 * (x p.1 - x p.2) -
              m p.2 * m p.1 / v ^ 3 * (y p.1 - y p.2))
          = (v - u) * (m p.1 * m p.2 / u ^ 3 * u - m p.1 * m p.2 / v ^ 3 * v) := by
            rw [hsubx, hsuby, ← hdiff]; ring
        _ = m p.1 * m p.2 * ((v - u) ^ 2 * (v + u) / (u ^ 2 * v ^ 2)) := by
            field_simp [hu0, hv0]; ring
    rwa [hpair] at hzero
  have hpair_nn :
      0 ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        m p.1 * m p.2 * (((y p.2 - y p.1) - (x p.2 - x p.1)) ^ 2 *
          ((y p.2 - y p.1) + (x p.2 - x p.1)) / ((x p.2 - x p.1) ^ 2 * (y p.2 - y p.1) ^ 2)) :=
    Finset.sum_nonneg fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact mul_nonneg (mul_nonneg (hm p.1).le (hm p.2).le)
        (div_nonneg (mul_nonneg (sq_nonneg _) (add_pos (sub_pos.mpr (hy_mono hp))
          (sub_pos.mpr (hx_mono hp))).le) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hsum_nn : 0 ≤ ∑ i, m i * (x i - y i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hm i).le (sq_nonneg _)
  have hsum_eq : ∑ i, m i * (x i - y i) ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hlam) hsum_nn
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hm i).le (sq_nonneg _)] at hsum_eq
  ext i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (hsum_eq i (Finset.mem_univ i))).resolve_left (hm i).ne'))

private lemma rpow_one_third_cube {a : ℝ} (ha : 0 ≤ a) :
    (a ^ ((1 : ℝ) / 3)) ^ 3 = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  norm_num

/-- **Existence and uniqueness on the strictly increasing cone**: for `2 ≤ N`, positive masses `m`,
and `lam > 0`, there exists a unique strictly increasing centered configuration `x : Fin N → ℝ`
satisfying `IsCentralConfigWith m x lam`. -/
theorem existsUnique_strictMono_isCentralConfigWith_real (hN : 2 ≤ N) {m : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) {lam : ℝ} (hlam : 0 < lam) :
    ∃! x : Fin N → ℝ, StrictMono x ∧ barycenter m x = 0 ∧ IsCentralConfigWith m x lam := by
  obtain ⟨s, hs_mono, hs⟩ := exists_strictMono_isCentralConfiguration_real hN hm
  have hU : 0 < newtonianPotential m s := newtonianPotential_pos hm hN hs.isCollisionFree
  set r : ℝ := (newtonianPotential m s / lam) ^ ((1 : ℝ) / 3)
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hU hlam) _
  have hrcube : r ^ 3 * lam = newtonianPotential m s := by
    rw [rpow_one_third_cube (div_pos hU hlam).le, div_mul_cancel₀ _ hlam.ne']
  refine ⟨r • s, ⟨fun a b hab ↦ ?_, ?_, ?_⟩,
    fun y ⟨hy_mono, hy_bary, hy_cc⟩ ↦
      eq_of_strictMono_isCentralConfigWith_real hm hlam hy_mono
        (fun a b hab ↦ mul_lt_mul_of_pos_left (hs_mono hab) hr) hy_bary
        (by rw [barycenter_smul, hs.barycenter_eq_zero hm hN, smul_zero]) hy_cc
        ((isCentralConfigWith_smul_iff hr).mpr (hrcube ▸ hs.isCentralConfigWith hm hN))⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_lt_mul_of_pos_left (hs_mono hab) hr
  · rw [barycenter_smul, hs.barycenter_eq_zero hm hN, smul_zero]
  · rw [isCentralConfigWith_smul_iff hr, hrcube]
    exact hs.isCentralConfigWith hm hN

/-- Canonical strictly increasing centered collinear central configuration `x : Fin N → ℝ` for
masses `m` and multiplier `lam` when `2 ≤ N ∧ (∀ i, 0 < m i) ∧ 0 < lam` (defaulting to `0`
otherwise). -/
noncomputable def moultonConfig (m : Fin N → ℝ) (lam : ℝ) : Fin N → ℝ :=
  if h : 2 ≤ N ∧ (∀ i, 0 < m i) ∧ 0 < lam then
    (existsUnique_strictMono_isCentralConfigWith_real h.1 h.2.1 h.2.2).choose
  else 0

/-- Definitional expansion of `Dynamics.moultonConfig`. -/
lemma moultonConfig_def (m : Fin N → ℝ) (lam : ℝ) :
    moultonConfig m lam =
      if h : 2 ≤ N ∧ (∀ i, 0 < m i) ∧ 0 < lam then
        (existsUnique_strictMono_isCentralConfigWith_real h.1 h.2.1 h.2.2).choose
      else 0 := by rfl

lemma moultonConfig_of_lt_two (hN : N < 2) (m : Fin N → ℝ) (lam : ℝ) :
    moultonConfig m lam = 0 := by
  rw [moultonConfig_def]; split_ifs with h <;> [omega; rfl]

lemma moultonConfig_of_nonpos_lam {lam : ℝ} (hlam : lam ≤ 0) (m : Fin N → ℝ) :
    moultonConfig m lam = 0 := by
  rw [moultonConfig_def]; split_ifs with h; · linarith [h.2.2]
  · rfl

/-- `Dynamics.moultonConfig m lam` is strictly increasing for `2 ≤ N`, positive masses `m`, and
`lam > 0`. -/
theorem strictMono_moultonConfig (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) {lam : ℝ}
    (hlam : 0 < lam) :
    StrictMono (moultonConfig m lam) := by
  rw [moultonConfig_def]
  split_ifs with h
  · exact (existsUnique_strictMono_isCentralConfigWith_real h.1 h.2.1 h.2.2).choose_spec.1.1
  · exact absurd ⟨hN, hm, hlam⟩ h

/-- `Dynamics.moultonConfig m lam` always has barycenter `0`. -/
@[simp, grind =]
theorem barycenter_moultonConfig (m : Fin N → ℝ) (lam : ℝ) :
    barycenter m (moultonConfig m lam) = 0 := by
  rw [moultonConfig_def]; split_ifs with h
  · exact (existsUnique_strictMono_isCentralConfigWith_real h.1 h.2.1 h.2.2).choose_spec.1.2.1
  · exact barycenter_zero m

/-- `Dynamics.moultonConfig m lam` is an unnormalized central configuration for `m` with multiplier
`lam` whenever `2 ≤ N`, `∀ i, 0 < m i`, and `0 < lam`. -/
theorem isCentralConfigWith_moultonConfig (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    {lam : ℝ} (hlam : 0 < lam) :
    IsCentralConfigWith m (moultonConfig m lam) lam := by
  rw [moultonConfig_def]; split_ifs with h
  · exact (existsUnique_strictMono_isCentralConfigWith_real h.1 h.2.1 h.2.2).choose_spec.1.2.2
  · exact absurd ⟨hN, hm, hlam⟩ h

/-- `Dynamics.moultonConfig m lam` is collision-free whenever `2 ≤ N`, `∀ i, 0 < m i`, and
`0 < lam`. -/
theorem isCollisionFree_moultonConfig (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) {lam : ℝ}
    (hlam : 0 < lam) : IsCollisionFree (moultonConfig m lam) :=
  (isCentralConfigWith_moultonConfig hN hm hlam).isCollisionFree

/-- Uniqueness characterization of `Dynamics.moultonConfig`: for `2 ≤ N`, positive masses `m`, and
`lam > 0`, `x = moultonConfig m lam` if and only if `x` is strictly increasing, centered, and has
multiplier `lam`. -/
theorem eq_moultonConfig_iff (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) {lam : ℝ}
    (hlam : 0 < lam) {x : Fin N → ℝ} :
    x = moultonConfig m lam ↔
      StrictMono x ∧ barycenter m x = 0 ∧ IsCentralConfigWith m x lam :=
  ⟨fun h ↦ h ▸ ⟨strictMono_moultonConfig hN hm hlam, barycenter_moultonConfig m lam,
      isCentralConfigWith_moultonConfig hN hm hlam⟩,
    fun ⟨hx_mono, hx_bary, hx_cc⟩ ↦
      eq_of_strictMono_isCentralConfigWith_real hm hlam hx_mono
        (strictMono_moultonConfig hN hm hlam) hx_bary (barycenter_moultonConfig m lam) hx_cc
        (isCentralConfigWith_moultonConfig hN hm hlam)⟩

/-- Multiplier-scaling law for `Dynamics.moultonConfig`: changing the positive multiplier from
`lam₁` to `lam₂` scales positions by `(lam₁ / lam₂) ^ (1 / 3)`. -/
theorem moultonConfig_lam_scaling (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    moultonConfig m lam₂ = (lam₁ / lam₂) ^ ((1 : ℝ) / 3) • moultonConfig m lam₁ := by
  symm; rw [eq_moultonConfig_iff hN hm hlam₂]
  set r : ℝ := (lam₁ / lam₂) ^ ((1 : ℝ) / 3)
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hlam₁ hlam₂) _
  have hrcube : r ^ 3 * lam₂ = lam₁ := by
    rw [rpow_one_third_cube (div_pos hlam₁ hlam₂).le, div_mul_cancel₀ _ hlam₂.ne']
  refine ⟨fun a b hab ↦ mul_lt_mul_of_pos_left (strictMono_moultonConfig hN hm hlam₁ hab) hr,
    by simp, ?_⟩
  rw [isCentralConfigWith_smul_iff hr, hrcube]
  exact isCentralConfigWith_moultonConfig hN hm hlam₁

/-- Uniform positive mass-scaling law for `Dynamics.moultonConfig`: multiplying all masses by
`c > 0` at fixed multiplier `lam > 0` scales positions by `c ^ (1 / 3)`. -/
theorem moultonConfig_smul_mass (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) {c : ℝ}
    (hc : 0 < c) {lam : ℝ} (hlam : 0 < lam) :
    moultonConfig (c • m) lam = c ^ ((1 : ℝ) / 3) • moultonConfig m lam := by
  have hcm : ∀ i, 0 < (c • m) i := fun i ↦ mul_pos hc (hm i)
  symm; rw [eq_moultonConfig_iff hN hcm hlam]
  set r : ℝ := c ^ ((1 : ℝ) / 3)
  have hr : 0 < r := Real.rpow_pos_of_pos hc _
  have hrcube : r ^ 3 * (c⁻¹ * lam) = lam := by
    rw [rpow_one_third_cube hc.le, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  refine ⟨fun a b hab ↦ mul_lt_mul_of_pos_left (strictMono_moultonConfig hN hm hlam hab) hr,
    by rw [barycenter_smul_mass hc.ne', barycenter_smul, barycenter_moultonConfig, smul_zero], ?_⟩
  rw [isCentralConfigWith_smul_mass_iff hc.ne', isCentralConfigWith_smul_iff hr, hrcube]
  exact isCentralConfigWith_moultonConfig hN hm hlam

/-- Order-reversal symmetry of `Dynamics.moultonConfig`: reversing the mass tuple via
`Fin.revPerm` reflects `moultonConfig` across the origin. -/
theorem moultonConfig_comp_revPerm (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) {lam : ℝ}
    (hlam : 0 < lam) :
    moultonConfig (m ∘ Fin.revPerm) lam = -(moultonConfig m lam ∘ Fin.revPerm) := by
  have hm_rev : ∀ i, 0 < (m ∘ Fin.revPerm) i := fun i ↦ hm (Fin.revPerm i)
  symm; rw [eq_moultonConfig_iff hN hm_rev hlam]
  refine ⟨fun a b hab ↦ neg_lt_neg (strictMono_moultonConfig hN hm hlam (Fin.rev_lt_rev.mpr hab)),
    by rw [barycenter_neg, barycenter_comp_equiv, barycenter_moultonConfig, neg_zero], ?_⟩
  have hneg : -(moultonConfig m lam ∘ Fin.revPerm) =
      (-1 : ℝ) • (moultonConfig m lam ∘ Fin.revPerm) := by ext i; simp
  rw [hneg, isCentralConfigWith_smul_ne_zero_iff (by norm_num : (-1 : ℝ) ≠ 0), abs_neg, abs_one,
    one_pow, one_mul, isCentralConfigWith_comp_equiv_iff]
  exact isCentralConfigWith_moultonConfig hN hm hlam

/-- **Uniqueness on the unit inertia sphere**: for `2 ≤ N` and strictly positive masses `m`, any
two strictly increasing normalized central configurations `s₁, s₂ : Fin N → ℝ` coincide. -/
theorem eq_of_strictMono_isCentralConfiguration_real (hN : 2 ≤ N) {m : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) {s₁ s₂ : Fin N → ℝ} (hs₁_mono : StrictMono s₁) (hs₂_mono : StrictMono s₂)
    (hs₁ : IsCentralConfiguration m s₁) (hs₂ : IsCentralConfiguration m s₂) :
    s₁ = s₂ := by
  have hU₁ : 0 < newtonianPotential m s₁ := newtonianPotential_pos hm hN hs₁.isCollisionFree
  have hU₂ : 0 < newtonianPotential m s₂ := newtonianPotential_pos hm hN hs₂.isCollisionFree
  set r : ℝ := (newtonianPotential m s₂ / newtonianPotential m s₁) ^ ((1 : ℝ) / 3)
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hU₂ hU₁) _
  have hrcube : r ^ 3 * newtonianPotential m s₁ = newtonianPotential m s₂ := by
    rw [rpow_one_third_cube (div_pos hU₂ hU₁).le, div_mul_cancel₀ _ hU₁.ne']
  have hrs₂_eq : r • s₂ = s₁ :=
    eq_of_strictMono_isCentralConfigWith_real hm hU₁
      (fun a b hab ↦ mul_lt_mul_of_pos_left (hs₂_mono hab) hr) hs₁_mono
      (by rw [barycenter_smul, hs₂.barycenter_eq_zero hm hN, smul_zero])
      (hs₁.barycenter_eq_zero hm hN)
      ((isCentralConfigWith_smul_iff hr).mpr (hrcube ▸ hs₂.isCentralConfigWith hm hN))
      (hs₁.isCentralConfigWith hm hN)
  have hr_one : r = 1 := by
    have hnorm := congr_arg (massNorm m) hrs₂_eq
    rwa [massNorm_smul, abs_of_pos hr, hs₂.massNorm_eq_one, hs₁.massNorm_eq_one, mul_one] at hnorm
  rw [hr_one, one_smul] at hrs₂_eq
  exact hrs₂_eq.symm

/-- **Existence and uniqueness of the ordered normalized central configuration**: for `2 ≤ N` and
positive masses `m`, there exists a unique strictly increasing `s : Fin N → ℝ` satisfying
`IsCentralConfiguration m s`. -/
theorem existsUnique_strictMono_isCentralConfiguration_real (hN : 2 ≤ N) {m : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) :
    ∃! s : Fin N → ℝ, StrictMono s ∧ IsCentralConfiguration m s := by
  obtain ⟨s, hs_mono, hs⟩ := exists_strictMono_isCentralConfiguration_real hN hm
  exact ⟨s, ⟨hs_mono, hs⟩,
    fun y ⟨hy_mono, hy⟩ ↦
      eq_of_strictMono_isCentralConfiguration_real hN hm hy_mono hs_mono hy hs⟩

/-- Canonical strictly increasing normalized central configuration on the unit inertia sphere,
defined by normalizing `Dynamics.moultonConfig m 1` (and equal to `0` outside `2 ≤ N` and positive
masses). -/
noncomputable def moultonSphereConfig (m : Fin N → ℝ) : Fin N → ℝ :=
  (massNorm m (moultonConfig m 1))⁻¹ • moultonConfig m 1

/-- Definitional expansion of `Dynamics.moultonSphereConfig`. -/
lemma moultonSphereConfig_def (m : Fin N → ℝ) :
    moultonSphereConfig m = (massNorm m (moultonConfig m 1))⁻¹ • moultonConfig m 1 := by rfl

/-- `Dynamics.moultonSphereConfig m` is strictly increasing for `2 ≤ N` and positive masses `m`. -/
theorem strictMono_moultonSphereConfig (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) :
    StrictMono (moultonSphereConfig m) := by
  rw [moultonSphereConfig_def]
  have hpos : 0 < massNorm m (moultonConfig m 1) := by
    simpa [barycenter_moultonConfig] using
      massNorm_recenter_pos hm hN (isCollisionFree_moultonConfig hN hm zero_lt_one)
  intro a b hab
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_lt_mul_of_pos_left (strictMono_moultonConfig hN hm zero_lt_one hab) (inv_pos.mpr hpos)

/-- `Dynamics.moultonSphereConfig m` is a normalized central configuration for `2 ≤ N` and positive
masses `m`. -/
theorem isCentralConfiguration_moultonSphereConfig (hN : 2 ≤ N) {m : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) :
    IsCentralConfiguration m (moultonSphereConfig m) := by
  rw [moultonSphereConfig_def]
  simpa [barycenter_moultonConfig] using
    (isCentralConfigWith_moultonConfig hN hm zero_lt_one).isCentralConfiguration_recenter_normalize
      hm hN

/-- Uniqueness characterization of `Dynamics.moultonSphereConfig` on the unit inertia sphere. -/
theorem eq_moultonSphereConfig_iff (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    {s : Fin N → ℝ} :
    s = moultonSphereConfig m ↔ StrictMono s ∧ IsCentralConfiguration m s :=
  ⟨fun h ↦ h ▸ ⟨strictMono_moultonSphereConfig hN hm,
      isCentralConfiguration_moultonSphereConfig hN hm⟩,
    fun ⟨hs_mono, hs⟩ ↦
      eq_of_strictMono_isCentralConfiguration_real hN hm hs_mono
        (strictMono_moultonSphereConfig hN hm) hs
        (isCentralConfiguration_moultonSphereConfig hN hm)⟩

end OrderedCone

/-! ### Moulton's $N!$ bijections with `Equiv.Perm (Fin N)` and exact cardinality -/

section MoultonBijection

variable {N : ℕ}

/-- **Moulton's centered bijection**: for `2 ≤ N`, positive masses `m`, and `lam > 0`, the map
sending each ordering permutation `σ : Equiv.Perm (Fin N)` to
`moultonConfig (m ∘ σ) lam ∘ σ.symm` is an equivalence onto the subtype of centered collinear
central configurations with multiplier `lam`, with inverse `x ↦ Tuple.sort x.1`. -/
noncomputable def moultonCenteredEquiv (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    {lam : ℝ} (hlam : 0 < lam) :
    Equiv.Perm (Fin N) ≃ { x : Fin N → ℝ // barycenter m x = 0 ∧ IsCentralConfigWith m x lam } where
  toFun σ := ⟨moultonConfig (m ∘ σ) lam ∘ σ.symm, by
    have hmσ : ∀ i, 0 < (m ∘ σ) i := fun i ↦ hm (σ i)
    have hm_eq : (m ∘ σ) ∘ σ.symm = m := by ext i; simp
    refine ⟨?_, ?_⟩
    · nth_rw 1 [← hm_eq]; rw [barycenter_comp_equiv, barycenter_moultonConfig]
    · have hcc := (isCentralConfigWith_comp_equiv_iff σ.symm).mpr
        (isCentralConfigWith_moultonConfig hN hmσ hlam)
      rwa [hm_eq] at hcc⟩
  invFun x := Tuple.sort x.val
  left_inv σ := by
    have hmσ : ∀ i, 0 < (m ∘ σ) i := fun i ↦ hm (σ i)
    have hx_cf : IsCollisionFree (moultonConfig (m ∘ σ) lam ∘ σ.symm) :=
      (isCollisionFree_comp_equiv_iff σ.symm).mpr (isCollisionFree_moultonConfig hN hmσ hlam)
    symm; rw [hx_cf.eq_sort_iff_strictMono]
    have hcomp : (moultonConfig (m ∘ σ) lam ∘ σ.symm) ∘ σ = moultonConfig (m ∘ σ) lam := by
      ext i; simp
    rw [hcomp]; exact strictMono_moultonConfig hN hmσ hlam
  right_inv x := by
    ext i; set σ : Equiv.Perm (Fin N) := Tuple.sort x.val
    have hmσ : ∀ j, 0 < (m ∘ σ) j := fun j ↦ hm (σ j)
    have heq : x.val ∘ σ = moultonConfig (m ∘ σ) lam :=
      (eq_moultonConfig_iff hN hmσ hlam).mpr ⟨x.property.2.isCollisionFree.strictMono_comp_sort,
        by rw [barycenter_comp_equiv, x.property.1],
          (isCentralConfigWith_comp_equiv_iff σ).mpr x.property.2⟩
    simpa [Function.comp_apply] using (congr_fun heq (σ.symm i)).symm

@[simp, grind =]
lemma moultonCenteredEquiv_apply (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) {lam : ℝ}
    (hlam : 0 < lam) (σ : Equiv.Perm (Fin N)) :
    (moultonCenteredEquiv hN hm hlam σ : Fin N → ℝ) = moultonConfig (m ∘ σ) lam ∘ σ.symm := by rfl

@[simp, grind =]
lemma moultonCenteredEquiv_symm_apply (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    {lam : ℝ} (hlam : 0 < lam)
    (x : { x : Fin N → ℝ // barycenter m x = 0 ∧ IsCentralConfigWith m x lam }) :
    (moultonCenteredEquiv hN hm hlam).symm x = Tuple.sort x.val := by rfl

/-- **Moulton's unit-sphere bijection**: for `2 ≤ N` and positive masses `m`, the map sending each
ordering permutation `σ : Equiv.Perm (Fin N)` to `moultonSphereConfig (m ∘ σ) ∘ σ.symm` is an
equivalence onto the subtype of normalized collinear central configurations, with inverse
`s ↦ Tuple.sort s.1`. -/
noncomputable def moultonSphereEquiv (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) :
    Equiv.Perm (Fin N) ≃ { s : Fin N → ℝ // IsCentralConfiguration m s } where
  toFun σ := ⟨moultonSphereConfig (m ∘ σ) ∘ σ.symm, by
    have hmσ : ∀ i, 0 < (m ∘ σ) i := fun i ↦ hm (σ i)
    have hm_eq : (m ∘ σ) ∘ σ.symm = m := by ext i; simp
    have hcc := (isCentralConfiguration_comp_equiv_iff σ.symm).mpr
      (isCentralConfiguration_moultonSphereConfig hN hmσ)
    rwa [hm_eq] at hcc⟩
  invFun s := Tuple.sort s.val
  left_inv σ := by
    have hmσ : ∀ i, 0 < (m ∘ σ) i := fun i ↦ hm (σ i)
    have hs_cf : IsCollisionFree (moultonSphereConfig (m ∘ σ) ∘ σ.symm) :=
      (isCollisionFree_comp_equiv_iff σ.symm).mpr
        (isCentralConfiguration_moultonSphereConfig hN hmσ).isCollisionFree
    symm; rw [hs_cf.eq_sort_iff_strictMono]
    have hcomp : (moultonSphereConfig (m ∘ σ) ∘ σ.symm) ∘ σ = moultonSphereConfig (m ∘ σ) := by
      ext i; simp
    rw [hcomp]; exact strictMono_moultonSphereConfig hN hmσ
  right_inv s := by
    ext i; set σ : Equiv.Perm (Fin N) := Tuple.sort s.val
    have hmσ : ∀ j, 0 < (m ∘ σ) j := fun j ↦ hm (σ j)
    have heq : s.val ∘ σ = moultonSphereConfig (m ∘ σ) :=
      (eq_moultonSphereConfig_iff hN hmσ).mpr ⟨s.property.isCollisionFree.strictMono_comp_sort,
        (isCentralConfiguration_comp_equiv_iff σ).mpr s.property⟩
    simpa [Function.comp_apply] using (congr_fun heq (σ.symm i)).symm

@[simp, grind =]
lemma moultonSphereEquiv_apply (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Equiv.Perm (Fin N)) :
    (moultonSphereEquiv hN hm σ : Fin N → ℝ) = moultonSphereConfig (m ∘ σ) ∘ σ.symm := by rfl

@[simp, grind =]
lemma moultonSphereEquiv_symm_apply (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    (s : { s : Fin N → ℝ // IsCentralConfiguration m s }) :
    (moultonSphereEquiv hN hm).symm s = Tuple.sort s.val := by rfl

/-- Finiteness of the set of centered collinear central configurations for `2 ≤ N`, positive masses
`m`, and `lam > 0`. -/
theorem finite_centered_isCentralConfigWith_real (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    {lam : ℝ} (hlam : 0 < lam) :
    { x : Fin N → ℝ | barycenter m x = 0 ∧ IsCentralConfigWith m x lam }.Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv (Equiv.Perm (Fin N)) (moultonCenteredEquiv hN hm hlam))

/-- **Moulton's $N!$ theorem (fixed multiplier)**: for `2 ≤ N`, positive masses `m`, and `lam > 0`,
there are exactly `N!` centered collinear central configurations with multiplier `lam`. -/
theorem card_centered_isCentralConfigWith_real (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    {lam : ℝ} (hlam : 0 < lam) :
    Nat.card { x : Fin N → ℝ | barycenter m x = 0 ∧ IsCentralConfigWith m x lam } =
      N.factorial := by
  calc Nat.card { x : Fin N → ℝ | barycenter m x = 0 ∧ IsCentralConfigWith m x lam }
      = Nat.card (Equiv.Perm (Fin N)) := (Nat.card_congr (moultonCenteredEquiv hN hm hlam)).symm
    _ = Fintype.card (Equiv.Perm (Fin N)) := Nat.card_eq_fintype_card
    _ = N.factorial := by rw [Fintype.card_perm, Fintype.card_fin]

/-- Finiteness of the set of normalized collinear central configurations on the unit inertia sphere
for `2 ≤ N` and positive masses `m`. -/
theorem finite_isCentralConfiguration_real (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) :
    { s : Fin N → ℝ | IsCentralConfiguration m s }.Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv (Equiv.Perm (Fin N)) (moultonSphereEquiv hN hm))

/-- **Moulton's $N!$ theorem (unit inertia sphere)**: for `2 ≤ N` and positive masses `m`, there
are exactly `N!` normalized collinear central configurations `s : Fin N → ℝ`. -/
theorem card_isCentralConfiguration_real (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) :
    Nat.card { s : Fin N → ℝ | IsCentralConfiguration m s } = N.factorial := by
  calc Nat.card { s : Fin N → ℝ | IsCentralConfiguration m s }
      = Nat.card (Equiv.Perm (Fin N)) := (Nat.card_congr (moultonSphereEquiv hN hm)).symm
    _ = Fintype.card (Equiv.Perm (Fin N)) := Nat.card_eq_fintype_card
    _ = N.factorial := by rw [Fintype.card_perm, Fintype.card_fin]

end MoultonBijection

/-! ### Closed-form equal-mass two-body and Euler three-body benchmarks -/

section Benchmarks

/-- **Euler's symmetric three-body collinear central configuration**: on any real normed space `E`,
for any unit vector `v` (`‖v‖ = 1`), the symmetric collinear configuration `![-v, 0, v]` is an
unnormalized central configuration for equal unit masses with multiplier `5 / 4`. -/
theorem isCentralConfigWith_triple_neg_zero_self {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E} (hv : ‖v‖ = 1) :
    IsCentralConfigWith (fun _ : Fin 3 ↦ (1 : ℝ)) ![-v, 0, v] (5 / 4) := by
  set m : Fin 3 → ℝ := fun _ ↦ 1; set q : Fin 3 → E := ![-v, 0, v]
  have hq0 : q 0 = -v := rfl; have hq1 : q 1 = 0 := rfl; have hq2 : q 2 = v := rfl
  have hv0 : v ≠ 0 := fun h ↦ zero_ne_one (by rwa [h, norm_zero] at hv)
  have hnegv : -v ≠ 0 := neg_ne_zero.mpr hv0
  have h2v : -v ≠ v := fun h ↦ hv0 ((smul_eq_zero.mp (show (2 : ℝ) • v = 0 by
    calc (2 : ℝ) • v = v - -v := by module
      _ = 0 := sub_eq_zero.mpr h.symm)).resolve_left two_ne_zero)
  have hcf : IsCollisionFree q := by
    rw [isCollisionFree_iff]; intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [q] at hab ⊢
    all_goals first
      | exact absurd rfl hab | exact hnegv | exact hnegv.symm
      | exact hv0 | exact hv0.symm | exact h2v | exact h2v.symm
  have hbary : barycenter m q = 0 := by
    rw [barycenter_def, Fin.sum_univ_three, hq0, hq1, hq2]; simp [m]
  have hn01 : ‖q 0 - q 1‖ = 1 := by rw [hq0, hq1, sub_zero, norm_neg, hv]
  have hn10 : ‖q 1 - q 0‖ = 1 := by rw [norm_sub_rev, hn01]
  have hn12 : ‖q 1 - q 2‖ = 1 := by rw [hq1, hq2, zero_sub, norm_neg, hv]
  have hn21 : ‖q 2 - q 1‖ = 1 := by rw [norm_sub_rev, hn12]
  have hn02 : ‖q 0 - q 2‖ = 2 := by
    rw [show q 0 - q 2 = -((2 : ℝ) • v) by rw [hq0, hq2]; module, norm_neg, norm_smul,
      Real.norm_of_nonneg zero_le_two, hv, mul_one]
  have hn20 : ‖q 2 - q 0‖ = 2 := by rw [norm_sub_rev, hn02]
  refine isCentralConfigWith_iff.mpr
    ⟨hcf, Fin.forall_fin_succ.mpr ⟨?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩⟩
  · rw [newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_three, hn01, hn02, hbary, sub_self,
      smul_zero, zero_add, sub_zero, hq0, hq1, hq2]
    change ((1 : ℝ) / 1 ^ 3) • (0 - -v) + ((1 : ℝ) / 2 ^ 3) • (v - -v) + (5 / 4 : ℝ) • -v = 0
    module
  · dsimp only [Fin.succ_zero_eq_one]
    rw [newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_three, hn10, hn12, hbary, sub_self,
      smul_zero, add_zero, sub_zero, hq0, hq1, hq2]
    change ((1 : ℝ) / 1 ^ 3) • (-v - 0) + ((1 : ℝ) / 1 ^ 3) • (v - 0) + (5 / 4 : ℝ) • (0 : E) = 0
    module
  · dsimp only [Fin.succ_one_eq_two]
    rw [newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_three, hn20, hn21, hbary, sub_self,
      smul_zero, add_zero, sub_zero, hq0, hq1, hq2]
    change ((1 : ℝ) / 2 ^ 3) • (-v - v) + ((1 : ℝ) / 1 ^ 3) • (0 - v) + (5 / 4 : ℝ) • v = 0
    module

/-- **Closed-form two-body Moulton configuration** for equal masses `m = (μ, μ)` (`μ > 0`) and
multiplier `lam > 0`: `moultonConfig (fun _ : Fin 2 ↦ μ) lam = ![-r, r]` where
`r = (μ / (4 * lam)) ^ (1 / 3)`. -/
theorem moultonConfig_const_fin_two {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    moultonConfig (fun _ : Fin 2 ↦ μ) lam =
      ![-((μ / (4 * lam)) ^ ((1 : ℝ) / 3)), (μ / (4 * lam)) ^ ((1 : ℝ) / 3)] := by
  symm; rw [eq_moultonConfig_iff (by norm_num : 2 ≤ 2) (fun _ ↦ hμ) hlam]
  set r : ℝ := (μ / (4 * lam)) ^ ((1 : ℝ) / 3)
  have hfrac : 0 < μ / (4 * lam) := div_pos hμ (by positivity)
  have hr : 0 < r := Real.rpow_pos_of_pos hfrac _
  have hrcube : r ^ 3 * (μ⁻¹ * lam) = 1 / 4 := by
    rw [rpow_one_third_cube hfrac.le]; field_simp [hμ.ne', hlam.ne']
  have hsmul_q : ![-r, r] = r • ![-(1 : ℝ), (1 : ℝ)] := by ext i; fin_cases i <;> simp
  have hsmul_m : (fun _ : Fin 2 ↦ μ) = μ • fun _ : Fin 2 ↦ (1 : ℝ) := by ext i; simp
  refine ⟨?_, by rw [barycenter_def, Fin.sum_univ_two]; simp, ?_⟩
  · rw [hsmul_q]; refine fun a b hab ↦ mul_lt_mul_of_pos_left ?_ hr
    fin_cases a <;> fin_cases b <;> simp_all
  · rw [hsmul_m, hsmul_q, isCentralConfigWith_smul_mass_iff hμ.ne',
      isCentralConfigWith_smul_iff hr, hrcube]
    exact isCentralConfigWith_pair_neg_self (by simp : ‖(1 : ℝ)‖ = 1)

/-- **Closed-form normalized two-body Moulton configuration** on the unit inertia sphere for equal
masses `m = (μ, μ)` (`μ > 0`): `![-(1 / √(2 μ)), 1 / √(2 μ)]`. -/
theorem moultonSphereConfig_const_fin_two {μ : ℝ} (hμ : 0 < μ) :
    moultonSphereConfig (fun _ : Fin 2 ↦ μ) =
      ![-(1 / Real.sqrt (2 * μ)), 1 / Real.sqrt (2 * μ)] := by
  have h2μ : 0 < 2 * μ := by positivity
  rw [moultonSphereConfig_def, moultonConfig_const_fin_two hμ zero_lt_one]
  set r : ℝ := (μ / (4 * 1)) ^ ((1 : ℝ) / 3)
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hμ (by positivity)) _
  have hnorm : massNorm (fun _ : Fin 2 ↦ μ) ![-r, r] = Real.sqrt (2 * μ) * r := by
    rw [massNorm_def, massNormSq_eq_sum, Fin.sum_univ_two]
    have hsq : μ * ‖![-r, r] 0‖ ^ 2 + μ * ‖![-r, r] 1‖ ^ 2 = (2 * μ) * r ^ 2 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_neg,
        Real.norm_of_nonneg hr.le]; ring
    rw [hsq, Real.sqrt_mul h2μ.le, Real.sqrt_sq hr.le]
  rw [hnorm]; ext i
  fin_cases i <;> dsimp <;> field_simp [(Real.sqrt_pos.mpr h2μ).ne', hr.ne']

/-- **Closed-form Euler–Moulton three-body configuration** for equal masses `m = (μ, μ, μ)`
(`μ > 0`) and multiplier `lam > 0`: `moultonConfig (fun _ : Fin 3 ↦ μ) lam = ![-d, 0, d]` where
`d = (5 * μ / (4 * lam)) ^ (1 / 3)`. -/
theorem moultonConfig_const_fin_three {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    moultonConfig (fun _ : Fin 3 ↦ μ) lam =
      ![-((5 * μ / (4 * lam)) ^ ((1 : ℝ) / 3)), 0, (5 * μ / (4 * lam)) ^ ((1 : ℝ) / 3)] := by
  symm; rw [eq_moultonConfig_iff (by norm_num : 2 ≤ 3) (fun _ ↦ hμ) hlam]
  set d : ℝ := (5 * μ / (4 * lam)) ^ ((1 : ℝ) / 3)
  have hfrac : 0 < 5 * μ / (4 * lam) := div_pos (by positivity) (by positivity)
  have hd : 0 < d := Real.rpow_pos_of_pos hfrac _
  have hdcube : d ^ 3 * (μ⁻¹ * lam) = 5 / 4 := by
    rw [rpow_one_third_cube hfrac.le]; field_simp [hμ.ne', hlam.ne']
  have hsmul_q : ![-d, 0, d] = d • ![-(1 : ℝ), 0, (1 : ℝ)] := by ext i; fin_cases i <;> simp
  have hsmul_m : (fun _ : Fin 3 ↦ μ) = μ • fun _ : Fin 3 ↦ (1 : ℝ) := by ext i; simp
  refine ⟨?_, by rw [barycenter_def, Fin.sum_univ_three]; simp, ?_⟩
  · rw [hsmul_q]; refine fun a b hab ↦ mul_lt_mul_of_pos_left ?_ hd
    fin_cases a <;> fin_cases b <;> simp_all
  · rw [hsmul_m, hsmul_q, isCentralConfigWith_smul_mass_iff hμ.ne',
      isCentralConfigWith_smul_iff hd, hdcube]
    exact isCentralConfigWith_triple_neg_zero_self (by simp : ‖(1 : ℝ)‖ = 1)

/-- **Closed-form normalized Euler–Moulton three-body configuration** on the unit inertia sphere
for equal masses `m = (μ, μ, μ)` (`μ > 0`): `![-(1 / √(2 μ)), 0, 1 / √(2 μ)]`. -/
theorem moultonSphereConfig_const_fin_three {μ : ℝ} (hμ : 0 < μ) :
    moultonSphereConfig (fun _ : Fin 3 ↦ μ) =
      ![-(1 / Real.sqrt (2 * μ)), 0, 1 / Real.sqrt (2 * μ)] := by
  have h2μ : 0 < 2 * μ := by positivity
  rw [moultonSphereConfig_def, moultonConfig_const_fin_three hμ zero_lt_one]
  set d : ℝ := (5 * μ / (4 * 1)) ^ ((1 : ℝ) / 3)
  have hd : 0 < d := Real.rpow_pos_of_pos (div_pos (by positivity) (by positivity)) _
  have hnorm : massNorm (fun _ : Fin 3 ↦ μ) ![-d, 0, d] = Real.sqrt (2 * μ) * d := by
    rw [massNorm_def, massNormSq_eq_sum, Fin.sum_univ_three]
    have hsq : μ * ‖![-d, 0, d] 0‖ ^ 2 + μ * ‖![-d, 0, d] 1‖ ^ 2 + μ * ‖![-d, 0, d] 2‖ ^ 2 =
        (2 * μ) * d ^ 2 := by
      have h0 : ![-d, 0, d] 0 = -d := rfl; have h1 : ![-d, 0, d] 1 = 0 := rfl
      have h2 : ![-d, 0, d] 2 = d := rfl
      rw [h0, h1, h2, norm_neg, norm_zero, Real.norm_of_nonneg hd.le]; ring
    rw [hsq, Real.sqrt_mul h2μ.le, Real.sqrt_sq hd.le]
  rw [hnorm]; ext i
  fin_cases i <;> dsimp <;> field_simp [(Real.sqrt_pos.mpr h2μ).ne', hd.ne']; ring

end Benchmarks

end Dynamics
