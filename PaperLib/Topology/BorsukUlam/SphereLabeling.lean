module

public import PaperLib.Topology.BorsukUlam.WindingDegree
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Cubical-to-Sphere Projections, Ky Fan Sphere Labels, and Alternating Chains

This module develops the continuous, combinatorial, and $\mathbb{Z}/2\mathbb{Z}$-chain ingredients
underlying the general-dimension Borsuk–Ulam theorem:

1. Clamping retractions (`AntipodalSphere.clampOne`), cubical boundary vanishing factors
   (`AntipodalSphere.cubeBoundaryFactor`), and recursive cubical-to-sphere maps
   $\mathbb{R}^k \to S^k$ (`AntipodalSphere.cubeToSphereVec`, `AntipodalSphere.cubeToSphere`)
   intertwining antipodal negation on $\partial([-1, 1]^k)$.
2. Discrete Ky Fan–Tucker coordinate-sign labels
   $(c, s) \in \mathrm{Fin}\ n \times \mathrm{Bool}$ on $S^{n-1}$
   (`AntipodalSphere.sphereLabelCoord`, `AntipodalSphere.sphereLabelSign`,
   `AntipodalSphere.sphereLabel`), antipodal sign negation, and Euclidean metric separation of
   complementary labels at distance $< 1 / n$.
3. $\mathbb{Z}/2\mathbb{Z}$-valued alternating-chain detectors (`AntipodalSphere.isBoolAlt`,
   `AntipodalSphere.boolAltZMod2`, `AntipodalSphere.labelAltZMod2`), permutation invariance,
   pigeonhole vanishing, and the Ky Fan–Tucker simplicial facet identity
   (`AntipodalSphere.labelAltZMod2_add_not`).

## Main declarations

* `AntipodalSphere.clampOne`, `AntipodalSphere.cubeBoundaryFactor`,
  `AntipodalSphere.cubeToSphereVec`, and `AntipodalSphere.cubeToSphere`: clamping retraction,
  cubical boundary vanishing factor, and recursive continuous maps $\mathbb{R}^k \to S^k$.
* `AntipodalSphere.sphereLabelCoord`, `AntipodalSphere.sphereLabelSign`,
  `AntipodalSphere.sphereLabel`, and `AntipodalSphere.sphereLabelSign_eq_of_norm_sub_lt`: discrete
  Ky Fan–Tucker label on $S^{n-1}$ and Euclidean metric separation of complementary labels.
* `AntipodalSphere.isBoolAlt`, `AntipodalSphere.boolAltZMod2`, `AntipodalSphere.labelAltZMod2`, and
  `AntipodalSphere.labelAltZMod2_add_not`: $\mathbb{Z}/2\mathbb{Z}$ alternating-chain detector and
  its simplicial facet identity.
-/

@[expose] public section

section CubicalSphereProjection

namespace AntipodalSphere

/-- `AntipodalSphere.clampOne` is the clamping map $\tau(t) = \max(-1, \min(1, t))$ retracting
$\mathbb{R}$ onto $[-1, 1]$. -/
def clampOne (t : ℝ) : ℝ :=
  max (-1) (min 1 t)

lemma clampOne_def (t : ℝ) : clampOne t = max (-1) (min 1 t) := rfl

/-- The clamping retraction `clampOne : ℝ → ℝ` is continuous. -/
lemma continuous_clampOne : Continuous clampOne :=
  continuous_const.max (continuous_const.min continuous_id)

/-- The clamping retraction `AntipodalSphere.clampOne` is odd: `clampOne (-t) = -clampOne t`. -/
@[simp, grind =]
lemma clampOne_neg (t : ℝ) : clampOne (-t) = -clampOne t := by
  simp only [clampOne, max_def, min_def]
  split_ifs <;> linarith

/-- On the unit interval `[-1, 1]`, `AntipodalSphere.clampOne` restricts to the identity. -/
lemma clampOne_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (-1) 1) : clampOne t = t := by
  rcases ht with ⟨ht1, ht2⟩
  simp only [clampOne, min_eq_right ht2, max_eq_right ht1]

/-- At `t = 1`, `clampOne 1 = 1`. -/
@[simp, grind =]
lemma clampOne_one : clampOne 1 = 1 :=
  clampOne_of_mem_Icc ⟨by norm_num, le_rfl⟩

/-- `cubeBoundaryFactor k` is the product boundary factor
$\phi_k(u) = \prod_{i : \mathrm{Fin}\ k} (1 - \tau(u_i)^2)$ vanishing on $\partial([-1, 1]^k)$. -/
noncomputable def cubeBoundaryFactor (k : ℕ) (u : Fin k → ℝ) : ℝ :=
  ∏ i : Fin k, (1 - clampOne (u i) ^ 2)

lemma cubeBoundaryFactor_def (k : ℕ) (u : Fin k → ℝ) :
    cubeBoundaryFactor k u = ∏ i : Fin k, (1 - clampOne (u i) ^ 2) := rfl

/-- In dimension `0`, `cubeBoundaryFactor 0 u` is the empty product `1`. -/
@[simp, grind =]
lemma cubeBoundaryFactor_zero (u : Fin 0 → ℝ) : cubeBoundaryFactor 0 u = 1 := by
  simp [cubeBoundaryFactor]

/-- For every `k : ℕ`, `cubeBoundaryFactor k` is continuous. -/
lemma continuous_cubeBoundaryFactor (k : ℕ) : Continuous (cubeBoundaryFactor k) :=
  continuous_finsetProd _ fun i _ ↦
    continuous_const.sub ((continuous_clampOne.comp (continuous_apply i)).pow 2)

/-- `cubeBoundaryFactor k` is even: `cubeBoundaryFactor k (-u) = cubeBoundaryFactor k u`. -/
@[simp, grind =]
lemma cubeBoundaryFactor_neg (k : ℕ) (u : Fin k → ℝ) :
    cubeBoundaryFactor k (-u) = cubeBoundaryFactor k u := by
  simp [cubeBoundaryFactor]

/-- `cubeBoundaryFactor (k + 1) u` factors into `cubeBoundaryFactor k (Fin.init u)` times
`1 - clampOne (u (Fin.last k)) ^ 2`. -/
lemma cubeBoundaryFactor_succ (k : ℕ) (u : Fin (k + 1) → ℝ) :
    cubeBoundaryFactor (k + 1) u =
      cubeBoundaryFactor k (Fin.init u) * (1 - clampOne (u (Fin.last k)) ^ 2) :=
  Fin.prod_univ_castSucc fun i ↦ 1 - clampOne (u i) ^ 2

/-- Whenever `clampOne (u i) ^ 2 = 1` for some `i : Fin k`, `cubeBoundaryFactor k u = 0`. -/
lemma cubeBoundaryFactor_eq_zero_of_sq_eq_one {k : ℕ} {u : Fin k → ℝ} (i : Fin k)
    (hi : clampOne (u i) ^ 2 = 1) : cubeBoundaryFactor k u = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (by linarith)

/-- `cubeToSphereVec k` is the unnormalized recursive map
$W_k : \mathbb{R}^k \to \mathbb{R}^{k+1} \setminus \{0\}$ sending the cube $[-1, 1]^k$ into
$\mathbb{R}^{k+1} \setminus \{0\}$ with $W_k(-u) = -W_k(u)$ on $\partial([-1, 1]^k)$. -/
noncomputable def cubeToSphereVec : (k : ℕ) → (Fin k → ℝ) → EuclideanSpace ℝ (Fin (k + 1))
  | 0, _ => (AntipodalSphere.northPole 0).val
  | k + 1, u =>
    let u' := Fin.init u
    let t := clampOne (u (Fin.last k))
    AntipodalSphere.euclideanCons
      (cubeBoundaryFactor (k + 1) u)
      (((1 + t) / 2) • cubeToSphereVec k u' - ((1 - t) / 2) • cubeToSphereVec k (-u'))

/-- In dimension `0`, `cubeToSphereVec 0 u` is `(AntipodalSphere.northPole 0).1`. -/
@[simp, grind =]
lemma cubeToSphereVec_zero (u : Fin 0 → ℝ) :
    cubeToSphereVec 0 u = (AntipodalSphere.northPole 0).val := rfl

/-- Recursive step formula for `cubeToSphereVec (k + 1) u`. -/
lemma cubeToSphereVec_succ (k : ℕ) (u : Fin (k + 1) → ℝ) :
    cubeToSphereVec (k + 1) u =
      AntipodalSphere.euclideanCons (cubeBoundaryFactor (k + 1) u)
        (((1 + clampOne (u (Fin.last k))) / 2) • cubeToSphereVec k (Fin.init u) -
          ((1 - clampOne (u (Fin.last k))) / 2) • cubeToSphereVec k (-Fin.init u)) := rfl

/-- For every `k : ℕ`, `cubeToSphereVec k` is continuous. -/
lemma continuous_cubeToSphereVec : ∀ k : ℕ, Continuous (cubeToSphereVec k)
  | 0 => continuous_const
  | k + 1 => by
    have hinit : Continuous (fun u : Fin (k + 1) → ℝ ↦ Fin.init u) :=
      continuous_pi fun i ↦ continuous_apply i.castSucc
    have ht : Continuous (fun u : Fin (k + 1) → ℝ ↦ clampOne (u (Fin.last k))) :=
      continuous_clampOne.comp (continuous_apply (Fin.last k))
    exact AntipodalSphere.continuous_euclideanCons (continuous_cubeBoundaryFactor (k + 1))
      ((((continuous_const.add ht).div_const 2).smul
          ((continuous_cubeToSphereVec k).comp hinit)).sub
        (((continuous_const.sub ht).div_const 2).smul
          ((continuous_cubeToSphereVec k).comp hinit.neg)))

/-- Whenever `cubeBoundaryFactor k u = 0`, `cubeToSphereVec k` is odd at `u`:
`cubeToSphereVec k (-u) = -cubeToSphereVec k u`. -/
lemma cubeToSphereVec_neg_of_cubeBoundaryFactor_eq_zero {k : ℕ} {u : Fin k → ℝ}
    (hu : cubeBoundaryFactor k u = 0) :
    cubeToSphereVec k (-u) = -cubeToSphereVec k u := by
  cases k with
  | zero => simp at hu
  | succ k =>
    have hinit : Fin.init (-u) = -Fin.init u := rfl
    ext i
    refine Fin.cases (by simp [cubeToSphereVec, hu]) (fun j ↦ ?_) i
    simp only [cubeToSphereVec, hinit, Pi.neg_apply, clampOne_neg, neg_neg,
      AntipodalSphere.euclideanCons_succ, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring

/-- Whenever `cubeBoundaryFactor k (Fin.init u) = 0`, `cubeToSphereVec (k + 1) u` prepends `0` to
`cubeToSphereVec k (Fin.init u)`. -/
lemma cubeToSphereVec_of_init_cubeBoundaryFactor_eq_zero {k : ℕ} {u : Fin (k + 1) → ℝ}
    (hu' : cubeBoundaryFactor k (Fin.init u) = 0) :
    cubeToSphereVec (k + 1) u =
      AntipodalSphere.euclideanCons 0 (cubeToSphereVec k (Fin.init u)) := by
  have hu : cubeBoundaryFactor (k + 1) u = 0 := by rw [cubeBoundaryFactor_succ, hu', zero_mul]
  have hneg := cubeToSphereVec_neg_of_cubeBoundaryFactor_eq_zero hu'
  ext i
  refine Fin.cases (by simp [cubeToSphereVec, hu]) (fun j ↦ ?_) i
  simp only [cubeToSphereVec, hneg, AntipodalSphere.euclideanCons_succ, PiLp.sub_apply,
    PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  ring

/-- On the top face `Fin.snoc u' 1`, `cubeToSphereVec (k + 1)` prepends `0` to
`cubeToSphereVec k u'`. -/
@[simp, grind =]
lemma cubeToSphereVec_snoc_one (k : ℕ) (u' : Fin k → ℝ) :
    cubeToSphereVec (k + 1) (Fin.snoc u' 1) =
      AntipodalSphere.euclideanCons 0 (cubeToSphereVec k u') := by
  have hbf : cubeBoundaryFactor (k + 1) (Fin.snoc u' 1) = 0 := by
    rw [cubeBoundaryFactor_succ]; simp
  ext i
  refine Fin.cases (by simp [cubeToSphereVec, hbf]) (fun j ↦ ?_) i
  simp [cubeToSphereVec, Fin.init_snoc]

/-- On the bottom face `Fin.snoc u' (-1)`, `cubeToSphereVec (k + 1)` equals the negation of
`AntipodalSphere.euclideanCons 0 (cubeToSphereVec k (-u'))`. -/
@[simp, grind =]
lemma cubeToSphereVec_snoc_neg_one (k : ℕ) (u' : Fin k → ℝ) :
    cubeToSphereVec (k + 1) (Fin.snoc u' (-1)) =
      -AntipodalSphere.euclideanCons 0 (cubeToSphereVec k (-u')) := by
  have hbf : cubeBoundaryFactor (k + 1) (Fin.snoc u' (-1)) = 0 := by
    rw [cubeBoundaryFactor_succ]; simp
  ext i
  refine Fin.cases (by simp [cubeToSphereVec, hbf]) (fun j ↦ ?_) i
  simp [cubeToSphereVec, Fin.init_snoc]

/-- For every `k : ℕ` and `u : Fin k → ℝ`, `cubeToSphereVec k u` is non-zero. -/
lemma cubeToSphereVec_ne_zero : ∀ (k : ℕ) (u : Fin k → ℝ), cubeToSphereVec k u ≠ 0
  | 0, u, h0 => by
    have h1 : cubeToSphereVec 0 u 0 = 0 := by rw [h0]; rfl
    simp at h1
  | k + 1, u, h0 => by
    have hhead : cubeBoundaryFactor (k + 1) u = 0 := by
      have h1 : cubeToSphereVec (k + 1) u 0 = 0 := by rw [h0]; rfl
      simpa [cubeToSphereVec] using h1
    rw [cubeBoundaryFactor_succ, mul_eq_zero] at hhead
    rcases hhead with hu' | ht
    · have htail : AntipodalSphere.euclideanTail (cubeToSphereVec (k + 1) u) =
          cubeToSphereVec k (Fin.init u) := by
        rw [cubeToSphereVec_of_init_cubeBoundaryFactor_eq_zero hu']; ext i; rfl
      rw [h0] at htail
      exact cubeToSphereVec_ne_zero k (Fin.init u) htail.symm
    · rcases sq_eq_one_iff.mp (by linarith : clampOne (u (Fin.last k)) ^ 2 = 1) with ht1 | ht1
      · have htail : AntipodalSphere.euclideanTail (cubeToSphereVec (k + 1) u) =
            cubeToSphereVec k (Fin.init u) := by ext i; simp [cubeToSphereVec, ht1]
        rw [h0] at htail
        exact cubeToSphereVec_ne_zero k (Fin.init u) htail.symm
      · have htail : AntipodalSphere.euclideanTail (cubeToSphereVec (k + 1) u) =
            -cubeToSphereVec k (-Fin.init u) := by ext i; simp [cubeToSphereVec, ht1]
        rw [h0] at htail
        exact cubeToSphereVec_ne_zero k (-Fin.init u) (neg_eq_zero.mp htail.symm)

/-- Prepending `0` at the head coordinate via `AntipodalSphere.euclideanCons` preserves the
Euclidean norm. -/
@[simp, grind =]
lemma norm_euclideanCons_zero {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    ‖AntipodalSphere.euclideanCons 0 v‖ = ‖v‖ := by
  have hsq : ‖AntipodalSphere.euclideanCons 0 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      AntipodalSphere.sum_sq_euclideanCons]
    ring
  nlinarith [norm_nonneg (AntipodalSphere.euclideanCons 0 v), norm_nonneg v]

/-- `cubeToSphere k` is the normalized recursive map $\Psi_k : \mathbb{R}^k \to S^k$
(`AntipodalSphere (k + 1)`) obtained by radially normalizing `cubeToSphereVec k u`. -/
noncomputable def cubeToSphere (k : ℕ) (u : Fin k → ℝ) : AntipodalSphere (k + 1) :=
  ⟨‖cubeToSphereVec k u‖⁻¹ • cubeToSphereVec k u, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (cubeToSphereVec_ne_zero k u))]⟩

/-- Ambient Euclidean vector of `cubeToSphere k u`. -/
@[simp, grind =]
lemma val_cubeToSphere (k : ℕ) (u : Fin k → ℝ) :
    (cubeToSphere k u).val = ‖cubeToSphereVec k u‖⁻¹ • cubeToSphereVec k u := rfl

/-- In dimension `0`, `cubeToSphere 0 u` is `AntipodalSphere.northPole 0`. -/
@[simp, grind =]
lemma cubeToSphere_zero (u : Fin 0 → ℝ) : cubeToSphere 0 u = AntipodalSphere.northPole 0 := by
  apply AntipodalSphere.ext
  intro i
  simp [cubeToSphere, mem_sphere_zero_iff_norm.mp (AntipodalSphere.northPole 0).property]

/-- For every `k : ℕ`, the normalized cubical-to-sphere map `cubeToSphere k` is continuous. -/
lemma continuous_cubeToSphere (k : ℕ) : Continuous (cubeToSphere k) :=
  Continuous.subtype_mk (((continuous_cubeToSphereVec k).norm.inv₀
    (fun u ↦ norm_ne_zero_iff.mpr (cubeToSphereVec_ne_zero k u))).smul
    (continuous_cubeToSphereVec k)) _

private lemma cubeToSphere_eq_sphereInlFun_of_vec_eq {k : ℕ} {u : Fin (k + 1) → ℝ}
    {u' : Fin k → ℝ}
    (h : cubeToSphereVec (k + 1) u = AntipodalSphere.euclideanCons 0 (cubeToSphereVec k u')) :
    cubeToSphere (k + 1) u = AntipodalSphere.sphereInlFun (k + 1) (cubeToSphere k u') := by
  apply AntipodalSphere.ext
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [AntipodalSphere.sphereInlFun_zero]; simp [cubeToSphere, h]
  · rw [AntipodalSphere.sphereInlFun_succ]; simp [cubeToSphere, h]

/-- Whenever `cubeBoundaryFactor k (Fin.init u) = 0`, `cubeToSphere (k + 1) u` factors through
the equatorial inclusion `AntipodalSphere.sphereInlFun (k + 1)` applied to
`cubeToSphere k (Fin.init u)`. -/
lemma cubeToSphere_of_init_cubeBoundaryFactor_eq_zero {k : ℕ} {u : Fin (k + 1) → ℝ}
    (hu' : cubeBoundaryFactor k (Fin.init u) = 0) :
    cubeToSphere (k + 1) u =
      AntipodalSphere.sphereInlFun (k + 1) (cubeToSphere k (Fin.init u)) :=
  cubeToSphere_eq_sphereInlFun_of_vec_eq (cubeToSphereVec_of_init_cubeBoundaryFactor_eq_zero hu')

/-- On the top face `Fin.snoc u' 1`, `cubeToSphere (k + 1)` equals the equatorial inclusion
`AntipodalSphere.sphereInlFun (k + 1) (cubeToSphere k u')`. -/
@[simp, grind =]
lemma cubeToSphere_snoc_one (k : ℕ) (u' : Fin k → ℝ) :
    cubeToSphere (k + 1) (Fin.snoc u' 1) =
      AntipodalSphere.sphereInlFun (k + 1) (cubeToSphere k u') :=
  cubeToSphere_eq_sphereInlFun_of_vec_eq (cubeToSphereVec_snoc_one k u')

/-- On the bottom face `Fin.snoc u' (-1)`, `cubeToSphere (k + 1)` equals the antipode of
`AntipodalSphere.sphereInlFun (k + 1) (cubeToSphere k (-u'))`. -/
@[simp, grind =]
lemma cubeToSphere_snoc_neg_one (k : ℕ) (u' : Fin k → ℝ) :
    cubeToSphere (k + 1) (Fin.snoc u' (-1)) =
      Multiplicative.ofAdd (1 : ZMod 2) •
        AntipodalSphere.sphereInlFun (k + 1) (cubeToSphere k (-u')) := by
  apply AntipodalSphere.ext
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [AntipodalSphere.val_smul_apply, AntipodalSphere.sphereInlFun_zero]
    simp [cubeToSphere]
  · rw [AntipodalSphere.val_smul_apply, AntipodalSphere.sphereInlFun_succ]
    simp [cubeToSphere]

end AntipodalSphere

end CubicalSphereProjection

section KyFanSphereLabeling

namespace AntipodalSphere

/-- For any positive dimension `n` and unit vector `y : AntipodalSphere n`, at least one coordinate
`c : Fin n` satisfies `1 ≤ (n : ℝ) * (y.1 c) ^ 2`. -/
lemma nonempty_filter_one_le_mul_sq {n : ℕ} (hn : 0 < n) (y : AntipodalSphere n) :
    (Finset.univ.filter (fun c : Fin n ↦ 1 ≤ (n : ℝ) * (y.val c) ^ 2)).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
  have hsum : ∑ c : Fin n, (n : ℝ) * (y.val c) ^ 2 < ∑ _ : Fin n, (1 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun c _ ↦ not_le.mp (hemp (Finset.mem_univ c)))
  rw [← Finset.mul_sum, AntipodalSphere.sum_sq_val, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  exact lt_irrefl _ hsum

/-- `sphereLabelCoord hn y` is the least coordinate `c : Fin n` satisfying
`1 ≤ (n : ℝ) * (y.1 c) ^ 2` for `y : AntipodalSphere n`. -/
noncomputable def sphereLabelCoord {n : ℕ} (hn : 0 < n) (y : AntipodalSphere n) : Fin n :=
  (Finset.univ.filter (fun c : Fin n ↦ 1 ≤ (n : ℝ) * (y.val c) ^ 2)).min'
    (nonempty_filter_one_le_mul_sq hn y)

lemma sphereLabelCoord_def {n : ℕ} (hn : 0 < n) (y : AntipodalSphere n) :
    sphereLabelCoord hn y =
      (Finset.univ.filter (fun c : Fin n ↦ 1 ≤ (n : ℝ) * (y.val c) ^ 2)).min'
        (nonempty_filter_one_le_mul_sq hn y) := rfl

/-- At `c = sphereLabelCoord hn y`, the squared coordinate satisfies `1 ≤ (n : ℝ) * (y.1 c) ^ 2`. -/
lemma one_le_mul_sq_sphereLabelCoord {n : ℕ} (hn : 0 < n) (y : AntipodalSphere n) :
    1 ≤ (Nat.cast n : ℝ) * (y.val (sphereLabelCoord hn y)) ^ 2 :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (nonempty_filter_one_le_mul_sq hn y))).2

/-- For every `y : AntipodalSphere n` (`0 < n`), the coordinate `y.1 (sphereLabelCoord hn y)` is
non-zero. -/
lemma sphereLabelCoord_apply_ne_zero {n : ℕ} (hn : 0 < n) (y : AntipodalSphere n) :
    y.val (sphereLabelCoord hn y) ≠ 0 := by
  intro h0
  have h1 := one_le_mul_sq_sphereLabelCoord hn y
  rw [h0] at h1
  norm_num at h1

/-- `sphereLabelSign hn y` is the boolean sign `decide (0 ≤ y.1 (sphereLabelCoord hn y))` at the
distinguished coordinate. -/
noncomputable def sphereLabelSign {n : ℕ} (hn : 0 < n) (y : AntipodalSphere n) : Bool :=
  decide (0 ≤ y.val (sphereLabelCoord hn y))

lemma sphereLabelSign_def {n : ℕ} (hn : 0 < n) (y : AntipodalSphere n) :
    sphereLabelSign hn y = decide (0 ≤ y.val (sphereLabelCoord hn y)) := rfl

/-- `sphereLabel hn y` is the discrete Ky Fan–Tucker label
`(sphereLabelCoord hn y, sphereLabelSign hn y) ∈ Fin n × Bool` of a point
`y : AntipodalSphere n`. -/
noncomputable def sphereLabel {n : ℕ} (hn : 0 < n) (y : AntipodalSphere n) : Fin n × Bool :=
  (sphereLabelCoord hn y, sphereLabelSign hn y)

lemma sphereLabel_def {n : ℕ} (hn : 0 < n) (y : AntipodalSphere n) :
    sphereLabel hn y = (sphereLabelCoord hn y, sphereLabelSign hn y) := rfl

/-- The first component of `sphereLabel hn y` is `sphereLabelCoord hn y`. -/
@[simp, grind =]
lemma sphereLabel_fst {n : ℕ} (hn : 0 < n) (y : AntipodalSphere n) :
    (sphereLabel hn y).1 = sphereLabelCoord hn y := rfl

/-- The second component of `sphereLabel hn y` is `sphereLabelSign hn y`. -/
@[simp, grind =]
lemma sphereLabel_snd {n : ℕ} (hn : 0 < n) (y : AntipodalSphere n) :
    (sphereLabel hn y).2 = sphereLabelSign hn y := rfl

/-- Acting on `y : AntipodalSphere n` by the antipodal generator preserves `sphereLabelCoord hn`. -/
@[simp, grind =]
lemma sphereLabelCoord_gen_smul {n : ℕ} (hn : 0 < n) (y : AntipodalSphere n) :
    sphereLabelCoord hn (Multiplicative.ofAdd (1 : ZMod 2) • y) = sphereLabelCoord hn y := by
  unfold sphereLabelCoord; congr 1; ext c; simp

/-- Acting on `y : AntipodalSphere n` by the antipodal generator negates `sphereLabelSign hn`. -/
@[simp, grind =]
lemma sphereLabelSign_gen_smul {n : ℕ} (hn : 0 < n) (y : AntipodalSphere n) :
    sphereLabelSign hn (Multiplicative.ofAdd (1 : ZMod 2) • y) = !sphereLabelSign hn y := by
  have hne := sphereLabelCoord_apply_ne_zero hn y
  simp only [sphereLabelSign, sphereLabelCoord_gen_smul, AntipodalSphere.val_smul_apply,
    zmod2Sign_gen, neg_one_mul]
  by_cases hz : 0 ≤ y.val (sphereLabelCoord hn y)
  · have hneg : ¬ (0 ≤ -y.val (sphereLabelCoord hn y)) := fun hle ↦ hne (by linarith)
    simp [hz, hneg]
  · simp [hz, (by linarith : 0 ≤ -y.val (sphereLabelCoord hn y))]

/-- Acting on `y : AntipodalSphere n` by the antipodal generator sends `sphereLabel hn y = (c, s)`
to the complementary label `(c, !s)`. -/
@[simp, grind =]
lemma sphereLabel_gen_smul {n : ℕ} (hn : 0 < n) (y : AntipodalSphere n) :
    sphereLabel hn (Multiplicative.ofAdd (1 : ZMod 2) • y) =
      (sphereLabelCoord hn y, !sphereLabelSign hn y) :=
  Prod.ext (sphereLabelCoord_gen_smul hn y) (sphereLabelSign_gen_smul hn y)

/-- Two points `y₁, y₂ : AntipodalSphere n` with `‖y₁.1 - y₂.1‖ < 1 / n` and the same label
coordinate must have the same label sign (no complementary labels at distance `< 1 / n`). -/
lemma sphereLabelSign_eq_of_norm_sub_lt {n : ℕ} (hn : 0 < n) {y₁ y₂ : AntipodalSphere n}
    (hdist : ‖y₁.val - y₂.val‖ < 1 / (n : ℝ))
    (hcoord : sphereLabelCoord hn y₁ = sphereLabelCoord hn y₂) :
    sphereLabelSign hn y₁ = sphereLabelSign hn y₂ := by
  let c := sphereLabelCoord hn y₁
  have h1 : 1 ≤ (n : ℝ) * (y₁.val c) ^ 2 := one_le_mul_sq_sphereLabelCoord hn y₁
  have h2 : 1 ≤ (n : ℝ) * (y₂.val c) ^ 2 := by
    dsimp [c]; rw [hcoord]; exact one_le_mul_sq_sphereLabelCoord hn y₂
  have hdiff : (y₁.val c - y₂.val c) ^ 2 ≤ ‖y₁.val - y₂.val‖ ^ 2 :=
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (y₁.val i - y₂.val i)) (Finset.mem_univ c)).trans_eq
      (EuclideanSpace.real_norm_sq_eq (y₁.val - y₂.val)).symm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hndist : (n : ℝ) * ‖y₁.val - y₂.val‖ < 1 := (lt_div_iff₀' hn_pos).mp hdist
  have hdist_lt_one : ‖y₁.val - y₂.val‖ < 1 := by nlinarith [norm_nonneg (y₁.val - y₂.val)]
  have hsq_lt : (n : ℝ) * (y₁.val c - y₂.val c) ^ 2 < 1 := by
      nlinarith [norm_nonneg (y₁.val - y₂.val)]
  unfold sphereLabelSign
  rw [← hcoord, decide_eq_decide]
  constructor <;> intro hy
  · by_contra hy2; nlinarith
  · by_contra hy1; nlinarith

end AntipodalSphere

end KyFanSphereLabeling

section AlternatingChainDetector

namespace AntipodalSphere

/-- `isBoolAlt b s` recursively checks whether `s : Fin m → Bool` alternates starting with `b`. -/
def isBoolAlt : {m : ℕ} → Bool → (Fin m → Bool) → Bool
  | 0, _, _ => true
  | _ + 1, b, s => (s 0 == b) && isBoolAlt (!b) (s ∘ Fin.succ)

/-- `boolAltZMod2 b s` is the `ZMod 2`-valued indicator of an alternating boolean sequence
starting with `b`. -/
def boolAltZMod2 {m : ℕ} (b : Bool) (s : Fin m → Bool) : ZMod 2 :=
  if isBoolAlt b s then 1 else 0

lemma boolAltZMod2_def {m : ℕ} (b : Bool) (s : Fin m → Bool) :
    boolAltZMod2 b s = if isBoolAlt b s then 1 else 0 := rfl

/-- On the empty domain `Fin 0`, `isBoolAlt b s` evaluates to `true`. -/
@[simp, grind =]
lemma isBoolAlt_zero (b : Bool) (s : Fin 0 → Bool) : isBoolAlt b s = true := rfl

/-- Recursive unfolding formula for `isBoolAlt` on `Fin (m + 1) → Bool`. -/
@[simp, grind =]
lemma isBoolAlt_succ {m : ℕ} (b : Bool) (s : Fin (m + 1) → Bool) :
    isBoolAlt b s = ((s 0 == b) && isBoolAlt (!b) (s ∘ Fin.succ)) := rfl

/-- Negating every entry of `s : Fin m → Bool` flips the starting bit `b` of
`AntipodalSphere.isBoolAlt`. -/
@[simp]
lemma isBoolAlt_not : ∀ {m : ℕ} (b : Bool) (s : Fin m → Bool),
    isBoolAlt b (fun i ↦ !(s i)) = isBoolAlt (!b) s
  | 0, _, _ => rfl
  | _ + 1, b, s => by
    have h0 : ((!s 0) == b) = (s 0 == !b) := by cases s 0 <;> cases b <;> rfl
    have htail : (fun i ↦ !(s i)) ∘ Fin.succ = fun i ↦ !((s ∘ Fin.succ) i) := rfl
    simp only [isBoolAlt, h0, htail, isBoolAlt_not (!b) (s ∘ Fin.succ), Bool.not_not]

/-- On the empty domain `Fin 0`, `boolAltZMod2 b s` evaluates to `1`. -/
@[simp, grind =]
lemma boolAltZMod2_zero (b : Bool) (s : Fin 0 → Bool) : boolAltZMod2 b s = 1 := rfl

/-- Negating every entry of `s : Fin m → Bool` flips the starting bit `b` of
`AntipodalSphere.boolAltZMod2`. -/
@[simp]
lemma boolAltZMod2_not {m : ℕ} (b : Bool) (s : Fin m → Bool) :
    boolAltZMod2 b (fun i ↦ !(s i)) = boolAltZMod2 (!b) s := by
  simp [boolAltZMod2]

/-- On `Fin (m + 1) → Bool`, `boolAltZMod2 b s` equals `boolAltZMod2 (!b) (s ∘ Fin.succ)` when
`s 0 == b` and `0` otherwise. -/
lemma boolAltZMod2_succ {m : ℕ} (b : Bool) (s : Fin (m + 1) → Bool) :
    boolAltZMod2 b s = if s 0 == b then boolAltZMod2 (!b) (s ∘ Fin.succ) else 0 := by
  unfold boolAltZMod2; rw [isBoolAlt_succ]; cases s 0 == b <;> rfl

/-- For any `s : Fin (m + 1) → Bool`, `boolAltZMod2 b s + boolAltZMod2 (!b) s` equals the sum over
`j : Fin (m + 1)` of `boolAltZMod2 b (s ∘ j.succAbove)` in `ZMod 2`. -/
lemma boolAltZMod2_add_not : ∀ {m : ℕ} (b : Bool) (s : Fin (m + 1) → Bool),
    boolAltZMod2 b s + boolAltZMod2 (!b) s =
      ∑ j : Fin (m + 1), boolAltZMod2 b (s ∘ j.succAbove)
  | 0, b, s => by
    rw [Fin.sum_univ_one]
    rcases Bool.eq_false_or_eq_true (s 0) with h0 | h0 <;>
      cases b <;> simp [boolAltZMod2, h0]
  | m + 1, b, s => by
    rw [Fin.sum_univ_succ, Fin.succAbove_zero]
    have hsucc : ∀ j : Fin (m + 1),
        boolAltZMod2 b (s ∘ j.succ.succAbove) =
          if s 0 == b then boolAltZMod2 (!b) ((s ∘ Fin.succ) ∘ j.succAbove) else 0 := by
      intro j
      have h0 : (s ∘ j.succ.succAbove) 0 = s 0 := rfl
      have htail : (s ∘ j.succ.succAbove) ∘ Fin.succ = (s ∘ Fin.succ) ∘ j.succAbove := by
        ext i; simp [Function.comp]
      rw [boolAltZMod2_succ, h0, htail]
    simp_rw [hsucc]
    by_cases hb : s 0 == b
    · have hb' : (s 0 == !b) = false := by revert hb; cases s 0 <;> cases b <;> decide
      have lhs1 : boolAltZMod2 b s = boolAltZMod2 (!b) (s ∘ Fin.succ) := by
        simp [boolAltZMod2_succ, hb]
      have lhs2 : boolAltZMod2 (!b) s = 0 := by simp [boolAltZMod2_succ, hb']
      simp only [hb, ↓reduceIte, lhs1, lhs2, add_zero]
      have ih := boolAltZMod2_add_not (!b) (s ∘ Fin.succ)
      rw [Bool.not_not] at ih
      rw [← ih, add_left_comm, CharTwo.add_self_eq_zero, add_zero]
    · have lhs1 : boolAltZMod2 b s = 0 := by simp [boolAltZMod2_succ, hb]
      have hb_false : (s 0 == b) = false := Bool.eq_false_iff.mpr hb
      have hb' : (s 0 == !b) = true := by revert hb_false; cases s 0 <;> cases b <;> decide
      have lhs2 : boolAltZMod2 (!b) s = boolAltZMod2 b (s ∘ Fin.succ) := by
        simp [boolAltZMod2_succ, hb']
      simp [hb, lhs1, lhs2]

/-- `labelAltZMod2 b τ` is the `ZMod 2`-valued indicator checking whether a tuple of signed labels
`τ : Fin m → Fin n × Bool` has pairwise distinct coordinates in `Fin n` whose signs, when sorted
in increasing order of coordinate, alternate starting with `b`. -/
def labelAltZMod2 {m n : ℕ} (b : Bool) (τ : Fin m → Fin n × Bool) : ZMod 2 :=
  if Function.Injective (fun i ↦ (τ i).1) then
    boolAltZMod2 b (fun i ↦ (τ (Tuple.sort (fun j ↦ (τ j).1) i)).2)
  else
    0

lemma labelAltZMod2_def {m n : ℕ} (b : Bool) (τ : Fin m → Fin n × Bool) :
    labelAltZMod2 b τ =
      if Function.Injective (fun i ↦ (τ i).1) then
        boolAltZMod2 b (fun i ↦ (τ (Tuple.sort (fun j ↦ (τ j).1) i)).2)
      else
        0 := rfl

/-- Negating the boolean signs in `τ : Fin m → Fin n × Bool` flips the starting bit `b` of
`AntipodalSphere.labelAltZMod2`. -/
@[simp]
lemma labelAltZMod2_not {m n : ℕ} (b : Bool) (τ : Fin m → Fin n × Bool) :
    labelAltZMod2 b (fun i ↦ ((τ i).1, !(τ i).2)) = labelAltZMod2 (!b) τ := by
  unfold labelAltZMod2
  split_ifs with hinj
  · exact boolAltZMod2_not b _
  · rfl

/-- When the first-coordinate map `i ↦ (τ i).1` is not injective, `labelAltZMod2 b τ = 0`. -/
lemma labelAltZMod2_eq_zero_of_not_injective {m n : ℕ} (b : Bool) {τ : Fin m → Fin n × Bool}
    (h : ¬ Function.Injective (fun i ↦ (τ i).1)) : labelAltZMod2 b τ = 0 := by
  simp [labelAltZMod2, h]

/-- When two distinct indices `i₁ ≠ i₂` share the same coordinate `(τ i₁).1 = (τ i₂).1`,
`labelAltZMod2 b τ = 0`. -/
lemma labelAltZMod2_eq_zero_of_apply_eq {m n : ℕ} (b : Bool) {τ : Fin m → Fin n × Bool}
    {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) (heq : (τ i₁).1 = (τ i₂).1) : labelAltZMod2 b τ = 0 :=
  labelAltZMod2_eq_zero_of_not_injective b (fun hinj ↦ hne (hinj heq))

/-- By the Pigeonhole Principle (`n < n + 1`), every tuple `τ : Fin (n + 1) → Fin n × Bool` has
`labelAltZMod2 b τ = 0`. -/
@[simp, grind =]
lemma labelAltZMod2_succ_eq_zero {n : ℕ} (b : Bool) (τ : Fin (n + 1) → Fin n × Bool) :
    labelAltZMod2 b τ = 0 := by
  obtain ⟨i₁, i₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n + 1) ↦ (τ i).1)
    (by simp)
  exact labelAltZMod2_eq_zero_of_apply_eq b hne heq

/-- `labelAltZMod2 b` is invariant under permuting the vertex indices of `τ` by any
`π : Equiv.Perm (Fin m)`. -/
lemma labelAltZMod2_comp_perm {m n : ℕ} (b : Bool) (τ : Fin m → Fin n × Bool)
    (π : Equiv.Perm (Fin m)) : labelAltZMod2 b (τ ∘ π) = labelAltZMod2 b τ := by
  unfold labelAltZMod2
  by_cases hc : Function.Injective (fun i ↦ (τ i).1)
  · have hcπ : Function.Injective (fun i ↦ ((τ ∘ π) i).1) := hc.comp π.injective
    simp only [hcπ, hc, ↓reduceIte]
    let c : Fin m → Fin n := fun i ↦ (τ i).1
    have hsort : (c ∘ π) ∘ Tuple.sort (c ∘ π) = c ∘ Tuple.sort c :=
      Tuple.comp_perm_comp_sort_eq_comp_sort
    have hperm : π ∘ Tuple.sort (c ∘ π) = Tuple.sort c := hc.comp_left hsort
    exact congrArg (boolAltZMod2 b) (funext fun i ↦
      congrArg (fun j ↦ (τ j).2) (congrFun hperm i))
  · have hcπ : ¬ Function.Injective (fun i ↦ ((τ ∘ π) i).1) :=
      fun h ↦ hc fun i j hij ↦ π.symm.injective (h (by simpa using hij))
    simp only [hcπ, hc, ↓reduceIte]

/-- When `i ↦ (τ i).1` is monotone, `labelAltZMod2 b τ` reduces directly to `boolAltZMod2 b` on
`i ↦ (τ i).2` if `i ↦ (τ i).1` is injective and `0` otherwise. -/
lemma labelAltZMod2_of_monotone {m n : ℕ} (b : Bool) {τ : Fin m → Fin n × Bool}
    (hmono : Monotone (fun i ↦ (τ i).1)) :
    labelAltZMod2 b τ =
      if Function.Injective (fun i ↦ (τ i).1) then boolAltZMod2 b (fun i ↦ (τ i).2) else 0 := by
  unfold labelAltZMod2
  rw [Tuple.sort_eq_refl_iff_monotone.mpr hmono]
  rfl

/-- In `ZMod 2`, a sum over a finite set `s` whose summand takes equal values at two distinct
elements `a ≠ b` in `s` and vanishes everywhere else equals `0`. -/
lemma sum_zmod2_eq_zero_of_pair {α : Type*} (s : Finset α) (f : α → ZMod 2)
    {a b : α} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hfab : f a = f b)
    (hother : ∀ x ∈ s, x ≠ a → x ≠ b → f x = 0) : ∑ x ∈ s, f x = 0 := by
  classical
  have hsub : {a, b} ⊆ s := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact Finset.mem_singleton.mp hx ▸ hb
  rw [← Finset.sum_subset hsub (fun x hx hnot ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hother x hx hnot.1 hnot.2), Finset.sum_pair hab, hfab, CharTwo.add_self_eq_zero]

/-- For every permutation `σ : Equiv.Perm (Fin (m + 1))` and index `j : Fin (m + 1)`,
`(σ j).succAbove` differs from `σ ∘ j.succAbove` by precomposition with some
`e : Equiv.Perm (Fin m)`. -/
lemma exists_perm_succAbove_comp {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (j : Fin (m + 1)) :
    ∃ e : Equiv.Perm (Fin m), (σ j).succAbove = (σ ∘ j.succAbove) ∘ e := by
  let ρ : Equiv.Perm (Fin (m + 1)) := (σ j).cycleRange.symm.trans (σ.symm.trans j.cycleRange)
  have hρ0 : ρ 0 = 0 := by simp [ρ]
  let e : Equiv.Perm (Fin m) := (Equiv.Perm.decomposeFin ρ).2
  have hdecomp : Equiv.Perm.decomposeFin.symm (0, e) = ρ := by
    have hp : (Equiv.Perm.decomposeFin ρ).1 = 0 := by
      have h1 := Equiv.Perm.decomposeFin_symm_apply_zero
        (Equiv.Perm.decomposeFin ρ).1 (Equiv.Perm.decomposeFin ρ).2
      rw [Prod.mk.eta, Equiv.symm_apply_apply, hρ0] at h1
      exact h1.symm
    rw [(Prod.ext hp.symm rfl : (0, e) = Equiv.Perm.decomposeFin ρ), Equiv.symm_apply_apply]
  refine ⟨e, ?_⟩
  ext i : 1
  have hi : ρ i.succ = (e i).succ := by
    rw [← hdecomp, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
  simpa [ρ] using congrArg (fun x ↦ σ (j.cycleRange.symm x)) hi

/-- Precomposing a signed label tuple `τ : Fin (m + 1) → Fin n × Bool` with a permutation
`σ : Equiv.Perm (Fin (m + 1))` preserves the facet sum `∑ j, labelAltZMod2 b (τ ∘ j.succAbove)`. -/
lemma sum_labelAltZMod2_succAbove_comp_perm {m n : ℕ} (b : Bool)
    (τ : Fin (m + 1) → Fin n × Bool) (σ : Equiv.Perm (Fin (m + 1))) :
    (∑ j : Fin (m + 1), labelAltZMod2 b (τ ∘ j.succAbove)) =
      ∑ j : Fin (m + 1), labelAltZMod2 b ((τ ∘ σ) ∘ j.succAbove) := by
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨e, he⟩ := exists_perm_succAbove_comp σ j
  have hcomp : τ ∘ (σ j).succAbove = ((τ ∘ σ) ∘ j.succAbove) ∘ e := by rw [he]; rfl
  rw [hcomp, labelAltZMod2_comp_perm]

/-- For a signed label tuple `τ : Fin (m + 1) → Fin n × Bool` with monotone first coordinates and
no complementary label pairs, `labelAltZMod2 b τ + labelAltZMod2 (!b) τ` equals the sum of
`labelAltZMod2 b (τ ∘ j.succAbove)` over `j : Fin (m + 1)`. -/
lemma labelAltZMod2_add_not_of_monotone {m n : ℕ} (b : Bool) {τ : Fin (m + 1) → Fin n × Bool}
    (hmono : Monotone (fun i ↦ (τ i).1))
    (hcomp : ∀ i₁ i₂ : Fin (m + 1), (τ i₁).1 = (τ i₂).1 → (τ i₁).2 = (τ i₂).2) :
    labelAltZMod2 b τ + labelAltZMod2 (!b) τ =
      ∑ j : Fin (m + 1), labelAltZMod2 b (τ ∘ j.succAbove) := by
  by_cases hinj : Function.Injective (fun i ↦ (τ i).1)
  · rw [labelAltZMod2_of_monotone b hmono, labelAltZMod2_of_monotone (!b) hmono]
    simp only [hinj, ↓reduceIte]
    have hfacet : ∀ j : Fin (m + 1), labelAltZMod2 b (τ ∘ j.succAbove) =
        boolAltZMod2 b ((fun i ↦ (τ i).2) ∘ j.succAbove) := fun j ↦ by
      have hm_j : Monotone (fun i ↦ ((τ ∘ j.succAbove) i).1) :=
        hmono.comp (Fin.strictMono_succAbove j).monotone
      have hi_j : Function.Injective (fun i ↦ ((τ ∘ j.succAbove) i).1) :=
        hinj.comp Fin.succAbove_right_injective
      rw [labelAltZMod2_of_monotone b hm_j]
      simp only [hi_j, ↓reduceIte]; rfl
    simp_rw [hfacet]
    exact boolAltZMod2_add_not b (fun i ↦ (τ i).2)
  · have hnot_sm : ¬ StrictMono (fun i ↦ (τ i).1) := fun hsm ↦ hinj hsm.injective
    rw [Fin.strictMono_iff_lt_succ, not_forall] at hnot_sm
    obtain ⟨r, hr⟩ := hnot_sm
    have heq1 : (τ r.castSucc).1 = (τ r.succ).1 :=
      le_antisymm (hmono (Fin.castSucc_le_succ r)) (not_lt.mp hr)
    have heq : τ r.castSucc = τ r.succ := Prod.ext heq1 (hcomp _ _ heq1)
    rw [labelAltZMod2_eq_zero_of_not_injective b hinj,
      labelAltZMod2_eq_zero_of_not_injective (!b) hinj, add_zero]
    symm
    refine sum_zmod2_eq_zero_of_pair Finset.univ (fun j ↦ labelAltZMod2 b (τ ∘ j.succAbove))
      (Finset.mem_univ r.castSucc) (Finset.mem_univ r.succ) r.castSucc_lt_succ.ne ?_ ?_
    · congr 1; ext i : 1
      rcases lt_trichotomy i r with hlt | rfl | hgt
      · have h1 : i.castSucc < r.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
        simp [Fin.succAbove_of_castSucc_lt _ _ h1,
          Fin.succAbove_of_castSucc_lt _ _ (h1.trans r.castSucc_lt_succ)]
      · simp [heq]
      · have h1 : r.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
        simp [Fin.succAbove_of_le_castSucc _ _ h1,
          Fin.succAbove_of_le_castSucc _ _ (r.castSucc_lt_succ.le.trans h1)]
    · intro j _ hj1 hj2
      obtain ⟨i₁, hi₁⟩ := Fin.exists_succAbove_eq hj1.symm
      obtain ⟨i₂, hi₂⟩ := Fin.exists_succAbove_eq hj2.symm
      exact labelAltZMod2_eq_zero_of_apply_eq b
        (fun h ↦ r.castSucc_lt_succ.ne (hi₁ ▸ hi₂ ▸ congrArg j.succAbove h))
        (by simp [Function.comp, hi₁, hi₂, heq1])

/-- For any `(m + 1)`-tuple of signed labels `τ : Fin (m + 1) → Fin n × Bool` without complementary
pairs, `labelAltZMod2 b τ + labelAltZMod2 (!b) τ` equals the sum of `labelAltZMod2 b` over all
`m + 1` facets `τ ∘ j.succAbove` in `ZMod 2`. -/
lemma labelAltZMod2_add_not {m n : ℕ} (b : Bool) {τ : Fin (m + 1) → Fin n × Bool}
    (hcomp : ∀ i₁ i₂ : Fin (m + 1), (τ i₁).1 = (τ i₂).1 → (τ i₁).2 = (τ i₂).2) :
    labelAltZMod2 b τ + labelAltZMod2 (!b) τ =
      ∑ j : Fin (m + 1), labelAltZMod2 b (τ ∘ j.succAbove) := by
  let σ := Tuple.sort (fun i ↦ (τ i).1)
  have hmono : Monotone (fun i ↦ ((τ ∘ σ) i).1) := Tuple.monotone_sort (fun i ↦ (τ i).1)
  rw [← labelAltZMod2_comp_perm b τ σ, ← labelAltZMod2_comp_perm (!b) τ σ,
    sum_labelAltZMod2_succAbove_comp_perm b τ σ]
  exact labelAltZMod2_add_not_of_monotone b hmono (fun i₁ i₂ h ↦ hcomp _ _ h)

end AntipodalSphere

end AlternatingChainDetector
