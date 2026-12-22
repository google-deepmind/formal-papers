module

public import PaperLib.Geometry.SubRiemannian.KoranyiGauge
public import Mathlib.Analysis.Quaternion
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.MetricSpace.ProperSpace

import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quaternionic Heisenberg Groups, Parabolic Dilations, and Korányi–Cygan Metric

This module develops the $(4n + 3)$-dimensional quaternionic Heisenberg group
`QuaternionicHeisenberg n` on $\mathbb{H}^n \times \mathbb{R}^3$ with group law
$(q, t) \cdot (q', t') = (q + q', t + t' + 2\,\mathrm{Im}(q' \cdot \overline{q}))$,
together with its center and commutator subgroup ($n \ge 1$), parabolic Carnot dilations
$\delta_r(q, t) = (r q, r^2 t)$, the Korányi–Cygan homogeneous norm
$\|(q, t)\|_{\mathrm{K}} = (\|q\|^4 + \|t\|^2)^{1/4}$, Cygan's exact triangle inequality, and the
resulting complete, proper, locally compact topological group metric space.

## Main declarations

- `QuaternionicHeisenberg`, `QuaternionicHeisenberg.quatIm`, `QuaternionicHeisenberg.quatDot`:
  carrier structure $\mathbb{H}^n \times \mathbb{R}^3$, imaginary quaternion projection, and
  quaternionic Hermitian dot product.
- `QuaternionicHeisenberg.instGroup`, `QuaternionicHeisenberg.mem_center_iff`,
  `QuaternionicHeisenberg.mem_commutator_iff`: non-abelian step-two group structure and exact
  identification of the center and commutator subgroup with $\{0\} \times \mathbb{R}^3$ for
  $n \ge 1$.
- `QuaternionicHeisenberg.dilation`, `QuaternionicHeisenberg.dilationMulAut`: parabolic Carnot
  dilations $\delta_r(q, t) = (r q, r^2 t)$ as group endomorphisms and positive automorphisms.
- `QuaternionicHeisenberg.koranyiNorm`, `QuaternionicHeisenberg.koranyiNorm_mul_le`,
  `QuaternionicHeisenberg.instMetricSpace`, `QuaternionicHeisenberg.isometry_mul_left`,
  `QuaternionicHeisenberg.dist_dilation`, `QuaternionicHeisenberg.homeomorphProd`,
  `QuaternionicHeisenberg.instIsTopologicalGroup`, `QuaternionicHeisenberg.instProperSpace`:
  Korányi–Cygan gauge, Cygan's exact triangle inequality, left-invariant proper metric space,
  global coordinate homeomorphism, and topological group structure.

## References

* A. O. Ariyo, M. E. Egwe, *Equivalence of Quaternionic Heisenberg Homogeneous Quasi-norms*,
  arXiv:2509.06961 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology
open scoped Quaternion RealInnerProductSpace commutatorElement

/-- The $(4n + 3)$-dimensional **quaternionic Heisenberg group**
$\mathbb{H}^n \times \mathbb{R}^3$ with multiplication
$(q, t) \cdot (q', t') = (q + q', t + t' + 2\,\mathrm{Im}(q' \cdot \overline{q}))$,
where $q' \cdot \overline{q} = \sum_{j=1}^n q'_j \overline{q_j}$. -/
@[ext]
structure QuaternionicHeisenberg (n : ℕ) where
  /-- Horizontal quaternionic coordinate $q \in \mathbb{H}^n$. -/
  horiz : PiLp 2 (fun _ : Fin n ↦ ℍ)
  /-- Vertical imaginary-quaternion coordinate $t \in \mathbb{R}^3$. -/
  vert : EuclideanSpace ℝ (Fin 3)

namespace QuaternionicHeisenberg

/-! ### 1. Quaternionic Imaginary Projection and Hermitian Inner Product -/

section QuaternionicInner

/-- Continuous $\mathbb{R}$-linear projection extracting the imaginary components
`(w.imI, w.imJ, w.imK)` of a quaternion `w : ℍ` into `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def quatIm : ℍ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 ![w.imI, w.imJ, w.imK]
      map_add' := fun u v ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp
      map_smul' := fun r w ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp }

/-- Definitional unfolding of `QuaternionicHeisenberg.quatIm`. -/
theorem quatIm_def (w : ℍ) : quatIm w = WithLp.toLp 2 ![w.imI, w.imJ, w.imK] := by rfl

@[simp, grind =] theorem quatIm_apply_zero (w : ℍ) : quatIm w 0 = w.imI := by rfl

@[simp, grind =] theorem quatIm_apply_one (w : ℍ) : quatIm w 1 = w.imJ := by rfl

@[simp, grind =] theorem quatIm_apply_two (w : ℍ) : quatIm w 2 = w.imK := by rfl

/-- Squared Euclidean norm of `quatIm w`: `‖quatIm w‖ ^ 2 = w.imI ^ 2 + w.imJ ^ 2 + w.imK ^ 2`. -/
theorem norm_quatIm_sq (w : ℍ) :
    ‖quatIm w‖ ^ 2 = w.imI ^ 2 + w.imJ ^ 2 + w.imK ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [quatIm_apply_zero, quatIm_apply_one, quatIm_apply_two, Real.norm_eq_abs, sq_abs]

/-- Pythagorean norm identity `‖w‖ ^ 2 = w.re ^ 2 + ‖quatIm w‖ ^ 2` for `w : ℍ`. -/
theorem norm_sq_eq_re_sq_add_norm_quatIm_sq (w : ℍ) :
    ‖w‖ ^ 2 = w.re ^ 2 + ‖quatIm w‖ ^ 2 := by
  rw [norm_quatIm_sq, sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  ring

/-- `quatIm` is 1-Lipschitz / contractive: `‖quatIm w‖ ≤ ‖w‖`. -/
theorem norm_quatIm_le (w : ℍ) : ‖quatIm w‖ ≤ ‖w‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg w)
  linarith [norm_sq_eq_re_sq_add_norm_quatIm_sq w, sq_nonneg w.re]

/-- Conjugation negates the imaginary projection: `quatIm (star w) = -quatIm w`. -/
@[simp, grind =]
theorem quatIm_star (w : ℍ) : quatIm (star w) = -quatIm w :=
  PiLp.ext fun i ↦ by fin_cases i <;> simp

/-- Real scalars have vanishing imaginary projection: `quatIm (r : ℍ) = 0`. -/
@[simp, grind =]
theorem quatIm_coe (r : ℝ) : quatIm (r : ℍ) = 0 :=
  PiLp.ext fun i ↦ by fin_cases i <;> simp

variable {n : ℕ}

/-- The quaternionic Hermitian dot product `u · star v = ∑ j, u j * star (v j)` on
`PiLp 2 (fun _ : Fin n ↦ ℍ)`. -/
noncomputable def quatDot (u v : PiLp 2 (fun _ : Fin n ↦ ℍ)) : ℍ :=
  ∑ j : Fin n, u.ofLp j * star (v.ofLp j)

/-- Definitional unfolding of `QuaternionicHeisenberg.quatDot`. -/
theorem quatDot_def (u v : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    quatDot u v = ∑ j : Fin n, u.ofLp j * star (v.ofLp j) := by rfl

@[simp, grind =]
theorem quatDot_zero_left (v : PiLp 2 (fun _ : Fin n ↦ ℍ)) : quatDot 0 v = 0 := by
  simp [quatDot_def]

@[simp, grind =]
theorem quatDot_zero_right (u : PiLp 2 (fun _ : Fin n ↦ ℍ)) : quatDot u 0 = 0 := by
  simp [quatDot_def]

@[simp, grind =]
theorem quatDot_add_left (u₁ u₂ v : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    quatDot (u₁ + u₂) v = quatDot u₁ v + quatDot u₂ v := by
  simp [quatDot_def, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem quatDot_add_right (u v₁ v₂ : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    quatDot u (v₁ + v₂) = quatDot u v₁ + quatDot u v₂ := by
  simp [quatDot_def, mul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem quatDot_neg_left (u v : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    quatDot (-u) v = -quatDot u v := by
  simp [quatDot_def]

@[simp, grind =]
theorem quatDot_neg_right (u v : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    quatDot u (-v) = -quatDot u v := by
  simp [quatDot_def]

@[simp, grind =]
theorem quatDot_smul_left (r : ℝ) (u v : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    quatDot (r • u) v = r • quatDot u v := by
  rw [quatDot_def, quatDot_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.smul_apply, smul_mul_assoc]

@[simp, grind =]
theorem quatDot_smul_right (r : ℝ) (u v : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    quatDot u (r • v) = r • quatDot u v := by
  rw [quatDot_def, quatDot_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.smul_apply]
  have hstar : star (r • v.ofLp j) = r • star (v.ofLp j) := by ext <;> simp
  rw [hstar, mul_smul_comm]

/-- Conjugate symmetry of `quatDot`: `star (quatDot u v) = quatDot v u`. -/
@[simp, grind =]
theorem star_quatDot (u v : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    star (quatDot u v) = quatDot v u := by
  simp [quatDot_def, star_sum, star_mul]

/-- Skew-symmetry of the imaginary part: `quatIm (quatDot u v) = -quatIm (quatDot v u)`. -/
theorem quatIm_quatDot_swap (u v : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    quatIm (quatDot u v) = -quatIm (quatDot v u) := by
  rw [← star_quatDot v u, quatIm_star]

/-- Self-pairing `quatDot u u` is purely real, so its imaginary projection vanishes. -/
@[simp, grind =]
theorem quatIm_quatDot_self (u : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    quatIm (quatDot u u) = 0 := by
  have hneg : quatIm (quatDot u u) = -quatIm (quatDot u u) := quatIm_quatDot_swap u u
  have h2 : (2 : ℝ) • quatIm (quatDot u u) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hneg
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private def quatReAddMonoidHom : ℍ →+ ℝ where
  toFun := QuaternionAlgebra.re
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The real part of `quatDot u v` equals the real inner product `inner ℝ u v`. -/
theorem re_quatDot_eq_inner (u v : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    (quatDot u v).re = inner ℝ u v := by
  rw [quatDot_def, show (∑ j : Fin n, u.ofLp j * star (v.ofLp j)).re =
      quatReAddMonoidHom (∑ j : Fin n, u.ofLp j * star (v.ofLp j)) from rfl,
    map_sum, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ (Quaternion.inner_def (u.ofLp j) (v.ofLp j)).symm

/-- The real part of `quatDot u u` equals `‖u‖ ^ 2`. -/
@[simp, grind =]
theorem re_quatDot_self (u : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    (quatDot u u).re = ‖u‖ ^ 2 := by
  rw [re_quatDot_eq_inner, real_inner_self_eq_norm_sq]

/-- Polarization identity `‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (quatDot v u).re`. -/
theorem norm_add_sq_horiz (u v : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (quatDot v u).re := by
  rw [norm_add_sq_real, re_quatDot_eq_inner, real_inner_comm]
  ring

/-- Cauchy–Schwarz bound `‖quatDot u v‖ ≤ ‖u‖ * ‖v‖`. -/
theorem norm_quatDot_le (u v : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    ‖quatDot u v‖ ≤ ‖u‖ * ‖v‖ := by
  calc ‖quatDot u v‖
      ≤ ∑ j : Fin n, ‖u.ofLp j * star (v.ofLp j)‖ := norm_sum_le _ _
    _ = ∑ j : Fin n, ‖u.ofLp j‖ * ‖v.ofLp j‖ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul, Quaternion.norm_star]
    _ ≤ √(∑ j : Fin n, ‖u.ofLp j‖ ^ 2) * √(∑ j : Fin n, ‖v.ofLp j‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
    _ = ‖u‖ * ‖v‖ := by
        rw [← PiLp.norm_sq_eq_of_L2, ← PiLp.norm_sq_eq_of_L2,
          Real.sqrt_sq (norm_nonneg u), Real.sqrt_sq (norm_nonneg v)]

end QuaternionicInner

/-! ### 2. Group Structure, Center, Commutator Subgroup, and Parabolic Dilations -/

section GroupStructure

variable {n : ℕ}

/-- Identity element `⟨0, 0⟩` of `QuaternionicHeisenberg n`. -/
instance instOne : One (QuaternionicHeisenberg n) := ⟨⟨0, 0⟩⟩

/-- Group multiplication on `QuaternionicHeisenberg n`:
`(p * q).horiz = p.horiz + q.horiz` and
`(p * q).vert = p.vert + q.vert + 2 • quatIm (quatDot q.horiz p.horiz)`. -/
noncomputable instance instMul : Mul (QuaternionicHeisenberg n) :=
  ⟨fun p q ↦ ⟨p.horiz + q.horiz, p.vert + q.vert + (2 : ℝ) • quatIm (quatDot q.horiz p.horiz)⟩⟩

/-- Group inversion `⟨-p.horiz, -p.vert⟩` on `QuaternionicHeisenberg n`. -/
instance instInv : Inv (QuaternionicHeisenberg n) := ⟨fun p ↦ ⟨-p.horiz, -p.vert⟩⟩

@[simp, grind =] theorem one_horiz : (1 : QuaternionicHeisenberg n).horiz = 0 := by rfl

@[simp, grind =] theorem one_vert : (1 : QuaternionicHeisenberg n).vert = 0 := by rfl

@[simp, grind =] theorem mul_horiz (p q : QuaternionicHeisenberg n) :
    (p * q).horiz = p.horiz + q.horiz := by rfl

@[simp, grind =] theorem mul_vert (p q : QuaternionicHeisenberg n) :
    (p * q).vert = p.vert + q.vert + (2 : ℝ) • quatIm (quatDot q.horiz p.horiz) := by rfl

@[simp, grind =] theorem inv_horiz (p : QuaternionicHeisenberg n) : p⁻¹.horiz = -p.horiz := by rfl

@[simp, grind =] theorem inv_vert (p : QuaternionicHeisenberg n) : p⁻¹.vert = -p.vert := by rfl

/-- `QuaternionicHeisenberg n` is a group. -/
noncomputable instance instGroup : Group (QuaternionicHeisenberg n) where
  mul_assoc p q r := by
    refine QuaternionicHeisenberg.ext ?_ ?_
    · simp only [mul_horiz, add_assoc]
    · simp only [mul_vert, mul_horiz, quatDot_add_left, quatDot_add_right, map_add, smul_add]
      abel
  one_mul p := by refine QuaternionicHeisenberg.ext (by simp) (by simp)
  mul_one p := by refine QuaternionicHeisenberg.ext (by simp) (by simp)
  inv_mul_cancel p := by refine QuaternionicHeisenberg.ext (by simp) (by simp)

/-- `QuaternionicHeisenberg n` is nontrivial for every `n : ℕ`. -/
instance instNontrivial : Nontrivial (QuaternionicHeisenberg n) :=
  ⟨1, ⟨0, WithLp.toLp 2 ![0, 0, 1]⟩, fun h ↦ by
    have hv := congrArg (fun x : QuaternionicHeisenberg n ↦ x.vert 2) h
    norm_num at hv⟩

/-- Center of `QuaternionicHeisenberg n`: `x ∈ center ↔ x.horiz = 0`. -/
theorem mem_center_iff {x : QuaternionicHeisenberg n} :
    x ∈ Subgroup.center (QuaternionicHeisenberg n) ↔ x.horiz = 0 := by
  constructor
  · intro hx
    rw [Subgroup.mem_center_iff] at hx
    refine PiLp.ext fun idx0 ↦ ?_
    by_contra hxj
    let r : PiLp 2 (fun _ : Fin n ↦ ℍ) :=
      WithLp.toLp 2 (fun k ↦ if k = idx0 then (⟨0, 1, 0, 0⟩ : ℍ) * x.horiz.ofLp idx0 else 0)
    have hcomm := congrArg QuaternionicHeisenberg.vert (hx ⟨r, 0⟩)
    simp only [mul_vert, add_zero, zero_add] at hcomm
    have hswap :
        (2 : ℝ) • quatIm (quatDot x.horiz r) = -((2 : ℝ) • quatIm (quatDot r x.horiz)) := by
      rw [quatIm_quatDot_swap x.horiz r, smul_neg]
    rw [hswap] at hcomm
    have hcancel := add_left_cancel hcomm
    have h4 :
        (2 : ℝ) • quatIm (quatDot r x.horiz) + (2 : ℝ) • quatIm (quatDot r x.horiz) = 0 :=
      eq_neg_iff_add_eq_zero.mp hcancel.symm
    rw [← two_smul ℝ, smul_smul] at h4
    have him0 : quatIm (quatDot r x.horiz) = 0 := (smul_eq_zero.mp h4).resolve_left (by norm_num)
    have hdot : quatDot r x.horiz = ((‖x.horiz.ofLp idx0‖ ^ 2 : ℝ) • (⟨0, 1, 0, 0⟩ : ℍ)) := by
      rw [quatDot_def, Finset.sum_eq_single idx0]
      · simp only [r, ↓reduceIte, mul_assoc]
        rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
        ext <;> simp <;> ring
      · intro k _ hk; simp [r, hk]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ idx0))
    have himI : (quatIm (quatDot r x.horiz)) 0 = ‖x.horiz.ofLp idx0‖ ^ 2 := by
      rw [hdot]; simp
    have hzero : (quatIm (quatDot r x.horiz)) 0 = 0 := by
      have h1 := congrFun (congrArg WithLp.ofLp him0) 0
      simpa using h1
    rw [himI] at hzero
    exact hxj (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  · intro hx
    rw [Subgroup.mem_center_iff]
    intro y
    refine QuaternionicHeisenberg.ext ?_ ?_
    · simp [hx, add_comm]
    · simp [hx, add_comm]

/-- Commutator subgroup of `QuaternionicHeisenberg n` for `n ≥ 1`:
`x ∈ commutator ↔ x.horiz = 0`. -/
theorem mem_commutator_iff [NeZero n] {x : QuaternionicHeisenberg n} :
    x ∈ commutator (QuaternionicHeisenberg n) ↔ x.horiz = 0 := by
  constructor
  · intro hx
    let φ : QuaternionicHeisenberg n →* Multiplicative (PiLp 2 (fun _ : Fin n ↦ ℍ)) :=
      { toFun := fun g ↦ Multiplicative.ofAdd g.horiz
        map_one' := by simp
        map_mul' := fun _ _ ↦ by simp }
    have hcomm_ker : commutator (QuaternionicHeisenberg n) ≤ MonoidHom.ker φ := by
      rw [commutator_def, Subgroup.commutator_le]
      intro a _ b _
      change φ (a * b * a⁻¹ * b⁻¹) = 1
      apply Multiplicative.toAdd.injective
      simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, toAdd_one]
      abel
    exact hcomm_ker hx
  · intro hx
    let j0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    let a : QuaternionicHeisenberg n :=
      ⟨WithLp.toLp 2 (fun k ↦ if k = j0 then (1 : ℍ) else 0), 0⟩
    let qv : ℍ := ⟨0, x.vert 0 / 4, x.vert 1 / 4, x.vert 2 / 4⟩
    let b : QuaternionicHeisenberg n :=
      ⟨WithLp.toLp 2 (fun k ↦ if k = j0 then qv else 0), 0⟩
    have hdot_ba : quatDot b.horiz a.horiz = qv := by
      rw [quatDot_def, Finset.sum_eq_single j0]
      · simp [a, b]
      · intro k _ hk; simp [b, hk]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ j0))
    have hdot_ab : quatDot a.horiz b.horiz = star qv := by
      rw [← star_quatDot, hdot_ba]
    have hcomm : ⁅a, b⁆ = x := by
      rw [commutatorElement_def]
      refine QuaternionicHeisenberg.ext ?_ (PiLp.ext fun k ↦ ?_)
      · simp [hx]
      · simp only [mul_vert, inv_vert, inv_horiz, mul_horiz, quatDot_add_right, quatDot_neg_left,
          quatDot_neg_right, hdot_ba, hdot_ab]
        fin_cases k
        · simp [qv]; ring
        · simp [qv]; ring
        · simp [qv]; ring
    rw [← hcomm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)

/-- Parabolic Carnot dilation `δ_r(q, t) = (r • q, r ^ 2 • t)` as a group endomorphism of
`QuaternionicHeisenberg n`. -/
noncomputable def dilation (r : ℝ) :
    QuaternionicHeisenberg n →* QuaternionicHeisenberg n where
  toFun p := ⟨r • p.horiz, (r ^ 2) • p.vert⟩
  map_one' := QuaternionicHeisenberg.ext (by simp) (by simp)
  map_mul' p q := by
    refine QuaternionicHeisenberg.ext ?_ ?_
    · simp [smul_add]
    · simp only [mul_vert, quatDot_smul_left, quatDot_smul_right, map_smul, smul_add, smul_smul, sq]
      rw [mul_comm (r * r) 2]

/-- Definitional unfolding of `QuaternionicHeisenberg.dilation`. -/
theorem dilation_def (r : ℝ) (p : QuaternionicHeisenberg n) :
    dilation r p = ⟨r • p.horiz, (r ^ 2) • p.vert⟩ := by rfl

@[simp, grind =] theorem dilation_horiz (r : ℝ) (p : QuaternionicHeisenberg n) :
    (dilation r p).horiz = r • p.horiz := by rfl

@[simp, grind =] theorem dilation_vert (r : ℝ) (p : QuaternionicHeisenberg n) :
    (dilation r p).vert = (r ^ 2) • p.vert := by rfl

@[simp, grind =]
theorem dilation_one : dilation (1 : ℝ) = MonoidHom.id (QuaternionicHeisenberg n) :=
  MonoidHom.ext fun p ↦ QuaternionicHeisenberg.ext (by simp) (by simp)

@[simp, grind =]
theorem dilation_zero (p : QuaternionicHeisenberg n) : dilation (0 : ℝ) p = 1 :=
  QuaternionicHeisenberg.ext (by simp) (by simp)

/-- Composition law `δ_r (δ_s p) = δ_{r * s} p`. -/
theorem dilation_mul (r s : ℝ) :
    dilation (n := n) (r * s) = (dilation r).comp (dilation s) := by
  refine MonoidHom.ext fun p ↦ QuaternionicHeisenberg.ext ?_ ?_
  · simp [mul_smul]
  · simp [smul_smul, mul_pow]

@[simp, grind =]
theorem dilation_dilation (r s : ℝ) (p : QuaternionicHeisenberg n) :
    dilation r (dilation s p) = dilation (r * s) p := by
  rw [dilation_mul, MonoidHom.comp_apply]

/-- For `r ≠ 0`, parabolic dilation `δ_r` as a group automorphism. -/
noncomputable def dilationMulAut (r : ℝ) (hr : r ≠ 0) :
    QuaternionicHeisenberg n ≃* QuaternionicHeisenberg n where
  toFun := dilation r
  invFun := dilation r⁻¹
  left_inv p := by rw [dilation_dilation, inv_mul_cancel₀ hr, dilation_one, MonoidHom.id_apply]
  right_inv p := by rw [dilation_dilation, mul_inv_cancel₀ hr, dilation_one, MonoidHom.id_apply]
  map_mul' := (dilation r).map_mul

@[simp, grind =] theorem dilationMulAut_apply (r : ℝ) (hr : r ≠ 0)
    (p : QuaternionicHeisenberg n) : dilationMulAut r hr p = dilation r p := by rfl

@[simp, grind =] theorem dilationMulAut_symm_apply (r : ℝ) (hr : r ≠ 0)
    (p : QuaternionicHeisenberg n) : (dilationMulAut r hr).symm p = dilation r⁻¹ p := by rfl

end GroupStructure

/-! ### 3. Korányi–Cygan Homogeneous Norm and Exact Triangle Inequality -/

section KoranyiNorm

variable {n : ℕ}

/-- The **Korányi–Cygan homogeneous norm**
`‖(q, t)‖_K = (‖q‖ ^ 4 + ‖t‖ ^ 2) ^ (1 / 4)` on `QuaternionicHeisenberg n`. -/
noncomputable def koranyiNorm (p : QuaternionicHeisenberg n) : ℝ :=
  PaperLib.koranyiGauge (‖p.horiz‖ ^ 2) ‖p.vert‖

/-- Definitional unfolding of `QuaternionicHeisenberg.koranyiNorm`. -/
theorem koranyiNorm_def (p : QuaternionicHeisenberg n) :
    koranyiNorm p = Real.sqrt (Real.sqrt (‖p.horiz‖ ^ 4 + ‖p.vert‖ ^ 2)) := by
  rw [koranyiNorm, PaperLib.koranyiGauge_def, ← pow_mul]

/-- Quarter-power formula `koranyiNorm p = (‖p.horiz‖ ^ 4 + ‖p.vert‖ ^ 2) ^ (1 / 4)`. -/
theorem koranyiNorm_eq_rpow (p : QuaternionicHeisenberg n) :
    koranyiNorm p = (‖p.horiz‖ ^ 4 + ‖p.vert‖ ^ 2) ^ ((1 : ℝ) / 4) := by
  rw [koranyiNorm, PaperLib.koranyiGauge_eq_rpow, ← pow_mul]

/-- Nonnegativity of `koranyiNorm`. -/
theorem koranyiNorm_nonneg (p : QuaternionicHeisenberg n) : 0 ≤ koranyiNorm p :=
  PaperLib.koranyiGauge_nonneg _ _

/-- Square formula `koranyiNorm p ^ 2 = √(‖p.horiz‖ ^ 4 + ‖p.vert‖ ^ 2)`. -/
theorem koranyiNorm_sq_eq (p : QuaternionicHeisenberg n) :
    koranyiNorm p ^ 2 = Real.sqrt (‖p.horiz‖ ^ 4 + ‖p.vert‖ ^ 2) := by
  rw [koranyiNorm, PaperLib.koranyiGauge_sq_eq, ← pow_mul]

/-- Fourth-power formula `koranyiNorm p ^ 4 = ‖p.horiz‖ ^ 4 + ‖p.vert‖ ^ 2`. -/
theorem koranyiNorm_pow_four (p : QuaternionicHeisenberg n) :
    koranyiNorm p ^ 4 = ‖p.horiz‖ ^ 4 + ‖p.vert‖ ^ 2 := by
  rw [koranyiNorm, PaperLib.koranyiGauge_pow_four, ← pow_mul]

@[simp, grind =] theorem koranyiNorm_one : koranyiNorm (1 : QuaternionicHeisenberg n) = 0 := by
  simp [koranyiNorm, PaperLib.koranyiGauge_def]

@[simp, grind =] theorem koranyiNorm_eq_zero_iff {p : QuaternionicHeisenberg n} :
    koranyiNorm p = 0 ↔ p = 1 := by
  refine ⟨fun h ↦ ?_, fun hp ↦ hp ▸ koranyiNorm_one⟩
  obtain ⟨hh2, hv⟩ := (PaperLib.koranyiGauge_eq_zero_iff _ _).mp h
  exact QuaternionicHeisenberg.ext
    (norm_eq_zero.mp (sq_eq_zero_iff.mp hh2))
    (norm_eq_zero.mp hv)

@[simp, grind =] theorem koranyiNorm_inv (p : QuaternionicHeisenberg n) :
    koranyiNorm p⁻¹ = koranyiNorm p := by
  simp [koranyiNorm_def]

/-- Degree-one homogeneity `koranyiNorm (dilation r p) = |r| * koranyiNorm p`. -/
theorem koranyiNorm_dilation (r : ℝ) (p : QuaternionicHeisenberg n) :
    koranyiNorm (dilation r p) = |r| * koranyiNorm p := by
  rw [koranyiNorm, dilation_horiz, dilation_vert, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, sq_abs, abs_pow, sq_abs, PaperLib.koranyiGauge_mul, koranyiNorm]

/-- Horizontal norm bound `‖p.horiz‖ ≤ koranyiNorm p`. -/
theorem norm_horiz_le_koranyiNorm (p : QuaternionicHeisenberg n) :
    ‖p.horiz‖ ≤ koranyiNorm p := by
  refine le_of_sq_le_sq ?_ (koranyiNorm_nonneg p)
  rw [koranyiNorm_sq_eq]
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖p.vert‖, pow_two_nonneg ‖p.horiz‖])

/-- Vertical norm bound `‖p.vert‖ ≤ koranyiNorm p ^ 2`. -/
theorem norm_vert_le_koranyiNorm_sq (p : QuaternionicHeisenberg n) :
    ‖p.vert‖ ≤ koranyiNorm p ^ 2 := by
  rw [koranyiNorm_sq_eq]
  exact Real.le_sqrt_of_sq_le (by linarith [pow_nonneg (norm_nonneg p.horiz) 4])

/-- **Cygan's exact triangle inequality** on `QuaternionicHeisenberg n`:
`koranyiNorm (p * q) ≤ koranyiNorm p + koranyiNorm q`. -/
theorem koranyiNorm_mul_le (p q : QuaternionicHeisenberg n) :
    koranyiNorm (p * q) ≤ koranyiNorm p + koranyiNorm q := by
  let w : QuaternionicHeisenberg n → ℍ := fun ξ ↦
    ⟨‖ξ.horiz‖ ^ 2, ξ.vert 0, ξ.vert 1, ξ.vert 2⟩
  have hw_norm : ∀ ξ, ‖w ξ‖ = koranyiNorm ξ ^ 2 := fun ξ ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp ?_
    rw [show (koranyiNorm ξ ^ 2) ^ 2 = koranyiNorm ξ ^ 4 by ring, koranyiNorm_pow_four,
      sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def',
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [w, Real.norm_eq_abs, sq_abs]
    ring
  have hw_mul : w (p * q) = w p + w q + (2 : ℝ) • quatDot q.horiz p.horiz := by
    ext
    · change ‖p.horiz + q.horiz‖ ^ 2 =
        ‖p.horiz‖ ^ 2 + ‖q.horiz‖ ^ 2 + ((2 : ℝ) • quatDot q.horiz p.horiz).re
      rw [norm_add_sq_horiz, QuaternionAlgebra.re_smul, smul_eq_mul]
    · simp [w, mul_vert, quatIm]
    · simp [w, mul_vert, quatIm]
    · simp [w, mul_vert, quatIm]
  have htri : ‖w (p * q)‖ ≤ ‖w p‖ + ‖w q‖ + 2 * ‖quatDot q.horiz p.horiz‖ := by
    rw [hw_mul]
    calc ‖w p + w q + (2 : ℝ) • quatDot q.horiz p.horiz‖
        ≤ ‖w p + w q‖ + ‖(2 : ℝ) • quatDot q.horiz p.horiz‖ := norm_add_le _ _
      _ ≤ (‖w p‖ + ‖w q‖) + ‖(2 : ℝ) • quatDot q.horiz p.horiz‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = ‖w p‖ + ‖w q‖ + 2 * ‖quatDot q.horiz p.horiz‖ := by
          rw [norm_smul, Real.norm_of_nonneg zero_le_two]
  have hcs : ‖quatDot q.horiz p.horiz‖ ≤ koranyiNorm p * koranyiNorm q := by
    calc ‖quatDot q.horiz p.horiz‖
        ≤ ‖q.horiz‖ * ‖p.horiz‖ := norm_quatDot_le _ _
      _ = ‖p.horiz‖ * ‖q.horiz‖ := mul_comm _ _
      _ ≤ koranyiNorm p * koranyiNorm q :=
          mul_le_mul (norm_horiz_le_koranyiNorm p) (norm_horiz_le_koranyiNorm q)
            (norm_nonneg _) (koranyiNorm_nonneg p)
  rw [hw_norm (p * q), hw_norm p, hw_norm q] at htri
  exact le_of_sq_le_sq (by linarith)
    (add_nonneg (koranyiNorm_nonneg p) (koranyiNorm_nonneg q))

/-- Left-invariant Korányi–Cygan `MetricSpace` on `QuaternionicHeisenberg n`. -/
noncomputable instance instMetricSpace : MetricSpace (QuaternionicHeisenberg n) where
  dist p q := koranyiNorm (q⁻¹ * p)
  dist_self p := by simp
  dist_comm p q := by rw [← koranyiNorm_inv (q⁻¹ * p), mul_inv_rev, inv_inv]
  dist_triangle p q r := by
    rw [show r⁻¹ * p = (r⁻¹ * q) * (q⁻¹ * p) by group, add_comm]
    exact koranyiNorm_mul_le (r⁻¹ * q) (q⁻¹ * p)
  eq_of_dist_eq_zero {p q} h := (inv_mul_eq_one.mp (koranyiNorm_eq_zero_iff.mp h)).symm

/-- Distance formula `dist p q = koranyiNorm (q⁻¹ * p)`. -/
theorem dist_eq (p q : QuaternionicHeisenberg n) :
    dist p q = koranyiNorm (q⁻¹ * p) := by rfl

@[grind =] theorem dist_one_right (p : QuaternionicHeisenberg n) :
    dist p 1 = koranyiNorm p := by simp [dist_eq]

@[grind =] theorem dist_one_left (p : QuaternionicHeisenberg n) :
    dist 1 p = koranyiNorm p := by simp [dist_eq]

/-- Left multiplication on `QuaternionicHeisenberg n` is an isometry for the Korányi metric. -/
theorem isometry_mul_left (g : QuaternionicHeisenberg n) :
    Isometry (fun p : QuaternionicHeisenberg n ↦ g * p) :=
  Isometry.of_dist_eq fun p q ↦ by simp [dist_eq, mul_assoc]

/-- Parabolic dilation scales Korányi distances by `|r|`. -/
theorem dist_dilation (r : ℝ) (p q : QuaternionicHeisenberg n) :
    dist (dilation r p) (dilation r q) = |r| * dist p q := by
  rw [dist_eq, dist_eq, ← map_inv, ← map_mul, koranyiNorm_dilation]

end KoranyiNorm

/-! ### 4. Product Homeomorphism, Topological Group, and Properness -/

section TopologyAndProper

variable {n : ℕ}

private theorem continuous_quatDot :
    Continuous (fun q : PiLp 2 (fun _ : Fin n ↦ ℍ) × PiLp 2 (fun _ : Fin n ↦ ℍ) ↦
      quatDot q.1 q.2) := by
  simp_rw [quatDot_def]
  have hsum : ∀ s : Finset (Fin n), Continuous
      (fun q : PiLp 2 (fun _ : Fin n ↦ ℍ) × PiLp 2 (fun _ : Fin n ↦ ℍ) ↦
        ∑ j ∈ s, q.1.ofLp j * star (q.2.ofLp j)) := fun s ↦ by
    classical
    refine Finset.induction_on s continuous_const fun a s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    have h1 : Continuous
        (fun q : PiLp 2 (fun _ : Fin n ↦ ℍ) × PiLp 2 (fun _ : Fin n ↦ ℍ) ↦ q.1.ofLp a) :=
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℍ) a).comp continuous_fst
    have h2 : Continuous
        (fun q : PiLp 2 (fun _ : Fin n ↦ ℍ) × PiLp 2 (fun _ : Fin n ↦ ℍ) ↦
          star (q.2.ofLp a)) :=
      continuous_star.comp ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℍ) a).comp continuous_snd)
    exact (h1.mul h2).add ih
  exact hsum Finset.univ

private theorem lipschitzWith_horiz :
    LipschitzWith 1 (fun p : QuaternionicHeisenberg n ↦ p.horiz) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm,
      show p.horiz - q.horiz = (q⁻¹ * p).horiz by simp [sub_eq_add_neg, add_comm], dist_eq]
    exact norm_horiz_le_koranyiNorm _

private theorem dist_vert_le_dist (p q : QuaternionicHeisenberg n) :
    dist p.vert q.vert ≤ dist p q ^ 2 + 2 * ‖q.horiz‖ * dist p q := by
  let u := q⁻¹ * p
  have huh : u.horiz = p.horiz - q.horiz := by simp [u, sub_eq_add_neg, add_comm]
  have hdot : quatIm (quatDot u.horiz q.horiz) = quatIm (quatDot p.horiz q.horiz) := by
    rw [huh, sub_eq_add_neg, quatDot_add_left, quatDot_neg_left, map_add, map_neg,
      quatIm_quatDot_self, neg_zero, add_zero]
  have huv : p.vert - q.vert = u.vert + (2 : ℝ) • quatIm (quatDot u.horiz q.horiz) := by
    rw [hdot]
    simp only [u, mul_vert, inv_vert, inv_horiz, quatDot_neg_right, map_neg, smul_neg,
      sub_eq_add_neg]
    abel
  have h1 : ‖u.vert‖ ≤ dist p q ^ 2 := norm_vert_le_koranyiNorm_sq u
  have h2 : ‖(2 : ℝ) • quatIm (quatDot u.horiz q.horiz)‖ ≤ 2 * ‖q.horiz‖ * dist p q := by
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    calc 2 * ‖quatIm (quatDot u.horiz q.horiz)‖
        ≤ 2 * ‖quatDot u.horiz q.horiz‖ :=
          mul_le_mul_of_nonneg_left (norm_quatIm_le _) zero_le_two
      _ ≤ 2 * (‖u.horiz‖ * ‖q.horiz‖) :=
          mul_le_mul_of_nonneg_left (norm_quatDot_le _ _) zero_le_two
      _ ≤ 2 * (dist p q * ‖q.horiz‖) := by
          gcongr
          rw [dist_eq]
          exact norm_horiz_le_koranyiNorm u
      _ = 2 * ‖q.horiz‖ * dist p q := by ring
  rw [dist_eq_norm, huv]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Underlying product equivalence `QuaternionicHeisenberg n ≃ (q, t)`. -/
def equivProd :
    QuaternionicHeisenberg n ≃ PiLp 2 (fun _ : Fin n ↦ ℍ) × EuclideanSpace ℝ (Fin 3) where
  toFun p := (p.horiz, p.vert)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivProd_apply (p : QuaternionicHeisenberg n) :
    equivProd p = (p.horiz, p.vert) := by rfl

@[simp, grind =] theorem equivProd_symm_apply
    (x : PiLp 2 (fun _ : Fin n ↦ ℍ) × EuclideanSpace ℝ (Fin 3)) :
    equivProd.symm x = ⟨x.1, x.2⟩ := by rfl

theorem horiz_equivProd_symm
    (x : PiLp 2 (fun _ : Fin n ↦ ℍ) × EuclideanSpace ℝ (Fin 3)) :
    (equivProd.symm x).horiz = x.1 := by rfl

theorem vert_equivProd_symm
    (x : PiLp 2 (fun _ : Fin n ↦ ℍ) × EuclideanSpace ℝ (Fin 3)) :
    (equivProd.symm x).vert = x.2 := by rfl

/-- Global coordinate homeomorphism
`QuaternionicHeisenberg n ≃ₜ PiLp 2 (fun _ : Fin n ↦ ℍ) × EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def homeomorphProd :
    QuaternionicHeisenberg n ≃ₜ PiLp 2 (fun _ : Fin n ↦ ℍ) × EuclideanSpace ℝ (Fin 3) where
  toEquiv := equivProd
  continuous_toFun := by
    have hvert : Continuous (fun p : QuaternionicHeisenberg n ↦ p.vert) := by
      rw [Metric.continuous_iff]
      intro q ε hε
      let M : ℝ := 1 + 2 * ‖q.horiz‖
      have hM : 0 < M := by positivity
      refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun p hp ↦ ?_⟩
      have h1 : dist p q < 1 := lt_of_lt_of_le hp (min_le_left _ _)
      have h2 : dist p q < ε / M := lt_of_lt_of_le hp (min_le_right _ _)
      have hsq : dist p q ^ 2 ≤ dist p q := by nlinarith [dist_nonneg (x := p) (y := q)]
      calc dist p.vert q.vert
          ≤ dist p q ^ 2 + 2 * ‖q.horiz‖ * dist p q := dist_vert_le_dist p q
        _ ≤ M * dist p q := by dsimp [M]; nlinarith
        _ < M * (ε / M) := mul_lt_mul_of_pos_left h2 hM
        _ = ε := mul_div_cancel₀ ε hM.ne'
    exact lipschitzWith_horiz.continuous.prodMk hvert
  continuous_invFun := by
    rw [Metric.continuous_iff]
    intro a ε hε
    let P := PiLp 2 (fun _ : Fin n ↦ ℍ) × EuclideanSpace ℝ (Fin 3)
    let f : P → ℝ := fun b ↦ koranyiNorm ((equivProd.symm a)⁻¹ * equivProd.symm b)
    have hdot : Continuous (fun b : P ↦ quatDot b.1 (-a.1)) :=
      continuous_quatDot.comp (continuous_fst.prodMk continuous_const)
    have hq : Continuous (fun b : P ↦ -a.1 + b.1) := continuous_const.add continuous_fst
    have ht : Continuous (fun b : P ↦ -a.2 + b.2 + (2 : ℝ) • quatIm (quatDot b.1 (-a.1))) :=
      (continuous_const.add continuous_snd).add ((quatIm.continuous.comp hdot).const_smul (2 : ℝ))
    have hf_cont : Continuous f := by
      have hf_eq : f = fun b : P ↦
          Real.sqrt (Real.sqrt (‖-a.1 + b.1‖ ^ 4 +
            ‖-a.2 + b.2 + (2 : ℝ) • quatIm (quatDot b.1 (-a.1))‖ ^ 2)) := by
        ext b
        simp [f, koranyiNorm_def, mul_horiz, mul_vert, inv_horiz, inv_vert]
      rw [hf_eq]
      exact (((hq.norm.pow 4).add (ht.norm.pow 2)).sqrt).sqrt
    have hfa : f a = 0 := by simp [f]
    have hcont : Tendsto f (𝓝 a) (𝓝 0) := by
      have h := hf_cont.continuousAt (x := a)
      rwa [ContinuousAt, hfa] at h
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp hcont ε hε
    refine ⟨δ, hδ, fun b hb ↦ ?_⟩
    have hfb := hball hb
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (koranyiNorm_nonneg _)] at hfb
    exact hfb

@[simp, grind =] theorem homeomorphProd_apply (p : QuaternionicHeisenberg n) :
    homeomorphProd p = (p.horiz, p.vert) := by rfl

@[simp, grind =] theorem homeomorphProd_symm_apply
    (x : PiLp 2 (fun _ : Fin n ↦ ℍ) × EuclideanSpace ℝ (Fin 3)) :
    homeomorphProd.symm x = ⟨x.1, x.2⟩ := by rfl

theorem horiz_homeomorphProd_symm
    (x : PiLp 2 (fun _ : Fin n ↦ ℍ) × EuclideanSpace ℝ (Fin 3)) :
    (homeomorphProd.symm x).horiz = x.1 := by rfl

theorem vert_homeomorphProd_symm
    (x : PiLp 2 (fun _ : Fin n ↦ ℍ) × EuclideanSpace ℝ (Fin 3)) :
    (homeomorphProd.symm x).vert = x.2 := by rfl

/-- Continuity of the horizontal coordinate projection `p ↦ p.horiz`. -/
@[fun_prop]
theorem continuous_horiz : Continuous (fun p : QuaternionicHeisenberg n ↦ p.horiz) :=
  continuous_fst.comp homeomorphProd.continuous

/-- Continuity of the vertical coordinate projection `p ↦ p.vert`. -/
@[fun_prop]
theorem continuous_vert : Continuous (fun p : QuaternionicHeisenberg n ↦ p.vert) :=
  continuous_snd.comp homeomorphProd.continuous

/-- `QuaternionicHeisenberg n` is a topological group. -/
instance instIsTopologicalGroup : IsTopologicalGroup (QuaternionicHeisenberg n) where
  continuous_mul := by
    rw [homeomorphProd.isInducing.continuous_iff]
    have hdot : Continuous
        (fun p : QuaternionicHeisenberg n × QuaternionicHeisenberg n ↦
          quatDot p.2.horiz p.1.horiz) :=
      continuous_quatDot.comp
        ((continuous_horiz.comp continuous_snd).prodMk (continuous_horiz.comp continuous_fst))
    have hhoriz : Continuous
        (fun p : QuaternionicHeisenberg n × QuaternionicHeisenberg n ↦
          p.1.horiz + p.2.horiz) :=
      (continuous_horiz.comp continuous_fst).add (continuous_horiz.comp continuous_snd)
    have hvert : Continuous
        (fun p : QuaternionicHeisenberg n × QuaternionicHeisenberg n ↦
          p.1.vert + p.2.vert + (2 : ℝ) • quatIm (quatDot p.2.horiz p.1.horiz)) :=
      ((continuous_vert.comp continuous_fst).add (continuous_vert.comp continuous_snd)).add
        ((quatIm.continuous.comp hdot).const_smul (2 : ℝ))
    simpa only [Function.comp_def, homeomorphProd_apply, mul_horiz, mul_vert] using
      hhoriz.prodMk hvert
  continuous_inv := by
    rw [homeomorphProd.isInducing.continuous_iff]
    simp only [Function.comp_def, homeomorphProd_apply, inv_horiz, inv_vert]
    change Continuous (fun x : QuaternionicHeisenberg n ↦ (-x.horiz, -x.vert))
    exact continuous_horiz.neg.prodMk continuous_vert.neg

private noncomputable def horizEuclideanHomeomorph (n : ℕ) :
    PiLp 2 (fun _ : Fin n ↦ ℍ) ≃ₜ (Fin n → EuclideanSpace ℝ (Fin 4)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℍ)).toHomeomorph.trans
    (Homeomorph.piCongrRight fun _ ↦ Quaternion.linearIsometryEquivTuple.toHomeomorph)

private noncomputable def prodEuclideanHomeomorph (n : ℕ) :
    QuaternionicHeisenberg n ≃ₜ
      (Fin n → EuclideanSpace ℝ (Fin 4)) × EuclideanSpace ℝ (Fin 3) :=
  homeomorphProd.trans ((horizEuclideanHomeomorph n).prodCongr (Homeomorph.refl _))

/-- `QuaternionicHeisenberg n` is second countable. -/
instance instSecondCountableTopology : SecondCountableTopology (QuaternionicHeisenberg n) :=
  (prodEuclideanHomeomorph n).isInducing.secondCountableTopology

/-- `QuaternionicHeisenberg n` is locally compact. -/
instance instLocallyCompactSpace : LocallyCompactSpace (QuaternionicHeisenberg n) :=
  (prodEuclideanHomeomorph n).isClosedEmbedding.locallyCompactSpace

/-- `QuaternionicHeisenberg n` is a proper metric space under the Korányi metric. -/
instance instProperSpace : ProperSpace (QuaternionicHeisenberg n) where
  isCompact_closedBall x r := by
    let B₁ : Set (Fin n → EuclideanSpace ℝ (Fin 4)) :=
      Set.pi Set.univ fun _ : Fin n ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) (max r 0)
    let B₂ : Set (EuclideanSpace ℝ (Fin 3)) :=
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (max r 0 ^ 2)
    have hB : IsCompact (B₁ ×ˢ B₂) :=
      (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    let K : Set (QuaternionicHeisenberg n) :=
      (fun y ↦ x * y) '' ((prodEuclideanHomeomorph n).symm '' (B₁ ×ˢ B₂))
    have hK : IsCompact K :=
      (hB.image (prodEuclideanHomeomorph n).symm.continuous).image
        (isometry_mul_left x).continuous
    refine hK.of_isClosed_subset isClosed_closedBall fun y hy ↦ ?_
    have hd : koranyiNorm (x⁻¹ * y) ≤ r := by
      have hy' : dist y x ≤ r := Metric.mem_closedBall.mp hy
      rwa [dist_eq] at hy'
    have hle : koranyiNorm (x⁻¹ * y) ≤ max r 0 := hd.trans (le_max_left r 0)
    refine ⟨x⁻¹ * y, ⟨prodEuclideanHomeomorph n (x⁻¹ * y), ⟨fun j _ ↦ ?_, ?_⟩, ?_⟩, by simp⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      change ‖Quaternion.linearIsometryEquivTuple ((x⁻¹ * y).horiz.ofLp j)‖ ≤ max r 0
      rw [Quaternion.linearIsometryEquivTuple.norm_map]
      exact (PiLp.norm_apply_le (x⁻¹ * y).horiz j).trans
        ((norm_horiz_le_koranyiNorm _).trans hle)
    · rw [Metric.mem_closedBall, dist_zero_right]
      change ‖(x⁻¹ * y).vert‖ ≤ max r 0 ^ 2
      exact (norm_vert_le_koranyiNorm_sq _).trans (pow_le_pow_left₀ (koranyiNorm_nonneg _) hle 2)
    · exact (prodEuclideanHomeomorph n).symm_apply_apply (x⁻¹ * y)

/-- `QuaternionicHeisenberg n` is a Polish space. -/
instance instPolishSpace : PolishSpace (QuaternionicHeisenberg n) := inferInstance

end TopologyAndProper

end QuaternionicHeisenberg
