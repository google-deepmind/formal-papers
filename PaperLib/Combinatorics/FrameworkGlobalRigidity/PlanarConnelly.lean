module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.GenericRigidity
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.Henneberg
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.GenericRegularValue

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Planar Connelly Sufficiency and Pinning Calculus (under standard Lean axioms)

This file establishes:

1. **Coordinate-flat calculus & Pinning Independence**: strict Fréchet derivatives of rational
   multivariate polynomials, planar squared edge-length polynomials `planarEdgePoly`, planar
   edge-pinning congruence `exists_congruent_pin_pair`, and linear independence of the pinned
   Jacobian rows (`pinning_jacobian_linearIndependent`).
2. **standard Lean axioms Planar Connelly Sufficiency**
   (`isGloballyRigid_of_stressMatrix_rank_planar`): for a
   generic infinitesimally rigid planar framework on $|V| \ge 4$ vertices admitting an equilibrium
   stress of stress-matrix rank $|V| - 3$, the framework is globally rigid in $\mathbb{R}^2$.
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix Topology

namespace EuclideanGeometry

section PlanarPinningCalculus

/-- Flatten a planar configuration `p : V → ℝ²` into a coordinate vector `V × Fin 2 → ℝ`. -/
def flatConfig {V : Type*} (p : V → EuclideanSpace ℝ (Fin 2)) : V × Fin 2 → ℝ :=
  fun x ↦ p x.1 x.2

theorem flatConfig_apply {V : Type*} (p : V → EuclideanSpace ℝ (Fin 2)) (x : V × Fin 2) :
    flatConfig p x = p x.1 x.2 := rfl

/-- Unflatten a coordinate vector `r : V × Fin 2 → ℝ` into a planar configuration `V → ℝ²`. -/
noncomputable def unflatConfig {V : Type*} (r : V × Fin 2 → ℝ) :
    V → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ WithLp.toLp 2 (fun k : Fin 2 ↦ r (i, k))

@[simp] theorem flatConfig_unflatConfig {V : Type*} (r : V × Fin 2 → ℝ) :
    flatConfig (unflatConfig r) = r := rfl

@[simp] theorem unflatConfig_flatConfig {V : Type*} (p : V → EuclideanSpace ℝ (Fin 2)) :
    unflatConfig (flatConfig p) = p := by
  ext i k; rfl

theorem flatConfig_isGenericConfig_iff {V : Type*} (p : V → EuclideanSpace ℝ (Fin 2)) :
    IsGenericConfig p ↔ AlgebraicIndependent ℚ (flatConfig p) := Iff.rfl

/-- Strict Fréchet derivative of a rational multivariate polynomial `P : MvPolynomial σ ℚ`
evaluated on `σ → ℝ`. -/
theorem hasStrictFDerivAt_aeval_mvPolynomial {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℚ) (r : σ → ℝ) :
    HasStrictFDerivAt (fun x : σ → ℝ ↦ (MvPolynomial.aeval x P : ℝ))
      (∑ j : σ, (MvPolynomial.aeval r (MvPolynomial.pderiv j P) : ℝ) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j) r := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hfun : (fun x : σ → ℝ ↦ (MvPolynomial.aeval x (MvPolynomial.C a) : ℝ)) =
        fun _ ↦ algebraMap ℚ ℝ a := by
      ext x; simp
    have hsum : (∑ j : σ, (MvPolynomial.aeval r
          (MvPolynomial.pderiv j (MvPolynomial.C a : MvPolynomial σ ℚ)) : ℝ) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j) = 0 := by
      simp
    rw [hfun, hsum]
    exact hasStrictFDerivAt_const _ r
  | add p q ihp ihq =>
    have hfun : (fun x : σ → ℝ ↦ (MvPolynomial.aeval x (p + q) : ℝ)) =
        (fun x ↦ MvPolynomial.aeval x p) + (fun x ↦ MvPolynomial.aeval x q) := by
      ext x; simp
    have hsum : (∑ j : σ, (MvPolynomial.aeval r (MvPolynomial.pderiv j (p + q)) : ℝ) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j) =
        (∑ j : σ, (MvPolynomial.aeval r (MvPolynomial.pderiv j p) : ℝ) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j) +
        (∑ j : σ, (MvPolynomial.aeval r (MvPolynomial.pderiv j q) : ℝ) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_add, map_add, add_smul]
    rw [hfun, hsum]
    exact ihp.add ihq
  | mul_X p k ih =>
    have hfun : (fun x : σ → ℝ ↦ (MvPolynomial.aeval x (p * MvPolynomial.X k) : ℝ)) =
        (fun x ↦ MvPolynomial.aeval x p * x k) := by
      ext x; simp
    have hX : HasStrictFDerivAt (fun x : σ → ℝ ↦ x k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) k) r :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) k).hasStrictFDerivAt
    have hmul := ih.mul hX
    have hsum : (∑ j : σ, (MvPolynomial.aeval r
          (MvPolynomial.pderiv j (p * MvPolynomial.X k)) : ℝ) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j) =
        (MvPolynomial.aeval r p : ℝ) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) k +
        r k • (∑ j : σ, (MvPolynomial.aeval r (MvPolynomial.pderiv j p) : ℝ) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j) := by
      have h1 : ∀ j : σ, (MvPolynomial.aeval r
            (MvPolynomial.pderiv j (p * MvPolynomial.X k)) : ℝ) =
          MvPolynomial.aeval r p * (if j = k then (1 : ℝ) else 0) +
            r k * MvPolynomial.aeval r (MvPolynomial.pderiv j p) := fun j ↦ by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          MvPolynomial.aeval_X, MvPolynomial.pderiv_X]
        by_cases hjk : j = k
        · subst hjk; simp [mul_comm]
        · simp [hjk, mul_comm]
      simp_rw [h1, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
      congr 1
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [hfun, hsum]
    convert hmul using 1

/-- Squared planar Euclidean edge-length polynomial
`(x_i - x_j)^2 + (y_i - y_j)^2` on `V × Fin 2`. -/
noncomputable def planarEdgePoly {V : Type*} (e : Sym2 V) : MvPolynomial (V × Fin 2) ℚ :=
  Sym2.lift ⟨fun i j ↦
    (MvPolynomial.X (i, (0 : Fin 2)) - MvPolynomial.X (j, (0 : Fin 2))) ^ 2 +
    (MvPolynomial.X (i, (1 : Fin 2)) - MvPolynomial.X (j, (1 : Fin 2))) ^ 2,
    fun _ _ ↦ by ring⟩ e

theorem planarEdgePoly_mk {V : Type*} (i j : V) :
    planarEdgePoly s(i, j) =
      (MvPolynomial.X (i, (0 : Fin 2)) - MvPolynomial.X (j, (0 : Fin 2))) ^ 2 +
      (MvPolynomial.X (i, (1 : Fin 2)) - MvPolynomial.X (j, (1 : Fin 2))) ^ 2 := rfl

theorem aeval_planarEdgePoly {V : Type*} (p : V → EuclideanSpace ℝ (Fin 2)) (i j : V) :
    MvPolynomial.aeval (flatConfig p) (planarEdgePoly s(i, j)) = ‖p i - p j‖ ^ 2 := by
  rw [planarEdgePoly_mk, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [map_add, map_pow, map_sub, MvPolynomial.aeval_X, flatConfig,
    RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
  ring

theorem sum_aeval_pderiv_planarEdgePoly {V : Type*} [Fintype V]
    (p u : V → EuclideanSpace ℝ (Fin 2)) (e : Sym2 V) :
    ∑ x : V × Fin 2,
        MvPolynomial.aeval (flatConfig p) (MvPolynomial.pderiv x (planarEdgePoly e)) *
          flatConfig u x =
      2 * undirectedRigidityRow p e u := by
  classical
  induction e using Sym2.inductionOn with
  | _ i j =>
    have hpderiv : ∀ (k : Fin 2) (x : V × Fin 2),
        MvPolynomial.aeval (flatConfig p)
          (MvPolynomial.pderiv x
            ((MvPolynomial.X (i, k) - MvPolynomial.X (j, k) : MvPolynomial (V × Fin 2) ℚ) ^ 2)) =
        2 * (p i k - p j k) *
          ((if x = (i, k) then (1 : ℝ) else 0) - (if x = (j, k) then (1 : ℝ) else 0)) := by
      intro k x
      have hsq : ((MvPolynomial.X (i, k) - MvPolynomial.X (j, k) :
            MvPolynomial (V × Fin 2) ℚ) ^ 2) =
          (MvPolynomial.X (i, k) - MvPolynomial.X (j, k)) *
          (MvPolynomial.X (i, k) - MvPolynomial.X (j, k)) := sq _
      rw [hsq, Derivation.leibniz, smul_eq_mul, map_add, map_mul,
        map_sub, map_sub, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X,
        map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      have hs1 : MvPolynomial.aeval (flatConfig p)
          (Pi.single (M := fun _ : V × Fin 2 ↦ MvPolynomial (V × Fin 2) ℚ) x 1 (i, k)) =
          if x = (i, k) then (1 : ℝ) else 0 := by
        by_cases hx : x = (i, k)
        · subst hx; simp
        · simp [hx, Ne.symm hx]
      have hs2 : MvPolynomial.aeval (flatConfig p)
          (Pi.single (M := fun _ : V × Fin 2 ↦ MvPolynomial (V × Fin 2) ℚ) x 1 (j, k)) =
          if x = (j, k) then (1 : ℝ) else 0 := by
        by_cases hx : x = (j, k)
        · subst hx; simp
        · simp [hx, Ne.symm hx]
      rw [hs1, hs2]
      simp only [flatConfig]
      ring
    have hterm : ∀ k : Fin 2,
        ∑ x : V × Fin 2,
          MvPolynomial.aeval (flatConfig p)
            (MvPolynomial.pderiv x
              ((MvPolynomial.X (i, k) - MvPolynomial.X (j, k) :
                MvPolynomial (V × Fin 2) ℚ) ^ 2)) * flatConfig u x =
        2 * (p i k - p j k) * (u i k - u j k) := fun k ↦ by
      simp_rw [hpderiv k]
      have hsplit : ∑ x : V × Fin 2,
          2 * (p i k - p j k) *
            ((if x = (i, k) then (1 : ℝ) else 0) - (if x = (j, k) then (1 : ℝ) else 0)) *
            flatConfig u x =
          2 * (p i k - p j k) *
            ((∑ x : V × Fin 2, (if x = (i, k) then (1 : ℝ) else 0) * flatConfig u x) -
             (∑ x : V × Fin 2, (if x = (j, k) then (1 : ℝ) else 0) * flatConfig u x)) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsplit]
      have hsi : ∑ x : V × Fin 2,
          (if x = (i, k) then (1 : ℝ) else 0) * flatConfig u x = u i k := by
        rw [Finset.sum_eq_single (i, k)]
        · simp [flatConfig]
        · intro x _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hsj : ∑ x : V × Fin 2,
          (if x = (j, k) then (1 : ℝ) else 0) * flatConfig u x = u j k := by
        rw [Finset.sum_eq_single (j, k)]
        · simp [flatConfig]
        · intro x _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsi, hsj]
    rw [planarEdgePoly_mk]
    simp_rw [map_add, add_mul, Finset.sum_add_distrib]
    rw [hterm 0, hterm 1, undirectedRigidityRow_mk, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    ring

/-- Planar rigid motion pinning a pair of vertices `(a, b)` of equal distance `‖p a - p b‖ =
‖q a - q b‖` (`p a ≠ p b`) onto `(p a, p b)`. -/
theorem exists_congruent_pin_pair {V : Type*} (p q : V → EuclideanSpace ℝ (Fin 2))
    {a b : V} (hpab : p a ≠ p b) (hdist : ‖p a - p b‖ = ‖q a - q b‖) :
    ∃ q' : V → EuclideanSpace ℝ (Fin 2),
      AreFrameworkCongruent q q' ∧ q' a = p a ∧ q' b = p b := by
  let v := p b - p a
  let w := q b - q a
  let L2 : ℝ := ‖p a - p b‖ ^ 2
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 = L2 := by
    have h1 : ‖p a - p b‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [show p a - p b = -v by simp [v], norm_neg]
    rw [show L2 = ‖p a - p b‖ ^ 2 from rfl, h1, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hw_sq : w 0 ^ 2 + w 1 ^ 2 = L2 := by
    have h1 : ‖p a - p b‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [hdist, show q a - q b = -w by simp [w], norm_neg]
    rw [show L2 = ‖p a - p b‖ ^ 2 from rfl, h1, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hL_ne : L2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpab))
  let c : ℝ := (v 0 * w 0 + v 1 * w 1) / L2
  let s : ℝ := (v 1 * w 0 - v 0 * w 1) / L2
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]
    field_simp [hL_ne]
    nlinarith [hv_sq, hw_sq]
  have hrot0 : c * w 0 - s * w 1 = v 0 := by
    dsimp only [c, s]
    field_simp [hL_ne]
    rw [← hw_sq]; ring
  have hrot1 : s * w 0 + c * w 1 = v 1 := by
    dsimp only [c, s]
    field_simp [hL_ne]
    rw [← hw_sq]; ring
  let R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    WithLp.toLp 2 fun k : Fin 2 ↦
      if k = 0 then c * x 0 - s * x 1 else s * x 0 + c * x 1
  let q' : V → EuclideanSpace ℝ (Fin 2) := fun i ↦ p a + R (q i - q a)
  refine ⟨q', ?_, ?_, ?_⟩
  · rw [areFrameworkCongruent_iff_norm_sub_sq_eq]
    intro i j
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, q', PiLp.add_apply]
    have hR0 : ∀ z : EuclideanSpace ℝ (Fin 2), (R z) 0 = c * z 0 - s * z 1 := fun _ ↦ rfl
    have hR1 : ∀ z : EuclideanSpace ℝ (Fin 2), (R z) 1 = s * z 0 + c * z 1 := fun _ ↦ rfl
    rw [hR0, hR0, hR1, hR1]
    simp only [PiLp.sub_apply]
    have hident :
        ((p a 0 + (c * (q i 0 - q a 0) - s * (q i 1 - q a 1))) -
          (p a 0 + (c * (q j 0 - q a 0) - s * (q j 1 - q a 1)))) *
        ((p a 0 + (c * (q i 0 - q a 0) - s * (q i 1 - q a 1))) -
          (p a 0 + (c * (q j 0 - q a 0) - s * (q j 1 - q a 1)))) +
        ((p a 1 + (s * (q i 0 - q a 0) + c * (q i 1 - q a 1))) -
          (p a 1 + (s * (q j 0 - q a 0) + c * (q j 1 - q a 1)))) *
        ((p a 1 + (s * (q i 0 - q a 0) + c * (q i 1 - q a 1))) -
          (p a 1 + (s * (q j 0 - q a 0) + c * (q j 1 - q a 1)))) =
        (c ^ 2 + s ^ 2) *
          ((q i 0 - q j 0) * (q i 0 - q j 0) + (q i 1 - q j 1) * (q i 1 - q j 1)) := by ring
    rw [hident, hcs, one_mul]
  · ext k
    fin_cases k <;> simp [q', R]
  · ext k
    fin_cases k
    · change p a 0 + (c * w 0 - s * w 1) = p b 0
      rw [hrot0]; simp [v]
    · change p a 1 + (s * w 0 + c * w 1) = p b 1
      rw [hrot1]; simp [v]

/-- **Pinning Independence Lemma**: if `p a ≠ p b`, `s(a, b) ∉ B`, and the rigidity rows of
`insert s(a, b) B` at `p` are linearly independent, then the Jacobian matrix of the pinned
polynomial family `(X (a, 0), X (a, 1), X (b, 0), X (b, 1), (planarEdgePoly e)_{e ∈ B})` at
`flatConfig p` has linearly independent rows. -/
theorem pinning_jacobian_linearIndependent {V : Type*} [Finite V]
    (p : V → EuclideanSpace ℝ (Fin 2)) {a b : V} (hpab : p a ≠ p b)
    (B : Set (Sym2 V)) (habB : s(a, b) ∉ B)
    (hli : LinearIndepOn ℝ (undirectedRigidityRow p) (insert s(a, b) B)) :
    let F : (Bool × Fin 2) ⊕ B → MvPolynomial (V × Fin 2) ℚ :=
      Sum.elim (fun bk ↦ MvPolynomial.X (if bk.1 then b else a, bk.2))
        (fun e ↦ planarEdgePoly e.val)
    LinearIndependent ℝ
      (Matrix.of fun (i : (Bool × Fin 2) ⊕ B) (j : V × Fin 2) ↦
        MvPolynomial.aeval (flatConfig p) (MvPolynomial.pderiv j (F i))).row := by
  classical
  cases nonempty_fintype V
  let _ : Fintype B := (Set.toFinite B).fintype
  intro F
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hpair : ∀ u : V → EuclideanSpace ℝ (Fin 2),
      c (Sum.inl (false, 0)) * u a 0 + c (Sum.inl (false, 1)) * u a 1 +
      (c (Sum.inl (true, 0)) * u b 0 + c (Sum.inl (true, 1)) * u b 1) +
      2 * ∑ e : B, c (Sum.inr e) * undirectedRigidityRow p e.val u = 0 := fun u ↦ by
    have h0 : ∑ x : V × Fin 2,
        (∑ i : (Bool × Fin 2) ⊕ B, c i *
          MvPolynomial.aeval (flatConfig p) (MvPolynomial.pderiv x (F i))) *
        flatConfig u x = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hx := congr_fun hc x
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, Matrix.of_apply,
        smul_eq_mul, Pi.zero_apply] at hx
      rw [hx, zero_mul]
    have hswap : ∑ x : V × Fin 2,
        (∑ i : (Bool × Fin 2) ⊕ B, c i *
          MvPolynomial.aeval (flatConfig p) (MvPolynomial.pderiv x (F i))) *
        flatConfig u x =
        ∑ i : (Bool × Fin 2) ⊕ B, c i *
          ∑ x : V × Fin 2,
            MvPolynomial.aeval (flatConfig p) (MvPolynomial.pderiv x (F i)) *
            flatConfig u x := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hswap, Fintype.sum_sum_type] at h0
    have hvar : ∀ (v : V) (k : Fin 2),
        ∑ x : V × Fin 2,
          MvPolynomial.aeval (flatConfig p)
            (MvPolynomial.pderiv x (MvPolynomial.X (v, k) : MvPolynomial (V × Fin 2) ℚ)) *
            flatConfig u x = u v k := fun v k ↦ by
      rw [Finset.sum_eq_single (v, k)]
      · simp [MvPolynomial.pderiv_X, flatConfig]
      · intro x _ hne
        simp [MvPolynomial.pderiv_X, hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hleft : ∑ bk : Bool × Fin 2, c (Sum.inl bk) *
        ∑ x : V × Fin 2,
          MvPolynomial.aeval (flatConfig p) (MvPolynomial.pderiv x (F (Sum.inl bk))) *
            flatConfig u x =
        c (Sum.inl (false, 0)) * u a 0 + c (Sum.inl (false, 1)) * u a 1 +
        (c (Sum.inl (true, 0)) * u b 0 + c (Sum.inl (true, 1)) * u b 1) := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [F, Sum.elim_inl, Bool.false_eq_true, ↓reduceIte, hvar]
      ring
    have hright : ∑ e : B, c (Sum.inr e) *
        ∑ x : V × Fin 2,
          MvPolynomial.aeval (flatConfig p) (MvPolynomial.pderiv x (F (Sum.inr e))) *
            flatConfig u x =
        2 * ∑ e : B, c (Sum.inr e) * undirectedRigidityRow p e.val u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [F, Sum.elim_inr]
      rw [sum_aeval_pderiv_planarEdgePoly p u e.val]
      ring
    rw [hleft, hright] at h0
    exact h0
  let wa0 : ℝ := c (Sum.inl (false, 0))
  let wa1 : ℝ := c (Sum.inl (false, 1))
  let wb0 : ℝ := c (Sum.inl (true, 0))
  let wb1 : ℝ := c (Sum.inl (true, 1))
  have htr : ∀ (t0 t1 : ℝ), (wa0 + wb0) * t0 + (wa1 + wb1) * t1 = 0 := fun t0 t1 ↦ by
    let u : V → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 (fun k ↦ if k = 0 then t0 else t1)
    have hu := hpair u
    have hrow0 : ∀ e : B, undirectedRigidityRow p e.val u = 0 := fun ⟨e, _⟩ ↦ by
      induction e using Sym2.inductionOn with
      | _ i j => simp [undirectedRigidityRow_mk, u]
    simp only [hrow0, mul_zero, Finset.sum_const_zero, add_zero] at hu
    have hu0 : ∀ v : V, u v 0 = t0 := fun _ ↦ rfl
    have hu1 : ∀ v : V, u v 1 = t1 := fun _ ↦ rfl
    change wa0 * u a 0 + wa1 * u a 1 + (wb0 * u b 0 + wb1 * u b 1) = 0 at hu
    simp only [hu0, hu1] at hu
    linarith
  have hwa0 : wa0 = -wb0 := by have := htr 1 0; linarith
  have hwa1 : wa1 = -wb1 := by have := htr 0 1; linarith
  have hrot : wb0 * (-(p b 1 - p a 1)) + wb1 * (p b 0 - p a 0) = 0 := by
    let u : V → EuclideanSpace ℝ (Fin 2) := fun i ↦
      WithLp.toLp 2 (fun k ↦ if k = 0 then -(p i 1 - p a 1) else p i 0 - p a 0)
    have hu := hpair u
    have hrow0 : ∀ e : B, undirectedRigidityRow p e.val u = 0 := fun ⟨e, _⟩ ↦ by
      induction e using Sym2.inductionOn with
      | _ i j =>
        rw [undirectedRigidityRow_mk, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
        have hu0 : ∀ v : V, u v 0 = -(p v 1 - p a 1) := fun _ ↦ rfl
        have hu1 : ∀ v : V, u v 1 = p v 0 - p a 0 := fun _ ↦ rfl
        rw [hu0 i, hu0 j, hu1 i, hu1 j]
        ring
    simp only [hrow0, mul_zero, Finset.sum_const_zero, add_zero] at hu
    have hua0 : u a 0 = 0 := by change -(p a 1 - p a 1) = 0; ring
    have hua1 : u a 1 = 0 := by change p a 0 - p a 0 = 0; ring
    have hub0 : u b 0 = -(p b 1 - p a 1) := rfl
    have hub1 : u b 1 = p b 0 - p a 0 := rfl
    change wa0 * u a 0 + wa1 * u a 1 + (wb0 * u b 0 + wb1 * u b 1) = 0 at hu
    rw [hua0, hua1, hub0, hub1] at hu
    linarith
  let dx : ℝ := p b 0 - p a 0
  let dy : ℝ := p b 1 - p a 1
  have hrot' : wb0 * (-dy) + wb1 * dx = 0 := hrot
  have hd_ne : dx ^ 2 + dy ^ 2 ≠ 0 := by
    intro h0
    have hdx : dx = 0 := by nlinarith
    have hdy : dy = 0 := by nlinarith
    apply hpab
    ext k; fin_cases k
    · change p a 0 = p b 0; linarith
    · change p a 1 = p b 1; linarith
  let α : ℝ := (wb0 * dx + wb1 * dy) / (dx ^ 2 + dy ^ 2)
  have hwb0 : wb0 = α * dx := by
    dsimp only [α]; field_simp [hd_ne]; linear_combination (-dy) * hrot'
  have hwb1 : wb1 = α * dy := by
    dsimp only [α]; field_simp [hd_ne]; linear_combination dx * hrot'
  let g : (insert s(a, b) B : Set (Sym2 V)) → ℝ := fun e ↦
    if h : e.val = s(a, b) then α else 2 * c (Sum.inr ⟨e.val, by
      rcases e.property with h1 | h2
      · exact (h h1).elim
      · exact h2⟩)
  have hlin_zero : ∑ e : (insert s(a, b) B : Set (Sym2 V)),
      g e • undirectedRigidityRow p e.val = 0 := by
    refine LinearMap.ext fun u ↦ ?_
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    let e0 : (insert s(a, b) B : Set (Sym2 V)) := ⟨s(a, b), Set.mem_insert _ _⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0)]
    have hterm0 : g e0 * undirectedRigidityRow p e0.val u =
        wa0 * u a 0 + wa1 * u a 1 + (wb0 * u b 0 + wb1 * u b 1) := by
      simp only [g, e0, ↓reduceDIte, undirectedRigidityRow_mk, PiLp.inner_apply, Fin.sum_univ_two,
        RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
      rw [hwa0, hwa1, hwb0, hwb1]
      dsimp only [dx, dy]
      ring
    have hsumB : ∑ e ∈ Finset.univ.erase e0, g e * undirectedRigidityRow p e.val u =
        2 * ∑ e : B, c (Sum.inr e) * undirectedRigidityRow p e.val u := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun e he ↦ ⟨e.val, by
        rcases e.property with h1 | h2
        · exact ((Finset.ne_of_mem_erase he) (Subtype.ext h1)).elim
        · exact h2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro e₁ _ e₂ _ h; exact Subtype.ext (congrArg (fun x : B ↦ x.val) h)
      · intro e _
        refine ⟨⟨e.val, Set.mem_insert_of_mem _ e.property⟩, ?_, rfl⟩
        rw [Finset.mem_erase]
        refine ⟨fun h ↦ ?_, Finset.mem_univ _⟩
        have heq : e.val = s(a, b) :=
          congrArg (fun x : (insert s(a, b) B : Set (Sym2 V)) ↦ x.val) h
        exact habB (heq ▸ e.property)
      · intro e he
        have hne : e.val ≠ s(a, b) := fun h ↦ Finset.ne_of_mem_erase he (Subtype.ext h)
        simp only [g, hne, ↓reduceDIte]
        ring
    rw [hterm0, hsumB]
    exact hpair u
  have hg_zero : ∀ e : (insert s(a, b) B : Set (Sym2 V)), g e = 0 :=
    Fintype.linearIndependent_iff.mp hli g hlin_zero
  have hα0 : α = 0 := by
    have h0 := hg_zero ⟨s(a, b), Set.mem_insert _ _⟩
    simp only [g, ↓reduceDIte] at h0
    exact h0
  intro i
  rcases i with ⟨bflag, k⟩ | e
  · cases bflag <;> fin_cases k
    · change wa0 = 0; rw [hwa0, hwb0, hα0]; ring
    · change wa1 = 0; rw [hwa1, hwb1, hα0]; ring
    · change wb0 = 0; rw [hwb0, hα0]; ring
    · change wb1 = 0; rw [hwb1, hα0]; ring
  · have h0 := hg_zero ⟨e.val, Set.mem_insert_of_mem _ e.property⟩
    have hne : e.val ≠ s(a, b) := fun h ↦ habB (h ▸ e.property)
    simp only [g, hne, ↓reduceDIte] at h0
    linarith

end PlanarPinningCalculus

section PlanarConnellyTheorem

/-- Symmetric pullback operator `S` satisfying `⟪x, S y⟫ = ⟪M x, M y⟫ - ⟪x, y⟫`. -/
private lemma exists_symmetric_pullback_diff_planar
    (M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ∃ S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      S.IsSymmetric ∧ ∀ x y : EuclideanSpace ℝ (Fin 2),
        ⟪x, S y⟫_ℝ = ⟪M x, M y⟫_ℝ - ⟪x, y⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun y ↦ ∑ r : Fin 2, (⟪M (b r), M y⟫_ℝ - ⟪b r, y⟫_ℝ) • b r
      map_add' := fun y₁ y₂ ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← add_smul]; congr 1; simp only [map_add, inner_add_right]; ring
      map_smul' := fun c y ↦ by
        simp only [map_smul, real_inner_smul_right, RingHom.id_apply, ← mul_sub, mul_smul,
          Finset.smul_sum] }
  have hxy : ∀ x y : EuclideanSpace ℝ (Fin 2),
      ⟪x, S y⟫_ℝ = ⟪M x, M y⟫_ℝ - ⟪x, y⟫_ℝ := fun x y ↦ by
    have hx : x = ∑ r : Fin 2, (b.repr x).ofLp r • b r := (b.sum_repr x).symm
    have hMx : M x = ∑ r : Fin 2, (b.repr x).ofLp r • M (b r) := by
      conv_lhs => rw [hx]
      rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦ map_smul M _ _
    have hlhs : ⟪x, S y⟫_ℝ =
        ∑ r : Fin 2, (b.repr x).ofLp r * (⟪M (b r), M y⟫_ℝ - ⟪b r, y⟫_ℝ) := by
      dsimp only [S, LinearMap.coe_mk, AddHom.coe_mk]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [real_inner_smul_right, b.repr_apply_apply, real_inner_comm (b r) x, mul_comm]
    rw [hlhs]
    conv_rhs => rw [hMx]
    conv_rhs => enter [2]; rw [hx]
    simp only [sum_inner, real_inner_smul_left, ← Finset.sum_sub_distrib, mul_sub]
  refine ⟨S, fun x y ↦ ?_, hxy⟩
  rw [real_inner_comm y (S x), hxy y x, hxy x y,
    real_inner_comm (M x) (M y), real_inner_comm x y]

/-- Three non-collinear directions from a degree-`≥ 3` vertex in a planar generic framework force
every symmetric operator vanishing on edge directions to vanish (`HasRigidEdgeDirections`). -/
theorem hasRigidEdgeDirections_of_exists_three_neighbors {V : Type*}
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (hp : IsGenericConfig p)
    (h3 : ∃ v w₁ w₂ w₃ : V, w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧
      G.Adj v w₁ ∧ G.Adj v w₂ ∧ G.Adj v w₃) :
    HasRigidEdgeDirections G p := by
  obtain ⟨v, w₁, w₂, w₃, h12, h13, h23, ha1, ha2, ha3⟩ := h3
  refine hasRigidEdgeDirections_of_eq_zero fun S hS hadj ↦ ?_
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let s00 : ℝ := ⟪b 0, S (b 0)⟫_ℝ
  let s01 : ℝ := ⟪b 0, S (b 1)⟫_ℝ
  let s11 : ℝ := ⟪b 1, S (b 1)⟫_ℝ
  have hs10 : ⟪b 1, S (b 0)⟫_ℝ = s01 := by
    rw [real_inner_comm, hS (b 0) (b 1)]
  have hquad : ∀ z : EuclideanSpace ℝ (Fin 2),
      ⟪z, S z⟫_ℝ = s00 * z 0 ^ 2 + 2 * s01 * (z 0 * z 1) + s11 * z 1 ^ 2 := fun z ↦ by
    have hz : z = z 0 • b 0 + z 1 • b 1 := by
      ext k; fin_cases k <;> simp [b, EuclideanSpace.basisFun_apply]
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hs10]
    dsimp only [s00, s01, s11]
    ring
  have hcross : ∀ (u w : V), u ≠ w → G.Adj v u → G.Adj v w →
      (p v 0 - p u 0) * (p v 1 - p w 1) - (p v 0 - p w 0) * (p v 1 - p u 1) ≠ 0 := by
    classical
    intro u w huw hau haw hzero
    let s : Finset V := {v, u, w}
    have hs_card : s.card ≤ 2 + 1 := by
      have h1 : s.card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))
      omega
    have haff : AffineIndependent ℝ (fun x : s ↦ p x.val) := hp.inGeneralPosition s hs_card
    let x0 : s := ⟨v, by simp [s]⟩
    let x1 : s := ⟨u, by simp [s]⟩
    let x2 : s := ⟨w, by simp [s]⟩
    have hli : LinearIndependent ℝ (fun i : {x : s // x ≠ x0} ↦ p i.val.val - p v) :=
      (affineIndependent_iff_linearIndependent_vsub ℝ (fun x : s ↦ p x.val) x0).mp haff
    let d1 : EuclideanSpace ℝ (Fin 2) := p u - p v
    let d2 : EuclideanSpace ℝ (Fin 2) := p w - p v
    have hdet0 : d1 0 * d2 1 - d2 0 * d1 1 = 0 := by
      change (p u 0 - p v 0) * (p w 1 - p v 1) - (p w 0 - p v 0) * (p u 1 - p v 1) = 0
      linarith
    have hd1_ne : d1 ≠ 0 := sub_ne_zero.mpr ((hp.injective (by decide)).ne hau.ne.symm)
    have hdep : ∃ a1 a2 : ℝ, (a1 ≠ 0 ∨ a2 ≠ 0) ∧ a1 • d1 + a2 • d2 = 0 := by
      by_cases hx : d1 0 ≠ 0
      · refine ⟨d2 0, -d1 0, Or.inr (neg_ne_zero.mpr hx), ?_⟩
        ext k; fin_cases k
        · change d2 0 * d1 0 + -d1 0 * d2 0 = 0; ring
        · change d2 0 * d1 1 + -d1 0 * d2 1 = 0; linarith
      · push Not at hx
        have hy : d1 1 ≠ 0 := by
          intro hy; apply hd1_ne; ext k; fin_cases k <;> assumption
        refine ⟨d2 1, -d1 1, Or.inr (neg_ne_zero.mpr hy), ?_⟩
        ext k; fin_cases k
        · change d2 1 * d1 0 + -d1 1 * d2 0 = 0; linarith
        · change d2 1 * d1 1 + -d1 1 * d2 1 = 0; ring
    obtain ⟨a1, a2, hne, hsum⟩ := hdep
    let i1 : {x : s // x ≠ x0} := ⟨x1, fun h ↦ hau.ne.symm (congrArg Subtype.val h)⟩
    let i2 : {x : s // x ≠ x0} := ⟨x2, fun h ↦ haw.ne.symm (congrArg Subtype.val h)⟩
    have hi12 : i1 ≠ i2 := fun h ↦ huw (congrArg (fun t : {x : s // x ≠ x0} ↦ t.val.val) h)
    let c : {x : s // x ≠ x0} → ℝ := fun i ↦ if i = i1 then a1 else if i = i2 then a2 else 0
    have hlin0 : ∑ i : {x : s // x ≠ x0}, c i • (p i.val.val - p v) = 0 := by
      have hsupp : ∀ i : {x : s // x ≠ x0}, i ∉ ({i1, i2} : Finset _) →
          c i • (p i.val.val - p v) = 0 := fun i hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [c, hi.1, hi.2]
      rw [← Finset.sum_subset (Finset.subset_univ ({i1, i2} : Finset _))
        (fun i _ hi ↦ hsupp i hi), Finset.sum_pair hi12]
      simpa [c, hi12.symm, i1, i2, x1, x2, d1, d2] using hsum
    have h0 := Fintype.linearIndependent_iff.mp hli c hlin0
    rcases hne with h1 | h2
    · exact h1 (by simpa [c] using h0 i1)
    · exact h2 (by simpa [c, hi12.symm] using h0 i2)
  let x1 := p v 0 - p w₁ 0; let y1 := p v 1 - p w₁ 1
  let x2 := p v 0 - p w₂ 0; let y2 := p v 1 - p w₂ 1
  let x3 := p v 0 - p w₃ 0; let y3 := p v 1 - p w₃ 1
  have heq1 : s00 * x1 ^ 2 + (2 * s01) * (x1 * y1) + s11 * y1 ^ 2 = 0 := by
    have h := hadj ha1; rw [hquad] at h; simp only [PiLp.sub_apply] at h
    dsimp only [x1, y1]; linarith
  have heq2 : s00 * x2 ^ 2 + (2 * s01) * (x2 * y2) + s11 * y2 ^ 2 = 0 := by
    have h := hadj ha2; rw [hquad] at h; simp only [PiLp.sub_apply] at h
    dsimp only [x2, y2]; linarith
  have heq3 : s00 * x3 ^ 2 + (2 * s01) * (x3 * y3) + s11 * y3 ^ 2 = 0 := by
    have h := hadj ha3; rw [hquad] at h; simp only [PiLp.sub_apply] at h
    dsimp only [x3, y3]; linarith
  have hc12 : x1 * y2 - x2 * y1 ≠ 0 := hcross w₁ w₂ h12 ha1 ha2
  have hc13 : x1 * y3 - x3 * y1 ≠ 0 := hcross w₁ w₃ h13 ha1 ha3
  have hc23 : x2 * y3 - x3 * y2 ≠ 0 := hcross w₂ w₃ h23 ha2 ha3
  let D : ℝ := (x1 * y2 - x2 * y1) * (x1 * y3 - x3 * y1) * (x2 * y3 - x3 * y2)
  have hD_ne : D ≠ 0 := mul_ne_zero (mul_ne_zero hc12 hc13) hc23
  have hs00_eq : D * s00 = 0 := by
    have hident : D * s00 =
        (x2 * y2 * y3 ^ 2 - x3 * y3 * y2 ^ 2) *
          (s00 * x1 ^ 2 + (2 * s01) * (x1 * y1) + s11 * y1 ^ 2) +
        (x3 * y3 * y1 ^ 2 - x1 * y1 * y3 ^ 2) *
          (s00 * x2 ^ 2 + (2 * s01) * (x2 * y2) + s11 * y2 ^ 2) +
        (x1 * y1 * y2 ^ 2 - x2 * y2 * y1 ^ 2) *
          (s00 * x3 ^ 2 + (2 * s01) * (x3 * y3) + s11 * y3 ^ 2) := by
      dsimp only [D]; ring
    rw [hident, heq1, heq2, heq3]; ring
  have hs01_eq : D * (2 * s01) = 0 := by
    have hident : D * (2 * s01) =
        (x3 ^ 2 * y2 ^ 2 - x2 ^ 2 * y3 ^ 2) *
          (s00 * x1 ^ 2 + (2 * s01) * (x1 * y1) + s11 * y1 ^ 2) +
        (x1 ^ 2 * y3 ^ 2 - x3 ^ 2 * y1 ^ 2) *
          (s00 * x2 ^ 2 + (2 * s01) * (x2 * y2) + s11 * y2 ^ 2) +
        (x2 ^ 2 * y1 ^ 2 - x1 ^ 2 * y2 ^ 2) *
          (s00 * x3 ^ 2 + (2 * s01) * (x3 * y3) + s11 * y3 ^ 2) := by
      dsimp only [D]; ring
    rw [hident, heq1, heq2, heq3]; ring
  have hs11_eq : D * s11 = 0 := by
    have hident : D * s11 =
        (x2 ^ 2 * (x3 * y3) - x3 ^ 2 * (x2 * y2)) *
          (s00 * x1 ^ 2 + (2 * s01) * (x1 * y1) + s11 * y1 ^ 2) +
        (x3 ^ 2 * (x1 * y1) - x1 ^ 2 * (x3 * y3)) *
          (s00 * x2 ^ 2 + (2 * s01) * (x2 * y2) + s11 * y2 ^ 2) +
        (x1 ^ 2 * (x2 * y2) - x2 ^ 2 * (x1 * y1)) *
          (s00 * x3 ^ 2 + (2 * s01) * (x3 * y3) + s11 * y3 ^ 2) := by
      dsimp only [D]; ring
    rw [hident, heq1, heq2, heq3]; ring
  have hs00 : s00 = 0 := (mul_eq_zero.mp hs00_eq).resolve_left hD_ne
  have hs01 : s01 = 0 := by
    have h := (mul_eq_zero.mp hs01_eq).resolve_left hD_ne; linarith
  have hs11 : s11 = 0 := (mul_eq_zero.mp hs11_eq).resolve_left hD_ne
  ext z k
  have hS0 : ∀ j : Fin 2, S (b j) = 0 := fun j ↦ by
    ext r
    have hr : (S (b j)) r = ⟪b r, S (b j)⟫_ℝ := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      fin_cases r <;> simp [b, EuclideanSpace.basisFun_apply]
    rw [hr]
    fin_cases r <;> fin_cases j
    · exact hs00
    · exact hs01
    · change ⟪b 1, S (b 0)⟫_ℝ = 0; rw [hs10]; exact hs01
    · exact hs11
  have hz : z = z 0 • b 0 + z 1 • b 1 := by
    ext r; fin_cases r <;> simp [b, EuclideanSpace.basisFun_apply]
  rw [hz, map_add, map_smul, map_smul, hS0 0, hS0 1]
  simp

/-- Helper: a square matrix with linearly independent rows induces a continuous linear equivalence
on `σ → ℝ`. -/
private noncomputable def continuousLinearEquivOfLinearIndependentRows {σ : Type*} [Fintype σ]
    (J : Matrix σ σ ℝ) (hJ : LinearIndependent ℝ J.row) :
    (σ → ℝ) ≃L[ℝ] (σ → ℝ) := by
  have hsurj : Function.Surjective J.mulVecLin := hJ.mulVec_surjective
  have hbij : Function.Bijective J.mulVecLin :=
    ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
  let e : (σ → ℝ) ≃ₗ[ℝ] (σ → ℝ) := LinearEquiv.ofBijective J.mulVecLin hbij
  exact e.toContinuousLinearEquivOfContinuous e.toLinearMap.continuous_of_finiteDimensional

/-- **standard Lean axioms Planar Connelly Sufficiency**: if $|V| \ge 4$, $p \colon V \to
\mathbb{R}^2$ is
generic, $(G, p)$ is infinitesimally rigid, and $\omega$ is an equilibrium stress of $(G, p)$
whose stress matrix has maximal rank $|V| - 3$, then $(G, p)$ is globally rigid in
$\mathbb{R}^2$. -/
theorem isGloballyRigid_of_stressMatrix_rank_planar {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (hV : 4 ≤ Fintype.card V) (hp : IsGenericConfig p)
    (hrig : IsInfinitesimallyRigid G p)
    {ω : V → V → ℝ} (hω : IsEquilibriumStress G p ω)
    (hrank : (stressMatrix ω).rank = Fintype.card V - 3) :
    IsGloballyRigid G p := by
  classical
  have htop : affineSpan ℝ (Set.range p) = ⊤ := hp.affineSpan_eq_top (by omega)
  have hedge_ge : 2 * Fintype.card V - 3 ≤ Nat.card G.edgeSet := by
    simpa [mul_comm] using hrig.card_edgeSet_ge htop
  -- First, find a vertex of degree ≥ 3 for HasRigidEdgeDirections
  have hdeg3 : ∃ v : V, 3 ≤ G.degree v := by
    by_contra hall
    push Not at hall
    have hsum_le : ∑ v : V, G.degree v ≤ 2 * Fintype.card V := by
      calc ∑ v : V, G.degree v
          ≤ ∑ _v : V, 2 := Finset.sum_le_sum fun v _ ↦ by have := hall v; omega
        _ = 2 * Fintype.card V := by simp [mul_comm]
    have hhand := G.sum_degrees_eq_twice_card_edges
    rw [Nat.card_eq_fintype_card, G.card_edgeSet] at hedge_ge
    omega
  have hred : HasRigidEdgeDirections G p := by
    obtain ⟨v, hv⟩ := hdeg3
    have h3 : 3 ≤ (G.neighborFinset v).card := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hv
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq h3
    obtain ⟨w₁, w₂, w₃, h12, h13, h23, hs_eq⟩ := Finset.card_eq_three.mp hs_card
    have hmem : ∀ w ∈ ({w₁, w₂, w₃} : Finset V), G.Adj v w := fun w hw ↦
      (G.mem_neighborFinset v w).mp (hs_sub (hs_eq.symm ▸ hw))
    exact hasRigidEdgeDirections_of_exists_three_neighbors hp
      ⟨v, w₁, w₂, w₃, h12, h13, h23, hmem w₁ (by simp), hmem w₂ (by simp), hmem w₃ (by simp)⟩
  -- Pick an edge s(a, b) ∈ G.edgeSet
  obtain ⟨⟨e_ab, he_ab⟩⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card G.edgeSet)).1
  induction e_ab using Sym2.inductionOn with
  | _ a b =>
  have hab : G.Adj a b := he_ab
  have hpab : p a ≠ p b := (hp.injective (by decide)).ne hab.ne
  -- Extend {s(a, b)} to a base B₀ of G.rigidityMatroid 2
  have hind_ab : (G.rigidityMatroid 2).Indep {s(a, b)} := by
    rw [G.rigidityMatroid_indep_iff_of_isGenericConfig hp]
    refine ⟨Set.singleton_subset_iff.mpr he_ab, ?_⟩
    rw [linearIndepOn_singleton_iff]
    intro hzero
    let u : V → EuclideanSpace ℝ (Fin 2) := Pi.single a (p a - p b)
    have hval := congrArg (fun φ : (V → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ ↦ φ u) hzero
    simp only [undirectedRigidityRow_mk, LinearMap.zero_apply, u, Pi.single_eq_same,
      Pi.single_apply, hab.ne.symm, ↓reduceIte, sub_zero, real_inner_self_eq_norm_sq,
      sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hval
    exact hpab hval
  obtain ⟨B₀, hB₀_base, hab_B₀⟩ := hind_ab.exists_isBase_superset
  have hrkG : G.rigidityRank 2 = 2 * Fintype.card V - 3 := by
    have h := (G.isInfinitesimallyRigid_iff_rigidityRank_of_isGenericConfig (by omega) hp).mp hrig
    have hch : (2 + 1).choose 2 = 3 := by decide
    omega
  have hB₀_ncard : B₀.ncard = 2 * Fintype.card V - 3 := by
    rw [← hrkG, SimpleGraph.rigidityRank_def, hB₀_base.ncard_eq_rank]
  let B : Set (Sym2 V) := B₀ \ {s(a, b)}
  have habB : s(a, b) ∉ B := fun h ↦ h.2 rfl
  have hB_ins : insert s(a, b) B = B₀ :=
    Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem (hab_B₀ rfl))
  have hB_sub : B ⊆ G.edgeSet := fun e he ↦ hB₀_base.subset_ground he.1
  have hB_ncard : B.ncard = 2 * Fintype.card V - 4 := by
    have hfin : B.Finite := Set.toFinite B
    have h1 : (insert s(a, b) B).ncard = B.ncard + 1 := Set.ncard_insert_of_notMem habB hfin
    rw [hB_ins, hB₀_ncard] at h1
    omega
  have hli_B₀ : LinearIndepOn ℝ (undirectedRigidityRow p) (insert s(a, b) B) := by
    rw [hB_ins]
    exact ((G.rigidityMatroid_indep_iff_of_isGenericConfig hp).mp hB₀_base.indep).2
  let _ : Fintype B := (Set.toFinite B).fintype
  have hcardB : Fintype.card B = 2 * Fintype.card V - 4 := by
    rw [← Set.toFinset_card B, ← Set.ncard_eq_toFinset_card' B, hB_ncard]
  have hcard_eq : Fintype.card (V × Fin 2) = Fintype.card ((Bool × Fin 2) ⊕ B) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Fintype.card_bool, hcardB]
    omega
  let eIdx : (V × Fin 2) ≃ ((Bool × Fin 2) ⊕ B) := Fintype.equivOfCardEq hcard_eq
  let F₀ : (Bool × Fin 2) ⊕ B → MvPolynomial (V × Fin 2) ℚ :=
    Sum.elim (fun bk ↦ MvPolynomial.X (if bk.1 then b else a, bk.2))
      (fun e ↦ planarEdgePoly e.val)
  let F : (V × Fin 2) → MvPolynomial (V × Fin 2) ℚ := fun i ↦ F₀ (eIdx i)
  have hJp₀ : LinearIndependent ℝ
      (Matrix.of fun (i : (Bool × Fin 2) ⊕ B) (j : V × Fin 2) ↦
        MvPolynomial.aeval (flatConfig p) (MvPolynomial.pderiv j (F₀ i))).row :=
    pinning_jacobian_linearIndependent p hpab B habB hli_B₀
  have hJp : LinearIndependent ℝ
      (Matrix.of fun (i j : V × Fin 2) ↦
        MvPolynomial.aeval (flatConfig p) (MvPolynomial.pderiv j (F i))).row :=
    hJp₀.comp eIdx eIdx.injective
  have hFp_indep : AlgebraicIndependent ℚ
      (fun i : V × Fin 2 ↦ MvPolynomial.aeval (flatConfig p) (F i)) :=
    algebraicIndependent_aeval_of_jacobian_linearIndependent F hp hJp
  -- Now take an arbitrary G-equivalent configuration q
  intro q hEq
  have hdist_ab : ‖p a - p b‖ = ‖q a - q b‖ := hEq hab
  obtain ⟨q', hqq', hq'a, hq'b⟩ := exists_congruent_pin_pair p q hpab hdist_ab
  have hEq' : AreFrameworkEquivalent G p q' := hEq.trans (hqq'.areFrameworkEquivalent G)
  have hF_eq : ∀ i : V × Fin 2,
      MvPolynomial.aeval (flatConfig q') (F i) = MvPolynomial.aeval (flatConfig p) (F i) := by
    intro i
    dsimp only [F, F₀]
    rcases eIdx i with ⟨bflag, k⟩ | ⟨e, heB⟩
    · cases bflag <;> simp [flatConfig, hq'a, hq'b]
    · induction e using Sym2.inductionOn with
      | _ u v =>
        simp only [Sum.elim_inr, aeval_planarEdgePoly]
        have huv : G.Adj u v := hB_sub heB
        rw [(areFrameworkEquivalent_iff_norm_sub_sq_eq.mp hEq' huv).symm]
  have hJq : LinearIndependent ℝ
      (Matrix.of fun (i j : V × Fin 2) ↦
        MvPolynomial.aeval (flatConfig q') (MvPolynomial.pderiv j (F i))).row :=
    generic_jacobian_linearIndependent_rows F hp hJp hF_eq
  -- Build evalF and its strict Fréchet derivatives at p and q'
  let evalF : (V × Fin 2 → ℝ) → (V × Fin 2 → ℝ) :=
    fun r i ↦ MvPolynomial.aeval r (F i)
  let Jmat : (V × Fin 2 → ℝ) → Matrix (V × Fin 2) (V × Fin 2) ℝ := fun r ↦
    Matrix.of fun i j ↦ MvPolynomial.aeval r (MvPolynomial.pderiv j (F i))
  have hderiv_evalF : ∀ r : V × Fin 2 → ℝ,
      HasStrictFDerivAt evalF
        ((Jmat r).mulVecLin.toContinuousLinearMap) r := fun r ↦ by
    have hpi := hasStrictFDerivAt_pi.mpr fun i ↦ hasStrictFDerivAt_aeval_mvPolynomial (F i) r
    convert hpi using 1
    ext v i
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, Jmat, Matrix.of_apply, ContinuousLinearMap.pi_apply, FunLike.coe_sum,
      Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
  let L_p : (V × Fin 2 → ℝ) ≃L[ℝ] (V × Fin 2 → ℝ) :=
    continuousLinearEquivOfLinearIndependentRows (Jmat (flatConfig p)) hJp
  let L_q : (V × Fin 2 → ℝ) ≃L[ℝ] (V × Fin 2 → ℝ) :=
    continuousLinearEquivOfLinearIndependentRows (Jmat (flatConfig q')) hJq
  have hF_p : HasStrictFDerivAt evalF (L_p : (V × Fin 2 → ℝ) →L[ℝ] (V × Fin 2 → ℝ))
      (flatConfig p) := by
    convert hderiv_evalF (flatConfig p) using 1
    ext v i; rfl
  have hF_q : HasStrictFDerivAt evalF (L_q : (V × Fin 2 → ℝ) →L[ℝ] (V × Fin 2 → ℝ))
      (flatConfig q') := by
    convert hderiv_evalF (flatConfig q') using 1
    ext v i; rfl
  let invF : (V × Fin 2 → ℝ) → (V × Fin 2 → ℝ) := hF_q.localInverse evalF L_q (flatConfig q')
  let Ψ : (V × Fin 2 → ℝ) → (V × Fin 2 → ℝ) := invF ∘ evalF
  have heval_eq : evalF (flatConfig q') = evalF (flatConfig p) := funext hF_eq
  have hΨ_p : Ψ (flatConfig p) = flatConfig q' := by
    dsimp only [Ψ, invF, Function.comp_apply]
    rw [← heval_eq]
    exact hF_q.localInverse_apply_image
  have hinv_deriv : HasStrictFDerivAt invF
      (L_q.symm : (V × Fin 2 → ℝ) →L[ℝ] (V × Fin 2 → ℝ)) (evalF (flatConfig p)) := by
    rw [← heval_eq]
    exact hF_q.to_localInverse
  have hΨ_deriv : HasStrictFDerivAt Ψ
      ((L_q.symm.toContinuousLinearMap).comp L_p.toContinuousLinearMap) (flatConfig p) :=
    hinv_deriv.comp (flatConfig p) hF_p
  have hΨ_cont : ContinuousAt Ψ (flatConfig p) := hΨ_deriv.continuousAt
  have hΨ_F : ∀ᶠ r in nhds (flatConfig p),
      ∀ i : V × Fin 2, MvPolynomial.aeval (Ψ r) (F i) = MvPolynomial.aeval r (F i) := by
    have hright : ∀ᶠ y in nhds (evalF (flatConfig p)), evalF (invF y) = y := by
      rw [← heval_eq]; exact hF_q.eventually_right_inverse
    filter_upwards [hF_p.continuousAt.eventually hright] with r hr i
    exact congr_fun hr i
  -- By Local Algebraic Relation Uniqueness, every edge polynomial is preserved by Ψ near p!
  have hΨ_edge : ∀ (i j : V), G.Adj i j →
      ∀ᶠ r in nhds (flatConfig p),
        MvPolynomial.aeval (Ψ r) (planarEdgePoly s(i, j)) =
          MvPolynomial.aeval r (planarEdgePoly s(i, j)) := fun i j hij ↦ by
    refine eventually_eq_of_algebraic_dependence_at_generic F (planarEdgePoly s(i, j)) hp
      hFp_indep hΨ_cont hΨ_F ?_
    change MvPolynomial.aeval (Ψ (flatConfig p)) (planarEdgePoly s(i, j)) =
      MvPolynomial.aeval (flatConfig p) (planarEdgePoly s(i, j))
    rw [hΨ_p, aeval_planarEdgePoly, aeval_planarEdgePoly]
    exact (areFrameworkEquivalent_iff_norm_sub_sq_eq.mp hEq' hij).symm
  -- Stress energy E(r) = ∑ i j, ω i j * planarEdgePoly s(i, j) satisfies E(Ψ r) = E r near p
  let E : (V × Fin 2 → ℝ) → ℝ := fun r ↦
    ∑ i : V, ∑ j : V, ω i j * MvPolynomial.aeval r (planarEdgePoly s(i, j))
  have hE_eq : ∀ᶠ r in nhds (flatConfig p), E (Ψ r) = E r := by
    have hall : ∀ᶠ r in nhds (flatConfig p),
        ∀ ij ∈ (Finset.univ : Finset (V × V)),
          ω ij.1 ij.2 * MvPolynomial.aeval (Ψ r) (planarEdgePoly s(ij.1, ij.2)) =
            ω ij.1 ij.2 * MvPolynomial.aeval r (planarEdgePoly s(ij.1, ij.2)) := by
      rw [Filter.eventually_all_finset]
      rintro ⟨i, j⟩ _
      by_cases hij : G.Adj i j
      · filter_upwards [hΨ_edge i j hij] with r hr
        rw [hr]
      · filter_upwards with r
        rw [hω.isFrameworkStress.eq_zero_of_not_adj hij, zero_mul, zero_mul]
    filter_upwards [hall] with r hr
    dsimp only [E]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      hr (i, j) (Finset.mem_univ _)
  -- Compute Fréchet derivative of E at any configuration x
  let dE : (V → EuclideanSpace ℝ (Fin 2)) → (V × Fin 2 → ℝ) →L[ℝ] ℝ := fun x ↦
    ∑ i : V, ∑ j : V, ω i j •
      (∑ k : V × Fin 2,
        (MvPolynomial.aeval (flatConfig x)
          (MvPolynomial.pderiv k (planarEdgePoly s(i, j))) : ℝ) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V × Fin 2 ↦ ℝ) k)
  have hE_fderiv : ∀ x : V → EuclideanSpace ℝ (Fin 2),
      HasFDerivAt E (dE x) (flatConfig x) := fun x ↦ by
    refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
    exact (hasStrictFDerivAt_aeval_mvPolynomial (planarEdgePoly s(i, j))
      (flatConfig x)).hasFDerivAt.const_mul (ω i j)
  have hdE_apply : ∀ (x u : V → EuclideanSpace ℝ (Fin 2)),
      dE x (flatConfig u) = 4 * ∑ i : V, ⟪u i, ∑ j : V, ω i j • (x i - x j)⟫_ℝ := fun x u ↦ by
    have h1 : dE x (flatConfig u) =
        ∑ i : V, ∑ j : V, ω i j * (2 * undirectedRigidityRow x s(i, j) u) := by
      dsimp only [dE]
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sum_aeval_pderiv_planarEdgePoly x u s(i, j)]
    rw [h1]
    have h2 : ∑ i : V, ∑ j : V, ω i j * (2 * undirectedRigidityRow x s(i, j) u) =
        2 * ∑ i : V, ∑ j : V, ω i j * ⟪x i - x j, u i - u j⟫_ℝ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [undirectedRigidityRow_mk]; ring
    rw [h2, hω.isFrameworkStress.sum_inner_sub_eq_two_mul_sum_inner x u]
    ring
  have hdE_p : dE p = 0 := by
    ext v
    have hv := hdE_apply p (unflatConfig v)
    rw [flatConfig_unflatConfig] at hv
    rw [hv]
    simp [hω.sum_smul_sub_eq_zero]
  have hcomp : HasFDerivAt (fun r ↦ E (Ψ r))
      ((dE q').comp ((L_q.symm.toContinuousLinearMap).comp L_p.toContinuousLinearMap))
      (flatConfig p) := by
    have h1 : HasFDerivAt E (dE q') (Ψ (flatConfig p)) := by
      rw [hΨ_p]; exact hE_fderiv q'
    exact h1.comp (flatConfig p) hΨ_deriv.hasFDerivAt
  have hcomp_eq : (dE q').comp ((L_q.symm.toContinuousLinearMap).comp L_p.toContinuousLinearMap) =
      dE p :=
    hcomp.unique ((hE_fderiv p).congr_of_eventuallyEq hE_eq)
  have hdE_q : dE q' = 0 := by
    ext v
    let w : V × Fin 2 → ℝ := L_p.symm (L_q v)
    have h1 := congrArg (fun f : (V × Fin 2 → ℝ) →L[ℝ] ℝ ↦ f w) hcomp_eq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hdE_p,
      zero_apply, w, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.symm_apply_apply] at h1
    exact h1
  -- Deduce that ω is an equilibrium stress of (G, q')
  have hω_q' : IsEquilibriumStress G q' ω := by
    refine ⟨hω.isFrameworkStress, fun i₀ ↦ ?_⟩
    let w : EuclideanSpace ℝ (Fin 2) := ∑ j : V, ω i₀ j • (q' i₀ - q' j)
    let u : V → EuclideanSpace ℝ (Fin 2) := Pi.single i₀ w
    have h0 : dE q' (flatConfig u) = 0 := by rw [hdE_q]; rfl
    rw [hdE_apply q' u] at h0
    have hsum : ∑ i : V, ⟪u i, ∑ j : V, ω i j • (q' i - q' j)⟫_ℝ = ⟪w, w⟫_ℝ := by
      rw [Finset.sum_eq_single i₀]
      · simp [u, w]
      · intro i _ hne; simp [u, hne]
      · intro hm; exact (hm (Finset.mem_univ i₀)).elim
    rw [hsum] at h0
    have hww : ⟪w, w⟫_ℝ = 0 := by linarith
    exact inner_self_eq_zero.mp hww
  -- By ker(Ω(ω)) = range(stressAffineEvalMap p), q' is an affine image of p
  have hker_eq := ker_stressMatrix_eq_range_stressAffineEvalMap htop hω hrank
  have hq'_coord : ∀ k : Fin 2, ∃ φ : (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) × ℝ,
      ∀ i : V, q' i k = φ.1 (p i) + φ.2 := fun k ↦ by
    have hmem : (fun i : V ↦ q' i k) ∈ LinearMap.ker (stressMatrix ω).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      have hproj := (hω.isFrameworkStress.isEquilibriumStress_iff_dual_mulVec_eq_zero.mp hω_q')
        (EuclideanSpace.proj k).toLinearMap
      simpa [Function.comp_def] using hproj
    rw [hker_eq] at hmem
    obtain ⟨φ, hφ⟩ := hmem
    exact ⟨φ, fun i ↦ (congr_fun hφ i).symm⟩
  obtain ⟨φ0, hφ0⟩ := hq'_coord 0
  obtain ⟨φ1, hφ1⟩ := hq'_coord 1
  let M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then φ0.1 x else φ1.1 x)
      map_add' := fun x y ↦ by ext k; fin_cases k <;> simp [map_add]
      map_smul' := fun c x ↦ by ext k; fin_cases k <;> simp [map_smul] }
  let t : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then φ0.2 else φ1.2)
  have haff_q' : ∀ i : V, q' i = M (p i) + t := fun i ↦ by
    ext k; fin_cases k
    · simpa [M, t] using hφ0 i
    · simpa [M, t] using hφ1 i
  obtain ⟨S, hS_symm, hS_eq⟩ := exists_symmetric_pullback_diff_planar M
  have hS_edges : ∀ ⦃i j : V⦄, G.Adj i j → ⟪p i - p j, S (p i - p j)⟫_ℝ = 0 := fun i j hij ↦ by
    rw [hS_eq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hdiff : M (p i - p j) = q' i - q' j := by
      rw [map_sub, haff_q' i, haff_q' j]; abel
    rw [hdiff, areFrameworkEquivalent_iff_norm_sub_sq_eq.mp hEq' hij, sub_self]
  have hpq' : AreFrameworkCongruent p q' := by
    rw [areFrameworkCongruent_iff_norm_sub_sq_eq]
    intro i j
    have h0 := hred S hS_symm hS_edges i j
    rw [hS_eq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h0
    have hdiff : M (p i - p j) = q' i - q' j := by
      rw [map_sub, haff_q' i, haff_q' j]; abel
    rw [hdiff] at h0
    linarith
  exact hpq'.trans hqq'.symm

end PlanarConnellyTheorem


end EuclideanGeometry
