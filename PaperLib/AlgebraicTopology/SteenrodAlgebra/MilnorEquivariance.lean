/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SteenrodAlgebra.MilnorAction

import TauCeti.FieldTheory.Finite.Frobenius

/-!
# $\mathrm{GL}_n$-Equivariance of Mod-$p$ Steenrod--Milnor Operations on $P_n$

For a natural number $p$, an integer $n$, and $\sigma \in \mathrm{GL}_n(\mathbb{Z}/p\mathbb{Z})$,
linear column substitution acts on the exterior--polynomial algebra
$P_n = E_{\mathbb{Z}/p\mathbb{Z}}(x_0, \dots, x_{n-1}) \otimes_{\mathbb{Z}/p\mathbb{Z}}
(\mathbb{Z}/p\mathbb{Z})[y_0, \dots, y_{n-1}]$ by the $(\mathbb{Z}/p\mathbb{Z})$-algebra
automorphism sending
\[
  x_j \longmapsto \sum_{k=0}^{n-1} \sigma_{k, j} x_k, \qquad
  y_j \longmapsto \sum_{k=0}^{n-1} \sigma_{k, j} y_k.
\]
When $p$ is prime, every Steenrod--Milnor operation $\mathrm{St}^{S, R}$ on $P_n$ commutes with
this action of $\mathrm{GL}_n(\mathbb{F}_p)$ (and hence $\mathrm{SL}_n(\mathbb{F}_p)$).

## Main declarations

* `AlgebraicTopology.generalLinearExtPolyAlgHom`,
  `AlgebraicTopology.specialLinearExtPolyAlgHom`: the $\mathrm{GL}_n(\mathbb{Z}/p\mathbb{Z})$
  and $\mathrm{SL}_n(\mathbb{Z}/p\mathbb{Z})$ linear substitution automorphisms on
  `PolynomialExteriorAlgebra p (Fin n)`.
* `AlgebraicTopology.generalLinearExtPolyAlgHom_extGen`,
  `AlgebraicTopology.generalLinearExtPolyAlgHom_polyGen`,
  `AlgebraicTopology.generalLinearExtPolyAlgHom_includeRight`,
  `AlgebraicTopology.generalLinearExtPolyAlgHom_one`,
  `AlgebraicTopology.generalLinearExtPolyAlgHom_mul`,
  `AlgebraicTopology.generalLinearExtPolyAlgHom_bijective`: generator evaluation, group
  functoriality, and bijectivity.
* `AlgebraicTopology.generalLinearExtPolyAlgHom_milnorOp`,
  `AlgebraicTopology.specialLinearExtPolyAlgHom_milnorOp`: $\mathrm{GL}_n(\mathbb{F}_p)$ and
  $\mathrm{SL}_n(\mathbb{F}_p)$ equivariance of every Steenrod--Milnor operation
  `AlgebraicTopology.milnorOp`.

## References

* Nguyen Thai Hoa, Pham Thi Kim Minh, Nguyen Sum, *On the action of the Steenrod-Milnor
  operations on the invariants of the general linear groups*, arXiv:1710.05326 (2017) (source
  licensed under CC BY 4.0).
-/

public section

namespace AlgebraicTopology

/-! ### 1. $\mathrm{GL}_n$-Action on the Exterior--Polynomial Algebra $P_n$ -/

section LinearAction

private noncomputable def glExtVecMap {p n : ℕ}
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) :
    (Fin n →₀ ZMod p) →ₗ[ZMod p] (Fin n →₀ ZMod p) :=
  Finsupp.linearCombination (ZMod p) fun j : Fin n ↦
    ∑ k : Fin n, (σ : Matrix (Fin n) (Fin n) (ZMod p)) k j • Finsupp.single k 1

private lemma glExtVecMap_single {p n : ℕ}
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) (j : Fin n) :
    glExtVecMap σ (Finsupp.single j 1) =
      ∑ k : Fin n, (σ : Matrix (Fin n) (Fin n) (ZMod p)) k j • Finsupp.single k 1 := by
  simp [glExtVecMap]

private lemma glExtVecMap_one {p n : ℕ} :
    glExtVecMap (p := p) (1 : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) = LinearMap.id := by
  apply Finsupp.lhom_ext; intro j r
  have hsingle : Finsupp.single j r = r • Finsupp.single j (1 : ZMod p) := by simp
  rw [hsingle, map_smul, map_smul]
  congr 1
  rw [glExtVecMap_single, LinearMap.id_apply, Units.val_one]
  simp [Matrix.one_apply]

private lemma glExtVecMap_mul {p n : ℕ}
    (σ τ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) :
    glExtVecMap (p := p) (σ * τ) = (glExtVecMap σ).comp (glExtVecMap τ) := by
  apply Finsupp.lhom_ext; intro j r
  have hsingle : Finsupp.single j r = r • Finsupp.single j (1 : ZMod p) := by simp
  rw [hsingle, map_smul, map_smul]
  congr 1
  simp only [LinearMap.comp_apply, glExtVecMap_single, map_sum, map_smul,
    Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, mul_comm]

/-- Linear substitution $(\mathbb{Z}/p\mathbb{Z})$-algebra endomorphism of
`AlgebraicTopology.PolynomialExteriorAlgebra p (Fin n)` induced by
$\sigma \in \mathrm{GL}_n(\mathbb{Z}/p\mathbb{Z})$, mapping
$x_j \mapsto \sum_k \sigma_{k, j} x_k$ and $y_j \mapsto \sum_k \sigma_{k, j} y_k$. -/
noncomputable def generalLinearExtPolyAlgHom (p : ℕ) {n : ℕ}
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) :
    PolynomialExteriorAlgebra p (Fin n) →ₐ[ZMod p] PolynomialExteriorAlgebra p (Fin n) :=
  Algebra.TensorProduct.map
    (ExteriorAlgebra.map
      (Finsupp.linearCombination (ZMod p) fun j : Fin n ↦
        ∑ k : Fin n, (σ : Matrix (Fin n) (Fin n) (ZMod p)) k j • Finsupp.single k 1))
    (MvPolynomial.generalLinearAlgHom σ)

/-- Explicit unfolding of `AlgebraicTopology.generalLinearExtPolyAlgHom`. -/
theorem generalLinearExtPolyAlgHom_def (p : ℕ) {n : ℕ}
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) :
    generalLinearExtPolyAlgHom p σ =
      Algebra.TensorProduct.map
        (ExteriorAlgebra.map
          (Finsupp.linearCombination (ZMod p) fun j : Fin n ↦
            ∑ k : Fin n, (σ : Matrix (Fin n) (Fin n) (ZMod p)) k j • Finsupp.single k 1))
        (MvPolynomial.generalLinearAlgHom σ) := by
  rw [generalLinearExtPolyAlgHom]

private lemma generalLinearExtPolyAlgHom_eq_glExtVecMap {p n : ℕ}
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) :
    generalLinearExtPolyAlgHom p σ =
      Algebra.TensorProduct.map (ExteriorAlgebra.map (glExtVecMap σ))
        (MvPolynomial.generalLinearAlgHom σ) := rfl

/-- Evaluation of `generalLinearExtPolyAlgHom` on an exterior generator $x_j$. -/
@[simp] theorem generalLinearExtPolyAlgHom_extGen (p : ℕ) {n : ℕ}
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) (j : Fin n) :
    generalLinearExtPolyAlgHom p σ (extGen p j) =
      ∑ k : Fin n, (σ : Matrix (Fin n) (Fin n) (ZMod p)) k j • extGen p k := by
  rw [generalLinearExtPolyAlgHom_eq_glExtVecMap, extGen_def, Algebra.TensorProduct.map_tmul,
    ExteriorAlgebra.map_apply_ι, glExtVecMap_single, map_one, map_sum]
  simp only [map_smul, TensorProduct.sum_tmul, TensorProduct.smul_tmul', extGen_def]

/-- Evaluation of `generalLinearExtPolyAlgHom` on a polynomial generator $y_j$. -/
@[simp] theorem generalLinearExtPolyAlgHom_polyGen (p : ℕ) {n : ℕ}
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) (j : Fin n) :
    generalLinearExtPolyAlgHom p σ (polyGen p j) =
      ∑ k : Fin n, (σ : Matrix (Fin n) (Fin n) (ZMod p)) k j • polyGen p k := by
  rw [generalLinearExtPolyAlgHom_eq_glExtVecMap, polyGen_def, Algebra.TensorProduct.map_tmul,
    map_one, MvPolynomial.generalLinearAlgHom_X]
  simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, polyGen_def]

/-- `generalLinearExtPolyAlgHom` restricts on pure polynomials $1 \otimes f$ to
`MvPolynomial.generalLinearAlgHom`. -/
theorem generalLinearExtPolyAlgHom_includeRight (p : ℕ) {n : ℕ}
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) (f : MvPolynomial (Fin n) (ZMod p)) :
    generalLinearExtPolyAlgHom p σ (Algebra.TensorProduct.includeRight f) =
      Algebra.TensorProduct.includeRight (σ • f) := by
  rw [generalLinearExtPolyAlgHom_eq_glExtVecMap, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.map_tmul, map_one, Algebra.TensorProduct.includeRight_apply,
    MvPolynomial.generalLinearGroup_smul_def]

/-- The identity matrix in $\mathrm{GL}_n(\mathbb{Z}/p\mathbb{Z})$ acts as the identity on
$P_n$. -/
@[simp] theorem generalLinearExtPolyAlgHom_one (p : ℕ) {n : ℕ} :
    generalLinearExtPolyAlgHom p (1 : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) =
      AlgHom.id (ZMod p) _ := by
  rw [generalLinearExtPolyAlgHom_eq_glExtVecMap, glExtVecMap_one, ExteriorAlgebra.map_id,
    MvPolynomial.generalLinearAlgHom_one, Algebra.TensorProduct.map_id]

/-- Multiplicative composition law $\Phi(\sigma \tau) = \Phi(\sigma) \circ \Phi(\tau)$ on
$P_n$. -/
theorem generalLinearExtPolyAlgHom_mul (p : ℕ) {n : ℕ}
    (σ τ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) :
    generalLinearExtPolyAlgHom p (σ * τ) =
      (generalLinearExtPolyAlgHom p σ).comp (generalLinearExtPolyAlgHom p τ) := by
  rw [generalLinearExtPolyAlgHom_eq_glExtVecMap, generalLinearExtPolyAlgHom_eq_glExtVecMap,
    generalLinearExtPolyAlgHom_eq_glExtVecMap, glExtVecMap_mul, ← ExteriorAlgebra.map_comp_map,
    MvPolynomial.generalLinearAlgHom_mul, Algebra.TensorProduct.map_comp]

/-- Every $\sigma \in \mathrm{GL}_n(\mathbb{Z}/p\mathbb{Z})$ acts bijectively on $P_n$. -/
theorem generalLinearExtPolyAlgHom_bijective (p : ℕ) {n : ℕ}
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) :
    Function.Bijective (generalLinearExtPolyAlgHom p σ) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨generalLinearExtPolyAlgHom p σ⁻¹, ?_, ?_⟩
  · intro u
    rw [← AlgHom.comp_apply, ← generalLinearExtPolyAlgHom_mul, inv_mul_cancel,
      generalLinearExtPolyAlgHom_one, AlgHom.id_apply]
  · intro u
    rw [← AlgHom.comp_apply, ← generalLinearExtPolyAlgHom_mul, mul_inv_cancel,
      generalLinearExtPolyAlgHom_one, AlgHom.id_apply]

/-- Linear substitution $(\mathbb{Z}/p\mathbb{Z})$-algebra endomorphism of
`AlgebraicTopology.PolynomialExteriorAlgebra p (Fin n)` induced by
$\sigma \in \mathrm{SL}_n(\mathbb{Z}/p\mathbb{Z})$. -/
noncomputable def specialLinearExtPolyAlgHom (p : ℕ) {n : ℕ}
    (σ : Matrix.SpecialLinearGroup (Fin n) (ZMod p)) :
    PolynomialExteriorAlgebra p (Fin n) →ₐ[ZMod p] PolynomialExteriorAlgebra p (Fin n) :=
  generalLinearExtPolyAlgHom p (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p))

/-- Explicit unfolding of `AlgebraicTopology.specialLinearExtPolyAlgHom`. -/
theorem specialLinearExtPolyAlgHom_def (p : ℕ) {n : ℕ}
    (σ : Matrix.SpecialLinearGroup (Fin n) (ZMod p)) :
    specialLinearExtPolyAlgHom p σ =
      generalLinearExtPolyAlgHom p (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) := by
  rw [specialLinearExtPolyAlgHom]

end LinearAction

/-! ### 2. $\mathrm{GL}_n(\mathbb{F}_p)$-Equivariance of $\mathrm{St}^{S, R}$ -/

section MilnorEquivarianceProof

private lemma frobenius_pow_zmod_mv_apply (p : ℕ) [Fact p.Prime] {n : ℕ} (e : ℕ)
    (f : MvPolynomial (Fin n) (ZMod p)) :
    (FiniteField.frobeniusAlgHom (ZMod p) (MvPolynomial (Fin n) (ZMod p)) ^ e) f = f ^ (p ^ e) := by
  rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_zmod]

private lemma sum_smul_polyGen_pow_prime_pow (p : ℕ) [Fact p.Prime] {n : ℕ} (s : ℕ)
    (c : Fin n → ZMod p) :
    (∑ k : Fin n, c k • polyGen p k) ^ (p ^ s) =
      ∑ k : Fin n, c k • (polyGen p k ^ (p ^ s)) := by
  have hpoly : (∑ k : Fin n, c k • (MvPolynomial.X k : MvPolynomial (Fin n) (ZMod p))) ^ (p ^ s) =
      ∑ k : Fin n, c k • (MvPolynomial.X k : MvPolynomial (Fin n) (ZMod p)) ^ (p ^ s) := by
    rw [← frobenius_pow_zmod_mv_apply p s, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, frobenius_pow_zmod_mv_apply]
  have hincl := congrArg (Algebra.TensorProduct.includeRight :
    MvPolynomial (Fin n) (ZMod p) →ₐ[ZMod p] PolynomialExteriorAlgebra p (Fin n)) hpoly
  simpa only [map_pow, map_sum, map_smul, includeRight_X_eq_polyGen] using hincl

private lemma gl_milnorOp_extGen (p : ℕ) [Fact p.Prime] {n : ℕ}
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) (S : Finset ℕ) (R : ℕ+ →₀ ℕ) (j : Fin n) :
    generalLinearExtPolyAlgHom p σ (milnorOp p S R (extGen p j)) =
      milnorOp p S R (generalLinearExtPolyAlgHom p σ (extGen p j)) := by
  rw [generalLinearExtPolyAlgHom_extGen, map_sum]
  simp only [map_smul]
  by_cases h0 : S = ∅ ∧ R = 0
  · rcases h0 with ⟨rfl, rfl⟩
    simp only [milnorOp_empty_zero_extGen, generalLinearExtPolyAlgHom_extGen]
  · by_cases h1 : ∃ s : ℕ, S = {s} ∧ R = 0
    · rcases h1 with ⟨s, rfl, rfl⟩
      simp only [milnorOp_singleton_zero_extGen, map_pow, generalLinearExtPolyAlgHom_polyGen,
        sum_smul_polyGen_pow_prime_pow]
    · push Not at h1
      have h1' : ∀ s : ℕ, ¬ (S = {s} ∧ R = 0) := fun s hs ↦ h1 s hs.1 hs.2
      rw [milnorOp_extGen_of_ne p h0 h1', map_zero]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [milnorOp_extGen_of_ne p h0 h1', smul_zero]

private lemma gl_milnorOp_iota_tmul_one (p : ℕ) [Fact p.Prime] {n : ℕ}
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) (S : Finset ℕ) (R : ℕ+ →₀ ℕ)
    (v : Fin n →₀ ZMod p) :
    generalLinearExtPolyAlgHom p σ (milnorOp p S R (ExteriorAlgebra.ι (ZMod p) v ⊗ₜ[ZMod p] 1)) =
      milnorOp p S R
        (generalLinearExtPolyAlgHom p σ (ExteriorAlgebra.ι (ZMod p) v ⊗ₜ[ZMod p] 1)) := by
  have hv : ExteriorAlgebra.ι (ZMod p) v ⊗ₜ[ZMod p] (1 : MvPolynomial (Fin n) (ZMod p)) =
      ∑ j : Fin n, v j • extGen p j := by
    conv_lhs => rw [← Finsupp.univ_sum_single v]
    simp only [map_sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsingle : Finsupp.single j (v j) = v j • Finsupp.single j (1 : ZMod p) := by simp
    rw [hsingle, map_smul, ← TensorProduct.smul_tmul', extGen_def]
  rw [hv]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gl_milnorOp_extGen]

private lemma gl_milnorOp_includeRight (p : ℕ) [Fact p.Prime] {n : ℕ}
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) (S : Finset ℕ) (R : ℕ+ →₀ ℕ)
    (f : MvPolynomial (Fin n) (ZMod p)) :
    generalLinearExtPolyAlgHom p σ (milnorOp p S R (Algebra.TensorProduct.includeRight f)) =
      milnorOp p S R (generalLinearExtPolyAlgHom p σ (Algebra.TensorProduct.includeRight f)) := by
  by_cases hS : S = ∅
  · subst hS
    rw [milnorOp_includeRight, generalLinearExtPolyAlgHom_includeRight,
      generalLinearExtPolyAlgHom_includeRight, milnorOp_includeRight,
      generalLinearGroup_smul_milnorPolyOp]
  · rw [milnorOp_includeRight_of_ne_empty p hS, map_zero,
      generalLinearExtPolyAlgHom_includeRight, milnorOp_includeRight_of_ne_empty p hS]

private lemma iota_mem_exteriorPower_one' (p : ℕ) {ι : Type*} (v : ι →₀ ZMod p) :
    ExteriorAlgebra.ι (ZMod p) v ∈ ⋀[ZMod p]^1 (ι →₀ ZMod p) := by
  change ExteriorAlgebra.ι (ZMod p) v ∈ (LinearMap.range (ExteriorAlgebra.ι (ZMod p))) ^ 1
  rw [Submodule.pow_one]
  exact LinearMap.mem_range_self _ v

private lemma gl_milnorOp_exteriorPower (p : ℕ) [Fact p.Prime] {n : ℕ}
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) :
    ∀ (k : ℕ) (a : ExteriorAlgebra (ZMod p) (Fin n →₀ ZMod p)),
      a ∈ ⋀[ZMod p]^k (Fin n →₀ ZMod p) →
      ∀ (f : MvPolynomial (Fin n) (ZMod p)) (S : Finset ℕ) (R : ℕ+ →₀ ℕ),
        generalLinearExtPolyAlgHom p σ (milnorOp p S R (a ⊗ₜ[ZMod p] f)) =
          milnorOp p S R (generalLinearExtPolyAlgHom p σ (a ⊗ₜ[ZMod p] f)) := by
  intro k
  induction k with
  | zero =>
    intro a ha f S R
    change a ∈ (LinearMap.range (ExteriorAlgebra.ι (ZMod p))) ^ 0 at ha
    rw [pow_zero, Submodule.mem_one] at ha
    rcases ha with ⟨r, rfl⟩
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul',
      ← Algebra.TensorProduct.includeRight_apply, map_smul, map_smul, map_smul, map_smul,
      gl_milnorOp_includeRight]
  | succ k ih =>
    intro a ha f S R
    change a ∈ (LinearMap.range (ExteriorAlgebra.ι (ZMod p))) ^ (k + 1) at ha
    rw [pow_succ'] at ha
    refine Submodule.mul_induction_on ha (fun x hx b hb ↦ ?_) (fun x y ihx ihy ↦ ?_)
    · rcases hx with ⟨v, rfl⟩
      have hsplit : (ExteriorAlgebra.ι (ZMod p) v * b) ⊗ₜ[ZMod p] f =
          (ExteriorAlgebra.ι (ZMod p) v ⊗ₜ[ZMod p] (1 : MvPolynomial (Fin n) (ZMod p))) *
            (b ⊗ₜ[ZMod p] f) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [hsplit,
        milnorOp_mul_of_mem_exteriorPower p (iota_mem_exteriorPower_one' p v) 1 (b ⊗ₜ[ZMod p] f)
          S R,
        map_sum]
      have hmap_split :
          generalLinearExtPolyAlgHom p σ
              ((ExteriorAlgebra.ι (ZMod p) v ⊗ₜ[ZMod p] (1 : MvPolynomial (Fin n) (ZMod p))) *
                (b ⊗ₜ[ZMod p] f)) =
            (ExteriorAlgebra.ι (ZMod p) (glExtVecMap σ v) ⊗ₜ[ZMod p]
              (1 : MvPolynomial (Fin n) (ZMod p))) *
              generalLinearExtPolyAlgHom p σ (b ⊗ₜ[ZMod p] f) := by
        rw [map_mul]
        congr 1
        rw [generalLinearExtPolyAlgHom_eq_glExtVecMap, Algebra.TensorProduct.map_tmul,
          ExteriorAlgebra.map_apply_ι, map_one]
      rw [hmap_split,
        milnorOp_mul_of_mem_exteriorPower p (iota_mem_exteriorPower_one' p (glExtVecMap σ v)) 1
          (generalLinearExtPolyAlgHom p σ (b ⊗ₜ[ZMod p] f)) S R]
      refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only
      rw [map_zsmul, map_mul, ← ih b hb f (S \ S₁) y.2]
      congr 2
      have hgl_v :
          generalLinearExtPolyAlgHom p σ
              (ExteriorAlgebra.ι (ZMod p) v ⊗ₜ[ZMod p] (1 : MvPolynomial (Fin n) (ZMod p))) =
            ExteriorAlgebra.ι (ZMod p) (glExtVecMap σ v) ⊗ₜ[ZMod p]
              (1 : MvPolynomial (Fin n) (ZMod p)) := by
        rw [generalLinearExtPolyAlgHom_eq_glExtVecMap, Algebra.TensorProduct.map_tmul,
          ExteriorAlgebra.map_apply_ι, map_one]
      rw [← hgl_v, gl_milnorOp_iota_tmul_one]
    · simp only [TensorProduct.add_tmul, map_add, ihx, ihy]

/-- **$\mathrm{GL}_n(\mathbb{F}_p)$-equivariance of Steenrod--Milnor operations**: for every prime
$p$, matrix $\sigma \in \mathrm{GL}_n(\mathbb{F}_p)$, finite set $S \subset \mathbb{N}$, and
sequence $R : \mathbb{N}_+ \to_0 \mathbb{N}$, the action of $\sigma$ on $P_n$ commutes with
$\mathrm{St}^{S, R}$. -/
theorem generalLinearExtPolyAlgHom_milnorOp (p : ℕ) [Fact p.Prime] {n : ℕ}
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) (S : Finset ℕ) (R : ℕ+ →₀ ℕ)
    (u : PolynomialExteriorAlgebra p (Fin n)) :
    generalLinearExtPolyAlgHom p σ (milnorOp p S R u) =
      milnorOp p S R (generalLinearExtPolyAlgHom p σ u) := by
  classical
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | tmul a f =>
    rw [← DirectSum.sum_support_decompose (fun j : ℕ ↦ ⋀[ZMod p]^j (Fin n →₀ ZMod p)) a]
    simp only [TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let aj : ⋀[ZMod p]^j (Fin n →₀ ZMod p) :=
      DirectSum.decompose (fun i : ℕ ↦ ⋀[ZMod p]^i (Fin n →₀ ZMod p)) a j
    exact gl_milnorOp_exteriorPower p σ j aj aj.property f S R

/-- **$\mathrm{SL}_n(\mathbb{F}_p)$-equivariance of Steenrod--Milnor operations** on $P_n$. -/
theorem specialLinearExtPolyAlgHom_milnorOp (p : ℕ) [Fact p.Prime] {n : ℕ}
    (σ : Matrix.SpecialLinearGroup (Fin n) (ZMod p)) (S : Finset ℕ) (R : ℕ+ →₀ ℕ)
    (u : PolynomialExteriorAlgebra p (Fin n)) :
    specialLinearExtPolyAlgHom p σ (milnorOp p S R u) =
      milnorOp p S R (specialLinearExtPolyAlgHom p σ u) :=
  generalLinearExtPolyAlgHom_milnorOp p (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) S R u

end MilnorEquivarianceProof

end AlgebraicTopology
end
