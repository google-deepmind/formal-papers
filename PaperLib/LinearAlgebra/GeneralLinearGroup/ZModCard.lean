/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.FiniteDimensional.MatrixRankCount
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Data.ZMod.MulCastHom

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.Data.ZMod.Divisibility
import TauCeti.Data.ZMod.LocalRing
import TauCeti.LinearAlgebra.Matrix.IdealEntries

/-!
# Cardinality of Finite General Linear Groups over $\mathbb{Z}/d\mathbb{Z}$

This module establishes the Chinese remainder decomposition and exact cardinality formulas for the
finite general linear groups $\mathrm{GL}_r(\mathbb{Z}/d\mathbb{Z})$:

- `Matrix.GeneralLinearGroup.glPiEquiv`: product-of-rings isomorphism
  $\mathrm{GL}_n(\prod_i R_i) \simeq^* \prod_i \mathrm{GL}_n(R_i)$ for arbitrary rings $R_i$.
- `Matrix.GeneralLinearGroup.glZModEquivPiPrimePow`: Chinese remainder decomposition
  $\mathrm{GL}_n(\mathbb{Z}/d\mathbb{Z}) \simeq^* \prod_{p \mid d}
  \mathrm{GL}_n(\mathbb{Z}/p^{v_p(d)}\mathbb{Z})$.
- `Matrix.GeneralLinearGroup.map_zmodCastHom_surjective`,
  `Matrix.GeneralLinearGroup.kerMapZModCastHomEquiv`, and
  `Matrix.GeneralLinearGroup.natCard_ker_map_zmodCastHom`: for every prime $p$ and $m \ge 1$, the
  reduction
  $\mathrm{GL}_r(\mathbb{Z}/p^{m+1}\mathbb{Z}) \to \mathrm{GL}_r(\mathbb{Z}/p^m\mathbb{Z})$
  is surjective with kernel isomorphic to $(M_r(\mathbb{Z}/p\mathbb{Z}), +)$ of cardinality
  $p^{r^2}$.
- `Matrix.GeneralLinearGroup.natCard_zmod_prime_pow_eq_prod`,
  `Matrix.GeneralLinearGroup.natCard_zmod_prime_pow_eq_cardGL`,
  `Matrix.GeneralLinearGroup.natCard_zmod_prime_pow_pos`: exact prime-power cardinality
  $|\mathrm{GL}_r(\mathbb{Z}/p^m\mathbb{Z})| = p^{(m - 1)r^2} \prod_{j=0}^{r-1} (p^r - p^j)$.
- `Matrix.GeneralLinearGroup.natCard_zmod`, `Matrix.GeneralLinearGroup.natCard_zmod_eq_prod`,
  `Matrix.GeneralLinearGroup.natCard_zmod_pos`: exact cardinality of
  $\mathrm{GL}_r(\mathbb{Z}/d\mathbb{Z})$ for any nonzero $d \in \mathbb{N}$.
- `Matrix.GeneralLinearGroup.natCard_zmod_zero_dim`,
  `Matrix.GeneralLinearGroup.natCard_zmod_four_two`,
  `Matrix.GeneralLinearGroup.natCard_zmod_six_two`: concrete evaluations.

## References

* Tanmay Singal, Che Chiang, Eugene Hsu, Eunsang Kim, Hsi-Sheng Goan, et al., *Counting
  stabiliser codes for arbitrary dimension*, arXiv:2209.01449 (2022) (source licensed under CC
  BY 4.0).
-/

public section

namespace Matrix.GeneralLinearGroup

section ProductAndCRT

/-- For any family of rings `R : ι → Type*` and finite decidable index type `n`, the general
linear group over the product ring `∀ i, R i` is multiplicatively isomorphic to the product
of the general linear groups `∀ i, GL n (R i)`. -/
def glPiEquiv {n ι : Type*} [Fintype n] [DecidableEq n]
    (R : ι → Type*) [∀ i, Ring (R i)] :
    GL n (∀ i, R i) ≃* ∀ i, GL n (R i) :=
  (Units.mapEquiv Matrix.piRingEquiv.toMulEquiv).trans MulEquiv.piUnits

/-- Definitional unfolding of `Matrix.GeneralLinearGroup.glPiEquiv`. -/
theorem glPiEquiv_def {n ι : Type*} [Fintype n] [DecidableEq n]
    (R : ι → Type*) [∀ i, Ring (R i)] :
    glPiEquiv (n := n) R =
      (Units.mapEquiv Matrix.piRingEquiv.toMulEquiv).trans MulEquiv.piUnits := by
  rfl

/-- Entrywise evaluation of `Matrix.GeneralLinearGroup.glPiEquiv`. -/
@[simp]
theorem glPiEquiv_apply {n ι : Type*} [Fintype n] [DecidableEq n]
    (R : ι → Type*) [∀ i, Ring (R i)] (g : GL n (∀ i, R i)) (i : ι) (r c : n) :
    glPiEquiv R g i r c = g r c i := by
  rfl

/-- Entrywise evaluation of the inverse of `Matrix.GeneralLinearGroup.glPiEquiv`. -/
@[simp]
theorem glPiEquiv_symm_apply {n ι : Type*} [Fintype n] [DecidableEq n]
    (R : ι → Type*) [∀ i, Ring (R i)] (g : ∀ i, GL n (R i)) (r c : n) (i : ι) :
    (glPiEquiv R).symm g r c i = g i r c := by
  rfl

/-- Chinese remainder theorem for general linear groups over `ZMod d`: for `d ≠ 0`, `GL n (ZMod d)`
is multiplicatively isomorphic to the product of `GL n (ZMod (p ^ d.factorization p))` over
the prime factors `p` of `d`. -/
noncomputable def glZModEquivPiPrimePow {n : Type*} [Fintype n] [DecidableEq n]
    {d : ℕ} (hd : d ≠ 0) :
    GL n (ZMod d) ≃* ∀ p : d.primeFactors, GL n (ZMod ((p : ℕ) ^ d.factorization p)) :=
  (Matrix.GeneralLinearGroup.mapEquiv n (ZMod.equivPi d hd)).trans
    (glPiEquiv (fun p : d.primeFactors ↦ ZMod ((p : ℕ) ^ d.factorization p)))

/-- Definitional unfolding of `Matrix.GeneralLinearGroup.glZModEquivPiPrimePow`. -/
theorem glZModEquivPiPrimePow_def {n : Type*} [Fintype n] [DecidableEq n]
    {d : ℕ} (hd : d ≠ 0) :
    glZModEquivPiPrimePow (n := n) hd =
      (Matrix.GeneralLinearGroup.mapEquiv n (ZMod.equivPi d hd)).trans
        (glPiEquiv (fun p : d.primeFactors ↦ ZMod ((p : ℕ) ^ d.factorization p))) := by
  rfl

/-- Each prime-power component of `Matrix.GeneralLinearGroup.glZModEquivPiPrimePow` is
induced by the canonical reduction `ZMod.castHom`. -/
@[simp]
theorem glZModEquivPiPrimePow_apply {n : Type*} [Fintype n] [DecidableEq n]
    {d : ℕ} (hd : d ≠ 0) (g : GL n (ZMod d)) (p : d.primeFactors) :
    glZModEquivPiPrimePow hd g p =
      Matrix.GeneralLinearGroup.map
        (ZMod.castHom (Nat.ordProj_dvd d p) (ZMod ((p : ℕ) ^ d.factorization p))) g := by
  ext i j
  rw [glZModEquivPiPrimePow_def, MulEquiv.trans_apply, glPiEquiv_apply,
    Matrix.GeneralLinearGroup.map_apply]
  change (ZMod.equivPi d hd (g i j)) p = _
  rw [ZMod.equivPi_apply]

end ProductAndCRT

section PrimePowerHenselStep

/-- For a prime `p` and `1 ≤ m`, the reduction homomorphism
`GL (Fin r) (ZMod (p ^ (m + 1))) →* GL (Fin r) (ZMod (p ^ m))` is surjective. -/
theorem map_zmodCastHom_surjective {r p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) :
    Function.Surjective
      (Matrix.GeneralLinearGroup.map (n := Fin r)
        (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))) := by
  intro g
  let φ : ZMod (p ^ (m + 1)) →+* ZMod (p ^ m) :=
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))
  have hsurj : Function.Surjective φ :=
    ZMod.castHom_surjective (pow_dvd_pow p (Nat.le_succ m))
  choose lift hlift using fun i j ↦ hsurj (g i j)
  let A : Matrix (Fin r) (Fin r) (ZMod (p ^ (m + 1))) := Matrix.of lift
  have hA_map : A.map φ = (g : Matrix (Fin r) (Fin r) (ZMod (p ^ m))) := by
    ext i j
    exact hlift i j
  have hm_ne : m ≠ 0 := Nat.ne_of_gt hm
  let ψ : ZMod (p ^ m) →+* ZMod p := ZMod.castHom (dvd_pow_self p hm_ne) (ZMod p)
  let χ : ZMod (p ^ (m + 1)) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero m)) (ZMod p)
  have hcomp : ψ.comp φ = χ := Subsingleton.elim _ _
  have hdet_unit : IsUnit (ψ (φ A.det)) := by
    rw [RingHom.map_det φ A]
    change IsUnit (ψ (A.map φ).det)
    rw [hA_map]
    exact (Matrix.GeneralLinearGroup.det g).isUnit.map ψ
  have hdet_ne : χ A.det ≠ 0 := by
    rw [← hcomp]
    exact hdet_unit.ne_zero
  have hA_det_unit : IsUnit A.det :=
    (ZMod.isUnit_prime_pow_iff_castHom_ne_zero p (m + 1) (Nat.succ_ne_zero m) A.det).mpr hdet_ne
  refine ⟨Matrix.GeneralLinearGroup.mk'' A hA_det_unit, ?_⟩
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply]
  change φ ((Matrix.GeneralLinearGroup.mk'' A hA_det_unit :
    Matrix (Fin r) (Fin r) (ZMod (p ^ (m + 1)))) i j) = g i j
  change φ (A i j) = g i j
  exact hlift i j

private lemma mulCastHom_val_div {p m : ℕ} [Fact p.Prime] (a : ZMod p) :
    ((ZMod.mulCastHom (p ^ m) (pow_succ' p m).symm a).val / p ^ m : ℕ) = a.val := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hpm_pos : 0 < p ^ m := pow_pos hp_pos m
  have ha_cast : (a.cast : ZMod (p ^ (m + 1))) = (a.val : ZMod (p ^ (m + 1))) :=
    ZMod.cast_eq_val a
  have hmul : ZMod.mulCastHom (p ^ m) (pow_succ' p m).symm a =
      ((p ^ m * a.val : ℕ) : ZMod (p ^ (m + 1))) := by
    rw [ZMod.mulCastHom_apply, ha_cast, Nat.cast_mul, mul_comm]
  rw [hmul, ZMod.val_natCast_mul_val (pow_succ' p m) a, Nat.mul_div_right _ hpm_pos]

private lemma mulCastHom_entry_mul_eq_zero {r p m : ℕ} (hm : 1 ≤ m)
    (A B : Matrix (Fin r) (Fin r) (ZMod p)) :
    A.map (ZMod.mulCastHom (p ^ m) (pow_succ' p m).symm) *
      B.map (ZMod.mulCastHom (p ^ m) (pow_succ' p m).symm) = 0 := by
  have hm_ne : m ≠ 0 := Nat.ne_of_gt hm
  have hI_sq :
      RingHom.ker (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))) ^ 2 = ⊥ :=
    ZMod.ker_castHom_sq_eq_bot (p ^ m) (pow_succ' p m).symm (dvd_pow_self p hm_ne)
  refine Matrix.mul_eq_zero_of_mul_eq_bot (by rwa [← sq]) (fun i j ↦ ?_) (fun i j ↦ ?_)
  · exact ZMod.castHom_mulCastHom (p ^ m) (pow_succ' p m).symm (A i j)
  · exact ZMod.castHom_mulCastHom (p ^ m) (pow_succ' p m).symm (B i j)

private def liftKerUnit {r p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (A : Matrix (Fin r) (Fin r) (ZMod p)) :
    (Matrix.GeneralLinearGroup.map (n := Fin r)
      (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))).ker :=
  let μ := ZMod.mulCastHom (p ^ m) (pow_succ' p m).symm
  let φ := ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))
  let u : GL (Fin r) (ZMod (p ^ (m + 1))) :=
    { val := 1 + A.map μ
      inv := 1 + (-A).map μ
      val_inv := by
        have hadd : A.map μ + (-A).map μ = 0 := by
          ext i j
          simp
        have hmul := mulCastHom_entry_mul_eq_zero hm A (-A)
        calc
          (1 + A.map μ) * (1 + (-A).map μ)
              = 1 + (A.map μ + (-A).map μ) + A.map μ * (-A).map μ := by
                simp [mul_add, add_mul, add_assoc]
          _ = 1 := by rw [hadd, hmul, add_zero, add_zero]
      inv_val := by
        have hadd : (-A).map μ + A.map μ = 0 := by
          ext i j
          simp
        have hmul := mulCastHom_entry_mul_eq_zero hm (-A) A
        calc
          (1 + (-A).map μ) * (1 + A.map μ)
              = 1 + ((-A).map μ + A.map μ) + (-A).map μ * A.map μ := by
                simp [mul_add, add_mul, add_assoc]
          _ = 1 := by rw [hadd, hmul, add_zero, add_zero] }
  ⟨u, by
    rw [MonoidHom.mem_ker]
    ext i j
    rw [Matrix.GeneralLinearGroup.map_apply]
    change φ ((1 + A.map μ) i j) = (1 : Matrix (Fin r) (Fin r) (ZMod (p ^ m))) i j
    rw [Matrix.add_apply, map_add, Matrix.map_apply, ZMod.castHom_mulCastHom, add_zero]
    by_cases h : i = j
    · subst h
      simp
    · simp [h]⟩

/-- For a prime `p` and `1 ≤ m`, the kernel of the reduction
`GL (Fin r) (ZMod (p ^ (m + 1))) →* GL (Fin r) (ZMod (p ^ m))` is multiplicatively isomorphic
to `Multiplicative (Matrix (Fin r) (Fin r) (ZMod p))` via `A ↦ I + p^m A`. -/
def kerMapZModCastHomEquiv {r p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) :
    Multiplicative (Matrix (Fin r) (Fin r) (ZMod p)) ≃*
      (Matrix.GeneralLinearGroup.map (n := Fin r)
        (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))).ker where
  toFun A := liftKerUnit hm (Multiplicative.toAdd A)
  invFun g := Multiplicative.ofAdd <| Matrix.of fun i j ↦
    ((((((g : GL (Fin r) (ZMod (p ^ (m + 1)))) :
      Matrix (Fin r) (Fin r) (ZMod (p ^ (m + 1)))) - 1) i j).val / p ^ m : ℕ) : ZMod p)
  left_inv A := by
    apply Multiplicative.toAdd.injective
    ext i j
    change (((((1 + (Multiplicative.toAdd A).map
      (ZMod.mulCastHom (p ^ m) (pow_succ' p m).symm) - 1) i j).val / p ^ m : ℕ) : ZMod p)) =
      Multiplicative.toAdd A i j
    rw [add_sub_cancel_left, Matrix.map_apply, mulCastHom_val_div, ZMod.natCast_zmod_val]
  right_inv g := by
    let φ := ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))
    let μ := ZMod.mulCastHom (p ^ m) (pow_succ' p m).symm
    let D : Matrix (Fin r) (Fin r) (ZMod (p ^ (m + 1))) :=
      ((g : GL (Fin r) (ZMod (p ^ (m + 1)))) : Matrix (Fin r) (Fin r) (ZMod (p ^ (m + 1)))) - 1
    have hg_ker : Matrix.GeneralLinearGroup.map (n := Fin r) φ g.val = 1 :=
      (MonoidHom.mem_ker.mp g.property)
    have hD_map : D.map φ = 0 := by
      ext i j
      have hentry := congrArg (fun M : GL (Fin r) (ZMod (p ^ m)) ↦ M i j) hg_ker
      rw [Matrix.GeneralLinearGroup.map_apply] at hentry
      change φ (D i j) = 0
      dsimp only [D]
      rw [Matrix.sub_apply, map_sub, hentry]
      by_cases h : i = j
      · subst h
        simp
      · simp [h]
    have hD_mem : ∀ i j, D i j ∈ RingHom.ker φ :=
      Matrix.forall_mem_ker_iff_map_eq_zero.mpr hD_map
    apply Subtype.ext
    ext i j
    change (1 + (Matrix.of fun r' c' ↦ (((D r' c').val / p ^ m : ℕ) : ZMod p)).map μ) i j =
      ((g : GL (Fin r) (ZMod (p ^ (m + 1)))) : Matrix (Fin r) (Fin r) (ZMod (p ^ (m + 1)))) i j
    obtain ⟨a, ha⟩ := (ZMod.exact_mulCastHom_castHom (p ^ m) (pow_succ' p m).symm (D i j)).mp
      (hD_mem i j)
    have hdiv : ((D i j).val / p ^ m : ℕ) = a.val := by
      rw [← ha]
      exact mulCastHom_val_div a
    rw [Matrix.add_apply, Matrix.map_apply, Matrix.of_apply, hdiv, ZMod.natCast_zmod_val, ha]
    simp [D]
  map_mul' A B := by
    let μ := ZMod.mulCastHom (p ^ m) (pow_succ' p m).symm
    apply Subtype.ext
    ext i j
    have hmul := mulCastHom_entry_mul_eq_zero hm (Multiplicative.toAdd A) (Multiplicative.toAdd B)
    have hadd : (Multiplicative.toAdd (A * B)).map μ =
        (Multiplicative.toAdd A).map μ + (Multiplicative.toAdd B).map μ := by
      ext r' c'
      simp [toAdd_mul, map_add]
    have hprod :
        (1 + (Multiplicative.toAdd (A * B)).map μ) =
          (1 + (Multiplicative.toAdd A).map μ) * (1 + (Multiplicative.toAdd B).map μ) := by
      calc
        1 + (Multiplicative.toAdd (A * B)).map μ
            = 1 + (Multiplicative.toAdd A).map μ + (Multiplicative.toAdd B).map μ +
                (Multiplicative.toAdd A).map μ * (Multiplicative.toAdd B).map μ := by
              rw [hadd, hmul, add_zero, add_assoc]
        _ = (1 + (Multiplicative.toAdd A).map μ) * (1 + (Multiplicative.toAdd B).map μ) := by
              simp [mul_add, add_mul, add_assoc]
    exact congrArg (fun M : Matrix (Fin r) (Fin r) (ZMod (p ^ (m + 1))) ↦ M i j) hprod

/-- Matrix-coercion formula for `Matrix.GeneralLinearGroup.kerMapZModCastHomEquiv`. -/
@[simp]
theorem kerMapZModCastHomEquiv_apply {r p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (A : Multiplicative (Matrix (Fin r) (Fin r) (ZMod p))) :
    ((kerMapZModCastHomEquiv hm A : GL (Fin r) (ZMod (p ^ (m + 1)))) :
      Matrix (Fin r) (Fin r) (ZMod (p ^ (m + 1)))) =
      1 + (Multiplicative.toAdd A).map (ZMod.mulCastHom (p ^ m) (pow_succ' p m).symm) := by
  rfl

/-- Inverse matrix-entry formula for `Matrix.GeneralLinearGroup.kerMapZModCastHomEquiv`. -/
@[simp]
theorem kerMapZModCastHomEquiv_symm_apply {r p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (g : (Matrix.GeneralLinearGroup.map (n := Fin r)
      (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))).ker)
    (i j : Fin r) :
    Multiplicative.toAdd ((kerMapZModCastHomEquiv hm).symm g) i j =
      ((((((g : GL (Fin r) (ZMod (p ^ (m + 1)))) :
        Matrix (Fin r) (Fin r) (ZMod (p ^ (m + 1)))) - 1) i j).val / p ^ m : ℕ) : ZMod p) := by
  rfl

/-- For a prime `p` and `1 ≤ m`, the kernel of
`GL (Fin r) (ZMod (p ^ (m + 1))) →* GL (Fin r) (ZMod (p ^ m))` has cardinality `p ^ (r ^ 2)`. -/
theorem natCard_ker_map_zmodCastHom {r p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) :
    Nat.card (Matrix.GeneralLinearGroup.map (n := Fin r)
      (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))).ker = p ^ (r ^ 2) := by
  have heq : (Matrix.GeneralLinearGroup.map (n := Fin r)
      (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))).ker ≃
      Matrix (Fin r) (Fin r) (ZMod p) :=
    (kerMapZModCastHomEquiv hm).symm.toEquiv.trans Multiplicative.toAdd
  rw [Nat.card_congr heq, Matrix.card_matrix, Nat.card_zmod, Nat.card_eq_fintype_card,
    Fintype.card_fin, sq]

end PrimePowerHenselStep

section CardinalityFormulas

/-- Cardinality of `GL (Fin r) (ZMod (p ^ m))` for any prime `p` and `1 ≤ m`, in terms of
`Matrix.cardGL`. -/
theorem natCard_zmod_prime_pow_eq_cardGL (r p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    Nat.card (GL (Fin r) (ZMod (p ^ m))) = p ^ ((m - 1) * r ^ 2) * Matrix.cardGL p r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero =>
    have heq : GL (Fin r) (ZMod (p ^ (0 + 1))) ≃* GL (Fin r) (ZMod p) :=
      Matrix.GeneralLinearGroup.mapEquiv (Fin r) (ZMod.ringEquivCongr (by simp))
    rw [Nat.card_congr heq.toEquiv, Matrix.natCard_GL_eq_cardGL, ZMod.card]
    simp
  | succ k ih =>
    have hm1 : 1 ≤ k + 1 := by omega
    let φ := Matrix.GeneralLinearGroup.map (n := Fin r)
      (ZMod.castHom (pow_dvd_pow p (Nat.le_succ (k + 1))) (ZMod (p ^ (k + 1))))
    have hsurj : Function.Surjective φ := map_zmodCastHom_surjective hm1
    have hquot : Nat.card (GL (Fin r) (ZMod (p ^ (k + 1 + 1))) ⧸ φ.ker) =
        Nat.card (GL (Fin r) (ZMod (p ^ (k + 1)))) :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
    have hcard : Nat.card (GL (Fin r) (ZMod (p ^ (k + 1 + 1)))) =
        Nat.card φ.ker * Nat.card (GL (Fin r) (ZMod (p ^ (k + 1)))) := by
      have hmul := Subgroup.card_mul_index φ.ker
      rw [← hmul, Subgroup.index_eq_card, hquot]
    rw [hcard, natCard_ker_map_zmodCastHom hm1, ih hm1]
    have hexp : r ^ 2 + (k + 1 - 1) * r ^ 2 = (k + 1 + 1 - 1) * r ^ 2 := by
      simp only [Nat.add_sub_cancel]
      ring
    rw [← mul_assoc, ← pow_add, hexp]

/-- Cardinality of `GL (Fin r) (ZMod (p ^ m))` for any prime `p` and `1 ≤ m`:
`p ^ ((m - 1) * r ^ 2) * ∏ j ∈ Finset.range r, (p ^ r - p ^ j)`. -/
theorem natCard_zmod_prime_pow_eq_prod (r p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    Nat.card (GL (Fin r) (ZMod (p ^ m))) =
      p ^ ((m - 1) * r ^ 2) * ∏ j ∈ Finset.range r, (p ^ r - p ^ j) := by
  rw [natCard_zmod_prime_pow_eq_cardGL r p m hm, Matrix.cardGL_def]

/-- For every prime `p` and every `m : ℕ`, `GL (Fin r) (ZMod (p ^ m))` has positive cardinality. -/
theorem natCard_zmod_prime_pow_pos (r p m : ℕ) [Fact p.Prime] :
    0 < Nat.card (GL (Fin r) (ZMod (p ^ m))) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩
  exact Nat.card_pos

/-- Chinese remainder product formula for `Nat.card (GL (Fin r) (ZMod d))` when `d ≠ 0`. -/
theorem natCard_zmod (r d : ℕ) (hd : d ≠ 0) :
    Nat.card (GL (Fin r) (ZMod d)) =
      ∏ p ∈ d.primeFactors, Nat.card (GL (Fin r) (ZMod (p ^ d.factorization p))) := by
  rw [Nat.card_congr (glZModEquivPiPrimePow hd).toEquiv, Nat.card_pi]
  exact Finset.prod_coe_sort d.primeFactors
    (fun p ↦ Nat.card (GL (Fin r) (ZMod (p ^ d.factorization p))))

/-- Closed-form prime-power product formula for `Nat.card (GL (Fin r) (ZMod d))` when `d ≠ 0`. -/
theorem natCard_zmod_eq_prod (r d : ℕ) (hd : d ≠ 0) :
    Nat.card (GL (Fin r) (ZMod d)) =
      ∏ p ∈ d.primeFactors,
        p ^ ((d.factorization p - 1) * r ^ 2) * ∏ j ∈ Finset.range r, (p ^ r - p ^ j) := by
  rw [natCard_zmod r d hd]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hp_prime⟩
  have hm : 1 ≤ d.factorization p :=
    hp_prime.factorization_pos_of_dvd hd (Nat.dvd_of_mem_primeFactors hp)
  exact natCard_zmod_prime_pow_eq_prod r p (d.factorization p) hm

/-- For every nonzero `d : ℕ`, `GL (Fin r) (ZMod d)` has strictly positive cardinality. -/
theorem natCard_zmod_pos (r d : ℕ) (hd : d ≠ 0) :
    0 < Nat.card (GL (Fin r) (ZMod d)) := by
  have : NeZero d := ⟨hd⟩
  exact Nat.card_pos

end CardinalityFormulas

section Witnesses

/-- The zero-dimensional general linear group `GL (Fin 0) R` over any semiring `R` has
cardinality `1`. -/
theorem natCard_zmod_zero_dim {R : Type*} [Semiring R] :
    Nat.card (GL (Fin 0) R) = 1 :=
  Nat.card_unique

/-- Concrete cardinality witness: `|GL (Fin 2) (ZMod 4)| = 96`. -/
theorem natCard_zmod_four_two : Nat.card (GL (Fin 2) (ZMod 4)) = 96 := by
  have heq : GL (Fin 2) (ZMod 4) ≃* GL (Fin 2) (ZMod (2 ^ 2)) :=
    Matrix.GeneralLinearGroup.mapEquiv (Fin 2) (ZMod.ringEquivCongr (by norm_num))
  rw [Nat.card_congr heq.toEquiv, natCard_zmod_prime_pow_eq_prod 2 2 2 (by decide : 1 ≤ 2),
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

/-- Concrete cardinality witness: `|GL (Fin 2) (ZMod 6)| = 288`. -/
theorem natCard_zmod_six_two : Nat.card (GL (Fin 2) (ZMod 6)) = 288 := by
  have h6 : (6 : ℕ) = 2 * 3 := by norm_num
  have hpf : (6 : ℕ).primeFactors = {2, 3} := by
    rw [h6, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    rfl
  have hf2 : (6 : ℕ).factorization 2 = 1 := by
    rw [h6, Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.prime_two.factorization, Nat.prime_three.factorization]
    simp
  have hf3 : (6 : ℕ).factorization 3 = 1 := by
    rw [h6, Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.prime_two.factorization, Nat.prime_three.factorization]
    simp
  rw [natCard_zmod_eq_prod 2 6 (by decide : 6 ≠ 0), hpf,
    Finset.prod_pair (by decide : (2 : ℕ) ≠ 3), hf2, hf3]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

end Witnesses

end Matrix.GeneralLinearGroup
