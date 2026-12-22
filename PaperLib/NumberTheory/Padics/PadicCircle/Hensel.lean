module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness

/-!
# Multivariate Hensel Lifting Modulo Prime Powers

This module develops multivariate Hensel lifting modulo prime powers $p^{l+k}$ for systems of
integer polynomials $G : \mathrm{Fin}\, m \to \mathbb{Z}[X_0, \dots, X_{n-1}]$ around a basepoint
$y : \mathrm{Fin}\, n \to \mathbb{Z}$ satisfying $G_i(y) \equiv 0 \pmod{p^l}$ with $1 \le l$.

## Main declarations

- `PaperLib.ZMod.mvJacobianMod`, `PaperLib.ZMod.mvJacobianMod_def`,
  `PaperLib.ZMod.mvJacobianMod_apply`: the modulo-$p$ Jacobian matrix of $G$ at $y$.
- `PaperLib.ZMod.mvHenselLiftFinset`, `PaperLib.ZMod.mvHenselLiftFinset_def`,
  `PaperLib.ZMod.mem_mvHenselLiftFinset_iff`, `PaperLib.ZMod.mem_mvHenselLiftFinset_iff_int`:
  the finset of Hensel lifts $z : \mathrm{Fin}\, n \to \mathbb{Z}/p^k\mathbb{Z}$ extending $y$ to
  precision $p^{l+k}$, together with invariance under arbitrary integer lifts of $z$.
- `PaperLib.ZMod.mvPolynomial_eval_add_smul_modEq`:
  first-order multivariate Taylor congruence modulo $M^2$.
- `PaperLib.ZMod.card_mvHenselLiftFinset_le`, `PaperLib.ZMod.card_mvHenselLiftFinset_eq`:
  general rank-based upper bound $p^{k(n - \mathrm{rank}(J_G(y) \bmod p))}$ on the number of
  Hensel lifts and exact counting formula $p^{k(n - m)}$ when the modulo-$p$ Jacobian has full
  row rank $m$.

## References

- M. J. Greenberg, *Rational points in henselian discrete valuation rings*, Publ. Math. Inst.
  Hautes Études Sci. **31** (1966), 59–64, `doi:10.1007/bf02684802`.
- J. Neukirch, *Algebraic Number Theory*, Springer, Berlin, 1999,
  `doi:10.1007/978-3-662-03983-0`.
- J.-P. Serre, *Local Fields*, Springer, New York, 1979, `doi:10.1007/978-1-4757-5673-9`.
- N. Koblitz, *$p$-adic Numbers, $p$-adic Analysis, and Zeta-Functions*, Springer, New York, 1984,
  `doi:10.1007/978-1-4612-1112-9`.
* Boqing Xue, Thang Pham, Le Q. Hung, Le Q. Ham, Nguyen D. Phuong, *On a theorem of Mattila in
  the p-adic setting*, arXiv:2502.05818 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ZMod

section Definitions

/-- The modulo-$p$ Jacobian matrix of a system of integer polynomials
`G : Fin m → MvPolynomial (Fin n) ℤ` evaluated at `y : Fin n → ℤ`, with $(i, j)$-entry
`((MvPolynomial.eval y (MvPolynomial.pderiv j (G i)) : ℤ) : ZMod p)`. -/
@[expose] noncomputable def mvJacobianMod {m n : ℕ} (p : ℕ)
    (G : Fin m → MvPolynomial (Fin n) ℤ) (y : Fin n → ℤ) : Matrix (Fin m) (Fin n) (ZMod p) :=
  Matrix.of fun i j ↦ ((MvPolynomial.eval y (MvPolynomial.pderiv j (G i)) : ℤ) : ZMod p)

/-- Definitional expansion of `PaperLib.ZMod.mvJacobianMod`. -/
theorem mvJacobianMod_def {m n : ℕ} (p : ℕ) (G : Fin m → MvPolynomial (Fin n) ℤ)
    (y : Fin n → ℤ) :
    mvJacobianMod p G y =
      Matrix.of fun i j ↦ ((MvPolynomial.eval y (MvPolynomial.pderiv j (G i)) : ℤ) : ZMod p) :=
  rfl

/-- Entrywise evaluation formula for `PaperLib.ZMod.mvJacobianMod`. -/
@[grind =]
theorem mvJacobianMod_apply {m n : ℕ} (p : ℕ) (G : Fin m → MvPolynomial (Fin n) ℤ)
    (y : Fin n → ℤ) (i : Fin m) (j : Fin n) :
    mvJacobianMod p G y i j =
      ((MvPolynomial.eval y (MvPolynomial.pderiv j (G i)) : ℤ) : ZMod p) :=
  rfl

/-- The finset of Hensel lifts `z : Fin n → ZMod (p ^ k)` extending `y : Fin n → ℤ` to
precision `p ^ (l + k)`, consisting of those `z` for which every `G i` vanishes modulo
`p ^ (l + k)` at `fun j ↦ y j + (p : ℤ) ^ l * (z j).val`. -/
@[expose] noncomputable def mvHenselLiftFinset {m n : ℕ} (p l k : ℕ) [NeZero (p ^ k)]
    (G : Fin m → MvPolynomial (Fin n) ℤ) (y : Fin n → ℤ) :
    Finset (Fin n → ZMod (p ^ k)) :=
  Finset.univ.filter fun z ↦
    ∀ i : Fin m, (MvPolynomial.eval (fun j ↦ y j + (p : ℤ) ^ l * (z j).val) (G i) :
      ZMod (p ^ (l + k))) = 0

/-- Definitional expansion of `PaperLib.ZMod.mvHenselLiftFinset`. -/
theorem mvHenselLiftFinset_def {m n : ℕ} (p l k : ℕ) [NeZero (p ^ k)]
    (G : Fin m → MvPolynomial (Fin n) ℤ) (y : Fin n → ℤ) :
    mvHenselLiftFinset p l k G y =
      Finset.univ.filter fun z ↦
        ∀ i : Fin m, (MvPolynomial.eval (fun j ↦ y j + (p : ℤ) ^ l * (z j).val) (G i) :
          ZMod (p ^ (l + k))) = 0 :=
  rfl

/-- Membership characterization for `PaperLib.ZMod.mvHenselLiftFinset`. -/
@[grind =]
theorem mem_mvHenselLiftFinset_iff {m n : ℕ} {p l k : ℕ} [NeZero (p ^ k)]
    {G : Fin m → MvPolynomial (Fin n) ℤ} {y : Fin n → ℤ} {z : Fin n → ZMod (p ^ k)} :
    z ∈ mvHenselLiftFinset p l k G y ↔
      ∀ i : Fin m, (MvPolynomial.eval (fun j ↦ y j + (p : ℤ) ^ l * (z j).val) (G i) :
        ZMod (p ^ (l + k))) = 0 := by
  rw [mvHenselLiftFinset_def, Finset.mem_filter]
  simp

private lemma mvPolynomial_eval_modEq_of_modEq {σ : Type*} (F : MvPolynomial σ ℤ)
    {a b : σ → ℤ} {M : ℤ} (h : ∀ j, a j ≡ b j [ZMOD M]) :
    MvPolynomial.eval a F ≡ MvPolynomial.eval b F [ZMOD M] := by
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add P Q ihP ihQ =>
    simpa only [map_add] using ihP.add ihQ
  | mul_X P i ihP =>
    simpa only [map_mul, MvPolynomial.eval_X] using ihP.mul (h i)

/-- Membership in `PaperLib.ZMod.mvHenselLiftFinset` is invariant under replacing the canonical
representative `(z j).val` by any integer lift `w j : ℤ` satisfying `(w j : ZMod (p ^ k)) = z j`. -/
theorem mem_mvHenselLiftFinset_iff_int {m n : ℕ} {p l k : ℕ} [NeZero (p ^ k)]
    {G : Fin m → MvPolynomial (Fin n) ℤ} {y : Fin n → ℤ} {z : Fin n → ZMod (p ^ k)}
    (w : Fin n → ℤ) (hw : ∀ j, (w j : ZMod (p ^ k)) = z j) :
    z ∈ mvHenselLiftFinset p l k G y ↔
      ∀ i : Fin m,
        (MvPolynomial.eval (fun j ↦ y j + (p : ℤ) ^ l * w j) (G i) : ZMod (p ^ (l + k))) = 0 := by
  have hmod : ∀ j, y j + (p : ℤ) ^ l * (z j).val ≡
      y j + (p : ℤ) ^ l * w j [ZMOD ((p ^ (l + k) : ℕ) : ℤ)] := fun j ↦ by
    have hzw : (((z j).val : ℤ) : ZMod (p ^ k)) = (w j : ZMod (p ^ k)) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val, hw j]
    have hzk : ((z j).val : ℤ) ≡ w j [ZMOD ((p ^ k : ℕ) : ℤ)] :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp hzw
    have hmul : (p : ℤ) ^ l * (z j).val ≡ (p : ℤ) ^ l * w j [ZMOD ((p ^ (l + k) : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd] at hzk ⊢
      obtain ⟨q, hq⟩ := hzk
      refine ⟨q, ?_⟩
      calc
        (p : ℤ) ^ l * w j - (p : ℤ) ^ l * ((z j).val : ℤ)
            = (p : ℤ) ^ l * (w j - ((z j).val : ℤ)) := by ring
        _ = (p : ℤ) ^ l * (((p ^ k : ℕ) : ℤ) * q) := by rw [hq]
        _ = ((p ^ (l + k) : ℕ) : ℤ) * q := by push_cast; rw [pow_add]; ring
    exact Int.ModEq.add_left (y j) hmul
  rw [mem_mvHenselLiftFinset_iff]
  refine forall_congr' fun i ↦ ?_
  have heval : MvPolynomial.eval (fun j ↦ y j + (p : ℤ) ^ l * (z j).val) (G i) ≡
      MvPolynomial.eval (fun j ↦ y j + (p : ℤ) ^ l * w j) (G i)
        [ZMOD ((p ^ (l + k) : ℕ) : ℤ)] :=
    mvPolynomial_eval_modEq_of_modEq (G i) hmod
  have hcast := (ZMod.intCast_eq_intCast_iff _ _ _).mpr heval
  rw [hcast]

end Definitions

section Taylor

/-- First-order multivariate Taylor congruence for integer polynomials modulo $M^2$:
`MvPolynomial.eval (y + M • z) F` is congruent modulo $M^2$ to
`MvPolynomial.eval y F + M * ∑ j, MvPolynomial.eval y (MvPolynomial.pderiv j F) * z j`. -/
theorem mvPolynomial_eval_add_smul_modEq {n : ℕ} (F : MvPolynomial (Fin n) ℤ)
    (y z : Fin n → ℤ) (M : ℤ) :
    MvPolynomial.eval (y + M • z) F ≡
      MvPolynomial.eval y F + M * ∑ j : Fin n, MvPolynomial.eval y (MvPolynomial.pderiv j F) * z j
        [ZMOD M ^ 2] := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp
  | add P Q ihP ihQ =>
    have hadd := ihP.add ihQ
    simp only [map_add, add_mul, Finset.sum_add_distrib, mul_add] at hadd ⊢
    convert hadd using 1
    ring
  | mul_X P i ihP =>
    have hxi : (y + M • z) i = y i + M * z i := by simp
    have hmul := ihP.mul_right (y i + M * z i)
    have hsum : ∑ j : Fin n,
        MvPolynomial.eval y (MvPolynomial.pderiv j (P * MvPolynomial.X i)) * z j =
        (∑ j : Fin n, MvPolynomial.eval y (MvPolynomial.pderiv j P) * z j) * y i +
          MvPolynomial.eval y P * z i := by
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
        apply_ite (MvPolynomial.eval y), map_add, map_mul, map_one, map_zero,
        MvPolynomial.eval_X, add_mul, Finset.sum_add_distrib]
      have hfirst : ∑ x : Fin n, MvPolynomial.eval y (MvPolynomial.pderiv x P) * y i * z x =
          (∑ j : Fin n, MvPolynomial.eval y (MvPolynomial.pderiv j P) * z j) * y i := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hsecond : ∑ x : Fin n,
          MvPolynomial.eval y P * (if i = x then (1 : ℤ) else 0) * z x =
          MvPolynomial.eval y P * z i := by
        simp [mul_ite, ite_mul]
      rw [hfirst, hsecond]
    rw [map_mul, MvPolynomial.eval_X, hxi]
    refine hmul.trans ?_
    have halg : (MvPolynomial.eval y P +
          M * ∑ j : Fin n, MvPolynomial.eval y (MvPolynomial.pderiv j P) * z j) *
          (y i + M * z i) =
        MvPolynomial.eval y (P * MvPolynomial.X i) +
          M * ∑ j : Fin n,
            MvPolynomial.eval y (MvPolynomial.pderiv j (P * MvPolynomial.X i)) * z j +
          M ^ 2 *
            ((∑ j : Fin n, MvPolynomial.eval y (MvPolynomial.pderiv j P) * z j) * z i) := by
      rw [hsum, map_mul, MvPolynomial.eval_X]
      ring
    rw [halg]
    simp

end Taylor

section Counting

private lemma mvJacobianMod_add_pow_smul {m n p l : ℕ} (hl : 1 ≤ l)
    (G : Fin m → MvPolynomial (Fin n) ℤ) (y : Fin n → ℤ) (w : Fin n → ℤ) :
    mvJacobianMod p G (fun j ↦ y j + (p : ℤ) ^ l * w j) = mvJacobianMod p G y := by
  ext i j
  rw [mvJacobianMod_apply, mvJacobianMod_apply, ZMod.intCast_eq_intCast_iff]
  refine mvPolynomial_eval_modEq_of_modEq (MvPolynomial.pderiv j (G i)) fun r ↦ ?_
  rw [Int.modEq_iff_dvd]
  have hdvd_p : (p : ℤ) ∣ (p : ℤ) ^ l := dvd_pow_self (p : ℤ) (by omega)
  simpa using dvd_mul_of_dvd_left hdvd_p (w r)

private lemma card_filter_mulVec_eq_of_mem {m n p : ℕ} [Fact p.Prime]
    (A : Matrix (Fin m) (Fin n) (ZMod p)) (c : Fin m → ZMod p)
    {v₀ : Fin n → ZMod p} (hv₀ : A.mulVec v₀ = c) :
    (Finset.univ.filter fun v : Fin n → ZMod p ↦ A.mulVec v = c).card =
      p ^ (n - A.rank) := by
  classical
  have hbij : (Finset.univ.filter fun v : Fin n → ZMod p ↦ A.mulVec v = c).card =
      (Finset.univ : Finset (LinearMap.ker A.mulVecLin)).card := by
    refine Finset.card_bij (fun v hv ↦ ⟨v - v₀, ?_⟩) ?_ ?_ ?_
    · rw [LinearMap.mem_ker, map_sub, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
      have hv' : A.mulVec v = c := (Finset.mem_filter.mp hv).2
      rw [hv', hv₀, sub_self]
    · intro _ _
      exact Finset.mem_univ _
    · intro v₁ _ v₂ _ h
      exact sub_left_inj.mp (congrArg Subtype.val h)
    · rintro ⟨u, hu⟩ _
      refine ⟨u + v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [← Matrix.mulVecLin_apply, map_add, LinearMap.mem_ker.mp hu, zero_add]
        exact hv₀
      · ext j; simp
  have hcardK : (Finset.univ : Finset (LinearMap.ker A.mulVecLin)).card =
      p ^ Module.finrank (ZMod p) (LinearMap.ker A.mulVecLin) := by
    rw [Finset.card_univ, Module.card_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker A.mulVecLin),
      ZMod.card]
  have hrn : A.rank + Module.finrank (ZMod p) (LinearMap.ker A.mulVecLin) = n := by
    have h := A.mulVecLin.finrank_range_add_finrank_ker
    rwa [Module.finrank_fin_fun (ZMod p), Matrix.finrank_range_mulVecLin] at h
  rw [hbij, hcardK, Nat.eq_sub_of_add_eq' hrn]

private lemma card_filter_linearMap_eq_le {m n p : ℕ} [Fact p.Prime]
    (A : Matrix (Fin m) (Fin n) (ZMod p)) (c : Fin m → ZMod p) :
    (Finset.univ.filter fun v : Fin n → ZMod p ↦ A.mulVec v = c).card ≤
      p ^ (n - A.rank) := by
  classical
  set S := Finset.univ.filter fun v : Fin n → ZMod p ↦ A.mulVec v = c
  rcases S.eq_empty_or_nonempty with hS | ⟨v₀, hv₀⟩
  · rw [hS, Finset.card_empty]
    exact Nat.zero_le _
  · exact (card_filter_mulVec_eq_of_mem A c (Finset.mem_filter.mp hv₀).2).le

private lemma card_filter_linearMap_eq_of_rank_eq {m n p : ℕ} [Fact p.Prime]
    (A : Matrix (Fin m) (Fin n) (ZMod p)) (hA : A.rank = m) (c : Fin m → ZMod p) :
    (Finset.univ.filter fun v : Fin n → ZMod p ↦ A.mulVec v = c).card =
      p ^ (n - m) := by
  have hsurj : A.mulVec.Surjective :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hA)
  obtain ⟨v₀, hv₀⟩ := hsurj c
  rw [card_filter_mulVec_eq_of_mem A c hv₀, hA]

private lemma mvHenselLiftFinset_zero_card {m n p l : ℕ}
    (G : Fin m → MvPolynomial (Fin n) ℤ) (y : Fin n → ℤ)
    (hy : ∀ i : Fin m, (MvPolynomial.eval y (G i) : ZMod (p ^ l)) = 0) :
    (mvHenselLiftFinset p l 0 G y).card = 1 := by
  have huniv : mvHenselLiftFinset p l 0 G y = Finset.univ := by
    ext z
    simp only [mem_mvHenselLiftFinset_iff, Finset.mem_univ, iff_true]
    intro i
    have hz0 : ∀ j, (z j).val = 0 := fun j ↦ by
      have hlt : (z j).val < 1 := lt_of_lt_of_eq (ZMod.val_lt (z j)) (pow_zero p)
      omega
    have hy' : (fun j ↦ y j + (p : ℤ) ^ l * (z j).val) = y := funext fun j ↦ by
      rw [hz0 j]
      simp
    rw [hy']
    exact hy i
  rw [huniv, Finset.card_univ, Fintype.card_fun, ZMod.card, pow_zero, one_pow]

private lemma mvHenselLiftFinset_one_card_eq_filter {m n p l : ℕ} [Fact p.Prime] (hl : 1 ≤ l)
    (G : Fin m → MvPolynomial (Fin n) ℤ) (y : Fin n → ℤ)
    (hy : ∀ i : Fin m, (MvPolynomial.eval y (G i) : ZMod (p ^ l)) = 0) :
    (mvHenselLiftFinset p l 1 G y).card =
      (Finset.univ.filter fun v : Fin n → ZMod p ↦
        (mvJacobianMod p G y).mulVec v =
          fun i ↦ -((MvPolynomial.eval y (G i) / (p : ℤ) ^ l : ℤ) : ZMod p)).card := by
  classical
  have hp_pos : 0 < (p : ℤ) := Int.natCast_pos.mpr (Fact.out : p.Prime).pos
  have hpl_ne : (p : ℤ) ^ l ≠ 0 := pow_ne_zero l hp_pos.ne'
  have hb : ∀ i : Fin m, MvPolynomial.eval y (G i) =
      (p : ℤ) ^ l * (MvPolynomial.eval y (G i) / (p : ℤ) ^ l) := fun i ↦ by
    have hdvd : ((p ^ l : ℕ) : ℤ) ∣ MvPolynomial.eval y (G i) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hy i)
    push_cast at hdvd
    exact (Int.mul_ediv_cancel' hdvd).symm
  refine Finset.card_bij (fun z _ j ↦ ((z j).val : ZMod p)) ?_ ?_ ?_
  · intro z hz
    rw [mem_mvHenselLiftFinset_iff] at hz
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, funext fun i ↦ ?_⟩
    have hzi := hz i
    let w : Fin n → ℤ := fun j ↦ ((z j).val : ℤ)
    have hmod_sq := mvPolynomial_eval_add_smul_modEq (G i) y w ((p : ℤ) ^ l)
    have hdvd_pow : ((p ^ (l + 1) : ℕ) : ℤ) ∣ ((p : ℤ) ^ l) ^ 2 := by
      push_cast
      rw [← pow_mul]
      exact pow_dvd_pow (p : ℤ) (by omega)
    have hmod := hmod_sq.of_dvd hdvd_pow
    have heq_z : MvPolynomial.eval (y + (p : ℤ) ^ l • w) (G i) =
        MvPolynomial.eval (fun j ↦ y j + (p : ℤ) ^ l * (z j).val) (G i) := rfl
    rw [heq_z, hb i] at hmod
    have hdvd_l1 : ((p ^ (l + 1) : ℕ) : ℤ) ∣
        (p : ℤ) ^ l * (MvPolynomial.eval y (G i) / (p : ℤ) ^ l +
          ∑ j : Fin n, MvPolynomial.eval y (MvPolynomial.pderiv j (G i)) * (z j).val) := by
      rw [mul_add, Finset.mul_sum]
      have hsum_w : ∑ j : Fin n, (p : ℤ) ^ l *
          (MvPolynomial.eval y (MvPolynomial.pderiv j (G i)) * (z j).val) =
          (p : ℤ) ^ l * ∑ j : Fin n,
            MvPolynomial.eval y (MvPolynomial.pderiv j (G i)) * w j := by
        rw [Finset.mul_sum]
      rw [hsum_w]
      have h0 : ((p ^ (l + 1) : ℕ) : ℤ) ∣
          MvPolynomial.eval (fun j ↦ y j + (p : ℤ) ^ l * (z j).val) (G i) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzi
      exact Int.modEq_zero_iff_dvd.mp (hmod.symm.trans (Int.modEq_zero_iff_dvd.mpr h0))
    have hdvd_p : (p : ℤ) ∣ MvPolynomial.eval y (G i) / (p : ℤ) ^ l +
        ∑ j : Fin n, MvPolynomial.eval y (MvPolynomial.pderiv j (G i)) * (z j).val := by
      push_cast at hdvd_l1
      rw [pow_succ'] at hdvd_l1
      rcases hdvd_l1 with ⟨q, hq⟩
      refine ⟨q, mul_left_cancel₀ hpl_ne ?_⟩
      calc
        (p : ℤ) ^ l * (MvPolynomial.eval y (G i) / (p : ℤ) ^ l +
            ∑ j : Fin n, MvPolynomial.eval y (MvPolynomial.pderiv j (G i)) * (z j).val)
            = (p : ℤ) * (p : ℤ) ^ l * q := hq
        _ = (p : ℤ) ^ l * ((p : ℤ) * q) := by ring
    have hzmod : ((MvPolynomial.eval y (G i) / (p : ℤ) ^ l +
        ∑ j : Fin n, MvPolynomial.eval y (MvPolynomial.pderiv j (G i)) * (z j).val : ℤ) :
        ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_p
    push_cast at hzmod
    rw [Matrix.mulVec, dotProduct]
    simp only [mvJacobianMod_apply]
    exact eq_neg_of_add_eq_zero_right hzmod
  · intro z₁ _ z₂ _ heq
    ext j
    have hj := congrFun heq j
    have hval1 : (z₁ j).val < p := by simpa [pow_one] using ZMod.val_lt (z₁ j)
    have hval2 : (z₂ j).val < p := by simpa [pow_one] using ZMod.val_lt (z₂ j)
    have hval_eq : (z₁ j).val = (z₂ j).val := by
      have := congrArg ZMod.val hj
      rwa [ZMod.val_natCast_of_lt hval1, ZMod.val_natCast_of_lt hval2] at this
    exact ZMod.val_injective (p ^ 1) hval_eq
  · intro v hv
    rw [Finset.mem_filter] at hv
    let z : Fin n → ZMod (p ^ 1) := fun j ↦ ((v j).val : ZMod (p ^ 1))
    refine ⟨z, ?_, funext fun j ↦ ?_⟩
    · rw [mem_mvHenselLiftFinset_iff]
      intro i
      have hvi := congrFun hv.2 i
      have hval_eq : ∀ j, (z j).val = (v j).val := fun j ↦ by
        have hlt : (v j).val < p ^ 1 := by simpa [pow_one] using ZMod.val_lt (v j)
        exact ZMod.val_natCast_of_lt hlt
      let w : Fin n → ℤ := fun j ↦ ((z j).val : ℤ)
      have hmod_sq := mvPolynomial_eval_add_smul_modEq (G i) y w ((p : ℤ) ^ l)
      have hdvd_pow : ((p ^ (l + 1) : ℕ) : ℤ) ∣ ((p : ℤ) ^ l) ^ 2 := by
        push_cast
        rw [← pow_mul]
        exact pow_dvd_pow (p : ℤ) (by omega)
      have hmod := hmod_sq.of_dvd hdvd_pow
      have hzmod : ((MvPolynomial.eval y (G i) / (p : ℤ) ^ l +
          ∑ j : Fin n, MvPolynomial.eval y (MvPolynomial.pderiv j (G i)) * (z j).val : ℤ) :
          ZMod p) = 0 := by
        push_cast
        simp only [hval_eq, ZMod.natCast_zmod_val]
        rw [Matrix.mulVec, dotProduct] at hvi
        simp only [mvJacobianMod_apply] at hvi
        rw [add_comm, hvi, neg_add_cancel]
      have hdvd_p : (p : ℤ) ∣ MvPolynomial.eval y (G i) / (p : ℤ) ^ l +
          ∑ j : Fin n, MvPolynomial.eval y (MvPolynomial.pderiv j (G i)) * (z j).val :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzmod
      have hdvd_l1 : ((p ^ (l + 1) : ℕ) : ℤ) ∣
          (p : ℤ) ^ l * (MvPolynomial.eval y (G i) / (p : ℤ) ^ l +
            ∑ j : Fin n, MvPolynomial.eval y (MvPolynomial.pderiv j (G i)) * (z j).val) := by
        push_cast
        rw [pow_succ]
        exact mul_dvd_mul_left ((p : ℤ) ^ l) hdvd_p
      have heq_z : MvPolynomial.eval (y + (p : ℤ) ^ l • w) (G i) =
          MvPolynomial.eval (fun j ↦ y j + (p : ℤ) ^ l * (z j).val) (G i) := rfl
      rw [heq_z, hb i, ← mul_add] at hmod
      have hzero : MvPolynomial.eval (fun j ↦ y j + (p : ℤ) ^ l * (z j).val) (G i) ≡
          0 [ZMOD ((p ^ (l + 1) : ℕ) : ℤ)] :=
        hmod.trans (Int.modEq_zero_iff_dvd.mpr hdvd_l1)
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.modEq_zero_iff_dvd.mp hzero)
    · have hlt : (v j).val < p ^ 1 := by simpa [pow_one] using ZMod.val_lt (v j)
      rw [ZMod.val_natCast_of_lt hlt, ZMod.natCast_zmod_val]

private lemma card_mvHenselLiftFinset_one_le {m n p l : ℕ} [Fact p.Prime] (hl : 1 ≤ l)
    (G : Fin m → MvPolynomial (Fin n) ℤ) (y : Fin n → ℤ)
    (hy : ∀ i : Fin m, (MvPolynomial.eval y (G i) : ZMod (p ^ l)) = 0) :
    (mvHenselLiftFinset p l 1 G y).card ≤ p ^ (n - (mvJacobianMod p G y).rank) := by
  rw [mvHenselLiftFinset_one_card_eq_filter hl G y hy]
  exact card_filter_linearMap_eq_le _ _

private lemma card_mvHenselLiftFinset_one_eq {m n p l : ℕ} [Fact p.Prime] (hl : 1 ≤ l)
    (G : Fin m → MvPolynomial (Fin n) ℤ) (y : Fin n → ℤ)
    (hy : ∀ i : Fin m, (MvPolynomial.eval y (G i) : ZMod (p ^ l)) = 0)
    (hrank : (mvJacobianMod p G y).rank = m) :
    (mvHenselLiftFinset p l 1 G y).card = p ^ (n - m) := by
  rw [mvHenselLiftFinset_one_card_eq_filter hl G y hy]
  exact card_filter_linearMap_eq_of_rank_eq _ hrank _

private lemma card_mvHenselLiftFinset_step_eq_sum {m n p l k : ℕ} [Fact p.Prime]
    (G : Fin m → MvPolynomial (Fin n) ℤ) (y : Fin n → ℤ) :
    (mvHenselLiftFinset p l (k + 1) G y).card =
      ∑ z₀ ∈ mvHenselLiftFinset p l k G y,
        (mvHenselLiftFinset p (l + k) 1 G
          (fun j ↦ y j + (p : ℤ) ^ l * (z₀ j).val)).card := by
  classical
  let proj : (Fin n → ZMod (p ^ (k + 1))) → (Fin n → ZMod (p ^ k)) :=
    fun z j ↦ ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k)) (z j)
  have hmaps : (mvHenselLiftFinset p l (k + 1) G y : Set (Fin n → ZMod (p ^ (k + 1)))).MapsTo
      proj (mvHenselLiftFinset p l k G y) := by
    intro z hz
    rw [Finset.mem_coe, mem_mvHenselLiftFinset_iff] at hz
    rw [Finset.mem_coe]
    have hw : ∀ j, (((z j).val : ℤ) : ZMod (p ^ k)) = proj z j := fun j ↦ by
      simp only [proj, Int.cast_natCast]
      conv_rhs => rw [← ZMod.natCast_zmod_val (z j)]
      rw [map_natCast]
    rw [mem_mvHenselLiftFinset_iff_int _ hw]
    intro i
    have hi := ZMod.castHom (pow_dvd_pow p (Nat.add_le_add_left (Nat.le_succ k) l))
      (ZMod (p ^ (l + k)))
    have := congrArg hi (hz i)
    simpa [map_zero, map_intCast] using this
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun z₀ _ ↦ ?_
  let y' : Fin n → ℤ := fun j ↦ y j + (p : ℤ) ^ l * (z₀ j).val
  refine (Finset.card_bij
    (fun u _ j ↦ (((z₀ j).val + p ^ k * (u j).val : ℕ) : ZMod (p ^ (k + 1)))) ?_ ?_ ?_).symm
  · intro u hu
    rw [mem_mvHenselLiftFinset_iff] at hu
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · let w : Fin n → ℤ := fun j ↦ ((z₀ j).val : ℤ) + (p : ℤ) ^ k * (u j).val
      have hw : ∀ j, (w j : ZMod (p ^ (k + 1))) =
          (((z₀ j).val + p ^ k * (u j).val : ℕ) : ZMod (p ^ (k + 1))) := fun j ↦ by
        simp [w]
      rw [mem_mvHenselLiftFinset_iff_int w hw]
      intro i
      have hadd_eq : (fun j ↦ y j + (p : ℤ) ^ l * w j) =
          fun j ↦ y' j + (p : ℤ) ^ (l + k) * (u j).val := funext fun j ↦ by
        simp only [y', w, pow_add]
        ring
      have hpow_eq : (l + k) + 1 = l + (k + 1) := by omega
      rw [hadd_eq]
      have hcong := congrArg (ZMod.ringEquivCongr (congrArg (p ^ ·) hpow_eq)) (hu i)
      rw [ZMod.ringEquivCongr_intCast, map_zero] at hcong
      exact hcong
    · ext j
      simp only [proj, Nat.cast_add, Nat.cast_mul, map_add, map_mul, map_natCast,
        ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]
  · intro u₁ _ u₂ _ heq
    ext j
    have hj := congrFun heq j
    have hlt1 : (z₀ j).val + p ^ k * (u₁ j).val < p ^ (k + 1) := by
      have hz0 : (z₀ j).val < p ^ k := ZMod.val_lt (z₀ j)
      have hu1 : (u₁ j).val < p := by simpa [pow_one] using ZMod.val_lt (u₁ j)
      calc
        (z₀ j).val + p ^ k * (u₁ j).val < p ^ k + p ^ k * (u₁ j).val :=
          Nat.add_lt_add_right hz0 _
        _ = p ^ k * ((u₁ j).val + 1) := by ring
        _ ≤ p ^ k * p := Nat.mul_le_mul_left _ hu1
        _ = p ^ (k + 1) := (pow_succ p k).symm
    have hlt2 : (z₀ j).val + p ^ k * (u₂ j).val < p ^ (k + 1) := by
      have hz0 : (z₀ j).val < p ^ k := ZMod.val_lt (z₀ j)
      have hu2 : (u₂ j).val < p := by simpa [pow_one] using ZMod.val_lt (u₂ j)
      calc
        (z₀ j).val + p ^ k * (u₂ j).val < p ^ k + p ^ k * (u₂ j).val :=
          Nat.add_lt_add_right hz0 _
        _ = p ^ k * ((u₂ j).val + 1) := by ring
        _ ≤ p ^ k * p := Nat.mul_le_mul_left _ hu2
        _ = p ^ (k + 1) := (pow_succ p k).symm
    have hval_eq := congrArg ZMod.val hj
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval_eq
    have hmul_eq : p ^ k * (u₁ j).val = p ^ k * (u₂ j).val := Nat.add_left_cancel hval_eq
    have hpk_pos : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
    exact ZMod.val_injective (p ^ 1) (Nat.mul_left_cancel hpk_pos hmul_eq)
  · intro z hz
    rw [Finset.mem_filter, mem_mvHenselLiftFinset_iff] at hz
    rcases hz with ⟨hz_mem, hproj⟩
    have hmod_z : ∀ j, (z j).val % p ^ k = (z₀ j).val := fun j ↦ by
      have hpj : proj z j = z₀ j := congrFun hproj j
      have hcast : ((z j).val : ZMod (p ^ k)) = z₀ j := by
        simpa [proj] using hpj
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast] at hval
    have hdiv_lt : ∀ j, (z j).val / p ^ k < p ^ 1 := fun j ↦ by
      rw [pow_one]
      exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt (z j)) (pow_succ p k))
    let u : Fin n → ZMod (p ^ 1) := fun j ↦ (((z j).val / p ^ k : ℕ) : ZMod (p ^ 1))
    refine ⟨u, ?_, funext fun j ↦ ?_⟩
    · rw [mem_mvHenselLiftFinset_iff]
      intro i
      have hu_val : ∀ j, (u j).val = (z j).val / p ^ k := fun j ↦
        ZMod.val_natCast_of_lt (hdiv_lt j)
      have hz_eq : ∀ j, (z j).val = (z₀ j).val + p ^ k * (u j).val := fun j ↦ by
        rw [hu_val j, ← hmod_z j, Nat.mod_add_div]
      have hadd_eq : (fun j ↦ y' j + (p : ℤ) ^ (l + k) * (u j).val) =
          fun j ↦ y j + (p : ℤ) ^ l * (z j).val := funext fun j ↦ by
        simp only [y', hz_eq j]
        push_cast
        rw [pow_add]
        ring
      have hpow_eq : l + (k + 1) = (l + k) + 1 := by omega
      rw [hadd_eq]
      have hcong := congrArg (ZMod.ringEquivCongr (congrArg (p ^ ·) hpow_eq)) (hz_mem i)
      rw [ZMod.ringEquivCongr_intCast, map_zero] at hcong
      exact hcong
    · have hu_val : (u j).val = (z j).val / p ^ k := ZMod.val_natCast_of_lt (hdiv_lt j)
      rw [hu_val, ← hmod_z j, Nat.mod_add_div, ZMod.natCast_zmod_val]

/-- **Multivariate Hensel lifting upper bound**: if $p$ is prime, $l \ge 1$, and
$G_i(y) \equiv 0 \pmod{p^l}$ for all $i$, then the number of lifts in
`PaperLib.ZMod.mvHenselLiftFinset p l k G y` is at most
$p^{k(n - \mathrm{rank}(J_G(y) \bmod p))}$. -/
theorem card_mvHenselLiftFinset_le {m n p l k : ℕ} [Fact p.Prime] (hl : 1 ≤ l)
    (G : Fin m → MvPolynomial (Fin n) ℤ) (y : Fin n → ℤ)
    (hy : ∀ i : Fin m, (MvPolynomial.eval y (G i) : ZMod (p ^ l)) = 0) :
    (mvHenselLiftFinset p l k G y).card ≤ p ^ (k * (n - (mvJacobianMod p G y).rank)) := by
  induction k with
  | zero =>
    conv_rhs => rw [zero_mul, pow_zero]
    exact (mvHenselLiftFinset_zero_card G y hy).le
  | succ k ih =>
    rw [card_mvHenselLiftFinset_step_eq_sum]
    have hstep : ∀ z₀ ∈ mvHenselLiftFinset p l k G y,
        (mvHenselLiftFinset p (l + k) 1 G
          (fun j ↦ y j + (p : ℤ) ^ l * (z₀ j).val)).card ≤
          p ^ (n - (mvJacobianMod p G y).rank) := fun z₀ hz₀ ↦ by
      rw [mem_mvHenselLiftFinset_iff] at hz₀
      let y' : Fin n → ℤ := fun j ↦ y j + (p : ℤ) ^ l * (z₀ j).val
      have hj_eq : mvJacobianMod p G y' = mvJacobianMod p G y :=
        mvJacobianMod_add_pow_smul hl G y fun j ↦ ((z₀ j).val : ℤ)
      have h1 := card_mvHenselLiftFinset_one_le (l := l + k) (by omega) G y' hz₀
      rwa [hj_eq] at h1
    calc
      ∑ z₀ ∈ mvHenselLiftFinset p l k G y,
          (mvHenselLiftFinset p (l + k) 1 G
            (fun j ↦ y j + (p : ℤ) ^ l * (z₀ j).val)).card
          ≤ ∑ _z₀ ∈ mvHenselLiftFinset p l k G y, p ^ (n - (mvJacobianMod p G y).rank) :=
        Finset.sum_le_sum hstep
      _ = (mvHenselLiftFinset p l k G y).card * p ^ (n - (mvJacobianMod p G y).rank) := by
        rw [Finset.sum_const, smul_eq_mul]
      _ ≤ p ^ (k * (n - (mvJacobianMod p G y).rank)) * p ^ (n - (mvJacobianMod p G y).rank) :=
        Nat.mul_le_mul_right _ ih
      _ = p ^ ((k + 1) * (n - (mvJacobianMod p G y).rank)) := by
        rw [← pow_add, Nat.add_mul, one_mul]

/-- **Multivariate Hensel lifting exact count**: if $p$ is prime, $l \ge 1$,
$G_i(y) \equiv 0 \pmod{p^l}$ for all $i$, and the modulo-$p$ Jacobian
`PaperLib.ZMod.mvJacobianMod p G y` has full row rank $m$, then
`#(mvHenselLiftFinset p l k G y) = p ^ (k * (n - m))`. -/
theorem card_mvHenselLiftFinset_eq {m n p l k : ℕ} [Fact p.Prime] (hl : 1 ≤ l)
    (G : Fin m → MvPolynomial (Fin n) ℤ) (y : Fin n → ℤ)
    (hy : ∀ i : Fin m, (MvPolynomial.eval y (G i) : ZMod (p ^ l)) = 0)
    (hrank : (mvJacobianMod p G y).rank = m) :
    (mvHenselLiftFinset p l k G y).card = p ^ (k * (n - m)) := by
  induction k with
  | zero =>
    conv_rhs => rw [zero_mul, pow_zero]
    exact mvHenselLiftFinset_zero_card G y hy
  | succ k ih =>
    rw [card_mvHenselLiftFinset_step_eq_sum]
    have hstep : ∀ z₀ ∈ mvHenselLiftFinset p l k G y,
        (mvHenselLiftFinset p (l + k) 1 G
          (fun j ↦ y j + (p : ℤ) ^ l * (z₀ j).val)).card = p ^ (n - m) := fun z₀ hz₀ ↦ by
      rw [mem_mvHenselLiftFinset_iff] at hz₀
      let y' : Fin n → ℤ := fun j ↦ y j + (p : ℤ) ^ l * (z₀ j).val
      have hj_eq : mvJacobianMod p G y' = mvJacobianMod p G y :=
        mvJacobianMod_add_pow_smul hl G y fun j ↦ ((z₀ j).val : ℤ)
      exact card_mvHenselLiftFinset_one_eq (l := l + k) (by omega) G y' hz₀
        ((congrArg Matrix.rank hj_eq).trans hrank)
    rw [Finset.sum_congr rfl hstep, Finset.sum_const, smul_eq_mul, ih, ← pow_add,
      Nat.add_mul, one_mul]

end Counting

section Witnesses

private theorem card_mvHenselLiftFinset_circle_witness :
    let G : Fin 1 → MvPolynomial (Fin 2) ℤ :=
      fun _ ↦ MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1
    let y : Fin 2 → ℤ := ![1, 0]
    (∀ i : Fin 1, (MvPolynomial.eval y (G i) : ZMod (3 ^ 1)) = 0) ∧
      (mvJacobianMod 3 G y).rank = 1 ∧
        ∀ ⦃l k : ℕ⦄, 1 ≤ l → (mvHenselLiftFinset 3 l k G y).card = 3 ^ k := by
  intro G y
  have hy_int : ∀ i : Fin 1, MvPolynomial.eval y (G i) = 0 := fun i ↦ by
    simp [G, y]
  have hy1 : ∀ i : Fin 1, (MvPolynomial.eval y (G i) : ZMod (3 ^ 1)) = 0 := fun i ↦ by
    simp [hy_int i]
  have hrank : (mvJacobianMod 3 G y).rank = 1 := by
    refine le_antisymm ((mvJacobianMod 3 G y).rank_le_height.trans (by simp)) ?_
    have hmul : (mvJacobianMod 3 G y).mulVec ![1, 0] 0 ≠ 0 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [G, y, mvJacobianMod_apply, map_sub, map_add, map_pow, map_one, map_zero,
        map_natCast, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_one, sub_zero, map_mul,
        MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      decide
    have hne : LinearMap.range (mvJacobianMod 3 G y).mulVecLin ≠ ⊥ := by
      intro hbot
      have hmem : (mvJacobianMod 3 G y).mulVec ![1, 0] ∈
          LinearMap.range (mvJacobianMod 3 G y).mulVecLin := ⟨![1, 0], rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hmul (congrFun hmem 0)
    rw [← Matrix.finrank_range_mulVecLin]
    exact Submodule.one_le_finrank_iff.mpr hne
  refine ⟨hy1, hrank, fun l k hl ↦ ?_⟩
  have hyl : ∀ i : Fin 1, (MvPolynomial.eval y (G i) : ZMod (3 ^ l)) = 0 := fun i ↦ by
    simp [hy_int i]
  simpa using card_mvHenselLiftFinset_eq hl G y hyl hrank

private theorem card_mvHenselLiftFinset_rank_drop_witness :
    let G : Fin 1 → MvPolynomial (Fin 1) ℤ := fun _ ↦ MvPolynomial.X 0 ^ 2 - 3
    let y : Fin 1 → ℤ := 0
    (∀ i : Fin 1, (MvPolynomial.eval y (G i) : ZMod (3 ^ 1)) = 0) ∧
      (mvJacobianMod 3 G y).rank = 0 ∧ (mvHenselLiftFinset 3 1 1 G y).card = 0 := by
  intro G y
  have hy1 : ∀ i : Fin 1, (MvPolynomial.eval y (G i) : ZMod (3 ^ 1)) = 0 := fun i ↦ by
    simp only [G, y, map_sub, map_pow, MvPolynomial.eval_X, Pi.zero_apply, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub, map_ofNat]
    decide
  have hjac : mvJacobianMod 3 G y = 0 := by
    ext i j
    simp only [G, y, mvJacobianMod_apply, map_sub, map_pow, MvPolynomial.pderiv_pow,
      map_mul, MvPolynomial.eval_X, Pi.zero_apply, Matrix.zero_apply]
    have h3 : MvPolynomial.pderiv j (3 : MvPolynomial (Fin 1) ℤ) = 0 := by
      rw [show (3 : MvPolynomial (Fin 1) ℤ) = MvPolynomial.C 3 from rfl, MvPolynomial.pderiv_C]
    simp [h3]
  have hrank : (mvJacobianMod 3 G y).rank = 0 := by
    rw [hjac, Matrix.rank_zero]
  have hcard : (mvHenselLiftFinset 3 1 1 G y).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    rw [mem_mvHenselLiftFinset_iff] at hz
    have hz0 := hz 0
    simp only [G, y, Pi.zero_apply, zero_add, pow_one, map_sub, map_pow, MvPolynomial.eval_X,
      map_ofNat] at hz0
    push_cast at hz0
    have hmul9 : ((3 : ZMod (3 ^ (1 + 1))) * (z 0).val) ^ 2 = 0 := by
      have h9 : (9 : ZMod (3 ^ (1 + 1))) = 0 := by decide
      calc
        ((3 : ZMod (3 ^ (1 + 1))) * (z 0).val) ^ 2
            = (9 : ZMod (3 ^ (1 + 1))) * ((z 0).val : ZMod (3 ^ (1 + 1))) ^ 2 := by ring
        _ = 0 := by rw [h9, zero_mul]
    rw [hmul9, zero_sub] at hz0
    exact (by decide : (-3 : ZMod (3 ^ (1 + 1))) ≠ 0) hz0
  exact ⟨hy1, hrank, hcard⟩

end Witnesses

end PaperLib.ZMod
