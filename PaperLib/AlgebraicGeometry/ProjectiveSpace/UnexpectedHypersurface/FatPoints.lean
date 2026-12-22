/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.UnexpectedHypersurface.Basic
public import PaperLib.NumberTheory.Height.ProjectiveMorphism
public import TauCeti.RingTheory.MvPolynomial.OrderAt

import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Fat Point Ideals, Order of Vanishing, and Unexpected Hypersurfaces

Foundations for single fat points $mP$ in projective space
$\mathbb{P}^n_K = \mathbb{P}_K(K^{n+1})$, their homogeneous ideals
$I_P^m \subseteq K[X_0, \dots, X_n]$, their Hilbert function and order of vanishing
characterizations, and linear-system criteria for unexpected hypersurfaces. All results are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Fat point conditions and ideals (`PaperLib.Projectivization.fatPointConditions`,
   `PaperLib.Projectivization.fatPointIdeal`)**: the expected condition count $\binom{n + m - 1}{n}$
   (and $0$ for $m = 0$) and the homogeneous $m$-th power ideal $I_P^m$ of a projective point
   $P \in \mathbb{P}^n_K$.
2. **Order-of-vanishing and Hessian characterizations**:
   `PaperLib.MvPolynomial.mem_pow_homogEvalIdeal_iff_le_orderAt` and
   `PaperLib.Projectivization.mem_fatPointIdeal_iff_le_orderAt` characterize membership of a
   homogeneous form in $I_P^m$ via `MvPolynomial.orderAt`; in characteristic zero and degree
   $d \ge 2$, `PaperLib.MvPolynomial.mem_pow_three_homogEvalIdeal_iff_pderiv_pderiv_eval_eq_zero`
   and `PaperLib.Projectivization.mem_fatPointIdeal_three_iff_pderiv_pderiv_eval_eq_zero` reduce
   triple-point vanishing ($m = 3$) via Euler's homogeneous identity to vanishing of second-order
   partial derivatives.
3. **Hilbert function of a single fat point**:
   `PaperLib.Projectivization.idealHomogPiece_fatPointIdeal_eq_bot_of_lt` ($[I_P^m]_d = 0$ for
   $d < m$) and `PaperLib.Projectivization.hilbertFun_fatPointIdeal_of_le`
   ($H(R / I_P^m, d) = \binom{n + m - 1}{n}$ for $1 \le m \le d + 1$, and $0$ for $m = 0$).
4. **Unexpected hypersurfaces and criteria**:
   `PaperLib.Projectivization.AdmitsUnexpectedMember`,
   `PaperLib.Projectivization.HasUnexpectedHypersurface`,
   `PaperLib.Projectivization.HasUnexpectedCurve`, base-case sharpness theorems
   `PaperLib.Projectivization.not_admitsUnexpectedMember_zero`,
   `PaperLib.Projectivization.not_admitsUnexpectedMember_one`,
   `PaperLib.Projectivization.not_admitsUnexpectedMember_top_of_le`,
   `PaperLib.Projectivization.not_admitsUnexpectedMember_top_two_two_rat`, positive non-vacuity
   witness `PaperLib.Projectivization.admitsUnexpectedMember_span_binary_quadrics_rat`, and
   parameterized criteria `PaperLib.Projectivization.admitsUnexpectedMember_of_linearIndependent`,
   `PaperLib.Projectivization.admitsUnexpectedMember_of_isBasePointFreeHomogeneous`, and
   `PaperLib.Projectivization.hasUnexpectedHypersurface_of_pderiv_pderiv_eval_eq_zero`.

## Main definitions

* `PaperLib.Projectivization.fatPointConditions`: expected number of linear conditions imposed by
  a fat point of multiplicity `m` in `ℙ^n_K`.
* `PaperLib.Projectivization.fatPointIdeal`: homogeneous fat-point ideal `I_P ^ m`.
* `PaperLib.Projectivization.AdmitsUnexpectedMember`: linear system admitting an unexpected
  member at a general fat point of multiplicity `m`.
* `PaperLib.Projectivization.HasUnexpectedHypersurface`,
  `PaperLib.Projectivization.HasUnexpectedCurve`: unexpected hypersurfaces in `ℙ^n_K` and
  unexpected curves in `ℙ²_K`.

## Main results

* `PaperLib.Projectivization.fatPointConditions_def`,
  `PaperLib.Projectivization.fatPointConditions_zero`,
  `PaperLib.Projectivization.fatPointConditions_succ`,
  `PaperLib.Projectivization.fatPointConditions_two_three`
* `PaperLib.Projectivization.fatPointIdeal_def`, `PaperLib.Projectivization.fatPointIdeal_zero`,
  `PaperLib.Projectivization.fatPointIdeal_one`, `PaperLib.Projectivization.fatPointIdeal_mk`,
  `PaperLib.Projectivization.isHomogeneous_fatPointIdeal`
* `PaperLib.Projectivization.admitsUnexpectedMember_def`,
  `PaperLib.Projectivization.admitsUnexpectedMember_iff`,
  `PaperLib.Projectivization.hasUnexpectedHypersurface_def`,
  `PaperLib.Projectivization.hasUnexpectedHypersurface_iff`,
  `PaperLib.Projectivization.hasUnexpectedCurve_iff`
* `PaperLib.MvPolynomial.mem_pow_homogEvalIdeal_iff_le_orderAt`,
  `PaperLib.MvPolynomial.mem_pow_three_homogEvalIdeal_iff_pderiv_pderiv_eval_eq_zero`,
  `PaperLib.Projectivization.mem_fatPointIdeal_iff_le_orderAt`,
  `PaperLib.Projectivization.mem_fatPointIdeal_three_iff_pderiv_pderiv_eval_eq_zero`
* `PaperLib.Projectivization.idealHomogPiece_fatPointIdeal_eq_bot_of_lt`,
  `PaperLib.Projectivization.hilbertFun_fatPointIdeal_of_le`
* `PaperLib.Projectivization.not_admitsUnexpectedMember_zero`,
  `PaperLib.Projectivization.not_admitsUnexpectedMember_one`,
  `PaperLib.Projectivization.not_admitsUnexpectedMember_top_of_le`,
  `PaperLib.Projectivization.not_admitsUnexpectedMember_top_two_two_rat`,
  `PaperLib.Projectivization.admitsUnexpectedMember_span_binary_quadrics_rat`,
  `PaperLib.Projectivization.admitsUnexpectedMember_of_linearIndependent`,
  `PaperLib.Projectivization.admitsUnexpectedMember_of_isBasePointFreeHomogeneous`,
  `PaperLib.Projectivization.hasUnexpectedHypersurface_of_pderiv_pderiv_eval_eq_zero`

## References

* D. Cook, B. Harbourne, J. Migliore, and U. Nagel, *Line arrangements and configurations of
  points with an unexpected geometric property*, Compositio Mathematica (2018),
  `doi:10.1112/s0010437x18007376`.
* B. Harbourne, J. Migliore, U. Nagel, and Z. Teitler, *Unexpected Hypersurfaces and Where to
  Find Them*, Michigan Mathematical Journal (2020), `doi:10.1307/mmj/1593741748`.
* Jakub Kabat, Beata Strycharz-Szemberg, *Diminished Fermat-type arrangements and unexpected
  curves*, arXiv:2003.02596 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped LinearAlgebra.Projectivization

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Fat point conditions and ideals -/

namespace PaperLib.Projectivization

open _root_.Projectivization
open PaperLib

/-- The expected number of independent linear conditions imposed on forms in `K[X_0, ..., X_n]`
by a fat point of multiplicity `m`: `0` when `m = 0`, and `(n + m - 1).choose n` when `m ≥ 1`. -/
def fatPointConditions (n m : ℕ) : ℕ :=
  match m with
  | 0 => 0
  | k + 1 => (n + k).choose n

/-- Definitional equation for `PaperLib.Projectivization.fatPointConditions`. -/
theorem fatPointConditions_def (n m : ℕ) :
    fatPointConditions n m = match m with | 0 => 0 | k + 1 => (n + k).choose n := by rfl

@[simp, grind =]
theorem fatPointConditions_zero (n : ℕ) : fatPointConditions n 0 = 0 := by rfl

@[simp, grind =]
theorem fatPointConditions_succ (n k : ℕ) :
    fatPointConditions n (k + 1) = (n + k).choose n := by rfl

/-- A triple point in `ℙ²` imposes `6` expected linear conditions. -/
theorem fatPointConditions_two_three : fatPointConditions 2 3 = 6 := by decide

/-- The homogeneous fat-point ideal `I_P ^ m ⊆ K[X_0, ..., X_n]` of multiplicity `m` at
`P : ℙ K (Fin (n + 1) → K)`. -/
noncomputable def fatPointIdeal {K : Type*} [Field K] {n : ℕ}
    (P : ℙ K (Fin (n + 1) → K)) (m : ℕ) : Ideal (MvPolynomial (Fin (n + 1)) K) :=
  (MvPolynomial.homogEvalIdeal P.rep).toIdeal ^ m

/-- Definitional equation for `PaperLib.Projectivization.fatPointIdeal`. -/
theorem fatPointIdeal_def {K : Type*} [Field K] {n : ℕ}
    (P : ℙ K (Fin (n + 1) → K)) (m : ℕ) :
    fatPointIdeal P m = (MvPolynomial.homogEvalIdeal P.rep).toIdeal ^ m := by rfl

@[simp, grind =]
theorem fatPointIdeal_zero {K : Type*} [Field K] {n : ℕ} (P : ℙ K (Fin (n + 1) → K)) :
    fatPointIdeal P 0 = ⊤ := by
  rw [fatPointIdeal_def, pow_zero, Ideal.one_eq_top]

@[simp, grind =]
theorem fatPointIdeal_one {K : Type*} [Field K] {n : ℕ} (P : ℙ K (Fin (n + 1) → K)) :
    fatPointIdeal P 1 = (MvPolynomial.homogEvalIdeal P.rep).toIdeal := by
  rw [fatPointIdeal_def, pow_one]

@[simp, grind =]
theorem fatPointIdeal_mk {K : Type*} [Field K] {n : ℕ}
    {v : Fin (n + 1) → K} (hv : v ≠ 0) (m : ℕ) :
    fatPointIdeal (mk K v hv) m = (MvPolynomial.homogEvalIdeal v).toIdeal ^ m := by
  rw [fatPointIdeal_def, homogEvalIdeal_mk_rep]

/-- `fatPointIdeal P m` is a homogeneous ideal in `K[X_0, ..., X_n]` for every `P` and `m`. -/
theorem isHomogeneous_fatPointIdeal {K : Type*} [Field K] {n : ℕ}
    (P : ℙ K (Fin (n + 1) → K)) (m : ℕ) :
    (fatPointIdeal P m).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) := by
  rw [fatPointIdeal_def]
  induction m with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact Ideal.IsHomogeneous.top _
  | succ m ih =>
    rw [pow_succ]
    exact ih.mul (MvPolynomial.homogEvalIdeal P.rep).isHomogeneous

end PaperLib.Projectivization

/-! ### 2. Order-of-vanishing and Hessian characterizations -/

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial
open PaperLib

section OrderAtPow

variable {K : Type*} [Field K] {n : ℕ}

private noncomputable def shiftAtCoord (v : Fin (n + 1) → K) (i₀ : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) K ≃ₐ[K] MvPolynomial (Fin (n + 1)) K :=
  AlgEquiv.ofAlgHom
    (aeval fun j ↦ if j = i₀ then X i₀ else X j + C (v j / v i₀) * X i₀)
    (aeval fun j ↦ if j = i₀ then X i₀ else X j - C (v j / v i₀) * X i₀)
    (algHom_ext fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simp
      · simp [hj])
    (algHom_ext fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simp
      · simp [hj])

private lemma shiftAtCoord_isHomogeneous {v : Fin (n + 1) → K} {i₀ : Fin (n + 1)} {d : ℕ}
    {p : MvPolynomial (Fin (n + 1)) K} (hp : p.IsHomogeneous d) :
    (shiftAtCoord v i₀ p).IsHomogeneous d := by
  have ha : (aeval (fun j ↦ if j = i₀ then (X i₀ : MvPolynomial (Fin (n + 1)) K)
      else X j + C (v j / v i₀) * X i₀) p).IsHomogeneous (1 * d) :=
    hp.aeval _ fun j ↦ by
      split_ifs
      · exact isHomogeneous_X K i₀
      · exact (isHomogeneous_X K j).add ((isHomogeneous_X K i₀).C_mul _)
  rw [one_mul] at ha
  exact ha

private lemma shiftAtCoord_symm_isHomogeneous {v : Fin (n + 1) → K} {i₀ : Fin (n + 1)} {d : ℕ}
    {p : MvPolynomial (Fin (n + 1)) K} (hp : p.IsHomogeneous d) :
    ((shiftAtCoord v i₀).symm p).IsHomogeneous d := by
  have ha : (aeval (fun j ↦ if j = i₀ then (X i₀ : MvPolynomial (Fin (n + 1)) K)
      else X j - C (v j / v i₀) * X i₀) p).IsHomogeneous (1 * d) :=
    hp.aeval _ fun j ↦ by
      split_ifs
      · exact isHomogeneous_X K i₀
      · exact (isHomogeneous_X K j).sub ((isHomogeneous_X K i₀).C_mul _)
  rw [one_mul] at ha
  exact ha

private lemma orderAt_le_shiftAtCoord {v : Fin (n + 1) → K} {i₀ : Fin (n + 1)} (hv : v i₀ ≠ 0)
    (F : MvPolynomial (Fin (n + 1)) K) :
    F.orderAt v ≤ (shiftAtCoord v i₀ F).orderAt (Pi.single i₀ (v i₀)) := by
  let g : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K :=
    fun j ↦ if j = i₀ then X i₀ else X j + C (v j / v i₀) * X i₀
  have hpt : (fun j ↦ eval (Pi.single i₀ (v i₀)) (g j)) = v := by
    ext j
    by_cases hj : j = i₀
    · subst hj; simp [g]
    · simp [g, hj, div_mul_cancel₀ _ hv]
  have hle := orderAt_le_orderAt_aeval g (Pi.single i₀ (v i₀)) F
  rwa [hpt] at hle

private lemma le_orderAt_of_mem_pow_homogEvalIdeal (v : Fin (n + 1) → K) (m : ℕ)
    {F : MvPolynomial (Fin (n + 1)) K} (hF : F ∈ (homogEvalIdeal v).toIdeal ^ m) :
    (m : ℕ∞) ≤ F.orderAt v := by
  induction m generalizing F with
  | zero => simp
  | succ m ih =>
    rw [pow_succ] at hF
    refine Submodule.mul_induction_on hF (fun x hx y hy ↦ ?_) (fun x y hx hy ↦ ?_)
    · have hy0 : eval v y = 0 := by
        rw [← sum_homogeneousComponent y, map_sum]
        exact Finset.sum_eq_zero fun d _ ↦ (mem_homogEvalIdeal_iff v).mp hy d
      have hy1 : (1 : ℕ∞) ≤ y.orderAt v := Order.one_le_iff_pos.mpr (orderAt_pos_iff.mpr hy0)
      calc ((m + 1 : ℕ) : ℕ∞) = (m : ℕ∞) + 1 := by push_cast; rfl
        _ ≤ x.orderAt v + y.orderAt v := add_le_add (ih hx) hy1
        _ ≤ (x * y).orderAt v := le_orderAt_mul x y v
    · exact (le_min hx hy).trans (min_orderAt_le_orderAt_add x y v)

private lemma coeff_killCoord_eq {i₀ : Fin (n + 1)} {t : Fin (n + 1) →₀ ℕ} (ht : t i₀ = 0)
    (q : MvPolynomial (Fin (n + 1)) K) :
    (aeval (fun j ↦ if j = i₀ then (0 : MvPolynomial (Fin (n + 1)) K) else X j) q).coeff t =
      q.coeff t := by
  classical
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply, hp, hq]
  | monomial u r =>
    by_cases hu : u i₀ = 0
    · have heq : aeval (fun j ↦ if j = i₀ then (0 : MvPolynomial (Fin (n + 1)) K) else X j)
          (monomial u r) = monomial u r := by
        rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
        have hprod : ∏ j : Fin (n + 1), (if j = i₀ then (0 : MvPolynomial (Fin (n + 1)) K)
            else X j) ^ u j = ∏ j : Fin (n + 1), X j ^ u j := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          by_cases hj : j = i₀
          · subst hj; simp [hu]
          · simp [hj]
        rw [hprod, ← Finsupp.prod_fintype u (fun j e ↦ X j ^ e) (fun _ ↦ by simp),
          ← algebraMap_eq, ← aeval_monomial, aeval_X_left_apply]
      rw [heq]
    · have h0 : aeval (fun j ↦ if j = i₀ then (0 : MvPolynomial (Fin (n + 1)) K) else X j)
          (monomial u r) = 0 := by
        rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [zero_pow hu]), mul_zero]
      have hne : t ≠ u := fun heq ↦ hu (heq ▸ ht)
      rw [h0]
      simp [hne]

private lemma prod_erase_X_pow (i₀ : Fin (n + 1)) (s : Fin (n + 1) →₀ ℕ) :
    ∏ j ∈ Finset.univ.erase i₀, (X j : MvPolynomial (Fin (n + 1)) K) ^ s j =
      monomial (s - Finsupp.single i₀ (s i₀)) 1 := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hi₀ : (s - Finsupp.single i₀ (s i₀)) i₀ = 0 := by simp
  rw [hi₀, pow_zero, one_mul]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjne : j ≠ i₀ := Finset.ne_of_mem_erase hj
  simp [hjne]

private lemma coeff_taylor_single_homog {i₀ : Fin (n + 1)} (c : K) {d : ℕ}
    {G : MvPolynomial (Fin (n + 1)) K} (hG : G.IsHomogeneous d) {s : Fin (n + 1) →₀ ℕ}
    (hs : s ∈ G.support) :
    (taylor (Pi.single i₀ c) G).coeff (s - Finsupp.single i₀ (s i₀)) = G.coeff s * c ^ s i₀ := by
  classical
  let t : Fin (n + 1) →₀ ℕ := s - Finsupp.single i₀ (s i₀)
  have ht : t i₀ = 0 := by simp [t]
  let ψ : MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin (n + 1)) K :=
    aeval fun j ↦ if j = i₀ then 0 else X j
  have hcomp : ψ.comp (taylor (Pi.single i₀ c)) =
      aeval fun j ↦ if j = i₀ then C c else X j := by
    apply algHom_ext; intro j
    by_cases hj : j = i₀
    · subst hj; simp [ψ]
    · simp [ψ, hj]
  have hmon (u : Fin (n + 1) →₀ ℕ) (r : K) :
      aeval (fun j ↦ if j = i₀ then C c else X j) (monomial u r) =
        monomial (u - Finsupp.single i₀ (u i₀)) (r * c ^ u i₀) := by
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have h0 : (if i₀ = i₀ then C c else X i₀) = C c := by simp
    have hprod : ∏ j ∈ Finset.univ.erase i₀, (if j = i₀ then C c else X j) ^ u j =
        ∏ j ∈ Finset.univ.erase i₀, X j ^ u j :=
      Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    rw [h0, hprod, prod_erase_X_pow i₀ u, ← C_pow, ← mul_assoc, ← C_mul,
      C_mul_monomial, mul_one]
  rw [← coeff_killCoord_eq ht (taylor (Pi.single i₀ c) G)]
  change (ψ (taylor (Pi.single i₀ c) G)).coeff t = _
  rw [← AlgHom.comp_apply, hcomp]
  conv_lhs => rw [G.as_sum, map_sum]
  simp_rw [hmon, coeff_sum]
  rw [Finset.sum_eq_single s]
  · simp [t]
  · intro u hu hne
    rw [coeff_monomial]
    split_ifs with heq
    · exfalso; apply hne
      have hdeg_u : ∑ j : Fin (n + 1), u j = d := by
        rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
        exact hG (mem_support_iff.mp hu)
      have hdeg_s : ∑ j : Fin (n + 1), s j = d := by
        rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
        exact hG (mem_support_iff.mp hs)
      have hj_eq : ∀ j ≠ i₀, u j = s j := fun j hj ↦ by
        have h := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f j) heq
        simpa [t, hj] using h.symm
      have hsum_u : u i₀ + ∑ j ∈ Finset.univ.erase i₀, u j = d := by
        rw [Finset.add_sum_erase Finset.univ u (Finset.mem_univ i₀)]; exact hdeg_u
      have hsum_s : s i₀ + ∑ j ∈ Finset.univ.erase i₀, s j = d := by
        rw [Finset.add_sum_erase Finset.univ s (Finset.mem_univ i₀)]; exact hdeg_s
      have hsum_erase : ∑ j ∈ Finset.univ.erase i₀, u j = ∑ j ∈ Finset.univ.erase i₀, s j :=
        Finset.sum_congr rfl fun j hj ↦ hj_eq j (Finset.ne_of_mem_erase hj)
      ext j
      by_cases hj : j = i₀
      · subst hj; omega
      · exact hj_eq j hj
    · rfl
  · intro hs'; exact (hs' hs).elim

private lemma monomial_mem_pow_span_erase {i₀ : Fin (n + 1)} {m : ℕ}
    {s : Fin (n + 1) →₀ ℕ} (hs : m ≤ ∑ j ∈ Finset.univ.erase i₀, s j) (r : K) :
    monomial s r ∈ (Ideal.span {p : MvPolynomial (Fin (n + 1)) K | ∃ j ≠ i₀, p = X j}) ^ m := by
  let J₀ : Ideal (MvPolynomial (Fin (n + 1)) K) :=
    Ideal.span {p : MvPolynomial (Fin (n + 1)) K | ∃ j ≠ i₀, p = X j}
  have hprod_sub : ∀ S : Finset (Fin (n + 1)), S ⊆ Finset.univ.erase i₀ →
      ∏ j ∈ S, X j ^ s j ∈ J₀ ^ (∑ j ∈ S, s j) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
      have ha_ne : a ≠ i₀ := Finset.ne_of_mem_erase (hS (Finset.mem_insert_self a S))
      have ha_base : (X a : MvPolynomial (Fin (n + 1)) K) ∈ J₀ :=
        Ideal.subset_span (show (X a : MvPolynomial (Fin (n + 1)) K) ∈
          {p : MvPolynomial (Fin (n + 1)) K | ∃ j ≠ i₀, p = X j} from ⟨a, ha_ne, rfl⟩)
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ha_base (s a))
        (ih (Finset.Subset.trans (Finset.subset_insert a S) hS))
  have hprod := hprod_sub (Finset.univ.erase i₀) Finset.Subset.rfl
  have hsplit : monomial s r =
      monomial (Finsupp.single i₀ (s i₀)) r * ∏ j ∈ Finset.univ.erase i₀, X j ^ s j := by
    have hadd : Finsupp.single i₀ (s i₀) + (s - Finsupp.single i₀ (s i₀)) = s := by
      ext j; by_cases hj : j = i₀ <;> simp [hj]
    rw [prod_erase_X_pow i₀ s, monomial_mul_monomial, mul_one, hadd]
  rw [hsplit]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hs hprod)

private lemma map_shiftAtCoord_homogEvalIdeal {v : Fin (n + 1) → K} {i₀ : Fin (n + 1)}
    (hv : v i₀ ≠ 0) :
    ((homogEvalIdeal v).toIdeal).map (shiftAtCoord v i₀).toRingHom =
      Ideal.span {p : MvPolynomial (Fin (n + 1)) K | ∃ j ≠ i₀, p = X j} := by
  rw [homogEvalIdeal_eq_span_sub hv, Ideal.map_span]
  congr 1; ext p; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨j, hj, ?_⟩
    have heq : (shiftAtCoord v i₀) (X j - C (v j / v i₀) * X i₀) = X j := by
      simp [shiftAtCoord, hj]
    exact heq
  · rintro ⟨j, hj, rfl⟩
    refine ⟨X j - C (v j / v i₀) * X i₀, ⟨j, hj, rfl⟩, ?_⟩
    change (shiftAtCoord v i₀) (X j - C (v j / v i₀) * X i₀) = X j
    simp [shiftAtCoord, hj]

private lemma map_symm_shiftAtCoord_span_erase {v : Fin (n + 1) → K} {i₀ : Fin (n + 1)}
    (hv : v i₀ ≠ 0) :
    (Ideal.span {p : MvPolynomial (Fin (n + 1)) K | ∃ j ≠ i₀, p = X j}).map
        (shiftAtCoord v i₀).symm.toRingHom =
      (homogEvalIdeal v).toIdeal := by
  rw [← map_shiftAtCoord_homogEvalIdeal hv, Ideal.map_map]
  have hcomp : (shiftAtCoord v i₀).symm.toRingHom.comp (shiftAtCoord v i₀).toRingHom =
      RingHom.id _ := RingHom.ext fun p ↦ by simp
  rw [hcomp, Ideal.map_id]

/-- **Order-of-vanishing characterization of powers of homogeneous point-evaluation ideals**:
for a nonzero vector `v : Fin (n + 1) → K` and a degree-`d` homogeneous polynomial `F`,
`F ∈ (homogEvalIdeal v).toIdeal ^ m` if and only if `(m : ℕ∞) ≤ F.orderAt v`. -/
theorem mem_pow_homogEvalIdeal_iff_le_orderAt {n d m : ℕ} {v : Fin (n + 1) → K} (hv : v ≠ 0)
    {F : MvPolynomial (Fin (n + 1)) K} (hF : F.IsHomogeneous d) :
    F ∈ (homogEvalIdeal v).toIdeal ^ m ↔ (m : ℕ∞) ≤ F.orderAt v := by
  refine ⟨le_orderAt_of_mem_pow_homogEvalIdeal v m, fun hm ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  let G := shiftAtCoord v i₀ F
  have hG : G.IsHomogeneous d := shiftAtCoord_isHomogeneous hF
  have hmG : (m : ℕ∞) ≤ G.orderAt (Pi.single i₀ (v i₀)) :=
    hm.trans (orderAt_le_shiftAtCoord hi₀ F)
  let J₀ : Ideal (MvPolynomial (Fin (n + 1)) K) :=
    Ideal.span {p : MvPolynomial (Fin (n + 1)) K | ∃ j ≠ i₀, p = X j}
  have hG_mem : G ∈ J₀ ^ m := by
    rw [G.as_sum]
    refine Ideal.sum_mem _ fun s hs ↦ ?_
    let t := s - Finsupp.single i₀ (s i₀)
    have hcoeff : (taylor (Pi.single i₀ (v i₀)) G).coeff t ≠ 0 := by
      rw [coeff_taylor_single_homog (v i₀) hG hs]
      exact mul_ne_zero (mem_support_iff.mp hs) (pow_ne_zero _ hi₀)
    have hdeg_ge : m ≤ t.degree := by
      by_contra hlt; push Not at hlt
      exact hcoeff (le_orderAt_iff.mp hmG t (Nat.cast_lt.mpr hlt))
    have ht_deg : t.degree = ∑ j ∈ Finset.univ.erase i₀, s j := by
      rw [Finsupp.degree_eq_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have h0 : t i₀ = 0 := by simp [t]
      rw [h0, zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [t, Finset.ne_of_mem_erase hj]
    exact monomial_mem_pow_span_erase (ht_deg ▸ hdeg_ge) (G.coeff s)
  have hF_map : F ∈ (J₀ ^ m).map (shiftAtCoord v i₀).symm.toRingHom := by
    have heq : F = (shiftAtCoord v i₀).symm G := ((shiftAtCoord v i₀).symm_apply_apply F).symm
    rw [heq]
    exact Ideal.mem_map_of_mem _ hG_mem
  rwa [Ideal.map_pow, map_symm_shiftAtCoord_span_erase hi₀] at hF_map

/-- **Hessian criterion for membership in `I_v ^ 3`**: over a field of characteristic zero, a
homogeneous polynomial `F` of degree `d ≥ 2` lies in `(homogEvalIdeal v).toIdeal ^ 3` (`v ≠ 0`) if
and only if all second-order partial derivatives `pderiv i (pderiv j F)` vanish at `v`. -/
theorem mem_pow_three_homogEvalIdeal_iff_pderiv_pderiv_eval_eq_zero [CharZero K] {d : ℕ}
    (hd : 2 ≤ d) {v : Fin (n + 1) → K} (hv : v ≠ 0) {F : MvPolynomial (Fin (n + 1)) K}
    (hF : F.IsHomogeneous d) :
    F ∈ (homogEvalIdeal v).toIdeal ^ 3 ↔
      ∀ i j : Fin (n + 1), eval v (pderiv i (pderiv j F)) = 0 := by
  rw [mem_pow_homogEvalIdeal_iff_le_orderAt hv hF, le_orderAt_iff_eval_foldl_pderiv]
  refine ⟨fun h i j ↦ ?_, fun h l hl ↦ ?_⟩
  · simpa using h [j, i] (by simp)
  · have h1 : ∀ j : Fin (n + 1), eval v (pderiv j F) = 0 := fun j ↦ by
      have hpj : (pderiv j F).IsHomogeneous (d - 1) := hF.pderiv
      have heul := congrArg (eval v) hpj.sum_X_mul_pderiv
      simp only [map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast] at heul
      have hsum : ∑ i : Fin (n + 1), v i * eval v (pderiv i (pderiv j F)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [h i j, mul_zero]
      rw [hsum] at heul
      have hd1 : ((d - 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (mul_eq_zero.mp heul.symm).resolve_left hd1
    have h0 : eval v F = 0 := by
      have heul := congrArg (eval v) hF.sum_X_mul_pderiv
      simp only [map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast] at heul
      have hsum : ∑ j : Fin (n + 1), v j * eval v (pderiv j F) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [h1 j, mul_zero]
      rw [hsum] at heul
      have hd0 : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (mul_eq_zero.mp heul.symm).resolve_left hd0
    rcases l with _ | ⟨j, _ | ⟨i, _ | ⟨k, l'⟩⟩⟩
    · exact h0
    · simpa using h1 j
    · simpa using h i j
    · simp only [List.length_cons] at hl; omega

private lemma mem_pow_span_erase_iff {i₀ : Fin (n + 1)} {m : ℕ}
    {F : MvPolynomial (Fin (n + 1)) K} :
    F ∈ (Ideal.span {p : MvPolynomial (Fin (n + 1)) K | ∃ j ≠ i₀, p = X j}) ^ m ↔
      ∀ s ∈ F.support, m ≤ ∑ j ∈ Finset.univ.erase i₀, s j := by
  classical
  let J₀ : Ideal (MvPolynomial (Fin (n + 1)) K) :=
    Ideal.span {p : MvPolynomial (Fin (n + 1)) K | ∃ j ≠ i₀, p = X j}
  refine ⟨fun hF ↦ ?_, fun hF ↦ ?_⟩
  · induction m generalizing F with
    | zero => intro _ _; simp
    | succ m ih =>
      rw [pow_succ] at hF
      refine Submodule.mul_induction_on hF (fun x hx y hy s hs ↦ ?_)
        (fun x y hx hy s hs ↦ ?_)
      · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul x y hs)
        have hxa := ih hx a ha
        have hyb : 1 ≤ ∑ j ∈ Finset.univ.erase i₀, b j := by
          have hy1 : ∀ q ∈ J₀, ∀ u ∈ q.support, 1 ≤ ∑ j ∈ Finset.univ.erase i₀, u j := by
            intro q hq
            induction hq using Submodule.span_induction with
            | mem p hp =>
              rcases hp with ⟨j, hj, rfl⟩
              intro u hu
              rw [support_X, Finset.mem_singleton] at hu
              subst hu
              rw [Finset.sum_eq_single j]
              · simp
              · intro k _ hkj; simp [hkj]
              · intro hk; exact (hk (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).elim
            | zero => simp
            | add p₁ p₂ _ _ hp₁ hp₂ =>
              intro u hu
              rcases Finset.mem_union.mp (support_add hu) with hu₁ | hu₂
              · exact hp₁ u hu₁
              · exact hp₂ u hu₂
            | smul r q _ hq =>
              intro u hu
              rw [smul_eq_mul] at hu
              obtain ⟨c, _, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul r q hu)
              exact (hq d hd).trans (Finset.sum_le_sum fun j _ ↦ by simp)
          exact hy1 y hy b hb
        simp only [add_apply, Finset.sum_add_distrib]
        omega
      · rcases Finset.mem_union.mp (support_add hs) with hx' | hy'
        · exact hx s hx'
        · exact hy s hy'
  · rw [F.as_sum]
    exact Ideal.sum_mem _ fun s hs ↦ monomial_mem_pow_span_erase (hF s hs) (F.coeff s)

private lemma hilbertFun_pow_homogEvalIdeal_eq_span_erase {v : Fin (n + 1) → K}
    {i₀ : Fin (n + 1)} (hv : v i₀ ≠ 0) (m d : ℕ) :
    hilbertFun K n ((homogEvalIdeal v).toIdeal ^ m) d =
      hilbertFun K n
        ((Ideal.span {p : MvPolynomial (Fin (n + 1)) K | ∃ j ≠ i₀, p = X j}) ^ m) d := by
  let Φ := shiftAtCoord v i₀
  let J₀ : Ideal (MvPolynomial (Fin (n + 1)) K) :=
    Ideal.span {p : MvPolynomial (Fin (n + 1)) K | ∃ j ≠ i₀, p = X j}
  let e : homogeneousSubmodule (Fin (n + 1)) K d ≃ₗ[K]
      homogeneousSubmodule (Fin (n + 1)) K d :=
    { toFun := fun x ↦ ⟨Φ x.val, shiftAtCoord_isHomogeneous x.property⟩
      invFun := fun y ↦ ⟨Φ.symm y.val, shiftAtCoord_symm_isHomogeneous y.property⟩
      left_inv := fun x ↦ Subtype.ext (Φ.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (Φ.apply_symm_apply y.val)
      map_add' := fun x y ↦ Subtype.ext (map_add Φ x.val y.val)
      map_smul' := fun c x ↦ Subtype.ext (map_smul Φ c x.val) }
  have hmap_ideal : ((homogEvalIdeal v).toIdeal ^ m).map Φ.toRingHom = J₀ ^ m := by
    rw [Ideal.map_pow, map_shiftAtCoord_homogEvalIdeal hv]
  have hmap_sub :
      (idealHomogPiece ((homogEvalIdeal v).toIdeal ^ m) d).map e.toLinearMap =
        idealHomogPiece (J₀ ^ m) d := by
    ext y
    simp only [Submodule.mem_map, mem_idealHomogPiece_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← hmap_ideal]
      exact Ideal.mem_map_of_mem _ hx
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      have hy' : y.val ∈ ((homogEvalIdeal v).toIdeal ^ m).map Φ.toRingHom := hmap_ideal.symm ▸ hy
      obtain ⟨p, hp, hpeq⟩ := (Ideal.mem_map_iff_of_surjective _ Φ.surjective).mp hy'
      have hsymm : Φ.symm y.val = p := by
        calc Φ.symm y.val = Φ.symm (Φ p) := congrArg Φ.symm hpeq.symm
          _ = p := Φ.symm_apply_apply p
      change Φ.symm y.val ∈ (homogEvalIdeal v).toIdeal ^ m
      rwa [hsymm]
  rw [hilbertFun_eq_finrank_quotient_idealHomogPiece,
    hilbertFun_eq_finrank_quotient_idealHomogPiece]
  exact (Submodule.Quotient.equiv _ _ e hmap_sub).finrank_eq

end OrderAtPow

end PaperLib.MvPolynomial

namespace PaperLib.Projectivization

open _root_.Projectivization
open PaperLib

section FatPointOrderAt

variable {K : Type*} [Field K] {n : ℕ}

/-- A degree-`d` homogeneous polynomial `F` lies in `fatPointIdeal P m` if and only if
`(m : ℕ∞) ≤ F.orderAt P.rep`. -/
theorem mem_fatPointIdeal_iff_le_orderAt {d m : ℕ} {P : ℙ K (Fin (n + 1) → K)}
    {F : MvPolynomial (Fin (n + 1)) K} (hF : F.IsHomogeneous d) :
    F ∈ fatPointIdeal P m ↔ (m : ℕ∞) ≤ F.orderAt P.rep := by
  rw [fatPointIdeal_def]
  exact MvPolynomial.mem_pow_homogEvalIdeal_iff_le_orderAt P.rep_ne_zero hF

/-- Over a field of characteristic zero, a degree-`d` homogeneous polynomial (`d ≥ 2`) lies in
`fatPointIdeal P 3` if and only if all second-order partial derivatives vanish at `P.rep`. -/
theorem mem_fatPointIdeal_three_iff_pderiv_pderiv_eval_eq_zero [CharZero K] {d : ℕ}
    (hd : 2 ≤ d) (P : ℙ K (Fin (n + 1) → K)) {F : MvPolynomial (Fin (n + 1)) K}
    (hF : F.IsHomogeneous d) :
    F ∈ fatPointIdeal P 3 ↔
      ∀ i j : Fin (n + 1),
        MvPolynomial.eval P.rep (MvPolynomial.pderiv i (MvPolynomial.pderiv j F)) = 0 := by
  rw [fatPointIdeal_def]
  exact MvPolynomial.mem_pow_three_homogEvalIdeal_iff_pderiv_pderiv_eval_eq_zero
    hd P.rep_ne_zero hF

end FatPointOrderAt

/-! ### 3. Hilbert function of a single fat point -/

section FatPointHilbert

variable {K : Type*} [Field K] {n : ℕ}

/-- Below the multiplicity `m`, the homogeneous degree-`d` piece of `fatPointIdeal P m`
vanishes. -/
theorem idealHomogPiece_fatPointIdeal_eq_bot_of_lt {d m : ℕ} (hd : d < m)
    (P : ℙ K (Fin (n + 1) → K)) :
    MvPolynomial.idealHomogPiece (fatPointIdeal P m) d = ⊥ := by
  rw [MvPolynomial.idealHomogPiece_eq_bot_iff]
  intro F hFm hFd
  by_contra hF0
  have hle1 : (m : ℕ∞) ≤ F.orderAt P.rep := (mem_fatPointIdeal_iff_le_orderAt hFd).mp hFm
  have hle2 : F.orderAt P.rep ≤ F.totalDegree := MvPolynomial.orderAt_le_totalDegree hF0 P.rep
  rw [hFd.totalDegree hF0] at hle2
  have hmd : m ≤ d := by exact_mod_cast hle1.trans hle2
  omega

/-- For `m ≤ d + 1`, the degree-`d` Hilbert function value of `fatPointIdeal P m` equals
`fatPointConditions n m` (`0` for `m = 0`, and `(n + m - 1).choose n` for `1 ≤ m ≤ d + 1`). -/
theorem hilbertFun_fatPointIdeal_of_le {d m : ℕ} (hm : m ≤ d + 1) (P : ℙ K (Fin (n + 1) → K)) :
    MvPolynomial.hilbertFun K n (fatPointIdeal P m) d = fatPointConditions n m := by
  classical
  cases m with
  | zero =>
    rw [fatPointIdeal_zero, MvPolynomial.hilbertFun_top, fatPointConditions_zero]
  | succ k =>
    have hkd : k ≤ d := Nat.le_of_succ_le_succ hm
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp P.rep_ne_zero
    rw [fatPointIdeal_def, MvPolynomial.hilbertFun_pow_homogEvalIdeal_eq_span_erase hi₀,
      fatPointConditions_succ, MvPolynomial.hilbertFun_eq_finrank_quotient_idealHomogPiece]
    let J₀ : Ideal (MvPolynomial (Fin (n + 1)) K) :=
      Ideal.span {p : MvPolynomial (Fin (n + 1)) K | ∃ j ≠ i₀, p = MvPolynomial.X j}
    let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d
    let Q := MvPolynomial.idealHomogPiece (J₀ ^ (k + 1)) d
    let E := {s : Fin (n + 1) →₀ ℕ //
      s.degree = d ∧ ∑ j ∈ Finset.univ.erase i₀, s j ≤ k}
    let v : E → A ⧸ Q := fun s ↦
      Q.mkQ ⟨MvPolynomial.monomial s.val 1, MvPolynomial.isHomogeneous_monomial 1 s.property.1⟩
    have hli : LinearIndependent K v := by
      rw [linearIndependent_iff']
      intro t g hc s hs
      by_contra hgs
      let G : MvPolynomial (Fin (n + 1)) K := ∑ u ∈ t, MvPolynomial.monomial u.val (g u)
      have hG_hom : G.IsHomogeneous d :=
        MvPolynomial.IsHomogeneous.sum _ _ _ fun u _ ↦
          MvPolynomial.isHomogeneous_monomial _ u.property.1
      have hG_mem : G ∈ J₀ ^ (k + 1) := by
        have hmk : Q.mkQ ⟨G, hG_hom⟩ = 0 := by
          rw [← hc]
          have hsum_eq : (⟨G, hG_hom⟩ : A) =
              ∑ u ∈ t, g u • ⟨MvPolynomial.monomial u.val 1,
                MvPolynomial.isHomogeneous_monomial 1 u.property.1⟩ := by
            ext1; simp [G, MvPolynomial.smul_monomial]
          rw [hsum_eq, map_sum]
          rfl
        exact (MvPolynomial.mem_idealHomogPiece_iff).mp ((Submodule.Quotient.mk_eq_zero Q).mp hmk)
      have hGs : G.coeff s.val = g s := by
        simp only [G, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        rw [Finset.sum_eq_single s]
        · simp
        · intro u _ hus
          rw [ite_eq_right_iff]
          exact fun heq ↦ False.elim (hus (Subtype.ext heq.symm))
        · intro hs'; exact (hs' hs).elim
      have hs_supp : s.val ∈ G.support := MvPolynomial.mem_support_iff.mpr (hGs ▸ hgs)
      have hge := (MvPolynomial.mem_pow_span_erase_iff.mp hG_mem) s.val hs_supp
      exact absurd hge (not_le_of_gt (Nat.lt_succ_of_le s.property.2))
    have hspan : ⊤ ≤ Submodule.span K (Set.range v) := by
      rintro z -
      obtain ⟨⟨F, hF⟩, rfl⟩ := Submodule.Quotient.mk_surjective Q z
      have hFd : F.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d F).mp hF
      let S₁ := F.support.filter (fun s ↦ ∑ j ∈ Finset.univ.erase i₀, s j ≤ k)
      let S₂ := F.support.filter (fun s ↦ ¬ (∑ j ∈ Finset.univ.erase i₀, s j ≤ k))
      let F₁ : MvPolynomial (Fin (n + 1)) K := ∑ s ∈ S₁, MvPolynomial.monomial s (F.coeff s)
      let F₂ : MvPolynomial (Fin (n + 1)) K := ∑ s ∈ S₂, MvPolynomial.monomial s (F.coeff s)
      have hF_split : F₁ + F₂ = F := by
        simpa [F₁, F₂, S₁, S₂, ← F.as_sum] using
          Finset.sum_filter_add_sum_filter_not F.support
            (fun s ↦ ∑ j ∈ Finset.univ.erase i₀, s j ≤ k)
            (fun s ↦ MvPolynomial.monomial s (F.coeff s))
      have hF₁_hom : F₁.IsHomogeneous d :=
        MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦
          MvPolynomial.isHomogeneous_monomial _
            (by
              rw [Finsupp.degree_eq_weight_one]
              exact hFd (MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hs).1))
      have hF₂_hom : F₂.IsHomogeneous d := by
        have hsub : F₂ = F - F₁ := eq_sub_of_add_eq' hF_split
        rw [hsub]; exact hFd.sub hF₁_hom
      have hF₂_mem : F₂ ∈ J₀ ^ (k + 1) := by
        refine MvPolynomial.mem_pow_span_erase_iff.mpr fun s hs ↦ ?_
        have hs₂ : s ∈ S₂ := by
          by_contra hs_not
          have hcoeff0 : F₂.coeff s = 0 := by
            simp only [F₂, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
            exact Finset.sum_eq_zero fun u hu ↦ by
              rw [ite_eq_right_iff]
              exact fun heq ↦ False.elim (hs_not (heq ▸ hu))
          exact (MvPolynomial.mem_support_iff.mp hs) hcoeff0
        have hnot := (Finset.mem_filter.mp hs₂).2
        omega
      have hmk_eq : (Submodule.Quotient.mk ⟨F, hF⟩ : A ⧸ Q) =
          Q.mkQ ⟨F₁, hF₁_hom⟩ := by
        have hadd : (⟨F, hF⟩ : A) = ⟨F₁, hF₁_hom⟩ + ⟨F₂, hF₂_hom⟩ := Subtype.ext hF_split.symm
        have hzero : Q.mkQ ⟨F₂, hF₂_hom⟩ = 0 :=
          (Submodule.Quotient.mk_eq_zero Q).mpr
            ((MvPolynomial.mem_idealHomogPiece_iff).mpr hF₂_mem)
        change Q.mkQ ⟨F, hF⟩ = Q.mkQ ⟨F₁, hF₁_hom⟩
        rw [hadd, map_add, hzero, add_zero]
      rw [hmk_eq]
      have hF₁_eq : (⟨F₁, hF₁_hom⟩ : A) =
          ∑ s ∈ S₁.attach, F.coeff s.val •
            ⟨MvPolynomial.monomial s.val 1, MvPolynomial.isHomogeneous_monomial 1
              (by
                rw [Finsupp.degree_eq_weight_one]
                exact hFd (MvPolynomial.mem_support_iff.mp
                    (Finset.mem_filter.mp s.property).1))⟩ := by
        ext1
        simp only [F₁]
        rw [Submodule.coe_sum]
        simp only [SetLike.val_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        exact (S₁.sum_attach (fun s ↦ MvPolynomial.monomial s (F.coeff s))).symm
      rw [hF₁_eq, map_sum]
      refine Submodule.sum_mem _ fun s _ ↦ ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      have hs₁ := Finset.mem_filter.mp s.property
      exact ⟨⟨s.val, by
        rw [Finsupp.degree_eq_weight_one]
        exact hFd (MvPolynomial.mem_support_iff.mp hs₁.1), hs₁.2⟩, rfl⟩
    let b : Module.Basis E K (A ⧸ Q) := Module.Basis.mk hli hspan
    have hfin_eq : Module.finrank K
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d ⧸
          MvPolynomial.idealHomogPiece (J₀ ^ (k + 1)) d) = Nat.card E :=
      Module.finrank_eq_nat_card_basis b
    let ι' := {j : Fin (n + 1) // j ≠ i₀}
    let T := {t : ι' →₀ ℕ // (t.sum fun _ c ↦ c) ≤ k}
    have hsum_erase_eq : ∀ s : Fin (n + 1) →₀ ℕ,
        ((Finsupp.equivFunOnFinite.symm (fun j : ι' ↦ s j.val)).sum fun _ c ↦ c) =
          ∑ j ∈ Finset.univ.erase i₀, s j := fun s ↦ by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      exact (Finset.sum_subtype (Finset.univ.erase i₀)
        (fun j ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ j))) (fun j ↦ s j)).symm
    let eET : E ≃ T :=
      { toFun := fun s ↦
          ⟨Finsupp.equivFunOnFinite.symm (fun j : ι' ↦ s.val j.val),
            by rw [hsum_erase_eq]; exact s.property.2⟩
        invFun := fun t ↦
          ⟨Finsupp.equivFunOnFinite.symm
              (fun j ↦ if hj : j = i₀ then d - (t.val.sum fun _ c ↦ c) else t.val ⟨j, hj⟩), by
            have ht_le : (t.val.sum fun _ c ↦ c) ≤ d := t.property.trans hkd
            have hsum_t : (∑ j ∈ Finset.univ.erase i₀,
                if hj : j = i₀ then d - (t.val.sum fun _ c ↦ c) else t.val ⟨j, hj⟩) =
                t.val.sum fun _ c ↦ c := by
              have h1 : (∑ j ∈ Finset.univ.erase i₀,
                  if hj : j = i₀ then d - (t.val.sum fun _ c ↦ c) else t.val ⟨j, hj⟩) =
                  ∑ j : ι', t.val j := by
                rw [Finset.sum_subtype (Finset.univ.erase i₀)
                  (fun j ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ j)))
                  (fun j ↦ if hj : j = i₀ then d - (t.val.sum fun _ c ↦ c) else t.val ⟨j, hj⟩)]
                exact Finset.sum_congr rfl fun j _ ↦ by simp [j.property]
              rw [h1, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
            refine ⟨?_, ?_⟩
            · rw [Finsupp.degree_eq_sum]
              simp only [Finsupp.coe_equivFunOnFinite_symm]
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hsum_t]
              simp [ht_le]
            · simp only [Finsupp.coe_equivFunOnFinite_symm]
              rw [hsum_t]
              exact t.property⟩
        left_inv := fun s ↦ by
          ext j
          simp only [Finsupp.coe_equivFunOnFinite_symm]
          by_cases hj : j = i₀
          · subst hj
            simp only [↓reduceDIte, hsum_erase_eq]
            have hdeg := s.property.1
            rw [Finsupp.degree_eq_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
              at hdeg
            omega
          · simp [hj]
        right_inv := fun t ↦ by
          ext j
          simp [j.property] }
    have hcard_T : Nat.card T =
        Module.finrank K (MvPolynomial.restrictTotalDegree ι' K k) :=
      (Module.finrank_eq_nat_card_basis
        (MvPolynomial.basisRestrictSupport K {t : ι' →₀ ℕ | (t.sum fun _ c ↦ c) ≤ k})).symm
    have hcard_ι' : Fintype.card ι' = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
    rw [hfin_eq, Nat.card_congr eET, hcard_T, TauCeti.finrank_restrictTotalDegree, hcard_ι',
      add_comm k n]

end FatPointHilbert

/-! ### 4. Unexpected hypersurfaces, sharpness, and parameterized criteria -/

section UnexpectedHypersurfaces

/-- A linear system `V ≤ K[X_0, ..., X_n]_d` **admits an unexpected member** with respect to a
fat point of multiplicity `m` if there exists a nonempty Zariski-open subset
`U ⊆ ℙ K (Fin (n + 1) → K)` on which the actual dimension of `V ⊓ [I_P ^ m]_d` strictly exceeds
the expected dimension `max 0 (dim_K V - fatPointConditions n m)`. -/
def AdmitsUnexpectedMember {K : Type*} [Field K] {n d : ℕ}
    (V : Submodule K (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d)) (m : ℕ) : Prop :=
  ∃ U : Set (ℙ K (Fin (n + 1) → K)), IsZariskiOpen U ∧ U.Nonempty ∧
    ∀ P ∈ U,
      max 0 ((Module.finrank K V : ℤ) - (fatPointConditions n m : ℤ)) <
        (Module.finrank K (↥(V ⊓ MvPolynomial.idealHomogPiece (fatPointIdeal P m) d)) : ℤ)

/-- Definitional equation for `PaperLib.Projectivization.AdmitsUnexpectedMember`. -/
theorem admitsUnexpectedMember_def {K : Type*} [Field K] {n d : ℕ}
    (V : Submodule K (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d)) (m : ℕ) :
    AdmitsUnexpectedMember V m =
      (∃ U : Set (ℙ K (Fin (n + 1) → K)), IsZariskiOpen U ∧ U.Nonempty ∧
        ∀ P ∈ U,
          max 0 ((Module.finrank K V : ℤ) - (fatPointConditions n m : ℤ)) <
            (Module.finrank K
              (↥(V ⊓ MvPolynomial.idealHomogPiece (fatPointIdeal P m) d)) : ℤ)) := by rfl

/-- Characterization of `PaperLib.Projectivization.AdmitsUnexpectedMember`. -/
@[grind =]
theorem admitsUnexpectedMember_iff {K : Type*} [Field K] {n d : ℕ}
    {V : Submodule K (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d)} {m : ℕ} :
    AdmitsUnexpectedMember V m ↔
      ∃ U : Set (ℙ K (Fin (n + 1) → K)), IsZariskiOpen U ∧ U.Nonempty ∧
        ∀ P ∈ U,
          max 0 ((Module.finrank K V : ℤ) - (fatPointConditions n m : ℤ)) <
            (Module.finrank K
              (↥(V ⊓ MvPolynomial.idealHomogPiece (fatPointIdeal P m) d)) : ℤ) := by rfl

/-- A subset `Z ⊆ ℙ K (Fin (n + 1) → K)` **has an unexpected hypersurface** of degree `d` and
multiplicity `m` if the degree-`d` homogeneous piece `[I(Z)]_d` admits an unexpected member at a
fat point of multiplicity `m`. -/
def HasUnexpectedHypersurface {K : Type*} [Field K] {n : ℕ}
    (Z : Set (ℙ K (Fin (n + 1) → K))) (d m : ℕ) : Prop :=
  AdmitsUnexpectedMember (MvPolynomial.idealHomogPiece (vanishingIdeal Z) d) m

/-- Definitional equation for `PaperLib.Projectivization.HasUnexpectedHypersurface`. -/
theorem hasUnexpectedHypersurface_def {K : Type*} [Field K] {n : ℕ}
    (Z : Set (ℙ K (Fin (n + 1) → K))) (d m : ℕ) :
    HasUnexpectedHypersurface Z d m =
      AdmitsUnexpectedMember (MvPolynomial.idealHomogPiece (vanishingIdeal Z) d) m := by rfl

/-- Characterization of `PaperLib.Projectivization.HasUnexpectedHypersurface`. -/
theorem hasUnexpectedHypersurface_iff {K : Type*} [Field K] {n : ℕ}
    {Z : Set (ℙ K (Fin (n + 1) → K))} {d m : ℕ} :
    HasUnexpectedHypersurface Z d m ↔
      AdmitsUnexpectedMember (MvPolynomial.idealHomogPiece (vanishingIdeal Z) d) m := by rfl

/-- A subset `Z ⊆ ℙ²(K)` **has an unexpected curve** of degree `d` and multiplicity `m` if `Z` has
an unexpected hypersurface in `ℙ²(K)` of degree `d` and multiplicity `m`. -/
abbrev HasUnexpectedCurve {K : Type*} [Field K]
    (Z : Set (ℙ K (Fin 3 → K))) (d m : ℕ) : Prop :=
  HasUnexpectedHypersurface Z d m

/-- Characterization of `PaperLib.Projectivization.HasUnexpectedCurve`. -/
theorem hasUnexpectedCurve_iff {K : Type*} [Field K]
    (Z : Set (ℙ K (Fin 3 → K))) (d m : ℕ) :
    HasUnexpectedCurve Z d m ↔ HasUnexpectedHypersurface Z d m := by rfl

/-- No linear system admits an unexpected member at multiplicity `m = 0`. -/
theorem not_admitsUnexpectedMember_zero {K : Type*} [Field K] {n d : ℕ}
    (V : Submodule K (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d)) :
    ¬ AdmitsUnexpectedMember V 0 := by
  rintro ⟨U, _, ⟨P, hP⟩, hlt⟩
  have hP' := hlt P hP
  rw [fatPointConditions_zero, fatPointIdeal_zero, MvPolynomial.idealHomogPiece_top,
    inf_top_eq] at hP'
  simp at hP'

/-- Over an infinite field `K`, no linear system admits an unexpected member at a simple point
(`m = 1`). -/
theorem not_admitsUnexpectedMember_one {K : Type*} [Field K] [Infinite K] {n d : ℕ}
    (V : Submodule K (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d)) :
    ¬ AdmitsUnexpectedMember V 1 := by
  rintro ⟨U, hU_open, hU_ne, hlt⟩
  by_cases hV : V = ⊥
  · obtain ⟨P, hP⟩ := hU_ne
    have hP' := hlt P hP
    subst hV
    rw [bot_inf_eq, finrank_bot] at hP'
    simp at hP'
  · obtain ⟨⟨F, hFd⟩, hFV, hF0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
    have hF_ne : F ≠ 0 := fun h0 ↦ hF0 (Subtype.ext h0)
    let U₁ : Set (ℙ K (Fin (n + 1) → K)) := (idealZeroLocus (Ideal.span {F}))ᶜ
    have hU₁_open : IsZariskiOpen U₁ := isZariskiOpen_compl_idealZeroLocus_span_singleton hFd
    have hU₁_ne : U₁.Nonempty := nonempty_compl_idealZeroLocus_span_singleton hFd hF_ne
    obtain ⟨P, hPU, hPU₁⟩ := hU_open.inter_nonempty hU₁_open hU_ne hU₁_ne
    have hev : MvPolynomial.eval P.rep F ≠ 0 :=
      (mem_compl_idealZeroLocus_span_singleton_iff hFd P).mp hPU₁
    have hnot_mem : (⟨F, hFd⟩ : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d) ∉
        MvPolynomial.idealHomogPiece (fatPointIdeal P 1) d := by
      rw [MvPolynomial.mem_idealHomogPiece_iff, fatPointIdeal_one]
      intro hmem
      exact hev ((MvPolynomial.mem_homogEvalIdeal_iff_of_isHomogeneous _ hFd).mp
        ((HomogeneousIdeal.mem_iff).mpr hmem))
    have hlt_sub : V ⊓ MvPolynomial.idealHomogPiece (fatPointIdeal P 1) d < V :=
      lt_of_le_of_ne inf_le_left fun heq ↦ hnot_mem ((heq ▸ hFV).2)
    have hfin_lt :
        Module.finrank K ↥(V ⊓ MvPolynomial.idealHomogPiece (fatPointIdeal P 1) d) <
          Module.finrank K V :=
      Submodule.finrank_lt_finrank_of_lt hlt_sub
    have hP' := hlt P hPU
    rw [fatPointConditions_succ] at hP'
    simp only [Nat.add_zero, Nat.choose_self] at hP'
    omega

/-- The complete linear system `⊤` of all degree-`d` forms never admits an unexpected member at
multiplicity `m ≤ d + 1`. -/
theorem not_admitsUnexpectedMember_top_of_le {K : Type*} [Field K] {n d m : ℕ} (hm : m ≤ d + 1) :
    ¬ AdmitsUnexpectedMember
      (⊤ : Submodule K (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d)) m := by
  rintro ⟨U, _, ⟨P, hP⟩, hlt⟩
  have hP' := hlt P hP
  have htop : Module.finrank K
      (⊤ : Submodule K (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d)) =
      (n + d).choose n := by
    rw [finrank_top, TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin,
      Nat.multichoose_eq, show n + 1 + d - 1 = n + d by omega, Nat.choose_symm_add]
  have hsum := MvPolynomial.hilbertFun_add_finrank_idealHomogPiece (fatPointIdeal P m) d
  rw [hilbertFun_fatPointIdeal_of_le hm P] at hsum
  have hcond_le : fatPointConditions n m ≤ (n + d).choose n := by
    cases m with
    | zero => simp
    | succ k =>
      rw [fatPointConditions_succ]
      exact Nat.choose_le_choose n (by omega)
  have hinf : (⊤ ⊓ MvPolynomial.idealHomogPiece (fatPointIdeal P m) d) =
      MvPolynomial.idealHomogPiece (fatPointIdeal P m) d := top_inf_eq _
  rw [htop, hinf] at hP'
  omega

/-- Over `ℚ`, the complete system of ternary quadrics does not admit an unexpected double
point. -/
theorem not_admitsUnexpectedMember_top_two_two_rat :
    ¬ AdmitsUnexpectedMember
      (⊤ : Submodule ℚ (MvPolynomial.homogeneousSubmodule (Fin 3) ℚ 2)) 2 :=
  not_admitsUnexpectedMember_top_of_le (by omega)

/-- **Linear-independence criterion for unexpected members**: if
`dim_K V ≤ fatPointConditions n m` and a linearly independent family `h : ι → K[X_0, ..., X_n]_d`
in `V` admits a nonvanishing coefficient tuple `P ↦ (eval P.rep (u k))` on a nonempty Zariski-open
set `U` whose linear combination `∑ k, u_k(P) h_k` lies in `fatPointIdeal P m`, then
`AdmitsUnexpectedMember V m`. -/
theorem admitsUnexpectedMember_of_linearIndependent {K : Type*} [Field K] {n d m : ℕ}
    {ι : Type*} [Fintype ι]
    (V : Submodule K (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d))
    (hdim : Module.finrank K V ≤ fatPointConditions n m)
    (h : ι → MvPolynomial (Fin (n + 1)) K)
    (hh_mem : ∀ k, ∃ hh : (h k).IsHomogeneous d, ⟨h k, hh⟩ ∈ V)
    (hh_li : LinearIndependent K h)
    (u : ι → MvPolynomial (Fin (n + 1)) K)
    (U : Set (ℙ K (Fin (n + 1) → K)))
    (hU_open : IsZariskiOpen U) (hU_ne : U.Nonempty)
    (hu_nz : ∀ P ∈ U, (fun k ↦ MvPolynomial.eval P.rep (u k)) ≠ 0)
    (hvan : ∀ P ∈ U,
      ∑ k : ι, MvPolynomial.C (MvPolynomial.eval P.rep (u k)) * h k ∈ fatPointIdeal P m) :
    AdmitsUnexpectedMember V m := by
  refine ⟨U, hU_open, hU_ne, fun P hPU ↦ ?_⟩
  choose hh_hom hhV using hh_mem
  let F : MvPolynomial (Fin (n + 1)) K :=
    ∑ k : ι, MvPolynomial.C (MvPolynomial.eval P.rep (u k)) * h k
  have hF_hom : F.IsHomogeneous d :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦ (hh_hom k).C_mul _
  have hF_mem_V : (⟨F, hF_hom⟩ : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d) ∈ V := by
    have heq : (⟨F, hF_hom⟩ : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d) =
        ∑ k : ι, MvPolynomial.eval P.rep (u k) • ⟨h k, hh_hom k⟩ := by
      ext1; simp [F, MvPolynomial.smul_eq_C_mul]
    rw [heq]
    exact V.sum_mem fun k _ ↦ V.smul_mem _ (hhV k)
  have hF_mem_int :
      (⟨F, hF_hom⟩ : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d) ∈
        V ⊓ MvPolynomial.idealHomogPiece (fatPointIdeal P m) d :=
    ⟨hF_mem_V, (MvPolynomial.mem_idealHomogPiece_iff).mpr (hvan P hPU)⟩
  have hF_ne : F ≠ 0 := fun h0 ↦ hu_nz P hPU <| funext <|
    Fintype.linearIndependent_iff.mp hh_li (fun k ↦ MvPolynomial.eval P.rep (u k)) (by
      simpa [F, MvPolynomial.smul_eq_C_mul] using h0)
  have : Module.Finite K ↥(V ⊓ MvPolynomial.idealHomogPiece (fatPointIdeal P m) d) :=
    Submodule.finiteDimensional_of_le (inf_le_left.trans (le_top : V ≤ ⊤))
  let w : ↥(V ⊓ MvPolynomial.idealHomogPiece (fatPointIdeal P m) d) :=
    ⟨⟨F, hF_hom⟩, hF_mem_int⟩
  have hw : w ≠ 0 := fun h0 ↦ hF_ne (congrArg (fun x ↦ x.val.val) h0)
  have hpos : 0 < Module.finrank K ↥(V ⊓ MvPolynomial.idealHomogPiece (fatPointIdeal P m) d) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨w, hw⟩
  omega

/-- **Base-point-free unexpected-member criterion**: if `u : ι → K[X_0, ..., X_n]_e` is
base-point-free homogeneous of degree `e`, `h : ι → V` is `K`-linearly independent with
`dim_K V ≤ fatPointConditions n m`, and `∑ k, u_k(P) h_k ∈ fatPointIdeal P m` for every
`P : ℙ K (Fin (n + 1) → K)`, then `AdmitsUnexpectedMember V m`. -/
theorem admitsUnexpectedMember_of_isBasePointFreeHomogeneous {K : Type*} [Field K] {n d m e : ℕ}
    {ι : Type*} [Fintype ι]
    (V : Submodule K (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d))
    (hdim : Module.finrank K V ≤ fatPointConditions n m)
    (h : ι → MvPolynomial (Fin (n + 1)) K)
    (hh_mem : ∀ k, ∃ hh : (h k).IsHomogeneous d, ⟨h k, hh⟩ ∈ V)
    (hh_li : LinearIndependent K h)
    (u : ι → MvPolynomial (Fin (n + 1)) K)
    (hu : MvPolynomial.IsBasePointFreeHomogeneous e u)
    (hvan : ∀ P : ℙ K (Fin (n + 1) → K),
      ∑ k : ι, MvPolynomial.C (MvPolynomial.eval P.rep (u k)) * h k ∈ fatPointIdeal P m) :
    AdmitsUnexpectedMember V m := by
  have huniv_ne : (Set.univ : Set (ℙ K (Fin (n + 1) → K))).Nonempty :=
    ⟨mk K (Pi.single 0 1) (Function.ne_iff.mpr ⟨0, by simp⟩), Set.mem_univ _⟩
  exact admitsUnexpectedMember_of_linearIndependent V hdim h hh_mem hh_li u Set.univ
    isZariskiOpen_univ huniv_ne (fun P _ ↦ hu.eval_ne_zero P.rep_ne_zero) (fun P _ ↦ hvan P)

/-- **Hessian criterion for unexpected hypersurfaces of multiplicity `3`**: over a field of
characteristic zero, if `d ≥ 2`, `dim_K [I(Z)]_d ≤ fatPointConditions n 3`, `h` is a linearly
independent family in `[I(Z)]_d`, `u` is base-point-free homogeneous of degree `e`, and all
second-order partial derivatives of `x ↦ ∑ k, u_k(v) h_k(x)` vanish at `v`, then
`HasUnexpectedHypersurface Z d 3`. -/
theorem hasUnexpectedHypersurface_of_pderiv_pderiv_eval_eq_zero {K : Type*} [Field K]
    [CharZero K] {n d e : ℕ} (hd : 2 ≤ d) {ι : Type*} [Fintype ι]
    (Z : Set (ℙ K (Fin (n + 1) → K)))
    (hdim : Module.finrank K (MvPolynomial.idealHomogPiece (vanishingIdeal Z) d) ≤
      fatPointConditions n 3)
    (h : ι → MvPolynomial (Fin (n + 1)) K)
    (hh_hom : ∀ k, (h k).IsHomogeneous d)
    (hh_van : ∀ k, h k ∈ vanishingIdeal Z)
    (hh_li : LinearIndependent K h)
    (u : ι → MvPolynomial (Fin (n + 1)) K)
    (hu : MvPolynomial.IsBasePointFreeHomogeneous e u)
    (hpderiv : ∀ (v : Fin (n + 1) → K) (i j : Fin (n + 1)),
      MvPolynomial.eval v (MvPolynomial.pderiv i (MvPolynomial.pderiv j
        (∑ k : ι, MvPolynomial.C (MvPolynomial.eval v (u k)) * h k))) = 0) :
    HasUnexpectedHypersurface Z d 3 := by
  refine admitsUnexpectedMember_of_isBasePointFreeHomogeneous
    (MvPolynomial.idealHomogPiece (vanishingIdeal Z) d) hdim h
    (fun k ↦ ⟨hh_hom k, (MvPolynomial.mem_idealHomogPiece_iff).mpr (hh_van k)⟩) hh_li u hu
    fun P ↦ ?_
  have hF_hom : (∑ k : ι, MvPolynomial.C (MvPolynomial.eval P.rep (u k)) * h k).IsHomogeneous d :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦ (hh_hom k).C_mul _
  exact (mem_fatPointIdeal_three_iff_pderiv_pderiv_eval_eq_zero hd P hF_hom).mpr
    (hpderiv P.rep)

/-- Positive non-vacuity witness for `AdmitsUnexpectedMember`: over `ℚ`, the `3`-dimensional
system `V = span_ℚ(X_0^2, X_0 X_1, X_1^2)` of ternary quadrics admits a double point at every
point of `D_+(X_0)` via `(P_1 X_0 - P_0 X_1)^2`. -/
theorem admitsUnexpectedMember_span_binary_quadrics_rat :
    AdmitsUnexpectedMember
      (Submodule.span ℚ (Set.range fun k : Fin 3 ↦
        (⟨![MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2] k,
          by
            fin_cases k
            · simpa using (MvPolynomial.isHomogeneous_X ℚ 0).pow 2
            · exact (MvPolynomial.isHomogeneous_X ℚ 0).mul (MvPolynomial.isHomogeneous_X ℚ 1)
            · simpa using (MvPolynomial.isHomogeneous_X ℚ 1).pow 2⟩ :
          MvPolynomial.homogeneousSubmodule (Fin 3) ℚ 2))) 2 := by
  let h : Fin 3 → MvPolynomial (Fin 3) ℚ :=
    ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2]
  have hh_hom : ∀ k : Fin 3, (h k).IsHomogeneous 2 := fun k ↦ by
    fin_cases k
    · simpa [h] using (MvPolynomial.isHomogeneous_X ℚ 0).pow 2
    · exact (MvPolynomial.isHomogeneous_X ℚ 0).mul (MvPolynomial.isHomogeneous_X ℚ 1)
    · simpa [h] using (MvPolynomial.isHomogeneous_X ℚ 1).pow 2
  let V := Submodule.span ℚ (Set.range fun k : Fin 3 ↦
    (⟨h k, hh_hom k⟩ : MvPolynomial.homogeneousSubmodule (Fin 3) ℚ 2))
  have hdim : Module.finrank ℚ V ≤ fatPointConditions 2 2 := by
    calc Module.finrank ℚ V
        ≤ Fintype.card (Fin 3) := finrank_range_le_card _
      _ = fatPointConditions 2 2 := by decide
  have hh_li : LinearIndependent ℚ h := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hc0 := congrArg (MvPolynomial.eval ![(1 : ℚ), 0, 0]) hc
    have hc2 := congrArg (MvPolynomial.eval ![(0 : ℚ), 1, 0]) hc
    have hc1 := congrArg (MvPolynomial.eval ![(1 : ℚ), 1, 0]) hc
    simp only [Fin.sum_univ_three, h, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, map_add,
      MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X,
      map_zero] at hc0 hc1 hc2
    norm_num at hc0 hc1 hc2
    have h1 : c 1 = 0 := by linarith
    fin_cases k
    · exact hc0
    · exact h1
    · exact hc2
  let u : Fin 3 → MvPolynomial (Fin 3) ℚ :=
    ![MvPolynomial.X 1 ^ 2, -(2 : ℚ) • (MvPolynomial.X 0 * MvPolynomial.X 1),
      MvPolynomial.X 0 ^ 2]
  let U : Set (ℙ ℚ (Fin 3 → ℚ)) :=
    (idealZeroLocus (Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ)}))ᶜ
  have hU_open : IsZariskiOpen U :=
    isZariskiOpen_compl_idealZeroLocus_span_singleton (MvPolynomial.isHomogeneous_X ℚ 0)
  have hU_ne : U.Nonempty :=
    nonempty_compl_idealZeroLocus_span_singleton (MvPolynomial.isHomogeneous_X ℚ 0)
      (MvPolynomial.X_ne_zero (0 : Fin 3))
  refine admitsUnexpectedMember_of_linearIndependent V hdim h
    (fun k ↦ ⟨hh_hom k, Submodule.subset_span ⟨k, rfl⟩⟩) hh_li u U hU_open hU_ne
    (fun P hP h0 ↦ ?_) (fun P _ ↦ ?_)
  · have hev : MvPolynomial.eval P.rep (MvPolynomial.X 0) ≠ 0 :=
      (mem_compl_idealZeroLocus_span_singleton_iff (MvPolynomial.isHomogeneous_X ℚ 0) P).mp hP
    have h2 := congrFun h0 2
    simp only [u, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, map_pow,
      MvPolynomial.eval_X] at h2
    exact pow_ne_zero 2 (by simpa using hev) h2
  · have hlin : MvPolynomial.C (P.rep 1) * (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) -
        MvPolynomial.C (P.rep 0) * (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ) ∈
        (MvPolynomial.homogEvalIdeal P.rep).toIdeal := by
      have hhom : (MvPolynomial.C (P.rep 1) * (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) -
          MvPolynomial.C (P.rep 0) * (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ)).IsHomogeneous
          1 :=
        ((MvPolynomial.isHomogeneous_X ℚ 0).C_mul _).sub
          ((MvPolynomial.isHomogeneous_X ℚ 1).C_mul _)
      exact (MvPolynomial.mem_homogEvalIdeal_iff_of_isHomogeneous P.rep hhom).mpr (by
        simp; ring)
    have hsq : (MvPolynomial.C (P.rep 1) * (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) -
        MvPolynomial.C (P.rep 0) * (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ)) ^ 2 ∈
        fatPointIdeal P 2 := by
      rw [fatPointIdeal_def]
      exact Ideal.pow_mem_pow hlin 2
    have heq : ∑ k : Fin 3, MvPolynomial.C (MvPolynomial.eval P.rep (u k)) * h k =
        (MvPolynomial.C (P.rep 1) * (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) -
          MvPolynomial.C (P.rep 0) * (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ)) ^ 2 := by
      simp only [Fin.sum_univ_three, h, u, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, map_pow,
        MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_X, map_neg, map_ofNat]
      ring
    rwa [heq]

end UnexpectedHypersurfaces

end PaperLib.Projectivization
