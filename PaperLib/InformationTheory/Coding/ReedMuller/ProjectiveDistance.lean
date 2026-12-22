module

public import PaperLib.InformationTheory.Coding.ReedMuller.Projective
public import PaperLib.InformationTheory.Coding.ReedMuller.ProjectiveAction
public import Mathlib.Data.ZMod.Defs
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import PaperLib.InformationTheory.Coding.ReedMuller.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Exact Minimum Hamming Distance of Projective Reed–Muller Codes

This module establishes the exact minimum Hamming distance of canonical projective Reed–Muller
codes `ProjectiveReedMuller.code F n k` and `ProjectiveReedMuller.codeWith F n k rep` over finite
fields (Sørensen 1991, Theorem 1) under standard Lean axioms:

1. **Exact minimum Hamming distance**: `hammingMinDist_code` and `hammingMinDist_codeWith`.
2. **Concrete ternary minimum-distance witness on $\mathrm{PG}(2, \mathbb{F}_3)$**:
   `hammingMinDist_code_zmod_three_two`.

## Main declarations

* `ProjectiveReedMuller.hammingMinDist_code`, `ProjectiveReedMuller.hammingMinDist_codeWith`.
* `ProjectiveReedMuller.hammingMinDist_code_zmod_three_two`.

## References

* Cunsheng Ding, Zhonghua Sun, Qianqian Yan, *The Support Designs of Several Families of Lifted
  Linear Codes*, arXiv:2407.15104 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset Function
open scoped BigOperators Matrix

namespace ProjectiveReedMuller

/-! ### 1. Exact minimum Hamming distance (Sørensen 1991, Theorem 1) -/

section MinimumDistance

private lemma exists_smul_eq_mk_stdRep {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (v : Fin (n + 1) → F) (hv : v ≠ 0) :
    ∃ a : Fˣ, (a : F) • v = stdRep (Projectivization.mk F v hv) := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F
    (stdRep (Projectivization.mk F v hv)) v (stdRep_ne_zero _) hv).mp (mk_stdRep _)
  exact ⟨a, by simpa [Units.smul_def] using ha⟩

private lemma affine_nonzero_count_ge
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    ∀ {k : ℕ} {P : MvPolynomial (Fin k) F} {a b : ℕ},
      P ≠ 0 →
      (∀ i : Fin k, P.degreeOf i < Fintype.card F) →
      P.totalDegree ≤ a * (Fintype.card F - 1) + b →
      b < Fintype.card F - 1 →
      a < k →
      (Fintype.card F - b) * Fintype.card F ^ (k - 1 - a) ≤
        #(Finset.univ.filter fun x : Fin k → F ↦ MvPolynomial.eval x P ≠ 0) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _ ha; omega
  | succ k ih =>
    intro P a b hP hred hdeg hb ha
    let q := Fintype.card F
    have hq : 2 ≤ q := Fintype.one_lt_card
    let Q := MvPolynomial.finSuccEquiv F k P
    have hQ : Q ≠ 0 := fun h0 ↦
      hP ((MvPolynomial.finSuccEquiv F k).injective (by simpa [Q] using h0))
    let d₀ := Q.natDegree
    have hd₀_eq : d₀ = P.degreeOf 0 := MvPolynomial.natDegree_finSuccEquiv P
    have hd₀_lt : d₀ < q := hd₀_eq ▸ hred 0
    let L : MvPolynomial (Fin k) F := Q.coeff d₀
    have hL_ne : L ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    have hL_red : ∀ j : Fin k, L.degreeOf j < q := fun j ↦
      lt_of_le_of_lt (MvPolynomial.degreeOf_coeff_finSuccEquiv P j d₀) (hred j.succ)
    have hL_deg : L.totalDegree + d₀ ≤ P.totalDegree :=
      MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P d₀ hL_ne
    have hfiber (x' : Fin k → F) (hx' : MvPolynomial.eval x' L ≠ 0) :
        q - d₀ ≤ #(Finset.univ.filter fun x₀ : F ↦
          MvPolynomial.eval (Fin.cons x₀ x') P ≠ 0) := by
      let f : Polynomial F := Q.map (MvPolynomial.eval x')
      have hf_ne : f ≠ 0 := fun h0 ↦ hx' (by
        have hc := congrArg (fun p : Polynomial F ↦ p.coeff d₀) h0
        simpa [f] using hc)
      have hroots : #(Finset.univ.filter fun x₀ : F ↦ f.eval x₀ = 0) ≤ d₀ := by
        calc
          #(Finset.univ.filter fun x₀ : F ↦ f.eval x₀ = 0)
            ≤ f.roots.toFinset.card := Finset.card_le_card fun x₀ hx₀ ↦ by
              rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne]
              exact (Finset.mem_filter.mp hx₀).2
          _ ≤ Multiset.card f.roots := Multiset.toFinset_card_le _
          _ ≤ f.natDegree := Polynomial.card_roots' f
          _ ≤ d₀ := Polynomial.natDegree_map_le
      have hpart : #(Finset.univ.filter fun x₀ : F ↦ f.eval x₀ ≠ 0) +
          #(Finset.univ.filter fun x₀ : F ↦ f.eval x₀ = 0) = q := by
        simpa [q, add_comm] using Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset F)) (fun x₀ : F ↦ f.eval x₀ = 0)
      have hconv :
          (Finset.univ.filter fun x₀ : F ↦ MvPolynomial.eval (Fin.cons x₀ x') P ≠ 0) =
            (Finset.univ.filter fun x₀ : F ↦ f.eval x₀ ≠ 0) := by
        ext x₀
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, f, Q]
        rw [MvPolynomial.eval_eq_eval_mv_eval']
      rw [hconv]
      omega
    have htotal :
        (q - d₀) * #(Finset.univ.filter fun x' : Fin k → F ↦ MvPolynomial.eval x' L ≠ 0) ≤
          #(Finset.univ.filter fun x : Fin (k + 1) → F ↦ MvPolynomial.eval x P ≠ 0) := by
      let S_base := Finset.univ.filter fun x' : Fin k → F ↦ MvPolynomial.eval x' L ≠ 0
      let S_fib : (Fin k → F) → Finset F := fun x' ↦
        Finset.univ.filter fun x₀ : F ↦ MvPolynomial.eval (Fin.cons x₀ x') P ≠ 0
      calc
        (q - d₀) * #S_base = ∑ _x' ∈ S_base, (q - d₀) := by simp [mul_comm]
        _ ≤ ∑ x' ∈ S_base, #(S_fib x') := Finset.sum_le_sum fun x' hx' ↦
            hfiber x' (Finset.mem_filter.mp hx').2
        _ = #(S_base.sigma S_fib) := (Finset.card_sigma _ _).symm
        _ ≤ #(Finset.univ.filter fun x : Fin (k + 1) → F ↦
            MvPolynomial.eval x P ≠ 0) := by
          refine Finset.card_le_card_of_injOn (fun p ↦ Fin.cons p.2 p.1)
            (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2⟩
          · exact Sigma.ext (funext fun j ↦ by simpa using congrFun h j.succ)
              (heq_of_eq (by simpa using congrFun h 0))
    by_cases hd₀_top : d₀ = q - 1
    · have ha_pos : 1 ≤ a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        subst ha0
        dsimp only [q] at *; omega
      have hmul_a : a * (q - 1) = (a - 1) * (q - 1) + (q - 1) := by
        zify [ha_pos, show 1 ≤ q by omega]; ring
      have hL_deg' : L.totalDegree ≤ (a - 1) * (q - 1) + b := by
        dsimp only [q] at *; omega
      have hih := ih hL_ne hL_red hL_deg' hb (by omega)
      rw [show q - d₀ = 1 by omega, one_mul] at htotal
      rw [show k - 1 - (a - 1) = k + 1 - 1 - a by omega] at hih
      exact le_trans hih htotal
    · have hd₀_le : d₀ ≤ q - 2 := by omega
      by_cases hd₀_le_b : d₀ ≤ b
      · by_cases ha_lt : a < k
        · have hL_deg' : L.totalDegree ≤ a * (q - 1) + (b - d₀) := by
            dsimp only [q] at *; omega
          have hih := ih hL_ne hL_red hL_deg' (by omega) ha_lt
          have hmul : (q - b) * q ≤ (q - d₀) * (q - (b - d₀)) := by
            zify [show b ≤ q by omega, show d₀ ≤ q by omega, show d₀ ≤ b by omega,
              show b - d₀ ≤ q by omega]
            nlinarith
          have hexp : q ^ (k + 1 - 1 - a) = q * q ^ (k - 1 - a) := by
            rw [show k + 1 - 1 - a = (k - 1 - a) + 1 by omega, pow_succ']
          calc
            (q - b) * q ^ (k + 1 - 1 - a)
              = ((q - b) * q) * q ^ (k - 1 - a) := by rw [hexp]; ring
            _ ≤ ((q - d₀) * (q - (b - d₀))) * q ^ (k - 1 - a) :=
              Nat.mul_le_mul_right _ hmul
            _ = (q - d₀) * ((q - (b - d₀)) * q ^ (k - 1 - a)) := by ring
            _ ≤ (q - d₀) *
                #(Finset.univ.filter fun x' : Fin k → F ↦ MvPolynomial.eval x' L ≠ 0) :=
              Nat.mul_le_mul_left _ hih
            _ ≤ #(Finset.univ.filter fun x : Fin (k + 1) → F ↦
                MvPolynomial.eval x P ≠ 0) := htotal
        · have hL_pos :
              1 ≤ #(Finset.univ.filter fun x' : Fin k → F ↦
                MvPolynomial.eval x' L ≠ 0) := by
            rw [Finset.one_le_card]
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have hL_mem : L ∈ TauCeti.reducedMvPolySubmodule F k :=
              TauCeti.mem_reducedMvPolySubmodule_iff_degreeOf_lt.mpr hL_red
            have hval0 : TauCeti.reducedMvPolyEvalEquiv F k ⟨L, hL_mem⟩ = 0 := by
              ext x'
              rw [TauCeti.reducedMvPolyEvalEquiv_apply]
              by_contra hne
              have :
                  x' ∈ Finset.univ.filter
                    (fun x' : Fin k → F ↦ MvPolynomial.eval x' L ≠ 0) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
              rw [hempty] at this
              exact Finset.notMem_empty _ this
            exact hL_ne (congrArg Subtype.val
              ((TauCeti.reducedMvPolyEvalEquiv F k).injective
                (hval0.trans (map_zero (TauCeti.reducedMvPolyEvalEquiv F k)).symm)))
          rw [show k + 1 - 1 - a = 0 by omega, pow_zero, mul_one]
          calc
            q - b ≤ q - d₀ := by omega
            _ = (q - d₀) * 1 := (mul_one _).symm
            _ ≤ (q - d₀) *
                #(Finset.univ.filter fun x' : Fin k → F ↦ MvPolynomial.eval x' L ≠ 0) :=
              Nat.mul_le_mul_left _ hL_pos
            _ ≤ #(Finset.univ.filter fun x : Fin (k + 1) → F ↦
                MvPolynomial.eval x P ≠ 0) := htotal
      · have ha_pos : 1 ≤ a := by
          by_contra h0
          have ha0 : a = 0 := by omega
          subst ha0
          dsimp only [q] at *; omega
        let b' := q - 1 + b - d₀
        have hmul_a : a * (q - 1) = (a - 1) * (q - 1) + (q - 1) := by
          zify [ha_pos, show 1 ≤ q by omega]; ring
        have hL_deg' : L.totalDegree ≤ (a - 1) * (q - 1) + b' := by
          dsimp only [q, b'] at *; omega
        have hih := ih hL_ne hL_red hL_deg' (by omega) (by omega)
        rw [show k - 1 - (a - 1) = k + 1 - 1 - a by omega] at hih
        have hmul : q - b ≤ (q - d₀) * (q - b') := by
          rw [show q - b' = d₀ - b + 1 by omega]
          zify [show b ≤ q by omega, show d₀ ≤ q by omega, show b ≤ d₀ by omega]
          nlinarith
        calc
          (q - b) * q ^ (k + 1 - 1 - a)
            ≤ ((q - d₀) * (q - b')) * q ^ (k + 1 - 1 - a) := Nat.mul_le_mul_right _ hmul
          _ = (q - d₀) * ((q - b') * q ^ (k + 1 - 1 - a)) := by ring
          _ ≤ (q - d₀) *
              #(Finset.univ.filter fun x' : Fin k → F ↦ MvPolynomial.eval x' L ≠ 0) :=
            Nat.mul_le_mul_left _ hih
          _ ≤ #(Finset.univ.filter fun x : Fin (k + 1) → F ↦
              MvPolynomial.eval x P ≠ 0) := htotal

private lemma lower_bound_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype (Projectivization F (Fin 2 → F))]
    {k : ℕ} {w : Projectivization F (Fin 2 → F) → F} (hw : w ∈ code F 1 k) (hw0 : w ≠ 0) :
    Fintype.card F - (k - 1) ≤ hammingNorm w := by
  classical
  let q := Fintype.card F
  rw [mem_code_iff] at hw
  obtain ⟨P, hP, rfl⟩ := hw
  have hP0 : P ≠ 0 := fun h0 ↦ hw0 (by ext p; simp [h0])
  let g : Polynomial F := MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial F)] P
  have hg_eval (a : F) : g.eval a = MvPolynomial.eval ![a, 1] P := by
    change ((Polynomial.evalRingHom a).comp
      (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial F)]).toRingHom) P =
      (MvPolynomial.eval₂Hom (RingHom.id F) ![a, 1]) P
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; fin_cases i <;> simp
  have hP_coeff : ∀ d ∈ P.support, d 0 + d 1 = k := fun d hd ↦ by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
      hP (MvPolynomial.mem_support_iff.mp hd)
  have hg_coeff (j : ℕ) :
      g.coeff j =
        if j ≤ k then P.coeff (Finsupp.single 0 j + Finsupp.single 1 (k - j)) else 0 := by
    dsimp only [g]
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
      Polynomial.algebraMap_eq]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hjk
    · let d₀ : Fin 2 →₀ ℕ := Finsupp.single 0 j + Finsupp.single 1 (k - j)
      have hd₀_uniq (d : Fin 2 →₀ ℕ) (hd : d ∈ P.support) : j = d 0 ↔ d = d₀ := by
        have hsum := hP_coeff d hd
        constructor
        · intro hj; ext i; fin_cases i <;> simp [d₀, hj]; omega
        · intro heq; subst heq; simp [d₀]
      have hsum_eq :
          ∑ d ∈ P.support, (if j = d 0 then P.coeff d else 0) =
            ∑ d ∈ P.support, if d = d₀ then P.coeff d else 0 := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        by_cases hdd : d = d₀
        · have hj : j = d 0 := (hd₀_uniq d hd).mpr hdd
          simp [hdd, hj]
        · have hj : j ≠ d 0 := fun h ↦ hdd ((hd₀_uniq d hd).mp h)
          simp [hdd, hj]
      rw [hsum_eq, Finset.sum_ite_eq']
      split_ifs with hmem
      · rfl
      · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
    · refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hsum := hP_coeff d hd
      simp [show j ≠ d 0 by omega]
  have hg_ne : g ≠ 0 := by
    obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hP0
    have hsum := hP_coeff d hd
    intro h0
    have hc := congrArg (fun f : Polynomial F ↦ f.coeff (d 0)) h0
    rw [hg_coeff (d 0), ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (by omega))),
      Polynomial.coeff_zero] at hc
    have hd_eq : Finsupp.single 0 (d 0) + Finsupp.single 1 (k - d 0) = d := by
      ext i; fin_cases i <;> simp; omega
    rw [hd_eq] at hc
    exact (MvPolynomial.mem_support_iff.mp hd) hc
  have hg_deg : g.natDegree ≤ k := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [hg_coeff j, ite_eq_right_iff.mpr (fun hle ↦ False.elim (by omega))]
  have h1_ne (a : F) : ![a, (1 : F)] ≠ 0 := fun h0 ↦ by simpa using congrFun h0 1
  have hinj :
      Function.Injective (fun a : F ↦ Projectivization.mk F ![a, (1 : F)] (h1_ne a)) := by
    intro a₁ a₂ heq
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp heq
    have hu1 : (u : F) = 1 := by simpa [Units.smul_def] using congrFun hu 1
    simpa [Units.smul_def, hu1] using (congrFun hu 0).symm
  have hmem_supp (a : F) (ha : g.eval a ≠ 0) :
      MvPolynomial.eval (stdRep (Projectivization.mk F ![a, (1 : F)] (h1_ne a))) P ≠ 0 := by
    obtain ⟨u, hu⟩ := exists_smul_eq_mk_stdRep ![a, (1 : F)] (h1_ne a)
    rw [← hu, hP.eval_smul, ← hg_eval a]
    exact mul_ne_zero (pow_ne_zero k u.ne_zero) ha
  have h10_ne : ![(1 : F), 0] ≠ 0 := fun h0 ↦ by simpa using congrFun h0 0
  let p₁₀ : Projectivization F (Fin 2 → F) := Projectivization.mk F ![(1 : F), 0] h10_ne
  have hp₁₀_ne (a : F) : Projectivization.mk F ![a, (1 : F)] (h1_ne a) ≠ p₁₀ := by
    intro heq
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp heq
    exact u.ne_zero (by simpa [Units.smul_def] using (congrFun hu 1).symm)
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
    (fun a : F ↦ g.eval a = 0)
  rw [Finset.card_univ] at hpart
  simp only [← ne_eq] at hpart
  have hroots_deg (j : ℕ) (hj : g.natDegree ≤ j) :
      #(Finset.univ.filter fun a : F ↦ g.eval a = 0) ≤ j :=
    le_trans (Finset.card_le_card fun a ha ↦
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg_ne).mpr (Finset.mem_filter.mp ha).2))
      (le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' g) hj))
  by_cases hp10 : MvPolynomial.eval (stdRep p₁₀) P = 0
  · have hch : g.coeff k = 0 := by
      rw [hg_coeff k, ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot le_rfl)),
        Nat.sub_self, Finsupp.single_zero, add_zero]
      have hval : MvPolynomial.eval ![(1 : F), 0] P = 0 := by
        obtain ⟨u, hu⟩ := exists_smul_eq_mk_stdRep ![(1 : F), 0] h10_ne
        rw [← hu, hP.eval_smul] at hp10
        exact (mul_eq_zero.mp hp10).resolve_left (pow_ne_zero k u.ne_zero)
      have heval_eq :
          MvPolynomial.eval ![(1 : F), 0] P = P.coeff (Finsupp.single 0 k) := by
        conv_lhs => rw [P.as_sum]
        simp only [map_sum, MvPolynomial.eval_monomial,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
        have hterm (d : Fin 2 →₀ ℕ) (hd : d ∈ P.support) :
            P.coeff d * (0 : F) ^ d 1 =
              if d = Finsupp.single 0 k then P.coeff d else 0 := by
          have hsum := hP_coeff d hd
          by_cases hd1 : d 1 = 0
          · have hdeq : d = Finsupp.single 0 k := by ext i; fin_cases i <;> simp <;> omega
            simp [hdeq]
          · simp [show d ≠ Finsupp.single 0 k from fun heq ↦ hd1 (by simp [heq]),
              zero_pow hd1]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        split_ifs with hmem
        · rfl
        · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
      exact heval_eq.symm.trans hval
    have hg_deg' : g.natDegree ≤ k - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      by_cases hjk : j = k
      · exact hjk ▸ hch
      · rw [hg_coeff j, ite_eq_right_iff.mpr (fun hle ↦ False.elim (by omega))]
    have hroots := hroots_deg (k - 1) hg_deg'
    have hnz : q - (k - 1) ≤ #(Finset.univ.filter fun a : F ↦ g.eval a ≠ 0) := by
      simp only [q] at *; omega
    refine le_trans hnz ?_
    rw [hammingNorm]
    exact Finset.card_le_card_of_injOn (fun a ↦ Projectivization.mk F ![a, (1 : F)] (h1_ne a))
      (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hmem_supp a (Finset.mem_filter.mp ha).2⟩) (fun _ _ _ _ h ↦ hinj h)
  · have hroots := hroots_deg k hg_deg
    have hnz : q - k ≤ #(Finset.univ.filter fun a : F ↦ g.eval a ≠ 0) := by
      simp only [q] at *; omega
    let S_aff := (Finset.univ.filter fun a : F ↦ g.eval a ≠ 0).image
      (fun a ↦ Projectivization.mk F ![a, (1 : F)] (h1_ne a))
    have hcard_aff : #S_aff = #(Finset.univ.filter fun a : F ↦ g.eval a ≠ 0) :=
      Finset.card_image_of_injective _ hinj
    have hp10_notMem : p₁₀ ∉ S_aff := by
      simp only [S_aff, Finset.mem_image, not_exists, not_and]
      intro a _ h; exact hp₁₀_ne a h
    have hsub : insert p₁₀ S_aff ⊆ Finset.univ.filter
        (fun p : Projectivization F (Fin 2 → F) ↦ MvPolynomial.eval (stdRep p) P ≠ 0) := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp10⟩
      · simp only [S_aff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and] at hp
        obtain ⟨a, ha, rfl⟩ := hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_supp a ha⟩
    have hle_norm :
        #S_aff + 1 ≤ hammingNorm (fun P_1 : Projectivization F (Fin 2 → F) ↦
          MvPolynomial.eval (stdRep P_1) P) := by
      rw [hammingNorm, ← Finset.card_insert_of_notMem hp10_notMem]
      exact Finset.card_le_card hsub
    rw [hcard_aff] at hle_norm
    refine le_trans ?_ (by convert hle_norm)
    dsimp only [q] at hnz
    omega

private noncomputable def linearPullback {m n : ℕ} {F : Type*} [Field F]
    (T : (Fin n → F) →ₗ[F] (Fin m → F)) (P : MvPolynomial (Fin m) F) :
    MvPolynomial (Fin n) F :=
  MvPolynomial.aeval (fun i ↦ ∑ k : Fin n, MvPolynomial.C (T (Pi.single k 1) i) *
    MvPolynomial.X k) P

private lemma isHomogeneous_linearPullback {m n h : ℕ} {F : Type*} [Field F]
    (T : (Fin n → F) →ₗ[F] (Fin m → F)) {P : MvPolynomial (Fin m) F}
    (hP : P.IsHomogeneous h) :
    (linearPullback T P).IsHomogeneous h := by
  rw [linearPullback]
  simpa only [one_mul] using hP.aeval
    (fun i ↦ ∑ k : Fin n, MvPolynomial.C (T (Pi.single k 1) i) * MvPolynomial.X k)
    (fun i ↦ MvPolynomial.IsHomogeneous.sum _ _ 1 fun k _ ↦
      MvPolynomial.isHomogeneous_C_mul_X _ k)

private lemma eval_linearPullback {m n : ℕ} {F : Type*} [Field F]
    (T : (Fin n → F) →ₗ[F] (Fin m → F)) (P : MvPolynomial (Fin m) F) (v : Fin n → F) :
    MvPolynomial.eval v (linearPullback T P) = MvPolynomial.eval (T v) P := by
  rw [linearPullback]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    congr 1
    have hv : v = ∑ k : Fin n, v k • Pi.single k (1 : F) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    simp [Finset.sum_apply, mul_comm]

private noncomputable def dotFun {m : ℕ} {F : Type*} [Field F] (c : Fin m → F) :
    (Fin m → F) →ₗ[F] F where
  toFun x := c ⬝ᵥ x
  map_add' x₁ x₂ := dotProduct_add c x₁ x₂
  map_smul' a x := by simp [dotProduct_smul]

private noncomputable def kerEquiv {m : ℕ} {F : Type*} [Field F] (c : Fin (m + 1) → F)
    (hc : c ≠ 0) : (Fin m → F) ≃ₗ[F] LinearMap.ker (dotFun c) :=
  LinearEquiv.ofFinrankEq (Fin m → F) (LinearMap.ker (dotFun c)) (by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (m + 1), c i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hc (funext hall)
    have hsurj : Function.Surjective (dotFun c) := fun y ↦
      ⟨Pi.single i₀ (y * (c i₀)⁻¹), by
        simp [dotFun, dotProduct, Pi.single_apply, mul_left_comm, mul_inv_cancel₀ hi₀]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker (dotFun c)
    have hrg : Module.finrank F (LinearMap.range (dotFun c)) = 1 := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
    rw [hrg, Module.finrank_fin_fun (R := F) (n := m + 1)] at hrn
    rw [Module.finrank_fin_fun (R := F) (n := m)]
    omega)

private lemma card_hyperplane_ne_zero
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    {v : Fin m → F} (hv : v ≠ 0) :
    #(Finset.univ.filter fun c : Fin m → F ↦ c ≠ 0 ∧ c ⬝ᵥ v = 0) =
      Fintype.card F ^ (m - 1) - 1 := by
  let φ : (Fin m → F) →ₗ[F] F :=
    { toFun := fun c ↦ c ⬝ᵥ v
      map_add' := fun c₁ c₂ ↦ add_dotProduct c₁ c₂ v
      map_smul' := fun a c ↦ by simp [smul_dotProduct] }
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, v i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  have hsurj : Function.Surjective φ := fun y ↦
    ⟨Pi.single i₀ (y * (v i₀)⁻¹), by
      simp [φ, dotProduct, Pi.single_apply, mul_assoc, inv_mul_cancel₀ hi₀]⟩
  have hfin : Module.finrank F (LinearMap.ker φ) = m - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hrg : Module.finrank F (LinearMap.range φ) = 1 := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
    rw [hrg, Module.finrank_fin_fun (R := F) (n := m)] at hrn
    omega
  have hcard_ker : Nat.card (LinearMap.ker φ) = Fintype.card F ^ (m - 1) := by
    have h := Module.natCard_eq_pow_finrank (K := F) (V := LinearMap.ker φ)
    rwa [hfin, Nat.card_eq_fintype_card (α := F)] at h
  have hset : #(Finset.univ.filter fun c : Fin m → F ↦ c ⬝ᵥ v = 0) =
      Fintype.card F ^ (m - 1) := by
    rw [← hcard_ker, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)).symm
  have herase : (Finset.univ.filter fun c : Fin m → F ↦ c ≠ 0 ∧ c ⬝ᵥ v = 0) =
      (Finset.univ.filter fun c : Fin m → F ↦ c ⬝ᵥ v = 0).erase 0 := by
    ext c; simp [and_comm]
  rw [herase, Finset.card_erase_of_mem (by simp), hset]

private lemma exists_reduced_totalDegree_le {F : Type*} [Field F] [Fintype F] {n h : ℕ}
    (P : MvPolynomial (Fin n) F) (hP : P.totalDegree ≤ h) :
    ∃ Q : MvPolynomial (Fin n) F,
      (∀ i : Fin n, Q.degreeOf i < Fintype.card F) ∧
      Q.totalDegree ≤ h ∧
      ∀ x : Fin n → F, MvPolynomial.eval x Q = MvPolynomial.eval x P := by
  classical
  have hmem : TauCeti.evalFuncLinearMap F n P ∈ TauCeti.reedMullerCode F (h : ℤ) n :=
    TauCeti.eval_mem_reedMullerCode_of_totalDegree_le F hP
  let fRM : TauCeti.reedMullerCode F (h : ℤ) n := ⟨TauCeti.evalFuncLinearMap F n P, hmem⟩
  let coeff := (TauCeti.reedMullerCodeBasis F (h : ℤ) n).repr fRM
  let Q : MvPolynomial (Fin n) F :=
    ∑ e : {e // e ∈ TauCeti.reducedExponentsLE (Fintype.card F) (h : ℤ) n},
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e.val) (coeff e)
  have hQ_red : Q ∈ TauCeti.reducedMvPolySubmodule F n := by
    refine Submodule.sum_mem _ fun e _ ↦ ?_
    rw [TauCeti.mem_reducedMvPolySubmodule_iff]
    intro d hd j
    have hdeq : d = Finsupp.equivFunOnFinite.symm e.val :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
    rw [hdeq, Finsupp.coe_equivFunOnFinite_symm]
    exact (TauCeti.mem_reducedExponentsLE_iff.mp e.property).1 j
  refine ⟨Q, TauCeti.mem_reducedMvPolySubmodule_iff_degreeOf_lt.mp hQ_red, ?_, ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun e _ ↦ ?_
    refine le_trans (MvPolynomial.totalDegree_monomial_le _ _) ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp_rw [id_eq, Finsupp.coe_equivFunOnFinite_symm]
    exact_mod_cast (TauCeti.mem_reducedExponentsLE_iff.mp e.property).2
  · intro x
    have hlin := (TauCeti.reedMullerCodeBasis F (h : ℤ) n).sum_repr fRM
    have hval := congrArg (fun z : TauCeti.reedMullerCode F (h : ℤ) n ↦ z.val x) hlin
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, TauCeti.coe_reedMullerCodeBasis_apply] at hval
    dsimp only [fRM] at hval
    rw [TauCeti.evalFuncLinearMap_apply] at hval
    rw [← hval]
    simp only [Q, coeff, map_sum, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), TauCeti.monomialFun_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    dsimp only [coeff, fRM]
    simp

private lemma hammingNorm_eval_linearPullback
    {F : Type*} [Field F] [DecidableEq F]
    {n k : ℕ} [Fintype (Projectivization F (Fin (n + 1) → F))]
    (T : (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1) → F)) (hT_bij : Function.Bijective T)
    (P : MvPolynomial (Fin (n + 1)) F) (hP : P.IsHomogeneous k) :
    hammingNorm (fun p : Projectivization F (Fin (n + 1) → F) ↦
        MvPolynomial.eval (stdRep p) (linearPullback T P)) =
      hammingNorm (fun p : Projectivization F (Fin (n + 1) → F) ↦
        MvPolynomial.eval (stdRep p) P) := by
  let eProj : Equiv.Perm (Projectivization F (Fin (n + 1) → F)) :=
    Equiv.ofBijective (Projectivization.map T hT_bij.1)
      ⟨Projectivization.map_injective T hT_bij.1, fun p ↦ by
        refine Projectivization.ind (fun v hv ↦ ?_) p
        obtain ⟨u, hu⟩ := hT_bij.2 v
        have hu0 : u ≠ 0 := fun h0 ↦ hv (by rw [← hu, h0, map_zero])
        refine ⟨Projectivization.mk F u hu0, ?_⟩
        rw [Projectivization.map_mk, Projectivization.mk_eq_mk_iff]
        exact ⟨1, by simp [hu]⟩⟩
  have hrel (q' : Projectivization F (Fin (n + 1) → F)) :
      ∃ u : Fˣ, MvPolynomial.eval (stdRep (eProj q')) P =
        (u : F) ^ k * MvPolynomial.eval (stdRep q') (linearPullback T P) := by
    have hTq : Projectivization.mk F (T (stdRep q'))
        (fun h0 ↦ stdRep_ne_zero q' (hT_bij.1 (h0.trans (map_zero T).symm))) = eProj q' := by
      change Projectivization.mk F (T (stdRep q')) _ = Projectivization.map T hT_bij.1 q'
      conv_rhs => rw [← mk_stdRep q']
      rw [Projectivization.map_mk]
    obtain ⟨u, hu⟩ := exists_smul_eq_mk_stdRep (T (stdRep q'))
      (fun h0 ↦ stdRep_ne_zero q' (hT_bij.1 (h0.trans (map_zero T).symm)))
    rw [hTq] at hu
    refine ⟨u, ?_⟩
    rw [eval_linearPullback, ← hu, hP.eval_smul]
  rw [hammingNorm, hammingNorm]
  refine Finset.card_bij (fun q' _ ↦ eProj q')
    (fun q' hq' ↦ ?_) (fun q₁ _ q₂ _ hq ↦ eProj.injective hq) (fun p hp ↦ ?_)
  · rw [Finset.mem_filter] at hq' ⊢
    obtain ⟨u, hu⟩ := hrel q'
    exact ⟨Finset.mem_univ _, by
      rw [hu]; exact mul_ne_zero (pow_ne_zero k u.ne_zero) hq'.2⟩
  · rw [Finset.mem_filter] at hp
    refine ⟨eProj.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      eProj.apply_symm_apply p⟩
    obtain ⟨u, hu⟩ := hrel (eProj.symm p)
    rw [eProj.apply_symm_apply] at hu
    intro h0
    rw [h0, mul_zero] at hu
    exact hp.2 hu

private lemma lower_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    ∀ {n : ℕ} [Fintype (Projectivization F (Fin (n + 1) → F))] {k : ℕ},
      1 ≤ n →
      1 ≤ k →
      k ≤ n * (Fintype.card F - 1) →
      ∀ {w : Projectivization F (Fin (n + 1) → F) → F}, w ∈ code F n k → w ≠ 0 →
        (Fintype.card F - (k - 1) % (Fintype.card F - 1)) *
            Fintype.card F ^ (n - 1 - (k - 1) / (Fintype.card F - 1)) ≤ hammingNorm w := by
  intro n
  induction n with
  | zero => intro _ _ hn; omega
  | succ n ih =>
    intro instFin k hn hk1 hk2 w hw hw0
    let q := Fintype.card F
    have hq : 2 ≤ q := Fintype.one_lt_card
    by_cases hn0 : n = 0
    · subst hn0
      rw [Nat.div_eq_of_lt (by omega : k - 1 < q - 1),
        Nat.mod_eq_of_lt (by omega : k - 1 < q - 1)]
      simpa using lower_bound_one hw hw0
    · have hn_ge : 1 ≤ n := by omega
      rw [mem_code_iff] at hw
      obtain ⟨P, hP, rfl⟩ := hw
      let w : Projectivization F (Fin (n + 2) → F) → F := fun p ↦ MvPolynomial.eval (stdRep p) P
      by_cases hhyp : ∃ c : Fin (n + 2) → F, c ≠ 0 ∧
          ∀ p : Projectivization F (Fin (n + 2) → F), c ⬝ᵥ stdRep p = 0 → w p = 0
      · obtain ⟨c, hc0, hcvan⟩ := hhyp
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (n + 2), c i₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact hc0 (funext hall)
        let eKer := kerEquiv c hc0
        let v₀ : Fin (n + 2) → F := Pi.single i₀ (c i₀)⁻¹
        have hv₀ : dotFun c v₀ = 1 := by
          simp [dotFun, v₀, dotProduct, Pi.single_apply, mul_inv_cancel₀ hi₀]
        let T : (Fin (n + 2) → F) →ₗ[F] (Fin (n + 2) → F) :=
          { toFun := fun x ↦ x 0 • v₀ + (eKer (fun j : Fin (n + 1) ↦ x j.succ) : Fin (n + 2) → F)
            map_add' := fun x₁ x₂ ↦ by
              have hfun : (fun j : Fin (n + 1) ↦ (x₁ + x₂) j.succ) =
                  (fun j : Fin (n + 1) ↦ x₁ j.succ) + (fun j : Fin (n + 1) ↦ x₂ j.succ) := rfl
              rw [Pi.add_apply, add_smul, hfun, map_add, Submodule.coe_add]; abel
            map_smul' := fun a x ↦ by
              have hfun : (fun j : Fin (n + 1) ↦ (a • x) j.succ) =
                  a • (fun j : Fin (n + 1) ↦ x j.succ) := rfl
              rw [Pi.smul_apply, smul_eq_mul, mul_smul, hfun, map_smul, Submodule.coe_smul,
                RingHom.id_apply, smul_add] }
        have hT_inj : Function.Injective T := by
          rw [injective_iff_map_eq_zero]
          intro x hx
          have hφx : dotFun c (T x) = 0 := by rw [hx, map_zero]
          have hker_mem : dotFun c (eKer (fun j : Fin (n + 1) ↦ x j.succ) : Fin (n + 2) → F) = 0 :=
            (eKer (fun j : Fin (n + 1) ↦ x j.succ)).property
          have hx0 : x 0 = 0 := by
            simpa [T, map_add, map_smul, hv₀, hker_mem, smul_eq_mul] using hφx
          have htail : (fun j : Fin (n + 1) ↦ x j.succ) = 0 :=
            eKer.injective (Subtype.ext (by simpa [T, hx0] using hx))
          ext i; exact Fin.cases hx0 (fun j ↦ congrFun htail j) i
        let P' : MvPolynomial (Fin (n + 2)) F := linearPullback T P
        have hP' : P'.IsHomogeneous k := isHomogeneous_linearPullback T hP
        let w' : Projectivization F (Fin (n + 2) → F) → F :=
          fun p ↦ MvPolynomial.eval (stdRep p) P'
        have hnorm_eq : hammingNorm w' = hammingNorm w :=
          hammingNorm_eval_linearPullback (n := n + 1) T
            ⟨hT_inj, LinearMap.injective_iff_surjective.mp hT_inj⟩ P hP
        have hP'_zero (x' : Fin (n + 1) → F) : MvPolynomial.eval (Fin.cons 0 x') P' = 0 := by
          rw [eval_linearPullback,
            show T (Fin.cons 0 x') = (eKer x' : Fin (n + 2) → F) by simp [T]]
          by_cases hx' : (eKer x' : Fin (n + 2) → F) = 0
          · rw [hx', MvPolynomial.eval_zero]
            by_contra hne; have h0 := hP hne; simp at h0; omega
          · let p := Projectivization.mk F (eKer x' : Fin (n + 2) → F) hx'
            obtain ⟨u, hu⟩ := exists_smul_eq_mk_stdRep _ hx'
            have hcp : c ⬝ᵥ stdRep p = 0 := by
              have hker : c ⬝ᵥ (eKer x' : Fin (n + 2) → F) = 0 := (eKer x').property
              rw [← hu, dotProduct_smul, hker, smul_zero]
            have hwp := hcvan p hcp
            dsimp only [w] at hwp
            rw [← hu, hP.eval_smul] at hwp
            exact (mul_eq_zero.mp hwp).resolve_left (pow_ne_zero k u.ne_zero)
        obtain ⟨Q, hQ_red, _, hQ_eval⟩ :=
          exists_reduced_totalDegree_le P' hP'.totalDegree_le
        have hQ0 : (MvPolynomial.finSuccEquiv F (n + 1) Q).coeff 0 = 0 := by
          let Q₀ := (MvPolynomial.finSuccEquiv F (n + 1) Q).coeff 0
          have hQ₀_red : Q₀ ∈ TauCeti.reducedMvPolySubmodule F (n + 1) :=
            TauCeti.mem_reducedMvPolySubmodule_iff_degreeOf_lt.mpr fun j ↦
              lt_of_le_of_lt (MvPolynomial.degreeOf_coeff_finSuccEquiv Q j 0) (hQ_red j.succ)
          have hQ₀_eval : TauCeti.reducedMvPolyEvalEquiv F (n + 1) ⟨Q₀, hQ₀_red⟩ = 0 := by
            ext x'
            rw [TauCeti.reducedMvPolyEvalEquiv_apply]
            have h1 := MvPolynomial.eval_eq_eval_mv_eval' x' (0 : F) Q
            rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h1
            rw [← h1, hQ_eval, hP'_zero]
            rfl
          exact congrArg Subtype.val
            ((TauCeti.reducedMvPolyEvalEquiv F (n + 1)).injective
              (hQ₀_eval.trans (map_zero (TauCeti.reducedMvPolyEvalEquiv F (n + 1))).symm))
        let R : MvPolynomial (Fin (n + 1)) F :=
          (MvPolynomial.finSuccEquiv F (n + 1) Q).eval 1
        have hR_eval (x' : Fin (n + 1) → F) :
            MvPolynomial.eval x' R = MvPolynomial.eval (Fin.cons 1 x') P' := by
          rw [← hQ_eval, MvPolynomial.eval_eq_eval_mv_eval']
          simp [R, Polynomial.eval_map]
        have hR_ne : R ≠ 0 := fun hR0 ↦ hw0 (by
          have hw'0 : w' = 0 := by
            ext p
            simp only [w', Pi.zero_apply]
            by_cases hp0 : stdRep p 0 = 0
            · have hrep : stdRep p = Fin.cons 0 (fun j : Fin (n + 1) ↦ stdRep p j.succ) := by
                ext i; exact Fin.cases hp0 (fun _ ↦ rfl) i
              rw [hrep, hP'_zero]
            · let x' : Fin (n + 1) → F := fun j ↦ (stdRep p 0)⁻¹ * stdRep p j.succ
              have hrep : stdRep p = stdRep p 0 • Fin.cons 1 x' := by
                ext i
                refine Fin.cases (by simp) (fun j ↦ by simp [x', mul_inv_cancel_left₀ hp0]) i
              rw [hrep, hP'.eval_smul, ← hR_eval x', hR0, map_zero, mul_zero]
          exact hammingNorm_eq_zero.mp (by rw [← hnorm_eq, hw'0, hammingNorm_zero]))
        have hR_sum : R = ∑ j ∈ (MvPolynomial.finSuccEquiv F (n + 1) Q).support,
            (MvPolynomial.finSuccEquiv F (n + 1) Q).coeff j := by
          dsimp only [R]
          rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
          simp
        have hR_red : ∀ j : Fin (n + 1), R.degreeOf j < q := fun j ↦ by
          rw [hR_sum]
          refine lt_of_le_of_lt (MvPolynomial.degreeOf_sum_le _ _ _) ?_
          rw [Finset.sup_lt_iff (show (⊥ : ℕ) < q from Nat.pos_of_ne_zero (by omega))]
          intro t _
          exact lt_of_le_of_lt (MvPolynomial.degreeOf_coeff_finSuccEquiv Q j t) (hQ_red j.succ)
        have hR_deg : R.totalDegree ≤ k - 1 := by
          rw [hR_sum]
          refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
          rw [Finset.sup_le_iff]
          intro j hj
          have hjne : (MvPolynomial.finSuccEquiv F (n + 1) Q).coeff j ≠ 0 :=
            Polynomial.mem_support_iff.mp hj
          have hjpos : 1 ≤ j := by
            by_contra h0; have hj0 : j = 0 := by omega
            subst hj0; exact hjne hQ0
          have htot := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le Q j hjne
          omega
        let u := (k - 1) / (q - 1)
        let v := (k - 1) % (q - 1)
        have hdivmod : u * (q - 1) + v = k - 1 := by
          simpa [u, v, mul_comm] using Nat.div_add_mod (k - 1) (q - 1)
        have hv_lt : v < q - 1 := Nat.mod_lt _ (by omega)
        have hu_lt : u < n + 1 := Nat.div_lt_of_lt_mul (by
          dsimp only [q] at *
          have : k - 1 < (n + 1) * (Fintype.card F - 1) := by omega
          rwa [mul_comm])
        have haff := affine_nonzero_count_ge hR_ne hR_red
          (by dsimp only [q] at hdivmod; omega) hv_lt hu_lt
        have h1_ne (x' : Fin (n + 1) → F) : (Fin.cons (1 : F) x' : Fin (n + 2) → F) ≠ 0 :=
          fun h0 ↦ one_ne_zero (α := F) (by simpa using congrFun h0 0)
        have haff_le :
            #(Finset.univ.filter fun x' : Fin (n + 1) → F ↦ MvPolynomial.eval x' R ≠ 0) ≤
              hammingNorm w' := by
          rw [hammingNorm]
          refine Finset.card_le_card_of_injOn
            (fun x' ↦ Projectivization.mk F (Fin.cons (1 : F) x' : Fin (n + 2) → F) (h1_ne x'))
            (fun x' hx' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              obtain ⟨u₀, hu₀⟩ := exists_smul_eq_mk_stdRep
                (Fin.cons (1 : F) x' : Fin (n + 2) → F) (h1_ne x')
              dsimp only [w']
              rw [← hu₀, hP'.eval_smul, ← hR_eval x']
              exact mul_ne_zero (pow_ne_zero k u₀.ne_zero) (Finset.mem_filter.mp hx').2⟩)
            (fun x₁ _ x₂ _ heq ↦ by
              obtain ⟨u₀, hu₀⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp heq
              have h0 : (u₀ : F) = 1 := by simpa [Units.smul_def] using congrFun hu₀ 0
              ext j; simpa [Units.smul_def, h0] using (congrFun hu₀ j.succ).symm)
        rw [← hnorm_eq]
        simpa [q, u, v] using le_trans haff haff_le
      · push Not at hhyp
        let C_nz := Finset.univ.filter fun c : Fin (n + 2) → F ↦ c ≠ 0
        let W_nz := Finset.univ.filter fun p : Projectivization F (Fin (n + 2) → F) ↦ w p ≠ 0
        have hC_card : #C_nz = q ^ (n + 2) - 1 := by
          have herase : C_nz = (Finset.univ : Finset (Fin (n + 2) → F)).erase 0 := by
            ext c; simp [C_nz]
          rw [herase, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
            Fintype.card_fun, Fintype.card_fin]
        have hdouble : ∑ c ∈ C_nz, #(W_nz.filter fun p ↦ c ⬝ᵥ stdRep p = 0) =
            hammingNorm w * (q ^ (n + 1) - 1) := by
          have h1 : ∑ c ∈ C_nz, #(W_nz.filter fun p ↦ c ⬝ᵥ stdRep p = 0) =
              ∑ p ∈ W_nz, #(C_nz.filter fun c ↦ c ⬝ᵥ stdRep p = 0) := by
            simp only [Finset.card_filter]; rw [Finset.sum_comm]
          rw [h1]
          have hterm (p : Projectivization F (Fin (n + 2) → F)) :
              #(C_nz.filter fun c ↦ c ⬝ᵥ stdRep p = 0) = q ^ (n + 1) - 1 := by
            rw [show (C_nz.filter fun c ↦ c ⬝ᵥ stdRep p = 0) =
                Finset.univ.filter fun c : Fin (n + 2) → F ↦ c ≠ 0 ∧ c ⬝ᵥ stdRep p = 0 by
              ext c; simp [C_nz]]
            simpa using card_hyperplane_ne_zero (stdRep_ne_zero p)
          simp_rw [hterm, Finset.sum_const, smul_eq_mul]
          rfl
        have hqm_pos : 0 < q ^ (n + 1) - 1 := by
          have : 1 < q ^ (n + 1) := one_lt_pow₀ (by omega : 1 < q) (by omega)
          omega
        have hq_mul : q * (q ^ (n + 1) - 1) ≤ q ^ (n + 2) - 1 := by
          have h1 : 1 ≤ q ^ (n + 1) := Nat.one_le_pow (n + 1) q (by omega)
          have h2 : 1 ≤ q ^ (n + 2) := Nat.one_le_pow (n + 2) q (by omega)
          have hq1 : 1 ≤ q := by omega
          have hexp : q ^ (n + 2) = q * q ^ (n + 1) := pow_succ' q (n + 1)
          zify [h1, h2, hq1]
          rw [show (q : ℤ) ^ (n + 2) = (q : ℤ) * (q : ℤ) ^ (n + 1) from by
            exact_mod_cast hexp]
          nlinarith
        by_cases hlow : k ≤ n * (q - 1)
        · let _ : Fintype (Projectivization F (Fin (n + 1) → F)) := Fintype.ofFinite _
          have hfiber_ge (c : Fin (n + 2) → F) (hc : c ∈ C_nz) :
              (q - (k - 1) % (q - 1)) * q ^ (n - 1 - (k - 1) / (q - 1)) ≤
                #(W_nz.filter fun p ↦ c ⬝ᵥ stdRep p = 0) := by
            have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
            let eKer := kerEquiv c hc0
            let T : (Fin (n + 1) → F) →ₗ[F] (Fin (n + 2) → F) :=
              (LinearMap.ker (dotFun c)).subtype.comp eKer.toLinearMap
            have hT_inj : Function.Injective T :=
              (Submodule.injective_subtype _).comp eKer.injective
            let Pc := linearPullback T P
            have hPc : Pc.IsHomogeneous k := isHomogeneous_linearPullback T hP
            let wc : Projectivization F (Fin (n + 1) → F) → F :=
              fun q' ↦ MvPolynomial.eval (stdRep q') Pc
            have hwc_ne : wc ≠ 0 := by
              obtain ⟨p₀, hp₀_ker, hp₀_ne⟩ := hhyp c hc0
              dsimp only [w] at hp₀_ne
              let y₀ : Fin (n + 1) → F := eKer.symm ⟨stdRep p₀, hp₀_ker⟩
              have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ stdRep_ne_zero p₀ (by
                have h1 := congrArg (fun z ↦ (eKer z : Fin (n + 2) → F)) h0
                simp only [y₀, LinearEquiv.apply_symm_apply, map_zero,
                  Submodule.coe_zero] at h1
                exact h1)
              let q₀ := Projectivization.mk F y₀ hy₀_ne
              intro hwc0
              have hq0 := congrFun hwc0 q₀
              simp only [wc, Pi.zero_apply, Pc, eval_linearPullback] at hq0
              obtain ⟨u, hu⟩ := exists_smul_eq_mk_stdRep y₀ hy₀_ne
              have hTq : T (stdRep q₀) = (u : F) • stdRep p₀ := by
                rw [← hu, map_smul]; simp [T, y₀]
              rw [hTq, hP.eval_smul] at hq0
              exact hp₀_ne ((mul_eq_zero.mp hq0).resolve_left (pow_ne_zero k u.ne_zero))
            have hih := ih hn_ge hk1 hlow (w := wc) (eval_mem_code_of_isHomogeneous F hPc) hwc_ne
            refine le_trans hih ?_
            rw [hammingNorm]
            refine Finset.card_le_card_of_injOn (Projectivization.map T hT_inj)
              (fun q' hq' ↦ ?_)
              (fun q₁ _ q₂ _ hq' ↦ Projectivization.map_injective T hT_inj hq')
            · have hq'_ne : wc q' ≠ 0 := (Finset.mem_filter.mp hq').2
              let p := Projectivization.map T hT_inj q'
              have hTq_ne : T (stdRep q') ≠ 0 :=
                fun h0 ↦ stdRep_ne_zero q' (hT_inj (h0.trans (map_zero T).symm))
              have hTp : Projectivization.mk F (T (stdRep q')) hTq_ne = p := by
                change Projectivization.mk F (T (stdRep q')) _ = Projectivization.map T hT_inj q'
                conv_rhs => rw [← mk_stdRep q']
                rw [Projectivization.map_mk]
              obtain ⟨u, hu⟩ := exists_smul_eq_mk_stdRep (T (stdRep q')) hTq_ne
              rw [hTp] at hu
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · have hval : w p = (u : F) ^ k * wc q' := by
                  simp only [w, wc, Pc, eval_linearPullback]
                  rw [← hu, hP.eval_smul]
                rw [hval]
                exact mul_ne_zero (pow_ne_zero k u.ne_zero) hq'_ne
              · have hker : c ⬝ᵥ T (stdRep q') = 0 := (eKer (stdRep q')).property
                rw [← hu, dotProduct_smul, hker, smul_zero]
          have hsum_ge :
              #C_nz * ((q - (k - 1) % (q - 1)) * q ^ (n - 1 - (k - 1) / (q - 1))) ≤
                hammingNorm w * (q ^ (n + 1) - 1) := by
            rw [← hdouble, ← smul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_le_sum hfiber_ge
          rw [hC_card] at hsum_ge
          have hu_le : (k - 1) / (q - 1) ≤ n - 1 := by
            have hlt : (k - 1) / (q - 1) < n := Nat.div_lt_of_lt_mul (by
              dsimp only [q] at *; rw [mul_comm]; omega)
            omega
          have hexp : n + 1 - 1 - (k - 1) / (q - 1) = (n - 1 - (k - 1) / (q - 1)) + 1 := by
            omega
          have hstep :
              ((q - (k - 1) % (q - 1)) * q ^ (n + 1 - 1 - (k - 1) / (q - 1))) *
                (q ^ (n + 1) - 1) ≤ hammingNorm w * (q ^ (n + 1) - 1) := by
            calc
              ((q - (k - 1) % (q - 1)) * q ^ (n + 1 - 1 - (k - 1) / (q - 1))) *
                  (q ^ (n + 1) - 1)
                = (q * (q ^ (n + 1) - 1)) *
                    ((q - (k - 1) % (q - 1)) * q ^ (n - 1 - (k - 1) / (q - 1))) := by
                  rw [hexp, pow_succ']; ring
              _ ≤ (q ^ (n + 2) - 1) *
                    ((q - (k - 1) % (q - 1)) * q ^ (n - 1 - (k - 1) / (q - 1))) :=
                Nat.mul_le_mul_right _ hq_mul
              _ ≤ hammingNorm w * (q ^ (n + 1) - 1) := hsum_ge
          exact Nat.le_of_mul_le_mul_right hstep hqm_pos
        · have hfiber_one (c : Fin (n + 2) → F) (hc : c ∈ C_nz) :
              1 ≤ #(W_nz.filter fun p ↦ c ⬝ᵥ stdRep p = 0) := by
            obtain ⟨p₀, hp₀_ker, hp₀_ne⟩ := hhyp c (Finset.mem_filter.mp hc).2
            exact Finset.card_pos.mpr ⟨p₀, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀_ne⟩, hp₀_ker⟩⟩
          have hsum_ge : q ^ (n + 2) - 1 ≤ hammingNorm w * (q ^ (n + 1) - 1) := by
            rw [← hdouble, ← hC_card]
            calc
              #C_nz = ∑ _c ∈ C_nz, 1 := by simp
              _ ≤ ∑ c ∈ C_nz, #(W_nz.filter fun p ↦ c ⬝ᵥ stdRep p = 0) :=
                Finset.sum_le_sum hfiber_one
          have hq_le : q ≤ hammingNorm w :=
            Nat.le_of_mul_le_mul_right (le_trans hq_mul hsum_ge) hqm_pos
          have hu_eq : (k - 1) / (q - 1) = n := by
            dsimp only [q] at *
            have hge : n * (Fintype.card F - 1) ≤ k - 1 := by omega
            have hlt : k - 1 < (n + 1) * (Fintype.card F - 1) := by omega
            have h1 : n ≤ (k - 1) / (Fintype.card F - 1) :=
              (Nat.le_div_iff_mul_le (by omega)).mpr hge
            have h2 : (k - 1) / (Fintype.card F - 1) < n + 1 :=
              Nat.div_lt_of_lt_mul (by rwa [mul_comm])
            omega
          rw [show n + 1 - 1 - (k - 1) / (q - 1) = 0 by omega, pow_zero, mul_one]
          exact le_trans (Nat.sub_le q _) hq_le

/-- Exact minimum Hamming distance of canonical `ProjectiveReedMuller.code F n k`
(Sørensen 1991, Theorem 1): for `1 ≤ n` (`PG(n, F)`) and `1 ≤ k ≤ n * (q - 1)` with
`q = Fintype.card F`, writing `k - 1 = u * (q - 1) + v` with `0 ≤ v < q - 1`,
`hammingMinDist (code F n k) = (q - v) * q ^ (n - 1 - u)`. -/
theorem hammingMinDist_code (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}
    [Fintype (Projectivization F (Fin (n + 1) → F))]
    (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n * (Fintype.card F - 1)) :
    (code F n k : Set (Projectivization F (Fin (n + 1) → F) → F)).hammingMinDist =
      (Fintype.card F - (k - 1) % (Fintype.card F - 1)) *
        Fintype.card F ^ (n - 1 - (k - 1) / (Fintype.card F - 1)) := by
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  let u := (k - 1) / (q - 1)
  let v := (k - 1) % (q - 1)
  have hdivmod : u * (q - 1) + v = k - 1 := by
    simpa [u, v, mul_comm] using Nat.div_add_mod (k - 1) (q - 1)
  have hv_lt : v < q - 1 := Nat.mod_lt _ (by omega)
  have hu_le : u ≤ n - 1 := by
    dsimp only [q, u] at *
    have hlt : k - 1 < n * (Fintype.card F - 1) := by omega
    have hdiv := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    omega
  obtain ⟨S, _, hS_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset F))
    (n := v) (by simp; omega)
  let x0 : Fin (n + 1) := ⟨0, by omega⟩
  let xsucc : Fin u → Fin (n + 1) := fun i ↦ ⟨i.val + 1, by omega⟩
  let xu1 : Fin (n + 1) := ⟨u + 1, by omega⟩
  let P₁ : MvPolynomial (Fin (n + 1)) F :=
    ∏ i ∈ (Finset.univ : Finset (Fin u)),
      (MvPolynomial.X x0 ^ (q - 1) - MvPolynomial.X (xsucc i) ^ (q - 1))
  let P₂ : MvPolynomial (Fin (n + 1)) F := MvPolynomial.X x0
  let P₃ : MvPolynomial (Fin (n + 1)) F :=
    ∏ c ∈ S, (MvPolynomial.X xu1 - MvPolynomial.C c * MvPolynomial.X x0)
  let P : MvPolynomial (Fin (n + 1)) F := P₁ * P₂ * P₃
  have hP₁ : P₁.IsHomogeneous (u * (q - 1)) := by
    have hx0p :
        (MvPolynomial.X x0 ^ (q - 1) : MvPolynomial (Fin (n + 1)) F).IsHomogeneous (q - 1) := by
      simpa using (MvPolynomial.isHomogeneous_X F x0).pow (q - 1)
    have hprod := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin u))
      (fun i : Fin u ↦ MvPolynomial.X x0 ^ (q - 1) - MvPolynomial.X (xsucc i) ^ (q - 1))
      (fun _ ↦ q - 1)
      (fun i _ ↦ hx0p.sub
        (by simpa using (MvPolynomial.isHomogeneous_X F (xsucc i)).pow (q - 1)))
    simpa [P₁, Finset.sum_const] using hprod
  have hP₂ : P₂.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X F x0
  have hP₃ : P₃.IsHomogeneous v := by
    have hprod := MvPolynomial.IsHomogeneous.prod S
      (fun c : F ↦ MvPolynomial.X xu1 - MvPolynomial.C c * MvPolynomial.X x0)
      (fun _ ↦ 1)
      (fun c _ ↦ (MvPolynomial.isHomogeneous_X F xu1).sub
        (MvPolynomial.isHomogeneous_C_mul_X c x0))
    simpa [P₃, hS_card] using hprod
  have hP : P.IsHomogeneous k := by
    have hdeg : u * (q - 1) + 1 + v = k := by omega
    rw [← hdeg]
    exact (hP₁.mul hP₂).mul hP₃
  let w : Projectivization F (Fin (n + 1) → F) → F := fun p ↦ MvPolynomial.eval (stdRep p) P
  have hw_mem : w ∈ code F n k := eval_mem_code_of_isHomogeneous F hP
  have heval_P (x : Fin (n + 1) → F) :
      MvPolynomial.eval x P ≠ 0 ↔
        x x0 ≠ 0 ∧ (∀ i : Fin u, x (xsucc i) = 0) ∧ x xu1 * (x x0)⁻¹ ∉ S := by
    simp only [P, P₁, P₂, P₃, map_mul, map_prod, map_sub, map_pow, MvPolynomial.eval_X,
      MvPolynomial.eval_C]
    rw [mul_ne_zero_iff, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff]
    simp only [Finset.mem_univ, true_implies, sub_ne_zero]
    constructor
    · rintro ⟨⟨h1, hx0⟩, h3⟩
      refine ⟨hx0, fun i ↦ ?_, fun hmem ↦ ?_⟩
      · by_contra hxi
        exact h1 i ((FiniteField.pow_card_sub_one_eq_one (x x0) hx0).trans
          (FiniteField.pow_card_sub_one_eq_one (x (xsucc i)) hxi).symm)
      · apply h3 _ hmem
        rw [mul_assoc, inv_mul_cancel₀ hx0, mul_one]
    · rintro ⟨hx0, hi0, hnotS⟩
      refine ⟨⟨fun i ↦ ?_, hx0⟩, fun c hc heq ↦ hnotS ?_⟩
      · rw [FiniteField.pow_card_sub_one_eq_one (x x0) hx0, hi0 i, zero_pow (by omega)]
        exact one_ne_zero
      · have hc_eq : x xu1 * (x x0)⁻¹ = c := by
          rw [heq, mul_assoc, mul_inv_cancel₀ hx0, mul_one]
        rwa [hc_eq]
  let T_dom := (Sᶜ : Finset F) ×ˢ (Finset.univ : Finset (Fin (n - 1 - u) → F))
  let toVec : F × (Fin (n - 1 - u) → F) → (Fin (n + 1) → F) := fun ⟨a, y⟩ j ↦
    if h0 : j.val = 0 then 1 else if hle : j.val ≤ u then 0 else if h1 : j.val = u + 1 then a else
      y ⟨j.val - (u + 2), by omega⟩
  have htoVec_x0 (xy : F × (Fin (n - 1 - u) → F)) : toVec xy x0 = 1 := by
    simp [toVec, x0]
  have htoVec_xsucc (xy : F × (Fin (n - 1 - u) → F)) (i : Fin u) :
      toVec xy (xsucc i) = 0 := by
    dsimp only [toVec, xsucc]
    rw [dite_eq_right (Nat.succ_ne_zero i.val), dite_eq_left (Nat.succ_le_of_lt i.isLt)]
  have htoVec_xu1 (xy : F × (Fin (n - 1 - u) → F)) : toVec xy xu1 = xy.1 := by
    dsimp only [toVec, xu1]
    rw [dite_eq_right (Nat.succ_ne_zero u), dite_eq_right (by omega), dite_eq_left rfl]
  have htoVec_tail (xy : F × (Fin (n - 1 - u) → F)) (j : Fin (n - 1 - u)) :
      toVec xy ⟨j.val + (u + 2), by omega⟩ = xy.2 j := by
    dsimp only [toVec]
    rw [dite_eq_right (Nat.ne_of_gt (Nat.add_pos_right j.val (Nat.succ_pos (u + 1)))),
      dite_eq_right (by omega), dite_eq_right (by omega)]
    exact congrArg xy.2 (Fin.ext (by dsimp; omega))
  have htoVec_ne (p : F × (Fin (n - 1 - u) → F)) : toVec p ≠ 0 := fun h0 ↦
    one_ne_zero (α := F) ((htoVec_x0 p).symm.trans (congrFun h0 x0))
  have hwt : hammingNorm w = (q - v) * q ^ (n - 1 - u) := by
    have hcard_T : #T_dom = (q - v) * q ^ (n - 1 - u) := by
      simp [T_dom, Finset.card_product, Finset.card_compl, hS_card, q]
    rw [← hcard_T, hammingNorm]
    refine (Finset.card_bij (fun xy _ ↦ Projectivization.mk F (toVec xy) (htoVec_ne xy))
      (fun xy hxy ↦ ?_) (fun xy₁ _ xy₂ _ heq ↦ ?_) (fun p hp ↦ ?_)).symm
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨c₀, hc₀⟩ := exists_smul_eq_mk_stdRep (toVec xy) (htoVec_ne xy)
      dsimp only [w]
      rw [← hc₀, hP.eval_smul]
      refine mul_ne_zero (pow_ne_zero k c₀.ne_zero) ?_
      rw [heval_P]
      have ha : xy.1 ∉ S := by simpa [T_dom] using (Finset.mem_product.mp hxy).1
      refine ⟨by rw [htoVec_x0]; exact one_ne_zero, htoVec_xsucc xy, ?_⟩
      rwa [htoVec_xu1, htoVec_x0, inv_one, mul_one]
    · obtain ⟨c₀, hc₀⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp heq
      have hc1 : (c₀ : F) = 1 := by
        have h0 := congrFun hc₀ x0
        simpa [Units.smul_def, htoVec_x0] using h0
      have ha_eq : xy₁.1 = xy₂.1 := by
        have h1 := (congrFun hc₀ xu1).symm
        simpa [Units.smul_def, htoVec_xu1, hc1] using h1
      have hy_eq : xy₁.2 = xy₂.2 := by
        ext j
        have hj := (congrFun hc₀ ⟨j.val + (u + 2), by omega⟩).symm
        simpa [Units.smul_def, htoVec_tail, hc1] using hj
      exact Prod.ext ha_eq hy_eq
    · have hne : MvPolynomial.eval (stdRep p) P ≠ 0 := by
        simpa [w] using (Finset.mem_filter.mp hp).2
      rw [heval_P] at hne
      obtain ⟨hx0, hi0, hnotS⟩ := hne
      let a : F := stdRep p xu1 * (stdRep p x0)⁻¹
      let y : Fin (n - 1 - u) → F :=
        fun j ↦ stdRep p ⟨j.val + (u + 2), by omega⟩ * (stdRep p x0)⁻¹
      refine ⟨(a, y), Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hnotS, Finset.mem_univ _⟩, ?_⟩
      rw [← mk_stdRep p, Projectivization.mk_eq_mk_iff]
      refine ⟨(Units.mk0 (stdRep p x0) hx0)⁻¹, ?_⟩
      ext j
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val,
        Units.val_mk0, toVec]
      split_ifs with h0 hle h1
      · have hj : j = x0 := Fin.ext h0
        rw [hj, inv_mul_cancel₀ hx0]
      · have hj : j = xsucc ⟨j.val - 1, by omega⟩ := Fin.ext (by dsimp [xsucc]; omega)
        rw [hj, hi0 ⟨j.val - 1, by omega⟩, mul_zero]
      · have hj : j = xu1 := Fin.ext h1
        rw [hj]
        dsimp only [a]
        exact mul_comm _ _
      · have hj : j = ⟨(j.val - (u + 2)) + (u + 2), by omega⟩ := Fin.ext (by dsimp; omega)
        conv_lhs => rw [hj]
        dsimp only [y]
        exact mul_comm _ _
  have hw0 : w ≠ 0 := fun h0 ↦ by
    rw [h0, hammingNorm_zero] at hwt
    have hpos : 0 < (q - v) * q ^ (n - 1 - u) :=
      Nat.mul_pos (by omega) (pow_pos (by omega) _)
    omega
  have hne_bot : (code F n k).toAddSubgroup ≠ ⊥ := fun hbot ↦ hw0 (by
    have hmem : w ∈ (⊥ : AddSubgroup (Projectivization F (Fin (n + 1) → F) → F)) := hbot ▸ hw_mem
    simpa using hmem)
  apply le_antisymm
  · rw [← hwt]
    exact Set.hammingMinDist_le_hammingNorm (code F n k).zero_mem hw_mem hw0
  · exact (Set.le_hammingMinDist_iff_hammingNorm hne_bot).mpr fun x hx hx0 ↦
      lower_bound hn hk1 hk2 hx hx0

/-- Exact minimum Hamming distance of `codeWith F n k rep` under any valid representative family
`rep`. -/
theorem hammingMinDist_codeWith (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}
    [Fintype (Projectivization F (Fin (n + 1) → F))]
    {rep : Projectivization F (Fin (n + 1) → F) → (Fin (n + 1) → F)}
    (hrep : ∀ P : Projectivization F (Fin (n + 1) → F),
      ∃ hr : rep P ≠ 0, Projectivization.mk F (rep P) hr = P)
    (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n * (Fintype.card F - 1)) :
    (codeWith F n k rep : Set (Projectivization F (Fin (n + 1) → F) → F)).hammingMinDist =
      (Fintype.card F - (k - 1) % (Fintype.card F - 1)) *
        Fintype.card F ^ (n - 1 - (k - 1) / (Fintype.card F - 1)) := by
  rw [← (codeWith_isMonomialEquivalent_code hrep).hammingMinDist_eq]
  exact hammingMinDist_code F hn hk1 hk2

end MinimumDistance

/-! ### 2. Concrete ternary non-vacuity witness on $\mathrm{PG}(2, \mathbb{F}_3)$ -/

section ConcreteWitnesses

/-- Concrete ternary minimum-distance witness on $\mathrm{PG}(2, \mathbb{F}_3)$:
the codes `code (ZMod 3) 2 k` for `k = 1, 2, 3, 4` have minimum Hamming distances
`9, 6, 3, 2`. -/
theorem hammingMinDist_code_zmod_three_two :
    ∃ _ : Fintype (Projectivization (ZMod 3) (Fin 3 → ZMod 3)),
      (code (ZMod 3) 2 1 :
        Set (Projectivization (ZMod 3) (Fin 3 → ZMod 3) → ZMod 3)).hammingMinDist = 9 ∧
      (code (ZMod 3) 2 2 :
        Set (Projectivization (ZMod 3) (Fin 3 → ZMod 3) → ZMod 3)).hammingMinDist = 6 ∧
      (code (ZMod 3) 2 3 :
        Set (Projectivization (ZMod 3) (Fin 3 → ZMod 3) → ZMod 3)).hammingMinDist = 3 ∧
      (code (ZMod 3) 2 4 :
        Set (Projectivization (ZMod 3) (Fin 3 → ZMod 3) → ZMod 3)).hammingMinDist = 2 := by
  let _ : Fintype (Projectivization (ZMod 3) (Fin 3 → ZMod 3)) := Fintype.ofFinite _
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [hammingMinDist_code (ZMod 3) (k := 1) (by decide) (by decide) (by decide), ZMod.card]
    decide
  · rw [hammingMinDist_code (ZMod 3) (k := 2) (by decide) (by decide) (by decide), ZMod.card]
    decide
  · rw [hammingMinDist_code (ZMod 3) (k := 3) (by decide) (by decide) (by decide), ZMod.card]
    decide
  · rw [hammingMinDist_code (ZMod 3) (k := 4) (by decide) (by decide) (by decide), ZMod.card]
    decide

end ConcreteWitnesses

end ProjectiveReedMuller
