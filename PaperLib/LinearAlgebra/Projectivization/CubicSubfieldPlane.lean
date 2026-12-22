module

public import PaperLib.LinearAlgebra.LinearSet.Evasive
public import PaperLib.LinearAlgebra.LinearSet.Scattered

import PaperLib.FieldTheory.Finite.SubfieldLattice
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import PaperLib.LinearAlgebra.LinearSet.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Cubic-Subfield Counting for Scattered Planes of Degree $m \equiv 1 \pmod{3}$

Let $E / F$ be a finite field extension of degree $m = [E : F] \ge 4$ with $m \equiv 1 \pmod{3}$.
Embedding $E^3$ into a degree-$3$ field extension $M / E$ and using the unique degree-$3$
intermediate field $K_3 \le M$ over $F$ (which satisfies $K_3 \cap E = F$ since
$\gcd(3, m) = 1$), we prove unconditionally via an exact Grassmannian union bound over
$s$-dimensional $K_3$-subspaces of $M$ (where $s = (m + 2) / 3$) that there exists a
$1$-scattered $(m + 2)$-dimensional $F$-subspace of $E^3$.

All results are proved under standard Lean axioms.

## Main definitions

None.

## Main results

* `PaperLib.Projectivization.exists_isScatteredLinearSet_of_cubicSubfield`: for a tower of
  finite fields $F \subseteq E \subseteq M$ with $[E : F] \ge 4$, $[E : F] \equiv 1 \pmod{3}$,
  and $[M : E] = 3$, there exists a scattered $F$-subspace $U \le M$ over $E$ of
  $F$-dimension $[E : F] + 2$.
* `PaperLib.Projectivization.exists_isHScattered_one_finrank_add_two_of_mod_three_eq_one`: for
  any finite field extension $E / F$ with $[E : F] \ge 4$ and $[E : F] \equiv 1 \pmod{3}$,
  there exists a $1$-scattered $([E : F] + 2)$-dimensional $F$-subspace of $E^3$.

## References

* G. N. Alfarano, M. Borello, A. Neri, A. Ravagnani, *Linear cutting blocking sets and minimal
  codes in the rank metric*, J. Combin. Theory Ser. A **192** (2022), 105658,
  doi:10.1016/j.jcta.2022.105658.
* A. Blokhuis, M. Lavrauw, *Scattered spaces with respect to a spread in $\mathrm{PG}(n, q)$*,
  Geom. Dedicata **81** (2000), 15–31, doi:10.1023/A:1005283806897.
* Yang Xu, Haibin Kan, Guangyue Han, *$r$-Minimal Codes with Respect to Rank Metric*,
  arXiv:2408.15592 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Projectivization

/-! ### 1. Gaussian Binomial Identities and Elementary Power Bounds -/

private lemma qBinom_succ_succ_mul_pow_sub_one {q n k : ℕ} (hq : 1 ≤ q) (hkn : k ≤ n) :
    qBinom q (n + 1) (k + 1) * (q ^ (k + 1) - 1) = qBinom q n k * (q ^ (n + 1) - 1) := by
  rw [qBinom_succ_succ, add_mul, mul_assoc, qBinom_mul_pow_sub_one,
    ← mul_assoc, mul_comm (q ^ (k + 1)), mul_assoc, ← mul_add]
  congr 1
  have h1 : 1 ≤ q ^ (k + 1) := Nat.one_le_pow _ _ hq
  have hle : q ^ (k + 1) ≤ q ^ (n + 1) := Nat.pow_le_pow_right hq (by omega)
  have hmul : q ^ (k + 1) * q ^ (n - k) = q ^ (n + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [Nat.mul_sub_left_distrib, mul_one, hmul]
  omega

private lemma qBinom_two_step_mul {q m s : ℕ} (hq : 1 ≤ q) (hs2 : 2 ≤ s) (hsm : s ≤ m) :
    qBinom q m s * ((q ^ s - 1) * (q ^ (s - 1) - 1)) =
      qBinom q (m - 2) (s - 2) * ((q ^ m - 1) * (q ^ (m - 1) - 1)) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (le_trans hs2 hsm)
  obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs2
  have hs'm' : s' ≤ m' := by omega
  have hstep1 : qBinom q (m' + 2) (s' + 2) * (q ^ (s' + 2) - 1) =
      qBinom q (m' + 1) (s' + 1) * (q ^ (m' + 2) - 1) :=
    qBinom_succ_succ_mul_pow_sub_one hq (by omega)
  have hstep2 : qBinom q (m' + 1) (s' + 1) * (q ^ (s' + 1) - 1) =
      qBinom q m' s' * (q ^ (m' + 1) - 1) :=
    qBinom_succ_succ_mul_pow_sub_one hq hs'm'
  have hsub_s : s' + 2 - 1 = s' + 1 := by omega
  have hsub_m : m' + 2 - 1 = m' + 1 := by omega
  have hsub_s2 : s' + 2 - 2 = s' := by omega
  have hsub_m2 : m' + 2 - 2 = m' := by omega
  rw [hsub_s, hsub_m, hsub_s2, hsub_m2]
  calc
    qBinom q (m' + 2) (s' + 2) * ((q ^ (s' + 2) - 1) * (q ^ (s' + 1) - 1))
        = (qBinom q (m' + 2) (s' + 2) * (q ^ (s' + 2) - 1)) * (q ^ (s' + 1) - 1) := by
          rw [mul_assoc]
    _ = (qBinom q (m' + 1) (s' + 1) * (q ^ (m' + 2) - 1)) * (q ^ (s' + 1) - 1) := by
          rw [hstep1]
    _ = (qBinom q (m' + 1) (s' + 1) * (q ^ (s' + 1) - 1)) * (q ^ (m' + 2) - 1) := by
          rw [mul_assoc, mul_comm (q ^ (m' + 2) - 1), ← mul_assoc]
    _ = (qBinom q m' s' * (q ^ (m' + 1) - 1)) * (q ^ (m' + 2) - 1) := by
          rw [hstep2]
    _ = qBinom q m' s' * ((q ^ (m' + 2) - 1) * (q ^ (m' + 1) - 1)) := by
          rw [mul_assoc, mul_comm (q ^ (m' + 1) - 1)]

private lemma elementary_power_ineq {q m : ℕ} (hq : 2 ≤ q) (hm4 : 4 ≤ m) :
    (q ^ (m - 1) - 1) * (q ^ (m + 2) - 1) * (q ^ (m - 1) - 1) <
      (q ^ 2 - 1) * (q ^ 3 - 1) * (q ^ (3 * m - 3) - 1) := by
  have hlhs : (q ^ (m - 1) - 1) * (q ^ (m + 2) - 1) * (q ^ (m - 1) - 1) ≤ q ^ (3 * m) := by
    calc
      (q ^ (m - 1) - 1) * (q ^ (m + 2) - 1) * (q ^ (m - 1) - 1)
          ≤ q ^ (m - 1) * q ^ (m + 2) * q ^ (m - 1) := by
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
              (Nat.sub_le _ _)
      _ = q ^ ((m - 1) + (m + 2) + (m - 1)) := by rw [← pow_add, ← pow_add]
      _ = q ^ (3 * m) := by congr 1; omega
  have hq2 : 4 ≤ q ^ 2 := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
  have hq3 : 8 ≤ q ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
  have hfactor : 2 * q ^ 3 ≤ (q ^ 2 - 1) * (q ^ 3 - 1) := by
    have h3 : 3 ≤ q ^ 2 - 1 := by omega
    calc
      2 * q ^ 3 ≤ 3 * (q ^ 3 - 1) := by omega
      _ ≤ (q ^ 2 - 1) * (q ^ 3 - 1) := Nat.mul_le_mul_right _ h3
  have hpow9 : 512 ≤ q ^ (3 * m - 3) := by
    calc
      512 = 2 ^ 9 := by norm_num
      _ ≤ 2 ^ (3 * m - 3) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ q ^ (3 * m - 3) := Nat.pow_le_pow_left hq _
  have hlt_inner : q ^ (3 * m - 3) < 2 * (q ^ (3 * m - 3) - 1) := by omega
  have hq3_pos : 0 < q ^ 3 := by omega
  have hsplit : q ^ (3 * m) = q ^ 3 * q ^ (3 * m - 3) := by
    rw [← pow_add]
    congr 1
    omega
  have hrhs : q ^ (3 * m) < (q ^ 2 - 1) * (q ^ 3 - 1) * (q ^ (3 * m - 3) - 1) := by
    calc
      q ^ (3 * m) = q ^ 3 * q ^ (3 * m - 3) := hsplit
      _ < q ^ 3 * (2 * (q ^ (3 * m - 3) - 1)) := Nat.mul_lt_mul_of_pos_left hlt_inner hq3_pos
      _ = (2 * q ^ 3) * (q ^ (3 * m - 3) - 1) := by rw [← mul_assoc, mul_comm (q ^ 3) 2]
      _ ≤ (q ^ 2 - 1) * (q ^ 3 - 1) * (q ^ (3 * m - 3) - 1) := Nat.mul_le_mul_right _ hfactor
  exact lt_of_le_of_lt hlhs hrhs

private lemma card_bad_mul_qBinom_lt {q m s B : ℕ} (hq : 2 ≤ q) (hm4 : 4 ≤ m)
    (hms : 3 * s = m + 2)
    (hB : B * ((q ^ 2 - 1) * (q ^ 3 - 1)) ≤ (q ^ (3 * m) - 1) * (q ^ (m - 1) - 1)) :
    B * qBinom (q ^ 3) (m - 2) (s - 2) < qBinom (q ^ 3) m s := by
  set Q := q ^ 3 with hQ_def
  have hQ1 : 1 ≤ Q := Nat.one_le_pow 3 q (by omega)
  have hQ2 : 2 ≤ Q := by
    calc 2 ≤ 2 ^ 3 := by norm_num
      _ ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
  have hs2 : 2 ≤ s := by omega
  have hsm : s ≤ m := by omega
  have hQs : Q ^ s = q ^ (m + 2) := by rw [hQ_def, ← pow_mul, hms]
  have hQs1 : Q ^ (s - 1) = q ^ (m - 1) := by
    rw [hQ_def, ← pow_mul]
    congr 1
    omega
  have hQm : Q ^ m = q ^ (3 * m) := by rw [hQ_def, ← pow_mul]
  have hQm1 : Q ^ (m - 1) = q ^ (3 * m - 3) := by
    rw [hQ_def, ← pow_mul]
    congr 1
    omega
  have hQm_pos : 0 < Q ^ m - 1 := by
    have : 2 ≤ Q ^ m := by
      calc 2 ≤ Q := hQ2
        _ = Q ^ 1 := (pow_one Q).symm
        _ ≤ Q ^ m := Nat.pow_le_pow_right hQ1 (by omega)
    omega
  have hB_lt : B * ((Q ^ s - 1) * (Q ^ (s - 1) - 1)) < (Q ^ m - 1) * (Q ^ (m - 1) - 1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := (q ^ 2 - 1) * (q ^ 3 - 1))
    calc
      B * ((Q ^ s - 1) * (Q ^ (s - 1) - 1)) * ((q ^ 2 - 1) * (q ^ 3 - 1))
          = (B * ((q ^ 2 - 1) * (q ^ 3 - 1))) * ((q ^ (m + 2) - 1) * (q ^ (m - 1) - 1)) := by
            rw [hQs, hQs1, mul_assoc B, mul_comm ((q ^ (m + 2) - 1) * (q ^ (m - 1) - 1)),
              ← mul_assoc]
      _ ≤ ((q ^ (3 * m) - 1) * (q ^ (m - 1) - 1)) *
            ((q ^ (m + 2) - 1) * (q ^ (m - 1) - 1)) :=
          Nat.mul_le_mul_right _ hB
      _ = (Q ^ m - 1) * ((q ^ (m - 1) - 1) * (q ^ (m + 2) - 1) * (q ^ (m - 1) - 1)) := by
            rw [hQm, mul_assoc, ← mul_assoc (q ^ (m - 1) - 1)]
      _ < (Q ^ m - 1) * ((q ^ 2 - 1) * (q ^ 3 - 1) * (q ^ (3 * m - 3) - 1)) :=
          Nat.mul_lt_mul_of_pos_left (elementary_power_ineq hq hm4) hQm_pos
      _ = (Q ^ m - 1) * (Q ^ (m - 1) - 1) * ((q ^ 2 - 1) * (q ^ 3 - 1)) := by
            rw [hQm1, mul_comm ((q ^ 2 - 1) * (q ^ 3 - 1)), ← mul_assoc]
  have hqb_pos : 0 < qBinom Q (m - 2) (s - 2) := Nat.qBinom_pos Q (by omega)
  apply Nat.lt_of_mul_lt_mul_right (a := (Q ^ s - 1) * (Q ^ (s - 1) - 1))
  calc
    B * qBinom Q (m - 2) (s - 2) * ((Q ^ s - 1) * (Q ^ (s - 1) - 1))
        = qBinom Q (m - 2) (s - 2) * (B * ((Q ^ s - 1) * (Q ^ (s - 1) - 1))) := by
          rw [mul_comm B, mul_assoc]
    _ < qBinom Q (m - 2) (s - 2) * ((Q ^ m - 1) * (Q ^ (m - 1) - 1)) :=
        Nat.mul_lt_mul_of_pos_left hB_lt hqb_pos
    _ = qBinom Q m s * ((Q ^ s - 1) * (Q ^ (s - 1) - 1)) :=
        (qBinom_two_step_mul hQ1 hs2 hsm).symm

/-! ### 2. Linear Disjointness and Cubic-Subfield Spanning Dimension -/

private lemma mem_range_algebraMap_of_mem_frobeniusPow_three {F E M : Type*}
    [Field F] [Field E] [Field M] [Algebra F E] [Algebra E M] [Algebra F M]
    [IsScalarTower F E M] [Finite F] [Finite M]
    (hm_mod : Module.finrank F E % 3 = 1) (hME : Module.finrank E M = 3)
    {e : E} (he : algebraMap E M e ∈ IntermediateField.frobeniusPow F M 3) :
    ∃ a : F, algebraMap F E a = e := by
  have : Finite E := Finite.of_injective (algebraMap E M) (algebraMap E M).injective
  let E_sub : IntermediateField F M := (IsScalarTower.toAlgHom F E M).fieldRange
  have hE_finrank : Module.finrank F E_sub = Module.finrank F E :=
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom F E M)).toLinearEquiv.finrank_eq.symm
  have hM_finrank : Module.finrank F M = Module.finrank F E * 3 := by
    rw [← Module.finrank_mul_finrank F E M, hME]
  have hK3_finrank : Module.finrank F (IntermediateField.frobeniusPow F M 3) = 3 :=
    IntermediateField.finrank_frobeniusPow_of_dvd (K := F) (L := M)
      ⟨Module.finrank F E, by rw [hM_finrank, mul_comm]⟩
  have hinf_finrank :
      Module.finrank F ↥(IntermediateField.frobeniusPow F M 3 ⊓ E_sub) = 1 := by
    rw [IntermediateField.finrank_inf_eq_gcd, hK3_finrank, hE_finrank,
      Nat.gcd_rec, hm_mod, Nat.gcd_one_left]
  have hinf_eq_bot : IntermediateField.frobeniusPow F M 3 ⊓ E_sub = ⊥ := by
    rw [IntermediateField.eq_iff_finrank_eq, hinf_finrank, IntermediateField.finrank_bot]
  have hmem_inf : algebraMap E M e ∈ IntermediateField.frobeniusPow F M 3 ⊓ E_sub :=
    ⟨he, ⟨e, rfl⟩⟩
  rw [hinf_eq_bot, IntermediateField.mem_bot] at hmem_inf
  obtain ⟨a, ha⟩ := hmem_inf
  refine ⟨a, (algebraMap E M).injective ?_⟩
  rw [← IsScalarTower.algebraMap_apply F E M, ha]

private lemma finrank_span_frobeniusPow_eq_two {F E M : Type*}
    [Field F] [Field E] [Field M] [Algebra F E] [Algebra E M] [Algebra F M]
    [IsScalarTower F E M] [Finite F] [Finite M]
    (hm_mod : Module.finrank F E % 3 = 1) (hME : Module.finrank E M = 3)
    {L : Submodule E M} (hL : Module.finrank E L = 1)
    {W : Submodule F M} (hWL : W ≤ L.restrictScalars F) (hW : Module.finrank F W = 2) :
    Module.finrank (IntermediateField.frobeniusPow F M 3)
      (Submodule.span (IntermediateField.frobeniusPow F M 3) (W : Set M)) = 2 := by
  set K₃ := IntermediateField.frobeniusPow F M 3
  have : Finite E := Finite.of_injective (algebraMap E M) (algebraMap E M).injective
  have : Module.Finite F W := Module.Finite.of_finite
  let b : Module.Basis (Fin 2) F W := Module.finBasisOfFinrankEq F W hW
  let f : Fin 2 → M := fun i ↦ (b i : M)
  have hspan : Submodule.span K₃ (W : Set M) = Submodule.span K₃ (Set.range f) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro w hw
      have hrepr : w = ∑ i : Fin 2, b.repr ⟨w, hw⟩ i • f i := by
        have h := congr_arg Subtype.val (b.sum_repr ⟨w, hw⟩).symm
        simp only [Submodule.coe_sum, SetLike.val_smul] at h
        exact h
      rw [hrepr]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      have hmem : f i ∈ Submodule.span K₃ (Set.range f) :=
        Submodule.subset_span ⟨i, rfl⟩
      have hsmul : b.repr ⟨w, hw⟩ i • f i =
          (algebraMap F K₃ (b.repr ⟨w, hw⟩ i)) • f i := by
        rw [algebraMap_smul]
      rw [hsmul]
      exact Submodule.smul_mem _ _ hmem
    · refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      exact (b i).property
  have hf0_ne : f 0 ≠ 0 := by
    intro h0
    exact b.ne_zero 0 (Subtype.ext h0)
  have hf0_mem : f 0 ∈ L := hWL (b 0).property
  have hL_eq : E ∙ f 0 = L := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hf0_mem
    · rw [finrank_span_singleton hf0_ne, hL]
  have hf1_mem : f 1 ∈ E ∙ f 0 := hL_eq.symm ▸ hWL (b 1).property
  obtain ⟨e, he⟩ := Submodule.mem_span_singleton.mp hf1_mem
  have he_not_F : ¬ ∃ a : F, algebraMap F E a = e := by
    rintro ⟨a, rfl⟩
    have hrel : a • b 0 = b 1 := by
      apply Subtype.ext
      change a • f 0 = f 1
      rw [← he, algebraMap_smul]
    have h01 : (0 : F) = 1 := by
      have h := congr_arg (fun x ↦ b.repr x 1) hrel
      simp [b.repr_self] at h
    exact zero_ne_one h01
  have hlin : LinearIndependent K₃ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    have hc' : ((c 0 : M) + (c 1 : M) * algebraMap E M e) * f 0 = 0 := by
      have h1 : c 0 • f 0 = (c 0 : M) * f 0 := rfl
      have h2 : c 1 • f 1 = (c 1 : M) * (algebraMap E M e * f 0) := by
        change (c 1 : M) * f 1 = _
        rw [← he, Algebra.smul_def]
      rw [h1, h2] at hc
      calc
        ((c 0 : M) + (c 1 : M) * algebraMap E M e) * f 0
            = (c 0 : M) * f 0 + (c 1 : M) * (algebraMap E M e * f 0) := by ring
        _ = 0 := hc
    have hcoeff : (c 0 : M) + (c 1 : M) * algebraMap E M e = 0 :=
      (mul_eq_zero.mp hc').resolve_right hf0_ne
    have hc1 : c 1 = 0 := by
      by_contra hc1_ne
      have hc1M : (c 1 : M) ≠ 0 := by
        intro h0
        exact hc1_ne (Subtype.ext h0)
      have he_eq : algebraMap E M e = (-(c 0 / c 1) : K₃) := by
        change algebraMap E M e = -((c 0 : M) / (c 1 : M))
        field_simp [hc1M]
        linear_combination hcoeff
      have he_mem : algebraMap E M e ∈ K₃ := he_eq ▸ (-(c 0 / c 1) : K₃).property
      exact he_not_F (mem_range_algebraMap_of_mem_frobeniusPow_three hm_mod hME he_mem)
    have hc0 : c 0 = 0 := by
      rw [hc1] at hcoeff
      change (c 0 : M) + 0 * algebraMap E M e = 0 at hcoeff
      simp only [zero_mul, add_zero] at hcoeff
      exact Subtype.ext hcoeff
    exact Fin.forall_fin_two.mpr ⟨hc0, hc1⟩
  rw [hspan, finrank_span_eq_card hlin, Fintype.card_fin]

/-! ### 3. Pair Count and Fiber Bound for the Cubic-Subfield Map -/

private lemma card_pairs_mul_eq {F E M : Type*}
    [Field F] [Field E] [Field M] [Algebra F E] [Algebra E M] [Algebra F M]
    [IsScalarTower F E M] [Finite M] [Fintype (Submodule E M × Submodule F M)]
    (hME : Module.finrank E M = 3)
    [DecidablePred fun p : Submodule E M × Submodule F M ↦
      Module.finrank E p.1 = 1 ∧ p.2 ≤ p.1.restrictScalars F ∧ Module.finrank F p.2 = 2] :
    (Finset.univ.filter fun p : Submodule E M × Submodule F M ↦
      Module.finrank E p.1 = 1 ∧ p.2 ≤ p.1.restrictScalars F ∧ Module.finrank F p.2 = 2).card *
      ((Nat.card F ^ 2 - 1) * (Nat.card F - 1)) =
      (Nat.card F ^ (3 * Module.finrank F E) - 1) *
        (Nat.card F ^ (Module.finrank F E - 1) - 1) := by
  classical
  have : Finite F := Finite.of_injective (algebraMap F M) (algebraMap F M).injective
  have : Finite E := Finite.of_injective (algebraMap E M) (algebraMap E M).injective
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype M := Fintype.ofFinite M
  let _ : Fintype (Submodule E M) := Fintype.ofFinite (Submodule E M)
  let _ : Fintype (Submodule F M) := Fintype.ofFinite (Submodule F M)
  set q := Nat.card F
  set m := Module.finrank F E
  set pairs := Finset.univ.filter fun p : Submodule E M × Submodule F M ↦
    Module.finrank E p.1 = 1 ∧ p.2 ≤ p.1.restrictScalars F ∧ Module.finrank F p.2 = 2
  set lines := Finset.univ.filter fun L : Submodule E M ↦ Module.finrank E L = 1
  have hfiber : ∀ L ∈ lines,
      (pairs.filter fun p ↦ p.1 = L).card = qBinom q m 2 := by
    intro L hL
    have hLdim : Module.finrank E L = 1 := (Finset.mem_filter.mp hL).2
    have hLdimF : Module.finrank F (L.restrictScalars F) = m := by
      have h1 : Module.finrank F L = Module.finrank F E * Module.finrank E L :=
        (Module.finrank_mul_finrank F E L).symm
      rw [hLdim, mul_one] at h1
      exact h1
    have hbij : (pairs.filter fun p ↦ p.1 = L).card =
        (Finset.univ.filter fun W : Submodule F M ↦
          W ≤ L.restrictScalars F ∧ Module.finrank F W = 2).card := by
      refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, pairs] at hp ⊢
        rcases hp with ⟨⟨_, hWL, hW2⟩, rfl⟩
        exact ⟨hWL, hW2⟩
      · intro p₁ hp₁ p₂ hp₂ h2
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h2
      · intro W hW
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
        exact ⟨(L, W), by simp [pairs, hLdim, hW.1, hW.2], rfl⟩
    rw [hbij, ← Fintype.card_subtype, Fintype.card_eq_nat_card,
      Submodule.natCard_le_and_finrank_eq (L.restrictScalars F) 2, hLdimF]
  have hP_card : pairs.card = qBinom (q ^ m) 3 1 * qBinom q m 2 := by
    have hmaps : ∀ p ∈ pairs, p.1 ∈ lines := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, pairs, lines] at hp ⊢
      exact hp.1
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber,
      Finset.sum_const, smul_eq_mul]
    congr 1
    rw [← Fintype.card_subtype, Fintype.card_eq_nat_card, Submodule.natCard_finrank_eq 1, hME,
      Module.natCard_eq_pow_finrank (K := F) (V := E)]
  have hq2 : qBinom q m 2 * (q ^ 2 - 1) = qBinom q m 1 * (q ^ (m - 1) - 1) :=
    qBinom_mul_pow_sub_one q m 1
  have hq1 : qBinom q m 1 * (q - 1) = q ^ m - 1 :=
    qBinom_one_right_mul_sub_one q m
  have hq3 : qBinom (q ^ m) 3 1 * (q ^ m - 1) = q ^ (3 * m) - 1 := by
    have h := qBinom_one_right_mul_sub_one (q ^ m) 3
    rw [← pow_mul, mul_comm m 3] at h
    exact h
  calc
    pairs.card * ((q ^ 2 - 1) * (q - 1))
        = qBinom (q ^ m) 3 1 * (qBinom q m 2 * (q ^ 2 - 1) * (q - 1)) := by
          rw [hP_card]; ring
    _ = qBinom (q ^ m) 3 1 * (qBinom q m 1 * (q - 1) * (q ^ (m - 1) - 1)) := by
          rw [hq2]; ring
    _ = (qBinom (q ^ m) 3 1 * (q ^ m - 1)) * (q ^ (m - 1) - 1) := by
          rw [hq1]; ring
    _ = (q ^ (3 * m) - 1) * (q ^ (m - 1) - 1) := by
          rw [hq3]

private noncomputable def mulLeftLinearEquiv {E M : Type*}
    [Field E] [Field M] [Algebra E M] (c : M) (hc : c ≠ 0) : M ≃ₗ[E] M where
  toFun x := c * x
  map_add' _ _ := mul_add _ _ _
  map_smul' e x := by
    simp only [Algebra.smul_def, RingHom.id_apply]
    ring
  invFun x := c⁻¹ * x
  left_inv x := by simp [← mul_assoc, inv_mul_cancel₀ hc]
  right_inv x := by simp [← mul_assoc, mul_inv_cancel₀ hc]

private lemma card_image_span_frobeniusPow_mul_le {F E M : Type*}
    [Field F] [Field E] [Field M] [Algebra F E] [Algebra E M] [Algebra F M]
    [IsScalarTower F E M] [Finite F] [Finite M] [Fintype (Submodule E M × Submodule F M)]
    (hm_mod : Module.finrank F E % 3 = 1) (hME : Module.finrank E M = 3)
    [DecidablePred fun p : Submodule E M × Submodule F M ↦
      Module.finrank E p.1 = 1 ∧ p.2 ≤ p.1.restrictScalars F ∧ Module.finrank F p.2 = 2]
    [DecidableEq (Submodule (IntermediateField.frobeniusPow F M 3) M)] :
    ((Finset.univ.filter fun p : Submodule E M × Submodule F M ↦
        Module.finrank E p.1 = 1 ∧ p.2 ≤ p.1.restrictScalars F ∧ Module.finrank F p.2 = 2).image
      (fun p ↦ Submodule.span (IntermediateField.frobeniusPow F M 3) (p.2 : Set M))).card *
      ((Nat.card F ^ 2 - 1) * (Nat.card F ^ 3 - 1)) ≤
      (Nat.card F ^ (3 * Module.finrank F E) - 1) *
        (Nat.card F ^ (Module.finrank F E - 1) - 1) := by
  have : Finite E := Finite.of_injective (algebraMap E M) (algebraMap E M).injective
  set K₃ := IntermediateField.frobeniusPow F M 3
  set q := Nat.card F
  set m := Module.finrank F E
  set pairs := Finset.univ.filter fun p : Submodule E M × Submodule F M ↦
    Module.finrank E p.1 = 1 ∧ p.2 ≤ p.1.restrictScalars F ∧ Module.finrank F p.2 = 2
  set Φ : Submodule E M × Submodule F M → Submodule K₃ M :=
    fun p ↦ Submodule.span K₃ (p.2 : Set M)
  set planes := pairs.image Φ
  classical
  have : Finite K₃ := Subtype.finite
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype K₃ := Fintype.ofFinite K₃
  have hrep_spec : ∀ P ∈ planes, ∃ p ∈ pairs, Φ p = P := fun P hP ↦ Finset.mem_image.mp hP
  let rep : Submodule K₃ M → Submodule E M × Submodule F M :=
    fun P ↦ if h : P ∈ planes then (hrep_spec P h).choose else (⊥, ⊥)
  have hrep_mem : ∀ P ∈ planes, rep P ∈ pairs := fun P hP ↦ by
    simp only [rep, hP, ↓reduceDIte]
    exact (hrep_spec P hP).choose_spec.1
  have hrep_phi : ∀ P ∈ planes, Φ (rep P) = P := fun P hP ↦ by
    simp only [rep, hP, ↓reduceDIte]
    exact (hrep_spec P hP).choose_spec.2
  have hc_ne : ∀ c : K₃ˣ, ((c : K₃) : M) ≠ 0 := fun c h0 ↦
    c.ne_zero (Subtype.ext h0)
  let act : K₃ˣ → Submodule E M × Submodule F M → Submodule E M × Submodule F M :=
    fun c p ↦
      (p.1.map (mulLeftLinearEquiv (E := E) ((c : K₃) : M) (hc_ne c)).toLinearMap,
       p.2.map ((mulLeftLinearEquiv (E :=
         E) ((c : K₃) : M) (hc_ne c)).restrictScalars F).toLinearMap)
  have hact_mem : ∀ (c : K₃ˣ) {p}, p ∈ pairs → act c p ∈ pairs := by
    intro c p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pairs] at hp ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [LinearEquiv.finrank_map_eq]
      exact hp.1
    · rintro y ⟨w, hw, rfl⟩
      exact ⟨w, hp.2.1 hw, rfl⟩
    · rw [LinearEquiv.finrank_map_eq]
      exact hp.2.2
  have hact_phi : ∀ (c : K₃ˣ) (p : Submodule E M × Submodule F M), Φ (act c p) = Φ p := by
    intro c p
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro y ⟨w, hw, rfl⟩
      have hsmul : ((c : K₃) : M) * w = (c : K₃) • w := rfl
      change ((c : K₃) : M) * w ∈ Submodule.span K₃ (p.2 : Set M)
      rw [hsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hw)
    · rw [Submodule.span_le]
      intro w hw
      have hcw : ((c : K₃) : M) * w ∈ Submodule.span K₃ ((act c p).2 : Set M) :=
        Submodule.subset_span ⟨w, hw, rfl⟩
      have hinv : ((c⁻¹ : K₃ˣ) : K₃) • (((c : K₃) : M) * w) = w := by
        change (((c⁻¹ : K₃ˣ) : K₃) : M) * (((c : K₃) : M) * w) = w
        rw [← mul_assoc]
        have h1 : (((c⁻¹ : K₃ˣ) : K₃) : M) * ((c : K₃) : M) = 1 := by simp
        rw [h1, one_mul]
      rw [← hinv]
      exact Submodule.smul_mem _ _ hcw
  let ψ : K₃ˣ × Submodule K₃ M → Submodule E M × Submodule F M :=
    fun z ↦ act z.1 (rep z.2)
  have hψ_maps : ∀ z ∈ (Finset.univ : Finset K₃ˣ) ×ˢ planes, ψ z ∈ pairs := by
    intro z hz
    exact hact_mem z.1 (hrep_mem z.2 (Finset.mem_product.mp hz).2)
  have hψ_fiber : ∀ y ∈ pairs,
      (((Finset.univ : Finset K₃ˣ) ×ˢ planes).filter fun z ↦ ψ z = y).card ≤ Fintype.card Fˣ := by
    intro y _
    set S := ((Finset.univ : Finset K₃ˣ) ×ˢ planes).filter fun z ↦ ψ z = y
    by_cases hSne : S.Nonempty
    · obtain ⟨⟨c₀, P₀⟩, h0⟩ := hSne
      have h0_mem : P₀ ∈ planes := (Finset.mem_product.mp (Finset.mem_filter.mp h0).1).2
      have h0_eq : act c₀ (rep P₀) = y := (Finset.mem_filter.mp h0).2
      have hsub : S ⊆ (Finset.univ : Finset Fˣ).image
          (fun a : Fˣ ↦ (Units.map (algebraMap F K₃).toMonoidHom a * c₀, P₀)) := by
        intro ⟨c, P⟩ hmem
        have hP_mem : P ∈ planes := (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).2
        have hcp_eq : act c (rep P) = y := (Finset.mem_filter.mp hmem).2
        have hPP₀ : P = P₀ := by
          calc
            P = Φ (rep P) := (hrep_phi P hP_mem).symm
            _ = Φ (act c (rep P)) := (hact_phi c (rep P)).symm
            _ = Φ y := by rw [hcp_eq]
            _ = Φ (act c₀ (rep P₀)) := by rw [h0_eq]
            _ = Φ (rep P₀) := hact_phi c₀ (rep P₀)
            _ = P₀ := hrep_phi P₀ h0_mem
        subst hPP₀
        have hL_eq : (act c (rep P)).1 = (act c₀ (rep P)).1 := by rw [hcp_eq, h0_eq]
        have hLdim : Module.finrank E (rep P).1 = 1 :=
          (Finset.mem_filter.mp (hrep_mem P hP_mem)).2.1
        have hL_nontriv : ∃ x ∈ (rep P).1, x ≠ 0 := by
          by_contra hbot
          push Not at hbot
          have hbot' : (rep P).1 = ⊥ := (Submodule.eq_bot_iff _).mpr hbot
          rw [hbot', finrank_bot] at hLdim
          exact Nat.zero_ne_one hLdim
        obtain ⟨x, hxL, hx0⟩ := hL_nontriv
        have hspanL : E ∙ x = (rep P).1 := by
          apply Submodule.eq_of_le_of_finrank_eq
          · exact (Submodule.span_singleton_le_iff_mem _ _).mpr hxL
          · rw [finrank_span_singleton hx0, hLdim]
        have hcx_mem : ((c : K₃) : M) * x ∈ (act c₀ (rep P)).1 := by
          rw [← hL_eq]
          exact ⟨x, hxL, rfl⟩
        obtain ⟨x', hx'L, hx'eq⟩ := hcx_mem
        have hx'span : x' ∈ E ∙ x := hspanL.symm ▸ hx'L
        obtain ⟨e, he⟩ := Submodule.mem_span_singleton.mp hx'span
        have hce : ((c₀ : K₃) : M) * algebraMap E M e = ((c : K₃) : M) := by
          apply mul_right_cancel₀ hx0
          rw [mul_assoc, ← Algebra.smul_def, he]
          exact hx'eq
        have he_eq : algebraMap E M e = ((c * c₀⁻¹ : K₃ˣ) : K₃) := by
          have hc₀_ne : ((c₀ : K₃) : M) ≠ 0 := hc_ne c₀
          change algebraMap E M e = ((c : K₃) : M) * (((c₀⁻¹ : K₃ˣ) : K₃) : M)
          apply mul_left_cancel₀ hc₀_ne
          rw [hce, mul_comm ((c : K₃) : M), ← mul_assoc]
          have h1 : ((c₀ : K₃) : M) * (((c₀⁻¹ : K₃ˣ) : K₃) : M) = 1 := by simp
          rw [h1, one_mul]
        have he_mem : algebraMap E M e ∈ K₃ := he_eq ▸ ((c * c₀⁻¹ : K₃ˣ) : K₃).property
        obtain ⟨a, ha⟩ := mem_range_algebraMap_of_mem_frobeniusPow_three hm_mod hME he_mem
        have ha_ne : a ≠ 0 := by
          intro ha0
          rw [ha0, map_zero] at ha
          rw [← ha, map_zero] at he_eq
          exact (hc_ne (c * c₀⁻¹)) he_eq.symm
        refine Finset.mem_image.mpr ⟨Units.mk0 a ha_ne, Finset.mem_univ _, ?_⟩
        refine Prod.ext ?_ rfl
        apply Units.ext
        apply Subtype.ext
        change algebraMap F M a * ((c₀ : K₃) : M) = ((c : K₃) : M)
        rw [IsScalarTower.algebraMap_apply F E M, ha, mul_comm, hce]
      calc
        S.card ≤ ((Finset.univ : Finset Fˣ).image
            (fun a : Fˣ ↦ (Units.map (algebraMap F K₃).toMonoidHom a * c₀, P₀))).card :=
          Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset Fˣ).card := Finset.card_image_le
        _ = Fintype.card Fˣ := Finset.card_univ
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty]
      exact Nat.zero_le _
  have hfiber_bound : Fintype.card K₃ˣ * planes.card ≤ pairs.card * Fintype.card Fˣ := by
    calc
      Fintype.card K₃ˣ * planes.card
          = ((Finset.univ : Finset K₃ˣ) ×ˢ planes).card := by
            rw [Finset.card_product, Finset.card_univ]
      _ = ∑ y ∈ pairs, (((Finset.univ : Finset K₃ˣ) ×ˢ planes).filter fun z ↦ ψ z = y).card :=
          Finset.card_eq_sum_card_fiberwise hψ_maps
      _ ≤ ∑ _y ∈ pairs, Fintype.card Fˣ := Finset.sum_le_sum hψ_fiber
      _ = pairs.card * Fintype.card Fˣ := by rw [Finset.sum_const, smul_eq_mul]
  have hM_finrank : Module.finrank F M = m * 3 := by
    rw [← Module.finrank_mul_finrank F E M, hME]
  have hK3_card : Fintype.card K₃ˣ = q ^ 3 - 1 := by
    rw [Fintype.card_units, Fintype.card_eq_nat_card,
      IntermediateField.natCard_frobeniusPow_of_dvd (K := F) (L := M)
        ⟨m, by rw [hM_finrank, mul_comm]⟩]
  have hF_card : Fintype.card Fˣ = q - 1 := by
    rw [Fintype.card_units, Fintype.card_eq_nat_card]
  rw [hK3_card, hF_card] at hfiber_bound
  suffices h : planes.card * ((q ^ 2 - 1) * (q ^ 3 - 1)) ≤
      (q ^ (3 * m) - 1) * (q ^ (m - 1) - 1) by
    convert h
  calc
    planes.card * ((q ^ 2 - 1) * (q ^ 3 - 1))
        = (q ^ 2 - 1) * ((q ^ 3 - 1) * planes.card) := by
          rw [mul_comm planes.card, mul_assoc, mul_comm (q ^ 3 - 1) planes.card]
    _ ≤ (q ^ 2 - 1) * (pairs.card * (q - 1)) := Nat.mul_le_mul_left _ hfiber_bound
    _ = pairs.card * ((q ^ 2 - 1) * (q - 1)) := by
          rw [← mul_assoc, mul_comm (q ^ 2 - 1) pairs.card, mul_assoc]
    _ = (q ^ (3 * m) - 1) * (q ^ (m - 1) - 1) := card_pairs_mul_eq hME

/-! ### 4. Main Existence Theorems -/

/-- For a finite field tower $F \subseteq E \subseteq M$ with $[E : F] \ge 4$,
$[E : F] \equiv 1 \pmod{3}$, and $[M : E] = 3$, there exists a scattered $F$-subspace $U \le M$
over $E$ of $F$-dimension $[E : F] + 2$. -/
theorem exists_isScatteredLinearSet_of_cubicSubfield {F E M : Type*}
    [Field F] [Field E] [Field M] [Algebra F E] [Algebra E M] [Algebra F M]
    [IsScalarTower F E M] [Finite M]
    (hm4 : 4 ≤ Module.finrank F E) (hm_mod : Module.finrank F E % 3 = 1)
    (hME : Module.finrank E M = 3) :
    ∃ U : Submodule F M,
      _root_.Projectivization.IsScatteredLinearSet E U ∧
        Module.finrank F U = Module.finrank F E + 2 := by
  classical
  have : Finite F := Finite.of_injective (algebraMap F M) (algebraMap F M).injective
  have : Finite E := Finite.of_injective (algebraMap E M) (algebraMap E M).injective
  set K₃ := IntermediateField.frobeniusPow F M 3
  have : Finite K₃ := Subtype.finite
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype M := Fintype.ofFinite M
  let _ : Fintype K₃ := Fintype.ofFinite K₃
  let _ : Fintype (Submodule E M) := Fintype.ofFinite (Submodule E M)
  let _ : Fintype (Submodule F M) := Fintype.ofFinite (Submodule F M)
  let _ : Fintype (Submodule K₃ M) := Fintype.ofFinite (Submodule K₃ M)
  set q := Nat.card F
  set m := Module.finrank F E
  set s := (m + 2) / 3
  have hms : 3 * s = m + 2 := by omega
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have hM_finrank : Module.finrank F M = m * 3 := by
    rw [← Module.finrank_mul_finrank F E M, hME]
  have hK3_finrank : Module.finrank F K₃ = 3 :=
    IntermediateField.finrank_frobeniusPow_of_dvd (K := F) (L := M)
      ⟨m, by rw [hM_finrank, mul_comm]⟩
  have hMK3_finrank : Module.finrank K₃ M = m := by
    have h := Module.finrank_mul_finrank F K₃ M
    rw [hK3_finrank, hM_finrank] at h
    omega
  have hK3_card : Fintype.card K₃ = q ^ 3 := by
    rw [Fintype.card_eq_nat_card,
      IntermediateField.natCard_frobeniusPow_of_dvd (K := F) (L := M)
        ⟨m, by rw [hM_finrank, mul_comm]⟩]
  set pairs := Finset.univ.filter fun p : Submodule E M × Submodule F M ↦
    Module.finrank E p.1 = 1 ∧ p.2 ≤ p.1.restrictScalars F ∧ Module.finrank F p.2 = 2
  set planes := pairs.image fun p ↦ Submodule.span K₃ (p.2 : Set M)
  set grass := Finset.univ.filter fun U : Submodule K₃ M ↦ Module.finrank K₃ U = s
  set grassBad := planes.biUnion fun P ↦ grass.filter fun U ↦ P ≤ U
  have hG_card : grass.card = qBinom (q ^ 3) m s := by
    rw [← Fintype.card_subtype, Fintype.card_eq_nat_card, Submodule.natCard_finrank_eq s,
      ← Fintype.card_eq_nat_card, hK3_card, hMK3_finrank]
  have hP_count : ∀ P ∈ planes,
      (grass.filter fun U ↦ P ≤ U).card = qBinom (q ^ 3) (m - 2) (s - 2) := by
    intro P hP
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hP
    have hp' := (Finset.mem_filter.mp hp).2
    have hPdim : Module.finrank K₃ (Submodule.span K₃ (p.2 : Set M)) = 2 :=
      finrank_span_frobeniusPow_eq_two hm_mod hME hp'.1 hp'.2.1 hp'.2.2
    have hfilt : (grass.filter fun U ↦ Submodule.span K₃ (p.2 : Set M) ≤ U) =
        Finset.univ.filter fun U : Submodule K₃ M ↦
          Submodule.span K₃ (p.2 : Set M) ≤ U ∧ U ≤ ⊤ ∧
            Module.finrank K₃ U =
              Module.finrank K₃ (Submodule.span K₃ (p.2 : Set M)) + (s - 2) := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, grass, le_top, hPdim]
      constructor
      · rintro ⟨hUs, hPU⟩
        exact ⟨hPU, by omega⟩
      · rintro ⟨hPU, hUs⟩
        exact ⟨by omega, hPU⟩
    rw [hfilt, ← Fintype.card_subtype, Fintype.card_eq_nat_card,
      Submodule.natCard_le_and_le_and_finrank_eq (u := Submodule.span K₃ (p.2 : Set M))
      (a := ⊤) le_top (s - 2), ← Fintype.card_eq_nat_card, hK3_card, finrank_top, hMK3_finrank,
      hPdim]
  have hbad_le : grassBad.card ≤ planes.card * qBinom (q ^ 3) (m - 2) (s - 2) := by
    calc
      grassBad.card ≤ ∑ P ∈ planes, (grass.filter fun U ↦ P ≤ U).card := Finset.card_biUnion_le
      _ = ∑ _P ∈ planes, qBinom (q ^ 3) (m - 2) (s - 2) := Finset.sum_congr rfl hP_count
      _ = planes.card * qBinom (q ^ 3) (m - 2) (s - 2) := by rw [Finset.sum_const, smul_eq_mul]
  have hbad_lt : grassBad.card < grass.card := by
    rw [hG_card]
    exact lt_of_le_of_lt hbad_le
      (card_bad_mul_qBinom_lt hq2 hm4 hms (card_image_span_frobeniusPow_mul_le hm_mod hME))
  obtain ⟨U, hUG, hU_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  have hU_dimK3 : Module.finrank K₃ U = s := (Finset.mem_filter.mp hUG).2
  refine ⟨U.restrictScalars F, ?_, ?_⟩
  · rw [_root_.Projectivization.isScatteredLinearSet_iff]
    intro P
    rw [← Projectivization.mk_rep P, _root_.Projectivization.linearSetWeight_mk]
    by_contra hgt
    push Not at hgt
    have hle2 : 2 ≤ Module.finrank F ↥(((E ∙ P.rep).restrictScalars F) ⊓ U.restrictScalars F) :=
      hgt
    obtain ⟨W, hW_le, hW_dim⟩ := Submodule.exists_le_and_finrank_eq
      (((E ∙ P.rep).restrictScalars F) ⊓ U.restrictScalars F) hle2
    have hW_L : W ≤ (E ∙ P.rep).restrictScalars F := le_trans hW_le inf_le_left
    have hW_U : W ≤ U.restrictScalars F := le_trans hW_le inf_le_right
    have hp_mem : (E ∙ P.rep, W) ∈ pairs := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, pairs]
      exact ⟨finrank_span_singleton P.rep_ne_zero, hW_L, hW_dim⟩
    have hspan_mem : Submodule.span K₃ (W : Set M) ∈ planes :=
      Finset.mem_image.mpr ⟨(E ∙ P.rep, W), hp_mem, rfl⟩
    have hspan_le : Submodule.span K₃ (W : Set M) ≤ U := Submodule.span_le.mpr hW_U
    have hU_bad : U ∈ grassBad :=
      Finset.mem_biUnion.mpr ⟨Submodule.span K₃ (W : Set M), hspan_mem,
        Finset.mem_filter.mpr ⟨hUG, hspan_le⟩⟩
    exact hU_not_bad hU_bad
  · have hdim : Module.finrank F U = Module.finrank F K₃ * Module.finrank K₃ U :=
      (Module.finrank_mul_finrank F K₃ U).symm
    change Module.finrank F U = m + 2
    rw [hdim, hK3_finrank, hU_dimK3, hms]

private lemma span_eq_top_of_isScatteredLinearSet_of_finrank_eq_three {F E V : Type*}
    [Field F] [Field E] [Algebra F E] [AddCommGroup V] [Module F V] [Module E V]
    [IsScalarTower F E V] [FiniteDimensional F E] [FiniteDimensional E V]
    (hm2 : 2 ≤ Module.finrank F E) (hV : Module.finrank E V = 3)
    {U : Submodule F V} (hU : _root_.Projectivization.IsScatteredLinearSet E U)
    (hUdim : Module.finrank F U = Module.finrank F E + 2) :
    Submodule.span E (U : Set V) = ⊤ := by
  have : Module.Finite F V := Module.Finite.trans E V
  by_contra hne
  set S : Submodule E V := Submodule.span E (U : Set V)
  have hS_lt : Module.finrank E S < 3 := by
    rw [← hV]
    exact Submodule.finrank_lt hne
  let U' : Submodule F ↥S := U.comap (S.subtype.restrictScalars F)
  have hU_le : U ≤ S.restrictScalars F := fun u hu ↦ Submodule.subset_span hu
  have hU'_map : U'.map (S.subtype.restrictScalars F) = U := by
    ext x
    constructor
    · rintro ⟨⟨y, hyS⟩, hyU, rfl⟩
      exact hyU
    · intro hx
      exact ⟨⟨x, hU_le hx⟩, hx, rfl⟩
  have hU'_dim : Module.finrank F U' = Module.finrank F U := by
    rw [← hU'_map]
    exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective
      (S.subtype.restrictScalars F) S.injective_subtype U')
  have hU'_scat : _root_.Projectivization.IsScatteredLinearSet E U' := by
    rw [_root_.Projectivization.isScatteredLinearSet_iff]
    intro P
    rw [← Projectivization.mk_rep P, _root_.Projectivization.linearSetWeight_mk]
    have hv_ne : (P.rep : V) ≠ 0 := fun h0 ↦ P.rep_ne_zero (Subtype.ext h0)
    have hle : Module.finrank F ↥(((E ∙ P.rep).restrictScalars F) ⊓ U') ≤
        _root_.Projectivization.linearSetWeight E U (Projectivization.mk E (P.rep : V) hv_ne) := by
      rw [_root_.Projectivization.linearSetWeight_mk]
      let f : ↥(((E ∙ P.rep).restrictScalars F) ⊓ U') →ₗ[F]
          ↥(((E ∙ (P.rep : V)).restrictScalars F) ⊓ U) :=
        { toFun := fun x ↦ ⟨(x.val : V), by
            refine ⟨?_, x.property.2⟩
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.property.1
            exact Submodule.mem_span_singleton.mpr ⟨c, congr_arg Subtype.val hc⟩⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hf_inj : Function.Injective f := by
        intro x y hxy
        apply Subtype.ext
        apply Subtype.ext
        exact congr_arg (fun z : ↥(((E ∙ (P.rep : V)).restrictScalars F) ⊓ U) ↦ (z : V)) hxy
      exact LinearMap.finrank_le_finrank_of_injective hf_inj
    exact le_trans hle (_root_.Projectivization.isScatteredLinearSet_iff.mp hU _)
  have hBL : 2 * Module.finrank F U' ≤ Module.finrank F E * Module.finrank E ↥S :=
    _root_.Projectivization.IsScatteredLinearSet.two_mul_finrank_le hm2 hU'_scat
  rw [hU'_dim, hUdim] at hBL
  have hS_le : Module.finrank E ↥S ≤ 2 := by omega
  have hmul : Module.finrank F E * Module.finrank E ↥S ≤ Module.finrank F E * 2 :=
    Nat.mul_le_mul_left _ hS_le
  omega

/-- For any finite field extension $E / F$ of degree $m = [E : F] \ge 4$ with
$m \equiv 1 \pmod{3}$, there exists a $1$-scattered $(m + 2)$-dimensional $F$-subspace of $E^3$. -/
theorem exists_isHScattered_one_finrank_add_two_of_mod_three_eq_one (F E : Type*)
    [Field F] [Field E] [Algebra F E] [Finite E]
    (hm4 : 4 ≤ Module.finrank F E) (hm_mod : Module.finrank F E % 3 = 1) :
    ∃ U : Submodule F (Fin 3 → E),
      _root_.Projectivization.IsHScattered E 1 U ∧
        Module.finrank F U = Module.finrank F E + 2 := by
  have : Finite F := Finite.of_injective (algebraMap F E) (algebraMap F E).injective
  obtain ⟨p, hchar⟩ := CharP.exists E
  have : CharP E p := hchar
  have hp_prime : Nat.Prime p := by
    rcases CharP.char_is_prime_or_zero E p with hp | rfl
    · exact hp
    · have : CharZero E := CharP.charP_to_charZero E
      have : Infinite E := Infinite.of_injective (Nat.cast : ℕ → E) Nat.cast_injective
      exact False.elim (not_finite E)
  have : Fact p.Prime := ⟨hp_prime⟩
  let M := FiniteField.Extension E p 3
  let _ : Algebra F M := Algebra.compHom M (algebraMap F E)
  let _ : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hME : Module.finrank E M = 3 := FiniteField.finrank_extension E p 3
  obtain ⟨U, hU_scat, hU_dim⟩ :=
    exists_isScatteredLinearSet_of_cubicSubfield (F := F) (E := E) (M := M) hm4 hm_mod hME
  have hspan : Submodule.span E (U : Set M) = ⊤ :=
    span_eq_top_of_isScatteredLinearSet_of_finrank_eq_three (by omega) hME hU_scat hU_dim
  have : Module.Finite F U := Module.Finite.of_finite
  have hU_hscat : _root_.Projectivization.IsHScattered E 1 U :=
    _root_.Projectivization.isHScattered_one_iff_isScatteredLinearSet.mpr ⟨hspan, hU_scat⟩
  let e : M ≃ₗ[E] (Fin 3 → E) := (Module.finBasisOfFinrankEq E M hME).equivFun
  refine ⟨U.map (e.restrictScalars F).toLinearMap, hU_hscat.map_linearEquiv e, ?_⟩
  rw [LinearEquiv.finrank_map_eq, hU_dim]

example :
    ∃ U : Submodule (ZMod 2) (Fin 3 → GaloisField 2 4),
      _root_.Projectivization.IsHScattered (GaloisField 2 4) 1 U ∧
        Module.finrank (ZMod 2) U = 6 := by
  have hm : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 :=
    GaloisField.finrank 2 (by decide)
  obtain ⟨U, hU, hdim⟩ :=
    exists_isHScattered_one_finrank_add_two_of_mod_three_eq_one (ZMod 2) (GaloisField 2 4)
      (by omega) (by omega)
  exact ⟨U, hU, by omega⟩

end PaperLib.Projectivization
