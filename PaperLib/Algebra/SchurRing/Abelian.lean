module

public import PaperLib.Algebra.SchurRing.Defs
public import Mathlib.GroupTheory.Torsion

import Mathlib.Algebra.CharP.Lemmas

/-!
# Schur Rings over Abelian Groups and the Infinite Cyclic Group

This module develops the theory of Schur rings over abelian groups and infinite cyclic groups
over a field `F` of characteristic `0`.

## Main declarations

* `Algebra.SchurRing.isASet_zpow_image_of_frobeniusMap`: invariance of finite `A`-sets under
  injective Frobenius maps.
* `Algebra.SchurRing.frobeniusMap_prime_mem`,
  `Algebra.SchurRing.frobeniusMap_prime_mem_of_pow_eq_one`, `Algebra.SchurRing.frobeniusMap_mem`,
  `Algebra.SchurRing.frobeniusMap_mem_of_torsionFree`: the Schur--BBHMT multiplier (Frobenius)
  theorem for abelian groups in characteristic `0`.
* `Algebra.SchurRing.isASet_zpow_image_of_coprime`,
  `Algebra.SchurRing.isASet_image_zpow_of_coprime`,
  `Algebra.SchurRing.isASet_zpow_image_of_torsionFree`,
  `Algebra.SchurRing.isASet_image_zpow_of_torsionFree`: closure of finite `A`-sets under coprime
  (and nonzero torsion-free) power maps.
* `Algebra.SchurRing.isASubgroup_torsion`,
  `Algebra.SchurRing.isASubgroup_torsion_of_exponent_ne_zero`: the torsion subgroup of an abelian
  group of finite torsion exponent is an `A`-subgroup.
* `Algebra.SchurRing.schurRing_multiplicativeInt_dichotomy`,
  `Algebra.SchurRing.schurRing_infiniteCyclic_mem_dichotomy`,
  `Algebra.SchurRing.schurRing_infiniteCyclic_dichotomy`,
  `Algebra.SchurRing.basicSet_zpow_or_inv_of_infiniteCyclic`,
  `Algebra.SchurRing.basicSet_zpow_eq_singleton_of_infiniteCyclic`,
  `Algebra.SchurRing.basicSet_zpow_eq_pair_of_infiniteCyclic`,
  `Algebra.SchurRing.isASet_zpow_pair_of_infiniteCyclic`: classification of Schur rings over
  infinite cyclic groups as either discrete or symmetric.

## References

* Gang Chen, Jiawei He, Zhiman Wu, *Schur rings over free Abelian group of rank two*,
  arXiv:2402.00383 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Algebra.SchurRing

/-! ### Schur--BBHMT multiplier theorem -/

section FrobeniusGeneral

variable {F G : Type*} [Field F] [Group G]

/-- If `g ↦ g ^ m` is injective and `A` is closed under `frobeniusMap m`, then the image of any
finite `A`-set `S` under `g ↦ g ^ m` is again an `A`-set. -/
theorem isASet_zpow_image_of_frobeniusMap (A : SchurRing F G) {m : ℤ}
    (hinj : Function.Injective (fun g : G ↦ g ^ m))
    (hFrob : ∀ α ∈ A, frobeniusMap m α ∈ A) {S : Finset G} (hS : A.IsASet (S : Set G)) :
    A.IsASet ((S.map ⟨(· ^ m), hinj⟩ : Finset G) : Set G) := by
  rw [A.isASet_finset_iff_simpleQuantity_mem] at hS ⊢
  rw [← frobeniusMap_simpleQuantity_of_injective m S hinj]
  exact hFrob (simpleQuantity F S) hS

end FrobeniusGeneral

section FrobeniusAbelian

private lemma zpow_injective_of_gcd_orderOf_eq_one {G : Type*} [CommGroup G] {m : ℤ}
    (hm : m ≠ 0) (htor : ∀ g : G, IsOfFinOrder g → Int.gcd m (orderOf g) = 1) :
    Function.Injective (fun g : G ↦ g ^ m) := by
  intro a b hab
  dsimp only at hab
  have hdiv : (a / b) ^ m = 1 := by rw [div_zpow, hab, div_self']
  have hfin : IsOfFinOrder (a / b) := isOfFinOrder_iff_zpow_eq_one.mpr ⟨m, hm, hdiv⟩
  have hdvd_m : orderOf (a / b) ∣ m.natAbs :=
    Int.natCast_dvd.mp (orderOf_dvd_iff_zpow_eq_one.mpr hdiv)
  have hgcd : m.natAbs.gcd (orderOf (a / b)) = 1 := by
    simpa [Int.gcd_def] using htor (a / b) hfin
  have hdvd_one : orderOf (a / b) ∣ 1 := hgcd ▸ Nat.dvd_gcd hdvd_m dvd_rfl
  exact div_eq_one.mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd_one))

private lemma simpleQuantity_int_pow_prime_eq {G : Type*} [CommGroup G] {p : ℕ}
    (hp : Nat.Prime p) (S : Finset G) :
    ∃ β : MonoidAlgebra ℤ G,
      (simpleQuantity ℤ S) ^ p =
        (∑ g ∈ S, MonoidAlgebra.single (g ^ p) (1 : ℤ)) + p • β := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    simp [hp.ne_zero]
  | insert a s ha ih =>
    obtain ⟨β, hβ⟩ := ih
    have hs : simpleQuantity ℤ (insert a s) =
        MonoidAlgebra.single a (1 : ℤ) + simpleQuantity ℤ s := by
      rw [simpleQuantity_def, simpleQuantity_def, Finset.sum_insert ha]
    obtain ⟨r, hr⟩ :=
      exists_add_pow_prime_eq hp (MonoidAlgebra.single a (1 : ℤ)) (simpleQuantity ℤ s)
    refine ⟨β + MonoidAlgebra.single a (1 : ℤ) * simpleQuantity ℤ s * r, ?_⟩
    rw [hs, hr, hβ, Finset.sum_insert ha, MonoidAlgebra.single_pow, one_pow]
    have hnsmul : ∀ x : MonoidAlgebra ℤ G, (p : MonoidAlgebra ℤ G) * x = p • x := fun x ↦ by
      rw [nsmul_eq_mul]
    calc
      MonoidAlgebra.single (a ^ p) (1 : ℤ) +
          ((∑ g ∈ s, MonoidAlgebra.single (g ^ p) (1 : ℤ)) + p • β) +
          (p : MonoidAlgebra ℤ G) * MonoidAlgebra.single a (1 : ℤ) * simpleQuantity ℤ s * r
        = MonoidAlgebra.single (a ^ p) (1 : ℤ) +
            ((∑ g ∈ s, MonoidAlgebra.single (g ^ p) (1 : ℤ)) + p • β) +
            (p : MonoidAlgebra ℤ G) *
              (MonoidAlgebra.single a (1 : ℤ) * simpleQuantity ℤ s * r) := by
          simp only [mul_assoc]
      _ = (MonoidAlgebra.single (a ^ p) (1 : ℤ) +
            ∑ g ∈ s, MonoidAlgebra.single (g ^ p) (1 : ℤ)) +
            p • (β + MonoidAlgebra.single a (1 : ℤ) * simpleQuantity ℤ s * r) := by
          rw [hnsmul, smul_add]; abel

private lemma frobeniusMap_mem_of_forall_basicSets {F G : Type*} [Field F] [Group G]
    (A : SchurRing F G) (m : ℤ)
    (hD : ∀ D ∈ A.basicSets, frobeniusMap m (simpleQuantity F D) ∈ A)
    {α : MonoidAlgebra F G} (hα : α ∈ A) :
    frobeniusMap m α ∈ A := by
  have hspan : α ∈ Submodule.span F (simpleQuantity F '' A.basicSets) := by
    rw [← A.toSubmodule_def, A.mem_toSubmodule]
    exact hα
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
  · rintro _ ⟨D, hDm, rfl⟩
    exact hD D hDm
  · rw [frobeniusMap_zero_arg]
    exact A.zero_mem
  · intro x y _ _ hx hy
    rw [frobeniusMap_add]
    exact A.add_mem hx hy
  · intro c x _ hx
    rw [frobeniusMap_smul]
    exact A.smul_mem c hx

variable {F G : Type*} [Field F] [CharZero F] [CommGroup G]

/-- For a prime `p` coprime to the order of every torsion element of an abelian group `G` and
a field `F` of characteristic `0`, every Schur ring `A : SchurRing F G` is closed under
`frobeniusMap (p : ℤ)`. -/
theorem frobeniusMap_prime_mem (A : SchurRing F G) {p : ℕ} (hp : Nat.Prime p)
    (htor : ∀ g : G, IsOfFinOrder g → Nat.Coprime p (orderOf g))
    {α : MonoidAlgebra F G} (hα : α ∈ A) :
    frobeniusMap (p : ℤ) α ∈ A := by
  classical
  have hinj : Function.Injective (fun g : G ↦ g ^ (p : ℤ)) :=
    zpow_injective_of_gcd_orderOf_eq_one (Int.natCast_ne_zero.mpr hp.ne_zero)
      fun g hg ↦ by simpa [Int.gcd_def] using htor g hg
  refine frobeniusMap_mem_of_forall_basicSets A (p : ℤ) (fun D hD ↦ ?_) hα
  obtain ⟨β, hβ⟩ := simpleQuantity_int_pow_prime_eq hp D
  let φ : MonoidAlgebra ℤ G →+* MonoidAlgebra F G := MonoidAlgebra.mapRingHom G (Int.castRingHom F)
  let D' : Finset G := D.map ⟨(· ^ (p : ℤ)), hinj⟩
  have hφ_sq : φ (simpleQuantity ℤ D) = simpleQuantity F D := by
    simp only [φ, simpleQuantity_def, map_sum, MonoidAlgebra.mapRingHom_single, eq_intCast,
      Int.cast_one]
  have hφ_sum : φ (∑ g ∈ D, MonoidAlgebra.single (g ^ p) (1 : ℤ)) = simpleQuantity F D' := by
    simp only [φ, map_sum, MonoidAlgebra.mapRingHom_single, eq_intCast, Int.cast_one, D',
      simpleQuantity_def, Finset.sum_map, Function.Embedding.coeFn_mk, zpow_natCast]
  have hγ_eq : (simpleQuantity F D) ^ p = simpleQuantity F D' + p • φ β := by
    have hpow := congrArg φ hβ
    rw [map_pow, map_add, map_nsmul, hφ_sq, hφ_sum] at hpow
    exact hpow
  have hγ_mem : (simpleQuantity F D) ^ p ∈ A :=
    (A.mem_toSubalgebra).mp (A.toSubalgebra.pow_mem
      ((A.mem_toSubalgebra).mpr (A.simpleQuantity_mem_of_mem_basicSets hD)) p)
  let f : F → F := fun x ↦ if ∃ k : ℤ, (k : F) = x ∧ ¬ ((p : ℤ) ∣ k) then 1 else 0
  have hf0 : f 0 = 0 := by
    simp only [f, ite_eq_right_iff]
    rintro ⟨k, hk, hndvd⟩
    have hk0 : k = 0 := Int.cast_eq_zero.mp hk
    exact absurd (hk0 ▸ dvd_zero (p : ℤ)) hndvd
  have hf_apply : applyFun f hf0 ((simpleQuantity F D) ^ p) =
      frobeniusMap (p : ℤ) (simpleQuantity F D) := by
    rw [frobeniusMap_simpleQuantity_of_injective (p : ℤ) D hinj]
    ext h
    rw [coeff_applyFun, hγ_eq, MonoidAlgebra.coeff_add, add_apply,
      MonoidAlgebra.coeff_smul, smul_apply, coeff_simpleQuantity]
    have hβ_coeff : (φ β).coeff h = ((β.coeff h : ℤ) : F) := by
      simp [φ]
    rw [hβ_coeff, nsmul_eq_mul]
    set c : ℤ := β.coeff h
    by_cases hh : h ∈ D'
    · simp only [hh, ↓reduceIte]
      have hcast : (1 : F) + (p : F) * (c : F) = (((1 + (p : ℤ) * c : ℤ)) : F) := by
        push_cast; ring
      rw [hcast]
      have hndvd : ¬ ((p : ℤ) ∣ 1 + (p : ℤ) * c) := by
        intro hdvd
        have hdvd1 : (p : ℤ) ∣ 1 := (Int.dvd_add_left (dvd_mul_right (p : ℤ) c)).mp hdvd
        exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hdvd1)
      simp only [f, Int.cast_inj]
      simp [hndvd]
    · simp only [hh, ↓reduceIte, zero_add]
      have hcast : (p : F) * (c : F) = (((p : ℤ) * c : ℤ) : F) := by push_cast; ring
      rw [hcast]
      have hdvd : (p : ℤ) ∣ (p : ℤ) * c := dvd_mul_right (p : ℤ) c
      simp only [f, Int.cast_inj]
      simp [hdvd]
  rw [← hf_apply]
  exact A.applyFun_mem f hf0 hγ_mem

/-- Equivalent no-`p`-torsion formulation of `Algebra.SchurRing.frobeniusMap_prime_mem`: if `p`
is prime and `g ^ p = 1 → g = 1` in the abelian group `G`, then `A` is closed under
`frobeniusMap (p : ℤ)`. -/
theorem frobeniusMap_prime_mem_of_pow_eq_one (A : SchurRing F G) {p : ℕ} (hp : Nat.Prime p)
    (htor : ∀ g : G, g ^ p = 1 → g = 1) {α : MonoidAlgebra F G} (hα : α ∈ A) :
    frobeniusMap (p : ℤ) α ∈ A := by
  refine A.frobeniusMap_prime_mem hp (fun g hg ↦ ?_) hα
  rw [hp.coprime_iff_not_dvd]
  rintro ⟨k, hk⟩
  have hgk : g ^ k = 1 := htor (g ^ k) (by rw [← pow_mul, mul_comm, ← hk, pow_orderOf_eq_one])
  have hdvd : orderOf g ∣ k := orderOf_dvd_of_pow_eq_one hgk
  have hle : orderOf g ≤ k := Nat.le_of_dvd (by
    by_contra hk0
    have h0 : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [h0, mul_zero] at hk
    exact hg.orderOf_pos.ne' hk) hdvd
  have hlt : k < orderOf g := by
    rw [hk]
    exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero fun hk0 ↦ by
      rw [hk0, mul_zero] at hk; exact hg.orderOf_pos.ne' hk) hp.one_lt
  exact hlt.not_ge hle

private lemma frobeniusMap_nat_mem (A : SchurRing F G) :
    ∀ (n : ℕ), (∀ g : G, IsOfFinOrder g → Nat.Coprime n (orderOf g)) →
      ∀ {α : MonoidAlgebra F G}, α ∈ A → frobeniusMap (n : ℤ) α ∈ A := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn α hα
    rcases n with _ | _ | k
    · simp only [Nat.cast_zero, frobeniusMap_zero]
      rw [← mul_one (α.coeff.sum fun _ c ↦ c), ← smul_eq_mul, ← MonoidAlgebra.smul_single,
        ← MonoidAlgebra.one_def]
      exact A.smul_mem _ A.one_mem
    · simpa using hα
    · set m := k + 2
      have hm1 : m ≠ 1 := by omega
      have hm0 : 0 < m := by omega
      set p := m.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hm1
      have hpdvd : p ∣ m := Nat.minFac_dvd m
      set q := m / p
      have hmq : m = p * q := (Nat.mul_div_cancel' hpdvd).symm
      have hqlt : q < m := Nat.div_lt_self hm0 hp.one_lt
      have hp_cop : ∀ g : G, IsOfFinOrder g → Nat.Coprime p (orderOf g) := fun g hg ↦
        (hn g hg).coprime_dvd_left hpdvd
      have hq_cop : ∀ g : G, IsOfFinOrder g → Nat.Coprime q (orderOf g) := fun g hg ↦
        (hn g hg).coprime_dvd_left (Nat.div_dvd_of_dvd hpdvd)
      have hq_mem : frobeniusMap (q : ℤ) α ∈ A := ih q hqlt hq_cop hα
      have hcast : (m : ℤ) = (p : ℤ) * (q : ℤ) := by rw [hmq, Nat.cast_mul]
      rw [hcast, ← frobeniusMap_comp]
      exact A.frobeniusMap_prime_mem hp hp_cop hq_mem

/-- **Schur--BBHMT Multiplier Theorem**: over a field `F` of characteristic `0` and an abelian
group `G`, if `m : ℤ` is coprime to the order of every torsion element of `G`, then every Schur
ring `A : SchurRing F G` is closed under `frobeniusMap m`. -/
theorem frobeniusMap_mem (A : SchurRing F G) {m : ℤ}
    (hm : ∀ g : G, IsOfFinOrder g → Int.gcd m (orderOf g) = 1)
    {α : MonoidAlgebra F G} (hα : α ∈ A) :
    frobeniusMap m α ∈ A := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · refine frobeniusMap_nat_mem A n (fun g hg ↦ ?_) hα
    simpa [Int.gcd_def] using hm g hg
  · rw [frobeniusMap_neg]
    refine A.invMap_mem (frobeniusMap_nat_mem A n (fun g hg ↦ ?_) hα)
    simpa [Int.gcd_def] using hm g hg

/-- Over a field `F` of characteristic `0` and a torsion-free abelian group `G`, every Schur
ring `A : SchurRing F G` is closed under `frobeniusMap m` for all `m : ℤ`. -/
theorem frobeniusMap_mem_of_torsionFree (A : SchurRing F G)
    (htf : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) (m : ℤ)
    {α : MonoidAlgebra F G} (hα : α ∈ A) :
    frobeniusMap m α ∈ A := by
  refine A.frobeniusMap_mem (fun g hg ↦ ?_) hα
  have hg1 : g = 1 := by
    by_contra hne
    exact htf g hne hg
  simp [hg1]

/-- For an abelian group `G`, a field `F` of characteristic `0`, and nonzero `m : ℤ` coprime to
all torsion orders, the `m`-th power image `(· ^ m) '' S` of any finite `A`-set `S` is an
`A`-set. -/
theorem isASet_zpow_image_of_coprime (A : SchurRing F G) {m : ℤ} (hm : m ≠ 0)
    (htor : ∀ g : G, IsOfFinOrder g → Int.gcd m (orderOf g) = 1)
    {S : Finset G} (hS : A.IsASet (S : Set G)) :
    A.IsASet ((fun g : G ↦ g ^ m) '' (S : Set G)) := by
  have hinj : Function.Injective (fun g : G ↦ g ^ m) :=
    zpow_injective_of_gcd_orderOf_eq_one hm htor
  have himg : ((S.map ⟨(· ^ m), hinj⟩ : Finset G) : Set G) =
      (fun g : G ↦ g ^ m) '' (S : Set G) := by
    simp
  rw [← himg]
  exact A.isASet_zpow_image_of_frobeniusMap hinj (fun _ hα ↦ A.frobeniusMap_mem htor hα) hS

/-- Decidable-equality version of `Algebra.SchurRing.isASet_zpow_image_of_coprime` recording that
`S.image (· ^ m)` is an `A`-set of the same cardinality as `S`. -/
theorem isASet_image_zpow_of_coprime (A : SchurRing F G) [DecidableEq G] {m : ℤ} (hm : m ≠ 0)
    (htor : ∀ g : G, IsOfFinOrder g → Int.gcd m (orderOf g) = 1)
    {S : Finset G} (hS : A.IsASet (S : Set G)) :
    A.IsASet ((S.image (fun g : G ↦ g ^ m) : Finset G) : Set G) ∧
      (S.image (fun g : G ↦ g ^ m)).card = S.card := by
  have hinj : Function.Injective (fun g : G ↦ g ^ m) :=
    zpow_injective_of_gcd_orderOf_eq_one hm htor
  refine ⟨?_, Finset.card_image_of_injective S hinj⟩
  rw [Finset.coe_image]
  exact A.isASet_zpow_image_of_coprime hm htor hS

/-- Over a torsion-free abelian group `G` and a field `F` of characteristic `0`, for every nonzero
`m : ℤ` and every finite `A`-set `S`, the image `(· ^ m) '' S` is an `A`-set. -/
theorem isASet_zpow_image_of_torsionFree (A : SchurRing F G)
    (htf : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) {m : ℤ} (hm : m ≠ 0)
    {S : Finset G} (hS : A.IsASet (S : Set G)) :
    A.IsASet ((fun g : G ↦ g ^ m) '' (S : Set G)) := by
  refine A.isASet_zpow_image_of_coprime hm (fun g hg ↦ ?_) hS
  have hg1 : g = 1 := by
    by_contra hne
    exact htf g hne hg
  simp [hg1]

/-- Decidable-equality version of `Algebra.SchurRing.isASet_zpow_image_of_torsionFree` recording
that `S.image (· ^ m)` is an `A`-set of the same cardinality as `S`. -/
theorem isASet_image_zpow_of_torsionFree (A : SchurRing F G) [DecidableEq G]
    (htf : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) {m : ℤ} (hm : m ≠ 0)
    {S : Finset G} (hS : A.IsASet (S : Set G)) :
    A.IsASet ((S.image (fun g : G ↦ g ^ m) : Finset G) : Set G) ∧
      (S.image (fun g : G ↦ g ^ m)).card = S.card := by
  refine A.isASet_image_zpow_of_coprime hm (fun g hg ↦ ?_) hS
  have hg1 : g = 1 := by
    by_contra hne
    exact htf g hne hg
  simp [hg1]

/-! ### Torsion subgroup of finite exponent -/

/-- If the torsion subgroup `CommGroup.torsion G` of an abelian group `G` has finite exponent
(i.e. `∃ e > 0` annihilating all torsion elements) and `F` has characteristic `0`, then
`CommGroup.torsion G` is an `A`-subgroup for every Schur ring `A : SchurRing F G`. -/
theorem isASubgroup_torsion (A : SchurRing F G)
    (hexp : ∃ e : ℕ, 0 < e ∧ ∀ g : G, IsOfFinOrder g → g ^ e = 1) :
    A.IsASubgroup (CommGroup.torsion G) := by
  obtain ⟨e, he_pos, he_exp⟩ := hexp
  let m : ℤ := (e : ℤ) + 1
  have hm_ne : m ≠ 0 := by omega
  have htor_cop : ∀ g : G, IsOfFinOrder g → Int.gcd m (orderOf g) = 1 := by
    intro g hg
    have hdvd : orderOf g ∣ e := orderOf_dvd_of_pow_eq_one (he_exp g hg)
    have hcop_e : Nat.Coprime (e + 1) e := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left e)
    have hcop : Nat.Coprime (e + 1) (orderOf g) := hcop_e.coprime_dvd_right hdvd
    have hnat : m.natAbs = e + 1 := by omega
    rw [Int.gcd_def, hnat]
    exact hcop
  have hinj : Function.Injective (fun g : G ↦ g ^ m) :=
    zpow_injective_of_gcd_orderOf_eq_one hm_ne htor_cop
  rw [A.isASubgroup_iff_forall_mem_basicSets]
  intro D hD ⟨t, htD, htT⟩
  have ht_fin : IsOfFinOrder t := (CommGroup.mem_torsion t).mp htT
  have hD'_aset : A.IsASet ((D.map ⟨(· ^ m), hinj⟩ : Finset G) : Set G) := by
    rw [Finset.coe_map]
    exact A.isASet_zpow_image_of_coprime hm_ne htor_cop (A.isASet_of_mem_basicSets hD)
  have ht_pow : t ^ m = t := by
    change t ^ ((e : ℤ) + 1) = t
    rw [zpow_add, zpow_natCast, zpow_one, he_exp t ht_fin, one_mul]
  have htD' : t ∈ D.map ⟨(· ^ m), hinj⟩ :=
    Finset.mem_map.mpr ⟨t, htD, ht_pow⟩
  have hD_sub : D ⊆ D.map ⟨(· ^ m), hinj⟩ := by
    have hsub := hD'_aset t htD'
    rwa [A.basicSet_eq_of_mem hD htD, Finset.coe_subset] at hsub
  have hD_eq : D.map ⟨(· ^ m), hinj⟩ = D :=
    (Finset.eq_of_subset_of_card_le hD_sub (Finset.card_map _).le).symm
  have hstep : ∀ y ∈ D, y ^ (e + 1) ∈ D := by
    intro y hy
    have hy' : y ^ m ∈ D.map ⟨(· ^ m), hinj⟩ := Finset.mem_map.mpr ⟨y, hy, rfl⟩
    rw [hD_eq] at hy'
    simpa [m, ← zpow_natCast] using hy'
  intro x hxD
  have horbit : ∀ n : ℕ, x ^ (e + 1) ^ n ∈ (D : Set G) := by
    intro n
    induction n with
    | zero => simpa using hxD
    | succ n ih =>
      rw [pow_succ, pow_mul]
      exact hstep _ ih
  obtain ⟨i, j, hij, hEq⟩ := D.finite_toSet.exists_lt_map_eq_of_forall_mem horbit
  have hpow_lt : (e + 1) ^ i < (e + 1) ^ j :=
    Nat.pow_lt_pow_right (by omega) hij
  have hpow_eq : (e + 1) ^ i + ((e + 1) ^ j - (e + 1) ^ i) = (e + 1) ^ j :=
    Nat.add_sub_of_le hpow_lt.le
  have hmul_eq : x ^ (e + 1) ^ i * x ^ ((e + 1) ^ j - (e + 1) ^ i) = x ^ (e + 1) ^ i * 1 := by
    rw [← pow_add, hpow_eq, mul_one, hEq]
  have hfin_x : IsOfFinOrder x :=
    isOfFinOrder_iff_pow_eq_one.mpr
      ⟨(e + 1) ^ j - (e + 1) ^ i, Nat.sub_pos_of_lt hpow_lt, mul_left_cancel hmul_eq⟩
  exact (CommGroup.mem_torsion x).mpr hfin_x

/-- Equivalent formulation of `Algebra.SchurRing.isASubgroup_torsion` in terms of
`Monoid.exponent`: if `Monoid.exponent (CommGroup.torsion G) ≠ 0`, then `CommGroup.torsion G` is
an `A`-subgroup. -/
theorem isASubgroup_torsion_of_exponent_ne_zero (A : SchurRing F G)
    (hexp : Monoid.exponent (CommGroup.torsion G) ≠ 0) :
    A.IsASubgroup (CommGroup.torsion G) := by
  refine A.isASubgroup_torsion ⟨Monoid.exponent (CommGroup.torsion G), Nat.pos_of_ne_zero hexp,
    fun g hg ↦ ?_⟩
  have h1 : (⟨g, (CommGroup.mem_torsion g).mpr hg⟩ : CommGroup.torsion G) ^
      Monoid.exponent (CommGroup.torsion G) = 1 := Monoid.pow_exponent_eq_one _
  exact congrArg Subtype.val h1

end FrobeniusAbelian

/-! ### Classification of Schur rings over the infinite cyclic group -/

section InfiniteCyclic

private lemma multiplicativeInt_torsionFree :
    ∀ g : Multiplicative ℤ, g ≠ 1 → ¬ IsOfFinOrder g := by
  intro g hg hfin
  obtain ⟨n, hn_pos, hn_eq⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hmul : (n : ℤ) * Multiplicative.toAdd g = 0 := by
    have h := congrArg Multiplicative.toAdd hn_eq
    simpa [toAdd_pow] using h
  rcases mul_eq_zero.mp hmul with hn0 | hg0
  · exact hn_pos.ne' (Int.natCast_eq_zero.mp hn0)
  · exact hg (toAdd_eq_zero.mp hg0)

private def comapMulEquiv {F H G : Type*} [Field F] [Group H] [Group G]
    (A : SchurRing F G) (e : H ≃* G) : SchurRing F H where
  basicSets := { D : Finset H | D.map ⟨e, e.injective⟩ ∈ A.basicSets }
  nonempty_of_mem _ hD := Finset.map_nonempty.mp (A.nonempty_of_mem _ hD)
  pairwiseDisjoint D₁ h₁ D₂ h₂ hne := by
    have hmap_ne : D₁.map ⟨e, e.injective⟩ ≠ D₂.map ⟨e, e.injective⟩ :=
      fun heq ↦ hne (Finset.map_injective _ heq)
    exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      Set.disjoint_left.mp (A.pairwiseDisjoint h₁ h₂ hmap_ne)
        (Finset.mem_map.mpr ⟨x, hx₁, rfl⟩) (Finset.mem_map.mpr ⟨x, hx₂, rfl⟩)
  exists_mem_basicSets h := by
    refine ⟨(A.basicSet (e h)).map ⟨e.symm, e.symm.injective⟩, ?_, ?_⟩
    · have hmap : ((A.basicSet (e h)).map ⟨e.symm, e.symm.injective⟩).map ⟨e, e.injective⟩ =
          A.basicSet (e h) := by
        ext g
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨_, ⟨y, hy, hyx⟩, hxg⟩ ↦ by simpa [← hxg, ← hyx] using hy,
          fun hg ↦ ⟨e.symm g, ⟨g, hg, rfl⟩, e.apply_symm_apply g⟩⟩
      simpa only [Set.mem_ofPred_eq, hmap] using A.basicSet_mem (e h)
    · exact Finset.mem_map.mpr ⟨e h, A.mem_basicSet_self (e h), e.symm_apply_apply h⟩
  one_mem_basicSets := by simpa [Set.mem_ofPred_eq] using A.one_mem_basicSets
  dual_mem_basicSets D hD := by
    have hmap : (dual D).map ⟨e, e.injective⟩ = dual (D.map ⟨e, e.injective⟩) := by
      ext g
      simp only [Finset.mem_map, mem_dual, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨x, hx, hxg⟩ ↦ ⟨x⁻¹, hx, by rw [map_inv, hxg]⟩,
        fun ⟨x, hx, hxg⟩ ↦ ⟨x⁻¹, by simpa using hx, by rw [map_inv, hxg, inv_inv]⟩⟩
    simpa only [Set.mem_ofPred_eq, hmap] using A.dual_mem_basicSets _ hD
  mul_mem_span D₁ hD₁ D₂ hD₂ := by
    let φ : MonoidAlgebra F H ≃+* MonoidAlgebra F G := MonoidAlgebra.mapDomainRingEquiv F e
    have hmap_sq : ∀ D : Finset H,
        φ (simpleQuantity F D) = simpleQuantity F (D.map ⟨e, e.injective⟩) := by
      intro D
      simp only [φ, simpleQuantity_def, map_sum, MonoidAlgebra.mapDomainRingEquiv_single]
      rw [Finset.sum_map]
      rfl
    have hprod_A : φ (simpleQuantity F D₁ * simpleQuantity F D₂) ∈
        Submodule.span F (simpleQuantity F '' A.basicSets) := by
      rw [map_mul, hmap_sq D₁, hmap_sq D₂, ← A.toSubmodule_def, A.mem_toSubmodule]
      exact A.mul_mem (A.simpleQuantity_mem_of_mem_basicSets hD₁)
        (A.simpleQuantity_mem_of_mem_basicSets hD₂)
    have hsmul : ∀ (c : F) (x : MonoidAlgebra F G), φ.symm (c • x) = c • φ.symm x := by
      intro c x
      ext h
      simp [φ]
    have hinv_span : ∀ α : MonoidAlgebra F G,
        α ∈ Submodule.span F (simpleQuantity F '' A.basicSets) →
        φ.symm α ∈ Submodule.span F
          (simpleQuantity F '' { D : Finset H | D.map ⟨e, e.injective⟩ ∈ A.basicSets }) := by
      intro α hα
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ ?_)
        (fun c x _ hx ↦ ?_) hα
      · rintro _ ⟨D, hD, rfl⟩
        have hD_pre : φ.symm (simpleQuantity F D) =
            simpleQuantity F (D.map ⟨e.symm, e.symm.injective⟩) := by
          simp only [φ, MonoidAlgebra.symm_mapDomainRingEquiv, simpleQuantity_def, map_sum,
            MonoidAlgebra.mapDomainRingEquiv_single]
          rw [Finset.sum_map]
          rfl
        rw [hD_pre]
        refine Submodule.subset_span ⟨D.map ⟨e.symm, e.symm.injective⟩, ?_, rfl⟩
        have hmap : (D.map ⟨e.symm, e.symm.injective⟩).map ⟨e, e.injective⟩ = D := by
          ext g
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨_, ⟨y, hy, hyx⟩, hxg⟩ ↦ by simpa [← hxg, ← hyx] using hy,
            fun hg ↦ ⟨e.symm g, ⟨g, hg, rfl⟩, e.apply_symm_apply g⟩⟩
        simpa only [Set.mem_ofPred_eq, hmap] using hD
      · rw [map_add]; exact Submodule.add_mem _ hx hy
      · rw [hsmul]; exact Submodule.smul_mem _ _ hx
    simpa using hinv_span _ hprod_A

private lemma mem_comapMulEquiv_basicSet {F H G : Type*} [Field F] [Group H] [Group G]
    (A : SchurRing F G) (e : H ≃* G) (h x : H) :
    x ∈ (comapMulEquiv A e).basicSet h ↔ e x ∈ A.basicSet (e h) := by
  have hmap : ((comapMulEquiv A e).basicSet h).map ⟨e, e.injective⟩ = A.basicSet (e h) :=
    (A.basicSet_eq_of_mem ((comapMulEquiv A e).basicSet_mem h)
      (Finset.mem_map.mpr ⟨h, (comapMulEquiv A e).mem_basicSet_self h, rfl⟩)).symm
  rw [← hmap]
  simp

private lemma multiplicativeInt_zpow_ofAdd_one (i : ℤ) :
    (Multiplicative.ofAdd (1 : ℤ)) ^ i = Multiplicative.ofAdd i := by
  rw [← ofAdd_zsmul, smul_eq_mul, mul_one]

private lemma multiplicativeInt_basicSet_one_sub {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F (Multiplicative ℤ)) :
    ∀ x ∈ A.basicSet (Multiplicative.ofAdd 1),
      x = Multiplicative.ofAdd 1 ∨ x = (Multiplicative.ofAdd 1)⁻¹ := by
  let z : Multiplicative ℤ := Multiplicative.ofAdd 1
  let D : Finset (Multiplicative ℤ) := A.basicSet z
  intro x hxD
  let m : ℤ := Multiplicative.toAdd x
  have hx_eq : x = z ^ m := (multiplicativeInt_zpow_ofAdd_one m).symm
  have hm0 : m ≠ 0 := by
    intro hm_zero
    have hx1 : x = 1 := by simp [hx_eq, hm_zero]
    have heq1 : A.basicSet 1 = A.basicSet z := A.basicSet_eq_of_mem (A.basicSet_mem z) (hx1 ▸ hxD)
    rw [A.basicSet_one] at heq1
    have hz1 : z = 1 := Finset.mem_singleton.mp (heq1 ▸ A.mem_basicSet_self z)
    have h10 : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd hz1
    omega
  let Dm : Finset (Multiplicative ℤ) := D.image (fun g ↦ g ^ m)
  have hDm_aset : A.IsASet (Dm : Set (Multiplicative ℤ)) := by
    rw [Finset.coe_image]
    exact A.isASet_zpow_image_of_torsionFree multiplicativeInt_torsionFree hm0
      (A.isASet_basicSet z)
  have hxDm : x ∈ Dm := Finset.mem_image.mpr ⟨z, A.mem_basicSet_self z, hx_eq.symm⟩
  have hD_le_Dm : D ⊆ Dm := by
    have hsub := hDm_aset x hxDm
    rwa [A.basicSet_eq_of_mem (A.basicSet_mem z) hxD, Finset.coe_subset] at hsub
  have hDm_eq : Dm = D := (Finset.eq_of_subset_of_card_le hD_le_Dm Finset.card_image_le).symm
  let M : ℕ := D.sup (fun g ↦ (Multiplicative.toAdd g).natAbs)
  have hM_pos : 0 < M := by
    have h1M : 1 ≤ M := Finset.le_sup (f := fun g ↦ (Multiplicative.toAdd g).natAbs)
      (A.mem_basicSet_self z)
    omega
  obtain ⟨g₀, hg₀D, hg₀M⟩ := D.exists_mem_eq_sup (A.basicSet_nonempty z)
    (fun g ↦ (Multiplicative.toAdd g).natAbs)
  have hg₀m_mem : g₀ ^ m ∈ D := hDm_eq ▸ Finset.mem_image_of_mem (fun g ↦ g ^ m) hg₀D
  have hle_M : (Multiplicative.toAdd (g₀ ^ m)).natAbs ≤ M := Finset.le_sup hg₀m_mem
  have hadd_mul : Multiplicative.toAdd (g₀ ^ m) = m * Multiplicative.toAdd g₀ := by
    simp [toAdd_zpow]
  rw [hadd_mul, Int.natAbs_mul, ← hg₀M] at hle_M
  have hle_M' : m.natAbs * M ≤ 1 * M := by simpa only [one_mul] using hle_M
  have hm_le : m.natAbs ≤ 1 := Nat.le_of_mul_le_mul_right hle_M' hM_pos
  have hm_abs : m.natAbs = 1 := by
    have hm_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm0
    omega
  have hm_cases : m = 1 ∨ m = -1 := by omega
  rcases hm_cases with h1 | h1
  · left; rw [hx_eq, h1, zpow_one]
  · right; rw [hx_eq, h1, zpow_neg_one]

private lemma multiplicativeInt_zpow_pair_aset {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F (Multiplicative ℤ))
    (hD_pair : A.basicSet (Multiplicative.ofAdd 1) =
      {Multiplicative.ofAdd 1, (Multiplicative.ofAdd 1)⁻¹})
    {m : ℤ} (hm : m ≠ 0) :
    A.IsASet ({(Multiplicative.ofAdd (1 : ℤ)) ^ m,
      (Multiplicative.ofAdd (1 : ℤ)) ^ (-m)} : Set (Multiplicative ℤ)) := by
  let z : Multiplicative ℤ := Multiplicative.ofAdd 1
  have hD_pair' : A.basicSet z = {z, z⁻¹} := hD_pair
  have himg : (fun g : Multiplicative ℤ ↦ g ^ m) '' (A.basicSet z : Set (Multiplicative ℤ)) =
      {z ^ m, z ^ (-m)} := by
    ext y
    simp only [Set.mem_image, Finset.mem_coe, hD_pair', Finset.mem_insert,
      Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨g, rfl | rfl, rfl⟩
      · left; rfl
      · right; rw [inv_zpow, zpow_neg]
    · rintro (rfl | rfl)
      · exact ⟨z, Or.inl rfl, rfl⟩
      · exact ⟨z⁻¹, Or.inr rfl, by rw [inv_zpow, zpow_neg]⟩
  rw [← himg]
  exact A.isASet_zpow_image_of_torsionFree multiplicativeInt_torsionFree hm (A.isASet_basicSet z)

private lemma multiplicativeInt_pair_mem_neg {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F (Multiplicative ℤ))
    (hD_pair : A.basicSet (Multiplicative.ofAdd 1) =
      {Multiplicative.ofAdd 1, (Multiplicative.ofAdd 1)⁻¹})
    {i : ℤ} (hi0 : i ≠ 0) :
    (Multiplicative.ofAdd (1 : ℤ)) ^ (-i) ∈
      A.basicSet ((Multiplicative.ofAdd (1 : ℤ)) ^ i) := by
  let z : Multiplicative ℤ := Multiplicative.ofAdd 1
  have hz_ne_inv : z ≠ z⁻¹ := by
    intro h
    have h1 : (1 : ℤ) = -1 := congrArg Multiplicative.toAdd h
    omega
  have hE_aset : A.IsASet ({z ^ i, z ^ (-i)} : Set (Multiplicative ℤ)) :=
    multiplicativeInt_zpow_pair_aset A hD_pair hi0
  have hBi_sub : ∀ x ∈ A.basicSet (z ^ i), x = z ^ i ∨ x = z ^ (-i) := fun x hx ↦
    hE_aset (z ^ i) (by simp) hx
  by_contra hnot
  have hsing_i : A.basicSet (z ^ i) = {z ^ i} := by
    ext x
    simp only [Finset.mem_singleton]
    exact ⟨fun hx ↦ (hBi_sub x hx).resolve_right (fun h ↦ hnot (h ▸ hx)),
      fun hx ↦ hx ▸ A.mem_basicSet_self (z ^ i)⟩
  let n : ℕ := i.natAbs
  have hn_pos : 0 < n := Int.natAbs_pos.mpr hi0
  have hsing_n : A.basicSet (z ^ (n : ℤ)) = {z ^ (n : ℤ)} := by
    rcases Int.natAbs_eq i with hi_pos | hi_neg
    · simpa [n, ← hi_pos] using hsing_i
    · have hinv := A.basicSet_inv (z ^ i)
      rw [hsing_i, dual_singleton, ← zpow_neg, hi_neg, neg_neg] at hinv
      simpa [n] using hinv
  have hsq_n : simpleQuantity F ({z ^ (n : ℤ)} : Finset (Multiplicative ℤ)) ∈ A := by
    rw [← hsing_n]
    exact A.simpleQuantity_mem_of_mem_basicSets (A.basicSet_mem _)
  have hsq_D : simpleQuantity F ({z, z⁻¹} : Finset (Multiplicative ℤ)) ∈ A := by
    rw [← hD_pair]
    exact A.simpleQuantity_mem_of_mem_basicSets (A.basicSet_mem z)
  have hne_pair : z ^ ((n : ℤ) + 1) ≠ z ^ ((n : ℤ) - 1) := by
    intro heq
    have h1 : Multiplicative.toAdd (z ^ ((n : ℤ) + 1)) =
        Multiplicative.toAdd (z ^ ((n : ℤ) - 1)) := congrArg Multiplicative.toAdd heq
    rw [multiplicativeInt_zpow_ofAdd_one, multiplicativeInt_zpow_ofAdd_one] at h1
    have h1' : (n : ℤ) + 1 = (n : ℤ) - 1 := h1
    omega
  have hprod_mem : simpleQuantity F
      ({z ^ ((n : ℤ) + 1), z ^ ((n : ℤ) - 1)} : Finset (Multiplicative ℤ)) ∈ A := by
    have hprod_eq : simpleQuantity F ({z ^ (n : ℤ)} : Finset (Multiplicative ℤ)) *
        simpleQuantity F ({z, z⁻¹} : Finset (Multiplicative ℤ)) =
        simpleQuantity F
          ({z ^ ((n : ℤ) + 1), z ^ ((n : ℤ) - 1)} : Finset (Multiplicative ℤ)) := by
      rw [simpleQuantity_singleton, simpleQuantity_def, Finset.sum_pair hz_ne_inv,
        simpleQuantity_def, Finset.sum_pair hne_pair, mul_add,
        MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
        ← zpow_add_one, ← zpow_sub_one]
    rw [← hprod_eq]
    exact A.mul_mem hsq_n hsq_D
  have hS1_aset : A.IsASet ({z ^ ((n : ℤ) + 1), z ^ ((n : ℤ) - 1)} :
      Set (Multiplicative ℤ)) := by
    simpa using (A.isASet_finset_iff_simpleQuantity_mem _).mpr hprod_mem
  have hS2_aset : A.IsASet ({z ^ ((n : ℤ) + 1), z ^ (-((n : ℤ) + 1))} :
      Set (Multiplicative ℤ)) :=
    multiplicativeInt_zpow_pair_aset A hD_pair (by omega)
  have hinter_eq : ({z ^ ((n : ℤ) + 1), z ^ ((n : ℤ) - 1)} : Set (Multiplicative ℤ)) ∩
      {z ^ ((n : ℤ) + 1), z ^ (-((n : ℤ) + 1))} = {z ^ ((n : ℤ) + 1)} := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hy1 | hy2, hy3 | hy4⟩
      · exact hy1
      · exact hy1
      · exact absurd (hy2.symm.trans hy3) hne_pair.symm
      · have heq : z ^ ((n : ℤ) - 1) = z ^ (-((n : ℤ) + 1)) := hy2.symm.trans hy4
        have h2 : Multiplicative.toAdd (z ^ ((n : ℤ) - 1)) =
            Multiplicative.toAdd (z ^ (-((n : ℤ) + 1))) := congrArg Multiplicative.toAdd heq
        rw [multiplicativeInt_zpow_ofAdd_one, multiplicativeInt_zpow_ofAdd_one] at h2
        have h2' : (n : ℤ) - 1 = -((n : ℤ) + 1) := h2
        omega
    · rintro rfl
      exact ⟨Or.inl rfl, Or.inl rfl⟩
  have hsing_n1 : A.basicSet (z ^ ((n : ℤ) + 1)) = {z ^ ((n : ℤ) + 1)} := by
    have haset_sing : A.IsASet ({z ^ ((n : ℤ) + 1)} : Set (Multiplicative ℤ)) := by
      rw [← hinter_eq]
      exact A.isASet_inter hS1_aset hS2_aset
    exact A.basicSet_eq_of_mem (A.singleton_mem_basicSets_of_isASet haset_sing)
      (Finset.mem_singleton_self _)
  have hsing_neg_n : A.basicSet (z ^ (-(n : ℤ))) = {z ^ (-(n : ℤ))} := by
    have hinv := A.basicSet_inv (z ^ (n : ℤ))
    rw [hsing_n, dual_singleton, ← zpow_neg] at hinv
    exact hinv
  have hsq_neg_n : simpleQuantity F ({z ^ (-(n : ℤ))} : Finset (Multiplicative ℤ)) ∈ A := by
    rw [← hsing_neg_n]
    exact A.simpleQuantity_mem_of_mem_basicSets (A.basicSet_mem _)
  have hsq_n1 : simpleQuantity F ({z ^ ((n : ℤ) + 1)} : Finset (Multiplicative ℤ)) ∈ A := by
    rw [← hsing_n1]
    exact A.simpleQuantity_mem_of_mem_basicSets (A.basicSet_mem _)
  have hz_mem : simpleQuantity F ({z} : Finset (Multiplicative ℤ)) ∈ A := by
    have hmul_z : simpleQuantity F ({z ^ (-(n : ℤ))} : Finset (Multiplicative ℤ)) *
        simpleQuantity F ({z ^ ((n : ℤ) + 1)} : Finset (Multiplicative ℤ)) =
        simpleQuantity F ({z} : Finset (Multiplicative ℤ)) := by
      rw [simpleQuantity_singleton, simpleQuantity_singleton, simpleQuantity_singleton,
        MonoidAlgebra.single_mul_single, one_mul, ← zpow_add]
      simp
    rw [← hmul_z]
    exact A.mul_mem hsq_neg_n hsq_n1
  have hD_sing : A.basicSet z = {z} := by
    have hz_aset : A.IsASet ({z} : Set (Multiplicative ℤ)) := by
      rw [← Finset.coe_singleton z]
      exact (A.isASet_finset_iff_simpleQuantity_mem {z}).mpr hz_mem
    exact A.basicSet_eq_of_mem (A.singleton_mem_basicSets_of_isASet hz_aset)
      (Finset.mem_singleton_self z)
  have hzinv_mem : z⁻¹ ∈ A.basicSet z := by
    have hD_pair' : A.basicSet z = {z, z⁻¹} := hD_pair
    rw [hD_pair']
    simp
  rw [hD_sing, Finset.mem_singleton] at hzinv_mem
  exact hz_ne_inv hzinv_mem.symm

/-- Classification of Schur rings over `Multiplicative ℤ` in characteristic `0`: every Schur
ring is either discrete (all basic sets `{ofAdd i}`) or symmetric (all basic sets
`{ofAdd i, ofAdd (-i)}`). -/
theorem schurRing_multiplicativeInt_dichotomy {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F (Multiplicative ℤ)) :
    (∀ i : ℤ, A.basicSet (Multiplicative.ofAdd i) = {Multiplicative.ofAdd i}) ∨
      (∀ i : ℤ, A.basicSet (Multiplicative.ofAdd i) =
        {Multiplicative.ofAdd i, Multiplicative.ofAdd (-i)}) := by
  let z : Multiplicative ℤ := Multiplicative.ofAdd 1
  have hD_sub := multiplicativeInt_basicSet_one_sub A
  by_cases hzinv : z⁻¹ ∈ A.basicSet z
  · right
    have hD_pair : A.basicSet z = {z, z⁻¹} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hx ↦ hD_sub x hx, by
        rintro (rfl | rfl)
        · exact A.mem_basicSet_self z
        · exact hzinv⟩
    intro i
    by_cases hi0 : i = 0
    · subst hi0
      simp
    · have hE_aset : A.IsASet ({z ^ i, z ^ (-i)} : Set (Multiplicative ℤ)) :=
        multiplicativeInt_zpow_pair_aset A hD_pair hi0
      have h_opp_mem : z ^ (-i) ∈ A.basicSet (z ^ i) :=
        multiplicativeInt_pair_mem_neg A hD_pair hi0
      rw [← multiplicativeInt_zpow_ofAdd_one i, ← multiplicativeInt_zpow_ofAdd_one (-i)]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hx ↦ hE_aset (z ^ i) (by simp) hx, by
        rintro (rfl | rfl)
        · exact A.mem_basicSet_self (z ^ i)
        · exact h_opp_mem⟩
  · left
    have hD_sing : A.basicSet z = {z} := by
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨fun hx ↦ (hD_sub x hx).resolve_right (fun h ↦ hzinv (h ▸ hx)),
        fun hx ↦ hx ▸ A.mem_basicSet_self z⟩
    intro i
    by_cases hi0 : i = 0
    · subst hi0
      simp
    · have himg_aset : A.IsASet ({z ^ i} : Set (Multiplicative ℤ)) := by
        have himg : (fun g : Multiplicative ℤ ↦ g ^ i) ''
            (A.basicSet z : Set (Multiplicative ℤ)) = {z ^ i} := by
          ext y
          simp [hD_sing]
        rw [← himg]
        exact A.isASet_zpow_image_of_torsionFree multiplicativeInt_torsionFree hi0
          (A.isASet_basicSet z)
      rw [← multiplicativeInt_zpow_ofAdd_one i]
      exact A.basicSet_eq_of_mem (A.singleton_mem_basicSets_of_isASet himg_aset)
        (Finset.mem_singleton_self _)

private noncomputable def infiniteCyclicEquiv {G : Type*} [Group G] {z : G}
    (hz_gen : Subgroup.zpowers z = ⊤) (hz_inf : ¬ IsOfFinOrder z) :
    Multiplicative ℤ ≃* G :=
  MulEquiv.ofBijective
    ({ toFun := fun x ↦ z ^ Multiplicative.toAdd x
       map_one' := zpow_zero z
       map_mul' := fun x y ↦ zpow_add z (Multiplicative.toAdd x) (Multiplicative.toAdd y) } :
      Multiplicative ℤ →* G)
    ⟨fun x y hxy ↦ by
      have hinj := injective_zpow_iff_not_isOfFinOrder.mpr hz_inf
      exact Multiplicative.toAdd.injective (hinj hxy),
    fun g ↦ by
      have hg : g ∈ Subgroup.zpowers z := hz_gen ▸ Subgroup.mem_top g
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hg
      exact ⟨Multiplicative.ofAdd i, by simpa using hi⟩⟩

/-- Classification of Schur rings over an arbitrary infinite cyclic group `G = ⟨z⟩` in
characteristic `0`, phrased in terms of basic-set membership without requiring `[DecidableEq G]`. -/
theorem schurRing_infiniteCyclic_mem_dichotomy {F G : Type*} [Field F] [CharZero F] [Group G]
    (A : SchurRing F G) {z : G} (hz_gen : Subgroup.zpowers z = ⊤)
    (hz_inf : ¬ IsOfFinOrder z) :
    (∀ i : ℤ, ∀ x : G, x ∈ A.basicSet (z ^ i) ↔ x = z ^ i) ∨
      (∀ i : ℤ, ∀ x : G, x ∈ A.basicSet (z ^ i) ↔ x = z ^ i ∨ x = z ^ (-i)) := by
  let e : Multiplicative ℤ ≃* G := infiniteCyclicEquiv hz_gen hz_inf
  have he_apply : ∀ i : ℤ, e (Multiplicative.ofAdd i) = z ^ i := fun _ ↦ rfl
  let B : SchurRing F (Multiplicative ℤ) := comapMulEquiv A e
  rcases schurRing_multiplicativeInt_dichotomy B with hdisc | hsym
  · left
    intro i x
    have hx_mem : x ∈ Subgroup.zpowers z := hz_gen ▸ Subgroup.mem_top x
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx_mem
    rw [← he_apply j, ← he_apply i, ← mem_comapMulEquiv_basicSet A e, hdisc i,
      Finset.mem_singleton, e.injective.eq_iff]
  · right
    intro i x
    have hx_mem : x ∈ Subgroup.zpowers z := hz_gen ▸ Subgroup.mem_top x
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx_mem
    rw [← he_apply j, ← he_apply i, ← mem_comapMulEquiv_basicSet A e, hsym i,
      Finset.mem_insert, Finset.mem_singleton, ← he_apply (-i), e.injective.eq_iff,
      e.injective.eq_iff]

/-- **Classification of Schur rings over the infinite cyclic group**: over a field `F` of
characteristic `0`, every Schur ring over an infinite cyclic group `G = ⟨z⟩` is either discrete
(basic sets `{z ^ i}`) or symmetric (basic sets `{z ^ i, z ^ (-i)}`). -/
theorem schurRing_infiniteCyclic_dichotomy {F G : Type*} [Field F] [CharZero F] [Group G]
    [DecidableEq G] (A : SchurRing F G) {z : G} (hz_gen : Subgroup.zpowers z = ⊤)
    (hz_inf : ¬ IsOfFinOrder z) :
    (∀ i : ℤ, A.basicSet (z ^ i) = {z ^ i}) ∨
      (∀ i : ℤ, A.basicSet (z ^ i) = {z ^ i, z ^ (-i)}) := by
  rcases A.schurRing_infiniteCyclic_mem_dichotomy hz_gen hz_inf with hdisc | hsym
  · left
    intro i
    ext x
    simp [hdisc i x]
  · right
    intro i
    ext x
    simp [hsym i x]

/-- For an infinite cyclic group `G = ⟨z⟩` and a field `F` of characteristic `0`, the basic set
of `z` in any Schur ring `A : SchurRing F G` is either `{z}` or `{z, z⁻¹}`. -/
theorem basicSet_zpow_or_inv_of_infiniteCyclic {F G : Type*} [Field F] [CharZero F] [Group G]
    [DecidableEq G] (A : SchurRing F G) {z : G} (hz_gen : Subgroup.zpowers z = ⊤)
    (hz_inf : ¬ IsOfFinOrder z) :
    A.basicSet z = {z} ∨ A.basicSet z = {z, z⁻¹} := by
  rcases A.schurRing_infiniteCyclic_dichotomy hz_gen hz_inf with hdisc | hsym
  · left; simpa using hdisc 1
  · right; simpa using hsym 1

private lemma false_of_inv_eq_of_not_isOfFinOrder {G : Type*} [Group G] {z : G}
    (hz_inf : ¬ IsOfFinOrder z) (hzinv : z⁻¹ = z) : False := by
  have hz2 : z ^ (2 : ℤ) = z ^ (0 : ℤ) := by
    calc
      z ^ (2 : ℤ) = z * z := by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, sq]
      _ = z * z⁻¹ := by rw [hzinv]
      _ = z ^ (0 : ℤ) := by simp
  have h20 : (2 : ℤ) = 0 := (injective_zpow_iff_not_isOfFinOrder.mpr hz_inf) hz2
  omega

/-- In an infinite cyclic group `G = ⟨z⟩`, if `A.basicSet z = {z}`, then `A` is discrete:
`A.basicSet (z ^ i) = {z ^ i}` for all `i : ℤ`. -/
theorem basicSet_zpow_eq_singleton_of_infiniteCyclic {F G : Type*} [Field F] [CharZero F] [Group G]
    (A : SchurRing F G) {z : G} (hz_gen : Subgroup.zpowers z = ⊤)
    (hz_inf : ¬ IsOfFinOrder z) (hz : A.basicSet z = {z}) (i : ℤ) :
    A.basicSet (z ^ i) = {z ^ i} := by
  rcases A.schurRing_infiniteCyclic_mem_dichotomy hz_gen hz_inf with hdisc | hsym
  · ext x
    simp [hdisc i x]
  · exfalso
    have hzinv : z⁻¹ ∈ A.basicSet z := by
      have h1 := (hsym 1 z⁻¹).mpr (Or.inr (by simp))
      simpa using h1
    rw [hz, Finset.mem_singleton] at hzinv
    exact false_of_inv_eq_of_not_isOfFinOrder hz_inf hzinv

/-- In an infinite cyclic group `G = ⟨z⟩`, if `A.basicSet z = {z, z⁻¹}`, then `A` is symmetric:
`A.basicSet (z ^ i) = {z ^ i, z ^ (-i)}` for all `i : ℤ`. -/
theorem basicSet_zpow_eq_pair_of_infiniteCyclic {F G : Type*} [Field F] [CharZero F] [Group G]
    [DecidableEq G] (A : SchurRing F G) {z : G} (hz_gen : Subgroup.zpowers z = ⊤)
    (hz_inf : ¬ IsOfFinOrder z) (hz : A.basicSet z = {z, z⁻¹}) (i : ℤ) :
    A.basicSet (z ^ i) = {z ^ i, z ^ (-i)} := by
  rcases A.schurRing_infiniteCyclic_dichotomy hz_gen hz_inf with hdisc | hsym
  · exfalso
    have hsing : A.basicSet z = {z} := by simpa using hdisc 1
    rw [hsing] at hz
    have hzinv : z⁻¹ ∈ ({z} : Finset G) := by
      rw [hz]
      simp
    rw [Finset.mem_singleton] at hzinv
    exact false_of_inv_eq_of_not_isOfFinOrder hz_inf hzinv
  · exact hsym i

/-- Over an infinite cyclic group `G = ⟨z⟩` in characteristic `0`, every symmetric pair
`{z ^ i, z ^ (-i)}` is an `A`-set for every Schur ring `A : SchurRing F G`. -/
theorem isASet_zpow_pair_of_infiniteCyclic {F G : Type*} [Field F] [CharZero F] [Group G]
    (A : SchurRing F G) {z : G} (hz_gen : Subgroup.zpowers z = ⊤)
    (hz_inf : ¬ IsOfFinOrder z) (i : ℤ) :
    A.IsASet ({z ^ i, z ^ (-i)} : Set G) := by
  rcases A.schurRing_infiniteCyclic_mem_dichotomy hz_gen hz_inf with hdisc | hsym
  · have hS1 : A.IsASet ({z ^ i} : Set G) := by
      have hset : ({z ^ i} : Set G) = (A.basicSet (z ^ i) : Set G) := by
        ext x; simp only [Set.mem_singleton_iff, Finset.mem_coe, hdisc i x]
      rw [hset]
      exact A.isASet_basicSet (z ^ i)
    have hS2 : A.IsASet ({z ^ (-i)} : Set G) := by
      have hset : ({z ^ (-i)} : Set G) = (A.basicSet (z ^ (-i)) : Set G) := by
        ext x; simp only [Set.mem_singleton_iff, Finset.mem_coe, hdisc (-i) x]
      rw [hset]
      exact A.isASet_basicSet (z ^ (-i))
    have hunion : ({z ^ i, z ^ (-i)} : Set G) = {z ^ i} ∪ {z ^ (-i)} := by
      ext x; simp [or_comm]
    rw [hunion]
    exact A.isASet_union hS1 hS2
  · have hset : ({z ^ i, z ^ (-i)} : Set G) = (A.basicSet (z ^ i) : Set G) := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe, hsym i x]
    rw [hset]
    exact A.isASet_basicSet (z ^ i)

end InfiniteCyclic

end Algebra.SchurRing
