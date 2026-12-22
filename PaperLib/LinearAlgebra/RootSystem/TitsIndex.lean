/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.GroupTheory.PGroup
public import TauCeti.LinearAlgebra.RootSystem.DiagramPermutations.Classical
public import TauCeti.LinearAlgebra.RootSystem.DiagramPermutations.NonSimplyLaced

import Mathlib.Data.Nat.Factors
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.LinearAlgebra.Matrix.Cartan.Basic

/-!
# Tits Indices, Diagram Symmetries, Serre Torsion Primes, and $p$-Special Elimination

Combinatorial and group-theoretic theory of Tits indices on `TauCeti.DynkinType` and
`TauCeti.DynkinType.diagramSymmetry` in Bourbaki numbering `Fin t.rank` (node `i` at `i - 1`):
coprime-part arithmetic and CRT torsion splitting, exact diagram symmetry groups and orders,
abstract Tits indices with pro-`p` outer-degree bounds, center exponents / Serre torsion primes /
dual Coxeter numbers / Rost orders, and classical & exceptional admissible Tits indices with
`p`-special elimination.
-/

public section

/-! ### Coprime-part arithmetic and CRT torsion splitting -/

namespace Nat

/-- The largest divisor of `n` coprime to `e` (`0` when `n = 0`). -/
def largestCoprimeDivisor (n e : ℕ) : ℕ :=
  if n = 0 then 0 else (n.primeFactorsList.filter fun p ↦ ¬ p ∣ e).prod
theorem largestCoprimeDivisor_def (n e : ℕ) : largestCoprimeDivisor n e =
    if n = 0 then 0 else (n.primeFactorsList.filter fun p ↦ ¬ p ∣ e).prod := (rfl)
@[simp] lemma largestCoprimeDivisor_zero_left (e : ℕ) : largestCoprimeDivisor 0 e = 0 := by
  simp [largestCoprimeDivisor]
@[simp] lemma largestCoprimeDivisor_one_left (e : ℕ) : largestCoprimeDivisor 1 e = 1 := by
  simp [largestCoprimeDivisor]

private lemma list_prod_filter_mul_not (l : List ℕ) (P : ℕ → Bool) :
    (l.filter P).prod * (l.filter fun x ↦ !P x).prod = l.prod := by
  induction l with | nil => simp | cons a t ih =>
    cases hPa : P a <;> simp only [List.filter_cons, hPa, Bool.not_false, Bool.not_true,
      List.prod_cons, ↓reduceIte, Bool.false_eq_true] <;> · rw [← ih]; ring

private lemma list_prod_coprime_left {l : List ℕ} {d : ℕ} (h : ∀ p ∈ l, d.Coprime p) :
    d.Coprime l.prod := by
  induction l with | nil => simp | cons a t ih =>
    rw [List.prod_cons]
    exact (h a (List.mem_cons_self ..)).mul_right (ih fun p hp ↦ h p (List.mem_cons_of_mem a hp))

private lemma largestCoprimeDivisor_mul_cofactor {n : ℕ} (hn : n ≠ 0) (e : ℕ) :
    largestCoprimeDivisor n e * (n.primeFactorsList.filter fun p ↦ decide (p ∣ e)).prod = n := by
  rw [largestCoprimeDivisor, ite_eq_right hn]
  simpa [Nat.prod_primeFactorsList hn, decide_not] using
    list_prod_filter_mul_not n.primeFactorsList (fun p ↦ !decide (p ∣ e))

theorem largestCoprimeDivisor_dvd (n e : ℕ) : largestCoprimeDivisor n e ∣ n := by
  by_cases hn : n = 0
  · subst hn; simp
  · exact ⟨_, (largestCoprimeDivisor_mul_cofactor hn e).symm⟩
theorem largestCoprimeDivisor_pos {n : ℕ} (hn : n ≠ 0) (e : ℕ) : 0 < largestCoprimeDivisor n e :=
  Nat.pos_of_dvd_of_pos (largestCoprimeDivisor_dvd n e) (Nat.pos_of_ne_zero hn)
theorem coprime_largestCoprimeDivisor {n : ℕ} (hn : n ≠ 0) (e : ℕ) :
    (largestCoprimeDivisor n e).Coprime e := by
  rw [largestCoprimeDivisor, ite_eq_right hn]
  exact (list_prod_coprime_left fun p hp ↦ by
    rw [List.mem_filter] at hp
    exact ((Nat.prime_of_mem_primeFactorsList hp.1).coprime_iff_not_dvd.mpr
      (by simpa using hp.2)).symm).symm
theorem dvd_largestCoprimeDivisor {n e d : ℕ} (hd : d ∣ n) (hcop : d.Coprime e) :
    d ∣ largestCoprimeDivisor n e := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hcop2 : d.Coprime (n.primeFactorsList.filter fun p ↦ decide (p ∣ e)).prod :=
      list_prod_coprime_left fun p hp ↦
        hcop.coprime_dvd_right (of_decide_eq_true (List.mem_filter.mp hp).2)
    rw [← largestCoprimeDivisor_mul_cofactor hn e] at hd; exact hcop2.dvd_of_dvd_mul_right hd
theorem largestCoprimeDivisor_mul_div (n e : ℕ) :
    largestCoprimeDivisor n e * (n / largestCoprimeDivisor n e) = n :=
  Nat.mul_div_cancel' (largestCoprimeDivisor_dvd n e)
theorem coprime_largestCoprimeDivisor_div {n : ℕ} (hn : n ≠ 0) (e : ℕ) :
    (largestCoprimeDivisor n e).Coprime (n / largestCoprimeDivisor n e) := by
  rw [Nat.div_eq_of_eq_mul_right (largestCoprimeDivisor_pos hn e)
    (largestCoprimeDivisor_mul_cofactor hn e).symm]
  exact list_prod_coprime_left fun p hp ↦ (coprime_largestCoprimeDivisor hn e).coprime_dvd_right
    (of_decide_eq_true (List.mem_filter.mp hp).2)
theorem largestCoprimeDivisor_eq_of_mul_dvd_pow {n e m c k : ℕ} (hn : n ≠ 0) (hmc : m * c = n)
    (hcop : m.Coprime e) (hc : c ∣ e ^ k) : largestCoprimeDivisor n e = m :=
  Nat.dvd_antisymm ((((coprime_largestCoprimeDivisor hn e).pow_right k).coprime_dvd_right
      hc).dvd_of_dvd_mul_right (hmc ▸ largestCoprimeDivisor_dvd n e))
    (dvd_largestCoprimeDivisor ⟨c, hmc.symm⟩ hcop)
theorem largestCoprimeDivisor_eq_of_coprime {n e : ℕ} (hcop : n.Coprime e) :
    largestCoprimeDivisor n e = n :=
  Nat.dvd_antisymm (largestCoprimeDivisor_dvd n e) (dvd_largestCoprimeDivisor dvd_rfl hcop)
@[simp] lemma largestCoprimeDivisor_one_right (n : ℕ) : largestCoprimeDivisor n 1 = n :=
  largestCoprimeDivisor_eq_of_coprime (Nat.coprime_one_right n)

end Nat

namespace AddSubgroup

open scoped AddSubgroup

/-- Canonical Chinese remainder splitting `A ≃+ A[m] × A[c]` for any `(m * c)`-torsion abelian
group `A` with `m.Coprime c`. -/
def torsionByProdEquiv {A : Type*} [AddCommGroup A] {m c : ℕ}
    (hcop : m.Coprime c) (htors : ∀ x : A, (m * c) • x = 0) :
    A ≃+ AddSubgroup.torsionBy A (m : ℤ) × AddSubgroup.torsionBy A (c : ℤ) :=
  let u : ℤ := Nat.gcdA m c; let v : ℤ := Nat.gcdB m c
  have hbez : (m : ℤ) * u + (c : ℤ) * v = 1 := by
    have h := Nat.gcd_eq_gcd_ab m c; rw [hcop.gcd_eq_one, Nat.cast_one] at h; exact h.symm
  have hmc (x : A) : ((m : ℤ) * (c : ℤ)) • x = 0 := by
    rw [← Nat.cast_mul, natCast_zsmul]; exact htors x
  { toFun := fun x ↦
      (⟨((c : ℤ) * v) • x, torsionBy.nsmul_iff.mpr <| by
          rw [← natCast_zsmul, ← mul_zsmul, show (m : ℤ) * ((c : ℤ) * v) =
            v * ((m : ℤ) * (c : ℤ)) by ring, mul_zsmul, hmc, zsmul_zero]⟩,
       ⟨((m : ℤ) * u) • x, torsionBy.nsmul_iff.mpr <| by
          rw [← natCast_zsmul, ← mul_zsmul, show (c : ℤ) * ((m : ℤ) * u) =
            u * ((m : ℤ) * (c : ℤ)) by ring, mul_zsmul, hmc, zsmul_zero]⟩)
    invFun := fun yz ↦ (yz.1 : A) + (yz.2 : A)
    left_inv := fun x ↦ by dsimp only; rw [← add_zsmul, add_comm, hbez, one_zsmul]
    right_inv := fun ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ ↦ by
      have hym : (m : ℤ) • y = 0 := by rw [natCast_zsmul]; exact torsionBy.nsmul_iff.mp hy
      have hzc : (c : ℤ) • z = 0 := by rw [natCast_zsmul]; exact torsionBy.nsmul_iff.mp hz
      ext <;> dsimp only
      · rw [zsmul_add, show ((c : ℤ) * v) • z = v • (c : ℤ) • z by rw [mul_comm, mul_zsmul],
          hzc, zsmul_zero, add_zero, show (c : ℤ) * v = 1 - u * (m : ℤ) by linarith]
        simp [sub_zsmul, mul_zsmul, hym]
      · rw [zsmul_add, show ((m : ℤ) * u) • y = u • (m : ℤ) • y by rw [mul_comm, mul_zsmul],
          hym, zsmul_zero, zero_add, show (m : ℤ) * u = 1 - v * (c : ℤ) by linarith]
        simp [sub_zsmul, mul_zsmul, hzc]
    map_add' := fun x y ↦ by
      ext <;> dsimp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add] <;> rw [zsmul_add] }

@[simp] lemma torsionByProdEquiv_symm_apply {A : Type*} [AddCommGroup A] {m c : ℕ}
    (hcop : m.Coprime c) (htors : ∀ x : A, (m * c) • x = 0)
    (yz : AddSubgroup.torsionBy A (m : ℤ) × AddSubgroup.torsionBy A (c : ℤ)) :
    (torsionByProdEquiv hcop htors).symm yz = (yz.1 : A) + (yz.2 : A) := (rfl)
theorem torsionByProdEquiv_fst_add_snd {A : Type*} [AddCommGroup A] {m c : ℕ}
    (hcop : m.Coprime c) (htors : ∀ x : A, (m * c) • x = 0) (x : A) :
    ((torsionByProdEquiv hcop htors x).1 : A) + ((torsionByProdEquiv hcop htors x).2 : A) = x :=
  (torsionByProdEquiv hcop htors).symm_apply_apply x
theorem torsionByProdEquiv_eq_of_add {A : Type*} [AddCommGroup A] {m c : ℕ}
    (hcop : m.Coprime c) (htors : ∀ x : A, (m * c) • x = 0) {x y z : A}
    (hy : m • y = 0) (hz : c • z = 0) (hadd : y + z = x) :
    ((torsionByProdEquiv hcop htors x).1 : A) = y ∧
      ((torsionByProdEquiv hcop htors x).2 : A) = z := by
  have h := (torsionByProdEquiv hcop htors).apply_symm_apply
    (⟨y, torsionBy.nsmul_iff.mpr hy⟩, ⟨z, torsionBy.nsmul_iff.mpr hz⟩)
  rw [torsionByProdEquiv_symm_apply, hadd] at h
  exact ⟨congrArg (fun p ↦ (p.1 : A)) h, congrArg (fun p ↦ (p.2 : A)) h⟩

/-- Canonical Chinese remainder splitting `A[m * c] ≃+ A[m] × A[c]` inside any `AddCommGroup A`. -/
def torsionByMulEquiv (A : Type*) [AddCommGroup A] {m c : ℕ} (hcop : m.Coprime c) :
    AddSubgroup.torsionBy A ((m * c : ℕ) : ℤ) ≃+
      AddSubgroup.torsionBy A (m : ℤ) × AddSubgroup.torsionBy A (c : ℤ) :=
  let lift (k : ℕ) (hk : k ∣ m * c) :
      AddSubgroup.torsionBy (AddSubgroup.torsionBy A ((m * c : ℕ) : ℤ)) (k : ℤ) ≃+
        AddSubgroup.torsionBy A (k : ℤ) :=
    { toFun := fun x ↦ ⟨x.val.val, torsionBy.nsmul_iff.mpr <| by
        simpa using congrArg Subtype.val (torsionBy.nsmul_iff.mp x.property)⟩
      invFun := fun x ↦ ⟨⟨x.val, torsionBy.nsmul_iff.mpr <| by
        obtain ⟨q, hq⟩ := hk; rw [hq, mul_nsmul, torsionBy.nsmul_iff.mp x.property, smul_zero]⟩,
        torsionBy.nsmul_iff.mpr <| Subtype.ext (torsionBy.nsmul_iff.mp x.property)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  (torsionByProdEquiv hcop (A := AddSubgroup.torsionBy A ((m * c : ℕ) : ℤ))
    (fun x ↦ torsionBy.nsmul x)).trans
    (AddEquiv.prodCongr (lift m (dvd_mul_right m c)) (lift c (dvd_mul_left c m)))

lemma torsionByMulEquiv_symm_apply (A : Type*) [AddCommGroup A] {m c : ℕ}
    (hcop : m.Coprime c)
    (yz : AddSubgroup.torsionBy A (m : ℤ) × AddSubgroup.torsionBy A (c : ℤ)) :
    ((torsionByMulEquiv A hcop).symm yz : A) = (yz.1 : A) + (yz.2 : A) := (rfl)

end AddSubgroup

/-! ### Diagram symmetry groups and cardinalities -/

namespace TauCeti.DynkinType

open _root_.Matrix in
private lemma mulVec_comp_eq_of_mem_diagramSymmetry {t : DynkinType} {σ : Equiv.Perm (Fin t.rank)}
    (hσ : σ ∈ t.diagramSymmetry) (v : Fin t.rank → ℤ) (hv : v ∘ σ = v) :
    (t.cartanMatrix *ᵥ v) ∘ σ = t.cartanMatrix *ᵥ v := by
  conv_rhs => rw [← mem_diagramSymmetry_iff_submatrix.mp hσ, ← hv]
  rw [Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

private lemma eq_of_involution_mul_eq_one {G : Type*} [Group G] {g σ : G}
    (hg : g ^ 2 = 1) (hmul : g * σ = 1) : σ = g := by
  calc σ = g * (g * σ) := by rw [← mul_assoc, ← pow_two, hg, one_mul]
    _ = g := by rw [hmul, mul_one]

private lemma cartanMatrix_A_neg_one_iff {n : ℕ} (i j : Fin n) :
    CartanMatrix.A n i j = -1 ↔ (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) := by
  simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]; split_ifs <;> simp_all

private lemma eq_one_of_A_fix_zero {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i j, CartanMatrix.A n (σ i) (σ j) = CartanMatrix.A n i j)
    (h0 : ∀ h : 0 < n, (σ ⟨0, h⟩ : ℕ) = 0) : σ = 1 := by
  have hadj (i j : Fin n) : ((σ i : ℕ) + 1 = (σ j : ℕ) ∨ (σ j : ℕ) + 1 = (σ i : ℕ)) ↔
      ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) := by
    rw [← cartanMatrix_A_neg_one_iff, ← cartanMatrix_A_neg_one_iff, hσ]
  have hfix : ∀ k (hk : k < n), (σ ⟨k, hk⟩ : ℕ) = k := fun k ↦ by
    induction k using Nat.strong_induction_on with | ind k ih =>
      intro hk; rcases k with _ | _ | m
      · exact h0 hk
      · have h1 := (hadj ⟨0, by omega⟩ ⟨0 + 1, hk⟩).mpr (Or.inl rfl)
        rw [h0 (by omega)] at h1; dsimp at h1 ⊢; omega
      · have h1 := (hadj ⟨m + 1, by omega⟩ ⟨m + 1 + 1, hk⟩).mpr (Or.inl rfl)
        rw [ih (m + 1) (by omega) (by omega)] at h1; rcases h1 with h1 | h1
        · omega
        · have hEq : (σ ⟨m + 1 + 1, hk⟩ : ℕ) = (σ ⟨m, by omega⟩ : ℕ) := by
            rw [ih m (by omega) (by omega)]; omega
          have := congrArg Fin.val (σ.injective (Fin.ext hEq)); dsimp at this; omega
  ext i; exact hfix i.val i.isLt

/-- For `2 ≤ n`, the diagram symmetry group of `Aₙ` is generated by `graphPermA n` of order `2`. -/
theorem diagramSymmetry_A_eq {n : ℕ} (hn : 2 ≤ n) :
    (A n).diagramSymmetry = Subgroup.zpowers (graphPermA n) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr (graphPermA_mem_diagramSymmetry n))
  intro σ hσ; change Equiv.Perm (Fin n) at σ
  have hent (i j : Fin n) : CartanMatrix.A n (σ i) (σ j) = CartanMatrix.A n i j := by
    have h := mem_diagramSymmetry_iff.mp hσ i j; rwa [cartanMatrix_A] at h
  have hadj (i j : Fin n) : ((σ i : ℕ) + 1 = (σ j : ℕ) ∨ (σ j : ℕ) + 1 = (σ i : ℕ)) ↔
      ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) := by
    rw [← cartanMatrix_A_neg_one_iff, ← cartanMatrix_A_neg_one_iff, hent]
  have h0_end : (σ ⟨0, by omega⟩ : ℕ) = 0 ∨ (σ ⟨0, by omega⟩ : ℕ) = n - 1 := by
    by_contra h; push Not at h; have hlt := (σ ⟨0, by omega⟩).isLt
    let a : Fin n := ⟨(σ ⟨0, by omega⟩ : ℕ) - 1, by omega⟩
    let b : Fin n := ⟨(σ ⟨0, by omega⟩ : ℕ) + 1, by omega⟩
    have ha := (hadj ⟨0, by omega⟩ (σ.symm a)).mp (Or.inr (by simp [a]; omega))
    have hb := (hadj ⟨0, by omega⟩ (σ.symm b)).mp (Or.inl (by simp [b]))
    have := congrArg Fin.val (σ.symm.injective (Fin.ext (by dsimp at *; omega)) : a = b)
    simp only [a, b] at this; omega
  rcases h0_end with h0 | h0
  · rw [eq_one_of_A_fix_zero hent (fun _ ↦ h0)]; exact Subgroup.one_mem _
  · have hmul : graphPermA n * σ = 1 := eq_one_of_A_fix_zero (fun i j ↦ by
        have hA := cartanMatrix_A_graphPermA n (σ i) (σ j)
        simp only [cartanMatrix_A] at hA; exact hA.trans (hent i j))
      (fun _ ↦ by simp [Equiv.Perm.mul_apply, graphPermA_apply, Fin.val_rev, h0]; omega)
    rw [eq_of_involution_mul_eq_one (graphPermA_sq n) hmul]; exact Subgroup.mem_zpowers _

theorem diagramSymmetry_A_one_eq_bot : (A 1).diagramSymmetry = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).mpr fun σ _ ↦ by
    change Equiv.Perm (Fin 1) at σ; exact Subsingleton.elim σ 1
theorem card_diagramSymmetry_A {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (A n).diagramSymmetry = 2 := by
  have h := congrArg (fun H : Subgroup (Equiv.Perm (Fin n)) ↦ Nat.card H) (diagramSymmetry_A_eq hn)
  rw [Nat.card_zpowers, orderOf_graphPermA hn] at h; exact h
theorem card_diagramSymmetry_A_one : Nat.card (A 1).diagramSymmetry = 1 := by
  rw [diagramSymmetry_A_one_eq_bot]; exact Nat.card_unique

theorem card_diagramSymmetry_B (n : ℕ) :
    Nat.card (B n).diagramSymmetry = 1 := by rw [diagramSymmetry_B_eq_bot]; exact Nat.card_unique
theorem card_diagramSymmetry_C (n : ℕ) :
    Nat.card (C n).diagramSymmetry = 1 := by rw [diagramSymmetry_C_eq_bot]; exact Nat.card_unique

private lemma eq_one_of_D_fix_stem_fork {n : ℕ} (hn : 5 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hstem : ∀ i : Fin n, 2 ≤ (i : ℕ) → σ i = i)
    (hfork : (σ ⟨0, by omega⟩ : ℕ) = 0) : σ = 1 := by
  ext i; simp only [Equiv.Perm.one_apply]
  by_cases hi : 2 ≤ (i : ℕ)
  · exact congrArg Fin.val (hstem i hi)
  · by_cases hi0 : (i : ℕ) = 0
    · have hi0' : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi0', hfork]
    · have hi1 : i = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hlt := (σ i).isLt
      have hne0 : (σ i : ℕ) ≠ 0 := fun h ↦ by
        rw [← hfork] at h
        have := congrArg Fin.val (σ.injective (Fin.ext h)); simp [hi1] at this
      have hne2 : ¬ 2 ≤ (σ i : ℕ) := fun h ↦ by
        have hEq := congrArg Fin.val (σ.injective (hstem (σ i) h))
        have hi1_val : (i : ℕ) = 1 := by omega
        rw [hi1_val] at hEq; omega
      have : (i : ℕ) = 1 := by omega
      omega

/-- For `5 ≤ n`, the diagram symmetry group of `Dₙ` is generated by `graphPermD n` of order `2`. -/
theorem diagramSymmetry_D_eq {n : ℕ} (hn : 5 ≤ n) :
    (D n).diagramSymmetry = Subgroup.zpowers (graphPermD n (by omega)) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr (graphPermD_mem_diagramSymmetry (by omega)))
  intro σ hσ; change Equiv.Perm (Fin n) at σ
  have hent (i j : Fin n) : CartanMatrix.D n (σ i) (σ j) = CartanMatrix.D n i j := by
    have h := mem_diagramSymmetry_iff.mp hσ i j; rwa [cartanMatrix_D] at h
  have hD := @CartanMatrix.D_apply_eq_neg_one_iff n
  have hadj (a b : Fin n) (h : CartanMatrix.D n a b = -1) :=
    (hD (σ a) (σ b)).mp ((hent a b).trans h)
  have hne (a b : Fin n) (hab : (a : ℕ) ≠ (b : ℕ)) : (σ a : ℕ) ≠ (σ b : ℕ) := fun h ↦
    hab (congrArg Fin.val (σ.injective (Fin.ext h)))
  have hbranch : (σ ⟨2, by omega⟩ : ℕ) = 2 := by
    have h0 := hadj ⟨2, by omega⟩ ⟨0, by omega⟩ ((hD _ _).mpr (Or.inl ⟨rfl, by dsimp; omega⟩))
    have h1 := hadj ⟨2, by omega⟩ ⟨1, by omega⟩ ((hD _ _).mpr (Or.inl ⟨rfl, by dsimp; omega⟩))
    have h3 := hadj ⟨2, by omega⟩ ⟨3, by omega⟩
      ((hD _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩))))
    have := hne ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega)
    have := hne ⟨0, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega)
    have := hne ⟨1, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega); omega
  have hnext : (σ ⟨3, by omega⟩ : ℕ) = 3 := by
    have h1 := hadj ⟨2, by omega⟩ ⟨3, by omega⟩
      ((hD _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩))))
    rw [hbranch] at h1
    have h2 := hadj ⟨3, by omega⟩ ⟨4, by omega⟩
      ((hD _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩))))
    have := hne ⟨4, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega); omega
  have hstem_k : ∀ k (hk : k < n), 2 ≤ k → (σ ⟨k, hk⟩ : ℕ) = k := fun k ↦ by
    induction k using Nat.strong_induction_on with | ind k ih =>
      intro hk hk2
      by_cases hk2' : k = 2
      · subst hk2'; exact hbranch
      · by_cases hk3 : k = 3
        · subst hk3; exact hnext
        · have hk4 : 4 ≤ k := by omega
          have h1 := hadj ⟨k - 1, by omega⟩ ⟨k, hk⟩
            ((hD _ _).mpr (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩))))
          rw [ih (k - 1) (by omega) (by omega) (by omega)] at h1
          have h2 := hne ⟨k - 2, by omega⟩ ⟨k, hk⟩ (by dsimp; omega)
          rw [ih (k - 2) (by omega) (by omega) (by omega)] at h2
          dsimp at h1 h2 ⊢; omega
  have hstem : ∀ i : Fin n, 2 ≤ (i : ℕ) → σ i = i := fun i hi ↦
    Fin.ext (hstem_k i.val i.isLt hi)
  have hfork : (σ ⟨0, by omega⟩ : ℕ) = 0 ∨ (σ ⟨0, by omega⟩ : ℕ) = 1 := by
    have h := hadj ⟨2, by omega⟩ ⟨0, by omega⟩ ((hD _ _).mpr (Or.inl ⟨rfl, by dsimp; omega⟩))
    rw [hbranch] at h; have := hne ⟨0, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega)
    rw [hnext] at this; omega
  rcases hfork with hf | hf
  · rw [eq_one_of_D_fix_stem_fork hn hstem hf]; exact Subgroup.one_mem _
  · have hmul : graphPermD n (by omega) * σ = 1 := eq_one_of_D_fix_stem_fork hn (fun i hi ↦ by
        rw [Equiv.Perm.mul_apply, hstem i hi,
          graphPermD_apply_of_ne_of_ne n (by omega) i (by omega) (by omega)])
      (by rw [Equiv.Perm.mul_apply, (Fin.ext hf : σ ⟨0, by omega⟩ = ⟨1, by omega⟩),
          graphPermD_apply_right])
    rw [eq_of_involution_mul_eq_one (graphPermD_sq n (by omega)) hmul]; exact Subgroup.mem_zpowers _

theorem card_diagramSymmetry_D {n : ℕ} (hn : 5 ≤ n) :
    Nat.card (D n).diagramSymmetry = 2 := by
  have h := congrArg (fun H : Subgroup (Equiv.Perm (Fin n)) ↦ Nat.card H) (diagramSymmetry_D_eq hn)
  rw [Nat.card_zpowers, orderOf_graphPermD n (by omega)] at h; exact h

open _root_.Matrix in
/-- A permutation of `Fin 4` is a `D₄` diagram symmetry if and only if it fixes central node `2`. -/
theorem mem_diagramSymmetry_D4_iff (σ : Equiv.Perm (Fin 4)) :
    σ ∈ (D 4).diagramSymmetry ↔ σ 2 = 2 := by
  refine ⟨fun hσ ↦ ?_, fun h2 ↦ ?_⟩
  · have h2 := congrFun (mulVec_comp_eq_of_mem_diagramSymmetry hσ (fun _ ↦ (1 : ℤ)) rfl)
      ⟨2, by decide⟩
    rw [Function.comp_apply, cartanMatrix_D] at h2
    change (CartanMatrix.D 4 *ᵥ fun _ ↦ (1 : ℤ)) (σ 2) =
      (CartanMatrix.D 4 *ᵥ fun _ ↦ (1 : ℤ)) 2 at h2
    rw [show (CartanMatrix.D 4 *ᵥ fun _ ↦ (1 : ℤ)) = ![1, 1, -1, 1] by decide] at h2
    generalize hk : σ 2 = k at h2 ⊢; fin_cases k <;> simp_all
  · let σ' : Equiv.Perm (Fin (D 4).rank) := σ; change σ' ∈ (D 4).diagramSymmetry
    rw [mem_diagramSymmetry_iff]; intro i j; change Fin 4 at i j; rw [cartanMatrix_D]
    change CartanMatrix.D 4 (σ i) (σ j) = CartanMatrix.D 4 i j
    have hD4 (a b : Fin 4) : CartanMatrix.D 4 a b =
        if a = b then 2 else if a = 2 ∨ b = 2 then -1 else 0 := by
      fin_cases a <;> fin_cases b <;> decide
    have h2_iff (a : Fin 4) : σ a = 2 ↔ a = 2 :=
      ⟨fun h ↦ σ.injective (h.trans h2.symm), fun h ↦ h ▸ h2⟩
    rw [hD4, hD4]; simp only [σ.injective.eq_iff, h2_iff]

private lemma gD4_0 : graphPermD 4 (by omega) 0 = 1 := graphPermD_apply_left 4 (by omega)
private lemma gD4_1 : graphPermD 4 (by omega) 1 = 0 := graphPermD_apply_right 4 (by omega)
private lemma mem_diagramSymmetry_D4_iff_mem_list (σ : Equiv.Perm (Fin 4)) :
    let s : Equiv.Perm (Fin 4) := graphPermD 4 (by omega); let t := trialityPermD4
    σ ∈ (D 4).diagramSymmetry ↔ σ ∈ ([1, t, t * t, s, t * s, t * t * s] : List _) := by
  intro s t; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor
  · intro hσ; have h2 : σ 2 = 2 := (mem_diagramSymmetry_D4_iff σ).mp hσ
    have hne2 (x : Fin 4) (hx : x ≠ 2) : σ x = 0 ∨ σ x = 1 ∨ σ x = 3 := by
      have h : σ x ≠ 2 := fun h ↦ hx (σ.injective (h.trans h2.symm))
      generalize hy : σ x = y at h ⊢; fin_cases y <;> simp_all
    have := σ.injective.ne (by decide : (0 : Fin 4) ≠ 1)
    have := σ.injective.ne (by decide : (0 : Fin 4) ≠ 3)
    have := σ.injective.ne (by decide : (1 : Fin 4) ≠ 3)
    rcases hne2 0 (by decide) with h0 | h0 | h0 <;> rcases hne2 1 (by decide) with h1 | h1 | h1 <;>
      rcases hne2 3 (by decide) with h3 | h3 | h3 <;> try (exfalso; simp_all; done)
    · left; ext i; fin_cases i <;> simp_all
    · right; right; right; right; left; ext i; fin_cases i <;> simp_all [s, t, gD4_0, gD4_1]
    · right; right; right; left; ext i; fin_cases i <;> simp_all [s, gD4_0, gD4_1]
    · right; right; left; ext i; fin_cases i <;> simp_all [t]
    · right; left; ext i; fin_cases i <;> simp_all [t]
    · right; right; right; right; right; ext i; fin_cases i <;> simp_all [s, t, gD4_0, gD4_1]
  · intro h; have hs : s ∈ (D 4).diagramSymmetry := graphPermD_mem_diagramSymmetry (by omega)
    have ht : t ∈ (D 4).diagramSymmetry := trialityPermD4_mem_diagramSymmetry
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact ht
    · exact Subgroup.mul_mem _ ht ht
    · exact hs
    · exact Subgroup.mul_mem _ ht hs
    · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ ht ht) hs

/-- The diagram symmetry group of `D₄` is generated by `graphPermD 4` and `trialityPermD4`. -/
theorem diagramSymmetry_D4_eq_closure :
    (D 4).diagramSymmetry = Subgroup.closure {graphPermD 4 (by omega), trialityPermD4} := by
  let H := Subgroup.closure ({graphPermD 4 (by omega), trialityPermD4} : Set (Equiv.Perm (Fin 4)))
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr <| by
    rintro _ (rfl | rfl)
    · exact graphPermD_mem_diagramSymmetry (by omega)
    · exact trialityPermD4_mem_diagramSymmetry)
  intro σ hσ; change Equiv.Perm (Fin 4) at σ
  have hs : graphPermD 4 (by omega) ∈ H := Subgroup.subset_closure (by simp)
  have ht : trialityPermD4 ∈ H := Subgroup.subset_closure (by simp)
  have hmem := (mem_diagramSymmetry_D4_iff_mem_list σ).mp hσ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact H.one_mem
  · exact ht
  · exact H.mul_mem ht ht
  · exact hs
  · exact H.mul_mem ht hs
  · exact H.mul_mem (H.mul_mem ht ht) hs

/-- The diagram symmetry group of `D₄` has cardinality `6` (isomorphic to `S₃`). -/
theorem card_diagramSymmetry_D4 : Nat.card (D 4).diagramSymmetry = 6 := by
  let s : Equiv.Perm (Fin 4) := graphPermD 4 (by omega); let t := trialityPermD4
  let l : List (Equiv.Perm (Fin 4)) := [1, t, t * t, s, t * s, t * t * s]
  have hnodup : l.Nodup := by
    simp only [l, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true, not_or]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      intro h <;> first
      | (have := congrArg (fun f : Equiv.Perm (Fin 4) ↦ f 0) h
         simp [s, t, gD4_0] at this; done)
      | (have := congrArg (fun f : Equiv.Perm (Fin 4) ↦ f 1) h; simp [s, t, gD4_1] at this)
  have hmem (σ : Equiv.Perm (Fin 4)) : σ ∈ (D 4).diagramSymmetry ↔ σ ∈ l.toFinset := by
    rw [List.mem_toFinset]; exact mem_diagramSymmetry_D4_iff_mem_list σ
  rw [show Nat.card (D 4).diagramSymmetry = Nat.card {σ : Equiv.Perm (Fin 4) // σ ∈ l.toFinset} from
      Nat.card_congr (Equiv.subtypeEquivRight hmem),
    Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup hnodup]; rfl

open _root_.Matrix in
/-- The diagram symmetry group of `E₆` is generated by `graphPermE6` of order `2`. -/
theorem diagramSymmetry_E6_eq : E6.diagramSymmetry = Subgroup.zpowers graphPermE6 := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr graphPermE6_mem_diagramSymmetry)
  intro σ hσ; change Equiv.Perm (Fin 6) at σ
  have hvec (τ : Equiv.Perm (Fin 6)) (hτ : τ ∈ E6.diagramSymmetry) :
      ((![2, 3, 0, -3, 0, 2] : Fin 6 → ℤ) ∘ τ) = ![2, 3, 0, -3, 0, 2] := by
    have h := mulVec_comp_eq_of_mem_diagramSymmetry hτ _
      (mulVec_comp_eq_of_mem_diagramSymmetry hτ (fun _ ↦ (1 : ℤ)) rfl)
    rw [cartanMatrix_E6] at h
    change (CartanMatrix.E 6 *ᵥ (CartanMatrix.E 6 *ᵥ fun _ ↦ (1 : ℤ))) ∘ τ =
      CartanMatrix.E 6 *ᵥ (CartanMatrix.E 6 *ᵥ fun _ ↦ (1 : ℤ)) at h
    rwa [show CartanMatrix.E 6 *ᵥ (CartanMatrix.E 6 *ᵥ fun _ ↦ (1 : ℤ)) = ![2, 3, 0, -3, 0, 2] by
      decide] at h
  have hstep (τ : Equiv.Perm (Fin 6)) (hτ : τ ∈ E6.diagramSymmetry) (h0 : τ 0 = 0) : τ = 1 := by
    have hv := hvec τ hτ
    have hent (i j : Fin 6) : CartanMatrix.E 6 (τ i) (τ j) = CartanMatrix.E 6 i j := by
      have h := mem_diagramSymmetry_iff.mp hτ i j; rwa [cartanMatrix_E6] at h
    have h1 : τ 1 = 1 := by
      have h := congrFun hv 1; generalize hk : τ 1 = k at h ⊢; fin_cases k <;> simp_all
    have h3 : τ 3 = 3 := by
      have h := congrFun hv 3; generalize hk : τ 3 = k at h ⊢; fin_cases k <;> simp_all
    have h5 : τ 5 = 5 := by
      have h := congrFun hv 5
      have hne : τ 5 ≠ 0 := fun h' ↦ absurd (τ.injective (h'.trans h0.symm)) (by decide)
      generalize hk : τ 5 = k at h hne ⊢; fin_cases k <;> simp_all
    have h2 : τ 2 = 2 := by
      have h := hent 0 2; rw [h0] at h
      generalize hk : τ 2 = k at h ⊢; fin_cases k <;> simp_all [CartanMatrix.E]
    have h4 : τ 4 = 4 := by
      have h := hent 5 4; rw [h5] at h
      generalize hk : τ 4 = k at h ⊢; fin_cases k <;> simp_all [CartanMatrix.E]
    ext i; fin_cases i <;> simp_all
  have h0 : σ 0 = 0 ∨ σ 0 = 5 := by
    have h := congrFun (hvec σ hσ) 0; generalize hk : σ 0 = k at h ⊢; fin_cases k <;> simp_all
  rcases h0 with h0 | h0
  · rw [hstep σ hσ h0]; exact Subgroup.one_mem _
  · have hmul : graphPermE6 * σ = 1 := hstep (graphPermE6 * σ)
      (E6.diagramSymmetry.mul_mem graphPermE6_mem_diagramSymmetry hσ) (by simp [h0])
    rw [eq_of_involution_mul_eq_one graphPermE6_sq hmul]; exact Subgroup.mem_zpowers _

theorem card_diagramSymmetry_E6 : Nat.card E6.diagramSymmetry = 2 := by
  have h := congrArg (fun H : Subgroup (Equiv.Perm (Fin 6)) ↦ Nat.card H) diagramSymmetry_E6_eq
  rw [Nat.card_zpowers, orderOf_graphPermE6] at h; exact h

open _root_.Matrix in
private lemma eq_bot_of_mulVec_iter_inj {t : DynkinType}
    (M : Matrix (Fin t.rank) (Fin t.rank) ℤ) (hM : t.cartanMatrix = M) (k : ℕ)
    (hinj : Function.Injective ((M *ᵥ ·)^[k] fun _ ↦ (1 : ℤ))) : t.diagramSymmetry = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]; intro σ hσ
  have hfix : ∀ m, ((M *ᵥ ·)^[m] fun _ ↦ (1 : ℤ)) ∘ σ = (M *ᵥ ·)^[m] fun _ ↦ (1 : ℤ) := fun m ↦ by
    induction m with | zero => rfl | succ m ih =>
      rw [Function.iterate_succ_apply', ← hM]
      exact mulVec_comp_eq_of_mem_diagramSymmetry hσ _ (hM ▸ ih)
  ext i; exact congrArg Fin.val (hinj (congrFun (hfix k) i))

theorem diagramSymmetry_E7_eq_bot : E7.diagramSymmetry = ⊥ :=
  eq_bot_of_mulVec_iter_inj (CartanMatrix.E 7) cartanMatrix_E7 3 (by decide +kernel)
theorem card_diagramSymmetry_E7 : Nat.card E7.diagramSymmetry = 1 := by
  rw [diagramSymmetry_E7_eq_bot]; exact Nat.card_unique
theorem card_diagramSymmetry_E8 : Nat.card E8.diagramSymmetry = 1 := by
  rw [diagramSymmetry_E8_eq_bot]; exact Nat.card_unique
theorem card_diagramSymmetry_F4 : Nat.card F4.diagramSymmetry = 1 := by
  rw [diagramSymmetry_F4_eq_bot]; exact Nat.card_unique
theorem card_diagramSymmetry_G2 : Nat.card G2.diagramSymmetry = 1 := by
  rw [diagramSymmetry_G2_eq_bot]; exact Nat.card_unique

theorem card_diagramSymmetry_dvd_six {t : DynkinType} (ht : t.Valid) :
    Nat.card t.diagramSymmetry ∣ 6 := by
  cases t with
  | A n =>
    rcases eq_or_lt_of_le (valid_A.mp ht) with rfl | hn
    · rw [card_diagramSymmetry_A_one]; exact one_dvd 6
    · rw [card_diagramSymmetry_A hn]; norm_num
  | D n =>
    rcases eq_or_lt_of_le (valid_D.mp ht) with rfl | hn
    · rw [card_diagramSymmetry_D4]
    · rw [card_diagramSymmetry_D hn]; norm_num
  | B n => rw [card_diagramSymmetry_B]; exact one_dvd 6
  | C n => rw [card_diagramSymmetry_C]; exact one_dvd 6
  | E6 => rw [card_diagramSymmetry_E6]; norm_num
  | E7 => rw [card_diagramSymmetry_E7]; exact one_dvd 6
  | E8 => rw [card_diagramSymmetry_E8]; exact one_dvd 6
  | F4 => rw [card_diagramSymmetry_F4]; exact one_dvd 6
  | G2 => rw [card_diagramSymmetry_G2]; exact one_dvd 6

/-! ### Abstract Tits indices and pro-`p` outer-degree bounds -/

/-- An abstract **Tits index** of Dynkin type `t`: a subgroup `starAction ≤ t.diagramSymmetry`
and a `starAction`-invariant finset of distinguished (circled) Bourbaki nodes. -/
@[ext]
structure TitsIndex (t : DynkinType) where
  /-- The image of the Galois `*`-action in `t.diagramSymmetry`. -/
  starAction : Subgroup t.diagramSymmetry
  /-- The set of distinguished (circled) vertices in Bourbaki numbering `Fin t.rank`. -/
  distinguished : Finset (Fin t.rank)
  /-- Invariance of `distinguished` under `starAction`. -/
  distinguished_invariant : ∀ g ∈ starAction, ∀ v ∈ distinguished, g.val v ∈ distinguished

/-- Constructor for an inner Tits index (`starAction = ⊥`) with distinguished set `s`. -/
@[expose] def innerTitsIndex (t : DynkinType) (s : Finset (Fin t.rank)) : TitsIndex t :=
  ⟨⊥, s, fun _ hg _ hv ↦ by rw [Subgroup.mem_bot] at hg; subst hg; exact hv⟩

namespace TitsIndex
variable {t : DynkinType}

/-- The uncircled vertices forming the Dynkin diagram of the semisimple anisotropic kernel. -/
@[expose] def anisotropicKernel (I : TitsIndex t) : Finset (Fin t.rank) :=
  Finset.univ \ I.distinguished
@[simp] lemma mem_anisotropicKernel_iff (I : TitsIndex t) (v : Fin t.rank) :
    v ∈ I.anisotropicKernel ↔ v ∉ I.distinguished := by simp [anisotropicKernel]
theorem anisotropicKernel_invariant (I : TitsIndex t) {g : t.diagramSymmetry}
    (hg : g ∈ I.starAction) {v : Fin t.rank} (hv : v ∈ I.anisotropicKernel) :
    g.val v ∈ I.anisotropicKernel := by
  rw [mem_anisotropicKernel_iff] at hv ⊢
  exact fun hm ↦ hv (by simpa using I.distinguished_invariant g⁻¹ (I.starAction.inv_mem hg) _ hm)

/-- The outer degree `|I.starAction|` (the superscript `d` in `^d Tₙ`). -/
@[expose] noncomputable def outerDegree (I : TitsIndex t) : ℕ := Nat.card I.starAction
theorem outerDegree_pos (I : TitsIndex t) : 0 < I.outerDegree := Nat.card_pos
theorem outerDegree_dvd_card_diagramSymmetry (I : TitsIndex t) :
    I.outerDegree ∣ Nat.card t.diagramSymmetry := by
  simpa [outerDegree, Subgroup.card_top] using Subgroup.card_dvd_of_le (le_top : I.starAction ≤ ⊤)

/-- A Tits index is anisotropic when no vertex is distinguished. -/
def IsAnisotropic (I : TitsIndex t) : Prop := I.distinguished = ∅
/-- A Tits index is isotropic when at least one vertex is distinguished. -/
def IsIsotropic (I : TitsIndex t) : Prop := I.distinguished.Nonempty
/-- A Tits index is quasi-split when every vertex is distinguished. -/
def IsQuasiSplit (I : TitsIndex t) : Prop := I.distinguished = Finset.univ
/-- A Tits index is of inner type when `starAction = ⊥`. -/
def IsInner (I : TitsIndex t) : Prop := I.starAction = ⊥
/-- A Tits index is split when it is both inner and quasi-split. -/
def IsSplit (I : TitsIndex t) : Prop := I.IsInner ∧ I.IsQuasiSplit
@[simp] lemma isAnisotropic_iff (I : TitsIndex t) : I.IsAnisotropic ↔ I.distinguished = ∅ := Iff.rfl
@[simp] lemma isIsotropic_iff (I : TitsIndex t) :
    I.IsIsotropic ↔ I.distinguished.Nonempty := Iff.rfl
@[simp] lemma isQuasiSplit_iff (I : TitsIndex t) :
    I.IsQuasiSplit ↔ I.distinguished = Finset.univ := Iff.rfl
@[simp] lemma isInner_iff (I : TitsIndex t) : I.IsInner ↔ I.starAction = ⊥ := Iff.rfl
@[simp] lemma isSplit_iff (I : TitsIndex t) :
    I.IsSplit ↔ I.starAction = ⊥ ∧ I.distinguished = Finset.univ := Iff.rfl
lemma isIsotropic_iff_not_isAnisotropic (I : TitsIndex t) :
    I.IsIsotropic ↔ ¬ I.IsAnisotropic := Finset.ne_empty_iff_nonempty.symm
lemma isInner_iff_outerDegree_eq_one (I : TitsIndex t) :
    I.IsInner ↔ I.outerDegree = 1 := by rw [isInner_iff, outerDegree, Subgroup.card_eq_one]

/-- The `I.starAction`-orbit of a vertex `v : Fin t.rank`. -/
noncomputable def starOrbit (I : TitsIndex t) (v : Fin t.rank) : Finset (Fin t.rank) := by
  classical exact Finset.univ.filter fun w ↦ ∃ g : I.starAction, g.val.val v = w
lemma mem_starOrbit_iff (I : TitsIndex t) (v w : Fin t.rank) :
    w ∈ I.starOrbit v ↔ ∃ g : I.starAction, g.val.val v = w := by classical simp [starOrbit]
lemma self_mem_starOrbit (I : TitsIndex t) (v : Fin t.rank) : v ∈ I.starOrbit v :=
  (I.mem_starOrbit_iff v v).mpr ⟨1, rfl⟩
lemma starOrbit_eq_of_mem (I : TitsIndex t) {v w : Fin t.rank} (hw : w ∈ I.starOrbit v) :
    I.starOrbit w = I.starOrbit v := by
  obtain ⟨g, rfl⟩ := (I.mem_starOrbit_iff v w).mp hw; ext u; simp only [mem_starOrbit_iff]
  exact ⟨fun ⟨h, hEq⟩ ↦ ⟨h * g, hEq⟩, fun ⟨h, hEq⟩ ↦ ⟨h * g⁻¹, by simpa using hEq⟩⟩
/-- The finset of `I.starAction`-orbits in `I.distinguished`. -/
noncomputable def distinguishedOrbits (I : TitsIndex t) : Finset (Finset (Fin t.rank)) := by
  classical exact I.distinguished.image I.starOrbit
/-- The relative rank of `I` (number of distinguished `starAction`-orbits). -/
noncomputable def relativeRank (I : TitsIndex t) : ℕ := I.distinguishedOrbits.card
theorem relativeRank_eq_zero_iff (I : TitsIndex t) : I.relativeRank = 0 ↔ I.IsAnisotropic := by
  classical simp [relativeRank, distinguishedOrbits, isAnisotropic_iff]
theorem relativeRank_eq_card_of_isInner (I : TitsIndex t) (hI : I.IsInner) :
    I.relativeRank = I.distinguished.card := by
  classical
  have horb : I.starOrbit = fun v ↦ ({v} : Finset (Fin t.rank)) := funext fun v ↦ by
    ext w; rw [mem_starOrbit_iff, Finset.mem_singleton]
    refine ⟨fun ⟨⟨g, hg⟩, hgv⟩ ↦ ?_, fun h ↦ ⟨1, h.symm⟩⟩
    rw [hI, Subgroup.mem_bot] at hg; simp [hg] at hgv; exact hgv.symm
  rw [relativeRank, distinguishedOrbits, horb]
  exact Finset.card_image_of_injective _ (fun _ _ h ↦ Finset.singleton_injective h)
theorem relativeRank_eq_card_of_reps (I : TitsIndex t) (R : Finset (Fin t.rank))
    (hRsub : R ⊆ I.distinguished) (hcover : ∀ v ∈ I.distinguished, ∃ r ∈ R, v ∈ I.starOrbit r)
    (hdisj : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ∈ I.starOrbit r₂ → r₁ = r₂) : I.relativeRank = R.card := by
  classical
  have himg : I.distinguishedOrbits = R.image I.starOrbit := by
    ext O; simp only [distinguishedOrbits, Finset.mem_image]
    exact ⟨fun ⟨v, hv, hO⟩ ↦ let ⟨r, hr, hvr⟩ := hcover v hv
        ⟨r, hr, (I.starOrbit_eq_of_mem hvr).symm.trans hO⟩, fun ⟨r, hr, hO⟩ ↦ ⟨r, hRsub hr, hO⟩⟩
  rw [relativeRank, himg]
  exact Finset.card_image_of_injOn fun r₁ hr₁ r₂ hr₂ hEq ↦
    hdisj r₁ hr₁ r₂ hr₂ (hEq ▸ I.self_mem_starOrbit r₁)

/-- Base-change refinement `I₁.Refines I₂`: smaller `*`-action and larger distinguished set. -/
def Refines (I₁ I₂ : TitsIndex t) : Prop :=
  I₂.starAction ≤ I₁.starAction ∧ I₁.distinguished ⊆ I₂.distinguished
@[simp] lemma refines_iff (I₁ I₂ : TitsIndex t) :
    I₁.Refines I₂ ↔ I₂.starAction ≤ I₁.starAction ∧ I₁.distinguished ⊆ I₂.distinguished := Iff.rfl
theorem refines_refl (I : TitsIndex t) : I.Refines I := ⟨le_rfl, Finset.Subset.rfl⟩
theorem refines_trans {I₁ I₂ I₃ : TitsIndex t} (h₁₂ : I₁.Refines I₂) (h₂₃ : I₂.Refines I₃) :
    I₁.Refines I₃ := ⟨h₂₃.1.trans h₁₂.1, h₁₂.2.trans h₂₃.2⟩
theorem refines_antisymm {I₁ I₂ : TitsIndex t} (h₁₂ : I₁.Refines I₂) (h₂₁ : I₂.Refines I₁) :
    I₁ = I₂ := TitsIndex.ext (le_antisymm h₂₁.1 h₁₂.1) (Finset.Subset.antisymm h₁₂.2 h₂₁.2)
theorem Refines.outerDegree_dvd {I₁ I₂ : TitsIndex t} (h : I₁.Refines I₂) :
    I₂.outerDegree ∣ I₁.outerDegree := Subgroup.card_dvd_of_le h.1
theorem Refines.relativeRank_le {I₁ I₂ : TitsIndex t} (h : I₁.Refines I₂) :
    I₁.relativeRank ≤ I₂.relativeRank := by
  classical
  suffices hle : I₁.distinguishedOrbits.card ≤ (I₁.distinguished.image I₂.starOrbit).card from
    hle.trans (Finset.card_le_card (Finset.image_subset_image h.2))
  refine Finset.card_le_card_of_surjOn
    (fun O ↦ if hO : O.Nonempty then I₁.starOrbit hO.choose else ∅) fun O₁ hO₁ ↦ ?_
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hO₁
  refine ⟨I₂.starOrbit v, Finset.mem_image_of_mem _ hv, ?_⟩
  have hne : (I₂.starOrbit v).Nonempty := ⟨v, I₂.self_mem_starOrbit v⟩
  simp only [hne, ↓reduceDIte]
  obtain ⟨⟨g, hg⟩, hgv⟩ := (I₂.mem_starOrbit_iff v _).mp hne.choose_spec
  exact I₁.starOrbit_eq_of_mem ((I₁.mem_starOrbit_iff v _).mpr ⟨⟨g, h.1 hg⟩, hgv⟩)

/-- An isomorphism of Tits indices via a conjugating diagram symmetry. -/
structure Iso (I₁ I₂ : TitsIndex t) where
  /-- The conjugating diagram symmetry. -/
  perm : t.diagramSymmetry
  /-- Conjugation carries `I₁.starAction` onto `I₂.starAction`. -/
  starAction_eq : Subgroup.map (MulAut.conj perm).toMonoidHom I₁.starAction = I₂.starAction
  /-- `perm` carries `I₁.distinguished` onto `I₂.distinguished`. -/
  distinguished_eq : I₁.distinguished.image perm.val = I₂.distinguished
/-- The identity Tits-index isomorphism. -/
def Iso.refl (I : TitsIndex t) : Iso I I := ⟨1, by ext; simp, by ext; simp⟩
/-- The inverse of a Tits-index isomorphism. -/
def Iso.symm {I₁ I₂ : TitsIndex t} (e : Iso I₁ I₂) : Iso I₂ I₁ :=
  ⟨e.perm⁻¹, by
    rw [← e.starAction_eq, Subgroup.map_map]; ext g
    simp only [Subgroup.mem_map, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact ⟨by rintro ⟨x, hx, rfl⟩; simpa [mul_assoc] using hx,
      fun hg ↦ ⟨g, hg, by simp [mul_assoc]⟩⟩,
   by rw [← e.distinguished_eq, Finset.image_image]; ext; simp⟩
/-- Composition of Tits-index isomorphisms. -/
def Iso.trans {I₁ I₂ I₃ : TitsIndex t} (e₁ : Iso I₁ I₂) (e₂ : Iso I₂ I₃) : Iso I₁ I₃ :=
  ⟨e₂.perm * e₁.perm, by
    rw [← e₂.starAction_eq, ← e₁.starAction_eq, Subgroup.map_map]; ext g
    simp only [Subgroup.mem_map, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      mul_inv_rev, mul_assoc],
   by rw [← e₂.distinguished_eq, ← e₁.distinguished_eq, Finset.image_image]; rfl⟩
theorem Iso.outerDegree_eq {I₁ I₂ : TitsIndex t} (e : Iso I₁ I₂) :
    I₁.outerDegree = I₂.outerDegree := by
  rw [outerDegree, outerDegree, ← e.starAction_eq]
  exact Nat.card_congr (Subgroup.equivMapOfInjective I₁.starAction
    (MulAut.conj e.perm).toMonoidHom (MulAut.conj e.perm).injective).toEquiv
theorem Iso.relativeRank_eq {I₁ I₂ : TitsIndex t} (e : Iso I₁ I₂) :
    I₁.relativeRank = I₂.relativeRank := by
  classical
  have horb (v : Fin t.rank) : I₂.starOrbit (e.perm.val v) = (I₁.starOrbit v).image e.perm.val := by
    ext w; simp only [mem_starOrbit_iff, Finset.mem_image]
    refine ⟨?_, fun ⟨u, ⟨⟨h, hh⟩, hu⟩, hwu⟩ ↦ ⟨⟨(MulAut.conj e.perm) h,
        e.starAction_eq ▸ Subgroup.mem_map_of_mem _ hh⟩, by simp [MulAut.conj_apply, hu, hwu]⟩⟩
    rintro ⟨⟨g, hg⟩, rfl⟩; rw [← e.starAction_eq, Subgroup.mem_map] at hg
    obtain ⟨h, hh, rfl⟩ := hg; exact ⟨h.val v, ⟨⟨h, hh⟩, rfl⟩, by simp [MulAut.conj_apply]⟩
  have himg : I₂.distinguishedOrbits =
      I₁.distinguishedOrbits.image (fun O : Finset (Fin t.rank) ↦ O.image e.perm.val) := by
    rw [distinguishedOrbits, distinguishedOrbits, ← e.distinguished_eq, Finset.image_image,
      Finset.image_image]; exact Finset.image_congr fun v _ ↦ horb v
  rw [relativeRank, relativeRank, himg]
  refine (Finset.card_image_of_injective _ (f := fun O : Finset (Fin t.rank) ↦ O.image e.perm.val)
    fun O₁ O₂ hEq ↦ ?_).symm
  ext v; simpa [Finset.mem_image, e.perm.val.injective.eq_iff] using
    Finset.ext_iff.mp hEq (e.perm.val v)

end TitsIndex

/-- **Pro-`p` outer-degree theorem**: the image of any homomorphism from a `p`-group into
`t.diagramSymmetry` has cardinality a power of `p`. -/
theorem exists_card_range_eq_prime_pow {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) {t : DynkinType} (φ : G →* t.diagramSymmetry) :
    ∃ k : ℕ, Nat.card φ.range = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  exact (IsPGroup.iff_card).mp (hG.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective)
theorem TitsIndex.outerDegree_ne_two_and_six_of_odd_prime {t : DynkinType} (I : TitsIndex t)
    {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : I.outerDegree = p ^ k) :
    I.outerDegree ≠ 2 ∧ I.outerDegree ≠ 6 := by
  have hnot2 (hdvd : 2 ∣ p ^ k) : False :=
    hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow hdvd)).symm
  exact ⟨fun h2 ↦ hnot2 (by rw [← hk, h2]), fun h6 ↦ hnot2 (by rw [← hk, h6]; norm_num)⟩
theorem TitsIndex.outerDegree_ne_three_and_six_of_two {t : DynkinType} (I : TitsIndex t)
    {k : ℕ} (hk : I.outerDegree = 2 ^ k) : I.outerDegree ≠ 3 ∧ I.outerDegree ≠ 6 := by
  have hnot3 (hdvd : 3 ∣ 2 ^ k) : False := by
    have := (by decide : Nat.Prime 3).dvd_of_dvd_pow hdvd; omega
  exact ⟨fun h3 ↦ hnot3 (by rw [← hk, h3]), fun h6 ↦ hnot3 (by rw [← hk, h6]; norm_num)⟩
theorem TitsIndex.isInner_of_prime_ge_five {t : DynkinType} (ht : t.Valid) (I : TitsIndex t)
    {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : I.outerDegree = p ^ k) : I.IsInner := by
  rw [TitsIndex.isInner_iff_outerDegree_eq_one, hk]
  have hdvd : p ^ k ∣ 6 :=
    hk ▸ I.outerDegree_dvd_card_diagramSymmetry.trans (card_diagramSymmetry_dvd_six ht)
  rcases k with _ | k'
  · simp
  · exfalso; have hp6 : p ∣ 6 := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero k')) hdvd
    have := Nat.le_of_dvd (by decide) hp6
    rcases (by omega : p = 5 ∨ p = 6) with rfl | rfl
    · exact absurd hp6 (by decide)
    · exact absurd hp (by decide)

/-! ### Center exponents, Serre torsion primes, dual Coxeter numbers, and Rost orders -/

/-- The exponent of the simply connected center `Z(G̃)` (`2` for even `Dₙ`, `4` for odd `Dₙ`). -/
@[expose] def centerExponent : DynkinType → ℕ
  | .A n => n + 1 | .B _ => 2 | .C _ => 2 | .D n => if Even n then 2 else 4
  | .E6 => 3 | .E7 => 2 | .E8 => 1 | .F4 => 1 | .G2 => 1
/-- The order (connection index `|det C(t)|`) of the simply connected center `Z(G̃)`. -/
@[expose] def centerOrder : DynkinType → ℕ
  | .A n => n + 1 | .B _ => 2 | .C _ => 2 | .D _ => 4
  | .E6 => 3 | .E7 => 2 | .E8 => 1 | .F4 => 1 | .G2 => 1
theorem centerExponent_D_five : (D 5).centerExponent = 4 := by decide
theorem centerExponent_pos (t : DynkinType) : 0 < t.centerExponent := by
  cases t with | D n => simp only [centerExponent]; split_ifs <;> omega | _ => simp [centerExponent]
theorem centerExponent_dvd_centerOrder (t : DynkinType) : t.centerExponent ∣ t.centerOrder := by
  cases t with
  | D n => simp only [centerExponent, centerOrder]; split_ifs <;> norm_num
  | _ => simp [centerExponent, centerOrder]
theorem prime_dvd_centerExponent_iff (t : DynkinType) {p : ℕ} (hp : p.Prime) :
    p ∣ t.centerExponent ↔ p ∣ t.centerOrder := by
  refine ⟨fun h ↦ h.trans (centerExponent_dvd_centerOrder t), fun h ↦ ?_⟩
  cases t with
  | D n => simp only [centerExponent, centerOrder] at h ⊢
           have := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h); split_ifs <;> assumption
  | _ => simpa [centerExponent, centerOrder] using h

/-- Serre's finite set `S(G)` of torsion primes for `t`. -/
@[expose] def serrePrimes : DynkinType → Finset ℕ
  | .A n => insert 2 (n + 1).primeFactors | .B _ | .C _ | .G2 => {2}
  | .D n => if n = 4 then {2, 3} else {2} | .F4 | .E6 | .E7 => {2, 3} | .E8 => {2, 3, 5}
theorem prime_of_mem_serrePrimes {t : DynkinType} {p : ℕ} (hp : p ∈ t.serrePrimes) : p.Prime := by
  cases t with
  | A n => simp only [serrePrimes, Finset.mem_insert, Nat.mem_primeFactors] at hp
           rcases hp with rfl | ⟨hpr, _, _⟩ <;> [exact Nat.prime_two; exact hpr]
  | D n => simp only [serrePrimes] at hp; split_ifs at hp <;>
           · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
             rcases hp with rfl | rfl <;> decide
  | B _ | C _ | G2 | F4 | E6 | E7 | E8 =>
    simp only [serrePrimes, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> decide

theorem mem_serrePrimes_of_prime_dvd_centerExponent (t : DynkinType) {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ t.centerExponent) : p ∈ t.serrePrimes := by
  cases t with
  | A n => exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hp, hdvd, Nat.succ_ne_zero n⟩)
  | B _ | C _ | E7 =>
    simp only [centerExponent] at hdvd
    have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd; simp [h2, serrePrimes]
  | D n =>
    have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hdvd.trans (centerExponent_dvd_centerOrder (.D n))))
    simp only [h2, serrePrimes]; split_ifs <;> simp
  | E6 =>
    simp only [centerExponent] at hdvd
    have h3 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hdvd; simp [h3, serrePrimes]
  | E8 | F4 | G2 => exact absurd hdvd hp.not_dvd_one

theorem mem_serrePrimes_of_prime_dvd_card_diagramSymmetry {t : DynkinType} (ht : t.Valid)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card t.diagramSymmetry) : p ∈ t.serrePrimes := by
  cases t with
  | A n =>
    rcases eq_or_lt_of_le (valid_A.mp ht) with rfl | hn
    · rw [card_diagramSymmetry_A_one] at hdvd; exact absurd hdvd hp.not_dvd_one
    · rw [card_diagramSymmetry_A hn] at hdvd
      have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd; simp [h2, serrePrimes]
  | D n =>
    rcases eq_or_lt_of_le (valid_D.mp ht) with rfl | hn
    · rw [card_diagramSymmetry_D4] at hdvd
      have := Nat.le_of_dvd (by decide) hdvd; have := hp.two_le
      interval_cases p
      · simp [serrePrimes]
      · simp [serrePrimes]
      · exact absurd hp (by decide)
      · exact absurd hdvd (by decide)
      · exact absurd hp (by decide)
    · rw [card_diagramSymmetry_D hn] at hdvd
      have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd
      simp only [h2, serrePrimes]; split_ifs <;> simp
  | E6 => rw [card_diagramSymmetry_E6] at hdvd
          have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd; simp [h2, serrePrimes]
  | B n => rw [card_diagramSymmetry_B] at hdvd; exact absurd hdvd hp.not_dvd_one
  | C n => rw [card_diagramSymmetry_C] at hdvd
           exact absurd hdvd hp.not_dvd_one
  | E7 => rw [card_diagramSymmetry_E7] at hdvd; exact absurd hdvd hp.not_dvd_one
  | E8 => rw [card_diagramSymmetry_E8] at hdvd; exact absurd hdvd hp.not_dvd_one
  | F4 => rw [card_diagramSymmetry_F4] at hdvd; exact absurd hdvd hp.not_dvd_one
  | G2 => rw [card_diagramSymmetry_G2] at hdvd; exact absurd hdvd hp.not_dvd_one

/-- Primes `p` for which an anisotropic simple group of type `^d t` exists over a `p`-special
field. -/
@[expose] def anisotropicPrimes : DynkinType → ℕ → Finset ℕ
  | .A n, 1 => if (n + 1).primeFactors.card = 1 then (n + 1).primeFactors else ∅
  | .A _, 2 | .B _, 1 | .C _, 1 | .D _, 1 | .D _, 2 | .G2, 1 | .E6, 2 | .E7, 1 => {2}
  | .D n, 3 => if n = 4 then {3} else ∅
  | .F4, 1 => {2, 3} | .E6, 1 => {3} | .E8, 1 => {2, 3, 5} | _, _ => ∅
theorem anisotropicPrimes_subset_serrePrimes (t : DynkinType) (d : ℕ) :
    t.anisotropicPrimes d ⊆ t.serrePrimes := by
  cases t with
  | A n => match d with
    | 1 => simp only [anisotropicPrimes, serrePrimes]
           split_ifs <;> [exact Finset.subset_insert 2 _; exact Finset.empty_subset _]
    | 2 => intro p hp; simp only [anisotropicPrimes, Finset.mem_singleton] at hp
           simp [hp, serrePrimes]
    | 0 | _ + 3 => exact Finset.empty_subset _
  | B _ | C _ => match d with
    | 1 => exact Finset.Subset.rfl | 0 | _ + 2 => exact Finset.empty_subset _
  | D n => match d with
    | 1 | 2 => intro p hp; simp only [anisotropicPrimes, Finset.mem_singleton] at hp
               simp only [hp, serrePrimes]; split_ifs <;> simp
    | 3 => intro p hp; simp only [anisotropicPrimes] at hp; split_ifs at hp with h4
           · subst h4; simp only [Finset.mem_singleton] at hp; simp [hp, serrePrimes]
           · simp at hp
    | 0 | _ + 4 => exact Finset.empty_subset _
  | G2 | F4 | E6 | E7 | E8 =>
    match d with | 1 | 2 => decide | 0 | _ + 3 => exact Finset.empty_subset _

/-- The dual Coxeter number `h∨(t)` of a simple Dynkin type `t`. -/
@[expose] def dualCoxeter : DynkinType → ℕ
  | .A n => n + 1 | .B n => 2 * n - 1 | .C n => n + 1 | .D n => 2 * n - 2
  | .E6 => 12 | .E7 => 18 | .E8 => 30 | .F4 => 9 | .G2 => 4
/-- The Dynkin index `n_{G̃}` (Rost-invariant order) of the quasi-split simply connected group
of type `^d t`. -/
@[expose] def rostOrder : DynkinType → ℕ → ℕ
  | .A _, 1 | .B 2, 1 | .C _, 1 => 1 | .A n, 2 => if 2 ≤ n then 2 else 0
  | .B _, 1 | .D _, 1 | .D _, 2 | .G2, 1 => 2 | .D 4, 3 | .D 4, 6 | .F4, 1 | .E6, 1 => 6
  | .E6, 2 | .E7, 1 => 12 | .E8, 1 => 60 | _, _ => 0

@[simp] lemma centerExponent_A (n : ℕ) : (A n).centerExponent = n + 1 := rfl
@[simp] lemma centerExponent_B (n : ℕ) : (B n).centerExponent = 2 := rfl
@[simp] lemma centerExponent_C (n : ℕ) : (C n).centerExponent = 2 := rfl
@[simp] lemma centerExponent_D (n : ℕ) : (D n).centerExponent = if Even n then 2 else 4 := rfl
@[simp] lemma centerExponent_E6 : E6.centerExponent = 3 := rfl
@[simp] lemma centerExponent_E7 : E7.centerExponent = 2 := rfl
@[simp] lemma centerExponent_E8 : E8.centerExponent = 1 := rfl
@[simp] lemma centerExponent_F4 : F4.centerExponent = 1 := rfl
@[simp] lemma centerExponent_G2 : G2.centerExponent = 1 := rfl
@[simp] lemma serrePrimes_A (n : ℕ) : (A n).serrePrimes = insert 2 (n + 1).primeFactors := rfl
@[simp] lemma serrePrimes_B (n : ℕ) : (B n).serrePrimes = {2} := rfl
@[simp] lemma serrePrimes_C (n : ℕ) : (C n).serrePrimes = {2} := rfl
@[simp] lemma serrePrimes_D (n : ℕ) : (D n).serrePrimes = if n = 4 then {2, 3} else {2} := rfl
@[simp] lemma serrePrimes_E6 : E6.serrePrimes = {2, 3} := rfl
@[simp] lemma serrePrimes_E7 : E7.serrePrimes = {2, 3} := rfl
@[simp] lemma serrePrimes_E8 : E8.serrePrimes = {2, 3, 5} := rfl
@[simp] lemma serrePrimes_F4 : F4.serrePrimes = {2, 3} := rfl
@[simp] lemma serrePrimes_G2 : G2.serrePrimes = {2} := rfl
@[simp] lemma dualCoxeter_A (n : ℕ) : (A n).dualCoxeter = n + 1 := rfl
@[simp] lemma dualCoxeter_B (n : ℕ) : (B n).dualCoxeter = 2 * n - 1 := rfl
@[simp] lemma dualCoxeter_C (n : ℕ) : (C n).dualCoxeter = n + 1 := rfl
@[simp] lemma dualCoxeter_D (n : ℕ) : (D n).dualCoxeter = 2 * n - 2 := rfl
@[simp] lemma dualCoxeter_E6 : E6.dualCoxeter = 12 := rfl
@[simp] lemma dualCoxeter_E7 : E7.dualCoxeter = 18 := rfl
@[simp] lemma dualCoxeter_E8 : E8.dualCoxeter = 30 := rfl
@[simp] lemma dualCoxeter_F4 : F4.dualCoxeter = 9 := rfl
@[simp] lemma dualCoxeter_G2 : G2.dualCoxeter = 4 := rfl

theorem largestCoprimeDivisor_rostOrder_outerA_even {k : ℕ} (hk : 1 ≤ k) :
    Nat.largestCoprimeDivisor ((A (2 * k)).rostOrder 2) (A (2 * k)).centerExponent = 2 := by
  simp only [rostOrder, ite_eq_left (show 2 ≤ 2 * k by omega), centerExponent]
  exact Nat.largestCoprimeDivisor_eq_of_coprime (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
theorem largestCoprimeDivisor_rostOrder_outerA_odd {k : ℕ} (hk : 1 ≤ k) :
    Nat.largestCoprimeDivisor ((A (2 * k + 1)).rostOrder 2) (A (2 * k + 1)).centerExponent = 1 := by
  simp only [rostOrder, ite_eq_left (show 2 ≤ 2 * k + 1 by omega), centerExponent]
  exact Nat.largestCoprimeDivisor_eq_of_mul_dvd_pow (c := 2) (k := 1) (by decide) (one_mul 2)
    (Nat.coprime_one_left _) (by rw [pow_one]; exact ⟨k + 1, by ring⟩)
theorem largestCoprimeDivisor_rostOrder_outer_exceptional :
    Nat.largestCoprimeDivisor ((D 4).rostOrder 3) (D 4).centerExponent = 3 ∧
    Nat.largestCoprimeDivisor ((D 4).rostOrder 6) (D 4).centerExponent = 3 ∧
    Nat.largestCoprimeDivisor (E6.rostOrder 2) E6.centerExponent = 4 ∧
    Nat.gcd (2 * E6.dualCoxeter) 300 = 12 :=
  ⟨Nat.largestCoprimeDivisor_eq_of_mul_dvd_pow (c := 2) (k := 1) (by decide) rfl (by decide)
      (by decide),
   Nat.largestCoprimeDivisor_eq_of_mul_dvd_pow (c := 2) (k := 1) (by decide) rfl (by decide)
      (by decide),
   Nat.largestCoprimeDivisor_eq_of_mul_dvd_pow (c := 3) (k := 1) (by decide) rfl (by decide)
      (by decide), by decide⟩
theorem largestCoprimeDivisor_rostOrder_inner_exceptional :
    Nat.largestCoprimeDivisor (G2.rostOrder 1) G2.centerExponent = 2 ∧
    Nat.largestCoprimeDivisor (F4.rostOrder 1) F4.centerExponent = 6 ∧
    Nat.largestCoprimeDivisor (E6.rostOrder 1) E6.centerExponent = 2 ∧
    Nat.largestCoprimeDivisor (E7.rostOrder 1) E7.centerExponent = 3 ∧
    Nat.largestCoprimeDivisor (E8.rostOrder 1) E8.centerExponent = 60 :=
  ⟨Nat.largestCoprimeDivisor_one_right 2, Nat.largestCoprimeDivisor_one_right 6,
   Nat.largestCoprimeDivisor_eq_of_mul_dvd_pow (c := 3) (k := 1) (by decide) rfl (by decide)
      (by decide),
   Nat.largestCoprimeDivisor_eq_of_mul_dvd_pow (c := 4) (k := 2) (by decide) rfl (by decide)
      (by decide), Nat.largestCoprimeDivisor_one_right 60⟩

/-! ### Classical Tits-index constructors and relative ranks -/

private lemma zpow_involution_cases {G : Type*} [Group G] {x : G} (hx : x ^ 2 = 1) (m : ℤ) :
    x ^ m = 1 ∨ x ^ m = x := by
  rcases Int.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · left; rw [← two_mul, zpow_mul, zpow_ofNat, hx, one_zpow]
  · right; rw [zpow_add, zpow_mul, zpow_ofNat, hx, one_zpow, one_mul, zpow_one]

private def stepSet (n d r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ d ∣ i.val + 1 ∧ i.val + 1 ≤ r * d

private lemma card_stepSet {n d r : ℕ} (hd : 0 < d) (hr : r * d ≤ n) :
    (stepSet n d r).card = r := by
  let f : Fin r → Fin n := fun k ↦ ⟨(k.val + 1) * d - 1, by
    have h1 : (k.val + 1) * d ≤ r * d := Nat.mul_le_mul_right d k.isLt
    have h2 : 0 < (k.val + 1) * d := Nat.mul_pos (Nat.add_one_pos k.val) hd; omega⟩
  have hbij : Finset.univ.image f = stepSet n d r := by
    ext i; simp only [stepSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨?_, fun ⟨⟨q, hq⟩, hle⟩ ↦ ?_⟩
    · rintro ⟨k, rfl⟩; have hpos : 0 < (k.val + 1) * d := Nat.mul_pos (Nat.add_one_pos k.val) hd
      rw [show (f k).val + 1 = (k.val + 1) * d by dsimp [f]; omega]
      exact ⟨dvd_mul_left d _, Nat.mul_le_mul_right d k.isLt⟩
    · have hqpos : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
      have hqle : q ≤ r := by
        by_contra hgt; have := Nat.mul_le_mul_right d (show r + 1 ≤ q by omega)
        have : (r + 1) * d = r * d + d := by ring
        have : d * q = q * d := mul_comm d q; omega
      refine ⟨⟨q - 1, by omega⟩, Fin.ext ?_⟩
      dsimp [f]; have : (q - 1 + 1) * d = d * q := by rw [Nat.sub_add_cancel hqpos, mul_comm]
      omega
  rw [← hbij, Finset.card_image_of_injective _ fun a b hab ↦ ?_, Finset.card_fin]
  have hval := congrArg Fin.val hab; dsimp [f] at hval
  have := Nat.mul_pos (Nat.add_one_pos a.val) hd; have := Nat.mul_pos (Nat.add_one_pos b.val) hd
  exact Fin.ext (by
    have := Nat.eq_of_mul_eq_mul_right hd (by omega : (a.val + 1) * d = (b.val + 1) * d); omega)

private def outerElemA (n : ℕ) : (A n).diagramSymmetry :=
  ⟨graphPermA n, graphPermA_mem_diagramSymmetry n⟩
private lemma outerElemA_sq (n : ℕ) : outerElemA n ^ 2 = 1 := Subtype.ext (graphPermA_sq n)
private lemma outerElemA_val (n : ℕ) (v : Fin (A n).rank) :
    ((outerElemA n).val v).val = n - 1 - v.val := by
  let v' : Fin n := ⟨v.val, v.isLt⟩; have hlt : v.val < n := v.isLt
  exact (congrArg Fin.val (graphPermA_apply n v')).trans (by simp [v', Fin.val_rev]; omega)
private def outerElemD (n : ℕ) (hn : 4 ≤ n) : (D n).diagramSymmetry :=
  ⟨graphPermD n (by omega), graphPermD_mem_diagramSymmetry hn⟩
private lemma outerElemD_sq (n : ℕ) (hn : 4 ≤ n) : outerElemD n hn ^ 2 = 1 :=
  Subtype.ext (graphPermD_sq n (by omega))
private lemma outerElemD_val {n : ℕ} (hn : 4 ≤ n) (v : Fin (D n).rank) :
    ((outerElemD n hn).val v).val =
      if v.val = 0 then 1 else if v.val = 1 then 0 else v.val := by
  let v' : Fin n := ⟨v.val, v.isLt⟩; change (graphPermD n (by omega) v').val = _
  by_cases h0 : v.val = 0
  · rw [ite_eq_left h0, (Fin.ext h0 : v' = ⟨0, by omega⟩), graphPermD_apply_left]
  · by_cases h1 : v.val = 1
    · rw [ite_eq_right h0, ite_eq_left h1, (Fin.ext h1 : v' = ⟨1, by omega⟩),
        graphPermD_apply_right]
    · rw [ite_eq_right h0, ite_eq_right h1, graphPermD_apply_of_ne_of_ne n (by omega) v' h0 h1]

/-- Classical inner Tits index `¹Aₙ,ᵣ^(d)` circling every `d`-th Bourbaki vertex. -/
def titsIndexInnerA (n d : ℕ) : TitsIndex (.A n) :=
  innerTitsIndex (.A n) (Finset.univ.filter fun i : Fin (A n).rank ↦ d ∣ i.val + 1)
theorem relativeRank_titsIndexInnerA (n d : ℕ) (hd : 0 < d) :
    (titsIndexInnerA n d).relativeRank = n / d := by
  rw [TitsIndex.relativeRank_eq_card_of_isInner _ ((TitsIndex.isInner_iff _).mpr rfl)]
  have heq : (titsIndexInnerA n d).distinguished = stepSet (A n).rank d (n / d) := by
    ext i; simp only [titsIndexInnerA, innerTitsIndex, stepSet, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨fun ⟨q, hq⟩ ↦ ⟨⟨q, hq⟩, ?_⟩, fun h ↦ h.1⟩
    have hle : i.val < n := i.isLt
    have hqle : q ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; omega)
    have : d * q ≤ (n / d) * d := by rw [mul_comm]; exact Nat.mul_le_mul_right d hqle
    omega
  rw [heq]; exact card_stepSet hd (Nat.div_mul_le_self n d)

/-- The order-`2` outer `*`-action subgroup on `Aₙ`. -/
def outerStarActionA (n : ℕ) : Subgroup (A n).diagramSymmetry := Subgroup.zpowers (outerElemA n)
/-- Classical outer Tits index `²Aₙ,ᵣ^(d)` circling symmetric multiples of `d` up to `r * d`. -/
def titsIndexOuterA (n d r : ℕ) : TitsIndex (.A n) where
  starAction := outerStarActionA n
  distinguished := Finset.univ.filter fun i : Fin (A n).rank ↦
    (d ∣ i.val + 1 ∧ i.val + 1 ≤ r * d) ∨ (d ∣ n - i.val ∧ n - i.val ≤ r * d)
  distinguished_invariant g hg v hv := by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    rcases zpow_involution_cases (outerElemA_sq n) m with h1 | h1
    · rw [h1]; exact hv
    · rw [h1]; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have hval := outerElemA_val n v; have hlt : v.val < n := v.isLt
      rw [show ((outerElemA n).val v).val + 1 = n - v.val by omega,
        show n - ((outerElemA n).val v).val = v.val + 1 by omega]; exact hv.symm
theorem relativeRank_titsIndexOuterA {n d r : ℕ} (hd : 0 < d) (hr : 2 * r * d ≤ n + 1) :
    (titsIndexOuterA n d r).relativeRank = r := by
  have hle : r * d ≤ n := by
    rcases r with _ | r'
    · simp
    · have : 2 * (r' + 1) * d = (r' + 1) * d + (r' + 1) * d := by ring
      have : 1 ≤ (r' + 1) * d := Nat.mul_pos (Nat.succ_pos _) hd; omega
  rw [TitsIndex.relativeRank_eq_card_of_reps (titsIndexOuterA n d r) (stepSet (A n).rank d r)]
  · exact card_stepSet hd hle
  · intro i hi; simp only [stepSet, titsIndexOuterA, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi ⊢; exact Or.inl hi
  · intro v hv; simp only [titsIndexOuterA, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with hv | hv
    · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩,
        (titsIndexOuterA n d r).self_mem_starOrbit v⟩
    · refine ⟨(outerElemA n).val v, ?_, (TitsIndex.mem_starOrbit_iff _ _ _).mpr
        ⟨⟨outerElemA n, Subgroup.mem_zpowers _⟩, Fin.ext ?_⟩⟩
      · have hval := outerElemA_val n v; have hlt : v.val < n := v.isLt
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [show ((outerElemA n).val v).val + 1 = n - v.val by omega]; exact hv⟩
      · change ((outerElemA n).val ((outerElemA n).val v)).val = v.val
        rw [outerElemA_val, outerElemA_val]; have hlt : v.val < n := v.isLt; omega
  · intro r₁ hr₁ r₂ hr₂ hmem
    simp only [stepSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
    obtain ⟨⟨g, hg⟩, hgr⟩ := ((titsIndexOuterA n d r).mem_starOrbit_iff r₂ r₁).mp hmem
    change g.val r₂ = r₁ at hgr; obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    rcases zpow_involution_cases (outerElemA_sq n) m with h1 | h1 <;> rw [h1] at hgr
    · exact hgr.symm
    · have hval := (congrArg Fin.val hgr).symm.trans (outerElemA_val n r₂)
      have : r₂.val < n := r₂.isLt; have : 2 * r * d = r * d + r * d := by ring
      exact Fin.ext (by omega)

/-- Classical Tits index `Bₙ,ᵣ` circling the first `r` Bourbaki vertices. -/
def titsIndexB (n r : ℕ) : TitsIndex (.B n) :=
  innerTitsIndex (.B n) (Finset.univ.filter fun i : Fin (B n).rank ↦ i.val < r)
theorem relativeRank_titsIndexB {n r : ℕ} (hr : r ≤ n) : (titsIndexB n r).relativeRank = r := by
  rw [TitsIndex.relativeRank_eq_card_of_isInner _ ((TitsIndex.isInner_iff _).mpr rfl)]
  have heq : (titsIndexB n r).distinguished = stepSet (B n).rank 1 r := by
    ext i; simp only [titsIndexB, innerTitsIndex, stepSet, Finset.mem_filter, Finset.mem_univ,
      true_and, one_dvd, mul_one]; omega
  rw [heq]; exact card_stepSet one_pos (by simpa using hr)
/-- Classical Tits index `Cₙ,ᵣ^(d)` circling multiples of `d` up to `r * d`. -/
def titsIndexC (n d r : ℕ) : TitsIndex (.C n) := innerTitsIndex (.C n) (stepSet (C n).rank d r)
theorem relativeRank_titsIndexC {n d r : ℕ} (hd : 0 < d) (hr : r * d ≤ n) :
    (titsIndexC n d r).relativeRank = r := by
  rw [TitsIndex.relativeRank_eq_card_of_isInner _ ((TitsIndex.isInner_iff _).mpr rfl)]
  exact card_stepSet hd hr
/-- Classical inner Tits index `¹Dₙ,ᵣ^(d)` circling multiples of `d` up to `r * d`. -/
def titsIndexInnerD (n d r : ℕ) : TitsIndex (.D n) := innerTitsIndex (.D n) (stepSet (D n).rank d r)
theorem relativeRank_titsIndexInnerD {n d r : ℕ} (hd : 0 < d) (hr : r * d ≤ n) :
    (titsIndexInnerD n d r).relativeRank = r := by
  rw [TitsIndex.relativeRank_eq_card_of_isInner _ ((TitsIndex.isInner_iff _).mpr rfl)]
  exact card_stepSet hd hr
/-- The order-`2` outer `*`-action subgroup on `Dₙ` (`4 ≤ n`). -/
def outerStarActionD (n : ℕ) (hn : 4 ≤ n) : Subgroup (D n).diagramSymmetry :=
  Subgroup.zpowers (outerElemD n hn)
private def revStepSet (n d r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ d ∣ n - i.val ∧ n - i.val ≤ r * d
private lemma card_revStepSet {n d r : ℕ} (hd : 0 < d) (hr : r * d ≤ n) :
    (revStepSet n d r).card = r := by
  have heq : revStepSet n d r = (stepSet n d r).map Fin.revPerm.toEmbedding := by
    ext i; simp only [revStepSet, stepSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Equiv.coe_toEmbedding, Fin.revPerm_apply]
    refine ⟨fun h ↦ ⟨Fin.rev i, ?_, Fin.rev_rev i⟩, ?_⟩
    · have hlt := i.isLt
      rw [Fin.val_rev, show n - (i.val + 1) + 1 = n - i.val by omega]; exact h
    · rintro ⟨j, hj, rfl⟩; have hlt := j.isLt
      rw [Fin.val_rev, show n - (n - (j.val + 1)) = j.val + 1 by omega]; exact hj
  rw [heq, Finset.card_map, card_stepSet hd hr]
/-- Classical outer Tits index `²Dₙ,ᵣ^(d)` pairing the two fork nodes when `r * d = n - 1`. -/
def titsIndexOuterD (n d r : ℕ) (hn : 4 ≤ n) (hr : r * d ≤ n - 1) : TitsIndex (.D n) where
  starAction := outerStarActionD n hn
  distinguished := Finset.univ.filter fun i : Fin (D n).rank ↦
    (d ∣ n - i.val ∧ n - i.val ≤ r * d) ∨ (r * d = n - 1 ∧ i.val = 0)
  distinguished_invariant g hg v hv := by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    rcases zpow_involution_cases (outerElemD_sq n hn) m with h1 | h1
    · rw [h1]; exact hv
    · rw [h1]; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [outerElemD_val hn v]; split_ifs with hv0 hv1
      · left; rcases hv with ⟨_, hle⟩ | ⟨heq, _⟩
        · omega
        · rw [show n - 1 = r * d by omega]; exact ⟨dvd_mul_left d r, le_rfl⟩
      · right; rcases hv with ⟨_, _⟩ | ⟨heq, _⟩ <;> exact ⟨by omega, rfl⟩
      · exact hv
lemma mem_distinguished_titsIndexInnerA (n d : ℕ) (i : Fin (A n).rank) :
    i ∈ (titsIndexInnerA n d).distinguished ↔ d ∣ i.val + 1 := by
  simp only [titsIndexInnerA, innerTitsIndex, Finset.mem_filter, Finset.mem_univ, true_and]
lemma mem_distinguished_titsIndexOuterA (n d r : ℕ) (i : Fin (A n).rank) :
    i ∈ (titsIndexOuterA n d r).distinguished ↔
      (d ∣ i.val + 1 ∧ i.val + 1 ≤ r * d) ∨ (d ∣ n - i.val ∧ n - i.val ≤ r * d) := by
  simp only [titsIndexOuterA, Finset.mem_filter, Finset.mem_univ, true_and]
lemma mem_distinguished_titsIndexB (n r : ℕ) (i : Fin (B n).rank) :
    i ∈ (titsIndexB n r).distinguished ↔ i.val < r := by
  simp only [titsIndexB, innerTitsIndex, Finset.mem_filter, Finset.mem_univ, true_and]
lemma mem_distinguished_titsIndexC (n d r : ℕ) (i : Fin (C n).rank) :
    i ∈ (titsIndexC n d r).distinguished ↔ d ∣ i.val + 1 ∧ i.val + 1 ≤ r * d := by
  simp only [titsIndexC, innerTitsIndex, stepSet, Finset.mem_filter, Finset.mem_univ, true_and]
lemma mem_distinguished_titsIndexInnerD (n d r : ℕ) (i : Fin (D n).rank) :
    i ∈ (titsIndexInnerD n d r).distinguished ↔ d ∣ i.val + 1 ∧ i.val + 1 ≤ r * d := by
  simp only [titsIndexInnerD, innerTitsIndex, stepSet, Finset.mem_filter, Finset.mem_univ, true_and]
lemma mem_distinguished_titsIndexOuterD (n d r : ℕ) (hn : 4 ≤ n) (hr : r * d ≤ n - 1)
    (i : Fin (D n).rank) : i ∈ (titsIndexOuterD n d r hn hr).distinguished ↔
      (d ∣ n - i.val ∧ n - i.val ≤ r * d) ∨ (r * d = n - 1 ∧ i.val = 0) := by
  simp only [titsIndexOuterD, Finset.mem_filter, Finset.mem_univ, true_and]
theorem relativeRank_titsIndexOuterD {n d r : ℕ} (hn : 4 ≤ n) (hd : 0 < d) (hr : r * d ≤ n - 1) :
    (titsIndexOuterD n d r hn hr).relativeRank = r := by
  rw [TitsIndex.relativeRank_eq_card_of_reps (titsIndexOuterD n d r hn hr)
    (revStepSet (D n).rank d r)]
  · exact card_revStepSet hd (show r * d ≤ (D n).rank by change r * d ≤ n; omega)
  · intro i hi; simp only [revStepSet, titsIndexOuterD, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi ⊢; exact Or.inl hi
  · intro v hv; simp only [titsIndexOuterD, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with hv | ⟨heq, hvlast⟩
    · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩,
        (titsIndexOuterD n d r hn hr).self_mem_starOrbit v⟩
    · let u : Fin (D n).rank := ⟨1, by change 1 < n; omega⟩
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [show (D n).rank - u.val = r * d by dsimp [u]; omega]
        exact ⟨dvd_mul_left d r, le_rfl⟩
      · have hmem : outerElemD n hn ∈ (titsIndexOuterD n d r hn hr).starAction :=
          Subgroup.mem_zpowers _
        refine (TitsIndex.mem_starOrbit_iff _ _ _).mpr ⟨⟨outerElemD n hn, hmem⟩, Fin.ext ?_⟩
        have hval := outerElemD_val hn u
        rw [ite_eq_right (by dsimp [u]; omega), ite_eq_left (by dsimp [u])] at hval
        exact hval.trans hvlast.symm
  · intro r₁ hr₁ r₂ hr₂ hmem
    simp only [revStepSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
    obtain ⟨⟨g, hg⟩, hgr⟩ := ((titsIndexOuterD n d r hn hr).mem_starOrbit_iff r₂ r₁).mp hmem
    change g.val r₂ = r₁ at hgr; obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    rcases zpow_involution_cases (outerElemD_sq n hn) m with h1 | h1 <;> rw [h1] at hgr
    · exact hgr.symm
    · have hval := (congrArg Fin.val hgr).symm.trans (outerElemD_val hn r₂)
      change _ ∧ n - r₁.val ≤ r * d at hr₁
      change _ ∧ n - r₂.val ≤ r * d at hr₂
      exact Fin.ext (by split_ifs at hval <;> omega)

/-! ### Exceptional admissible Tits-index tables and `p`-special elimination -/

private def vtx (t : DynkinType) (k : ℕ) (hk : k < t.rank := by decide) : Fin t.rank := ⟨k, hk⟩
private def trialityElemD4 : (D 4).diagramSymmetry :=
  ⟨trialityPermD4, trialityPermD4_mem_diagramSymmetry⟩
private def outerElemE6 : E6.diagramSymmetry := ⟨graphPermE6, graphPermE6_mem_diagramSymmetry⟩
/-- The order-`3` triality `*`-action subgroup on `D₄`. -/
def trialityStarActionD4 : Subgroup (D 4).diagramSymmetry := Subgroup.zpowers trialityElemD4
/-- The order-`2` outer `*`-action subgroup on `E₆`. -/
def outerStarActionE6 : Subgroup E6.diagramSymmetry := Subgroup.zpowers outerElemE6
private lemma card_trialityStarActionD4 : Nat.card trialityStarActionD4 = 3 := by
  rw [trialityStarActionD4, Nat.card_zpowers, ← Subgroup.orderOf_coe]; exact orderOf_trialityPermD4
private lemma card_outerStarActionE6 : Nat.card outerStarActionE6 = 2 := by
  rw [outerStarActionE6, Nat.card_zpowers, ← Subgroup.orderOf_coe]; exact orderOf_graphPermE6

private def mkTrialityD4Index (s : Finset (Fin (D 4).rank))
    (hs : ∀ v ∈ s, trialityElemD4.val v ∈ s) : TitsIndex (.D 4) :=
  ⟨trialityStarActionD4, s, fun _ hg v hv ↦ by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hpow : trialityElemD4 ^ m = trialityElemD4 ^ (m % 3) := by
      conv_lhs => rw [← Int.mul_ediv_add_emod m 3]
      rw [zpow_add, zpow_mul, zpow_ofNat, (Subtype.ext trialityPermD4_pow_three :
        trialityElemD4 ^ 3 = 1), one_zpow, one_mul]
    rw [hpow]; rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h <;> rw [h]
    · exact hv
    · exact hs v hv
    · exact hs _ (hs v hv)⟩
private def mkOuterE6Index (s : Finset (Fin E6.rank)) (hs : ∀ v ∈ s, outerElemE6.val v ∈ s) :
    TitsIndex .E6 :=
  ⟨outerStarActionE6, s, fun _ hg v hv ↦ by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    rcases zpow_involution_cases (Subtype.ext graphPermE6_sq : outerElemE6 ^ 2 = 1) m
      with h1 | h1 <;> rw [h1]
    · exact hv
    · exact hs v hv⟩

private lemma trialityElemD4_two : trialityElemD4.val (vtx (.D 4) 2) = vtx (.D 4) 2 :=
  Fin.ext (congrArg Fin.val trialityPermD4_apply_two)
private lemma outerElemE6_zero : outerElemE6.val (vtx .E6 0) = vtx .E6 5 :=
  Fin.ext (congrArg Fin.val graphPermE6_apply_zero)
private lemma outerElemE6_one : outerElemE6.val (vtx .E6 1) = vtx .E6 1 :=
  Fin.ext (congrArg Fin.val graphPermE6_apply_one)
private lemma outerElemE6_five : outerElemE6.val (vtx .E6 5) = vtx .E6 0 :=
  Fin.ext (congrArg Fin.val graphPermE6_apply_five)

/-- A Tits index `I` with semisimple anisotropic kernel factors `kernel` survives over a
`p`-special field if `p` is prime, `I.outerDegree` is a power of `p`, and every kernel factor
admits an anisotropic form over a `p`-special field. -/
def IsPrimeSpecialSurviving (p : ℕ) {t : DynkinType} (I : TitsIndex t)
    (kernel : List (DynkinType × ℕ)) : Prop :=
  p.Prime ∧ (∃ k : ℕ, I.outerDegree = p ^ k) ∧ ∀ f ∈ kernel, p ∈ f.1.anisotropicPrimes f.2
@[simp] lemma isPrimeSpecialSurviving_iff (p : ℕ) {t : DynkinType} (I : TitsIndex t)
    (kernel : List (DynkinType × ℕ)) :
    IsPrimeSpecialSurviving p I kernel ↔
      p.Prime ∧ (∃ k : ℕ, I.outerDegree = p ^ k) ∧ ∀ f ∈ kernel, p ∈ f.1.anisotropicPrimes f.2 :=
  Iff.rfl
theorem IsPrimeSpecialSurviving.mem_serrePrimes {p : ℕ} {t : DynkinType} {I : TitsIndex t}
    {kernel : List (DynkinType × ℕ)} (h : IsPrimeSpecialSurviving p I kernel)
    {f : DynkinType × ℕ} (hf : f ∈ kernel) : p ∈ f.1.serrePrimes :=
  anisotropicPrimes_subset_serrePrimes f.1 f.2 (h.2.2 f hf)

/-- Admissible Tits indices of type `G₂` with semisimple anisotropic kernel factors. -/
def admissibleIndicesG2 : List (TitsIndex .G2 × List (DynkinType × ℕ)) :=
  [(innerTitsIndex .G2 Finset.univ, []), (innerTitsIndex .G2 ∅, [(.G2, 1)])]
/-- Admissible Tits indices of triality type `³D₄` with semisimple anisotropic kernel factors. -/
def admissibleIndicesTrialityD4 : List (TitsIndex (.D 4) × List (DynkinType × ℕ)) :=
  [(mkTrialityD4Index Finset.univ (fun _ _ ↦ Finset.mem_univ _), []),
   (mkTrialityD4Index {vtx (.D 4) 2} (fun _ hv ↦ by
      simp only [Finset.mem_singleton] at hv ⊢; exact hv ▸ trialityElemD4_two),
    [(.A 1, 1), (.A 1, 1), (.A 1, 1)]),
   (mkTrialityD4Index ∅ (fun _ hv ↦ absurd hv (Finset.notMem_empty _)), [(.D 4, 3)])]
/-- Admissible Tits indices of type `F₄` with semisimple anisotropic kernel factors. -/
def admissibleIndicesF4 : List (TitsIndex .F4 × List (DynkinType × ℕ)) :=
  [(innerTitsIndex .F4 Finset.univ, []), (innerTitsIndex .F4 {vtx .F4 3}, [(.B 3, 1)]),
   (innerTitsIndex .F4 ∅, [(.F4, 1)])]
/-- Admissible Tits indices of inner type `¹E₆` with semisimple anisotropic kernel factors. -/
def admissibleIndicesInnerE6 : List (TitsIndex .E6 × List (DynkinType × ℕ)) :=
  [(innerTitsIndex .E6 Finset.univ, []), (innerTitsIndex .E6 {vtx .E6 0, vtx .E6 5}, [(.D 4, 1)]),
   (innerTitsIndex .E6 {vtx .E6 1, vtx .E6 3}, [(.A 2, 1), (.A 2, 1)]),
   (innerTitsIndex .E6 ∅, [(.E6, 1)])]
/-- Admissible Tits indices of outer type `²E₆` with semisimple anisotropic kernel factors. -/
def admissibleIndicesOuterE6 : List (TitsIndex .E6 × List (DynkinType × ℕ)) :=
  [(mkOuterE6Index Finset.univ (fun _ _ ↦ Finset.mem_univ _), []),
   (mkOuterE6Index {vtx .E6 0, vtx .E6 1, vtx .E6 5} (fun _ hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl
      · exact Or.inr (Or.inr outerElemE6_zero)
      · exact Or.inr (Or.inl outerElemE6_one)
      · exact Or.inl outerElemE6_five), [(.A 3, 2)]),
   (mkOuterE6Index {vtx .E6 0, vtx .E6 5} (fun _ hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl
      · exact Or.inr outerElemE6_zero
      · exact Or.inl outerElemE6_five), [(.D 4, 2)]),
   (mkOuterE6Index {vtx .E6 1} (fun _ hv ↦ by
      simp only [Finset.mem_singleton] at hv ⊢; exact hv ▸ outerElemE6_one), [(.A 5, 2)]),
   (mkOuterE6Index ∅ (fun _ hv ↦ absurd hv (Finset.notMem_empty _)), [(.E6, 2)])]
/-- Admissible Tits indices of type `E₇` with semisimple anisotropic kernel factors. -/
def admissibleIndicesE7 : List (TitsIndex .E7 × List (DynkinType × ℕ)) :=
  [(innerTitsIndex .E7 Finset.univ, []),
   (innerTitsIndex .E7 {vtx .E7 0, vtx .E7 2, vtx .E7 3, vtx .E7 5},
    [(.A 1, 1), (.A 1, 1), (.A 1, 1)]),
   (innerTitsIndex .E7 {vtx .E7 0, vtx .E7 5, vtx .E7 6}, [(.D 4, 1)]),
   (innerTitsIndex .E7 {vtx .E7 0, vtx .E7 5}, [(.D 4, 1), (.A 1, 1)]),
   (innerTitsIndex .E7 {vtx .E7 5}, [(.D 5, 1), (.A 1, 1)]),
   (innerTitsIndex .E7 {vtx .E7 0}, [(.D 6, 1)]),
   (innerTitsIndex .E7 {vtx .E7 6}, [(.E6, 1)]), (innerTitsIndex .E7 ∅, [(.E7, 1)])]
/-- Admissible Tits indices of type `E₈` with semisimple anisotropic kernel factors. -/
def admissibleIndicesE8 : List (TitsIndex .E8 × List (DynkinType × ℕ)) :=
  [(innerTitsIndex .E8 Finset.univ, []),
   (innerTitsIndex .E8 {vtx .E8 0, vtx .E8 5, vtx .E8 6, vtx .E8 7}, [(.D 4, 1)]),
   (innerTitsIndex .E8 {vtx .E8 0, vtx .E8 7}, [(.D 6, 1)]),
   (innerTitsIndex .E8 {vtx .E8 6, vtx .E8 7}, [(.E6, 1)]),
   (innerTitsIndex .E8 {vtx .E8 0}, [(.D 7, 1)]), (innerTitsIndex .E8 {vtx .E8 7}, [(.E7, 1)]),
   (innerTitsIndex .E8 ∅, [(.E8, 1)])]

private lemma anisotropicPrimes_A1 : (A 1).anisotropicPrimes 1 = {2} := by
  simp [anisotropicPrimes, Nat.Prime.primeFactors Nat.prime_two]
private lemma anisotropicPrimes_A2 : (A 2).anisotropicPrimes 1 = {3} := by
  simp [anisotropicPrimes, Nat.Prime.primeFactors (by decide : Nat.Prime 3)]
private lemma surviving_inner_iff {p : ℕ} (hp : p.Prime) {t : DynkinType}
    (s : Finset (Fin t.rank)) (kernel : List (DynkinType × ℕ)) :
    IsPrimeSpecialSurviving p (innerTitsIndex t s) kernel ↔
      ∀ f ∈ kernel, p ∈ f.1.anisotropicPrimes f.2 :=
  ⟨fun h ↦ h.2.2, fun h ↦
    ⟨hp, ⟨0, (TitsIndex.isInner_iff_outerDegree_eq_one _).mp ((TitsIndex.isInner_iff _).mpr rfl)⟩,
      h⟩⟩
private lemma surviving_trialityD4_three_iff (s : Finset (Fin (D 4).rank))
    (hs : ∀ v ∈ s, trialityElemD4.val v ∈ s) (kernel : List (DynkinType × ℕ)) :
    IsPrimeSpecialSurviving 3 (mkTrialityD4Index s hs) kernel ↔
      ∀ f ∈ kernel, 3 ∈ f.1.anisotropicPrimes f.2 :=
  ⟨fun h ↦ h.2.2, fun h ↦ ⟨by decide, ⟨1, card_trialityStarActionD4⟩, h⟩⟩
private lemma surviving_outerE6_two_iff (s : Finset (Fin E6.rank))
    (hs : ∀ v ∈ s, outerElemE6.val v ∈ s) (kernel : List (DynkinType × ℕ)) :
    IsPrimeSpecialSurviving 2 (mkOuterE6Index s hs) kernel ↔
      ∀ f ∈ kernel, 2 ∈ f.1.anisotropicPrimes f.2 :=
  ⟨fun h ↦ h.2.2, fun h ↦ ⟨Nat.prime_two, ⟨1, card_outerStarActionE6⟩, h⟩⟩

/-- Rank conservation across all 7 exceptional Tits-index tables. -/
theorem admissibleIndices_kernel_rank_sum :
    (∀ e ∈ admissibleIndicesG2, (e.2.map fun f ↦ f.1.rank).sum = e.1.anisotropicKernel.card) ∧
    (∀ e ∈ admissibleIndicesTrialityD4,
      (e.2.map fun f ↦ f.1.rank).sum = e.1.anisotropicKernel.card) ∧
    (∀ e ∈ admissibleIndicesF4, (e.2.map fun f ↦ f.1.rank).sum = e.1.anisotropicKernel.card) ∧
    (∀ e ∈ admissibleIndicesInnerE6,
      (e.2.map fun f ↦ f.1.rank).sum = e.1.anisotropicKernel.card) ∧
    (∀ e ∈ admissibleIndicesOuterE6,
      (e.2.map fun f ↦ f.1.rank).sum = e.1.anisotropicKernel.card) ∧
    (∀ e ∈ admissibleIndicesE7, (e.2.map fun f ↦ f.1.rank).sum = e.1.anisotropicKernel.card) ∧
    (∀ e ∈ admissibleIndicesE8, (e.2.map fun f ↦ f.1.rank).sum = e.1.anisotropicKernel.card) := by
  simp only [admissibleIndicesG2, admissibleIndicesTrialityD4, admissibleIndicesF4,
    admissibleIndicesInnerE6, admissibleIndicesOuterE6, admissibleIndicesE7, admissibleIndicesE8,
    List.forall_mem_cons, List.not_mem_nil, false_implies, forall_true_iff, and_true,
    TitsIndex.anisotropicKernel, innerTitsIndex, mkTrialityD4Index, mkOuterE6Index, vtx]
  decide

/-- **Two-index dichotomy for `(G₂, 2)`, `(³D₄, 3)`, `(F₄, 3)`, and `(E₈, 5)`**. -/
theorem surviving_quasiSplit_or_anisotropic_dichotomy :
    (∀ e ∈ admissibleIndicesG2, IsPrimeSpecialSurviving 2 e.1 e.2 ↔
      e.1.IsQuasiSplit ∨ e.1.IsAnisotropic) ∧
    (∀ e ∈ admissibleIndicesTrialityD4, IsPrimeSpecialSurviving 3 e.1 e.2 ↔
      e.1.IsQuasiSplit ∨ e.1.IsAnisotropic) ∧
    (∀ e ∈ admissibleIndicesF4, IsPrimeSpecialSurviving 3 e.1 e.2 ↔
      e.1.IsQuasiSplit ∨ e.1.IsAnisotropic) ∧
    (∀ e ∈ admissibleIndicesE8, IsPrimeSpecialSurviving 5 e.1 e.2 ↔
      e.1.IsQuasiSplit ∨ e.1.IsAnisotropic) := by
  simp only [admissibleIndicesG2, admissibleIndicesTrialityD4, admissibleIndicesF4,
    admissibleIndicesE8, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_true_iff,
    and_true, surviving_inner_iff Nat.prime_two, surviving_inner_iff (by decide : Nat.Prime 3),
    surviving_inner_iff (by decide : Nat.Prime 5), surviving_trialityD4_three_iff,
    anisotropicPrimes_A1]
  dsimp [TitsIndex.IsQuasiSplit, TitsIndex.IsAnisotropic, innerTitsIndex, mkTrialityD4Index, vtx]
  repeat' apply And.intro
  all_goals decide

/-- Exact surviving admissible Tits `2`-indices for `F₄` (all 3) and `²E₆` (all 5). -/
theorem surviving_F4_and_outerE6_at_two :
    (∀ e ∈ admissibleIndicesF4, IsPrimeSpecialSurviving 2 e.1 e.2) ∧
    (∀ e ∈ admissibleIndicesOuterE6, IsPrimeSpecialSurviving 2 e.1 e.2) := by
  simp only [admissibleIndicesF4, admissibleIndicesOuterE6, List.forall_mem_cons, List.not_mem_nil,
    false_implies, forall_true_iff, and_true, surviving_inner_iff Nat.prime_two,
    surviving_outerE6_two_iff]
  decide

/-- Exact surviving admissible Tits `p`-indices for `¹E₆`: 2 of 4 at `p = 2`, 3 of 4 at `p = 3`. -/
theorem surviving_innerE6 :
    (∀ e ∈ admissibleIndicesInnerE6, IsPrimeSpecialSurviving 2 e.1 e.2 ↔
      e.1.distinguished = Finset.univ ∨ e.1.distinguished = {⟨0, by decide⟩, ⟨5, by decide⟩}) ∧
    (∀ e ∈ admissibleIndicesInnerE6, IsPrimeSpecialSurviving 3 e.1 e.2 ↔
      e.1.distinguished ≠ {⟨0, by decide⟩, ⟨5, by decide⟩}) := by
  simp only [admissibleIndicesInnerE6, List.forall_mem_cons, List.not_mem_nil, false_implies,
    forall_true_iff, and_true, surviving_inner_iff Nat.prime_two,
    surviving_inner_iff (by decide : Nat.Prime 3), anisotropicPrimes_A2]
  dsimp [innerTitsIndex, vtx]; decide

/-- Exact surviving admissible Tits `p`-indices for `E₇`: 7 of 8 at `p = 2`, 2 of 8 at `p = 3`. -/
theorem surviving_E7 :
    (∀ e ∈ admissibleIndicesE7,
      IsPrimeSpecialSurviving 2 e.1 e.2 ↔ e.1.distinguished ≠ {⟨6, by decide⟩}) ∧
    (∀ e ∈ admissibleIndicesE7, IsPrimeSpecialSurviving 3 e.1 e.2 ↔
      e.1.distinguished = Finset.univ ∨ e.1.distinguished = {⟨6, by decide⟩}) := by
  simp only [admissibleIndicesE7, List.forall_mem_cons, List.not_mem_nil, false_implies,
    forall_true_iff, and_true, surviving_inner_iff Nat.prime_two,
    surviving_inner_iff (by decide : Nat.Prime 3), anisotropicPrimes_A1]
  dsimp [innerTitsIndex, vtx]; repeat' apply And.intro
  all_goals decide

/-- Exact surviving admissible Tits `p`-indices for `E₈`: 6 of 7 at `p = 2`, 3 of 7 at `p = 3`. -/
theorem surviving_E8 :
    (∀ e ∈ admissibleIndicesE8,
      IsPrimeSpecialSurviving 2 e.1 e.2 ↔ e.1.distinguished ≠ {⟨6, by decide⟩, ⟨7, by decide⟩}) ∧
    (∀ e ∈ admissibleIndicesE8, IsPrimeSpecialSurviving 3 e.1 e.2 ↔
      e.1.distinguished = Finset.univ ∨ e.1.distinguished = {⟨6, by decide⟩, ⟨7, by decide⟩} ∨
        e.1.distinguished = ∅) := by
  simp only [admissibleIndicesE8, List.forall_mem_cons, List.not_mem_nil, false_implies,
    forall_true_iff, and_true, surviving_inner_iff Nat.prime_two,
    surviving_inner_iff (by decide : Nat.Prime 3)]
  dsimp [innerTitsIndex, vtx]; repeat' apply And.intro
  all_goals decide

/-- Negative witness: no triality `³D₄` Tits index survives over a `2`-special field because its
outer degree `3` is not a power of `2`. -/
theorem not_surviving_trialityD4_at_two :
    ∀ e ∈ admissibleIndicesTrialityD4, ¬ IsPrimeSpecialSurviving 2 e.1 e.2 := by
  intro e he ⟨_, ⟨k, hk⟩, _⟩
  simp only [admissibleIndicesTrialityD4, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;>
    exact (TitsIndex.outerDegree_ne_three_and_six_of_two _ hk).1 card_trialityStarActionD4

end TauCeti.DynkinType
