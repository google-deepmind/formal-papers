module

public import PaperLib.Algebra.MonoidAlgebra.JenningsBasis
public import PaperLib.GroupTheory.Commutator.RestrictedLowerCentral
public import PaperLib.RingTheory.TwoSidedIdeal.Isomorphism
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.GroupTheory.Rank
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.LocalRing.Defs
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Nilpotent
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Quotient

import PaperLib.GroupTheory.PGroup.AgemoOhm
import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import TauCeti.Algebra.MonoidAlgebra.Basic

/-!
# Jennings' Filtration Invariants and Modular Poincaré Polynomial

When $F$ is a field of prime characteristic $p$ and $G$ is a finite $p$-group, Jennings' PBW basis
(`PaperLib.Algebra.MonoidAlgebra.JenningsBasis`) filters $\Delta_F(G)^m$. This yields nilpotency
of $\Delta_F(G)$, locality of $F[G]$, uniqueness of the maximal two-sided ideal $\Delta_F(G)$,
generation from $\Delta_F(G)/\Delta_F(G)^2$, $\dim_F(\Delta_F(G)/\Delta_F(G)^2) = \mathrm{rank}(G)$,
and the Jennings Poincaré polynomial recovering $|\Gamma_w(G)/\Gamma_{w+1}(G)|$ from $F[G]$.

## Main declarations

* `MonoidAlgebra.augmentationIdeal_pow_eq_bot_of_isPGroup`,
  `MonoidAlgebra.isUnit_iff_augmentation_ne_zero`, `MonoidAlgebra.isLocalRing_of_isPGroup`,
  `MonoidAlgebra.isMaximal_ker_augmentation_of_isPGroup`,
  `MonoidAlgebra.eq_ker_augmentation_of_isMaximal`,
  `MonoidAlgebra.subalgebra_eq_top_of_ker_le_sup_sq`,
  `MonoidAlgebra.adjoin_eq_top_of_span_quotient_sq`,
  `MonoidAlgebra.span_units_eq_top_of_ker_le_sup_sq`,
  `MonoidAlgebra.subgroup_eq_top_of_ker_le_sup_sq`,
  `MonoidAlgebra.finrank_ker_augmentation_quotient_sq_eq_rank`,
  `MonoidAlgebra.finrank_ker_augmentation_sub_finrank_sq_eq_rank`,
  `MonoidAlgebra.jennings_poincare_polynomial`,
  `MonoidAlgebra.restrictedLowerPCentralSeries_quotient_card_eq_of_finrank_pow_eq`,
  `MonoidAlgebra.restrictedLowerPCentralSeries_quotient_card_eq_of_finrank_quotient_eq`,
  `MonoidAlgebra.restrictedLowerPCentralSeries_quotient_card_eq_of_algEquiv`.

## References

* Czesław Bagiński, Kamil Zabielski, *The Modular Isomorphism Problem – the alternative
  perspective on counterexamples*, arXiv:2406.01810 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement

namespace MonoidAlgebra

private lemma ideal_pow_mul_mem {A : Type*} [Ring A] {I : Ideal A} [I.IsTwoSided]
    {m n : ℕ} {x y : A} (hx : x ∈ I ^ m) (hy : y ∈ I ^ n) : x * y ∈ I ^ (m + n) :=
  (Ideal.IsTwoSided.pow_add (I := I) m n) ▸ Ideal.mul_mem_mul hx hy


/-! ### 4. Nilpotency, locality, minimal generating sets, and Frattini rank -/

section NilpotencyAndRank

private lemma finrank_ker_pow_eq_card_jennings {F : Type*} [Field F] {p t : ℕ}
    {G : Type*} [Group G] (w : Fin t → ℕ)
    (b : Module.Basis (Fin t → Fin p) F (MonoidAlgebra F G))
    {I : Ideal (MonoidAlgebra F G)}
    (hspan : ∀ m, Submodule.span F (b '' {e : Fin t → Fin p | m ≤ ∑ r, (e r).val * w r}) =
      (I ^ m).restrictScalars F) (m : ℕ) :
    Module.finrank F ((I ^ m).restrictScalars F) =
      (Finset.univ.filter fun e : Fin t → Fin p ↦ m ≤ ∑ r, (e r).val * w r).card := by
  let S : Finset (Fin t → Fin p) := Finset.univ.filter fun e ↦ m ≤ ∑ r, (e r).val * w r
  have himg : b '' {e : Fin t → Fin p | m ≤ ∑ r, (e r).val * w r} =
      Set.range (fun e : S ↦ b e.val) := by
    ext z; simp [S]
  rw [← hspan m, himg]
  exact (finrank_span_eq_card (b.linearIndependent.comp Subtype.val Subtype.val_injective)).trans
    (Fintype.card_coe S)

private lemma finrank_ker_pow_quotient_eq_card_jennings {F : Type*} [Field F] {p t : ℕ}
    {G : Type*} [Group G] (w : Fin t → ℕ)
    (b : Module.Basis (Fin t → Fin p) F (MonoidAlgebra F G))
    {I : Ideal (MonoidAlgebra F G)}
    (hspan : ∀ m, Submodule.span F (b '' {e : Fin t → Fin p | m ≤ ∑ r, (e r).val * w r}) =
      (I ^ m).restrictScalars F) (i : ℕ) :
    Module.finrank F (((I ^ i).restrictScalars F) ⧸
      ((I ^ (i + 1)).restrictScalars F).submoduleOf ((I ^ i).restrictScalars F)) =
        (Finset.univ.filter fun e : Fin t → Fin p ↦ ∑ r, (e r).val * w r = i).card ∧
      Module.finrank F ((I ^ i).restrictScalars F) -
        Module.finrank F ((I ^ (i + 1)).restrictScalars F) =
        (Finset.univ.filter fun e : Fin t → Fin p ↦ ∑ r, (e r).val * w r = i).card := by
  have : Module.Finite F (MonoidAlgebra F G) := Module.Finite.of_basis b
  have hle : (I ^ (i + 1)).restrictScalars F ≤ (I ^ i).restrictScalars F :=
    Ideal.pow_le_pow_right (Nat.le_succ i)
  have hadd := Submodule.finrank_quotient_add_finrank
    (((I ^ (i + 1)).restrictScalars F).submoduleOf ((I ^ i).restrictScalars F))
  rw [LinearEquiv.finrank_eq (Submodule.submoduleOfEquivOfLe hle)] at hadd
  have hsub : Module.finrank F ((I ^ i).restrictScalars F) -
      Module.finrank F ((I ^ (i + 1)).restrictScalars F) =
      (Finset.univ.filter fun e : Fin t → Fin p ↦ ∑ r, (e r).val * w r = i).card := by
    have hsub_s : (Finset.univ.filter fun e : Fin t → Fin p ↦ i + 1 ≤ ∑ r, (e r).val * w r) ⊆
        (Finset.univ.filter fun e : Fin t → Fin p ↦ i ≤ ∑ r, (e r).val * w r) :=
      fun e he ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; omega
    rw [finrank_ker_pow_eq_card_jennings w b hspan i,
      finrank_ker_pow_eq_card_jennings w b hspan (i + 1), ← Finset.card_sdiff_of_subset hsub_s]
    congr 1; ext e; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  exact ⟨(Nat.eq_sub_of_add_eq hadd).trans hsub, hsub⟩

/-- Over a field $F$ of characteristic $p$, the augmentation ideal of a finite $p$-group $G$ is
nilpotent: there exists $M \in \mathbb{N}$ with $\Delta_F(G)^M = \bot$. -/
theorem augmentationIdeal_pow_eq_bot_of_isPGroup (F : Type*) [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] (G : Type*) [Group G] [Finite G] (hG : IsPGroup p G) :
    ∃ M : ℕ, (RingHom.ker (MonoidAlgebra.augmentation F G)) ^ M = ⊥ := by
  obtain ⟨t, _, w, b, -, -, -, hspan, -⟩ := exists_jenningsBasis F G hG
  let M := (∑ r : Fin t, (p - 1) * w r) + 1
  refine ⟨M, eq_bot_iff.mpr fun z hz ↦ ?_⟩
  have hzero : {e : Fin t → Fin p | M ≤ ∑ r, (e r).val * w r} = ∅ :=
    Set.eq_empty_of_forall_notMem fun e he ↦ by
      have hle : ∑ r : Fin t, (e r).val * w r ≤ ∑ r : Fin t, (p - 1) * w r :=
        Finset.sum_le_sum fun r _ ↦ Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (e r).isLt)
      rw [Set.mem_ofPred_eq] at he; omega
  have hbot := hspan M; rw [hzero, Set.image_empty, Submodule.span_empty] at hbot
  have hz' : z ∈ ((RingHom.ker (MonoidAlgebra.augmentation F G)) ^ M).restrictScalars F :=
    hz
  rw [← hbot, Submodule.mem_bot] at hz'; exact hz'

/-- In the modular group algebra $F[G]$ of a finite $p$-group over a field of characteristic $p$,
an element is a unit if and only if its augmentation is nonzero. -/
theorem isUnit_iff_augmentation_ne_zero {F : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    (u : MonoidAlgebra F G) :
    IsUnit u ↔ MonoidAlgebra.augmentation F G u ≠ 0 := by
  refine ⟨fun ⟨v, hv⟩ h0 ↦ ?_, fun hu ↦ ?_⟩
  · have h1 := congrArg (MonoidAlgebra.augmentation F G) (hv ▸ v.mul_inv)
    rw [map_mul, map_one, h0, zero_mul] at h1; exact one_ne_zero h1.symm
  · obtain ⟨M, hM⟩ := augmentationIdeal_pow_eq_bot_of_isPGroup F G hG
    let c := MonoidAlgebra.augmentation F G u; let z : MonoidAlgebra F G := 1 - c⁻¹ • u
    have hz_ker : z ∈ RingHom.ker (MonoidAlgebra.augmentation F G) := by
      rw [RingHom.mem_ker, map_sub, map_one, ← augmentationLinearMap_apply,
        map_smul, augmentationLinearMap_apply, smul_eq_mul,
        inv_mul_cancel₀ hu, sub_self]
    have hzM : z ^ M = 0 := by rw [← Ideal.mem_bot, ← hM]; exact Ideal.pow_mem_pow hz_ker M
    let s : MonoidAlgebra F G := ∑ k ∈ Finset.range M, z ^ k
    have hsL : (1 - z) * s = 1 := by
      rw [sub_mul, one_mul, Finset.mul_sum]; simp_rw [← pow_succ']
      rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun k ↦ z ^ k) M, pow_zero, hzM,
        sub_zero]
    have hsR : s * (1 - z) = 1 := by
      rw [mul_sub, mul_one, Finset.sum_mul]; simp_rw [← pow_succ]
      rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun k ↦ z ^ k) M, pow_zero, hzM,
        sub_zero]
    have h1z : 1 - z = c⁻¹ • u := by simp [z]
    exact ⟨⟨u, c⁻¹ • s, by rw [mul_smul_comm, ← smul_mul_assoc, ← h1z, hsL],
      by rw [smul_mul_assoc, ← mul_smul_comm, ← h1z, hsR]⟩, rfl⟩

/-- The modular group algebra $F[G]$ of a finite $p$-group over a field of characteristic $p$ is
a local ring. -/
theorem isLocalRing_of_isPGroup (F : Type*) [Field F] {p : ℕ} [CharP F p] [Fact p.Prime]
    (G : Type*) [Group G] [Finite G] (hG : IsPGroup p G) :
    IsLocalRing (MonoidAlgebra F G) := by
  have : Nonempty G := ⟨1⟩; refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  rw [isUnit_iff_augmentation_ne_zero hG, isUnit_iff_augmentation_ne_zero hG, map_sub, map_one]
  by_cases h : MonoidAlgebra.augmentation F G a = 0 <;> simp [h]

/-- The augmentation ideal `TwoSidedIdeal.ker (augmentation F G)` is maximal in $F[G]$ when $G$
is a finite $p$-group and $\mathrm{char}(F) = p$. -/
theorem isMaximal_ker_augmentation_of_isPGroup (F : Type*) [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] (G : Type*) [Group G] [Finite G] (hG : IsPGroup p G) :
    (TwoSidedIdeal.ker (MonoidAlgebra.augmentation F G)).IsMaximal := by
  rw [TwoSidedIdeal.isMaximal_iff]
  refine ⟨fun htop ↦ ?_, fun J hJ ↦ eq_top_iff.mpr fun z _ ↦ ?_⟩
  · have h1 : (1 : MonoidAlgebra F G) ∈ (⊤ : TwoSidedIdeal (MonoidAlgebra F G)) := by simp
    rw [← htop, TwoSidedIdeal.mem_ker, map_one] at h1; exact one_ne_zero h1
  · obtain ⟨u, huJ, huK⟩ := exists_mem_notMem_of_lt hJ
    rw [TwoSidedIdeal.mem_ker, ← ne_eq, ← isUnit_iff_augmentation_ne_zero hG] at huK
    obtain ⟨v, rfl⟩ := huK
    have h1 : (1 : MonoidAlgebra F G) ∈ J := by
      simpa [Units.mul_inv] using J.mul_mem_right (v : _) (v⁻¹ : _) huJ
    simpa using J.mul_mem_left z 1 h1

/-- The augmentation ideal is the unique maximal two-sided ideal of $F[G]$ for a finite
$p$-group $G$ over a field $F$ of characteristic $p$. -/
theorem eq_ker_augmentation_of_isMaximal {F : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    {M : TwoSidedIdeal (MonoidAlgebra F G)} (hM : M.IsMaximal) :
    M = TwoSidedIdeal.ker (MonoidAlgebra.augmentation F G) := by
  refine hM.eq_of_le (isMaximal_ker_augmentation_of_isPGroup F G hG).ne_top fun x hx ↦ ?_
  rw [TwoSidedIdeal.mem_ker]; by_contra h0
  obtain ⟨u, rfl⟩ := (isUnit_iff_augmentation_ne_zero hG x).mpr h0
  have h1 : (1 : MonoidAlgebra F G) ∈ M := by
    simpa [Units.mul_inv] using M.mul_mem_right (u : _) (u⁻¹ : _) hx
  exact hM.ne_top (eq_top_iff.mpr fun z _ ↦ by simpa using M.mul_mem_left z 1 h1)

/-- **Subalgebra Nakayama generation**: any $F$-subalgebra $A \le F[G]$ whose intersection with
$\Delta_F(G)$ spans $\Delta_F(G)/\Delta_F(G)^2$ equals $\top$. -/
theorem subalgebra_eq_top_of_ker_le_sup_sq {F : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    {A : Subalgebra F (MonoidAlgebra F G)}
    (hA : (RingHom.ker (MonoidAlgebra.augmentation F G)).restrictScalars F ≤
      A.toSubmodule ⊔
        ((RingHom.ker (MonoidAlgebra.augmentation F G)) ^ 2).restrictScalars F) :
    A = ⊤ := by
  let I := RingHom.ker (MonoidAlgebra.augmentation F G)
  have hpow : ∀ k : ℕ,
      (I ^ k).restrictScalars F ≤ A.toSubmodule ⊔ (I ^ (k + 1)).restrictScalars F :=
    fun k ↦ by
      induction k with
      | zero =>
        intro z _; let c := MonoidAlgebra.augmentation F G z
        refine Submodule.mem_sup.mpr ⟨algebraMap F _ c, A.algebraMap_mem c,
          z - c • (1 : MonoidAlgebra F G), ?_, by simp [Algebra.algebraMap_eq_smul_one]⟩
        have hzI : z - c • (1 : MonoidAlgebra F G) ∈ I := by
          rw [RingHom.mem_ker, map_sub,
            ← augmentationLinearMap_apply (R := F) (K := G) (c • 1),
            LinearMap.map_smul, augmentationLinearMap_apply, map_one, smul_eq_mul, mul_one,
            sub_self]
        rwa [Submodule.pow_one]
      | succ k ih =>
        intro z hz; change z ∈ I ^ (k + 1) at hz; rw [Ideal.IsTwoSided.pow_succ] at hz
        refine Submodule.mul_induction_on hz (fun x hx y hy ↦ ?_) fun _ _ ↦ add_mem
        obtain ⟨a, haA, w, hw2, rfl⟩ := Submodule.mem_sup.mp (hA hx)
        obtain ⟨a', ha'A, w', hw'k, rfl⟩ := Submodule.mem_sup.mp (ih hy)
        have hw2' : w ∈ I ^ 2 := hw2
        have hw'k' : w' ∈ I ^ (k + 1) := hw'k
        have haI : a ∈ I := by
          have hwI : w ∈ I := Ideal.pow_le_self (by decide : 2 ≠ 0) hw2'
          simpa using sub_mem hx hwI
        have ha'Ik : a' ∈ I ^ k := by
          have hw'I : w' ∈ I ^ k := Ideal.pow_le_pow_right (Nat.le_succ k) hw'k'
          simpa using sub_mem hy hw'I
        rw [show (a + w) * (a' + w') = a * a' + (a * w' + w * a' + w * w') by
          simp only [add_mul, mul_add, add_assoc, add_left_comm]]
        refine Submodule.mem_sup.mpr ⟨a * a', A.mul_mem haA ha'A, a * w' + w * a' + w * w', ?_, rfl⟩
        change _ ∈ I ^ (k + 2)
        refine add_mem (add_mem ?_ ?_) (Ideal.pow_le_pow_right (by omega : k + 2 ≤ 2 + (k + 1))
          (ideal_pow_mul_mem hw2' hw'k'))
        · have h1k : 1 + (k + 1) = k + 2 := by omega
          rw [← h1k]
          exact ideal_pow_mul_mem (by rw [Submodule.pow_one]; exact haI : a ∈ I ^ 1) hw'k'
        · exact Ideal.pow_le_pow_right (by omega : k + 2 ≤ 2 + k) (ideal_pow_mul_mem hw2' ha'Ik)
  have hI_all : ∀ m : ℕ, 1 ≤ m → I.restrictScalars F ≤ A.toSubmodule ⊔ (I ^ m).restrictScalars F :=
    fun m hm ↦ by
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp [Submodule.pow_one]
        · exact (ih (by omega)).trans (sup_le le_sup_left (hpow m))
  obtain ⟨M, hM⟩ := augmentationIdeal_pow_eq_bot_of_isPGroup F G hG
  have hI_le_A : I.restrictScalars F ≤ A.toSubmodule := by
    by_cases hM0 : M = 0
    · have htop : (1 : MonoidAlgebra F G) ∈ (⊤ : Ideal (MonoidAlgebra F G)) := Submodule.mem_top
      rw [← Ideal.one_eq_top, ← Submodule.pow_zero I, ← hM0, hM, Ideal.mem_bot] at htop
      exact absurd htop one_ne_zero
    · have hres := hI_all M (Nat.pos_of_ne_zero hM0)
      rw [hM, Submodule.restrictScalars_bot, sup_bot_eq] at hres
      exact hres
  rw [eq_top_iff]; intro z _
  let c := MonoidAlgebra.augmentation F G z
  have hzI : z - c • (1 : MonoidAlgebra F G) ∈ I := by
    rw [RingHom.mem_ker, map_sub,
      ← augmentationLinearMap_apply (R := F) (K := G) (c • 1),
      LinearMap.map_smul, augmentationLinearMap_apply, map_one, smul_eq_mul, mul_one, sub_self]
  simpa using add_mem (hI_le_A hzI) (A.smul_mem A.one_mem c)

/-- A subset $S \subseteq G$ whose differences $s - 1$ span $\Delta_F(G)/\Delta_F(G)^2$ generates
$F[G]$ as an $F$-algebra. -/
theorem adjoin_eq_top_of_span_quotient_sq {F : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) (S : Set G)
    (hS : Submodule.span F (Set.range fun s : S ↦
      Submodule.Quotient.mk (p := ((RingHom.ker (MonoidAlgebra.augmentation F G) ^
          2).restrictScalars F).submoduleOf
          ((RingHom.ker (MonoidAlgebra.augmentation F G)).restrictScalars F))
        ⟨single s.val (1 : F) - 1, by simp [RingHom.mem_ker]⟩) = ⊤) :
    Algebra.adjoin F ((fun g ↦ single g (1 : F)) '' S) = ⊤ := by
  refine subalgebra_eq_top_of_ker_le_sup_sq hG fun z hz ↦ ?_
  have hq : Submodule.Quotient.mk (p := ((RingHom.ker (MonoidAlgebra.augmentation F G) ^
      2).restrictScalars F).submoduleOf _) ⟨z, hz⟩ ∈
      Submodule.span F (Set.range fun s : S ↦
        Submodule.Quotient.mk ⟨single s.val (1 : F) - 1, by simp [RingHom.mem_ker]⟩) :=
    hS.symm ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun q _ ↦ ∀ u (hu : u ∈ RingHom.ker
      (MonoidAlgebra.augmentation F G)), Submodule.Quotient.mk ⟨u, hu⟩ = q →
      u ∈ (Algebra.adjoin F ((fun g ↦ single g (1 : F)) '' S)).toSubmodule ⊔
        ((RingHom.ker (MonoidAlgebra.augmentation F G)) ^ 2).restrictScalars F)
      ?_ (fun u hu h0 ↦ ?_) (fun q₁ q₂ _ _ h₁ h₂ u hu hq12 ↦ ?_)
      (fun c q₁ _ h₁ u hu hcq ↦ ?_) hq z hz rfl
  · rintro _ ⟨s, rfl⟩ u hu hmk
    have hdiff := (Submodule.Quotient.eq (((RingHom.ker
      (MonoidAlgebra.augmentation F G) ^ 2).restrictScalars F).submoduleOf _)).mp hmk.symm
    change single s.val (1 : F) - 1 - u ∈
      ((RingHom.ker (MonoidAlgebra.augmentation F G)) ^ 2).restrictScalars F at hdiff
    have hs_mem : single s.val (1 : F) - 1 ∈
        (Algebra.adjoin F ((fun g ↦ single g (1 : F)) '' S)).toSubmodule :=
      sub_mem (Algebra.subset_adjoin ⟨s.val, s.property, rfl⟩) (Algebra.adjoin _ _).one_mem
    have hu_eq : u = (single s.val (1 : F) - 1) - ((single s.val (1 : F) - 1) - u) := by abel
    rw [hu_eq]
    exact sub_mem (Submodule.mem_sup_left hs_mem) (Submodule.mem_sup_right hdiff)
  · have hdiff := (Submodule.Quotient.mk_eq_zero (((RingHom.ker
      (MonoidAlgebra.augmentation F G) ^ 2).restrictScalars F).submoduleOf _)).mp h0
    change u ∈ ((RingHom.ker (MonoidAlgebra.augmentation F G)) ^
      2).restrictScalars F at hdiff
    exact Submodule.mem_sup_right hdiff
  · obtain ⟨⟨u₁, hu₁⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨⟨u₂, hu₂⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    have hdiff := (Submodule.Quotient.eq (((RingHom.ker
      (MonoidAlgebra.augmentation F G) ^ 2).restrictScalars F).submoduleOf _)).mp hq12.symm
    change (u₁ + u₂) - u ∈
      ((RingHom.ker (MonoidAlgebra.augmentation F G)) ^ 2).restrictScalars F at hdiff
    have hu_eq : u = (u₁ + u₂) - ((u₁ + u₂) - u) := by abel
    rw [hu_eq]
    exact sub_mem (add_mem (h₁ u₁ hu₁ rfl) (h₂ u₂ hu₂ rfl)) (Submodule.mem_sup_right hdiff)
  · obtain ⟨⟨u₁, hu₁⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    have hdiff := (Submodule.Quotient.eq (((RingHom.ker
      (MonoidAlgebra.augmentation F G) ^ 2).restrictScalars F).submoduleOf _)).mp hcq.symm
    change c • u₁ - u ∈
      ((RingHom.ker (MonoidAlgebra.augmentation F G)) ^ 2).restrictScalars F at hdiff
    have hu_eq : u = c • u₁ - (c • u₁ - u) := by abel
    rw [hu_eq]
    exact sub_mem (Submodule.smul_mem _ c (h₁ u₁ hu₁ rfl)) (Submodule.mem_sup_right hdiff)

/-- A subgroup $U \le (F[G])^\times$ of augmentation-$1$ units whose differences $u - 1$ span
$\Delta_F(G)/\Delta_F(G)^2$ spans $F[G]$ over $F$. -/
theorem span_units_eq_top_of_ker_le_sup_sq {F : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    (U : Subgroup (MonoidAlgebra F G)ˣ)
    (hU : (RingHom.ker (MonoidAlgebra.augmentation F G)).restrictScalars F ≤
      Submodule.span F ((fun u : (MonoidAlgebra F G)ˣ ↦ (u : MonoidAlgebra F G) - 1) ''
          (U : Set (MonoidAlgebra F G)ˣ)) ⊔
        ((RingHom.ker (MonoidAlgebra.augmentation F G)) ^ 2).restrictScalars F) :
    Submodule.span F ((fun u : (MonoidAlgebra F G)ˣ ↦ (u : MonoidAlgebra F G)) ''
      (U : Set (MonoidAlgebra F G)ˣ)) = ⊤ := by
  let S := Submodule.span F
    ((fun u : (MonoidAlgebra F G)ˣ ↦ (u : MonoidAlgebra F G)) '' (U : Set (MonoidAlgebra F G)ˣ))
  let A : Subalgebra F (MonoidAlgebra F G) :=
    { S with
      one_mem' := Submodule.subset_span ⟨1, U.one_mem, Units.val_one⟩
      mul_mem' := fun {x y} hx hy ↦ Submodule.span_induction (p := fun x _ ↦ x * y ∈ S)
        (fun _ hxu ↦ by
          obtain ⟨u, hu, rfl⟩ := hxu
          refine Submodule.span_induction (p := fun y _ ↦ (u : MonoidAlgebra F G) * y ∈ S)
            (fun _ hyv ↦ by
              obtain ⟨v, hv, rfl⟩ := hyv
              exact Submodule.subset_span ⟨u * v, U.mul_mem hu hv, Units.val_mul u v⟩)
            (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [mul_add]; exact add_mem h1 h2)
            (fun c _ _ h1 ↦ by rw [Algebra.mul_smul_comm]; exact S.smul_mem c h1) hy)
        (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [add_mul]; exact add_mem h1 h2)
        (fun c _ _ h1 ↦ by rw [Algebra.smul_mul_assoc]; exact S.smul_mem c h1) hx
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact S.smul_mem c (Submodule.subset_span ⟨1, U.one_mem, Units.val_one⟩) }
  have hA := subalgebra_eq_top_of_ker_le_sup_sq hG (A := A) (hU.trans (sup_le_sup_right
    (Submodule.span_le.mpr fun _ hxu ↦ by
      obtain ⟨u, hu, rfl⟩ := hxu
      exact sub_mem (Submodule.subset_span ⟨u, hu, rfl⟩) A.one_mem) _))
  exact eq_top_iff.mpr fun z _ ↦ by
    change z ∈ A; rw [hA]; exact Algebra.mem_top

/-- A subgroup $H \le G$ whose differences $h - 1$ span $\Delta_F(G)/\Delta_F(G)^2$
equals $\top$. -/
theorem subgroup_eq_top_of_ker_le_sup_sq {F : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) (H : Subgroup G)
    (hH : (RingHom.ker (MonoidAlgebra.augmentation F G)).restrictScalars F ≤
      Submodule.span F ((fun g : G ↦ single g (1 : F) - 1) '' (H : Set G)) ⊔
        ((RingHom.ker (MonoidAlgebra.augmentation F G)) ^ 2).restrictScalars F) :
    H = ⊤ := by
  have hS : Algebra.adjoin F ((fun g : G ↦ single g (1 : F)) '' (H : Set G)) = ⊤ :=
    subalgebra_eq_top_of_ker_le_sup_sq hG (hH.trans (sup_le_sup_right
      (Submodule.span_le.mpr fun _ hxh ↦ by
        obtain ⟨h, hh, rfl⟩ := hxh
        exact sub_mem (Algebra.subset_adjoin ⟨h, hh, rfl⟩) (Algebra.adjoin _ _).one_mem) _))
  have hspan : Submodule.span F ((fun g : G ↦ single g (1 : F)) '' (H : Set G)) = ⊤ := by
    refine eq_top_iff.mpr fun z _ ↦ ?_
    have hzA : z ∈ Algebra.adjoin F ((fun g : G ↦ single g (1 : F)) '' (H : Set G)) := by
      rw [hS]; exact Algebra.mem_top
    refine Algebra.adjoin_induction (p := fun z _ ↦
        z ∈ Submodule.span F ((fun g : G ↦ single g (1 : F)) '' (H : Set G)))
      (fun _ hz ↦ Submodule.subset_span hz)
      (fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨1, H.one_mem, one_def.symm⟩))
      (fun _ _ _ _ ↦ add_mem) (fun x y _ _ hx hy ↦ by
        refine Submodule.span_induction (p := fun x _ ↦
            x * y ∈ Submodule.span F ((fun g : G ↦ single g (1 : F)) '' (H : Set G)))
          (fun _ hxh₁ ↦ by
            obtain ⟨h₁, hh₁, rfl⟩ := hxh₁
            refine Submodule.span_induction (p := fun y _ ↦
                single h₁ (1 : F) * y ∈
                  Submodule.span F ((fun g : G ↦ single g (1 : F)) '' (H : Set G)))
              (fun _ hxh₂ ↦ by
                obtain ⟨h₂, hh₂, rfl⟩ := hxh₂
                exact Submodule.subset_span ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, by simp⟩)
              (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [mul_add]; exact add_mem h1 h2)
              (fun c _ _ h1 ↦ by rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c h1) hy)
          (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [add_mul]; exact add_mem h1 h2)
          (fun c _ _ h1 ↦ by rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ c h1) hx)
      hzA
  rw [eq_top_iff]; intro g _; by_contra hgH
  have hg_mem : single g (1 : F) ∈
      Submodule.span F ((fun h : G ↦ single h (1 : F)) '' (H : Set G)) :=
    hspan.symm ▸ Submodule.mem_top
  have hzero : (single g (1 : F)).coeff g = 0 := by
    refine Submodule.span_induction (p := fun z _ ↦ z.coeff g = 0) ?_ rfl
      (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun c _ _ h1 ↦ by simp [h1]) hg_mem
    rintro _ ⟨h, hh, rfl⟩; simp [show h ≠ g from fun heq ↦ hgH (heq ▸ hh)]
  simp at hzero

private lemma finrank_quotient_sq_and_sub_eq_rank {F : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) :
    Module.finrank F
      ((RingHom.ker (MonoidAlgebra.augmentation F G)).restrictScalars F ⧸
        (((RingHom.ker (MonoidAlgebra.augmentation F G)) ^ 2).restrictScalars F).submoduleOf
          ((RingHom.ker (MonoidAlgebra.augmentation F G)).restrictScalars F)) =
      Group.rank G ∧
    Module.finrank F ((RingHom.ker (MonoidAlgebra.augmentation F G)).restrictScalars F) -
      Module.finrank F
        (((RingHom.ker (MonoidAlgebra.augmentation F G)) ^ 2).restrictScalars F) =
      Group.rank G := by
  have hp : p.Prime := Fact.out
  obtain ⟨t, _, w, b, -, hw, -, hspan, hcard⟩ := exists_jenningsBasis F G hG
  have hcard1 := hcard 1 le_rfl
  have hΓ2 : Subgroup.restrictedLowerPCentralSeries p G 2 = frattini G := by
    rw [Subgroup.restrictedLowerPCentralSeries_rec hp G le_rfl,
      IsPGroup.frattini_eq_top_agemo_sup_commutator hG,
      show (2 + p - 1) / p = 1 from by
        have hp2 := hp.two_le; rw [show 2 + p - 1 = 1 + 1 * p by omega,
          Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt hp2, zero_add],
      Subgroup.restrictedLowerPCentralSeries_one, Subgroup.agemo_def, pow_one]
    rw [sup_comm]; rfl
  have hfratt_card : Nat.card (↥(Subgroup.restrictedLowerPCentralSeries p G 1) ⧸
      (Subgroup.restrictedLowerPCentralSeries p G 2).subgroupOf _) = p ^ Group.rank G := by
    rw [Subgroup.restrictedLowerPCentralSeries_one, hΓ2]
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup
      ((frattini G).subgroupOf (⊤ : Subgroup G))
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (frattini G)
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_top).toEquiv] at h1
    rw [Subgroup.card_top] at h1
    have h3 : Nat.card (↥(⊤ : Subgroup G) ⧸ (frattini G).subgroupOf ⊤) =
        Nat.card (G ⧸ frattini G) :=
      Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.symm.trans h2)
    exact h3.trans hG.natCard_quotient_frattini_eq_pow_rank
  have hcnt_rank : (Finset.univ.filter fun r : Fin t ↦ w r = 1).card = Group.rank G :=
    Nat.pow_right_injective hp.two_le (hcard1.symm.trans hfratt_card)
  have h_ex : ∀ e ∈ (Finset.univ.filter fun e : Fin t → Fin p ↦ ∑ r, (e r).val * w r = 1),
      ∃ r : Fin t, w r = 1 ∧ e = Pi.single r (1 : Fin p) := by
    intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨r, hr0⟩ : ∃ r : Fin t, (e r).val * w r ≠ 0 := by
      by_contra! hz; simp [Finset.sum_eq_zero fun r _ ↦ hz r] at he
    have hr1 : 1 ≤ w r := (hw r).1
    have her1 : 1 ≤ (e r).val := Nat.pos_of_ne_zero fun h0 ↦ hr0 (by simp [h0])
    have hsingle_le := Finset.single_le_sum (f := fun i : Fin t ↦ (e i).val * w i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    have hrw1 : w r = 1 := by nlinarith
    have her_eq : (e r).val = 1 := by nlinarith
    refine ⟨r, hrw1, funext fun j ↦ Fin.ext ?_⟩
    by_cases hj : j = r
    · subst hj; simp [her_eq, Nat.mod_eq_of_lt hp.one_lt]
    · have hpair : (e j).val * w j + (e r).val * w r ≤ ∑ i : Fin t, (e i).val * w i := by
        simpa [Finset.add_sum_erase _ _ (Finset.mem_univ _), Finset.sum_erase_eq_sub] using
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {j, r})
            (fun _ _ _ ↦ Nat.zero_le _)).trans_eq' (by simp [Finset.sum_pair hj])
      have hjw : 1 ≤ w j := (hw j).1
      have hej0 : (e j).val = 0 := by nlinarith
      simp [Pi.single_eq_of_ne hj, hej0]
  have hwt1 : (Finset.univ.filter fun e : Fin t → Fin p ↦ ∑ r, (e r).val * w r = 1).card =
      (Finset.univ.filter fun r : Fin t ↦ w r = 1).card := by
    refine Finset.card_bij (fun e he ↦ Classical.choose (h_ex e he)) ?_ ?_ ?_
    · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Classical.choose_spec (h_ex e he)).1
    · intro e₁ he₁ e₂ he₂ heq
      rw [(Classical.choose_spec (h_ex e₁ he₁)).2, (Classical.choose_spec (h_ex e₂ he₂)).2, heq]
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hmem : Pi.single r (1 : Fin p) ∈
          Finset.univ.filter fun e : Fin t → Fin p ↦ ∑ i, (e i).val * w i = 1 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Finset.sum_eq_single r]
        · simp [Nat.mod_eq_of_lt hp.one_lt, hr]
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · simp
      refine ⟨Pi.single r (1 : Fin p), hmem, ?_⟩
      have hspec := (Classical.choose_spec (h_ex _ hmem)).2
      have hval := congrArg (fun f : Fin t → Fin p ↦ (f r).val) hspec
      by_contra hne
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne), Fin.val_zero] at hval
      have h1 : (1 : Fin p).val = 1 := Nat.mod_eq_of_lt hp.one_lt
      omega
  obtain ⟨hq1, hsub1⟩ := finrank_ker_pow_quotient_eq_card_jennings w b hspan 1
  rw [Submodule.pow_one] at hq1 hsub1
  exact ⟨hq1.trans (hwt1.trans hcnt_rank), hsub1.trans (hwt1.trans hcnt_rank)⟩

/-- Over a field $F$ of characteristic $p$, $\dim_F(\Delta_F(G)/\Delta_F(G)^2) = \mathrm{rank}(G)$
for every finite $p$-group $G$. -/
theorem finrank_ker_augmentation_quotient_sq_eq_rank (F : Type*) [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] (G : Type*) [Group G] [Finite G] (hG : IsPGroup p G) :
    Module.finrank F
      ((RingHom.ker (MonoidAlgebra.augmentation F G)).restrictScalars F ⧸
        (((RingHom.ker (MonoidAlgebra.augmentation F G)) ^ 2).restrictScalars F).submoduleOf
          ((RingHom.ker (MonoidAlgebra.augmentation F G)).restrictScalars F)) =
      Group.rank G :=
  (finrank_quotient_sq_and_sub_eq_rank hG).1

/-- Difference-dimension form of the rank identity:
$\dim_F \Delta_F(G) - \dim_F \Delta_F(G)^2 = \mathrm{rank}(G)$. -/
theorem finrank_ker_augmentation_sub_finrank_sq_eq_rank (F : Type*) [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] (G : Type*) [Group G] [Finite G] (hG : IsPGroup p G) :
    Module.finrank F ((RingHom.ker (MonoidAlgebra.augmentation F G)).restrictScalars F) -
      Module.finrank F
        (((RingHom.ker (MonoidAlgebra.augmentation F G)) ^ 2).restrictScalars F) =
      Group.rank G :=
  (finrank_quotient_sq_and_sub_eq_rank hG).2

end NilpotencyAndRank

/-! ### 5. Jennings' Poincar\'e polynomial and Zassenhaus factor recovery -/

section PoincareAndRecovery

/-- **Jennings' Poincar\'e polynomial formula**:
$\sum_{i=0}^M \dim_F(\Delta_F(G)^i/\Delta_F(G)^{i+1})\, X^i =
\prod_{w=1}^{N-1} (1 + X^w + \dots + X^{(p-1)w})^{\log_p |\Gamma_w(G)/\Gamma_{w+1}(G)|}$. -/
theorem jennings_poincare_polynomial (F : Type*) [Field F] {p : ℕ} [CharP F p] [Fact p.Prime]
    (G : Type*) [Group G] [Finite G] (hG : IsPGroup p G) {M N : ℕ}
    (hM : (RingHom.ker (MonoidAlgebra.augmentation F G)) ^ (M + 1) = ⊥)
    (hN : Subgroup.restrictedLowerPCentralSeries p G N = ⊥) :
    ∑ i ∈ Finset.range (M + 1),
      (Module.finrank F
        (((RingHom.ker (MonoidAlgebra.augmentation F G)) ^ i).restrictScalars F ⧸
          (((RingHom.ker (MonoidAlgebra.augmentation F G)) ^ (i + 1)).restrictScalars
            F).submoduleOf _) : Polynomial ℤ) * Polynomial.X ^ i =
      ∏ w ∈ Finset.Ico 1 N,
        (∑ j ∈ Finset.range p, (Polynomial.X : Polynomial ℤ) ^ (j * w)) ^
          Nat.log p (Nat.card (↥(Subgroup.restrictedLowerPCentralSeries p G w) ⧸
            (Subgroup.restrictedLowerPCentralSeries p G (w + 1)).subgroupOf _)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨t, x, w, b, -, hw, -, hspan, hcard⟩ := exists_jenningsBasis F G hG
  have hM_bound : ∀ e : Fin t → Fin p, ∑ r : Fin t, (e r).val * w r < M + 1 := fun e ↦ by
    by_contra! hge
    have hmem : b e ∈ ((RingHom.ker (MonoidAlgebra.augmentation F G)) ^
        (M + 1)).restrictScalars F :=
      hspan (M + 1) ▸ Submodule.subset_span ⟨e, hge, rfl⟩
    change b e ∈ (RingHom.ker (MonoidAlgebra.augmentation F G)) ^ (M + 1) at hmem
    rw [hM, Ideal.mem_bot] at hmem; exact b.ne_zero e hmem
  have hN_bound : ∀ r : Fin t, w r < N := fun r ↦ by
    by_contra! hge
    have hbot : x r ∈ Subgroup.restrictedLowerPCentralSeries p G N :=
      Subgroup.restrictedLowerPCentralSeries_antitone p G hge (hw r).2.1
    rw [hN, Subgroup.mem_bot] at hbot
    exact (hw r).2.2 (hbot ▸ Subgroup.one_mem _)
  have hlhs : ∑ i ∈ Finset.range (M + 1), (Module.finrank F
      (((RingHom.ker (MonoidAlgebra.augmentation F G)) ^ i).restrictScalars F ⧸
        (((RingHom.ker (MonoidAlgebra.augmentation F G)) ^ (i + 1)).restrictScalars
          F).submoduleOf _) : Polynomial ℤ) * Polynomial.X ^ i =
      ∑ e : Fin t → Fin p, (Polynomial.X : Polynomial ℤ) ^ (∑ r : Fin t, (e r).val * w r) := by
    have hterm : ∀ i ∈ Finset.range (M + 1), (Module.finrank F
        (((RingHom.ker (MonoidAlgebra.augmentation F G)) ^ i).restrictScalars F ⧸
          (((RingHom.ker (MonoidAlgebra.augmentation F G)) ^ (i + 1)).restrictScalars
            F).submoduleOf _) : Polynomial ℤ) * Polynomial.X ^ i =
        ∑ e ∈ Finset.univ.filter fun e : Fin t → Fin p ↦ ∑ r, (e r).val * w r = i,
          (Polynomial.X : Polynomial ℤ) ^ (∑ r, (e r).val * w r) := fun i _ ↦ by
      rw [(finrank_ker_pow_quotient_eq_card_jennings w b hspan i).1,
        Finset.sum_congr rfl (fun e he ↦ by rw [(Finset.mem_filter.mp he).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hterm]
    exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (M + 1))
      (g := fun e : Fin t → Fin p ↦ ∑ r : Fin t, (e r).val * w r)
      (fun e _ ↦ Finset.mem_range.mpr (hM_bound e))
      (fun e ↦ (Polynomial.X : Polynomial ℤ) ^ (∑ r : Fin t, (e r).val * w r))
  rw [hlhs]
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (fun r (j : Fin p) ↦ (Polynomial.X : Polynomial ℤ) ^ (j.val * w r))]
  simp_rw [fun r ↦ Fin.sum_univ_eq_sum_range (fun j ↦ (Polynomial.X : Polynomial ℤ) ^ (j * w r)) p]
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.Ico 1 N) (g := w)
    (fun r _ ↦ Finset.mem_Ico.mpr ⟨(hw r).1, hN_bound r⟩)
    (fun r ↦ ∑ j ∈ Finset.range p, (Polynomial.X : Polynomial ℤ) ^ (j * w r))]
  refine Finset.prod_congr rfl fun w₀ hw₀ ↦ ?_
  have hw₀1 : 1 ≤ w₀ := (Finset.mem_Ico.mp hw₀).1
  rw [hcard w₀ hw₀1, Nat.log_pow hp.one_lt]
  have hprod_eq : (∏ r ∈ Finset.univ.filter (fun r ↦ w r = w₀),
      ∑ j ∈ Finset.range p, (Polynomial.X : Polynomial ℤ) ^ (j * w r)) =
      ∏ _ ∈ Finset.univ.filter (fun r ↦ w r = w₀),
        ∑ j ∈ Finset.range p, (Polynomial.X : Polynomial ℤ) ^ (j * w₀) :=
    Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
  rw [hprod_eq, Finset.prod_const]

private lemma prod_geom_pow_eq_imp_exp_eq {p N : ℕ} (hp : 1 < p) (d₁ d₂ : ℕ → ℕ)
    (hprod : ∏ w ∈ Finset.Ico 1 N,
        (∑ j ∈ Finset.range p, (Polynomial.X : Polynomial ℤ) ^ (j * w)) ^ d₁ w =
      ∏ w ∈ Finset.Ico 1 N,
        (∑ j ∈ Finset.range p, (Polynomial.X : Polynomial ℤ) ^ (j * w)) ^ d₂ w) :
    ∀ w ∈ Finset.Ico 1 N, d₁ w = d₂ w := by
  let Q : ℕ → Polynomial ℤ := fun w ↦ ∑ j ∈ Finset.range p, Polynomial.X ^ (j * w)
  have hQ_coeff0 : ∀ w, 1 ≤ w → (Q w).coeff 0 = 1 := fun w hw ↦ by
    simp only [Q, Polynomial.finsetSum_coeff]; rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; rw [Polynomial.coeff_X_pow]; simp [hj, show w ≠ 0 by omega]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  have hQ_ne : ∀ w, 1 ≤ w → Q w ≠ 0 := fun w hw h0 ↦ by
    have := hQ_coeff0 w hw; rw [h0, Polynomial.coeff_zero] at this; exact one_ne_zero this.symm
  have hX_mul : ∀ k : ℕ, ∀ A B : Polynomial ℤ,
      Polynomial.X ^ k ∣ (A - 1) → Polynomial.X ^ k ∣ (B - 1) → Polynomial.X ^ k ∣ (A * B - 1) :=
    fun k A B ⟨C₁, h1⟩ ⟨C₂, h2⟩ ↦ by
      rw [show A * B - 1 = (A - 1) * B + (B - 1) by ring, h1, h2]
      exact ⟨C₁ * B + C₂, by ring⟩
  have hX_pow_one : ∀ k : ℕ, ∀ A : Polynomial ℤ,
      Polynomial.X ^ k ∣ (A - 1) → ∀ m : ℕ, Polynomial.X ^ k ∣ (A ^ m - 1) := fun k A hA m ↦ by
    induction m with | zero => simp | succ m ih => rw [pow_succ]; exact hX_mul k _ _ ih hA
  have hQ_gt : ∀ w₀ w : ℕ, w₀ < w → Polynomial.X ^ (w₀ + 1) ∣ (Q w - 1) := fun w₀ w hw ↦ by
    rw [Polynomial.X_pow_dvd_iff]; intro d hd
    simp only [Q, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_one]
    by_cases hd0 : d = 0
    · subst hd0; rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; rw [Polynomial.coeff_X_pow]; simp [hj, show w ≠ 0 by omega]
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    · rw [ite_eq_right (fun h ↦ absurd h hd0), sub_zero, Finset.sum_eq_zero]; intro j _
      rw [Polynomial.coeff_X_pow, ite_eq_right]
      intro hmul; rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [zero_mul] at hmul; exact hd0 hmul
      · have : w₀ + 1 ≤ j * w := by nlinarith
        omega
  have hQ_self : ∀ w₀ : ℕ, 1 ≤ w₀ →
      Polynomial.X ^ (w₀ + 1) ∣ (Q w₀ - (1 + Polynomial.X ^ w₀)) := fun w₀ hw₀ ↦ by
    rw [Polynomial.X_pow_dvd_iff]; intro d hd
    simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
    have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
    have h1 : 1 ∈ Finset.range p := Finset.mem_range.mpr hp
    rw [← Finset.add_sum_erase _ _ h0,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by decide, h1⟩), zero_mul, one_mul]
    have hrest : ∑ j ∈ ((Finset.range p).erase 0).erase 1,
        (if d = j * w₀ then (1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_erase] at hj
      rw [ite_eq_right]; intro heq; have hj2 : 2 ≤ j := by omega
      have : w₀ + 1 ≤ j * w₀ := by nlinarith
      omega
    rw [hrest]; ring
  have hQ_pow_self : ∀ w₀ : ℕ, 1 ≤ w₀ → ∀ m : ℕ,
      Polynomial.X ^ (w₀ + 1) ∣ (Q w₀ ^ m - (1 + (m : Polynomial ℤ) * Polynomial.X ^ w₀)) :=
    fun w₀ hw₀ m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        obtain ⟨R₁, h1⟩ := ih; obtain ⟨R₂, h2⟩ := hQ_self w₀ hw₀
        have h2w : Polynomial.X ^ (w₀ + 1) ∣
            ((m : Polynomial ℤ) * Polynomial.X ^ (2 * w₀)) :=
          dvd_mul_of_dvd_right (pow_dvd_pow Polynomial.X (by omega : w₀ + 1 ≤ 2 * w₀)) _
        obtain ⟨R₃, h3⟩ := h2w
        refine ⟨R₁ * Q w₀ + (1 + (m : Polynomial ℤ) * Polynomial.X ^ w₀) * R₂ + R₃, ?_⟩
        calc Q w₀ ^ (m + 1) - (1 + ((m + 1 : ℕ) : Polynomial ℤ) * Polynomial.X ^ w₀)
            = (Q w₀ ^ m - (1 + (m : Polynomial ℤ) * Polynomial.X ^ w₀)) * Q w₀ +
                (1 + (m : Polynomial ℤ) * Polynomial.X ^ w₀) * (Q w₀ - (1 + Polynomial.X ^ w₀)) +
                (m : Polynomial ℤ) * Polynomial.X ^ (2 * w₀) := by
              rw [pow_succ, Nat.cast_add, Nat.cast_one, show 2 * w₀ = w₀ + w₀ by ring, pow_add]
              ring
          _ = Polynomial.X ^ (w₀ + 1) *
                (R₁ * Q w₀ + (1 + (m : Polynomial ℤ) * Polynomial.X ^ w₀) * R₂ + R₃) := by
              rw [h1, h2, h3]; ring
  have hmain : ∀ k : ℕ, k ≤ N → ∀ w ∈ Finset.Ico 1 k, d₁ w = d₂ w := fun k ↦ by
    induction k with
    | zero => intro _ w hw; simp at hw
    | succ k ih =>
      intro hkN w hw
      by_cases hk1 : k = 0
      · subst hk1; simp at hw
      · have ih' := ih (by omega)
        by_cases hwk : w < k
        · exact ih' w (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hw).1, hwk⟩)
        · have hweq : w = k := by simp only [Finset.mem_Ico] at hw; omega
          subst hweq
          have hpre : ∏ u ∈ Finset.Ico 1 w, Q u ^ d₁ u = ∏ u ∈ Finset.Ico 1 w, Q u ^ d₂ u :=
            Finset.prod_congr rfl fun u hu ↦ by rw [ih' u hu]
          have hIco_split : Finset.Ico w N = insert w (Finset.Ico (w + 1) N) := by
            ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hsplit : ∀ d : ℕ → ℕ, ∏ u ∈ Finset.Ico 1 N, Q u ^ d u =
              (∏ u ∈ Finset.Ico 1 w, Q u ^ d u) * Q w ^ d w *
                (∏ u ∈ Finset.Ico (w + 1) N, Q u ^ d u) := fun d ↦ by
            rw [← Finset.prod_Ico_consecutive (fun u ↦ Q u ^ d u)
              (by omega : 1 ≤ w) (by omega : w ≤ N), hIco_split,
              Finset.prod_insert (by simp), mul_assoc]
          have hprod' := hprod
          change ∏ u ∈ Finset.Ico 1 N, Q u ^ d₁ u = ∏ u ∈ Finset.Ico 1 N, Q u ^ d₂ u at hprod'
          rw [hsplit d₁, hsplit d₂, hpre] at hprod'
          have hpre_ne : (∏ u ∈ Finset.Ico 1 w, Q u ^ d₂ u) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun u hu ↦ pow_ne_zero _ (hQ_ne u (Finset.mem_Ico.mp hu).1)
          rw [mul_assoc, mul_assoc] at hprod'; have hcancel := mul_left_cancel₀ hpre_ne hprod'
          have htail : ∀ d : ℕ → ℕ,
              Polynomial.X ^ (w + 1) ∣ (∏ u ∈ Finset.Ico (w + 1) N, Q u ^ d u - 1) := fun d ↦ by
            refine Finset.prod_induction _ (fun P ↦ Polynomial.X ^ (w + 1) ∣ (P - 1))
              (fun _ _ h1 h2 ↦ hX_mul _ _ _ h1 h2) (by rw [sub_self]; exact dvd_zero _) fun u hu ↦
                hX_pow_one _ _ (hQ_gt w u (Finset.mem_Ico.mp hu).1) _
          have hcontra : ∀ (d₁' d₂' : ℕ → ℕ), d₁' w < d₂' w →
              Q w ^ d₁' w * ∏ u ∈ Finset.Ico (w + 1) N, Q u ^ d₁' u =
                Q w ^ d₂' w * ∏ u ∈ Finset.Ico (w + 1) N, Q u ^ d₂' u → False :=
            fun d₁' d₂' hlt heq ↦ by
              let m := d₂' w - d₁' w; have hm : 1 ≤ m := by omega
              have hpow_eq : d₂' w = d₁' w + m := by omega
              rw [hpow_eq, pow_add, mul_assoc] at heq
              have hP1 := mul_left_cancel₀ (pow_ne_zero _ (hQ_ne w (by omega))) heq
              obtain ⟨R₁, hR₁⟩ := htail d₁'
              obtain ⟨R₂, hR₂⟩ := htail d₂'
              obtain ⟨R₃, hR₃⟩ := hQ_pow_self w (by omega) m
              have hdiv_m : Polynomial.X ^ (w + 1) ∣
                  ((m : Polynomial ℤ) * Polynomial.X ^ w) := by
                have hdiff : (m : Polynomial ℤ) * Polynomial.X ^ w =
                    (∏ u ∈ Finset.Ico (w + 1) N, Q u ^ d₁' u - 1) -
                      (Q w ^ m - (1 + (m : Polynomial ℤ) * Polynomial.X ^ w)) *
                        ∏ u ∈ Finset.Ico (w + 1) N, Q u ^ d₂' u -
                      (1 + (m : Polynomial ℤ) * Polynomial.X ^ w) *
                        (∏ u ∈ Finset.Ico (w + 1) N, Q u ^ d₂' u - 1) := by
                  rw [hP1]; ring
                rw [hdiff, hR₁, hR₃, hR₂]
                exact ⟨R₁ - R₃ * ∏ u ∈ Finset.Ico (w + 1) N, Q u ^ d₂' u -
                  (1 + (m : Polynomial ℤ) * Polynomial.X ^ w) * R₂, by ring⟩
              have hcoeff := (Polynomial.X_pow_dvd_iff.mp hdiv_m) w (Nat.lt_succ_self w)
              have hcw : ((m : Polynomial ℤ) * Polynomial.X ^ w).coeff w = (m : ℤ) := by
                rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
              rw [hcw] at hcoeff; omega
          by_contra! hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hcontra d₁ d₂ hlt hcancel
          · exact hcontra d₂ d₁ hgt hcancel.symm
  exact hmain N le_rfl

private lemma augmentationIdeal_pow_pair_eq_bot (F : Type*) [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hG : IsPGroup p G) (hH : IsPGroup p H) :
    ∃ M : ℕ, (RingHom.ker (MonoidAlgebra.augmentation F G)) ^ (M + 1) = ⊥ ∧
      (RingHom.ker (MonoidAlgebra.augmentation F H)) ^ (M + 1) = ⊥ := by
  obtain ⟨MG, hMG⟩ := augmentationIdeal_pow_eq_bot_of_isPGroup F G hG
  obtain ⟨MH, hMH⟩ := augmentationIdeal_pow_eq_bot_of_isPGroup F H hH
  refine ⟨max MG MH,
    eq_bot_iff.mpr ((Ideal.pow_le_pow_right (by omega : MG ≤ max MG MH + 1)).trans hMG.le),
    eq_bot_iff.mpr ((Ideal.pow_le_pow_right (by omega : MH ≤ max MG MH + 1)).trans hMH.le)⟩

private lemma exists_restrictedLowerPCentralSeries_pair_eq_bot (p : ℕ) [Fact p.Prime]
    {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hG : IsPGroup p G) (hH : IsPGroup p H) :
    ∃ N : ℕ, Subgroup.restrictedLowerPCentralSeries p G N = ⊥ ∧
      Subgroup.restrictedLowerPCentralSeries p H N = ⊥ := by
  obtain ⟨NG, -, hNG⟩ := exists_restrictedLowerPCentralSeries_eq_bot G hG
  obtain ⟨NH, -, hNH⟩ := exists_restrictedLowerPCentralSeries_eq_bot H hH
  exact ⟨max NG NH,
    le_bot_iff.mp ((Subgroup.restrictedLowerPCentralSeries_antitone p G
      (le_max_left _ _)).trans_eq hNG),
    le_bot_iff.mp ((Subgroup.restrictedLowerPCentralSeries_antitone p H
      (le_max_right _ _)).trans_eq hNH)⟩

private lemma natCard_restrictedLowerPCentralSeries_quotient_eq_one {p : ℕ} {G : Type*} [Group G]
    {w : ℕ} (hbot : Subgroup.restrictedLowerPCentralSeries p G w = ⊥) :
    Nat.card (↥(Subgroup.restrictedLowerPCentralSeries p G w) ⧸
      (Subgroup.restrictedLowerPCentralSeries p G (w + 1)).subgroupOf _) = 1 := by
  have : Subsingleton (↥(Subgroup.restrictedLowerPCentralSeries p G w) ⧸
      (Subgroup.restrictedLowerPCentralSeries p G (w + 1)).subgroupOf _) := ⟨fun a b ↦ by
    obtain ⟨⟨a, ha⟩, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨⟨b, hb⟩, rfl⟩ := QuotientGroup.mk_surjective b
    rw [hbot, Subgroup.mem_bot] at ha hb; subst ha hb; rfl⟩
  exact Nat.card_unique

/-- **Jennings' factor-order recovery from augmentation ideal dimensions**:
if two finite $p$-groups $G$ and $H$ satisfy $\dim_F \Delta_F(G)^i = \dim_F \Delta_F(H)^i$ for all
$i \in \mathbb{N}$, then $|\Gamma_w(G)/\Gamma_{w+1}(G)| = |\Gamma_w(H)/\Gamma_{w+1}(H)|$ for all
$w \ge 1$. -/
theorem restrictedLowerPCentralSeries_quotient_card_eq_of_finrank_pow_eq (F : Type*) [Field F]
    {p : ℕ} [CharP F p] [Fact p.Prime] {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hG : IsPGroup p G) (hH : IsPGroup p H)
    (hfin : ∀ i : ℕ,
      Module.finrank F
        (((RingHom.ker (MonoidAlgebra.augmentation F G)) ^ i).restrictScalars F) =
      Module.finrank F
        (((RingHom.ker (MonoidAlgebra.augmentation F H)) ^ i).restrictScalars F)) :
    ∀ w : ℕ, 1 ≤ w →
      Nat.card (↥(Subgroup.restrictedLowerPCentralSeries p G w) ⧸
        (Subgroup.restrictedLowerPCentralSeries p G (w + 1)).subgroupOf _) =
      Nat.card (↥(Subgroup.restrictedLowerPCentralSeries p H w) ⧸
        (Subgroup.restrictedLowerPCentralSeries p H (w + 1)).subgroupOf _) := by
  have hp : p.Prime := Fact.out
  obtain ⟨M, hMG', hMH'⟩ := augmentationIdeal_pow_pair_eq_bot F hG hH
  obtain ⟨N, hNG', hNH'⟩ := exists_restrictedLowerPCentralSeries_pair_eq_bot p hG hH
  have hquot_fin : ∀ i : ℕ,
      Module.finrank F (((RingHom.ker (MonoidAlgebra.augmentation F G)) ^
        i).restrictScalars F ⧸ (((RingHom.ker (MonoidAlgebra.augmentation F G)) ^
          (i + 1)).restrictScalars F).submoduleOf _) =
      Module.finrank F (((RingHom.ker (MonoidAlgebra.augmentation F H)) ^
        i).restrictScalars F ⧸ (((RingHom.ker (MonoidAlgebra.augmentation F H)) ^
          (i + 1)).restrictScalars F).submoduleOf _) := fun i ↦ by
    let IG := RingHom.ker (MonoidAlgebra.augmentation F G)
    let IH := RingHom.ker (MonoidAlgebra.augmentation F H)
    have haddG := Submodule.finrank_quotient_add_finrank
      (M := ↥((IG ^ i).restrictScalars F))
      (((IG ^ (i + 1)).restrictScalars F).submoduleOf ((IG ^ i).restrictScalars F))
    have haddH := Submodule.finrank_quotient_add_finrank
      (M := ↥((IH ^ i).restrictScalars F))
      (((IH ^ (i + 1)).restrictScalars F).submoduleOf ((IH ^ i).restrictScalars F))
    have hleG : (IG ^ (i + 1)).restrictScalars F ≤ (IG ^ i).restrictScalars F :=
      Ideal.pow_le_pow_right (Nat.le_succ i)
    have hleH : (IH ^ (i + 1)).restrictScalars F ≤ (IH ^ i).restrictScalars F :=
      Ideal.pow_le_pow_right (Nat.le_succ i)
    rw [LinearEquiv.finrank_eq (Submodule.submoduleOfEquivOfLe hleG)] at haddG
    rw [LinearEquiv.finrank_eq (Submodule.submoduleOfEquivOfLe hleH)] at haddH
    dsimp only [IG, IH] at haddG haddH
    rw [hfin i, hfin (i + 1)] at haddG; omega
  have hpolyG := jennings_poincare_polynomial F G hG hMG' hNG'
  have hpolyH := jennings_poincare_polynomial F H hH hMH' hNH'
  have hlhs_eq : (∑ i ∈ Finset.range (M + 1), (Module.finrank F
      (((RingHom.ker (MonoidAlgebra.augmentation F G)) ^ i).restrictScalars F ⧸
        (((RingHom.ker (MonoidAlgebra.augmentation F G)) ^ (i + 1)).restrictScalars
          F).submoduleOf _) : Polynomial ℤ) * Polynomial.X ^ i) =
      ∑ i ∈ Finset.range (M + 1), (Module.finrank F
      (((RingHom.ker (MonoidAlgebra.augmentation F H)) ^ i).restrictScalars F ⧸
        (((RingHom.ker (MonoidAlgebra.augmentation F H)) ^ (i + 1)).restrictScalars
          F).submoduleOf _) : Polynomial ℤ) * Polynomial.X ^ i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hquot_fin i]
  have hlog_eq := prod_geom_pow_eq_imp_exp_eq hp.one_lt _ _
    (hpolyG.symm.trans (hlhs_eq.trans hpolyH))
  obtain ⟨_, _, _, _, -, -, -, -, hcardG⟩ := exists_jenningsBasis F G hG
  obtain ⟨_, _, _, _, -, -, -, -, hcardH⟩ := exists_jenningsBasis F H hH
  intro w hw
  by_cases hwN : w < N
  · have hkG := hcardG w hw; have hkH := hcardH w hw
    have hlog := hlog_eq w (Finset.mem_Ico.mpr ⟨hw, hwN⟩)
    rw [hkG, hkH, Nat.log_pow hp.one_lt, Nat.log_pow hp.one_lt] at hlog
    rw [hkG, hkH, hlog]
  · have hNle : N ≤ w := Nat.le_of_not_lt hwN
    have hbotG : Subgroup.restrictedLowerPCentralSeries p G w = ⊥ :=
      le_bot_iff.mp ((Subgroup.restrictedLowerPCentralSeries_antitone p G hNle).trans_eq hNG')
    have hbotH : Subgroup.restrictedLowerPCentralSeries p H w = ⊥ :=
      le_bot_iff.mp ((Subgroup.restrictedLowerPCentralSeries_antitone p H hNle).trans_eq hNH')
    rw [natCard_restrictedLowerPCentralSeries_quotient_eq_one hbotG,
      natCard_restrictedLowerPCentralSeries_quotient_eq_one hbotH]

/-- Quotient-dimension form of Jennings' factor recovery:
if $\dim_F(\Delta_F(G)^i/\Delta_F(G)^{i+1}) = \dim_F(\Delta_F(H)^i/\Delta_F(H)^{i+1})$ for all
$i$, then $|\Gamma_w(G)/\Gamma_{w+1}(G)| = |\Gamma_w(H)/\Gamma_{w+1}(H)|$ for all $w \ge 1$. -/
theorem restrictedLowerPCentralSeries_quotient_card_eq_of_finrank_quotient_eq (F : Type*) [Field F]
    {p : ℕ} [CharP F p] [Fact p.Prime] {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hG : IsPGroup p G) (hH : IsPGroup p H)
    (hquot : ∀ i : ℕ,
      Module.finrank F
        (((RingHom.ker (MonoidAlgebra.augmentation F G)) ^ i).restrictScalars F ⧸
          (((RingHom.ker (MonoidAlgebra.augmentation F G)) ^ (i + 1)).restrictScalars
            F).submoduleOf _) =
      Module.finrank F
        (((RingHom.ker (MonoidAlgebra.augmentation F H)) ^ i).restrictScalars F ⧸
          (((RingHom.ker (MonoidAlgebra.augmentation F H)) ^ (i + 1)).restrictScalars
            F).submoduleOf _)) :
    ∀ w : ℕ, 1 ≤ w →
      Nat.card (↥(Subgroup.restrictedLowerPCentralSeries p G w) ⧸
        (Subgroup.restrictedLowerPCentralSeries p G (w + 1)).subgroupOf _) =
      Nat.card (↥(Subgroup.restrictedLowerPCentralSeries p H w) ⧸
        (Subgroup.restrictedLowerPCentralSeries p H (w + 1)).subgroupOf _) := by
  have hp : p.Prime := Fact.out
  obtain ⟨M, hMG', hMH'⟩ := augmentationIdeal_pow_pair_eq_bot F hG hH
  obtain ⟨N, hNG', hNH'⟩ := exists_restrictedLowerPCentralSeries_pair_eq_bot p hG hH
  have hlog_eq := prod_geom_pow_eq_imp_exp_eq hp.one_lt _ _
    ((jennings_poincare_polynomial F G hG hMG' hNG').symm.trans
      ((Finset.sum_congr rfl fun i _ ↦ by rw [hquot i]).trans
        (jennings_poincare_polynomial F H hH hMH' hNH')))
  obtain ⟨_, _, _, _, -, -, -, -, hcardG⟩ := exists_jenningsBasis F G hG
  obtain ⟨_, _, _, _, -, -, -, -, hcardH⟩ := exists_jenningsBasis F H hH
  intro w hw; by_cases hwN : w < N
  · have hlog := hlog_eq w (Finset.mem_Ico.mpr ⟨hw, hwN⟩)
    rw [hcardG w hw, hcardH w hw, Nat.log_pow hp.one_lt, Nat.log_pow hp.one_lt] at hlog
    rw [hcardG w hw, hcardH w hw, hlog]
  · rw [natCard_restrictedLowerPCentralSeries_quotient_eq_one (le_bot_iff.mp
        ((Subgroup.restrictedLowerPCentralSeries_antitone p G
          (Nat.le_of_not_lt hwN)).trans_eq hNG')),
      natCard_restrictedLowerPCentralSeries_quotient_eq_one (le_bot_iff.mp
        ((Subgroup.restrictedLowerPCentralSeries_antitone p H
          (Nat.le_of_not_lt hwN)).trans_eq hNH'))]

/-- **Isomorphism invariance of Zassenhaus factor cardinalities**:
any $F$-algebra isomorphism $F[G] \simeq_F F[H]$ preserves all factor cardinalities
$|\Gamma_w(G)/\Gamma_{w+1}(G)| = |\Gamma_w(H)/\Gamma_{w+1}(H)|$. -/
theorem restrictedLowerPCentralSeries_quotient_card_eq_of_algEquiv {F : Type*} [Field F] {p : ℕ}
    [CharP F p] [Fact p.Prime] {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hG : IsPGroup p G) (hH : IsPGroup p H)
    (e : MonoidAlgebra F G ≃ₐ[F] MonoidAlgebra F H) :
    ∀ w : ℕ, 1 ≤ w →
      Nat.card (↥(Subgroup.restrictedLowerPCentralSeries p G w) ⧸
        (Subgroup.restrictedLowerPCentralSeries p G (w + 1)).subgroupOf _) =
      Nat.card (↥(Subgroup.restrictedLowerPCentralSeries p H w) ⧸
        (Subgroup.restrictedLowerPCentralSeries p H (w + 1)).subgroupOf _) := by
  let IG := RingHom.ker (MonoidAlgebra.augmentation F G)
  let IH := RingHom.ker (MonoidAlgebra.augmentation F H)
  let M : TwoSidedIdeal (MonoidAlgebra F G) :=
    TwoSidedIdeal.ker ((MonoidAlgebra.augmentation F H).comp e.toRingHom)
  have hMmax : M.IsMaximal := by
    rw [TwoSidedIdeal.isMaximal_iff]; refine ⟨fun htop ↦ ?_, fun J hJ ↦ eq_top_iff.mpr fun z _ ↦ ?_⟩
    · have h1 : (1 : MonoidAlgebra F G) ∈ (⊤ : TwoSidedIdeal (MonoidAlgebra F G)) := by simp
      rw [← htop, TwoSidedIdeal.mem_ker, RingHom.comp_apply, map_one, map_one] at h1
      exact one_ne_zero h1
    · obtain ⟨u, huJ, huM⟩ := exists_mem_notMem_of_lt hJ
      rw [TwoSidedIdeal.mem_ker, RingHom.comp_apply] at huM
      have heu : IsUnit (e u) := (isUnit_iff_augmentation_ne_zero hH (e u)).mpr (by simpa using huM)
      obtain ⟨v, hv⟩ := (MulEquiv.isUnit_map e.toMulEquiv).mp heu
      rw [← hv] at huJ
      have h1 : (1 : MonoidAlgebra F G) ∈ J := by
        simpa [Units.mul_inv] using J.mul_mem_right (v : _) (v⁻¹ : _) huJ
      simpa using J.mul_mem_left z 1 h1
  have hMeq := eq_ker_augmentation_of_isMaximal hG hMmax
  have hker_eq : ∀ z : MonoidAlgebra F G, e z ∈ IH ↔ z ∈ IG := fun z ↦ by
    simpa [M, IG, IH, TwoSidedIdeal.mem_ker, RingHom.mem_ker] using SetLike.ext_iff.mp hMeq z
  have himg_pow : ∀ i : ℕ, (∀ z : MonoidAlgebra F G, z ∈ IG ^ i → e z ∈ IH ^ i) ∧
      (∀ w : MonoidAlgebra F H, w ∈ IH ^ i → e.symm w ∈ IG ^ i) := fun i ↦ by
    induction i with
    | zero => exact ⟨fun _ _ ↦ by
          rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top,
        fun _ _ ↦ by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩
    | succ i ih =>
      refine ⟨fun z hz ↦ ?_, fun w hw ↦ ?_⟩
      · rw [Ideal.IsTwoSided.pow_succ] at hz
        refine Submodule.mul_induction_on hz (fun a ha b hb ↦ ?_) (fun _ _ hx hy ↦ map_add e _ _ ▸
          add_mem hx hy)
        rw [map_mul, Ideal.IsTwoSided.pow_succ];
        exact Ideal.mul_mem_mul ((hker_eq a).mpr ha) (ih.1 b hb)
      · rw [Ideal.IsTwoSided.pow_succ] at hw
        refine Submodule.mul_induction_on hw (fun a ha b hb ↦ ?_) (fun _ _ hx hy ↦
          map_add e.symm _ _ ▸ add_mem hx hy)
        rw [map_mul, Ideal.IsTwoSided.pow_succ]
        exact Ideal.mul_mem_mul ((hker_eq (e.symm a)).mp (by rwa [AlgEquiv.apply_symm_apply]))
          (ih.2 b hb)
  refine restrictedLowerPCentralSeries_quotient_card_eq_of_finrank_pow_eq F hG hH fun i ↦ ?_
  refine LinearEquiv.finrank_eq
    { toFun := fun z ↦ ⟨e z.val, (himg_pow i).1 z.val z.property⟩
      invFun := fun w ↦ ⟨e.symm w.val, (himg_pow i).2 w.val w.property⟩
      left_inv := fun z ↦ Subtype.ext (e.symm_apply_apply z.val)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.val)
      map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add e z₁.val z₂.val)
      map_smul' := fun c z ↦ Subtype.ext (map_smul e c z.val) }

end PoincareAndRecovery

end MonoidAlgebra


end
