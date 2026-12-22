/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import PaperLib.GroupTheory.Perm.PrimeDegree.Basic

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.Cyclotomic.Gal
import PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle
import PaperLib.GroupTheory.Perm.PrimeDegree.BurnsideCharacters
import TauCeti.GroupTheory.GroupAction.Transitive

/-!
# Burnside's Prime-Degree Permutation Group Theorem

This module proves Burnside's theorem on transitive permutation groups of prime degree under
standard Lean axioms: every pretransitive subgroup $A \le \mathrm{Sym}(\Omega)$ on a finite set
$\Omega$ of prime cardinality $q$ is either conjugate into the one-dimensional affine group
$\mathrm{AGL}(1, q)$ on $\mathrm{ZMod}\,q$ (hence solvable with a normal Sylow $q$-subgroup), or
$2$-pretransitive with a nonabelian simple normal subgroup.

## Main results

- `Equiv.Perm.burnside_prime_degree`: Burnside's dichotomy for pretransitive subgroups
  $A \le \mathrm{Sym}(\mathrm{ZMod}\,q)$ ($q$ prime).
- `Equiv.Perm.burnside_prime_degree_of_card`: general formulation over any finite carrier
  $\Omega$ of prime cardinality $q$.
- `Equiv.Perm.burnside_prime_degree_witness_alternating_fin_five`: positive witness showing
  $\mathrm{Alt}(\mathrm{Fin}\,5)$ lies in the $2$-transitive nonabelian simple branch.
- `Equiv.Perm.burnside_prime_degree_sharpness_not_literal_subgroup_zmod_five`: sharpness witness on
  $\mathrm{ZMod}\,5$ showing conjugation by $\mathrm{Sym}(\mathrm{ZMod}\,5)$ is essential in the
  affine branch.

## References

- W. Burnside, *On some Properties of Groups of Odd Order*, Proc. London Math. Soc. **s1-33**
  (1900), no. 1, 162–185, `doi:10.1112/plms/s1-33.1.162`.
- W. Burnside, *Theory of Groups of Finite Order*, 2nd ed., Cambridge University Press, 1911,
  `doi:10.1017/cbo9781139237253`.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics **163**,
  Springer, 1996, `doi:10.1007/978-1-4612-0731-3`.
- I. M. Isaacs, *Character Theory of Finite Groups*, AMS Chelsea Publishing, 2006,
  `doi:10.1090/chel/359`.
- P. M. Neumann, *Transitive permutation groups of prime degree*, Lecture Notes in Mathematics
  **319**, Springer, 1973, 520–535, `doi:10.1007/bfb0065209`.
* Arda Demirhan, Jacob Miller, Yixu Qiu, Thomas J. Tucker, Zheng Zhu, *Transitive and
  non-transitive subgroups of permutation groups*, arXiv:2311.11497 (2023) (source licensed
  under CC BY 4.0).

## Tags

permutation group, prime degree, Burnside theorem, affine group, 2-transitive
-/

public section

namespace Equiv.Perm

open Equiv.Perm.PrimeDegree

section BurnsideMain

private lemma zmod_pow_val_eq {q : ℕ} {F : Type*} [Monoid F] {ζ : F}
    (hζ : ζ ^ q = 1) (n : ℕ) : ζ ^ (n : ZMod q).val = ζ ^ n := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod n q]
  rw [pow_add, pow_mul, hζ, one_pow, one_mul]

private lemma zmod_pow_add {q : ℕ} [NeZero q] {F : Type*} [Monoid F] {ζ : F}
    (hζ : ζ ^ q = 1) (a b : ZMod q) : ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ← Nat.cast_add]
  rw [zmod_pow_val_eq hζ, pow_add]

private lemma npow_addLeft_one_apply (q : ℕ) (n : ℕ) (x : ZMod q) :
    (Equiv.addLeft (1 : ZMod q) ^ n) x = (n : ZMod q) + x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp only [Equiv.coe_addLeft, Nat.cast_add, Nat.cast_one]
    ring

private lemma pow_addLeft_one_val {q : ℕ} [NeZero q] (y : ZMod q) :
    Equiv.addLeft (1 : ZMod q) ^ y.val = Equiv.addLeft y := by
  ext z
  rw [npow_addLeft_one_apply, ZMod.natCast_zmod_val]
  rfl

private lemma image_mul_assoc {G : Type*} [Group G] [DecidableEq G] (C : Finset G) (a b : G) :
    C.image ((a * b) * ·) = (C.image (b * ·)).image (a * ·) := by
  ext x
  simp only [Finset.mem_image]
  refine ⟨fun ⟨c, hc, hcx⟩ ↦ ⟨b * c, ⟨c, hc, rfl⟩, by simp [← hcx, mul_assoc]⟩,
    fun ⟨_, ⟨c, hc, rfl⟩, hcx⟩ ↦ ⟨c, hc, by simpa [mul_assoc] using hcx⟩⟩

private lemma not_sq_dvd_factorial_of_prime {q : ℕ} (hp : q.Prime) :
    ¬ q ^ 2 ∣ Nat.factorial q := by
  intro hq2_dvd
  rw [← Nat.mul_factorial_pred hp.ne_zero, sq] at hq2_dvd
  exact hp.dvd_factorial.not.mpr (Nat.not_le_of_gt (Nat.sub_lt hp.pos zero_lt_one))
    ((Nat.mul_dvd_mul_iff_left hp.pos).mp hq2_dvd)

private lemma prime_dvd_natCard_of_isPretransitive {q : ℕ}
    (H : Subgroup (Equiv.Perm (ZMod q))) (hH : MulAction.IsPretransitive H (ZMod q)) :
    q ∣ Nat.card H := by
  have _ := hH
  have hdvd := TauCeti.natCard_dvd_natCard_of_isPretransitive H (X := ZMod q)
  rwa [Nat.card_zmod] at hdvd

private lemma galois_pow_unit_exists {q M : ℕ} [NeZero M]
    {L : Type*} [Field L] [Algebra ℚ L] [IsCyclotomicExtension {M} ℚ L]
    (hMq : q ∣ M) (hζM : (IsCyclotomicExtension.zeta M ℚ L ^ (M / q)) ^ M = 1)
    (u : (ZMod q)ˣ) :
    ∃ γ : L ≃ₐ[ℚ] L,
      γ (IsCyclotomicExtension.zeta M ℚ L ^ (M / q)) =
        (IsCyclotomicExtension.zeta M ℚ L ^ (M / q)) ^ (u : ZMod q).val := by
  have hMpos : 0 < M := NeZero.pos M
  have hdiv_ne : M / q ≠ 0 := fun h ↦
    NeZero.ne M (by rw [← Nat.div_mul_cancel hMq, h, zero_mul])
  have hηM : IsPrimitiveRoot (IsCyclotomicExtension.zeta M ℚ L) M :=
    IsCyclotomicExtension.zeta_spec M ℚ L
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta M ℚ L ^ (M / q)) q := by
    have h := hηM.pow_of_dvd hdiv_ne (Nat.div_dvd_of_dvd hMq)
    rwa [Nat.div_div_self hMq (NeZero.ne M)] at h
  obtain ⟨ũ, hũ⟩ := ZMod.unitsMap_surjective hMq u
  refine ⟨(IsCyclotomicExtension.autEquivPow L
    (Polynomial.cyclotomic.irreducible_rat hMpos)).symm ũ, ?_⟩
  have h1 := IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one L
    (Polynomial.cyclotomic.irreducible_rat hMpos)
    ((IsCyclotomicExtension.autEquivPow L (Polynomial.cyclotomic.irreducible_rat hMpos)).symm ũ)
    hζM
  have hmod : (((ũ : ZMod M).val : ℕ) : ZMod q) = (u : ZMod q) := by
    rw [← ZMod.cast_natCast hMq, ZMod.natCast_zmod_val, ← ZMod.unitsMap_val hMq, hũ]
  rw [h1, MulEquiv.apply_symm_apply, ← zmod_pow_val_eq hζ.pow_eq_one, hmod]

private lemma coset_index_ge_two {q : ℕ} [Fact q.Prime] {L : Type*} [Field L] [CharZero L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ q) (A' : Subgroup (Equiv.Perm (ZMod q)))
    (hA' : MulAction.IsPretransitive A' (ZMod q)) (htA' : Equiv.addLeft (1 : ZMod q) ∈ A')
    (hNot2' : ¬ MulAction.IsMultiplyPretransitive A' (ZMod q) 2)
    (k : ℕ) (C₁ : Finset (ZMod q)ˣ) (h1C₁ : (1 : (ZMod q)ˣ) ∈ C₁) (hC₁card : C₁.card = k)
    (hC₁inv : ∀ g : A', ∀ v ∈ unitSpan ζ C₁, permAct g.val v ∈ unitSpan ζ C₁)
    (hk_min : ∀ C' : Finset (ZMod q)ˣ, C'.Nonempty →
      (∀ g : A', ∀ v ∈ unitSpan ζ C', permAct g.val v ∈ unitSpan ζ C') → k ≤ C'.card)
    (H : Subgroup (ZMod q)ˣ) [DecidablePred (· ∈ H)]
    (hmemH_iff : ∀ u : (ZMod q)ˣ, u ∈ H ↔ u ∈ C₁) :
    2 ≤ Fintype.card ((ZMod q)ˣ ⧸ H) := by
  classical
  have hp : q.Prime := Fact.out
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hp.ne_one
  -- Step 1: Assume `|(ZMod q)ˣ / H| < 2`, forcing `C₁ = Finset.univ`, and pick separated orbits.
  by_contra hs_lt
  have hsub_quot : Subsingleton ((ZMod q)ˣ ⧸ H) :=
    Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hC₁_univ : C₁ = Finset.univ := by
    ext u
    simp only [Finset.mem_univ, iff_true]
    rw [← hmemH_iff]
    have hq_eq : (u : (ZMod q)ˣ ⧸ H) = ((1 : (ZMod q)ˣ) : (ZMod q)ˣ ⧸ H) :=
      Subsingleton.elim _ _
    simpa using QuotientGroup.leftRel_apply.mp (Quotient.exact hq_eq.symm)
  have hnot_stab : ¬ MulAction.IsPretransitive (MulAction.stabilizer A' (0 : ZMod q))
      (SubMulAction.ofStabilizer A' (0 : ZMod q)) := by
    rwa [← MulAction.is_one_pretransitive_iff, ← SubMulAction.ofStabilizer.isMultiplyPretransitive]
  rw [MulAction.isPretransitive_iff] at hnot_stab
  push Not at hnot_stab
  obtain ⟨u₀, v₀, huv₀⟩ := hnot_stab
  let u : (ZMod q)ˣ := Units.mk0 u₀.val u₀.property
  let v : (ZMod q)ˣ := Units.mk0 v₀.val v₀.property
  let A₀ := MulAction.stabilizer A' (0 : ZMod q)
  let O : Finset (ZMod q)ˣ :=
    Finset.univ.filter (fun z : (ZMod q)ˣ ↦ ∃ a : A₀, a.val.val (u : ZMod q) = (z : ZMod q))
  have huO : u ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, rfl⟩⟩
  have hvO : v ∉ O := fun hvmem ↦
    let ⟨a, ha⟩ := (Finset.mem_filter.mp hvmem).2
    huv₀ a (Subtype.ext ha)
  -- Step 2: Build the `A'`-equivariant orbital convolution operator `FO` on `unitSpan ζ C₁`.
  let FO : (ZMod q → L) →ₗ[L] (ZMod q → L) :=
    { toFun := fun f x ↦ ∑ z ∈ O, f (x + (z : ZMod q))
      map_add' := fun _ _ ↦ by ext x; simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext x; simp [Finset.mul_sum] }
  have hFO_comm : ∀ g : A', FO ∘ₗ permAct g.val = permAct g.val ∘ₗ FO := by
    intro g
    ext f x
    dsimp only [FO, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [permAct_apply]
    let x' : ZMod q := g.val⁻¹ x
    let h_perm : Equiv.Perm (ZMod q) := Equiv.addLeft (-x') * g.val⁻¹ * Equiv.addLeft x
    have hh_mem : h_perm ∈ A' := by
      have hpow_mem : ∀ y : ZMod q, Equiv.addLeft y ∈ A' := fun y ↦ by
        rw [← pow_addLeft_one_val y]
        exact A'.pow_mem htA' y.val
      exact A'.mul_mem (A'.mul_mem (hpow_mem (-x')) (A'.inv_mem g.property)) (hpow_mem x)
    have hh_stab : (⟨h_perm, hh_mem⟩ : A') ∈ A₀ := by
      change h_perm 0 = 0
      simp [h_perm, Equiv.addLeft, x']
    let h₀ : A₀ := ⟨⟨h_perm, hh_mem⟩, hh_stab⟩
    have hh_ne : ∀ z : (ZMod q)ˣ, h_perm (z : ZMod q) ≠ 0 := fun z hz ↦
      Units.ne_zero z (h_perm.injective (hz.trans (show h_perm 0 = 0 from hh_stab).symm))
    refine Finset.sum_bij (fun z _ ↦ Units.mk0 (h_perm (z : ZMod q)) (hh_ne z))
      (fun z hz ↦ let ⟨a, ha⟩ := (Finset.mem_filter.mp hz).2
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h₀ * a,
          by change h_perm (a.val.val (u : ZMod q)) = h_perm (z : ZMod q); rw [ha]⟩⟩)
      (fun _ _ _ _ heq ↦ Units.ext (h_perm.injective (congrArg Units.val heq)))
      (fun w hw ↦ by
        obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hw).2
        have h0 : h_perm 0 = 0 := hh_stab
        have hinv_ne : h_perm⁻¹ (w : ZMod q) ≠ 0 := fun hz ↦
          Units.ne_zero w (h_perm⁻¹.injective (hz.trans (by apply h_perm.injective; simp [h0])))
        exact ⟨Units.mk0 (h_perm⁻¹ (w : ZMod q)) hinv_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨h₀⁻¹ * a, by change h_perm⁻¹ (a.val.val (u : ZMod q)) = h_perm⁻¹ (w : ZMod q); rw [ha]⟩⟩,
          Units.ext (by simp)⟩)
      (fun z _ ↦ by
        have hact : g.val⁻¹ (x + (z : ZMod q)) = x' + h_perm (z : ZMod q) := by
          change g.val⁻¹ (x + (z : ZMod q)) = x' + (-x' + g.val⁻¹ (x + (z : ZMod q)))
          abel
        simp only [Units.val_mk0]
        exact congrArg (fun t ↦ (LinearMap.single L (fun _ ↦ L) f 1) t) hact)
  have hFO_chi : ∀ c : (ZMod q)ˣ,
      FO (chiVec ζ (c : ZMod q)) = (∑ z ∈ O, ζ ^ ((c : ZMod q) * (z : ZMod q)).val) •
        chiVec ζ (c : ZMod q) := fun c ↦ by
    ext x
    simp only [FO, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, chiVec_apply,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [← zmod_pow_add hζ.pow_eq_one]; congr 2; ring
  have hFO_unit : ∀ w ∈ unitSpan ζ C₁, FO w ∈ unitSpan ζ C₁ := fun w hw ↦ by
    rw [hC₁_univ, unitSpan_def] at hw ⊢
    induction hw using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨c, rfl⟩ := hx
      rw [hFO_chi c]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
    | zero => simp
    | add _ _ _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
    | smul _ _ _ ihx => rw [map_smul]; exact Submodule.smul_mem _ _ ihx
  let FO_sub : unitSpan ζ C₁ →ₗ[L] unitSpan ζ C₁ := FO.restrict hFO_unit
  obtain ⟨α, hα⟩ := schur_hom_eq_smul_id_of_minimal hζ A' htA' ⟨1, h1C₁⟩ hC₁inv
    (fun C' hne hinv ↦ hC₁card.symm ▸ hk_min C' hne hinv) FO_sub
    (fun g ↦ by
      ext w x
      simp only [LinearMap.comp_apply, restrictPermAct_apply_coe, FO_sub,
        LinearMap.restrict_apply]
      exact (congrFun (LinearMap.congr_fun (hFO_comm g) w.val) x).symm)
  -- Step 3: Compare eigenvalues of `FO` at `c = v * u⁻¹` and `1` against linear independence.
  have heig_eq : ∀ c : (ZMod q)ˣ, (∑ z ∈ O, ζ ^ ((c : ZMod q) * (z : ZMod q)).val) = α :=
    fun c ↦ by
      have hcC₁ : c ∈ C₁ := hC₁_univ ▸ Finset.mem_univ c
      have h1 := congrArg Subtype.val (LinearMap.congr_fun hα (unitSpanBasis hζ C₁ ⟨c, hcC₁⟩))
      have h2 : ((FO_sub (unitSpanBasis hζ C₁ ⟨c, hcC₁⟩) : unitSpan ζ C₁) : ZMod q → L) =
          (∑ z ∈ O, ζ ^ ((c : ZMod q) * (z : ZMod q)).val) • chiVec ζ (c : ZMod q) := by
        simpa [FO_sub, unitSpanBasis_apply] using hFO_chi c
      rw [h2, LinearMap.smul_apply, LinearMap.id_apply, SetLike.val_smul,
        unitSpanBasis_apply] at h1
      simpa [chiVec_apply] using congrFun h1 0
  let c := v * u⁻¹
  have hsum_zero : (∑ z ∈ O, ζ ^ ((c : ZMod q) * (z : ZMod q)).val) -
      (∑ z ∈ O, ζ ^ (z : ZMod q).val) = 0 := by
    have h1 := heig_eq 1
    simp only [Units.val_one, one_mul] at h1
    rw [heig_eq c, h1, sub_self]
  let β : Fin q → ℚ := fun i ↦
    (if ∃ z ∈ O, ((c * z : (ZMod q)ˣ) : ZMod q).val = i.val then (1 : ℚ) else 0) -
    (if ∃ z ∈ O, (z : ZMod q).val = i.val then (1 : ℚ) else 0)
  have hsum_val : ∀ d : (ZMod q)ˣ, (∑ i : Fin q,
      (if ∃ z ∈ O, ((d * z : (ZMod q)ˣ) : ZMod q).val = i.val then (1 : L) else 0) * ζ ^ i.val) =
      ∑ z ∈ O, ζ ^ ((d : ZMod q) * (z : ZMod q)).val := fun d ↦ by
    let f : (ZMod q)ˣ → Fin q := fun z ↦ ⟨((d * z : (ZMod q)ˣ) : ZMod q).val, ZMod.val_lt _⟩
    have hinj : ∀ z₁ ∈ O, ∀ z₂ ∈ O, f z₁ = f z₂ → z₁ = z₂ :=
      fun _ _ _ _ heq ↦ mul_left_cancel (Units.ext (ZMod.val_injective q (Fin.ext_iff.mp heq)))
    rw [← Finset.sum_subset (Finset.subset_univ (O.image f)) fun i _ hi ↦ by
      have hnot : ¬ ∃ z ∈ O, ((d * z : (ZMod q)ˣ) : ZMod q).val = i.val :=
        fun ⟨z, hz, hval⟩ ↦ hi (Finset.mem_image.mpr ⟨z, hz, Fin.ext hval⟩)
      rw [ite_eq_right hnot, zero_mul], Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun z hz ↦ by
      have hex : ∃ w ∈ O, ((d * w : (ZMod q)ˣ) : ZMod q).val = (f z).val := ⟨z, hz, rfl⟩
      rw [ite_eq_left hex, one_mul]
      rfl
  have hβ_sum : ∑ i : Fin q, (β i : L) * ζ ^ i.val = 0 := by
    have h1 := hsum_val c
    have h2 := hsum_val 1
    simp only [one_mul, Units.val_one] at h2
    have hsub : (∑ i : Fin q, (β i : L) * ζ ^ i.val) =
        (∑ i : Fin q, (if ∃ z ∈ O, ((c * z : (ZMod q)ˣ) : ZMod q).val = i.val then (1 : L) else 0) *
          ζ ^ i.val) -
        (∑ i : Fin q, (if ∃ z ∈ O, (z : ZMod q).val = i.val then (1 : L) else 0) * ζ ^ i.val) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [β, Rat.cast_sub]; split_ifs <;> ring
    rw [hsub, h1, h2, hsum_zero]
  have h0v := (hζ.sum_eq_zero_iff_forall_eq hp β).mp hβ_sum ⟨0, hp.pos⟩
    ⟨(v : ZMod q).val, ZMod.val_lt _⟩
  have hβ0 : β ⟨0, hp.pos⟩ = 0 := by
    have h1 : ¬ ∃ z ∈ O, ((c * z : (ZMod q)ˣ) : ZMod q).val = 0 :=
      fun ⟨z, _, hval⟩ ↦ Units.ne_zero (c * z) ((ZMod.val_eq_zero _).mp hval)
    have h2 : ¬ ∃ z ∈ O, (z : ZMod q).val = 0 :=
      fun ⟨z, _, hval⟩ ↦ Units.ne_zero z ((ZMod.val_eq_zero _).mp hval)
    dsimp only [β]
    rw [ite_eq_right h1, ite_eq_right h2, sub_self]
  have hβv : β ⟨(v : ZMod q).val, ZMod.val_lt _⟩ = 1 := by
    have h1 : ∃ z ∈ O, ((c * z : (ZMod q)ˣ) : ZMod q).val = (v : ZMod q).val :=
      ⟨u, huO, by simp only [c, inv_mul_cancel_right]⟩
    have h2 : ¬ ∃ z ∈ O, (z : ZMod q).val = (v : ZMod q).val :=
      fun ⟨z, hzO, hval⟩ ↦ hvO (Units.ext (ZMod.val_injective q hval) ▸ hzO)
    dsimp only [β]
    rw [ite_eq_left h1, ite_eq_right h2, sub_zero]
  rw [hβ0, hβv] at h0v
  norm_num at h0v

private lemma sum_q_elts_eq_sum_sylow {q : ℕ} [Fact q.Prime]
    {A' : Subgroup (Equiv.Perm (ZMod q))} [Fintype A'] [Fintype (Sylow q A')]
    [DecidableEq A'] [∀ P : Sylow q A', DecidablePred (· ∈ P)]
    (hsylow_exists : ∀ g : A', q ∣ orderOf g → ∃! P : Sylow q A', g ∈ P)
    (hsylow_mem_dvd : ∀ (P : Sylow q A') (g : A'), g ∈ P → g ≠ 1 → q ∣ orderOf g)
    {M : Type*} [AddCommMonoid M] (F : A' → M) :
    (∑ g : A', if q ∣ orderOf g then F g else 0) =
      ∑ P : Sylow q A', ∑ g : A', if g ∈ P ∧ g ≠ 1 then F g else 0 := by
  classical
  have hp : q.Prime := Fact.out
  have hpart : ∀ g : A', (if q ∣ orderOf g then F g else 0) =
      ∑ P : Sylow q A', if g ∈ P ∧ g ≠ 1 then F g else 0 := fun g ↦ by
    by_cases hgq : q ∣ orderOf g
    · rw [ite_eq_left hgq]
      obtain ⟨P₀, hP₀, hP₀_uniq⟩ := hsylow_exists g hgq
      have hg1 : g ≠ 1 := by rintro rfl; rw [orderOf_one] at hgq; exact hp.not_dvd_one hgq
      have hsingle : ∀ P : Sylow q A',
          (if g ∈ P ∧ g ≠ 1 then F g else 0) = if P = P₀ then F g else 0 := fun P ↦ by
        by_cases hP : P = P₀
        · subst hP; simp [hP₀, hg1]
        · have hnot : ¬ (g ∈ P ∧ g ≠ 1) := fun ⟨hgP, _⟩ ↦ hP (hP₀_uniq P hgP)
          rw [ite_eq_right hnot, ite_eq_right hP]
      simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]
    · rw [ite_eq_right hgq]
      exact (Finset.sum_eq_zero fun P _ ↦
        ite_eq_right fun ⟨hgP, hg1⟩ ↦ hgq (hsylow_mem_dvd P g hgP hg1)).symm
  simp_rw [hpart]
  exact Finset.sum_comm

private lemma sum_fixedPoints_eq_card {q : ℕ} [Fact q.Prime]
    (A' : Subgroup (Equiv.Perm (ZMod q))) [Fintype A']
    (hA' : MulAction.IsPretransitive A' (ZMod q)) :
    (∑ g : A', (Finset.univ.filter (fun x : ZMod q ↦ g.val x = x)).card) = Fintype.card A' := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hstab_eq : ∀ x : ZMod q,
      Fintype.card (MulAction.stabilizer A' x) =
        Fintype.card (MulAction.stabilizer A' (0 : ZMod q)) := by
    intro x
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq A' (0 : ZMod q) x
    have ha0 : a.val 0 = x := ha
    exact Fintype.card_congr
      { toFun := fun ⟨g, hg⟩ ↦ ⟨a⁻¹ * g * a, by
          rw [MulAction.mem_stabilizer_iff] at hg ⊢
          change (a⁻¹ * g * a) • (0 : ZMod q) = 0
          calc (a⁻¹ * g * a) • (0 : ZMod q)
            _ = a.val⁻¹ (g.val (a.val 0)) := rfl
            _ = a.val⁻¹ (g.val x) := by rw [ha0]
            _ = a.val⁻¹ x := by rw [show g.val x = x from hg]
            _ = 0 := by rw [← ha0]; exact a.val.symm_apply_apply 0⟩
        invFun := fun ⟨g, hg⟩ ↦ ⟨a * g * a⁻¹, by
          rw [MulAction.mem_stabilizer_iff] at hg ⊢
          change (a * g * a⁻¹) • x = x
          calc (a * g * a⁻¹) • x
            _ = a.val (g.val (a.val⁻¹ x)) := rfl
            _ = a.val (g.val 0) := by
              rw [← ha0]
              exact congrArg (fun t ↦ a.val (g.val t)) (a.val.symm_apply_apply 0)
            _ = a.val 0 := by rw [show g.val 0 = 0 from hg]
            _ = x := ha0⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp [mul_assoc])
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp [mul_assoc]) }
  have hstab_card : ∀ x : ZMod q,
      (∑ g : A', if g.val x = x then 1 else 0) = Fintype.card (MulAction.stabilizer A' x) :=
    fun x ↦ by rw [← Finset.card_filter, Fintype.card_subtype]; rfl
  simp_rw [hstab_card, hstab_eq, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group A' (0 : ZMod q)
  have horb_card : Fintype.card (MulAction.orbit A' (0 : ZMod q)) = q := by
    rw [← Nat.card_eq_fintype_card, MulAction.orbit_eq_univ A' 0, Nat.card_coe_set_eq,
      Set.ncard_univ, Nat.card_zmod]
  simpa [horb_card] using horb

private lemma orderOf_addLeft_one_sub {q : ℕ} [Fact q.Prime]
    (A' : Subgroup (Equiv.Perm (ZMod q))) (htA' : Equiv.addLeft (1 : ZMod q) ∈ A') :
    orderOf (⟨Equiv.addLeft (1 : ZMod q), htA'⟩ : A') = q := by
  have hp : q.Prime := Fact.out
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hp.ne_one
  let t₀ : A' := ⟨Equiv.addLeft (1 : ZMod q), htA'⟩
  rw [(Subgroup.orderOf_coe t₀).symm]
  let τ₀ : Equiv.Perm (ZMod q) := Equiv.addLeft (1 : ZMod q)
  have hpow : τ₀ ^ q = 1 := by
    ext x
    rw [npow_addLeft_one_apply, CharP.cast_eq_zero, zero_add]
    rfl
  rcases hp.eq_one_or_self_of_dvd (orderOf τ₀) (orderOf_dvd_of_pow_eq_one hpow) with h1 | hq
  · exfalso
    have h0 : τ₀ 0 = (1 : Equiv.Perm (ZMod q)) 0 := by rw [orderOf_eq_one_iff.mp h1]
    simp [τ₀] at h0
  · exact hq

private lemma orderOf_eq_prime_of_dvd {q : ℕ} [Fact q.Prime]
    (A' : Subgroup (Equiv.Perm (ZMod q))) (g : A') (hgq : q ∣ orderOf g) :
    orderOf g = q := by
  have hp : q.Prime := Fact.out
  let m := orderOf g / q
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (orderOf_pos g) hgq) hp.pos
  have hm_mul : m * q = orderOf g := Nat.div_mul_cancel hgq
  let h : A' := g ^ m
  have hh_ord : orderOf h = q := by
    rw [orderOf_pow' g hm_pos.ne', ← hm_mul, Nat.gcd_mul_right_left,
      Nat.mul_div_cancel_left q hm_pos]
  obtain ⟨τ₁, hτ₁⟩ :=
    isConj_iff.mp (isConj_addLeft_one_of_orderOf_eq ((Subgroup.orderOf_coe h).trans hh_ord))
  have htrans_h : MulAction.IsPretransitive (Subgroup.zpowers h.val) (ZMod q) := ⟨fun x y ↦ by
    refine ⟨⟨h.val ^ (τ₁ y - τ₁ x).val,
      (Subgroup.zpowers h.val).pow_mem (Subgroup.mem_zpowers h.val) _⟩, ?_⟩
    change (h.val ^ (τ₁ y - τ₁ x).val) x = y
    have hτ₁_inv : h.val = τ₁⁻¹ * Equiv.addLeft (1 : ZMod q) * τ₁ := by
      calc h.val = τ₁⁻¹ * (τ₁ * h.val * τ₁⁻¹) * τ₁ := by group
        _ = τ₁⁻¹ * Equiv.addLeft (1 : ZMod q) * τ₁ := by rw [hτ₁]
    have hconj : h.val ^ (τ₁ y - τ₁ x).val =
        τ₁⁻¹ * (Equiv.addLeft (1 : ZMod q)) ^ (τ₁ y - τ₁ x).val * τ₁ := by
      rw [hτ₁_inv]
      simpa only [inv_inv] using
        conj_pow (a := τ₁⁻¹) (b := Equiv.addLeft (1 : ZMod q)) (i := (τ₁ y - τ₁ x).val)
    rw [hconj]
    change τ₁⁻¹ (((Equiv.addLeft (1 : ZMod q)) ^ (τ₁ y - τ₁ x).val) (τ₁ x)) = y
    rw [npow_addLeft_one_apply, ZMod.natCast_zmod_val, sub_add_cancel]
    exact τ₁.symm_apply_apply y⟩
  have hg_mem_zp : g.val ∈ Subgroup.zpowers h.val :=
    centralizer_zpowers_eq_of_isPretransitive h.val htrans_h ▸
      Subgroup.mem_centralizer_iff.mpr fun _ ⟨j, hj⟩ ↦
        hj ▸ congrArg Subtype.val ((Commute.self_pow g m).zpow_right j).symm
  obtain ⟨k_int, hk_int⟩ := Subgroup.mem_zpowers_iff.mp hg_mem_zp
  have hh_pow_q : h ^ q = 1 :=
    Eq.subst (motive := fun n ↦ h ^ n = 1) hh_ord (pow_orderOf_eq_one h)
  have hg_pow_q : g ^ q = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow, ← hk_int, ← zpow_natCast, ← zpow_mul, mul_comm k_int q,
      zpow_mul, zpow_natCast, ← Subgroup.coe_pow, hh_pow_q, Subgroup.coe_one, one_zpow]
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hg_pow_q) hgq

private lemma dvd_orderOf_of_mem_sylow {q : ℕ} [Fact q.Prime]
    {A' : Subgroup (Equiv.Perm (ZMod q))} (T_syl : Sylow q A')
    (ht₀_q : ∀ x ∈ (T_syl : Subgroup A'), x ^ q = 1)
    (P : Sylow q A') (g : A') (hgP : g ∈ P) (hg1 : g ≠ 1) :
    q ∣ orderOf g := by
  have hp : q.Prime := Fact.out
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq A' T_syl P
  have hgT : a⁻¹ * g * a ∈ (T_syl : Subgroup A') := by
    rw [← ha] at hgP
    obtain ⟨x, hx, rfl⟩ := hgP
    have hx' : x ∈ (T_syl : Subgroup A') := hx
    simpa [mul_assoc] using hx'
  have hconj_q : (a⁻¹ * g * a) ^ q = 1 := ht₀_q _ hgT
  have hg_q : g ^ q = 1 := by
    have hpow_conj : ∀ n : ℕ, a⁻¹ * (g ^ n) * a = (a⁻¹ * g * a) ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_succ, ← ih]; exact Subtype.ext (by simp [mul_assoc])
    have h1 : a⁻¹ * (g ^ q) * a = 1 := (hpow_conj q).trans hconj_q
    have hconj_eq : a * (a⁻¹ * g ^ q * a) * a⁻¹ = g ^ q := Subtype.ext (by simp [mul_assoc])
    rw [← hconj_eq, h1]
    simp
  rcases hp.eq_one_or_self_of_dvd (orderOf g) (orderOf_dvd_of_pow_eq_one hg_q) with h1 | hq
  · exact (hg1 (orderOf_eq_one_iff.mp h1)).elim
  · exact dvd_of_eq hq.symm

private lemma sum_psi_sylow {q k : ℕ} [Fact q.Prime] {L : Type*} [Field L] [CharZero L]
    [Algebra ℚ L] {ζ : L} (hζ : IsPrimitiveRoot ζ q) (A' : Subgroup (Equiv.Perm (ZMod q)))
    [Fintype A'] [∀ P : Sylow q A', DecidablePred (· ∈ P)]
    (htA' : Equiv.addLeft (1 : ZMod q) ∈ A')
    {H : Subgroup (ZMod q)ˣ} [DecidableEq ((ZMod q)ˣ ⧸ H)]
    (cosetFinset : (ZMod q)ˣ ⧸ H → Finset (ZMod q)ˣ)
    (hcoset_card : ∀ C_cos : (ZMod q)ˣ ⧸ H, (cosetFinset C_cos).card = k)
    (hcoset_ne : ∀ C_cos : (ZMod q)ˣ ⧸ H, (cosetFinset C_cos).Nonempty)
    (hcoset_inv : ∀ C_cos : (ZMod q)ˣ ⧸ H,
      ∀ g : A', ∀ v ∈ unitSpan ζ (cosetFinset C_cos),
        permAct g.val v ∈ unitSpan ζ (cosetFinset C_cos))
    (hcoset_disj : Pairwise (fun C_cos₁ C_cos₂ : (ZMod q)ˣ ⧸ H ↦
      _root_.Disjoint (cosetFinset C_cos₁) (cosetFinset C_cos₂)))
    (σ_conj : L ≃ₐ[ℚ] L) (hσ_conj : σ_conj ζ = (ζ ^ (1 : ZMod q).val)⁻¹)
    (T_syl : Sylow q A')
    (hT_eq : (T_syl : Subgroup A') = Subgroup.zpowers ⟨Equiv.addLeft (1 : ZMod q), htA'⟩)
    (P : Sylow q A') (C_cos₁ C_cos₂ : (ZMod q)ˣ ⧸ H) :
    (∑ g : A', if g ∈ P ∧ g ≠ 1 then
      psi ζ (cosetFinset C_cos₁) g.val * σ_conj (psi ζ (cosetFinset C_cos₂) g.val) else 0) =
    if C_cos₁ = C_cos₂ then (q : L) * k - (k : L) ^ 2 else -((k : L) ^ 2) := by
  classical
  have hp : q.Prime := Fact.out
  let t₀ : A' := ⟨Equiv.addLeft (1 : ZMod q), htA'⟩
  have ht₀_ord : orderOf t₀ = q := orderOf_addLeft_one_sub A' htA'
  have hconj_eq : ∀ u v : A', u * (u⁻¹ * v * u) * u⁻¹ = v :=
    fun _ _ ↦ Subtype.ext (by simp [mul_assoc])
  have hconj_inv_eq : ∀ u v : A', u⁻¹ * (u * v * u⁻¹) * u = v :=
    fun _ _ ↦ Subtype.ext (by simp [mul_assoc])
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq A' T_syl P
  have hconj_psi : ∀ (C_cos : (ZMod q)ˣ ⧸ H) (x : A'),
      psi ζ (cosetFinset C_cos) (a * x * a⁻¹).val =
        psi ζ (cosetFinset C_cos) x.val := fun C_cos x ↦ by
    rw [← trace_restrictPermAct_eq_psi hζ A' _ (hcoset_inv C_cos),
      ← trace_restrictPermAct_eq_psi hζ A' _ (hcoset_inv C_cos),
      restrictPermAct_mul, restrictPermAct_mul, LinearMap.trace_comp_comm',
      ← LinearMap.comp_assoc, ← restrictPermAct_mul, inv_mul_cancel,
      restrictPermAct_one, LinearMap.id_comp]
  have hbij_j : ∀ j : (ZMod q)ˣ, a * t₀ ^ (j : ZMod q).val * a⁻¹ ∈ P ∧
      a * t₀ ^ (j : ZMod q).val * a⁻¹ ≠ 1 := fun j ↦ by
    refine ⟨by
      rw [← ha]
      exact ⟨t₀ ^ (j : ZMod q).val,
        (T_syl : Subgroup A').pow_mem (hT_eq ▸ Subgroup.mem_zpowers t₀) _, rfl⟩, fun h1 ↦ ?_⟩
    have ht_ne1 : t₀ ^ (j : ZMod q).val ≠ 1 :=
      pow_ne_one_of_lt_orderOf (ZMod.val_pos.mpr (Units.ne_zero j)).ne'
        (by rw [ht₀_ord]; exact ZMod.val_lt (j : ZMod q))
    exact ht_ne1 (by
      conv_lhs => rw [← hconj_inv_eq a (t₀ ^ (j : ZMod q).val), h1]
      simp)
  have hinj_j : ∀ j₁ ∈ (Finset.univ : Finset (ZMod q)ˣ),
      ∀ j₂ ∈ (Finset.univ : Finset (ZMod q)ˣ),
      a * t₀ ^ (j₁ : ZMod q).val * a⁻¹ =
        a * t₀ ^ (j₂ : ZMod q).val * a⁻¹ → j₁ = j₂ := fun j₁ _ j₂ _ heq ↦ by
    have hpow_eq : t₀ ^ (j₁ : ZMod q).val = t₀ ^ (j₂ : ZMod q).val := by
      rw [← hconj_inv_eq a (t₀ ^ (j₁ : ZMod q).val), heq, hconj_inv_eq]
    exact Units.ext (ZMod.val_injective q (pow_injOn_Iio_orderOf
      (by rw [ht₀_ord]; exact ZMod.val_lt (j₁ : ZMod q))
      (by rw [ht₀_ord]; exact ZMod.val_lt (j₂ : ZMod q)) hpow_eq))
  have hsurj_j : ∀ g ∈ Finset.univ.filter (fun g : A' ↦ g ∈ P ∧ g ≠ 1),
      ∃ j, ∃ (_ : j ∈ (Finset.univ : Finset (ZMod q)ˣ)),
        a * t₀ ^ (j : ZMod q).val * a⁻¹ = g := fun g hg ↦ by
    obtain ⟨hgP, hg1⟩ := (Finset.mem_filter.mp hg).2
    have hconj_inv : a⁻¹ * g * a ∈ (T_syl : Subgroup A') := by
      rw [← ha] at hgP
      obtain ⟨x, hx, rfl⟩ := hgP
      have hx' : x ∈ (T_syl : Subgroup A') := hx
      simpa [mul_assoc] using hx'
    obtain ⟨m_int, hm_int⟩ := Subgroup.mem_zpowers_iff.mp (hT_eq ▸ hconj_inv)
    have hq_pos_int : (0 : ℤ) < q := Int.natCast_pos.mpr hp.pos
    have hm_eq : a⁻¹ * g * a = t₀ ^ (m_int % q).toNat := by
      rw [← hm_int]
      conv_lhs => rw [← Int.mul_ediv_add_emod m_int q]
      have hq_pow : t₀ ^ (q : ℤ) = 1 := by
        rw [zpow_natCast]
        exact Eq.subst (motive := fun n ↦ t₀ ^ n = 1) ht₀_ord (pow_orderOf_eq_one t₀)
      rw [zpow_add, zpow_mul, hq_pow, one_zpow, one_mul, ← zpow_natCast,
        Int.toNat_of_nonneg (Int.emod_nonneg m_int hq_pos_int.ne')]
    have hm_lt : (m_int % q).toNat < q := by
      have hlt : m_int % q < q := Int.emod_lt_of_pos m_int hq_pos_int
      omega
    have hzmod_ne0 : ((m_int % q).toNat : ZMod q) ≠ 0 := fun h0 ↦ by
      have hm0 : (m_int % q).toNat = 0 :=
        Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff (m_int % q).toNat q).mp h0) hm_lt
      rw [hm0, pow_zero] at hm_eq
      exact hg1 (by
        conv_lhs => rw [← hconj_eq a g, hm_eq]
        simp)
    let j : (ZMod q)ˣ := Units.mk0 ((m_int % q).toNat : ZMod q) hzmod_ne0
    refine ⟨j, Finset.mem_univ j, ?_⟩
    rw [show (j : ZMod q).val = (m_int % q).toNat from ZMod.val_natCast_of_lt hm_lt,
      ← hm_eq, hconj_eq]
  rw [← Finset.sum_filter]
  have hsum_j : (∑ g ∈ Finset.univ.filter (fun g : A' ↦ g ∈ P ∧ g ≠ 1),
      psi ζ (cosetFinset C_cos₁) g.val * σ_conj (psi ζ (cosetFinset C_cos₂) g.val)) =
      ∑ j : (ZMod q)ˣ,
        psi ζ (cosetFinset C_cos₁) (a * t₀ ^ (j : ZMod q).val * a⁻¹).val *
          σ_conj (psi ζ (cosetFinset C_cos₂) (a * t₀ ^ (j : ZMod q).val * a⁻¹).val) :=
    (Finset.sum_bij (s := (Finset.univ : Finset (ZMod q)ˣ))
      (fun j _ ↦ a * t₀ ^ (j : ZMod q).val * a⁻¹)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbij_j j⟩)
      hinj_j hsurj_j fun _ _ ↦ rfl).symm
  rw [hsum_j]
  simp_rw [hconj_psi]
  have ht_pow_eq : ∀ j : (ZMod q)ˣ, (t₀ ^ (j : ZMod q).val).val = Equiv.addLeft (j : ZMod q) :=
    fun j ↦ by rw [Subgroup.coe_pow]; exact pow_addLeft_one_val (j : ZMod q)
  simp_rw [ht_pow_eq]
  have hdisj_or_eq : _root_.Disjoint (cosetFinset C_cos₁) (cosetFinset C_cos₂) ∨
      cosetFinset C_cos₁ = cosetFinset C_cos₂ :=
    if heq : C_cos₁ = C_cos₂ then Or.inr (congrArg cosetFinset heq) else Or.inl (hcoset_disj heq)
  have hcos_eq_iff : (cosetFinset C_cos₁ = cosetFinset C_cos₂) ↔ (C_cos₁ = C_cos₂) :=
    ⟨fun h ↦ by
      by_contra hne
      obtain ⟨c, hc⟩ := hcoset_ne C_cos₁
      exact Finset.disjoint_left.mp (hcoset_disj hne) hc (h ▸ hc), congrArg cosetFinset⟩
  rw [sum_psi_zpowers_addLeft_one hζ σ_conj hσ_conj (hcoset_card C_cos₁) (hcoset_card C_cos₂)
    hdisj_or_eq]
  simp only [hcos_eq_iff]

private lemma exists_normal_card_eq_of_not_two_pretransitive_aux
    {q M : ℕ} [Fact q.Prime] [NeZero M]
    {L : Type*} [Field L] [CharZero L] [Algebra ℚ L] [IsCyclotomicExtension {M} ℚ L]
    (hMq : q ∣ M) (A' : Subgroup (Equiv.Perm (ZMod q)))
    (hA' : MulAction.IsPretransitive A' (ZMod q)) (htA' : Equiv.addLeft (1 : ZMod q) ∈ A')
    (hNot2' : ¬ MulAction.IsMultiplyPretransitive A' (ZMod q) 2)
    (hM_dvd : ∀ g : A', orderOf g * q ∣ M) :
    ∃ σ' : Equiv.Perm (ZMod q),
      Subgroup.map (MulAut.conj σ').toMonoidHom A' ≤ affinePermSubgroup q := by
  classical
  have : Fintype A' := Fintype.ofFinite _
  have hp : q.Prime := Fact.out
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hp.ne_one
  have hMne : M ≠ 0 := NeZero.ne M
  -- Step 1: Set up the primitive `q`-th root of unity `ζ` and Galois action on `(ZMod q)ˣ`.
  let η : L := IsCyclotomicExtension.zeta M ℚ L
  have hηM : IsPrimitiveRoot η M := IsCyclotomicExtension.zeta_spec M ℚ L
  let ζ : L := η ^ (M / q)
  have hdiv_ne : M / q ≠ 0 := fun h ↦ hMne (by rw [← Nat.div_mul_cancel hMq, h, zero_mul])
  have hζ : IsPrimitiveRoot ζ q := by
    have h := hηM.pow_of_dvd hdiv_ne (Nat.div_dvd_of_dvd hMq)
    rwa [Nat.div_div_self hMq hMne] at h
  have hζM : ζ ^ M = 1 := by obtain ⟨r, hr⟩ := hMq; rw [hr, pow_mul, hζ.pow_eq_one, one_pow]
  have hgal_exists : ∀ u : (ZMod q)ˣ, ∃ γ : L ≃ₐ[ℚ] L, γ ζ = ζ ^ (u : ZMod q).val :=
    galois_pow_unit_exists hMq hζM
  -- Step 2: Partition `(ZMod q)ˣ` into `s ≥ 2` minimal `A'`-invariant cosets of size `k`.
  let IsAInv : Finset (ZMod q)ˣ → Prop := fun C ↦
    ∀ g : A', ∀ v ∈ unitSpan ζ C, permAct g.val v ∈ unitSpan ζ C
  have hex_k : ∃ n : ℕ, ∃ C : Finset (ZMod q)ˣ, C.Nonempty ∧ IsAInv C ∧ C.card = n :=
    ⟨(Finset.univ : Finset (ZMod q)ˣ).card, Finset.univ, ⟨1, Finset.mem_univ _⟩,
      fun g _ hv ↦ permAct_mem_unitSpan_univ hζ g.val hv, rfl⟩
  let k : ℕ := Nat.find hex_k
  obtain ⟨C₀, hC₀ne, hC₀inv, hC₀card⟩ := Nat.find_spec hex_k
  have hk_min : ∀ C' : Finset (ZMod q)ˣ, C'.Nonempty → IsAInv C' → k ≤ C'.card :=
    fun C' hne hinv ↦ Nat.find_min' hex_k ⟨C', hne, hinv, rfl⟩
  obtain ⟨c₀, hc₀C₀⟩ := hC₀ne
  let C₁ : Finset (ZMod q)ˣ := C₀.image (c₀⁻¹ * ·)
  have h1C₁ : (1 : (ZMod q)ˣ) ∈ C₁ := Finset.mem_image.mpr ⟨c₀, hc₀C₀, inv_mul_cancel c₀⟩
  have hC₁ne : C₁.Nonempty := ⟨1, h1C₁⟩
  have hC₁inv : IsAInv C₁ :=
    let ⟨γ, hγ⟩ := hgal_exists c₀⁻¹
    unitSpan_invariant_image_of_gal hζ A' C₀ hC₀inv c₀⁻¹ γ hγ
  have hC₁card : C₁.card = k := by
    rw [Finset.card_image_of_injective C₀ (mul_right_injective c₀⁻¹), hC₀card]
  have hk_pos : 0 < k := hC₁card ▸ hC₁ne.card_pos
  have himg_inv : ∀ u : (ZMod q)ˣ, IsAInv (C₁.image (u * ·)) := fun u ↦
    let ⟨γ, hγ⟩ := hgal_exists u
    unitSpan_invariant_image_of_gal hζ A' C₁ hC₁inv u γ hγ
  have himg_eq_or_disj : ∀ u : (ZMod q)ˣ,
      C₁.image (u * ·) = C₁ ∨ _root_.Disjoint (C₁.image (u * ·)) C₁ := fun u ↦ by
    by_cases hdisj : _root_.Disjoint (C₁.image (u * ·)) C₁
    · exact Or.inr hdisj
    · left
      obtain ⟨x, hx₁, hx₂⟩ := Finset.not_disjoint_iff.mp hdisj
      let C₁₂ := C₁.image (u * ·) ∩ C₁
      have hC₁₂inv : IsAInv C₁₂ := fun g v hv ↦ by
        rw [← unitSpan_inf hζ, Submodule.mem_inf] at hv ⊢
        exact ⟨himg_inv u g v hv.1, hC₁inv g v hv.2⟩
      have hC₁₂_eq1 : C₁₂ = C₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (hC₁card ▸ hk_min C₁₂ ⟨x, Finset.mem_inter.mpr ⟨hx₁, hx₂⟩⟩ hC₁₂inv)
      have hsub_left : C₁ ⊆ C₁.image (u * ·) := fun x hx ↦ by
        rw [← hC₁₂_eq1] at hx
        exact (Finset.mem_inter.mp hx).1
      exact (Finset.eq_of_subset_of_card_le hsub_left (Finset.card_image_le (f := (u * ·)))).symm
  let H : Subgroup (ZMod q)ˣ :=
    { carrier := { u : (ZMod q)ˣ | C₁.image (u * ·) = C₁ }
      mul_mem' := fun {u v} hu hv ↦ by
        change C₁.image ((u * v) * ·) = C₁
        rw [image_mul_assoc, hv, hu]
      one_mem' := by change C₁.image ((1 : (ZMod q)ˣ) * ·) = C₁; simp
      inv_mem' := fun {u} hu ↦ by
        change C₁.image (u⁻¹ * ·) = C₁
        have himg : C₁.image (u⁻¹ * ·) = (C₁.image (u * ·)).image (u⁻¹ * ·) := by rw [hu]
        rw [himg, ← image_mul_assoc, inv_mul_cancel]
        simp }
  have hmemH_iff : ∀ u : (ZMod q)ˣ, u ∈ H ↔ u ∈ C₁ := fun u ↦
    ⟨fun hu ↦ (hu : C₁.image (u * ·) = C₁) ▸ Finset.mem_image.mpr ⟨1, h1C₁, mul_one u⟩,
     fun hu ↦ (himg_eq_or_disj u).resolve_right fun hdisj ↦
       Finset.disjoint_left.mp hdisj (Finset.mem_image.mpr ⟨1, h1C₁, mul_one u⟩) hu⟩
  let cosetFinset : (ZMod q)ˣ ⧸ H → Finset (ZMod q)ˣ :=
    Quotient.lift (fun u : (ZMod q)ˣ ↦ C₁.image (u * ·)) fun u v huv ↦ by
      have huv' : C₁.image ((u⁻¹ * v) * ·) = C₁ := QuotientGroup.leftRel_apply.mp huv
      calc C₁.image (u * ·)
        _ = (C₁.image ((u⁻¹ * v) * ·)).image (u * ·) := by rw [huv']
        _ = C₁.image ((u * (u⁻¹ * v)) * ·) := (image_mul_assoc C₁ u (u⁻¹ * v)).symm
        _ = C₁.image (v * ·) := by simp
  have hcoset_mk : ∀ u : (ZMod q)ˣ, cosetFinset (u : (ZMod q)ˣ ⧸ H) = C₁.image (u * ·) :=
    fun _ ↦ rfl
  have hcoset_card : ∀ C_cos : (ZMod q)ˣ ⧸ H, (cosetFinset C_cos).card = k :=
    Quotient.ind fun u ↦ by
      rw [hcoset_mk, Finset.card_image_of_injective C₁ (mul_right_injective u), hC₁card]
  have hcoset_ne : ∀ C_cos : (ZMod q)ˣ ⧸ H, (cosetFinset C_cos).Nonempty :=
    Quotient.ind fun u ↦ ⟨u * 1, hcoset_mk u ▸ Finset.mem_image.mpr ⟨1, h1C₁, rfl⟩⟩
  have hcoset_inv : ∀ C_cos : (ZMod q)ˣ ⧸ H, IsAInv (cosetFinset C_cos) :=
    Quotient.ind fun u ↦ hcoset_mk u ▸ himg_inv u
  have hcoset_disj : Pairwise (fun C_cos₁ C_cos₂ : (ZMod q)ˣ ⧸ H ↦
      _root_.Disjoint (cosetFinset C_cos₁) (cosetFinset C_cos₂)) := by
    intro C_cos₁ C_cos₂ hne
    induction C_cos₁ using Quotient.ind with | _ u₁
    induction C_cos₂ using Quotient.ind with | _ u₂
    rw [hcoset_mk, hcoset_mk, Finset.disjoint_left]
    rintro x hx₁ hx₂
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨a₂, ha₂, haeq⟩ := Finset.mem_image.mp hx₂
    have hu12 : u₁⁻¹ * u₂ ∈ H := by
      have heq : u₁⁻¹ * u₂ = a₁ * a₂⁻¹ := calc u₁⁻¹ * u₂
        _ = u₁⁻¹ * (u₂ * a₂) * a₂⁻¹ := by simp [mul_assoc]
        _ = u₁⁻¹ * (u₁ * a₁) * a₂⁻¹ := by rw [haeq]
        _ = a₁ * a₂⁻¹ := by simp
      rw [heq]
      exact H.mul_mem ((hmemH_iff a₁).mpr ha₁) (H.inv_mem ((hmemH_iff a₂).mpr ha₂))
    exact hne (Quotient.sound (QuotientGroup.leftRel_apply.mpr hu12))
  have hcoset_univ : Finset.univ.biUnion cosetFinset = (Finset.univ : Finset (ZMod q)ˣ) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(x : (ZMod q)ˣ ⧸ H),
      hcoset_mk x ▸ Finset.mem_image.mpr ⟨1, h1C₁, mul_one x⟩⟩⟩
  let s : ℕ := Fintype.card ((ZMod q)ˣ ⧸ H)
  have hsk : s * k = q - 1 := by
    have hcard_univ : (Finset.univ : Finset (ZMod q)ˣ).card =
        ∑ C_cos : (ZMod q)ˣ ⧸ H, (cosetFinset C_cos).card := by
      rw [← hcoset_univ, Finset.card_biUnion (fun a _ b _ hab ↦ hcoset_disj hab)]
    simp_rw [hcoset_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hcard_univ
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp] at hcard_univ
    exact hcard_univ.symm
  have hs_ge_two : 2 ≤ s :=
    coset_index_ge_two hζ A' hA' htA' hNot2' k C₁ h1C₁ hC₁card hC₁inv hk_min H hmemH_iff
  -- Step 3: Establish Sylow `q`-subgroup uniqueness on `q`-elements of `A'`.
  have hM_q_coprime : ¬ q ^ 2 ∣ Fintype.card A' := fun hq2 ↦ by
    have hperm_card : Nat.card (Equiv.Perm (ZMod q)) = Nat.factorial q := by
      rw [Nat.card_perm, Nat.card_zmod]
    have hA'_dvd : Fintype.card A' ∣ Nat.factorial q := by
      rw [← Nat.card_eq_fintype_card, ← hperm_card]
      exact Subgroup.card_subgroup_dvd_card A'
    exact not_sq_dvd_factorial_of_prime hp (dvd_trans hq2 hA'_dvd)
  let t₀ : A' := ⟨Equiv.addLeft (1 : ZMod q), htA'⟩
  have ht₀_ord : orderOf t₀ = q := orderOf_addLeft_one_sub A' htA'
  let T : Subgroup A' := Subgroup.zpowers t₀
  have hT_card : Nat.card T = q := (Nat.card_zpowers t₀).trans ht₀_ord
  have hT_not_dvd : ¬ q ∣ T.index := fun ⟨r, hr⟩ ↦ by
    have hmul : Nat.card T * T.index = Fintype.card A' :=
      Nat.card_eq_fintype_card (α := A') ▸ Subgroup.card_mul_index T
    rw [hT_card, hr, ← mul_assoc, ← sq] at hmul
    exact hM_q_coprime ⟨r, hmul.symm⟩
  let T_syl : Sylow q A' := (IsPGroup.of_card (by rw [hT_card, pow_one])).toSylow hT_not_dvd
  have hq_elt_ord : ∀ g : A', q ∣ orderOf g → orderOf g = q := orderOf_eq_prime_of_dvd A'
  have hsylow_card : ∀ P : Sylow q A', Nat.card P = q := fun P ↦ by
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq A' T_syl P
    have heq : (T_syl : Subgroup A') ≃ P := by
      rw [← ha]
      exact (T_syl.equivSMul a).toEquiv
    exact (Nat.card_congr heq.symm).trans hT_card
  have hsylow_exists : ∀ g : A', q ∣ orderOf g → ∃! P : Sylow q A', g ∈ P := fun g hgq ↦ by
    have hord : orderOf g = q := hq_elt_ord g hgq
    obtain ⟨P, hP⟩ :=
      (IsPGroup.of_card (G := Subgroup.zpowers g)
        (by rw [Nat.card_zpowers, hord, pow_one])).exists_le_sylow
    refine ⟨P, hP (Subgroup.mem_zpowers g), fun Q hgQ ↦ ?_⟩
    have h1 : Subgroup.zpowers g = (P : Subgroup A') :=
      @Subgroup.eq_of_le_of_card_ge A' _ (Subgroup.zpowers g) (P : Subgroup A') Subtype.finite
        hP (by rw [Nat.card_zpowers, hord, hsylow_card P])
    have h2 : Subgroup.zpowers g = (Q : Subgroup A') :=
      @Subgroup.eq_of_le_of_card_ge A' _ (Subgroup.zpowers g) (Q : Subgroup A') Subtype.finite
        (Subgroup.zpowers_le.mpr hgQ) (by rw [Nat.card_zpowers, hord, hsylow_card Q])
    exact Sylow.ext (h2.symm.trans h1)
  have hT_pow_q : ∀ x ∈ (T_syl : Subgroup A'), x ^ q = 1 := fun x hx ↦ by
    obtain ⟨m_int, hm_int⟩ := Subgroup.mem_zpowers_iff.mp hx
    have ht₀_q : t₀ ^ q = 1 :=
      Eq.subst (motive := fun n ↦ t₀ ^ n = 1) ht₀_ord (pow_orderOf_eq_one t₀)
    rw [← hm_int, ← zpow_natCast, ← zpow_mul, mul_comm m_int q, zpow_mul, zpow_natCast,
      ht₀_q, one_zpow]
  have hsylow_mem_dvd : ∀ (P : Sylow q A') (g : A'), g ∈ P → g ≠ 1 → q ∣ orderOf g :=
    dvd_orderOf_of_mem_sylow T_syl hT_pow_q
  -- Step 4: Evaluate Schur orthogonality over `{1} ⊔ Syl_q(A') ⊔ Q'` to get `|A'| = n_q q k`.
  obtain ⟨σ_conj, hσ_conj_raw⟩ := hgal_exists (-1 : (ZMod q)ˣ)
  have hσ_conj : σ_conj ζ = (ζ ^ (1 : ZMod q).val)⁻¹ := by
    rw [hσ_conj_raw]
    apply eq_inv_of_mul_eq_one_left
    rw [← zmod_pow_add hζ.pow_eq_one, Units.val_neg, Units.val_one, neg_add_cancel,
      ZMod.val_zero, pow_zero]
  have hpsi_sylow : ∀ (P : Sylow q A') (C_cos₁ C_cos₂ : (ZMod q)ˣ ⧸ H),
      (∑ g : A', if g ∈ P ∧ g ≠ 1 then
        psi ζ (cosetFinset C_cos₁) g.val * σ_conj (psi ζ (cosetFinset C_cos₂) g.val) else 0) =
      if C_cos₁ = C_cos₂ then (q : L) * k - (k : L) ^ 2 else -((k : L) ^ 2) :=
    sum_psi_sylow hζ A' htA' cosetFinset hcoset_card hcoset_ne hcoset_inv hcoset_disj
      σ_conj hσ_conj T_syl rfl
  let nq : ℕ := Fintype.card (Sylow q A')
  have hsum_q_elts : ∀ C_cos₁ C_cos₂ : (ZMod q)ˣ ⧸ H,
      (∑ g : A', if q ∣ orderOf g then
        psi ζ (cosetFinset C_cos₁) g.val * σ_conj (psi ζ (cosetFinset C_cos₂) g.val) else 0) =
      if C_cos₁ = C_cos₂ then (nq : L) * ((q : L) * k - (k : L) ^ 2) else
        -((nq : L) * (k : L) ^ 2) := fun C_cos₁ C_cos₂ ↦ by
    rw [sum_q_elts_eq_sum_sylow hsylow_exists hsylow_mem_dvd]
    simp_rw [hpsi_sylow]
    split_ifs <;> simp only [nq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg]
  let Q' : Finset A' := Finset.univ.filter (fun g : A' ↦ g ≠ 1 ∧ ¬ q ∣ orderOf g)
  have hQ'_prop : ∀ g ∈ Q',
      (∀ u : (ZMod q)ˣ, psi ζ (C₁.image (u * ·)) g.val = psi ζ C₁ g.val) ∧
      ∃ z : ℤ, (z : L) = psi ζ C₁ g.val ∧ z < k := fun g hg ↦ by
    obtain ⟨hg1, hgq⟩ := (Finset.mem_filter.mp hg).2
    obtain ⟨hgal, z, hzL, hzlt⟩ := psi_qPrime_int_and_lt hMq A' C₁ hC₁ne hC₁inv g (hM_dvd g) hgq
    exact ⟨hgal, z, hzL, hC₁card ▸ hzlt h1C₁ hg1⟩
  choose z_fun_dep hz_eq_dep hz_lt_dep using fun g (hg : g ∈ Q') ↦ (hQ'_prop g hg).2
  let z_fun : A' → ℤ := fun g ↦ if hg : g ∈ Q' then z_fun_dep g hg else 0
  have hz_eq : ∀ g ∈ Q', (z_fun g : L) = psi ζ C₁ g.val := fun g hg ↦ by
    dsimp only [z_fun]
    rw [dite_eq_left hg, hz_eq_dep g hg]
  have hz_lt : ∀ g ∈ Q', z_fun g < k := fun g hg ↦ by
    dsimp only [z_fun]
    rw [dite_eq_left hg]
    exact hz_lt_dep g hg
  have hpsi_cos_eq_z : ∀ (C_cos : (ZMod q)ˣ ⧸ H) (g : A'), g ∈ Q' →
      psi ζ (cosetFinset C_cos) g.val = (z_fun g : L) :=
    Quotient.ind fun u g hg ↦ by rw [hcoset_mk, (hQ'_prop g hg).1 u, hz_eq g hg]
  have hpsi_one : ∀ C_cos : (ZMod q)ˣ ⧸ H, psi ζ (cosetFinset C_cos) 1 = (k : L) := fun C_cos ↦ by
    rw [psi_one, hcoset_card]
  have hA'_part : ∀ (F : A' → L),
      (∑ g : A', F g) = F 1 + (∑ g : A', if q ∣ orderOf g then F g else 0) + ∑ g ∈ Q', F g :=
    fun F ↦ by
      have hsplit : ∀ g : A', F g = (if g = 1 then F g else 0) +
          (if q ∣ orderOf g then F g else 0) + (if g ∈ Q' then F g else 0) := fun g ↦ by
        by_cases hg1 : g = 1
        · have hq : ¬ q ∣ orderOf g := by rw [hg1, orderOf_one]; exact hp.not_dvd_one
          have hnQ : g ∉ Q' := fun h ↦ (Finset.mem_filter.mp h).2.1 hg1
          rw [ite_eq_left hg1, ite_eq_right hq, ite_eq_right hnQ, add_zero, add_zero]
        · by_cases hgq : q ∣ orderOf g
          · have hnQ : g ∉ Q' := fun h ↦ (Finset.mem_filter.mp h).2.2 hgq
            rw [ite_eq_right hg1, ite_eq_left hgq, ite_eq_right hnQ, zero_add, add_zero]
          · have hQ : g ∈ Q' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg1, hgq⟩
            rw [ite_eq_right hg1, ite_eq_right hgq, ite_eq_left hQ, zero_add, zero_add]
      calc (∑ g : A', F g)
        _ = ∑ g : A', ((if g = 1 then F g else 0) +
            (if q ∣ orderOf g then F g else 0) + (if g ∈ Q' then F g else 0)) :=
            Finset.sum_congr rfl fun g _ ↦ hsplit g
        _ = (∑ g : A', if g = 1 then F g else 0) +
            (∑ g : A', if q ∣ orderOf g then F g else 0) +
            (∑ g : A', if g ∈ Q' then F g else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = F 1 + (∑ g : A', if q ∣ orderOf g then F g else 0) + ∑ g ∈ Q', F g := by
            rw [Finset.sum_ite_eq' Finset.univ (1 : A') F, ite_eq_left (Finset.mem_univ _),
              ← Finset.sum_filter (s := Finset.univ) (p := (· ∈ Q')) (f := F),
              Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h1_cos_eq : cosetFinset (1 : (ZMod q)ˣ ⧸ H) = C₁ := by
    have h1_eq : (1 : (ZMod q)ˣ ⧸ H) = ((1 : (ZMod q)ˣ) : (ZMod q)ˣ ⧸ H) := rfl
    rw [h1_eq, hcoset_mk]
    simp
  have hmin1 : ∀ C' : Finset (ZMod q)ˣ, C'.Nonempty → IsAInv C' →
      (cosetFinset (1 : (ZMod q)ˣ ⧸ H)).card ≤ C'.card := by
    rw [h1_cos_eq, hC₁card]
    exact hk_min
  have horth_11 : ∑ g : A', psi ζ (cosetFinset (1 : (ZMod q)ˣ ⧸ H)) g.val *
      σ_conj (psi ζ (cosetFinset (1 : (ZMod q)ˣ ⧸ H)) g.val) = (Fintype.card A' : L) := by
    simpa using sum_psi_mul_conj_psi hζ A' htA' σ_conj hσ_conj
      (hcoset_ne 1) (hcoset_ne 1) (hcoset_inv 1) (hcoset_inv 1) hmin1 (Or.inr rfl)
  obtain ⟨u_ne, hu_ne⟩ : ∃ u : (ZMod q)ˣ, (u : (ZMod q)ˣ ⧸ H) ≠ 1 := by
    by_contra h
    push Not at h
    have hs1 : s ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr
      ⟨Quotient.ind fun a ↦ Quotient.ind fun b ↦ (h a).trans (h b).symm⟩
    omega
  let C_ne : (ZMod q)ˣ ⧸ H := (u_ne : (ZMod q)ˣ ⧸ H)
  have hC_ne : C_ne ≠ 1 := hu_ne
  have horth_1C : ∑ g : A', psi ζ (cosetFinset (1 : (ZMod q)ˣ ⧸ H)) g.val *
      σ_conj (psi ζ (cosetFinset C_ne) g.val) = 0 := by
    have hcos_neq : cosetFinset (1 : (ZMod q)ˣ ⧸ H) ≠ cosetFinset C_ne := fun heq ↦
      let ⟨c, hc⟩ := hcoset_ne 1
      Finset.disjoint_left.mp (hcoset_disj hC_ne.symm) hc (heq ▸ hc)
    simpa [hcos_neq] using sum_psi_mul_conj_psi hζ A' htA' σ_conj hσ_conj
      (hcoset_ne 1) (hcoset_ne C_ne) (hcoset_inv 1) (hcoset_inv C_ne)
      hmin1 (Or.inl (hcoset_disj hC_ne.symm))
  have hcardA'_eq : (Fintype.card A' : L) = (nq : L) * (q : L) * (k : L) := by
    rw [hA'_part] at horth_11 horth_1C
    have hQ_eq : (∑ g ∈ Q', psi ζ (cosetFinset (1 : (ZMod q)ˣ ⧸ H)) g.val *
        σ_conj (psi ζ (cosetFinset C_ne) g.val)) =
        ∑ g ∈ Q', psi ζ (cosetFinset (1 : (ZMod q)ˣ ⧸ H)) g.val *
          σ_conj (psi ζ (cosetFinset (1 : (ZMod q)ˣ ⧸ H)) g.val) :=
      Finset.sum_congr rfl fun g hg ↦ by rw [hpsi_cos_eq_z C_ne g hg, hpsi_cos_eq_z 1 g hg]
    have h1_eq : psi ζ (cosetFinset (1 : (ZMod q)ˣ ⧸ H)) (1 : A').val *
        σ_conj (psi ζ (cosetFinset C_ne) (1 : A').val) =
        psi ζ (cosetFinset (1 : (ZMod q)ˣ ⧸ H)) (1 : A').val *
          σ_conj (psi ζ (cosetFinset (1 : (ZMod q)ˣ ⧸ H)) (1 : A').val) := by simp [hpsi_one]
    have hq_11 := hsum_q_elts 1 1
    have hq_1C := hsum_q_elts 1 C_ne
    simp only [reduceIte, ite_eq_right hC_ne.symm] at hq_11 hq_1C
    rw [hq_11] at horth_11
    rw [h1_eq, hq_1C, hQ_eq] at horth_1C
    linear_combination -horth_11 + horth_1C
  -- Step 5: Combine Burnside's orbit-counting formula with `z(g) < k` to force `n_q = 1`.
  have hsum_sq_L : ∑ g ∈ Q', (z_fun g : L) ^ 2 = ((nq : L) - 1) * (k : L) ^ 2 := by
    rw [hA'_part] at horth_11
    have hq_11 := hsum_q_elts 1 1
    simp only [reduceIte] at hq_11
    have h1_11 : psi ζ (cosetFinset (1 : (ZMod q)ˣ ⧸ H)) (1 : A').val *
        σ_conj (psi ζ (cosetFinset (1 : (ZMod q)ˣ ⧸ H)) (1 : A').val) = (k : L) ^ 2 := by
      simp [hpsi_one, sq]
    have hQ_sq : (∑ g ∈ Q', psi ζ (cosetFinset (1 : (ZMod q)ˣ ⧸ H)) g.val *
        σ_conj (psi ζ (cosetFinset (1 : (ZMod q)ˣ ⧸ H)) g.val)) = ∑ g ∈ Q', (z_fun g : L) ^ 2 :=
      Finset.sum_congr rfl fun g hg ↦ by rw [hpsi_cos_eq_z 1 g hg]; simp [sq]
    rw [h1_11, hq_11, hQ_sq, hcardA'_eq] at horth_11
    linear_combination horth_11
  have horbit_count : (∑ g : A', ((Finset.univ.filter (fun x : ZMod q ↦ g.val x = x)).card : L)) =
      (Fintype.card A' : L) := by exact_mod_cast sum_fixedPoints_eq_card A' hA'
  have hfix_q : ∀ g : A', q ∣ orderOf g →
      (Finset.univ.filter (fun x : ZMod q ↦ g.val x = x)).card = 0 := fun g hgq ↦ by
    obtain ⟨τ₁, hτ₁⟩ := isConj_iff.mp
      (isConj_addLeft_one_of_orderOf_eq ((Subgroup.orderOf_coe g).trans (hq_elt_ord g hgq)))
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    have h1 : (Equiv.addLeft (1 : ZMod q)) (τ₁ x) = τ₁ x := by rw [← hτ₁]; simp [hx]
    simp [Equiv.addLeft] at h1
  have hfix_1 : ((Finset.univ.filter (fun x : ZMod q ↦ (1 : A').val x = x)).card : L) =
      (q : L) := by
    simp [Finset.card_univ, ZMod.card]
  have hfix_Q' : ∀ g ∈ Q', ((Finset.univ.filter (fun x : ZMod q ↦ g.val x = x)).card : L) =
      1 + (s : L) * (z_fun g : L) := fun g hg ↦ by
    rw [← sum_psi_partition_eq_card_fixedPoints hζ cosetFinset hcoset_disj hcoset_univ g.val]
    have hsum_z : (∑ C_cos : (ZMod q)ˣ ⧸ H, psi ζ (cosetFinset C_cos) g.val) =
        (s : L) * (z_fun g : L) := by
      simp_rw [fun C_cos ↦ hpsi_cos_eq_z C_cos g hg, Finset.sum_const, nsmul_eq_mul]
      rfl
    rw [hsum_z]
  have hQ'_card_L : (Q'.card : L) = (Fintype.card A' : L) - 1 - (nq : L) * ((q : L) - 1) := by
    have h1 := hA'_part (fun _ ↦ (1 : L))
    have hq_count : (∑ g : A', if q ∣ orderOf g then (1 : L) else 0) =
        (nq : L) * ((q : L) - 1) := by
      rw [sum_q_elts_eq_sum_sylow hsylow_exists hsylow_mem_dvd]
      have hP_count : ∀ P : Sylow q A',
          (∑ g : A', if g ∈ P ∧ g ≠ 1 then (1 : L) else 0) = (q : L) - 1 := fun P ↦ by
        have hfilter : (Finset.univ.filter (fun g : A' ↦ g ∈ P ∧ g ≠ 1)).card = q - 1 := by
          have hsub : Finset.univ.filter (fun g : A' ↦ g ∈ P ∧ g ≠ 1) =
              (Finset.univ.filter (fun g : A' ↦ g ∈ P)).erase 1 := by
            ext g
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
            tauto
          have hP_fintype : (Finset.univ.filter (fun g : A' ↦ g ∈ P)).card = q := by
            rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
            exact hsylow_card P
          rw [hsub, Finset.card_erase_of_mem (by simp), hP_fintype]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hfilter,
          Nat.cast_sub hp.pos, Nat.cast_one]
      simp_rw [hP_count, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
    rw [hq_count] at h1
    linear_combination -h1
  have hsum_z_L : (∑ g ∈ Q', (z_fun g : L)) = ((nq : L) - 1) * (k : L) := by
    rw [hA'_part] at horbit_count
    have hq_zero : (∑ g : A', if q ∣ orderOf g then
        ((Finset.univ.filter (fun x : ZMod q ↦ g.val x = x)).card : L) else 0) = 0 :=
      Finset.sum_eq_zero fun g _ ↦ by split_ifs with hgq <;> simp [hfix_q, hgq]
    have hQ_orb : (∑ g ∈ Q', ((Finset.univ.filter (fun x : ZMod q ↦ g.val x = x)).card : L)) =
        (Q'.card : L) + (s : L) * ∑ g ∈ Q', (z_fun g : L) := by
      rw [Finset.sum_congr rfl hfix_Q', Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one, ← Finset.mul_sum]
    rw [hfix_1, hq_zero, hQ_orb, hQ'_card_L] at horbit_count
    have hsk_L : (s : L) * (k : L) = (q : L) - 1 := by
      have h := congrArg (Nat.cast : ℕ → L) hsk
      rwa [Nat.cast_mul, Nat.cast_sub hp.pos, Nat.cast_one] at h
    have hs0 : (s : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsz : (s : L) * (∑ g ∈ Q', (z_fun g : L)) = (s : L) * (((nq : L) - 1) * (k : L)) := by
      calc (s : L) * (∑ g ∈ Q', (z_fun g : L))
        _ = ((nq : L) - 1) * ((q : L) - 1) := by linear_combination horbit_count
        _ = ((nq : L) - 1) * ((s : L) * (k : L)) := by rw [hsk_L]
        _ = (s : L) * (((nq : L) - 1) * (k : L)) := by ring
    exact mul_left_cancel₀ hs0 hsz
  have hsum_prod_zero : (∑ g ∈ Q', z_fun g * ((k : ℤ) - z_fun g)) = 0 := by
    have hL : (∑ g ∈ Q', ((z_fun g : L) * ((k : L) - (z_fun g : L)))) = 0 := by
      calc (∑ g ∈ Q', ((z_fun g : L) * ((k : L) - (z_fun g : L))))
        _ = (k : L) * (∑ g ∈ Q', (z_fun g : L)) - ∑ g ∈ Q', (z_fun g : L) ^ 2 := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (k : L) * (((nq : L) - 1) * (k : L)) - ((nq : L) - 1) * (k : L) ^ 2 := by
            rw [hsum_z_L, hsum_sq_L]
        _ = 0 := by ring
    exact_mod_cast hL
  have hz_nonneg : ∀ g ∈ Q', 0 ≤ z_fun g := fun g hg ↦ by
    have hfix_int : ((Finset.univ.filter (fun x : ZMod q ↦ g.val x = x)).card : ℤ) =
        1 + (s : ℤ) * z_fun g := by exact_mod_cast hfix_Q' g hg
    have hpos : (0 : ℤ) ≤ 1 + (s : ℤ) * z_fun g := by
      rw [← hfix_int]
      exact Int.natCast_nonneg _
    nlinarith [hpos]
  have hall_z_zero : ∀ g ∈ Q', z_fun g = 0 := fun g hg ↦ by
    have hprod := (Finset.sum_eq_zero_iff_of_nonneg (fun g hg ↦
      mul_nonneg (hz_nonneg g hg) (sub_nonneg.mpr (hz_lt g hg).le))).mp hsum_prod_zero g hg
    rcases mul_eq_zero.mp hprod with hz | hk
    · exact hz
    · exfalso; have hlt := hz_lt g hg; omega
  have hnq_one : nq = 1 := by
    have hsum_z_int : (∑ g ∈ Q', z_fun g) = ((nq : ℤ) - 1) * (k : ℤ) := by
      exact_mod_cast hsum_z_L
    have hzero : (∑ g ∈ Q', z_fun g) = 0 := Finset.sum_eq_zero hall_z_zero
    rw [hzero, eq_comm, mul_eq_zero] at hsum_z_int
    rcases hsum_z_int with hnq | hk <;> omega
  have hsub_sylow : Subsingleton (Sylow q A') :=
    Fintype.card_le_one_iff_subsingleton.mp (by omega : Fintype.card (Sylow q A') ≤ 1)
  have hT_normal : (T_syl : Subgroup A').Normal := by
    rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff]
    intro a _
    exact Sylow.smul_eq_iff_mem_normalizer.mp (Subsingleton.elim (a • T_syl) T_syl)
  exact exists_isConj_le_affinePermSubgroup_of_normal A' hA' (T_syl : Subgroup A') hT_card

private lemma exists_normal_card_eq_of_not_two_pretransitive
    {q : ℕ} [Fact q.Prime] (A : Subgroup (Equiv.Perm (ZMod q)))
    (hA : MulAction.IsPretransitive A (ZMod q))
    (hNot2 : ¬ MulAction.IsMultiplyPretransitive A (ZMod q) 2) :
    ∃ σ : Equiv.Perm (ZMod q),
      Subgroup.map (MulAut.conj σ).toMonoidHom A ≤ affinePermSubgroup q := by
  classical
  have hp : q.Prime := Fact.out
  have hdvdA : q ∣ Fintype.card A := by
    rw [← Nat.card_eq_fintype_card]
    exact prime_dvd_natCard_of_isPretransitive A hA
  obtain ⟨a₀, ha₀⟩ := exists_prime_orderOf_dvd_card q hdvdA
  obtain ⟨τ, hτ⟩ :=
    isConj_iff.mp (isConj_addLeft_one_of_orderOf_eq ((Subgroup.orderOf_coe a₀).trans ha₀))
  let A' : Subgroup (Equiv.Perm (ZMod q)) := Subgroup.map (MulAut.conj τ).toMonoidHom A
  have htA' : Equiv.addLeft (1 : ZMod q) ∈ A' := ⟨a₀.val, a₀.property, hτ⟩
  let φ : A ≃* A' := (MulAut.conj τ).subgroupMap A
  have hA' : MulAction.IsPretransitive A' (ZMod q) := ⟨fun x y ↦ by
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq A (τ⁻¹ x) (τ⁻¹ y)
    refine ⟨φ a, ?_⟩
    change (τ * a.val * τ⁻¹) x = y
    have ha' : a.val (τ⁻¹ x) = τ⁻¹ y := ha
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ha']
    change (τ * τ⁻¹) y = y
    simp⟩
  have hNot2' : ¬ MulAction.IsMultiplyPretransitive A' (ZMod q) 2 := fun h2' ↦ by
    rw [MulAction.is_two_pretransitive_iff] at h2' hNot2
    apply hNot2
    intro a b c d hab hcd
    obtain ⟨g', hg'1, hg'2⟩ := h2' (τ.injective.ne hab) (τ.injective.ne hcd)
    have hcoe : g'.val = τ * (φ.symm g').val * τ⁻¹ :=
      congrArg Subtype.val (φ.apply_symm_apply g').symm
    exact ⟨φ.symm g',
      τ.injective (by
        change τ ((φ.symm g').val a) = τ c
        have h1 : (τ * (φ.symm g').val * τ⁻¹) (τ a) = τ c :=
          hcoe ▸ (hg'1 : g'.val (τ a) = τ c)
        simpa using h1),
      τ.injective (by
        change τ ((φ.symm g').val b) = τ d
        have h1 : (τ * (φ.symm g').val * τ⁻¹) (τ b) = τ d :=
          hcoe ▸ (hg'2 : g'.val (τ b) = τ d)
        simpa using h1)⟩
  let M : ℕ := Fintype.card A' * q
  have hM_pos : 0 < M := Nat.mul_pos Fintype.card_pos hp.pos
  have : NeZero M := ⟨hM_pos.ne'⟩
  have : NeZero (M : ℚ) := ⟨Nat.cast_ne_zero.mpr hM_pos.ne'⟩
  have : IsCyclotomicExtension {M} ℚ (CyclotomicField M ℚ) :=
    CyclotomicField.isCyclotomicExtension M ℚ
  have hM_dvd : ∀ g : A', orderOf g * q ∣ M := fun g ↦
    Nat.mul_dvd_mul_right (Nat.card_eq_fintype_card (α := A') ▸ orderOf_dvd_natCard g) q
  obtain ⟨σ', hσ'⟩ := exists_normal_card_eq_of_not_two_pretransitive_aux
    (L := CyclotomicField M ℚ) (dvd_mul_left q (Fintype.card A')) A' hA' htA' hNot2' hM_dvd
  refine ⟨σ' * τ, ?_⟩
  have hconj_comp : (MulAut.conj (σ' * τ)).toMonoidHom =
      (MulAut.conj σ').toMonoidHom.comp (MulAut.conj τ).toMonoidHom := by
    ext g x
    simp [mul_assoc]
  rw [hconj_comp, ← Subgroup.map_map]
  exact hσ'

/-- **Burnside's prime-degree permutation group theorem**: every pretransitive subgroup
$A \le \mathrm{Sym}(\mathrm{ZMod}\,q)$ of prime degree $q$ is either conjugate into the
one-dimensional affine group $\mathrm{AGL}(1, q)$, or $2$-pretransitive with a nonabelian simple
normal subgroup. -/
theorem burnside_prime_degree
    {q : ℕ} [Fact q.Prime] (A : Subgroup (Equiv.Perm (ZMod q)))
    (hA : MulAction.IsPretransitive A (ZMod q)) :
    (∃ σ : Equiv.Perm (ZMod q),
      Subgroup.map (MulAut.conj σ).toMonoidHom A ≤ affinePermSubgroup q) ∨
    (MulAction.IsMultiplyPretransitive A (ZMod q) 2 ∧
      ∃ B : Subgroup A, B.Normal ∧ Group.IsNonabelianSimple B) := by
  classical
  by_cases h2 : MulAction.IsMultiplyPretransitive A (ZMod q) 2
  · -- Case 1: `A` is 2-pretransitive; apply the quasiprimitive socle dichotomy.
    have hp : q.Prime := Fact.out
    have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hp.ne_one
    have : FaithfulSMul A (ZMod q) := ⟨fun h ↦ Subtype.ext (Equiv.ext fun x ↦ h x)⟩
    have : MulAction.IsPreprimitive A (ZMod q) :=
      MulAction.isPreprimitive_of_is_two_pretransitive h2
    rcases MulAction.quasiprimitive_socle_dichotomy (G := A) (Ω := ZMod q) with
      ⟨hAff, _⟩ | ⟨hSem, _⟩
    · exact Or.inl (exists_isConj_le_affinePermSubgroup_of_normal A hA (Subgroup.socle A)
        (hAff.2.2.1.natCard_eq.trans (Nat.card_zmod q)))
    · right
      refine ⟨h2, Subgroup.socle A, inferInstance, ?_⟩
      obtain ⟨k, hk_pos, T, _, _, _, ⟨e⟩⟩ :=
        MulAction.exists_socle_mulEquiv_finPi_simple (G := A) (Ω := ZMod q)
      have hT_noncomm : ¬ IsMulCommutative T := fun hcomm ↦ by
        have hpi_comm : IsMulCommutative (Fin k → T) := inferInstance
        have hsoc_comm : IsMulCommutative (Subgroup.socle A) :=
          .of_comm fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm'])
        exact hSem.1 (Group.isSolvable_of_comm hsoc_comm.is_comm.comm)
      have : Group.IsNonabelianSimple T := ⟨hT_noncomm⟩
      have hSoc_trans : MulAction.IsPretransitive (Subgroup.socle A) (ZMod q) :=
        isPretransitive_of_normal_of_ne_bot_of_prime_card (Nat.card_zmod q) A hA (Subgroup.socle A)
          (MulAction.socle_ne_bot_of_isQuasiPreprimitive (ZMod q))
      have hq_dvd_Soc : q ∣ Nat.card (Subgroup.socle A) := by
        have _ := hSoc_trans
        have hdvd := TauCeti.natCard_dvd_natCard_of_isPretransitive
          (Subgroup.socle A) (X := ZMod q)
        rwa [Nat.card_zmod] at hdvd
      have hSoc_card : Nat.card (Subgroup.socle A) = (Nat.card T) ^ k := by
        rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin]
      have hqk_dvd_fact : q ^ k ∣ Nat.factorial q := by
        have h1 : q ^ k ∣ (Nat.card T) ^ k :=
          pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow (hSoc_card ▸ hq_dvd_Soc)) k
        have hperm_card : Nat.card (Equiv.Perm (ZMod q)) = Nat.factorial q := by
          rw [Nat.card_perm, Nat.card_zmod]
        exact h1.trans (hSoc_card ▸ (Subgroup.card_subgroup_dvd_card (Subgroup.socle A)).trans
          (hperm_card ▸ Subgroup.card_subgroup_dvd_card A))
      have hk_lt_two : k < 2 := by
        by_contra hk2
        push Not at hk2
        exact not_sq_dvd_factorial_of_prime hp ((pow_dvd_pow q hk2).trans hqk_dvd_fact)
      have hk_eq_one : k = 1 := by omega
      subst hk_eq_one
      let e1 : (Fin 1 → T) ≃* T :=
        { toFun := fun f ↦ f 0, invFun := fun t _ ↦ t,
          left_inv := fun f ↦ by ext i; fin_cases i; rfl,
          right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
      exact Group.IsNonabelianSimple.of_mulEquiv (e1.symm.trans e.symm)
  · -- Case 2: `A` is not 2-pretransitive; character orthogonality yields a normal Sylow `q`-group.
    exact Or.inl (exists_normal_card_eq_of_not_two_pretransitive A hA h2)

/-- **Burnside's prime-degree permutation group theorem** (general carrier form): for any finite
set $\Omega$ of prime cardinality $q$ and any pretransitive subgroup $A \le \mathrm{Sym}(\Omega)$,
either there is a bijection $e : \Omega \simeq \mathrm{ZMod}\,q$ conjugating $A$ into
$\mathrm{AGL}(1, q)$, or $A$ acts $2$-pretransitively on $\Omega$ and possesses a nonabelian
simple normal subgroup. -/
theorem burnside_prime_degree_of_card
    {Ω : Type*} [Finite Ω] {q : ℕ} [Fact q.Prime] (hq : Nat.card Ω = q)
    (A : Subgroup (Equiv.Perm Ω)) (hA : MulAction.IsPretransitive A Ω) :
    (∃ e : Ω ≃ ZMod q,
      Subgroup.map e.permCongrHom.toMonoidHom A ≤ affinePermSubgroup q) ∨
    (MulAction.IsMultiplyPretransitive A Ω 2 ∧
      ∃ B : Subgroup A, B.Normal ∧ Group.IsNonabelianSimple B) := by
  have : Fintype Ω := Fintype.ofFinite Ω
  have hcard : Fintype.card Ω = Fintype.card (ZMod q) := by
    rw [← Nat.card_eq_fintype_card, hq, ← Nat.card_eq_fintype_card, Nat.card_zmod]
  let e₀ : Ω ≃ ZMod q := Fintype.equivOfCardEq hcard
  let A' : Subgroup (Equiv.Perm (ZMod q)) := Subgroup.map e₀.permCongrHom.toMonoidHom A
  let φ : A ≃* A' := e₀.permCongrHom.subgroupMap A
  have hA' : MulAction.IsPretransitive A' (ZMod q) := ⟨fun x y ↦ by
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq A (e₀.symm x) (e₀.symm y)
    refine ⟨φ a, ?_⟩
    change e₀.permCongr a.val x = y
    have ha' : a.val (e₀.symm x) = e₀.symm y := ha
    rw [Equiv.permCongr_apply, ha', e₀.apply_symm_apply]⟩
  rcases burnside_prime_degree A' hA' with ⟨σ, hσ⟩ | ⟨h2', B', _, _⟩
  · left
    refine ⟨e₀.trans σ, ?_⟩
    have hcomp : (e₀.trans σ).permCongrHom.toMonoidHom =
        (MulAut.conj σ).toMonoidHom.comp e₀.permCongrHom.toMonoidHom := by
      ext π x
      simp [Equiv.permCongr_apply]
    rw [hcomp, ← Subgroup.map_map]
    exact hσ
  · right
    have h2 : MulAction.IsMultiplyPretransitive A Ω 2 := by
      rw [MulAction.is_two_pretransitive_iff] at h2' ⊢
      intro a b c d hab hcd
      obtain ⟨g', hg'1, hg'2⟩ := h2' (e₀.injective.ne hab) (e₀.injective.ne hcd)
      have hcoe : g'.val = e₀.permCongr (φ.symm g').val :=
        congrArg Subtype.val (φ.apply_symm_apply g').symm
      exact ⟨φ.symm g',
        e₀.injective (by
          change e₀ ((φ.symm g').val a) = e₀ c
          have h1 : (e₀.permCongr (φ.symm g').val) (e₀ a) = e₀ c :=
            hcoe ▸ (hg'1 : g'.val (e₀ a) = e₀ c)
          simpa using h1),
        e₀.injective (by
          change e₀ ((φ.symm g').val b) = e₀ d
          have h1 : (e₀.permCongr (φ.symm g').val) (e₀ b) = e₀ d :=
            hcoe ▸ (hg'2 : g'.val (e₀ b) = e₀ d)
          simpa using h1)⟩
    let eB : (B'.comap φ.toMonoidHom) ≃* B' :=
      { toFun := fun x ↦ ⟨φ x.val, x.property⟩, invFun :=
          fun y ↦ ⟨φ.symm y.val, by simp [y.property]⟩,
        left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.val),
        right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.val),
        map_mul' := fun x y ↦ Subtype.ext (φ.map_mul x.val y.val) }
    exact ⟨h2, B'.comap φ.toMonoidHom, inferInstance, Group.IsNonabelianSimple.of_mulEquiv eB.symm⟩

/-- Positive witness for the nonabelian simple branch of Burnside's prime-degree theorem:
$\mathrm{Alt}(\mathrm{Fin}\,5)$ acts $2$-pretransitively on $\mathrm{Fin}\,5$, is not conjugate
into $\mathrm{AGL}(1, 5)$ along any bijection $\mathrm{Fin}\,5 \simeq \mathrm{ZMod}\,5$, and has
nonabelian simple normal subgroup $\top$. -/
theorem burnside_prime_degree_witness_alternating_fin_five :
    MulAction.IsMultiplyPretransitive (alternatingGroup (Fin 5)) (Fin 5) 2 ∧
      (¬ ∃ e : Fin 5 ≃ ZMod 5,
        Subgroup.map e.permCongrHom.toMonoidHom (alternatingGroup (Fin 5)) ≤
          affinePermSubgroup 5) ∧
      (⊤ : Subgroup (alternatingGroup (Fin 5))).Normal ∧
      Group.IsNonabelianSimple (⊤ : Subgroup (alternatingGroup (Fin 5))) := by
  refine ⟨?_, ?_, inferInstance, Group.IsNonabelianSimple.of_mulEquiv Subgroup.topEquiv.symm⟩
  · have h3 := alternatingGroup.isMultiplyPretransitive (Fin 5)
    rw [Nat.card_fin] at h3
    have hle : 2 ≤ 3 := by decide
    have h3' : 3 ≤ Nat.card (Fin 5) := by rw [Nat.card_fin]; decide
    exact MulAction.isMultiplyPretransitive_of_le
      (G := alternatingGroup (Fin 5)) (α := Fin 5) (m := 2) (n := 3) hle h3'
  · rintro ⟨e, he⟩
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have h2 := two_mul_nat_card_alternatingGroup (α := Fin 5)
    have hperm : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
      rw [Nat.card_perm, Nat.card_fin]; decide
    have halt : Nat.card (alternatingGroup (Fin 5)) = 60 := by omega
    have hmap : Nat.card (Subgroup.map e.permCongrHom.toMonoidHom (alternatingGroup (Fin 5))) =
        60 :=
      (Nat.card_congr (e.permCongrHom.subgroupMap (alternatingGroup (Fin 5))).toEquiv).symm.trans
        halt
    have hdvd : Nat.card (Subgroup.map e.permCongrHom.toMonoidHom (alternatingGroup (Fin 5))) ∣
        Nat.card (affinePermSubgroup 5) := Subgroup.card_dvd_of_le he
    rw [hmap, natCard_affinePermSubgroup 5] at hdvd
    exact absurd hdvd (by decide)

private def witnessPermZMod5 : Equiv.Perm (ZMod 5) :=
  Equiv.swap (0 : ZMod 5) 2 * Equiv.swap (2 : ZMod 5) 3 * Equiv.addLeft (1 : ZMod 5)

private lemma witnessPermZMod5_eval :
    witnessPermZMod5 0 = 1 ∧ witnessPermZMod5 1 = 3 ∧ witnessPermZMod5 3 = 4 := by decide

private lemma zmod5_four_ne : (4 : ZMod 5) ≠ 2 * 3 + 1 := by decide

private lemma zmod5_zero_ne_one : (0 : ZMod 5) ≠ 1 := by decide

private lemma zmod5_zero_ne_two : (0 : ZMod 5) ≠ 2 := by decide

private lemma witnessPermZMod5_pow_not_fix0_map12 :
    ∀ m : Fin 5, (witnessPermZMod5 ^ m.val) 0 = 0 → (witnessPermZMod5 ^ m.val) 1 ≠ 2 := by decide

/-- Sharpness witness for the affine branch of Burnside's prime-degree theorem: on
$\mathrm{ZMod}\,5$, the cyclic subgroup generated by the $5$-cycle
$(0\,1\,3\,4\,2) = (0\,2)(2\,3)\tau_1$ acts transitively, is neither $2$-pretransitive nor
contains a nonabelian simple normal subgroup, and is conjugate into $\mathrm{AGL}(1, 5)$, yet is
not literally contained in $\mathrm{AGL}(1, 5)$. -/
theorem burnside_prime_degree_sharpness_not_literal_subgroup_zmod_five :
    let g : Equiv.Perm (ZMod 5) :=
      Equiv.swap (0 : ZMod 5) 2 * Equiv.swap (2 : ZMod 5) 3 * Equiv.addLeft (1 : ZMod 5)
    let A : Subgroup (Equiv.Perm (ZMod 5)) := Subgroup.zpowers g
    MulAction.IsPretransitive A (ZMod 5) ∧
      ¬ MulAction.IsMultiplyPretransitive A (ZMod 5) 2 ∧
      (¬ ∃ B : Subgroup A, B.Normal ∧ Group.IsNonabelianSimple B) ∧
      (∃ σ : Equiv.Perm (ZMod 5),
        Subgroup.map (MulAut.conj σ).toMonoidHom A ≤ affinePermSubgroup 5) ∧
      ¬ (A ≤ affinePermSubgroup 5) := by
  dsimp only
  change MulAction.IsPretransitive (Subgroup.zpowers witnessPermZMod5) (ZMod 5) ∧
    ¬ MulAction.IsMultiplyPretransitive (Subgroup.zpowers witnessPermZMod5) (ZMod 5) 2 ∧
    (¬ ∃ B : Subgroup (Subgroup.zpowers witnessPermZMod5),
      B.Normal ∧ Group.IsNonabelianSimple B) ∧
    (∃ σ : Equiv.Perm (ZMod 5),
      Subgroup.map (MulAut.conj σ).toMonoidHom (Subgroup.zpowers witnessPermZMod5) ≤
        affinePermSubgroup 5) ∧
    ¬ (Subgroup.zpowers witnessPermZMod5 ≤ affinePermSubgroup 5)
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hg5 : witnessPermZMod5 ^ 5 = 1 := by decide
  have hg1 : witnessPermZMod5 ≠ 1 := by decide
  have hg_ord : orderOf witnessPermZMod5 = 5 := by
    rcases Nat.prime_five.eq_one_or_self_of_dvd (orderOf witnessPermZMod5)
        (orderOf_dvd_of_pow_eq_one hg5) with h1 | h5
    · exact (hg1 (orderOf_eq_one_iff.mp h1)).elim
    · exact h5
  refine ⟨⟨fun x y ↦ ?_⟩, ?_, ?_, ?_, ?_⟩
  · have hex : ∀ x y : ZMod 5, ∃ k : Fin 5, (witnessPermZMod5 ^ k.val) x = y := by decide
    obtain ⟨k, hk⟩ := hex x y
    exact ⟨⟨witnessPermZMod5 ^ k.val,
      (Subgroup.zpowers witnessPermZMod5).pow_mem
        (Subgroup.mem_zpowers witnessPermZMod5) k.val⟩, hk⟩
  · intro h2
    rw [MulAction.is_two_pretransitive_iff] at h2
    obtain ⟨⟨a, ha⟩, ha0, ha1⟩ :=
      h2 (a := (0 : ZMod 5)) (b := 1) (c := 0) (d := 2) zmod5_zero_ne_one zmod5_zero_ne_two
    have ha0' : a 0 = 0 := ha0
    have ha1' : a 1 = 2 := ha1
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    have hnn : 0 ≤ j % 5 := Int.emod_nonneg j (by decide)
    let k : Fin 5 :=
      ⟨(j % 5).toNat, by have := Int.emod_lt_of_pos j (by decide : (0 : ℤ) < 5); omega⟩
    have hpow : witnessPermZMod5 ^ j = witnessPermZMod5 ^ k.val := by
      have h5z : witnessPermZMod5 ^ (5 : ℤ) = 1 := hg5
      calc witnessPermZMod5 ^ j
        _ = witnessPermZMod5 ^ (5 * (j / 5) + j % 5) := by
            conv_lhs => rw [← Int.mul_ediv_add_emod j 5]
        _ = (witnessPermZMod5 ^ (5 : ℤ)) ^ (j / 5) * witnessPermZMod5 ^ (k.val : ℤ) := by
            rw [zpow_add, zpow_mul, Int.toNat_of_nonneg hnn]
        _ = witnessPermZMod5 ^ k.val := by rw [h5z, one_zpow, one_mul, zpow_natCast]
    rw [hpow] at ha0' ha1'
    exact witnessPermZMod5_pow_not_fix0_map12 k ha0' ha1'
  · rintro ⟨B, _, hB⟩
    have : IsMulCommutative (Subgroup.zpowers witnessPermZMod5) := inferInstance
    exact hB.not_isMulCommutative inferInstance
  · obtain ⟨σ, hσ⟩ := isConj_iff.mp (isConj_addLeft_one_of_orderOf_eq hg_ord)
    refine ⟨σ, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hconj : (MulAut.conj σ).toMonoidHom (witnessPermZMod5 ^ n) =
        (Equiv.addLeft (1 : ZMod 5)) ^ n := by
      change σ * (witnessPermZMod5 ^ n) * σ⁻¹ = (Equiv.addLeft (1 : ZMod 5)) ^ n
      rw [← hσ, conj_zpow]
    rw [hconj]
    have hmem_aff : Equiv.addLeft (1 : ZMod 5) ∈ affinePermSubgroup 5 :=
      mem_affinePermSubgroup_iff.mpr ⟨1, 1, fun z ↦ by simp [Equiv.addLeft, add_comm]⟩
    exact (affinePermSubgroup 5).zpow_mem hmem_aff n
  · intro hle
    obtain ⟨a, b, hab⟩ :=
      mem_affinePermSubgroup_iff.mp (hle (Subgroup.mem_zpowers witnessPermZMod5))
    obtain ⟨hg0, hg1', hg3⟩ := witnessPermZMod5_eval
    have hb : b = 1 := by have h := hab 0; rw [hg0, mul_zero, zero_add] at h; exact h.symm
    have ha : (a : ZMod 5) = 2 := by
      have h := hab 1
      rw [hg1', mul_one, hb] at h
      linear_combination -h
    have h3 := hab 3
    rw [hg3, ha, hb] at h3
    exact zmod5_four_ne h3

end BurnsideMain

end Equiv.Perm
