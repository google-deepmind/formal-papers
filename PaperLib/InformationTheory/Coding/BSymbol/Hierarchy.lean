module

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.InformationTheory.Coding.BSymbol.Support
public import PaperLib.InformationTheory.Coding.GeneralizedHamming

import TauCeti.InformationTheory.Coding.MinimumDistance.Operations

/-!
# b-Symbol Shift-Combination Identities, Generalized Hamming Bounds, and Griesmer Shortenings

Develops the linear-algebraic and cyclic hierarchy theory for $b$-symbol weights on `Fin n → F`,
built on `TauCeti.bSymbolWeight`, `TauCeti.bSymbolMinDist`, `TauCeti.bSymbolWeightPolynomial`, and
`TauCeti.generalizedHammingWeight`, together with concrete binary and sharpness witnesses on
`ZMod 2`:

1. **Shift-linear combination weight formula**: unconditional parameterized sum
   `InformationTheory.sum_hammingNorm_eval_leftCyclicShift_eq`, subspace form
   `InformationTheory.sum_hammingNorm_span_leftCyclicShift_eq`, and exact sharpness characterization
   `InformationTheory.sum_hammingNorm_span_leftCyclicShift_eq_iff`.
2. **Cyclic shift independence, generalized Hamming bounds, and Griesmer shortenings**:
   `InformationTheory.leftCyclicShift_pow_mem_of_isCyclicCode`,
   `InformationTheory.linearIndependent_leftCyclicShiftPow_of_notMem_bSymbolSupport`,
   `InformationTheory.linearIndependent_leftCyclicShiftPow_of_bSymbolWeight_lt`,
   `InformationTheory.generalizedHammingWeight_le_bSymbolMinDist_of_isCyclicCode`,
   `InformationTheory.generalizedHammingWeight_finrank_of_isCyclicCode`,
   `InformationTheory.bSymbolWeight_eq_card_of_finrank_lt`,
   `InformationTheory.bSymbolMinDist_eq_card_of_finrank_lt`,
   `InformationTheory.bSymbolMinDist_eq_card_of_finrank_le`,
   `InformationTheory.bSymbolWeightPolynomial_eq_of_finrank_lt`,
   `InformationTheory.finrank_shorten_bSymbolSupport_ge`, and
   `InformationTheory.isGriesmerCode_shorten_bSymbolSupport`.
3. **Binary and sharpness witnesses** on `ZMod 2`:
   `InformationTheory.bSymbolMinDist_singleParityCheckCode_zmod_two_fin_three`,
   `InformationTheory.not_bSymbolMinDist_eq_card_noncyclic_zmod_two_fin_four`, and
   `InformationTheory.sum_hammingNorm_span_leftCyclicShift_dependent_ne`.

## Main declarations

* `InformationTheory.sum_hammingNorm_eval_leftCyclicShift_eq`,
  `InformationTheory.sum_hammingNorm_span_leftCyclicShift_eq`,
  `InformationTheory.sum_hammingNorm_span_leftCyclicShift_of_linearIndependent`,
  `InformationTheory.sum_hammingNorm_span_leftCyclicShift_eq_iff`.
* `InformationTheory.leftCyclicShift_pow_mem_of_isCyclicCode`,
  `InformationTheory.linearIndependent_leftCyclicShiftPow_of_notMem_bSymbolSupport`,
  `InformationTheory.linearIndependent_leftCyclicShiftPow_of_bSymbolWeight_lt`,
  `InformationTheory.generalizedHammingWeight_le_bSymbolMinDist_of_isCyclicCode`,
  `InformationTheory.generalizedHammingWeight_finrank_of_isCyclicCode`,
  `InformationTheory.bSymbolWeight_eq_card_of_finrank_lt`,
  `InformationTheory.bSymbolMinDist_eq_card_of_finrank_lt`,
  `InformationTheory.bSymbolMinDist_eq_card_of_finrank_le`,
  `InformationTheory.bSymbolWeightPolynomial_eq_of_finrank_lt`,
  `InformationTheory.finrank_shorten_bSymbolSupport_ge`,
  `InformationTheory.isGriesmerCode_shorten_bSymbolSupport`.
* `InformationTheory.bSymbolMinDist_singleParityCheckCode_zmod_two_fin_three`,
  `InformationTheory.not_bSymbolMinDist_eq_card_noncyclic_zmod_two_fin_four`,
  `InformationTheory.sum_hammingNorm_span_leftCyclicShift_dependent_ne`.

## References

* Hongwei Zhu, Minjia Shi, *The b-symbol weight hierarchy of the Kasami codes*, arXiv:2112.04019
  (2021) (source licensed under CC0 1.0).
-/

public section

open Finset TauCeti

namespace InformationTheory

/-! ### Shift-linear combination weight formula -/

section ShiftCombination

private lemma card_filter_linearMap_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {b : ℕ} (hb : 1 ≤ b) (φ : (Fin b → F) →ₗ[F] F) (hsurj : LinearMap.range φ = ⊤) :
    (Finset.univ.filter fun u : Fin b → F ↦ φ u ≠ 0).card =
      Fintype.card F ^ (b - 1) * (Fintype.card F - 1) := by
  classical
  have hrn := φ.finrank_range_add_finrank_ker
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hrn
  have hker_card : (Finset.univ.filter fun u : Fin b → F ↦ φ u = 0).card =
      Fintype.card F ^ (b - 1) := by
    have hsub := Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker φ)
    have hdim : Module.finrank F (LinearMap.ker φ) = b - 1 := by omega
    rw [hdim, ← Nat.card_eq_fintype_card] at hsub
    have hfc : #{u : Fin b → F | φ u = 0} =
        Nat.card (Finset.univ.filter fun u : Fin b → F ↦ φ u = 0) := by
      rw [← Fintype.card_coe, Fintype.card_eq_nat_card]
    rw [hfc, ← hsub]
    refine Nat.card_congr ?_
    exact
      { toFun := fun ⟨u, hu⟩ ↦ ⟨u, LinearMap.mem_ker.mpr (Finset.mem_filter.mp hu).2⟩
        invFun := fun ⟨u, hu⟩ ↦ ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b → F)))
    (p := fun u ↦ φ u = 0)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hker_card] at hpart
  have hpow : Fintype.card F ^ b = Fintype.card F ^ (b - 1) * Fintype.card F := by
    rw [← pow_succ, Nat.sub_add_cancel hb]
  rw [hpow] at hpart
  have hne : (Finset.univ.filter fun u : Fin b → F ↦ φ u ≠ 0).card =
      Fintype.card F ^ (b - 1) * Fintype.card F - Fintype.card F ^ (b - 1) := by
    simpa only [← ne_eq] using Nat.eq_sub_of_add_eq' hpart
  rw [hne]
  nth_rw 2 [← mul_one (Fintype.card F ^ (b - 1))]
  rw [← Nat.mul_sub_left_distrib]

/-- **Unconditional parameterized shift-combination weight identity**: over a finite field `F` of
size `q = Fintype.card F`, summing `hammingNorm` over all `F`-linear combinations of `c` and its
first `b - 1` left cyclic shifts yields `q ^ (b - 1) * (q - 1) * bSymbolWeight b c` whenever
`1 ≤ b`. -/
theorem sum_hammingNorm_eval_leftCyclicShift_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n b : ℕ} (hb : 1 ≤ b) (c : Fin n → F) :
    (∑ u : Fin b → F,
        hammingNorm (∑ j : Fin b, u j • (((cyclicShiftEquiv F n).symm ^ (j : ℕ)) c))) =
      Fintype.card F ^ (b - 1) * (Fintype.card F - 1) * bSymbolWeight b c := by
  have hcoord (u : Fin b → F) :
      hammingNorm (∑ j : Fin b, u j • (((cyclicShiftEquiv F n).symm ^ (j : ℕ)) c)) =
        ∑ i : Fin n, if (∑ j : Fin b, u j * bSymbolRead b n c i j) ≠ 0 then 1 else 0 := by
    rw [hammingNorm, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bSymbolRead_apply,
      leftCyclicShift_pow_apply, ne_eq]
    split_ifs <;> simp_all
  simp_rw [hcoord]
  rw [Finset.sum_comm]
  have hinner (i : Fin n) :
      (∑ u : Fin b → F, if (∑ j : Fin b, u j * bSymbolRead b n c i j) ≠ 0 then (1 : ℕ) else 0) =
        if i ∈ bSymbolSupport b c then Fintype.card F ^ (b - 1) * (Fintype.card F - 1) else 0 := by
    split_ifs with hi
    · obtain ⟨j₀, hj₀⟩ := mem_bSymbolSupport_iff.mp hi
      let φ : (Fin b → F) →ₗ[F] F :=
        { toFun := fun u ↦ ∑ j : Fin b, u j * bSymbolRead b n c i j
          map_add' := fun u v ↦ by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun a u ↦ by simp [Finset.mul_sum, smul_eq_mul, mul_assoc] }
      have hφ (u : Fin b → F) : φ u = ∑ j : Fin b, u j * bSymbolRead b n c i j := rfl
      have hsurj : LinearMap.range φ = ⊤ := by
        rw [eq_top_iff]
        intro a _
        refine ⟨(Pi.single j₀ (a * (bSymbolRead b n c i j₀)⁻¹) : Fin b → F), ?_⟩
        rw [hφ, Finset.sum_eq_single j₀]
        · rw [Pi.single_eq_same, mul_assoc,
            inv_mul_cancel₀ (by simpa [bSymbolRead_apply] using hj₀), mul_one]
        · intro j _ hne
          simp [Pi.single_eq_of_ne hne]
        · intro hmem
          exact absurd (Finset.mem_univ j₀) hmem
      have hsum_eq :
          (∑ u : Fin b → F, if (∑ j : Fin b, u j * bSymbolRead b n c i j) ≠ 0 then (1 : ℕ) else 0) =
            (Finset.univ.filter fun u : Fin b → F ↦ φ u ≠ 0).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [hφ]
      exact hsum_eq.trans (card_filter_linearMap_ne_zero hb φ hsurj)
    · refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hzero : ∀ j : Fin b, c ((cyclicShiftPerm n ^ (j : ℕ)) i) = 0 := by
        intro j
        by_contra hj
        exact hi (mem_bSymbolSupport_iff.mpr ⟨j, hj⟩)
      simp [bSymbolRead_apply, hzero]
  simp_rw [hinner]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, card_bSymbolSupport]
  ring

/-- **Subspace shift-combination weight identity**: letting `V` be the `F`-span of `c` and its
first `b - 1` left cyclic shifts, with `r = Module.finrank F V`, we have
`q ^ (b - r) * ∑ c' ∈ V, hammingNorm c' = q ^ (b - 1) * (q - 1) * bSymbolWeight b c`. -/
theorem sum_hammingNorm_span_leftCyclicShift_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n b : ℕ} (hb : 1 ≤ b) (c : Fin n → F) :
    Fintype.card F ^ (b - Module.finrank F (Submodule.span F
        (Set.range fun j : Fin b ↦ ((cyclicShiftEquiv F n).symm ^ (j : ℕ)) c))) *
      (∑ c' ∈ (Set.toFinite (Submodule.span F (Set.range fun j : Fin b ↦
          ((cyclicShiftEquiv F n).symm ^ (j : ℕ)) c) : Set (Fin n → F))).toFinset,
        hammingNorm c') =
      Fintype.card F ^ (b - 1) * (Fintype.card F - 1) * bSymbolWeight b c := by
  classical
  let V : Submodule F (Fin n → F) :=
    Submodule.span F (Set.range fun j : Fin b ↦ ((cyclicShiftEquiv F n).symm ^ (j : ℕ)) c)
  let Vfin : Finset (Fin n → F) := (Set.toFinite (V : Set (Fin n → F))).toFinset
  let E : (Fin b → F) →ₗ[F] (Fin n → F) :=
    { toFun := fun u ↦ ∑ j : Fin b, u j • ((cyclicShiftEquiv F n).symm ^ (j : ℕ)) c
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a u ↦ by simp [Finset.smul_sum, smul_smul] }
  have hrange : LinearMap.range E = V := by
    ext y
    rw [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]
    rfl
  have hrn := E.finrank_range_add_finrank_ker
  rw [hrange, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  have hker_card : Nat.card (LinearMap.ker E) = Fintype.card F ^ (b - Module.finrank F V) := by
    have hsub := Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker E)
    have hdim : Module.finrank F (LinearMap.ker E) = b - Module.finrank F V := by omega
    rw [hdim, ← Nat.card_eq_fintype_card] at hsub
    exact hsub
  have hfiber :
      ∑ u : Fin b → F, hammingNorm (E u) =
        ∑ c' ∈ Vfin, Nat.card (LinearMap.ker E) * hammingNorm c' := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Vfin) (g := E)
      (fun u _ ↦ by
        rw [Set.Finite.mem_toFinset, SetLike.mem_coe, ← hrange]
        exact ⟨u, rfl⟩)]
    refine Finset.sum_congr rfl fun c' hc' ↦ ?_
    have hmem : c' ∈ LinearMap.range E := by
      rwa [hrange, ← SetLike.mem_coe,
        ← Set.Finite.mem_toFinset (Set.toFinite (V : Set (Fin n → F)))]
    obtain ⟨u₀, rfl⟩ := hmem
    rw [Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2], Finset.sum_const,
      smul_eq_mul]
    congr 1
    have hfc : #{u : Fin b → F | E u = E u₀} =
        Nat.card (Finset.univ.filter fun u : Fin b → F ↦ E u = E u₀) := by
      rw [← Fintype.card_coe, Fintype.card_eq_nat_card]
    rw [hfc]
    refine Nat.card_congr ?_
    exact
      { toFun := fun ⟨u, hu⟩ ↦ ⟨u - u₀, LinearMap.mem_ker.mpr (by
          rw [map_sub, (Finset.mem_filter.mp hu).2, sub_self])⟩
        invFun := fun ⟨k, hk⟩ ↦ ⟨k + u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [map_add, LinearMap.mem_ker.mp hk, zero_add]⟩⟩
        left_inv := fun _ ↦ Subtype.ext (sub_add_cancel _ _)
        right_inv := fun _ ↦ Subtype.ext (add_sub_cancel_right _ _) }
  rw [← Finset.mul_sum, hker_card] at hfiber
  calc
    Fintype.card F ^ (b - Module.finrank F V) * ∑ c' ∈ Vfin, hammingNorm c' =
        ∑ u : Fin b → F, hammingNorm (E u) := hfiber.symm
    _ = Fintype.card F ^ (b - 1) * (Fintype.card F - 1) * bSymbolWeight b c :=
        sum_hammingNorm_eval_leftCyclicShift_eq hb c

/-- When `{c, L c, …, L^(b-1) c}` is `F`-linearly independent, summing `hammingNorm` over its span
equals `q ^ (b - 1) * (q - 1) * bSymbolWeight b c`. -/
theorem sum_hammingNorm_span_leftCyclicShift_of_linearIndependent
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n b : ℕ} (hb : 1 ≤ b) {c : Fin n → F}
    (hli : LinearIndependent F (fun j : Fin b ↦ ((cyclicShiftEquiv F n).symm ^ (j : ℕ)) c)) :
    (∑ c' ∈ (Set.toFinite (Submodule.span F (Set.range fun j : Fin b ↦
        ((cyclicShiftEquiv F n).symm ^ (j : ℕ)) c) : Set (Fin n → F))).toFinset,
      hammingNorm c') =
      Fintype.card F ^ (b - 1) * (Fintype.card F - 1) * bSymbolWeight b c := by
  have hdim : Module.finrank F (Submodule.span F
      (Set.range fun j : Fin b ↦ ((cyclicShiftEquiv F n).symm ^ (j : ℕ)) c)) = b := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have h := sum_hammingNorm_span_leftCyclicShift_eq hb c
  rwa [hdim, Nat.sub_self, pow_zero, one_mul] at h

/-- **Exact sharpness characterization** of the unscaled subspace shift-sum identity: for `1 ≤ b`,
the sum of `hammingNorm` over `span_F {c, L c, …, L^(b-1) c}` equals
`q ^ (b - 1) * (q - 1) * bSymbolWeight b c` if and only if either `c = 0` or the family
`{L^j c : j < b}` is `F`-linearly independent. -/
theorem sum_hammingNorm_span_leftCyclicShift_eq_iff
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n b : ℕ} (hb : 1 ≤ b) (c : Fin n → F) :
    ((∑ c' ∈ (Set.toFinite (Submodule.span F (Set.range fun j : Fin b ↦
          ((cyclicShiftEquiv F n).symm ^ (j : ℕ)) c) : Set (Fin n → F))).toFinset,
        hammingNorm c') =
      Fintype.card F ^ (b - 1) * (Fintype.card F - 1) * bSymbolWeight b c) ↔
      (c = 0 ∨
        LinearIndependent F (fun j : Fin b ↦ ((cyclicShiftEquiv F n).symm ^ (j : ℕ)) c)) := by
  constructor
  · intro heq
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      let V : Submodule F (Fin n → F) :=
        Submodule.span F (Set.range fun j : Fin b ↦ ((cyclicShiftEquiv F n).symm ^ (j : ℕ)) c)
      have hid := sum_hammingNorm_span_leftCyclicShift_eq hb c
      change Fintype.card F ^ (b - Module.finrank F V) * _ = _ at hid
      rw [← heq] at hid
      have hq : 1 < Fintype.card F := Fintype.one_lt_card
      have hpos : 0 < Fintype.card F ^ (b - 1) * (Fintype.card F - 1) * bSymbolWeight b c :=
        mul_pos (mul_pos (pow_pos Fintype.card_pos _) (Nat.sub_pos_of_lt hq))
          ((bSymbolWeight_pos_iff hb).mpr hc)
      have hsum_pos : 0 < ∑ c' ∈ (Set.toFinite (V : Set (Fin n → F))).toFinset, hammingNorm c' := by
        simpa [heq] using hpos
      have hpow_one : Fintype.card F ^ (b - Module.finrank F V) = 1 := by
        refine Nat.mul_right_cancel hsum_pos ?_
        simpa [one_mul] using hid
      have hsub_zero : b - Module.finrank F V = 0 := by
        by_contra hne
        have hlt : 1 < Fintype.card F ^ (b - Module.finrank F V) :=
          one_lt_pow₀ hq hne
        omega
      let E : (Fin b → F) →ₗ[F] (Fin n → F) :=
        { toFun := fun u ↦ ∑ j : Fin b, u j • ((cyclicShiftEquiv F n).symm ^ (j : ℕ)) c
          map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun a u ↦ by simp [Finset.smul_sum, smul_smul] }
      have hrange : LinearMap.range E = V := by
        ext y
        rw [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]
        rfl
      have hdim_le : Module.finrank F V ≤ b := by
        rw [← hrange]
        simpa [Module.finrank_fintype_fun_eq_card] using E.finrank_range_le
      have hdim_eq : b = Module.finrank F V := by omega
      rw [← Fintype.card_fin b] at hdim_eq
      exact linearIndependent_iff_card_eq_finrank_span.mpr hdim_eq
  · rintro (rfl | hli)
    · have hspan : Submodule.span F (Set.range fun j : Fin b ↦
          ((cyclicShiftEquiv F n).symm ^ (j : ℕ)) (0 : Fin n → F)) = ⊥ := by
        rw [Submodule.span_eq_bot]
        rintro _ ⟨j, rfl⟩
        simp
      rw [hspan]
      simp
    · exact sum_hammingNorm_span_leftCyclicShift_of_linearIndependent hb hli

end ShiftCombination

/-! ### Cyclic shift independence, generalized Hamming bounds, and Griesmer shortenings -/

section CyclicBounds

/-- Any cyclic linear code `C` is closed under iterated left cyclic shifts. -/
theorem leftCyclicShift_pow_mem_of_isCyclicCode {R : Type*} [Semiring R] {n : ℕ}
    {C : LinearCode R (Fin n)} (hC : IsCyclicCode C) {c : Fin n → R} (hc : c ∈ C) (t : ℕ) :
    ((cyclicShiftEquiv R n).symm ^ t) c ∈ C := by
  have heq : C.map (cyclicShift R n) = C := isCyclicCode_iff_map_eq.mp hC
  induction t with
  | zero => simpa using hc
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have hmem : ((cyclicShiftEquiv R n).symm ^ t) c ∈ C.map (cyclicShift R n) := heq.symm ▸ ih
    obtain ⟨y, hyC, hy⟩ := Submodule.mem_map.mp hmem
    have hy' : cyclicShiftEquiv R n y = ((cyclicShiftEquiv R n).symm ^ t) c := hy
    simpa [← hy'] using hyC

/-- If `c : Fin n → F` is nonzero and `k ∉ bSymbolSupport b c` for some coordinate `k : Fin n`,
then `c, L c, …, L^(b-1) c` are `F`-linearly independent. -/
theorem linearIndependent_leftCyclicShiftPow_of_notMem_bSymbolSupport
    {F : Type*} [Field F] [DecidableEq F] {n b : ℕ} {c : Fin n → F} (hc : c ≠ 0)
    {k : Fin n} (hk : k ∉ bSymbolSupport b c) :
    LinearIndependent F (fun j : Fin b ↦ ((cyclicShiftEquiv F n).symm ^ (j : ℕ)) c) := by
  have hn : 0 < n := k.pos
  have : NeZero n := ⟨hn.ne'⟩
  rw [Fintype.linearIndependent_iff]
  intro a ha
  by_contra hane
  obtain ⟨j₀, hj₀⟩ := not_forall.mp hane
  let s : Finset (Fin b) := Finset.univ.filter fun j : Fin b ↦ a j ≠ 0
  have hsne : s.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
  let m : Fin b := s.max' hsne
  have ham : a m ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hsne)).2
  have hm0 : 0 < (m : ℕ) := by
    by_contra hmle
    have hmzero : (m : ℕ) = 0 := by omega
    have hzero : a m • ((cyclicShiftEquiv F n).symm ^ (m : ℕ)) c = 0 := by
      rw [← ha]
      symm
      refine Finset.sum_eq_single m (fun j _ hjm ↦ ?_) (fun h ↦ absurd (Finset.mem_univ m) h)
      have hj0 : a j = 0 := by
        by_contra hjne
        have hle := Finset.le_max' s j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjne⟩)
        exact hjm (Fin.ext (by change (j : ℕ) ≤ (m : ℕ) at hle; omega))
      simp [hj0]
    rw [hmzero, pow_zero] at hzero
    exact (smul_eq_zero.mp (by simpa using hzero)).elim ham hc
  let W : Submodule F (Fin n → F) := Submodule.span F
    (Set.range fun j : Fin (m : ℕ) ↦ ((cyclicShiftEquiv F n).symm ^ (j : ℕ)) c)
  have hm_mem : ((cyclicShiftEquiv F n).symm ^ (m : ℕ)) c ∈ W := by
    have hsum_m : a m • ((cyclicShiftEquiv F n).symm ^ (m : ℕ)) c +
        ∑ j ∈ Finset.univ.erase m, a j • ((cyclicShiftEquiv F n).symm ^ (j : ℕ)) c = 0 := by
      rw [Finset.add_sum_erase Finset.univ
        (fun j : Fin b ↦ a j • ((cyclicShiftEquiv F n).symm ^ (j : ℕ)) c) (Finset.mem_univ m)]
      exact ha
    have heq : ((cyclicShiftEquiv F n).symm ^ (m : ℕ)) c =
        ∑ j ∈ Finset.univ.erase m,
          (-(a m)⁻¹ * a j) • ((cyclicShiftEquiv F n).symm ^ (j : ℕ)) c := by
      have h1 := congrArg ((a m)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hsum_m)
      rw [smul_smul, inv_mul_cancel₀ ham, one_smul, smul_neg, Finset.smul_sum] at h1
      rw [h1, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, neg_mul, neg_smul]
    rw [heq]
    refine Submodule.sum_mem W fun j hj ↦ ?_
    by_cases haj : a j = 0
    · simp [haj]
    · have hjle : j ≤ m := Finset.le_max' s j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj⟩)
      have hjne : j ≠ m := (Finset.mem_erase.mp hj).1
      have hjlt : (j : ℕ) < (m : ℕ) := lt_of_le_of_ne hjle (fun h ↦ hjne (Fin.ext h))
      refine Submodule.smul_mem W _ (Submodule.subset_span ⟨⟨j.val, hjlt⟩, rfl⟩)
  have hshift : ∀ t : ℕ, ((cyclicShiftEquiv F n).symm ^ t) c ∈ W := by
    intro t
    induction t with
    | zero =>
      exact Submodule.subset_span ⟨⟨0, hm0⟩, rfl⟩
    | succ t ih =>
      rw [pow_succ', mul_apply_eq_comp]
      refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by rw [map_add]; exact W.add_mem hx hy)
        (fun r x _ hx ↦ by rw [map_smul]; exact W.smul_mem r hx) ih
      obtain ⟨j, rfl⟩ := hy
      rw [← mul_apply_eq_comp, ← pow_succ']
      rcases Nat.lt_or_eq_of_le (Nat.add_one_le_of_lt j.isLt) with hlt | heq
      · exact Submodule.subset_span ⟨⟨j.val + 1, hlt⟩, rfl⟩
      · rw [heq]
        exact hm_mem
  have hW_ker : W ≤ LinearMap.ker (LinearMap.proj k) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply]
    by_contra hjne
    exact hk (mem_bSymbolSupport_iff_leftCyclicShift.mpr ⟨⟨j.val, lt_trans j.isLt m.isLt⟩, hjne⟩)
  have hczero : c = 0 := by
    funext i
    let t : ℕ := ((i : ℕ) + (n - (k : ℕ))) % n
    have htk : (cyclicShiftPerm n ^ t) k = i := Fin.ext (by
      rw [cyclicShiftPerm_pow_apply_val]
      change ((k : ℕ) + (((i : ℕ) + (n - (k : ℕ))) % n)) % n = (i : ℕ)
      rw [Nat.add_mod_mod, show (k : ℕ) + ((i : ℕ) + (n - (k : ℕ))) = (i : ℕ) + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
    have hval := hW_ker (hshift t)
    rw [LinearMap.mem_ker, LinearMap.proj_apply, leftCyclicShift_pow_apply, htk] at hval
    exact hval
  exact hc hczero

/-- If `c : Fin n → F` is nonzero and `bSymbolWeight b c < n`, then
`{c, L c, …, L^(b-1) c}` is `F`-linearly independent. -/
theorem linearIndependent_leftCyclicShiftPow_of_bSymbolWeight_lt
    {F : Type*} [Field F] [DecidableEq F] {n b : ℕ} {c : Fin n → F} (hc : c ≠ 0)
    (hlt : bSymbolWeight b c < n) :
    LinearIndependent F (fun j : Fin b ↦ ((cyclicShiftEquiv F n).symm ^ (j : ℕ)) c) := by
  have hnot_univ : bSymbolSupport b c ≠ Finset.univ := fun huniv ↦ by
    have hcard : bSymbolWeight b c = n := by
      rw [← card_bSymbolSupport, huniv, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, _, hk⟩ := Finset.not_subset.mp fun h ↦
    hnot_univ (Finset.eq_univ_iff_forall.mpr fun z ↦ h (Finset.mem_univ z))
  exact linearIndependent_leftCyclicShiftPow_of_notMem_bSymbolSupport hc hk

/-- For any cyclic linear code `C ≤ Fin n → F` over a field `F`, the `b`-th generalized Hamming
weight bounds the minimum `b`-symbol distance from below:
`TauCeti.generalizedHammingWeight C b ≤ TauCeti.bSymbolMinDist b C` whenever
`1 ≤ b ≤ Module.finrank F C`. -/
theorem generalizedHammingWeight_le_bSymbolMinDist_of_isCyclicCode
    {F : Type*} [Field F] [DecidableEq F] {n b : ℕ} {C : LinearCode F (Fin n)}
    (hC : IsCyclicCode C) (hb1 : 1 ≤ b) (hbk : b ≤ Module.finrank F C) :
    generalizedHammingWeight C b ≤ bSymbolMinDist b (C : Set (Fin n → F)) := by
  have hCne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hbk; omega
  rw [le_bSymbolMinDist_iff_bSymbolWeight hCne]
  intro c hcC hc0
  rcases eq_or_lt_of_le (bSymbolWeight_le b c) with hcard | hlt
  · rw [hcard]
    simpa using generalizedHammingWeight_le_card C hbk
  · have hli := linearIndependent_leftCyclicShiftPow_of_bSymbolWeight_lt hc0 hlt
    let D : Submodule F (Fin n → F) :=
      Submodule.span F (Set.range fun j : Fin b ↦ ((cyclicShiftEquiv F n).symm ^ (j : ℕ)) c)
    have hDC : D ≤ C := Submodule.span_le.mpr (by
      rintro _ ⟨j, rfl⟩
      exact leftCyclicShift_pow_mem_of_isCyclicCode hC hcC (j : ℕ))
    have hDr : Module.finrank F D = b := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hsupp : D.finsetCoordSupport ⊆ bSymbolSupport b c := by
      intro i hi
      by_contra hnot
      obtain ⟨y, hyD, hyi⟩ := Submodule.mem_finsetCoordSupport_iff.mp hi
      have hker : D ≤ LinearMap.ker (LinearMap.proj i) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply]
        by_contra hj
        exact hnot (mem_bSymbolSupport_iff_leftCyclicShift.mpr ⟨j, hj⟩)
      exact hyi (hker hyD)
    calc
      generalizedHammingWeight C b ≤ D.finsetCoordSupport.card :=
        LinearCode.generalizedHammingWeight_le_card_finsetCoordSupport hDC hDr
      _ ≤ (bSymbolSupport b c).card := Finset.card_le_card hsupp
      _ = bSymbolWeight b c := card_bSymbolSupport b c

/-- Every nonzero cyclic linear code `C ≤ Fin n → F` has full coordinate support, so its top
generalized Hamming weight `TauCeti.generalizedHammingWeight C (Module.finrank F C)` equals `n`. -/
theorem generalizedHammingWeight_finrank_of_isCyclicCode
    {F : Type*} [Field F] {n : ℕ} {C : LinearCode F (Fin n)}
    (hC : IsCyclicCode C) (hCne : C ≠ ⊥) :
    generalizedHammingWeight C (Module.finrank F C) = n := by
  obtain ⟨x, hxC, hx0⟩ := C.ne_bot_iff.mp hCne
  obtain ⟨i₀, hxi₀⟩ := Function.ne_iff.mp hx0
  have hn : 0 < n := i₀.pos
  have : NeZero n := ⟨hn.ne'⟩
  refine ((generalizedHammingWeight_finrank_eq_card_iff C).mpr ?_).trans (Fintype.card_fin n)
  ext i
  simp only [Set.mem_univ, iff_true, mem_subcodeSupport]
  let t : ℕ := ((i₀ : ℕ) + (n - (i : ℕ))) % n
  have hti : (cyclicShiftPerm n ^ t) i = i₀ := Fin.ext (by
    rw [cyclicShiftPerm_pow_apply_val]
    change ((i : ℕ) + (((i₀ : ℕ) + (n - (i : ℕ))) % n)) % n = (i₀ : ℕ)
    rw [Nat.add_mod_mod, show (i : ℕ) + ((i₀ : ℕ) + (n - (i : ℕ))) = (i₀ : ℕ) + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt])
  refine ⟨((cyclicShiftEquiv F n).symm ^ t) x,
    leftCyclicShift_pow_mem_of_isCyclicCode hC hxC t, ?_⟩
  rwa [leftCyclicShift_pow_apply, hti]

/-- Every nonzero codeword of a cyclic code `C ≤ Fin n → F` with `Module.finrank F C < b` has
full `b`-symbol weight `n`. -/
theorem bSymbolWeight_eq_card_of_finrank_lt
    {F : Type*} [Field F] [DecidableEq F] {n b : ℕ} {C : LinearCode F (Fin n)}
    (hC : IsCyclicCode C) (hkb : Module.finrank F C < b) {c : Fin n → F} (hcC : c ∈ C)
    (hc0 : c ≠ 0) : bSymbolWeight b c = n := by
  by_contra hne
  have hlt : bSymbolWeight b c < n := lt_of_le_of_ne (bSymbolWeight_le b c) hne
  have hli := linearIndependent_leftCyclicShiftPow_of_bSymbolWeight_lt hc0 hlt
  let D : Submodule F (Fin n → F) :=
    Submodule.span F (Set.range fun j : Fin b ↦ ((cyclicShiftEquiv F n).symm ^ (j : ℕ)) c)
  have hDC : D ≤ C := Submodule.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    exact leftCyclicShift_pow_mem_of_isCyclicCode hC hcC (j : ℕ))
  have hdim : Module.finrank F D = b := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hmono : Module.finrank F D ≤ Module.finrank F C := Submodule.finrank_mono hDC
  omega

/-- For any nonzero cyclic code `C ≤ Fin n → F` with `Module.finrank F C < b`, the minimum
`b`-symbol distance equals the block length `n`. -/
theorem bSymbolMinDist_eq_card_of_finrank_lt
    {F : Type*} [Field F] [DecidableEq F] {n b : ℕ} {C : LinearCode F (Fin n)}
    (hC : IsCyclicCode C) (hCne : C ≠ ⊥) (hkb : Module.finrank F C < b) :
    bSymbolMinDist b (C : Set (Fin n → F)) = n := by
  obtain ⟨c, hcC, hc0, hcw⟩ := exists_bSymbolWeight_eq_bSymbolMinDist (b := b) hCne
  rw [← hcw, bSymbolWeight_eq_card_of_finrank_lt hC hkb hcC hc0]

/-- For any nonzero cyclic code `C ≤ Fin n → F` with `Module.finrank F C ≤ b`, the minimum
`b`-symbol distance equals the block length `n`. -/
theorem bSymbolMinDist_eq_card_of_finrank_le
    {F : Type*} [Field F] [DecidableEq F] {n b : ℕ} {C : LinearCode F (Fin n)}
    (hC : IsCyclicCode C) (hCne : C ≠ ⊥) (hkb : Module.finrank F C ≤ b) :
    bSymbolMinDist b (C : Set (Fin n → F)) = n := by
  rcases eq_or_lt_of_le hkb with rfl | hlt
  · have hdim_pos : 1 ≤ Module.finrank F C := by
      by_contra h0
      exact hCne (Submodule.finrank_eq_zero.mp (by omega))
    refine le_antisymm (bSymbolMinDist_le_card _ _) ?_
    calc
      n = generalizedHammingWeight C (Module.finrank F C) :=
        (generalizedHammingWeight_finrank_of_isCyclicCode hC hCne).symm
      _ ≤ bSymbolMinDist (Module.finrank F C) (C : Set (Fin n → F)) :=
        generalizedHammingWeight_le_bSymbolMinDist_of_isCyclicCode hC hdim_pos le_rfl
  · exact bSymbolMinDist_eq_card_of_finrank_lt hC hCne hlt

/-- Over a finite field `F`, any nonzero cyclic code `C ≤ Fin n → F` with
`Module.finrank F C < b` has `b`-symbol weight polynomial
`1 + (q ^ (dim C) - 1) * T ^ n`. -/
theorem bSymbolWeightPolynomial_eq_of_finrank_lt
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n b : ℕ} {C : LinearCode F (Fin n)}
    (hC : IsCyclicCode C) (hCne : C ≠ ⊥) (hkb : Module.finrank F C < b) :
    bSymbolWeightPolynomial b (C : Set (Fin n → F)) =
      1 + ((Fintype.card F : Polynomial ℤ) ^ Module.finrank F C - 1) * Polynomial.X ^ n := by
  classical
  have hdim_pos : 1 ≤ Module.finrank F C := by
    by_contra hlt
    exact hCne (Submodule.finrank_eq_zero.mp (by omega))
  have hb1 : 1 ≤ b := le_of_lt (lt_of_le_of_lt hdim_pos hkb)
  have hn_pos : 0 < n := by
    have hle : Module.finrank F C ≤ n := by
      simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
    omega
  have hcardC : Nat.card (C : Set (Fin n → F)) = Fintype.card F ^ Module.finrank F C :=
    Nat.card_eq_fintype_card.trans (Module.card_eq_pow_finrank (K := F) (V := C))
  have hdist : ∀ w : ℕ, bSymbolWeightDistribution b (C : Set (Fin n → F)) w =
      if w = 0 then 1 else if w = n then Fintype.card F ^ Module.finrank F C - 1 else 0 := by
    intro w
    rw [bSymbolWeightDistribution_eq_weightDistribution_image hb1]
    have himg : (bSymbolRead b n '' (C : Set (Fin n → F))).Finite := Set.toFinite _
    have h0 : (0 : Fin n → Fin b → F) ∈ bSymbolRead b n '' (C : Set (Fin n → F)) :=
      ⟨0, C.zero_mem, bSymbolRead_zero b n⟩
    have hconst : ∀ y ∈ bSymbolRead b n '' (C : Set (Fin n → F)), y ≠ 0 → hammingNorm y = n := by
      rintro _ ⟨x, hxC, rfl⟩ hy0
      have hx0 : x ≠ 0 := fun h ↦ hy0 (by simp [h, bSymbolRead_zero])
      rw [← bSymbolWeight_def]
      exact bSymbolWeight_eq_card_of_finrank_lt hC hkb hxC hx0
    have hwd := weightDistribution_eq_of_constant_weight himg h0 hconst w
    have hcard_img : Nat.card (bSymbolRead b n '' (C : Set (Fin n → F))) =
        Fintype.card F ^ Module.finrank F C := by
      rw [← hcardC]
      exact Nat.card_image_of_injective (bSymbolRead_injective hb1 n F) _
    rwa [hcard_img] at hwd
  rw [bSymbolWeightPolynomial_def]
  simp_rw [hdist]
  have hsum : ∑ w ∈ Finset.range (n + 1), Polynomial.monomial w
      ((if w = 0 then 1 else if w = n then Fintype.card F ^ Module.finrank F C - 1 else 0 : ℕ) :
        ℤ) =
      Polynomial.monomial 0 (1 : ℤ) +
        Polynomial.monomial n (↑(Fintype.card F ^ Module.finrank F C - 1) : ℤ) := by
    have hn_mem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    have h0_mem : 0 ∈ (Finset.range (n + 1)).erase n :=
      Finset.mem_erase.mpr ⟨hn_pos.ne, Finset.mem_range.mpr (Nat.succ_pos n)⟩
    rw [← Finset.add_sum_erase _ _ hn_mem, ← Finset.add_sum_erase _ _ h0_mem]
    have hrem : ∑ w ∈ ((Finset.range (n + 1)).erase n).erase 0, Polynomial.monomial w
        ((if w = 0 then 1 else
          if w = n then Fintype.card F ^ Module.finrank F C - 1 else 0 : ℕ) : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
      have hwn : w ≠ n := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      simp [hw0, hwn]
    rw [hrem, add_zero]
    simp only [hn_pos.ne', ↓reduceIte, Nat.cast_one]
    rw [add_comm]
  rw [hsum, Polynomial.monomial_zero_left, map_one, ← Polynomial.C_mul_X_pow_eq_monomial]
  have hpow1 : 1 ≤ Fintype.card F ^ Module.finrank F C := Nat.one_le_pow _ _ Fintype.card_pos
  rw [Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_one, map_sub, map_pow, map_one,
    Polynomial.C_eq_natCast]

/-- For a cyclic code `C ≤ Fin n → F` with `b ≤ Module.finrank F C` and any nonzero
`c ∈ C`, shortening `C` onto the `b`-symbol support `bSymbolSupport b c` retains dimension at least
`b`. -/
theorem finrank_shorten_bSymbolSupport_ge
    {F : Type*} [Field F] [DecidableEq F] {n b : ℕ} {C : LinearCode F (Fin n)}
    (hC : IsCyclicCode C) (hbk : b ≤ Module.finrank F C) {c : Fin n → F}
    (hcC : c ∈ C) (hc0 : c ≠ 0) :
    b ≤ Module.finrank F (shorten C (bSymbolSupport b c : Set (Fin n))) := by
  let s : Set (Fin n) := (bSymbolSupport b c : Set (Fin n))
  rcases eq_or_lt_of_le (bSymbolWeight_le b c) with hfull | hlt
  · have huniv : bSymbolSupport b c = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [card_bSymbolSupport, hfull, Fintype.card_fin]
    have hs : s = Set.univ := by simp [s, huniv]
    rw [finrank_shorten_eq (C := C) (s := s), hs]
    have hpi : (Submodule.pi (Set.univᶜ : Set (Fin n)) fun _ ↦ (⊥ : Submodule F F)) = ⊤ := by
      ext x
      simp
    rwa [hpi, inf_top_eq]
  · have hli := linearIndependent_leftCyclicShiftPow_of_bSymbolWeight_lt hc0 hlt
    let v : Fin b → ↥(shorten C s) := fun j ↦
      ⟨s.domRestrict (((cyclicShiftEquiv F n).symm ^ (j : ℕ)) c), mem_shorten.mpr
        ⟨((cyclicShiftEquiv F n).symm ^ (j : ℕ)) c,
          leftCyclicShift_pow_mem_of_isCyclicCode hC hcC (j : ℕ),
          fun i hi ↦ by
            by_contra hne
            exact hi (mem_bSymbolSupport_iff_leftCyclicShift.mpr ⟨j, hne⟩),
          fun _ ↦ rfl⟩⟩
    have hv : LinearIndependent F v := by
      rw [Fintype.linearIndependent_iff]
      intro a ha j
      have ha_ext : ∑ k : Fin b, a k • (((cyclicShiftEquiv F n).symm ^ (k : ℕ)) c) = 0 := by
        funext i
        by_cases hi : i ∈ s
        · have hsub := congrFun (congrArg Subtype.val ha) ⟨i, hi⟩
          simpa [v, s] using hsub
        · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hk0 : (((cyclicShiftEquiv F n).symm ^ (k : ℕ)) c) i = 0 := by
            by_contra hne
            exact hi (mem_bSymbolSupport_iff_leftCyclicShift.mpr ⟨k, hne⟩)
          simp [hk0]
      exact Fintype.linearIndependent_iff.mp hli a ha_ext j
    have hcard := hv.fintype_card_le_finrank
    rwa [Fintype.card_fin] at hcard

/-- If `C ≤ Fin n → F` is a cyclic code over a finite field `F` with `1 ≤ b ≤ Module.finrank F C`
and `c ∈ C \ {0}` attains the Griesmer bound `bSymbolWeight b c = griesmerBound q b (d_1(C))`, then
`shorten C (bSymbolSupport b c : Set (Fin n))` is a Griesmer code of dimension `b` and minimum
Hamming distance `d_1(C)`. -/
theorem isGriesmerCode_shorten_bSymbolSupport
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n b : ℕ} {C : LinearCode F (Fin n)}
    (hC : IsCyclicCode C) (hb1 : 1 ≤ b) (hbk : b ≤ Module.finrank F C) {c : Fin n → F}
    (hcC : c ∈ C) (hc0 : c ≠ 0)
    (hgb :
      bSymbolWeight b c = griesmerBound (Fintype.card F) b (C : Set (Fin n → F)).hammingMinDist) :
    Module.finrank F (shorten C (bSymbolSupport b c : Set (Fin n))) = b ∧
      (shorten C (bSymbolSupport b c : Set (Fin n)) :
        Set (↥(bSymbolSupport b c : Set (Fin n)) → F)).hammingMinDist =
          (C : Set (Fin n → F)).hammingMinDist ∧
      (shorten C (bSymbolSupport b c : Set (Fin n))).IsGriesmerCode := by
  have hCne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hbk; omega
  have hdim := finrank_shorten_bSymbolSupport_ge hC hbk hcC hc0
  have hcard_nat : Nat.card ↥(bSymbolSupport b c : Set (Fin n)) =
      griesmerBound (Fintype.card F) b (C : Set (Fin n → F)).hammingMinDist :=
    (((Nat.card_eq_fintype_card (α := ↥(bSymbolSupport b c : Set (Fin n)))).trans
      (Fintype.card_coe (bSymbolSupport b c))).trans (card_bSymbolSupport b c)).trans hgb
  convert LinearCode.isGriesmerCode_shorten_of_le_finrank
    (bSymbolSupport b c : Set (Fin n)) hb1 hCne hdim
    (Fintype.card_eq_nat_card.trans hcard_nat)

end CyclicBounds

/-! ### Binary and sharpness witnesses -/

section Witnesses

private lemma zmod_two_eq_zero_or_one_bsym (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma finrank_singleParityCheck_fin3 :
    Module.finrank (ZMod 2) (singleParityCheckCode (ZMod 2) (Fin 3)) = 2 := by
  let S : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v ↦ ∑ i : Fin 3, v i
      map_add' := fun u v ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun a u ↦ by simp [Finset.mul_sum] }
  have hker : singleParityCheckCode (ZMod 2) (Fin 3) = LinearMap.ker S := by
    ext v
    rw [mem_singleParityCheckCode, LinearMap.mem_ker]
    rfl
  have hsurj : LinearMap.range S = ⊤ := by
    rw [eq_top_iff]
    intro a _
    exact ⟨Pi.single 0 a, by simp [S, Fin.sum_univ_three]⟩
  have hrn := S.finrank_range_add_finrank_ker
  rw [hsurj, finrank_top, Module.finrank_self, ← hker, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hrn
  omega

/-- Positive `b`-symbol hierarchy witness: the cyclic binary `[3, 2, 2]_2` single-parity-check code
satisfies `d_1 = 2`, `d_2 = 3`, and `d_3 = 3`. -/
theorem bSymbolMinDist_singleParityCheckCode_zmod_two_fin_three :
    bSymbolMinDist 1 (singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) = 2 ∧
      bSymbolMinDist 2 (singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) = 3 ∧
      bSymbolMinDist 3 (singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) = 3 := by
  let C := singleParityCheckCode (ZMod 2) (Fin 3)
  have hdim : Module.finrank (ZMod 2) C = 2 := finrank_singleParityCheck_fin3
  have hCne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  have hCadd : C.toAddSubgroup ≠ ⊥ := fun h ↦ hCne (Submodule.toAddSubgroup_injective h)
  have hd1 : bSymbolMinDist 1 (C : Set (Fin 3 → ZMod 2)) = 2 := by
    rw [bSymbolMinDist_one_eq_hammingMinDist]
    let c₀ : Fin 3 → ZMod 2 := ![1, 1, 0]
    have hc₀ : c₀ ∈ C := by rw [mem_singleParityCheckCode]; decide
    refine le_antisymm ?_ ?_
    · exact le_trans (Set.hammingMinDist_le_hammingNorm C.zero_mem hc₀ (by decide))
        (le_of_eq (by decide))
    · rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hCadd]
      intro x hx hx0
      have hsum : x 0 + x 1 + x 2 = 0 := by
        simpa [Fin.sum_univ_three, add_assoc] using (mem_singleParityCheckCode _ _).mp hx
      rcases zmod_two_eq_zero_or_one_bsym (x 0) with h0 | h0 <;>
        rcases zmod_two_eq_zero_or_one_bsym (x 1) with h1 | h1 <;>
        rcases zmod_two_eq_zero_or_one_bsym (x 2) with h2 | h2
      · exact absurd (funext fun i ↦ by fin_cases i <;> assumption) hx0
      · simp [h0, h1, h2] at hsum
      · simp [h0, h1, h2] at hsum
      · exact le_of_eq (by
          have : x = ![0, 1, 1] := funext fun i ↦ by fin_cases i <;> assumption
          rw [this]; decide)
      · simp [h0, h1, h2] at hsum
      · exact le_of_eq (by
          have : x = ![1, 0, 1] := funext fun i ↦ by fin_cases i <;> assumption
          rw [this]; decide)
      · exact le_of_eq (by
          have : x = ![1, 1, 0] := funext fun i ↦ by fin_cases i <;> assumption
          rw [this]; decide)
      · rw [h0, h1, h2] at hsum
        exact absurd hsum (by decide)
  have hd2 : bSymbolMinDist 2 (C : Set (Fin 3 → ZMod 2)) = 3 := by
    have hlt : bSymbolMinDist 1 (C : Set (Fin 3 → ZMod 2)) <
        bSymbolMinDist 2 (C : Set (Fin 3 → ZMod 2)) :=
      bSymbolMinDist_lt_succ C (by rw [hdim])
    have hle := bSymbolMinDist_le_card 2 (C : Set (Fin 3 → ZMod 2))
    omega
  have hd3 : bSymbolMinDist 3 (C : Set (Fin 3 → ZMod 2)) = 3 :=
    bSymbolMinDist_eq_card_of_finrank_lt (isCyclicCode_singleParityCheckCode 3) hCne
      (by rw [hdim]; omega)
  exact ⟨hd1, hd2, hd3⟩

/-- Sharpness witness for cyclicity: the non-cyclic binary `[4, 1, 1]_2` code generated by
`(1, 0, 0, 0)` satisfies `Module.finrank (ZMod 2) C < 2` yet `bSymbolMinDist 2 = 2 ≠ 4`. -/
theorem not_bSymbolMinDist_eq_card_noncyclic_zmod_two_fin_four :
    ∃ C : LinearCode (ZMod 2) (Fin 4), C ≠ ⊥ ∧ Module.finrank (ZMod 2) C < 2 ∧
      bSymbolMinDist 2 (C : Set (Fin 4 → ZMod 2)) = 2 ∧
      bSymbolMinDist 2 (C : Set (Fin 4 → ZMod 2)) ≠ 4 := by
  let c₀ : Fin 4 → ZMod 2 := ![1, 0, 0, 0]
  let C : LinearCode (ZMod 2) (Fin 4) := Submodule.span (ZMod 2) {c₀}
  have hc₀0 : c₀ ≠ 0 := by decide
  have hCne : C ≠ ⊥ := fun hbot ↦ by
    have : c₀ ∈ (⊥ : Submodule (ZMod 2) (Fin 4 → ZMod 2)) :=
      hbot ▸ Submodule.subset_span (Set.mem_singleton c₀)
    exact hc₀0 (by simpa using this)
  have hdim : Module.finrank (ZMod 2) C = 1 := finrank_span_singleton hc₀0
  have hw2 : bSymbolWeight 2 c₀ = 2 := by
    rw [← card_bSymbolSupport]
    have hset : bSymbolSupport 2 c₀ = {0, 3} := by
      ext i
      rw [mem_bSymbolSupport_iff]
      fin_cases i <;> decide
    rw [hset]
    decide
  have hdist2 : bSymbolMinDist 2 (C : Set (Fin 4 → ZMod 2)) = 2 := by
    refine le_antisymm ?_ ?_
    · exact le_trans (bSymbolMinDist_le_bSymbolWeight C.zero_mem
        (Submodule.subset_span rfl) hc₀0) (le_of_eq hw2)
    · rw [le_bSymbolMinDist_iff_bSymbolWeight hCne]
      intro x hx hx0
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rcases zmod_two_eq_zero_or_one_bsym a with rfl | rfl
      · exact absurd (by simp) hx0
      · rw [one_smul, hw2]
  exact ⟨C, hCne, by rw [hdim]; omega, hdist2, by omega⟩

/-- Sharpness witness for linear independence in `sum_hammingNorm_span_leftCyclicShift_eq_iff`:
for `c = ![1, 1, 1] : Fin 3 → ZMod 2` and `b = 2`, summing `hammingNorm` over `V_2(c)` gives
`3 ≠ 6 = 2 ^ (2 - 1) * (2 - 1) * bSymbolWeight 2 c`. -/
theorem sum_hammingNorm_span_leftCyclicShift_dependent_ne :
    let c : Fin 3 → ZMod 2 := ![1, 1, 1]
    (∑ c' ∈ (Set.toFinite (Submodule.span (ZMod 2) (Set.range fun j : Fin 2 ↦
        ((cyclicShiftEquiv (ZMod 2) 3).symm ^ (j : ℕ)) c) :
        Set (Fin 3 → ZMod 2))).toFinset, hammingNorm c') = 3 ∧
      Fintype.card (ZMod 2) ^ (2 - 1) * (Fintype.card (ZMod 2) - 1) * bSymbolWeight 2 c = 6 := by
  intro c
  let V : Submodule (ZMod 2) (Fin 3 → ZMod 2) := Submodule.span (ZMod 2)
    (Set.range fun j : Fin 2 ↦ ((cyclicShiftEquiv (ZMod 2) 3).symm ^ (j : ℕ)) c)
  have hshift1 : (cyclicShiftEquiv (ZMod 2) 3).symm c = c := by
    ext i
    fin_cases i <;> decide
  have hV : V = Submodule.span (ZMod 2) {c} := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact Submodule.subset_span (Set.mem_singleton c)
      · simp [hshift1]
    · refine Submodule.span_le.mpr ?_
      rintro _ rfl
      exact Submodule.subset_span ⟨0, rfl⟩
  have hVfin : (Set.toFinite (V : Set (Fin 3 → ZMod 2))).toFinset = {0, c} := by
    ext x
    rw [Set.Finite.mem_toFinset, SetLike.mem_coe, hV, Submodule.mem_span_singleton,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      rcases zmod_two_eq_zero_or_one_bsym a with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  have hc0 : c ≠ 0 := by decide
  have hwt_sum : ∑ c' ∈ (Set.toFinite (V : Set (Fin 3 → ZMod 2))).toFinset, hammingNorm c' = 3 := by
    rw [hVfin, Finset.sum_pair hc0.symm, hammingNorm_zero, zero_add]
    decide
  have hnorm2 : bSymbolWeight 2 c = 3 := by
    rw [← card_bSymbolSupport]
    have hset : bSymbolSupport 2 c = Finset.univ := by
      ext i
      rw [mem_bSymbolSupport_iff]
      fin_cases i <;> decide
    rw [hset]
    decide
  refine ⟨hwt_sum, ?_⟩
  rw [ZMod.card, hnorm2]
  norm_num

end Witnesses

end InformationTheory
