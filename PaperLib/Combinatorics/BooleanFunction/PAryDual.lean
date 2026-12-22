module

public import PaperLib.Combinatorics.BooleanFunction.PAryBent

import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

/-!
# Dual-Bent Involution, Level-Set Parity, and Özbudak–Pelen $S_0, S_1$ Sums

This module develops the dual-bent involution, level-set fiber parity, Özbudak–Pelen $S_0/S_1$
character sums, and weakly regular dual closure for $p$-ary bent functions over odd primes $p$:

1. **Level-set fiber parity**:
   oddness of the $f^*(0)$-fiber (`BooleanFunction.odd_card_fiber_paryBentDual_zero`) and evenness
   of all other fibers (`BooleanFunction.even_card_fiber_of_ne_paryBentDual_zero`) for any $p$-ary
   bent function $f : V \to \mathrm{ZMod}\ p$.
2. **Dual-bent involution**:
   `BooleanFunction.paryBentDual_involutive` proving $f^{**}(-y) = f(y)$ for every dual-bent
   function $f$ on a symmetric nondegenerate bilinear space $(V, B)$.
3. **Özbudak–Pelen $S_0, S_1$ character sums and weakly regular dual closure**:
   exact evaluations `BooleanFunction.sum_paryBentPosSet_eq` ($S_0(f, y)$) and
   `BooleanFunction.sum_paryBentNegSet_eq` ($S_1(f, y)$) across $p^n \equiv 1, 3 \pmod 4$ and
   type $(+)/(-)$, weakly regular dual closure (`BooleanFunction.IsWeaklyRegularBent.dual`,
   `BooleanFunction.IsWeaklyRegularBent.paryBentDual_involutive`), unimodular constant
   characterization `BooleanFunction.isWeaklyRegularBent_iff_exists_unit_const`, and dual
   preservation of non-weak regularity `BooleanFunction.isNonWeaklyRegularBent_dual_iff`.

## Main declarations

- `BooleanFunction.odd_card_fiber_paryBentDual_zero`,
  `BooleanFunction.even_card_fiber_of_ne_paryBentDual_zero`: fiber parity of $p$-ary bent
  functions relative to $f^*(0)$.
- `BooleanFunction.sum_paryBentPosSet_add_negSet`, `BooleanFunction.sum_paryBentPosSet_sub_negSet`,
  `BooleanFunction.paryBentDual_involutive`: fundamental $S_0 \pm S_1$ identities and dual-bent
  involution $f^{**}(-y) = f(y)$.
- `BooleanFunction.sum_paryBentPosSet_eq`, `BooleanFunction.sum_paryBentNegSet_eq`,
  `BooleanFunction.IsWeaklyRegularBent.dual`, `BooleanFunction.IsWeaklyRegularBent.isPAryDualBent`,
  `BooleanFunction.IsWeaklyRegularBent.paryBentDual_involutive`,
  `BooleanFunction.isWeaklyRegularBent_iff_exists_unit_const`,
  `BooleanFunction.isNonWeaklyRegularBent_dual_iff`: Özbudak–Pelen $S_0/S_1$ evaluations and
  weakly regular / non-weakly regular duality.

## References

* Rumi Melih Pelen, *Three Weight Ternary Linear Codes from Non-Weakly Regular Bent Functions*,
  arXiv:2201.07113 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BooleanFunction

open Finset

/-! ### Dual-Bent Involution, Level-Set Parity, and Özbudak–Pelen $S_0, S_1$ Sums -/

section DualInvolutionAndParity

section CyclotomicParityHelpers

open NumberField

private lemma ringHom_eq_of_map_zeta {p : ℕ} [Fact p.Prime] [NeZero p]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)]
    {f g : CyclotomicField p ℚ →+* ℂ}
    (h : f (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)) =
      g (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ))) :
    ∀ x, f x = g x := by
  have hp : p.Prime := Fact.out
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
  have hirr : Irreducible (Polynomial.cyclotomic p ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hp.pos
  let f' : CyclotomicField p ℚ →ₐ[ℚ] ℂ :=
    { f with commutes' := fun q ↦ f.map_rat_algebraMap q }
  let g' : CyclotomicField p ℚ →ₐ[ℚ] ℂ :=
    { g with commutes' := fun q ↦ g.map_rat_algebraMap q }
  have heq :
      hζ.embeddingsEquivPrimitiveRoots ℂ hirr f' = hζ.embeddingsEquivPrimitiveRoots ℂ hirr g' := by
    ext
    exact h
  have hfg : f' = g' := (hζ.embeddingsEquivPrimitiveRoots ℂ hirr).injective heq
  intro x
  exact DFunLike.congr_fun hfg x

private noncomputable def cyclotomicEmbedC (p : ℕ) [Fact p.Prime] [NeZero p]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)] :
    CyclotomicField p ℚ →+* ℂ :=
  let hp : p.Prime := Fact.out
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
  let hirr : Irreducible (Polynomial.cyclotomic p ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hp.pos
  let hprimC : IsPrimitiveRoot (pRootOfUnity p) p := isPrimitiveRoot_pRootOfUnity p hp.ne_zero
  ((hζ.embeddingsEquivPrimitiveRoots ℂ hirr).symm
    ⟨pRootOfUnity p, (mem_primitiveRoots hp.pos).mpr hprimC⟩).toRingHom

private lemma cyclotomicEmbedC_zeta (p : ℕ) [Fact p.Prime] [NeZero p]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)] :
    cyclotomicEmbedC p (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)) =
      pRootOfUnity p := by
  have hp : p.Prime := Fact.out
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
  have hirr : Irreducible (Polynomial.cyclotomic p ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hp.pos
  have hprimC : IsPrimitiveRoot (pRootOfUnity p) p := isPrimitiveRoot_pRootOfUnity p hp.ne_zero
  have h1 := hζ.embeddingsEquivPrimitiveRoots_apply_coe ℂ hirr
    ((hζ.embeddingsEquivPrimitiveRoots ℂ hirr).symm
      ⟨pRootOfUnity p, (mem_primitiveRoots hp.pos).mpr hprimC⟩)
  rw [Equiv.apply_symm_apply] at h1
  exact h1.symm

private noncomputable def cyclotomicEvalC (p : ℕ) [Fact p.Prime] [NeZero p]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)] :
    𝓞 (CyclotomicField p ℚ) →+* ℂ :=
  (cyclotomicEmbedC p).comp (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ))

private lemma cyclotomicEvalC_injective (p : ℕ) [Fact p.Prime] [NeZero p]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)] :
    Function.Injective (cyclotomicEvalC p) :=
  (cyclotomicEmbedC p).injective.comp
    (FaithfulSMul.algebraMap_injective (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ))

private lemma cyclotomicEvalC_zeta (p : ℕ) [Fact p.Prime] [NeZero p]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)] :
    cyclotomicEvalC p (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger =
      pRootOfUnity p :=
  cyclotomicEmbedC_zeta p

private lemma cyclotomicEvalC_zeta_pow (p : ℕ) [Fact p.Prime] [NeZero p]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)] (a : ZMod p) :
    cyclotomicEvalC p
      ((IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger ^ a.val) =
      pRootOfUnityZMod p a := by
  rw [map_pow, cyclotomicEvalC_zeta p, pRootOfUnityZMod_def]

private lemma not_two_dvd_zeta_pow_add_or_sub_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {d : ZMod p} (hd : d ≠ 0) (s : Bool)
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)] :
    ¬ ((2 : 𝓞 (CyclotomicField p ℚ)) ∣
      ((IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger ^ d.val +
        if s then 1 else -1)) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2
  let K := CyclotomicField p ℚ
  have : IsCyclotomicExtension {p} ℚ K := inferInstanceAs (IsCyclotomicExtension {p} ℚ _)
  let ζ : K := IsCyclotomicExtension.zeta p ℚ K
  have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p ℚ K
  let ζ₀ : 𝓞 K := hζ.toInteger
  let pb : PowerBasis ℤ (𝓞 K) := hζ.integralPowerBasis
  have hpb_dim : pb.dim = p - 1 := by
    rw [IsPrimitiveRoot.integralPowerBasis_dim, Nat.totient_prime hp]
  have hpb_gen : pb.gen = ζ₀ := hζ.integralPowerBasis_gen
  have hd_pos : 0 < d.val := Nat.pos_of_ne_zero fun h0 ↦ hd ((ZMod.val_eq_zero d).mp h0)
  have hd_lt : d.val < p := ZMod.val_lt d
  rintro ⟨q, hq⟩
  by_cases hd_lt_pred : d.val < p - 1
  · let idx : Fin pb.dim := ⟨d.val, by omega⟩
    let idx0 : Fin pb.dim := ⟨0, by omega⟩
    have hidx_ne : idx ≠ idx0 := by
      intro h
      have hv : idx.val = idx0.val := congrArg Fin.val h
      change d.val = 0 at hv
      omega
    have hbasis_d : ζ₀ ^ d.val = pb.basis idx := by
      rw [pb.basis_eq_pow, hpb_gen]
    have hbasis_0 : (1 : 𝓞 K) = pb.basis idx0 := by
      rw [pb.basis_eq_pow, hpb_gen, pow_zero]
    have hrepr := congrArg (fun x ↦ pb.basis.repr x idx) hq
    have hlhs : pb.basis.repr (ζ₀ ^ d.val + if s then 1 else -1) idx = 1 := by
      rw [hbasis_d, hbasis_0]
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg, map_sub,
          pb.basis.repr_self, sub_apply, Finsupp.single_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hidx_ne), sub_zero]
      · simp only [↓reduceIte, map_add, pb.basis.repr_self, add_apply,
          Finsupp.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hidx_ne), add_zero]
    have hrhs : pb.basis.repr (2 * q) idx = 2 * pb.basis.repr q idx := by
      rw [show (2 : 𝓞 K) * q = (2 : ℤ) • q by norm_num, map_zsmul, smul_apply, smul_eq_mul]
    rw [hlhs, hrhs] at hrepr
    omega
  · have hd_eq : d.val = p - 1 := by omega
    let evalC : 𝓞 K →+* ℂ := cyclotomicEvalC p
    have hevalC_inj : Function.Injective evalC := cyclotomicEvalC_injective p
    have hsum_zero : ∑ k ∈ Finset.range p, ζ₀ ^ k = 0 := by
      apply hevalC_inj
      rw [map_sum, map_zero]
      have hbij : (∑ k ∈ Finset.range p, evalC (ζ₀ ^ k)) = ∑ a : ZMod p, pRootOfUnityZMod p a := by
        refine Finset.sum_bij (fun k _ ↦ (k : ZMod p)) (fun _ _ ↦ Finset.mem_univ _)
          (fun k₁ hk₁ k₂ hk₂ h ↦ ?_) (fun a _ ↦ ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), by
            simp⟩) (fun k hk ↦ ?_)
        · rw [Finset.mem_range] at hk₁ hk₂
          have hv := congrArg ZMod.val h
          rwa [ZMod.val_natCast_of_lt hk₁, ZMod.val_natCast_of_lt hk₂] at hv
        · rw [Finset.mem_range] at hk
          rw [map_pow]
          have hζ₀_eval : evalC ζ₀ = pRootOfUnity p := cyclotomicEvalC_zeta p
          rw [hζ₀_eval, pRootOfUnityZMod_def, ZMod.val_natCast_of_lt hk]
      rw [hbij, sum_pRootOfUnityZMod p hp.one_lt]
    have hsplit : ∑ k ∈ Finset.range p, ζ₀ ^ k =
        (∑ k ∈ Finset.range (p - 1), ζ₀ ^ k) + ζ₀ ^ (p - 1) := by
      conv_lhs => arg 1; rw [← Nat.sub_add_cancel hp.pos]
      rw [Finset.sum_range_succ]
    have hpred : ζ₀ ^ (p - 1) = - ∑ k ∈ Finset.range (p - 1), ζ₀ ^ k :=
      eq_neg_of_add_eq_zero_right (hsplit.symm.trans hsum_zero)
    have hsum_basis :
        (∑ k ∈ Finset.range (p - 1), ζ₀ ^ k) = ∑ i : Fin pb.dim, pb.basis i := by
      rw [← hpb_dim, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pb.basis_eq_pow, hpb_gen]
    obtain ⟨r, hr⟩ := hodd
    have hp3 : 3 ≤ p := by omega
    let idx1 : Fin pb.dim := ⟨1, by omega⟩
    let idx0 : Fin pb.dim := ⟨0, by omega⟩
    have hidx_ne : idx1 ≠ idx0 := by
      intro h
      have hv : idx1.val = idx0.val := congrArg Fin.val h
      change 1 = 0 at hv
      omega
    have hbasis_0 : (1 : 𝓞 K) = pb.basis idx0 := by
      rw [pb.basis_eq_pow, hpb_gen, pow_zero]
    have hrepr := congrArg (fun x ↦ pb.basis.repr x idx1) hq
    have hlhs : pb.basis.repr (ζ₀ ^ d.val + if s then 1 else -1) idx1 = -1 := by
      rw [hd_eq, hpred, hsum_basis]
      have hsum_repr : pb.basis.repr (∑ i : Fin pb.dim, pb.basis i) idx1 = 1 := by
        rw [← pb.basis.coord_apply, map_sum]
        simp only [pb.basis.coord_apply, pb.basis.repr_self, Finsupp.single_apply,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg, hbasis_0, map_sub, map_neg,
          sub_apply, neg_apply, hsum_repr, pb.basis.repr_self,
          Finsupp.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hidx_ne), sub_zero]
      · simp only [↓reduceIte, hbasis_0, map_add, map_neg, add_apply, neg_apply,
          hsum_repr, pb.basis.repr_self, Finsupp.single_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hidx_ne), add_zero]
    have hrhs : pb.basis.repr (2 * q) idx1 = 2 * pb.basis.repr q idx1 := by
      rw [show (2 : 𝓞 K) * q = (2 : ℤ) • q by norm_num, map_zsmul, smul_apply, smul_eq_mul]
    rw [hlhs, hrhs] at hrepr
    omega

private lemma fiber_card_parity_aux {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} (hf : IsPAryBent B f) (d : ZMod p) :
    (d = 0 → Odd (Nat.card {x : V // f x = paryBentDual B f 0 + d})) ∧
      (d ≠ 0 → Even (Nat.card {x : V // f x = paryBentDual B f 0 + d})) := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2
  let K := CyclotomicField p ℚ
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have : IsCyclotomicExtension {p} ℚ K := this
  let ζ : K := IsCyclotomicExtension.zeta p ℚ K
  have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p ℚ K
  let ζ₀ : 𝓞 K := hζ.toInteger
  let evalC : 𝓞 K →+* ℂ := cyclotomicEvalC p
  have hevalC_inj : Function.Injective evalC := cyclotomicEvalC_injective p
  have hevalC_ζ₀ : evalC ζ₀ = pRootOfUnity p := cyclotomicEvalC_zeta p
  have hevalC_pow (a : ZMod p) : evalC (ζ₀ ^ a.val) = pRootOfUnityZMod p a :=
    cyclotomicEvalC_zeta_pow p a
  let n := Module.finrank (ZMod p) V
  let c₀ : ZMod p := paryBentDual B f 0
  let s₀ : Bool := paryBentSign B f 0
  let G : 𝓞 K := ∑ a : ZMod p, (legendreSym p a.val : 𝓞 K) * ζ₀ ^ a.val
  have hevalC_G :
      evalC G = if p % 4 = 1 then (Real.sqrt p : ℂ) else Complex.I * Real.sqrt p := by
    rw [map_sum, ← sum_legendreSym_mul_pRootOfUnityZMod hp2]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, map_intCast, hevalC_pow a]
  have hsum_zeta : ∑ a : ZMod p, ζ₀ ^ a.val = 0 := by
    apply hevalC_inj
    rw [map_sum, map_zero]
    simp_rw [hevalC_pow]
    exact sum_pRootOfUnityZMod p hp.one_lt
  have hG_mod2 : ∃ q : 𝓞 K, G = -1 + 2 * q := by
    have hdiff :
        G + 1 = ∑ a : ZMod p,
          ((legendreSym p a.val : 𝓞 K) + (if a = 0 then (1 : 𝓞 K) else 0) + 1) * ζ₀ ^ a.val := by
      have h1 : (1 : 𝓞 K) = ∑ a : ZMod p, (if a = 0 then (1 : 𝓞 K) else 0) * ζ₀ ^ a.val := by
        simp
      calc G + 1
        _ = G + 1 + ∑ a : ZMod p, ζ₀ ^ a.val := by rw [hsum_zeta, add_zero]
        _ = ∑ a : ZMod p,
              ((legendreSym p a.val : 𝓞 K) * ζ₀ ^ a.val +
                (if a = 0 then (1 : 𝓞 K) else 0) * ζ₀ ^ a.val + ζ₀ ^ a.val) := by
          conv_lhs => arg 1; rw [h1]
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        _ = ∑ a : ZMod p,
              ((legendreSym p a.val : 𝓞 K) + (if a = 0 then (1 : 𝓞 K) else 0) + 1) *
                ζ₀ ^ a.val := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          ring
    have hcoeff : ∀ a : ZMod p,
        ∃ k : ℤ, legendreSym p a.val + (if a = 0 then (1 : ℤ) else 0) + 1 = 2 * k := by
      intro a
      by_cases ha : a = 0
      · rw [ha]
        exact ⟨1, by simp⟩
      · have ha_z : ((a.val : ℤ) : ZMod p) ≠ 0 := by
          rw [Int.cast_natCast, ZMod.natCast_zmod_val]
          exact ha
        rcases legendreSym.eq_one_or_neg_one p ha_z with h1 | hneg
        · exact ⟨1, by split_ifs; rw [h1]; norm_num⟩
        · exact ⟨0, by split_ifs; rw [hneg]; norm_num⟩
    choose k hk using hcoeff
    refine ⟨∑ a : ZMod p, (k a : 𝓞 K) * ζ₀ ^ a.val, ?_⟩
    have hsum_k :
        G + 1 = 2 * ∑ a : ZMod p, (k a : 𝓞 K) * ζ₀ ^ a.val := by
      rw [hdiff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hcast :
          ((legendreSym p a.val : 𝓞 K) + (if a = 0 then (1 : 𝓞 K) else 0) + 1) =
            2 * (k a : 𝓞 K) := by
        have hka : ((legendreSym p a.val + (if a = 0 then (1 : ℤ) else 0) + 1 : ℤ) : 𝓞 K) =
            ((2 * k a : ℤ) : 𝓞 K) := congrArg Int.cast (hk a)
        push_cast at hka
        exact hka
      rw [hcast, mul_assoc]
    linear_combination hsum_k
  have hksw0 := paryWalshTransform_eq_ksw hp2 hf 0
  have hGn_eval :
      evalC (G ^ n) =
        (-1 : ℂ) ^ (((p - 1) / 2) * (n / 2)) * kswBaseFactor p n *
          Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) := by
    rw [map_pow, hevalC_G]
    obtain ⟨r, hr⟩ := hodd
    have hsplit :
        (if p % 4 = 1 then (Real.sqrt p : ℂ) else Complex.I * Real.sqrt p) =
          (Complex.I ^ ((p - 1) / 2 % 2)) * (Real.sqrt p : ℂ) := by
      by_cases hmod4 : p % 4 = 1
      · have hev : (p - 1) / 2 % 2 = 0 := by omega
        simp [hmod4, hev]
      · have hodd2 : (p - 1) / 2 % 2 = 1 := by omega
        simp [hmod4, hodd2]
    have hmod_p : p % 2 = 1 := by omega
    rw [hsplit, mul_pow, I_pow_pred_div_two_mod_two_pow hmod_p n]
    congr 1
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast (Real.sqrt p) n,
      Real.sqrt_eq_rpow (p : ℝ), ← Real.rpow_mul (Nat.cast_nonneg p)]
    congr 2
    ring
  let bFlip : Bool := decide (Even (((p - 1) / 2) * (n / 2)))
  have hbFlip :
      (-1 : ℂ) ^ (((p - 1) / 2) * (n / 2)) = if bFlip then 1 else -1 := by
    dsimp only [bFlip]
    by_cases hev : Even (((p - 1) / 2) * (n / 2))
    · simp [hev, hev.neg_one_pow]
    · simp [hev, (Nat.not_even_iff_odd.mp hev).neg_one_pow]
  let ε : 𝓞 K := if (s₀ == bFlip) then 1 else -1
  have hOK_eq :
      (∑ x : V, ζ₀ ^ (f x).val) = ε * G ^ n * ζ₀ ^ c₀.val := by
    apply hevalC_inj
    rw [map_sum]
    have hlhs : (∑ x : V, evalC (ζ₀ ^ (f x).val)) = paryWalshTransform B f 0 := by
      rw [paryWalshTransform_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hevalC_pow, map_zero, LinearMap.zero_apply, sub_zero]
    rw [hlhs, hksw0, map_mul, map_mul, hGn_eval, hbFlip, hevalC_pow]
    have hε : evalC ε = if (s₀ == bFlip) then (1 : ℂ) else -1 := by
      dsimp only [ε]
      cases s₀ <;> cases bFlip <;> simp
    have hs_mul :
        (if s₀ then (1 : ℂ) else -1) =
          (if (s₀ == bFlip) then (1 : ℂ) else -1) * (if bFlip then 1 else -1) := by
      cases s₀ <;> cases bFlip <;> norm_num
    rw [hε, hs_mul]
    ring
  have hζ_shift : ζ₀ ^ c₀.val * ζ₀ ^ (-c₀).val = 1 := by
    apply hevalC_inj
    rw [map_mul, map_one, hevalC_pow, hevalC_pow, ← pRootOfUnityZMod_add, add_neg_cancel,
      pRootOfUnityZMod_zero]
  have hshifted :
      (∑ a : ZMod p, (#{x : V | f x - c₀ = a} : 𝓞 K) * ζ₀ ^ a.val) = ε * G ^ n := by
    have h1 :
        (∑ x : V, ζ₀ ^ (f x).val) * ζ₀ ^ (-c₀).val =
          ∑ a : ZMod p, (#{x : V | f x - c₀ = a} : 𝓞 K) * ζ₀ ^ a.val := by
      rw [Finset.sum_mul]
      have hterm :
          (∑ x : V, ζ₀ ^ (f x).val * ζ₀ ^ (-c₀).val) =
            ∑ x : V, ζ₀ ^ (f x - c₀).val := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        apply hevalC_inj
        rw [map_mul, hevalC_pow, hevalC_pow, hevalC_pow, ← pRootOfUnityZMod_add, sub_eq_add_neg]
      rw [hterm]
      have hfib :
          (∑ x : V, ζ₀ ^ (f x - c₀).val) =
            ∑ a : ZMod p, ∑ _x ∈ Finset.univ.filter (fun x : V ↦ f x - c₀ = a), ζ₀ ^ a.val := by
        rw [← Finset.sum_fiberwise Finset.univ (fun x : V ↦ f x - c₀) (fun x ↦ ζ₀ ^ (f x - c₀).val)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [(Finset.mem_filter.mp hx).2]
      rw [hfib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [← h1, hOK_eq, mul_assoc (ε * G ^ n), hζ_shift, mul_one]
  obtain ⟨Y', hY'⟩ : ∃ Y' : 𝓞 K, ε * G ^ n = 1 + 2 * Y' := by
    obtain ⟨q, hq⟩ := hG_mod2
    have hGn_mod : ∃ Y : 𝓞 K, G ^ n = (-1 : 𝓞 K) ^ n + 2 * Y := by
      induction n with
      | zero => exact ⟨0, by simp⟩
      | succ m ih =>
        obtain ⟨Ym, hYm⟩ := ih
        refine ⟨(-1 : 𝓞 K) ^ m * q + (-1 : 𝓞 K) * Ym + 2 * Ym * q, ?_⟩
        rw [pow_succ, hYm, hq]
        ring
    obtain ⟨Y, hY⟩ := hGn_mod
    have hsign : ε * (-1 : 𝓞 K) ^ n = 1 ∨ ε * (-1 : 𝓞 K) ^ n = -1 := by
      dsimp only [ε]
      rcases Nat.even_or_odd n with hev | hodd_n
      · rw [hev.neg_one_pow, mul_one]
        cases s₀ <;> cases bFlip <;> simp
      · rw [hodd_n.neg_one_pow, mul_neg_one]
        cases s₀ <;> cases bFlip <;> simp
    rcases hsign with hs1 | hsneg
    · refine ⟨ε * Y, ?_⟩
      rw [hY, mul_add, hs1]
      ring
    · refine ⟨ε * Y - 1, ?_⟩
      rw [hY, mul_add, hsneg]
      ring
  let pb : PowerBasis ℤ (𝓞 K) := hζ.integralPowerBasis
  have hpb_dim : pb.dim = p - 1 := by
    rw [IsPrimitiveRoot.integralPowerBasis_dim, Nat.totient_prime hp]
  have hpb_gen : pb.gen = ζ₀ := hζ.integralPowerBasis_gen
  let M : ℕ → ℕ := fun k ↦ #{x : V | f x - c₀ = (k : ZMod p)}
  have hsum_range : ∑ k ∈ Finset.range p, ζ₀ ^ k = 0 := by
    rw [← hsum_zeta]
    refine Finset.sum_bij (fun k _ ↦ (k : ZMod p)) (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ h ↦ ?_) (fun a _ ↦ ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), by
        simp⟩) (fun k hk ↦ ?_)
    · rw [Finset.mem_range] at hk₁ hk₂
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt hk₁, ZMod.val_natCast_of_lt hk₂] at hv
    · rw [Finset.mem_range] at hk
      rw [ZMod.val_natCast_of_lt hk]
  have hpred : ζ₀ ^ (p - 1) = - ∑ k ∈ Finset.range (p - 1), ζ₀ ^ k := by
    have hsplit : ∑ k ∈ Finset.range p, ζ₀ ^ k =
        (∑ k ∈ Finset.range (p - 1), ζ₀ ^ k) + ζ₀ ^ (p - 1) := by
      conv_lhs => arg 1; rw [← Nat.sub_add_cancel hp.pos]
      rw [Finset.sum_range_succ]
    exact eq_neg_of_add_eq_zero_right (hsplit.symm.trans hsum_range)
  have hsum_M :
      (∑ a : ZMod p, (#{x : V | f x - c₀ = a} : 𝓞 K) * ζ₀ ^ a.val) =
        ∑ i : Fin pb.dim, ((M (i : ℕ) : ℤ) - (M (p - 1) : ℤ)) • pb.basis i := by
    have hbij :
        (∑ a : ZMod p, (#{x : V | f x - c₀ = a} : 𝓞 K) * ζ₀ ^ a.val) =
          ∑ k ∈ Finset.range p, (M k : 𝓞 K) * ζ₀ ^ k := by
      refine Finset.sum_bij (fun a _ ↦ a.val) (fun a _ ↦ Finset.mem_range.mpr (ZMod.val_lt a))
        (fun a₁ _ a₂ _ h ↦ ZMod.val_injective p h)
        (fun k hk ↦ ⟨(k : ZMod p), Finset.mem_univ _,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
        (fun a _ ↦ by simp [M])
    rw [hbij]
    conv_lhs => arg 1; rw [← Nat.sub_add_cancel hp.pos]
    rw [Finset.sum_range_succ, hpred, mul_neg, Finset.mul_sum, ← sub_eq_add_neg,
      ← Finset.sum_sub_distrib, ← hpb_dim, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pb.basis_eq_pow, hpb_gen]
    simp only [zsmul_eq_mul, Int.cast_sub, Int.cast_natCast]
    ring
  rw [hshifted, hY'] at hsum_M
  have hp2_le : 2 ≤ p := hp.two_le
  let idx0 : Fin pb.dim := ⟨0, by omega⟩
  have hbasis_0 : (1 : 𝓞 K) = pb.basis idx0 := by
    rw [pb.basis_eq_pow, hpb_gen, pow_zero]
  have hcoord (i : Fin pb.dim) :
      (M (i : ℕ) : ℤ) - (M (p - 1) : ℤ) =
        (if i = idx0 then 1 else 0) + 2 * pb.basis.repr Y' i := by
    have hrepr := congrArg (fun x ↦ pb.basis.repr x i) hsum_M
    have hlhs :
        pb.basis.repr (∑ j : Fin pb.dim, ((M (j : ℕ) : ℤ) - (M (p - 1) : ℤ)) • pb.basis j) i =
          (M (i : ℕ) : ℤ) - (M (p - 1) : ℤ) := by
      rw [← pb.basis.coord_apply, map_sum]
      simp only [map_zsmul, pb.basis.coord_apply, pb.basis.repr_self, smul_apply,
        smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    have hrhs : pb.basis.repr (1 + 2 * Y') i =
        (if i = idx0 then 1 else 0) + 2 * pb.basis.repr Y' i := by
      rw [hbasis_0, show (2 : 𝓞 K) * Y' = (2 : ℤ) • Y' by norm_num, map_add, map_zsmul,
        pb.basis.repr_self, add_apply, smul_apply, smul_eq_mul,
        Finsupp.single_apply]
    linarith
  have htotal : (∑ k ∈ Finset.range p, M k) = p ^ n := by
    have hbij : (∑ k ∈ Finset.range p, M k) = ∑ a : ZMod p, #{x : V | f x - c₀ = a} := by
      refine Finset.sum_bij (fun k _ ↦ (k : ZMod p)) (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ h ↦ ?_) (fun a _ ↦ ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), by
          simp⟩) (fun k _ ↦ rfl)
      rw [Finset.mem_range] at hk₁ hk₂
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt hk₁, ZMod.val_natCast_of_lt hk₂] at hv
    rw [hbij, ← card_eq_pow_finrank]
    simpa using (Finset.card_eq_sum_card_fiberwise (f := fun x : V ↦ f x - c₀)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
  have hsum_Z :
      (∑ i : Fin pb.dim, ((M (i : ℕ) : ℤ) - (M (p - 1) : ℤ))) + (p : ℤ) * (M (p - 1) : ℤ) =
        ((p ^ n : ℕ) : ℤ) := by
    have hsplit : (∑ k ∈ Finset.range p, M k) =
        (∑ k ∈ Finset.range (p - 1), M k) + M (p - 1) := by
      conv_lhs => arg 1; rw [← Nat.sub_add_cancel hp.pos]
      rw [Finset.sum_range_succ]
    have hcast :
        ((∑ k ∈ Finset.range (p - 1), M k) + M (p - 1) : ℤ) =
          (∑ i : Fin pb.dim, ((M (i : ℕ) : ℤ) - (M (p - 1) : ℤ))) + (p : ℤ) * (M (p - 1) : ℤ) := by
      rw [← hpb_dim, ← Fin.sum_univ_eq_sum_range, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, hpb_dim, nsmul_eq_mul]
      have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Nat.cast_sub hp.pos
      rw [hp1]
      push_cast
      ring
    have htotZ :
        ((∑ k ∈ Finset.range (p - 1), M k : ℕ) : ℤ) + (M (p - 1) : ℤ) =
          ((p ^ n : ℕ) : ℤ) := by
      exact_mod_cast (hsplit.symm.trans htotal)
    linarith
  have hsum_coords :
      (∑ i : Fin pb.dim, ((M (i : ℕ) : ℤ) - (M (p - 1) : ℤ))) =
        1 + 2 * ∑ i : Fin pb.dim, pb.basis.repr Y' i := by
    simp [hcoord, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_coords] at hsum_Z
  have hpn_odd : Odd (p ^ n) := hodd.pow
  obtain ⟨rp, hrp⟩ := hodd
  obtain ⟨rpn, hrpn⟩ := hpn_odd
  have hMp1_even : Even (M (p - 1)) := by
    have hrpZ : (p : ℤ) = 2 * rp + 1 := by exact_mod_cast hrp
    have hrpnZ : ((p ^ n : ℕ) : ℤ) = 2 * rpn + 1 := by exact_mod_cast hrpn
    rw [hrpZ, hrpnZ] at hsum_Z
    have hM_eq : (M (p - 1) : ℤ) =
        2 * ((rpn : ℤ) - (∑ i : Fin pb.dim, pb.basis.repr Y' i) - (rp : ℤ) * M (p - 1)) := by
      linear_combination hsum_Z
    rw [Nat.even_iff]
    omega
  have hcard_eq : Nat.card {x : V // f x = c₀ + d} = M d.val := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    dsimp only [M]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.natCast_zmod_val]
    rw [sub_eq_iff_eq_add', eq_comm]
  rw [hcard_eq]
  refine ⟨fun hd0 ↦ ?_, fun hd_ne ↦ ?_⟩
  · rw [hd0, ZMod.val_zero]
    have hc0 := hcoord idx0
    simp only [idx0, ↓reduceIte] at hc0
    obtain ⟨k1, hk1⟩ := hMp1_even
    rw [Nat.odd_iff]
    omega
  · have hd_pos : 0 < d.val := Nat.pos_of_ne_zero fun h0 ↦ hd_ne ((ZMod.val_eq_zero d).mp h0)
    have hd_lt : d.val < p := ZMod.val_lt d
    by_cases hd_pred : d.val = p - 1
    · rwa [hd_pred]
    · let idx : Fin pb.dim := ⟨d.val, by omega⟩
      have hidx_ne : idx ≠ idx0 := by
        intro h
        have hv : idx.val = idx0.val := congrArg Fin.val h
        change d.val = 0 at hv
        omega
      have hcd := hcoord idx
      dsimp only [idx] at hcd
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hidx_ne), zero_add] at hcd
      obtain ⟨k1, hk1⟩ := hMp1_even
      have hk1Z : (M (p - 1) : ℤ) = k1 + k1 := by exact_mod_cast hk1
      rw [Nat.even_iff]
      exact_mod_cast (by omega : (M d.val : ℤ) % 2 = 0)

end CyclotomicParityHelpers

/-- **Level-set parity (zero-dual fiber)**: for an odd prime $p$ and any $p$-ary bent function
$f : V \to \mathrm{ZMod}\ p$, the fiber $\{x \in V \mid f(x) = f^*(0)\}$ has **odd** cardinality. -/
theorem odd_card_fiber_paryBentDual_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} (hf : IsPAryBent B f) :
    Odd (Nat.card {x : V // f x = paryBentDual B f 0}) := by
  simpa using (fiber_card_parity_aux hp2 hf 0).1 rfl

/-- **Level-set parity (nonzero-dual fibers)**: for an odd prime $p$ and any $p$-ary bent function
$f : V \to \mathrm{ZMod}\ p$, every fiber $\{x \in V \mid f(x) = c\}$ with $c \ne f^*(0)$ has
**even** cardinality. -/
theorem even_card_fiber_of_ne_paryBentDual_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} (hf : IsPAryBent B f) {c : ZMod p}
    (hc : c ≠ paryBentDual B f 0) :
    Even (Nat.card {x : V // f x = c}) := by
  simpa [add_sub_cancel] using (fiber_card_parity_aux hp2 hf (c - paryBentDual B f 0)).2
    (sub_ne_zero.mpr hc)

/-- Fundamental $S_0 + S_1$ identity: for a symmetric bilinear form $B$, the sum of $S_0(f, y)$
and $S_1(f, y)$ equals $W_{f^*}(-y)$. -/
lemma sum_paryBentPosSet_add_negSet {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V] {B : LinearMap.BilinForm (ZMod p) V} (hB_symm : B.IsSymm) (f : V → ZMod p)
    (y : V) :
    (∑ α ∈ (paryBentPosSet B f).toFinset, pRootOfUnityZMod p (paryBentDual B f α + B α y)) +
      (∑ α ∈ (paryBentNegSet B f).toFinset, pRootOfUnityZMod p (paryBentDual B f α + B α y)) =
        paryWalshTransform B (paryBentDual B f) (-y) := by
  classical
  have hunion : (paryBentPosSet B f).toFinset ∪ (paryBentNegSet B f).toFinset = Finset.univ := by
    ext α
    simp [Set.mem_toFinset]
  have hdisj : Disjoint (paryBentPosSet B f).toFinset (paryBentNegSet B f).toFinset := by
    rw [Finset.disjoint_left]
    intro α h1 h2
    rw [Set.mem_toFinset] at h1 h2
    exact Set.disjoint_left.mp (disjoint_paryBentPosSet_negSet B f) h1 h2
  rw [← Finset.sum_union hdisj, hunion, paryWalshTransform_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_neg, LinearMap.neg_apply, sub_neg_eq_add, hB_symm.eq α y]

/-- Fundamental $S_0 - S_1$ identity: for any $p$-ary bent function $f$ on a symmetric
nondegenerate space $(V, B)$,
$S_0(f, y) - S_1(f, y) = \epsilon_{p, n}^{-1} p^{n/2} \zeta_p^{f(y)}$. -/
lemma sum_paryBentPosSet_sub_negSet {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate)
    {f : V → ZMod p} (hf : IsPAryBent B f) (y : V) :
    (∑ α ∈ (paryBentPosSet B f).toFinset, pRootOfUnityZMod p (paryBentDual B f α + B α y)) -
      (∑ α ∈ (paryBentNegSet B f).toFinset, pRootOfUnityZMod p (paryBentDual B f α + B α y)) =
        (kswBaseFactor p (Module.finrank (ZMod p) V))⁻¹ *
          Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
          pRootOfUnityZMod p (f y) := by
  classical
  have hp : p.Prime := Fact.out
  let n := Module.finrank (ZMod p) V
  have hdisj : Disjoint (paryBentPosSet B f).toFinset (paryBentNegSet B f).toFinset := by
    rw [Finset.disjoint_left]
    intro α h1 h2
    rw [Set.mem_toFinset] at h1 h2
    exact Set.disjoint_left.mp (disjoint_paryBentPosSet_negSet B f) h1 h2
  have hunion : (paryBentPosSet B f).toFinset ∪ (paryBentNegSet B f).toFinset = Finset.univ := by
    ext α
    simp [Set.mem_toFinset]
  have hdiff :
      (∑ α ∈ (paryBentPosSet B f).toFinset, pRootOfUnityZMod p (paryBentDual B f α + B α y)) -
        (∑ α ∈ (paryBentNegSet B f).toFinset, pRootOfUnityZMod p (paryBentDual B f α + B α y)) =
        ∑ α : V,
          (if paryBentSign B f α then (1 : ℂ) else -1) *
            pRootOfUnityZMod p (paryBentDual B f α + B α y) := by
    rw [← hunion, Finset.sum_union hdisj]
    have hpos :
        (∑ α ∈ (paryBentPosSet B f).toFinset,
            (if paryBentSign B f α then (1 : ℂ) else -1) *
              pRootOfUnityZMod p (paryBentDual B f α + B α y)) =
          ∑ α ∈ (paryBentPosSet B f).toFinset,
            pRootOfUnityZMod p (paryBentDual B f α + B α y) := by
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [Set.mem_toFinset, mem_paryBentPosSet_iff] at hα
      simp [hα]
    have hneg :
        (∑ α ∈ (paryBentNegSet B f).toFinset,
            (if paryBentSign B f α then (1 : ℂ) else -1) *
              pRootOfUnityZMod p (paryBentDual B f α + B α y)) =
          - ∑ α ∈ (paryBentNegSet B f).toFinset,
              pRootOfUnityZMod p (paryBentDual B f α + B α y) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [Set.mem_toFinset, mem_paryBentNegSet_iff] at hα
      simp [hα]
    rw [hpos, hneg, sub_eq_add_neg]
  have hinv := sum_pRootOfUnityZMod_mul_paryWalshTransform hB_symm hB_nd f y
  have hcard : (Fintype.card V : ℂ) =
      Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) * Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) := by
    have hr : (p : ℝ) ^ n = ((p : ℝ) ^ ((n : ℝ) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ ((n : ℝ) / 2)) 2,
        ← Real.rpow_mul (Nat.cast_nonneg p)]
      have hexp : (n : ℝ) / 2 * (2 : ℕ) = (n : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
    rw [card_eq_pow_finrank (p := p), Nat.cast_pow, ← Complex.ofReal_natCast,
      ← Complex.ofReal_pow, show (p : ℝ) ^ Module.finrank (ZMod p) V = (p : ℝ) ^ n from rfl,
      hr, sq, Complex.ofReal_mul]
  have hmul_inv :
      (kswBaseFactor p n * Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2))) *
        (∑ α : V,
          (if paryBentSign B f α then (1 : ℂ) else -1) *
            pRootOfUnityZMod p (paryBentDual B f α + B α y)) =
        ∑ α : V, pRootOfUnityZMod p (B α y) * paryWalshTransform B f α := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [paryWalshTransform_eq_ksw hp2 hf α, pRootOfUnityZMod_add]
    ring
  rw [hdiff]
  have hbase : kswBaseFactor p n ≠ 0 := kswBaseFactor_ne_zero p n
  have hrpow : Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _).ne'
  apply mul_left_cancel₀ (mul_ne_zero hbase hrpow)
  rw [hmul_inv, hinv, hcard]
  have hcancel : kswBaseFactor p n * (kswBaseFactor p n)⁻¹ = 1 := mul_inv_cancel₀ hbase
  change Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) * Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
      pRootOfUnityZMod p (f y) =
    (kswBaseFactor p n * Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2))) *
      ((kswBaseFactor p n)⁻¹ * Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
        pRootOfUnityZMod p (f y))
  calc Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) * Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
        pRootOfUnityZMod p (f y)
    _ = (kswBaseFactor p n * (kswBaseFactor p n)⁻¹) *
          (Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) * Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
            pRootOfUnityZMod p (f y)) := by rw [hcancel, one_mul]
    _ = _ := by ring

section CyclotomicInvolution

open NumberField

/-- **Dual-bent involutivity**: for an odd prime $p$, a symmetric nondegenerate bilinear form $B$,
and any dual-bent function $f$ (`IsPAryDualBent B f`), $f^{**}(-y) = f(y)$ for all $y \in V$. -/
theorem paryBentDual_involutive {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate)
    {f : V → ZMod p} (hf : IsPAryDualBent B f) (y : V) :
    paryBentDual B (paryBentDual B f) (-y) = f y := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2
  let n := Module.finrank (ZMod p) V
  let c_star : ZMod p := paryBentDual B (paryBentDual B f) (-y)
  let s_star : Bool := paryBentSign B (paryBentDual B f) (-y)
  by_contra hne_fy
  have hsum := sum_paryBentPosSet_add_negSet hB_symm f y
  have hsub := sum_paryBentPosSet_sub_negSet hp2 hB_symm hB_nd hf.1 y
  have hksw := paryWalshTransform_eq_ksw hp2 hf.2 (-y)
  change _ + _ = paryWalshTransform B (paryBentDual B f) (-y) at hsum
  have h2S0 :
      2 * (∑ α ∈ (paryBentPosSet B f).toFinset,
          pRootOfUnityZMod p (paryBentDual B f α + B α y)) =
        ((if s_star then (1 : ℂ) else -1) * kswBaseFactor p n *
          Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) * pRootOfUnityZMod p c_star) +
        ((kswBaseFactor p n)⁻¹ * Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
          pRootOfUnityZMod p (f y)) := by
    calc 2 * (∑ α ∈ (paryBentPosSet B f).toFinset,
          pRootOfUnityZMod p (paryBentDual B f α + B α y))
      _ = ((∑ α ∈ (paryBentPosSet B f).toFinset,
            pRootOfUnityZMod p (paryBentDual B f α + B α y)) +
            (∑ α ∈ (paryBentNegSet B f).toFinset,
              pRootOfUnityZMod p (paryBentDual B f α + B α y))) +
          ((∑ α ∈ (paryBentPosSet B f).toFinset,
            pRootOfUnityZMod p (paryBentDual B f α + B α y)) -
            (∑ α ∈ (paryBentNegSet B f).toFinset,
              pRootOfUnityZMod p (paryBentDual B f α + B α y))) := by
        ring
      _ = paryWalshTransform B (paryBentDual B f) (-y) +
          ((kswBaseFactor p n)⁻¹ * Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
            pRootOfUnityZMod p (f y)) := by
        rw [hsum, hsub]
      _ = _ := by rw [hksw]
  let K := CyclotomicField p ℚ
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have : IsCyclotomicExtension {p} ℚ K := this
  let ζ : K := IsCyclotomicExtension.zeta p ℚ K
  have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p ℚ K
  let ζ₀ : 𝓞 K := hζ.toInteger
  have hirr : Irreducible (Polynomial.cyclotomic p ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hp.pos
  let φ₀ : K →+* ℂ := cyclotomicEmbedC p
  have hφ₀_ζ : φ₀ ζ = pRootOfUnity p := cyclotomicEmbedC_zeta p
  let evalC : 𝓞 K →+* ℂ := cyclotomicEvalC p
  have hevalC_inj : Function.Injective evalC := cyclotomicEvalC_injective p
  have hevalC_ζ₀ : evalC ζ₀ = pRootOfUnity p := cyclotomicEvalC_zeta p
  have hevalC_pow (a : ZMod p) : evalC (ζ₀ ^ a.val) = pRootOfUnityZMod p a :=
    cyclotomicEvalC_zeta_pow p a
  let τ_alg : K →ₐ[ℚ] K :=
    (hζ.embeddingsEquivPrimitiveRoots K hirr).symm
      ⟨ζ⁻¹, (mem_primitiveRoots hp.pos).mpr hζ.inv⟩
  have hτ_ζ : τ_alg ζ = ζ⁻¹ := by
    have h1 := hζ.embeddingsEquivPrimitiveRoots_apply_coe K hirr
      ((hζ.embeddingsEquivPrimitiveRoots K hirr).symm
        ⟨ζ⁻¹, (mem_primitiveRoots hp.pos).mpr hζ.inv⟩)
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm
  let τ₀ : 𝓞 K →+* 𝓞 K :=
    { toFun := fun x ↦ ⟨τ_alg (x : K), IsIntegral.map τ_alg x.property⟩
      map_one' := Subtype.ext (map_one τ_alg)
      map_mul' := fun x y ↦ Subtype.ext (map_mul τ_alg (x : K) (y : K))
      map_zero' := Subtype.ext (map_zero τ_alg)
      map_add' := fun x y ↦ Subtype.ext (map_add τ_alg (x : K) (y : K)) }
  have hφ_conj : ∀ x : 𝓞 K, evalC (τ₀ x) = star (evalC x) := by
    intro x
    have hring : ∀ z : K, φ₀ (τ_alg z) = star (φ₀ z) := by
      refine ringHom_eq_of_map_zeta (f := φ₀.comp τ_alg.toRingHom)
        (g := (starRingEnd ℂ).comp φ₀) ?_
      change φ₀ (τ_alg ζ) = star (φ₀ ζ)
      rw [hτ_ζ, map_inv₀, hφ₀_ζ, star_pRootOfUnity]
    exact hring (x : K)
  let G : 𝓞 K := ∑ a : ZMod p, (legendreSym p a.val : 𝓞 K) * ζ₀ ^ a.val
  have hevalC_G :
      evalC G = if p % 4 = 1 then (Real.sqrt p : ℂ) else Complex.I * Real.sqrt p := by
    rw [map_sum, ← sum_legendreSym_mul_pRootOfUnityZMod hp2]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, map_intCast, hevalC_pow a]
  have hG_norm : G * τ₀ G = (p : 𝓞 K) := by
    apply hevalC_inj
    rw [map_mul, map_natCast, hφ_conj G]
    change evalC G * star (evalC G) = (p : ℂ)
    rw [hevalC_G]
    split_ifs
    · rw [← starRingEnd_apply, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
    · rw [← starRingEnd_apply, map_mul, Complex.conj_I, Complex.conj_ofReal]
      have hI : Complex.I * Real.sqrt p * (-Complex.I * Real.sqrt p) =
          -(Complex.I ^ 2) * ((Real.sqrt p : ℂ) ^ 2) := by ring
      rw [hI, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p),
        Complex.ofReal_natCast]
      ring
  have hGn_eval :
      evalC (G ^ n) =
        (-1 : ℂ) ^ (((p - 1) / 2) * (n / 2)) * kswBaseFactor p n *
          Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) := by
    rw [map_pow, hevalC_G]
    obtain ⟨r, hr⟩ := hodd
    have hsplit :
        (if p % 4 = 1 then (Real.sqrt p : ℂ) else Complex.I * Real.sqrt p) =
          (Complex.I ^ ((p - 1) / 2 % 2)) * (Real.sqrt p : ℂ) := by
      by_cases hmod4 : p % 4 = 1
      · have hev : (p - 1) / 2 % 2 = 0 := by omega
        simp [hmod4, hev]
      · have hodd2 : (p - 1) / 2 % 2 = 1 := by omega
        simp [hmod4, hodd2]
    have hmod_p : p % 2 = 1 := by omega
    rw [hsplit, mul_pow, I_pow_pred_div_two_mod_two_pow hmod_p n]
    congr 1
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast (Real.sqrt p) n,
      Real.sqrt_eq_rpow (p : ℝ), ← Real.rpow_mul (Nat.cast_nonneg p)]
    congr 2
    ring
  let bFlip : Bool := decide (Even (((p - 1) / 2) * (n / 2)))
  have hbFlip :
      (-1 : ℂ) ^ (((p - 1) / 2) * (n / 2)) = if bFlip then 1 else -1 := by
    dsimp only [bFlip]
    by_cases hev : Even (((p - 1) / 2) * (n / 2))
    · simp [hev, hev.neg_one_pow]
    · simp [hev, (Nat.not_even_iff_odd.mp hev).neg_one_pow]
  have hinv_base :
      (kswBaseFactor p n)⁻¹ = (if p ^ n % 4 = 1 then 1 else -1) * kswBaseFactor p n := by
    rw [kswBaseFactor_def]
    split_ifs <;> simp
  let δ₁ : 𝓞 K := if (s_star == bFlip) then 1 else -1
  let δ₂ : 𝓞 K := if (bFlip == decide (p ^ n % 4 = 1)) then 1 else -1
  let S₀_int : 𝓞 K :=
    ∑ α ∈ (paryBentPosSet B f).toFinset, ζ₀ ^ (paryBentDual B f α + B α y).val
  have h2S0_int : 2 * S₀_int = G ^ n * (δ₁ * ζ₀ ^ c_star.val + δ₂ * ζ₀ ^ (f y).val) := by
    apply hevalC_inj
    rw [map_mul, map_ofNat, map_sum, map_mul, map_add, map_mul, map_mul, hGn_eval, hbFlip,
      hevalC_pow, hevalC_pow]
    have hS0_eval :
        (∑ α ∈ (paryBentPosSet B f).toFinset, evalC (ζ₀ ^ (paryBentDual B f α + B α y).val)) =
          ∑ α ∈ (paryBentPosSet B f).toFinset, pRootOfUnityZMod p (paryBentDual B f α + B α y) := by
      refine Finset.sum_congr rfl fun α _ ↦ hevalC_pow _
    rw [hS0_eval, h2S0, hinv_base]
    have hδ₁ : evalC δ₁ = if (s_star == bFlip) then (1 : ℂ) else -1 := by
      dsimp only [δ₁]
      cases s_star <;> cases bFlip <;> simp
    have hδ₂ : evalC δ₂ = if (bFlip == decide (p ^ n % 4 = 1)) then (1 : ℂ) else -1 := by
      dsimp only [δ₂]
      cases bFlip <;> by_cases hmod : p ^ n % 4 = 1 <;> simp [hmod]
    have hm1 :
        (if s_star then (1 : ℂ) else -1) =
          (if bFlip then 1 else -1) * (if (s_star == bFlip) then 1 else -1) := by
      cases s_star <;> cases bFlip <;> norm_num
    have hm2 :
        (if p ^ n % 4 = 1 then (1 : ℂ) else -1) =
          (if bFlip then 1 else -1) * (if (bFlip == decide (p ^ n % 4 = 1)) then 1 else -1) := by
      cases bFlip <;> by_cases hmod : p ^ n % 4 = 1 <;> simp [hmod]
    rw [hδ₁, hδ₂]
    calc ((if s_star then (1 : ℂ) else -1) * kswBaseFactor p n *
            Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) * pRootOfUnityZMod p c_star) +
          ((if p ^ n % 4 = 1 then (1 : ℂ) else -1) * kswBaseFactor p n *
            Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) * pRootOfUnityZMod p (f y))
      _ = ((if bFlip then (1 : ℂ) else -1) * (if (s_star == bFlip) then 1 else -1) *
            kswBaseFactor p n * Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
            pRootOfUnityZMod p c_star) +
          ((if bFlip then (1 : ℂ) else -1) *
            (if (bFlip == decide (p ^ n % 4 = 1)) then 1 else -1) *
            kswBaseFactor p n * Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
            pRootOfUnityZMod p (f y)) := by
        rw [← hm1, ← hm2]
      _ = ((if bFlip then (1 : ℂ) else -1) * kswBaseFactor p n *
            Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2))) *
          ((if (s_star == bFlip) then (1 : ℂ) else -1) * pRootOfUnityZMod p c_star +
            (if (bFlip == decide (p ^ n % 4 = 1)) then (1 : ℂ) else -1) *
              pRootOfUnityZMod p (f y)) := by ring
  have hpn_dvd : (2 : 𝓞 K) ∣ (p : 𝓞 K) ^ n * (δ₁ * ζ₀ ^ c_star.val + δ₂ * ζ₀ ^ (f y).val) := by
    refine ⟨τ₀ G ^ n * S₀_int, ?_⟩
    have hG_pow : (p : 𝓞 K) ^ n = τ₀ G ^ n * G ^ n := by
      rw [← mul_pow, mul_comm, hG_norm]
    calc (p : 𝓞 K) ^ n * (δ₁ * ζ₀ ^ c_star.val + δ₂ * ζ₀ ^ (f y).val)
      _ = τ₀ G ^ n * (G ^ n * (δ₁ * ζ₀ ^ c_star.val + δ₂ * ζ₀ ^ (f y).val)) := by
        rw [hG_pow, mul_assoc]
      _ = τ₀ G ^ n * (2 * S₀_int) := by rw [← h2S0_int]
      _ = 2 * (τ₀ G ^ n * S₀_int) := by ring
  have hodd_pn : Odd (p ^ n) := hodd.pow
  obtain ⟨m, hm⟩ := hodd_pn
  have h2_dvd_comb : (2 : 𝓞 K) ∣ δ₁ * ζ₀ ^ c_star.val + δ₂ * ζ₀ ^ (f y).val := by
    obtain ⟨Q, hQ⟩ := hpn_dvd
    refine ⟨Q - (m : 𝓞 K) * (δ₁ * ζ₀ ^ c_star.val + δ₂ * ζ₀ ^ (f y).val), ?_⟩
    have hcast : ((p : 𝓞 K) ^ n) = 2 * (m : 𝓞 K) + 1 := by
      exact_mod_cast hm
    have hmul : (2 * (m : 𝓞 K) + 1) * (δ₁ * ζ₀ ^ c_star.val + δ₂ * ζ₀ ^ (f y).val) = 2 * Q := by
      rw [← hcast, hQ]
    calc δ₁ * ζ₀ ^ c_star.val + δ₂ * ζ₀ ^ (f y).val
      _ = (2 * (m : 𝓞 K) + 1) * (δ₁ * ζ₀ ^ c_star.val + δ₂ * ζ₀ ^ (f y).val) -
            2 * ((m : 𝓞 K) * (δ₁ * ζ₀ ^ c_star.val + δ₂ * ζ₀ ^ (f y).val)) := by ring
      _ = 2 * Q - 2 * ((m : 𝓞 K) * (δ₁ * ζ₀ ^ c_star.val + δ₂ * ζ₀ ^ (f y).val)) := by rw [hmul]
      _ = 2 * (Q - (m : 𝓞 K) * (δ₁ * ζ₀ ^ c_star.val + δ₂ * ζ₀ ^ (f y).val)) := by ring
  let d : ZMod p := c_star - f y
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne_fy
  let s_rel : Bool := (s_star == bFlip) == (bFlip == decide (p ^ n % 4 = 1))
  have hδ₁_sq : δ₁ * δ₁ = 1 := by
    dsimp only [δ₁]
    cases s_star <;> cases bFlip <;> simp
  have hδ_prod : δ₁ * δ₂ = if s_rel then 1 else -1 := by
    dsimp only [δ₁, δ₂, s_rel]
    by_cases hmod : p ^ n % 4 = 1 <;> by_cases hb : bFlip = true <;>
      by_cases hs : s_star = true <;> simp [hmod, hb, hs]
  have hshift_c : ζ₀ ^ c_star.val * ζ₀ ^ (-f y).val = ζ₀ ^ d.val := by
    apply hevalC_inj
    rw [map_mul, hevalC_pow, hevalC_pow, hevalC_pow, ← pRootOfUnityZMod_add, ← sub_eq_add_neg]
  have hshift_f : ζ₀ ^ (f y).val * ζ₀ ^ (-f y).val = 1 := by
    apply hevalC_inj
    rw [map_mul, map_one, hevalC_pow, hevalC_pow, ← pRootOfUnityZMod_add, add_neg_cancel,
      pRootOfUnityZMod_zero]
  have h2_dvd_final : (2 : 𝓞 K) ∣ (ζ₀ ^ d.val + if s_rel then 1 else -1) := by
    obtain ⟨R, hR⟩ := h2_dvd_comb
    refine ⟨δ₁ * ζ₀ ^ (-f y).val * R, ?_⟩
    have hmul := congrArg (fun x ↦ δ₁ * ζ₀ ^ (-f y).val * x) hR
    have hlhs :
        δ₁ * ζ₀ ^ (-f y).val * (δ₁ * ζ₀ ^ c_star.val + δ₂ * ζ₀ ^ (f y).val) =
          ζ₀ ^ d.val + if s_rel then 1 else -1 := by
      calc δ₁ * ζ₀ ^ (-f y).val * (δ₁ * ζ₀ ^ c_star.val + δ₂ * ζ₀ ^ (f y).val)
        _ = (δ₁ * δ₁) * (ζ₀ ^ c_star.val * ζ₀ ^ (-f y).val) +
              (δ₁ * δ₂) * (ζ₀ ^ (f y).val * ζ₀ ^ (-f y).val) := by ring
        _ = ζ₀ ^ d.val + if s_rel then 1 else -1 := by
          rw [hδ₁_sq, hshift_c, hδ_prod, hshift_f, one_mul, mul_one]
    linear_combination hlhs.symm.trans hmul
  exact not_two_dvd_zeta_pow_add_or_sub_one hp2 hd_ne s_rel h2_dvd_final

end CyclotomicInvolution

/-- Relating $W_{f^*}(-y)$ to the zero-frequency Walsh transform of $f^* + B(\cdot, y)$ when $B$ is
symmetric. -/
lemma paryWalshTransform_dual_neg_eq_zero {p : ℕ} {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Fintype V] {B : LinearMap.BilinForm (ZMod p) V} (hB_symm : B.IsSymm)
    (f : V → ZMod p) (y : V) :
    paryWalshTransform B (paryBentDual B f) (-y) =
      paryWalshTransform B (fun α ↦ paryBentDual B f α + B α y) 0 := by
  simp only [paryWalshTransform_def, map_neg, LinearMap.neg_apply, sub_neg_eq_add, map_zero,
    LinearMap.zero_apply, sub_zero]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hB_symm.eq y α]

/-- Shifting a $p$-ary bent function by a linear functional $B(\cdot, y)$ preserves bentness when
$B$ is symmetric. -/
lemma isPAryBent_add_bilin {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V] {B : LinearMap.BilinForm (ZMod p) V} (hB_symm : B.IsSymm) {g : V → ZMod p}
    (hg : IsPAryBent B g) (y : V) :
    IsPAryBent B (fun α ↦ g α + B α y) := by
  intro β
  have heq :
      paryWalshTransform B (fun α ↦ g α + B α y) β = paryWalshTransform B g (β - y) := by
    simp only [paryWalshTransform_def]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    congr 1
    rw [map_sub, LinearMap.sub_apply, hB_symm.eq α y, hB_symm.eq β α, hB_symm.eq y α]
    ring
  rw [heq]
  exact hg (β - y)

/-- **Özbudak–Pelen $S_0(f, y)$ evaluation**: for an odd prime $p$, symmetric nondegenerate $B$,
and dual-bent $f$,
$$S_0(f, y) = \sum_{\alpha \in B_+(f)} \zeta_p^{f^*(\alpha) + B(\alpha, y)}$$
is determined by $p^n \bmod 4$ and whether $f^* + B(\cdot, y)$ is of type $(+)$ or $(-)$. -/
theorem sum_paryBentPosSet_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate)
    {f : V → ZMod p} (hf : IsPAryDualBent B f) (y : V) :
    (∑ α ∈ (paryBentPosSet B f).toFinset, pRootOfUnityZMod p (paryBentDual B f α + B α y)) =
      if p ^ Module.finrank (ZMod p) V % 4 = 1 then
        (if paryBentSign B (fun α ↦ paryBentDual B f α + B α y) 0 then
          Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
            pRootOfUnityZMod p (f y)
        else 0)
      else
        (if paryBentSign B (fun α ↦ paryBentDual B f α + B α y) 0 then 0
        else
          -Complex.I * Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
            pRootOfUnityZMod p (f y)) := by
  let n := Module.finrank (ZMod p) V
  let g : V → ZMod p := fun α ↦ paryBentDual B f α + B α y
  have hg_bent : IsPAryBent B g := isPAryBent_add_bilin hB_symm hf.2 y
  have hsum := sum_paryBentPosSet_add_negSet hB_symm f y
  have hsub := sum_paryBentPosSet_sub_negSet hp2 hB_symm hB_nd hf.1 y
  have hW_eq : paryWalshTransform B (paryBentDual B f) (-y) = paryWalshTransform B g 0 :=
    paryWalshTransform_dual_neg_eq_zero hB_symm f y
  have hksw_g := paryWalshTransform_eq_ksw hp2 hg_bent 0
  have hdual_g0 : paryBentDual B g 0 = f y := by
    have h1 := paryBentDual_involutive hp2 hB_symm hB_nd hf y
    have h2 : paryWalshTransform B g 0 =
        (if paryBentSign B (paryBentDual B f) (-y) then 1 else -1) *
          kswBaseFactor p n * Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
          pRootOfUnityZMod p (paryBentDual B (paryBentDual B f) (-y)) := by
      rw [← hW_eq, paryWalshTransform_eq_ksw hp2 hf.2 (-y)]
    exact (eq_paryBentSign_and_paryBentDual_of_eq hp2 h2).2.trans h1
  rw [hW_eq, hksw_g, hdual_g0] at hsum
  have h2S0 :
      2 * (∑ α ∈ (paryBentPosSet B f).toFinset, pRootOfUnityZMod p (paryBentDual B f α + B α y)) =
        ((if paryBentSign B g 0 then (1 : ℂ) else -1) * kswBaseFactor p n +
          (kswBaseFactor p n)⁻¹) *
        (Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) * pRootOfUnityZMod p (f y)) := by
    linear_combination hsum + hsub
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h2_ne
  rw [h2S0]
  by_cases hmod : p ^ n % 4 = 1
  · have hbase : kswBaseFactor p n = 1 := by simp [kswBaseFactor_def, hmod]
    have hmod' : p ^ Module.finrank (ZMod p) V % 4 = 1 := hmod
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod' h), hbase]
    cases hsign : paryBentSign B g 0
    · simp
    · simp; ring
  · have hbase : kswBaseFactor p n = Complex.I := by simp [kswBaseFactor_def, hmod]
    have hinv : (Complex.I)⁻¹ = -Complex.I := by simp
    have hmod' : ¬ (p ^ Module.finrank (ZMod p) V % 4 = 1) := hmod
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmod'), hbase, hinv]
    cases hsign : paryBentSign B g 0
    · simp; ring
    · simp

/-- **Özbudak–Pelen $S_1(f, y)$ evaluation**: for an odd prime $p$, symmetric nondegenerate $B$,
and dual-bent $f$,
$$S_1(f, y) = \sum_{\alpha \in B_-(f)} \zeta_p^{f^*(\alpha) + B(\alpha, y)}$$
is determined by $p^n \bmod 4$ and whether $f^* + B(\cdot, y)$ is of type $(+)$ or $(-)$. -/
theorem sum_paryBentNegSet_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate)
    {f : V → ZMod p} (hf : IsPAryDualBent B f) (y : V) :
    (∑ α ∈ (paryBentNegSet B f).toFinset, pRootOfUnityZMod p (paryBentDual B f α + B α y)) =
      if p ^ Module.finrank (ZMod p) V % 4 = 1 then
        (if paryBentSign B (fun α ↦ paryBentDual B f α + B α y) 0 then 0
        else
          -Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
            pRootOfUnityZMod p (f y))
      else
        (if paryBentSign B (fun α ↦ paryBentDual B f α + B α y) 0 then
          Complex.I * Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
            pRootOfUnityZMod p (f y)
        else 0) := by
  let n := Module.finrank (ZMod p) V
  let g : V → ZMod p := fun α ↦ paryBentDual B f α + B α y
  have hg_bent : IsPAryBent B g := isPAryBent_add_bilin hB_symm hf.2 y
  have hsum := sum_paryBentPosSet_add_negSet hB_symm f y
  have hsub := sum_paryBentPosSet_sub_negSet hp2 hB_symm hB_nd hf.1 y
  have hW_eq : paryWalshTransform B (paryBentDual B f) (-y) = paryWalshTransform B g 0 :=
    paryWalshTransform_dual_neg_eq_zero hB_symm f y
  have hksw_g := paryWalshTransform_eq_ksw hp2 hg_bent 0
  have hdual_g0 : paryBentDual B g 0 = f y := by
    have h1 := paryBentDual_involutive hp2 hB_symm hB_nd hf y
    have h2 : paryWalshTransform B g 0 =
        (if paryBentSign B (paryBentDual B f) (-y) then 1 else -1) *
          kswBaseFactor p n * Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
          pRootOfUnityZMod p (paryBentDual B (paryBentDual B f) (-y)) := by
      rw [← hW_eq, paryWalshTransform_eq_ksw hp2 hf.2 (-y)]
    exact (eq_paryBentSign_and_paryBentDual_of_eq hp2 h2).2.trans h1
  rw [hW_eq, hksw_g, hdual_g0] at hsum
  have h2S1 :
      2 * (∑ α ∈ (paryBentNegSet B f).toFinset, pRootOfUnityZMod p (paryBentDual B f α + B α y)) =
        ((if paryBentSign B g 0 then (1 : ℂ) else -1) * kswBaseFactor p n -
          (kswBaseFactor p n)⁻¹) *
        (Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) * pRootOfUnityZMod p (f y)) := by
    linear_combination hsum - hsub
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h2_ne
  rw [h2S1]
  by_cases hmod : p ^ n % 4 = 1
  · have hbase : kswBaseFactor p n = 1 := by simp [kswBaseFactor_def, hmod]
    have hmod' : p ^ Module.finrank (ZMod p) V % 4 = 1 := hmod
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod' h), hbase]
    cases hsign : paryBentSign B g 0
    · simp; ring
    · simp
  · have hbase : kswBaseFactor p n = Complex.I := by simp [kswBaseFactor_def, hmod]
    have hinv : (Complex.I)⁻¹ = -Complex.I := by simp
    have hmod' : ¬ (p ^ Module.finrank (ZMod p) V % 4 = 1) := hmod
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmod'), hbase, hinv]
    cases hsign : paryBentSign B g 0
    · simp
    · simp; ring

/-- Weakly regular dual theorem: if $f$ is weakly regular bent on a symmetric nondegenerate space
$(V, B)$ over an odd prime $p$, then its dual $f^*$ is also weakly regular bent. -/
theorem IsWeaklyRegularBent.dual {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate)
    {f : V → ZMod p} (hf : IsWeaklyRegularBent B f) :
    IsWeaklyRegularBent B (paryBentDual B f) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hf_bent, s, hs⟩ := hf
  let n := Module.finrank (ZMod p) V
  let s' : Bool := if p ^ n % 4 = 1 then s else !s
  have hwalsh_dual (β : V) :
      paryWalshTransform B (paryBentDual B f) β =
        (if s' then (1 : ℂ) else -1) * kswBaseFactor p n *
          Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) * pRootOfUnityZMod p (f (-β)) := by
    have hinv := sum_pRootOfUnityZMod_mul_paryWalshTransform (p := p) hB_symm hB_nd f (-β)
    have hcard : (Fintype.card V : ℂ) =
        Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) * Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) := by
      have hr : (p : ℝ) ^ n = ((p : ℝ) ^ ((n : ℝ) / 2)) ^ 2 := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ ((n : ℝ) / 2)) 2,
          ← Real.rpow_mul (Nat.cast_nonneg p)]
        have hexp : (n : ℝ) / 2 * (2 : ℕ) = (n : ℝ) := by push_cast; ring
        rw [hexp, Real.rpow_natCast]
      rw [card_eq_pow_finrank (p := p), Nat.cast_pow, ← Complex.ofReal_natCast,
        ← Complex.ofReal_pow, show (p : ℝ) ^ Module.finrank (ZMod p) V = (p : ℝ) ^ n from rfl,
        hr, sq, Complex.ofReal_mul]
    have hsum_eq :
        (if s then (1 : ℂ) else -1) * kswBaseFactor p n *
          Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
          paryWalshTransform B (paryBentDual B f) β =
          ∑ α : V, pRootOfUnityZMod p (B α (-β)) * paryWalshTransform B f α := by
      rw [paryWalshTransform_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [paryWalshTransform_eq_ksw hp2 hf_bent α, hs α, map_neg (B α) β, hB_symm.eq α β]
      have harg : pRootOfUnityZMod p (paryBentDual B f α - (B β) α) =
          pRootOfUnityZMod p (-(B β) α) * pRootOfUnityZMod p (paryBentDual B f α) := by
        rw [← pRootOfUnityZMod_add]
        congr 1
        ring
      rw [harg]
      ring
    have hbase : kswBaseFactor p n ≠ 0 := kswBaseFactor_ne_zero p n
    have hrpow : Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _).ne'
    have hs_ne : (if s then (1 : ℂ) else -1) ≠ 0 := by cases s <;> norm_num
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hs_ne hbase) hrpow)
    rw [hsum_eq, hinv, hcard]
    have hs'_mul :
        (if s then (1 : ℂ) else -1) * (if s' then (1 : ℂ) else -1) =
          if p ^ n % 4 = 1 then (1 : ℂ) else -1 := by
      dsimp only [s']
      cases s <;> by_cases hmod : p ^ n % 4 = 1 <;> simp [hmod]
    have hsq_b : (if p ^ n % 4 = 1 then (1 : ℂ) else -1) *
        (kswBaseFactor p n * kswBaseFactor p n) = 1 := by
      rw [← sq, kswBaseFactor_sq]
      split_ifs <;> norm_num
    symm
    calc ((if s then (1 : ℂ) else -1) * kswBaseFactor p n *
            Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2))) *
          ((if s' then (1 : ℂ) else -1) * kswBaseFactor p n *
            Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) * pRootOfUnityZMod p (f (-β)))
      _ = ((if s then (1 : ℂ) else -1) * (if s' then (1 : ℂ) else -1)) *
            (kswBaseFactor p n * kswBaseFactor p n) *
            (Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) * Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
              pRootOfUnityZMod p (f (-β))) := by ring
      _ = ((if p ^ n % 4 = 1 then (1 : ℂ) else -1) * (kswBaseFactor p n * kswBaseFactor p n)) *
            (Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) * Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
              pRootOfUnityZMod p (f (-β))) := by rw [hs'_mul]
      _ = Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) * Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
            pRootOfUnityZMod p (f (-β)) := by rw [hsq_b, one_mul]
  refine ⟨fun β ↦ ?_, s', fun β ↦ (eq_paryBentSign_and_paryBentDual_of_eq hp2 (hwalsh_dual β)).1⟩
  rw [hwalsh_dual β]
  have hs'_norm : ‖(if s' then (1 : ℂ) else -1)‖ = 1 := by cases s' <;> simp
  have hrpow_nonneg : 0 ≤ (p : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg p) _
  change ‖(if s' then (1 : ℂ) else -1) * kswBaseFactor p n *
      Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) * pRootOfUnityZMod p (f (-β))‖ =
    (p : ℝ) ^ ((n : ℝ) / 2)
  rw [norm_mul, norm_mul, norm_mul, hs'_norm, one_mul, norm_kswBaseFactor, one_mul,
    Complex.norm_of_nonneg hrpow_nonneg, norm_pRootOfUnityZMod, mul_one]

/-- Every weakly regular $p$-ary bent function is dual-bent. -/
theorem IsWeaklyRegularBent.isPAryDualBent {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate)
    {f : V → ZMod p} (hf : IsWeaklyRegularBent B f) :
    IsPAryDualBent B f :=
  ⟨hf.1, (hf.dual hp2 hB_symm hB_nd).1⟩

/-- Weakly regular dual involutivity: for an odd prime $p$, symmetric nondegenerate $B$, and
weakly regular bent $f$, $f^{**}(-y) = f(y)$ for all $y \in V$. -/
theorem IsWeaklyRegularBent.paryBentDual_involutive {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    [Fintype V] {B : LinearMap.BilinForm (ZMod p) V} (hB_symm : B.IsSymm)
    (hB_nd : B.Nondegenerate) {f : V → ZMod p} (hf : IsWeaklyRegularBent B f) (y : V) :
    paryBentDual B (paryBentDual B f) (-y) = f y :=
  _root_.BooleanFunction.paryBentDual_involutive hp2 hB_symm hB_nd
    (hf.isPAryDualBent hp2 hB_symm hB_nd) y

/-- Equivalence between `BooleanFunction.IsWeaklyRegularBent` and the existence of a unimodular
complex constant $\mu \in \mathbb{C}$ ($|\mu| = 1$) such that
$W_f(\alpha) = \mu\,p^{n/2}\,\zeta_p^{g(\alpha)}$ for all $\alpha \in V$. -/
theorem isWeaklyRegularBent_iff_exists_unit_const {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V] {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} :
    IsWeaklyRegularBent B f ↔
      ∃ (μ : ℂ) (g : V → ZMod p),
        ‖μ‖ = 1 ∧
          ∀ α : V,
            paryWalshTransform B f α =
              μ * Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
                pRootOfUnityZMod p (g α) := by
  let n := Module.finrank (ZMod p) V
  refine ⟨fun ⟨hf_bent, s, hs⟩ ↦ ?_, fun ⟨μ, g, hμ, hwalsh⟩ ↦ ?_⟩
  · refine ⟨(if s then 1 else -1) * kswBaseFactor p n, paryBentDual B f, ?_, fun α ↦ ?_⟩
    · have hs_norm : ‖(if s then (1 : ℂ) else -1)‖ = 1 := by cases s <;> simp
      rw [norm_mul, hs_norm, norm_kswBaseFactor, mul_one]
    · rw [paryWalshTransform_eq_ksw hp2 hf_bent α, hs α]
  · have hf_bent : IsPAryBent B f := by
      intro α
      rw [hwalsh α]
      have hrpow_nonneg : 0 ≤ (p : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg p) _
      rw [norm_mul, norm_mul, hμ, one_mul, Complex.norm_of_nonneg hrpow_nonneg,
        norm_pRootOfUnityZMod, mul_one]
    refine ⟨hf_bent, paryBentSign B f 0, fun α ↦ ?_⟩
    have h0 := hwalsh 0
    have hksw0 := paryWalshTransform_eq_ksw hp2 hf_bent 0
    have hrpow : Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) ≠ 0 := by
      have hp : p.Prime := Fact.out
      exact_mod_cast (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _).ne'
    have hμ_eq :
        μ = (if paryBentSign B f 0 then 1 else -1) * kswBaseFactor p n *
          pRootOfUnityZMod p (paryBentDual B f 0 - g 0) := by
      have h1 :
          μ * Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) =
            ((if paryBentSign B f 0 then 1 else -1) * kswBaseFactor p n *
              pRootOfUnityZMod p (paryBentDual B f 0 - g 0)) *
            Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) := by
        calc μ * Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2))
          _ = (μ * Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) * pRootOfUnityZMod p (g 0)) *
                (pRootOfUnityZMod p (g 0))⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ (pRootOfUnityZMod_ne_zero p (g 0)), mul_one]
          _ = ((if paryBentSign B f 0 then 1 else -1) * kswBaseFactor p n *
                Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
                pRootOfUnityZMod p (paryBentDual B f 0)) *
                (pRootOfUnityZMod p (g 0))⁻¹ := by rw [← h0, hksw0]
          _ = ((if paryBentSign B f 0 then 1 else -1) * kswBaseFactor p n *
                (pRootOfUnityZMod p (paryBentDual B f 0) * (pRootOfUnityZMod p (g 0))⁻¹)) *
                Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) := by ring
          _ = _ := by rw [← pRootOfUnityZMod_sub]
      exact mul_right_cancel₀ hrpow h1
    have hα_ksw :
        paryWalshTransform B f α =
          (if paryBentSign B f 0 then 1 else -1) * kswBaseFactor p n *
            Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
            pRootOfUnityZMod p (g α + (paryBentDual B f 0 - g 0)) := by
      rw [hwalsh α, hμ_eq, pRootOfUnityZMod_add]
      ring
    exact (eq_paryBentSign_and_paryBentDual_of_eq hp2 hα_ksw).1

/-- Negating the input of a $p$-ary bent function preserves weak regularity. -/
lemma isWeaklyRegularBent_comp_neg_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} {g : V → ZMod p} (hg : IsPAryBent B g) :
    IsWeaklyRegularBent B (fun x ↦ g (-x)) ↔ IsWeaklyRegularBent B g := by
  have hwalsh (α : V) :
      paryWalshTransform B (fun x ↦ g (-x)) α = paryWalshTransform B g (-α) := by
    rw [paryWalshTransform_def, paryWalshTransform_def, ← Equiv.sum_comp (Equiv.neg V)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [map_neg]
  have hbent_neg : IsPAryBent B (fun x ↦ g (-x)) := by
    intro α
    rw [hwalsh α]
    exact hg (-α)
  have hsign (α : V) : paryBentSign B (fun x ↦ g (-x)) α = paryBentSign B g (-α) := by
    have heq := (hwalsh α).trans (paryWalshTransform_eq_ksw hp2 hg (-α))
    exact (eq_paryBentSign_and_paryBentDual_of_eq hp2 heq).1
  refine ⟨fun ⟨_, s, hs⟩ ↦ ⟨hg, s, fun α ↦ ?_⟩, fun ⟨_, s, hs⟩ ↦ ⟨hbent_neg, s, fun α ↦ ?_⟩⟩
  · simpa [hsign] using hs (-α)
  · rw [hsign]
    exact hs (-α)

/-- For a dual-bent function on a symmetric nondegenerate space $(V, B)$, $f^*$ is non-weakly
regular if and only if $f$ is non-weakly regular. -/
theorem isNonWeaklyRegularBent_dual_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate)
    {f : V → ZMod p} (hf : IsPAryDualBent B f) :
    IsNonWeaklyRegularBent B (paryBentDual B f) ↔ IsNonWeaklyRegularBent B f := by
  rw [isNonWeaklyRegularBent_iff, isNonWeaklyRegularBent_iff]
  refine ⟨fun ⟨_, hnot⟩ ↦ ⟨hf.1, fun hwr ↦ hnot (hwr.dual hp2 hB_symm hB_nd)⟩,
    fun ⟨_, hnot⟩ ↦ ⟨hf.2, fun hwr_dual ↦ hnot ?_⟩⟩
  have hwr_ddual := hwr_dual.dual hp2 hB_symm hB_nd
  have heq : (fun y ↦ paryBentDual B (paryBentDual B f) (-y)) = f :=
    funext fun y ↦ paryBentDual_involutive hp2 hB_symm hB_nd hf y
  rw [← heq]
  exact (isWeaklyRegularBent_comp_neg_iff hp2 hwr_ddual.1).mpr hwr_ddual

end DualInvolutionAndParity

end BooleanFunction
