/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.BigCohenMacaulay.AndreLemma
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# `p`-Power Fraction Tower and Perfectoid Comparison Map

This module constructs the generic `p`-power fraction tower `K[X] ⧸ (a_k * X - b_k)` and uses it
to build André's perfectoid extension `A' → A'_m` inverting an element `g_tilt.untilt` up to a
power of `w.untilt`, together with the Witt-vector comparison homomorphism
`ψ : A'_m →+* C_∞ ⧸ (p) ^ M` to the corresponding characteristic-`0` direct limit `C_∞`.

## Main declarations

- `DirectSummand.FracStage`: stage `k` of the `p`-power fraction tower `K[X] ⧸ (a k * X - b k)`.
- `DirectSummand.fracTrans`: transition homomorphism `X ↦ X ^ (p ^ (j - i))` between stages.
- `DirectSummand.fracTrans_directed`: `DirectedSystem` instance for `fracTrans`.
- `DirectSummand.exists_invert_g_perfectoid_with_mod_map`: perfectoid extension `A' → A'_m` with
  `g * u₀ = ϖ ^ m` and comparison map `ψ : A'_m →+* C_∞ ⧸ (p) ^ M`.
-/

@[expose] public section

open Ideal
open scoped nonZeroDivisors

universe u

namespace DirectSummand

section RegularAndWittHelpers

/-- In a char-`p` perfect ring `S'` that is `w`-adically complete with `w` regular in `S'` and
`g` regular modulo `w`, every pair `(g^{1/p^k}, (w^{1/p^k})^m)` forms a regular sequence. -/
private lemma regular_pair_of_perfect_complete {p : ℕ} [Fact p.Prime] {S' : Type u}
    [CommRing S'] [CharP S' p] [PerfectRing S' p] {w g : S'}
    (hw_reg : IsSMulRegular S' w) (hw_comp : IsAdicComplete (Ideal.span {w}) S')
    (hg_mod : IsSMulRegular (S' ⧸ Ideal.span {w}) (Ideal.Quotient.mk (Ideal.span {w}) g)) :
    ∀ k m : ℕ,
      let w_k := (_root_.frobeniusEquiv S' p).symm^[k] w
      let g_k := (_root_.frobeniusEquiv S' p).symm^[k] g
      IsSMulRegular S' g_k ∧
      IsSMulRegular (S' ⧸ Ideal.span {g_k})
        (Ideal.Quotient.mk (Ideal.span {g_k}) (w_k ^ m)) := by
  have hg_reg : IsSMulRegular S' g := by
    intro x y hxy
    suffices h0 : x - y = 0 from sub_eq_zero.mp h0
    have hmul : g * (x - y) = 0 := by rw [mul_sub, sub_eq_zero]; exact hxy
    have hpow : ∀ n : ℕ, x - y ∈ (Ideal.span {w}) ^ n := by
      intro n
      induction n with
      | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      | succ n ih =>
        rw [Ideal.span_singleton_pow] at ih ⊢
        obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp ih
        have hgz : g * z = 0 := by
          apply hw_reg.pow n
          change w ^ n * (g * z) = w ^ n * 0
          rw [mul_zero, mul_left_comm, ← hz, hmul]
        have hmkz : Ideal.Quotient.mk (Ideal.span {w}) z = 0 := by
          apply hg_mod
          change Ideal.Quotient.mk (Ideal.span {w}) g * Ideal.Quotient.mk (Ideal.span {w}) z =
            Ideal.Quotient.mk (Ideal.span {w}) g * 0
          rw [mul_zero, ← map_mul, hgz, map_zero]
        obtain ⟨z', hz'⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmkz)
        refine Ideal.mem_span_singleton.mpr ⟨z', ?_⟩
        rw [hz, hz', pow_succ, mul_assoc]
    exact IsHausdorff.eq_iff_smodEq (I := Ideal.span {w}) |>.mpr (fun n ↦ by
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
      exact hpow n)
  have hw_mod_g : IsSMulRegular (S' ⧸ Ideal.span {g}) (Ideal.Quotient.mk (Ideal.span {g}) w) := by
    intro a b hab
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hmem : w * (x - y) ∈ Ideal.span {g} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, mul_sub, sub_eq_zero]
      exact hab
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
    have hmkc : Ideal.Quotient.mk (Ideal.span {w}) c = 0 := by
      apply hg_mod
      change Ideal.Quotient.mk (Ideal.span {w}) g * Ideal.Quotient.mk (Ideal.span {w}) c =
        Ideal.Quotient.mk (Ideal.span {w}) g * 0
      rw [mul_zero, ← map_mul, ← hc, map_mul,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl : w ∈ Ideal.span {w}), zero_mul]
    obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmkc)
    have hxy : x - y = g * c' := by
      apply hw_reg
      change w * (x - y) = w * (g * c')
      rw [hc, hc']; ring
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨c', hxy⟩)
  have hiter_pow : ∀ (n : ℕ) (s : S'),
      ((_root_.frobeniusEquiv S' p).symm^[n] s) ^ (p ^ n) = s := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      rw [Function.iterate_succ_apply', pow_succ', pow_mul, frobeniusEquiv_symm_pow_p, ih]
  intro k m
  dsimp only
  set w_k := (_root_.frobeniusEquiv S' p).symm^[k] w
  set g_k := (_root_.frobeniusEquiv S' p).symm^[k] g
  have hgk_reg : IsSMulRegular S' g_k := by
    have hpow : g_k ^ (p ^ k) = g := hiter_pow k g
    have hp_pos : 0 < p ^ k := Nat.pow_pos (Fact.out : p.Prime).pos
    intro x y hxy
    apply hg_reg
    change g * x = g * y
    rw [← hpow]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hp_pos
    rw [ht, pow_succ, mul_assoc, mul_assoc]
    exact congrArg (g_k ^ t * ·) hxy
  have hwk_mod : IsSMulRegular (S' ⧸ Ideal.span {g_k})
      (Ideal.Quotient.mk (Ideal.span {g_k}) w_k) := by
    let e : S' ≃+* S' := (_root_.frobeniusEquiv S' p) ^ k
    have he_eq : ∀ s : S', e s = s ^ (p ^ k) := by
      intro s
      change ((_root_.frobeniusEquiv S' p) ^ k) s = s ^ (p ^ k)
      clear w_k g_k hgk_reg
      induction k with
      | zero => simp
      | succ n ih =>
        rw [pow_succ']
        change (_root_.frobeniusEquiv S' p) (((_root_.frobeniusEquiv S' p) ^ n) s) =
          s ^ (p ^ (n + 1))
        rw [ih]
        change (s ^ (p ^ n)) ^ p = s ^ (p ^ (n + 1))
        rw [← pow_mul, pow_succ]
    have he_g : e g_k = g := by rw [he_eq, hiter_pow]
    have he_w : e w_k = w := by rw [he_eq, hiter_pow]
    have hmap_span : Ideal.span {g} = (Ideal.span {g_k}).map e.toRingHom := by
      rw [Ideal.map_span, Set.image_singleton, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, he_g]
    let eQ : (S' ⧸ Ideal.span {g_k}) ≃+* (S' ⧸ Ideal.span {g}) :=
      Ideal.quotientEquiv _ _ e hmap_span
    intro a b hab
    apply eQ.injective
    apply hw_mod_g
    have hmul : eQ (Ideal.Quotient.mk (Ideal.span {g_k}) w_k) =
        Ideal.Quotient.mk (Ideal.span {g}) w := by
      change Ideal.Quotient.mk (Ideal.span {g}) (e w_k) = _
      rw [he_w]
    change Ideal.Quotient.mk (Ideal.span {g}) w * eQ a =
      Ideal.Quotient.mk (Ideal.span {g}) w * eQ b
    rw [← hmul, ← map_mul, ← map_mul]
    exact congrArg eQ hab
  refine ⟨hgk_reg, ?_⟩
  rw [map_pow]
  exact hwk_mod.pow m

/-- Naturality of `WittVector.ghostComponentModPPow` with respect to an arbitrary ring
homomorphism `φ : A →+* C`, upgraded to a map `𝕎 S_m →+* C ⧸ (p) ^ (n + 1)` compatible
with Fontaine's `θ` map. -/
private lemma exists_modPPow_hom_from_witt {p : ℕ} [Fact p.Prime] {A C S_m : Type u}
    [CommRing A] [TauCeti.Perfectoid.IsIntegralPerfectoid p A] [Fact ¬IsUnit (p : A)]
    [CommRing C] [CommRing S_m] [CharP S_m p] [PerfectRing S_m p]
    (φ : A →+* C) (ι : PreTilt A p →+* S_m)
    (f : S_m →+* C ⧸ Ideal.span {(p : C)})
    (hf : ∀ s : PreTilt A p, f (ι s) = Ideal.Quotient.mk (Ideal.span {(p : C)}) (φ s.untilt))
    (n : ℕ) :
    ∃ Φ : WittVector p S_m →+* C ⧸ Ideal.span {(p : C)} ^ (n + 1),
      ∀ v : WittVector p (PreTilt A p),
        Φ (WittVector.map ι v) =
          Ideal.Quotient.mk (Ideal.span {(p : C)} ^ (n + 1))
            (φ (WittVector.fontaineTheta A p v)) := by
  let 𝔭A : Ideal A := Ideal.span {(p : A)}
  let 𝔭C : Ideal C := Ideal.span {(p : C)}
  let Φ : WittVector p S_m →+* C ⧸ 𝔭C ^ (n + 1) :=
    (WittVector.ghostComponentModPPow (p := p) n).comp
      ((WittVector.map f).comp
        (WittVector.map (((_root_.frobeniusEquiv S_m p).symm : S_m →+* S_m) ^ n)))
  refine ⟨Φ, fun v ↦ ?_⟩
  let φMod : A ⧸ 𝔭A →+* C ⧸ 𝔭C :=
    Ideal.quotientMap 𝔭C φ fun a ha ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [Ideal.mem_comap, map_mul, map_natCast]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  let φModPow : A ⧸ 𝔭A ^ (n + 1) →+* C ⧸ 𝔭C ^ (n + 1) :=
    Ideal.quotientMap (𝔭C ^ (n + 1)) φ fun a ha ↦ by
      rw [Ideal.span_singleton_pow] at ha
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [Ideal.mem_comap, Ideal.span_singleton_pow, map_mul, map_pow, map_natCast]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hcomm_frob : ∀ (k : ℕ) (s : PreTilt A p),
      (((_root_.frobeniusEquiv S_m p).symm : S_m →+* S_m) ^ k) (ι s) =
        ι ((((_root_.frobeniusEquiv (PreTilt A p) p).symm : PreTilt A p →+* PreTilt A p) ^ k)
          s) := by
    intro k
    induction k with
    | zero => intro s; rfl
    | succ k ih =>
      intro s
      rw [pow_succ', pow_succ']
      change (_root_.frobeniusEquiv S_m p).symm
          ((((_root_.frobeniusEquiv S_m p).symm : S_m →+* S_m) ^ k) (ι s)) =
        ι ((_root_.frobeniusEquiv (PreTilt A p) p).symm
          ((((_root_.frobeniusEquiv (PreTilt A p) p).symm :
            PreTilt A p →+* PreTilt A p) ^ k) s))
      rw [ih]
      apply (_root_.frobeniusEquiv S_m p).injective
      rw [RingEquiv.apply_symm_apply]
      change ι _ = (ι _) ^ p
      rw [← map_pow, frobeniusEquiv_symm_pow_p]
  have hf_coeff0 : ∀ s : PreTilt A p, f (ι s) = φMod (PreTilt.coeff 0 s) := by
    intro s
    rw [hf s]
    have hcoeff : PreTilt.coeff 0 s = Ideal.Quotient.mk 𝔭A s.untilt := by
      rw [← WittVector.fontaineTheta_teichmuller (R := A) (p := p) s,
        WittVector.mk_fontaineTheta, WittVector.teichmuller_coeff_zero]
    rw [hcoeff]
    rfl
  have hmap_eq : (WittVector.map f)
      (WittVector.map (((_root_.frobeniusEquiv S_m p).symm : S_m →+* S_m) ^ n)
        (WittVector.map ι v)) =
      WittVector.map φMod
        (WittVector.map (PreTilt.coeff 0)
          (WittVector.map (((_root_.frobeniusEquiv (PreTilt A p) p).symm :
            PreTilt A p →+* PreTilt A p) ^ n) v)) := by
    ext i
    simp only [WittVector.map_coeff]
    rw [hcomm_frob n (v.coeff i), hf_coeff0]
  have hnat : ∀ w : WittVector p (A ⧸ 𝔭A),
      WittVector.ghostComponentModPPow (p := p) n (WittVector.map φMod w) =
        φModPow (WittVector.ghostComponentModPPow (p := p) n w) := by
    intro w
    obtain ⟨y, rfl⟩ := WittVector.map_surjective _ Ideal.Quotient.mk_surjective w
    have hcomp : WittVector.map φMod (WittVector.map (Ideal.Quotient.mk 𝔭A) y) =
        WittVector.map (Ideal.Quotient.mk 𝔭C) (WittVector.map φ y) := by
      ext i; simp only [WittVector.map_coeff]; rfl
    have hgh : WittVector.ghostComponent n (WittVector.map φ y) =
        φ (WittVector.ghostComponent n y) := by
      simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, WittVector.map_coeff,
        map_sum, map_mul, map_pow, map_natCast]
    rw [hcomp, WittVector.ghostComponentModPPow_map_mk, WittVector.ghostComponentModPPow_map_mk,
      hgh]
    rfl
  change WittVector.ghostComponentModPPow (p := p) n
    ((WittVector.map f)
      (WittVector.map (((_root_.frobeniusEquiv S_m p).symm : S_m →+* S_m) ^ n)
        (WittVector.map ι v))) = _
  rw [hmap_eq, hnat]
  have htheta : WittVector.ghostComponentModPPow (p := p) n
      (WittVector.map (PreTilt.coeff 0)
        (WittVector.map ((_root_.frobeniusEquiv (PreTilt A p) p).symm ^ n :
          PreTilt A p →+* PreTilt A p) v)) =
      Ideal.Quotient.mk (𝔭A ^ (n + 1)) (WittVector.fontaineTheta A p v) :=
    (WittVector.mk_pow_fontaineTheta n v).symm
  rw [htheta]
  rfl

end RegularAndWittHelpers

section FractionTower

/-- Stage `k` of the `p`-power fraction tower `K[X] ⧸ (a k * X - b k)`. -/
abbrev FracStage {K : Type u} [CommRing K] (a b : ℕ → K) (k : ℕ) : Type u :=
  Polynomial K ⧸ Ideal.span {Polynomial.C (a k) * Polynomial.X - Polynomial.C (b k)}

/-- Iterated `p`-th power identity `a j ^ (p ^ (j - i)) = a i` for a `p`-power-root sequence. -/
lemma pow_p_iter_eq {K : Type u} [CommRing K] (p : ℕ) (a : ℕ → K)
    (ha : ∀ k, a (k + 1) ^ p = a k) :
    ∀ (i j : ℕ), i ≤ j → a j ^ (p ^ (j - i)) = a i := by
  intro i j hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', pow_mul, show i + (d + 1) = (i + d) + 1 by omega, ha, ih]

/-- Transition homomorphism `FracStage a b i →+* FracStage a b j` sending
`X ↦ X ^ (p ^ (j - i))`. -/
noncomputable def fracTrans {K : Type u} [CommRing K] (p : ℕ) (a b : ℕ → K)
    (ha : ∀ k, a (k + 1) ^ p = a k) (hb : ∀ k, b (k + 1) ^ p = b k) {i j : ℕ}
    (hij : i ≤ j) :
    FracStage a b i →+* FracStage a b j :=
  Ideal.Quotient.lift _
    (Polynomial.eval₂RingHom ((Ideal.Quotient.mk _).comp Polynomial.C)
      (Ideal.Quotient.mk _ (Polynomial.X ^ (p ^ (j - i)))))
    fun f hf ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
      rw [map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X]
      have h0 : Ideal.Quotient.mk
          (Ideal.span {Polynomial.C (a j) * Polynomial.X - Polynomial.C (b j)})
          (Polynomial.C (a i) * Polynomial.X ^ (p ^ (j - i)) - Polynomial.C (b i)) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        have hrew : Polynomial.C (a i) * Polynomial.X ^ (p ^ (j - i)) - Polynomial.C (b i) =
            (Polynomial.C (a j) * Polynomial.X) ^ (p ^ (j - i)) -
              (Polynomial.C (b j)) ^ (p ^ (j - i)) := by
          rw [mul_pow, ← map_pow, ← map_pow, pow_p_iter_eq p a ha i j hij,
            pow_p_iter_eq p b hb i j hij]
        rw [hrew]
        exact sub_dvd_pow_sub_pow _ _ _
      change (Ideal.Quotient.mk _ (Polynomial.C (a i)) *
        Ideal.Quotient.mk _ (Polynomial.X ^ (p ^ (j - i))) -
        Ideal.Quotient.mk _ (Polynomial.C (b i))) * _ = 0
      rw [← map_mul, ← map_sub, h0, zero_mul]

/-- Evaluation of `fracTrans` on constant polynomials. -/
@[simp]
lemma fracTrans_mk_C {K : Type u} [CommRing K] (p : ℕ) (a b : ℕ → K)
    (ha : ∀ k, a (k + 1) ^ p = a k) (hb : ∀ k, b (k + 1) ^ p = b k) {i j : ℕ} (hij : i ≤ j)
    (c : K) :
    fracTrans p a b ha hb hij (Ideal.Quotient.mk _ (Polynomial.C c)) =
      Ideal.Quotient.mk _ (Polynomial.C c) := by
  simp [fracTrans]

/-- Evaluation of `fracTrans` on the indeterminate `X`. -/
@[simp]
lemma fracTrans_mk_X {K : Type u} [CommRing K] (p : ℕ) (a b : ℕ → K)
    (ha : ∀ k, a (k + 1) ^ p = a k) (hb : ∀ k, b (k + 1) ^ p = b k) {i j : ℕ}
    (hij : i ≤ j) :
    fracTrans p a b ha hb hij (Ideal.Quotient.mk _ Polynomial.X) =
      Ideal.Quotient.mk _ (Polynomial.X ^ (p ^ (j - i))) := by
  simp [fracTrans]

/-- `DirectedSystem` instance for the `p`-power fraction tower transition maps `fracTrans`. -/
lemma fracTrans_directed {K : Type u} [CommRing K] (p : ℕ) (a b : ℕ → K)
    (ha : ∀ k, a (k + 1) ^ p = a k) (hb : ∀ k, b (k + 1) ^ p = b k) :
    DirectedSystem (FracStage a b) (fun _ _ h ↦ fracTrans p a b ha hb h) where
  map_self i x := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | monomial n c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, fracTrans_mk_C,
        fracTrans_mk_X, Nat.sub_self, pow_zero, pow_one]
  map_map k j i hij hjk x := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | monomial n c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, fracTrans_mk_C,
        fracTrans_mk_X, ← pow_mul]
      rw [← mul_assoc, ← pow_add, show k - j + (j - i) = k - i by omega]

/-- If `b` is regular modulo `a` in `K` and `φ : K →+* L` is injective with `φ a * u = φ b`,
then every polynomial `f : Polynomial K` with `eval₂ φ u f = 0` lies in
`Ideal.span {C a * X - C b}`. -/
private lemma ker_eval_frac_eq_span {K : Type u} [CommRing K] {a b : K}
    (hb_mod : IsSMulRegular (K ⧸ Ideal.span {a}) (Ideal.Quotient.mk (Ideal.span {a}) b))
    {L : Type u} [CommRing L] (φ : K →+* L) (hφ_inj : Function.Injective φ) (u : L)
    (hu : φ a * u = φ b) (f : Polynomial K) (hf : Polynomial.eval₂ φ u f = 0) :
    f ∈ Ideal.span {Polynomial.C a * Polynomial.X - Polynomial.C b} := by
  have hstrong : ∀ (d : ℕ) (f : Polynomial K), f.natDegree ≤ d →
      Polynomial.eval₂ φ u f = 0 →
      f ∈ Ideal.span {Polynomial.C a * Polynomial.X - Polynomial.C b} := by
    intro d
    induction d with
    | zero =>
      intro f hdeg hf0
      have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hdeg
      rw [hfC, Polynomial.eval₂_C] at hf0
      have hc0 : f.coeff 0 = 0 := hφ_inj (by rw [hf0, map_zero])
      rw [hfC, hc0, map_zero]
      exact Ideal.zero_mem _
    | succ d ih =>
      intro f hdeg hf0
      let hom : K := ∑ i ∈ Finset.range (d + 2), f.coeff i * b ^ i * a ^ (d + 1 - i)
      have hhom_L : φ hom = φ a ^ (d + 1) * Polynomial.eval₂ φ u f := by
        rw [Polynomial.eval₂_eq_sum_range' φ (Nat.lt_succ_of_le hdeg), Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_le : i ≤ d + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hpow_a : φ a ^ (d + 1) = φ a ^ (d + 1 - i) * φ a ^ i := by
          rw [← pow_add, Nat.sub_add_cancel hi_le]
        rw [map_mul, map_mul, map_pow, map_pow, hpow_a]
        calc φ (f.coeff i) * φ b ^ i * φ a ^ (d + 1 - i)
            = φ (f.coeff i) * (φ a * u) ^ i * φ a ^ (d + 1 - i) := by rw [hu]
          _ = φ a ^ (d + 1 - i) * φ a ^ i * (φ (f.coeff i) * u ^ i) := by rw [mul_pow]; ring
      have hhom_zero : hom = 0 := hφ_inj (by rw [hhom_L, hf0, mul_zero, map_zero])
      have ha_dvd_lead : a ∣ f.coeff (d + 1) * b ^ (d + 1) := by
        have hsplit : hom = (∑ i ∈ Finset.range (d + 1), f.coeff i * b ^ i * a ^ (d + 1 - i)) +
            f.coeff (d + 1) * b ^ (d + 1) := by
          dsimp only [hom]
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
        have hsum_dvd :
            a ∣ ∑ i ∈ Finset.range (d + 1), f.coeff i * b ^ i * a ^ (d + 1 - i) := by
          refine Finset.dvd_sum fun i hi ↦ ?_
          have hpos : 1 ≤ d + 1 - i := by
            have := Finset.mem_range.mp hi; omega
          obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hpos
          rw [ht, pow_succ]
          exact dvd_mul_of_dvd_right (dvd_mul_left a _) _
        obtain ⟨s, hs⟩ := hsum_dvd
        refine ⟨-s, ?_⟩
        rw [hhom_zero, hs] at hsplit
        linear_combination -hsplit
      have ha_dvd_c : a ∣ f.coeff (d + 1) := by
        have hmk : Ideal.Quotient.mk (Ideal.span {a}) (b ^ (d + 1)) *
            Ideal.Quotient.mk (Ideal.span {a}) (f.coeff (d + 1)) = 0 := by
          rw [← map_mul, mul_comm, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          exact ha_dvd_lead
        have hreg_pow : IsSMulRegular (K ⧸ Ideal.span {a})
            (Ideal.Quotient.mk (Ideal.span {a}) (b ^ (d + 1))) := by
          rw [map_pow]; exact hb_mod.pow (d + 1)
        have hmk0 : Ideal.Quotient.mk (Ideal.span {a}) (f.coeff (d + 1)) = 0 :=
          hreg_pow (by dsimp only; rw [smul_eq_mul, smul_eq_mul, mul_zero]; exact hmk)
        exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)
      obtain ⟨c, hc⟩ := ha_dvd_c
      let g := (Polynomial.C a * Polynomial.X - Polynomial.C b) *
        (Polynomial.C c * Polynomial.X ^ d)
      let f' := f - g
      have hf'_deg : f'.natDegree ≤ d := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
        rw [Polynomial.coeff_sub]
        have hgi : g.coeff i = a * c * (if i = d + 1 then 1 else 0) -
            b * c * (if i = d then 1 else 0) := by
          have hg_exp : g = Polynomial.C (a * c) * Polynomial.X ^ (d + 1) -
              Polynomial.C (b * c) * Polynomial.X ^ d := by
            dsimp only [g]
            rw [sub_mul, map_mul, map_mul, pow_succ]
            ring
          rw [hg_exp, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with rfl | hgt
        · have hne : d + 1 ≠ d := Nat.succ_ne_self d
          simp only [hgi, ↓reduceIte, hne, mul_one, mul_zero, sub_zero, hc, sub_self]
        · have hf_i : f.coeff i = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hgt)
          have hne1 : i ≠ d + 1 := ne_of_gt hgt
          have hne2 : i ≠ d := ne_of_gt hi
          simp only [hf_i, hgi, hne1, hne2, ↓reduceIte, mul_zero, sub_self]
      have hf'_eval : Polynomial.eval₂ φ u f' = 0 := by
        dsimp only [f', g]
        rw [Polynomial.eval₂_sub, hf0, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
          Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_C,
          hu, sub_self, zero_mul, sub_zero]
      have hf'_mem : f' ∈ Ideal.span {Polynomial.C a * Polynomial.X - Polynomial.C b} :=
        ih f' hf'_deg hf'_eval
      have hg_mem : g ∈ Ideal.span {Polynomial.C a * Polynomial.X - Polynomial.C b} :=
        Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      have hf_eq : f = f' + g := by dsimp only [f']; ring
      rw [hf_eq]
      exact Ideal.add_mem _ hf'_mem hg_mem
  exact hstrong f.natDegree f le_rfl hf

/-- Untilt an abstract nontrivial char-`p` perfect `(ι (ξ.coeff 0))`-adically complete ring `S`
with `ι (ξ.coeff 0)` regular into a nontrivial `p`-torsion-free integral perfectoid `A`-algebra
`A' := W(S) ⧸ (ξ')` with explicit surjective `mkS : W(S) →+* A'` of kernel `span {ξ'}`. -/
private lemma exists_perfectoid_untilt_of_perfect_complete {p : ℕ} [Fact p.Prime] {A S : Type u}
    [CommRing A] [TauCeti.Perfectoid.IsIntegralPerfectoid p A] [Fact ¬IsUnit (p : A)]
    {ξ : WittVector p (PreTilt A p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta A p) = Ideal.span {ξ})
    [CommRing S] [Nontrivial S] [CharP S p] [PerfectRing S p] (ι : PreTilt A p →+* S)
    (hS_reg : IsSMulRegular S (ι (ξ.coeff 0)))
    (hS_comp : IsAdicComplete (Ideal.span {ι (ξ.coeff 0)}) S) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Nontrivial A') (_ : Algebra A A')
      (_ : TauCeti.Perfectoid.IsIntegralPerfectoid p A') (_ : Fact ¬IsUnit (p : A'))
      (mkS : WittVector p S →+* A'),
      IsSMulRegular A' (p : A') ∧
      Function.Surjective mkS ∧
      RingHom.ker mkS = Ideal.span {WittVector.map ι ξ} ∧
      (∀ v : WittVector p (PreTilt A p),
        mkS (WittVector.map ι v) = algebraMap A A' (WittVector.fontaineTheta A p v)) := by
  let S₀ := PreTilt A p
  let tS : S := ι (ξ.coeff 0)
  have : IsAdicComplete (Ideal.span {tS}) S := hS_comp
  obtain ⟨_, hξ_dist, eA, heA_mk⟩ :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.untilt_converse_of_ker_fontaineTheta_eq_span hξ
  let ξ' : WittVector p S := WittVector.map ι ξ
  have hξ'_coeff0 : ξ'.coeff 0 = tS := WittVector.map_coeff ι ξ 0
  have hξ'_dist : ξ'.IsDistinguished := by
    rw [WittVector.isDistinguished_iff, WittVector.map_coeff]
    exact (WittVector.isDistinguished_iff.mp hξ_dist).map ι
  have hξ'_rad : ξ'.coeff 0 ∈ (Ideal.span {tS}).radical := by
    rw [hξ'_coeff0]; exact Ideal.le_radical (Ideal.subset_span rfl)
  let A' := WittVector p S ⧸ Ideal.span {ξ'}
  have : IsAdicComplete (Ideal.span {ξ'.coeff 0}) S := hξ'_coeff0.symm ▸ hS_comp
  have hA'_perf : TauCeti.Perfectoid.IsIntegralPerfectoid p A' :=
    hξ'_dist.isIntegralPerfectoid_quotient
  have hA'_notUnit : Fact ¬IsUnit (p : A') :=
    hξ'_dist.fact_not_isUnit_natCast_quotient hξ'_rad
  have hA'_nt : Nontrivial A' := by
    have : Nontrivial (ModP A' p) := inferInstance
    obtain ⟨x, y, hxy⟩ := exists_pair_ne (ModP A' p)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨⟨a, b, fun hab ↦ hxy (by rw [hab])⟩⟩
  have hA'_reg : IsSMulRegular A' (p : A') := by
    have hteich_nzd :
        Ideal.Quotient.mk (Ideal.span {ξ'}) (WittVector.teichmuller p tS) ∈ A'⁰ :=
      hξ'_dist.mk_teichmuller_mem_nonZeroDivisors hξ'_rad
        (nonZeroDivisorsLeft_eq_nonZeroDivisors (M₀ := S) ▸
          hS_reg.isLeftRegular.mem_nonZeroDivisorsLeft)
    obtain ⟨u', hu'⟩ := WittVector.isDistinguished_iff_exists_unit.mp hξ'_dist
    have hrel : Ideal.Quotient.mk (Ideal.span {ξ'}) (WittVector.teichmuller p tS) =
        -(Ideal.Quotient.mk (Ideal.span {ξ'}) (u' : WittVector p S)) * (p : A') := by
      have h0 : Ideal.Quotient.mk (Ideal.span {ξ'})
          (WittVector.teichmuller p tS + (p : WittVector p S) * (u' : WittVector p S)) = 0 := by
        rw [← hξ'_coeff0, ← hu']
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [map_add, map_mul, map_natCast, add_eq_zero_iff_eq_neg] at h0
      rw [h0, neg_mul, mul_comm]
    intro x y hxy
    have hp0 : (p : A') * (x - y) = 0 := by
      rw [mul_sub, sub_eq_zero]
      simpa only [smul_eq_mul] using hxy
    suffices x - y = 0 from sub_eq_zero.mp this
    refine mem_nonZeroDivisors_iff_left.mp hteich_nzd (x - y) ?_
    rw [hrel, mul_assoc, hp0, mul_zero]
  let mapAA' : A →+* A' :=
    (Ideal.Quotient.lift (Ideal.span {ξ})
      ((Ideal.Quotient.mk (Ideal.span {ξ'})).comp (WittVector.map ι))
      fun w hw ↦ by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hw
        rw [RingHom.comp_apply, map_mul, map_mul]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl :
          ξ' ∈ Ideal.span {ξ'})).symm ▸ by rw [zero_mul]).comp eA.symm.toRingHom
  let _ : Algebra A A' := mapAA'.toAlgebra
  have hker : RingHom.ker (Ideal.Quotient.mk (Ideal.span {ξ'})) = Ideal.span {ξ'} :=
    Ideal.mk_ker
  refine ⟨A', inferInstance, hA'_nt, inferInstance, hA'_perf, hA'_notUnit,
    Ideal.Quotient.mk (Ideal.span {ξ'}), hA'_reg, Ideal.Quotient.mk_surjective, hker,
    fun v ↦ ?_⟩
  change Ideal.Quotient.mk (Ideal.span {ξ'}) (WittVector.map ι v) =
    mapAA' (WittVector.fontaineTheta A p v)
  rw [← heA_mk v]
  simp only [mapAA', RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.symm_apply_apply]
  rfl

/-- Untilting commutes with raising iterated inverse-Frobenius roots to the `p`-th power. -/
lemma untilt_frob_symm_pow {p : ℕ} [Fact p.Prime] {A' : Type u} [CommRing A']
    [TauCeti.Perfectoid.IsIntegralPerfectoid p A'] [Fact ¬IsUnit (p : A')]
    (s : PreTilt A' p) (k : ℕ) :
    (((_root_.frobeniusEquiv (PreTilt A' p) p).symm^[k + 1] s).untilt) ^ p =
      ((_root_.frobeniusEquiv (PreTilt A' p) p).symm^[k] s).untilt := by
  rw [← map_pow, Function.iterate_succ_apply', frobeniusEquiv_symm_pow_p]

/-- Raising the `m`-th power of an untilted iterated inverse-Frobenius root to the `p`-th power. -/
lemma untilt_frob_symm_pow_pow {p : ℕ} [Fact p.Prime] {A' : Type u} [CommRing A']
    [TauCeti.Perfectoid.IsIntegralPerfectoid p A'] [Fact ¬IsUnit (p : A')]
    (s : PreTilt A' p) (m k : ℕ) :
    ((((_root_.frobeniusEquiv (PreTilt A' p) p).symm^[k + 1] s).untilt) ^ m) ^ p =
      (((_root_.frobeniusEquiv (PreTilt A' p) p).symm^[k] s).untilt) ^ m := by
  rw [← pow_mul, mul_comm m p, pow_mul, untilt_frob_symm_pow]

/-- Algebraic properties of the characteristic-`p` `p`-power fraction limit `T_m`:
`CharP T_m p`, `PerfectRing T_m p`, `ι_Tm w`-regularity, and `¬ IsUnit (ι_Tm w)`. -/
private lemma fracTower_charP_properties {p : ℕ} [Fact p.Prime] {S' : Type u}
    [CommRing S'] [CharP S' p] [PerfectRing S' p]
    {w g_tilt : S'} (hw_reg : IsSMulRegular S' w) (hw_comp : IsAdicComplete (Ideal.span {w}) S')
    (hS'w_nt : Nontrivial (S' ⧸ Ideal.span {w}))
    (hg_mod : IsSMulRegular (S' ⧸ Ideal.span {w}) (Ideal.Quotient.mk (Ideal.span {w}) g_tilt))
    {m : ℕ} (hm : 1 ≤ m)
    {g_k w_k : ℕ → S'}
    (hg_k : g_k = fun k ↦ (_root_.frobeniusEquiv S' p).symm^[k] g_tilt)
    (hw_k : w_k = fun k ↦ (_root_.frobeniusEquiv S' p).symm^[k] w)
    (hgk_pow : ∀ k, g_k (k + 1) ^ p = g_k k)
    (hwk_pow : ∀ k, ((w_k (k + 1)) ^ m) ^ p = (w_k k) ^ m) :
    let T_m := Ring.DirectLimit (FracStage g_k (fun k ↦ (w_k k) ^ m))
      (fun _ _ h ↦ fracTrans p g_k (fun k ↦ (w_k k) ^ m) hgk_pow hwk_pow h)
    let ι_Tm : S' →+* T_m :=
      (Ring.DirectLimit.of (FracStage g_k (fun k ↦ (w_k k) ^ m))
        (fun _ _ h ↦ fracTrans p g_k (fun k ↦ (w_k k) ^ m) hgk_pow hwk_pow h) 0).comp
        ((Ideal.Quotient.mk _).comp Polynomial.C)
    CharP T_m p ∧ PerfectRing T_m p ∧ IsSMulRegular T_m (ι_Tm w) ∧ ¬ IsUnit (ι_Tm w) := by
  subst hg_k hw_k
  intro T_m ι_Tm
  have hreg_all := regular_pair_of_perfect_complete hw_reg hw_comp hg_mod
  have : DirectedSystem (FracStage (fun k ↦ (_root_.frobeniusEquiv S' p).symm^[k] g_tilt)
      (fun k ↦ ((_root_.frobeniusEquiv S' p).symm^[k] w) ^ m))
      (fun _ _ h ↦ fracTrans p _ _ hgk_pow hwk_pow h) :=
    fracTrans_directed p _ _ hgk_pow hwk_pow
  let g_k (k : ℕ) : S' := (_root_.frobeniusEquiv S' p).symm^[k] g_tilt
  let w_k (k : ℕ) : S' := (_root_.frobeniusEquiv S' p).symm^[k] w
  let ofTm (k : ℕ) : FracStage g_k (fun k ↦ (w_k k) ^ m) k →+* T_m :=
    Ring.DirectLimit.of _ _ k
  have hι_Tm_stage : ∀ (k : ℕ) (s : S'),
      ofTm k (Ideal.Quotient.mk _ (Polynomial.C s)) = ι_Tm s := fun k s ↦ by
    have h0k : (0 : ℕ) ≤ k := Nat.zero_le k
    dsimp only [ι_Tm, RingHom.comp_apply, ofTm]
    rw [← Ring.DirectLimit.of_f (G := FracStage g_k (fun j ↦ (w_k j) ^ m))
      (f := fun _ _ h ↦ fracTrans p g_k (fun j ↦ (w_k j) ^ m) hgk_pow hwk_pow h) h0k,
      fracTrans_mk_C]
  -- Embed `T_m` injectively into `Localization.Away g_tilt`.
  let Lg := Localization.Away g_tilt
  have hg_reg : IsSMulRegular S' g_tilt := (hreg_all 0 m).1
  have hsub_nzd : Submonoid.powers g_tilt ≤ S'⁰ := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_iff_left.mpr fun x hx ↦
      hg_reg.pow n (by simpa only [smul_eq_mul, mul_zero] using hx)
  have hLg_inj : Function.Injective (algebraMap S' Lg) := IsLocalization.injective Lg hsub_nzd
  have hgk_unit_Lg : ∀ k : ℕ, IsUnit (algebraMap S' Lg (g_k k)) := fun k ↦ by
    have hg_u : IsUnit (algebraMap S' Lg g_tilt) := IsLocalization.Away.algebraMap_isUnit g_tilt
    have hpow : (algebraMap S' Lg (g_k k)) ^ (p ^ k) = algebraMap S' Lg g_tilt := by
      have h1 := pow_p_iter_eq p g_k hgk_pow 0 k (Nat.zero_le k)
      rw [Nat.sub_zero] at h1
      rw [← map_pow, h1]
      rfl
    exact isUnit_of_dvd_unit
      (dvd_pow_self _ (Nat.ne_of_gt (Nat.one_le_pow k p (Fact.out : p.Prime).pos)))
      (hpow.symm ▸ hg_u)
  let invGk (k : ℕ) : Lg := ((hgk_unit_Lg k).unit⁻¹ : Lgˣ)
  have hinvGk : ∀ k : ℕ, algebraMap S' Lg (g_k k) * invGk k = 1 := fun k ↦ by
    dsimp only [invGk]
    exact (hgk_unit_Lg k).mul_val_inv
  let toLgStage (k : ℕ) : FracStage g_k (fun j ↦ (w_k j) ^ m) k →+* Lg :=
    Ideal.Quotient.lift _
      (Polynomial.eval₂RingHom (algebraMap S' Lg) (algebraMap S' Lg ((w_k k) ^ m) * invGk k))
      fun f hf ↦ by
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
        rw [map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub,
          Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X]
        have hcancel : algebraMap S' Lg (g_k k) * (algebraMap S' Lg ((w_k k) ^ m) * invGk k) =
            algebraMap S' Lg ((w_k k) ^ m) := by
          rw [mul_left_comm, hinvGk, mul_one]
        rw [hcancel, sub_self, zero_mul]
  have htoLg_compat : ∀ (i j : ℕ) (hij : i ≤ j) (x : FracStage g_k (fun k ↦ (w_k k) ^ m) i),
      toLgStage j (fracTrans p g_k (fun k ↦ (w_k k) ^ m) hgk_pow hwk_pow hij x) =
        toLgStage i x := by
    intro i j hij x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | monomial n c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, fracTrans_mk_C,
        fracTrans_mk_X]
      have hC : ∀ k, toLgStage k (Ideal.Quotient.mk _ (Polynomial.C c)) = algebraMap S' Lg c :=
        fun _ ↦ by simp [toLgStage]
      rw [hC j, hC i]
      congr 2
      have hX : ∀ k, toLgStage k (Ideal.Quotient.mk _ Polynomial.X) =
          algebraMap S' Lg ((w_k k) ^ m) * invGk k := fun _ ↦ by simp [toLgStage]
      rw [hX j, hX i]
      apply (hgk_unit_Lg i).mul_left_cancel
      have hgi_pow : algebraMap S' Lg (g_k i) = algebraMap S' Lg (g_k j) ^ (p ^ (j - i)) := by
        rw [← map_pow, pow_p_iter_eq p g_k hgk_pow i j hij]
      have hwi_pow : algebraMap S' Lg ((w_k i) ^ m) =
          algebraMap S' Lg ((w_k j) ^ m) ^ (p ^ (j - i)) := by
        rw [← map_pow, pow_p_iter_eq p (fun k ↦ (w_k k) ^ m) hwk_pow i j hij]
      have hL : algebraMap S' Lg (g_k j) ^ (p ^ (j - i)) *
          (algebraMap S' Lg ((w_k j) ^ m) * invGk j) ^ (p ^ (j - i)) =
          algebraMap S' Lg ((w_k j) ^ m) ^ (p ^ (j - i)) := by
        rw [← mul_pow, mul_left_comm, hinvGk, mul_one]
      have hR : algebraMap S' Lg (g_k i) * (algebraMap S' Lg ((w_k i) ^ m) * invGk i) =
          algebraMap S' Lg ((w_k i) ^ m) := by
        rw [mul_left_comm, hinvGk, mul_one]
      rw [hR, hgi_pow, hL, hwi_pow]
  let toLg : T_m →+* Lg := Ring.DirectLimit.lift _ _ Lg toLgStage htoLg_compat
  have htoLg_inj : Function.Injective toLg := by
    refine (injective_iff_map_eq_zero toLg).mpr fun x hx ↦ ?_
    obtain ⟨k, y, rfl⟩ := Ring.DirectLimit.exists_of x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hf0 : Polynomial.eval₂ (algebraMap S' Lg)
        (algebraMap S' Lg ((w_k k) ^ m) * invGk k) f = 0 := by
      have h1 := hx
      dsimp only [toLg] at h1
      rw [Ring.DirectLimit.lift_of] at h1
      dsimp only [toLgStage] at h1
      rw [Ideal.Quotient.lift_mk, Polynomial.coe_eval₂RingHom] at h1
      exact h1
    have hmul_u : algebraMap S' Lg (g_k k) * (algebraMap S' Lg ((w_k k) ^ m) * invGk k) =
        algebraMap S' Lg ((w_k k) ^ m) := by
      rw [mul_left_comm, hinvGk, mul_one]
    have hmem := ker_eval_frac_eq_span (hreg_all k m).2
      (algebraMap S' Lg) hLg_inj _ hmul_u f hf0
    let gen : Polynomial S' := Polynomial.C (g_k k) * Polynomial.X - Polynomial.C ((w_k k) ^ m)
    have hmk0 : Ideal.Quotient.mk (Ideal.span {gen}) f = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [hmk0, map_zero]
  have hLg_charP : CharP Lg p := ⟨fun n ↦ by
    rw [← map_natCast (algebraMap S' Lg), ← map_zero (algebraMap S' Lg), hLg_inj.eq_iff,
      CharP.cast_eq_zero_iff S' p]⟩
  have hTm_charP : CharP T_m p := ⟨fun n ↦ by
    rw [← htoLg_inj.eq_iff, map_natCast, map_zero, CharP.cast_eq_zero_iff Lg p]⟩
  have hTm_perf : PerfectRing T_m p := by
    have hLg_red : ∀ x : Lg, x ^ p = 0 → x = 0 := by
      intro x hx
      obtain ⟨⟨a, ⟨_, N, rfl⟩⟩, hsurj⟩ :=
        IsLocalization.surj (Submonoid.powers g_tilt) x
      dsimp only at hsurj
      have hap : a ^ p = 0 := hLg_inj (by
        rw [map_pow, map_zero, ← hsurj, mul_pow, hx, zero_mul])
      have ha0 : a = 0 := injective_frobenius S' p (by rw [frobenius_def, frobenius_def, hap,
        zero_pow (Fact.out : p.Prime).ne_zero])
      have hxu : x * algebraMap S' Lg g_tilt ^ N = 0 := by
        rw [← map_pow, hsurj, ha0, map_zero]
      exact ((IsLocalization.Away.algebraMap_isUnit (S := Lg) g_tilt).pow N).mul_right_cancel
        (by rw [zero_mul]; exact hxu)
    have hbi : Function.Bijective (frobenius T_m p) := by
      constructor
      · intro x y hxy
        rw [frobenius_def, frobenius_def] at hxy
        have h0 : (toLg (x - y)) ^ p = 0 := by
          rw [← map_pow, sub_pow_char, sub_eq_zero.mpr hxy, map_zero]
        exact sub_eq_zero.mp (htoLg_inj (by rw [map_zero]; exact hLg_red _ h0))
      · intro x
        obtain ⟨k, y, rfl⟩ := Ring.DirectLimit.exists_of x
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
        induction f using Polynomial.induction_on' with
        | add f₁ f₂ h₁ h₂ =>
          obtain ⟨a₁, ha₁⟩ := h₁
          obtain ⟨a₂, ha₂⟩ := h₂
          exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂, ← map_add, ← map_add]⟩
        | monomial n c =>
          obtain ⟨d, hd⟩ := surjective_frobenius S' p c
          rw [frobenius_def] at hd
          refine ⟨ι_Tm d * (ofTm (k + 1) (Ideal.Quotient.mk _ Polynomial.X)) ^ n, ?_⟩
          rw [frobenius_def, mul_pow, ← map_pow, hd, ← hι_Tm_stage k c, ← pow_mul,
            mul_comm n p, pow_mul]
          have hstep : ofTm (k + 1) (Ideal.Quotient.mk _ Polynomial.X) ^ p =
              ofTm k (Ideal.Quotient.mk _ Polynomial.X) := by
            have hle : k ≤ k + 1 := Nat.le_succ k
            rw [← map_pow, ← map_pow,
              ← Ring.DirectLimit.of_f (G := FracStage g_k (fun j ↦ (w_k j) ^ m))
              (f := fun _ _ h ↦ fracTrans p g_k (fun j ↦ (w_k j) ^ m) hgk_pow hwk_pow h) hle,
              fracTrans_mk_X, Nat.add_sub_cancel_left, pow_one]
          rw [hstep, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
            Polynomial.C_mul_X_pow_eq_monomial]
    exact ⟨hbi⟩
  have hTm_w_reg : IsSMulRegular T_m (ι_Tm w) := by
    intro x y hxy
    apply htoLg_inj
    have hcomp : toLg (ι_Tm w) = algebraMap S' Lg w := by
      dsimp only [ι_Tm, RingHom.comp_apply, ofTm, toLg]
      rw [Ring.DirectLimit.lift_of]
      dsimp only [toLgStage]
      rw [Ideal.Quotient.lift_mk, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    have hw_Lg_reg : IsSMulRegular Lg (algebraMap S' Lg w) := by
      intro a b hab
      obtain ⟨⟨s₁, ⟨_, N₁, rfl⟩⟩, hs₁⟩ :=
        IsLocalization.surj (Submonoid.powers g_tilt) a
      obtain ⟨⟨s₂, ⟨_, N₂, rfl⟩⟩, hs₂⟩ :=
        IsLocalization.surj (Submonoid.powers g_tilt) b
      dsimp only at hs₁ hs₂
      have heq_S : g_tilt ^ N₂ * s₁ = g_tilt ^ N₁ * s₂ := by
        apply hw_reg
        apply hLg_inj
        change algebraMap S' Lg (w * (g_tilt ^ N₂ * s₁)) =
          algebraMap S' Lg (w * (g_tilt ^ N₁ * s₂))
        rw [map_mul, map_mul, map_mul, map_mul, ← hs₁, ← hs₂]
        have hab' : algebraMap S' Lg w * a = algebraMap S' Lg w * b := hab
        calc algebraMap S' Lg w *
              (algebraMap S' Lg (g_tilt ^ N₂) * (a * algebraMap S' Lg (g_tilt ^ N₁)))
            = (algebraMap S' Lg w * a) * algebraMap S' Lg (g_tilt ^ N₂) *
                algebraMap S' Lg (g_tilt ^ N₁) := by ring
          _ = (algebraMap S' Lg w * b) * algebraMap S' Lg (g_tilt ^ N₂) *
                algebraMap S' Lg (g_tilt ^ N₁) := by rw [hab']
          _ = algebraMap S' Lg w * (algebraMap S' Lg (g_tilt ^ N₁) *
                (b * algebraMap S' Lg (g_tilt ^ N₂))) := by ring
      have hu12 : IsUnit (algebraMap S' Lg (g_tilt ^ N₁) * algebraMap S' Lg (g_tilt ^ N₂)) := by
        rw [map_pow, map_pow]
        exact ((IsLocalization.Away.algebraMap_isUnit (S := Lg) g_tilt).pow N₁).mul
          ((IsLocalization.Away.algebraMap_isUnit (S := Lg) g_tilt).pow N₂)
      apply hu12.mul_right_cancel
      have h1 := congrArg (algebraMap S' Lg) heq_S
      rw [map_mul, map_mul, ← hs₁, ← hs₂] at h1
      calc a * (algebraMap S' Lg (g_tilt ^ N₁) * algebraMap S' Lg (g_tilt ^ N₂))
          = algebraMap S' Lg (g_tilt ^ N₂) * (a * algebraMap S' Lg (g_tilt ^ N₁)) := by ring
        _ = algebraMap S' Lg (g_tilt ^ N₁) * (b * algebraMap S' Lg (g_tilt ^ N₂)) := h1
        _ = b * (algebraMap S' Lg (g_tilt ^ N₁) * algebraMap S' Lg (g_tilt ^ N₂)) := by ring
    apply hw_Lg_reg
    change algebraMap S' Lg w * toLg x = algebraMap S' Lg w * toLg y
    rw [← hcomp, ← map_mul, ← map_mul]
    exact congrArg toLg hxy
  have hTm_w_notUnit : ¬ IsUnit (ι_Tm w) := by
    rintro ⟨u, hu⟩
    obtain ⟨k₀, y₀, hy₀⟩ := Ring.DirectLimit.exists_of ((u⁻¹ : T_mˣ) : T_m)
    have hzero : ofTm k₀ (Ideal.Quotient.mk _ (Polynomial.C w) * y₀ - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hι_Tm_stage k₀ w, hy₀, ← hu, Units.mul_inv, sub_self]
    obtain ⟨k₁, hk₀₁, hk₁⟩ := Ring.DirectLimit.of.zero_exact hzero
    have hk_eq : Ideal.Quotient.mk _ (Polynomial.C w) *
        fracTrans p g_k (fun j ↦ (w_k j) ^ m) hgk_pow hwk_pow hk₀₁ y₀ = 1 := by
      rw [map_sub, map_one, map_mul, fracTrans_mk_C] at hk₁
      exact sub_eq_zero.mp hk₁
    -- Map `FracStage k₁ →+* S' ⧸ (w_k k₁)` sending `X ↦ 0`.
    let eval0 : FracStage g_k (fun j ↦ (w_k j) ^ m) k₁ →+* S' ⧸ Ideal.span {w_k k₁} :=
      Ideal.Quotient.lift _
        (Polynomial.eval₂RingHom (Ideal.Quotient.mk (Ideal.span {w_k k₁})) 0)
        fun f hf ↦ by
          obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
          rw [map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub,
            Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C,
            Polynomial.eval₂_X, mul_zero, zero_sub, map_pow,
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl :
              w_k k₁ ∈ Ideal.span {w_k k₁}),
            zero_pow (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hm)), neg_zero, zero_mul]
    have h01 : (0 : S' ⧸ Ideal.span {w_k k₁}) = 1 := by
      have h1 := congrArg eval0 hk_eq
      rw [map_mul, map_one] at h1
      have hw0 : eval0 (Ideal.Quotient.mk _ (Polynomial.C w)) = 0 := by
        dsimp only [eval0]
        rw [Ideal.Quotient.lift_mk, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        have hw_pow : w = (w_k k₁) ^ (p ^ k₁) := by
          have h := pow_p_iter_eq p w_k (fun j ↦ by
            dsimp only [w_k]; rw [Function.iterate_succ_apply', frobeniusEquiv_symm_pow_p])
            0 k₁ (Nat.zero_le k₁)
          rw [Nat.sub_zero] at h
          exact h.symm
        rw [hw_pow, map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl :
          w_k k₁ ∈ Ideal.span {w_k k₁}),
          zero_pow (Nat.ne_of_gt (Nat.pow_pos (Fact.out : p.Prime).pos))]
      rw [hw0, zero_mul] at h1
      exact h1
    let e : S' ≃+* S' := (_root_.frobeniusEquiv S' p) ^ k₁
    have he_w : e (w_k k₁) = w := by
      have he_eq : ∀ s : S', e s = s ^ (p ^ k₁) := by
        intro s
        change ((_root_.frobeniusEquiv S' p) ^ k₁) s = s ^ (p ^ k₁)
        clear h01 hk_eq hk₁ hk₀₁ eval0
        induction k₁ with
        | zero => simp
        | succ n ih =>
          rw [pow_succ']
          change (_root_.frobeniusEquiv S' p) (((_root_.frobeniusEquiv S' p) ^ n) s) =
            s ^ (p ^ (n + 1))
          rw [ih]
          change (s ^ (p ^ n)) ^ p = s ^ (p ^ (n + 1))
          rw [← pow_mul, pow_succ]
      rw [he_eq]
      have h := pow_p_iter_eq p w_k (fun j ↦ by
        dsimp only [w_k]; rw [Function.iterate_succ_apply', frobeniusEquiv_symm_pow_p])
        0 k₁ (Nat.zero_le k₁)
      rw [Nat.sub_zero] at h
      exact h
    let eQ : (S' ⧸ Ideal.span {w_k k₁}) ≃+* (S' ⧸ Ideal.span {w}) :=
      Ideal.quotientEquiv _ _ e (by
        rw [Ideal.map_span, Set.image_singleton]
        change Ideal.span {w} = Ideal.span {e (w_k k₁)}
        rw [he_w])
    have : (0 : S' ⧸ Ideal.span {w}) = 1 := by
      rw [← map_zero eQ, h01, map_one]
    exact zero_ne_one this
  exact ⟨hTm_charP, hTm_perf, hTm_w_reg, hTm_w_notUnit⟩

/-- Uncompleted characteristic-`p` fraction limit `T_m` equipped with the relation
`ι_Tm g_tilt * X0 = (ι_Tm (ξ.coeff 0)) ^ m` and the mod-`p` comparison map
`f₀ : T_m →+* C_inf ⧸ (p)`. -/
private lemma exists_charP_fraction_limit {p : ℕ} [Fact p.Prime] {A' : Type u}
    [CommRing A'] [TauCeti.Perfectoid.IsIntegralPerfectoid p A']
    [Fact ¬IsUnit (p : A')] (hA'p : IsSMulRegular A' (p : A'))
    {ξ : WittVector p (PreTilt A' p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta A' p) = Ideal.span {ξ})
    {g_tilt : PreTilt A' p}
    (hg_mod : IsSMulRegular (PreTilt A' p ⧸ Ideal.span {ξ.coeff 0})
      (Ideal.Quotient.mk (Ideal.span {ξ.coeff 0}) g_tilt))
    {m : ℕ} (hm : 1 ≤ m) :
    let w_k (k : ℕ) : PreTilt A' p :=
      (_root_.frobeniusEquiv (PreTilt A' p) p).symm^[k] (ξ.coeff 0)
    let g_k (k : ℕ) : PreTilt A' p :=
      (_root_.frobeniusEquiv (PreTilt A' p) p).symm^[k] g_tilt
    let ϖ_k (k : ℕ) : A' := (w_k k).untilt
    let g_r (k : ℕ) : A' := (g_k k).untilt
    let C_inf := Ring.DirectLimit (FracStage g_r (fun k ↦ (ϖ_k k) ^ m))
      (fun _ _ h ↦ fracTrans p g_r (fun k ↦ (ϖ_k k) ^ m)
        (untilt_frob_symm_pow g_tilt) (untilt_frob_symm_pow_pow (ξ.coeff 0) m) h)
    let ι_C : A' →+* C_inf :=
      (Ring.DirectLimit.of (FracStage g_r (fun k ↦ (ϖ_k k) ^ m))
        (fun _ _ h ↦ fracTrans p g_r (fun k ↦ (ϖ_k k) ^ m)
          (untilt_frob_symm_pow g_tilt) (untilt_frob_symm_pow_pow (ξ.coeff 0) m) h) 0).comp
        ((Ideal.Quotient.mk _).comp Polynomial.C)
    ∃ (T_m : Type u) (_ : CommRing T_m) (_ : CharP T_m p) (_ : PerfectRing T_m p)
      (ι_Tm : PreTilt A' p →+* T_m) (X0 : T_m)
      (f₀ : T_m →+* C_inf ⧸ Ideal.span {(p : C_inf)}),
      IsSMulRegular T_m (ι_Tm (ξ.coeff 0)) ∧
      ¬ IsUnit (ι_Tm (ξ.coeff 0)) ∧
      ι_Tm g_tilt * X0 = (ι_Tm (ξ.coeff 0)) ^ m ∧
      ∀ s : PreTilt A' p,
        f₀ (ι_Tm s) = Ideal.Quotient.mk (Ideal.span {(p : C_inf)}) (ι_C s.untilt) := by
  intro w_k g_k ϖ_k g_r C_inf ι_C
  have hgr_pow : ∀ k, g_r (k + 1) ^ p = g_r k := untilt_frob_symm_pow g_tilt
  have hϖm_pow : ∀ k, ((ϖ_k (k + 1)) ^ m) ^ p = (ϖ_k k) ^ m :=
    untilt_frob_symm_pow_pow (ξ.coeff 0) m
  let S' := PreTilt A' p
  let w : S' := ξ.coeff 0
  obtain ⟨hw_comp, hξ_dist, eA', _⟩ :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.untilt_converse_of_ker_fontaineTheta_eq_span hξ
  have hw_reg : IsSMulRegular S' w :=
    isSMulRegular_coeff_zero_of_ker_fontaineTheta hA'p hξ
  have hS'w_nt : Nontrivial (S' ⧸ Ideal.span {w}) := by
    have : Nontrivial (ModP A' p) := inferInstance
    have hmap : (Ideal.span {ξ}).map (WittVector.constantCoeff : WittVector p S' →+* S') =
        Ideal.span {w} := by
      rw [Ideal.map_span, Set.image_singleton, WittVector.constantCoeff_apply]
    let eMod : ModP (WittVector p S' ⧸ Ideal.span {ξ}) p ≃+* S' ⧸ Ideal.span {w} :=
      (Ideal.span {ξ}).wittVectorQuotientPEquiv.trans (Ideal.quotEquivOfEq hmap)
    let hModA : ModP (WittVector p S' ⧸ Ideal.span {ξ}) p ≃+* ModP A' p :=
      Ideal.quotientEquiv _ _ eA' (by rw [Ideal.map_span, Set.image_singleton, map_natCast])
    exact (hModA.symm.trans eMod).symm.toEquiv.nontrivial
  have hgk_pow : ∀ k, g_k (k + 1) ^ p = g_k k := fun k ↦ by
    dsimp only [g_k]; rw [Function.iterate_succ_apply', frobeniusEquiv_symm_pow_p]
  have hwk_pow : ∀ k, ((w_k (k + 1)) ^ m) ^ p = (w_k k) ^ m := fun k ↦ by
    dsimp only [w_k]; rw [← pow_mul, mul_comm m p, pow_mul, Function.iterate_succ_apply',
      frobeniusEquiv_symm_pow_p]
  have : DirectedSystem (FracStage g_k (fun k ↦ (w_k k) ^ m))
      (fun _ _ h ↦ fracTrans p g_k (fun k ↦ (w_k k) ^ m) hgk_pow hwk_pow h) :=
    fracTrans_directed p g_k (fun k ↦ (w_k k) ^ m) hgk_pow hwk_pow
  have : DirectedSystem (FracStage g_r (fun k ↦ (ϖ_k k) ^ m))
      (fun _ _ h ↦ fracTrans p g_r (fun k ↦ (ϖ_k k) ^ m) hgr_pow hϖm_pow h) :=
    fracTrans_directed p g_r (fun k ↦ (ϖ_k k) ^ m) hgr_pow hϖm_pow
  let T_m := Ring.DirectLimit (FracStage g_k (fun k ↦ (w_k k) ^ m))
    (fun _ _ h ↦ fracTrans p g_k (fun k ↦ (w_k k) ^ m) hgk_pow hwk_pow h)
  let ofTm (k : ℕ) : FracStage g_k (fun k ↦ (w_k k) ^ m) k →+* T_m :=
    Ring.DirectLimit.of _ _ k
  let ι_Tm : S' →+* T_m := (ofTm 0).comp ((Ideal.Quotient.mk _).comp Polynomial.C)
  obtain ⟨hTm_charP, hTm_perf, hTm_w_reg, hTm_w_notUnit⟩ :=
    fracTower_charP_properties hw_reg hw_comp hS'w_nt hg_mod hm rfl rfl hgk_pow hwk_pow
  let X0 : T_m := ofTm 0 (Ideal.Quotient.mk _ Polynomial.X)
  have hmul_Tm : ι_Tm g_tilt * X0 = (ι_Tm w) ^ m := by
    change ofTm 0 (Ideal.Quotient.mk _ (Polynomial.C (g_k 0))) *
        ofTm 0 (Ideal.Quotient.mk _ Polynomial.X) =
      (ofTm 0 (Ideal.Quotient.mk _ (Polynomial.C (w_k 0)))) ^ m
    rw [← map_mul, ← map_mul, ← map_pow, ← map_pow, ← map_pow]
    congr 1
    apply Ideal.Quotient.eq.mpr
    exact Ideal.subset_span rfl
  let ofC (k : ℕ) : FracStage g_r (fun j ↦ (ϖ_k j) ^ m) k →+* C_inf :=
    Ring.DirectLimit.of _ _ k
  have hι_C_stage : ∀ (k : ℕ) (x : A'),
      ofC k (Ideal.Quotient.mk _ (Polynomial.C x)) = ι_C x := fun k x ↦ by
    have h0k : (0 : ℕ) ≤ k := Nat.zero_le k
    dsimp only [ι_C, RingHom.comp_apply, ofC]
    rw [← Ring.DirectLimit.of_f (G := FracStage g_r (fun j ↦ (ϖ_k j) ^ m))
      (f := fun _ _ h ↦ fracTrans p g_r (fun j ↦ (ϖ_k j) ^ m) hgr_pow hϖm_pow h) h0k,
      fracTrans_mk_C]
  let mkCp : C_inf →+* C_inf ⧸ Ideal.span {(p : C_inf)} := Ideal.Quotient.mk _
  let φ_S : S' →+* C_inf ⧸ Ideal.span {(p : C_inf)} :=
    (Ideal.quotientMap (Ideal.span {(p : C_inf)}) ι_C fun a ha ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [Ideal.mem_comap, map_mul, map_natCast]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)).comp (PreTilt.coeff 0)
  have hφ_S_eq : ∀ s : S', φ_S s = mkCp (ι_C s.untilt) := fun s ↦ by
    have hc : PreTilt.coeff 0 s = Ideal.Quotient.mk (Ideal.span {(p : A')}) s.untilt := by
      rw [← WittVector.fontaineTheta_teichmuller (R := A') (p := p) s,
        WittVector.mk_fontaineTheta, WittVector.teichmuller_coeff_zero]
    dsimp only [φ_S, RingHom.comp_apply]
    rw [hc]; rfl
  let fStage (k : ℕ) :
      FracStage g_k (fun j ↦ (w_k j) ^ m) k →+* C_inf ⧸ Ideal.span {(p : C_inf)} :=
    Ideal.Quotient.lift _
      (Polynomial.eval₂RingHom φ_S (mkCp (ofC k (Ideal.Quotient.mk _ Polynomial.X))))
      fun q hq ↦ by
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq
        have hwm : ((w_k k) ^ m).untilt = (ϖ_k k) ^ m := map_pow _ _ _
        rw [map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub,
          Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X,
          hφ_S_eq, hφ_S_eq, hwm, ← hι_C_stage k (g_r k), ← hι_C_stage k ((ϖ_k k) ^ m),
          ← map_mul, ← map_sub, ← map_mul, ← map_sub, ← map_mul, ← map_sub]
        have h0 : Ideal.Quotient.mk
            (Ideal.span {Polynomial.C (g_r k) * Polynomial.X - Polynomial.C ((ϖ_k k) ^ m)})
            (Polynomial.C (g_r k) * Polynomial.X - Polynomial.C ((ϖ_k k) ^ m)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        rw [h0, map_zero, map_zero, zero_mul]
  have hfStage_compat : ∀ (i j : ℕ) (hij : i ≤ j)
      (x : FracStage g_k (fun k ↦ (w_k k) ^ m) i),
      fStage j (fracTrans p g_k (fun k ↦ (w_k k) ^ m) hgk_pow hwk_pow hij x) = fStage i x := by
    intro i j hij x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | monomial n c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, fracTrans_mk_C,
        fracTrans_mk_X]
      have hC : ∀ k, fStage k (Ideal.Quotient.mk _ (Polynomial.C c)) = φ_S c :=
        fun _ ↦ by simp [fStage]
      have hX : ∀ k, fStage k (Ideal.Quotient.mk _ Polynomial.X) =
          mkCp (ofC k (Ideal.Quotient.mk _ Polynomial.X)) := fun _ ↦ by simp [fStage]
      rw [hC j, hC i, hX j, hX i]
      congr 2
      rw [← map_pow, ← map_pow, ← map_pow]
      have hof := Ring.DirectLimit.of_f (G := FracStage g_r (fun k ↦ (ϖ_k k) ^ m))
        (f := fun _ _ h ↦ fracTrans p g_r (fun k ↦ (ϖ_k k) ^ m) hgr_pow hϖm_pow h) hij
        (Ideal.Quotient.mk _ Polynomial.X)
      rw [fracTrans_mk_X] at hof
      rw [hof]
  let f₀ : T_m →+* C_inf ⧸ Ideal.span {(p : C_inf)} :=
    Ring.DirectLimit.lift _ _ _ fStage hfStage_compat
  have hf₀_compat : ∀ s : S', f₀ (ι_Tm s) = mkCp (ι_C s.untilt) := fun s ↦ by
    dsimp only [f₀, ι_Tm, RingHom.comp_apply, ofTm]
    rw [Ring.DirectLimit.lift_of]
    dsimp only [fStage]
    rw [Ideal.Quotient.lift_mk, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact hφ_S_eq s
  exact ⟨T_m, inferInstance, hTm_charP, hTm_perf, ι_Tm, X0, f₀,
    hTm_w_reg, hTm_w_notUnit, hmul_Tm, hf₀_compat⟩

/-- Complete an abstract characteristic-`p` perfect ring `T_m` at `ι_Tm (ξ.coeff 0)` and lift
the mod-`p` comparison map `f₀ : T_m →+* C ⧸ (p)` to the completion `S_m`. -/
private lemma exists_complete_charP_of_limit {p : ℕ} [Fact p.Prime] {A' C T_m : Type u}
    [CommRing A'] [TauCeti.Perfectoid.IsIntegralPerfectoid p A'] [Fact ¬IsUnit (p : A')]
    {ξ : WittVector p (PreTilt A' p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta A' p) = Ideal.span {ξ})
    {g_tilt : PreTilt A' p} {m : ℕ}
    [CommRing C] (ι_C : A' →+* C)
    [CommRing T_m] [CharP T_m p] [PerfectRing T_m p]
    (ι_Tm : PreTilt A' p →+* T_m) (X0 : T_m)
    (f₀ : T_m →+* C ⧸ Ideal.span {(p : C)})
    (hTm_w_reg : IsSMulRegular T_m (ι_Tm (ξ.coeff 0)))
    (hTm_w_notUnit : ¬ IsUnit (ι_Tm (ξ.coeff 0)))
    (hmul_Tm : ι_Tm g_tilt * X0 = (ι_Tm (ξ.coeff 0)) ^ m)
    (hf₀_compat : ∀ s : PreTilt A' p,
      f₀ (ι_Tm s) = Ideal.Quotient.mk (Ideal.span {(p : C)}) (ι_C s.untilt)) :
    ∃ (S_m : Type u) (_ : CommRing S_m) (_ : Nontrivial S_m) (_ : CharP S_m p)
      (_ : PerfectRing S_m p) (ι_Sm : PreTilt A' p →+* S_m) (U0 : S_m)
      (f : S_m →+* C ⧸ Ideal.span {(p : C)}),
      IsSMulRegular S_m (ι_Sm (ξ.coeff 0)) ∧
      IsAdicComplete (Ideal.span {ι_Sm (ξ.coeff 0)}) S_m ∧
      ι_Sm g_tilt * U0 = (ι_Sm (ξ.coeff 0)) ^ m ∧
      ∀ s : PreTilt A' p,
        f (ι_Sm s) = Ideal.Quotient.mk (Ideal.span {(p : C)}) (ι_C s.untilt) := by
  let w : PreTilt A' p := ξ.coeff 0
  have : Nontrivial (T_m ⧸ Ideal.span {ι_Tm w}) :=
    Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
      rw [Ideal.span_singleton_eq_top] at htop
      exact hTm_w_notUnit htop
  let S_m := principalCompletion (ι_Tm w)
  obtain ⟨hSm_nt, hSm_charP, hSm_perf, hSm_reg, hSm_comp, _⟩ :=
    principalCompletion_properties (p := p) (S₁ := T_m) (t := ι_Tm w) hTm_w_reg
  let toSm : T_m →+* S_m := toPrincipalCompletion (ι_Tm w)
  let ι_Sm : PreTilt A' p →+* S_m := toSm.comp ι_Tm
  let U0 : S_m := toSm X0
  have hmul_Sm : ι_Sm g_tilt * U0 = (ι_Sm w) ^ m :=
    (map_mul toSm _ _).symm.trans ((congrArg toSm hmul_Tm).trans (map_pow toSm _ _))
  have hf₀_w : f₀ (ι_Tm w) = 0 := by
    rw [hf₀_compat w, Ideal.Quotient.eq_zero_iff_mem]
    have hξ_dist : ξ.IsDistinguished :=
      TauCeti.Perfectoid.IsIntegralPerfectoid.isDistinguished_of_ker_fontaineTheta_eq_span hξ
    obtain ⟨u, hu⟩ := WittVector.isDistinguished_iff_exists_unit.mp hξ_dist
    have hθξ : WittVector.fontaineTheta A' p ξ = 0 :=
      RingHom.mem_ker.mp (hξ ▸ Ideal.mem_span_singleton_self ξ)
    have h2 := congrArg (WittVector.fontaineTheta A' p) hu
    rw [hθξ, map_add, WittVector.fontaineTheta_teichmuller, map_mul, map_natCast] at h2
    have hw_eq : w.untilt =
        -(WittVector.fontaineTheta A' p (u : WittVector p (PreTilt A' p))) * (p : A') := by
      linear_combination -h2
    rw [hw_eq, map_mul ι_C, map_natCast ι_C]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  let f₁ : (T_m ⧸ Ideal.span {ι_Tm w ^ 1}) →+* C ⧸ Ideal.span {(p : C)} :=
    Ideal.Quotient.lift (Ideal.span {ι_Tm w ^ 1}) f₀ fun x hx ↦ by
      rw [pow_one] at hx
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [map_mul, hf₀_w, zero_mul]
  let f : S_m →+* C ⧸ Ideal.span {(p : C)} :=
    f₁.comp (principalCompletionProj (ι_Tm w) 1)
  have hf_compat : ∀ s : PreTilt A' p,
      f (ι_Sm s) = Ideal.Quotient.mk (Ideal.span {(p : C)}) (ι_C s.untilt) := fun s ↦ by
    have hproj : principalCompletionProj (ι_Tm w) 1 (toSm (ι_Tm s)) =
        Ideal.Quotient.mk (Ideal.span {ι_Tm w ^ 1}) (ι_Tm s) := rfl
    change f₁ (principalCompletionProj (ι_Tm w) 1 (toSm (ι_Tm s))) = _
    rw [hproj]
    dsimp only [f₁]
    rw [Ideal.Quotient.lift_mk]
    exact hf₀_compat s
  exact ⟨S_m, inferInstance, hSm_nt, hSm_charP, hSm_perf, ι_Sm, U0, f,
    hSm_reg, hSm_comp, hmul_Sm, hf_compat⟩

/-- Untilt the completion of an abstract characteristic-`p` perfect limit `T_m` and lift the
mod-`p` comparison map `T_m →+* C ⧸ (p)` to `A'_m →+* C ⧸ (p) ^ M`. -/
private lemma exists_perfectoid_with_mod_map_of_limit {p : ℕ} [Fact p.Prime] {A' C T_m : Type u}
    [CommRing A'] [TauCeti.Perfectoid.IsIntegralPerfectoid p A'] [Fact ¬IsUnit (p : A')]
    {ξ : WittVector p (PreTilt A' p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta A' p) = Ideal.span {ξ})
    {g_tilt : PreTilt A' p} {m M : ℕ} (hM : 1 ≤ M)
    [CommRing C] (ι_C : A' →+* C)
    [CommRing T_m] [CharP T_m p] [PerfectRing T_m p]
    (ι_Tm : PreTilt A' p →+* T_m) (X0 : T_m)
    (f₀ : T_m →+* C ⧸ Ideal.span {(p : C)})
    (hTm_w_reg : IsSMulRegular T_m (ι_Tm (ξ.coeff 0)))
    (hTm_w_notUnit : ¬ IsUnit (ι_Tm (ξ.coeff 0)))
    (hmul_Tm : ι_Tm g_tilt * X0 = (ι_Tm (ξ.coeff 0)) ^ m)
    (hf₀_compat : ∀ s : PreTilt A' p,
      f₀ (ι_Tm s) = Ideal.Quotient.mk (Ideal.span {(p : C)}) (ι_C s.untilt)) :
    ∃ (A'_m : Type u) (_ : CommRing A'_m) (_ : Nontrivial A'_m) (_ : Algebra A' A'_m)
      (_ : TauCeti.Perfectoid.IsIntegralPerfectoid p A'_m) (_ : Fact ¬IsUnit (p : A'_m))
      (u₀ : A'_m) (ψ : A'_m →+* C ⧸ Ideal.span {(p : C)} ^ M),
      IsSMulRegular A'_m (p : A'_m) ∧
      algebraMap A' A'_m g_tilt.untilt * u₀ = (algebraMap A' A'_m (ξ.coeff 0).untilt) ^ m ∧
      (∀ x : A', ψ (algebraMap A' A'_m x) =
        Ideal.Quotient.mk (Ideal.span {(p : C)} ^ M) (ι_C x)) := by
  obtain ⟨S_m, _, _, _, _, ι_Sm, U0, f, hSm_reg, hSm_comp, hmul_Sm, hf_compat⟩ :=
    exists_complete_charP_of_limit hξ ι_C ι_Tm X0 f₀ hTm_w_reg hTm_w_notUnit hmul_Tm hf₀_compat
  obtain ⟨A'_m, _, hA'm_nt, _, hA'm_perf, hA'm_notUnit, mkS, hA'm_reg, hmkS_surj, hmkS_ker,
    hmkS_theta⟩ := exists_perfectoid_untilt_of_perfect_complete hξ ι_Sm hSm_reg hSm_comp
  let u₀ : A'_m := mkS (WittVector.teichmuller p U0)
  have hu₀_eq : algebraMap A' A'_m g_tilt.untilt * u₀ =
      (algebraMap A' A'_m (ξ.coeff 0).untilt) ^ m := by
    have hg_eval : algebraMap A' A'_m g_tilt.untilt =
        mkS (WittVector.teichmuller p (ι_Sm g_tilt)) := by
      rw [← WittVector.fontaineTheta_teichmuller (R := A') (p := p) g_tilt, ← hmkS_theta,
        WittVector.map_teichmuller]
    have hw_eval : algebraMap A' A'_m (ξ.coeff 0).untilt =
        mkS (WittVector.teichmuller p (ι_Sm (ξ.coeff 0))) := by
      rw [← WittVector.fontaineTheta_teichmuller (R := A') (p := p) (ξ.coeff 0), ← hmkS_theta,
        WittVector.map_teichmuller]
    rw [hg_eval, hw_eval, ← map_mul, ← map_pow, ← map_mul (WittVector.teichmuller p),
      ← map_pow (WittVector.teichmuller p), hmul_Sm]
  obtain ⟨Φ, hΦ⟩ := exists_modPPow_hom_from_witt ι_C ι_Sm f hf_compat (M - 1)
  have hM_eq : (M - 1) + 1 = M := Nat.sub_add_cancel hM
  let eM : (C ⧸ Ideal.span {(p : C)} ^ ((M - 1) + 1)) ≃+*
      (C ⧸ Ideal.span {(p : C)} ^ M) := Ideal.quotEquivOfEq (by rw [hM_eq])
  let Φ' : WittVector p S_m →+* C ⧸ Ideal.span {(p : C)} ^ M := eM.toRingHom.comp Φ
  have hΦ'_eq : ∀ v : WittVector p (PreTilt A' p),
      Φ' (WittVector.map ι_Sm v) =
        Ideal.Quotient.mk (Ideal.span {(p : C)} ^ M) (ι_C (WittVector.fontaineTheta A' p v)) :=
    fun v ↦ by
      simp only [Φ', RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hΦ v]
      exact Ideal.quotEquivOfEq_mk (by rw [hM_eq]) _
  have hker_le : RingHom.ker mkS ≤ RingHom.ker Φ' := by
    rw [hmkS_ker, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, hΦ'_eq ξ]
    have hθξ : WittVector.fontaineTheta A' p ξ = 0 :=
      RingHom.mem_ker.mp (hξ ▸ Ideal.mem_span_singleton_self ξ)
    rw [hθξ, map_zero, map_zero]
  let ψ : A'_m →+* C ⧸ Ideal.span {(p : C)} ^ M :=
    RingHom.liftOfSurjective mkS hmkS_surj ⟨Φ', hker_le⟩
  refine ⟨A'_m, inferInstance, hA'm_nt, inferInstance, hA'm_perf, hA'm_notUnit, u₀, ψ,
    hA'm_reg, hu₀_eq, fun x ↦ ?_⟩
  obtain ⟨v, rfl⟩ := TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
    (p := p) (A := A') x
  rw [← hmkS_theta v]
  exact (RingHom.liftOfSurjective_comp_apply mkS hmkS_surj ⟨Φ', hker_le⟩ _).trans (hΦ'_eq v)

/-- **Step 3 of André's Mixed-Characteristic Proof**: given a `p`-torsion-free integral perfectoid
ring `A'`, a generator `ξ` of `ker θ_{A'}`, an element `g_tilt : PreTilt A' p` regular modulo
`w := ξ.coeff 0`, and positive integers `m, M ≥ 1`, construct:
- a nontrivial `p`-torsion-free integral perfectoid `A'`-algebra `A'_m` containing `u₀` with
  `algebraMap A' A'_m g_tilt.untilt * u₀ = (algebraMap A' A'_m w.untilt) ^ m`,
- the direct-limit comparison ring `C_inf` of the `p`-power fraction stages
  `A'[X] ⧸ (g_r k * X - (ϖ_k k) ^ m)`, and
- a ring homomorphism `ψ : A'_m →+* C_inf ⧸ (p) ^ M` commuting with `A' → A'_m` and
  `A' → C_inf ⧸ (p) ^ M`. -/
theorem exists_invert_g_perfectoid_with_mod_map {p : ℕ} [Fact p.Prime] {A' : Type u}
    [CommRing A'] [TauCeti.Perfectoid.IsIntegralPerfectoid p A']
    [Fact ¬IsUnit (p : A')] (hA'p : IsSMulRegular A' (p : A'))
    {ξ : WittVector p (PreTilt A' p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta A' p) = Ideal.span {ξ})
    {g_tilt : PreTilt A' p}
    (hg_mod : IsSMulRegular (PreTilt A' p ⧸ Ideal.span {ξ.coeff 0})
      (Ideal.Quotient.mk (Ideal.span {ξ.coeff 0}) g_tilt))
    {m M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M) :
    let w_k (k : ℕ) : PreTilt A' p :=
      (_root_.frobeniusEquiv (PreTilt A' p) p).symm^[k] (ξ.coeff 0)
    let g_k (k : ℕ) : PreTilt A' p :=
      (_root_.frobeniusEquiv (PreTilt A' p) p).symm^[k] g_tilt
    let ϖ_k (k : ℕ) : A' := (w_k k).untilt
    let g_r (k : ℕ) : A' := (g_k k).untilt
    let C_inf := Ring.DirectLimit (FracStage g_r (fun k ↦ (ϖ_k k) ^ m))
      (fun _ _ h ↦ fracTrans p g_r (fun k ↦ (ϖ_k k) ^ m)
        (untilt_frob_symm_pow g_tilt) (untilt_frob_symm_pow_pow (ξ.coeff 0) m) h)
    let ι_C : A' →+* C_inf :=
      (Ring.DirectLimit.of (FracStage g_r (fun k ↦ (ϖ_k k) ^ m))
        (fun _ _ h ↦ fracTrans p g_r (fun k ↦ (ϖ_k k) ^ m)
          (untilt_frob_symm_pow g_tilt) (untilt_frob_symm_pow_pow (ξ.coeff 0) m) h) 0).comp
        ((Ideal.Quotient.mk _).comp Polynomial.C)
    ∃ (A'_m : Type u) (_ : CommRing A'_m) (_ : Nontrivial A'_m) (_ : Algebra A' A'_m)
      (_ : TauCeti.Perfectoid.IsIntegralPerfectoid p A'_m) (_ : Fact ¬IsUnit (p : A'_m))
      (u₀ : A'_m) (ψ : A'_m →+* C_inf ⧸ Ideal.span {(p : C_inf)} ^ M),
      IsSMulRegular A'_m (p : A'_m) ∧
      algebraMap A' A'_m g_tilt.untilt * u₀ = (algebraMap A' A'_m (ξ.coeff 0).untilt) ^ m ∧
      (∀ x : A', ψ (algebraMap A' A'_m x) =
        Ideal.Quotient.mk (Ideal.span {(p : C_inf)} ^ M) (ι_C x)) := by
  intro w_k g_k ϖ_k g_r C_inf ι_C
  obtain ⟨T_m, _, _, _, ι_Tm, X0, f₀, hTm_w_reg, hTm_w_notUnit, hmul_Tm, hf₀_compat⟩ :=
    exists_charP_fraction_limit hA'p hξ hg_mod hm
  exact exists_perfectoid_with_mod_map_of_limit hξ hM ι_C ι_Tm X0 f₀
    hTm_w_reg hTm_w_notUnit hmul_Tm hf₀_compat

end FractionTower

end DirectSummand
