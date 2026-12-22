/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Multiplicative.Torus.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Topology.Irreducible

/-!
# Orthogonal Tori and Binomial Lattice Ideals

Foundational infrastructure relating torsion-free exponent lattices `L ≤ idx → ℤ`, their
orthogonal subtori `PaperLib.MultiplicativeTorus.latticeOrthogonalTorus L`, polynomial membership
in cleared binomial ideals via character separation on `latticeOrthogonalTorus L`, finite
generation of cleared binomial ideals, and constancy of Laurent monomials with constant powers on
Zariski-irreducible varieties.

## Main definitions

* `PaperLib.MultiplicativeTorus.latticeOrthogonalTorus`: the orthogonal torus subgroup
  `L^⊥ ≤ idx → ℂˣ` cutting out `laurentEval h a = 1` for all `a ∈ L`.

## Main results

* `PaperLib.MultiplicativeTorus.mem_latticeOrthogonalTorus_iff`: membership characterization for
  `latticeOrthogonalTorus`.
* `PaperLib.MultiplicativeTorus.exists_mem_latticeOrthogonalTorus_laurentEval_ne_one`: separation
  of exponents `a₀ ∉ L` by elements of `latticeOrthogonalTorus L` for torsion-free quotients.
* `PaperLib.MultiplicativeTorus.mem_binomialSpan_of_eval_mul_torus_eq_zero`: membership in the
  cleared binomial ideal at `z₀` for polynomials vanishing on `z₀ * latticeOrthogonalTorus L`.
* `PaperLib.MultiplicativeTorus.exists_fin_clearedBinomial_span_eq`: finite generation of cleared
  binomial ideals via Noetherianity of `MvPolynomial idx ℂ`.
* `PaperLib.MultiplicativeTorus.forall_laurentEval_eq_on_variety_of_pow_eq_of_irreducible` and
  `PaperLib.MultiplicativeTorus.forall_laurentEval_eq_of_pow_eq_of_irreducible`: rigidity of
  `laurentEval` with constant `m`-th power on a Zariski-dense subset `S ⊆ V` of a
  Zariski-irreducible set `V`.
* `PaperLib.MultiplicativeTorus.not_forall_laurentEval_eq_of_pow_eq_without_subset`: sharpness
  counterexample showing `S ⊆ V` cannot be omitted from power-constancy rigidity.

## References

* M. Laurent, *Équations diophantiennes exponentielles*, Invent. Math. **78**(2) (1984),
  299–327.
* Vahagn Aslanyan, *Complex solutions of polynomial equations on the unit circle*,
  arXiv:2409.12867 (2024) (source licensed under CC BY 4.0).

## Tags

multiplicative torus, orthogonal torus, binomial ideal, Manin–Mumford
-/

open Complex MvPolynomial Set

namespace PaperLib.MultiplicativeTorus

/-! ### Orthogonal Torus and Character Separation -/

/-- The orthogonal subtorus `L^⊥ ⊆ (ℂˣ)^idx` associated to an exponent lattice `L ≤ idx → ℤ`:
the subgroup of tuples `h : idx → ℂˣ` on which every Laurent monomial `laurentEval h a` with
`a ∈ L` equals `1`. -/
public def latticeOrthogonalTorus {idx : Type*} [Fintype idx] (L : AddSubgroup (idx → ℤ)) :
    Subgroup (idx → ℂˣ) where
  carrier := {h : idx → ℂˣ | ∀ a ∈ L, laurentEval (fun k ↦ (h k : ℂ)) a = 1}
  mul_mem' {h₁ h₂} hh₁ hh₂ a ha := by
    simp only [mem_ofPred_eq, Pi.mul_apply, Units.val_mul] at hh₁ hh₂ ⊢
    rw [laurentEval_mul, hh₁ a ha, hh₂ a ha, mul_one]
  one_mem' a _ := by
    simp only [Pi.one_apply, Units.val_one]
    simp [laurentEval_def]
  inv_mem' {h} hh a ha := by
    simp only [mem_ofPred_eq, Pi.inv_apply, Units.val_inv_eq_inv_val] at hh ⊢
    rw [laurentEval_inv, hh a ha, inv_one]

/-- Membership characterization for `latticeOrthogonalTorus`. -/
public theorem mem_latticeOrthogonalTorus_iff {idx : Type*} [Fintype idx]
    (L : AddSubgroup (idx → ℤ)) (h : idx → ℂˣ) :
    h ∈ latticeOrthogonalTorus L ↔ ∀ a ∈ L, laurentEval (fun k ↦ (h k : ℂ)) a = 1 := by
  rfl

/-- If `(idx → ℤ) ⧸ L` is torsion-free (`0 < m → m • a ∈ L → a ∈ L`), then any exponent
`a₀ ∉ L` is separated from `1` by some element `h ∈ latticeOrthogonalTorus L`. -/
public theorem exists_mem_latticeOrthogonalTorus_laurentEval_ne_one {idx : Type*} [Fintype idx]
    {L : AddSubgroup (idx → ℤ)} (hL_tf : ∀ (m : ℕ) (a : idx → ℤ), 0 < m → m • a ∈ L → a ∈ L)
    {a₀ : idx → ℤ} (ha₀ : a₀ ∉ L) :
    ∃ h ∈ latticeOrthogonalTorus L, laurentEval (fun k ↦ (h k : ℂ)) a₀ ≠ 1 := by
  classical
  let ιℚ : (idx → ℤ) →+ (idx → ℚ) :=
    { toFun := fun a k ↦ (a k : ℚ)
      map_zero' := by ext k; simp
      map_add' := fun a b ↦ by ext k; simp }
  have hιℚ_inj : Function.Injective ιℚ := fun a b hab ↦
    funext fun k ↦ Int.cast_injective (congrFun hab k)
  let W : Submodule ℚ (idx → ℚ) := Submodule.span ℚ (ιℚ '' (L : Set (idx → ℤ)))
  have hW_clear :
      ∀ y ∈ W, ∃ (m : ℕ) (b : idx → ℤ), 0 < m ∧ b ∈ L ∧ (m : ℚ) • y = ιℚ b := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro x ⟨b, hbL, rfl⟩
      exact ⟨1, b, Nat.one_pos, hbL, by simp⟩
    · exact ⟨1, 0, Nat.one_pos, L.zero_mem, by simp⟩
    · rintro x z _ _ ⟨m₁, b₁, hm₁, hb₁, hx⟩ ⟨m₂, b₂, hm₂, hb₂, hz⟩
      refine ⟨m₁ * m₂, m₂ • b₁ + m₁ • b₂, Nat.mul_pos hm₁ hm₂,
        L.add_mem (L.nsmul_mem hb₁ m₂) (L.nsmul_mem hb₂ m₁), ?_⟩
      have hLHS : ((m₁ * m₂ : ℕ) : ℚ) • (x + z) =
          (m₂ : ℚ) • ((m₁ : ℚ) • x) + (m₁ : ℚ) • ((m₂ : ℚ) • z) := by
        rw [smul_add, Nat.cast_mul]
        congr 1
        · rw [mul_comm, mul_smul]
        · rw [mul_smul]
      rw [hLHS, hx, hz, ιℚ.map_add, ιℚ.map_nsmul, ιℚ.map_nsmul]
      ext k
      simp [ιℚ]
    · rintro q x _ ⟨m, b, hm, hb, hx⟩
      refine ⟨q.den * m, q.num • b, Nat.mul_pos q.den_pos hm, L.zsmul_mem hb q.num, ?_⟩
      have hmul : ((q.den * m : ℕ) : ℚ) • (q • x) =
          ((q.den : ℚ) * q) • ((m : ℚ) • x) := by
        rw [Nat.cast_mul, mul_smul, smul_comm (m : ℚ) q x, ← mul_smul]
      rw [hmul, hx, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num]
      ext k
      simp [ιℚ]
  have ha₀_W : ιℚ a₀ ∉ W := by
    intro hmem
    obtain ⟨m, b, hm, hbL, hmb⟩ := hW_clear (ιℚ a₀) hmem
    have heq : ιℚ (m • a₀) = ιℚ b := by
      rw [← hmb]
      ext k
      simp [ιℚ]
    exact ha₀ (hL_tf m a₀ hm ((hιℚ_inj heq).symm ▸ hbL))
  let q₀ : (idx → ℚ) ⧸ W := W.mkQ (ιℚ a₀)
  have hq₀_ne : q₀ ≠ 0 :=
    fun h ↦ ha₀_W (Iff.mp (Submodule.Quotient.mk_eq_zero (p := W)) h)
  let B := Module.Basis.ofVectorSpace ℚ ((idx → ℚ) ⧸ W)
  have hrepr_ne : B.repr q₀ ≠ 0 := fun h ↦ hq₀_ne (B.repr.injective (by simp [h]))
  obtain ⟨i, hi⟩ : ∃ i, B.repr q₀ i ≠ 0 := Finsupp.ne_iff.mp hrepr_ne
  let φ : (idx → ℚ) →ₗ[ℚ] ℚ := (B.coord i).comp W.mkQ
  have hφ_L : ∀ a ∈ L, φ (ιℚ a) = 0 := fun a ha ↦ by
    have hW : ιℚ a ∈ W := Submodule.subset_span ⟨a, ha, rfl⟩
    have h0 : W.mkQ (ιℚ a) = 0 := Iff.mpr (Submodule.Quotient.mk_eq_zero (p := W)) hW
    simp [φ, h0]
  have hφ_a₀ : φ (ιℚ a₀) ≠ 0 := by
    simpa [φ, q₀] using hi
  let h : idx → ℂˣ := fun k ↦
    Units.mk0 (Complex.exp ((φ (Pi.single k (1 : ℚ)) : ℝ) : ℂ)) (Complex.exp_ne_zero _)
  have heval (a : idx → ℤ) :
      laurentEval (fun k ↦ (h k : ℂ)) a = (Real.exp (φ (ιℚ a) : ℝ) : ℂ) := by
    have hdecomp : ιℚ a = ∑ k : idx, (a k : ℚ) • Pi.single k (1 : ℚ) := by
      ext j
      simp [ιℚ, Finset.sum_apply, Pi.single_apply]
    have hφ_sum : φ (ιℚ a) = ∑ k : idx, (a k : ℚ) * φ (Pi.single k (1 : ℚ)) := by
      conv_lhs => rw [hdecomp]
      simp [map_sum, map_smul, smul_eq_mul]
    rw [laurentEval_def]
    calc
      (∏ k : idx, (h k : ℂ) ^ a k)
          = ∏ k : idx, Complex.exp ((a k : ℂ) * ((φ (Pi.single k (1 : ℚ)) : ℝ) : ℂ)) := by
            refine Finset.prod_congr rfl fun k _ ↦ ?_
            simp only [h, Units.val_mk0, ← exp_intCast_mul]
      _ = Complex.exp (∑ k : idx, (a k : ℂ) * ((φ (Pi.single k (1 : ℚ)) : ℝ) : ℂ)) := by
            rw [Complex.exp_sum]
      _ = Complex.exp (((φ (ιℚ a) : ℝ) : ℂ)) := by
            congr 1
            rw [hφ_sum]
            push_cast
            rfl
      _ = (Real.exp (φ (ιℚ a) : ℝ) : ℂ) := (Complex.ofReal_exp _).symm
  refine ⟨h, fun a ha ↦ ?_, ?_⟩
  · rw [heval a, hφ_L a ha, Rat.cast_zero, Real.exp_zero, Complex.ofReal_one]
  · rw [heval a₀]
    intro h1
    have h1R : Real.exp (φ (ιℚ a₀) : ℝ) = 1 :=
      Complex.ofReal_injective (by simpa using h1)
    rw [Real.exp_eq_one_iff, Rat.cast_eq_zero] at h1R
    exact hφ_a₀ h1R

/-! ### Ideal Membership via Character Separation -/

private def natToIntExp {idx : Type*} (m : idx →₀ ℕ) : idx → ℤ :=
  fun k ↦ (m k : ℤ)

private lemma prod_X_pow_eq_monomial_one {idx : Type*} [Fintype idx] (s : idx →₀ ℕ) :
    (∏ k : idx, (MvPolynomial.X k : MvPolynomial idx ℂ) ^ (s k)) = MvPolynomial.monomial s 1 := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul]
  symm
  exact Finsupp.prod_of_support_subset s (Finset.subset_univ _)
    (fun k e ↦ (MvPolynomial.X k : MvPolynomial idx ℂ) ^ e) (fun _ _ ↦ pow_zero _)

private lemma monomial_sub_C_laurentEval_monomial {idx : Type*} [Fintype idx]
    (z₀ : idx → ℂ) (m m' : idx →₀ ℕ) :
    MvPolynomial.monomial m (1 : ℂ) -
        MvPolynomial.C (laurentEval z₀ (natToIntExp m - natToIntExp m')) *
          MvPolynomial.monomial m' 1 =
      MvPolynomial.monomial (m ⊓ m') 1 *
        clearedBinomial (natToIntExp m - natToIntExp m')
          (laurentEval z₀ (natToIntExp m - natToIntExp m')) := by
  let a : idx → ℤ := natToIntExp m - natToIntExp m'
  let ζ : ℂ := laurentEval z₀ a
  have hpos :
      (∏ k : idx,
        if 0 < a k then (MvPolynomial.X k : MvPolynomial idx ℂ) ^ (a k).toNat else 1) =
        MvPolynomial.monomial (m - m') 1 := by
    rw [← prod_X_pow_eq_monomial_one (m - m')]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [Finsupp.tsub_apply]
    by_cases hk : m' k < m k
    · have ha : 0 < a k := by simp [a, natToIntExp]; omega
      have htoNat : (a k).toNat = m k - m' k := by simp [a, natToIntExp]
      simp [ha, htoNat]
    · have ha : ¬ 0 < a k := by simp [a, natToIntExp]; omega
      have hsub : m k - m' k = 0 := by omega
      simp [ha, hsub]
  have hneg :
      (∏ k : idx,
        if a k < 0 then (MvPolynomial.X k : MvPolynomial idx ℂ) ^ (-a k).toNat else 1) =
        MvPolynomial.monomial (m' - m) 1 := by
    rw [← prod_X_pow_eq_monomial_one (m' - m)]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [Finsupp.tsub_apply]
    by_cases hk : m k < m' k
    · have ha : a k < 0 := by simp [a, natToIntExp]; omega
      have htoNat : (-a k).toNat = m' k - m k := by simp [a, natToIntExp]
      simp [ha, htoNat]
    · have ha : ¬ a k < 0 := by simp [a, natToIntExp]; omega
      have hsub : m' k - m k = 0 := by omega
      simp [ha, hsub]
  have hinf_pos : m ⊓ m' + (m - m') = m := by
    ext k
    simp only [FunLike.coe_add, Finsupp.inf_apply, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
    omega
  have hinf_neg : m ⊓ m' + (m' - m) = m' := by
    ext k
    simp only [FunLike.coe_add, Finsupp.inf_apply, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
    omega
  change MvPolynomial.monomial m 1 - MvPolynomial.C ζ * MvPolynomial.monomial m' 1 =
    MvPolynomial.monomial (m ⊓ m') 1 * clearedBinomial a ζ
  rw [clearedBinomial_def, hpos, hneg, mul_sub, MvPolynomial.monomial_mul_monomial, one_mul,
    hinf_pos, mul_left_comm, MvPolynomial.monomial_mul_monomial, one_mul, hinf_neg]

private lemma eval_monomial_one {idx : Type*} [Fintype idx] (z : idx → ℂ) (m : idx →₀ ℕ) :
    MvPolynomial.eval z (MvPolynomial.monomial m (1 : ℂ)) = laurentEval z (natToIntExp m) := by
  rw [MvPolynomial.eval_monomial, one_mul, laurentEval_def]
  rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) (fun k e ↦ z k ^ e)
    (fun _ _ ↦ pow_zero _)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← zpow_natCast]
  rfl

/-- If a polynomial `p : MvPolynomial idx ℂ` vanishes on the coset `z₀ * latticeOrthogonalTorus L`
for `z₀ ∈ (ℂˣ)^idx` and torsion-free quotient `(idx → ℤ) ⧸ L`, then `p` lies in the ideal
generated by the cleared binomials `clearedBinomial a (laurentEval z₀ a)` (`a ∈ L`). -/
public theorem mem_binomialSpan_of_eval_mul_torus_eq_zero {idx : Type*} [Fintype idx]
    {z₀ : idx → ℂ} (hz₀ : ∀ k, z₀ k ≠ 0) {L : AddSubgroup (idx → ℤ)}
    (hL_tf : ∀ (m : ℕ) (a : idx → ℤ), 0 < m → m • a ∈ L → a ∈ L)
    {p : MvPolynomial idx ℂ}
    (hp : ∀ h ∈ latticeOrthogonalTorus L, MvPolynomial.eval (fun k ↦ z₀ k * (h k : ℂ)) p = 0) :
    p ∈ Ideal.span {q : MvPolynomial idx ℂ | ∃ a ∈ L, q =
      clearedBinomial a (laurentEval z₀ a)} := by
  classical
  let S_gen : Set (MvPolynomial idx ℂ) :=
    {q : MvPolynomial idx ℂ | ∃ a ∈ L, q = clearedBinomial a (laurentEval z₀ a)}
  let I : Ideal (MvPolynomial idx ℂ) := Ideal.span S_gen
  let π : (idx → ℤ) →+ (idx → ℤ) ⧸ L := QuotientAddGroup.mk' L
  let πm : (idx →₀ ℕ) → (idx → ℤ) ⧸ L := fun m ↦ π (natToIntExp m)
  let G : Finset ((idx → ℤ) ⧸ L) := p.support.image πm
  let rep : ↥G → (idx →₀ ℕ) := fun g ↦ (Finset.mem_image.mp g.property).choose
  have hrep_eq (g : ↥G) : πm (rep g) = g.val := (Finset.mem_image.mp g.property).choose_spec.2
  let c : ↥G → ℂ := fun g ↦
    ∑ m ∈ p.support with πm m = g.val,
      p.coeff m * laurentEval z₀ (natToIntExp m - natToIntExp (rep g))
  let q : MvPolynomial idx ℂ := ∑ g : ↥G, MvPolynomial.C (c g) * MvPolynomial.monomial (rep g) 1
  have hp_decomp :
      p = ∑ g : ↥G, ∑ m ∈ p.support with πm m = g.val,
        MvPolynomial.C (p.coeff m) * MvPolynomial.monomial m 1 := by
    have hpart : p.support = G.biUnion (fun g ↦ p.support.filter (fun m ↦ πm m = g)) := by
      ext m
      simp only [Finset.mem_biUnion, Finset.mem_filter, G, Finset.mem_image]
      constructor
      · intro hm
        exact ⟨πm m, ⟨m, hm, rfl⟩, hm, rfl⟩
      · rintro ⟨_, _, hm, _⟩
        exact hm
    have hdisj : (G : Set ((idx → ℤ) ⧸ L)).PairwiseDisjoint
        (fun g ↦ p.support.filter (fun m ↦ πm m = g)) := by
      intro g₁ _ g₂ _ hne
      change Disjoint (p.support.filter fun m ↦ πm m = g₁) (p.support.filter fun m ↦ πm m = g₂)
      rw [Finset.disjoint_filter]
      intro m _ h1 h2
      exact hne (h1.symm.trans h2)
    conv_lhs => rw [MvPolynomial.as_sum p, hpart, Finset.sum_biUnion hdisj]
    rw [← Finset.sum_attach G]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.C_mul_monomial, mul_one]
  have hp_sub_q_mem : p - q ∈ I := by
    have hdiff :
        p - q = ∑ g : ↥G, ∑ m ∈ p.support with πm m = g.val,
          MvPolynomial.C (p.coeff m) *
            (MvPolynomial.monomial m 1 -
              MvPolynomial.C (laurentEval z₀ (natToIntExp m - natToIntExp (rep g))) *
                MvPolynomial.monomial (rep g) 1) := by
      conv_lhs => rw [hp_decomp]
      dsimp only [q]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hc_eq : MvPolynomial.C (c g) * MvPolynomial.monomial (rep g) 1 =
          ∑ m ∈ p.support with πm m = g.val,
            MvPolynomial.C (p.coeff m) *
              (MvPolynomial.C (laurentEval z₀ (natToIntExp m - natToIntExp (rep g))) *
                MvPolynomial.monomial (rep g) 1) := by
        dsimp only [c]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [map_mul, mul_assoc]
      rw [hc_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_sub]
    rw [hdiff]
    refine Ideal.sum_mem I fun g _ ↦ Ideal.sum_mem I fun m hm ↦ ?_
    have hm_eq : πm m = g.val := (Finset.mem_filter.mp hm).2
    have haL : natToIntExp m - natToIntExp (rep g) ∈ L := by
      have hker : π (natToIntExp m - natToIntExp (rep g)) = 0 := by
        rw [map_sub]
        change πm m - πm (rep g) = 0
        rw [hm_eq, hrep_eq g, sub_self]
      rwa [← QuotientAddGroup.ker_mk' L]
    have hmem_cb :
        clearedBinomial (natToIntExp m - natToIntExp (rep g))
          (laurentEval z₀ (natToIntExp m - natToIntExp (rep g))) ∈ I :=
      Ideal.subset_span ⟨_, haL, rfl⟩
    rw [monomial_sub_C_laurentEval_monomial]
    exact Ideal.mul_mem_left I _ (Ideal.mul_mem_left I _ hmem_cb)
  have hI_eval_zero :
      ∀ h ∈ latticeOrthogonalTorus L, ∀ r ∈ I,
        MvPolynomial.eval (fun k ↦ z₀ k * (h k : ℂ)) r = 0 := by
    intro h hh r hr
    let K : Ideal (MvPolynomial idx ℂ) :=
      RingHom.ker (MvPolynomial.eval (fun k ↦ z₀ k * (h k : ℂ)))
    have hsub : I ≤ K := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨a, haL, rfl⟩
      change MvPolynomial.eval (fun k ↦ z₀ k * (h k : ℂ))
        (clearedBinomial a (laurentEval z₀ a)) = 0
      have hzh : ∀ k, z₀ k * (h k : ℂ) ≠ 0 := fun k ↦ mul_ne_zero (hz₀ k) (h k).ne_zero
      rw [eval_clearedBinomial_eq_zero_iff hzh, laurentEval_mul, hh a haL, mul_one]
    exact hsub hr
  have hq_eval_zero :
      ∀ h ∈ latticeOrthogonalTorus L, MvPolynomial.eval (fun k ↦ z₀ k * (h k : ℂ)) q = 0 := by
    intro h hh
    have hdiff0 := hI_eval_zero h hh (p - q) hp_sub_q_mem
    rw [map_sub, hp h hh, zero_sub, neg_eq_zero] at hdiff0
    exact hdiff0
  let H := ↥(latticeOrthogonalTorus L)
  let χ : ↥G → (H →* ℂ) := fun g ↦
    { toFun := fun h ↦ laurentEval (fun k ↦ (h.val k : ℂ)) (natToIntExp (rep g))
      map_one' := by
        change laurentEval (fun k ↦ ((1 : idx → ℂˣ) k : ℂ)) (natToIntExp (rep g)) = 1
        simp [laurentEval_def]
      map_mul' := fun _ _ ↦ laurentEval_mul (natToIntExp (rep g)) }
  have hχ_inj : Function.Injective χ := by
    intro g₁ g₂ h12
    by_contra hne
    have hne_val : g₁.val ≠ g₂.val := fun h ↦ hne (Subtype.ext h)
    have ha_nmem : natToIntExp (rep g₁) - natToIntExp (rep g₂) ∉ L := by
      intro haL
      have ha_ker :
          natToIntExp (rep g₁) - natToIntExp (rep g₂) ∈ (QuotientAddGroup.mk' L).ker := by
        rwa [QuotientAddGroup.ker_mk']
      have hker : π (natToIntExp (rep g₁) - natToIntExp (rep g₂)) = 0 :=
        AddMonoidHom.mem_ker.mp ha_ker
      rw [map_sub] at hker
      change πm (rep g₁) - πm (rep g₂) = 0 at hker
      rw [hrep_eq g₁, hrep_eq g₂, sub_eq_zero] at hker
      exact hne_val hker
    obtain ⟨h, hh, hsep⟩ :=
      exists_mem_latticeOrthogonalTorus_laurentEval_ne_one hL_tf ha_nmem
    have hsub_eq :
        laurentEval (fun k ↦ (h k : ℂ)) (natToIntExp (rep g₁) - natToIntExp (rep g₂)) =
          χ g₁ ⟨h, hh⟩ * (χ g₂ ⟨h, hh⟩)⁻¹ := by
      have hhnz : ∀ k, (h k : ℂ) ≠ 0 := fun k ↦ (h k).ne_zero
      rw [sub_eq_add_neg, laurentEval_add hhnz, laurentEval_neg]
      rfl
    have hχ_eq : χ g₁ ⟨h, hh⟩ = χ g₂ ⟨h, hh⟩ := congrFun (congrArg DFunLike.coe h12) ⟨h, hh⟩
    have hne0 : χ g₂ ⟨h, hh⟩ ≠ 0 := laurentEval_ne_zero (fun k ↦ (h k).ne_zero) _
    rw [hχ_eq, mul_inv_cancel₀ hne0] at hsub_eq
    exact hsep hsub_eq
  have hlin : LinearIndependent ℂ (fun g : ↥G ↦ (χ g : H → ℂ)) :=
    (linearIndependent_monoidHom H ℂ).comp χ hχ_inj
  have hsum_zero :
      ∑ g ∈ (Finset.univ : Finset ↥G),
        (c g * laurentEval z₀ (natToIntExp (rep g))) • (χ g : H → ℂ) = 0 := by
    ext h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hq_h := hq_eval_zero h.val h.property
    dsimp only [q] at hq_h
    rw [map_sum] at hq_h
    calc
      ∑ g : ↥G, (c g * laurentEval z₀ (natToIntExp (rep g))) * χ g h
          = ∑ g : ↥G, c g * (laurentEval z₀ (natToIntExp (rep g)) *
              laurentEval (fun k ↦ (h.val k : ℂ)) (natToIntExp (rep g))) := by
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [mul_assoc]; rfl
      _ = ∑ g : ↥G, MvPolynomial.eval (fun k ↦ z₀ k * (h.val k : ℂ))
            (MvPolynomial.C (c g) * MvPolynomial.monomial (rep g) 1) := by
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [map_mul, MvPolynomial.eval_C, eval_monomial_one, laurentEval_mul]
      _ = 0 := hq_h
  have hc_zero : ∀ g : ↥G, c g = 0 := by
    intro g
    have hterm := linearIndependent_iff'.mp hlin Finset.univ
      (fun g ↦ c g * laurentEval z₀ (natToIntExp (rep g))) hsum_zero g (Finset.mem_univ g)
    exact (mul_eq_zero.mp hterm).resolve_right (laurentEval_ne_zero hz₀ _)
  have hq_zero : q = 0 := by
    dsimp only [q]
    exact Finset.sum_eq_zero fun g _ ↦ by simp [hc_zero g]
  rw [hq_zero, sub_zero] at hp_sub_q_mem
  exact hp_sub_q_mem

/-! ### Finite Generation of Cleared Binomial Ideals -/

/-- Every cleared binomial ideal generated by `a ∈ L` at `z₀` is finitely generated by cleared
binomials corresponding to finitely many lattice elements `a₀, …, a_{r-1} ∈ L`. -/
public theorem exists_fin_clearedBinomial_span_eq {idx : Type*} [Fintype idx]
    (z₀ : idx → ℂ) (L : AddSubgroup (idx → ℤ)) {I : Ideal (MvPolynomial idx ℂ)}
    (hI : I = Ideal.span
      {q : MvPolynomial idx ℂ | ∃ a ∈ L, q = clearedBinomial a (laurentEval z₀ a)}) :
    ∃ (r : ℕ) (a : Fin r → (idx → ℤ)),
      (∀ i, a i ∈ L) ∧
        I = Ideal.span (Set.range fun i ↦ clearedBinomial (a i) (laurentEval z₀ (a i))) := by
  classical
  let S : Set (MvPolynomial idx ℂ) :=
    {q : MvPolynomial idx ℂ | ∃ a ∈ L, q = clearedBinomial a (laurentEval z₀ a)}
  have _ : IsNoetherianRing (MvPolynomial idx ℂ) := by
    let e := (MvPolynomial.renameEquiv ℂ (Fintype.equivFin idx)).symm.toRingEquiv
    have _ : IsNoetherianRing (MvPolynomial (Fin (Fintype.card idx)) ℂ) :=
      MvPolynomial.isNoetherianRing_fin
    exact isNoetherianRing_of_ringEquiv _ e
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  have hmem_fin (q : MvPolynomial idx ℂ) (hq : q ∈ s) :
      ∃ T_q : Finset (MvPolynomial idx ℂ), (T_q : Set _) ⊆ S ∧ q ∈ Ideal.span (T_q : Set _) := by
    have hqI : q ∈ I := by
      rw [← hs]
      exact Ideal.subset_span hq
    rw [hI] at hqI
    exact Submodule.mem_span_finite_of_mem_span hqI
  let T : Finset (MvPolynomial idx ℂ) :=
    s.attach.biUnion fun q ↦ (hmem_fin q.val q.property).choose
  have hTS : (T : Set (MvPolynomial idx ℂ)) ⊆ S := by
    intro q hq
    obtain ⟨⟨p, hp⟩, _, hqp⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hq)
    exact (hmem_fin p hp).choose_spec.1 hqp
  have hI_eq_T : I = Ideal.span (T : Set (MvPolynomial idx ℂ)) := by
    apply le_antisymm
    · rw [← hs, Ideal.span_le]
      intro q hq
      have hq_span := (hmem_fin q hq).choose_spec.2
      have hsub : ((hmem_fin q hq).choose : Set (MvPolynomial idx ℂ)) ⊆ (T : Set _) := by
        intro r hr
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, hr⟩)
      exact Ideal.span_mono hsub hq_span
    · rw [hI]
      exact Ideal.span_mono hTS
  let eT : Fin T.card ≃ ↥T := T.equivFin.symm
  have ha_ex (i : Fin T.card) :
      ∃ a ∈ L, (eT i).val = clearedBinomial a (laurentEval z₀ a) :=
    hTS (eT i).property
  let a : Fin T.card → (idx → ℤ) := fun i ↦ (ha_ex i).choose
  refine ⟨T.card, a, fun i ↦ (ha_ex i).choose_spec.1, ?_⟩
  have hrange : (Set.range fun i ↦ clearedBinomial (a i) (laurentEval z₀ (a i))) = (T : Set _) := by
    ext q
    simp only [Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩
      rw [← (ha_ex i).choose_spec.2]
      exact (eT i).property
    · intro hq
      refine ⟨T.equivFin ⟨q, hq⟩, ?_⟩
      rw [← (ha_ex (T.equivFin ⟨q, hq⟩)).choose_spec.2]
      simp [eT]
  rw [hrange]
  exact hI_eq_T

/-! ### Power-Constancy Rigidity on Zariski-Irreducible Varieties -/

private lemma exists_mem_subset_of_isIrreducible_biUnion {X α : Type*} [TopologicalSpace X]
    {V : Set X} (hV : IsIrreducible V) (F : Finset α) (Z : α → Set X)
    (hZ : ∀ μ ∈ F, IsClosed (Z μ)) (hcov : V ⊆ ⋃ μ ∈ F, Z μ) :
    ∃ μ ∈ F, V ⊆ Z μ := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exfalso
    obtain ⟨x, hx⟩ := hV.nonempty
    have := hcov hx
    simp at this
  | @insert μ F' hμ ih =>
    have hclosed_tail : IsClosed (⋃ ν ∈ F', Z ν) :=
      isClosed_biUnion_finset fun ν hν ↦ hZ ν (Finset.mem_insert_of_mem hν)
    have hsplit : V ⊆ Z μ ∪ ⋃ ν ∈ F', Z ν := by
      intro x hx
      have hx' := hcov hx
      simp only [Finset.mem_insert, Set.mem_iUnion, exists_prop] at hx'
      rcases hx' with ⟨ν, rfl | hν, hxν⟩
      · exact Or.inl hxν
      · exact Or.inr (Set.mem_biUnion hν hxν)
    rcases (isPreirreducible_iff_isClosed_union_isClosed.mp hV.isPreirreducible)
      (Z μ) (⋃ ν ∈ F', Z ν) (hZ μ (Finset.mem_insert_self μ F')) hclosed_tail hsplit with
      hhead | htail
    · exact ⟨μ, Finset.mem_insert_self μ F', hhead⟩
    · obtain ⟨ν, hνF', hVν⟩ := ih (fun ν hν ↦ hZ ν (Finset.mem_insert_of_mem hν)) htail
      exact ⟨ν, Finset.mem_insert_of_mem hνF', hVν⟩

/-- If `V` is Zariski irreducible, `V ⊆ zariskiClosure ℂ S`, and `(laurentEval z a)^m = w^m` on
`S` (where points of `S` lie in `(ℂˣ)^idx`), then `laurentEval z a = w * ω` holds uniformly for
all `z ∈ V ∩ (ℂˣ)^idx` for a single `m`-th root of unity `ω`. -/
public theorem forall_laurentEval_eq_on_variety_of_pow_eq_of_irreducible
    {idx : Type*} [Fintype idx] {V S : Set (idx → ℂ)}
    (hV_irred : @IsIrreducible (idx → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ idx) V)
    (hV_dense : V ⊆ MvPolynomial.zariskiClosure ℂ S)
    (hS_nz : ∀ z ∈ S, ∀ k, z k ≠ 0) (a : idx → ℤ) {m : ℕ} (hm : 0 < m) {w : ℂ}
    (hpow : ∀ z ∈ S, (laurentEval z a) ^ m = w ^ m) :
    ∃ ω : ℂ, ω ^ m = 1 ∧ ∀ z ∈ V, (∀ k, z k ≠ 0) → laurentEval z a = w * ω := by
  let _ : TopologicalSpace (idx → ℂ) := AlgebraicGeometry.affineZariskiTopology ℂ idx
  let F : Finset ℂ := Polynomial.nthRootsFinset m (1 : ℂ)
  let Z : ℂ → Set (idx → ℂ) := fun μ ↦
    MvPolynomial.zeroLocus ℂ (Ideal.span {clearedBinomial a (w * μ)})
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / m)) m :=
    Complex.isPrimitiveRoot_exp m hm.ne'
  have hS_sub : S ⊆ ⋃ μ ∈ F, Z μ := by
    intro z hz
    have hdiff : (laurentEval z a) ^ m - w ^ m = 0 := sub_eq_zero.mpr (hpow z hz)
    rw [hprim.pow_sub_pow_eq_prod_sub_mul (laurentEval z a) w hm] at hdiff
    obtain ⟨μ, hμF, hμ0⟩ := Finset.prod_eq_zero_iff.mp hdiff
    refine Set.mem_biUnion hμF ?_
    change z ∈ MvPolynomial.zeroLocus ℂ (Ideal.span {clearedBinomial a (w * μ)})
    simp only [MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq]
    change MvPolynomial.eval z (clearedBinomial a (w * μ)) = 0
    rw [eval_clearedBinomial_eq_zero_iff (hS_nz z hz), mul_comm w μ]
    exact sub_eq_zero.mp hμ0
  have hZ_closed (μ : ℂ) : IsClosed (Z μ) :=
    AlgebraicGeometry.isClosed_affineZariski_zeroLocus _
  have hU_closed : IsClosed (⋃ μ ∈ F, Z μ) :=
    isClosed_biUnion_finset fun μ _ ↦ hZ_closed μ
  have hV_sub : V ⊆ ⋃ μ ∈ F, Z μ := by
    have hcl : closure S ⊆ ⋃ μ ∈ F, Z μ := closure_minimal hS_sub hU_closed
    rw [AlgebraicGeometry.closure_affineZariski_eq_zariskiClosure] at hcl
    exact hV_dense.trans hcl
  obtain ⟨ω, hωF, hVω⟩ := exists_mem_subset_of_isIrreducible_biUnion hV_irred F Z
    (fun μ _ ↦ hZ_closed μ) hV_sub
  refine ⟨ω, (Polynomial.mem_nthRootsFinset hm 1).mp hωF, fun z hzV hznz ↦ ?_⟩
  have hzZ := hVω hzV
  change z ∈ MvPolynomial.zeroLocus ℂ (Ideal.span {clearedBinomial a (w * ω)}) at hzZ
  simp only [MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq]
    at hzZ
  change MvPolynomial.eval z (clearedBinomial a (w * ω)) = 0 at hzZ
  exact (eval_clearedBinomial_eq_zero_iff hznz a (w * ω)).mp hzZ

/-- If `V` is Zariski irreducible, `S ⊆ V` is Zariski dense in `V` (`V ⊆ zariskiClosure ℂ S`),
every point of `S` lies in `(ℂˣ)^idx`, and `(laurentEval z a)^m = w^m` on `S`, then there exists
an `m`-th root of unity `ω` such that `laurentEval z a = w * ω` for all `z ∈ S`. -/
public theorem forall_laurentEval_eq_of_pow_eq_of_irreducible {idx : Type*} [Fintype idx]
    {V S : Set (idx → ℂ)}
    (hV_irred : @IsIrreducible (idx → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ idx) V)
    (hV_dense : V ⊆ MvPolynomial.zariskiClosure ℂ S) (hSV : S ⊆ V)
    (hS_nz : ∀ z ∈ S, ∀ k, z k ≠ 0) (a : idx → ℤ) {m : ℕ} (hm : 0 < m) {w : ℂ}
    (hpow : ∀ z ∈ S, (laurentEval z a) ^ m = w ^ m) :
    ∃ ω : ℂ, ω ^ m = 1 ∧ ∀ z ∈ S, laurentEval z a = w * ω := by
  obtain ⟨ω, hω, hVω⟩ := forall_laurentEval_eq_on_variety_of_pow_eq_of_irreducible
    hV_irred hV_dense hS_nz a hm hpow
  exact ⟨ω, hω, fun z hzS ↦ hVω z (hSV hzS) (hS_nz z hzS)⟩

/-! ### Sharpness Counterexample -/

/-- Sharpness counterexample: the hypothesis `S ⊆ V` in
`forall_laurentEval_eq_of_pow_eq_of_irreducible` cannot be omitted. Taking `V = {![1]}` and
`S = {![1], ![-1]}` in `Fin 1 → ℂ` satisfies all other hypotheses (`a = ![1]`, `m = 2`, `w = 1`)
while admitting no `ω` with `laurentEval z ![1] = ω` on all of `S`. -/
public theorem not_forall_laurentEval_eq_of_pow_eq_without_subset :
    let V : Set (Fin 1 → ℂ) := {fun _ ↦ 1}
    let S : Set (Fin 1 → ℂ) := {fun _ ↦ 1, fun _ ↦ -1}
    @IsIrreducible (Fin 1 → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 1)) V ∧
      V ⊆ MvPolynomial.zariskiClosure ℂ S ∧
      (∀ z ∈ S, ∀ k, z k ≠ 0) ∧
      (∀ z ∈ S, (laurentEval z ![1]) ^ 2 = (1 : ℂ) ^ 2) ∧
      ¬ ∃ ω : ℂ, ω ^ 2 = 1 ∧ ∀ z ∈ S, laurentEval z ![1] = 1 * ω := by
  intro V S
  let _ : TopologicalSpace (Fin 1 → ℂ) := AlgebraicGeometry.affineZariskiTopology ℂ (Fin 1)
  have hVirred : IsIrreducible V := isIrreducible_singleton
  have hVdense : V ⊆ MvPolynomial.zariskiClosure ℂ S := by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact (MvPolynomial.zariskiClosure ℂ).le_closure S (Set.mem_insert _ _)
  have hSnz : ∀ z ∈ S, ∀ k : Fin 1, z k ≠ 0 := by
    intro z hz k
    rcases hz with rfl | rfl <;> norm_num
  have hpow : ∀ z ∈ S, (laurentEval z ![1]) ^ 2 = (1 : ℂ) ^ 2 := by
    intro z hz
    rcases hz with rfl | rfl <;> simp [laurentEval_def]
  refine ⟨hVirred, hVdense, hSnz, hpow, ?_⟩
  rintro ⟨ω, _, hω⟩
  have hpos := hω (fun _ ↦ 1) (Set.mem_insert _ _)
  have hneg := hω (fun _ ↦ -1) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  simp [laurentEval_def] at hpos hneg
  norm_num [← hpos] at hneg

end PaperLib.MultiplicativeTorus
