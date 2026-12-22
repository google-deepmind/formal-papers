module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import PaperLib.Computability.Circuit.BooleanDegreeClosure

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alman–Williams Interpolation, Lucas Periodicity, and Hegedűs's Lemma

Develops exact symmetric polynomial representations and positive-characteristic layer-separation
lower bounds on the Boolean cube `{0, 1}^n`:

* Elementary symmetric cube polynomials and the Alman–Williams integer interval interpolation
  theorem (`PaperLib.BooleanCube.exists_int_multilinear_interp_interval`,
  `PaperLib.BooleanCube.exists_multilinear_interp_interval`).
* Lucas prime-power binomial congruences (`PaperLib.BooleanCube.choose_prime_pow_sub_one_mod`,
  `PaperLib.BooleanCube.choose_prime_pow_mod`), exact representation of `p^ℓ`-periodic symmetric
  Boolean functions (`PaperLib.BooleanCube.exists_periodic_prime_pow_poly`), and Lucas's tight
  symmetric layer-separation polynomial (`PaperLib.BooleanCube.exists_lucas_layer_separator`).
* Hegedűs's positive-characteristic layer-separation degree lower bound
  (`PaperLib.BooleanCube.hegedus_lemma`), its `(1 - 1 / p)`-density amplification
  (`PaperLib.BooleanCube.exists_vanish_layer_dense_nonzero`), and Hegedűs's solution to Galvin's
  extremal set-balancing problem (`PaperLib.BooleanCube.hegedus_galvin_balancing`).

## Main definitions

* `PaperLib.BooleanCube.elemSymmCube`: the degree-`r` elementary symmetric multilinear polynomial.
* `PaperLib.BooleanCube.modPrimePowIndicatorPoly`: the exact degree-`(p^ℓ - 1)` indicator of a
  residue class of Hamming weight modulo `p^ℓ` in characteristic `p`.
* `PaperLib.BooleanCube.boolInner`: Boolean inner product `|{i | uᵢ = vᵢ = 1}|`.

## Main results

* `PaperLib.BooleanCube.exists_int_multilinear_interp_interval`: Alman–Williams integer interval
  interpolation of degree at most `L` on `[a, a + L]`.
* `PaperLib.BooleanCube.exists_periodic_prime_pow_poly`: exact multilinear polynomial of degree at
  most `p^ℓ - 1` for every `p^ℓ`-periodic symmetric Boolean function in characteristic `p`.
* `PaperLib.BooleanCube.exists_lucas_layer_separator`: exact degree-`p^{v_p(q)}` separator between
  Hamming layers `i` and `i + q` over `𝔽_p`.
* `PaperLib.BooleanCube.hegedus_lemma`: any polynomial in characteristic `p` vanishing on
  `{0, 1}^n_k` and nonzero somewhere on `{0, 1}^n_{k + p^ℓ}` has degree at least `p^ℓ`.
* `PaperLib.BooleanCube.exists_vanish_layer_dense_nonzero`: linear-algebraic amplification to
  non-vanishing fraction at least `1 - 1 / p` on `{0, 1}^n_{k + q}`.
* `PaperLib.BooleanCube.hegedus_galvin_balancing`: Hegedűs's `m ≥ p` lower bound for Galvin's
  problem on `n = 4 p` for every odd prime `p`.

## References

* J. Alman and R. Williams, *Probabilistic polynomials and Hamming nearest neighbors*, Proceedings
  of the 56th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2015), pp. 136–150
  (`doi:10.1109/FOCS.2015.18`).
* G. Hegedűs, *Balancing sets of vectors*, Studia Sci. Math. Hungar. 47 (2010), no. 3, 333–349
  (`doi:10.1556/SScMath.2009.1126`).
* C.-J. Lu, *An exact characterization of symmetric functions in `qAC⁰[2]`*, Theoretical Computer
  Science 261 (2001), no. 2, 297–303 (`doi:10.1016/S0304-3975(00)00144-4`).
-/

public section

namespace PaperLib

namespace BooleanCube

open Finset MvPolynomial
open scoped BigOperators

/-! ### Elementary symmetric polynomials, Alman–Williams interpolation, and Lucas separation -/

section LayerPolynomials

/-- The Hamming weight-`k` layer `{x : BitString n | weight x = k}`. -/
@[expose] def weightLayer (n k : ℕ) : Finset (BitString n) := univ.filter fun x ↦ weight x = k
private lemma mem_weightLayer {n k : ℕ} {x : BitString n} : x ∈ weightLayer n k ↔ weight x = k := by
  simp [weightLayer]
private lemma weight_comp_equiv {n : ℕ} (x : BitString n) (σ : Equiv.Perm (Fin n)) :
    weight (x ∘ σ) = weight x :=
  Finset.card_bij (fun i _ ↦ σ i) (fun _ h ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun j h ↦ ⟨σ.symm j, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp h).2⟩,
      σ.apply_symm_apply j⟩)
private lemma card_weightLayer (n k : ℕ) : #(weightLayer n k) = n.choose k := by
  have hch : n.choose k = #((univ : Finset (Fin n)).powersetCard k) := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [hch]
  exact Finset.card_bij (fun x _ ↦ univ.filter fun i ↦ x i = true)
    (fun x hx ↦ mem_powersetCard.mpr ⟨subset_univ _, mem_weightLayer.mp hx⟩)
    (fun x _ y _ h ↦ funext fun i ↦ by
      have hi := Finset.ext_iff.mp h i; simp only [mem_filter, mem_univ, true_and] at hi
      cases hx : x i <;> cases hy : y i <;> simp_all)
    (fun S hS ↦ ⟨fun i ↦ decide (i ∈ S),
      mem_weightLayer.mpr (by simpa [weight] using (mem_powersetCard.mp hS).2), by ext i; simp⟩)
private lemma totalDegree_neg' {σ R : Type*} [CommRing R] (p : MvPolynomial σ R) :
    (-p).totalDegree = p.totalDegree := by
  rw [totalDegree, totalDegree]; congr 1; ext s; simp [mem_support_iff]
private lemma totalDegree_sub' {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]; exact (totalDegree_add _ _).trans (by rw [totalDegree_neg'])
private lemma totalDegree_X_le {σ R : Type*} [CommSemiring R] (i : σ) :
    (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [X]; exact (totalDegree_monomial_le _ _).trans (by simp)

/-- The `r`-th elementary symmetric multilinear polynomial `∑_{S ⊆ [n], #S = r} ∏_{i ∈ S} X_i` in
`MvPolynomial (Fin n) R`. -/
noncomputable def elemSymmCube (R : Type*) [CommRing R] (n r : ℕ) : MvPolynomial (Fin n) R :=
  ∑ S ∈ (univ : Finset (Fin n)).powersetCard r, cubeMonomialPoly S

theorem elemSymmCube_mem_restrictDegree (R : Type*) [CommRing R] (n r : ℕ) :
    elemSymmCube R n r ∈ restrictDegree (Fin n) R 1 :=
  Submodule.sum_mem _ fun S _ ↦ cubeMonomialPoly_mem_restrictDegree S

theorem totalDegree_elemSymmCube_le (R : Type*) [CommRing R] (n r : ℕ) :
    (elemSymmCube R n r).totalDegree ≤ r := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun S hS ↦ ?_)
  exact (totalDegree_cubeMonomialPoly_le S).trans (mem_powersetCard.mp hS).2.le

theorem totalDegree_elemSymmCube (R : Type*) [CommRing R] [Nontrivial R] {n r : ℕ} (hr : r ≤ n) :
    (elemSymmCube R n r).totalDegree = r := by
  apply le_antisymm (totalDegree_elemSymmCube_le R n r)
  have hne : ((univ : Finset (Fin n)).powersetCard r).Nonempty := by
    rw [powersetCard_nonempty, card_univ, Fintype.card_fin]
    exact hr
  rcases hne with ⟨S₀, hS₀⟩
  have hmon : ∀ S : Finset (Fin n), (cubeMonomialPoly S : MvPolynomial (Fin n) R) =
      MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i 1) 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        change (∏ i ∈ (∅ : Finset (Fin n)), (X i : MvPolynomial (Fin n) R)) = _
        simp [MvPolynomial.monomial_zero']
    | insert a s ha ih =>
        change (∏ i ∈ insert a s, (X i : MvPolynomial (Fin n) R)) = _
        rw [prod_insert ha, sum_insert ha]
        change X a * cubeMonomialPoly s = _
        rw [ih, X, MvPolynomial.monomial_mul_monomial, one_mul]
  let d₀ : Fin n →₀ ℕ := ∑ i ∈ S₀, Finsupp.single i 1
  have hcoeff : (elemSymmCube R n r).coeff d₀ = 1 := by
    simp only [elemSymmCube, coeff_sum, hmon, coeff_monomial]
    rw [sum_eq_single S₀]
    · simp [d₀]
    · intro T _ hTS₀
      have hne : ∑ i ∈ T, Finsupp.single i (1 : ℕ) ≠ d₀ := fun hTd ↦ hTS₀ <| by
        ext i
        have hi := DFunLike.congr_fun hTd i
        by_cases hiT : i ∈ T <;> by_cases hiS : i ∈ S₀ <;>
          simp [d₀, Finsupp.single_apply, hiT, hiS] at hi ⊢
      simp [hne.symm]
    · intro hnot; exact absurd hS₀ hnot
  have hd₀_mem : d₀ ∈ (elemSymmCube R n r).support :=
    mem_support_iff.mpr (hcoeff ▸ one_ne_zero)
  have hd₀_deg : (d₀.sum fun _ e ↦ e) = r := by
    rw [Finsupp.sum]
    have hsupp : d₀.support = S₀ := by
      ext i; simp [d₀, Finsupp.single_apply]
    rw [hsupp]
    have hval : ∀ i ∈ S₀, d₀ i = 1 := fun i hi ↦ by
      simp [d₀, Finsupp.single_apply, hi]
    rw [sum_congr rfl hval]
    simpa using (mem_powersetCard.mp hS₀).2
  have hsup : (d₀.sum fun _ e ↦ e) ≤ (elemSymmCube R n r).totalDegree :=
    Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) hd₀_mem
  omega
@[simp]
theorem evalBitString_elemSymmCube (R : Type*) [CommRing R] (n r : ℕ) (x : BitString n) :
    evalBitString (elemSymmCube R n r) x = ((weight x).choose r : R) := by
  rw [elemSymmCube, evalBitString_sum]
  simp only [evalBitString_cubeMonomialPoly]
  let supp : Finset (Fin n) := univ.filter fun i ↦ x i = true
  have hterm : ∀ S : Finset (Fin n), cubeMonomial R S x = if S ⊆ supp then 1 else 0 := fun S ↦ by
    by_cases h : S ⊆ supp
    · rw [ite_eq_left h, cubeMonomial, ite_eq_left fun i hi ↦ (mem_filter.mp (h hi)).2]
    · rw [ite_eq_right h, cubeMonomial, ite_eq_right fun hall ↦
        h fun i hi ↦ mem_filter.mpr ⟨mem_univ _, hall i hi⟩]
  rw [sum_congr rfl fun S _ ↦ hterm S, sum_boole]
  have hfilt : ((univ : Finset (Fin n)).powersetCard r).filter (fun S ↦ S ⊆ supp) =
      supp.powersetCard r := by
    ext S; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]; tauto
  rw [hfilt, card_powersetCard]; rfl

/-- Permutation invariance of `elemSymmCube`: renaming coordinates by any `σ : Equiv.Perm (Fin n)`
leaves `elemSymmCube R n r` unchanged. -/
theorem rename_elemSymmCube (R : Type*) [CommRing R] (n r : ℕ) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename σ (elemSymmCube R n r) = elemSymmCube R n r := by
  change MvPolynomial.rename σ (∑ S ∈ (univ : Finset (Fin n)).powersetCard r, ∏ i ∈ S, X i) =
    ∑ S ∈ (univ : Finset (Fin n)).powersetCard r, ∏ i ∈ S, X i
  simp only [map_sum, map_prod, rename_X]
  refine sum_bij (fun S _ ↦ S.image σ) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_powersetCard, subset_univ, true_and] at hS ⊢
    rwa [card_image_of_injective S σ.injective]
  · intro S₁ _ S₂ _ h
    ext i
    have := Finset.ext_iff.mp h (σ i)
    simpa [σ.injective.eq_iff] using this
  · intro T hT
    refine ⟨T.image σ.symm, ?_, ?_⟩
    · simp only [mem_powersetCard, subset_univ, true_and] at hT ⊢
      rwa [card_image_of_injective T σ.symm.injective]
    · ext i; simp
  · intro S _
    exact (prod_image fun _ _ _ _ h ↦ σ.injective h).symm
private noncomputable def shiftedBinomCube (n a : ℕ) : ℕ → MvPolynomial (Fin n) ℤ
  | r => if a = 0 then elemSymmCube ℤ n r
         else ∑ s ∈ range (r + 1),
           C ((-1 : ℤ) ^ (r - s) * ((a + (r - s) - 1).choose (r - s) : ℤ)) * elemSymmCube ℤ n s
private lemma shiftedBinomCube_mem_restrictDegree (n a r : ℕ) :
    shiftedBinomCube n a r ∈ restrictDegree (Fin n) ℤ 1 := by
  simp only [shiftedBinomCube]
  split_ifs
  · exact elemSymmCube_mem_restrictDegree ℤ n r
  · refine Submodule.sum_mem _ fun s _ ↦ ?_
    have hm := Submodule.smul_mem (restrictDegree (Fin n) ℤ 1)
      ((-1 : ℤ) ^ (r - s) * ((a + (r - s) - 1).choose (r - s) : ℤ))
      (elemSymmCube_mem_restrictDegree ℤ n s)
    rwa [Algebra.smul_def] at hm
private lemma totalDegree_shiftedBinomCube_le (n a r : ℕ) :
    (shiftedBinomCube n a r).totalDegree ≤ r := by
  simp only [shiftedBinomCube]
  split_ifs
  · exact totalDegree_elemSymmCube_le ℤ n r
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_elemSymmCube_le ℤ n s).trans (Nat.lt_succ_iff.mp (mem_range.mp hs))
private lemma neg_choose_vandermonde (a w r : ℕ) (haw : a ≤ w) :
    ∑ s ∈ range (r + 1),
      (-1 : ℤ) ^ (r - s) * ((a + (r - s) - 1).choose (r - s) : ℤ) * (w.choose s : ℤ) =
      ((w - a).choose r : ℤ) := by
  induction a generalizing w r with
  | zero =>
      simp only [zero_add, Nat.sub_zero]
      rw [sum_eq_single r]
      · simp
      · intro s hs hsr
        have hlt : s < r := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hs)) hsr
        have hch : (r - s - 1).choose (r - s) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hch]
      · intro hnot; exact absurd (mem_range.mpr (Nat.lt_succ_self r)) hnot
  | succ a ih =>
      have ha1 : a + 1 ≤ w := haw
      obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
      have haw' : a ≤ w' := by omega
      induction r with
      | zero => simp
      | succ r _ =>
          have hgoal : ((w' + 1 - (a + 1)).choose (r + 1) : ℤ) = ((w' - a).choose (r + 1) : ℤ) := by
            simp
          rw [hgoal, ← ih w' (r + 1) haw']
          have hstep : ∀ s : ℕ, ((w' + 1).choose (s + 1) : ℤ) =
              (w'.choose (s + 1) : ℤ) + (w'.choose s : ℤ) := fun s ↦ by
            rw [Nat.choose_succ_succ, Nat.cast_add, add_comm]
          rw [sum_range_succ']
          simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, hstep]
          have hsplit : ∑ k ∈ range (r + 1),
              (-1 : ℤ) ^ (r + 1 - (k + 1)) * ((a + 1 + (r + 1 - (k + 1)) - 1).choose
                (r + 1 - (k + 1)) : ℤ) * ((w'.choose (k + 1) : ℤ) + (w'.choose k : ℤ)) =
              (∑ k ∈ range (r + 1),
                (-1 : ℤ) ^ (r - k) * ((a + (r - k)).choose (r - k) : ℤ) *
                  (w'.choose (k + 1) : ℤ)) +
              (∑ k ∈ range (r + 1),
                (-1 : ℤ) ^ (r - k) * ((a + (r - k)).choose (r - k) : ℤ) *
                  (w'.choose k : ℤ)) := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun k _ ↦ ?_
            have hrk : r + 1 - (k + 1) = r - k := Nat.succ_sub_succ r k
            have haeq : a + 1 + (r - k) - 1 = a + (r - k) := by omega
            rw [hrk, haeq]
            ring
          rw [hsplit]
          conv_rhs => rw [sum_range_succ']
          simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
          rw [add_assoc, add_comm _ ((-1 : ℤ) ^ (r + 1) * ((a + 1 + (r + 1) - 1).choose (r +
            1) : ℤ))]
          have hcombine :
              (-1 : ℤ) ^ (r + 1) * ((a + 1 + (r + 1) - 1).choose (r + 1) : ℤ) +
                ∑ k ∈ range (r + 1),
                  (-1 : ℤ) ^ (r - k) * ((a + (r - k)).choose (r - k) : ℤ) * (w'.choose k : ℤ) =
              ((-1 : ℤ) ^ (r + 1) * ((a + (r + 1) - 1).choose (r + 1) : ℤ)) +
                ∑ k ∈ range r,
                  (-1 : ℤ) ^ (r - (k + 1)) * ((a + (r - (k + 1))).choose (r - (k + 1)) : ℤ) *
                    (w'.choose (k + 1) : ℤ) := by
            rw [sum_range_succ' (f := fun k ↦
              (-1 : ℤ) ^ (r - k) * ((a + (r - k)).choose (r - k) : ℤ) * (w'.choose k : ℤ))]
            simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
            have h0 : (-1 : ℤ) ^ (r + 1) * ((a + 1 + (r + 1) - 1).choose (r + 1) : ℤ) +
                (-1 : ℤ) ^ r * ((a + r).choose r : ℤ) =
                (-1 : ℤ) ^ (r + 1) * ((a + (r + 1) - 1).choose (r + 1) : ℤ) := by
              have hsign : (-1 : ℤ) ^ (r + 1) = -((-1 : ℤ) ^ r) := by rw [pow_succ]; ring
              have hpascal : (a + 1 + (r + 1) - 1).choose (r + 1) =
                  (a + r).choose r + (a + (r + 1) - 1).choose (r + 1) := by
                have he1 : a + 1 + (r + 1) - 1 = (a + r) + 1 := by omega
                have he2 : a + (r + 1) - 1 = a + r := by omega
                rw [he1, he2, Nat.choose_succ_succ]
              rw [hpascal, Nat.cast_add, hsign]
              ring
            linarith
          have hrearr :
              (∑ k ∈ range (r + 1),
                (-1 : ℤ) ^ (r - k) * ((a + (r - k)).choose (r - k) : ℤ) *
                  (w'.choose (k + 1) : ℤ)) +
              ((-1 : ℤ) ^ (r + 1) * ((a + 1 + (r + 1) - 1).choose (r + 1) : ℤ) +
               ∑ k ∈ range (r + 1),
                (-1 : ℤ) ^ (r - k) * ((a + (r - k)).choose (r - k) : ℤ) * (w'.choose k : ℤ)) =
              (∑ k ∈ range (r + 1),
                (-1 : ℤ) ^ (r + 1 - (k + 1)) *
                  ((a + (r + 1 - (k + 1)) - 1).choose (r + 1 - (k + 1)) : ℤ) *
                  (w'.choose (k + 1) : ℤ)) +
              (-1 : ℤ) ^ (r + 1) * ((a + (r + 1) - 1).choose (r + 1) : ℤ) := by
            rw [hcombine]
            have htop :
                (∑ k ∈ range (r + 1),
                  (-1 : ℤ) ^ (r - k) * ((a + (r - k)).choose (r - k) : ℤ) *
                    (w'.choose (k + 1) : ℤ)) +
                (∑ k ∈ range r,
                  (-1 : ℤ) ^ (r - (k + 1)) * ((a + (r - (k + 1))).choose (r - (k + 1)) : ℤ) *
                    (w'.choose (k + 1) : ℤ)) =
                ∑ k ∈ range (r + 1),
                  (-1 : ℤ) ^ (r - k) * ((a + (r - k) - 1).choose (r - k) : ℤ) *
                    (w'.choose (k + 1) : ℤ) := by
              rw [sum_range_succ (n := r), sum_range_succ (n := r)]
              simp only [Nat.sub_self, pow_zero, add_zero, Nat.choose_zero_right, one_mul]
              have hsum : (∑ k ∈ range r,
                  (-1 : ℤ) ^ (r - k) * ((a + (r - k)).choose (r - k) : ℤ) *
                    (w'.choose (k + 1) : ℤ)) +
                (∑ k ∈ range r,
                  (-1 : ℤ) ^ (r - (k + 1)) * ((a + (r - (k + 1))).choose (r - (k + 1)) : ℤ) *
                    (w'.choose (k + 1) : ℤ)) =
                ∑ k ∈ range r,
                  (-1 : ℤ) ^ (r - k) * ((a + (r - k) - 1).choose (r - k) : ℤ) *
                    (w'.choose (k + 1) : ℤ) := by
                rw [← sum_add_distrib]
                refine sum_congr rfl fun k hk ↦ ?_
                have hkr : k < r := mem_range.mp hk
                set m : ℕ := r - (k + 1)
                have hrm : r - k = m + 1 := by omega
                rw [hrm]
                have hsign : (-1 : ℤ) ^ (m + 1) = -((-1 : ℤ) ^ m) := by rw [pow_succ]; ring
                have hpas : (a + (m + 1)).choose (m + 1) =
                    (a + m).choose m + (a + (m + 1) - 1).choose (m + 1) := by
                  have he1 : a + (m + 1) = (a + m) + 1 := by omega
                  have he2 : a + (m + 1) - 1 = a + m := by omega
                  rw [he2, he1, Nat.choose_succ_succ]
                rw [hpas, Nat.cast_add, hsign]
                ring
              linarith
            have hrhs : ∑ k ∈ range (r + 1),
                (-1 : ℤ) ^ (r + 1 - (k + 1)) *
                  ((a + (r + 1 - (k + 1)) - 1).choose (r + 1 - (k + 1)) : ℤ) *
                  (w'.choose (k + 1) : ℤ) =
                ∑ k ∈ range (r + 1),
                  (-1 : ℤ) ^ (r - k) * ((a + (r - k) - 1).choose (r - k) : ℤ) *
                    (w'.choose (k + 1) : ℤ) :=
              sum_congr rfl fun k _ ↦ by rw [Nat.succ_sub_succ]
            rw [hrhs]
            linarith
          linarith
private lemma evalBitString_shiftedBinomCube {n a r : ℕ} {x : BitString n}
    (hax : a ≤ weight x) :
    evalBitString (shiftedBinomCube n a r) x = ((weight x - a).choose r : ℤ) := by
  simp only [shiftedBinomCube]
  split_ifs with ha0
  · subst ha0; simp
  · rw [evalBitString_sum]
    simp only [evalBitString_mul, evalBitString_C, evalBitString_elemSymmCube]
    exact neg_choose_vandermonde a (weight x) r hax
private lemma newton_forward_diff_interp (g : ℕ → ℤ) (L j : ℕ) (hj : j ≤ L) :
    ∑ r ∈ range (L + 1),
      (∑ i ∈ range (r + 1), (-1 : ℤ) ^ (r - i) * (r.choose i : ℤ) * g i) * (j.choose r : ℤ) =
      g j := by
  have htrunc : ∑ r ∈ range (L + 1),
      (∑ i ∈ range (r + 1), (-1 : ℤ) ^ (r - i) * (r.choose i : ℤ) * g i) * (j.choose r : ℤ) =
      ∑ r ∈ range (j + 1),
        (∑ i ∈ range (r + 1), (-1 : ℤ) ^ (r - i) * (r.choose i : ℤ) * g i) * (j.choose r : ℤ) := by
    refine (sum_subset (range_mono (Nat.succ_le_succ hj)) fun r _ hr ↦ ?_).symm
    have hgt : j < r := by simp only [mem_range, not_lt] at hr; omega
    simp [Nat.choose_eq_zero_of_lt hgt]
  rw [htrunc]
  have hswap : ∑ r ∈ range (j + 1),
      (∑ i ∈ range (r + 1), (-1 : ℤ) ^ (r - i) * (r.choose i : ℤ) * g i) * (j.choose r : ℤ) =
      ∑ i ∈ range (j + 1), g i * (j.choose i : ℤ) *
        (∑ k ∈ range (j - i + 1), (-1 : ℤ) ^ k * ((j - i).choose k : ℤ)) := by
    simp_rw [sum_mul]
    have h1 : ∑ r ∈ range (j + 1), ∑ i ∈ range (r + 1),
        (-1 : ℤ) ^ (r - i) * (r.choose i : ℤ) * g i * (j.choose r : ℤ) =
        ∑ r ∈ range (j + 1), ∑ i ∈ range (j + 1),
          if i ≤ r then (-1 : ℤ) ^ (r - i) * (r.choose i : ℤ) * g i * (j.choose r : ℤ) else 0 := by
      refine sum_congr rfl fun r hr ↦ ?_
      rw [← sum_filter]
      congr 1
      ext i
      simp only [mem_range, mem_filter]
      have hrj : r ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hr)
      omega
    rw [h1, sum_comm]
    refine sum_congr rfl fun i hi ↦ ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [mul_sum]
    have hfilt : ∑ r ∈ range (j + 1),
        (if i ≤ r then (-1 : ℤ) ^ (r - i) * (r.choose i : ℤ) * g i * (j.choose r : ℤ) else 0) =
        ∑ r ∈ (range (j + 1)).filter (fun r ↦ i ≤ r),
          (-1 : ℤ) ^ (r - i) * (r.choose i : ℤ) * g i * (j.choose r : ℤ) := by
      rw [sum_filter]
    rw [hfilt]
    refine sum_nbij (fun r ↦ r - i) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [mem_filter, mem_range] at hr ⊢
      omega
    · intro r₁ hr₁ r₂ hr₂ h
      have h1 := mem_filter.mp hr₁
      have h2 := mem_filter.mp hr₂
      dsimp only at h; omega
    · intro k hk
      have hk' := mem_range.mp hk
      refine ⟨i + k, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, by dsimp only; omega⟩
    · intro r hr
      simp only [mem_filter, mem_range] at hr
      have hch : j.choose r * r.choose i = j.choose i * (j - i).choose (r - i) :=
        Nat.choose_mul hr.2
      have hchZ : (j.choose r : ℤ) * (r.choose i : ℤ) =
          (j.choose i : ℤ) * ((j - i).choose (r - i) : ℤ) := by exact_mod_cast hch
      calc (-1 : ℤ) ^ (r - i) * (r.choose i : ℤ) * g i * (j.choose r : ℤ)
          = g i * (-1 : ℤ) ^ (r - i) * ((j.choose r : ℤ) * (r.choose i : ℤ)) := by ring
        _ = g i * (j.choose i : ℤ) * ((-1 : ℤ) ^ (r - i) * ((j - i).choose (r - i) : ℤ)) := by
            rw [hchZ]; ring
  rw [hswap, sum_eq_single j]
  · simp
  · intro i hi hij
    have hlt : i < j := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hi)) hij
    have hpos : j - i ≠ 0 := by omega
    have halt : ∑ k ∈ range (j - i + 1), (-1 : ℤ) ^ k * ((j - i).choose k : ℤ) = 0 := by
      simpa using Int.alternating_sum_range_choose_of_ne hpos
    rw [halt, mul_zero]
  · intro hnot; exact absurd (mem_range.mpr (Nat.lt_succ_self j)) hnot

/-- **Alman–Williams integer polynomial interpolation on Hamming-weight intervals**
(Alman–Williams, FOCS 2015): for any `n, a, L : ℕ` and any integer target function `f : ℕ → ℤ`,
there is a multilinear polynomial `Q ∈ MvPolynomial (Fin n) ℤ` of total degree at most `L` such
that `evalBitString Q x = f (weight x)` for every `x : BitString n` with `weight x ∈ [a, a + L]`. -/
theorem exists_int_multilinear_interp_interval (n a L : ℕ) (f : ℕ → ℤ) :
    ∃ Q : MvPolynomial (Fin n) ℤ, Q ∈ restrictDegree (Fin n) ℤ 1 ∧ Q.totalDegree ≤ L ∧
      ∀ x : BitString n, a ≤ weight x → weight x ≤ a + L →
        evalBitString Q x = f (weight x) := by
  let coeff_r : ℕ → ℤ := fun r ↦
    ∑ i ∈ range (r + 1), (-1 : ℤ) ^ (r - i) * (r.choose i : ℤ) * f (a + i)
  let Q : MvPolynomial (Fin n) ℤ :=
    ∑ r ∈ range (L + 1), C (coeff_r r) * shiftedBinomCube n a r
  refine ⟨Q, ?_, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun r _ ↦ ?_
    simpa [Algebra.smul_def] using Submodule.smul_mem (restrictDegree (Fin n) ℤ 1) (coeff_r r)
      (shiftedBinomCube_mem_restrictDegree n a r)
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun r hr ↦ ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_shiftedBinomCube_le n a r).trans (Nat.lt_succ_iff.mp (mem_range.mp hr))
  · intro x hlo hhi
    simp only [Q, evalBitString_sum, evalBitString_mul, evalBitString_C,
      evalBitString_shiftedBinomCube hlo]
    have hsub : weight x - a ≤ L := by omega
    have hadd : a + (weight x - a) = weight x := Nat.add_sub_of_le hlo
    simpa [coeff_r, hadd] using newton_forward_diff_interp (fun i ↦ f (a + i)) L (weight x - a) hsub

/-- Ring-specialized corollary of `exists_int_multilinear_interp_interval` for Boolean-valued
spectra `f : ℕ → Bool` over any commutative ring `R`. -/
theorem exists_multilinear_interp_interval (R : Type*) [CommRing R] (n a L : ℕ) (f : ℕ → Bool) :
    ∃ Q : MvPolynomial (Fin n) R, Q ∈ restrictDegree (Fin n) R 1 ∧ Q.totalDegree ≤ L ∧
      ∀ x : BitString n, a ≤ weight x → weight x ≤ a + L →
        evalBitString Q x = bitVal R (f (weight x)) := by
  obtain ⟨Q₀, hQ₀_mlin, hQ₀_deg, hQ₀_eval⟩ :=
    exists_int_multilinear_interp_interval n a L (fun w ↦ if f w then 1 else 0)
  refine ⟨MvPolynomial.map (Int.castRingHom R) Q₀, ?_, ?_, ?_⟩
  · rw [mem_restrictDegree] at hQ₀_mlin ⊢
    intro d hd i
    exact hQ₀_mlin d (support_map_subset _ _ hd) i
  · exact (Finset.sup_le fun d hd ↦
      Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e)
        (support_map_subset _ _ hd)).trans hQ₀_deg
  · intro x hlo hhi
    rw [evalBitString_map, hQ₀_eval x hlo hhi]
    cases f (weight x) <;> simp [bitVal]

/-! ### Lucas modular binomial congruences and periodic symmetric representations -/
private lemma nat_choose_modEq_lucas {p : ℕ} [Fact p.Prime] (A B : ℕ) :
    A.choose B % p = (A % p).choose (B % p) * (A / p).choose (B / p) % p := by
  have hz := Choose.choose_modEq_choose_mod_mul_choose_div (n := A) (k := B) (p := p)
  rw [← Nat.cast_mul, Int.natCast_modEq_iff] at hz
  exact hz

/-- By Lucas's theorem, for prime `p` and `ℓ : ℕ`, `A.choose (p^ℓ - 1) ≡ 1 (mod p)` if `p^ℓ ∣ A + 1`
and `0 (mod p)` otherwise. -/
theorem choose_prime_pow_sub_one_mod {p : ℕ} (hp : p.Prime) (ℓ A : ℕ) :
    A.choose (p ^ ℓ - 1) % p = if p ^ ℓ ∣ A + 1 then 1 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  induction ℓ generalizing A with
  | zero =>
      simp [Nat.mod_eq_of_lt hp.one_lt]
  | succ ℓ ih =>
      have hpow_pos : 1 ≤ p ^ ℓ := Nat.one_le_pow ℓ p hp.pos
      have hdecomp : p ^ (ℓ + 1) - 1 = (p - 1) + p * (p ^ ℓ - 1) := by
        rw [pow_succ']
        have h1 : p * (p ^ ℓ - 1) = p * p ^ ℓ - p := by
          rw [Nat.mul_sub_left_distrib, mul_one]
        have hp_le : p ≤ p * p ^ ℓ := Nat.le_mul_of_pos_right p hpow_pos
        omega
      have hmod : (p ^ (ℓ + 1) - 1) % p = p - 1 := by
        rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (p ^ (ℓ + 1) - 1) / p = p ^ ℓ - 1 := by
        rw [hdecomp, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add]
      rw [nat_choose_modEq_lucas (p := p) A (p ^ (ℓ + 1) - 1), hmod, hdiv]
      have hAp : A % p < p := Nat.mod_lt A hp.pos
      by_cases hrem : A % p = p - 1
      · rw [hrem, Nat.choose_self, one_mul, ih (A / p)]
        have hA1 : A + 1 = p * (A / p + 1) := by
          have hda := (Nat.div_add_mod A p).symm
          rw [hrem] at hda
          rw [mul_add, mul_one]; omega
        have hdvd_iff : p ^ (ℓ + 1) ∣ A + 1 ↔ p ^ ℓ ∣ A / p + 1 := by
          rw [hA1, pow_succ', mul_dvd_mul_iff_left hp.ne_zero]
        simp [hdvd_iff]
      · have hlt : A % p < p - 1 := by omega
        have hndvd : ¬(p ^ (ℓ + 1) ∣ A + 1) := fun hdvd ↦ by
          have hpdvd : p ∣ A + 1 := dvd_trans ⟨p ^ ℓ, by rw [pow_succ']⟩ hdvd
          have hmod0 : (A + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hpdvd
          have hAeq : A = p * (A / p) + A % p := (Nat.div_add_mod A p).symm
          have hmod1 : (A + 1) % p = A % p + 1 := by
            conv_lhs => rw [hAeq]
            rw [show p * (A / p) + A % p + 1 = (A % p + 1) + p * (A / p) by ring,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          omega
        simp [Nat.choose_eq_zero_of_lt hlt, hndvd]

/-- By Lucas's theorem, for prime `p` and `ℓ : ℕ`, `A.choose (p^ℓ) ≡ ⌊A / p^ℓ⌋ (mod p)`. -/
theorem choose_prime_pow_mod {p : ℕ} (hp : p.Prime) (ℓ A : ℕ) :
    A.choose (p ^ ℓ) % p = A / p ^ ℓ % p := by
  have : Fact p.Prime := ⟨hp⟩
  induction ℓ generalizing A with
  | zero => simp
  | succ ℓ ih =>
      have hmod : p ^ (ℓ + 1) % p = 0 := by rw [pow_succ']; exact Nat.mul_mod_right p (p ^ ℓ)
      have hdiv : p ^ (ℓ + 1) / p = p ^ ℓ := by
        rw [pow_succ']; exact Nat.mul_div_right (p ^ ℓ) hp.pos
      rw [nat_choose_modEq_lucas (p := p) A (p ^ (ℓ + 1)), hmod, hdiv, Nat.choose_zero_right,
        one_mul, ih (A / p), Nat.div_div_eq_div_mul, ← pow_succ']

/-- Exact multilinear polynomial of degree at most `p^ℓ - 1` evaluating to `1` on `{0, 1}^n` when
`weight x ≡ r (mod p^ℓ)` and `0` otherwise, over any commutative ring `R` of prime characteristic
`p`. -/
noncomputable def modPrimePowIndicatorPoly (R : Type*) [CommRing R] (n q r : ℕ) :
    MvPolynomial (Fin n) R :=
  let c := 2 * q - 1 - r % q
  ∑ j ∈ range q, C ((c.choose (q - 1 - j) : R)) * elemSymmCube R n j

theorem modPrimePowIndicatorPoly_mem_restrictDegree (R : Type*) [CommRing R] (n q r : ℕ) :
    modPrimePowIndicatorPoly R n q r ∈ restrictDegree (Fin n) R 1 :=
  Submodule.sum_mem _ fun j _ ↦ by
    have hm := Submodule.smul_mem (restrictDegree (Fin n) R 1)
      (((2 * q - 1 - r % q).choose (q - 1 - j) : R)) (elemSymmCube_mem_restrictDegree R n j)
    rwa [Algebra.smul_def] at hm

theorem totalDegree_modPrimePowIndicatorPoly_le (R : Type*) [CommRing R] (n q r : ℕ) :
    (modPrimePowIndicatorPoly R n q r).totalDegree ≤ q - 1 := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj ↦ ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  have hjq : j < q := mem_range.mp hj
  exact (totalDegree_elemSymmCube_le R n j).trans (by omega)

theorem evalBitString_modPrimePowIndicatorPoly (R : Type*) [CommRing R] {p : ℕ}
    (hp : p.Prime) [CharP R p] {n ℓ : ℕ} (r : ℕ) (x : BitString n) :
    evalBitString (modPrimePowIndicatorPoly R n (p ^ ℓ) r) x =
      if weight x % p ^ ℓ = r % p ^ ℓ then 1 else 0 := by
  set q : ℕ := p ^ ℓ
  have hq_pos : 0 < q := pow_pos hp.pos ℓ
  set r0 : ℕ := r % q
  have hr0_lt : r0 < q := Nat.mod_lt r hq_pos
  set c : ℕ := 2 * q - 1 - r0
  simp only [modPrimePowIndicatorPoly, evalBitString_sum, evalBitString_mul, evalBitString_C,
    evalBitString_elemSymmCube]
  have hvand : ∑ j ∈ range q, c.choose (q - 1 - j) * (weight x).choose j =
      (weight x + c).choose (q - 1) := by
    have hq1 : (q - 1).succ = q := by omega
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (weight x).choose a * c.choose b), hq1]
    exact sum_congr rfl fun j _ ↦ mul_comm _ _
  have hcast : ∑ j ∈ range q, (c.choose (q - 1 - j) : R) * ((weight x).choose j : R) =
      (((weight x + c).choose (q - 1) : ℕ) : R) := by
    rw [← hvand, Nat.cast_sum]
    exact sum_congr rfl fun _ _ ↦ (Nat.cast_mul _ _).symm
  rw [hcast]
  have hmodp : (((weight x + c).choose (q - 1) : ℕ) : R) =
      ((((weight x + c).choose (q - 1) % p) : ℕ) : R) := by
    have hdiv := (Nat.div_add_mod ((weight x + c).choose (q - 1)) p).symm
    conv_lhs => rw [hdiv]
    rw [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero R p, zero_mul, zero_add]
  rw [hmodp, choose_prime_pow_sub_one_mod hp ℓ (weight x + c)]
  have hdvd_iff : q ∣ weight x + c + 1 ↔ weight x % q = r0 := by
    have heq : weight x + c + 1 = weight x + (q - r0) + q := by omega
    rw [heq, Nat.dvd_add_self_right, Nat.dvd_iff_mod_eq_zero]
    have hw_decomp : weight x = q * (weight x / q) + weight x % q :=
      (Nat.div_add_mod (weight x) q).symm
    have hwm_lt : weight x % q < q := Nat.mod_lt (weight x) hq_pos
    constructor
    · intro h0
      have h1 : (weight x % q + (q - r0)) % q = 0 := by
        have h2 : weight x + (q - r0) = (weight x % q + (q - r0)) + (weight x / q) * q := by
          rw [mul_comm]; omega
        rwa [h2, Nat.add_mul_mod_self_right] at h0
      have hsum_pos : 0 < weight x % q + (q - r0) := by omega
      have hsum_lt : weight x % q + (q - r0) < 2 * q := by omega
      rcases Nat.dvd_iff_mod_eq_zero.mpr h1 with ⟨k, hk⟩
      have hk1 : k = 1 := by nlinarith
      rw [hk1, mul_one] at hk; omega
    · intro heq'
      have : weight x + (q - r0) = q * (weight x / q + 1) := by
        rw [mul_add, mul_one]; omega
      rw [this, Nat.mul_mod_right]
  change (((if q ∣ weight x + c + 1 then 1 else 0 : ℕ) : R)) =
    if weight x % q = r0 then 1 else 0
  by_cases h : weight x % q = r0
  · simp [h, hdvd_iff.mpr h]
  · simp [h, mt hdvd_iff.mp h]

/-- **Exact low-degree representation of `p^ℓ`-periodic symmetric Boolean functions**: over any
commutative ring `R` of prime characteristic `p`, if `g : BitString n → Bool` satisfies
`g x = s (weight x)` where `s` has period `q = p^ℓ`, then `g` is computed exactly on `{0, 1}^n` by
a multilinear polynomial of total degree at most `q - 1` (hence at most `q`). -/
theorem exists_periodic_prime_pow_poly (R : Type*) [CommRing R] {p : ℕ} (hp : p.Prime)
    [CharP R p] {n ℓ : ℕ} {g : BitString n → Bool} {s : ℕ → Bool}
    (hgs : ∀ x : BitString n, g x = s (weight x))
    (hper : ∀ i : ℕ, i + p ^ ℓ ≤ n → s i = s (i + p ^ ℓ)) :
    ∃ Q : MvPolynomial (Fin n) R, Q ∈ restrictDegree (Fin n) R 1 ∧
      Q.totalDegree ≤ p ^ ℓ - 1 ∧
      ∀ x : BitString n, evalBitString Q x = bitVal R (g x) := by
  set q : ℕ := p ^ ℓ
  have hq_pos : 0 < q := pow_pos hp.pos ℓ
  have hs_mod : ∀ w ≤ n, s w = s (w % q) := by
    intro w hwn
    have hiter : ∀ k : ℕ, w % q + k * q ≤ n → s (w % q + k * q) = s (w % q) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          intro hle
          have heq : w % q + (k + 1) * q = (w % q + k * q) + q := by ring
          rw [heq, ← hper _ (heq ▸ hle)]
          exact ih (by omega)
    have hwd : w % q + w / q * q = w := by rw [add_comm, mul_comm, Nat.div_add_mod]
    simpa [hwd] using hiter (w / q) (hwd.symm ▸ hwn)
  let active : Finset ℕ := (range q).filter (fun r ↦ r ≤ n ∧ s r = true)
  let Q : MvPolynomial (Fin n) R := ∑ r ∈ active, modPrimePowIndicatorPoly R n q r
  refine ⟨Q, Submodule.sum_mem _ fun r _ ↦ modPrimePowIndicatorPoly_mem_restrictDegree R n q r,
    (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun r _ ↦ totalDegree_modPrimePowIndicatorPoly_le R n q r), ?_⟩
  intro x
  have hwx : weight x ≤ n := by
    simpa [weight] using (card_filter_le (univ : Finset (Fin n)) (fun i ↦ x i = true))
  rw [hgs x, hs_mod (weight x) hwx]
  rw [show Q = ∑ r ∈ active, modPrimePowIndicatorPoly R n (p ^ ℓ) r from rfl, evalBitString_sum]
  set r0 : ℕ := weight x % q
  have hr0_lt : r0 < q := Nat.mod_lt (weight x) hq_pos
  have hr0_le : r0 ≤ n := (Nat.mod_le (weight x) q).trans hwx
  cases hsr : s r0
  · rw [sum_eq_zero]
    · simp [bitVal]
    · intro r hr
      simp only [active, mem_filter, mem_range] at hr
      rw [evalBitString_modPrimePowIndicatorPoly R hp, ← show q = p ^ ℓ from rfl,
        Nat.mod_eq_of_lt hr.1]
      have hne : r0 ≠ r := fun heq ↦ Bool.false_ne_true (hsr.symm.trans (heq ▸ hr.2.2))
      simp [r0, hne]
  · rw [sum_eq_single r0]
    · rw [evalBitString_modPrimePowIndicatorPoly R hp, ← show q = p ^ ℓ from rfl,
        Nat.mod_eq_of_lt hr0_lt]
      simp [r0, bitVal]
    · intro r hr hne
      simp only [active, mem_filter, mem_range] at hr
      rw [evalBitString_modPrimePowIndicatorPoly R hp, ← show q = p ^ ℓ from rfl,
        Nat.mod_eq_of_lt hr.1]
      simp [r0, Ne.symm hne]
    · intro hnot
      exact absurd (mem_filter.mpr ⟨mem_range.mpr hr0_lt, hr0_le, hsr⟩) hnot

/-- **Lucas's layer-separation polynomial** (Lu 2001; Hegedűs 2009): for any prime `p`, positive
integers `n` and `q`, and `i : ℕ` with `i + q ≤ n`, setting `ℓ = padicValNat p q`, there is a
permutation-invariant multilinear polynomial `Q ∈ MvPolynomial (Fin n) (ZMod p)` of exact total
degree `p^ℓ` vanishing at every point of `weightLayer n i` and non-vanishing at every point of
`weightLayer n (i + q)`. -/
theorem exists_lucas_layer_separator {p : ℕ} (hp : p.Prime) {n i q : ℕ}
    (hq : 0 < q) (hiq : i + q ≤ n) :
    ∃ Q : MvPolynomial (Fin n) (ZMod p),
      Q ∈ restrictDegree (Fin n) (ZMod p) 1 ∧
      (∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ Q = Q) ∧
      Q.totalDegree = p ^ padicValNat p q ∧
      (∀ a ∈ weightLayer n i, evalBitString Q a = 0) ∧
      (∀ b ∈ weightLayer n (i + q), evalBitString Q b ≠ 0) := by
  have : Fact p.Prime := ⟨hp⟩
  set ℓ : ℕ := padicValNat p q
  have hℓ : ℓ = multiplicity p q := Nat.padicValNat_def
  have hdvd : p ^ ℓ ∣ q := (multiplicity_dvd_iff_le hq.ne').mpr hℓ.le
  have hnot_dvd : ¬ p ^ (ℓ + 1) ∣ q := fun h ↦ by
    have hle := (multiplicity_dvd_iff_le hq.ne').mp h
    omega
  rcases hdvd with ⟨s, hs⟩
  have hp_ndvd_s : ¬ p ∣ s := fun hps ↦ hnot_dvd (by
    rcases hps with ⟨t, rfl⟩
    exact ⟨t, by rw [hs, pow_succ]; ring⟩)
  have hpℓ_le_q : p ^ ℓ ≤ q := Nat.le_of_dvd hq ⟨s, hs⟩
  have hpℓ_le_n : p ^ ℓ ≤ n := by omega
  let aℓ : ZMod p := ((i / p ^ ℓ : ℕ) : ZMod p)
  let Q : MvPolynomial (Fin n) (ZMod p) := elemSymmCube (ZMod p) n (p ^ ℓ) - C aℓ
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_⟩
  · refine Submodule.sub_mem _ (elemSymmCube_mem_restrictDegree (ZMod p) n (p ^ ℓ)) ?_
    rw [mem_restrictDegree]; intro d hd j
    by_cases ha0 : aℓ = 0
    · simp [ha0] at hd
    · simp only [support_C, ha0, ↓reduceIte, mem_singleton] at hd; subst hd; simp
  · intro σ
    simp [Q, map_sub, rename_elemSymmCube]
  · have hdegE : (elemSymmCube (ZMod p) n (p ^ ℓ)).totalDegree = p ^ ℓ :=
      totalDegree_elemSymmCube (ZMod p) hpℓ_le_n
    have hdegC : (-C aℓ : MvPolynomial (Fin n) (ZMod p)).totalDegree <
        (elemSymmCube (ZMod p) n (p ^ ℓ)).totalDegree := by
      rw [totalDegree_neg', totalDegree_C, hdegE]
      exact pow_pos hp.pos ℓ
    rw [show Q = elemSymmCube (ZMod p) n (p ^ ℓ) + (-C aℓ) from sub_eq_add_neg _ _,
      totalDegree_add_eq_left_of_totalDegree_lt hdegC, hdegE]
  · intro a ha
    have hwa : weight a = i := mem_weightLayer.mp ha
    simp only [Q, evalBitString_sub, evalBitString_elemSymmCube, evalBitString_C, hwa, aℓ]
    have hch : ((i.choose (p ^ ℓ) : ℕ) : ZMod p) = ((i / p ^ ℓ : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, choose_prime_pow_mod hp ℓ i]
    simp [hch]
  · intro b hb
    have hwb : weight b = i + q := mem_weightLayer.mp hb
    simp only [Q, evalBitString_sub, evalBitString_elemSymmCube, evalBitString_C, hwb, aℓ]
    have hdiv_add : (i + q) / p ^ ℓ = i / p ^ ℓ + s := by
      rw [hs, Nat.add_mul_div_left i s (pow_pos hp.pos ℓ)]
    have hch : (((i + q).choose (p ^ ℓ) : ℕ) : ZMod p) =
      ((i / p ^ ℓ : ℕ) : ZMod p) + (s : ZMod p) := by
      rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff, Nat.ModEq,
        choose_prime_pow_mod hp ℓ (i + q), hdiv_add]
    rw [hch, add_sub_cancel_left]
    exact fun hs0 ↦ hp_ndvd_s ((ZMod.natCast_eq_zero_iff s p).mp hs0)

end LayerPolynomials

/-! ### Hegedűs's lemma, density amplification, and Galvin's balancing problem -/

section Hegedus

/-- **Hegedűs's lemma** (Hegedűs 2009): let `K` be a field of prime characteristic `p > 0`, and
fix positive integers `n, k, q` with `q ≤ k`, `k + q ≤ n`, and `q = p^ℓ` a power of `p`. If
`P ∈ MvPolynomial (Fin n) K` vanishes at all `a ∈ weightLayer n k` and does not vanish at some
`b ∈ weightLayer n (k + q)`, then `q ≤ P.totalDegree`. -/
theorem hegedus_lemma {K : Type*} [Field K] {p : ℕ} (hp : p.Prime) [CharP K p]
    {n k q ℓ : ℕ} (hq_pow : q = p ^ ℓ) (hqk : q ≤ k)
    {P : MvPolynomial (Fin n) K}
    (hvan : ∀ a ∈ weightLayer n k, evalBitString P a = 0)
    {b : BitString n} (hb : b ∈ weightLayer n (k + q)) (hPb : evalBitString P b ≠ 0) :
    q ≤ P.totalDegree := by
  classical
  have hq_pos : 0 < q := hq_pow ▸ pow_pos hp.pos ℓ
  by_contra hlt
  push Not at hlt
  have hdegP : P.totalDegree ≤ q - 1 := by omega
  let suppB : Finset (Fin n) := univ.filter (fun i ↦ b i = true)
  have hcardB : #suppB = k + q := mem_weightLayer.mp hb
  set m : ℕ := 2 * q - 1
  have hm_le : m ≤ #suppB := by omega
  obtain ⟨T, hTB, hcardT⟩ := exists_subset_card_eq hm_le
  let eT : Fin m ≃ T := (Fintype.equivFinOfCardEq (by simp [hcardT])).symm
  let embed : BitString m → BitString n := fun z i ↦
    if hi : i ∈ T then !(z (eT.symm ⟨i, hi⟩)) else b i
  have hweight_embed : ∀ z : BitString m, weight (embed z) = k + q - weight z := by
    intro z
    have hsplit : weight (embed z) =
        #(T.filter (fun i ↦ embed z i = true)) +
        #((univ \ T).filter (fun i ↦ embed z i = true)) := by
      simp only [weight]
      rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff_self_right)]
      congr 1; ext i; by_cases hi : i ∈ T <;> simp [hi]
    have honT : #(T.filter (fun i ↦ embed z i = true)) = m - weight z := by
      have hT1 : #(T.filter (fun i ↦ embed z i = true)) =
          #(univ.filter (fun j : Fin m ↦ z j = false)) := by
        refine card_bij (fun i hi ↦ eT.symm ⟨i, (mem_filter.mp hi).1⟩)
          (fun i hi ↦ by
            rcases mem_filter.mp hi with ⟨hiT, hemb⟩
            simp only [embed, hiT, ↓reduceDIte, Bool.not_eq_true'] at hemb
            exact mem_filter.mpr ⟨mem_univ _, hemb⟩)
          (fun i₁ hi₁ i₂ hi₂ h ↦ by
            have := eT.symm.injective h
            exact congrArg Subtype.val this)
          (fun j hj ↦ ⟨(eT j).val, by
            have hjf : z j = false := (mem_filter.mp hj).2
            simp [embed, (eT j).property, hjf], by simp⟩)
      have hzf := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
        (fun j ↦ z j = true)
      simp only [card_univ, Fintype.card_fin] at hzf
      change weight z + _ = m at hzf
      have heq_f : univ.filter (fun j : Fin m ↦ ¬z j = true) =
          univ.filter (fun j : Fin m ↦ z j = false) := by ext j; simp
      rw [heq_f] at hzf
      omega
    have hoffT : #((univ \ T).filter (fun i ↦ embed z i = true)) = k + q - m := by
      have heq_off : (univ \ T).filter (fun i ↦ embed z i = true) = suppB \ T := by
        ext i
        by_cases hi : i ∈ T <;> simp [embed, suppB, hi]
      rw [heq_off, card_sdiff_of_subset hTB, hcardB, hcardT]
    have hwz : weight z ≤ m := by
      simpa [weight] using (card_filter_le (univ : Finset (Fin m)) (fun j ↦ z j = true))
    omega
  let sub : Fin n → MvPolynomial (Fin m) K := fun i ↦
    if hi : i ∈ T then 1 - X (eT.symm ⟨i, hi⟩) else C (bitVal K (b i))
  let Rpoly : MvPolynomial (Fin m) K := MvPolynomial.aeval sub P
  have hsub_deg : ∀ i : Fin n, (sub i).totalDegree ≤ 1 := fun i ↦ by
    dsimp only [sub]
    split_ifs with hi
    · exact (totalDegree_sub' _ _).trans (max_le (by simp) (totalDegree_X_le _))
    · simp
  have hR_deg : Rpoly.totalDegree ≤ q - 1 := by
    change (aeval sub P).totalDegree ≤ q - 1
    conv_lhs => rw [P.as_sum, map_sum]
    refine ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)).trans hdegP
    rw [aeval_monomial]
    refine (totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i ∈ s.support, (sub i ^ s i).totalDegree
        ≤ ∑ i ∈ s.support, s i * 1 :=
          sum_le_sum fun i _ ↦ (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hsub_deg i))
      _ = s.sum (fun _ e ↦ e) := by simp [Finsupp.sum]
      _ ≤ P.totalDegree := Finset.le_sup (f := fun t : Fin n →₀ ℕ ↦ t.sum fun _ e ↦ e) hs
  have hR_eval : ∀ z : BitString m, evalBitString Rpoly z = evalBitString P (embed z) := by
    intro z
    rw [evalBitString_bind₁]
    change MvPolynomial.eval (fun i ↦ evalBitString (sub i) z) P =
      MvPolynomial.eval (bitPoint (embed z)) P
    have hpt : (fun i ↦ evalBitString (sub i) z) = bitPoint (embed z) := by
      ext i; by_cases hi : i ∈ T
      · simp only [sub, hi, ↓reduceDIte, embed, bitPoint]
        cases hz : z (eT.symm ⟨i, hi⟩) <;> simp [hz, bitVal]
      · simp [sub, hi, embed, bitPoint]
    rw [hpt]
  let Fpoly : MvPolynomial (Fin m) K := modPrimePowIndicatorPoly K m (p ^ ℓ) 0
  have hprod_mem : evalBitString (Rpoly * Fpoly) ∈ lowDegree K (Fin m) (m - 1) := by
    have hdeg_prod : (Rpoly * Fpoly).totalDegree ≤ m - 1 := by
      refine (totalDegree_mul _ _).trans ?_
      have hFdeg : Fpoly.totalDegree ≤ q - 1 := by
        simpa [Fpoly, ← hq_pow] using totalDegree_modPrimePowIndicatorPoly_le K m (p ^ ℓ) 0
      omega
    exact evalBitString_mem_lowDegree _ hdeg_prod
  let z0 : BitString m := fun _ ↦ false
  have hprod_pt : ∀ z : BitString m,
      evalBitString (Rpoly * Fpoly) z = if z = z0 then evalBitString P b else 0 := by
    intro z
    rw [evalBitString_mul, hR_eval, evalBitString_modPrimePowIndicatorPoly K hp 0 z, ← hq_pow,
      Nat.zero_mod]
    have hwz : weight z ≤ m := by
      simpa [weight] using (card_filter_le (univ : Finset (Fin m)) (fun j ↦ z j = true))
    by_cases hz0 : z = z0
    · subst hz0
      have hw0 : weight z0 = 0 := by simp [z0, weight]
      have hemb0 : embed z0 = b := by
        ext i; by_cases hi : i ∈ T
        · have hbi : b i = true := (mem_filter.mp (hTB hi)).2
          simp [embed, z0, hi, hbi]
        · simp [embed, hi]
      simp [hw0, hemb0]
    · simp only [hz0, ↓reduceIte]
      have hw_pos : 0 < weight z := by
        rw [weight, card_pos]
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        apply hz0
        ext j
        cases hzj : z j
        · rfl
        · have : j ∈ univ.filter (fun i : Fin m ↦ z i = true) := by simp [hzj]
          rw [hemp] at this; simp at this
      by_cases hmod : weight z % q = 0
      · rcases Nat.dvd_iff_mod_eq_zero.mpr hmod with ⟨t, ht⟩
        have hlt2 : weight z < 2 * q := by omega
        have ht1 : t = 1 := by nlinarith
        have hwq : weight z = q := by rw [ht, ht1, mul_one]
        have hmem_k : embed z ∈ weightLayer n k := by
          rw [mem_weightLayer, hweight_embed, hwq]; omega
        rw [hvan (embed z) hmem_k, zero_mul]
      · simp [hmod]
  let ind0 : MvPolynomial (Fin m) K := ∏ j : Fin m, (1 - X j)
  let I0 : MvPolynomial (Fin m) K := C (evalBitString P b) * ind0
  have hind0_mlin : ind0 ∈ restrictDegree (Fin m) K 1 := by
    rw [mem_restrictDegree]; intro d hd j
    have hprod_deg : ∀ s : Finset (Fin m),
        (∏ k ∈ s, (1 - X k : MvPolynomial (Fin m) K)).degreeOf j ≤ if j ∈ s then 1 else 0 := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [prod_insert ha]; refine (degreeOf_mul_le _ _ _).trans ?_
        have h1 : (1 - X a : MvPolynomial (Fin m) K).degreeOf j ≤ if j = a then 1 else 0 := by
          rw [sub_eq_add_neg, neg_eq_neg_one_mul]
          refine (degreeOf_add_le _ _ _).trans (max_le (by simp) ?_)
          have hneg : ((-1 : MvPolynomial (Fin m) K) * X a).degreeOf j ≤
            (X a : MvPolynomial (Fin m) K).degreeOf j := by
            refine (degreeOf_mul_le _ _ _).trans ?_
            have h0 : (-1 : MvPolynomial (Fin m) K).degreeOf j = 0 := by
              rw [show (-1 : MvPolynomial (Fin m) K) = C (-1) by simp]; exact degreeOf_C _ _
            rw [h0, zero_add]
          refine hneg.trans ?_
          by_cases hja : j = a
          · subst hja; simp
          · simp [hja, degreeOf_X_of_ne]
        by_cases hja : j = a
        · subst hja; simp [ha] at h1 ih ⊢; omega
        · simp [hja] at h1 ih ⊢; omega
    exact (by rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun t : Fin m →₀ ℕ ↦ t j) hd :
      d j ≤ ind0.degreeOf j).trans ((hprod_deg univ).trans (by simp))
  have hI0_mlin : I0 ∈ restrictDegree (Fin m) K 1 := by
    simpa [I0, Algebra.smul_def] using Submodule.smul_mem (restrictDegree (Fin m) K 1)
      (evalBitString P b) hind0_mlin
  have hI0_eval : evalBitString I0 = evalBitString (Rpoly * Fpoly) := by
    ext z
    rw [hprod_pt z, show I0 = C (evalBitString P b) * ind0 from rfl, evalBitString_mul,
      evalBitString_C, evalBitString_prod]
    by_cases hz : z = z0
    · subst hz; simp [z0, bitVal]
    · have hex : ∃ j : Fin m, z j = true := by
        by_contra hall; push Not at hall; exact hz (funext fun j ↦ Bool.eq_false_iff.mpr (hall j))
      obtain ⟨j, hj⟩ := hex
      have h0 : ∏ k : Fin m, evalBitString (1 - X k : MvPolynomial (Fin m) K) z = 0 :=
        prod_eq_zero (mem_univ j) (by simp [hj, bitVal])
      rw [ite_eq_right hz, h0, mul_zero]
  have hI0_deg_le : I0.totalDegree ≤ m - 1 :=
    (totalDegree_le_iff_evalBitString_mem_lowDegree hI0_mlin (m - 1)).mpr (hI0_eval ▸ hprod_mem)
  let dTop : Fin m →₀ ℕ := ∑ j : Fin m, Finsupp.single j 1
  have hcoeff_ind : ind0.coeff dTop = (-1 : K) ^ m := by
    have hsub_prod : ∀ S : Finset (Fin m),
        (∏ j ∈ S, (1 - X j : MvPolynomial (Fin m) K)).coeff (∑ j ∈ S, Finsupp.single j 1) =
          (-1 : K) ^ #S := by
      intro S; induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [prod_insert ha, sum_insert ha, card_insert_of_notMem ha, sub_mul, one_mul]
          have hsub : ∀ p q : MvPolynomial (Fin m) K, ∀ t, (p - q).coeff t =
            p.coeff t - q.coeff t :=
            fun _ _ _ ↦ rfl
          rw [hsub]
          have h1 : (∏ j ∈ s, (1 - X j : MvPolynomial (Fin m) K)).coeff
              (Finsupp.single a 1 + ∑ j ∈ s, Finsupp.single j 1) = 0 := by
            have hdeg_s : (∏ j ∈ s, (1 - X j : MvPolynomial (Fin m) K)).totalDegree ≤ #s := by
              refine (totalDegree_finsetProd _ _).trans ?_
              calc ∑ j ∈ s, (1 - X j : MvPolynomial (Fin m) K).totalDegree
                  ≤ ∑ _j ∈ s, 1 := sum_le_sum fun j _ ↦
                    (totalDegree_sub' _ _).trans (max_le (by simp) (totalDegree_X_le j))
                _ = #s := by simp
            by_contra hnz
            have hle := (Finset.le_sup (f := fun t : Fin m →₀ ℕ ↦ t.sum fun _ e ↦ e)
              (mem_support_iff.mpr hnz)).trans hdeg_s
            have hsum_deg : ((Finsupp.single a 1 + ∑ j ∈ s, Finsupp.single j 1).sum
                fun _ e ↦ e) = #s + 1 := by
              rw [← sum_insert (f := fun j ↦ Finsupp.single j (1 : ℕ)) ha, Finsupp.sum]
              have hsp : (∑ j ∈ insert a s, Finsupp.single j (1 : ℕ)).support = insert a s := by
                ext j
                by_cases hja : j = a <;> by_cases hjs : j ∈ s <;>
                  simp [Finsupp.single_apply, hja, hjs]
              rw [hsp]
              have hv : ∀ j ∈ insert a s,
                  (∑ i ∈ insert a s, Finsupp.single i (1 : ℕ)) j = 1 := fun j hj ↦ by
                simp [Finsupp.single_apply, hj]
              rw [sum_congr rfl hv, sum_const, card_insert_of_notMem ha]
              simp
            omega
          have h2 : (X a * ∏ j ∈ s, (1 - X j : MvPolynomial (Fin m) K)).coeff
              (Finsupp.single a 1 + ∑ j ∈ s, Finsupp.single j 1) =
              (∏ j ∈ s, (1 - X j : MvPolynomial (Fin m) K)).coeff
                (∑ j ∈ s, Finsupp.single j 1) := by
            rw [mul_comm, add_comm, coeff_mul_X (∑ j ∈ s, Finsupp.single j 1) a _]
          rw [h1, h2, ih, pow_succ]
          ring
    simpa [ind0, dTop] using hsub_prod univ
  have hcoeff_I0 : I0.coeff dTop ≠ 0 := by
    rw [show I0 = C (evalBitString P b) * ind0 from rfl, coeff_C_mul, hcoeff_ind]
    exact mul_ne_zero hPb (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero))
  have hm_le_I0 : m ≤ I0.totalDegree := by
    have hdeg_top : (dTop.sum fun _ e ↦ e) = m := by
      rw [Finsupp.sum]
      have hsp : dTop.support = univ := by
        ext j; simp [dTop, Finsupp.single_apply]
      rw [hsp]
      have hv : ∀ j ∈ (univ : Finset (Fin m)), dTop j = 1 := fun j _ ↦ by
        simp [dTop, Finsupp.single_apply]
      rw [sum_congr rfl hv]
      simp
    have hle_sup : (dTop.sum fun _ e ↦ e) ≤ I0.totalDegree :=
      Finset.le_sup (f := fun t : Fin m →₀ ℕ ↦ t.sum fun _ e ↦ e) (mem_support_iff.mpr hcoeff_I0)
    omega
  omega

/-- **Linear-algebraic non-vanishing amplification on Hamming layers**: let `K` be a field of prime
characteristic `p > 0` and let `n, k, M : ℕ` with `M ≤ n`. If there exists `P ∈ MvPolynomial
(Fin n) K` vanishing on all `a ∈ weightLayer n k` and nonzero at some `b ∈ weightLayer n M`, then
there exists `Q ∈ MvPolynomial (Fin n) K` with `Q.totalDegree ≤ P.totalDegree` vanishing on all
`a ∈ weightLayer n k` and nonzero on at least a `(1 - 1 / p)`-fraction of `weightLayer n M`. -/
theorem exists_vanish_layer_dense_nonzero {K : Type*} [Field K] [DecidableEq K] {p : ℕ}
    (hp : p.Prime) [CharP K p] {n k M : ℕ} {P : MvPolynomial (Fin n) K}
    (hvan : ∀ a ∈ weightLayer n k, evalBitString P a = 0)
    {b : BitString n} (hb : b ∈ weightLayer n M) (hPb : evalBitString P b ≠ 0) :
    ∃ Q : MvPolynomial (Fin n) K,
      Q.totalDegree ≤ P.totalDegree ∧
      (∀ a ∈ weightLayer n k, evalBitString Q a = 0) ∧
      (1 - 1 / (p : ℝ)) * (n.choose M : ℝ) ≤
        (#((weightLayer n M).filter (fun c ↦ evalBitString Q c ≠ 0)) : ℝ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set d : ℕ := P.totalDegree
  let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  have hφ_inj : Function.Injective φ := RingHom.injective φ
  let _ : Algebra (ZMod p) K := φ.toAlgebra
  let ιK := Module.Free.ChooseBasisIndex (ZMod p) K
  let bK : Module.Basis ιK (ZMod p) K := Module.Free.chooseBasis (ZMod p) K
  have hcb_ne : bK.repr (evalBitString P b) ≠ 0 := fun h0 ↦
    hPb (bK.repr.injective (by simpa using h0))
  obtain ⟨idx, hidx_ne⟩ : ∃ idx : ιK, bK.repr (evalBitString P b) idx ≠ 0 := by
    by_contra hall; push Not at hall; exact hcb_ne (Finsupp.ext hall)
  let P₀ : MvPolynomial (Fin n) (ZMod p) :=
    ∑ s ∈ P.support, MvPolynomial.monomial s (bK.repr (P.coeff s) idx)
  have hP₀_deg : P₀.totalDegree ≤ d := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
    exact (totalDegree_monomial_le _ _).trans
      (Finset.le_sup (f := fun t : Fin n →₀ ℕ ↦ t.sum fun _ e ↦ e) hs)
  let f₀ : BitString n → ZMod p := evalBitString P₀
  have hproj : ∀ x : BitString n, bK.repr (evalBitString P x) idx = f₀ x := fun x ↦ by
    have hP_eval : evalBitString P x =
        ∑ s ∈ P.support, P.coeff s * ∏ i : Fin n, bitVal K (x i) ^ s i := by
      change MvPolynomial.eval (bitPoint x) P = _
      rw [eval_eq']; rfl
    have hP₀_eval : evalBitString P₀ x =
        ∑ s ∈ P.support, bK.repr (P.coeff s) idx * ∏ i : Fin n, bitVal (ZMod p) (x i) ^ s i := by
      simp only [P₀, evalBitString_sum]
      refine sum_congr rfl fun s _ ↦ ?_
      change MvPolynomial.eval (bitPoint x) (MvPolynomial.monomial s _) = _
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; rfl
    change bK.repr (evalBitString P x) idx = evalBitString P₀ x
    have hsum_at : ∀ (t : Finset (Fin n →₀ ℕ)) (g : (Fin n →₀ ℕ) → (ιK →₀ ZMod p)),
        (∑ s ∈ t, g s) idx = ∑ s ∈ t, g s idx := fun t g ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a s ha _ => simp [sum_insert ha]
    rw [hP_eval, hP₀_eval, map_sum, hsum_at]
    refine sum_congr rfl fun s _ ↦ ?_
    have hprod_eq : (∏ i : Fin n, bitVal K (x i) ^ s i) =
        φ (∏ i : Fin n, bitVal (ZMod p) (x i) ^ s i) := by
      rw [map_prod]; refine prod_congr rfl fun i _ ↦ by
        rw [map_pow]; cases x i <;> simp [bitVal]
    rw [hprod_eq, mul_comm]
    change (bK.repr ((∏ i : Fin n, bitVal (ZMod p) (x i) ^ s i) • P.coeff s)) idx = _
    rw [map_smul, smul_apply, smul_eq_mul, mul_comm]
  have hf₀_deg : f₀ ∈ lowDegree (ZMod p) (Fin n) d := evalBitString_mem_lowDegree P₀ hP₀_deg
  have hf₀_van : ∀ a ∈ weightLayer n k, f₀ a = 0 := fun a ha ↦ by
    rw [← hproj a, hvan a ha, map_zero, zero_apply]
  have hf₀_b : f₀ b ≠ 0 := by rwa [← hproj b]
  let V : Submodule (ZMod p) (BitString n → ZMod p) :=
    { carrier := {g | g ∈ lowDegree (ZMod p) (Fin n) d ∧ ∀ a ∈ weightLayer n k, g a = 0}
      add_mem' := fun ha hb ↦ ⟨Submodule.add_mem _ ha.1 hb.1,
        fun a hk ↦ by simp [ha.2 a hk, hb.2 a hk]⟩
      zero_mem' := ⟨Submodule.zero_mem _, fun _ _ ↦ rfl⟩
      smul_mem' := fun r _ ha ↦ ⟨Submodule.smul_mem _ r ha.1,
        fun a hk ↦ by simp [ha.2 a hk]⟩ }
  have hexists_perm : ∀ b' ∈ weightLayer n M, ∃ σ : Equiv.Perm (Fin n), b' ∘ σ = b := by
    intro b' hb'
    let A : Finset (Fin n) := univ.filter (fun i ↦ b i = true)
    let A' : Finset (Fin n) := univ.filter (fun i ↦ b' i = true)
    have hcardA : #A = #A' := by
      have h1 : #A = M := mem_weightLayer.mp hb
      have h2 : #A' = M := mem_weightLayer.mp hb'
      omega
    have hcardAc : #(Aᶜ) = #(A'ᶜ) := by
      have h1 := card_add_card_compl A
      have h2 := card_add_card_compl A'
      omega
    let e1 : A ≃ A' := Fintype.equivOfCardEq (by simpa using hcardA)
    let e2 : (Aᶜ : Finset (Fin n)) ≃ (A'ᶜ : Finset (Fin n)) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcardAc])
    let σ : Equiv.Perm (Fin n) :=
      { toFun := fun i ↦ if hi : i ∈ A then (e1 ⟨i, hi⟩).val else (e2 ⟨i, mem_compl.mpr hi⟩).val
        invFun := fun j ↦ if hj : j ∈ A' then (e1.symm ⟨j, hj⟩).val
                          else (e2.symm ⟨j, mem_compl.mpr hj⟩).val
        left_inv := fun i ↦ by
          by_cases hi : i ∈ A
          · simp [hi, (e1 ⟨i, hi⟩).property]
          · have hnot : (e2 ⟨i, mem_compl.mpr hi⟩).val ∉ A' :=
              mem_compl.mp (e2 ⟨i, mem_compl.mpr hi⟩).property
            simp [hi, hnot]
        right_inv := fun j ↦ by
          by_cases hj : j ∈ A'
          · simp [hj, (e1.symm ⟨j, hj⟩).property]
          · have hnot : (e2.symm ⟨j, mem_compl.mpr hj⟩).val ∉ A :=
              mem_compl.mp (e2.symm ⟨j, mem_compl.mpr hj⟩).property
            simp [hj, hnot] }
    refine ⟨σ, ?_⟩
    ext i
    by_cases hi : i ∈ A
    · have hbi : b i = true := (mem_filter.mp hi).2
      have hb'i : b' (σ i) = true := by
        have hmem : σ i ∈ A' := by
          dsimp [σ]; simp only [hi, ↓reduceDIte]; exact (e1 ⟨i, hi⟩).property
        exact (mem_filter.mp hmem).2
      simp [hb'i, hbi]
    · have hbi : b i = false := by simpa [A] using hi
      have hb'i : b' (σ i) = false := by
        have := mem_compl.mp (e2 ⟨i, mem_compl.mpr hi⟩).property
        simpa [σ, hi, A'] using this
      simp [hb'i, hbi]
  have hV_nonvan : ∀ b' ∈ weightLayer n M, ∃ g : V, (g : BitString n → ZMod p) b' ≠ 0 := by
    intro b' hb'
    obtain ⟨σ, hσ⟩ := hexists_perm b' hb'
    rcases exists_multilinear_poly_of_mem_lowDegree hf₀_deg with ⟨Q₀, _, hQ₀d, hQ₀eq⟩
    let Qσ := MvPolynomial.rename σ Q₀
    have hQσ_deg : Qσ.totalDegree ≤ d := (totalDegree_rename_le σ Q₀).trans hQ₀d
    refine ⟨⟨evalBitString Qσ, evalBitString_mem_lowDegree Qσ hQσ_deg, fun a ha ↦ ?_⟩, ?_⟩
    · rw [evalBitString_rename, congr_fun hQ₀eq]
      exact hf₀_van (a ∘ σ) (mem_weightLayer.mpr
        ((weight_comp_equiv a σ).trans (mem_weightLayer.mp ha)))
    · change evalBitString Qσ b' ≠ 0
      rw [evalBitString_rename, hσ, congr_fun hQ₀eq b]
      exact hf₀_b
  have hcount_point : ∀ b' ∈ weightLayer n M,
      p * #(univ.filter (fun g : V ↦ (g : BitString n → ZMod p) b' ≠ 0)) =
        (p - 1) * Fintype.card V := by
    intro b' hb'
    let ev : V →ₗ[ZMod p] ZMod p :=
      { toFun := fun g ↦ g.val b'
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rcases hV_nonvan b' hb' with ⟨g₀, hg₀⟩
    have hsurj : Function.Surjective ev := fun r ↦
      ⟨(r * (g₀.val b')⁻¹) • g₀, by simp [ev, mul_assoc, inv_mul_cancel₀ hg₀]⟩
    let kerSet : Finset V := univ.filter (fun g : V ↦ ev g = 0)
    have hfiber_card : ∀ r : ZMod p, #(univ.filter (fun g : V ↦ ev g = r)) = #kerSet := by
      intro r
      rcases hsurj r with ⟨gr, hgr⟩
      refine card_bij (fun g _ ↦ g - gr)
        (fun g hg ↦ by simp [kerSet, map_sub, (mem_filter.mp hg).2, hgr])
        (fun g₁ _ g₂ _ h ↦ sub_left_injective h)
        (fun h hh ↦ ⟨h + gr, by simp [map_add, (mem_filter.mp hh).2, hgr], by simp⟩)
    have htotal : Fintype.card V = p * #kerSet := by
      have hpart : (univ : Finset V) = univ.biUnion (fun r : ZMod p ↦
          univ.filter (fun g : V ↦ ev g = r)) := by ext g; simp
      calc Fintype.card V = #(univ : Finset V) := rfl
        _ = ∑ r : ZMod p, #(univ.filter (fun g : V ↦ ev g = r)) := by
            conv_lhs => rw [hpart]
            exact card_biUnion fun r₁ _ r₂ _ hne ↦
              Finset.disjoint_left.mpr fun g h1 h2 ↦
                hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
        _ = ∑ _r : ZMod p, #kerSet := sum_congr rfl fun r _ ↦ hfiber_card r
        _ = p * #kerSet := by simp [ZMod.card p]
    have hnz : #(univ.filter (fun g : V ↦ ev g ≠ 0)) + #kerSet = Fintype.card V := by
      have h := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun g : V ↦ ev g ≠ 0)
      simpa [kerSet] using h
    have hnz_eq : #(univ.filter (fun g : V ↦ ev g ≠ 0)) = (p - 1) * #kerSet := by
      have hp1 : 1 ≤ p := hp.one_le
      have : p * #kerSet = (p - 1) * #kerSet + #kerSet := by
        cases p with
        | zero => omega
        | succ p' => simp [add_mul]
      omega
    calc p * #(univ.filter (fun g : V ↦ (g : BitString n → ZMod p) b' ≠ 0))
        = p * ((p - 1) * #kerSet) := by rw [← hnz_eq]; rfl
      _ = (p - 1) * (p * #kerSet) := by ring
      _ = (p - 1) * Fintype.card V := by rw [← htotal]
  have hdouble : p * ∑ g : V,
      #((weightLayer n M).filter (fun c ↦ (g : BitString n → ZMod p) c ≠ 0)) =
      (p - 1) * #(weightLayer n M) * Fintype.card V := by
    have hswap : ∑ g : V,
        #((weightLayer n M).filter (fun c ↦ (g : BitString n → ZMod p) c ≠ 0)) =
        ∑ c ∈ weightLayer n M,
          #(univ.filter (fun g : V ↦ (g : BitString n → ZMod p) c ≠ 0)) := by
      simp only [card_filter]
      exact sum_comm
    rw [hswap, mul_sum]
    calc ∑ c ∈ weightLayer n M,
          p * #(univ.filter (fun g : V ↦ (g : BitString n → ZMod p) c ≠ 0))
        = ∑ _c ∈ weightLayer n M, (p - 1) * Fintype.card V :=
          sum_congr rfl fun c hc ↦ hcount_point c hc
      _ = (p - 1) * #(weightLayer n M) * Fintype.card V := by
          rw [sum_const, smul_eq_mul]; ring
  obtain ⟨gStar, hgStar⟩ : ∃ g : V,
      (p - 1) * #(weightLayer n M) ≤
        p * #((weightLayer n M).filter (fun c ↦ (g : BitString n → ZMod p) c ≠ 0)) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ g : V,
        p * #((weightLayer n M).filter (fun c ↦ (g : BitString n → ZMod p) c ≠ 0)) <
        ∑ _g : V, (p - 1) * #(weightLayer n M) :=
      sum_lt_sum_of_nonempty univ_nonempty fun g _ ↦ hall g
    rw [← mul_sum, hdouble] at hlt
    simp only [sum_const, card_univ, smul_eq_mul] at hlt
    linarith
  rcases exists_multilinear_poly_of_mem_lowDegree gStar.property.1 with ⟨Q₀, _, hQ₀d, hQ₀eq⟩
  let Q : MvPolynomial (Fin n) K := MvPolynomial.map φ Q₀
  have hQdeg : Q.totalDegree ≤ d :=
    (Finset.sup_le fun s hs ↦
      Finset.le_sup (f := fun t : Fin n →₀ ℕ ↦ t.sum fun _ e ↦ e)
        (support_map_subset _ _ hs)).trans hQ₀d
  refine ⟨Q, hQdeg, fun a ha ↦ ?_, ?_⟩
  · rw [evalBitString_map, congr_fun hQ₀eq a, gStar.property.2 a ha, map_zero]
  · have hfilt_eq : #((weightLayer n M).filter (fun c ↦ evalBitString Q c ≠ 0)) =
        #((weightLayer n M).filter (fun c ↦ (gStar : BitString n → ZMod p) c ≠ 0)) := by
      congr 1; ext c
      simp only [Q, mem_filter, evalBitString_map, congr_fun hQ₀eq c, ne_eq,
        map_eq_zero_iff φ hφ_inj]
    rw [hfilt_eq]
    rw [card_weightLayer] at hgStar
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hcast : ((p - 1 : ℕ) : ℝ) * (n.choose M : ℝ) ≤
        (p : ℝ) * (#((weightLayer n M).filter
          (fun c ↦ (gStar : BitString n → ZMod p) c ≠ 0)) : ℝ) := by exact_mod_cast hgStar
    rw [Nat.cast_sub hp.one_le, Nat.cast_one] at hcast
    have h1p : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by field_simp
    rw [h1p, div_mul_eq_mul_div, div_le_iff₀ hp_pos]
    linarith

/-- Standard `ℕ`-valued Boolean inner product `⟨u, v⟩ = #{j | u j = true ∧ v j = true}`. -/
@[expose]
def boolInner {n : ℕ} (u v : BitString n) : ℕ :=
  #(univ.filter (fun j : Fin n ↦ u j = true ∧ v j = true))

theorem boolInner_comm {n : ℕ} (u v : BitString n) : boolInner u v = boolInner v u := by
  simp only [boolInner, and_comm]

theorem boolInner_self {n : ℕ} (u : BitString n) : boolInner u u = weight u := by
  simp [boolInner, weight]

/-- **Hegedűs's balancing-set theorem for Galvin's problem** (Hegedűs 2009): let `p` be any prime,
`n = 4 * p`, and `u₁, …, uₘ ∈ weightLayer n (2 * p)`. If for every `v ∈ weightLayer n (2 * p)`
there exists `i : Fin m` with `boolInner (u i) v = p`, then `p ≤ m`. -/
theorem hegedus_galvin_balancing {p m : ℕ} (hp : p.Prime)
    {u : Fin m → BitString (4 * p)}
    (hu : ∀ i : Fin m, u i ∈ weightLayer (4 * p) (2 * p))
    (hbal : ∀ v ∈ weightLayer (4 * p) (2 * p), ∃ i : Fin m, boolInner (u i) v = p) :
    p ≤ m := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  by_contra hlt
  push Not at hlt
  let linPoly : Fin m → MvPolynomial (Fin (4 * p)) (ZMod p) := fun i ↦
    ∑ j ∈ univ.filter (fun j : Fin (4 * p) ↦ u i j = true), X j
  let P : MvPolynomial (Fin (4 * p)) (ZMod p) := ∏ i : Fin m, linPoly i
  have hlin_eval : ∀ (i : Fin m) (v : BitString (4 * p)),
      evalBitString (linPoly i) v = ((boolInner (u i) v : ℕ) : ZMod p) := by
    intro i v
    simp only [linPoly, evalBitString_sum, evalBitString_X, boolInner]
    have hfilt : (univ.filter (fun j : Fin (4 * p) ↦ u i j = true)).filter
        (fun j ↦ v j = true) =
        univ.filter (fun j : Fin (4 * p) ↦ u i j = true ∧ v j = true) := by
      ext j; simp
    rw [← hfilt, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    cases v j <;> simp [bitVal]
  have hP_deg : P.totalDegree ≤ m := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i : Fin m, (linPoly i).totalDegree
        ≤ ∑ _i : Fin m, 1 := sum_le_sum fun i _ ↦
          (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ totalDegree_X_le j)
      _ = m := by simp
  have hP_van : ∀ v ∈ weightLayer (4 * p) (2 * p), evalBitString P v = 0 := by
    intro v hv
    rcases hbal v hv with ⟨i, hi⟩
    rw [evalBitString_prod]
    refine prod_eq_zero (mem_univ i) ?_
    rw [hlin_eval, hi, CharP.cast_eq_zero]
  have hcount_inter : ∀ (w : BitString (4 * p)), w ∈ weightLayer (4 * p) (2 * p) →
      ∀ r : ℕ, r ≤ 2 * p → p ≤ r →
      #((weightLayer (4 * p) (3 * p)).filter (fun b ↦ boolInner w b = r)) =
        (2 * p).choose r * (2 * p).choose (3 * p - r) := by
    intro w hw r hr1 hr2
    let A : Finset (Fin (4 * p)) := univ.filter (fun j ↦ w j = true)
    have hA : #A = 2 * p := mem_weightLayer.mp hw
    have hAc : #(Aᶜ) = 2 * p := by
      have := card_add_card_compl A
      rw [Fintype.card_fin] at this
      omega
    let tgt := A.powersetCard r ×ˢ (Aᶜ).powersetCard (3 * p - r)
    have hcard_tgt : #tgt = (2 * p).choose r * (2 * p).choose (3 * p - r) := by
      simp [tgt, card_product, card_powersetCard, hA, hAc]
    rw [← hcard_tgt]
    refine card_bij
      (fun b _ ↦ (A.filter (fun j ↦ b j = true), (Aᶜ).filter (fun j ↦ b j = true)))
      (fun b hb ↦ ?_) (fun b₁ _ b₂ _ h ↦ ?_) (fun ⟨S₁, S₂⟩ hS ↦ ?_)
    · simp only [mem_filter, mem_weightLayer] at hb
      rcases hb with ⟨hwb, hrb⟩
      have hS1 : #(A.filter (fun j ↦ b j = true)) = r := by
        have heq : A.filter (fun j ↦ b j = true) =
            univ.filter (fun j ↦ w j = true ∧ b j = true) := by ext j; simp [A]
        rwa [heq]
      have hsum : #(A.filter (fun j ↦ b j = true)) +
          #((Aᶜ).filter (fun j ↦ b j = true)) = 3 * p := by
        rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right)]
        have hun : A.filter (fun j ↦ b j = true) ∪ (Aᶜ).filter (fun j ↦ b j = true) =
            univ.filter (fun j ↦ b j = true) := by
          ext j; by_cases hj : j ∈ A <;> simp [hj]
        rw [hun]; exact hwb
      simp only [tgt, mem_product, mem_powersetCard, filter_subset, true_and, hS1]
      omega
    · rw [Prod.mk.injEq] at h
      ext j
      by_cases hj : j ∈ A
      · have h12 := Finset.ext_iff.mp h.1 j
        simp only [mem_filter, hj, true_and] at h12
        exact Bool.eq_iff_iff.mpr h12
      · have h12 := Finset.ext_iff.mp h.2 j
        simp only [mem_filter, mem_compl, hj, not_false_eq_true, true_and] at h12
        exact Bool.eq_iff_iff.mpr h12
    · simp only [tgt, mem_product, mem_powersetCard] at hS
      rcases hS with ⟨⟨hS₁A, hc₁⟩, ⟨hS₂Ac, hc₂⟩⟩
      have hdisj : Disjoint S₁ S₂ := Disjoint.mono hS₁A hS₂Ac disjoint_compl_right
      let b : BitString (4 * p) := fun j ↦ decide (j ∈ S₁ ∪ S₂)
      have hA_b : A.filter (fun j ↦ b j = true) = S₁ := by
        ext j; simp only [b, mem_filter, mem_union, decide_eq_true_eq]
        refine ⟨fun ⟨hjA, hj12⟩ ↦ hj12.resolve_right fun hj2 ↦ (mem_compl.mp (hS₂Ac hj2)) hjA,
          fun hj1 ↦ ⟨hS₁A hj1, Or.inl hj1⟩⟩
      have hAc_b : (Aᶜ).filter (fun j ↦ b j = true) = S₂ := by
        ext j; simp only [b, mem_filter, mem_compl, mem_union, decide_eq_true_eq]
        refine ⟨fun ⟨hjAc, hj12⟩ ↦ hj12.resolve_left fun hj1 ↦ hjAc (hS₁A hj1),
          fun hj2 ↦ ⟨mem_compl.mp (hS₂Ac hj2), Or.inr hj2⟩⟩
      refine ⟨b, mem_filter.mpr ⟨mem_weightLayer.mpr ?_, ?_⟩, Prod.ext hA_b hAc_b⟩
      · have hwb : weight b = #(S₁ ∪ S₂) := by
          have heq : univ.filter (fun j ↦ b j = true) = S₁ ∪ S₂ := by
            ext j; simp [b]
          exact congr_arg Finset.card heq
        rw [hwb, card_union_of_disjoint hdisj, hc₁, hc₂]; omega
      · have heq : univ.filter (fun j ↦ w j = true ∧ b j = true) =
            A.filter (fun j ↦ b j = true) := by ext j; simp [A]
        rw [boolInner, heq, hA_b, hc₁]
  have hbad_i : ∀ i : Fin m,
      #((weightLayer (4 * p) (3 * p)).filter (fun b ↦ evalBitString (linPoly i) b = 0)) =
        2 * (2 * p).choose p := by
    intro i
    have hset : (weightLayer (4 * p) (3 * p)).filter (fun b ↦ evalBitString (linPoly i) b = 0) =
        (weightLayer (4 * p) (3 * p)).filter (fun b ↦ boolInner (u i) b = p) ∪
        (weightLayer (4 * p) (3 * p)).filter (fun b ↦ boolInner (u i) b = 2 * p) := by
      ext b
      simp only [mem_union, mem_filter, hlin_eval, ZMod.natCast_eq_zero_iff]
      constructor
      · rintro ⟨hb, hdvd⟩
        have hub : boolInner (u i) b ≤ 2 * p := by
          refine (card_le_card (t := univ.filter (fun j ↦ u i j = true))
            fun j hj ↦ mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hj).2.1⟩).trans
            (mem_weightLayer.mp (hu i)).le
        have hlb : p ≤ boolInner (u i) b := by
          have hun := card_union_add_card_inter
            (univ.filter (fun j : Fin (4 * p) ↦ u i j = true))
            (univ.filter (fun j : Fin (4 * p) ↦ b j = true))
          have h1 : #(univ.filter (fun j : Fin (4 * p) ↦ u i j = true)) = 2 * p :=
            mem_weightLayer.mp (hu i)
          have h2 : #(univ.filter (fun j : Fin (4 * p) ↦ b j = true)) = 3 * p :=
            mem_weightLayer.mp hb
          have h3 : #(univ.filter (fun j : Fin (4 * p) ↦ u i j = true) ∪
              univ.filter (fun j : Fin (4 * p) ↦ b j = true)) ≤ 4 * p :=
            (card_le_univ _).trans (by simp)
          have hint : (univ.filter (fun j : Fin (4 * p) ↦ u i j = true) ∩
              univ.filter (fun j : Fin (4 * p) ↦ b j = true)) =
              univ.filter (fun j : Fin (4 * p) ↦ u i j = true ∧ b j = true) := by
            ext j; simp
          rw [h1, h2, hint] at hun
          change _ + boolInner (u i) b = _ at hun
          omega
        rcases hdvd with ⟨t, ht⟩
        have ht12 : t = 1 ∨ t = 2 := by
          have : 1 ≤ t := by nlinarith
          have : t ≤ 2 := by nlinarith
          omega
        rcases ht12 with rfl | rfl
        · exact Or.inl ⟨hb, by simpa using ht⟩
        · exact Or.inr ⟨hb, by rw [ht]; ring⟩
      · rintro (⟨hb, h1⟩ | ⟨hb, h2⟩)
        · exact ⟨hb, by rw [h1]⟩
        · exact ⟨hb, by rw [h2]; exact ⟨2, by ring⟩⟩
    have hdisj : Disjoint
        ((weightLayer (4 * p) (3 * p)).filter (fun b ↦ boolInner (u i) b = p))
        ((weightLayer (4 * p) (3 * p)).filter (fun b ↦ boolInner (u i) b = 2 * p)) := by
      rw [disjoint_left]
      intro b h1 h2
      have e1 := (mem_filter.mp h1).2
      have e2 := (mem_filter.mp h2).2
      have := hp.pos
      omega
    rw [hset, card_union_of_disjoint hdisj,
      hcount_inter (u i) (hu i) p (by omega) le_rfl,
      hcount_inter (u i) (hu i) (2 * p) le_rfl (by omega),
      show 3 * p - p = 2 * p by omega, show 3 * p - 2 * p = p by omega]
    simp [Nat.choose_self, two_mul]
  have hchoose_ratio : 2 ^ p * (2 * p).choose p ≤ (4 * p).choose p := by
    have hstep : ∀ j ≤ p, 2 ^ j * (2 * p).choose j ≤ (4 * p).choose j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
          intro hjp
          have h1 := Nat.choose_succ_right_eq (2 * p) j
          have h2 := Nat.choose_succ_right_eq (4 * p) j
          have hih := ih (by omega)
          have h1' : (2 * p).choose (j + 1) * (j + 1) = (2 * p).choose j * (2 * p - j) := by
            simpa using h1
          have h2' : (4 * p).choose (j + 1) * (j + 1) = (4 * p).choose j * (4 * p - j) := by
            simpa using h2
          have hfactor : 2 * (2 * p - j) ≤ 4 * p - j := by omega
          have hmul : 2 ^ (j + 1) * (2 * p).choose (j + 1) * (j + 1) ≤
              (4 * p).choose (j + 1) * (j + 1) := by
            calc 2 ^ (j + 1) * (2 * p).choose (j + 1) * (j + 1)
                = 2 ^ j * ((2 * p).choose (j + 1) * (j + 1)) * 2 := by rw [pow_succ]; ring
              _ = 2 ^ j * (2 * p).choose j * (2 * (2 * p - j)) := by rw [h1']; ring
              _ ≤ (4 * p).choose j * (4 * p - j) := Nat.mul_le_mul hih hfactor
              _ = (4 * p).choose (j + 1) * (j + 1) := h2'.symm
          exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos j)
    exact hstep p le_rfl
  have h2m_lt : 2 * m < 2 ^ p := by
    have h2p : ∀ k ≥ 2, 2 * k ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
          rw [pow_succ]
          have : 2 ≤ 2 ^ k := le_trans (by omega) ih
          omega
    have := h2p p hp.two_le
    omega
  have hch_pos : 0 < (2 * p).choose p := Nat.choose_pos (by omega)
  have hbad_lt : #((weightLayer (4 * p) (3 * p)).filter (fun b ↦ evalBitString P b = 0)) <
      #(weightLayer (4 * p) (3 * p)) := by
    have hsub : (weightLayer (4 * p) (3 * p)).filter (fun b ↦ evalBitString P b = 0) ⊆
        univ.biUnion (fun i : Fin m ↦
          (weightLayer (4 * p) (3 * p)).filter (fun b ↦ evalBitString (linPoly i) b = 0)) := by
      intro b hb
      rcases mem_filter.mp hb with ⟨hbL, hP0⟩
      rw [show P = ∏ i : Fin m, linPoly i from rfl, evalBitString_prod, prod_eq_zero_iff] at hP0
      obtain ⟨i, _, hi0⟩ := hP0
      exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨hbL, hi0⟩⟩
    calc #((weightLayer (4 * p) (3 * p)).filter (fun b ↦ evalBitString P b = 0))
        ≤ ∑ i : Fin m, #((weightLayer (4 * p) (3 * p)).filter
            (fun b ↦ evalBitString (linPoly i) b = 0)) :=
          (card_le_card hsub).trans card_biUnion_le
      _ = m * (2 * (2 * p).choose p) := by simp [hbad_i]
      _ = (2 * m) * (2 * p).choose p := by ring
      _ < 2 ^ p * (2 * p).choose p := Nat.mul_lt_mul_of_pos_right h2m_lt hch_pos
      _ ≤ (4 * p).choose p := hchoose_ratio
      _ = (4 * p).choose (3 * p) := by
          rw [← Nat.choose_symm (show p ≤ 4 * p by omega), show 4 * p - p = 3 * p by omega]
      _ = #(weightLayer (4 * p) (3 * p)) := (card_weightLayer (4 * p) (3 * p)).symm
  obtain ⟨b, hb3, hPb_ne⟩ : ∃ b ∈ weightLayer (4 * p) (3 * p), evalBitString P b ≠ 0 := by
    have hne : (weightLayer (4 * p) (3 * p) \
        (weightLayer (4 * p) (3 * p)).filter (fun b ↦ evalBitString P b = 0)).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset (filter_subset _ _)]
      exact Nat.sub_pos_of_lt hbad_lt
    rcases hne with ⟨b, hb⟩
    simp only [mem_sdiff, mem_filter, not_and] at hb
    exact ⟨b, hb.1, hb.2 hb.1⟩
  have hheg := hegedus_lemma (K := ZMod p) hp (q := p) (ℓ := 1) (k := 2 * p) (by simp)
    (by omega) hP_van ((show 3 * p = 2 * p + p by omega) ▸ hb3) hPb_ne
  omega
-- Non-vacuity check: Hegedűs's lemma is sharp for Lucas's separator on `{0, 1}^6` at `p = q = 2`.
private example : ∃ Q : MvPolynomial (Fin 6) (ZMod 2),
    Q.totalDegree = 2 ∧
    (∀ a ∈ weightLayer 6 2, evalBitString Q a = 0) ∧
    (∀ b ∈ weightLayer 6 4, evalBitString Q b ≠ 0) := by
  obtain ⟨Q, _, _, hdeg, hvan, hnz⟩ :=
    exists_lucas_layer_separator (n := 6) (i := 2) (q := 2) Nat.prime_two (by omega) (by omega)
  have hval : padicValNat 2 2 = 1 := by
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    simp [padicValNat]
  exact ⟨Q, by simpa [hval] using hdeg, hvan, hnz⟩

end Hegedus

end BooleanCube

end PaperLib

