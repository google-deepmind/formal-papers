module

public import TauCeti.RingTheory.DeltaRing.Basic
public import PaperLib.RepresentationTheory.RepresentationRing.PreLambdaRing
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Polynomial.Dickson
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.Symmetric

/-!
# $\Lambda$-Rings, Wilkerson $\delta$-Ring Bridge, Toric & Chebyshev $\Lambda$-Rings, and Perfection

This module develops foundational ring-theoretic infrastructure on top of
`PaperLib.RepresentationTheory.RepresentationRing.PreLambdaRing` and
`TauCeti.RingTheory.DeltaRing.Basic`:

1. **Pre-$\lambda$-ring Frobenius congruence, Wilkerson $\delta$-ring bridge, and torsion-free
   uniqueness**:
   - In any `PreLambdaRing R` and for every prime $p$, `PaperLib.LambdaRing.dvd_adamsOp_sub_pow`
     proves the unconditional Frobenius congruence $p \mid \psi^p(x) - x^p$ for all $x \in R$ via
     Newton's identities and Freshman's dream on the symmetric polynomial ring over $\mathbb{Z}$.
   - On any $p$-torsion-free Adams $\lambda$-ring $R$ (`IsRegular (p : R)`),
     `PaperLib.DeltaRing.ofAdamsLambdaRing` constructs the unique `TauCeti.DeltaRing p R` whose
     Frobenius lift is `PreLambdaRing.adamsRingHom` at $p$, with uniqueness
     `PaperLib.DeltaRing.eq_ofAdamsLambdaRing`.
   - Over any commutative ring $R$ in which every positive integer $n \ge 1$ is regular
     (`∀ n : ℕ, 1 ≤ n → IsSMulRegular R (n : R)`), `PaperLib.LambdaRing.eq_of_adamsOp_eq` shows
     that a `PreLambdaRing` structure is uniquely determined by its Adams operations $\psi^n$
     ($n \ge 1$) via Newton's recurrence, with specializations
     `PaperLib.LambdaRing.eq_of_adamsOp_eq_of_isAddTorsionFree`,
     `PaperLib.LambdaRing.eq_of_adamsOp_eq_of_noZeroSMulDivisors`, and
     `PaperLib.LambdaRing.eq_of_adamsOp_eq_of_algebra_rat`.
2. **Functorial transport, fixed subrings, and toric $\Lambda$-rings**:
   - `PaperLib.LambdaRing.transport` and `PaperLib.LambdaRing.transportIsAdamsLambdaRing` transport
     `PreLambdaRing` and `IsAdamsLambdaRing` structures along ring equivalences;
     `PaperLib.LambdaRing.subringPreLambdaRing` and `PaperLib.LambdaRing.subringIsAdamsLambdaRing`
     restrict them to $\lambda$-stable subrings.
   - For any commutative additive monoid $M$, `PaperLib.LambdaRing.toricPreLambdaRing` equips
     `AddMonoidAlgebra ℤ M` with the canonical toric $\Lambda$-structure sending
     $\mathrm{single}\ a\ 1 \mapsto 1 + (\mathrm{single}\ a\ 1)\,t$ in $R[[t]]^\times$,
     upgrading to `PaperLib.LambdaRing.toricIsAdamsLambdaRing` with
     $\psi^m(\mathrm{single}\ a\ c) = \mathrm{single}\ (m \cdot a)\ c$.
   - Specializations to `ℤ` (`PaperLib.LambdaRing.intPreLambdaRing`,
     `PaperLib.LambdaRing.intIsAdamsLambdaRing`), `Polynomial ℤ`
     (`PaperLib.LambdaRing.toricPolynomialPreLambdaRing`,
     `PaperLib.LambdaRing.toricPolynomialIsAdamsLambdaRing`), and `LaurentPolynomial ℤ`
     (`PaperLib.LambdaRing.toricLaurentPreLambdaRing`,
     `PaperLib.LambdaRing.toricLaurentIsAdamsLambdaRing`).
3. **Chebyshev $\Lambda$-ring**:
   - The $C_2$-involution `LaurentPolynomial.invert` ($T_n \mapsto T_{-n}$) on
     `LaurentPolynomial ℤ` preserves all toric $\lambda^n$ and commutes with every $\psi^m$,
     equipping its fixed subring `PaperLib.LambdaRing.laurentInvFixed` with `PreLambdaRing` and
     `IsAdamsLambdaRing`.
   - The explicit ring isomorphism `PaperLib.LambdaRing.chebyshevFixedEquiv : Polynomial ℤ ≃+*
     laurentInvFixed` sending $X \mapsto T_1 + T_{-1}$ transports the fixed-subring $\Lambda$-ring
     structure to `PaperLib.LambdaRing.chebyshevPreLambdaRing` and
     `PaperLib.LambdaRing.chebyshevIsAdamsLambdaRing` on `Polynomial ℤ`, satisfying
     `PaperLib.LambdaRing.chebyshev_adamsOp_X` ($\psi^m(X) = D_m(X, 1)$ via
     `Polynomial.dickson_one_one_eval_add_inv`).
   - Over any commutative ring $R$ with `Invertible (2 : R)`,
     `PaperLib.LambdaRing.dickson_one_one_eval_two_mul` relates $D_m(2 z, 1) = 2 T_m(z)$ to
     Mathlib's `Polynomial.Chebyshev.T`.
4. **Perfect and perfectly covered $\Lambda$-rings**:
   - `PaperLib.LambdaRing.IsPerfectLambdaRing` (every $\psi^m$, $m \ge 1$, is bijective) and
     `PaperLib.LambdaRing.IsPerfectlyCoveredLambdaRing` (every $\psi^m$, $m \ge 1$, is
     `RingHom.FaithfullyFlat`), with `PaperLib.LambdaRing.IsPerfectLambdaRing.isPerfectlyCovered`.
   - Nontrivial witnesses: $\mathbb{Z}$ and the toric $\Lambda$-ring `AddMonoidAlgebra ℤ ℚ` are
     perfect (`PaperLib.LambdaRing.isPerfectLambdaRing_int`,
     `PaperLib.LambdaRing.isPerfectLambdaRing_toric_rat`), whereas the toric $\Lambda$-ring on
     `Polynomial ℤ` is not perfect (`PaperLib.LambdaRing.not_isPerfectLambdaRing_toricPolynomial`).

## Main declarations

- `PaperLib.LambdaRing.dvd_adamsOp_sub_pow`, `PaperLib.DeltaRing.ofAdamsLambdaRing`,
  `PaperLib.DeltaRing.frobenius_ofAdamsLambdaRing`, `PaperLib.DeltaRing.eq_ofAdamsLambdaRing`
- `PaperLib.LambdaRing.eq_of_adamsOp_eq`,
  `PaperLib.LambdaRing.eq_of_adamsOp_eq_of_isAddTorsionFree`,
  `PaperLib.LambdaRing.eq_of_adamsOp_eq_of_noZeroSMulDivisors`,
  `PaperLib.LambdaRing.eq_of_adamsOp_eq_of_algebra_rat`, `PaperLib.LambdaRing.transport`,
  `PaperLib.LambdaRing.transportIsAdamsLambdaRing`, `PaperLib.LambdaRing.subringPreLambdaRing`,
  `PaperLib.LambdaRing.subringIsAdamsLambdaRing`
- `PaperLib.LambdaRing.toricPreLambdaRing`, `PaperLib.LambdaRing.toricIsAdamsLambdaRing`,
  `PaperLib.LambdaRing.toric_adamsOp_single`, `PaperLib.LambdaRing.toric_adamsRingHom_single`,
  `PaperLib.LambdaRing.intPreLambdaRing`, `PaperLib.LambdaRing.intIsAdamsLambdaRing`,
  `PaperLib.LambdaRing.toricPolynomialPreLambdaRing`,
  `PaperLib.LambdaRing.toricPolynomialIsAdamsLambdaRing`,
  `PaperLib.LambdaRing.toricLaurentPreLambdaRing`,
  `PaperLib.LambdaRing.toricLaurentIsAdamsLambdaRing`
- `PaperLib.LambdaRing.laurentInvFixed`, `PaperLib.LambdaRing.chebyshevFixedEquiv`,
  `PaperLib.LambdaRing.chebyshevPreLambdaRing`, `PaperLib.LambdaRing.chebyshevIsAdamsLambdaRing`,
  `PaperLib.LambdaRing.chebyshev_adamsOp_X`, `PaperLib.LambdaRing.dickson_one_one_eval_two_mul`
- `PaperLib.LambdaRing.IsPerfectLambdaRing`, `PaperLib.LambdaRing.IsPerfectlyCoveredLambdaRing`,
  `PaperLib.LambdaRing.IsPerfectLambdaRing.isPerfectlyCovered`,
  `PaperLib.LambdaRing.isPerfectLambdaRing_transport`,
  `PaperLib.LambdaRing.isPerfectLambdaRing_int`,
  `PaperLib.LambdaRing.isPerfectLambdaRing_toric_rat`,
  `PaperLib.LambdaRing.not_isPerfectLambdaRing_toricPolynomial`

## References

- D. Knutson, *$\lambda$-Rings and the Representation Theory of the Symmetric Group*, Lecture Notes
  in Mathematics 308, Springer-Verlag, 1973. DOI: `10.1007/bfb0069217`.
- C. Wilkerson, *Lambda-rings, binomial domains, and vector bundles over $\mathbb{C}P(\infty)$*,
  Communications in Algebra 10 (1982), no. 3, 311–328. DOI: `10.1080/00927878208822717`.
- C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in Mathematics
  145, AMS, 2013. ISBN: `978-0-8218-9132-2`.
-/

public section

namespace PaperLib

/-! ### Unconditional Pre-$\lambda$-Ring Frobenius Congruence -/

namespace LambdaRing

section FrobeniusCongruence

private noncomputable def evalLambdaSym (N : ℕ) {R : Type*} [CommRing R] [PreLambdaRing R]
    (x : R) : MvPolynomial.symmetricSubalgebra (Fin N) ℤ →+* R :=
  (MvPolynomial.eval₂Hom (Int.castRingHom R) fun i : Fin N ↦
    PreLambdaRing.lambda (i.val + 1) x).comp
    (MvPolynomial.esymmAlgEquiv (Fin N) ℤ (Fintype.card_fin N)).symm.toAlgHom.toRingHom

private lemma evalLambdaSym_esymm (N : ℕ) {R : Type*} [CommRing R] [PreLambdaRing R]
    (x : R) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    evalLambdaSym N x
        ⟨MvPolynomial.esymm (Fin N) ℤ k, MvPolynomial.esymm_isSymmetric (Fin N) ℤ k⟩ =
      PreLambdaRing.lambda k x := by
  let i : Fin N := ⟨k - 1, by omega⟩
  have hi : i.val + 1 = k := by dsimp [i]; omega
  have heq :
      (⟨MvPolynomial.esymm (Fin N) ℤ k, MvPolynomial.esymm_isSymmetric (Fin N) ℤ k⟩ :
        MvPolynomial.symmetricSubalgebra (Fin N) ℤ) =
      ⟨MvPolynomial.esymm (Fin N) ℤ (i.val + 1),
        MvPolynomial.esymm_isSymmetric (Fin N) ℤ (i.val + 1)⟩ := by
    ext; rw [hi]
  rw [heq, evalLambdaSym, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AlgEquiv.coe_toAlgHom, MvPolynomial.esymmAlgEquiv_symm_apply, MvPolynomial.eval₂Hom_X', hi]

private lemma psum_isSymmetric (N k : ℕ) :
    MvPolynomial.IsSymmetric (MvPolynomial.psum (Fin N) ℤ k) := by
  intro σ
  simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.rename_X]
  exact Equiv.sum_comp σ (fun i : Fin N ↦ (MvPolynomial.X i : MvPolynomial (Fin N) ℤ) ^ k)

private lemma evalLambdaSym_psum (N : ℕ) {R : Type*} [CommRing R] [PreLambdaRing R]
    (x : R) : ∀ {r : ℕ}, 1 ≤ r → r ≤ N →
    evalLambdaSym N x ⟨MvPolynomial.psum (Fin N) ℤ r, psum_isSymmetric N r⟩ =
      PreLambdaRing.adamsOp r x := by
  intro r hr1 hrN
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    have hps := MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℤ r hr1
    have hsub_eq :
        (⟨MvPolynomial.psum (Fin N) ℤ r, psum_isSymmetric N r⟩ :
          MvPolynomial.symmetricSubalgebra (Fin N) ℤ) =
        (-1 : MvPolynomial.symmetricSubalgebra (Fin N) ℤ) ^ (r + 1) * (r : _) *
          ⟨MvPolynomial.esymm (Fin N) ℤ r, MvPolynomial.esymm_isSymmetric (Fin N) ℤ r⟩ -
        ∑ a ∈ (Finset.antidiagonal r).filter (fun a ↦ a.1 ∈ Set.Ioo 0 r),
          (-1 : MvPolynomial.symmetricSubalgebra (Fin N) ℤ) ^ a.1 *
            ⟨MvPolynomial.esymm (Fin N) ℤ a.1, MvPolynomial.esymm_isSymmetric (Fin N) ℤ a.1⟩ *
            ⟨MvPolynomial.psum (Fin N) ℤ a.2, psum_isSymmetric N a.2⟩ := by
      apply Subtype.ext
      change MvPolynomial.psum (Fin N) ℤ r =
        ((MvPolynomial.symmetricSubalgebra (Fin N) ℤ).val)
          ((-1 : MvPolynomial.symmetricSubalgebra (Fin N) ℤ) ^ (r + 1) * (r : _) *
            ⟨MvPolynomial.esymm (Fin N) ℤ r, MvPolynomial.esymm_isSymmetric (Fin N) ℤ r⟩ -
          ∑ a ∈ (Finset.antidiagonal r).filter (fun a ↦ a.1 ∈ Set.Ioo 0 r),
            (-1 : MvPolynomial.symmetricSubalgebra (Fin N) ℤ) ^ a.1 *
              ⟨MvPolynomial.esymm (Fin N) ℤ a.1, MvPolynomial.esymm_isSymmetric (Fin N) ℤ a.1⟩ *
              ⟨MvPolynomial.psum (Fin N) ℤ a.2, psum_isSymmetric N a.2⟩)
      simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum]
      exact hps
    rw [hsub_eq, map_sub, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast,
      evalLambdaSym_esymm N x hr1 hrN, map_sum]
    have hsign : (-1 : R) ^ (r + 1) = (-1 : R) ^ (r - 1) := by
      rw [show r + 1 = (r - 1) + 2 by omega, pow_add]
      ring
    have hsum :
        ∑ a ∈ (Finset.antidiagonal r).filter (fun a ↦ a.1 ∈ Set.Ioo 0 r),
          evalLambdaSym N x
            ((-1 : MvPolynomial.symmetricSubalgebra (Fin N) ℤ) ^ a.1 *
              ⟨MvPolynomial.esymm (Fin N) ℤ a.1, MvPolynomial.esymm_isSymmetric (Fin N) ℤ a.1⟩ *
              ⟨MvPolynomial.psum (Fin N) ℤ a.2, psum_isSymmetric N a.2⟩) =
        ∑ i ∈ Finset.Ico 1 r,
          (-1 : R) ^ i * PreLambdaRing.lambda i x * PreLambdaRing.adamsOp (r - i) x := by
      refine Finset.sum_nbij' (fun a ↦ a.1) (fun i ↦ (i, r - i)) ?_ ?_ ?_ ?_ ?_
      · intro a ha
        have hIoo := (Finset.mem_filter.mp ha).2
        rw [Finset.mem_Ico]
        exact ⟨hIoo.1, hIoo.2⟩
      · intro i hi
        have hi' := Finset.mem_Ico.mp hi
        simp only [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo]
        exact ⟨by omega, ⟨hi'.1, hi'.2⟩⟩
      · intro a ha
        have had := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
        ext <;> omega
      · intro _ _
        rfl
      · intro a ha
        have had := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
        have hIoo := (Finset.mem_filter.mp ha).2
        have ha2_eq : a.2 = r - a.1 := by omega
        have ha2_lt : a.2 < r := by
          have : 0 < a.1 := hIoo.1
          omega
        have ha2_pos : 1 ≤ a.2 := by
          have : a.1 < r := hIoo.2
          omega
        simp only [map_mul, map_pow, map_neg, map_one]
        rw [evalLambdaSym_esymm N x hIoo.1 (le_trans hIoo.2.le hrN),
          ih a.2 ha2_lt ha2_pos (le_trans ha2_lt.le hrN), ha2_eq]
    rw [hsign, hsum, PreLambdaRing.adamsOp_eq_of_pos hr1 x]

private lemma esymm_one_eq_sum {R : Type*} [CommSemiring R] (N : ℕ) :
    MvPolynomial.esymm (Fin N) R 1 = ∑ i : Fin N, MvPolynomial.X i := by
  simp only [MvPolynomial.esymm, Finset.powersetCard_one, Finset.sum_map,
    Function.Embedding.coeFn_mk, Finset.prod_singleton]

/-- **Universal pre-$\lambda$-ring Frobenius congruence**: in any pre-$\lambda$-ring $R$ and for
every prime $p$, $p \mid \psi^p(x) - x^p$ for all $x \in R$. -/
theorem dvd_adamsOp_sub_pow (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [PreLambdaRing R]
    (x : R) :
    (p : R) ∣ PreLambdaRing.adamsOp p x - x ^ p := by
  have hp : p.Prime := Fact.out
  let f : MvPolynomial (Fin p) ℤ :=
    MvPolynomial.psum (Fin p) ℤ p - MvPolynomial.esymm (Fin p) ℤ 1 ^ p
  have hf_sym : MvPolynomial.IsSymmetric f := by
    intro σ
    rw [map_sub, psum_isSymmetric p p σ, map_pow, MvPolynomial.esymm_isSymmetric (Fin p) ℤ 1 σ]
  have hf_mod : MvPolynomial.map (Int.castRingHom (ZMod p)) f = 0 := by
    rw [map_sub, map_pow, MvPolynomial.map_esymm, esymm_one_eq_sum]
    have hps_map :
        MvPolynomial.map (Int.castRingHom (ZMod p)) (MvPolynomial.psum (Fin p) ℤ p) =
          ∑ i : Fin p, (MvPolynomial.X i : MvPolynomial (Fin p) (ZMod p)) ^ p := by
      simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.map_X]
    have hsum_pow : ∀ s : Finset (Fin p),
        (∑ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin p) (ZMod p))) ^ p =
          ∑ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin p) (ZMod p)) ^ p := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [zero_pow hp.ne_zero]
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, add_pow_char _ _ p, ih]
    rw [hps_map, hsum_pow, sub_self]
  have hdvd : ∀ d : Fin p →₀ ℕ, (p : ℤ) ∣ f.coeff d := fun d ↦ by
    have hc := congrArg (fun g : MvPolynomial (Fin p) (ZMod p) ↦ g.coeff d) hf_mod
    rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] at hc
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (f.coeff d) p).mp hc
  let q : MvPolynomial (Fin p) ℤ :=
    ∑ d ∈ f.support, MvPolynomial.monomial d (f.coeff d / p)
  have hfq : f = (p : MvPolynomial (Fin p) ℤ) * q := by
    apply MvPolynomial.ext
    intro d
    rw [← MvPolynomial.C_eq_natCast, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq, MvPolynomial.mem_support_iff]
    split_ifs with h
    · exact (Int.mul_ediv_cancel' (hdvd d)).symm
    · rw [not_not] at h
      rw [h, mul_zero]
  have hp0 : (p : MvPolynomial (Fin p) ℤ) ≠ 0 := by
    intro hpz
    have hc := congrArg (fun g : MvPolynomial (Fin p) ℤ ↦ g.coeff 0) hpz
    rw [← MvPolynomial.C_eq_natCast, MvPolynomial.coeff_C, ite_eq_left rfl,
      AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] at hc
    exact hp.ne_zero (Int.natCast_eq_zero.mp hc)
  have hq_sym : MvPolynomial.IsSymmetric q := fun σ ↦ by
    apply mul_left_cancel₀ hp0
    have hren : (p : MvPolynomial (Fin p) ℤ) * MvPolynomial.rename σ q =
        MvPolynomial.rename σ ((p : MvPolynomial (Fin p) ℤ) * q) := by
      rw [map_mul, map_natCast]
    rw [hren, ← hfq, hf_sym σ, hfq]
  have hsub_sym :
      (⟨MvPolynomial.psum (Fin p) ℤ p, psum_isSymmetric p p⟩ :
        MvPolynomial.symmetricSubalgebra (Fin p) ℤ) -
      ⟨MvPolynomial.esymm (Fin p) ℤ 1, MvPolynomial.esymm_isSymmetric (Fin p) ℤ 1⟩ ^ p =
      (p : MvPolynomial.symmetricSubalgebra (Fin p) ℤ) * ⟨q, hq_sym⟩ := by
    apply Subtype.ext
    simp only [Subalgebra.coe_sub, Subalgebra.coe_pow, Subalgebra.coe_mul,
      SubringClass.coe_natCast]
    exact hfq
  have heval := congrArg (evalLambdaSym p x) hsub_sym
  rw [map_sub, map_pow, map_mul, map_natCast, evalLambdaSym_psum p x hp.one_lt.le le_rfl,
    evalLambdaSym_esymm p x le_rfl hp.one_lt.le, PreLambdaRing.lambda_one] at heval
  exact ⟨evalLambdaSym p x ⟨q, hq_sym⟩, heval⟩

end FrobeniusCongruence

end LambdaRing

/-! ### Wilkerson $\Lambda$-to-$\delta$ Bridge -/

namespace DeltaRing

section WilkersonBridge

variable (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [PreLambdaRing R] [IsAdamsLambdaRing R]

/-- Wilkerson $\Lambda$-to-$\delta$ bridge: on any $p$-torsion-free Adams $\lambda$-ring $R$,
there is a canonical `TauCeti.DeltaRing p R` structure whose Frobenius lift is
`PreLambdaRing.adamsRingHom` at $p$. -/
@[instance_reducible]
noncomputable def ofAdamsLambdaRing (hp : IsRegular (p : R)) : TauCeti.DeltaRing p R :=
  TauCeti.DeltaRing.ofFrobeniusLift hp
    (PreLambdaRing.adamsRingHom (R := R) (Fact.out : p.Prime).one_lt.le)
    ((TauCeti.DeltaRing.isFrobeniusLift_iff _).mpr fun x ↦ by
      rw [PreLambdaRing.adamsRingHom_apply]
      exact LambdaRing.dvd_adamsOp_sub_pow p x)

/-- The Frobenius lift of `PaperLib.DeltaRing.ofAdamsLambdaRing p R hp` equals
`PreLambdaRing.adamsRingHom` at $p$. -/
@[simp]
theorem frobenius_ofAdamsLambdaRing (hp : IsRegular (p : R)) :
    @TauCeti.DeltaRing.frobenius p R _ _ (ofAdamsLambdaRing p R hp) =
      PreLambdaRing.adamsRingHom (R := R) (Fact.out : p.Prime).one_lt.le :=
  TauCeti.DeltaRing.frobenius_ofFrobeniusLift hp _ _

/-- On a $p$-torsion-free Adams $\lambda$-ring $R$, any `TauCeti.DeltaRing p R` whose Frobenius
lift is `PreLambdaRing.adamsRingHom` at $p$ equals `PaperLib.DeltaRing.ofAdamsLambdaRing p R hp`. -/
theorem eq_ofAdamsLambdaRing (hp : IsRegular (p : R))
    (inst : TauCeti.DeltaRing p R)
    (hφ : @TauCeti.DeltaRing.frobenius p R _ _ inst =
      PreLambdaRing.adamsRingHom (R := R) (Fact.out : p.Prime).one_lt.le) :
    inst = ofAdamsLambdaRing p R hp :=
  TauCeti.DeltaRing.ext_of_frobenius hp fun x ↦ by
    rw [hφ, frobenius_ofAdamsLambdaRing]

end WilkersonBridge

end DeltaRing

/-! ### Torsion-Free Uniqueness, Functorial Transport, and $\lambda$-Stable Subrings -/

namespace LambdaRing

section TorsionFreeUniqueness

variable {R : Type*} [CommRing R]

/-- Over a commutative ring $R$ in which multiplication by every positive integer $n \ge 1$ is
injective (`IsSMulRegular R (n : R)`), two `PreLambdaRing R` structures with the same
positive-index Adams operations $\psi^n$ ($n \ge 1$) are identical. -/
theorem eq_of_adamsOp_eq {inst₁ inst₂ : PreLambdaRing R}
    (hreg : ∀ n : ℕ, 1 ≤ n → IsSMulRegular R (n : R))
    (h : ∀ {n : ℕ}, 1 ≤ n →
      @PreLambdaRing.adamsOp R _ inst₁ n = @PreLambdaRing.adamsOp R _ inst₂ n) :
    inst₁ = inst₂ := by
  ext n x
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · rw [@PreLambdaRing.lambda_zero R _ inst₁, @PreLambdaRing.lambda_zero R _ inst₂]
    · have h1 := @PreLambdaRing.adamsOp_succ_eq R _ inst₁ m x
      have h2 := @PreLambdaRing.adamsOp_succ_eq R _ inst₂ m x
      have had : @PreLambdaRing.adamsOp R _ inst₁ (m + 1) x =
          @PreLambdaRing.adamsOp R _ inst₂ (m + 1) x :=
        congrFun (h (Nat.succ_pos m)) x
      have hsum :
          ∑ j ∈ Finset.range m,
            (-1 : R) ^ (m - j) * @PreLambdaRing.lambda R _ inst₁ (m - j) x *
              @PreLambdaRing.adamsOp R _ inst₁ (j + 1) x =
          ∑ j ∈ Finset.range m,
            (-1 : R) ^ (m - j) * @PreLambdaRing.lambda R _ inst₂ (m - j) x *
              @PreLambdaRing.adamsOp R _ inst₂ (j + 1) x := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjlt : j < m := Finset.mem_range.mp hj
        rw [ih (m - j) (by omega), congrFun (h (Nat.succ_pos j)) x]
      have heq :
          (-1 : R) ^ m * ((m + 1 : ℕ) : R) * @PreLambdaRing.lambda R _ inst₁ (m + 1) x =
          (-1 : R) ^ m * ((m + 1 : ℕ) : R) * @PreLambdaRing.lambda R _ inst₂ (m + 1) x := by
        linear_combination had - h1 + h2 + hsum
      have hunit_sign : IsUnit ((-1 : R) ^ m) := (isUnit_one.neg).pow m
      have hreg_prod : IsSMulRegular R ((-1 : R) ^ m * ((m + 1 : ℕ) : R)) :=
        (hunit_sign.isSMulRegular R).mul (hreg (m + 1) (Nat.succ_pos m))
      exact hreg_prod heq

/-- Specialization of `PaperLib.LambdaRing.eq_of_adamsOp_eq` to additively torsion-free
commutative rings `[IsAddTorsionFree R]`. -/
theorem eq_of_adamsOp_eq_of_isAddTorsionFree [IsAddTorsionFree R]
    {inst₁ inst₂ : PreLambdaRing R}
    (h : ∀ {n : ℕ}, 1 ≤ n →
      @PreLambdaRing.adamsOp R _ inst₁ n = @PreLambdaRing.adamsOp R _ inst₂ n) :
    inst₁ = inst₂ :=
  eq_of_adamsOp_eq (fun n hn a b hab ↦
    IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute (n := n) (Nat.pos_iff_ne_zero.mp hn)
      (AddCommute.all a b) (by simpa only [nsmul_eq_mul, smul_eq_mul] using hab)) h

/-- Specialization of `PaperLib.LambdaRing.eq_of_adamsOp_eq` to $\mathbb{N}$-torsion-free
commutative rings `[NoZeroSMulDivisors ℕ R]`. -/
theorem eq_of_adamsOp_eq_of_noZeroSMulDivisors [NoZeroSMulDivisors ℕ R]
    {inst₁ inst₂ : PreLambdaRing R}
    (h : ∀ {n : ℕ}, 1 ≤ n →
      @PreLambdaRing.adamsOp R _ inst₁ n = @PreLambdaRing.adamsOp R _ inst₂ n) :
    inst₁ = inst₂ :=
  eq_of_adamsOp_eq (fun n hn a b hab ↦ by
    have hsub : n • (a - b) = 0 := by
      rw [nsmul_eq_mul, mul_sub, sub_eq_zero]
      simpa only [smul_eq_mul] using hab
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (by omega))) h

/-- Specialization of `PaperLib.LambdaRing.eq_of_adamsOp_eq` to commutative
$\mathbb{Q}$-algebras `[Algebra ℚ R]`. -/
theorem eq_of_adamsOp_eq_of_algebra_rat [Algebra ℚ R]
    {inst₁ inst₂ : PreLambdaRing R}
    (h : ∀ {n : ℕ}, 1 ≤ n →
      @PreLambdaRing.adamsOp R _ inst₁ n = @PreLambdaRing.adamsOp R _ inst₂ n) :
    inst₁ = inst₂ :=
  eq_of_adamsOp_eq (fun n hn ↦ by
    have hq : ((n : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hu : IsUnit ((n : R)) := by
      simpa only [map_natCast] using (Ne.isUnit hq).map (algebraMap ℚ R)
    exact hu.isSMulRegular R) h

end TorsionFreeUniqueness

section Transport

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Transport a `PreLambdaRing R` structure along a ring equivalence `e : R ≃+* S`. -/
@[expose, instance_reducible]
def transport [PreLambdaRing R] (e : R ≃+* S) : PreLambdaRing S where
  lambda n y := e (PreLambdaRing.lambda n (e.symm y))
  lambda_zero y := by rw [PreLambdaRing.lambda_zero, map_one]
  lambda_one y := by rw [PreLambdaRing.lambda_one, RingEquiv.apply_symm_apply]
  lambda_add n y₁ y₂ := by
    rw [map_add, PreLambdaRing.lambda_add, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ map_mul e _ _

/-- Formula for $\lambda^n$ under `LambdaRing.transport`. -/
@[simp]
theorem transport_lambda [PreLambdaRing R] (e : R ≃+* S) (n : ℕ) (y : S) :
    @PreLambdaRing.lambda S _ (transport e) n y = e (PreLambdaRing.lambda n (e.symm y)) := rfl

/-- The ring equivalence `e : R ≃+* S` commutes with $\lambda^n$ for `LambdaRing.transport e`. -/
theorem map_lambda_transport [PreLambdaRing R] (e : R ≃+* S) (n : ℕ) (x : R) :
    e (PreLambdaRing.lambda n x) = @PreLambdaRing.lambda S _ (transport e) n (e x) := by
  simp

/-- Formula for $\psi^n$ under `LambdaRing.transport`. -/
@[simp]
theorem transport_adamsOp [PreLambdaRing R] (e : R ≃+* S) (n : ℕ) (y : S) :
    @PreLambdaRing.adamsOp S _ (transport e) n y = e (PreLambdaRing.adamsOp n (e.symm y)) := by
  have h := @PreLambdaRing.map_adamsOp_of_map_lambda R _ _ S _ (transport e) e.toRingHom
    (fun k x ↦ map_lambda_transport e k x) n (e.symm y)
  simpa using h.symm

/-- Transport `IsAdamsLambdaRing R` along a ring equivalence `e : R ≃+* S`. -/
theorem transportIsAdamsLambdaRing [PreLambdaRing R] [IsAdamsLambdaRing R] (e : R ≃+* S) :
    @IsAdamsLambdaRing S _ (transport e) := by
  let _ : PreLambdaRing S := transport e
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rw [transport_adamsOp, map_one, PreLambdaRing.adamsOp_one_right hn, map_one]
  · intro n hn y₁ y₂
    rw [transport_adamsOp, transport_adamsOp, transport_adamsOp, map_mul,
      PreLambdaRing.adamsOp_mul hn, map_mul]
  · intro m n hm hn y
    rw [transport_adamsOp, transport_adamsOp, transport_adamsOp, RingEquiv.symm_apply_apply,
      PreLambdaRing.adamsOp_comp hm hn]

end Transport

section Subring

variable {R : Type*} [CommRing R]

/-- Restrict a `PreLambdaRing R` structure to a subring `A` closed under every $\lambda^n$. -/
@[expose, instance_reducible]
def subringPreLambdaRing [PreLambdaRing R] (A : Subring R)
    (hA : ∀ (n : ℕ) {x : R}, x ∈ A → PreLambdaRing.lambda n x ∈ A) : PreLambdaRing A where
  lambda n x := ⟨PreLambdaRing.lambda n x.val, hA n x.property⟩
  lambda_zero x := Subtype.ext (PreLambdaRing.lambda_zero x.val)
  lambda_one x := Subtype.ext (PreLambdaRing.lambda_one x.val)
  lambda_add n x y := Subtype.ext <| by
    change PreLambdaRing.lambda n (x.val + y.val) =
      A.subtype (∑ p ∈ Finset.antidiagonal n,
        (⟨PreLambdaRing.lambda p.1 x.val, hA p.1 x.property⟩ : A) *
          ⟨PreLambdaRing.lambda p.2 y.val, hA p.2 y.property⟩)
    rw [PreLambdaRing.lambda_add, map_sum]
    rfl

/-- Coercion of $\lambda^n$ on a $\lambda$-stable subring `A`. -/
@[simp]
theorem coe_subringPreLambdaRing_lambda [PreLambdaRing R] (A : Subring R)
    (hA : ∀ (n : ℕ) {x : R}, x ∈ A → PreLambdaRing.lambda n x ∈ A) (n : ℕ) (x : A) :
    ((@PreLambdaRing.lambda A _ (subringPreLambdaRing A hA) n x : A) : R) =
      PreLambdaRing.lambda n x.val := rfl

/-- Coercion of $\psi^n$ on a $\lambda$-stable subring `A`. -/
@[simp]
theorem coe_subringPreLambdaRing_adamsOp [PreLambdaRing R] (A : Subring R)
    (hA : ∀ (n : ℕ) {x : R}, x ∈ A → PreLambdaRing.lambda n x ∈ A) (n : ℕ) (x : A) :
    ((@PreLambdaRing.adamsOp A _ (subringPreLambdaRing A hA) n x : A) : R) =
      PreLambdaRing.adamsOp n x.val :=
  @PreLambdaRing.map_adamsOp_of_map_lambda A _ (subringPreLambdaRing A hA) R _ _ A.subtype
    (fun _ _ ↦ rfl) n x

/-- Any $\lambda$-stable subring of an Adams $\lambda$-ring is an Adams $\lambda$-ring. -/
theorem subringIsAdamsLambdaRing [PreLambdaRing R] [IsAdamsLambdaRing R] (A : Subring R)
    (hA : ∀ (n : ℕ) {x : R}, x ∈ A → PreLambdaRing.lambda n x ∈ A) :
    @IsAdamsLambdaRing A _ (subringPreLambdaRing A hA) := by
  let _ : PreLambdaRing A := subringPreLambdaRing A hA
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    apply Subtype.ext
    rw [coe_subringPreLambdaRing_adamsOp]
    exact PreLambdaRing.adamsOp_one_right hn
  · intro n hn x y
    apply Subtype.ext
    rw [coe_subringPreLambdaRing_adamsOp, Subring.coe_mul, PreLambdaRing.adamsOp_mul hn,
      ← coe_subringPreLambdaRing_adamsOp, ← coe_subringPreLambdaRing_adamsOp]
    rfl
  · intro m n hm hn x
    apply Subtype.ext
    rw [coe_subringPreLambdaRing_adamsOp, coe_subringPreLambdaRing_adamsOp,
      coe_subringPreLambdaRing_adamsOp, PreLambdaRing.adamsOp_comp hm hn]

end Subring

/-! ### Toric $\Lambda$-Rings on `AddMonoidAlgebra ℤ M` -/

section Toric

variable {M : Type*} [AddCommMonoid M]

/-- The linear factor $1 + (\mathrm{single}\ a\ 1)\,t$ in `PowerSeries (AddMonoidAlgebra ℤ M)`. -/
noncomputable def toricLinearSeries (a : M) : PowerSeries (AddMonoidAlgebra ℤ M) :=
  1 + PowerSeries.C (AddMonoidAlgebra.single a (1 : ℤ)) * PowerSeries.X

private lemma constantCoeff_toricLinearSeries (a : M) :
    PowerSeries.constantCoeff (toricLinearSeries a) = 1 := by
  simp [toricLinearSeries]

private lemma coeff_toricLinearSeries (a : M) (n : ℕ) :
    PowerSeries.coeff n (toricLinearSeries a) =
      if n = 0 then 1 else if n = 1 then AddMonoidAlgebra.single a (1 : ℤ) else 0 := by
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_toricLinearSeries]
    simp
  | succ k =>
    cases k with
    | zero => simp [toricLinearSeries]
    | succ m => simp [toricLinearSeries]

/-- The linear factor $1 + (\mathrm{single}\ a\ 1)\,t$ bundled as a unit in
`(PowerSeries (AddMonoidAlgebra ℤ M))ˣ`. -/
noncomputable def toricLinearUnit (a : M) : (PowerSeries (AddMonoidAlgebra ℤ M))ˣ where
  val := toricLinearSeries a
  inv := PowerSeries.invOfUnit (toricLinearSeries a) 1
  val_inv := PowerSeries.mul_invOfUnit (toricLinearSeries a) 1 (constantCoeff_toricLinearSeries a)
  inv_val := PowerSeries.invOfUnit_mul (toricLinearSeries a) 1 (constantCoeff_toricLinearSeries a)

private lemma coeff_zero_mul_of_one {R : Type*} [CommRing R] {f g : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1) :
    PowerSeries.constantCoeff (f * g) = 1 := by
  rw [map_mul, hf, hg, mul_one]

private lemma coeff_one_mul_of_constantCoeff_one {R : Type*} [CommRing R] {f g : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1) :
    PowerSeries.coeff 1 (f * g) = PowerSeries.coeff 1 f + PowerSeries.coeff 1 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i f * PowerSeries.coeff j g) 1,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [PowerSeries.coeff_zero_eq_constantCoeff, hf, hg, add_comm]

private lemma constantCoeff_zpow_toricLinearUnit (a : M) (c : ℤ) :
    PowerSeries.constantCoeff ((toricLinearUnit a ^ c :
      (PowerSeries (AddMonoidAlgebra ℤ M))ˣ) : PowerSeries (AddMonoidAlgebra ℤ M)) = 1 := by
  let φ : (PowerSeries (AddMonoidAlgebra ℤ M))ˣ →* (AddMonoidAlgebra ℤ M)ˣ :=
    Units.map (PowerSeries.constantCoeff (R := AddMonoidAlgebra ℤ M)).toMonoidHom
  have h1 : φ (toricLinearUnit a) = 1 := Units.ext (constantCoeff_toricLinearSeries a)
  have hc : φ (toricLinearUnit a ^ c) = 1 := by rw [map_zpow, h1, one_zpow]
  exact congrArg Units.val hc

private lemma coeff_one_npow_toricLinearUnit (a : M) (n : ℕ) :
    PowerSeries.coeff 1 ((toricLinearUnit a ^ n :
      (PowerSeries (AddMonoidAlgebra ℤ M))ˣ) : PowerSeries (AddMonoidAlgebra ℤ M)) =
      AddMonoidAlgebra.single a (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : PowerSeries.constantCoeff ((toricLinearUnit a ^ n :
        (PowerSeries (AddMonoidAlgebra ℤ M))ˣ) : PowerSeries (AddMonoidAlgebra ℤ M)) = 1 := by
      rw [← zpow_natCast]
      exact constantCoeff_zpow_toricLinearUnit a n
    have hval : (toricLinearUnit a : PowerSeries (AddMonoidAlgebra ℤ M)) =
        toricLinearSeries a := rfl
    rw [pow_succ, Units.val_mul, hval,
      coeff_one_mul_of_constantCoeff_one hpow (constantCoeff_toricLinearSeries a), ih,
      coeff_toricLinearSeries]
    simp [← AddMonoidAlgebra.single_add]

private lemma coeff_one_zpow_toricLinearUnit (a : M) (c : ℤ) :
    PowerSeries.coeff 1 ((toricLinearUnit a ^ c :
      (PowerSeries (AddMonoidAlgebra ℤ M))ˣ) : PowerSeries (AddMonoidAlgebra ℤ M)) =
      AddMonoidAlgebra.single a c := by
  cases c with
  | ofNat n => simpa using coeff_one_npow_toricLinearUnit a n
  | negSucc n =>
    have hpow : PowerSeries.constantCoeff ((toricLinearUnit a ^ (n + 1 : ℕ) :
        (PowerSeries (AddMonoidAlgebra ℤ M))ˣ) : PowerSeries (AddMonoidAlgebra ℤ M)) = 1 := by
      rw [← zpow_natCast]
      exact constantCoeff_zpow_toricLinearUnit a (n + 1 : ℕ)
    have hmul :
        ((toricLinearUnit a ^ (n + 1 : ℕ) :
          (PowerSeries (AddMonoidAlgebra ℤ M))ˣ) : PowerSeries (AddMonoidAlgebra ℤ M)) *
        ((toricLinearUnit a ^ Int.negSucc n :
          (PowerSeries (AddMonoidAlgebra ℤ M))ˣ) : PowerSeries (AddMonoidAlgebra ℤ M)) = 1 := by
      rw [← Units.val_mul, ← zpow_natCast, ← zpow_add,
        show ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega, zpow_zero, Units.val_one]
    have hc := congrArg (PowerSeries.coeff 1) hmul
    rw [coeff_one_mul_of_constantCoeff_one hpow (constantCoeff_zpow_toricLinearUnit a _),
      coeff_one_npow_toricLinearUnit, PowerSeries.coeff_one, ite_eq_right (by omega)] at hc
    have hneg : AddMonoidAlgebra.single a (Int.negSucc n) =
        -AddMonoidAlgebra.single a ((n + 1 : ℕ) : ℤ) := by
      rw [← AddMonoidAlgebra.single_neg]
      congr 1
    rw [hneg]
    exact eq_neg_of_add_eq_zero_right hc

variable (M) in
/-- Additive-to-multiplicative exponential homomorphism
`AddMonoidAlgebra ℤ M →+ Additive (PowerSeries (AddMonoidAlgebra ℤ M))ˣ` sending
`single a 1 ↦ 1 + single a 1 * t`. -/
noncomputable def toricLambdaUnitsHom :
    AddMonoidAlgebra ℤ M →+ Additive (PowerSeries (AddMonoidAlgebra ℤ M))ˣ :=
  (Finsupp.liftAddHom fun a : M ↦
      zmultiplesHom (Additive (PowerSeries (AddMonoidAlgebra ℤ M))ˣ)
        (Additive.ofMul (toricLinearUnit a))).comp
    (AddMonoidAlgebra.coeffAddEquiv (R := ℤ) (M := M)).toAddMonoidHom

/-- Evaluation of `toricLambdaUnitsHom M` on a single monomial `single a c`. -/
@[simp]
theorem toricLambdaUnitsHom_single (a : M) (c : ℤ) :
    Additive.toMul (toricLambdaUnitsHom M (AddMonoidAlgebra.single a c)) =
      toricLinearUnit a ^ c := by
  change Additive.toMul
      (Finsupp.liftAddHom (fun b : M ↦
        zmultiplesHom (Additive (PowerSeries (AddMonoidAlgebra ℤ M))ˣ)
          (Additive.ofMul (toricLinearUnit b))) (Finsupp.single a c)) = _
  rw [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]
  exact toMul_zsmul (a := Additive.ofMul (toricLinearUnit a)) c

private lemma constantCoeff_toricLambdaUnitsHom (x : AddMonoidAlgebra ℤ M) :
    PowerSeries.constantCoeff
      ((Additive.toMul (toricLambdaUnitsHom M x) :
        (PowerSeries (AddMonoidAlgebra ℤ M))ˣ) : PowerSeries (AddMonoidAlgebra ℤ M)) = 1 := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, toMul_add, Units.val_mul]
    exact coeff_zero_mul_of_one hx hy
  | single a c =>
    rw [toricLambdaUnitsHom_single]
    exact constantCoeff_zpow_toricLinearUnit a c

private lemma coeff_one_toricLambdaUnitsHom (x : AddMonoidAlgebra ℤ M) :
    PowerSeries.coeff 1
      ((Additive.toMul (toricLambdaUnitsHom M x) :
        (PowerSeries (AddMonoidAlgebra ℤ M))ˣ) : PowerSeries (AddMonoidAlgebra ℤ M)) = x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, toMul_add, Units.val_mul,
      coeff_one_mul_of_constantCoeff_one (constantCoeff_toricLambdaUnitsHom x)
        (constantCoeff_toricLambdaUnitsHom y), hx, hy]
  | single a c =>
    rw [toricLambdaUnitsHom_single]
    exact coeff_one_zpow_toricLinearUnit a c

variable (M) in
/-- Canonical toric `PreLambdaRing` structure on `AddMonoidAlgebra ℤ M`, characterized by
$\lambda_t(\mathrm{single}\ a\ 1) = 1 + (\mathrm{single}\ a\ 1)\,t$. -/
@[expose, instance_reducible]
noncomputable def toricPreLambdaRing : PreLambdaRing (AddMonoidAlgebra ℤ M) where
  lambda n x := PowerSeries.coeff n
    ((Additive.toMul (toricLambdaUnitsHom M x) :
      (PowerSeries (AddMonoidAlgebra ℤ M))ˣ) : PowerSeries (AddMonoidAlgebra ℤ M))
  lambda_zero x := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_toricLambdaUnitsHom x
  lambda_one x := by exact coeff_one_toricLambdaUnitsHom x
  lambda_add n x y := by
    rw [map_add, toMul_add, Units.val_mul, PowerSeries.coeff_mul]

/-- Definitional formula for toric $\lambda^n(x)$ as the $n$-th coefficient of
`toricLambdaUnitsHom M x`. -/
theorem toric_lambda_def (n : ℕ) (x : AddMonoidAlgebra ℤ M) :
    @PreLambdaRing.lambda (AddMonoidAlgebra ℤ M) _ (toricPreLambdaRing M) n x =
      PowerSeries.coeff n
        ((Additive.toMul (toricLambdaUnitsHom M x) :
          (PowerSeries (AddMonoidAlgebra ℤ M))ˣ) : PowerSeries (AddMonoidAlgebra ℤ M)) := rfl

/-- Explicit formula for toric $\lambda^n$ on a basis monomial `single a 1`. -/
theorem toric_lambda_single_one (n : ℕ) (a : M) :
    @PreLambdaRing.lambda (AddMonoidAlgebra ℤ M) _ (toricPreLambdaRing M) n
      (AddMonoidAlgebra.single a (1 : ℤ)) =
      if n = 0 then 1 else if n = 1 then AddMonoidAlgebra.single a (1 : ℤ) else 0 := by
  rw [toric_lambda_def, toricLambdaUnitsHom_single, zpow_one]
  exact coeff_toricLinearSeries a n

/-- On the toric pre-$\lambda$-ring `AddMonoidAlgebra ℤ M`, every basis monomial `single a 1` is a
line element: $\psi^m(\mathrm{single}\ a\ 1) = \mathrm{single}\ (m \cdot a)\ 1$ for $m \ge 1$. -/
theorem toric_adamsOp_single (m : ℕ) (hm : 1 ≤ m) (a : M) :
    @PreLambdaRing.adamsOp (AddMonoidAlgebra ℤ M) _ (toricPreLambdaRing M) m
      (AddMonoidAlgebra.single a (1 : ℤ)) = AddMonoidAlgebra.single (m • a) (1 : ℤ) := by
  let _ : PreLambdaRing (AddMonoidAlgebra ℤ M) := toricPreLambdaRing M
  have hline : ∀ k, 2 ≤ k →
      PreLambdaRing.lambda k (AddMonoidAlgebra.single a (1 : ℤ)) = 0 := fun k hk ↦ by
    rw [toric_lambda_single_one]
    simp [show k ≠ 0 by omega, show k ≠ 1 by omega]
  rw [PreLambdaRing.adamsOp_eq_pow_of_lambda_eq_zero hline hm, AddMonoidAlgebra.single_pow,
    one_pow]

/-- On `AddMonoidAlgebra ℤ M`, the $m$-th toric Adams operation acts on every monomial by
$\psi^m(\mathrm{single}\ a\ c) = \mathrm{single}\ (m \cdot a)\ c$ for $m \ge 1$. -/
theorem toric_adamsOp_single_coeff (m : ℕ) (hm : 1 ≤ m) (a : M) (c : ℤ) :
    @PreLambdaRing.adamsOp (AddMonoidAlgebra ℤ M) _ (toricPreLambdaRing M) m
      (AddMonoidAlgebra.single a c) = AddMonoidAlgebra.single (m • a) c := by
  let _ : PreLambdaRing (AddMonoidAlgebra ℤ M) := toricPreLambdaRing M
  have hsmul : AddMonoidAlgebra.single a c = c • AddMonoidAlgebra.single a (1 : ℤ) := by
    rw [AddMonoidAlgebra.smul_single', mul_one]
  rw [hsmul]
  have hmap : PreLambdaRing.adamsOp m (c • AddMonoidAlgebra.single a (1 : ℤ)) =
      c • PreLambdaRing.adamsOp m (AddMonoidAlgebra.single a (1 : ℤ)) := by
    simpa only [PreLambdaRing.adamsAddHom_apply] using
      map_zsmul (PreLambdaRing.adamsAddHom (R := AddMonoidAlgebra ℤ M) m) c
        (AddMonoidAlgebra.single a (1 : ℤ))
  rw [hmap, toric_adamsOp_single m hm a, AddMonoidAlgebra.smul_single', mul_one]

/-- On `AddMonoidAlgebra ℤ M`, the $m$-th toric Adams operation coincides with
`AddMonoidAlgebra.mapDomainRingHom ℤ (nsmulAddMonoidHom m)` for $m \ge 1$. -/
theorem toric_adamsOp_eq_mapDomainRingHom (m : ℕ) (hm : 1 ≤ m) (x : AddMonoidAlgebra ℤ M) :
    @PreLambdaRing.adamsOp (AddMonoidAlgebra ℤ M) _ (toricPreLambdaRing M) m x =
      AddMonoidAlgebra.mapDomainRingHom ℤ (nsmulAddMonoidHom (α := M) m) x := by
  let _ : PreLambdaRing (AddMonoidAlgebra ℤ M) := toricPreLambdaRing M
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [PreLambdaRing.adamsOp_add, map_add, hx, hy]
  | single a c =>
    rw [toric_adamsOp_single_coeff m hm a c]
    change _ = AddMonoidAlgebra.mapDomain (nsmulAddMonoidHom (α := M) m)
      (AddMonoidAlgebra.single a c)
    rw [AddMonoidAlgebra.mapDomain_single]
    rfl

variable (M) in
/-- The toric pre-$\lambda$-ring `AddMonoidAlgebra ℤ M` is an Adams $\lambda$-ring. -/
theorem toricIsAdamsLambdaRing :
    @IsAdamsLambdaRing (AddMonoidAlgebra ℤ M) _ (toricPreLambdaRing M) := by
  let _ : PreLambdaRing (AddMonoidAlgebra ℤ M) := toricPreLambdaRing M
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rw [toric_adamsOp_eq_mapDomainRingHom n hn, map_one]
  · intro n hn x y
    rw [toric_adamsOp_eq_mapDomainRingHom n hn, toric_adamsOp_eq_mapDomainRingHom n hn,
      toric_adamsOp_eq_mapDomainRingHom n hn, map_mul]
  · intro m n hm hn x
    rw [toric_adamsOp_eq_mapDomainRingHom m hm, toric_adamsOp_eq_mapDomainRingHom n hn,
      toric_adamsOp_eq_mapDomainRingHom (m * n) (Nat.mul_pos hm hn)]
    have hcomp :
        (AddMonoidAlgebra.mapDomainRingHom ℤ (nsmulAddMonoidHom (α := M) m)).comp
          (AddMonoidAlgebra.mapDomainRingHom ℤ (nsmulAddMonoidHom (α := M) n)) =
        AddMonoidAlgebra.mapDomainRingHom ℤ (nsmulAddMonoidHom (α := M) (m * n)) := by
      rw [← AddMonoidAlgebra.mapDomainRingHom_comp]
      congr 1
      ext a
      simp [mul_nsmul']
    exact RingHom.congr_fun hcomp x

/-- Evaluation of the toric Adams ring endomorphism on a monomial `single a c`. -/
theorem toric_adamsRingHom_single (m : ℕ) (hm : 1 ≤ m) (a : M) (c : ℤ) :
    @PreLambdaRing.adamsRingHom (AddMonoidAlgebra ℤ M) _ (toricPreLambdaRing M)
      (toricIsAdamsLambdaRing M) m hm (AddMonoidAlgebra.single a c) =
      AddMonoidAlgebra.single (m • a) c := by
  let _ : PreLambdaRing (AddMonoidAlgebra ℤ M) := toricPreLambdaRing M
  let _ : IsAdamsLambdaRing (AddMonoidAlgebra ℤ M) := toricIsAdamsLambdaRing M
  rw [PreLambdaRing.adamsRingHom_apply]
  exact toric_adamsOp_single_coeff m hm a c

/-- Equality of the bundled toric Adams ring endomorphism with `mapDomainRingHom`. -/
theorem toric_adamsRingHom_eq_mapDomainRingHom (m : ℕ) (hm : 1 ≤ m) :
    @PreLambdaRing.adamsRingHom (AddMonoidAlgebra ℤ M) _ (toricPreLambdaRing M)
      (toricIsAdamsLambdaRing M) m hm =
      AddMonoidAlgebra.mapDomainRingHom ℤ (nsmulAddMonoidHom (α := M) m) := by
  let _ : PreLambdaRing (AddMonoidAlgebra ℤ M) := toricPreLambdaRing M
  let _ : IsAdamsLambdaRing (AddMonoidAlgebra ℤ M) := toricIsAdamsLambdaRing M
  refine RingHom.ext fun x ↦ ?_
  rw [PreLambdaRing.adamsRingHom_apply]
  exact toric_adamsOp_eq_mapDomainRingHom m hm x

/-- Functoriality of toric $\lambda$-operations under additive monoid homomorphisms
$f : M \to+ N$. -/
theorem mapDomainRingHom_toric_lambda {N : Type*} [AddCommMonoid N] (f : M →+ N) (n : ℕ)
    (x : AddMonoidAlgebra ℤ M) :
    AddMonoidAlgebra.mapDomainRingHom ℤ f
        (@PreLambdaRing.lambda (AddMonoidAlgebra ℤ M) _ (toricPreLambdaRing M) n x) =
      @PreLambdaRing.lambda (AddMonoidAlgebra ℤ N) _ (toricPreLambdaRing N) n
        (AddMonoidAlgebra.mapDomainRingHom ℤ f x) := by
  let φ : AddMonoidAlgebra ℤ M →+* AddMonoidAlgebra ℤ N :=
    AddMonoidAlgebra.mapDomainRingHom ℤ f
  let ψ : Additive (PowerSeries (AddMonoidAlgebra ℤ M))ˣ →+
      Additive (PowerSeries (AddMonoidAlgebra ℤ N))ˣ :=
    AddMonoidHom.mk' (fun u ↦ Additive.ofMul (Units.map (PowerSeries.map φ).toMonoidHom
      (Additive.toMul u))) fun u v ↦ by
      simp [← ofMul_mul]
  have hhom : ∀ y : AddMonoidAlgebra ℤ M,
      ψ (toricLambdaUnitsHom M y) = toricLambdaUnitsHom N (φ y) := fun y ↦ by
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => rw [map_add, map_add, map_add, map_add, hy₁, hy₂]
    | single a c =>
      apply Additive.toMul.injective
      have h1 : Additive.toMul (ψ (toricLambdaUnitsHom M (AddMonoidAlgebra.single a c))) =
          Units.map (PowerSeries.map φ).toMonoidHom (toricLinearUnit a ^ c) := by
        simp [ψ]
      have hφs : φ (AddMonoidAlgebra.single a c) = AddMonoidAlgebra.single (f a) c := by
        change AddMonoidAlgebra.mapDomain f (AddMonoidAlgebra.single a c) = _
        rw [AddMonoidAlgebra.mapDomain_single]
      rw [h1, hφs, toricLambdaUnitsHom_single, map_zpow]
      congr 1
      apply Units.ext
      change PowerSeries.map φ (toricLinearSeries a) = toricLinearSeries (f a)
      have hφ1 : φ (AddMonoidAlgebra.single a (1 : ℤ)) = AddMonoidAlgebra.single (f a) (1 : ℤ) := by
        change AddMonoidAlgebra.mapDomain f (AddMonoidAlgebra.single a (1 : ℤ)) = _
        rw [AddMonoidAlgebra.mapDomain_single]
      simp [toricLinearSeries, hφ1]
  rw [toric_lambda_def, toric_lambda_def]
  have hx := congrArg (fun u ↦ PowerSeries.coeff n
    ((Additive.toMul u : (PowerSeries (AddMonoidAlgebra ℤ N))ˣ) :
      PowerSeries (AddMonoidAlgebra ℤ N))) (hhom x)
  change PowerSeries.coeff n (PowerSeries.map φ
      ((Additive.toMul (toricLambdaUnitsHom M x) :
        (PowerSeries (AddMonoidAlgebra ℤ M))ˣ) : PowerSeries (AddMonoidAlgebra ℤ M))) =
    PowerSeries.coeff n
      ((Additive.toMul (toricLambdaUnitsHom N (φ x)) :
        (PowerSeries (AddMonoidAlgebra ℤ N))ˣ) : PowerSeries (AddMonoidAlgebra ℤ N)) at hx
  rwa [PowerSeries.coeff_map] at hx

end Toric

/-! ### Specializations: $\mathbb{Z}$, Toric $\mathbb{Z}[X]$, and Toric $\mathbb{Z}[T, T^{-1}]$ -/

section Specializations

/-- Canonical binomial `PreLambdaRing` structure on `ℤ`, transported from
`AddMonoidAlgebra ℤ Unit`. -/
@[expose, instance_reducible]
noncomputable def intPreLambdaRing : PreLambdaRing ℤ :=
  @transport (AddMonoidAlgebra ℤ Unit) ℤ _ _ (toricPreLambdaRing Unit)
    (AddMonoidAlgebra.uniqueRingEquiv Unit)

/-- The canonical binomial `PreLambdaRing ℤ` is an Adams $\lambda$-ring. -/
theorem intIsAdamsLambdaRing : @IsAdamsLambdaRing ℤ _ intPreLambdaRing :=
  @transportIsAdamsLambdaRing _ _ _ _ (toricPreLambdaRing Unit)
    (toricIsAdamsLambdaRing Unit) (AddMonoidAlgebra.uniqueRingEquiv Unit)

/-- On `ℤ`, every positive-index Adams operation is the identity: $\psi^k(m) = m$. -/
theorem int_adamsOp (k : ℕ) (hk : 1 ≤ k) (m : ℤ) :
    @PreLambdaRing.adamsOp ℤ _ intPreLambdaRing k m = m := by
  rw [show intPreLambdaRing = @transport (AddMonoidAlgebra ℤ Unit) ℤ _ _
      (toricPreLambdaRing Unit) (AddMonoidAlgebra.uniqueRingEquiv Unit) from rfl,
    @transport_adamsOp (AddMonoidAlgebra ℤ Unit) ℤ _ _ (toricPreLambdaRing Unit)
      (AddMonoidAlgebra.uniqueRingEquiv Unit) k m,
    AddMonoidAlgebra.uniqueRingEquiv_symm_apply, toric_adamsOp_single_coeff k hk (0 : Unit) m]
  simpa only [smul_zero, ← AddMonoidAlgebra.uniqueRingEquiv_symm_apply] using
    (AddMonoidAlgebra.uniqueRingEquiv (R := ℤ) Unit).apply_symm_apply m

/-- Canonical toric `PreLambdaRing` structure on `Polynomial ℤ`, transported from
`AddMonoidAlgebra ℤ ℕ`. -/
@[expose, instance_reducible]
noncomputable def toricPolynomialPreLambdaRing : PreLambdaRing (Polynomial ℤ) :=
  @transport (AddMonoidAlgebra ℤ ℕ) (Polynomial ℤ) _ _ (toricPreLambdaRing ℕ)
    (RingEquiv.refl _)

/-- The toric pre-$\lambda$-ring `Polynomial ℤ` is an Adams $\lambda$-ring. -/
theorem toricPolynomialIsAdamsLambdaRing :
    @IsAdamsLambdaRing (Polynomial ℤ) _ toricPolynomialPreLambdaRing :=
  @transportIsAdamsLambdaRing _ _ _ _ (toricPreLambdaRing ℕ)
    (toricIsAdamsLambdaRing ℕ) (RingEquiv.refl _)

/-- On toric `Polynomial ℤ`, $\psi^m(X) = X^m$ for all $m \ge 1$. -/
theorem toricPolynomial_adamsOp_X (m : ℕ) (hm : 1 ≤ m) :
    @PreLambdaRing.adamsOp (Polynomial ℤ) _ toricPolynomialPreLambdaRing m Polynomial.X =
      Polynomial.X ^ m := by
  rw [show toricPolynomialPreLambdaRing = @transport (AddMonoidAlgebra ℤ ℕ) (Polynomial ℤ) _ _
      (toricPreLambdaRing ℕ) (RingEquiv.refl _) from rfl,
    @transport_adamsOp (AddMonoidAlgebra ℤ ℕ) (Polynomial ℤ) _ _ (toricPreLambdaRing ℕ)
      (RingEquiv.refl _) m Polynomial.X]
  change @PreLambdaRing.adamsOp (AddMonoidAlgebra ℤ ℕ) _ (toricPreLambdaRing ℕ) m Polynomial.X =
    Polynomial.X ^ m
  rw [Polynomial.X_eq_single, toric_adamsOp_single m hm 1, AddMonoidAlgebra.single_pow,
    smul_eq_mul, mul_one, one_pow]

/-- On toric `Polynomial ℤ`, $\psi^m(X^k) = X^{m k}$ for all $m \ge 1$ and $k \in \mathbb{N}$. -/
theorem toricPolynomial_adamsOp_X_pow (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    @PreLambdaRing.adamsOp (Polynomial ℤ) _ toricPolynomialPreLambdaRing m
      (Polynomial.X ^ k) = Polynomial.X ^ (m * k) := by
  let _ : PreLambdaRing (Polynomial ℤ) := toricPolynomialPreLambdaRing
  let _ : IsAdamsLambdaRing (Polynomial ℤ) := toricPolynomialIsAdamsLambdaRing
  rw [PreLambdaRing.adamsOp_pow hm, toricPolynomial_adamsOp_X m hm, ← pow_mul]

/-- Canonical toric `PreLambdaRing` structure on `LaurentPolynomial ℤ`
(`AddMonoidAlgebra ℤ ℤ`). -/
@[expose, instance_reducible]
noncomputable def toricLaurentPreLambdaRing : PreLambdaRing (LaurentPolynomial ℤ) :=
  toricPreLambdaRing ℤ

/-- The toric pre-$\lambda$-ring `LaurentPolynomial ℤ` is an Adams $\lambda$-ring. -/
theorem toricLaurentIsAdamsLambdaRing :
    @IsAdamsLambdaRing (LaurentPolynomial ℤ) _ toricLaurentPreLambdaRing :=
  toricIsAdamsLambdaRing ℤ

/-- On toric `LaurentPolynomial ℤ`, $\psi^m(T_n) = T_{m n}$ for $m \ge 1$ and $n \in \mathbb{Z}$.
-/
@[simp]
theorem toricLaurent_adamsOp_T (m : ℕ) (hm : 1 ≤ m) (n : ℤ) :
    @PreLambdaRing.adamsOp (LaurentPolynomial ℤ) _ toricLaurentPreLambdaRing m
      (LaurentPolynomial.T n) = LaurentPolynomial.T (m * n) := by
  change @PreLambdaRing.adamsOp (AddMonoidAlgebra ℤ ℤ) _ (toricPreLambdaRing ℤ) m
      (AddMonoidAlgebra.single n (1 : ℤ)) =
    AddMonoidAlgebra.single ((m : ℤ) * n) (1 : ℤ)
  simpa only [nsmul_eq_mul] using toric_adamsOp_single (M := ℤ) m hm n

end Specializations

/-! ### Chebyshev $\Lambda$-Ring via $C_2$-Invariants of $\mathbb{Z}[T, T^{-1}]$ -/

section Chebyshev

/-- `LaurentPolynomial.invert` preserves every toric $\lambda^n$ on `LaurentPolynomial ℤ`. -/
theorem laurentInv_lambda (n : ℕ) (f : LaurentPolynomial ℤ) :
    LaurentPolynomial.invert
        (@PreLambdaRing.lambda (LaurentPolynomial ℤ) _ toricLaurentPreLambdaRing n f) =
      @PreLambdaRing.lambda (LaurentPolynomial ℤ) _ toricLaurentPreLambdaRing n
        (LaurentPolynomial.invert f) :=
  mapDomainRingHom_toric_lambda (AddEquiv.neg ℤ).toAddMonoidHom n f

/-- `LaurentPolynomial.invert` commutes with every toric Adams operation $\psi^m$ on
`LaurentPolynomial ℤ`. -/
theorem laurentInv_adamsOp (m : ℕ) (f : LaurentPolynomial ℤ) :
    LaurentPolynomial.invert
        (@PreLambdaRing.adamsOp (LaurentPolynomial ℤ) _ toricLaurentPreLambdaRing m f) =
      @PreLambdaRing.adamsOp (LaurentPolynomial ℤ) _ toricLaurentPreLambdaRing m
        (LaurentPolynomial.invert f) :=
  @PreLambdaRing.map_adamsOp_of_map_lambda (LaurentPolynomial ℤ) _ toricLaurentPreLambdaRing
    (LaurentPolynomial ℤ) _ toricLaurentPreLambdaRing
    (LaurentPolynomial.invert (R := ℤ)).toRingHom laurentInv_lambda m f

/-- `LaurentPolynomial.invert` commutes with every toric Adams ring endomorphism `adamsRingHom`. -/
theorem laurentInv_adamsRingHom (m : ℕ) (hm : 1 ≤ m) (f : LaurentPolynomial ℤ) :
    LaurentPolynomial.invert
        (@PreLambdaRing.adamsRingHom (LaurentPolynomial ℤ) _ toricLaurentPreLambdaRing
          toricLaurentIsAdamsLambdaRing m hm f) =
      @PreLambdaRing.adamsRingHom (LaurentPolynomial ℤ) _ toricLaurentPreLambdaRing
        toricLaurentIsAdamsLambdaRing m hm (LaurentPolynomial.invert f) := by
  let _ : PreLambdaRing (LaurentPolynomial ℤ) := toricLaurentPreLambdaRing
  let _ : IsAdamsLambdaRing (LaurentPolynomial ℤ) := toricLaurentIsAdamsLambdaRing
  rw [PreLambdaRing.adamsRingHom_apply, PreLambdaRing.adamsRingHom_apply]
  exact laurentInv_adamsOp m f

/-- The fixed subring of `LaurentPolynomial.invert` on `LaurentPolynomial ℤ`, consisting of
palindromic Laurent polynomials $f(x) = f(x^{-1})$. -/
@[expose]
noncomputable def laurentInvFixed : Subring (LaurentPolynomial ℤ) :=
  RingHom.eqLocus (LaurentPolynomial.invert (R := ℤ)).toRingHom (RingHom.id (LaurentPolynomial ℤ))

/-- Membership criterion for `laurentInvFixed`: $f \in \mathbb{Z}[T, T^{-1}]^{C_2}$ iff
`LaurentPolynomial.invert f = f`. -/
@[simp, grind =]
theorem mem_laurentInvFixed_iff {f : LaurentPolynomial ℤ} :
    f ∈ laurentInvFixed ↔ LaurentPolynomial.invert f = f := Iff.rfl

/-- `laurentInvFixed` is closed under all toric $\lambda^n$. -/
theorem laurentInvFixed_lambda_mem (n : ℕ) {f : LaurentPolynomial ℤ} (hf : f ∈ laurentInvFixed) :
    @PreLambdaRing.lambda (LaurentPolynomial ℤ) _ toricLaurentPreLambdaRing n f ∈
      laurentInvFixed := by
  rw [mem_laurentInvFixed_iff, laurentInv_lambda, mem_laurentInvFixed_iff.mp hf]

/-- Induced `PreLambdaRing` structure on `laurentInvFixed`. -/
@[expose, instance_reducible]
noncomputable def laurentInvFixedPreLambdaRing : PreLambdaRing laurentInvFixed :=
  @subringPreLambdaRing (LaurentPolynomial ℤ) _ toricLaurentPreLambdaRing laurentInvFixed
    laurentInvFixed_lambda_mem

/-- `laurentInvFixed` with its inherited toric $\Lambda$-structure is an Adams $\lambda$-ring. -/
theorem laurentInvFixedIsAdamsLambdaRing :
    @IsAdamsLambdaRing laurentInvFixed _ laurentInvFixedPreLambdaRing :=
  @subringIsAdamsLambdaRing (LaurentPolynomial ℤ) _ toricLaurentPreLambdaRing
    toricLaurentIsAdamsLambdaRing laurentInvFixed laurentInvFixed_lambda_mem

/-- The generator $y = T_1 + T_{-1}$ of `laurentInvFixed`. -/
@[expose]
noncomputable def chebyshevGen : laurentInvFixed :=
  ⟨LaurentPolynomial.T 1 + LaurentPolynomial.T (-1), by
    rw [mem_laurentInvFixed_iff, map_add, LaurentPolynomial.invert_T, LaurentPolynomial.invert_T,
      neg_neg, add_comm]⟩

/-- Underlying Laurent polynomial of `chebyshevGen` is $T_1 + T_{-1}$. -/
@[simp, grind =]
theorem coe_chebyshevGen :
    (chebyshevGen : LaurentPolynomial ℤ) = LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) := rfl

/-- Evaluation homomorphism `Polynomial ℤ →+* laurentInvFixed` sending $X \mapsto T_1 + T_{-1}$. -/
@[expose]
noncomputable def chebyshevFixedHom : Polynomial ℤ →+* laurentInvFixed :=
  Polynomial.eval₂RingHom (Int.castRingHom laurentInvFixed) chebyshevGen

/-- Action of `chebyshevFixedHom` on $X$. -/
@[simp, grind =]
theorem chebyshevFixedHom_X : chebyshevFixedHom Polynomial.X = chebyshevGen := by
  simp [chebyshevFixedHom]

private lemma coe_chebyshevFixedHom_eq_eval (p : Polynomial ℤ) :
    (chebyshevFixedHom p : LaurentPolynomial ℤ) =
      p.eval₂ (Int.castRingHom (LaurentPolynomial ℤ))
        (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) := by
  have hsub :
      (laurentInvFixed.subtype.comp chebyshevFixedHom) =
        Polynomial.eval₂RingHom (Int.castRingHom (LaurentPolynomial ℤ))
          (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) := by
    apply Polynomial.ringHom_ext'
    · ext; simp
    · simp [chebyshevFixedHom]
  exact RingHom.congr_fun hsub p

/-- Action of `chebyshevFixedHom` on a Dickson polynomial $D_n(X, 1)$ gives $T_n + T_{-n}$. -/
theorem coe_chebyshevFixedHom_dickson (n : ℕ) :
    (chebyshevFixedHom (Polynomial.dickson 1 (1 : ℤ) n) : LaurentPolynomial ℤ) =
      LaurentPolynomial.T n + LaurentPolynomial.T (-n : ℤ) := by
  rw [coe_chebyshevFixedHom_eq_eval, ← Polynomial.eval_map, Polynomial.map_dickson, map_one]
  have hmul : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  rw [Polynomial.dickson_one_one_eval_add_inv _ _ hmul n, LaurentPolynomial.T_pow,
    LaurentPolynomial.T_pow, mul_one, mul_neg_one]

private lemma coeff_laurent_pow_eq_zero_of_gt (k : ℕ) {j : ℤ} (hj : (k : ℤ) < j) :
    ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) ^ k).coeff j = 0 := by
  induction k generalizing j with
  | zero =>
    simp only [pow_zero, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
    exact ite_eq_right (by omega)
  | succ m ihm =>
    rw [pow_succ, mul_add, AddMonoidAlgebra.coeff_add, add_apply, LaurentPolynomial.coeff_mul_T,
      LaurentPolynomial.coeff_mul_T, ihm (by omega), ihm (by omega), add_zero]

private lemma coeff_laurent_pow_top (k : ℕ) :
    ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) ^ k).coeff (k : ℤ) =
      1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_add, AddMonoidAlgebra.coeff_add, add_apply, LaurentPolynomial.coeff_mul_T,
      LaurentPolynomial.coeff_mul_T, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, ih,
      coeff_laurent_pow_eq_zero_of_gt k (by omega), add_zero]

private lemma coeff_eval_chebyshevGen_top (p : Polynomial ℤ) :
    ((chebyshevFixedHom p : LaurentPolynomial ℤ)).coeff (p.natDegree : ℤ) = p.leadingCoeff := by
  rw [coe_chebyshevFixedHom_eq_eval, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
    AddMonoidAlgebra.coeff_add, add_apply, AddMonoidAlgebra.coeff_sum]
  have hsum :
      (∑ i ∈ Finset.range p.natDegree,
        ((Int.castRingHom (LaurentPolynomial ℤ) (p.coeff i)) *
          (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ i).coeff) (p.natDegree : ℤ) = 0 := by
    rw [sum_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have him : i < p.natDegree := Finset.mem_range.mp hi
    have hcast : Int.castRingHom (LaurentPolynomial ℤ) (p.coeff i) =
        LaurentPolynomial.C (p.coeff i) := by
      simp [LaurentPolynomial.C, AddMonoidAlgebra.singleZeroRingHom]
    rw [hcast, ← LaurentPolynomial.smul_eq_C_mul, AddMonoidAlgebra.coeff_smul,
      smul_apply, coeff_laurent_pow_eq_zero_of_gt i (by omega), smul_zero]
  have htop :
      ((Int.castRingHom (LaurentPolynomial ℤ) (p.coeff p.natDegree)) *
        (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ p.natDegree).coeff
        (p.natDegree : ℤ) = p.leadingCoeff := by
    have hcast : Int.castRingHom (LaurentPolynomial ℤ) (p.coeff p.natDegree) =
        LaurentPolynomial.C (p.coeff p.natDegree) := by
      simp [LaurentPolynomial.C, AddMonoidAlgebra.singleZeroRingHom]
    rw [hcast, ← LaurentPolynomial.smul_eq_C_mul, AddMonoidAlgebra.coeff_smul,
      smul_apply, coeff_laurent_pow_top, smul_eq_mul, mul_one, Polynomial.leadingCoeff]
  rw [hsum, zero_add, htop]

/-- `chebyshevFixedHom : Polynomial ℤ →+* laurentInvFixed` is injective. -/
theorem chebyshevFixedHom_injective : Function.Injective chebyshevFixedHom := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  have htop := coeff_eval_chebyshevGen_top p
  rw [hp, ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero,
    Pi.zero_apply] at htop
  exact Polynomial.leadingCoeff_ne_zero.mpr hp0 htop.symm

/-- `chebyshevFixedHom : Polynomial ℤ →+* laurentInvFixed` is surjective. -/
theorem chebyshevFixedHom_surjective : Function.Surjective chebyshevFixedHom := by
  intro f
  obtain ⟨q, hq⟩ := (LaurentPolynomial.invert_eq_self_iff_exists_eval₂ f.val).mp f.property
  refine ⟨q, Subtype.ext ?_⟩
  rw [coe_chebyshevFixedHom_eq_eval,
    RingHom.ext_int (Int.castRingHom (LaurentPolynomial ℤ)) LaurentPolynomial.C, hq]

/-- Explicit ring isomorphism `Polynomial ℤ ≃+* laurentInvFixed` sending $X \mapsto T_1 + T_{-1}$.
-/
@[expose]
noncomputable def chebyshevFixedEquiv : Polynomial ℤ ≃+* laurentInvFixed :=
  RingEquiv.ofBijective chebyshevFixedHom
    ⟨chebyshevFixedHom_injective, chebyshevFixedHom_surjective⟩

/-- Forward map of `chebyshevFixedEquiv` agrees with `chebyshevFixedHom`. -/
@[simp, grind =]
theorem chebyshevFixedEquiv_apply (p : Polynomial ℤ) :
    chebyshevFixedEquiv p = chebyshevFixedHom p := rfl

/-- `chebyshevFixedEquiv` sends `Polynomial.X` to `chebyshevGen` ($T_1 + T_{-1}$). -/
@[grind =]
theorem chebyshevFixedEquiv_X : chebyshevFixedEquiv Polynomial.X = chebyshevGen :=
  chebyshevFixedHom_X

/-- The Chebyshev `PreLambdaRing` structure on `Polynomial ℤ`, transported from the $C_2$-fixed
subring `laurentInvFixed` of the toric $\Lambda$-ring `LaurentPolynomial ℤ`. -/
@[expose, instance_reducible]
noncomputable def chebyshevPreLambdaRing : PreLambdaRing (Polynomial ℤ) :=
  @transport laurentInvFixed (Polynomial ℤ) _ _ laurentInvFixedPreLambdaRing
    chebyshevFixedEquiv.symm

/-- The Chebyshev pre-$\lambda$-ring `Polynomial ℤ` is an Adams $\lambda$-ring. -/
theorem chebyshevIsAdamsLambdaRing :
    @IsAdamsLambdaRing (Polynomial ℤ) _ chebyshevPreLambdaRing :=
  @transportIsAdamsLambdaRing _ _ _ _ laurentInvFixedPreLambdaRing
    laurentInvFixedIsAdamsLambdaRing chebyshevFixedEquiv.symm

/-- On the Chebyshev $\Lambda$-ring `Polynomial ℤ`, the $m$-th Adams operation sends $X$ to the
$m$-th Dickson polynomial of the first kind $D_m(X, 1)$ (`Polynomial.dickson 1 1 m`) for every
$m \ge 1$. -/
theorem chebyshev_adamsOp_X (m : ℕ) (hm : 1 ≤ m) :
    @PreLambdaRing.adamsOp (Polynomial ℤ) _ chebyshevPreLambdaRing m Polynomial.X =
      Polynomial.dickson 1 (1 : ℤ) m := by
  apply chebyshevFixedEquiv.injective
  have h1 :
      @PreLambdaRing.adamsOp (Polynomial ℤ) _ chebyshevPreLambdaRing m Polynomial.X =
        chebyshevFixedEquiv.symm
          (@PreLambdaRing.adamsOp laurentInvFixed _ laurentInvFixedPreLambdaRing m
            (chebyshevFixedEquiv Polynomial.X)) := by
    simpa only [RingEquiv.symm_symm] using
      @transport_adamsOp laurentInvFixed (Polynomial ℤ) _ _ laurentInvFixedPreLambdaRing
        chebyshevFixedEquiv.symm m Polynomial.X
  rw [h1, RingEquiv.apply_symm_apply, chebyshevFixedEquiv_X, chebyshevFixedEquiv_apply]
  apply Subtype.ext
  rw [coe_chebyshevFixedHom_dickson,
    @coe_subringPreLambdaRing_adamsOp (LaurentPolynomial ℤ) _ toricLaurentPreLambdaRing
      laurentInvFixed laurentInvFixed_lambda_mem m chebyshevGen,
    coe_chebyshevGen]
  let _ : PreLambdaRing (LaurentPolynomial ℤ) := toricLaurentPreLambdaRing
  rw [PreLambdaRing.adamsOp_add, toricLaurent_adamsOp_T m hm 1, toricLaurent_adamsOp_T m hm (-1),
    mul_one, mul_neg_one]

/-- Over any commutative ring $R$ in which $2$ is invertible, the first-kind Dickson polynomial
satisfies $D_m(2 z, 1) = 2 T_m(z)$, matching Mathlib's `Polynomial.Chebyshev.T`. -/
theorem dickson_one_one_eval_two_mul {R : Type*} [CommRing R] [Invertible (2 : R)] (m : ℕ)
    (z : R) :
    (Polynomial.dickson 1 (1 : R) m).eval (2 * z) = 2 * (Polynomial.Chebyshev.T R m).eval z := by
  rw [Polynomial.dickson_one_one_eq_chebyshev_T R m, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← mul_assoc,
    invOf_mul_self, one_mul]

end Chebyshev

/-! ### Perfect and Perfectly Covered $\Lambda$-Rings -/

section Perfection

/-- An Adams $\lambda$-ring $R$ is *perfect* if every positive-index Adams ring endomorphism
$\psi^m : R \to+* R$ ($m \ge 1$) is bijective. -/
class IsPerfectLambdaRing (R : Type*) [CommRing R] [PreLambdaRing R] [IsAdamsLambdaRing R] :
    Prop where
  /-- Every positive-index Adams ring endomorphism is bijective. -/
  bijective_adamsRingHom : ∀ (m : ℕ) (hm : 1 ≤ m),
    Function.Bijective (PreLambdaRing.adamsRingHom (R := R) hm)

/-- Characterization of `IsPerfectLambdaRing R`. -/
theorem isPerfectLambdaRing_iff (R : Type*) [CommRing R] [PreLambdaRing R] [IsAdamsLambdaRing R] :
    IsPerfectLambdaRing R ↔
      ∀ (m : ℕ) (hm : 1 ≤ m), Function.Bijective (PreLambdaRing.adamsRingHom (R := R) hm) :=
  ⟨fun h ↦ h.bijective_adamsRingHom, fun h ↦ ⟨h⟩⟩

/-- An Adams $\lambda$-ring $R$ is *perfectly covered* if every positive-index Adams ring
endomorphism $\psi^m : R \to+* R$ ($m \ge 1$) is faithfully flat (`RingHom.FaithfullyFlat`). -/
class IsPerfectlyCoveredLambdaRing (R : Type*) [CommRing R] [PreLambdaRing R]
    [IsAdamsLambdaRing R] : Prop where
  /-- Every positive-index Adams ring endomorphism is faithfully flat. -/
  faithfullyFlat_adamsRingHom : ∀ (m : ℕ) (hm : 1 ≤ m),
    (PreLambdaRing.adamsRingHom (R := R) hm).FaithfullyFlat

/-- Characterization of `IsPerfectlyCoveredLambdaRing R`. -/
theorem isPerfectlyCoveredLambdaRing_iff (R : Type*) [CommRing R] [PreLambdaRing R]
    [IsAdamsLambdaRing R] :
    IsPerfectlyCoveredLambdaRing R ↔
      ∀ (m : ℕ) (hm : 1 ≤ m), (PreLambdaRing.adamsRingHom (R := R) hm).FaithfullyFlat :=
  ⟨fun h ↦ h.faithfullyFlat_adamsRingHom, fun h ↦ ⟨h⟩⟩

/-- Every perfect $\Lambda$-ring is perfectly covered. -/
theorem IsPerfectLambdaRing.isPerfectlyCovered {R : Type*} [CommRing R] [PreLambdaRing R]
    [IsAdamsLambdaRing R] [IsPerfectLambdaRing R] : IsPerfectlyCoveredLambdaRing R :=
  ⟨fun m hm ↦ RingHom.FaithfullyFlat.of_bijective
    (IsPerfectLambdaRing.bijective_adamsRingHom m hm)⟩

/-- Perfection transports along any ring equivalence `e : R ≃+* S`. -/
theorem isPerfectLambdaRing_transport {R S : Type*} [CommRing R] [CommRing S] [PreLambdaRing R]
    [IsAdamsLambdaRing R] (e : R ≃+* S) [IsPerfectLambdaRing R] :
    @IsPerfectLambdaRing S _ (transport e) (transportIsAdamsLambdaRing e) := by
  let _ : PreLambdaRing S := transport e
  let _ : IsAdamsLambdaRing S := transportIsAdamsLambdaRing e
  refine ⟨fun m hm ↦ ?_⟩
  have hfn : (PreLambdaRing.adamsRingHom (R := S) hm : S → S) =
      e ∘ (PreLambdaRing.adamsRingHom (R := R) hm) ∘ e.symm := funext fun y ↦ by
    simp only [Function.comp_apply, PreLambdaRing.adamsRingHom_apply]
    exact transport_adamsOp e m y
  rw [hfn]
  exact e.bijective.comp ((IsPerfectLambdaRing.bijective_adamsRingHom (R := R) m hm).comp
    e.symm.bijective)

/-- Positive nontrivial witness: $\mathbb{Z}$ with its canonical binomial $\Lambda$-structure is
perfect. -/
theorem isPerfectLambdaRing_int :
    @IsPerfectLambdaRing ℤ _ intPreLambdaRing intIsAdamsLambdaRing := by
  let _ : PreLambdaRing ℤ := intPreLambdaRing
  let _ : IsAdamsLambdaRing ℤ := intIsAdamsLambdaRing
  refine ⟨fun m hm ↦ ?_⟩
  have hid : (PreLambdaRing.adamsRingHom (R := ℤ) hm : ℤ → ℤ) = id := funext fun x ↦ by
    rw [PreLambdaRing.adamsRingHom_apply]
    exact int_adamsOp m hm x
  rw [hid]
  exact Function.bijective_id

/-- Positive nontrivial witness: the toric $\Lambda$-ring `AddMonoidAlgebra ℤ ℚ` is perfect. -/
theorem isPerfectLambdaRing_toric_rat :
    @IsPerfectLambdaRing (AddMonoidAlgebra ℤ ℚ) _ (toricPreLambdaRing ℚ)
      (toricIsAdamsLambdaRing ℚ) := by
  let _ : PreLambdaRing (AddMonoidAlgebra ℤ ℚ) := toricPreLambdaRing ℚ
  let _ : IsAdamsLambdaRing (AddMonoidAlgebra ℤ ℚ) := toricIsAdamsLambdaRing ℚ
  refine ⟨fun m hm ↦ ?_⟩
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let e : ℚ ≃+ ℚ :=
    { toFun := fun q ↦ m • q
      invFun := fun q ↦ (m : ℚ)⁻¹ * q
      left_inv := fun q ↦ by simp [nsmul_eq_mul, inv_mul_cancel_left₀ hm0]
      right_inv := fun q ↦ by simp [nsmul_eq_mul, mul_inv_cancel_left₀ hm0]
      map_add' := fun a b ↦ nsmul_add a b m }
  have hhom : PreLambdaRing.adamsRingHom (R := AddMonoidAlgebra ℤ ℚ) hm =
      (AddMonoidAlgebra.mapDomainRingEquiv ℤ e).toRingHom := by
    rw [toric_adamsRingHom_eq_mapDomainRingHom m hm, AddMonoidAlgebra.toRingHom_mapDomainRingEquiv]
    rfl
  rw [hhom]
  exact (AddMonoidAlgebra.mapDomainRingEquiv ℤ e).bijective

/-- Negative nontrivial witness: the toric $\Lambda$-ring on `Polynomial ℤ` is not perfect,
because $X$ is not in the image of $\psi^2$ ($f(X^2)$ has vanishing coefficient at $X^1$). -/
theorem not_isPerfectLambdaRing_toricPolynomial :
    ¬ @IsPerfectLambdaRing (Polynomial ℤ) _ toricPolynomialPreLambdaRing
        toricPolynomialIsAdamsLambdaRing := by
  let _ : PreLambdaRing (Polynomial ℤ) := toricPolynomialPreLambdaRing
  let _ : IsAdamsLambdaRing (Polynomial ℤ) := toricPolynomialIsAdamsLambdaRing
  intro hperf
  obtain ⟨p, hp⟩ := (hperf.bijective_adamsRingHom 2 (by omega)).2 Polynomial.X
  have hcomp : ∀ q : Polynomial ℤ,
      PreLambdaRing.adamsRingHom (R := Polynomial ℤ) (by omega : 1 ≤ 2) q =
        q.comp (Polynomial.X ^ 2) := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add, Polynomial.add_comp, hf, hg]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
      have hC : PreLambdaRing.adamsRingHom (R := Polynomial ℤ) (by omega : 1 ≤ 2)
          (Polynomial.C a) = Polynomial.C a := by
        have hca : (Polynomial.C a : Polynomial ℤ) = (a : Polynomial ℤ) :=
          (Polynomial.C_eq_intCast a).symm
        rw [hca, map_intCast]
      rw [hC, PreLambdaRing.adamsRingHom_apply, toricPolynomial_adamsOp_X_pow 2 (by omega) n,
        pow_mul]
  rw [hcomp p] at hp
  have hcoeff := congrArg (fun f : Polynomial ℤ ↦ f.coeff 1) hp
  have h0 : (p.comp (Polynomial.X ^ 2)).coeff 1 = 0 := by
    rw [Polynomial.comp_eq_sum_left, Polynomial.coeff_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    dsimp only
    rw [← pow_mul, Polynomial.coeff_C_mul_X_pow]
    exact ite_eq_right (by omega)
  rw [h0, Polynomial.coeff_X_one] at hcoeff
  omega

end Perfection

end LambdaRing

end PaperLib
