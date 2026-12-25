module

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Radical

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.Finiteness
import Mathlib.Order.Atoms.Finite
import Mathlib.Order.LatticeIntervals
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Cauchy $q$-Binomial Product Identity, Subspace Lattice Möbius Function, and Inversion Applications

This module develops the Cauchy–Rothe $q$-binomial product identity, Philip Hall's closed formula
for the Möbius function and Euler characteristic of the subspace lattice of a finite-dimensional
vector space over a finite division ring, Hall's atom-join, coatom-meet, and `Order.radical`
Möbius vanishing theorems on locally finite complete lattices, and exact subspace Möbius inversion
counting applications, proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- **Cauchy–Rothe $q$-binomial product and alternating sums**: over any commutative ring $R$, the
  generating product $\prod_{j=0}^{n-1} (1 - q^j x) = \prod_{j=0}^{n-1} (1 - x q^j)$ expands as
  $\sum_{k=0}^n (-1)^k q^{\binom{k}{2}} \binom{n}{k}_q x^k$
  (`Finset.prod_one_sub_pow_mul_eq_sum_qBinom`, `Finset.prod_one_sub_mul_pow_eq_sum_qBinom`);
  specializing the universal identity over $\mathbb{Z}[X]$ at $x = 1$ and pushing forward along
  $\mathbb{Z}[X] \to R$ yields both
  $\sum_{k=0}^n (-1)^k q^{\binom{k}{2}} \binom{n}{k}_q = [n = 0]$
  (`Finset.sum_alternating_pow_choose_two_qBinom`) and its dual-sign reflection
  $\sum_{k=0}^n (-1)^{n-k} q^{\binom{n-k}{2}} \binom{n}{k}_q = [n = 0]$
  (`Finset.sum_alternating_sub_pow_choose_two_qBinom`) over any associative unital ring $R$.
- **Hall's Möbius function on finite-dimensional subspace lattices**: every finitely generated
  module over a finite semiring has a locally finite submodule lattice
  (`Submodule.instLocallyFiniteOrderOfFinite`, scoped to `Submodule`), and for any finite division
  ring $F$ of cardinality $q = \mathrm{Nat.card}\, F$, finite-dimensional left $F$-vector space
  $V$, and associative unital ring $\mathbb{k}$, the Möbius function on `Submodule F V` is
  $\mu_{\mathbb{k}}(U, W) = (-1)^d q^{\binom{d}{2}}$ for $U \le W$ of codimension
  $d = \dim_F W - \dim_F U$ and $0$ otherwise (`IncidenceAlgebra.mu_submodule_apply`,
  `IncidenceAlgebra.mu_submodule_of_le`), with Euler characteristic
  $\chi_{\mathbb{k}}(\mathrm{Submodule}\, F\, V) = (-1)^{\dim_F V} q^{\binom{\dim_F V}{2}}$
  (`IncidenceAlgebra.eulerChar_submodule`).
- **Hall's atom-join, coatom-meet, and `Order.radical` Möbius vanishing**: in any locally finite
  complete lattice $\alpha$ and associative unital ring $\mathbb{k}$, localizing Weisner's theorem
  to closed intervals shows $\mu_{\mathbb{k}}(\bot, x) = 0$ whenever $x$ is not the supremum of the
  atoms below it (`IncidenceAlgebra.mu_bot_eq_zero_of_sSup_atoms_ne`, and in particular whenever
  $x \not\le \bigsqcup \{a \mid \mathrm{IsAtom}\, a\}$,
  `IncidenceAlgebra.mu_bot_eq_zero_of_not_le_sSup_atoms`); order duality yields
  $\mu_{\mathbb{k}}(x, \top) = 0$ whenever $x$ is not the infimum of the coatoms above it
  (`IncidenceAlgebra.mu_top_eq_zero_of_sInf_coatoms_ne`), and in particular whenever
  $\mathrm{Order.radical}\, \alpha \not\le x$ (`IncidenceAlgebra.mu_top_eq_zero_of_not_radical_le`).
- **Subspace Möbius inversion counting applications**: applying incidence-algebra Möbius inversion
  with `IncidenceAlgebra.mu ℤ` on `Submodule F V` yields exact integer formulas for the number of
  $\iota$-indexed tuples spanning a prescribed subspace $U$ (`Submodule.natCard_span_range_eq`),
  the number of matrices `M : Matrix ρ ι F` with prescribed column space `U`
  (`Matrix.natCard_colSpan_eq`), and the number of $v$-dimensional subspaces $W \le V$ joining with
  $U$ to $\top$ (`Submodule.natCard_sup_eq_top_and_finrank_eq`).
- **Concrete non-vacuity and sharpness witnesses**: exact evaluation
  $\chi_{\mathbb{Z}}(\mathrm{Submodule}\, \mathbb{F}_2\, \mathbb{F}_2^3) = -8$
  (`IncidenceAlgebra.eulerChar_submodule_zmod_two_fin_three`) and radical-vanishing sharpness on
  `Fin 3`, where $\mathrm{Order.radical}\,(\mathrm{Fin}\, 3) = 1 \not\le 0$ forces
  $\mu_{\mathbb{Z}}(0, 2) = 0$ while $\mu_{\mathbb{Z}}(1, 2) = -1 \ne 0$
  (`Order.radical_fin_three`, `IncidenceAlgebra.mu_fin_three_zero_two`,
  `IncidenceAlgebra.mu_fin_three_one_two`).

## Main declarations

- `Finset.prod_one_sub_pow_mul_eq_sum_qBinom`, `Finset.prod_one_sub_mul_pow_eq_sum_qBinom`,
  `Finset.sum_alternating_pow_choose_two_qBinom`,
  `Finset.sum_alternating_sub_pow_choose_two_qBinom`: Cauchy–Rothe $q$-binomial product identities
  over commutative rings and alternating Gaussian binomial vanishing over arbitrary rings.
- `Submodule.instLocallyFiniteOrderOfFinite`, `IncidenceAlgebra.mu_submodule_apply`,
  `IncidenceAlgebra.mu_submodule_of_le`, `IncidenceAlgebra.eulerChar_submodule`: scoped locally
  finite order instance and Hall's Möbius and Euler characteristic formulas on finite-dimensional
  subspace lattices over finite division rings.
- `IncidenceAlgebra.mu_bot_eq_zero_of_sSup_atoms_ne`,
  `IncidenceAlgebra.mu_bot_eq_zero_of_not_le_sSup_atoms`,
  `IncidenceAlgebra.mu_top_eq_zero_of_sInf_coatoms_ne`,
  `IncidenceAlgebra.mu_top_eq_zero_of_not_radical_le`: Hall's atom-join, coatom-meet, and
  `Order.radical` Möbius vanishing theorems on locally finite complete lattices.
- `Submodule.natCard_span_range_eq`, `Matrix.natCard_colSpan_eq`,
  `Submodule.natCard_sup_eq_top_and_finrank_eq`: spanning-tuple, column-space, and join-complement
  enumeration formulas via incidence-algebra Möbius inversion.
- `IncidenceAlgebra.eulerChar_submodule_zmod_two_fin_three`, `Order.radical_fin_three`,
  `IncidenceAlgebra.mu_fin_three_zero_two`, `IncidenceAlgebra.mu_fin_three_one_two`: concrete
  subspace Euler characteristic and radical-vanishing sharpness witnesses.

## References

- P. Hall, *The Eulerian functions of a group*, Quart. J. Math. **os-7** (1936), 134–151,
  doi:10.1093/qmath/os-7.1.134.
- G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius Functions*,
  Z. Wahrscheinlichkeitstheorie und Verwandte Gebiete **2** (1964), 340–368,
  doi:10.1007/bf00531932.
- R. P. Stanley, *Binomial posets, Möbius inversion, and permutation enumeration*,
  J. Combin. Theory Ser. A **20** (1976), 336–356, doi:10.1016/0097-3165(76)90028-5.
- [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012], 2nd ed., Cambridge Studies
  in Advanced Mathematics **49**, Cambridge University Press (2012), ISBN 978-1-107-60262-5.
* Gregory M Constantine, *The Moebius function on the lattice of normal subgroups*,
  arXiv:2501.18079 (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Cauchy–Rothe $q$-binomial product identity and alternating vanishing -/

namespace Finset

section CauchyQBinomialCommRing

variable {R : Type*} [CommRing R]

/-- **Cauchy–Rothe $q$-binomial product identity**: over any commutative ring $R$, for all
$q, x \in R$ and $n \in \mathbb{N}$,
$\prod_{j=0}^{n-1} (1 - q^j x) = \sum_{k=0}^n (-1)^k q^{\binom{k}{2}} \binom{n}{k}_q x^k$. -/
theorem prod_one_sub_pow_mul_eq_sum_qBinom (q x : R) (n : ℕ) :
    ∏ j ∈ Finset.range n, (1 - q ^ j * x) =
      ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * q ^ k.choose 2 * qBinom q n k * x ^ k := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ', pow_zero, one_mul]
    have hshift :
        ∏ j ∈ Finset.range n, (1 - q ^ (j + 1) * x) =
          ∏ j ∈ Finset.range n, (1 - q ^ j * (q * x)) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [pow_succ, mul_assoc]
    rw [hshift, ih (q * x)]
    let A : ℕ → R := fun k ↦ (-1 : R) ^ k * q ^ (k.choose 2 + k) * qBinom q n k
    have hA :
        ∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ k * q ^ k.choose 2 * qBinom q n k * (q * x) ^ k =
          ∑ k ∈ Finset.range (n + 1), A k * x ^ k :=
      Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [A]
        rw [mul_pow, pow_add]
        ring
    have hAn : A (n + 1) * x ^ (n + 1) = 0 := by
      simp [A, qBinom_eq_zero_of_lt q (Nat.lt_succ_self n)]
    have hsplit :
        ∑ k ∈ Finset.range (n + 1), A k * x ^ k =
          1 + ∑ k ∈ Finset.range (n + 1), A (k + 1) * x ^ (k + 1) := by
      have h1 :
          ∑ k ∈ Finset.range (n + 2), A k * x ^ k =
            ∑ k ∈ Finset.range (n + 1), A k * x ^ k := by
        rw [Finset.sum_range_succ, hAn, add_zero]
      rw [← h1, Finset.sum_range_succ', add_comm]
      simp [A]
    have hc0 : Nat.choose 0 2 = 0 := rfl
    rw [hA, mul_sub, mul_one, Finset.sum_mul, hsplit, add_sub_assoc, ← Finset.sum_sub_distrib]
    conv_rhs => rw [Finset.sum_range_succ', add_comm]
    simp only [pow_zero, hc0, qBinom_zero_right, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hch : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    dsimp only [A]
    rw [qBinom_succ_succ, pow_add q ((k + 1).choose 2) (k + 1), hch, pow_succ (-1 : R),
      pow_succ x k]
    ring

/-- Right-power variant of the Cauchy–Rothe $q$-binomial product identity over any commutative ring
$R$: $\prod_{j=0}^{n-1} (1 - x q^j) = \sum_{k=0}^n (-1)^k q^{\binom{k}{2}} \binom{n}{k}_q x^k$. -/
theorem prod_one_sub_mul_pow_eq_sum_qBinom (q x : R) (n : ℕ) :
    ∏ j ∈ Finset.range n, (1 - x * q ^ j) =
      ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * q ^ k.choose 2 * qBinom q n k * x ^ k := by
  simp_rw [mul_comm x (q ^ _)]
  exact prod_one_sub_pow_mul_eq_sum_qBinom q x n

end CauchyQBinomialCommRing

section CauchyQBinomialRing

/-- Alternating Gaussian $q$-binomial vanishing identity over any associative unital ring $R$: for
all $q \in R$ and $n \in \mathbb{N}$,
$\sum_{k=0}^n (-1)^k q^{\binom{k}{2}} \binom{n}{k}_q$ equals $1$ if $n = 0$ and $0$ otherwise. -/
theorem sum_alternating_pow_choose_two_qBinom {R : Type*} [Ring R] (q : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * q ^ k.choose 2 * qBinom q n k =
      if n = 0 then 1 else 0 := by
  let φ : Polynomial ℤ →+* R :=
    Polynomial.eval₂RingHom' (Int.castRingHom R) q fun c ↦ Int.cast_commute c q
  have huniv := congr_arg φ (prod_one_sub_pow_mul_eq_sum_qBinom (Polynomial.X : Polynomial ℤ) 1 n)
  have hrhs :
      φ (∑ k ∈ Finset.range (n + 1),
          (-1 : Polynomial ℤ) ^ k * (Polynomial.X : Polynomial ℤ) ^ k.choose 2 *
            qBinom (Polynomial.X : Polynomial ℤ) n k * 1 ^ k) =
        ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * q ^ k.choose 2 * qBinom q n k := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [one_pow, mul_one, map_mul, map_pow, map_neg, map_one, RingHom.map_qBinom]
    have hX : φ Polynomial.X = q := Polynomial.eval₂_X (Int.castRingHom R) q
    rw [hX]
  rw [hrhs] at huniv
  rw [← huniv]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn)), map_zero,
      ite_eq_right hn]
    simp

/-- Dual-sign alternating Gaussian $q$-binomial vanishing identity over any associative unital ring
$R$: for all $q \in R$ and $n \in \mathbb{N}$,
$\sum_{k=0}^n (-1)^{n - k} q^{\binom{n - k}{2}} \binom{n}{k}_q$ equals $1$ if $n = 0$ and $0$
otherwise. -/
theorem sum_alternating_sub_pow_choose_two_qBinom {R : Type*} [Ring R] (q : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * q ^ (n - k).choose 2 * qBinom q n k =
      if n = 0 then 1 else 0 := by
  rw [← Finset.sum_range_reflect (fun k ↦ (-1 : R) ^ (n - k) * q ^ (n - k).choose 2 *
    qBinom q n k) (n + 1)]
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans
    (sum_alternating_pow_choose_two_qBinom q n)
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hkn, qBinom_symm q hkn]

end CauchyQBinomialRing

end Finset

/-! ### 2. Hall's Möbius function on finite-dimensional subspace lattices -/

namespace Submodule

noncomputable section

/-- For any finitely generated module $M$ over a finite semiring $R$ (in particular, any
finite-dimensional vector space over a finite division ring), the submodule lattice
`Submodule R M` is a locally finite order. Scoped to `Submodule` to avoid introducing an orphan
global instance. -/
scoped instance instLocallyFiniteOrderOfFinite {R M : Type*} [Semiring R]
    [Finite R] [AddCommMonoid M] [Module R M] [Module.Finite R M] :
    LocallyFiniteOrder (Submodule R M) := by
  have : Finite M := Module.finite_of_finite R
  have : Fintype (Submodule R M) := Fintype.ofFinite _
  exact @Fintype.toLocallyFiniteOrder _ _ _ (Classical.decRel _) (Classical.decRel _)

end

end Submodule

namespace IncidenceAlgebra

section SubmoduleMobius

variable (𝕜 : Type*) {F V : Type*} [Ring 𝕜] [DivisionRing F] [Finite F] [AddCommGroup V]
  [Module F V] [FiniteDimensional F V] [LocallyFiniteOrder (Submodule F V)]
  [DecidableEq (Submodule F V)]

/-- **Hall's subspace-lattice Möbius formula**: over a finite division ring $F$ of cardinality
$q = \mathrm{Nat.card}\, F$, a finite-dimensional left $F$-vector space $V$, and any associative
unital ring $\mathbb{k}$, the Möbius function on `Submodule F V` evaluates at $U, W \le V$ to
$(-1)^{\dim_F W - \dim_F U} q^{\binom{\dim_F W - \dim_F U}{2}}$ when $U \le W$, and $0$
otherwise. -/
theorem mu_submodule_apply (U W : Submodule F V) [Decidable (U ≤ W)] :
    mu 𝕜 U W =
      if U ≤ W then
        (-1 : 𝕜) ^ (Module.finrank F W - Module.finrank F U) *
          (Nat.card F : 𝕜) ^ (Module.finrank F W - Module.finrank F U).choose 2
      else 0 := by
  let : DecidableLE (Submodule F V) := Classical.decRel _
  let ν : IncidenceAlgebra 𝕜 (Submodule F V) :=
    { toFun := fun A B ↦
        if A ≤ B then
          (-1 : 𝕜) ^ (Module.finrank F B - Module.finrank F A) *
            (Nat.card F : 𝕜) ^ (Module.finrank F B - Module.finrank F A).choose 2
        else 0
      eq_zero_of_not_le' := fun _ _ h ↦ ite_eq_right h }
  suffices hν : (mu 𝕜 : IncidenceAlgebra 𝕜 (Submodule F V)) = ν by
    exact (congr_fun (DFunLike.congr_fun hν U) W).trans (by dsimp [ν]; congr)
  symm
  refine left_inv_eq_right_inv ?_ zeta_mul_mu
  ext A C hAC
  rw [mul_apply, one_apply]
  have hzeta :
      ∑ B ∈ Finset.Icc A C, ν A B * zeta 𝕜 B C =
        ∑ B ∈ Finset.Icc A C,
          (-1 : 𝕜) ^ (Module.finrank F B - Module.finrank F A) *
            (Nat.card F : 𝕜) ^ (Module.finrank F B - Module.finrank F A).choose 2 := by
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    obtain ⟨hAB, hBC⟩ := Finset.mem_Icc.mp hB
    simp [ν, hAB, hBC]
  rw [hzeta]
  set d := Module.finrank F C - Module.finrank F A
  have hmaps :
      ∀ B ∈ Finset.Icc A C, Module.finrank F B - Module.finrank F A ∈ Finset.range (d + 1) := by
    intro B hB
    obtain ⟨hAB, hBC⟩ := Finset.mem_Icc.mp hB
    have hle1 : Module.finrank F A ≤ Module.finrank F B := Submodule.finrank_mono hAB
    have hle2 : Module.finrank F B ≤ Module.finrank F C := Submodule.finrank_mono hBC
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F
  cases nonempty_fintype V
  have hfib :
      ∑ k ∈ Finset.range (d + 1),
          ∑ B ∈ (Finset.Icc A C).filter
              (fun B : Submodule F V ↦ Module.finrank F B - Module.finrank F A = k),
            (-1 : 𝕜) ^ (Module.finrank F B - Module.finrank F A) *
              (Nat.card F : 𝕜) ^ (Module.finrank F B - Module.finrank F A).choose 2 =
        ∑ k ∈ Finset.range (d + 1),
          (-1 : 𝕜) ^ k * (Nat.card F : 𝕜) ^ k.choose 2 * qBinom (Nat.card F : 𝕜) d k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst :
        ∑ B ∈ (Finset.Icc A C).filter
            (fun B : Submodule F V ↦ Module.finrank F B - Module.finrank F A = k),
            (-1 : 𝕜) ^ (Module.finrank F B - Module.finrank F A) *
              (Nat.card F : 𝕜) ^ (Module.finrank F B - Module.finrank F A).choose 2 =
          ∑ _B ∈ (Finset.Icc A C).filter
              (fun B : Submodule F V ↦ Module.finrank F B - Module.finrank F A = k),
            ((-1 : 𝕜) ^ k * (Nat.card F : 𝕜) ^ k.choose 2) := by
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      rw [(Finset.mem_filter.mp hB).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, (Nat.cast_commute _ _).eq]
    congr 1
    let : DecidablePred
        (fun B : Submodule F V ↦ A ≤ B ∧ B ≤ C ∧ Module.finrank F B = Module.finrank F A + k) :=
      Classical.decPred _
    have hset :
        (Finset.Icc A C).filter
            (fun B : Submodule F V ↦ Module.finrank F B - Module.finrank F A = k) =
          Finset.univ.filter
            (fun B : Submodule F V ↦
              A ≤ B ∧ B ≤ C ∧ Module.finrank F B = Module.finrank F A + k) := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_univ, true_and]
      refine ⟨fun ⟨⟨hAB, hBC⟩, hk⟩ ↦ ⟨hAB, hBC, ?_⟩, fun ⟨hAB, hBC, hk⟩ ↦ ⟨⟨hAB, hBC⟩, by omega⟩⟩
      have hle : Module.finrank F A ≤ Module.finrank F B := Submodule.finrank_mono hAB
      omega
    rw [hset, Submodule.card_le_and_le_and_finrank_eq hAC k, ← Nat.card_eq_fintype_card]
    exact RingHom.map_qBinom (Nat.castRingHom 𝕜) (Nat.card F) d k
  rw [hfib, Finset.sum_alternating_pow_choose_two_qBinom]
  have hd0 : d = 0 ↔ A = C := by
    refine ⟨fun hd ↦ Submodule.eq_of_le_of_finrank_eq hAC ?_, fun h ↦ by subst h; simp [d]⟩
    have hle : Module.finrank F A ≤ Module.finrank F C := Submodule.finrank_mono hAC
    omega
  simp [hd0]

/-- Evaluation of `IncidenceAlgebra.mu` on nested subspaces $U \le W$ of a finite-dimensional
vector space over a finite division ring. -/
theorem mu_submodule_of_le {U W : Submodule F V} (hUW : U ≤ W) :
    mu 𝕜 U W =
      (-1 : 𝕜) ^ (Module.finrank F W - Module.finrank F U) *
        (Nat.card F : 𝕜) ^ (Module.finrank F W - Module.finrank F U).choose 2 := by
  let : Decidable (U ≤ W) := Classical.propDecidable _
  rw [mu_submodule_apply, ite_eq_left hUW]

/-- The Euler characteristic $\chi_{\mathbb{k}}(\mathrm{Submodule}\, F\, V) = \mu_{\mathbb{k}}(\bot,
\top)$ of the subspace lattice of a finite-dimensional left vector space $V$ over a finite division
ring $F$ is $(-1)^{\dim_F V} (\mathrm{Nat.card}\, F)^{\binom{\dim_F V}{2}}$. -/
theorem eulerChar_submodule :
    eulerChar 𝕜 (Submodule F V) =
      (-1 : 𝕜) ^ Module.finrank F V * (Nat.card F : 𝕜) ^ (Module.finrank F V).choose 2 := by
  calc eulerChar 𝕜 (Submodule F V)
      = mu 𝕜 (⊥ : Submodule F V) ⊤ := rfl
    _ = (-1 : 𝕜) ^ (Module.finrank F (⊤ : Submodule F V) -
          Module.finrank F (⊥ : Submodule F V)) *
          (Nat.card F : 𝕜) ^
            (Module.finrank F (⊤ : Submodule F V) -
              Module.finrank F (⊥ : Submodule F V)).choose 2 :=
        mu_submodule_of_le 𝕜 bot_le
    _ = (-1 : 𝕜) ^ Module.finrank F V * (Nat.card F : 𝕜) ^ (Module.finrank F V).choose 2 := by
        rw [finrank_top, finrank_bot, Nat.sub_zero]

end SubmoduleMobius

/-! ### 3. Hall's atom-join, coatom-meet, and `Order.radical` Möbius vanishing -/

section HallRadicalVanishing

variable {𝕜 α : Type*} [Ring 𝕜] [CompleteLattice α] [LocallyFiniteOrder α] [DecidableEq α]

/-- **Hall's atom-join Möbius vanishing theorem**: in any locally finite complete lattice $\alpha$
and associative unital ring $\mathbb{k}$, if $x \in \alpha$ is not equal to the supremum of the
atoms below $x$, then $\mu_{\mathbb{k}}(\bot, x) = 0$. -/
theorem mu_bot_eq_zero_of_sSup_atoms_ne {x : α}
    (hx : sSup {a : α | IsAtom a ∧ a ≤ x} ≠ x) :
    mu 𝕜 ⊥ x = 0 := by
  by_contra hne
  obtain ⟨s, hs_atom, hs_sup⟩ := TauCeti.exists_finset_isAtom_sup_eq_of_mu_ne_zero hne
  refine hx (le_antisymm (sSup_le fun _ ha ↦ ha.2) ?_)
  rw [← hs_sup]
  exact Finset.sup_le fun a ha ↦ le_sSup ⟨hs_atom a ha, hs_sup ▸ Finset.le_sup (f := id) ha⟩

/-- In any locally finite complete lattice $\alpha$ and associative unital ring $\mathbb{k}$, if
$x \in \alpha$ does not lie below the supremum of all atoms of $\alpha$, then
$\mu_{\mathbb{k}}(\bot, x) = 0$. -/
theorem mu_bot_eq_zero_of_not_le_sSup_atoms {x : α}
    (hx : ¬ x ≤ sSup {a : α | IsAtom a}) :
    mu 𝕜 ⊥ x = 0 :=
  mu_bot_eq_zero_of_sSup_atoms_ne fun heq ↦
    hx (heq ▸ sSup_le_sSup fun _ ha ↦ ha.1)

/-- **Hall's coatom-meet Möbius vanishing theorem**: in any locally finite complete lattice
$\alpha$ and associative unital ring $\mathbb{k}$, if $x \in \alpha$ is not equal to the infimum of
the coatoms above $x$, then $\mu_{\mathbb{k}}(x, \top) = 0$. -/
theorem mu_top_eq_zero_of_sInf_coatoms_ne {x : α}
    (hx : sInf {c : α | IsCoatom c ∧ x ≤ c} ≠ x) :
    mu 𝕜 x ⊤ = 0 := by
  rw [← mu_toDual 𝕜 ⊤ x]
  refine mu_bot_eq_zero_of_sSup_atoms_ne (α := αᵒᵈ) (x := OrderDual.toDual x) fun heq ↦ hx ?_
  refine le_antisymm ?_ (le_sInf fun _ hc ↦ hc.2)
  change OrderDual.toDual x ≤ OrderDual.toDual (sInf {c : α | IsCoatom c ∧ x ≤ c})
  rw [← heq]
  exact sSup_le fun a ha ↦ sInf_le ⟨ha.1, ha.2⟩

/-- **Hall–Rota radical Möbius vanishing theorem**: in any locally finite complete lattice $\alpha$
and associative unital ring $\mathbb{k}$, if $\mathrm{Order.radical}\, \alpha \not\le x$, then
$\mu_{\mathbb{k}}(x, \top) = 0$. -/
theorem mu_top_eq_zero_of_not_radical_le {x : α}
    (hx : ¬ Order.radical α ≤ x) :
    mu 𝕜 x ⊤ = 0 :=
  mu_top_eq_zero_of_sInf_coatoms_ne fun heq ↦
    hx (heq ▸ le_sInf fun _ hc ↦ Order.radical_le_coatom hc.1)

end HallRadicalVanishing

end IncidenceAlgebra

/-! ### 4. Subspace Möbius inversion counting applications -/

namespace Submodule

section SubspaceMobiusApplications

open scoped Submodule

variable {F V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

private lemma card_tuple_span_le_eq {ι : Type*} [Fintype ι] (D : Submodule F V) :
    Nat.card { f : ι → V // Submodule.span F (Set.range f) ≤ D } =
      Fintype.card F ^ (Module.finrank F D * Fintype.card ι) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  have heq : { f : ι → V // Submodule.span F (Set.range f) ≤ D } ≃ (ι → D) :=
    { toFun := fun f j ↦ ⟨f.val j, f.property (Submodule.subset_span (Set.mem_range_self j))⟩
      invFun := fun g ↦ ⟨fun j ↦ (g j).val, Submodule.span_le.mpr <| by
        rintro _ ⟨j, rfl⟩; exact (g j).property⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  rw [Nat.card_congr heq, Nat.card_pi, Finset.prod_const, Finset.card_univ,
    Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := D), ← pow_mul, mul_comm]

omit [Fintype F] [FiniteDimensional F V] in
private lemma card_filter_le_eq_sum_Iic {α : Type*} [Fintype α]
    [LocallyFiniteOrder (Submodule F V)]
    (P : α → Submodule F V) (Q : α → Prop) (W : Submodule F V)
    [DecidablePred fun x : α ↦ P x ≤ W ∧ Q x]
    [∀ D : Submodule F V, DecidablePred fun x : α ↦ P x = D ∧ Q x] :
    ((Finset.univ.filter fun x : α ↦ P x ≤ W ∧ Q x).card : ℤ) =
      ∑ D ∈ Finset.Iic W, ((Finset.univ.filter fun x : α ↦ P x = D ∧ Q x).card : ℤ) := by
  classical
  have hmaps : ∀ x ∈ Finset.univ.filter (fun x : α ↦ P x ≤ W ∧ Q x), P x ∈ Finset.Iic W :=
    fun x hx ↦ Finset.mem_Iic.mpr (Finset.mem_filter.mp hx).2.1
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  have hcongr :
      ∑ D ∈ Finset.Iic W,
          ((Finset.univ.filter fun x : α ↦ P x ≤ W ∧ Q x).filter fun x ↦ P x = D).card =
        ∑ D ∈ Finset.Iic W, (Finset.univ.filter fun x : α ↦ P x = D ∧ Q x).card := by
    refine Finset.sum_congr rfl fun D hD ↦ congrArg Finset.card ?_
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨_, hq⟩, hpx⟩ ↦ ⟨hpx, hq⟩,
      fun ⟨hpx, hq⟩ ↦ ⟨⟨hpx ▸ Finset.mem_Iic.mp hD, hq⟩, hpx⟩⟩
  rw [hfib, hcongr]
  push_cast
  rfl

/-- Number of $\iota$-indexed tuples $f : \iota \to V$ spanning a prescribed subspace $U \le V$ of
dimension $u = \dim_F U$, expressed via subspace Möbius inversion over $D \le U$. -/
theorem natCard_span_range_eq {ι : Type*} [Fintype ι] (U : Submodule F V) :
    (Nat.card { f : ι → V // Submodule.span F (Set.range f) = U } : ℤ) =
      ∑ d ∈ Finset.range (Module.finrank F U + 1),
        qBinom (Fintype.card F : ℤ) (Module.finrank F U) d *
          (-1 : ℤ) ^ (Module.finrank F U - d) *
          (Fintype.card F : ℤ) ^ ((Module.finrank F U - d).choose 2 + d * Fintype.card ι) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  let f : Submodule F V → ℤ := fun D ↦
    (Nat.card { g : ι → V // Submodule.span F (Set.range g) = D } : ℤ)
  let g : Submodule F V → ℤ := fun W ↦
    (Nat.card { g : ι → V // Submodule.span F (Set.range g) ≤ W } : ℤ)
  have hfg : ∀ W : Submodule F V, g W = ∑ D ∈ Finset.Iic W, f D := fun W ↦ by
    have h := card_filter_le_eq_sum_Iic
      (fun h : ι → V ↦ Submodule.span F (Set.range h)) (fun _ ↦ True) W
    simpa [f, g, Nat.card_eq_fintype_card, Fintype.card_subtype] using h
  have hinv := IncidenceAlgebra.moebius_inversion_bot f g hfg U
  change f U = _
  rw [hinv]
  set u : ℕ := Module.finrank F U
  have hmaps : ∀ D ∈ Finset.Iic U, Module.finrank F D ∈ Finset.range (u + 1) := fun D hD ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_mono (Finset.mem_Iic.mp hD)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hconst :
      ∑ D ∈ (Finset.Iic U).filter (fun D : Submodule F V ↦ Module.finrank F D = d),
          (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Submodule F V)) D U * g D =
        ∑ _D ∈ (Finset.Iic U).filter (fun D : Submodule F V ↦ Module.finrank F D = d),
          ((-1 : ℤ) ^ (u - d) *
            (Fintype.card F : ℤ) ^ ((u - d).choose 2 + d * Fintype.card ι)) := by
    refine Finset.sum_congr rfl fun D hD ↦ ?_
    obtain ⟨hDU, hDd⟩ := Finset.mem_filter.mp hD
    rw [Finset.mem_Iic] at hDU
    rw [IncidenceAlgebra.mu_submodule_of_le ℤ hDU, Nat.card_eq_fintype_card, hDd]
    have hgD : g D = (Fintype.card F : ℤ) ^ (d * Fintype.card ι) := by
      dsimp only [g]
      rw [card_tuple_span_le_eq D, hDd]
      push_cast
      rfl
    rw [hgD, mul_assoc, ← pow_add]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard :
      ((Finset.Iic U).filter (fun D : Submodule F V ↦ Module.finrank F D = d)).card =
        qBinom (Fintype.card F) u d := by
    have hset :
        (Finset.Iic U).filter (fun D : Submodule F V ↦ Module.finrank F D = d) =
          Finset.univ.filter (fun D : Submodule F V ↦ D ≤ U ∧ Module.finrank F D = d) := by
      ext D; simp [Finset.mem_Iic]
    rw [hset]
    convert Submodule.card_le_and_finrank_eq U d
  rw [hcard, show ((qBinom (Fintype.card F) u d : ℕ) : ℤ) = qBinom (Fintype.card F : ℤ) u d by
    simpa using RingHom.map_qBinom (Nat.castRingHom ℤ) (Fintype.card F) u d]
  ring

/-- Number of $v$-dimensional subspaces $W \le V$ joining with a fixed subspace $U \le V$ to the
whole space $V$ ($U \sqcup W = \top$), expressed via subspace Möbius inversion over intervals
`U ≤ L ≤ ⊤`. -/
theorem natCard_sup_eq_top_and_finrank_eq (U : Submodule F V) (v : ℕ) :
    (Nat.card { W : Submodule F V // U ⊔ W = ⊤ ∧ Module.finrank F W = v } : ℤ) =
      ∑ l ∈ Finset.Icc (Module.finrank F U) (Module.finrank F V),
        qBinom (Fintype.card F : ℤ) (Module.finrank F V - Module.finrank F U)
          (l - Module.finrank F U) *
          (-1 : ℤ) ^ (Module.finrank F V - l) *
          (Fintype.card F : ℤ) ^ ((Module.finrank F V - l).choose 2) *
          qBinom (Fintype.card F : ℤ) l v := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  let f : Submodule F V → ℤ := fun L ↦
    (Nat.card { W : Submodule F V // U ⊔ W = L ∧ Module.finrank F W = v } : ℤ)
  let g : Submodule F V → ℤ := fun X ↦
    (Nat.card { W : Submodule F V // U ⊔ W ≤ X ∧ Module.finrank F W = v } : ℤ)
  have hfg : ∀ X : Submodule F V, g X = ∑ L ∈ Finset.Iic X, f L := fun X ↦ by
    have h := card_filter_le_eq_sum_Iic
      (fun W : Submodule F V ↦ U ⊔ W) (fun W : Submodule F V ↦ Module.finrank F W = v) X
    simpa [f, g, Nat.card_eq_fintype_card, Fintype.card_subtype] using h
  have hg_val : ∀ X : Submodule F V,
      g X = if U ≤ X then qBinom (Fintype.card F : ℤ) (Module.finrank F X) v else 0 := fun X ↦ by
    dsimp only [g]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    by_cases hUX : U ≤ X
    · have hsub :
          (Finset.univ.filter fun W : Submodule F V ↦ U ⊔ W ≤ X ∧ Module.finrank F W = v) =
            Finset.univ.filter fun W : Submodule F V ↦ W ≤ X ∧ Module.finrank F W = v := by
        ext W
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sup_le_iff, hUX]
      rw [ite_eq_left hUX, hsub]
      have hcard :
          (Finset.univ.filter fun W : Submodule F V ↦ W ≤ X ∧ Module.finrank F W = v).card =
            qBinom (Fintype.card F) (Module.finrank F X) v := by
        convert Submodule.card_le_and_finrank_eq X v
      rw [hcard]
      simpa using RingHom.map_qBinom (Nat.castRingHom ℤ) (Fintype.card F) (Module.finrank F X) v
    · have hemp :
          (Finset.univ.filter fun W : Submodule F V ↦
            U ⊔ W ≤ X ∧ Module.finrank F W = v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro W _ ⟨hsup, _⟩
        exact hUX (le_sup_left.trans hsup)
      rw [ite_eq_right hUX, hemp, Finset.card_empty, Nat.cast_zero]
  have hinv := IncidenceAlgebra.moebius_inversion_bot f g hfg ⊤
  change f ⊤ = _
  rw [hinv]
  have hrestrict :
      ∑ X ∈ Finset.Iic (⊤ : Submodule F V),
          (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Submodule F V)) X ⊤ * g X =
        ∑ X ∈ Finset.Icc U ⊤,
          (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Submodule F V)) X ⊤ *
            qBinom (Fintype.card F : ℤ) (Module.finrank F X) v := by
    have hsub : Finset.Icc U (⊤ : Submodule F V) = (Finset.Iic ⊤).filter (fun X ↦ U ≤ X) := by
      ext X; simp
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [hg_val X]
    split_ifs <;> simp
  rw [hrestrict]
  set u : ℕ := Module.finrank F U
  set k : ℕ := Module.finrank F V
  have hk : Module.finrank F (⊤ : Submodule F V) = k := finrank_top F V
  have hmaps : ∀ X ∈ Finset.Icc U (⊤ : Submodule F V), Module.finrank F X ∈ Finset.Icc u k := by
    intro X hX
    exact Finset.mem_Icc.mpr
      ⟨Submodule.finrank_mono (Finset.mem_Icc.mp hX).1, Submodule.finrank_le X⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hul : u ≤ l := (Finset.mem_Icc.mp hl).1
  have hconst :
      ∑ X ∈ (Finset.Icc U (⊤ : Submodule F V)).filter
          (fun X : Submodule F V ↦ Module.finrank F X = l),
          (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Submodule F V)) X ⊤ *
            qBinom (Fintype.card F : ℤ) (Module.finrank F X) v =
        ∑ _X ∈ (Finset.Icc U (⊤ : Submodule F V)).filter
            (fun X : Submodule F V ↦ Module.finrank F X = l),
          ((-1 : ℤ) ^ (k - l) * (Fintype.card F : ℤ) ^ (k - l).choose 2 *
            qBinom (Fintype.card F : ℤ) l v) := by
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    obtain ⟨hXIcc, hXl⟩ := Finset.mem_filter.mp hX
    rw [IncidenceAlgebra.mu_submodule_of_le ℤ (Finset.mem_Icc.mp hXIcc).2,
      Nat.card_eq_fintype_card, hk, hXl]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard :
      ((Finset.Icc U (⊤ : Submodule F V)).filter
        (fun X : Submodule F V ↦ Module.finrank F X = l)).card =
        qBinom (Fintype.card F) (k - u) (l - u) := by
    have hset :
        (Finset.Icc U (⊤ : Submodule F V)).filter
            (fun X : Submodule F V ↦ Module.finrank F X = l) =
          Finset.univ.filter fun X : Submodule F V ↦
            U ≤ X ∧ X ≤ (⊤ : Submodule F V) ∧ Module.finrank F X = u + (l - u) := by
      ext X
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_univ, true_and]
      have : u + (l - u) = l := Nat.add_sub_cancel' hul
      rw [this, and_assoc]
    rw [hset]
    have h :=
      Submodule.card_le_and_le_and_finrank_eq (u := U) (a := (⊤ : Submodule F V)) le_top (l - u)
    rw [hk] at h
    convert h
  rw [hcard, show ((qBinom (Fintype.card F) (k - u) (l - u) : ℕ) : ℤ) =
      qBinom (Fintype.card F : ℤ) (k - u) (l - u) by
    simpa using RingHom.map_qBinom (Nat.castRingHom ℤ) (Fintype.card F) (k - u) (l - u)]
  ring

end SubspaceMobiusApplications

end Submodule

namespace Matrix

/-- Number of matrices `M : Matrix ρ ι F` over a finite field `F` whose column space
`LinearMap.range M.mulVecLin` equals a given subspace `U : Submodule F (ρ → F)`. -/
theorem natCard_colSpan_eq {F ρ ι : Type*} [Field F] [Fintype F]
    [Finite ρ] [Fintype ι] (U : Submodule F (ρ → F)) :
    (Nat.card { M : Matrix ρ ι F // LinearMap.range M.mulVecLin = U } : ℤ) =
      ∑ d ∈ Finset.range (Module.finrank F U + 1),
        qBinom (Fintype.card F : ℤ) (Module.finrank F U) d *
          (-1 : ℤ) ^ (Module.finrank F U - d) *
          (Fintype.card F : ℤ) ^ ((Module.finrank F U - d).choose 2 + d * Fintype.card ι) := by
  cases nonempty_fintype ρ
  classical
  have hrange : ∀ M : Matrix ρ ι F,
      LinearMap.range M.mulVecLin = Submodule.span F (Set.range M.col) := fun M ↦ by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hvec : M.mulVecLin v = ∑ j : ι, v j • M.col j := funext fun r ↦ by
        simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [hvec]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨Pi.single j 1, by simp [Matrix.mulVec_single]⟩
  have heq :
      { M : Matrix ρ ι F // LinearMap.range M.mulVecLin = U } ≃
        { f : ι → (ρ → F) // Submodule.span F (Set.range f) = U } :=
    { toFun := fun M ↦ ⟨M.val.col, (hrange M.val).symm.trans M.property⟩
      invFun := fun f ↦ ⟨Matrix.of fun r j ↦ f.val j r, by
        have hcol : (Matrix.of fun r j ↦ f.val j r).col = f.val := by ext j r; rfl
        rw [hrange, hcol]
        exact f.property⟩
      left_inv := fun M ↦ by ext r j; rfl
      right_inv := fun f ↦ by ext j r; rfl }
  rw [Nat.card_congr heq]
  exact Submodule.natCard_span_range_eq U

end Matrix

/-! ### 5. Concrete non-vacuity and sharpness witnesses -/

section SubspaceMobiusWitnesses

open scoped Submodule

/-- Concrete geometric non-vacuity witness: the integer Euler characteristic
$\chi_{\mathbb{Z}}(\mathrm{Submodule}\, \mathbb{F}_2\, \mathbb{F}_2^3) = \mu_{\mathbb{Z}}(\bot,
\top)$ of the subspace lattice of $\mathbb{F}_2^3$ equals $(-1)^3 \cdot 2^{\binom{3}{2}} = -8$. -/
theorem IncidenceAlgebra.eulerChar_submodule_zmod_two_fin_three
    [DecidableEq (Submodule (ZMod 2) (Fin 3 → ZMod 2))] :
    IncidenceAlgebra.eulerChar ℤ (Submodule (ZMod 2) (Fin 3 → ZMod 2)) = -8 := by
  rw [IncidenceAlgebra.eulerChar_submodule, Nat.card_zmod, Module.finrank_fin_fun]
  decide

private lemma top_fin_three : (⊤ : Fin 3) = 2 :=
  le_antisymm (Fin.le_last _) le_top

/-- On the three-element chain `Fin 3`, the lattice radical `Order.radical (Fin 3)` (the infimum of
coatoms) equals `1`. -/
theorem Order.radical_fin_three : Order.radical (Fin 3) = 1 := by
  have h1 : IsCoatom (1 : Fin 3) :=
    ⟨by rw [top_fin_three]; decide, fun b hb ↦ by rw [top_fin_three]; fin_cases b <;> simp_all⟩
  refine le_antisymm (Order.radical_le_coatom h1) (le_iInf₂ fun c hc ↦ ?_)
  fin_cases c
  · have htop := hc.2 1 (by decide)
    rw [top_fin_three] at htop
    exact absurd htop (by decide)
  · decide
  · decide

/-- Radical-vanishing witness on `Fin 3`: since `Order.radical (Fin 3) = 1 ¬≤ 0`,
`IncidenceAlgebra.mu_top_eq_zero_of_not_radical_le` gives `IncidenceAlgebra.mu ℤ (0 : Fin 3) 2 = 0`.
-/
theorem IncidenceAlgebra.mu_fin_three_zero_two :
    IncidenceAlgebra.mu ℤ (0 : Fin 3) 2 = 0 := by
  rw [← top_fin_three]
  refine IncidenceAlgebra.mu_top_eq_zero_of_not_radical_le ?_
  rw [Order.radical_fin_three]
  decide

/-- Hypothesis-sharpness witness on `Fin 3`: at `x = 1`, where `Order.radical (Fin 3) = 1 ≤ 1`
holds, `IncidenceAlgebra.mu ℤ (1 : Fin 3) 2 = -1 ≠ 0`. -/
theorem IncidenceAlgebra.mu_fin_three_one_two :
    IncidenceAlgebra.mu ℤ (1 : Fin 3) 2 = -1 := by
  have hIco : Finset.Ico (1 : Fin 3) 2 = {1} := by decide
  rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne (by decide), hIco, Finset.sum_singleton,
    IncidenceAlgebra.mu_self]

end SubspaceMobiusWitnesses
