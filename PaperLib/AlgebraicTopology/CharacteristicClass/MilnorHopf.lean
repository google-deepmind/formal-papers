/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.CharacteristicClass.DyerLashof
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.RingTheory.HopfAlgebra.Quotient

/-!
# Milnor Hopf Algebra Structure, Ordered-Partition Antipode, and Finite Truncation Quotients

Dualizing the mod-$2$ Steenrod algebra endows $\mathcal{A}_* = \mathbb{F}_2[\xi_1, \xi_2, \dots]$
with Milnor's commutative, non-cocommutative $\mathbb{F}_2$-Hopf algebra structure, an explicit
ordered-partition (`Composition`) formula for the antipode $\chi(\xi_i) = \overline{\xi}_i$, and
Frobenius $2^j$-power coproduct and antipode formulas showing that the truncation ideals $I(n)$ are
Hopf ideals whose quotients $\mathcal{A}_*(n) = \mathcal{A}_* / I(n)$ admit canonical finite
monomial bases, all proved under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicTopology.SteenrodHomology.comulAlgHom`, `counitAlgHom`, `antipodeAlgHom`,
  `instBialgebra`, `instHopfAlgebra`: Milnor $\mathbb{F}_2$-Hopf algebra structure on
  `SteenrodHomology`.
- `PaperLib.AlgebraicTopology.SteenrodHomology.compositionMonomial`: Frobenius-shifted composition
  monomial $M_j(\pi) \in \mathcal{A}_*$.
- `PaperLib.AlgebraicTopology.SteenrodHomology.truncIdeal`, `instIsHopfIdealTruncIdeal`,
  `Truncated`, `mkTrunc`, `mkTruncBialgHom`, `xiTrunc`: $n$-th Milnor truncation Hopf ideal $I(n)$
  and quotient Hopf algebra $\mathcal{A}_*(n) = \mathcal{A}_* / I(n)$.
- `PaperLib.AlgebraicTopology.SteenrodHomology.TruncatedExp`, `truncMonomial`,
  `truncCoordEquiv`, `truncBasis`: finite truncated exponent box $E(n)$ and canonical monomial
  $\mathbb{F}_2$-basis of $\mathcal{A}_*(n)$.

## Main results

- `PaperLib.AlgebraicTopology.SteenrodHomology.sum_xi_pow_mul_xiBar_eq_zero`,
  `sum_xi_pow_mul_antipode_xi_eq_zero`, `antipode_antipode`: right convolution identity and
  antipode involutivity $\chi^2 = \mathrm{id}$.
- `PaperLib.AlgebraicTopology.SteenrodHomology.xiBar_eq_sum_composition`,
  `antipode_xi_eq_sum_composition`, `comul_xi_pow_two_pow`, `comul_xi_pow_two_pow_of_pos`,
  `antipode_xi_pow_two_pow`: Milnor's ordered-partition antipode formula and Frobenius
  $2^j$-power coproduct and antipode identities.
- `PaperLib.AlgebraicTopology.SteenrodHomology.monomial_one_mem_truncIdeal_iff`,
  `truncMonomial_injective`, `truncMonomial_ne_zero`, `xiTrunc_pow_two_pow_ne_zero`:
  monomial-ideal membership characterization for $I(n)$ and linear independence/nonvanishing of the
  truncated monomial basis.
- `PaperLib.AlgebraicTopology.SteenrodHomology.comul_xiTrunc_one_two_ne_comm`,
  `comul_xi_two_ne_comm`: non-cocommutativity of $\mathcal{A}_*(1)$ and $\mathcal{A}_*$.

## References

- J. Milnor, *The Steenrod algebra and its dual*, Ann. of Math. (2) 67 (1958), no. 1, 150–171,
  doi:10.2307/1969932.
- K. G. Monks, *Polynomial modules over the Steenrod algebra and conjugation in the Milnor basis*,
  Proc. Amer. Math. Soc. 122 (1994), no. 3, 947–956, doi:10.1090/s0002-9939-1994-1207540-3.
- N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Mathematics Studies 50,
  Princeton University Press, Princeton, NJ, 1962, doi:10.1515/9781400881673,
  ISBN 978-0-691-07924-0.
* Donald M. Larson, *Connectedness of graphs arising from the dual Steenrod algebra*,
  arXiv:2106.03729 (2021) (source licensed under CC BY 4.0).

## Tags

Steenrod algebra, Milnor basis, Hopf algebra, antipode, truncation quotient
-/

public section

namespace PaperLib.AlgebraicTopology.SteenrodHomology

open _root_.AlgebraicTopology (SteenrodHomology)
open _root_.AlgebraicTopology.SteenrodHomology
  (xi xiBar xi_zero xi_succ xiBar_zero xiBar_of_pos sum_xiBar_pow_mul_xi_eq_zero)
open scoped TensorProduct CharTwo

section FrobeniusZModTwoHelpers

private lemma two_eq_zero_of_algebra_zmod_two {A : Type*} [Semiring A] [Algebra (ZMod 2) A] :
    (2 : A) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) A) 2, show (2 : ZMod 2) = 0 by decide, map_zero]

private lemma add_sq_of_algebra_zmod_two {A : Type*} [CommSemiring A] [Algebra (ZMod 2) A]
    (x y : A) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  calc
    (x + y) ^ 2 = x ^ 2 + (2 : A) * (x * y) + y ^ 2 := by ring
    _ = x ^ 2 + y ^ 2 := by rw [two_eq_zero_of_algebra_zmod_two (A := A), zero_mul, add_zero]

private lemma add_pow_two_pow_of_algebra_zmod_two {A : Type*} [CommSemiring A] [Algebra (ZMod 2) A]
    (m : ℕ) (x y : A) : (x + y) ^ (2 ^ m) = x ^ (2 ^ m) + y ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 ^ (m + 1) = 2 ^ m * 2 by ring, pow_mul, pow_mul, pow_mul, ih,
      add_sq_of_algebra_zmod_two]

private lemma sum_pow_two_pow_of_algebra_zmod_two {A ι : Type*} [CommSemiring A]
    [Algebra (ZMod 2) A] (s : Finset ι) (f : ι → A) (m : ℕ) :
    (∑ a ∈ s, f a) ^ (2 ^ m) = ∑ a ∈ s, f a ^ (2 ^ m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (Nat.two_pow_pos m).ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_two_pow_of_algebra_zmod_two, ih]

end FrobeniusZModTwoHelpers

/-! ### 1. Milnor Hopf algebra structure on $\mathcal{A}_* = \mathbb{F}_2[\xi_1, \xi_2, \dots]$ -/

/-- Milnor coproduct $\mathbb{F}_2$-algebra homomorphism
$\Delta \colon \mathcal{A}_* \to \mathcal{A}_* \otimes_{\mathbb{F}_2} \mathcal{A}_*$ sending
$X_k = \xi_{k+1}$ to $\sum_{m=0}^{k+1} \xi_{k+1-m}^{2^m} \otimes \xi_m$. -/
noncomputable def comulAlgHom :
    SteenrodHomology →ₐ[ZMod 2] SteenrodHomology ⊗[ZMod 2] SteenrodHomology :=
  MvPolynomial.aeval fun k ↦
    ∑ m ∈ Finset.range (k + 2), (xi (k + 1 - m) ^ (2 ^ m)) ⊗ₜ[ZMod 2] (xi m)

/-- Definitional expansion of `comulAlgHom`. -/
lemma comulAlgHom_def :
    comulAlgHom = MvPolynomial.aeval fun k ↦
      ∑ m ∈ Finset.range (k + 2), (xi (k + 1 - m) ^ (2 ^ m)) ⊗ₜ[ZMod 2] (xi m) := by rfl

/-- Action of `comulAlgHom` on a polynomial generator $X_k = \xi_{k+1}$. -/
@[simp, grind =] lemma comulAlgHom_X (k : ℕ) :
    comulAlgHom (MvPolynomial.X k) =
      ∑ m ∈ Finset.range (k + 2), (xi (k + 1 - m) ^ (2 ^ m)) ⊗ₜ[ZMod 2] (xi m) :=
  MvPolynomial.aeval_X _ k

/-- Action of `comulAlgHom` on every Milnor generator $\xi_i$ ($i \in \mathbb{N}$). -/
lemma comulAlgHom_xi (i : ℕ) :
    comulAlgHom (xi i) = ∑ k ∈ Finset.range (i + 1), (xi (i - k) ^ (2 ^ k)) ⊗ₜ[ZMod 2] (xi k) := by
  cases i with
  | zero => simp [Algebra.TensorProduct.one_def]
  | succ k => rw [xi_succ, comulAlgHom_X]

/-- Milnor counit $\mathbb{F}_2$-algebra homomorphism
$\epsilon \colon \mathcal{A}_* \to \mathbb{F}_2$ given by constant-term extraction. -/
noncomputable def counitAlgHom : SteenrodHomology →ₐ[ZMod 2] ZMod 2 :=
  { MvPolynomial.constantCoeff with commutes' := fun r ↦ MvPolynomial.constantCoeff_C ℕ r }

/-- Evaluation of `counitAlgHom` as `MvPolynomial.constantCoeff`. -/
lemma counitAlgHom_def (x : SteenrodHomology) :
    counitAlgHom x = MvPolynomial.constantCoeff x := by rfl

/-- Underlying ring homomorphism of `counitAlgHom`. -/
lemma counitAlgHom_toRingHom : counitAlgHom.toRingHom = MvPolynomial.constantCoeff := by rfl

/-- Action of `counitAlgHom` on a polynomial generator $X_k = \xi_{k+1}$. -/
@[simp, grind =] lemma counitAlgHom_X (k : ℕ) : counitAlgHom (MvPolynomial.X k) = 0 := by
  rw [counitAlgHom_def, MvPolynomial.constantCoeff_X]

/-- Action of `counitAlgHom` on Milnor generators $\xi_i$: $1$ at $i = 0$ and $0$ otherwise. -/
lemma counitAlgHom_xi (i : ℕ) : counitAlgHom (xi i) = if i = 0 then 1 else 0 := by
  cases i with
  | zero => simp
  | succ k => rw [xi_succ, counitAlgHom_X]; simp

/-- Milnor antipode $\mathbb{F}_2$-algebra homomorphism
$\chi \colon \mathcal{A}_* \to \mathcal{A}_*$ sending $X_k = \xi_{k+1}$ to
$\overline{\xi}_{k+1}$. -/
noncomputable def antipodeAlgHom : SteenrodHomology →ₐ[ZMod 2] SteenrodHomology :=
  MvPolynomial.aeval fun k ↦ xiBar (k + 1)

/-- Definitional expansion of `antipodeAlgHom`. -/
lemma antipodeAlgHom_def : antipodeAlgHom = MvPolynomial.aeval fun k ↦ xiBar (k + 1) := by rfl

/-- Action of `antipodeAlgHom` on a polynomial generator $X_k = \xi_{k+1}$. -/
@[simp, grind =] lemma antipodeAlgHom_X (k : ℕ) :
    antipodeAlgHom (MvPolynomial.X k) = xiBar (k + 1) := MvPolynomial.aeval_X _ k

/-- Action of `antipodeAlgHom` on every Milnor generator $\xi_i$ ($i \in \mathbb{N}$). -/
lemma antipodeAlgHom_xi (i : ℕ) : antipodeAlgHom (xi i) = xiBar i := by
  cases i with | zero => simp | succ k => rw [xi_succ, antipodeAlgHom_X]

private lemma comulAlgHom_coassoc :
    (Algebra.TensorProduct.assoc (ZMod 2) (ZMod 2) (ZMod 2)
      SteenrodHomology SteenrodHomology SteenrodHomology).toAlgHom.comp
      ((Algebra.TensorProduct.map comulAlgHom (.id (ZMod 2) SteenrodHomology)).comp comulAlgHom) =
    (Algebra.TensorProduct.map (.id (ZMod 2) SteenrodHomology) comulAlgHom).comp comulAlgHom := by
  refine MvPolynomial.algHom_ext fun k ↦ ?_
  set i := k + 1
  simp only [AlgHom.comp_apply, ← xi_succ k]
  rw [comulAlgHom_xi i, map_sum, map_sum, map_sum]
  -- Step 1: Expand `(Δ ⊗ id) (Δ (ξ i))` into iterated sums over `m` and `a`.
  have hlhs :
      (∑ m ∈ Finset.range (i + 1),
        (Algebra.TensorProduct.assoc (ZMod 2) (ZMod 2) (ZMod 2)
          SteenrodHomology SteenrodHomology SteenrodHomology).toAlgHom
          ((Algebra.TensorProduct.map comulAlgHom (.id (ZMod 2) SteenrodHomology))
            ((xi (i - m) ^ (2 ^ m)) ⊗ₜ[ZMod 2] xi m))) =
      ∑ m ∈ Finset.range (i + 1), ∑ a ∈ Finset.range (i - m + 1),
        (xi (i - m - a) ^ (2 ^ (a + m))) ⊗ₜ[ZMod 2] ((xi a ^ (2 ^ m)) ⊗ₜ[ZMod 2] xi m) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, map_pow, comulAlgHom_xi,
      sum_pow_two_pow_of_algebra_zmod_two, TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Algebra.TensorProduct.tmul_pow, ← pow_mul, ← pow_add]; rfl
  -- Step 2: Expand `(id ⊗ Δ) (Δ (ξ i))` into iterated sums over `n` and `m`.
  have hrhs :
      (∑ n ∈ Finset.range (i + 1),
        (Algebra.TensorProduct.map (.id (ZMod 2) SteenrodHomology) comulAlgHom)
          ((xi (i - n) ^ (2 ^ n)) ⊗ₜ[ZMod 2] xi n)) =
      ∑ n ∈ Finset.range (i + 1), ∑ m ∈ Finset.range (n + 1),
        (xi (i - n) ^ (2 ^ n)) ⊗ₜ[ZMod 2] ((xi (n - m) ^ (2 ^ m)) ⊗ₜ[ZMod 2] xi m) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, comulAlgHom_xi,
      TensorProduct.tmul_sum]
  -- Step 3: Swap summation order and reindex `n = m + a`.
  rw [hlhs, hrhs]; symm
  calc
    ∑ n ∈ Finset.range (i + 1), ∑ m ∈ Finset.range (n + 1),
        (xi (i - n) ^ (2 ^ n)) ⊗ₜ[ZMod 2] ((xi (n - m) ^ (2 ^ m)) ⊗ₜ[ZMod 2] xi m)
      = ∑ n ∈ Finset.range (i + 1), ∑ m ∈ Finset.range (i + 1),
          if m ≤ n then (xi (i - n) ^ (2 ^ n)) ⊗ₜ[ZMod 2] ((xi (n - m) ^ (2 ^ m)) ⊗ₜ[ZMod 2] xi m)
          else 0 := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [Finset.mem_range] at hn; rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext m; simp; omega) fun _ _ ↦ rfl
    _ = ∑ m ∈ Finset.range (i + 1), ∑ n ∈ Finset.range (i + 1),
          if m ≤ n then (xi (i - n) ^ (2 ^ n)) ⊗ₜ[ZMod 2] ((xi (n - m) ^ (2 ^ m)) ⊗ₜ[ZMod 2] xi m)
          else 0 := Finset.sum_comm
    _ = ∑ m ∈ Finset.range (i + 1), ∑ a ∈ Finset.range (i - m + 1),
          (xi (i - m - a) ^ (2 ^ (a + m))) ⊗ₜ[ZMod 2] ((xi a ^ (2 ^ m)) ⊗ₜ[ZMod 2] xi m) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        rw [show i + 1 = m + (i - m + 1) by omega, Finset.sum_range_add]
        have hzero : (∑ n ∈ Finset.range m,
            if m ≤ n then
              (xi (i - n) ^ (2 ^ n)) ⊗ₜ[ZMod 2] ((xi (n - m) ^ (2 ^ m)) ⊗ₜ[ZMod 2] xi m)
            else 0) = 0 := Finset.sum_eq_zero fun n hn ↦ by
          rw [Finset.mem_range] at hn; simp [show ¬ m ≤ n by omega]
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.mem_range] at ha
        rw [ite_eq_left (by omega : m ≤ m + a), show i - (m + a) = i - m - a by omega,
          show m + a - m = a by omega, add_comm m a]

private lemma counitAlgHom_rTensor_comulAlgHom :
    (Algebra.TensorProduct.map counitAlgHom (.id (ZMod 2) SteenrodHomology)).comp comulAlgHom =
      (Algebra.TensorProduct.lid (ZMod 2) SteenrodHomology).symm := by
  refine MvPolynomial.algHom_ext fun k ↦ ?_
  simp only [AlgHom.comp_apply, ← xi_succ k, comulAlgHom_xi, map_sum,
    Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, map_pow, counitAlgHom_xi]
  rw [Finset.sum_eq_single (k + 1)]
  · simp [Algebra.TensorProduct.lid_symm_apply]
  · intro m hm hne; rw [Finset.mem_range] at hm
    rw [ite_eq_right (by omega : k + 1 - m ≠ 0), zero_pow (Nat.two_pow_pos m).ne',
      TensorProduct.zero_tmul]
  · exact fun hnot ↦ (hnot (Finset.mem_range.2 (by omega))).elim

private lemma counitAlgHom_lTensor_comulAlgHom :
    (Algebra.TensorProduct.map (.id (ZMod 2) SteenrodHomology) counitAlgHom).comp comulAlgHom =
      (Algebra.TensorProduct.rid (ZMod 2) (ZMod 2) SteenrodHomology).symm := by
  refine MvPolynomial.algHom_ext fun k ↦ ?_
  simp only [AlgHom.comp_apply, ← xi_succ k, comulAlgHom_xi, map_sum,
    Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, counitAlgHom_xi]
  rw [Finset.sum_eq_single 0]
  · simp [Algebra.TensorProduct.rid_symm_apply]
  · intro m _ hne; rw [ite_eq_right hne, TensorProduct.tmul_zero]
  · exact fun hnot ↦ (hnot (Finset.mem_range.2 (by omega))).elim

/-- Canonical Milnor $\mathbb{F}_2$-bialgebra structure on $\mathcal{A}_*$. -/
noncomputable instance instBialgebra : Bialgebra (ZMod 2) SteenrodHomology :=
  Bialgebra.ofAlgHom comulAlgHom counitAlgHom (by exact comulAlgHom_coassoc)
    (by exact counitAlgHom_rTensor_comulAlgHom) (by exact counitAlgHom_lTensor_comulAlgHom)

/-- Identification of `Coalgebra.comul` on `SteenrodHomology` with `comulAlgHom`. -/
lemma comul_eq_comulAlgHom (x : SteenrodHomology) :
    Coalgebra.comul (R := ZMod 2) x = comulAlgHom x := by rfl

/-- Identification of `Coalgebra.counit` on `SteenrodHomology` with `counitAlgHom`. -/
lemma counit_eq_counitAlgHom (x : SteenrodHomology) :
    Coalgebra.counit (R := ZMod 2) x = counitAlgHom x := by rfl

/-- Milnor coproduct formula $\Delta(\xi_i) = \sum_{k=0}^i \xi_{i-k}^{2^k} \otimes \xi_k$. -/
@[simp] lemma comul_xi (i : ℕ) : Coalgebra.comul (R := ZMod 2) (xi i) =
    ∑ k ∈ Finset.range (i + 1), (xi (i - k) ^ (2 ^ k)) ⊗ₜ[ZMod 2] (xi k) := comulAlgHom_xi i

/-- Vanishing of `Coalgebra.counit` on positive Milnor generators $\xi_{k+1}$. -/
@[simp] lemma counit_xi_succ (k : ℕ) : Coalgebra.counit (R := ZMod 2) (xi (k + 1)) = 0 := by
  rw [counit_eq_counitAlgHom, xi_succ, counitAlgHom_X]

/-- Evaluation of `Coalgebra.counit` on $\xi_i$: $1$ at $i = 0$ and $0$ otherwise. -/
lemma counit_xi (i : ℕ) : Coalgebra.counit (R := ZMod 2) (xi i) = if i = 0 then 1 else 0 :=
  counitAlgHom_xi i

private lemma mul_antipodeAlgHom_rTensor_comul :
    ((Algebra.TensorProduct.lift antipodeAlgHom (.id (ZMod 2) SteenrodHomology)
        fun _ ↦ Commute.all _).comp
      (Bialgebra.comulAlgHom (ZMod 2) SteenrodHomology)) =
    (Algebra.ofId (ZMod 2) SteenrodHomology).comp
      (Bialgebra.counitAlgHom (ZMod 2) SteenrodHomology) := by
  refine MvPolynomial.algHom_ext fun k ↦ ?_
  simp only [AlgHom.comp_apply, ← xi_succ k, Bialgebra.comulAlgHom_apply,
    Bialgebra.counitAlgHom_apply, counit_xi_succ, map_zero]
  rw [comul_xi (k + 1), map_sum]
  have hterm :
      (∑ m ∈ Finset.range (k + 2),
        (Algebra.TensorProduct.lift antipodeAlgHom (.id (ZMod 2) SteenrodHomology)
          fun _ ↦ Commute.all _) ((xi (k + 1 - m) ^ (2 ^ m)) ⊗ₜ[ZMod 2] xi m)) =
      ∑ m ∈ Finset.range (k + 2), xiBar (k + 1 - m) ^ (2 ^ m) * xi m :=
    Finset.sum_congr rfl fun m _ ↦ by
      change antipodeAlgHom (xi (k + 1 - m) ^ (2 ^ m)) * xi m = _
      rw [map_pow, antipodeAlgHom_xi]
  rw [hterm]
  exact sum_xiBar_pow_mul_xi_eq_zero (Nat.succ_pos k)

private lemma toConv_antipodeAlgHom_mul_id :
    WithConv.toConv antipodeAlgHom.toLinearMap *
      WithConv.toConv (LinearMap.id : SteenrodHomology →ₗ[ZMod 2] SteenrodHomology) = 1 := by
  refine WithConv.ext (LinearMap.ext fun x ↦ ?_)
  have hlift : ∀ t : SteenrodHomology ⊗[ZMod 2] SteenrodHomology,
      LinearMap.mul' (ZMod 2) SteenrodHomology
        (TensorProduct.map antipodeAlgHom.toLinearMap LinearMap.id t) =
      (Algebra.TensorProduct.lift antipodeAlgHom (.id (ZMod 2) SteenrodHomology)
        fun _ ↦ Commute.all _) t := fun t ↦
    TensorProduct.inductionOn t (fun _ _ ↦ rfl) (fun _ _ hu hv ↦ by simp [map_add, hu, hv])
  change LinearMap.mul' (ZMod 2) SteenrodHomology
    (TensorProduct.map antipodeAlgHom.toLinearMap LinearMap.id (Coalgebra.comul x)) =
    algebraMap (ZMod 2) SteenrodHomology (Coalgebra.counit x)
  rw [hlift]
  exact DFunLike.congr_fun mul_antipodeAlgHom_rTensor_comul x

/-- Right Milnor conjugate identity $\sum_{k=0}^i \xi_{i-k}^{2^k} \overline{\xi}_k = 0$ for every
$i \ge 1$. -/
theorem sum_xi_pow_mul_xiBar_eq_zero {i : ℕ} (hi : 1 ≤ i) :
    ∑ k ∈ Finset.range (i + 1), xi (i - k) ^ (2 ^ k) * xiBar k = 0 := by
  -- Step 1: Set up the convolution product `G = I * S` satisfying `S * G = S`.
  set S : WithConv (SteenrodHomology →ₗ[ZMod 2] SteenrodHomology) :=
    WithConv.toConv antipodeAlgHom.toLinearMap
  set I : WithConv (SteenrodHomology →ₗ[ZMod 2] SteenrodHomology) := WithConv.toConv LinearMap.id
  set G : WithConv (SteenrodHomology →ₗ[ZMod 2] SteenrodHomology) := I * S
  have hSG : S * G = S := by rw [← mul_assoc, toConv_antipodeAlgHom_mul_id, one_mul]
  have hG_one : G (1 : SteenrodHomology) = 1 := by
    simp [G, I, S, LinearMap.convMul_apply, Algebra.TensorProduct.one_def]
  have hG_xi : ∀ m : ℕ, G (xi m) = ∑ a ∈ Finset.range (m + 1), xi (m - a) ^ (2 ^ a) * xiBar a :=
    fun m ↦ by simp [G, I, S, LinearMap.convMul_apply, comul_xi, map_sum, antipodeAlgHom_xi]
  -- Step 2: Prove `G (xi m) = 0` for all `m ≥ 1` by strong induction using `S * G = S`.
  suffices hmain : ∀ m : ℕ, 1 ≤ m → G (xi m) = 0 by rw [← hG_xi i]; exact hmain i hi
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have heval : (S * G) (xi m) = xiBar m := by rw [hSG]; exact antipodeAlgHom_xi m
    have hexp : (S * G) (xi m) =
        ∑ k ∈ Finset.range (m + 1), xiBar (m - k) ^ (2 ^ k) * G (xi k) := by
      simp [S, LinearMap.convMul_apply, comul_xi, map_sum, antipodeAlgHom_xi]
    have hsplit : Finset.range (m + 1) = insert 0 (insert m (Finset.Icc 1 (m - 1))) := by
      ext k; simp; omega
    rw [hexp, hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
      at heval
    have hmid : (∑ k ∈ Finset.Icc 1 (m - 1), xiBar (m - k) ^ (2 ^ k) * G (xi k)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; rw [ih k (by omega) hk.1, mul_zero]
    rw [hmid, add_zero, Nat.sub_zero, pow_zero, pow_one, xi_zero, hG_one, mul_one,
      Nat.sub_self, xiBar_zero, one_pow, one_mul] at heval
    calc
      G (xi m) = xiBar m + (xiBar m + G (xi m)) := by
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      _ = 0 := by rw [heval, CharTwo.add_self_eq_zero]

private lemma mul_antipodeAlgHom_lTensor_comul :
    (Algebra.TensorProduct.lift (.id (ZMod 2) SteenrodHomology) antipodeAlgHom
        fun _ _ ↦ Commute.all _ _).comp
      (Bialgebra.comulAlgHom (ZMod 2) SteenrodHomology) =
    (Algebra.ofId (ZMod 2) SteenrodHomology).comp
      (Bialgebra.counitAlgHom (ZMod 2) SteenrodHomology) := by
  refine MvPolynomial.algHom_ext fun k ↦ ?_
  simp only [AlgHom.comp_apply, ← xi_succ k, Bialgebra.comulAlgHom_apply,
    Bialgebra.counitAlgHom_apply, counit_xi_succ, map_zero]
  rw [comul_xi (k + 1), map_sum]
  have hterm :
      (∑ m ∈ Finset.range (k + 2),
        (Algebra.TensorProduct.lift (.id (ZMod 2) SteenrodHomology) antipodeAlgHom
          fun _ _ ↦ Commute.all _ _) ((xi (k + 1 - m) ^ (2 ^ m)) ⊗ₜ[ZMod 2] xi m)) =
      ∑ m ∈ Finset.range (k + 2), xi (k + 1 - m) ^ (2 ^ m) * xiBar m :=
    Finset.sum_congr rfl fun m _ ↦ by
      change xi (k + 1 - m) ^ (2 ^ m) * antipodeAlgHom (xi m) = _; rw [antipodeAlgHom_xi]
  rw [hterm]
  exact sum_xi_pow_mul_xiBar_eq_zero (Nat.succ_pos k)

/-- Canonical Milnor $\mathbb{F}_2$-Hopf algebra structure on
$\mathcal{A}_* = \mathbb{F}_2[\xi_1, \xi_2, \dots]$. -/
noncomputable instance instHopfAlgebra : HopfAlgebra (ZMod 2) SteenrodHomology :=
  HopfAlgebra.ofAlgHom antipodeAlgHom (by exact mul_antipodeAlgHom_rTensor_comul)
    (by exact mul_antipodeAlgHom_lTensor_comul)

/-- Identification of `HopfAlgebra.antipode` on `SteenrodHomology` with `antipodeAlgHom`. -/
lemma antipode_eq_antipodeAlgHom (x : SteenrodHomology) :
    HopfAlgebra.antipode (ZMod 2) x = antipodeAlgHom x := by rfl

/-- Antipode evaluation on Milnor generators: $\chi(\xi_i) = \overline{\xi}_i$. -/
@[simp] lemma antipode_xi (i : ℕ) : HopfAlgebra.antipode (ZMod 2) (xi i) = xiBar i :=
  antipodeAlgHom_xi i

/-- Right convolution-inverse identity for `HopfAlgebra.antipode` on $\xi_i$ ($i \ge 1$). -/
theorem sum_xi_pow_mul_antipode_xi_eq_zero {i : ℕ} (hi : 1 ≤ i) :
    ∑ k ∈ Finset.range (i + 1),
      xi (i - k) ^ (2 ^ k) * HopfAlgebra.antipode (ZMod 2) (xi k) = 0 := by
  simp only [antipode_xi]; exact sum_xi_pow_mul_xiBar_eq_zero hi

/-- The Milnor antipode on $\mathcal{A}_*$ is an involution: $\chi(\chi(x)) = x$. -/
@[simp] theorem antipode_antipode (x : SteenrodHomology) :
    HopfAlgebra.antipode (ZMod 2) (HopfAlgebra.antipode (ZMod 2) x) = x := by
  have hpost := congr_arg (AlgHom.convPostcomp antipodeAlgHom)
    (LinearMap.antipode_mul_id (R := ZMod 2) (C := SteenrodHomology))
  rw [map_mul, map_one] at hpost
  change WithConv.toConv (antipodeAlgHom.toLinearMap.comp (HopfAlgebra.antipode (ZMod 2))) *
      WithConv.toConv (antipodeAlgHom.toLinearMap.comp LinearMap.id) = 1 at hpost
  rw [LinearMap.comp_id] at hpost
  have heq : antipodeAlgHom.toLinearMap.comp (HopfAlgebra.antipode (ZMod 2)) = LinearMap.id :=
    WithConv.toConv_injective <|
      left_inv_eq_right_inv hpost (LinearMap.antipode_mul_id (R := ZMod 2) (C := SteenrodHomology))
  exact congr($heq x)

/-- Antipode evaluation on Milnor conjugates: $\chi(\overline{\xi}_i) = \xi_i$. -/
@[simp] lemma antipode_xiBar (i : ℕ) : HopfAlgebra.antipode (ZMod 2) (xiBar i) = xi i := by
  rw [← antipode_xi, antipode_antipode]

/-! ### 2. Milnor's ordered-partition (`Composition`) formula and Frobenius $2^j$-power laws -/

/-- Shifted composition monomial
$M_j(\pi) = \prod_{k=0}^{\ell(\pi)-1} \xi_{\pi_k}^{2^{s_k(\pi) + j}} \in \mathcal{A}_*$ associated
with an ordered partition $\pi \in \mathrm{Comp}(i)$ and Frobenius shift $j \in \mathbb{N}$. -/
noncomputable def compositionMonomial (j : ℕ) {i : ℕ} (π : Composition i) : SteenrodHomology :=
  ∏ k : Fin π.length, xi (π.blocksFun k) ^ (2 ^ (π.sizeUpTo k + j))

/-- Definitional expansion of `compositionMonomial`. -/
lemma compositionMonomial_def (j : ℕ) {i : ℕ} (π : Composition i) :
    compositionMonomial j π =
      ∏ k : Fin π.length, xi (π.blocksFun k) ^ (2 ^ (π.sizeUpTo k + j)) := by rfl

/-- Evaluation of `compositionMonomial` on the unique composition of `0`. -/
@[simp, grind =] lemma compositionMonomial_of_zero (j : ℕ) (π : Composition 0) :
    compositionMonomial j π = 1 := by
  rw [compositionMonomial_def]
  have h0 : π.length = 0 := π.length_eq_zero.2 rfl
  exact Finset.prod_eq_one fun k _ ↦ by have hk := k.isLt; omega

/-- Raising `compositionMonomial j π` to the $2^m$-th power shifts $j$ to $j + m$. -/
theorem compositionMonomial_pow_two_pow (j m : ℕ) {i : ℕ} (π : Composition i) :
    compositionMonomial j π ^ (2 ^ m) = compositionMonomial (j + m) π := by
  rw [compositionMonomial_def, compositionMonomial_def, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [← pow_mul, ← pow_add, add_assoc]

private def consComposition {i : ℕ} (k : Finset.Icc 1 i) (π' : Composition (i - k.val)) :
    Composition i where
  blocks := k.val :: π'.blocks
  blocks_pos {b} hb := by
    rcases List.mem_cons.1 hb with rfl | hb'
    · exact (Finset.mem_Icc.1 k.prop).1
    · exact π'.blocks_pos hb'
  blocks_sum := by have hk := Finset.mem_Icc.1 k.prop; rw [List.sum_cons, π'.blocks_sum]; omega

private def unconsComposition {i : ℕ} (hi : 1 ≤ i) (π : Composition i) :
    Σ k : Finset.Icc 1 i, Composition (i - k.val) :=
  let hnil : π.blocks ≠ [] := π.blocks_eq_nil.not.2 (by omega)
  let b₀ : ℕ := π.blocks.head hnil
  have hb₀_mem : b₀ ∈ π.blocks := List.head_mem hnil
  have hsum : b₀ + π.blocks.tail.sum = i := by
    rw [← List.sum_cons, List.cons_head_tail hnil, π.blocks_sum]
  ⟨⟨b₀, Finset.mem_Icc.2 ⟨π.one_le_blocks hb₀_mem, π.blocks_le hb₀_mem⟩⟩,
    { blocks := π.blocks.tail
      blocks_pos := fun hb ↦ π.blocks_pos (List.mem_of_mem_tail hb)
      blocks_sum := by dsimp only; omega }⟩

private def consCompositionEquiv {i : ℕ} (hi : 1 ≤ i) :
    (Σ k : Finset.Icc 1 i, Composition (i - k.val)) ≃ Composition i where
  toFun p := consComposition p.1 p.2
  invFun := unconsComposition hi
  left_inv := fun ⟨_, _⟩ ↦ by
    ext1
    · rfl
    · refine heq_of_eq ?_; ext1; rfl
  right_inv π := by ext1; exact List.cons_head_tail (π.blocks_eq_nil.not.2 (by omega))

private lemma compositionMonomial_consComposition {i : ℕ} (k : Finset.Icc 1 i)
    (π' : Composition (i - k.val)) :
    compositionMonomial 0 (consComposition k π') =
      compositionMonomial k.val π' * xi k.val := by
  rw [compositionMonomial_def, compositionMonomial_def]
  change (∏ m : Fin (π'.length + 1),
      xi ((consComposition k π').blocksFun m) ^
        (2 ^ ((consComposition k π').sizeUpTo m.val + 0))) =
    (∏ idx : Fin π'.length, xi (π'.blocksFun idx) ^ (2 ^ (π'.sizeUpTo idx.val + k.val))) *
      xi k.val
  rw [Fin.prod_univ_succ]
  have h0_block : (consComposition k π').blocksFun (0 : Fin (π'.length + 1)) = k.val := rfl
  rw [Fin.val_zero, h0_block, Composition.sizeUpTo_zero, add_zero, pow_zero, pow_one, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun idx _ ↦ ?_
  have hsucc_block : (consComposition k π').blocksFun idx.succ = π'.blocksFun idx := rfl
  have hsucc_size : (consComposition k π').sizeUpTo idx.succ.val =
      π'.sizeUpTo idx.val + k.val := by
    change ((k.val :: π'.blocks).take (idx.val + 1)).sum = (π'.blocks.take idx.val).sum + k.val
    rw [List.take_succ_cons, List.sum_cons, add_comm]
  rw [hsucc_block, hsucc_size, add_zero]

/-- **Milnor's ordered-partition formula** for $\overline{\xi}_i$: for every $i \in \mathbb{N}$,
$\overline{\xi}_i = \sum_{\pi \in \mathrm{Comp}(i)} M_0(\pi)$. -/
theorem xiBar_eq_sum_composition (i : ℕ) :
    xiBar i = ∑ π : Composition i, compositionMonomial 0 π := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero =>
      rw [xiBar_zero]
      have hsub : ∀ π : Composition 0, π = Composition.ones 0 := fun π ↦ by
        ext1; rw [π.blocks_eq_nil.2 rfl, Composition.ones_blocks, List.replicate_zero]
      rw [Finset.sum_eq_single (Composition.ones 0)]
      · rw [compositionMonomial_of_zero]
      · exact fun π _ hne ↦ (hne (hsub π)).elim
      · exact fun hnot ↦ (hnot (Finset.mem_univ _)).elim
    | succ m =>
      have hi : 1 ≤ m + 1 := Nat.succ_pos m
      rw [xiBar_of_pos hi, ← Finset.sum_coe_sort (Finset.Icc 1 (m + 1))]
      have hterm :
          (∑ k : Finset.Icc 1 (m + 1), xiBar (m + 1 - k.val) ^ (2 ^ k.val) * xi k.val) =
            ∑ p : Σ k : Finset.Icc 1 (m + 1), Composition (m + 1 - k.val),
              compositionMonomial 0 (consComposition p.1 p.2) := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk1 : 1 ≤ k.val := (Finset.mem_Icc.1 k.prop).1
        rw [ih (m + 1 - k.val) (by omega), sum_pow_two_pow_of_algebra_zmod_two, Finset.sum_mul]
        exact Finset.sum_congr rfl fun π' _ ↦ by
          rw [compositionMonomial_pow_two_pow, zero_add, compositionMonomial_consComposition]
      rw [hterm]
      exact Equiv.sum_comp (consCompositionEquiv hi) fun π ↦ compositionMonomial 0 π

/-- **Milnor's ordered-partition antipode formula**: for every $i \in \mathbb{N}$,
$\chi(\xi_i) = \sum_{\pi \in \mathrm{Comp}(i)} \prod_{k} \xi_{\pi_k}^{2^{s_k(\pi)}}$. -/
theorem antipode_xi_eq_sum_composition (i : ℕ) :
    HopfAlgebra.antipode (ZMod 2) (xi i) =
      ∑ π : Composition i, ∏ k : Fin π.length, xi (π.blocksFun k) ^ (2 ^ (π.sizeUpTo k)) := by
  rw [antipode_xi, xiBar_eq_sum_composition]; rfl

/-- Frobenius $2^j$-power coproduct formula in $\mathcal{A}_*$:
$\Delta(\xi_i^{2^j}) = \sum_{k=0}^i \xi_{i-k}^{2^{j+k}} \otimes \xi_k^{2^j}$. -/
theorem comul_xi_pow_two_pow (i j : ℕ) :
    Coalgebra.comul (R := ZMod 2) (xi i ^ (2 ^ j)) =
      ∑ k ∈ Finset.range (i + 1),
        (xi (i - k) ^ (2 ^ (j + k))) ⊗ₜ[ZMod 2] (xi k ^ (2 ^ j)) := by
  rw [Bialgebra.comul_pow, comul_xi, sum_pow_two_pow_of_algebra_zmod_two]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Algebra.TensorProduct.tmul_pow, ← pow_mul, ← pow_add, add_comm k j]

/-- Primitive-plus-interior Frobenius $2^j$-power coproduct decomposition for $i \ge 1$. -/
theorem comul_xi_pow_two_pow_of_pos {i : ℕ} (hi : 1 ≤ i) (j : ℕ) :
    Coalgebra.comul (R := ZMod 2) (xi i ^ (2 ^ j)) =
      (xi i ^ (2 ^ j)) ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] (xi i ^ (2 ^ j)) +
        ∑ k ∈ Finset.Icc 1 (i - 1),
          (xi (i - k) ^ (2 ^ (j + k))) ⊗ₜ[ZMod 2] (xi k ^ (2 ^ j)) := by
  rw [comul_xi_pow_two_pow]
  have hsplit : Finset.range (i + 1) = insert 0 (insert i (Finset.Icc 1 (i - 1))) := by
    ext k; simp; omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
  simp [add_assoc]

/-- Frobenius $2^j$-power antipode formula in $\mathcal{A}_*$:
$\chi(\xi_i^{2^j}) = \sum_{\pi \in \mathrm{Comp}(i)} M_j(\pi)$. -/
theorem antipode_xi_pow_two_pow (i j : ℕ) :
    HopfAlgebra.antipode (ZMod 2) (xi i ^ (2 ^ j)) =
      ∑ π : Composition i, compositionMonomial j π := by
  rw [antipode_eq_antipodeAlgHom, map_pow, ← antipode_eq_antipodeAlgHom, antipode_xi,
    xiBar_eq_sum_composition, sum_pow_two_pow_of_algebra_zmod_two]
  exact Finset.sum_congr rfl fun π _ ↦ by rw [compositionMonomial_pow_two_pow, zero_add]

/-! ### 3. Milnor truncation Hopf ideals $I(n)$ and finite quotients $\mathcal{A}_*(n)$ -/

/-- The $n$-th Milnor truncation ideal
$I(n) = (\{\xi_i^{2^{n+2-i}} \mid 1 \le i \le n + 1\} \cup \{\xi_i \mid i \ge n + 2\})
\triangleleft \mathcal{A}_*$. -/
noncomputable def truncIdeal (n : ℕ) : Ideal SteenrodHomology :=
  Ideal.span ({x | ∃ i ∈ Set.Icc 1 (n + 1), x = xi i ^ (2 ^ (n + 2 - i))} ∪
    {x | ∃ i, n + 2 ≤ i ∧ x = xi i})

/-- Definitional expansion of `truncIdeal`. -/
lemma truncIdeal_def (n : ℕ) :
    truncIdeal n =
      Ideal.span ({x | ∃ i ∈ Set.Icc 1 (n + 1), x = xi i ^ (2 ^ (n + 2 - i))} ∪
        {x | ∃ i, n + 2 ≤ i ∧ x = xi i}) := by rfl

/-- For $1 \le i \le n + 1$ and $r \ge 2^{n+2-i}$, $\xi_i^r \in I(n)$. -/
theorem xi_pow_mem_truncIdeal {n i r : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n + 1)
    (hr : 2 ^ (n + 2 - i) ≤ r) : xi i ^ r ∈ truncIdeal n := by
  have hgen : xi i ^ (2 ^ (n + 2 - i)) ∈ truncIdeal n :=
    Ideal.subset_span (Or.inl ⟨i, ⟨hi1, hi2⟩, rfl⟩)
  rw [show r = 2 ^ (n + 2 - i) + (r - 2 ^ (n + 2 - i)) by omega, pow_add]
  exact Ideal.mul_mem_right _ _ hgen

/-- For $i \ge n + 2$, $\xi_i \in I(n)$. -/
theorem xi_mem_truncIdeal {n i : ℕ} (hi : n + 2 ≤ i) : xi i ∈ truncIdeal n :=
  Ideal.subset_span (Or.inr ⟨i, hi, rfl⟩)

/-- Unified Frobenius threshold membership: whenever $i \ge 1$ and $i + m \ge n + 2$,
$\xi_i^{2^m} \in I(n)$. -/
theorem xi_pow_two_pow_mem_truncIdeal_of_add_ge {n i m : ℕ} (hi : 1 ≤ i) (him : n + 2 ≤ i + m) :
    xi i ^ (2 ^ m) ∈ truncIdeal n := by
  rcases le_or_gt i (n + 1) with hle | hgt
  · exact xi_pow_mem_truncIdeal hi hle (Nat.pow_le_pow_right (by decide) (by omega))
  · exact Ideal.pow_mem_of_mem _ (xi_mem_truncIdeal (by omega)) _ (Nat.two_pow_pos m)

private lemma mem_truncIdeal_generators_iff {n : ℕ} {x : SteenrodHomology}
    (hx : x ∈ ({x | ∃ i ∈ Set.Icc 1 (n + 1), x = xi i ^ (2 ^ (n + 2 - i))} ∪
      {x | ∃ i, n + 2 ≤ i ∧ x = xi i})) :
    ∃ i j : ℕ, 1 ≤ i ∧ n + 2 ≤ i + j ∧ x = xi i ^ (2 ^ j) := by
  rcases hx with ⟨i, ⟨hi1, hi2⟩, rfl⟩ | ⟨i, hi, rfl⟩
  · exact ⟨i, n + 2 - i, hi1, by omega, rfl⟩
  · exact ⟨i, 0, by omega, by omega, by simp⟩

/-- Every Milnor truncation ideal $I(n) \triangleleft \mathcal{A}_*$ is an $\mathbb{F}_2$-Hopf
ideal. -/
instance instIsHopfIdealTruncIdeal (n : ℕ) : (truncIdeal n).IsHopfIdeal (ZMod 2) where
  counit_eq_zero := by
    -- Step 1: Every generator `ξ i ^ 2^j` (`i ≥ 1`) vanishes under the counit.
    have hle : truncIdeal n ≤
        RingHom.ker (Bialgebra.counitAlgHom (ZMod 2) SteenrodHomology).toRingHom := by
      rw [truncIdeal_def, Ideal.span_le]; intro x hx
      obtain ⟨i, j, hi, _, rfl⟩ := mem_truncIdeal_generators_iff hx
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
      change Coalgebra.counit (R := ZMod 2) (xi (k + 1) ^ (2 ^ j)) = 0
      rw [Bialgebra.counit_pow, counit_xi_succ, zero_pow (Nat.two_pow_pos j).ne']
    exact fun x hx ↦ hle hx
  map_mkQ_comul_eq_zero := by
    -- Step 2: Every summand of `(q_n ⊗ q_n) (Δ (ξ i ^ 2^j))` has a factor in `I(n)`.
    let q := Ideal.Quotient.mkₐ (ZMod 2) (truncIdeal n)
    let Φ := (Algebra.TensorProduct.map q q).comp (Bialgebra.comulAlgHom (ZMod 2) SteenrodHomology)
    have hle : truncIdeal n ≤ RingHom.ker Φ.toRingHom := by
      conv_lhs => rw [truncIdeal_def]
      rw [Ideal.span_le]; intro x hx
      obtain ⟨i, j, hi, hij, rfl⟩ := mem_truncIdeal_generators_iff hx
      change Φ (xi i ^ (2 ^ j)) = 0
      simp only [Φ, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_xi_pow_two_pow, map_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk; rw [Algebra.TensorProduct.map_tmul]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · have hq0 : q (xi (i - k) ^ (2 ^ (j + k))) = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).2
            (xi_pow_two_pow_mem_truncIdeal_of_add_ge (by omega) (by omega))
        rw [hq0, TensorProduct.zero_tmul]
      · have hq0 : q (xi k ^ (2 ^ j)) = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).2 (xi_pow_two_pow_mem_truncIdeal_of_add_ge hi hij)
        rw [hq0, TensorProduct.tmul_zero]
    exact fun x hx ↦ hle hx
  antipode_mem := by
    -- Step 3: Each composition monomial in `χ(ξ i ^ 2^j)` has its last factor in `I(n)`.
    have hle : truncIdeal n ≤ (truncIdeal n).comap antipodeAlgHom.toRingHom := by
      conv_lhs => rw [truncIdeal_def]
      rw [Ideal.span_le]; intro x hx
      obtain ⟨i, j, hi, hij, rfl⟩ := mem_truncIdeal_generators_iff hx
      change HopfAlgebra.antipode (ZMod 2) (xi i ^ (2 ^ j)) ∈ truncIdeal n
      rw [antipode_xi_pow_two_pow]; refine Ideal.sum_mem _ fun π _ ↦ ?_
      rw [compositionMonomial_def]
      have hlen : 0 < π.length := π.length_pos_of_pos hi
      let last : Fin π.length := ⟨π.length - 1, Nat.sub_lt hlen zero_lt_one⟩
      have hlast_sum : π.sizeUpTo last.val + π.blocksFun last = i := by
        have h1 := π.sizeUpTo_succ' last
        have h2 : last.val + 1 = π.length := Nat.sub_add_cancel hlen
        rw [h2, π.sizeUpTo_length] at h1; exact h1.symm
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
      exact Ideal.mul_mem_right _ _
        (xi_pow_two_pow_mem_truncIdeal_of_add_ge (π.one_le_blocksFun last) (by omega))
    exact fun x hx ↦ hle hx

/-- The $n$-th truncated Milnor quotient Hopf algebra $\mathcal{A}_*(n) = \mathcal{A}_* / I(n)$. -/
abbrev Truncated (n : ℕ) : Type := SteenrodHomology ⧸ truncIdeal n

/-- Quotient $\mathbb{F}_2$-algebra map $q_n \colon \mathcal{A}_* \to \mathcal{A}_*(n)$. -/
noncomputable def mkTrunc (n : ℕ) : SteenrodHomology →ₐ[ZMod 2] Truncated n :=
  Ideal.Quotient.mkₐ (ZMod 2) (truncIdeal n)

/-- Definitional expansion of `mkTrunc`. -/
lemma mkTrunc_def (n : ℕ) : mkTrunc n = Ideal.Quotient.mkₐ (ZMod 2) (truncIdeal n) := by rfl

/-- Evaluation of the quotient algebra map `mkTrunc n` as `Ideal.Quotient.mk`. -/
@[simp, grind =] lemma mkTrunc_apply (n : ℕ) (x : SteenrodHomology) :
    mkTrunc n x = Ideal.Quotient.mk (truncIdeal n) x := by rfl

/-- Canonical quotient $\mathbb{F}_2$-bialgebra map into $\mathcal{A}_*(n)$. -/
noncomputable def mkTruncBialgHom (n : ℕ) : SteenrodHomology →ₐc[ZMod 2] Truncated n :=
  Bialgebra.Quotient.mkBialgHom (truncIdeal n)

/-- Definitional expansion of `mkTruncBialgHom`. -/
lemma mkTruncBialgHom_def (n : ℕ) :
    mkTruncBialgHom n = Bialgebra.Quotient.mkBialgHom (truncIdeal n) := by rfl

/-- Evaluation of the quotient bialgebra map `mkTruncBialgHom n` as `Ideal.Quotient.mk`. -/
@[simp, grind =] lemma mkTruncBialgHom_apply (n : ℕ) (x : SteenrodHomology) :
    mkTruncBialgHom n x = Ideal.Quotient.mk (truncIdeal n) x := by rfl

/-- Truncated Milnor generator $\tilde{\xi}_{n, i} = q_n(\xi_i) \in \mathcal{A}_*(n)$. -/
noncomputable def xiTrunc (n i : ℕ) : Truncated n := Ideal.Quotient.mk (truncIdeal n) (xi i)

/-- Definitional expansion of `xiTrunc`. -/
lemma xiTrunc_def (n i : ℕ) : xiTrunc n i = Ideal.Quotient.mk (truncIdeal n) (xi i) := by rfl

/-- Degree-$0$ normalization $\tilde{\xi}_{n, 0} = 1$ in $\mathcal{A}_*(n)$. -/
@[simp, grind =] lemma xiTrunc_zero (n : ℕ) : xiTrunc n 0 = 1 := by
  rw [xiTrunc_def, xi_zero, map_one]

/-- Higher Milnor generators $\tilde{\xi}_{n, i}$ vanish in $\mathcal{A}_*(n)$ for $i \ge n + 2$. -/
theorem xiTrunc_eq_zero_of_ge {n i : ℕ} (hi : n + 2 ≤ i) : xiTrunc n i = 0 :=
  (Ideal.Quotient.eq_zero_iff_mem).2 (xi_mem_truncIdeal hi)

/-- Truncated nilpotence: $\tilde{\xi}_{n, i}^r = 0$ for $1 \le i \le n + 1$, $r \ge 2^{n+2-i}$. -/
theorem xiTrunc_pow_eq_zero_of_ge {n i r : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n + 1)
    (hr : 2 ^ (n + 2 - i) ≤ r) : xiTrunc n i ^ r = 0 := by
  rw [xiTrunc_def, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact xi_pow_mem_truncIdeal hi1 hi2 hr

/-- Vanishing of `Coalgebra.counit` on positive truncated generators $\tilde{\xi}_{n, k+1}$. -/
@[simp] lemma counit_xiTrunc_succ (n k : ℕ) :
    Coalgebra.counit (R := ZMod 2) (xiTrunc n (k + 1)) = 0 := by
  rw [xiTrunc_def, Bialgebra.Quotient.counit_mk, counit_xi_succ]

/-- Counit evaluation on truncated Milnor generators $\tilde{\xi}_{n, i}$. -/
lemma counit_xiTrunc (n i : ℕ) :
    Coalgebra.counit (R := ZMod 2) (xiTrunc n i) = if i = 0 then 1 else 0 := by
  rw [xiTrunc_def, Bialgebra.Quotient.counit_mk, counit_xi]

/-- Coproduct formula on $\tilde{\xi}_{n, i}$ in $\mathcal{A}_*(n)$. -/
theorem comul_xiTrunc (n i : ℕ) : Coalgebra.comul (R := ZMod 2) (xiTrunc n i) =
    ∑ k ∈ Finset.range (i + 1), (xiTrunc n (i - k) ^ (2 ^ k)) ⊗ₜ[ZMod 2] (xiTrunc n k) := by
  rw [xiTrunc_def, Bialgebra.Quotient.comul_mk, comul_xi, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [TensorProduct.map_tmul, xiTrunc_def]

/-- Frobenius $2^j$-power coproduct formula in $\mathcal{A}_*(n)$. -/
theorem comul_xiTrunc_pow_two_pow (n i j : ℕ) :
    Coalgebra.comul (R := ZMod 2) (xiTrunc n i ^ (2 ^ j)) =
      ∑ k ∈ Finset.range (i + 1),
        (xiTrunc n (i - k) ^ (2 ^ (j + k))) ⊗ₜ[ZMod 2] (xiTrunc n k ^ (2 ^ j)) := by
  rw [xiTrunc_def, ← map_pow, Bialgebra.Quotient.comul_mk, comul_xi_pow_two_pow, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [TensorProduct.map_tmul, xiTrunc_def]

/-- Primitive-plus-interior Frobenius $2^j$-power coproduct in $\mathcal{A}_*(n)$ ($i \ge 1$). -/
theorem comul_xiTrunc_pow_two_pow_of_pos {n i : ℕ} (hi : 1 ≤ i) (j : ℕ) :
    Coalgebra.comul (R := ZMod 2) (xiTrunc n i ^ (2 ^ j)) =
      (xiTrunc n i ^ (2 ^ j)) ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] (xiTrunc n i ^ (2 ^ j)) +
        ∑ k ∈ Finset.Icc 1 (i - 1),
          (xiTrunc n (i - k) ^ (2 ^ (j + k))) ⊗ₜ[ZMod 2] (xiTrunc n k ^ (2 ^ j)) := by
  rw [xiTrunc_def, ← map_pow, Bialgebra.Quotient.comul_mk, comul_xi_pow_two_pow_of_pos hi,
    map_add, map_add, map_sum]; simp [TensorProduct.map_tmul, xiTrunc_def]

/-- Ordered-partition antipode formula on $\tilde{\xi}_{n, i}$ in $\mathcal{A}_*(n)$. -/
theorem antipode_xiTrunc (n i : ℕ) : HopfAlgebra.antipode (ZMod 2) (xiTrunc n i) =
    ∑ π : Composition i, ∏ k : Fin π.length, xiTrunc n (π.blocksFun k) ^ (2 ^ (π.sizeUpTo k)) := by
  rw [xiTrunc_def, HopfAlgebra.Quotient.antipode_mk, antipode_xi_eq_sum_composition, map_sum]
  exact Finset.sum_congr rfl fun π _ ↦ by simp [map_prod, xiTrunc_def]

/-- Frobenius $2^j$-power ordered-partition antipode formula in $\mathcal{A}_*(n)$. -/
theorem antipode_xiTrunc_pow_two_pow (n i j : ℕ) :
    HopfAlgebra.antipode (ZMod 2) (xiTrunc n i ^ (2 ^ j)) =
      ∑ π : Composition i,
        ∏ k : Fin π.length, xiTrunc n (π.blocksFun k) ^ (2 ^ (π.sizeUpTo k + j)) := by
  rw [xiTrunc_def, ← map_pow, HopfAlgebra.Quotient.antipode_mk, antipode_xi_pow_two_pow, map_sum]
  exact Finset.sum_congr rfl fun π _ ↦ by rw [compositionMonomial_def, map_prod]; simp [xiTrunc_def]

/-- The antipode on $\mathcal{A}_*(n)$ is an involution. -/
@[simp] theorem antipode_antipode_truncated (n : ℕ) (x : Truncated n) :
    HopfAlgebra.antipode (ZMod 2) (HopfAlgebra.antipode (ZMod 2) x) = x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [HopfAlgebra.Quotient.antipode_mk, HopfAlgebra.Quotient.antipode_mk, antipode_antipode]

/-! ### 4. Canonical monomial basis of $\mathcal{A}_*(n)$ and non-cocommutativity -/

/-- Finite truncated Milnor exponent box
$E(n) = \prod_{i=0}^n \{0, \dots, 2^{n + 1 - i} - 1\}$ indexing the monomial basis of
$\mathcal{A}_*(n)$. -/
abbrev TruncatedExp (n : ℕ) : Type := ∀ i : Fin (n + 1), Fin (2 ^ (n + 1 - i.val))

/-- Truncated Milnor monomial
$\tilde{\xi}_n^r = \prod_{i=0}^n \tilde{\xi}_{n, i+1}^{r_i} \in \mathcal{A}_*(n)$. -/
noncomputable def truncMonomial (n : ℕ) (r : TruncatedExp n) : Truncated n :=
  ∏ i : Fin (n + 1), xiTrunc n (i.val + 1) ^ (r i).val

/-- Definitional expansion of `truncMonomial`. -/
lemma truncMonomial_def (n : ℕ) (r : TruncatedExp n) :
    truncMonomial n r = ∏ i : Fin (n + 1), xiTrunc n (i.val + 1) ^ (r i).val := by rfl

/-- Normalization of the zero-exponent truncated monomial: $\tilde{\xi}_n^0 = 1$. -/
@[simp, grind =] lemma truncMonomial_zero (n : ℕ) : truncMonomial n 0 = 1 :=
  Finset.prod_eq_one fun _ _ ↦ by simp

private noncomputable def expOfTrunc (n : ℕ) (r : TruncatedExp n) : ℕ →₀ ℕ :=
  ∑ i : Fin (n + 1), Finsupp.single i.val (r i).val

private lemma expOfTrunc_apply_of_le {n : ℕ} (r : TruncatedExp n) {k : ℕ} (hk : k ≤ n) :
    expOfTrunc n r k = (r ⟨k, Nat.lt_succ_of_le hk⟩).val := by
  change FunLike.evalAddMonoidHom (ℕ →₀ ℕ) k
      (∑ i : Fin (n + 1), Finsupp.single i.val (r i).val) =
    (r ⟨k, Nat.lt_succ_of_le hk⟩).val
  rw [map_sum, Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le hk⟩]
  · simp
  · intro j _ hjne
    have hval : j.val ≠ k := fun heq ↦ hjne (Fin.ext heq)
    simp [Finsupp.single_eq_of_ne hval.symm]
  · exact fun hnot ↦ (hnot (Finset.mem_univ _)).elim

private lemma expOfTrunc_apply_of_ge {n : ℕ} (r : TruncatedExp n) {k : ℕ} (hk : n + 1 ≤ k) :
    expOfTrunc n r k = 0 := by
  change FunLike.evalAddMonoidHom (ℕ →₀ ℕ) k
      (∑ i : Fin (n + 1), Finsupp.single i.val (r i).val) = 0
  rw [map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by simp [Finsupp.single_eq_of_ne (by omega : k ≠ j.val)]

private lemma expOfTrunc_injective (n : ℕ) : Function.Injective (expOfTrunc n) := by
  intro r₁ r₂ h; funext i; apply Fin.ext
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  have h1 := expOfTrunc_apply_of_le r₁ hi; have h2 := expOfTrunc_apply_of_le r₂ hi
  rw [h] at h1; exact h1.symm.trans h2

private lemma exists_expOfTrunc_of_bounds {n : ℕ} {d : ℕ →₀ ℕ}
    (h1 : ∀ k ≤ n, d k < 2 ^ (n + 1 - k)) (h2 : ∀ k, n + 1 ≤ k → d k < 1) :
    ∃ r : TruncatedExp n, d = expOfTrunc n r := by
  refine ⟨fun i ↦ ⟨d i.val, h1 i.val (Nat.le_of_lt_succ i.isLt)⟩, ?_⟩
  ext k
  rcases le_or_gt k n with hk | hk
  · rw [expOfTrunc_apply_of_le _ hk]
  · rw [expOfTrunc_apply_of_ge _ hk]
    have := h2 k hk
    omega

private lemma mk_monomial_expOfTrunc (n : ℕ) (r : TruncatedExp n) :
    Ideal.Quotient.mk (truncIdeal n) (MvPolynomial.monomial (expOfTrunc n r) (1 : ZMod 2)) =
      truncMonomial n r := by
  have hpoly : ∀ s : Finset (Fin (n + 1)),
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i.val (r i).val) (1 : ZMod 2) =
        ∏ i ∈ s, xi (i.val + 1) ^ (r i).val := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, xi_succ,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [expOfTrunc, hpoly Finset.univ, map_prod, truncMonomial_def]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, xiTrunc_def]

private noncomputable def rawCoord (n : ℕ) :
    SteenrodHomology →ₗ[ZMod 2] (TruncatedExp n → ZMod 2) :=
  LinearMap.pi fun r ↦ MvPolynomial.lcoeff (ZMod 2) (expOfTrunc n r)

private lemma rawCoord_apply (n : ℕ) (p : SteenrodHomology) (r : TruncatedExp n) :
    rawCoord n p r = p.coeff (expOfTrunc n r) := rfl

private lemma exists_expOfTrunc_of_le {n : ℕ} {b : ℕ →₀ ℕ} {r : TruncatedExp n}
    (hb : b ≤ expOfTrunc n r) : ∃ r' : TruncatedExp n, b = expOfTrunc n r' := by
  refine exists_expOfTrunc_of_bounds (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · have hbi : b k ≤ expOfTrunc n r k := hb k
    rw [expOfTrunc_apply_of_le r hk] at hbi
    exact lt_of_le_of_lt hbi (r ⟨k, Nat.lt_succ_of_le hk⟩).isLt
  · have hbk : b k ≤ expOfTrunc n r k := hb k
    rw [expOfTrunc_apply_of_ge r hk] at hbk
    omega

private lemma truncIdeal_le_ker_rawCoord (n : ℕ) :
    (truncIdeal n).restrictScalars (ZMod 2) ≤ LinearMap.ker (rawCoord n) := by
  let K : Ideal SteenrodHomology :=
    { carrier := {y | rawCoord n y = 0}
      add_mem' := fun hx hy ↦ by change rawCoord n (_ + _) = 0; rw [map_add, hx, hy, add_zero]
      zero_mem' := map_zero (rawCoord n)
      smul_mem' := fun p {y} hy ↦ by
        change rawCoord n (p * y) = 0; ext r
        rw [Pi.zero_apply, rawCoord_apply, MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        rw [Finset.mem_antidiagonal] at hab
        have hb_le : ab.2 ≤ expOfTrunc n r := fun k ↦ by
          have hk := congr($hab k); simp only [add_apply] at hk; omega
        obtain ⟨r', hr'⟩ := exists_expOfTrunc_of_le hb_le
        have hy0 : y.coeff (expOfTrunc n r') = 0 := congr($hy r')
        rw [hr', hy0, mul_zero] }
  change truncIdeal n ≤ K; conv_lhs => rw [truncIdeal_def]
  rw [Ideal.span_le]
  intro x hx; change rawCoord n x = 0; ext r; rw [Pi.zero_apply, rawCoord_apply]
  obtain ⟨i, j, hi, hij, rfl⟩ := mem_truncIdeal_generators_iff hx
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [xi_succ, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  refine ite_eq_right fun heq ↦ ?_
  have hval := congr($heq k)
  rw [Finsupp.single_eq_same] at hval
  rcases le_or_gt k n with hkn | hkn
  · rw [expOfTrunc_apply_of_le r hkn] at hval
    have hlt := (r ⟨k, Nat.lt_succ_of_le hkn⟩).isLt
    dsimp only at hlt
    have hpow : 2 ^ (n + 1 - k) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · rw [expOfTrunc_apply_of_ge r hkn] at hval
    have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
    omega

/-- Monomial-ideal membership characterization for $I(n)$: a pure monomial $X^d \in \mathcal{A}_*$
lies in $I(n)$ if and only if $d(k) \ge 2^{n+1-k}$ for some $k \le n$ or $d(k) \ge 1$ for some
$k \ge n + 1$. -/
theorem monomial_one_mem_truncIdeal_iff (n : ℕ) (d : ℕ →₀ ℕ) :
    MvPolynomial.monomial d (1 : ZMod 2) ∈ truncIdeal n ↔
      (∃ k ≤ n, 2 ^ (n + 1 - k) ≤ d k) ∨ (∃ k, n + 1 ≤ k ∧ 1 ≤ d k) := by
  refine ⟨fun hmem ↦ ?_, fun hcond ↦ ?_⟩
  · by_contra! hnot
    obtain ⟨r, hdr⟩ := exists_expOfTrunc_of_bounds hnot.1 hnot.2
    have h0 : rawCoord n (MvPolynomial.monomial d (1 : ZMod 2)) = 0 :=
      truncIdeal_le_ker_rawCoord n hmem
    have h1_eq_0 : rawCoord n (MvPolynomial.monomial d (1 : ZMod 2)) r = 0 := congr($h0 r)
    rw [rawCoord_apply, hdr, MvPolynomial.coeff_monomial, ite_eq_left rfl] at h1_eq_0
    exact one_ne_zero h1_eq_0
  · have hmul : ∀ (k m : ℕ), m ≤ d k →
        MvPolynomial.monomial d (1 : ZMod 2) =
          MvPolynomial.monomial (d - Finsupp.single k m) 1 * (xi (k + 1) ^ m) := fun k m hmk ↦ by
      have hsub : Finsupp.single k m + (d - Finsupp.single k m) = d := by
        ext j; simp only [add_apply, Finsupp.tsub_apply]
        rcases eq_or_ne j k with rfl | hne
        · rw [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hne]; omega
      rw [xi_succ, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
        add_comm, hsub]
    rcases hcond with ⟨k, hkn, hdk⟩ | ⟨k, hkn, hdk⟩
    · rw [hmul k (2 ^ (n + 1 - k)) hdk]
      exact Ideal.mul_mem_left _ _
        (xi_pow_mem_truncIdeal (Nat.succ_pos k) (by omega)
          (by rw [show n + 2 - (k + 1) = n + 1 - k by omega]))
    · rw [hmul k 1 hdk, pow_one]
      exact Ideal.mul_mem_left _ _ (xi_mem_truncIdeal (by omega))

private noncomputable def truncCoordLinearMap (n : ℕ) :
    Truncated n →ₗ[ZMod 2] (TruncatedExp n → ZMod 2) :=
  Submodule.liftQ ((truncIdeal n).restrictScalars (ZMod 2)) (rawCoord n)
    (truncIdeal_le_ker_rawCoord n)

private lemma truncCoordLinearMap_mk (n : ℕ) (p : SteenrodHomology) :
    truncCoordLinearMap n (Ideal.Quotient.mk (truncIdeal n) p) = rawCoord n p := rfl

private lemma truncCoordLinearMap_truncMonomial (n : ℕ) (r r' : TruncatedExp n) :
    truncCoordLinearMap n (truncMonomial n r) r' = if r = r' then 1 else 0 := by
  rw [← mk_monomial_expOfTrunc, truncCoordLinearMap_mk, rawCoord_apply,
    MvPolynomial.coeff_monomial]
  simp only [(expOfTrunc_injective n).eq_iff]
  exact if_congr eq_comm rfl rfl

private noncomputable def truncCoordInv (n : ℕ) :
    (TruncatedExp n → ZMod 2) →ₗ[ZMod 2] Truncated n where
  toFun f := ∑ r : TruncatedExp n, f r • truncMonomial n r
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum, mul_smul]

/-- Canonical coordinate $\mathbb{F}_2$-linear equivalence
$\Phi_n \colon \mathcal{A}_*(n) \xrightarrow{\sim} (E(n) \to \mathbb{F}_2)$ extracting truncated
monomial coefficients. -/
noncomputable def truncCoordEquiv (n : ℕ) :
    Truncated n ≃ₗ[ZMod 2] (TruncatedExp n → ZMod 2) :=
  { truncCoordLinearMap n with
    invFun := truncCoordInv n
    left_inv := fun x ↦ by
      -- Step 1: Verify `truncCoordInv n (truncCoordLinearMap n x) = x` on quotient monomials.
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      change truncCoordInv n (truncCoordLinearMap n (mkTrunc n p)) = mkTrunc n p
      induction p using MvPolynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
      | monomial d c =>
        have hsmul : MvPolynomial.monomial d c = c • MvPolynomial.monomial d (1 : ZMod 2) := by
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [hsmul, map_smul, map_smul, map_smul]; congr 1; rw [mkTrunc_apply]
        by_cases hmem : MvPolynomial.monomial d (1 : ZMod 2) ∈ truncIdeal n
        · rw [(Ideal.Quotient.eq_zero_iff_mem).2 hmem, map_zero, map_zero]
        · rw [monomial_one_mem_truncIdeal_iff, not_or] at hmem; push Not at hmem
          obtain ⟨r₀, hdr⟩ := exists_expOfTrunc_of_bounds hmem.1 hmem.2
          rw [hdr, mk_monomial_expOfTrunc]
          change ∑ r : TruncatedExp n,
            truncCoordLinearMap n (truncMonomial n r₀) r • truncMonomial n r = truncMonomial n r₀
          classical
          simp only [truncCoordLinearMap_truncMonomial, ite_smul, one_smul, zero_smul]
          rw [Finset.sum_eq_single r₀]
          · simp
          · intro r _ hne; simp [Ne.symm hne]
          · exact fun hnot ↦ (hnot (Finset.mem_univ _)).elim
    right_inv := fun f ↦ funext fun r' ↦ by
      -- Step 2: Verify `truncCoordLinearMap n (truncCoordInv n f) = f`.
      classical
      change truncCoordLinearMap n (∑ r : TruncatedExp n, f r • truncMonomial n r) r' = f r'
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        truncCoordLinearMap_truncMonomial, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single r']
      · simp
      · intro r _ hne; simp [hne]
      · exact fun hnot ↦ (hnot (Finset.mem_univ _)).elim }

/-- Evaluation of `truncCoordEquiv n` on a truncated basis monomial `truncMonomial n r`. -/
@[simp] lemma truncCoordEquiv_truncMonomial (n : ℕ) (r r' : TruncatedExp n) :
    truncCoordEquiv n (truncMonomial n r) r' = if r = r' then 1 else 0 :=
  truncCoordLinearMap_truncMonomial n r r'

/-- Explicit linear-combination expansion of `(truncCoordEquiv n).symm f`. -/
@[simp] lemma truncCoordEquiv_symm_apply (n : ℕ) (f : TruncatedExp n → ZMod 2) :
    (truncCoordEquiv n).symm f = ∑ r : TruncatedExp n, f r • truncMonomial n r := by rfl

/-- Canonical finite monomial $\mathbb{F}_2$-basis $(\tilde{\xi}_n^r)_{r \in E(n)}$ of
$\mathcal{A}_*(n) = \mathcal{A}_* / I(n)$. -/
noncomputable def truncBasis (n : ℕ) : Module.Basis (TruncatedExp n) (ZMod 2) (Truncated n) :=
  Module.Basis.ofEquivFun (truncCoordEquiv n)

/-- Identification of the `r`-th basis vector of `truncBasis n` with `truncMonomial n r`. -/
@[simp] lemma truncBasis_apply (n : ℕ) (r : TruncatedExp n) :
    truncBasis n r = truncMonomial n r := by
  classical
  have h := congr_fun (Module.Basis.coe_ofEquivFun (truncCoordEquiv n)) r
  rw [truncBasis, h, truncCoordEquiv_symm_apply, Finset.sum_eq_single r]
  · simp
  · intro r' _ hne; rw [Pi.single_eq_of_ne hne, zero_smul]
  · exact fun hnot ↦ (hnot (Finset.mem_univ _)).elim

/-- The coordinate equivalence `truncCoordEquiv n` equals `(truncBasis n).equivFun`. -/
lemma truncBasis_equivFun (n : ℕ) : (truncBasis n).equivFun = truncCoordEquiv n :=
  Module.Basis.equivFun_ofEquivFun (truncCoordEquiv n)

/-- Coordinate extraction for `truncBasis n` via `truncCoordEquiv n`. -/
@[simp] lemma truncBasis_repr_apply (n : ℕ) (x : Truncated n) (r : TruncatedExp n) :
    (truncBasis n).repr x r = truncCoordEquiv n x r :=
  Module.Basis.ofEquivFun_repr_apply (truncCoordEquiv n) x r

/-- Distinct truncated exponent tuples $r \in E(n)$ define distinct monomials in
$\mathcal{A}_*(n)$. -/
theorem truncMonomial_injective (n : ℕ) : Function.Injective (truncMonomial n) := by
  have heq : truncMonomial n = ⇑(truncBasis n) := funext fun r ↦ (truncBasis_apply n r).symm
  rw [heq]; exact (truncBasis n).injective

/-- Every truncated Milnor basis monomial $\tilde{\xi}_n^r$ ($r \in E(n)$) is nonzero in
$\mathcal{A}_*(n)$. -/
theorem truncMonomial_ne_zero (n : ℕ) (r : TruncatedExp n) : truncMonomial n r ≠ 0 := by
  intro h0
  have h1 : truncCoordEquiv n (truncMonomial n r) r = 0 := by rw [h0, map_zero, Pi.zero_apply]
  rw [truncCoordEquiv_truncMonomial, ite_eq_left rfl] at h1
  exact one_ne_zero h1

/-- Below the truncation bound ($i \ge 1$, $i + j \le n + 1$), the Frobenius power
$\tilde{\xi}_{n, i}^{2^j}$ is nonzero in $\mathcal{A}_*(n)$. -/
theorem xiTrunc_pow_two_pow_ne_zero {n i j : ℕ} (hi : 1 ≤ i) (hij : i + j ≤ n + 1) :
    xiTrunc n i ^ (2 ^ j) ≠ 0 := by
  let i₀ : Fin (n + 1) := ⟨i - 1, by omega⟩
  have hj_lt : 2 ^ j < 2 ^ (n + 1 - i₀.val) :=
    Nat.pow_lt_pow_right (by decide) (by dsimp [i₀]; omega)
  let r : TruncatedExp n := fun a ↦ if h : a = i₀ then ⟨2 ^ j, h ▸ hj_lt⟩ else 0
  have hmon : truncMonomial n r = xiTrunc n i ^ (2 ^ j) := by
    rw [truncMonomial_def, Finset.prod_eq_single i₀]
    · simp [r, i₀, Nat.sub_add_cancel hi]
    · intro a _ hne; simp [r, hne]
    · exact fun hnot ↦ (hnot (Finset.mem_univ _)).elim
  rw [← hmon]; exact truncMonomial_ne_zero n r

/-- **Non-cocommutativity of $\mathcal{A}_*(1)$**: the coproduct of $\tilde{\xi}_{1, 2}$ is not
invariant under swapping tensor factors. -/
theorem comul_xiTrunc_one_two_ne_comm :
    Coalgebra.comul (R := ZMod 2) (xiTrunc 1 2) ≠
      (TensorProduct.comm (ZMod 2) (Truncated 1) (Truncated 1))
        (Coalgebra.comul (R := ZMod 2) (xiTrunc 1 2)) := by
  -- Step 1: Identify the four truncated basis monomials appearing in `Δ(ξ̃_{1,2})`.
  let r₀₀ : TruncatedExp 1 := 0
  let r₁₀ : TruncatedExp 1 := fun a ↦ if h : a = 0 then ⟨1, by subst h; decide⟩ else 0
  let r₂₀ : TruncatedExp 1 := fun a ↦ if h : a = 0 then ⟨2, by subst h; decide⟩ else 0
  let r₀₁ : TruncatedExp 1 := fun a ↦ if h : a = 1 then ⟨1, by subst h; decide⟩ else 0
  have h_one : (1 : Truncated 1) = truncMonomial 1 r₀₀ := (truncMonomial_zero 1).symm
  have h_xi1 : xiTrunc 1 1 = truncMonomial 1 r₁₀ := by
    rw [truncMonomial_def, Fin.prod_univ_two]; simp [r₁₀]
  have h_xi1_sq : xiTrunc 1 1 ^ 2 = truncMonomial 1 r₂₀ := by
    rw [truncMonomial_def, Fin.prod_univ_two]; simp [r₂₀]
  have h_xi2 : xiTrunc 1 2 = truncMonomial 1 r₀₁ := by
    rw [truncMonomial_def, Fin.prod_univ_two]; simp [r₀₁]
  have hne_00_20 : r₀₀ ≠ r₂₀ := fun h ↦ by
    have := congr_arg (fun f ↦ (f 0).val) h; simp [r₀₀, r₂₀] at this
  have hne_01_20 : r₀₁ ≠ r₂₀ := fun h ↦ by
    have := congr_arg (fun f ↦ (f 0).val) h; simp [r₀₁, r₂₀] at this
  have hne_10_20 : r₁₀ ≠ r₂₀ := fun h ↦ by
    have := congr_arg (fun f ↦ (f 0).val) h; simp [r₁₀, r₂₀] at this
  -- Step 2: Pair with the coordinate bilinear functional detecting `(ξ̃_{1,1}^2, ξ̃_{1,1})`.
  let f₂ : Truncated 1 →ₗ[ZMod 2] ZMod 2 :=
    (LinearMap.proj r₂₀).comp (truncCoordEquiv 1).toLinearMap
  let f₁ : Truncated 1 →ₗ[ZMod 2] ZMod 2 :=
    (LinearMap.proj r₁₀).comp (truncCoordEquiv 1).toLinearMap
  let B : Truncated 1 ⊗[ZMod 2] Truncated 1 →ₗ[ZMod 2] ZMod 2 :=
    TensorProduct.lift ((LinearMap.mul (ZMod 2) (ZMod 2)).compl₁₂ f₂ f₁)
  have hc : Coalgebra.comul (R := ZMod 2) (xiTrunc 1 2) =
      xiTrunc 1 2 ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] xiTrunc 1 2 +
        (xiTrunc 1 1 ^ 2) ⊗ₜ[ZMod 2] xiTrunc 1 1 := by
    simpa [Finset.Icc_self] using comul_xiTrunc_pow_two_pow_of_pos (n := 1) (i := 2) (by decide) 0
  intro heq
  have hB := congr_arg B heq
  rw [hc, h_one, h_xi1_sq, h_xi1, h_xi2] at hB
  simp only [B, f₂, f₁, map_add, TensorProduct.comm_tmul, TensorProduct.lift.tmul,
    LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap,
    LinearMap.proj_apply, truncCoordEquiv_truncMonomial,
    hne_00_20, hne_01_20, hne_10_20, ↓reduceIte, zero_mul, one_mul, add_zero, zero_add] at hB
  exact one_ne_zero hB

/-- **Non-cocommutativity of $\mathcal{A}_*$**: $\Delta(\xi_2) \ne \tau(\Delta(\xi_2))$ in
$\mathcal{A}_* \otimes_{\mathbb{F}_2} \mathcal{A}_*$. -/
theorem comul_xi_two_ne_comm :
    Coalgebra.comul (R := ZMod 2) (xi 2) ≠
      (TensorProduct.comm (ZMod 2) SteenrodHomology SteenrodHomology)
        (Coalgebra.comul (R := ZMod 2) (xi 2)) := by
  intro heq
  apply comul_xiTrunc_one_two_ne_comm
  let q := (Ideal.Quotient.mkₐ (ZMod 2) (truncIdeal 1)).toLinearMap
  have hmap := congr_arg (TensorProduct.map q q) heq
  have hcomm :
      TensorProduct.map q q
        ((TensorProduct.comm (ZMod 2) SteenrodHomology SteenrodHomology)
          (Coalgebra.comul (R := ZMod 2) (xi 2))) =
      (TensorProduct.comm (ZMod 2) (Truncated 1) (Truncated 1))
        (TensorProduct.map q q (Coalgebra.comul (R := ZMod 2) (xi 2))) := by
    have hex :
        (TensorProduct.map q q).comp
          (TensorProduct.comm (ZMod 2) SteenrodHomology SteenrodHomology).toLinearMap =
        (TensorProduct.comm (ZMod 2) (Truncated 1) (Truncated 1)).toLinearMap.comp
          (TensorProduct.map q q) := by ext x y; rfl
    exact congr($hex (Coalgebra.comul (R := ZMod 2) (xi 2)))
  rw [hcomm] at hmap
  simpa only [q, ← Bialgebra.Quotient.comul_mk, ← xiTrunc_def] using hmap

end PaperLib.AlgebraicTopology.SteenrodHomology
