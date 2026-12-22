module

public import PaperLib.Combinatorics.SymmetricFunction.CompletedPlethysm
public import PaperLib.Combinatorics.SymmetricFunction.KroneckerComul
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TauCeti.Algebra.Coalgebra.Conilpotent

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy

/-!
# Hall-Adjoint Skew-Plethysm Operators and Lyndon Symmetric Functions

This module develops Hall-adjoint skew-plethysm operators and Lyndon symmetric functions on
`TauCeti.SymmetricFunction R` and `TauCeti.SymmetricFunction.CompletedSymmetricFunction R`:

1. **Hall-adjoint skew-plethysm operators**:
   - `TauCeti.SymmetricFunction.adjPlethysmToCompleted`: general adjoint operator
     $f[G^\perp] : \Lambda_R \to \widehat{\Lambda}_R$ for arbitrary $G \in \widehat{\Lambda}_R$
     (allowing $G_0 \neq 0$), satisfying $\langle h, f[G^\perp] \rangle = \langle f, h[G] \rangle$,
     the $(d+1)$-fold iterated coproduct formula
     `TauCeti.SymmetricFunction.adjPlethysmToCompleted_sum`, and constant evaluation
     $f[(m \cdot 1)^\perp] = \varepsilon(f) H^m$ (`adjPlethysmToCompleted_natCast_smul_one`)
     together with $f[H^\perp] = H \cdot \iota(f[H_+^\perp])$ (`adjPlethysmToCompleted_totalH`).
   - `TauCeti.SymmetricFunction.adjPlethysmCompleted`: polynomial-codomain restriction when
     $G_0 = 0$, with degree halving when $G_0 = G_1 = 0$.
2. **Lyndon symmetric functions and skew-plethysm factorization**:
   `TauCeti.SymmetricFunction.lyndonSymm` ($L_n = \frac{1}{n} \sum_{d \mid n} \mu(d) p_d^{n/d}$),
   `TauCeti.SymmetricFunction.totalLyndon` ($L = \sum_{n \ge 1} L_n$),
   `TauCeti.SymmetricFunction.totalLyndonTail` ($L_{\ge 2} = \sum_{n \ge 2} L_n$),
   $\mathbb{Z}$-integrality of $L_n$, and the Lyndon skew-plethysm factorization
   $f[L^\perp] = \mu((\mathrm{id} \otimes (L_{\ge 2}^\perp))(\Delta f))$.

## Main declarations

- `TauCeti.SymmetricFunction.adjPlethysmToCompleted`,
  `TauCeti.SymmetricFunction.adjPlethysmToCompleted_sum`,
  `TauCeti.SymmetricFunction.adjPlethysmToCompleted_natCast_smul_one`,
  `TauCeti.SymmetricFunction.adjPlethysmToCompleted_totalH`: general adjoint skew-plethysm into
  $\widehat{\Lambda}_R$, iterated coproduct expansion, and constant-series evaluation.
- `TauCeti.SymmetricFunction.adjPlethysmCompleted`: polynomial-codomain adjoint skew-plethysm
  when $G_0 = 0$, with degree-halving theorem.
- `TauCeti.SymmetricFunction.lyndonSymm`, `TauCeti.SymmetricFunction.totalLyndon`,
  `TauCeti.SymmetricFunction.totalLyndonTail`,
  `TauCeti.SymmetricFunction.exists_integral_lyndonSymm`,
  `TauCeti.SymmetricFunction.adjPlethysmCompleted_totalLyndon`,
  `TauCeti.SymmetricFunction.adjPlethysmCompleted_totalLyndonTail_apply_eq_zero_of_two_mul_lt`:
  Lyndon symmetric functions, $\mathbb{Z}$-integrality, and Lyndon skew-plethysm factorization.

## References

* Christopher Ryba, *Kronecker Comultiplication of Stable Characters and Restriction From
  $S_{mn}$ to $S_m \times S_n$*, arXiv:2112.01456 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti.SymmetricFunction

open DirectSum Finset MvPolynomial TensorProduct

private theorem of_eq_sum_stableSchur {R : Type*} [CommRing R] (m : ℕ)
    (v : stableSymmetricSubmodule R m) :
    DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) m v =
      ∑ ν : m.Partition, (stableSchurBasis R m).repr v ν • DirectSum.of _ m (stableSchur R ν) := by
  conv_lhs => rw [← (stableSchurBasis R m).sum_repr v, ← DirectSum.lof_eq_of R, map_sum]
  exact Finset.sum_congr rfl fun ν _ ↦ by
    rw [map_smul, stableSchurBasis_apply, DirectSum.lof_eq_of]

/-! ### 1. Hall-adjoint skew-plethysm operators $f[G^\perp]$ -/

section AdjPlethysm

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- **Hall-adjoint skew-plethysm operator $f \mapsto f[G^\perp]$** on $\Lambda_R$ for any
$G \in \widehat{\Lambda}_R$ with $G_0 = 0$, defined on homogeneous elements $f_n \in \Lambda_R^n$
by $f_n[G^\perp] = \sum_{m=0}^n \sum_{\mu \vdash m} \langle f_n, s_\mu[G] \rangle \, s_\mu$. -/
@[expose] noncomputable def adjPlethysmCompleted (G : CompletedSymmetricFunction R)
    (_hG0 : G.coeff 0 = 0) :
    Module.End R (SymmetricFunction R) :=
  DirectSum.toModule R ℕ (SymmetricFunction R) fun n ↦
    { toFun u := ∑ m ∈ Finset.range (n + 1), ∑ μ : m.Partition,
        hallInnerCompleted (DirectSum.of _ n u)
          (plethysmCompleted R (DirectSum.of _ m (stableSchur R μ)) G) •
          DirectSum.of _ m (stableSchur R μ)
      map_add' u₁ u₂ := by
        simp only [map_add, hallInnerCompleted_add_left, add_smul, Finset.sum_add_distrib]
      map_smul' c u := by
        simp only [DirectSum.of_smul, hallInnerCompleted_smul_left, mul_smul,
          Finset.smul_sum, RingHom.id_apply] }

variable {R}

@[simp, grind =] theorem adjPlethysmCompleted_of (G : CompletedSymmetricFunction R)
    (hG0 : G.coeff 0 = 0) (n : ℕ) (u : stableSymmetricSubmodule R n) :
    adjPlethysmCompleted R G hG0 (DirectSum.of _ n u) =
      ∑ m ∈ Finset.range (n + 1), ∑ μ : m.Partition,
        hallInnerCompleted (DirectSum.of _ n u)
          (plethysmCompleted R (DirectSum.of _ m (stableSchur R μ)) G) •
          DirectSum.of _ m (stableSchur R μ) := by
  rw [← DirectSum.lof_eq_of R]
  exact DirectSum.toModule_lof R _ _

/-- **Defining Hall adjointness of $f[G^\perp]$**:
$\langle f[G^\perp], h \rangle = \langle f, h[G] \rangle$ for all $f, h \in \Lambda_R$. -/
@[simp, grind =] theorem hallInner_adjPlethysmCompleted (G : CompletedSymmetricFunction R)
    (hG0 : G.coeff 0 = 0) (f h : SymmetricFunction R) :
    hallInner R (adjPlethysmCompleted R G hG0 f) h =
      hallInnerCompleted f (plethysmCompleted R h G) := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | add f₁ f₂ hf₁ hf₂ =>
    simp only [map_add, LinearMap.add_apply, hallInnerCompleted_add_left, hf₁, hf₂]
  | of n u =>
    induction h using DirectSum.induction_on with
    | zero =>
      simp only [map_zero, hallInnerCompleted_of, ← plethysmCompletedHom_apply,
        CompletedSymmetricFunction.zero_coeff]
    | add h₁ h₂ hh₁ hh₂ =>
      simp only [map_add, ← plethysmCompletedHom_apply, hallInnerCompleted_add_right, hh₁, hh₂]
    | of k v =>
      rw [of_eq_sum_stableSchur k v, map_sum, ← plethysmCompletedHom_apply, map_sum,
        hallInnerCompleted_sum_right]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [map_smul, map_smul, plethysmCompletedHom_apply, hallInnerCompleted_smul_right]; congr 1
      rw [adjPlethysmCompleted_of, map_sum, LinearMap.sum_apply]
      by_cases hkn : k ≤ n
      · rw [Finset.sum_eq_single k]
        · rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single ν]
          · rw [map_smul, LinearMap.smul_apply, hallInner_of_of, stableHallInner_stableSchur,
              ite_eq_left rfl, smul_eq_mul, mul_one, ← plethysmCompletedHom_apply]
          · intro μ _ hμν
            rw [map_smul, LinearMap.smul_apply, hallInner_of_of, stableHallInner_stableSchur,
              ite_eq_right hμν, smul_zero]
          · intro hnot; exact absurd (Finset.mem_univ ν) hnot
        · intro m _ hmk
          rw [map_sum, LinearMap.sum_apply]
          exact Finset.sum_eq_zero fun μ _ ↦ by
            rw [map_smul, LinearMap.smul_apply, hallInner_of_of_of_ne hmk, smul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hnot
      · have hnk : n < k := Nat.lt_of_not_le hkn
        rw [Finset.sum_eq_zero fun m hm ↦ ?_]
        · rw [hallInnerCompleted_of,
            plethysmCompleted_of_coeff_eq_zero_of_lt hG0 (stableSchur R ν) hnk, map_zero]
        · have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          rw [map_sum, LinearMap.sum_apply]
          exact Finset.sum_eq_zero fun μ _ ↦ by
            rw [map_smul, LinearMap.smul_apply, hallInner_of_of_of_ne (by omega), smul_zero]

/-- **Degree non-increase of $f[G^\perp]$**: if $f$ vanishes above degree $D$, then $f[G^\perp]$
vanishes above degree $D$. -/
theorem adjPlethysmCompleted_apply_eq_zero_of_lt (G : CompletedSymmetricFunction R)
    (hG0 : G.coeff 0 = 0) {D : ℕ} (f : SymmetricFunction R) (hf : ∀ k, D < k → f k = 0)
    {m : ℕ} (hm : D < m) :
    (adjPlethysmCompleted R G hG0 f) m = 0 := by
  refine (nondegenerate_stableHallInner (R := R) (n := m)).1 _ fun w ↦ ?_
  rw [stableHallInner_comm, ← hallInner_of_left, SymmetricFunction.hallInner_comm,
    hallInner_adjPlethysmCompleted,
    hallInnerCompleted_eq_sum_of_subset f _ (Finset.range (D + 1)) (fun k hk ↦ by
      rw [Finset.mem_range]; by_contra hle; exact hk (hf k (by omega)))]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [plethysmCompleted_of_coeff_eq_zero_of_lt hG0 w (by omega), map_zero]

/-- **Observation (degree halving for $G_0 = G_1 = 0$)**: if $G_0 = G_1 = 0$ and $f$ vanishes
above degree $D$, then $f[G^\perp]$ vanishes in all degrees $m$ with $2 m > D$. -/
theorem adjPlethysmCompleted_apply_eq_zero_of_two_mul_lt (G : CompletedSymmetricFunction R)
    (hG0 : G.coeff 0 = 0) (hG1 : G.coeff 1 = 0) {D : ℕ} (f : SymmetricFunction R)
    (hf : ∀ k, D < k → f k = 0) {m : ℕ} (hm : D < 2 * m) :
    (adjPlethysmCompleted R G hG0 f) m = 0 := by
  refine (nondegenerate_stableHallInner (R := R) (n := m)).1 _ fun w ↦ ?_
  rw [stableHallInner_comm, ← hallInner_of_left, SymmetricFunction.hallInner_comm,
    hallInner_adjPlethysmCompleted,
    hallInnerCompleted_eq_sum_of_subset f _ (Finset.range (D + 1)) (fun k hk ↦ by
      rw [Finset.mem_range]; by_contra hle; exact hk (hf k (by omega)))]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [plethysmCompleted_of_coeff_eq_zero_of_two_mul_lt hG0 hG1 w (by omega), map_zero]

/-- **Proposition (additive comultiplication law for $f[G^\perp]$)**: for
$G, H \in \widehat{\Lambda}_R$ with $G_0 = H_0 = 0$,
$f[(G + H)^\perp] = \mu_R(((G^\perp) \otimes_R (H^\perp))(\Delta f))$. -/
theorem adjPlethysmCompleted_add (G H : CompletedSymmetricFunction R)
    (hG0 : G.coeff 0 = 0) (hH0 : H.coeff 0 = 0) (f : SymmetricFunction R) :
    adjPlethysmCompleted R (G + H) (by simp [hG0, hH0]) f =
      LinearMap.mul' R (SymmetricFunction R)
        (TensorProduct.map (adjPlethysmCompleted R G hG0) (adjPlethysmCompleted R H hH0)
          (Coalgebra.comul (R := R) f)) := by
  refine hallInner_injective <| LinearMap.ext fun u ↦ ?_
  rw [hallInner_adjPlethysmCompleted, plethysmCompleted_add_right]
  have hbi_symm : ∀ (w₁ w₂ : BiSym R), biHallInner R w₁ w₂ = biHallInner R w₂ w₁ := by
    intro w₁ w₂
    induction w₁ using TensorProduct.inductionOn with
    | tmul x₁ y₁ =>
      induction w₂ using TensorProduct.inductionOn with
      | tmul x₂ y₂ =>
        simp only [biHallInner_tmul]
        rw [SymmetricFunction.hallInner_comm x₁ x₂, SymmetricFunction.hallInner_comm y₁ y₂]
      | add x y hx hy =>
        simp only [map_add, LinearMap.add_apply, hx, hy]
    | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, hx, hy]
  have hmul_rhs (w : BiSym R) :
      hallInner R (LinearMap.mul' R (SymmetricFunction R) w) u =
        biHallInner R w (Coalgebra.comul (R := R) u) := by
    induction w using TensorProduct.inductionOn with
    | tmul x y =>
      rw [LinearMap.mul'_apply, SymmetricFunction.hallInner_comm, ← biHallInner_comul_tmul,
        hbi_symm]
    | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, hx, hy]
  rw [hmul_rhs]
  induction f using DirectSum.induction_on with
  | zero => simp
  | add f₁ f₂ hf₁ hf₂ =>
    simp only [hallInnerCompleted_add_left, map_add, LinearMap.add_apply, hf₁, hf₂]
  | of n v =>
    have htrunc_mul : ∀ a b : SymmetricFunction R,
        (plethysmCompleted R a G * plethysmCompleted R b H).coeff n =
          (plethysm R a (completedTrunc R n G) * plethysm R b (completedTrunc R n H)) n := by
      intro a b
      have hrhs : (ofSymmetricFunction R
          (plethysm R a (completedTrunc R n G) * plethysm R b (completedTrunc R n H))).coeff n =
          (plethysm R a (completedTrunc R n G) * plethysm R b (completedTrunc R n H)) n :=
        ofSymmetricFunction_coeff R _ n
      rw [← hrhs]
      refine stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_
      rw [CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff, map_mul,
        CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rcases p with ⟨i, j⟩
      have hij : i + j = n := mem_antidiagonal.mp hp
      have hi : i ≤ n := by omega
      have hj : j ≤ n := by omega
      rw [plethysmCompleted_coeff_eq_trunc a G hi, plethysmCompleted_coeff_eq_trunc b H hj,
        ofSymmetricFunction_coeff, ofSymmetricFunction_coeff]
    have htmul_bounded (a b : SymmetricFunction R) {c₁ c₂ : ℕ}
        (hc₁ : c₁ ≤ n) (hc₂ : c₂ ≤ n)
        (w₁ : stableSymmetricSubmodule R c₁) (w₂ : stableSymmetricSubmodule R c₂) :
        biHallInner R
            (TensorProduct.map (adjPlethysmCompleted R G hG0) (adjPlethysmCompleted R H hH0)
              (DirectSum.of _ c₁ w₁ ⊗ₜ[R] DirectSum.of _ c₂ w₂)) (a ⊗ₜ[R] b) =
          biHallInner R (DirectSum.of _ c₁ w₁ ⊗ₜ[R] DirectSum.of _ c₂ w₂)
            (plethysm R a (completedTrunc R n G) ⊗ₜ[R] plethysm R b (completedTrunc R n H)) := by
      simp only [TensorProduct.map_tmul, biHallInner_tmul, hallInner_adjPlethysmCompleted,
        hallInnerCompleted_of, plethysmCompleted_coeff_eq_trunc a G hc₁,
        plethysmCompleted_coeff_eq_trunc b H hc₂, hallInner_of_left]
    have hpair : ∀ (z : BiSym R),
        hallInnerCompleted (DirectSum.of _ n v)
          (LinearMap.mul' R (CompletedSymmetricFunction R)
            (TensorProduct.map (plethysmCompletedHom R G).toLinearMap
              (plethysmCompletedHom R H).toLinearMap z)) =
        biHallInner R
          (TensorProduct.map (adjPlethysmCompleted R G hG0) (adjPlethysmCompleted R H hH0)
            (Coalgebra.comul (R := R) (DirectSum.of _ n v))) z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
          plethysmCompletedHom_apply]
        rw [hallInnerCompleted_of, htrunc_mul a b, ← hallInner_of_left,
          ← biHallInner_comul_tmul, of_eq_sum_stableSchur n v, map_sum (Coalgebra.comul (R := R)),
          map_sum (TensorProduct.map (adjPlethysmCompleted R G hG0)
            (adjPlethysmCompleted R H hH0)),
          LinearMap.map_sum₂, map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun (lam : n.Partition) _ ↦ ?_
        rw [map_smul, map_smul, map_smul, map_smul, LinearMap.smul_apply]
        congr 1
        rw [comul_of_stableSchur,
          map_sum (TensorProduct.map (adjPlethysmCompleted R G hG0)
            (adjPlethysmCompleted R H hH0)),
          LinearMap.map_sum₂, map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun (mu : YoungDiagram) hmu ↦ ?_
        have hmu_le : mu ≤ YoungDiagram.ofPartition lam := YoungDiagram.mem_subdiagrams.mp hmu
        have hc1 : mu.card ≤ n := by
          simpa [YoungDiagram.card_ofPartition] using Finset.card_le_card hmu_le
        exact (htmul_bounded a b hc1
          (by rw [YoungDiagram.card_ofPartition]; exact Nat.sub_le _ _)
          (stableSchur R (shapePartition mu))
          (stableSkewSchur R mu (YoungDiagram.ofPartition lam))).symm
      | add z₁ z₂ hz₁ hz₂ =>
        simp only [map_add, hallInnerCompleted_add_right, hz₁, hz₂]
    exact hpair (Coalgebra.comul (R := R) u)

/-- Right plethysm by $p_1$ is the identity algebra endomorphism of $\Lambda_R$. -/
@[simp, grind =] theorem plethysmRightHom_of_stablePsum_one :
    plethysmRightHom R (DirectSum.of _ 1 (stablePsum R one_ne_zero)) =
      AlgHom.id R (SymmetricFunction R) :=
  AlgHom.ext plethysm_p1_right

/-- Right plethysm $f[p_1] = f$. -/
@[grind =] theorem plethysm_of_stablePsum_one (f : SymmetricFunction R) :
    plethysm R f (DirectSum.of _ 1 (stablePsum R one_ne_zero)) = f := by
  rw [← plethysmRightHom_apply, plethysmRightHom_of_stablePsum_one, AlgHom.id_apply]

/-- Completed plethysm $f[\widehat{p}_1] = \widehat{f}$. -/
@[grind =] theorem plethysmCompleted_ofSymmetricFunction_p1 (f : SymmetricFunction R) :
    plethysmCompleted R f
      (ofSymmetricFunction R (DirectSum.of _ 1 (stablePsum R one_ne_zero))) =
      ofSymmetricFunction R f := by
  rw [plethysmCompleted_ofSymmetricFunction, plethysm_of_stablePsum_one]

/-- Skew-plethysm adjoint by $p_1$ is the identity operator: $f[p_1^\perp] = f$. -/
@[simp, grind =] theorem adjPlethysmCompleted_ofSymmetricFunction_p1
    (h0 : (ofSymmetricFunction R (DirectSum.of _ 1 (stablePsum R one_ne_zero))).coeff 0 = 0)
    (f : SymmetricFunction R) :
    adjPlethysmCompleted R
      (ofSymmetricFunction R (DirectSum.of _ 1 (stablePsum R one_ne_zero))) h0 f = f := by
  refine hallInner_injective <| LinearMap.ext fun h ↦ ?_
  rw [hallInner_adjPlethysmCompleted, plethysmCompleted_ofSymmetricFunction_p1,
    hallInnerCompleted_ofSymmetricFunction]

omit [Algebra ℚ R] in
private theorem exists_smul_stableSymmetricOne (u : stableSymmetricSubmodule R 0) :
    ∃ c : R, u = c • stableSymmetricOne R := by
  let p0 : (0 : ℕ).Partition := Nat.Partition.indiscrete 0
  refine ⟨(stableSchurBasis R 0).repr u p0, ?_⟩
  conv_lhs => rw [← (stableSchurBasis R 0).sum_repr u]
  rw [Finset.sum_eq_single p0 (fun ν _ hne ↦ absurd (Nat.Partition.ext (by
      simp)) hne)
    (fun h ↦ absurd (Finset.mem_univ _) h), stableSchurBasis_apply, stableSchur_partition_zero]

omit [Algebra ℚ R] in
private theorem mul_apply_eq_zero_of_vanish {A B : SymmetricFunction R} {n m₁ m₂ : ℕ}
    (hA : ∀ p₁ < m₁, A p₁ = 0) (hB : ∀ p₂ < m₂, B p₂ = 0) (hn : n < m₁ + m₂) :
    (A * B) n = 0 := by
  rw [← ofSymmetricFunction_coeff R (A * B) n, map_mul]
  refine stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_
  rw [CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff, map_zero, Submodule.coe_zero]
  refine Finset.sum_eq_zero fun ⟨p₁, p₂⟩ hp ↦ ?_
  have hp12 : p₁ + p₂ = n := mem_antidiagonal.mp hp
  rw [ofSymmetricFunction_coeff, ofSymmetricFunction_coeff]
  rcases lt_or_ge p₁ m₁ with h1 | h1
  · rw [hA p₁ h1, map_zero, Submodule.coe_zero, zero_mul]
  · rw [hB p₂ (by omega), map_zero, Submodule.coe_zero, mul_zero]

/-- When $G_0 = 0$ and $G_1 = p_1$, the degree-$m$ component of $u[G]$ for homogeneous
$u \in \Lambda_R^m$ equals $u$. -/
theorem plethysmCompleted_of_coeff_self {G : CompletedSymmetricFunction R}
    (hG0 : G.coeff 0 = 0) (hG1 : G.coeff 1 = stablePsum R one_ne_zero) {m : ℕ}
    (u : stableSymmetricSubmodule R m) :
    (plethysmCompleted R (DirectSum.of _ m u) G).coeff m = u := by
  classical
  rcases eq_or_ne m 0 with rfl | hm0
  · obtain ⟨c, rfl⟩ := exists_smul_stableSymmetricOne u
    have h0 : (DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) 0 (c • stableSymmetricOne R) :
        SymmetricFunction R) = algebraMap R (SymmetricFunction R) c := by
      rw [DirectSum.of_smul, of_stableSymmetricOne, Algebra.algebraMap_eq_smul_one]
    rw [h0, ← plethysmCompletedHom_apply, AlgHom.commutes,
      CompletedSymmetricFunction.algebraMap_coeff_zero]
  · set p1 : SymmetricFunction R := DirectSum.of _ 1 (stablePsum R one_ne_zero)
    set G' : SymmetricFunction R := completedTrunc R m G
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hdiff_van : ∀ j < 2, (G' - p1) j = 0 := by
      intro j hj
      rw [DirectSum.sub_apply]
      rcases eq_or_ne j 0 with rfl | hj0
      · rw [completedTrunc_apply_of_le G (Nat.zero_le m), hG0,
          DirectSum.of_eq_of_ne (β := fun k ↦ stableSymmetricSubmodule R k) (1 : ℕ) (0 : ℕ)
            (stablePsum R one_ne_zero) (by decide),
          sub_self]
      · have hj1 : j = 1 := by omega
        subst hj1
        rw [completedTrunc_apply_of_le G hm1, hG1, DirectSum.of_eq_same, sub_self]
    have hG'_eq : G' = p1 + (G' - p1) := (add_sub_cancel p1 G').symm
    have hschur : ∀ lam : m.Partition,
        (plethysmCompleted R (DirectSum.of _ m (stableSchur R lam)) G).coeff m =
          stableSchur R lam := by
      intro lam
      rw [plethysmCompleted_coeff_eq_trunc (DirectSum.of _ m (stableSchur R lam)) G le_rfl]
      change (plethysm R (DirectSum.of _ m (stableSchur R lam)) G') m = stableSchur R lam
      rw [hG'_eq, plethysm_add_right, comul_of_stableSchur, map_sum, map_sum]
      have hsum_app : ∀ (T : Finset YoungDiagram) (F : YoungDiagram → SymmetricFunction R),
          (∑ i ∈ T, F i) m = ∑ i ∈ T, (F i) m := by
        intro T F
        induction T using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, DirectSum.add_apply, ih, Finset.sum_insert ha]
      rw [hsum_app, Finset.sum_eq_single (YoungDiagram.ofPartition lam)]
      · have hschur_eq : DirectSum.of (fun k ↦ stableSymmetricSubmodule R k)
            (YoungDiagram.ofPartition lam).card
            (stableSchur R (shapePartition (YoungDiagram.ofPartition lam))) =
            DirectSum.of _ m (stableSchur R lam) :=
          ext_specialization fun d ↦ by simp [schurPoly_eq_rename]
        have hskew_eq : DirectSum.of (fun k ↦ stableSymmetricSubmodule R k)
            ((YoungDiagram.ofPartition lam).card - (YoungDiagram.ofPartition lam).card)
            (stableSkewSchur R (YoungDiagram.ofPartition lam) (YoungDiagram.ofPartition lam)) =
            1 := by
          refine ext_specialization fun d ↦ ?_
          rw [specialization_of, map_one, stableSkewSchur_self]
          have h0 : ∀ (k : ℕ) (hk : k = 0),
              (stableSymmetricProj R k d (hk.symm ▸ stableSymmetricOne R) :
                MvPolynomial (Fin d) R) = 1 := by
            rintro _ rfl
            exact coe_stableSymmetricProj_stableSymmetricOne d
          exact h0 _ (Nat.sub_self _)
        simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
          plethysmRightHom_apply, hschur_eq, hskew_eq, plethysm_one_left, mul_one, p1,
          plethysm_of_stablePsum_one, DirectSum.of_eq_same]
      · intro mu hmu hne
        simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
          plethysmRightHom_apply]
        have hmu_le : mu ≤ YoungDiagram.ofPartition lam := YoungDiagram.mem_subdiagrams.mp hmu
        have hcard_lt : mu.card < (YoungDiagram.ofPartition lam).card :=
          Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨hmu_le, fun hc ↦ hne (YoungDiagram.ext hc)⟩)
        have hcard_lam : (YoungDiagram.ofPartition lam).card = m :=
          YoungDiagram.card_ofPartition lam
        refine mul_apply_eq_zero_of_vanish (m₁ := mu.card)
          (m₂ := 2 * (m - mu.card)) (fun p₁ hp₁ ↦ ?_)
          (fun p₂ hp₂ ↦ plethysm_of_eq_zero_of_lt (r := 2) hdiff_van _ (by omega)) (by omega)
        rw [plethysm_of_stablePsum_one, DirectSum.of_eq_of_ne _ _ _ (by omega)]
      · intro hnot
        exact absurd (YoungDiagram.mem_subdiagrams.mpr le_rfl) hnot
    rw [of_eq_sum_stableSchur m u, ← plethysmCompletedHom_apply, map_sum,
      CompletedSymmetricFunction.sum_coeff]
    conv_rhs => rw [← (stableSchurBasis R m).sum_repr u]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [map_smul, plethysmCompletedHom_apply, CompletedSymmetricFunction.smul_coeff, hschur lam,
      stableSchurBasis_apply]

end AdjPlethysm

/-! ### 1b. General completed-codomain adjoint plethysm, Proposition 2.4, and constant evaluation -/

section GeneralAdjPlethysm

private theorem hallInnerCompleted_ext_right {R : Type*} [CommRing R]
    {X Y : CompletedSymmetricFunction R}
    (h : ∀ z : SymmetricFunction R, hallInnerCompleted z X = hallInnerCompleted z Y) :
    X = Y := by
  rw [← sub_eq_zero]
  exact nondegenerate_hallInnerCompleted.mp fun z ↦ by
    rw [hallInnerCompleted_sub_right, h z, sub_self]

private theorem hallInnerCompleted_algebraMap {R : Type*} [CommRing R] (f : SymmetricFunction R)
    (c : R) :
    hallInnerCompleted f (algebraMap R (CompletedSymmetricFunction R) c) =
      c * Coalgebra.counit (R := R) f := by
  rw [Algebra.algebraMap_eq_smul_one, ← map_one (ofSymmetricFunction R),
    ← map_smul (ofSymmetricFunction R), hallInnerCompleted_ofSymmetricFunction, map_smul,
    smul_eq_mul, hallInner_one_right, mul_comm]

private noncomputable def hallInnerCompletedLM {R : Type*} [CommRing R]
    (A : CompletedSymmetricFunction R) : SymmetricFunction R →ₗ[R] R where
  toFun x := hallInnerCompleted x A
  map_add' x y := hallInnerCompleted_add_left x y A
  map_smul' c x := hallInnerCompleted_smul_left c x A

private noncomputable def biHallInnerRightCompleted {R : Type*} [CommRing R]
    (A B : CompletedSymmetricFunction R) : BiSym R →ₗ[R] R :=
  TensorProduct.lift
    { toFun x := (LinearMap.mul R R (hallInnerCompleted x A)).comp (hallInnerCompletedLM B)
      map_add' _ _ := LinearMap.ext fun y ↦ by
        simp [hallInnerCompletedLM, hallInnerCompleted_add_left]
      map_smul' _ _ := LinearMap.ext fun y ↦ by
        simp [hallInnerCompletedLM, hallInnerCompleted_smul_left, mul_assoc] }

@[simp] private theorem biHallInnerRightCompleted_tmul {R : Type*} [CommRing R]
    (A B : CompletedSymmetricFunction R) (x y : SymmetricFunction R) :
    biHallInnerRightCompleted A B (x ⊗ₜ[R] y) =
      hallInnerCompleted x A * hallInnerCompleted y B := rfl

private theorem hallInnerCompleted_mul_completed {R : Type*} [CommRing R] (h : SymmetricFunction R)
    (A B : CompletedSymmetricFunction R) :
    hallInnerCompleted h (A * B) =
      biHallInnerRightCompleted A B (Coalgebra.comul (R := R) h) := by
  induction h using DirectSum.induction_on with
  | zero => simp
  | add h₁ h₂ hh₁ hh₂ => simp only [hallInnerCompleted_add_left, map_add, hh₁, hh₂]
  | of n u =>
    have htrunc : hallInnerCompleted (DirectSum.of _ n u) (A * B) =
        biHallInner R (Coalgebra.comul (R := R) (DirectSum.of _ n u))
          (completedTrunc R n A ⊗ₜ[R] completedTrunc R n B) := by
      rw [hallInnerCompleted_of, completedTrunc_mul_apply_of_le A B le_rfl, ← hallInner_of_left,
        ← biHallInner_comul_tmul]
    rw [htrunc, of_eq_sum_stableSchur n u, map_sum (Coalgebra.comul (R := R)),
      map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [map_smul, map_smul, map_smul, LinearMap.smul_apply]
    congr 1
    rw [comul_of_stableSchur, map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun mu hmu ↦ ?_
    have hc1 : mu.card ≤ n := by
      simpa [YoungDiagram.card_ofPartition] using
        Finset.card_le_card (YoungDiagram.mem_subdiagrams.mp hmu)
    have hc2 : (YoungDiagram.ofPartition lam).card - mu.card ≤ n := by
      rw [YoungDiagram.card_ofPartition]; exact Nat.sub_le _ _
    rw [biHallInner_tmul, biHallInnerRightCompleted_tmul, hallInner_of_left, hallInner_of_left,
      completedTrunc_apply_of_le A hc1, completedTrunc_apply_of_le B hc2,
      hallInnerCompleted_of, hallInnerCompleted_of]

section QAlgGeneral

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- **Completed-codomain Hall-adjoint skew-plethysm operator** $f \mapsto f[G^\perp] :
\Lambda_R \to_R \widehat{\Lambda}_R$ for an arbitrary $G \in \widehat{\Lambda}_R$ (allowing
$G_0 \neq 0$), defined in degree $m$ by $\sum_{\mu \vdash m} \langle f, s_\mu[G] \rangle \,
s_\mu$. -/
@[expose] noncomputable def adjPlethysmToCompleted (G : CompletedSymmetricFunction R) :
    SymmetricFunction R →ₗ[R] CompletedSymmetricFunction R where
  toFun f := ⟨fun m ↦ ∑ μ : m.Partition,
    hallInnerCompleted f (plethysmCompleted R (DirectSum.of _ m (stableSchur R μ)) G) •
      stableSchur R μ⟩
  map_add' f₁ f₂ := CompletedSymmetricFunction.ext <| funext fun m ↦ by
    simp only [hallInnerCompleted_add_left, add_smul, Finset.sum_add_distrib,
      CompletedSymmetricFunction.add_coeff]
  map_smul' c f := CompletedSymmetricFunction.ext <| funext fun m ↦ by
    simp only [hallInnerCompleted_smul_left, mul_smul, Finset.smul_sum, RingHom.id_apply,
      CompletedSymmetricFunction.smul_coeff]

variable {R}

@[simp, grind =] theorem adjPlethysmToCompleted_coeff (G : CompletedSymmetricFunction R)
    (f : SymmetricFunction R) (m : ℕ) :
    (adjPlethysmToCompleted R G f).coeff m = ∑ μ : m.Partition,
      hallInnerCompleted f (plethysmCompleted R (DirectSum.of _ m (stableSchur R μ)) G) •
        stableSchur R μ := rfl

/-- **Hall adjointness of `adjPlethysmToCompleted`**: for arbitrary $G \in \widehat{\Lambda}_R$
and all $f, h \in \Lambda_R$, $\langle h, f[G^\perp] \rangle = \langle f, h[G] \rangle$. -/
@[simp, grind =] theorem hallInnerCompleted_adjPlethysmToCompleted
    (G : CompletedSymmetricFunction R) (h f : SymmetricFunction R) :
    hallInnerCompleted h (adjPlethysmToCompleted R G f) =
      hallInnerCompleted f (plethysmCompleted R h G) := by
  induction h using DirectSum.induction_on with
  | zero => simp [← plethysmCompletedHom_apply]
  | add h₁ h₂ hh₁ hh₂ =>
    simp only [hallInnerCompleted_add_left, map_add, ← plethysmCompletedHom_apply,
      hallInnerCompleted_add_right, hh₁, hh₂]
  | of m v =>
    rw [of_eq_sum_stableSchur m v, hallInnerCompleted_sum_left, ← plethysmCompletedHom_apply,
      map_sum, hallInnerCompleted_sum_right]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [hallInnerCompleted_smul_left, map_smul, plethysmCompletedHom_apply,
      hallInnerCompleted_smul_right, hallInnerCompleted_of, adjPlethysmToCompleted_coeff,
      map_sum, Finset.sum_eq_single ν]
    · rw [map_smul, stableHallInner_stableSchur, ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro μ _ hμν
      rw [map_smul, stableHallInner_stableSchur, ite_eq_right hμν.symm, smul_eq_mul, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ ν) hnot

/-- When $G_0 = 0$, `adjPlethysmToCompleted R G f` agrees with the embedded polynomial-codomain
operator `ofSymmetricFunction R (adjPlethysmCompleted R G hG0 f)`. -/
theorem adjPlethysmToCompleted_eq_ofSymmetricFunction (G : CompletedSymmetricFunction R)
    (hG0 : G.coeff 0 = 0) (f : SymmetricFunction R) :
    adjPlethysmToCompleted R G f =
      ofSymmetricFunction R (adjPlethysmCompleted R G hG0 f) :=
  hallInnerCompleted_ext_right fun h ↦ by
    rw [hallInnerCompleted_adjPlethysmToCompleted, hallInnerCompleted_ofSymmetricFunction,
      SymmetricFunction.hallInner_comm, hallInner_adjPlethysmCompleted]

private theorem plethysmCompleted_add_left
    (f₁ f₂ : SymmetricFunction R) (G : CompletedSymmetricFunction R) :
    plethysmCompleted R (f₁ + f₂) G = plethysmCompleted R f₁ G + plethysmCompleted R f₂ G :=
  map_add (plethysmCompletedHom R G) f₁ f₂

private theorem plethysmCompleted_smul_left
    (c : R) (f : SymmetricFunction R) (G : CompletedSymmetricFunction R) :
    plethysmCompleted R (c • f) G = c • plethysmCompleted R f G :=
  map_smul (plethysmCompletedHom R G) c f

omit [Algebra ℚ R] in
private theorem biHallInnerRightCompleted_add_left
    (A₁ A₂ B : CompletedSymmetricFunction R) (t : BiSym R) :
    biHallInnerRightCompleted (A₁ + A₂) B t =
      biHallInnerRightCompleted A₁ B t + biHallInnerRightCompleted A₂ B t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [hallInnerCompleted_add_right, add_mul]
  | add _ _ hx hy => simp only [map_add, hx, hy]; abel

omit [Algebra ℚ R] in
private theorem biHallInnerRightCompleted_smul_left
    (c : R) (A B : CompletedSymmetricFunction R) (t : BiSym R) :
    biHallInnerRightCompleted (c • A) B t =
      c * biHallInnerRightCompleted A B t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [hallInnerCompleted_smul_right, mul_assoc]
  | add _ _ hx hy => simp only [map_add, hx, hy, mul_add]

omit [Algebra ℚ R] in
private theorem biHallInnerRightCompleted_add_right
    (A B₁ B₂ : CompletedSymmetricFunction R) (t : BiSym R) :
    biHallInnerRightCompleted A (B₁ + B₂) t =
      biHallInnerRightCompleted A B₁ t + biHallInnerRightCompleted A B₂ t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [hallInnerCompleted_add_right, mul_add]
  | add _ _ hx hy => simp only [map_add, hx, hy]; abel

omit [Algebra ℚ R] in
private theorem biHallInnerRightCompleted_smul_right
    (c : R) (A B : CompletedSymmetricFunction R) (t : BiSym R) :
    biHallInnerRightCompleted A (c • B) t =
      c * biHallInnerRightCompleted A B t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [hallInnerCompleted_smul_right, mul_left_comm]
  | add _ _ hx hy => simp only [map_add, hx, hy, mul_add]

private noncomputable def adjBiPair
    (G H : CompletedSymmetricFunction R) : BiSym R →ₗ[R] BiSym R →ₗ[R] R :=
  TensorProduct.lift
    { toFun h₁ :=
        { toFun h₂ := biHallInnerRightCompleted
            (plethysmCompleted R h₁ G) (plethysmCompleted R h₂ H)
          map_add' _ _ := LinearMap.ext fun tf ↦ by
            simp only [LinearMap.add_apply, plethysmCompleted_add_left,
              biHallInnerRightCompleted_add_right]
          map_smul' _ _ := LinearMap.ext fun tf ↦ by
            simp only [RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul,
              plethysmCompleted_smul_left, biHallInnerRightCompleted_smul_right] }
      map_add' _ _ := LinearMap.ext fun h₂ ↦ LinearMap.ext fun tf ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          plethysmCompleted_add_left, biHallInnerRightCompleted_add_left]
      map_smul' _ _ := LinearMap.ext fun h₂ ↦ LinearMap.ext fun tf ↦ by
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          smul_eq_mul, plethysmCompleted_smul_left, biHallInnerRightCompleted_smul_left] }

@[simp] private theorem adjBiPair_tmul_tmul
    (G H : CompletedSymmetricFunction R) (h₁ h₂ f₁ f₂ : SymmetricFunction R) :
    adjBiPair G H (h₁ ⊗ₜ[R] h₂) (f₁ ⊗ₜ[R] f₂) =
      hallInnerCompleted f₁ (plethysmCompleted R h₁ G) *
        hallInnerCompleted f₂ (plethysmCompleted R h₂ H) := rfl

@[simp] private theorem adjBiPair_tmul
    (G H : CompletedSymmetricFunction R) (h₁ h₂ : SymmetricFunction R) :
    adjBiPair G H (h₁ ⊗ₜ[R] h₂) =
      biHallInnerRightCompleted (plethysmCompleted R h₁ G) (plethysmCompleted R h₂ H) := rfl

/-- **Binary additive comultiplication law for `adjPlethysmToCompleted`** (arbitrary
$G, H \in \widehat{\Lambda}_R$, without assuming $G_0 = 0$ or $H_0 = 0$):
$f[(G + H)^\perp] = \mu_{\widehat{\Lambda}_R}(((G^\perp) \otimes (H^\perp))(\Delta f))$. -/
theorem adjPlethysmToCompleted_add (G H : CompletedSymmetricFunction R) (f : SymmetricFunction R) :
    adjPlethysmToCompleted R (G + H) f =
      LinearMap.mul' R (CompletedSymmetricFunction R)
        (TensorProduct.map (adjPlethysmToCompleted R G) (adjPlethysmToCompleted R H)
          (Coalgebra.comul (R := R) f)) := by
  refine hallInnerCompleted_ext_right fun h ↦ ?_
  rw [hallInnerCompleted_adjPlethysmToCompleted, plethysmCompleted_add_right]
  have hlhs : ∀ th : BiSym R,
      hallInnerCompleted f (LinearMap.mul' R (CompletedSymmetricFunction R)
        (TensorProduct.map (plethysmCompletedHom R G).toLinearMap
          (plethysmCompletedHom R H).toLinearMap th)) =
      adjBiPair G H th (Coalgebra.comul (R := R) f) := fun th ↦ by
    induction th using TensorProduct.inductionOn with
    | tmul h₁ h₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
        plethysmCompletedHom_apply, adjBiPair_tmul]
      exact hallInnerCompleted_mul_completed f _ _
    | add _ _ hx hy =>
      simp only [map_add, hallInnerCompleted_add_right, LinearMap.add_apply, hx, hy]
  have hrhs : ∀ tf : BiSym R,
      hallInnerCompleted h (LinearMap.mul' R (CompletedSymmetricFunction R)
        (TensorProduct.map (adjPlethysmToCompleted R G) (adjPlethysmToCompleted R H) tf)) =
      adjBiPair G H (Coalgebra.comul (R := R) h) tf := fun tf ↦ by
    induction tf using TensorProduct.inductionOn with
    | tmul f₁ f₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply]
      rw [hallInnerCompleted_mul_completed]
      induction (Coalgebra.comul (R := R) h) using TensorProduct.inductionOn with
      | tmul h₁ h₂ =>
        simp only [biHallInnerRightCompleted_tmul, hallInnerCompleted_adjPlethysmToCompleted,
          adjBiPair_tmul_tmul]
      | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | add _ _ hx hy => simp only [map_add, hallInnerCompleted_add_right, hx, hy]
  rw [hlhs, hrhs]

private theorem piTensor_mul_map_mulEquiv (d : ℕ)
    (g : Fin (d + 1 + 1) → CompletedSymmetricFunction R)
    (t : TensorPower R (d + 1) (SymmetricFunction R)) (b : SymmetricFunction R) :
    PiTensorProduct.lift
        (MultilinearMap.mkPiAlgebraFin R (d + 1 + 1) (CompletedSymmetricFunction R))
        (PiTensorProduct.map (fun i ↦ adjPlethysmToCompleted R (g i))
          (TensorPower.mulEquiv (n := d + 1) (m := 1)
            (t ⊗ₜ[R] (TauCeti.TensorPower.oneEquiv R (SymmetricFunction R)).symm b))) =
      PiTensorProduct.lift
          (MultilinearMap.mkPiAlgebraFin R (d + 1) (CompletedSymmetricFunction R))
          (PiTensorProduct.map (fun i ↦ adjPlethysmToCompleted R (g i.castSucc)) t) *
        adjPlethysmToCompleted R (g (Fin.last (d + 1))) b := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    rw [← TensorProduct.smul_tmul']
    simp only [map_smul, smul_mul_assoc]
    congr 1
    rw [TauCeti.TensorPower.oneEquiv_symm_apply, ← TensorPower.gMul_def,
      TensorPower.tprod_mul_tprod, PiTensorProduct.map_tprod, PiTensorProduct.lift.tprod,
      MultilinearMap.mkPiAlgebraFin_apply, PiTensorProduct.map_tprod, PiTensorProduct.lift.tprod,
      MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ', List.prod_concat]
    congr 1
    · congr 2
      funext i
      change adjPlethysmToCompleted R (g (Fin.castAdd 1 i))
          (Fin.append v (fun _ : Fin 1 ↦ b) (Fin.castAdd 1 i)) =
        adjPlethysmToCompleted R (g (Fin.castAdd 1 i)) (v i)
      rw [Fin.append_left]
    · change adjPlethysmToCompleted R (g (Fin.natAdd (d + 1) (0 : Fin 1)))
          (Fin.append v (fun _ : Fin 1 ↦ b) (Fin.natAdd (d + 1) (0 : Fin 1))) =
        adjPlethysmToCompleted R (g (Fin.natAdd (d + 1) (0 : Fin 1))) b
      rw [Fin.append_right]
  | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy, add_mul]

/-- **Proposition 2.4 (iterated coproduct formula for general $g = g_0 + \cdots + g_d$,
allowing $g_0 \neq 0$)**:
$f[(g_0 + \cdots + g_d)^\perp] = \sum f^{(0)}[g_0^\perp] \cdots f^{(d)}[g_d^\perp]$, where
$\Delta^d(f) = \sum f^{(0)} \otimes \cdots \otimes f^{(d)}$. -/
theorem adjPlethysmToCompleted_sum :
    ∀ (d : ℕ) (g : Fin (d + 1) → CompletedSymmetricFunction R) (f : SymmetricFunction R),
      adjPlethysmToCompleted R (∑ i, g i) f =
        PiTensorProduct.lift
          (MultilinearMap.mkPiAlgebraFin R (d + 1) (CompletedSymmetricFunction R))
          (PiTensorProduct.map (fun i ↦ adjPlethysmToCompleted R (g i))
            ((Coalgebra.comul (R := R)).iteratedComul d f))
  | 0, g, f => by
    have hsum : (∑ i : Fin (0 + 1), g i) = g 0 := Fin.sum_univ_one g
    rw [hsum, LinearMap.iteratedComul_zero, LinearEquiv.coe_toLinearMap,
      TauCeti.TensorPower.oneEquiv_symm_apply, PiTensorProduct.map_tprod,
      PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ,
      List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  | d + 1, g, f => by
    rw [Fin.sum_univ_castSucc, adjPlethysmToCompleted_add, LinearMap.iteratedComul_succ]
    simp only [LinearMap.comp_apply]
    induction (Coalgebra.comul (R := R) f) using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearEquiv.coe_toLinearMap,
        piTensor_mul_map_mulEquiv]
      congr 1
      exact adjPlethysmToCompleted_sum d (fun i ↦ g i.castSucc) a
    | add _ _ hx hy => simp only [map_add, hx, hy]

/-- **Polynomial homogeneous-component specialization of Proposition 2.4**: for any $g \in
\Lambda_R$ of degree at most $d$, $f[g^\perp] = \sum f^{(0)}[g_0^\perp] \cdots f^{(d)}[g_d^\perp]$
where $g_i$ is the degree-$i$ homogeneous part of $g$. -/
theorem adjPlethysmToCompleted_ofSymmetricFunction_sum {d : ℕ} (g : SymmetricFunction R)
    (hg : ∀ k, d < k → g k = 0) (f : SymmetricFunction R) :
    adjPlethysmToCompleted R (ofSymmetricFunction R g) f =
      PiTensorProduct.lift
        (MultilinearMap.mkPiAlgebraFin R (d + 1) (CompletedSymmetricFunction R))
        (PiTensorProduct.map
          (fun i : Fin (d + 1) ↦
            adjPlethysmToCompleted R (ofSymmetricFunction R (DirectSum.of _ (i : ℕ) (g i))))
          ((Coalgebra.comul (R := R)).iteratedComul d f)) := by
  have hg_sum : ofSymmetricFunction R g =
      ∑ i : Fin (d + 1), ofSymmetricFunction R (DirectSum.of _ (i : ℕ) (g i)) := by
    refine CompletedSymmetricFunction.ext <| funext fun k ↦ ?_
    rw [ofSymmetricFunction_coeff, CompletedSymmetricFunction.sum_coeff]
    simp only [ofSymmetricFunction_coeff]
    by_cases hk : k ≤ d
    · let ik : Fin (d + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
      rw [Finset.sum_eq_single ik]
      · exact (DirectSum.of_eq_same (β := fun i ↦ stableSymmetricSubmodule R i) _ _).symm
      · intro j _ hjk
        exact DirectSum.of_eq_of_ne (β := fun i ↦ stableSymmetricSubmodule R i) _ _ _ fun heq ↦
          hjk (Fin.ext heq.symm)
      · intro hnot; exact absurd (Finset.mem_univ ik) hnot
    · rw [hg k (not_le.mp hk)]
      exact (Finset.sum_eq_zero fun j _ ↦
        DirectSum.of_eq_of_ne (β := fun i ↦ stableSymmetricSubmodule R i) _ _ _ fun heq ↦ by
          have hj : (j : ℕ) ≤ d := Nat.lt_succ_iff.mp j.isLt
          omega).symm
  rw [hg_sum]
  exact adjPlethysmToCompleted_sum d _ f

/-- **Plethysm by a nonnegative integer constant $m \cdot 1$**:
$h[(m \cdot 1)] = h(\underbrace{1, \dots, 1}_{m\text{ times}})$ in $\widehat{\Lambda}_R$. -/
theorem plethysmCompleted_natCast_smul_one (m : ℕ) (h : SymmetricFunction R) :
    plethysmCompleted R h ((m : R) • (1 : CompletedSymmetricFunction R)) =
      algebraMap R (CompletedSymmetricFunction R)
        (evalMultiset (Multiset.replicate m (1 : R)) h) := by
  let lhs : SymmetricFunction R →ₐ[R] CompletedSymmetricFunction R :=
    plethysmCompletedHom R ((m : R) • (1 : CompletedSymmetricFunction R))
  let rhs : SymmetricFunction R →ₐ[R] CompletedSymmetricFunction R :=
    (Algebra.ofId R (CompletedSymmetricFunction R)).comp
      (evalMultiset (Multiset.replicate m (1 : R)))
  have heq : lhs = rhs := algHom_ext_of_stablePsum fun r ↦ by
    let k : ℕ+ := ⟨r + 1, r.succ_pos⟩
    change lhs (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero)) =
      rhs (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero))
    dsimp only [lhs, rhs]
    rw [AlgHom.comp_apply, Algebra.ofId_apply, evalMultiset_of_stablePsum,
      plethysmCompletedHom_apply, plethysmCompleted_of_stablePsum,
      ← Algebra.algebraMap_eq_smul_one, AlgHom.commutes,
      Multiset.map_replicate, one_pow, Multiset.sum_replicate, nsmul_eq_mul, mul_one]
  exact DFunLike.congr_fun heq h

omit [Algebra ℚ R] in
/-- **Cauchy-identity evaluation at $(1, \dots, 1)$ ($m$ times)**: for every $m, n \ge 0$,
$\sum_{\mu \vdash n} s_\mu(1^m) s_\mu = (H^m)_n$. -/
theorem sum_evalMultiset_replicate_stableSchur_eq_totalH_pow (m n : ℕ) :
    (∑ μ : n.Partition,
        evalMultiset (Multiset.replicate m (1 : R)) (DirectSum.of _ n (stableSchur R μ)) •
          stableSchur R μ) =
      (totalH R ^ m).coeff n := by
  refine stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_
  let Phi : CompletedSymmetricFunction R →+* PowerSeries (MvPolynomial (Fin d) R) :=
    { toFun F := PowerSeries.mk fun k ↦
        (stableSymmetricProj R k d (F.coeff k) : MvPolynomial (Fin d) R)
      map_one' := PowerSeries.ext fun k ↦ by
        rw [PowerSeries.coeff_mk, CompletedSymmetricFunction.coe_stableSymmetricProj_one_coeff]
        rcases eq_or_ne k 0 with rfl | hk
        · simp
        · simp [hk]
      map_mul' F G := PowerSeries.ext fun k ↦ by
        simp [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
          CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff]
      map_zero' := PowerSeries.ext fun k ↦ by simp
      map_add' F G := PowerSeries.ext fun k ↦ by simp [CompletedSymmetricFunction.add_coeff] }
  have hpow : PowerSeries.coeff n (Phi (totalH R ^ m)) =
      (stableSymmetricProj R n d ((totalH R ^ m).coeff n) : MvPolynomial (Fin d) R) := by
    simp [Phi]
  have hPhi_H : Phi (totalH R) =
      ∏ i : Fin d, PowerSeries.mk fun k ↦ (MvPolynomial.X i : MvPolynomial (Fin d) R) ^ k := by
    rw [← TauCeti.mk_hsymm_eq_prod_mk_pow (σ := Fin d) R]
    exact PowerSeries.ext fun k ↦ by
      simp [Phi, totalH_coeff, coe_stableSymmetricProj_stableHsymm]
  have hcauchy_ps : PowerSeries.mk (fun k ↦ ∑ μ : k.Partition,
        MvPolynomial.aeval (MvPolynomial.X : Fin d → MvPolynomial (Fin d) R)
          (schurPoly (Fin d) R μ) *
        MvPolynomial.aeval (fun _ : Fin m ↦ (1 : MvPolynomial (Fin d) R))
          (schurPoly (Fin m) R μ)) =
      Phi (totalH R ^ m) := by
    rw [TauCeti.mk_sum_aeval_schurPoly_mul_aeval_schurPoly, map_pow, hPhi_H, Finset.prod_comm,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [mul_one]
  have hcoeff := congrArg (PowerSeries.coeff n) hcauchy_ps
  rw [PowerSeries.coeff_mk, hpow] at hcoeff
  rw [map_sum, Submodule.coe_sum, ← hcoeff]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hrep : (Multiset.replicate m (1 : R)) = Finset.univ.val.map (fun _ : Fin m ↦ (1 : R)) := by
    simp [Multiset.map_const']
  have haev_C :
      algebraMap R (MvPolynomial (Fin d) R)
          (MvPolynomial.aeval (fun _ : Fin m ↦ (1 : R)) (schurPoly (Fin m) R μ)) =
        MvPolynomial.aeval (fun _ : Fin m ↦ (1 : MvPolynomial (Fin d) R))
          (schurPoly (Fin m) R μ) := by
    induction (schurPoly (Fin m) R μ) using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i ih =>
      rw [map_mul, map_mul, map_mul, ih, MvPolynomial.aeval_X, MvPolynomial.aeval_X, map_one]
  have haev_X : MvPolynomial.aeval (MvPolynomial.X : Fin d → MvPolynomial (Fin d) R)
      (schurPoly (Fin d) R μ) = schurPoly (Fin d) R μ := by
    have hid : MvPolynomial.aeval (MvPolynomial.X : Fin d → MvPolynomial (Fin d) R) =
        AlgHom.id R (MvPolynomial (Fin d) R) := MvPolynomial.algHom_ext fun _ ↦ by simp
    exact DFunLike.congr_fun hid _
  rw [map_smul, Submodule.coe_smul, coe_stableSymmetricProj_stableSchur, Algebra.smul_def,
    hrep, evalMultiset_of_stableSchur, haev_C, haev_X, mul_comm]

/-- **Section 2 Remark (nonzero constant $g_0 = m$)**: for any $f \in \Lambda_R$ and $m \in
\mathbb{N}$, $f[(m \cdot 1)^\perp] = \varepsilon(f) H^m$ in $\widehat{\Lambda}_R$. -/
theorem adjPlethysmToCompleted_natCast_smul_one (m : ℕ) (f : SymmetricFunction R) :
    adjPlethysmToCompleted R ((m : R) • (1 : CompletedSymmetricFunction R)) f =
      algebraMap R (CompletedSymmetricFunction R) (Coalgebra.counit (R := R) f) *
        totalH R ^ m := by
  refine CompletedSymmetricFunction.ext <| funext fun n ↦ ?_
  rw [adjPlethysmToCompleted_coeff]
  have hrhs : (algebraMap R (CompletedSymmetricFunction R) (Coalgebra.counit (R := R) f) *
      totalH R ^ m).coeff n =
      Coalgebra.counit (R := R) f • (totalH R ^ m).coeff n := by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      CompletedSymmetricFunction.smul_coeff]
  rw [hrhs, ← sum_evalMultiset_replicate_stableSchur_eq_totalH_pow, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [plethysmCompleted_natCast_smul_one, hallInnerCompleted_algebraMap, smul_smul, mul_comm]

/-- For homogeneous $f_k$ of positive degree $k > 0$, $f_k[(m \cdot 1)^\perp] = 0$. -/
theorem adjPlethysmToCompleted_natCast_smul_one_of_pos (m : ℕ) {k : ℕ} (hk : 0 < k)
    (u : stableSymmetricSubmodule R k) :
    adjPlethysmToCompleted R ((m : R) • (1 : CompletedSymmetricFunction R))
      (DirectSum.of _ k u) = 0 := by
  rw [adjPlethysmToCompleted_natCast_smul_one, counit_of_ne_zero R hk.ne', map_zero, zero_mul]

/-- For a constant $c \in \Lambda_R^0$, $c[(m \cdot 1)^\perp] = c \cdot H^m$. -/
theorem adjPlethysmToCompleted_natCast_smul_one_of_zero (m : ℕ) (c : R) :
    adjPlethysmToCompleted R ((m : R) • (1 : CompletedSymmetricFunction R))
      (algebraMap R (SymmetricFunction R) c) =
      algebraMap R (CompletedSymmetricFunction R) c * totalH R ^ m := by
  rw [adjPlethysmToCompleted_natCast_smul_one, ← Bialgebra.counitAlgHom_apply, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- **Section 2 Remark ($H^\perp$ factorization)**: since $H = 1 + H_+$ has constant term $1$,
$f[H^\perp] = H \cdot \iota(f[H_+^\perp])$ for all $f \in \Lambda_R$. -/
theorem adjPlethysmToCompleted_totalH (f : SymmetricFunction R) :
    adjPlethysmToCompleted R (totalH R) f =
      totalH R * ofSymmetricFunction R
        (adjPlethysmCompleted R (totalHPos R) (totalHPos_coeff_zero R) f) := by
  conv_lhs => rw [totalH_eq_one_add_totalHPos, adjPlethysmToCompleted_add]
  have h1 : (1 : CompletedSymmetricFunction R) =
      ((1 : ℕ) : R) • (1 : CompletedSymmetricFunction R) := by simp
  have hmul : ∀ t : BiSym R,
      LinearMap.mul' R (CompletedSymmetricFunction R)
        (TensorProduct.map (adjPlethysmToCompleted R 1)
          (adjPlethysmToCompleted R (totalHPos R)) t) =
      totalH R * ofSymmetricFunction R
        (adjPlethysmCompleted R (totalHPos R) (totalHPos_coeff_zero R)
          ((TensorProduct.lid R (SymmetricFunction R))
            ((Coalgebra.counit (R := R)).rTensor (SymmetricFunction R) t))) := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul, map_smul]
      rw [h1, adjPlethysmToCompleted_natCast_smul_one,
        adjPlethysmToCompleted_eq_ofSymmetricFunction (totalHPos R) (totalHPos_coeff_zero R),
        pow_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc,
        mul_smul_comm]
    | add _ _ hx hy => simp only [map_add, hx, hy, mul_add]
  rw [hmul, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

end QAlgGeneral

end GeneralAdjPlethysm

/-! ### 2. Lyndon symmetric functions and $\mathbb{Z}$-integrality -/

section LyndonSymm

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- **The $n$-th Lyndon symmetric function** $L_n \in \Lambda_R^n$, given for $n \ge 1$ by
$L_n = \frac{1}{n} \sum_{d \mid n} \mu(d) p_d^{n/d}$ (and $L_0 = 0$). -/
@[expose] noncomputable def lyndonSymm (n : ℕ) : stableSymmetricSubmodule R n :=
  if _hn : n = 0 then 0
  else (algebraMap ℚ R (n : ℚ)⁻¹) •
    (∑ d ∈ n.divisors.attach,
      (ArithmeticFunction.moebius d.val : R) •
        (DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) d.val
          (stablePsum R (Nat.pos_of_mem_divisors d.property).ne')) ^ (n / d.val)) n

variable {R}

@[simp, grind =] theorem lyndonSymm_zero : lyndonSymm R 0 = 0 := by
  simp [lyndonSymm]

@[simp, grind =] theorem lyndonSymm_one :
    lyndonSymm R 1 = stablePsum R one_ne_zero := by
  have hatt : (1 : ℕ).divisors.attach = {⟨1, by decide⟩} := by decide
  simp [lyndonSymm, hatt]

omit [Algebra ℚ R] in
private theorem exists_of_of_stablePsum_pow :
    ∀ (q : ℕ), 1 ≤ q → ∀ (d : ℕ) (hd : d ≠ 0),
      ∃ u : stableSymmetricSubmodule R (d * q),
        (DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) d (stablePsum R hd)) ^ q =
          DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) (d * q) u
  | 0, hq, _, _ => absurd hq (by omega)
  | 1, _, d, hd => by
    refine ⟨stablePsum R (mul_ne_zero hd one_ne_zero), ?_⟩
    rw [pow_one]
    refine ext_specialization fun m ↦ ?_
    simp [specialization_of, coe_stableSymmetricProj_stablePsum]
  | q + 2, _, d, hd => by
    obtain ⟨u, hu⟩ := exists_of_of_stablePsum_pow (q + 1) (by omega) d hd
    refine ⟨stableSymmetricMul R (d * (q + 1)) d u (stablePsum R hd), ?_⟩
    rw [pow_succ, hu, DirectSum.of_mul_of]
    rfl

/-- Embedding `lyndonSymm R n` into `SymmetricFunction R` for `n ≠ 0`. -/
theorem of_lyndonSymm {n : ℕ} (hn : n ≠ 0) :
    DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) n (lyndonSymm R n) =
      (algebraMap ℚ R (n : ℚ)⁻¹) • ∑ d ∈ n.divisors.attach,
        (ArithmeticFunction.moebius d.val : R) •
          (DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) d.val
            (stablePsum R (Nat.pos_of_mem_divisors d.property).ne')) ^ (n / d.val) := by
  have hp_pow : ∀ d : {d // d ∈ n.divisors}, ∃ u : stableSymmetricSubmodule R n,
      (DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) d.val
        (stablePsum R (Nat.pos_of_mem_divisors d.property).ne')) ^ (n / d.val) =
            DirectSum.of _ n u := by
    rintro ⟨d, hd⟩
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hq_pos : 1 ≤ n / d :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd_dvd) (Nat.pos_of_mem_divisors hd)
    obtain ⟨u, hu⟩ := exists_of_of_stablePsum_pow (R := R) (n / d) hq_pos d
      (Nat.pos_of_mem_divisors hd).ne'
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
    refine ⟨hmul ▸ u, hu.trans ?_⟩
    generalize d * (n / d) = k at hmul u; subst hmul; rfl
  choose u hu using hp_pow
  let S : stableSymmetricSubmodule R n :=
    ∑ d ∈ n.divisors.attach, (ArithmeticFunction.moebius d.val : R) • u d
  have hS : (∑ d ∈ n.divisors.attach, (ArithmeticFunction.moebius d.val : R) •
      (DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) d.val
        (stablePsum R (Nat.pos_of_mem_divisors d.property).ne')) ^ (n / d.val)) =
      DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) n S := by
    rw [map_sum (DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) n)]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [hu d, DirectSum.of_smul]
  have hly : lyndonSymm R n = (algebraMap ℚ R (n : ℚ)⁻¹) • S := by
    rw [lyndonSymm, dite_eq_right hn, hS, DirectSum.of_eq_same]
  rw [hly, hS, DirectSum.of_smul]

/-- The second Lyndon symmetric function is the second elementary symmetric function:
$L_2 = e_2$. -/
@[simp, grind =] theorem lyndonSymm_two :
    lyndonSymm R 2 = stableEsymm R 2 := by
  have h2 : (2 : ℕ) ≠ 0 := by decide
  apply DirectSum.of_injective (β := fun k ↦ stableSymmetricSubmodule R k) 2
  rw [of_lyndonSymm h2]
  have hatt : (2 : ℕ).divisors.attach = {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  have hm1 : ArithmeticFunction.moebius 1 = 1 := by simp [ArithmeticFunction.moebius]
  have hm2 : ArithmeticFunction.moebius 2 = -1 := by
    simpa using ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have hsum : (∑ d ∈ (2 : ℕ).divisors.attach, (ArithmeticFunction.moebius d.val : R) •
      (DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) d.val
        (stablePsum R (Nat.pos_of_mem_divisors d.property).ne')) ^ (2 / d.val)) =
      (DirectSum.of _ 1 (stablePsum R one_ne_zero)) ^ 2 -
        DirectSum.of _ 2 (stablePsum R h2) := by
    rw [hatt, Finset.sum_pair (by decide)]
    simp only [hm1, Int.cast_one, one_smul, hm2, Int.cast_neg, neg_smul, Nat.div_one,
      Nat.div_self (by decide : 0 < 2), pow_one, sub_eq_add_neg]
  have he2 : (2 : R) • DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) 2 (stableEsymm R 2) =
      (DirectSum.of _ 1 (stablePsum R one_ne_zero)) ^ 2 -
        DirectSum.of _ 2 (stablePsum R h2) := by
    refine ext_specialization fun d ↦ ?_
    rw [map_smul, specialization_of, coe_stableSymmetricProj_stableEsymm, map_sub, map_pow,
      specialization_of, specialization_of, coe_stableSymmetricProj_stablePsum,
      coe_stableSymmetricProj_stablePsum]
    have hnewt := MvPolynomial.mul_esymm_eq_sum (Fin d) R 2
    rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero] at hnewt
    simp only [Nat.cast_ofNat, zero_add, Nat.zero_lt_succ, ite_true, pow_zero, one_mul,
      esymm_zero, Nat.sub_zero, Nat.one_lt_ofNat, pow_one, esymm_one,
      lt_self_iff_false, ite_false] at hnewt
    rw [show (2 : R) • esymm (Fin d) R 2 = (2 : MvPolynomial (Fin d) R) * esymm (Fin d) R 2 from
      Algebra.smul_def _ _]
    norm_num at hnewt; simp only [psum_one] at hnewt ⊢; linear_combination hnewt
  have h2_inv : algebraMap ℚ R ((2 : ℕ) : ℚ)⁻¹ * (2 : R) = 1 := by
    rw [show (2 : R) = algebraMap ℚ R ((2 : ℕ) : ℚ) from (map_natCast (algebraMap ℚ R) 2).symm,
      ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
  rw [hsum, ← he2, smul_smul, h2_inv, one_smul]

variable (R) in
/-- **Total Lyndon symmetric function** $L = \sum_{n \ge 1} L_n \in \widehat{\Lambda}_R$. -/
@[expose] noncomputable def totalLyndon : CompletedSymmetricFunction R :=
  ⟨fun n ↦ lyndonSymm R n⟩

variable (R) in
/-- **Higher-degree Lyndon tail** $L_{\ge 2} = \sum_{n \ge 2} L_n \in \widehat{\Lambda}_R$. -/
@[expose] noncomputable def totalLyndonTail : CompletedSymmetricFunction R :=
  ⟨fun n ↦ if n ≤ 1 then 0 else lyndonSymm R n⟩

@[simp, grind =] theorem totalLyndon_coeff (n : ℕ) :
    (totalLyndon R).coeff n = lyndonSymm R n := (rfl)

@[grind =] theorem totalLyndon_coeff_zero :
    (totalLyndon R).coeff 0 = 0 := lyndonSymm_zero

@[grind =] theorem totalLyndon_coeff_one :
    (totalLyndon R).coeff 1 = stablePsum R one_ne_zero := lyndonSymm_one

@[grind =] theorem totalLyndon_coeff_two :
    (totalLyndon R).coeff 2 = stableEsymm R 2 := lyndonSymm_two

theorem totalLyndonTail_coeff (n : ℕ) :
    (totalLyndonTail R).coeff n = if n ≤ 1 then 0 else lyndonSymm R n := (rfl)

@[simp, grind =] theorem totalLyndonTail_coeff_zero :
    (totalLyndonTail R).coeff 0 = 0 := by simp [totalLyndonTail]

@[simp, grind =] theorem totalLyndonTail_coeff_one :
    (totalLyndonTail R).coeff 1 = 0 := by simp [totalLyndonTail]

/-- **Splitting of total Lyndon series**: $L = p_1 + L_{\ge 2}$ in $\widehat{\Lambda}_R$. -/
theorem totalLyndon_eq_p1_add_tail :
    totalLyndon R =
      ofSymmetricFunction R (DirectSum.of _ 1 (stablePsum R one_ne_zero)) +
        totalLyndonTail R := by
  refine CompletedSymmetricFunction.ext <| funext fun n ↦ ?_
  rw [totalLyndon_coeff, CompletedSymmetricFunction.add_coeff, ofSymmetricFunction_coeff]
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [lyndonSymm_zero, totalLyndonTail_coeff_zero,
      DirectSum.of_eq_of_ne (β := fun k ↦ stableSymmetricSubmodule R k) (1 : ℕ) (0 : ℕ)
        (stablePsum R one_ne_zero) (by decide), zero_add]
  · rcases eq_or_ne n 1 with rfl | hn1
    · rw [lyndonSymm_one, totalLyndonTail_coeff_one, DirectSum.of_eq_same, add_zero]
    · have hgt : ¬ n ≤ 1 := by omega
      rw [totalLyndonTail_coeff,
        DirectSum.of_eq_of_ne (β := fun k ↦ stableSymmetricSubmodule R k) (1 : ℕ) n
          (stablePsum R one_ne_zero) hn1, ite_eq_right hgt, zero_add]

/-- **Lyndon skew-plethysm factorization**:
$f[L^\perp] = \mu_R((\mathrm{id} \otimes_R (L_{\ge 2}^\perp))(\Delta f))$. -/
theorem adjPlethysmCompleted_totalLyndon (f : SymmetricFunction R) :
    adjPlethysmCompleted R (totalLyndon R) totalLyndon_coeff_zero f =
      LinearMap.mul' R (SymmetricFunction R)
        (TensorProduct.map LinearMap.id
          (adjPlethysmCompleted R (totalLyndonTail R) totalLyndonTail_coeff_zero)
          (Coalgebra.comul (R := R) f)) := by
  have hp1_0 :
      (ofSymmetricFunction R (DirectSum.of _ 1 (stablePsum R one_ne_zero))).coeff 0 = 0 := by
    rw [ofSymmetricFunction_coeff]
    exact DirectSum.of_eq_of_ne (β := fun k ↦ stableSymmetricSubmodule R k) (1 : ℕ) (0 : ℕ)
      (stablePsum R one_ne_zero) (by decide)
  have hsum0 : (ofSymmetricFunction R (DirectSum.of _ 1 (stablePsum R one_ne_zero)) +
      totalLyndonTail R).coeff 0 = 0 := by
    rw [CompletedSymmetricFunction.add_coeff, hp1_0, totalLyndonTail_coeff_zero, add_zero]
  have h1 : adjPlethysmCompleted R (totalLyndon R) totalLyndon_coeff_zero f =
      adjPlethysmCompleted R
        (ofSymmetricFunction R (DirectSum.of _ 1 (stablePsum R one_ne_zero)) +
          totalLyndonTail R) hsum0 f := by
    simp only [totalLyndon_eq_p1_add_tail]
  rw [h1, adjPlethysmCompleted_add _ _ hp1_0 totalLyndonTail_coeff_zero]
  induction (Coalgebra.comul (R := R) f) using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [TensorProduct.map_tmul, adjPlethysmCompleted_ofSymmetricFunction_p1,
      LinearMap.id_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **Degree-halving bound for $f[L_{\ge 2}^\perp]$**: if $f$ vanishes above degree $D$, then
$f[L_{\ge 2}^\perp]$ vanishes in all degrees $m$ with $D < 2 m$. -/
theorem adjPlethysmCompleted_totalLyndonTail_apply_eq_zero_of_two_mul_lt {D : ℕ}
    (f : SymmetricFunction R) (hf : ∀ k, D < k → f k = 0) {m : ℕ} (hm : D < 2 * m) :
    (adjPlethysmCompleted R (totalLyndonTail R) totalLyndonTail_coeff_zero f) m = 0 :=
  adjPlethysmCompleted_apply_eq_zero_of_two_mul_lt (totalLyndonTail R)
    totalLyndonTail_coeff_zero totalLyndonTail_coeff_one f hf hm

/-- **Prime-power Frobenius congruence in $\mathbb{Z}[X]$**: for every prime $p$, $k \ge 1$, and
polynomial $F \in \mathbb{Z}[X]$, $p^k \mid F^{p^k} - F_p^{p^{k-1}}$. -/
private theorem prime_pow_dvd_pow_sub_frobenius {σ : Type*} {p : ℕ} (hp : p.Prime)
    (F : MvPolynomial σ ℤ) :
    ∀ k ≥ 1, ((p : MvPolynomial σ ℤ) ^ k) ∣
      (F ^ (p ^ k) - (MvPolynomial.aeval
        (fun i ↦ (MvPolynomial.X i : MvPolynomial σ ℤ) ^ p) F) ^ (p ^ (k - 1))) := by
  have : Fact p.Prime := ⟨hp⟩
  set Fp : MvPolynomial σ ℤ :=
    MvPolynomial.aeval (fun i ↦ (MvPolynomial.X i : MvPolynomial σ ℤ) ^ p) F
  have hbase : ((p : MvPolynomial σ ℤ) ^ 1) ∣ (F ^ p - Fp) := by
    rw [pow_one]
    induction F using MvPolynomial.induction_on with
    | C c =>
      simp only [Fp, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (c ^ p - c) p).mp (by
        push_cast; simp [ZMod.pow_card])
      refine ⟨MvPolynomial.C q, ?_⟩
      rw [← MvPolynomial.C_pow, ← MvPolynomial.C_sub, hq, MvPolynomial.C_mul,
        map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ)]
    | add A B hA hB =>
      simp only [Fp, map_add]
      have hsplit : Finset.range (p + 1) = insert 0 (insert p (Finset.Ioo 0 p)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
        have := hp.pos; omega
      have hbin : (A + B) ^ p = (A ^ p + B ^ p) +
          ∑ j ∈ Finset.Ioo 0 p, (Nat.choose p j : MvPolynomial σ ℤ) * A ^ j * B ^ (p - j) := by
        rw [add_pow, hsplit, Finset.sum_insert (by simp [hp.ne_zero.symm]),
          Finset.sum_insert (by simp)]
        simp only [pow_zero, one_mul, mul_one, Nat.choose_zero_right, Nat.cast_one,
          Nat.choose_self, Nat.sub_self, tsub_zero]
        rw [Finset.sum_congr rfl fun j _ ↦ show A ^ j * B ^ (p - j) * _ =
          (Nat.choose p j : MvPolynomial σ ℤ) * A ^ j * B ^ (p - j) by ring]; ring
      have hmid : (p : MvPolynomial σ ℤ) ∣
          ∑ j ∈ Finset.Ioo 0 p, (Nat.choose p j : MvPolynomial σ ℤ) * A ^ j * B ^ (p - j) :=
        Finset.dvd_sum fun j hj ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.cast_dvd_cast
          (hp.dvd_choose_self (Finset.mem_Ioo.mp hj).1.ne' (Finset.mem_Ioo.mp hj).2)) _) _
      rw [show (A + B) ^ p - (MvPolynomial.aeval (fun i ↦ (MvPolynomial.X i : MvPolynomial σ ℤ) ^ p)
          A + MvPolynomial.aeval (fun i ↦ (MvPolynomial.X i : MvPolynomial σ ℤ) ^ p) B) =
          (∑ j ∈ Finset.Ioo 0 p, (Nat.choose p j : MvPolynomial σ ℤ) * A ^ j * B ^ (p - j)) +
          (A ^ p - MvPolynomial.aeval (fun i ↦ (MvPolynomial.X i : MvPolynomial σ ℤ) ^ p) A) +
          (B ^ p - MvPolynomial.aeval (fun i ↦ (MvPolynomial.X i : MvPolynomial σ ℤ) ^ p) B) by
        rw [hbin]; ring]
      exact dvd_add (dvd_add hmid hA) hB
    | mul_X A i hA =>
      simp only [Fp, map_mul, MvPolynomial.aeval_X, mul_pow, ← sub_mul]
      exact dvd_mul_of_dvd_left hA _
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simpa using hbase
  | succ k hk ih =>
    obtain ⟨C, hC⟩ := ih; rw [sub_eq_iff_eq_add, add_comm] at hC
    have hpowL : F ^ (p ^ (k + 1)) = (F ^ (p ^ k)) ^ p := by rw [pow_succ, pow_mul]
    have hpowR : Fp ^ (p ^ (k + 1 - 1)) = (Fp ^ (p ^ (k - 1))) ^ p := by
      rw [Nat.add_sub_cancel k 1]; conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, pow_mul]
    rw [hpowL, hpowR, hC, add_pow, Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero, add_sub_cancel_right]
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hjp : j < p := Finset.mem_range.mp hj
    have hp2 : 2 ≤ p := hp.two_le
    rw [mul_pow, ← pow_mul]
    rcases eq_or_ne j 0 with rfl | hj0
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (by nlinarith : k + 1 ≤ k * p)
      simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, tsub_zero, mul_zero, pow_zero,
        one_mul, ← pow_mul, hr, pow_add]
      exact ⟨(p : MvPolynomial σ ℤ) ^ r * C ^ p, by ring⟩
    · obtain ⟨c₀, hc₀⟩ := Nat.cast_dvd_cast (α := MvPolynomial σ ℤ) (hp.dvd_choose_self hj0 hjp)
      have hexp : k + 1 ≤ 1 + k * (p - j) := by
        have := Nat.mul_le_mul_left k (by omega : 1 ≤ p - j); omega
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hexp
      refine ⟨(p : MvPolynomial σ ℤ) ^ r * c₀ * Fp ^ (p ^ (k - 1) * j) * C ^ (p - j), ?_⟩
      have hp1 : (p : MvPolynomial σ ℤ) * ((p : MvPolynomial σ ℤ) ^ k) ^ (p - j) =
          (p : MvPolynomial σ ℤ) ^ (k + 1) * (p : MvPolynomial σ ℤ) ^ r := by
        rw [← pow_mul]; nth_rw 1 [← pow_one (p : MvPolynomial σ ℤ)]; rw [← pow_add, hr, pow_add]
      rw [← mul_pow, hc₀, mul_pow]
      calc Fp ^ (p ^ (k - 1) * j) * (((p : MvPolynomial σ ℤ) ^ k) ^ (p - j) * C ^ (p - j)) *
            ((p : MvPolynomial σ ℤ) * c₀)
          = ((p : MvPolynomial σ ℤ) * ((p : MvPolynomial σ ℤ) ^ k) ^ (p - j)) *
              (c₀ * Fp ^ (p ^ (k - 1) * j) * C ^ (p - j)) := by ring
        _ = (p : MvPolynomial σ ℤ) ^ (k + 1) *
              ((p : MvPolynomial σ ℤ) ^ r * c₀ * Fp ^ (p ^ (k - 1) * j) * C ^ (p - j)) := by
            rw [hp1]; ring

/-- **$\mathbb{Z}$-integrality of Lyndon symmetric functions**: for every $n \ge 0$, $L_n$ lies in
the image of the integral symmetric submodule $\Lambda_{\mathbb{Z}}^n$. -/
theorem exists_integral_lyndonSymm (n : ℕ) :
    ∃ l : stableSymmetricSubmodule ℤ n,
      (stableSymmetricProjEquiv R le_rfl).symm
        ⟨(stableSymmetricProj ℤ n n l : MvPolynomial (Fin n) ℤ).map (Int.castRingHom R),
          mem_symmetricHomogeneousSubmodule.mpr
            ⟨(mem_symmetricHomogeneousSubmodule.mp (Subtype.prop _)).1.map _,
             (mem_symmetricHomogeneousSubmodule.mp (Subtype.prop _)).2.map _⟩⟩ =
      lyndonSymm R n := by
  classical
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨0, by simp⟩
  let P : MvPolynomial (Fin n) ℤ :=
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) • (psum (Fin n) ℤ d) ^ (n / d)
  have hP_symm : MvPolynomial.IsSymmetric P := fun σ ↦ by
    simp only [P, map_sum, map_zsmul, map_pow]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [psum_isSymmetric (Fin n) ℤ d σ]
  have hP_hom : P.IsHomogeneous n := MvPolynomial.IsHomogeneous.sum _ _ n fun d hd ↦ by
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hpsum_hom : (psum (Fin n) ℤ d).IsHomogeneous d :=
      MvPolynomial.IsHomogeneous.sum _ _ d fun i _ ↦ by
        simpa using (MvPolynomial.isHomogeneous_X ℤ i).pow d
    rw [zsmul_eq_mul, show ((ArithmeticFunction.moebius d : ℤ) : MvPolynomial (Fin n) ℤ) =
      MvPolynomial.C (ArithmeticFunction.moebius d : ℤ) from rfl]
    simpa [hmul] using (MvPolynomial.isHomogeneous_C (Fin n)
      (ArithmeticFunction.moebius d : ℤ)).mul (by simpa [hmul] using hpsum_hom.pow (n / d))
  have hdvd_k : ∀ k : ℕ, k ∣ n → ((k : MvPolynomial (Fin n) ℤ)) ∣ P := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkn
      have hk0 : k ≠ 0 := fun hk0 ↦ hn0 (zero_dvd_iff.mp (hk0 ▸ hkn))
      rcases eq_or_ne k 1 with rfl | hk1
      · simp
      · set p : ℕ := k.minFac
        have hp_prime : p.Prime := Nat.minFac_prime hk1
        set e : ℕ := k.factorization p
        have he1 : 1 ≤ e := Nat.succ_le_of_lt
          (Nat.Prime.factorization_pos_of_dvd hp_prime hk0 (Nat.minFac_dvd k))
        set m : ℕ := k / p ^ e
        have hkm : p ^ e * m = k := Nat.ordProj_mul_ordCompl_eq_self k p
        have hcop : IsCoprime ((p ^ e : ℕ) : MvPolynomial (Fin n) ℤ)
            ((m : ℕ) : MvPolynomial (Fin n) ℤ) := by
          obtain ⟨a, b, hab⟩ := ((hp_prime.coprime_iff_not_dvd.mpr
            (Nat.not_dvd_ordCompl hp_prime hk0)).pow_left e).isCoprime
          exact ⟨(a : MvPolynomial (Fin n) ℤ), (b : MvPolynomial (Fin n) ℤ), by exact_mod_cast hab⟩
        have hm_lt : m < k := by
          have hp2 : 2 ≤ p ^ e := le_trans hp_prime.two_le (Nat.le_self_pow (by omega) p)
          have hm_pos : 0 < m := Nat.div_pos (Nat.ordProj_le p hk0) (pow_pos hp_prime.pos e)
          nlinarith
        have hdiv_m := ih m hm_lt (dvd_trans (hkm ▸ dvd_mul_left m (p ^ e)) hkn)
        have hdiv_pe : ((p ^ e : ℕ) : MvPolynomial (Fin n) ℤ) ∣ P := by
          have hpe_dvd_n : p ^ e ∣ n := dvd_trans (hkm ▸ dvd_mul_right (p ^ e) m) hkn
          have hp_dvd_n : p ∣ n := dvd_trans (dvd_pow_self p (by omega : e ≠ 0)) hpe_dvd_n
          let S0 : Finset ℕ := n.divisors.filter fun d ↦ Squarefree d ∧ ¬ p ∣ d
          have hdisj : Disjoint S0 (S0.image (p * ·)) := Finset.disjoint_left.mpr fun x hxm hxi ↦ by
            rcases Finset.mem_image.mp hxi with ⟨d, _, rfl⟩
            exact (Finset.mem_filter.mp hxm).2.2 (dvd_mul_right p d)
          have hsub : S0 ∪ S0.image (p * ·) ⊆ n.divisors := fun x hx ↦ by
            rcases Finset.mem_union.mp hx with hxm | hxi
            · exact (Finset.mem_filter.mp hxm).1
            · rcases Finset.mem_image.mp hxi with ⟨d, hdm, rfl⟩
              have hd_mem := Finset.mem_filter.mp hdm
              exact Nat.mem_divisors.mpr ⟨(hp_prime.coprime_iff_not_dvd.mpr
                hd_mem.2.2).mul_dvd_of_dvd_of_dvd hp_dvd_n (Nat.dvd_of_mem_divisors hd_mem.1), hn0⟩
          have hzero_rest : ∀ x ∈ n.divisors \ (S0 ∪ S0.image (p * ·)),
              (ArithmeticFunction.moebius x : ℤ) • (psum (Fin n) ℤ x) ^ (n / x) = 0 := by
            intro x hx; rw [Finset.mem_sdiff, Finset.mem_union] at hx
            by_cases hsf : Squarefree x
            · exfalso; by_cases hpx : p ∣ x
              · obtain ⟨d, rfl⟩ := hpx
                have hpd : ¬ p ∣ d := fun h ↦
                  hp_prime.ne_one (Nat.isUnit_iff.mp (hsf p (mul_dvd_mul_left p h)))
                exact hx.2 (Or.inr (Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr
                  ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left d p)
                    (Nat.dvd_of_mem_divisors hx.1), hn0⟩, hsf.of_mul_right, hpd⟩, rfl⟩))
              · exact hx.2 (Or.inl (Finset.mem_filter.mpr ⟨hx.1, hsf, hpx⟩))
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf, zero_smul]
          have hsplit_div : P = ∑ d ∈ S0, (ArithmeticFunction.moebius d : ℤ) •
              ((psum (Fin n) ℤ d) ^ (n / d) - (psum (Fin n) ℤ (p * d)) ^ (n / (p * d))) := by
            dsimp only [P]
            rw [← Finset.sum_sdiff hsub, Finset.sum_eq_zero hzero_rest, zero_add,
              Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ hab ↦
                mul_left_cancel₀ hp_prime.ne_zero hab), ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun d hd0 ↦ ?_
            have hcop_pd : Nat.Coprime p d :=
              hp_prime.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hd0).2.2
            rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pd,
              ArithmeticFunction.moebius_apply_prime hp_prime, neg_one_mul, neg_smul,
              ← sub_eq_add_neg, ← smul_sub]
          rw [hsplit_div, Nat.cast_pow]
          refine Finset.dvd_sum fun d hd0 ↦ ?_
          have hd_mem := Finset.mem_filter.mp hd0
          have hpe_dvd_nd : p ^ e ∣ n / d :=
            ((hp_prime.coprime_iff_not_dvd.mpr hd_mem.2.2).pow_left e).dvd_of_dvd_mul_left
              ((Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd_mem.1)).symm ▸ hpe_dvd_n)
          set M : ℕ := (n / d) / p ^ e
          have hnd_eq : n / d = p ^ e * M := (Nat.mul_div_cancel' hpe_dvd_nd).symm
          have hnpd_eq : n / (p * d) = p ^ (e - 1) * M := by
            rw [Nat.mul_comm p d, ← Nat.div_div_eq_div_mul, hnd_eq,
              show p ^ e = p * p ^ (e - 1) by conv_lhs => rw [← Nat.sub_add_cancel he1, pow_succ'],
              mul_assoc, Nat.mul_div_cancel_left _ hp_prime.pos]
          set F : MvPolynomial (Fin n) ℤ := (psum (Fin n) ℤ d) ^ M
          have hfrob : MvPolynomial.aeval
              (fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ p) (psum (Fin n) ℤ d) =
              psum (Fin n) ℤ (p * d) := by
            simp only [psum, map_sum, map_pow, MvPolynomial.aeval_X, ← pow_mul, mul_comm p d]
          have hF1 : (psum (Fin n) ℤ d) ^ (n / d) = F ^ (p ^ e) := by rw [hnd_eq, mul_comm, pow_mul]
          have hF2 : (psum (Fin n) ℤ (p * d)) ^ (n / (p * d)) =
              (MvPolynomial.aeval (fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ p) F) ^
                (p ^ (e - 1)) := by
            simp only [F, map_pow, hfrob]; rw [hnpd_eq, mul_comm (p ^ (e - 1)) M, pow_mul]
          rw [hF1, hF2, zsmul_eq_mul]
          exact dvd_mul_of_dvd_right (prime_pow_dvd_pow_sub_frobenius hp_prime F e he1) _
        rw [← hkm, Nat.cast_mul]; exact hcop.mul_dvd hdiv_pe hdiv_m
  obtain ⟨Q, hQ⟩ := hdvd_k n dvd_rfl
  have hQ_symm : MvPolynomial.IsSymmetric Q := fun σ ↦
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn0) (by simpa [hQ] using hP_symm σ)
  have hQ_hom : Q.IsHomogeneous n := fun m hm ↦ by
    have hcoeff : P.coeff m = (n : ℤ) * Q.coeff m := by
      rw [hQ]; change (MvPolynomial.C (n : ℤ) * Q).coeff m = _; rw [MvPolynomial.coeff_C_mul]
    by_cases hsum : ∑ i, m i = n
    · simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hsum
    · by_contra hne
      have hP0 : P.coeff m = 0 := by by_contra hPne; exact hne (hP_hom hPne)
      rw [hP0] at hcoeff
      exact hm ((mul_eq_zero.mp hcoeff.symm).resolve_left (Nat.cast_ne_zero.mpr hn0))
  refine ⟨(stableSymmetricProjEquiv ℤ le_rfl).symm
    ⟨Q, mem_symmetricHomogeneousSubmodule.mpr ⟨hQ_symm, hQ_hom⟩⟩, ?_⟩
  apply (stableSymmetricProjEquiv R le_rfl).injective
  rw [LinearEquiv.apply_symm_apply]
  ext1
  dsimp only
  have h1 := congrArg (fun x : symmetricHomogeneousSubmodule (Fin n) ℤ n ↦
    (x : MvPolynomial (Fin n) ℤ).map (Int.castRingHom R))
    (LinearEquiv.apply_symm_apply (stableSymmetricProjEquiv ℤ le_rfl)
      ⟨Q, mem_symmetricHomogeneousSubmodule.mpr ⟨hQ_symm, hQ_hom⟩⟩)
  rw [stableSymmetricProjEquiv_apply] at h1
  change (MvPolynomial.map (Int.castRingHom R))
      (stableSymmetricProj ℤ n n ((stableSymmetricProjEquiv ℤ le_rfl).symm _) :
        MvPolynomial (Fin n) ℤ) =
    (stableSymmetricProjEquiv R le_rfl (lyndonSymm R n) : MvPolynomial (Fin n) R)
  rw [h1, stableSymmetricProjEquiv_apply]
  have hP_proj : P.map (Int.castRingHom R) =
      ∑ x ∈ n.divisors.attach, (ArithmeticFunction.moebius x.val : R) •
        specialization R n ((DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) x.val
          (stablePsum R (Nat.pos_of_mem_divisors x.property).ne')) ^ (n / x.val)) := by
    have hmp : ∀ k, (psum (Fin n) ℤ k).map (Int.castRingHom R) = psum (Fin n) R k := fun k ↦ by
      simp [psum]
    simp only [P, map_sum, map_zsmul, map_pow, hmp, specialization_of,
      coe_stableSymmetricProj_stablePsum, ← Finset.sum_attach n.divisors]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [zsmul_eq_mul, Algebra.smul_def]; rfl
  have hn_inv : algebraMap ℚ R (n : ℚ)⁻¹ * (n : R) = 1 := by
    rw [show (n : R) = algebraMap ℚ R (n : ℚ) from (map_natCast (algebraMap ℚ R) n).symm,
      ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn0), map_one]
  have hQ_cast : (n : R) • (Q.map (Int.castRingHom R)) = P.map (Int.castRingHom R) := by
    rw [hQ, map_mul, map_natCast, Algebra.smul_def]; rfl
  dsimp only
  rw [← specialization_of, of_lyndonSymm hn0, map_smul, map_sum]
  simp_rw [map_smul]
  rw [← hP_proj, ← hQ_cast, smul_smul, hn_inv, one_smul]

end LyndonSymm

end TauCeti.SymmetricFunction
