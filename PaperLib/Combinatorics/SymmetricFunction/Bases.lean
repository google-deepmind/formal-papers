module

public import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
public import TauCeti.RepresentationTheory.Symmetric.Stable.HallInner
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basis
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Generators
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.HallInner
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.JacobiTrudi
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Monomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MultiplicativeBasis
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Omega

import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Monomial

/-!
# Partition-Indexed Bases and the Hall Inner Product on Symmetric Functions

This module complements `TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.*` with:
- semiring-level zero-specialization stability and projection equivalences
  `TauCeti.symmetricHomogeneousSnocZeroEquiv` and `TauCeti.stableSymmetricProjSemiringEquiv`
  (over arbitrary `[CommSemiring R]`, whereas `TauCeti.stableSymmetricProjEquiv` requires
  `[CommRing R]`);
- degree-$n$ homogeneous bases `TauCeti.stableHsymmBasis`, `TauCeti.stableEsymmBasis`, and
  `TauCeti.stablePsumBasis` of `TauCeti.stableSymmetricSubmodule R n`;
- additional identities and non-vacuity witnesses over `TauCeti`'s canonical `stableMsymm`,
  `stableEsymmPart`, `stableHsymmPart`, `stablePsumPart`, `stableMsymmBasis`, and
  `stableHallInner`.

## Main declarations

- `TauCeti.symmetricHomogeneousSnocZeroEquiv`, `TauCeti.stableSymmetricProjSemiringEquiv`
- `TauCeti.stableHsymmBasis`, `TauCeti.stableEsymmBasis`, `TauCeti.stablePsumBasis`
- `TauCeti.stablePsumPart_eq_sum_spechtCharValue_smul_stableSchur`,
  `TauCeti.stableHallInner_stableHsymmPart_right`,
  `TauCeti.stableSchurBasis_repr_stablePsumPart`

## References

* Darij Grinberg, *Generalized Whitney formulas for broken circuits in ambigraphs and matroids*,
  arXiv:1604.03063 (2016) (source licensed under CC0 1.0).
-/

public section

namespace TauCeti

open MvPolynomial DirectSum Finset

/-! ### Stability of monomial symmetric polynomials and semiring projections -/

section MonomialStability

variable {R : Type*} [CommSemiring R]

/-- Specializing $x_d \mapsto 0$ preserves symmetric homogeneous polynomials of degree $n$. -/
theorem aeval_snoc_zero_mem_symmetricHomogeneousSubmodule {n d : ℕ}
    {p : MvPolynomial (Fin (d + 1)) R} (hp : p ∈ symmetricHomogeneousSubmodule (Fin (d + 1)) R n) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) p ∈
      symmetricHomogeneousSubmodule (Fin d) R n := by
  have hspan : p ∈ Submodule.span R
      (Set.range fun ν : {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin (d + 1))} ↦
        (msymm (Fin (d + 1)) R ν.val : MvPolynomial (Fin (d + 1)) R)) := by
    have hmap := Submodule.mem_map_of_mem
      (f := (symmetricHomogeneousSubmodule (Fin (d + 1)) R n).subtype)
      ((msymmBasis (Fin (d + 1)) R n).mem_span ⟨p, hp⟩)
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    simpa only [Function.comp_def, Submodule.subtype_apply, coe_msymmBasis] using hmap
  refine Submodule.span_induction (fun _ h ↦ ?_) (zero_mem _)
    (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun c _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hspan
  obtain ⟨ν, rfl⟩ := h
  exact (aeval_snoc_zero_msymm R d ν.val).symm ▸ msymm_mem_symmetricHomogeneousSubmodule ν.val

variable (R) in
/-- The $R$-linear zero-specialization map $\rho_d^n : \Lambda_{R,d+1}^n \to \Lambda_{R,d}^n$. -/
noncomputable def symmetricHomogeneousSnocZero (n d : ℕ) :
    symmetricHomogeneousSubmodule (Fin (d + 1)) R n →ₗ[R]
      symmetricHomogeneousSubmodule (Fin d) R n :=
  LinearMap.codRestrict (symmetricHomogeneousSubmodule (Fin d) R n)
    ((aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0)).toLinearMap.comp
      (symmetricHomogeneousSubmodule (Fin (d + 1)) R n).subtype)
    fun p ↦ aeval_snoc_zero_mem_symmetricHomogeneousSubmodule p.property

variable (R) in
/-- Definitional expansion of `TauCeti.symmetricHomogeneousSnocZero`. -/
theorem symmetricHomogeneousSnocZero_def (n d : ℕ) :
    symmetricHomogeneousSnocZero R n d =
      LinearMap.codRestrict (symmetricHomogeneousSubmodule (Fin d) R n)
        ((aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0)).toLinearMap.comp
          (symmetricHomogeneousSubmodule (Fin (d + 1)) R n).subtype)
        fun p ↦ aeval_snoc_zero_mem_symmetricHomogeneousSubmodule p.property := (rfl)

@[simp, grind =] theorem coe_symmetricHomogeneousSnocZero_apply (n d : ℕ)
    (p : symmetricHomogeneousSubmodule (Fin (d + 1)) R n) :
    (symmetricHomogeneousSnocZero R n d p : MvPolynomial (Fin d) R) =
      aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0)
        (p : MvPolynomial (Fin (d + 1)) R) := (rfl)

/-- Whenever $n \le d$, $\rho_d^n : \Lambda_{R,d+1}^n \to \Lambda_{R,d}^n$ is bijective. -/
theorem aeval_snoc_zero_symmetricHomogeneous_bijective {n d : ℕ} (hn : n ≤ d) :
    Function.Bijective (symmetricHomogeneousSnocZero R n d) := by
  let b₁ := (msymmBasis (Fin (d + 1)) R n).reindex
    (partitionEquivSchurIndex (Fin (d + 1)) n (by simpa using hn.trans d.le_succ)).symm
  let b₀ := (msymmBasis (Fin d) R n).reindex
    (partitionEquivSchurIndex (Fin d) n (by simpa using hn)).symm
  suffices symmetricHomogeneousSnocZero R n d = (b₁.equiv b₀ (.refl _)).toLinearMap by
    exact this ▸ (b₁.equiv b₀ (.refl _)).bijective
  refine b₁.ext fun μ ↦ Subtype.ext ?_
  change (symmetricHomogeneousSnocZero R n d (b₁ μ) : MvPolynomial (Fin d) R) =
    b₁.equiv b₀ (.refl _) (b₁ μ)
  rw [b₁.equiv_apply, Equiv.refl_apply, coe_symmetricHomogeneousSnocZero_apply]
  simp only [b₁, b₀, Module.Basis.reindex_apply, Equiv.symm_symm, coe_msymmBasis,
    partitionEquivSchurIndex_apply, aeval_snoc_zero_msymm]

variable (R) in
/-- For $n \le d$, the linear equivalence $\rho_d^n : \Lambda_{R,d+1}^n \simeq \Lambda_{R,d}^n$. -/
noncomputable def symmetricHomogeneousSnocZeroEquiv {n d : ℕ} (hn : n ≤ d) :
    symmetricHomogeneousSubmodule (Fin (d + 1)) R n ≃ₗ[R]
      symmetricHomogeneousSubmodule (Fin d) R n :=
  LinearEquiv.ofBijective (symmetricHomogeneousSnocZero R n d)
    (aeval_snoc_zero_symmetricHomogeneous_bijective hn)

@[simp, grind =] theorem symmetricHomogeneousSnocZeroEquiv_apply {n d : ℕ} (hn : n ≤ d)
    (p : symmetricHomogeneousSubmodule (Fin (d + 1)) R n) :
    symmetricHomogeneousSnocZeroEquiv R hn p = symmetricHomogeneousSnocZero R n d p := (rfl)

/-- For $n \le d$, `stableSymmetricProj R n d` is injective over any commutative semiring. -/
theorem stableSymmetricProj_injective_of_le {n d : ℕ} (hn : n ≤ d) :
    Function.Injective (stableSymmetricProj R n d) := by
  refine fun f g hfg ↦ stableSymmetricSubmodule_ext fun e ↦ ?_
  rcases le_total e d with hed | hde
  · clear hn
    induction d, hed using Nat.le_induction with
    | base => exact hfg
    | succ k _ ih =>
      exact ih (Subtype.ext (by rw [← aeval_snoc_zero_stableSymmetricProj k f,
        ← aeval_snoc_zero_stableSymmetricProj k g, hfg]))
  · induction e, hde using Nat.le_induction with
    | base => exact hfg
    | succ k hdk ih =>
      refine (aeval_snoc_zero_symmetricHomogeneous_bijective (R := R) (hn.trans hdk)).1
        (Subtype.ext ?_)
      rw [coe_symmetricHomogeneousSnocZero_apply, coe_symmetricHomogeneousSnocZero_apply,
        aeval_snoc_zero_stableSymmetricProj, aeval_snoc_zero_stableSymmetricProj, ih]

/-- Over any commutative semiring $R$, $\pi_d^n : \Lambda_R^n \to \Lambda_{R,d}^n$ is surjective. -/
theorem stableSymmetricProj_surjective_semiring (n d : ℕ) :
    Function.Surjective (stableSymmetricProj R n d) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (msymmBasis (Fin d) R n).span_eq, Submodule.span_le]
  rintro _ ⟨μ, rfl⟩
  refine ⟨stableMsymm R μ.val, Subtype.ext ?_⟩
  rw [coe_stableSymmetricProj_stableMsymm, coe_msymmBasis]

/-- For $n \le d$, $\pi_d^n : \Lambda_R^n \to \Lambda_{R,d}^n$ is bijective. -/
theorem stableSymmetricProj_bijective_of_le {n d : ℕ} (hn : n ≤ d) :
    Function.Bijective (stableSymmetricProj R n d) :=
  ⟨stableSymmetricProj_injective_of_le hn, stableSymmetricProj_surjective_semiring n d⟩

variable (R) in
/-- For $n \le d$, the linear equivalence $\pi_d^n : \Lambda_R^n \simeq \Lambda_{R,d}^n$. -/
noncomputable def stableSymmetricProjSemiringEquiv {n d : ℕ} (hn : n ≤ d) :
    stableSymmetricSubmodule R n ≃ₗ[R] symmetricHomogeneousSubmodule (Fin d) R n :=
  LinearEquiv.ofBijective (stableSymmetricProj R n d) (stableSymmetricProj_bijective_of_le hn)

@[simp, grind =] theorem stableSymmetricProjSemiringEquiv_apply {n d : ℕ} (hn : n ≤ d)
    (f : stableSymmetricSubmodule R n) :
    stableSymmetricProjSemiringEquiv R hn f = stableSymmetricProj R n d f := (rfl)

end MonomialStability

/-! ### Stable partition-family specialization lemmas -/

section StablePartitionFamilies

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- Zero-specialization stability of elementary symmetric polynomial products $e_\mu$. -/
theorem aeval_snoc_zero_esymmPart (d : ℕ) (μ : n.Partition) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) (esymmPart (Fin (d + 1)) R μ) =
      esymmPart (Fin d) R μ := by
  rw [esymmPart, esymmPart, map_multiset_prod, Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun k _ ↦ aeval_snoc_zero_esymm R d k)

/-- Zero-specialization stability of complete homogeneous symmetric polynomial products $h_\mu$. -/
theorem aeval_snoc_zero_hsymmPart (d : ℕ) (μ : n.Partition) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) (hsymmPart (Fin (d + 1)) R μ) =
      hsymmPart (Fin d) R μ := by
  rw [hsymmPart, hsymmPart, map_multiset_prod, Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun k _ ↦ aeval_snoc_zero_hsymm d k)

/-- Zero-specialization stability of power-sum symmetric polynomial products $p_\mu$. -/
theorem aeval_snoc_zero_psumPart (d : ℕ) (μ : n.Partition) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) (psumPart (Fin (d + 1)) R μ) =
      psumPart (Fin d) R μ := by
  rw [psumPart, psumPart, map_multiset_prod, Multiset.map_map]
  exact congrArg Multiset.prod
    (Multiset.map_congr rfl fun k hk ↦ aeval_snoc_zero_psum d (μ.parts_pos hk).ne')

@[simp, grind =] theorem stableMsymm_zero (μ : (0 : ℕ).Partition) :
    stableMsymm R μ = stableSymmetricOne R :=
  Subsingleton.elim μ (.indiscrete 0) ▸ stableMsymm_indiscrete_zero

@[simp, grind =] theorem stableEsymmPart_zero (μ : (0 : ℕ).Partition) :
    stableEsymmPart R μ = stableSymmetricOne R :=
  Subsingleton.elim μ (.indiscrete 0) ▸ (stableEsymmPart_indiscrete R 0).trans (stableEsymm_zero R)

@[simp, grind =] theorem stableHsymmPart_zero (μ : (0 : ℕ).Partition) :
    stableHsymmPart R μ = stableSymmetricOne R :=
  Subsingleton.elim μ (.indiscrete 0) ▸ (stableHsymmPart_indiscrete R 0).trans (stableHsymm_zero R)

end StablePartitionFamilies

namespace SymmetricFunction

section HsymmAlgHomSemiring

variable (R : Type*) [CommSemiring R]

/-- Definitional expansion of `TauCeti.SymmetricFunction.hsymmAlgHom`. -/
theorem hsymmAlgHom_def :
    hsymmAlgHom R = aeval fun r ↦ DirectSum.of _ (r + 1) (stableHsymm R (r + 1)) :=
  MvPolynomial.algHom_ext fun r ↦ by simp [hsymmAlgHom_X]

end HsymmAlgHomSemiring

section HsymmAlgEquivRing

variable (R : Type*) [CommRing R]

/-- **Stable $h$–$e$ convolution**: $\sum_{r=0}^m h_r (-1)^{m-r} e_{m-r} = \delta_{m,0}$. -/
theorem sum_range_of_stableHsymm_mul_neg_one_pow_mul_of_stableEsymm (m : ℕ) :
    (∑ r ∈ range (m + 1), DirectSum.of _ r (stableHsymm R r) *
      ((-1 : SymmetricFunction R) ^ (m - r) * DirectSum.of _ (m - r) (stableEsymm R (m - r)))) =
      if m = 0 then 1 else 0 :=
  ext_specialization fun d ↦ by
    rw [map_sum]
    simp only [map_mul, map_pow, map_neg, map_one, specialization_of,
      coe_stableSymmetricProj_stableHsymm, coe_stableSymmetricProj_stableEsymm]
    rw [sum_range_hsymm_mul_neg_one_pow_mul_esymm R m]
    split_ifs <;> simp

/-- **Reflected $e$–$h$ convolution**: $\sum_{r=0}^m e_r (-1)^{m-r} h_{m-r} = \delta_{m,0}$. -/
theorem sum_range_of_stableEsymm_mul_neg_one_pow_mul_of_stableHsymm (m : ℕ) :
    (∑ r ∈ range (m + 1), DirectSum.of _ r (stableEsymm R r) *
      ((-1 : SymmetricFunction R) ^ (m - r) * DirectSum.of _ (m - r) (stableHsymm R (m - r)))) =
      if m = 0 then 1 else 0 := by
  let eG (r : ℕ) : SymmetricFunction R := DirectSum.of _ r (stableEsymm R r)
  let hG (r : ℕ) : SymmetricFunction R := DirectSum.of _ r (stableHsymm R r)
  change (∑ r ∈ range (m + 1), eG r * ((-1 : SymmetricFunction R) ^ (m - r) * hG (m - r))) = _
  rcases eq_or_ne m 0 with rfl | hm
  · simp [eG, hG]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    have h0 : (∑ r ∈ range (m + 1), hG r * ((-1) ^ (m - r) * eG (m - r))) = 0 := by
      simpa [eG, hG, hm] using sum_range_of_stableHsymm_mul_neg_one_pow_mul_of_stableEsymm R m
    have hflip := Finset.sum_range_reflect (fun r ↦ hG r * ((-1) ^ (m - r) * eG (m - r))) (m + 1)
    simp only [Nat.add_sub_cancel_right] at hflip
    have hmul : (-1 : SymmetricFunction R) ^ m *
        (∑ r ∈ range (m + 1), eG r * ((-1) ^ (m - r) * hG (m - r))) = 0 := by
      rw [mul_sum, ← h0, ← hflip]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hle : r ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr)
      have hpow : (-1 : SymmetricFunction R) ^ r =
          (-1 : SymmetricFunction R) ^ m * (-1 : SymmetricFunction R) ^ (m - r) := by
        rw [← pow_add, show m + (m - r) = r + 2 * (m - r) by omega, pow_add, pow_mul,
          neg_one_sq, one_pow, mul_one]
      rw [Nat.sub_sub_self hle, hpow]
      ring
    have hneg : (-1 : SymmetricFunction R) ^ m * (-1 : SymmetricFunction R) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [← one_mul (∑ r ∈ range (m + 1), _)]
    nth_rw 1 [← hneg]
    rw [mul_assoc, hmul, mul_zero]

/-- Substituting $h_r$ for $e_r$ sends each generator $e_n$ to $h_n$. -/
theorem hsymmAlgHom_esymmAlgEquiv_symm_of_stableEsymm (n : ℕ) :
    hsymmAlgHom R ((esymmAlgEquiv R).symm (DirectSum.of _ n (stableEsymm R n))) =
      DirectSum.of _ n (stableHsymm R n) := by
  cases n with
  | zero => simp
  | succ r => rw [esymmAlgEquiv_symm_of_stableEsymm, hsymmAlgHom_X]

/-- Substituting $h_r$ for $e_r$ in the elementary expansion of $h_n$ recovers $e_n$. -/
theorem hsymmAlgHom_esymmAlgEquiv_symm_of_stableHsymm (n : ℕ) :
    hsymmAlgHom R ((esymmAlgEquiv R).symm (DirectSum.of _ n (stableHsymm R n))) =
      DirectSum.of _ n (stableEsymm R n) := by
  rw [← omega_esymmAlgHom, ← esymmAlgEquiv_apply, AlgEquiv.apply_symm_apply, omega_of_stableHsymm]

/-- Over a commutative ring $R$, $\Phi_h : R[X_0, X_1, \dots] \to \Lambda_R$ is bijective. -/
theorem hsymmAlgHom_bijective : Function.Bijective (hsymmAlgHom R) :=
  ⟨hsymmAlgHom_injective R, hsymmAlgHom_surjective R⟩

end HsymmAlgEquivRing

end SymmetricFunction

/-! ### Additional stable Hall inner product and basis identities -/

section StableHallInner

variable (R : Type*) [CommRing R]

/-- **Stable Frobenius formula**: $p_\rho = \sum_{\mu \vdash n} \chi^\mu(\rho) s_\mu$. -/
theorem stablePsumPart_eq_sum_spechtCharValue_smul_stableSchur {n : ℕ} (ρ : n.Partition) :
    stablePsumPart R ρ = ∑ μ : n.Partition, spechtCharValue μ ρ • stableSchur R μ :=
  stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext <| by
    simp [map_sum, psumPart_eq_sum_spechtCharValue_smul_schurPoly]

variable {R} {n : ℕ}

namespace SymmetricFunction

@[simp, grind =]
theorem hallInner_of_right (x : SymmetricFunction R) (n : ℕ) (g : stableSymmetricSubmodule R n) :
    hallInner R x (DirectSum.of _ n g) = stableHallInner R n (x n) g := by
  rw [hallInner_comm, hallInner_of_left, stableHallInner_comm]

end SymmetricFunction

/-- Pairing $h_\nu$ on the right extracts the $\nu$-coordinate in `TauCeti.stableMsymmBasis`. -/
theorem stableHallInner_stableHsymmPart_right (f : stableSymmetricSubmodule R n) (ν : n.Partition) :
    stableHallInner R n f (stableHsymmPart R ν) = (stableMsymmBasis R n).repr f ν :=
  (stableHallInner_comm f _).trans (stableHallInner_stableHsymmPart_left ν f)

@[simp, grind =] theorem stableSchurBasis_repr_stablePsumPart (ρ μ : n.Partition) :
    (stableSchurBasis R n).repr (stablePsumPart R ρ) μ = spechtCharValue μ ρ := by
  rw [← stableHallInner_stableSchur_right, stableHallInner_stablePsumPart_stableSchur]

end StableHallInner

section EsymmHsymmBases

variable (R : Type*) [CommRing R]

/-- **Complete homogeneous basis**: $(h_\mu)_{\mu \vdash n}$ is an $R$-basis of $\Lambda_R^n$. -/
noncomputable def stableHsymmBasis (n : ℕ) :
    Module.Basis n.Partition R (stableSymmetricSubmodule R n) :=
  (stableMsymmBasis R n).dualBasis.map (stableSchurBasis R n).toDualEquiv.symm

@[simp, grind =] theorem stableHsymmBasis_apply {n : ℕ} (μ : n.Partition) :
    stableHsymmBasis R n μ = stableHsymmPart R μ := by
  refine (stableSchurBasis R n).toDualEquiv.injective ?_
  simp only [stableHsymmBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
    Module.Basis.coe_dualBasis, Module.Basis.toDualEquiv_apply, ← stableHallInner_def]
  ext f
  exact (stableHallInner_stableHsymmPart_left μ f).symm

@[simp, grind =] theorem stableHsymmBasis_repr_stableHsymmPart {n : ℕ} (μ : n.Partition) :
    (stableHsymmBasis R n).repr (stableHsymmPart R μ) = Finsupp.single μ 1 :=
  stableHsymmBasis_apply R μ ▸ (stableHsymmBasis R n).repr_self μ

/-- **Elementary basis**: $(e_\mu)_{\mu \vdash n}$ is an $R$-basis of $\Lambda_R^n$. -/
noncomputable def stableEsymmBasis (n : ℕ) :
    Module.Basis n.Partition R (stableSymmetricSubmodule R n) :=
  (stableHsymmBasis R n).map (stableOmega R n)

@[simp, grind =] theorem stableEsymmBasis_apply {n : ℕ} (μ : n.Partition) :
    stableEsymmBasis R n μ = stableEsymmPart R μ := by
  rw [stableEsymmBasis, Module.Basis.map_apply, stableHsymmBasis_apply, stableOmega_stableHsymmPart]

@[simp, grind =] theorem stableEsymmBasis_repr_stableEsymmPart {n : ℕ} (μ : n.Partition) :
    (stableEsymmBasis R n).repr (stableEsymmPart R μ) = Finsupp.single μ 1 :=
  stableEsymmBasis_apply R μ ▸ (stableEsymmBasis R n).repr_self μ

end EsymmHsymmBases

section PsumBasis

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- **Power-sum basis**: over a $\mathbb{Q}$-algebra $R$, $(p_\mu)_{\mu \vdash n}$ is a basis. -/
noncomputable def stablePsumBasis (n : ℕ) :
    Module.Basis n.Partition R (stableSymmetricSubmodule R n) :=
  (psumPartBasis (Fin n) R (by simp : n ≤ Fintype.card (Fin n))).map
    (stableSymmetricProjEquiv R (le_rfl : n ≤ n)).symm

variable {R} {n : ℕ}

@[simp, grind =] theorem stablePsumBasis_apply (μ : n.Partition) :
    stablePsumBasis R n μ = stablePsumPart R μ :=
  (stableSymmetricProjEquiv R (le_rfl : n ≤ n)).injective <| Subtype.ext <| by
    simp [stablePsumBasis]

@[simp, grind =] theorem stablePsumBasis_repr_stablePsumPart (μ : n.Partition) :
    (stablePsumBasis R n).repr (stablePsumPart R μ) = Finsupp.single μ 1 := by
  rw [← stablePsumBasis_apply, Module.Basis.repr_self]

/-- Coordinates in `TauCeti.stablePsumBasis` agree with `TauCeti.psumPartBasis` for $d \ge n$. -/
theorem stablePsumBasis_repr_apply {d : ℕ} (hn : n ≤ d) (f : stableSymmetricSubmodule R n)
    (μ : n.Partition) :
    (stablePsumBasis R n).repr f μ =
      (psumPartBasis (Fin d) R (by simpa using hn)).repr (stableSymmetricProj R n d f) μ := by
  have hb : (stablePsumBasis R n).map (stableSymmetricProjEquiv R hn) =
      psumPartBasis (Fin d) R (by simpa using hn) :=
    Module.Basis.eq_of_apply_eq fun _ ↦ Subtype.ext (by simp)
  have h := congrArg (fun b : Module.Basis _ _ _ ↦
    b.repr (stableSymmetricProjEquiv R hn f) μ) hb
  simp only [Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at h
  rwa [stableSymmetricProjEquiv_apply] at h

end PsumBasis

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Over any nontrivial commutative ring $R$, $e_2 \ne h_2$ in $\Lambda_R^2$. -/
theorem stableEsymm_two_ne_stableHsymm_two : stableEsymm R 2 ≠ stableHsymm R 2 := by
  intro h
  have heval := congrArg (fun f ↦ MvPolynomial.eval ![1, 0]
    (stableSymmetricProj R 2 2 f : MvPolynomial (Fin 2) R)) h
  have hp : powersetCard 2 (univ : Finset (Fin 2)) = {univ} := by decide
  simp [eval_hsymm_fin_two, esymm, hp, Fin.prod_univ_two, Finset.sum_range_succ] at heval

/-- Distinct elements of `stableHsymmBasis R 2` are non-orthogonal (`⟨h_{(1,1)}, h_{(2)}⟩_2 ≠ 0`),
unlike `stableSchurBasis R 2` (`⟨s_{(1,1)}, s_{(2)}⟩_2 = 0`). -/
theorem stableHallInner_stableHsymm_two_ne_zero :
    Nat.Partition.ones 2 ≠ _root_.Nat.Partition.indiscrete 2 ∧
      stableHallInner R 2 (stableSchur R (Nat.Partition.ones 2))
        (stableSchur R (_root_.Nat.Partition.indiscrete 2)) = 0 ∧
      stableHallInner R 2 (stableHsymmPart R (Nat.Partition.ones 2))
        (stableHsymmPart R (_root_.Nat.Partition.indiscrete 2)) ≠ 0 := by
  have hne : Nat.Partition.ones 2 ≠ _root_.Nat.Partition.indiscrete 2 := fun h ↦ by
    simpa [Nat.Partition.ones_parts] using congrArg (fun μ : (2 : ℕ).Partition ↦ μ.parts.card) h
  refine ⟨hne, by rw [stableHallInner_stableSchur, ite_eq_right_iff.mpr fun h ↦ absurd h hne], ?_⟩
  rw [show stableHsymmPart R (Nat.Partition.ones 2) =
    stablePsumPart R (Nat.Partition.ones 2) from
      stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp [hsymmPart, psumPart]),
    show stableHsymmPart R (_root_.Nat.Partition.indiscrete 2) =
      stableSchur R (_root_.Nat.Partition.indiscrete 2) from
      stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp),
    stableHallInner_stablePsumPart_stableSchur, spechtCharValue_indiscrete, Int.cast_one]
  exact one_ne_zero

end Witnesses

end TauCeti
