module

public import PaperLib.Combinatorics.SymmetricFunction.PowerSum
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Power-Sum Polynomial Freedom and Triangular Generators in `SymmetricFunction`

Over any commutative $\mathbb{Q}$-algebra $R$, this module proves polynomial freedom of the
power-sum generators $\{p_n\}_{n \in \mathbb{N}_+}$ and characterizes arbitrary triangular
homogeneous generating sequences in `TauCeti.SymmetricFunction R`:

1. **Power-sum polynomial algebra equivalence (`SymPowerSum.psumAlgEquiv`)**:
   Constructing the explicit recursive inverse to `SymPowerSum.psumAlgHom` via the complete
   homogeneous Newton identities, proving algebraic independence and generation
   (`SymPowerSum.algebraicIndependent_stablePsum`, `SymPowerSum.adjoin_range_stablePsum`,
   `SymPowerSum.algHom_ext_psum`).
2. **Triangular homogeneous generators (`SymPowerSum.triangularGenAlgEquiv`)**:
   Proving that any sequence $(x_n)_{n \in \mathbb{N}_+}$ of degree-$n$ homogeneous symmetric
   functions whose $p_{(n)}$-coefficients are units in $R$ freely generates
   `TauCeti.SymmetricFunction R` (`SymPowerSum.algebraicIndependent_of_triangularGen`,
   `SymPowerSum.adjoin_range_of_triangularGen`).
3. **Integral sharpness (`SymPowerSum.stableHsymm_two_notMem_adjoin_psum_int`)**:
   Witnessing $h_2 \notin \mathbb{Z}[p_1, p_2, \dots]$.

## Main declarations

- `SymPowerSum.psumAlgHom_bijective`, `SymPowerSum.psumAlgHom_injective`,
  `SymPowerSum.psumAlgHom_surjective`, `SymPowerSum.psumAlgEquiv`,
  `SymPowerSum.psumAlgEquiv_apply`, `SymPowerSum.psumAlgEquiv_symm_of_stablePsum`,
  `SymPowerSum.psumAlgEquiv_symm_of_stablePsumPart`, `SymPowerSum.algHom_ext_psum`,
  `SymPowerSum.algebraicIndependent_stablePsum`, `SymPowerSum.adjoin_range_stablePsum`
- `SymPowerSum.triangularGenAlgEquiv`, `SymPowerSum.triangularGenAlgEquiv_apply`,
  `SymPowerSum.algebraicIndependent_of_triangularGen`, `SymPowerSum.adjoin_range_of_triangularGen`
- `SymPowerSum.stableHsymm_two_notMem_adjoin_psum_int`

## References

* John M. Campbell, *A lift of chromatic symmetric functions to $\textsf{NSym}$*,
  arXiv:2410.04669 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SymPowerSum

open TauCeti DirectSum Finset MvPolynomial
open TauCeti.SymmetricFunction

section PsumAlgEquiv

variable (R : Type*) [CommRing R] [Algebra ℚ R]

private noncomputable def hsymmInPoly : ℕ → MvPolynomial ℕ R
  | 0 => 1
  | r + 1 => X r

private noncomputable def psumInHPolyNat : ℕ → MvPolynomial ℕ R
  | 0 => 0
  | k + 1 => ((k + 1 : ℕ) : MvPolynomial ℕ R) * hsymmInPoly R (k + 1) -
      ∑ i : Fin k, hsymmInPoly R (i.val + 1) * psumInHPolyNat (k - i.val)

private noncomputable def psumInHPoly (n : ℕ+) : MvPolynomial ℕ R := psumInHPolyNat R n

omit [Algebra ℚ R] in
private lemma psumInHPolyNat_succ (k : ℕ) :
    psumInHPolyNat R (k + 1) = ((k + 1 : ℕ) : MvPolynomial ℕ R) * hsymmInPoly R (k + 1) -
      ∑ i : Fin k, hsymmInPoly R (i.val + 1) * psumInHPolyNat R (k - i.val) := by
  conv_lhs => rw [psumInHPolyNat]

private noncomputable def hsymmInPPoly : ℕ → MvPolynomial ℕ+ R
  | 0 => 1
  | k + 1 =>
    algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ •
      ∑ i : Fin (k + 1), hsymmInPPoly i.val *
        (X (Nat.toPNat (k + 1 - i.val) (Nat.sub_pos_of_lt i.isLt)) : MvPolynomial ℕ+ R)

private lemma hsymmInPPoly_zero : hsymmInPPoly R 0 = 1 := by
  rw [hsymmInPPoly]

private lemma hsymmInPPoly_succ (k : ℕ) :
    hsymmInPPoly R (k + 1) = algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ •
      ∑ i : Fin (k + 1), hsymmInPPoly R i.val *
        (X (Nat.toPNat (k + 1 - i.val) (Nat.sub_pos_of_lt i.isLt)) : MvPolynomial ℕ+ R) := by
  conv_lhs => rw [hsymmInPPoly]

private lemma natCast_smul_hsymmInPPoly (k : ℕ) :
    ((k + 1 : ℕ) : MvPolynomial ℕ+ R) * hsymmInPPoly R (k + 1) =
      ∑ i : Fin (k + 1), hsymmInPPoly R i.val *
        (X (Nat.toPNat (k + 1 - i.val) (Nat.sub_pos_of_lt i.isLt)) : MvPolynomial ℕ+ R) := by
  rw [hsymmInPPoly_succ]
  have hcast : ((k + 1 : ℕ) : MvPolynomial ℕ+ R) =
      algebraMap R (MvPolynomial ℕ+ R) (algebraMap ℚ R ((k + 1 : ℕ) : ℚ)) := by simp
  rw [hcast, ← Algebra.smul_def, smul_smul, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), map_one, one_smul]

omit [Algebra ℚ R] in
private lemma hsymmAlgEquiv_hsymmInPoly (m : ℕ) :
    hsymmAlgEquiv R (hsymmInPoly R m) = DirectSum.of _ m (stableHsymm R m) := by
  cases m with
  | zero => simp [hsymmInPoly]
  | succ r => simp [hsymmInPoly]

omit [Algebra ℚ R] in
private lemma hsymmAlgEquiv_psumInHPolyNat (m : ℕ) (hm : m ≠ 0) :
    hsymmAlgEquiv R (psumInHPolyNat R m) = DirectSum.of _ m (stablePsum R hm) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => exact absurd rfl hm
    | succ k =>
      rw [psumInHPolyNat_succ]
      simp only [map_sub, map_mul, map_natCast, map_sum, hsymmAlgEquiv_hsymmInPoly]
      have hsub : ∀ i : Fin k,
          hsymmAlgEquiv R (psumInHPolyNat R (k - i.val)) =
            DirectSum.of _ (k - i.val) (stablePsum R (Nat.sub_ne_zero_of_lt i.isLt)) :=
        fun i ↦ ih (k - i.val) (by omega) (Nat.sub_ne_zero_of_lt i.isLt)
      simp_rw [hsub]
      exact (of_stablePsum_eq_natCast_mul_stableHsymm_sub (R := R) k).symm

omit [Algebra ℚ R] in
private lemma hsymmAlgEquiv_psumInHPoly (n : ℕ+) :
    hsymmAlgEquiv R (psumInHPoly R n) = DirectSum.of _ (n : ℕ) (stablePsum R n.ne_zero) :=
  hsymmAlgEquiv_psumInHPolyNat R (n : ℕ) n.ne_zero

private lemma aeval_hsymmInPPoly_eq (m : ℕ) :
    aeval (psumInHPoly R) (hsymmInPPoly R m) = hsymmInPoly R m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [hsymmInPPoly_zero, hsymmInPoly]
    | succ k =>
      have hk_ne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hmul : algebraMap ℚ R ((k + 1 : ℕ) : ℚ) •
            aeval (psumInHPoly R) (hsymmInPPoly R (k + 1)) =
          algebraMap ℚ R ((k + 1 : ℕ) : ℚ) • hsymmInPoly R (k + 1) := by
        have h1 := congrArg (aeval (psumInHPoly R)) (natCast_smul_hsymmInPPoly R k)
        simp only [map_mul, map_natCast, map_sum] at h1
        have hcast : ((k + 1 : ℕ) : MvPolynomial ℕ R) =
            algebraMap R (MvPolynomial ℕ R) (algebraMap ℚ R ((k + 1 : ℕ) : ℚ)) := by simp
        rw [hcast, ← Algebra.smul_def] at h1
        rw [h1, Fin.sum_univ_succ]
        have h0 : aeval (psumInHPoly R) (hsymmInPPoly R (0 : Fin (k + 1)).val) *
            aeval (psumInHPoly R)
              ((X (Nat.toPNat (k + 1 - (0 : Fin (k + 1)).val)
                (Nat.sub_pos_of_lt (0 : Fin (k + 1)).isLt))) : MvPolynomial ℕ+ R) =
            psumInHPolyNat R (k + 1) := by
          change aeval (psumInHPoly R) (hsymmInPPoly R 0) * _ = psumInHPolyNat R (k + 1)
          rw [hsymmInPPoly_zero, map_one, one_mul, aeval_X]
          simp [psumInHPoly, Nat.toPNat]
        have htail : (∑ i : Fin k, aeval (psumInHPoly R) (hsymmInPPoly R i.succ.val) *
            aeval (psumInHPoly R)
              ((X (Nat.toPNat (k + 1 - i.succ.val)
                (Nat.sub_pos_of_lt i.succ.isLt))) : MvPolynomial ℕ+ R)) =
            ∑ i : Fin k, hsymmInPoly R (i.val + 1) * psumInHPolyNat R (k - i.val) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [aeval_X]
          simp only [Fin.val_succ, ih (i.val + 1) (by omega), psumInHPoly, Nat.toPNat,
            Nat.add_sub_add_right, PNat.mk_coe]
        rw [h0, htail, psumInHPolyNat_succ, sub_add_cancel, hcast, ← Algebra.smul_def]
      have h2 := congrArg (algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ • ·) hmul
      rwa [smul_smul, smul_smul, ← map_mul, inv_mul_cancel₀ hk_ne, map_one, one_smul,
        one_smul] at h2

private lemma aeval_psumInHPolyNat_eq (m : ℕ) (hm : 0 < m) :
    aeval (fun r : ℕ ↦ hsymmInPPoly R (r + 1)) (psumInHPolyNat R m) =
      X (Nat.toPNat m hm) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => exact absurd rfl hm.ne'
    | succ k =>
      rw [psumInHPolyNat_succ]
      simp only [map_sub, map_mul, map_natCast, map_sum]
      have h1 : ∀ r : ℕ, aeval (fun r : ℕ ↦ hsymmInPPoly R (r + 1)) (hsymmInPoly R r) =
          hsymmInPPoly R r := fun r ↦ by
        cases r with
        | zero => simp [hsymmInPoly, hsymmInPPoly_zero]
        | succ r => simp [hsymmInPoly]
      simp_rw [h1]
      have h2 : ∀ i : Fin k,
          aeval (fun r : ℕ ↦ hsymmInPPoly R (r + 1)) (psumInHPolyNat R (k - i.val)) =
            X (Nat.toPNat (k - i.val) (Nat.sub_pos_of_lt i.isLt)) := fun i ↦
        ih (k - i.val) (by omega) (Nat.sub_pos_of_lt i.isLt)
      simp_rw [h2, natCast_smul_hsymmInPPoly]
      rw [Fin.sum_univ_succ]
      have h0 : hsymmInPPoly R (0 : Fin (k + 1)).val *
          (X (Nat.toPNat (k + 1 - (0 : Fin (k + 1)).val)
            (Nat.sub_pos_of_lt (0 : Fin (k + 1)).isLt)) : MvPolynomial ℕ+ R) =
          X (Nat.toPNat (k + 1) hm) := by
        change hsymmInPPoly R 0 * _ = _
        rw [hsymmInPPoly_zero, one_mul]
        rfl
      have htail : (∑ i : Fin k, hsymmInPPoly R i.succ.val *
            (X (Nat.toPNat (k + 1 - i.succ.val) (Nat.sub_pos_of_lt i.succ.isLt)) :
              MvPolynomial ℕ+ R)) =
          ∑ i : Fin k, hsymmInPPoly R (i.val + 1) *
            (X (Nat.toPNat (k - i.val) (Nat.sub_pos_of_lt i.isLt)) : MvPolynomial ℕ+ R) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Fin.val_succ, Nat.add_sub_add_right]
      rw [h0, htail, add_sub_cancel_right]

private lemma aeval_psumInHPoly_eq (n : ℕ+) :
    aeval (fun r : ℕ ↦ hsymmInPPoly R (r + 1)) (psumInHPoly R n) = X n := by
  rw [psumInHPoly, aeval_psumInHPolyNat_eq R (n : ℕ) n.pos]
  rfl

/-- Over a commutative $\mathbb{Q}$-algebra $R$, $\Phi_p : R[X_1, X_2, \dots] \to \Lambda_R$ is
bijective. -/
theorem psumAlgHom_bijective : Function.Bijective (psumAlgHom R) := by
  let f : MvPolynomial ℕ+ R →ₐ[R] MvPolynomial ℕ R := aeval (psumInHPoly R)
  let g : MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ+ R := aeval (fun r ↦ hsymmInPPoly R (r + 1))
  have hcomp : (hsymmAlgEquiv R).toAlgHom.comp f = psumAlgHom R := by
    refine MvPolynomial.algHom_ext fun n ↦ ?_
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, f, aeval_X, psumAlgHom_X]
    exact hsymmAlgEquiv_psumInHPoly R n
  have hfg : f.comp g = AlgHom.id R (MvPolynomial ℕ R) := MvPolynomial.algHom_ext fun r ↦ by
    simp only [AlgHom.comp_apply, AlgHom.id_apply, f, g, aeval_X]
    exact aeval_hsymmInPPoly_eq R (r + 1)
  have hgf : g.comp f = AlgHom.id R (MvPolynomial ℕ+ R) := MvPolynomial.algHom_ext fun n ↦ by
    simp only [AlgHom.comp_apply, AlgHom.id_apply, f, g, aeval_X]
    exact aeval_psumInHPoly_eq R n
  have hf_bij : Function.Bijective f := (AlgEquiv.ofAlgHom f g hfg hgf).bijective
  rw [← hcomp]
  exact (hsymmAlgEquiv R).bijective.comp hf_bij

/-- Over a commutative $\mathbb{Q}$-algebra $R$, $p_1, p_2, \dots$ are algebraically independent
over $R$. -/
theorem psumAlgHom_injective : Function.Injective (psumAlgHom R) := (psumAlgHom_bijective R).1

/-- Over a commutative $\mathbb{Q}$-algebra $R$, $p_1, p_2, \dots$ generate $\Lambda_R$ as an
$R$-algebra. -/
theorem psumAlgHom_surjective : Function.Surjective (psumAlgHom R) := (psumAlgHom_bijective R).2

/-- **Power-sum polynomial freedom**: over a commutative $\mathbb{Q}$-algebra $R$,
$\Phi_p : R[X_1, X_2, \dots] \xrightarrow{\sim} \Lambda_R$. -/
noncomputable def psumAlgEquiv : MvPolynomial ℕ+ R ≃ₐ[R] SymmetricFunction R :=
  AlgEquiv.ofBijective (psumAlgHom R) (psumAlgHom_bijective R)

@[simp, grind =] theorem psumAlgEquiv_apply (p : MvPolynomial ℕ+ R) :
    psumAlgEquiv R p = psumAlgHom R p := by
  rw [psumAlgEquiv, AlgEquiv.ofBijective_apply]

@[simp, grind =] theorem psumAlgEquiv_symm_of_stablePsum (n : ℕ+) :
    (psumAlgEquiv R).symm
      (DirectSum.of (fun m ↦ stableSymmetricSubmodule R m) (n : ℕ) (stablePsum R n.ne_zero) :
        SymmetricFunction R) = X n := by
  rw [AlgEquiv.symm_apply_eq, psumAlgEquiv_apply, psumAlgHom_X]

@[simp, grind =] theorem psumAlgEquiv_symm_of_stablePsumPart {n : ℕ} (μ : n.Partition) :
    (psumAlgEquiv R).symm (DirectSum.of _ n (stablePsumPart R μ)) =
      mvPartitionMonomial R μ := by
  rw [AlgEquiv.symm_apply_eq, psumAlgEquiv_apply, psumAlgHom_mvPartitionMonomial]

variable {R} in
/-- Algebra homomorphisms out of $\Lambda_R$ over a $\mathbb{Q}$-algebra are determined by their
values on $p_1, p_2, \dots$. -/
theorem algHom_ext_psum {A : Type*} [Semiring A] [Algebra R A]
    {f g : SymmetricFunction R →ₐ[R] A}
    (h : ∀ n : ℕ+,
      f (DirectSum.of (fun m ↦ stableSymmetricSubmodule R m) (n : ℕ) (stablePsum R n.ne_zero)) =
      g (DirectSum.of (fun m ↦ stableSymmetricSubmodule R m) (n : ℕ)
        (stablePsum R n.ne_zero))) : f = g :=
  AlgHom.ext fun x ↦ by
    obtain ⟨p, rfl⟩ := (psumAlgEquiv R).surjective x
    exact DFunLike.congr_fun (MvPolynomial.algHom_ext
      (f := f.comp (psumAlgEquiv R).toAlgHom) (g := g.comp (psumAlgEquiv R).toAlgHom)
      fun n ↦ by simpa using h n) p

/-- Over a commutative $\mathbb{Q}$-algebra $R$, the power sums $\{p_n\}_{n \in \mathbb{N}_+}$
are algebraically independent over $R$. -/
theorem algebraicIndependent_stablePsum :
    AlgebraicIndependent R fun n : ℕ+ ↦
      (DirectSum.of (fun m ↦ stableSymmetricSubmodule R m) (n : ℕ) (stablePsum R n.ne_zero) :
        SymmetricFunction R) := by
  rw [AlgebraicIndependent, ← psumAlgHom_def]
  exact psumAlgHom_injective R

/-- Over a commutative $\mathbb{Q}$-algebra $R$, the power sums $\{p_n\}_{n \in \mathbb{N}_+}$
generate $\Lambda_R$ as an $R$-algebra. -/
theorem adjoin_range_stablePsum :
    Algebra.adjoin R
      (Set.range fun n : ℕ+ ↦ (DirectSum.of (fun m ↦ stableSymmetricSubmodule R m)
        (n : ℕ) (stablePsum R n.ne_zero) : SymmetricFunction R)) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_aeval, eq_top_iff]
  intro y _
  obtain ⟨p, hp⟩ := psumAlgHom_surjective R y
  refine ⟨p, ?_⟩
  change aeval _ p = y
  rw [← psumAlgHom_def, hp]

end PsumAlgEquiv

section TriangularGenerators

variable {R : Type*} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
private lemma aeval_eq_of_vars_lt {S : Type*} [CommRing S] [Algebra R S]
    (p : MvPolynomial ℕ+ R) (n : ℕ+) (hp : ∀ k ∈ p.vars, k < n) (f g : ℕ+ → S)
    (hfg : ∀ k : ℕ+, k < n → f k = g k) : aeval f p = aeval g p := by
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  simp only [aeval_monomial]
  congr 1
  refine Finsupp.prod_congr fun k hk ↦ ?_
  have hkvar : k ∈ p.vars := (MvPolynomial.mem_vars_iff_mem_support k).mpr ⟨d, hd, hk⟩
  rw [hfg k (hp k hkvar)]

private noncomputable def triangularDecomp (x : ℕ+ → SymmetricFunction R) (n : ℕ+) :
    R × MvPolynomial ℕ+ R :=
  let c : R := (stablePsumBasis R (n : ℕ)).repr (x n n) (Nat.Partition.indiscrete (n : ℕ))
  let r : MvPolynomial ℕ+ R :=
    ∑ μ ∈ (Finset.univ : Finset (n : ℕ).Partition).erase (Nat.Partition.indiscrete (n : ℕ)),
      ((stablePsumBasis R (n : ℕ)).repr (x n n) μ) • mvPartitionMonomial R μ
  (c, r)

private lemma triangularDecomp_eq (x : ℕ+ → SymmetricFunction R)
    (hx_hom : ∀ n : ℕ+, x n = DirectSum.of _ (n : ℕ) (x n n)) (n : ℕ+) :
    (psumAlgEquiv R).symm (x n) =
      (triangularDecomp x n).1 • X n + (triangularDecomp x n).2 := by
  have hx_exp : x n = ∑ μ : (n : ℕ).Partition,
      ((stablePsumBasis R (n : ℕ)).repr (x n n) μ) •
        DirectSum.of _ (n : ℕ) (stablePsumPart R μ) := by
    conv_lhs => rw [hx_hom n, ← (stablePsumBasis R (n : ℕ)).sum_repr (x n n)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [stablePsumBasis_apply, DirectSum.of_smul]
  have hsymm := congrArg (psumAlgEquiv R).symm hx_exp
  rw [map_sum] at hsymm
  simp only [map_smul, psumAlgEquiv_symm_of_stablePsumPart] at hsymm
  rw [hsymm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Nat.Partition.indiscrete (n : ℕ)))]
  simp only [triangularDecomp, mvPartitionMonomial_indiscrete]

private lemma vars_triangularDecomp_lt (x : ℕ+ → SymmetricFunction R) (n : ℕ+) :
    ∀ k ∈ (triangularDecomp x n).2.vars, k < n := by
  intro k hk
  have hsub := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hk)
  obtain ⟨μ, hμ, hkμ⟩ := hsub
  have hne : μ ≠ Nat.Partition.indiscrete (n : ℕ) := (Finset.mem_erase.mp hμ).1
  rw [Algebra.smul_def] at hkμ
  have hmul := MvPolynomial.vars_mul _ _ hkμ
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.vars_C, Finset.empty_union] at hmul
  exact vars_mvPartitionMonomial_lt R hne k hmul

private noncomputable def triangularInvGen (x : ℕ+ → SymmetricFunction R)
    (hx_unit : ∀ n : ℕ+,
      IsUnit ((stablePsumBasis R (n : ℕ)).repr (x n n) (Nat.Partition.indiscrete (n : ℕ)))) :
    ℕ+ → MvPolynomial ℕ+ R
  | n =>
    ((hx_unit n).unit⁻¹ : Rˣ) •
      (X n - aeval (fun k : ℕ+ ↦ if k < n then triangularInvGen x hx_unit k else 0)
        (triangularDecomp x n).2)
termination_by n => (n : ℕ)

private lemma triangularInvGen_eq (x : ℕ+ → SymmetricFunction R)
    (hx_unit : ∀ n : ℕ+,
      IsUnit ((stablePsumBasis R (n : ℕ)).repr (x n n) (Nat.Partition.indiscrete (n : ℕ))))
    (n : ℕ+) :
    triangularInvGen x hx_unit n =
      (↑((hx_unit n).unit⁻¹) : R) •
        (X n - aeval (fun k : ℕ+ ↦ if k < n then triangularInvGen x hx_unit k else 0)
          (triangularDecomp x n).2) := by
  conv_lhs => rw [triangularInvGen]
  rfl

private lemma triangularGen_comp_aux (x : ℕ+ → SymmetricFunction R)
    (hx_hom : ∀ n : ℕ+, x n = DirectSum.of _ (n : ℕ) (x n n))
    (hx_unit : ∀ n : ℕ+,
      IsUnit ((stablePsumBasis R (n : ℕ)).repr (x n n) (Nat.Partition.indiscrete (n : ℕ)))) :
    let q : ℕ+ → MvPolynomial ℕ+ R := fun n ↦ (psumAlgEquiv R).symm (x n)
    let f : MvPolynomial ℕ+ R →ₐ[R] MvPolynomial ℕ+ R := aeval q
    let g : MvPolynomial ℕ+ R →ₐ[R] MvPolynomial ℕ+ R := aeval (triangularInvGen x hx_unit)
    f.comp g = AlgHom.id R (MvPolynomial ℕ+ R) ∧
      g.comp f = AlgHom.id R (MvPolynomial ℕ+ R) := by
  intro q f g
  constructor
  · refine MvPolynomial.algHom_ext fun n ↦ ?_
    have hnat : ∀ (m : ℕ) (n' : ℕ+), (n' : ℕ) = m → (f.comp g) (X n') = X n' := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro n' hn'
        change aeval q (aeval (triangularInvGen x hx_unit) (X n')) = X n'
        rw [aeval_X, triangularInvGen_eq, map_smul, map_sub, aeval_X]
        set r := (triangularDecomp x n').2
        have hvars : ∀ k ∈ r.vars, k < n' := vars_triangularDecomp_lt x n'
        have hcomp_aeval : (aeval q).comp
            (aeval (fun k : ℕ+ ↦ if k < n' then triangularInvGen x hx_unit k else 0)) =
            aeval (fun k : ℕ+ ↦
              aeval q (if k < n' then triangularInvGen x hx_unit k else 0)) :=
          MvPolynomial.algHom_ext fun k ↦ by simp
        have heval : aeval q (aeval (fun k : ℕ+ ↦
            if k < n' then triangularInvGen x hx_unit k else 0) r) = r := by
          change ((aeval q).comp (aeval _)) r = r
          rw [hcomp_aeval]
          have heta : aeval (X : ℕ+ → MvPolynomial ℕ+ R) r = r := MvPolynomial.aeval_X_left_apply r
          conv_rhs => rw [← heta]
          refine aeval_eq_of_vars_lt r n' hvars _ _ fun k hkn ↦ ?_
          rw [ite_eq_left hkn]
          simpa only [AlgHom.comp_apply, f, g, aeval_X] using ih (k : ℕ) (hn' ▸ hkn) k rfl
        rw [heval]
        have hq : q n' = (triangularDecomp x n').1 • X n' + r := triangularDecomp_eq x hx_hom n'
        rw [hq, add_sub_cancel_right, smul_smul]
        have hmul : (↑((hx_unit n').unit⁻¹) : R) * (triangularDecomp x n').1 = 1 := by
          change (↑((hx_unit n').unit⁻¹) : R) * ((hx_unit n').unit : R) = 1
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        rw [hmul, one_smul]
    exact hnat (n : ℕ) n rfl
  · refine MvPolynomial.algHom_ext fun n ↦ ?_
    change aeval (triangularInvGen x hx_unit) (aeval q (X n)) = X n
    rw [aeval_X]
    set r := (triangularDecomp x n).2
    have hq : q n = (triangularDecomp x n).1 • X n + r := triangularDecomp_eq x hx_hom n
    rw [hq, map_add, map_smul, aeval_X]
    have heval : aeval (triangularInvGen x hx_unit) r =
        aeval (fun k : ℕ+ ↦ if k < n then triangularInvGen x hx_unit k else 0) r :=
      aeval_eq_of_vars_lt r n (vars_triangularDecomp_lt x n) _ _ fun k hk ↦
        (ite_eq_left hk).symm
    rw [heval, triangularInvGen_eq, smul_smul]
    have hmul : (triangularDecomp x n).1 * (↑((hx_unit n).unit⁻¹) : R) = 1 := by
      change ((hx_unit n).unit : R) * (↑((hx_unit n).unit⁻¹) : R) = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hmul, one_smul, sub_add_cancel]

/-- **Triangular homogeneous generator equivalence**: over a commutative $\mathbb{Q}$-algebra $R$,
any sequence $(x_n)_{n \in \mathbb{N}_+}$ with each $x_n$ homogeneous of degree $n$ and unit
$p_{(n)}$-coefficient induces an $R$-algebra isomorphism
$R[X_1, X_2, \dots] \xrightarrow{\sim} \Lambda_R$ sending $X_n \mapsto x_n$. -/
noncomputable def triangularGenAlgEquiv (x : ℕ+ → SymmetricFunction R)
    (hx_hom : ∀ n : ℕ+, x n = DirectSum.of _ (n : ℕ) (x n n))
    (hx_unit : ∀ n : ℕ+,
      IsUnit ((stablePsumBasis R (n : ℕ)).repr (x n n) (Nat.Partition.indiscrete (n : ℕ)))) :
    MvPolynomial ℕ+ R ≃ₐ[R] SymmetricFunction R :=
  let h := triangularGen_comp_aux x hx_hom hx_unit
  (AlgEquiv.ofAlgHom (aeval fun n ↦ (psumAlgEquiv R).symm (x n))
    (aeval (triangularInvGen x hx_unit)) h.1 h.2).trans (psumAlgEquiv R)

@[simp, grind =] theorem triangularGenAlgEquiv_apply (x : ℕ+ → SymmetricFunction R)
    (hx_hom : ∀ n : ℕ+, x n = DirectSum.of _ (n : ℕ) (x n n))
    (hx_unit : ∀ n : ℕ+,
      IsUnit ((stablePsumBasis R (n : ℕ)).repr (x n n) (Nat.Partition.indiscrete (n : ℕ))))
    (p : MvPolynomial ℕ+ R) :
    triangularGenAlgEquiv x hx_hom hx_unit p = MvPolynomial.aeval x p := by
  rw [triangularGenAlgEquiv, AlgEquiv.trans_apply, AlgEquiv.ofAlgHom_apply]
  change (psumAlgEquiv R).toAlgHom (aeval (fun n ↦ (psumAlgEquiv R).symm (x n)) p) = _
  rw [← AlgHom.comp_apply]
  exact DFunLike.congr_fun (MvPolynomial.algHom_ext fun n ↦ by simp) p

/-- Any triangular homogeneous generator family is algebraically independent over $R$. -/
theorem algebraicIndependent_of_triangularGen (x : ℕ+ → SymmetricFunction R)
    (hx_hom : ∀ n : ℕ+, x n = DirectSum.of _ (n : ℕ) (x n n))
    (hx_unit : ∀ n : ℕ+,
      IsUnit ((stablePsumBasis R (n : ℕ)).repr (x n n) (Nat.Partition.indiscrete (n : ℕ)))) :
    AlgebraicIndependent R x := by
  have heq : (MvPolynomial.aeval x : MvPolynomial ℕ+ R →ₐ[R] SymmetricFunction R) =
      (triangularGenAlgEquiv x hx_hom hx_unit).toAlgHom :=
    AlgHom.ext fun p ↦ (triangularGenAlgEquiv_apply x hx_hom hx_unit p).symm
  rw [AlgebraicIndependent, heq]
  exact (triangularGenAlgEquiv x hx_hom hx_unit).injective

/-- Any triangular homogeneous generator family generates $\Lambda_R$ as an $R$-algebra. -/
theorem adjoin_range_of_triangularGen (x : ℕ+ → SymmetricFunction R)
    (hx_hom : ∀ n : ℕ+, x n = DirectSum.of _ (n : ℕ) (x n n))
    (hx_unit : ∀ n : ℕ+,
      IsUnit ((stablePsumBasis R (n : ℕ)).repr (x n n) (Nat.Partition.indiscrete (n : ℕ)))) :
    Algebra.adjoin R (Set.range x) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_aeval, eq_top_iff]
  intro y _
  obtain ⟨p, rfl⟩ := (triangularGenAlgEquiv x hx_hom hx_unit).surjective y
  exact ⟨p, (triangularGenAlgEquiv_apply x hx_hom hx_unit p).symm⟩

end TriangularGenerators

section Witnesses

/-- Sharpness over $\mathbb{Z}$: without inverting positive integers, the power sums
$\{p_n\}_{n \in \mathbb{N}_+}$ do not generate $\Lambda_{\mathbb{Z}}$; specifically
$h_2 \notin \mathbb{Z}[p_1, p_2, \dots]$. -/
theorem stableHsymm_two_notMem_adjoin_psum_int :
    (DirectSum.of _ 2 (stableHsymm ℤ 2) : SymmetricFunction ℤ) ∉
      Algebra.adjoin ℤ
        (Set.range fun n : ℕ+ ↦ (DirectSum.of _ (n : ℕ) (stablePsum ℤ n.ne_zero) :
          SymmetricFunction ℤ)) := by
  let φ₁ : SymmetricFunction ℤ →+* ZMod 2 :=
    (MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 2)) ![1, 1]).comp
      (specialization ℤ 2).toRingHom
  let φ₀ : SymmetricFunction ℤ →+* ZMod 2 :=
    (MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 2)) ![0, 0]).comp
      (specialization ℤ 2).toRingHom
  let S : Subalgebra ℤ (SymmetricFunction ℤ) :=
    { carrier := {x | φ₁ x = φ₀ x}
      mul_mem' := fun hx hy ↦ by simp only [Set.mem_ofPred_eq, map_mul] at hx hy ⊢; rw [hx, hy]
      add_mem' := fun hx hy ↦ by simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢; rw [hx, hy]
      algebraMap_mem' := fun r ↦ by
        simp only [Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one, map_zsmul, map_one] }
  have hadj : Algebra.adjoin ℤ
      (Set.range fun n : ℕ+ ↦ (DirectSum.of _ (n : ℕ) (stablePsum ℤ n.ne_zero) :
        SymmetricFunction ℤ)) ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨n, rfl⟩
    change MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 2)) ![1, 1] (specialization ℤ 2 _) =
      MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 2)) ![0, 0] (specialization ℤ 2 _)
    rw [specialization_of, coe_stableSymmetricProj_stablePsum, psum, map_sum, map_sum,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [map_pow, eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_pow, zero_pow n.ne_zero, add_zero]
    decide
  intro hmem
  have heq : φ₁ (DirectSum.of _ 2 (stableHsymm ℤ 2)) =
      φ₀ (DirectSum.of _ 2 (stableHsymm ℤ 2)) := hadj hmem
  have h1 : φ₁ (DirectSum.of _ 2 (stableHsymm ℤ 2)) = 1 := by
    simp only [φ₁, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      specialization_of, coe_stableSymmetricProj_stableHsymm, hsymm_eq_sum_piAntidiag, map_sum,
      map_prod, map_pow, eval₂Hom_X']
    have hanti : (piAntidiag (Finset.univ : Finset (Fin 2)) 2 : Finset (Fin 2 → ℕ)) =
        {![2, 0], ![1, 1], ![0, 2]} := by decide
    rw [hanti]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.prod_univ_two, Fin.isValue,
      Matrix.cons_val_zero, one_pow, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one,
      sum_const, mem_insert, Matrix.vecCons_inj, OfNat.ofNat_ne_one, zero_ne_one, and_true,
      and_self, mem_singleton, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, or_self,
      not_false_eq_true, card_insert_of_notMem, one_ne_zero, OfNat.one_ne_ofNat, card_singleton,
      nsmul_eq_mul, Nat.cast_ofNat]
    decide
  have h0 : φ₀ (DirectSum.of _ 2 (stableHsymm ℤ 2)) = 0 := by
    simp only [φ₀, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      specialization_of, coe_stableSymmetricProj_stableHsymm, hsymm_eq_sum_piAntidiag, map_sum,
      map_prod, map_pow, eval₂Hom_X']
    refine Finset.sum_eq_zero fun f hf ↦ ?_
    have hsum : f 0 + f 1 = 2 := by
      simpa [Fin.sum_univ_two] using (mem_piAntidiag.mp hf).1
    rw [Fin.prod_univ_two]
    rcases Nat.eq_zero_or_pos (f 0) with h00 | h0p
    · have h1p : f 1 ≠ 0 := by omega
      simp [h1p]
    · simp [h0p.ne']
  rw [h1, h0] at heq
  exact one_ne_zero heq

end Witnesses

end SymPowerSum
