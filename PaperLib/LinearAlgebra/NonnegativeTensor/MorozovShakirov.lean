module

public import PaperLib.LinearAlgebra.NonnegativeTensor.DifferentialTrace
import PaperLib.RingTheory.MvPolynomial.MacaulayResultant.FormalQuotient
import PaperLib.RingTheory.MvPolynomial.MacaulayResultant.PoissonFormula
import PaperLib.RingTheory.MvPolynomial.MacaulayResultant.ResidueTrace
import PaperLib.RingTheory.MvPowerSeries.AffineLagrangeInversion
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Rename
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.Data.Finset.NoncommProd
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Morozov–Shakirov Resultant Trace Formula and Shao–Qi–Hu Spectral Moment Identity

This module proves the Morozov–Shakirov differential trace formula for deformed Macaulay
resultants over any field `K` of characteristic `0` by induction on `n ≥ 1`, combining the
Poisson product formula, algebraic residue trace, affine-linear Lagrange inversion, and
block Schur-complement recursion on `genericLogDet`. As an immediate consequence, we obtain
the Shao–Qi–Hu spectral moment trace formula for complex hypermatrices over arbitrary finite
nonempty index types under standard Lean axioms.

## Main results

- `Hypermatrix.coeff_neg_logOf_deformResultant_eq_morozovShakirovTrace`: for `1 ≤ n`, `1 ≤ k`,
  `1 ≤ d`, and homogeneous degree-`k` forms `F : Fin n → MvPolynomial (Fin n) K`,
  `PowerSeries.coeff d (-PowerSeries.logOf (deformResultant hn hk F))` equals
  `(k : K) ^ n * morozovShakirovTrace k F d`.
- `Hypermatrix.spectralMoment_eq_shaoQiHuTraceSum_fin`: for `1 ≤ n`, `2 ≤ r`, `1 ≤ d`, and
  `A : Hypermatrix r (Fin n) ℂ`,
  `A.spectralMoment d = ((r - 1 : ℂ) ^ (n - 1)) * A.shaoQiHuTraceSum d`.
- `Hypermatrix.spectralMoment_eq_shaoQiHuTraceSum_proved`: the same identity for any finite
  nonempty index type `V`.

## References

* Lixiang Chen, Edwin R. van Dam, Changjiang Bu, *Spectra of power hypergraphs and signed graphs
  via parity-closed walks*, arXiv:2302.10496 (2023) (source licensed under CC BY 4.0).
-/

namespace Hypermatrix

public section

open scoped BigOperators Matrix PowerSeries

/-! ### Section 1: Combinatorial and Formal Power Series Helpers -/

private lemma map_pow_end {R₁ R₂ M N : Type*} [Semiring R₁] [Semiring R₂]
    [AddCommMonoid M] [AddCommMonoid N] [Module R₁ M] [Module R₂ N]
    (φ : M → N) (f : Module.End R₁ M) (g : Module.End R₂ N)
    (hfg : ∀ x, φ (f x) = g (φ x)) :
    ∀ (r : ℕ) (x : M), φ ((f ^ r) x) = (g ^ r) (φ x)
  | 0, _ => rfl
  | r + 1, x => by
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hfg,
      map_pow_end φ f g hfg r]

private lemma map_noncommProd_end {ι R₁ R₂ M N : Type*} [Semiring R₁] [Semiring R₂]
    [AddCommMonoid M] [AddCommMonoid N] [Module R₁ M] [Module R₂ N]
    (φ : M → N) (f : ι → Module.End R₁ M) (g : ι → Module.End R₂ N)
    (hfg : ∀ i x, φ (f i x) = g i (φ x))
    (s : Finset ι) (hf : (↑s : Set ι).Pairwise (Function.onFun Commute f))
    (hg : (↑s : Set ι).Pairwise (Function.onFun Commute g)) (x : M) :
    φ (s.noncommProd f hf x) = s.noncommProd g hg (φ x) := by
  classical
  induction s using Finset.induction generalizing x with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a f hf ha,
      Finset.noncommProd_insert_of_notMem s a g hg ha,
      mul_apply_eq_comp, mul_apply_eq_comp, hfg, ih]

private lemma noncommProd_fin_succ {M : Type*} [Monoid M] {m : ℕ}
    (f : Fin (m + 1) → M)
    (hf : (↑(Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))).Pairwise
      (Function.onFun Commute f))
    (hf' : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).Pairwise
      (Function.onFun Commute fun i : Fin m ↦ f i.castSucc)) :
    Finset.univ.noncommProd f hf =
      Finset.univ.noncommProd (fun i : Fin m ↦ f i.castSucc) hf' * f (Fin.last m) := by
  have huniv : (Finset.univ : Finset (Fin (m + 1))) =
      insert (Fin.last m) (Finset.univ.map Fin.castSuccEmb) := by
    ext j; refine Fin.lastCases (by simp) (fun i ↦ by simp) j
  have hnot : Fin.last m ∉ Finset.univ.map (Fin.castSuccEmb : Fin m ↪ Fin (m + 1)) := by simp
  have h1 : (↑(insert (Fin.last m) (Finset.univ.map Fin.castSuccEmb)) : Set (Fin (m + 1))).Pairwise
      (Function.onFun Commute f) := huniv ▸ hf
  calc Finset.univ.noncommProd f hf
      = (insert (Fin.last m) (Finset.univ.map Fin.castSuccEmb)).noncommProd f h1 :=
        Finset.noncommProd_congr huniv (fun _ _ ↦ rfl) hf
    _ = f (Fin.last m) * (Finset.univ.map Fin.castSuccEmb).noncommProd f _ :=
        Finset.noncommProd_insert_of_notMem _ _ _ h1 hnot
    _ = (Finset.univ.map Fin.castSuccEmb).noncommProd f _ * f (Fin.last m) :=
        (Finset.noncommProd_commute _ _ _ _ fun j hj ↦
          hf (Finset.mem_univ _) (Finset.mem_univ _) (by
            rcases Finset.mem_map.mp hj with ⟨i, _, rfl⟩
            exact (Fin.castSucc_ne_last i).symm)).eq
    _ = Finset.univ.noncommProd (fun i : Fin m ↦ f i.castSucc) hf' * f (Fin.last m) := by
        rw [Finset.noncommProd_map]; rfl

private lemma eval_zero_smul {σ K : Type*} [CommSemiring K] (c : K) (p : MvPolynomial σ K) :
    MvPolynomial.eval (0 : σ → K) (c • p) = c * MvPolynomial.eval (0 : σ → K) p := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

private lemma sum_antidiagonalTuple_succ {α : Type*} [AddCommMonoid α]
    (m d : ℕ) (f : (Fin (m + 1) → ℕ) → α) :
    ∑ μ ∈ Finset.Nat.antidiagonalTuple (m + 1) d, f μ =
      ∑ ν ∈ Finset.Nat.antidiagonalTuple m d, f (Fin.snoc (α := fun _ ↦ ℕ) ν 0) +
        ∑ N ∈ Finset.Icc 1 d, ∑ ν ∈ Finset.Nat.antidiagonalTuple m (d - N),
          f (Fin.snoc (α := fun _ ↦ ℕ) ν N) := by
  have hsplit : ∑ μ ∈ Finset.Nat.antidiagonalTuple (m + 1) d, f μ =
      ∑ N ∈ Finset.range (d + 1), ∑ ν ∈ Finset.Nat.antidiagonalTuple m (d - N),
        f (Fin.snoc (α := fun _ ↦ ℕ) ν N) := by
    rw [Finset.sum_sigma' (Finset.range (d + 1)) (fun N ↦ Finset.Nat.antidiagonalTuple m (d - N))
      (fun N ν ↦ f (Fin.snoc (α := fun _ ↦ ℕ) ν N))]
    refine Finset.sum_nbij (fun μ ↦ ⟨μ (Fin.last m), Fin.init μ⟩)
      (fun μ hμ ↦ ?_) (fun μ₁ _ μ₂ _ h ↦ ?_) (fun p hp ↦ ?_) (fun μ _ ↦ ?_)
    · rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_castSucc] at hμ
      rw [Finset.mem_sigma, Finset.mem_range, Finset.Nat.mem_antidiagonalTuple]
      dsimp only
      refine ⟨by omega, ?_⟩; simp only [Fin.init_def]; omega
    · have h1 : μ₁ (Fin.last m) = μ₂ (Fin.last m) := congrArg Sigma.fst h
      have h2 : Fin.init μ₁ = Fin.init μ₂ := eq_of_heq (Sigma.ext_iff.mp h).2
      ext j; refine Fin.lastCases h1 (fun i ↦ congrFun h2 i) j
    · rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range,
        Finset.Nat.mem_antidiagonalTuple] at hp
      refine ⟨Fin.snoc (α := fun _ ↦ ℕ) p.2 p.1, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]; omega
      · refine Sigma.ext (by simp) (heq_of_eq ?_); ext i; simp [Fin.init_def]
    · congr 1; ext j; refine Fin.lastCases (by simp) (fun i ↦ by simp [Fin.init_def]) j
  rw [hsplit, Finset.sum_range_succ', Nat.sub_zero, add_comm]
  refine congrArg (_ + ·) ?_
  refine Finset.sum_nbij (· + 1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by dsimp only at h; omega)
    (fun N hN ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
  · rw [Finset.mem_coe, Finset.mem_Icc] at hN
    exact ⟨N - 1, by rw [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩

private noncomputable def snocExp {m : ℕ} (α' : Fin m →₀ ℕ) (r : ℕ) : Fin (m + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.snoc (α := fun _ ↦ ℕ) (fun i ↦ α' i) r)

private lemma snocExp_castSucc {m : ℕ} (α' : Fin m →₀ ℕ) (r : ℕ) (i : Fin m) :
    snocExp α' r i.castSucc = α' i := by simp [snocExp]

private lemma snocExp_last {m : ℕ} (α' : Fin m →₀ ℕ) (r : ℕ) :
    snocExp α' r (Fin.last m) = r := by simp [snocExp]

private lemma snocExp_add {m : ℕ} (a b : Fin m →₀ ℕ) (r s : ℕ) :
    snocExp (a + b) (r + s) = snocExp a r + snocExp b s := by
  ext j; refine Fin.lastCases (by simp [snocExp]) (fun i ↦ by simp [snocExp]) j

private lemma snocExp_single_last {m : ℕ} (α' : Fin m →₀ ℕ) (r : ℕ) :
    snocExp α' (r + 1) = snocExp α' r + Finsupp.single (Fin.last m) 1 := by
  ext j; refine Fin.lastCases (by simp [snocExp]) (fun i ↦ by simp [snocExp]) j

private noncomputable def liftVar {m : ℕ} {R : Type*} [CommRing R] :
    MvPowerSeries (Fin m) R →+* MvPowerSeries (Fin (m + 1)) R :=
  (MvPowerSeries.rename (R := R) (Fin.castSucc : Fin m → Fin (m + 1))).toRingHom

private lemma liftVar_X {m : ℕ} {R : Type*} [CommRing R] (i : Fin m) :
    liftVar (MvPowerSeries.X i : MvPowerSeries (Fin m) R) = MvPowerSeries.X i.castSucc := by
  simp [liftVar]

private lemma liftVar_C {m : ℕ} {R : Type*} [CommRing R] (r : R) :
    liftVar (MvPowerSeries.C (σ := Fin m) r) = MvPowerSeries.C r := by
  simp [liftVar]

private lemma coeff_liftVar_snoc {m : ℕ} {R : Type*} [CommRing R]
    (f : MvPowerSeries (Fin m) R) (α' : Fin m →₀ ℕ) (r : ℕ) :
    MvPowerSeries.coeff (snocExp α' r) (liftVar f) =
      if r = 0 then MvPowerSeries.coeff α' f else 0 := by
  by_cases hr : r = 0
  · subst hr
    have hmap : snocExp α' 0 = α'.mapDomain Fin.castSucc := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [snocExp_last, Finsupp.mapDomain_of_notMem_range]
        rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi
      · rw [snocExp_castSucc, Finsupp.mapDomain_apply' Set.univ α' (Set.subset_univ _)
          (Fin.castSucc_injective m).injOn (Set.mem_univ i)]
    simp only [↓reduceIte]
    rw [hmap, liftVar, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.coeff_rename]
    have hfin : (Filter.TendstoCofinite.finite_preimage_singleton
        (Finsupp.mapDomain (Fin.castSucc : Fin m → Fin (m + 1)))
        (α'.mapDomain Fin.castSucc)).toFinset = {α'} := by
      ext u
      simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
        Finset.mem_singleton]
      exact ⟨fun hu ↦ Finsupp.mapDomain_injective (Fin.castSucc_injective m) hu,
        fun hu ↦ hu ▸ rfl⟩
    rw [hfin, Finset.sum_singleton]
  · simp only [hr, ↓reduceIte]
    rw [liftVar, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    refine MvPowerSeries.coeff_rename_eq_zero_of_apply_ne_zero Fin.castSuccEmb f
      (j := Fin.last m) ?_ ?_
    · rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi
    · simpa [snocExp_last] using hr

private lemma coeff_liftVar_eq_zero_of_last_ne {m : ℕ} {R : Type*} [CommRing R]
    (f : MvPowerSeries (Fin m) R) {α : Fin (m + 1) →₀ ℕ} (hα : α (Fin.last m) ≠ 0) :
    MvPowerSeries.coeff α (liftVar f) = 0 := by
  have h1 : α = snocExp (Finsupp.equivFunOnFinite.symm fun i ↦ α i.castSucc) (α (Fin.last m)) := by
    ext j; refine Fin.lastCases (by simp [snocExp]) (fun i ↦ by simp [snocExp]) j
  rw [h1, coeff_liftVar_snoc]; simp [hα]

private lemma pderiv_last_liftVar {m : ℕ} {R : Type*} [CommRing R]
    (f : MvPowerSeries (Fin m) R) :
    MvPowerSeries.pderiv (Fin.last m) (liftVar f) = 0 := by
  ext α
  rw [MvPowerSeries.coeff_pderiv, map_zero]
  have hne : ((α + Finsupp.single (Fin.last m) 1 : Fin (m + 1) →₀ ℕ)) (Fin.last m) ≠ 0 := by simp
  rw [coeff_liftVar_eq_zero_of_last_ne f hne, zero_mul]

private noncomputable def sliceLast {m : ℕ} {R : Type*} [CommRing R]
    (r : ℕ) (g : MvPowerSeries (Fin (m + 1)) R) : MvPowerSeries (Fin m) R :=
  fun α' ↦ MvPowerSeries.coeff (snocExp α' r) g

private lemma coeff_sliceLast {m : ℕ} {R : Type*} [CommRing R]
    (r : ℕ) (g : MvPowerSeries (Fin (m + 1)) R) (α' : Fin m →₀ ℕ) :
    MvPowerSeries.coeff α' (sliceLast r g) = MvPowerSeries.coeff (snocExp α' r) g := rfl

private lemma sliceLast_sub {m : ℕ} {R : Type*} [CommRing R]
    (r : ℕ) (g₁ g₂ : MvPowerSeries (Fin (m + 1)) R) :
    sliceLast r (g₁ - g₂) = sliceLast r g₁ - sliceLast r g₂ := by
  ext α'; simp [coeff_sliceLast]

private lemma sliceLast_liftVar_mul {m : ℕ} {R : Type*} [CommRing R]
    (r : ℕ) (ψ₀ : MvPowerSeries (Fin m) R) (g : MvPowerSeries (Fin (m + 1)) R) :
    sliceLast r (liftVar ψ₀ * g) = ψ₀ * sliceLast r g := by
  ext α'
  rw [coeff_sliceLast, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  let S := Finset.antidiagonal (snocExp α' r)
  have hsub : ∑ p ∈ S, MvPowerSeries.coeff p.1 (liftVar ψ₀) * MvPowerSeries.coeff p.2 g =
      ∑ p ∈ S.filter (fun p ↦ p.1 (Fin.last m) = 0),
        MvPowerSeries.coeff p.1 (liftVar ψ₀) * MvPowerSeries.coeff p.2 g := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with hp
    · rfl
    · rw [coeff_liftVar_eq_zero_of_last_ne ψ₀ hp, zero_mul]
  rw [hsub]
  refine Finset.sum_nbij (fun p ↦ (Finsupp.equivFunOnFinite.symm fun i ↦ p.1 i.castSucc,
      Finsupp.equivFunOnFinite.symm fun i ↦ p.2 i.castSucc))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
    rw [Finset.mem_antidiagonal]; ext i
    simpa [snocExp_castSucc] using DFunLike.congr_fun hp.1 i.castSucc
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hp₁ hp₂
    have hlast1 : p₁.2 (Fin.last m) = r := by
      simpa [hp₁.2, snocExp_last] using DFunLike.congr_fun hp₁.1 (Fin.last m)
    have hlast2 : p₂.2 (Fin.last m) = r := by
      simpa [hp₂.2, snocExp_last] using DFunLike.congr_fun hp₂.1 (Fin.last m)
    refine Prod.ext (Finsupp.ext fun j ↦ ?_) (Finsupp.ext fun j ↦ ?_)
    · refine Fin.lastCases (by rw [hp₁.2, hp₂.2])
        (fun i ↦ by simpa using DFunLike.congr_fun (congrArg Prod.fst h) i) j
    · refine Fin.lastCases (by rw [hlast1, hlast2])
        (fun i ↦ by simpa using DFunLike.congr_fun (congrArg Prod.snd h) i) j
  · rw [Finset.mem_coe, Finset.mem_antidiagonal] at hq
    refine ⟨(snocExp q.1 0, snocExp q.2 r), ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal]
      exact ⟨by rw [← snocExp_add, hq, zero_add], snocExp_last q.1 0⟩
    · ext i <;> simp [snocExp_castSucc]
  · rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
    have hp1 : p.1 = snocExp (Finsupp.equivFunOnFinite.symm fun i ↦ p.1 i.castSucc) 0 := by
      ext j
      refine Fin.lastCases (by simp [snocExp_last, hp.2]) (fun i ↦ by simp [snocExp_castSucc]) j
    have hp2 : p.2 = snocExp (Finsupp.equivFunOnFinite.symm fun i ↦ p.2 i.castSucc) r := by
      have hlast : p.2 (Fin.last m) = r := by
        simpa [hp.2, snocExp_last] using DFunLike.congr_fun hp.1 (Fin.last m)
      ext j
      refine Fin.lastCases (by simp [snocExp_last, hlast]) (fun i ↦ by simp [snocExp_castSucc]) j
    conv_lhs => rw [hp1, hp2]
    rw [coeff_liftVar_snoc, coeff_sliceLast]; simp

private lemma sliceLast_X_last_mul_zero {m : ℕ} {R : Type*} [CommRing R]
    (g : MvPowerSeries (Fin (m + 1)) R) :
    sliceLast 0 (MvPowerSeries.X (Fin.last m) * g) = 0 := by
  ext α'
  rw [coeff_sliceLast, map_zero, MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
  split_ifs with hle
  · have := hle (Fin.last m); simp [snocExp_last] at this
  · rfl

private lemma sliceLast_X_last_mul_succ {m : ℕ} {R : Type*} [CommRing R]
    (r : ℕ) (g : MvPowerSeries (Fin (m + 1)) R) :
    sliceLast (r + 1) (MvPowerSeries.X (Fin.last m) * g) = sliceLast r g := by
  ext α'
  rw [coeff_sliceLast, coeff_sliceLast, MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul, one_mul]
  have hle : Finsupp.single (Fin.last m) 1 ≤ snocExp α' (r + 1) := fun j ↦
    Fin.lastCases (by simp [snocExp_last]) (fun i ↦ by simp) j
  simp only [hle, ↓reduceIte]
  congr 1; rw [snocExp_single_last, add_tsub_cancel_right]

private lemma sliceLast_pderiv_last {m : ℕ} {R : Type*} [CommRing R]
    (r : ℕ) (g : MvPowerSeries (Fin (m + 1)) R) :
    sliceLast r (MvPowerSeries.pderiv (Fin.last m) g) =
      ((r + 1 : ℕ) : R) • sliceLast (r + 1) g := by
  ext α'
  rw [coeff_sliceLast, MvPowerSeries.coeff_pderiv, map_smul, coeff_sliceLast,
    ← snocExp_single_last, smul_eq_mul, mul_comm, snocExp_last]
  push_cast; rfl

private lemma sliceLast_neg_formalLog_one_sub_X_last_mul
    {K : Type*} [Field K] [CharZero K] {m : ℕ} {R : Type*} [CommRing R] [Algebra K R] [Algebra ℚ R]
    (ψ₀ : MvPowerSeries (Fin m) R) :
    ∀ {M : ℕ}, 1 ≤ M →
      sliceLast M (-MvPowerSeries.formalLog (1 - MvPowerSeries.X (Fin.last m) * liftVar ψ₀)) =
        ((M : K)⁻¹) • ψ₀ ^ M := by
  let u : MvPowerSeries (Fin (m + 1)) R := 1 - MvPowerSeries.X (Fin.last m) * liftVar ψ₀
  have hu1 : MvPowerSeries.constantCoeff u = 1 := by simp [u]
  have hpdu : MvPowerSeries.pderiv (Fin.last m) u = -liftVar ψ₀ := by
    simp only [u, map_sub, MvPowerSeries.pderiv_one, Derivation.leibniz,
      MvPowerSeries.pderiv_X_self, pderiv_last_liftVar, smul_eq_mul, mul_zero, mul_one,
      zero_add, zero_sub]
  have hode : u * MvPowerSeries.pderiv (Fin.last m) (-MvPowerSeries.formalLog u) =
      liftVar ψ₀ := by
    rw [map_neg, mul_neg, MvPowerSeries.mul_pderiv_formalLog hu1, hpdu, neg_neg]
  have hrec : ∀ r : ℕ, ((r + 1 : ℕ) : R) • sliceLast (r + 1) (-MvPowerSeries.formalLog u) =
      ψ₀ ^ (r + 1) := by
    intro r; induction r with
    | zero =>
      have h0 := congrArg (sliceLast 0) hode
      rw [show u * MvPowerSeries.pderiv (Fin.last m) (-MvPowerSeries.formalLog u) =
            MvPowerSeries.pderiv (Fin.last m) (-MvPowerSeries.formalLog u) -
              MvPowerSeries.X (Fin.last m) *
                (liftVar ψ₀ * MvPowerSeries.pderiv (Fin.last m) (-MvPowerSeries.formalLog u))
          by simp only [u]; ring,
        sliceLast_sub, sliceLast_pderiv_last, sliceLast_X_last_mul_zero, sub_zero] at h0
      have hψ : sliceLast 0 (liftVar ψ₀) = ψ₀ := by
        ext α'; rw [coeff_sliceLast, coeff_liftVar_snoc]; simp
      rw [hψ] at h0; simpa using h0
    | succ r ih =>
      have hr := congrArg (sliceLast (r + 1)) hode
      rw [show u * MvPowerSeries.pderiv (Fin.last m) (-MvPowerSeries.formalLog u) =
            MvPowerSeries.pderiv (Fin.last m) (-MvPowerSeries.formalLog u) -
              MvPowerSeries.X (Fin.last m) *
                (liftVar ψ₀ * MvPowerSeries.pderiv (Fin.last m) (-MvPowerSeries.formalLog u))
          by simp only [u]; ring,
        sliceLast_sub, sliceLast_pderiv_last, sliceLast_X_last_mul_succ,
        sliceLast_liftVar_mul, sliceLast_pderiv_last] at hr
      have hψ0 : sliceLast (r + 1) (liftVar ψ₀) = 0 := by
        ext α'; rw [coeff_sliceLast, coeff_liftVar_snoc]; simp
      rw [hψ0, ih, sub_eq_zero] at hr
      rw [hr, ← pow_succ']
  intro M hM
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hM
  have hr := hrec r
  have hcast : (((r + 1 : ℕ) : R)) • sliceLast (r + 1) (-MvPowerSeries.formalLog u) =
      ((r + 1 : ℕ) : K) • sliceLast (r + 1) (-MvPowerSeries.formalLog u) := by
    ext α'; simp only [Algebra.smul_def, map_natCast]
  rw [hcast] at hr
  have hne : ((r + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  calc sliceLast (r + 1) (-MvPowerSeries.formalLog u)
      = ((r + 1 : ℕ) : K)⁻¹ •
          (((r + 1 : ℕ) : K) • sliceLast (r + 1) (-MvPowerSeries.formalLog u)) := by
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    _ = ((r + 1 : ℕ) : K)⁻¹ • ψ₀ ^ (r + 1) := by rw [hr]

/-! ### Section 2: Matrix Embeddings, Schur Complement, and `genericLogDet` Splitting -/

private noncomputable def ιSq {m : ℕ} {K : Type*} [CommSemiring K] :
    MvPolynomial (Fin m × Fin m) K →ₐ[K] MvPolynomial (Fin (m + 1) × Fin (m + 1)) K :=
  MvPolynomial.rename fun p ↦ (p.1.castSucc, p.2.castSucc)

private noncomputable def ιTop {m : ℕ} {K : Type*} [CommSemiring K] :
    MvPolynomial (Fin m × Fin (m + 1)) K →ₐ[K] MvPolynomial (Fin (m + 1) × Fin (m + 1)) K :=
  MvPolynomial.rename fun p ↦ (p.1.castSucc, p.2)

private lemma mvPowerSeries_X_pow {σ R : Type*} [CommSemiring R] (i : σ) :
    ∀ n : ℕ, (MvPowerSeries.X i : MvPowerSeries σ R) ^ n =
      MvPowerSeries.monomial (Finsupp.single i n) 1
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, mvPowerSeries_X_pow i n, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial,
      one_mul, ← Finsupp.single_add]

private lemma constantCoeff_one_sub_genericRowMat_det {n : ℕ} {K : Type*} [CommRing K] :
    MvPowerSeries.constantCoeff (1 - genericRowMat n K).det = 1 := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  have h1 : (1 - genericRowMat n K).map MvPowerSeries.constantCoeff = 1 := by
    ext i j; by_cases hij : i = j <;> simp [genericRowMat_def, Matrix.one_apply, hij]
  rw [h1, Matrix.det_one]

private lemma coeff_genericLogDet_snoc_zero {m : ℕ} {K : Type*} [Field K] [CharZero K]
    (γ : Fin m →₀ ℕ) :
    MvPowerSeries.coeff (snocExp γ 0) (genericLogDet (m + 1) K) =
      ιSq (MvPowerSeries.coeff γ (genericLogDet m K)) := by
  let R := MvPolynomial (Fin (m + 1) × Fin (m + 1)) K
  let b : Fin (m + 1) → MvPowerSeries (Fin m) R := Fin.lastCases 0 MvPowerSeries.X
  have hb0 : ∀ j, MvPowerSeries.constantCoeff (b j) = 0 := fun j ↦
    Fin.lastCases (by simp [b]) (fun i ↦ by simp [b]) j
  have hb : MvPowerSeries.HasSubst b := MvPowerSeries.hasSubst_of_constantCoeff_zero hb0
  have hcast : ∀ i : Fin m, Fin.castAdd 1 i = i.castSucc := fun _ ↦ rfl
  have hlast_fin : Fin.natAdd m (0 : Fin 1) = Fin.last m := Fin.ext (by simp)
  have hcoeff_subst : ∀ f : MvPowerSeries (Fin (m + 1)) R,
      MvPowerSeries.coeff γ (MvPowerSeries.subst b f) = MvPowerSeries.coeff (snocExp γ 0) f := by
    intro f
    rw [MvPowerSeries.coeff_subst hb]
    have hprod : ∀ d : Fin (m + 1) →₀ ℕ,
        MvPowerSeries.coeff γ (d.prod fun j k ↦ b j ^ k) = if d = snocExp γ 0 then 1 else 0 := by
      intro d
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_castSucc]
      simp only [b, Fin.lastCases_castSucc, Fin.lastCases_last]
      by_cases hlast : d (Fin.last m) = 0
      · rw [hlast, pow_zero, mul_one]
        have hX : (∏ i : Fin m, (MvPowerSeries.X i : MvPowerSeries (Fin m) R) ^ d i.castSucc) =
            MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ d i.castSucc) 1 := by
          have : ∀ s : Finset (Fin m),
              (∏ i ∈ s, (MvPowerSeries.X i : MvPowerSeries (Fin m) R) ^ d i.castSucc) =
                MvPowerSeries.monomial (∑ i ∈ s, Finsupp.single i (d i.castSucc)) 1 := by
            intro s; induction s using Finset.induction with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, mvPowerSeries_X_pow,
                MvPowerSeries.monomial_mul_monomial, one_mul]
          rw [this Finset.univ]
          have hsum : ∀ (s : Finset (Fin m)) (j : Fin m),
              (∑ i ∈ s, Finsupp.single i (d i.castSucc)) j =
                if j ∈ s then d j.castSucc else 0 := fun s j ↦ by
            induction s using Finset.induction with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, add_apply, ih, Finsupp.single_apply]
              by_cases hja : j = a
              · subst hja; simp [ha]
              · simp [hja]
          exact congrArg (fun e ↦ MvPowerSeries.monomial e (1 : R))
            (Finsupp.ext fun j ↦ by rw [hsum]; simp)
        rw [hX, MvPowerSeries.coeff_monomial]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; apply h2; ext j
          refine Fin.lastCases (by simp [hlast, snocExp_last]) (fun i ↦ ?_) j
          simpa [snocExp_castSucc] using (DFunLike.congr_fun h1 i).symm
        · exfalso; apply h1; ext i; rw [h2]; simp [snocExp_castSucc]
        · rfl
      · rw [zero_pow hlast, mul_zero, map_zero]
        split_ifs with hd
        · exfalso; exact hlast (by rw [hd, snocExp_last])
        · rfl
    simp_rw [hprod, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [finsum_eq_single _ (snocExp γ 0) (fun d hd ↦ by simp [hd])]; simp
  have hdet : MvPowerSeries.subst b (1 - genericRowMat (m + 1) K).det =
      MvPowerSeries.map ιSq.toRingHom (1 - genericRowMat m K).det := by
    let φ : MvPowerSeries (Fin (m + 1)) R →+* MvPowerSeries (Fin m) R :=
      (MvPowerSeries.substAlgHom hb).toRingHom
    have hφ_eq : ∀ g, MvPowerSeries.subst b g = φ g := fun g ↦
      (congrFun (MvPowerSeries.coe_substAlgHom hb) g).symm
    have hφX : ∀ j : Fin (m + 1), φ (MvPowerSeries.X j) = b j := fun j ↦ by
      rw [← hφ_eq, MvPowerSeries.subst_X hb]
    have hφC : ∀ r : R, φ (MvPowerSeries.C r) = MvPowerSeries.C r := fun r ↦
      (MvPowerSeries.substAlgHom hb).commutes r
    rw [hφ_eq, RingHom.map_det, RingHom.mapMatrix_apply,
      ← Matrix.det_submatrix_equiv_self finSumFinEquiv]
    have hblk : ((1 - genericRowMat (m + 1) K).map φ).submatrix finSumFinEquiv finSumFinEquiv =
        Matrix.fromBlocks
          ((1 - genericRowMat m K).map (MvPowerSeries.map ιSq.toRingHom))
          (Matrix.of fun i _ ↦ -MvPowerSeries.X i *
            MvPowerSeries.C (MvPolynomial.X (i.castSucc, Fin.last m)))
          0 1 := by
      refine Matrix.ext fun i j ↦ ?_
      rcases i with i | i <;> rcases j with j | j
      · by_cases hij : i = j
        · subst hij
          simp [hφX, hφC, b, genericRowMat_def, ιSq, hcast]
        · simp [hφX, hφC, b, genericRowMat_def, ιSq, hij, hcast]
      · rw [Fin.eq_zero j]
        simp [hφX, hφC, b, genericRowMat_def, hcast, hlast_fin, Fin.castSucc_ne_last]
      · rw [Fin.eq_zero i]
        simp [hφX, hφC, b, genericRowMat_def, hcast, hlast_fin, (Fin.castSucc_ne_last j).symm]
      · rw [Fin.eq_zero i, Fin.eq_zero j]
        simp [hφX, hφC, b, genericRowMat_def, hlast_fin]
    rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hsubst_log : MvPowerSeries.subst b (genericLogDet (m + 1) K) =
      MvPowerSeries.map ιSq.toRingHom (genericLogDet m K) := by
    have hu1 : IsNilpotent (MvPowerSeries.constantCoeff
        ((1 - genericRowMat (m + 1) K).det - 1)) := by
      rw [map_sub, map_one, constantCoeff_one_sub_genericRowMat_det,
        sub_self]; exact IsNilpotent.zero
    have hu2 : IsNilpotent (MvPowerSeries.constantCoeff
        ((1 - genericRowMat m K).det - 1)) := by
      rw [map_sub, map_one, constantCoeff_one_sub_genericRowMat_det,
        sub_self]; exact IsNilpotent.zero
    have hneg : ∀ g : MvPowerSeries (Fin (m + 1)) R,
        MvPowerSeries.subst b (-g) = -MvPowerSeries.subst b g := fun g ↦ by
      rw [← MvPowerSeries.coe_substAlgHom hb, map_neg]
    rw [genericLogDet_def, genericLogDet_def, hneg,
      MvPowerSeries.subst_formalLog hb hu1, hdet, map_neg, MvPowerSeries.map_formalLog hu2]
  rw [← hcoeff_subst, hsubst_log, MvPowerSeries.coeff_map]; rfl

private noncomputable def topU (m : ℕ) (K : Type*) [CommSemiring K] :
    Matrix (Fin m) (Fin m) (MvPowerSeries (Fin m) (MvPolynomial (Fin m × Fin (m + 1)) K)) :=
  Matrix.of fun i j ↦ MvPowerSeries.X i * MvPowerSeries.C (MvPolynomial.X (i, j.castSucc))

private noncomputable def topV (m : ℕ) (K : Type*) [CommSemiring K] :
    Fin m → MvPowerSeries (Fin m) (MvPolynomial (Fin m × Fin (m + 1)) K) :=
  fun i ↦ MvPowerSeries.X i * MvPowerSeries.C (MvPolynomial.X (i, Fin.last m))

private noncomputable def topY (m : ℕ) (K : Type*) [CommRing K] :
    Fin m → MvPowerSeries (Fin m) (MvPolynomial (Fin m × Fin (m + 1)) K) :=
  (1 - topU m K)⁻¹ *ᵥ topV m K

private noncomputable def schurLinForm (m : ℕ) (K : Type*) [CommRing K] :
    MvPowerSeries (Fin m) (MvPolynomial (Fin (m + 1) × Fin (m + 1)) K) :=
  ∑ l : Fin (m + 1),
    MvPowerSeries.C (MvPolynomial.X (Fin.last m, l)) *
      Fin.snoc (α := fun _ ↦ MvPowerSeries (Fin m) (MvPolynomial (Fin (m + 1) × Fin (m + 1)) K))
        (fun j ↦ MvPowerSeries.map ιTop.toRingHom (topY m K j)) 1 l

private lemma coeff_genericLogDet_snoc_pos {m : ℕ} {K : Type*} [Field K] [CharZero K]
    (α' : Fin m →₀ ℕ) {M : ℕ} (hM : 1 ≤ M) :
    MvPowerSeries.coeff (snocExp α' M) (genericLogDet (m + 1) K) =
      ((M : K)⁻¹) • MvPowerSeries.coeff α' ((schurLinForm m K) ^ M) := by
  let R_top := MvPolynomial (Fin m × Fin (m + 1)) K
  let R_sq := MvPolynomial (Fin (m + 1) × Fin (m + 1)) K
  let S_sq := MvPowerSeries (Fin (m + 1)) R_sq
  let φ : MvPowerSeries (Fin m) R_top →+* S_sq := liftVar.comp (MvPowerSeries.map ιTop.toRingHom)
  let A₀ : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin m) R_top) := 1 - topU m K
  let A : Matrix (Fin m) (Fin m) S_sq := A₀.map φ
  have hA₀_unit : IsUnit A₀.det :=
    MvPowerSeries.isUnit_det_one_sub (topU m K) (fun i j ↦ by simp [topU])
  have hA_unit : IsUnit A.det := by
    rw [show A = φ.mapMatrix A₀ from rfl, ← RingHom.map_det]; exact hA₀_unit.map φ
  let _ : Invertible A := A.invertibleOfIsUnitDet hA_unit
  let B : Matrix (Fin m) (Fin 1) S_sq := Matrix.of fun i _ ↦ -φ (topV m K i)
  let C : Matrix (Fin 1) (Fin m) S_sq :=
    Matrix.of fun _ j ↦ -(MvPowerSeries.X (Fin.last m) *
      MvPowerSeries.C (MvPolynomial.X (Fin.last m, j.castSucc)))
  let D : Matrix (Fin 1) (Fin 1) S_sq :=
    Matrix.of fun _ _ ↦ 1 - MvPowerSeries.X (Fin.last m) *
      MvPowerSeries.C (MvPolynomial.X (Fin.last m, Fin.last m))
  have hcast : ∀ i : Fin m, Fin.castAdd 1 i = i.castSucc := fun _ ↦ rfl
  have hlast_fin : Fin.natAdd m (0 : Fin 1) = Fin.last m := Fin.ext (by simp)
  have hιTopX : ∀ p : Fin m × Fin (m + 1),
      (ιTop (K := K)) (MvPolynomial.X p) = MvPolynomial.X (p.1.castSucc, p.2) :=
    fun p ↦ MvPolynomial.rename_X _ p
  have hblk : (1 - genericRowMat (m + 1) K).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks A B C D := by
    refine Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j
    · by_cases hij : i = j
      · subst hij
        simp [A, A₀, topU, φ, genericRowMat_def, liftVar_X, liftVar_C, hcast, hιTopX]
      · simp [A, A₀, topU, φ, genericRowMat_def, liftVar_X, liftVar_C, hij, hcast, hιTopX]
    · rw [Fin.eq_zero j]
      simp [B, topV, φ, genericRowMat_def, liftVar_X, liftVar_C, hcast, hlast_fin, hιTopX]
    · rw [Fin.eq_zero i]
      simp [C, genericRowMat_def, hcast, hlast_fin, (Fin.castSucc_ne_last j).symm]
    · rw [Fin.eq_zero i, Fin.eq_zero j]
      simp [D, genericRowMat_def, hlast_fin]
  have hinv : ⅟A = A₀⁻¹.map φ := by
    have h1 : A * (A₀⁻¹.map φ) = 1 := by
      rw [show A = φ.mapMatrix A₀ from rfl, show A₀⁻¹.map φ = φ.mapMatrix A₀⁻¹ from rfl,
        ← map_mul, Matrix.mul_nonsing_inv A₀ hA₀_unit, map_one]
    calc ⅟A = ⅟A * 1 := (mul_one _).symm
      _ = ⅟A * (A * A₀⁻¹.map φ) := by rw [h1]
      _ = (⅟A * A) * A₀⁻¹.map φ := by rw [Matrix.mul_assoc]
      _ = A₀⁻¹.map φ := by rw [invOf_mul_self, one_mul]
  have hschur : (D - C * ⅟A * B).det =
      1 - MvPowerSeries.X (Fin.last m) * liftVar (schurLinForm m K) := by
    rw [Matrix.det_fin_one, Matrix.sub_apply, Matrix.mul_assoc]
    have hCB : (C * (⅟A * B)) 0 0 =
        MvPowerSeries.X (Fin.last m) * ∑ j : Fin m,
          MvPowerSeries.C (MvPolynomial.X (Fin.last m, j.castSucc)) * φ (topY m K j) := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hAB : (⅟A * B) j 0 = -φ (topY m K j) := by
        rw [hinv, Matrix.mul_apply]
        simp only [B, Matrix.of_apply, Matrix.map_apply, topY, Matrix.mulVec, dotProduct,
          map_sum, map_mul, mul_neg, Finset.sum_neg_distrib]; rfl
      rw [hAB]; simp only [C, Matrix.of_apply]; ring
    rw [hCB]
    simp only [D, Matrix.of_apply, schurLinForm, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, mul_one, map_add, map_sum, map_mul, liftVar_C, φ, RingHom.comp_apply]
    ring
  have hdet : (1 - genericRowMat (m + 1) K).det =
      liftVar (MvPowerSeries.map ιTop.toRingHom A₀.det) *
        (1 - MvPowerSeries.X (Fin.last m) * liftVar (schurLinForm m K)) := by
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv, hblk, Matrix.det_fromBlocks₁₁, hschur]
    congr 1; rw [show A = φ.mapMatrix A₀ from rfl, ← RingHom.map_det]; rfl
  have hA0_cc : MvPowerSeries.constantCoeff A₀.det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    have : A₀.map MvPowerSeries.constantCoeff = 1 := by
      ext i j; by_cases hij : i = j <;> simp [A₀, topU, Matrix.one_apply, hij]
    rw [this, Matrix.det_one]
  have h1_cc : MvPowerSeries.constantCoeff (liftVar (MvPowerSeries.map ιTop.toRingHom A₀.det)) =
      1 := by
    rw [show liftVar (MvPowerSeries.map ιTop.toRingHom A₀.det) = φ A₀.det from rfl]
    simp only [φ, liftVar, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPowerSeries.constantCoeff_rename, MvPowerSeries.constantCoeff_map, hA0_cc, map_one]
  have h2_cc : MvPowerSeries.constantCoeff
      (1 - MvPowerSeries.X (Fin.last m) * liftVar (schurLinForm m K)) = 1 := by simp
  have hlog : genericLogDet (m + 1) K =
      -liftVar (MvPowerSeries.formalLog (MvPowerSeries.map ιTop.toRingHom A₀.det)) +
        (-MvPowerSeries.formalLog
          (1 - MvPowerSeries.X (Fin.last m) * liftVar (schurLinForm m K))) := by
    rw [genericLogDet_def, hdet, MvPowerSeries.formalLog_mul h1_cc h2_cc, neg_add]
    congr 2
    have hu : IsNilpotent (MvPowerSeries.constantCoeff
        (MvPowerSeries.map ιTop.toRingHom A₀.det - 1)) := by
      rw [map_sub, map_one, MvPowerSeries.constantCoeff_map, hA0_cc, map_one, sub_self]
      exact IsNilpotent.zero
    have hren : ∀ f : MvPowerSeries (Fin m) R_sq,
        liftVar f = MvPowerSeries.subst (MvPowerSeries.X ∘ Fin.castSucc) f := fun f ↦ by
      rw [liftVar, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.rename_eq_subst]
    rw [hren, hren, MvPowerSeries.subst_formalLog
      (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp) hu]
  rw [hlog, map_add, map_neg, coeff_liftVar_snoc]
  simp only [show M ≠ 0 by omega, ↓reduceIte, neg_zero, zero_add]
  have hsl := congrArg (MvPowerSeries.coeff α')
    (sliceLast_neg_formalLog_one_sub_X_last_mul (K := K) (schurLinForm m K) hM)
  simpa [coeff_sliceLast] using hsl

/-! ### Section 3: Differential Operator Intertwining -/

private lemma pderiv_ιSq_castSucc {m : ℕ} {K : Type*} [CommSemiring K]
    (i j : Fin m) (q : MvPolynomial (Fin m × Fin m) K) :
    MvPolynomial.pderiv (i.castSucc, j.castSucc) (ιSq q) = ιSq (MvPolynomial.pderiv (i, j) q) := by
  induction q using MvPolynomial.induction_on' with
  | monomial β c =>
    simp only [ιSq, MvPolynomial.rename_monomial, MvPolynomial.pderiv_monomial]
    have hinj : Function.Injective (fun p : Fin m × Fin m ↦ (p.1.castSucc, p.2.castSucc)) := by
      intro p₁ p₂ h
      exact Prod.ext (Fin.castSucc_injective m (congrArg Prod.fst h))
        (Fin.castSucc_injective m (congrArg Prod.snd h))
    have hmap : Finsupp.mapDomain (fun p : Fin m × Fin m ↦ (p.1.castSucc, p.2.castSucc))
        (β - Finsupp.single (i, j) 1) =
        Finsupp.mapDomain (fun p : Fin m × Fin m ↦ (p.1.castSucc, p.2.castSucc)) β -
          Finsupp.single (i.castSucc, j.castSucc) 1 := by
      ext ⟨r, s⟩
      by_cases hr : ∃ i' : Fin m, i'.castSucc = r
      · obtain ⟨i', rfl⟩ := hr
        by_cases hs : ∃ j' : Fin m, j'.castSucc = s
        · obtain ⟨j', rfl⟩ := hs
          simp only [Finsupp.tsub_apply,
            Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hinj.injOn
              (Set.mem_univ (i', j')),
            Finsupp.single_apply, Prod.mk.injEq, Fin.castSucc_inj]
        · rw [Finsupp.tsub_apply, Finsupp.mapDomain_of_notMem_range,
            Finsupp.mapDomain_of_notMem_range, Finsupp.single_eq_of_ne]
          · simp
          · intro h; exact hs ⟨j, (congrArg Prod.snd h).symm⟩
          · rintro ⟨⟨_, j'⟩, h⟩; exact hs ⟨j', congrArg Prod.snd h⟩
          · rintro ⟨⟨_, j'⟩, h⟩; exact hs ⟨j', congrArg Prod.snd h⟩
      · rw [Finsupp.tsub_apply, Finsupp.mapDomain_of_notMem_range,
          Finsupp.mapDomain_of_notMem_range, Finsupp.single_eq_of_ne]
        · simp
        · intro h; exact hr ⟨i, (congrArg Prod.fst h).symm⟩
        · rintro ⟨⟨i', _⟩, h⟩; exact hr ⟨i', congrArg Prod.fst h⟩
        · rintro ⟨⟨i', _⟩, h⟩; exact hr ⟨i', congrArg Prod.fst h⟩
    rw [Finsupp.mapDomain_apply' Set.univ β (Set.subset_univ _) hinj.injOn (Set.mem_univ (i, j)),
      hmap]
  | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]

private lemma pderiv_ιSq_last {m : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin m) (q : MvPolynomial (Fin m × Fin m) K) :
    MvPolynomial.pderiv (i.castSucc, Fin.last m) (ιSq q) = 0 := by
  induction q using MvPolynomial.induction_on' with
  | monomial β c =>
    simp only [ιSq, MvPolynomial.rename_monomial, MvPolynomial.pderiv_monomial]
    rw [Finsupp.mapDomain_of_notMem_range]
    · simp
    · rintro ⟨⟨_, j'⟩, h⟩; exact Fin.castSucc_ne_last j' (congrArg Prod.snd h)
  | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂, add_zero]

private lemma sqRowDiffOp_castSucc_ιSq {m : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin m) (P : MvPolynomial (Fin (m + 1)) K) (q : MvPolynomial (Fin m × Fin m) K) :
    sqRowDiffOp i.castSucc P (ιSq q) =
      ιSq (sqRowDiffOp i (MvPolynomial.killCompl (Fin.castSucc_injective m) P) q) := by
  induction P using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [sqRowDiffOp_monomial, LinearMap.smul_apply]
    have hpair : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).Pairwise
        (Function.onFun Commute fun j : Fin m ↦
          (MvPolynomial.pderiv (R := K) (i.castSucc, j.castSucc)).toLinearMap ^ α j.castSucc) :=
      fun _ _ _ _ _ ↦ (MvPowerSeries.pderiv_toLinearMap_commute _ _).pow_pow _ _
    rw [noncommProd_fin_succ _ (sqPderiv_pow_pairwise i.castSucc α Finset.univ) hpair,
      mul_apply_eq_comp]
    by_cases hlast : α (Fin.last m) = 0
    · rw [hlast, pow_zero, one_apply_eq_self]
      have hres : MvPolynomial.killCompl (Fin.castSucc_injective m) (MvPolynomial.monomial α c) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j ↦ α j.castSucc) c := by
        have hα : α = Finsupp.mapDomain Fin.castSucc
            (Finsupp.equivFunOnFinite.symm fun j : Fin m ↦ α j.castSucc) := by
          ext j
          refine Fin.lastCases ?_ (fun l ↦ ?_) j
          · rw [hlast, Finsupp.mapDomain_of_notMem_range]
            rintro ⟨l, hl⟩; exact Fin.castSucc_ne_last l hl
          · rw [Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _)
              (Fin.castSucc_injective m).injOn (Set.mem_univ l)]; simp
        conv_lhs => rw [hα]
        exact MvPolynomial.killCompl_monomial_mapDomain (Fin.castSucc_injective m)
      rw [hres, sqRowDiffOp_monomial, LinearMap.smul_apply, map_smul]
      congr 1
      have hpair' : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).Pairwise
          (Function.onFun Commute fun j : Fin m ↦
            (MvPolynomial.pderiv (R := K) (i, j)).toLinearMap ^ α j.castSucc) :=
        fun _ _ _ _ _ ↦ (MvPowerSeries.pderiv_toLinearMap_commute _ _).pow_pow _ _
      exact (map_noncommProd_end (fun p ↦ ιSq p)
        (fun j : Fin m ↦ (MvPolynomial.pderiv (R := K) (i, j)).toLinearMap ^ α j.castSucc)
        (fun j : Fin m ↦ (MvPolynomial.pderiv (R := K) (i.castSucc, j.castSucc)).toLinearMap ^
          α j.castSucc)
        (fun j p ↦ (map_pow_end (fun g ↦ ιSq g) _ _
          (fun g ↦ (pderiv_ιSq_castSucc i j g).symm) (α j.castSucc) p))
        Finset.univ hpair' hpair q).symm
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hlast)
      rw [hr, pow_succ, mul_apply_eq_comp, Derivation.coeFn_coe, pderiv_ιSq_last, map_zero,
        map_zero, smul_zero]
      have hres :
          MvPolynomial.killCompl (Fin.castSucc_injective m) (MvPolynomial.monomial α c) = 0 :=
        MvPolynomial.killCompl_monomial_eq_zero_of_notMem_range (Fin.castSucc_injective m) c
          (Finsupp.mem_support_iff.mpr hlast)
          (by rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj)
      rw [hres, sqRowDiffOp_zero, LinearMap.zero_apply, map_zero]
  | add P₁ P₂ hP₁ hP₂ => simp only [sqRowDiffOp_add, LinearMap.add_apply, map_add, hP₁, hP₂]

private lemma sqRowDiffOp_pow_castSucc_ιSq {m : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin m) (P : MvPolynomial (Fin (m + 1)) K) (r : ℕ)
    (q : MvPolynomial (Fin m × Fin m) K) :
    (sqRowDiffOp i.castSucc P ^ r) (ιSq q) =
      ιSq ((sqRowDiffOp i (MvPolynomial.killCompl (Fin.castSucc_injective m) P) ^ r) q) := by
  rw [sqRowDiffOp_pow, sqRowDiffOp_pow, sqRowDiffOp_castSucc_ιSq, map_pow]

private def varSplitEquiv (m : ℕ) :
    Fin (m + 1) × Fin (m + 1) ≃ Fin (m + 1) ⊕ (Fin m × Fin (m + 1)) where
  toFun p := Fin.lastCases (Sum.inl p.2) (fun i ↦ Sum.inr (i, p.2)) p.1
  invFun
    | Sum.inl l => (Fin.last m, l)
    | Sum.inr (i, l) => (i.castSucc, l)
  left_inv p := by rcases p with ⟨r, s⟩; refine Fin.lastCases (by simp) (fun i ↦ by simp) r
  right_inv x := by rcases x with l | ⟨i, l⟩ <;> simp

private lemma varSplitEquiv_castSucc {m : ℕ} (i : Fin m) (l : Fin (m + 1)) :
    varSplitEquiv m (i.castSucc, l) = Sum.inr (i, l) := by simp [varSplitEquiv]

private lemma varSplitEquiv_last {m : ℕ} (l : Fin (m + 1)) :
    varSplitEquiv m (Fin.last m, l) = Sum.inl l := by simp [varSplitEquiv]

private noncomputable def splitEquiv (m : ℕ) (K : Type*) [CommSemiring K] :
    MvPolynomial (Fin (m + 1) × Fin (m + 1)) K ≃ₐ[K]
      MvPolynomial (Fin (m + 1)) (MvPolynomial (Fin m × Fin (m + 1)) K) :=
  (MvPolynomial.renameEquiv K (varSplitEquiv m)).trans
    (MvPolynomial.sumAlgEquiv K (Fin (m + 1)) (Fin m × Fin (m + 1)))

private lemma splitEquiv_X_last {m : ℕ} {K : Type*} [CommSemiring K] (l : Fin (m + 1)) :
    splitEquiv m K (MvPolynomial.X (Fin.last m, l)) = MvPolynomial.X l := by
  simp [splitEquiv, varSplitEquiv_last]

private lemma splitEquiv_X_castSucc {m : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin m) (l : Fin (m + 1)) :
    splitEquiv m K (MvPolynomial.X (i.castSucc, l)) = MvPolynomial.C (MvPolynomial.X (i, l)) := by
  simp [splitEquiv, varSplitEquiv_castSucc]

private lemma splitEquiv_C {m : ℕ} {K : Type*} [CommSemiring K] (c : K) :
    splitEquiv m K (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) := by
  have h := (splitEquiv m K).commutes c
  rw [MvPolynomial.algebraMap_eq,
    IsScalarTower.algebraMap_apply K (MvPolynomial (Fin m × Fin (m + 1)) K),
    MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq] at h
  exact h

private lemma splitEquiv_ιTop {m : ℕ} {K : Type*} [CommSemiring K]
    (p : MvPolynomial (Fin m × Fin (m + 1)) K) :
    splitEquiv m K (ιTop p) = MvPolynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [ιTop, MvPolynomial.rename_C, splitEquiv_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp, ιTop, MvPolynomial.rename_X, splitEquiv_X_castSucc, ← map_mul]

private lemma splitEquiv_pderiv_last {m : ℕ} {K : Type*} [CommRing K]
    (l : Fin (m + 1)) (f : MvPolynomial (Fin (m + 1) × Fin (m + 1)) K) :
    splitEquiv m K (MvPolynomial.pderiv (Fin.last m, l) f) =
      MvPolynomial.pderiv l (splitEquiv m K f) := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.pderiv_C, map_zero, splitEquiv_C, MvPolynomial.pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp,
      map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rcases v with ⟨r, s⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) r
    · by_cases hsl : s = l
      · subst hsl; simp [splitEquiv_X_last]
      · have hne : (Fin.last m, s) ≠ (Fin.last m, l) := fun h ↦ hsl (congrArg Prod.snd h)
        simp [splitEquiv_X_last, MvPolynomial.pderiv_X_of_ne hne, MvPolynomial.pderiv_X_of_ne hsl]
    · have hne : (i.castSucc, s) ≠ (Fin.last m, l) := fun h ↦
        Fin.castSucc_ne_last i (congrArg Prod.fst h)
      simp [splitEquiv_X_castSucc, MvPolynomial.pderiv_X_of_ne hne]

private lemma splitEquiv_sqRowDiffOp_last {m : ℕ} {K : Type*} [CommRing K]
    (P : MvPolynomial (Fin (m + 1)) K) (f : MvPolynomial (Fin (m + 1) × Fin (m + 1)) K) :
    splitEquiv m K (sqRowDiffOp (Fin.last m) P f) = polyDiffOp P (splitEquiv m K f) := by
  rw [sqRowDiffOp_def, polyDiffOp_def, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
  have hsmul : ∀ (c : K) (g : MvPolynomial (Fin (m + 1)) (MvPolynomial (Fin m × Fin (m + 1)) K)),
      c • g = (algebraMap K (MvPolynomial (Fin m × Fin (m + 1)) K) c) • g := fun c g ↦ by
    rw [Algebra.smul_def, Algebra.smul_def,
      IsScalarTower.algebraMap_apply K (MvPolynomial (Fin m × Fin (m + 1)) K)]
  rw [hsmul]
  congr 1
  exact map_noncommProd_end (fun g ↦ splitEquiv m K g) _ _
    (fun l g ↦ map_pow_end (fun h ↦ splitEquiv m K h) _ _
      (fun h ↦ splitEquiv_pderiv_last l h) (α l) g)
    Finset.univ (sqPderiv_pow_pairwise (Fin.last m) α Finset.univ)
    (pderiv_pow_pairwise α Finset.univ) f

private noncomputable def evalLastZero (m : ℕ) (K : Type*) [CommSemiring K] :
    MvPolynomial (Fin (m + 1) × Fin (m + 1)) K →ₐ[K] MvPolynomial (Fin m × Fin (m + 1)) K :=
  MvPolynomial.aeval fun p : Fin (m + 1) × Fin (m + 1) ↦
    Fin.lastCases (0 : MvPolynomial (Fin m × Fin (m + 1)) K)
      (fun i ↦ MvPolynomial.X (i, p.2)) p.1

private lemma evalLastZero_eq_eval_splitEquiv {m : ℕ} {K : Type*} [CommSemiring K]
    (f : MvPolynomial (Fin (m + 1) × Fin (m + 1)) K) :
    evalLastZero m K f =
      MvPolynomial.eval (0 : Fin (m + 1) → MvPolynomial (Fin m × Fin (m + 1)) K)
        (splitEquiv m K f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [evalLastZero, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      splitEquiv_C, MvPolynomial.eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]; congr 1
    rcases v with ⟨r, s⟩
    refine Fin.lastCases (by simp [evalLastZero, splitEquiv_X_last])
      (fun i ↦ by simp [evalLastZero, splitEquiv_X_castSucc]) r

private lemma eval_zero_evalLastZero {m : ℕ} {K : Type*} [CommSemiring K]
    (f : MvPolynomial (Fin (m + 1) × Fin (m + 1)) K) :
    MvPolynomial.eval (0 : Fin m × Fin (m + 1) → K) (evalLastZero m K f) =
      MvPolynomial.eval (0 : Fin (m + 1) × Fin (m + 1) → K) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [evalLastZero]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]; congr 1
    rcases v with ⟨r, s⟩
    refine Fin.lastCases (by simp [evalLastZero]) (fun i ↦ by simp [evalLastZero]) r

private lemma evalLastZero_pderiv_castSucc {m : ℕ} {K : Type*} [CommRing K]
    (i : Fin m) (l : Fin (m + 1)) (f : MvPolynomial (Fin (m + 1) × Fin (m + 1)) K) :
    evalLastZero m K (MvPolynomial.pderiv (i.castSucc, l) f) =
      MvPolynomial.pderiv (i, l) (evalLastZero m K f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp,
      map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rcases v with ⟨r, s⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) r
    · have hne : (Fin.last m, s) ≠ (i.castSucc, l) := fun h ↦
        Fin.castSucc_ne_last i (congrArg Prod.fst h).symm
      simp [evalLastZero, MvPolynomial.pderiv_X_of_ne hne]
    · by_cases hjl : (j, s) = (i, l)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hjl; simp [evalLastZero]
      · have hne : (j.castSucc, s) ≠ (i.castSucc, l) := fun h ↦
          hjl (Prod.ext (Fin.castSucc_injective m (Prod.mk.inj h).1) (Prod.mk.inj h).2)
        simp [evalLastZero, MvPolynomial.pderiv_X_of_ne hne, MvPolynomial.pderiv_X_of_ne hjl]

private lemma evalLastZero_sqRowDiffOp_castSucc {m : ℕ} {K : Type*} [CommRing K]
    (i : Fin m) (P : MvPolynomial (Fin (m + 1)) K)
    (f : MvPolynomial (Fin (m + 1) × Fin (m + 1)) K) :
    evalLastZero m K (sqRowDiffOp i.castSucc P f) =
      MvPowerSeries.rowDiffOp i P (evalLastZero m K f) := by
  rw [sqRowDiffOp_def, MvPowerSeries.rowDiffOp_def, LinearMap.sum_apply, LinearMap.sum_apply,
    map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
  congr 1
  exact map_noncommProd_end (fun g ↦ evalLastZero m K g) _ _
    (fun l g ↦ map_pow_end (fun h ↦ evalLastZero m K h) _ _
      (fun h ↦ evalLastZero_pderiv_castSucc i l h) (α l) g)
    Finset.univ (sqPderiv_pow_pairwise i.castSucc α Finset.univ)
    (MvPowerSeries.pderiv_pow_pairwise i α Finset.univ) f

private lemma evalLastZero_sqRowDiffOp_pow_castSucc {m : ℕ} {K : Type*} [CommRing K]
    (i : Fin m) (P : MvPolynomial (Fin (m + 1)) K) (r : ℕ)
    (f : MvPolynomial (Fin (m + 1) × Fin (m + 1)) K) :
    evalLastZero m K ((sqRowDiffOp i.castSucc P ^ r) f) =
      (MvPowerSeries.rowDiffOp i P ^ r) (evalLastZero m K f) := by
  rw [sqRowDiffOp_pow, MvPowerSeries.rowDiffOp_pow, evalLastZero_sqRowDiffOp_castSucc]

private noncomputable def swapHom (m : ℕ) (K : Type*) [CommRing K] :
    MvPolynomial (Fin (m + 1)) (MvPowerSeries (Fin m) (MvPolynomial (Fin m × Fin (m + 1)) K)) →+*
      MvPowerSeries (Fin m) (MvPolynomial (Fin (m + 1)) (MvPolynomial (Fin m × Fin (m + 1)) K)) :=
  MvPolynomial.eval₂Hom
    (MvPowerSeries.map (MvPolynomial.C : MvPolynomial (Fin m × Fin (m + 1)) K →+*
      MvPolynomial (Fin (m + 1)) (MvPolynomial (Fin m × Fin (m + 1)) K)))
    (fun l ↦ MvPowerSeries.C (MvPolynomial.X l))

private lemma algebraMap_mvPowerSeries_mvPoly {σ τ K : Type*} [CommSemiring K] (c : K) :
    algebraMap K (MvPowerSeries σ (MvPolynomial τ K)) c = MvPowerSeries.C (MvPolynomial.C c) := by
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial τ K) (MvPowerSeries σ (MvPolynomial τ K)),
    MvPolynomial.algebraMap_eq]
  rfl

private lemma coeff_swapHom_monomial {m : ℕ} {K : Type*} [CommRing K]
    (α' : Fin m →₀ ℕ) (β : Fin (m + 1) →₀ ℕ)
    (s : MvPowerSeries (Fin m) (MvPolynomial (Fin m × Fin (m + 1)) K)) :
    MvPowerSeries.coeff α' (swapHom m K (MvPolynomial.monomial β s)) =
      MvPolynomial.monomial β (MvPowerSeries.coeff α' s) := by
  rw [swapHom, MvPolynomial.eval₂Hom_monomial]
  have hprod : β.prod (fun l k ↦ (MvPowerSeries.C (MvPolynomial.X l) :
      MvPowerSeries (Fin m) (MvPolynomial (Fin (m + 1))
        (MvPolynomial (Fin m × Fin (m + 1)) K))) ^ k) =
      MvPowerSeries.C (MvPolynomial.monomial β 1) := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
    refine Finset.prod_congr rfl fun l _ ↦ by rw [map_pow]
  rw [hprod, mul_comm, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map, mul_comm,
    MvPolynomial.C_mul_monomial, mul_one]

private lemma coeff_swapHom_pderiv {m : ℕ} {K : Type*} [CommRing K]
    (α' : Fin m →₀ ℕ) (l : Fin (m + 1))
    (q : MvPolynomial (Fin (m + 1))
      (MvPowerSeries (Fin m) (MvPolynomial (Fin m × Fin (m + 1)) K))) :
    MvPowerSeries.coeff α' (swapHom m K (MvPolynomial.pderiv l q)) =
      MvPolynomial.pderiv l (MvPowerSeries.coeff α' (swapHom m K q)) := by
  induction q using MvPolynomial.induction_on' with
  | monomial β s =>
    rw [MvPolynomial.pderiv_monomial, coeff_swapHom_monomial, coeff_swapHom_monomial,
      MvPolynomial.pderiv_monomial]
    congr 1; rw [mul_comm, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, mul_comm]
  | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]

private lemma coeff_swapHom_polyDiffOp {m : ℕ} {K : Type*} [CommRing K]
    (α' : Fin m →₀ ℕ) (P : MvPolynomial (Fin (m + 1)) K)
    (q : MvPolynomial (Fin (m + 1))
      (MvPowerSeries (Fin m) (MvPolynomial (Fin m × Fin (m + 1)) K))) :
    MvPowerSeries.coeff α' (swapHom m K (polyDiffOp P q)) =
      polyDiffOp P (MvPowerSeries.coeff α' (swapHom m K q)) := by
  rw [polyDiffOp_def, polyDiffOp_def, LinearMap.sum_apply, LinearMap.sum_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply]
  have hC : ∀ (c : K) (g : MvPolynomial (Fin (m + 1))
      (MvPowerSeries (Fin m) (MvPolynomial (Fin m × Fin (m + 1)) K))),
      MvPowerSeries.coeff α' (swapHom m K
        ((algebraMap K (MvPowerSeries (Fin m) (MvPolynomial (Fin m × Fin (m + 1)) K)) c) • g)) =
        algebraMap K (MvPolynomial (Fin m × Fin (m + 1)) K) c •
          MvPowerSeries.coeff α' (swapHom m K g) := by
    intro c g
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      algebraMap_mvPowerSeries_mvPoly, map_mul, swapHom, MvPolynomial.eval₂Hom_C,
      MvPowerSeries.map_C, MvPowerSeries.coeff_C_mul]
    rfl
  rw [hC]; congr 1
  exact map_noncommProd_end (fun g ↦ MvPowerSeries.coeff α' (swapHom m K g)) _ _
    (fun l g ↦ map_pow_end (fun h ↦ MvPowerSeries.coeff α' (swapHom m K h)) _ _
      (fun h ↦ coeff_swapHom_pderiv α' l h) (γ l) g)
    Finset.univ (pderiv_pow_pairwise γ Finset.univ) (pderiv_pow_pairwise γ Finset.univ) q

private lemma eval_zero_coeff_swapHom.{u} {m : ℕ} {K : Type u} [CommRing K]
    (α' : Fin m →₀ ℕ)
    (q : MvPolynomial (Fin (m + 1))
      (MvPowerSeries (Fin m) (MvPolynomial (Fin m × Fin (m + 1)) K))) :
    MvPolynomial.eval (0 : Fin (m + 1) → MvPolynomial (Fin m × Fin (m + 1)) K)
      (MvPowerSeries.coeff α' (swapHom m K q)) =
      MvPowerSeries.coeff α'
        (MvPolynomial.eval
          (0 : Fin (m + 1) → MvPowerSeries (Fin m) (MvPolynomial (Fin m × Fin (m + 1)) K)) q) := by
  induction q using MvPolynomial.induction_on' with
  | monomial β s =>
    rw [coeff_swapHom_monomial, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
    by_cases hβ : β = 0
    · subst hβ; simp
    · obtain ⟨l, hl⟩ := Finsupp.ne_iff.mp hβ
      have h0 : ∀ {A : Type u} [CommSemiring A],
          β.prod (fun (x : Fin (m + 1)) e ↦ (0 : Fin (m + 1) → A) x ^ e) = 0 := fun {_} _ ↦ by
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        exact Finset.prod_eq_zero (Finset.mem_univ l) (zero_pow hl)
      rw [h0 (A := MvPolynomial (Fin m × Fin (m + 1)) K),
        h0 (A := MvPowerSeries (Fin m) (MvPolynomial (Fin m × Fin (m + 1)) K)),
        mul_zero, mul_zero, map_zero]
  | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]

private lemma evalLastZero_sqRowDiffOp_last_pow_schurLinForm
    {m k N : ℕ} {K : Type*} [Field K]
    {P : MvPolynomial (Fin (m + 1)) K} (hP : P.IsHomogeneous k) (α' : Fin m →₀ ℕ) :
    evalLastZero m K ((sqRowDiffOp (Fin.last m) P ^ N)
        (MvPowerSeries.coeff α' ((schurLinForm m K) ^ (k * N)))) =
      ((k * N).factorial : K) •
        MvPowerSeries.coeff α'
          (MvPolynomial.aeval (topY m K) ((TauCeti.dehomogenize (Fin.last m) P) ^ N)) := by
  let R_top := MvPolynomial (Fin m × Fin (m + 1)) K
  let A := MvPowerSeries (Fin m) R_top
  let y_full : Fin (m + 1) → A := Fin.snoc (α := fun _ ↦ A) (topY m K) 1
  let L : MvPolynomial (Fin (m + 1)) A :=
    ∑ l : Fin (m + 1), MvPolynomial.C (y_full l) * MvPolynomial.X l
  have hswapL : swapHom m K L =
      MvPowerSeries.map (splitEquiv m K).toRingEquiv.toRingHom (schurLinForm m K) := by
    simp only [L, schurLinForm, map_sum, map_mul, swapHom, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X']
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [MvPowerSeries.map_C, mul_comm]
    congr 1
    · change _ = MvPowerSeries.C (splitEquiv m K (MvPolynomial.X (Fin.last m, l)))
      rw [splitEquiv_X_last]
    · refine Fin.lastCases (by simp [y_full]) (fun j ↦ ?_) l
      simp only [y_full, Fin.snoc_castSucc, MvPowerSeries.map_map]
      refine congrArg (fun h ↦ MvPowerSeries.map h (topY m K j)) (RingHom.ext fun p ↦ ?_)
      change MvPolynomial.C p = splitEquiv m K (ιTop p)
      exact (splitEquiv_ιTop p).symm
  have hcoeff_split : splitEquiv m K (MvPowerSeries.coeff α' ((schurLinForm m K) ^ (k * N))) =
      MvPowerSeries.coeff α' (swapHom m K (L ^ (k * N))) := by
    rw [map_pow (swapHom m K), hswapL, ← map_pow, MvPowerSeries.coeff_map]; rfl
  have hPpow : (P ^ N).IsHomogeneous (k * N) := by simpa [Nat.mul_comm] using hP.pow N
  have haeval : MvPolynomial.aeval y_full (P ^ N) =
      MvPolynomial.aeval (topY m K) ((TauCeti.dehomogenize (Fin.last m) P) ^ N) := by
    rw [map_pow, map_pow, TauCeti.aeval_dehomogenize, Fin.insertNth_last]; rfl
  rw [evalLastZero_eq_eval_splitEquiv, sqRowDiffOp_pow, splitEquiv_sqRowDiffOp_last,
    hcoeff_split, ← coeff_swapHom_polyDiffOp, eval_zero_coeff_swapHom,
    eval_zero_polyDiffOp_linear_pow hPpow y_full, haeval,
    ← nsmul_eq_mul, map_nsmul, Nat.cast_smul_eq_nsmul K]

/-! ### Section 4: LHS Expansion and Induction Proof of Morozov–Shakirov Trace Formula -/

private lemma formalQuotMulMatrix_pow_map_C {m k : ℕ} {R : Type*} [CommRing R]
    {G : Fin m → MvPolynomial (Fin m) R} (hG : ∀ i, (G i).totalDegree ≤ k)
    (H : MvPolynomial (Fin m) R) :
    ∀ N : ℕ,
      MvPolynomial.formalQuotMulMatrix k G (MvPolynomial.map PowerSeries.C H) ^ N =
        MvPolynomial.formalQuotMulMatrix k G (MvPolynomial.map PowerSeries.C (H ^ N))
  | 0 => by simp [MvPolynomial.formalQuotMulMatrix_one]
  | N + 1 => by
    rw [pow_succ, formalQuotMulMatrix_pow_map_C hG H N,
      ← MvPolynomial.formalQuotMulMatrix_mul k hG, ← map_mul, ← pow_succ]

private lemma rowDiffOp_affineLagrange_poly {K : Type*} [Field K] [CharZero K]
    {m k : ℕ} (hk : 1 ≤ k)
    (F : Fin m → MvPolynomial (Fin (m + 1)) K) (hF : ∀ i, (F i).IsHomogeneous k)
    (P : MvPolynomial (Fin m) K) (r : ℕ) :
    PowerSeries.coeff r
      (MvPowerSeries.powerSeriesLaurentConstCoeff
        (PowerSeries.C (MvPowerSeries.mvPolyToLaurent P) *
          MvPolynomial.normalizedJacobianDet k (fun i ↦ TauCeti.dehomogenize (Fin.last m) (F i)) *
          MvPolynomial.deformDenomProd k (fun i ↦ TauCeti.dehomogenize (Fin.last m) (F i)))) =
    ∑ ν ∈ Finset.Nat.antidiagonalTuple m r,
      (∏ i : Fin m, ((ν i * k).factorial : K)⁻¹) *
        MvPolynomial.eval (0 : Fin m × Fin (m + 1) → K)
          ((Finset.univ.noncommProd
            (fun i : Fin m ↦ MvPowerSeries.rowDiffOp i (F i) ^ ν i)
            (fun _ _ _ _ _ ↦ (MvPowerSeries.rowDiffOp_comm _ _ _ _).pow_pow _ _))
            (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ ν i * k)
              (MvPolynomial.aeval (topY m K) P))) := by
  let G : Fin m → MvPolynomial (Fin m) K := fun i ↦ TauCeti.dehomogenize (Fin.last m) (F i)
  induction P using MvPolynomial.induction_on' with
  | monomial a c =>
    have hml : MvPowerSeries.mvPolyToLaurent (MvPolynomial.monomial a c) =
        AddMonoidAlgebra.single (0 : Fin m → ℤ) c *
          AddMonoidAlgebra.single (fun i : Fin m ↦ (a i : ℤ)) (1 : K) := by
      rw [MvPowerSeries.mvPolyToLaurent_def, MvPolynomial.aeval_monomial,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      have hprod : (∏ i : Fin m, (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : K)) ^ a i) =
          AddMonoidAlgebra.single (fun i : Fin m ↦ (a i : ℤ)) (1 : K) := by
        have hgen : ∀ s : Finset (Fin m),
            (∏ i ∈ s, (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : K)) ^ a i) =
              AddMonoidAlgebra.single (∑ i ∈ s, a i • Pi.single i (1 : ℤ)) (1 : K) := by
          intro s; induction s using Finset.induction with
          | empty => simp [AddMonoidAlgebra.one_def]
          | insert j s hj ih =>
            rw [Finset.prod_insert hj, ih, Finset.sum_insert hj, AddMonoidAlgebra.single_pow,
              one_pow, AddMonoidAlgebra.single_mul_single, one_mul]
        rw [hgen Finset.univ]; congr 1
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hprod]; rfl
    have hlhs : PowerSeries.coeff r (MvPowerSeries.powerSeriesLaurentConstCoeff
          (PowerSeries.C (MvPowerSeries.mvPolyToLaurent (MvPolynomial.monomial a c)) *
            MvPolynomial.normalizedJacobianDet k G * MvPolynomial.deformDenomProd k G)) =
        c * PowerSeries.coeff r (MvPowerSeries.powerSeriesLaurentConstCoeff
          (PowerSeries.C (AddMonoidAlgebra.single (fun i : Fin m ↦ (a i : ℤ)) (1 : K)) *
            MvPolynomial.normalizedJacobianDet k G * MvPolynomial.deformDenomProd k G)) := by
      rw [hml, map_mul, mul_assoc, mul_assoc,
        MvPowerSeries.coeff_powerSeriesLaurentConstCoeff,
        MvPowerSeries.coeff_powerSeriesLaurentConstCoeff, PowerSeries.coeff_C_mul]
      rw [show AddMonoidAlgebra.single (0 : Fin m → ℤ) c =
          c • (1 : AddMonoidAlgebra K (Fin m → ℤ)) by
            rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one],
        smul_mul_assoc, one_mul, ← mul_assoc]
      exact AddMonoidAlgebra.coeff_smul_apply c _ 0
    have hrhs_aeval : MvPolynomial.aeval (topY m K) (MvPolynomial.monomial a c) =
        MvPowerSeries.C (MvPolynomial.C c) * ∏ j : Fin m, (topY m K j) ^ a j := by
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        algebraMap_mvPowerSeries_mvPoly]
    rw [hlhs, hrhs_aeval]
    have hrl := MvPowerSeries.rowDiffOp_affineLagrange hk F hF (fun i ↦ a i) r
    dsimp only at hrl
    rw [← MvPolynomial.normalizedJacobianDet_def, ← MvPolynomial.deformDenomProd_def] at hrl
    have hGeq : (fun i ↦ MvPolynomial.aeval (Fin.lastCases (1 : MvPolynomial (Fin m) K)
        MvPolynomial.X) (F i)) = G := funext fun i ↦ by
      dsimp only [G, TauCeti.dehomogenize]
      congr 1; ext j
      refine Fin.lastCases (by simp) (fun l ↦ by simp) j
    rw [hGeq] at hrl
    have htopY : (1 - Matrix.of (fun (i j : Fin m) ↦
        (MvPowerSeries.X i : MvPowerSeries (Fin m) (MvPolynomial (Fin m × Fin (m + 1)) K)) *
          MvPowerSeries.C (MvPolynomial.X (i, j.castSucc))))⁻¹ *ᵥ
        (fun i : Fin m ↦
          (MvPowerSeries.X i : MvPowerSeries (Fin m) (MvPolynomial (Fin m × Fin (m + 1)) K)) *
            MvPowerSeries.C (MvPolynomial.X (i, Fin.last m))) = topY m K := rfl
    simp_rw [htopY, smul_eq_mul] at hrl
    rw [← hrl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [MvPowerSeries.coeff_C_mul, show MvPolynomial.C c *
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ ν i * k)
          (∏ j : Fin m, (topY m K j) ^ a j) =
        c • MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ ν i * k)
          (∏ j : Fin m, (topY m K j) ^ a j) from (MvPolynomial.smul_eq_C_mul _ _).symm,
      map_smul, eval_zero_smul]
    ring
  | add P₁ P₂ h₁ h₂ =>
    rw [map_add, map_add, add_mul, add_mul, MvPowerSeries.coeff_powerSeriesLaurentConstCoeff,
      map_add]
    have hadd : (PowerSeries.coeff r (PowerSeries.C (MvPowerSeries.mvPolyToLaurent P₁) *
          MvPolynomial.normalizedJacobianDet k G * MvPolynomial.deformDenomProd k G) +
        PowerSeries.coeff r (PowerSeries.C (MvPowerSeries.mvPolyToLaurent P₂) *
          MvPolynomial.normalizedJacobianDet k G * MvPolynomial.deformDenomProd k G)).coeff 0 =
        (PowerSeries.coeff r (PowerSeries.C (MvPowerSeries.mvPolyToLaurent P₁) *
          MvPolynomial.normalizedJacobianDet k G * MvPolynomial.deformDenomProd k G)).coeff 0 +
        (PowerSeries.coeff r (PowerSeries.C (MvPowerSeries.mvPolyToLaurent P₂) *
          MvPolynomial.normalizedJacobianDet k G * MvPolynomial.deformDenomProd k G)).coeff 0 :=
      add_apply _ _ 0
    rw [hadd, ← MvPowerSeries.coeff_powerSeriesLaurentConstCoeff,
      ← MvPowerSeries.coeff_powerSeriesLaurentConstCoeff, h₁, h₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [map_add, map_add, map_add, map_add, mul_add]

private lemma lhs_deformResultant_step {K : Type*} [Field K] [CharZero K]
    {m k d : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hd : 1 ≤ d)
    {F : Fin (m + 1) → MvPolynomial (Fin (m + 1)) K} (hF : ∀ i, (F i).IsHomogeneous k) :
    let fbar : Fin m → MvPolynomial (Fin m) K :=
      fun i ↦ MvPolynomial.killCompl (Fin.castSucc_injective m) (F i.castSucc)
    let H : MvPolynomial (Fin m) K := TauCeti.dehomogenize (Fin.last m) (F (Fin.last m))
    PowerSeries.coeff d (-PowerSeries.logOf (deformResultant (by omega) hk F)) =
      (k : K) * PowerSeries.coeff d (-PowerSeries.logOf (deformResultant hm hk fbar)) +
        ∑ N ∈ Finset.Icc 1 d, (N : K)⁻¹ * (k : K) ^ m *
          ∑ ν ∈ Finset.Nat.antidiagonalTuple m (d - N),
            (∏ i : Fin m, ((ν i * k).factorial : K)⁻¹) *
              MvPolynomial.eval (0 : Fin m × Fin (m + 1) → K)
                ((Finset.univ.noncommProd
                  (fun i : Fin m ↦ MvPowerSeries.rowDiffOp i (F i.castSucc) ^ ν i)
                  (fun _ _ _ _ _ ↦ (MvPowerSeries.rowDiffOp_comm _ _ _ _).pow_pow _ _))
                  (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ ν i * k)
                    (MvPolynomial.aeval (topY m K) (H ^ N)))) := by
  intro fbar H
  let G : Fin m → MvPolynomial (Fin m) K :=
    fun i ↦ TauCeti.dehomogenize (Fin.last m) (F i.castSucc)
  let gm : MvPolynomial (Fin m) (PowerSeries K) :=
    1 - MvPolynomial.C PowerSeries.X * MvPolynomial.map PowerSeries.C H
  have hG : ∀ i, (G i).totalDegree ≤ k := fun i ↦
    (TauCeti.totalDegree_dehomogenize_le (Fin.last m) (F i.castSucc)).trans
      (hF i.castSucc).totalDegree_le
  have hpois := MvPolynomial.multivariateResultant_deform_eq_mul_det_formalQuotMulMatrix hm hk hF
  dsimp only at hpois
  have hres_eq : deformResultant (by omega) hk F =
      deformResultant hm hk fbar ^ k * (MvPolynomial.formalQuotMulMatrix k G gm).det := by
    rw [deformResultant_def, deformResultant_def]
    convert hpois using 3
    ext i
    simp only [fbar, map_sub, map_pow, map_mul, MvPolynomial.killCompl_X,
      MvPolynomial.killCompl_C, MvPolynomial.killCompl_map]
  have hcc1 : PowerSeries.constantCoeff (deformResultant hm hk fbar) = 1 :=
    constantCoeff_deformResultant hm hk fbar
  have hcc2 : PowerSeries.constantCoeff (MvPolynomial.formalQuotMulMatrix k G gm).det = 1 :=
    MvPolynomial.constantCoeff_formalQuotMulMatrix_one_sub_X_mul k G H
  have hlog_pow : PowerSeries.logOf (deformResultant hm hk fbar ^ k) =
      (k : ℕ) • PowerSeries.logOf (deformResultant hm hk fbar) := by
    have hprod := PowerSeries.logOf_prod (s := Finset.range k)
      (f := fun _ ↦ deformResultant hm hk fbar) (fun _ _ ↦ hcc1)
    simpa [Finset.prod_const, Finset.sum_const] using hprod
  have hlog : -PowerSeries.logOf (deformResultant (by omega) hk F) =
      (k : ℕ) • (-PowerSeries.logOf (deformResultant hm hk fbar)) +
        (-PowerSeries.logOf (MvPolynomial.formalQuotMulMatrix k G gm).det) := by
    rw [hres_eq, PowerSeries.logOf_mul (by rw [map_pow, hcc1, one_pow]) hcc2, hlog_pow,
      neg_add, smul_neg]
  rw [hlog, map_add, map_nsmul, nsmul_eq_mul]
  congr 1
  have hmat : MvPolynomial.formalQuotMulMatrix k G gm =
      1 - (PowerSeries.X : PowerSeries K) •
        MvPolynomial.formalQuotMulMatrix k G (MvPolynomial.map PowerSeries.C H) := by
    simp only [gm, MvPolynomial.formalQuotMulMatrix_sub, MvPolynomial.formalQuotMulMatrix_one,
      MvPolynomial.formalQuotMulMatrix_smul]
  rw [hmat, PowerSeries.coeff_neg_logOf_det_one_sub_X_smul _ hd]
  refine Finset.sum_congr rfl fun N _ ↦ ?_
  rw [formalQuotMulMatrix_pow_map_C hG H N,
    MvPolynomial.trace_formalQuotMulMatrix_eq_laurentConstCoeff hk hG (H ^ N),
    map_smul, smul_eq_mul, ← mul_assoc]
  congr 1
  exact rowDiffOp_affineLagrange_poly hk (fun i ↦ F i.castSucc) (fun i ↦ hF i.castSucc)
    (H ^ N) (d - N)

private lemma morozovShakirovTrace_succ {K : Type*} [Field K] [CharZero K]
    {m k d : ℕ} (hk : 1 ≤ k)
    {F : Fin (m + 1) → MvPolynomial (Fin (m + 1)) K} (hF : ∀ i, (F i).IsHomogeneous k) :
    let fbar : Fin m → MvPolynomial (Fin m) K :=
      fun i ↦ MvPolynomial.killCompl (Fin.castSucc_injective m) (F i.castSucc)
    let H : MvPolynomial (Fin m) K := TauCeti.dehomogenize (Fin.last m) (F (Fin.last m))
    (k : K) ^ (m + 1) * morozovShakirovTrace k F d =
      (k : K) * ((k : K) ^ m * morozovShakirovTrace k fbar d) +
        ∑ N ∈ Finset.Icc 1 d, (N : K)⁻¹ * (k : K) ^ m *
          ∑ ν ∈ Finset.Nat.antidiagonalTuple m (d - N),
            (∏ i : Fin m, ((ν i * k).factorial : K)⁻¹) *
              MvPolynomial.eval (0 : Fin m × Fin (m + 1) → K)
                ((Finset.univ.noncommProd
                  (fun i : Fin m ↦ MvPowerSeries.rowDiffOp i (F i.castSucc) ^ ν i)
                  (fun _ _ _ _ _ ↦ (MvPowerSeries.rowDiffOp_comm _ _ _ _).pow_pow _ _))
                  (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ ν i * k)
                    (MvPolynomial.aeval (topY m K) (H ^ N)))) := by
  intro fbar H
  rw [morozovShakirovTrace_def, sum_antidiagonalTuple_succ, mul_add]
  congr 1
  · rw [show (k : K) * ((k : K) ^ m * morozovShakirovTrace k fbar d) =
        (k : K) ^ (m + 1) * morozovShakirovTrace k fbar d by ring, morozovShakirovTrace_def]
    congr 1
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    let μ0 : Fin (m + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) ν 0
    have hfact : (∏ i : Fin (m + 1), (k * μ0 i).factorial) =
        ∏ i : Fin m, (k * ν i).factorial := by rw [Fin.prod_univ_castSucc]; simp [μ0]
    have hexp : (Finsupp.equivFunOnFinite.symm fun i : Fin (m + 1) ↦ k * μ0 i) =
        snocExp (Finsupp.equivFunOnFinite.symm fun i : Fin m ↦ k * ν i) 0 := by
      ext j; refine Fin.lastCases (by simp [snocExp, μ0]) (fun i ↦ by simp [snocExp, μ0]) j
    change ((∏ i : Fin (m + 1), (k * μ0 i).factorial : ℕ) : K)⁻¹ *
        MvPolynomial.eval (0 : Fin (m + 1) × Fin (m + 1) → K)
          ((Finset.univ.noncommProd (fun i : Fin (m + 1) ↦ sqRowDiffOp i (F i) ^ μ0 i)
            (sqRowDiffOp_pow_pairwise F μ0 Finset.univ))
            (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ k * μ0 i)
              (genericLogDet (m + 1) K))) = _
    have hpair : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).Pairwise
        (Function.onFun Commute fun i : Fin m ↦
          sqRowDiffOp i.castSucc (F i.castSucc) ^ μ0 i.castSucc) :=
      fun _ _ _ _ _ ↦ (sqRowDiffOp_comm _ _ _ _).pow_pow _ _
    rw [hfact, hexp, coeff_genericLogDet_snoc_zero,
      noncommProd_fin_succ _ (sqRowDiffOp_pow_pairwise F μ0 Finset.univ) hpair]
    simp only [μ0, Fin.snoc_last, pow_zero, mul_one]
    congr 1
    have hprod_ιSq := (map_noncommProd_end (fun p ↦ ιSq p)
      (fun i : Fin m ↦ sqRowDiffOp i (fbar i) ^ ν i)
      (fun i : Fin m ↦ sqRowDiffOp i.castSucc (F i.castSucc) ^ Fin.snoc (α :=
        fun _ ↦ ℕ) ν 0 i.castSucc)
      (fun i p ↦ by
        simp only [Fin.snoc_castSucc]
        exact (sqRowDiffOp_pow_castSucc_ιSq i (F i.castSucc) (ν i) p).symm)
      Finset.univ (sqRowDiffOp_pow_pairwise fbar ν Finset.univ) hpair
      (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ k * ν i)
        (genericLogDet m K))).symm
    rw [hprod_ιSq, ιSq, MvPolynomial.eval_rename]; rfl
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun N hN ↦ ?_
    have hkN : 1 ≤ k * N := Nat.mul_pos hk (Finset.mem_Icc.mp hN).1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    let μN : Fin (m + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) ν N
    have hfact : ((∏ i : Fin (m + 1), (k * μN i).factorial : ℕ) : K)⁻¹ =
        (∏ i : Fin m, ((ν i * k).factorial : K)⁻¹) * ((k * N).factorial : K)⁻¹ := by
      rw [Fin.prod_univ_castSucc]
      simp only [μN, Fin.snoc_last, Fin.snoc_castSucc, Nat.cast_mul, Nat.cast_prod, mul_inv,
        Finset.prod_inv_distrib]
      congr 2; refine Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm]
    have hexp : (Finsupp.equivFunOnFinite.symm fun i : Fin (m + 1) ↦ k * μN i) =
        snocExp (Finsupp.equivFunOnFinite.symm fun i : Fin m ↦ ν i * k) (k * N) := by
      ext j
      refine Fin.lastCases (by simp [snocExp, μN]) (fun i ↦ by simp [snocExp, μN, mul_comm]) j
    have hpair1 : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).Pairwise
        (Function.onFun Commute fun i : Fin m ↦
          sqRowDiffOp i.castSucc (F i.castSucc) ^ μN i.castSucc) :=
      fun _ _ _ _ _ ↦ (sqRowDiffOp_comm _ _ _ _).pow_pow _ _
    have hpair2 : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).Pairwise
        (Function.onFun Commute fun i : Fin m ↦ MvPowerSeries.rowDiffOp i (F i.castSucc) ^ ν i) :=
      fun _ _ _ _ _ ↦ (MvPowerSeries.rowDiffOp_comm _ _ _ _).pow_pow _ _
    change (k : K) ^ (m + 1) * (((∏ i : Fin (m + 1), (k * μN i).factorial : ℕ) : K)⁻¹ *
        MvPolynomial.eval (0 : Fin (m + 1) × Fin (m + 1) → K)
          ((Finset.univ.noncommProd (fun i : Fin (m + 1) ↦ sqRowDiffOp i (F i) ^ μN i)
            (sqRowDiffOp_pow_pairwise F μN Finset.univ))
            (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ k * μN i)
              (genericLogDet (m + 1) K)))) = _
    rw [hfact, hexp, coeff_genericLogDet_snoc_pos _ hkN,
      noncommProd_fin_succ _ (sqRowDiffOp_pow_pairwise F μN Finset.univ) hpair1,
      mul_apply_eq_comp, ← eval_zero_evalLastZero]
    have hprod_ev := map_noncommProd_end (fun g ↦ evalLastZero m K g)
      (fun i : Fin m ↦ sqRowDiffOp i.castSucc (F i.castSucc) ^ μN i.castSucc)
      (fun i : Fin m ↦ MvPowerSeries.rowDiffOp i (F i.castSucc) ^ ν i)
      (fun i g ↦ by simp only [μN,
        Fin.snoc_castSucc]; exact evalLastZero_sqRowDiffOp_pow_castSucc i (F i.castSucc) (ν i) g)
      Finset.univ hpair1 hpair2
      ((sqRowDiffOp (Fin.last m) (F (Fin.last m)) ^ μN (Fin.last m))
        (((k * N : ℕ) : K)⁻¹ •
          MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ ν i * k)
            (schurLinForm m K ^ (k * N))))
    rw [hprod_ev]
    simp only [μN, Fin.snoc_last]
    rw [map_smul, map_smul, map_smul, eval_zero_smul,
      evalLastZero_sqRowDiffOp_last_pow_schurLinForm (hF (Fin.last m)),
      map_smul, eval_zero_smul]
    have hk_ne : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac_ne : ((k * N).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.cast_mul, mul_inv]
    field_simp [hk_ne, hfac_ne]
    ring

/-- **Morozov–Shakirov differential trace formula for deformed Macaulay resultants**:
over any field `K` of characteristic `0`, for `1 ≤ n`, `1 ≤ k`, `1 ≤ d`, and homogeneous
degree-`k` forms `F : Fin n → MvPolynomial (Fin n) K`,
`PowerSeries.coeff d (-PowerSeries.logOf (deformResultant hn hk F))` equals
`(k : K) ^ n * morozovShakirovTrace k F d`. -/
theorem coeff_neg_logOf_deformResultant_eq_morozovShakirovTrace
    {K : Type*} [Field K] [CharZero K] {n k d : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hd : 1 ≤ d)
    {F : Fin n → MvPolynomial (Fin n) K} (hF : ∀ i, (F i).IsHomogeneous k) :
    PowerSeries.coeff d (-PowerSeries.logOf (deformResultant hn hk F)) =
      (k : K) ^ n * morozovShakirovTrace k F d := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simpa [pow_one] using coeff_neg_logOf_deformResultant_fin_one hk hd hF
    | succ m' =>
      have hm : 1 ≤ m' + 1 := Nat.succ_pos m'
      have hfbar : ∀ i : Fin (m' + 1),
          (MvPolynomial.killCompl (Fin.castSucc_injective (m' + 1))
            (F i.castSucc)).IsHomogeneous k :=
        fun i ↦ (hF i.castSucc).killCompl (Fin.castSucc_injective (m' + 1))
      rw [lhs_deformResultant_step hm hk hd hF, ih hm hfbar, ← morozovShakirovTrace_succ hk hF]

/-! ### Section 5: Shao–Qi–Hu Spectral Moment Trace Formula for Complex Hypermatrices -/

/-- **Shao–Qi–Hu spectral moment trace formula on `Fin n`**: for `1 ≤ n`, `2 ≤ r`, `1 ≤ d`, and
any order-`r` complex hypermatrix `A : Hypermatrix r (Fin n) ℂ`,
`A.spectralMoment d = ((r - 1 : ℂ) ^ (n - 1)) * A.shaoQiHuTraceSum d`. -/
theorem spectralMoment_eq_shaoQiHuTraceSum_fin {n r d : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r)
    (A : Hypermatrix r (Fin n) ℂ) (hd : 1 ≤ d) :
    A.spectralMoment d = ((r - 1 : ℂ) ^ (n - 1)) * A.shaoQiHuTraceSum d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ r by omega)
  have hk : 1 ≤ k := by omega
  rw [spectralMoment_eq_mul_coeff_neg_logOf_deformResultant hn hk hd A,
    coeff_neg_logOf_deformResultant_eq_morozovShakirovTrace hn hk hd
      (isHomogeneous_hypermatrixForm A),
    ← morozovShakirovTrace_hypermatrixForm_eq hk hd A]
  have hpow : (k : ℂ) ^ n = (k : ℂ) ^ (n - 1) * (k : ℂ) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  rw [hpow, Nat.cast_mul, show ((k + 1 : ℕ) : ℂ) - 1 = (k : ℂ) by push_cast; ring]
  ring

/-- **Shao–Qi–Hu spectral moment trace formula**: for any finite nonempty index type `V`, order
`r ≥ 2`, `A : Hypermatrix r V ℂ`, and degree `d ≥ 1`,
`A.spectralMoment d = ((r - 1 : ℂ) ^ (Fintype.card V - 1)) * A.shaoQiHuTraceSum d`. -/
theorem spectralMoment_eq_shaoQiHuTraceSum_proved
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {r : ℕ} (hr : 2 ≤ r)
    (A : Hypermatrix r V ℂ) {d : ℕ} (hd : 1 ≤ d) :
    A.spectralMoment d = ((r - 1 : ℂ) ^ (Fintype.card V - 1)) * A.shaoQiHuTraceSum d := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have hsm : (A.reindex e).spectralMoment d = A.spectralMoment d := by
    rw [spectralMoment_def, spectralMoment_def,
      show (A.reindex e).charpoly = A.charpoly from charpoly_reindex hr e A]
  rw [← hsm, ← shaoQiHuTraceSum_reindex e A d]
  exact spectralMoment_eq_shaoQiHuTraceSum_fin hn hr (A.reindex e) hd

end

end Hypermatrix
