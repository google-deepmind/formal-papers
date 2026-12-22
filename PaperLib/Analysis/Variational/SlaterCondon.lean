/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.LiebThirring.AtomicHamiltonian
public import PaperLib.Analysis.Variational.FiniteRankEnergy
public import PaperLib.Analysis.Variational.SpinProductIntegrals
public import PaperLib.Analysis.Variational.SlaterDeterminant

/-!
# The Slater–Condon Atomic Energy Identity and Rayleigh–Ritz Upper Bound

This module proves the exact Slater–Condon identity equating the atomic Hamiltonian expectation
value on a smooth compactly supported Slater determinant with the Hartree–Fock energy of its
rank-$N$ orthogonal projection, and deduces the Rayleigh–Ritz upper bound for
$E_{\mathrm{Q}}(q, Z)$.

## Main declarations

* `PaperLib.LiebThirring.re_inner_atomicCore_slaterDeterminant_eq_hartreeFockEnergy`: exact
  Slater–Condon atomic energy identity for smooth compactly supported orthonormal spin-orbitals.
* `PaperLib.LiebThirring.atomicGroundStateEnergy_le_hartreeFockEnergy_of_smooth_orthonormal`:
  Rayleigh–Ritz upper bound $E_{\mathrm{Q}}(q, Z) \le \mathcal{E}_Z^{\mathrm{HF}}(P_u)$ for
  any family of $Z$ smooth compactly supported orthonormal spin-orbitals.

## References

* J. C. Slater, *The theory of complex spectra*, Phys. Rev. **34** (1929), 1293–1322.
* E. U. Condon, *The theory of complex spectra*, Phys. Rev. **36** (1930), 1121–1133.
* E. H. Lieb, *Variational principle for many-fermion systems*, Phys. Rev. Lett. **46** (1981),
  457–459.
* E. H. Lieb and R. Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University
  Press (2010), Chapter 3.
* Heinz Siedentop, *On Csanyi's and Arias' Functional for Ground States Energy of Multi-Particle
  Fermion Systems: Asymptotics*, arXiv:2603.15301 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace LinearPMap ComplexConjugate
open LiebThirring

namespace PaperLib.LiebThirring

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

private lemma ae_of_restrict_top {P : R3 → Prop}
    (h : ∀ᵐ x ∂(volume.restrict ((⊤ : Opens R3) : Set R3)), P x) :
    ∀ᵐ x ∂(volume : Measure R3), P x := by
  simpa [Measure.restrict_univ] using h

private lemma ae_restrict_top_of {P : R3 → Prop}
    (h : ∀ᵐ x ∂(volume : Measure R3), P x) :
    ∀ᵐ x ∂(volume.restrict ((⊤ : Opens R3) : Set R3)), P x := by
  simpa [Measure.restrict_univ] using h

section SlaterCondon

private lemma coordProjCLM_contDiff {N : ℕ} (n : Fin N) :
    ContDiff ℝ ∞ (fun x : CoulombEigenfunction.Config N ↦ x n) :=
  (PiLp.proj (p := 2) (fun _ : Fin N ↦ R3) n : CoulombEigenfunction.Config N →L[ℝ] R3).contDiff

private lemma perm_eq_of_eq_on_compl_singleton {N : ℕ} {π ρ : Equiv.Perm (Fin N)} {n : Fin N}
    (h : ∀ m : Fin N, m ≠ n → π m = ρ m) : π = ρ := by
  refine Equiv.ext fun k ↦ ?_
  by_cases hk : k = n
  · subst hk
    by_contra hne
    have hmem : π k ∈ Finset.univ.image ρ := by
      rw [Finset.mem_image]
      exact ⟨ρ.symm (π k), Finset.mem_univ _, ρ.apply_symm_apply _⟩
    obtain ⟨m, -, hm⟩ := Finset.mem_image.mp hmem
    by_cases hmk : m = k
    · subst hmk; exact hne hm.symm
    · exact hmk (π.injective (hm.symm.trans (h m hmk).symm).symm)
  · exact h k hk

private lemma perm_eq_or_eq_mul_swap_of_eq_on_compl_pair {N : ℕ}
    {π ρ : Equiv.Perm (Fin N)} {m n : Fin N} (hmn : m ≠ n)
    (h : ∀ r : Fin N, r ≠ m ∧ r ≠ n → π r = ρ r) :
    ρ = π ∨ ρ = π * Equiv.swap m n := by
  have hmem_m : ρ m = π m ∨ ρ m = π n := by
    let k := π.symm (ρ m)
    by_cases hkm : k = m
    · left; exact (π.apply_symm_apply (ρ m)).symm.trans (congrArg π hkm)
    · by_cases hkn : k = n
      · right; exact (π.apply_symm_apply (ρ m)).symm.trans (congrArg π hkn)
      · exfalso
        have heq : ρ k = ρ m := (h k ⟨hkm, hkn⟩).symm.trans (π.apply_symm_apply (ρ m))
        exact hkm (ρ.injective heq)
  rcases hmem_m with hm_eq | hm_swap
  · left
    refine (perm_eq_of_eq_on_compl_singleton (n := n) fun r hr ↦ ?_).symm
    by_cases hrm : r = m
    · subst hrm; exact hm_eq.symm
    · exact h r ⟨hrm, hr⟩
  · right
    refine (perm_eq_of_eq_on_compl_singleton (n := n) fun r hr ↦ ?_).symm
    by_cases hrm : r = m
    · subst hrm; simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hm_swap]
    · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hrm hr]
      exact h r ⟨hrm, hr⟩

private lemma inner_eq_integral_u {q : ℕ}
    {u₁ u₂ : SpinSpace R3 q → ℂ} {φ₁ φ₂ : Lp ℂ 2 (spinMeasure R3 q)}
    (h₁ : (φ₁ : SpinSpace R3 q → ℂ) =ᵐ[spinMeasure R3 q] u₁)
    (h₂ : (φ₂ : SpinSpace R3 q → ℂ) =ᵐ[spinMeasure R3 q] u₂) :
    ∫ z : SpinSpace R3 q, starRingEnd ℂ (u₁ z) * u₂ z ∂spinMeasure R3 q = ⟪φ₁, φ₂⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h₁, h₂] with z hz1 hz2
  rw [hz1, hz2, RCLike.inner_apply']

private lemma integrable_conj_mul_u {N q : ℕ} {u : Fin N → SpinSpace R3 q → ℂ}
    (hu_cd : ∀ k σ, ContDiff ℝ ∞ (fun x : R3 ↦ u k (x, σ)))
    (hu_cpt : ∀ k σ, HasCompactSupport (fun x : R3 ↦ u k (x, σ)))
    (k₁ k₂ : Fin N) (σ : Fin q) :
    Integrable (fun y : R3 ↦ starRingEnd ℂ (u k₁ (y, σ)) * u k₂ (y, σ)) volume :=
  ((Complex.continuous_conj.comp (hu_cd k₁ σ).continuous).mul
    (hu_cd k₂ σ).continuous).integrable_of_hasCompactSupport
      ((hu_cpt k₁ σ).comp_left (map_zero _)).mul_right

private lemma sign_mul_self_eq_one {N : ℕ} (π : Equiv.Perm (Fin N)) :
    ((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

private lemma prod_split_pair {N : ℕ} {m n : Fin N} (hmn : m ≠ n) (f : Fin N → ℂ) :
    (∏ k : Fin N, f k) =
      f m * (f n * ∏ r : {r : Fin N // r ≠ m ∧ r ≠ n}, f r.val) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ m),
    ← Finset.mul_prod_erase (Finset.univ.erase m) f
      (Finset.mem_erase.mpr ⟨hmn.symm, Finset.mem_univ n⟩)]
  congr 2
  refine Finset.prod_bij (fun k hk ↦ ⟨k, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
      (Finset.mem_erase.mp hk).1⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun r _ ↦ ⟨r.val, Finset.mem_erase.mpr ⟨r.property.2,
        Finset.mem_erase.mpr ⟨r.property.1, Finset.mem_univ r.val⟩⟩, rfl⟩)
      (fun _ _ ↦ rfl)

private lemma slater_sq_expand {N q : ℕ} (u : Fin N → SpinSpace R3 q → ℂ)
    (p : ManyBodySpinConfig N q) :
    starRingEnd ℂ (slaterDeterminant u p) * slaterDeterminant u p =
      ((Nat.factorial N : ℝ)⁻¹ : ℂ) * ∑ π : Equiv.Perm (Fin N), ∑ ρ : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ)) *
          ∏ n : Fin N, (starRingEnd ℂ (u (π n) (p.1 n, p.2 n)) * u (ρ n) (p.1 n, p.2 n)) := by
  have hfac_pos : 0 < (Nat.factorial N : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hsqrt_sq : ((Real.sqrt (Nat.factorial N : ℝ))⁻¹ : ℂ) *
      ((Real.sqrt (Nat.factorial N : ℝ))⁻¹ : ℂ) = ((Nat.factorial N : ℝ)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hfac_pos.le, Complex.ofReal_inv]
  rw [slaterDeterminant_def]
  simp only [map_mul, map_inv₀, Complex.conj_ofReal, map_intCast, map_sum, map_prod]
  calc _ = (((Real.sqrt (Nat.factorial N : ℝ))⁻¹ : ℂ) *
          ((Real.sqrt (Nat.factorial N : ℝ))⁻¹ : ℂ)) *
        ((∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ) : ℂ) *
            ∏ n : Fin N, starRingEnd ℂ (u (π n) (p.1 n, p.2 n))) *
          (∑ ρ : Equiv.Perm (Fin N), ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
            ∏ n : Fin N, u (ρ n) (p.1 n, p.2 n))) := by ring
    _ = _ := by
        rw [hsqrt_sq, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun π _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [Finset.prod_mul_distrib]; ring

private lemma slater_sq_mul_oneBody {N q : ℕ} (u : Fin N → SpinSpace R3 q → ℂ)
    (n : Fin N) (w : R3 → ℂ) (p : ManyBodySpinConfig N q) :
    w (p.1 n) * starRingEnd ℂ (slaterDeterminant u p) * slaterDeterminant u p =
      ((Nat.factorial N : ℝ)⁻¹ : ℂ) * ∑ π : Equiv.Perm (Fin N), ∑ ρ : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ)) *
          ∏ m : Fin N, (if m = n then
            w (p.1 m) * (starRingEnd ℂ (u (π m) (p.1 m, p.2 m)) * u (ρ m) (p.1 m, p.2 m))
          else starRingEnd ℂ (u (π m) (p.1 m, p.2 m)) * u (ρ m) (p.1 m, p.2 m)) := by
  rw [mul_assoc, slater_sq_expand u p, ← mul_assoc, mul_comm (w (p.1 n)), mul_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [← mul_assoc, mul_comm (w (p.1 n)), mul_assoc]; congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n),
    ← Finset.mul_prod_erase Finset.univ (fun m ↦ if m = n then
      w (p.1 m) * (starRingEnd ℂ (u (π m) (p.1 m, p.2 m)) * u (ρ m) (p.1 m, p.2 m))
      else starRingEnd ℂ (u (π m) (p.1 m, p.2 m)) * u (ρ m) (p.1 m, p.2 m)) (Finset.mem_univ n)]
  have hprod_eq : (∏ m ∈ Finset.univ.erase n,
      (starRingEnd ℂ (u (π m) (p.1 m, p.2 m)) * u (ρ m) (p.1 m, p.2 m))) =
      ∏ m ∈ Finset.univ.erase n, if m = n then
        w (p.1 m) * (starRingEnd ℂ (u (π m) (p.1 m, p.2 m)) * u (ρ m) (p.1 m, p.2 m))
      else starRingEnd ℂ (u (π m) (p.1 m, p.2 m)) * u (ρ m) (p.1 m, p.2 m) :=
    Finset.prod_congr rfl fun m hm ↦ by simp [(Finset.mem_erase.mp hm).1]
  simp only [↓reduceIte, hprod_eq]; ring

private lemma slater_sq_mul_twoBody {N q : ℕ} (u : Fin N → SpinSpace R3 q → ℂ)
    {m n : Fin N} (hmn : m ≠ n) (c : ℂ) (p : ManyBodySpinConfig N q) :
    c * starRingEnd ℂ (slaterDeterminant u p) * slaterDeterminant u p =
      ((Nat.factorial N : ℝ)⁻¹ : ℂ) * ∑ π : Equiv.Perm (Fin N), ∑ ρ : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ)) *
          ((c * (starRingEnd ℂ (u (π m) (p.1 m, p.2 m)) * u (ρ m) (p.1 m, p.2 m)) *
            (starRingEnd ℂ (u (π n) (p.1 n, p.2 n)) * u (ρ n) (p.1 n, p.2 n))) *
            ∏ r : {r : Fin N // r ≠ m ∧ r ≠ n},
              (starRingEnd ℂ (u (π r.val) (p.1 r.val, p.2 r.val)) * u (ρ r.val)
                  (p.1 r.val, p.2 r.val))) := by
  rw [mul_assoc, slater_sq_expand u p, ← mul_assoc, mul_comm c, mul_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [← mul_assoc, mul_comm c, mul_assoc]; congr 1
  rw [prod_split_pair hmn (fun k ↦ starRingEnd ℂ (u (π k) (p.1 k, p.2 k)) * u (ρ k) (p.1 k, p.2 k))]
  ring

private lemma sum_perm_eval {N : ℕ} (f : Fin N → ℂ) :
    (∑ n : Fin N, ∑ π : Equiv.Perm (Fin N), f (π n)) =
      (Nat.factorial N : ℂ) * ∑ k : Fin N, f k := by
  rw [Finset.sum_comm]
  have hcomp (π : Equiv.Perm (Fin N)) : (∑ n : Fin N, f (π n)) = ∑ k : Fin N, f k :=
    Equiv.sum_comp π f
  simp_rw [hcomp, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, nsmul_eq_mul, Fintype.card_fin]

private def configOrthonormalBasis (N : ℕ) :
    OrthonormalBasis (Fin N × Fin 3) ℝ (CoulombEigenfunction.Config N) :=
  ((EuclideanSpace.basisFun (Fin (3 * N)) ℝ).map
    (CoulombEigenfunction.configEquivEuclidean N).symm).reindex
    (CoulombEigenfunction.configIndexEquiv N).symm

private lemma configOrthonormalBasis_apply {N : ℕ} (n : Fin N) (a : Fin 3) (i : Fin N) :
    configOrthonormalBasis N (n, a) i = if i = n then EuclideanSpace.single a 1 else 0 := by
  ext b
  simp only [configOrthonormalBasis, OrthonormalBasis.reindex_apply, OrthonormalBasis.map_apply,
    Equiv.symm_symm, CoulombEigenfunction.configEquivEuclidean_symm_apply,
    EuclideanSpace.basisFun_apply]
  change Pi.single (M := fun _ ↦ ℝ) (CoulombEigenfunction.configIndexEquiv N (n, a)) 1
    (CoulombEigenfunction.configIndexEquiv N (i, b)) = _
  by_cases hi : i = n
  · subst hi
    simp only [↓reduceIte]
    change Pi.single (M := fun _ ↦ ℝ) (CoulombEigenfunction.configIndexEquiv N (i, a)) 1
      (CoulombEigenfunction.configIndexEquiv N (i, b)) = Pi.single (M := fun _ ↦ ℝ) a 1 b
    by_cases hb : b = a <;>
      simp [hb, (CoulombEigenfunction.configIndexEquiv N).injective.eq_iff]
  · simp [hi,
      show CoulombEigenfunction.configIndexEquiv N (i, b) ≠
        CoulombEigenfunction.configIndexEquiv N (n, a) from
        fun h ↦ hi (congrArg Prod.fst ((CoulombEigenfunction.configIndexEquiv N).injective h))]

private lemma fderiv_prod_configOrthonormalBasis {N : ℕ} (g : Fin N → R3 → ℂ)
    (hg : ∀ m, ContDiff ℝ ∞ (g m)) (x : CoulombEigenfunction.Config N) (n : Fin N) (a : Fin 3) :
    fderiv ℝ (fun y : CoulombEigenfunction.Config N ↦ ∏ m : Fin N, g m (y m)) x
      (configOrthonormalBasis N (n, a)) =
      fderiv ℝ (g n) (x n) (EuclideanSpace.single a 1) *
        ∏ m ∈ Finset.univ.erase n, g m (x m) := by
  have hd (m : Fin N) : DifferentiableAt ℝ (fun y : CoulombEigenfunction.Config N ↦ g m (y m)) x :=
    ((hg m).differentiable (by simp) (x m)).comp x
      (PiLp.proj (p := 2) (fun _ : Fin N ↦ R3) m).differentiableAt
  have hf_prod := fderiv_finsetProd (u := Finset.univ)
    (g := fun m (y : CoulombEigenfunction.Config N) ↦ g m (y m)) (x := x) fun m _ ↦ hd m
  have happ := congrArg (fun L : CoulombEigenfunction.Config N →L[ℝ] ℂ ↦
    L (configOrthonormalBasis N (n, a))) hf_prod
  rw [happ]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single n]
  · have hcomp : HasFDerivAt (fun y : CoulombEigenfunction.Config N ↦ g n (y n))
        ((fderiv ℝ (g n) (x n)).comp (PiLp.proj (p := 2) (fun _ : Fin N ↦ R3) n)) x :=
      ((hg n).differentiable (by simp) (x n)).hasFDerivAt.comp x
        (PiLp.proj (p := 2) (fun _ : Fin N ↦ R3) n).hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    change (∏ j ∈ Finset.univ.erase n, g j (x j)) *
        fderiv ℝ (g n) (x n) (configOrthonormalBasis N (n, a) n) = _
    rw [configOrthonormalBasis_apply n a n]; simp [mul_comm]
  · intro m _ hmn
    have hcomp : HasFDerivAt (fun y : CoulombEigenfunction.Config N ↦ g m (y m))
        ((fderiv ℝ (g m) (x m)).comp (PiLp.proj (p := 2) (fun _ : Fin N ↦ R3) m)) x :=
      ((hg m).differentiable (by simp) (x m)).hasFDerivAt.comp x
        (PiLp.proj (p := 2) (fun _ : Fin N ↦ R3) m).hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    change (∏ j ∈ Finset.univ.erase m, g j (x j)) *
        fderiv ℝ (g m) (x m) (configOrthonormalBasis N (n, a) m) = 0
    rw [configOrthonormalBasis_apply n a m]; simp [hmn]
  · intro h; exact absurd (Finset.mem_univ n) h

private lemma dirichletEnergy_ofSmoothCompactSupport {f : R3 → ℂ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_cpt : HasCompactSupport f) :
    let w := TauCeti.W12Complex.ofSmoothCompactSupport (mu := (volume : Measure R3)) (Omega := ⊤)
      hf_cd hf_cpt
    (w12ToL2 w : R3 → ℂ) =ᵐ[volume] f ∧
      dirichletEnergy w =
        ∑ a : Fin 3, ∫ x : R3, ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2 := by
  intro w
  have hv_ae := (w12ToL2_apply_ae w).trans
    (ae_of_restrict_top (TauCeti.W12Complex.value_ofSmoothCompactSupport_ae
      (mu := (volume : Measure R3)) (Omega := (⊤ : Opens R3)) hf_cd hf_cpt))
  refine ⟨hv_ae, ?_⟩
  let fRe : R3 → ℝ := fun x ↦ (f x).re
  let fIm : R3 → ℝ := fun x ↦ (f x).im
  have hfRe_cd : ContDiff ℝ 1 fRe := (Complex.reCLM.contDiff.comp hf_cd).of_le (by simp)
  have hfIm_cd : ContDiff ℝ 1 fIm := (Complex.imCLM.contDiff.comp hf_cd).of_le (by simp)
  have hfRe_cpt : HasCompactSupport fRe := hf_cpt.comp_left (map_zero Complex.reCLM)
  have hfIm_cpt : HasCompactSupport fIm := hf_cpt.comp_left (map_zero Complex.imCLM)
  have hre_val : (TauCeti.W1p.value w.re : R3 → ℝ) =ᵐ[volume] fRe := by
    filter_upwards [ae_of_restrict_top (TauCeti.W12Complex.re_value_apply_ae w),
      ae_of_restrict_top (TauCeti.W12Complex.value_ofSmoothCompactSupport_ae
        (mu := (volume : Measure R3)) (Omega := (⊤ : Opens R3)) hf_cd hf_cpt)] with x h1 h2
    rw [← h1, h2]
  have him_val : (TauCeti.W1p.value w.im : R3 → ℝ) =ᵐ[volume] fIm := by
    filter_upwards [ae_of_restrict_top (TauCeti.W12Complex.im_value_apply_ae w),
      ae_of_restrict_top (TauCeti.W12Complex.value_ofSmoothCompactSupport_ae
        (mu := (volume : Measure R3)) (Omega := (⊤ : Opens R3)) hf_cd hf_cpt)] with x h1 h2
    rw [← h1, h2]
  obtain ⟨wRe, hwRe_val, hwRe_grad, -, -⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasCompactSupport
      (mu := (volume : Measure R3)) (p := 2) hfRe_cd hfRe_cpt
  obtain ⟨wIm, hwIm_val, hwIm_grad, -, -⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasCompactSupport
      (mu := (volume : Measure R3)) (p := 2) hfIm_cd hfIm_cpt
  have hgradRe : (TauCeti.W12Complex.gradRe w : R3 → R3) =ᵐ[volume] gradient fRe := by
    rw [TauCeti.W12Complex.gradRe_def,
      TauCeti.W1p.ext_value (Lp.ext (ae_restrict_top_of (hre_val.trans hwRe_val.symm)))]
    exact hwRe_grad
  have hgradIm : (TauCeti.W12Complex.gradIm w : R3 → R3) =ᵐ[volume] gradient fIm := by
    rw [TauCeti.W12Complex.gradIm_def,
      TauCeti.W1p.ext_value (Lp.ext (ae_restrict_top_of (him_val.trans hwIm_val.symm)))]
    exact hwIm_grad
  rw [dirichletEnergy_eq_integral w]
  have hpt : (fun x : R3 ↦ ‖TauCeti.W12Complex.gradRe w x‖ ^ 2 +
      ‖TauCeti.W12Complex.gradIm w x‖ ^ 2) =ᵐ[volume]
      fun x : R3 ↦ ∑ a : Fin 3, ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2 := by
    filter_upwards [hgradRe, hgradIm] with x h1 h2
    rw [h1, h2]
    have hnormRe : ‖gradient fRe x‖ ^ 2 =
        ∑ a : Fin 3, (fderiv ℝ fRe x (EuclideanSpace.single a 1)) ^ 2 := by
      have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_norm_inner_right (gradient fRe x)
      rw [← h]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [EuclideanSpace.basisFun_apply, real_inner_comm, inner_gradient_left,
        Real.norm_eq_abs, sq_abs]
    have hnormIm : ‖gradient fIm x‖ ^ 2 =
        ∑ a : Fin 3, (fderiv ℝ fIm x (EuclideanSpace.single a 1)) ^ 2 := by
      have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_norm_inner_right (gradient fIm x)
      rw [← h]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [EuclideanSpace.basisFun_apply, real_inner_comm, inner_gradient_left,
        Real.norm_eq_abs, sq_abs]
    rw [hnormRe, hnormIm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hdf := (hf_cd.differentiable (by simp) x).hasFDerivAt
    have hdRe : fderiv ℝ fRe x (EuclideanSpace.single a 1) =
        (fderiv ℝ f x (EuclideanSpace.single a 1)).re := by
      have h := (Complex.reCLM.hasFDerivAt.comp x hdf).fderiv
      exact congrArg (fun L : R3 →L[ℝ] ℝ ↦ L (EuclideanSpace.single a 1)) h
    have hdIm : fderiv ℝ fIm x (EuclideanSpace.single a 1) =
        (fderiv ℝ f x (EuclideanSpace.single a 1)).im := by
      have h := (Complex.imCLM.hasFDerivAt.comp x hdf).fderiv
      exact congrArg (fun L : R3 →L[ℝ] ℝ ↦ L (EuclideanSpace.single a 1)) h
    rw [hdRe, hdIm, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [integral_congr_ae hpt, integral_finsetSum Finset.univ fun a _ ↦ ?_]
  exact ((continuous_pow 2).comp (continuous_norm.comp
    ((ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single a 1)).continuous.comp
      (hf_cd.continuous_fderiv (by simp))))).integrable_of_hasCompactSupport
        ((hf_cpt.fderiv ℝ).comp_left
          (g := fun L : R3 →L[ℝ] ℂ ↦ ‖L (EuclideanSpace.single a 1)‖ ^ 2) (by simp))

private lemma slater_oneBody_expectation {N q : ℕ}
    {u : Fin N → SpinSpace R3 q → ℂ}
    (hu_cd : ∀ k σ, ContDiff ℝ ∞ (fun x : R3 ↦ u k (x, σ)))
    (hu_cpt : ∀ k σ, HasCompactSupport (fun x : R3 ↦ u k (x, σ)))
    {φ : Fin N → Lp ℂ 2 (spinMeasure R3 q)}
    (hφ_ae : ∀ k, (φ k : SpinSpace R3 q → ℂ) =ᵐ[spinMeasure R3 q] u k)
    (hφ_orth : Orthonormal ℂ φ) (n : Fin N)
    (K : Fin N → Fin N → SpinSpace R3 q → ℂ)
    (hK_int : ∀ k₁ k₂ σ, Integrable (fun y : R3 ↦ K k₁ k₂ (y, σ)) volume) :
    let F (π ρ : Equiv.Perm (Fin N)) (m : Fin N) (z : SpinSpace R3 q) : ℂ :=
      if m = n then K (π m) (ρ m) z else starRingEnd ℂ (u (π m) z) * u (ρ m) z
    (∫ p : ManyBodySpinConfig N q,
      ((Nat.factorial N : ℝ)⁻¹ : ℂ) * ∑ π : Equiv.Perm (Fin N), ∑ ρ : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ)) *
          ∏ m : Fin N, F π ρ m (p.1 m, p.2 m) ∂manyBodyMeasure N q) =
      ((Nat.factorial N : ℝ)⁻¹ : ℂ) * ∑ π : Equiv.Perm (Fin N),
        ∑ σ : Fin q, ∫ y : R3, K (π n) (π n) (y, σ) := by
  intro F
  have hF_int (π ρ : Equiv.Perm (Fin N)) (m : Fin N) (σ : Fin q) :
      Integrable (fun y : R3 ↦ F π ρ m (y, σ)) volume := by
    dsimp only [F]; split_ifs
    · exact hK_int (π m) (ρ m) σ
    · exact integrable_conj_mul_u hu_cd hu_cpt (π m) (ρ m) σ
  have hint_pair (π ρ : Equiv.Perm (Fin N)) :
      Integrable (fun p : ManyBodySpinConfig N q ↦
          (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ)) *
            ∏ m : Fin N, F π ρ m (p.1 m, p.2 m)) (manyBodyMeasure N q) :=
    (integrable_manyBodyMeasure_of_forall fun s ↦
      integrable_config_prod fun m ↦ hF_int π ρ m (s m)).const_mul _
  rw [integral_const_mul,
    integral_finsetSum Finset.univ fun π _ ↦ integrable_finsetSum Finset.univ fun ρ _ ↦
      hint_pair π ρ]
  congr 1; refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun ρ _ ↦ hint_pair π ρ]
  have hterm (ρ : Equiv.Perm (Fin N)) :
      (∫ p, (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ)) *
          ∏ m : Fin N, F π ρ m (p.1 m, p.2 m) ∂manyBodyMeasure N q) =
        if ρ = π then ∑ σ : Fin q, ∫ y : R3, K (π n) (π n) (y, σ) else 0 := by
    rw [integral_const_mul, integral_manyBody_prod (hF_int π ρ),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n)]
    by_cases hρπ : ρ = π
    · subst hρπ
      have hrest : (∏ m ∈ Finset.univ.erase n,
          ∫ z : SpinSpace R3 q, F ρ ρ m z ∂spinMeasure R3 q) = 1 :=
        Finset.prod_eq_one fun m hm ↦ by
          simp only [F, (Finset.mem_erase.mp hm).1, ↓reduceIte]
          rw [inner_eq_integral_u (hφ_ae (ρ m)) (hφ_ae (ρ m)),
            inner_self_eq_norm_sq_to_K, hφ_orth.1 (ρ m)]; simp
      simp only [↓reduceIte, hrest, mul_one, sign_mul_self_eq_one, one_mul, F]
      exact integral_spinMeasure _ (integrable_spinMeasure_of_forall fun σ ↦ hK_int (ρ n) (ρ n) σ)
    · have hex : ∃ m : Fin N, m ≠ n ∧ π m ≠ ρ m := by
        by_contra hall; push Not at hall
        exact hρπ (perm_eq_of_eq_on_compl_singleton hall).symm
      obtain ⟨m, hmn, hne⟩ := hex
      have hrest : (∏ j ∈ Finset.univ.erase n,
          ∫ z : SpinSpace R3 q, F π ρ j z ∂spinMeasure R3 q) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmn, Finset.mem_univ m⟩) ?_
        simp only [F, hmn, ↓reduceIte]
        rw [inner_eq_integral_u (hφ_ae (π m)) (hφ_ae (ρ m)), hφ_orth.2 hne]
      simp [hρπ, hrest]
  simp_rw [hterm]; simp

private lemma slater_kinetic_eq {N q : ℕ}
    {u : Fin N → SpinSpace R3 q → ℂ}
    (hu_cd : ∀ k σ, ContDiff ℝ ∞ (fun x : R3 ↦ u k (x, σ)))
    (hu_cpt : ∀ k σ, HasCompactSupport (fun x : R3 ↦ u k (x, σ)))
    {φ : Fin N → Lp ℂ 2 (spinMeasure R3 q)}
    (hφ_ae : ∀ k, (φ k : SpinSpace R3 q → ℂ) =ᵐ[spinMeasure R3 q] u k)
    (hφ_orth : Orthonormal ℂ φ)
    {w : Fin N → Fin q → TauCeti.W12Complex (volume : Measure R3) ⊤}
    (hw_dir : ∀ k σ, dirichletEnergy (w k σ) =
      ∑ a : Fin 3, ∫ x : R3,
        ‖fderiv ℝ (fun y : R3 ↦ u k (y, σ)) x (EuclideanSpace.single a 1)‖ ^ 2) :
    (∑ s : Fin N → Fin q, (1 / 2 : ℂ) *
      ∑ i : Fin N × Fin 3, ∫ x : CoulombEigenfunction.Config N,
        starRingEnd ℂ (fderiv ℝ (fun y ↦ slaterDeterminant u (y, s)) x
          (configOrthonormalBasis N i)) *
        fderiv ℝ (fun y ↦ slaterDeterminant u (y, s)) x (configOrthonormalBasis N i)).re =
      (1 / 2 : ℝ) * ∑ k : Fin N, ∑ σ : Fin q, dirichletEnergy (w k σ) := by
  have hsqrt_sq : ((Real.sqrt (Nat.factorial N : ℝ))⁻¹ : ℂ) *
      ((Real.sqrt (Nat.factorial N : ℝ))⁻¹ : ℂ) = ((Nat.factorial N : ℝ)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg (Nat.factorial N)), Complex.ofReal_inv]
  have hfd_slater (s : Fin N → Fin q) (x : CoulombEigenfunction.Config N) (n : Fin N) (a : Fin 3) :
      fderiv ℝ (fun y : CoulombEigenfunction.Config N ↦ slaterDeterminant u (y, s)) x
        (configOrthonormalBasis N (n, a)) =
        ((Real.sqrt (Nat.factorial N : ℝ))⁻¹ : ℂ) *
          ∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ) : ℂ) *
            (fderiv ℝ (fun y : R3 ↦ u (π n) (y, s n)) (x n) (EuclideanSpace.single a 1) *
              ∏ m ∈ Finset.univ.erase n, u (π m) (x m, s m)) := by
    have hfun : (fun y : CoulombEigenfunction.Config N ↦ slaterDeterminant u (y, s)) =
        ((Real.sqrt (Nat.factorial N : ℝ))⁻¹ : ℂ) • fun y ↦
          ∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ) : ℂ) •
            ∏ m : Fin N, u (π m) (y m, s m) := by
      ext y; simp [slaterDeterminant_def, smul_eq_mul]
    have hd_prod (π : Equiv.Perm (Fin N)) :
        DifferentiableAt ℝ (fun y : CoulombEigenfunction.Config N ↦
          ∏ m : Fin N, u (π m) (y m, s m)) x :=
      (contDiff_prod fun m _ ↦ (hu_cd (π m) (s m)).comp (coordProjCLM_contDiff m)).differentiable
        (by simp) x
    have hsum_d : HasFDerivAt (fun y : CoulombEigenfunction.Config N ↦
          ∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ) : ℂ) •
            ∏ m : Fin N, u (π m) (y m, s m))
        (∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ) : ℂ) •
          fderiv ℝ (fun y : CoulombEigenfunction.Config N ↦ ∏ m : Fin N, u (π m) (y m, s m)) x)
        x :=
      HasFDerivAt.fun_sum fun π _ ↦
        (hd_prod π).hasFDerivAt.const_smul (((Equiv.Perm.sign π : ℤ) : ℂ))
    rw [hfun, (hsum_d.const_smul _).fderiv, smul_apply, smul_eq_mul, sum_apply]
    refine congrArg _ (Finset.sum_congr rfl fun π _ ↦ ?_)
    rw [smul_apply, smul_eq_mul,
      fderiv_prod_configOrthonormalBasis (fun m y ↦ u (π m) (y, s m)) (fun m ↦ hu_cd (π m) (s m))]
  have h1 : (∑ s : Fin N → Fin q, (1 / 2 : ℂ) *
      ∑ i : Fin N × Fin 3, ∫ x : CoulombEigenfunction.Config N,
        starRingEnd ℂ (fderiv ℝ (fun y ↦ slaterDeterminant u (y, s)) x
          (configOrthonormalBasis N i)) *
        fderiv ℝ (fun y ↦ slaterDeterminant u (y, s)) x (configOrthonormalBasis N i)) =
      (1 / 2 : ℂ) * ∑ n : Fin N, ∑ a : Fin 3,
        ∑ s : Fin N → Fin q, ∫ x : CoulombEigenfunction.Config N,
          starRingEnd ℂ (fderiv ℝ (fun y ↦ slaterDeterminant u (y, s)) x
            (configOrthonormalBasis N (n, a))) *
          fderiv ℝ (fun y ↦ slaterDeterminant u (y, s)) x (configOrthonormalBasis N (n, a)) := by
    rw [← Finset.mul_sum, Finset.sum_comm, Fintype.sum_prod_type]
  rw [h1]
  have hna (n : Fin N) (a : Fin 3) :
      (∑ s : Fin N → Fin q, ∫ x : CoulombEigenfunction.Config N,
          starRingEnd ℂ (fderiv ℝ (fun y ↦ slaterDeterminant u (y, s)) x
            (configOrthonormalBasis N (n, a))) *
          fderiv ℝ (fun y ↦ slaterDeterminant u (y, s)) x (configOrthonormalBasis N (n, a))) =
        ((Nat.factorial N : ℝ)⁻¹ : ℂ) * ∑ π : Equiv.Perm (Fin N), ∑ σ : Fin q, ∫ y : R3,
          ((‖fderiv ℝ (fun z : R3 ↦ u (π n) (z, σ)) y
            (EuclideanSpace.single a 1)‖ ^ 2 : ℝ) : ℂ) := by
    let D (k : Fin N) (z : SpinSpace R3 q) : ℂ :=
      fderiv ℝ (fun y : R3 ↦ u k (y, z.2)) z.1 (EuclideanSpace.single a 1)
    let K (k₁ k₂ : Fin N) (z : SpinSpace R3 q) : ℂ := starRingEnd ℂ (D k₁ z) * D k₂ z
    have hD_cd (k : Fin N) (σ : Fin q) : ContDiff ℝ ∞ (fun y : R3 ↦ D k (y, σ)) := by
      change ContDiff ℝ ∞ ((ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single a 1)) ∘
        fderiv ℝ (fun y : R3 ↦ u k (y, σ)))
      exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single a 1)).contDiff.comp
        ((hu_cd k σ).fderiv_right (m := ∞) (by simp))
    have hD_cpt (k : Fin N) (σ : Fin q) : HasCompactSupport (fun y : R3 ↦ D k (y, σ)) :=
      ((hu_cpt k σ).fderiv ℝ).comp_left
        (g := ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single a 1)) (map_zero _)
    have hK_int (k₁ k₂ : Fin N) (σ : Fin q) : Integrable (fun y : R3 ↦ K k₁ k₂ (y, σ)) volume :=
      ((Complex.continuous_conj.comp (hD_cd k₁ σ).continuous).mul
        (hD_cd k₂ σ).continuous).integrable_of_hasCompactSupport
          ((hD_cpt k₁ σ).comp_left (map_zero _)).mul_right
    let F (π ρ : Equiv.Perm (Fin N)) (m : Fin N) (z : SpinSpace R3 q) : ℂ :=
      if m = n then K (π m) (ρ m) z else starRingEnd ℂ (u (π m) z) * u (ρ m) z
    have hpt (s : Fin N → Fin q) (x : CoulombEigenfunction.Config N) :
        starRingEnd ℂ (fderiv ℝ (fun y ↦ slaterDeterminant u (y, s)) x
            (configOrthonormalBasis N (n, a))) *
          fderiv ℝ (fun y ↦ slaterDeterminant u (y, s)) x (configOrthonormalBasis N (n, a)) =
          ((Nat.factorial N : ℝ)⁻¹ : ℂ) * ∑ π : Equiv.Perm (Fin N), ∑ ρ : Equiv.Perm (Fin N),
            (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ)) *
              ∏ m : Fin N, F π ρ m (x m, s m) := by
      rw [hfd_slater s x n a]
      simp only [map_mul, map_inv₀, Complex.conj_ofReal, map_intCast, map_sum, map_prod]
      calc _ = (((Real.sqrt (Nat.factorial N : ℝ))⁻¹ : ℂ) *
              ((Real.sqrt (Nat.factorial N : ℝ))⁻¹ : ℂ)) *
            ((∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ) : ℂ) *
                (starRingEnd ℂ (D (π n) (x n, s n)) *
                  ∏ m ∈ Finset.univ.erase n, starRingEnd ℂ (u (π m) (x m, s m)))) *
              (∑ ρ : Equiv.Perm (Fin N), ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
                (D (ρ n) (x n, s n) *
                  ∏ m ∈ Finset.univ.erase n, u (ρ m) (x m, s m)))) := by ring
        _ = _ := by
            rw [hsqrt_sq, Finset.sum_mul]; congr 1
            refine Finset.sum_congr rfl fun π _ ↦ ?_; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ρ _ ↦ ?_
            have hprod : ∏ m : Fin N, F π ρ m (x m, s m) =
                K (π n) (ρ n) (x n, s n) *
                  ∏ m ∈ Finset.univ.erase n,
                    (starRingEnd ℂ (u (π m) (x m, s m)) * u (ρ m) (x m, s m)) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n)]
              exact congrArg₂ (· * ·) (by simp [F])
                (Finset.prod_congr rfl fun m hm ↦ by simp [F, (Finset.mem_erase.mp hm).1])
            rw [hprod, Finset.prod_mul_distrib]; dsimp only [K]; ring
    have hint_tot : Integrable (fun p : ManyBodySpinConfig N q ↦
        ((Nat.factorial N : ℝ)⁻¹ : ℂ) * ∑ π : Equiv.Perm (Fin N), ∑ ρ : Equiv.Perm (Fin N),
          (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ)) *
            ∏ m : Fin N, F π ρ m (p.1 m, p.2 m)) (manyBodyMeasure N q) :=
      (integrable_finsetSum Finset.univ fun π _ ↦ integrable_finsetSum Finset.univ fun ρ _ ↦
        (integrable_manyBodyMeasure_of_forall fun s ↦
          integrable_config_prod (f := fun m y ↦ F π ρ m (y, s m)) fun m ↦ by
            dsimp only [F]; split_ifs
            · exact hK_int (π m) (ρ m) (s m)
            · exact integrable_conj_mul_u hu_cd hu_cpt (π m) (ρ m) (s m)).const_mul _).const_mul _
    simp_rw [hpt]
    rw [← integral_manyBodyMeasure hint_tot,
      slater_oneBody_expectation hu_cd hu_cpt hφ_ae hφ_orth n K hK_int]
    refine congrArg _ (Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun σ _ ↦
      integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only [K, D]; rw [Complex.conj_mul', Complex.ofReal_pow]))
  simp_rw [hna, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : ((Nat.factorial N : ℝ)⁻¹ : ℂ) *
      (∑ a : Fin 3, ∑ n : Fin N, ∑ π : Equiv.Perm (Fin N), ∑ σ : Fin q, ∫ y : R3,
        ((‖fderiv ℝ (fun z : R3 ↦ u (π n) (z, σ)) y (EuclideanSpace.single a 1)‖ ^ 2 : ℝ) : ℂ)) =
      ((∑ k : Fin N, ∑ σ : Fin q, dirichletEnergy (w k σ) : ℝ) : ℂ) := by
    have hperm (a : Fin 3) :
        (∑ n : Fin N, ∑ π : Equiv.Perm (Fin N), ∑ σ : Fin q, ∫ y : R3,
          ((‖fderiv ℝ (fun z : R3 ↦ u (π n) (z, σ)) y (EuclideanSpace.single a 1)‖ ^ 2 : ℝ) : ℂ)) =
        (Nat.factorial N : ℂ) * ∑ k : Fin N, ∑ σ : Fin q, ∫ y : R3,
          ((‖fderiv ℝ (fun z : R3 ↦ u k (z, σ)) y (EuclideanSpace.single a 1)‖ ^ 2 : ℝ) : ℂ) :=
      sum_perm_eval (f := fun k ↦ ∑ σ : Fin q, ∫ y : R3,
        ((‖fderiv ℝ (fun z : R3 ↦ u k (z, σ)) y (EuclideanSpace.single a 1)‖ ^ 2 : ℝ) : ℂ))
    simp_rw [hperm, ← Finset.mul_sum]
    have hne : (Nat.factorial N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    rw [← mul_assoc, Complex.ofReal_natCast, inv_mul_cancel₀ hne, one_mul,
      Finset.sum_comm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hw_dir k σ, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ integral_ofReal
  rw [hswap, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul,
    Complex.ofReal_re]

private lemma integrable_nuc_u {N q : ℕ}
    {u : Fin N → SpinSpace R3 q → ℂ}
    (hu_cd : ∀ k σ, ContDiff ℝ ∞ (fun x : R3 ↦ u k (x, σ)))
    (hu_cpt : ∀ k σ, HasCompactSupport (fun x : R3 ↦ u k (x, σ)))
    (k₁ k₂ : Fin N) (σ : Fin q) :
    Integrable (fun y : R3 ↦ ((1 / ‖y‖ : ℝ) : ℂ) *
      (starRingEnd ℂ (u k₁ (y, σ)) * u k₂ (y, σ))) volume := by
  have hloc : LocallyIntegrable (fun y : R3 ↦ (1 / ‖y‖ : ℝ)) volume := by
    simpa using CoulombEigenfunction.locallyIntegrable_inv_norm_sub (0 : R3)
  refine (hloc.integrable_smul_right_of_hasCompactSupport
    ((Complex.continuous_conj.comp (hu_cd k₁ σ).continuous).mul (hu_cd k₂ σ).continuous)
    (((hu_cpt k₁ σ).comp_left (map_zero _)).mul_right)).congr
    (ae_of_all _ fun y ↦ by simp [Complex.real_smul])

private lemma integrable_coulomb_u {N q : ℕ}
    {u : Fin N → SpinSpace R3 q → ℂ}
    (hu_cd : ∀ k σ, ContDiff ℝ ∞ (fun x : R3 ↦ u k (x, σ)))
    (hu_cpt : ∀ k σ, HasCompactSupport (fun x : R3 ↦ u k (x, σ)))
    (k₁ k₂ k₃ k₄ : Fin N) (σ τ : Fin q) :
    Integrable (fun xy : R3 × R3 ↦
        ((1 / ‖xy.1 - xy.2‖ : ℝ) : ℂ) *
          (starRingEnd ℂ (u k₁ (xy.1, σ)) * u k₂ (xy.1, σ)) *
          (starRingEnd ℂ (u k₃ (xy.2, τ)) * u k₄ (xy.2, τ)))
      ((volume : Measure R3).prod volume) := by
  have hex_w : ∃ w : Fin N → Fin q → TauCeti.W12Complex (volume : Measure R3) ⊤,
      ∀ k s, (w12ToL2 (w k s) : R3 → ℂ) =ᵐ[volume] fun x ↦ u k (x, s) :=
    ⟨fun k s ↦ TauCeti.W12Complex.ofSmoothCompactSupport (mu := (volume : Measure R3)) (Omega := ⊤)
        (hu_cd k s) (hu_cpt k s),
     fun k s ↦ (dirichletEnergy_ofSmoothCompactSupport (hu_cd k s) (hu_cpt k s)).1⟩
  obtain ⟨w, hw_ae⟩ := hex_w
  have hpair_u (a b : Fin N) :
      Integrable (fun xy : R3 × R3 ↦
          (‖u a (xy.1, σ)‖ ^ 2 * ‖u b (xy.2, τ)‖ ^ 2) / ‖xy.1 - xy.2‖)
        ((volume : Measure R3).prod volume) := by
    have hsm : StronglyMeasurable (fun xy : R3 × R3 ↦
        (‖u a (xy.1, σ)‖ ^ 2 * ‖u b (xy.2, τ)‖ ^ 2) / ‖xy.1 - xy.2‖) :=
      (((((hu_cd a σ).continuous.comp continuous_fst).norm.pow 2).mul
        (((hu_cd b τ).continuous.comp continuous_snd).norm.pow 2)).measurable.div
        (continuous_fst.sub continuous_snd).norm.measurable).stronglyMeasurable
    rw [integrable_prod_iff' hsm.aestronglyMeasurable]
    have hinner (y : R3) :
        Integrable (fun x : R3 ↦ (‖u a (x, σ)‖ ^ 2 * ‖u b (y, τ)‖ ^ 2) / ‖x - y‖) volume ∧
          (∫ x : R3, ‖(‖u a (x, σ)‖ ^ 2 * ‖u b (y, τ)‖ ^ 2) / ‖x - y‖‖) ≤
            (4 * dirichletEnergy (w a σ) + (1 / 4 : ℝ) * ‖w12ToL2 (w a σ)‖ ^ 2) *
              ‖u b (y, τ)‖ ^ 2 := by
      have hh := integrable_and_integral_div_norm_w12Complex_le y one_pos (w a σ)
      have hae : (fun x : R3 ↦ (‖u a (x, σ)‖ ^ 2 * ‖u b (y, τ)‖ ^ 2) / ‖x - y‖) =ᵐ[volume]
          fun x : R3 ↦ (‖w12ToL2 (w a σ) x‖ ^ 2 / ‖x - y‖) * ‖u b (y, τ)‖ ^ 2 := by
        filter_upwards [hw_ae a σ] with x hx
        rw [hx]; ring
      refine ⟨(hh.1.mul_const _).congr hae.symm, ?_⟩
      have hnn : ∀ x : R3, ‖(‖u a (x, σ)‖ ^ 2 * ‖u b (y, τ)‖ ^ 2) / ‖x - y‖‖ =
          (‖u a (x, σ)‖ ^ 2 * ‖u b (y, τ)‖ ^ 2) / ‖x - y‖ := fun _ ↦
        Real.norm_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (norm_nonneg _))
      simp_rw [hnn]
      rw [integral_congr_ae hae, integral_mul_const]
      exact mul_le_mul_of_nonneg_right (by simpa using hh.2) (sq_nonneg _)
    refine ⟨ae_of_all _ fun y ↦ (hinner y).1, ?_⟩
    have hdom : Integrable (fun y : R3 ↦
        (4 * dirichletEnergy (w a σ) + (1 / 4 : ℝ) * ‖w12ToL2 (w a σ)‖ ^ 2) *
          ‖u b (y, τ)‖ ^ 2) volume :=
      (((continuous_pow 2).comp (hu_cd b τ).continuous.norm).integrable_of_hasCompactSupport
        ((hu_cpt b τ).comp_left (g := fun z : ℂ ↦ ‖z‖ ^ 2) (by simp))).const_mul _
    refine hdom.mono' hsm.norm.integral_prod_left'.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact (hinner y).2
  have hdom := (((hpair_u k₁ k₃).add (hpair_u k₁ k₄)).add
    ((hpair_u k₂ k₃).add (hpair_u k₂ k₄))).const_mul (1 / 4 : ℝ)
  have hm1 : AEStronglyMeasurable (fun xy : R3 × R3 ↦ ((1 / ‖xy.1 - xy.2‖ : ℝ) : ℂ))
      ((volume : Measure R3).prod volume) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((aemeasurable_const.div
        (continuous_fst.sub continuous_snd).norm.aemeasurable).aestronglyMeasurable)
  have hm2 : AEStronglyMeasurable (fun xy : R3 × R3 ↦
      starRingEnd ℂ (u k₁ (xy.1, σ)) * u k₂ (xy.1, σ))
      ((volume : Measure R3).prod volume) :=
    ((Complex.continuous_conj.comp ((hu_cd k₁ σ).continuous.comp continuous_fst)).mul
      ((hu_cd k₂ σ).continuous.comp continuous_fst)).aestronglyMeasurable
  have hm3 : AEStronglyMeasurable (fun xy : R3 × R3 ↦
      starRingEnd ℂ (u k₃ (xy.2, τ)) * u k₄ (xy.2, τ))
      ((volume : Measure R3).prod volume) :=
    ((Complex.continuous_conj.comp ((hu_cd k₃ τ).continuous.comp continuous_snd)).mul
      ((hu_cd k₄ τ).continuous.comp continuous_snd)).aestronglyMeasurable
  refine hdom.mono' ((hm1.mul hm2).mul hm3) (ae_of_all _ fun xy ↦ ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg zero_le_one (norm_nonneg _)),
    Complex.norm_conj, Complex.norm_conj, mul_assoc]
  have h12 : ‖u k₁ (xy.1, σ)‖ * ‖u k₂ (xy.1, σ)‖ ≤
      (1 / 2 : ℝ) * (‖u k₁ (xy.1, σ)‖ ^ 2 + ‖u k₂ (xy.1, σ)‖ ^ 2) := by
    nlinarith [sq_nonneg (‖u k₁ (xy.1, σ)‖ - ‖u k₂ (xy.1, σ)‖)]
  have h34 : ‖u k₃ (xy.2, τ)‖ * ‖u k₄ (xy.2, τ)‖ ≤
      (1 / 2 : ℝ) * (‖u k₃ (xy.2, τ)‖ ^ 2 + ‖u k₄ (xy.2, τ)‖ ^ 2) := by
    nlinarith [sq_nonneg (‖u k₃ (xy.2, τ)‖ - ‖u k₄ (xy.2, τ)‖)]
  have hprod := mul_le_mul h12 h34 (by positivity) (by positivity)
  have hdiv := mul_le_mul_of_nonneg_left hprod (div_nonneg zero_le_one (norm_nonneg (xy.1 - xy.2)))
  have hlin : (1 / ‖xy.1 - xy.2‖) *
        ((1 / 2 : ℝ) * (‖u k₁ (xy.1, σ)‖ ^ 2 + ‖u k₂ (xy.1, σ)‖ ^ 2) *
          ((1 / 2 : ℝ) * (‖u k₃ (xy.2, τ)‖ ^ 2 + ‖u k₄ (xy.2, τ)‖ ^ 2))) =
      (1 / 4 : ℝ) *
        (((‖u k₁ (xy.1, σ)‖ ^ 2 * ‖u k₃ (xy.2, τ)‖ ^ 2) / ‖xy.1 - xy.2‖ +
          (‖u k₁ (xy.1, σ)‖ ^ 2 * ‖u k₄ (xy.2, τ)‖ ^ 2) / ‖xy.1 - xy.2‖) +
         ((‖u k₂ (xy.1, σ)‖ ^ 2 * ‖u k₃ (xy.2, τ)‖ ^ 2) / ‖xy.1 - xy.2‖ +
          (‖u k₂ (xy.1, σ)‖ ^ 2 * ‖u k₄ (xy.2, τ)‖ ^ 2) / ‖xy.1 - xy.2‖)) := by ring
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hdiv.trans_eq hlin

private lemma slater_potential_split {N q : ℕ} (Z : ℝ)
    {u : Fin N → SpinSpace R3 q → ℂ}
    (hu_cd : ∀ k σ, ContDiff ℝ ∞ (fun x : R3 ↦ u k (x, σ)))
    (hu_cpt : ∀ k σ, HasCompactSupport (fun x : R3 ↦ u k (x, σ))) :
    (∑ s : Fin N → Fin q, ∫ x : CoulombEigenfunction.Config N,
      (atomicCoulombPotential N Z x : ℂ) * starRingEnd ℂ (slaterDeterminant u (x, s)) *
        slaterDeterminant u (x, s)) =
    (-Z : ℂ) * (∑ n : Fin N, ∫ p : ManyBodySpinConfig N q,
      ((1 / ‖p.1 n‖ : ℝ) : ℂ) * starRingEnd ℂ (slaterDeterminant u p) * slaterDeterminant u p
      ∂manyBodyMeasure N q) +
    ∑ m : Fin N, ∑ n : Fin N, if m < n then
      ∫ p : ManyBodySpinConfig N q,
        ((1 / ‖p.1 m - p.1 n‖ : ℝ) : ℂ) * starRingEnd ℂ (slaterDeterminant u p) *
          slaterDeterminant u p ∂manyBodyMeasure N q
    else 0 := by
  have hint_n (n : Fin N) (s : Fin N → Fin q) :
      Integrable (fun x : CoulombEigenfunction.Config N ↦
        ((1 / ‖x n‖ : ℝ) : ℂ) * starRingEnd ℂ (slaterDeterminant u (x, s)) *
          slaterDeterminant u (x, s)) volume := by
    let Fn (π ρ : Equiv.Perm (Fin N)) (m : Fin N) (y : R3) : ℂ :=
      if m = n then ((1 / ‖y‖ : ℝ) : ℂ) * (starRingEnd ℂ (u (π m) (y, s m)) * u (ρ m) (y, s m))
      else starRingEnd ℂ (u (π m) (y, s m)) * u (ρ m) (y, s m)
    have hrew : (fun x : CoulombEigenfunction.Config N ↦
        ((1 / ‖x n‖ : ℝ) : ℂ) * starRingEnd ℂ (slaterDeterminant u (x, s)) *
          slaterDeterminant u (x, s)) =
        fun x ↦ ((Nat.factorial N : ℝ)⁻¹ : ℂ) *
          ∑ π : Equiv.Perm (Fin N), ∑ ρ : Equiv.Perm (Fin N),
            (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ)) *
              ∏ m : Fin N, Fn π ρ m (x m) :=
      funext fun x ↦ slater_sq_mul_oneBody u n (fun y ↦ ((1 / ‖y‖ : ℝ) : ℂ)) (x, s)
    rw [hrew]
    refine (integrable_finsetSum Finset.univ fun π _ ↦
      integrable_finsetSum Finset.univ fun ρ _ ↦
        (integrable_config_prod (f := Fn π ρ) fun m ↦ ?_).const_mul _).const_mul _
    dsimp only [Fn]; split_ifs
    · exact integrable_nuc_u hu_cd hu_cpt (π m) (ρ m) (s m)
    · exact integrable_conj_mul_u hu_cd hu_cpt (π m) (ρ m) (s m)
  have hint_mn (m n : Fin N) (hmn : m ≠ n) (s : Fin N → Fin q) :
      Integrable (fun x : CoulombEigenfunction.Config N ↦
        ((1 / ‖x m - x n‖ : ℝ) : ℂ) * starRingEnd ℂ (slaterDeterminant u (x, s)) *
          slaterDeterminant u (x, s)) volume := by
    have hrew : (fun x : CoulombEigenfunction.Config N ↦
        ((1 / ‖x m - x n‖ : ℝ) : ℂ) * starRingEnd ℂ (slaterDeterminant u (x, s)) *
          slaterDeterminant u (x, s)) =
        fun x ↦ ((Nat.factorial N : ℝ)⁻¹ : ℂ) *
          ∑ π : Equiv.Perm (Fin N), ∑ ρ : Equiv.Perm (Fin N),
            (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ)) *
              ((((1 / ‖x m - x n‖ : ℝ) : ℂ) *
                (starRingEnd ℂ (u (π m) (x m, s m)) * u (ρ m) (x m, s m)) *
                (starRingEnd ℂ (u (π n) (x n, s n)) * u (ρ n) (x n, s n))) *
                ∏ r : {r : Fin N // r ≠ m ∧ r ≠ n},
                  (starRingEnd ℂ (u (π r.val) (x r.val, s r.val)) * u (ρ r.val)
                      (x r.val, s r.val))) :=
      funext fun x ↦ slater_sq_mul_twoBody u hmn ((1 / ‖x m - x n‖ : ℝ) : ℂ) (x, s)
    rw [hrew]
    exact (integrable_finsetSum Finset.univ fun π _ ↦
      integrable_finsetSum Finset.univ fun ρ _ ↦
        ((integral_config_twoBody_prod hmn
          (integrable_coulomb_u hu_cd hu_cpt (π m) (ρ m) (π n) (ρ n) (s m) (s n))
          fun r ↦ integrable_conj_mul_u hu_cd hu_cpt (π r.val) (ρ r.val) (s r.val)).1).const_mul _
        ).const_mul _
  have hslice (s : Fin N → Fin q) :
      (∫ x : CoulombEigenfunction.Config N,
        (atomicCoulombPotential N Z x : ℂ) * starRingEnd ℂ (slaterDeterminant u (x, s)) *
          slaterDeterminant u (x, s)) =
      (-Z : ℂ) * (∑ n : Fin N, ∫ x : CoulombEigenfunction.Config N,
        ((1 / ‖x n‖ : ℝ) : ℂ) * starRingEnd ℂ (slaterDeterminant u (x, s)) *
          slaterDeterminant u (x, s)) +
      ∑ m : Fin N, ∑ n : Fin N, if m < n then
        ∫ x : CoulombEigenfunction.Config N,
          ((1 / ‖x m - x n‖ : ℝ) : ℂ) * starRingEnd ℂ (slaterDeterminant u (x, s)) *
            slaterDeterminant u (x, s)
      else 0 := by
    have hpt (x : CoulombEigenfunction.Config N) :
        (atomicCoulombPotential N Z x : ℂ) * starRingEnd ℂ (slaterDeterminant u (x, s)) *
            slaterDeterminant u (x, s) =
          (-Z : ℂ) * (∑ n : Fin N, ((1 / ‖x n‖ : ℝ) : ℂ) *
            starRingEnd ℂ (slaterDeterminant u (x, s)) * slaterDeterminant u (x, s)) +
          ∑ m : Fin N, ∑ n : Fin N, if m < n then
            ((1 / ‖x m - x n‖ : ℝ) : ℂ) *
              starRingEnd ℂ (slaterDeterminant u (x, s)) * slaterDeterminant u (x, s)
          else 0 := by
      rw [atomicCoulombPotential_eq, Complex.ofReal_add, Complex.ofReal_neg,
        Complex.ofReal_sum, Complex.ofReal_sum, add_mul, add_mul]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun n _ ↦ by
          rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one]; ring
      · rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> simp
    simp_rw [hpt]
    have hInt1 : Integrable (fun x : CoulombEigenfunction.Config N ↦
        (-Z : ℂ) * ∑ n : Fin N, ((1 / ‖x n‖ : ℝ) : ℂ) *
          starRingEnd ℂ (slaterDeterminant u (x, s)) * slaterDeterminant u (x, s)) volume :=
      (integrable_finsetSum Finset.univ fun n _ ↦ hint_n n s).const_mul _
    have hInt2 (m : Fin N) : Integrable (fun x : CoulombEigenfunction.Config N ↦
        ∑ n : Fin N, if m < n then ((1 / ‖x m - x n‖ : ℝ) : ℂ) *
          starRingEnd ℂ (slaterDeterminant u (x, s)) * slaterDeterminant u (x, s) else 0) volume :=
      integrable_finsetSum Finset.univ fun n _ ↦ by
        split_ifs with hmn
        · exact hint_mn m n hmn.ne s
        · exact integrable_zero _ _ _
    rw [integral_add hInt1 (integrable_finsetSum Finset.univ fun m _ ↦ hInt2 m), integral_const_mul,
      integral_finsetSum Finset.univ fun n _ ↦ hint_n n s,
      integral_finsetSum Finset.univ fun m _ ↦ hInt2 m]
    refine congrArg _ (Finset.sum_congr rfl fun m _ ↦ ?_)
    rw [integral_finsetSum Finset.univ fun n _ ↦ by
      split_ifs with hmn
      · exact hint_mn m n hmn.ne s
      · exact integrable_zero _ _ _]
    exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> simp
  simp_rw [hslice, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine congrArg₂ (· + ·) (congrArg _ ?_) ?_
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact (integral_manyBodyMeasure
      (f := fun p : ManyBodySpinConfig N q ↦
        ((1 / ‖p.1 n‖ : ℝ) : ℂ) * starRingEnd ℂ (slaterDeterminant u p) * slaterDeterminant u p)
      (integrable_manyBodyMeasure_of_forall fun s ↦ hint_n n s)).symm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with hmn
    · exact (integral_manyBodyMeasure
        (f := fun p : ManyBodySpinConfig N q ↦
          ((1 / ‖p.1 m - p.1 n‖ : ℝ) : ℂ) *
            starRingEnd ℂ (slaterDeterminant u p) * slaterDeterminant u p)
        (integrable_manyBodyMeasure_of_forall fun s ↦ hint_mn m n hmn.ne s)).symm
    · simp

private lemma slater_nuclear_eq {N q : ℕ}
    {u : Fin N → SpinSpace R3 q → ℂ}
    (hu_cd : ∀ k σ, ContDiff ℝ ∞ (fun x : R3 ↦ u k (x, σ)))
    (hu_cpt : ∀ k σ, HasCompactSupport (fun x : R3 ↦ u k (x, σ)))
    {φ : Fin N → Lp ℂ 2 (spinMeasure R3 q)}
    (hφ_ae : ∀ k, (φ k : SpinSpace R3 q → ℂ) =ᵐ[spinMeasure R3 q] u k)
    (hφ_orth : Orthonormal ℂ φ)
    {w : Fin N → Fin q → TauCeti.W12Complex (volume : Measure R3) ⊤}
    (hw_ae : ∀ k σ, (w12ToL2 (w k σ) : R3 → ℂ) =ᵐ[volume] fun x ↦ u k (x, σ)) :
    (∑ n : Fin N, ∫ p : ManyBodySpinConfig N q,
      ((1 / ‖p.1 n‖ : ℝ) : ℂ) * starRingEnd ℂ (slaterDeterminant u p) * slaterDeterminant u p
      ∂manyBodyMeasure N q) =
    ((∑ k : Fin N, ∑ σ : Fin q, ∫ x : R3, ‖w12ToL2 (w k σ) x‖ ^ 2 / ‖x‖ : ℝ) : ℂ) := by
  let g : Fin N → Fin q → R3 → ℂ := fun k σ ↦ (w12ToL2 (w k σ) : R3 → ℂ)
  have hn_eval (n : Fin N) :
      (∫ p : ManyBodySpinConfig N q,
        ((1 / ‖p.1 n‖ : ℝ) : ℂ) * starRingEnd ℂ (slaterDeterminant u p) * slaterDeterminant u p
        ∂manyBodyMeasure N q) =
      ((Nat.factorial N : ℝ)⁻¹ : ℂ) * ∑ π : Equiv.Perm (Fin N),
        ∑ σ : Fin q, ∫ y : R3, ((‖g (π n) σ y‖ ^ 2 / ‖y‖ : ℝ) : ℂ) := by
    have hrew : (fun p : ManyBodySpinConfig N q ↦
        ((1 / ‖p.1 n‖ : ℝ) : ℂ) * starRingEnd ℂ (slaterDeterminant u p) * slaterDeterminant u p) =
        fun p ↦ ((Nat.factorial N : ℝ)⁻¹ : ℂ) *
          ∑ π : Equiv.Perm (Fin N), ∑ ρ : Equiv.Perm (Fin N),
            (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ)) *
              ∏ m : Fin N, (if m = n then
                ((1 / ‖p.1 m‖ : ℝ) : ℂ) *
                  (starRingEnd ℂ (u (π m) (p.1 m, p.2 m)) * u (ρ m) (p.1 m, p.2 m))
              else starRingEnd ℂ (u (π m) (p.1 m, p.2 m)) * u (ρ m) (p.1 m, p.2 m)) :=
      funext fun p ↦ slater_sq_mul_oneBody u n (fun y ↦ ((1 / ‖y‖ : ℝ) : ℂ)) p
    rw [hrew, slater_oneBody_expectation hu_cd hu_cpt hφ_ae hφ_orth n
      (fun k₁ k₂ z ↦ ((1 / ‖z.1‖ : ℝ) : ℂ) * (starRingEnd ℂ (u k₁ z) * u k₂ z))
      (integrable_nuc_u hu_cd hu_cpt)]
    refine congrArg _ (Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun σ _ ↦
      integral_congr_ae ?_)
    filter_upwards [hw_ae (π n) σ] with y hy
    rw [show g (π n) σ y = u (π n) (y, σ) from hy, Complex.conj_mul']; push_cast; ring
  simp_rw [hn_eval, ← Finset.mul_sum]
  have hne : (Nat.factorial N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [sum_perm_eval (f := fun k ↦ ∑ σ : Fin q, ∫ y : R3, ((‖g k σ y‖ ^ 2 / ‖y‖ : ℝ) : ℂ)),
    ← mul_assoc, Complex.ofReal_natCast, inv_mul_cancel₀ hne, one_mul,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ integral_ofReal

private lemma coulomb_spin_integral_eq {N q : ℕ}
    {u : Fin N → SpinSpace R3 q → ℂ}
    (hu_cd : ∀ k σ, ContDiff ℝ ∞ (fun x : R3 ↦ u k (x, σ)))
    (hu_cpt : ∀ k σ, HasCompactSupport (fun x : R3 ↦ u k (x, σ)))
    {φ : Fin N → Lp ℂ 2 (spinMeasure R3 q)}
    (hφ_ae : ∀ k, (φ k : SpinSpace R3 q → ℂ) =ᵐ[spinMeasure R3 q] u k)
    {w : Fin N → Fin q → TauCeti.W12Complex (volume : Measure R3) ⊤}
    (hw_ae : ∀ k σ, (w12ToL2 (w k σ) : R3 → ℂ) =ᵐ[volume] fun x ↦ u k (x, σ))
    {k₁ k₂ k₃ k₄ : Fin N}
    (hint : Integrable (fun p : SpinSpace R3 q × SpinSpace R3 q ↦
        ((1 / ‖p.1.1 - p.2.1‖ : ℝ) : ℂ) *
          (starRingEnd ℂ (u k₁ p.1) * u k₂ p.1) * (starRingEnd ℂ (u k₃ p.2) * u k₄ p.2))
      ((spinMeasure R3 q).prod (spinMeasure R3 q))) :
    (∑ σ : Fin q, ∑ τ : Fin q, ∫ xy : R3 × R3,
        ((1 / ‖xy.1 - xy.2‖ : ℝ) : ℂ) *
          (starRingEnd ℂ (u k₁ (xy.1, σ)) * u k₂ (xy.1, σ)) *
          (starRingEnd ℂ (u k₃ (xy.2, τ)) * u k₄ (xy.2, τ))
        ∂((volume : Measure R3).prod volume)) =
    ∫ p : SpinSpace R3 q × SpinSpace R3 q,
      (starRingEnd ℂ (φ k₁ p.1) * φ k₂ p.1 * starRingEnd ℂ (φ k₃ p.2) * φ k₄ p.2) /
        (‖p.1.1 - p.2.1‖ : ℂ) ∂((spinMeasure R3 q).prod (spinMeasure R3 q)) := by
  let μq := spinMeasure R3 q
  let g : Fin N → Fin q → R3 → ℂ := fun k σ ↦ (w12ToL2 (w k σ) : R3 → ℂ)
  have hae : (fun p : SpinSpace R3 q × SpinSpace R3 q ↦
      (starRingEnd ℂ (φ k₁ p.1) * φ k₂ p.1 * starRingEnd ℂ (φ k₃ p.2) * φ k₄ p.2) /
        (‖p.1.1 - p.2.1‖ : ℂ)) =ᵐ[μq.prod μq]
      fun p ↦ ((1 / ‖p.1.1 - p.2.1‖ : ℝ) : ℂ) *
        (starRingEnd ℂ (u k₁ p.1) * u k₂ p.1) * (starRingEnd ℂ (u k₃ p.2) * u k₄ p.2) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μq) (ν := μq)).ae_eq_comp (hφ_ae k₁),
      (Measure.quasiMeasurePreserving_fst (μ := μq) (ν := μq)).ae_eq_comp (hφ_ae k₂),
      (Measure.quasiMeasurePreserving_snd (μ := μq) (ν := μq)).ae_eq_comp (hφ_ae k₃),
      (Measure.quasiMeasurePreserving_snd (μ := μq) (ν := μq)).ae_eq_comp (hφ_ae k₄)]
      with p h1 h2 h3 h4
    dsimp only [Function.comp_apply] at h1 h2 h3 h4
    rw [h1, h2, h3, h4, Complex.ofReal_div, Complex.ofReal_one]; ring
  rw [integral_congr_ae hae, integral_prod _ hint, integral_spinMeasure _ hint.integral_prod_left]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hinner (x : R3) :
      (∫ z₂ : SpinSpace R3 q, ((1 / ‖x - z₂.1‖ : ℝ) : ℂ) *
          (starRingEnd ℂ (u k₁ (x, σ)) * u k₂ (x, σ)) *
          (starRingEnd ℂ (u k₃ z₂) * u k₄ z₂) ∂spinMeasure R3 q) =
      ∑ τ : Fin q, ∫ y : R3, ((1 / ‖x - y‖ : ℝ) : ℂ) *
          (starRingEnd ℂ (u k₁ (x, σ)) * u k₂ (x, σ)) *
          (starRingEnd ℂ (u k₃ (y, τ)) * u k₄ (y, τ)) := by
    refine integral_spinMeasure _ (integrable_spinMeasure_of_forall fun τ ↦ ?_)
    have h1 := integrable_and_integral_div_norm_w12Complex_le x one_pos (w k₃ τ)
    have h2 := integrable_and_integral_div_norm_w12Complex_le x one_pos (w k₄ τ)
    have hdom := ((h1.1.add h2.1).const_mul (1 / 2 : ℝ)).const_mul
      ‖starRingEnd ℂ (u k₁ (x, σ)) * u k₂ (x, σ)‖
    have hm1 : AEStronglyMeasurable (fun y : R3 ↦ ((1 / ‖x - y‖ : ℝ) : ℂ)) volume :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((aemeasurable_const.div
          (continuous_const.sub continuous_id).norm.aemeasurable).aestronglyMeasurable)
    have hm2 : AEStronglyMeasurable (fun y : R3 ↦ starRingEnd ℂ (u k₃ (y, τ)) * u k₄ (y, τ))
        volume :=
      ((Complex.continuous_conj.comp (hu_cd k₃ τ).continuous).mul
        (hu_cd k₄ τ).continuous).aestronglyMeasurable
    refine hdom.mono' ((hm1.mul aestronglyMeasurable_const).mul hm2) ?_
    filter_upwards [hw_ae k₃ τ, hw_ae k₄ τ] with y hi hj
    change ‖((1 / ‖x - y‖ : ℝ) : ℂ) * (starRingEnd ℂ (u k₁ (x, σ)) * u k₂ (x, σ)) *
      (starRingEnd ℂ (u k₃ (y, τ)) * u k₄ (y, τ))‖ ≤
      ‖starRingEnd ℂ (u k₁ (x, σ)) * u k₂ (x, σ)‖ *
        ((1 / 2 : ℝ) * (‖g k₃ τ y‖ ^ 2 / ‖y - x‖ + ‖g k₄ τ y‖ ^ 2 / ‖y - x‖))
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg zero_le_one (norm_nonneg _)),
      norm_mul, Complex.norm_conj, show g k₃ τ y = u k₃ (y, τ) from hi,
      show g k₄ τ y = u k₄ (y, τ) from hj, norm_sub_rev]
    have ham : ‖u k₃ (y, τ)‖ * ‖u k₄ (y, τ)‖ ≤
        (1 / 2 : ℝ) * (‖u k₃ (y, τ)‖ ^ 2 + ‖u k₄ (y, τ)‖ ^ 2) := by
      nlinarith [sq_nonneg (‖u k₃ (y, τ)‖ - ‖u k₄ (y, τ)‖)]
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ham (div_nonneg zero_le_one (norm_nonneg (y - x))))
      (norm_nonneg (starRingEnd ℂ (u k₁ (x, σ)) * u k₂ (x, σ)))
    rw [norm_mul, Complex.norm_conj] at hmul ⊢
    nlinarith [hmul, show (1 / ‖y - x‖) * (‖u k₁ (x, σ)‖ * ‖u k₂ (x, σ)‖) *
        (‖u k₃ (y, τ)‖ * ‖u k₄ (y, τ)‖) = ‖u k₁ (x, σ)‖ * ‖u k₂ (x, σ)‖ *
        (1 / ‖y - x‖ * (‖u k₃ (y, τ)‖ * ‖u k₄ (y, τ)‖)) by ring,
      show ‖u k₁ (x, σ)‖ * ‖u k₂ (x, σ)‖ * (1 / ‖y - x‖ * ((1 / 2 : ℝ) *
        (‖u k₃ (y, τ)‖ ^ 2 + ‖u k₄ (y, τ)‖ ^ 2))) = ‖u k₁ (x, σ)‖ * ‖u k₂ (x, σ)‖ *
        ((1 / 2 : ℝ) * (‖u k₃ (y, τ)‖ ^ 2 / ‖y - x‖ + ‖u k₄ (y, τ)‖ ^ 2 / ‖y - x‖)) by ring]
  refine Eq.trans ?_ (integral_congr_ae (ae_of_all _ fun x ↦ hinner x)).symm
  rw [integral_finsetSum Finset.univ fun τ _ ↦
    (integrable_coulomb_u hu_cd hu_cpt k₁ k₂ k₃ k₄ σ τ).integral_prod_left]
  exact Finset.sum_congr rfl fun τ _ ↦
    integral_prod _ (integrable_coulomb_u hu_cd hu_cpt k₁ k₂ k₃ k₄ σ τ)

private lemma sum_lt_perm_eq_half {N : ℕ} (f : Fin N → Fin N → ℝ)
    (hdiag : ∀ i, f i i = 0) (hsym : ∀ i j, f i j = f j i) (π : Equiv.Perm (Fin N)) :
    (∑ m : Fin N, ∑ n : Fin N, if m < n then f (π m) (π n) else 0) =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, f i j := by
  have hlt_gt : (∑ m : Fin N, ∑ n : Fin N, if n < m then f (π m) (π n) else 0) =
      ∑ m : Fin N, ∑ n : Fin N, if m < n then f (π m) (π n) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> simp [hsym]
  have htrich (m n : Fin N) :
      f (π m) (π n) =
        (if m < n then f (π m) (π n) else 0) + (if n < m then f (π m) (π n) else 0) := by
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · simp [hlt, not_lt.mpr hlt.le]
    · simp [hdiag]
    · simp [hgt, not_lt.mpr hgt.le]
  have htot : (∑ m : Fin N, ∑ n : Fin N, f (π m) (π n)) =
      2 * ∑ m : Fin N, ∑ n : Fin N, if m < n then f (π m) (π n) else 0 := by
    calc (∑ m : Fin N, ∑ n : Fin N, f (π m) (π n))
        = ∑ m : Fin N, ∑ n : Fin N,
            ((if m < n then f (π m) (π n) else 0) + (if n < m then f (π m) (π n) else 0)) :=
          Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ htrich m n
      _ = (∑ m : Fin N, ∑ n : Fin N, if m < n then f (π m) (π n) else 0) +
          (∑ m : Fin N, ∑ n : Fin N, if n < m then f (π m) (π n) else 0) := by
          simp_rw [Finset.sum_add_distrib]
      _ = _ := by rw [hlt_gt]; ring
  have hperm : (∑ m : Fin N, ∑ n : Fin N, f (π m) (π n)) = ∑ i : Fin N, ∑ j : Fin N, f i j :=
    (Finset.sum_congr rfl fun m _ ↦ Equiv.sum_comp π (f (π m))).trans
      (Equiv.sum_comp π (fun m ↦ ∑ j : Fin N, f m j))
  linarith

private lemma slater_twoBody_eq {N q : ℕ}
    {u : Fin N → SpinSpace R3 q → ℂ}
    (hu_cd : ∀ k σ, ContDiff ℝ ∞ (fun x : R3 ↦ u k (x, σ)))
    (hu_cpt : ∀ k σ, HasCompactSupport (fun x : R3 ↦ u k (x, σ)))
    {φ : Fin N → Lp ℂ 2 (spinMeasure R3 q)}
    (hφ_ae : ∀ k, (φ k : SpinSpace R3 q → ℂ) =ᵐ[spinMeasure R3 q] u k)
    (hφ_orth : Orthonormal ℂ φ)
    {w : Fin N → Fin q → TauCeti.W12Complex (volume : Measure R3) ⊤}
    (hw_ae : ∀ k σ, (w12ToL2 (w k σ) : R3 → ℂ) =ᵐ[volume] fun x ↦ u k (x, σ))
    (hw_slice : ∀ k σ, w12ToL2 (w k σ) = spinSliceCLM σ (φ k)) :
    (∑ m : Fin N, ∑ n : Fin N, if m < n then
      ∫ p : ManyBodySpinConfig N q,
        ((1 / ‖p.1 m - p.1 n‖ : ℝ) : ℂ) * starRingEnd ℂ (slaterDeterminant u p) *
          slaterDeterminant u p ∂manyBodyMeasure N q
    else 0).re =
    (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N,
      ∫ p : SpinSpace R3 q × SpinSpace R3 q,
        (‖φ i p.1‖ ^ 2 * ‖φ j p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖
          ∂((spinMeasure R3 q).prod (spinMeasure R3 q))) -
    (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N,
      (∫ p : SpinSpace R3 q × SpinSpace R3 q,
        (starRingEnd ℂ (φ i p.1) * φ j p.1 * starRingEnd ℂ (φ j p.2) * φ i p.2) /
          (‖p.1.1 - p.2.1‖ : ℂ) ∂((spinMeasure R3 q).prod (spinMeasure R3 q))).re) := by
  let μq := spinMeasure R3 q
  have hfac_ne : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  let J (i j : Fin N) : ℝ :=
    ∫ p : SpinSpace R3 q × SpinSpace R3 q,
      (‖φ i p.1‖ ^ 2 * ‖φ j p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖ ∂(μq.prod μq)
  let K (i j : Fin N) : ℂ :=
    ∫ p : SpinSpace R3 q × SpinSpace R3 q,
      (starRingEnd ℂ (φ i p.1) * φ j p.1 * starRingEnd ℂ (φ j p.2) * φ i p.2) /
        (‖p.1.1 - p.2.1‖ : ℂ) ∂(μq.prod μq)
  have hJ_eq (i j : Fin N) :
      (∑ σ : Fin q, ∑ τ : Fin q, ∫ xy : R3 × R3,
          ((1 / ‖xy.1 - xy.2‖ : ℝ) : ℂ) * (starRingEnd ℂ (u i (xy.1, σ)) * u i (xy.1, σ)) *
            (starRingEnd ℂ (u j (xy.2, τ)) * u j (xy.2, τ))
          ∂((volume : Measure R3).prod volume)) = (J i j : ℂ) := by
    have hae : (fun p : SpinSpace R3 q × SpinSpace R3 q ↦
        (((‖φ i p.1‖ ^ 2 * ‖φ j p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖ : ℝ) : ℂ)) =ᵐ[μq.prod μq]
        fun p ↦ ((1 / ‖p.1.1 - p.2.1‖ : ℝ) : ℂ) *
          (starRingEnd ℂ (u i p.1) * u i p.1) * (starRingEnd ℂ (u j p.2) * u j p.2) := by
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μq) (ν := μq)).ae_eq_comp (hφ_ae i),
        (Measure.quasiMeasurePreserving_snd (μ := μq) (ν := μq)).ae_eq_comp (hφ_ae j)] with p h1 h2
      dsimp only [Function.comp_apply] at h1 h2
      rw [h1, h2, Complex.conj_mul', Complex.conj_mul']; push_cast; ring
    rw [coulomb_spin_integral_eq hu_cd hu_cpt hφ_ae hw_ae
      ((integrable_coulomb_pair_w12 (hw_slice i) (φ₂ := φ j)).ofReal.congr hae)]
    refine (integral_congr_ae (ae_of_all _ fun p ↦ ?_)).trans (integral_ofReal (𝕜 := ℂ))
    rw [Complex.conj_mul', mul_assoc, Complex.conj_mul']; push_cast; rfl
  have hK_eq (i j : Fin N) :
      (∑ σ : Fin q, ∑ τ : Fin q, ∫ xy : R3 × R3,
          ((1 / ‖xy.1 - xy.2‖ : ℝ) : ℂ) * (starRingEnd ℂ (u i (xy.1, σ)) * u j (xy.1, σ)) *
            (starRingEnd ℂ (u j (xy.2, τ)) * u i (xy.2, τ))
          ∂((volume : Measure R3).prod volume)) = K i j := by
    have hae : (fun p : SpinSpace R3 q × SpinSpace R3 q ↦
        (starRingEnd ℂ (φ i p.1) * φ j p.1 * starRingEnd ℂ (φ j p.2) * φ i p.2) /
          (‖p.1.1 - p.2.1‖ : ℂ)) =ᵐ[μq.prod μq]
        fun p ↦ ((1 / ‖p.1.1 - p.2.1‖ : ℝ) : ℂ) *
          (starRingEnd ℂ (u i p.1) * u j p.1) * (starRingEnd ℂ (u j p.2) * u i p.2) := by
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μq) (ν := μq)).ae_eq_comp (hφ_ae i),
        (Measure.quasiMeasurePreserving_fst (μ := μq) (ν := μq)).ae_eq_comp (hφ_ae j),
        (Measure.quasiMeasurePreserving_snd (μ := μq) (ν := μq)).ae_eq_comp (hφ_ae j),
        (Measure.quasiMeasurePreserving_snd (μ := μq) (ν := μq)).ae_eq_comp (hφ_ae i)]
        with p h1 h2 h3 h4
      dsimp only [Function.comp_apply] at h1 h2 h3 h4
      rw [h1, h2, h3, h4, Complex.ofReal_div, Complex.ofReal_one]; ring
    exact coulomb_spin_integral_eq hu_cd hu_cpt hφ_ae hw_ae
      ((integrable_exchange_pair_w12 (hw_slice i) (hw_slice j)).congr hae)
  have hmn_eval (m n : Fin N) (hmn : m ≠ n) :
      (∫ p : ManyBodySpinConfig N q,
        ((1 / ‖p.1 m - p.1 n‖ : ℝ) : ℂ) * starRingEnd ℂ (slaterDeterminant u p) *
          slaterDeterminant u p ∂manyBodyMeasure N q) =
      ((Nat.factorial N : ℝ)⁻¹ : ℂ) * ∑ π : Equiv.Perm (Fin N),
        ((J (π m) (π n) : ℂ) - K (π m) (π n)) := by
    let G (π ρ : Equiv.Perm (Fin N)) (z₁ z₂ : SpinSpace R3 q) : ℂ :=
      ((1 / ‖z₁.1 - z₂.1‖ : ℝ) : ℂ) * (starRingEnd ℂ (u (π m) z₁) * u (ρ m) z₁) *
        (starRingEnd ℂ (u (π n) z₂) * u (ρ n) z₂)
    let F (π ρ : Equiv.Perm (Fin N)) (r : {r : Fin N // r ≠ m ∧ r ≠ n})
        (z : SpinSpace R3 q) : ℂ :=
      starRingEnd ℂ (u (π r.val) z) * u (ρ r.val) z
    have hG_int (π ρ : Equiv.Perm (Fin N)) (σ τ : Fin q) :=
      integrable_coulomb_u hu_cd hu_cpt (π m) (ρ m) (π n) (ρ n) σ τ
    have hF_int (π ρ : Equiv.Perm (Fin N)) (r : {r : Fin N // r ≠ m ∧ r ≠ n}) (σ : Fin q) :=
      integrable_conj_mul_u hu_cd hu_cpt (π r.val) (ρ r.val) σ
    have hint_pair (π ρ : Equiv.Perm (Fin N)) :
        Integrable (fun p : ManyBodySpinConfig N q ↦
            (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ)) *
              (G π ρ (p.1 m, p.2 m) (p.1 n, p.2 n) *
                ∏ r : {r : Fin N // r ≠ m ∧ r ≠ n}, F π ρ r (p.1 r.val, p.2 r.val)))
          (manyBodyMeasure N q) :=
      (integrable_manyBodyMeasure_of_forall fun s ↦
        (integral_config_twoBody_prod hmn (hG_int π ρ (s m) (s n))
          (fun r ↦ hF_int π ρ r (s r.val))).1).const_mul _
    have hrew : (fun p : ManyBodySpinConfig N q ↦
        ((1 / ‖p.1 m - p.1 n‖ : ℝ) : ℂ) * starRingEnd ℂ (slaterDeterminant u p) *
          slaterDeterminant u p) =
        fun p ↦ ((Nat.factorial N : ℝ)⁻¹ : ℂ) *
          ∑ π : Equiv.Perm (Fin N), ∑ ρ : Equiv.Perm (Fin N),
            (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ)) *
              (G π ρ (p.1 m, p.2 m) (p.1 n, p.2 n) *
                ∏ r : {r : Fin N // r ≠ m ∧ r ≠ n}, F π ρ r (p.1 r.val, p.2 r.val)) :=
      funext fun p ↦ slater_sq_mul_twoBody u hmn ((1 / ‖p.1 m - p.1 n‖ : ℝ) : ℂ) p
    rw [hrew, integral_const_mul,
      integral_finsetSum Finset.univ fun π _ ↦ integrable_finsetSum Finset.univ fun ρ _ ↦
        hint_pair π ρ]
    refine congrArg _ (Finset.sum_congr rfl fun π _ ↦ ?_)
    rw [integral_finsetSum Finset.univ fun ρ _ ↦ hint_pair π ρ]
    have hterm (ρ : Equiv.Perm (Fin N)) :
        (∫ p, (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ)) *
            (G π ρ (p.1 m, p.2 m) (p.1 n, p.2 n) *
              ∏ r : {r : Fin N // r ≠ m ∧ r ≠ n}, F π ρ r (p.1 r.val, p.2 r.val))
          ∂manyBodyMeasure N q) =
          if ρ = π then (J (π m) (π n) : ℂ)
          else if ρ = π * Equiv.swap m n then -K (π m) (π n) else 0 := by
      rw [integral_const_mul, integral_manyBody_twoBody_prod hmn (hG_int π ρ) (hF_int π ρ),
        Finset.prod_congr rfl fun r _ ↦ inner_eq_integral_u (hφ_ae (π r.val)) (hφ_ae (ρ r.val))]
      by_cases hρ1 : ρ = π
      · subst hρ1
        have hprod1 : (∏ r : {r : Fin N // r ≠ m ∧ r ≠ n}, ⟪φ (ρ r.val), φ (ρ r.val)⟫_ℂ) = 1 :=
          Finset.prod_eq_one fun r _ ↦ by
            rw [inner_self_eq_norm_sq_to_K, hφ_orth.1 (ρ r.val)]; simp
        simp only [↓reduceIte, hprod1, mul_one, sign_mul_self_eq_one, one_mul]
        exact hJ_eq (ρ m) (ρ n)
      · by_cases hρ2 : ρ = π * Equiv.swap m n
        · subst hρ2
          have hprod1 : (∏ r : {r : Fin N // r ≠ m ∧ r ≠ n},
              ⟪φ (π r.val), φ ((π * Equiv.swap m n) r.val)⟫_ℂ) = 1 :=
            Finset.prod_eq_one fun r _ ↦ by
              simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne r.property.1 r.property.2,
                inner_self_eq_norm_sq_to_K, hφ_orth.1 (π r.val)]
          have hsign : ((Equiv.Perm.sign π : ℤ) : ℂ) *
              ((Equiv.Perm.sign (π * Equiv.swap m n) : ℤ) : ℂ) = -1 := by
            rw [map_mul, Equiv.Perm.sign_swap hmn, Units.val_mul, Int.cast_mul, ← mul_assoc,
              sign_mul_self_eq_one, one_mul]; simp
          simp only [hρ1, ↓reduceIte, hprod1, mul_one, hsign, neg_one_mul]
          refine congrArg Neg.neg ?_
          simpa [G, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] using
            hK_eq (π m) (π n)
        · simp only [hρ1, hρ2, ↓reduceIte]
          have hex : ∃ r : {r : Fin N // r ≠ m ∧ r ≠ n}, π r.val ≠ ρ r.val := by
            by_contra hall; push Not at hall
            rcases perm_eq_or_eq_mul_swap_of_eq_on_compl_pair hmn (fun r hr ↦ hall ⟨r, hr⟩) with
              h1 | h2
            · exact hρ1 h1
            · exact hρ2 h2
          obtain ⟨r, hr⟩ := hex
          rw [Finset.prod_eq_zero (Finset.mem_univ r) (hφ_orth.2 hr), mul_zero, mul_zero]
    simp_rw [hterm]
    have hne_swap : π * Equiv.swap m n ≠ π := fun h ↦
      hmn (by simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_left] using
        π.injective (congrArg (fun σ : Equiv.Perm (Fin N) ↦ σ m) h).symm)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ π),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_swap, Finset.mem_univ _⟩)]
    have hzero : (∑ ρ ∈ (Finset.univ.erase π).erase (π * Equiv.swap m n),
        if ρ = π then (J (π m) (π n) : ℂ)
        else if ρ = π * Equiv.swap m n then -K (π m) (π n) else 0) = 0 :=
      Finset.sum_eq_zero fun ρ hρ ↦ by
        have h1 : ρ ≠ π * Equiv.swap m n := (Finset.mem_erase.mp hρ).1
        have h2 : ρ ≠ π := (Finset.mem_erase.mp (Finset.mem_erase.mp hρ).2).1
        simp [h1, h2]
    simp [hne_swap, hzero, sub_eq_add_neg]
  have hre_sum :
      (∑ m : Fin N, ∑ n : Fin N, if m < n then
        ∫ p : ManyBodySpinConfig N q,
          ((1 / ‖p.1 m - p.1 n‖ : ℝ) : ℂ) * starRingEnd ℂ (slaterDeterminant u p) *
            slaterDeterminant u p ∂manyBodyMeasure N q
      else 0).re =
      (Nat.factorial N : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin N),
        ∑ m : Fin N, ∑ n : Fin N, if m < n then J (π m) (π n) - (K (π m) (π n)).re else 0 := by
    rw [Complex.re_sum]
    have hstep (m n : Fin N) :
        (if m < n then
          ∫ p : ManyBodySpinConfig N q,
            ((1 / ‖p.1 m - p.1 n‖ : ℝ) : ℂ) * starRingEnd ℂ (slaterDeterminant u p) *
              slaterDeterminant u p ∂manyBodyMeasure N q
        else 0).re =
        (Nat.factorial N : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin N),
          if m < n then J (π m) (π n) - (K (π m) (π n)).re else 0 := by
      split_ifs with hmn
      · rw [hmn_eval m n hmn.ne, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
        exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by simp)
      · simp
    simp_rw [Complex.re_sum, hstep, ← Finset.mul_sum]
    congr 1
    calc (∑ m : Fin N, ∑ n : Fin N, ∑ π : Equiv.Perm (Fin N),
            if m < n then J (π m) (π n) - (K (π m) (π n)).re else 0)
        = ∑ m : Fin N, ∑ π : Equiv.Perm (Fin N), ∑ n : Fin N,
            if m < n then J (π m) (π n) - (K (π m) (π n)).re else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hdiag (i : Fin N) : J i i - (K i i).re = 0 := by
    have hKii : K i i = (J i i : ℂ) := by
      refine (integral_congr_ae (ae_of_all _ fun p ↦ ?_)).trans (integral_ofReal (𝕜 := ℂ))
      rw [Complex.conj_mul', mul_assoc, Complex.conj_mul']; push_cast; rfl
    rw [hKii, Complex.ofReal_re, sub_self]
  have hsym (i j : Fin N) : J i j - (K i j).re = J j i - (K j i).re := by
    have hJ_sym : J i j = J j i := by
      dsimp only [J]
      rw [← (Measure.measurePreserving_swap (μ := μq) (ν := μq)).integral_comp'
        (f := MeasurableEquiv.prodComm)
        (g := fun p : SpinSpace R3 q × SpinSpace R3 q ↦
          (‖φ j p.1‖ ^ 2 * ‖φ i p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖)]
      refine integral_congr_ae (ae_of_all _ fun ⟨p1, p2⟩ ↦ ?_)
      change (‖φ i p1‖ ^ 2 * ‖φ j p2‖ ^ 2) / ‖p1.1 - p2.1‖ =
        (‖φ j p2‖ ^ 2 * ‖φ i p1‖ ^ 2) / ‖p2.1 - p1.1‖
      rw [mul_comm, norm_sub_rev]
    have hK_sym : K i j = K j i := by
      dsimp only [K]
      rw [← (Measure.measurePreserving_swap (μ := μq) (ν := μq)).integral_comp'
        (f := MeasurableEquiv.prodComm)
        (g := fun p : SpinSpace R3 q × SpinSpace R3 q ↦
          (starRingEnd ℂ (φ j p.1) * φ i p.1 * starRingEnd ℂ (φ i p.2) * φ j p.2) /
            (‖p.1.1 - p.2.1‖ : ℂ))]
      refine integral_congr_ae (ae_of_all _ fun ⟨p1, p2⟩ ↦ ?_)
      change (starRingEnd ℂ (φ i p1) * φ j p1 * starRingEnd ℂ (φ j p2) * φ i p2) /
          (‖p1.1 - p2.1‖ : ℂ) =
        (starRingEnd ℂ (φ j p2) * φ i p2 * starRingEnd ℂ (φ i p1) * φ j p1) / (‖p2.1 - p1.1‖ : ℂ)
      rw [norm_sub_rev]; ring
    rw [hJ_sym, hK_sym]
  rw [hre_sum]
  simp_rw [sum_lt_perm_eq_half (fun i j ↦ J i j - (K i j).re) hdiag hsym,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul,
    Fintype.card_fin, ← mul_assoc, inv_mul_cancel₀ hfac_ne, one_mul, Finset.sum_sub_distrib,
    mul_sub]
  rfl

private lemma complex_sum_add_re {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    (∑ i : ι, (a i + b i)).re = (∑ i : ι, a i).re + (∑ i : ι, b i).re := by
  simp [Complex.re_sum, Finset.sum_add_distrib]

private def antisymOfSmoothCompactAntisym {N q : ℕ}
    (S : ManyBodySpinConfig N q → ℂ) (hS : IsSmoothCompactAntisym N q S) :
    AntisymmetricSpace N q :=
  let hS' := (isSmoothCompactAntisym_def N q S).mp hS
  let hlp : MemLp S 2 (manyBodyMeasure N q) :=
    memLp_two_manyBodyMeasure_of_forall fun s ↦
      (hS'.1 s).continuous.memLp_of_hasCompactSupport (hS'.2.1 s)
  ⟨hlp.toLp S, by
    rw [mem_antisymmetricSubspace_iff]
    intro π
    apply Lp.ext
    filter_upwards [coeFn_permManyBodyLIE N q π (hlp.toLp S),
      (measurePreserving_permSpinConfig N q π).quasiMeasurePreserving.ae_eq_comp hlp.coeFn_toLp,
      Lp.coeFn_smul ((Equiv.Perm.sign π : ℤ) : ℂ) (hlp.toLp S),
      hlp.coeFn_toLp] with p hp1 hp2 hp3 hp4
    dsimp only [Function.comp_apply] at hp2
    rw [hp1, ← permSpinConfig_def N q π p, hp2, permSpinConfig_def, hS'.2.2 π p.1 p.2,
      hp3, Pi.smul_apply, hp4, smul_eq_mul]⟩

private lemma antisymOfSmoothCompactAntisym_ae {N q : ℕ}
    (S : ManyBodySpinConfig N q → ℂ) (hS : IsSmoothCompactAntisym N q S) :
    ((antisymOfSmoothCompactAntisym S hS : ManyBodySpace N q) : ManyBodySpinConfig N q → ℂ)
      =ᵐ[manyBodyMeasure N q] S :=
  (memLp_two_manyBodyMeasure_of_forall fun s ↦
    (((isSmoothCompactAntisym_def N q S).mp hS).1 s).continuous.memLp_of_hasCompactSupport
      (((isSmoothCompactAntisym_def N q S).mp hS).2.1 s)).coeFn_toLp

/-- **Slater–Condon atomic energy identity**: for smooth, compactly supported, orthonormal
spin-orbitals `u : Fin N → SpinSpace (EuclideanSpace ℝ (Fin 3)) q → ℂ` representing `φ`, the real
expectation value of `atomicCore N q Z` on the Slater determinant `slaterDeterminant u` equals
`hartreeFockEnergy Z (∑ k : Fin N, rankOne ℂ (φ k) (φ k))`. -/
theorem re_inner_atomicCore_slaterDeterminant_eq_hartreeFockEnergy {N q : ℕ} (Z : ℝ)
    {u : Fin N → SpinSpace (EuclideanSpace ℝ (Fin 3)) q → ℂ}
    (hu_cd : ∀ k σ, ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ u k (x, σ)))
    (hu_cpt : ∀ k σ, HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 3) ↦ u k (x, σ)))
    {φ : Fin N → Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hφ_ae : ∀ k, (φ k : SpinSpace (EuclideanSpace ℝ (Fin 3)) q → ℂ) =ᵐ[
      spinMeasure (EuclideanSpace ℝ (Fin 3)) q] u k)
    (hφ_orth : Orthonormal ℂ φ)
    (ψ : (atomicCore N q Z).domain)
    (hψ : (((ψ : AntisymmetricSpace N q) : ManyBodySpace N q) : ManyBodySpinConfig N q → ℂ)
      =ᵐ[manyBodyMeasure N q] slaterDeterminant u) :
    (⟪(ψ : AntisymmetricSpace N q), atomicCore N q Z ψ⟫_ℂ).re =
      hartreeFockEnergy Z (∑ k : Fin N, rankOne ℂ (φ k) (φ k)) := by
  let w : Fin N → Fin q → TauCeti.W12Complex (volume : Measure R3) ⊤ :=
    fun k σ ↦ TauCeti.W12Complex.ofSmoothCompactSupport (mu := (volume : Measure R3)) (Omega := ⊤)
      (hu_cd k σ) (hu_cpt k σ)
  have hw_ae (k : Fin N) (σ : Fin q) :
      (w12ToL2 (w k σ) : R3 → ℂ) =ᵐ[volume] fun x ↦ u k (x, σ) :=
    (dirichletEnergy_ofSmoothCompactSupport (hu_cd k σ) (hu_cpt k σ)).1
  have hw_dir (k : Fin N) (σ : Fin q) :
      dirichletEnergy (w k σ) = ∑ a : Fin 3, ∫ x : R3,
        ‖fderiv ℝ (fun y : R3 ↦ u k (y, σ)) x (EuclideanSpace.single a 1)‖ ^ 2 :=
    (dirichletEnergy_ofSmoothCompactSupport (hu_cd k σ) (hu_cpt k σ)).2
  have hw_slice (k : Fin N) (σ : Fin q) : w12ToL2 (w k σ) = spinSliceCLM σ (φ k) := by
    apply Lp.ext
    filter_upwards [hw_ae k σ, coeFn_spinSliceCLM σ (φ k),
      (quasiMeasurePreserving_spinSection σ).ae_eq_comp (hφ_ae k)] with x h1 h2 h3
    dsimp only [Function.comp_apply] at h3
    rw [h1, h2, h3]
  have hΦ := isSmoothCompactAntisym_slaterDeterminant hu_cd hu_cpt
  have hcore := inner_atomicCore_eq_sum (configOrthonormalBasis N) ψ ψ hΦ hΦ hψ hψ
  have hhf := hartreeFockEnergy_sum_rankOne (M := N) Z hφ_orth hw_slice
    (lam := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
  simp only [Complex.ofReal_one, one_smul, one_mul] at hhf
  have hkin := slater_kinetic_eq hu_cd hu_cpt hφ_ae hφ_orth hw_dir
  have hpot := slater_potential_split Z hu_cd hu_cpt
  have hnuc := slater_nuclear_eq hu_cd hu_cpt hφ_ae hφ_orth hw_ae
  have htwo := slater_twoBody_eq hu_cd hu_cpt hφ_ae hφ_orth hw_ae hw_slice
  have h1 := (congrArg Complex.re hcore).trans (complex_sum_add_re _ _)
  have h2 := ((congrArg Complex.re hpot).trans (Complex.add_re _ _)).trans
    (congrArg₂ (· + ·) (by
      rw [hnuc, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]) htwo)
  have h3 := (h1.trans (congrArg₂ (· + ·) hkin h2)).trans
    ((show ∀ a b c d : ℝ, a + (-Z * b + (c - d)) = a - Z * b + c - d from fun _ _ _ _ ↦ by
      ring) _ _ _ _)
  exact h3.trans hhf.symm

/-- **Rayleigh–Ritz upper bound on the neutral atomic ground state energy from smooth orthonormal
Slater determinants**: for $q \ge 1$ and $Z \in \mathbb{N}$, any family of $Z$ smooth, compactly
supported, orthonormal spin-orbitals `u` representing `φ` satisfies
$$E_{\mathrm{Q}}(q, Z) \le \mathcal{E}_Z^{\mathrm{HF}}\Bigl(\sum_{k=0}^{Z-1}
  |\varphi_k\rangle\langle\varphi_k|\Bigr).$$ -/
theorem atomicGroundStateEnergy_le_hartreeFockEnergy_of_smooth_orthonormal
    {q : ℕ} (hq : 1 ≤ q) (Z : ℕ)
    {u : Fin Z → SpinSpace (EuclideanSpace ℝ (Fin 3)) q → ℂ}
    (hu_cd : ∀ k σ, ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ u k (x, σ)))
    (hu_cpt : ∀ k σ, HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 3) ↦ u k (x, σ)))
    {φ : Fin Z → Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hφ_ae : ∀ k, (φ k : SpinSpace (EuclideanSpace ℝ (Fin 3)) q → ℂ) =ᵐ[
      spinMeasure (EuclideanSpace ℝ (Fin 3)) q] u k)
    (hφ_orth : Orthonormal ℂ φ) :
    atomicGroundStateEnergy q Z ≤
      hartreeFockEnergy (Z : ℝ) (∑ k : Fin Z, rankOne ℂ (φ k) (φ k)) := by
  have hΦ := isSmoothCompactAntisym_slaterDeterminant hu_cd hu_cpt
  let v : AntisymmetricSpace Z q := antisymOfSmoothCompactAntisym (slaterDeterminant u) hΦ
  have hv_ae := antisymOfSmoothCompactAntisym_ae (slaterDeterminant u) hΦ
  have hv_core : v ∈ (atomicCore Z q (Z : ℝ)).domain :=
    mem_atomicCore_domain_iff.mpr ⟨slaterDeterminant u, hΦ, hv_ae⟩
  have hle := le_atomicHamiltonian Z q (Z : ℝ)
  let ψ : (atomicHamiltonian Z q (Z : ℝ)).domain := ⟨v, hle.1 hv_core⟩
  have hH_eq : atomicHamiltonian Z q (Z : ℝ) ψ = atomicCore Z q (Z : ℝ) ⟨v, hv_core⟩ :=
    (hle.2 (x := ⟨v, hv_core⟩) (y := ψ) rfl).symm
  have hv_norm : ‖v‖ = 1 := norm_slaterDeterminant_eq_one hu_cd hu_cpt hφ_ae hφ_orth hv_ae
  have hsc := re_inner_atomicCore_slaterDeterminant_eq_hartreeFockEnergy (Z : ℝ)
    hu_cd hu_cpt hφ_ae hφ_orth ⟨v, hv_core⟩ hv_ae
  refine (atomicGroundStateEnergy_eq_sInf_rayleigh hq Z).trans_le ?_
  refine csInf_le ⟨atomicLowerBound Z (Z : ℝ), ?_⟩ ⟨ψ, hv_norm, ?_⟩
  · rintro _ ⟨φ0, hφ0_norm, rfl⟩
    simpa [hφ0_norm] using hasLowerBound_atomicHamiltonian Z q (Z : ℝ) φ0
  · exact ((congrArg (fun x ↦ (⟪v, x⟫_ℂ).re) hH_eq).trans hsc).symm

end SlaterCondon
end PaperLib.LiebThirring
end

