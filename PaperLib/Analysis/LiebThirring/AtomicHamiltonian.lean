module

public import PaperLib.Analysis.LiebThirring.AtomicCore
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectralMapping

/-!
# Self-Adjoint Atomic Coulomb Hamiltonian and Rayleigh–Ritz Ground State Energy

This module proves the uniform Hardy–Coulomb lower bound $\mathring{H}_{N,Z} \ge -2 Z^2 N$ on
`LiebThirring.atomicCore N q Z`, defines the self-adjoint non-relativistic $N$-fermion ($q$-spin)
atomic Coulomb Hamiltonian $H_{N,Z}$ on `LiebThirring.AntisymmetricSpace N q` via the Friedrichs
extension, defines the neutral quantum ground state energy
$$E_{\mathrm{Q}}(q, Z) = \inf \mathrm{Re}\bigl(\sigma(H_{Z,Z})\bigr),$$
proves nonemptiness and uniform semiboundedness of the spectrum via the resolvent spectral mapping
theorem and continuous functional calculus, establishes the Rayleigh–Ritz variational
characterization of $E_{\mathrm{Q}}(q, Z)$, and evaluates the vacuum base case
$E_{\mathrm{Q}}(q, 0) = 0$.

## Main declarations

* `LiebThirring.atomicLowerBound`, `LiebThirring.atomicLowerBound_def`,
  `LiebThirring.atomicLowerBound_zero_left`, `LiebThirring.atomicLowerBound_zero_right`,
  `LiebThirring.hasLowerBound_atomicCore`: explicit lower bound $\gamma_{N,Z} = -2 Z^2 N$ on the
  smooth compactly supported antisymmetric core via the three-dimensional Hardy inequality.
* `LiebThirring.atomicHamiltonian`, `LiebThirring.atomicHamiltonian_def`,
  `LiebThirring.le_atomicHamiltonian`, `LiebThirring.dense_atomicHamiltonian_domain`,
  `LiebThirring.isFormalAdjoint_atomicHamiltonian`, `LiebThirring.hasLowerBound_atomicHamiltonian`,
  `LiebThirring.isSelfAdjoint_atomicHamiltonian`,
  `LiebThirring.exists_seq_tendsto_energy_atomicHamiltonian`: Friedrichs self-adjoint $N$-fermion
  atomic Coulomb Hamiltonian $H_{N,Z}$, preservation of the lower bound $-2 Z^2 N$, and core
  energy-norm approximation.
* `LiebThirring.atomicGroundStateEnergy`, `LiebThirring.atomicGroundStateEnergy_def`,
  `LiebThirring.bddBelow_re_atomicHamiltonian_spectrum`,
  `LiebThirring.nonempty_atomicHamiltonian_spectrum_zero`,
  `LiebThirring.nonempty_atomicHamiltonian_spectrum`,
  `LiebThirring.atomicGroundStateEnergy_eq_sInf_rayleigh`,
  `LiebThirring.atomicLowerBound_le_atomicGroundStateEnergy`,
  `LiebThirring.atomicGroundStateEnergy_zero`: neutral ground state energy $E_{\mathrm{Q}}(q, Z)$,
  spectral nonemptiness, Rayleigh–Ritz variational principle, $-2 Z^3$ lower bound, and exact
  vacuum value $E_{\mathrm{Q}}(q, 0) = 0$.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics II: Fourier Analysis,
  Self-Adjointness*, Academic Press (1975), Section X.3.
* E. H. Lieb and R. Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University
  Press (2010), Chapter 3.
* Heinz Siedentop, *On Csanyi's and Arias' Functional for Ground States Energy of Multi-Particle
  Fermion Systems: Asymptotics*, arXiv:2603.15301 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace LinearPMap

namespace LiebThirring

/-! ### Hardy–Coulomb Lower Bound on the Smooth Antisymmetric Core -/

private def configOrthonormalBasis (N : ℕ) :
    OrthonormalBasis (Fin N × Fin 3) ℝ (CoulombEigenfunction.Config N) :=
  ((EuclideanSpace.basisFun (Fin (3 * N)) ℝ).map
    (CoulombEigenfunction.configEquivEuclidean N).symm).reindex
    (CoulombEigenfunction.configIndexEquiv N).symm

private lemma configOrthonormalBasis_apply {N : ℕ} (n : Fin N) (a : Fin 3) :
    configOrthonormalBasis N (n, a) =
      CoulombEigenfunction.updateParticle 0 n (EuclideanSpace.single a 1) := by
  ext i b
  simp only [configOrthonormalBasis, OrthonormalBasis.reindex_apply, OrthonormalBasis.map_apply,
    Equiv.symm_symm, CoulombEigenfunction.configEquivEuclidean_symm_apply,
    EuclideanSpace.basisFun_apply]
  change Pi.single (M := fun _ ↦ ℝ) (CoulombEigenfunction.configIndexEquiv N (n, a)) 1
    (CoulombEigenfunction.configIndexEquiv N (i, b)) = _
  by_cases hi : i = n
  · subst hi
    simp only [CoulombEigenfunction.updateParticle_self]
    change Pi.single (M := fun _ ↦ ℝ) (CoulombEigenfunction.configIndexEquiv N (i, a)) 1
      (CoulombEigenfunction.configIndexEquiv N (i, b)) = Pi.single (M := fun _ ↦ ℝ) a 1 b
    simp only [Pi.single_apply, (CoulombEigenfunction.configIndexEquiv N).injective.eq_iff,
      Prod.mk.injEq, true_and]
  · simp [CoulombEigenfunction.updateParticle_of_ne _ hi,
      show CoulombEigenfunction.configIndexEquiv N (i, b) ≠
        CoulombEigenfunction.configIndexEquiv N (n, a) from
        fun h ↦ hi (congrArg Prod.fst ((CoulombEigenfunction.configIndexEquiv N).injective h))]

private lemma opNorm_sq_le_sum_single (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) :
    ‖L‖ ^ 2 ≤ ∑ a : Fin 3, ‖L (EuclideanSpace.single a 1)‖ ^ 2 := by
  let S : ℝ := ∑ a : Fin 3, ‖L (EuclideanSpace.single a 1)‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hbound : ‖L‖ ≤ Real.sqrt S := by
    refine ContinuousLinearMap.opNorm_le_bound L (Real.sqrt_nonneg S) fun w ↦ ?_
    have hw_eq : ∑ a : Fin 3, w a • EuclideanSpace.single a 1 = w := by
      simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' w
    have hLw : ‖L w‖ ≤ ∑ a : Fin 3, |w a| * ‖L (EuclideanSpace.single a 1)‖ := by
      conv_lhs => rw [← hw_eq, map_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
      rw [map_smul, norm_smul, Real.norm_eq_abs]
    have hcs : (∑ a : Fin 3, |w a| * ‖L (EuclideanSpace.single a 1)‖) ^ 2 ≤
        (∑ a : Fin 3, |w a| ^ 2) * S := by
      dsimp only [S]
      rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      nlinarith [sq_nonneg (|w 0| * ‖L (EuclideanSpace.single 1 1)‖ -
          |w 1| * ‖L (EuclideanSpace.single 0 1)‖),
        sq_nonneg (|w 0| * ‖L (EuclideanSpace.single 2 1)‖ -
          |w 2| * ‖L (EuclideanSpace.single 0 1)‖),
        sq_nonneg (|w 1| * ‖L (EuclideanSpace.single 2 1)‖ -
          |w 2| * ‖L (EuclideanSpace.single 1 1)‖)]
    have hnorm_w : ∑ a : Fin 3, |w a| ^ 2 = ‖w‖ ^ 2 := by
      simpa only [Real.norm_eq_abs] using (EuclideanSpace.norm_sq_eq w).symm
    rw [hnorm_w] at hcs
    have hLw_sq : ‖L w‖ ^ 2 ≤ (Real.sqrt S * ‖w‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hS_nn]
      have h1 := pow_le_pow_left₀ (norm_nonneg (L w)) hLw 2
      linarith
    have hrhs_nn : 0 ≤ Real.sqrt S * ‖w‖ := mul_nonneg (Real.sqrt_nonneg S) (norm_nonneg w)
    nlinarith [norm_nonneg (L w)]
  calc ‖L‖ ^ 2
      ≤ (Real.sqrt S) ^ 2 := pow_le_pow_left₀ (norm_nonneg L) hbound 2
    _ = S := Real.sq_sqrt hS_nn

private abbrev OtherParticles {N : ℕ} (n : Fin N) : Type :=
  PiLp 2 fun _ : {i : Fin N // i ≠ n} ↦ EuclideanSpace ℝ (Fin 3)

private def splitIns {N : ℕ} (n : Fin N) (xHat : OtherParticles n)
    (v : EuclideanSpace ℝ (Fin 3)) : CoulombEigenfunction.Config N :=
  (CoulombEigenfunction.splitParticleEquiv n).symm (WithLp.toLp 2 (v, xHat))

private lemma norm_splitIns_sq {N : ℕ} (n : Fin N) (xHat : OtherParticles n)
    (v : EuclideanSpace ℝ (Fin 3)) : ‖splitIns n xHat v‖ ^ 2 = ‖v‖ ^ 2 + ‖xHat‖ ^ 2 := by
  rw [splitIns, (CoulombEigenfunction.splitParticleEquiv n).symm.norm_map,
    WithLp.prod_norm_sq_eq_of_L2]
  rfl

private def splitInsCLM {N : ℕ} (n : Fin N) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] CoulombEigenfunction.Config N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ splitIns n 0 v
      map_add' := fun _ _ ↦ by
        simp only [splitIns, ← map_add]
        congr 1
        apply WithLp.ofLp_injective
        rw [WithLp.ofLp_add]
        exact Prod.ext rfl (by simp)
      map_smul' := fun _ _ ↦ by
        simp only [splitIns, ← map_smul]
        congr 1
        apply WithLp.ofLp_injective
        rw [WithLp.ofLp_smul]
        exact Prod.ext rfl (by simp) }

private lemma splitInsCLM_eq_updateParticle {N : ℕ} (n : Fin N) (v : EuclideanSpace ℝ (Fin 3)) :
    splitInsCLM n v = CoulombEigenfunction.updateParticle 0 n v := by
  ext i b
  by_cases hi : i = n
  · subst hi
    change (CoulombEigenfunction.splitParticleEquiv i).symm (WithLp.toLp 2 (v, 0)) i b = _
    simp
  · change (CoulombEigenfunction.splitParticleEquiv n).symm (WithLp.toLp 2 (v, 0)) i b = _
    simp [hi]

private lemma splitIns_eq_add_splitInsCLM {N : ℕ} (n : Fin N) (xHat : OtherParticles n)
    (v : EuclideanSpace ℝ (Fin 3)) :
    splitIns n xHat v = splitIns n xHat 0 + splitInsCLM n v := by
  change splitIns n xHat v = splitIns n xHat 0 + splitIns n 0 v
  simp only [splitIns, ← map_add]
  congr 1
  apply WithLp.ofLp_injective
  rw [WithLp.ofLp_add]
  exact Prod.ext (by simp) (by simp)

private lemma hardy_particle_fderiv_bound {N : ℕ} (n : Fin N)
    {f : CoulombEigenfunction.Config N → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∫ x : CoulombEigenfunction.Config N, ‖f x‖ ^ 2 / ‖x n‖ ^ 2 ≤
      4 * ∑ a : Fin 3, ∫ x : CoulombEigenfunction.Config N,
        ‖fderiv ℝ f x (configOrthonormalBasis N (n, a))‖ ^ 2 := by
  have hcf2 : HasCompactSupport (fun x : CoulombEigenfunction.Config N ↦ ‖f x‖ ^ 2) :=
    hc.comp_left (g := fun z : ℂ ↦ ‖z‖ ^ 2) (by simp)
  have hint_lhs : Integrable
      (fun x : CoulombEigenfunction.Config N ↦ ‖f x‖ ^ 2 / ‖x n‖ ^ 2) volume :=
    ((CoulombEigenfunction.locallyIntegrable_inv_norm_particle_sub_sq n 0)
      |>.integrable_smul_left_of_hasCompactSupport (hf.continuous.norm.pow 2) hcf2).congr
      (ae_of_all _ fun _ ↦ by simp [sub_zero, div_eq_mul_inv])
  have hint_dir : ∀ a : Fin 3, Integrable (fun x : CoulombEigenfunction.Config N ↦
      ‖fderiv ℝ f x (configOrthonormalBasis N (n, a))‖ ^ 2) volume := fun a ↦
    Continuous.integrable_of_hasCompactSupport
      (((ContinuousLinearMap.apply ℝ ℂ (configOrthonormalBasis N (n, a))).continuous.comp
        (hf.continuous_fderiv one_ne_zero)).norm.pow 2)
      ((hc.fderiv ℝ).comp_left
        (g := fun L : CoulombEigenfunction.Config N →L[ℝ] ℂ ↦
          ‖L (configOrthonormalBasis N (n, a))‖ ^ 2) (by simp))
  have hint_rhs : Integrable (fun x : CoulombEigenfunction.Config N ↦
      ∑ a : Fin 3, ‖fderiv ℝ f x (configOrthonormalBasis N (n, a))‖ ^ 2) volume :=
    integrable_finsetSum _ fun a _ ↦ hint_dir a
  let e : CoulombEigenfunction.Config N ≃ᵐ EuclideanSpace ℝ (Fin 3) × OtherParticles n :=
    (CoulombEigenfunction.splitParticleEquiv n).toHomeomorph.toMeasurableEquiv.trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 3))
        (OtherParticles n)).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin 3)) (OtherParticles n)).comp
      (CoulombEigenfunction.measurePreserving_splitParticleEquiv n)
  have hlhs_prod : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × OtherParticles n ↦
      ‖f (splitIns n p.2 p.1)‖ ^ 2 / ‖(splitIns n p.2 p.1) n‖ ^ 2) (volume.prod volume) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint_lhs
  have hrhs_prod : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × OtherParticles n ↦
      ∑ a : Fin 3, ‖fderiv ℝ f (splitIns n p.2 p.1) (configOrthonormalBasis N (n, a))‖ ^ 2)
      (volume.prod volume) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint_rhs
  have hint_eq : ∀ (g : CoulombEigenfunction.Config N → ℝ), Integrable g volume →
      (∫ x : CoulombEigenfunction.Config N, g x) =
        ∫ xHat : OtherParticles n, ∫ v : EuclideanSpace ℝ (Fin 3), g (splitIns n xHat v) :=
    fun g hg ↦ by
      rw [← hmp.symm.integral_comp' (f := e.symm) (g := g)]
      change (∫ p : EuclideanSpace ℝ (Fin 3) × OtherParticles n,
        g (e.symm p) ∂(volume.prod volume)) = _
      have hprod : Integrable
          (fun p : EuclideanSpace ℝ (Fin 3) × OtherParticles n ↦ g (e.symm p))
          (volume.prod volume) :=
        (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hg
      exact integral_prod_symm _ hprod
  rw [← integral_finsetSum _ fun a _ ↦ hint_dir a,
    hint_eq _ hint_lhs, hint_eq _ hint_rhs, ← integral_const_mul]
  refine integral_mono hlhs_prod.integral_prod_right (hrhs_prod.integral_prod_right.const_mul 4)
    fun xHat ↦ ?_
  let g : EuclideanSpace ℝ (Fin 3) → ℂ := fun v ↦ f (splitIns n xHat v)
  have haff : g = fun v ↦ f (splitIns n xHat 0 + splitInsCLM n v) :=
    funext fun v ↦ congrArg f (splitIns_eq_add_splitInsCLM n xHat v)
  have hg_cd : ContDiff ℝ 1 g := by
    rw [haff]
    exact hf.comp (contDiff_const.add (splitInsCLM n).contDiff)
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : CoulombEigenfunction.Config N)
  have hg_cpt : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) R) fun v hv ↦ by
      have hmem := hR (subset_tsupport f (Function.mem_support.mpr hv))
      rw [mem_closedBall_zero_iff] at hmem ⊢
      have hle : ‖v‖ ^ 2 ≤ ‖splitIns n xHat v‖ ^ 2 := by
        rw [norm_splitIns_sq]
        linarith [sq_nonneg ‖xHat‖]
      nlinarith [norm_nonneg v, norm_nonneg (splitIns n xHat v)]
  have hdf : ∀ v : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ g v = (fderiv ℝ f (splitIns n xHat v)).comp (splitInsCLM n) := fun v ↦ by
    have hd : HasFDerivAt f (fderiv ℝ f (splitIns n xHat v))
        (splitIns n xHat 0 + splitInsCLM n v) := by
      rw [← splitIns_eq_add_splitInsCLM]
      exact (hf.differentiable one_ne_zero _).hasFDerivAt
    have hdg : HasFDerivAt g ((fderiv ℝ f (splitIns n xHat v)).comp (splitInsCLM n)) v := by
      rw [haff]
      exact (hd.comp v ((hasFDerivAt_const _ v).add (splitInsCLM n).hasFDerivAt)).congr_fderiv
        (by ext w; simp)
    exact hdg.fderiv
  have hdir_eq : ∀ (v : EuclideanSpace ℝ (Fin 3)) (a : Fin 3),
      fderiv ℝ g v (EuclideanSpace.single a 1) =
        fderiv ℝ f (splitIns n xHat v) (configOrthonormalBasis N (n, a)) := fun v a ↦ by
    rw [hdf v, ContinuousLinearMap.comp_apply, splitInsCLM_eq_updateParticle,
      configOrthonormalBasis_apply]
  have hdom_slice : Integrable (fun v ↦ ‖fderiv ℝ g v‖ ^ 2) volume :=
    Continuous.integrable_of_hasCompactSupport
      ((hg_cd.continuous_fderiv one_ne_zero).norm.pow 2)
      ((hg_cpt.fderiv ℝ).comp_left (g := fun L ↦ ‖L‖ ^ 2) (by simp))
  have hsum_slice : Integrable (fun v ↦
      ∑ a : Fin 3, ‖fderiv ℝ f (splitIns n xHat v) (configOrthonormalBasis N (n, a))‖ ^ 2)
      volume := by
    refine integrable_finsetSum _ fun a _ ↦ ?_
    simp_rw [← hdir_eq _ a]
    exact Continuous.integrable_of_hasCompactSupport
      (((ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single a 1)).continuous.comp
        (hg_cd.continuous_fderiv one_ne_zero)).norm.pow 2)
      ((hg_cpt.fderiv ℝ).comp_left
        (g := fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ ↦
          ‖L (EuclideanSpace.single a 1)‖ ^ 2) (by simp))
  have hfst : ∀ v, (splitIns n xHat v) n = v := fun v ↦ by simp [splitIns]
  calc ∫ v, ‖f (splitIns n xHat v)‖ ^ 2 / ‖(splitIns n xHat v) n‖ ^ 2
      = ∫ v, ‖g v‖ ^ 2 / ‖v‖ ^ 2 := by simp_rw [hfst]; rfl
    _ ≤ 4 * ∫ v, ‖fderiv ℝ g v‖ ^ 2 := CoulombEigenfunction.hardy_ineq_three hg_cd hg_cpt
    _ ≤ 4 * ∫ v, ∑ a : Fin 3,
          ‖fderiv ℝ f (splitIns n xHat v) (configOrthonormalBasis N (n, a))‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (integral_mono hdom_slice hsum_slice fun v ↦ ?_)
          (by norm_num)
        simpa only [hdir_eq v] using opNorm_sq_le_sum_single (fderiv ℝ g v)

/-- Explicit uniform lower bound $\gamma_{N,Z} = -2 Z^2 N$ for the $N$-electron atomic Coulomb
Schrödinger operator. -/
def atomicLowerBound (N : ℕ) (Z : ℝ) : ℝ := -(2 * Z ^ 2 * (N : ℝ))

/-- Definitional unfolding of `LiebThirring.atomicLowerBound`. -/
theorem atomicLowerBound_def (N : ℕ) (Z : ℝ) :
    atomicLowerBound N Z = -(2 * Z ^ 2 * (N : ℝ)) := by
  rw [atomicLowerBound]

/-- At `N = 0`, `atomicLowerBound 0 Z` vanishes. -/
@[simp]
theorem atomicLowerBound_zero_left (Z : ℝ) : atomicLowerBound 0 Z = 0 := by
  simp [atomicLowerBound_def]

/-- At `Z = 0`, `atomicLowerBound N 0` vanishes. -/
@[simp]
theorem atomicLowerBound_zero_right (N : ℕ) : atomicLowerBound N 0 = 0 := by
  simp [atomicLowerBound_def]

/-- `atomicCore N q Z` is bounded below by `atomicLowerBound N Z = -2 Z^2 N`. -/
theorem hasLowerBound_atomicCore (N q : ℕ) (Z : ℝ) :
    (atomicCore N q Z).HasLowerBound (atomicLowerBound N Z) := by
  intro ψ
  obtain ⟨Φ, hΦ, hψ⟩ := mem_atomicCore_domain_iff.mp ψ.property
  let b := configOrthonormalBasis N
  have hnorm_sq : ‖(ψ : AntisymmetricSpace N q)‖ ^ 2 =
      ∑ s : Fin N → Fin q, ∫ x : CoulombEigenfunction.Config N, ‖Φ (x, s)‖ ^ 2 := by
    rw [show ‖(ψ : AntisymmetricSpace N q)‖ =
        ‖((ψ : AntisymmetricSpace N q) : ManyBodySpace N q)‖ from rfl,
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
      ← integral_re (L2.integrable_inner _ _),
      integral_manyBodyMeasure ((L2.integrable_inner _ _).re)]
    refine Finset.sum_congr rfl fun s _ ↦ integral_congr_ae ?_
    filter_upwards [(ae_manyBodyMeasure_iff.mp hψ) s] with x hx
    rw [← InnerProductSpace.norm_sq_eq_re_inner, hx]
  have hre_inner : RCLike.re ⟪(ψ : AntisymmetricSpace N q), atomicCore N q Z ψ⟫_ℂ =
      ∑ s : Fin N → Fin q,
        ((1 / 2 : ℝ) *
            (∑ n : Fin N, ∑ a : Fin 3, ∫ x : CoulombEigenfunction.Config N,
              ‖fderiv ℝ (fun y ↦ Φ (y, s)) x (b (n, a))‖ ^ 2) +
          ∫ x : CoulombEigenfunction.Config N,
            atomicCoulombPotential N Z x * ‖Φ (x, s)‖ ^ 2) := by
    rw [inner_atomicCore_eq_sum b ψ ψ hΦ hΦ hψ hψ, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hkin_eq : ∀ p : Fin N × Fin 3,
        (∫ x : CoulombEigenfunction.Config N,
          starRingEnd ℂ (fderiv ℝ (fun y ↦ Φ (y, s)) x (b p)) *
            fderiv ℝ (fun y ↦ Φ (y, s)) x (b p)) =
          ((∫ x : CoulombEigenfunction.Config N,
            ‖fderiv ℝ (fun y ↦ Φ (y, s)) x (b p)‖ ^ 2 : ℝ) : ℂ) := fun p ↦ by
      calc (∫ x : CoulombEigenfunction.Config N,
            starRingEnd ℂ (fderiv ℝ (fun y ↦ Φ (y, s)) x (b p)) *
              fderiv ℝ (fun y ↦ Φ (y, s)) x (b p))
          = ∫ x : CoulombEigenfunction.Config N,
              ((‖fderiv ℝ (fun y ↦ Φ (y, s)) x (b p)‖ ^ 2 : ℝ) : ℂ) :=
            integral_congr_ae (ae_of_all _ fun x ↦ by
              dsimp only
              rw [Complex.conj_mul']
              push_cast
              ring)
        _ = ((∫ x : CoulombEigenfunction.Config N,
              ‖fderiv ℝ (fun y ↦ Φ (y, s)) x (b p)‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
    have hpot_eq : (∫ x : CoulombEigenfunction.Config N,
        (atomicCoulombPotential N Z x : ℂ) * starRingEnd ℂ (Φ (x, s)) * Φ (x, s)) =
          ((∫ x : CoulombEigenfunction.Config N,
            atomicCoulombPotential N Z x * ‖Φ (x, s)‖ ^ 2 : ℝ) : ℂ) := by
      calc (∫ x : CoulombEigenfunction.Config N,
            (atomicCoulombPotential N Z x : ℂ) * starRingEnd ℂ (Φ (x, s)) * Φ (x, s))
          = ∫ x : CoulombEigenfunction.Config N,
              ((atomicCoulombPotential N Z x * ‖Φ (x, s)‖ ^ 2 : ℝ) : ℂ) :=
            integral_congr_ae (ae_of_all _ fun x ↦ by
              dsimp only
              rw [mul_assoc, Complex.conj_mul']
              push_cast
              ring)
        _ = ((∫ x : CoulombEigenfunction.Config N,
              atomicCoulombPotential N Z x * ‖Φ (x, s)‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
    simp_rw [hkin_eq, hpot_eq]
    rw [Fintype.sum_prod_type]
    have hcast : (1 / 2 : ℂ) *
        (∑ n : Fin N, ∑ a : Fin 3,
          ((∫ x : CoulombEigenfunction.Config N,
            ‖fderiv ℝ (fun y ↦ Φ (y, s)) x (b (n, a))‖ ^ 2 : ℝ) : ℂ)) +
        ((∫ x : CoulombEigenfunction.Config N,
          atomicCoulombPotential N Z x * ‖Φ (x, s)‖ ^ 2 : ℝ) : ℂ) =
      (((1 / 2 : ℝ) *
          (∑ n : Fin N, ∑ a : Fin 3, ∫ x : CoulombEigenfunction.Config N,
            ‖fderiv ℝ (fun y ↦ Φ (y, s)) x (b (n, a))‖ ^ 2) +
        ∫ x : CoulombEigenfunction.Config N,
          atomicCoulombPotential N Z x * ‖Φ (x, s)‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast]
    exact RCLike.ofReal_re _
  obtain ⟨hΦ_cd, hΦ_cpt, _⟩ := isSmoothCompactAntisym_iff.mp hΦ
  rw [atomicLowerBound_def, hnorm_sq, hre_inner, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  let f : CoulombEigenfunction.Config N → ℂ := fun x ↦ Φ (x, s)
  have hf_cd1 : ContDiff ℝ 1 f := (hΦ_cd s).of_le (by simp)
  have hf_cpt : HasCompactSupport f := hΦ_cpt s
  have hkin_sum : (1 / 8 : ℝ) *
      (∑ n : Fin N, ∫ x : CoulombEigenfunction.Config N, ‖f x‖ ^ 2 / ‖x n‖ ^ 2) ≤
      (1 / 2 : ℝ) * ∑ n : Fin N, ∑ a : Fin 3,
        ∫ x : CoulombEigenfunction.Config N, ‖fderiv ℝ f x (b (n, a))‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    linarith [hardy_particle_fderiv_bound n hf_cd1 hf_cpt]
  have hcf2 : HasCompactSupport (fun x : CoulombEigenfunction.Config N ↦ ‖f x‖ ^ 2) :=
    hf_cpt.comp_left (g := fun z : ℂ ↦ ‖z‖ ^ 2) (by simp)
  have hhardy_int : ∀ n : Fin N, Integrable
      (fun x : CoulombEigenfunction.Config N ↦ ‖f x‖ ^ 2 / ‖x n‖ ^ 2) volume := fun n ↦
    ((CoulombEigenfunction.locallyIntegrable_inv_norm_particle_sub_sq n 0)
      |>.integrable_smul_left_of_hasCompactSupport (hf_cd1.continuous.norm.pow 2) hcf2).congr
      (ae_of_all _ fun _ ↦ by simp [sub_zero, div_eq_mul_inv])
  have hf2_int : Integrable (fun x : CoulombEigenfunction.Config N ↦ ‖f x‖ ^ 2) volume :=
    (hf_cd1.continuous.norm.pow 2).integrable_of_hasCompactSupport hcf2
  have hpot_int : Integrable (fun x : CoulombEigenfunction.Config N ↦
      atomicCoulombPotential N Z x * ‖f x‖ ^ 2) volume :=
    ((CoulombEigenfunction.locallyIntegrable_coulombPotential N
        (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ Z))
      |>.integrable_smul_right_of_hasCompactSupport (hf_cd1.continuous.norm.pow 2) hcf2).congr
      (ae_of_all _ fun _ ↦ by simp [atomicCoulombPotential_def, smul_eq_mul])
  have hpt : ∀ x : CoulombEigenfunction.Config N,
      -(2 * Z ^ 2 * (N : ℝ)) * ‖f x‖ ^ 2 ≤
        (1 / 8 : ℝ) * (∑ n : Fin N, ‖f x‖ ^ 2 / ‖x n‖ ^ 2) +
          atomicCoulombPotential N Z x * ‖f x‖ ^ 2 := fun x ↦ by
    simp only [atomicCoulombPotential_eq, add_mul, neg_mul, Finset.sum_mul, Finset.mul_sum]
    have hrep_nn : 0 ≤ ∑ m : Fin N, ∑ n : Fin N,
        (if m < n then (1 : ℝ) / ‖x m - x n‖ else 0) * ‖f x‖ ^ 2 :=
      Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun n _ ↦
        mul_nonneg (by split_ifs <;> positivity) (sq_nonneg _)
    have hsum_n : -(2 * Z ^ 2 * (N : ℝ)) * ‖f x‖ ^ 2 =
        ∑ _n : Fin N, -(2 * Z ^ 2) * ‖f x‖ ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hnuc_ge : (∑ _n : Fin N, -(2 * Z ^ 2) * ‖f x‖ ^ 2) ≤
        (∑ n : Fin N, (1 / 8 : ℝ) * (‖f x‖ ^ 2 / ‖x n‖ ^ 2)) -
          ∑ n : Fin N, Z / ‖x n‖ * ‖f x‖ ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      by_cases hxn : ‖x n‖ = 0
      · have hnn : 0 ≤ 2 * Z ^ 2 * ‖f x‖ ^ 2 := by positivity
        simp only [hxn, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
          mul_zero, zero_mul, sub_zero]
        linarith
      · have hsq : 0 ≤ (1 / 8 : ℝ) * ((‖x n‖⁻¹ - 4 * Z) ^ 2) * ‖f x‖ ^ 2 := by positivity
        have hexp : (1 / 8 : ℝ) * (‖f x‖ ^ 2 / ‖x n‖ ^ 2) - Z / ‖x n‖ * ‖f x‖ ^ 2 -
            (-(2 * Z ^ 2) * ‖f x‖ ^ 2) =
            (1 / 8 : ℝ) * ((‖x n‖⁻¹ - 4 * Z) ^ 2) * ‖f x‖ ^ 2 := by
          rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
          ring
        linarith
    linarith
  have hint_comb : (-(2 * Z ^ 2 * (N : ℝ))) * (∫ x, ‖f x‖ ^ 2) ≤
      (1 / 8 : ℝ) * (∑ n : Fin N, ∫ x, ‖f x‖ ^ 2 / ‖x n‖ ^ 2) +
        ∫ x, atomicCoulombPotential N Z x * ‖f x‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_finsetSum _ fun n _ ↦ hhardy_int n,
      ← integral_const_mul,
      ← integral_add ((integrable_finsetSum _ fun n _ ↦ hhardy_int n).const_mul _) hpot_int]
    exact integral_mono (hf2_int.const_mul _)
      (((integrable_finsetSum _ fun n _ ↦ hhardy_int n).const_mul _).add hpot_int) hpt
  linarith

/-! ### Friedrichs Self-Adjoint Atomic Coulomb Hamiltonian $H_{N,Z}$ -/

/-- The self-adjoint non-relativistic $N$-fermion ($q$-spin) atomic Coulomb Hamiltonian $H_{N,Z}$,
defined as the Friedrichs extension of `atomicCore N q Z` on `AntisymmetricSpace N q`. -/
def atomicHamiltonian (N q : ℕ) (Z : ℝ) :
    AntisymmetricSpace N q →ₗ.[ℂ] AntisymmetricSpace N q :=
  LinearPMap.friedrichsExtension (atomicCore N q Z)
    (isFormalAdjoint_atomicCore N q Z) (hasLowerBound_atomicCore N q Z)

/-- Definitional unfolding of `LiebThirring.atomicHamiltonian`. -/
theorem atomicHamiltonian_def (N q : ℕ) (Z : ℝ) :
    atomicHamiltonian N q Z =
      LinearPMap.friedrichsExtension (atomicCore N q Z)
        (isFormalAdjoint_atomicCore N q Z) (hasLowerBound_atomicCore N q Z) := by
  rw [atomicHamiltonian]

/-- `atomicHamiltonian N q Z` extends `atomicCore N q Z`. -/
theorem le_atomicHamiltonian (N q : ℕ) (Z : ℝ) :
    atomicCore N q Z ≤ atomicHamiltonian N q Z := by
  rw [atomicHamiltonian_def]
  exact LinearPMap.le_friedrichsExtension (atomicCore N q Z) (dense_atomicCore_domain N q Z)
    (isFormalAdjoint_atomicCore N q Z) (hasLowerBound_atomicCore N q Z)

/-- `(atomicHamiltonian N q Z).domain` is dense in `AntisymmetricSpace N q`. -/
theorem dense_atomicHamiltonian_domain (N q : ℕ) (Z : ℝ) :
    Dense ((atomicHamiltonian N q Z).domain : Set (AntisymmetricSpace N q)) := by
  rw [atomicHamiltonian_def]
  exact LinearPMap.dense_friedrichsExtension_domain (atomicCore N q Z)
    (dense_atomicCore_domain N q Z) (isFormalAdjoint_atomicCore N q Z)
    (hasLowerBound_atomicCore N q Z)

/-- `atomicHamiltonian N q Z` is symmetric (`IsFormalAdjoint`). -/
theorem isFormalAdjoint_atomicHamiltonian (N q : ℕ) (Z : ℝ) :
    (atomicHamiltonian N q Z).IsFormalAdjoint (atomicHamiltonian N q Z) := by
  rw [atomicHamiltonian_def]
  exact LinearPMap.isFormalAdjoint_friedrichsExtension (atomicCore N q Z)
    (dense_atomicCore_domain N q Z) (isFormalAdjoint_atomicCore N q Z)
    (hasLowerBound_atomicCore N q Z)

/-- `atomicHamiltonian N q Z` preserves the lower bound `atomicLowerBound N Z = -2 Z^2 N`. -/
theorem hasLowerBound_atomicHamiltonian (N q : ℕ) (Z : ℝ) :
    (atomicHamiltonian N q Z).HasLowerBound (atomicLowerBound N Z) := by
  rw [atomicHamiltonian_def]
  exact LinearPMap.hasLowerBound_friedrichsExtension (atomicCore N q Z)
    (dense_atomicCore_domain N q Z) (isFormalAdjoint_atomicCore N q Z)
    (hasLowerBound_atomicCore N q Z)

/-- `atomicHamiltonian N q Z` is self-adjoint on `AntisymmetricSpace N q`. -/
theorem isSelfAdjoint_atomicHamiltonian (N q : ℕ) (Z : ℝ) :
    IsSelfAdjoint (atomicHamiltonian N q Z) := by
  rw [atomicHamiltonian_def]
  exact LinearPMap.isSelfAdjoint_friedrichsExtension (atomicCore N q Z)
    (dense_atomicCore_domain N q Z) (isFormalAdjoint_atomicCore N q Z)
    (hasLowerBound_atomicCore N q Z)

/-- Every vector in `(atomicHamiltonian N q Z).domain` is approximated in both $L^2$ norm and
quadratic form expectation by vectors in `(atomicCore N q Z).domain`. -/
theorem exists_seq_tendsto_energy_atomicHamiltonian (N q : ℕ) (Z : ℝ)
    (y : (atomicHamiltonian N q Z).domain) :
    ∃ x : ℕ → (atomicCore N q Z).domain,
      Tendsto (fun n ↦ (x n : AntisymmetricSpace N q)) atTop (𝓝 (y : AntisymmetricSpace N q)) ∧
      Tendsto (fun n ↦ RCLike.re ⟪(x n : AntisymmetricSpace N q), atomicCore N q Z (x n)⟫_ℂ)
        atTop (𝓝 (RCLike.re ⟪(y : AntisymmetricSpace N q), atomicHamiltonian N q Z y⟫_ℂ)) := by
  let y' : (LinearPMap.friedrichsExtension (atomicCore N q Z)
      (isFormalAdjoint_atomicCore N q Z) (hasLowerBound_atomicCore N q Z)).domain :=
    ⟨(y : AntisymmetricSpace N q), by simpa only [← atomicHamiltonian_def] using y.property⟩
  obtain ⟨x, hx_lim, hx_en, _⟩ := LinearPMap.exists_seq_tendsto_energy_friedrichsExtension
    (atomicCore N q Z) (dense_atomicCore_domain N q Z) (isFormalAdjoint_atomicCore N q Z)
    (hasLowerBound_atomicCore N q Z) y'
  have hy_eq : LinearPMap.friedrichsExtension (atomicCore N q Z)
      (isFormalAdjoint_atomicCore N q Z) (hasLowerBound_atomicCore N q Z) y' =
      atomicHamiltonian N q Z y := by
    simp only [atomicHamiltonian]
    rfl
  rw [hy_eq] at hx_en
  exact ⟨x, hx_lim, hx_en⟩

/-! ### Quantum Ground State Energy $E_{\mathrm{Q}}(q, Z)$ and Rayleigh–Ritz Principle -/

/-- The neutral $q$-spin atomic ground state energy $E_{\mathrm{Q}}(q, Z) = \inf \sigma(H_{Z,Z})$
for nuclear charge and electron number `Z`. -/
def atomicGroundStateEnergy (q : ℕ) (Z : ℕ) : ℝ :=
  sInf (Complex.re '' (atomicHamiltonian Z q (Z : ℝ)).spectrum)

/-- Definitional unfolding of `LiebThirring.atomicGroundStateEnergy`. -/
theorem atomicGroundStateEnergy_def (q : ℕ) (Z : ℕ) :
    atomicGroundStateEnergy q Z =
      sInf (Complex.re '' (atomicHamiltonian Z q (Z : ℝ)).spectrum) := by
  rw [atomicGroundStateEnergy]

private lemma ofReal_mem_resolventSet_of_hasLowerBound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} {γ μ : ℝ}
    (hA : IsSelfAdjoint A) (hbound : A.HasLowerBound γ) (hμ : μ < γ) :
    (μ : ℂ) ∈ A.continuousResolventSet :=
  hA.mem_continuousResolventSet_of_norm_le (sub_pos.mpr hμ) fun x ↦ by
    rw [norm_sub_rev]
    exact hbound.mul_norm_le_norm_sub_smul μ x

private lemma le_re_of_mem_spectrum_of_hasLowerBound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} {γ : ℝ}
    (hA : IsSelfAdjoint A) (hbound : A.HasLowerBound γ) {z : ℂ} (hz : z ∈ A.spectrum) :
    z.im = 0 ∧ γ ≤ z.re := by
  have him : z.im = 0 := hA.spectrum_subset_im_eq_zero hz
  refine ⟨him, ?_⟩
  by_contra hlt
  push Not at hlt
  have hzeq : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl him.symm
  have hres := ofReal_mem_resolventSet_of_hasLowerBound hA hbound hlt
  rw [hzeq] at hres
  exact (A.mem_spectrum_iff z).mp hz hres

private lemma hasLowerBound_of_forall_mem_spectrum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} {γ μ : ℝ}
    (hA : IsSelfAdjoint A) (hbound : A.HasLowerBound γ)
    (hμ_spec : ∀ z ∈ A.spectrum, μ ≤ z.re) :
    A.HasLowerBound μ := by
  let lam : ℝ := min γ μ - 1
  have hlam_γ : lam < γ := (sub_one_lt (min γ μ)).trans_le (min_le_left γ μ)
  have hlam_μ : lam < μ := (sub_one_lt (min γ μ)).trans_le (min_le_right γ μ)
  have hsub_pos : 0 < μ - lam := sub_pos.mpr hlam_μ
  have hz : (lam : ℂ) ∈ A.continuousResolventSet :=
    ofReal_mem_resolventSet_of_hasLowerBound hA hbound hlam_γ
  let S : H →L[ℂ] H := -A.resolvent (lam : ℂ)
  have hS : IsSelfAdjoint S := (hA.isSelfAdjoint_resolvent hz (by simp)).neg
  let c : ℝ := (μ - lam)⁻¹
  have hspec_nn : ∀ s ∈ _root_.spectrum ℝ S, 0 ≤ c * s - s ^ 2 := by
    intro s hs
    by_cases hs0 : s = 0
    · simp [hs0]
    · have hsC : (s : ℂ) ∈ _root_.spectrum ℂ S := by
        rw [_root_.spectrum.mem_iff] at hs ⊢
        intro hu; apply hs
        rwa [IsScalarTower.algebraMap_apply ℝ ℂ (H →L[ℂ] H) s]
      have hneg_sC : (-(s : ℂ)) ∈ _root_.spectrum ℂ (A.resolvent (lam : ℂ)) := by
        rw [_root_.spectrum.mem_iff] at hsC ⊢
        intro hu; apply hsC
        have heq : algebraMap ℂ (H →L[ℂ] H) (s : ℂ) - S =
            -(algebraMap ℂ (H →L[ℂ] H) (-(s : ℂ)) - A.resolvent (lam : ℂ)) := by
          dsimp [S]; rw [map_neg]; abel
        rw [heq]; exact hu.neg
      have hnot_res : (lam : ℂ) - (-(s : ℂ))⁻¹ ∉ A.continuousResolventSet := by
        intro hmem_res
        exact (TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hz
          (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hs0))).mpr hmem_res hneg_sC
      have hz_spec : (lam : ℂ) - (-(s : ℂ))⁻¹ ∈ A.spectrum := (A.mem_spectrum_iff _).mpr hnot_res
      have hz_re : ((lam : ℂ) - (-(s : ℂ))⁻¹).re = lam + s⁻¹ := by
        have hcast : (lam : ℂ) - (-(s : ℂ))⁻¹ = ((lam + s⁻¹ : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, Complex.ofReal_re]
      have hle_inv : μ - lam ≤ s⁻¹ := by
        have := hμ_spec _ hz_spec; rw [hz_re] at this; linarith
      have hs_pos : 0 < s := inv_pos.mp (hsub_pos.trans_le hle_inv)
      have hs_le_c : s ≤ c := by simpa only [c, inv_inv] using inv_anti₀ hsub_pos hle_inv
      nlinarith
  have hcfc_nn : 0 ≤ cfc (fun s : ℝ ↦ c * s - s ^ 2) S := cfc_nonneg hspec_nn
  have hcfc_eq : cfc (fun s : ℝ ↦ c * s - s ^ 2) S = c • S - S ^ 2 := by
    rw [cfc_sub (fun s : ℝ ↦ c * s) (fun s : ℝ ↦ s ^ 2) S
        (continuous_const.mul continuous_id).continuousOn
        (continuous_id.pow 2).continuousOn,
      cfc_const_mul c (fun s : ℝ ↦ s) S, cfc_pow (fun s : ℝ ↦ s) 2 S,
      show cfc (fun s : ℝ ↦ s) S = S from cfc_id ℝ S]
  rw [hcfc_eq] at hcfc_nn
  have hpos : (c • S - S ^ 2).IsPositive := by simpa using ContinuousLinearMap.le_def.mp hcfc_nn
  intro x
  let y : H := A x - (lam : ℂ) • (x : H)
  have hSy : S y = (x : H) := by
    change (-A.resolvent (lam : ℂ)) (A x - (lam : ℂ) • (x : H)) = (x : H)
    rw [neg_apply, ← map_neg, neg_sub]
    exact A.resolvent_smul_sub_apply hz x
  have hre_pos := hpos.re_inner_nonneg_left y
  have hinner_calc : ⟪(c • S - S ^ 2) y, y⟫_ℂ =
      (c : ℂ) * ⟪(x : H), y⟫_ℂ - ⟪(x : H), (x : H)⟫_ℂ := by
    have hS2y : (S ^ 2) y = S (x : H) := by rw [sq, mul_apply_eq_comp, hSy]
    have hS_adj : ⟪S (x : H), y⟫_ℂ = ⟪(x : H), (x : H)⟫_ℂ := by
      have hadj : S.adjoint = S := ContinuousLinearMap.isSelfAdjoint_iff'.mp hS
      calc ⟪S (x : H), y⟫_ℂ
          = ⟪(x : H), S.adjoint y⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right S (x : H) y).symm
        _ = ⟪(x : H), (x : H)⟫_ℂ := by rw [hadj, hSy]
    have hc_smul : (c • S) y = (c : ℂ) • (x : H) := by
      rw [smul_apply, hSy, Complex.coe_smul]
    rw [sub_apply, hc_smul, hS2y, inner_sub_left, inner_smul_left, Complex.conj_ofReal, hS_adj]
  have hself : (⟪(x : H), (x : H)⟫_ℂ).re = ‖(x : H)‖ ^ 2 :=
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (x : H)).symm
  have hxy : (⟪(x : H), y⟫_ℂ).re = (⟪(x : H), A x⟫_ℂ).re - lam * ‖(x : H)‖ ^ 2 := by
    have hy_eq : y = A x - (lam : ℂ) • (x : H) := rfl
    rw [hy_eq, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul, hself]
  rw [hinner_calc, map_sub, RCLike.re_to_complex, Complex.re_ofReal_mul, hxy,
    RCLike.re_to_complex, hself] at hre_pos
  have hc_mul : (μ - lam) * c = 1 := mul_inv_cancel₀ hsub_pos.ne'
  have hmul := mul_le_mul_of_nonneg_left hre_pos hsub_pos.le
  have hcalc : (μ - lam) * (c * ((⟪(x : H), A x⟫_ℂ).re - lam * ‖(x : H)‖ ^ 2) - ‖(x : H)‖ ^ 2) =
      (⟪(x : H), A x⟫_ℂ).re - μ * ‖(x : H)‖ ^ 2 := by
    calc (μ - lam) * (c * ((⟪(x : H), A x⟫_ℂ).re - lam * ‖(x : H)‖ ^ 2) - ‖(x : H)‖ ^ 2)
        = ((μ - lam) * c) * ((⟪(x : H), A x⟫_ℂ).re - lam * ‖(x : H)‖ ^ 2) -
            (μ - lam) * ‖(x : H)‖ ^ 2 := by ring
      _ = (⟪(x : H), A x⟫_ℂ).re - μ * ‖(x : H)‖ ^ 2 := by rw [hc_mul, one_mul]; ring
  rw [RCLike.re_to_complex]
  linarith

private lemma nonempty_spectrum_of_nontrivial {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {A : H →ₗ.[ℂ] H} {γ : ℝ}
    (hA : IsSelfAdjoint A) (hd : Dense (A.domain : Set H)) (hbound : A.HasLowerBound γ) :
    A.spectrum.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨v, hv0⟩ := exists_ne (0 : H)
  obtain ⟨u, hu_dist, hu_mem⟩ := Metric.dense_iff.mp hd v (‖v‖ / 2)
    (half_pos (norm_pos_iff.mpr hv0))
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    rw [hu0, mem_ball, dist_zero_left] at hu_dist
    linarith [norm_nonneg v]
  let x : A.domain := ⟨u, hu_mem⟩
  have hx_pos : 0 < ‖(x : H)‖ ^ 2 := pow_pos (norm_pos_iff.mpr hu_ne) 2
  let μ : ℝ := RCLike.re ⟪(x : H), A x⟫_ℂ / ‖(x : H)‖ ^ 2 + 1
  have hlb := hasLowerBound_of_forall_mem_spectrum hA hbound
    (μ := μ) (fun _ hz ↦ by rw [hemp] at hz; cases hz) x
  have hmul : μ * ‖(x : H)‖ ^ 2 = RCLike.re ⟪(x : H), A x⟫_ℂ + ‖(x : H)‖ ^ 2 := by
    dsimp [μ]; rw [add_mul, div_mul_cancel₀ _ hx_pos.ne', one_mul]
  linarith

private lemma sInf_re_spectrum_eq_sInf_rayleigh {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {A : H →ₗ.[ℂ] H} {γ : ℝ}
    (hA : IsSelfAdjoint A) (hd : Dense (A.domain : Set H)) (hbound : A.HasLowerBound γ) :
    sInf (Complex.re '' A.spectrum) =
      sInf {E : ℝ | ∃ ψ : A.domain, ‖(ψ : H)‖ = 1 ∧ E = (⟪(ψ : H), A ψ⟫_ℂ).re} := by
  let RSet : Set ℝ := {E : ℝ | ∃ ψ : A.domain, ‖(ψ : H)‖ = 1 ∧ E = (⟪(ψ : H), A ψ⟫_ℂ).re}
  have hspec_ne : (Complex.re '' A.spectrum).Nonempty :=
    (nonempty_spectrum_of_nontrivial hA hd hbound).image Complex.re
  have hspec_bdd : BddBelow (Complex.re '' A.spectrum) :=
    ⟨γ, by rintro _ ⟨z, hz, rfl⟩; exact (le_re_of_mem_spectrum_of_hasLowerBound hA hbound hz).2⟩
  have hA_lb_gs : A.HasLowerBound (sInf (Complex.re '' A.spectrum)) :=
    hasLowerBound_of_forall_mem_spectrum hA hbound fun z hz ↦ csInf_le hspec_bdd ⟨z, hz, rfl⟩
  have hR_ne : RSet.Nonempty := by
    obtain ⟨v, hv0⟩ := exists_ne (0 : H)
    obtain ⟨u, hu_dist, hu_mem⟩ := Metric.dense_iff.mp hd v (‖v‖ / 2)
      (half_pos (norm_pos_iff.mpr hv0))
    have hu_ne : u ≠ 0 := fun hu0 ↦ by
      rw [hu0, mem_ball, dist_zero_left] at hu_dist; linarith [norm_nonneg v]
    let ψ : A.domain := ((‖u‖⁻¹ : ℝ) : ℂ) • ⟨u, hu_mem⟩
    have hψ_norm : ‖(ψ : H)‖ = 1 := by
      change ‖((‖u‖⁻¹ : ℝ) : ℂ) • u‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
    exact ⟨_, ψ, hψ_norm, rfl⟩
  have hR_bdd : BddBelow RSet :=
    ⟨sInf (Complex.re '' A.spectrum), fun _ ⟨ψ, hψ_norm, hE⟩ ↦ by
      subst hE; simpa [hψ_norm] using hA_lb_gs ψ⟩
  refine le_antisymm (le_csInf hR_ne fun _ ⟨ψ, hψ_norm, hE⟩ ↦ by
    subst hE; simpa [hψ_norm] using hA_lb_gs ψ) ?_
  have hA_lb_R : A.HasLowerBound (sInf RSet) := by
    intro x
    by_cases hx0 : (x : H) = 0
    · have hx_sub : x = 0 := Subtype.ext hx0
      simp [hx_sub]
    · have hn_ne : ‖(x : H)‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
      let ψ : A.domain := ((‖(x : H)‖⁻¹ : ℝ) : ℂ) • x
      have hψ_val : (ψ : H) = ((‖(x : H)‖⁻¹ : ℝ) : ℂ) • (x : H) := rfl
      have hA_val : A ψ = ((‖(x : H)‖⁻¹ : ℝ) : ℂ) • A x := A.map_smul _ x
      have hψ_norm : ‖(ψ : H)‖ = 1 := by
        rw [hψ_val, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn_ne]
      have hle : sInf RSet ≤ (⟪(ψ : H), A ψ⟫_ℂ).re := csInf_le hR_bdd ⟨ψ, hψ_norm, rfl⟩
      have hscale : (⟪(ψ : H), A ψ⟫_ℂ).re = ‖(x : H)‖⁻¹ ^ 2 * (⟪(x : H), A x⟫_ℂ).re := by
        rw [hψ_val, hA_val, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← sq]
      rw [hscale] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖(x : H)‖)
      have hcancel : ‖(x : H)‖ ^ 2 * (‖(x : H)‖⁻¹ ^ 2 * (⟪(x : H), A x⟫_ℂ).re) =
          (⟪(x : H), A x⟫_ℂ).re := by field_simp [hn_ne]
      rw [RCLike.re_to_complex]
      linarith
  refine le_csInf hspec_ne ?_
  rintro _ ⟨z, hz, rfl⟩
  exact (le_re_of_mem_spectrum_of_hasLowerBound hA hA_lb_R hz).2

/-- The real parts of `(atomicHamiltonian N q Z).spectrum` are bounded below by
`atomicLowerBound N Z`. -/
theorem bddBelow_re_atomicHamiltonian_spectrum (N q : ℕ) (Z : ℝ) :
    BddBelow (Complex.re '' (atomicHamiltonian N q Z).spectrum) :=
  ⟨atomicLowerBound N Z, by
    rintro _ ⟨z, hz, rfl⟩
    exact (le_re_of_mem_spectrum_of_hasLowerBound (isSelfAdjoint_atomicHamiltonian N q Z)
      (hasLowerBound_atomicHamiltonian N q Z) hz).2⟩

/-- The vacuum Hamiltonian `atomicHamiltonian 0 q Z` has nonempty spectrum for all `q : ℕ` and
`Z : ℝ`. -/
theorem nonempty_atomicHamiltonian_spectrum_zero (q : ℕ) (Z : ℝ) :
    (atomicHamiltonian 0 q Z).spectrum.Nonempty := by
  have : Nontrivial (AntisymmetricSpace 0 q) := nontrivial_antisymmetricSpace_zero q
  exact nonempty_spectrum_of_nontrivial (isSelfAdjoint_atomicHamiltonian 0 q Z)
    (dense_atomicHamiltonian_domain 0 q Z) (hasLowerBound_atomicHamiltonian 0 q Z)

/-- For `q ≥ 1`, the spectrum of `atomicHamiltonian N q Z` is nonempty. -/
theorem nonempty_atomicHamiltonian_spectrum (N : ℕ) {q : ℕ} (hq : 1 ≤ q) (Z : ℝ) :
    (atomicHamiltonian N q Z).spectrum.Nonempty := by
  have : Nontrivial (AntisymmetricSpace N q) := nontrivial_antisymmetricSpace N hq
  exact nonempty_spectrum_of_nontrivial (isSelfAdjoint_atomicHamiltonian N q Z)
    (dense_atomicHamiltonian_domain N q Z) (hasLowerBound_atomicHamiltonian N q Z)

/-- **Rayleigh–Ritz variational characterization** of `atomicGroundStateEnergy q Z` for `q ≥ 1`. -/
theorem atomicGroundStateEnergy_eq_sInf_rayleigh {q : ℕ} (hq : 1 ≤ q) (Z : ℕ) :
    atomicGroundStateEnergy q Z =
      sInf {E : ℝ | ∃ ψ : (atomicHamiltonian Z q (Z : ℝ)).domain,
        ‖(ψ : AntisymmetricSpace Z q)‖ = 1 ∧
          E = (⟪(ψ : AntisymmetricSpace Z q), atomicHamiltonian Z q (Z : ℝ) ψ⟫_ℂ).re} := by
  have : Nontrivial (AntisymmetricSpace Z q) := nontrivial_antisymmetricSpace Z hq
  rw [atomicGroundStateEnergy_def]
  exact sInf_re_spectrum_eq_sInf_rayleigh (isSelfAdjoint_atomicHamiltonian Z q (Z : ℝ))
    (dense_atomicHamiltonian_domain Z q (Z : ℝ)) (hasLowerBound_atomicHamiltonian Z q (Z : ℝ))

/-- Uniform lower bound `atomicLowerBound Z Z ≤ atomicGroundStateEnergy q Z` for `q ≥ 1`. -/
theorem atomicLowerBound_le_atomicGroundStateEnergy {q : ℕ} (hq : 1 ≤ q) (Z : ℕ) :
    atomicLowerBound Z (Z : ℝ) ≤ atomicGroundStateEnergy q Z := by
  rw [atomicGroundStateEnergy_def]
  refine le_csInf ((nonempty_atomicHamiltonian_spectrum Z hq (Z : ℝ)).image Complex.re) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact (le_re_of_mem_spectrum_of_hasLowerBound (isSelfAdjoint_atomicHamiltonian Z q (Z : ℝ))
    (hasLowerBound_atomicHamiltonian Z q (Z : ℝ)) hz).2

/-- At nuclear charge `Z = 0`, the neutral atomic ground state energy vanishes for every spin
multiplicity `q : ℕ`. -/
@[simp]
theorem atomicGroundStateEnergy_zero (q : ℕ) : atomicGroundStateEnergy q 0 = 0 := by
  have : Nontrivial (AntisymmetricSpace 0 q) := nontrivial_antisymmetricSpace_zero q
  let H := atomicHamiltonian 0 q (0 : ℝ)
  have hrr : atomicGroundStateEnergy q 0 =
      sInf {E : ℝ | ∃ ψ : H.domain,
        ‖(ψ : AntisymmetricSpace 0 q)‖ = 1 ∧
          E = (⟪(ψ : AntisymmetricSpace 0 q), H ψ⟫_ℂ).re} := by
    rw [atomicGroundStateEnergy_def, Nat.cast_zero]
    exact sInf_re_spectrum_eq_sInf_rayleigh (isSelfAdjoint_atomicHamiltonian 0 q 0)
      (dense_atomicHamiltonian_domain 0 q 0) (hasLowerBound_atomicHamiltonian 0 q 0)
  let Φ : ManyBodySpinConfig 0 q → ℂ := fun _ ↦ 1
  have hΦ_cpt : ∀ s : Fin 0 → Fin q, HasCompactSupport (fun x ↦ Φ (x, s)) := fun _ ↦
    HasCompactSupport.intro (isCompact_closedBall (0 : CoulombEigenfunction.Config 0) 1)
      fun x hx ↦ False.elim (hx (by simp [Subsingleton.elim x 0]))
  have hΦ_sca : IsSmoothCompactAntisym 0 q Φ :=
    isSmoothCompactAntisym_iff.mpr
      ⟨fun _ ↦ contDiff_const, hΦ_cpt, fun π _ _ ↦ by rw [Subsingleton.elim π 1]; simp [Φ]⟩
  have hΦ_lp : MemLp Φ 2 (manyBodyMeasure 0 q) :=
    memLp_two_manyBodyMeasure_of_forall fun s ↦
      continuous_const.memLp_of_hasCompactSupport (hΦ_cpt s)
  have hΦ_anti : hΦ_lp.toLp Φ ∈ AntisymmetricSubspace 0 q := by
    rw [mem_antisymmetricSubspace_iff]; intro σ
    rw [Subsingleton.elim σ 1, permManyBodyLIE_one, Equiv.Perm.sign_one, Units.val_one,
      Int.cast_one, one_smul]
  let v₀ : AntisymmetricSpace 0 q := ⟨hΦ_lp.toLp Φ, hΦ_anti⟩
  have hv₀_ne : v₀ ≠ 0 := fun hzero ↦ by
    have h0 : hΦ_lp.toLp Φ = 0 := congrArg Subtype.val hzero
    have hae0 : Φ =ᵐ[manyBodyMeasure 0 q] 0 :=
      hΦ_lp.coeFn_toLp.symm.trans (h0 ▸ Lp.coeFn_zero ℂ 2 (manyBodyMeasure 0 q))
    have heq0 := continuous_const.ae_eq_iff_eq volume continuous_const
      |>.mp ((ae_manyBodyMeasure_iff.mp hae0) Fin.elim0)
    exact one_ne_zero (congrFun heq0 0)
  have hv₀_core : v₀ ∈ (atomicCore 0 q 0).domain :=
    mem_atomicCore_domain_iff.mpr ⟨Φ, hΦ_sca, hΦ_lp.coeFn_toLp⟩
  have hcore_zero : atomicCore 0 q 0 ⟨v₀, hv₀_core⟩ = 0 := by
    apply Subtype.ext; apply Lp.ext
    have hae := coe_atomicCore_apply_ae ⟨v₀, hv₀_core⟩ hΦ_sca hΦ_lp.coeFn_toLp
    filter_upwards [hae, Lp.coeFn_zero ℂ 2 (manyBodyMeasure 0 q)] with p hp1 hp2
    rw [hp1, Submodule.coe_zero, hp2, Pi.zero_apply]
    simp [Φ, InnerProductSpace.laplacian_const]
  have hle := le_atomicHamiltonian 0 q 0
  have hv₀_dom : v₀ ∈ H.domain := hle.1 hv₀_core
  have hH_v₀ : H ⟨v₀, hv₀_dom⟩ = 0 := (hle.2 rfl).symm.trans hcore_zero
  let ψ : H.domain := ((‖v₀‖⁻¹ : ℝ) : ℂ) • ⟨v₀, hv₀_dom⟩
  have hψ_norm : ‖(ψ : AntisymmetricSpace 0 q)‖ = 1 := by
    change ‖((‖v₀‖⁻¹ : ℝ) : ℂ) • v₀‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]
  have hH_ψ : H ψ = 0 := by
    have hsm : H ψ = ((‖v₀‖⁻¹ : ℝ) : ℂ) • H ⟨v₀, hv₀_dom⟩ := H.map_smul _ _
    rw [hsm, hH_v₀, smul_zero]
  have hlb0 : H.HasLowerBound 0 := by
    have h := hasLowerBound_atomicHamiltonian 0 q 0
    simpa [atomicLowerBound_def] using h
  let RSet : Set ℝ := {E : ℝ | ∃ φ : H.domain,
    ‖(φ : AntisymmetricSpace 0 q)‖ = 1 ∧ E = (⟪(φ : AntisymmetricSpace 0 q), H φ⟫_ℂ).re}
  have h0_mem : (0 : ℝ) ∈ RSet := ⟨ψ, hψ_norm, by simp [hH_ψ]⟩
  have hR_bdd : BddBelow RSet := ⟨0, fun _ ⟨φ, hφ_norm, hE⟩ ↦ by
    subst hE; simpa [hφ_norm] using hlb0 φ⟩
  rw [hrr]
  exact le_antisymm (csInf_le hR_bdd h0_mem)
    (le_csInf ⟨0, h0_mem⟩ fun _ ⟨φ, hφ_norm, hE⟩ ↦ by subst hE; simpa [hφ_norm] using hlb0 φ)

end LiebThirring

end
