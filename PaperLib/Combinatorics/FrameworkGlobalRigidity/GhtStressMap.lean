module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.Congruence
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.GenericRigidity
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.StressMatrix

import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.Analysis.Calculus.ConstantRank
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Infinitesimal Rigidity and Stress-Kernel Subspace for Generic Globally Rigid Frameworks

This module establishes two key ingredients for the Gortler--Healy--Thurston stress-matrix
necessity theorem on a generic globally rigid framework $(G, p)$ in $\mathbb{R}^d$
($1 \le d$, $|V| \ge d + 2$):

1. Generic global rigidity implies Asimow--Roth infinitesimal rigidity.
2. Under the assumption that every equilibrium stress $\omega$ of $(G, p)$ has
   $\mathrm{rank}(\Omega(\omega)) + d + 1 \ne |V|$, a symbolic rational stress parametrization
   and the constant-rank theorem yield an equilibrium stress $\omega_0$ and a subspace
   $H \subseteq \mathbb{R}^{E_G}$ of dimension
   $d \cdot \dim \ker(\Omega(\omega_0)) - \binom{d + 1}{2}$ containing the undirected edge-length
   measurement map on all configurations whose coordinates lie in $\ker(\Omega(\omega_0))$.

## Main declarations

* `EuclideanGeometry.isInfinitesimallyRigid_of_isGloballyRigid_of_isGenericConfig`: generic global
  rigidity implies infinitesimal rigidity.
* `EuclideanGeometry.exists_stressKernel_measurement_subspace`: constructs the equilibrium stress
  $\omega_0$ and low-dimensional subspace $H \subseteq \mathbb{R}^{E_G}$ containing all edge
  measurements of configurations supported in $\ker(\Omega(\omega_0))$.
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix Topology

namespace EuclideanGeometry

section GenericGlobalToInfinitesimal

private lemma contDiff_half_norm_sub_sq {V : Type*} [Fintype V] {d : ℕ} (i j : V) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun q : V → EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖q i - q j‖ ^ 2) := by
  have hsub : ContDiff ℝ (⊤ : ℕ∞) (fun q : V → EuclideanSpace ℝ (Fin d) ↦ q i - q j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin d)) i -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin d)) j).contDiff
  have hnorm : (fun q : V → EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖q i - q j‖ ^ 2) =
      fun q ↦ (1 / 2 : ℝ) * ⟪q i - q j, q i - q j⟫_ℝ := by
    funext q; rw [real_inner_self_eq_norm_sq]
  rw [hnorm]
  exact contDiff_const.mul (hsub.inner ℝ hsub)

/-- Every generic globally rigid framework in $\mathbb{R}^d$ ($d \ge 1$, $|V| \ge d + 2$) is
infinitesimally rigid. -/
theorem isInfinitesimallyRigid_of_isGloballyRigid_of_isGenericConfig {V : Type*} [Fintype V]
    {d : ℕ} {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hV : d + 2 ≤ Fintype.card V) (hp : IsGenericConfig p) (hglob : IsGloballyRigid G p) :
    IsInfinitesimallyRigid G p := by
  classical
  let Edir := {e : V × V // G.Adj e.1 e.2}
  let fG : (V → EuclideanSpace ℝ (Fin d)) → (Edir → ℝ) :=
    fun q e ↦ (1 / 2 : ℝ) * ‖q e.val.1 - q e.val.2‖ ^ 2
  have hfG_smooth : ContDiff ℝ (⊤ : ℕ∞) fG :=
    contDiff_pi.mpr fun e ↦ contDiff_half_norm_sub_sq e.val.1 e.val.2
  have hfG_deriv : ∀ q, HasFDerivAt fG (asimowRothRigidityMap G q).toContinuousLinearMap q := by
    intro q
    have hpi : HasFDerivAt fG
        (ContinuousLinearMap.pi fun e : Edir ↦ edgeLengthSqDerivCLM q e.val.1 e.val.2) q :=
      hasFDerivAt_pi.mpr fun e ↦ hasFDerivAt_half_norm_sub_sq q e.val.1 e.val.2
    refine hpi.congr_fderiv ?_
    ext u e
    rfl
  have hfG_rank : ∀ q ∈ (Set.univ : Set (V → EuclideanSpace ℝ (Fin d))),
      Module.finrank ℝ (LinearMap.range (fderiv ℝ fG q).toLinearMap) ≤
        Module.finrank ℝ (LinearMap.range (fderiv ℝ fG p).toLinearMap) := by
    intro q _
    rw [(hfG_deriv q).fderiv, (hfG_deriv p).fderiv]
    change Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap G q)) ≤
      Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap G p))
    rw [← G.rigidityRank_eq_finrank_range_of_isGenericConfig hp]
    exact G.finrank_range_asimowRothRigidityMap_le_rigidityRank q
  obtain ⟨φ, hp_src, _, hφp, hφd, _, hφsymmC, hφ_level⟩ :=
    hfG_smooth.contDiffOn.exists_openPartialHomeomorph_apply_eq_iff_mem_ker
      isOpen_univ (Set.mem_univ p) (by simp) hfG_rank
  rw [isInfinitesimallyRigid_iff]
  by_contra hne
  have hle : trivialFlexSubmodule p ≤ LinearMap.ker (asimowRothRigidityMap G p) :=
    trivialFlexSubmodule_le_ker_asimowRothRigidityMap G p
  have hlt : trivialFlexSubmodule p < LinearMap.ker (asimowRothRigidityMap G p) :=
    lt_of_le_of_ne hle (Ne.symm hne)
  obtain ⟨u, hu_ker, hu_not_triv⟩ := exists_mem_notMem_of_lt hlt
  have htop : affineSpan ℝ (Set.range p) = ⊤ := hp.affineSpan_eq_top (by omega)
  have htop_rig : LinearMap.ker (asimowRothRigidityMap (⊤ : SimpleGraph V) p) =
      trivialFlexSubmodule p :=
    isInfinitesimallyRigid_iff.mp (isInfinitesimallyRigid_top_of_affineSpan_eq_top p htop)
  have hu_not_top : u ∉ LinearMap.ker (asimowRothRigidityMap (⊤ : SimpleGraph V) p) := by
    rwa [htop_rig]
  rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff] at hu_not_top
  push Not at hu_not_top
  obtain ⟨i, j, _, hij_ne⟩ := hu_not_top
  have h0_tgt : (0 : V → EuclideanSpace ℝ (Fin d)) ∈ φ.target := by
    rw [← hφp]; exact φ.map_source hp_src
  have hφsymm0 : φ.symm 0 = p := by rw [← hφp, φ.left_inv hp_src]
  have hφsymm_d0 : HasFDerivAt φ.symm (fderiv ℝ φ.symm 0) 0 :=
    ((hφsymmC.differentiableOn (by simp)).differentiableAt
      (φ.open_target.mem_nhds h0_tgt)).hasFDerivAt
  have hcomp_d : (ContinuousLinearMap.id ℝ (V → EuclideanSpace ℝ (Fin d))).comp
      (fderiv ℝ φ.symm 0) = ContinuousLinearMap.id ℝ _ := by
    have h1 := (by rwa [hφsymm0] : HasFDerivAt φ (ContinuousLinearMap.id ℝ _) (φ.symm 0)).comp
      0 hφsymm_d0
    have h2 : HasFDerivAt (fun z ↦ φ (φ.symm z)) (ContinuousLinearMap.id ℝ _) 0 :=
      (hasFDerivAt_id 0).congr_of_eventuallyEq
        (Filter.eventually_of_mem (φ.open_target.mem_nhds h0_tgt) fun z hz ↦ φ.right_inv hz)
    exact h1.unique h2
  rw [ContinuousLinearMap.id_comp] at hcomp_d
  have hφsymm_d : HasFDerivAt φ.symm
      (ContinuousLinearMap.id ℝ (V → EuclideanSpace ℝ (Fin d))) 0 := by
    rwa [hcomp_d] at hφsymm_d0
  let γ : ℝ → (V → EuclideanSpace ℝ (Fin d)) := fun t ↦ φ.symm (t • u)
  have hγ0 : γ 0 = p := by simp [γ, hφsymm0]
  have hline_d : HasDerivAt (fun t : ℝ ↦ t • u) u 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).smul_const u
    rwa [one_smul] at h
  have hγ_d : HasDerivAt γ u 0 := by
    have h0 : (0 : ℝ) • u = 0 := zero_smul ℝ u
    have hφsymm_d' : HasFDerivAt φ.symm
        (ContinuousLinearMap.id ℝ (V → EuclideanSpace ℝ (Fin d))) ((0 : ℝ) • u) := by
      rwa [h0]
    exact hφsymm_d'.comp_hasDerivAt (0 : ℝ) hline_d
  have hev_tgt : ∀ᶠ t : ℝ in 𝓝 0, t • u ∈ φ.target :=
    (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using φ.open_target.mem_nhds h0_tgt)
  have hev_eq : ∀ᶠ t : ℝ in 𝓝 0,
      (1 / 2 : ℝ) * ‖γ t i - γ t j‖ ^ 2 = (1 / 2 : ℝ) * ‖p i - p j‖ ^ 2 := by
    refine hev_tgt.mono fun t ht ↦ ?_
    have hγ_src : γ t ∈ φ.source := φ.map_target ht
    have hφγ : φ (γ t) = t • u := φ.right_inv ht
    have hmem_ker : φ (γ t) ∈ LinearMap.ker (fderiv ℝ fG p).toLinearMap := by
      rw [hφγ, (hfG_deriv p).fderiv]
      exact Submodule.smul_mem _ t hu_ker
    have hfG_eq : fG (γ t) = fG p := (hφ_level (γ t) hγ_src).mpr hmem_ker
    have hequiv : AreFrameworkEquivalent G p (γ t) := by
      rw [areFrameworkEquivalent_iff_norm_sub_sq_eq]
      intro a b hab
      have hval := congr_fun hfG_eq ⟨(a, b), hab⟩
      dsimp only [fG] at hval
      linarith
    have hcong : AreFrameworkCongruent p (γ t) := hglob (γ t) hequiv
    rw [areFrameworkCongruent_iff_norm_sub_sq_eq] at hcong
    rw [hcong i j]
  have hpair_d : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖γ t i - γ t j‖ ^ 2)
      ⟪p i - p j, u i - u j⟫_ℝ 0 := by
    have h1 : HasFDerivAt (fun q : V → EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖q i - q j‖ ^ 2)
        (edgeLengthSqDerivCLM p i j) (γ 0) := by
      rw [hγ0]; exact hasFDerivAt_half_norm_sub_sq p i j
    exact h1.comp_hasDerivAt (0 : ℝ) hγ_d
  have hconst_d : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖γ t i - γ t j‖ ^ 2) 0 0 :=
    (hasDerivAt_const (0 : ℝ) ((1 / 2 : ℝ) * ‖p i - p j‖ ^ 2)).congr_of_eventuallyEq hev_eq
  exact hij_ne (hpair_d.unique hconst_d)

end GenericGlobalToInfinitesimal

section SymbolicCalculus

private lemma hasDerivAt_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
  have h : HasDerivAt (fun t : ℝ ↦ x + t • v) (0 + (1 : ℝ) • v) 0 :=
    (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  rwa [zero_add, one_smul] at h

private lemma hasDerivAt_aeval_single {α : Type*} [DecidableEq α]
    (P : MvPolynomial α ℚ) (x : α → ℝ) (k : α) :
    HasDerivAt (fun t : ℝ ↦ MvPolynomial.aeval (x + t • (Pi.single k (1 : ℝ) : α → ℝ)) P)
      (MvPolynomial.aeval x (MvPolynomial.pderiv k P)) 0 := by
  let ek : α → ℝ := Pi.single k (1 : ℝ)
  change HasDerivAt (fun t : ℝ ↦ MvPolynomial.aeval (x + t • ek) P)
    (MvPolynomial.aeval x (MvPolynomial.pderiv k P)) 0
  induction P using MvPolynomial.induction_on with
  | C q =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.pderiv_C, map_zero]
    exact hasDerivAt_const (0 : ℝ) ((algebraMap ℚ ℝ) q)
  | add P Q hP hQ =>
    simp only [map_add]
    convert hP.add hQ using 1
  | mul_X P i hP =>
    have hX : HasDerivAt (fun t : ℝ ↦ (x + t • ek) i) (if i = k then (1 : ℝ) else 0) 0 := by
      by_cases hik : i = k
      · subst hik
        have heq : (fun t : ℝ ↦ (x + t • ek) i) = fun t ↦ x i + t := by
          funext t; simp [ek, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same]
        rw [heq, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
        convert (hasDerivAt_const (0 : ℝ) (x i)).add (hasDerivAt_id (0 : ℝ)) using 1
        · funext t; rfl
        · simp
      · have heq : (fun t : ℝ ↦ (x + t • ek) i) = fun _ ↦ x i := by
          funext t; simp [ek, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hik]
        rw [heq, ite_eq_right_iff.mpr (fun h ↦ (hik h).elim)]
        exact hasDerivAt_const (0 : ℝ) (x i)
    have hmul := hP.mul hX
    have heq_fn : (fun t : ℝ ↦ MvPolynomial.aeval (x + t • ek) (P * MvPolynomial.X i)) =
        (fun t ↦ MvPolynomial.aeval (x + t • ek) P * (x + t • ek) i) := by
      funext t; simp
    have heq_val : MvPolynomial.aeval x (MvPolynomial.pderiv k (P * MvPolynomial.X i)) =
        MvPolynomial.aeval x (MvPolynomial.pderiv k P) * (x + (0 : ℝ) • ek) i +
        MvPolynomial.aeval (x + (0 : ℝ) • ek) P * (if i = k then (1 : ℝ) else 0) := by
      rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.aeval_X,
        MvPolynomial.pderiv_X, zero_smul, add_zero]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    rw [heq_fn, heq_val]
    convert hmul using 1

private lemma exists_algebraicIndependent_sum_elim {α β : Type*} [Finite α] [Finite β]
    {f : α → ℝ} (hf : AlgebraicIndependent ℚ f) :
    ∃ c : β → ℝ, AlgebraicIndependent ℚ (Sum.elim f c) := by
  let s : Set ℝ := Set.range f
  have hs_indep : AlgebraicIndepOn ℚ id s := by
    rw [AlgebraicIndepOn]
    have heq : (id ∘ ((↑) : s → ℝ)) = f ∘ (Equiv.ofInjective f hf.injective).symm := by
      funext ⟨y, hy⟩
      exact congrArg Subtype.val
        ((Equiv.ofInjective f hf.injective).apply_symm_apply ⟨y, hy⟩).symm
    change AlgebraicIndependent ℚ (id ∘ ((↑) : s → ℝ))
    rw [heq]
    exact hf.comp _ (Equiv.ofInjective f hf.injective).symm.injective
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset hs_indep
  have ht_uncount : ¬ Countable t := fun _ ↦ by
    let K := Algebra.adjoin ℚ (Set.range ((↑) : t → ℝ))
    have hK_le : Cardinal.mk K ≤ Cardinal.aleph0 := by
      rw [Cardinal.mk_congr ht.1.aevalEquiv.toEquiv.symm]
      exact MvPolynomial.cardinalMk_le_max.trans
        (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)
    have _ : Algebra.IsAlgebraic K ℝ := ht.isAlgebraic
    have hR_le : Cardinal.mk ℝ ≤ Cardinal.aleph0 :=
      (Algebra.IsAlgebraic.cardinalMk_le_max K ℝ).trans (max_le hK_le le_rfl)
    rw [Cardinal.mk_real] at hR_le
    exact not_le_of_gt Cardinal.aleph0_lt_continuum hR_le
  have ht_inf : Infinite t := by
    by_contra hfin
    exact ht_uncount (@Finite.to_countable t (not_infinite_iff_finite.mp hfin))
  have hts_inf : Infinite (t \ s : Set ℝ) := by
    by_contra hfin
    have hfin_diff : (t \ s).Finite := not_infinite_iff_finite.mp hfin
    have hfin_s : s.Finite := Set.finite_range f
    have hfin_t : t.Finite := (hfin_diff.union hfin_s).subset fun x hx ↦ by
      by_cases hxs : x ∈ s
      · exact Or.inr hxs
      · exact Or.inl ⟨hx, hxs⟩
    exact ht_inf.not_finite hfin_t.to_subtype
  obtain ⟨n, ⟨eβ⟩⟩ := Finite.exists_equiv_fin β
  let g : β ↪ (t \ s : Set ℝ) :=
    eβ.toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding (t \ s : Set ℝ)))
  let c : β → ℝ := fun b ↦ (g b : ℝ)
  let emb : α ⊕ β → t :=
    Sum.elim (fun a ↦ ⟨f a, hst ⟨a, rfl⟩⟩) (fun b ↦ ⟨(g b : ℝ), (g b).property.1⟩)
  have hemb_inj : Function.Injective emb := by
    rintro (a₁ | b₁) (a₂ | b₂) h
    · exact congrArg Sum.inl (hf.injective (congrArg Subtype.val h))
    · exfalso
      have hval : f a₁ = (g b₂ : ℝ) := congrArg (Subtype.val : t → ℝ) h
      exact (g b₂).property.2 (hval ▸ ⟨a₁, rfl⟩)
    · exfalso
      have hval : (g b₁ : ℝ) = f a₂ := congrArg (Subtype.val : t → ℝ) h
      exact (g b₁).property.2 (hval.symm ▸ ⟨a₂, rfl⟩)
    · have hval : (g b₁ : ℝ) = (g b₂ : ℝ) := congrArg (Subtype.val : t → ℝ) h
      exact congrArg Sum.inr (g.injective (Subtype.ext hval))
  have hcomp : Sum.elim f c = ((↑) : t → ℝ) ∘ emb := by
    funext x; cases x <;> rfl
  refine ⟨c, ?_⟩
  rw [hcomp]
  exact ht.1.comp emb hemb_inj

end SymbolicCalculus

section StressParametrization

private noncomputable def symRigEntry {V : Type*} [DecidableEq V] (d : ℕ) (e : Sym2 V)
    (x : V × Fin d) : MvPolynomial (V × Fin d) ℚ :=
  Sym2.lift ⟨fun i j ↦
      (if x.1 = i then MvPolynomial.X (i, x.2) - MvPolynomial.X (j, x.2) else 0) +
      (if x.1 = j then MvPolynomial.X (j, x.2) - MvPolynomial.X (i, x.2) else 0),
    fun _ _ ↦ add_comm _ _⟩ e

private noncomputable def undirRigMat {V : Type*} [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) (q : V → EuclideanSpace ℝ (Fin d)) :
    Matrix G.edgeSet (V × Fin d) ℝ :=
  fun e x ↦ MvPolynomial.aeval (fun y : V × Fin d ↦ q y.1 y.2) (symRigEntry d e.val x)

private noncomputable def edgeToStress {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : G.edgeSet → ℝ) (i j : V) : ℝ :=
  if h : G.Adj i j then x ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0

private lemma isFrameworkStress_edgeToStress {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : G.edgeSet → ℝ) : IsFrameworkStress G (edgeToStress G x) := by
  refine ⟨fun i j ↦ ?_, fun i j h ↦ by simp [edgeToStress, h]⟩
  by_cases h : G.Adj i j
  · simpa [edgeToStress, h, h.symm] using congrArg x (Subtype.ext Sym2.eq_swap)
  · simp [edgeToStress, h, show ¬ G.Adj j i from fun hji ↦ h hji.symm]

private lemma sum_edgeToStress_pair {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype G.edgeSet] (x : G.edgeSet → ℝ) (g : V → V → ℝ) (hg : ∀ i j, g i j = g j i) :
    ∑ i : V, ∑ j : V, edgeToStress G x i j * g i j =
      2 * ∑ e : G.edgeSet, x e * Sym2.lift ⟨g, hg⟩ e.val := by
  classical
  let f : G.edgeSet → ℝ := fun e ↦ x e * Sym2.lift ⟨g, hg⟩ e.val
  have h1 : ∑ i : V, ∑ j : V, edgeToStress G x i j * g i j =
      ∑ e : G.edgeSet, ∑ ij : V × V,
        if G.Adj ij.1 ij.2 ∧ s(ij.1, ij.2) = e.val then f e else 0 := by
    rw [← Fintype.sum_prod_type', Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    by_cases h : G.Adj ij.1 ij.2
    · simp only [edgeToStress, h, ↓reduceDIte, true_and]
      rw [Finset.sum_eq_single ⟨s(ij.1, ij.2), G.mem_edgeSet.mpr h⟩]
      · simp [f]
      · exact fun _ _ hne ↦ ite_eq_right_iff.mpr fun heq ↦ (hne (Subtype.ext heq.symm)).elim
      · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
    · simp [edgeToStress, h]
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
  induction e using Sym2.inductionOn with | _ a b =>
  have hab : G.Adj a b := he
  have hset : (Finset.univ.filter fun ij : V × V ↦ G.Adj ij.1 ij.2 ∧ s(ij.1, ij.2) = s(a, b)) =
      {(a, b), (b, a)} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
    exact ⟨And.right, fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ ⟨hab, Or.inl ⟨rfl, rfl⟩⟩)
      fun ⟨rfl, rfl⟩ ↦ ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩⟩
  rw [← Finset.sum_filter, hset, Finset.sum_const,
    Finset.card_pair fun h ↦ hab.ne (Prod.mk.inj h).1, nsmul_eq_mul, Nat.cast_ofNat]

private lemma undirRigMat_mulVec {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) (q u : V → EuclideanSpace ℝ (Fin d)) (e : G.edgeSet) :
    (undirRigMat G q *ᵥ (fun x : V × Fin d ↦ u x.1 x.2)) e =
      Sym2.lift ⟨fun i j ↦ ⟪q i - q j, u i - u j⟫_ℝ, fun i j ↦ by
        dsimp only
        rw [show q j - q i = -(q i - q j) by abel, show u j - u i = -(u i - u j) by abel,
          inner_neg_neg]⟩ e.val := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with | _ i j =>
  simp only [Matrix.mulVec, dotProduct, undirRigMat, symRigEntry, Sym2.lift_mk,
    Fintype.sum_prod_type]
  have h1 : ∀ v : V, ∑ s : Fin d,
      MvPolynomial.aeval (R := ℚ) (fun y : V × Fin d ↦ q y.1 y.2)
        ((if v = i then MvPolynomial.X (i, s) - MvPolynomial.X (j, s) else 0) +
         (if v = j then MvPolynomial.X (j, s) - MvPolynomial.X (i, s) else 0)) * u v s =
      (if v = i then ∑ s : Fin d, (q i s - q j s) * u i s else 0) +
      (if v = j then ∑ s : Fin d, (q j s - q i s) * u j s else 0) := fun v ↦ by
    by_cases hvi : v = i
    · subst hvi
      by_cases hij : v = j
      · subst hij; simp
      · simp [hij]
    · by_cases hvj : v = j
      · subst hvj; simp [hvi]
      · simp [hvi, hvj]
  simp_rw [h1]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_add_distrib, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  ring

private lemma undirRigMat_transpose_mulVec {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (q : V → EuclideanSpace ℝ (Fin d)) (x : G.edgeSet → ℝ) (v : V) (s : Fin d) :
    ((undirRigMat G q)ᵀ *ᵥ x) (v, s) =
      (stressMatrix (edgeToStress G x) *ᵥ (fun i ↦ q i s)) v := by
  let u : V → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ if i = v then EuclideanSpace.single s (1 : ℝ) else 0
  have hu_coord : (fun y : V × Fin d ↦ u y.1 y.2) = Pi.single (v, s) (1 : ℝ) := by
    ext ⟨i, k⟩
    by_cases hi : i = v <;> by_cases hk : k = s <;>
      simp [u, hi, hk, EuclideanSpace.single, Prod.mk.injEq]
  have h1 : ((undirRigMat G q)ᵀ *ᵥ x) (v, s) =
      x ⬝ᵥ (undirRigMat G q *ᵥ (fun y : V × Fin d ↦ u y.1 y.2)) := by
    rw [hu_coord, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_single, mul_one]
  have h2 : x ⬝ᵥ (undirRigMat G q *ᵥ (fun y : V × Fin d ↦ u y.1 y.2)) =
      ∑ e : G.edgeSet, x e * Sym2.lift ⟨fun i j ↦ ⟪q i - q j, u i - u j⟫_ℝ, fun i j ↦ by
        dsimp only
        rw [show q j - q i = -(q i - q j) by abel, show u j - u i = -(u i - u j) by abel,
          inner_neg_neg]⟩ e.val := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [undirRigMat_mulVec]
  have hfs := isFrameworkStress_edgeToStress G x
  have h3 := sum_edgeToStress_pair G x (fun i j ↦ ⟪q i - q j, u i - u j⟫_ℝ) (fun i j ↦ by
    rw [show q j - q i = -(q i - q j) by abel, show u j - u i = -(u i - u j) by abel,
      inner_neg_neg])
  have h4 := hfs.sum_inner_sub_eq_two_mul_sum_inner q u
  have h5 : ∑ i : V, ⟪u i, ∑ j : V, edgeToStress G x i j • (q i - q j)⟫_ℝ =
      (stressMatrix (edgeToStress G x) *ᵥ (fun i ↦ q i s)) v := by
    rw [Finset.sum_eq_single v]
    · simp only [u, ↓reduceIte, EuclideanSpace.inner_single_left, WithLp.ofLp_sum,
        Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.sub_apply]
      have hrow := sum_stressMatrix_smul hfs.diag_eq_zero (fun i ↦ q i s) v
      simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using hrow.symm
    · intro i _ hiv; simp [u, hiv]
    · intro hv; exact (hv (Finset.mem_univ v)).elim
  linarith

private lemma rank_undirRigMat_eq {V : Type*} [Finite V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) (q : V → EuclideanSpace ℝ (Fin d)) :
    (undirRigMat G q).rank =
      Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap G q)) := by
  have := Fintype.ofFinite V
  let eDom : (V → EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] (V × Fin d → ℝ) :=
    { toFun := fun u x ↦ u x.1 x.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun v i ↦ WithLp.toLp 2 fun s ↦ v (i, s)
      left_inv := fun u ↦ by ext i s; rfl
      right_inv := fun v ↦ by ext ⟨i, s⟩; rfl }
  have hker_iff : ∀ u, eDom u ∈ LinearMap.ker (undirRigMat G q).mulVecLin ↔
      u ∈ LinearMap.ker (asimowRothRigidityMap G q) := by
    intro u
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff,
      ← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]
    refine ⟨fun h i j hij ↦ ?_, fun h ⟨e, he⟩ ↦ ?_⟩
    · have h0 : (undirRigMat G q *ᵥ (fun x : V × Fin d ↦ u x.1 x.2))
          ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ = 0 := h ⟨s(i, j), G.mem_edgeSet.mpr hij⟩
      rwa [undirRigMat_mulVec, Sym2.lift_mk] at h0
    · induction e using Sym2.inductionOn with | _ i j =>
      change (undirRigMat G q *ᵥ (fun x : V × Fin d ↦ u x.1 x.2)) ⟨s(i, j), he⟩ = 0
      rw [undirRigMat_mulVec, Sym2.lift_mk]
      exact h i j (G.mem_edgeSet.mp he)
  let eKer : LinearMap.ker (asimowRothRigidityMap G q) ≃ₗ[ℝ]
      LinearMap.ker (undirRigMat G q).mulVecLin :=
    { toFun := fun u ↦ ⟨eDom u.val, (hker_iff u.val).mpr u.property⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add eDom _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul eDom _ _)
      invFun := fun v ↦ ⟨eDom.symm v.val, (hker_iff (eDom.symm v.val)).mp (by simp [v.property])⟩
      left_inv := fun u ↦ Subtype.ext (eDom.symm_apply_apply u.val)
      right_inv := fun v ↦ Subtype.ext (eDom.apply_symm_apply v.val) }
  have hr1 := LinearMap.finrank_range_add_finrank_ker (undirRigMat G q).mulVecLin
  have hr2 := LinearMap.finrank_range_add_finrank_ker (asimowRothRigidityMap G q)
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at hr1
  simp only [Module.finrank_pi_fintype, finrank_euclideanSpace_fin, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at hr2
  have hk := eKer.finrank_eq
  rw [Matrix.finrank_range_mulVecLin] at hr1
  omega

private noncomputable def undirMeas {V : Type*} {d : ℕ} (G : SimpleGraph V)
    (q : V → EuclideanSpace ℝ (Fin d)) (e : G.edgeSet) : ℝ :=
  Sym2.lift ⟨fun i j ↦ (1 / 2 : ℝ) * ‖q i - q j‖ ^ 2,
    fun i j ↦ by dsimp only; rw [norm_sub_rev]⟩ e.val

private lemma sum_dotProduct_stressMatrix_eq_two_mul_dotProduct_undirMeas
    {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (x : G.edgeSet → ℝ) (q : V → EuclideanSpace ℝ (Fin d)) :
    ∑ s : Fin d, (fun i ↦ q i s) ⬝ᵥ
        (stressMatrix (edgeToStress G x) *ᵥ (fun i ↦ q i s)) =
      2 * (x ⬝ᵥ undirMeas G q) := by
  have hfs := isFrameworkStress_edgeToStress G x
  have h1 := hfs.sum_inner_stressMatrix_smul q
  have h2 : ∑ i : V, ⟪q i, ∑ j : V, stressMatrix (edgeToStress G x) i j • q j⟫_ℝ =
      ∑ s : Fin d, (fun i ↦ q i s) ⬝ᵥ
        (stressMatrix (edgeToStress G x) *ᵥ (fun i ↦ q i s)) := by
    simp_rw [PiLp.inner_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, mul_comm]
  have h3 := sum_edgeToStress_pair G x (fun i j ↦ (1 / 2 : ℝ) * ‖q i - q j‖ ^ 2)
    (fun i j ↦ by rw [norm_sub_rev])
  have h4 : (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, edgeToStress G x i j * ‖q i - q j‖ ^ 2 =
      ∑ i : V, ∑ j : V, edgeToStress G x i j * ((1 / 2 : ℝ) * ‖q i - q j‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← h2, h1, h4, h3]
  rfl

private lemma contDiffOn_aeval_div {α β : Type*} [Fintype α] [Fintype β]
    (num : β → MvPolynomial α ℚ) (den : MvPolynomial α ℚ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : α → ℝ ↦ fun e : β ↦ MvPolynomial.aeval z (num e) / MvPolynomial.aeval z den)
      {z | MvPolynomial.aeval z den ≠ 0} := by
  have hproj : ∀ k : α, AnalyticOnNhd ℝ (fun x : α → ℝ ↦ x k) Set.univ :=
    fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) k).analyticOnNhd Set.univ
  exact contDiffOn_pi.mpr fun e ↦
    (AnalyticOnNhd.aeval_mvPolynomial hproj (num e)).contDiff.contDiffOn.div
      (AnalyticOnNhd.aeval_mvPolynomial hproj den).contDiff.contDiffOn (fun _ hz ↦ hz)

private lemma finrank_range_fderiv_aeval_div {α β : Type*} [Finite α]
    (num : β → MvPolynomial α ℚ) (den : MvPolynomial α ℚ)
    {z : α → ℝ} (hz : MvPolynomial.aeval z den ≠ 0) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ
      (fun x : α → ℝ ↦ fun b : β ↦ MvPolynomial.aeval x (num b) / MvPolynomial.aeval x den)
      z).toLinearMap) =
      (Matrix.map
        (fun (e : β) (k : α) ↦
          MvPolynomial.pderiv k (num e) * den - num e * MvPolynomial.pderiv k den)
        (MvPolynomial.aeval z)).rank := by
  classical
  have := Fintype.ofFinite α
  have hproj : ∀ k : α, AnalyticOnNhd ℝ (fun x : α → ℝ ↦ x k) Set.univ :=
    fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) k).analyticOnNhd Set.univ
  let F : (α → ℝ) → (β → ℝ) :=
    fun x b ↦ MvPolynomial.aeval x (num b) / MvPolynomial.aeval x den
  let W : Set (α → ℝ) := {x | MvPolynomial.aeval x den ≠ 0}
  have hW_open : IsOpen W := isOpen_ne.preimage
    ((AnalyticOnNhd.aeval_mvPolynomial hproj den).contDiff (n := (⊤ : ℕ∞))).continuous
  have hdiff_coord : ∀ b : β, DifferentiableAt ℝ
      (fun x : α → ℝ ↦ MvPolynomial.aeval x (num b) / MvPolynomial.aeval x den) z := fun b ↦
    ((((AnalyticOnNhd.aeval_mvPolynomial hproj (num b)).contDiff (n := (⊤ : ℕ∞))).contDiffOn.div
      ((AnalyticOnNhd.aeval_mvPolynomial hproj den).contDiff (n := (⊤ : ℕ∞))).contDiffOn
        (fun _ hx ↦ hx)).differentiableOn (by simp)).differentiableAt (hW_open.mem_nhds hz)
  have hfderiv_entry : ∀ (e : β) (k : α),
      fderiv ℝ F z (Pi.single k (1 : ℝ)) e =
        MvPolynomial.aeval z
          (MvPolynomial.pderiv k (num e) * den - num e * MvPolynomial.pderiv k den) /
          (MvPolynomial.aeval z den) ^ 2 := by
    intro e k
    let ek : α → ℝ := Pi.single k (1 : ℝ)
    let g : (α → ℝ) → ℝ := fun x ↦ MvPolynomial.aeval x (num e) / MvPolynomial.aeval x den
    have hpi : fderiv ℝ F z ek e = fderiv ℝ g z ek := by
      have h := fderiv_pi (φ := fun b x ↦ MvPolynomial.aeval x (num b) / MvPolynomial.aeval x den)
        hdiff_coord
      change (fderiv ℝ
        (fun x b ↦ MvPolynomial.aeval x (num b) / MvPolynomial.aeval x den) z) ek e = _
      rw [h, ContinuousLinearMap.pi_apply]
    rw [hpi]
    have hline : HasDerivAt (fun t : ℝ ↦ z + t • ek) ek 0 := hasDerivAt_add_smul z ek
    have hz0 : z + (0 : ℝ) • ek = z := by rw [zero_smul, add_zero]
    have h1 : HasDerivAt (fun t : ℝ ↦ g (z + t • ek)) (fderiv ℝ g z ek) 0 := by
      have hg : HasFDerivAt g (fderiv ℝ g z) (z + (0 : ℝ) • ek) := by
        rw [hz0]; exact (hdiff_coord e).hasFDerivAt
      exact hg.comp_hasDerivAt (0 : ℝ) hline
    have h2 : HasDerivAt (fun t : ℝ ↦ g (z + t • ek))
        (MvPolynomial.aeval z
            (MvPolynomial.pderiv k (num e) * den - num e * MvPolynomial.pderiv k den) /
          (MvPolynomial.aeval z den) ^ 2) 0 := by
      have hden0 : MvPolynomial.aeval (z + (0 : ℝ) • ek) den ≠ 0 := by rw [hz0]; exact hz
      have hd := (hasDerivAt_aeval_single (num e) z k).fun_div
        (hasDerivAt_aeval_single den z k) hden0
      have hval : (MvPolynomial.aeval z (MvPolynomial.pderiv k (num e)) *
            MvPolynomial.aeval (z + (0 : ℝ) • ek) den -
            MvPolynomial.aeval (z + (0 : ℝ) • ek) (num e) *
            MvPolynomial.aeval z (MvPolynomial.pderiv k den)) /
            MvPolynomial.aeval (z + (0 : ℝ) • ek) den ^ 2 =
          MvPolynomial.aeval z
            (MvPolynomial.pderiv k (num e) * den - num e * MvPolynomial.pderiv k den) /
            (MvPolynomial.aeval z den) ^ 2 := by
        rw [hz0, map_sub, map_mul, map_mul]
      rwa [hval] at hd
    exact h1.unique h2
  let J : Matrix β α ℝ := fun e k ↦ fderiv ℝ F z (Pi.single k (1 : ℝ)) e
  have hlin : (fderiv ℝ F z).toLinearMap = J.mulVecLin := by
    refine LinearMap.ext fun v ↦ funext fun e ↦ ?_
    have hv : v = ∑ k : α, v k • (Pi.single k (1 : ℝ) : α → ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    change (fderiv ℝ F z) v e = (J *ᵥ v) e
    conv_lhs => rw [hv, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, J,
      Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hscale : ((MvPolynomial.aeval z den) ^ 2) • J =
      Matrix.map
        (fun (e : β) (k : α) ↦
          MvPolynomial.pderiv k (num e) * den - num e * MvPolynomial.pderiv k den)
        (MvPolynomial.aeval z) := by
    ext e k
    change (MvPolynomial.aeval z den) ^ 2 * fderiv ℝ F z (Pi.single k (1 : ℝ)) e = _
    rw [hfderiv_entry e k, mul_div_cancel₀ _ (pow_ne_zero 2 hz)]
    rfl
  change Module.finrank ℝ (LinearMap.range (fderiv ℝ F z).toLinearMap) = _
  rw [hlin, Matrix.finrank_range_mulVecLin,
    ← Matrix.rank_smul_of_mem_nonZeroDivisors J
      (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero 2 hz)),
    hscale]

private lemma exists_smooth_stress_param {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} {G : SimpleGraph V} [Fintype G.edgeSet] {p : V → EuclideanSpace ℝ (Fin d)}
    (hp : IsGenericConfig p) :
    ∃ (U₀ : Set (V → EuclideanSpace ℝ (Fin d)))
      (Ψ : (V → EuclideanSpace ℝ (Fin d)) × (Fin (Fintype.card G.edgeSet - G.rigidityRank d) → ℝ) →
        (G.edgeSet → ℝ))
      (c₀ : Fin (Fintype.card G.edgeSet - G.rigidityRank d) → ℝ)
      (projB : (G.edgeSet → ℝ) →L[ℝ] (Fin (Fintype.card G.edgeSet - G.rigidityRank d) → ℝ)),
      G.rigidityRank d ≤ Fintype.card G.edgeSet ∧
      IsOpen U₀ ∧ p ∈ U₀ ∧ ContDiffOn ℝ (⊤ : ℕ∞) Ψ (U₀ ×ˢ Set.univ) ∧
      (∀ q ∈ U₀, ∀ c, (undirRigMat G q)ᵀ *ᵥ Ψ (q, c) = 0) ∧
      (∀ q ∈ U₀, ∀ x, (undirRigMat G q)ᵀ *ᵥ x = 0 → Ψ (q, projB x) = x) ∧
      (∀ q ∈ U₀, ∀ c, projB (Ψ (q, c)) = c) ∧
      (∀ qc ∈ U₀ ×ˢ (Set.univ : Set (Fin (Fintype.card G.edgeSet - G.rigidityRank d) → ℝ)),
        Module.finrank ℝ (LinearMap.range (fderiv ℝ Ψ qc).toLinearMap) ≤
          Module.finrank ℝ (LinearMap.range (fderiv ℝ Ψ (p, c₀)).toLinearMap)) := by
  classical
  set N : ℕ := G.rigidityRank d
  have hrank_p : (undirRigMat G p).rank = N := by
    rw [rank_undirRigMat_eq, ← G.rigidityRank_eq_finrank_range_of_isGenericConfig hp]
  obtain ⟨rB, cJ, hdet_p⟩ :=
    (Matrix.le_rank_iff_exists_det_submatrix_ne_zero (A := undirRigMat G p) (p := N)).mp
      (le_of_eq hrank_p.symm)
  let B : Finset G.edgeSet := Finset.univ.image rB
  let Bbar := {e : G.edgeSet // e ∉ B}
  have hB_card : B.card = N := by
    rw [Finset.card_image_of_injective _ rB.injective, Finset.card_fin]
  have hN_le : N ≤ Fintype.card G.edgeSet := by
    rw [← hB_card]; exact Finset.card_le_univ B
  have hcard_Bbar : Fintype.card Bbar = Fintype.card G.edgeSet - N := by
    have h1 : Fintype.card Bbar = Fintype.card G.edgeSet - B.card := by simp [Bbar]
    rw [h1, hB_card]
  let invB : ∀ e : G.edgeSet, e ∈ B → Fin N := fun e he ↦
    Classical.choose (Finset.mem_image.mp he)
  have hrB_invB : ∀ (e : G.edgeSet) (he : e ∈ B), rB (invB e he) = e := fun e he ↦
    (Classical.choose_spec (Finset.mem_image.mp he)).2
  have hinvB_rB : ∀ (a : Fin N) (ha : rB a ∈ B), invB (rB a) ha = a := fun a ha ↦
    rB.injective (hrB_invB (rB a) ha)
  let Amat : (V → EuclideanSpace ℝ (Fin d)) → Matrix (Fin N) (Fin N) ℝ :=
    fun q ↦ (undirRigMat G q).submatrix rB cJ
  let Cmat : (V → EuclideanSpace ℝ (Fin d)) → Matrix Bbar (Fin N) ℝ :=
    fun q e j ↦ undirRigMat G q e.val (cJ j)
  let U₀ : Set (V → EuclideanSpace ℝ (Fin d)) := {q | (Amat q).det ≠ 0}
  have hp_U₀ : p ∈ U₀ := hdet_p
  -- Symbolic rational representation of Ψ₀ on ((V × Fin d) ⊕ Bbar → ℝ).
  let α := (V × Fin d) ⊕ Bbar
  let symR : Matrix G.edgeSet (V × Fin d) (MvPolynomial α ℚ) :=
    fun e x ↦ MvPolynomial.rename Sum.inl (symRigEntry d e.val x)
  let symA : Matrix (Fin N) (Fin N) (MvPolynomial α ℚ) := symR.submatrix rB cJ
  let symC : Matrix Bbar (Fin N) (MvPolynomial α ℚ) := fun e j ↦ symR e.val (cJ j)
  let symD : MvPolynomial α ℚ := symA.det
  let symc : Bbar → MvPolynomial α ℚ := fun b ↦ MvPolynomial.X (Sum.inr b)
  let symNum : G.edgeSet → MvPolynomial α ℚ := fun e ↦
    if he : e ∈ B then -(((symAᵀ).adjugate *ᵥ (symCᵀ *ᵥ symc)) (invB e he))
    else symD * symc ⟨e, he⟩
  let domEquiv : ((V → EuclideanSpace ℝ (Fin d)) × (Bbar → ℝ)) ≃L[ℝ] (α → ℝ) :=
    ({ toFun := fun qc ↦ Sum.elim (fun y : V × Fin d ↦ qc.1 y.1 y.2) qc.2
       map_add' := fun _ _ ↦ by ext x; cases x <;> rfl
       map_smul' := fun _ _ ↦ by ext x; cases x <;> rfl
       invFun := fun z ↦ (fun i ↦ WithLp.toLp 2 fun s ↦ z (Sum.inl (i, s)),
         fun b ↦ z (Sum.inr b))
       left_inv := fun ⟨q, c⟩ ↦ Prod.ext (by ext i s; rfl) (by ext b; rfl)
       right_inv := fun z ↦ by ext x; cases x <;> rfl } :
      ((V → EuclideanSpace ℝ (Fin d)) × (Bbar → ℝ)) ≃ₗ[ℝ] (α → ℝ)).toContinuousLinearEquiv
  have haeval_symR : ∀ (q : V → EuclideanSpace ℝ (Fin d)) (c : Bbar → ℝ) e x,
      MvPolynomial.aeval (domEquiv (q, c)) (symR e x) = undirRigMat G q e x := by
    intro q c e x
    simp only [symR, undirRigMat, MvPolynomial.aeval_rename]
    rfl
  have haeval_symA : ∀ (q : V → EuclideanSpace ℝ (Fin d)) (c : Bbar → ℝ),
      symA.map (MvPolynomial.aeval (domEquiv (q, c))) = Amat q := fun q c ↦ by
    ext i j; exact haeval_symR q c (rB i) (cJ j)
  have haeval_symC : ∀ (q : V → EuclideanSpace ℝ (Fin d)) (c : Bbar → ℝ),
      symC.map (MvPolynomial.aeval (domEquiv (q, c))) = Cmat q := fun q c ↦ by
    ext e j; exact haeval_symR q c e.val (cJ j)
  have haeval_symD : ∀ (q : V → EuclideanSpace ℝ (Fin d)) (c : Bbar → ℝ),
      MvPolynomial.aeval (domEquiv (q, c)) symD = (Amat q).det := fun q c ↦ by
    rw [← haeval_symA q c]
    exact RingHom.map_det (MvPolynomial.aeval (R := ℚ) (domEquiv (q, c))).toRingHom symA
  have hsymD_cont : Continuous (fun z : α → ℝ ↦ MvPolynomial.aeval z symD) :=
    (AnalyticOnNhd.aeval_mvPolynomial (𝕜 := ℝ)
      (fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) k).analyticOnNhd Set.univ)
      symD).contDiff (n := (⊤ : ℕ∞)) |>.continuous
  have hU₀_open : IsOpen U₀ := by
    have hcont : Continuous (fun q : V → EuclideanSpace ℝ (Fin d) ↦ (Amat q).det) := by
      have heq : (fun q : V → EuclideanSpace ℝ (Fin d) ↦ (Amat q).det) =
          fun q ↦ MvPolynomial.aeval (domEquiv (q, 0)) symD := by
        funext q; exact (haeval_symD q 0).symm
      rw [heq]
      exact hsymD_cont.comp (domEquiv.continuous.comp (continuous_id.prodMk continuous_const))
    exact isOpen_ne.preimage hcont
  let Ψ_coord : (α → ℝ) → (G.edgeSet → ℝ) := fun z e ↦
    MvPolynomial.aeval z (symNum e) / MvPolynomial.aeval z symD
  let Ψ₀ : (V → EuclideanSpace ℝ (Fin d)) × (Bbar → ℝ) → (G.edgeSet → ℝ) :=
    fun qc ↦ Ψ_coord (domEquiv qc)
  -- Explicit formula for Ψ₀ on U₀ ×ˢ Set.univ.
  have hΨ_on_B : ∀ {q : V → EuclideanSpace ℝ (Fin d)} (hq : q ∈ U₀) (c : Bbar → ℝ) (a : Fin N),
      Ψ₀ (q, c) (rB a) = -(((Amat q)ᵀ)⁻¹ *ᵥ ((Cmat q)ᵀ *ᵥ c)) a := by
    intro q hq c a
    have haB : rB a ∈ B := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
    simp only [Ψ₀, Ψ_coord, symNum, haB, ↓reduceDIte, hinvB_rB a haB, map_neg, haeval_symD]
    let φ : MvPolynomial α ℚ →+* ℝ := (MvPolynomial.aeval (R := ℚ) (domEquiv (q, c))).toRingHom
    have hnum : φ (((symAᵀ).adjugate *ᵥ (symCᵀ *ᵥ symc)) a) =
        (((Amat q)ᵀ).adjugate *ᵥ ((Cmat q)ᵀ *ᵥ c)) a := by
      have hvec : ((symAᵀ).adjugate.map φ) *ᵥ (fun j ↦ φ ((symCᵀ *ᵥ symc) j)) =
          fun i ↦ φ (((symAᵀ).adjugate *ᵥ (symCᵀ *ᵥ symc)) i) := by
        ext i; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
      have hvec2 : ((symCᵀ).map φ) *ᵥ (fun b ↦ φ (symc b)) =
          fun j ↦ φ ((symCᵀ *ᵥ symc) j) := by
        ext j; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
      have hadj : (symAᵀ).adjugate.map φ = ((Amat q)ᵀ).adjugate := by
        change φ.mapMatrix (symAᵀ).adjugate = ((Amat q)ᵀ).adjugate
        rw [RingHom.map_adjugate]
        change ((symAᵀ).map φ).adjugate = ((Amat q)ᵀ).adjugate
        rw [Matrix.transpose_map]
        exact congrArg (fun M ↦ Mᵀ.adjugate) (haeval_symA q c)
      have hCmap : (symCᵀ).map φ = (Cmat q)ᵀ := by
        rw [Matrix.transpose_map]
        exact congrArg Matrix.transpose (haeval_symC q c)
      have hcmap : (fun b ↦ φ (symc b)) = c := by funext b; simp [φ, symc, domEquiv]
      rw [← congr_fun hvec a, hadj, ← hvec2, hCmap, hcmap]
    change -(φ (((symAᵀ).adjugate *ᵥ (symCᵀ *ᵥ symc)) a)) / (Amat q).det = _
    rw [hnum, Matrix.inv_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      Matrix.det_transpose, neg_div, div_eq_inv_mul]
  have hΨ_off_B : ∀ {q : V → EuclideanSpace ℝ (Fin d)} (hq : q ∈ U₀) (c : Bbar → ℝ)
      (e : Bbar), Ψ₀ (q, c) e.val = c e := by
    intro q hq c ⟨e, he⟩
    have hdet_ne : (Amat q).det ≠ 0 := hq
    simp only [Ψ₀, Ψ_coord, symNum, he, ↓reduceDIte, map_mul, haeval_symD]
    have hc : MvPolynomial.aeval (domEquiv (q, c)) (symc ⟨e, he⟩) = c ⟨e, he⟩ := by
      simp [symc, domEquiv]
    rw [hc, mul_div_cancel_left₀ _ hdet_ne]
  have hsplit_cJ : ∀ (q : V → EuclideanSpace ℝ (Fin d)) (x : G.edgeSet → ℝ) (j : Fin N),
      ((undirRigMat G q)ᵀ *ᵥ x) (cJ j) =
        ((Amat q)ᵀ *ᵥ (fun a ↦ x (rB a))) j + ((Cmat q)ᵀ *ᵥ (fun e : Bbar ↦ x e.val)) j := by
    intro q x j
    have hsum := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : G.edgeSet ↦ e ∈ B)
      (fun e ↦ undirRigMat G q e (cJ j) * x e)).symm
    change ∑ e : G.edgeSet, undirRigMat G q e (cJ j) * x e = _
    rw [hsum]
    congr 1
    · have hfilt : Finset.univ.filter (fun e : G.edgeSet ↦ e ∈ B) = B := by ext e; simp
      rw [hfilt, Finset.sum_image (fun a _ b _ h ↦ rB.injective h)]
      rfl
    · rw [Finset.sum_subtype (p := fun e : G.edgeSet ↦ e ∉ B)
        (Finset.univ.filter (fun e : G.edgeSet ↦ e ∉ B)) (fun e ↦ by simp)]
      rfl
  have hvanish_of_cJ : ∀ {q : V → EuclideanSpace ℝ (Fin d)} (hq : q ∈ U₀) (x : G.edgeSet → ℝ),
      (∀ j : Fin N, ((undirRigMat G q)ᵀ *ᵥ x) (cJ j) = 0) →
        (undirRigMat G q)ᵀ *ᵥ x = 0 := by
    intro q hq x hcJ
    let W : Submodule ℝ (G.edgeSet → ℝ) := Submodule.span ℝ (Set.range (undirRigMat G q).col)
    let S : Submodule ℝ (G.edgeSet → ℝ) :=
      Submodule.span ℝ (Set.range fun j : Fin N ↦ (undirRigMat G q).col (cJ j))
    have hSW : S ≤ W := Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨cJ j, rfl⟩)
    have hli : LinearIndependent ℝ (fun j : Fin N ↦ (undirRigMat G q).col (cJ j)) := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      have hA : Amat q *ᵥ a = 0 := by
        ext i
        have hi := congr_fun ha (rB i)
        simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.col_apply, Amat, mul_comm] using hi
      have hunit : IsUnit (Amat q).det := isUnit_iff_ne_zero.mpr hq
      have h0 : a = 0 := by
        have := congrArg ((Amat q)⁻¹ *ᵥ ·) hA
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
          Matrix.mulVec_zero] at this
        exact this
      exact fun j ↦ congr_fun h0 j
    have hfinS : Module.finrank ℝ S = N := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hfinW_le : Module.finrank ℝ W ≤ N := by
      rw [Matrix.finrank_span_range_col, rank_undirRigMat_eq]
      exact G.finrank_range_asimowRothRigidityMap_le_rigidityRank q
    have hS_eq_W : S = W :=
      Submodule.eq_of_le_of_finrank_eq hSW (le_antisymm (Submodule.finrank_mono hSW)
        (hfinW_le.trans (le_of_eq hfinS.symm)))
    ext y
    have hy : (undirRigMat G q).col y ∈ S := by
      rw [hS_eq_W]; exact Submodule.subset_span ⟨y, rfl⟩
    change ((undirRigMat G q).col y) ⬝ᵥ x = 0
    refine Submodule.span_induction (fun v hv ↦ ?_) (by simp)
      (fun v₁ v₂ _ _ ih₁ ih₂ ↦ by rw [add_dotProduct, ih₁, ih₂, add_zero])
      (fun r v _ ih ↦ by rw [smul_dotProduct, ih, smul_zero]) hy
    rcases hv with ⟨j, rfl⟩
    exact hcJ j
  have hΨ_eq : ∀ {q : V → EuclideanSpace ℝ (Fin d)} (hq : q ∈ U₀) (c : Bbar → ℝ),
      (undirRigMat G q)ᵀ *ᵥ Ψ₀ (q, c) = 0 := by
    intro q hq c
    refine hvanish_of_cJ hq _ fun j ↦ ?_
    rw [hsplit_cJ]
    have hBvec : (fun a : Fin N ↦ Ψ₀ (q, c) (rB a)) = -(((Amat q)ᵀ)⁻¹ *ᵥ ((Cmat q)ᵀ *ᵥ c)) := by
      funext a; exact hΨ_on_B hq c a
    have hBbarvec : (fun e : Bbar ↦ Ψ₀ (q, c) e.val) = c := by
      funext e; exact hΨ_off_B hq c e
    have hunit : IsUnit ((Amat q)ᵀ).det := by
      rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hq
    rw [hBvec, hBbarvec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
      Matrix.one_mulVec, Pi.neg_apply, neg_add_cancel]
  have hΨ_uniq : ∀ {q : V → EuclideanSpace ℝ (Fin d)} (hq : q ∈ U₀) (x : G.edgeSet → ℝ),
      (undirRigMat G q)ᵀ *ᵥ x = 0 → Ψ₀ (q, fun e : Bbar ↦ x e.val) = x := by
    intro q hq x hx
    ext e
    by_cases he : e ∈ B
    · have hxa : ∀ j : Fin N, ((Amat q)ᵀ *ᵥ (fun a ↦ x (rB a))) j +
          ((Cmat q)ᵀ *ᵥ (fun b : Bbar ↦ x b.val)) j = 0 := fun j ↦ by
        rw [← hsplit_cJ, hx]; rfl
      have hvec : (Amat q)ᵀ *ᵥ (fun a ↦ x (rB a)) = -((Cmat q)ᵀ *ᵥ (fun b : Bbar ↦ x b.val)) := by
        ext j; simp only [Pi.neg_apply]; linarith [hxa j]
      have hunit : IsUnit ((Amat q)ᵀ).det := by
        rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hq
      have hsol : (fun a ↦ x (rB a)) =
          -(((Amat q)ᵀ)⁻¹ *ᵥ ((Cmat q)ᵀ *ᵥ (fun b : Bbar ↦ x b.val))) := by
        have := congrArg (((Amat q)ᵀ)⁻¹ *ᵥ ·) hvec
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
          Matrix.mulVec_neg] at this
        exact this
      have hsol_a := congr_fun hsol (invB e he)
      rw [← hrB_invB e he, hΨ_on_B hq]
      exact hsol_a.symm
    · exact hΨ_off_B hq (fun b : Bbar ↦ x b.val) ⟨e, he⟩
  -- Extend p to an algebraically independent pair (p, c₀_bar).
  obtain ⟨c₀_bar, hc₀_alg⟩ := exists_algebraicIndependent_sum_elim (β := Bbar) hp
  have hc₀_dom : AlgebraicIndependent ℚ (domEquiv (p, c₀_bar)) := hc₀_alg
  let W₀ : Set (α → ℝ) := {z | MvPolynomial.aeval z symD ≠ 0}
  have hW₀_open : IsOpen W₀ := isOpen_ne.preimage hsymD_cont
  have hdom_mem : ∀ q ∈ U₀, ∀ c : Bbar → ℝ, domEquiv (q, c) ∈ W₀ := fun q hq c ↦ by
    change MvPolynomial.aeval (domEquiv (q, c)) symD ≠ 0
    rwa [haeval_symD]
  have hΨcoord_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_coord W₀ := contDiffOn_aeval_div symNum symD
  -- Reindex Bbar ≃ Fin (Fintype.card G.edgeSet - N) directly through domEquiv.
  let M := Fintype.card G.edgeSet - N
  let eBar : Bbar ≃ Fin M := Fintype.equivFinOfCardEq hcard_Bbar
  let eFun : (Fin M → ℝ) ≃L[ℝ] (Bbar → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ eBar).toContinuousLinearEquiv
  let eAll : ((V → EuclideanSpace ℝ (Fin d)) × (Fin M → ℝ)) ≃L[ℝ] (α → ℝ) :=
    ((ContinuousLinearEquiv.refl ℝ _).prodCongr eFun).trans domEquiv
  let Ψ : (V → EuclideanSpace ℝ (Fin d)) × (Fin M → ℝ) → (G.edgeSet → ℝ) :=
    fun qc ↦ Ψ_coord (eAll qc)
  let c₀ : Fin M → ℝ := eFun.symm c₀_bar
  let projB : (G.edgeSet → ℝ) →L[ℝ] (Fin M → ℝ) :=
    ({ toFun := fun x k ↦ x (eBar.symm k).val
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      (G.edgeSet → ℝ) →ₗ[ℝ] (Fin M → ℝ)).toContinuousLinearMap
  have hΨ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Ψ (U₀ ×ˢ Set.univ) :=
    hΨcoord_smooth.comp eAll.contDiff.contDiffOn fun qc hqc ↦ hdom_mem qc.1 hqc.1 (eFun qc.2)
  have hrange_Ψ_eq : ∀ q ∈ U₀, ∀ c : Fin M → ℝ,
      LinearMap.range (fderiv ℝ Ψ (q, c)).toLinearMap =
        LinearMap.range (fderiv ℝ Ψ_coord (eAll (q, c))).toLinearMap := by
    intro q hq c
    have hz : eAll (q, c) ∈ W₀ := hdom_mem q hq (eFun c)
    have hdiff : HasFDerivAt Ψ_coord (fderiv ℝ Ψ_coord (eAll (q, c))) (eAll (q, c)) :=
      ((hΨcoord_smooth.differentiableOn (by simp)).differentiableAt
        (hW₀_open.mem_nhds hz)).hasFDerivAt
    have hcomp : fderiv ℝ Ψ (q, c) =
        (fderiv ℝ Ψ_coord (eAll (q, c))).comp eAll.toContinuousLinearMap :=
      (hdiff.comp (q, c) eAll.hasFDerivAt).fderiv
    rw [hcomp]
    change LinearMap.range
      ((fderiv ℝ Ψ_coord (eAll (q, c))).toLinearMap.comp eAll.toLinearMap) = _
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr eAll.surjective)]
  refine ⟨U₀, Ψ, c₀, projB, hN_le, hU₀_open, hp_U₀, hΨ_smooth, ?_, ?_, ?_, ?_⟩
  · intro q hq c
    exact hΨ_eq hq (eFun c)
  · intro q hq x hx
    have hfun : eFun (projB x) = fun e : Bbar ↦ x e.val := by
      ext e; simp [eFun, projB, LinearEquiv.funCongrLeft]
    change Ψ₀ (q, eFun (projB x)) = x
    rw [hfun]
    exact hΨ_uniq hq x hx
  · intro q hq c
    ext k
    change Ψ₀ (q, eFun c) (eBar.symm k).val = c k
    rw [hΨ_off_B hq (eFun c) (eBar.symm k)]
    simp [eFun, LinearEquiv.funCongrLeft]
  · rintro ⟨q, c⟩ ⟨hq, _⟩
    have hq_all : eAll (q, c) = domEquiv (q, eFun c) := rfl
    have hp_all : eAll (p, c₀) = domEquiv (p, c₀_bar) := by
      change domEquiv (p, eFun (eFun.symm c₀_bar)) = domEquiv (p, c₀_bar)
      rw [eFun.apply_symm_apply]
    rw [hrange_Ψ_eq q hq c, hrange_Ψ_eq p hp_U₀ c₀, hq_all, hp_all]
    dsimp only [Ψ_coord]
    rw [finrank_range_fderiv_aeval_div symNum symD (hdom_mem q hq (eFun c)),
      finrank_range_fderiv_aeval_div symNum symD (hdom_mem p hp_U₀ c₀_bar)]
    exact Matrix.rank_map_le_rank_map_of_ker_le _
      (MvPolynomial.aeval (R := ℚ) (domEquiv (q, eFun c))).toRingHom
      (MvPolynomial.aeval (R := ℚ) (domEquiv (p, c₀_bar))).toRingHom fun f hf ↦ by
        rw [RingHom.mem_ker] at hf ⊢
        rw [algebraicIndependent_iff.mp hc₀_dom f hf, map_zero]

/-- Under the negation of the Gortler--Healy--Thurston stress-rank conclusion for a generic
globally rigid framework $(G, p)$ in $\mathbb{R}^d$ ($1 \le d$, $|V| \ge d + 2$), there exist an
equilibrium stress $\omega_0$ with $\dim \ker(\Omega(\omega_0)) \ge d + 2$ and a subspace
$H \subseteq \mathbb{R}^{E_G}$ of dimension
$d \cdot \dim \ker(\Omega(\omega_0)) - \binom{d + 1}{2}$ containing the undirected edge-length
measurement vector of every configuration whose coordinates lie in $\ker(\Omega(\omega_0))$. -/
theorem exists_stressKernel_measurement_subspace {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hV : d + 2 ≤ Fintype.card V) (hp : IsGenericConfig p) (hglob : IsGloballyRigid G p)
    (hno : ∀ ω : V → V → ℝ, IsEquilibriumStress G p ω →
      (stressMatrix ω).rank + d + 1 ≠ Fintype.card V) :
    ∃ (ω₀ : V → V → ℝ) (H : Submodule ℝ (EuclideanSpace ℝ G.edgeSet)),
      IsEquilibriumStress G p ω₀ ∧
      d + 2 ≤ Module.finrank ℝ (LinearMap.ker (stressMatrix ω₀).mulVecLin) ∧
      Module.finrank ℝ H =
        d * Module.finrank ℝ (LinearMap.ker (stressMatrix ω₀).mulVecLin) - (d + 1).choose 2 ∧
      ∀ q : V → EuclideanSpace ℝ (Fin d),
        (∀ s : Fin d, (fun i ↦ q i s) ∈ LinearMap.ker (stressMatrix ω₀).mulVecLin) →
          WithLp.toLp 2 (fun e : G.edgeSet ↦
            Sym2.lift ⟨fun i j ↦ (1 / 2 : ℝ) * ‖q i - q j‖ ^ 2,
              fun i j ↦ by dsimp only; rw [norm_sub_rev]⟩ e.val) ∈ H := by
  classical
  have hrig : IsInfinitesimallyRigid G p :=
    isInfinitesimallyRigid_of_isGloballyRigid_of_isGenericConfig hV hp hglob
  set N : ℕ := G.rigidityRank d
  set M : ℕ := Fintype.card G.edgeSet - N
  have hN_eq : N + (d + 1).choose 2 = d * Fintype.card V :=
    (G.isInfinitesimallyRigid_iff_rigidityRank_of_isGenericConfig (by omega) hp).mp hrig
  obtain ⟨U₀, Ψ, c₀, projB, hN_le, hU₀_open, hp_U₀, hΨ_smooth, hΨ_eq, hΨ_uniq, hΨ_proj,
      hrank_Ψ_max⟩ := exists_smooth_stress_param (G := G) hp
  -- Differentiated equilibrium identity at any (q, c) ∈ U₀ ×ˢ Set.univ.
  have hΨ_diff_eq : ∀ {q : V → EuclideanSpace ℝ (Fin d)} (hq : q ∈ U₀) (c : Fin M → ℝ)
      (u : V → EuclideanSpace ℝ (Fin d)) (w : Fin M → ℝ) (s : Fin d),
      stressMatrix (edgeToStress G (fderiv ℝ Ψ (q, c) (u, w))) *ᵥ (fun i ↦ q i s) +
        stressMatrix (edgeToStress G (Ψ (q, c))) *ᵥ (fun i ↦ u i s) = 0 := by
    intro q hq c u w s
    have hdiff_Ψ : HasFDerivAt Ψ (fderiv ℝ Ψ (q, c)) (q, c) :=
      ((hΨ_smooth.differentiableOn (by simp)).differentiableAt
        ((hU₀_open.prod isOpen_univ).mem_nhds ⟨hq, Set.mem_univ c⟩)).hasFDerivAt
    let γ : ℝ → (V → EuclideanSpace ℝ (Fin d)) × (Fin M → ℝ) :=
      fun t ↦ (q + t • u, c + t • w)
    have hγ0 : γ 0 = (q, c) := by simp [γ]
    have hγ_d : HasDerivAt γ (u, w) 0 :=
      (hasDerivAt_add_smul q u).prodMk (hasDerivAt_add_smul c w)
    have hΨγ_d : HasDerivAt (fun t : ℝ ↦ Ψ (γ t)) (fderiv ℝ Ψ (q, c) (u, w)) 0 :=
      (by rwa [hγ0] : HasFDerivAt Ψ (fderiv ℝ Ψ (q, c)) (γ 0)).comp_hasDerivAt (0 : ℝ) hγ_d
    have hev_U₀ : ∀ᶠ t : ℝ in 𝓝 0, q + t • u ∈ U₀ :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
        (by simpa using hU₀_open.mem_nhds hq)
    ext v
    have hΩlin : ∀ j : V, ∃ L : (G.edgeSet → ℝ) →L[ℝ] ℝ,
        ∀ x, L x = stressMatrix (edgeToStress G x) v j := fun j ↦ by
      let fL : (G.edgeSet → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun x ↦ stressMatrix (edgeToStress G x) v j
          map_add' := fun x₁ x₂ ↦ by
            have heq : edgeToStress G (x₁ + x₂) = edgeToStress G x₁ + edgeToStress G x₂ := by
              funext a b; by_cases h : G.Adj a b <;> simp [edgeToStress, h]
            rw [heq, ← stressMatrixLinearMap_apply, map_add]
            rfl
          map_smul' := fun r x ↦ by
            have heq : edgeToStress G (r • x) = r • edgeToStress G x := by
              funext a b; by_cases h : G.Adj a b <;> simp [edgeToStress, h]
            rw [heq, ← stressMatrixLinearMap_apply, map_smul]
            rfl }
      exact ⟨fL.toContinuousLinearMap, fun _ ↦ rfl⟩
    have hterm_d : ∀ j : V,
        HasDerivAt (fun t : ℝ ↦ stressMatrix (edgeToStress G (Ψ (γ t))) v j * (q j s + t * u j s))
          (stressMatrix (edgeToStress G (fderiv ℝ Ψ (q, c) (u, w))) v j * q j s +
            stressMatrix (edgeToStress G (Ψ (q, c))) v j * u j s) 0 := fun j ↦ by
      obtain ⟨L, hL⟩ := hΩlin j
      have hA : HasDerivAt (fun t : ℝ ↦ stressMatrix (edgeToStress G (Ψ (γ t))) v j)
          (stressMatrix (edgeToStress G (fderiv ℝ Ψ (q, c) (u, w))) v j) 0 := by
        have h := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hΨγ_d
        have hfn : (L ∘ fun t : ℝ ↦ Ψ (γ t)) =
            fun t ↦ stressMatrix (edgeToStress G (Ψ (γ t))) v j :=
          funext fun t ↦ hL (Ψ (γ t))
        rw [hfn, hL] at h
        exact h
      have hB : HasDerivAt (fun t : ℝ ↦ q j s + t * u j s) (u j s) 0 := by
        have h : HasDerivAt (fun t : ℝ ↦ q j s + t * u j s) (0 + (1 : ℝ) * u j s) 0 :=
          (hasDerivAt_const (0 : ℝ) (q j s)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (u j s))
        rwa [zero_add, one_mul] at h
      have hAB := hA.fun_mul hB
      have hval : stressMatrix (edgeToStress G (fderiv ℝ Ψ (q, c) (u, w))) v j *
            (q j s + 0 * u j s) +
            stressMatrix (edgeToStress G (Ψ (γ 0))) v j * u j s =
          stressMatrix (edgeToStress G (fderiv ℝ Ψ (q, c) (u, w))) v j * q j s +
            stressMatrix (edgeToStress G (Ψ (q, c))) v j * u j s := by
        simp [γ]
      rwa [hval] at hAB
    have hsum_d : HasDerivAt
        (fun t : ℝ ↦ ∑ j : V, stressMatrix (edgeToStress G (Ψ (γ t))) v j * (q j s + t * u j s))
        (∑ j : V, (stressMatrix (edgeToStress G (fderiv ℝ Ψ (q, c) (u, w))) v j * q j s +
          stressMatrix (edgeToStress G (Ψ (q, c))) v j * u j s)) 0 :=
      HasDerivAt.fun_sum fun j _ ↦ hterm_d j
    have hev_zero : ∀ᶠ t : ℝ in 𝓝 0,
        (∑ j : V, stressMatrix (edgeToStress G (Ψ (γ t))) v j * (q j s + t * u j s)) = 0 := by
      refine hev_U₀.mono fun t ht ↦ ?_
      have h0 := congr_fun (hΨ_eq (q + t • u) ht (c + t • w)) (v, s)
      rw [undirRigMat_transpose_mulVec] at h0
      simpa [γ, Matrix.mulVec, dotProduct] using h0
    have hzero_d : HasDerivAt
        (fun t : ℝ ↦ ∑ j : V, stressMatrix (edgeToStress G (Ψ (γ t))) v j * (q j s + t * u j s))
        0 0 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev_zero
    have heq0 := hsum_d.unique hzero_d
    rw [Finset.sum_add_distrib] at heq0
    exact heq0
  -- Set ω₀ = edgeToStress G (Ψ (p, c₀)), K₀ = ker Ω(ω₀), and H = (range dΨ(p, c₀))ᗮ.
  let x₀ : G.edgeSet → ℝ := Ψ (p, c₀)
  let ω₀ : V → V → ℝ := edgeToStress G x₀
  have hω₀_fs : IsFrameworkStress G ω₀ := isFrameworkStress_edgeToStress G x₀
  have hω₀_eq : IsEquilibriumStress G p ω₀ := by
    rw [hω₀_fs.isEquilibriumStress_iff_sum_stressMatrix_smul]
    intro v
    ext s
    have h0 := congr_fun (hΨ_eq p hp_U₀ c₀) (v, s)
    rw [undirRigMat_transpose_mulVec] at h0
    simpa [ω₀, x₀, Matrix.mulVec, dotProduct, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using h0
  let K₀ : Submodule ℝ (V → ℝ) := LinearMap.ker (stressMatrix ω₀).mulVecLin
  have hK₀_ge : d + 2 ≤ Module.finrank ℝ K₀ := by
    have htop := hp.affineSpan_eq_top (by omega)
    have hle := rank_stressMatrix_le_card_sub_succ htop hω₀_eq
    have hne := hno ω₀ hω₀_eq
    have hrn : (stressMatrix ω₀).rank + Module.finrank ℝ K₀ = Fintype.card V := by
      simpa [Matrix.finrank_range_mulVecLin, K₀, Module.finrank_fintype_fun_eq_card] using
        LinearMap.finrank_range_add_finrank_ker (stressMatrix ω₀).mulVecLin
    omega
  -- Characterize ker (fderiv ℝ Ψ (p, c₀)) and compute finrank H.
  let K : Submodule ℝ (V → EuclideanSpace ℝ (Fin d)) :=
    { carrier := {u | ∀ s : Fin d, (fun i ↦ u i s) ∈ K₀}
      zero_mem' := fun _ ↦ K₀.zero_mem
      add_mem' := fun hu hv s ↦ K₀.add_mem (hu s) (hv s)
      smul_mem' := fun r _ hu s ↦ K₀.smul_mem r (hu s) }
  have hproj_deriv : ∀ u w, projB (fderiv ℝ Ψ (p, c₀) (u, w)) = w := fun u w ↦ by
    have hdiff_Ψ : HasFDerivAt Ψ (fderiv ℝ Ψ (p, c₀)) (p, c₀) :=
      ((hΨ_smooth.differentiableOn (by simp)).differentiableAt
        ((hU₀_open.prod isOpen_univ).mem_nhds ⟨hp_U₀, Set.mem_univ c₀⟩)).hasFDerivAt
    let γ : ℝ → (V → EuclideanSpace ℝ (Fin d)) × (Fin M → ℝ) := fun t ↦ (p + t • u, c₀ + t • w)
    have hγ0 : γ 0 = (p, c₀) := by simp [γ]
    have hγ_d : HasDerivAt γ (u, w) 0 :=
      (hasDerivAt_add_smul p u).prodMk (hasDerivAt_add_smul c₀ w)
    have hcomp : HasFDerivAt (fun x ↦ projB (Ψ x)) (projB.comp (fderiv ℝ Ψ (p, c₀))) (γ 0) := by
      rw [hγ0]; exact projB.hasFDerivAt.comp (p, c₀) hdiff_Ψ
    have h1 : HasDerivAt (fun t : ℝ ↦ projB (Ψ (γ t))) (projB (fderiv ℝ Ψ (p, c₀) (u, w))) 0 :=
      hcomp.comp_hasDerivAt (0 : ℝ) hγ_d
    have hcont_line : Continuous (fun t : ℝ ↦ p + t • u) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hev_U : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), p + t • u ∈ U₀ :=
      hcont_line.continuousAt.preimage_mem_nhds (by simpa using hU₀_open.mem_nhds hp_U₀)
    have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), projB (Ψ (γ t)) = c₀ + t • w :=
      hev_U.mono fun t ht ↦ hΨ_proj (p + t • u) ht (c₀ + t • w)
    have h2 : HasDerivAt (fun t : ℝ ↦ projB (Ψ (γ t))) w 0 :=
      (hasDerivAt_add_smul c₀ w).congr_of_eventuallyEq hev
    exact h1.unique h2
  have hker_Ψ : ∀ uw : (V → EuclideanSpace ℝ (Fin d)) × (Fin M → ℝ),
      uw ∈ LinearMap.ker (fderiv ℝ Ψ (p, c₀)).toLinearMap ↔ uw.1 ∈ K ∧ uw.2 = 0 := by
    rintro ⟨u, w⟩
    refine ⟨fun hker ↦ ?_, fun ⟨huK, hw0⟩ ↦ ?_⟩
    · have h0 : fderiv ℝ Ψ (p, c₀) (u, w) = 0 := hker
      refine ⟨fun s ↦ ?_, by rw [← hproj_deriv u w, h0, map_zero]⟩
      have hd := hΨ_diff_eq hp_U₀ c₀ u w s
      rw [h0] at hd
      have hzero_s : edgeToStress G 0 = 0 := by
        funext a b; by_cases h : G.Adj a b <;> simp [edgeToStress, h]
      rw [hzero_s, stressMatrix_zero, Matrix.zero_mulVec, zero_add] at hd
      exact hd
    · change fderiv ℝ Ψ (p, c₀) (u, w) = 0
      dsimp only at huK hw0
      have hrig_zero : (undirRigMat G p)ᵀ *ᵥ fderiv ℝ Ψ (p, c₀) (u, w) = 0 := by
        ext ⟨v, s⟩
        rw [undirRigMat_transpose_mulVec, Pi.zero_apply]
        have hd := congr_fun (hΨ_diff_eq hp_U₀ c₀ u w s) v
        have hu0 : (stressMatrix ω₀ *ᵥ (fun i ↦ u i s)) v = 0 := congr_fun (huK s) v
        change (stressMatrix (edgeToStress G (fderiv ℝ Ψ (p, c₀) (u, w))) *ᵥ
          (fun i ↦ p i s)) v + (stressMatrix ω₀ *ᵥ (fun i ↦ u i s)) v = 0 at hd
        linarith
      have huniq := hΨ_uniq p hp_U₀ (fderiv ℝ Ψ (p, c₀) (u, w)) hrig_zero
      have hbar0 : projB (fderiv ℝ Ψ (p, c₀) (u, w)) = 0 := by rw [hproj_deriv u w, hw0]
      have hΨ0 : Ψ (p, 0) = 0 := by
        have h0 := hΨ_uniq p hp_U₀ 0 (Matrix.mulVec_zero _)
        rwa [map_zero] at h0
      rw [← huniq, hbar0, hΨ0]
  let eK : K ≃ₗ[ℝ] (Fin d → K₀) :=
    { toFun := fun u s ↦ ⟨fun i ↦ u.val i s, u.property s⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨fun i ↦ WithLp.toLp 2 fun s ↦ (f s).val i, fun s ↦ (f s).property⟩
      left_inv := fun u ↦ Subtype.ext (by ext i s; rfl)
      right_inv := fun f ↦ by ext s i; rfl }
  let eKerΨ : LinearMap.ker (fderiv ℝ Ψ (p, c₀)).toLinearMap ≃ₗ[ℝ] K :=
    { toFun := fun x ↦ ⟨x.val.1, ((hker_Ψ x.val).mp x.property).1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun u ↦ ⟨(u.val, 0), (hker_Ψ (u.val, 0)).mpr ⟨u.property, rfl⟩⟩
      left_inv := fun x ↦ Subtype.ext (Prod.ext rfl ((hker_Ψ x.val).mp x.property).2.symm)
      right_inv := fun _ ↦ rfl }
  have hfin_kerΨ : Module.finrank ℝ (LinearMap.ker (fderiv ℝ Ψ (p, c₀)).toLinearMap) =
      d * Module.finrank ℝ K₀ := by
    rw [eKerΨ.finrank_eq, eK.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  let eL2 := EuclideanSpace.equiv G.edgeSet ℝ
  let Rsub : Submodule ℝ (EuclideanSpace ℝ G.edgeSet) :=
    Submodule.map eL2.symm.toLinearEquiv.toLinearMap
      (LinearMap.range (fderiv ℝ Ψ (p, c₀)).toLinearMap)
  let H : Submodule ℝ (EuclideanSpace ℝ G.edgeSet) := Rsubᗮ
  have hfin_H : Module.finrank ℝ H = d * Module.finrank ℝ K₀ - (d + 1).choose 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ Ψ (p, c₀)).toLinearMap
    rw [hfin_kerΨ, Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, finrank_euclideanSpace_fin,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, mul_comm (Fintype.card V) d] at hrn
    have horth := Rsub.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace, LinearEquiv.finrank_map_eq] at horth
    change Module.finrank ℝ (LinearMap.range (fderiv ℝ Ψ (p, c₀)).toLinearMap) +
      Module.finrank ℝ H = Fintype.card G.edgeSet at horth
    omega
  -- Constant-rank theorem on Ψ at (p, c₀): range dΨ(q, c₀) contains range dΨ(p, c₀) near p in K.
  obtain ⟨φ, ψ, hp_φsrc, hφ_sub, hφ0, _, hφC, hφsymmC, _, hψd, _, _, hmaps, hψΨ⟩ :=
    hΨ_smooth.exists_openPartialHomeomorph_comp_eq_fderiv_comp
      (hU₀_open.prod isOpen_univ) ⟨hp_U₀, Set.mem_univ c₀⟩ (by simp) hrank_Ψ_max
  have hrange_near : ∀ q : V → EuclideanSpace ℝ (Fin d), q ∈ K → (q, c₀) ∈ φ.source →
      ∀ y ∈ LinearMap.range (fderiv ℝ Ψ (p, c₀)).toLinearMap,
        y ∈ LinearMap.range (fderiv ℝ Ψ (q, c₀)).toLinearMap := by
    intro q hqK hq_src y hy
    rcases hy with ⟨v, rfl⟩
    have hq_U₀ : q ∈ U₀ := (hφ_sub hq_src).1
    have hΨ_const : Ψ (q, c₀) = Ψ (p, c₀) := by
      have hrig_q : (undirRigMat G q)ᵀ *ᵥ x₀ = 0 := by
        ext ⟨v', s⟩
        rw [undirRigMat_transpose_mulVec, Pi.zero_apply]
        exact congr_fun (hqK s) v'
      have hx₀_bar : projB x₀ = c₀ := hΨ_proj p hp_U₀ c₀
      simpa [hx₀_bar] using hΨ_uniq q hq_U₀ x₀ hrig_q
    have hdiff_Ψq : HasFDerivAt Ψ (fderiv ℝ Ψ (q, c₀)) (q, c₀) :=
      ((hΨ_smooth.differentiableOn (by simp)).differentiableAt
        ((hU₀_open.prod isOpen_univ).mem_nhds (hφ_sub hq_src))).hasFDerivAt
    have hdiff_φq : HasFDerivAt φ (fderiv ℝ φ (q, c₀)) (q, c₀) :=
      ((hφC.differentiableOn (by simp)).differentiableAt
        (φ.open_source.mem_nhds hq_src)).hasFDerivAt
    have hdiff_ψΨ : HasFDerivAt (fun x ↦ ψ (Ψ x)) (fderiv ℝ Ψ (q, c₀)) (q, c₀) := by
      have hψq : HasFDerivAt ψ (ContinuousLinearMap.id ℝ (G.edgeSet → ℝ)) (Ψ (q, c₀)) := by
        rwa [hΨ_const]
      have h := hψq.comp (q, c₀) hdiff_Ψq
      rw [ContinuousLinearMap.id_comp] at h
      exact h
    have hdiff_Lφ : HasFDerivAt (fun x ↦ fderiv ℝ Ψ (p, c₀) (φ x))
        ((fderiv ℝ Ψ (p, c₀)).comp (fderiv ℝ φ (q, c₀))) (q, c₀) :=
      (fderiv ℝ Ψ (p, c₀)).hasFDerivAt.comp (q, c₀) hdiff_φq
    have hderiv_eq : fderiv ℝ Ψ (q, c₀) = (fderiv ℝ Ψ (p, c₀)).comp (fderiv ℝ φ (q, c₀)) :=
      hdiff_ψΨ.unique (hdiff_Lφ.congr_of_eventuallyEq
        (Filter.eventually_of_mem (φ.open_source.mem_nhds hq_src) fun x hx ↦ hψΨ x hx))
    have hdiff_φsymm : HasFDerivAt φ.symm (fderiv ℝ φ.symm (φ (q, c₀))) (φ (q, c₀)) :=
      ((hφsymmC.differentiableOn (by simp)).differentiableAt
        (φ.open_target.mem_nhds (φ.map_source hq_src))).hasFDerivAt
    have hright_d : (fderiv ℝ φ (q, c₀)).comp (fderiv ℝ φ.symm (φ (q, c₀))) =
        ContinuousLinearMap.id ℝ _ := by
      have hcomp := (by rwa [φ.left_inv hq_src] :
          HasFDerivAt φ (fderiv ℝ φ (q, c₀)) (φ.symm (φ (q, c₀)))).comp (φ (q, c₀)) hdiff_φsymm
      have hid : HasFDerivAt (fun z ↦ φ (φ.symm z)) (ContinuousLinearMap.id ℝ _) (φ (q, c₀)) :=
        (hasFDerivAt_id _).congr_of_eventuallyEq
          (Filter.eventually_of_mem (φ.open_target.mem_nhds (φ.map_source hq_src))
            fun z hz ↦ φ.right_inv hz)
      exact hcomp.unique hid
    refine ⟨fderiv ℝ φ.symm (φ (q, c₀)) v, ?_⟩
    change fderiv ℝ Ψ (q, c₀) (fderiv ℝ φ.symm (φ (q, c₀)) v) = fderiv ℝ Ψ (p, c₀) v
    rw [hderiv_eq, ContinuousLinearMap.comp_apply]
    have hv := congrArg (fun T : _ →L[ℝ] _ ↦ T v) hright_d
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fderiv ℝ Ψ (p, c₀)) hv
  -- Deduce y ⬝ᵥ undirMeas G q = 0 for all y ∈ range dΨ(p, c₀) and all q ∈ K.
  have horth_K : ∀ q : V → EuclideanSpace ℝ (Fin d), q ∈ K →
      WithLp.toLp 2 (undirMeas G q) ∈ H := by
    have hdot_near : ∀ q ∈ K, (q, c₀) ∈ φ.source →
        ∀ y ∈ LinearMap.range (fderiv ℝ Ψ (p, c₀)).toLinearMap, y ⬝ᵥ undirMeas G q = 0 := by
      intro q hqK hq_src y hy
      obtain ⟨⟨u, w⟩, hyeq⟩ := hrange_near q hqK hq_src y hy
      change fderiv ℝ Ψ (q, c₀) (u, w) = y at hyeq
      have hq_U₀ : q ∈ U₀ := (hφ_sub hq_src).1
      have hΨ_const : Ψ (q, c₀) = x₀ := by
        have hrig_q : (undirRigMat G q)ᵀ *ᵥ x₀ = 0 := by
          ext ⟨v', s⟩
          rw [undirRigMat_transpose_mulVec, Pi.zero_apply]
          exact congr_fun (hqK s) v'
        have hx₀_bar : projB x₀ = c₀ := hΨ_proj p hp_U₀ c₀
        simpa [hx₀_bar] using hΨ_uniq q hq_U₀ x₀ hrig_q
      have hsum0 : ∑ s : Fin d, (fun i ↦ q i s) ⬝ᵥ
          (stressMatrix (edgeToStress G y) *ᵥ (fun i ↦ q i s)) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hd := hΨ_diff_eq hq_U₀ c₀ u w s
        rw [hyeq, hΨ_const] at hd
        have hdot := congrArg (fun z ↦ (fun i ↦ q i s) ⬝ᵥ z) hd
        rw [dotProduct_add, dotProduct_zero] at hdot
        have hsecond : (fun i ↦ q i s) ⬝ᵥ (stressMatrix ω₀ *ᵥ (fun i ↦ u i s)) = 0 := by
          have hq0 : stressMatrix ω₀ *ᵥ (fun i ↦ q i s) = 0 := hqK s
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            hω₀_fs.isSymm_stressMatrix.eq, hq0, zero_dotProduct]
        linarith
      rw [sum_dotProduct_stressMatrix_eq_two_mul_dotProduct_undirMeas] at hsum0
      linarith
    have hpK : p ∈ K := fun s ↦ by
      have h0 : ∀ v, (stressMatrix ω₀ *ᵥ (fun i ↦ p i s)) v = 0 := fun v ↦ by
        rw [← undirRigMat_transpose_mulVec]; exact congr_fun (hΨ_eq p hp_U₀ c₀) (v, s)
      exact funext h0
    intro q hqK
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨y, hy, rfl⟩
    have hinner : ⟪eL2.symm y, WithLp.toLp 2 (undirMeas G q)⟫_ℝ = y ⬝ᵥ undirMeas G q := by
      simp only [eL2, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    change ⟪eL2.symm y, WithLp.toLp 2 (undirMeas G q)⟫_ℝ = 0
    rw [hinner]
    have hev : ∀ᶠ t : ℝ in 𝓝 0, (p + t • q, c₀) ∈ φ.source :=
      ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
        continuous_const).continuousAt.preimage_mem_nhds
        (by simpa using φ.open_source.mem_nhds hp_φsrc)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hpoly : ∀ t : ℝ, |t| < δ →
        y ⬝ᵥ undirMeas G p +
          t * (∑ e : G.edgeSet, y e * Sym2.lift ⟨fun i j ↦ ⟪p i - p j, q i - q j⟫_ℝ,
            fun i j ↦ by
              dsimp only
              rw [show p j - p i = -(p i - p j) by abel, show q j - q i = -(q i - q j) by abel,
                inner_neg_neg]⟩ e.val) +
          t ^ 2 * (y ⬝ᵥ undirMeas G q) = 0 := by
      intro t ht
      have h0 := hdot_near (p + t • q) (K.add_mem hpK (K.smul_mem t hqK))
        (hball (by simpa [Real.dist_eq] using ht)) y hy
      rw [← h0]
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
      induction e using Sym2.inductionOn with | _ i j =>
      simp only [undirMeas, Sym2.lift_mk, Pi.add_apply, Pi.smul_apply]
      have hsub : (p i + t • q i) - (p j + t • q j) = (p i - p j) + t • (q i - q j) := by
        rw [smul_sub]; abel
      rw [hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right]
      ring
    have h0 := hpoly 0 (by simpa using hδ)
    have hp1 := hpoly (δ / 2) (by rw [abs_of_pos (half_pos hδ)]; linarith)
    have hm1 := hpoly (-(δ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hδ)]; linarith)
    have hδ_ne : (δ / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (half_pos hδ))
    have hsum2 : 2 * ((δ / 2) ^ 2 * (y ⬝ᵥ undirMeas G q)) = 0 := by linarith
    exact (mul_eq_zero.mp (by linarith : (δ / 2) ^ 2 * (y ⬝ᵥ undirMeas G q) = 0)).resolve_left
      hδ_ne
  exact ⟨ω₀, H, hω₀_eq, hK₀_ge, hfin_H, horth_K⟩

end StressParametrization

end EuclideanGeometry
