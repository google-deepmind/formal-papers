module

public import PaperLib.Dynamics.Flow.SubmanifoldChart
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.Dynamics.Flow.Stable

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# Complexified Operator Spectra, Center-Manifold Triads, and Quasi-Transversal Unfoldings

Building on `PaperLib.Dynamics.Flow.SubmanifoldChart`, this module develops complexified
operator spectra and direct-sum spectral splittings, center-manifold spectral triad
hyperbolicity, involution symmetry of stable and unstable sets, saddle-node and quasi-transversal
slice unfoldings, and concrete domain-authentic witnesses:

1. **Complexified spectra and direct-sum splittings (`Dynamics.complexifiedSpectrum`,
   `Dynamics.IsInvariantSpectralSubspace`, `Dynamics.IsHyperbolicSingularity`)**: algebraic
   complex spectrum $\sigma_{\mathbb{C}}(L_{\mathbb{C}})$ of $L_{\mathbb{C}} =
   \mathrm{id}_{\mathbb{C}} \otimes_{\mathbb{R}} L$, characteristic-polynomial root
   characterization on finite-dimensional real vector spaces, non-emptiness iff $V \neq \{0\}$ via
   algebraic closedness of $\mathbb{C}$, and binary and ternary internal direct-sum spectral union
   formulas.
2. **Center-manifold spectral triad hyperbolicity (`Dynamics.finiteDimensional_of_center_triad`,
   `Dynamics.isHyperbolicSingularity_iff_center_eq_bot_of_triad`,
   `Dynamics.sup_stable_unstable_eq_top_of_triad`)**: when $V = T^s \oplus T^u \oplus T^c$ is
   realized at an equilibrium $p$ inside an open neighborhood $M \ni p$ by $C^{r+1}$-invariant
   submanifolds $\mathcal{W}^s, \mathcal{W}^u$ and a $C^r$-invariant submanifold $\mathcal{W}^c$
   ($1 \le r$), all four spaces $T^s, T^u, T^c, V$ are finite-dimensional over $\mathbb{R}$ and
   $p$ is a hyperbolic singularity if and only if $T^c = \{0\}$ (in which case $T^s + T^u = V$).
3. **Involution symmetry, saddle-node unfoldings, and quasi-transversal slices
   (`Dynamics.IsSaddleNodeAtZero`, `Dynamics.UnfoldsSaddleNodeGenericallyAt`,
   `Dynamics.IsTypeOneQuasiTransversalAtZero`, `Dynamics.IsTypeTwoQuasiTransversalAtZero`,
   `Dynamics.symmetricSliceDiff`, `Dynamics.image_stableSet_of_involution`,
   `Dynamics.image_unstableSet_of_involution`)**: exchange of $W^s(\varphi, p)$ and
   $W^u(\varphi, \tau(p))$ under continuous time-reversing involutions, odd parity $H(-x) = -H(x)$
   and jet identities $H''(0) = 0$ and $H'''(0) = -2 F'''(0)$ for $H(x) = F(-x) - F(x)$.
4. **Signed-quadratic $C^1 \setminus C^2$ graph, curved center manifold, and jet witnesses
   (`Dynamics.signedQuadratic`)**: $\sigma(x) = x|x| \in C^1(\mathbb{R}) \setminus C^2(\mathbb{R})$
   with $C^1$-invariant graph $\Gamma(\sigma)$ under $(x, 2y)$, curved parabolic center manifold
   $\Gamma(x \mapsto x^2)$ at the non-hyperbolic equilibrium $(0, 0)$ of $(x^2, -y + x^2 + 2x^3)$
   contrasted with the hyperbolic saddle $(-x, y)$, and generic vs degenerate saddle-node and
   Type 1/Type 2 quasi-transversal slice witnesses.

## Main declarations

* `Dynamics.complexifiedSpectrum`, `Dynamics.IsInvariantSpectralSubspace`,
  `Dynamics.IsHyperbolicSingularity`: complexified operator spectrum, invariant spectral
  subspaces, and hyperbolic equilibria.
* `Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly`,
  `Dynamics.complexifiedSpectrum_eq_empty_iff`,
  `Dynamics.zero_mem_complexifiedSpectrum_of_ker_ne_bot`,
  `Dynamics.complexifiedSpectrum_eq_union_of_isCompl`,
  `Dynamics.complexifiedSpectrum_eq_union_three`: characteristic-polynomial root bridge, empty
  spectrum criterion, kernel witness, and binary/ternary direct-sum spectral splittings.
* `Dynamics.finiteDimensional_of_center_triad`,
  `Dynamics.isHyperbolicSingularity_iff_center_eq_bot_of_triad`,
  `Dynamics.sup_stable_unstable_eq_top_of_triad`: finite-dimensionality and hyperbolicity
  characterization for center-manifold spectral triads.
* `Dynamics.IsSaddleNodeAtZero`, `Dynamics.IsSaddleNodeAtZero.finiteDimensional`,
  `Dynamics.UnfoldsSaddleNodeGenericallyAt`, `Dynamics.IsTypeOneQuasiTransversalAtZero`,
  `Dynamics.IsTypeTwoQuasiTransversalAtZero`, `Dynamics.symmetricSliceDiff`: saddle-node
  singularities, generic unfoldings, Type 1 and Type 2 quasi-transversal slices, and symmetric
  slice difference.
* `Dynamics.symmetricSliceDiff_neg`, `Dynamics.iteratedDeriv_two_symmetricSliceDiff_zero`,
  `Dynamics.iteratedDeriv_three_symmetricSliceDiff_zero`,
  `Dynamics.IsTypeTwoQuasiTransversalAtZero.iteratedDeriv_three_symmetricSliceDiff_ne_zero`,
  `Dynamics.image_stableSet_of_involution`, `Dynamics.image_unstableSet_of_involution`:
  involution stable/unstable set exchange and cubic slice difference formulas.
* `Dynamics.signedQuadratic`, `Dynamics.contDiff_one_signedQuadratic`,
  `Dynamics.fderiv_signedQuadratic`, `Dynamics.not_contDiff_two_signedQuadratic`,
  `Dynamics.isCkInvariantSubmanifold_signedQuadratic`,
  `Dynamics.not_isHyperbolicSingularity_curvedCenter`,
  `Dynamics.isCkInvariantSubmanifold_parabola_curvedCenter`,
  `Dynamics.geomTangentSubspace_parabola_zero`,
  `Dynamics.isHyperbolicSingularity_linearSaddle`,
  `Dynamics.unfoldsSaddleNodeGenericallyAt_sq_add`,
  `Dynamics.not_unfoldsSaddleNodeGenericallyAt_sq`,
  `Dynamics.isTypeOneQuasiTransversalAtZero_sq`,
  `Dynamics.not_isTypeTwoQuasiTransversalAtZero_sq`,
  `Dynamics.isTypeTwoQuasiTransversalAtZero_cube`,
  `Dynamics.not_isTypeOneQuasiTransversalAtZero_cube`: domain-authentic `[Nontrivial]` witnesses.

## References

* Kansei Ushiyama, Shun Sato, Takayasu Matsuo, *Essential Convergence Rates of Continuous-Time
  Models for Optimization Methods*, arXiv:2512.23317 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Set Filter Topology

/-! ### Complexified operator spectra, hyperbolic equilibria, and direct-sum splittings -/

section ComplexifiedSpectrum

section ModuleGeneral

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The algebraic complex spectrum $\sigma_{\mathbb{C}}(L_{\mathbb{C}}) \subseteq \mathbb{C}$ of
the canonical complexification $L_{\mathbb{C}} = \mathrm{id}_{\mathbb{C}} \otimes_{\mathbb{R}} L$
of an $\mathbb{R}$-linear endomorphism $L \colon V \to V$. -/
noncomputable def complexifiedSpectrum (L : V →ₗ[ℝ] V) : Set ℂ :=
  spectrum ℂ (L.baseChange ℂ)

/-- Definitional equality for `Dynamics.complexifiedSpectrum`. -/
lemma complexifiedSpectrum_def (L : V →ₗ[ℝ] V) :
    complexifiedSpectrum L = spectrum ℂ (L.baseChange ℂ) :=
  rfl

/-- Membership characterization for `Dynamics.complexifiedSpectrum`. -/
@[simp, grind =]
lemma mem_complexifiedSpectrum_iff {L : V →ₗ[ℝ] V} {z : ℂ} :
    z ∈ complexifiedSpectrum L ↔ z ∈ spectrum ℂ (L.baseChange ℂ) :=
  Iff.rfl

/-- Predicate that a submodule $W \le V$ is an $L$-invariant spectral subspace satisfying
$P \subseteq \mathbb{C}$: $L(W) \subseteq W$ and every $z \in
\sigma_{\mathbb{C}}((L|_W)_{\mathbb{C}})$ belongs to $P$. -/
def IsInvariantSpectralSubspace (L : V →ₗ[ℝ] V) (W : Submodule ℝ V) (P : Set ℂ) : Prop :=
  ∃ hW : ∀ w ∈ W, L w ∈ W, ∀ z ∈ complexifiedSpectrum (L.restrict hW), z ∈ P

/-- Definitional equality for `Dynamics.IsInvariantSpectralSubspace`. -/
lemma isInvariantSpectralSubspace_def (L : V →ₗ[ℝ] V) (W : Submodule ℝ V) (P : Set ℂ) :
    IsInvariantSpectralSubspace L W P =
      ∃ hW : ∀ w ∈ W, L w ∈ W, ∀ z ∈ complexifiedSpectrum (L.restrict hW), z ∈ P :=
  rfl

/-- Characterization of `Dynamics.IsInvariantSpectralSubspace`. -/
@[simp, grind =]
lemma isInvariantSpectralSubspace_iff {L : V →ₗ[ℝ] V} {W : Submodule ℝ V} {P : Set ℂ} :
    IsInvariantSpectralSubspace L W P ↔
      ∃ hW : ∀ w ∈ W, L w ∈ W, ∀ z ∈ complexifiedSpectrum (L.restrict hW), z ∈ P :=
  Iff.rfl

end ModuleGeneral

section FiniteDimensionalSpectrum

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- On a finite-dimensional real vector space $V$, the complexified spectrum
$\sigma_{\mathbb{C}}(L_{\mathbb{C}})$ consists precisely of the complex roots of the real
characteristic polynomial $\chi_L$. -/
theorem mem_complexifiedSpectrum_iff_aeval_charpoly (L : V →ₗ[ℝ] V) (z : ℂ) :
    z ∈ complexifiedSpectrum L ↔ Polynomial.aeval z L.charpoly = 0 := by
  rw [mem_complexifiedSpectrum_iff, Module.End.mem_spectrum_iff_isRoot_charpoly,
    LinearMap.charpoly_baseChange, Polynomial.IsRoot.def, Polynomial.eval_map,
    ← Polynomial.aeval_def]

/-- On a finite-dimensional real vector space $V$, $\sigma_{\mathbb{C}}(L_{\mathbb{C}}) = \emptyset$
if and only if $V = \{0\}$ (`Subsingleton V`). -/
theorem complexifiedSpectrum_eq_empty_iff (L : V →ₗ[ℝ] V) :
    complexifiedSpectrum L = ∅ ↔ Subsingleton V := by
  rw [Set.eq_empty_iff_forall_notMem]
  simp only [mem_complexifiedSpectrum_iff_aeval_charpoly]
  constructor
  · intro h
    by_contra hns
    rw [not_subsingleton_iff_nontrivial] at hns
    have hpos : 0 < Module.finrank ℝ V := Module.finrank_pos
    have hdeg : L.charpoly.degree ≠ 0 := by
      rw [L.charpoly.degree_eq_natDegree L.charpoly_monic.ne_zero, L.charpoly_natDegree]
      exact_mod_cast hpos.ne'
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ L.charpoly hdeg
    exact h z hz
  · intro hV z
    have hfin0 : Module.finrank ℝ V = 0 := Module.finrank_zero_of_subsingleton
    have hchar1 : L.charpoly = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero L.charpoly_monic
        (L.charpoly_natDegree.trans hfin0)
    rw [hchar1, map_one]
    exact one_ne_zero

/-- Every nonzero element in the kernel of a finite-dimensional real endomorphism $L$ witnesses
$0 \in \sigma_{\mathbb{C}}(L_{\mathbb{C}})$. -/
theorem zero_mem_complexifiedSpectrum_of_ker_ne_bot {L : V →ₗ[ℝ] V} {w : V}
    (hw : w ≠ 0) (hLw : L w = 0) :
    (0 : ℂ) ∈ complexifiedSpectrum L := by
  rw [mem_complexifiedSpectrum_iff_aeval_charpoly]
  have h0 : (0 : ℝ) ∈ spectrum ℝ L := by
    rw [← Module.End.hasEigenvalue_iff_mem_spectrum, Module.End.hasEigenvalue_iff,
      Submodule.ne_bot_iff]
    exact ⟨w, by simp [hLw], hw⟩
  rw [Module.End.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def] at h0
  have hcoeff : L.charpoly.coeff 0 = 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, hcoeff, map_zero]

private lemma charpoly_eq_mul_of_isCompl {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (L : W →ₗ[ℝ] W) {W₁ W₂ : Submodule ℝ W} (hc : IsCompl W₁ W₂)
    (hW₁ : ∀ w ∈ W₁, L w ∈ W₁) (hW₂ : ∀ w ∈ W₂, L w ∈ W₂) :
    L.charpoly = (L.restrict hW₁).charpoly * (L.restrict hW₂).charpoly := by
  have h1 : W₁ ≤ W₁.comap L := hW₁
  rw [L.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W₁ h1]
  congr 1
  let e : (W ⧸ W₁) ≃ₗ[ℝ] W₂ := W₁.quotientEquivOfIsCompl W₂ hc
  have hconj : e.conj (W₁.mapQ W₁ L h1) = L.restrict hW₂ := by
    apply LinearMap.ext
    rintro ⟨w₂, hw₂⟩
    have hsymm : e.symm ⟨w₂, hw₂⟩ = W₁.mkQ w₂ := by simp [e]
    have hmap : W₁.mapQ W₁ L h1 (W₁.mkQ w₂) = W₁.mkQ (L w₂) := rfl
    have heval : e (W₁.mkQ (L w₂)) = ⟨L w₂, hW₂ w₂ hw₂⟩ :=
      W₁.quotientEquivOfIsCompl_apply_mk_right hc ⟨L w₂, hW₂ w₂ hw₂⟩
    rw [LinearEquiv.conj_apply_apply, hsymm, hmap, heval]
    rfl
  rw [← hconj]
  exact (LinearEquiv.charpoly_conj e (W₁.mapQ W₁ L h1)).symm

/-- **Binary Direct-Sum Complexified Spectrum Formula.** For any $L$-invariant internal direct sum
$V = W_1 \oplus W_2$ of a finite-dimensional real vector space $V$,
$\sigma_{\mathbb{C}}(L_{\mathbb{C}}) = \sigma_{\mathbb{C}}((L|_{W_1})_{\mathbb{C}}) \cup
\sigma_{\mathbb{C}}((L|_{W_2})_{\mathbb{C}})$. -/
theorem complexifiedSpectrum_eq_union_of_isCompl (L : V →ₗ[ℝ] V) {W₁ W₂ : Submodule ℝ V}
    (hc : IsCompl W₁ W₂) (hW₁ : ∀ w ∈ W₁, L w ∈ W₁) (hW₂ : ∀ w ∈ W₂, L w ∈ W₂) :
    complexifiedSpectrum L =
      complexifiedSpectrum (L.restrict hW₁) ∪ complexifiedSpectrum (L.restrict hW₂) := by
  ext z
  simp only [Set.mem_union, mem_complexifiedSpectrum_iff_aeval_charpoly,
    charpoly_eq_mul_of_isCompl L hc hW₁ hW₂, map_mul, mul_eq_zero]

private def comapSubtypeLinearEquiv {W : Type*} [AddCommGroup W] [Module ℝ W]
    {A B : Submodule ℝ W} (hAB : A ≤ B) :
    ↥(A.comap B.subtype) ≃ₗ[ℝ] ↥A where
  toFun x := ⟨x.val.val, x.property⟩
  invFun a := ⟨⟨a.val, hAB a.property⟩, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Ternary Direct-Sum Complexified Spectrum Formula.** For any $L$-invariant internal direct sum
$V = W_1 \oplus W_2 \oplus W_3$ ($W_1 + W_2 + W_3 = V$, $W_1 \cap W_2 = \{0\}$,
$(W_1 + W_2) \cap W_3 = \{0\}$) of a finite-dimensional real vector space $V$,
$\sigma_{\mathbb{C}}(L_{\mathbb{C}})$ equals the union of the three restricted complexified
spectra. -/
theorem complexifiedSpectrum_eq_union_three (L : V →ₗ[ℝ] V) {W₁ W₂ W₃ : Submodule ℝ V}
    (hsup : W₁ ⊔ W₂ ⊔ W₃ = ⊤) (hd12 : Disjoint W₁ W₂) (hd123 : Disjoint (W₁ ⊔ W₂) W₃)
    (hW₁ : ∀ w ∈ W₁, L w ∈ W₁) (hW₂ : ∀ w ∈ W₂, L w ∈ W₂) (hW₃ : ∀ w ∈ W₃, L w ∈ W₃) :
    complexifiedSpectrum L =
      complexifiedSpectrum (L.restrict hW₁) ∪ complexifiedSpectrum (L.restrict hW₂) ∪
        complexifiedSpectrum (L.restrict hW₃) := by
  have hc123 : IsCompl (W₁ ⊔ W₂) W₃ := ⟨hd123, codisjoint_iff.mpr hsup⟩
  have hW12 : ∀ w ∈ W₁ ⊔ W₂, L w ∈ W₁ ⊔ W₂ := by
    intro w hw
    rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup (hW₁ w₁ hw₁) (hW₂ w₂ hw₂)
  rw [complexifiedSpectrum_eq_union_of_isCompl L hc123 hW12 hW₃]
  congr 1
  let S₁ : Submodule ℝ ↥(W₁ ⊔ W₂) := W₁.comap (W₁ ⊔ W₂).subtype
  let S₂ : Submodule ℝ ↥(W₁ ⊔ W₂) := W₂.comap (W₁ ⊔ W₂).subtype
  have hcS : IsCompl S₁ S₂ := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro ⟨x, hx⟩ hx1 hx2
      exact Subtype.ext (Submodule.disjoint_def.mp hd12 x hx1 hx2)
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨x, hx⟩ _
      rcases Submodule.mem_sup.mp hx with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      have hw₁' : (⟨w₁, Submodule.mem_sup_left hw₁⟩ : ↥(W₁ ⊔ W₂)) ∈ S₁ := hw₁
      have hw₂' : (⟨w₂, Submodule.mem_sup_right hw₂⟩ : ↥(W₁ ⊔ W₂)) ∈ S₂ := hw₂
      exact Submodule.add_mem_sup hw₁' hw₂'
  have hS₁ : ∀ x ∈ S₁, L.restrict hW12 x ∈ S₁ := fun ⟨x, _⟩ hx ↦ hW₁ x hx
  have hS₂ : ∀ x ∈ S₂, L.restrict hW12 x ∈ S₂ := fun ⟨x, _⟩ hx ↦ hW₂ x hx
  rw [complexifiedSpectrum_eq_union_of_isCompl (L.restrict hW12) hcS hS₁ hS₂]
  let e₁ := comapSubtypeLinearEquiv (le_sup_left : W₁ ≤ W₁ ⊔ W₂)
  let e₂ := comapSubtypeLinearEquiv (le_sup_right : W₂ ≤ W₁ ⊔ W₂)
  have hchar1 : ((L.restrict hW12).restrict hS₁).charpoly = (L.restrict hW₁).charpoly := by
    have hconj1 : e₁.conj ((L.restrict hW12).restrict hS₁) = L.restrict hW₁ := by
      ext ⟨w, hw⟩; rfl
    rw [← hconj1, LinearEquiv.charpoly_conj]
  have hchar2 : ((L.restrict hW12).restrict hS₂).charpoly = (L.restrict hW₂).charpoly := by
    have hconj2 : e₂.conj ((L.restrict hW12).restrict hS₂) = L.restrict hW₂ := by
      ext ⟨w, hw⟩; rfl
    rw [← hconj2, LinearEquiv.charpoly_conj]
  ext z
  simp only [Set.mem_union, mem_complexifiedSpectrum_iff_aeval_charpoly, hchar1, hchar2]

end FiniteDimensionalSpectrum

section HyperbolicAndTriad

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Predicate that $p \in V$ is a hyperbolic singularity of a vector field $v \colon V \to V$:
$v$ is Fréchet differentiable at $p$, $v(p) = 0$, and every $z \in
\sigma_{\mathbb{C}}((\mathrm{d}v_p)_{\mathbb{C}})$ satisfies $\mathrm{Re}(z) \neq 0$. -/
def IsHyperbolicSingularity (v : V → V) (p : V) : Prop :=
  DifferentiableAt ℝ v p ∧ v p = 0 ∧
    ∀ z ∈ complexifiedSpectrum (fderiv ℝ v p).toLinearMap, z.re ≠ 0

/-- Definitional equality for `Dynamics.IsHyperbolicSingularity`. -/
lemma isHyperbolicSingularity_def (v : V → V) (p : V) :
    IsHyperbolicSingularity v p =
      (DifferentiableAt ℝ v p ∧ v p = 0 ∧
        ∀ z ∈ complexifiedSpectrum (fderiv ℝ v p).toLinearMap, z.re ≠ 0) :=
  rfl

/-- Characterization of `Dynamics.IsHyperbolicSingularity`. -/
@[simp, grind =]
lemma isHyperbolicSingularity_iff {v : V → V} {p : V} :
    IsHyperbolicSingularity v p ↔
      DifferentiableAt ℝ v p ∧ v p = 0 ∧
        ∀ z ∈ complexifiedSpectrum (fderiv ℝ v p).toLinearMap, z.re ≠ 0 :=
  Iff.rfl

/-- **Center-Manifold Triad Finite-Dimensionality.** When $V = T^s + T^u + T^c$ is realized at
$p \in M$ inside an open neighborhood $M \ni p$ as $T_p^{(1)} \mathcal{W}^s = T^s$,
$T_p^{(1)} \mathcal{W}^u = T^u$, and $T_p^{(1)} \mathcal{W}^c = T^c$ for $C^{r+1}$-invariant
submanifolds $\mathcal{W}^s, \mathcal{W}^u$ and a $C^r$-invariant submanifold $\mathcal{W}^c$
($1 \le r$) through $p$, all four real vector spaces $T^s, T^u, T^c, V$ are finite-dimensional. -/
theorem finiteDimensional_of_center_triad {v : V → V} {p : V} {M Ws Wu Wc : Set V}
    {Ts Tu Tc : Submodule ℝ V} {ds du dc : ℕ} {r : ℕ∞}
    (hsup : Ts ⊔ Tu ⊔ Tc = ⊤) (hM_open : IsOpen M) (hpM : p ∈ M) (hr : 1 ≤ r)
    (hpWs : p ∈ Ws) (hpWu : p ∈ Wu) (hpWc : p ∈ Wc)
    (hWs : IsCkInvariantSubmanifold (r + 1) M Ws ds v)
    (hWu : IsCkInvariantSubmanifold (r + 1) M Wu du v)
    (hWc : IsCkInvariantSubmanifold r M Wc dc v)
    (hTs_tan : geomTangentSubspace (1 : WithTop ℕ∞) Ws p = Ts)
    (hTu_tan : geomTangentSubspace (1 : WithTop ℕ∞) Wu p = Tu)
    (hTc_tan : geomTangentSubspace (1 : WithTop ℕ∞) Wc p = Tc) :
    FiniteDimensional ℝ Ts ∧ FiniteDimensional ℝ Tu ∧
      FiniteDimensional ℝ Tc ∧ FiniteDimensional ℝ V := by
  have hpM_nhds : M ∈ 𝓝 p := hM_open.mem_nhds hpM
  have hWc1 : IsCkSubmanifold 1 M Wc dc := hWc.1.of_le le_rfl hr
  have hTs_fd : FiniteDimensional ℝ Ts := by
    have htan : geomTangentSubspace (1 : WithTop ℕ∞) (Ws ∩ M) p = Ts := by
      rw [geomTangentSubspace_inter_mem_nhds _ Ws hpM_nhds, hTs_tan]
    rw [← htan, inter_eq_left.mpr hWs.1.2.1]
    exact hWs.1.finiteDimensional_geomTangentSubspace hpWs
  have hTu_fd : FiniteDimensional ℝ Tu :=
    hTu_tan ▸ hWu.1.finiteDimensional_geomTangentSubspace hpWu
  have hTc_fd : FiniteDimensional ℝ Tc :=
    hTc_tan ▸ hWc1.finiteDimensional_geomTangentSubspace hpWc
  have htop : Module.Finite ℝ (⊤ : Submodule ℝ V) := by
    rw [← hsup]
    exact Submodule.finite_sup (Ts ⊔ Tu) Tc
  have hV_fd : FiniteDimensional ℝ V :=
    Module.Finite.of_surjective (Submodule.topEquiv (R := ℝ) (M := V)).toLinearMap
      (Submodule.topEquiv (R := ℝ) (M := V)).surjective
  exact ⟨hTs_fd, hTu_fd, hTc_fd, hV_fd⟩

/-- **Center-Manifold Spectral Triad Hyperbolicity Criterion.** Let $v \colon V \to V$ satisfy
$v(p) = 0$ with Fréchet derivative $\mathrm{d}v_p = L \in \mathcal{L}(V, V)$, and let
$T^s, T^u, T^c \le V$ be $L$-invariant spectral subspaces with $\mathrm{Re}(z) < 0$ on $T^s$,
$\mathrm{Re}(z) > 0$ on $T^u$, and $\mathrm{Re}(z) = 0$ on $T^c$ decomposing
$V = T^s \oplus T^u \oplus T^c$, realized at $p$ inside an open neighborhood $M \ni p$ by
$C^{r+1}$-invariant submanifolds $\mathcal{W}^s, \mathcal{W}^u$ and a $C^r$-invariant submanifold
$\mathcal{W}^c$ ($1 \le r$) through $p$. Then $p$ is a hyperbolic singularity of $v$ if and only
if $T^c = \{0\}$. -/
theorem isHyperbolicSingularity_iff_center_eq_bot_of_triad
    {v : V → V} {p : V} {L : V →L[ℝ] V} {M Ws Wu Wc : Set V}
    {Ts Tu Tc : Submodule ℝ V} {ds du dc : ℕ} {r : ℕ∞}
    (hvp : v p = 0) (hvL : HasFDerivAt v L p)
    (hTs_spec : IsInvariantSpectralSubspace L.toLinearMap Ts {z : ℂ | z.re < 0})
    (hTu_spec : IsInvariantSpectralSubspace L.toLinearMap Tu {z : ℂ | 0 < z.re})
    (hTc_spec : IsInvariantSpectralSubspace L.toLinearMap Tc {z : ℂ | z.re = 0})
    (hsup : Ts ⊔ Tu ⊔ Tc = ⊤) (hd_su : Disjoint Ts Tu) (hd_suc : Disjoint (Ts ⊔ Tu) Tc)
    (hM_open : IsOpen M) (hpM : p ∈ M) (hr : 1 ≤ r)
    (hpWs : p ∈ Ws) (hpWu : p ∈ Wu) (hpWc : p ∈ Wc)
    (hWs : IsCkInvariantSubmanifold (r + 1) M Ws ds v)
    (hWu : IsCkInvariantSubmanifold (r + 1) M Wu du v)
    (hWc : IsCkInvariantSubmanifold r M Wc dc v)
    (hTs_tan : geomTangentSubspace (1 : WithTop ℕ∞) Ws p = Ts)
    (hTu_tan : geomTangentSubspace (1 : WithTop ℕ∞) Wu p = Tu)
    (hTc_tan : geomTangentSubspace (1 : WithTop ℕ∞) Wc p = Tc) :
    IsHyperbolicSingularity v p ↔ Tc = ⊥ := by
  obtain ⟨hTs_fd, hTu_fd, hTc_fd, hV_fd⟩ :=
    finiteDimensional_of_center_triad hsup hM_open hpM hr hpWs hpWu hpWc hWs hWu hWc
      hTs_tan hTu_tan hTc_tan
  rcases hTs_spec with ⟨hTs_inv, hTs_re⟩
  rcases hTu_spec with ⟨hTu_inv, hTu_re⟩
  rcases hTc_spec with ⟨hTc_inv, hTc_re⟩
  have hspec_eq := complexifiedSpectrum_eq_union_three L.toLinearMap hsup hd_su hd_suc
    hTs_inv hTu_inv hTc_inv
  rw [isHyperbolicSingularity_iff, hvL.fderiv, hspec_eq]
  constructor
  · rintro ⟨-, -, hre_ne⟩
    have hempty : complexifiedSpectrum (L.toLinearMap.restrict hTc_inv) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro z hz
      exact hre_ne z (Or.inr hz) (hTc_re z hz)
    have hsub : Subsingleton ↥Tc :=
      (complexifiedSpectrum_eq_empty_iff (L.toLinearMap.restrict hTc_inv)).mp hempty
    exact Tc.eq_bot_of_subsingleton
  · intro hTc_bot
    refine ⟨hvL.differentiableAt, hvp, ?_⟩
    have hsub : Subsingleton ↥Tc := hTc_bot.symm ▸ inferInstance
    have hempty : complexifiedSpectrum (L.toLinearMap.restrict hTc_inv) = ∅ :=
      (complexifiedSpectrum_eq_empty_iff (L.toLinearMap.restrict hTc_inv)).mpr hsub
    rw [hempty, Set.union_empty]
    rintro z (hzs | hzu)
    · exact (hTs_re z hzs).ne
    · exact (hTu_re z hzu).ne'

/-- When $T^c = \{0\}$ in a spectral triad $T^s + T^u + T^c = V$, the stable and unstable
subspaces span $V$: $T^s + T^u = V$. -/
theorem sup_stable_unstable_eq_top_of_triad {Ts Tu Tc : Submodule ℝ V}
    (hsup : Ts ⊔ Tu ⊔ Tc = ⊤) (hTc : Tc = ⊥) :
    Ts ⊔ Tu = ⊤ := by
  simpa [hTc] using hsup

end HyperbolicAndTriad

end ComplexifiedSpectrum

/-! ### Saddle-node unfoldings, quasi-transversal slices, and involution symmetry -/

section UnfoldingsAndInvolution

section UnfoldingDefs

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Predicate that a center subspace $T^c \le V$ and one-dimensional profile
$v_c \colon \mathbb{R} \to \mathbb{R}$ form a saddle-node singularity at $0$:
$\dim_{\mathbb{R}} T^c = 1$, $v_c$ is $C^2$ at $0$, $v_c(0) = v_c'(0) = 0$, and
$v_c''(0) \neq 0$. -/
def IsSaddleNodeAtZero (Tc : Submodule ℝ V) (vc : ℝ → ℝ) : Prop :=
  Module.finrank ℝ Tc = 1 ∧ ContDiffAt ℝ 2 vc 0 ∧ vc 0 = 0 ∧
    deriv vc 0 = 0 ∧ iteratedDeriv 2 vc 0 ≠ 0

/-- Definitional equality for `Dynamics.IsSaddleNodeAtZero`. -/
lemma isSaddleNodeAtZero_def (Tc : Submodule ℝ V) (vc : ℝ → ℝ) :
    IsSaddleNodeAtZero Tc vc =
      (Module.finrank ℝ Tc = 1 ∧ ContDiffAt ℝ 2 vc 0 ∧ vc 0 = 0 ∧
        deriv vc 0 = 0 ∧ iteratedDeriv 2 vc 0 ≠ 0) :=
  rfl

/-- Characterization of `Dynamics.IsSaddleNodeAtZero`. -/
@[simp, grind =]
lemma isSaddleNodeAtZero_iff {Tc : Submodule ℝ V} {vc : ℝ → ℝ} :
    IsSaddleNodeAtZero Tc vc ↔
      Module.finrank ℝ Tc = 1 ∧ ContDiffAt ℝ 2 vc 0 ∧ vc 0 = 0 ∧
        deriv vc 0 = 0 ∧ iteratedDeriv 2 vc 0 ≠ 0 :=
  Iff.rfl

/-- Because $\dim_{\mathbb{R}} T^c = 1 > 0$, any saddle-node center subspace $T^c \le V$ is
automatically finite-dimensional over $\mathbb{R}$ (eliminating the `finrank = 0` junk case). -/
theorem IsSaddleNodeAtZero.finiteDimensional {Tc : Submodule ℝ V} {vc : ℝ → ℝ}
    (h : IsSaddleNodeAtZero Tc vc) :
    FiniteDimensional ℝ Tc :=
  FiniteDimensional.of_finrank_pos (by have := h.1; omega)

/-- Predicate that a one-parameter family $v_c \colon \mathbb{R} \times \mathbb{R} \to \mathbb{R}$
generically unfolds a saddle-node on $T^c \le V$ at $\mu_0 \in \mathbb{R}$: $v_c$ is $C^2$ at
$(\mu_0, 0)$, $v_c(\mu_0, \cdot)$ is a saddle-node at $0$, and
$\partial_\mu v_c(\mu_0, 0) \neq 0$. -/
def UnfoldsSaddleNodeGenericallyAt (Tc : Submodule ℝ V) (vc : ℝ × ℝ → ℝ) (μ₀ : ℝ) : Prop :=
  ContDiffAt ℝ 2 vc (μ₀, 0) ∧ IsSaddleNodeAtZero Tc (fun x ↦ vc (μ₀, x)) ∧
    deriv (fun μ ↦ vc (μ, 0)) μ₀ ≠ 0

/-- Definitional equality for `Dynamics.UnfoldsSaddleNodeGenericallyAt`. -/
lemma unfoldsSaddleNodeGenericallyAt_def (Tc : Submodule ℝ V) (vc : ℝ × ℝ → ℝ) (μ₀ : ℝ) :
    UnfoldsSaddleNodeGenericallyAt Tc vc μ₀ =
      (ContDiffAt ℝ 2 vc (μ₀, 0) ∧ IsSaddleNodeAtZero Tc (fun x ↦ vc (μ₀, x)) ∧
        deriv (fun μ ↦ vc (μ, 0)) μ₀ ≠ 0) :=
  rfl

/-- Characterization of `Dynamics.UnfoldsSaddleNodeGenericallyAt`. -/
@[simp, grind =]
lemma unfoldsSaddleNodeGenericallyAt_iff {Tc : Submodule ℝ V} {vc : ℝ × ℝ → ℝ} {μ₀ : ℝ} :
    UnfoldsSaddleNodeGenericallyAt Tc vc μ₀ ↔
      ContDiffAt ℝ 2 vc (μ₀, 0) ∧ IsSaddleNodeAtZero Tc (fun x ↦ vc (μ₀, x)) ∧
        deriv (fun μ ↦ vc (μ, 0)) μ₀ ≠ 0 :=
  Iff.rfl

end UnfoldingDefs

section QuasiTransversalAndInvolution

/-- Predicate that a cross-section profile $F \colon \mathbb{R} \to \mathbb{R}$ is a Type 1
quasi-transversal slice at $0$: $F$ is $C^2$ at $0$, $F(0) = F'(0) = 0$, and $F''(0) \neq 0$. -/
def IsTypeOneQuasiTransversalAtZero (F : ℝ → ℝ) : Prop :=
  ContDiffAt ℝ 2 F 0 ∧ F 0 = 0 ∧ deriv F 0 = 0 ∧ iteratedDeriv 2 F 0 ≠ 0

/-- Definitional equality for `Dynamics.IsTypeOneQuasiTransversalAtZero`. -/
lemma isTypeOneQuasiTransversalAtZero_def (F : ℝ → ℝ) :
    IsTypeOneQuasiTransversalAtZero F =
      (ContDiffAt ℝ 2 F 0 ∧ F 0 = 0 ∧ deriv F 0 = 0 ∧ iteratedDeriv 2 F 0 ≠ 0) :=
  rfl

/-- Characterization of `Dynamics.IsTypeOneQuasiTransversalAtZero`. -/
@[simp, grind =]
lemma isTypeOneQuasiTransversalAtZero_iff {F : ℝ → ℝ} :
    IsTypeOneQuasiTransversalAtZero F ↔
      ContDiffAt ℝ 2 F 0 ∧ F 0 = 0 ∧ deriv F 0 = 0 ∧ iteratedDeriv 2 F 0 ≠ 0 :=
  Iff.rfl

/-- Predicate that a cross-section profile $F \colon \mathbb{R} \to \mathbb{R}$ is a Type 2
quasi-transversal slice at $0$: $F$ is $C^3$ at $0$, $F(0) = F'(0) = F''(0) = 0$, and
$F'''(0) \neq 0$. -/
def IsTypeTwoQuasiTransversalAtZero (F : ℝ → ℝ) : Prop :=
  ContDiffAt ℝ 3 F 0 ∧ F 0 = 0 ∧ deriv F 0 = 0 ∧
    iteratedDeriv 2 F 0 = 0 ∧ iteratedDeriv 3 F 0 ≠ 0

/-- Definitional equality for `Dynamics.IsTypeTwoQuasiTransversalAtZero`. -/
lemma isTypeTwoQuasiTransversalAtZero_def (F : ℝ → ℝ) :
    IsTypeTwoQuasiTransversalAtZero F =
      (ContDiffAt ℝ 3 F 0 ∧ F 0 = 0 ∧ deriv F 0 = 0 ∧
        iteratedDeriv 2 F 0 = 0 ∧ iteratedDeriv 3 F 0 ≠ 0) :=
  rfl

/-- Characterization of `Dynamics.IsTypeTwoQuasiTransversalAtZero`. -/
@[simp, grind =]
lemma isTypeTwoQuasiTransversalAtZero_iff {F : ℝ → ℝ} :
    IsTypeTwoQuasiTransversalAtZero F ↔
      ContDiffAt ℝ 3 F 0 ∧ F 0 = 0 ∧ deriv F 0 = 0 ∧
        iteratedDeriv 2 F 0 = 0 ∧ iteratedDeriv 3 F 0 ≠ 0 :=
  Iff.rfl

/-- The symmetric slice difference $H(x) \coloneqq F(-x) - F(x)$ of a cross-section profile
$F \colon \mathbb{R} \to \mathbb{R}$. -/
def symmetricSliceDiff (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  F (-x) - F x

/-- Definitional equality for `Dynamics.symmetricSliceDiff`. -/
lemma symmetricSliceDiff_def (F : ℝ → ℝ) :
    symmetricSliceDiff F = fun x ↦ F (-x) - F x :=
  rfl

/-- Pointwise evaluation of `Dynamics.symmetricSliceDiff`. -/
@[simp, grind =]
lemma symmetricSliceDiff_apply (F : ℝ → ℝ) (x : ℝ) :
    symmetricSliceDiff F x = F (-x) - F x :=
  rfl

/-- The symmetric slice difference $H(x) = F(-x) - F(x)$ is odd: $H(-x) = -H(x)$. -/
theorem symmetricSliceDiff_neg (F : ℝ → ℝ) (x : ℝ) :
    symmetricSliceDiff F (-x) = -symmetricSliceDiff F x := by
  simp only [symmetricSliceDiff_apply, neg_neg]
  ring

/-- Whenever $F \colon \mathbb{R} \to \mathbb{R}$ is $C^2$ at $0$, the second derivative of the
symmetric slice difference $H(x) = F(-x) - F(x)$ vanishes at $0$: $H''(0) = 0$. -/
theorem iteratedDeriv_two_symmetricSliceDiff_zero {F : ℝ → ℝ} (hF : ContDiffAt ℝ 2 F 0) :
    iteratedDeriv 2 (symmetricSliceDiff F) 0 = 0 := by
  have hneg : ContDiffAt ℝ 2 (fun x : ℝ ↦ F (-x)) 0 := by
    have h0 : ContDiffAt ℝ 2 F (-0) := by simpa using hF
    exact h0.comp (0 : ℝ) contDiffAt_id.neg
  have hsub : iteratedDeriv 2 (symmetricSliceDiff F) 0 =
      iteratedDeriv 2 (fun x ↦ F (-x)) 0 - iteratedDeriv 2 F 0 :=
    iteratedDeriv_fun_sub hneg hF
  rw [hsub, iteratedDeriv_comp_neg]
  norm_num

/-- Whenever $F \colon \mathbb{R} \to \mathbb{R}$ is $C^3$ at $0$, the third derivative of the
symmetric slice difference $H(x) = F(-x) - F(x)$ satisfies $H'''(0) = -2 F'''(0)$. -/
theorem iteratedDeriv_three_symmetricSliceDiff_zero {F : ℝ → ℝ} (hF : ContDiffAt ℝ 3 F 0) :
    iteratedDeriv 3 (symmetricSliceDiff F) 0 = -2 * iteratedDeriv 3 F 0 := by
  have hneg : ContDiffAt ℝ 3 (fun x : ℝ ↦ F (-x)) 0 := by
    have h0 : ContDiffAt ℝ 3 F (-0) := by simpa using hF
    exact h0.comp (0 : ℝ) contDiffAt_id.neg
  have hsub : iteratedDeriv 3 (symmetricSliceDiff F) 0 =
      iteratedDeriv 3 (fun x ↦ F (-x)) 0 - iteratedDeriv 3 F 0 :=
    iteratedDeriv_fun_sub hneg hF
  rw [hsub, iteratedDeriv_comp_neg]
  norm_num
  ring

/-- For any Type 2 quasi-transversal slice $F$, the symmetric slice difference $H = F(-\cdot) - F$
has nonvanishing cubic jet $H'''(0) \neq 0$. -/
theorem IsTypeTwoQuasiTransversalAtZero.iteratedDeriv_three_symmetricSliceDiff_ne_zero
    {F : ℝ → ℝ} (hF : IsTypeTwoQuasiTransversalAtZero F) :
    iteratedDeriv 3 (symmetricSliceDiff F) 0 ≠ 0 := by
  rw [iteratedDeriv_three_symmetricSliceDiff_zero hF.1]
  exact mul_ne_zero (by norm_num) hF.2.2.2.2

/-- **Time-Reversing Involution Exchanges Stable and Unstable Sets (Forward).** For a continuous
involution $\tau \colon Y \to Y$ ($\tau \circ \tau = \mathrm{id}_Y$) and a continuous flow
$\varphi \colon \mathbb{R} \times Y \to Y$ satisfying $\varphi_t(\tau(y)) = \tau(\varphi_{-t}(y))$,
$\tau(W^s(\varphi, p)) = W^u(\varphi, \tau(p))$ for every $p \in Y$. -/
theorem image_stableSet_of_involution {Y : Type*} [TopologicalSpace Y]
    (ϕ : Flow ℝ Y) {τ : Y → Y} (hτ_cont : Continuous τ) (hτ_inv : ∀ y, τ (τ y) = y)
    (hϕτ : ∀ t y, ϕ t (τ y) = τ (ϕ (-t) y)) (p : Y) :
    τ '' ϕ.stableSet p = ϕ.unstableSet (τ p) := by
  ext z
  simp only [mem_image, Flow.mem_stableSet, Flow.mem_unstableSet]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hcomp : Tendsto (fun t : ℝ ↦ τ (ϕ (-t) y)) atBot (𝓝 (τ p)) :=
      (hτ_cont.continuousAt.tendsto.comp hy).comp tendsto_neg_atBot_atTop
    simpa only [Function.comp_def, ← hϕτ] using hcomp
  · intro hz
    refine ⟨τ z, ?_, hτ_inv z⟩
    have hcomp : Tendsto (fun t : ℝ ↦ τ (ϕ (-t) z)) atTop (𝓝 (τ (τ p))) :=
      (hτ_cont.continuousAt.tendsto.comp hz).comp tendsto_neg_atTop_atBot
    simpa only [Function.comp_def, ← hϕτ, hτ_inv] using hcomp

/-- **Time-Reversing Involution Exchanges Unstable and Stable Sets (Backward).** Under the same
time-reversing involution hypotheses, $\tau(W^u(\varphi, p)) = W^s(\varphi, \tau(p))$ for every
$p \in Y$. -/
theorem image_unstableSet_of_involution {Y : Type*} [TopologicalSpace Y]
    (ϕ : Flow ℝ Y) {τ : Y → Y} (hτ_cont : Continuous τ) (hτ_inv : ∀ y, τ (τ y) = y)
    (hϕτ : ∀ t y, ϕ t (τ y) = τ (ϕ (-t) y)) (p : Y) :
    τ '' ϕ.unstableSet p = ϕ.stableSet (τ p) := by
  have hrev : ∀ t y, ϕ.reverse t (τ y) = τ (ϕ.reverse (-t) y) := fun t y ↦ by
    simpa [Flow.reverse_apply] using hϕτ (-t) y
  simpa only [Flow.stableSet_reverse, Flow.unstableSet_reverse] using
    image_stableSet_of_involution ϕ.reverse hτ_cont hτ_inv hrev p

end QuasiTransversalAndInvolution

end UnfoldingsAndInvolution

/-! ### Signed-quadratic $C^1 \setminus C^2$ graph, curved center manifold, and jet witnesses -/

section Witnesses

/-- The signed-quadratic profile $\sigma(x) \coloneqq x |x|$ on $\mathbb{R}$. -/
def signedQuadratic (x : ℝ) : ℝ :=
  x * |x|

/-- Definitional equality for `Dynamics.signedQuadratic`. -/
lemma signedQuadratic_def : signedQuadratic = fun x ↦ x * |x| := rfl

/-- Pointwise evaluation of `Dynamics.signedQuadratic`. -/
@[simp, grind =]
lemma signedQuadratic_apply (x : ℝ) : signedQuadratic x = x * |x| := rfl

/-- Pointwise derivative $\sigma'(x) = 2|x|$ of the signed-quadratic function $\sigma(x) = x|x|$. -/
theorem hasDerivAt_signedQuadratic (x : ℝ) :
    HasDerivAt signedQuadratic (2 * |x|) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have heq : signedQuadratic =ᶠ[𝓝 x] fun y ↦ -(y * y) := by
      filter_upwards [gt_mem_nhds hx] with y hy
      simp [signedQuadratic_apply, abs_of_neg hy]
    have hd : HasDerivAt (fun y : ℝ ↦ -(y * y)) (-(1 * x + x * 1)) x :=
      ((hasDerivAt_id x).mul (hasDerivAt_id x)).neg
    have hx_abs : -(1 * x + x * 1) = 2 * |x| := by
      rw [abs_of_neg hx]; ring
    rw [hx_abs] at hd
    exact hd.congr_of_eventuallyEq heq
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have heq : (fun t : ℝ ↦ t⁻¹ • (signedQuadratic (0 + t) - signedQuadratic 0)) =ᶠ[𝓝[≠] 0]
        fun t : ℝ ↦ |t| := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [signedQuadratic_apply, smul_eq_mul, inv_mul_cancel_left₀ ht]
    simpa using (continuous_abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm
  · have heq : signedQuadratic =ᶠ[𝓝 x] fun y ↦ y * y := by
      filter_upwards [lt_mem_nhds hx] with y hy
      simp [signedQuadratic_apply, abs_of_pos hy]
    have hd : HasDerivAt (fun y : ℝ ↦ y * y) (1 * x + x * 1) x :=
      (hasDerivAt_id x).mul (hasDerivAt_id x)
    have hx_abs : 1 * x + x * 1 = 2 * |x| := by
      rw [abs_of_pos hx]; ring
    rw [hx_abs] at hd
    exact hd.congr_of_eventuallyEq heq

/-- The signed-quadratic function $\sigma(x) = x|x|$ is globally $C^1$ on $\mathbb{R}$. -/
theorem contDiff_one_signedQuadratic : ContDiff ℝ 1 signedQuadratic := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_signedQuadratic x).differentiableAt, ?_⟩
  have hderiv : deriv signedQuadratic = fun x ↦ 2 * |x| :=
    funext fun x ↦ (hasDerivAt_signedQuadratic x).deriv
  rw [hderiv]
  exact continuous_const.mul continuous_abs

/-- The Fréchet differential of $\sigma(x) = x|x|$ at $x \in \mathbb{R}$ is
$\mathrm{d}\sigma_x = 2|x|\,\mathrm{id}_{\mathbb{R}}$. -/
theorem fderiv_signedQuadratic (x : ℝ) :
    fderiv ℝ signedQuadratic x = (2 * |x|) • ContinuousLinearMap.id ℝ ℝ := by
  ext
  simp [(hasDerivAt_signedQuadratic x).hasFDerivAt.fderiv, mul_comm]

/-- The signed-quadratic function $\sigma(x) = x|x|$ is not $C^2$ on $\mathbb{R}$. -/
theorem not_contDiff_two_signedQuadratic : ¬ ContDiff ℝ 2 signedQuadratic := by
  intro h2
  have h2' : ContDiff ℝ ((1 : ℕ∞) + 1) signedQuadratic := h2
  have hd_cd : ContDiff ℝ 1 (deriv signedQuadratic) :=
    (contDiff_succ_iff_deriv.mp h2').2.2
  have hd_diff : DifferentiableAt ℝ (deriv signedQuadratic) 0 :=
    hd_cd.differentiable one_ne_zero 0
  have hderiv : deriv signedQuadratic = fun x ↦ 2 * |x| :=
    funext fun x ↦ (hasDerivAt_signedQuadratic x).deriv
  rw [hderiv] at hd_diff
  have habs_diff : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    convert hd_diff.const_mul (2⁻¹ : ℝ) using 1
    ext y
    ring
  exact not_differentiableAt_abs_zero habs_diff

/-- The signed-quadratic graph $\Gamma(\sigma) \subseteq \mathbb{R}^2$ is a $1$-dimensional
$C^1$-invariant submanifold under the planar scaling vector field $v(x, y) = (x, 2y)$. -/
theorem isCkInvariantSubmanifold_signedQuadratic :
    IsCkInvariantSubmanifold 1 Set.univ (graphSet signedQuadratic) 1
      (fun p : ℝ × ℝ ↦ (p.1, 2 * p.2)) := by
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  suffices IsCkInvariantSubmanifold 1 Set.univ (graphSet signedQuadratic)
      (Module.finrank ℝ ℝ) (fun p : ℝ × ℝ ↦ (p.1, 2 * p.2)) by
    rwa [hfin] at this
  rw [isCkInvariantSubmanifold_graphSet_iff le_rfl contDiff_one_signedQuadratic]
  intro x
  rw [fderiv_signedQuadratic]
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    signedQuadratic_apply]
  ring

private lemma hasFDerivAt_curvedCenterField :
    HasFDerivAt (fun p : ℝ × ℝ ↦ (p.1 ^ 2, -p.2 + p.1 ^ 2 + 2 * p.1 ^ 3))
      ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))) (0, 0) := by
  have hp : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) :=
    ((hasDerivAt_pow 2 (0 : ℝ)).comp_hasFDerivAt (0, 0) hp).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp)
  have h2a : HasFDerivAt (fun p : ℝ × ℝ ↦ -p.2) (-(ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).neg
  have h2b : HasFDerivAt (fun p : ℝ × ℝ ↦ 2 * p.1 ^ 3) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) :=
    (((hasDerivAt_pow 3 (0 : ℝ)).const_mul (2 : ℝ)).comp_hasFDerivAt (0, 0) hp).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp)
  exact h1.prodMk (((h2a.add h1).add h2b).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp))

/-- On $\mathbb{R}^2$, the planar vector field $v(x, y) = (x^2, -y + x^2 + 2x^3)$ has a
non-hyperbolic equilibrium at $(0, 0)$ (since $0$ lies in the complexified spectrum of
$\mathrm{d}v_{(0, 0)}(x, y) = (0, -y)$). -/
theorem not_isHyperbolicSingularity_curvedCenter :
    ¬ IsHyperbolicSingularity
      (fun p : ℝ × ℝ ↦ (p.1 ^ 2, -p.2 + p.1 ^ 2 + 2 * p.1 ^ 3)) (0, 0) := by
  intro h
  have hf := hasFDerivAt_curvedCenterField.fderiv
  have hmem : (0 : ℂ) ∈
      complexifiedSpectrum
        (fderiv ℝ (fun p : ℝ × ℝ ↦ (p.1 ^ 2, -p.2 + p.1 ^ 2 + 2 * p.1 ^ 3))
          (0, 0)).toLinearMap := by
    refine zero_mem_complexifiedSpectrum_of_ker_ne_bot (w := ((1 : ℝ), (0 : ℝ))) (by simp) ?_
    rw [hf]
    simp
  exact h.2.2 0 hmem Complex.zero_re

/-- The curved parabola $\mathcal{W}^c = \Gamma(x \mapsto x^2) \subseteq \mathbb{R}^2$ is a
$1$-dimensional $C^\infty$-invariant (and hence $C^1$-invariant) center submanifold for
$v(x, y) = (x^2, -y + x^2 + 2x^3)$. -/
theorem isCkInvariantSubmanifold_top_parabola_curvedCenter :
    IsCkInvariantSubmanifold ⊤ Set.univ (graphSet (fun x : ℝ ↦ x ^ 2)) 1
      (fun p : ℝ × ℝ ↦ (p.1 ^ 2, -p.2 + p.1 ^ 2 + 2 * p.1 ^ 3)) := by
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  suffices IsCkInvariantSubmanifold ⊤ Set.univ (graphSet (fun x : ℝ ↦ x ^ 2))
      (Module.finrank ℝ ℝ) (fun p : ℝ × ℝ ↦ (p.1 ^ 2, -p.2 + p.1 ^ 2 + 2 * p.1 ^ 3)) by
    rwa [hfin] at this
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ x ^ 2) := contDiff_id.pow 2
  rw [isCkInvariantSubmanifold_graphSet_iff (by decide) hcd]
  intro x
  have hf : fderiv ℝ (fun t : ℝ ↦ t ^ 2) x = (2 * x) • ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp [(hasDerivAt_pow 2 x).hasFDerivAt.fderiv, mul_comm]
  rw [hf]
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  ring

/-- The curved parabola $\mathcal{W}^c = \Gamma(x \mapsto x^2) \subseteq \mathbb{R}^2$ is a
$1$-dimensional $C^1$-invariant center submanifold for $v(x, y) = (x^2, -y + x^2 + 2x^3)$. -/
theorem isCkInvariantSubmanifold_parabola_curvedCenter :
    IsCkInvariantSubmanifold 1 Set.univ (graphSet (fun x : ℝ ↦ x ^ 2)) 1
      (fun p : ℝ × ℝ ↦ (p.1 ^ 2, -p.2 + p.1 ^ 2 + 2 * p.1 ^ 3)) :=
  isCkInvariantSubmanifold_top_parabola_curvedCenter.of_le le_rfl (by decide)

/-- At the origin $(0, 0)$, the curved parabolic center manifold $\Gamma(x \mapsto x^2)$ is
tangent to the horizontal axis $\mathbb{R} \times \{0\}$. -/
theorem geomTangentSubspace_parabola_zero :
    geomTangentSubspace (1 : WithTop ℕ∞) (graphSet (fun x : ℝ ↦ x ^ 2)) (0, 0) =
      LinearMap.range (LinearMap.inl ℝ ℝ ℝ) := by
  have hcd : ContDiff ℝ 1 (fun x : ℝ ↦ x ^ 2) := contDiff_id.pow 2
  have h0 : ((0 : ℝ), (0 : ℝ)) = (0, (fun x : ℝ ↦ x ^ 2) 0) := by norm_num
  rw [h0, geomTangentSubspace_graphSet le_rfl hcd 0]
  have hf : fderiv ℝ (fun x : ℝ ↦ x ^ 2) 0 = 0 := by
    ext
    simp [(hasDerivAt_pow 2 (0 : ℝ)).hasFDerivAt.fderiv]
  rw [hf]
  ext ⟨u, v⟩
  simp [eq_comm]

/-- On $\mathbb{R}^2$, the linear saddle $v(x, y) = (-x, y)$ has a hyperbolic singularity at
$(0, 0)$ (with eigenvalues $\mp 1$). -/
theorem isHyperbolicSingularity_linearSaddle :
    IsHyperbolicSingularity (fun p : ℝ × ℝ ↦ (-p.1, p.2)) (0, 0) := by
  let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hA : HasFDerivAt (fun p : ℝ × ℝ ↦ (-p.1, p.2)) A (0, 0) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.neg).prodMk
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  refine ⟨hA.differentiableAt, by simp, ?_⟩
  rw [hA.fderiv]
  intro z hz
  rw [mem_complexifiedSpectrum_iff, spectrum.mem_iff] at hz
  have hAsq : A.toLinearMap.comp A.toLinearMap = LinearMap.id := by
    ext <;> simp [A]
  let T : Module.End ℂ (TensorProduct ℝ ℂ (ℝ × ℝ)) := A.toLinearMap.baseChange ℂ
  have hTsq : T * T = 1 := by
    change (A.toLinearMap.baseChange ℂ).comp (A.toLinearMap.baseChange ℂ) = LinearMap.id
    rw [← LinearMap.baseChange_comp, hAsq, LinearMap.baseChange_id]
  have hcomm := Algebra.commutes z T
  have hprod : (algebraMap ℂ _ z - T) * (algebraMap ℂ _ z + T) = algebraMap ℂ _ (z ^ 2 - 1) := by
    rw [mul_add, sub_mul, sub_mul, hcomm, sub_add_sub_cancel, hTsq, ← map_mul, ← sq,
      map_sub, map_one]
  have hz2 : z ^ 2 - 1 = 0 := by
    by_contra hne
    have hu : IsUnit (algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ (ℝ × ℝ))) (z ^ 2 - 1)) :=
      (Ne.isUnit hne).map _
    rw [← hprod] at hu
    exact hz (isUnit_of_mul_isUnit_left hu)
  rcases mul_eq_zero.mp (by linear_combination hz2 : (z - 1) * (z + 1) = 0) with h1 | h2
  · rw [sub_eq_zero.mp h1]; norm_num
  · rw [add_eq_zero_iff_eq_neg.mp h2]; norm_num

/-- The quadratic profile $F(x) = x^2$ is a Type 1 quasi-transversal slice at $0$. -/
theorem isTypeOneQuasiTransversalAtZero_sq :
    IsTypeOneQuasiTransversalAtZero (fun x : ℝ ↦ x ^ 2) := by
  refine ⟨(contDiff_id.pow 2).contDiffAt, by norm_num, ?_, ?_⟩
  · rw [← iteratedDeriv_one, iteratedDeriv_fun_pow_zero]; norm_num
  · rw [iteratedDeriv_fun_pow_zero]; simp

/-- The quadratic profile $F(x) = x^2$ is not a Type 2 quasi-transversal slice at $0$. -/
theorem not_isTypeTwoQuasiTransversalAtZero_sq :
    ¬ IsTypeTwoQuasiTransversalAtZero (fun x : ℝ ↦ x ^ 2) := by
  intro h
  have h2 := h.2.2.2.1
  rw [iteratedDeriv_fun_pow_zero] at h2
  simp at h2

/-- The cubic profile $F(x) = x^3$ is a Type 2 quasi-transversal slice at $0$. -/
theorem isTypeTwoQuasiTransversalAtZero_cube :
    IsTypeTwoQuasiTransversalAtZero (fun x : ℝ ↦ x ^ 3) := by
  refine ⟨(contDiff_id.pow 3).contDiffAt, by norm_num, ?_, ?_, ?_⟩
  · rw [← iteratedDeriv_one, iteratedDeriv_fun_pow_zero]; norm_num
  · rw [iteratedDeriv_fun_pow_zero]; norm_num
  · rw [iteratedDeriv_fun_pow_zero]; simp [Nat.factorial_ne_zero]

/-- The cubic profile $F(x) = x^3$ is not a Type 1 quasi-transversal slice at $0$. -/
theorem not_isTypeOneQuasiTransversalAtZero_cube :
    ¬ IsTypeOneQuasiTransversalAtZero (fun x : ℝ ↦ x ^ 3) := by
  intro h
  apply h.2.2.2
  rw [iteratedDeriv_fun_pow_zero]
  norm_num

/-- On $\mathbb{R}$, the family $v_c(\mu, x) = x^2 + \mu$ generically unfolds a saddle-node at
$\mu_0 = 0$. -/
theorem unfoldsSaddleNodeGenericallyAt_sq_add :
    UnfoldsSaddleNodeGenericallyAt (⊤ : Submodule ℝ ℝ)
      (fun p : ℝ × ℝ ↦ p.2 ^ 2 + p.1) 0 := by
  refine ⟨((contDiff_snd.pow 2).add contDiff_fst).contDiffAt, ?_, ?_⟩
  · have heq : (fun x : ℝ ↦ x ^ 2 + (0 : ℝ)) = fun x : ℝ ↦ x ^ 2 := by ext x; ring
    rw [heq]
    have hsq := isTypeOneQuasiTransversalAtZero_sq
    exact ⟨by simp [Module.finrank_self], hsq.1, hsq.2.1, hsq.2.2.1, hsq.2.2.2⟩
  · have heq : (fun μ : ℝ ↦ (0 : ℝ) ^ 2 + μ) = fun μ ↦ μ := by ext μ; ring
    rw [heq, deriv_id'']
    exact one_ne_zero

/-- The unperturbed family $v_c(\mu, x) = x^2$ fails to unfold a saddle-node generically at
$\mu_0 = 0$ because $\partial_\mu v_c(0, 0) = 0$. -/
theorem not_unfoldsSaddleNodeGenericallyAt_sq :
    ¬ UnfoldsSaddleNodeGenericallyAt (⊤ : Submodule ℝ ℝ)
      (fun p : ℝ × ℝ ↦ p.2 ^ 2) 0 := by
  intro h
  apply h.2.2
  have heq : (fun _ : ℝ ↦ (0 : ℝ) ^ 2) = fun _ : ℝ ↦ 0 := by ext; norm_num
  rw [heq, deriv_const]

/-- Positive `[Nontrivial]` witness for `Dynamics.IsSaddleNodeAtZero`: the quadratic profile
$v_c(x) = x^2$ on the $1$-dimensional center line $\mathbb{R}$ is a saddle-node at $0$. -/
theorem isSaddleNodeAtZero_sq :
    IsSaddleNodeAtZero (⊤ : Submodule ℝ ℝ) (fun x : ℝ ↦ x ^ 2) := by
  have hsq := isTypeOneQuasiTransversalAtZero_sq
  exact ⟨by simp [Module.finrank_self], hsq.1, hsq.2.1, hsq.2.2.1, hsq.2.2.2⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.IsSaddleNodeAtZero`: the cubic profile
$v_c(x) = x^3$ on $\mathbb{R}$ is not a saddle-node at $0$ because $v_c''(0) = 0$. -/
theorem not_isSaddleNodeAtZero_cube :
    ¬ IsSaddleNodeAtZero (⊤ : Submodule ℝ ℝ) (fun x : ℝ ↦ x ^ 3) := by
  intro h
  apply h.2.2.2.2
  rw [iteratedDeriv_fun_pow_zero]
  norm_num

/-- Positive `[Nontrivial]` witness for `Dynamics.IsInvariantSpectralSubspace`: on $\mathbb{R}^2$,
the horizontal axis $\mathbb{R} \times \{0\}$ is an invariant stable spectral subspace
($\mathrm{Re}(z) < 0$) for the linear saddle $(x, y) \mapsto (-x, y)$. -/
theorem isInvariantSpectralSubspace_linearSaddle_stable :
    IsInvariantSpectralSubspace
      ((-(LinearMap.fst ℝ ℝ ℝ)).prod (LinearMap.snd ℝ ℝ ℝ))
      (LinearMap.range (LinearMap.inl ℝ ℝ ℝ))
      {z : ℂ | z.re < 0} := by
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := (-(LinearMap.fst ℝ ℝ ℝ)).prod (LinearMap.snd ℝ ℝ ℝ)
  let W : Submodule ℝ (ℝ × ℝ) := LinearMap.range (LinearMap.inl ℝ ℝ ℝ)
  have hW : ∀ w ∈ W, L w ∈ W := by
    rintro _ ⟨x, rfl⟩
    exact ⟨-x, by ext <;> simp [L]⟩
  refine ⟨hW, fun z hz ↦ ?_⟩
  have hrest : L.restrict hW = -(LinearMap.id : ↥W →ₗ[ℝ] ↥W) := by
    ext ⟨_, ⟨x, rfl⟩⟩ <;> simp [L]
  rw [hrest, mem_complexifiedSpectrum_iff, spectrum.mem_iff] at hz
  have hbc : (-(LinearMap.id : ↥W →ₗ[ℝ] ↥W)).baseChange ℂ = -1 := by
    change (-(LinearMap.id : ↥W →ₗ[ℝ] ↥W)).baseChange ℂ = -(LinearMap.id : _ →ₗ[ℂ] _)
    rw [LinearMap.baseChange_neg, LinearMap.baseChange_id]
  rw [hbc, sub_neg_eq_add] at hz
  have hz1 : z + 1 = 0 := by
    by_contra hne
    have hu : IsUnit (algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ ↥W)) (z + 1)) :=
      (Ne.isUnit hne).map _
    rw [map_add, map_one] at hu
    exact hz hu
  have hzeq : z = -1 := eq_neg_of_add_eq_zero_left hz1
  rw [hzeq]
  norm_num

/-- Negative `[Nontrivial]` witness for `Dynamics.IsInvariantSpectralSubspace`: on $\mathbb{R}^2$,
the horizontal axis $\mathbb{R} \times \{0\}$ is not an invariant spectral subspace for the
coordinate swap $(x, y) \mapsto (y, x)$. -/
theorem not_isInvariantSpectralSubspace_swap_inl :
    ¬ IsInvariantSpectralSubspace
        ((LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.fst ℝ ℝ ℝ))
        (LinearMap.range (LinearMap.inl ℝ ℝ ℝ))
        Set.univ := by
  rintro ⟨hW, -⟩
  obtain ⟨x, hx⟩ := hW ((1 : ℝ), (0 : ℝ)) ⟨1, rfl⟩
  have h2 : (0 : ℝ) = 1 := congrArg Prod.snd hx
  exact zero_ne_one h2

end Witnesses

end Dynamics
