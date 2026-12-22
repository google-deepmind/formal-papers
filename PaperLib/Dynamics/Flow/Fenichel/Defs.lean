module

public import PaperLib.Dynamics.Flow.CompactOneManifold
public import PaperLib.Dynamics.Flow.InvariantSubmanifold

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Fenichel Critical Manifolds, $C^k$-Diffeomorphisms, and Normal Hyperbolicity

Foundational definitions and infrastructure (under standard Lean axioms) for Fenichel's persistence
theorem on
real normed vector spaces:

1. **Subspace $C^k$-diffeomorphisms (`Dynamics.SubspaceCkDiffeomorph`)**: re-exported from
   `PaperLib.Dynamics.Flow.CompactOneManifold` (defined in `SubmanifoldChart`), with compatibility
   abbreviations `toSubspaceC1Diffeomorph` and `ofSubspaceC1Diffeomorph`, together with
   open-subset restriction `Dynamics.IsCkSubmanifold.inter_open`, affine translation invariance,
   and singleton submanifold charts.
2. **Uniform $C^1$-closeness (`Dynamics.IsC1CloseOn`)**: $\vartheta$-closeness in $C^1(\Lambda)$
   (`0 ≤ θ`, `‖F x - G x‖ ≤ θ`, and `‖fderiv ℝ F x - fderiv ℝ G x‖ ≤ θ` on `Λ`), with symmetry,
   triangle inequality, monotonicity, and `sSup` bridge on nonempty compact sets.
3. **Flow-invariant sets (`Dynamics.IsFlowInvariantSet`)**: existence of complete trajectories
   $\gamma \colon \mathbb{R} \to E$ remaining in $M$ for all time, with singleton equilibrium
   equivalence, tangency reduction to `Dynamics.IsCkInvariantSubmanifold`, and ODE uniqueness
   confinement on compact intervals for $C^1$ vector fields.
4. **Normally hyperbolic equilibrium manifolds (`Dynamics.IsNormallyHyperbolicEquilSet`)**:
   $d$-dimensional $C^1$ submanifolds $M \subseteq E$ of equilibria of $F$ admitting at each
   $x \in M$ a $\mathrm{d}F_x$-invariant complement $N_x$ to $T_x^{(1)} M$ whose complexified
   spectrum avoids $i\mathbb{R}$, together with kernel containment, singleton equivalence with
   `Dynamics.IsHyperbolicSingularity`, quotient-operator characterization via `Submodule.mapQ`,
   and affine-subspace criteria.

## Main declarations

* `Dynamics.SubspaceCkDiffeomorph.toSubspaceC1Diffeomorph`,
  `Dynamics.SubspaceCkDiffeomorph.ofSubspaceC1Diffeomorph`: compatibility abbreviations bridging
  `SubspaceCkDiffeomorph` and `SubspaceC1Diffeomorph` (which is `SubspaceCkDiffeomorph 1`).
* `Dynamics.IsCkSubmanifold.inter_open`, `Dynamics.IsCkSubmanifold.of_subset_isOpen`,
  `Dynamics.IsCkSubmanifold.add_const`, `Dynamics.geomTangentSubspace_add_const`,
  `Dynamics.singletonSubmanifoldChart`, `Dynamics.isCkSubmanifold_singleton`,
  `Dynamics.geomTangentSubspace_singleton`.
* `Dynamics.IsC1CloseOn`, `Dynamics.isC1CloseOn_iff_sSup_of_isCompact`,
  `Dynamics.isC1CloseOn_add_smul_of_isCompact`: uniform $C^1$-closeness, supremum
  characterization on compact sets, and $O(\lvert\varepsilon\rvert)$ linear-perturbation bounds.
* `Dynamics.IsFlowInvariantSet`, `Dynamics.IsLocallyFlowInvariantSet`,
  `Dynamics.isFlowInvariantSet_singleton_iff`,
  `Dynamics.IsFlowInvariantSet.isCkInvariantSubmanifold_of_contDiffOn`,
  `Dynamics.IsLocallyFlowInvariantSet.isCkInvariantSubmanifold_of_contDiffOn`,
  `Dynamics.IsFlowInvariantSet.mem_Icc_of_hasDerivAt`: global and local flow invariance,
  tangency reduction, and uniqueness confinement.
* `Dynamics.IsNormallyHyperbolicEquilSet`, `Dynamics.complexifiedSpectrum_conj`,
  `Dynamics.isNormallyHyperbolicEquilSet_singleton_iff`,
  `Dynamics.exists_isCompl_isInvariantSpectralSubspace_iff_mapQ`,
  `Dynamics.isNormallyHyperbolicEquilSet_iff_mapQ`,
  `Dynamics.isNormallyHyperbolicEquilSet_of_affineSubspace`: normally hyperbolic equilibrium
  submanifolds, quotient-spectrum equivalence, and affine-subspace criteria.

## References

* Justin Eilertsen, Santiago Schnell, *The Quasi-Steady-State Approximations revisited:
  Timescales, small parameters, singularities, and normal forms in enzyme kinetic*,
  arXiv:1911.03445 (2019) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Set Filter Topology Metric

/-! ### Subspace $C^1$/$C^k$ compatibility wrappers and submanifold chart utilities -/

section SubspaceCkDiffeomorphCompat

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace SubspaceCkDiffeomorph

/-- Conversion from `SubspaceCkDiffeomorph k A B` ($1 \le k$) to `SubspaceC1Diffeomorph A B`. -/
abbrev toSubspaceC1Diffeomorph {k : ℕ∞} {A : Set E} {B : Set F}
    (e : SubspaceCkDiffeomorph k A B) (hk : 1 ≤ k) : SubspaceC1Diffeomorph A B :=
  e.ofLe hk

/-- Conversion from `SubspaceC1Diffeomorph A B` to `SubspaceCkDiffeomorph 1 A B`. -/
abbrev ofSubspaceC1Diffeomorph {A : Set E} {B : Set F}
    (e : SubspaceC1Diffeomorph A B) : SubspaceCkDiffeomorph 1 A B :=
  e

lemma toHomeomorph_toSubspaceC1Diffeomorph {k : ℕ∞} {A : Set E} {B : Set F}
    (e : SubspaceCkDiffeomorph k A B) (hk : 1 ≤ k) :
    (e.toSubspaceC1Diffeomorph hk).toHomeomorph = e.toHomeomorph := rfl

lemma toHomeomorph_ofSubspaceC1Diffeomorph {A : Set E} {B : Set F}
    (e : SubspaceC1Diffeomorph A B) :
    (ofSubspaceC1Diffeomorph e).toHomeomorph = e.toHomeomorph := rfl

lemma toSubspaceC1Diffeomorph_apply {k : ℕ∞} {A : Set E} {B : Set F}
    (e : SubspaceCkDiffeomorph k A B) (hk : 1 ≤ k) (x : A) :
    e.toSubspaceC1Diffeomorph hk x = e x := rfl

lemma ofSubspaceC1Diffeomorph_apply {A : Set E} {B : Set F} (e : SubspaceC1Diffeomorph A B)
    (x : A) : ofSubspaceC1Diffeomorph e x = e x := rfl

end SubspaceCkDiffeomorph

end SubspaceCkDiffeomorphCompat

section SubmanifoldUtilities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Intersecting a $d$-dimensional $C^k$ submanifold $N \subseteq M$ with an open subset
$U \subseteq E$ produces a $d$-dimensional $C^k$ submanifold $N \cap U \subseteq M$. -/
theorem IsCkSubmanifold.inter_open {k : ℕ∞} {M N U : Set E} {d : ℕ}
    (hN : IsCkSubmanifold k M N d) (hU : IsOpen U) :
    IsCkSubmanifold k M (N ∩ U) d := by
  refine ⟨hN.1, inter_subset_left.trans hN.2.1, fun x hx ↦ ?_⟩
  obtain ⟨c⟩ := hN.2.2 x hx.1
  let U' : Set E := c.W ∩ U
  let P' : Set (Fin d → ℝ) := c.U ∩ c.φ ⁻¹' U
  have hP'_open : IsOpen P' := c.contDiffOn_φ.continuousOn.isOpen_inter_preimage c.isOpen_U hU
  have h0P' : (0 : Fin d → ℝ) ∈ P' := ⟨c.zero_mem_U, by simpa [c.φ_zero] using hx.2⟩
  refine ⟨{
    U := P'
    W := U'
    φ := c.φ
    ψ := c.ψ
    isOpen_U := hP'_open
    zero_mem_U := h0P'
    isOpen_W := c.isOpen_W.inter hU
    center_mem_W := ⟨c.center_mem_W, hx.2⟩
    W_subset := inter_subset_left.trans c.W_subset
    contDiffOn_φ := c.contDiffOn_φ.mono inter_subset_left
    φ_zero := c.φ_zero
    contDiffOn_ψ := c.contDiffOn_ψ.mono inter_subset_left
    ψ_center := c.ψ_center
    image_φ := by
      ext y
      constructor
      · rintro ⟨u, ⟨huU, huφ⟩, rfl⟩
        have hyNW : c.φ u ∈ N ∩ c.W := c.image_φ ▸ ⟨u, huU, rfl⟩
        exact ⟨⟨hyNW.1, huφ⟩, ⟨hyNW.2, huφ⟩⟩
      · rintro ⟨⟨hyN, hyU⟩, ⟨hyW, _⟩⟩
        have hyim : y ∈ c.φ '' c.U := c.image_φ.symm ▸ ⟨hyN, hyW⟩
        rcases hyim with ⟨u, huU, rfl⟩
        exact ⟨u, ⟨huU, hyU⟩, rfl⟩
    left_inv := fun u hu ↦ c.left_inv u hu.1
    right_inv := fun y hy ↦ c.right_inv y ⟨hy.1.1, hy.2.1⟩ }⟩

/-- Shrinking the ambient open domain of a $d$-dimensional $C^k$ submanifold $N \subseteq M_2
\subseteq M_1$ yields `IsCkSubmanifold k M₂ N d`. -/
theorem IsCkSubmanifold.of_subset_isOpen {k : ℕ∞} {M₁ M₂ N : Set E} {d : ℕ}
    (hN : IsCkSubmanifold k M₁ N d) (hM₂ : IsOpen M₂) (hNM₂ : N ⊆ M₂) :
    IsCkSubmanifold k M₂ N d := by
  have h := hN.inter_open hM₂
  rw [inter_eq_left.mpr hNM₂] at h
  refine ⟨h.1, hNM₂, fun x hx ↦ ?_⟩
  obtain ⟨c⟩ := h.2.2 x hx
  refine ⟨{
    U := c.U
    W := c.W ∩ M₂
    φ := c.φ
    ψ := c.ψ
    isOpen_U := c.isOpen_U
    zero_mem_U := c.zero_mem_U
    isOpen_W := c.isOpen_W.inter hM₂
    center_mem_W := ⟨c.center_mem_W, hNM₂ hx⟩
    W_subset := inter_subset_right
    contDiffOn_φ := c.contDiffOn_φ
    φ_zero := c.φ_zero
    contDiffOn_ψ := c.contDiffOn_ψ.mono inter_subset_left
    ψ_center := c.ψ_center
    image_φ := by
      rw [c.image_φ]
      ext y
      exact ⟨fun ⟨hyN, hyW⟩ ↦ ⟨hyN, hyW, hNM₂ hyN⟩, fun ⟨hyN, hyW, _⟩ ↦ ⟨hyN, hyW⟩⟩
    left_inv := c.left_inv
    right_inv := fun y hy ↦ c.right_inv y ⟨hy.1, hy.2.1⟩ }⟩

/-- Translating a $d$-dimensional $C^k$ submanifold $N \subseteq E$ by a constant vector $v \in E$
yields a $d$-dimensional $C^k$ submanifold of $E$. -/
theorem IsCkSubmanifold.add_const {k : ℕ∞} {N : Set E} {d : ℕ}
    (hN : IsCkSubmanifold k Set.univ N d) (v : E) :
    IsCkSubmanifold k Set.univ ((fun x ↦ v + x) '' N) d := by
  refine ⟨hN.1, subset_univ _, fun z hz ↦ ?_⟩
  rcases hz with ⟨x, hxN, rfl⟩
  obtain ⟨c⟩ := hN.2.2 x hxN
  let W' : Set E := (fun y ↦ v + y) '' c.W
  have hW'_open : IsOpen W' := (Homeomorph.addLeft v).isOpenMap _ c.isOpen_W
  refine ⟨{
    U := c.U
    W := W'
    φ := fun u ↦ v + c.φ u
    ψ := fun y ↦ c.ψ (y - v)
    isOpen_U := c.isOpen_U
    zero_mem_U := c.zero_mem_U
    isOpen_W := hW'_open
    center_mem_W := ⟨x, c.center_mem_W, rfl⟩
    W_subset := subset_univ _
    contDiffOn_φ := contDiffOn_const.add c.contDiffOn_φ
    φ_zero := by simp [c.φ_zero]
    contDiffOn_ψ := by
      refine c.contDiffOn_ψ.comp (contDiff_id.sub contDiff_const).contDiffOn ?_
      rintro z ⟨y, hyW, rfl⟩
      simpa using hyW
    ψ_center := by simp [c.ψ_center]
    image_φ := by
      ext z
      constructor
      · rintro ⟨u, huU, rfl⟩
        have hyNW : c.φ u ∈ N ∩ c.W := c.image_φ ▸ ⟨u, huU, rfl⟩
        exact ⟨⟨c.φ u, hyNW.1, rfl⟩, ⟨c.φ u, hyNW.2, rfl⟩⟩
      · rintro ⟨⟨y₁, hy₁N, rfl⟩, ⟨y₂, hy₂W, hy_eq⟩⟩
        have hy12 : y₁ = y₂ := add_left_cancel hy_eq.symm
        have hy1NW : y₁ ∈ N ∩ c.W := ⟨hy₁N, hy12 ▸ hy₂W⟩
        have hy1_im : y₁ ∈ c.φ '' c.U := c.image_φ.symm ▸ hy1NW
        rcases hy1_im with ⟨u, huU, rfl⟩
        exact ⟨u, huU, rfl⟩
    left_inv := fun u hu ↦ by simp [c.left_inv u hu]
    right_inv := fun z hz ↦ by
      rcases hz with ⟨⟨y₁, hy₁N, rfl⟩, ⟨y₂, hy₂W, hy_eq⟩⟩
      have hy12 : y₁ = y₂ := add_left_cancel hy_eq.symm
      have hy1NW : y₁ ∈ N ∩ c.W := ⟨hy₁N, hy12 ▸ hy₂W⟩
      simp [c.right_inv y₁ hy1NW] }⟩

/-- Constant ambient translation preserves the $C^k$ geometric tangent subspace. -/
theorem geomTangentSubspace_add_const (k : WithTop ℕ∞) (N : Set E) (v x : E) :
    geomTangentSubspace k ((fun y ↦ v + y) '' N) (v + x) = geomTangentSubspace k N x := by
  have hcurve : curveVelocitySet k ((fun y ↦ v + y) '' N) (v + x) = curveVelocitySet k N x := by
    ext w
    simp only [mem_curveVelocitySet_iff]
    constructor
    · rintro ⟨γ, hγcd, hγ0, hγN, hγd⟩
      refine ⟨fun t ↦ γ t - v, hγcd.sub contDiff_const, by simp [hγ0], ?_, ?_⟩
      · refine hγN.mono fun t ht ↦ ?_
        rcases ht with ⟨y, hyN, hy_eq⟩
        simpa [← hy_eq] using hyN
      · simpa using hγd.sub_const v
    · rintro ⟨γ, hγcd, hγ0, hγN, hγd⟩
      refine ⟨fun t ↦ v + γ t, contDiff_const.add hγcd, by simp [hγ0], ?_, ?_⟩
      · exact hγN.mono fun t ht ↦ ⟨γ t, ht, rfl⟩
      · simpa using hγd.const_add v
  rw [geomTangentSubspace_def, geomTangentSubspace_def, hcurve]

/-- Global $0$-dimensional $C^k$ submanifold chart for a singleton $\{p\} \subseteq E$. -/
@[expose] def singletonSubmanifoldChart (k : ℕ∞) (p : E) :
    SubmanifoldChart k Set.univ ({p} : Set E) 0 p where
  U := Set.univ
  W := Set.univ
  φ := fun _ ↦ p
  ψ := fun _ ↦ 0
  isOpen_U := isOpen_univ
  zero_mem_U := mem_univ 0
  isOpen_W := isOpen_univ
  center_mem_W := mem_univ p
  W_subset := Subset.rfl
  contDiffOn_φ := contDiff_const.contDiffOn
  φ_zero := rfl
  contDiffOn_ψ := contDiff_const.contDiffOn
  ψ_center := rfl
  image_φ := by
    ext y
    simp [eq_comm]
  left_inv := fun u _ ↦ Subsingleton.elim 0 u
  right_inv := fun _ hy ↦ hy.1.symm

@[simp] lemma singletonSubmanifoldChart_U (k : ℕ∞) (p : E) :
    (singletonSubmanifoldChart k p).U = Set.univ := rfl

@[simp] lemma singletonSubmanifoldChart_W (k : ℕ∞) (p : E) :
    (singletonSubmanifoldChart k p).W = Set.univ := rfl

/-- Every singleton $\{p\} \subseteq E$ is a $0$-dimensional $C^k$ submanifold of $E$ for
$1 \le k$. -/
theorem isCkSubmanifold_singleton {k : ℕ∞} (hk : 1 ≤ k) (p : E) :
    IsCkSubmanifold k Set.univ ({p} : Set E) 0 :=
  ⟨hk, subset_univ _, fun x hx ↦
    by rw [mem_singleton_iff.mp hx]; exact ⟨singletonSubmanifoldChart k p⟩⟩

/-- The $C^1$ geometric tangent subspace of a singleton $\{p\} \subseteq E$ at $p$ is $\{0\}$. -/
theorem geomTangentSubspace_singleton (p : E) :
    geomTangentSubspace (1 : WithTop ℕ∞) ({p} : Set E) p = ⊥ := by
  have hfin := (singletonSubmanifoldChart (1 : ℕ∞) p).finrank_geomTangentSubspace le_rfl
  have : FiniteDimensional ℝ (geomTangentSubspace (1 : WithTop ℕ∞) ({p} : Set E) p) :=
    (singletonSubmanifoldChart (1 : ℕ∞) p).finiteDimensional_geomTangentSubspace le_rfl
  exact Submodule.finrank_eq_zero.mp hfin

end SubmanifoldUtilities

/-! ### Uniform $C^1$-closeness on a set -/

section IsC1CloseOn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform $\vartheta$-closeness in $C^1(\Lambda)$ between maps $F_1, F_2 \colon E \to F$:
$0 \le \vartheta$ and $\Vert F_1(x) - F_2(x)\Vert \le \vartheta$,
$\Vert \mathrm{d}(F_1)_x - \mathrm{d}(F_2)_x\Vert \le \vartheta$ for all $x \in \Lambda$. -/
@[expose] def IsC1CloseOn (F₁ F₂ : E → F) (Λ : Set E) (θ : ℝ) : Prop :=
  0 ≤ θ ∧ ∀ x ∈ Λ, ‖F₁ x - F₂ x‖ ≤ θ ∧ ‖fderiv ℝ F₁ x - fderiv ℝ F₂ x‖ ≤ θ

/-- Definitional equality for `Dynamics.IsC1CloseOn`. -/
lemma isC1CloseOn_def (F₁ F₂ : E → F) (Λ : Set E) (θ : ℝ) :
    IsC1CloseOn F₁ F₂ Λ θ =
      (0 ≤ θ ∧ ∀ x ∈ Λ, ‖F₁ x - F₂ x‖ ≤ θ ∧ ‖fderiv ℝ F₁ x - fderiv ℝ F₂ x‖ ≤ θ) :=
  rfl

/-- Characterization of `Dynamics.IsC1CloseOn`. -/
@[simp, grind =]
lemma isC1CloseOn_iff {F₁ F₂ : E → F} {Λ : Set E} {θ : ℝ} :
    IsC1CloseOn F₁ F₂ Λ θ ↔
      0 ≤ θ ∧ ∀ x ∈ Λ, ‖F₁ x - F₂ x‖ ≤ θ ∧ ‖fderiv ℝ F₁ x - fderiv ℝ F₂ x‖ ≤ θ :=
  Iff.rfl

theorem IsC1CloseOn.nonneg {F₁ F₂ : E → F} {Λ : Set E} {θ : ℝ} (h : IsC1CloseOn F₁ F₂ Λ θ) :
    0 ≤ θ :=
  h.1

theorem IsC1CloseOn.norm_sub_le {F₁ F₂ : E → F} {Λ : Set E} {θ : ℝ} (h : IsC1CloseOn F₁ F₂ Λ θ)
    {x : E} (hx : x ∈ Λ) : ‖F₁ x - F₂ x‖ ≤ θ :=
  (h.2 x hx).1

theorem IsC1CloseOn.norm_fderiv_sub_le {F₁ F₂ : E → F} {Λ : Set E} {θ : ℝ}
    (h : IsC1CloseOn F₁ F₂ Λ θ) {x : E} (hx : x ∈ Λ) :
    ‖fderiv ℝ F₁ x - fderiv ℝ F₂ x‖ ≤ θ :=
  (h.2 x hx).2

theorem isC1CloseOn_self (F₁ : E → F) (Λ : Set E) {θ : ℝ} (hθ : 0 ≤ θ) :
    IsC1CloseOn F₁ F₁ Λ θ :=
  ⟨hθ, fun _ _ ↦ ⟨by simpa using hθ, by simpa using hθ⟩⟩

theorem IsC1CloseOn.symm {F₁ F₂ : E → F} {Λ : Set E} {θ : ℝ} (h : IsC1CloseOn F₁ F₂ Λ θ) :
    IsC1CloseOn F₂ F₁ Λ θ :=
  ⟨h.1, fun x hx ↦
    ⟨by simpa only [norm_sub_rev] using (h.2 x hx).1,
     by simpa only [norm_sub_rev] using (h.2 x hx).2⟩⟩

theorem IsC1CloseOn.mono_set {F₁ F₂ : E → F} {Λ₁ Λ₂ : Set E} {θ : ℝ}
    (h : IsC1CloseOn F₁ F₂ Λ₂ θ) (hΛ : Λ₁ ⊆ Λ₂) : IsC1CloseOn F₁ F₂ Λ₁ θ :=
  ⟨h.1, fun x hx ↦ h.2 x (hΛ hx)⟩

theorem IsC1CloseOn.mono_radius {F₁ F₂ : E → F} {Λ : Set E} {θ₁ θ₂ : ℝ}
    (h : IsC1CloseOn F₁ F₂ Λ θ₁) (hθ : θ₁ ≤ θ₂) : IsC1CloseOn F₁ F₂ Λ θ₂ :=
  ⟨h.1.trans hθ, fun x hx ↦ ⟨(h.2 x hx).1.trans hθ, (h.2 x hx).2.trans hθ⟩⟩

theorem IsC1CloseOn.add {F₁ F₂ F₃ : E → F} {Λ : Set E} {θ₁ θ₂ : ℝ}
    (h₁ : IsC1CloseOn F₁ F₂ Λ θ₁) (h₂ : IsC1CloseOn F₂ F₃ Λ θ₂) :
    IsC1CloseOn F₁ F₃ Λ (θ₁ + θ₂) := by
  refine ⟨add_nonneg h₁.1 h₂.1, fun x hx ↦ ⟨?_, ?_⟩⟩
  · calc ‖F₁ x - F₃ x‖ ≤ ‖F₁ x - F₂ x‖ + ‖F₂ x - F₃ x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ θ₁ + θ₂ := add_le_add (h₁.norm_sub_le hx) (h₂.norm_sub_le hx)
  · calc ‖fderiv ℝ F₁ x - fderiv ℝ F₃ x‖
        ≤ ‖fderiv ℝ F₁ x - fderiv ℝ F₂ x‖ + ‖fderiv ℝ F₂ x - fderiv ℝ F₃ x‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ θ₁ + θ₂ := add_le_add (h₁.norm_fderiv_sub_le hx) (h₂.norm_fderiv_sub_le hx)

/-- On a nonempty compact subset $\Lambda \subseteq U$ of an open set $U$ where $F_1$ and $F_2$ are
$C^1$, `Dynamics.IsC1CloseOn F₁ F₂ Λ θ` is equivalent to the explicit supremum inequalities
$\sup_{x \in \Lambda} \Vert F_1(x) - F_2(x)\Vert \le \vartheta$ and
$\sup_{x \in \Lambda} \Vert \mathrm{d}(F_1)_x - \mathrm{d}(F_2)_x\Vert \le \vartheta$. -/
theorem isC1CloseOn_iff_sSup_of_isCompact {F₁ F₂ : E → F} {Λ U : Set E} {θ : ℝ}
    (hΛ_ne : Λ.Nonempty) (hΛ_comp : IsCompact Λ) (hU : IsOpen U) (hΛU : Λ ⊆ U)
    (hF₁ : ContDiffOn ℝ 1 F₁ U) (hF₂ : ContDiffOn ℝ 1 F₂ U) :
    IsC1CloseOn F₁ F₂ Λ θ ↔
      sSup ((fun x ↦ ‖F₁ x - F₂ x‖) '' Λ) ≤ θ ∧
        sSup ((fun x ↦ ‖fderiv ℝ F₁ x - fderiv ℝ F₂ x‖) '' Λ) ≤ θ := by
  have hcont0 : ContinuousOn (fun x ↦ ‖F₁ x - F₂ x‖) Λ :=
    ((hF₁.continuousOn.sub hF₂.continuousOn).mono hΛU).norm
  have hcont1 : ContinuousOn (fun x ↦ ‖fderiv ℝ F₁ x - fderiv ℝ F₂ x‖) Λ := by
    have hFd : ContinuousOn (fderiv ℝ F₁) U := hF₁.continuousOn_fderiv_of_isOpen hU le_rfl
    have hGd : ContinuousOn (fderiv ℝ F₂) U := hF₂.continuousOn_fderiv_of_isOpen hU le_rfl
    exact ((hFd.sub hGd).mono hΛU).norm
  have hbd0 : BddAbove ((fun x ↦ ‖F₁ x - F₂ x‖) '' Λ) :=
    (hΛ_comp.image_of_continuousOn hcont0).bddAbove
  have hbd1 : BddAbove ((fun x ↦ ‖fderiv ℝ F₁ x - fderiv ℝ F₂ x‖) '' Λ) :=
    (hΛ_comp.image_of_continuousOn hcont1).bddAbove
  rcases hΛ_ne with ⟨x₀, hx₀⟩
  constructor
  · intro h
    refine ⟨csSup_le (⟨_, mem_image_of_mem _ hx₀⟩) ?_, csSup_le (⟨_, mem_image_of_mem _ hx₀⟩) ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact h.norm_sub_le hx
    · rintro _ ⟨x, hx, rfl⟩
      exact h.norm_fderiv_sub_le hx
  · rintro ⟨h0, h1⟩
    have h0x₀ : 0 ≤ θ :=
      (norm_nonneg _).trans ((le_csSup hbd0 (mem_image_of_mem _ hx₀)).trans h0)
    refine ⟨h0x₀, fun x hx ↦ ⟨?_, ?_⟩⟩
    · exact (le_csSup hbd0 (mem_image_of_mem _ hx)).trans h0
    · exact (le_csSup hbd1 (mem_image_of_mem _ hx)).trans h1

/-- Linear perturbations $F_0 + \varepsilon G$ of $C^1$ maps on an open set $U$ containing a
compact set $\Lambda$ are uniformly $O(\lvert\varepsilon\rvert)$-close in $C^1(\Lambda)$. -/
theorem isC1CloseOn_add_smul_of_isCompact {F₀ G : E → F} {Λ U : Set E}
    (hΛ : IsCompact Λ) (hU : IsOpen U) (hΛU : Λ ⊆ U)
    (hF₀ : ContDiffOn ℝ 1 F₀ U) (hG : ContDiffOn ℝ 1 G U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, IsC1CloseOn F₀ (fun x ↦ F₀ x + ε • G x) Λ (C * |ε|) := by
  have hcont0 : ContinuousOn (fun x ↦ ‖G x‖) Λ := (hG.continuousOn.mono hΛU).norm
  have hcont1 : ContinuousOn (fun x ↦ ‖fderiv ℝ G x‖) Λ :=
    ((hG.continuousOn_fderiv_of_isOpen hU le_rfl).mono hΛU).norm
  obtain ⟨R₀, hR₀⟩ := (hΛ.image_of_continuousOn hcont0).isBounded.subset_closedBall 0
  obtain ⟨R₁, hR₁⟩ := (hΛ.image_of_continuousOn hcont1).isBounded.subset_closedBall 0
  let C : ℝ := max (max R₀ R₁) 0
  have hC : 0 ≤ C := le_max_right _ _
  refine ⟨C, hC, fun ε ↦ ⟨mul_nonneg hC (abs_nonneg ε), fun x hx ↦ ?_⟩⟩
  have hxU : x ∈ U := hΛU hx
  have hdF₀ : DifferentiableAt ℝ F₀ x :=
    (hF₀.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
  have hdG : DifferentiableAt ℝ G x :=
    (hG.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
  have hG_le : ‖G x‖ ≤ C := by
    have hm : dist ‖G x‖ 0 ≤ R₀ := hR₀ (mem_image_of_mem _ hx)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hm
    exact hm.trans ((le_max_left R₀ R₁).trans (le_max_left _ _))
  have hdG_le : ‖fderiv ℝ G x‖ ≤ C := by
    have hm : dist ‖fderiv ℝ G x‖ 0 ≤ R₁ := hR₁ (mem_image_of_mem _ hx)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hm
    exact hm.trans ((le_max_right R₀ R₁).trans (le_max_left _ _))
  have hfderiv : fderiv ℝ (fun y ↦ F₀ y + ε • G y) x = fderiv ℝ F₀ x + ε • fderiv ℝ G x := by
    have hsm : HasFDerivAt (fun y ↦ ε • G y) (ε • fderiv ℝ G x) x :=
      hdG.hasFDerivAt.const_smul ε
    exact (hdF₀.hasFDerivAt.add hsm).fderiv
  refine ⟨?_, ?_⟩
  · calc ‖F₀ x - (F₀ x + ε • G x)‖ = ‖-(ε • G x)‖ := by rw [sub_add_cancel_left]
      _ = |ε| * ‖G x‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
      _ ≤ |ε| * C := mul_le_mul_of_nonneg_left hG_le (abs_nonneg ε)
      _ = C * |ε| := mul_comm _ _
  · calc ‖fderiv ℝ F₀ x - fderiv ℝ (fun y ↦ F₀ y + ε • G y) x‖
        = ‖-(ε • fderiv ℝ G x)‖ := by rw [hfderiv, sub_add_cancel_left]
      _ = |ε| * ‖fderiv ℝ G x‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
      _ ≤ |ε| * C := mul_le_mul_of_nonneg_left hdG_le (abs_nonneg ε)
      _ = C * |ε| := mul_comm _ _

end IsC1CloseOn

/-! ### Flow-invariant sets, tangency, and uniqueness confinement -/

section IsFlowInvariantSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predicate that $M \subseteq E$ is flow-invariant under an autonomous vector field
$F \colon E \to E$: every initial point $x_0 \in M$ admits a global integral curve
$\gamma \colon \mathbb{R} \to E$ with $\gamma(0) = x_0$, $\gamma'(t) = F(\gamma(t))$, and
$\gamma(t) \in M$ for all $t \in \mathbb{R}$. -/
@[expose] def IsFlowInvariantSet (F : E → E) (M : Set E) : Prop :=
  ∀ x₀ ∈ M, ∃ γ : ℝ → E, γ 0 = x₀ ∧ (∀ t : ℝ, HasDerivAt γ (F (γ t)) t) ∧ ∀ t : ℝ, γ t ∈ M

/-- Definitional equality for `Dynamics.IsFlowInvariantSet`. -/
lemma isFlowInvariantSet_def (F : E → E) (M : Set E) :
    IsFlowInvariantSet F M =
      ∀ x₀ ∈ M, ∃ γ : ℝ → E, γ 0 = x₀ ∧ (∀ t : ℝ, HasDerivAt γ (F (γ t)) t) ∧ ∀ t : ℝ, γ t ∈ M :=
  rfl

/-- Characterization of `Dynamics.IsFlowInvariantSet`. -/
@[simp, grind =]
lemma isFlowInvariantSet_iff {F : E → E} {M : Set E} :
    IsFlowInvariantSet F M ↔
      ∀ x₀ ∈ M, ∃ γ : ℝ → E, γ 0 = x₀ ∧ (∀ t : ℝ, HasDerivAt γ (F (γ t)) t) ∧ ∀ t : ℝ, γ t ∈ M :=
  Iff.rfl

/-- A singleton $\{p\} \subseteq E$ is flow-invariant under $F$ if and only if $F(p) = 0$. -/
theorem isFlowInvariantSet_singleton_iff (F : E → E) (p : E) :
    IsFlowInvariantSet F ({p} : Set E) ↔ F p = 0 := by
  constructor
  · intro h
    obtain ⟨γ, h0, hderiv, hmem⟩ := h p (mem_singleton p)
    have hconst : γ = fun _ ↦ p := funext fun t ↦ mem_singleton_iff.mp (hmem t)
    have hd0 : HasDerivAt γ 0 0 := hconst ▸ hasDerivAt_const 0 p
    have hdF : HasDerivAt γ (F p) 0 := h0 ▸ hderiv 0
    exact hdF.unique hd0
  · intro hp x₀ hx₀
    rcases mem_singleton_iff.mp hx₀ with rfl
    exact ⟨fun _ ↦ x₀, rfl, fun t ↦ by simpa [hp] using hasDerivAt_const t x₀, fun _ ↦ rfl⟩

/-- Any $d$-dimensional $C^k$ submanifold $M \subseteq U$ ($1 \le k$, $U$ open) that is
flow-invariant under a $C^1$ vector field $F$ on $U$ is infinitesimally $C^k$-invariant in the
sense of `Dynamics.IsCkInvariantSubmanifold`. -/
theorem IsFlowInvariantSet.isCkInvariantSubmanifold_of_contDiffOn {F : E → E} {U M : Set E}
    {k : ℕ∞} {d : ℕ} (hinv : IsFlowInvariantSet F M) (hMU : M ⊆ U)
    (hF : ContDiffOn ℝ 1 F U) (hsub : IsCkSubmanifold k U M d) :
    IsCkInvariantSubmanifold k U M d F := by
  refine ⟨hsub, fun x₀ hx₀ ↦ subset_geomTangentSubspace _ _ _ ?_⟩
  obtain ⟨γ, h0, hderiv, hmem⟩ := hinv x₀ hx₀
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt
  have hFγ_cont : Continuous (fun t ↦ F (γ t)) :=
    hF.continuousOn.comp_continuous hγ_cont fun t ↦ hMU (hmem t)
  have hγ_deriv_eq : deriv γ = fun t ↦ F (γ t) := funext fun t ↦ (hderiv t).deriv
  have hγ_cd : ContDiff ℝ (1 : WithTop ℕ∞) γ :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hderiv t).differentiableAt, hγ_deriv_eq ▸ hFγ_cont⟩
  exact ⟨γ, hγ_cd, h0, Eventually.of_forall hmem, h0 ▸ hderiv 0⟩

/-- Predicate that $M \subseteq E$ is locally flow-invariant under an autonomous vector field
$F \colon E \to E$: every initial point $x_0 \in M$ admits a local integral curve
$\gamma \colon \mathbb{R} \to E$ on some open interval $(-\delta, \delta)$ ($\delta > 0$) with
$\gamma(0) = x_0$, $\gamma'(t) = F(\gamma(t))$, and $\gamma(t) \in M$ for all
$t \in (-\delta, \delta)$. -/
@[expose] def IsLocallyFlowInvariantSet (F : E → E) (M : Set E) : Prop :=
  ∀ x₀ ∈ M, ∃ δ > (0 : ℝ), ∃ γ : ℝ → E,
    γ 0 = x₀ ∧ ∀ t ∈ Ioo (-δ) δ, HasDerivAt γ (F (γ t)) t ∧ γ t ∈ M

/-- Definitional equality for `Dynamics.IsLocallyFlowInvariantSet`. -/
lemma isLocallyFlowInvariantSet_def (F : E → E) (M : Set E) :
    IsLocallyFlowInvariantSet F M =
      ∀ x₀ ∈ M, ∃ δ > (0 : ℝ), ∃ γ : ℝ → E,
        γ 0 = x₀ ∧ ∀ t ∈ Ioo (-δ) δ, HasDerivAt γ (F (γ t)) t ∧ γ t ∈ M :=
  rfl

/-- Characterization of `Dynamics.IsLocallyFlowInvariantSet`. -/
@[simp, grind =]
lemma isLocallyFlowInvariantSet_iff {F : E → E} {M : Set E} :
    IsLocallyFlowInvariantSet F M ↔
      ∀ x₀ ∈ M, ∃ δ > (0 : ℝ), ∃ γ : ℝ → E,
        γ 0 = x₀ ∧ ∀ t ∈ Ioo (-δ) δ, HasDerivAt γ (F (γ t)) t ∧ γ t ∈ M :=
  Iff.rfl

/-- Every globally flow-invariant set is locally flow-invariant. -/
theorem IsFlowInvariantSet.isLocallyFlowInvariantSet {F : E → E} {M : Set E}
    (h : IsFlowInvariantSet F M) : IsLocallyFlowInvariantSet F M := fun x₀ hx₀ ↦
  let ⟨γ, h0, hd, hm⟩ := h x₀ hx₀
  ⟨1, zero_lt_one, γ, h0, fun t _ ↦ ⟨hd t, hm t⟩⟩

/-- A singleton $\{p\} \subseteq E$ is locally flow-invariant under $F$ iff $F(p) = 0$. -/
theorem isLocallyFlowInvariantSet_singleton_iff (F : E → E) (p : E) :
    IsLocallyFlowInvariantSet F ({p} : Set E) ↔ F p = 0 := by
  constructor
  · intro h
    obtain ⟨δ, hδ, γ, h0, hmem⟩ := h p (mem_singleton p)
    have hev : γ =ᶠ[𝓝 0] fun _ ↦ p :=
      Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ) fun t ht ↦
        mem_singleton_iff.mp (hmem t ht).2
    have hd0 : HasDerivAt γ 0 0 := (hasDerivAt_const 0 p).congr_of_eventuallyEq hev
    have hdF : HasDerivAt γ (F p) 0 := h0 ▸ (hmem 0 ⟨neg_lt_zero.mpr hδ, hδ⟩).1
    exact hdF.unique hd0
  · intro hp
    exact ((isFlowInvariantSet_singleton_iff F p).mpr hp).isLocallyFlowInvariantSet

/-- Any $d$-dimensional $C^k$ submanifold $M \subseteq U$ ($1 \le k$, $U$ open) that is locally
flow-invariant under a $C^1$ vector field $F$ on $U$ is infinitesimally $C^k$-invariant in the
sense of `Dynamics.IsCkInvariantSubmanifold`. -/
theorem IsLocallyFlowInvariantSet.isCkInvariantSubmanifold_of_contDiffOn {F : E → E}
    {U M : Set E} {k : ℕ∞} {d : ℕ} (hinv : IsLocallyFlowInvariantSet F M) (hMU : M ⊆ U)
    (hF : ContDiffOn ℝ 1 F U) (hsub : IsCkSubmanifold k U M d) :
    IsCkInvariantSubmanifold k U M d F := by
  refine ⟨hsub, fun x₀ hx₀ ↦ subset_geomTangentSubspace _ _ _ ?_⟩
  obtain ⟨δ, hδ, γ, h0, hmem⟩ := hinv x₀ hx₀
  let R : ℝ := 1 / δ
  have hR : 0 < R := one_div_pos.mpr hδ
  let σ : ℝ → ℝ := fun t ↦ t / (1 + R ^ 2 * t ^ 2)
  have hden_pos : ∀ t : ℝ, 0 < 1 + R ^ 2 * t ^ 2 := fun t ↦ by positivity
  have hσ_cd : ContDiff ℝ (1 : WithTop ℕ∞) σ :=
    ContDiff.div contDiff_id (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2)))
      fun t ↦ (hden_pos t).ne'
  have hσ_bound : ∀ t : ℝ, σ t ∈ Ioo (-δ) δ := fun t ↦ by
    have h2Rt : 2 * R * |t| ≤ 1 + R ^ 2 * t ^ 2 := by
      have hsq : 0 ≤ (1 - R * |t|) ^ 2 := sq_nonneg _
      have hsq2 : (R * |t|) ^ 2 = R ^ 2 * t ^ 2 := by rw [mul_pow, sq_abs]
      linarith
    have hst_le : |σ t| ≤ 1 / (2 * R) := by
      dsimp [σ]
      rw [abs_div, abs_of_pos (hden_pos t), div_le_div_iff₀ (hden_pos t) (by positivity)]
      linarith
    have hhalf : 1 / (2 * R) < δ := by
      have heq : 1 / (2 * R) = δ / 2 := by
        dsimp [R]
        field_simp [hδ.ne']
      linarith
    exact abs_lt.mp (lt_of_le_of_lt hst_le hhalf)
  have hσ0 : σ 0 = 0 := by simp [σ]
  have hσ_deriv0 : HasDerivAt σ 1 0 := by
    have hden_d : HasDerivAt (fun t : ℝ ↦ 1 + R ^ 2 * (t * t)) 0 0 := by
      have hmul : HasDerivAt (fun t : ℝ ↦ t * t) (1 * 0 + 0 * 1) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))
      convert (hmul.const_mul (R ^ 2)).const_add (1 : ℝ) using 1
      ring
    convert (hasDerivAt_id (0 : ℝ)).div hden_d (by norm_num) using 1
    · ext t; simp [σ, sq]
    · norm_num
  let γt : ℝ → E := γ ∘ σ
  have hγt_deriv : ∀ t : ℝ, HasDerivAt γt (deriv σ t • F (γt t)) t := fun t ↦ by
    have hσ_d : HasDerivAt σ (deriv σ t) t :=
      (hσ_cd.differentiable one_ne_zero t).hasDerivAt
    have hγ_d : HasDerivAt γ (F (γ (σ t))) (σ t) := (hmem (σ t) (hσ_bound t)).1
    simpa [γt, Function.comp_def] using hγ_d.scomp t hσ_d
  have hγt_cont : Continuous γt :=
    continuous_iff_continuousAt.mpr fun t ↦ (hγt_deriv t).continuousAt
  have hFγt_cont : Continuous (fun t ↦ F (γt t)) :=
    hF.continuousOn.comp_continuous hγt_cont fun t ↦ hMU (hmem (σ t) (hσ_bound t)).2
  have hσd_cont : Continuous (deriv σ) :=
    hσ_cd.continuous_deriv le_rfl
  have hγt_deriv_eq : deriv γt = fun t ↦ deriv σ t • F (γt t) :=
    funext fun t ↦ (hγt_deriv t).deriv
  have hγt_cd : ContDiff ℝ (1 : WithTop ℕ∞) γt :=
    contDiff_one_iff_deriv.mpr
      ⟨fun t ↦ (hγt_deriv t).differentiableAt, hγt_deriv_eq ▸ hσd_cont.smul hFγt_cont⟩
  have hγt0 : γt 0 = x₀ := by simp [γt, hσ0, h0]
  have hγt_mem : ∀ t : ℝ, γt t ∈ M := fun t ↦ (hmem (σ t) (hσ_bound t)).2
  have hγt_d0 : HasDerivAt γt (F x₀) 0 := by
    have h : HasDerivAt γ (F x₀) (σ 0) := by
      simpa [hσ0, h0] using (hmem 0 ⟨neg_lt_zero.mpr hδ, hδ⟩).1
    simpa [γt] using h.scomp 0 hσ_deriv0
  exact ⟨γt, hγt_cd, hγt0, Eventually.of_forall hγt_mem, hγt_d0⟩

private lemma locallyLipschitzOn_of_contDiffOn_isOpen {F : E → E} {U : Set E}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) : LocallyLipschitzOn U F := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨K, t, ht, hlip⟩ :=
    ((hF.mono hball).locallyLipschitzOn (convex_ball x r)) (Metric.mem_ball_self hr)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds x hr)] at ht
  exact ⟨K, t, nhdsWithin_le_nhds ht, hlip⟩

/-- **Uniqueness confinement on `[a, b]`**: if $M \subseteq U$ ($U$ open) is flow-invariant under a
$C^1$ vector field $F$ on $U$, then every continuous curve $y \colon [a, b] \to U$ solving
$y'(t) = F(y(t))$ on $(a, b)$ with $y(t_0) \in M$ at some $t_0 \in (a, b)$ remains in $M$ for all
$t \in [a, b]$. -/
theorem IsFlowInvariantSet.mem_Icc_of_hasDerivAt {F : E → E} {U M : Set E} {a b t₀ : ℝ}
    {y : ℝ → E} (hinv : IsFlowInvariantSet F M) (hU : IsOpen U) (hMU : M ⊆ U)
    (hF : ContDiffOn ℝ 1 F U) (ht₀ : t₀ ∈ Ioo a b) (hy_cont : ContinuousOn y (Icc a b))
    (hy_memU : ∀ t ∈ Icc a b, y t ∈ U) (hy_deriv : ∀ t ∈ Ioo a b, HasDerivAt y (F (y t)) t)
    (hy₀ : y t₀ ∈ M) :
    ∀ t ∈ Icc a b, y t ∈ M := by
  obtain ⟨γ, hγ0, hγ_deriv, hγ_mem⟩ := hinv (y t₀) hy₀
  let γs : ℝ → E := fun t ↦ γ (t - t₀)
  have hγs_cont : Continuous γs :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hγ_deriv s).continuousAt).comp
      (continuous_id.sub continuous_const)
  have hγs_deriv : ∀ t : ℝ, HasDerivAt γs (F (γs t)) t := fun t ↦ by
    have ht : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    simpa [γs, Function.comp_def] using (hγ_deriv (t - t₀)).scomp t ht
  let K : Set E := (y '' Icc a b) ∪ (γs '' Icc a b)
  have hK_comp : IsCompact K :=
    (isCompact_Icc.image_of_continuousOn hy_cont).union (isCompact_Icc.image hγs_cont)
  have hK_sub : K ⊆ U := by
    rintro z (⟨t, ht, rfl⟩ | ⟨t, _, rfl⟩)
    · exact hy_memU t ht
    · exact hMU (hγ_mem (t - t₀))
  obtain ⟨L, hL⟩ :=
    ((locallyLipschitzOn_of_contDiffOn_isOpen hU hF).mono hK_sub).exists_lipschitzOnWith_of_compact
      hK_comp
  have heq : EqOn y γs (Icc a b) :=
    ODE_solution_unique_of_mem_Icc (v := fun _ z ↦ F z) (s := fun _ ↦ K) (a := a) (b := b)
      (fun _ _ ↦ hL) ht₀ hy_cont hy_deriv (fun t ht ↦ Or.inl ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
      hγs_cont.continuousOn (fun t _ ↦ hγs_deriv t)
      (fun t ht ↦ Or.inr ⟨t, Ioo_subset_Icc_self ht, rfl⟩) (by simp [γs, hγ0])
  intro t ht
  rw [heq ht]
  exact hγ_mem (t - t₀)

/-- **Forward uniqueness confinement on `[a, ∞)`**: if $M \subseteq U$ ($U$ open) is
flow-invariant under a $C^1$ vector field $F$ on $U$, then any forward solution $y$ on $[a, \infty)$
with $y(t) \in U$ and $y(a) \in M$ remains in $M$ for all $t \ge a$. -/
theorem IsFlowInvariantSet.mem_Ici_of_hasDerivAt {F : E → E} {U M : Set E} {a : ℝ} {y : ℝ → E}
    (hinv : IsFlowInvariantSet F M) (hU : IsOpen U) (hMU : M ⊆ U)
    (hF : ContDiffOn ℝ 1 F U) (hy_cont : ContinuousOn y (Ici a))
    (hy_memU : ∀ t ≥ a, y t ∈ U) (hy_deriv : ∀ t ≥ a, HasDerivAt y (F (y t)) t)
    (hy₀ : y a ∈ M) :
    ∀ t ≥ a, y t ∈ M := by
  intro b hb
  obtain ⟨γ, hγ0, hγ_deriv, hγ_mem⟩ := hinv (y a) hy₀
  let γs : ℝ → E := fun t ↦ γ (t - a)
  have hγs_cont : Continuous γs :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hγ_deriv s).continuousAt).comp
      (continuous_id.sub continuous_const)
  have hγs_deriv : ∀ t : ℝ, HasDerivAt γs (F (γs t)) t := fun t ↦ by
    have ht : HasDerivAt (fun s : ℝ ↦ s - a) 1 t := (hasDerivAt_id t).sub_const a
    simpa [γs, Function.comp_def] using (hγ_deriv (t - a)).scomp t ht
  let K : Set E := (y '' Icc a b) ∪ (γs '' Icc a b)
  have hK_comp : IsCompact K :=
    (isCompact_Icc.image_of_continuousOn (hy_cont.mono Icc_subset_Ici_self)).union
      (isCompact_Icc.image hγs_cont)
  have hK_sub : K ⊆ U := by
    rintro z (⟨t, ht, rfl⟩ | ⟨t, _, rfl⟩)
    · exact hy_memU t ht.1
    · exact hMU (hγ_mem (t - a))
  obtain ⟨L, hL⟩ :=
    ((locallyLipschitzOn_of_contDiffOn_isOpen hU hF).mono hK_sub).exists_lipschitzOnWith_of_compact
      hK_comp
  have heq : EqOn y γs (Icc a b) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ z ↦ F z) (s := fun _ ↦ K) (a := a) (b := b)
      (fun _ _ ↦ hL) (hy_cont.mono Icc_subset_Ici_self)
      (fun t ht ↦ (hy_deriv t ht.1).hasDerivWithinAt)
      (fun t ht ↦ Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)
      hγs_cont.continuousOn (fun t _ ↦ (hγs_deriv t).hasDerivWithinAt)
      (fun t ht ↦ Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) (by simp [γs, hγ0])
  rw [heq ⟨hb, le_rfl⟩]
  exact hγ_mem (b - a)

end IsFlowInvariantSet

/-! ### Normally hyperbolic equilibrium submanifolds -/

section NormallyHyperbolicEquilSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Conjugation of an $\mathbb{R}$-linear endomorphism preserves its complexified spectrum. -/
theorem complexifiedSpectrum_conj {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] (e : W₁ ≃ₗ[ℝ] W₂) (L : W₁ →ₗ[ℝ] W₁) :
    complexifiedSpectrum (e.conj L) = complexifiedSpectrum L := by
  let eC : TensorProduct ℝ ℂ W₁ ≃ₗ[ℂ] TensorProduct ℝ ℂ W₂ := LinearEquiv.baseChange ℝ ℂ W₁ W₂ e
  have hbase : (e.conj L).baseChange ℂ = eC.conjAlgEquiv ℂ (L.baseChange ℂ) := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c x =>
      simp [eC, LinearEquiv.conjAlgEquiv_apply, LinearMap.baseChange_tmul, LinearEquiv.conj_apply]
    | add x y hx hy => simp [hx, hy]
  ext z
  simp only [mem_complexifiedSpectrum_iff, hbase, AlgEquiv.spectrum_eq]

/-- A subset $M \subseteq E$ is a $d$-dimensional **normally hyperbolic equilibrium submanifold**
for a vector field $F \colon E \to E$ if $M$ is a $d$-dimensional $C^1$ submanifold of $E$, every
$x \in M$ is a differentiable equilibrium ($F(x) = 0$), and at every $x \in M$ the tangent space
$T_x^{(1)} M$ admits a $\mathrm{d}F_x$-invariant complement $N_x \le E$ on which the complexified
spectrum $\sigma_{\mathbb{C}}((\mathrm{d}F_x|_{N_x})_{\mathbb{C}})$ is disjoint from
$i\mathbb{R}$. -/
@[expose] def IsNormallyHyperbolicEquilSet (F : E → E) (M : Set E) (d : ℕ) : Prop :=
  IsCkSubmanifold 1 Set.univ M d ∧
    (∀ x ∈ M, F x = 0 ∧ DifferentiableAt ℝ F x) ∧
    ∀ x ∈ M,
      ∃ N : Submodule ℝ E,
        IsCompl (geomTangentSubspace (1 : WithTop ℕ∞) M x) N ∧
        IsInvariantSpectralSubspace (fderiv ℝ F x).toLinearMap N {z : ℂ | z.re ≠ 0}

/-- Definitional equality for `Dynamics.IsNormallyHyperbolicEquilSet`. -/
lemma isNormallyHyperbolicEquilSet_def (F : E → E) (M : Set E) (d : ℕ) :
    IsNormallyHyperbolicEquilSet F M d =
      (IsCkSubmanifold 1 Set.univ M d ∧
        (∀ x ∈ M, F x = 0 ∧ DifferentiableAt ℝ F x) ∧
        ∀ x ∈ M,
          ∃ N : Submodule ℝ E,
            IsCompl (geomTangentSubspace (1 : WithTop ℕ∞) M x) N ∧
            IsInvariantSpectralSubspace (fderiv ℝ F x).toLinearMap N {z : ℂ | z.re ≠ 0}) :=
  rfl

/-- Characterization of `Dynamics.IsNormallyHyperbolicEquilSet`. -/
@[simp, grind =]
lemma isNormallyHyperbolicEquilSet_iff {F : E → E} {M : Set E} {d : ℕ} :
    IsNormallyHyperbolicEquilSet F M d ↔
      IsCkSubmanifold 1 Set.univ M d ∧
        (∀ x ∈ M, F x = 0 ∧ DifferentiableAt ℝ F x) ∧
        ∀ x ∈ M,
          ∃ N : Submodule ℝ E,
            IsCompl (geomTangentSubspace (1 : WithTop ℕ∞) M x) N ∧
            IsInvariantSpectralSubspace (fderiv ℝ F x).toLinearMap N {z : ℂ | z.re ≠ 0} :=
  Iff.rfl

/-- Whenever $F \equiv 0$ on $M$ and $F$ is differentiable at $x \in M$, the tangent subspace
$T_x^{(1)} M$ lies inside $\ker(\mathrm{d}F_x)$ (and in particular is $\mathrm{d}F_x$-invariant). -/
theorem geomTangentSubspace_le_ker_of_eq_zero {F : E → E} {M : Set E} {x : E}
    (hF0 : ∀ y ∈ M, F y = 0) (hx_diff : DifferentiableAt ℝ F x) :
    geomTangentSubspace (1 : WithTop ℕ∞) M x ≤ LinearMap.ker (fderiv ℝ F x).toLinearMap := by
  rw [geomTangentSubspace_def, Submodule.span_le]
  rintro w ⟨γ, -, hγ0, hγM, hγd⟩
  have hx' : HasFDerivAt F (fderiv ℝ F x) (γ 0) := hγ0.symm ▸ hx_diff.hasFDerivAt
  have hcomp : HasDerivAt (fun t ↦ F (γ t)) ((fderiv ℝ F x) w) 0 := by
    simpa only [Function.comp_def] using hx'.comp_hasDerivAt 0 hγd
  have hev : (fun t ↦ F (γ t)) =ᶠ[𝓝 0] fun _ ↦ (0 : E) :=
    hγM.mono fun _ ht ↦ hF0 _ ht
  have hzero : HasDerivAt (fun t ↦ F (γ t)) 0 0 :=
    (hasDerivAt_const 0 (0 : E)).congr_of_eventuallyEq hev
  exact hcomp.unique hzero

/-- Restricting a normally hyperbolic equilibrium submanifold $M$ to an open intersection $M \cap U$
preserves normal hyperbolicity. -/
theorem IsNormallyHyperbolicEquilSet.inter_open {F : E → E} {M U : Set E} {d : ℕ}
    (hM : IsNormallyHyperbolicEquilSet F M d) (hU : IsOpen U) :
    IsNormallyHyperbolicEquilSet F (M ∩ U) d := by
  refine ⟨hM.1.inter_open hU, fun x hx ↦ hM.2.1 x hx.1, fun x hx ↦ ?_⟩
  rw [geomTangentSubspace_inter_mem_nhds _ M (hU.mem_nhds hx.2)]
  exact hM.2.2 x hx.1

/-- For a singleton $\{p\} \subseteq E$, $0$-dimensional normal hyperbolicity is equivalent to $p$
being a hyperbolic singularity (`Dynamics.IsHyperbolicSingularity`). -/
theorem isNormallyHyperbolicEquilSet_singleton_iff (F : E → E) (p : E) :
    IsNormallyHyperbolicEquilSet F ({p} : Set E) 0 ↔ IsHyperbolicSingularity F p := by
  rw [isNormallyHyperbolicEquilSet_iff, isHyperbolicSingularity_iff]
  constructor
  · rintro ⟨_, hF, hN⟩
    obtain ⟨hp0, hp_diff⟩ := hF p rfl
    obtain ⟨N, hc, hinv, hspec⟩ := hN p rfl
    rw [geomTangentSubspace_singleton] at hc
    have hN_top : N = ⊤ := eq_top_of_isCompl_bot hc.symm
    refine ⟨hp_diff, hp0, ?_⟩
    let L := (fderiv ℝ F p).toLinearMap
    have htop_inv : ∀ w ∈ (⊤ : Submodule ℝ E), L w ∈ (⊤ : Submodule ℝ E) := fun _ _ ↦ trivial
    have hspec_top : ∀ z ∈ complexifiedSpectrum (L.restrict htop_inv), z.re ≠ 0 := by
      let e : ↥N ≃ₗ[ℝ] ↥(⊤ : Submodule ℝ E) := LinearEquiv.ofEq N ⊤ hN_top
      have hconj : e.conj (L.restrict hinv) = L.restrict htop_inv := by
        ext ⟨w, hw⟩; rfl
      intro z hz
      rw [← hconj, complexifiedSpectrum_conj] at hz
      exact hspec z hz
    have hconj_top : (Submodule.topEquiv (R := ℝ) (M := E)).conj (L.restrict htop_inv) = L := by
      ext w; rfl
    intro z hz
    change z ∈ complexifiedSpectrum L at hz
    rw [← hconj_top, complexifiedSpectrum_conj] at hz
    exact hspec_top z hz
  · rintro ⟨hp_diff, hp0, hspec⟩
    refine ⟨isCkSubmanifold_singleton le_rfl p, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rcases mem_singleton_iff.mp hx with rfl
      exact ⟨hp0, hp_diff⟩
    · rcases mem_singleton_iff.mp hx with rfl
      rw [geomTangentSubspace_singleton]
      let L := (fderiv ℝ F x).toLinearMap
      have htop_inv : ∀ w ∈ (⊤ : Submodule ℝ E), L w ∈ (⊤ : Submodule ℝ E) := fun _ _ ↦ trivial
      have hconj_top : (Submodule.topEquiv (R := ℝ) (M := E)).conj (L.restrict htop_inv) = L := by
        ext w; rfl
      refine ⟨⊤, isCompl_bot_top, htop_inv, fun z hz ↦ ?_⟩
      change z ∈ complexifiedSpectrum (L.restrict htop_inv) at hz
      rw [← complexifiedSpectrum_conj Submodule.topEquiv, hconj_top] at hz
      exact hspec z hz

section QuotientCriterion

variable [FiniteDimensional ℝ E]

/-- On a finite-dimensional real space $E$, an $\mathbb{R}$-linear endomorphism $L$ vanishing on
$T \le E$ admits an $L$-invariant complement $N$ with $\sigma_{\mathbb{C}}((L|_N)_{\mathbb{C}})
\subseteq P$ (for any $P \subseteq \mathbb{C}$ with $0 \notin P$) if and only if the induced
quotient operator $\bar{L} \colon E/T \to E/T$ has complexified spectrum contained in $P$. -/
theorem exists_isCompl_isInvariantSpectralSubspace_iff_mapQ
    (L : E →ₗ[ℝ] E) {T : Submodule ℝ E} (hT_ker : T ≤ LinearMap.ker L)
    {P : Set ℂ} (h0P : (0 : ℂ) ∉ P) :
    (∃ N : Submodule ℝ E, IsCompl T N ∧ IsInvariantSpectralSubspace L N P) ↔
      ∀ z ∈ complexifiedSpectrum
        (T.mapQ T L (fun _ hw ↦ by
          rw [Submodule.mem_comap, LinearMap.mem_ker.mp (hT_ker hw)]
          exact T.zero_mem)), z ∈ P := by
  have hT_inv : T ≤ T.comap L := fun _ hw ↦ by
    rw [Submodule.mem_comap, LinearMap.mem_ker.mp (hT_ker hw)]
    exact T.zero_mem
  let Lbar := T.mapQ T L hT_inv
  constructor
  · rintro ⟨N, hc, hN_inv, hspec⟩ z hz
    let e : (E ⧸ T) ≃ₗ[ℝ] ↥N := T.quotientEquivOfIsCompl N hc
    have hconj : e.conj Lbar = L.restrict hN_inv := by
      apply LinearMap.ext
      rintro ⟨w, hw⟩
      have hsymm : e.symm ⟨w, hw⟩ = T.mkQ w := by simp [e]
      have hmap : Lbar (T.mkQ w) = T.mkQ (L w) := rfl
      have heval : e (T.mkQ (L w)) = ⟨L w, hN_inv w hw⟩ :=
        T.quotientEquivOfIsCompl_apply_mk_right hc ⟨L w, hN_inv w hw⟩
      rw [LinearEquiv.conj_apply_apply, hsymm, hmap, heval]
      rfl
    rw [← hconj, complexifiedSpectrum_conj] at hspec
    exact hspec z hz
  · intro hspec
    have h0_not : (0 : ℂ) ∉ complexifiedSpectrum Lbar := fun h0 ↦ h0P (hspec 0 h0)
    have hker : LinearMap.ker Lbar = ⊥ := by
      rw [eq_bot_iff]
      intro q hq
      by_contra hq0
      exact h0_not (zero_mem_complexifiedSpectrum_of_ker_ne_bot hq0 (LinearMap.mem_ker.mp hq))
    have hinj : Function.Injective Lbar := LinearMap.ker_eq_bot.mp hker
    have hsurj : Function.Surjective Lbar := LinearMap.injective_iff_surjective.mp hinj
    let N : Submodule ℝ E := LinearMap.range L
    have hN_inv : ∀ w ∈ N, L w ∈ N := fun _ ⟨u, hu⟩ ↦ ⟨L u, congr_arg L hu⟩
    have hc : IsCompl T N := by
      constructor
      · rw [Submodule.disjoint_def]
        rintro w hwT ⟨u, rfl⟩
        have hq : Lbar (T.mkQ u) = 0 := by
          change T.mkQ (L u) = 0
          exact (Submodule.Quotient.mk_eq_zero T).mpr hwT
        have hu0 : T.mkQ u = 0 := hinj (hq.trans Lbar.map_zero.symm)
        have huT : u ∈ T := (Submodule.Quotient.mk_eq_zero T).mp hu0
        exact LinearMap.mem_ker.mp (hT_ker huT)
      · rw [codisjoint_iff, eq_top_iff]
        intro x _
        obtain ⟨q, hq⟩ := hsurj (T.mkQ x)
        obtain ⟨u, rfl⟩ := T.mkQ_surjective q
        have hxLu : x - L u ∈ T := by
          rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
          change T.mkQ x - Lbar (T.mkQ u) = 0
          rw [hq, sub_self]
        have heq : x = (x - L u) + L u := by abel
        rw [heq]
        exact Submodule.add_mem_sup hxLu ⟨u, rfl⟩
    refine ⟨N, hc, hN_inv, fun z hz ↦ ?_⟩
    let e : (E ⧸ T) ≃ₗ[ℝ] ↥N := T.quotientEquivOfIsCompl N hc
    have hconj : e.conj Lbar = L.restrict hN_inv := by
      apply LinearMap.ext
      rintro ⟨w, hw⟩
      have hsymm : e.symm ⟨w, hw⟩ = T.mkQ w := by simp [e]
      have hmap : Lbar (T.mkQ w) = T.mkQ (L w) := rfl
      have heval : e (T.mkQ (L w)) = ⟨L w, hN_inv w hw⟩ :=
        T.quotientEquivOfIsCompl_apply_mk_right hc ⟨L w, hN_inv w hw⟩
      rw [LinearEquiv.conj_apply_apply, hsymm, hmap, heval]
      rfl
    rw [← hconj, complexifiedSpectrum_conj] at hz
    exact hspec z hz

/-- Quotient-operator characterization of normal hyperbolicity on finite-dimensional real normed
spaces $E$: normal hyperbolicity of an equilibrium submanifold $M$ holds if and only if at every
$x \in M$, the induced endomorphism on $E / T_x^{(1)} M$ has no purely imaginary eigenvalues. -/
theorem isNormallyHyperbolicEquilSet_iff_mapQ {F : E → E} {M : Set E} {d : ℕ} :
    IsNormallyHyperbolicEquilSet F M d ↔
      IsCkSubmanifold 1 Set.univ M d ∧
        (∀ x ∈ M, F x = 0 ∧ DifferentiableAt ℝ F x) ∧
        ∀ x ∈ M, ∀ hT : geomTangentSubspace (1 : WithTop ℕ∞) M x ≤
          (geomTangentSubspace (1 : WithTop ℕ∞) M x).comap (fderiv ℝ F x).toLinearMap,
          ∀ z ∈ complexifiedSpectrum
            ((geomTangentSubspace (1 : WithTop ℕ∞) M x).mapQ
              (geomTangentSubspace (1 : WithTop ℕ∞) M x) (fderiv ℝ F x).toLinearMap hT),
            z.re ≠ 0 := by
  rw [isNormallyHyperbolicEquilSet_iff]
  constructor
  · rintro ⟨hsub, hF0, hnh⟩
    refine ⟨hsub, hF0, fun x hx hT z hz ↦ ?_⟩
    have hker := geomTangentSubspace_le_ker_of_eq_zero (fun y hy ↦ (hF0 y hy).1) (hF0 x hx).2
    exact (exists_isCompl_isInvariantSpectralSubspace_iff_mapQ
      (fderiv ℝ F x).toLinearMap hker (by simp)).mp (hnh x hx) z hz
  · rintro ⟨hsub, hF0, hmapQ⟩
    refine ⟨hsub, hF0, fun x hx ↦ ?_⟩
    have hker := geomTangentSubspace_le_ker_of_eq_zero (fun y hy ↦ (hF0 y hy).1) (hF0 x hx).2
    have hT : geomTangentSubspace (1 : WithTop ℕ∞) M x ≤
        (geomTangentSubspace (1 : WithTop ℕ∞) M x).comap (fderiv ℝ F x).toLinearMap :=
      fun _ hw ↦ by
        rw [Submodule.mem_comap, LinearMap.mem_ker.mp (hker hw)]
        exact Submodule.zero_mem _
    exact (exists_isCompl_isInvariantSpectralSubspace_iff_mapQ
      (fderiv ℝ F x).toLinearMap hker (by simp)).mpr (hmapQ x hx hT)

end QuotientCriterion

/-- Criterion for normal hyperbolicity on an open subset $M = (v_0 + S) \cap U$ of an affine
subspace $v_0 + S \subseteq E$ ($U$ open, $S \le E$ closed/finite-dimensional). -/
theorem isNormallyHyperbolicEquilSet_of_affineSubspace [FiniteDimensional ℝ E]
    {F : E → E} {v₀ : E} {S : Submodule ℝ E} {U : Set E}
    (hU : IsOpen U) (hF0 : ∀ x ∈ ((fun y ↦ v₀ + y) '' (S : Set E)) ∩ U,
      F x = 0 ∧ DifferentiableAt ℝ F x)
    (hnh : ∀ x ∈ ((fun y ↦ v₀ + y) '' (S : Set E)) ∩ U,
      ∃ N : Submodule ℝ E, IsCompl S N ∧
        IsInvariantSpectralSubspace (fderiv ℝ F x).toLinearMap N {z : ℂ | z.re ≠ 0}) :
    IsNormallyHyperbolicEquilSet F (((fun y ↦ v₀ + y) '' (S : Set E)) ∩ U)
      (Module.finrank ℝ S) := by
  refine ⟨((isCkSubmanifold_submodule le_rfl S).add_const v₀).inter_open hU, hF0, fun x hx ↦ ?_⟩
  rcases hx with ⟨⟨y, hyS, rfl⟩, hxU⟩
  rw [geomTangentSubspace_inter_mem_nhds _ _ (hU.mem_nhds hxU),
    geomTangentSubspace_add_const, geomTangentSubspace_submodule S hyS]
  exact hnh (v₀ + y) ⟨⟨y, hyS, rfl⟩, hxU⟩

end NormallyHyperbolicEquilSet

end Dynamics
