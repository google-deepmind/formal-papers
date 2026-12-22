module

public import PaperLib.Dynamics.Flow.Fenichel.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Analysis.ODE.CompactExit
import PaperLib.Dynamics.Flow.Fenichel.PersistenceProof
import PaperLib.Dynamics.Flow.Fenichel.Witnesses
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Fenichel's Critical-Manifold Persistence Theorem

Full formalization (under standard Lean axioms) of Fenichel's local critical-manifold persistence
theorem on compact subsets (including manifolds with boundary) inside a normally hyperbolic
critical equilibrium manifold (Fenichel 1979; Kuehn 2015, Ch. 3), together with its boundaryless,
global, linear-perturbation, and family deductions and companion witnesses:

1. **$C^1$-proximity to the identity (`Dynamics.SubspaceCkDiffeomorph.IsC1CloseToId`)**:
   a subspace $C^k$-diffeomorphism $\Phi \colon A \to B$ admitting an ambient $C^k$ extension
   $f \colon E \to E$ on an open neighborhood of $A$ that is $\varepsilon$-close to $\mathrm{id}_E$
   in $C^1(A)$, implying pointwise displacement $\mathrm{dist}(\Phi(x), x) \le \varepsilon$ and
   Hausdorff bound $\mathrm{hausdorffDist}(A, B) \le \varepsilon$.
2. **Local persistence with uniform $C^1$-proximity
   (`Dynamics.fenichel_criticalManifold_localPersistence`)**: theorem producing for
   every $\varepsilon > 0$ a $C^1(\Lambda)$ perturbation threshold $\vartheta > 0$ and a
   $d$-dimensional $C^r$ locally flow-invariant submanifold $M' \subseteq \mathrm{int}(\Lambda)$
   contained in the $\varepsilon$-neighborhood of $K$, together with $K' \subseteq M'$ and a
   subspace $C^r$-diffeomorphism $\Phi \colon K \to K'$ satisfying `Φ.IsC1CloseToId ε`.
3. **Compact boundaryless persistence (`Dynamics.fenichel_criticalManifold_persistence`)**:
   deduced from `Dynamics.fenichel_criticalManifold_localPersistence` with $M_0 = K = M$ via the
   $C^1$ inverse function theorem (showing $K'$ is relatively open in $M'$) and compact-trap ODE
   extension to global integral curves on $\mathbb{R}$.
4. **Global $C^r$ vector fields, infinitesimal tangency, linear perturbations, and $C^1$-convergent
   families**: standard specializations deduced from local and boundaryless persistence.
5. **Standard-Lean-axiom companion base case, $d = 1$ with-boundary sharpness, and non-degenerate
   joint witness**:
   - `Dynamics.fenichel_localPersistence_zeroDim_close`: unconditional $d = 0$ proof of the exact
     tightened local persistence conclusion with `IsC1CloseToId`.
   - `Dynamics.not_fenichel_localPersistence_without_normalHyperbolicity_dim1`: sharpness of normal
     hyperbolicity at $d = 1$ with boundary $K = [-1, 1] \times \{0\}$ for $F(x, y) = (0, y^2)$.
   - Private compiled non-degenerate $d = 1$ with-boundary planar fast-slow joint witness.

## Main declarations

* `Dynamics.SubspaceCkDiffeomorph.IsC1CloseToId`: uniform $C^1$-closeness of a subspace
  $C^k$-diffeomorphism to the identity inclusion, with `.dist_le` and `.hausdorffDist_le`.
* `Dynamics.fenichel_criticalManifold_localPersistence`: Fenichel local persistence theorem for
  compact
  subsets (including manifolds with boundary) inside a normally hyperbolic equilibrium manifold.
* `Dynamics.fenichel_criticalManifold_persistence`: compact boundaryless Fenichel persistence
  corollary deduced from local persistence.
* `Dynamics.fenichel_criticalManifold_persistence_global`,
  `Dynamics.fenichel_criticalManifold_localPersistence_global`: global $C^r$ vector-field
  corollaries.
* `Dynamics.fenichel_criticalManifold_persistence_invariantSubmanifold`,
  `Dynamics.fenichel_criticalManifold_localPersistence_invariantSubmanifold`:
  submanifold-invariance corollaries.
* `Dynamics.fenichel_criticalManifold_persistence_linearPerturb`,
  `Dynamics.fenichel_criticalManifold_localPersistence_linearPerturb`: $F_0 + \varepsilon G$
  family corollaries.
* `Dynamics.fenichel_criticalManifold_persistence_family`,
  `Dynamics.fenichel_criticalManifold_localPersistence_family`: general $C^1(\Lambda)$-convergent
  family corollaries.
* `Dynamics.fenichel_localPersistence_zeroDim_close`,
  `Dynamics.not_fenichel_localPersistence_without_normalHyperbolicity_dim1`:
  standard-Lean-axiom base-case and $d = 1$ with-boundary sharpness theorems.

## References

* N. Fenichel, *Geometric singular perturbation theory for ordinary differential equations*,
  J. Differential Equations **31** (1979), 53–98, Theorem 9.1.
* C. Kuehn, *Multiple Time Scale Dynamics*, Applied Mathematical Sciences **191**,
  Springer, 2015, Chapter 3, Theorem 3.1.4.
* Justin Eilertsen, Santiago Schnell, *The Quasi-Steady-State Approximations revisited:
  Timescales, small parameters, singularities, and normal forms in enzyme kinetic*,
  arXiv:1911.03445 (2019) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Set Filter Topology Metric

/-! ### Uniform $C^1$-Closeness of Subspace Diffeomorphisms to the Identity -/

section IsC1CloseToId

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subspace $C^k$-diffeomorphism $\Phi \colon A \to B$ between subsets of $E$ is
**$\varepsilon$-close to the identity in $C^1(A)$** if it admits a $C^k$ ambient extension
$f \colon E \to E$ on an open neighborhood $U \supseteq A$ that is $\varepsilon$-close to
$\mathrm{id}_E$ in $C^1(A)$ (`Dynamics.IsC1CloseOn id f A ε`). -/
@[expose] def SubspaceCkDiffeomorph.IsC1CloseToId {k : ℕ∞} {A B : Set E}
    (Φ : SubspaceCkDiffeomorph k A B) (ε : ℝ) : Prop :=
  ∃ U : Set E, IsOpen U ∧ A ⊆ U ∧
    ∃ f : E → E, ContDiffOn ℝ k f U ∧
      (∀ x (hx : x ∈ A), f x = (Φ ⟨x, hx⟩ : E)) ∧
      IsC1CloseOn id f A ε

/-- Characterization of `Dynamics.SubspaceCkDiffeomorph.IsC1CloseToId`. -/
lemma SubspaceCkDiffeomorph.isC1CloseToId_iff {k : ℕ∞} {A B : Set E}
    {Φ : SubspaceCkDiffeomorph k A B} {ε : ℝ} :
    Φ.IsC1CloseToId ε ↔
      ∃ U : Set E, IsOpen U ∧ A ⊆ U ∧
        ∃ f : E → E, ContDiffOn ℝ k f U ∧
          (∀ x (hx : x ∈ A), f x = (Φ ⟨x, hx⟩ : E)) ∧
          IsC1CloseOn id f A ε :=
  Iff.rfl

/-- Any radius $\varepsilon$ witnessing `IsC1CloseToId` is nonnegative. -/
theorem SubspaceCkDiffeomorph.IsC1CloseToId.nonneg {k : ℕ∞} {A B : Set E}
    {Φ : SubspaceCkDiffeomorph k A B} {ε : ℝ} (h : Φ.IsC1CloseToId ε) :
    0 ≤ ε := by
  obtain ⟨_, _, _, _, _, _, hcl⟩ := h
  exact hcl.nonneg

/-- Uniform pointwise displacement bound from `IsC1CloseToId`: $\mathrm{dist}(\Phi(x), x) \le
\varepsilon$ for every $x \in A$. -/
theorem SubspaceCkDiffeomorph.IsC1CloseToId.dist_le {k : ℕ∞} {A B : Set E}
    {Φ : SubspaceCkDiffeomorph k A B} {ε : ℝ} (h : Φ.IsC1CloseToId ε) (x : A) :
    dist (Φ x : E) x.val ≤ ε := by
  obtain ⟨_, _, _, f, _, hfe, hcl⟩ := h
  rw [dist_comm, dist_eq_norm, ← hfe x.val x.property]
  exact hcl.norm_sub_le x.property

/-- Hausdorff distance bound from `IsC1CloseToId`:
$\mathrm{hausdorffDist}(A, B) \le \varepsilon$. -/
theorem SubspaceCkDiffeomorph.IsC1CloseToId.hausdorffDist_le {k : ℕ∞} {A B : Set E}
    {Φ : SubspaceCkDiffeomorph k A B} {ε : ℝ} (h : Φ.IsC1CloseToId ε) :
    Metric.hausdorffDist A B ≤ ε := by
  refine Metric.hausdorffDist_le_of_mem_dist h.nonneg (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · refine ⟨(Φ ⟨x, hx⟩ : E), (Φ ⟨x, hx⟩).property, ?_⟩
    rw [dist_comm]
    exact h.dist_le ⟨x, hx⟩
  · refine ⟨(Φ.symm ⟨y, hy⟩ : E), (Φ.symm ⟨y, hy⟩).property, ?_⟩
    have hval : (Φ (Φ.symm ⟨y, hy⟩) : E) = y :=
      congrArg Subtype.val (Φ.apply_symm_apply ⟨y, hy⟩)
    calc
      dist y (Φ.symm ⟨y, hy⟩ : E)
          = dist (Φ (Φ.symm ⟨y, hy⟩) : E) (Φ.symm ⟨y, hy⟩ : E) := by rw [hval]
      _ ≤ ε := h.dist_le (Φ.symm ⟨y, hy⟩)

/-- Monotonicity of `IsC1CloseToId` in the radius $\varepsilon$. -/
theorem SubspaceCkDiffeomorph.IsC1CloseToId.mono {k : ℕ∞} {A B : Set E}
    {Φ : SubspaceCkDiffeomorph k A B} {ε₁ ε₂ : ℝ} (h : Φ.IsC1CloseToId ε₁) (hle : ε₁ ≤ ε₂) :
    Φ.IsC1CloseToId ε₂ := by
  obtain ⟨U, hU, hAU, f, hf, hfe, hcl⟩ := h
  exact ⟨U, hU, hAU, f, hf, hfe, hcl.mono_radius hle⟩

/-- Lowering smoothness order preserves `IsC1CloseToId`. -/
theorem SubspaceCkDiffeomorph.IsC1CloseToId.ofLe {k' k : ℕ∞} {A B : Set E}
    {Φ : SubspaceCkDiffeomorph k A B} {ε : ℝ} (h : Φ.IsC1CloseToId ε) (hk : k' ≤ k) :
    (Φ.ofLe hk).IsC1CloseToId ε := by
  obtain ⟨U, hU, hAU, f, hf, hfe, hcl⟩ := h
  exact ⟨U, hU, hAU, f, hf.of_le (by exact_mod_cast hk), hfe, hcl⟩

/-- The identity subspace diffeomorphism is $\varepsilon$-close to the identity for every
$\varepsilon \ge 0$. -/
theorem SubspaceCkDiffeomorph.isC1CloseToId_refl (k : ℕ∞) (A : Set E) {ε : ℝ} (hε : 0 ≤ ε) :
    (SubspaceCkDiffeomorph.refl k A).IsC1CloseToId ε :=
  ⟨Set.univ, isOpen_univ, subset_univ _, id, contDiffOn_id, fun _ _ ↦ rfl,
    isC1CloseOn_self id A hε⟩

end IsC1CloseToId

/-! ### Fenichel Critical-Manifold Persistence Theorem -/

section FenichelPersistence

/-- **Fenichel Local Critical-Manifold Persistence Theorem (with Boundary)** (Fenichel 1979,
*J. Differential Equations* 31, Thm. 9.1; Kuehn 2015, *Multiple Time Scale Dynamics*, Ch. 3,
Thm. 3.1.4): let $F \in C^r(\Omega)$ ($1 \le r < \infty$) on an open domain $\Omega \subseteq E$,
let $M_0 \subseteq E$ be a $d$-dimensional $C^r$ normally hyperbolic equilibrium submanifold
for $F$, and let $K \subseteq M_0 \cap \mathrm{int}(\Lambda)$ be a compact subset (for example a
compact critical manifold with boundary) inside a compact neighborhood $\Lambda \subseteq \Omega$.
Then for every $\varepsilon > 0$ there exists $\vartheta > 0$ such that every $F' \in C^r(\Omega)$
that is $\vartheta$-close to $F$ in $C^1(\Lambda)$ admits a $d$-dimensional $C^r$ locally
flow-invariant submanifold $M' \subseteq \mathrm{int}(\Lambda)$
(`Dynamics.IsLocallyFlowInvariantSet`) lying inside the closed $\varepsilon$-neighborhood of $K$,
together with a subset $K' \subseteq M'$ and a subspace $C^r$-diffeomorphism
$\Phi \colon K \to K'$ (`Dynamics.SubspaceCkDiffeomorph`) that is $\varepsilon$-close to the
identity in $C^1(K)$ (`Dynamics.SubspaceCkDiffeomorph.IsC1CloseToId`; in particular
$\mathrm{dist}(\Phi(x), x) \le \varepsilon$ for all $x \in K$ and
$\mathrm{hausdorffDist}(K, K') \le \varepsilon$). -/
theorem fenichel_criticalManifold_localPersistence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {M₀ K Ω Λ : Set E} {d r : ℕ}
    (hr : 1 ≤ r) (hΩ_open : IsOpen Ω) (hΛ_comp : IsCompact Λ) (hΛ_sub : Λ ⊆ Ω)
    (hF_smooth : ContDiffOn ℝ r F Ω)
    (hM₀_sub : IsCkSubmanifold r Set.univ M₀ d)
    (hM₀_nh : IsNormallyHyperbolicEquilSet F M₀ d)
    (hK_sub : K ⊆ M₀) (hK_comp : IsCompact K) (hK_int : K ⊆ interior Λ) :
    ∀ ε > (0 : ℝ), ∃ θ > (0 : ℝ), ∀ F' : E → E,
      ContDiffOn ℝ r F' Ω → IsC1CloseOn F F' Λ θ →
      ∃ M' K' : Set E, ∃ Φ : SubspaceCkDiffeomorph r K K',
        K' ⊆ M' ∧
        M' ⊆ interior Λ ∧
        IsCkSubmanifold r Set.univ M' d ∧
        IsLocallyFlowInvariantSet F' M' ∧
        (∀ y ∈ M', ∃ x ∈ K, dist y x ≤ ε) ∧
        Φ.IsC1CloseToId ε :=
  PaperLib.Dynamics.fenichel_criticalManifold_localPersistence_proof
    hr hΩ_open hΛ_comp hΛ_sub hF_smooth hM₀_sub hM₀_nh hK_sub hK_comp hK_int

private lemma exists_isOpen_inter_eq_of_subspaceCkDiffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M M' K' : Set E} {d : ℕ}
    (hM : IsCkSubmanifold 1 Set.univ M d)
    (hM' : IsCkSubmanifold 1 Set.univ M' d)
    (hKM' : K' ⊆ M')
    (e : SubspaceCkDiffeomorph 1 M K') :
    ∃ U : Set E, IsOpen U ∧ M' ∩ U = K' := by
  classical
  have hloc : ∀ y₀ ∈ K', ∃ W₀ : Set E, IsOpen W₀ ∧ y₀ ∈ W₀ ∧ M' ∩ W₀ ⊆ K' := by
    intro y₀ hy₀
    let x₀_sub : M := e.toHomeomorph.symm ⟨y₀, hy₀⟩
    let x₀ : E := x₀_sub.val
    have hx₀ : x₀ ∈ M := x₀_sub.property
    have he_x₀ : (e.toHomeomorph x₀_sub : E) = y₀ :=
      congrArg Subtype.val (e.toHomeomorph.apply_symm_apply ⟨y₀, hy₀⟩)
    obtain ⟨c⟩ := hM.2.2 x₀ hx₀
    obtain ⟨c'⟩ := hM'.2.2 y₀ (hKM' hy₀)
    obtain ⟨Uf, hUf_open, hx₀_Uf, f, hf_cd, hf_eq⟩ := e.fwd_ext x₀ hx₀
    obtain ⟨Vg, hVg_open, hy₀_Vg, g, hg_cd, hg_eq⟩ := e.inv_ext y₀ hy₀
    let D := Fin d → ℝ
    let h : D → D := fun u ↦ c'.ψ (f (c.φ u))
    let k : D → D := fun v ↦ c.ψ (g (c'.φ v))
    have hfx₀ : f (c.φ 0) = y₀ := by
      rw [c.φ_zero, hf_eq x₀ hx₀ hx₀_Uf]
      exact he_x₀
    have hgy₀ : g (c'.φ 0) = x₀ := by
      rw [c'.φ_zero]
      exact hg_eq y₀ hy₀ hy₀_Vg
    have hcφ_at : ContDiffAt ℝ (1 : WithTop ℕ∞) c.φ 0 :=
      c.contDiffOn_φ.contDiffAt (c.isOpen_U.mem_nhds c.zero_mem_U)
    have hf_at : ContDiffAt ℝ (1 : WithTop ℕ∞) f (c.φ 0) :=
      hf_cd.contDiffAt (hUf_open.mem_nhds (by simpa [c.φ_zero] using hx₀_Uf))
    have hc'ψ_at : ContDiffAt ℝ (1 : WithTop ℕ∞) c'.ψ (f (c.φ 0)) :=
      c'.contDiffOn_ψ.contDiffAt (c'.isOpen_W.mem_nhds (by simpa [hfx₀] using c'.center_mem_W))
    have hh_cd : ContDiffAt ℝ (1 : WithTop ℕ∞) h 0 := hc'ψ_at.comp 0 (hf_at.comp 0 hcφ_at)
    have hh0 : h 0 = 0 := by simp [h, hfx₀, c'.ψ_center]
    have hc'φ_at : ContDiffAt ℝ (1 : WithTop ℕ∞) c'.φ 0 :=
      c'.contDiffOn_φ.contDiffAt (c'.isOpen_U.mem_nhds c'.zero_mem_U)
    have hg_at : ContDiffAt ℝ (1 : WithTop ℕ∞) g (c'.φ 0) :=
      hg_cd.contDiffAt (hVg_open.mem_nhds (by simpa [c'.φ_zero] using hy₀_Vg))
    have hcψ_at : ContDiffAt ℝ (1 : WithTop ℕ∞) c.ψ (g (c'.φ 0)) :=
      c.contDiffOn_ψ.contDiffAt (c.isOpen_W.mem_nhds (by simpa [hgy₀] using c.center_mem_W))
    have hk_cd : ContDiffAt ℝ (1 : WithTop ℕ∞) k 0 := hcψ_at.comp 0 (hg_at.comp 0 hc'φ_at)
    let Uh₁ : Set D := c.U ∩ c.φ ⁻¹' (c.W ∩ Uf)
    have hUh₁_open : IsOpen Uh₁ :=
      c.contDiffOn_φ.continuousOn.isOpen_inter_preimage c.isOpen_U (c.isOpen_W.inter hUf_open)
    have h0_Uh₁ : 0 ∈ Uh₁ :=
      ⟨c.zero_mem_U, by simpa [c.φ_zero] using ⟨c.center_mem_W, hx₀_Uf⟩⟩
    let Uh : Set D := Uh₁ ∩ (f ∘ c.φ) ⁻¹' (c'.W ∩ Vg)
    have hfφ_cont : ContinuousOn (f ∘ c.φ) Uh₁ :=
      hf_cd.continuousOn.comp (c.contDiffOn_φ.continuousOn.mono inter_subset_left)
        fun _ hu ↦ hu.2.2
    have hUh_open : IsOpen Uh :=
      hfφ_cont.isOpen_inter_preimage hUh₁_open (c'.isOpen_W.inter hVg_open)
    have h0_Uh : 0 ∈ Uh :=
      ⟨h0_Uh₁, by simpa [Function.comp_def, hfx₀] using ⟨c'.center_mem_W, hy₀_Vg⟩⟩
    have hUh_props : ∀ u ∈ Uh, c'.φ (h u) = f (c.φ u) ∧ f (c.φ u) ∈ K' ∧ k (h u) = u := by
      intro u hu
      have huU : u ∈ c.U := hu.1.1
      have huUf : c.φ u ∈ Uf := hu.1.2.2
      have huW' : f (c.φ u) ∈ c'.W := hu.2.1
      have huVg : f (c.φ u) ∈ Vg := hu.2.2
      have h_im : c.φ u ∈ M ∩ c.W := c.image_φ ▸ ⟨u, huU, rfl⟩
      have hM_u : c.φ u ∈ M := h_im.1
      have hf_val : f (c.φ u) = (e.toHomeomorph ⟨c.φ u, hM_u⟩ : E) :=
        hf_eq (c.φ u) hM_u huUf
      have hf_K' : f (c.φ u) ∈ K' := hf_val ▸ (e.toHomeomorph ⟨c.φ u, hM_u⟩).property
      have hc'φ_eq : c'.φ (h u) = f (c.φ u) :=
        c'.right_inv (f (c.φ u)) ⟨hKM' hf_K', huW'⟩
      have hg_val : g (f (c.φ u)) = c.φ u := by
        rw [hg_eq (f (c.φ u)) hf_K' huVg]
        have hsub : (⟨f (c.φ u), hf_K'⟩ : K') = e.toHomeomorph ⟨c.φ u, hM_u⟩ :=
          Subtype.ext hf_val
        rw [hsub, e.toHomeomorph.symm_apply_apply]
      refine ⟨hc'φ_eq, hf_K', ?_⟩
      change c.ψ (g (c'.φ (h u))) = u
      rw [hc'φ_eq, hg_val, c.left_inv u huU]
    have hev_id : k ∘ h =ᶠ[𝓝 (0 : D)] id :=
      Filter.eventually_of_mem (hUh_open.mem_nhds h0_Uh) fun u hu ↦ (hUh_props u hu).2.2
    have hh_diff : DifferentiableAt ℝ h 0 := hh_cd.differentiableAt one_ne_zero
    have hk_diff : DifferentiableAt ℝ k (h 0) := by
      simpa [hh0] using hk_cd.differentiableAt one_ne_zero
    have hcomp_fd : HasFDerivAt (k ∘ h) ((fderiv ℝ k (h 0)).comp (fderiv ℝ h 0)) 0 :=
      hk_diff.hasFDerivAt.comp 0 hh_diff.hasFDerivAt
    have hfd_comp : (fderiv ℝ k (h 0)).comp (fderiv ℝ h 0) = ContinuousLinearMap.id ℝ D :=
      hcomp_fd.unique ((hasFDerivAt_id (0 : D)).congr_of_eventuallyEq hev_id)
    have hinj : Function.Injective (fderiv ℝ h 0).toLinearMap := fun u v huv ↦ by
      have h1 := congrArg (fderiv ℝ k (h 0)) huv
      have h2 := DFunLike.congr_fun hfd_comp u
      have h3 := DFunLike.congr_fun hfd_comp v
      simpa using h2.symm.trans (h1.trans h3)
    have hsurj : Function.Surjective (fderiv ℝ h 0).toLinearMap :=
      LinearMap.injective_iff_surjective.mp hinj
    let A : D ≃L[ℝ] D :=
      (LinearEquiv.ofBijective (fderiv ℝ h 0).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
    have hA_coe : (A : D →L[ℝ] D) = fderiv ℝ h 0 := ContinuousLinearMap.ext fun _ ↦ rfl
    have hh_fderiv : HasFDerivAt h (A : D →L[ℝ] D) 0 := hA_coe ▸ hh_diff.hasFDerivAt
    have hstrict := hh_cd.hasStrictFDerivAt hh_fderiv one_ne_zero
    let φ_inv : D → D := hstrict.localInverse h A 0
    have hev_right : ∀ᶠ v in 𝓝 (0 : D), h (φ_inv v) = v := by
      simpa [hh0] using hstrict.eventually_right_inverse
    have hev_mem : ∀ᶠ v in 𝓝 (0 : D), φ_inv v ∈ Uh :=
      (show Tendsto φ_inv (𝓝 (0 : D)) (𝓝 0) from by
        simpa [hh0] using hstrict.localInverse_tendsto).eventually (hUh_open.mem_nhds h0_Uh)
    have hev_U' : ∀ᶠ v in 𝓝 (0 : D), v ∈ c'.U := c'.isOpen_U.mem_nhds c'.zero_mem_U
    have hev_all : ∀ᶠ v in 𝓝 (0 : D), v ∈ c'.U ∧ φ_inv v ∈ Uh ∧ h (φ_inv v) = v :=
      hev_U'.and (hev_mem.and hev_right)
    obtain ⟨V₀, hV₀_sub, hV₀_open, h0_V₀⟩ := _root_.mem_nhds_iff.mp hev_all
    let W₀ : Set E := c'.W ∩ c'.ψ ⁻¹' V₀
    refine ⟨W₀, c'.contDiffOn_ψ.continuousOn.isOpen_inter_preimage c'.isOpen_W hV₀_open,
      ⟨c'.center_mem_W, by simpa [c'.ψ_center] using h0_V₀⟩, fun y hy ↦ ?_⟩
    obtain ⟨_, hu_Uh, hhu⟩ := hV₀_sub hy.2.2
    have hy_eq : c'.φ (c'.ψ y) = y := c'.right_inv y ⟨hy.1, hy.2.1⟩
    rw [← hy_eq, ← hhu, (hUh_props (φ_inv (c'.ψ y)) hu_Uh).1]
    exact (hUh_props (φ_inv (c'.ψ y)) hu_Uh).2.1
  choose W₀ hW₀_open hy₀_W₀ hW₀_sub using fun y : K' ↦ hloc y.val y.property
  refine ⟨⋃ y : K', W₀ y, isOpen_iUnion hW₀_open, ?_⟩
  ext y
  constructor
  · rintro ⟨hyM', hyU⟩
    rcases mem_iUnion.mp hyU with ⟨x, hxW⟩
    exact hW₀_sub x ⟨hyM', hxW⟩
  · intro hyK'
    exact ⟨hKM' hyK', mem_iUnion.mpr ⟨⟨y, hyK'⟩, hy₀_W₀ ⟨y, hyK'⟩⟩⟩

private lemma isLocallyFlowInvariantSet_inter_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {M U : Set E} (hinv : IsLocallyFlowInvariantSet F M) (hU : IsOpen U) :
    IsLocallyFlowInvariantSet F (M ∩ U) := by
  intro x₀ hx₀
  obtain ⟨δ, hδ, γ, hγ0, hγ⟩ := hinv x₀ hx₀.1
  have hγ_cont : ContinuousAt γ 0 := (hγ 0 ⟨neg_lt_zero.mpr hδ, hδ⟩).1.continuousAt
  have hγ_nhds : γ ⁻¹' U ∈ 𝓝 (0 : ℝ) := hγ_cont.eventually (hU.mem_nhds (hγ0.symm ▸ hx₀.2))
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp hγ_nhds
  refine ⟨min δ ε, lt_min hδ hε, γ, hγ0, fun t ht ↦ ?_⟩
  have htδ : t ∈ Ioo (-δ) δ :=
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1,
      lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  have htε : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1,
      lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  exact ⟨(hγ t htδ).1, (hγ t htδ).2, hε_sub htε⟩

private lemma isLocallyFlowInvariantSet_neg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {K : Set E} (hinv : IsLocallyFlowInvariantSet F K) :
    IsLocallyFlowInvariantSet (-F) K := by
  intro x₀ hx₀
  obtain ⟨δ, hδ, γ, hγ0, hγ⟩ := hinv x₀ hx₀
  refine ⟨δ, hδ, fun t ↦ γ (-t), by simpa using hγ0, fun t ht ↦ ?_⟩
  have hnt : -t ∈ Ioo (-δ) δ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hd : HasDerivAt (fun s : ℝ ↦ γ (-s)) ((-F) (γ (-t))) t := by
    simpa [Function.comp_def] using (hγ (-t) hnt).1.scomp t (hasDerivAt_id t).neg
  exact ⟨hd, (hγ (-t) hnt).2⟩

private lemma locallyLipschitzOn_of_contDiffOn_isOpen'
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {U : Set E} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) :
    LocallyLipschitzOn U F := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨K, t, ht, hlip⟩ :=
    ((hF.mono hball).locallyLipschitzOn (convex_ball x r)) (Metric.mem_ball_self hr)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds x hr)] at ht
  exact ⟨K, t, nhdsWithin_le_nhds ht, hlip⟩

private lemma isGlobalForwardODESol_of_isLocallyFlowInvariantSet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {Ω K : Set E}
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hK_comp : IsCompact K)
    (hF : ContDiffOn ℝ 1 F Ω) (hloc : IsLocallyFlowInvariantSet F K)
    {x₀ : E} (hx₀ : x₀ ∈ K) :
    ∃ γ : ℝ → E, ODE.IsGlobalForwardODESol F Ω x₀ γ ∧ ∀ t ∈ Ici (0 : ℝ), γ t ∈ K := by
  have hv : LocallyLipschitzOn Ω F := locallyLipschitzOn_of_contDiffOn_isOpen' hΩ hF
  have htrap : ∀ T ≥ (0 : ℝ), ∀ x : ℝ → E, ODE.IsLocalForwardODESol F Ω x₀ T x →
      ∀ t ∈ Icc 0 T, x t ∈ K := by
    intro T hT x hx
    have : ConnectedSpace (Icc (0 : ℝ) T) := isConnected_iff_connectedSpace.mp (isConnected_Icc hT)
    let S : Set (Icc (0 : ℝ) T) := {t | x t.val ∈ K}
    have hS_ne : S.Nonempty := ⟨⟨0, le_rfl, hT⟩, by simpa [S, hx.apply_zero] using hx₀⟩
    have hS_closed : IsClosed S := hK_comp.isClosed.preimage hx.continuousOn.domRestrict
    have hS_open : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      intro t₀ ht₀
      obtain ⟨δ, hδ, η, hη0, hη⟩ := hloc (x t₀.val) ht₀
      let ηs : ℝ → E := fun s ↦ η (s - t₀.val)
      have hηs_sol : ∀ s ∈ Ioo (t₀.val - δ) (t₀.val + δ),
          HasDerivAt ηs (F (ηs s)) s ∧ ηs s ∈ K := by
        intro s hs
        have hs' : s - t₀.val ∈ Ioo (-δ) δ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hd := (hη (s - t₀.val) hs').1.scomp s ((hasDerivAt_id s).sub_const t₀.val)
        exact ⟨by simpa [ηs, Function.comp_def] using hd, (hη (s - t₀.val) hs').2⟩
      have hsub_Icc : Icc (t₀.val - δ / 2) (t₀.val + δ / 2) ⊆ Ioo (t₀.val - δ) (t₀.val + δ) :=
        fun s hs ↦ ⟨by linarith [hs.1, hδ], by linarith [hs.2, hδ]⟩
      have hηs_cont : ContinuousOn ηs (Icc (t₀.val - δ / 2) (t₀.val + δ / 2)) :=
        fun s hs ↦ (hηs_sol s (hsub_Icc hs)).1.continuousAt.continuousWithinAt
      let K_comp : Set E := (x '' Icc 0 T) ∪ (ηs '' Icc (t₀.val - δ / 2) (t₀.val + δ / 2))
      have hK_comp_isCompact : IsCompact K_comp :=
        (isCompact_Icc.image_of_continuousOn hx.continuousOn).union
          (isCompact_Icc.image_of_continuousOn hηs_cont)
      have hK_comp_sub : K_comp ⊆ Ω := union_subset
        (by rintro _ ⟨s, hs, rfl⟩; exact hx.mem_domain hs)
        (by rintro _ ⟨s, hs, rfl⟩; exact hKΩ (hηs_sol s (hsub_Icc hs)).2)
      obtain ⟨L, hL⟩ := (hv.mono hK_comp_sub).exists_lipschitzOnWith_of_compact hK_comp_isCompact
      let I_loc : Set ℝ := Ioo (t₀.val - δ / 2) (t₀.val + δ / 2)
      have hI_loc_open : IsOpen I_loc := isOpen_Ioo
      refine Filter.mem_of_superset ((hI_loc_open.preimage continuous_subtypeVal).mem_nhds
        ⟨by linarith, by linarith⟩) fun t htW ↦ ?_
      rcases le_total t.val t₀.val with hle | hle
      · have hsub_t : Icc t.val t₀.val ⊆ Icc (t₀.val - δ / 2) (t₀.val + δ / 2) :=
          fun u hu ↦ ⟨by linarith [htW.1, hu.1], by linarith [hu.2, hδ]⟩
        have heq : EqOn x ηs (Icc t.val t₀.val) := ODE_solution_unique_of_mem_Icc_left
          (v := fun _ z ↦ F z) (s := fun _ ↦ K_comp) (fun _ _ ↦ hL)
          (hx.continuousOn.mono fun u hu ↦ ⟨t.property.1.trans hu.1, hu.2.trans t₀.property.2⟩)
          (fun u hu ↦ by
            have hu_Icc : u ∈ Icc 0 T := ⟨t.property.1.trans hu.1.le, hu.2.trans t₀.property.2⟩
            have hu_pos : 0 < u := lt_of_le_of_lt t.property.1 hu.1
            have hnhds : Icc 0 T ∈ 𝓝[Iic u] u :=
              mem_of_superset (inter_mem_nhdsWithin (Iic u) (Ioi_mem_nhds hu_pos))
                fun s hs ↦ ⟨hs.2.le, hs.1.trans hu_Icc.2⟩
            exact (hx.hasDerivWithinAt hu_Icc).mono_of_mem_nhdsWithin hnhds)
          (fun u hu ↦ Or.inl ⟨u, ⟨t.property.1.trans hu.1.le, hu.2.trans t₀.property.2⟩, rfl⟩)
          (hηs_cont.mono hsub_t)
          (fun u hu ↦ (hηs_sol u (hsub_Icc (hsub_t ⟨hu.1.le, hu.2⟩))).1.hasDerivWithinAt)
          (fun u hu ↦ Or.inr ⟨u, hsub_t ⟨hu.1.le, hu.2⟩, rfl⟩) (by simp [ηs, hη0])
        change x t.val ∈ K
        rw [heq ⟨le_rfl, hle⟩]
        exact (hηs_sol t.val (hsub_Icc (hsub_t ⟨le_rfl, hle⟩))).2
      · have hsub_t : Icc t₀.val t.val ⊆ Icc (t₀.val - δ / 2) (t₀.val + δ / 2) :=
          fun u hu ↦ ⟨by linarith [hu.1, hδ], by linarith [htW.2, hu.2]⟩
        have heq : EqOn x ηs (Icc t₀.val t.val) := ODE_solution_unique_of_mem_Icc_right
          (v := fun _ z ↦ F z) (s := fun _ ↦ K_comp) (fun _ _ ↦ hL)
          (hx.continuousOn.mono fun u hu ↦ ⟨t₀.property.1.trans hu.1, hu.2.trans t.property.2⟩)
          (fun u hu ↦ hx.hasDerivWithinAt_Ici ⟨t₀.property.1.trans hu.1, lt_of_lt_of_le hu.2
              t.property.2⟩)
          (fun u hu ↦ Or.inl ⟨u, ⟨t₀.property.1.trans hu.1, hu.2.le.trans t.property.2⟩, rfl⟩)
          (hηs_cont.mono hsub_t)
          (fun u hu ↦ (hηs_sol u (hsub_Icc (hsub_t ⟨hu.1, hu.2.le⟩))).1.hasDerivWithinAt)
          (fun u hu ↦ Or.inr ⟨u, hsub_t ⟨hu.1, hu.2.le⟩, rfl⟩) (by simp [ηs, hη0])
        change x t.val ∈ K
        rw [heq ⟨hle, le_rfl⟩]
        exact (hηs_sol t.val (hsub_t ⟨hle, le_rfl⟩ |> hsub_Icc)).2
    have hS_univ : S = Set.univ :=
      (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left hS_ne.ne_empty
    intro t ht
    exact (Set.ext_iff.mp hS_univ ⟨t, ht⟩).mpr trivial
  exact ODE.exists_globalForwardODESol_of_compact_trap hΩ hv hK_comp hKΩ hx₀ htrap

private lemma isFlowInvariantSet_of_isLocallyFlowInvariantSet_of_isCompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {Ω K : Set E}
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hK_comp : IsCompact K)
    (hF : ContDiffOn ℝ 1 F Ω) (hloc : IsLocallyFlowInvariantSet F K) :
    IsFlowInvariantSet F K := by
  intro x₀ hx₀
  obtain ⟨γ_fwd, h_fwd, h_fwdK⟩ :=
    isGlobalForwardODESol_of_isLocallyFlowInvariantSet hΩ hKΩ hK_comp hF hloc hx₀
  obtain ⟨γ_bwd, h_bwd, h_bwdK⟩ :=
    isGlobalForwardODESol_of_isLocallyFlowInvariantSet hΩ hKΩ hK_comp hF.neg
      (isLocallyFlowInvariantSet_neg hloc) hx₀
  let γ : ℝ → E := fun t ↦ if 0 ≤ t then γ_fwd t else γ_bwd (-t)
  refine ⟨γ, by simp [γ, h_fwd.apply_zero], fun t ↦ ?_, fun t ↦ ?_⟩
  · rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : γ =ᶠ[𝓝 t] fun s ↦ γ_bwd (-s) :=
        Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ ite_eq_right (not_le.mpr hs)
      have hd : HasDerivAt (fun s : ℝ ↦ γ_bwd (-s)) (F (γ t)) t := by
        have ht_pos : 0 < -t := neg_pos.mpr ht
        have hcomp := (h_bwd.hasDerivAt ht_pos).scomp t (hasDerivAt_id t).neg
        simpa [γ, not_le.mpr ht, Function.comp_def] using hcomp
      exact hd.congr_of_eventuallyEq hev
    · have h_right : HasDerivWithinAt γ (F (γ 0)) (Ici 0) 0 := by
        have h_eq : EqOn γ γ_fwd (Ici 0) := fun s hs ↦ ite_eq_left hs
        simpa [γ, h_fwd.apply_zero] using
          (h_fwd.hasDerivWithinAt le_rfl).congr h_eq (ite_eq_left le_rfl)
      have h_left : HasDerivWithinAt γ (F (γ 0)) (Iic 0) 0 := by
        have hmaps : MapsTo Neg.neg (Iic (0 : ℝ)) (Ici 0) := fun s hs ↦ neg_nonneg.mpr hs
        have hcomp : HasDerivWithinAt (fun s : ℝ ↦ γ_bwd (-s)) (F (γ 0)) (Iic 0) 0 := by
          have hd0 : HasDerivWithinAt γ_bwd ((-F) (γ_bwd (-0))) (Ici 0) (-0) := by
            simpa using h_bwd.hasDerivWithinAt le_rfl
          have hd := hd0.scomp 0 (hasDerivAt_id (0 : ℝ)).neg.hasDerivWithinAt hmaps
          simpa [γ, h_fwd.apply_zero, h_bwd.apply_zero, Function.comp_def] using hd
        have h_eq : EqOn γ (fun s ↦ γ_bwd (-s)) (Iic 0) := fun s hs ↦ by
          rcases eq_or_lt_of_le hs with rfl | hlt
          · simp [γ, h_fwd.apply_zero, h_bwd.apply_zero]
          · exact ite_eq_right (not_le.mpr hlt)
        exact hcomp.congr h_eq (by simp [γ, h_fwd.apply_zero, h_bwd.apply_zero])
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
      exact h_left.union h_right
    · have hev : γ =ᶠ[𝓝 t] γ_fwd :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ ite_eq_left hs.le
      have hd : HasDerivAt γ_fwd (F (γ t)) t := by
        simpa [γ, ht.le] using h_fwd.hasDerivAt ht
      exact hd.congr_of_eventuallyEq hev
  · by_cases ht : 0 ≤ t
    · simpa [γ, ht] using h_fwdK t ht
    · have hnt : 0 ≤ -t := neg_nonneg.mpr (le_of_not_ge ht)
      simpa [γ, ht] using h_bwdK (-t) hnt

/-- **Fenichel Critical-Manifold Persistence Theorem (Fenichel Theorem 1)** (Fenichel 1979,
*J. Differential Equations* 31, 53–98; Kuehn 2015, *Multiple Time Scale Dynamics*, Ch. 3,
Thm. 3.1.4): deduced from `Dynamics.fenichel_criticalManifold_localPersistence` with $M_0 = K = M$.
Let $F$ be a $C^r$ vector field ($1 \le r < \infty$) on an open domain $\Omega$ of a
finite-dimensional real normed vector space $E$, and let $M \subseteq \mathrm{int}(\Lambda)$ (with
$\Lambda \subseteq \Omega$ compact) be a compact, boundaryless $d$-dimensional $C^r$ submanifold
that is a normally hyperbolic equilibrium manifold for $F$
(`Dynamics.IsNormallyHyperbolicEquilSet`). Then for every $\varepsilon > 0$ there exists
$\vartheta > 0$ such that every $C^r$ vector field $F'$ on $\Omega$ that is $\vartheta$-close to
$F$ in $C^1(\Lambda)$ (`Dynamics.IsC1CloseOn`) admits a $C^r$ submanifold
$M' \subseteq \mathrm{int}(\Lambda)$ that is flow-invariant under $F'$
(`Dynamics.IsFlowInvariantSet`) together with a subspace $C^r$-diffeomorphism
$\Phi \colon M \to M'$ (`Dynamics.SubspaceCkDiffeomorph`) satisfying `Φ.IsC1CloseToId ε`. -/
theorem fenichel_criticalManifold_persistence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {M Ω Λ : Set E} {d r : ℕ}
    (hr : 1 ≤ r) (hΩ_open : IsOpen Ω) (hΛ_comp : IsCompact Λ) (hΛ_sub : Λ ⊆ Ω)
    (hF_smooth : ContDiffOn ℝ r F Ω)
    (hM_sub : IsCkSubmanifold r Set.univ M d)
    (hM_comp : IsCompact M)
    (hM_int : M ⊆ interior Λ)
    (hM_nh : IsNormallyHyperbolicEquilSet F M d) :
    ∀ ε > (0 : ℝ), ∃ θ > (0 : ℝ), ∀ F' : E → E,
      ContDiffOn ℝ r F' Ω → IsC1CloseOn F F' Λ θ →
      ∃ M' : Set E, ∃ Φ : SubspaceCkDiffeomorph r M M',
        M' ⊆ interior Λ ∧
        IsCkSubmanifold r Set.univ M' d ∧
        IsFlowInvariantSet F' M' ∧
        Φ.IsC1CloseToId ε := by
  intro ε hε
  obtain ⟨θ, hθ, hloc_pers⟩ := fenichel_criticalManifold_localPersistence
    hr hΩ_open hΛ_comp hΛ_sub hF_smooth hM_sub hM_nh Subset.rfl hM_comp hM_int ε hε
  refine ⟨θ, hθ, fun F' hF' hclose ↦ ?_⟩
  obtain ⟨M', K', Φ, hK'M', hM'_int, hM'_sub, hM'_loc, -, hΦ_close⟩ := hloc_pers F' hF' hclose
  have hr1 : (1 : ℕ∞) ≤ r := by exact_mod_cast hr
  obtain ⟨U, hU_open, hMK_eq⟩ := exists_isOpen_inter_eq_of_subspaceCkDiffeomorph
    (hM_sub.of_le le_rfl hr1) (hM'_sub.of_le le_rfl hr1) hK'M' (Φ.ofLe hr1)
  have hK'_int : K' ⊆ interior Λ := hK'M'.trans hM'_int
  have hK'_sub : IsCkSubmanifold r Set.univ K' d := hMK_eq ▸ hM'_sub.inter_open hU_open
  have hK'_loc : IsLocallyFlowInvariantSet F' K' :=
    hMK_eq ▸ isLocallyFlowInvariantSet_inter_open hM'_loc hU_open
  have hK'_comp : IsCompact K' := Φ.isCompact_right hM_comp
  have hK'_Ω : K' ⊆ Ω := hK'_int.trans (interior_subset.trans hΛ_sub)
  have hK'_flow : IsFlowInvariantSet F' K' :=
    isFlowInvariantSet_of_isLocallyFlowInvariantSet_of_isCompact
      hΩ_open hK'_Ω hK'_comp (hF'.of_le (by exact_mod_cast hr)) hK'_loc
  exact ⟨K', Φ, hK'_int, hK'_sub, hK'_flow, hΦ_close⟩

end FenichelPersistence

/-! ### Standard persistence consequences -/

section PersistenceCorollaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Global-$C^r$ specialization of Fenichel's critical-manifold persistence theorem on $E$
($\Omega = \mathrm{univ}$). -/
theorem fenichel_criticalManifold_persistence_global
    {F : E → E} {M Λ : Set E} {d r : ℕ}
    (hr : 1 ≤ r) (hΛ_comp : IsCompact Λ)
    (hF_smooth : ContDiff ℝ r F)
    (hM_sub : IsCkSubmanifold r Set.univ M d)
    (hM_comp : IsCompact M) (hM_conn : IsConnected M)
    (hM_int : M ⊆ interior Λ)
    (hM_nh : IsNormallyHyperbolicEquilSet F M d) :
    ∃ θ > (0 : ℝ), ∀ F' : E → E,
      ContDiff ℝ r F' → IsC1CloseOn F F' Λ θ →
      ∃ M' : Set E,
        M' ⊆ interior Λ ∧
        IsCkSubmanifold r Set.univ M' d ∧
        IsCompact M' ∧
        IsConnected M' ∧
        IsFlowInvariantSet F' M' ∧
        Nonempty (SubspaceCkDiffeomorph r M M') := by
  obtain ⟨θ, hθ, hpers⟩ := fenichel_criticalManifold_persistence hr isOpen_univ hΛ_comp
    (subset_univ _) hF_smooth.contDiffOn hM_sub hM_comp hM_int hM_nh 1 zero_lt_one
  refine ⟨θ, hθ, fun F' hF' hclose ↦ ?_⟩
  obtain ⟨M', e, h1, h2, h3, -⟩ := hpers F' hF'.contDiffOn hclose
  exact ⟨M', h1, h2, e.isCompact_right hM_comp, e.isConnected_right hM_conn, h3, ⟨e⟩⟩

/-- Persistence with infinitesimal $C^r$-invariance (`Dynamics.IsCkInvariantSubmanifold`),
$C^1$-diffeomorphism (`Dynamics.SubspaceC1Diffeomorph`), and forward trajectory confinement
along solutions of $\dot{y} = F'(y)$. -/
theorem fenichel_criticalManifold_persistence_invariantSubmanifold
    {F : E → E} {M Ω Λ : Set E} {d r : ℕ}
    (hr : 1 ≤ r) (hΩ_open : IsOpen Ω) (hΛ_comp : IsCompact Λ) (hΛ_sub : Λ ⊆ Ω)
    (hF_smooth : ContDiffOn ℝ r F Ω)
    (hM_sub : IsCkSubmanifold r Set.univ M d)
    (hM_comp : IsCompact M) (hM_conn : IsConnected M)
    (hM_int : M ⊆ interior Λ)
    (hM_nh : IsNormallyHyperbolicEquilSet F M d) :
    ∃ θ > (0 : ℝ), ∀ F' : E → E,
      ContDiffOn ℝ r F' Ω → IsC1CloseOn F F' Λ θ →
      ∃ M' : Set E,
        M' ⊆ interior Λ ∧
        IsCkInvariantSubmanifold r Ω M' d F' ∧
        IsCompact M' ∧
        IsConnected M' ∧
        IsFlowInvariantSet F' M' ∧
        Nonempty (SubspaceCkDiffeomorph r M M') ∧
        Nonempty (SubspaceC1Diffeomorph M M') ∧
        ∀ {a : ℝ} {y : ℝ → E}, ContinuousOn y (Ici a) → (∀ t ≥ a, y t ∈ Ω) →
          (∀ t ≥ a, HasDerivAt y (F' (y t)) t) → y a ∈ M' → ∀ t ≥ a, y t ∈ M' := by
  obtain ⟨θ, hθ, hpers⟩ := fenichel_criticalManifold_persistence hr hΩ_open hΛ_comp hΛ_sub
    hF_smooth hM_sub hM_comp hM_int hM_nh 1 zero_lt_one
  refine ⟨θ, hθ, fun F' hF' hclose ↦ ?_⟩
  obtain ⟨M', hdiff, hM'_int, hM'_sub, hM'_flow, -⟩ := hpers F' hF' hclose
  have hM'_subΩ : M' ⊆ Ω := hM'_int.trans (interior_subset.trans hΛ_sub)
  have hF'1 : ContDiffOn ℝ 1 F' Ω := hF'.of_le (by exact_mod_cast hr)
  have hM'_sub_on : IsCkSubmanifold r Ω M' d := hM'_sub.of_subset_isOpen hΩ_open hM'_subΩ
  have hM'_inv : IsCkInvariantSubmanifold r Ω M' d F' :=
    hM'_flow.isCkInvariantSubmanifold_of_contDiffOn hM'_subΩ hF'1 hM'_sub_on
  refine ⟨M', hM'_int, hM'_inv, hdiff.isCompact_right hM_comp, hdiff.isConnected_right hM_conn,
    hM'_flow, ⟨hdiff⟩, ⟨hdiff.ofLe (by exact_mod_cast hr)⟩,
    fun hy_cont hy_Ω hy_deriv hy_a ↦ ?_⟩
  exact hM'_flow.mem_Ici_of_hasDerivAt hΩ_open hM'_subΩ hF'1 hy_cont hy_Ω hy_deriv hy_a

/-- Linear-perturbation specialization of Fenichel's persistence theorem: for $F_0, G \in
C^r(\Omega)$ with a compact, connected, normally hyperbolic equilibrium manifold
$M \subseteq \mathrm{int}(\Lambda)$ for $F_0$ ($\Lambda \subseteq \Omega$ compact), there exists
$\varepsilon_0 > 0$ such that every $\varepsilon$ with $|\varepsilon| \le \varepsilon_0$ admits
a $C^r$ flow-invariant persistent manifold $M_\varepsilon \subseteq \mathrm{int}(\Lambda)$
diffeomorphic to $M$ for $F_0 + \varepsilon G$. -/
theorem fenichel_criticalManifold_persistence_linearPerturb
    {F₀ G : E → E} {M Ω Λ : Set E} {d r : ℕ}
    (hr : 1 ≤ r) (hΩ_open : IsOpen Ω) (hΛ_comp : IsCompact Λ) (hΛ_sub : Λ ⊆ Ω)
    (hF₀_smooth : ContDiffOn ℝ r F₀ Ω) (hG_smooth : ContDiffOn ℝ r G Ω)
    (hM_sub : IsCkSubmanifold r Set.univ M d)
    (hM_comp : IsCompact M) (hM_conn : IsConnected M)
    (hM_int : M ⊆ interior Λ)
    (hM_nh : IsNormallyHyperbolicEquilSet F₀ M d) :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ ε₀ →
      ∃ M' : Set E,
        M' ⊆ interior Λ ∧
        IsCkInvariantSubmanifold r Ω M' d (fun x ↦ F₀ x + ε • G x) ∧
        IsCompact M' ∧
        IsConnected M' ∧
        IsFlowInvariantSet (fun x ↦ F₀ x + ε • G x) M' ∧
        Nonempty (SubspaceCkDiffeomorph r M M') := by
  obtain ⟨θ, hθ, hpers⟩ := fenichel_criticalManifold_persistence_invariantSubmanifold
    hr hΩ_open hΛ_comp hΛ_sub hF₀_smooth hM_sub hM_comp hM_conn hM_int hM_nh
  obtain ⟨C, hC, hclose_all⟩ := isC1CloseOn_add_smul_of_isCompact hΛ_comp hΩ_open hΛ_sub
    (hF₀_smooth.of_le (by exact_mod_cast hr)) (hG_smooth.of_le (by exact_mod_cast hr))
  let ε₀ : ℝ := θ / (C + 1)
  have hε₀ : 0 < ε₀ := div_pos hθ (by linarith)
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  have hFε : ContDiffOn ℝ r (fun x ↦ F₀ x + ε • G x) Ω :=
    hF₀_smooth.add (contDiffOn_const.smul hG_smooth)
  have hclose : IsC1CloseOn F₀ (fun x ↦ F₀ x + ε • G x) Λ θ := by
    refine (hclose_all ε).mono_radius ?_
    calc C * |ε| ≤ C * ε₀ := mul_le_mul_of_nonneg_left hε hC
      _ ≤ (C + 1) * ε₀ := mul_le_mul_of_nonneg_right (by linarith) hε₀.le
      _ = θ := mul_div_cancel₀ θ (by linarith)
  obtain ⟨M', h1, h2, h3, h4, h5, h6, -, -⟩ := hpers _ hFε hclose
  exact ⟨M', h1, h2, h3, h4, h5, h6⟩

/-- Continuous one-parameter family specialization of Fenichel's persistence theorem: any $C^r$
family $F_\varepsilon$ approaching $F_0$ uniformly in $C^1(\Lambda)$ as $\varepsilon \to 0$
retains a persistent $C^r$ flow-invariant manifold diffeomorphic to $M$ for all small
$|\varepsilon| \le \varepsilon_0$. -/
theorem fenichel_criticalManifold_persistence_family
    {F₀ : E → E} {Ffam : ℝ → E → E} {M Ω Λ : Set E} {d r : ℕ}
    (hr : 1 ≤ r) (hΩ_open : IsOpen Ω) (hΛ_comp : IsCompact Λ) (hΛ_sub : Λ ⊆ Ω)
    (hF₀_smooth : ContDiffOn ℝ r F₀ Ω)
    (hM_sub : IsCkSubmanifold r Set.univ M d)
    (hM_comp : IsCompact M) (hM_conn : IsConnected M)
    (hM_int : M ⊆ interior Λ)
    (hM_nh : IsNormallyHyperbolicEquilSet F₀ M d)
    (hFfam_close : ∀ θ > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ ε₀ →
      ContDiffOn ℝ r (Ffam ε) Ω ∧ IsC1CloseOn F₀ (Ffam ε) Λ θ) :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ ε₀ →
      ∃ M' : Set E,
        M' ⊆ interior Λ ∧
        IsCkSubmanifold r Set.univ M' d ∧
        IsCompact M' ∧
        IsConnected M' ∧
        IsFlowInvariantSet (Ffam ε) M' ∧
        Nonempty (SubspaceCkDiffeomorph r M M') := by
  obtain ⟨θ, hθ, hpers⟩ := fenichel_criticalManifold_persistence hr hΩ_open hΛ_comp hΛ_sub
    hF₀_smooth hM_sub hM_comp hM_int hM_nh 1 zero_lt_one
  obtain ⟨ε₀, hε₀, hfam⟩ := hFfam_close θ hθ
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨hFε, hclose⟩ := hfam ε hε
  obtain ⟨M', e, h1, h2, h3, -⟩ := hpers (Ffam ε) hFε hclose
  exact ⟨M', h1, h2, e.isCompact_right hM_comp, e.isConnected_right hM_conn, h3, ⟨e⟩⟩

/-- Infinitesimal $C^r$-invariance (`Dynamics.IsCkInvariantSubmanifold`) and $C^1$-diffeomorphism
specialization of local Fenichel persistence. -/
theorem fenichel_criticalManifold_localPersistence_invariantSubmanifold
    {F : E → E} {M₀ K Ω Λ : Set E} {d r : ℕ}
    (hr : 1 ≤ r) (hΩ_open : IsOpen Ω) (hΛ_comp : IsCompact Λ) (hΛ_sub : Λ ⊆ Ω)
    (hF_smooth : ContDiffOn ℝ r F Ω)
    (hM₀_sub : IsCkSubmanifold r Set.univ M₀ d)
    (hM₀_nh : IsNormallyHyperbolicEquilSet F M₀ d)
    (hK_sub : K ⊆ M₀) (hK_comp : IsCompact K) (hK_int : K ⊆ interior Λ) :
    ∃ θ > (0 : ℝ), ∀ F' : E → E,
      ContDiffOn ℝ r F' Ω → IsC1CloseOn F F' Λ θ →
      ∃ M' K' : Set E,
        K' ⊆ M' ∧
        M' ⊆ interior Λ ∧
        IsCkInvariantSubmanifold r Ω M' d F' ∧
        IsLocallyFlowInvariantSet F' M' ∧
        IsCompact K' ∧
        Nonempty (SubspaceCkDiffeomorph r K K') ∧
        Nonempty (SubspaceC1Diffeomorph K K') := by
  obtain ⟨θ, hθ, hpers⟩ := fenichel_criticalManifold_localPersistence hr hΩ_open hΛ_comp hΛ_sub
    hF_smooth hM₀_sub hM₀_nh hK_sub hK_comp hK_int 1 zero_lt_one
  refine ⟨θ, hθ, fun F' hF' hclose ↦ ?_⟩
  obtain ⟨M', K', hdiff, hK'M', hM'_int, hM'_sub, hM'_loc, -, -⟩ := hpers F' hF' hclose
  have hM'_subΩ : M' ⊆ Ω := hM'_int.trans (interior_subset.trans hΛ_sub)
  have hF'1 : ContDiffOn ℝ 1 F' Ω := hF'.of_le (by exact_mod_cast hr)
  have hM'_sub_on : IsCkSubmanifold r Ω M' d := hM'_sub.of_subset_isOpen hΩ_open hM'_subΩ
  have hM'_inv : IsCkInvariantSubmanifold r Ω M' d F' :=
    hM'_loc.isCkInvariantSubmanifold_of_contDiffOn hM'_subΩ hF'1 hM'_sub_on
  exact ⟨M', K', hK'M', hM'_int, hM'_inv, hM'_loc, hdiff.isCompact_right hK_comp, ⟨hdiff⟩,
    ⟨hdiff.toSubspaceC1Diffeomorph (by exact_mod_cast hr)⟩⟩

/-- Global-$C^r$ specialization of local Fenichel persistence on $E$ ($\Omega = \mathrm{univ}$). -/
theorem fenichel_criticalManifold_localPersistence_global
    {F : E → E} {M₀ K Λ : Set E} {d r : ℕ}
    (hr : 1 ≤ r) (hΛ_comp : IsCompact Λ)
    (hF_smooth : ContDiff ℝ r F)
    (hM₀_sub : IsCkSubmanifold r Set.univ M₀ d)
    (hM₀_nh : IsNormallyHyperbolicEquilSet F M₀ d)
    (hK_sub : K ⊆ M₀) (hK_comp : IsCompact K) (hK_int : K ⊆ interior Λ) :
    ∃ θ > (0 : ℝ), ∀ F' : E → E,
      ContDiff ℝ r F' → IsC1CloseOn F F' Λ θ →
      ∃ M' K' : Set E,
        K' ⊆ M' ∧
        M' ⊆ interior Λ ∧
        IsCkInvariantSubmanifold r Set.univ M' d F' ∧
        IsLocallyFlowInvariantSet F' M' ∧
        IsCompact K' ∧
        Nonempty (SubspaceCkDiffeomorph r K K') := by
  obtain ⟨θ, hθ, hpers⟩ := fenichel_criticalManifold_localPersistence_invariantSubmanifold
    hr isOpen_univ hΛ_comp (subset_univ _) hF_smooth.contDiffOn hM₀_sub hM₀_nh
    hK_sub hK_comp hK_int
  refine ⟨θ, hθ, fun F' hF' hclose ↦ ?_⟩
  obtain ⟨M', K', h1, h2, h3, h4, h5, h6, -⟩ := hpers F' hF'.contDiffOn hclose
  exact ⟨M', K', h1, h2, h3, h4, h5, h6⟩

/-- Linear-perturbation specialization of local Fenichel persistence for $F_0 + \varepsilon G$. -/
theorem fenichel_criticalManifold_localPersistence_linearPerturb
    {F₀ G : E → E} {M₀ K Ω Λ : Set E} {d r : ℕ}
    (hr : 1 ≤ r) (hΩ_open : IsOpen Ω) (hΛ_comp : IsCompact Λ) (hΛ_sub : Λ ⊆ Ω)
    (hF₀_smooth : ContDiffOn ℝ r F₀ Ω) (hG_smooth : ContDiffOn ℝ r G Ω)
    (hM₀_sub : IsCkSubmanifold r Set.univ M₀ d)
    (hM₀_nh : IsNormallyHyperbolicEquilSet F₀ M₀ d)
    (hK_sub : K ⊆ M₀) (hK_comp : IsCompact K) (hK_int : K ⊆ interior Λ) :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ ε₀ →
      ∃ M' K' : Set E,
        K' ⊆ M' ∧
        M' ⊆ interior Λ ∧
        IsCkInvariantSubmanifold r Ω M' d (fun x ↦ F₀ x + ε • G x) ∧
        IsLocallyFlowInvariantSet (fun x ↦ F₀ x + ε • G x) M' ∧
        IsCompact K' ∧
        Nonempty (SubspaceCkDiffeomorph r K K') := by
  obtain ⟨θ, hθ, hpers⟩ := fenichel_criticalManifold_localPersistence_invariantSubmanifold
    hr hΩ_open hΛ_comp hΛ_sub hF₀_smooth hM₀_sub hM₀_nh hK_sub hK_comp hK_int
  obtain ⟨C, hC, hclose_all⟩ := isC1CloseOn_add_smul_of_isCompact hΛ_comp hΩ_open hΛ_sub
    (hF₀_smooth.of_le (by exact_mod_cast hr)) (hG_smooth.of_le (by exact_mod_cast hr))
  let ε₀ : ℝ := θ / (C + 1)
  have hε₀ : 0 < ε₀ := div_pos hθ (by linarith)
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  have hFε : ContDiffOn ℝ r (fun x ↦ F₀ x + ε • G x) Ω :=
    hF₀_smooth.add (contDiffOn_const.smul hG_smooth)
  have hclose : IsC1CloseOn F₀ (fun x ↦ F₀ x + ε • G x) Λ θ := by
    refine (hclose_all ε).mono_radius ?_
    calc C * |ε| ≤ C * ε₀ := mul_le_mul_of_nonneg_left hε hC
      _ ≤ (C + 1) * ε₀ := mul_le_mul_of_nonneg_right (by linarith) hε₀.le
      _ = θ := mul_div_cancel₀ θ (by linarith)
  obtain ⟨M', K', h1, h2, h3, h4, h5, h6, -⟩ := hpers _ hFε hclose
  exact ⟨M', K', h1, h2, h3, h4, h5, h6⟩

/-- Continuous one-parameter family specialization of local Fenichel persistence for $C^1(\Lambda)$-
convergent families $F_\varepsilon \to F_0$. -/
theorem fenichel_criticalManifold_localPersistence_family
    {F₀ : E → E} {Ffam : ℝ → E → E} {M₀ K Ω Λ : Set E} {d r : ℕ}
    (hr : 1 ≤ r) (hΩ_open : IsOpen Ω) (hΛ_comp : IsCompact Λ) (hΛ_sub : Λ ⊆ Ω)
    (hF₀_smooth : ContDiffOn ℝ r F₀ Ω)
    (hM₀_sub : IsCkSubmanifold r Set.univ M₀ d)
    (hM₀_nh : IsNormallyHyperbolicEquilSet F₀ M₀ d)
    (hK_sub : K ⊆ M₀) (hK_comp : IsCompact K) (hK_int : K ⊆ interior Λ)
    (hFfam_close : ∀ θ > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ ε₀ →
      ContDiffOn ℝ r (Ffam ε) Ω ∧ IsC1CloseOn F₀ (Ffam ε) Λ θ) :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ ε₀ →
      ∃ M' K' : Set E,
        K' ⊆ M' ∧
        M' ⊆ interior Λ ∧
        IsCkInvariantSubmanifold r Ω M' d (Ffam ε) ∧
        IsLocallyFlowInvariantSet (Ffam ε) M' ∧
        IsCompact K' ∧
        Nonempty (SubspaceCkDiffeomorph r K K') := by
  obtain ⟨θ, hθ, hpers⟩ := fenichel_criticalManifold_localPersistence_invariantSubmanifold
    hr hΩ_open hΛ_comp hΛ_sub hF₀_smooth hM₀_sub hM₀_nh hK_sub hK_comp hK_int
  obtain ⟨ε₀, hε₀, hfam⟩ := hFfam_close θ hθ
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨hFε, hclose⟩ := hfam ε hε
  obtain ⟨M', K', h1, h2, h3, h4, h5, h6, -⟩ := hpers (Ffam ε) hFε hclose
  exact ⟨M', K', h1, h2, h3, h4, h5, h6⟩

end PersistenceCorollaries

/-! ### Companion Base Case, $d = 1$ With-Boundary Sharpness, and Joint Witness -/

section CompanionWitnesses

/-- **Unconditional $d = 0$ base case of tightened local Fenichel persistence** (under standard
Lean axioms): reproduces the exact conclusion of
`Dynamics.fenichel_criticalManifold_localPersistence` at $d = 0$—including uniform $C^1$-proximity
`Φ.IsC1CloseToId ε` and the $\varepsilon$-neighborhood bound on $M'$—in arbitrary finite-dimensional
real normed vector spaces and for all $r \ge 1$. -/
theorem fenichel_localPersistence_zeroDim_close
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {M₀ K Ω Λ : Set E} {r : ℕ}
    (hr : 1 ≤ r) (hΩ_open : IsOpen Ω) (hΛ_sub : Λ ⊆ Ω)
    (hF_smooth : ContDiffOn ℝ r F Ω)
    (hM₀_sub : IsCkSubmanifold r Set.univ M₀ 0)
    (hM₀_nh : IsNormallyHyperbolicEquilSet F M₀ 0)
    (hK_sub : K ⊆ M₀) (hK_comp : IsCompact K) (hK_int : K ⊆ interior Λ) :
    ∀ ε > (0 : ℝ), ∃ θ > (0 : ℝ), ∀ F' : E → E,
      ContDiffOn ℝ r F' Ω → IsC1CloseOn F F' Λ θ →
      ∃ M' K' : Set E, ∃ Φ : SubspaceCkDiffeomorph r K K',
        K' ⊆ M' ∧
        M' ⊆ interior Λ ∧
        IsCkSubmanifold r Set.univ M' 0 ∧
        IsLocallyFlowInvariantSet F' M' ∧
        (∀ y ∈ M', ∃ x ∈ K, dist y x ≤ ε) ∧
        Φ.IsC1CloseToId ε := by
  intro ε hε
  have hr1 : (1 : ℕ∞) ≤ r := by exact_mod_cast hr
  have hK_iso : ∀ x : K, ∃ W : Set E, IsOpen W ∧ (x : E) ∈ W ∧ K ∩ W = {(x : E)} := by
    intro x
    obtain ⟨c⟩ := hM₀_sub.2.2 x.val (hK_sub x.property)
    refine ⟨c.W, c.isOpen_W, c.center_mem_W, ?_⟩
    ext y
    constructor
    · rintro ⟨hyK, hyW⟩
      have hy_im : y ∈ c.φ '' c.U := c.image_φ.symm ▸ ⟨hK_sub hyK, hyW⟩
      rcases hy_im with ⟨u, -, rfl⟩
      have hu0 : u = 0 := Subsingleton.elim u 0
      rw [hu0, c.φ_zero]
      exact mem_singleton _
    · rintro rfl
      exact ⟨x.property, c.center_mem_W⟩
  choose W hW_open hxW hKW using hK_iso
  classical
  have hK_fin : K.Finite := by
    have hcov : K ⊆ ⋃ x : K, W x := fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hxW ⟨y, hy⟩⟩
    rcases hK_comp.elim_finite_subcover W hW_open hcov with ⟨t, htcov⟩
    have hsub : K ⊆ ((t.image Subtype.val : Finset E) : Set E) := by
      intro y hy
      have := htcov hy
      simp only [mem_iUnion, exists_prop] at this
      rcases this with ⟨x, hxt, hyW⟩
      have hy_eq : y ∈ K ∩ W x := ⟨hy, hyW⟩
      rw [hKW x] at hy_eq
      rw [mem_singleton_iff.mp hy_eq]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hxt)
    exact (t.image Subtype.val).finite_toSet.subset hsub
  rcases eq_empty_or_nonempty K with rfl | hK_ne
  · refine ⟨1, zero_lt_one, fun _ _ _ ↦ ⟨∅, ∅, SubspaceCkDiffeomorph.refl r ∅, Subset.rfl,
      empty_subset _, ⟨hr1, subset_univ _, fun _ h ↦ h.elim⟩, fun _ h ↦ h.elim,
      fun _ h ↦ h.elim, SubspaceCkDiffeomorph.isC1CloseToId_refl r ∅ hε.le⟩⟩
  let s : Finset E := hK_fin.toFinset
  have hs_ne : s.Nonempty := by
    rcases hK_ne with ⟨x, hx⟩
    exact ⟨x, hK_fin.mem_toFinset.mpr hx⟩
  have hs_mem : ∀ x, x ∈ s ↔ x ∈ K := fun x ↦ hK_fin.mem_toFinset
  let pairs : Finset (E × E) := (s ×ˢ s).filter (fun p ↦ p.1 ≠ p.2)
  let δ₀ : ℝ := if hp : pairs.Nonempty then pairs.inf' hp (fun p ↦ dist p.1 p.2 / 3) else 1
  have hδ₀_pos : 0 < δ₀ := by
    dsimp [δ₀]
    split_ifs with hp
    · rw [Finset.lt_inf'_iff]
      intro p hp_mem
      exact div_pos (dist_pos.mpr (Finset.mem_filter.mp hp_mem).2) (by norm_num)
    · exact zero_lt_one
  have hδ₀_le : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → δ₀ ≤ dist x y / 3 := by
    intro x hx y hy hxy
    have hmem : (x, y) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hs_mem x).mpr hx, (hs_mem y).mpr hy⟩, hxy⟩
    have hp : pairs.Nonempty := ⟨(x, y), hmem⟩
    dsimp [δ₀]
    split_ifs
    exact Finset.inf'_le (fun p : E × E ↦ dist p.1 p.2 / 3) hmem
  have hrad : ∀ x ∈ K, ∃ rx > (0 : ℝ),
      rx ≤ min δ₀ ε ∧ closedBall x rx ⊆ interior Λ := by
    intro x hx
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (isOpen_interior.mem_nhds (hK_int hx))
    refine ⟨min r₁ (min δ₀ ε), lt_min hr₁ (lt_min hδ₀_pos hε), min_le_right _ _, ?_⟩
    exact (closedBall_subset_closedBall (min_le_left _ _)).trans hr₁_sub
  choose rad hrad_pos hrad_le hrad_sub using hrad
  have hrad_le_δ : ∀ x (hx : x ∈ K), rad x hx ≤ δ₀ :=
    fun x hx ↦ (hrad_le x hx).trans (min_le_left _ _)
  have hrad_le_ε : ∀ x (hx : x ∈ K), rad x hx ≤ ε :=
    fun x hx ↦ (hrad_le x hx).trans (min_le_right _ _)
  have hball_disj : ∀ (x : E) (hx : x ∈ K) (y : E) (hy : y ∈ K), x ≠ y →
      Disjoint (closedBall x (rad x hx)) (closedBall y (rad y hy)) := by
    intro x hx y hy hxy
    rw [disjoint_left]
    intro z hzx hzy
    have h1 := dist_triangle x z y
    rw [mem_closedBall, dist_comm z x] at hzx
    rw [mem_closedBall] at hzy
    have hle1 : rad x hx ≤ dist x y / 3 := (hrad_le_δ x hx).trans (hδ₀_le x hx y hy hxy)
    have hle2 : rad y hy ≤ dist x y / 3 := (hrad_le_δ y hy).trans (hδ₀_le x hx y hy hxy)
    have hpos : 0 < dist x y := dist_pos.mpr hxy
    linarith
  have hsing_nh : ∀ x ∈ K, IsNormallyHyperbolicEquilSet F ({x} : Set E) 0 := by
    intro x hx
    have hxM : x ∈ M₀ := hK_sub hx
    obtain ⟨c⟩ := hM₀_sub.2.2 x hxM
    have hT0 : geomTangentSubspace (1 : WithTop ℕ∞) M₀ x = ⊥ := by
      have hfin := c.finrank_geomTangentSubspace (by exact_mod_cast hr)
      have : FiniteDimensional ℝ (geomTangentSubspace (1 : WithTop ℕ∞) M₀ x) :=
        c.finiteDimensional_geomTangentSubspace (by exact_mod_cast hr)
      exact Submodule.finrank_eq_zero.mp hfin
    obtain ⟨N, hc, hN_inv, hN_spec⟩ := hM₀_nh.2.2 x hxM
    rw [hT0] at hc
    have hN_top : N = ⊤ := eq_top_of_isCompl_bot hc.symm
    have ⟨hx0, hx_diff⟩ := hM₀_nh.2.1 x hxM
    refine (isNormallyHyperbolicEquilSet_singleton_iff F x).mpr ⟨hx_diff, hx0, ?_⟩
    let L := (fderiv ℝ F x).toLinearMap
    let e : ↥N ≃ₗ[ℝ] E := (LinearEquiv.ofEq N ⊤ hN_top).trans Submodule.topEquiv
    have hconj : e.conj (L.restrict hN_inv) = L := by ext w; rfl
    intro z hz
    change z ∈ complexifiedSpectrum L at hz
    rw [← hconj, complexifiedSpectrum_conj] at hz
    exact hN_spec z hz
  have hloc : ∀ (x : E) (hx : x ∈ s), ∃ θx > (0 : ℝ), ∀ F' : E → E,
      ContDiffOn ℝ r F' Ω → IsC1CloseOn F F' Λ θx →
      ∃ x' ∈ ball x (rad x ((hs_mem x).mp hx)), F' x' = 0 := by
    intro x hx
    have hxK : x ∈ K := (hs_mem x).mp hx
    let Λx : Set E := closedBall x (rad x hxK)
    have hΛx_sub : Λx ⊆ Ω := (hrad_sub x hxK).trans (interior_subset.trans hΛ_sub)
    have hx_int : x ∈ interior Λx :=
      mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds x (hrad_pos x hxK))
    obtain ⟨θx, hθx, hpersx⟩ := fenichel_persistence_zeroDim_baseCase hr hΩ_open hΛx_sub
      hF_smooth hx_int (hsing_nh x hxK)
    refine ⟨θx, hθx, fun F' hF' hclose ↦ ?_⟩
    have hclosex : IsC1CloseOn F F' Λx θx :=
      hclose.mono_set ((hrad_sub x hxK).trans interior_subset)
    obtain ⟨M', hM'_int, -, -, hM'_conn, hM'_flow, ⟨hdiff⟩⟩ := hpersx F' hF' hclosex
    obtain ⟨x', hx'M'⟩ := hM'_conn.nonempty
    have hsub : Subsingleton M' := hdiff.toHomeomorph.symm.injective.subsingleton
    have hM'_eq : M' = {x'} := by
      ext y
      constructor
      · intro hy
        exact congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : M') ⟨x', hx'M'⟩)
      · intro hy
        rw [mem_singleton_iff.mp hy]
        exact hx'M'
    rw [hM'_eq, isFlowInvariantSet_singleton_iff] at hM'_flow
    have hx'_ball : x' ∈ ball x (rad x hxK) :=
      interior_closedBall x (hrad_pos x hxK).ne' ▸ hM'_int hx'M'
    exact ⟨x', hx'_ball, hM'_flow⟩
  choose θx hθx_pos hpersx using hloc
  let θ : ℝ := s.inf' hs_ne fun x ↦ if hx : x ∈ s then θx x hx else 1
  have hθ_pos : 0 < θ := by
    rw [Finset.lt_inf'_iff]
    intro x hx
    split_ifs
    exact hθx_pos x hx
  refine ⟨θ, hθ_pos, fun F' hF' hclose ↦ ?_⟩
  have hpick : ∀ x : ↥s, ∃ x' ∈ ball (x : E) (rad x.val ((hs_mem x.val).mp x.property)), F' x' =
      0 := by
    intro ⟨x, hx⟩
    have hθ_le : θ ≤ θx x hx := by
      have h1 := Finset.inf'_le (fun y ↦ if hy : y ∈ s then θx y hy else 1) hx
      split_ifs at h1
      exact h1
    exact hpersx x hx F' hF' (hclose.mono_radius hθ_le)
  choose pt hpt_ball hpt_zero using hpick
  have hball_eq : ∀ {x y : ↥s}, pt y ∈ ball (x : E) (rad x.val ((hs_mem x.val).mp x.property)) →
      y = x := by
    intro x y hy
    by_contra hne
    have hdisj := hball_disj y.val ((hs_mem y.val).mp y.property) x.val
        ((hs_mem x.val).mp x.property)
      (fun h ↦ hne (Subtype.ext h))
    exact (disjoint_left.mp hdisj) (ball_subset_closedBall (hpt_ball y)) (ball_subset_closedBall hy)
  let K' : Set E := Set.range pt
  have hK'_int : K' ⊆ interior Λ := by
    rintro _ ⟨x, rfl⟩
    exact hrad_sub x.val ((hs_mem x.val).mp x.property) (ball_subset_closedBall (hpt_ball x))
  have hpt_inj : Function.Injective pt := fun x y hxy ↦ hball_eq (hxy.symm ▸ hpt_ball y)
  have hK'_sub : IsCkSubmanifold r Set.univ K' 0 := by
    refine ⟨hr1, subset_univ _, fun _ hz ↦ ?_⟩
    rcases hz with ⟨x, rfl⟩
    refine ⟨{
      U := Set.univ, W := ball (x : E) (rad x.val ((hs_mem x.val).mp x.property))
      φ := fun _ ↦ pt x, ψ := fun _ ↦ 0
      isOpen_U := isOpen_univ, zero_mem_U := mem_univ 0
      isOpen_W := isOpen_ball, center_mem_W := hpt_ball x, W_subset := subset_univ _
      contDiffOn_φ := contDiff_const.contDiffOn, φ_zero := rfl
      contDiffOn_ψ := contDiff_const.contDiffOn, ψ_center := rfl
      image_φ := by
        ext w
        refine ⟨by rintro ⟨-, -, rfl⟩; exact ⟨⟨x, rfl⟩, hpt_ball x⟩, ?_⟩
        rintro ⟨⟨y, rfl⟩, hwW⟩
        rw [hball_eq hwW]
        exact ⟨0, mem_univ 0, rfl⟩
      left_inv := fun u _ ↦ Subsingleton.elim 0 u
      right_inv := fun _ hw ↦ by
        rcases hw with ⟨⟨y, rfl⟩, hwW⟩
        exact congrArg pt (hball_eq hwW).symm }⟩
  have hK'_loc : IsLocallyFlowInvariantSet F' K' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨1, zero_lt_one, fun _ ↦ pt x, rfl, fun t _ ↦
      ⟨by simpa [hpt_zero x] using hasDerivAt_const t (pt x), ⟨x, rfl⟩⟩⟩
  let fEquiv : K ≃ K' :=
    Equiv.ofBijective
      (fun x : K ↦ (⟨pt ⟨x.val, (hs_mem x.val).mpr x.property⟩, ⟨⟨x.val,
          (hs_mem x.val).mpr x.property⟩, rfl⟩⟩ : K'))
      ⟨fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥s → E) (hpt_inj (congrArg Subtype.val h))),
       fun ⟨_, x, rfl⟩ ↦ ⟨⟨x.val, (hs_mem x.val).mp x.property⟩, rfl⟩⟩
  have hK_disc : DiscreteTopology K := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨x, hx⟩
    have heq : (Subtype.val : K → E) ⁻¹' W ⟨x, hx⟩ = ({⟨x, hx⟩} : Set K) := by
      ext ⟨y, hy⟩
      simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff]
      refine ⟨fun hyW ↦ mem_singleton_iff.mp (hKW ⟨x, hx⟩ ▸ ⟨hy, hyW⟩), fun h ↦ h ▸ hxW ⟨x, hx⟩⟩
    exact heq ▸ (hW_open ⟨x, hx⟩).preimage continuous_subtypeVal
  have hK'_disc : DiscreteTopology K' := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨_, ⟨x, rfl⟩⟩
    have heq : (Subtype.val : K' → E) ⁻¹'
        ball (x : E) (rad x.val ((hs_mem x.val).mp x.property)) =
            ({⟨pt x, ⟨x, rfl⟩⟩} : Set K') := by
      ext ⟨_, ⟨y, rfl⟩⟩
      simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff]
      exact ⟨fun hw ↦ congrArg pt (hball_eq hw), fun h ↦ h ▸ hpt_ball x⟩
    exact heq ▸ isOpen_ball.preimage continuous_subtypeVal
  let hhomeo : K ≃ₜ K' :=
    { toEquiv := fEquiv
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  let Φ : SubspaceCkDiffeomorph r K K' :=
    { toHomeomorph := hhomeo
      fwd_ext := fun x hx ↦ by
        let xs : ↥s := ⟨x, (hs_mem x).mpr hx⟩
        refine ⟨W ⟨x, hx⟩, hW_open ⟨x, hx⟩, hxW ⟨x, hx⟩, fun _ ↦ pt xs, contDiffOn_const, ?_⟩
        intro y hy hyW
        have hyx : y = x := mem_singleton_iff.mp (hKW ⟨x, hx⟩ ▸ ⟨hy, hyW⟩)
        subst hyx; rfl
      inv_ext := fun _ hz ↦ by
        rcases hz with ⟨x, rfl⟩
        refine ⟨ball (x : E) (rad x.val ((hs_mem x.val).mp x.property)), isOpen_ball, hpt_ball x,
          fun _ ↦ (x : E), contDiffOn_const, ?_⟩
        rintro _ ⟨y, rfl⟩ hw_ball
        have heq_val : (hhomeo.symm ⟨pt y, ⟨y, rfl⟩⟩ : E) = (y : E) :=
          congrArg Subtype.val (hhomeo.symm_apply_apply ⟨y.val, (hs_mem y.val).mp y.property⟩)
        rw [heq_val, hball_eq hw_ball] }
  let U : Set E := ⋃ x : ↥s, ball (x : E) (rad x.val ((hs_mem x.val).mp x.property))
  have hU_open : IsOpen U := isOpen_iUnion fun _ ↦ isOpen_ball
  have hKU : K ⊆ U := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, (hs_mem x).mpr hx⟩, mem_ball_self (hrad_pos x hx)⟩
  let f : E → E := fun y ↦
    if h : ∃ x : ↥s, y ∈ ball (x : E) (rad x.val ((hs_mem x.val).mp x.property)) then
      y + (pt h.choose - h.choose.val)
    else y
  have hf_on_ball : ∀ x : ↥s, ∀ y ∈ ball (x : E) (rad x.val ((hs_mem x.val).mp x.property)),
      f y = y + (pt x - x.val) := by
    intro x y hy
    dsimp [f]
    split_ifs with h
    · have hch : h.choose = x := by
        by_contra hne
        have hdisj := hball_disj h.choose.val ((hs_mem h.choose.val).mp h.choose.property)
          x.val ((hs_mem x.val).mp x.property) (fun h' ↦ hne (Subtype.ext h'))
        exact (disjoint_left.mp hdisj) (ball_subset_closedBall h.choose_spec)
          (ball_subset_closedBall hy)
      rw [hch]
    · exact absurd ⟨x, hy⟩ h
  have hf_cd : ContDiffOn ℝ r f U := by
    intro y hy
    rcases mem_iUnion.mp hy with ⟨x, hyB⟩
    have hev : f =ᶠ[𝓝 y] fun z ↦ z + (pt x - x.val) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hyB) (hf_on_ball x)
    exact ((contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  have hf_eq : ∀ x (hx : x ∈ K), f x = (Φ ⟨x, hx⟩ : E) := by
    intro x hx
    let xs : ↥s := ⟨x, (hs_mem x).mpr hx⟩
    have hfx := hf_on_ball xs x (mem_ball_self (hrad_pos x hx))
    change f x = pt xs
    rw [hfx, add_sub_cancel]
  have hf_close : IsC1CloseOn id f K ε := by
    refine ⟨hε.le, fun x hx ↦ ⟨?_, ?_⟩⟩
    · let xs : ↥s := ⟨x, (hs_mem x).mpr hx⟩
      have hfx : f x = pt xs := by
        simpa [xs] using hf_on_ball xs x (mem_ball_self (hrad_pos x hx))
      rw [id_eq, hfx, ← dist_eq_norm, dist_comm]
      exact (mem_ball.mp (hpt_ball xs)).le.trans (hrad_le_ε x hx)
    · let xs : ↥s := ⟨x, (hs_mem x).mpr hx⟩
      have hev : f =ᶠ[𝓝 x] fun z ↦ z + (pt xs - xs.val) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (hrad_pos x hx)))
          (hf_on_ball xs)
      have hfd : fderiv ℝ f x = ContinuousLinearMap.id ℝ E := by
        rw [hev.fderiv_eq]
        exact ((hasFDerivAt_id x).add_const (pt xs - xs.val)).fderiv
      rw [hfd, fderiv_id, sub_self, norm_zero]
      exact hε.le
  have hM'_near : ∀ y ∈ K', ∃ x ∈ K, dist y x ≤ ε := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x.val, (hs_mem x.val).mp x.property,
      (mem_ball.mp (hpt_ball x)).le.trans (hrad_le_ε x.val ((hs_mem x.val).mp x.property))⟩
  exact ⟨K', K', Φ, Subset.rfl, hK'_int, hK'_sub, hK'_loc, hM'_near,
    ⟨U, hU_open, hKU, f, hf_cd, hf_eq, hf_close⟩⟩

/-- **Sharpness of normal hyperbolicity at $d = 1$ with boundary** (under standard Lean axioms):
for $F(x, y) = (0, y^2)$ along the horizontal critical axis $M_0 = \mathbb{R} \times \{0\}$,
compact segment $K = [-1, 1] \times \{0\}$, and $\Lambda = [-2, 2]^2$, every hypothesis of
`Dynamics.fenichel_criticalManifold_localPersistence` except normal hyperbolicity holds, yet for
$\varepsilon = 1/4$ and every $\vartheta > 0$ the $\vartheta$-close $C^1(\Lambda)$ perturbation
$F'(x, y) = (0, y^2 + \min(\vartheta, 1)/2)$ admits no $1$-dimensional $C^1$ locally
flow-invariant submanifold $M' \supseteq K'$ and subspace $C^1$-diffeomorphism
$\Phi \colon K \to K'$ with $\Phi.\mathrm{IsC1CloseToId}(1/4)$ (in fact even pointwise proximity
$\mathrm{dist}(\Phi(p), p) \le 1/4$ is impossible). -/
theorem not_fenichel_localPersistence_without_normalHyperbolicity_dim1 :
    let F : ℝ × ℝ → ℝ × ℝ := fun q ↦ (0, q.2 ^ 2)
    let M₀ : Set (ℝ × ℝ) := (LinearMap.range (LinearMap.inl ℝ ℝ ℝ) : Set (ℝ × ℝ))
    let K : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ ({0} : Set ℝ)
    let Λ : Set (ℝ × ℝ) := Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2
    IsCkSubmanifold 1 Set.univ M₀ 1 ∧
      (∀ q ∈ M₀, F q = 0) ∧
      ContDiffOn ℝ 1 F Set.univ ∧
      ¬ IsNormallyHyperbolicEquilSet F M₀ 1 ∧
      K ⊆ M₀ ∧
      IsCompact K ∧
      IsCompact Λ ∧
      K ⊆ interior Λ ∧
      ∀ θ > (0 : ℝ), ∃ F' : ℝ × ℝ → ℝ × ℝ,
        ContDiffOn ℝ 1 F' Set.univ ∧ IsC1CloseOn F F' Λ θ ∧
          ¬ ∃ M' K' : Set (ℝ × ℝ), ∃ Φ : SubspaceCkDiffeomorph 1 K K',
            K' ⊆ M' ∧
            IsCkSubmanifold 1 Set.univ M' 1 ∧
            IsLocallyFlowInvariantSet F' M' ∧
            ∀ p : K, dist (Φ p : ℝ × ℝ) p.val ≤ 1 / 4 := by
  intro F M₀ K Λ
  let S : Submodule ℝ (ℝ × ℝ) := LinearMap.range (LinearMap.inl ℝ ℝ ℝ)
  have hfinS : Module.finrank ℝ S = 1 := by
    rw [LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self]
  have hM₀_sub : IsCkSubmanifold 1 Set.univ M₀ 1 :=
    hfinS ▸ isCkSubmanifold_submodule (k := (1 : ℕ∞)) le_rfl S
  have hF0 : ∀ q ∈ M₀, F q = 0 := by
    rintro _ ⟨_, rfl⟩
    simp [F]
  have hF_cd : ContDiff ℝ 1 F := contDiff_const.prodMk (contDiff_snd.pow 2)
  have h_not_nh : ¬ IsNormallyHyperbolicEquilSet F M₀ 1 := by
    intro hnh
    obtain ⟨N, hc, hN_inv, hspec⟩ := hnh.2.2 (0, 0) ⟨0, rfl⟩
    have hT_tan : geomTangentSubspace (1 : WithTop ℕ∞) M₀ (0, 0) = S :=
      geomTangentSubspace_submodule S ⟨0, rfl⟩
    rw [hT_tan] at hc
    have hN_nontriv : Nontrivial ↥N := by
      rw [← not_subsingleton_iff_nontrivial]
      intro hsub
      have htop : S = ⊤ := eq_top_of_isCompl_bot (N.eq_bot_of_subsingleton ▸ hc)
      have h01 : ((0 : ℝ), (1 : ℝ)) ∈ S := by rw [htop]; trivial
      rcases h01 with ⟨_, hx⟩
      have hsnd := congrArg Prod.snd hx
      simp at hsnd
    obtain ⟨_, hv0⟩ := exists_ne (0 : ↥N)
    have hfd : fderiv ℝ F (0, 0) = 0 := by
      have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) :=
        ((hasDerivAt_pow 2 (0 : ℝ)).comp_hasFDerivAt (0, 0)
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).congr_fderiv
          (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp)
      exact ((hasFDerivAt_const (0 : ℝ) (0, 0)).prodMk h2).fderiv
    have hmem0 : (0 : ℂ) ∈ complexifiedSpectrum ((fderiv ℝ F (0, 0)).toLinearMap.restrict hN_inv) :=
      zero_mem_complexifiedSpectrum_of_ker_ne_bot hv0 (Subtype.ext (by simp [hfd]))
    exact hspec 0 hmem0 rfl
  have hK_sub : K ⊆ M₀ := by
    rintro ⟨x, y⟩ ⟨_, hy⟩
    change y = 0 at hy
    subst hy
    exact ⟨x, rfl⟩
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_singleton
  have hK_conn : IsConnected K := (isConnected_Icc (by norm_num)).prod isConnected_singleton
  have hK_int : K ⊆ interior Λ := by
    dsimp [Λ]
    rw [interior_prod_eq, interior_Icc]
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change y = 0 at hy
    subst hy
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by norm_num, by norm_num⟩⟩
  refine ⟨hM₀_sub, hF0, hF_cd.contDiffOn, h_not_nh, hK_sub, hK_comp,
    isCompact_Icc.prod isCompact_Icc, hK_int, fun θ hθ ↦ ?_⟩
  let δ : ℝ := min θ 1 / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ θ :=
    (div_le_div_of_nonneg_right (min_le_left θ 1) (by norm_num)).trans (half_le_self hθ.le)
  let F' : ℝ × ℝ → ℝ × ℝ := fun q ↦ (0, q.2 ^ 2 + δ)
  have hF'_cd : ContDiff ℝ 1 F' := contDiff_const.prodMk ((contDiff_snd.pow 2).add contDiff_const)
  have hF'_close : IsC1CloseOn F F' Λ θ := by
    refine ⟨hθ.le, fun q _ ↦ ⟨?_, ?_⟩⟩
    · have hsub : F q - F' q = (0, -δ) := by ext <;> simp [F, F']
      rw [hsub, Prod.norm_def, norm_zero, norm_neg, Real.norm_eq_abs, abs_of_pos hδ_pos,
        max_eq_right hδ_pos.le]
      exact hδ_le
    · have hfd : fderiv ℝ F' q = fderiv ℝ F q := by
        have hF_diff : HasFDerivAt F (fderiv ℝ F q) q :=
          (hF_cd.differentiable one_ne_zero q).hasFDerivAt
        have heq : F' = fun p ↦ F p + ((0 : ℝ), δ) := by ext p <;> simp [F, F']
        rw [heq]
        exact (hF_diff.add_const ((0 : ℝ), δ)).fderiv
      rw [hfd, sub_self, norm_zero]
      exact hθ.le
  refine ⟨F', hF'_cd.contDiffOn, hF'_close, ?_⟩
  rintro ⟨M', K', Φ, hK'M', hM'_sub, hM'_loc, hdist⟩
  have hM'_inv : IsCkInvariantSubmanifold 1 Set.univ M' 1 F' :=
    hM'_loc.isCkInvariantSubmanifold_of_contDiffOn (subset_univ _) hF'_cd.contDiffOn hM'_sub
  have htan_fst : ∀ q ∈ M', ∀ w ∈ geomTangentSubspace (1 : WithTop ℕ∞) M' q, w.1 = 0 := by
    intro q hq w hw
    obtain ⟨c⟩ := hM'_sub.2.2 q hq
    have hfin : Module.finrank ℝ (geomTangentSubspace (1 : WithTop ℕ∞) M' q) = 1 :=
      c.finrank_geomTangentSubspace le_rfl
    have hF'q_mem : F' q ∈ geomTangentSubspace (1 : WithTop ℕ∞) M' q := hM'_inv.2 q hq
    have hF'q_ne : F' q ≠ 0 := by
      intro h0
      have hsnd := congrArg Prod.snd h0
      simp only [F', Prod.snd_zero] at hsnd
      nlinarith [sq_nonneg q.2]
    have hle : Submodule.span ℝ ({F' q} : Set (ℝ × ℝ)) ≤
        geomTangentSubspace (1 : WithTop ℕ∞) M' q :=
      Submodule.span_le.mpr (singleton_subset_iff.mpr hF'q_mem)
    have hfin_span : Module.finrank ℝ (Submodule.span ℝ ({F' q} : Set (ℝ × ℝ))) = 1 :=
      finrank_span_singleton hF'q_ne
    have heq : Submodule.span ℝ ({F' q} : Set (ℝ × ℝ)) =
        geomTangentSubspace (1 : WithTop ℕ∞) M' q :=
      Submodule.eq_of_le_of_finrank_eq hle (hfin_span.trans hfin.symm)
    rw [← heq, Submodule.mem_span_singleton] at hw
    rcases hw with ⟨_, rfl⟩
    simp [F']
  have hloc_const : ∀ q₀ ∈ M', ∃ W₀ : Set (ℝ × ℝ), IsOpen W₀ ∧ q₀ ∈ W₀ ∧
      ∀ q ∈ M' ∩ W₀, q.1 = q₀.1 := by
    intro q₀ hq₀
    obtain ⟨c⟩ := hM'_sub.2.2 q₀ hq₀
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp c.isOpen_U 0 c.zero_mem_U
    have hfderiv_zero : ∀ u ∈ ball (0 : Fin 1 → ℝ) ρ,
        fderivWithin ℝ (Prod.fst ∘ c.φ) (ball (0 : Fin 1 → ℝ) ρ) u = 0 := by
      intro u hu
      have hφ_at : ContDiffAt ℝ (1 : WithTop ℕ∞) c.φ u :=
        c.contDiffOn_φ.contDiffAt (c.isOpen_U.mem_nhds (hρ_sub hu))
      have hφ_diff : DifferentiableAt ℝ c.φ u := hφ_at.differentiableAt one_ne_zero
      have hcomp_diff : HasFDerivAt (Prod.fst ∘ c.φ)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ c.φ u)) u :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp u hφ_diff.hasFDerivAt
      rw [hcomp_diff.hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffOn u hu)]
      ext v
      change (fderiv ℝ c.φ u v).1 = 0
      have hq_mem : c.φ u ∈ M' := (c.image_φ ▸ ⟨u, hρ_sub hu, rfl⟩ : c.φ u ∈ M' ∩ c.W).1
      have hvel : fderiv ℝ c.φ u v ∈ geomTangentSubspace (1 : WithTop ℕ∞) M' (c.φ u) := by
        apply subset_geomTangentSubspace
        have hline_cd : ContDiff ℝ (1 : WithTop ℕ∞) (fun t : ℝ ↦ u + t • v) :=
          contDiff_const.add (contDiff_id.smul contDiff_const)
        have hline0 : (fun t : ℝ ↦ u + t • v) 0 = u := by simp
        have hopen_pre : IsOpen ((fun t : ℝ ↦ u + t • v) ⁻¹' c.U) :=
          c.isOpen_U.preimage hline_cd.continuous
        obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hopen_pre 0
          (by simpa [hline0] using hρ_sub hu)
        let σ : ℝ → ℝ := fun t ↦ t / (1 + (1 / δ₁) ^ 2 * t ^ 2)
        have hden_pos : ∀ t : ℝ, 0 < 1 + (1 / δ₁) ^ 2 * t ^ 2 := fun t ↦ by positivity
        have hσ_cd : ContDiff ℝ (1 : WithTop ℕ∞) σ :=
          ContDiff.div contDiff_id (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2)))
            fun t ↦ (hden_pos t).ne'
        have hσ_mem : ∀ t : ℝ, u + σ t • v ∈ c.U := fun t ↦ by
          apply hδ₁_sub
          rw [Metric.mem_ball, Real.dist_eq, sub_zero]
          have hsq : 0 ≤ (1 - (1 / δ₁) * |t|) ^ 2 := sq_nonneg _
          have h2 : 2 * (1 / δ₁) * |t| ≤ 1 + (1 / δ₁) ^ 2 * t ^ 2 := by
            have hsq2 : ((1 / δ₁) * |t|) ^ 2 = (1 / δ₁) ^ 2 * t ^ 2 := by rw [mul_pow, sq_abs]
            linarith
          have habs : |σ t| ≤ δ₁ / 2 := by
            dsimp [σ]
            rw [abs_div, abs_of_pos (hden_pos t), div_le_div_iff₀ (hden_pos t) (by norm_num)]
            have hmul := mul_le_mul_of_nonneg_right h2 hδ₁_pos.le
            have hcancel : 2 * (1 / δ₁) * |t| * δ₁ = 2 * |t| := by field_simp [hδ₁_pos.ne']
            linarith
          linarith
        have hσ0 : σ 0 = 0 := by simp [σ]
        have hσ_d0 : HasDerivAt σ 1 0 := by
          have hden_d : HasDerivAt (fun t : ℝ ↦ 1 + (1 / δ₁) ^ 2 * (t * t)) 0 0 := by
            have hmul : HasDerivAt (fun t : ℝ ↦ t * t) (1 * 0 + 0 * 1) 0 :=
              (hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))
            convert (hmul.const_mul ((1 / δ₁) ^ 2)).const_add (1 : ℝ) using 1
            ring
          convert (hasDerivAt_id (0 : ℝ)).div hden_d (by norm_num) using 1
          · ext t; simp [σ, sq]
          · norm_num
        refine ⟨fun t ↦ c.φ (u + σ t • v), ?_, by simp [hσ0], ?_, ?_⟩
        · have hmap : ContDiff ℝ (1 : WithTop ℕ∞) (fun t ↦ u + σ t • v) :=
            contDiff_const.add (hσ_cd.smul contDiff_const)
          exact c.contDiffOn_φ.comp_contDiff hmap hσ_mem
        · exact Eventually.of_forall fun t ↦ by
            have hmem : c.φ (u + σ t • v) ∈ M' ∩ c.W := by
              rw [← c.image_φ]
              exact ⟨u + σ t • v, hσ_mem t, rfl⟩
            exact hmem.1
        · have harg : HasDerivAt (fun t : ℝ ↦ u + σ t • v) v 0 := by
            simpa using (hσ_d0.smul_const v).const_add u
          have hφ_at0 : HasFDerivAt c.φ (fderiv ℝ c.φ u) (u + σ 0 • v) := by
            simpa [hσ0] using hφ_diff.hasFDerivAt
          simpa only [Function.comp_def] using hφ_at0.comp_hasDerivAt 0 harg
      exact htan_fst (c.φ u) hq_mem (fderiv ℝ c.φ u v) hvel
    have hconst : ∀ u ∈ ball (0 : Fin 1 → ℝ) ρ, (c.φ u).1 = q₀.1 := by
      intro u hu
      have hcd_ball : DifferentiableOn ℝ (Prod.fst ∘ c.φ) (ball (0 : Fin 1 → ℝ) ρ) :=
        fun z hz ↦ ((ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt.comp z
          ((c.contDiffOn_φ.contDiffAt (c.isOpen_U.mem_nhds (hρ_sub hz))).differentiableAt
            one_ne_zero)).differentiableWithinAt
      have heq := (convex_ball (0 : Fin 1 → ℝ) ρ).is_const_of_fderivWithin_eq_zero hcd_ball
        hfderiv_zero hu (mem_ball_self hρ_pos)
      simpa [Function.comp_def, c.φ_zero] using heq
    let W₀ : Set (ℝ × ℝ) := c.W ∩ c.ψ ⁻¹' ball (0 : Fin 1 → ℝ) ρ
    refine ⟨W₀, c.contDiffOn_ψ.continuousOn.isOpen_inter_preimage c.isOpen_W isOpen_ball,
      ⟨c.center_mem_W, by rw [mem_preimage, c.ψ_center]; exact mem_ball_self hρ_pos⟩,
      fun q hq ↦ ?_⟩
    have hq_eq : c.φ (c.ψ q) = q := c.right_inv q ⟨hq.1, hq.2.1⟩
    rw [← hq_eq]
    exact hconst (c.ψ q) hq.2.2
  have hK'_conn : IsConnected K' := Φ.isConnected_right hK_conn
  have : ConnectedSpace K' := isConnected_iff_connectedSpace.mp hK'_conn
  let pNeg : K := ⟨(-1, 0), ⟨⟨le_rfl, by norm_num⟩, rfl⟩⟩
  let pPos : K := ⟨(1, 0), ⟨⟨by norm_num, le_rfl⟩, rfl⟩⟩
  let x₀ : ℝ := (Φ pNeg : ℝ × ℝ).1
  let T : Set K' := {q : K' | (q : ℝ × ℝ).1 = x₀}
  have hT_ne : T.Nonempty := ⟨Φ pNeg, rfl⟩
  have hT_closed : IsClosed T :=
    isClosed_eq (continuous_fst.comp continuous_subtypeVal) continuous_const
  have hT_open : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    obtain ⟨W₀, hW₀_open, hqW₀, hW₀_eq⟩ := hloc_const q.val (hK'M' q.property)
    refine Filter.mem_of_superset ((hW₀_open.preimage continuous_subtypeVal).mem_nhds hqW₀)
      fun r hr ↦ ?_
    change (r : ℝ × ℝ).1 = x₀
    rw [hW₀_eq r.val ⟨hK'M' r.property, hr⟩]
    exact hq
  have hT_univ : T = Set.univ :=
    (isClopen_iff.mp ⟨hT_closed, hT_open⟩).resolve_left hT_ne.ne_empty
  have hx_eq : (Φ pPos : ℝ × ℝ).1 = x₀ := by
    have : Φ pPos ∈ T := by rw [hT_univ]; trivial
    exact this
  have hdNeg : |(Φ pNeg : ℝ × ℝ).1 - (-1)| ≤ 1 / 4 := by
    have h1 := hdist pNeg
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq] at h1
    exact h1.1
  have hdPos : |(Φ pPos : ℝ × ℝ).1 - 1| ≤ 1 / 4 := by
    have h1 := hdist pPos
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq] at h1
    exact h1.1
  rw [hx_eq] at hdPos
  have hNeg_ub : x₀ ≤ -3 / 4 := by linarith [(abs_le.mp hdNeg).2]
  have hPos_lb : 3 / 4 ≤ x₀ := by linarith [(abs_le.mp hdPos).1]
  linarith

/-- **Compiled non-degenerate joint-hypothesis witness for local Fenichel persistence** (under
standard Lean axioms): on $E = \mathbb{R} \times \mathbb{R}$, the planar fast-slow vector field
$F(s, p) = (-(1 + p + s) s, 0)$ with critical ray $M_0 = \{0\} \times (-1, \infty)$, compact
boundary-carrying segment $K = \{0\} \times [0, 1] \subseteq M_0$, and compact box
$\Lambda = [-1, 1] \times [-1/2, 2] \subseteq \Omega = \mathbb{R}^2$ jointly satisfies every
hypothesis of `Dynamics.fenichel_criticalManifold_localPersistence` with $d = 1$ and $r = 2$. -/
private theorem fenichel_localPersistence_joint_witness :
    let F : ℝ × ℝ → ℝ × ℝ := fun q ↦ (-(1 + q.2 + q.1) * q.1, 0)
    let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | (-1 : ℝ) < q.2}
    let M₀ : Set (ℝ × ℝ) := ((fun y ↦ (0 : ℝ × ℝ) + y) ''
      (LinearMap.range (LinearMap.inr ℝ ℝ ℝ) : Set (ℝ × ℝ))) ∩ U
    let K : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1
    let Λ : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) 2
    1 ≤ (2 : ℕ) ∧
      IsOpen (Set.univ : Set (ℝ × ℝ)) ∧
      IsCompact Λ ∧
      Λ ⊆ Set.univ ∧
      ContDiffOn ℝ 2 F Set.univ ∧
      IsCkSubmanifold 2 Set.univ M₀ 1 ∧
      IsNormallyHyperbolicEquilSet F M₀ 1 ∧
      K ⊆ M₀ ∧
      IsCompact K ∧
      K ⊆ interior Λ := by
  intro F U M₀ K Λ
  let S : Submodule ℝ (ℝ × ℝ) := LinearMap.range (LinearMap.inr ℝ ℝ ℝ)
  have hfinS : Module.finrank ℝ S = 1 := by
    rw [LinearMap.finrank_range_of_inj LinearMap.inr_injective, Module.finrank_self]
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_snd
  have hM₀_sub : IsCkSubmanifold 2 Set.univ M₀ 1 := by
    have hM₀_fr : IsCkSubmanifold 2 Set.univ M₀ (Module.finrank ℝ S) :=
      ((isCkSubmanifold_submodule (k := (2 : ℕ∞)) (by norm_num) S).add_const 0).inter_open
        hU_open
    rw [hfinS] at hM₀_fr
    exact hM₀_fr
  have hF_cd : ContDiff ℝ 2 F :=
    (((contDiff_const.add contDiff_snd).add contDiff_fst).neg.mul contDiff_fst).prodMk
      contDiff_const
  have hM₀_nh : IsNormallyHyperbolicEquilSet F M₀ 1 :=
    isNormallyHyperbolicEquilSet_verticalAxis_witness (c := 1)
  have hK_sub : K ⊆ M₀ := by
    rintro ⟨s, p⟩ ⟨hs, hp⟩
    change s = 0 at hs
    subst hs
    refine ⟨⟨(0, p), ⟨p, rfl⟩, by simp⟩, ?_⟩
    change (-1 : ℝ) < p
    linarith [hp.1]
  have hK_int : K ⊆ interior Λ := by
    dsimp [Λ]
    rw [interior_prod_eq, interior_Icc, interior_Icc]
    rintro ⟨s, p⟩ ⟨hs, hp⟩
    change s = 0 at hs
    subst hs
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [hp.1], by linarith [hp.2]⟩⟩
  exact ⟨by norm_num, isOpen_univ, isCompact_Icc.prod isCompact_Icc, subset_univ _,
    hF_cd.contDiffOn, hM₀_sub, hM₀_nh, hK_sub, isCompact_singleton.prod isCompact_Icc, hK_int⟩

end CompanionWitnesses

end Dynamics
