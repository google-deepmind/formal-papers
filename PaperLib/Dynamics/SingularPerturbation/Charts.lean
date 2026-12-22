module

public import PaperLib.Dynamics.SingularPerturbation.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.ContDiff.Operations

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Singular Perturbation Time Rescaling, Partial-Graph Topology, and $C^k$ Submanifold Charts

Time-rescaling equivalences, partial-graph homeomorphisms and topological invariants, $C^k$
submanifold charts, tangency PDE characterizations of $C^k$-invariance, and reduced-solution
lifting for slow-fast systems on $E_f \times E_s$:

1. **Time-rescaling equivalence (`Dynamics.hasDerivAt_slowFastField_iff_slowFastRescale`)**:
   exact equivalence between slow-time solutions of `Dynamics.slowFastField` and fast-time
   solutions of `Dynamics.slowFastRescale` under $t = \epsilon \tau$ ($\epsilon \neq 0$).
2. **Partial-graph topology (`Dynamics.partialGraphHomeomorph`,
   `Dynamics.partialGraphHomeomorphBetween`, `Dynamics.isCompact_partialGraphSet`,
   `Dynamics.isSimplyConnected_partialGraphSet_iff`)**: homeomorphism of $\Gamma_V(h)$ with its
   base $V$, preservation of compactness and simple connectedness, and homeomorphism between
   partial graphs over a common base.
3. **$C^k$ partial-graph submanifold charts and invariance PDEs
   (`Dynamics.partialGraphSubmanifoldChart`, `Dynamics.isCkSubmanifold_partialGraphSet`,
   `Dynamics.mem_geomTangentSubspace_partialGraphSet_iff`,
   `Dynamics.isCkInvariantSubmanifold_partialGraphSet_iff`,
   `Dynamics.isCkInvariantSubmanifold_slowFastField_iff`,
   `Dynamics.isCkInvariantSubmanifold_slowFastRescale_iff`)**: explicit $C^k$ charts for partial
   graphs over finite-dimensional slow spaces $E_s$, tangent-graph identification, and equivalence
   between $C^k$-invariance and `Dynamics.invarianceResidualPDE`.
4. **Reduced-solution lifting (`Dynamics.hasDerivAt_lift_of_invarianceResidualPDE`)**: lifting any
   reduced slow-time trajectory onto an exact full-system trajectory on $\Gamma_{V_s}(h(\cdot,
   \epsilon))$.

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Dynamics.hasDerivAt_slowFastField_iff_slowFastRescale`: exact slow/fast time-rescaling
  equivalence.
* `Dynamics.partialGraphHomeomorph`, `Dynamics.partialGraphHomeomorphBetween`,
  `Dynamics.isCompact_partialGraphSet`, `Dynamics.isSimplyConnected_partialGraphSet_iff`:
  topological properties of partial graphs.
* `Dynamics.partialGraphSubmanifoldChart`, `Dynamics.isCkSubmanifold_partialGraphSet`,
  `Dynamics.mem_geomTangentSubspace_partialGraphSet_iff`,
  `Dynamics.isCkInvariantSubmanifold_partialGraphSet_iff`,
  `Dynamics.isCkInvariantSubmanifold_slowFastField_iff`,
  `Dynamics.isCkInvariantSubmanifold_slowFastRescale_iff`,
  `Dynamics.hasDerivAt_lift_of_invarianceResidualPDE`: $C^k$ submanifold charts, invariance PDE
  equivalences, and reduced-solution lifting.

## References

* Ludovic Righetti, Jonas Buchli, Auke J. Ijspeert, *Slow-fast dynamics of strongly coupled
  adaptive frequency oscillators*, arXiv:2108.07423 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Set Filter Topology Metric

/-! ### Partial-graph topology and homeomorphisms -/

section PartialGraphTopology

variable {Ef Es : Type*} [TopologicalSpace Ef] [TopologicalSpace Es]

/-- Homeomorphism between a base subset $V_s \subseteq E_s$ and the partial graph
$\Gamma_{V_s}(h) \subseteq E_f \times E_s$ for any map $h \colon E_s \to E_f$ continuous on
$V_s$. -/
def partialGraphHomeomorph {Vs : Set Es} {h : Es → Ef} (hh : ContinuousOn h Vs) :
    Vs ≃ₜ partialGraphSet Vs h where
  toFun y := ⟨(h y.val, y.val), y.property, rfl⟩
  invFun p := ⟨p.val.2, p.property.1⟩
  left_inv _ := rfl
  right_inv p := by
    ext
    · exact p.property.2.symm
    · rfl
  continuous_toFun :=
    (hh.domRestrict.prodMk continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_snd.comp continuous_subtypeVal).subtype_mk _

/-- Forward evaluation of `Dynamics.partialGraphHomeomorph`. -/
@[simp, grind =]
lemma partialGraphHomeomorph_apply {Vs : Set Es} {h : Es → Ef} (hh : ContinuousOn h Vs)
    (y : Vs) :
    ((partialGraphHomeomorph hh y : partialGraphSet Vs h) : Ef × Es) = (h y.val, y.val) :=
  rfl

/-- Inverse evaluation of `Dynamics.partialGraphHomeomorph`. -/
@[simp, grind =]
lemma partialGraphHomeomorph_symm_apply {Vs : Set Es} {h : Es → Ef} (hh : ContinuousOn h Vs)
    (p : partialGraphSet Vs h) :
    ((partialGraphHomeomorph hh).symm p : Es) = p.val.2 :=
  rfl

/-- Homeomorphism between two partial graphs $\Gamma_{V_s}(h_0)$ and $\Gamma_{V_s}(h_1)$ over the
same base $V_s$ when both maps are continuous on $V_s$. -/
def partialGraphHomeomorphBetween {Vs : Set Es} {h0 h1 : Es → Ef}
    (hh0 : ContinuousOn h0 Vs) (hh1 : ContinuousOn h1 Vs) :
    partialGraphSet Vs h0 ≃ₜ partialGraphSet Vs h1 :=
  (partialGraphHomeomorph hh0).symm.trans (partialGraphHomeomorph hh1)

/-- Forward evaluation of `Dynamics.partialGraphHomeomorphBetween`. -/
@[simp, grind =]
lemma partialGraphHomeomorphBetween_apply {Vs : Set Es} {h0 h1 : Es → Ef}
    (hh0 : ContinuousOn h0 Vs) (hh1 : ContinuousOn h1 Vs) (p : partialGraphSet Vs h0) :
    ((partialGraphHomeomorphBetween hh0 hh1 p : partialGraphSet Vs h1) : Ef × Es) =
      (h1 p.val.2, p.val.2) :=
  rfl

/-- Inverse evaluation of `Dynamics.partialGraphHomeomorphBetween`. -/
@[simp, grind =]
lemma partialGraphHomeomorphBetween_symm_apply {Vs : Set Es} {h0 h1 : Es → Ef}
    (hh0 : ContinuousOn h0 Vs) (hh1 : ContinuousOn h1 Vs) (q : partialGraphSet Vs h1) :
    (((partialGraphHomeomorphBetween hh0 hh1).symm q : partialGraphSet Vs h0) : Ef × Es) =
      (h0 q.val.2, q.val.2) :=
  rfl

/-- The partial graph of a continuous map over a compact base set $K_s$ is compact. -/
theorem isCompact_partialGraphSet {Ks : Set Es} {h : Es → Ef}
    (hKs : IsCompact Ks) (hh : ContinuousOn h Ks) :
    IsCompact (partialGraphSet Ks h) := by
  have heq : partialGraphSet Ks h = (fun y : Es ↦ (h y, y)) '' Ks := by
    ext ⟨x, y⟩
    simp only [mem_partialGraphSet_iff, mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨hy, hx⟩ ↦ ⟨y, hy, hx.symm, rfl⟩, fun ⟨y', hy', hx, hy⟩ ↦ ⟨hy ▸ hy', hy ▸ hx.symm⟩⟩
  rw [heq]
  exact hKs.image_of_continuousOn (hh.prodMk continuousOn_id)

/-- A partial graph $\Gamma_{V_s}(h)$ of a continuous map is simply connected if and only if its
base $V_s$ is simply connected. -/
theorem isSimplyConnected_partialGraphSet_iff {Vs : Set Es} {h : Es → Ef}
    (hh : ContinuousOn h Vs) :
    IsSimplyConnected (partialGraphSet Vs h) ↔ IsSimplyConnected Vs :=
  ((partialGraphHomeomorph hh).toHomotopyEquiv.simplyConnectedSpace_iff).symm

end PartialGraphTopology

/-! ### Time rescaling, partial-graph $C^k$ charts, and trajectory lifting -/

section RescalingAndCharts

variable {Ef Es : Type*} [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
  [NormedAddCommGroup Es] [NormedSpace ℝ Es]

/-- **Time-rescaling equivalence** ($t = \epsilon \tau$, $\epsilon \neq 0$): a trajectory
$s \mapsto (x(s), y(s))$ solves the slow-time ODE `Dynamics.slowFastField f g ε` at
$t = \epsilon \tau$ if and only if $\tau' \mapsto (x(\epsilon \tau'), y(\epsilon \tau'))$
solves the fast-time ODE `Dynamics.slowFastRescale f g ε` at $\tau$. -/
theorem hasDerivAt_slowFastField_iff_slowFastRescale {f : Ef → Es → ℝ → Ef}
    {g : Ef → Es → ℝ → Es} {x : ℝ → Ef} {y : ℝ → Es} {ε τ : ℝ} (hε : ε ≠ 0) :
    HasDerivAt (fun t ↦ (x t, y t)) (slowFastField f g ε (x (ε * τ), y (ε * τ))) (ε * τ) ↔
      HasDerivAt (fun s ↦ (x (ε * s), y (ε * s)))
        (slowFastRescale f g ε (x (ε * τ), y (ε * τ))) τ := by
  have hmul : HasDerivAt (fun s : ℝ ↦ ε * s) ε τ := by
    simpa only [mul_one] using (hasDerivAt_id' τ).const_mul ε
  have hderiv_scale :
      ε • slowFastField f g ε (x (ε * τ), y (ε * τ)) =
        slowFastRescale f g ε (x (ε * τ), y (ε * τ)) := by
    simp only [slowFastField_apply, slowFastRescale_apply, Prod.smul_mk, smul_smul,
      mul_inv_cancel₀ hε, one_smul]
  constructor
  · intro ht
    rw [← hderiv_scale]
    exact ht.scomp τ hmul
  · intro hτ
    let a : ℝ → Ef × Es := fun s ↦ (x (ε * s), y (ε * s))
    have hinv : HasDerivAt (fun t : ℝ ↦ ε⁻¹ * t) ε⁻¹ (ε * τ) := by
      simpa only [mul_one] using (hasDerivAt_id' (ε * τ)).const_mul ε⁻¹
    have ha_at : HasDerivAt a (slowFastRescale f g ε (x (ε * τ), y (ε * τ))) (ε⁻¹ * (ε * τ)) := by
      simpa only [inv_mul_cancel_left₀ hε] using hτ
    have hcomp := ha_at.scomp (ε * τ) hinv
    change HasDerivAt (fun t ↦ a (ε⁻¹ * t)) _ _ at hcomp
    have hfun : (fun t ↦ a (ε⁻¹ * t)) = fun t ↦ (x t, y t) := by
      ext t <;> simp [a, mul_inv_cancel_left₀ hε]
    have hscl : ε⁻¹ • slowFastRescale f g ε (x (ε * τ), y (ε * τ)) =
        slowFastField f g ε (x (ε * τ), y (ε * τ)) := by
      simp only [slowFastRescale_apply, slowFastField_apply, Prod.smul_mk, smul_smul,
        inv_mul_cancel₀ hε, one_smul]
    rwa [hfun, hscl] at hcomp

/-- Local $C^k$ submanifold chart for the partial graph $\Gamma_{V_s}(h)$ inside
$U_f \times V_s$ centered at $(h(y), y)$ when $E_s$ is finite-dimensional. -/
noncomputable def partialGraphSubmanifoldChart [FiniteDimensional ℝ Es] {k : ℕ∞}
    {Uf : Set Ef} {Vs : Set Es} {h : Es → Ef} (hUf : IsOpen Uf) (hVs : IsOpen Vs)
    (hh : ContDiffOn ℝ k h Vs) (hh_mem : ∀ y ∈ Vs, h y ∈ Uf) {y : Es} (hy : y ∈ Vs) :
    SubmanifoldChart k (Uf ×ˢ Vs) (partialGraphSet Vs h) (Module.finrank ℝ Es) (h y, y) :=
  let e : Es ≃L[ℝ] (Fin (Module.finrank ℝ Es) → ℝ) :=
    (Module.finBasis ℝ Es).equivFun.toContinuousLinearEquiv
  let param : (Fin (Module.finrank ℝ Es) → ℝ) → Es := fun u ↦ y + e.symm u
  let Uloc : Set (Fin (Module.finrank ℝ Es) → ℝ) := param ⁻¹' Vs
  have hparam_cont : Continuous param := continuous_const.add e.symm.continuous
  have hparam_cd : ContDiff ℝ k param := ContDiff.add contDiff_const e.symm.contDiff
  { U := Uloc
    W := Uf ×ˢ Vs
    φ := fun u ↦ (h (param u), param u)
    ψ := fun p ↦ e (p.2 - y)
    isOpen_U := hVs.preimage hparam_cont
    zero_mem_U := by simpa [Uloc, param] using hy
    isOpen_W := hUf.prod hVs
    center_mem_W := ⟨hh_mem y hy, hy⟩
    W_subset := Subset.rfl
    contDiffOn_φ :=
      (hh.comp hparam_cd.contDiffOn (fun u hu ↦ hu)).prodMk hparam_cd.contDiffOn
    φ_zero := by simp [param]
    contDiffOn_ψ := (e.contDiff.comp (ContDiff.sub contDiff_snd contDiff_const)).contDiffOn
    ψ_center := by simp
    image_φ := by
      ext ⟨x', y'⟩
      simp only [mem_image, mem_inter_iff, mem_partialGraphSet_iff, mem_prod, Prod.mk.injEq]
      constructor
      · rintro ⟨u, hu, rfl, rfl⟩
        exact ⟨⟨hu, rfl⟩, hh_mem (param u) hu, hu⟩
      · rintro ⟨⟨hy', rfl⟩, -, -⟩
        refine ⟨e (y' - y), ?_, ?_, ?_⟩
        · simpa [Uloc, param] using hy'
        · simp [param]
        · simp [param]
    left_inv := fun u _ ↦ by simp [param]
    right_inv := fun ⟨x', y'⟩ hmem ↦ by
      rcases hmem with ⟨⟨_, hx'⟩, -, -⟩
      dsimp only at hx' ⊢
      ext
      · simp [param, hx']
      · simp [param] }

/-- When $E_s$ is finite-dimensional, $1 \le k$, $U_f$ and $V_s$ are open, $h \in C^k(V_s)$, and
$h(V_s) \subseteq U_f$, the partial graph $\Gamma_{V_s}(h)$ is a $C^k$ submanifold of
$U_f \times V_s$ of dimension $\dim_{\mathbb{R}} E_s$. -/
theorem isCkSubmanifold_partialGraphSet [FiniteDimensional ℝ Es] {k : ℕ∞} (hk : 1 ≤ k)
    {Uf : Set Ef} {Vs : Set Es} {h : Es → Ef} (hUf : IsOpen Uf) (hVs : IsOpen Vs)
    (hh : ContDiffOn ℝ k h Vs) (hh_mem : ∀ y ∈ Vs, h y ∈ Uf) :
    IsCkSubmanifold k (Uf ×ˢ Vs) (partialGraphSet Vs h) (Module.finrank ℝ Es) := by
  refine ⟨hk, fun ⟨x, y⟩ ⟨hy, hx⟩ ↦ ⟨hx ▸ hh_mem y hy, hy⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨hy, hx⟩
  dsimp only at hy hx
  subst hx
  exact ⟨partialGraphSubmanifoldChart hUf hVs hh hh_mem hy⟩

private lemma range_fderiv_partialGraph_param {D : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] (e : Es ≃L[ℝ] D) {Vs : Set Es} {h : Es → Ef}
    (hVs : IsOpen Vs) (hh : ContDiffOn ℝ 1 h Vs) {y : Es} (hy : y ∈ Vs) :
    LinearMap.range (fderiv ℝ (fun u : D ↦ (h (y + e.symm u), y + e.symm u)) 0).toLinearMap =
      LinearMap.range ((fderiv ℝ h y).prod (ContinuousLinearMap.id ℝ Es)).toLinearMap := by
  have he_fderiv : HasFDerivAt (fun u : D ↦ y + e.symm u) (e.symm : D →L[ℝ] Es) 0 :=
    ((hasFDerivAt_const y (0 : D)).add e.symm.hasFDerivAt).congr_fderiv (zero_add _)
  have hh_diff : DifferentiableAt ℝ h y :=
    (hh.contDiffAt (hVs.mem_nhds hy)).differentiableAt one_ne_zero
  have hh_at : HasFDerivAt h (fderiv ℝ h y) (y + e.symm 0) := by
    simpa using hh_diff.hasFDerivAt
  have hcomp : HasFDerivAt (fun u : D ↦ h (y + e.symm u))
      ((fderiv ℝ h y).comp (e.symm : D →L[ℝ] Es)) 0 :=
    HasFDerivAt.comp (f := fun u : D ↦ y + e.symm u) 0 hh_at he_fderiv
  have hφ_fderiv := hcomp.prodMk he_fderiv
  rw [hφ_fderiv.fderiv]
  ext ⟨w₁, w₂⟩
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨u, rfl, rfl⟩
    exact ⟨e.symm u, rfl, rfl⟩
  · rintro ⟨v, rfl, rfl⟩
    exact ⟨e v, congr_arg (fderiv ℝ h y) (e.symm_apply_apply v), e.symm_apply_apply v⟩

/-- Tangent-graph characterization for $\Gamma_{V_s}(h)$: at every $y \in V_s$,
$w \in T_{(h(y), y)}^{(1)} \Gamma_{V_s}(h) \iff w_1 = \mathrm{d}h_y(w_2)$. -/
theorem mem_geomTangentSubspace_partialGraphSet_iff [FiniteDimensional ℝ Es] {k : ℕ∞}
    (hk : 1 ≤ k) {Uf : Set Ef} {Vs : Set Es} {h : Es → Ef} (hUf : IsOpen Uf) (hVs : IsOpen Vs)
    (hh : ContDiffOn ℝ k h Vs) (hh_mem : ∀ y ∈ Vs, h y ∈ Uf) {y : Es} (hy : y ∈ Vs)
    {w : Ef × Es} :
    w ∈ geomTangentSubspace (1 : WithTop ℕ∞) (partialGraphSet Vs h) (h y, y) ↔
      w.1 = fderiv ℝ h y w.2 := by
  have hk' : (1 : WithTop ℕ∞) ≤ k := by exact_mod_cast hk
  have hcd1 : ContDiffOn ℝ 1 h Vs := hh.of_le hk'
  have htan :=
    (partialGraphSubmanifoldChart hUf hVs hh hh_mem hy).geomTangentSubspace_eq_range_fderiv_φ hk
  dsimp only [partialGraphSubmanifoldChart] at htan
  have hrange := range_fderiv_partialGraph_param
    (Module.finBasis ℝ Es).equivFun.toContinuousLinearEquiv hVs hcd1 hy
  rw [htan, hrange, LinearMap.mem_range]
  rcases w with ⟨w₁, w₂⟩
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, Prod.mk.injEq]
  exact ⟨fun ⟨u, hu1, hu2⟩ ↦ by rw [← hu1, hu2], fun hw ↦ ⟨w₂, hw.symm, rfl⟩⟩

/-- **Partial-graph $C^k$-invariance PDE**: for $1 \le k$ and a $C^k$ map $h \colon V_s \to U_f$
over finite-dimensional $E_s$, $\Gamma_{V_s}(h)$ is $C^k$-invariant in $U_f \times V_s$ under
$v = (v_1, v_2)$ if and only if $v_1(h(y), y) = \mathrm{d}h_y(v_2(h(y), y))$ for all $y \in V_s$. -/
theorem isCkInvariantSubmanifold_partialGraphSet_iff [FiniteDimensional ℝ Es] {k : ℕ∞}
    (hk : 1 ≤ k) {Uf : Set Ef} {Vs : Set Es} {h : Es → Ef} (hUf : IsOpen Uf) (hVs : IsOpen Vs)
    (hh : ContDiffOn ℝ k h Vs) (hh_mem : ∀ y ∈ Vs, h y ∈ Uf) (v : Ef × Es → Ef × Es) :
    IsCkInvariantSubmanifold k (Uf ×ˢ Vs) (partialGraphSet Vs h) (Module.finrank ℝ Es) v ↔
      ∀ y ∈ Vs, (v (h y, y)).1 = fderiv ℝ h y (v (h y, y)).2 := by
  rw [isCkInvariantSubmanifold_iff]
  refine ⟨fun ⟨_, hinv⟩ y hy ↦ ?_,
    fun hpde ↦ ⟨isCkSubmanifold_partialGraphSet hk hUf hVs hh hh_mem, ?_⟩⟩
  · exact (mem_geomTangentSubspace_partialGraphSet_iff hk hUf hVs hh hh_mem hy).mp
      (hinv (h y, y) ⟨hy, rfl⟩)
  · rintro ⟨x, y⟩ ⟨hy, hx⟩
    dsimp only at hy hx
    subst hx
    exact (mem_geomTangentSubspace_partialGraphSet_iff hk hUf hVs hh hh_mem hy).mpr (hpde y hy)

/-- Slow-timescale invariance characterization for `Dynamics.slowFastField f g ε` ($\epsilon \ne 0$)
on the partial graph $\Gamma_{V_s}(h(\cdot, \epsilon))$. -/
theorem isCkInvariantSubmanifold_slowFastField_iff [FiniteDimensional ℝ Es] {k : ℕ∞}
    (hk : 1 ≤ k) {Uf : Set Ef} {Vs : Set Es} {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {h : Es → ℝ → Ef} (hUf : IsOpen Uf) (hVs : IsOpen Vs) {ε : ℝ} (hε : ε ≠ 0)
    (hh : ContDiffOn ℝ k (fun y ↦ h y ε) Vs) (hh_mem : ∀ y ∈ Vs, h y ε ∈ Uf) :
    IsCkInvariantSubmanifold k (Uf ×ˢ Vs) (partialGraphSet Vs (fun y ↦ h y ε))
        (Module.finrank ℝ Es) (slowFastField f g ε) ↔
      ∀ y ∈ Vs, invarianceResidualPDE f g h y ε = 0 := by
  rw [isCkInvariantSubmanifold_partialGraphSet_iff hk hUf hVs hh hh_mem]
  refine forall₂_congr fun y _ ↦ ?_
  simp only [slowFastField_apply, invarianceResidualPDE_eq_zero_iff]
  constructor
  · intro heq
    have hmul := congrArg (fun u : Ef ↦ ε • u) heq
    rw [smul_smul, mul_inv_cancel₀ hε, one_smul] at hmul
    exact hmul.symm
  · intro heq
    have hmul := congrArg (fun u : Ef ↦ ε⁻¹ • u) heq
    rw [smul_smul, inv_mul_cancel₀ hε, one_smul] at hmul
    exact hmul.symm

/-- Fast-timescale invariance characterization for `Dynamics.slowFastRescale f g ε` (all
$\epsilon \in \mathbb{R}$) on the partial graph $\Gamma_{V_s}(h(\cdot, \epsilon))$. -/
theorem isCkInvariantSubmanifold_slowFastRescale_iff [FiniteDimensional ℝ Es] {k : ℕ∞}
    (hk : 1 ≤ k) {Uf : Set Ef} {Vs : Set Es} {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {h : Es → ℝ → Ef} (hUf : IsOpen Uf) (hVs : IsOpen Vs) (ε : ℝ)
    (hh : ContDiffOn ℝ k (fun y ↦ h y ε) Vs) (hh_mem : ∀ y ∈ Vs, h y ε ∈ Uf) :
    IsCkInvariantSubmanifold k (Uf ×ˢ Vs) (partialGraphSet Vs (fun y ↦ h y ε))
        (Module.finrank ℝ Es) (slowFastRescale f g ε) ↔
      ∀ y ∈ Vs, invarianceResidualPDE f g h y ε = 0 := by
  rw [isCkInvariantSubmanifold_partialGraphSet_iff hk hUf hVs hh hh_mem]
  refine forall₂_congr fun y _ ↦ ?_
  simp only [slowFastRescale_apply, invarianceResidualPDE_eq_zero_iff, map_smul]
  exact eq_comm

/-- **Reduced-solution lifting**: if $t \mapsto y(t)$ solves the reduced ODE
$\dot y(t) = g(h(y(t), \epsilon), y(t), \epsilon)$ at $t$ and the invariance PDE holds at
$(y(t), \epsilon)$ with $\epsilon \ne 0$, then $s \mapsto (h(y(s), \epsilon), y(s))$ solves
the full slow-timescale ODE `Dynamics.slowFastField f g ε` at $t$. -/
theorem hasDerivAt_lift_of_invarianceResidualPDE {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {h : Es → ℝ → Ef} {y : ℝ → Es} {ε t : ℝ} (hε : ε ≠ 0)
    (hh_diff : DifferentiableAt ℝ (fun y' ↦ h y' ε) (y t))
    (hpde : invarianceResidualPDE f g h (y t) ε = 0)
    (hy : HasDerivAt y (g (h (y t) ε) (y t) ε) t) :
    HasDerivAt (fun s ↦ (h (y s) ε, y s))
      (slowFastField f g ε (h (y t) ε, y t)) t := by
  have hx : HasDerivAt (fun s ↦ h (y s) ε)
      (fderiv ℝ (fun y' ↦ h y' ε) (y t) (g (h (y t) ε) (y t) ε)) t :=
    hh_diff.hasFDerivAt.comp_hasDerivAt t hy
  have hpde' : ε • fderiv ℝ (fun y' ↦ h y' ε) (y t) (g (h (y t) ε) (y t) ε) =
      f (h (y t) ε) (y t) ε :=
    invarianceResidualPDE_eq_zero_iff.mp hpde
  have hdiv : fderiv ℝ (fun y' ↦ h y' ε) (y t) (g (h (y t) ε) (y t) ε) =
      ε⁻¹ • f (h (y t) ε) (y t) ε := by
    have := congrArg (fun u : Ef ↦ ε⁻¹ • u) hpde'
    rwa [smul_smul, inv_mul_cancel₀ hε, one_smul] at this
  exact (hdiv ▸ hx).prodMk hy

end RescalingAndCharts

end Dynamics
