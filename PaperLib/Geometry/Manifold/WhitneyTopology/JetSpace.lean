module

public import PaperLib.Geometry.Manifold.JetBundle.HigherOrder

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno

/-!
# Higher-Order Jet Spaces and Their Canonical Topology

Global construction of the total $r$-jet space
$J^r(M, N) := \bigsqcup_{x \in M} J_x^r(M, N)$ of smooth maps between finite-dimensional
boundaryless real manifolds, its source, target, and truncation projections, $r$-jet extensions
$j^r f : M \to J^r(M, N)$, local coordinate charts into
$E \times \prod_{k = 0}^r \mathrm{Multilin}_k(E; F)$, and the canonical manifold-chart topology
on $J^r(M, N)$.

Built directly on `PaperLib.Geometry.Manifold.JetBundle.HigherOrder` (`Manifold.JetAt`,
`Manifold.jetAt`, `Manifold.jetAtTarget`, `Manifold.hasSameJetAt_iff_extend`,
`Manifold.contDiffAt_writtenInExtend`) and `TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno`
(`Filter.Tendsto.taylorComp`).

## Main declarations

- `Manifold.JetSpace`, `Manifold.jetSource`, `Manifold.jetTarget`, `Manifold.jetProj`,
  `Manifold.jetExt`, `Manifold.jetExt_eq_iff`, `Manifold.jetExt_surjective`,
  `Manifold.jetExt_eq_of_eventuallyEq`, `Manifold.jetTrunc`, `Manifold.jetTrunc_jetExt`,
  `Manifold.jetTrunc_refl`, `Manifold.jetTrunc_comp`.
- `Manifold.JetCoordSpace`, `Manifold.jetChartDomain`, `Manifold.jetChartCoord`,
  `Manifold.jetChartCoord_injective`, `Manifold.jetChartCoord_jetTrunc`,
  `Manifold.jetChartOpen`.
- `Manifold.instTopologicalSpaceJetSpace`, `Manifold.isOpen_jetChartOpen`,
  `Manifold.isOpen_jetChartDomain`, `Manifold.isEmbedding_jetChartCoord`,
  `Manifold.isOpen_iff_forall_mem_jetChartOpen`, `Manifold.mem_nhds_jetSpace_iff`.
- `Manifold.continuous_jetSource`, `Manifold.continuous_jetTarget`, `Manifold.continuous_jetProj`,
  `Manifold.continuous_jetTrunc`, `Manifold.continuous_jetExt`, `Manifold.t2Space_jetSpace`.
- Concrete witnesses on `ℝ → ℝ`: `Manifold.jetExt_two_zero_ne_id_at_zero`,
  `Manifold.jetExt_two_zero_ne_sq_at_zero`, `Manifold.jetExt_two_id_ne_sq_at_zero`,
  `Manifold.jetTrunc_two_one_zero_eq_sq_at_zero`.

## References

* Shunsuke Ichiki, *Non-density of $C^0$-stable mappings on non-compact manifolds*,
  arXiv:2301.01553 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

namespace Manifold

/-! ### Total $r$-jet space, projections, extensions, and truncations -/

section BasicDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (IM : ModelWithCorners ℝ E H)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] (IN : ModelWithCorners ℝ F G)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  (N : Type*) [TopologicalSpace N] [ChartedSpace G N]

/-- The total space $J^r(M, N) := \bigsqcup_{x \in M} J_x^r(M, N)$ of $r$-jets of smooth maps
from $M$ to $N$. -/
abbrev JetSpace (r : ℕ) : Type _ :=
  Σ x : M, JetAt IM IN (M := M) (N := N) r x

end BasicDefs

section ProjectionsAndExt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {IN : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- The source projection $\alpha : J^r(M, N) \to M$, returning the basepoint of an $r$-jet. -/
@[expose]
def jetSource {r : ℕ} (j : JetSpace IM IN M N r) : M :=
  j.1

/-- Defining formula for `Manifold.jetSource`. -/
theorem jetSource_def {r : ℕ} (j : JetSpace IM IN M N r) : jetSource j = j.1 := rfl

/-- The target projection $\beta : J^r(M, N) \to N$, returning the target point of an $r$-jet. -/
@[expose]
def jetTarget [FiniteDimensional ℝ F] [IsManifold IN ∞ N] [T2Space N]
    {r : ℕ} (j : JetSpace IM IN M N r) : N :=
  jetAtTarget j.2

/-- Defining formula for `Manifold.jetTarget`. -/
theorem jetTarget_def [FiniteDimensional ℝ F] [IsManifold IN ∞ N] [T2Space N]
    {r : ℕ} (j : JetSpace IM IN M N r) : jetTarget j = jetAtTarget j.2 := rfl

/-- The source-target projection $(\alpha, \beta) : J^r(M, N) \to M \times N$. -/
@[expose]
def jetProj [FiniteDimensional ℝ F] [IsManifold IN ∞ N] [T2Space N]
    {r : ℕ} (j : JetSpace IM IN M N r) : M × N :=
  (jetSource j, jetTarget j)

/-- Defining formula for `Manifold.jetProj`. -/
theorem jetProj_def [FiniteDimensional ℝ F] [IsManifold IN ∞ N] [T2Space N]
    {r : ℕ} (j : JetSpace IM IN M N r) : jetProj j = (jetSource j, jetTarget j) := rfl

@[simp]
theorem jetProj_fst [FiniteDimensional ℝ F] [IsManifold IN ∞ N] [T2Space N]
    {r : ℕ} (j : JetSpace IM IN M N r) : (jetProj j).1 = jetSource j := rfl

@[simp]
theorem jetProj_snd [FiniteDimensional ℝ F] [IsManifold IN ∞ N] [T2Space N]
    {r : ℕ} (j : JetSpace IM IN M N r) : (jetProj j).2 = jetTarget j := rfl

/-- The $r$-jet extension $j^r f : M \to J^r(M, N)$ of a smooth map $f \in C^\infty(M, N)$. -/
@[expose]
def jetExt (IM : ModelWithCorners ℝ E H) (IN : ModelWithCorners ℝ F G)
    (r : ℕ) (f : C^∞⟮IM, M; IN, N⟯) (x : M) : JetSpace IM IN M N r :=
  ⟨x, jetAt IM IN r x f⟩

/-- Defining formula for `Manifold.jetExt`. -/
theorem jetExt_def (IM : ModelWithCorners ℝ E H) (IN : ModelWithCorners ℝ F G)
    (r : ℕ) (f : C^∞⟮IM, M; IN, N⟯) (x : M) :
    jetExt IM IN r f x = ⟨x, jetAt IM IN r x f⟩ := rfl

@[simp]
theorem jetSource_jetExt (r : ℕ) (f : C^∞⟮IM, M; IN, N⟯) (x : M) :
    jetSource (jetExt IM IN r f x) = x := rfl

@[simp]
theorem jetTarget_jetExt [FiniteDimensional ℝ F] [IsManifold IN ∞ N] [T2Space N]
    (r : ℕ) (f : C^∞⟮IM, M; IN, N⟯) (x : M) :
    jetTarget (jetExt IM IN r f x) = f x := rfl

@[simp]
theorem jetProj_jetExt [FiniteDimensional ℝ F] [IsManifold IN ∞ N] [T2Space N]
    (r : ℕ) (f : C^∞⟮IM, M; IN, N⟯) (x : M) :
    jetProj (jetExt IM IN r f x) = (x, f x) := rfl

@[simp]
theorem jetExt_eq_iff {r : ℕ} {f g : C^∞⟮IM, M; IN, N⟯} {x y : M} :
    jetExt IM IN r f x = jetExt IM IN r g y ↔
      x = y ∧ HasSameJetAt IM IN r x f g := by
  constructor
  · intro h
    have hxy : x = y := congrArg jetSource h
    subst hxy
    refine ⟨rfl, (jetAt_eq_iff (IM := IM) (IN := IN)).mp ?_⟩
    exact eq_of_heq (Sigma.mk.inj h).2
  · rintro ⟨rfl, hjet⟩
    exact Sigma.ext rfl (heq_of_eq ((jetAt_eq_iff (IM := IM) (IN := IN)).mpr hjet))

/-- Every element of `JetSpace IM IN M N r` is realized as `jetExt IM IN r f x` for some smooth
map `f` and source point `x`. -/
theorem jetExt_surjective {r : ℕ} (j : JetSpace IM IN M N r) :
    ∃ (f : C^∞⟮IM, M; IN, N⟯) (x : M), jetExt IM IN r f x = j := by
  rcases j with ⟨x, q⟩
  refine Quotient.inductionOn q fun f ↦ ⟨f, x, rfl⟩

/-- If two smooth maps agree on a neighborhood of `x`, they have the same `r`-jet at `x`. -/
theorem jetExt_eq_of_eventuallyEq {r : ℕ} {f g : C^∞⟮IM, M; IN, N⟯} {x : M}
    (hfg : (f : M → N) =ᶠ[𝓝 x] g) :
    jetExt IM IN r f x = jetExt IM IN r g x := by
  refine jetExt_eq_iff.mpr ⟨rfl, (hasSameJetAt_def IM IN r x f g).mpr fun γ hγ h0 ↦ ?_⟩
  refine (hasCurveContact_def IN r (⇑f ∘ γ) (⇑g ∘ γ)).mpr fun φ _ k _ ↦ ?_
  have hγ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), f (γ t) = g (γ t) :=
    hfg.comp_tendsto (h0 ▸ hγ.continuous.continuousAt)
  have hsub_ev : (φ ∘ ⇑f ∘ γ - φ ∘ ⇑g ∘ γ) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [hγ_ev] with t ht
    simp [ht]
  have hiter : iteratedDeriv k (φ ∘ ⇑f ∘ γ - φ ∘ ⇑g ∘ γ) 0 = iteratedDeriv k (0 : ℝ → ℝ) 0 := by
    rw [iteratedDeriv, iteratedDeriv, (hsub_ev.iteratedFDeriv ℝ k).eq_of_nhds]
  rw [hiter]
  simp

/-- Monotonicity of `HasSameJetAt` in the jet order: matching `r`-jets imply matching `s`-jets
for `s ≤ r`. -/
theorem hasSameJetAt_of_le {r s : ℕ} (hrs : s ≤ r) {x : M} {f g : M → N}
    (h : HasSameJetAt IM IN r x f g) : HasSameJetAt IM IN s x f g := by
  rw [hasSameJetAt_def] at h ⊢
  intro γ hγ h0
  have hγ' := h γ hγ h0
  rw [hasCurveContact_def] at hγ' ⊢
  exact fun φ hφ k hk ↦ hγ' φ hφ k (hk.trans hrs)

/-- The jet truncation map $\pi_s^r : J^r(M, N) \to J^s(M, N)$ for $s \le r$. -/
@[expose]
def jetTrunc {r s : ℕ} (hrs : s ≤ r) (j : JetSpace IM IN M N r) :
    JetSpace IM IN M N s :=
  ⟨j.1, Quotient.lift (fun f : C^∞⟮IM, M; IN, N⟯ ↦ jetAt IM IN s j.1 f)
    (fun _ _ h ↦ jetAt_eq_iff.mpr (hasSameJetAt_of_le hrs h)) j.2⟩

/-- Defining formula for `Manifold.jetTrunc`. -/
theorem jetTrunc_def {r s : ℕ} (hrs : s ≤ r) (j : JetSpace IM IN M N r) :
    jetTrunc hrs j =
      ⟨j.1, Quotient.lift (fun f : C^∞⟮IM, M; IN, N⟯ ↦ jetAt IM IN s j.1 f)
        (fun _ _ h ↦ jetAt_eq_iff.mpr (hasSameJetAt_of_le hrs h)) j.2⟩ := rfl

@[simp]
theorem jetTrunc_jetExt {r s : ℕ} (hrs : s ≤ r) (f : C^∞⟮IM, M; IN, N⟯) (x : M) :
    jetTrunc hrs (jetExt IM IN r f x) = jetExt IM IN s f x := rfl

@[simp]
theorem jetSource_jetTrunc {r s : ℕ} (hrs : s ≤ r) (j : JetSpace IM IN M N r) :
    jetSource (jetTrunc hrs j) = jetSource j := rfl

@[simp]
theorem jetTarget_jetTrunc [FiniteDimensional ℝ F] [IsManifold IN ∞ N] [T2Space N]
    {r s : ℕ} (hrs : s ≤ r) (j : JetSpace IM IN M N r) :
    jetTarget (jetTrunc hrs j) = jetTarget j := by
  obtain ⟨f, x, rfl⟩ := jetExt_surjective j
  rfl

@[simp]
theorem jetProj_jetTrunc [FiniteDimensional ℝ F] [IsManifold IN ∞ N] [T2Space N]
    {r s : ℕ} (hrs : s ≤ r) (j : JetSpace IM IN M N r) :
    jetProj (jetTrunc hrs j) = jetProj j := by
  obtain ⟨f, x, rfl⟩ := jetExt_surjective j
  rfl

@[simp]
theorem jetTrunc_refl {r : ℕ} (j : JetSpace IM IN M N r) :
    jetTrunc (le_refl r) j = j := by
  obtain ⟨f, x, rfl⟩ := jetExt_surjective j
  rfl

/-- Functoriality of jet truncation: truncating from order `r` to `s` and then to `t` equals
truncating directly from order `r` to `t`. -/
theorem jetTrunc_comp {r s t : ℕ} (hst : t ≤ s) (hrs : s ≤ r) (j : JetSpace IM IN M N r) :
    jetTrunc hst (jetTrunc hrs j) = jetTrunc (hst.trans hrs) j := by
  obtain ⟨f, x, rfl⟩ := jetExt_surjective j
  rfl

end ProjectionsAndExt

/-! ### Local coordinate representation of $r$-jets -/

section ChartCoordinates

/-- The local coordinate model space $E \times \prod_{k = 0}^r \mathrm{Multilin}_k(E; F)$
for $r$-jets of maps between manifolds modelled on `E` and `F`. -/
abbrev JetCoordSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℕ) : Type _ :=
  E × ((k : Fin (r + 1)) → (E [×(k : ℕ)]→L[ℝ] F))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {IN : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- The chart domain $J^r(U, V) := (\alpha, \beta)^{-1}(U \times V)$ in $J^r(M, N)$ associated
to charts $e$ on $M$ and $e'$ on $N$. -/
@[expose]
def jetChartDomain [FiniteDimensional ℝ F] [IsManifold IN ∞ N] [T2Space N]
    {r : ℕ} (e : OpenPartialHomeomorph M H) (e' : OpenPartialHomeomorph N G) :
    Set (JetSpace IM IN M N r) :=
  jetProj ⁻¹' (e.source ×ˢ e'.source)

/-- Defining formula for `Manifold.jetChartDomain`. -/
theorem jetChartDomain_def [FiniteDimensional ℝ F] [IsManifold IN ∞ N] [T2Space N]
    {r : ℕ} (e : OpenPartialHomeomorph M H) (e' : OpenPartialHomeomorph N G) :
    jetChartDomain (IM := IM) (IN := IN) (r := r) e e' =
      jetProj ⁻¹' (e.source ×ˢ e'.source) := rfl

@[simp]
theorem mem_jetChartDomain_iff [FiniteDimensional ℝ F] [IsManifold IN ∞ N] [T2Space N]
    {r : ℕ} {e : OpenPartialHomeomorph M H} {e' : OpenPartialHomeomorph N G}
    {j : JetSpace IM IN M N r} :
    j ∈ jetChartDomain e e' ↔ jetSource j ∈ e.source ∧ jetTarget j ∈ e'.source := Iff.rfl

theorem jetExt_mem_jetChartDomain_iff [FiniteDimensional ℝ F] [IsManifold IN ∞ N] [T2Space N]
    {r : ℕ} {e : OpenPartialHomeomorph M H} {e' : OpenPartialHomeomorph N G}
    {f : C^∞⟮IM, M; IN, N⟯} {x : M} :
    jetExt IM IN r f x ∈ jetChartDomain e e' ↔ x ∈ e.source ∧ f x ∈ e'.source := Iff.rfl

section CoordMap

variable [FiniteDimensional ℝ E] [IM.Boundaryless]
  [FiniteDimensional ℝ F] [IN.Boundaryless] [IsManifold IN ∞ N] [T2Space N]

/-- Well-definedness of chart iterated derivatives on `r`-jets within a chart domain. -/
private theorem iteratedFDeriv_writtenInExtend_eq_of_hasSameJetAt {r : ℕ}
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    {e' : OpenPartialHomeomorph N G} (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N)
    {x : M} (hx : x ∈ e.source) {f g : C^∞⟮IM, M; IN, N⟯}
    (hfg : HasSameJetAt IM IN r x f g) (hfx : f x ∈ e'.source) :
    (fun k : Fin (r + 1) ↦
      iteratedFDeriv ℝ k (e'.extend IN ∘ f ∘ (e.extend IM).symm) (e.extend IM x)) =
    (fun k : Fin (r + 1) ↦
      iteratedFDeriv ℝ k (e'.extend IN ∘ g ∘ (e.extend IM).symm) (e.extend IM x)) := by
  have hch := (hasSameJetAt_iff_extend f.contMDiff g.contMDiff he hx he' hfx).mp hfg
  funext k
  exact hch.2 k (Nat.le_of_lt_succ k.isLt)

/-- The chart coordinate map on `jetChartDomain e e'`, sending an `r`-jet `j_x^r f` to
`(e.extend IM x, fun k ↦ iteratedFDeriv ℝ k (e'.extend IN ∘ f ∘ (e.extend IM).symm)
(e.extend IM x))` in `JetCoordSpace E F r`. -/
noncomputable def jetChartCoord {r : ℕ} {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) {e' : OpenPartialHomeomorph N G}
    (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N)
    (j : jetChartDomain (IM := IM) (IN := IN) (r := r) e e') : JetCoordSpace E F r :=
  (e.extend IM (jetSource j.val),
    Quotient.lift (fun (f : C^∞⟮IM, M; IN, N⟯) ↦
      fun k : Fin (r + 1) ↦
        @dite _ (f (jetSource j.val) ∈ e'.source) (Classical.propDecidable _)
          (fun _ ↦ iteratedFDeriv ℝ k (e'.extend IN ∘ f ∘ (e.extend IM).symm)
            (e.extend IM (jetSource j.val)))
          (fun _ ↦ 0))
      (fun f g (hfg : HasSameJetAt IM IN r (jetSource j.val) f g) ↦ by
        have hfx : f (jetSource j.val) = g (jetSource j.val) := eq_at_of_hasSameJetAt hfg
        funext k
        by_cases hm : f (jetSource j.val) ∈ e'.source
        · have hgm : g (jetSource j.val) ∈ e'.source := hfx ▸ hm
          rw [dite_eq_left hm, dite_eq_left hgm]
          exact congrFun
            (iteratedFDeriv_writtenInExtend_eq_of_hasSameJetAt he he' j.property.1 hfg hm) k
        · have hgm : g (jetSource j.val) ∉ e'.source := hfx ▸ hm
          rw [dite_eq_right hm, dite_eq_right hgm])
      j.val.2)

/-- Defining formula for `Manifold.jetChartCoord` on an `r`-jet extension `jetExt IM IN r f x`. -/
theorem jetChartCoord_jetExt {r : ℕ} {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) {e' : OpenPartialHomeomorph N G}
    (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N) {f : C^∞⟮IM, M; IN, N⟯} {x : M}
    (hj : jetExt IM IN r f x ∈ jetChartDomain e e') :
    jetChartCoord he he' ⟨jetExt IM IN r f x, hj⟩ =
      (e.extend IM x, fun k : Fin (r + 1) ↦
        iteratedFDeriv ℝ k (e'.extend IN ∘ f ∘ (e.extend IM).symm) (e.extend IM x)) := by
  have hfx : f x ∈ e'.source := (jetExt_mem_jetChartDomain_iff.mp hj).2
  refine Prod.ext rfl ?_
  funext k
  change @dite _ (f x ∈ e'.source) (Classical.propDecidable _)
    (fun _ ↦ iteratedFDeriv ℝ k (e'.extend IN ∘ f ∘ (e.extend IM).symm) (e.extend IM x))
    (fun _ ↦ 0) = _
  rw [dite_eq_left hfx]

/-- First coordinate of `jetChartCoord` on an `r`-jet extension `jetExt IM IN r f x`. -/
theorem jetChartCoord_jetExt_fst {r : ℕ} {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) {e' : OpenPartialHomeomorph N G}
    (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N) {f : C^∞⟮IM, M; IN, N⟯} {x : M}
    (hj : jetExt IM IN r f x ∈ jetChartDomain e e') :
    (jetChartCoord he he' ⟨jetExt IM IN r f x, hj⟩).1 = e.extend IM x :=
  congrArg Prod.fst (jetChartCoord_jetExt he he' hj)

@[simp]
theorem jetChartCoord_jetExt_snd {r : ℕ} {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) {e' : OpenPartialHomeomorph N G}
    (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N) {f : C^∞⟮IM, M; IN, N⟯} {x : M}
    (hj : jetExt IM IN r f x ∈ jetChartDomain e e') (k : Fin (r + 1)) :
    (jetChartCoord he he' ⟨jetExt IM IN r f x, hj⟩).2 k =
      iteratedFDeriv ℝ k (e'.extend IN ∘ f ∘ (e.extend IM).symm) (e.extend IM x) :=
  congrFun (congrArg Prod.snd (jetChartCoord_jetExt he he' hj)) k

@[simp]
theorem jetChartCoord_fst {r : ℕ} {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) {e' : OpenPartialHomeomorph N G}
    (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N)
    (j : jetChartDomain (IM := IM) (IN := IN) (r := r) e e') :
    (jetChartCoord he he' j).1 = e.extend IM (jetSource j.val) := by
  rcases j with ⟨j, hj⟩
  obtain ⟨f, x, rfl⟩ := jetExt_surjective j
  exact jetChartCoord_jetExt_fst he he' hj

/-- The 0-th multilinear jet coordinate recovers the target point in the target chart `e'`. -/
theorem jetChartCoord_zero_apply {r : ℕ} {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) {e' : OpenPartialHomeomorph N G}
    (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N)
    (j : jetChartDomain (IM := IM) (IN := IN) (r := r) e e') (v : Fin 0 → E) :
    (jetChartCoord he he' j).2 0 v = e'.extend IN (jetTarget j.val) := by
  rcases j with ⟨j, hj⟩
  obtain ⟨f, x, rfl⟩ := jetExt_surjective j
  have hx : x ∈ e.source := (jetExt_mem_jetChartDomain_iff.mp hj).1
  rw [jetChartCoord_jetExt_snd he he' hj 0, jetTarget_jetExt]
  change iteratedFDeriv ℝ 0 (e'.extend IN ∘ f ∘ (e.extend IM).symm) (e.extend IM x) v =
    e'.extend IN (f x)
  rw [iteratedFDeriv_zero_apply, Function.comp_apply, Function.comp_apply, e.extend_left_inv hx]

/-- The 0-th multilinear coordinate of `jetExt IM IN r f x` equals `e'.extend IN (f x)`. -/
theorem jetChartCoord_jetExt_zero_apply {r : ℕ} {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) {e' : OpenPartialHomeomorph N G}
    (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N) {f : C^∞⟮IM, M; IN, N⟯} {x : M}
    (hj : jetExt IM IN r f x ∈ jetChartDomain e e') :
    (jetChartCoord he he' ⟨jetExt IM IN r f x, hj⟩).2 0 Fin.elim0 = e'.extend IN (f x) :=
  jetChartCoord_zero_apply he he' ⟨jetExt IM IN r f x, hj⟩ Fin.elim0

/-- The 1st multilinear coordinate of `jetExt IM IN r f x` recovers the chart Fréchet derivative.
-/
theorem jetChartCoord_jetExt_one_apply {r : ℕ} (hr : 1 ≤ r) {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) {e' : OpenPartialHomeomorph N G}
    (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N) {f : C^∞⟮IM, M; IN, N⟯} {x : M}
    (hj : jetExt IM IN r f x ∈ jetChartDomain e e') (v : Fin 1 → E) :
    (jetChartCoord he he' ⟨jetExt IM IN r f x, hj⟩).2 ⟨1, Nat.lt_succ_of_le hr⟩ v =
      fderiv ℝ (e'.extend IN ∘ f ∘ (e.extend IM).symm) (e.extend IM x) (v 0) := by
  rw [jetChartCoord_jetExt_snd he he' hj ⟨1, Nat.lt_succ_of_le hr⟩]
  exact iteratedFDeriv_one_apply _

/-- The 2nd multilinear coordinate of `jetExt IM IN r f x` recovers the second chart Fréchet
derivative. -/
theorem jetChartCoord_jetExt_two_apply {r : ℕ} (hr : 2 ≤ r) {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) {e' : OpenPartialHomeomorph N G}
    (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N) {f : C^∞⟮IM, M; IN, N⟯} {x : M}
    (hj : jetExt IM IN r f x ∈ jetChartDomain e e') (v : Fin 2 → E) :
    (jetChartCoord he he' ⟨jetExt IM IN r f x, hj⟩).2 ⟨2, Nat.lt_succ_of_le hr⟩ v =
      fderiv ℝ (fderiv ℝ (e'.extend IN ∘ f ∘ (e.extend IM).symm)) (e.extend IM x) (v 0) (v 1) := by
  rw [jetChartCoord_jetExt_snd he he' hj ⟨2, Nat.lt_succ_of_le hr⟩]
  exact iteratedFDeriv_two_apply _ _ _

/-- The chart coordinate map `jetChartCoord he he'` is injective on `jetChartDomain e e'`. -/
theorem jetChartCoord_injective {r : ℕ} {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) {e' : OpenPartialHomeomorph N G}
    (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N) :
    Function.Injective (jetChartCoord (IM := IM) (IN := IN) (r := r) he he') := by
  rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ h
  obtain ⟨f₁, x₁, rfl⟩ := jetExt_surjective j₁
  obtain ⟨f₂, x₂, rfl⟩ := jetExt_surjective j₂
  have hx₁ : x₁ ∈ e.source := (jetExt_mem_jetChartDomain_iff.mp hj₁).1
  have hfx₁ : f₁ x₁ ∈ e'.source := (jetExt_mem_jetChartDomain_iff.mp hj₁).2
  have hx₂ : x₂ ∈ e.source := (jetExt_mem_jetChartDomain_iff.mp hj₂).1
  have hfx₂ : f₂ x₂ ∈ e'.source := (jetExt_mem_jetChartDomain_iff.mp hj₂).2
  have h1 : e.extend IM x₁ = e.extend IM x₂ := by
    simpa only [jetChartCoord_jetExt_fst] using congrArg Prod.fst h
  have hx : x₁ = x₂ := by
    have hinv := congrArg (e.extend IM).symm h1
    rwa [e.extend_left_inv hx₁, e.extend_left_inv hx₂] at hinv
  subst hx
  have h0 : e'.extend IN (f₁ x₁) = e'.extend IN (f₂ x₁) := by
    have hz := congrArg (fun p : JetCoordSpace E F r ↦ p.2 0 Fin.elim0) h
    simpa only [jetChartCoord_jetExt_zero_apply] using hz
  have hfx : f₁ x₁ = f₂ x₁ := by
    have hinv := congrArg (e'.extend IN).symm h0
    rwa [e'.extend_left_inv hfx₁, e'.extend_left_inv hfx₂] at hinv
  refine Subtype.ext (jetExt_eq_iff.mpr ⟨rfl, ?_⟩)
  refine (hasSameJetAt_iff_extend f₁.contMDiff f₂.contMDiff he hx₁ he' hfx₁).mpr ⟨hfx, ?_⟩
  intro k hk
  have hk_eq := congrArg (fun p : JetCoordSpace E F r ↦ p.2 ⟨k, Nat.lt_succ_of_le hk⟩) h
  simpa only [jetChartCoord_jetExt_snd] using hk_eq

/-- Compatibility of `jetChartCoord` with jet truncation `jetTrunc`. -/
theorem jetChartCoord_jetTrunc {r s : ℕ} (hrs : s ≤ r) {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) {e' : OpenPartialHomeomorph N G}
    (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N)
    (j : jetChartDomain (IM := IM) (IN := IN) (r := r) e e') :
    jetChartCoord he he' ⟨jetTrunc hrs j.val, by
        rw [mem_jetChartDomain_iff, jetSource_jetTrunc, jetTarget_jetTrunc]
        exact mem_jetChartDomain_iff.mp j.property⟩ =
      ((jetChartCoord he he' j).1, fun k : Fin (s + 1) ↦
        (jetChartCoord he he' j).2 (Fin.castLE (Nat.succ_le_succ hrs) k)) := by
  rcases j with ⟨j, hj⟩
  obtain ⟨f, x, rfl⟩ := jetExt_surjective j
  refine Prod.ext ?_ ?_
  · simp [jetTrunc_jetExt]
  · funext k
    simp [jetTrunc_jetExt]

/-- The subset of `JetSpace IM IN M N r` corresponding to `W ⊆ JetCoordSpace E F r` in the chart
`(e, e')`. -/
@[expose]
def jetChartOpen {r : ℕ} {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) {e' : OpenPartialHomeomorph N G}
    (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N) (W : Set (JetCoordSpace E F r)) :
    Set (JetSpace IM IN M N r) :=
  { j | ∃ hj : j ∈ jetChartDomain e e', jetChartCoord he he' ⟨j, hj⟩ ∈ W }

/-- Defining formula for `Manifold.jetChartOpen`. -/
theorem jetChartOpen_def {r : ℕ} {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) {e' : OpenPartialHomeomorph N G}
    (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N) (W : Set (JetCoordSpace E F r)) :
    jetChartOpen (IM := IM) (IN := IN) he he' W =
      { j | ∃ hj : j ∈ jetChartDomain e e', jetChartCoord he he' ⟨j, hj⟩ ∈ W } := rfl

@[simp]
theorem mem_jetChartOpen_iff {r : ℕ} {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) {e' : OpenPartialHomeomorph N G}
    (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N) {W : Set (JetCoordSpace E F r)}
    {j : JetSpace IM IN M N r} :
    j ∈ jetChartOpen (IM := IM) (IN := IN) he he' W ↔
      ∃ hj : j ∈ jetChartDomain e e', jetChartCoord he he' ⟨j, hj⟩ ∈ W := Iff.rfl

/-- Characterization of membership of an `r`-jet extension `jetExt IM IN r f x` in
`jetChartOpen he he' W`. -/
theorem jetExt_mem_jetChartOpen_iff {r : ℕ} {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) {e' : OpenPartialHomeomorph N G}
    (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N) {W : Set (JetCoordSpace E F r)}
    {f : C^∞⟮IM, M; IN, N⟯} {x : M} :
    jetExt IM IN r f x ∈ jetChartOpen he he' W ↔
      (x ∈ e.source ∧ f x ∈ e'.source) ∧
        ((e.extend IM x, fun k : Fin (r + 1) ↦
          iteratedFDeriv ℝ k (e'.extend IN ∘ f ∘ (e.extend IM).symm) (e.extend IM x)) ∈ W) := by
  simp only [mem_jetChartOpen_iff, jetExt_mem_jetChartDomain_iff, jetChartCoord_jetExt,
    exists_prop]

/-- The chart-open set associated to `Set.univ` equals the full chart domain `jetChartDomain e e'`.
-/
theorem jetChartOpen_univ {r : ℕ} {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) {e' : OpenPartialHomeomorph N G}
    (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N) :
    jetChartOpen (IM := IM) (IN := IN) (r := r) he he' Set.univ = jetChartDomain e e' := by
  ext j
  simp

end CoordMap

end ChartCoordinates

/-! ### Canonical topology on `JetSpace` via Faà di Bruno chart transitions -/

section JetSpaceTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {IN : ModelWithCorners ℝ F G} [IN.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold IN ∞ N] [T2Space N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Evaluation of the 0-th multilinear coordinate at `Fin.elim0` is continuous on
`JetCoordSpace E F r`. -/
private theorem continuous_jetCoordEvalZero (r : ℕ) :
    Continuous (fun p : JetCoordSpace E F r ↦ p.2 0 Fin.elim0) := by
  have h1 : Continuous (fun p : JetCoordSpace E F r ↦ p.2 0) :=
    (continuous_apply (0 : Fin (r + 1))).comp continuous_snd
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ E) F Fin.elim0).continuous.comp h1

/-- The chart transition formula expressing `jetChartCoord he₁ he₁'` in terms of
`jetChartCoord he₂ he₂'` on the overlap, built via iterated Faà di Bruno composition. -/
private noncomputable def jetCoordTransition {r : ℕ}
    {e₁ e₂ : OpenPartialHomeomorph M H} {e₁' e₂' : OpenPartialHomeomorph N G}
    (p : JetCoordSpace E F r) : JetCoordSpace E F r :=
  let τ : E → E := IM.extendCoordChange e₂ e₁
  let σ : E → E := IM.extendCoordChange e₁ e₂
  let φ : F → F := IN.extendCoordChange e₂' e₁'
  let x₁ : E := τ p.1
  let y₂ : F := p.2 0 Fin.elim0
  let pSeries : FormalMultilinearSeries ℝ E F := fun k ↦
    if hk : k < r + 1 then p.2 ⟨k, hk⟩ else 0
  let mid : FormalMultilinearSeries ℝ E F :=
    (ftaylorSeries ℝ φ y₂).taylorComp pSeries
  (x₁, fun k : Fin (r + 1) ↦ (mid.taylorComp (ftaylorSeries ℝ σ x₁)) k)

/-- Exact identity relating `jetChartCoord he₁ he₁'` to `jetCoordTransition` applied to
`jetChartCoord he₂ he₂'` on the chart overlap. -/
private theorem jetChartCoord_eq_transition {r : ℕ}
    {e₁ e₂ : OpenPartialHomeomorph M H}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas IM ∞ M) (he₂ : e₂ ∈ IsManifold.maximalAtlas IM ∞ M)
    {e₁' e₂' : OpenPartialHomeomorph N G}
    (he₁' : e₁' ∈ IsManifold.maximalAtlas IN ∞ N) (he₂' : e₂' ∈ IsManifold.maximalAtlas IN ∞ N)
    {j : JetSpace IM IN M N r}
    (hj₁ : j ∈ jetChartDomain e₁ e₁') (hj₂ : j ∈ jetChartDomain e₂ e₂') :
    jetChartCoord he₁ he₁' ⟨j, hj₁⟩ =
      jetCoordTransition (IM := IM) (IN := IN) (e₁ := e₁) (e₂ := e₂) (e₁' := e₁') (e₂' := e₂')
        (jetChartCoord he₂ he₂' ⟨j, hj₂⟩) := by
  obtain ⟨f, x, rfl⟩ := jetExt_surjective j
  have hx₁ : x ∈ e₁.source := (jetExt_mem_jetChartDomain_iff.mp hj₁).1
  have hfx₁ : f x ∈ e₁'.source := (jetExt_mem_jetChartDomain_iff.mp hj₁).2
  have hx₂ : x ∈ e₂.source := (jetExt_mem_jetChartDomain_iff.mp hj₂).1
  have hfx₂ : f x ∈ e₂'.source := (jetExt_mem_jetChartDomain_iff.mp hj₂).2
  let τ : E → E := IM.extendCoordChange e₂ e₁
  let σ : E → E := IM.extendCoordChange e₁ e₂
  let φ : F → F := IN.extendCoordChange e₂' e₁'
  let Φ₁ : E → F := e₁'.extend IN ∘ f ∘ (e₁.extend IM).symm
  let Φ₂ : E → F := e₂'.extend IN ∘ f ∘ (e₂.extend IM).symm
  have hτx : τ (e₂.extend IM x) = e₁.extend IM x := by
    change e₁.extend IM ((e₂.extend IM).symm (e₂.extend IM x)) = e₁.extend IM x
    rw [e₂.extend_left_inv hx₂]
  have hσx : σ (e₁.extend IM x) = e₂.extend IM x := by
    change e₂.extend IM ((e₁.extend IM).symm (e₁.extend IM x)) = e₂.extend IM x
    rw [e₁.extend_left_inv hx₁]
  have hΦ₂x : Φ₂ (e₂.extend IM x) = e₂'.extend IN (f x) := by
    simp only [Φ₂, Function.comp_apply, e₂.extend_left_inv hx₂]
  refine Prod.ext ?_ ?_
  · rw [jetChartCoord_jetExt_fst]
    exact hτx.symm
  funext k
  have hk_le : (k : ℕ) ≤ r := Nat.le_of_lt_succ k.isLt
  have hσ_cd : ContDiffAt ℝ ∞ σ (e₁.extend IM x) := by
    have h := IM.contDiffWithinAt_extendCoordChange' he₁ he₂ hx₁ hx₂
    rwa [IM.range_eq_univ, contDiffWithinAt_univ] at h
  have hφ_cd : ContDiffAt ℝ ∞ φ (e₂'.extend IN (f x)) := by
    have h := IN.contDiffWithinAt_extendCoordChange' he₂' he₁' hfx₂ hfx₁
    rwa [IN.range_eq_univ, contDiffWithinAt_univ] at h
  have hΦ₂_cd : ContDiffAt ℝ ∞ Φ₂ (e₂.extend IM x) :=
    contDiffAt_writtenInExtend (f.contMDiff x) he₂ hx₂ he₂' hfx₂
  have hφΦ₂_cd : ContDiffAt ℝ ∞ (φ ∘ Φ₂) (e₂.extend IM x) :=
    (hΦ₂x.symm ▸ hφ_cd).comp (e₂.extend IM x) hΦ₂_cd
  have h_ev : Φ₁ =ᶠ[𝓝 (e₁.extend IM x)] (φ ∘ Φ₂) ∘ σ := by
    have h1 : (e₁.extend IM).symm ⁻¹' (e₁.source ∩ e₂.source) ∈ 𝓝 (e₁.extend IM x) :=
      e₁.extend_preimage_mem_nhds hx₁
        ((e₁.open_source.inter e₂.open_source).mem_nhds ⟨hx₁, hx₂⟩)
    have h2 : (f ∘ (e₁.extend IM).symm) ⁻¹' e₂'.source ∈ 𝓝 (e₁.extend IM x) := by
      have hf_cont : ContinuousAt f x := f.contMDiff.continuous.continuousAt
      have he1_cont : ContinuousAt (e₁.extend IM).symm (e₁.extend IM x) :=
        e₁.continuousAt_extend_symm hx₁
      have hcomp_cont : ContinuousAt (f ∘ (e₁.extend IM).symm) (e₁.extend IM x) :=
        ContinuousAt.comp (by rwa [e₁.extend_left_inv hx₁]) he1_cont
      exact hcomp_cont.preimage_mem_nhds (by
        rw [Function.comp_apply, e₁.extend_left_inv hx₁]
        exact e₂'.open_source.mem_nhds hfx₂)
    filter_upwards [h1, h2] with z hz1 hz2
    simp only [Φ₁, Φ₂, φ, σ, Function.comp_apply, ModelWithCorners.extendCoordChange,
      PartialEquiv.trans_apply]
    have hz_e2 : (e₁.extend IM).symm z ∈ e₂.source := hz1.2
    rw [e₂.extend_left_inv hz_e2]
    have hfz_e2' : f ((e₁.extend IM).symm z) ∈ e₂'.source := hz2
    rw [e₂'.extend_left_inv hfz_e2']
  have hcomp_eq : iteratedFDeriv ℝ k Φ₁ (e₁.extend IM x) =
      ((ftaylorSeries ℝ (φ ∘ Φ₂) (e₂.extend IM x)).taylorComp
        (ftaylorSeries ℝ σ (e₁.extend IM x))) k := by
    rw [(h_ev.iteratedFDeriv ℝ k).eq_of_nhds,
      iteratedFDeriv_comp (hσx.symm ▸ hφΦ₂_cd) hσ_cd (by simp), hσx]
  rw [jetChartCoord_jetExt_snd, hcomp_eq]
  change ((ftaylorSeries ℝ (φ ∘ Φ₂) (e₂.extend IM x)).taylorComp
      (ftaylorSeries ℝ σ (e₁.extend IM x))) k = _
  simp only [jetCoordTransition, jetChartCoord_jetExt_fst, jetChartCoord_jetExt_zero_apply]
  have hτx' : IM.extendCoordChange e₂ e₁ (e₂.extend IM x) = e₁.extend IM x := hτx
  rw [hτx']
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hc_le : c.length ≤ r := c.length_le.trans hk_le
  have hmid : ftaylorSeries ℝ (φ ∘ Φ₂) (e₂.extend IM x) c.length =
      ((ftaylorSeries ℝ φ (e₂'.extend IN (f x))).taylorComp (fun m ↦
        if hm : m < r + 1 then
          (jetChartCoord he₂ he₂' ⟨jetExt IM IN r f x, hj₂⟩).2 ⟨m, hm⟩
        else 0)) c.length := by
    change iteratedFDeriv ℝ c.length (φ ∘ Φ₂) (e₂.extend IM x) = _
    rw [iteratedFDeriv_comp (hΦ₂x.symm ▸ hφ_cd) hΦ₂_cd (by simp), hΦ₂x]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hparts : (fun i ↦ ftaylorSeries ℝ Φ₂ (e₂.extend IM x) (d.partSize i)) =
        (fun i ↦ if hm : d.partSize i < r + 1 then
          (jetChartCoord he₂ he₂' ⟨jetExt IM IN r f x, hj₂⟩).2 ⟨d.partSize i, hm⟩ else 0) := by
      funext i
      have hdi : d.partSize i < r + 1 := Nat.lt_succ_of_le ((d.partSize_le i).trans hc_le)
      simp only [ftaylorSeries, hdi, ↓reduceDIte, jetChartCoord_jetExt_snd, Φ₂]
    exact congrArg
      (d.compAlongOrderedFinpartition (ftaylorSeries ℝ φ (e₂'.extend IN (f x)) d.length)) hparts
  exact congrArg (fun T ↦ c.compAlongOrderedFinpartition T
    (fun i ↦ ftaylorSeries ℝ σ (e₁.extend IM x) (c.partSize i))) hmid

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold IN ∞ N] [T2Space N] in
/-- Continuity of the coordinate transition map `jetCoordTransition` at every point in the
overlap domain. -/
private theorem continuousAt_jetCoordTransition {r : ℕ}
    {e₁ e₂ : OpenPartialHomeomorph M H}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas IM ∞ M) (he₂ : e₂ ∈ IsManifold.maximalAtlas IM ∞ M)
    {e₁' e₂' : OpenPartialHomeomorph N G}
    (he₁' : e₁' ∈ IsManifold.maximalAtlas IN ∞ N) (he₂' : e₂' ∈ IsManifold.maximalAtlas IN ∞ N)
    {p : JetCoordSpace E F r}
    (hp₁ : p.1 ∈ (IM.extendCoordChange e₂ e₁).source)
    (hp₂ : p.2 0 Fin.elim0 ∈ (IN.extendCoordChange e₂' e₁').source) :
    ContinuousAt
      (jetCoordTransition (IM := IM) (IN := IN) (e₁ := e₁) (e₂ := e₂) (e₁' := e₁') (e₂' := e₂'))
      p := by
  let τ : E → E := IM.extendCoordChange e₂ e₁
  let σ : E → E := IM.extendCoordChange e₁ e₂
  let φ : F → F := IN.extendCoordChange e₂' e₁'
  have hτ_cd : ContDiffAt ℝ ∞ τ p.1 := by
    have h := IM.contDiffWithinAt_extendCoordChange he₂ he₁ hp₁
    rwa [IM.range_eq_univ, contDiffWithinAt_univ] at h
  have hσ_mem : τ p.1 ∈ (IM.extendCoordChange e₁ e₂).source :=
    (IM.extendCoordChange e₂ e₁).map_source hp₁
  have hσ_cd : ContDiffAt ℝ ∞ σ (τ p.1) := by
    have h := IM.contDiffWithinAt_extendCoordChange he₁ he₂ hσ_mem
    rwa [IM.range_eq_univ, contDiffWithinAt_univ] at h
  have hφ_cd : ContDiffAt ℝ ∞ φ (p.2 0 Fin.elim0) := by
    have h := IN.contDiffWithinAt_extendCoordChange he₂' he₁' hp₂
    rwa [IN.range_eq_univ, contDiffWithinAt_univ] at h
  have hτ_cont : ContinuousAt (fun q : JetCoordSpace E F r ↦ τ q.1) p :=
    hτ_cd.continuousAt.comp continuousAt_fst
  have hy_cont : ContinuousAt (fun q : JetCoordSpace E F r ↦ q.2 0 Fin.elim0) p :=
    (continuous_jetCoordEvalZero (E := E) (F := F) r).continuousAt
  refine ContinuousAt.prodMk hτ_cont ?_
  rw [continuousAt_pi]
  intro k
  refine Filter.Tendsto.taylorComp (l := 𝓝 p) (m := (k : ℕ)) ?_ ?_
  · intro m hm
    refine Filter.Tendsto.taylorComp (l := 𝓝 p) (m := m) ?_ ?_
    · intro l _
      exact (hφ_cd.continuousAt_iteratedFDeriv (k := l) (by simp)).tendsto.comp hy_cont.tendsto
    · intro l _ hlm
      have hlt : l < r + 1 := Nat.lt_succ_of_le ((hlm.trans hm).trans (Nat.le_of_lt_succ k.isLt))
      have hcont : ContinuousAt (fun q : JetCoordSpace E F r ↦ q.2 ⟨l, hlt⟩) p :=
        ((continuous_apply (⟨l, hlt⟩ : Fin (r + 1))).comp continuous_snd).continuousAt
      simpa only [hlt, ↓reduceDIte] using hcont.tendsto
  · intro m _ _
    exact (hσ_cd.continuousAt_iteratedFDeriv (k := m) (by simp)).tendsto.comp hτ_cont.tendsto

/-- For any two maximal-atlas chart pairs `(e₁, e₁')` and `(e₂, e₂')` and any open set
`W ⊆ JetCoordSpace E F r`, the preimage of `jetChartOpen he₁ he₁' W` in `jetChartDomain e₂ e₂'`
is open in the topology induced by `jetChartCoord he₂ he₂'`. -/
private theorem isOpen_induced_jetChartOpen {r : ℕ}
    {e₁ e₂ : OpenPartialHomeomorph M H}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas IM ∞ M) (he₂ : e₂ ∈ IsManifold.maximalAtlas IM ∞ M)
    {e₁' e₂' : OpenPartialHomeomorph N G}
    (he₁' : e₁' ∈ IsManifold.maximalAtlas IN ∞ N) (he₂' : e₂' ∈ IsManifold.maximalAtlas IN ∞ N)
    {W : Set (JetCoordSpace E F r)} (hW : IsOpen W) :
    @IsOpen (jetChartDomain (IM := IM) (IN := IN) (r := r) e₂ e₂')
      (TopologicalSpace.induced (jetChartCoord he₂ he₂') inferInstance)
      (((↑) : jetChartDomain e₂ e₂' → JetSpace IM IN M N r) ⁻¹' jetChartOpen he₁ he₁' W) := by
  let U_src : Set E := (IM.extendCoordChange e₂ e₁).source
  let U_tgt : Set F := (IN.extendCoordChange e₂' e₁').source
  have hU_src : IsOpen U_src := by
    change IsOpen (IM.extendCoordChange e₂ e₁).source
    rw [IM.extendCoordChange_source, IM.image_eq, IM.range_eq_univ, Set.inter_univ]
    exact IM.continuous_symm.isOpen_preimage _ (OpenPartialHomeomorph.open_source _)
  have hU_tgt : IsOpen U_tgt := by
    change IsOpen (IN.extendCoordChange e₂' e₁').source
    rw [IN.extendCoordChange_source, IN.image_eq, IN.range_eq_univ, Set.inter_univ]
    exact IN.continuous_symm.isOpen_preimage _ (OpenPartialHomeomorph.open_source _)
  let D : Set (JetCoordSpace E F r) :=
    Prod.fst ⁻¹' U_src ∩ (fun p : JetCoordSpace E F r ↦ p.2 0 Fin.elim0) ⁻¹' U_tgt
  have hD_open : IsOpen D :=
    (hU_src.preimage continuous_fst).inter
      (hU_tgt.preimage (continuous_jetCoordEvalZero (E := E) (F := F) r))
  let Φ : JetCoordSpace E F r → JetCoordSpace E F r :=
    jetCoordTransition (IM := IM) (IN := IN) (e₁ := e₁) (e₂ := e₂) (e₁' := e₁') (e₂' := e₂')
  have hΦ_cont : ContinuousOn Φ D := fun p hp ↦
    (continuousAt_jetCoordTransition he₁ he₂ he₁' he₂' hp.1 hp.2).continuousWithinAt
  have hV_open : IsOpen (D ∩ Φ ⁻¹' W) := hΦ_cont.isOpen_inter_preimage hD_open hW
  refine ⟨D ∩ Φ ⁻¹' W, hV_open, ?_⟩
  ext ⟨j, hj₂⟩
  have hx₂ : jetSource j ∈ e₂.source := (mem_jetChartDomain_iff.mp hj₂).1
  have hy₂ : jetTarget j ∈ e₂'.source := (mem_jetChartDomain_iff.mp hj₂).2
  simp only [Set.mem_preimage, Set.mem_inter_iff, mem_jetChartOpen_iff]
  have hD_iff : jetChartCoord he₂ he₂' ⟨j, hj₂⟩ ∈ D ↔ j ∈ jetChartDomain e₁ e₁' := by
    simp only [D, U_src, U_tgt, Set.mem_inter_iff, Set.mem_preimage, jetChartCoord_fst,
      jetChartCoord_zero_apply, mem_jetChartDomain_iff,
      ← OpenPartialHomeomorph.extend_image_source_inter]
    constructor
    · rintro ⟨⟨x', ⟨hx2', hx1'⟩, hx_eq⟩, ⟨y', ⟨hy2', hy1'⟩, hy_eq⟩⟩
      have hx : x' = jetSource j := by
        have h := congrArg (e₂.extend IM).symm hx_eq
        rwa [e₂.extend_left_inv hx2', e₂.extend_left_inv hx₂] at h
      have hy : y' = jetTarget j := by
        have h := congrArg (e₂'.extend IN).symm hy_eq
        rwa [e₂'.extend_left_inv hy2', e₂'.extend_left_inv hy₂] at h
      exact ⟨hx ▸ hx1', hy ▸ hy1'⟩
    · rintro ⟨hx1, hy1⟩
      exact ⟨⟨jetSource j, ⟨hx₂, hx1⟩, rfl⟩, ⟨jetTarget j, ⟨hy₂, hy1⟩, rfl⟩⟩
  constructor
  · rintro ⟨hD, hΦW⟩
    have hj₁ : j ∈ jetChartDomain e₁ e₁' := hD_iff.mp hD
    refine ⟨hj₁, ?_⟩
    rw [jetChartCoord_eq_transition he₁ he₂ he₁' he₂' hj₁ hj₂]
    exact hΦW
  · rintro ⟨hj₁, hW₁⟩
    refine ⟨hD_iff.mpr hj₁, ?_⟩
    change jetCoordTransition (IM := IM) (IN := IN) (e₁ := e₁) (e₂ := e₂) (e₁' := e₁') (e₂' := e₂')
      (jetChartCoord he₂ he₂' ⟨j, hj₂⟩) ∈ W
    rwa [← jetChartCoord_eq_transition he₁ he₂ he₁' he₂' hj₁ hj₂]

/-- The canonical topology on `JetSpace IM IN M N r`, in which a set `O` is open if and only if
its restriction to every chart domain `jetChartDomain e e'` is open in the topology induced by
`jetChartCoord he he'`. -/
instance instTopologicalSpaceJetSpace {r : ℕ} : TopologicalSpace (JetSpace IM IN M N r) where
  IsOpen O :=
    ∀ (e : OpenPartialHomeomorph M H) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
      (e' : OpenPartialHomeomorph N G) (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N),
      @IsOpen (jetChartDomain (IM := IM) (IN := IN) (r := r) e e')
        (TopologicalSpace.induced (jetChartCoord he he') inferInstance)
        (((↑) : jetChartDomain e e' → JetSpace IM IN M N r) ⁻¹' O)
  isOpen_univ e he e' he' := by
    let _ : TopologicalSpace (jetChartDomain (IM := IM) (IN := IN) (r := r) e e') :=
      TopologicalSpace.induced (jetChartCoord he he') inferInstance
    exact isOpen_univ
  isOpen_inter s t hs ht e he e' he' := by
    let _ : TopologicalSpace (jetChartDomain (IM := IM) (IN := IN) (r := r) e e') :=
      TopologicalSpace.induced (jetChartCoord he he') inferInstance
    exact (hs e he e' he').inter (ht e he e' he')
  isOpen_sUnion S hS e he e' he' := by
    let _ : TopologicalSpace (jetChartDomain (IM := IM) (IN := IN) (r := r) e e') :=
      TopologicalSpace.induced (jetChartCoord he he') inferInstance
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun s hs ↦ hS s hs e he e' he'

/-- Defining characterization of open sets in `JetSpace IM IN M N r`. -/
theorem isOpen_jetSpace_iff {r : ℕ} {O : Set (JetSpace IM IN M N r)} :
    @IsOpen _ (instTopologicalSpaceJetSpace (IM := IM) (IN := IN) (M := M) (N := N)) O ↔
      ∀ (e : OpenPartialHomeomorph M H) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
        (e' : OpenPartialHomeomorph N G) (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N),
        @IsOpen (jetChartDomain (IM := IM) (IN := IN) (r := r) e e')
          (TopologicalSpace.induced (jetChartCoord he he') inferInstance)
          (((↑) : jetChartDomain e e' → JetSpace IM IN M N r) ⁻¹' O) := Iff.rfl

/-- Every coordinate open set `jetChartOpen he he' W` for open `W ⊆ JetCoordSpace E F r` is open
in `JetSpace IM IN M N r`. -/
theorem isOpen_jetChartOpen {r : ℕ} {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) {e' : OpenPartialHomeomorph N G}
    (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N) {W : Set (JetCoordSpace E F r)} (hW : IsOpen W) :
    IsOpen (jetChartOpen (IM := IM) (IN := IN) (r := r) he he' W) :=
  fun _ he₂ _ he₂' ↦ isOpen_induced_jetChartOpen he he₂ he' he₂' hW

/-- Every chart domain `jetChartDomain e e'` (for maximal-atlas charts `e`, `e'`) is open in
`JetSpace IM IN M N r`. -/
theorem isOpen_jetChartDomain {r : ℕ} {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) {e' : OpenPartialHomeomorph N G}
    (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N) :
    IsOpen (jetChartDomain (IM := IM) (IN := IN) (r := r) e e') := by
  rw [← jetChartOpen_univ he he']
  exact isOpen_jetChartOpen he he' isOpen_univ

/-- The chart coordinate map `jetChartCoord he he'` is a topological embedding of
`jetChartDomain e e'` (with the subspace topology) into `JetCoordSpace E F r`. -/
theorem isEmbedding_jetChartCoord {r : ℕ} {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) {e' : OpenPartialHomeomorph N G}
    (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N) :
    Topology.IsEmbedding (jetChartCoord (IM := IM) (IN := IN) (r := r) he he') := by
  refine ⟨⟨?_⟩, jetChartCoord_injective he he'⟩
  refine TopologicalSpace.ext_iff.mpr fun U ↦ ?_
  constructor
  · rintro ⟨O, hO, rfl⟩
    exact (isOpen_jetSpace_iff.mp hO) e he e' he'
  · rintro ⟨W, hW, rfl⟩
    refine ⟨jetChartOpen he he' W, isOpen_jetChartOpen he he' hW, ?_⟩
    ext ⟨j, hj⟩
    simp [hj]

/-- Neighborhood characterization in any chart `(e, e')` around `j ∈ jetChartDomain e e'`:
`s ∈ 𝓝 j` if and only if there is an open set `W ⊆ JetCoordSpace E F r` containing
`jetChartCoord he he' ⟨j, hj⟩` whose chart open set `jetChartOpen he he' W` lies in `s`. -/
theorem mem_nhds_jetSpace_iff {r : ℕ} {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) {e' : OpenPartialHomeomorph N G}
    (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N) {j : JetSpace IM IN M N r}
    (hj : j ∈ jetChartDomain e e') {s : Set (JetSpace IM IN M N r)} :
    s ∈ 𝓝 j ↔
      ∃ W : Set (JetCoordSpace E F r), IsOpen W ∧
        jetChartCoord he he' ⟨j, hj⟩ ∈ W ∧ jetChartOpen he he' W ⊆ s := by
  constructor
  · intro hs
    obtain ⟨O, hOs, hO, hjO⟩ := mem_nhds_iff.mp hs
    obtain ⟨W, hW, hpre⟩ := (isOpen_jetSpace_iff.mp hO) e he e' he'
    refine ⟨W, hW, ?_, ?_⟩
    · have hmem : (⟨j, hj⟩ : jetChartDomain e e') ∈
          ((↑) : jetChartDomain e e' → JetSpace IM IN M N r) ⁻¹' O := hjO
      rw [← hpre] at hmem
      exact hmem
    · rintro j' ⟨hj', hj'W⟩
      have hmem : (⟨j', hj'⟩ : jetChartDomain e e') ∈ jetChartCoord he he' ⁻¹' W := hj'W
      rw [hpre] at hmem
      exact hOs hmem
  · rintro ⟨W, hW, hjW, hsub⟩
    exact mem_nhds_iff.mpr ⟨jetChartOpen he he' W, hsub, isOpen_jetChartOpen he he' hW, ⟨hj, hjW⟩⟩

section SmoothSource

variable [IsManifold IM ∞ M]

/-- A subset `O ⊆ JetSpace IM IN M N r` is open if and only if every `j ∈ O` is contained in
some `jetChartOpen he he' W ⊆ O` with `W` open in `JetCoordSpace E F r`. -/
theorem isOpen_iff_forall_mem_jetChartOpen {r : ℕ} {O : Set (JetSpace IM IN M N r)} :
    IsOpen O ↔
      ∀ j ∈ O, ∃ (e : OpenPartialHomeomorph M H) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
        (e' : OpenPartialHomeomorph N G) (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N)
        (W : Set (JetCoordSpace E F r)), IsOpen W ∧ j ∈ jetChartOpen he he' W ∧
          jetChartOpen he he' W ⊆ O := by
  constructor
  · intro hO j hj
    let e := chartAt H (jetSource j)
    let e' := chartAt G (jetTarget j)
    have he : e ∈ IsManifold.maximalAtlas IM ∞ M := IsManifold.chart_mem_maximalAtlas _
    have he' : e' ∈ IsManifold.maximalAtlas IN ∞ N := IsManifold.chart_mem_maximalAtlas _
    have hj_dom : j ∈ jetChartDomain e e' :=
      ⟨mem_chart_source H (jetSource j), mem_chart_source G (jetTarget j)⟩
    obtain ⟨W, hW, hpre⟩ := (isOpen_jetSpace_iff.mp hO) e he e' he'
    refine ⟨e, he, e', he', W, hW, ⟨hj_dom, ?_⟩, ?_⟩
    · have hmem : (⟨j, hj_dom⟩ : jetChartDomain e e') ∈
          ((↑) : jetChartDomain e e' → JetSpace IM IN M N r) ⁻¹' O := hj
      rw [← hpre] at hmem
      exact hmem
    · rintro j' ⟨hj'_dom, hj'_W⟩
      have hmem : (⟨j', hj'_dom⟩ : jetChartDomain e e') ∈ jetChartCoord he he' ⁻¹' W := hj'_W
      rw [hpre] at hmem
      exact hmem
  · intro h
    rw [isOpen_iff_forall_mem_open]
    intro j hj
    obtain ⟨e, he, e', he', W, hW, hjW, hsub⟩ := h j hj
    exact ⟨jetChartOpen he he' W, hsub, isOpen_jetChartOpen he he' hW, hjW⟩

private theorem continuous_jetSpace_of_chart {r : ℕ} {X : Type*} [TopologicalSpace X]
    {g : JetSpace IM IN M N r → X}
    (hg : ∀ (j : JetSpace IM IN M N r) (e : OpenPartialHomeomorph M H)
      (he : e ∈ IsManifold.maximalAtlas IM ∞ M) (e' : OpenPartialHomeomorph N G)
      (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N) (hj : j ∈ jetChartDomain e e')
      (U : Set X), U ∈ 𝓝 (g j) →
      ∃ W : Set (JetCoordSpace E F r), IsOpen W ∧
        jetChartCoord he he' ⟨j, hj⟩ ∈ W ∧ jetChartOpen he he' W ⊆ g ⁻¹' U) :
    Continuous g := by
  rw [continuous_iff_continuousAt]
  intro j
  have he : chartAt H (jetSource j) ∈ IsManifold.maximalAtlas IM ∞ M :=
    IsManifold.chart_mem_maximalAtlas _
  have he' : chartAt G (jetTarget j) ∈ IsManifold.maximalAtlas IN ∞ N :=
    IsManifold.chart_mem_maximalAtlas _
  have hj : j ∈ jetChartDomain (chartAt H (jetSource j)) (chartAt G (jetTarget j)) :=
    ⟨mem_chart_source H (jetSource j), mem_chart_source G (jetTarget j)⟩
  intro U hU
  exact (mem_nhds_jetSpace_iff he he' hj).mpr
    (hg j (chartAt H (jetSource j)) he (chartAt G (jetTarget j)) he' hj U hU)

/-- The source projection `jetSource : JetSpace IM IN M N r → M` is continuous. -/
theorem continuous_jetSource {r : ℕ} :
    Continuous (jetSource (IM := IM) (IN := IN) (M := M) (N := N) (r := r)) := by
  refine continuous_jetSpace_of_chart fun j e he e' he' hj U hU ↦ ?_
  have hj_src : jetSource j ∈ e.source := (mem_jetChartDomain_iff.mp hj).1
  obtain ⟨V, hVU, hV, hjV⟩ := mem_nhds_iff.mp hU
  have hO_open : IsOpen ((e.extend IM).target ∩ (e.extend IM).symm ⁻¹' V) :=
    (e.continuousOn_extend_symm (I := IM)).isOpen_inter_preimage e.isOpen_extend_target hV
  let W : Set (JetCoordSpace E F r) :=
    Prod.fst ⁻¹' ((e.extend IM).target ∩ (e.extend IM).symm ⁻¹' V)
  refine ⟨W, hO_open.preimage continuous_fst, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [jetChartCoord_fst]
      exact (e.extend IM).map_source (by rwa [e.extend_source])
    · simpa only [Set.mem_preimage, jetChartCoord_fst, e.extend_left_inv hj_src] using hjV
  · rintro j' ⟨hj', hj'W⟩
    have hj'_src : jetSource j' ∈ e.source := (mem_jetChartDomain_iff.mp hj').1
    have hmem : (e.extend IM).symm (e.extend IM (jetSource j')) ∈ V := by
      simpa only [W, Set.mem_preimage, jetChartCoord_fst] using hj'W.2
    rw [e.extend_left_inv hj'_src] at hmem
    exact hVU hmem

/-- The target projection `jetTarget : JetSpace IM IN M N r → N` is continuous. -/
theorem continuous_jetTarget {r : ℕ} :
    Continuous (jetTarget (IM := IM) (IN := IN) (M := M) (N := N) (r := r)) := by
  refine continuous_jetSpace_of_chart fun j e he e' he' hj U hU ↦ ?_
  have hj_tgt : jetTarget j ∈ e'.source := (mem_jetChartDomain_iff.mp hj).2
  obtain ⟨V, hVU, hV, hjV⟩ := mem_nhds_iff.mp hU
  have hO_open : IsOpen ((e'.extend IN).target ∩ (e'.extend IN).symm ⁻¹' V) :=
    (e'.continuousOn_extend_symm (I := IN)).isOpen_inter_preimage e'.isOpen_extend_target hV
  let eval0 : JetCoordSpace E F r → F := fun p ↦ p.2 0 Fin.elim0
  let W : Set (JetCoordSpace E F r) :=
    eval0 ⁻¹' ((e'.extend IN).target ∩ (e'.extend IN).symm ⁻¹' V)
  refine ⟨W, hO_open.preimage (continuous_jetCoordEvalZero (E := E) (F := F) r), ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · simp only [eval0, jetChartCoord_zero_apply]
      exact (e'.extend IN).map_source (by rwa [e'.extend_source])
    · simpa only [Set.mem_preimage, eval0, jetChartCoord_zero_apply,
        e'.extend_left_inv hj_tgt] using hjV
  · rintro j' ⟨hj', hj'W⟩
    have hj'_tgt : jetTarget j' ∈ e'.source := (mem_jetChartDomain_iff.mp hj').2
    have hmem : (e'.extend IN).symm (e'.extend IN (jetTarget j')) ∈ V := by
      simpa only [W, Set.mem_preimage, eval0, jetChartCoord_zero_apply] using hj'W.2
    rw [e'.extend_left_inv hj'_tgt] at hmem
    exact hVU hmem

/-- The source-target projection `jetProj : JetSpace IM IN M N r → M × N` is continuous. -/
theorem continuous_jetProj {r : ℕ} :
    Continuous (jetProj (IM := IM) (IN := IN) (M := M) (N := N) (r := r)) :=
  continuous_jetSource.prodMk continuous_jetTarget

/-- The jet truncation map `jetTrunc hrs : JetSpace IM IN M N r → JetSpace IM IN M N s` is
continuous for `s ≤ r`. -/
theorem continuous_jetTrunc {r s : ℕ} (hrs : s ≤ r) :
    Continuous (jetTrunc (IM := IM) (IN := IN) (M := M) (N := N) hrs) := by
  refine continuous_jetSpace_of_chart fun j e he e' he' hj U hU ↦ ?_
  have hj_s : jetTrunc hrs j ∈ jetChartDomain e e' := by
    rw [mem_jetChartDomain_iff, jetSource_jetTrunc, jetTarget_jetTrunc]
    exact mem_jetChartDomain_iff.mp hj
  obtain ⟨W, hW, hjW, hWsub⟩ := (mem_nhds_jetSpace_iff he he' hj_s).mp hU
  let proj : JetCoordSpace E F r → JetCoordSpace E F s := fun p ↦
    (p.1, fun k : Fin (s + 1) ↦ p.2 (Fin.castLE (Nat.succ_le_succ hrs) k))
  have hproj : Continuous proj :=
    continuous_fst.prodMk (continuous_pi fun k ↦
      (continuous_apply (Fin.castLE (Nat.succ_le_succ hrs) k)).comp continuous_snd)
  refine ⟨proj ⁻¹' W, hW.preimage hproj, ?_, ?_⟩
  · simpa only [Set.mem_preimage, proj, ← jetChartCoord_jetTrunc hrs he he' ⟨j, hj⟩] using hjW
  · rintro j' ⟨hj', hj'W⟩
    have hj'_s : jetTrunc hrs j' ∈ jetChartDomain e e' := by
      rw [mem_jetChartDomain_iff, jetSource_jetTrunc, jetTarget_jetTrunc]
      exact mem_jetChartDomain_iff.mp hj'
    refine hWsub ⟨hj'_s, ?_⟩
    rw [jetChartCoord_jetTrunc hrs he he' ⟨j', hj'⟩]
    exact hj'W

/-- For every smooth map `f : C^∞⟮IM, M; IN, N⟯`, its `r`-jet extension
`jetExt IM IN r f : M → JetSpace IM IN M N r` is continuous. -/
theorem continuous_jetExt (r : ℕ) (f : C^∞⟮IM, M; IN, N⟯) :
    Continuous (jetExt IM IN r f) := by
  rw [continuous_iff_continuousAt]
  intro x
  let e := chartAt H x
  let e' := chartAt G (f x)
  have he : e ∈ IsManifold.maximalAtlas IM ∞ M := IsManifold.chart_mem_maximalAtlas _
  have he' : e' ∈ IsManifold.maximalAtlas IN ∞ N := IsManifold.chart_mem_maximalAtlas _
  have hx : x ∈ e.source := mem_chart_source H x
  have hfx : f x ∈ e'.source := mem_chart_source G (f x)
  have hj : jetExt IM IN r f x ∈ jetChartDomain e e' := ⟨hx, hfx⟩
  rw [ContinuousAt]
  intro U hU
  obtain ⟨W, hW, hjW, hWsub⟩ := (mem_nhds_jetSpace_iff he he' hj).mp hU
  let Φ : E → F := e'.extend IN ∘ f ∘ (e.extend IM).symm
  have hΦ_cd : ContDiffAt ℝ ∞ Φ (e.extend IM x) :=
    contDiffAt_writtenInExtend (f.contMDiff x) he hx he' hfx
  let ψ : M → JetCoordSpace E F r := fun y ↦
    (e.extend IM y, fun k : Fin (r + 1) ↦ iteratedFDeriv ℝ k Φ (e.extend IM y))
  have hψx : ψ x ∈ W := by
    rw [jetChartCoord_jetExt he he' hj] at hjW
    exact hjW
  have hψ_cont : ContinuousAt ψ x := by
    have he_cont : ContinuousAt (e.extend IM) x := e.continuousAt_extend hx
    refine he_cont.prodMk ?_
    rw [continuousAt_pi]
    intro k
    exact (hΦ_cd.continuousAt_iteratedFDeriv (k := (k : ℕ)) (by simp)).comp he_cont
  have h_dom : { y : M | y ∈ e.source ∧ f y ∈ e'.source } ∈ 𝓝 x :=
    Filter.inter_mem (e.open_source.mem_nhds hx)
      (f.contMDiff.continuous.continuousAt.preimage_mem_nhds (e'.open_source.mem_nhds hfx))
  have h_pre : ψ ⁻¹' W ∈ 𝓝 x := hψ_cont.preimage_mem_nhds (hW.mem_nhds hψx)
  rw [Filter.mem_map]
  filter_upwards [h_dom, h_pre] with y hy_dom hyW
  exact hWsub ((jetExt_mem_jetChartOpen_iff he he').mpr ⟨hy_dom, hyW⟩)

/-- If `M` is Hausdorff (in addition to `N`), then `JetSpace IM IN M N r` is Hausdorff. -/
instance t2Space_jetSpace [T2Space M] {r : ℕ} : T2Space (JetSpace IM IN M N r) := by
  refine ⟨fun j₁ j₂ hne ↦ ?_⟩
  by_cases hproj : jetProj j₁ = jetProj j₂
  · have hsrc : jetSource j₁ = jetSource j₂ := congrArg Prod.fst hproj
    have htgt : jetTarget j₁ = jetTarget j₂ := congrArg Prod.snd hproj
    let e := chartAt H (jetSource j₁)
    let e' := chartAt G (jetTarget j₁)
    have he : e ∈ IsManifold.maximalAtlas IM ∞ M := IsManifold.chart_mem_maximalAtlas _
    have he' : e' ∈ IsManifold.maximalAtlas IN ∞ N := IsManifold.chart_mem_maximalAtlas _
    have hj₁ : j₁ ∈ jetChartDomain e e' :=
      mem_jetChartDomain_iff.mpr
        ⟨mem_chart_source H (jetSource j₁), mem_chart_source G (jetTarget j₁)⟩
    have hj₂ : j₂ ∈ jetChartDomain e e' :=
      mem_jetChartDomain_iff.mpr
        ⟨hsrc ▸ mem_chart_source H (jetSource j₁), htgt ▸ mem_chart_source G (jetTarget j₁)⟩
    have hcoord_ne : jetChartCoord he he' ⟨j₁, hj₁⟩ ≠ jetChartCoord he he' ⟨j₂, hj₂⟩ := by
      intro heq
      exact hne (congrArg Subtype.val (jetChartCoord_injective he he' heq))
    obtain ⟨W₁, W₂, hW₁, hW₂, hj₁W₁, hj₂W₂, hdisj⟩ := t2_separation hcoord_ne
    refine ⟨jetChartOpen he he' W₁, jetChartOpen he he' W₂,
      isOpen_jetChartOpen he he' hW₁, isOpen_jetChartOpen he he' hW₂,
      ⟨hj₁, hj₁W₁⟩, ⟨hj₂, hj₂W₂⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro j ⟨hj, hjW₁⟩ ⟨hj', hjW₂⟩
    exact Set.disjoint_left.mp hdisj hjW₁ hjW₂
  · obtain ⟨U₁, U₂, hU₁, hU₂, hj₁U₁, hj₂U₂, hdisj⟩ := t2_separation hproj
    exact ⟨jetProj ⁻¹' U₁, jetProj ⁻¹' U₂, hU₁.preimage continuous_jetProj,
      hU₂.preimage continuous_jetProj, hj₁U₁, hj₂U₂, hdisj.preimage jetProj⟩

end SmoothSource

end JetSpaceTopology

/-! ### Concrete witnesses separating $2$-jets on `ℝ → ℝ` -/

section Witnesses

private theorem iteratedDeriv_zero_at_zero (k : ℕ) :
    iteratedDeriv k (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0 := by
  simp

private theorem iteratedDeriv_id_one_at_zero :
    iteratedDeriv 1 (fun x : ℝ ↦ x) 0 = 1 := by
  rw [iteratedDeriv_one, deriv_id'']

private theorem iteratedDeriv_sq_one_at_zero :
    iteratedDeriv 1 (fun x : ℝ ↦ x ^ 2) 0 = 0 := by
  rw [iteratedDeriv_one]
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) 0 :=
    hasDerivAt_pow 2 0
  rw [hd.deriv]
  norm_num

private theorem iteratedDeriv_sq_two_at_zero :
    iteratedDeriv 2 (fun x : ℝ ↦ x ^ 2) 0 = 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by
    ext x
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2) ((2 : ℕ) * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
    rw [hd.deriv]
    ring
  have hd2 : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) * x) (2 * 1) 0 :=
    (hasDerivAt_id (0 : ℝ)).const_mul 2
  rw [h1, hd2.deriv]
  norm_num

/-- Non-vacuity witness: the `2`-jets at `0` of `0` and `id` on `ℝ` are distinct. -/
theorem jetExt_two_zero_ne_id_at_zero :
    jetExt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2
        (contMDiffMapMk 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ ↦ (0 : ℝ)) contMDiff_const) (0 : ℝ) ≠
      jetExt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2
        (contMDiffMapMk 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x ↦ x) contMDiff_id) (0 : ℝ) := by
  intro h
  have hjet := (hasSameJetAt_def 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 (0 : ℝ) _ _).mp (jetExt_eq_iff.mp h).2
  have hcontact := hjet id contMDiff_id rfl
  have hderiv := (hasCurveContact_real_iff (contMDiff_const.comp contMDiff_id)
    (contMDiff_id.comp contMDiff_id)).mp hcontact 1 (by omega)
  change iteratedDeriv 1 (fun _ : ℝ ↦ (0 : ℝ)) 0 = iteratedDeriv 1 (fun x : ℝ ↦ x) 0 at hderiv
  rw [iteratedDeriv_zero_at_zero, iteratedDeriv_id_one_at_zero] at hderiv
  exact zero_ne_one hderiv

/-- Non-vacuity witness: the `2`-jets at `0` of `0` and `x ↦ x^2` on `ℝ` are distinct. -/
theorem jetExt_two_zero_ne_sq_at_zero :
    jetExt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2
        (contMDiffMapMk 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ ↦ (0 : ℝ)) contMDiff_const) (0 : ℝ) ≠
      jetExt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2
        (contMDiffMapMk 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x ↦ x ^ 2) (contDiff_id.pow 2).contMDiff)
        (0 : ℝ) := by
  intro h
  have hjet := (hasSameJetAt_def 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 (0 : ℝ) _ _).mp (jetExt_eq_iff.mp h).2
  have hcontact := hjet id contMDiff_id rfl
  have hderiv := (hasCurveContact_real_iff (contMDiff_const.comp contMDiff_id)
    ((contDiff_id.pow 2).contMDiff.comp contMDiff_id)).mp hcontact 2 le_rfl
  change iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℝ)) 0 = iteratedDeriv 2 (fun x : ℝ ↦ x ^ 2) 0 at hderiv
  rw [iteratedDeriv_zero_at_zero, iteratedDeriv_sq_two_at_zero] at hderiv
  norm_num at hderiv

/-- Non-vacuity witness: the `2`-jets at `0` of `id` and `x ↦ x^2` on `ℝ` are distinct. -/
theorem jetExt_two_id_ne_sq_at_zero :
    jetExt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2
        (contMDiffMapMk 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x ↦ x) contMDiff_id) (0 : ℝ) ≠
      jetExt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2
        (contMDiffMapMk 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x ↦ x ^ 2) (contDiff_id.pow 2).contMDiff)
        (0 : ℝ) := by
  intro h
  have hjet := (hasSameJetAt_def 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 (0 : ℝ) _ _).mp (jetExt_eq_iff.mp h).2
  have hcontact := hjet id contMDiff_id rfl
  have hderiv := (hasCurveContact_real_iff (contMDiff_id.comp contMDiff_id)
    ((contDiff_id.pow 2).contMDiff.comp contMDiff_id)).mp hcontact 1 (by omega)
  change iteratedDeriv 1 (fun x : ℝ ↦ x) 0 = iteratedDeriv 1 (fun x : ℝ ↦ x ^ 2) 0 at hderiv
  rw [iteratedDeriv_id_one_at_zero, iteratedDeriv_sq_one_at_zero] at hderiv
  exact one_ne_zero hderiv

/-- Truncation collapse witness: `0` and `x ↦ x^2` have distinct `2`-jets at `0`, yet their
`1`-jet truncations coincide. -/
theorem jetTrunc_two_one_zero_eq_sq_at_zero :
    jetTrunc (by omega : 1 ≤ 2)
        (jetExt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2
          (contMDiffMapMk 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ ↦ (0 : ℝ)) contMDiff_const) (0 : ℝ)) =
      jetTrunc (by omega : 1 ≤ 2)
        (jetExt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2
          (contMDiffMapMk 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x ↦ x ^ 2) (contDiff_id.pow 2).contMDiff)
          (0 : ℝ)) := by
  rw [jetTrunc_jetExt, jetTrunc_jetExt, jetExt_eq_iff]
  refine ⟨rfl, ?_⟩
  refine (hasSameJetAt_iff_extChartAt (IM := 𝓘(ℝ, ℝ)) (IN := 𝓘(ℝ, ℝ)) (x := (0 : ℝ))
    contMDiff_const (contDiff_id.pow 2).contMDiff).mpr ⟨?_, fun k hk ↦ ?_⟩
  · change (0 : ℝ) = (0 : ℝ) ^ 2
    norm_num
  have hchart : (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ) : ℝ → ℝ) = id := by ext t; simp
  have hsymm : ((extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).symm : ℝ → ℝ) = id := by ext t; simp
  change iteratedFDeriv ℝ k (extChartAt 𝓘(ℝ, ℝ) 0 ∘ (fun _ : ℝ ↦ (0 : ℝ)) ∘
      (extChartAt 𝓘(ℝ, ℝ) 0).symm) (extChartAt 𝓘(ℝ, ℝ) 0 0) =
    iteratedFDeriv ℝ k (extChartAt 𝓘(ℝ, ℝ) 0 ∘ (fun x : ℝ ↦ x ^ 2) ∘
      (extChartAt 𝓘(ℝ, ℝ) 0).symm) (extChartAt 𝓘(ℝ, ℝ) 0 0)
  rw [hchart, hsymm, id_eq, Function.id_comp, Function.comp_id, Function.id_comp, Function.comp_id]
  interval_cases k
  · refine ContinuousMultilinearMap.ext fun v ↦ ?_
    simp
  · refine ContinuousMultilinearMap.ext fun v ↦ ?_
    rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply]
    have hd0 : fderiv ℝ (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0 := fderiv_const_apply 0
    have hdsq : HasFDerivAt (fun x : ℝ ↦ x ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 := by
      have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) 0 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℝ)
      simpa using hd.hasFDerivAt
    rw [hd0, hdsq.fderiv]

end Witnesses

end Manifold
