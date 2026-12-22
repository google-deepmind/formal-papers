module

public import PaperLib.Geometry.StrebelDessinModuli.QuadraticDifferential.Defs
public import PaperLib.Geometry.StrebelDessinModuli.QuadraticDifferential.Divisor
public import PaperLib.Geometry.StrebelDessinModuli.QuadraticDifferential.Residue
public import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Jenkins--Strebel Differential Predicate and Meromorphic Equality

Foundations for Jenkins--Strebel quadratic differentials on arbitrary Riemann surfaces
(`QuadraticDifferential.IsStrebelOn`, `QuadraticDifferential.IsStrebel`), meromorphic equality
(`QuadraticDifferential.MeromorphicEq`), pole-set and circumference rigidity, finite-order
non-vanishing, biholomorphic pullback invariance (`IsStrebelOn.pullback_diffeomorph`), and the
nonpositive-circumference obstruction.

## Main declarations

* `TauCeti.RiemannSurface.QuadraticDifferential.IsStrebelOn`,
  `TauCeti.RiemannSurface.QuadraticDifferential.IsStrebel`,
  `TauCeti.RiemannSurface.QuadraticDifferential.MeromorphicEq`.
* `TauCeti.RiemannSurface.QuadraticDifferential.IsStrebelOn.poleSet_eq`,
  `TauCeti.RiemannSurface.QuadraticDifferential.IsStrebelOn.poleFinset_eq`,
  `TauCeti.RiemannSurface.QuadraticDifferential.IsStrebelOn.sum_zero_order_eq`,
  `TauCeti.RiemannSurface.QuadraticDifferential.IsStrebelOn.eq_circumference`,
  `TauCeti.RiemannSurface.QuadraticDifferential.IsStrebelOn.order_ne_top`.
* `TauCeti.RiemannSurface.QuadraticDifferential.localMultiplicity_diffeomorph`,
  `TauCeti.RiemannSurface.QuadraticDifferential.not_eventuallyConst_diffeomorph`,
  `TauCeti.RiemannSurface.QuadraticDifferential.IsStrebelOn.pullback_diffeomorph`,
  `TauCeti.RiemannSurface.QuadraticDifferential.IsStrebel.pullback_diffeomorph`.
* `TauCeti.RiemannSurface.not_isStrebelOn_of_nonpos`.
-/

public section
noncomputable section

open Filter Function IsManifold Set Topology
open scoped Manifold

namespace TauCeti.RiemannSurface

private theorem pi_ne_zero_C : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

/-! ### Canonical Strebel Differential Predicate -/

namespace QuadraticDifferential

section StrebelPredicate

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- A quadratic differential `q` on a Riemann surface `X` is a **Jenkins--Strebel differential on
`(P, L)`** when `q` is meromorphic everywhere, holomorphic outside `P`, has a Jenkins--Strebel ring
pole of circumference `L p > 0` (and canonical value `0`) at every `p ∈ P`, and admits pairwise
disjoint open ring-domain charts `(U p, φ p, ψ p)` whose union is dense in `X` and in which `q`
pulls back to `-((L p) / (2 π))² / z² dz^{\otimes 2}` on the punctured unit disk. -/
@[expose] def IsStrebelOn (q : QuadraticDifferential X) (P : Finset X) (L : X → ℝ) : Prop :=
  (∀ x : X, q.MeromorphicAt x) ∧ (∀ x : X, x ∉ P → q.HolomorphicAt x) ∧
  (∀ p ∈ P, q.IsStrebelRingPole p (L p)) ∧ (∀ p ∈ P, q p = 0) ∧
  ∃ (U : P → Set X) (φ : P → ℂ → X) (ψ : P → X → ℂ),
    (∀ p, IsOpen (U p) ∧ p.val ∈ U p) ∧ (Pairwise fun p₁ p₂ ↦ Disjoint (U p₁) (U p₂)) ∧
    Dense (⋃ p : P, U p) ∧
    (∀ p : P, Set.MapsTo (φ p) (Metric.ball 0 1) (U p) ∧
      Set.MapsTo (ψ p) (U p) (Metric.ball 0 1) ∧
      Set.LeftInvOn (ψ p) (φ p) (Metric.ball 0 1) ∧ Set.RightInvOn (ψ p) (φ p) (U p) ∧
      φ p 0 = p.val ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (φ p) (Metric.ball 0 1) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (ψ p) (U p) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
        (q.pullback (φ p)).coeff (OpenPartialHomeomorph.refl ℂ) z =
          -(((L p.val : ℂ) / (2 * Real.pi)) ^ 2) / z ^ 2)

/-- Definitional characterization of `QuadraticDifferential.IsStrebelOn`. -/
theorem isStrebelOn_iff (q : QuadraticDifferential X) (P : Finset X) (L : X → ℝ) :
    q.IsStrebelOn P L ↔
      (∀ x : X, q.MeromorphicAt x) ∧ (∀ x : X, x ∉ P → q.HolomorphicAt x) ∧
      (∀ p ∈ P, q.IsStrebelRingPole p (L p)) ∧ (∀ p ∈ P, q p = 0) ∧
      ∃ (U : P → Set X) (φ : P → ℂ → X) (ψ : P → X → ℂ),
        (∀ p, IsOpen (U p) ∧ p.val ∈ U p) ∧ (Pairwise fun p₁ p₂ ↦ Disjoint (U p₁) (U p₂)) ∧
        Dense (⋃ p : P, U p) ∧
        (∀ p : P, Set.MapsTo (φ p) (Metric.ball 0 1) (U p) ∧
          Set.MapsTo (ψ p) (U p) (Metric.ball 0 1) ∧
          Set.LeftInvOn (ψ p) (φ p) (Metric.ball 0 1) ∧ Set.RightInvOn (ψ p) (φ p) (U p) ∧
          φ p 0 = p.val ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (φ p) (Metric.ball 0 1) ∧
          MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (ψ p) (U p) ∧
          ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
            (q.pullback (φ p)).coeff (OpenPartialHomeomorph.refl ℂ) z =
              -(((L p.val : ℂ) / (2 * Real.pi)) ^ 2) / z ^ 2) := Iff.rfl

/-- A quadratic differential `q` on `X` is a **Strebel differential** when it satisfies
`q.IsStrebelOn P L` for some nonempty finite pole set `P` and circumference profile `L`. -/
@[expose] def IsStrebel (q : QuadraticDifferential X) : Prop :=
  ∃ (P : Finset X) (L : X → ℝ), P.Nonempty ∧ q.IsStrebelOn P L

/-- Definitional characterization of `QuadraticDifferential.IsStrebel`. -/
theorem isStrebel_iff (q : QuadraticDifferential X) :
    q.IsStrebel ↔ ∃ (P : Finset X) (L : X → ℝ), P.Nonempty ∧ q.IsStrebelOn P L := Iff.rfl

/-- Two quadratic differentials `q₁, q₂` on `X` are **meromorphically equal** when they agree on
a punctured neighborhood of every point `x : X` (ignoring isolated totalized values at poles and
removable singularities). -/
@[expose] def MeromorphicEq (q₁ q₂ : QuadraticDifferential X) : Prop :=
  ∀ x : X, ∀ᶠ y in 𝓝[≠] x, q₁ y = q₂ y

/-- Definitional characterization of `QuadraticDifferential.MeromorphicEq`. -/
theorem meromorphicEq_iff (q₁ q₂ : QuadraticDifferential X) :
    q₁.MeromorphicEq q₂ ↔ ∀ x : X, ∀ᶠ y in 𝓝[≠] x, q₁ y = q₂ y := Iff.rfl

/-- Reflexivity of `QuadraticDifferential.MeromorphicEq`. -/
@[refl, simp] theorem MeromorphicEq.refl (q : QuadraticDifferential X) : q.MeromorphicEq q :=
  fun _ ↦ Eventually.of_forall fun _ ↦ rfl

/-- Symmetry of `QuadraticDifferential.MeromorphicEq`. -/
@[symm] theorem MeromorphicEq.symm {q₁ q₂ : QuadraticDifferential X} (h : q₁.MeromorphicEq q₂) :
    q₂.MeromorphicEq q₁ :=
  fun x ↦ (h x).mono fun _ hy ↦ hy.symm

/-- Transitivity of `QuadraticDifferential.MeromorphicEq`. -/
@[trans] theorem MeromorphicEq.trans {q₁ q₂ q₃ : QuadraticDifferential X}
    (h₁ : q₁.MeromorphicEq q₂) (h₂ : q₂.MeromorphicEq q₃) : q₁.MeromorphicEq q₃ :=
  fun x ↦ (h₁ x).and (h₂ x) |>.mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2

/-- Pointwise equality implies meromorphic equality. -/
theorem MeromorphicEq.of_eq {q₁ q₂ : QuadraticDifferential X} (h : q₁ = q₂) :
    q₁.MeromorphicEq q₂ :=
  h ▸ MeromorphicEq.refl q₁

/-- Meromorphically equal quadratic differentials have equal meromorphic orders at every point. -/
theorem MeromorphicEq.order_eq {q₁ q₂ : QuadraticDifferential X} (h : q₁.MeromorphicEq q₂)
    (x : X) : q₁.order x = q₂.order x :=
  order_congr (h x)

/-- Meromorphically equal quadratic differentials have equal quadratic residues at every point. -/
theorem MeromorphicEq.quadResidue_eq {q₁ q₂ : QuadraticDifferential X} (h : q₁.MeromorphicEq q₂)
    (x : X) : q₁.quadResidue x = q₂.quadResidue x :=
  quadResidue_congr (h x)

/-- Scalar multiplication preserves meromorphic equality. -/
theorem MeromorphicEq.const_smul {q₁ q₂ : QuadraticDifferential X} (h : q₁.MeromorphicEq q₂)
    (c : ℂ) : (c • q₁).MeromorphicEq (c • q₂) :=
  fun x ↦ (h x).mono fun y hy ↦ by simp [hy]

/-- On a `T1Space`, two quadratic differentials agreeing outside a finite set `S` are
meromorphically equal. -/
theorem MeromorphicEq.of_eqOn_compl_finite [T1Space X] {q₁ q₂ : QuadraticDifferential X}
    {S : Set X} (hS : S.Finite) (heq : ∀ x ∉ S, q₁ x = q₂ x) : q₁.MeromorphicEq q₂ := by
  intro x
  rw [eventually_nhdsWithin_iff]
  filter_upwards [((hS.subset (Set.sdiff_subset (t := {x}))).isClosed.isOpen_compl).mem_nhds
    (by simp)] with y hy hyx
  exact heq y fun hmem ↦ hy ⟨hmem, hyx⟩

/-- Every Strebel differential on `(P, L)` is meromorphic at every point of `X`. -/
theorem IsStrebelOn.meromorphicAt {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (hq : q.IsStrebelOn P L) (x : X) : q.MeromorphicAt x := hq.1 x

/-- Every Strebel differential on `(P, L)` is holomorphic away from `P`. -/
theorem IsStrebelOn.holomorphicAt_of_notMem {q : QuadraticDifferential X} {P : Finset X}
    {L : X → ℝ} (hq : q.IsStrebelOn P L) {x : X} (hx : x ∉ P) : q.HolomorphicAt x := hq.2.1 x hx

/-- Every pole `p ∈ P` of a Strebel differential on `(P, L)` is a ring pole of circumference
`L p`. -/
theorem IsStrebelOn.isStrebelRingPole {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (hq : q.IsStrebelOn P L) {p : X} (hp : p ∈ P) : q.IsStrebelRingPole p (L p) := hq.2.2.1 p hp

/-- Every Strebel differential on `(P, L)` takes the canonical totalized value `0` at each pole
`p ∈ P`. -/
theorem IsStrebelOn.apply_eq_zero {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (hq : q.IsStrebelOn P L) {p : X} (hp : p ∈ P) : q p = 0 := hq.2.2.2.1 p hp

/-- The pole locus `{x | q.order x < 0}` of a Strebel differential on `(P, L)` is `P`. -/
theorem IsStrebelOn.poleSet_eq {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (hq : q.IsStrebelOn P L) : {x : X | q.order x < 0} = (P : Set X) := by
  ext x; simp only [mem_ofPred_eq, Finset.mem_coe]
  by_cases hx : x ∈ P
  · simp only [hx, iff_true, (hq.isStrebelRingPole hx).2.2.1]
    exact WithTop.coe_lt_coe.mpr (by norm_num)
  · simp only [hx, iff_false, not_lt]; exact (hq.holomorphicAt_of_notMem hx).order_nonneg

/-- Any two circumference profiles for which `q` is Strebel agree on every pole `p ∈ P₁`. -/
theorem IsStrebelOn.eq_circumference {q : QuadraticDifferential X} {P₁ P₂ : Finset X}
    {L₁ L₂ : X → ℝ} (h₁ : q.IsStrebelOn P₁ L₁) (h₂ : q.IsStrebelOn P₂ L₂) {p : X}
    (hp : p ∈ P₁) : L₁ p = L₂ p :=
  (h₁.isStrebelRingPole hp).eq_of_isStrebelRingPole <| h₂.isStrebelRingPole <| by
    have hmem : p ∈ (P₁ : Set X) := hp; rwa [← h₁.poleSet_eq, h₂.poleSet_eq] at hmem

/-- Every Strebel differential on `(P, L)` has finite meromorphic order at every point of `X`. -/
theorem IsStrebelOn.order_ne_top [IsManifold 𝓘(ℂ) 1 X] {q : QuadraticDifferential X}
    {P : Finset X} {L : X → ℝ} (hq : q.IsStrebelOn P L) (x : X) : q.order x ≠ ⊤ := by
  intro htop; obtain ⟨U, φ, ψ, hU, -, hdense, hchart⟩ := hq.2.2.2.2
  obtain ⟨V, hVsub, hVo, hxV⟩ := mem_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (eventually_apply_eq_zero_of_order_eq_top htop))
  obtain ⟨y₀, hy₀V, hy₀U⟩ := hdense.inter_open_nonempty V hVo ⟨x, hxV⟩
  obtain ⟨p, hy₀p⟩ := mem_iUnion.mp hy₀U
  obtain ⟨-, hψm, hleft, hright, -, hφd, -, hcoeff⟩ := hchart p
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (hφd.continuousOn.isOpen_inter_preimage Metric.isOpen_ball (hVo.inter (hU p).1)) (ψ p y₀)
    ⟨hψm hy₀p, by simp only [mem_preimage, hright hy₀p]; exact ⟨hy₀V, hy₀p⟩⟩
  have hinf : ((fun t : ℝ ↦ ψ p y₀ + (t : ℂ)) '' Ioo 0 r).Infinite :=
    (Ioo_infinite hr).image fun _ _ _ _ h ↦ Complex.ofReal_injective (add_left_cancel h)
  obtain ⟨z, ⟨t, ht, rfl⟩, hznot⟩ := (hinf.sdiff (Set.toFinite ({0, ψ p x} : Set ℂ))).nonempty
  have hzr : ψ p y₀ + (t : ℂ) ∈ Metric.ball (ψ p y₀) r := by
    simpa [Metric.mem_ball, dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg ht.1.le] using ht.2
  have hzW := hball hzr
  have hz0 : ψ p y₀ + (t : ℂ) ≠ 0 := fun h ↦ hznot (Or.inl h)
  have hq0 : q (φ p (ψ p y₀ + (t : ℂ))) = 0 := hVsub hzW.2.1 fun h ↦ hznot (Or.inr
    (mem_singleton_iff.mpr (by dsimp only; rw [← hleft hzW.1, mem_singleton_iff.mp h])))
  have hpull0 : (q.pullback (φ p)).coeff (OpenPartialHomeomorph.refl ℂ) (ψ p y₀ + (t : ℂ)) = 0 := by
    rw [coeff_def, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply,
      pullback_apply, id_eq, hq0]; rfl
  rw [hcoeff _ ⟨hzW.1, hz0⟩] at hpull0
  exact div_ne_zero (neg_ne_zero.mpr <| pow_ne_zero 2 <| div_ne_zero
    (Complex.ofReal_ne_zero.mpr (hq.isStrebelRingPole p.property).1.ne')
    (mul_ne_zero two_ne_zero pi_ne_zero_C)) (pow_ne_zero 2 hz0) hpull0

/-- The finite pole support `q.poleFinset` of a Strebel differential on `(P, L)` equals `P`. -/
lemma IsStrebelOn.poleFinset_eq [CompactSpace X] [IsManifold 𝓘(ℂ) 1 X]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ} (hq : q.IsStrebelOn P L) :
    q.poleFinset = P := by
  ext p
  rw [mem_poleFinset_iff hq.meromorphicAt hq.order_ne_top]
  have h := congrArg (p ∈ ·) hq.poleSet_eq
  simpa using h

/-- On a compact connected Hausdorff Riemann surface with canonical divisor `K`, the sum of zero
multiplicities of a Strebel differential on `(P, L)` equals `2 * deg K + 2 * P.card`. -/
theorem IsStrebelOn.sum_zero_order_eq [CompactSpace X] [ConnectedSpace X] [T2Space X]
    [IsManifold 𝓘(ℂ) 1 X] {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    {K : AlgebraicGeometry.WeilDivisor X} (hq : q.IsStrebelOn P L) (hK : IsCanonicalDivisor K) :
    ∑ z ∈ q.zeroFinset, AlgebraicGeometry.WeilDivisor.coeff q.divisor z =
      2 * AlgebraicGeometry.WeilDivisor.degree K + 2 * (P.card : ℤ) := by
  classical
  have hm := hq.meromorphicAt
  have hnt := hq.order_ne_top
  have hdeg := degree_divisor_eq_two_mul_canonical hm hnt hK
  have hdeg_sum : AlgebraicGeometry.WeilDivisor.degree q.divisor =
      ∑ x ∈ q.divisor.support, AlgebraicGeometry.WeilDivisor.coeff q.divisor x := rfl
  rw [hdeg_sum, q.support_divisor_eq_poleFinset_union_zeroFinset,
    Finset.sum_union q.disjoint_poleFinset_zeroFinset] at hdeg
  have hPeq : q.poleFinset = P := hq.poleFinset_eq
  have hsumP : ∑ p ∈ q.poleFinset, AlgebraicGeometry.WeilDivisor.coeff q.divisor p =
      -2 * (P.card : ℤ) := by
    have h2 : ∀ p ∈ q.poleFinset, AlgebraicGeometry.WeilDivisor.coeff q.divisor p = -2 :=
      fun p hp ↦ by rw [coeff_divisor hm, (hq.isStrebelRingPole (hPeq ▸ hp)).2.2.1]; rfl
    rw [Finset.sum_congr rfl h2, Finset.sum_const, hPeq, nsmul_eq_mul]; ring
  omega

/-- A biholomorphism has local multiplicity `1` at every point. -/
theorem localMultiplicity_diffeomorph [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) X]
    [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) Y] (e : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) (y : Y) :
    localMultiplicity e y = 1 := by
  have : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  have : IsManifold 𝓘(ℂ) 1 Y := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  let g := (chartAt ℂ (e y) ∘ e) ∘ (chartAt ℂ y).symm
  let h := (chartAt ℂ (e.symm (e y)) ∘ e.symm) ∘ (chartAt ℂ (e y)).symm
  have hg := analyticAt_chartAt_comp_comp_chartAt_symm (x := y)
    (Eventually.of_forall fun u ↦ e.contMDiff.mdifferentiable (by simp) u)
  have hh := analyticAt_chartAt_comp_comp_chartAt_symm (x := e y)
    (Eventually.of_forall fun u ↦ e.symm.contMDiff.mdifferentiable (by simp) u)
  have hcomp : h ∘ g =ᶠ[𝓝 (chartAt ℂ y y)] id := by
    have hsrc := (e.continuous.continuousAt.comp ((chartAt ℂ y).continuousAt_symm
      ((chartAt ℂ y).map_source (mem_chart_source ℂ y)))).preimage_mem_nhds
        ((chartAt ℂ (e y)).open_source.mem_nhds (by
          rw [comp_apply, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
          exact mem_chart_source ℂ (e y)))
    filter_upwards [(chartAt ℂ y).open_target.mem_nhds
      ((chartAt ℂ y).map_source (mem_chart_source ℂ y)), hsrc] with z hz hez
    have hez' : e ((chartAt ℂ y).symm z) ∈ (chartAt ℂ (e y)).source := hez
    simp only [h, g, comp_apply, id_eq, e.symm_apply_apply]
    rw [(chartAt ℂ (e y)).left_inv hez', e.symm_apply_apply, (chartAt ℂ y).right_inv hz]
  have hgy : g (chartAt ℂ y y) = chartAt ℂ (e y) (e y) := by
    simp [g, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
  have hd1 : deriv h (g (chartAt ℂ y y)) * deriv g (chartAt ℂ y y) = 1 :=
    ((hgy ▸ hh.differentiableAt.hasDerivAt).comp _ hg.differentiableAt.hasDerivAt).unique
      ((hasDerivAt_id (chartAt ℂ y y)).congr_of_eventuallyEq hcomp)
  rw [localMultiplicity_def, analyticOrderNatAt]
  simpa [g, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)] using congrArg ENat.toNat
    (hg.analyticOrderAt_sub_eq_one_of_deriv_ne_zero (right_ne_zero_of_mul_eq_one hd1))

/-- A biholomorphism is not eventually constant at any point. -/
theorem not_eventuallyConst_diffeomorph (e : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) (y : Y) :
    ¬ EventuallyConst e (𝓝 y) := by
  have : Nonempty X := ⟨e y⟩
  intro hc; obtain ⟨c, hc⟩ := eventuallyConst_iff_exists_eventuallyEq.mp hc
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    ((chartAt ℂ y).open_target.mem_nhds ((chartAt ℂ y).map_source (mem_chart_source ℂ y)))
    (((chartAt ℂ y).continuousAt_symm ((chartAt ℂ y).map_source (mem_chart_source ℂ y))).eventually
      (by rwa [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)] : ∀ᶠ u in 𝓝 ((chartAt ℂ y).symm
        (chartAt ℂ y y)), e u = c)))
  have h0 : chartAt ℂ y y ∈ Metric.ball (chartAt ℂ y y) r := Metric.mem_ball_self hr
  have h1 : chartAt ℂ y y + ((r / 2 : ℝ) : ℂ) ∈ Metric.ball (chartAt ℂ y y) r := by
    simp [Metric.mem_ball, dist_eq_norm, abs_of_pos hr]; linarith
  have hz := congrArg (chartAt ℂ y) (e.injective ((hsub h0).2.trans (hsub h1).2.symm))
  rw [(chartAt ℂ y).right_inv (hsub h0).1, (chartAt ℂ y).right_inv (hsub h1).1] at hz
  have hre := congrArg Complex.re hz; simp only [Complex.add_re, Complex.ofReal_re] at hre; linarith

/-- Pulling back a Strebel differential along a biholomorphism `e : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X`
yields a Strebel differential on `P.map e.symm.toEquiv.toEmbedding` with profile `L ∘ e`. -/
theorem IsStrebelOn.pullback_diffeomorph [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) X]
    [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) Y] {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (hq : q.IsStrebelOn P L) (e : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) :
    (q.pullback e).IsStrebelOn (P.map e.symm.toEquiv.toEmbedding) (L ∘ e) := by
  have : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  have : IsManifold 𝓘(ℂ) 1 Y := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  have he_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := e.contMDiff.mdifferentiable (by simp)
  have hes_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm := e.symm.contMDiff.mdifferentiable (by simp)
  refine ⟨fun y ↦ (hq.meromorphicAt (e y)).pullback (Eventually.of_forall fun u ↦ he_md u),
    fun y hy ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_, ?_⟩
  · have hey : e y ∉ P := fun hmem ↦ hy (Finset.mem_map.mpr ⟨e y, hmem, by simp⟩)
    have hf : ∀ᶠ u in 𝓝 y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e u := Eventually.of_forall fun u ↦ he_md u
    have hg := analyticAt_chartAt_comp_comp_chartAt_symm hf
    have hq' : AnalyticAt ℂ (q.coeff (chartAt ℂ (e y)))
        (((chartAt ℂ (e y) ∘ e) ∘ (chartAt ℂ y).symm) (chartAt ℂ y y)) := by
      simpa only [comp_apply, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)] using
        (holomorphicAt_def q (e y)).mp (hq.holomorphicAt_of_notMem hey)
    rw [holomorphicAt_def]
    exact ((hq'.comp hg).mul (hg.deriv.pow 2)).congr (q.coeff_pullback_eventuallyEq hf).symm
  · obtain ⟨x, hxP, rfl⟩ := Finset.mem_map.mp hp
    have hpb := (by rw [e.apply_symm_apply]; exact hq.isStrebelRingPole hxP :
      q.IsStrebelRingPole (e (e.symm x)) (L (e (e.symm x)))).pullback
      (Eventually.of_forall fun u ↦ he_md u) (not_eventuallyConst_diffeomorph e (e.symm x))
    rwa [localMultiplicity_diffeomorph e (e.symm x), Nat.cast_one, one_mul] at hpb
  · obtain ⟨x, hxP, rfl⟩ := Finset.mem_map.mp hp
    have h0 : q (e (e.symm x)) = 0 := by rw [e.apply_symm_apply]; exact hq.apply_eq_zero hxP
    exact ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
      simp only [pullback_apply, Diffeomorph.coe_toEquiv, Function.Embedding.coeFn_mk, h0]; rfl
  · obtain ⟨U, φ, ψ, hU, hdisj, hdense, hchart⟩ := hq.2.2.2.2
    let idx : (P.map e.symm.toEquiv.toEmbedding) → P := fun p ↦ ⟨e p.val, by
      obtain ⟨x, hxP, hxp⟩ :=
          Finset.mem_map.mp p.property; rwa [show e p.val = x by rw [← hxp]; simp]⟩
    refine ⟨fun p ↦ e ⁻¹' U (idx p), fun p z ↦ e.symm (φ (idx p) z), fun p y ↦ ψ (idx p) (e y),
      fun p ↦ ⟨(hU (idx p)).1.preimage e.continuous, (hU (idx p)).2⟩, fun p₁ p₂ hne ↦
        (hdisj fun h ↦ hne (Subtype.ext (e.injective (congrArg Subtype.val h)))).preimage e, ?_,
      fun p ↦ ?_⟩
    · have hunion : (⋃ p : P.map e.symm.toEquiv.toEmbedding, e ⁻¹' U (idx p)) =
          e ⁻¹' (⋃ q : P, U q) := by
        ext y; simp only [mem_iUnion, mem_preimage]
        exact ⟨fun ⟨p, hp⟩ ↦ ⟨idx p, hp⟩, fun ⟨q, hqU⟩ ↦
          ⟨⟨e.symm q.val, Finset.mem_map.mpr ⟨q.val, q.property, rfl⟩⟩, by
            rwa [show idx ⟨e.symm q.val, Finset.mem_map.mpr ⟨q.val, q.property, rfl⟩⟩ = q from
              Subtype.ext (e.apply_symm_apply q.val)]⟩⟩
      rw [hunion]; exact hdense.preimage e.toHomeomorph.isOpenMap
    · obtain ⟨hφm, hψm, hleft, hright, hφ0, hφd, hψd, hcoeff⟩ := hchart (idx p)
      refine ⟨fun z hz ↦ by simp only [mem_preimage, e.apply_symm_apply]; exact hφm hz,
        fun y hy ↦ hψm hy, fun z hz ↦ by simp only [e.apply_symm_apply]; exact hleft hz,
        fun y hy ↦ by simp only [hright hy, e.symm_apply_apply],
        by simp only [hφ0, idx, e.symm_apply_apply], hes_md.comp_mdifferentiableOn hφd,
        hψd.comp he_md.mdifferentiableOn (fun _ hy ↦ hy), fun z hz ↦ ?_⟩
      have hcomp_at : ((q.pullback e).pullback (fun w ↦ e.symm (φ (idx p) w))) z =
          (q.pullback (φ (idx p))) z := by
        have h1 := (q.pullback_comp_apply (φ := fun w ↦ e.symm (φ (idx p) w)) (ψ := e)
          ((hes_md _).comp z (hφd.mdifferentiableAt (Metric.isOpen_ball.mem_nhds hz.1)))
          (he_md _)).symm
        rwa [show e ∘ (fun w ↦ e.symm (φ (idx p) w)) = φ (idx p) from
          funext fun w ↦ e.apply_symm_apply _] at h1
      rw [show (L ∘ e) p.val = L (idx p).val from rfl, ← hcoeff z hz, coeff_def, coeff_def,
        OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply, id_eq, hcomp_at]

/-- Pulling back a Strebel differential along a biholomorphism yields a Strebel differential. -/
theorem IsStrebel.pullback_diffeomorph [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) X]
    [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) Y] {q : QuadraticDifferential X} (hq : q.IsStrebel)
    (e : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) : (q.pullback e).IsStrebel :=
  let ⟨P, L, hPne, hqP⟩ := hq
  ⟨P.map e.symm.toEquiv.toEmbedding, L ∘ e, hPne.map, hqP.pullback_diffeomorph e⟩

end StrebelPredicate

end QuadraticDifferential

/-- Sharpness obstruction: a quadratic differential cannot be Strebel on `(P, L)` if any pole
`p ∈ P` has nonpositive circumference `L p ≤ 0`. -/
theorem not_isStrebelOn_of_nonpos {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ} (h : ∃ p ∈ P, L p ≤ 0) :
    ¬ q.IsStrebelOn P L := fun hst ↦
  let ⟨_, hp, hle⟩ := h; not_lt_of_ge hle (hst.isStrebelRingPole hp).1

end TauCeti.RiemannSurface
