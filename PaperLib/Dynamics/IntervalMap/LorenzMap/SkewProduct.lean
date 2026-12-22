module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Contracting-Fiber Skew-Product Dynamics and Periodic/Basin Orbit Lifting

This module develops triangular skew-product dynamical systems $F(x, y) = (f(x), g(x, y))$ on
$X \times Y$ with uniform fiber contraction along invariant subsets $S \times K$:

1. **Skew-product carrier & iterate projections (`PaperLib.Dynamics.skewProd`)**: coordinate
   projections, factor semiconjugacy $\pi_1 \circ F = f \circ \pi_1$, iterate first-coordinate
   identity $(F^{[n]}(x, y)).1 = f^{[n]}(x)$, forward invariance of product sets $S \times K$,
   equivariance under product maps `Prod.map`, and base projection of periodic points and minimal
   periods.
2. **Uniform fiber contraction**: for $q$-Lipschitz fibers on $K$ over an $f$-invariant base set
   $S$, the $n$-step vertical fiber distance decays geometrically by $q^n$, and the $n$-step fiber
   map $y \mapsto (F^{[n]}(x, y)).2$ maps $K$ into $K$ with Lipschitz constant $q^n$.
3. **Unique periodic-orbit lifting (`PaperLib.Dynamics.skewProdPeriodicFiber`)**: over a complete
   metric space $Y$ with nonempty closed $K$ and contraction factor $q < 1$, every periodic point
   $x_0 \in S$ of $f$ of positive period $n$ lifts to a unique point $y_0 \in K$ such that
   $(x_0, y_0)$ is $n$-periodic for $F$, preserving `Function.minimalPeriod`.
4. **Basin & orbit convergence lifting**: when $(x_0, y_0) \in S \times K$ is $n$-periodic for $F$,
   $q < 1$, and $x \mapsto (F^{[n]}(x, y_0)).2$ is continuous at $x_0$ within $S$, every orbit in
   $S \times K$ whose base $n$-step subsequence $f^{[k n]}(x)$ converges to $x_0$ satisfies
   $F^{[k n]}(x, y) \to (x_0, y_0)$ (with fixed-point specialization at $n = 1$).
5. **Affine real fiber specialization (`PaperLib.Dynamics.affineSkewFiber`)**: the affine fiber
   family $g(x, y) = c(x) + \alpha(x) y$ on $\mathbb{R}$, together with its Lipschitz and
   $[-1, 1]$-invariance criteria.

## Main declarations

- `PaperLib.Dynamics.skewProd`, `PaperLib.Dynamics.semiconj_fst_skewProd`,
  `PaperLib.Dynamics.iterate_skewProd_fst`, `PaperLib.Dynamics.mapsTo_skewProd_prod`,
  `PaperLib.Dynamics.mapsTo_iterate_skewProd_prod`, `PaperLib.Dynamics.semiconj_prodMap_skewProd`,
  `PaperLib.Dynamics.isPeriodicPt_fst_of_skewProd`,
  `PaperLib.Dynamics.minimalPeriod_fst_dvd_minimalPeriod_skewProd`: skew-product map, factor
  semiconjugacy, product invariance, equivariance, and base periodic-point projection.
- `PaperLib.Dynamics.mapsTo_iterate_skewProd_snd`, `PaperLib.Dynamics.dist_iterate_skewProd_snd_le`,
  `PaperLib.Dynamics.tendsto_dist_iterate_skewProd_snd_zero`,
  `PaperLib.Dynamics.lipschitzOnWith_iterate_skewProd_snd`,
  `PaperLib.Dynamics.pow_lt_one_of_lt_one`: uniform $n$-step fiber contraction and Lipschitz bounds.
- `PaperLib.Dynamics.existsUnique_mem_isPeriodicPt_skewProd`,
  `PaperLib.Dynamics.skewProdPeriodicFiber`, `PaperLib.Dynamics.skewProdPeriodicFiber_mem`,
  `PaperLib.Dynamics.isPeriodicPt_skewProdPeriodicFiber`,
  `PaperLib.Dynamics.eq_skewProdPeriodicFiber_of_isPeriodicPt`,
  `PaperLib.Dynamics.minimalPeriod_skewProd_eq`: unique periodic-orbit lifting and exact
  minimal-period preservation.
- `PaperLib.Dynamics.tendsto_iterate_mul_skewProd_of_isPeriodicPt`,
  `PaperLib.Dynamics.tendsto_iterate_skewProd_of_isFixedPt`: basin and asymptotic orbit convergence
  lifting.
- `PaperLib.Dynamics.affineSkewFiber`, `PaperLib.Dynamics.lipschitzWith_affineSkewFiber`,
  `PaperLib.Dynamics.mapsTo_Icc_neg_one_one_affineSkewFiber`: affine real fiber family and
  contraction/invariance criteria on `ℝ`.

## References

* Nikita V. Barabash, Daria A. Bakalina, Vladimir N. Belykh, *Analytically tractable
  reconstruction of singular hyperbolic and quasi-strange attractors of Lorenz-type systems*,
  arXiv:2505.08770 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set
open scoped NNReal Topology

namespace PaperLib.Dynamics

section Carrier

variable {X Y : Type*}

/-- Triangular skew-product self-map $F(x, y) = (f(x), g(x, y))$ on $X \times Y$ with base factor
map $f : X \to X$ and fiber map $g : X \to Y \to Y$. -/
def skewProd (f : X → X) (g : X → Y → Y) (p : X × Y) : X × Y :=
  (f p.1, g p.1 p.2)

/-- Definitional unfolding of `PaperLib.Dynamics.skewProd` as a self-map on $X \times Y$. -/
theorem skewProd_def (f : X → X) (g : X → Y → Y) :
    skewProd f g = fun p : X × Y ↦ (f p.1, g p.1 p.2) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.skewProd` on $p \in X \times Y$ (kept untagged with
`@[simp]` so `skewProd_mk`, `skewProd_fst`, and `skewProd_snd` remain in `simpNF` normal form). -/
@[grind =]
theorem skewProd_apply (f : X → X) (g : X → Y → Y) (p : X × Y) :
    skewProd f g p = (f p.1, g p.1 p.2) := by
  rfl

/-- Evaluation of `PaperLib.Dynamics.skewProd` on an explicit pair `(x, y)`. -/
@[simp, grind =]
theorem skewProd_mk (f : X → X) (g : X → Y → Y) (x : X) (y : Y) :
    skewProd f g (x, y) = (f x, g x y) := by
  rfl

/-- First projection of `PaperLib.Dynamics.skewProd`. -/
@[simp, grind =]
theorem skewProd_fst (f : X → X) (g : X → Y → Y) (p : X × Y) :
    (skewProd f g p).1 = f p.1 := by
  rfl

/-- Second projection of `PaperLib.Dynamics.skewProd`. -/
@[simp, grind =]
theorem skewProd_snd (f : X → X) (g : X → Y → Y) (p : X × Y) :
    (skewProd f g p).2 = g p.1 p.2 := by
  rfl

/-- The first projection `Prod.fst` semiconjugates `PaperLib.Dynamics.skewProd f g` to the base
map `f`. -/
theorem semiconj_fst_skewProd (f : X → X) (g : X → Y → Y) :
    Semiconj Prod.fst (skewProd f g) f :=
  fun _ ↦ rfl

/-- First coordinate of the $n$-th iterate of `PaperLib.Dynamics.skewProd f g`. -/
@[simp, grind =]
theorem iterate_skewProd_fst (f : X → X) (g : X → Y → Y) (n : ℕ) (p : X × Y) :
    ((skewProd f g)^[n] p).1 = f^[n] p.1 :=
  (semiconj_fst_skewProd f g).iterate_right n p

/-- Product set forward invariance under `PaperLib.Dynamics.skewProd`: if $f$ maps $S$ into $S$
and $g(x, \cdot)$ maps $K$ into $K$ for every $x \in S$, then `skewProd f g` maps $S \times K$
into $S \times K$. -/
theorem mapsTo_skewProd_prod {f : X → X} {g : X → Y → Y} {S : Set X} {K : Set Y}
    (hf : MapsTo f S S) (hg : ∀ x ∈ S, MapsTo (g x) K K) :
    MapsTo (skewProd f g) (S ×ˢ K) (S ×ˢ K) :=
  fun _ hp ↦ ⟨hf hp.1, hg _ hp.1 hp.2⟩

/-- Product set forward invariance under all iterates `(skewProd f g)^[n]`. -/
theorem mapsTo_iterate_skewProd_prod {f : X → X} {g : X → Y → Y} {S : Set X} {K : Set Y}
    (hf : MapsTo f S S) (hg : ∀ x ∈ S, MapsTo (g x) K K) (n : ℕ) :
    MapsTo (skewProd f g)^[n] (S ×ˢ K) (S ×ˢ K) :=
  (mapsTo_skewProd_prod hf hg).iterate n

/-- For every base point $x \in S$ and iterate $n \in \mathbb{N}$, the $n$-step vertical fiber map
$y \mapsto ((skewProd f g)^{[n]}(x, y)).2$ maps $K$ into $K$. -/
theorem mapsTo_iterate_skewProd_snd {f : X → X} {g : X → Y → Y} {S : Set X} {K : Set Y}
    (hf : MapsTo f S S) (hg : ∀ x ∈ S, MapsTo (g x) K K) {x : X} (hx : x ∈ S) (n : ℕ) :
    MapsTo (fun y ↦ ((skewProd f g)^[n] (x, y)).2) K K :=
  fun _ hy ↦ (mapsTo_iterate_skewProd_prod hf hg n ⟨hx, hy⟩).2

/-- Equivariance of `PaperLib.Dynamics.skewProd` under a product transformation `Prod.map τX τY`
whenever `τX` semiconjugates `f` to `f` and `g` intertwines `(τX, τY)`. -/
theorem semiconj_prodMap_skewProd {f : X → X} {g : X → Y → Y} {τX : X → X} {τY : Y → Y}
    (hτX : Semiconj τX f f) (hτY : ∀ x y, g (τX x) (τY y) = τY (g x y)) :
    Semiconj (Prod.map τX τY) (skewProd f g) (skewProd f g) := by
  intro ⟨x, y⟩
  exact Prod.ext (hτX x) (hτY x y).symm

/-- Base projection of periodic points: if $p$ is $n$-periodic for `skewProd f g`, then $p.1$ is
$n$-periodic for $f$. -/
theorem isPeriodicPt_fst_of_skewProd {f : X → X} {g : X → Y → Y} {n : ℕ}
    {p : X × Y} (hp : IsPeriodicPt (skewProd f g) n p) :
    IsPeriodicPt f n p.1 :=
  hp.map (semiconj_fst_skewProd f g)

/-- The base minimal period `minimalPeriod f p.1` divides `minimalPeriod (skewProd f g) p`. -/
theorem minimalPeriod_fst_dvd_minimalPeriod_skewProd (f : X → X) (g : X → Y → Y) (p : X × Y) :
    minimalPeriod f p.1 ∣ minimalPeriod (skewProd f g) p :=
  (isPeriodicPt_fst_of_skewProd (isPeriodicPt_minimalPeriod (skewProd f g) p)).minimalPeriod_dvd

/-- Exact minimal-period preservation: when $(x_0, y_0) \in S \times K$ is periodic of positive
period `minimalPeriod f x₀` for `skewProd f g`, its minimal period under `skewProd f g` equals
`minimalPeriod f x₀`. -/
theorem minimalPeriod_skewProd_eq {f : X → X} {g : X → Y → Y} {S : Set X} {K : Set Y} {x₀ : X}
    (hx₀ : x₀ ∈ S) {y₀ : Y} (hy₀ : y₀ ∈ K) (hpos : 0 < minimalPeriod f x₀)
    (hper : IsPeriodicPt (skewProd f g) (minimalPeriod f x₀) (x₀, y₀)) :
    minimalPeriod (skewProd f g) (x₀, y₀) = minimalPeriod f x₀ := by
  let p : ↥(S ×ˢ K) := ⟨(x₀, y₀), hx₀, hy₀⟩
  have hp_per : IsPeriodicPt (skewProd f g) (minimalPeriod f p.val.1) p.val := hper
  exact le_antisymm (hp_per.minimalPeriod_le hpos)
    (Nat.le_of_dvd (hp_per.minimalPeriod_pos hpos)
      (minimalPeriod_fst_dvd_minimalPeriod_skewProd f g p.val))

end Carrier

section FiberContraction

variable {X Y : Type*} [PseudoMetricSpace Y]

/-- Uniform $n$-step fiber contraction: if $S$ is $f$-invariant and $g(x, \cdot)$ maps $K$ into $K$
with Lipschitz constant $q$ for every $x \in S$, then the vertical distance along iterates starting
at $(x, y_1)$ and $(x, y_2)$ with $x \in S$ and $y_1, y_2 \in K$ is bounded by
$q^n \mathrm{dist}(y_1, y_2)$. -/
theorem dist_iterate_skewProd_snd_le {f : X → X} {g : X → Y → Y} {S : Set X} {K : Set Y}
    {q : ℝ≥0} (hf : MapsTo f S S) (hgK : ∀ x ∈ S, MapsTo (g x) K K)
    (hgL : ∀ x ∈ S, LipschitzOnWith q (g x) K) {x : X} (hx : x ∈ S) {y₁ : Y} (hy₁ : y₁ ∈ K)
    {y₂ : Y} (hy₂ : y₂ ∈ K) (n : ℕ) :
    dist (((skewProd f g)^[n] (x, y₁)).2) (((skewProd f g)^[n] (x, y₂)).2) ≤
      (q : ℝ) ^ n * dist y₁ y₂ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', skewProd_snd, skewProd_snd, iterate_skewProd_fst,
      iterate_skewProd_fst, pow_succ']
    have hxn : f^[n] x ∈ S := hf.iterate n hx
    have hy₁n : ((skewProd f g)^[n] (x, y₁)).2 ∈ K :=
      mapsTo_iterate_skewProd_snd hf hgK hx n hy₁
    have hy₂n : ((skewProd f g)^[n] (x, y₂)).2 ∈ K :=
      mapsTo_iterate_skewProd_snd hf hgK hx n hy₂
    calc
      dist (g (f^[n] x) ((skewProd f g)^[n] (x, y₁)).2)
          (g (f^[n] x) ((skewProd f g)^[n] (x, y₂)).2)
        ≤ (q : ℝ) * dist (((skewProd f g)^[n] (x, y₁)).2) (((skewProd f g)^[n] (x, y₂)).2) :=
        (hgL (f^[n] x) hxn).dist_le_mul _ hy₁n _ hy₂n
      _ ≤ (q : ℝ) * ((q : ℝ) ^ n * dist y₁ y₂) := by
        gcongr
      _ = (q : ℝ) * (q : ℝ) ^ n * dist y₁ y₂ := (mul_assoc _ _ _).symm

/-- Asymptotic fiber synchronization: when $(q : \mathbb{R}) < 1$, any two orbits in $S \times K$
sharing the same initial base coordinate $x \in S$ synchronize asymptotically in $Y$. -/
theorem tendsto_dist_iterate_skewProd_snd_zero {f : X → X} {g : X → Y → Y} {S : Set X} {K : Set Y}
    {q : ℝ≥0} (hf : MapsTo f S S) (hgK : ∀ x ∈ S, MapsTo (g x) K K)
    (hgL : ∀ x ∈ S, LipschitzOnWith q (g x) K) (hq : (q : ℝ) < 1) {x : X} (hx : x ∈ S)
    {y₁ : Y} (hy₁ : y₁ ∈ K) {y₂ : Y} (hy₂ : y₂ ∈ K) :
    Tendsto (fun n ↦ dist (((skewProd f g)^[n] (x, y₁)).2) (((skewProd f g)^[n] (x, y₂)).2))
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ dist_iterate_skewProd_snd_le hf hgK hgL hx hy₁ hy₂ n) ?_
  simpa only [ zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg q) hq).mul_const (dist y₁ y₂)

/-- The $n$-step vertical fiber map $y \mapsto ((skewProd f g)^{[n]}(x, y)).2$ is Lipschitz on $K$
with constant $q^n$ for every $x \in S$ and $n \in \mathbb{N}$. -/
theorem lipschitzOnWith_iterate_skewProd_snd {f : X → X} {g : X → Y → Y} {S : Set X} {K : Set Y}
    {q : ℝ≥0} (hf : MapsTo f S S) (hgK : ∀ x ∈ S, MapsTo (g x) K K)
    (hgL : ∀ x ∈ S, LipschitzOnWith q (g x) K) {x : X} (hx : x ∈ S) (n : ℕ) :
    LipschitzOnWith (q ^ n) (fun y ↦ ((skewProd f g)^[n] (x, y)).2) K := by
  refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
  simpa only [NNReal.coe_pow] using dist_iterate_skewProd_snd_le hf hgK hgL hx hy₁ hy₂ n

/-- For $q < 1$ in $\mathbb{R}_{\ge 0}$ and $0 < n$, the $n$-th power satisfies $q^n < 1$. -/
theorem pow_lt_one_of_lt_one {q : ℝ≥0} (hq : q < 1) {n : ℕ} (hn : 0 < n) : q ^ n < 1 :=
  pow_lt_one₀ zero_le hq hn.ne'

end FiberContraction

section PeriodicLift

variable {X Y : Type*} [MetricSpace Y] [CompleteSpace Y]

/-- Unique periodic-orbit lifting for contracting-fiber skew products: if $S$ is $f$-invariant,
$K \subseteq Y$ is nonempty and closed, every fiber $g(x, \cdot)$ ($x \in S$) maps $K$ into $K$
with Lipschitz constant $q < 1$, and $x_0 \in S$ is $n$-periodic for $f$ ($n > 0$), then there
exists a unique $y_0 \in K$ such that $(x_0, y_0)$ is $n$-periodic for `skewProd f g`. -/
theorem existsUnique_mem_isPeriodicPt_skewProd {f : X → X} {g : X → Y → Y} {S : Set X}
    {K : Set Y} {q : ℝ≥0} (hf : MapsTo f S S) (hKc : IsClosed K) (hKne : K.Nonempty)
    (hgK : ∀ x ∈ S, MapsTo (g x) K K) (hq : q < 1) (hgL : ∀ x ∈ S, LipschitzOnWith q (g x) K)
    {x₀ : X} (hx₀ : x₀ ∈ S) {n : ℕ} (hn : 0 < n) (hper : IsPeriodicPt f n x₀) :
    ∃! y₀, y₀ ∈ K ∧ IsPeriodicPt (skewProd f g) n (x₀, y₀) := by
  let φ : Y → Y := fun y ↦ ((skewProd f g)^[n] (x₀, y)).2
  have hmaps : MapsTo φ K K := mapsTo_iterate_skewProd_snd hf hgK hx₀ n
  have hlip : LipschitzOnWith (q ^ n) φ K := lipschitzOnWith_iterate_skewProd_snd hf hgK hgL hx₀ n
  have hcon : ContractingWith (q ^ n) (hmaps.restrict φ K K) :=
    ⟨pow_lt_one_of_lt_one hq hn, hmaps.lipschitzOnWith_iff_restrict.mp hlip⟩
  obtain ⟨y_init, hy_init⟩ := hKne
  obtain ⟨y₀, hy₀K, hfix, -, -⟩ :=
    hcon.exists_fixedPoint' hKc.isComplete hmaps hy_init (edist_ne_top _ _)
  have hper_iff : ∀ y, IsPeriodicPt (skewProd f g) n (x₀, y) ↔ IsFixedPt φ y := by
    intro y
    rw [IsPeriodicPt, IsFixedPt, Prod.ext_iff, iterate_skewProd_fst]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hper, h⟩⟩
  refine ⟨y₀, ⟨hy₀K, (hper_iff y₀).mpr hfix⟩, ?_⟩
  rintro y ⟨hyK, hy_per⟩
  have hy_fix : IsFixedPt φ y := (hper_iff y).mp hy_per
  have hsub_y : IsFixedPt (hmaps.restrict φ K K) ⟨y, hyK⟩ := Subtype.ext hy_fix
  have hsub_y₀ : IsFixedPt (hmaps.restrict φ K K) ⟨y₀, hy₀K⟩ := Subtype.ext hfix
  exact congrArg Subtype.val (hcon.fixedPoint_unique' hsub_y hsub_y₀)

/-- The unique vertical coordinate $y_0 \in K$ lifting an $n$-periodic base point $x_0 \in S$ of
$f$ ($0 < n$) to an $n$-periodic point $(x_0, y_0)$ of `skewProd f g`. -/
noncomputable def skewProdPeriodicFiber {f : X → X} {g : X → Y → Y} {S : Set X} {K : Set Y}
    {q : ℝ≥0} (hf : MapsTo f S S) (hKc : IsClosed K) (hKne : K.Nonempty)
    (hgK : ∀ x ∈ S, MapsTo (g x) K K) (hq : q < 1) (hgL : ∀ x ∈ S, LipschitzOnWith q (g x) K)
    {x₀ : X} (hx₀ : x₀ ∈ S) {n : ℕ} (hn : 0 < n) (hper : IsPeriodicPt f n x₀) : Y :=
  (existsUnique_mem_isPeriodicPt_skewProd hf hKc hKne hgK hq hgL hx₀ hn hper).choose

/-- `PaperLib.Dynamics.skewProdPeriodicFiber` belongs to the invariant fiber subset $K$. -/
theorem skewProdPeriodicFiber_mem {f : X → X} {g : X → Y → Y} {S : Set X} {K : Set Y} {q : ℝ≥0}
    (hf : MapsTo f S S) (hKc : IsClosed K) (hKne : K.Nonempty)
    (hgK : ∀ x ∈ S, MapsTo (g x) K K) (hq : q < 1) (hgL : ∀ x ∈ S, LipschitzOnWith q (g x) K)
    {x₀ : X} (hx₀ : x₀ ∈ S) {n : ℕ} (hn : 0 < n) (hper : IsPeriodicPt f n x₀) :
    skewProdPeriodicFiber hf hKc hKne hgK hq hgL hx₀ hn hper ∈ K :=
  (existsUnique_mem_isPeriodicPt_skewProd hf hKc hKne hgK hq hgL hx₀ hn hper).choose_spec.1.1

/-- Pairing $x_0$ with `PaperLib.Dynamics.skewProdPeriodicFiber` produces an $n$-periodic point
of `skewProd f g`. -/
theorem isPeriodicPt_skewProdPeriodicFiber {f : X → X} {g : X → Y → Y} {S : Set X} {K : Set Y}
    {q : ℝ≥0} (hf : MapsTo f S S) (hKc : IsClosed K) (hKne : K.Nonempty)
    (hgK : ∀ x ∈ S, MapsTo (g x) K K) (hq : q < 1) (hgL : ∀ x ∈ S, LipschitzOnWith q (g x) K)
    {x₀ : X} (hx₀ : x₀ ∈ S) {n : ℕ} (hn : 0 < n) (hper : IsPeriodicPt f n x₀) :
    IsPeriodicPt (skewProd f g) n
      (x₀, skewProdPeriodicFiber hf hKc hKne hgK hq hgL hx₀ hn hper) :=
  (existsUnique_mem_isPeriodicPt_skewProd hf hKc hKne hgK hq hgL hx₀ hn hper).choose_spec.1.2

/-- Uniqueness of `PaperLib.Dynamics.skewProdPeriodicFiber`: any $y \in K$ making $(x_0, y)$
$n$-periodic for `skewProd f g` coincides with `skewProdPeriodicFiber`. -/
theorem eq_skewProdPeriodicFiber_of_isPeriodicPt {f : X → X} {g : X → Y → Y} {S : Set X}
    {K : Set Y} {q : ℝ≥0} (hf : MapsTo f S S) (hKc : IsClosed K) (hKne : K.Nonempty)
    (hgK : ∀ x ∈ S, MapsTo (g x) K K) (hq : q < 1) (hgL : ∀ x ∈ S, LipschitzOnWith q (g x) K)
    {x₀ : X} (hx₀ : x₀ ∈ S) {n : ℕ} (hn : 0 < n) (hper : IsPeriodicPt f n x₀) {y : Y}
    (hyK : y ∈ K) (hy_per : IsPeriodicPt (skewProd f g) n (x₀, y)) :
    y = skewProdPeriodicFiber hf hKc hKne hgK hq hgL hx₀ hn hper :=
  (existsUnique_mem_isPeriodicPt_skewProd hf hKc hKne hgK hq hgL hx₀ hn hper).choose_spec.2 y
    ⟨hyK, hy_per⟩

end PeriodicLift

section BasinLift

/-- Sublinear dissipative recurrence lemma: if $0 \le u_k$, $0 \le \rho < 1$, $u_{k + 1} \le
\rho u_k + \delta_k$ for all $k$, and $\delta_k \to 0$, then $u_k \to 0$. -/
private lemma tendsto_zero_of_nonneg_le_mul_add {u δ : ℕ → ℝ} {ρ : ℝ}
    (hu_nonneg : ∀ k, 0 ≤ u k) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hrec : ∀ k, u (k + 1) ≤ ρ * u k + δ k) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hε_half : 0 < ε / 2 * (1 - ρ) := mul_pos (half_pos hε) h1ρ
  rw [Metric.tendsto_atTop] at hδ
  obtain ⟨N, hN⟩ := hδ (ε / 2 * (1 - ρ)) hε_half
  have hδ_le : ∀ j, δ (N + j) ≤ ε / 2 * (1 - ρ) := by
    intro j
    have hj := hN (N + j) (Nat.le_add_right N j)
    rw [Real.dist_0_eq_abs] at hj
    exact (le_abs_self _).trans hj.le
  have hbound : ∀ m, u (N + m) ≤ ρ ^ m * u N + ε / 2 := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.add_zero, pow_zero, one_mul]
      linarith
    | succ m ih =>
      rw [Nat.add_succ]
      calc
        u (N + m + 1) ≤ ρ * u (N + m) + δ (N + m) := hrec (N + m)
        _ ≤ ρ * (ρ ^ m * u N + ε / 2) + ε / 2 * (1 - ρ) := by
          gcongr
          exact hδ_le m
        _ = ρ ^ (m + 1) * u N + ε / 2 := by ring
  have hpow : Tendsto (fun m : ℕ ↦ ρ ^ m * u N) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).mul_const (u N)
  rw [Metric.tendsto_atTop] at hpow
  obtain ⟨M, hM⟩ := hpow (ε / 2) (half_pos hε)
  refine ⟨N + M, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = N + m :=
    ⟨k - N, (Nat.add_sub_of_le (le_trans (Nat.le_add_right N M) hk)).symm⟩
  have hm : M ≤ m := Nat.le_of_add_le_add_left hk
  have hm_pow := hM m hm
  rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hρ₀ m) (hu_nonneg N))] at hm_pow
  rw [Real.dist_0_eq_abs, abs_of_nonneg (hu_nonneg (N + m))]
  linarith [hbound m]

variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]

/-- Basin and orbit convergence lifting for contracting-fiber skew products: suppose $S$ is
$f$-invariant, every fiber $g(x, \cdot)$ ($x \in S$) maps $K$ into $K$ with Lipschitz constant
$q < 1$, $(x_0, y_0) \in S \times K$ is $n$-periodic ($0 < n$) for `skewProd f g`, and the $n$-step
vertical map $x \mapsto ((skewProd f g)^{[n]}(x, y_0)).2$ tends to $y_0$ along $\mathcal{N}_S(x_0)$.
Then for every $(x, y) \in S \times K$ whose base $n$-step orbit $f^{[k n]}(x)$ converges to $x_0$,
the full $n$-step skew-product orbit $(skewProd f g)^{[k n]}(x, y)$ converges to $(x_0, y_0)$. -/
theorem tendsto_iterate_mul_skewProd_of_isPeriodicPt {f : X → X} {g : X → Y → Y} {S : Set X}
    {K : Set Y} {q : ℝ≥0} (hf : MapsTo f S S) (hgK : ∀ x ∈ S, MapsTo (g x) K K)
    (hq : (q : ℝ) < 1) (hgL : ∀ x ∈ S, LipschitzOnWith q (g x) K) {n : ℕ} (hn : 0 < n)
    {x₀ : X} (hx₀ : x₀ ∈ S) {y₀ : Y} (hy₀ : y₀ ∈ K)
    (hper : IsPeriodicPt (skewProd f g) n (x₀, y₀))
    (hcont : Tendsto (fun x ↦ ((skewProd f g)^[n] (x, y₀)).2) (𝓝[S] x₀) (𝓝 y₀))
    {x : X} (hx : x ∈ S) {y : Y} (hy : y ∈ K)
    (hbase : Tendsto (fun k : ℕ ↦ f^[k * n] x) atTop (𝓝 x₀)) :
    Tendsto (fun k : ℕ ↦ (skewProd f g)^[k * n] (x, y)) atTop (𝓝 (x₀, y₀)) := by
  rw [Prod.tendsto_iff]
  refine ⟨?_, ?_⟩
  · simpa only [iterate_skewProd_fst] using hbase
  · let p₀ : ↥(S ×ˢ K) := ⟨(x₀, y₀), hx₀, hy₀⟩
    let xSeq : ℕ → X := fun k ↦ f^[k * n] x
    let ySeq : ℕ → Y := fun k ↦ ((skewProd f g)^[k * n] (x, y)).2
    have hxSeq : ∀ k, xSeq k ∈ S := fun k ↦ hf.iterate (k * n) hx
    have hySeq : ∀ k, ySeq k ∈ K := fun k ↦ mapsTo_iterate_skewProd_snd hf hgK hx (k * n) hy
    have hy₀_eq : ((skewProd f g)^[n] p₀.val).2 = p₀.val.2 := congrArg Prod.snd hper.eq
    have hstep : ∀ k, (skewProd f g)^[(k + 1) * n] (x, y) =
        (skewProd f g)^[n] (xSeq k, ySeq k) := by
      intro k
      rw [Nat.add_one_mul, add_comm, iterate_add_apply]
      have hpair : (skewProd f g)^[k * n] (x, y) = (xSeq k, ySeq k) :=
        Prod.ext (iterate_skewProd_fst f g (k * n) (x, y)) rfl
      rw [hpair]
    let δ : ℕ → ℝ := fun k ↦
      dist (((skewProd f g)^[n] (xSeq k, p₀.val.2)).2) (((skewProd f g)^[n] p₀.val).2)
    have hbase_nhdsWithin : Tendsto xSeq atTop (𝓝[S] p₀.val.1) :=
      tendsto_nhdsWithin_iff.mpr ⟨hbase, Eventually.of_forall hxSeq⟩
    have hcont' : Tendsto (fun z ↦ ((skewProd f g)^[n] (z, p₀.val.2)).2) (𝓝[S] p₀.val.1)
        (𝓝 (((skewProd f g)^[n] p₀.val).2)) := by
      simpa only [hy₀_eq] using hcont
    have hδ : Tendsto δ atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp (hcont'.comp hbase_nhdsWithin)
    have hq_nn : q < 1 := hq
    have hρ₁ : ((q : ℝ) ^ n) < 1 := by
      exact_mod_cast pow_lt_one_of_lt_one hq_nn hn
    have hρ₀ : 0 ≤ (q : ℝ) ^ n := pow_nonneg (NNReal.coe_nonneg q) n
    have hrec : ∀ k, dist (ySeq (k + 1)) p₀.val.2 ≤ (q : ℝ) ^ n * dist (ySeq k) p₀.val.2 + δ k := by
      intro k
      have hy_next : ySeq (k + 1) = ((skewProd f g)^[n] (xSeq k, ySeq k)).2 :=
        congrArg Prod.snd (hstep k)
      rw [hy_next]
      calc
        dist (((skewProd f g)^[n] (xSeq k, ySeq k)).2) p₀.val.2
          = dist (((skewProd f g)^[n] (xSeq k, ySeq k)).2)
              (((skewProd f g)^[n] p₀.val).2) := by rw [hy₀_eq]
        _ ≤ dist (((skewProd f g)^[n] (xSeq k, ySeq k)).2)
              (((skewProd f g)^[n] (xSeq k, p₀.val.2)).2) + δ k := dist_triangle _ _ _
        _ ≤ (q : ℝ) ^ n * dist (ySeq k) p₀.val.2 + δ k := by
          gcongr
          exact dist_iterate_skewProd_snd_le hf hgK hgL (hxSeq k) (hySeq k) p₀.property.2 n
    exact tendsto_iff_dist_tendsto_zero.mpr
      (tendsto_zero_of_nonneg_le_mul_add (fun _ ↦ dist_nonneg) hρ₀ hρ₁ hrec hδ)

/-- Fixed-point ($n = 1$) specialization of basin and orbit convergence lifting: if $(x_0, y_0) \in
S \times K$ is a fixed point of `skewProd f g`, $q < 1$, and $x \mapsto g(x, y_0)$ tends to $y_0$
along $\mathcal{N}_S(x_0)$, then every $(x, y) \in S \times K$ with $f^{[k]}(x) \to x_0$ satisfies
$(skewProd f g)^{[k]}(x, y) \to (x_0, y_0)$. -/
theorem tendsto_iterate_skewProd_of_isFixedPt {f : X → X} {g : X → Y → Y} {S : Set X} {K : Set Y}
    {q : ℝ≥0} (hf : MapsTo f S S) (hgK : ∀ x ∈ S, MapsTo (g x) K K) (hq : (q : ℝ) < 1)
    (hgL : ∀ x ∈ S, LipschitzOnWith q (g x) K) {x₀ : X} (hx₀ : x₀ ∈ S) {y₀ : Y} (hy₀ : y₀ ∈ K)
    (hfix : IsFixedPt (skewProd f g) (x₀, y₀))
    (hcont : Tendsto (fun x ↦ g x y₀) (𝓝[S] x₀) (𝓝 y₀)) {x : X} (hx : x ∈ S) {y : Y} (hy : y ∈ K)
    (hbase : Tendsto (fun k : ℕ ↦ f^[k] x) atTop (𝓝 x₀)) :
    Tendsto (fun k : ℕ ↦ (skewProd f g)^[k] (x, y)) atTop (𝓝 (x₀, y₀)) := by
  simpa only [mul_one] using
    tendsto_iterate_mul_skewProd_of_isPeriodicPt hf hgK hq hgL Nat.one_pos hx₀ hy₀
      (hfix.isPeriodicPt 1) (by simpa using hcont) hx hy
      (by simpa only [mul_one] using hbase)

end BasinLift

section AffineRealFiber

variable {X : Type*}

/-- Affine real skew-product fiber map $g(x, y) = c(x) + \alpha(x) y$ on $\mathbb{R}$, modeling the
vertical return dynamics of piecewise-smooth Lorenz-type Poincaré maps. -/
def affineSkewFiber (c α : X → ℝ) (x : X) (y : ℝ) : ℝ :=
  c x + α x * y

/-- Definitional unfolding of `PaperLib.Dynamics.affineSkewFiber`. -/
theorem affineSkewFiber_def (c α : X → ℝ) (x : X) :
    affineSkewFiber c α x = fun y : ℝ ↦ c x + α x * y := by
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.affineSkewFiber`. -/
@[simp, grind =]
theorem affineSkewFiber_apply (c α : X → ℝ) (x : X) (y : ℝ) :
    affineSkewFiber c α x y = c x + α x * y := by
  rfl

/-- For every base point $x \in X$ with $|\alpha(x)| \le q$, the fiber map
`affineSkewFiber c α x` is globally $q$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_affineSkewFiber {c α : X → ℝ} {q : ℝ≥0} {x : X} (hα : |α x| ≤ q) :
    LipschitzWith q (affineSkewFiber c α x) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [affineSkewFiber_apply, affineSkewFiber_apply, Real.dist_eq, Real.dist_eq,
    add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right hα (abs_nonneg (y₁ - y₂))

/-- When $|c(x)| + |\alpha(x)| \le 1$, the affine fiber map `affineSkewFiber c α x` maps the
compact unit interval $[-1, 1]$ into itself. -/
theorem mapsTo_Icc_neg_one_one_affineSkewFiber {c α : X → ℝ} {x : X}
    (h : |c x| + |α x| ≤ 1) :
    MapsTo (affineSkewFiber c α x) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) := by
  intro y hy
  rw [mem_Icc, ← abs_le] at hy ⊢
  rw [affineSkewFiber_apply]
  calc
    |c x + α x * y| ≤ |c x| + |α x * y| := abs_add_le _ _
    _ = |c x| + |α x| * |y| := by rw [abs_mul]
    _ ≤ |c x| + |α x| * 1 := by gcongr
    _ = |c x| + |α x| := by ring
    _ ≤ 1 := h

/-- Concrete `[Nontrivial]` contracting-fiber witness on $\mathbb{R} \times \mathbb{R}$ with
contraction factor $q = 1 / 2$: for $f(x) = -x$ on $S = [-1, 1]$ and $g(x, y) = \frac{1}{2} x +
\frac{1}{2} y$ on $K = [-1, 1]$, the period-$2$ base point $x_0 = 1$ lifts uniquely in $[-1, 1]$ to
$y_0 = -1 / 3$, with exact minimal period $2$. -/
private theorem contracting_affineSkewProd_witness :
    Nontrivial (ℝ × ℝ) ∧
      MapsTo (skewProd (fun x : ℝ ↦ -x)
        (affineSkewFiber (fun x : ℝ ↦ (1 / 2 : ℝ) * x) (fun _ : ℝ ↦ (1 / 2 : ℝ))))
        (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1,
        LipschitzOnWith (1 / 2 : ℝ≥0)
          (affineSkewFiber (fun x : ℝ ↦ (1 / 2 : ℝ) * x) (fun _ : ℝ ↦ (1 / 2 : ℝ)) x)
          (Icc (-1 : ℝ) 1)) ∧
      (∃! y₀, y₀ ∈ Icc (-1 : ℝ) 1 ∧
        IsPeriodicPt (skewProd (fun x : ℝ ↦ -x)
          (affineSkewFiber (fun x : ℝ ↦ (1 / 2 : ℝ) * x) (fun _ : ℝ ↦ (1 / 2 : ℝ))))
          2 ((1 : ℝ), y₀)) ∧
      minimalPeriod (skewProd (fun x : ℝ ↦ -x)
        (affineSkewFiber (fun x : ℝ ↦ (1 / 2 : ℝ) * x) (fun _ : ℝ ↦ (1 / 2 : ℝ))))
        ((1 : ℝ), (-1 / 3 : ℝ)) = 2 := by
  let f : ℝ → ℝ := fun x ↦ -x
  let c : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
  let α : ℝ → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let g : ℝ → ℝ → ℝ := affineSkewFiber c α
  have hf : MapsTo f (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) := by
    rintro x ⟨hx₁, hx₂⟩
    exact ⟨by linarith, by linarith⟩
  have hgK : ∀ x ∈ Icc (-1 : ℝ) 1, MapsTo (g x) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) := by
    intro x hx
    apply mapsTo_Icc_neg_one_one_affineSkewFiber
    rw [mem_Icc, ← abs_le] at hx
    change |(1 / 2 : ℝ) * x| + |(1 / 2 : ℝ)| ≤ 1
    rw [abs_mul, abs_of_nonneg (by positivity)]
    linarith
  have hgL : ∀ x ∈ Icc (-1 : ℝ) 1, LipschitzOnWith (1 / 2 : ℝ≥0) (g x) (Icc (-1 : ℝ) 1) := by
    intro x _
    refine (lipschitzWith_affineSkewFiber ?_).lipschitzOnWith
    change |(1 / 2 : ℝ)| ≤ ((1 / 2 : ℝ≥0) : ℝ)
    norm_num
  have hx₁ : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hy₁ : (-1 / 3 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hper_f : IsPeriodicPt f 2 (1 : ℝ) := by
    rw [IsPeriodicPt, IsFixedPt, Function.iterate_succ_apply', Function.iterate_one]
    simp [f]
  have hnot_fix_f : ¬IsFixedPt f (1 : ℝ) := by
    rw [IsFixedPt]
    norm_num [f]
  have hmin_f : minimalPeriod f (1 : ℝ) = 2 := by
    refine le_antisymm (hper_f.minimalPeriod_le (by decide)) ?_
    have hpos : 0 < minimalPeriod f (1 : ℝ) := hper_f.minimalPeriod_pos (by decide)
    have hne1 : minimalPeriod f (1 : ℝ) ≠ 1 := by
      intro h1
      exact hnot_fix_f (minimalPeriod_eq_one_iff_isFixedPt.mp h1)
    omega
  have hper_fg : IsPeriodicPt (skewProd f g) 2 ((1 : ℝ), (-1 / 3 : ℝ)) := by
    rw [IsPeriodicPt, IsFixedPt, Function.iterate_succ_apply', Function.iterate_one]
    ext <;> norm_num [skewProd, g, c, α, f]
  have hper_fg' :
      IsPeriodicPt (skewProd f g) (minimalPeriod f (1 : ℝ)) ((1 : ℝ), (-1 / 3 : ℝ)) :=
    hmin_f.symm ▸ hper_fg
  refine ⟨inferInstance, mapsTo_skewProd_prod hf hgK, hgL,
    existsUnique_mem_isPeriodicPt_skewProd hf isClosed_Icc ⟨0, by norm_num⟩ hgK (by norm_num) hgL
      hx₁ (by decide) hper_f, ?_⟩
  exact (minimalPeriod_skewProd_eq hx₁ hy₁ (by omega) hper_fg').trans hmin_f

/-- Sharpness witness at $q = 1$ (existence failure): for the isometric translation fiber
$g(x, y) = y + 1$ ($q = 1$) over $f = \mathrm{id}_{\mathbb{R}}$, every fiber map is $1$-Lipschitz
on $K = \mathbb{R}$ and maps $K$ into $K$, $x_0 = 0$ is fixed by $f$, yet no $y_0 \in \mathbb{R}$
makes $(0, y_0)$ periodic of any positive period $n > 0$ for `skewProd id (fun _ y ↦ y + 1)`. -/
private theorem no_periodic_lift_skewProd_unit_translation_witness :
    Nontrivial (ℝ × ℝ) ∧
      (∀ x : ℝ, LipschitzWith 1 (affineSkewFiber (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) x)) ∧
      IsFixedPt (id : ℝ → ℝ) (0 : ℝ) ∧
      ∀ n : ℕ, 0 < n → ∀ y₀ : ℝ,
        ¬IsPeriodicPt
          (skewProd (id : ℝ → ℝ) (affineSkewFiber (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ))))
          n ((0 : ℝ), y₀) := by
  let g : ℝ → ℝ → ℝ := affineSkewFiber (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
  have hiter : ∀ (n : ℕ) (y : ℝ),
      ((skewProd (id : ℝ → ℝ) g)^[n] ((0 : ℝ), y)).2 = y + (n : ℝ) := by
    intro n y
    induction n generalizing y with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply, skewProd_mk, id_eq, ih]
      simp [g]
      ring
  refine ⟨inferInstance, fun _ ↦ lipschitzWith_affineSkewFiber (by norm_num), rfl, ?_⟩
  intro n hn y₀ hper
  have hy : ((skewProd (id : ℝ → ℝ) g)^[n] ((0 : ℝ), y₀)).2 = y₀ :=
    congrArg Prod.snd hper.eq
  rw [hiter n y₀] at hy
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  linarith

/-- Sharpness witness at $q = 1$ (uniqueness failure on a compact fiber): for the isometric
identity fiber $g(x, y) = y$ ($q = 1$) on the compact interval $K = [-1, 1]$ over $f =
\mathrm{id}_{\mathbb{R}}$, every fiber map is $1$-Lipschitz on $K$ and maps $K$ into $K$, yet
distinct points $-1 \ne 1$ in $K$ both lift the fixed point $x_0 = 0$ to fixed points of
`skewProd id (fun _ y ↦ y)`. -/
private theorem nonunique_periodic_lift_skewProd_identity_witness :
    Nontrivial (ℝ × ℝ) ∧
      MapsTo
        (skewProd (id : ℝ → ℝ) (affineSkewFiber (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ))))
        (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1,
        LipschitzOnWith 1 (affineSkewFiber (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) x)
          (Icc (-1 : ℝ) 1)) ∧
      (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (-1 : ℝ) 1 ∧ (-1 : ℝ) ≠ (1 : ℝ) ∧
      IsPeriodicPt
        (skewProd (id : ℝ → ℝ) (affineSkewFiber (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ))))
        1 ((0 : ℝ), (-1 : ℝ)) ∧
      IsPeriodicPt
        (skewProd (id : ℝ → ℝ) (affineSkewFiber (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ))))
        1 ((0 : ℝ), (1 : ℝ)) := by
  have hgK : ∀ x ∈ Icc (-1 : ℝ) 1,
      MapsTo (affineSkewFiber (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) x)
        (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) :=
    fun _ _ ↦ mapsTo_Icc_neg_one_one_affineSkewFiber (by norm_num)
  have hgL : ∀ x ∈ Icc (-1 : ℝ) 1,
      LipschitzOnWith 1 (affineSkewFiber (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) x)
        (Icc (-1 : ℝ) 1) :=
    fun _ _ ↦ (lipschitzWith_affineSkewFiber (by norm_num)).lipschitzOnWith
  refine ⟨inferInstance, mapsTo_skewProd_prod (mapsTo_id _) hgK, hgL,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_⟩
  · refine IsFixedPt.isPeriodicPt ?_ 1
    rw [IsFixedPt]
    ext <;> simp
  · refine IsFixedPt.isPeriodicPt ?_ 1
    rw [IsFixedPt]
    ext <;> simp

end AffineRealFiber

end PaperLib.Dynamics
