/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.MetricSpace.RegularSemimetric
public import PaperLib.Topology.Metrizable.Bing

/-!
# Wilson Semimetrics and the Condition II Semimetric Metrization Theorem

This module develops W. A. Wilson's (1931) Condition II semimetrics
(`PaperLib.Metric.IsWilsonSemimetric`), the pointwise-regularity equivalence
(`PaperLib.Metric.isWilsonSemimetric_iff_pointwise`), bridges from regular semimetrics
(`PaperLib.Metric.IsRegularSemimetric.isWilsonSemimetric`) and uniform equivalence
(`PaperLib.Metric.AreUniformlyEquiv.isWilsonSemimetric`), the open-ball interior operator
(`PaperLib.Metric.ballInterior`) and its exact identification with the topological interior in
`Metric.semimetricTopology` (`PaperLib.Metric.IsWilsonSemimetric.ballInterior_eq_interior`), the
canonical strong development (`PaperLib.Metric.wilsonCover`,
`PaperLib.Metric.IsWilsonSemimetric.isStrongDevelopment_wilsonCover`), Wilson's semimetric
metrization theorem (`PaperLib.Metric.IsWilsonSemimetric.metrizableSpace_semimetricTopology`,
`PaperLib.Metric.IsWilsonSemimetric.exists_metricSpace_homeomorph`), and concrete positive and
sharpness witnesses on `ℝ` (`PaperLib.Metric.isWilsonSemimetric_hubSemimetric`,
`PaperLib.Metric.nonWilsonSemimetric`). All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Metric.IsWilsonSemimetric`: Wilson's Condition II semimetric predicate.
- `PaperLib.Metric.ballInterior`: open-ball interior operator $\mathrm{int}_c(S)$.
- `PaperLib.Metric.wilsonCover`: the $n$-th canonical Wilson open cover
  $\mathcal{U}_n^{(c)}$ of $(X, \sigma_c)$.
- `PaperLib.Metric.nonWilsonSemimetric`: explicit semimetric on `ℝ` failing Wilson's Condition II.

## Main results

- `PaperLib.Metric.isWilsonSemimetric_iff_pointwise`: pointwise-triangle characterization of
  Wilson semimetrics.
- `PaperLib.Metric.IsRegularSemimetric.isWilsonSemimetric`,
  `PaperLib.Metric.isWilsonSemimetric_dist`,
  `PaperLib.Metric.AreUniformlyEquiv.isWilsonSemimetric`,
  `PaperLib.Metric.AreUniformlyEquiv.isWilsonSemimetric_iff`,
  `PaperLib.Metric.IsWilsonSemimetric.scale`, `PaperLib.Metric.IsWilsonSemimetric.rpow`:
  regular-semimetric bridge, uniform-equivalence invariance, and algebraic closure.
- `PaperLib.Metric.IsSemimetric.t1Space_semimetricTopology`,
  `PaperLib.Metric.IsWilsonSemimetric.isOpen_ballInterior`,
  `PaperLib.Metric.IsWilsonSemimetric.ballInterior_eq_interior`,
  `PaperLib.Metric.mem_nhds_semimetricTopology_iff_of_isWilsonSemimetric`,
  `PaperLib.Metric.tendsto_semimetricTopology_iff_of_isWilsonSemimetric`,
  `PaperLib.Metric.IsWilsonSemimetric.t2Space_semimetricTopology`: open-ball interior exactness,
  neighborhood basis, filter convergence, and $T_1$/$T_2$ separation in `Metric.semimetricTopology`.
- `PaperLib.Metric.IsWilsonSemimetric.isOpenCover_wilsonCover`,
  `PaperLib.Metric.IsWilsonSemimetric.isStrongDevelopment_wilsonCover`,
  `PaperLib.Metric.IsWilsonSemimetric.t3Space_semimetricTopology`,
  `PaperLib.Metric.IsWilsonSemimetric.normalSpace_semimetricTopology`,
  `PaperLib.Metric.IsWilsonSemimetric.metrizableSpace_semimetricTopology`,
  `PaperLib.Metric.IsWilsonSemimetric.exists_metricSpace_topologicalSpace_eq`,
  `PaperLib.Metric.IsWilsonSemimetric.exists_metricSpace_homeomorph`: canonical strong development
  and Wilson's Condition II semimetric metrization theorem.
- `PaperLib.Metric.isWilsonSemimetric_hubSemimetric`,
  `PaperLib.Metric.t2Space_semimetricTopology_hubSemimetric`,
  `PaperLib.Metric.metrizableSpace_semimetricTopology_hubSemimetric`,
  `PaperLib.Metric.isSemimetric_nonWilsonSemimetric`,
  `PaperLib.Metric.t1Space_semimetricTopology_nonWilsonSemimetric`,
  `PaperLib.Metric.not_isWilsonSemimetric_nonWilsonSemimetric`,
  `PaperLib.Metric.not_t2Space_semimetricTopology_nonWilsonSemimetric`,
  `PaperLib.Metric.not_metrizableSpace_semimetricTopology_nonWilsonSemimetric`: strict separation of
  `PaperLib.Metric.IsWilsonSemimetric` from `Metric.IsRegularSemimetric` and from
  `Metric.IsSemimetric` on `ℝ`.

## References

- W. A. Wilson, *On semi-metric spaces*, Amer. J. Math. **53** (1931), 361–373,
  `doi:10.2307/2370790`.
- R. Engelking, *General Topology*, Sigma Series in Pure Mathematics **6**, Heldermann Verlag,
  Berlin, 1989, `ISBN 3-88538-006-4`.
* Luca Curcuraci, *On non-commutativity in quantum theory (II): toy models for non-commutative
  kinematics*, arXiv:1803.04916 (2018) (source licensed under CC0 1.0).

## Tags

semimetric, Wilson semimetric, Condition II, strong development, metrization
-/

public section

open Filter Set Topology TopologicalSpace

namespace PaperLib.Metric

open _root_.Metric (IsSemimetric isSemimetric_iff IsRegularSemimetric isRegularSemimetric_dist
  AreUniformlyEquiv areUniformlyEquiv_iff areUniformlyEquiv_scale areUniformlyEquiv_rpow
  semimetricTopology isOpen_semimetricTopology_iff hubSemimetric hubSemimetric_apply
  isSemimetric_hubSemimetric)

/-! ### Wilson's Condition II, pointwise regularity, and uniform equivalence -/

section WilsonCalculus

variable {X : Type*}

/-- A real-valued function $c : X \to X \to \mathbb{R}$ is a *Wilson semimetric* (satisfies
W. A. Wilson's 1931 Condition II) if $c$ is a semimetric and for every basepoint $a \in X$ and
every threshold $k > 0$ there exists $r > 0$ such that for all $b \in X$ with $k \le c(a, b)$ and
all $z \in X$, $r \le c(a, z) + c(b, z)$. -/
@[expose]
def IsWilsonSemimetric (c : X → X → ℝ) : Prop :=
  IsSemimetric c ∧ ∀ a : X, ∀ k > 0, ∃ r > 0, ∀ b : X, k ≤ c a b → ∀ z : X, r ≤ c a z + c b z

/-- Equational unfolding of `PaperLib.Metric.IsWilsonSemimetric`. -/
theorem isWilsonSemimetric_def (c : X → X → ℝ) :
    IsWilsonSemimetric c =
      (IsSemimetric c ∧
        ∀ a : X, ∀ k > 0, ∃ r > 0, ∀ b : X, k ≤ c a b → ∀ z : X, r ≤ c a z + c b z) := by rfl

/-- Logical characterization of `PaperLib.Metric.IsWilsonSemimetric`. -/
theorem isWilsonSemimetric_iff {c : X → X → ℝ} :
    IsWilsonSemimetric c ↔
      IsSemimetric c ∧
        ∀ a : X, ∀ k > 0, ∃ r > 0, ∀ b : X, k ≤ c a b → ∀ z : X, r ≤ c a z + c b z := by rfl

/-- Every Wilson semimetric is a semimetric. -/
lemma IsWilsonSemimetric.isSemimetric {c : X → X → ℝ} (hc : IsWilsonSemimetric c) :
    IsSemimetric c := hc.1

/-- Wilson's Condition II lower bound on $c(a, z) + c(b, z)$ when $k \le c(a, b)$. -/
lemma IsWilsonSemimetric.exists_add_ge {c : X → X → ℝ} (hc : IsWilsonSemimetric c) (a : X)
    {k : ℝ} (hk : 0 < k) :
    ∃ r > 0, ∀ b : X, k ≤ c a b → ∀ z : X, r ≤ c a z + c b z := hc.2 a k hk

/-- Contrapositive form of Wilson's Condition II: for every $a \in X$ and $k > 0$ there exists
$r > 0$ such that $c(a, z) + c(b, z) < r$ implies $c(a, b) < k$. -/
lemma IsWilsonSemimetric.exists_lt_of_add_lt {c : X → X → ℝ} (hc : IsWilsonSemimetric c) (a : X)
    {k : ℝ} (hk : 0 < k) :
    ∃ r > 0, ∀ b z : X, c a z + c b z < r → c a b < k := by
  obtain ⟨r, hr, hge⟩ := hc.exists_add_ge a hk
  exact ⟨r, hr, fun b z hlt ↦ lt_of_not_ge fun hle ↦ hlt.not_ge (hge b hle z)⟩

/-- Pointwise triangle form of `PaperLib.Metric.IsWilsonSemimetric`: for every $a \in X$ and
$\varepsilon > 0$ there exists $\delta > 0$ such that $c(a, z) < \delta$ and $c(z, b) < \delta$
imply $c(a, b) < \varepsilon$. -/
lemma IsWilsonSemimetric.exists_lt {c : X → X → ℝ} (hc : IsWilsonSemimetric c) (a : X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ b z : X, c a z < δ → c z b < δ → c a b < ε := by
  obtain ⟨r, hr, hlt⟩ := hc.exists_lt_of_add_lt a hε
  refine ⟨r / 2, half_pos hr, fun b z haz hzb ↦ hlt b z ?_⟩
  rw [hc.isSemimetric.comm b z]
  linarith

/-- Pointwise-regularity characterization of `PaperLib.Metric.IsWilsonSemimetric`: $c$ is a Wilson
semimetric if and only if $c$ is a semimetric and satisfies the triangle condition locally at each
basepoint $a \in X$. -/
theorem isWilsonSemimetric_iff_pointwise {c : X → X → ℝ} :
    IsWilsonSemimetric c ↔
      IsSemimetric c ∧
        ∀ a : X, ∀ ε > 0, ∃ δ > 0, ∀ b z : X, c a z < δ → c z b < δ → c a b < ε := by
  refine ⟨fun hc ↦ ⟨hc.isSemimetric, fun a _ hε ↦ hc.exists_lt a hε⟩, fun ⟨hc, hpt⟩ ↦ ⟨hc, ?_⟩⟩
  intro a k hk
  obtain ⟨δ, hδ, htri⟩ := hpt a k hk
  refine ⟨δ, hδ, fun b hkab z ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have haz : c a z < δ := by linarith [hc.nonneg b z]
  have hzb : c z b < δ := by rw [hc.comm z b]; linarith [hc.nonneg a z]
  exact hkab.not_gt (htri b z haz hzb)

/-- Every regular semimetric is a Wilson semimetric. -/
theorem IsRegularSemimetric.isWilsonSemimetric {c : X → X → ℝ} (hc : IsRegularSemimetric c) :
    IsWilsonSemimetric c :=
  isWilsonSemimetric_iff_pointwise.mpr
    ⟨hc.isSemimetric, fun a _ hε ↦
      let ⟨δ, hδ, htri⟩ := hc.exists_lt hε
      ⟨δ, hδ, fun b z haz hzb ↦ htri a z b haz hzb⟩⟩

/-- Every metric space distance `dist` is a Wilson semimetric. -/
theorem isWilsonSemimetric_dist [MetricSpace X] : IsWilsonSemimetric (dist : X → X → ℝ) :=
  IsRegularSemimetric.isWilsonSemimetric (isRegularSemimetric_dist X)

/-- Uniform equivalence transports `PaperLib.Metric.IsWilsonSemimetric` from $c_1$ to any semimetric
$c_2$. -/
theorem AreUniformlyEquiv.isWilsonSemimetric {c₁ c₂ : X → X → ℝ}
    (h : AreUniformlyEquiv c₁ c₂) (hc₁ : IsWilsonSemimetric c₁) (hc₂ : IsSemimetric c₂) :
    IsWilsonSemimetric c₂ := by
  rw [areUniformlyEquiv_iff] at h
  rw [isWilsonSemimetric_iff_pointwise]
  refine ⟨hc₂, fun a ε hε ↦ ?_⟩
  obtain ⟨ε₁, hε₁, h₁₂⟩ := h.1 ε hε
  obtain ⟨δ₁, hδ₁, htri⟩ := hc₁.exists_lt a hε₁
  obtain ⟨δ, hδ, h₂₁⟩ := h.2 δ₁ hδ₁
  exact ⟨δ, hδ, fun b z haz hzb ↦ h₁₂ a b (htri b z (h₂₁ a z haz) (h₂₁ z b hzb))⟩

/-- Between semimetrics, uniform equivalence preserves `PaperLib.Metric.IsWilsonSemimetric` in
both directions. -/
theorem AreUniformlyEquiv.isWilsonSemimetric_iff {c₁ c₂ : X → X → ℝ}
    (h : AreUniformlyEquiv c₁ c₂) (hc₁ : IsSemimetric c₁) (hc₂ : IsSemimetric c₂) :
    IsWilsonSemimetric c₁ ↔ IsWilsonSemimetric c₂ :=
  ⟨fun hw ↦ AreUniformlyEquiv.isWilsonSemimetric h hw hc₂,
    fun hw ↦ AreUniformlyEquiv.isWilsonSemimetric h.symm hw hc₁⟩

/-- Positive scalar multiples of a Wilson semimetric remain Wilson semimetrics. -/
theorem IsWilsonSemimetric.scale {c : X → X → ℝ} (hc : IsWilsonSemimetric c) {a : ℝ} (ha : 0 < a) :
    IsWilsonSemimetric (fun x y ↦ a * c x y) :=
  AreUniformlyEquiv.isWilsonSemimetric (areUniformlyEquiv_scale c ha) hc
    (hc.isSemimetric.scale ha)

/-- Raising a Wilson semimetric to a positive real power $p > 0$ yields a Wilson semimetric. -/
theorem IsWilsonSemimetric.rpow {c : X → X → ℝ} (hc : IsWilsonSemimetric c) {p : ℝ} (hp : 0 < p) :
    IsWilsonSemimetric (fun x y ↦ c x y ^ p) :=
  AreUniformlyEquiv.isWilsonSemimetric (areUniformlyEquiv_rpow hc.isSemimetric.nonneg hp) hc
    (hc.isSemimetric.rpow hp)

end WilsonCalculus

/-! ### Open-ball interior, strong development, and Wilson's metrization theorem -/

section WilsonMetrization

variable {X : Type*}

/-- The *open-ball interior* $\mathrm{int}_c(S)$ of a subset $S \subseteq X$ with respect to
$c : X \to X \to \mathbb{R}$, consisting of all points $x \in X$ admitting a radius
$\varepsilon > 0$ such that $\{y \mid c(x, y) < \varepsilon\} \subseteq S$. -/
@[expose]
def ballInterior (c : X → X → ℝ) (S : Set X) : Set X :=
  {x : X | ∃ ε > 0, {y | c x y < ε} ⊆ S}

/-- Equational unfolding of `PaperLib.Metric.ballInterior`. -/
theorem ballInterior_def (c : X → X → ℝ) (S : Set X) :
    ballInterior c S = {x : X | ∃ ε > 0, {y | c x y < ε} ⊆ S} := by rfl

/-- Membership characterization for `PaperLib.Metric.ballInterior`. -/
theorem mem_ballInterior_iff {c : X → X → ℝ} {S : Set X} {x : X} :
    x ∈ ballInterior c S ↔ ∃ ε > 0, {y | c x y < ε} ⊆ S := by rfl

/-- Monotonicity of `PaperLib.Metric.ballInterior`. -/
@[gcongr]
theorem ballInterior_mono {c : X → X → ℝ} {S T : Set X} (hST : S ⊆ T) :
    ballInterior c S ⊆ ballInterior c T :=
  fun _ ⟨ε, hε, hsub⟩ ↦ ⟨ε, hε, hsub.trans hST⟩

/-- Every $\sigma_c$-open subset $U \subseteq S$ is contained in `ballInterior c S`. -/
theorem subset_ballInterior_of_isOpen_semimetricTopology {c : X → X → ℝ} {U S : Set X}
    (hU : @IsOpen X (semimetricTopology c) U) (hUS : U ⊆ S) :
    U ⊆ ballInterior c S := fun x hxU ↦
  let ⟨r, hr, hsub⟩ := (isOpen_semimetricTopology_iff.mp hU) x hxU
  ⟨r, hr, hsub.trans hUS⟩

/-- When $c$ is a semimetric, `ballInterior c S ⊆ S`. -/
theorem ballInterior_subset {c : X → X → ℝ} (hc : IsSemimetric c) (S : Set X) :
    ballInterior c S ⊆ S := fun x ⟨_, hε, hsub⟩ ↦
  hsub (by change c x x < _; rw [hc.self x]; exact hε)

/-- The semimetric topology $\sigma_c$ of any semimetric $c$ is a $T_1$ space. -/
theorem IsSemimetric.t1Space_semimetricTopology {c : X → X → ℝ} (hc : IsSemimetric c) :
    @T1Space X (semimetricTopology c) := by
  let _ : TopologicalSpace X := semimetricTopology c
  refine ⟨fun x ↦ isOpen_compl_iff.mp ?_⟩
  rw [isOpen_semimetricTopology_iff]
  intro y hy
  have hyx : y ≠ x := by simpa using hy
  refine ⟨c y x, hc.pos_of_ne hyx, fun z (hz : c y z < c y x) hzx ↦ ?_⟩
  have hzx' : z = x := by simpa using hzx
  subst hzx'
  exact hz.false

/-- For a Wilson semimetric $c$, `ballInterior c S` is open in `semimetricTopology c`. -/
theorem IsWilsonSemimetric.isOpen_ballInterior {c : X → X → ℝ} (hc : IsWilsonSemimetric c)
    (S : Set X) : @IsOpen X (semimetricTopology c) (ballInterior c S) := by
  rw [isOpen_semimetricTopology_iff]
  rintro x ⟨k, hk, hsub⟩
  obtain ⟨r, hr, hlt⟩ := hc.exists_lt_of_add_lt x hk
  refine ⟨r / 2, half_pos hr, fun z (hxz : c x z < r / 2) ↦ ⟨r / 2, half_pos hr, ?_⟩⟩
  intro y (hzy : c z y < r / 2)
  have hyz : c y z < r / 2 := by rwa [hc.isSemimetric.comm y z]
  exact hsub (hlt y z (by linarith))

/-- For a Wilson semimetric $c$, `ballInterior c S` coincides with the topological interior of $S$
in `semimetricTopology c`. -/
theorem IsWilsonSemimetric.ballInterior_eq_interior {c : X → X → ℝ} (hc : IsWilsonSemimetric c)
    (S : Set X) : ballInterior c S = @interior X (semimetricTopology c) S := by
  let _ : TopologicalSpace X := semimetricTopology c
  exact Subset.antisymm
    ((hc.isOpen_ballInterior S).subset_interior_iff.mpr (ballInterior_subset hc.isSemimetric S))
    (subset_ballInterior_of_isOpen_semimetricTopology isOpen_interior interior_subset)

/-- Neighborhood characterization in `Metric.semimetricTopology c` for a Wilson semimetric $c$:
open $c$-balls $\{y \mid c(x, y) < r\}$ ($r > 0$) form a neighborhood basis at $x$. -/
theorem mem_nhds_semimetricTopology_iff_of_isWilsonSemimetric {c : X → X → ℝ}
    (hc : IsWilsonSemimetric c) {x : X} {s : Set X} :
    s ∈ @nhds X (semimetricTopology c) x ↔ ∃ r > 0, {y | c x y < r} ⊆ s := by
  let _ : TopologicalSpace X := semimetricTopology c
  have hint : s ∈ @nhds X (semimetricTopology c) x ↔
      x ∈ @interior X (semimetricTopology c) s :=
    (_root_.mem_interior_iff_mem_nhds).symm
  rw [hint, ← hc.ballInterior_eq_interior, mem_ballInterior_iff]

/-- For a Wilson semimetric $c$, every open $c$-ball $\{y \mid c(x, y) < k\}$ ($k > 0$) is a
neighborhood of $x$ in `semimetricTopology c`. -/
theorem IsWilsonSemimetric.ball_mem_nhds_semimetricTopology {c : X → X → ℝ}
    (hc : IsWilsonSemimetric c) (x : X) {k : ℝ} (hk : 0 < k) :
    {y | c x y < k} ∈ @nhds X (semimetricTopology c) x :=
  (mem_nhds_semimetricTopology_iff_of_isWilsonSemimetric hc).mpr ⟨k, hk, Subset.rfl⟩

/-- Filter convergence in `Metric.semimetricTopology c` for a Wilson semimetric $c$:
$u_i \to x$ along $l$ if and only if $c(x, u_i) \to 0$ along $l$. -/
theorem tendsto_semimetricTopology_iff_of_isWilsonSemimetric {ι : Type*} {l : Filter ι}
    {c : X → X → ℝ} (hc : IsWilsonSemimetric c) {u : ι → X} {x : X} :
    Tendsto u l (@nhds X (semimetricTopology c) x) ↔
      Tendsto (fun i ↦ c x (u i)) l (𝓝 0) := by
  refine ⟨fun hu ↦ _root_.Metric.tendsto_nhds.mpr fun ε hε ↦ ?_,
    fun hc0 ↦ tendsto_def.mpr fun s hs ↦ ?_⟩
  · filter_upwards [hu (hc.ball_mem_nhds_semimetricTopology x hε)] with i (hi : c x (u i) < ε)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hc.isSemimetric.nonneg x (u i))]
    exact hi
  · obtain ⟨r, hr, hsub⟩ := (mem_nhds_semimetricTopology_iff_of_isWilsonSemimetric hc).mp hs
    filter_upwards [_root_.Metric.tendsto_nhds.mp hc0 r hr] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hc.isSemimetric.nonneg x (u i))] at hi
    exact hsub hi

/-- The semimetric topology of every Wilson semimetric is a $T_1$ space. -/
theorem IsWilsonSemimetric.t1Space_semimetricTopology {c : X → X → ℝ} (hc : IsWilsonSemimetric c) :
    @T1Space X (semimetricTopology c) :=
  IsSemimetric.t1Space_semimetricTopology hc.isSemimetric

/-- The semimetric topology of every Wilson semimetric is Hausdorff (`T2Space`). -/
theorem IsWilsonSemimetric.t2Space_semimetricTopology {c : X → X → ℝ} (hc : IsWilsonSemimetric c) :
    @T2Space X (semimetricTopology c) := by
  let _ : TopologicalSpace X := semimetricTopology c
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨r, hr, hlt⟩ := hc.exists_lt_of_add_lt x (hc.isSemimetric.pos_of_ne hxy)
  let U : Set X := @interior X (semimetricTopology c) {z | c x z < r / 2}
  let V : Set X := @interior X (semimetricTopology c) {z | c y z < r / 2}
  have hxU : x ∈ U :=
    mem_interior_iff_mem_nhds.mpr (hc.ball_mem_nhds_semimetricTopology x (half_pos hr))
  have hyV : y ∈ V :=
    mem_interior_iff_mem_nhds.mpr (hc.ball_mem_nhds_semimetricTopology y (half_pos hr))
  refine ⟨U, V, isOpen_interior, isOpen_interior, hxU, hyV, disjoint_left.mpr fun z hzU hzV ↦ ?_⟩
  have hxz : c x z < r / 2 := interior_subset hzU
  have hyz : c y z < r / 2 := interior_subset hzV
  exact (hlt y z (by linarith)).false

/-- The $n$-th canonical Wilson open cover of $X$ with respect to $c$:
$\mathcal{U}_n^{(c)} = \{\mathrm{int}_{\sigma_c}(\{z \mid c(y, z) < (n + 1)^{-1}\}) \mid y \in X\}$.
-/
@[expose]
def wilsonCover (c : X → X → ℝ) (n : ℕ) : Set (Set X) :=
  Set.range fun y : X ↦ @interior X (semimetricTopology c) {z | c y z < 1 / ((n : ℝ) + 1)}

/-- Equational unfolding of `PaperLib.Metric.wilsonCover`. -/
theorem wilsonCover_def (c : X → X → ℝ) (n : ℕ) :
    wilsonCover c n =
      Set.range fun y : X ↦
        @interior X (semimetricTopology c) {z | c y z < 1 / ((n : ℝ) + 1)} := by rfl

/-- Membership characterization for `PaperLib.Metric.wilsonCover`. -/
theorem mem_wilsonCover_iff {c : X → X → ℝ} {n : ℕ} {U : Set X} :
    U ∈ wilsonCover c n ↔
      ∃ y : X, @interior X (semimetricTopology c) {z | c y z < 1 / ((n : ℝ) + 1)} = U := by rfl

/-- For a Wilson semimetric $c$, each family `wilsonCover c n` ($n \in \mathbb{N}$) is an open cover
of $(X, \sigma_c)$. -/
theorem IsWilsonSemimetric.isOpenCover_wilsonCover {c : X → X → ℝ} (hc : IsWilsonSemimetric c)
    (n : ℕ) : @Set.IsOpenCover X (semimetricTopology c) (wilsonCover c n) := by
  let _ : TopologicalSpace X := semimetricTopology c
  rw [Set.isOpenCover_iff]
  refine ⟨?_, eq_univ_iff_forall.mpr fun x ↦ mem_sUnion.mpr ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact isOpen_interior
  · refine ⟨@interior X (semimetricTopology c) {z | c x z < 1 / ((n : ℝ) + 1)}, ⟨x, rfl⟩, ?_⟩
    exact mem_interior_iff_mem_nhds.mpr
      (hc.ball_mem_nhds_semimetricTopology x Nat.one_div_pos_of_nat)

/-- For a Wilson semimetric $c$, the sequence `wilsonCover c` is a strong development of
$(X, \sigma_c)$. -/
theorem IsWilsonSemimetric.isStrongDevelopment_wilsonCover {c : X → X → ℝ}
    (hc : IsWilsonSemimetric c) :
    @IsStrongDevelopment X (semimetricTopology c) (wilsonCover c) := by
  let _ : TopologicalSpace X := semimetricTopology c
  refine ⟨hc.isOpenCover_wilsonCover, fun x W hxW ↦ ?_⟩
  -- Step 1: Extract a c-ball inside W and apply Condition II twice at x.
  obtain ⟨k, hk, hkW⟩ := (mem_nhds_semimetricTopology_iff_of_isWilsonSemimetric hc).mp hxW
  obtain ⟨r₁, hr₁, hlt₁⟩ := hc.exists_lt_of_add_lt x hk
  obtain ⟨r₂, hr₂, hlt₂⟩ := hc.exists_lt_of_add_lt x (half_pos hr₁)
  -- Step 2: Choose an open neighborhood V of x and a cover index n with 1 / (n + 1) small.
  let V : Set X := @interior X (semimetricTopology c) {z | c x z < r₂ / 2}
  have hV_nhds : V ∈ 𝓝 x :=
    isOpen_interior.mem_nhds
      (mem_interior_iff_mem_nhds.mpr (hc.ball_mem_nhds_semimetricTopology x (half_pos hr₂)))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (half_pos hr₁) (half_pos hr₂))
  have hn₁ : 1 / ((n : ℝ) + 1) < r₁ / 2 := hn.trans_le (min_le_left _ _)
  have hn₂ : 1 / ((n : ℝ) + 1) < r₂ / 2 := hn.trans_le (min_le_right _ _)
  -- Step 3: Show every U ∈ wilsonCover c n meeting V is contained in W.
  refine ⟨V, hV_nhds, n, fun w hw ↦ ?_⟩
  rcases mem_sUnion.mp hw with ⟨U, ⟨⟨y, rfl⟩, z, hzV, hzU⟩, hwU⟩
  have hxz : c x z < r₂ / 2 := interior_subset hzV
  have hyz : c y z < 1 / ((n : ℝ) + 1) := interior_subset hzU
  have hyw : c y w < 1 / ((n : ℝ) + 1) := interior_subset hwU
  have hxy : c x y < r₁ / 2 := hlt₂ y z (by linarith)
  have hwy : c w y < r₁ / 2 := by rw [hc.isSemimetric.comm w y]; exact hyw.trans hn₁
  exact hkW (hlt₁ w y (by linarith))

/-- The semimetric topology of every Wilson semimetric is a regular Hausdorff ($T_3$) space. -/
theorem IsWilsonSemimetric.t3Space_semimetricTopology {c : X → X → ℝ} (hc : IsWilsonSemimetric c) :
    @T3Space X (semimetricTopology c) := by
  let _ : TopologicalSpace X := semimetricTopology c
  have : T1Space X := hc.t1Space_semimetricTopology
  exact t3Space_of_t0Space_isStrongDevelopment hc.isStrongDevelopment_wilsonCover

/-- The semimetric topology of every Wilson semimetric is a normal space. -/
theorem IsWilsonSemimetric.normalSpace_semimetricTopology {c : X → X → ℝ}
    (hc : IsWilsonSemimetric c) : @NormalSpace X (semimetricTopology c) := by
  let _ : TopologicalSpace X := semimetricTopology c
  have : T3Space X := hc.t3Space_semimetricTopology
  obtain ⟨ℬ, hℬ, hσ⟩ :=
    exists_isSigmaDiscreteCollection_isTopologicalBasis_of_isStrongDevelopment
      hc.isStrongDevelopment_wilsonCover
  exact normalSpace_of_t3Space_isSigmaDiscrete_basis hℬ hσ

/-- **Wilson's (1931) Condition II semimetric metrization theorem**: for every Wilson semimetric
$c$ on $X$, the semimetric topology `Metric.semimetricTopology c` is metrizable. -/
theorem IsWilsonSemimetric.metrizableSpace_semimetricTopology {c : X → X → ℝ}
    (hc : IsWilsonSemimetric c) : @MetrizableSpace X (semimetricTopology c) := by
  let _ : TopologicalSpace X := semimetricTopology c
  have : T1Space X := hc.t1Space_semimetricTopology
  exact metrizableSpace_of_isStrongDevelopment ⟨wilsonCover c, hc.isStrongDevelopment_wilsonCover⟩

/-- Every Wilson semimetric $c$ on $X$ admits a `MetricSpace X` whose induced topology equals
`Metric.semimetricTopology c`. -/
theorem IsWilsonSemimetric.exists_metricSpace_topologicalSpace_eq {c : X → X → ℝ}
    (hc : IsWilsonSemimetric c) :
    ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = semimetricTopology c := by
  let _ : TopologicalSpace X := semimetricTopology c
  have : MetrizableSpace X := hc.metrizableSpace_semimetricTopology
  exact ⟨TopologicalSpace.metrizableSpaceMetric X, rfl⟩

/-- Every Wilson semimetric $c$ on $X$ admits a `MetricSpace X` homeomorphic to
$(X, \sigma_c)$. -/
theorem IsWilsonSemimetric.exists_metricSpace_homeomorph {c : X → X → ℝ}
    (hc : IsWilsonSemimetric c) :
    ∃ m : MetricSpace X,
      Nonempty (@Homeomorph X X (semimetricTopology c) m.toUniformSpace.toTopologicalSpace) := by
  obtain ⟨m, hm⟩ := hc.exists_metricSpace_topologicalSpace_eq
  exact ⟨m, ⟨hm ▸ @Homeomorph.refl X (semimetricTopology c)⟩⟩

end WilsonMetrization

/-! ### Concrete positive and sharpness witnesses on `ℝ` -/

section Witnesses

private lemma hubSemimetric_zero_right (y : ℝ) :
    hubSemimetric 0 y = if y = 0 then 0 else if 1 < |y| then |y|⁻¹ else |y| := by
  rw [hubSemimetric_apply]
  by_cases hy : y = 0
  · simp [hy]
  · have h0y : (0 : ℝ) ≠ y := Ne.symm hy
    simp [hy, h0y]

private lemma hubSemimetric_of_ne_zero {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    hubSemimetric x y = |x - y| := by
  rw [hubSemimetric_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy, hx, hy]

private lemma hubSemimetric_zero_ge_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    min (|x| / 2) ((|x| + 1)⁻¹) ≤ hubSemimetric 0 x := by
  have hx_pos : 0 < |x| := abs_pos.mpr hx
  rw [hubSemimetric_zero_right]
  simp only [hx, ↓reduceIte]
  split_ifs with h1
  · refine (min_le_right _ _).trans ?_
    exact inv_anti₀ hx_pos (by linarith)
  · refine (min_le_left _ _).trans ?_
    linarith

private lemma isWilsonSemimetric_hubSemimetric_zero {k : ℝ} (hk : 0 < k) :
    ∃ δ > 0, ∀ b z : ℝ, hubSemimetric 0 z < δ → hubSemimetric z b < δ →
      hubSemimetric 0 b < k := by
  let δ : ℝ := min (min (k / 2) (1 / 2)) ((k⁻¹ + 1)⁻¹)
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (half_pos hk) (by norm_num)) (inv_pos.mpr (by positivity))
  have hδ_le_k2 : δ ≤ k / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_half : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_inv : δ ≤ (k⁻¹ + 1)⁻¹ := min_le_right _ _
  refine ⟨δ, hδ_pos, fun b z h0z hzb ↦ ?_⟩
  by_cases hb0 : b = 0
  · subst hb0; rwa [isSemimetric_hubSemimetric.self 0]
  · by_cases hz0 : z = 0
    · subst hz0
      exact hzb.trans_le (hδ_le_k2.trans (half_lt_self hk).le)
    · rw [hubSemimetric_of_ne_zero hz0 hb0] at hzb
      rw [hubSemimetric_zero_right] at h0z
      simp only [hz0, ↓reduceIte] at h0z
      split_ifs at h0z with hz1
      · have hz_pos : 0 < |z| := abs_pos.mpr hz0
        have hδ_inv_lt : δ⁻¹ < |z| := (inv_lt_comm₀ hz_pos hδ_pos).mp h0z
        have h2_le_inv : (2 : ℝ) ≤ δ⁻¹ := by
          have := inv_anti₀ hδ_pos hδ_le_half; norm_num at this; exact this
        have hkinv_le : k⁻¹ + 1 ≤ δ⁻¹ := by
          have := inv_anti₀ hδ_pos hδ_le_inv
          rwa [inv_inv] at this
        have hbz_abs : |z| - |b| ≤ |z - b| := abs_sub_abs_le_abs_sub z b
        have hb_gt1 : 1 < |b| := by linarith
        have hb_gt_kinv : k⁻¹ < |b| := by linarith
        rw [hubSemimetric_zero_right]
        simp only [hb0, hb_gt1, ↓reduceIte]
        exact (inv_lt_comm₀ (by linarith) hk).mpr hb_gt_kinv
      · have hb_le : |b| ≤ |z| + |z - b| := by
          have := abs_add_le z (b - z)
          rw [add_sub_cancel] at this
          rwa [abs_sub_comm] at this
        have hb_le1 : ¬ (1 < |b|) := by linarith
        rw [hubSemimetric_zero_right]
        simp only [hb0, hb_le1, ↓reduceIte]
        linarith

private lemma isWilsonSemimetric_hubSemimetric_ne_zero {a k : ℝ} (ha : a ≠ 0) (hk : 0 < k) :
    ∃ δ > 0, ∀ b z : ℝ, hubSemimetric a z < δ → hubSemimetric z b < δ →
      hubSemimetric a b < k := by
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  let δ : ℝ := min (min (k / 2) (1 / 2)) (min (|a| / 2) ((|a| + 1)⁻¹))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (half_pos hk) (by norm_num))
      (lt_min (half_pos ha_pos) (inv_pos.mpr (by positivity)))
  have hδ_le_k2 : δ ≤ k / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_half : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_a2 : δ ≤ |a| / 2 := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨δ, hδ_pos, fun b z haz hzb ↦ ?_⟩
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [isSemimetric_hubSemimetric.comm a 0] at haz
    exact haz.not_ge ((min_le_right _ _).trans (hubSemimetric_zero_ge_of_ne_zero ha))
  rw [hubSemimetric_of_ne_zero ha hz0] at haz
  have hz_gt : |a| / 2 < |z| := by
    have := abs_sub_abs_le_abs_sub a z
    linarith
  have hz_lt : |z| < |a| + 1 := by
    have := abs_add_le a (z - a)
    rw [add_sub_cancel, abs_sub_comm] at this
    linarith
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [isSemimetric_hubSemimetric.comm z 0, hubSemimetric_zero_right] at hzb
    simp only [hz0, ↓reduceIte] at hzb
    split_ifs at hzb with hz1
    · have hinv : (|a| + 1)⁻¹ < |z|⁻¹ :=
        (inv_lt_inv₀ (by positivity) (abs_pos.mpr hz0)).mpr hz_lt
      have hδ_le_ainv : δ ≤ (|a| + 1)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    · linarith
  rw [hubSemimetric_of_ne_zero hz0 hb0] at hzb
  rw [hubSemimetric_of_ne_zero ha hb0]
  have htri : |a - b| ≤ |a - z| + |z - b| := abs_sub_le a z b
  linarith

/-- The reciprocal hub semimetric `Metric.hubSemimetric` on $\mathbb{R}$ is a Wilson semimetric,
even though `Metric.not_isRegularSemimetric_hubSemimetric` shows it is not a regular semimetric. -/
theorem isWilsonSemimetric_hubSemimetric : IsWilsonSemimetric hubSemimetric := by
  rw [isWilsonSemimetric_iff_pointwise]
  refine ⟨isSemimetric_hubSemimetric, fun a _ hk ↦ ?_⟩
  by_cases ha : a = 0
  · subst ha; exact isWilsonSemimetric_hubSemimetric_zero hk
  · exact isWilsonSemimetric_hubSemimetric_ne_zero ha hk

/-- The semimetric topology of `Metric.hubSemimetric` on $\mathbb{R}$ is Hausdorff (`T2Space`). -/
theorem t2Space_semimetricTopology_hubSemimetric :
    @T2Space ℝ (semimetricTopology hubSemimetric) :=
  isWilsonSemimetric_hubSemimetric.t2Space_semimetricTopology

/-- The semimetric topology of `Metric.hubSemimetric` on $\mathbb{R}$ is metrizable, witnessing that
Wilson's metrization theorem applies to non-regular semimetrics. -/
theorem metrizableSpace_semimetricTopology_hubSemimetric :
    @MetrizableSpace ℝ (semimetricTopology hubSemimetric) :=
  isWilsonSemimetric_hubSemimetric.metrizableSpace_semimetricTopology

/-- Non-Wilson semimetric $c_{\mathrm{nW}}$ on $\mathbb{R}$: equal to $\min(x, y)$ when one
argument is $1$ and the other lies in $(0, 1)$, and equal to $|x - y|$ otherwise. -/
@[expose]
noncomputable def nonWilsonSemimetric (x y : ℝ) : ℝ :=
  if (x = 1 ∧ 0 < y ∧ y < 1) ∨ (y = 1 ∧ 0 < x ∧ x < 1) then min x y else |x - y|

/-- Equational unfolding of `PaperLib.Metric.nonWilsonSemimetric`. -/
theorem nonWilsonSemimetric_def (x y : ℝ) :
    nonWilsonSemimetric x y =
      if (x = 1 ∧ 0 < y ∧ y < 1) ∨ (y = 1 ∧ 0 < x ∧ x < 1) then min x y else |x - y| := by rfl

/-- Pointwise evaluation of `PaperLib.Metric.nonWilsonSemimetric`. -/
theorem nonWilsonSemimetric_apply (x y : ℝ) :
    nonWilsonSemimetric x y =
      if (x = 1 ∧ 0 < y ∧ y < 1) ∨ (y = 1 ∧ 0 < x ∧ x < 1) then min x y else |x - y| := by rfl

/-- `PaperLib.Metric.nonWilsonSemimetric` is a genuine semimetric on $\mathbb{R}$. -/
theorem isSemimetric_nonWilsonSemimetric : IsSemimetric nonWilsonSemimetric := by
  rw [isSemimetric_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [nonWilsonSemimetric_apply]
    split_ifs with h
    · rcases h with ⟨rfl, hy0, _⟩ | ⟨rfl, hx0, _⟩
      · exact le_min zero_le_one hy0.le
      · exact le_min hx0.le zero_le_one
    · exact abs_nonneg (x - y)
  · rw [nonWilsonSemimetric_apply]
    split_ifs with h
    · rcases h with ⟨rfl, hy0, hy1⟩ | ⟨rfl, hx0, hx1⟩
      · have hpos : 0 < min (1 : ℝ) y := lt_min zero_lt_one hy0
        exact ⟨fun h0 ↦ False.elim (hpos.ne' h0), fun h1y ↦ False.elim (hy1.ne' h1y)⟩
      · have hpos : 0 < min x (1 : ℝ) := lt_min hx0 zero_lt_one
        exact ⟨fun h0 ↦ False.elim (hpos.ne' h0), fun hx1' ↦ False.elim (hx1.ne hx1')⟩
    · exact abs_eq_zero.trans sub_eq_zero
  · rw [nonWilsonSemimetric_apply, nonWilsonSemimetric_apply, min_comm x y, abs_sub_comm x y]
    by_cases h : (x = 1 ∧ 0 < y ∧ y < 1) ∨ (y = 1 ∧ 0 < x ∧ x < 1)
    · have h' : (y = 1 ∧ 0 < x ∧ x < 1) ∨ (x = 1 ∧ 0 < y ∧ y < 1) := h.symm
      simp [h, h']
    · have h' : ¬ ((y = 1 ∧ 0 < x ∧ x < 1) ∨ (x = 1 ∧ 0 < y ∧ y < 1)) := fun h0 ↦ h h0.symm
      simp [h, h']

/-- The semimetric topology of `PaperLib.Metric.nonWilsonSemimetric` on $\mathbb{R}$ is a $T_1$
space. -/
theorem t1Space_semimetricTopology_nonWilsonSemimetric :
    @T1Space ℝ (semimetricTopology nonWilsonSemimetric) :=
  IsSemimetric.t1Space_semimetricTopology isSemimetric_nonWilsonSemimetric

private lemma nonWilsonSemimetric_zero_of_mem_Ioo {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    nonWilsonSemimetric 0 z = z := by
  have hnot : ¬ (((0 : ℝ) = 1 ∧ 0 < z ∧ z < 1) ∨ (z = 1 ∧ 0 < (0 : ℝ) ∧ (0 : ℝ) < 1)) := by
    rintro (⟨h01, _⟩ | ⟨hz1', _⟩) <;> linarith
  rw [nonWilsonSemimetric_apply]
  simp only [hnot, ↓reduceIte, zero_sub, abs_neg, abs_of_pos hz0]

private lemma nonWilsonSemimetric_one_of_mem_Ioo {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    nonWilsonSemimetric 1 z = z := by
  simp only [nonWilsonSemimetric_apply, hz0, hz1, true_and, true_or, ↓reduceIte]
  exact min_eq_right hz1.le

/-- `PaperLib.Metric.nonWilsonSemimetric` fails Wilson's Condition II on $\mathbb{R}$ (at $a = 0$,
$k = 1$, $b = 1$), strictly separating `PaperLib.Metric.IsWilsonSemimetric` from
`Metric.IsSemimetric`. -/
theorem not_isWilsonSemimetric_nonWilsonSemimetric :
    ¬ IsWilsonSemimetric nonWilsonSemimetric := by
  intro hW
  obtain ⟨r, hr, hge⟩ := hW.exists_add_ge 0 zero_lt_one
  have h01 : 1 ≤ nonWilsonSemimetric 0 1 := by
    rw [nonWilsonSemimetric_apply]
    norm_num
  let z : ℝ := min (r / 3) (1 / 2)
  have hz0 : 0 < z := lt_min (by linarith) (by norm_num)
  have hz1 : z < 1 := (min_le_right (r / 3) (1 / 2)).trans_lt (by norm_num)
  have hzr : z ≤ r / 3 := min_le_left _ _
  have hsum := hge 1 h01 z
  rw [nonWilsonSemimetric_zero_of_mem_Ioo hz0 hz1,
    nonWilsonSemimetric_one_of_mem_Ioo hz0 hz1] at hsum
  linarith

/-- The semimetric topology `semimetricTopology nonWilsonSemimetric` on $\mathbb{R}$ is not
Hausdorff (`T2Space`), because $0$ and $1$ cannot be separated by disjoint open neighborhoods. -/
theorem not_t2Space_semimetricTopology_nonWilsonSemimetric :
    ¬ @T2Space ℝ (semimetricTopology nonWilsonSemimetric) := by
  intro hT2
  obtain ⟨U, V, hUo, hVo, h0U, h1V, hdisj⟩ :=
    @T2Space.t2 ℝ (semimetricTopology nonWilsonSemimetric) hT2 0 1 zero_ne_one
  obtain ⟨r₀, hr₀, hsub₀⟩ := (isOpen_semimetricTopology_iff.mp hUo) 0 h0U
  obtain ⟨r₁, hr₁, hsub₁⟩ := (isOpen_semimetricTopology_iff.mp hVo) 1 h1V
  let z : ℝ := min (min (r₀ / 2) (r₁ / 2)) (1 / 2)
  have hz0 : 0 < z := lt_min (lt_min (half_pos hr₀) (half_pos hr₁)) (by norm_num)
  have hz1 : z < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hz_r₀ : z < r₀ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₀)
  have hz_r₁ : z < r₁ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr₁)
  have hzU : z ∈ U := hsub₀ (by
    change nonWilsonSemimetric 0 z < r₀
    rwa [nonWilsonSemimetric_zero_of_mem_Ioo hz0 hz1])
  have hzV : z ∈ V := hsub₁ (by
    change nonWilsonSemimetric 1 z < r₁
    rwa [nonWilsonSemimetric_one_of_mem_Ioo hz0 hz1])
  exact disjoint_left.mp hdisj hzU hzV

/-- The semimetric topology `semimetricTopology nonWilsonSemimetric` on $\mathbb{R}$ is not
metrizable. -/
theorem not_metrizableSpace_semimetricTopology_nonWilsonSemimetric :
    ¬ @MetrizableSpace ℝ (semimetricTopology nonWilsonSemimetric) := by
  intro hM
  let _ : TopologicalSpace ℝ := semimetricTopology nonWilsonSemimetric
  exact not_t2Space_semimetricTopology_nonWilsonSemimetric inferInstance

end Witnesses

end PaperLib.Metric
