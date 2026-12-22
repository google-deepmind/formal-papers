module

public import PaperLib.Topology.BorsukUlam.TuckerCube
public import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Brouwer's Invariance of Domain, Antilipschitz Bijectivity, and Manifold Dimension Invariance

Combining Borsuk's antipodal zero principle on the unit hypercube with the three-shell homotopy
(`PaperLib.Topology.BorsukUlam.TuckerCube`), this module establishes Brouwer's Invariance of
Domain Theorem on $\mathbb{R}^d$ and on finite-dimensional real inner product spaces, deduces
closed-range, open-map, and bijectivity theorems for continuous antilipschitz operators, and
develops local Euclidean invariance of domain, manifold invariance of domain, and topological
invariance of manifold dimension.

## Main declarations

- `zero_mem_interior_image_unitCube`, `isOpenMap_of_continuous_injective_pi`,
  `isOpenMap_of_continuous_injective`: Brouwer's Invariance of Domain Theorem on $\mathbb{R}^d$ and
  on finite-dimensional real inner product spaces.
- `AntilipschitzWith.isClosed_range_of_continuous`,
  `AntilipschitzWith.bijective_of_continuous_of_isOpenMap`,
  `AntilipschitzWith.isOpenMap_of_continuous`, `AntilipschitzWith.bijective_of_continuous`,
  `AntilipschitzWith.surjective_of_continuous`, `antilipschitzWith_of_mul_norm_sub_le`,
  `injective_of_mul_norm_sub_le`, `isOpenMap_of_continuous_of_mul_norm_sub_le`,
  `isClosed_range_of_continuous_of_mul_norm_sub_le`,
  `bijective_of_continuous_of_mul_norm_sub_le`,
  `surjective_of_continuous_of_mul_norm_sub_le`: closed range, open-map property, and bijectivity
  of continuous antilipschitz maps.
- `radialBallMap`, `isOpen_range_of_continuous_injective_subtype`,
  `isOpenMap_of_continuous_injective_subtype`, `isOpenEmbedding_of_continuous_injective_subtype`,
  `homeomorphRangeOfContinuousInjective`, `isOpen_image_of_continuousOn_injOn`,
  `homeomorphImageOfContinuousOnInjOn`: radial ball compression and local Euclidean invariance of
  domain on open subsets of finite-dimensional real inner product spaces.
- `ChartedSpace.isOpen_image_of_continuousOn_injOn`,
  `ChartedSpace.isOpenMap_of_continuous_injective_subtype`,
  `ChartedSpace.isOpenEmbedding_of_continuous_injective_subtype`,
  `ChartedSpace.homeomorphImageOfContinuousOnInjOn`,
  `ChartedSpace.isOpenMap_of_continuous_injective`,
  `ChartedSpace.isOpenEmbedding_of_continuous_injective`,
  `ChartedSpace.isOpen_range_of_continuous_injective`,
  `ChartedSpace.homeomorphRangeOfContinuousInjective`,
  `ChartedSpace.isOpenMap_of_homeomorph_open`,
  `ChartedSpace.isOpenEmbedding_of_homeomorph_open`: invariance of domain on topological
  $n$-manifolds.
- `euclideanPadZero`, `ChartedSpace.not_injective_of_continuous_subtype_of_lt`,
  `ChartedSpace.not_exists_continuous_injective_subtype_of_lt`,
  `ChartedSpace.not_injOn_of_continuousOn_of_lt`,
  `ChartedSpace.not_exists_continuousOn_injOn_of_lt`, `ChartedSpace.eq_of_homeomorph`,
  `ChartedSpace.eq_of_nonempty_homeomorph`, `nontrivial_image_radialBallMap_euclideanTwo`,
  `isOpen_image_radialBallMap_euclideanTwo`: non-embedding across dimensions, topological
  invariance of manifold dimension, and concrete two-dimensional `[Nontrivial]` witnesses.

## References

* Alexisz Tamás Gaál, *Long range order in a hard disk model in statistical mechanics*,
  arXiv:1311.5523 (2013) (source licensed under CC BY 3.0).
-/

@[expose] public section

section InvarianceOfDomainPi

/-- For any continuous injective map $f : \mathbb{R}^d \to \mathbb{R}^d$ on $[-1, 1]^d$ with
$f(0) = 0$, the origin $0$ lies in the interior of $f([-1, 1]^d)$. -/
theorem zero_mem_interior_image_unitCube {d : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (hf_cont : ContinuousOn f (unitCube d)) (hf_inj : Set.InjOn f (unitCube d)) (hf0 : f 0 = 0) :
    (0 : Fin d → ℝ) ∈ interior (f '' unitCube d) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, one_pos, fun _ _ ↦ ⟨0, zero_mem_unitCube 0, Subsingleton.elim _ _⟩⟩
  · obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_le_norm_on_symmUnitCubeBoundary hd hf_cont hf_inj hf0
    refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hy
    by_contra hy_not_mem
    obtain ⟨x₀, hx₀_mem, hx₀_zero⟩ :=
      exists_zero_of_continuousOn_antipodal_unitCube (continuousOn_shellHomotopy hf_cont y)
        fun x hx hex ↦ shellHomotopy_neg_of_mem_symmUnitCubeBoundary f y ⟨hx, hex⟩
    exact shellHomotopy_ne_zero hf0 hf_inj hδ hy hy_not_mem hx₀_mem hx₀_zero

/-- **Brouwer's invariance of domain on $\mathbb{R}^d$**: any continuous injective map
$f : \mathbb{R}^d \to \mathbb{R}^d$ is an open map (`IsOpenMap`). -/
theorem isOpenMap_of_continuous_injective_pi {d : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (hf_cont : Continuous f) (hf_inj : Function.Injective f) : IsOpenMap f := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x₀, hx₀, rfl⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  set ε := r / 2
  have hε_pos : 0 < ε := half_pos hr_pos
  set g : (Fin d → ℝ) → (Fin d → ℝ) := fun z ↦ f (x₀ + ε • z) - f x₀
  have hg_cont : ContinuousOn g (unitCube d) := (by fun_prop : Continuous g).continuousOn
  have hg_inj : Set.InjOn g (unitCube d) := fun z₁ _ z₂ _ heq ↦
    smul_right_injective _ hε_pos.ne' (add_left_cancel (hf_inj (sub_left_inj.mp heq)))
  have h0_int := zero_mem_interior_image_unitCube hg_cont hg_inj (by simp [g])
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0_int
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := h0_int
  rw [Metric.mem_nhds_iff]
  refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
  have hy_sub : y - f x₀ ∈ Metric.ball (0 : Fin d → ℝ) δ := by
    rwa [Metric.mem_ball, dist_zero_right, ← dist_eq_norm, ← Metric.mem_ball]
  obtain ⟨z, hz_cube, hgz⟩ := hδ_sub hy_sub
  refine ⟨x₀ + ε • z, hr_sub ?_, sub_left_inj.mp hgz⟩
  rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hε_pos.le]
  exact (mul_le_of_le_one_right hε_pos.le
    (mem_symmUnitCube_iff_norm_le_one.mp hz_cube)).trans_lt (half_lt_self hr_pos)

end InvarianceOfDomainPi

section InvarianceOfDomainHilbert

/-- **Brouwer's invariance of domain on finite-dimensional real inner product spaces**: any
continuous injective map $f : H \to H$ on a finite-dimensional real inner product space $H$ is an
open map (`IsOpenMap`). -/
theorem isOpenMap_of_continuous_injective {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → H} (hf_cont : Continuous f) (hf_inj : Function.Injective f) : IsOpenMap f := by
  let e : H ≃ₜ (Fin (Module.finrank ℝ H) → ℝ) :=
    ((stdOrthonormalBasis ℝ H).repr.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin (Module.finrank ℝ H)) ℝ)).toHomeomorph
  have hF_open : IsOpenMap (e ∘ f ∘ e.symm) :=
    isOpenMap_of_continuous_injective_pi
      (e.continuous.comp (hf_cont.comp e.symm.continuous))
      (e.injective.comp (hf_inj.comp e.symm.injective))
  have hf_eq : f = e.symm ∘ (e ∘ f ∘ e.symm) ∘ e := by ext x; simp
  rw [hf_eq]
  exact e.symm.isOpenMap.comp (hF_open.comp e.isOpenMap)

namespace AntilipschitzWith

/-- Any continuous `AntilipschitzWith` map $f : \alpha \to \beta$ from a complete pseudometric space
into a metric space has closed range. -/
lemma isClosed_range_of_continuous {α β : Type*} [PseudoMetricSpace α] [MetricSpace β]
    [CompleteSpace α] {K : NNReal} {f : α → β} (hf : AntilipschitzWith K f) (hfc : Continuous f) :
    IsClosed (Set.range f) := by
  refine IsSeqClosed.isClosed fun y b hy hb ↦ ?_
  choose x hx using hy
  have hfy : Filter.Tendsto (f ∘ x) Filter.atTop (nhds b) := by
    simpa [Function.comp_def, hx] using hb
  have hcx : CauchySeq x := by
    refine ⟨inferInstance, le_trans ?_ hf.comap_uniformity_le⟩
    rw [← Filter.map_le_iff_le_comap, Filter.prod_map_map_eq', Filter.map_map,
      Prod.map_comp_map, ← Filter.prod_map_map_eq']
    exact hfy.cauchySeq.2
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcx
  exact ⟨a, tendsto_nhds_unique ((hfc.tendsto a).comp ha) hfy⟩

/-- In a complete real normed space $H$, any continuous map $f : H \to H$ that is both
`AntilipschitzWith` and `IsOpenMap` is bijective (`Function.Bijective`). -/
lemma bijective_of_continuous_of_isOpenMap {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {K : NNReal} {f : H → H} (hf_anti : AntilipschitzWith K f)
    (hf_cont : Continuous f) (hf_open : IsOpenMap f) : Function.Bijective f := by
  refine ⟨hf_anti.injective, ?_⟩
  rw [← Set.range_eq_univ]
  exact IsClopen.eq_univ ⟨hf_anti.isClosed_range_of_continuous hf_cont, hf_open.isOpen_range⟩
    ⟨f 0, 0, rfl⟩

/-- Any continuous `AntilipschitzWith` map $f : H \to H$ on a finite-dimensional real inner product
space $H$ is an open map (`IsOpenMap`). -/
theorem isOpenMap_of_continuous {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {K : NNReal} {f : H → H} (hf_anti : AntilipschitzWith K f)
    (hf_cont : Continuous f) : IsOpenMap f :=
  isOpenMap_of_continuous_injective hf_cont hf_anti.injective

/-- Any continuous `AntilipschitzWith` map $f : H \to H$ on a finite-dimensional real inner product
space $H$ is bijective (`Function.Bijective`). -/
theorem bijective_of_continuous {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {K : NNReal} {f : H → H} (hf_anti : AntilipschitzWith K f)
    (hf_cont : Continuous f) : Function.Bijective f :=
  hf_anti.bijective_of_continuous_of_isOpenMap hf_cont (hf_anti.isOpenMap_of_continuous hf_cont)

/-- Any continuous `AntilipschitzWith` map $f : H \to H$ on a finite-dimensional real inner product
space $H$ is surjective (`Function.Surjective`). -/
theorem surjective_of_continuous {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {K : NNReal} {f : H → H} (hf_anti : AntilipschitzWith K f)
    (hf_cont : Continuous f) : Function.Surjective f :=
  (hf_anti.bijective_of_continuous hf_cont).2

end AntilipschitzWith

/-- A uniform lower bound $c \|x - y\| \le \|f(x) - f(y)\|$ with $c > 0$ implies `AntilipschitzWith`
with constant $c^{-1}$. -/
lemma antilipschitzWith_of_mul_norm_sub_le {α β : Type*} [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] {c : ℝ} (hc : 0 < c) {f : α → β}
    (hf : ∀ x y : α, c * ‖x - y‖ ≤ ‖f x - f y‖) :
    AntilipschitzWith (Real.toNNReal c⁻¹) f := by
  refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
  rw [Real.coe_toNNReal c⁻¹ (inv_nonneg.mpr hc.le), dist_eq_norm, dist_eq_norm]
  exact (le_inv_mul_iff₀ hc).mpr (hf x y)

/-- A uniform lower bound $c \|x - y\| \le \|f(x) - f(y)\|$ with $c > 0$ on a normed additive
commutative group implies `Function.Injective`. -/
lemma injective_of_mul_norm_sub_le {α β : Type*} [NormedAddCommGroup α]
    [SeminormedAddCommGroup β] {c : ℝ} (hc : 0 < c) {f : α → β}
    (hf : ∀ x y : α, c * ‖x - y‖ ≤ ‖f x - f y‖) : Function.Injective f :=
  (antilipschitzWith_of_mul_norm_sub_le hc hf).injective

/-- On a finite-dimensional real inner product space $H$, any continuous map $f : H \to H$
satisfying $c \|x - y\| \le \|f(x) - f(y)\|$ with $c > 0$ is an open map (`IsOpenMap`). -/
theorem isOpenMap_of_continuous_of_mul_norm_sub_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {c : ℝ} (hc : 0 < c) {f : H → H}
    (hf_cont : Continuous f) (hf_low : ∀ x y : H, c * ‖x - y‖ ≤ ‖f x - f y‖) : IsOpenMap f :=
  (antilipschitzWith_of_mul_norm_sub_le hc hf_low).isOpenMap_of_continuous hf_cont

/-- On a complete normed additive commutative group $\alpha$, any continuous map
$f : \alpha \to \beta$ into a normed additive commutative group $\beta$ satisfying
$c \|x - y\| \le \|f(x) - f(y)\|$ with $c > 0$ has closed range. -/
theorem isClosed_range_of_continuous_of_mul_norm_sub_le {α β : Type*} [NormedAddCommGroup α]
    [NormedAddCommGroup β] [CompleteSpace α] {c : ℝ} (hc : 0 < c) {f : α → β}
    (hf_cont : Continuous f) (hf_low : ∀ x y : α, c * ‖x - y‖ ≤ ‖f x - f y‖) :
    IsClosed (Set.range f) :=
  (antilipschitzWith_of_mul_norm_sub_le hc hf_low).isClosed_range_of_continuous hf_cont

/-- On a finite-dimensional real inner product space $H$, any continuous map $f : H \to H$
satisfying $c \|x - y\| \le \|f(x) - f(y)\|$ with $c > 0$ is bijective (`Function.Bijective`). -/
theorem bijective_of_continuous_of_mul_norm_sub_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {c : ℝ} (hc : 0 < c) {f : H → H}
    (hf_cont : Continuous f) (hf_low : ∀ x y : H, c * ‖x - y‖ ≤ ‖f x - f y‖) :
    Function.Bijective f :=
  (antilipschitzWith_of_mul_norm_sub_le hc hf_low).bijective_of_continuous hf_cont

/-- On a finite-dimensional real inner product space $H$, any continuous map $f : H \to H$
satisfying $c \|x - y\| \le \|f(x) - f(y)\|$ with $c > 0$ is surjective (`Function.Surjective`). -/
theorem surjective_of_continuous_of_mul_norm_sub_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {c : ℝ} (hc : 0 < c) {f : H → H}
    (hf_cont : Continuous f) (hf_low : ∀ x y : H, c * ‖x - y‖ ≤ ‖f x - f y‖) :
    Function.Surjective f :=
  (bijective_of_continuous_of_mul_norm_sub_le hc hf_cont hf_low).2

end InvarianceOfDomainHilbert

section LocalRadialCompression

private lemma two_mul_one_add_norm_pos {E : Type*} [SeminormedAddCommGroup E] (z : E) :
    0 < 2 * (1 + ‖z‖) := by linarith [norm_nonneg z]

private lemma bijective_rangeFactorization_of_injective {X Y : Type*} {g : X → Y}
    (hg_inj : Function.Injective g) : Function.Bijective (Set.rangeFactorization g) :=
  ⟨fun _ _ h ↦ hg_inj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩

private lemma continuous_symm_ofBijective_rangeFactorization {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {g : X → Y} (hg_inj : Function.Injective g) (hg_open : IsOpenMap g) :
    Continuous (Equiv.ofBijective (Set.rangeFactorization g)
      (bijective_rangeFactorization_of_injective hg_inj)).symm := by
  let e : X ≃ ↥(Set.range g) :=
    Equiv.ofBijective (Set.rangeFactorization g) (bijective_rangeFactorization_of_injective hg_inj)
  rw [continuous_def]; intro V hV; rw [← e.image_eq_preimage_symm]
  have hpre : (Subtype.val : ↥(Set.range g) → Y) ⁻¹' (g '' V) = e '' V := by
    ext y; simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun ⟨x, hx, hgx⟩ ↦ ⟨x, hx, Subtype.ext hgx⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy ▸ rfl⟩⟩
  rw [← hpre]
  exact (hg_open V hV).preimage continuous_subtypeVal

private lemma continuous_symm_bijOn_image_equiv {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {U : Set X} (hU : IsOpen U) {f : X → Y} (hf_inj : Set.InjOn f U)
    (hopen : ∀ V ⊆ U, IsOpen V → IsOpen (f '' V)) : Continuous hf_inj.bijOn_image.equiv.symm := by
  let e : ↥U ≃ ↥(f '' U) := hf_inj.bijOn_image.equiv
  rw [continuous_def]; intro V hV; rw [← e.image_eq_preimage_symm]
  have himg : IsOpen (f '' ((Subtype.val : ↥U → X) '' V)) :=
    hopen _ (by rintro _ ⟨x, _, rfl⟩; exact x.property) (hU.isOpenMap_subtypeVal V hV)
  have hpre : (Subtype.val : ↥(f '' U) → Y) ⁻¹' (f '' ((Subtype.val : ↥U → X) '' V)) = e '' V := by
    ext y; simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hfx⟩ ↦ ⟨x, hx, Subtype.ext hfx⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨x.val, ⟨x, hx, rfl⟩, hxy ▸ rfl⟩⟩
  rw [← hpre]
  exact himg.preimage continuous_subtypeVal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial compression map $z \mapsto x_0 + \frac{r}{2 (1 + \|z\|)} z$ sending a real normed space
$E$ continuously and injectively into the open ball $B(x_0, r)$ for $r > 0$. -/
noncomputable def radialBallMap (x₀ : E) (r : ℝ) (z : E) : E :=
  x₀ + (r / (2 * (1 + ‖z‖))) • z

lemma radialBallMap_def (x₀ : E) (r : ℝ) (z : E) :
    radialBallMap x₀ r z = x₀ + (r / (2 * (1 + ‖z‖))) • z := rfl

/-- At the origin $0 \in E$, `radialBallMap` evaluates to the center $x_0$. -/
@[simp, grind =]
lemma radialBallMap_zero (x₀ : E) (r : ℝ) : radialBallMap x₀ r 0 = x₀ := by simp [radialBallMap]

/-- For every $x_0 \in E$ and $r \in \mathbb{R}$, `radialBallMap x₀ r` is continuous on $E$. -/
lemma continuous_radialBallMap (x₀ : E) (r : ℝ) : Continuous (radialBallMap x₀ r) :=
  continuous_const.add
    ((continuous_const.div (continuous_const.mul (continuous_const.add continuous_norm))
      fun z ↦ (two_mul_one_add_norm_pos z).ne').smul continuous_id)

/-- For $r > 0$, `radialBallMap x₀ r` maps every $z \in E$ into `Metric.ball x₀ r`. -/
lemma radialBallMap_mem_ball (x₀ : E) {r : ℝ} (hr : 0 < r) (z : E) :
    radialBallMap x₀ r z ∈ Metric.ball x₀ r := by
  have hden : 0 < 2 * (1 + ‖z‖) := two_mul_one_add_norm_pos z
  rw [Metric.mem_ball, radialBallMap, dist_self_add_left, norm_smul,
    Real.norm_of_nonneg (div_nonneg hr.le hden.le), div_mul_eq_mul_div, div_lt_iff₀ hden]
  nlinarith [norm_nonneg z]

/-- For $r > 0$, `radialBallMap x₀ r` is globally injective on $E$. -/
lemma injective_radialBallMap (x₀ : E) {r : ℝ} (hr : 0 < r) :
    Function.Injective (radialBallMap x₀ r) := by
  intro z₁ z₂ heq
  have hsmul : (r / (2 * (1 + ‖z₁‖))) • z₁ = (r / (2 * (1 + ‖z₂‖))) • z₂ := add_left_cancel heq
  have hden₁ : 0 < 2 * (1 + ‖z₁‖) := two_mul_one_add_norm_pos z₁
  have hden₂ : 0 < 2 * (1 + ‖z₂‖) := two_mul_one_add_norm_pos z₂
  have hc₁ : 0 < r / (2 * (1 + ‖z₁‖)) := div_pos hr hden₁
  have hc₂ : 0 < r / (2 * (1 + ‖z₂‖)) := div_pos hr hden₂
  have hnorm_eq := congrArg norm hsmul
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁.le, Real.norm_of_nonneg hc₂.le,
    div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hden₁.ne' hden₂.ne'] at hnorm_eq
  have hnorm_z : ‖z₁‖ = ‖z₂‖ := by nlinarith
  rw [hnorm_z] at hsmul
  exact smul_right_injective E hc₂.ne' hsmul

end LocalRadialCompression

section LocalEuclideanInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Let $E$ be a finite-dimensional real inner product space and $U \subseteq E$ be open. For any
continuous injective map $g : U \to E$, `Set.range g` is open in $E$. -/
theorem isOpen_range_of_continuous_injective_subtype {U : Set E} (hU : IsOpen U)
    {g : ↥U → E} (hg_cont : Continuous g) (hg_inj : Function.Injective g) :
    IsOpen (Set.range g) := by
  rw [isOpen_iff_mem_nhds]; rintro _ ⟨u₀, rfl⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU u₀.val u₀.property
  let ψ : E → ↥U :=
      fun z ↦ ⟨radialBallMap u₀.val r z, hr_sub (radialBallMap_mem_ball u₀.val hr_pos z)⟩
  have hψ_cont : Continuous ψ := (continuous_radialBallMap u₀.val r).subtype_mk _
  have hψ_inj : Function.Injective ψ := fun _ _ h ↦
    injective_radialBallMap u₀.val hr_pos (congrArg Subtype.val h)
  have hrange_open : IsOpen (Set.range (g ∘ ψ)) :=
    (isOpenMap_of_continuous_injective (hg_cont.comp hψ_cont) (hg_inj.comp hψ_inj)).isOpen_range
  have hmem : g u₀ ∈ Set.range (g ∘ ψ) :=
    ⟨0, by simp only [Function.comp_apply, ψ, radialBallMap_zero, Subtype.coe_eta]⟩
  exact Filter.mem_of_superset (hrange_open.mem_nhds hmem) (Set.range_comp_subset_range ψ g)

/-- Let $E$ be a finite-dimensional real inner product space and $U \subseteq E$ be open. Every
continuous injective map $g : U \to E$ is an open map (`IsOpenMap`). -/
theorem isOpenMap_of_continuous_injective_subtype {U : Set E} (hU : IsOpen U)
    {g : ↥U → E} (hg_cont : Continuous g) (hg_inj : Function.Injective g) : IsOpenMap g := by
  intro V hV
  let j : ↥((Subtype.val : ↥U → E) '' V) → ↥U := fun w ↦
    ⟨w.val, by rcases w.property with ⟨v, _, hvw⟩; exact hvw ▸ v.property⟩
  have hrange : Set.range (g ∘ j) = g '' V := by
    ext y; simp only [Set.mem_range, Set.mem_image]
    exact ⟨fun ⟨⟨_, ⟨v, hv, rfl⟩⟩, h⟩ ↦ ⟨v, hv, h⟩, fun ⟨v, hv, h⟩ ↦ ⟨⟨v.val, ⟨v, hv, rfl⟩⟩, h⟩⟩
  rw [← hrange]
  exact isOpen_range_of_continuous_injective_subtype (hU.isOpenMap_subtypeVal V hV)
    (hg_cont.comp (continuous_subtypeVal.subtype_mk _))
    (hg_inj.comp fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥U → E) h))

/-- Let $E$ be a finite-dimensional real inner product space and $U \subseteq E$ be open. Every
continuous injective map $g : U \to E$ is an open embedding (`Topology.IsOpenEmbedding`). -/
theorem isOpenEmbedding_of_continuous_injective_subtype {U : Set E} (hU : IsOpen U)
    {g : ↥U → E} (hg_cont : Continuous g) (hg_inj : Function.Injective g) :
    Topology.IsOpenEmbedding g :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hg_cont hg_inj
    (isOpenMap_of_continuous_injective_subtype hU hg_cont hg_inj)

/-- Explicit homeomorphism from an open subset $U \subseteq E$ onto `Set.range g` for a continuous
injective map $g : U \to E$ on a finite-dimensional real inner product space $E$. -/
noncomputable def homeomorphRangeOfContinuousInjective {U : Set E} (hU : IsOpen U)
    {g : ↥U → E} (hg_cont : Continuous g) (hg_inj : Function.Injective g) :
    ↥U ≃ₜ ↥(Set.range g) where
  toEquiv := Equiv.ofBijective (Set.rangeFactorization g)
    (by exact bijective_rangeFactorization_of_injective hg_inj)
  continuous_toFun := hg_cont.subtype_mk _
  continuous_invFun := by
    exact continuous_symm_ofBijective_rangeFactorization hg_inj
      (isOpenMap_of_continuous_injective_subtype hU hg_cont hg_inj)

/-- Coercing `homeomorphRangeOfContinuousInjective` to $E$ evaluates $g$. -/
@[simp, grind =]
theorem coe_homeomorphRangeOfContinuousInjective_apply {U : Set E} (hU : IsOpen U)
    {g : ↥U → E} (hg_cont : Continuous g) (hg_inj : Function.Injective g) (x : ↥U) :
    ((homeomorphRangeOfContinuousInjective hU hg_cont hg_inj x) : E) = g x := rfl

/-- Applying $g$ to `(homeomorphRangeOfContinuousInjective hU hg_cont hg_inj).symm y` recovers
$y$. -/
theorem apply_homeomorphRangeOfContinuousInjective_symm {U : Set E} (hU : IsOpen U)
    {g : ↥U → E} (hg_cont : Continuous g) (hg_inj : Function.Injective g) (y : ↥(Set.range g)) :
    g ((homeomorphRangeOfContinuousInjective hU hg_cont hg_inj).symm y) = (y : E) :=
  congrArg Subtype.val ((homeomorphRangeOfContinuousInjective hU hg_cont hg_inj).apply_symm_apply y)

/-- **Local Euclidean invariance of domain**: if $E$ is a finite-dimensional real inner product
space, $U \subseteq E$ is open, and $f : E \to E$ is continuous and injective on $U$, then $f '' U$
is open in $E$. -/
theorem isOpen_image_of_continuousOn_injOn {U : Set E} (hU : IsOpen U)
    {f : E → E} (hf_cont : ContinuousOn f U) (hf_inj : Set.InjOn f U) : IsOpen (f '' U) := by
  rw [← Set.range_domRestrict f U]
  exact isOpen_range_of_continuous_injective_subtype hU hf_cont.domRestrict hf_inj.injective

/-- Explicit homeomorphism $U \simeq_{\mathrm{top}} f '' U$ induced by $f : E \to E$ continuous and
injective on an open subset $U$ of a finite-dimensional real inner product space $E$. -/
noncomputable def homeomorphImageOfContinuousOnInjOn {U : Set E} (hU : IsOpen U)
    {f : E → E} (hf_cont : ContinuousOn f U) (hf_inj : Set.InjOn f U) : ↥U ≃ₜ ↥(f '' U) where
  toEquiv := hf_inj.bijOn_image.equiv
  continuous_toFun :=
      (hf_cont.comp_continuous continuous_subtypeVal fun x ↦ x.property).subtype_mk _
  continuous_invFun := by
    exact continuous_symm_bijOn_image_equiv hU hf_inj fun _ hVU hVo ↦
      isOpen_image_of_continuousOn_injOn hVo (hf_cont.mono hVU) (hf_inj.mono hVU)

/-- Coercing `homeomorphImageOfContinuousOnInjOn` to $E$ evaluates $f$ at the subtype value. -/
@[simp, grind =]
theorem coe_homeomorphImageOfContinuousOnInjOn_apply {U : Set E} (hU : IsOpen U)
    {f : E → E} (hf_cont : ContinuousOn f U) (hf_inj : Set.InjOn f U) (x : ↥U) :
    ((homeomorphImageOfContinuousOnInjOn hU hf_cont hf_inj x) : E) = f x.val := rfl

/-- Applying $f$ to `(homeomorphImageOfContinuousOnInjOn hU hf_cont hf_inj).symm y` recovers $y$. -/
theorem apply_coe_homeomorphImageOfContinuousOnInjOn_symm {U : Set E} (hU : IsOpen U)
    {f : E → E} (hf_cont : ContinuousOn f U) (hf_inj : Set.InjOn f U) (y : ↥(f '' U)) :
    f (((homeomorphImageOfContinuousOnInjOn hU hf_cont hf_inj).symm y) : E) = (y : E) :=
  congrArg Subtype.val ((homeomorphImageOfContinuousOnInjOn hU hf_cont hf_inj).apply_symm_apply y)

end LocalEuclideanInvariance

section ManifoldInvarianceEqualDim

namespace ChartedSpace

/-- **Local invariance of domain on topological $n$-manifolds**: for $M, N$ charted on
$\mathbb{R}^n$ and open $U \subseteq M$, if $f : M \to N$ is continuous and injective on $U$, then
$f '' U$ is open in $N$. -/
theorem isOpen_image_of_continuousOn_injOn (n : ℕ) {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {U : Set M} (hU : IsOpen U) {f : M → N}
    (hf_cont : ContinuousOn f U) (hf_inj : Set.InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]; rintro _ ⟨x, hxU, rfl⟩
  let eM := chartAt (EuclideanSpace ℝ (Fin n)) x
  let eN := chartAt (EuclideanSpace ℝ (Fin n)) (f x)
  let W : Set M := (U ∩ f ⁻¹' eN.source) ∩ eM.source
  have hW_open : IsOpen W := (hf_cont.isOpen_inter_preimage hU eN.open_source).inter eM.open_source
  have hxW : x ∈ W := ⟨⟨hxU, mem_chart_source _ (f x)⟩, mem_chart_source _ x⟩
  let V₀ : Set (EuclideanSpace ℝ (Fin n)) := eM '' W
  have hV₀_open : IsOpen V₀ :=
    (eM.isOpen_image_iff_of_subset_source Set.inter_subset_right).mpr hW_open
  have hV₀_sub_tgt : V₀ ⊆ eM.target := by rintro _ ⟨_, hz, rfl⟩; exact eM.map_source hz.2
  have hsymm_maps_W : Set.MapsTo eM.symm V₀ W := by
    rintro _ ⟨z, hz, rfl⟩; rwa [eM.left_inv hz.2]
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ eN (f (eM.symm z))
  have hF_cont : ContinuousOn F V₀ :=
    eN.continuousOn.comp (hf_cont.comp (eM.continuousOn_symm.mono hV₀_sub_tgt)
      fun _ hz ↦ (hsymm_maps_W hz).1.1) fun _ hz ↦ (hsymm_maps_W hz).1.2
  have hF_inj : Set.InjOn F V₀ := fun z₁ hz₁ z₂ hz₂ heq ↦
    eM.symm.injOn (hV₀_sub_tgt hz₁) (hV₀_sub_tgt hz₂)
      (hf_inj (hsymm_maps_W hz₁).1.1 (hsymm_maps_W hz₂).1.1
        (eN.injOn (hsymm_maps_W hz₁).1.2 (hsymm_maps_W hz₂).1.2 heq))
  have hFV₀_open : IsOpen (F '' V₀) :=
    _root_.isOpen_image_of_continuousOn_injOn hV₀_open hF_cont hF_inj
  have hFV₀_sub_tgt : F '' V₀ ⊆ eN.target := by
    rintro _ ⟨_, hz, rfl⟩; exact eN.map_source (hsymm_maps_W hz).1.2
  have hout_open : IsOpen (eN.symm '' (F '' V₀)) :=
    (eN.symm.isOpen_image_iff_of_subset_source hFV₀_sub_tgt).mpr hFV₀_open
  have hfx_mem : f x ∈ eN.symm '' (F '' V₀) := by
    refine ⟨F (eM x), ⟨eM x, ⟨x, hxW, rfl⟩, rfl⟩, ?_⟩
    dsimp [F]; rw [eM.left_inv hxW.2, eN.left_inv hxW.1.2]
  have hout_sub : eN.symm '' (F '' V₀) ⊆ f '' U := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨eM.symm z, (hsymm_maps_W hz).1.1, (eN.left_inv (hsymm_maps_W hz).1.2).symm⟩
  exact Filter.mem_of_superset (hout_open.mem_nhds hfx_mem) hout_sub

/-- For an open subset $U$ of a topological $n$-manifold $M$, any continuous injective map
$g : U \to N$ into a topological $n$-manifold $N$ is an open map (`IsOpenMap`). -/
theorem isOpenMap_of_continuous_injective_subtype (n : ℕ) {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {U : Set M} (hU : IsOpen U) {g : ↥U → N}
    (hg_cont : Continuous g) (hg_inj : Function.Injective g) : IsOpenMap g := by
  classical
  intro V hV
  have hVU_open : IsOpen ((Subtype.val : ↥U → M) '' V) := hU.isOpenMap_subtypeVal V hV
  rcases V.eq_empty_or_nonempty with rfl | ⟨v₀, _⟩
  · simp
  · let fExt : M → N := fun x ↦ if hx : x ∈ U then g ⟨x, hx⟩ else g v₀
    have hf_cont : ContinuousOn fExt ((Subtype.val : ↥U → M) '' V) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : ((Subtype.val : ↥U → M) '' V).domRestrict fExt =
          fun w ↦ g ⟨w.val, by rcases w.property with ⟨v, _, h⟩; exact h ▸ v.property⟩ := by
        ext w; have hwU : w.val ∈ U := by rcases w.property with ⟨v, _, h⟩; exact h ▸ v.property
        simp [fExt, hwU]
      rw [heq]; exact hg_cont.comp (continuous_subtypeVal.subtype_mk _)
    have hf_inj : Set.InjOn fExt ((Subtype.val : ↥U → M) '' V) := by
      rintro _ ⟨v₁, _, rfl⟩ _ ⟨v₂, _, rfl⟩ heq
      simp only [fExt, v₁.property, v₂.property, ↓reduceDIte] at heq
      exact congrArg Subtype.val (hg_inj heq)
    have himg : fExt '' ((Subtype.val : ↥U → M) '' V) = g '' V := by
      ext y; simp only [Set.mem_image]
      exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, h⟩ ↦ ⟨v, hv, by simpa [fExt, v.property] using h⟩,
        fun ⟨v, hv, h⟩ ↦ ⟨v.val, ⟨v, hv, rfl⟩, by simp [fExt, v.property, h]⟩⟩
    rw [← himg]
    exact isOpen_image_of_continuousOn_injOn n hVU_open hf_cont hf_inj

/-- For an open subset $U$ of a topological $n$-manifold $M$, any continuous injective map
$g : U \to N$ into a topological $n$-manifold $N$ is an open embedding. -/
theorem isOpenEmbedding_of_continuous_injective_subtype (n : ℕ) {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {U : Set M} (hU : IsOpen U) {g : ↥U → N}
    (hg_cont : Continuous g) (hg_inj : Function.Injective g) : Topology.IsOpenEmbedding g :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hg_cont hg_inj
    (isOpenMap_of_continuous_injective_subtype n hU hg_cont hg_inj)

/-- Explicit homeomorphism $U \simeq_{\mathrm{top}} f '' U$ for $f : M \to N$ between topological
$n$-manifolds that is continuous and injective on open $U \subseteq M$. -/
noncomputable def homeomorphImageOfContinuousOnInjOn (n : ℕ) {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {U : Set M} (hU : IsOpen U) {f : M → N}
    (hf_cont : ContinuousOn f U) (hf_inj : Set.InjOn f U) : ↥U ≃ₜ ↥(f '' U) where
  toEquiv := hf_inj.bijOn_image.equiv
  continuous_toFun :=
      (hf_cont.comp_continuous continuous_subtypeVal fun x ↦ x.property).subtype_mk _
  continuous_invFun := by
    exact continuous_symm_bijOn_image_equiv hU hf_inj fun _ hVU hVo ↦
      isOpen_image_of_continuousOn_injOn n hVo (hf_cont.mono hVU) (hf_inj.mono hVU)

/-- Coercing `ChartedSpace.homeomorphImageOfContinuousOnInjOn` to $N$ evaluates $f$. -/
@[simp, grind =]
theorem coe_homeomorphImageOfContinuousOnInjOn_apply (n : ℕ) {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {U : Set M} (hU : IsOpen U) {f : M → N}
    (hf_cont : ContinuousOn f U) (hf_inj : Set.InjOn f U) (x : ↥U) :
    ((homeomorphImageOfContinuousOnInjOn n hU hf_cont hf_inj x) : N) = f x.val := rfl

/-- Applying $f$ to `(ChartedSpace.homeomorphImageOfContinuousOnInjOn n hU hf_cont hf_inj).symm y`
recovers $y$. -/
theorem apply_coe_homeomorphImageOfContinuousOnInjOn_symm (n : ℕ) {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {U : Set M} (hU : IsOpen U) {f : M → N}
    (hf_cont : ContinuousOn f U) (hf_inj : Set.InjOn f U) (y : ↥(f '' U)) :
    f (((homeomorphImageOfContinuousOnInjOn n hU hf_cont hf_inj).symm y) : M) = (y : N) :=
  congrArg Subtype.val ((homeomorphImageOfContinuousOnInjOn n hU hf_cont hf_inj).apply_symm_apply y)

/-- **Invariance of domain for topological $n$-manifolds**: every continuous injective map
$f : M \to N$ between topological $n$-manifolds is an open map (`IsOpenMap`). -/
theorem isOpenMap_of_continuous_injective (n : ℕ) {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {f : M → N} (hf_cont : Continuous f) (hf_inj : Function.Injective f) : IsOpenMap f :=
  fun _ hU ↦ isOpen_image_of_continuousOn_injOn n hU hf_cont.continuousOn hf_inj.injOn

/-- Every continuous injective map $f : M \to N$ between topological $n$-manifolds is an open
embedding (`Topology.IsOpenEmbedding`). -/
theorem isOpenEmbedding_of_continuous_injective (n : ℕ) {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {f : M → N} (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    Topology.IsOpenEmbedding f :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hf_cont hf_inj
    (isOpenMap_of_continuous_injective n hf_cont hf_inj)

/-- Every continuous injective map $f : M \to N$ between topological $n$-manifolds has open range
in $N$. -/
theorem isOpen_range_of_continuous_injective (n : ℕ) {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {f : M → N} (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    IsOpen (Set.range f) :=
  (isOpenMap_of_continuous_injective n hf_cont hf_inj).isOpen_range

/-- Explicit homeomorphism $M \simeq_{\mathrm{top}} \mathrm{range}(f)$ for a continuous injective
map $f : M \to N$ between topological $n$-manifolds. -/
noncomputable def homeomorphRangeOfContinuousInjective (n : ℕ) {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {f : M → N} (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    M ≃ₜ ↥(Set.range f) where
  toEquiv := Equiv.ofBijective (Set.rangeFactorization f)
    (by exact bijective_rangeFactorization_of_injective hf_inj)
  continuous_toFun := hf_cont.subtype_mk _
  continuous_invFun := by
    exact continuous_symm_ofBijective_rangeFactorization hf_inj
      (isOpenMap_of_continuous_injective n hf_cont hf_inj)

/-- Coercing `ChartedSpace.homeomorphRangeOfContinuousInjective` to $N$ evaluates $f$. -/
@[simp, grind =]
theorem coe_homeomorphRangeOfContinuousInjective_apply (n : ℕ) {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {f : M → N} (hf_cont : Continuous f) (hf_inj : Function.Injective f) (x : M) :
    ((homeomorphRangeOfContinuousInjective n hf_cont hf_inj x) : N) = f x := rfl

/-- Applying $f$ to `(ChartedSpace.homeomorphRangeOfContinuousInjective n hf_cont hf_inj).symm y`
recovers $y$. -/
theorem apply_homeomorphRangeOfContinuousInjective_symm (n : ℕ) {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {f : M → N} (hf_cont : Continuous f) (hf_inj : Function.Injective f) (y : ↥(Set.range f)) :
    f ((homeomorphRangeOfContinuousInjective n hf_cont hf_inj).symm y) = (y : N) :=
  congrArg Subtype.val ((homeomorphRangeOfContinuousInjective n hf_cont hf_inj).apply_symm_apply y)

/-- If $X$ is homeomorphic to an open subset $U \subseteq M$ of a topological $n$-manifold, every
continuous injective map $g : X \to N$ into a topological $n$-manifold $N$ is `IsOpenMap`. -/
theorem isOpenMap_of_homeomorph_open (n : ℕ) {X M N : Type*}
    [TopologicalSpace X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {U : Set M} (hU : IsOpen U) (e : X ≃ₜ ↥U) {g : X → N}
    (hg_cont : Continuous g) (hg_inj : Function.Injective g) : IsOpenMap g := by
  have heq : g = (g ∘ e.symm) ∘ e := by ext x; simp
  rw [heq]
  exact (isOpenMap_of_continuous_injective_subtype n hU
    (hg_cont.comp e.symm.continuous) (hg_inj.comp e.symm.injective)).comp e.isOpenMap

/-- If $X$ is homeomorphic to an open subset $U \subseteq M$ of a topological $n$-manifold, every
continuous injective map $g : X \to N$ into a topological $n$-manifold $N$ is an open embedding. -/
theorem isOpenEmbedding_of_homeomorph_open (n : ℕ) {X M N : Type*}
    [TopologicalSpace X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {U : Set M} (hU : IsOpen U) (e : X ≃ₜ ↥U) {g : X → N}
    (hg_cont : Continuous g) (hg_inj : Function.Injective g) : Topology.IsOpenEmbedding g :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hg_cont hg_inj
    (isOpenMap_of_homeomorph_open n hU e hg_cont hg_inj)

end ChartedSpace

end ManifoldInvarianceEqualDim

section ManifoldDimensionInvariance

/-- Zero-padded coordinate inclusion from `EuclideanSpace ℝ (Fin n)` into
`EuclideanSpace ℝ (Fin k)`, extending coordinates $i \ge n$ by $0$. -/
def euclideanPadZero {n k : ℕ} (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i : Fin k ↦ if h : i.val < n then v ⟨i.val, h⟩ else 0

lemma euclideanPadZero_def {n k : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    euclideanPadZero v = WithLp.toLp 2 fun i : Fin k ↦ if h : i.val < n then v ⟨i.val, h⟩ else 0 :=
  rfl

/-- Below coordinate index $n$, `euclideanPadZero` preserves the original coordinate of $v$. -/
@[simp, grind =]
lemma euclideanPadZero_apply_lt {n k : ℕ} (v : EuclideanSpace ℝ (Fin n)) {i : Fin k}
    (hi : i.val < n) : euclideanPadZero v i = v ⟨i.val, hi⟩ := by simp [euclideanPadZero, hi]

/-- From coordinate index $n$ onward, `euclideanPadZero` vanishes. -/
@[simp, grind =]
lemma euclideanPadZero_apply_ge {n k : ℕ} (v : EuclideanSpace ℝ (Fin n)) {i : Fin k}
    (hi : n ≤ i.val) : euclideanPadZero v i = 0 := by simp [euclideanPadZero, not_lt.mpr hi]

/-- `euclideanPadZero` is continuous for all $n, k \in \mathbb{N}$. -/
lemma continuous_euclideanPadZero (n k : ℕ) :
    Continuous (euclideanPadZero : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)) := by
  rw [← (EuclideanSpace.equiv (Fin k) ℝ).comp_continuous_iff]
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i.val < n
  · have heq : (fun v : EuclideanSpace ℝ (Fin n) ↦
        (⇑(EuclideanSpace.equiv (Fin k) ℝ) ∘ euclideanPadZero) v i) = fun v ↦ v ⟨i.val, hi⟩ := by
      ext v; exact euclideanPadZero_apply_lt v hi
    rw [heq]; exact (EuclideanSpace.proj (⟨i.val, hi⟩ : Fin n)).continuous
  · have heq : (fun v : EuclideanSpace ℝ (Fin n) ↦
        (⇑(EuclideanSpace.equiv (Fin k) ℝ) ∘ euclideanPadZero) v i) = fun _ ↦ 0 := by
      ext v; exact euclideanPadZero_apply_ge v (not_lt.mp hi)
    rw [heq]; exact continuous_const

/-- Whenever $n \le k$, `euclideanPadZero` is injective. -/
lemma injective_euclideanPadZero {n k : ℕ} (hnk : n ≤ k) :
    Function.Injective
      (euclideanPadZero : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)) := by
  intro v₁ v₂ heq; ext j
  have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin k) ↦ w ⟨j.val, j.isLt.trans_le hnk⟩) heq
  simpa [euclideanPadZero_apply_lt _ j.isLt] using hcoord

namespace ChartedSpace

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- **Non-embedding of open subsets of higher-dimensional manifolds**: if $U \subseteq M$ is a
nonempty open subset of a topological $k$-manifold $M$ and $N$ is a topological $n$-manifold with
$n < k$, then no continuous map $g : U \to N$ is injective. -/
theorem not_injective_of_continuous_subtype_of_lt {n k : ℕ} (hnk : n < k)
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {U : Set M} (hU : IsOpen U) (hUne : U.Nonempty)
    {g : ↥U → N} (hg_cont : Continuous g) : ¬ Function.Injective g := by
  intro hg_inj
  obtain ⟨x₀, hx₀⟩ := hUne
  let u₀ : ↥U := ⟨x₀, hx₀⟩
  let eM := chartAt (EuclideanSpace ℝ (Fin k)) x₀
  let eN := chartAt (EuclideanSpace ℝ (Fin n)) (g u₀)
  let WU : Set ↥U := (Subtype.val ⁻¹' eM.source) ∩ (g ⁻¹' eN.source)
  have hWU_open : IsOpen WU :=
    (eM.open_source.preimage continuous_subtypeVal).inter (eN.open_source.preimage hg_cont)
  have hu₀_WU : u₀ ∈ WU := ⟨mem_chart_source _ x₀, mem_chart_source _ (g u₀)⟩
  let W : Set M := (Subtype.val : ↥U → M) '' WU
  have hW_sub_eM : W ⊆ eM.source := by rintro _ ⟨u, hu, rfl⟩; exact hu.1
  let Vk : Set (EuclideanSpace ℝ (Fin k)) := eM '' W
  have hVk_open : IsOpen Vk :=
    (eM.isOpen_image_iff_of_subset_source hW_sub_eM).mpr (hU.isOpenMap_subtypeVal WU hWU_open)
  have hVk_sub_tgt : Vk ⊆ eM.target := by
    rintro _ ⟨_, hz, rfl⟩; exact eM.map_source (hW_sub_eM hz)
  have hsymm_W : ∀ z ∈ Vk, eM.symm z ∈ W := by
    rintro _ ⟨w, hw, rfl⟩; rwa [eM.left_inv (hW_sub_eM hw)]
  have hsymm_U : ∀ z ∈ Vk, eM.symm z ∈ U := by
    intro z hz; rcases hsymm_W z hz with ⟨u, _, hu_eq⟩; exact hu_eq ▸ u.property
  have hsymm_eN : ∀ z (hz : z ∈ Vk), g ⟨eM.symm z, hsymm_U z hz⟩ ∈ eN.source := by
    intro z hz; rcases hsymm_W z hz with ⟨u, hu, hu_eq⟩
    exact (Subtype.ext hu_eq.symm : (⟨eM.symm z, hsymm_U z hz⟩ : ↥U) = u) ▸ hu.2
  let ψ : ↥Vk → EuclideanSpace ℝ (Fin k) := fun w ↦
    euclideanPadZero (eN (g ⟨eM.symm w.val, hsymm_U w.val w.property⟩))
  have hψ_cont : Continuous ψ :=
    (continuous_euclideanPadZero n k).comp (eN.continuousOn.comp_continuous
      (hg_cont.comp ((eM.continuousOn_symm.comp_continuous continuous_subtypeVal
        fun w ↦ hVk_sub_tgt w.property).subtype_mk _)) fun w ↦ hsymm_eN w.val w.property)
  have hψ_inj : Function.Injective ψ := fun w₁ w₂ heq ↦ Subtype.ext
    (eM.symm.injOn (hVk_sub_tgt w₁.property) (hVk_sub_tgt w₂.property) (congrArg Subtype.val (hg_inj
      (eN.injOn (hsymm_eN w₁.val w₁.property) (hsymm_eN w₂.val w₂.property)
        (injective_euclideanPadZero hnk.le heq)))))
  let w₀ : ↥Vk := ⟨eM x₀, ⟨x₀, ⟨u₀, hu₀_WU, rfl⟩, rfl⟩⟩
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp
    (_root_.isOpen_range_of_continuous_injective_subtype hVk_open hψ_cont hψ_inj) (ψ w₀) ⟨w₀, rfl⟩
  let idx : Fin k := ⟨n, hnk⟩
  let δv : EuclideanSpace ℝ (Fin k) := PiLp.single 2 idx (ε / 2)
  have hδv_mem : ψ w₀ + δv ∈ Metric.ball (ψ w₀) ε := by
    rw [Metric.mem_ball, dist_self_add_left, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos (half_pos hε_pos)]
    exact half_lt_self hε_pos
  obtain ⟨w, hw_eq⟩ := hε_sub hδv_mem
  have hcoord_w : ψ w idx = 0 := euclideanPadZero_apply_ge _ le_rfl
  have hcoord_w₀ : ψ w₀ idx = 0 := euclideanPadZero_apply_ge _ le_rfl
  have hcoord_eq := congrArg (fun y : EuclideanSpace ℝ (Fin k) ↦ y idx) hw_eq
  simp only [hcoord_w, PiLp.add_apply, hcoord_w₀, zero_add, δv, PiLp.single_apply,
    ↓reduceIte] at hcoord_eq
  linarith

/-- If $U \subseteq M$ is a nonempty open subset of a topological $k$-manifold and $N$ is a
topological $n$-manifold with $n < k$, there exists no continuous injective map $g : U \to N$. -/
theorem not_exists_continuous_injective_subtype_of_lt {n k : ℕ} (hnk : n < k)
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {U : Set M} (hU : IsOpen U) (hUne : U.Nonempty) :
    ¬ ∃ g : ↥U → N, Continuous g ∧ Function.Injective g :=
  fun ⟨_, hg_cont, hg_inj⟩ ↦ not_injective_of_continuous_subtype_of_lt hnk hU hUne hg_cont hg_inj

/-- If $U \subseteq M$ is a nonempty open subset of a topological $k$-manifold and $N$ is a
topological $n$-manifold with $n < k$, no map $f : M \to N$ continuous on $U$ is injective on
$U$. -/
theorem not_injOn_of_continuousOn_of_lt {n k : ℕ} (hnk : n < k)
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {U : Set M} (hU : IsOpen U) (hUne : U.Nonempty) {f : M → N} (hf_cont : ContinuousOn f U) :
    ¬ Set.InjOn f U := fun hf_inj ↦
  not_injective_of_continuous_subtype_of_lt hnk hU hUne hf_cont.domRestrict hf_inj.injective

/-- If $U \subseteq M$ is a nonempty open subset of a topological $k$-manifold and $N$ is a
topological $n$-manifold with $n < k$, there exists no map $f : M \to N$ continuous and injective
on $U$. -/
theorem not_exists_continuousOn_injOn_of_lt {n k : ℕ} (hnk : n < k)
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {U : Set M} (hU : IsOpen U) (hUne : U.Nonempty) :
    ¬ ∃ f : M → N, ContinuousOn f U ∧ Set.InjOn f U :=
  fun ⟨_, hf_cont, hf_inj⟩ ↦ not_injOn_of_continuousOn_of_lt hnk hU hUne hf_cont hf_inj

/-- **Topological invariance of manifold dimension**: if $M$ is a nonempty topological $k$-manifold
homeomorphic to a topological $n$-manifold $N$, then $k = n$. -/
theorem eq_of_homeomorph (k n : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [Nonempty M] (e : M ≃ₜ N) : k = n := by
  rcases lt_trichotomy k n with hkn | rfl | hnk
  · exact False.elim (not_injOn_of_continuousOn_of_lt hkn isOpen_univ
      ⟨e (Classical.arbitrary M), Set.mem_univ _⟩ e.symm.continuous.continuousOn
      e.symm.injective.injOn)
  · rfl
  · exact False.elim (not_injOn_of_continuousOn_of_lt hnk isOpen_univ
      Set.univ_nonempty e.continuous.continuousOn e.injective.injOn)

/-- **Topological invariance of manifold dimension** (`Nonempty` homeomorphism form): if $M$ is a
nonempty topological $k$-manifold and $N$ is a topological $n$-manifold with `Nonempty (M ≃ₜ N)`,
then $k = n$. -/
theorem eq_of_nonempty_homeomorph (k n : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (hM : Nonempty M) (he : Nonempty (M ≃ₜ N)) : k = n := by
  rcases hM with ⟨x⟩; rcases he with ⟨e⟩
  have : Nonempty M := ⟨x⟩
  exact eq_of_homeomorph k n e

end ChartedSpace

end ManifoldDimensionInvariance

section NontrivialWitnesses

/-- Concrete `[Nontrivial]` witness for the image of the open unit ball in $\mathbb{R}^2$ under
`radialBallMap`. -/
theorem nontrivial_image_radialBallMap_euclideanTwo :
    Nontrivial ↥(radialBallMap (0 : EuclideanSpace ℝ (Fin 2)) 1 ''
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  let v : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (0 : Fin 2) (1 / 2)
  have hv : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
    norm_num
  refine ⟨⟨radialBallMap 0 1 0, 0, Metric.mem_ball_self zero_lt_one, rfl⟩,
    ⟨radialBallMap 0 1 v, v, hv, rfl⟩, fun heq ↦ ?_⟩
  have hv0 : (0 : EuclideanSpace ℝ (Fin 2)) = v :=
    injective_radialBallMap 0 zero_lt_one (congrArg Subtype.val heq)
  have hc := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hv0
  simp only [PiLp.zero_apply, v, PiLp.single_apply, ↓reduceIte] at hc
  norm_num at hc

/-- Concrete witness for local Euclidean invariance of domain: on $\mathbb{R}^2$, the nonlinear
radial compression `radialBallMap` maps the open unit ball onto an open subset of $\mathbb{R}^2$. -/
theorem isOpen_image_radialBallMap_euclideanTwo :
    IsOpen (radialBallMap (0 : EuclideanSpace ℝ (Fin 2)) 1 ''
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  isOpen_image_of_continuousOn_injOn Metric.isOpen_ball
    (continuous_radialBallMap 0 1).continuousOn (injective_radialBallMap 0 zero_lt_one).injOn

end NontrivialWitnesses
