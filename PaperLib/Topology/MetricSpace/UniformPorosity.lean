module

public import PaperLib.Topology.MetricSpace.AssouadDimension
public import PaperLib.Topology.MetricSpace.Porosity

/-!
# Uniform Metric Porosity and the Luukkainen--Fraser Assouad Characterization

This module formalizes uniform (all-scale) metric porosity (`Metric.IsUniformlyPorous`) for subsets
of arbitrary pseudometric spaces and establishes the Luukkainen--Fraser characterization of uniform
porosity via Assouad dimension (`Metric.assouadDim`) on nontrivial finite-dimensional real inner
product spaces:
$$\text{`IsUniformlyPorous A`} \iff \dim_{\mathrm{A}}(A) < \dim_{\mathbb{R}}(E).$$

In contrast to upper small-scale porosity (`Metric.IsPorous`), which takes a limit superior as the
scale tends to $0$, uniform porosity requires a fixed relative hole radius $\alpha \in (0, 1/2)$ at
every point $x \in A$ and every positive scale $r > 0$. We develop its threshold-free positivity
characterization, subset heredity, closure invariance, implication to `Metric.IsPorous`, uniform
porosity of finite sets in nontrivial real normed spaces, and pushforward and surjective equivalence
under globally bi-Lipschitz maps (`BiLipschitzWith`). Carrying out uniform $M$-adic closed-cube
subdivision and separation combinatorics on $(\mathbb{R}^d, \|\cdot\|_\infty)$, we prove both
directions of the porosity--Assouad theorem and deduce exact global Assouad dimension evaluations,
porosity of proper linear subspaces, and concrete positive and negative witnesses on $\mathbb{R}^d$
and $\mathbb{R}$.

## Main declarations

- `Metric.IsUniformlyPorous`, `Metric.isUniformlyPorous_def`, `Metric.isUniformlyPorous_iff`,
  `Metric.isUniformlyPorous_iff_exists_pos`: uniform all-scale porosity predicate and its
  unclamped $\alpha > 0$ characterization.
- `Metric.IsUniformlyPorous.subset`, `Metric.isUniformlyPorous_closure_iff`,
  `Metric.isUniformlyPorous_empty`, `Metric.not_isUniformlyPorous_univ`,
  `Metric.IsUniformlyPorous.isPorous`: subset heredity, closure invariance, boundary cases, and
  implication to upper small-scale porosity.
- `Set.Finite.isUniformlyPorous`, `Metric.isUniformlyPorous_singleton`: uniform porosity of finite
  subsets and singletons in nontrivial real normed spaces.
- `BiLipschitzWith.isUniformlyPorous_image`, `BiLipschitzWith.isUniformlyPorous_image_iff`:
  pushforward of uniform porosity along bi-Lipschitz maps and equivalence under surjective
  bi-Lipschitz maps.
- `Metric.isUniformlyPorous_iff_assouadDim_lt_finrank`: Luukkainen--Fraser characterization
  `IsUniformlyPorous A ↔ assouadDim A < Module.finrank ℝ E` on nontrivial finite-dimensional real
  inner product spaces.
- `Metric.assouadDim_univ_finrank`, `Submodule.isUniformlyPorous_iff`,
  `Metric.isUniformlyPorous_iff_assouadDim_lt_euclideanSpace`,
  `Metric.assouadDim_univ_euclideanSpace`, `Metric.isUniformlyPorous_iff_assouadDim_lt_real`:
  global dimension $\dim_{\mathrm{A}}(E) = \dim_{\mathbb{R}}(E)$, proper-subspace characterization,
  and specializations to `EuclideanSpace ℝ (Fin d)` and `ℝ`.
- `Metric.isUniformlyPorous_singleton_real`, `Metric.isUniformlyPorous_zero_one_pair`,
  `Metric.not_isUniformlyPorous_Icc_zero_one`: concrete positive and negative witnesses on `ℝ`.

## References

* Amlan Banaji, Jonathan M. Fraser, *Assouad type dimensions of infinitely generated
  self-conformal sets*, arXiv:2207.11611 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace Metric

/-! ### Definition and Pseudometric Calculus -/

section BasicAPI

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset $A \subseteq X$ of a pseudometric space is *uniformly porous* if there exists a
porosity constant $\alpha \in (0, 1 / 2)$ such that for every $x \in A$ and every radius $r > 0$,
some open ball $B(y, \alpha r)$ centered at $y \in B(x, r)$ is disjoint from $A$. -/
def IsUniformlyPorous (A : Set X) : Prop :=
  ∃ α ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ x ∈ A, ∀ r > 0,
    ∃ y ∈ Metric.ball x r, Disjoint (Metric.ball y (α * r)) A

/-- Definitional unfolding of `Metric.IsUniformlyPorous`. -/
theorem isUniformlyPorous_def (A : Set X) :
    IsUniformlyPorous A =
      (∃ α ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ x ∈ A, ∀ r > 0,
        ∃ y ∈ Metric.ball x r, Disjoint (Metric.ball y (α * r)) A) :=
  rfl

/-- Unpacking characterization of `Metric.IsUniformlyPorous`. -/
@[simp, grind =]
theorem isUniformlyPorous_iff {A : Set X} :
    IsUniformlyPorous A ↔
      ∃ α ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ x ∈ A, ∀ r > 0,
        ∃ y ∈ Metric.ball x r, Disjoint (Metric.ball y (α * r)) A :=
  Iff.rfl

/-- Threshold-free characterization of `Metric.IsUniformlyPorous`: any positive parameter
$\alpha > 0$ can be clamped to $\min(\alpha, 1 / 4) \in (0, 1 / 2)$. -/
theorem isUniformlyPorous_iff_exists_pos {A : Set X} :
    IsUniformlyPorous A ↔
      ∃ α > 0, ∀ x ∈ A, ∀ r > 0, ∃ y ∈ ball x r, Disjoint (ball y (α * r)) A := by
  constructor
  · rintro ⟨α, ⟨hα0, _⟩, h⟩
    exact ⟨α, hα0, h⟩
  · rintro ⟨α, hα0, h⟩
    refine ⟨min α (1 / 4), ⟨lt_min hα0 (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num)⟩, fun x hx r hr ↦ ?_⟩
    obtain ⟨y, hy, hdisj⟩ := h x hx r hr
    exact ⟨y, hy, hdisj.mono_left
      (ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le))⟩

/-- Subset heredity of `Metric.IsUniformlyPorous`: any subset of a uniformly porous set is uniformly
porous. -/
theorem IsUniformlyPorous.subset {A B : Set X} (hB : IsUniformlyPorous B) (hAB : A ⊆ B) :
    IsUniformlyPorous A := by
  rcases hB with ⟨α, hα, h⟩
  exact ⟨α, hα, fun x hx r hr ↦
    let ⟨y, hy, hdisj⟩ := h x (hAB hx) r hr
    ⟨y, hy, hdisj.mono_right hAB⟩⟩

/-- Closure invariance of `Metric.IsUniformlyPorous`: $\overline{A}$ is uniformly porous if and only
if $A$ is uniformly porous. -/
theorem isUniformlyPorous_closure_iff {A : Set X} :
    IsUniformlyPorous (closure A) ↔ IsUniformlyPorous A := by
  refine ⟨fun h ↦ h.subset subset_closure, ?_⟩
  rintro ⟨α, ⟨hα0, hα1⟩, h⟩
  refine ⟨α / 2, ⟨half_pos hα0, by linarith⟩, fun x hx r hr ↦ ?_⟩
  obtain ⟨x₀, hx₀A, hdist⟩ := Metric.mem_closure_iff.mp hx (r / 2) (half_pos hr)
  obtain ⟨y, hy, hdisj⟩ := h x₀ hx₀A (r / 2) (half_pos hr)
  refine ⟨y, ?_, ?_⟩
  · rw [mem_ball] at hy ⊢
    linarith [dist_triangle_right y x x₀]
  · rw [Set.disjoint_left] at hdisj ⊢
    intro z hz hcl
    have hrad : α / 2 * r = α * (r / 2) := by ring
    rw [hrad] at hz
    rcases _root_.mem_closure_iff.mp hcl _ isOpen_ball hz with ⟨w, hw_ball, hwA⟩
    exact hdisj hw_ball hwA

/-- The empty subset of any pseudometric space is uniformly porous. -/
theorem isUniformlyPorous_empty : IsUniformlyPorous (∅ : Set X) :=
  ⟨1 / 4, ⟨by norm_num, by norm_num⟩, fun _ hx ↦ hx.elim⟩

/-- In a nonempty pseudometric space, the whole space `Set.univ` is not uniformly porous. -/
theorem not_isUniformlyPorous_univ [Nonempty X] : ¬ IsUniformlyPorous (univ : Set X) := by
  rintro ⟨α, ⟨hα0, _⟩, h⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y, -, hdisj⟩ := h x₀ (mem_univ x₀) 1 zero_lt_one
  exact Set.disjoint_left.mp hdisj (mem_ball_self (by positivity)) (mem_univ y)

/-- Every uniformly porous subset of a pseudometric space is porous in the upper small-scale sense
(`Metric.IsPorous`). -/
theorem IsUniformlyPorous.isPorous {A : Set X} (hA : IsUniformlyPorous A) : IsPorous A := by
  rcases (isUniformlyPorous_closure_iff.mpr hA) with ⟨α, ⟨hα0, hα1⟩, hcl⟩
  rw [isPorous_iff_porosity_pos, porosity_def]
  have hle : ENNReal.ofReal α ≤ ⨅ x ∈ closure A, porosityAt A x := by
    refine le_iInf₂ fun x hx ↦ ?_
    rw [porosityAt_eq_two_mul_limsup_real]
    have hneBot : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
    have hlim : ENNReal.ofReal (α / 2) ≤
        limsup (fun ε : ℝ ↦ porosityRadius A x (ENNReal.ofReal ε) / ENNReal.ofReal ε)
          (𝓝[>] 0) := by
      refine le_limsup_of_frequently_le (Eventually.frequently ?_)
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      obtain ⟨y, hy_ball, hdisj⟩ := hcl x hx (ε / 2) (half_pos hε)
      let rad : ℝ≥0 := ⟨α * (ε / 2), by positivity⟩
      have hex : ∃ u : X, ball u (rad : ℝ) ⊆ ball x ε \ A := by
        refine ⟨y, fun z hz ↦ ⟨?_, fun hzA ↦ Set.disjoint_left.mp hdisj hz (subset_closure hzA)⟩⟩
        rw [mem_ball] at hy_ball hz ⊢
        have hz' : dist z y < α * (ε / 2) := hz
        linarith [dist_triangle z y x, mul_lt_mul_of_pos_right hα1 (half_pos hε)]
      have hrad : (rad : ℝ≥0∞) ≤ porosityRadius A x (ENNReal.ofReal ε) := by
        rw [porosityRadius_ofReal_eq A x hε]
        exact le_iSup₂_of_le rad hex le_rfl
      have hquot : ENNReal.ofReal (α / 2) = (rad : ℝ≥0∞) / ENNReal.ofReal ε := by
        have hε_ne0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
        have h1 : (rad : ℝ≥0∞) = ENNReal.ofReal (α / 2) * ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          change α * (ε / 2) = α / 2 * ε
          ring
        rw [h1, ENNReal.mul_div_cancel_right hε_ne0 ENNReal.ofReal_ne_top]
      exact hquot.trans_le (ENNReal.div_le_div_right hrad _)
    calc
      ENNReal.ofReal α = 2 * ENNReal.ofReal (α / 2) := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
          mul_div_cancel₀ α two_ne_zero]
      _ ≤ 2 * limsup (fun ε : ℝ ↦ porosityRadius A x (ENNReal.ofReal ε) / ENNReal.ofReal ε)
            (𝓝[>] 0) := mul_le_mul_of_nonneg_left hlim zero_le
  exact (ENNReal.ofReal_pos.mpr hα0).trans_le hle

end BasicAPI

/-! ### Finite Sets in Normed Spaces and Bi-Lipschitz Invariance -/

section FiniteAndBiLipschitz

/-- In a nontrivial real normed space, every finite subset is uniformly porous. -/
theorem _root_.Set.Finite.isUniformlyPorous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {A : Set E} (hA : A.Finite) : IsUniformlyPorous A := by
  classical
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let v : E := ‖u‖⁻¹ • u
  have hv_norm : ‖v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_pos.ne']
  let N : ℕ := hA.toFinset.card
  let M : ℝ := (N : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  let α : ℝ := 1 / (4 * M)
  refine ⟨α, ⟨by positivity, ?_⟩, fun x _ r hr ↦ ?_⟩
  · have h1 : (1 : ℝ) ≤ M := by dsimp [M]; linarith
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
    linarith
  · let y : Fin (N + 1) → E := fun k ↦ x + (((2 * (k : ℝ) + 1) / (2 * M)) * r) • v
    have hy_ball : ∀ k : Fin (N + 1), y k ∈ ball x r := by
      intro k
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hv_norm, mul_one,
        Real.norm_eq_abs]
      have hk_lt : 2 * (k : ℝ) + 1 < 2 * M := by
        have hk : (k : ℕ) < N + 1 := k.isLt
        have hk' : (k : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast hk
        dsimp [M]
        linarith
      have hfrac_pos : 0 < ((2 * (k : ℝ) + 1) / (2 * M)) * r := by positivity
      rw [abs_of_pos hfrac_pos]
      have hfrac_lt : (2 * (k : ℝ) + 1) / (2 * M) < 1 := (div_lt_one (by positivity)).mpr hk_lt
      nlinarith
    by_contra! h_all
    have hex : ∀ k : Fin (N + 1), ∃ a, a ∈ ball (y k) (α * r) ∧ a ∈ A := by
      intro k
      exact Set.not_disjoint_iff.mp (h_all (y k) (hy_ball k))
    choose a ha_ball ha_mem using hex
    let f : Fin (N + 1) → hA.toFinset := fun k ↦ ⟨a k, hA.mem_toFinset.mpr (ha_mem k)⟩
    have hf_inj : Function.Injective f := by
      intro j k hjk
      have hajk : a j = a k := congrArg Subtype.val hjk
      by_contra hne
      have hjk_nat : (j : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hne
      have hdiff_ge : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
        rcases lt_or_gt_of_ne hjk_nat with hlt | hgt
        · have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
          rw [abs_of_nonpos (by linarith)]
          linarith
        · have hle : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
          rw [abs_of_nonneg (by linarith)]
          linarith
      have hdist_yk : r / M ≤ dist (y j) (y k) := by
        have hsub : y j - y k = ((((j : ℝ) - (k : ℝ)) / M) * r) • v := by
          dsimp [y]
          rw [add_sub_add_left_eq_sub, ← sub_smul]
          congr 1
          field_simp [hM_pos.ne']
          ring
        rw [dist_eq_norm, hsub, norm_smul, hv_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_div,
          abs_of_pos hM_pos, abs_of_pos hr]
        calc
          r / M = (1 / M) * r := by ring
          _ ≤ (|(j : ℝ) - (k : ℝ)| / M) * r :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdiff_ge hM_pos.le) hr.le
      have hj_lt : dist (a j) (y j) < α * r := mem_ball.mp (ha_ball j)
      have hk_lt : dist (a j) (y k) < α * r := hajk ▸ mem_ball.mp (ha_ball k)
      have htri : dist (y j) (y k) ≤ dist (a j) (y j) + dist (a j) (y k) :=
        dist_triangle_left (y j) (y k) (a j)
      have h2α : 2 * (α * r) = (r / M) / 2 := by
        dsimp [α]
        field_simp [hM_pos.ne']
        ring
      linarith [div_pos hr hM_pos]
    have hcard := Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard
    omega

/-- Every singleton in a nontrivial real normed space is uniformly porous. -/
theorem isUniformlyPorous_singleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (x : E) : IsUniformlyPorous ({x} : Set E) :=
  (finite_singleton x).isUniformlyPorous

/-- Pushforward of `Metric.IsUniformlyPorous` along any globally $(K_1, K_2)$-bi-Lipschitz map. -/
theorem _root_.BiLipschitzWith.isUniformlyPorous_image {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K₁ K₂ : ℝ≥0} {f : X → Y} (hf : BiLipschitzWith K₁ K₂ f) {A : Set X}
    (hA : IsUniformlyPorous A) : IsUniformlyPorous (f '' A) := by
  let L₁ : ℝ≥0 := max K₁ 1
  let L₂ : ℝ≥0 := max K₂ 1
  have hfL : BiLipschitzWith L₁ L₂ f := hf.mono (le_max_left K₁ 1) (le_max_left K₂ 1)
  have hL₁_pos : (0 : ℝ) < L₁ := zero_lt_one.trans_le (by exact_mod_cast le_max_right K₁ 1)
  have hL₂_pos : (0 : ℝ) < L₂ := zero_lt_one.trans_le (by exact_mod_cast le_max_right K₂ 1)
  obtain ⟨α, hα0, h⟩ := isUniformlyPorous_iff_exists_pos.mp hA
  refine isUniformlyPorous_iff_exists_pos.mpr ⟨α / (L₁ * L₂), by positivity, ?_⟩
  rintro _ ⟨x, hxA, rfl⟩ r' hr'
  obtain ⟨y, hy_ball, hdisj⟩ := h x hxA (r' / L₂) (div_pos hr' hL₂_pos)
  refine ⟨f y, ?_, ?_⟩
  · rw [mem_ball] at hy_ball ⊢
    exact (hfL.lipschitzWith.dist_le_mul y x).trans_lt <|
      (mul_lt_mul_of_pos_left hy_ball hL₂_pos).trans_eq (mul_div_cancel₀ r' hL₂_pos.ne')
  · rw [Set.disjoint_left] at hdisj ⊢
    rintro _ hz_ball ⟨z, hzA, rfl⟩
    refine hdisj ?_ hzA
    rw [mem_ball] at hz_ball ⊢
    have hanti := (antilipschitzWith_iff_le_mul_dist.mp hfL.antilipschitzWith) z y
    calc
      dist z y ≤ L₁ * dist (f z) (f y) := hanti
      _ < L₁ * (α / (L₁ * L₂) * r') := mul_lt_mul_of_pos_left hz_ball hL₁_pos
      _ = α * (r' / L₂) := by field_simp [hL₁_pos.ne', hL₂_pos.ne']

/-- Surjective bi-Lipschitz invariance of `Metric.IsUniformlyPorous`: if $f : X \to Y$ is
surjective and $(K_1, K_2)$-bi-Lipschitz, then $f(A)$ is uniformly porous in $Y$ if and only if $A$
is uniformly porous in $X$. -/
theorem _root_.BiLipschitzWith.isUniformlyPorous_image_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K₁ K₂ : ℝ≥0} {f : X → Y} (hf : BiLipschitzWith K₁ K₂ f)
    (hsurj : Function.Surjective f) {A : Set X} :
    IsUniformlyPorous (f '' A) ↔ IsUniformlyPorous A := by
  refine ⟨fun himg ↦ ?_, hf.isUniformlyPorous_image⟩
  let L₁ : ℝ≥0 := max K₁ 1
  let L₂ : ℝ≥0 := max K₂ 1
  have hfL : BiLipschitzWith L₁ L₂ f := hf.mono (le_max_left K₁ 1) (le_max_left K₂ 1)
  have hL₁_pos : (0 : ℝ) < L₁ := zero_lt_one.trans_le (by exact_mod_cast le_max_right K₁ 1)
  have hL₂_pos : (0 : ℝ) < L₂ := zero_lt_one.trans_le (by exact_mod_cast le_max_right K₂ 1)
  obtain ⟨α, hα0, h⟩ := isUniformlyPorous_iff_exists_pos.mp himg
  refine isUniformlyPorous_iff_exists_pos.mpr ⟨α / (L₁ * L₂), by positivity, fun x hxA r hr ↦ ?_⟩
  obtain ⟨y', hy'_ball, hdisj⟩ := h (f x) (mem_image_of_mem f hxA) (r / L₁) (div_pos hr hL₁_pos)
  obtain ⟨y, rfl⟩ := hsurj y'
  refine ⟨y, ?_, ?_⟩
  · rw [mem_ball] at hy'_ball ⊢
    exact ((antilipschitzWith_iff_le_mul_dist.mp hfL.antilipschitzWith) y x).trans_lt <|
      (mul_lt_mul_of_pos_left hy'_ball hL₁_pos).trans_eq (mul_div_cancel₀ r hL₁_pos.ne')
  · rw [Set.disjoint_left] at hdisj ⊢
    intro z hz_ball hzA
    refine hdisj ?_ (mem_image_of_mem f hzA)
    rw [mem_ball] at hz_ball ⊢
    calc
      dist (f z) (f y) ≤ L₂ * dist z y := hfL.lipschitzWith.dist_le_mul z y
      _ < L₂ * (α / (L₁ * L₂) * r) := mul_lt_mul_of_pos_left hz_ball hL₂_pos
      _ = α * (r / L₁) := by field_simp [hL₁_pos.ne', hL₂_pos.ne']

end FiniteAndBiLipschitz

/-! ### Uniform $M$-adic Subcube Combinatorics on `Fin d → ℝ` -/

section SupNormCubes

/-- Center of the $m$-th uniform $M$-adic closed subcube of $\overline{B}_\infty(c, R)$ in
`Fin d → ℝ`. -/
private noncomputable def subcubeCenter {d : ℕ} (M : ℕ) (c : Fin d → ℝ) (R : ℝ)
    (m : Fin d → Fin M) : Fin d → ℝ :=
  fun i ↦ c i - R + (2 * (m i : ℝ) + 1) * (R / M)

/-- Every closed ball $\overline{B}_\infty(c, R)$ ($R > 0$) in `Fin d → ℝ` is covered by the $M^d$
closed balls $\overline{B}_\infty(\mathrm{subcubeCenter}(M, c, R, m), R / M)$. -/
private lemma closedBall_subset_iUnion_subcubeCenter {d M : ℕ} (hM : 0 < M) (c : Fin d → ℝ)
    {R : ℝ} (hR : 0 < R) :
    closedBall c R ⊆ ⋃ m : Fin d → Fin M, closedBall (subcubeCenter M c R m) (R / M) := by
  intro z hz
  have hz_coord : ∀ i : Fin d, |z i - c i| ≤ R := by
    intro i
    simpa [Real.dist_eq] using (dist_pi_le_iff hR.le).mp (mem_closedBall.mp hz) i
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hstep_pos : 0 < 2 * (R / M) := by positivity
  let idx : Fin d → Fin M := fun i ↦
    ⟨min ⌊(z i - (c i - R)) / (2 * (R / M))⌋₊ (M - 1),
      lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hM zero_lt_one)⟩
  refine mem_iUnion.mpr ⟨idx, ?_⟩
  rw [mem_closedBall, dist_pi_le_iff (div_nonneg hR.le hM_pos.le)]
  intro i
  rw [Real.dist_eq]
  have hzi := abs_le.mp (hz_coord i)
  let q : ℝ := (z i - (c i - R)) / (2 * (R / M))
  have hq_nonneg : 0 ≤ q := div_nonneg (by linarith) hstep_pos.le
  rcases le_total ⌊q⌋₊ (M - 1) with hle | hge
  · have hidx_nat : (idx i : ℕ) = ⌊q⌋₊ := min_eq_left hle
    have hidx_eq : ((idx i : ℕ) : ℝ) = (⌊q⌋₊ : ℝ) := congrArg Nat.cast hidx_nat
    have hfl_le : ((idx i : ℕ) : ℝ) ≤ q := hidx_eq.trans_le (Nat.floor_le hq_nonneg)
    have hlt_fl : q < ((idx i : ℕ) : ℝ) + 1 := by
      rw [hidx_eq]
      exact Nat.lt_floor_add_one q
    have hlow := (le_div_iff₀ hstep_pos).mp hfl_le
    have hhigh := (div_lt_iff₀ hstep_pos).mp hlt_fl
    dsimp [subcubeCenter]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hidx_nat : (idx i : ℕ) = M - 1 := min_eq_right hge
    have hM1_cast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub hM, Nat.cast_one]
    have hidx_eq : ((idx i : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [hidx_nat, hM1_cast]
    have hfl_ge : ((M - 1) : ℝ) ≤ q := by
      have h1 : ((M - 1 : ℕ) : ℝ) ≤ (⌊q⌋₊ : ℝ) := by exact_mod_cast hge
      linarith [hM1_cast, Nat.floor_le hq_nonneg]
    have hlow := (le_div_iff₀ hstep_pos).mp hfl_ge
    have hMR : (M : ℝ) * (R / M) = R := mul_div_cancel₀ R hM_pos.ne'
    dsimp [subcubeCenter]
    rw [hidx_eq]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Distance bound from `subcubeCenter M c R m` to the parent center `c`. -/
private lemma dist_subcubeCenter_le {d M : ℕ} (hM : 0 < M) (c : Fin d → ℝ) {R : ℝ} (hR : 0 < R)
    (m : Fin d → Fin M) :
    dist (subcubeCenter M c R m) c ≤ R - R / M := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hRM_pos : 0 < R / M := div_pos hR hM_pos
  have hMR : (M : ℝ) * (R / M) = R := mul_div_cancel₀ R hM_pos.ne'
  have hdiff_nonneg : 0 ≤ R - R / M := by
    have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    nlinarith
  rw [dist_pi_le_iff hdiff_nonneg]
  intro i
  rw [Real.dist_eq]
  have hm_nonneg : (0 : ℝ) ≤ (m i : ℝ) := Nat.cast_nonneg _
  have hm_le : (m i : ℝ) ≤ (M : ℝ) - 1 := by
    have hlt : (m i : ℕ) + 1 ≤ M := (m i).isLt
    have hlt' : (m i : ℝ) + 1 ≤ M := by exact_mod_cast hlt
    linarith
  dsimp [subcubeCenter]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Every $M$-adic subcube center lies strictly inside `ball c R`, and its $(R / (2 M))$-ball lies
inside `closedBall c R`. -/
private lemma subcubeCenter_mem_ball_and_subset {d M : ℕ} (hM : 0 < M) (c : Fin d → ℝ) {R : ℝ}
    (hR : 0 < R) (m : Fin d → Fin M) :
    subcubeCenter M c R m ∈ ball c R ∧
      ball (subcubeCenter M c R m) (R / (2 * M)) ⊆ closedBall c R := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hRM_pos : 0 < R / M := div_pos hR hM_pos
  have hd := dist_subcubeCenter_le hM c hR m
  refine ⟨mem_ball.mpr (by linarith), fun z hz ↦ mem_closedBall.mpr ?_⟩
  have hz' : dist z (subcubeCenter M c R m) < R / (2 * M) := mem_ball.mp hz
  have hhalf : R / (2 * (M : ℝ)) = (R / M) / 2 := by ring
  linarith [dist_triangle z (subcubeCenter M c R m) c]

/-- Distinct $M$-adic subcube centers are at $L^\infty$-distance at least $2 R / M$. -/
private lemma two_mul_div_le_dist_subcubeCenter {d M : ℕ} (hM : 0 < M) (c : Fin d → ℝ) {R : ℝ}
    (hR : 0 < R) {m m' : Fin d → Fin M} (hne : m ≠ m') :
    2 * (R / M) ≤ dist (subcubeCenter M c R m) (subcubeCenter M c R m') := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hi_nat : (m i : ℕ) ≠ (m' i : ℕ) := Fin.val_ne_of_ne hi
  have hdiff_ge : (1 : ℝ) ≤ |(m i : ℝ) - (m' i : ℝ)| := by
    rcases lt_or_gt_of_ne hi_nat with hlt | hgt
    · have hle : (m i : ℝ) + 1 ≤ (m' i : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hle : (m' i : ℝ) + 1 ≤ (m i : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hRM_pos : 0 < R / (M : ℝ) := div_pos hR (Nat.cast_pos.mpr hM)
  have hcoord : 2 * (R / M) ≤ dist (subcubeCenter M c R m i) (subcubeCenter M c R m' i) := by
    rw [Real.dist_eq]
    have hsub : subcubeCenter M c R m i - subcubeCenter M c R m' i =
        2 * ((m i : ℝ) - (m' i : ℝ)) * (R / M) := by
      dsimp [subcubeCenter]
      ring
    rw [hsub, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hRM_pos]
    nlinarith
  exact hcoord.trans (dist_le_pi_dist (subcubeCenter M c R m) (subcubeCenter M c R m') i)

/-- For $M = 2 N$ with $N \ge 2$, the central subcube $m_0 = (N, \dots, N)$ lies inside
`closedBall c (R / 2)`. -/
private lemma closedBall_central_subcubeCenter_subset {d N : ℕ} (hN : 2 ≤ N) (c : Fin d → ℝ)
    {R : ℝ} (hR : 0 < R) :
    closedBall (subcubeCenter (2 * N) c R (fun _ ↦ ⟨N, by omega⟩)) (R / (2 * N : ℕ)) ⊆
      closedBall c (R / 2) := by
  intro z hz
  let m₀ : Fin d → Fin (2 * N) := fun _ ↦ ⟨N, by omega⟩
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast ( zero_lt_two.trans_le hN )
  have hdist_m₀ : dist (subcubeCenter (2 * N) c R m₀) c ≤ R / (2 * N : ℕ) := by
    rw [dist_pi_le_iff (by positivity)]
    intro i
    rw [Real.dist_eq]
    have heq : subcubeCenter (2 * N) c R m₀ i - c i = R / (2 * N : ℕ) := by
      dsimp [subcubeCenter, m₀]
      push_cast
      field_simp [hN_pos.ne']
      ring
    rw [heq, abs_of_pos (by positivity)]
  rw [mem_closedBall] at hz ⊢
  have htri : dist z c ≤ R / (N : ℝ) := by
    have hsum : R / (2 * N : ℕ) + R / (2 * N : ℕ) = R / (N : ℝ) := by
      push_cast
      field_simp [hN_pos.ne']
      ring
    linarith [dist_triangle z (subcubeCenter (2 * N) c R m₀) c]
  exact htri.trans (div_le_div_of_nonneg_left hR.le zero_lt_two (by exact_mod_cast hN))

/-- Single-step porosity subcube elimination: if $A \subseteq \mathbb{R}^d_\infty$ is uniformly
porous with parameter $\alpha \in (0, 1 / 2)$, then for $N = \max(\lfloor 2 / \alpha \rfloor_+ + 1,
2)$ and $M = 2 N$, every $A \cap \overline{B}_\infty(c, R)$ ($R > 0$) is covered by at most
$M^d - 1$ closed balls of radius $R / M$. -/
private lemma exists_finset_cover_porosity_step {d : ℕ} {A : Set (Fin d → ℝ)} {α : ℝ}
    (hα0 : 0 < α) (hpor : ∀ x ∈ A, ∀ r > 0, ∃ y ∈ ball x r, Disjoint (ball y (α * r)) A) :
    let N : ℕ := max (⌊2 / α⌋₊ + 1) 2
    let M : ℕ := 2 * N
    ∀ (c : Fin d → ℝ) {R : ℝ}, 0 < R →
      ∃ s : Finset (Fin d → ℝ), s.card ≤ M ^ d - 1 ∧
        A ∩ closedBall c R ⊆ ⋃ w ∈ s, closedBall w (R / M) := by
  classical
  intro N M c R hR
  have hN_ge2 : 2 ≤ N := le_max_right _ 2
  have hM_pos : 0 < M := by omega
  have h2M_lt : 2 / (M : ℝ) < α / 2 := by
    have hgt : 2 / α < (N : ℝ) :=
      (Nat.lt_floor_add_one (2 / α)).trans_le (by exact_mod_cast le_max_left _ 2)
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (zero_lt_two.trans_le hN_ge2)
    have hM_eq : (M : ℝ) = 2 * (N : ℝ) := by dsimp [M]; push_cast; ring
    rw [hM_eq, div_lt_div_iff₀ (by positivity) zero_lt_two]
    have hmul := (div_lt_iff₀ hα0).mp hgt
    linarith
  have hex_disj : ∃ m_bad : Fin d → Fin M,
      Disjoint (closedBall (subcubeCenter M c R m_bad) (R / M)) A := by
    let m₀ : Fin d → Fin M := fun _ ↦ ⟨N, by omega⟩
    by_cases h0 : Disjoint (closedBall (subcubeCenter M c R m₀) (R / M)) A
    · exact ⟨m₀, h0⟩
    · obtain ⟨x, hx_sub, hxA⟩ := Set.not_disjoint_iff.mp h0
      have hx_half : x ∈ closedBall c (R / 2) :=
        closedBall_central_subcubeCenter_subset hN_ge2 c hR hx_sub
      obtain ⟨y, hy_ball, hy_disj⟩ := hpor x hxA (R / 2) (half_pos hR)
      have hy_cb : y ∈ closedBall c R := by
        rw [mem_closedBall] at hx_half ⊢
        rw [mem_ball] at hy_ball
        linarith [dist_triangle y x c]
      rcases mem_iUnion.mp (closedBall_subset_iUnion_subcubeCenter hM_pos c hR hy_cb) with
        ⟨m_bad, hm_bad⟩
      refine ⟨m_bad, hy_disj.mono_left fun z hz ↦ ?_⟩
      rw [mem_closedBall] at hm_bad hz
      rw [mem_ball]
      have htri : dist z y ≤ 2 * (R / M) := by
        linarith [dist_triangle_right z y (subcubeCenter M c R m_bad)]
      have hrad_lt : 2 * (R / M) < α * (R / 2) := by
        have h1 : 2 * (R / (M : ℝ)) = (2 / (M : ℝ)) * R := by ring
        have h2 : α * (R / 2) = (α / 2) * R := by ring
        rw [h1, h2]
        exact mul_lt_mul_of_pos_right h2M_lt hR
      exact htri.trans_lt hrad_lt
  obtain ⟨m_bad, hm_bad⟩ := hex_disj
  let idxSet : Finset (Fin d → Fin M) := Finset.univ.erase m_bad
  refine ⟨idxSet.image (subcubeCenter M c R), ?_, ?_⟩
  · calc
      (idxSet.image (subcubeCenter M c R)).card ≤ idxSet.card := Finset.card_image_le
      _ = M ^ d - 1 := by simp [idxSet, Finset.card_erase_of_mem (Finset.mem_univ m_bad)]
  · rintro z ⟨hzA, hzR⟩
    rcases mem_iUnion.mp (closedBall_subset_iUnion_subcubeCenter hM_pos c hR hzR) with ⟨m, hm⟩
    have hm_ne : m ≠ m_bad := by
      rintro rfl
      exact Set.disjoint_left.mp hm_bad hm hzA
    exact mem_iUnion₂.mpr ⟨subcubeCenter M c R m,
      Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hm_ne, Finset.mem_univ m⟩), hm⟩

/-- Multi-scale $k$-step iteration of single-step subset covering. -/
private lemma exists_finset_cover_porosity_pow {d M K : ℕ} (hM : 0 < M) {A : Set (Fin d → ℝ)}
    (hstep : ∀ (c : Fin d → ℝ) {R : ℝ}, 0 < R →
      ∃ s : Finset (Fin d → ℝ), s.card ≤ K ∧
        A ∩ closedBall c R ⊆ ⋃ w ∈ s, closedBall w (R / M))
    (k : ℕ) (c : Fin d → ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ s : Finset (Fin d → ℝ), s.card ≤ K ^ k ∧
      A ∩ closedBall c R ⊆ ⋃ w ∈ s, closedBall w (R / (M : ℝ) ^ k) := by
  induction k with
  | zero =>
    exact ⟨{c}, by simp, fun z hz ↦ by simpa using hz.2⟩
  | succ k ih =>
    classical
    obtain ⟨s, hs_card, hs_cov⟩ := ih
    have hRk : 0 < R / (M : ℝ) ^ k := by
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      positivity
    choose t ht_card ht_cov using fun w : Fin d → ℝ ↦ hstep w hRk
    refine ⟨s.biUnion t, ?_, ?_⟩
    · calc
        (s.biUnion t).card ≤ ∑ w ∈ s, (t w).card := Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ s, K := Finset.sum_le_sum fun w _ ↦ ht_card w
        _ = s.card * K := by simp
        _ ≤ K ^ k * K := Nat.mul_le_mul_right K hs_card
        _ = K ^ (k + 1) := (pow_succ K k).symm
    · rintro z ⟨hzA, hzR⟩
      rcases mem_iUnion₂.mp (hs_cov ⟨hzA, hzR⟩) with ⟨w, hw_mem, hz_w⟩
      rcases mem_iUnion₂.mp (ht_cov w ⟨hzA, hz_w⟩) with ⟨u, hu_mem, hz_u⟩
      rw [div_div, ← pow_succ] at hz_u
      exact mem_iUnion₂.mpr ⟨u, Finset.mem_biUnion.mpr ⟨w, hw_mem, hu_mem⟩, hz_u⟩

/-- Forward Luukkainen--Fraser bound on `Fin d → ℝ`: if $d \ge 1$ and $A$ is uniformly porous in
`Fin d → ℝ`, then `assouadDim A < d`. -/
private lemma assouadDim_lt_of_isUniformlyPorous_pi {d : ℕ} (hd : 0 < d) {A : Set (Fin d → ℝ)}
    (hA : IsUniformlyPorous A) :
    assouadDim A < d := by
  rcases hA with ⟨α, ⟨hα0, _⟩, hpor⟩
  let N : ℕ := max (⌊2 / α⌋₊ + 1) 2
  let M : ℕ := 2 * N
  let K : ℕ := M ^ d - 1
  have hstep := exists_finset_cover_porosity_step hα0 hpor
  have hN_ge2 : 2 ≤ N := le_max_right _ 2
  have hM_ge4 : 4 ≤ M := by omega
  have hM_gt1 : 1 < M := by omega
  have hMd_ge4 : 4 ≤ M ^ d := by
    calc
      4 = 4 ^ 1 := rfl
      _ ≤ 4 ^ d := Nat.pow_le_pow_right (by omega) hd
      _ ≤ M ^ d := Nat.pow_le_pow_left hM_ge4 d
  have hK_ge3 : 3 ≤ K := by dsimp [K]; omega
  have hK_lt_Md : K < M ^ d := by dsimp [K]; omega
  have hM_real_gt1 : (1 : ℝ) < M := by exact_mod_cast hM_gt1
  have hK_real_ge1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hK_real_pos : (0 : ℝ) < K := zero_lt_one.trans_le hK_real_ge1
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM_real_gt1
  let s : ℝ≥0 := Real.toNNReal (Real.log K / Real.log M)
  have hs_coe : (s : ℝ) = Real.log K / Real.log M :=
    Real.coe_toNNReal _ (div_nonneg (Real.log_nonneg hK_real_ge1) hlogM_pos.le)
  have hs_lt_d : (s : ℝ≥0∞) < d := by
    rw [← ENNReal.coe_natCast, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_natCast, hs_coe,
      div_lt_iff₀ hlogM_pos]
    have hK_lt_real : (K : ℝ) < (M : ℝ) ^ d := by exact_mod_cast hK_lt_Md
    simpa [Real.log_pow] using Real.log_lt_log hK_real_pos hK_lt_real
  have hM_rpow_s : (M : ℝ≥0) ^ (s : ℝ) = (K : ℝ≥0) := by
    ext
    rw [NNReal.coe_rpow, NNReal.coe_natCast, NNReal.coe_natCast, hs_coe,
      Real.rpow_def_of_pos (zero_lt_one.trans hM_real_gt1),
      mul_div_cancel₀ _ hlogM_pos.ne', Real.exp_log hK_real_pos]
  have hAss : IsAssouadHomogeneous K s A := by
    intro x _ r R hr hrR
    let q : ℝ≥0 := R / r
    have hq1 : (1 : ℝ≥0) ≤ q := (one_le_div hr).mpr hrR
    let n : ℕ := ⌊(q : ℝ)⌋₊
    have hn_ne : n ≠ 0 := (Nat.floor_pos.mpr (by exact_mod_cast hq1)).ne'
    let ℓ : ℕ := Nat.log M n
    let k : ℕ := ℓ + 1
    have hMℓ_le_n : M ^ ℓ ≤ n := Nat.pow_log_le_self M hn_ne
    have hn_lt_Mk : n < M ^ k := Nat.lt_pow_succ_log_self hM_gt1 n
    have hq_lt_Mk : (q : ℝ) < (M : ℝ) ^ k :=
      (Nat.lt_floor_add_one (q : ℝ)).trans_le (by exact_mod_cast hn_lt_Mk)
    have hrad_le : R / (M : ℝ≥0) ^ k ≤ r := by
      rw [← NNReal.coe_le_coe]
      push_cast
      have hMk_pos : (0 : ℝ) < (M : ℝ) ^ k := by positivity
      have hr_pos : (0 : ℝ) < r := hr
      rw [div_le_iff₀ hMk_pos]
      have hRr : (R : ℝ) / r < (M : ℝ) ^ k := by simpa [q] using hq_lt_Mk
      linarith [(div_lt_iff₀ hr_pos).mp hRr]
    obtain ⟨S, hS_card, hS_cov⟩ :=
      exists_finset_cover_porosity_pow (by omega : 0 < M) hstep k x
        (NNReal.coe_pos.mpr (hr.trans_le hrR))
    have hIsCov : IsCover (R / (M : ℝ≥0) ^ k) (A ∩ closedBall x R) (S : Set (Fin d → ℝ)) := by
      rw [isCover_iff_subset_iUnion_closedBall]
      simpa [NNReal.coe_div, NNReal.coe_pow] using hS_cov
    have hcov : externalCoveringNumber r (A ∩ closedBall x R) ≤ (K : ℕ∞) ^ k := calc
      externalCoveringNumber r (A ∩ closedBall x R)
        ≤ externalCoveringNumber (R / (M : ℝ≥0) ^ k) (A ∩ closedBall x R) :=
          externalCoveringNumber_anti hrad_le
      _ ≤ (S : Set (Fin d → ℝ)).encard := hIsCov.externalCoveringNumber_le_encard
      _ = S.card := Set.encard_coe_eq_coe_finsetCard S
      _ ≤ (K : ℕ∞) ^ k := by exact_mod_cast hS_card
    have hMℓ_le_q : (M : ℝ≥0) ^ ℓ ≤ q := by
      rw [← NNReal.coe_le_coe]
      calc
        (((M : ℝ≥0) ^ ℓ : ℝ≥0) : ℝ) = ((M ^ ℓ : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (n : ℝ) := by exact_mod_cast hMℓ_le_n
        _ ≤ (q : ℝ) := Nat.floor_le q.coe_nonneg
    have hKk_le : (K : ℝ≥0) ^ k ≤ (K : ℝ≥0) * q ^ (s : ℝ) := calc
      (K : ℝ≥0) ^ k = (K : ℝ≥0) * (K : ℝ≥0) ^ ℓ := by rw [pow_succ']
      _ = (K : ℝ≥0) * ((M : ℝ≥0) ^ (s : ℝ)) ^ ℓ := by rw [hM_rpow_s]
      _ = (K : ℝ≥0) * ((M : ℝ≥0) ^ ℓ) ^ (s : ℝ) := by
        rw [← NNReal.rpow_mul_natCast, mul_comm (s : ℝ), NNReal.rpow_natCast_mul]
      _ ≤ (K : ℝ≥0) * q ^ (s : ℝ) :=
        mul_le_mul_of_nonneg_left (NNReal.rpow_le_rpow hMℓ_le_q s.coe_nonneg) zero_le
    calc
      (externalCoveringNumber r (A ∩ closedBall x R) : ℝ≥0∞)
        ≤ (((K : ℕ∞) ^ k : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_mono hcov
      _ = ↑((K : ℝ≥0) ^ k) := by simp
      _ ≤ ↑((K : ℝ≥0) * (R / r) ^ (s : ℝ)) := ENNReal.coe_le_coe.mpr hKk_le
  exact (assouadDim_le_of_isAssouadHomogeneous hAss).trans_lt hs_lt_d

/-- Converse Luukkainen--Fraser bound on `Fin d → ℝ`: if `assouadDim A < d`, then $A$ is uniformly
porous in `Fin d → ℝ`. -/
private lemma isUniformlyPorous_of_assouadDim_lt_pi {d : ℕ} {A : Set (Fin d → ℝ)}
    (hlt : assouadDim A < d) :
    IsUniformlyPorous A := by
  classical
  obtain ⟨s, hs_lt, C, hC⟩ := exists_isAssouadHomogeneous_of_assouadDim_lt hlt
  have hs_real_lt : (s : ℝ) < d := by
    rw [← ENNReal.coe_natCast, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_natCast] at hs_lt
    exact hs_lt
  let δ : ℝ := (d : ℝ) - (s : ℝ)
  have hδ_pos : 0 < δ := sub_pos.mpr hs_real_lt
  let B : ℝ := max ((C : ℝ) * (2 : ℝ) ^ (s : ℝ) + 1) 2
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_two (le_max_right _ 2)
  let M : ℕ := max (⌊B ^ δ⁻¹⌋₊ + 1) 2
  have hM_ge2 : 2 ≤ M := le_max_right _ 2
  have hM_pos : 0 < M := by omega
  have hM_real_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hCM_lt_Md : (C : ℝ) * (2 * (M : ℝ)) ^ (s : ℝ) < (M : ℝ) ^ d := by
    have hB_lt_Mδ : B < (M : ℝ) ^ δ := by
      have hbase_lt : B ^ δ⁻¹ < (M : ℝ) :=
        (Nat.lt_floor_add_one (B ^ δ⁻¹)).trans_le (by exact_mod_cast le_max_left _ 2)
      have hrpow := Real.rpow_lt_rpow (Real.rpow_nonneg hB_pos.le _) hbase_lt hδ_pos
      rwa [← Real.rpow_mul hB_pos.le, inv_mul_cancel₀ hδ_pos.ne', Real.rpow_one] at hrpow
    have hC2_lt_B : (C : ℝ) * (2 : ℝ) ^ (s : ℝ) < B := by
      have hle : (C : ℝ) * (2 : ℝ) ^ (s : ℝ) + 1 ≤ B := le_max_left _ 2
      linarith
    have hmul := mul_lt_mul_of_pos_right (hC2_lt_B.trans hB_lt_Mδ)
      (Real.rpow_pos_of_pos hM_real_pos (s : ℝ))
    calc
      (C : ℝ) * (2 * (M : ℝ)) ^ (s : ℝ)
        = ((C : ℝ) * (2 : ℝ) ^ (s : ℝ)) * (M : ℝ) ^ (s : ℝ) := by
          rw [Real.mul_rpow zero_le_two hM_real_pos.le, mul_assoc]
      _ < (M : ℝ) ^ δ * (M : ℝ) ^ (s : ℝ) := hmul
      _ = (M : ℝ) ^ (d : ℝ) := by
          rw [← Real.rpow_add hM_real_pos]
          dsimp [δ]
          rw [sub_add_cancel]
      _ = (M : ℝ) ^ d := Real.rpow_natCast (M : ℝ) d
  let α : ℝ := 1 / (2 * (M : ℝ))
  refine ⟨α, ⟨by positivity, ?_⟩, fun x hxA r hr ↦ ?_⟩
  · have h2_le_M : (2 : ℝ) ≤ M := by exact_mod_cast hM_ge2
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
    linarith
  · by_contra! h_all
    have hex : ∀ m : Fin d → Fin M, ∃ z, z ∈ ball (subcubeCenter M x r m) (α * r) ∧ z ∈ A := by
      intro m
      exact Set.not_disjoint_iff.mp
        (h_all (subcubeCenter M x r m) (subcubeCenter_mem_ball_and_subset hM_pos x hr m).1)
    choose z hz_ball hzA using hex
    have hαr_eq : α * r = r / (2 * (M : ℝ)) := by dsimp [α]; ring
    have hz_mem : ∀ m : Fin d → Fin M, z m ∈ A ∩ closedBall x r := fun m ↦
      ⟨hzA m,
        (subcubeCenter_mem_ball_and_subset hM_pos x hr m).2 (by simpa [hαr_eq] using hz_ball m)⟩
    let R_nn : ℝ≥0 := ⟨r, hr.le⟩
    let ρ_nn : ℝ≥0 := R_nn / (2 * M)
    have hρ_pos : 0 < ρ_nn := div_pos (by exact_mod_cast hr) (by positivity)
    have hρ_le_R : ρ_nn ≤ R_nn :=
      div_le_self zero_le (by exact_mod_cast (by omega : 1 ≤ 2 * M))
    have hMd_le_cov : ((M ^ d : ℕ) : ℕ∞) ≤
        externalCoveringNumber ρ_nn (A ∩ closedBall x (R_nn : ℝ)) := by
      refine le_iInf₂ fun D hD ↦ ?_
      rw [isCover_iff_subset_iUnion_closedBall] at hD
      have hmemD : ∀ m : Fin d → Fin M, ∃ w, w ∈ D ∧ z m ∈ closedBall w (ρ_nn : ℝ) := fun m ↦ by
        rcases mem_iUnion₂.mp (hD (hz_mem m)) with ⟨w, hwD, hwz⟩
        exact ⟨w, hwD, hwz⟩
      choose w hwD hwz using hmemD
      have hw_inj : Function.Injective w := by
        intro m m' hww'
        by_contra hne
        have hsep := two_mul_div_le_dist_subcubeCenter hM_pos x hr hne
        have hm_ball : dist (z m) (subcubeCenter M x r m) < r / (2 * M) := by
          simpa [hαr_eq] using mem_ball.mp (hz_ball m)
        have hm'_ball : dist (z m') (subcubeCenter M x r m') < r / (2 * M) := by
          simpa [hαr_eq] using mem_ball.mp (hz_ball m')
        have hρ_coe : (ρ_nn : ℝ) = r / (2 * (M : ℝ)) := rfl
        have hzm_w : dist (z m) (w m) ≤ r / (2 * M) := by
          have h := mem_closedBall.mp (hwz m)
          rwa [hρ_coe] at h
        have hzm'_w : dist (z m') (w m) ≤ r / (2 * M) := by
          have h := mem_closedBall.mp (hwz m')
          rwa [← hww', hρ_coe] at h
        have hzz' : dist (z m) (z m') ≤ r / M := by
          have hsum : r / (2 * (M : ℝ)) + r / (2 * (M : ℝ)) = r / (M : ℝ) := by ring
          linarith [dist_triangle_right (z m) (z m') (w m)]
        have htri1 := dist_triangle (subcubeCenter M x r m) (z m) (subcubeCenter M x r m')
        have htri2 := dist_triangle (z m) (z m') (subcubeCenter M x r m')
        have hcm : dist (subcubeCenter M x r m) (z m) = dist (z m) (subcubeCenter M x r m) :=
          dist_comm _ _
        have hhalf_sum : r / (2 * (M : ℝ)) + r / (M : ℝ) + r / (2 * (M : ℝ)) =
            2 * (r / (M : ℝ)) := by ring
        linarith
      have hcard_univ : ((M ^ d : ℕ) : ℕ∞) = (univ : Set (Fin d → Fin M)).encard := by
        simp
      rw [hcard_univ, ← (hw_inj.injOn).encard_image, image_univ]
      exact encard_le_encard (range_subset_iff.mpr hwD)
    have hAss_bound := hC hxA hρ_pos hρ_le_R
    have hratio : R_nn / ρ_nn = (2 * M : ℝ≥0) := by
      dsimp [ρ_nn]
      ext
      have hr_ne : (R_nn : ℝ) ≠ 0 := hr.ne'
      have hM_ne : (M : ℝ) ≠ 0 := hM_real_pos.ne'
      push_cast
      field_simp [hr_ne, hM_ne]
    rw [hratio] at hAss_bound
    have hcomb : (((M ^ d : ℕ) : ℝ≥0) : ℝ≥0∞) ≤ ↑(C * (2 * (M : ℝ≥0)) ^ (s : ℝ)) := by
      have hcast : (((M ^ d : ℕ) : ℕ∞) : ℝ≥0∞) = (((M ^ d : ℕ) : ℝ≥0) : ℝ≥0∞) := by simp
      exact (hcast ▸ ENat.toENNReal_mono hMd_le_cov).trans hAss_bound
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hcomb
    push_cast at hcomb
    linarith

/-- Global metric doubling bound `IsDoublingWith (2 ^ d) (Fin d → ℝ)`. -/
private lemma isDoublingWith_two_pow_pi (d : ℕ) : IsDoublingWith (2 ^ d) (Fin d → ℝ) := by
  classical
  intro c r hr
  refine ⟨Finset.univ.image (subcubeCenter 2 c r), ?_, ?_⟩
  · exact Finset.card_image_le.trans_eq (by simp)
  · intro z hz
    rcases mem_iUnion.mp (closedBall_subset_iUnion_subcubeCenter zero_lt_two c hr hz) with ⟨m, hm⟩
    exact mem_iUnion₂.mpr ⟨subcubeCenter 2 c r m, Finset.mem_image_of_mem _ (Finset.mem_univ m),
      by simpa using hm⟩

/-- Upper Assouad dimension bound `assouadDim (univ : Set (Fin d → ℝ)) ≤ d`. -/
private lemma assouadDim_univ_pi_le (d : ℕ) :
    assouadDim (univ : Set (Fin d → ℝ)) ≤ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsub : (univ : Set (Fin 0 → ℝ)).Finite := Set.toFinite _
    simp [hsub.assouadDim_eq_zero]
  · have hAss := (isDoublingWith_two_pow_pi d).isAssouadHomogeneous_univ
    dsimp only at hAss
    have h2d_ge2 : 2 ≤ 2 ^ d := by
      simpa using Nat.pow_le_pow_right zero_lt_two hd
    rw [max_eq_left h2d_ge2] at hAss
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hexp : Real.toNNReal (Real.log ((2 ^ d : ℕ) : ℝ) / Real.log 2) = (d : ℝ≥0) := by
      ext
      push_cast
      have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ one_le_two
      rw [Real.coe_toNNReal _ (div_nonneg (Real.log_nonneg h1_le) (Real.log_nonneg one_le_two)),
        Real.log_pow, mul_div_cancel_right₀ _ hlog2]
    rw [hexp] at hAss
    simpa only [ENNReal.coe_natCast] using assouadDim_le_of_isAssouadHomogeneous hAss

/-- Bi-Lipschitz property of `WithLp.equiv 2 (Fin d → ℝ) : EuclideanSpace ℝ (Fin d) ≃ (Fin d → ℝ)`.
-/
private lemma biLipschitzWith_equiv_euclideanSpace_pi (d : ℕ) :
    ∃ L : ℝ≥0, BiLipschitzWith L 1 (WithLp.equiv 2 (Fin d → ℝ)) := by
  let L : ℝ≥0 := (Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal
  have hlip_ofLp : LipschitzWith 1 (WithLp.equiv 2 (Fin d → ℝ)) :=
    PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d ↦ ℝ)
  have hlip_toLp : LipschitzWith L (WithLp.equiv 2 (Fin d → ℝ)).symm :=
    PiLp.lipschitzWith_toLp 2 (fun _ : Fin d ↦ ℝ)
  exact ⟨L, hlip_toLp.to_rightInverse (WithLp.equiv 2 (Fin d → ℝ)).leftInverse_symm, hlip_ofLp⟩

end SupNormCubes

/-! ### Luukkainen--Fraser Theorem and Finite-Dimensional Specializations -/

section LuukkainenFraser

/-- **Luukkainen--Fraser porosity--Assouad characterization**: on any nontrivial finite-dimensional
real inner product space $E$, a subset $A \subseteq E$ is uniformly porous in $E$ if and only if
its Assouad dimension is strictly smaller than $\dim_{\mathbb{R}}(E)$. -/
theorem isUniformlyPorous_iff_assouadDim_lt_finrank {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] (A : Set E) :
    IsUniformlyPorous A ↔ assouadDim A < Module.finrank ℝ E := by
  let d : ℕ := Module.finrank ℝ E
  have hd : 0 < d := Module.finrank_pos
  let e₁ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
  let e₂ : EuclideanSpace ℝ (Fin d) ≃ (Fin d → ℝ) := WithLp.equiv 2 (Fin d → ℝ)
  obtain ⟨L, he₂_bi⟩ := biLipschitzWith_equiv_euclideanSpace_pi d
  have he₁_bi : BiLipschitzWith 1 1 e₁ := e₁.isometry.biLipschitzWith
  have hpor₁ : IsUniformlyPorous (e₁ '' A) ↔ IsUniformlyPorous A :=
    he₁_bi.isUniformlyPorous_image_iff e₁.surjective
  have hpor₂ : IsUniformlyPorous (e₂ '' (e₁ '' A)) ↔ IsUniformlyPorous (e₁ '' A) :=
    he₂_bi.isUniformlyPorous_image_iff e₂.surjective
  have hdim₁ : assouadDim (e₁ '' A) = assouadDim A :=
    e₁.isometry.biLipschitzOnWith.assouadDim_image
  have hdim₂ : assouadDim (e₂ '' (e₁ '' A)) = assouadDim (e₁ '' A) :=
    he₂_bi.biLipschitzOnWith.assouadDim_image
  rw [← hpor₁, ← hpor₂, ← hdim₁, ← hdim₂]
  exact ⟨assouadDim_lt_of_isUniformlyPorous_pi hd, isUniformlyPorous_of_assouadDim_lt_pi⟩

/-- The Assouad dimension of any finite-dimensional real inner product space $E$ equals its linear
dimension $\dim_{\mathbb{R}}(E)$. -/
theorem assouadDim_univ_finrank (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    assouadDim (univ : Set E) = Module.finrank ℝ E := by
  let d : ℕ := Module.finrank ℝ E
  change assouadDim (univ : Set E) = d
  let e₁ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
  let e₂ : EuclideanSpace ℝ (Fin d) ≃ (Fin d → ℝ) := WithLp.equiv 2 (Fin d → ℝ)
  obtain ⟨L, he₂_bi⟩ := biLipschitzWith_equiv_euclideanSpace_pi d
  have hle : assouadDim (univ : Set E) ≤ d := by
    have h1 : assouadDim (univ : Set E) = assouadDim (univ : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [← e₁.isometry.biLipschitzWith.assouadDim_range, e₁.surjective.range_eq]
    have h2 : assouadDim (univ : Set (EuclideanSpace ℝ (Fin d))) =
        assouadDim (univ : Set (Fin d → ℝ)) := by
      rw [← he₂_bi.assouadDim_range, e₂.surjective.range_eq]
    rw [h1, h2]
    exact assouadDim_univ_pi_le d
  by_cases hnt : Nontrivial E
  · refine le_antisymm hle ?_
    rw [← not_lt]
    exact mt (isUniformlyPorous_iff_assouadDim_lt_finrank (univ : Set E)).mpr
      not_isUniformlyPorous_univ
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hd0 : d = 0 := Module.finrank_zero_of_subsingleton
    rw [hd0] at hle ⊢
    simpa using hle

/-- A linear subspace $V$ of a finite-dimensional real inner product space $E$ is uniformly porous
in $E$ if and only if $V$ is a proper subspace ($V < \top$). -/
theorem _root_.Submodule.isUniformlyPorous_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (V : Submodule ℝ E) :
    IsUniformlyPorous (V : Set E) ↔ V < ⊤ := by
  rw [lt_top_iff_ne_top]
  constructor
  · rintro hpor rfl
    exact not_isUniformlyPorous_univ (by simpa using hpor)
  · intro hne
    have hfin_lt : Module.finrank ℝ V < Module.finrank ℝ E := Submodule.finrank_lt hne
    have hnt : Nontrivial E := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have h0 : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
      omega
    rw [isUniformlyPorous_iff_assouadDim_lt_finrank]
    have hdimV : assouadDim (V : Set E) = Module.finrank ℝ V := by
      have hrange : range ⇑V.subtypeₗᵢ = (V : Set E) := Subtype.range_val
      rw [← hrange, V.subtypeₗᵢ.isometry.biLipschitzWith.assouadDim_range, assouadDim_univ_finrank]
    rw [hdimV]
    exact_mod_cast hfin_lt

/-- Luukkainen--Fraser characterization on `EuclideanSpace ℝ (Fin d)` for $d \ge 1$ (`[NeZero d]`):
$A \subseteq \mathbb{R}^d$ is uniformly porous if and only if $\dim_{\mathrm{A}}(A) < d$. -/
theorem isUniformlyPorous_iff_assouadDim_lt_euclideanSpace {d : ℕ} [NeZero d]
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    IsUniformlyPorous A ↔ assouadDim A < d := by
  have hd_pos : 0 < d := NeZero.pos d
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    infer_instance
  simpa [finrank_euclideanSpace_fin] using isUniformlyPorous_iff_assouadDim_lt_finrank A

/-- Global Assouad dimension $\dim_{\mathrm{A}}(\mathbb{R}^d) = d$ of Euclidean $d$-space. -/
@[simp]
theorem assouadDim_univ_euclideanSpace (d : ℕ) :
    assouadDim (univ : Set (EuclideanSpace ℝ (Fin d))) = d := by
  simpa [finrank_euclideanSpace_fin] using assouadDim_univ_finrank (EuclideanSpace ℝ (Fin d))

/-- Luukkainen--Fraser characterization on the real line $\mathbb{R}$: $A \subseteq \mathbb{R}$ is
uniformly porous if and only if $\dim_{\mathrm{A}}(A) < 1$. -/
theorem isUniformlyPorous_iff_assouadDim_lt_real (A : Set ℝ) :
    IsUniformlyPorous A ↔ assouadDim A < 1 := by
  simpa [Module.finrank_self] using isUniformlyPorous_iff_assouadDim_lt_finrank A

end LuukkainenFraser

/-! ### Concrete Witnesses on `ℝ` -/

section RealWitnesses

/-- The singleton `{0}` in `ℝ` is uniformly porous. -/
theorem isUniformlyPorous_singleton_real : IsUniformlyPorous ({(0 : ℝ)} : Set ℝ) :=
  isUniformlyPorous_singleton 0

/-- The two-point subset `{0, 1}` in `ℝ` is uniformly porous. -/
theorem isUniformlyPorous_zero_one_pair : IsUniformlyPorous ({(0 : ℝ), 1} : Set ℝ) :=
  (Set.toFinite _).isUniformlyPorous

/-- The closed unit interval `[0, 1]` in `ℝ` is not uniformly porous. -/
theorem not_isUniformlyPorous_Icc_zero_one : ¬ IsUniformlyPorous (Set.Icc (0 : ℝ) 1) := by
  rw [isUniformlyPorous_iff_assouadDim_lt_real, assouadDim_Icc_zero_one]
  exact lt_irrefl 1

end RealWitnesses

end Metric

end
