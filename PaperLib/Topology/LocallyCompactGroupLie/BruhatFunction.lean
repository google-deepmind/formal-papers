module

public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import PaperLib.GroupTheory.ArithmeticLattice.Cocompact
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Bruhat Test Functions on Topological Groups

This module constructs smooth compactly supported complex functions on charted spaces
(`TopologicalGroup.IsSmoothCompactlySupported`), proves the existence of normalized nonnegative
smooth Lie bump functions (`TopologicalGroup.exists_smooth_cc_nonneg_integral_one_tsupport_subset`),
and develops Bruhat's test-function space $\mathcal{D}(G)$ on topological groups via compact-kernel
smooth real Lie quotients (`TopologicalGroup.IsElementaryBruhatSmooth`,
`TopologicalGroup.IsBruhatSmooth`), including its complex vector-space structure, left/right
translation, conjugation, and inversion-conjugation invariance, continuity and compact support,
compact-open indicator inclusions, Lie-group smooth test-function inclusion, and positive/negative
witnesses on `Circle` and discrete `Multiplicative ℤ`.

## Main declarations

- `TopologicalGroup.IsSmoothCompactlySupported`,
  `TopologicalGroup.exists_smooth_cc_nonneg_integral_one_tsupport_subset`: smooth compactly
  supported complex functions on charted spaces and normalized nonnegative smooth bump functions on
  Hausdorff smooth real Lie groups.
- `TopologicalGroup.IsElementaryBruhatSmooth`, `TopologicalGroup.IsBruhatSmooth`: elementary and
  general Bruhat test functions $\mathcal{D}(G)$ on groups equipped with a topology, with complex
  vector-space, right/left translation, conjugation, and inversion-conjugation closure.
- `TopologicalGroup.isElementaryBruhatSmooth_indicator_const`: indicators $c \cdot \mathbf{1}_M$ of
  compact open subgroups $M \le G$ are elementary Bruhat smooth.
- `TopologicalGroup.IsBruhatSmooth.continuous_and_hasCompactSupport`,
  `TopologicalGroup.IsBruhatSmooth.toCc`,
  `TopologicalGroup.IsSmoothCompactlySupported.isBruhatSmooth`,
  `TopologicalGroup.isBruhatSmooth_const_one_circle`,
  `TopologicalGroup.not_isBruhatSmooth_const_one_multiplicative_int`: embedding
  $\mathcal{D}(G) \subseteq C_c(G, \mathbb{C})$, inclusion $C_c^\infty(G) \subseteq \mathcal{D}(G)$
  on Hausdorff smooth real Lie groups, and positive/negative witnesses.

## Source correspondence

- `TopologicalGroup.IsSmoothCompactlySupported`,
  `TopologicalGroup.IsElementaryBruhatSmooth`, `TopologicalGroup.IsBruhatSmooth`
- `TopologicalGroup.IsSmoothCompactlySupported`,
  `TopologicalGroup.IsElementaryBruhatSmooth`, `TopologicalGroup.IsBruhatSmooth`
-
  `TopologicalGroup.IsSmoothCompactlySupported.continuous`,
  `TopologicalGroup.IsSmoothCompactlySupported.toCc`,
  `TopologicalGroup.isSmoothCompactlySupported_zero`,
  `TopologicalGroup.IsSmoothCompactlySupported.add`,
  `TopologicalGroup.IsSmoothCompactlySupported.const_smul`,
  `TopologicalGroup.IsSmoothCompactlySupported.star`,
  `TopologicalGroup.exists_smooth_cc_nonneg_integral_one_tsupport_subset`,
  `TopologicalGroup.IsElementaryBruhatSmooth.isBruhatSmooth`,
  `TopologicalGroup.IsElementaryBruhatSmooth.const_smul`,
  `TopologicalGroup.IsElementaryBruhatSmooth.star_inv`,
  `TopologicalGroup.isElementaryBruhatSmooth_indicator_const`,
  `TopologicalGroup.IsElementaryBruhatSmooth.conj`,
  `TopologicalGroup.IsElementaryBruhatSmooth.continuous_and_hasCompactSupport`,
  `TopologicalGroup.isBruhatSmooth_zero`, `TopologicalGroup.IsBruhatSmooth.add`,
  `TopologicalGroup.IsBruhatSmooth.const_smul`, `TopologicalGroup.IsBruhatSmooth.neg`,
  `TopologicalGroup.IsBruhatSmooth.sub`, `TopologicalGroup.IsBruhatSmooth.finset_sum`,
  `TopologicalGroup.IsBruhatSmooth.translate_right`, `TopologicalGroup.IsBruhatSmooth.conj`,
  `TopologicalGroup.IsBruhatSmooth.translate_left`, `TopologicalGroup.IsBruhatSmooth.star_inv`,
  `TopologicalGroup.IsBruhatSmooth.continuous_and_hasCompactSupport`,
  `TopologicalGroup.IsBruhatSmooth.continuous`,
  `TopologicalGroup.IsBruhatSmooth.hasCompactSupport`, `TopologicalGroup.IsBruhatSmooth.toCc`,
  `TopologicalGroup.IsSmoothCompactlySupported.isElementaryBruhatSmooth`,
  `TopologicalGroup.IsSmoothCompactlySupported.isBruhatSmooth`,
  `TopologicalGroup.isBruhatSmooth_const_one_circle`,
  `TopologicalGroup.not_isBruhatSmooth_const_one_multiplicative_int`
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped CompactlySupported ContDiff Manifold Pointwise Topology

section BruhatTestFunctions

namespace TopologicalGroup

section SmoothCompactlySupported

variable {d : ℕ} {G : Type*} [TopologicalSpace G]

/-- Smoothness and compact support on a charted space $(G, \mathrm{cs})$: a function
$f : G \to \mathbb{C}$ is smooth compactly supported if it is $C^\infty$ from $(G, \mathrm{cs})$ to
$\mathbb{C}$ and has compact topological support. -/
def IsSmoothCompactlySupported (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G) (f : G → ℂ) :
    Prop :=
  (let _ := cs; ContMDiff (𝓡 d) 𝓘(ℝ, ℂ) ∞ f) ∧ HasCompactSupport f

/-- Definitional characterization of `IsSmoothCompactlySupported`. -/
lemma isSmoothCompactlySupported_def (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G)
    (f : G → ℂ) :
    IsSmoothCompactlySupported cs f =
      ((let _ := cs; ContMDiff (𝓡 d) 𝓘(ℝ, ℂ) ∞ f) ∧ HasCompactSupport f) :=
  rfl

@[simp, grind =]
theorem isSmoothCompactlySupported_iff (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G)
    (f : G → ℂ) :
    IsSmoothCompactlySupported cs f ↔
      (let _ := cs; ContMDiff (𝓡 d) 𝓘(ℝ, ℂ) ∞ f) ∧ HasCompactSupport f :=
  Iff.rfl

/-- Every `IsSmoothCompactlySupported` function is continuous. -/
theorem IsSmoothCompactlySupported.continuous {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G}
    {f : G → ℂ} (hf : IsSmoothCompactlySupported cs f) : Continuous f := by
  let _ := cs; exact hf.1.continuous

/-- Bundled compactly supported continuous map associated to `IsSmoothCompactlySupported`. -/
def IsSmoothCompactlySupported.toCc {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} {f : G → ℂ}
    (hf : IsSmoothCompactlySupported cs f) : C_c(G, ℂ) :=
  ⟨⟨f, hf.continuous⟩, hf.2⟩

/-- Definitional coercion of `IsSmoothCompactlySupported.toCc`. -/
lemma IsSmoothCompactlySupported.toCc_def {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G}
    {f : G → ℂ} (hf : IsSmoothCompactlySupported cs f) :
    (hf.toCc : G → ℂ) = f :=
  rfl

@[simp, grind =]
theorem IsSmoothCompactlySupported.toCc_apply {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G}
    {f : G → ℂ} (hf : IsSmoothCompactlySupported cs f) (g : G) :
    hf.toCc g = f g :=
  rfl

/-- The zero function is smooth compactly supported on any charted space. -/
theorem isSmoothCompactlySupported_zero (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G) :
    IsSmoothCompactlySupported cs (0 : G → ℂ) := by
  let _ := cs; exact ⟨contMDiff_const, HasCompactSupport.zero⟩

/-- Pointwise sum of smooth compactly supported functions is smooth compactly supported. -/
theorem IsSmoothCompactlySupported.add {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G}
    {f₁ f₂ : G → ℂ} (hf₁ : IsSmoothCompactlySupported cs f₁)
    (hf₂ : IsSmoothCompactlySupported cs f₂) :
    IsSmoothCompactlySupported cs (f₁ + f₂) := by
  let _ := cs
  exact ⟨(contDiff_add.contMDiff (𝕜 := ℝ)).comp (hf₁.1.prodMk_space hf₂.1), hf₁.2.add hf₂.2⟩

/-- Scalar multiple of a smooth compactly supported function is smooth compactly supported. -/
theorem IsSmoothCompactlySupported.const_smul {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G}
    {f : G → ℂ} (hf : IsSmoothCompactlySupported cs f) (c : ℂ) :
    IsSmoothCompactlySupported cs (c • f) := by
  let _ := cs
  have hsmul : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ ↦ c * z) :=
    (contDiff_const.mul contDiff_id).contMDiff
  exact ⟨hsmul.comp hf.1, hf.2.smul_left⟩

/-- Pointwise complex conjugate of a smooth compactly supported function is smooth compactly
supported. -/
theorem IsSmoothCompactlySupported.star {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G}
    {f : G → ℂ} (hf : IsSmoothCompactlySupported cs f) :
    IsSmoothCompactlySupported cs (fun g ↦ star (f g)) := by
  let _ := cs
  have hconj : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Star.star : ℂ → ℂ) :=
    Complex.conjCLE.contDiff.contMDiff
  exact ⟨hconj.comp hf.1, hf.2.comp_left (star_zero ℂ)⟩

private theorem isSmoothCompactlySupported_comp_pullback {N : Type*} [TopologicalSpace N]
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G) (e : N ≃ₜ G) {f : G → ℂ}
    (hf : IsSmoothCompactlySupported cs f) :
    IsSmoothCompactlySupported
      (let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) G := cs
       e.pullbackChartedSpace (H := EuclideanSpace ℝ (Fin d))) (f ∘ e) := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) G := cs
  let φ := e.pullbackDiffeomorph (𝓡 d) ∞
  let _ := e.pullbackChartedSpace (H := EuclideanSpace ℝ (Fin d))
  have he : (e : N → G) = ⇑φ := by simp [φ]
  exact ⟨he ▸ hf.1.comp φ.contMDiff, hf.2.comp_homeomorph e⟩

end SmoothCompactlySupported

/-- Smooth compactly supported normalized bump on any Hausdorff smooth real Lie group: for every
$V \in \mathcal{N}(1)$ and left Haar measure $\mu$, there exists $\psi \in C_c(G, \mathbb{R})$
smooth on $(G, \mathrm{cs})$ with $\psi \ge 0$, $\int_G \psi\,d\mu = 1$, and
$\mathrm{supp}(\psi) \subseteq V$. -/
theorem exists_smooth_cc_nonneg_integral_one_tsupport_subset {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [T2Space G] {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G}
    (hG : HasSmoothRealLieStructure d G cs) [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [let _ := hG.isTopologicalGroup; μ.IsHaarMeasure]
    {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∃ ψ : C_c(G, ℝ),
      (let _ := cs; ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (ψ : G → ℝ)) ∧
      (∀ s, 0 ≤ ψ s) ∧ ∫ s, ψ s ∂μ = 1 ∧ tsupport ψ ⊆ V := by
  let _ := cs
  have _ : LieGroup (𝓡 d) ∞ G := (hasSmoothRealLieStructure_iff d G cs).mp hG
  have _ : IsTopologicalGroup G := hG.isTopologicalGroup
  have _ : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
  obtain ⟨f, _, hf_sub⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 d) (1 : G)).mem_iff.mp hV
  have hf_cont : Continuous f := f.contMDiff.continuous
  have hf_one : f 1 ≠ 0 := by rw [f.eq_one]; exact one_ne_zero
  have hint_pos : 0 < ∫ s, f s ∂μ :=
    hf_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero f.hasCompactSupport
      (fun _ ↦ f.nonneg) hf_one
  let c : ℝ := (∫ s, f s ∂μ)⁻¹
  let ψ : C_c(G, ℝ) :=
    ⟨⟨fun s ↦ c * f s, continuous_const.mul hf_cont⟩, f.hasCompactSupport.comp_left (mul_zero c)⟩
  have hmul_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ ↦ c * x) :=
    (contDiff_const.mul contDiff_id).contMDiff
  refine ⟨ψ, hmul_sm.comp f.contMDiff, fun _ ↦ mul_nonneg (inv_pos.mpr hint_pos).le f.nonneg,
    ?_, (tsupport_smul_subset_right (fun _ : G ↦ c) (f : G → ℝ)).trans hf_sub⟩
  change ∫ s, c * f s ∂μ = 1
  rw [integral_const_mul, inv_mul_cancel₀ hint_pos.ne']

/-- **Elementary Bruhat test functions**: a function $f : G \to \mathbb{C}$ is elementary Bruhat
smooth if there exist an open subgroup $U \le G$, a compact normal subgroup $N \trianglelefteq U$,
and a $d$-dimensional Hausdorff smooth real Lie structure on $U / N$ such that $f$ vanishes outside
$U$ and pulls back on $U$ from a smooth compactly supported function $\varphi$ on $U / N$. -/
def IsElementaryBruhatSmooth (G : Type*) [Group G] [TopologicalSpace G] (f : G → ℂ) : Prop :=
  ∃ (U : OpenSubgroup G) (N : Subgroup U) (_ : N.Normal) (d : ℕ)
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) (U ⧸ N)),
    CompactSpace N ∧ T2Space (U ⧸ N) ∧ HasSmoothRealLieStructure d (U ⧸ N) cs ∧
    (∀ g : G, g ∉ (U : Set G) → f g = 0) ∧
    ∃ φ : (U ⧸ N) → ℂ, IsSmoothCompactlySupported cs φ ∧ ∀ u : U, f u.val = φ (QuotientGroup.mk u)

/-- Definitional characterization of `IsElementaryBruhatSmooth`. -/
lemma isElementaryBruhatSmooth_def (G : Type*) [Group G] [TopologicalSpace G] (f : G → ℂ) :
    IsElementaryBruhatSmooth G f =
      (∃ (U : OpenSubgroup G) (N : Subgroup U) (_ : N.Normal) (d : ℕ)
        (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) (U ⧸ N)),
        CompactSpace N ∧ T2Space (U ⧸ N) ∧ HasSmoothRealLieStructure d (U ⧸ N) cs ∧
        (∀ g : G, g ∉ (U : Set G) → f g = 0) ∧
        ∃ φ : (U ⧸ N) → ℂ,
          IsSmoothCompactlySupported cs φ ∧ ∀ u : U, f u.val = φ (QuotientGroup.mk u)) :=
  rfl

@[simp, grind =]
theorem isElementaryBruhatSmooth_iff (G : Type*) [Group G] [TopologicalSpace G] (f : G → ℂ) :
    IsElementaryBruhatSmooth G f ↔
      ∃ (U : OpenSubgroup G) (N : Subgroup U) (_ : N.Normal) (d : ℕ)
        (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) (U ⧸ N)),
        CompactSpace N ∧ T2Space (U ⧸ N) ∧ HasSmoothRealLieStructure d (U ⧸ N) cs ∧
        (∀ g : G, g ∉ (U : Set G) → f g = 0) ∧
        ∃ φ : (U ⧸ N) → ℂ,
          IsSmoothCompactlySupported cs φ ∧ ∀ u : U, f u.val = φ (QuotientGroup.mk u) :=
  Iff.rfl

/-- **Bruhat test functions** ($\mathcal{D}(G)$, Bruhat 1961): a function $f : G \to \mathbb{C}$ is
Bruhat smooth if it is a finite sum $f(g) = \sum_{i=1}^n \psi_i(g \gamma_i^{-1})$ of right
translates of elementary Bruhat test functions $\psi_i$. -/
def IsBruhatSmooth (G : Type*) [Group G] [TopologicalSpace G] (f : G → ℂ) : Prop :=
  ∃ (n : ℕ) (ψ : Fin n → G → ℂ) (γ : Fin n → G),
    (∀ i : Fin n, IsElementaryBruhatSmooth G (ψ i)) ∧
    ∀ g : G, f g = ∑ i : Fin n, ψ i (g * (γ i)⁻¹)

/-- Definitional characterization of `IsBruhatSmooth`. -/
lemma isBruhatSmooth_def (G : Type*) [Group G] [TopologicalSpace G] (f : G → ℂ) :
    IsBruhatSmooth G f =
      (∃ (n : ℕ) (ψ : Fin n → G → ℂ) (γ : Fin n → G),
        (∀ i : Fin n, IsElementaryBruhatSmooth G (ψ i)) ∧
        ∀ g : G, f g = ∑ i : Fin n, ψ i (g * (γ i)⁻¹)) :=
  rfl

@[simp, grind =]
theorem isBruhatSmooth_iff (G : Type*) [Group G] [TopologicalSpace G] (f : G → ℂ) :
    IsBruhatSmooth G f ↔
      ∃ (n : ℕ) (ψ : Fin n → G → ℂ) (γ : Fin n → G),
        (∀ i : Fin n, IsElementaryBruhatSmooth G (ψ i)) ∧
        ∀ g : G, f g = ∑ i : Fin n, ψ i (g * (γ i)⁻¹) :=
  Iff.rfl

/-- For any compact open subgroup $M \le G$ and constant $c \in \mathbb{C}$, the indicator
$c \cdot \mathbf{1}_M$ is elementary Bruhat smooth on $G$. -/
theorem isElementaryBruhatSmooth_indicator_const {G : Type*} [Group G]
    [TopologicalSpace G] (M : OpenSubgroup G) [CompactSpace M] (c : ℂ) :
    IsElementaryBruhatSmooth G ((M : Set G).indicator fun _ ↦ c) := by
  let Q := M ⧸ (⊤ : Subgroup M)
  have _ : Subsingleton Q :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦ QuotientGroup.eq.mpr trivial⟩
  have _ : DiscreteTopology Q := Subsingleton.discreteTopology
  have hsurj : Function.Surjective (fun m : M ↦ (⟨m, trivial⟩ : (⊤ : Subgroup M))) :=
    fun ⟨m, _⟩ ↦ ⟨m, rfl⟩
  have htop_comp : CompactSpace (⊤ : Subgroup M) :=
    hsurj.compactSpace (Continuous.subtype_mk continuous_id _)
  refine ⟨M, ⊤, inferInstance, 0, discreteChartedSpace Q, htop_comp, inferInstance,
    hasSmoothRealLieStructure_discrete Q, fun _ hg ↦ Set.indicator_of_notMem hg _,
    fun _ ↦ c, ⟨by let _ := discreteChartedSpace Q; exact contMDiff_const,
      HasCompactSupport.of_compactSpace _⟩,
    fun u ↦ Set.indicator_of_mem u.property _⟩

/-- Zero is unconditionally Bruhat smooth ($n = 0$). -/
theorem isBruhatSmooth_zero (G : Type*) [Group G] [TopologicalSpace G] :
    IsBruhatSmooth G (0 : G → ℂ) :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun _ ↦ by simp⟩

section BruhatAlgebra

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Every `IsElementaryBruhatSmooth` function is `IsBruhatSmooth` ($n = 1$, $\gamma_0 = 1$). -/
theorem IsElementaryBruhatSmooth.isBruhatSmooth {f : G → ℂ}
    (hf : IsElementaryBruhatSmooth G f) : IsBruhatSmooth G f :=
  ⟨1, fun _ ↦ f, fun _ ↦ 1, fun _ ↦ hf, fun _ ↦ by simp⟩

/-- Closure of `IsElementaryBruhatSmooth` under scalar multiplication by $c \in \mathbb{C}$. -/
theorem IsElementaryBruhatSmooth.const_smul {f : G → ℂ} (hf : IsElementaryBruhatSmooth G f)
    (c : ℂ) : IsElementaryBruhatSmooth G (c • f) := by
  obtain ⟨U, N, hnorm, d, cs, hcomp, ht2, hlie, hout, φ, hφ, hpull⟩ := hf
  exact ⟨U, N, hnorm, d, cs, hcomp, ht2, hlie,
    fun g hg ↦ by change c * f g = 0; rw [hout g hg, mul_zero],
    c • φ, hφ.const_smul c, fun u ↦ by change c * f u.val = c * φ _; rw [hpull u]⟩

/-- Closure of `IsElementaryBruhatSmooth` under inversion-conjugation
$f \mapsto (g \mapsto \overline{f(g^{-1})})$. -/
theorem IsElementaryBruhatSmooth.star_inv {f : G → ℂ} (hf : IsElementaryBruhatSmooth G f) :
    IsElementaryBruhatSmooth G (fun g ↦ star (f g⁻¹)) := by
  obtain ⟨U, N, hnorm, d, cs, hcomp, ht2, hlie, hout, φ, hφ, hpull⟩ := hf
  have hinv_sm : IsSmoothCompactlySupported cs (fun q : U ⧸ N ↦ star (φ q⁻¹)) := by
    let _ := cs
    have _ : LieGroup (𝓡 d) ∞ (U ⧸ N) := (hasSmoothRealLieStructure_iff d (U ⧸ N) cs).mp hlie
    have _ : IsTopologicalGroup (U ⧸ N) := hlie.isTopologicalGroup
    exact IsSmoothCompactlySupported.star
      ⟨hφ.1.comp (contMDiff_inv (𝓡 d) ∞), hφ.2.comp_homeomorph (Homeomorph.inv (U ⧸ N))⟩
  refine ⟨U, N, hnorm, d, cs, hcomp, ht2, hlie, fun g hg ↦ ?_,
    fun q ↦ star (φ q⁻¹), hinv_sm, fun u ↦ ?_⟩
  · simp [hout g⁻¹ fun hin ↦ hg (inv_inv g ▸ U.inv_mem hin)]
  · change star (f (u⁻¹ : U).val) = star (φ (QuotientGroup.mk u)⁻¹)
    rw [hpull u⁻¹, QuotientGroup.mk_inv]

/-- Pointwise sum of two Bruhat smooth functions is Bruhat smooth. -/
theorem IsBruhatSmooth.add {f₁ f₂ : G → ℂ} (hf₁ : IsBruhatSmooth G f₁)
    (hf₂ : IsBruhatSmooth G f₂) : IsBruhatSmooth G (f₁ + f₂) := by
  obtain ⟨n₁, ψ₁, γ₁, h₁, heq₁⟩ := hf₁
  obtain ⟨n₂, ψ₂, γ₂, h₂, heq₂⟩ := hf₂
  refine ⟨n₁ + n₂, Fin.addCases ψ₁ ψ₂, Fin.addCases γ₁ γ₂,
    fun i ↦ Fin.addCases
      (motive := fun j ↦ IsElementaryBruhatSmooth G (Fin.addCases ψ₁ ψ₂ j))
      (fun j ↦ by simpa using h₁ j) (fun j ↦ by simpa using h₂ j) i,
    fun g ↦ ?_⟩
  change f₁ g + f₂ g = _
  rw [heq₁ g, heq₂ g, Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;> simp

/-- Scalar multiple of a Bruhat smooth function is Bruhat smooth. -/
theorem IsBruhatSmooth.const_smul {f : G → ℂ} (hf : IsBruhatSmooth G f) (c : ℂ) :
    IsBruhatSmooth G (c • f) := by
  obtain ⟨n, ψ, γ, hψ, heq⟩ := hf
  refine ⟨n, fun i ↦ c • ψ i, γ, fun i ↦ (hψ i).const_smul c, fun g ↦ ?_⟩
  change c * f g = ∑ i : Fin n, c * ψ i (g * (γ i)⁻¹)
  rw [heq g, Finset.mul_sum]

/-- Negation of a Bruhat smooth function is Bruhat smooth. -/
theorem IsBruhatSmooth.neg {f : G → ℂ} (hf : IsBruhatSmooth G f) : IsBruhatSmooth G (-f) := by
  simpa using hf.const_smul (-1 : ℂ)

/-- Pointwise difference of Bruhat smooth functions is Bruhat smooth. -/
theorem IsBruhatSmooth.sub {f₁ f₂ : G → ℂ} (hf₁ : IsBruhatSmooth G f₁)
    (hf₂ : IsBruhatSmooth G f₂) : IsBruhatSmooth G (f₁ - f₂) :=
  sub_eq_add_neg f₁ f₂ ▸ hf₁.add hf₂.neg

/-- Pointwise finite sums indexed by a `Finset` preserve `IsBruhatSmooth`. -/
theorem IsBruhatSmooth.finset_sum {ι : Type*} (s : Finset ι) {f : ι → G → ℂ}
    (hf : ∀ i ∈ s, IsBruhatSmooth G (f i)) :
    IsBruhatSmooth G (fun g ↦ ∑ i ∈ s, f i g) := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact (funext fun _ ↦ Finset.sum_empty : (fun _ : G ↦ ∑ i ∈ ∅, f i _) = 0).symm ▸
      isBruhatSmooth_zero G
  | insert a s ha ih =>
    have hfun : (fun g ↦ ∑ i ∈ insert a s, f i g) = f a + fun g ↦ ∑ i ∈ s, f i g :=
      funext fun _ ↦ Finset.sum_insert ha
    exact hfun ▸ (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Right translation $g \mapsto f(g x^{-1})$ of a Bruhat smooth function is Bruhat smooth. -/
theorem IsBruhatSmooth.translate_right {f : G → ℂ} (hf : IsBruhatSmooth G f) (x : G) :
    IsBruhatSmooth G (fun g ↦ f (g * x⁻¹)) := by
  obtain ⟨n, ψ, γ, hψ, heq⟩ := hf
  refine ⟨n, ψ, fun i ↦ γ i * x, hψ, fun g ↦ ?_⟩
  dsimp only
  rw [heq (g * x⁻¹)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_inv_rev, mul_assoc]

end BruhatAlgebra

section BruhatTopologicalGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Closure of `IsElementaryBruhatSmooth` under conjugation $g \mapsto f(k^{-1} g k)$ on a
topological group. -/
theorem IsElementaryBruhatSmooth.conj {f : G → ℂ} (hf : IsElementaryBruhatSmooth G f) (k : G) :
    IsElementaryBruhatSmooth G (fun g ↦ f (k⁻¹ * g * k)) := by
  obtain ⟨U, N, hnorm, d, cs, hN_comp, hQ_t2, hlie, hout, φ, hφ, hpull⟩ := hf
  have _ : T2Space (U ⧸ N) := hQ_t2
  let cHom : G ≃ₜ G := (Homeomorph.mulLeft k).trans (Homeomorph.mulRight k⁻¹)
  let Uk : OpenSubgroup G :=
    ⟨U.toSubgroup.map (MulAut.conj k).toMonoidHom, by
      rw [show (U.toSubgroup.map (MulAut.conj k).toMonoidHom).carrier = cHom '' (U : Set G) from
        Set.ext fun _ ↦ ⟨fun ⟨u, hu, hux⟩ ↦ ⟨u, hu, hux⟩, fun ⟨u, hu, hux⟩ ↦ ⟨u, hu, hux⟩⟩]
      exact cHom.isOpenMap _ U.isOpen⟩
  have hm_to (x : Uk) : k⁻¹ * x.val * k ∈ U := by
    obtain ⟨u, hu, hux⟩ := x.property
    exact (show k⁻¹ * x.val * k = u by rw [← (show k * u * k⁻¹ = x.val from hux)]; group) ▸ hu
  have hm_inv (u : U) : k * u.val * k⁻¹ ∈ Uk := ⟨u.val, u.property, rfl⟩
  let eU : Uk ≃ₜ* U :=
    { toFun := fun x ↦ ⟨k⁻¹ * x.val * k, hm_to x⟩
      invFun := fun u ↦ ⟨k * u.val * k⁻¹, hm_inv u⟩
      left_inv := fun _ ↦ Subtype.ext (by dsimp only; group)
      right_inv := fun _ ↦ Subtype.ext (by dsimp only; group)
      map_mul' := fun x y ↦ Subtype.ext (by
        change k⁻¹ * (x.val * y.val) * k = (k⁻¹ * x.val * k) * (k⁻¹ * y.val * k); group)
      continuous_toFun := Continuous.subtype_mk
        ((continuous_const.mul continuous_subtypeVal).mul continuous_const) hm_to
      continuous_invFun := Continuous.subtype_mk
        ((continuous_const.mul continuous_subtypeVal).mul continuous_const) hm_inv }
  let Nk : Subgroup Uk := N.comap eU.toMulEquiv.toMonoidHom
  have hNk_norm : Nk.Normal := ⟨fun x hx y ↦ by
    change eU (y * x * y⁻¹) ∈ N; rw [map_mul, map_mul, map_inv]; exact hnorm.conj_mem _ hx (eU y)⟩
  let eQ : (Uk ⧸ Nk) ≃ₜ* (U ⧸ N) :=
    ⟨QuotientGroup.congr Nk N eU.toMulEquiv
        (Subgroup.map_comap_eq_self_of_surjective eU.surjective N),
      (QuotientGroup.isQuotientMap_mk Nk).continuous_iff.mpr
        (QuotientGroup.continuous_mk.comp eU.continuous),
      (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
        (QuotientGroup.continuous_mk.comp eU.symm.continuous)⟩
  have hNk_comp : CompactSpace Nk := by
    have hset : (Nk : Set Uk) = eU.symm '' (N : Set U) := Set.ext fun x ↦
      ⟨fun hx ↦ ⟨eU x, hx, eU.symm_apply_apply x⟩,
       fun ⟨u, hu, hux⟩ ↦ hux ▸ (show eU (eU.symm u) ∈ N by simpa using hu)⟩
    exact isCompact_iff_compactSpace.mp
      (hset ▸ (isCompact_iff_compactSpace.mpr hN_comp).image eU.symm.continuous)
  refine ⟨Uk, Nk, hNk_norm, d, (let _ := cs; eQ.toHomeomorph.pullbackChartedSpace),
    hNk_comp, eQ.symm.toHomeomorph.t2Space, hlie.of_continuousMulEquiv eQ, fun g hg ↦ ?_,
    φ ∘ eQ, isSmoothCompactlySupported_comp_pullback cs eQ.toHomeomorph hφ, fun x ↦ hpull (eU x)⟩
  exact hout (k⁻¹ * g * k) fun hin ↦
    hg ⟨k⁻¹ * g * k, hin, by change k * (k⁻¹ * g * k) * k⁻¹ = g; group⟩

/-- Every elementary Bruhat test function on a topological group is continuous and compactly
supported. -/
theorem IsElementaryBruhatSmooth.continuous_and_hasCompactSupport {f : G → ℂ}
    (hf : IsElementaryBruhatSmooth G f) : Continuous f ∧ HasCompactSupport f := by
  obtain ⟨U, N, _, _, _, hN_comp, _, _, hout, φ, hφ, hpull⟩ := hf
  have hcont_U : Continuous (fun u : U ↦ f u.val) := by
    rw [show (fun u : U ↦ f u.val) = φ ∘ QuotientGroup.mk from funext hpull]
    exact hφ.continuous.comp QuotientGroup.continuous_mk
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun g ↦ by
    by_cases hg : g ∈ (U : Set G)
    · have hc_at : Tendsto (f ∘ (Subtype.val : U → G)) (𝓝 (⟨g, hg⟩ : U)) (𝓝 (f g)) :=
        hcont_U.continuousAt
      rwa [ContinuousAt, ← U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨g, hg⟩,
        Filter.tendsto_map'_iff]
    · exact continuousAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (U.isClosed.isOpen_compl.mem_nhds hg) fun x hx ↦ hout x hx)
  let KQ : Set (U ⧸ N) := tsupport φ
  have hKU_comp : IsCompact ((QuotientGroup.mk : U → U ⧸ N) ⁻¹' KQ) := by
    rw [isCompact_iff_finite_subcover]
    intro ι W hW_open hKU_sub
    have hker_comp : IsCompact (N : Set U) := isCompact_iff_compactSpace.mpr hN_comp
    have htube : ∀ q ∈ KQ, ∃ (Vq : Set (U ⧸ N)) (s : Finset ι),
        IsOpen Vq ∧ q ∈ Vq ∧ ((QuotientGroup.mk : U → U ⧸ N) ⁻¹' Vq) ⊆ ⋃ i ∈ s, W i := by
      intro q hq
      obtain ⟨u₀, rfl⟩ := QuotientGroup.mk_surjective q
      have hcoset_sub : u₀ • (N : Set U) ⊆ ⋃ i : ι, W i := by
        rintro _ ⟨k, hk, rfl⟩
        apply hKU_sub
        change QuotientGroup.mk (u₀ * k) ∈ KQ
        rwa [show (QuotientGroup.mk (u₀ * k) : U ⧸ N) = QuotientGroup.mk u₀ by
          rw [QuotientGroup.eq, mul_inv_rev, inv_mul_cancel_right]; exact N.inv_mem hk]
      obtain ⟨s, hs⟩ := (hker_comp.image (continuous_const_mul u₀)).elim_finite_subcover
        W hW_open hcoset_sub
      let Ω : Set U := ⋃ i ∈ s, W i
      have hS_open : IsOpen {u : U | u • (N : Set U) ⊆ Ω} := isOpen_iff_mem_nhds.mpr fun u hu ↦ by
        have hprod : ({u} : Set U) ×ˢ (N : Set U) ⊆ (fun p : U × U ↦ p.1 * p.2) ⁻¹' Ω := by
          rintro ⟨_, k⟩ ⟨rfl, hk⟩; exact hu ⟨k, hk, rfl⟩
        obtain ⟨O₁, _, hO₁_open, _, huO₁, hNO₂, hOO⟩ :=
          generalized_tube_lemma isCompact_singleton hker_comp
            ((isOpen_biUnion fun i _ ↦ hW_open i).preimage continuous_mul) hprod
        refine Filter.mem_of_superset (hO₁_open.mem_nhds (huO₁ (mem_singleton u))) ?_
        rintro u' hu' _ ⟨k, hk, rfl⟩
        change u' * k ∈ Ω
        exact @hOO (u', k) ⟨hu', hNO₂ hk⟩
      refine ⟨QuotientGroup.mk '' {u : U | u • (N : Set U) ⊆ Ω}, s,
        QuotientGroup.isOpenMap_coe _ hS_open, ⟨u₀, hs, rfl⟩, fun u ⟨u', hu'S, hmk_eq⟩ ↦ ?_⟩
      rw [QuotientGroup.eq] at hmk_eq
      exact (mul_inv_cancel_left u' u) ▸ hu'S ⟨u'⁻¹ * u, hmk_eq, rfl⟩
    classical
    choose Vq sV hVq_open hqVq hVq_sub using htube
    obtain ⟨t, ht⟩ := hφ.2.elim_finite_subcover (fun q : KQ ↦ Vq q.val q.property)
      (fun q ↦ hVq_open q.val q.property) fun q hq ↦ mem_iUnion.mpr ⟨⟨q, hq⟩, hqVq q hq⟩
    refine ⟨t.biUnion (fun q ↦ sV q.val q.property), fun u hu ↦ ?_⟩
    obtain ⟨q, hqt, hqu⟩ := mem_iUnion₂.mp (ht hu)
    obtain ⟨i, hi_s, hiW⟩ := mem_iUnion₂.mp (hVq_sub q.val q.property hqu)
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨q, hqt, hi_s⟩, hiW⟩
  refine ⟨hcont, HasCompactSupport.of_support_subset_isCompact
    (hKU_comp.image continuous_subtypeVal) fun g hg ↦ ?_⟩
  by_cases hgU : g ∈ (U : Set G)
  · exact ⟨⟨g, hgU⟩, subset_tsupport φ fun h0 ↦ hg (by rw [hpull ⟨g, hgU⟩, h0]), rfl⟩
  · exact absurd (hout g hgU) hg

/-- Conjugation $g \mapsto f(k^{-1} g k)$ of a Bruhat smooth function on a topological group is
Bruhat smooth. -/
theorem IsBruhatSmooth.conj {f : G → ℂ} (hf : IsBruhatSmooth G f) (k : G) :
    IsBruhatSmooth G (fun g ↦ f (k⁻¹ * g * k)) := by
  obtain ⟨n, ψ, γ, hψ, heq⟩ := hf
  refine ⟨n, fun i g ↦ ψ i (k⁻¹ * g * k), fun i ↦ k * γ i * k⁻¹,
    fun i ↦ (hψ i).conj k, fun g ↦ ?_⟩
  dsimp only
  rw [heq (k⁻¹ * g * k)]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (ψ i) (by group)

/-- Left translation $g \mapsto f(x^{-1} g)$ of a Bruhat smooth function on a topological group
is Bruhat smooth. -/
theorem IsBruhatSmooth.translate_left {f : G → ℂ} (hf : IsBruhatSmooth G f) (x : G) :
    IsBruhatSmooth G (fun g ↦ f (x⁻¹ * g)) := by
  have htr := (hf.conj x).translate_right x
  rwa [show (fun g : G ↦ (fun y ↦ f (x⁻¹ * y * x)) (g * x⁻¹)) = fun g ↦ f (x⁻¹ * g) from
    funext fun _ ↦ congrArg f (by group)] at htr

/-- Inversion-conjugation $g \mapsto \overline{f(g^{-1})}$ on a topological group preserves
`IsBruhatSmooth`. -/
theorem IsBruhatSmooth.star_inv {f : G → ℂ} (hf : IsBruhatSmooth G f) :
    IsBruhatSmooth G (fun g ↦ star (f g⁻¹)) := by
  obtain ⟨n, ψ, γ, hψ, heq⟩ := hf
  have hres := IsBruhatSmooth.finset_sum (Finset.univ : Finset (Fin n))
    (f := fun i g ↦ star (ψ i (g⁻¹ * (γ i)⁻¹))) fun i _ ↦ by
      have htr := (hψ i).star_inv.isBruhatSmooth.translate_left (γ i)⁻¹
      rwa [show (fun g : G ↦ (fun x ↦ star (ψ i x⁻¹)) (((γ i)⁻¹)⁻¹ * g)) =
        fun g ↦ star (ψ i (g⁻¹ * (γ i)⁻¹)) from
        funext fun _ ↦ congrArg Star.star (congrArg (ψ i) (by group))] at htr
  rwa [show (fun g ↦ ∑ i : Fin n, star (ψ i (g⁻¹ * (γ i)⁻¹))) = fun g ↦ star (f g⁻¹) from
    funext fun g ↦ by rw [heq g⁻¹, star_sum]] at hres

/-- Every Bruhat smooth function on a topological group is continuous and compactly supported. -/
theorem IsBruhatSmooth.continuous_and_hasCompactSupport {f : G → ℂ} (hf : IsBruhatSmooth G f) :
    Continuous f ∧ HasCompactSupport f := by
  obtain ⟨n, ψ, γ, hψ, heq⟩ := hf
  have hterm (i : Fin n) :
      Continuous (fun g : G ↦ ψ i (g * (γ i)⁻¹)) ∧
      HasCompactSupport (fun g : G ↦ ψ i (g * (γ i)⁻¹)) := by
    obtain ⟨hc, hsupp⟩ := (hψ i).continuous_and_hasCompactSupport
    exact ⟨hc.comp (continuous_mul_const (γ i)⁻¹),
      hsupp.comp_homeomorph (Homeomorph.mulRight (γ i)⁻¹)⟩
  let S : C_c(G, ℂ) := ∑ i : Fin n, ⟨⟨fun g ↦ ψ i (g * (γ i)⁻¹), (hterm i).1⟩, (hterm i).2⟩
  have hS_eq : (S : G → ℂ) = f := funext fun g ↦
    (map_sum (AddMonoidHom.mk' (fun u : C_c(G, ℂ) ↦ u g) fun _ _ ↦ rfl) _ Finset.univ).trans
      (heq g).symm
  exact ⟨hS_eq ▸ S.continuous, hS_eq ▸ S.hasCompactSupport⟩

/-- Continuity of a Bruhat smooth function on a topological group. -/
theorem IsBruhatSmooth.continuous {f : G → ℂ} (hf : IsBruhatSmooth G f) : Continuous f :=
  hf.continuous_and_hasCompactSupport.1

/-- Compact support of a Bruhat smooth function on a topological group. -/
theorem IsBruhatSmooth.hasCompactSupport {f : G → ℂ} (hf : IsBruhatSmooth G f) :
    HasCompactSupport f :=
  hf.continuous_and_hasCompactSupport.2

/-- Bundled element of $C_c(G, \mathbb{C})$ associated to a Bruhat smooth function on a
topological group. -/
def IsBruhatSmooth.toCc {f : G → ℂ} (hf : IsBruhatSmooth G f) : C_c(G, ℂ) :=
  ⟨⟨f, hf.continuous⟩, hf.hasCompactSupport⟩

/-- Definitional coercion of `IsBruhatSmooth.toCc`. -/
lemma IsBruhatSmooth.toCc_def {f : G → ℂ} (hf : IsBruhatSmooth G f) :
    (hf.toCc : G → ℂ) = f :=
  rfl

@[simp, grind =]
theorem IsBruhatSmooth.toCc_apply {f : G → ℂ} (hf : IsBruhatSmooth G f) (g : G) :
    hf.toCc g = f g :=
  rfl

end BruhatTopologicalGroup

/-- Every smooth compactly supported function on a Hausdorff smooth real Lie group $G$ is
elementary Bruhat smooth (via $U = \top$ and trivial kernel $N = \bot$). -/
theorem IsSmoothCompactlySupported.isElementaryBruhatSmooth {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [T2Space G] {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G}
    (hG : HasSmoothRealLieStructure d G cs) {f : G → ℂ}
    (hf : IsSmoothCompactlySupported cs f) :
    IsElementaryBruhatSmooth G f := by
  let U : OpenSubgroup G := ⊤
  let etop : U ≃ₜ* G :=
    { toFun := Subtype.val, invFun := fun g ↦ ⟨g, trivial⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_subtypeVal
      continuous_invFun := Continuous.subtype_mk continuous_id fun _ ↦ trivial }
  let eQ : (U ⧸ (⊥ : Subgroup U)) ≃ₜ* G :=
    (QuotientGroup.quotientBotContinuousMulEquiv (G := U)).trans etop
  have _ : Subsingleton (⊥ : Subgroup U) :=
      ⟨fun a b ↦ Subtype.ext (a.property.trans b.property.symm)⟩
  refine ⟨U, ⊥, inferInstance, d, (let _ := cs; eQ.toHomeomorph.pullbackChartedSpace),
    Finite.compactSpace, eQ.symm.toHomeomorph.t2Space, hG.of_continuousMulEquiv eQ,
    fun _ hg ↦ (hg trivial).elim, f ∘ eQ,
    isSmoothCompactlySupported_comp_pullback cs eQ.toHomeomorph hf, fun u ↦ ?_⟩
  change f u.val =
    f (etop (QuotientGroup.quotientBotContinuousMulEquiv (G := U) (QuotientGroup.mk u)))
  rw [QuotientGroup.quotientBotContinuousMulEquiv_mk]
  rfl

/-- Every smooth compactly supported function on a Hausdorff smooth real Lie group $G$ is Bruhat
smooth on $G$. -/
theorem IsSmoothCompactlySupported.isBruhatSmooth {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [T2Space G] {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G}
    (hG : HasSmoothRealLieStructure d G cs) {f : G → ℂ}
    (hf : IsSmoothCompactlySupported cs f) :
    IsBruhatSmooth G f :=
  (hf.isElementaryBruhatSmooth hG).isBruhatSmooth

/-- Positive witness: on `Circle`, the constant function $1$ is Bruhat smooth. -/
theorem isBruhatSmooth_const_one_circle :
    IsBruhatSmooth Circle (fun _ : Circle ↦ (1 : ℂ)) := by
  obtain ⟨_, d, cs, hlie⟩ := isFiniteDimRealLieGroup_circle
  let _ := cs
  exact IsSmoothCompactlySupported.isBruhatSmooth hlie
    ⟨contMDiff_const, HasCompactSupport.of_compactSpace _⟩

/-- Negative witness: on discrete `Multiplicative ℤ`, the constant function $1$ is not Bruhat
smooth because its support is noncompact. -/
theorem not_isBruhatSmooth_const_one_multiplicative_int :
    ¬ IsBruhatSmooth (Multiplicative ℤ) (fun _ : Multiplicative ℤ ↦ (1 : ℂ)) := by
  intro hf
  have hsupp := hf.hasCompactSupport
  rw [HasCompactSupport, tsupport,
    show Function.support (fun _ : Multiplicative ℤ ↦ (1 : ℂ)) = Set.univ by ext; simp,
    closure_univ] at hsupp
  have _ : CompactSpace (Multiplicative ℤ) := ⟨hsupp⟩
  exact Infinite.not_finite (finite_of_compact_of_discrete (X := Multiplicative ℤ))

end TopologicalGroup

end BruhatTestFunctions
