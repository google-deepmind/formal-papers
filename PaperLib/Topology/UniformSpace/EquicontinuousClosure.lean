module

public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Topology.UniformSpace.Ascoli

/-!
# Subsequential Convergence, Equicontinuous Closure Extension, and Arzelà–Ascoli Compactness

This module develops general topological, uniform-space, and metric-space convergence and
sequential compactness principles underlying boundary convergence and normal-family compactness
theorems:

1. **Unique-subsequential-limit convergence principles**: deducing eventual validity of a
   natural-number predicate (`Filter.eventually_atTop_of_subseq`), filter convergence along strict
   monotone subsequences (`Filter.tendsto_of_strictMono_subseq_tendsto`), uniform convergence on a
   set or globally (`tendstoUniformlyOn_of_subseq_tendstoUniformlyOn`,
   `tendstoUniformly_of_subseq_tendstoUniformly`), and locally uniform convergence on open sets in
   locally compact spaces (`tendstoLocallyUniformlyOn_of_subseq_tendstoLocallyUniformlyOn`)
   whenever every strictly monotone subsequence admits a further strictly monotone subsequence with
   the target limit property.
2. **Equicontinuous dense-to-closure uniform convergence and Arzelà–Ascoli marked sequential
   compactness**: propagating pointwise convergence of an equicontinuous family from a dense subset
   $U \subseteq K \subseteq \overline{U}$ to $K$ (`EquicontinuousOn.tendsto_of_dense`), upgrading
   pointwise or locally uniform convergence on a dense subset to uniform convergence on a compact
   set $K$ via `EquicontinuousOn.tendstoUniformlyOn_of_tendsto`
   (`EquicontinuousOn.tendstoUniformlyOn_of_dense`,
   `EquicontinuousOn.tendstoUniformlyOn_of_tendstoLocallyUniformlyOn`), and extracting uniformly
   convergent subsequences on compact sets via Arzelà–Ascoli in general metric spaces both for
   bounded continuous restrictions (`EquicontinuousOn.exists_subseq_tendstoUniformly`) and with
   arbitrary indexed families of marked points or three-point boundary normalization
   (`EquicontinuousOn.exists_subseq_tendstoUniformlyOn_marked`,
   `EquicontinuousOn.exists_subseq_tendstoUniformlyOn_marked_three`), together with non-vacuity
   witnesses (`EquicontinuousOn.exists_tendstoUniformlyOn_of_dense_real`,
   `EquicontinuousOn.exists_subseq_tendstoUniformlyOn_marked_real`).

## Main declarations

* `Filter.tendsto_of_strictMono_subseq_tendsto`, `Filter.eventually_atTop_of_subseq`,
  `tendstoUniformlyOn_of_subseq_tendstoUniformlyOn`,
  `tendstoUniformly_of_subseq_tendstoUniformly`,
  `tendstoLocallyUniformlyOn_of_subseq_tendstoLocallyUniformlyOn`
* `EquicontinuousOn.tendsto_of_dense`,
  `EquicontinuousOn.tendstoUniformlyOn_of_dense`,
  `EquicontinuousOn.tendstoUniformlyOn_of_tendstoLocallyUniformlyOn`
* `EquicontinuousOn.exists_subseq_tendstoUniformly`,
  `EquicontinuousOn.exists_subseq_tendstoUniformlyOn_marked`,
  `EquicontinuousOn.exists_subseq_tendstoUniformlyOn_marked_three`
* `EquicontinuousOn.exists_tendstoUniformlyOn_of_dense_real`,
  `EquicontinuousOn.exists_subseq_tendstoUniformlyOn_marked_real`
-/

@[expose] public section

open Set Filter Topology
open scoped BoundedContinuousFunction

section SubsequencePrinciple

/-- **Unique-Subsequential-Limit Principle for Filter Convergence**: if every strictly monotone
subsequence of $u : \mathbb{N} \to \alpha$ has a further strictly monotone subsequence converging
along `Filter.atTop` to a fixed filter $l$, then the full sequence $u$ converges to $l$. -/
theorem Filter.tendsto_of_strictMono_subseq_tendsto {α : Type*} {u : ℕ → α} {l : Filter α}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (u ∘ φ ∘ ψ) atTop l) : Tendsto u atTop l := by
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨φ, _, hnsφ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨ψ, _, hconv⟩ := h (ns ∘ φ) hnsφ
  exact ⟨φ ∘ ψ, hconv⟩

/-- **Unique-Subsequential-Limit Principle for Eventual Properties**: if $P : \mathbb{N} \to
\mathrm{Prop}$ has the property that every strictly monotone subsequence $\varphi$ admits a
further strictly monotone subsequence $\psi$ on which $P(\varphi(\psi(k)))$ holds eventually as
$k \to \infty$, then $P(n)$ holds eventually as $n \to \infty$. -/
theorem Filter.eventually_atTop_of_subseq {P : ℕ → Prop}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᶠ k in atTop, P (φ (ψ k))) :
    ∀ᶠ n in atTop, P n :=
  tendsto_principal.mp <|
    Filter.tendsto_of_strictMono_subseq_tendsto (u := id) (l := 𝓟 {n | P n}) fun φ hφ ↦
      let ⟨ψ, hψ, hP⟩ := h φ hφ
      ⟨ψ, hψ, tendsto_principal.mpr hP⟩

/-- **Unique-Subsequential-Limit Principle for Uniform Convergence on a Set**: if every strictly
monotone subsequence of $F : \mathbb{N} \to X \to Y$ has a further strictly monotone subsequence
converging uniformly on $S \subseteq X$ to $f : X \to Y$, then the full sequence $F$ converges
uniformly on $S$ to $f$. -/
theorem tendstoUniformlyOn_of_subseq_tendstoUniformlyOn {X Y : Type*} [UniformSpace Y]
    {F : ℕ → X → Y} {f : X → Y} {S : Set X}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ TendstoUniformlyOn (F ∘ φ ∘ ψ) f atTop S) :
    TendstoUniformlyOn F f atTop S := by
  have hiff (G : ℕ → X → Y) :
      Tendsto (UniformOnFun.ofFun {S} ∘ G) atTop (𝓝 (UniformOnFun.ofFun {S} f)) ↔
        TendstoUniformlyOn G f atTop S := by
    simp [UniformOnFun.tendsto_iff_tendstoUniformlyOn, Function.comp_def]
  exact (hiff F).mp <| Filter.tendsto_of_strictMono_subseq_tendsto fun φ hφ ↦
    let ⟨ψ, hψ, hconv⟩ := h φ hφ
    ⟨ψ, hψ, (hiff (F ∘ φ ∘ ψ)).mpr hconv⟩

/-- **Unique-Subsequential-Limit Principle for Global Uniform Convergence**: if every strictly
monotone subsequence of $F : \mathbb{N} \to X \to Y$ has a further strictly monotone subsequence
converging uniformly to $f : X \to Y$, then the full sequence $F$ converges uniformly to $f$. -/
theorem tendstoUniformly_of_subseq_tendstoUniformly {X Y : Type*} [UniformSpace Y]
    {F : ℕ → X → Y} {f : X → Y}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ TendstoUniformly (F ∘ φ ∘ ψ) f atTop) :
    TendstoUniformly F f atTop := by
  rw [← tendstoUniformlyOn_univ]
  refine tendstoUniformlyOn_of_subseq_tendstoUniformlyOn fun φ hφ ↦ ?_
  obtain ⟨ψ, hψ, hconv⟩ := h φ hφ
  exact ⟨ψ, hψ, tendstoUniformlyOn_univ.mpr hconv⟩

/-- **Unique-Subsequential-Limit Principle for Locally Uniform Convergence**: if $X$ is locally
compact, $S \subseteq X$ is open, and every strictly monotone subsequence of $F : \mathbb{N} \to X
\to Y$ has a further strictly monotone subsequence converging locally uniformly on $S$ to $f : X
\to Y$, then the full sequence $F$ converges locally uniformly on $S$ to $f$. -/
theorem tendstoLocallyUniformlyOn_of_subseq_tendstoLocallyUniformlyOn
    {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [UniformSpace Y]
    {F : ℕ → X → Y} {f : X → Y} {S : Set X} (hS : IsOpen S)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ TendstoLocallyUniformlyOn (F ∘ φ ∘ ψ) f atTop S) :
    TendstoLocallyUniformlyOn F f atTop S := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hS]
  intro K hKS hK
  refine tendstoUniformlyOn_of_subseq_tendstoUniformlyOn fun φ hφ ↦ ?_
  obtain ⟨ψ, hψ, hconv⟩ := h φ hφ
  exact ⟨ψ, hψ, (tendstoLocallyUniformlyOn_iff_forall_isCompact hS).mp hconv K hKS hK⟩

end SubsequencePrinciple

namespace EquicontinuousOn

section DenseClosure

variable {ι X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
  {F : ι → X → Y} {f : X → Y} {U K : Set X} {l : Filter ι}

/-- **Dense-to-Closure Pointwise Convergence under Equicontinuity**: if $F : \iota \to X \to Y$
is equicontinuous on $K \subseteq X$, $f : X \to Y$ is continuous on $K$, $U \subseteq K \subseteq
\overline{U}$, and $F_i \to f$ pointwise on $U$ along $l$, then $F_i(x) \to f(x)$ along $l$ for
every $x \in K$. -/
theorem tendsto_of_dense (heq : EquicontinuousOn F K) (hf : ContinuousOn f K)
    (hUK : U ⊆ K) (hdense : K ⊆ closure U)
    (hpt : ∀ u ∈ U, Tendsto (fun i ↦ F i u) l (𝓝 (f u)))
    {x : X} (hx : x ∈ K) : Tendsto (fun i ↦ F i x) l (𝓝 (f x)) := by
  rw [(UniformSpace.hasBasis_nhds (f x)).tendsto_right_iff]; rintro W ⟨hW, _⟩
  rcases comp_comp_symm_mem_uniformity_sets hW with ⟨V, hV, hVsymm, hVW⟩
  have h1 : ∀ᶠ y in 𝓝[K] x, ∀ i, (F i x, F i y) ∈ V := heq x hx V hV
  have h2 : ∀ᶠ y in 𝓝[K] x, (f y, f x) ∈ V :=
    (UniformSpace.hasBasis_nhds (f x)).tendsto_right_iff.mp (hf x hx) V ⟨hV, hVsymm⟩
  obtain ⟨O, hO_nhds, hO_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (h1.and h2)
  obtain ⟨u, huO, huU⟩ := mem_closure_iff_nhds.mp (hdense hx) O hO_nhds
  obtain ⟨hFu, hfu⟩ := hO_sub ⟨huO, hUK huU⟩
  have hlim : ∀ᶠ i in l, (F i u, f u) ∈ V :=
    (UniformSpace.hasBasis_nhds (f u)).tendsto_right_iff.mp (hpt u huU) V ⟨hV, hVsymm⟩
  filter_upwards [hlim] with i hi
  exact hVW (SetRel.prodMk_mem_comp (SetRel.prodMk_mem_comp (hFu i) hi) hfu)

/-- **Dense-to-Compact-Closure Uniform Convergence under Equicontinuity**: if $K \subseteq X$ is
compact with dense subset $U \subseteq K \subseteq \overline{U}$, $F : \iota \to X \to Y$ is
equicontinuous on $K$, $f : X \to Y$ is continuous on $K$, and $F_i \to f$ pointwise on $U$,
then $F_i \to f$ uniformly on all of $K$. -/
theorem tendstoUniformlyOn_of_dense (heq : EquicontinuousOn F K) (hK : IsCompact K)
    (hf : ContinuousOn f K) (hUK : U ⊆ K) (hdense : K ⊆ closure U)
    (hpt : ∀ u ∈ U, Tendsto (fun i ↦ F i u) l (𝓝 (f u))) :
    TendstoUniformlyOn F f l K :=
  heq.tendstoUniformlyOn_of_tendsto hK fun _ hx ↦ heq.tendsto_of_dense hf hUK hdense hpt hx

/-- **Locally-Uniform-to-Compact-Closure Uniform Convergence under Equicontinuity**: if
$K \subseteq X$ is compact with dense subset $U \subseteq K \subseteq \overline{U}$,
$F : \iota \to X \to Y$ is equicontinuous on $K$, $f : X \to Y$ is continuous on $K$, and
$F_i \to f$ locally uniformly on $U$, then $F_i \to f$ uniformly on all of $K$. -/
theorem tendstoUniformlyOn_of_tendstoLocallyUniformlyOn (heq : EquicontinuousOn F K)
    (hK : IsCompact K) (hf : ContinuousOn f K) (hUK : U ⊆ K) (hdense : K ⊆ closure U)
    (hloc : TendstoLocallyUniformlyOn F f l U) :
    TendstoUniformlyOn F f l K :=
  heq.tendstoUniformlyOn_of_dense hK hf hUK hdense fun _ hu ↦ hloc.tendsto_at hu

end DenseClosure

section ArzelaAscoli

variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]

/-- **Arzelà–Ascoli Sequential Uniform Compactness on a Compact Subset**: if $K \subseteq X$ and
$Q \subseteq Y$ are compact and $F : \mathbb{N} \to X \to Y$ is equicontinuous on $K$ with
$F_n(x) \in Q$ for all $n$ and $x \in K$, then there exist $g : K \to_b Y$ and a strictly monotone
subsequence $\varphi : \mathbb{N} \to \mathbb{N}$ such that $F_{\varphi(k)}|_K \to g$ uniformly
on $K$. -/
theorem exists_subseq_tendstoUniformly {F : ℕ → X → Y} {K : Set X} {Q : Set Y}
    (heq : EquicontinuousOn F K) (hK : IsCompact K) (hQ : IsCompact Q)
    (hmem : ∀ n, ∀ x ∈ K, F n x ∈ Q) :
    ∃ (g : K →ᵇ Y) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoUniformly (fun k (x : K) ↦ F (φ k) x) g atTop := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let u : ℕ → K →ᵇ Y := fun n ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : K ↦ F n x,
        (heq.continuousOn n).comp_continuous continuous_subtypeVal Subtype.prop⟩
  have heq_u : Equicontinuous (fun n (x : K) ↦ u n x) :=
    (equicontinuous_restrict_iff F).mpr heq
  have hA_eq : Equicontinuous ((↑) : range u → K → Y) := by
    intro x U hU
    filter_upwards [heq_u x U hU] with y hy ⟨_, n, rfl⟩
    exact hy n
  have hA_in : ∀ (f : K →ᵇ Y) (x : K), f ∈ range u → f x ∈ Q := by
    rintro f x ⟨n, rfl⟩; exact hmem n x x.property
  have hcomp : IsCompact (closure (range u)) :=
    BoundedContinuousFunction.arzela_ascoli Q hQ (range u) hA_in hA_eq
  obtain ⟨g, _, φ, hφ_mono, hφ_tendsto⟩ :=
    hcomp.isSeqCompact (fun n ↦ subset_closure (mem_range_self n))
  refine ⟨g, φ, hφ_mono, ?_⟩
  rwa [BoundedContinuousFunction.tendsto_iff_tendstoUniformly] at hφ_tendsto

/-- **Arzelà–Ascoli Marked-Point Subsequential Compactness**: if $K \subseteq X$ and
$Q \subseteq Y$ are compact, $F : \mathbb{N} \to X \to Y$ is equicontinuous on $K$ with
$F_n(K) \subseteq Q$, and $a : \iota \to X$ is any indexed family of marked points in $K$ along
which $F_n(a_i) \to p_i$, then there exist a map $h : X \to Y$ and a strictly monotone subsequence
$\varphi : \mathbb{N} \to \mathbb{N}$ such that $h$ is continuous on $K$, $F_{\varphi(k)} \to h$
uniformly on $K$, $h(K) \subseteq Q$, and $h(a_i) = p_i$ for all $i : \iota$. -/
theorem exists_subseq_tendstoUniformlyOn_marked {ι : Type*}
    {F : ℕ → X → Y} {K : Set X} {Q : Set Y} {a : ι → X} {p : ι → Y}
    (heq : EquicontinuousOn F K) (hK : IsCompact K) (hQ : IsCompact Q)
    (ha : ∀ i, a i ∈ K) (hmem : ∀ n, ∀ z ∈ K, F n z ∈ Q)
    (hp : ∀ i, Tendsto (fun n ↦ F n (a i)) atTop (𝓝 (p i))) :
    ∃ (h : X → Y) (φ : ℕ → ℕ), StrictMono φ ∧ ContinuousOn h K ∧
      TendstoUniformlyOn (F ∘ φ) h atTop K ∧ (∀ z ∈ K, h z ∈ Q) ∧
      ∀ i, h (a i) = p i := by
  obtain ⟨g, φ, hφ_mono, hφ_unif⟩ := heq.exists_subseq_tendstoUniformly hK hQ hmem
  classical
  let h : X → Y := fun z ↦
    if hz : z ∈ K then g ⟨z, hz⟩
    else if hK_ne : K.Nonempty then g ⟨hK_ne.some, hK_ne.choose_spec⟩
    else F 0 z
  have hh_eq (x : K) : h x = g x := by simp [h, x.property]
  have hh_cont : ContinuousOn h K := by
    rw [continuousOn_iff_continuous_domRestrict, show K.domRestrict h = ⇑g from funext hh_eq]
    exact g.continuous
  have hh_unif : TendstoUniformlyOn (F ∘ φ) h atTop K := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe, show h ∘ (↑) = ⇑g from funext hh_eq]
    exact hφ_unif
  have hh_Q : ∀ z ∈ K, h z ∈ Q := fun z hz ↦
    hQ.isClosed.mem_of_tendsto (hh_unif.tendsto_at hz)
      (Eventually.of_forall fun k ↦ hmem (φ k) z hz)
  have hh_pt (i : ι) : h (a i) = p i :=
    tendsto_nhds_unique (hh_unif.tendsto_at (ha i)) ((hp i).comp hφ_mono.tendsto_atTop)
  exact ⟨h, φ, hφ_mono, hh_cont, hh_unif, hh_Q, hh_pt⟩

/-- **Arzelà–Ascoli Three-Point Normalized Subsequential Compactness**: if $K \subseteq X$ and
$Q \subseteq Y$ are compact, $a_1, a_2, a_3 \in K$, and $F : \mathbb{N} \to X \to Y$ is
equicontinuous on $K$ with $F_n(K) \subseteq Q$ and $F_n(a_1) \to p$, $F_n(a_2) \to q$,
$F_n(a_3) \to r$, then there exist a function $h : X \to Y$ and a strictly monotone subsequence
$\varphi : \mathbb{N} \to \mathbb{N}$ such that $h$ is continuous on $K$, $F_{\varphi(k)} \to h$
uniformly on $K$, $h(K) \subseteq Q$, and $h(a_1) = p$, $h(a_2) = q$, $h(a_3) = r$. -/
theorem exists_subseq_tendstoUniformlyOn_marked_three
    {F : ℕ → X → Y} {K : Set X} {Q : Set Y} {a₁ a₂ a₃ : X} {p q r : Y}
    (heq : EquicontinuousOn F K) (hK : IsCompact K) (hQ : IsCompact Q)
    (ha₁ : a₁ ∈ K) (ha₂ : a₂ ∈ K) (ha₃ : a₃ ∈ K)
    (hmem : ∀ n, ∀ z ∈ K, F n z ∈ Q)
    (hp : Tendsto (fun n ↦ F n a₁) atTop (𝓝 p))
    (hq : Tendsto (fun n ↦ F n a₂) atTop (𝓝 q))
    (hr : Tendsto (fun n ↦ F n a₃) atTop (𝓝 r)) :
    ∃ (h : X → Y) (φ : ℕ → ℕ), StrictMono φ ∧ ContinuousOn h K ∧
      TendstoUniformlyOn (F ∘ φ) h atTop K ∧ (∀ z ∈ K, h z ∈ Q) ∧
      h a₁ = p ∧ h a₂ = q ∧ h a₃ = r := by
  let a : Fin 3 → X := ![a₁, a₂, a₃]
  let pt : Fin 3 → Y := ![p, q, r]
  have ha : ∀ i, a i ∈ K := by
    intro i; fin_cases i <;> simp [a, ha₁, ha₂, ha₃]
  have hpt : ∀ i, Tendsto (fun n ↦ F n (a i)) atTop (𝓝 (pt i)) := by
    intro i; fin_cases i <;> simp [a, pt, hp, hq, hr]
  obtain ⟨h, φ, hφ, hcont, hunif, hQ_mem, hmark⟩ :=
    heq.exists_subseq_tendstoUniformlyOn_marked hK hQ ha hmem hpt
  exact ⟨h, φ, hφ, hcont, hunif, hQ_mem, hmark 0, hmark 1, hmark 2⟩

end ArzelaAscoli

section Witnesses

/-- Non-vacuity witness on $\mathbb{R}$ for `EquicontinuousOn.tendstoUniformlyOn_of_dense`: the
strictly increasing equicontinuous sequence $F_n(x) = x$ on $[0, 1]$ converges pointwise on the
dense open interval $(0, 1) \subset [0, 1]$ and hence uniformly on $[0, 1]$ to the identity. -/
theorem exists_tendstoUniformlyOn_of_dense_real :
    ∃ (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ),
      (∀ n, StrictMono (F n)) ∧ f 0 ≠ f 1 ∧
      EquicontinuousOn F (Icc 0 1) ∧
      TendstoUniformlyOn F f atTop (Icc 0 1) := by
  let F : ℕ → ℝ → ℝ := fun _ x ↦ x
  have heq : EquicontinuousOn F (Icc 0 1) := fun x _ U hU ↦ by
    filter_upwards [nhdsWithin_le_nhds (mem_nhds_left x hU)] with _ hy _ using hy
  have hpt : ∀ u ∈ Ioo (0 : ℝ) 1, Tendsto (fun n ↦ F n u) atTop (𝓝 u) := fun u _ ↦
    tendsto_const_nhds
  refine ⟨F, id, fun _ _ _ hab ↦ hab, zero_ne_one, heq, ?_⟩
  exact heq.tendstoUniformlyOn_of_dense isCompact_Icc continuousOn_id Ioo_subset_Icc_self
    (by rw [closure_Ioo zero_ne_one]) hpt

/-- Non-vacuity witness on $\mathbb{R}$ for
`EquicontinuousOn.exists_subseq_tendstoUniformlyOn_marked`: an equicontinuous sequence on $[0, 1]$
taking values in $[0, 1]$ admits a strictly monotone subsequence converging uniformly on $[0, 1]$
and preserving marked boundary values at $0$ and $1$. -/
theorem exists_subseq_tendstoUniformlyOn_marked_real :
    ∃ (F : ℕ → ℝ → ℝ) (h : ℝ → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ ContinuousOn h (Icc 0 1) ∧
      TendstoUniformlyOn (F ∘ φ) h atTop (Icc 0 1) ∧
      h 0 = 0 ∧ h 1 = 1 := by
  let F : ℕ → ℝ → ℝ := fun _ x ↦ x
  have heq : EquicontinuousOn F (Icc 0 1) := fun x _ U hU ↦ by
    filter_upwards [nhdsWithin_le_nhds (mem_nhds_left x hU)] with _ hy _ using hy
  have hmem : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1, F n z ∈ Icc (0 : ℝ) 1 := fun _ _ hz ↦ hz
  have hp0 : Tendsto (fun n ↦ F n 0) atTop (𝓝 (0 : ℝ)) := tendsto_const_nhds
  have hp1 : Tendsto (fun n ↦ F n 1) atTop (𝓝 (1 : ℝ)) := tendsto_const_nhds
  obtain ⟨h, φ, hφ, hcont, hunif, _, h0, h1, _⟩ :=
    heq.exists_subseq_tendstoUniformlyOn_marked_three isCompact_Icc isCompact_Icc
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩
      hmem hp0 hp1 hp1
  exact ⟨F, h, φ, hφ, hcont, hunif, h0, h1⟩

end Witnesses

end EquicontinuousOn
