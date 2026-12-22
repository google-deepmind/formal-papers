module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Analysis.Normed.Group.LocallyBounded

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Data.Nat.Nth
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# Normal Families, Fatou Sets, and Julia Sets of Holomorphic Maps

This module formalizes normal families on subsets of the complex plane, locally uniform divergence
to infinity, extended normality on domains and at points, and the Fatou and Julia sets of self-maps
$f : \mathbb{C} \to \mathbb{C}$. Building on `TauCeti.montel`, Cauchy derivative convergence, and
the open mapping theorem for nonconstant analytic functions, we prove Montel's local-boundedness
equivalence, Fatou openness and escape criteria, repelling periodic points in the Julia set,
backward/forward and complete invariance of the Fatou and Julia sets, iterate invariance under
proper entire maps and all complex polynomials, affine conjugacy equivariance, and the explicit
Fatou/Julia decompositions of constant maps and degree-$d$ monomials $z \mapsto z^d$ ($d \ge 2$).

## Main declarations
- `Dynamics.IsNormalFamilyOn`, `Dynamics.TendstoLocallyUniformlyCoboundedOn`,
  `Dynamics.IsExtendedNormalOn`, `Dynamics.IsExtendedNormalAt`: normal families in $\mathbb{C}$,
  locally uniform escape on compact sets, and extended normality on subsets and at points.
- `Dynamics.fatouSet`, `Dynamics.juliaSet`: the Fatou set $\mathcal{F}(f)$ and Julia set
  $\mathcal{J}(f) = \mathbb{C} \setminus \mathcal{F}(f)$ of $f : \mathbb{C} \to \mathbb{C}$.
- `Dynamics.isNormalFamilyOn_iff_isLocallyBoundedOn`, `Dynamics.isOpen_fatouSet`,
  `Dynamics.isClosed_juliaSet`, `Dynamics.subset_fatouSet_of_isLocallyBoundedOn`,
  `Dynamics.subset_fatouSet_of_mapsTo_bounded`,
  `Dynamics.subset_fatouSet_of_tendstoLocallyUniformlyCoboundedOn`,
  `Dynamics.mem_juliaSet_of_isPeriodicPt_of_one_lt_norm_deriv`: Montel's normality equivalence,
  topological complementary partition, Fatou sufficiency criteria, and repelling cycles in
  $\mathcal{J}(f)$.
- `Dynamics.preimage_fatouSet_subset`, `Dynamics.mapsTo_juliaSet`,
  `Dynamics.mapsTo_fatouSet_of_nonconstant`, `Dynamics.preimage_fatouSet_eq`,
  `Dynamics.preimage_juliaSet_eq`, `Dynamics.fatouSet_iterate`, `Dynamics.juliaSet_iterate`,
  `Dynamics.fatouSet_polynomial_iterate`, `Dynamics.juliaSet_polynomial_iterate`,
  `Dynamics.fatouSet_affine_conj`, `Dynamics.juliaSet_affine_conj`,
  `Dynamics.image_fatouSet_affine_conj`, `Dynamics.image_juliaSet_affine_conj`: complete invariance,
  iterate invariance, polynomial iterate invariance, and affine conjugacy equivariance.
- `Dynamics.fatouSet_const`, `Dynamics.juliaSet_const`, `Dynamics.juliaSet_pow`,
  `Dynamics.fatouSet_pow`: explicit Fatou and Julia sets for constant maps and monomials
  $z \mapsto z^d$ ($d \ge 2$), together with nontriviality witnesses.

## References

* Bishnu Hari Subedi, Ajaya Singh, *Dynamics on the Wandering Components of the Fatou Set of
  Three Transcendental Entire Functions and Their Composites*, arXiv:1803.09259 (2018) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Filter Metric Polynomial Set Topology

/-! ### Normal Families, Locally Uniform Escape, Extended Normality, and Fatou/Julia Sets -/

section Definitions

/-- A family $\mathcal{F}$ of maps $\mathbb{C} \to \mathbb{C}$ is normal on $U \subseteq \mathbb{C}$
if every sequence in $\mathcal{F}$ admits a strictly increasing subsequence converging locally
uniformly on $U$ to a map complex differentiable on $U$. -/
def IsNormalFamilyOn (ℱ : Set (ℂ → ℂ)) (U : Set ℂ) : Prop :=
  ∀ g : ℕ → ℂ → ℂ, (∀ n, g n ∈ ℱ) → ∃ (φ : ℕ → ℕ) (h : ℂ → ℂ),
    StrictMono φ ∧ DifferentiableOn ℂ h U ∧ TendstoLocallyUniformlyOn (fun k ↦ g (φ k)) h atTop U

/-- Definitional unfolding of `Dynamics.IsNormalFamilyOn`. -/
theorem isNormalFamilyOn_def (ℱ : Set (ℂ → ℂ)) (U : Set ℂ) :
    IsNormalFamilyOn ℱ U = ∀ g : ℕ → ℂ → ℂ, (∀ n, g n ∈ ℱ) → ∃ (φ : ℕ → ℕ) (h : ℂ → ℂ),
      StrictMono φ ∧ DifferentiableOn ℂ h U ∧
        TendstoLocallyUniformlyOn (fun k ↦ g (φ k)) h atTop U := rfl

/-- Unfolding characterization of `Dynamics.IsNormalFamilyOn`. -/
@[simp, grind =]
theorem isNormalFamilyOn_iff {ℱ : Set (ℂ → ℂ)} {U : Set ℂ} :
    IsNormalFamilyOn ℱ U ↔ ∀ g : ℕ → ℂ → ℂ, (∀ n, g n ∈ ℱ) → ∃ (φ : ℕ → ℕ) (h : ℂ → ℂ),
      StrictMono φ ∧ DifferentiableOn ℂ h U ∧
        TendstoLocallyUniformlyOn (fun k ↦ g (φ k)) h atTop U := Iff.rfl

/-- Normality of a family on $U$ restricts to subsets $V \subseteq U$. -/
theorem IsNormalFamilyOn.mono {ℱ : Set (ℂ → ℂ)} {U V : Set ℂ}
    (hℱ : IsNormalFamilyOn ℱ U) (hVU : V ⊆ U) : IsNormalFamilyOn ℱ V := fun g hg ↦
  let ⟨φ, h, hφ, hh_diff, hh_conv⟩ := hℱ g hg
  ⟨φ, h, hφ, hh_diff.mono hVU, hh_conv.mono hVU⟩

/-- Normality on $U$ passes to subfamilies $\mathcal{G} \subseteq \mathcal{F}$. -/
theorem IsNormalFamilyOn.mono_family {ℱ 𝒢 : Set (ℂ → ℂ)} {U : Set ℂ}
    (hℱ : IsNormalFamilyOn ℱ U) (h𝒢ℱ : 𝒢 ⊆ ℱ) : IsNormalFamilyOn 𝒢 U :=
  fun g hg ↦ hℱ g fun n ↦ h𝒢ℱ (hg n)

/-- A sequence $(g_k)_{k \in \mathbb{N}}$ of maps $\mathbb{C} \to \mathbb{C}$ diverges locally
uniformly to $\infty$ on $U \subseteq \mathbb{C}$ if on every compact $K \subseteq U$ and for every
$M \in \mathbb{R}$, eventually $M \le \lVert g_k(z) \rVert$ for all $z \in K$. -/
def TendstoLocallyUniformlyCoboundedOn (g : ℕ → ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∀ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K, M ≤ ‖g k z‖

/-- Definitional unfolding of `Dynamics.TendstoLocallyUniformlyCoboundedOn`. -/
theorem tendstoLocallyUniformlyCoboundedOn_def (g : ℕ → ℂ → ℂ) (U : Set ℂ) :
    TendstoLocallyUniformlyCoboundedOn g U =
      ∀ K ⊆ U, IsCompact K → ∀ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K, M ≤ ‖g k z‖ := rfl

/-- Unfolding characterization of `Dynamics.TendstoLocallyUniformlyCoboundedOn`. -/
@[simp, grind =]
theorem tendstoLocallyUniformlyCoboundedOn_iff {g : ℕ → ℂ → ℂ} {U : Set ℂ} :
    TendstoLocallyUniformlyCoboundedOn g U ↔
      ∀ K ⊆ U, IsCompact K → ∀ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K, M ≤ ‖g k z‖ := Iff.rfl

/-- Locally uniform divergence to $\infty$ is inherited by subsets $V \subseteq U$. -/
theorem TendstoLocallyUniformlyCoboundedOn.mono {g : ℕ → ℂ → ℂ} {U V : Set ℂ}
    (hg : TendstoLocallyUniformlyCoboundedOn g U) (hVU : V ⊆ U) :
    TendstoLocallyUniformlyCoboundedOn g V := fun K hKV hK M ↦ hg K (hKV.trans hVU) hK M

/-- Locally uniform divergence to $\infty$ is preserved along strictly increasing subsequences. -/
theorem TendstoLocallyUniformlyCoboundedOn.comp_strictMono {g : ℕ → ℂ → ℂ} {U : Set ℂ}
    (hg : TendstoLocallyUniformlyCoboundedOn g U) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoLocallyUniformlyCoboundedOn (fun k ↦ g (φ k)) U :=
  fun K hKU hK M ↦ hφ.tendsto_atTop.eventually (hg K hKU hK M)

/-- A family $\mathcal{F}$ of maps $\mathbb{C} \to \mathbb{C}$ is extended-normal on
$U \subseteq \mathbb{C}$ if every sequence in $\mathcal{F}$ admits a strictly increasing subsequence
that either converges locally uniformly on $U$ to a map complex differentiable on $U$ or diverges
locally uniformly to $\infty$ on $U$. -/
def IsExtendedNormalOn (ℱ : Set (ℂ → ℂ)) (U : Set ℂ) : Prop :=
  ∀ g : ℕ → ℂ → ℂ, (∀ n, g n ∈ ℱ) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ((∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧
        TendstoLocallyUniformlyOn (fun k ↦ g (φ k)) h atTop U) ∨
      TendstoLocallyUniformlyCoboundedOn (fun k ↦ g (φ k)) U)

/-- Definitional unfolding of `Dynamics.IsExtendedNormalOn`. -/
theorem isExtendedNormalOn_def (ℱ : Set (ℂ → ℂ)) (U : Set ℂ) :
    IsExtendedNormalOn ℱ U = ∀ g : ℕ → ℂ → ℂ, (∀ n, g n ∈ ℱ) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧
          TendstoLocallyUniformlyOn (fun k ↦ g (φ k)) h atTop U) ∨
        TendstoLocallyUniformlyCoboundedOn (fun k ↦ g (φ k)) U) := rfl

/-- Unfolding characterization of `Dynamics.IsExtendedNormalOn`. -/
@[simp, grind =]
theorem isExtendedNormalOn_iff {ℱ : Set (ℂ → ℂ)} {U : Set ℂ} :
    IsExtendedNormalOn ℱ U ↔ ∀ g : ℕ → ℂ → ℂ, (∀ n, g n ∈ ℱ) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧
          TendstoLocallyUniformlyOn (fun k ↦ g (φ k)) h atTop U) ∨
        TendstoLocallyUniformlyCoboundedOn (fun k ↦ g (φ k)) U) := Iff.rfl

/-- Every family normal on $U$ in the finite plane is extended-normal on $U$. -/
theorem IsNormalFamilyOn.isExtendedNormalOn {ℱ : Set (ℂ → ℂ)} {U : Set ℂ}
    (hℱ : IsNormalFamilyOn ℱ U) : IsExtendedNormalOn ℱ U := fun g hg ↦
  let ⟨φ, h, hφ, hh_diff, hh_conv⟩ := hℱ g hg
  ⟨φ, hφ, Or.inl ⟨h, hh_diff, hh_conv⟩⟩

/-- Extended normality on $U$ restricts to subsets $V \subseteq U$. -/
theorem IsExtendedNormalOn.mono {ℱ : Set (ℂ → ℂ)} {U V : Set ℂ}
    (hℱ : IsExtendedNormalOn ℱ U) (hVU : V ⊆ U) : IsExtendedNormalOn ℱ V := by
  intro g hg
  obtain ⟨φ, hφ, ⟨h, hh_diff, hh_conv⟩ | hesc⟩ := hℱ g hg
  · exact ⟨φ, hφ, Or.inl ⟨h, hh_diff.mono hVU, hh_conv.mono hVU⟩⟩
  · exact ⟨φ, hφ, Or.inr (hesc.mono hVU)⟩

/-- Extended normality on $U$ passes to subfamilies $\mathcal{G} \subseteq \mathcal{F}$. -/
theorem IsExtendedNormalOn.mono_family {ℱ 𝒢 : Set (ℂ → ℂ)} {U : Set ℂ}
    (hℱ : IsExtendedNormalOn ℱ U) (h𝒢ℱ : 𝒢 ⊆ ℱ) : IsExtendedNormalOn 𝒢 U :=
  fun g hg ↦ hℱ g fun n ↦ h𝒢ℱ (hg n)

/-- A family $\mathcal{F}$ of maps $\mathbb{C} \to \mathbb{C}$ is extended-normal at
$z_0 \in \mathbb{C}$ if there exists a connected open neighborhood $V \subseteq \mathbb{C}$ of $z_0$
on which $\mathcal{F}$ is extended-normal. -/
def IsExtendedNormalAt (ℱ : Set (ℂ → ℂ)) (z₀ : ℂ) : Prop :=
  ∃ V : Set ℂ, IsOpen V ∧ IsConnected V ∧ z₀ ∈ V ∧ IsExtendedNormalOn ℱ V

/-- Definitional unfolding of `Dynamics.IsExtendedNormalAt`. -/
theorem isExtendedNormalAt_def (ℱ : Set (ℂ → ℂ)) (z₀ : ℂ) :
    IsExtendedNormalAt ℱ z₀ =
      ∃ V : Set ℂ, IsOpen V ∧ IsConnected V ∧ z₀ ∈ V ∧ IsExtendedNormalOn ℱ V := rfl

/-- Unfolding characterization of `Dynamics.IsExtendedNormalAt`. -/
@[simp, grind =]
theorem isExtendedNormalAt_iff {ℱ : Set (ℂ → ℂ)} {z₀ : ℂ} :
    IsExtendedNormalAt ℱ z₀ ↔
      ∃ V : Set ℂ, IsOpen V ∧ IsConnected V ∧ z₀ ∈ V ∧ IsExtendedNormalOn ℱ V := Iff.rfl

/-- Extended normality at $z_0$ passes to subfamilies $\mathcal{G} \subseteq \mathcal{F}$. -/
theorem IsExtendedNormalAt.mono_family {ℱ 𝒢 : Set (ℂ → ℂ)} {z₀ : ℂ}
    (hℱ : IsExtendedNormalAt ℱ z₀) (h𝒢ℱ : 𝒢 ⊆ ℱ) : IsExtendedNormalAt 𝒢 z₀ :=
  let ⟨V, hVo, hVc, hz₀, hVext⟩ := hℱ
  ⟨V, hVo, hVc, hz₀, hVext.mono_family h𝒢ℱ⟩

/-- The Fatou set $\mathcal{F}(f)$ of $f : \mathbb{C} \to \mathbb{C}$, consisting of all points
$z_0 \in \mathbb{C}$ at which the iterate family $\{f^{[n]} \mid n \in \mathbb{N}\}$ is
extended-normal. -/
def fatouSet (f : ℂ → ℂ) : Set ℂ :=
  {z₀ : ℂ | IsExtendedNormalAt (Set.range fun n : ℕ ↦ f^[n]) z₀}

/-- Definitional unfolding of `Dynamics.fatouSet`. -/
theorem fatouSet_def (f : ℂ → ℂ) :
    fatouSet f = {z₀ : ℂ | IsExtendedNormalAt (Set.range fun n : ℕ ↦ f^[n]) z₀} := rfl

/-- Membership characterization for `Dynamics.fatouSet`. -/
@[simp, grind =]
theorem mem_fatouSet_iff {f : ℂ → ℂ} {z₀ : ℂ} :
    z₀ ∈ fatouSet f ↔ IsExtendedNormalAt (Set.range fun n : ℕ ↦ f^[n]) z₀ := Iff.rfl

/-- The Julia set $\mathcal{J}(f) := \mathbb{C} \setminus \mathcal{F}(f)$ of
$f : \mathbb{C} \to \mathbb{C}$, defined as the complement of its Fatou set. -/
def juliaSet (f : ℂ → ℂ) : Set ℂ := (fatouSet f)ᶜ

/-- Definitional unfolding of `Dynamics.juliaSet`. -/
theorem juliaSet_def (f : ℂ → ℂ) : juliaSet f = (fatouSet f)ᶜ := rfl

/-- Membership characterization for `Dynamics.juliaSet`. -/
@[simp, grind =]
theorem mem_juliaSet_iff {f : ℂ → ℂ} {z₀ : ℂ} : z₀ ∈ juliaSet f ↔ z₀ ∉ fatouSet f := Iff.rfl

/-- The complement of the Fatou set $\mathcal{F}(f)$ is the Julia set $\mathcal{J}(f)$. -/
@[simp]
theorem compl_fatouSet (f : ℂ → ℂ) : (fatouSet f)ᶜ = juliaSet f := rfl

/-- The complement of the Julia set $\mathcal{J}(f)$ is the Fatou set $\mathcal{F}(f)$. -/
@[simp]
theorem compl_juliaSet (f : ℂ → ℂ) : (juliaSet f)ᶜ = fatouSet f := compl_compl (fatouSet f)

end Definitions

/-! ### Private Combinatorial and Analytic Helpers -/

section PrivateHelpers

private lemma isConnected_ball_complex (z₀ : ℂ) {r : ℝ} (hr : 0 < r) : IsConnected (ball z₀ r) :=
  (convex_ball z₀ r).isConnected ⟨z₀, mem_ball_self hr⟩

private lemma tendstoLocallyUniformlyOn_const (f : ℂ → ℂ) (U : Set ℂ) :
    TendstoLocallyUniformlyOn (fun _ : ℕ ↦ f) f atTop U :=
  (show TendstoUniformlyOn (fun _ : ℕ ↦ f) f atTop U from
    fun _ hu ↦ Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hu).tendstoLocallyUniformlyOn

private lemma exists_const_or_strictMono_comp (k : ℕ → ℕ) :
    (∃ N : ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, k (φ j) = N) ∨
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (k ∘ φ) := by
  classical
  by_cases hfin : (Set.range k).Finite
  · left
    have : Finite (Set.range k) := hfin
    obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber (fun n ↦ (⟨k n, ⟨n, rfl⟩⟩ : Set.range k))
    have hinf : {n : ℕ | k n = y.val}.Infinite :=
      (Set.infinite_coe_iff.mp hy).mono fun _ hn ↦ congrArg Subtype.val (mem_singleton_iff.mp hn)
    exact ⟨y.val, Nat.nth (fun n ↦ k n = y.val), Nat.nth_strictMono hinf,
      fun j ↦ Nat.nth_mem_of_infinite hinf j⟩
  · right
    have hinf : (Set.range k).Infinite := Set.not_finite.mp hfin
    have hchoose : ∀ M : ℕ, ∃ j > M, k M < k j := fun M ↦ by
      obtain ⟨y, ⟨j, rfl⟩, hy⟩ := hinf.exists_gt (Finset.sup (Finset.range (M + 1)) k)
      refine ⟨j, ?_, (Finset.le_sup (f := k) (Finset.mem_range.mpr (Nat.lt_succ_self M))).trans_lt
        hy⟩
      by_contra hle
      exact hy.not_ge
        (Finset.le_sup (f := k) (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle))))
    choose next hnext_gt hnext_k using hchoose
    let φ : ℕ → ℕ := fun j ↦ next^[j] 0
    refine ⟨φ, strictMono_nat_of_lt_succ fun j ↦ ?_, strictMono_nat_of_lt_succ fun j ↦ ?_⟩
    · simpa [φ, Function.iterate_succ_apply'] using hnext_gt (φ j)
    · simpa [φ, Function.iterate_succ_apply'] using hnext_k (φ j)

private lemma isExtendedNormalOn_of_escape {f : ℂ → ℂ} {U : Set ℂ} (hf : Differentiable ℂ f)
    (hesc : TendstoLocallyUniformlyCoboundedOn (fun n : ℕ ↦ f^[n]) U) :
    IsExtendedNormalOn (Set.range fun n : ℕ ↦ f^[n]) U := by
  intro g hg
  choose k hk using hg
  rcases exists_const_or_strictMono_comp k with ⟨N, φ, hφ, hconst⟩ | ⟨φ, hφ, hkφ⟩
  · refine ⟨φ, hφ, Or.inl ⟨f^[N], (hf.iterate N).differentiableOn, ?_⟩⟩
    refine (tendstoLocallyUniformlyOn_const (f^[N]) U).congr fun j z _ ↦ ?_
    have hgk : f^[k (φ j)] = g (φ j) := hk (φ j)
    rw [← hgk, hconst j]
  · refine ⟨φ, hφ, Or.inr fun K hKU hK M ↦ ?_⟩
    filter_upwards [(hesc.comp_strictMono hkφ) K hKU hK M] with j hj z hz
    have hgk : f^[k (φ j)] = g (φ j) := hk (φ j)
    change M ≤ ‖g (φ j) z‖; rw [← hgk]; exact hj z hz

private lemma exists_strictMono_mod_eq {m : ℕ} (hm : 0 < m) (k : ℕ → ℕ) :
    ∃ r < m, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i, k (ψ i) = m * (k (ψ i) / m) + r := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨r, hr⟩ := Finite.exists_infinite_fiber (fun j : ℕ ↦ (⟨k j % m, Nat.mod_lt _ hm⟩ : Fin m))
  have hinf : {j : ℕ | k j % m = r.val}.Infinite := by
    refine (Set.infinite_coe_iff.mp hr).mono fun j hj ↦ ?_
    have hj' : (⟨k j % m, Nat.mod_lt _ hm⟩ : Fin m) = r := hj
    exact congrArg Fin.val hj'
  let ψ : ℕ → ℕ := Nat.nth (fun j ↦ k j % m = r.val)
  refine ⟨r.val, r.isLt, ψ, Nat.nth_strictMono hinf, fun i ↦ ?_⟩
  have hmod : k (ψ i) % m = r.val := Nat.nth_mem_of_infinite hinf i
  have hdiv := Nat.div_add_mod (k (ψ i)) m
  omega

private lemma continuous_comp_tendstoLocallyUniformlyOn {G : ℕ → ℂ → ℂ} {h f : ℂ → ℂ} {V : Set ℂ}
    (hf : Continuous f) (hGh : TendstoLocallyUniformlyOn G h atTop V) (hh_cont : ContinuousOn h V) :
    TendstoLocallyUniformlyOn (fun n ↦ f ∘ G n) (f ∘ h) atTop V := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto] at hGh ⊢
  intro z hz
  have h1 : Tendsto (fun y : ℕ × ℂ ↦ h y.2) (atTop ×ˢ 𝓝[V] z) (𝓝 (h z)) :=
    (hh_cont z hz).tendsto.comp tendsto_snd
  have h2 : Tendsto (fun y : ℕ × ℂ ↦ dist (h y.2) (G y.1 y.2)) (atTop ×ˢ 𝓝[V] z) (𝓝 0) :=
    tendsto_uniformity_iff_dist_tendsto_zero.mp (hGh z hz)
  have hG_lim : Tendsto (fun y : ℕ × ℂ ↦ G y.1 y.2) (atTop ×ˢ 𝓝[V] z) (𝓝 (h z)) := by
    rw [Metric.tendsto_nhds] at h1 ⊢
    intro ε hε
    filter_upwards [h1 (ε / 2) (half_pos hε),
      (Metric.tendsto_nhds.mp h2) (ε / 2) (half_pos hε)] with y hy1 hy2
    calc
      dist (G y.1 y.2) (h z) ≤ dist (G y.1 y.2) (h y.2) + dist (h y.2) (h z) := dist_triangle _ _ _
      _ = dist (h y.2) (G y.1 y.2) + dist (h y.2) (h z) := by rw [dist_comm (G y.1 y.2)]
      _ < ε / 2 + ε / 2 := add_lt_add (by simpa using hy2) hy1
      _ = ε := add_halves ε
  exact ((hf.tendsto (h z) |>.comp h1).prodMk_nhds (hf.tendsto (h z) |>.comp hG_lim)).mono_right
    (nhds_le_uniformity (f (h z)))

private lemma cobounded_comp_tendstoLocallyUniformlyCoboundedOn {G : ℕ → ℂ → ℂ} {F : ℂ → ℂ}
    {V : Set ℂ} (hF : Tendsto F (Bornology.cobounded ℂ) (Bornology.cobounded ℂ))
    (hG : TendstoLocallyUniformlyCoboundedOn G V) :
    TendstoLocallyUniformlyCoboundedOn (fun n ↦ F ∘ G n) V := by
  have hF_norm : Tendsto (fun w : ℂ ↦ ‖F w‖) (Bornology.cobounded ℂ) atTop :=
    tendsto_norm_atTop_iff_cobounded.mpr hF
  intro K hKV hK M
  obtain ⟨R, -, hR⟩ :=
    (hasBasis_cobounded_compl_ball (0 : ℂ)).eventually_iff.mp ((tendsto_atTop.mp hF_norm) M)
  filter_upwards [hG K hKV hK R] with k hk z hz
  exact hR (by simpa [mem_ball, dist_zero_right, not_lt] using hk z hz)

private lemma tendsto_atTop_pow_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun k : ℕ ↦ d ^ k) atTop atTop :=
  Filter.tendsto_atTop.mpr fun N ↦ Filter.eventually_atTop.mpr
    ⟨N, fun k hk ↦ hk.trans (Nat.lt_pow_self (by omega : 1 < d)).le⟩

end PrivateHelpers

/-! ### Montel Equivalence, Fatou Sufficiency Criteria, and Repelling Cycles -/

section MontelAndFatouCriteria

/-- **Montel's normality equivalence**: on an open set
$U \subseteq \mathbb{C}$, a family $\mathcal{F}$ of holomorphic maps is normal on $U$ if and only if
it is locally bounded on $U$. -/
theorem isNormalFamilyOn_iff_isLocallyBoundedOn {ℱ : Set (ℂ → ℂ)} {U : Set ℂ} (hU : IsOpen U)
    (hℱ : ∀ f ∈ ℱ, DifferentiableOn ℂ f U) :
    IsNormalFamilyOn ℱ U ↔ TauCeti.IsLocallyBoundedOn (fun f : ℱ ↦ (f : ℂ → ℂ)) U := by
  constructor
  · intro hnorm
    rw [TauCeti.isLocallyBoundedOn_def]
    intro K hKU hK
    by_contra hnot; push Not at hnot
    choose f_sub z_sub hz_sub hgt using fun n : ℕ ↦ hnot n
    obtain ⟨φ, h, hφ, hh_diff, hh_conv⟩ :=
        hnorm (fun n ↦ (f_sub n : ℂ → ℂ)) fun n ↦ (f_sub n).property
    have hK_unif : TendstoUniformlyOn (fun k ↦ (f_sub (φ k) : ℂ → ℂ)) h atTop K :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hh_conv K hKU hK
    obtain ⟨C, hC⟩ := (hK.image_of_continuousOn
      (continuous_norm.comp_continuousOn (hh_diff.continuousOn.mono hKU))).bddAbove
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp hK_unif) 1 zero_lt_one)
    obtain ⟨M, hM⟩ := exists_nat_gt (C + 1)
    let j : ℕ := max N M
    have hdist : dist (h (z_sub (φ j))) ((f_sub (φ j) : ℂ → ℂ) (z_sub (φ j))) < 1 :=
      hN j (le_max_left N M) (z_sub (φ j)) (hz_sub (φ j))
    have hsub : ‖(f_sub (φ j) : ℂ → ℂ) (z_sub (φ j))‖ - ‖h (z_sub (φ j))‖ ≤
        dist (h (z_sub (φ j))) ((f_sub (φ j) : ℂ → ℂ) (z_sub (φ j))) := by
      rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le _ _
    have hCj : ‖h (z_sub (φ j))‖ ≤ C := hC (mem_image_of_mem _ (hz_sub (φ j)))
    have hφj : (M : ℝ) ≤ (φ j : ℝ) := by exact_mod_cast (le_max_right N M).trans (hφ.id_le j)
    linarith [hgt (φ j)]
  · intro hbdd g hg
    exact TauCeti.montel hU (fun n ↦ hℱ (g n) (hg n))
      (by simpa using hbdd.comp (fun n : ℕ ↦ (⟨g n, hg n⟩ : ℱ)))

/-- The Fatou set $\mathcal{F}(f)$ is open in $\mathbb{C}$. -/
theorem isOpen_fatouSet (f : ℂ → ℂ) : IsOpen (fatouSet f) :=
  isOpen_iff_forall_mem_open.mpr fun _ ⟨V, hVo, hVc, hz₀V, hVext⟩ ↦
    ⟨V, fun _ hw ↦ ⟨V, hVo, hVc, hw, hVext⟩, hVo, hz₀V⟩

/-- The Julia set $\mathcal{J}(f)$ is closed in $\mathbb{C}$. -/
theorem isClosed_juliaSet (f : ℂ → ℂ) : IsClosed (juliaSet f) := (isOpen_fatouSet f).isClosed_compl

/-- The Fatou set $\mathcal{F}(f)$ and Julia set $\mathcal{J}(f)$ are disjoint. -/
theorem disjoint_fatouSet_juliaSet (f : ℂ → ℂ) : Disjoint (fatouSet f) (juliaSet f) :=
  disjoint_compl_right

/-- The Fatou set $\mathcal{F}(f)$ and Julia set $\mathcal{J}(f)$ partition $\mathbb{C}$. -/
@[simp]
theorem fatouSet_union_juliaSet (f : ℂ → ℂ) : fatouSet f ∪ juliaSet f = Set.univ :=
  union_compl_self (fatouSet f)

/-- **Local-boundedness Fatou criterion**: if
$f : \mathbb{C} \to \mathbb{C}$ is entire, $U \subseteq \mathbb{C}$ is open, and $(f^{[n]})$ is
locally bounded on $U$, then $U \subseteq \mathcal{F}(f)$. -/
theorem subset_fatouSet_of_isLocallyBoundedOn {f : ℂ → ℂ} {U : Set ℂ} (hf : Differentiable ℂ f)
    (hU : IsOpen U) (hbdd : TauCeti.IsLocallyBoundedOn (fun n : ℕ ↦ f^[n]) U) :
    U ⊆ fatouSet f := by
  have hnormU : IsNormalFamilyOn (Set.range fun n : ℕ ↦ f^[n]) U := by
    rw [isNormalFamilyOn_iff_isLocallyBoundedOn hU]
    · rw [TauCeti.isLocallyBoundedOn_def] at hbdd ⊢
      intro K hKU hK
      obtain ⟨C, hC⟩ := hbdd K hKU hK
      exact ⟨C, by rintro ⟨_, ⟨n, rfl⟩⟩ z hz; exact hC n z hz⟩
    · rintro _ ⟨n, rfl⟩; exact (hf.iterate n).differentiableOn
  intro z₀ hz₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  exact ⟨ball z₀ r, isOpen_ball, isConnected_ball_complex z₀ hr, mem_ball_self hr,
    (hnormU.mono hball).isExtendedNormalOn⟩

/-- **Bounded-image Fatou criterion**: if
$f : \mathbb{C} \to \mathbb{C}$ is entire, $U \subseteq \mathbb{C}$ is open, and every iterate maps
$U$ into a fixed bounded set $B \subseteq \mathbb{C}$, then $U \subseteq \mathcal{F}(f)$. -/
theorem subset_fatouSet_of_mapsTo_bounded {f : ℂ → ℂ} {U B : Set ℂ} (hf : Differentiable ℂ f)
    (hU : IsOpen U) (hB : Bornology.IsBounded B) (hmaps : ∀ n : ℕ, MapsTo (f^[n]) U B) :
    U ⊆ fatouSet f := by
  obtain ⟨C, hC⟩ := hB.subset_closedBall 0
  refine subset_fatouSet_of_isLocallyBoundedOn hf hU
    (TauCeti.isLocallyBoundedOn_of_forall_norm_le (C := C) fun n z hz ↦ ?_)
  simpa [mem_closedBall, dist_zero_right] using hC (hmaps n hz)

/-- **Locally uniform escape Fatou criterion**: if
$f : \mathbb{C} \to \mathbb{C}$ is entire, $U \subseteq \mathbb{C}$ is open, and $(f^{[n]})$
diverges locally uniformly to $\infty$ on $U$, then $U \subseteq \mathcal{F}(f)$. -/
theorem subset_fatouSet_of_tendstoLocallyUniformlyCoboundedOn {f : ℂ → ℂ} {U : Set ℂ}
    (hf : Differentiable ℂ f) (hU : IsOpen U)
    (hesc : TendstoLocallyUniformlyCoboundedOn (fun n : ℕ ↦ f^[n]) U) : U ⊆ fatouSet f := by
  have hextU := isExtendedNormalOn_of_escape hf hesc
  intro z₀ hz₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  exact ⟨ball z₀ r, isOpen_ball, isConnected_ball_complex z₀ hr, mem_ball_self hr,
    hextU.mono hball⟩

private lemma deriv_iterate_mul_of_isPeriodicPt {f : ℂ → ℂ} {p : ℕ} {z₀ : ℂ}
    (hf : Differentiable ℂ f) (hper : Function.IsPeriodicPt f p z₀) (m : ℕ) :
    deriv (f^[p * m]) z₀ = (deriv (f^[p]) z₀) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : f^[p * (m + 1)] = f^[p] ∘ f^[p * m] := by
      rw [Nat.mul_succ, add_comm, Function.iterate_add]
    have hfix : (f^[p * m]) z₀ = z₀ := by rw [mul_comm, Function.iterate_mul]; exact hper.iterate m
    have hdiff_p : DifferentiableAt ℂ (f^[p]) ((f^[p * m]) z₀) := by
      rw [hfix]; exact (hf.iterate p) z₀
    rw [hstep, deriv_comp z₀ hdiff_p ((hf.iterate (p * m)) z₀), hfix, ih, pow_succ']

/-- **Repelling periodic points lie in the Julia set**: if $f : \mathbb{C} \to \mathbb{C}$ is
entire, $p \ge 1$, $f^{[p]}(z_0) = z_0$, and $1 < \lVert (f^{[p]})'(z_0) \rVert$, then
$z_0 \in \mathcal{J}(f)$. -/
theorem mem_juliaSet_of_isPeriodicPt_of_one_lt_norm_deriv {f : ℂ → ℂ} {p : ℕ} {z₀ : ℂ}
    (hf : Differentiable ℂ f) (hp : 0 < p) (hper : Function.IsPeriodicPt f p z₀)
    (hrep : 1 < ‖deriv (f^[p]) z₀‖) : z₀ ∈ juliaSet f := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rintro ⟨V, hVo, _, hz₀V, hVext⟩
  let g : ℕ → ℂ → ℂ := fun m ↦ f^[(p' + 1) * m]
  obtain ⟨φ, hφ, ⟨h, _, hh_conv⟩ | hesc⟩ := hVext g fun m ↦ ⟨(p' + 1) * m, rfl⟩
  · have hderiv_conv : TendstoLocallyUniformlyOn (fun k ↦ deriv (g (φ k))) (deriv h) atTop V :=
      hh_conv.deriv (Eventually.of_forall fun k ↦ (hf.iterate ((p' + 1) * φ k)).differentiableOn)
        hVo
    have hpt_top : Tendsto (fun k ↦ ‖deriv (g (φ k)) z₀‖) atTop atTop := by
      have heq : (fun k ↦ ‖deriv (g (φ k)) z₀‖) = fun k ↦ ‖deriv (f^[p' + 1]) z₀‖ ^ φ k := by
        funext k; simp [g, deriv_iterate_mul_of_isPeriodicPt hf hper (φ k)]
      rw [heq]
      exact (tendsto_pow_atTop_atTop_of_one_lt hrep).comp hφ.tendsto_atTop
    exact not_tendsto_nhds_of_tendsto_atTop hpt_top _ (hderiv_conv.tendsto_at hz₀V).norm
  · obtain ⟨k, hk⟩ :=
      (hesc {z₀} (singleton_subset_iff.mpr hz₀V) isCompact_singleton (‖z₀‖ + 1)).exists
    have hle : ‖z₀‖ + 1 ≤ ‖g (φ k) z₀‖ := hk z₀ (mem_singleton z₀)
    have hfix : g (φ k) z₀ = z₀ := by
      dsimp [g]; rw [mul_comm, Function.iterate_mul]; exact hper.iterate (φ k)
    rw [hfix] at hle; linarith

end MontelAndFatouCriteria

/-! ### Complete Invariance, Iterate Invariance, Affine Conjugacy, and Model Calculations -/

section InvarianceAndExamples

/-- **Backward invariance of the Fatou set**: for every entire map
$f : \mathbb{C} \to \mathbb{C}$, $f^{-1}(\mathcal{F}(f)) \subseteq \mathcal{F}(f)$. -/
theorem preimage_fatouSet_subset {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    f ⁻¹' fatouSet f ⊆ fatouSet f := by
  intro z₀ ⟨W, hWo, _, hfz₀W, hWext⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hWo.preimage hf.continuous) z₀ hfz₀W
  let B : Set ℂ := ball z₀ r
  have hmaps : MapsTo f B W := fun z hz ↦ hball hz
  refine ⟨B, isOpen_ball, isConnected_ball_complex z₀ hr, mem_ball_self hr, fun g hg ↦ ?_⟩
  choose k hk using hg
  by_cases hk0 : {j : ℕ | k j = 0}.Infinite
  · classical
    let φ : ℕ → ℕ := Nat.nth (fun j ↦ k j = 0)
    refine ⟨φ, Nat.nth_strictMono hk0, Or.inl ⟨id, differentiableOn_id, ?_⟩⟩
    refine (tendstoLocallyUniformlyOn_const id B).congr fun j z _ ↦ ?_
    have hj0 : k (φ j) = 0 := Nat.nth_mem_of_infinite hk0 j
    have hgk : f^[k (φ j)] = g (φ j) := hk (φ j)
    rw [← hgk, hj0, Function.iterate_zero]
  · have hfin0 : {j : ℕ | k j = 0}.Finite := Set.not_infinite.mp hk0
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ j ≥ N, 0 < k j := by
      by_cases hne : {j : ℕ | k j = 0}.Nonempty
      · refine ⟨Finset.max' hfin0.toFinset (hfin0.toFinset_nonempty.mpr hne) + 1, fun j hj ↦ ?_⟩
        by_contra hle
        exact (Nat.lt_succ_of_le (Finset.le_max' _ j
          (hfin0.mem_toFinset.mpr (Nat.eq_zero_of_le_zero (not_lt.mp hle))))).not_ge hj
      · exact ⟨0, fun j _ ↦ Nat.pos_of_ne_zero fun h0 ↦ hne ⟨j, h0⟩⟩
    let m : ℕ → ℕ := fun j ↦ k (j + N) - 1
    obtain ⟨ψ, hψ, ⟨h, hh_diff, hh_conv⟩ | hesc⟩ :=
      hWext (fun j ↦ f^[m j]) (fun j ↦ ⟨m j, rfl⟩)
    · let φ : ℕ → ℕ := fun l ↦ ψ l + N
      refine ⟨φ, fun a b hab ↦ Nat.add_lt_add_right (hψ hab) N,
        Or.inl ⟨h ∘ f, hh_diff.comp hf.differentiableOn hmaps, ?_⟩⟩
      refine (hh_conv.comp f hmaps hf.continuous.continuousOn).congr fun l z _ ↦ ?_
      have hm_eq : m (ψ l) + 1 = k (φ l) :=
        Nat.sub_add_cancel (hN (ψ l + N) (Nat.le_add_left N (ψ l)))
      have hgk : f^[k (φ l)] = g (φ l) := hk (φ l)
      change f^[m (ψ l)] (f z) = g (φ l) z
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, hm_eq, hgk]
    · let φ : ℕ → ℕ := fun l ↦ ψ l + N
      refine ⟨φ, fun a b hab ↦ Nat.add_lt_add_right (hψ hab) N, Or.inr fun K hKB hK M ↦ ?_⟩
      filter_upwards [hesc (f '' K) (image_subset_iff.mpr (hKB.trans hball))
        (hK.image hf.continuous) M] with l hl z hz
      have hm_eq : m (ψ l) + 1 = k (φ l) :=
        Nat.sub_add_cancel (hN (ψ l + N) (Nat.le_add_left N (ψ l)))
      have hgk : f^[k (φ l)] = g (φ l) := hk (φ l)
      have hval : g (φ l) z = f^[m (ψ l)] (f z) := by
        rw [← hgk, ← hm_eq, Function.iterate_succ_apply]
      change M ≤ ‖g (φ l) z‖; rw [hval]; exact hl (f z) (mem_image_of_mem f hz)

/-- **Forward invariance of the Julia set**: for every entire map
$f : \mathbb{C} \to \mathbb{C}$, $f(\mathcal{J}(f)) \subseteq \mathcal{J}(f)$. -/
theorem mapsTo_juliaSet {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    MapsTo f (juliaSet f) (juliaSet f) :=
  fun _ hz hfz ↦ hz (preimage_fatouSet_subset hf hfz)

private lemma descend_locallyUniform_of_openMap {f : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} {V : Set ℂ}
    (hf : Differentiable ℂ f) (hopen : IsOpenMap f) (hsub : closedBall z₀ r ⊆ V) (hV : IsOpen V)
    {G : ℕ → ℂ → ℂ} {h : ℂ → ℂ} (hG_diff : ∀ k, Differentiable ℂ (G k))
    (hconv : TendstoLocallyUniformlyOn (fun k ↦ G k ∘ f) h atTop V) :
    ∃ htilde : ℂ → ℂ, DifferentiableOn ℂ htilde (f '' ball z₀ r) ∧
      TendstoLocallyUniformlyOn G htilde atTop (f '' ball z₀ r) := by
  classical
  let W : Set ℂ := f '' ball z₀ r
  have hW_open : IsOpen W := hopen (ball z₀ r) isOpen_ball
  have hfiber : ∀ z₁ ∈ V, ∀ z₂ ∈ V, f z₁ = f z₂ → h z₁ = h z₂ := fun z₁ hz₁ z₂ hz₂ hfz ↦ by
    have hl₁ := hconv.tendsto_at hz₁
    have heq : (fun k ↦ (G k ∘ f) z₁) = fun k ↦ (G k ∘ f) z₂ := by
      funext k; simp [Function.comp_apply, hfz]
    rw [heq] at hl₁; exact tendsto_nhds_unique hl₁ (hconv.tendsto_at hz₂)
  let htilde : ℂ → ℂ := fun w ↦ if hw : ∃ z ∈ ball z₀ r, f z = w then h hw.choose else 0
  have hhtilde_eq : ∀ z ∈ closedBall z₀ r, f z ∈ W → htilde (f z) = h z := fun z hz hw ↦ by
    have hex : ∃ z' ∈ ball z₀ r, f z' = f z := by simpa [W] using hw
    have hdite : htilde (f z) = h hex.choose := by dsimp only [htilde]; split_ifs; rfl
    rw [hdite]
    exact hfiber _ (hsub (ball_subset_closedBall hex.choose_spec.1)) _ (hsub hz) hex.choose_spec.2
  have hconvW : TendstoLocallyUniformlyOn G htilde atTop W := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hW_open]
    intro L hLW hL
    let K : Set ℂ := closedBall z₀ r ∩ f ⁻¹' L
    have hconvK : TendstoUniformlyOn (fun k ↦ G k ∘ f) h atTop K :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hV).mp hconv K (inter_subset_left.trans hsub)
        ((isCompact_closedBall z₀ r).inter_right (hL.isClosed.preimage hf.continuous))
    rw [Metric.tendstoUniformlyOn_iff] at hconvK ⊢
    intro ε hε
    filter_upwards [hconvK ε hε] with k hk w hw
    obtain ⟨z, hz_ball, rfl⟩ : ∃ z ∈ ball z₀ r, f z = w := hLW hw
    have hht : htilde (f z) = h z := hhtilde_eq z (ball_subset_closedBall hz_ball) (hLW hw)
    simpa [hht, Function.comp_apply] using hk z ⟨ball_subset_closedBall hz_ball, hw⟩
  exact ⟨htilde, hconvW.differentiableOn
    (Eventually.of_forall fun k ↦ (hG_diff k).differentiableOn) hW_open, hconvW⟩

/-- **Forward invariance of the Fatou set for nonconstant entire maps**: if
$f : \mathbb{C} \to \mathbb{C}$ is entire and nonconstant, then
$f(\mathcal{F}(f)) \subseteq \mathcal{F}(f)$. -/
theorem mapsTo_fatouSet_of_nonconstant {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂) : MapsTo f (fatouSet f) (fatouSet f) := by
  have hopen : IsOpenMap f := by
    rcases (hf.differentiableOn.analyticOnNhd isOpen_univ).is_constant_or_isOpenMap with
      ⟨w, hw⟩ | hopen
    · obtain ⟨z₁, z₂, hne⟩ := hnc; exact False.elim (hne (by rw [hw z₁, hw z₂]))
    · exact hopen
  rintro z₀ ⟨V, hVo, _, hz₀V, hVext⟩
  obtain ⟨δ, hδ, hδV⟩ :=
    isCompact_singleton.exists_cthickening_subset_open hVo (singleton_subset_iff.mpr hz₀V)
  have hsub : closedBall z₀ δ ⊆ V := (closedBall_subset_cthickening (mem_singleton z₀) δ).trans hδV
  refine ⟨f '' ball z₀ δ, hopen (ball z₀ δ) isOpen_ball,
    (isConnected_ball_complex z₀ hδ).image f hf.continuous.continuousOn,
    mem_image_of_mem f (mem_ball_self hδ), fun g hg ↦ ?_⟩
  choose k hk using hg
  obtain ⟨φ, hφ, ⟨h, _, hh_conv⟩ | hesc⟩ :=
    hVext (fun j ↦ f^[k j + 1]) (fun j ↦ ⟨k j + 1, rfl⟩)
  · have hconv_comp : TendstoLocallyUniformlyOn (fun l ↦ g (φ l) ∘ f) h atTop V :=
      hh_conv.congr fun l z _ ↦ by
        have hgk : f^[k (φ l)] = g (φ l) := hk (φ l)
        change f^[k (φ l) + 1] z = (g (φ l) ∘ f) z
        rw [Function.iterate_succ_apply, hgk, Function.comp_apply]
    obtain ⟨htilde, hhtilde_diff, hhtilde_conv⟩ := descend_locallyUniform_of_openMap hf hopen hsub
      hVo (fun l ↦ hk (φ l) ▸ hf.iterate (k (φ l))) hconv_comp
    exact ⟨φ, hφ, Or.inl ⟨htilde, hhtilde_diff, hhtilde_conv⟩⟩
  · refine ⟨φ, hφ, Or.inr fun L hLW hL M ↦ ?_⟩
    filter_upwards [hesc (closedBall z₀ δ ∩ f ⁻¹' L) (inter_subset_left.trans hsub)
      ((isCompact_closedBall z₀ δ).inter_right (hL.isClosed.preimage hf.continuous)) M]
      with l hl w hw
    obtain ⟨z, hz_ball, rfl⟩ : ∃ z ∈ ball z₀ δ, f z = w := hLW hw
    have hle : M ≤ ‖f^[k (φ l) + 1] z‖ := hl z ⟨ball_subset_closedBall hz_ball, hw⟩
    have hgk : f^[k (φ l)] = g (φ l) := hk (φ l)
    rwa [Function.iterate_succ_apply, hgk] at hle

/-- **Complete invariance of the Fatou set**: for every
nonconstant entire map $f : \mathbb{C} \to \mathbb{C}$,
$f^{-1}(\mathcal{F}(f)) = \mathcal{F}(f)$. -/
theorem preimage_fatouSet_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂) : f ⁻¹' fatouSet f = fatouSet f :=
  Subset.antisymm (preimage_fatouSet_subset hf) (mapsTo_fatouSet_of_nonconstant hf hnc)

/-- **Complete invariance of the Julia set**: for every
nonconstant entire map $f : \mathbb{C} \to \mathbb{C}$,
$f^{-1}(\mathcal{J}(f)) = \mathcal{J}(f)$. -/
theorem preimage_juliaSet_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂) : f ⁻¹' juliaSet f = juliaSet f := by
  rw [juliaSet_def, preimage_compl, preimage_fatouSet_eq hf hnc]

/-- **Iterate invariance of the Fatou set**: if
$f : \mathbb{C} \to \mathbb{C}$ is entire and proper at infinity
($\lim_{\lVert z \rVert \to \infty} \lVert f(z) \rVert = \infty$), then for every integer $m \ge 1$,
$\mathcal{F}(f^{[m]}) = \mathcal{F}(f)$. -/
theorem fatouSet_iterate {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hcob : Tendsto f (Bornology.cobounded ℂ) (Bornology.cobounded ℂ)) {m : ℕ} (hm : 0 < m) :
    fatouSet (f^[m]) = fatouSet f := by
  have hcob_iter : ∀ r : ℕ, Tendsto (f^[r]) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    intro r; induction r with
    | zero => exact tendsto_id
    | succ r ih => rw [Function.iterate_succ']; exact hcob.comp ih
  refine Subset.antisymm ?_ fun z₀ hz₀ ↦ (mem_fatouSet_iff.mp hz₀).mono_family fun _ ⟨q, hq⟩ ↦
    ⟨m * q, (Function.iterate_mul f m q).trans hq⟩
  intro z₀ ⟨V, hVo, hVc, hz₀V, hVext⟩
  refine ⟨V, hVo, hVc, hz₀V, fun g hg ↦ ?_⟩
  choose k hk using hg
  obtain ⟨r, _, ψ, hψ, hmod⟩ := exists_strictMono_mod_eq hm k
  let q : ℕ → ℕ := fun i ↦ k (ψ i) / m
  obtain ⟨χ, hχ, ⟨h, hh_diff, hh_conv⟩ | hesc⟩ :=
    hVext (fun i ↦ (f^[m])^[q i]) (fun i ↦ ⟨q i, rfl⟩)
  · refine ⟨ψ ∘ χ, hψ.comp hχ, Or.inl ⟨f^[r] ∘ h, (hf.iterate r).differentiableOn.comp hh_diff
      (mapsTo_univ _ _), ?_⟩⟩
    refine (continuous_comp_tendstoLocallyUniformlyOn (hf.iterate r).continuous hh_conv
      hh_diff.continuousOn).congr fun l z _ ↦ ?_
    have hgk : f^[k (ψ (χ l))] = g (ψ (χ l)) := hk (ψ (χ l))
    have hidx : r + m * q (χ l) = k (ψ (χ l)) := by dsimp [q]; linarith [hmod (χ l)]
    change (f^[r] ∘ (f^[m])^[q (χ l)]) z = g (ψ (χ l)) z
    rw [Function.comp_apply, ← Function.iterate_mul, ← Function.iterate_add_apply, hidx, hgk]
  · refine ⟨ψ ∘ χ, hψ.comp hχ, Or.inr fun K hKV hK M ↦ ?_⟩
    filter_upwards [(cobounded_comp_tendstoLocallyUniformlyCoboundedOn (hcob_iter r) hesc)
      K hKV hK M] with l hl z hz
    have hgk : f^[k (ψ (χ l))] = g (ψ (χ l)) := hk (ψ (χ l))
    have hidx : k (ψ (χ l)) = r + m * q (χ l) := by dsimp [q]; linarith [hmod (χ l)]
    have hval : g (ψ (χ l)) z = (f^[r] ∘ (f^[m])^[q (χ l)]) z := by
      rw [← hgk, hidx, Function.iterate_add_apply, Function.iterate_mul, Function.comp_apply]
    change M ≤ ‖g (ψ (χ l)) z‖; rw [hval]; exact hl z hz

/-- **Iterate invariance of the Julia set**: if
$f : \mathbb{C} \to \mathbb{C}$ is entire and
$\lim_{\lVert z \rVert \to \infty} \lVert f(z) \rVert = \infty$, then for every integer $m \ge 1$,
$\mathcal{J}(f^{[m]}) = \mathcal{J}(f)$. -/
theorem juliaSet_iterate {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hcob : Tendsto f (Bornology.cobounded ℂ) (Bornology.cobounded ℂ)) {m : ℕ} (hm : 0 < m) :
    juliaSet (f^[m]) = juliaSet f := by
  rw [juliaSet_def, juliaSet_def, fatouSet_iterate hf hcob hm]

private lemma const_iterate_succ (c : ℂ) (n : ℕ) :
    (fun _ : ℂ ↦ c)^[n + 1] = fun _ : ℂ ↦ c := by
  induction n with
  | zero => rfl
  | succ n ih => funext z; rw [Function.iterate_succ_apply, ih]

/-- **Fatou set of a constant map**: for every $c \in \mathbb{C}$,
$\mathcal{F}(z \mapsto c) = \mathbb{C}$. -/
@[simp]
theorem fatouSet_const (c : ℂ) : fatouSet (fun _ : ℂ ↦ c) = Set.univ := by
  refine eq_univ_of_forall fun z₀ ↦ subset_fatouSet_of_isLocallyBoundedOn (differentiable_const c)
    isOpen_univ ?_ (mem_univ z₀)
  rw [TauCeti.isLocallyBoundedOn_def]
  intro K _ hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨max R ‖c‖, fun n z hz ↦ ?_⟩
  cases n with
  | zero =>
    have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hz
    exact hzR.trans (le_max_left R ‖c‖)
  | succ n => rw [const_iterate_succ]; exact le_max_right R ‖c‖

/-- **Julia set of a constant map**: for every $c \in \mathbb{C}$,
$\mathcal{J}(z \mapsto c) = \emptyset$. -/
@[simp]
theorem juliaSet_const (c : ℂ) : juliaSet (fun _ : ℂ ↦ c) = ∅ := by
  rw [juliaSet_def, fatouSet_const, compl_univ]

/-- **Polynomial iterate invariance of the Fatou set**: for every
complex polynomial $P \in \mathbb{C}[X]$ (constant or nonconstant) and every integer $m \ge 1$,
$\mathcal{F}((z \mapsto P(z))^{[m]}) = \mathcal{F}(z \mapsto P(z))$. -/
theorem fatouSet_polynomial_iterate (P : ℂ[X]) {m : ℕ} (hm : 0 < m) :
    fatouSet ((fun z : ℂ ↦ P.eval z)^[m]) = fatouSet (fun z : ℂ ↦ P.eval z) := by
  by_cases hdeg : 0 < P.degree
  · exact fatouSet_iterate P.differentiable
      (tendsto_norm_atTop_iff_cobounded.mp (P.tendsto_norm_atTop hdeg tendsto_norm_cobounded_atTop))
      hm
  · have hP : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_degree_le_zero (not_lt.mp hdeg)
    have heval : (fun z : ℂ ↦ P.eval z) = fun _ : ℂ ↦ P.coeff 0 := by
      funext z; conv_lhs => rw [hP]; exact Polynomial.eval_C
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [heval, const_iterate_succ]

/-- **Polynomial iterate invariance of the Julia set**: for every
complex polynomial $P \in \mathbb{C}[X]$ (constant or nonconstant) and every integer $m \ge 1$,
$\mathcal{J}((z \mapsto P(z))^{[m]}) = \mathcal{J}(z \mapsto P(z))$. -/
theorem juliaSet_polynomial_iterate (P : ℂ[X]) {m : ℕ} (hm : 0 < m) :
    juliaSet ((fun z : ℂ ↦ P.eval z)^[m]) = juliaSet (fun z : ℂ ↦ P.eval z) := by
  rw [juliaSet_def, juliaSet_def, fatouSet_polynomial_iterate P hm]

private lemma eval_comp_iterate_X (P : ℂ[X]) (m : ℕ) :
    (fun z : ℂ ↦ (P.comp^[m] Polynomial.X).eval z) = (fun z : ℂ ↦ P.eval z)^[m] := by
  induction m with
  | zero => funext z; simp
  | succ m ih =>
    funext z; rw [Function.iterate_succ_apply', Polynomial.eval_comp, Function.iterate_succ_apply']
    exact congrArg (fun g : ℂ → ℂ ↦ P.eval (g z)) ih

/-- **Polynomial composition-iterate invariance of the Fatou set**: for every
$P \in \mathbb{C}[X]$ and $m \ge 1$, evaluating $(Q \mapsto P \circ Q)^{[m]}(X)$ yields the same
Fatou set as $P$. -/
theorem fatouSet_polynomial_comp_iterate (P : ℂ[X]) {m : ℕ} (hm : 0 < m) :
    fatouSet (fun z : ℂ ↦ (P.comp^[m] Polynomial.X).eval z) = fatouSet (fun z : ℂ ↦ P.eval z) := by
  rw [eval_comp_iterate_X, fatouSet_polynomial_iterate P hm]

/-- **Polynomial composition-iterate invariance of the Julia set**: for every
$P \in \mathbb{C}[X]$ and $m \ge 1$, evaluating $(Q \mapsto P \circ Q)^{[m]}(X)$ yields the same
Julia set as $P$. -/
theorem juliaSet_polynomial_comp_iterate (P : ℂ[X]) {m : ℕ} (hm : 0 < m) :
    juliaSet (fun z : ℂ ↦ (P.comp^[m] Polynomial.X).eval z) = juliaSet (fun z : ℂ ↦ P.eval z) := by
  rw [eval_comp_iterate_X, juliaSet_polynomial_iterate P hm]

private lemma mapsTo_fatouSet_affine_conj {f g : ℂ → ℂ} {a b : ℂ} (ha : a ≠ 0)
    (hconj : ∀ z : ℂ, a * f z + b = g (a * z + b)) :
    MapsTo (fun z : ℂ ↦ a * z + b) (fatouSet f) (fatouSet g) := by
  let α : ℂ → ℂ := fun z ↦ a * z + b
  let α_inv : ℂ → ℂ := fun w ↦ a⁻¹ * (w - b)
  have hα_diff : Differentiable ℂ α := (differentiable_id.const_mul a).add_const b
  have hα_inv_diff : Differentiable ℂ α_inv := (differentiable_id.sub_const b).const_mul a⁻¹
  have hleft : ∀ z : ℂ, α_inv (α z) = z := fun z ↦ by
    dsimp [α, α_inv]; rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  have hright : ∀ w : ℂ, α (α_inv w) = w := fun w ↦ by
    dsimp [α, α_inv]; rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, sub_add_cancel]
  have hiter_conj : ∀ (n : ℕ) (w : ℂ), g^[n] w = α (f^[n] (α_inv w)) := fun n ↦ by
    induction n with
    | zero => intro w; simp [hright w]
    | succ n ih => intro w; rw [Function.iterate_succ_apply', ih w, ← hconj,
        Function.iterate_succ_apply']
  have hα_cob : Tendsto α (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop]
    intro M
    refine (hasBasis_cobounded_compl_ball (0 : ℂ)).eventually_iff.mpr
      ⟨(max M 0 + ‖b‖) / ‖a‖, trivial, fun z hz ↦ ?_⟩
    have hz_norm : (max M 0 + ‖b‖) / ‖a‖ ≤ ‖z‖ := by
      simpa [mem_ball, dist_zero_right, not_lt] using hz
    have hmul : max M 0 + ‖b‖ ≤ ‖a * z‖ := by
      rw [norm_mul, mul_comm]; exact (div_le_iff₀ (norm_pos_iff.mpr ha)).mp hz_norm
    have htri : ‖a * z‖ ≤ ‖a * z + b‖ + ‖b‖ := by simpa using norm_add_le (a * z + b) (-b)
    dsimp [α]; linarith [le_max_left M 0]
  rintro z₀ ⟨V, hVo, hVc, hz₀V, hVext⟩
  let W : Set ℂ := α_inv ⁻¹' V
  have hW_eq : W = α '' V := Set.ext fun w ↦
    ⟨fun hw ↦ ⟨α_inv w, hw, hright w⟩, fun ⟨z, hz, hw⟩ ↦ hw ▸ by simpa [W, hleft z] using hz⟩
  refine ⟨W, hVo.preimage hα_inv_diff.continuous,
    hW_eq ▸ hVc.image α hα_diff.continuous.continuousOn, by
      change α_inv (α z₀) ∈ V; rwa [hleft z₀],
    fun seq hseq ↦ ?_⟩
  choose k hk using hseq
  obtain ⟨φ, hφ, ⟨h, hh_diff, hh_conv⟩ | hesc⟩ :=
    hVext (fun j ↦ f^[k j]) (fun j ↦ ⟨k j, rfl⟩)
  · have hmaps_inv : MapsTo α_inv W V := fun w hw ↦ hw
    have hpost := continuous_comp_tendstoLocallyUniformlyOn hα_diff.continuous
      (hh_conv.comp α_inv hmaps_inv hα_inv_diff.continuous.continuousOn)
      (hh_diff.continuousOn.comp hα_inv_diff.continuous.continuousOn hmaps_inv)
    refine ⟨φ, hφ, Or.inl ⟨α ∘ (h ∘ α_inv), hα_diff.differentiableOn.comp
      (hh_diff.comp hα_inv_diff.differentiableOn hmaps_inv) (mapsTo_univ _ _),
      hpost.congr fun l w _ ↦ ?_⟩⟩
    have hgk : g^[k (φ l)] = seq (φ l) := hk (φ l)
    change α (f^[k (φ l)] (α_inv w)) = seq (φ l) w; rw [← hiter_conj (k (φ l)) w, hgk]
  · refine ⟨φ, hφ, Or.inr fun L hLW hL M ↦ ?_⟩
    filter_upwards [(cobounded_comp_tendstoLocallyUniformlyCoboundedOn hα_cob hesc)
      (α_inv '' L) (image_subset_iff.mpr hLW) (hL.image hα_inv_diff.continuous) M] with l hl w hw
    have hgk : g^[k (φ l)] = seq (φ l) := hk (φ l)
    have hval : seq (φ l) w = (α ∘ f^[k (φ l)]) (α_inv w) := by
      rw [← hgk, hiter_conj (k (φ l)) w, Function.comp_apply]
    change M ≤ ‖seq (φ l) w‖; rw [hval]; exact hl (α_inv w) (mem_image_of_mem α_inv hw)

/-- **Affine conjugacy invariance of the Fatou set (preimage form)**: if $\alpha(z) = a z + b$
($a \ne 0$) satisfies $\alpha(f(z)) = g(\alpha(z))$, then
$\alpha^{-1}(\mathcal{F}(g)) = \mathcal{F}(f)$. -/
theorem fatouSet_affine_conj {f g : ℂ → ℂ} {a b : ℂ} (ha : a ≠ 0)
    (hconj : ∀ z : ℂ, a * f z + b = g (a * z + b)) :
    (fun z : ℂ ↦ a * z + b) ⁻¹' fatouSet g = fatouSet f := by
  have hsymm : ∀ w : ℂ, a⁻¹ * g w + -a⁻¹ * b = f (a⁻¹ * w + -a⁻¹ * b) := fun w ↦ by
    have h1 := hconj (a⁻¹ * w + -a⁻¹ * b)
    have harg : a * (a⁻¹ * w + -a⁻¹ * b) + b = w := by
      calc a * (a⁻¹ * w + -a⁻¹ * b) + b = a * a⁻¹ * w - a * a⁻¹ * b + b := by ring
        _ = w := by rw [mul_inv_cancel₀ ha]; ring
    rw [harg] at h1
    calc a⁻¹ * g w + -a⁻¹ * b = a⁻¹ * (a * f (a⁻¹ * w + -a⁻¹ * b) + b) + -a⁻¹ * b := by rw [← h1]
      _ = a⁻¹ * a * f (a⁻¹ * w + -a⁻¹ * b) + (a⁻¹ * b - a⁻¹ * b) := by ring
      _ = f (a⁻¹ * w + -a⁻¹ * b) := by rw [inv_mul_cancel₀ ha, one_mul, sub_self, add_zero]
  refine Subset.antisymm (fun z hz ↦ ?_) (mapsTo_fatouSet_affine_conj ha hconj)
  have hz' : a⁻¹ * (a * z + b) + -a⁻¹ * b ∈ fatouSet f :=
    mapsTo_fatouSet_affine_conj (inv_ne_zero ha) hsymm hz
  have hcancel : a⁻¹ * (a * z + b) + -a⁻¹ * b = z := by
    calc a⁻¹ * (a * z + b) + -a⁻¹ * b = a⁻¹ * a * z + (a⁻¹ * b - a⁻¹ * b) := by ring
      _ = z := by rw [inv_mul_cancel₀ ha, one_mul, sub_self, add_zero]
  rwa [hcancel] at hz'

/-- **Affine conjugacy invariance of the Julia set (preimage form)**: if $\alpha(z) = a z + b$
($a \ne 0$) satisfies $\alpha(f(z)) = g(\alpha(z))$, then
$\alpha^{-1}(\mathcal{J}(g)) = \mathcal{J}(f)$. -/
theorem juliaSet_affine_conj {f g : ℂ → ℂ} {a b : ℂ} (ha : a ≠ 0)
    (hconj : ∀ z : ℂ, a * f z + b = g (a * z + b)) :
    (fun z : ℂ ↦ a * z + b) ⁻¹' juliaSet g = juliaSet f := by
  rw [juliaSet_def, juliaSet_def, preimage_compl, fatouSet_affine_conj ha hconj]

/-- **Affine conjugacy equivariance of the Fatou set**: if
$\alpha(z) = a z + b$ ($a \ne 0$) conjugates $f$ to $g$ ($\alpha \circ f = g \circ \alpha$), then
$\alpha(\mathcal{F}(f)) = \mathcal{F}(g)$. -/
theorem image_fatouSet_affine_conj {f g : ℂ → ℂ} {a b : ℂ} (ha : a ≠ 0)
    (hconj : ∀ z : ℂ, a * f z + b = g (a * z + b)) :
    (fun z : ℂ ↦ a * z + b) '' fatouSet f = fatouSet g := by
  have hsurj : Function.Surjective (fun z : ℂ ↦ a * z + b) := fun w ↦
    ⟨a⁻¹ * (w - b), by dsimp; rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, sub_add_cancel]⟩
  rw [← fatouSet_affine_conj ha hconj, hsurj.image_preimage]

/-- **Affine conjugacy equivariance of the Julia set**: if
$\alpha(z) = a z + b$ ($a \ne 0$) conjugates $f$ to $g$ ($\alpha \circ f = g \circ \alpha$), then
$\alpha(\mathcal{J}(f)) = \mathcal{J}(g)$. -/
theorem image_juliaSet_affine_conj {f g : ℂ → ℂ} {a b : ℂ} (ha : a ≠ 0)
    (hconj : ∀ z : ℂ, a * f z + b = g (a * z + b)) :
    (fun z : ℂ ↦ a * z + b) '' juliaSet f = juliaSet g := by
  have hsurj : Function.Surjective (fun z : ℂ ↦ a * z + b) := fun w ↦
    ⟨a⁻¹ * (w - b), by dsimp; rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, sub_add_cancel]⟩
  rw [← juliaSet_affine_conj ha hconj, hsurj.image_preimage]

private lemma tendstoLocallyUniformlyCoboundedOn_pow {d : ℕ} (hd : 2 ≤ d) :
    TendstoLocallyUniformlyCoboundedOn (fun k : ℕ ↦ (fun w : ℂ ↦ w ^ d)^[k])
      {z : ℂ | 1 < ‖z‖} := by
  intro K hK_sub hK M
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact Eventually.of_forall fun _ _ hz ↦ False.elim hz
  · obtain ⟨z_min, hz_min_K, hz_min⟩ := hK.exists_isMinOn hKne continuous_norm.continuousOn
    have htend : Tendsto (fun k : ℕ ↦ ‖z_min‖ ^ (d ^ k)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (hK_sub hz_min_K)).comp (tendsto_atTop_pow_of_two_le hd)
    filter_upwards [(tendsto_atTop.mp htend) M] with k hk z hz
    rw [pow_iterate, norm_pow]
    exact hk.trans (pow_le_pow_left₀ (norm_nonneg _) (hz_min hz) (d ^ k))

/-- **Fatou set of a degree-$d$ monomial**: for every integer
$d \ge 2$,
$\mathcal{F}(z \mapsto z^d) = B(0, 1) \cup \{z \in \mathbb{C} \mid 1 < \lVert z \rVert\}$. -/
theorem fatouSet_pow {d : ℕ} (hd : 2 ≤ d) :
    fatouSet (fun z : ℂ ↦ z ^ d) = ball (0 : ℂ) 1 ∪ {z : ℂ | 1 < ‖z‖} := by
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · intro z₀ hz₀
    rcases lt_trichotomy ‖z₀‖ 1 with hlt | heq | hgt
    · exact Or.inl (by simpa [mem_ball, dist_zero_right] using hlt)
    · exfalso
      obtain ⟨V, hVo, _, hz₀V, hVext⟩ := mem_fatouSet_iff.mp hz₀
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hVo z₀ hz₀V
      let w : ℂ := ((1 + r / 2 : ℝ) : ℂ) * z₀
      have hw_ball : w ∈ ball z₀ r := by
        rw [mem_ball, dist_eq_norm]
        have hsub_eq : w - z₀ = ((r / 2 : ℝ) : ℂ) * z₀ := by dsimp [w]; push_cast; ring
        rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), heq, mul_one]
        linarith
      have hw_norm : 1 < ‖w‖ := by
        dsimp [w]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), heq, mul_one]
        linarith
      obtain ⟨φ, hφ, ⟨h, _, hh_conv⟩ | hesc⟩ :=
        hVext (fun n ↦ (fun z : ℂ ↦ z ^ d)^[n]) (fun n ↦ ⟨n, rfl⟩)
      · have htop : Tendsto (fun k ↦ ‖(fun z : ℂ ↦ z ^ d)^[φ k] w‖) atTop atTop := by
          simp only [pow_iterate, norm_pow]
          exact ((tendsto_pow_atTop_atTop_of_one_lt hw_norm).comp
            (tendsto_atTop_pow_of_two_le hd)).comp hφ.tendsto_atTop
        exact not_tendsto_nhds_of_tendsto_atTop htop _ (hh_conv.tendsto_at (hball hw_ball)).norm
      · obtain ⟨k, hk⟩ := (hesc {z₀} (singleton_subset_iff.mpr hz₀V) isCompact_singleton 2).exists
        have hle : 2 ≤ ‖(fun z : ℂ ↦ z ^ d)^[φ k] z₀‖ := hk z₀ (mem_singleton z₀)
        rw [pow_iterate, norm_pow, heq, one_pow] at hle; linarith
    · exact Or.inr hgt
  · refine subset_fatouSet_of_mapsTo_bounded (B := ball (0 : ℂ) 1) (differentiable_id.pow d)
      isOpen_ball isBounded_ball fun n z hz ↦ ?_
    rw [pow_iterate]
    have hz_norm : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz
    have hlt1 : ‖z ^ (d ^ n)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz_norm (Nat.pow_pos (by omega)).ne'
    simpa [mem_ball, dist_zero_right] using hlt1
  · exact subset_fatouSet_of_tendstoLocallyUniformlyCoboundedOn (differentiable_id.pow d)
      (isOpen_lt continuous_const continuous_norm) (tendstoLocallyUniformlyCoboundedOn_pow hd)

/-- **Julia set of a degree-$d$ monomial**: for every integer
$d \ge 2$, $\mathcal{J}(z \mapsto z^d) = S^1 = \{z \in \mathbb{C} \mid \lVert z \rVert = 1\}$. -/
theorem juliaSet_pow {d : ℕ} (hd : 2 ≤ d) :
    juliaSet (fun z : ℂ ↦ z ^ d) = sphere (0 : ℂ) 1 := by
  ext z
  rw [mem_juliaSet_iff, fatouSet_pow hd, mem_union, mem_ball, dist_zero_right, Set.mem_ofPred_eq,
    mem_sphere_zero_iff_norm, not_or, not_lt, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

/-- Positive and negative witnesses for `Dynamics.IsNormalFamilyOn` on $B(0, 1) \subseteq
\mathbb{C}$: the squaring iterate family is normal on $B(0, 1)$, whereas $\{z \mapsto z + n\}$ is
not normal on $B(0, 1)$. -/
theorem exists_isNormalFamilyOn_and_not_isNormalFamilyOn :
    (∃ ℱ : Set (ℂ → ℂ), IsNormalFamilyOn ℱ (ball 0 1)) ∧
      ∃ ℱ : Set (ℂ → ℂ), ¬ IsNormalFamilyOn ℱ (ball 0 1) := by
  refine ⟨⟨Set.range fun n : ℕ ↦ (fun z : ℂ ↦ z ^ 2)^[n], ?_⟩,
    ⟨Set.range fun n : ℕ ↦ fun z : ℂ ↦ z + (n : ℂ), ?_⟩⟩
  · rw [isNormalFamilyOn_iff_isLocallyBoundedOn isOpen_ball]
    · refine TauCeti.isLocallyBoundedOn_of_forall_norm_le (C := 1) fun f z hz ↦ ?_
      obtain ⟨n, hf⟩ := f.property
      have hfn : (f : ℂ → ℂ) z = (fun w : ℂ ↦ w ^ 2)^[n] z := congrFun hf.symm z
      rw [hfn, pow_iterate, norm_pow]
      exact pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
    · rintro _ ⟨n, rfl⟩; exact ((differentiable_id.pow 2).iterate n).differentiableOn
  · intro hnorm
    have hbdd := (isNormalFamilyOn_iff_isLocallyBoundedOn isOpen_ball (by
      rintro _ ⟨n, rfl⟩; exact (differentiable_id.add_const (n : ℂ)).differentiableOn)).mp hnorm
    obtain ⟨C, hC⟩ := hbdd.exists_forall_norm_le (mem_ball_self zero_lt_one)
    obtain ⟨N, hN⟩ := exists_nat_gt C
    have hle := hC ⟨fun z : ℂ ↦ z + (N : ℂ), ⟨N, rfl⟩⟩
    simp only [zero_add, Complex.norm_natCast] at hle; linarith

/-- Positive and negative witnesses for `Dynamics.IsExtendedNormalOn` and
`Dynamics.fatouSet` / `Dynamics.juliaSet`: for $f(z) = z^2$, $0 \in \mathcal{F}(f)$ and
$1 \in \mathcal{J}(f)$, while $\{f^{[n]}\}$ is extended-normal on $\{z \mid 1 < \lVert z \rVert\}$
without being normal in the finite plane. -/
theorem exists_mem_fatouSet_and_mem_juliaSet_sq :
    0 ∈ fatouSet (fun z : ℂ ↦ z ^ 2) ∧ 1 ∈ juliaSet (fun z : ℂ ↦ z ^ 2) ∧
      IsExtendedNormalOn (Set.range fun n : ℕ ↦ (fun z : ℂ ↦ z ^ 2)^[n]) {z : ℂ | 1 < ‖z‖} ∧
      ¬ IsNormalFamilyOn (Set.range fun n : ℕ ↦ (fun z : ℂ ↦ z ^ 2)^[n]) {z : ℂ | 1 < ‖z‖} := by
  refine ⟨?_, ?_, isExtendedNormalOn_of_escape (differentiable_id.pow 2)
    (tendstoLocallyUniformlyCoboundedOn_pow (le_refl 2)), ?_⟩
  · rw [fatouSet_pow (le_refl 2)]; exact Or.inl (mem_ball_self zero_lt_one)
  · rw [juliaSet_pow (le_refl 2), mem_sphere_zero_iff_norm, norm_one]
  · intro hnorm
    have hbdd := (isNormalFamilyOn_iff_isLocallyBoundedOn
      (isOpen_lt continuous_const continuous_norm) (by
        rintro _ ⟨n, rfl⟩; exact ((differentiable_id.pow 2).iterate n).differentiableOn)).mp hnorm
    obtain ⟨C, hC⟩ := hbdd.exists_forall_norm_le (show (2 : ℂ) ∈ {z : ℂ | 1 < ‖z‖} by simp)
    obtain ⟨N, hN⟩ := exists_nat_gt C
    have hle : ‖((fun z : ℂ ↦ z ^ 2)^[N]) (2 : ℂ)‖ ≤ C :=
      hC ⟨(fun z : ℂ ↦ z ^ 2)^[N], ⟨N, rfl⟩⟩
    rw [pow_iterate, norm_pow, Complex.norm_ofNat] at hle
    have hgrow : (N : ℝ) < (2 : ℝ) ^ (2 ^ N) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := N)).trans (Nat.lt_two_pow_self (n := 2 ^ N))
    linarith

/-- Positive and negative witnesses for `Dynamics.TendstoLocallyUniformlyCoboundedOn`:
the squaring iterates diverge locally uniformly to $\infty$ on $\{z \in \mathbb{C} \mid 1 <
\lVert z \rVert\}$, whereas the constant identity sequence does not. -/
theorem exists_tendstoLocallyUniformlyCoboundedOn_and_not :
    (∃ g : ℕ → ℂ → ℂ, TendstoLocallyUniformlyCoboundedOn g {z : ℂ | 1 < ‖z‖}) ∧
      ∃ g : ℕ → ℂ → ℂ, ¬ TendstoLocallyUniformlyCoboundedOn g {z : ℂ | 1 < ‖z‖} := by
  refine ⟨⟨fun k ↦ (fun w : ℂ ↦ w ^ 2)^[k], tendstoLocallyUniformlyCoboundedOn_pow (le_refl 2)⟩,
    ⟨fun _ z ↦ z, fun h ↦ ?_⟩⟩
  obtain ⟨k, hk⟩ := (h {2} (singleton_subset_iff.mpr (by simp)) isCompact_singleton 3).exists
  have hle : (3 : ℝ) ≤ ‖(2 : ℂ)‖ := hk 2 (mem_singleton 2)
  rw [Complex.norm_ofNat] at hle; linarith

/-- Positive and negative witnesses for `Dynamics.IsExtendedNormalOn` and
`Dynamics.IsExtendedNormalAt`: the squaring iterate family is extended-normal on
$\{z \in \mathbb{C} \mid 1 < \lVert z \rVert\}$ and at $0$, yet fails to be extended-normal at $1$
and therefore fails to be extended-normal on $B(1, 1)$. -/
theorem exists_isExtendedNormal_and_not_isExtendedNormal :
    IsExtendedNormalOn (Set.range fun n : ℕ ↦ (fun z : ℂ ↦ z ^ 2)^[n]) {z : ℂ | 1 < ‖z‖} ∧
      ¬ IsExtendedNormalOn (Set.range fun n : ℕ ↦ (fun z : ℂ ↦ z ^ 2)^[n]) (ball (1 : ℂ) 1) ∧
      IsExtendedNormalAt (Set.range fun n : ℕ ↦ (fun z : ℂ ↦ z ^ 2)^[n]) 0 ∧
      ¬ IsExtendedNormalAt (Set.range fun n : ℕ ↦ (fun z : ℂ ↦ z ^ 2)^[n]) 1 := by
  obtain ⟨h0, h1, hext, -⟩ := exists_mem_fatouSet_and_mem_juliaSet_sq
  have hnotAt : ¬ IsExtendedNormalAt (Set.range fun n : ℕ ↦ (fun z : ℂ ↦ z ^ 2)^[n]) 1 :=
    mem_juliaSet_iff.mp h1
  exact ⟨hext,
    fun hOn ↦ hnotAt ⟨ball 1 1, isOpen_ball, isConnected_ball_complex 1 zero_lt_one,
      mem_ball_self zero_lt_one, hOn⟩,
    mem_fatouSet_iff.mp h0, hnotAt⟩

end InvarianceAndExamples

end Dynamics
