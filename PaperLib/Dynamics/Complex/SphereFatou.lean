module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import Mathlib.Topology.UniformSpace.Equicontinuity

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Spherical Normality, Fatou Sets, and Julia Sets on the Riemann Sphere

Foundational spherical normal-family, Fatou-set, and Julia-set theory on the Riemann sphere
`OnePoint ℂ` relative to a singularity set `E : Set (OnePoint ℂ)` (specializing at `E = ∅` to
globally defined continuous/rational self-maps of `OnePoint ℂ`):
1. Canonical Riemann-sphere homeomorphism `Dynamics.riemannSphereEquiv` onto $S^2 \subset
   \mathbb{R}^3$;
2. Spherical iterate equicontinuity `Dynamics.IsNormalIterateOn` and its full Arzelà–Ascoli
   sequential compactness equivalence
   (`Dynamics.IsNormalIterateOn.exists_tendstoLocallyUniformlyOn`,
   `Dynamics.isNormalIterateOn_of_subseq_tendstoLocallyUniformlyOn`);
3. Canonical spherical Fatou set `Dynamics.sphereFatouSet` and spherical Julia set
   `Dynamics.sphereJuliaSet`, their open/closed topological partition of `OnePoint ℂ`, singularity
   containment $E \subseteq \mathcal{J}_E(f)$, and locality of spherical normality
   (`Dynamics.isNormalIterateOn_sphereFatouSet`).

## Main declarations

* `Dynamics.riemannSphereEquiv`, `Dynamics.riemannSphereEquiv_def`
* `Dynamics.IsNormalIterateOn`, `Dynamics.isNormalIterateOn_def`, `Dynamics.isNormalIterateOn_iff`,
  `Dynamics.IsNormalIterateOn.mono`, `Dynamics.IsNormalIterateOn.exists_tendstoLocallyUniformlyOn`,
  `Dynamics.isNormalIterateOn_empty`,
  `Dynamics.isNormalIterateOn_of_subseq_tendstoLocallyUniformlyOn`
* `Dynamics.sphereFatouSet`, `Dynamics.sphereFatouSet_def`, `Dynamics.mem_sphereFatouSet_iff`,
  `Dynamics.sphereJuliaSet`, `Dynamics.sphereJuliaSet_def`, `Dynamics.mem_sphereJuliaSet_iff`,
  `Dynamics.compl_sphereFatouSet`, `Dynamics.compl_sphereJuliaSet`,
  `Dynamics.disjoint_sphereFatouSet_sphereJuliaSet`,
  `Dynamics.sphereFatouSet_union_sphereJuliaSet`, `Dynamics.isOpen_sphereFatouSet`,
  `Dynamics.isClosed_sphereJuliaSet`, `Dynamics.subset_sphereFatouSet_of_isNormalIterateOn`,
  `Dynamics.sphereFatouSet_subset_compl`, `Dynamics.singularitySet_subset_sphereJuliaSet`,
  `Dynamics.isNormalIterateOn_sphereFatouSet`
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric OnePoint Set Topology
open scoped OnePoint

/-- Canonical homeomorphism from `OnePoint ℂ` to $S^2 \subset \mathbb{R}^3$. -/
noncomputable def riemannSphereEquiv :
    OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])

/-- Definitional unfolding of `Dynamics.riemannSphereEquiv`. -/
theorem riemannSphereEquiv_def :
    riemannSphereEquiv = onePointEquivSphereOfFinrankEq
      (by simp [Complex.finrank_real_complex] :
        Module.finrank ℝ ℂ + 1 = Fintype.card (Fin 3)) := rfl

/-- The iterates of `f` are **spherically normal** on $U \subseteq \widehat{\mathbb{C}}$
relative to $E$ if $U \subseteq E^c$, every $f^{[n]}$ maps $U$ into $E^c$, and
$\{\sigma \circ f^{[n]}\}_{n \in \mathbb{N}}$ is equicontinuous on $U$. -/
def IsNormalIterateOn (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (U : Set (OnePoint ℂ)) : Prop :=
  U ⊆ Eᶜ ∧ (∀ n : ℕ, MapsTo (f^[n]) U Eᶜ) ∧
    EquicontinuousOn (fun n : ℕ ↦ riemannSphereEquiv ∘ f^[n]) U

/-- Definitional unfolding of `Dynamics.IsNormalIterateOn`. -/
theorem isNormalIterateOn_def (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (U : Set (OnePoint ℂ)) :
    IsNormalIterateOn E f U =
      (U ⊆ Eᶜ ∧ (∀ n : ℕ, MapsTo (f^[n]) U Eᶜ) ∧
        EquicontinuousOn (fun n : ℕ ↦ riemannSphereEquiv ∘ f^[n]) U) := rfl

/-- Characterization of `Dynamics.IsNormalIterateOn`. -/
@[simp, grind =]
theorem isNormalIterateOn_iff {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} :
    IsNormalIterateOn E f U ↔
      U ⊆ Eᶜ ∧ (∀ n : ℕ, MapsTo (f^[n]) U Eᶜ) ∧
        EquicontinuousOn (fun n : ℕ ↦ riemannSphereEquiv ∘ f^[n]) U := Iff.rfl

namespace IsNormalIterateOn

variable {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ} {U V : Set (OnePoint ℂ)}

theorem subset_compl (hN : IsNormalIterateOn E f U) : U ⊆ Eᶜ := hN.1

theorem mapsTo_iterate (hN : IsNormalIterateOn E f U) (n : ℕ) : MapsTo (f^[n]) U Eᶜ := hN.2.1 n

theorem equicontinuousOn (hN : IsNormalIterateOn E f U) :
    EquicontinuousOn (fun n : ℕ ↦ riemannSphereEquiv ∘ f^[n]) U := hN.2.2

/-- Spherical iterate normality restricts to subsets `V ⊆ U`. -/
theorem mono (hN : IsNormalIterateOn E f U) (hVU : V ⊆ U) : IsNormalIterateOn E f V :=
  ⟨hVU.trans hN.subset_compl, fun n ↦ (hN.mapsTo_iterate n).mono_left hVU,
    hN.equicontinuousOn.mono hVU⟩

/-- **Arzelà–Ascoli subsequence extraction** on an open spherically normal set $U$. -/
theorem exists_tendstoLocallyUniformlyOn (hU : IsOpen U) (hN : IsNormalIterateOn E f U)
    (ψ : ℕ → ℕ) :
    ∃ (φ : ℕ → ℕ) (h : OnePoint ℂ → OnePoint ℂ),
      StrictMono φ ∧ ContinuousOn h U ∧
      TendstoLocallyUniformlyOn (fun k ↦ riemannSphereEquiv ∘ f^[ψ (φ k)])
        (riemannSphereEquiv ∘ h) atTop U := by
  classical
  let M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have : SecondCountableTopology (OnePoint ℂ) :=
    riemannSphereEquiv.isInducing.secondCountableTopology
  have : CompactSpace M := isCompact_iff_compactSpace.mp (isCompact_sphere _ 1)
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense U
  have : Countable D := hD_cnt.to_subtype
  have : CompactSpace (D → M) := Pi.compactSpace
  let F : ℕ → OnePoint ℂ → M := fun n ↦ riemannSphereEquiv ∘ f^[ψ n]
  obtain ⟨g₀, -, φ, hφ, hg₀⟩ :=
    isCompact_univ.isSeqCompact (fun n ↦ mem_univ (fun d : D ↦ F n d.val))
  have hcauchy : ∀ x : U, CauchySeq (fun k ↦ F (φ k) x.val) := fun x ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have heq : ∀ᶠ y : U in 𝓝 x, ∀ n : ℕ,
        dist (riemannSphereEquiv (f^[n] x.val)) (riemannSphereEquiv (f^[n] y.val)) < ε / 4 := by
      have :=
        hN.equicontinuousOn x.val x.property _ (Metric.dist_mem_uniformity
        (by positivity : 0 < ε / 4))
      simpa [← eventually_nhds_subtype_iff] using this
    obtain ⟨V, hV_sub, hVo, hxV⟩ := _root_.mem_nhds_iff.mp heq
    obtain ⟨d, hdV, hdD⟩ := hD_dense.inter_open_nonempty V hVo ⟨x, hxV⟩
    obtain ⟨N, hN_dist⟩ := Metric.tendsto_atTop.mp (tendsto_pi_nhds.mp hg₀ ⟨d, hdD⟩)
      (ε / 4) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    calc dist (F (φ m) x.val) (F (φ n) x.val)
        ≤ dist (F (φ m) x.val) (F (φ m) d.val) +
          dist (F (φ m) d.val) (F (φ n) d.val) + dist (F (φ n) d.val) (F (φ n) x.val) :=
          dist_triangle4 _ _ _ _
      _ < ε / 4 + (ε / 4 + ε / 4) + ε / 4 := by
          gcongr
          · exact hV_sub hdV (ψ (φ m))
          · calc dist (F (φ m) d.val) (F (φ n) d.val)
                ≤ dist (F (φ m) d.val) (g₀ ⟨d, hdD⟩) + dist (F (φ n) d.val) (g₀ ⟨d, hdD⟩) := by
                  rw [dist_comm (F (φ n) d.val)]; exact dist_triangle _ _ _
              _ < ε / 4 + ε / 4 := add_lt_add (hN_dist m hm) (hN_dist n hn)
          · rw [dist_comm]; exact hV_sub hdV (ψ (φ n))
      _ = ε := by ring
  choose g hg using fun x : U ↦ cauchySeq_tendsto_of_complete (hcauchy x)
  let h : OnePoint ℂ → OnePoint ℂ := fun z ↦
    if hz : z ∈ U then riemannSphereEquiv.symm (g ⟨z, hz⟩) else ∞
  have hconv : TendstoLocallyUniformlyOn (fun k ↦ F (φ k)) (riemannSphereEquiv ∘ h) atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
    intro K hKU hK
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have heqK : Equicontinuous (fun k (x : K) ↦ F (φ k) x.val) :=
      ((equicontinuous_restrict_iff (fun n ↦ riemannSphereEquiv ∘ f^[n])).mpr
        (hN.equicontinuousOn.mono hKU)).comp (fun k ↦ ψ (φ k))
    have hpt : Tendsto (fun k (x : K) ↦ F (φ k) x.val) atTop
        (𝓝 fun x : K ↦ riemannSphereEquiv (h x.val)) :=
      tendsto_pi_nhds.mpr fun x ↦ by simpa [h, hKU x.property] using hg ⟨x.val, hKU x.property⟩
    have hunif := (heqK.tendsto_uniformFun_iff_pi atTop
      (fun x : K ↦ riemannSphereEquiv (h x.val))).mpr hpt
    rw [UniformFun.tendsto_iff_tendstoUniformly] at hunif
    exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
      (by simpa [Function.comp_def] using hunif)
  have hcont_hU : ContinuousOn (riemannSphereEquiv ∘ h) U :=
    hconv.continuousOn (Filter.Eventually.of_forall fun k x hx ↦
      (hN.equicontinuousOn x hx).continuousWithinAt (ψ (φ k))).frequently
  exact ⟨φ, h, hφ, (riemannSphereEquiv.symm.continuous.comp_continuousOn hcont_hU).congr
    fun _ _ ↦ (riemannSphereEquiv.left_inv _).symm, hconv⟩

end IsNormalIterateOn

/-- Spherical iterate normality holds vacuously on the empty set. -/
theorem isNormalIterateOn_empty (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) :
    IsNormalIterateOn E f ∅ :=
  ⟨empty_subset _, fun _ ↦ mapsTo_empty _ _, fun _ hx ↦ False.elim hx⟩

/-- **Arzelà–Ascoli converse**: locally uniform sequential compactness in the spherical metric on
a subset $U \subseteq E^c$ implies `IsNormalIterateOn E f U`. -/
theorem isNormalIterateOn_of_subseq_tendstoLocallyUniformlyOn {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)} (hUE : U ⊆ Eᶜ)
    (hmaps : ∀ n : ℕ, MapsTo (f^[n]) U Eᶜ) (hcont : ∀ n : ℕ, ContinuousOn (f^[n]) U)
    (hsub : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ (φ : ℕ → ℕ) (h : OnePoint ℂ → OnePoint ℂ),
      StrictMono φ ∧ ContinuousOn h U ∧
      TendstoLocallyUniformlyOn (fun k ↦ riemannSphereEquiv ∘ f^[ψ (φ k)])
        (riemannSphereEquiv ∘ h) atTop U) :
    IsNormalIterateOn E f U := by
  classical
  refine ⟨hUE, hmaps, fun x₀ hx₀ ↦ ?_⟩
  by_contra hnot
  have : SecondCountableTopology (OnePoint ℂ) :=
    riemannSphereEquiv.isInducing.secondCountableTopology
  rw [← equicontinuousAt_restrict_iff _ ⟨x₀, hx₀⟩, Metric.equicontinuousAt_iff_right] at hnot
  push Not at hnot; obtain ⟨ε, hε, hfail⟩ := hnot
  obtain ⟨B, hB⟩ := (𝓝 (⟨x₀, hx₀⟩ : U)).exists_antitone_basis
  have hpick : ∀ k : ℕ, ∃ y : U, y ∈ B k ∧ ∃ n : ℕ,
      ε ≤ dist (riemannSphereEquiv (f^[n] x₀)) (riemannSphereEquiv (f^[n] y.val)) := fun k ↦ by
    obtain ⟨y, hy_not, hyB⟩ :=
      ((Filter.not_eventually.mp hfail).and_eventually (hB.mem k)).exists
    push Not at hy_not
    exact ⟨y, hyB, hy_not⟩
  choose y hyB n hn_dist using hpick
  have hy_lim : Tendsto y atTop (𝓝 ⟨x₀, hx₀⟩) :=
    hB.toHasBasis.tendsto_right_iff.mpr fun k _ ↦
      Filter.eventually_atTop.mpr ⟨k, fun j hj ↦ hB.antitone hj (hyB j)⟩
  by_cases hbdd : ∃ N : ℕ, ∀ k : ℕ, n k ≤ N
  · obtain ⟨N, hN⟩ := hbdd
    have hinf : ∃ m ≤ N, Set.Infinite {k : ℕ | n k = m} := by
      by_contra hnone; push Not at hnone
      have hfin_u : (⋃ m ≤ N, {k : ℕ | n k = m}).Finite := (Set.finite_Iic N).biUnion hnone
      rw [show (⋃ m ≤ N, {k : ℕ | n k = m}) = Set.univ by ext k; simp [hN k]] at hfin_u
      exact Set.infinite_univ hfin_u
    obtain ⟨m, -, hm_inf⟩ := hinf
    have hval_tend : Tendsto (Subtype.val : U → OnePoint ℂ) (𝓝 ⟨x₀, hx₀⟩) (𝓝[U] x₀) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨continuous_subtypeVal.continuousAt, Eventually.of_forall Subtype.coe_prop⟩
    have hm_tend : Tendsto (fun x : U ↦ riemannSphereEquiv (f^[m] x.val))
        (𝓝 ⟨x₀, hx₀⟩) (𝓝 (riemannSphereEquiv (f^[m] x₀))) :=
      (riemannSphereEquiv.continuous.continuousAt.tendsto.comp (hcont m x₀ hx₀)).comp hval_tend
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (by
      simpa using ((tendsto_const_nhds (x := riemannSphereEquiv (f^[m] x₀))).dist
        (hm_tend.comp hy_lim)) :
      Tendsto (fun k ↦ dist (riemannSphereEquiv (f^[m] x₀))
        (riemannSphereEquiv (f^[m] (y k).val))) atTop (𝓝 0)) ε hε
    obtain ⟨k, hkn, hkK⟩ := hm_inf.exists_gt K
    exact (hkn ▸ hn_dist k).not_gt
      (by simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hK k hkK.le)
  · push Not at hbdd
    have hstep : ∀ k : ℕ, ∃ j : ℕ, k < j ∧ n k < n j := fun k ↦ by
      obtain ⟨j, hj⟩ := hbdd ((Finset.range (k + 1)).sup n)
      refine ⟨j, by_contra fun hle ↦ hj.not_ge
        (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle)))),
        lt_of_le_of_lt (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self k))) hj⟩
    let step (k : ℕ) : ℕ := Nat.find (hstep k)
    have hstep_spec (k : ℕ) : k < step k ∧ n k < n (step k) := Nat.find_spec (hstep k)
    let ψ : ℕ → ℕ := Nat.rec 0 fun _ ↦ step
    have hψ : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦ (hstep_spec (ψ m)).1
    have hnψ : StrictMono (fun m ↦ n (ψ m)) :=
      strictMono_nat_of_lt_succ fun m ↦ (hstep_spec (ψ m)).2
    obtain ⟨φ, g, hφ, hg_cont, hg_unif⟩ := hsub (fun m ↦ n (ψ m)) hnψ
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hg_unif
    obtain ⟨W, hW_nhds, hW_unif⟩ := hg_unif (ε / 3) (by positivity) x₀ hx₀
    have hg_ball : ∀ᶠ z in 𝓝[U] x₀,
        dist (riemannSphereEquiv (g x₀)) (riemannSphereEquiv (g z)) < ε / 3 := by
      have h := Metric.tendsto_nhds.mp (riemannSphereEquiv.continuous.continuousAt.tendsto.comp
        (hg_cont x₀ hx₀)) (ε / 3) (by positivity)
      exact h.mono fun z hz ↦ by simpa [dist_comm] using hz
    have hy_tend : Tendsto (fun k ↦ (y (ψ (φ k))).val) atTop (𝓝[U] x₀) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_subtypeVal.continuousAt.tendsto.comp hy_lim).comp
          (hψ.comp hφ).tendsto_atTop, Eventually.of_forall fun k ↦ (y (ψ (φ k))).property⟩
    obtain ⟨k, hykW, hgk, hku⟩ :=
      ((hy_tend.eventually hW_nhds).and ((hy_tend.eventually hg_ball).and hW_unif)).exists
    have hlt : dist (riemannSphereEquiv (f^[n (ψ (φ k))] x₀))
        (riemannSphereEquiv (f^[n (ψ (φ k))] (y (ψ (φ k))).val)) < ε :=
      calc dist (riemannSphereEquiv (f^[n (ψ (φ k))] x₀))
            (riemannSphereEquiv (f^[n (ψ (φ k))] (y (ψ (φ k))).val))
          ≤ dist (riemannSphereEquiv (f^[n (ψ (φ k))] x₀)) (riemannSphereEquiv (g x₀)) +
            dist (riemannSphereEquiv (g x₀)) (riemannSphereEquiv (g (y (ψ (φ k))).val)) +
            dist (riemannSphereEquiv (g (y (ψ (φ k))).val))
              (riemannSphereEquiv (f^[n (ψ (φ k))] (y (ψ (φ k))).val)) := dist_triangle4 _ _ _ _
        _ < ε / 3 + ε / 3 + ε / 3 := by
            rw [dist_comm (riemannSphereEquiv (f^[n (ψ (φ k))] x₀))]
            exact add_lt_add (add_lt_add (hku x₀ (mem_of_mem_nhdsWithin hx₀ hW_nhds)) hgk)
              (hku (y (ψ (φ k))).val hykW)
        _ = ε := by ring
    exact (hn_dist (ψ (φ k))).not_gt hlt

/-- The **spherical Fatou set** $\mathcal{F}(f) \subseteq \widehat{\mathbb{C}}$ of $f$ relative to
$E$: union of all open spherically normal sets. -/
def sphereFatouSet (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) : Set (OnePoint ℂ) :=
  ⋃ (U : Set (OnePoint ℂ)) (_ : IsOpen U ∧ IsNormalIterateOn E f U), U

/-- The **spherical Julia set** $\mathcal{J}(f) := \mathcal{F}(f)^c$ of $f$ relative to $E$. -/
def sphereJuliaSet (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) : Set (OnePoint ℂ) :=
  (sphereFatouSet E f)ᶜ

/-- Definitional unfolding of `Dynamics.sphereFatouSet`. -/
theorem sphereFatouSet_def (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) :
    sphereFatouSet E f =
      ⋃ (U : Set (OnePoint ℂ)) (_ : IsOpen U ∧ IsNormalIterateOn E f U), U := rfl

/-- Definitional unfolding of `Dynamics.sphereJuliaSet`. -/
theorem sphereJuliaSet_def (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) :
    sphereJuliaSet E f = (sphereFatouSet E f)ᶜ := rfl

/-- Membership characterization for `Dynamics.sphereFatouSet`. -/
@[simp, grind =]
theorem mem_sphereFatouSet_iff {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {z : OnePoint ℂ} :
    z ∈ sphereFatouSet E f ↔
      ∃ U : Set (OnePoint ℂ), IsOpen U ∧ IsNormalIterateOn E f U ∧ z ∈ U := by
  simp only [sphereFatouSet_def, mem_iUnion, exists_prop, and_assoc]

/-- Membership characterization for `Dynamics.sphereJuliaSet`. -/
@[simp, grind =]
theorem mem_sphereJuliaSet_iff {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {z : OnePoint ℂ} : z ∈ sphereJuliaSet E f ↔ z ∉ sphereFatouSet E f := Iff.rfl

/-- The complement of `sphereFatouSet E f` is `sphereJuliaSet E f`. -/
@[simp]
theorem compl_sphereFatouSet (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) :
    (sphereFatouSet E f)ᶜ = sphereJuliaSet E f := rfl

/-- The complement of `sphereJuliaSet E f` is `sphereFatouSet E f`. -/
@[simp]
theorem compl_sphereJuliaSet (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) :
    (sphereJuliaSet E f)ᶜ = sphereFatouSet E f := compl_compl _

/-- The spherical Fatou and Julia sets relative to `E` are disjoint. -/
theorem disjoint_sphereFatouSet_sphereJuliaSet (E : Set (OnePoint ℂ))
    (f : OnePoint ℂ → OnePoint ℂ) : Disjoint (sphereFatouSet E f) (sphereJuliaSet E f) :=
  disjoint_compl_right

/-- The spherical Fatou and Julia sets relative to `E` partition `OnePoint ℂ`. -/
theorem sphereFatouSet_union_sphereJuliaSet (E : Set (OnePoint ℂ))
    (f : OnePoint ℂ → OnePoint ℂ) : sphereFatouSet E f ∪ sphereJuliaSet E f = Set.univ :=
  union_compl_self _

/-- The spherical Fatou set `sphereFatouSet E f` is open in `OnePoint ℂ`. -/
theorem isOpen_sphereFatouSet (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) :
    IsOpen (sphereFatouSet E f) := isOpen_iUnion fun _ ↦ isOpen_iUnion fun h ↦ h.1

/-- The spherical Julia set `sphereJuliaSet E f` is closed in `OnePoint ℂ`. -/
theorem isClosed_sphereJuliaSet (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) :
    IsClosed (sphereJuliaSet E f) := (isOpen_sphereFatouSet E f).isClosed_compl

/-- Every open set `U` on which `f` is spherically iterate-normal relative to `E` lies in
`sphereFatouSet E f`. -/
theorem subset_sphereFatouSet_of_isNormalIterateOn {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)} (hU : IsOpen U)
    (hN : IsNormalIterateOn E f U) : U ⊆ sphereFatouSet E f :=
  fun _ hz ↦ mem_sphereFatouSet_iff.mpr ⟨U, hU, hN, hz⟩

/-- The spherical Fatou set `sphereFatouSet E f` lies in the regular domain `Eᶜ`. -/
theorem sphereFatouSet_subset_compl (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) :
    sphereFatouSet E f ⊆ Eᶜ := by
  rintro z hz; obtain ⟨U, -, hN, hzU⟩ := mem_sphereFatouSet_iff.mp hz; exact hN.subset_compl hzU

/-- The singularity set `E` is contained in the spherical Julia set `sphereJuliaSet E f`. -/
theorem singularitySet_subset_sphereJuliaSet (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) :
    E ⊆ sphereJuliaSet E f := fun _ hzE hzF ↦ sphereFatouSet_subset_compl E f hzF hzE

/-- Normality is a local property: `{f^[n]}` is spherically normal on `sphereFatouSet E f`. -/
theorem isNormalIterateOn_sphereFatouSet (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) :
    IsNormalIterateOn E f (sphereFatouSet E f) := by
  refine ⟨sphereFatouSet_subset_compl E f, fun n z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨U, -, hN, hzU⟩ := mem_sphereFatouSet_iff.mp hz; exact hN.mapsTo_iterate n hzU
  · obtain ⟨U, hU, hN, hzU⟩ := mem_sphereFatouSet_iff.mp hz
    intro W hW
    have h_eq := hN.equicontinuousOn z hzU W hW
    rwa [hU.nhdsWithin_eq hzU, ← (isOpen_sphereFatouSet E f).nhdsWithin_eq hz] at h_eq

/-- Positive non-vacuity witness: the spherical Fatou set of `id` relative to `∅` is `Set.univ`. -/
theorem sphereFatouSet_empty_id : sphereFatouSet ∅ (id : OnePoint ℂ → OnePoint ℂ) = Set.univ := by
  refine eq_univ_of_forall fun z ↦ subset_sphereFatouSet_of_isNormalIterateOn isOpen_univ
    ⟨by simp, fun _ _ _ ↦ by simp, fun x₀ _ W hW ↦ ?_⟩ (mem_univ z)
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_uniformity_dist.mp hW
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Metric.tendsto_nhds.mp riemannSphereEquiv.continuous.continuousAt.tendsto ε hε)] with x hx n
  simp only [Function.iterate_id, Function.comp_apply, id_eq]
  exact hεW (by simpa [dist_comm] using hx)

/-- Companion witness: the spherical Julia set of `id` relative to `∅` is empty. -/
theorem sphereJuliaSet_empty_id : sphereJuliaSet ∅ (id : OnePoint ℂ → OnePoint ℂ) = ∅ := by
  rw [sphereJuliaSet_def, sphereFatouSet_empty_id, compl_univ]

/-- Non-vacuity witness for nonempty singularity sets: `sphereFatouSet univ f = ∅`. -/
theorem sphereFatouSet_univ (f : OnePoint ℂ → OnePoint ℂ) : sphereFatouSet Set.univ f = ∅ :=
  subset_empty_iff.mp (by simpa using sphereFatouSet_subset_compl Set.univ f)

/-- Companion witness: `sphereJuliaSet univ f = univ`. -/
theorem sphereJuliaSet_univ (f : OnePoint ℂ → OnePoint ℂ) :
    sphereJuliaSet Set.univ f = Set.univ := by
  rw [sphereJuliaSet_def, sphereFatouSet_univ, compl_empty]

end Dynamics
