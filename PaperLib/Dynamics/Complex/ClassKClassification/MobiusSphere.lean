module

public import PaperLib.Analysis.Complex.PicardMontel
public import PaperLib.Dynamics.Complex.ClassK.Connectivity
public import PaperLib.Dynamics.Complex.ClassK.Properties

import PaperLib.Analysis.Complex.MeromorphicNormal.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity

/-!
# Möbius Conjugation, Spherical Montel, and Meromorphic Great Picard for Class $\mathbb{K}$

Foundational geometric and normal-family tools on `OnePoint ℂ` for the global Fatou–Julia and
invariant-component classification of class $\mathbb{K}$ maps:

1. **Möbius conjugation and multiplier invariance**: conjugation by `Homeomorph.smul m`
   (`m : GL (Fin 2) ℂ`) preserves `IsClassK`, `IsMobiusSphere`, `iterateDom`, `sphereFatouSet`,
   `sphereJuliaSet`, fixed-point multipliers `mfderiv 𝓘(ℂ) 𝓘(ℂ) g z (1 : ℂ)`, and all five
   invariant Fatou component classes (`IsAttractingBasin`, `IsParabolicBasin`, `IsSiegelDisk`,
   `IsHermanRing`, `IsBakerDomain`).
2. **Co-countable connectedness and analytic identity/countability**: complements of countable
   subsets of `OnePoint ℂ` (in particular `iterateDom E f k`) are preconnected, yielding an
   analytic identity/countability dichotomy and countability of fixed points, fibers, and critical
   points of iterates on `iterateDom E f k`.
3. **Three-value spherical Montel criterion**: any open set $W \subseteq E^c$ mapped into $E^c$ by
   all iterates on which $f^{[n]}$ ($n \ge N_0$) omits three distinct points of `OnePoint ℂ`
   satisfies `IsNormalIterateOn E f W`.
4. **Removable singularity and meromorphic Great Picard**: any holomorphic map into `OnePoint ℂ`
   on a punctured ball omitting three distinct values extends holomorphically across the puncture,
   and at every singularity $z \in E$ of $f \in \mathbb{K}$ and every open $V \ni z$, the image
   $f(V \cap E^c)$ omits at most two points of `OnePoint ℂ`.

## Main declarations

* `Dynamics.IsClassK.conj_smul`, `Dynamics.isMobiusSphere_conj_smul_iff`,
  `Dynamics.iterate_conj_smul`, `Dynamics.iterateDom_conj_smul`,
  `Dynamics.sphereFatouSet_conj_smul`, `Dynamics.sphereJuliaSet_conj_smul`,
  `Dynamics.mfderiv_conj_smul_of_fixedPt`
* `Dynamics.IsInvariantFatouComponent.conj_smul`, `Dynamics.IsAttractingBasin.conj_smul`,
  `Dynamics.IsParabolicBasin.conj_smul`, `Dynamics.IsSiegelDisk.conj_smul`,
  `Dynamics.IsHermanRing.conj_smul`, `Dynamics.IsBakerDomain.conj_smul`
* `Dynamics.isPreconnected_compl_of_countable_onePoint`,
  `Dynamics.IsClassK.isPreconnected_iterateDom`,
  `Dynamics.eqOn_or_countable_eq_of_mdifferentiableOn`,
  `Dynamics.IsClassK.not_eqOn_iterate_id_of_isOpen`,
  `Dynamics.IsClassK.countable_fixedPts_iterateDom`,
  `Dynamics.IsClassK.countable_preimage_iterateDom`,
  `Dynamics.IsClassK.countable_criticalPts_iterateDom`
* `Dynamics.isNormalIterateOn_of_omits_three`
* `Dynamics.exists_mdifferentiableOn_extension_of_omits_three`,
  `Dynamics.IsClassK.exists_mem_inter_compl_eq_of_three`,
  `Dynamics.IsClassK.ncard_compl_image_inter_le_two`
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric OnePoint Set Topology
open scoped ContDiff Manifold OnePoint

/-! ### Section 1: Möbius Conjugation and Fixed-Point Multipliers -/

section MobiusConjugation

private lemma mdifferentiable_smul_gl (m : GL (Fin 2) ℂ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : OnePoint ℂ ↦ m • x) :=
  (contMDiff_const_smul (I := 𝓘(ℂ)) (M := OnePoint ℂ) (n := ω) m).mdifferentiable (by simp)

/-- Conjugating a class-$\mathbb{K}$ map $(E, f)$ by `Homeomorph.smul m`
($m \in \mathrm{GL}_2(\mathbb{C})$) yields a class-$\mathbb{K}$ map with singularity set
`Homeomorph.smul m '' E`. -/
theorem IsClassK.conj_smul {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (m : GL (Fin 2) ℂ) :
    IsClassK (Homeomorph.smul m '' E)
      (Homeomorph.smul m ∘ f ∘ (Homeomorph.smul m).symm) := by
  let hm : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul m
  let f' : OnePoint ℂ → OnePoint ℂ := hm ∘ f ∘ hm.symm
  have hm_md := mdifferentiable_smul_gl m
  have hmi_md := mdifferentiable_smul_gl m⁻¹
  have hE'_compl : (hm '' E)ᶜ = hm '' Eᶜ := by
    ext y
    simp only [mem_compl_iff, mem_image]
    exact ⟨fun hy ↦ ⟨hm.symm y, fun h ↦ hy ⟨hm.symm y, h, hm.apply_symm_apply y⟩,
        hm.apply_symm_apply y⟩,
      fun ⟨x, hx, hxy⟩ ⟨z, hz, hzy⟩ ↦ hx (hm.injective (hxy.trans hzy.symm) ▸ hz)⟩
  refine isClassK_of_dense_image (hm.isClosedMap _ hf.isClosed) (hf.countable.image hm)
    (fun y hy ↦ ?_) (fun y hy hconst ↦ ?_) (fun y hy V hV hyV ↦ ?_)
  · obtain ⟨x, hxE, rfl⟩ := hE'_compl ▸ hy
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ((fun w : OnePoint ℂ ↦ m • w) ∘ f) (m⁻¹ • hm x) := by
      simpa [hm] using (hm_md (f x)).comp x (hf.mdifferentiableAt hxE)
    exact (h1.comp (hm x) (hmi_md (hm x))).mdifferentiableWithinAt
  · obtain ⟨x, hxE, rfl⟩ := hE'_compl ▸ hy
    obtain ⟨c, hc⟩ := hconst.eventuallyEq_const
    refine hf.not_eventuallyConst hxE (eventuallyConst_iff_exists_eventuallyEq.mpr ⟨f x, ?_⟩)
    filter_upwards [hm.continuous.continuousAt.tendsto.eventually hc] with w hw
    exact hm.injective (by simpa [f', hm] using hw.trans hc.self_of_nhds.symm)
  · obtain ⟨x, hxE, rfl⟩ := hy
    have him : hm '' (f '' ((hm.symm '' V) ∩ Eᶜ)) ⊆ f' '' (V ∩ (hm '' E)ᶜ) := by
      rintro _ ⟨_, ⟨w, ⟨⟨v, hvV, hvw⟩, hwE⟩, rfl⟩, rfl⟩
      exact ⟨hm w, ⟨by simpa [← hvw] using hvV, hE'_compl ▸ ⟨w, hwE, rfl⟩⟩, by simp [f']⟩
    have hd_pre := hf.dense_image hxE (hm.symm.isOpenMap _ hV) ⟨hm x, hyV, hm.symm_apply_apply x⟩
    refine Dense.mono him fun z ↦ ?_
    rw [← hm.image_closure]
    exact ⟨hm.symm z, hd_pre (hm.symm z), hm.apply_symm_apply z⟩

/-- Conjugation by `Homeomorph.smul m` preserves `IsMobiusSphere`. -/
theorem isMobiusSphere_conj_smul_iff {f : OnePoint ℂ → OnePoint ℂ} (m : GL (Fin 2) ℂ) :
    IsMobiusSphere (Homeomorph.smul m ∘ f ∘ (Homeomorph.smul m).symm) ↔ IsMobiusSphere f := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨m⁻¹ * g * m, ?_⟩
    funext x
    have hx := congrFun hg (m • x)
    simp only [Function.comp_apply, Homeomorph.smul_apply, Homeomorph.smul_symm_apply,
      inv_smul_smul] at hx
    have hx' : m⁻¹ • (m • f x) = m⁻¹ • (g • (m • x)) := congrArg (fun y ↦ m⁻¹ • y) hx
    simpa [mul_smul, inv_smul_smul] using hx'
  · rintro ⟨g, rfl⟩
    exact ⟨m * g * m⁻¹, funext fun x ↦ by simp [mul_smul]⟩

/-- The $n$-th iterate of a Möbius conjugate equals the Möbius conjugate of $f^{[n]}$. -/
theorem iterate_conj_smul (f : OnePoint ℂ → OnePoint ℂ) (m : GL (Fin 2) ℂ) :
    ∀ n : ℕ, (Homeomorph.smul m ∘ f ∘ (Homeomorph.smul m).symm)^[n] =
      Homeomorph.smul m ∘ f^[n] ∘ (Homeomorph.smul m).symm
  | 0 => funext fun x ↦ by simp
  | n + 1 => funext fun x ↦ by
    rw [Function.iterate_succ_apply', iterate_conj_smul f m n]
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply, Function.iterate_succ_apply']

/-- Iterate domains commute with Möbius conjugation `Homeomorph.smul m`. -/
theorem iterateDom_conj_smul (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (m : GL (Fin 2) ℂ) (n : ℕ) :
    iterateDom (Homeomorph.smul m '' E)
      (Homeomorph.smul m ∘ f ∘ (Homeomorph.smul m).symm) n =
      Homeomorph.smul m '' iterateDom E f n := by
  let hm : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul m
  ext y
  refine ⟨fun hy ↦ ⟨hm.symm y, ?_, hm.apply_symm_apply y⟩, ?_⟩
  · rw [mem_iterateDom_iff] at hy ⊢
    intro k hk hkE
    have h1 := hy k hk
    rw [iterate_conj_smul f m k] at h1
    exact h1 ⟨f^[k] (hm.symm y), hkE, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rw [mem_iterateDom_iff] at hx ⊢
    rintro k hk ⟨z, hzE, hzk⟩
    rw [iterate_conj_smul f m k] at hzk
    have hzk' : hm (f^[k] x) = hm z := by simpa [hm] using hzk.symm
    exact hx k hk ((hm.injective hzk').symm ▸ hzE)

private lemma image_sphereFatouSet_subset_conj_smul (E : Set (OnePoint ℂ))
    (f : OnePoint ℂ → OnePoint ℂ) (m : GL (Fin 2) ℂ) :
    Homeomorph.smul m '' sphereFatouSet E f ⊆
      sphereFatouSet (Homeomorph.smul m '' E)
        (Homeomorph.smul m ∘ f ∘ (Homeomorph.smul m).symm) := by
  let hm : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul m
  let f' : OnePoint ℂ → OnePoint ℂ := hm ∘ f ∘ hm.symm
  let M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have : CompactSpace M := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let ψ : M ≃ₜ M := riemannSphereEquiv.symm.trans (hm.trans riemannSphereEquiv)
  rintro _ ⟨z, hzF, rfl⟩
  obtain ⟨W, hWo, hNW, hzW⟩ := mem_sphereFatouSet_iff.mp hzF
  obtain ⟨hsub, hmaps, heq_norm⟩ := isNormalIterateOn_iff.mp hNW
  refine mem_sphereFatouSet_iff.mpr
    ⟨hm '' W, hm.isOpenMap _ hWo, isNormalIterateOn_iff.mpr ⟨?_, ?_, ?_⟩, ⟨z, hzW, rfl⟩⟩
  · rintro _ ⟨x, hxW, rfl⟩ ⟨y, hyE, hyx⟩
    exact hsub hxW (hm.injective hyx ▸ hyE)
  · rintro n _ ⟨x, hxW, rfl⟩ ⟨y, hyE, hyeq⟩
    have h1 : f'^[n] (hm x) = hm (f^[n] x) := by
      change (hm ∘ f ∘ hm.symm)^[n] (hm x) = hm (f^[n] x)
      rw [iterate_conj_smul f m n]
      simp [hm]
    exact hmaps n hxW (hm.injective (hyeq.trans h1) ▸ hyE)
  · rintro _ ⟨x₀, hx₀W, rfl⟩ W₀ hW₀
    obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_uniformity_dist.mp hW₀
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous ψ.continuous) ε hε
    have heq := heq_norm x₀ hx₀W _ (Metric.dist_mem_uniformity hδ)
    have htend : Tendsto hm.symm (𝓝[hm '' W] (hm x₀)) (𝓝[W] x₀) := by
      have him : hm.symm '' (hm '' W) = W := by
        ext u
        refine ⟨?_, fun h ↦ ⟨hm u, ⟨u, h, rfl⟩, hm.symm_apply_apply u⟩⟩
        rintro ⟨_, ⟨v, hv, rfl⟩, h⟩
        rw [← h, hm.symm_apply_apply]
        exact hv
      simpa only [hm.symm_apply_apply, him] using
        (hm.symm.continuous.continuousWithinAt (s := hm '' W) (x := hm x₀)).tendsto_nhdsWithin
          (mapsTo_image hm.symm (hm '' W))
    filter_upwards [htend.eventually heq] with x hx n
    have hfn : ∀ u : OnePoint ℂ, riemannSphereEquiv (f'^[n] u) =
        ψ (riemannSphereEquiv (f^[n] (hm.symm u))) := fun u ↦ by
      have h1 : f'^[n] u = hm (f^[n] (hm.symm u)) := by
        change (hm ∘ f ∘ hm.symm)^[n] u = hm (f^[n] (hm.symm u))
        rw [iterate_conj_smul f m n]
        rfl
      simp [ψ, h1]
    dsimp only [Function.comp_apply]
    rw [hfn (hm x₀), hfn x, hm.symm_apply_apply]
    exact hε_sub (hδ_sub (hx n))

/-- The spherical Fatou set commutes with Möbius conjugation `Homeomorph.smul m`. -/
theorem sphereFatouSet_conj_smul (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (m : GL (Fin 2) ℂ) :
    sphereFatouSet (Homeomorph.smul m '' E)
      (Homeomorph.smul m ∘ f ∘ (Homeomorph.smul m).symm) =
      Homeomorph.smul m '' sphereFatouSet E f := by
  let hm : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul m
  refine Subset.antisymm ?_ (image_sphereFatouSet_subset_conj_smul E f m)
  intro y hy
  have hback := image_sphereFatouSet_subset_conj_smul (hm '' E) (hm ∘ f ∘ hm.symm) m⁻¹
    ⟨y, hy, rfl⟩
  have hE : Homeomorph.smul m⁻¹ '' (hm '' E) = E := by
    ext u
    simp only [mem_image, Homeomorph.smul_apply]
    refine ⟨?_, fun h ↦ ⟨m • u, ⟨u, h, rfl⟩, inv_smul_smul m u⟩⟩
    rintro ⟨_, ⟨v, hv, rfl⟩, h⟩
    have hvu : v = u := by simpa [hm, inv_smul_smul] using h
    exact hvu ▸ hv
  have hf_eq : Homeomorph.smul m⁻¹ ∘ (hm ∘ f ∘ hm.symm) ∘ (Homeomorph.smul m⁻¹).symm = f := by
    ext u
    simp [hm]
  rw [hE, hf_eq] at hback
  exact ⟨hm.symm y, hback, hm.apply_symm_apply y⟩

/-- The spherical Julia set commutes with Möbius conjugation `Homeomorph.smul m`. -/
theorem sphereJuliaSet_conj_smul (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ)
    (m : GL (Fin 2) ℂ) :
    sphereJuliaSet (Homeomorph.smul m '' E)
      (Homeomorph.smul m ∘ f ∘ (Homeomorph.smul m).symm) =
      Homeomorph.smul m '' sphereJuliaSet E f := by
  let hm : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul m
  rw [sphereJuliaSet_def, sphereJuliaSet_def, sphereFatouSet_conj_smul]
  ext y
  simp only [mem_compl_iff, mem_image]
  exact ⟨fun hy ↦ ⟨hm.symm y, fun h ↦ hy ⟨hm.symm y, h, hm.apply_symm_apply y⟩,
      hm.apply_symm_apply y⟩,
    fun ⟨x, hx, hxy⟩ ⟨z, hz, hzy⟩ ↦ hx (hm.injective (hxy.trans hzy.symm) ▸ hz)⟩

/-- **Multiplier invariance under Möbius conjugation**: at a holomorphic fixed point $g(z) = z$ on
`OnePoint ℂ`, the `1`-vector evaluation of `mfderiv` of
`Homeomorph.smul m ∘ g ∘ (Homeomorph.smul m).symm` at `Homeomorph.smul m z` equals that of `g` at
`z`. -/
theorem mfderiv_conj_smul_of_fixedPt {g : OnePoint ℂ → OnePoint ℂ} {z : OnePoint ℂ}
    (hg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z) (hfix : g z = z) (m : GL (Fin 2) ℂ) :
    (mfderiv 𝓘(ℂ) 𝓘(ℂ) (Homeomorph.smul m ∘ g ∘ (Homeomorph.smul m).symm)
      (Homeomorph.smul m z) (1 : ℂ) : ℂ) =
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) g z (1 : ℂ) : ℂ) := by
  let ψ : OnePoint ℂ → OnePoint ℂ := fun x ↦ m • x
  let ψi : OnePoint ℂ → OnePoint ℂ := fun x ↦ m⁻¹ • x
  have hψ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψ := mdifferentiable_smul_gl m
  have hψi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψi := mdifferentiable_smul_gl m⁻¹
  let y : OnePoint ℂ := ψ z
  have hψiy : ψi y = z := inv_smul_smul m z
  have hgψiy : g (ψi y) = z := by rw [hψiy, hfix]
  have hconj_eq : Homeomorph.smul m ∘ g ∘ (Homeomorph.smul m).symm = ψ ∘ (g ∘ ψi) := rfl
  have hm_y : Homeomorph.smul m z = y := rfl
  rw [hconj_eq, hm_y]
  have hmd_gψi : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g ∘ ψi) y :=
    (hψiy.symm ▸ hg).comp y (hψi y)
  have hc1 := mfderiv_comp y (hgψiy.symm ▸ hψ z) hmd_gψi
  have hc2 := mfderiv_comp y (hψiy.symm ▸ hg) (hψi y)
  have hid_eq : ψ ∘ ψi = id := by
    ext x
    exact smul_inv_smul m x
  have hc_id := mfderiv_comp y (hψiy.symm ▸ hψ z) (hψi y)
  rw [hid_eq, mfderiv_id] at hc_id
  let L : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) ψ (g (ψi y))
  let A : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) g (ψi y)
  let M : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) ψi y
  have hLA : (mfderiv 𝓘(ℂ) 𝓘(ℂ) (ψ ∘ (g ∘ ψi)) y (1 : ℂ) : ℂ) = L (A (M (1 : ℂ))) := by
    rw [hc1, hc2]
    rfl
  have hLM : L (M (1 : ℂ)) = (1 : ℂ) := by
    have h1 := (ContinuousLinearMap.ext_iff.mp hc_id (1 : ℂ)).symm
    change mfderiv 𝓘(ℂ) 𝓘(ℂ) ψ (ψi y) (M (1 : ℂ)) = (1 : ℂ) at h1
    have hL_eq : L = mfderiv 𝓘(ℂ) 𝓘(ℂ) ψ (ψi y) := by
      dsimp only [L]
      rw [hgψiy, hψiy]
    rw [hL_eq]
    exact h1
  have hA_eq : (mfderiv 𝓘(ℂ) 𝓘(ℂ) g z (1 : ℂ) : ℂ) = A (1 : ℂ) := by
    dsimp only [A]
    rw [hψiy]
    rfl
  rw [hLA, hA_eq]
  have hM1 : M (1 : ℂ) * L (1 : ℂ) = 1 := by
    have h := L.map_smul (M (1 : ℂ)) (1 : ℂ)
    simp only [smul_eq_mul, mul_one] at h
    exact h.symm.trans hLM
  have hcalc : L (A (M (1 : ℂ))) = A (1 : ℂ) * (M (1 : ℂ) * L (1 : ℂ)) := by
    have h1 := A.map_smul (M (1 : ℂ)) (1 : ℂ)
    have h2 := L.map_smul (M (1 : ℂ) * A (1 : ℂ)) (1 : ℂ)
    simp only [smul_eq_mul, mul_one] at h1 h2
    rw [h1, h2]
    ring
  rw [hcalc, hM1, mul_one]

/-! ### Section 2: Möbius Invariance of Invariant Fatou Component Classes -/

/-- Möbius conjugation preserves `IsInvariantFatouComponent`. -/
theorem IsInvariantFatouComponent.conj_smul {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} (hU : IsInvariantFatouComponent E f U) (m : GL (Fin 2) ℂ) :
    IsInvariantFatouComponent (Homeomorph.smul m '' E)
      (Homeomorph.smul m ∘ f ∘ (Homeomorph.smul m).symm) (Homeomorph.smul m '' U) := by
  let hm : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul m
  obtain ⟨hFC, hmaps⟩ := isInvariantFatouComponent_iff.mp hU
  obtain ⟨z₀, hz₀F, hz₀_eq⟩ := isFatouComponent_iff.mp hFC
  refine isInvariantFatouComponent_iff.mpr ⟨isFatouComponent_iff.mpr
    ⟨hm z₀, (sphereFatouSet_conj_smul E f m).symm ▸ ⟨z₀, hz₀F, rfl⟩, ?_⟩, ?_⟩
  · rw [sphereFatouSet_conj_smul E f m, ← hm.image_connectedComponentIn hz₀F, hz₀_eq]
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨f z, hmaps hz, by simp⟩

private lemma tendsto_iterate_conj_smul {f : OnePoint ℂ → OnePoint ℂ} {z z₀ : OnePoint ℂ}
    (hlim : Tendsto (fun n ↦ f^[n] z) atTop (𝓝 z₀)) (m : GL (Fin 2) ℂ) :
    Tendsto (fun n ↦ (Homeomorph.smul m ∘ f ∘ (Homeomorph.smul m).symm)^[n] (Homeomorph.smul m z))
      atTop (𝓝 (Homeomorph.smul m z₀)) := by
  let hm : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul m
  refine (hm.continuous.continuousAt.tendsto.comp hlim).congr fun n ↦ ?_
  change hm (f^[n] z) = (hm ∘ f ∘ hm.symm)^[n] (hm z)
  rw [iterate_conj_smul f m n]
  simp [hm]

private lemma bijOn_comp_smul_local {S : Set ℂ} {U : Set (OnePoint ℂ)} {φ : ℂ → OnePoint ℂ}
    (hbij : BijOn φ S U) (m : GL (Fin 2) ℂ) :
    BijOn (Homeomorph.smul m ∘ φ) S (Homeomorph.smul m '' U) := by
  let hm : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul m
  refine ⟨fun w hw ↦ ⟨φ w, hbij.mapsTo hw, rfl⟩,
    fun w₁ hw₁ w₂ hw₂ heq ↦ hbij.injOn hw₁ hw₂ (hm.injective heq), ?_⟩
  rintro _ ⟨y, hyU, rfl⟩
  obtain ⟨w, hwS, rfl⟩ := hbij.surjOn hyU
  exact ⟨w, hwS, rfl⟩

/-- Möbius conjugation preserves `IsAttractingBasin` for class-$\mathbb{K}$ maps. -/
theorem IsAttractingBasin.conj_smul {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} (hf : IsClassK E f) (hA : IsAttractingBasin E f U)
    (m : GL (Fin 2) ℂ) :
    IsAttractingBasin (Homeomorph.smul m '' E)
      (Homeomorph.smul m ∘ f ∘ (Homeomorph.smul m).symm) (Homeomorph.smul m '' U) := by
  let hm : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul m
  obtain ⟨hU, z₀, hz₀U, hfix, hnorm, hlim⟩ := isAttractingBasin_iff.mp hA
  refine isAttractingBasin_iff.mpr ⟨hU.conj_smul m, hm z₀, ⟨z₀, hz₀U, rfl⟩, by simp [hm, hfix],
    ?_, ?_⟩
  · have hmf := mfderiv_conj_smul_of_fixedPt (hf.mdifferentiableAt (hU.1.subset_compl hz₀U)) hfix m
    rwa [congrArg (@norm ℂ _) hmf]
  · rintro _ ⟨z, hzU, rfl⟩
    exact tendsto_iterate_conj_smul (hlim z hzU) m

/-- Möbius conjugation preserves `IsParabolicBasin`. -/
theorem IsParabolicBasin.conj_smul {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} (hP : IsParabolicBasin E f U) (m : GL (Fin 2) ℂ) :
    IsParabolicBasin (Homeomorph.smul m '' E)
      (Homeomorph.smul m ∘ f ∘ (Homeomorph.smul m).symm) (Homeomorph.smul m '' U) := by
  let hm : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul m
  obtain ⟨hU, z₀, ⟨hz₀_fr, hz₀_Ec⟩, hfix, hlim⟩ := isParabolicBasin_iff.mp hP
  refine isParabolicBasin_iff.mpr ⟨hU.conj_smul m, hm z₀,
    ⟨hm.image_frontier U ▸ ⟨z₀, hz₀_fr, rfl⟩,
      fun ⟨w, hwE, hweq⟩ ↦ hz₀_Ec (hm.injective hweq ▸ hwE)⟩,
    by simp [hm, hfix], ?_⟩
  rintro _ ⟨z, hzU, rfl⟩
  exact tendsto_iterate_conj_smul (hlim z hzU) m

/-- Möbius conjugation preserves `IsSiegelDisk`. -/
theorem IsSiegelDisk.conj_smul {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} (hS : IsSiegelDisk E f U) (m : GL (Fin 2) ℂ) :
    IsSiegelDisk (Homeomorph.smul m '' E)
      (Homeomorph.smul m ∘ f ∘ (Homeomorph.smul m).symm) (Homeomorph.smul m '' U) := by
  let hm : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul m
  obtain ⟨hU, φ, θ, hirr, hbij, hmd, hconj⟩ := isSiegelDisk_iff.mp hS
  have hm_md := mdifferentiable_smul_gl m
  refine isSiegelDisk_iff.mpr ⟨hU.conj_smul m, hm ∘ φ, θ, hirr, bijOn_comp_smul_local hbij m,
    fun z hz ↦ ((hm_md (φ z)).comp z
      ((hmd z hz).mdifferentiableAt (isOpen_ball.mem_nhds hz))).mdifferentiableWithinAt,
    fun w hw ↦ by simp [hm, hconj w hw]⟩

/-- Möbius conjugation preserves `IsHermanRing`. -/
theorem IsHermanRing.conj_smul {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} (hH : IsHermanRing E f U) (m : GL (Fin 2) ℂ) :
    IsHermanRing (Homeomorph.smul m '' E)
      (Homeomorph.smul m ∘ f ∘ (Homeomorph.smul m).symm) (Homeomorph.smul m '' U) := by
  let hm : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul m
  obtain ⟨hU, r, φ, θ, hr0, hr1, hirr, hbij, hmd, hconj⟩ := isHermanRing_iff.mp hH
  have hm_md := mdifferentiable_smul_gl m
  have hA_open : IsOpen {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  refine isHermanRing_iff.mpr ⟨hU.conj_smul m, r, hm ∘ φ, θ, hr0, hr1, hirr,
    bijOn_comp_smul_local hbij m,
    fun z hz ↦ ((hm_md (φ z)).comp z
      ((hmd z hz).mdifferentiableAt (hA_open.mem_nhds hz))).mdifferentiableWithinAt,
    fun w hw ↦ by simp [hm, hconj w hw]⟩

/-- Möbius conjugation preserves `IsBakerDomain`. -/
theorem IsBakerDomain.conj_smul {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} (hB : IsBakerDomain E f U) (m : GL (Fin 2) ℂ) :
    IsBakerDomain (Homeomorph.smul m '' E)
      (Homeomorph.smul m ∘ f ∘ (Homeomorph.smul m).symm) (Homeomorph.smul m '' U) := by
  let hm : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul m
  obtain ⟨hU, z₀, ⟨hz₀_fr, hz₀_E⟩, hlim⟩ := isBakerDomain_iff.mp hB
  refine isBakerDomain_iff.mpr ⟨hU.conj_smul m, hm z₀,
    ⟨hm.image_frontier U ▸ ⟨z₀, hz₀_fr, rfl⟩, ⟨z₀, hz₀_E, rfl⟩⟩, ?_⟩
  rintro _ ⟨z, hzU, rfl⟩
  exact tendsto_iterate_conj_smul (hlim z hzU) m

end MobiusConjugation

/-! ### Section 3: Co-countable Connectedness and Analytic Identity/Countability -/

section CocountableAndIdentity

private lemma not_countable_real_univ : ¬ (Set.univ : Set ℝ).Countable := by
  intro hcnt
  have hcard :=
    Cardinal.le_aleph0_iff_set_countable.mpr (hcnt.mono (subset_univ (Set.Ioo (0 : ℝ) 1)))
  rw [Cardinal.mk_Ioo_real zero_lt_one] at hcard
  exact Cardinal.aleph0_lt_continuum.not_ge hcard

private lemma not_countable_isOpen_onePoint {U : Set (OnePoint ℂ)} (hU : IsOpen U)
    (hUne : U.Nonempty) : ¬ U.Countable := by
  intro hUcnt
  obtain ⟨z, hz⟩ := hUne
  let c := chartAt ℂ z
  have hzc : z ∈ c.source := mem_chart_source ℂ z
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (c.isOpen_image_of_subset_source (hU.inter c.open_source) inter_subset_right)
    (c z) ⟨z, ⟨hz, hzc⟩, rfl⟩
  have hsub : c.symm '' Metric.ball (c z) r ⊆ U := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨u, ⟨huU, huc⟩, rfl⟩ := hball hw
    rwa [c.left_inv huc]
  have hball_t : Metric.ball (c z) r ⊆ c.target := fun w hw ↦ by
    obtain ⟨u, ⟨_, huc⟩, rfl⟩ := hball hw
    exact c.map_source huc
  have hball_cnt : (Metric.ball (c z) r).Countable :=
    (Equiv.Set.imageOfInjOn c.symm _ (c.symm.injOn.mono hball_t)).countable_iff.mpr
      (hUcnt.mono hsub).to_subtype
  have hinj : Function.Injective (fun t : ℝ ↦ c z + (t : ℂ)) :=
    fun _ _ h ↦ Complex.ofReal_injective (add_left_cancel h)
  have hmaps : MapsTo (fun t : ℝ ↦ c z + (t : ℂ)) (Set.Ioo 0 r) (Metric.ball (c z) r) :=
    fun t ht ↦ by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ht.1]
      exact ht.2
  have hcard := Cardinal.le_aleph0_iff_set_countable.mpr ((hball_cnt.preimage hinj).mono hmaps)
  rw [Cardinal.mk_Ioo_real hr] at hcard
  exact Cardinal.aleph0_lt_continuum.not_ge hcard

private lemma isPreconnected_compl_of_countable_complex {S : Set ℂ} (hS : S.Countable) :
    IsPreconnected Sᶜ := by
  by_cases hne : Sᶜ.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hpc : IsPathConnected Sᶜ := by
      refine ⟨x₀, hx₀, fun y hy ↦ ?_⟩
      by_cases hxy : y = x₀
      · subst hxy
        exact JoinedIn.refl hx₀
      · have hdiff : y - x₀ ≠ 0 := sub_ne_zero.mpr hxy
        let param : ℂ → ℝ := fun z ↦
          let w := (z - x₀) / (y - x₀)
          w.im / min w.re (1 - w.re)
        have hbad_cnt : (param '' S).Countable := hS.image param
        have hex_t : ∃ t : ℝ, t ∉ param '' S := by
          by_contra hall
          push Not at hall
          exact not_countable_real_univ (hbad_cnt.mono fun t _ ↦ hall t)
        obtain ⟨t, ht⟩ := hex_t
        let γ : ℝ → ℂ := fun u ↦
          let u₀ : ℝ := max 0 (min 1 u)
          x₀ + (y - x₀) * ((u₀ : ℂ) + ((min u₀ (1 - u₀) * t : ℝ) : ℂ) * Complex.I)
        have hγ_cont : Continuous γ := by
          have hu₀ : Continuous (fun u : ℝ ↦ max (0 : ℝ) (min 1 u)) :=
            continuous_const.max (continuous_const.min continuous_id)
          have hmin : Continuous (fun u : ℝ ↦
              min (max (0 : ℝ) (min 1 u)) (1 - max (0 : ℝ) (min 1 u))) :=
            hu₀.min (continuous_const.sub hu₀)
          exact continuous_const.add (continuous_const.mul
            ((Complex.continuous_ofReal.comp hu₀).add
              ((Complex.continuous_ofReal.comp (hmin.mul continuous_const)).mul continuous_const)))
        let p : Path x₀ y :=
          { toFun := fun u : unitInterval ↦ γ u.val
            continuous_toFun := hγ_cont.comp continuous_subtypeVal
            source' := by simp [γ]
            target' := by simp [γ] }
        refine ⟨p, fun u ↦ ?_⟩
        intro hmemS
        have hu₀_eq : max (0 : ℝ) (min 1 (u : ℝ)) = (u : ℝ) := by
          rw [min_eq_right u.property.2]
          exact max_eq_right u.property.1
        have hp_eq : p u =
            x₀ + (y - x₀) * (((u : ℝ) : ℂ) +
              ((min (u : ℝ) (1 - (u : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
          change γ (u : ℝ) = _
          simp only [γ, hu₀_eq]
        by_cases hu0 : (u : ℝ) = 0
        · have hp0 : x₀ + (y - x₀) * (((0 : ℝ) : ℂ) +
              ((min (0 : ℝ) (1 - (0 : ℝ)) * t : ℝ) : ℂ) * Complex.I) = x₀ := by
            simp
          rw [hp_eq, hu0, hp0] at hmemS
          exact hx₀ hmemS
        · by_cases hu1 : (u : ℝ) = 1
          · rw [hp_eq, hu1] at hmemS
            have hpy : x₀ + (y - x₀) * (((1 : ℝ) : ℂ) +
                ((min (1 : ℝ) (1 - (1 : ℝ)) * t : ℝ) : ℂ) * Complex.I) = y := by
              simp
            rw [hpy] at hmemS
            exact hy hmemS
          · have hu_pos : 0 < (u : ℝ) := lt_of_le_of_ne u.property.1 (Ne.symm hu0)
            have hu_lt1 : (u : ℝ) < 1 := lt_of_le_of_ne u.property.2 hu1
            have hmin_pos : 0 < min (u : ℝ) (1 - (u : ℝ)) :=
              lt_min hu_pos (sub_pos.mpr hu_lt1)
            have hw : (p u - x₀) / (y - x₀) =
                ((u : ℝ) : ℂ) + ((min (u : ℝ) (1 - (u : ℝ)) * t : ℝ) : ℂ) * Complex.I := by
              rw [hp_eq, add_sub_cancel_left, mul_div_cancel_left₀ _ hdiff]
            have hparam : param (p u) = t := by
              dsimp only [param]
              rw [hw]
              have hre : (((u : ℝ) : ℂ) +
                  ((min (u : ℝ) (1 - (u : ℝ)) * t : ℝ) : ℂ) * Complex.I).re = (u : ℝ) := by
                simp
              have him : (((u : ℝ) : ℂ) +
                  ((min (u : ℝ) (1 - (u : ℝ)) * t : ℝ) : ℂ) * Complex.I).im =
                  min (u : ℝ) (1 - (u : ℝ)) * t := by
                simp
              rw [hre, him, mul_div_cancel_left₀ t hmin_pos.ne']
            exact ht ⟨p u, hmemS, hparam⟩
    exact hpc.isConnected.isPreconnected
  · rw [not_nonempty_iff_eq_empty.mp hne]
    exact isPreconnected_empty

/-- The complement of any countable subset of `OnePoint ℂ` is preconnected. -/
theorem isPreconnected_compl_of_countable_onePoint {S : Set (OnePoint ℂ)} (hS : S.Countable) :
    IsPreconnected Sᶜ := by
  let S₀ : Set ℂ := OnePoint.some ⁻¹' S
  have hS₀ : S₀.Countable := hS.preimage OnePoint.coe_injective
  have hconn₀ : IsPreconnected (OnePoint.some '' S₀ᶜ) :=
    (isPreconnected_compl_of_countable_complex hS₀).image _ OnePoint.continuous_coe.continuousOn
  have himg_eq : OnePoint.some '' S₀ᶜ = Sᶜ \ {(∞ : OnePoint ℂ)} := by
    ext x
    induction x using OnePoint.rec with
    | infty =>
      simp [OnePoint.coe_ne_infty]
    | coe z =>
      constructor
      · rintro ⟨w, hw, hwz⟩
        rw [OnePoint.coe_eq_coe.mp hwz] at hw
        exact ⟨hw, OnePoint.coe_ne_infty z⟩
      · rintro ⟨hzS, -⟩
        exact ⟨z, hzS, rfl⟩
  rw [himg_eq] at hconn₀
  refine hconn₀.subset_closure sdiff_subset fun x hx ↦ ?_
  rw [_root_.mem_closure_iff]
  intro V hV hxV
  have hnot_cnt : ¬ V.Countable := not_countable_isOpen_onePoint hV ⟨x, hxV⟩
  have hbad : (S ∪ {(∞ : OnePoint ℂ)}).Countable := hS.union (countable_singleton _)
  have hex : ∃ y ∈ V, y ∉ S ∪ {(∞ : OnePoint ℂ)} := by
    by_contra hall
    push Not at hall
    exact hnot_cnt (hbad.mono hall)
  obtain ⟨y, hyV, hynot⟩ := hex
  exact ⟨y, hyV, fun hyS ↦ hynot (Or.inl hyS), fun hyinf ↦ hynot (Or.inr hyinf)⟩

/-- Every iterate domain `iterateDom E f k` of a class-$\mathbb{K}$ map is preconnected. -/
theorem IsClassK.isPreconnected_iterateDom {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (k : ℕ) : IsPreconnected (iterateDom E f k) := by
  simpa using isPreconnected_compl_of_countable_onePoint (hf.countable_compl_iterateDom k)

private lemma countable_of_locally_isolated_onePoint {S : Set (OnePoint ℂ)}
    (hiso : ∀ x ∈ S, ∃ U : Set (OnePoint ℂ), IsOpen U ∧ U ∩ S = {x}) : S.Countable := by
  let M_sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have : SecondCountableTopology M_sph := inferInstance
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense M_sph
  have hex_r : ∀ x : S, ∃ r : ℝ, 0 < r ∧
      ∀ y : S, dist (riemannSphereEquiv y.val) (riemannSphereEquiv x.val) < r → y = x := fun x ↦ by
    obtain ⟨U, hUo, hUS⟩ := hiso x.val x.property
    have hxU : x.val ∈ U := (hUS.symm ▸ mem_singleton x.val).1
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (riemannSphereEquiv.isOpenMap U hUo)
      (riemannSphereEquiv x.val) ⟨x.val, hxU, rfl⟩
    refine ⟨r, hr, fun y hy_lt ↦ ?_⟩
    obtain ⟨z, hzU, hzeq⟩ := hball hy_lt
    have hyU : y.val ∈ U := riemannSphereEquiv.injective hzeq ▸ hzU
    exact Subtype.ext (mem_singleton_iff.mp (hUS ▸ ⟨hyU, y.property⟩))
  choose r hr_pos hr_iso using hex_r
  have hex_d : ∀ x : S, ∃ d : D,
      dist d.val (riemannSphereEquiv x.val) < r x / 2 := fun x ↦ by
    obtain ⟨u, hu_b, hu_D⟩ := hD_dense.inter_open_nonempty
      (Metric.ball (riemannSphereEquiv x.val) (r x / 2)) Metric.isOpen_ball
      ⟨riemannSphereEquiv x.val, Metric.mem_ball_self (half_pos (hr_pos x))⟩
    exact ⟨⟨u, hu_D⟩, hu_b⟩
  choose d hd_dist using hex_d
  have hinj : Function.Injective d := fun x y hxy ↦ by
    have hdx := hd_dist x
    have hdy : dist (d x).val (riemannSphereEquiv y.val) < r y / 2 := hxy ▸ hd_dist y
    have htri : dist (riemannSphereEquiv x.val) (riemannSphereEquiv y.val) < r x / 2 + r y / 2 := by
      calc dist (riemannSphereEquiv x.val) (riemannSphereEquiv y.val)
          ≤ dist (riemannSphereEquiv x.val) (d x).val + dist (d x).val (riemannSphereEquiv y.val) :=
            dist_triangle _ _ _
        _ < r x / 2 + r y / 2 := by
            rw [dist_comm (riemannSphereEquiv x.val)]
            exact add_lt_add hdx hdy
    rcases le_total (r x) (r y) with hle | hle
    · exact hr_iso y x (by linarith)
    · rw [dist_comm] at htri
      exact (hr_iso x y (by linarith)).symm
  have : Countable D := hD_cnt.to_subtype
  exact Set.countable_coe_iff.mp (Function.Injective.countable hinj)

/-- **Analytic identity and countability dichotomy on preconnected open subsets of `OnePoint ℂ`**:
for holomorphic maps $g_1, g_2 \colon \widehat{\mathbb{C}} \to \widehat{\mathbb{C}}$ on an open
preconnected set $D \subseteq \widehat{\mathbb{C}}$, either $g_1 = g_2$ on $D$ or the coincidence
locus $\{z \in D \mid g_1(z) = g_2(z)\}$ is countable. -/
theorem eqOn_or_countable_eq_of_mdifferentiableOn {D : Set (OnePoint ℂ)} (hD : IsOpen D)
    (hconn : IsPreconnected D) {g₁ g₂ : OnePoint ℂ → OnePoint ℂ}
    (hg₁ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g₁ D) (hg₂ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g₂ D) :
    EqOn g₁ g₂ D ∨ {z ∈ D | g₁ z = g₂ z}.Countable := by
  let A : Set (OnePoint ℂ) := {x ∈ D | g₁ =ᶠ[𝓝 x] g₂}
  by_cases hAne : A.Nonempty
  · left
    let B : Set (OnePoint ℂ) := {x ∈ D | ¬ g₁ =ᶠ[𝓝 x] g₂}
    have hA_open : IsOpen A := by
      rw [isOpen_iff_mem_nhds]
      rintro x ⟨hxD, hxeq⟩
      filter_upwards [hD.mem_nhds hxD, hxeq.eventually_nhds] with y hyD hyeq
      exact ⟨hyD, hyeq⟩
    have hB_open : IsOpen B := by
      rw [isOpen_iff_mem_nhds]
      rintro x ⟨hxD, hnx⟩
      have hg₁x : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g₁ x :=
        (hg₁ x hxD).mdifferentiableAt (hD.mem_nhds hxD)
      have hg₂x : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g₂ x :=
        (hg₂ x hxD).mdifferentiableAt (hD.mem_nhds hxD)
      by_cases heq_x : g₁ x = g₂ x
      · let c := chartAt ℂ x
        let c' := chartAt ℂ (g₁ x)
        have hxc : x ∈ c.source := mem_chart_source ℂ x
        have hc'g : g₁ x ∈ c'.source := mem_chart_source ℂ (g₁ x)
        have hg₁_nhds : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g₁ y :=
          Filter.mem_of_superset (hD.mem_nhds hxD) fun y hy ↦
            (hg₁ y hy).mdifferentiableAt (hD.mem_nhds hy)
        have hg₂_nhds : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g₂ y :=
          Filter.mem_of_superset (hD.mem_nhds hxD) fun y hy ↦
            (hg₂ y hy).mdifferentiableAt (hD.mem_nhds hy)
        have hF₁a : AnalyticAt ℂ (fun z ↦ c' (g₁ (c.symm z))) (c x) :=
          TauCeti.analyticAt_chartAt_comp_comp_chartAt_symm hg₁_nhds
        have hF₂a : AnalyticAt ℂ (fun z ↦ c' (g₂ (c.symm z))) (c x) := by
          have hc'_eq : chartAt ℂ (g₂ x) = c' := by rw [← heq_x]
          rw [← hc'_eq]
          exact TauCeti.analyticAt_chartAt_comp_comp_chartAt_symm hg₂_nhds
        obtain ⟨r, hr, hFr⟩ := Metric.eventually_nhds_iff.mp
          (hF₁a.eventually_analyticAt.and hF₂a.eventually_analyticAt)
        have hF₁B : AnalyticOnNhd ℂ (fun z ↦ c' (g₁ (c.symm z))) (Metric.ball (c x) r) :=
          fun z hz ↦ (hFr (Metric.mem_ball.mp hz)).1
        have hF₂B : AnalyticOnNhd ℂ (fun z ↦ c' (g₂ (c.symm z))) (Metric.ball (c x) r) :=
          fun z hz ↦ (hFr (Metric.mem_ball.mp hz)).2
        filter_upwards [hD.mem_nhds hxD, c.open_source.mem_nhds hxc,
          (c.continuousAt hxc).eventually (Metric.ball_mem_nhds (c x) hr)] with y hyD hyc hyB
        refine ⟨hyD, fun hy_ev ↦ hnx ?_⟩
        have hF_ev : (fun z ↦ c' (g₁ (c.symm z))) =ᶠ[𝓝 (c y)] (fun z ↦ c' (g₂ (c.symm z))) :=
          ((c.tendsto_symm hyc).eventually hy_ev).mono fun z hz ↦ congrArg c' hz
        have heq_ball := hF₁B.eqOn_of_preconnected_of_eventuallyEq hF₂B
          (convex_ball (c x) r).isPreconnected hyB hF_ev
        filter_upwards [c.open_source.mem_nhds hxc,
          (c.continuousAt hxc).eventually (Metric.ball_mem_nhds (c x) hr),
          hg₁x.continuousAt.eventually (c'.open_source.mem_nhds hc'g),
          hg₂x.continuousAt.eventually (c'.open_source.mem_nhds (heq_x ▸ hc'g))] with
            u huc huB hu₁ hu₂
        have hc_eq : c' (g₁ u) = c' (g₂ u) := by
          simpa [c.left_inv huc] using heq_ball huB
        exact c'.injOn hu₁ hu₂ hc_eq
      · obtain ⟨U₁, U₂, hU₁, hU₂, hg₁U, hg₂U, hdisj_U⟩ := t2_separation heq_x
        filter_upwards [hD.mem_nhds hxD, hg₁x.continuousAt.eventually (hU₁.mem_nhds hg₁U),
          hg₂x.continuousAt.eventually (hU₂.mem_nhds hg₂U)] with y hyD hy₁ hy₂
        exact ⟨hyD, fun hy_ev ↦ hdisj_U.notMem_of_mem_left hy₁ (hy_ev.self_of_nhds ▸ hy₂)⟩
    have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have hcov : D ⊆ A ∪ B := by
      classical
      exact fun x hxD ↦ if h : g₁ =ᶠ[𝓝 x] g₂ then Or.inl ⟨hxD, h⟩ else Or.inr ⟨hxD, h⟩
    obtain ⟨a₀, ha₀⟩ := hAne
    have hDA : D ⊆ A := hconn.subset_left_of_subset_union hA_open hB_open hdisj hcov
      ⟨a₀, ha₀.1, ha₀⟩
    exact fun x hxD ↦ (hDA hxD).2.self_of_nhds
  · right
    refine countable_of_locally_isolated_onePoint fun x ⟨hxD, heq_x⟩ ↦ ?_
    have hnx : ¬ g₁ =ᶠ[𝓝 x] g₂ := fun h ↦ hAne ⟨x, hxD, h⟩
    let c := chartAt ℂ x
    let c' := chartAt ℂ (g₁ x)
    have hxc : x ∈ c.source := mem_chart_source ℂ x
    have hc'g : g₁ x ∈ c'.source := mem_chart_source ℂ (g₁ x)
    have hg₁_nhds : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g₁ y :=
      Filter.mem_of_superset (hD.mem_nhds hxD) fun y hy ↦
        (hg₁ y hy).mdifferentiableAt (hD.mem_nhds hy)
    have hg₂_nhds : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g₂ y :=
      Filter.mem_of_superset (hD.mem_nhds hxD) fun y hy ↦
        (hg₂ y hy).mdifferentiableAt (hD.mem_nhds hy)
    have hF₁a : AnalyticAt ℂ (fun z ↦ c' (g₁ (c.symm z))) (c x) :=
      TauCeti.analyticAt_chartAt_comp_comp_chartAt_symm hg₁_nhds
    have hF₂a : AnalyticAt ℂ (fun z ↦ c' (g₂ (c.symm z))) (c x) := by
      have hc'_eq : chartAt ℂ (g₂ x) = c' := by rw [← heq_x]
      rw [← hc'_eq]
      exact TauCeti.analyticAt_chartAt_comp_comp_chartAt_symm hg₂_nhds
    have hnot_F_ev : ¬ (fun z ↦ c' (g₁ (c.symm z))) =ᶠ[𝓝 (c x)] (fun z ↦ c' (g₂ (c.symm z))) := by
      intro hF_ev
      apply hnx
      have hg₁x : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g₁ x :=
        (hg₁ x hxD).mdifferentiableAt (hD.mem_nhds hxD)
      have hg₂x : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g₂ x :=
        (hg₂ x hxD).mdifferentiableAt (hD.mem_nhds hxD)
      filter_upwards [c.open_source.mem_nhds hxc, (c.continuousAt hxc).eventually hF_ev,
        hg₁x.continuousAt.eventually (c'.open_source.mem_nhds hc'g),
        hg₂x.continuousAt.eventually (c'.open_source.mem_nhds (heq_x ▸ hc'g))] with
          y hyc hFy hy₁ hy₂
      have hc_eq : c' (g₁ y) = c' (g₂ y) := by simpa [c.left_inv hyc] using hFy
      exact c'.injOn hy₁ hy₂ hc_eq
    have hev_ne : ∀ᶠ z in 𝓝[≠] (c x), c' (g₁ (c.symm z)) ≠ c' (g₂ (c.symm z)) :=
      (hF₁a.eventually_eq_or_eventually_ne hF₂a).resolve_left hnot_F_ev
    obtain ⟨U, hU_sub, hUo, hxU⟩ := _root_.mem_nhds_iff.mp
      (Filter.inter_mem (c.open_source.mem_nhds hxc)
        ((c.continuousAt hxc).eventually (eventually_nhdsWithin_iff.mp hev_ne)))
    refine ⟨U, hUo, Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hxU, hxD, heq_x⟩)⟩
    rintro y ⟨hyU, hyD, hgy⟩
    by_contra hyx
    have hyc : y ∈ c.source := (hU_sub hyU).1
    have hc_ne : c y ≠ c x := fun h ↦ hyx (c.injOn hyc hxc h)
    have hneq := (hU_sub hyU).2 hc_ne
    rw [c.left_inv hyc, hgy] at hneq
    exact hneq rfl

/-- For a non-Möbius class-$\mathbb{K}$ map $f$ and $k \ge 1$, $f^{[k]}$ cannot equal the identity
on any nonempty open subset $W \subseteq \Omega_k(E, f)$. -/
theorem IsClassK.not_eqOn_iterate_id_of_isOpen {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (hnm : ¬ IsMobiusSphere f) {k : ℕ} (hk : 1 ≤ k)
    {W : Set (OnePoint ℂ)} (hW : IsOpen W) (hWne : W.Nonempty)
    (hWdom : W ⊆ iterateDom E f k) : ¬ EqOn (f^[k]) id W := by
  intro heqW
  obtain ⟨w₀, hw₀W⟩ := hWne
  have hnc : ¬ {z ∈ iterateDom E f k | f^[k] z = z}.Countable := by
    intro hcnt
    have hsubW : W ⊆ {z ∈ iterateDom E f k | f^[k] z = z} := fun z hz ↦ ⟨hWdom hz, heqW hz⟩
    exact not_countable_isOpen_onePoint hW ⟨w₀, hw₀W⟩ (hcnt.mono hsubW)
  have heq_dom : EqOn (f^[k]) id (iterateDom E f k) :=
    (eqOn_or_countable_eq_of_mdifferentiableOn (hf.isOpen_iterateDom k)
      (hf.isPreconnected_iterateDom k) (hf.mdifferentiableOn_iterate_iterateDom k)
      mdifferentiable_id.mdifferentiableOn).resolve_right hnc
  rcases (iterateDom E f k)ᶜ.eq_empty_or_nonempty with hemp | ⟨z, hz⟩
  · have hdom_univ : iterateDom E f k = Set.univ := compl_empty_iff.mp hemp
    have hfk_id : f^[k] = id := funext fun x ↦ heq_dom (hdom_univ ▸ mem_univ x)
    exact hf.not_isMobiusSphere_iterate hnm hk (hfk_id ▸ isMobiusSphere_id)
  · exact (hf.iterate k).maximal hz isOpen_univ (mem_univ z) mdifferentiable_id.mdifferentiableOn
      fun y hy ↦ (heq_dom (compl_compl (iterateDom E f k) ▸ hy.2)).symm

/-- For a non-Möbius class-$\mathbb{K}$ map $f$ and $k \ge 1$, the fixed-point set of $f^{[k]}$ in
`iterateDom E f k` is countable. -/
theorem IsClassK.countable_fixedPts_iterateDom {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (hnm : ¬ IsMobiusSphere f) {k : ℕ} (hk : 1 ≤ k) :
    {z ∈ iterateDom E f k | f^[k] z = z}.Countable := by
  rcases eqOn_or_countable_eq_of_mdifferentiableOn (hf.isOpen_iterateDom k)
      (hf.isPreconnected_iterateDom k) (hf.mdifferentiableOn_iterate_iterateDom k)
      mdifferentiable_id.mdifferentiableOn with heq | hcnt
  · exfalso
    exact hf.not_eqOn_iterate_id_of_isOpen hnm hk (hf.isOpen_iterateDom k)
      (hf.dense_iterateDom k).nonempty Subset.rfl heq
  · exact hcnt

/-- Every fiber $\{z \in \Omega_k(E, f) \mid f^{[k]}(z) = w\}$ ($k \in \mathbb{N}$) of a
class-$\mathbb{K}$ map is countable. -/
theorem IsClassK.countable_preimage_iterateDom {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (k : ℕ) (w : OnePoint ℂ) :
    {z ∈ iterateDom E f k | f^[k] z = w}.Countable := by
  cases k with
  | zero =>
    exact (countable_singleton w).mono fun z hz ↦ hz.2
  | succ m =>
    rcases eqOn_or_countable_eq_of_mdifferentiableOn (hf.isOpen_iterateDom (m + 1))
        (hf.isPreconnected_iterateDom (m + 1)) (hf.mdifferentiableOn_iterate_iterateDom (m + 1))
        mdifferentiableOn_const with heq | hcnt
    · obtain ⟨z₀, hz₀⟩ := (hf.dense_iterateDom (m + 1)).nonempty
      exact False.elim (hf.not_eventuallyConst_iterateDom (m + 1) hz₀
        (eventuallyConst_iff_exists_eventuallyEq.mpr
          ⟨w, Filter.mem_of_superset ((hf.isOpen_iterateDom (m + 1)).mem_nhds hz₀) heq⟩))
    · exact hcnt

/-- For every $k \in \mathbb{N}$ and class-$\mathbb{K}$ map $f$, the critical set
$\{z \in \Omega_k(E, f) \mid (Df^{[k]}(z))(1) = 0\}$ is countable. -/
theorem IsClassK.countable_criticalPts_iterateDom {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK E f) (k : ℕ) :
    {z ∈ iterateDom E f k | (mfderiv 𝓘(ℂ) 𝓘(ℂ) (f^[k]) z (1 : ℂ) : ℂ) = 0}.Countable := by
  let D := iterateDom E f k
  let g := f^[k]
  have hD : IsOpen D := hf.isOpen_iterateDom k
  have hg_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g D := hf.mdifferentiableOn_iterate_iterateDom k
  refine countable_of_locally_isolated_onePoint fun x ⟨hxD, hx0⟩ ↦ ?_
  let c := chartAt ℂ x
  let c' := chartAt ℂ (g x)
  have hxc : x ∈ c.source := mem_chart_source ℂ x
  have hc'gx : g x ∈ c'.source := mem_chart_source ℂ (g x)
  have hg_nhds : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g y :=
    Filter.mem_of_superset (hD.mem_nhds hxD) fun y hy ↦
      (hg_md y hy).mdifferentiableAt (hD.mem_nhds hy)
  let H : ℂ → ℂ := fun z ↦ c' (g (c.symm z))
  have hHa : AnalyticAt ℂ H (c x) := TauCeti.analyticAt_chartAt_comp_comp_chartAt_symm hg_nhds
  obtain ⟨r, hr, hHr⟩ := Metric.eventually_nhds_iff.mp hHa.eventually_analyticAt
  have hHB : AnalyticOnNhd ℂ H (Metric.ball (c x) r) := fun z hz ↦ hHr (Metric.mem_ball.mp hz)
  have hH'a : AnalyticAt ℂ (deriv H) (c x) := hHa.deriv
  have hnot_H'_zero : ¬ deriv H =ᶠ[𝓝 (c x)] 0 := by
    intro hzero
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hzero
    let ρ' := min r ρ
    have hρ' : 0 < ρ' := lt_min hr hρ
    have hconst_ball : ∀ z ∈ Metric.ball (c x) ρ', H z = H (c x) := fun z hz ↦ by
      have h0 := (convex_ball (c x) ρ').norm_image_sub_le_of_norm_deriv_le
        (fun w hw ↦ (hHB w (Metric.ball_subset_ball (min_le_left _ _) hw)).differentiableAt)
        (fun w hw ↦ by
          have hd0 : deriv H w = 0 := hρ_sub (Metric.ball_subset_ball (min_le_right _ _) hw)
          rw [hd0, norm_zero])
        (Metric.mem_ball_self hρ') hz
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h0
      exact h0
    have hgx_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g x :=
      (hg_md x hxD).mdifferentiableAt (hD.mem_nhds hxD)
    have hev_g : g =ᶠ[𝓝 x] fun _ ↦ g x := by
      filter_upwards [c.open_source.mem_nhds hxc,
        (c.continuousAt hxc).eventually (Metric.ball_mem_nhds (c x) hρ'),
        hgx_md.continuousAt.eventually (c'.open_source.mem_nhds hc'gx)] with y hyc hyB hyg
      have hc_eq : c' (g y) = c' (g x) := by
        simpa [H, c.left_inv hyc, c.left_inv hxc] using hconst_ball (c y) hyB
      exact c'.injOn hyg hc'gx hc_eq
    exact hf.not_eventuallyConst_iterateDom k hxD
      (eventuallyConst_iff_exists_eventuallyEq.mpr ⟨g x, hev_g⟩)
  have hev_ne : ∀ᶠ z in 𝓝[≠] (c x), deriv H z ≠ 0 :=
    (hH'a.eventually_eq_or_eventually_ne analyticAt_const).resolve_left hnot_H'_zero
  have hgx_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g x :=
    (hg_md x hxD).mdifferentiableAt (hD.mem_nhds hxD)
  obtain ⟨U, hU_sub, hUo, hxU⟩ := _root_.mem_nhds_iff.mp
    (Filter.inter_mem (hD.mem_nhds hxD)
      (Filter.inter_mem (c.open_source.mem_nhds hxc)
        (Filter.inter_mem (hgx_md.continuousAt.eventually (c'.open_source.mem_nhds hc'gx))
          ((c.continuousAt hxc).eventually (eventually_nhdsWithin_iff.mp hev_ne)))))
  refine ⟨U, hUo, Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hxU, hxD, hx0⟩)⟩
  rintro y ⟨hyU, hyD, hy0⟩
  by_contra hyx
  obtain ⟨_, hyc, hyg, hy_ne⟩ := hU_sub hyU
  have hc_ne : c y ≠ c x := fun h ↦ hyx (c.injOn hyc hxc h)
  have hderiv_ne : deriv H (c y) ≠ 0 := hy_ne hc_ne
  have hw_t : c y ∈ c.target := c.map_source hyc
  have hcs_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c.symm (c y) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) hw_t
  have hgy_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g (c.symm (c y)) := by
    rw [c.left_inv hyc]
    exact (hg_md y hyD).mdifferentiableAt (hD.mem_nhds hyD)
  have hc'_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c' (g (c.symm (c y))) := by
    rw [c.left_inv hyc]
    exact mdifferentiableAt_atlas (chart_mem_atlas ℂ (g x)) hyg
  have hcomp1 := mfderiv_comp (c y) hc'_md (hgy_md.comp (c y) hcs_md)
  have hcomp2 := mfderiv_comp (c y) hgy_md hcs_md
  have hH_mf : mfderiv 𝓘(ℂ) 𝓘(ℂ) H (c y) (1 : ℂ) = 0 := by
    change mfderiv 𝓘(ℂ) 𝓘(ℂ) (c' ∘ (g ∘ c.symm)) (c y) (1 : ℂ) = 0
    rw [hcomp1, hcomp2]
    let L : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) c' (g (c.symm (c y)))
    let A : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) g (c.symm (c y))
    let M : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) c.symm (c y)
    have hA1 : A (1 : ℂ) = 0 := by
      dsimp only [A]
      rw [c.left_inv hyc]
      exact hy0
    have hAM1 : A (M (1 : ℂ)) = 0 := by
      have hsm := A.map_smul (M (1 : ℂ)) (1 : ℂ)
      simp only [smul_eq_mul, mul_one, hA1, mul_zero] at hsm
      exact hsm
    change L (A (M (1 : ℂ))) = 0
    rw [hAM1, map_zero]
  rw [mfderiv_eq_fderiv] at hH_mf
  exact hderiv_ne hH_mf

end CocountableAndIdentity

/-! ### Section 4: Three-Value Spherical Montel Normality Criterion -/

section SphericalMontel

private lemma mdifferentiableOn_iterate_of_mapsTo {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} (hEc : IsOpen Eᶜ) (hf_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f Eᶜ)
    {W : Set (OnePoint ℂ)} (hW : IsOpen W) (hmaps : ∀ n : ℕ, MapsTo (f^[n]) W Eᶜ) :
    ∀ n : ℕ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f^[n]) W
  | 0 => mdifferentiable_id.mdifferentiableOn
  | n + 1 => fun z hz ↦ by
    have hn_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f^[n]) z :=
      (mdifferentiableOn_iterate_of_mapsTo hEc hf_md hW hmaps n z hz).mdifferentiableAt
        (hW.mem_nhds hz)
    have hf_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (f^[n] z) :=
      (hf_md (f^[n] z) (hmaps n hz)).mdifferentiableAt (hEc.mem_nhds (hmaps n hz))
    rw [Function.iterate_succ']
    exact (hf_at.comp z hn_at).mdifferentiableWithinAt

/-- **Three-value spherical Montel criterion**: if $E^c$ and $W \subseteq E^c$ are open, $f$ is
holomorphic on $E^c$, all iterates $f^{[n]}$ map $W$ into $E^c$, and for all $n \ge N_0$ the
iterates $f^{[n]}$ omit three pairwise distinct points $a, b, c \in \widehat{\mathbb{C}}$ on $W$,
then `IsNormalIterateOn E f W` holds. -/
theorem isNormalIterateOn_of_omits_three {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    (hEc : IsOpen Eᶜ) (hf_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f Eᶜ)
    {W : Set (OnePoint ℂ)} (hW : IsOpen W) (hWE : W ⊆ Eᶜ)
    (hmaps : ∀ n : ℕ, MapsTo (f^[n]) W Eᶜ)
    {a b c : OnePoint ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {N₀ : ℕ} (homit : ∀ n ≥ N₀, ∀ z ∈ W, f^[n] z ≠ a ∧ f^[n] z ≠ b ∧ f^[n] z ≠ c) :
    IsNormalIterateOn E f W := by
  classical
  obtain ⟨m, hm0, hm1, hminf⟩ := OnePoint.exists_smul_zero_one_infty_eq hab hac hbc
  have hma : m⁻¹ • a = ((0 : ℂ) : OnePoint ℂ) := by rw [← hm0, inv_smul_smul]
  have hmb : m⁻¹ • b = ((1 : ℂ) : OnePoint ℂ) := by rw [← hm1, inv_smul_smul]
  have hmc : m⁻¹ • c = (∞ : OnePoint ℂ) := by rw [← hminf, inv_smul_smul]
  have hf_iter_md := mdifferentiableOn_iterate_of_mapsTo hEc hf_md hW hmaps
  have hmi_md := mdifferentiable_smul_gl m⁻¹
  refine isNormalIterateOn_iff.mpr ⟨hWE, hmaps, fun x₀ hx₀ ↦ ?_⟩
  let e := chartAt ℂ x₀
  have hx₀e : x₀ ∈ e.source := mem_chart_source ℂ x₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (e.isOpen_image_of_subset_source (hW.inter e.open_source) inter_subset_right)
    (e x₀) ⟨x₀, ⟨hx₀, hx₀e⟩, rfl⟩
  let D : Set ℂ := Metric.ball (e x₀) r
  have hD_t : D ⊆ e.target := fun w hw ↦ by
    obtain ⟨u, ⟨_, hue⟩, rfl⟩ := hball hw
    exact e.map_source hue
  have hD_W : ∀ w ∈ D, e.symm w ∈ W ∧ e.symm w ∈ e.source := fun w hw ↦ by
    obtain ⟨u, ⟨huW, hue⟩, rfl⟩ := hball hw
    rw [e.left_inv hue]
    exact ⟨huW, hue⟩
  let B : Set (OnePoint ℂ) := e.symm '' D
  have hB_open : IsOpen B := e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hD_t
  have hx₀B : x₀ ∈ B := ⟨e x₀, Metric.mem_ball_self hr, e.left_inv hx₀e⟩
  have hBW : B ⊆ W := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hD_W w hw).1
  let G : ℕ → ℂ → OnePoint ℂ := fun k w ↦ m⁻¹ • f^[N₀ + k] (e.symm w)
  let g : ℕ → ℂ → ℂ := fun k w ↦ OnePoint.affineChart (G k w)
  have hG_omit : ∀ k : ℕ, ∀ w ∈ D,
      G k w ≠ ((0 : ℂ) : OnePoint ℂ) ∧ G k w ≠ ((1 : ℂ) : OnePoint ℂ) ∧
        G k w ≠ (∞ : OnePoint ℂ) := by
    intro k w hw
    obtain ⟨hoa, hob, hoc⟩ := homit (N₀ + k) (Nat.le_add_right N₀ k) (e.symm w) (hD_W w hw).1
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have h0' := congrArg (fun y ↦ m • y) h0
      exact hoa (by simpa [G, smul_inv_smul, hm0] using h0')
    · intro h1
      have := congrArg (fun y ↦ m • y) h1
      exact hob (by simpa [G, smul_inv_smul, hm1] using this)
    · intro hinf
      have := congrArg (fun y ↦ m • y) hinf
      exact hoc (by simpa [G, smul_inv_smul, hminf] using this)
  have hG_md : ∀ k : ℕ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (G k) D := fun k w hw ↦ by
    have hes : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm w :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x₀) (hD_t hw)
    have hfk : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f^[N₀ + k]) (e.symm w) :=
      (hf_iter_md (N₀ + k) (e.symm w) (hD_W w hw).1).mdifferentiableAt
        (hW.mem_nhds (hD_W w hw).1)
    exact ((hmi_md _).comp w (hfk.comp w hes)).mdifferentiableWithinAt
  have hg_diff : ∀ k : ℕ, DifferentiableOn ℂ (g k) D := fun k ↦
    Complex.differentiableOn_affineChart_comp Metric.isOpen_ball (hG_md k)
      fun w hw ↦ (hG_omit k w hw).2.2
  have hg_coe : ∀ k : ℕ, ∀ w ∈ D, (g k w : OnePoint ℂ) = G k w := fun k w hw ↦ by
    induction hGw : G k w using OnePoint.rec with
    | infty => exact absurd hGw (hG_omit k w hw).2.2
    | coe u => simp [g, hGw]
  have hg_ne0 : ∀ k : ℕ, ∀ w ∈ D, g k w ≠ 0 := fun k w hw h0 ↦
    (hG_omit k w hw).1 (by rw [← hg_coe k w hw, h0])
  have hg_ne1 : ∀ k : ℕ, ∀ w ∈ D, g k w ≠ 1 := fun k w hw h1 ↦
    (hG_omit k w hw).2.1 (by rw [← hg_coe k w hw, h1])
  have hnorm_g : Complex.IsNormalFamilyOn g D :=
    Complex.isNormalFamilyOn_of_omits_two_values Metric.isOpen_ball
      (convex_ball (e x₀) r).isPreconnected hg_diff zero_ne_one hg_ne0 hg_ne1
  have hNB : IsNormalIterateOn E f B := by
    refine isNormalIterateOn_of_subseq_tendstoLocallyUniformlyOn (hBW.trans hWE)
      (fun n ↦ (hmaps n).mono_left hBW)
      (fun n ↦ (hf_iter_md n).continuousOn.mono hBW)
      fun ψ hψ ↦ ?_
    let ψ₁ : ℕ → ℕ := fun j ↦ ψ (N₀ + j) - N₀
    have hψ₁_eq : ∀ j : ℕ, N₀ + ψ₁ j = ψ (N₀ + j) := fun j ↦
      Nat.add_sub_of_le ((Nat.le_add_right N₀ j).trans (hψ.id_le (N₀ + j)))
    have hψ₁_mono : StrictMono ψ₁ := fun j₁ j₂ hj ↦ by
      have hlt : ψ (N₀ + j₁) < ψ (N₀ + j₂) := hψ (Nat.add_lt_add_left hj N₀)
      have h1 := hψ₁_eq j₁
      have h2 := hψ₁_eq j₂
      omega
    have hex_chord : ∃ (φ : ℕ → ℕ) (L : ℂ → OnePoint ℂ),
        StrictMono φ ∧ ContinuousOn L D ∧
        Complex.TendstoChordallyOn (fun i ↦ G (ψ₁ (φ i))) L atTop D := by
      obtain ⟨φ, hφ, ⟨h, hh_diff, hh_conv⟩ | hdiv⟩ :=
        (Complex.isNormalFamilyOn_iff g D).mp hnorm_g ψ₁ hψ₁_mono
      · refine ⟨φ, fun w ↦ (h w : OnePoint ℂ), hφ,
          OnePoint.continuous_coe.comp_continuousOn hh_diff.continuousOn, ?_⟩
        exact (Complex.TendstoLocallyUniformlyOn.tendstoChordallyOn_coe hh_conv).congr
          (Eventually.of_forall fun i w hw ↦ hg_coe (ψ₁ (φ i)) w hw)
      · refine ⟨φ, fun _ ↦ (∞ : OnePoint ℂ), hφ, continuousOn_const, ?_⟩
        have hc := (Complex.tendstoChordallyOn_coe_infty_iff_forall_isCompact
          Metric.isOpen_ball).mpr fun M K hKD hK ↦ hdiv M K hKD hK
        exact hc.congr (Eventually.of_forall fun i w hw ↦ hg_coe (ψ₁ (φ i)) w hw)
    obtain ⟨φ, L, hφ, hL_cont, hL_chord⟩ := hex_chord
    let φ_full : ℕ → ℕ := fun i ↦ N₀ + φ i
    have hφ_full : StrictMono φ_full := fun i₁ i₂ hi ↦ Nat.add_lt_add_left (hφ hi) N₀
    let h_lim : OnePoint ℂ → OnePoint ℂ := fun z ↦ m • L (e z)
    have hBe : ∀ z ∈ B, z ∈ e.source ∧ e z ∈ D ∧ e.symm (e z) = z := by
      rintro _ ⟨w, hwD, rfl⟩
      exact ⟨(hD_W w hwD).2, by rwa [e.right_inv (hD_t hwD)], e.left_inv (hD_W w hwD).2⟩
    have hh_cont : ContinuousOn h_lim B := by
      have he_cont : ContinuousOn e B := e.continuousOn.mono fun z hz ↦ (hBe z hz).1
      have hLe : ContinuousOn (fun z ↦ L (e z)) B :=
        hL_cont.comp he_cont fun z hz ↦ (hBe z hz).2.1
      exact (Homeomorph.smul m).continuous.comp_continuousOn hLe
    refine ⟨φ_full, h_lim, hφ_full, hh_cont, ?_⟩
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hB_open]
    intro K hKB hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let M_sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    have : CompactSpace M_sph := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    let Ξ : M_sph → M_sph :=
      riemannSphereEquiv ∘ Homeomorph.smul m ∘ OnePoint.homeomorphSphere.symm
    have hΞ_cont : Continuous Ξ :=
      riemannSphereEquiv.continuous.comp
        ((Homeomorph.smul m).continuous.comp OnePoint.homeomorphSphere.symm.continuous)
    obtain ⟨δ, hδ, hΞ_uc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hΞ_cont) ε hε
    have heK_cpt : IsCompact (e '' K) :=
      hK.image_of_continuousOn (e.continuousOn.mono fun z hz ↦ (hBe z (hKB hz)).1)
    have heK_D : e '' K ⊆ D := by
      rintro _ ⟨z, hzK, rfl⟩
      exact (hBe z (hKB hzK)).2.1
    filter_upwards
      [hL_chord.eventually_sphericalChordalDist_lt_of_isCompact heK_D heK_cpt hδ] with i hi z hzK
    have hdist_sph :
        dist (OnePoint.homeomorphSphere (L (e z)))
          (OnePoint.homeomorphSphere (G (ψ₁ (φ i)) (e z))) < δ := by
      rw [dist_comm, ← Complex.sphericalChordalDist_apply]
      exact hi (e z) ⟨z, hzK, rfl⟩
    have hΞ_lt := hΞ_uc hdist_sph
    have hΞ_L : Ξ (OnePoint.homeomorphSphere (L (e z))) = riemannSphereEquiv (h_lim z) := by
      simp [Ξ, h_lim]
    have hΞ_G : Ξ (OnePoint.homeomorphSphere (G (ψ₁ (φ i)) (e z))) =
        riemannSphereEquiv (f^[ψ (φ_full i)] z) := by
      simp only [Ξ, Function.comp_apply, Homeomorph.symm_apply_apply, G, Homeomorph.smul_apply,
        smul_inv_smul, (hBe z (hKB hzK)).2.2, φ_full, hψ₁_eq (φ i)]
    simpa [hΞ_L, hΞ_G] using hΞ_lt
  intro W₀ hW₀
  have heqB := hNB.equicontinuousOn x₀ hx₀B W₀ hW₀
  rwa [hB_open.nhdsWithin_eq hx₀B, ← hW.nhdsWithin_eq hx₀] at heqB

end SphericalMontel

/-! ### Section 5: Removable Singularity and Meromorphic Great Picard for Class $\mathbb{K}$ -/

section MeromorphicGreatPicard

private lemma isPreconnected_annulus_quarter_two :
    IsPreconnected {z : ℂ | (1 / 4 : ℝ) < ‖z‖ ∧ ‖z‖ < 2} := by
  let γ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hγ : Continuous γ :=
    (Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  let S : Set (ℝ × ℝ) := Set.Ioo (1 / 4 : ℝ) 2 ×ˢ Set.univ
  have hS_conn : IsPreconnected S := ((convex_Ioo (1 / 4 : ℝ) 2).prod convex_univ).isPreconnected
  have himg : γ '' S = {z : ℂ | (1 / 4 : ℝ) < ‖z‖ ∧ ‖z‖ < 2} := by
    ext z
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨⟨t, θ⟩, ⟨⟨ht1, ht2⟩, _⟩, rfl⟩
      have hpos : 0 ≤ t := by linarith
      simpa [γ, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hpos] using And.intro ht1 ht2
    · refine ⟨(‖z‖, Complex.arg z), ⟨⟨hz.1, hz.2⟩, mem_univ _⟩, ?_⟩
      exact Complex.norm_mul_exp_arg_mul_I z
  rw [← himg]
  exact hS_conn.image γ hγ.continuousOn

private lemma frontier_sdiff_subset_local {X : Type*} [TopologicalSpace X] (s t : Set X) :
    frontier (s \ t) ⊆ frontier s ∪ frontier t :=
  (frontier_inter_subset s tᶜ).trans (by simp [frontier_compl])

private lemma bddAbove_puncturedBall_of_dyadic_spheres {r₀ : ℝ} {q : ℂ → ℂ}
    (hq_diff : DifferentiableOn ℂ q (Metric.ball 0 r₀ \ {0}))
    {N k₀ : ℕ} (hN_r₀ : (1 / 2 : ℝ) ^ (k₀ + N) < r₀) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hk₀_le : k₀ ≤ φ k₀) {B : ℝ}
    (hsph : ∀ k ≥ k₀, ∀ u ∈ Metric.sphere (0 : ℂ) ((1 / 2 : ℝ) ^ (φ k + N)), ‖q u‖ ≤ B) :
    ∃ ρ > 0, ρ < r₀ ∧ BddAbove (norm ∘ q '' (Metric.ball 0 ρ \ {0})) := by
  let ρ : ℝ := (1 / 2 : ℝ) ^ (φ k₀ + N)
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt_r₀ : ρ < r₀ := by
    have hle : (1 / 2 : ℝ) ^ (φ k₀ + N) ≤ (1 / 2 : ℝ) ^ (k₀ + N) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hk₀_le N)
    exact hle.trans_lt hN_r₀
  refine ⟨ρ, hρ_pos, hρ_lt_r₀, B, ?_⟩
  rintro _ ⟨w, ⟨hw_ball, hw_ne0⟩, rfl⟩
  simp only [Function.comp_apply]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne0
  have hw_lt_ρ : ‖w‖ < ρ := by simpa [mem_ball_zero_iff] using hw_ball
  obtain ⟨m, hm⟩ := exists_nat_gt (‖w‖⁻¹)
  let k : ℕ := max (k₀ + 1) m
  have hk_ge : k₀ ≤ k := (Nat.le_succ k₀).trans (le_max_left _ _)
  have hk_gt : k₀ < k := lt_of_lt_of_le (Nat.lt_succ_self k₀) (le_max_left _ _)
  let rk : ℝ := (1 / 2 : ℝ) ^ (φ k + N)
  have hrk_pos : 0 < rk := by positivity
  have hrk_lt_w : rk < ‖w‖ := by
    have hm_le : m ≤ φ k + N :=
      ((le_max_right (k₀ + 1) m).trans (hφ.id_le k)).trans (Nat.le_add_right _ N)
    have hpow_gt : ‖w‖⁻¹ < (2 : ℝ) ^ (φ k + N) := by
      have h1 : (m : ℝ) ≤ φ k + N := by exact_mod_cast hm_le
      have h2 : (φ k + N : ℝ) < (2 : ℝ) ^ (φ k + N) := by
        exact_mod_cast Nat.lt_two_pow_self (n := φ k + N)
      exact hm.trans (h1.trans_lt h2)
    have hrk_inv : rk = ((2 : ℝ) ^ (φ k + N))⁻¹ := by
      dsimp only [rk]
      rw [one_div, inv_pow]
    rw [hrk_inv]
    exact (inv_lt_comm₀ (by positivity) hw_pos).mpr hpow_gt
  let U : Set ℂ := Metric.ball (0 : ℂ) ρ \ Metric.closedBall (0 : ℂ) rk
  have hwU : w ∈ U := ⟨by simpa [mem_ball_zero_iff] using hw_lt_ρ,
    by simpa [mem_closedBall_zero_iff, not_le] using hrk_lt_w⟩
  have hclU_sub : closure U ⊆ Metric.ball (0 : ℂ) r₀ \ {0} := by
    have hU_cl : U ⊆ Metric.closedBall (0 : ℂ) ρ ∩ (Metric.ball (0 : ℂ) rk)ᶜ := fun z hz ↦
      ⟨Metric.ball_subset_closedBall hz.1, fun hzb ↦ hz.2 (Metric.ball_subset_closedBall hzb)⟩
    have hcl := closure_minimal hU_cl
      (Metric.isClosed_closedBall.inter Metric.isOpen_ball.isClosed_compl)
    intro z hz
    obtain ⟨hz_le, hz_nball⟩ := hcl hz
    have hz_nb : z ∉ Metric.ball (0 : ℂ) rk := hz_nball
    rw [mem_closedBall_zero_iff] at hz_le
    rw [mem_ball_zero_iff, not_lt] at hz_nb
    refine ⟨mem_ball_zero_iff.mpr (hz_le.trans_lt hρ_lt_r₀), fun hz0 ↦ ?_⟩
    rw [hz0, norm_zero] at hz_nb
    linarith
  have hq_dc : DiffContOnCl ℂ q U :=
    ⟨hq_diff.mono (subset_closure.trans hclU_sub), hq_diff.continuousOn.mono hclU_sub⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_ball.subset sdiff_subset) hq_dc (fun u hu ↦ ?_) (subset_closure hwU)
  rcases frontier_sdiff_subset_local _ _ hu with hu_ρ | hu_rk
  · exact hsph k₀ le_rfl u (frontier_ball_subset_sphere hu_ρ)
  · exact hsph k hk_ge u (frontier_closedBall_subset_sphere hu_rk)

/-- **Removable singularity for three-value-omitting maps into `OnePoint ℂ`**: any holomorphic map
$g \colon B(z_0, r_0) \setminus \{z_0\} \to \widehat{\mathbb{C}}$ ($r_0 > 0$) omitting three
pairwise distinct points $a, b, c \in \widehat{\mathbb{C}}$ extends holomorphically across $z_0$
to $B(z_0, r_0)$. -/
theorem exists_mdifferentiableOn_extension_of_omits_three {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {g : ℂ → OnePoint ℂ} (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (Metric.ball z₀ r₀ \ {z₀}))
    {a b c : OnePoint ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (homit : ∀ z ∈ Metric.ball z₀ r₀ \ {z₀}, g z ≠ a ∧ g z ≠ b ∧ g z ≠ c) :
    ∃ G : ℂ → OnePoint ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G (Metric.ball z₀ r₀) ∧
      EqOn G g (Metric.ball z₀ r₀ \ {z₀}) := by
  classical
  obtain ⟨m, hm0, hm1, hminf⟩ := OnePoint.exists_smul_zero_one_infty_eq hab hac hbc
  have hm_md := mdifferentiable_smul_gl m
  have hmi_md := mdifferentiable_smul_gl m⁻¹
  let g₁ : ℂ → OnePoint ℂ := fun w ↦ m⁻¹ • g (z₀ + w)
  let P₀ : Set ℂ := Metric.ball (0 : ℂ) r₀ \ {0}
  have hP₀_open : IsOpen P₀ := Metric.isOpen_ball.sdiff isClosed_singleton
  have hshift_mem : ∀ w ∈ P₀, z₀ + w ∈ Metric.ball z₀ r₀ \ {z₀} := fun w ⟨hw_b, hw_ne⟩ ↦
    ⟨by simpa [Metric.mem_ball, dist_eq_norm] using mem_ball_zero_iff.mp hw_b,
      fun h ↦ hw_ne (by simpa using h)⟩
  have hg₁_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g₁ P₀ := fun w hw ↦ by
    have hzw := hshift_mem w hw
    have hg_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g (z₀ + w) :=
      (hg (z₀ + w) hzw).mdifferentiableAt
        ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds hzw)
    have htr : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun u : ℂ ↦ z₀ + u) w :=
      mdifferentiableAt_iff_differentiableAt.mpr (differentiableAt_id.const_add z₀)
    exact ((hmi_md _).comp w (hg_at.comp w htr)).mdifferentiableWithinAt
  have hg₁_omit : ∀ w ∈ P₀,
      g₁ w ≠ ((0 : ℂ) : OnePoint ℂ) ∧ g₁ w ≠ ((1 : ℂ) : OnePoint ℂ) ∧
        g₁ w ≠ (∞ : OnePoint ℂ) := by
    intro w hw
    obtain ⟨hoa, hob, hoc⟩ := homit (z₀ + w) (hshift_mem w hw)
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have := congrArg (fun y ↦ m • y) h0
      exact hoa (by simpa [g₁, smul_inv_smul, hm0] using this)
    · intro h1
      have := congrArg (fun y ↦ m • y) h1
      exact hob (by simpa [g₁, smul_inv_smul, hm1] using this)
    · intro hinf
      have := congrArg (fun y ↦ m • y) hinf
      exact hoc (by simpa [g₁, smul_inv_smul, hminf] using this)
  let q : ℂ → ℂ := fun w ↦ OnePoint.affineChart (g₁ w)
  have hq_diff : DifferentiableOn ℂ q P₀ :=
    Complex.differentiableOn_affineChart_comp hP₀_open hg₁_md fun w hw ↦ (hg₁_omit w hw).2.2
  have hq_coe : ∀ w ∈ P₀, (q w : OnePoint ℂ) = g₁ w := fun w hw ↦ by
    induction hg₁w : g₁ w using OnePoint.rec with
    | infty => exact absurd hg₁w (hg₁_omit w hw).2.2
    | coe u => simp [q, hg₁w]
  have hq_ne0 : ∀ w ∈ P₀, q w ≠ 0 := fun w hw h0 ↦
    (hg₁_omit w hw).1 (by rw [← hq_coe w hw, h0])
  have hq_ne1 : ∀ w ∈ P₀, q w ≠ 1 := fun w hw h1 ↦
    (hg₁_omit w hw).2.1 (by rw [← hq_coe w hw, h1])
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 / r₀)
  have hN_pow : 2 / r₀ < (2 : ℝ) ^ N :=
    hN_gt.trans (by exact_mod_cast Nat.lt_two_pow_self (n := N))
  have h2_half_N : 2 * (1 / 2 : ℝ) ^ N < r₀ := by
    have h1 : (1 / 2 : ℝ) ^ N = ((2 : ℝ) ^ N)⁻¹ := by rw [one_div, inv_pow]
    rw [h1, ← div_eq_mul_inv]
    exact (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hr₀).mp hN_pow |>.trans_eq (mul_comm _ _))
  let A : Set ℂ := {z : ℂ | (1 / 4 : ℝ) < ‖z‖ ∧ ‖z‖ < 2}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let F : ℕ → ℂ → ℂ := fun k z ↦ q ((((1 / 2 : ℝ) ^ (k + N) : ℝ) : ℂ) * z)
  have hscale_P₀ : ∀ k : ℕ, ∀ z ∈ A, (((1 / 2 : ℝ) ^ (k + N) : ℝ) : ℂ) * z ∈ P₀ := by
    intro k z hz
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + N) := by positivity
    have hnorm_eq : ‖(((1 / 2 : ℝ) ^ (k + N) : ℝ) : ℂ) * z‖ =
        (1 / 2 : ℝ) ^ (k + N) * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    have hle_N : (1 / 2 : ℝ) ^ (k + N) ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_left N k)
    refine ⟨mem_ball_zero_iff.mpr ?_, fun h0 ↦ ?_⟩
    · rw [hnorm_eq]
      calc (1 / 2 : ℝ) ^ (k + N) * ‖z‖
          < (1 / 2 : ℝ) ^ (k + N) * 2 := mul_lt_mul_of_pos_left hz.2 hpos
        _ ≤ (1 / 2 : ℝ) ^ N * 2 := by nlinarith
        _ = 2 * (1 / 2 : ℝ) ^ N := mul_comm _ _
        _ < r₀ := h2_half_N
    · have hnorm0 : ‖(((1 / 2 : ℝ) ^ (k + N) : ℝ) : ℂ) * z‖ = 0 := by rw [h0, norm_zero]
      rw [hnorm_eq] at hnorm0
      nlinarith [hz.1]
  have hF_diff : ∀ k : ℕ, DifferentiableOn ℂ (F k) A := fun k z hz ↦ by
    have hmem := hscale_P₀ k z hz
    have hq_at : DifferentiableAt ℂ q ((((1 / 2 : ℝ) ^ (k + N) : ℝ) : ℂ) * z) :=
      (hq_diff _ hmem).differentiableAt (hP₀_open.mem_nhds hmem)
    exact (hq_at.comp z (differentiableAt_id.const_mul _)).differentiableWithinAt
  have hnorm_F : Complex.IsNormalFamilyOn F A :=
    Complex.isNormalFamilyOn_of_omits_two_values hA_open isPreconnected_annulus_quarter_two
      hF_diff zero_ne_one (fun k z hz ↦ hq_ne0 _ (hscale_P₀ k z hz))
      (fun k z hz ↦ hq_ne1 _ (hscale_P₀ k z hz))
  let K : Set ℂ := Metric.sphere (0 : ℂ) 1
  have hKA : K ⊆ A := fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨by linarith, by linarith⟩
  have hK : IsCompact K := isCompact_sphere 0 1
  have hunit_z : ∀ (m_exp : ℕ) {u : ℂ},
      u ∈ Metric.sphere (0 : ℂ) ((1 / 2 : ℝ) ^ (m_exp + N)) →
      ∃ z ∈ K, q u = F m_exp z := fun m_exp {u} hu ↦ by
    have hu_norm : ‖u‖ = (1 / 2 : ℝ) ^ (m_exp + N) := mem_sphere_zero_iff_norm.mp hu
    let sc : ℝ := (1 / 2 : ℝ) ^ (m_exp + N)
    have hsc_pos : 0 < sc := by positivity
    refine ⟨((sc⁻¹ : ℝ) : ℂ) * u, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hsc_pos), hu_norm, inv_mul_cancel₀ hsc_pos.ne']
    · dsimp only [F, sc]
      congr 1
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hsc_pos.ne',
        Complex.ofReal_one, one_mul]
  have hpow_lt_r₀ : ∀ k₀ : ℕ, (1 / 2 : ℝ) ^ (k₀ + N) < r₀ := fun k₀ ↦ by
    have hle : (1 / 2 : ℝ) ^ (k₀ + N) ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_left N k₀)
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ N := by positivity
    linarith
  have hex_loc : ∃ (ρ : ℝ) (G₀ : ℂ → OnePoint ℂ), 0 < ρ ∧ ρ < r₀ ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G₀ (Metric.ball 0 ρ) ∧
      EqOn G₀ g₁ (Metric.ball 0 ρ \ {0}) := by
    obtain ⟨φ, hφ, ⟨h, hh_diff, hh_conv⟩ | hdiv⟩ :=
      (Complex.isNormalFamilyOn_iff F A).mp hnorm_F id strictMono_id
    · obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hh_diff.continuousOn.mono hKA)
      have hunif : TendstoUniformlyOn (fun k ↦ F (φ k)) h atTop K :=
        (tendstoLocallyUniformlyOn_iff_forall_isCompact hA_open).mp hh_conv K hKA hK
      obtain ⟨k₀, hk₀⟩ :=
        eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hunif) 1 zero_lt_one)
      have hsph : ∀ k ≥ k₀, ∀ u ∈ Metric.sphere (0 : ℂ) ((1 / 2 : ℝ) ^ (φ k + N)),
          ‖q u‖ ≤ C + 1 := fun k hk u hu ↦ by
        obtain ⟨z, hzK, hqu⟩ := hunit_z (φ k) hu
        have hdist : dist (h z) (F (φ k) z) < 1 := hk₀ k hk z hzK
        have htri : ‖F (φ k) z‖ ≤ ‖h z‖ + dist (h z) (F (φ k) z) := by
          calc ‖F (φ k) z‖ = ‖h z + (F (φ k) z - h z)‖ := by ring_nf
            _ ≤ ‖h z‖ + ‖F (φ k) z - h z‖ := norm_add_le _ _
            _ = ‖h z‖ + dist (h z) (F (φ k) z) := by rw [dist_comm, dist_eq_norm]
        rw [hqu]
        linarith [hC z hzK]
      obtain ⟨ρ, hρ_pos, hρ_lt, hbdd⟩ :=
        bddAbove_puncturedBall_of_dyadic_spheres hq_diff (hpow_lt_r₀ k₀) hφ (hφ.id_le k₀) hsph
      let H : ℂ → ℂ := Function.update q 0 (limUnder (𝓝[≠] 0) q)
      have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 ρ) :=
        Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds 0 hρ_pos)
          (hq_diff.mono fun z hz ↦ ⟨Metric.ball_subset_ball hρ_lt.le hz.1, hz.2⟩) hbdd
      refine ⟨ρ, fun w ↦ (H w : OnePoint ℂ), hρ_pos, hρ_lt, ?_, ?_⟩
      · intro w hw
        have hH_at := (hH_diff w hw).differentiableAt (Metric.isOpen_ball.mem_nhds hw)
        exact (OnePoint.mdifferentiableAt_coe_comp_iff.mpr
          (mdifferentiableAt_iff_differentiableAt.mpr hH_at)).mdifferentiableWithinAt
      · intro w hw
        have hw_P₀ : w ∈ P₀ := ⟨Metric.ball_subset_ball hρ_lt.le hw.1, hw.2⟩
        simp only [H, Function.update_of_ne hw.2, hq_coe w hw_P₀]
    · obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hdiv 1 K hKA hK)
      let qi : ℂ → ℂ := fun w ↦ (q w)⁻¹
      have hqi_diff : DifferentiableOn ℂ qi P₀ :=
        fun w hw ↦ (hq_diff w hw).inv (hq_ne0 w hw)
      have hsph : ∀ k ≥ k₀, ∀ u ∈ Metric.sphere (0 : ℂ) ((1 / 2 : ℝ) ^ (φ k + N)),
          ‖qi u‖ ≤ 1 := fun k hk u hu ↦ by
        obtain ⟨z, hzK, hqu⟩ := hunit_z (φ k) hu
        have hge1 : 1 ≤ ‖q u‖ := by simpa [hqu] using hk₀ k hk z hzK
        dsimp only [qi]
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ hge1
      obtain ⟨ρ, hρ_pos, hρ_lt, hbdd⟩ :=
        bddAbove_puncturedBall_of_dyadic_spheres hqi_diff (hpow_lt_r₀ k₀) hφ (hφ.id_le k₀) hsph
      let H : ℂ → ℂ := Function.update qi 0 (limUnder (𝓝[≠] 0) qi)
      have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 ρ) :=
        Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds 0 hρ_pos)
          (hqi_diff.mono fun z hz ↦ ⟨Metric.ball_subset_ball hρ_lt.le hz.1, hz.2⟩) hbdd
      refine ⟨ρ, fun w ↦ Complex.recipSphere (H w : OnePoint ℂ), hρ_pos, hρ_lt, ?_, ?_⟩
      · intro w hw
        have hH_at := (hH_diff w hw).differentiableAt (Metric.isOpen_ball.mem_nhds hw)
        have hcoe_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun u ↦ (H u : OnePoint ℂ)) w :=
          OnePoint.mdifferentiableAt_coe_comp_iff.mpr
            (mdifferentiableAt_iff_differentiableAt.mpr hH_at)
        exact ((Complex.mdifferentiable_recipSphere _).comp w hcoe_at).mdifferentiableWithinAt
      · intro w hw
        have hw_P₀ : w ∈ P₀ := ⟨Metric.ball_subset_ball hρ_lt.le hw.1, hw.2⟩
        have hqi_ne0 : qi w ≠ 0 := inv_ne_zero (hq_ne0 w hw_P₀)
        simp only [H, Function.update_of_ne hw.2, Complex.recipSphere_coe_of_ne_zero hqi_ne0,
          qi, inv_inv, hq_coe w hw_P₀]
  obtain ⟨ρ, G₀, hρ_pos, hρ_lt, hG₀_md, hG₀_eq⟩ := hex_loc
  let G : ℂ → OnePoint ℂ := Function.update g z₀ (m • G₀ 0)
  refine ⟨G, fun z hz ↦ ?_, fun z hz ↦ Function.update_of_ne hz.2 _ _⟩
  by_cases hzz₀ : z = z₀
  · subst hzz₀
    have htr : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun u : ℂ ↦ u - z) z :=
      mdifferentiableAt_iff_differentiableAt.mpr (differentiableAt_id.sub_const z)
    have hG₀_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G₀ ((fun u : ℂ ↦ u - z) z) := by
      dsimp only
      rw [sub_self]
      exact (hG₀_md 0 (Metric.mem_ball_self hρ_pos)).mdifferentiableAt
        (Metric.ball_mem_nhds 0 hρ_pos)
    have hG₀_sub : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun u ↦ G₀ (u - z)) z :=
      MDifferentiableAt.comp z hG₀_at htr
    have hloc_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun u ↦ m • G₀ (u - z)) z :=
      (hm_md _).comp z hG₀_sub
    have hev : G =ᶠ[𝓝 z] fun u ↦ m • G₀ (u - z) := by
      filter_upwards [Metric.ball_mem_nhds z hρ_pos] with u hu
      by_cases huz : u = z
      · subst huz
        simp [G]
      · have hu_p : u - z ∈ Metric.ball (0 : ℂ) ρ \ {0} :=
          ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hu, sub_ne_zero.mpr huz⟩
        rw [show G u = g u from Function.update_of_ne huz _ _, hG₀_eq hu_p]
        simp [g₁, add_sub_cancel, smul_inv_smul]
    exact (hloc_at.congr_of_eventuallyEq hev).mdifferentiableWithinAt
  · have hz_p : z ∈ Metric.ball z₀ r₀ \ {z₀} := ⟨hz, hzz₀⟩
    have hg_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z :=
      (hg z hz_p).mdifferentiableAt ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds hz_p)
    have hev : G =ᶠ[𝓝 z] g := by
      filter_upwards [isOpen_ne.mem_nhds hzz₀] with u hu
      exact Function.update_of_ne hu _ _
    exact (hg_at.congr_of_eventuallyEq hev).mdifferentiableWithinAt

/-- **Meromorphic Great Picard Theorem for class $\mathbb{K}$ (three-value form)**: at every
singularity $z \in E$ of $f \in \mathbb{K}$, every open neighborhood $V \ni z$, and any three
pairwise distinct points $a, b, c \in \widehat{\mathbb{C}}$, there exists $w \in V \cap E^c$ with
$f(w) \in \{a, b, c\}$. -/
theorem IsClassK.exists_mem_inter_compl_eq_of_three {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK E f) {z : OnePoint ℂ} (hz : z ∈ E)
    {V : Set (OnePoint ℂ)} (hV : IsOpen V) (hzV : z ∈ V)
    {a b c : OnePoint ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ w ∈ V ∩ Eᶜ, f w = a ∨ f w = b ∨ f w = c := by
  by_contra hnone
  push Not at hnone
  obtain ⟨c₀, ⟨hc₀V, hc₀E⟩, V₀, hV₀, hiso⟩ := hf.exists_isolated_mem_inter hV ⟨z, hzV, hz⟩
  let e := chartAt ℂ c₀
  have hc₀e : c₀ ∈ e.source := mem_chart_source ℂ c₀
  have hc₀V₀ : c₀ ∈ V₀ := (hiso.symm ▸ mem_singleton c₀).1
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp
    (e.isOpen_image_of_subset_source ((hV.inter hV₀).inter e.open_source) inter_subset_right)
    (e c₀) ⟨c₀, ⟨⟨hc₀V, hc₀V₀⟩, hc₀e⟩, rfl⟩
  have hsub : ∀ w ∈ Metric.ball (e c₀) r₀ \ {e c₀},
      e.symm w ∈ V ∩ Eᶜ ∧ w ∈ e.target := fun w ⟨hwb, hwne⟩ ↦ by
    obtain ⟨u, ⟨⟨huV, huV₀⟩, hue⟩, rfl⟩ := hball hwb
    rw [e.left_inv hue]
    refine ⟨⟨huV, fun huE ↦ hwne ?_⟩, e.map_source hue⟩
    have huc₀ : u = c₀ := mem_singleton_iff.mp (hiso ▸ ⟨huV₀, huE⟩)
    exact congrArg e huc₀
  have hg_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun w ↦ f (e.symm w))
      (Metric.ball (e c₀) r₀ \ {e c₀}) := fun w hw ↦ by
    have hes : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm w :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ c₀) (hsub w hw).2
    exact ((hf.mdifferentiableAt (hsub w hw).1.2).comp w hes).mdifferentiableWithinAt
  obtain ⟨G, hG_md, hG_eq⟩ := exists_mdifferentiableOn_extension_of_omits_three hr₀ hg_md
    hab hac hbc fun w hw ↦ hnone (e.symm w) (hsub w hw).1
  let W : Set (OnePoint ℂ) := e.source ∩ e ⁻¹' Metric.ball (e c₀) r₀
  have hW_open : IsOpen W :=
    e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hc₀W : c₀ ∈ W := ⟨hc₀e, Metric.mem_ball_self hr₀⟩
  have hGe_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun y ↦ G (e y)) W := fun y hy ↦ by
    have he_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e y :=
      mdifferentiableAt_atlas (chart_mem_atlas ℂ c₀) hy.1
    have hG_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G (e y) :=
      (hG_md (e y) hy.2).mdifferentiableAt (Metric.isOpen_ball.mem_nhds hy.2)
    exact (hG_at.comp y he_at).mdifferentiableWithinAt
  refine hf.maximal hc₀E hW_open hc₀W hGe_md fun y ⟨⟨hye, hyb⟩, hyEc⟩ ↦ ?_
  have hne : e y ≠ e c₀ := fun h ↦ hyEc (e.injOn hye hc₀e h ▸ hc₀E)
  simpa [e.left_inv hye] using hG_eq ⟨hyb, hne⟩

/-- **Meromorphic Great Picard Theorem for class $\mathbb{K}$ (`ncard` form)**: at every
singularity $z \in E$ of $f \in \mathbb{K}$ and every open neighborhood $V \ni z$, the set of
values omitted by $f$ on $V \cap E^c$ is finite and has cardinality at most $2$. -/
theorem IsClassK.ncard_compl_image_inter_le_two {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK E f) {z : OnePoint ℂ} (hz : z ∈ E)
    {V : Set (OnePoint ℂ)} (hV : IsOpen V) (hzV : z ∈ V) :
    (f '' (V ∩ Eᶜ))ᶜ.Finite ∧ (f '' (V ∩ Eᶜ))ᶜ.ncard ≤ 2 := by
  set S : Set (OnePoint ℂ) := (f '' (V ∩ Eᶜ))ᶜ
  have hno3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a = b ∨ a = c ∨ b = c := by
    intro a ha b hb c hc
    by_contra hdist
    push Not at hdist
    obtain ⟨w, hw, hfa | hfb | hfc⟩ :=
      hf.exists_mem_inter_compl_eq_of_three hz hV hzV hdist.1 hdist.2.1 hdist.2.2
    · exact ha ⟨w, hw, hfa⟩
    · exact hb ⟨w, hw, hfb⟩
    · exact hc ⟨w, hw, hfc⟩
  rcases S.eq_empty_or_nonempty with hemp | ⟨a, ha⟩
  · rw [hemp]
    exact ⟨finite_empty, by simp⟩
  · by_cases hex_b : ∃ b ∈ S, b ≠ a
    · obtain ⟨b, hb, hba⟩ := hex_b
      have hsub : S ⊆ ({a, b} : Set (OnePoint ℂ)) := fun c hc ↦ by
        rcases hno3 a ha b hb c hc with hab | hac | hbc
        · exact absurd hab hba.symm
        · exact Or.inl hac.symm
        · exact Or.inr (mem_singleton_iff.mpr hbc.symm)
      have hfin_ab : ({a, b} : Set (OnePoint ℂ)).Finite := (finite_singleton b).insert a
      exact ⟨hfin_ab.subset hsub, (ncard_le_ncard hsub hfin_ab).trans (ncard_pair hba.symm).le⟩
    · push Not at hex_b
      have hsub : S ⊆ ({a} : Set (OnePoint ℂ)) := fun c hc ↦ mem_singleton_iff.mpr (hex_b c hc)
      exact ⟨(finite_singleton a).subset hsub,
        (ncard_le_ncard hsub (finite_singleton a)).trans (by simp)⟩

end MeromorphicGreatPicard

end Dynamics
