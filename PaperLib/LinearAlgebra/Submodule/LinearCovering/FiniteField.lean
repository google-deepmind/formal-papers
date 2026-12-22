module

public import PaperLib.LinearAlgebra.Submodule.LinearCovering.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projection

/-!
# Minimal Subcoverings, Infinite-Field Avoidance, and Clark's Linear Covering Number Theorem

Over a field `K`, passing from a finite linear covering `s : Finset (Submodule K V)` of a vector
space `V` to an inclusion-minimal subcovering `t ⊆ s` isolates a direction vector `x ∈ W₀` missed
by every other subspace in `t.erase W₀` alongside an external basepoint `y ∉ W₀`. Assigning to each
scalar `c : K` a subspace in `t.erase W₀` containing the affine-line point `y + c • x` produces an
injection `K → ↥(t.erase W₀)`.

This single geometric mechanism simultaneously yields:
* **Subspace avoidance over infinite fields**: no vector space over an infinite field `K` admits a
  finite linear covering, so `PaperLib.Submodule.linearCoveringNumber K V = ⊤`.
* **Sharp finite-field lower bound**: over a finite field `K`, every linear covering `𝒮` satisfies
  `(Nat.card K : ℕ∞) + 1 ≤ 𝒮.encard`, hence `(Nat.card K : ℕ∞) + 1 ≤ linearCoveringNumber K V`.
* **Clark's linear covering number theorem**: combining the canonical `(Nat.card K + 1)`-line
  pencil `PaperLib.Submodule.planeLinearCovering K` in `K × K` with a split linear projection
  `V →ₗ[K] K × K` constructed via `Submodule.exists_isCompl` whenever `2 ≤ Module.rank K V` proves
  `PaperLib.Submodule.linearCoveringNumber K V = (Nat.card K : ℕ∞) + 1` for every finite- or
  infinite-dimensional vector space of rank at least `2` over a finite field `K`.

## Main declarations

* `PaperLib.Submodule.exists_minimal_finset_isLinearCovering`,
  `PaperLib.Submodule.exists_notMem_biUnion_erase_of_minimal`,
  `PaperLib.Submodule.exists_affine_line_injection_erase_of_minimal`: inclusion-minimal finite
  subcoverings and the injective affine-line map `K → Submodule K V` into `t.erase W₀`.
* `PaperLib.Submodule.not_isLinearCovering_of_finite`,
  `PaperLib.Submodule.not_isIndexedLinearCovering_of_finite`,
  `PaperLib.Submodule.linearCoveringNumber_eq_top_of_infinite`: impossibility of finite linear
  coverings over infinite fields.
* `PaperLib.Submodule.natCard_add_one_le_card_of_isLinearCovering`,
  `PaperLib.Submodule.natCard_add_one_le_encard_of_isLinearCovering`,
  `PaperLib.Submodule.natCard_add_one_le_linearCoveringNumber`,
  `PaperLib.Submodule.natCard_add_one_le_card_of_exists_subset_isLinearCovering`: finite-field
  lower bounds on finite coverings, arbitrary coverings, covering numbers, and indexed supersets.
* `PaperLib.Submodule.planeLinearCovering`,
  `PaperLib.Submodule.isLinearCovering_planeLinearCovering`,
  `PaperLib.Submodule.encard_planeLinearCovering_eq_enatCard_add_one`,
  `PaperLib.Submodule.encard_planeLinearCovering`,
  `PaperLib.Submodule.exists_surjective_linearMap_prod_of_two_le_rank`:
  canonical hyperplane pencil in `K × K` and split linear projection from any space of rank `≥ 2`.
* `PaperLib.Submodule.linearCoveringNumber_eq_natCard_add_one`,
  `PaperLib.Submodule.linearCoveringNumber_eq_card_add_one`,
  `PaperLib.Submodule.linearCoveringNumber_eq_natCard_add_one_of_two_le_finrank`,
  `PaperLib.Submodule.linearCoveringNumber_eq_card_add_one_of_two_le_finrank`: **Clark's Theorem**
  in general cardinal rank (`[Finite K]` and `[Fintype K]`) and finite-dimensional
  `Module.finrank` form.
* `PaperLib.Submodule.not_module_finite_polynomial`,
  `PaperLib.Submodule.linearCoveringNumber_polynomial`,
  `PaperLib.Submodule.exists_isLinearCovering_fin_two_zmod_three`,
  `PaperLib.Submodule.linearCoveringNumber_fin_two_zmod_three`,
  `PaperLib.Submodule.not_module_finite_polynomial_zmod_three`,
  `PaperLib.Submodule.linearCoveringNumber_polynomial_zmod_three`,
  `PaperLib.Submodule.exists_isLinearCovering_fin_two_zmod_five`,
  `PaperLib.Submodule.linearCoveringNumber_fin_two_zmod_five`: concrete finite- and
  infinite-dimensional witnesses over `ZMod 3` and `ZMod 5`.

## References

* Bhawesh Mishra, *Polynomials with factors of the form $(x^q-a)$ with roots modulo every
  integer*, arXiv:2408.05872 (2024) (source licensed under CC BY 4.0).
-/

public section

open Submodule

namespace PaperLib.Submodule

section MinimalAndAffineInjection

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Every finite linear covering `s : Finset (Submodule K V)` contains an inclusion-minimal finite
linear covering `t ⊆ s` such that no strict subset `u ⊂ t` is a linear covering of `V`. -/
theorem exists_minimal_finset_isLinearCovering {s : Finset (Submodule K V)}
    (hs : IsLinearCovering (s : Set (Submodule K V))) :
    ∃ t ⊆ s, IsLinearCovering (t : Set (Submodule K V)) ∧
      ∀ u ⊂ t, ¬ IsLinearCovering (u : Set (Submodule K V)) := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hmin : ∀ u ⊂ s, ¬ IsLinearCovering (u : Set (Submodule K V))
    · exact ⟨s, Finset.Subset.refl s, hs, hmin⟩
    · push Not at hmin
      obtain ⟨s', hs's, hs'cov⟩ := hmin
      obtain ⟨t, hts', htcov, htmin⟩ := ih s' hs's hs'cov
      exact ⟨t, hts'.trans hs's.subset, htcov, htmin⟩

/-- In an inclusion-minimal finite linear covering `t`, each member `W₀ ∈ t` contains a vector `x`
missed by the union of `t.erase W₀`. -/
theorem exists_notMem_biUnion_erase_of_minimal [DecidableEq (Submodule K V)]
    {t : Finset (Submodule K V)} (ht : IsLinearCovering (t : Set (Submodule K V)))
    (hmin : ∀ u ⊂ t, ¬ IsLinearCovering (u : Set (Submodule K V)))
    {W₀ : Submodule K V} (hW₀ : W₀ ∈ t) :
    ∃ x : V, x ∈ (W₀ : Set V) \ ⋃ W ∈ t.erase W₀, (W : Set V) := by
  by_contra hno
  have hsub : ∀ x ∈ W₀, ∃ W ∈ t.erase W₀, x ∈ W := by
    intro x hxW₀
    by_contra hx
    apply hno
    refine ⟨x, hxW₀, ?_⟩
    simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]
    exact hx
  refine hmin (t.erase W₀) (Finset.erase_ssubset hW₀) ?_
  rw [isLinearCovering_iff]
  refine ⟨fun W hW ↦ ht.ne_top (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hW)), fun v ↦ ?_⟩
  obtain ⟨W, hWt, hvW⟩ := ht.exists_mem v
  by_cases hWW₀ : W = W₀
  · subst hWW₀
    obtain ⟨W', hW'er, hvW'⟩ := hsub v hvW
    exact ⟨W', Finset.mem_coe.mpr hW'er, hvW'⟩
  · exact ⟨W, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hWW₀, Finset.mem_coe.mp hWt⟩), hvW⟩

/-- **Affine-line injection for minimal finite linear coverings**: given an inclusion-minimal finite
linear covering `t` of a `K`-vector space `V` and any `W₀ ∈ t`, there exist a direction vector
`x ∈ (W₀ : Set V) \ ⋃ W ∈ t.erase W₀, (W : Set V)`, a basepoint `y ∉ W₀`, and an injective map
`φ : K → Submodule K V` into `t.erase W₀` such that `y + c • x ∈ φ c` for every `c : K`. -/
theorem exists_affine_line_injection_erase_of_minimal [DecidableEq (Submodule K V)]
    {t : Finset (Submodule K V)} (ht : IsLinearCovering (t : Set (Submodule K V)))
    (hmin : ∀ u ⊂ t, ¬ IsLinearCovering (u : Set (Submodule K V)))
    {W₀ : Submodule K V} (hW₀ : W₀ ∈ t) :
    ∃ (x y : V) (φ : K → Submodule K V),
      x ∈ (W₀ : Set V) \ ⋃ W ∈ t.erase W₀, (W : Set V) ∧
      y ∉ W₀ ∧
      (∀ c : K, φ c ∈ t.erase W₀ ∧ y + c • x ∈ φ c) ∧
      Function.Injective φ := by
  obtain ⟨x, hx⟩ := exists_notMem_biUnion_erase_of_minimal ht hmin hW₀
  have hxW₀ : x ∈ W₀ := hx.1
  have hxErase : ∀ W ∈ t.erase W₀, x ∉ W := by
    intro W hW hxW
    exact hx.2 (Set.mem_biUnion hW hxW)
  have hnot_top : ¬ ∀ v : V, v ∈ W₀ := fun hall ↦
    ht.ne_top (Finset.mem_coe.mpr hW₀) (top_unique fun v _ ↦ hall v)
  push Not at hnot_top
  obtain ⟨y, hyW₀⟩ := hnot_top
  have hline : ∀ c : K, ∃ W ∈ t.erase W₀, y + c • x ∈ W := by
    intro c
    obtain ⟨W, hWt, hmem⟩ := ht.exists_mem (y + c • x)
    refine ⟨W, Finset.mem_erase.mpr ⟨?_, Finset.mem_coe.mp hWt⟩, hmem⟩
    rintro rfl
    have hy : y = (y + c • x) - c • x := by abel
    exact hyW₀ (hy ▸ W.sub_mem hmem (W.smul_mem c hxW₀))
  choose φ hφmem hφpt using hline
  refine ⟨x, y, φ, hx, hyW₀, fun c ↦ ⟨hφmem c, hφpt c⟩, ?_⟩
  intro c₁ c₂ hφeq
  by_contra hcne
  have hpt₁ : y + c₁ • x ∈ φ c₁ := hφpt c₁
  have hpt₂ : y + c₂ • x ∈ φ c₁ := hφeq ▸ hφpt c₂
  have hdiff : (c₁ - c₂) • x ∈ φ c₁ := by
    have hsub_eq : (y + c₁ • x) - (y + c₂ • x) = (c₁ - c₂) • x := by
      rw [add_sub_add_left_eq_sub, ← sub_smul]
    exact hsub_eq ▸ (φ c₁).sub_mem hpt₁ hpt₂
  have hc_ne_zero : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hcne
  have hx_mem : x ∈ φ c₁ := by
    simpa [inv_smul_smul₀ hc_ne_zero] using (φ c₁).smul_mem (c₁ - c₂)⁻¹ hdiff
  exact hxErase (φ c₁) (hφmem c₁) hx_mem

end MinimalAndAffineInjection

section InfiniteField

variable {K V : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]

/-- Over an infinite field `K`, no finite set `𝒮` of subspaces of `V` is a linear covering of `V`.
In particular, a vector space over an infinite field is never the union of finitely many proper
subspaces. -/
theorem not_isLinearCovering_of_finite {𝒮 : Set (Submodule K V)} (hfin : 𝒮.Finite) :
    ¬ IsLinearCovering 𝒮 := by
  classical
  intro h𝒮
  have hs : IsLinearCovering (hfin.toFinset : Set (Submodule K V)) := by
    rwa [Set.Finite.coe_toFinset]
  obtain ⟨t, -, ht, hmin⟩ := exists_minimal_finset_isLinearCovering hs
  obtain ⟨W₀, hW₀⟩ := ht.nonempty
  obtain ⟨_, _, φ, -, -, hφ, hφinj⟩ :=
    exists_affine_line_injection_erase_of_minimal ht hmin (Finset.mem_coe.mp hW₀)
  let ψ : K → ↥(t.erase W₀) := fun c ↦ ⟨φ c, (hφ c).1⟩
  have hψinj : Function.Injective ψ := fun c₁ c₂ h ↦ hφinj (congrArg Subtype.val h)
  have : Finite K := Finite.of_injective ψ hψinj
  exact not_finite K

/-- Over an infinite field `K`, no family of subspaces indexed by a finite type is an indexed linear
covering of `V`. -/
theorem not_isIndexedLinearCovering_of_finite {ι : Type*} [Finite ι] (W : ι → Submodule K V) :
    ¬ IsIndexedLinearCovering W := by
  rw [← isLinearCovering_range_iff]
  exact not_isLinearCovering_of_finite (Set.finite_range W)

variable (K V) in
/-- Over an infinite field `K`, every vector space `V` has `linearCoveringNumber K V = ⊤`. -/
theorem linearCoveringNumber_eq_top_of_infinite :
    linearCoveringNumber K V = ⊤ :=
  linearCoveringNumber_eq_top_iff.mpr fun _ h𝒮 hfin ↦ not_isLinearCovering_of_finite hfin h𝒮

end InfiniteField

section FiniteFieldLowerBound

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]

/-- Over a finite field `K`, every finite linear covering `s : Finset (Submodule K V)` has
cardinality at least `Nat.card K + 1`. -/
theorem natCard_add_one_le_card_of_isLinearCovering {s : Finset (Submodule K V)}
    (hs : IsLinearCovering (s : Set (Submodule K V))) :
    Nat.card K + 1 ≤ s.card := by
  classical
  obtain ⟨t, hts, ht, hmin⟩ := exists_minimal_finset_isLinearCovering hs
  obtain ⟨W₀, hW₀⟩ := ht.nonempty
  have hW₀t : W₀ ∈ t := Finset.mem_coe.mp hW₀
  obtain ⟨_, _, φ, -, -, hφ, hφinj⟩ := exists_affine_line_injection_erase_of_minimal ht hmin hW₀t
  let ψ : K → ↥(t.erase W₀) := fun c ↦ ⟨φ c, (hφ c).1⟩
  have hψinj : Function.Injective ψ := fun c₁ c₂ h ↦ hφinj (congrArg Subtype.val h)
  let _ := Fintype.ofFinite K
  have hcard_le : Nat.card K ≤ (t.erase W₀).card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_le_of_injective ψ hψinj
  have herase : (t.erase W₀).card + 1 = t.card := Finset.card_erase_add_one hW₀t
  have hts_card : t.card ≤ s.card := Finset.card_le_card hts
  omega

/-- Over a finite field `K`, every linear covering `𝒮` of `V` has extended cardinality at least
`(Nat.card K : ℕ∞) + 1`. -/
theorem natCard_add_one_le_encard_of_isLinearCovering {𝒮 : Set (Submodule K V)}
    (h𝒮 : IsLinearCovering 𝒮) :
    (Nat.card K : ℕ∞) + 1 ≤ 𝒮.encard := by
  by_cases hfin : 𝒮.Finite
  · have hs : IsLinearCovering (hfin.toFinset : Set (Submodule K V)) := by
      rwa [Set.Finite.coe_toFinset]
    have hle : Nat.card K + 1 ≤ hfin.toFinset.card :=
      natCard_add_one_le_card_of_isLinearCovering hs
    rw [hfin.encard_eq_coe_toFinset_card]
    exact_mod_cast hle
  · rw [Set.Infinite.encard_eq hfin]
    exact le_top

variable (K V) in
/-- Over a finite field `K`, the linear covering number of any `K`-vector space `V` is at least
`(Nat.card K : ℕ∞) + 1`. -/
theorem natCard_add_one_le_linearCoveringNumber :
    (Nat.card K : ℕ∞) + 1 ≤ linearCoveringNumber K V := by
  rw [linearCoveringNumber_def]
  refine le_sInf ?_
  rintro _ ⟨𝒮, h𝒮, rfl⟩
  exact natCard_add_one_le_encard_of_isLinearCovering h𝒮

/-- If the image `W '' (s : Set ι)` of `s : Finset ι` under `W : ι → Submodule K V` contains a
linear covering `𝒯` of `V` over a finite field `K`, then `Nat.card K + 1 ≤ s.card`. -/
theorem natCard_add_one_le_card_of_exists_subset_isLinearCovering {ι : Type*} {s : Finset ι}
    {W : ι → Submodule K V} (h : ∃ 𝒯 ⊆ W '' (s : Set ι), IsLinearCovering 𝒯) :
    Nat.card K + 1 ≤ s.card := by
  obtain ⟨𝒯, h𝒯sub, h𝒯⟩ := h
  have henc : ((Nat.card K + 1 : ℕ) : ℕ∞) ≤ (s.card : ℕ∞) := by
    calc
      ((Nat.card K + 1 : ℕ) : ℕ∞) = (Nat.card K : ℕ∞) + 1 := by push_cast; rfl
      _ ≤ 𝒯.encard := natCard_add_one_le_encard_of_isLinearCovering h𝒯
      _ ≤ (W '' (s : Set ι)).encard := Set.encard_le_encard h𝒯sub
      _ ≤ (s : Set ι).encard := Set.encard_image_le W (s : Set ι)
      _ = (s.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard s
  exact Nat.cast_le.mp henc

end FiniteFieldLowerBound

section PlanePencilAndSplitProjection

/-- The canonical pencil of all lines through the origin in `K × K` over a field `K`: the vertical
axis `LinearMap.ker (LinearMap.fst K K K)` together with the sloped lines
`LinearMap.ker (LinearMap.snd K K K - c • LinearMap.fst K K K)` for `c : K`. -/
def planeLinearCovering (K : Type*) [Field K] : Set (Submodule K (K × K)) :=
  insert (LinearMap.ker (LinearMap.fst K K K))
    (Set.range fun c : K ↦ LinearMap.ker (LinearMap.snd K K K - c • LinearMap.fst K K K))

/-- Definitional unfolding of `PaperLib.Submodule.planeLinearCovering`. -/
theorem planeLinearCovering_def (K : Type*) [Field K] :
    planeLinearCovering K =
      insert (LinearMap.ker (LinearMap.fst K K K))
        (Set.range fun c : K ↦ LinearMap.ker (LinearMap.snd K K K - c • LinearMap.fst K K K)) := by
  rfl

/-- The canonical line pencil `planeLinearCovering K` is a linear covering of `K × K`. -/
theorem isLinearCovering_planeLinearCovering (K : Type*) [Field K] :
    IsLinearCovering (planeLinearCovering K) := by
  rw [isLinearCovering_iff]
  refine ⟨?_, ?_⟩
  · rintro W (rfl | ⟨c, rfl⟩) htop
    · have h10 : ((1 : K), (0 : K)) ∈ LinearMap.ker (LinearMap.fst K K K) := htop ▸ mem_top
      exact one_ne_zero (LinearMap.mem_ker.mp h10)
    · dsimp only at htop
      have h01 :
          ((0 : K), (1 : K)) ∈ LinearMap.ker (LinearMap.snd K K K - c • LinearMap.fst K K K) :=
        htop ▸ mem_top
      have hzero : (1 : K) - c * 0 = 0 := LinearMap.mem_ker.mp h01
      rw [mul_zero, sub_zero] at hzero
      exact one_ne_zero hzero
  · rintro ⟨a, b⟩
    by_cases ha : a = 0
    · refine ⟨LinearMap.ker (LinearMap.fst K K K), Set.mem_insert _ _, ?_⟩
      simpa [LinearMap.mem_ker] using ha
    · refine ⟨LinearMap.ker (LinearMap.snd K K K - (b * a⁻¹) • LinearMap.fst K K K),
        Set.mem_insert_of_mem _ ⟨b * a⁻¹, rfl⟩, ?_⟩
      rw [LinearMap.mem_ker]
      simp [mul_assoc, inv_mul_cancel₀ ha]

/-- Over any field `K`, `planeLinearCovering K` has extended cardinality `ENat.card K + 1`. -/
theorem encard_planeLinearCovering_eq_enatCard_add_one (K : Type*) [Field K] :
    (planeLinearCovering K).encard = ENat.card K + 1 := by
  let L : K → Submodule K (K × K) :=
    fun c ↦ LinearMap.ker (LinearMap.snd K K K - c • LinearMap.fst K K K)
  have hLinj : Function.Injective L := by
    intro c₁ c₂ hL
    have hmem : ((1 : K), c₁) ∈ L c₂ := by
      rw [← hL, LinearMap.mem_ker]
      simp
    have heq : c₁ - c₂ * 1 = 0 := LinearMap.mem_ker.mp hmem
    rw [mul_one, sub_eq_zero] at heq
    exact heq
  have hnotMem : LinearMap.ker (LinearMap.fst K K K) ∉ Set.range L := by
    rintro ⟨c, hc⟩
    have hmem : ((0 : K), (1 : K)) ∈ LinearMap.ker (LinearMap.fst K K K) := by
      simp [LinearMap.mem_ker]
    rw [← hc, LinearMap.mem_ker] at hmem
    have hzero : (1 : K) - c * 0 = 0 := hmem
    rw [mul_zero, sub_zero] at hzero
    exact one_ne_zero hzero
  rw [planeLinearCovering_def, Set.encard_insert_of_notMem hnotMem, ← Set.image_univ,
    hLinj.encard_image, Set.encard_univ]

/-- Over a finite field `K`, `planeLinearCovering K` has extended cardinality
`(Nat.card K : ℕ∞) + 1`. -/
theorem encard_planeLinearCovering (K : Type*) [Field K] [Finite K] :
    (planeLinearCovering K).encard = (Nat.card K : ℕ∞) + 1 := by
  rw [encard_planeLinearCovering_eq_enatCard_add_one, ENat.card_eq_coe_natCard]

/-- Any `K`-vector space `V` over a field `K` with `2 ≤ Module.rank K V` admits a surjective
`K`-linear projection `V →ₗ[K] K × K`. -/
theorem exists_surjective_linearMap_prod_of_two_le_rank {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (hrank : 2 ≤ Module.rank K V) :
    ∃ f : V →ₗ[K] K × K, Function.Surjective f := by
  have hrank' : ((2 : ℕ) : Cardinal) ≤ Module.rank K V := by exact_mod_cast hrank
  obtain ⟨s, hscard, hsli⟩ := le_rank_iff_exists_linearIndependent_finset.mp hrank'
  have hcard_sub : Fintype.card ↥(s : Set V) = 2 := by simp [hscard]
  let e : Fin 2 ≃ ↥(s : Set V) := (Fintype.equivFinOfCardEq hcard_sub).symm
  let bvec : Fin 2 → V := fun i ↦ (e i : V)
  have hli : LinearIndependent K bvec := hsli.comp e e.injective
  let P : Submodule K V := Submodule.span K (Set.range bvec)
  let bP : Module.Basis (Fin 2) K P := Module.Basis.span hli
  obtain ⟨Q, hPQ⟩ := Submodule.exists_isCompl P
  let eProd : P ≃ₗ[K] K × K := bP.equivFun.trans (LinearEquiv.finTwoArrow K K)
  refine ⟨eProd.toLinearMap.comp (P.projectionOnto Q hPQ), ?_⟩
  exact eProd.surjective.comp (Submodule.projectionOnto_surjective hPQ)

end PlanePencilAndSplitProjection

section ClarksTheorem

/-- **Clark's Linear Covering Number Theorem**: for any vector space `V` over a finite field `K`
satisfying `2 ≤ Module.rank K V` (whether finite- or infinite-dimensional), the linear covering
number of `V` equals `(Nat.card K : ℕ∞) + 1`. -/
theorem linearCoveringNumber_eq_natCard_add_one (K V : Type*) [Field K] [Finite K]
    [AddCommGroup V] [Module K V] (hrank : 2 ≤ Module.rank K V) :
    linearCoveringNumber K V = (Nat.card K : ℕ∞) + 1 := by
  refine le_antisymm ?_ (natCard_add_one_le_linearCoveringNumber K V)
  obtain ⟨f, hf⟩ := exists_surjective_linearMap_prod_of_two_le_rank hrank
  calc
    linearCoveringNumber K V ≤ linearCoveringNumber K (K × K) :=
      linearCoveringNumber_le_of_surjective hf
    _ ≤ (planeLinearCovering K).encard :=
      (isLinearCovering_planeLinearCovering K).linearCoveringNumber_le_encard
    _ = (Nat.card K : ℕ∞) + 1 := encard_planeLinearCovering K

/-- `Fintype.card` form of **Clark's Linear Covering Number Theorem** over a finite field `K`. -/
theorem linearCoveringNumber_eq_card_add_one (K V : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] (hrank : 2 ≤ Module.rank K V) :
    linearCoveringNumber K V = (Fintype.card K : ℕ∞) + 1 := by
  rw [linearCoveringNumber_eq_natCard_add_one K V hrank, Nat.card_eq_fintype_card]

/-- Finite-dimensional `Module.finrank` form of **Clark's Linear Covering Number Theorem** over a
finite field `[Field K] [Finite K]`. -/
theorem linearCoveringNumber_eq_natCard_add_one_of_two_le_finrank (K V : Type*) [Field K]
    [Finite K] [AddCommGroup V] [Module K V] [Module.Free K V] [Module.Finite K V]
    (hfinrank : 2 ≤ Module.finrank K V) :
    linearCoveringNumber K V = (Nat.card K : ℕ∞) + 1 := by
  refine linearCoveringNumber_eq_natCard_add_one K V ?_
  let b := Module.Free.chooseBasis K V
  rw [← b.mk_eq_rank'', Cardinal.mk_fintype]
  rw [Module.finrank_eq_card_chooseBasisIndex] at hfinrank
  exact_mod_cast hfinrank

/-- Finite-dimensional `Module.finrank` and `Fintype.card` form of **Clark's Linear Covering Number
Theorem**. -/
theorem linearCoveringNumber_eq_card_add_one_of_two_le_finrank (K V : Type*) [Field K]
    [Fintype K] [AddCommGroup V] [Module K V] [Module.Free K V] [Module.Finite K V]
    (hfinrank : 2 ≤ Module.finrank K V) :
    linearCoveringNumber K V = (Fintype.card K : ℕ∞) + 1 := by
  rw [linearCoveringNumber_eq_natCard_add_one_of_two_le_finrank K V hfinrank,
    Nat.card_eq_fintype_card]

end ClarksTheorem

section Witnesses

/-- Over any field `K`, the univariate polynomial space `Polynomial K` is not finitely generated as
a `K`-module (it is infinite-dimensional). -/
theorem not_module_finite_polynomial (K : Type*) [Field K] :
    ¬ Module.Finite K (Polynomial K) := by
  intro hfin
  have : Finite ℕ := (Polynomial.basisMonomials K).linearIndependent.finite
  exact not_finite ℕ

/-- Over any field `K`, the univariate polynomial space `Polynomial K` has `Module.rank` at least
`2`. -/
theorem two_le_rank_polynomial (K : Type*) [Field K] :
    2 ≤ Module.rank K (Polynomial K) := by
  have hli :=
    (Polynomial.basisMonomials K).linearIndependent.comp (Fin.val : Fin 2 → ℕ) Fin.val_injective
  simpa using hli.cardinal_lift_le_rank

/-- Over any finite field `K`, the infinite-dimensional polynomial space `Polynomial K` has linear
covering number `(Nat.card K : ℕ∞) + 1`. -/
theorem linearCoveringNumber_polynomial (K : Type*) [Field K] [Finite K] :
    linearCoveringNumber K (Polynomial K) = (Nat.card K : ℕ∞) + 1 :=
  linearCoveringNumber_eq_natCard_add_one K (Polynomial K) (two_le_rank_polynomial K)

private lemma exists_isLinearCovering_fin_two_of_prime (p : ℕ) [Fact p.Prime] :
    ∃ 𝒮 : Set (Submodule (ZMod p) (Fin 2 → ZMod p)),
      IsLinearCovering 𝒮 ∧ 𝒮.encard = (p : ℕ∞) + 1 := by
  let e : (ZMod p × ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p) :=
    (LinearEquiv.finTwoArrow (ZMod p) (ZMod p)).symm
  refine ⟨Submodule.map (e : (ZMod p × ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p)) ''
      planeLinearCovering (ZMod p),
    (isLinearCovering_planeLinearCovering (ZMod p)).map_linearEquiv e, ?_⟩
  have hmap_inj :
      Function.Injective (Submodule.map (e : (ZMod p × ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p))) := by
    intro W₁ W₂ hW
    ext x
    have hx := SetLike.ext_iff.mp hW (e x)
    simpa using hx
  rw [hmap_inj.encard_image, encard_planeLinearCovering (ZMod p), Nat.card_zmod]

/-- The two-dimensional plane `Fin 2 → ZMod 3` over `ZMod 3` admits an explicit linear covering by
`4` proper subspaces. -/
theorem exists_isLinearCovering_fin_two_zmod_three :
    ∃ 𝒮 : Set (Submodule (ZMod 3) (Fin 2 → ZMod 3)), IsLinearCovering 𝒮 ∧ 𝒮.encard = 4 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨𝒮, h𝒮, hcard⟩ := exists_isLinearCovering_fin_two_of_prime 3
  exact ⟨𝒮, h𝒮, hcard⟩

/-- The linear covering number of `Fin 2 → ZMod 3` over `ZMod 3` is `4`. -/
theorem linearCoveringNumber_fin_two_zmod_three :
    linearCoveringNumber (ZMod 3) (Fin 2 → ZMod 3) = 4 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hrank : 2 ≤ Module.rank (ZMod 3) (Fin 2 → ZMod 3) := by
    rw [rank_fin_fun]
    rfl
  rw [linearCoveringNumber_eq_natCard_add_one (ZMod 3) (Fin 2 → ZMod 3) hrank, Nat.card_zmod]
  rfl

/-- `Polynomial (ZMod 3)` is an infinite-dimensional vector space over `ZMod 3`. -/
theorem not_module_finite_polynomial_zmod_three :
    ¬ Module.Finite (ZMod 3) (Polynomial (ZMod 3)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact not_module_finite_polynomial (ZMod 3)

/-- The infinite-dimensional polynomial space `Polynomial (ZMod 3)` over `ZMod 3` has linear
covering number `4`. -/
theorem linearCoveringNumber_polynomial_zmod_three :
    linearCoveringNumber (ZMod 3) (Polynomial (ZMod 3)) = 4 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [linearCoveringNumber_polynomial (ZMod 3), Nat.card_zmod]
  rfl

/-- The two-dimensional plane `Fin 2 → ZMod 5` over `ZMod 5` admits an explicit linear covering by
`6` proper subspaces. -/
theorem exists_isLinearCovering_fin_two_zmod_five :
    ∃ 𝒮 : Set (Submodule (ZMod 5) (Fin 2 → ZMod 5)), IsLinearCovering 𝒮 ∧ 𝒮.encard = 6 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨𝒮, h𝒮, hcard⟩ := exists_isLinearCovering_fin_two_of_prime 5
  exact ⟨𝒮, h𝒮, hcard⟩

/-- The linear covering number of `Fin 2 → ZMod 5` over `ZMod 5` is `6`. -/
theorem linearCoveringNumber_fin_two_zmod_five :
    linearCoveringNumber (ZMod 5) (Fin 2 → ZMod 5) = 6 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hrank : 2 ≤ Module.rank (ZMod 5) (Fin 2 → ZMod 5) := by
    rw [rank_fin_fun]
    rfl
  rw [linearCoveringNumber_eq_natCard_add_one (ZMod 5) (Fin 2 → ZMod 5) hrank, Nat.card_zmod]
  rfl

end Witnesses

end PaperLib.Submodule
