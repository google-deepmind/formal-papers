module

public import PaperLib.Topology.InfiniteDimensionalManifolds.ModelSpace

import Mathlib.Analysis.Real.Cardinality
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Toruńczyk's Discrete-Cells Property and Hilbert-Space Witnesses

This module develops discrete families of subsets (`TopologicalSpace.IsDiscreteFamily`),
Toruńczyk's discrete-cells property (`TopologicalSpace.HasTorunczykDiscreteCellsProperty`),
an explicit coordinate-shift homeomorphism $\ell_2 \times \mathbb{R} \simeq_t \ell_2$, (Lean with
standard axioms)
Hilbert-space witnesses on $\ell_2$, $\ell_2^f$, $\ell_2 \times \mathbb{R}$, and non-separable
$\ell^2(\mathbb{R})$, and the locally-compact obstruction ruling out the discrete-cells property
and homeomorphism to $\ell_2$ on nonempty $T_1$ weakly locally compact spaces (including
$\mathbb{R}$ and the Hilbert cube $Q$).

## Main declarations

- `TopologicalSpace.IsDiscreteFamily`, `TopologicalSpace.isDiscreteFamily_iff`,
  `TopologicalSpace.IsDiscreteFamily.mono`, `TopologicalSpace.IsDiscreteFamily.of_homeomorph`,
  `TopologicalSpace.isDiscreteFamily_iff_of_homeomorph`,
  `TopologicalSpace.IsDiscreteFamily.pairwise_disjoint`,
  `TopologicalSpace.isDiscreteFamily_of_locallyFinite_pairwise_disjoint_isClosed`,
  `TopologicalSpace.not_isDiscreteFamily_nat_nonempty_of_isCompact`: discrete families of subsets.
- `TopologicalSpace.HasTorunczykDiscreteCellsProperty`,
  `TopologicalSpace.hasTorunczykDiscreteCellsProperty_iff`,
  `TopologicalSpace.HasTorunczykDiscreteCellsProperty.of_homeomorph`,
  `TopologicalSpace.hasTorunczykDiscreteCellsProperty_iff_of_homeomorph`,
  `TopologicalSpace.HasTorunczykDiscreteCellsProperty.prod_left_of_compactSpace`,
  `TopologicalSpace.HasTorunczykDiscreteCellsProperty.prod_right_of_compactSpace`,
  `TopologicalSpace.HasTorunczykDiscreteCellsProperty.forall_finCube`: Toruńczyk's discrete-cells
  property, topological invariance, compact-factor product absorption, and finite-cube
  specialization.
- `TopologicalSpace.ell2SpaceProdRealHomeomorph`: explicit coordinate-shift homeomorphism
  $\ell_2 \times \mathbb{R} \simeq_t \ell_2$ with coordinate evaluation lemmas.
- `TopologicalSpace.hasTorunczykDiscreteCellsProperty_ell2Space`,
  `TopologicalSpace.hasTorunczykDiscreteCellsProperty_finiteSupportL2`,
  `TopologicalSpace.hasTorunczykDiscreteCellsProperty_of_homeomorph_ell2Space`,
  `TopologicalSpace.hasTorunczykDiscreteCellsProperty_of_nonempty_homeomorph_ell2Space`,
  `TopologicalSpace.hasTorunczykDiscreteCellsProperty_ell2Space_prod_real`,
  `TopologicalSpace.hasTorunczykDiscreteCellsProperty_lp_real`,
  `TopologicalSpace.not_separableSpace_lp_real`: proved under standard Lean axioms, Hilbert-space
  witnesses.
- `TopologicalSpace.not_hasTorunczykDiscreteCellsProperty_of_weaklyLocallyCompactSpace`,
  `TopologicalSpace.not_hasTorunczykDiscreteCellsProperty_real`,
  `TopologicalSpace.not_hasTorunczykDiscreteCellsProperty_hilbertCube`,
  `TopologicalSpace.not_nonempty_homeomorph_ell2Space_of_weaklyLocallyCompactSpace`,
  `TopologicalSpace.not_nonempty_real_homeomorph_ell2Space`,
  `TopologicalSpace.not_nonempty_hilbertCube_homeomorph_ell2Space`: locally-compact obstruction.
-/

@[expose] public section

open Function Metric Set Topology

namespace TopologicalSpace

section DiscreteFamily

/-- A family of subsets `A : ι → Set X` of a topological space $X$ is *discrete* if every point
$x \in X$ has an open neighborhood meeting at most one member `A i` of the family. -/
def IsDiscreteFamily {X : Type*} [TopologicalSpace X] {ι : Type*} (A : ι → Set X) : Prop :=
  ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ Set.Subsingleton {i : ι | (V ∩ A i).Nonempty}

/-- Unfolding characterization of `TopologicalSpace.IsDiscreteFamily`. -/
@[grind =]
lemma isDiscreteFamily_iff {X : Type*} [TopologicalSpace X] {ι : Type*} (A : ι → Set X) :
    IsDiscreteFamily A ↔
      ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ Set.Subsingleton {i : ι | (V ∩ A i).Nonempty} :=
  Iff.rfl

/-- Passing to smaller subsets preserves `TopologicalSpace.IsDiscreteFamily`. -/
theorem IsDiscreteFamily.mono {X : Type*} [TopologicalSpace X] {ι : Type*} {A B : ι → Set X}
    (hBA : ∀ i, B i ⊆ A i) (hA : IsDiscreteFamily A) : IsDiscreteFamily B := fun x ↦ by
  obtain ⟨V, hV, hxV, hsub⟩ := hA x
  exact ⟨V, hV, hxV, hsub.anti fun i hi ↦ hi.mono (inter_subset_inter_right V (hBA i))⟩

/-- Pushing a discrete family forward along a homeomorphism yields a discrete family. -/
theorem IsDiscreteFamily.of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Type*} {A : ι → Set X} (hA : IsDiscreteFamily A) (e : X ≃ₜ Y) :
    IsDiscreteFamily (fun i ↦ e '' A i) := fun y ↦ by
  obtain ⟨V, hV, hxV, hsub⟩ := hA (e.symm y)
  refine ⟨e.symm ⁻¹' V, hV.preimage e.symm.continuous, hxV, hsub.anti fun i hi ↦ ?_⟩
  obtain ⟨w, hwV, a, ha, rfl⟩ := hi
  exact ⟨a, by simpa only [mem_preimage, e.symm_apply_apply] using hwV, ha⟩

/-- Homeomorphism invariance of `TopologicalSpace.IsDiscreteFamily`. -/
theorem isDiscreteFamily_iff_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Type*} (A : ι → Set X) (e : X ≃ₜ Y) :
    IsDiscreteFamily (fun i ↦ e '' A i) ↔ IsDiscreteFamily A :=
  ⟨fun h ↦ by
    simpa only [image_image, Homeomorph.symm_apply_apply, image_id'] using h.of_homeomorph e.symm,
    fun h ↦ h.of_homeomorph e⟩

/-- Every discrete family of subsets is pairwise disjoint. -/
theorem IsDiscreteFamily.pairwise_disjoint {X : Type*} [TopologicalSpace X] {ι : Type*}
    {A : ι → Set X} (hA : IsDiscreteFamily A) : Pairwise (Disjoint on A) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  obtain ⟨V, -, hxV, hsub⟩ := hA x
  exact hij (hsub ⟨x, hxV, hxi⟩ ⟨x, hxV, hxj⟩)

/-- A locally finite, pairwise disjoint family of closed subsets is discrete. -/
theorem isDiscreteFamily_of_locallyFinite_pairwise_disjoint_isClosed {X : Type*}
    [TopologicalSpace X] {ι : Type*} {A : ι → Set X} (hlf : LocallyFinite A)
    (hdisj : Pairwise (Disjoint on A)) (hclosed : ∀ i, IsClosed (A i)) : IsDiscreteFamily A := by
  intro x
  obtain ⟨t, htx, hfin⟩ := hlf x
  obtain ⟨U, hUt, hUopen, hxU⟩ := mem_nhds_iff.mp htx
  let S : Set ι := {i | (U ∩ A i).Nonempty ∧ x ∉ A i}
  have hSfin : S.Finite := hfin.subset fun i hi ↦
    let ⟨y, hyU, hyA⟩ := hi.1
    ⟨y, hyA, hUt hyU⟩
  let K : Set X := ⋃ i ∈ S, A i
  have hKclosed : IsClosed K := hSfin.isClosed_biUnion fun i _ ↦ hclosed i
  have hxK : x ∉ K := by
    simp only [K, mem_iUnion, exists_prop, not_exists, not_and]
    exact fun i hi ↦ hi.2
  refine ⟨U ∩ Kᶜ, hUopen.inter hKclosed.isOpen_compl, ⟨hxU, hxK⟩, fun i hi j hj ↦ ?_⟩
  have hmem : ∀ k, ((U ∩ Kᶜ) ∩ A k).Nonempty → x ∈ A k := by
    intro k hk
    by_contra hxk
    obtain ⟨y, ⟨hyU, hyKc⟩, hyAk⟩ := hk
    exact hyKc (mem_biUnion (⟨⟨y, hyU, hyAk⟩, hxk⟩ : k ∈ S) hyAk)
  by_contra hij
  exact Set.disjoint_left.mp (hdisj hij) (hmem i hi) (hmem j hj)

/-- No countable family of nonempty subsets contained in a compact set can be discrete. -/
theorem not_isDiscreteFamily_nat_nonempty_of_isCompact {X : Type*} [TopologicalSpace X]
    {K : Set X} {A : ℕ → Set X} (hK : IsCompact K) (hne : ∀ n : ℕ, (A n).Nonempty)
    (hsub : ∀ n : ℕ, A n ⊆ K) : ¬ IsDiscreteFamily A := by
  intro hA
  choose V hV_open hxV hV_sub using hA
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hV_open fun x _ ↦ mem_iUnion.mpr ⟨x, hxV x⟩
  have huniv : (Set.univ : Set ℕ) ⊆ ⋃ x ∈ s, {n : ℕ | (V x ∩ A n).Nonempty} := by
    intro n _
    obtain ⟨a, ha⟩ := hne n
    obtain ⟨x, hxs, haVx⟩ := mem_iUnion₂.mp (hs (hsub n ha))
    exact mem_iUnion₂.mpr ⟨x, hxs, ⟨a, haVx, ha⟩⟩
  exact Set.infinite_univ ((s.finite_toSet.biUnion fun x _ ↦ (hV_sub x).finite).subset huniv)

/-- Non-vacuity witness: the natural-number singletons `fun n : ℕ ↦ {(n : ℝ)}` form a discrete
family of nonempty subsets in $\mathbb{R}$. -/
theorem exists_nontrivial_isDiscreteFamily :
    ∃ (X : Type) (tX : TopologicalSpace X) (A : ℕ → Set X),
      Nontrivial X ∧ (∀ n, (A n).Nonempty) ∧ @IsDiscreteFamily X tX ℕ A := by
  refine ⟨ℝ, inferInstance, fun n : ℕ ↦ {(n : ℝ)}, inferInstance, fun n ↦ ⟨(n : ℝ), rfl⟩,
    fun x ↦ ⟨Set.Ioo (x - 1 / 2) (x + 1 / 2), isOpen_Ioo, ⟨by linarith, by linarith⟩, ?_⟩⟩
  intro m hm n hn
  obtain ⟨_, ⟨hmy1, hmy2⟩, rfl⟩ := hm
  obtain ⟨_, ⟨hnz1, hnz2⟩, rfl⟩ := hn
  have h1 : m < n + 1 := by exact_mod_cast (by linarith : (m : ℝ) < (n : ℝ) + 1)
  have h2 : n < m + 1 := by exact_mod_cast (by linarith : (n : ℝ) < (m : ℝ) + 1)
  omega

/-- Non-tautology witness: the pairwise disjoint singletons `fun n : ℕ ↦ {1 / ((n : ℝ) + 1)}` in
$\mathbb{R}$ are contained in $[0, 1]$ and hence fail to be discrete. -/
theorem exists_nontrivial_not_isDiscreteFamily :
    ∃ (X : Type) (tX : TopologicalSpace X) (A : ℕ → Set X),
      Nontrivial X ∧ (∀ n, (A n).Nonempty) ∧ Pairwise (Disjoint on A) ∧
        ¬ @IsDiscreteFamily X tX ℕ A := by
  let A : ℕ → Set ℝ := fun n ↦ {1 / ((n : ℝ) + 1)}
  refine ⟨ℝ, inferInstance, A, inferInstance, fun n ↦ ⟨1 / ((n : ℝ) + 1), rfl⟩, ?_, ?_⟩
  · intro m n hmn
    rw [Function.onFun, Set.disjoint_singleton]
    intro heq
    have h1 : (m : ℝ) + 1 = (n : ℝ) + 1 := by
      simpa using congrArg (fun t : ℝ ↦ t⁻¹) heq
    exact hmn (Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ)))
  · refine not_isDiscreteFamily_nat_nonempty_of_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      (fun n ↦ ⟨1 / ((n : ℝ) + 1), rfl⟩) fun n x hx ↦ ?_
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨by positivity,
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩

end DiscreteFamily

section DiscreteCellsProperty

/-- A topological space $X$ satisfies *Toruńczyk's discrete-cells property* if for every open cover
$\mathcal{U}$ of $X$ and every sequence of continuous maps $f_n : Q \to X$ from the Hilbert cube
$Q = [0, 1]^{\mathbb{N}}$, there exists a sequence of continuous maps $g_n : Q \to X$ that are
$\mathcal{U}$-close to $f_n$ (for every $n, z$, some $U \in \mathcal{U}$ contains both $f_n(z)$ and
$g_n(z)$) and whose ranges form a discrete family in $X$. -/
def HasTorunczykDiscreteCellsProperty (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
    ∀ f : ℕ → HilbertCube → X, (∀ n, Continuous (f n)) →
      ∃ g : ℕ → HilbertCube → X, (∀ n, Continuous (g n)) ∧
        (∀ n z, ∃ U ∈ 𝒰, f n z ∈ U ∧ g n z ∈ U) ∧
        IsDiscreteFamily (fun n ↦ Set.range (g n))

/-- Unfolding characterization of `TopologicalSpace.HasTorunczykDiscreteCellsProperty`. -/
@[grind =]
lemma hasTorunczykDiscreteCellsProperty_iff (X : Type*) [TopologicalSpace X] :
    HasTorunczykDiscreteCellsProperty X ↔
      ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
        ∀ f : ℕ → HilbertCube → X, (∀ n, Continuous (f n)) →
          ∃ g : ℕ → HilbertCube → X, (∀ n, Continuous (g n)) ∧
            (∀ n z, ∃ U ∈ 𝒰, f n z ∈ U ∧ g n z ∈ U) ∧
            IsDiscreteFamily (fun n ↦ Set.range (g n)) := Iff.rfl

/-- Topological invariance: `TopologicalSpace.HasTorunczykDiscreteCellsProperty` transfers forward
along any homeomorphism $e : X \simeq_t Y$. -/
theorem HasTorunczykDiscreteCellsProperty.of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : HasTorunczykDiscreteCellsProperty X) (e : X ≃ₜ Y) :
    HasTorunczykDiscreteCellsProperty Y := by
  intro 𝒱 h𝒱_open h𝒱_cover f hf
  let 𝒰 : Set (Set X) := (fun V ↦ e ⁻¹' V) '' 𝒱
  have h𝒰_open : ∀ U ∈ 𝒰, IsOpen U := by
    rintro _ ⟨V, hV, rfl⟩; exact (h𝒱_open V hV).preimage e.continuous
  have h𝒰_cover : ⋃₀ 𝒰 = Set.univ := by
    ext x
    simp only [mem_sUnion, mem_univ, iff_true, 𝒰]
    obtain ⟨V, hV, hxV⟩ := mem_sUnion.mp (h𝒱_cover.symm ▸ mem_univ (e x))
    exact ⟨e ⁻¹' V, ⟨V, hV, rfl⟩, hxV⟩
  obtain ⟨g, hg_cont, hg_close, hg_disc⟩ :=
    hX 𝒰 h𝒰_open h𝒰_cover (fun n ↦ e.symm ∘ f n) fun n ↦ e.symm.continuous.comp (hf n)
  refine ⟨fun n ↦ e ∘ g n, fun n ↦ e.continuous.comp (hg_cont n), fun n z ↦ ?_, ?_⟩
  · obtain ⟨U, ⟨V, hV, rfl⟩, hfz, hgz⟩ := hg_close n z
    exact ⟨V, hV, by simpa only [mem_preimage, comp_apply, e.apply_symm_apply] using hfz, hgz⟩
  · simpa only [Set.range_comp] using hg_disc.of_homeomorph e

/-- Homeomorphism equivalence of `TopologicalSpace.HasTorunczykDiscreteCellsProperty`. -/
theorem hasTorunczykDiscreteCellsProperty_iff_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    HasTorunczykDiscreteCellsProperty X ↔ HasTorunczykDiscreteCellsProperty Y :=
  ⟨fun h ↦ h.of_homeomorph e, fun h ↦ h.of_homeomorph e.symm⟩

/-- Compact-factor product absorption on the right: if $X$ satisfies
`TopologicalSpace.HasTorunczykDiscreteCellsProperty` and $Y$ is compact, then $X \times Y$
satisfies `TopologicalSpace.HasTorunczykDiscreteCellsProperty`. -/
theorem HasTorunczykDiscreteCellsProperty.prod_left_of_compactSpace {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (hX : HasTorunczykDiscreteCellsProperty X) : HasTorunczykDiscreteCellsProperty (X × Y) := by
  intro 𝒲 h𝒲_open h𝒲_cover f hf
  have hrect : ∀ p : X × Y, ∃ W ∈ 𝒲, ∃ U : Set X, ∃ V : Set Y,
      IsOpen U ∧ IsOpen V ∧ p.1 ∈ U ∧ p.2 ∈ V ∧ U ×ˢ V ⊆ W := fun p ↦ by
    obtain ⟨W, hW, hpW⟩ := mem_sUnion.mp (h𝒲_cover.symm ▸ mem_univ p)
    obtain ⟨U, V, hU, hV, hp1, hp2, hsub⟩ := isOpen_prod_iff.mp (h𝒲_open W hW) p.1 p.2 hpW
    exact ⟨W, hW, U, V, hU, hV, hp1, hp2, hsub⟩
  choose W hW U V hU_open hV_open hxU hyV hUV_sub using hrect
  choose s hs_cover using fun x : X ↦
    isCompact_univ.elim_finite_subcover (fun y ↦ V (x, y)) (fun y ↦ hV_open (x, y))
      fun y _ ↦ mem_iUnion.mpr ⟨y, hyV (x, y)⟩
  let O : X → Set X := fun x ↦ ⋂ y ∈ s x, U (x, y)
  have h𝒰_open : ∀ A ∈ Set.range O, IsOpen A := by
    rintro _ ⟨x, rfl⟩; exact isOpen_biInter_finset fun y _ ↦ hU_open (x, y)
  have h𝒰_cover : ⋃₀ Set.range O = Set.univ := by
    ext x
    simp only [mem_sUnion, mem_range, exists_exists_eq_and, mem_univ, iff_true]
    exact ⟨x, mem_iInter₂.mpr fun y _ ↦ hxU (x, y)⟩
  obtain ⟨g₁, hg₁_cont, hg₁_close, hg₁_disc⟩ :=
    hX (Set.range O) h𝒰_open h𝒰_cover (fun n ↦ Prod.fst ∘ f n) fun n ↦
      continuous_fst.comp (hf n)
  let g : ℕ → HilbertCube → X × Y := fun n z ↦ (g₁ n z, (f n z).2)
  refine ⟨g, fun n ↦ (hg₁_cont n).prodMk (continuous_snd.comp (hf n)), fun n z ↦ ?_, fun p ↦ ?_⟩
  · obtain ⟨_, ⟨x, rfl⟩, hfz, hgz⟩ := hg₁_close n z
    obtain ⟨y, hys, hyV'⟩ := mem_iUnion₂.mp (hs_cover x (mem_univ (f n z).2))
    exact ⟨W (x, y), hW (x, y), hUV_sub (x, y) ⟨mem_iInter₂.mp hfz y hys, hyV'⟩,
      hUV_sub (x, y) ⟨mem_iInter₂.mp hgz y hys, hyV'⟩⟩
  · obtain ⟨A, hA_open, hpA, hA_sub⟩ := hg₁_disc p.1
    refine ⟨A ×ˢ Set.univ, hA_open.prod isOpen_univ, ⟨hpA, mem_univ p.2⟩,
      hA_sub.anti fun n hn ↦ ?_⟩
    obtain ⟨_, ⟨hqA, -⟩, z, rfl⟩ := hn
    exact ⟨g₁ n z, hqA, z, rfl⟩

/-- Compact-factor product absorption on the left: if $Y$ satisfies
`TopologicalSpace.HasTorunczykDiscreteCellsProperty` and $X$ is compact, then $X \times Y$
satisfies `TopologicalSpace.HasTorunczykDiscreteCellsProperty`. -/
theorem HasTorunczykDiscreteCellsProperty.prod_right_of_compactSpace {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    (hY : HasTorunczykDiscreteCellsProperty Y) : HasTorunczykDiscreteCellsProperty (X × Y) :=
  hY.prod_left_of_compactSpace.of_homeomorph (Homeomorph.prodComm Y X)

private def finCubeProj (n : ℕ) (z : HilbertCube) : Fin n → Set.Icc (0 : ℝ) 1 :=
  fun i ↦ z i.val

private def finCubeIncl (n : ℕ) (v : Fin n → Set.Icc (0 : ℝ) 1) : HilbertCube :=
  fun k ↦ if hk : k < n then v ⟨k, hk⟩ else hilbertCubeZero k

private lemma continuous_finCubeProj (n : ℕ) : Continuous (finCubeProj n) :=
  continuous_pi fun i ↦ continuous_apply i.val

private lemma continuous_finCubeIncl (n : ℕ) : Continuous (finCubeIncl n) := by
  refine continuous_pi fun k ↦ ?_
  by_cases hk : k < n
  · exact (show (fun v ↦ finCubeIncl n v k) = fun v ↦ v ⟨k, hk⟩ from
      funext fun v ↦ dite_eq_left hk) ▸ continuous_apply (⟨k, hk⟩ : Fin n)
  · exact (show (fun v ↦ finCubeIncl n v k) = fun _ ↦ hilbertCubeZero k from
      funext fun v ↦ dite_eq_right hk) ▸ continuous_const

private lemma finCubeProj_finCubeIncl (n : ℕ) (v : Fin n → Set.Icc (0 : ℝ) 1) :
    finCubeProj n (finCubeIncl n v) = v := by
  ext i
  exact congrArg Subtype.val (dite_eq_left i.isLt)

/-- Specialization of `TopologicalSpace.HasTorunczykDiscreteCellsProperty` to sequences of
continuous maps from finite cubes $[0, 1]^{m_k}$ of arbitrary dimensions $m_k \in \mathbb{N}$. -/
theorem HasTorunczykDiscreteCellsProperty.forall_finCube {X : Type*} [TopologicalSpace X]
    (hX : HasTorunczykDiscreteCellsProperty X) (m : ℕ → ℕ)
    (𝒰 : Set (Set X)) (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cover : ⋃₀ 𝒰 = Set.univ)
    (f : ∀ k : ℕ, (Fin (m k) → Set.Icc (0 : ℝ) 1) → X) (hf : ∀ k, Continuous (f k)) :
    ∃ g : ∀ k : ℕ, (Fin (m k) → Set.Icc (0 : ℝ) 1) → X, (∀ k, Continuous (g k)) ∧
      (∀ k v, ∃ U ∈ 𝒰, f k v ∈ U ∧ g k v ∈ U) ∧
      IsDiscreteFamily (fun k ↦ Set.range (g k)) := by
  obtain ⟨G, hG_cont, hG_close, hG_disc⟩ :=
    hX 𝒰 h𝒰_open h𝒰_cover (fun k ↦ f k ∘ finCubeProj (m k))
      fun k ↦ (hf k).comp (continuous_finCubeProj (m k))
  refine ⟨fun k ↦ G k ∘ finCubeIncl (m k),
    fun k ↦ (hG_cont k).comp (continuous_finCubeIncl (m k)),
    fun k v ↦ ?_, hG_disc.mono fun k ↦ Set.range_comp_subset_range _ _⟩
  simpa only [comp_apply, finCubeProj_finCubeIncl] using hG_close k (finCubeIncl (m k) v)

end DiscreteCellsProperty

section Ell2StabilityHomeomorphs

/-- Explicit coordinate-shift homeomorphism $\ell_2 \times \mathbb{R} \simeq_t \ell_2$ sending
$(x, r)$ to $(r, x_0, x_1, \dots)$, with inverse $y \mapsto ((y_{n+1})_{n \in \mathbb{N}}, y_0)$. -/
noncomputable def ell2SpaceProdRealHomeomorph : (ell2Space × ℝ) ≃ₜ ell2Space where
  toFun p :=
    ⟨fun n ↦ Nat.casesOn (motive := fun _ ↦ ℝ) n p.2 fun k ↦ p.1 k, by
      apply memℓp_gen
      rw [← summable_nat_add_iff 1]
      exact p.1.memℓp.summable (by norm_num : 0 < (2 : ENNReal).toReal)⟩
  invFun y :=
    (⟨fun n ↦ y (n + 1), by
      apply memℓp_gen
      exact (summable_nat_add_iff 1).mpr
        (y.memℓp.summable (by norm_num : 0 < (2 : ENNReal).toReal))⟩, y 0)
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by ext n; rfl) rfl
  right_inv y := by ext n; cases n <;> rfl
  continuous_toFun := by
    let L : (ell2Space × ℝ) →ₗ[ℝ] ell2Space :=
      { toFun := fun p ↦ ⟨fun n ↦ Nat.casesOn (motive := fun _ ↦ ℝ) n p.2 fun k ↦ p.1 k, by
          apply memℓp_gen
          rw [← summable_nat_add_iff 1]
          exact p.1.memℓp.summable (by norm_num : 0 < (2 : ENNReal).toReal)⟩
        map_add' := fun p q ↦ by ext n; rw [FunLike.coe_add, Pi.add_apply]; cases n <;> rfl
        map_smul' := fun c p ↦ by ext n; rw [FunLike.coe_smul, Pi.smul_apply]; cases n <;> rfl }
    have hbound : ∀ p : ell2Space × ℝ, ‖L p‖ ≤ 2 * ‖p‖ := fun p ↦ by
      have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      have htoReal : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
      have hsq : ‖L p‖ ^ (2 : ℝ) ≤ (2 * ‖p‖) ^ (2 : ℝ) := by
        rw [← htoReal, lp.norm_rpow_eq_tsum h2,
            ((L p).memℓp.summable h2).tsum_eq_zero_add, htoReal]
        have htail : (∑' n : ℕ, ‖L p (n + 1)‖ ^ (2 : ℝ)) = ‖p.1‖ ^ (2 : ℝ) := by
          rw [← htoReal, lp.norm_rpow_eq_tsum h2, htoReal]; rfl
        rw [htail, show ‖L p 0‖ = ‖p.2‖ from rfl, Real.rpow_two, Real.rpow_two, Real.rpow_two]
        nlinarith [norm_fst_le p, norm_snd_le p, norm_nonneg p, norm_nonneg p.1, norm_nonneg p.2]
      exact (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) (by norm_num : (0 : ℝ) < 2)).mp
        hsq
    exact (L.mkContinuous 2 hbound).continuous
  continuous_invFun := by
    let R : ell2Space →ₗ[ℝ] (ell2Space × ℝ) :=
      { toFun := fun y ↦ (⟨fun n ↦ y (n + 1), by
          apply memℓp_gen
          exact (summable_nat_add_iff 1).mpr
            (y.memℓp.summable (by norm_num : 0 < (2 : ENNReal).toReal))⟩, y 0)
        map_add' := fun x y ↦ Prod.ext
          (by ext n; change (x + y) (n + 1) = x (n + 1) + y (n + 1); rfl) rfl
        map_smul' := fun c y ↦ Prod.ext
          (by ext n; change (c • y) (n + 1) = c • y (n + 1); rfl) rfl }
    have hbound : ∀ y : ell2Space, ‖R y‖ ≤ 1 * ‖y‖ := fun y ↦ by
      rw [one_mul, Prod.norm_def, max_le_iff]
      refine ⟨?_, lp.norm_apply_le_norm (by norm_num) y 0⟩
      have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      have htoReal : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
      have hsq : ‖(R y).1‖ ^ (2 : ℝ) ≤ ‖y‖ ^ (2 : ℝ) := by
        rw [← htoReal, lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2,
          (y.memℓp.summable h2).tsum_eq_zero_add, htoReal]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
      exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) (by norm_num : (0 : ℝ) < 2)).mp
        hsq
    exact (R.mkContinuous 1 hbound).continuous

/-- Evaluating `TopologicalSpace.ell2SpaceProdRealHomeomorph` at coordinate $0$ yields the
scalar factor. -/
@[simp, grind =]
lemma ell2SpaceProdRealHomeomorph_apply_zero (p : ell2Space × ℝ) :
    ell2SpaceProdRealHomeomorph p 0 = p.2 := rfl

/-- Evaluating `TopologicalSpace.ell2SpaceProdRealHomeomorph` at coordinate $n + 1$ yields the
$n$-th coordinate of the sequence factor. -/
@[simp, grind =]
lemma ell2SpaceProdRealHomeomorph_apply_succ (p : ell2Space × ℝ) (n : ℕ) :
    ell2SpaceProdRealHomeomorph p (n + 1) = p.1 n := rfl

/-- The sequence component of the inverse of `TopologicalSpace.ell2SpaceProdRealHomeomorph` drops
coordinate $0$. -/
@[simp, grind =]
lemma ell2SpaceProdRealHomeomorph_symm_fst_apply (y : ell2Space) (n : ℕ) :
    (ell2SpaceProdRealHomeomorph.symm y).1 n = y (n + 1) := rfl

/-- The scalar component of the inverse of `TopologicalSpace.ell2SpaceProdRealHomeomorph` is
coordinate $0$. -/
@[simp, grind =]
lemma ell2SpaceProdRealHomeomorph_symm_snd (y : ell2Space) :
    (ell2SpaceProdRealHomeomorph.symm y).2 = y 0 := rfl

end Ell2StabilityHomeomorphs

section HilbertSpaceWitnesses

private lemma exists_lipschitz_openCover_radius {X : Type*} [MetricSpace X]
    (𝒰 : Set (Set X)) (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cover : ⋃₀ 𝒰 = Set.univ) :
    ∃ β : X → ℝ, LipschitzWith (1 / 2) β ∧ (∀ x, 0 < β x) ∧ (∀ x, β x ≤ 1 / 2) ∧
      (∀ x, ∃ U ∈ 𝒰, Metric.ball x (β x) ⊆ U) := by
  classical
  let ψ : Set X → X → ℝ := fun U x ↦ if U = Set.univ then 1 else min (Metric.infDist x Uᶜ) 1
  have hψ_le_one : ∀ U x, ψ U x ≤ 1 := fun U x ↦ by
    dsimp only [ψ]; split_ifs; exacts [le_rfl, min_le_right _ _]
  have hψ_lip : ∀ U x y, ψ U x ≤ ψ U y + dist x y := fun U x y ↦ by
    dsimp only [ψ]
    split_ifs
    · linarith [dist_nonneg (x := x) (y := y)]
    · rw [min_le_iff]
      by_cases h : Metric.infDist y Uᶜ ≤ 1
      · left; rw [min_eq_left h]
        exact (Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := Uᶜ)).trans
          (by linarith [dist_comm x y])
      · right; rw [min_eq_right (le_of_not_ge h)]; linarith [dist_nonneg (x := x) (y := y)]
  let S : X → ℝ := fun x ↦ sSup ((fun U ↦ ψ U x) '' 𝒰)
  have hS_bdd : ∀ x, BddAbove ((fun U ↦ ψ U x) '' 𝒰) := fun x ↦
    ⟨1, by rintro _ ⟨U, -, rfl⟩; exact hψ_le_one U x⟩
  have hS_ne : ∀ x, ((fun U ↦ ψ U x) '' 𝒰).Nonempty := fun x ↦
    let ⟨U, hU, _⟩ := mem_sUnion.mp (h𝒰_cover.symm ▸ mem_univ x); ⟨ψ U x, U, hU, rfl⟩
  have hS_pos : ∀ x, 0 < S x := fun x ↦ by
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp (h𝒰_cover.symm ▸ mem_univ x)
    refine lt_of_lt_of_le ?_ (le_csSup (hS_bdd x) ⟨U, hU, rfl⟩)
    dsimp only [ψ]
    split_ifs with hUniv
    · norm_num
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (h𝒰_open U hU) x hxU
      have hne : Uᶜ.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
        exact hUniv hempty
      have hinf : ε ≤ Metric.infDist x Uᶜ :=
        (Metric.le_infDist hne).mpr fun y hy ↦ not_lt.mp fun hlt ↦
          hy (hball (by simpa only [Metric.mem_ball, dist_comm] using hlt))
      exact lt_min (hε.trans_le hinf) zero_lt_one
  have hS_lip : ∀ x y, S x ≤ S y + dist x y := fun x y ↦
    csSup_le (hS_ne x) (by
      rintro _ ⟨U, hU, rfl⟩
      exact (hψ_lip U x y).trans (add_le_add_left (le_csSup (hS_bdd y) ⟨U, hU, rfl⟩) _))
  refine ⟨fun x ↦ S x / 2, ?_, fun x ↦ half_pos (hS_pos x),
    fun x ↦ by linarith [csSup_le (hS_ne x) (by rintro _ ⟨U, -, rfl⟩; exact hψ_le_one U x)], ?_⟩
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq, abs_le]
    have hxy : S x - S y ≤ dist x y := sub_le_iff_le_add'.mpr (hS_lip x y)
    have hyx : S y - S x ≤ dist x y := by rw [dist_comm]; exact sub_le_iff_le_add'.mpr (hS_lip y x)
    push_cast
    exact ⟨by linarith, by linarith⟩
  · intro x
    obtain ⟨_, ⟨U, hU, rfl⟩, hU_lt⟩ :=
      (lt_csSup_iff (hS_bdd x) (hS_ne x)).mp (half_lt_self (hS_pos x))
    refine ⟨U, hU, fun y hy ↦ ?_⟩
    dsimp only [ψ] at hU_lt
    split_ifs at hU_lt with hUniv
    · rw [hUniv]; exact mem_univ y
    · by_contra hyU
      have hle : Metric.infDist x Uᶜ ≤ dist x y := Metric.infDist_le_dist_of_mem hyU
      have hy' : dist x y < S x / 2 := by simpa only [Metric.mem_ball, dist_comm] using hy
      exact not_lt_of_ge hle (hy'.trans (hU_lt.trans_le (min_le_left _ _)))

private lemma not_both_mem_ball_of_sep {X : Type*} [PseudoMetricSpace X] {β : X → ℝ}
    (hβ_lip : LipschitzWith (1 / 2) β) (hβ_pos : ∀ x, 0 < β x) {x u v w : X}
    (huv : dist u v < (3 / 4) * β u) (hv : v ∈ Metric.ball x (β x / 8))
    (hw : w ∈ Metric.ball x (β x / 8)) (hsep : β u / 2 ≤ dist v w) : False := by
  rw [Metric.mem_ball] at hv hw
  have hvw : dist v w < β x / 4 :=
    (dist_triangle v x w).trans_lt (by rw [dist_comm x w]; linarith)
  have hux : dist u x < (3 / 4) * β u + β x / 8 :=
    (dist_triangle u v x).trans_lt (add_lt_add huv hv)
  have hlip : β x - β u ≤ (1 / 2) * dist u x := by
    have := lipschitzWith_iff_dist_le_mul.mp hβ_lip x u
    rw [Real.dist_eq, dist_comm] at this
    push_cast at this
    exact (le_abs_self _).trans this
  linarith [hβ_pos x]

private lemma continuous_lp_eval {ι : Type*} (i : ι) :
    Continuous (fun x : lp (fun _ : ι ↦ ℝ) 2 ↦ x i) :=
  (lp.lipschitzWith_one_eval 2 i).continuous

private def strictMonoAbove (M : ℕ → ℕ) : ℕ → ℕ
  | 0 => M 0
  | n + 1 => max (M (n + 1)) (strictMonoAbove M n + 1)

private lemma le_strictMonoAbove (M : ℕ → ℕ) (n : ℕ) : M n ≤ strictMonoAbove M n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

private lemma strictMono_strictMonoAbove (M : ℕ → ℕ) : StrictMono (strictMonoAbove M) :=
  strictMono_nat_of_lt_succ fun _ ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)

private noncomputable def ell2Trunc (N : ℕ) (x : ell2Space) : ell2Space :=
  ∑ k ∈ Finset.range N, lp.single 2 k (x k)

private lemma ell2Trunc_apply_lt {N k : ℕ} (hk : k < N) (x : ell2Space) :
    ell2Trunc N x k = x k := by
  dsimp only [ell2Trunc]
  rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single k]
  · simp [Pi.single_eq_same]
  · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
  · intro hk'; exact (hk' (Finset.mem_range.mpr hk)).elim

private lemma ell2Trunc_apply_ge {N k : ℕ} (hk : N ≤ k) (x : ell2Space) :
    ell2Trunc N x k = 0 := by
  dsimp only [ell2Trunc]
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hne : k ≠ j := by have := Finset.mem_range.mp hj; omega
  simp [Pi.single_eq_of_ne hne]

private lemma ell2Trunc_mem_finiteSupportL2 (N : ℕ) (x : ell2Space) :
    ell2Trunc N x ∈ TauCeti.finiteSupportL2 ℝ :=
  (TauCeti.finiteSupportL2 ℝ).sum_mem fun k _ ↦ single_mem_finiteSupportL2 k (x k)

private lemma continuous_ell2Trunc (N : ℕ) : Continuous (ell2Trunc N) := by
  change Continuous (fun x : ell2Space ↦
    ∑ k ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (x k))
  refine continuous_finsetSum (Finset.range N) fun k _ ↦ ?_
  exact (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 k).continuous.comp (continuous_lp_eval k)

private lemma ell2Trunc_sub (N : ℕ) (x y : ell2Space) :
    ell2Trunc N (x - y) = ell2Trunc N x - ell2Trunc N y := by
  ext k
  by_cases hk : k < N
  · simp [ell2Trunc_apply_lt hk]
  · simp [ell2Trunc_apply_ge (not_lt.mp hk)]

private lemma norm_ell2Trunc_le (N : ℕ) (x : ell2Space) : ‖ell2Trunc N x‖ ≤ ‖x‖ := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have htoReal : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
  have hsq : ‖ell2Trunc N x‖ ^ (2 : ℝ) ≤ ‖x‖ ^ (2 : ℝ) := by
    rw [← htoReal, lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2, htoReal]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) ((ell2Trunc N x).memℓp.summable h2)
        (x.memℓp.summable h2)
    by_cases hk : k < N
    · rw [ell2Trunc_apply_lt hk]
    · rw [ell2Trunc_apply_ge (not_lt.mp hk), norm_zero, Real.zero_rpow (by norm_num)]
      exact Real.rpow_nonneg (norm_nonneg _) _
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) (by norm_num : (0 : ℝ) < 2)).mp hsq

private lemma tendsto_norm_sub_ell2Trunc (x : ell2Space) :
    Filter.Tendsto (fun N : ℕ ↦ ‖x - ell2Trunc N x‖) Filter.atTop (𝓝 0) := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have htoReal : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
  let a : ℕ → ℝ := fun k ↦ ‖x k‖ ^ (2 : ℝ)
  have ha : Summable a := x.memℓp.summable h2
  have hsq : ∀ N : ℕ,
      ‖x - ell2Trunc N x‖ ^ (2 : ℝ) = (∑' k, a k) - ∑ k ∈ Finset.range N, a k := fun N ↦ by
    rw [← htoReal, lp.norm_rpow_eq_tsum h2, htoReal]
    have hsplit : ∀ k : ℕ,
        a k = (if k ∈ Finset.range N then a k else 0) + ‖(x - ell2Trunc N x) k‖ ^ (2 : ℝ) := by
      intro k
      by_cases hk : k < N
      · rw [ite_eq_left (Finset.mem_range.mpr hk), FunLike.coe_sub, Pi.sub_apply,
          ell2Trunc_apply_lt hk, sub_self, norm_zero, Real.zero_rpow (by norm_num), add_zero]
      · rw [ite_eq_right (by simpa [Finset.mem_range] using hk), zero_add, FunLike.coe_sub,
          Pi.sub_apply, ell2Trunc_apply_ge (not_lt.mp hk), sub_zero]
    have hfin : Summable (fun k : ℕ ↦ if k ∈ Finset.range N then a k else 0) :=
      summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ ite_eq_right hk
    have hrem : Summable (fun k : ℕ ↦ ‖(x - ell2Trunc N x) k‖ ^ (2 : ℝ)) :=
      (x - ell2Trunc N x).memℓp.summable h2
    have hsum_ite : (∑' k : ℕ, if k ∈ Finset.range N then a k else 0) =
        ∑ k ∈ Finset.range N, a k := by
      rw [tsum_eq_sum (s := Finset.range N) fun k hk ↦ ite_eq_right hk]
      exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left hk
    have htsum : (∑' k, a k) =
        (∑ k ∈ Finset.range N, a k) + ∑' k, ‖(x - ell2Trunc N x) k‖ ^ (2 : ℝ) := by
      rw [← hsum_ite, ← hfin.tsum_add hrem]
      exact tsum_congr hsplit
    linarith
  have htend_sq :
      Filter.Tendsto (fun N : ℕ ↦ ‖x - ell2Trunc N x‖ ^ (2 : ℝ)) Filter.atTop (𝓝 0) := by
    simp_rw [hsq]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' k, a k)).sub ha.hasSum.tendsto_sum_nat
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp htend_sq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun N ↦ by
    dsimp only [Function.comp_apply]
    rw [Real.rpow_two, Real.sqrt_sq (norm_nonneg _)]

private lemma exists_ell2Trunc_uniform_lt {K : Set ell2Space} (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x ∈ K, ‖x - ell2Trunc N x‖ < ε := by
  obtain ⟨s, -, hs_fin, hs_cover⟩ := hK.elim_finite_subcover_image
    (fun y _ ↦ Metric.isOpen_ball (x := y) (ε := ε / 3))
    (fun y hy ↦ mem_biUnion hy (Metric.mem_ball_self (by positivity)))
  let t : Finset ell2Space := hs_fin.toFinset
  have hex : ∀ y : t, ∃ N_y : ℕ, ∀ N ≥ N_y, ‖y.val - ell2Trunc N y.val‖ < ε / 3 := fun y ↦
    (Metric.tendsto_atTop.mp (tendsto_norm_sub_ell2Trunc y.val) (ε / 3) (by positivity)).imp
      fun N_y hN N hle ↦ by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN N hle
  choose N_y hN_y using hex
  refine ⟨t.attach.sup N_y, fun N hN x hxK ↦ ?_⟩
  obtain ⟨y, hys, hxy⟩ := mem_iUnion₂.mp (hs_cover hxK)
  have hyt : y ∈ t := hs_fin.mem_toFinset.mpr hys
  have hxy' : ‖x - y‖ < ε / 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hxy
  have hNy : ‖y - ell2Trunc N y‖ < ε / 3 :=
    hN_y ⟨y, hyt⟩ N ((Finset.le_sup (f := N_y) (Finset.mem_attach t ⟨y, hyt⟩)).trans hN)
  have htr : ‖ell2Trunc N (y - x)‖ < ε / 3 :=
    (norm_ell2Trunc_le N (y - x)).trans_lt (by simpa [norm_sub_rev] using hxy')
  have hdecomp : x - ell2Trunc N x = (x - y) + (y - ell2Trunc N y) + ell2Trunc N (y - x) := by
    rw [ell2Trunc_sub]; abel
  rw [hdecomp]
  linarith [norm_add_le ((x - y) + (y - ell2Trunc N y)) (ell2Trunc N (y - x)),
    norm_add_le (x - y) (y - ell2Trunc N y)]

private lemma ell2_perturb_dist_lt {N : ℕ} {x : ell2Space} {c : ℝ} (hc : 0 < c)
    (htrunc : ‖x - ell2Trunc N x‖ < c / 4) :
    ‖x - (ell2Trunc N x + (c / 2) • lp.single 2 N (1 : ℝ))‖ < (3 / 4) * c := by
  rw [sub_add_eq_sub_sub]
  have h2 : ‖(c / 2) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 N (1 : ℝ)‖ = c / 2 := by
    rw [norm_smul, lp.norm_single (by norm_num : (0 : ENNReal) < 2), Real.norm_eq_abs,
      abs_of_pos (half_pos hc), norm_one, mul_one]
  linarith [norm_sub_le (x - ell2Trunc N x) ((c / 2) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 N (1 : ℝ))]

private lemma ell2_perturb_sep {N₁ N₂ : ℕ} (hN : N₁ < N₂) (x y : ell2Space) {c₁ c₂ : ℝ}
    (hc₂ : 0 < c₂) :
    c₂ ≤ ‖(ell2Trunc N₂ y + c₂ • lp.single 2 N₂ (1 : ℝ)) -
      (ell2Trunc N₁ x + c₁ • lp.single 2 N₁ (1 : ℝ))‖ := by
  let v : ell2Space :=
    (ell2Trunc N₂ y + c₂ • lp.single 2 N₂ (1 : ℝ)) -
      (ell2Trunc N₁ x + c₁ • lp.single 2 N₁ (1 : ℝ))
  have h1 : ‖v N₂‖ ≤ ‖v‖ := lp.norm_apply_le_norm (by norm_num) v N₂
  have h2 : v N₂ = c₂ := by
    dsimp only [v]
    rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_add, Pi.add_apply, FunLike.coe_add, Pi.add_apply,
      ell2Trunc_apply_ge le_rfl, ell2Trunc_apply_ge hN.le, zero_add, zero_add,
      FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply, lp.single_apply,
      lp.single_apply, Pi.single_eq_same, Pi.single_eq_of_ne hN.ne', smul_eq_mul, smul_eq_mul,
      mul_one, mul_zero, sub_zero]
  rwa [h2, Real.norm_eq_abs, abs_of_pos hc₂] at h1

private lemma hasTorunczykDiscreteCellsProperty_subspace_ell2Space
    (S : Submodule ℝ ell2Space) (hS : TauCeti.finiteSupportL2 ℝ ≤ S) :
    HasTorunczykDiscreteCellsProperty ↥S := by
  intro 𝒰 h𝒰_open h𝒰_cover f hf
  obtain ⟨β, hβ_lip, hβ_pos, -, hβ_ball⟩ :=
    exists_lipschitz_openCover_radius 𝒰 h𝒰_open h𝒰_cover
  have hM : ∀ n : ℕ, ∃ M : ℕ, ∀ N ≥ M, ∀ z : HilbertCube,
      ‖(f n z : ell2Space) - ell2Trunc N (f n z)‖ < β (f n z) / 4 := fun n ↦ by
    obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMinOn ⟨hilbertCubeZero, mem_univ _⟩
      (hβ_lip.continuous.comp (hf n)).continuousOn
    obtain ⟨M, hM⟩ := exists_ell2Trunc_uniform_lt
      (isCompact_range (continuous_subtypeVal.comp (hf n)))
      (ε := β (f n z₀) / 4) (by linarith [hβ_pos (f n z₀)])
    refine ⟨M, fun N hN z ↦ (hM N hN _ ⟨z, rfl⟩).trans_le ?_⟩
    have hle : β (f n z₀) ≤ β (f n z) := hz₀ (mem_univ z)
    linarith
  choose M hM using hM
  let N : ℕ → ℕ := strictMonoAbove M
  let g : ℕ → HilbertCube → ↥S := fun n z ↦
    ⟨ell2Trunc (N n) (f n z) + (β (f n z) / 2) • lp.single 2 (N n) (1 : ℝ),
      S.add_mem (hS (ell2Trunc_mem_finiteSupportL2 (N n) (f n z)))
        (S.smul_mem _ (hS (single_mem_finiteSupportL2 (N n) 1)))⟩
  have hdist_fg : ∀ n z, dist (f n z) (g n z) < (3 / 4) * β (f n z) := fun n z ↦ by
    rw [Subtype.dist_eq, dist_eq_norm]
    exact ell2_perturb_dist_lt (hβ_pos (f n z)) (hM n (N n) (le_strictMonoAbove M n) z)
  refine ⟨g, fun n ↦ Continuous.subtype_mk
      (((continuous_ell2Trunc (N n)).comp (continuous_subtypeVal.comp (hf n))).add
        (((hβ_lip.continuous.comp (hf n)).div_const 2).smul continuous_const)) _,
    fun n z ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨U, hU, hball⟩ := hβ_ball (f n z)
    refine ⟨U, hU, hball (Metric.mem_ball_self (hβ_pos _)), hball ?_⟩
    rw [Metric.mem_ball, dist_comm]
    exact (hdist_fg n z).trans (by linarith [hβ_pos (f n z)])
  · refine ⟨Metric.ball x (β x / 8), Metric.isOpen_ball,
      Metric.mem_ball_self (by linarith [hβ_pos x]), fun m hm n hn ↦ ?_⟩
    by_contra hmn
    have hcontra : ∀ {i j : ℕ}, i < j →
        (Metric.ball x (β x / 8) ∩ Set.range (g i)).Nonempty →
        (Metric.ball x (β x / 8) ∩ Set.range (g j)).Nonempty → False := by
      intro i j hij hi hj
      obtain ⟨_, hbi, w, rfl⟩ := hi
      obtain ⟨_, hbj, z, rfl⟩ := hj
      refine not_both_mem_ball_of_sep hβ_lip hβ_pos (hdist_fg j z) hbj hbi ?_
      rw [Subtype.dist_eq, dist_eq_norm]
      exact ell2_perturb_sep (strictMono_strictMonoAbove M hij) _ _ (half_pos (hβ_pos (f j z)))
    exact (lt_or_gt_of_ne hmn).elim (fun hlt ↦ hcontra hlt hm hn) (fun hgt ↦ hcontra hgt hn hm)

/-- The real Hilbert sequence space `TopologicalSpace.ell2Space` ($\ell_2$) satisfies
`TopologicalSpace.HasTorunczykDiscreteCellsProperty`. -/
theorem hasTorunczykDiscreteCellsProperty_ell2Space :
    HasTorunczykDiscreteCellsProperty ell2Space := by
  let e : ↥(⊤ : Submodule ℝ ell2Space) ≃ₜ ell2Space :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, trivial⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtypeVal
      continuous_invFun := continuous_id.subtype_mk _ }
  exact (hasTorunczykDiscreteCellsProperty_subspace_ell2Space ⊤ le_top).of_homeomorph e

/-- The finitely supported subspace `TauCeti.finiteSupportL2 ℝ` ($\ell_2^f$) satisfies
`TopologicalSpace.HasTorunczykDiscreteCellsProperty`. -/
theorem hasTorunczykDiscreteCellsProperty_finiteSupportL2 :
    HasTorunczykDiscreteCellsProperty ↥(TauCeti.finiteSupportL2 ℝ) :=
  hasTorunczykDiscreteCellsProperty_subspace_ell2Space (TauCeti.finiteSupportL2 ℝ) le_rfl

/-- Every space homeomorphic to `TopologicalSpace.ell2Space` via $e : X \simeq_t \ell_2$ satisfies
`TopologicalSpace.HasTorunczykDiscreteCellsProperty`. -/
theorem hasTorunczykDiscreteCellsProperty_of_homeomorph_ell2Space {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ ell2Space) : HasTorunczykDiscreteCellsProperty X :=
  hasTorunczykDiscreteCellsProperty_ell2Space.of_homeomorph e.symm

/-- Every space admitting a homeomorphism $X \simeq_t \ell_2$ satisfies
`TopologicalSpace.HasTorunczykDiscreteCellsProperty`. -/
theorem hasTorunczykDiscreteCellsProperty_of_nonempty_homeomorph_ell2Space {X : Type*}
    [TopologicalSpace X] (h : Nonempty (X ≃ₜ ell2Space)) : HasTorunczykDiscreteCellsProperty X :=
  let ⟨e⟩ := h
  hasTorunczykDiscreteCellsProperty_of_homeomorph_ell2Space e

/-- The product space `ell2Space × ℝ` satisfies
`TopologicalSpace.HasTorunczykDiscreteCellsProperty`. -/
theorem hasTorunczykDiscreteCellsProperty_ell2Space_prod_real :
    HasTorunczykDiscreteCellsProperty (ell2Space × ℝ) :=
  hasTorunczykDiscreteCellsProperty_of_homeomorph_ell2Space ell2SpaceProdRealHomeomorph

/-- The non-separable real Hilbert space $\ell^2(\mathbb{R})$ satisfies
`TopologicalSpace.HasTorunczykDiscreteCellsProperty`. -/
theorem hasTorunczykDiscreteCellsProperty_lp_real :
    HasTorunczykDiscreteCellsProperty (lp (fun _ : ℝ ↦ ℝ) 2) := by
  intro 𝒰 h𝒰_open h𝒰_cover f hf
  obtain ⟨β, hβ_lip, hβ_pos, -, hβ_ball⟩ :=
    exists_lipschitz_openCover_radius 𝒰 h𝒰_open h𝒰_cover
  have hdense : ∀ n : ℕ, ∃ D : Set (lp (fun _ : ℝ ↦ ℝ) 2),
      D.Countable ∧ Set.range (f n) ⊆ closure D := fun n ↦ by
    have : CompactSpace ↥(Set.range (f n)) := isCompact_iff_compactSpace.mp (isCompact_range (hf n))
    obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense ↥(Set.range (f n))
    refine ⟨Subtype.val '' s, hs_cnt.image _, fun x hx ↦ ?_⟩
    exact image_closure_subset_closure_image continuous_subtypeVal ⟨⟨x, hx⟩, hs_dense ⟨x, hx⟩, rfl⟩
  choose D hD_cnt hD_sub using hdense
  let bad : Set ℝ := ⋃ n : ℕ, ⋃ x ∈ D n, Function.support (x : ℝ → ℝ)
  have hbad_cnt : bad.Countable :=
    Set.countable_iUnion fun n ↦ (hD_cnt n).biUnion fun x _ ↦
      lp.countable_dsupport (by norm_num : (2 : ENNReal) ≠ ⊤) x
  have hcompl_inf : badᶜ.Infinite := fun hfin ↦ by
    have huniv : (Set.univ : Set ℝ).Countable := by
      rw [← Set.union_compl_self bad]; exact hbad_cnt.union hfin.countable
    exact not_countable_iff.mpr inferInstance (Set.countable_univ_iff.mp huniv)
  let emb : ℕ ↪ ↥(badᶜ) := hcompl_inf.natEmbedding
  let k : ℕ → ℝ := fun n ↦ (emb n).val
  have hk_inj : Function.Injective k := Subtype.val_injective.comp emb.injective
  have hk_zero : ∀ m n : ℕ, ∀ z : HilbertCube, (f m z) (k n) = 0 := fun m n z ↦ by
    have hclosed : IsClosed {x : lp (fun _ : ℝ ↦ ℝ) 2 | x (k n) = 0} :=
      isClosed_singleton.preimage (continuous_lp_eval (k n))
    have hD_zero : D m ⊆ {x : lp (fun _ : ℝ ↦ ℝ) 2 | x (k n) = 0} := fun x hx ↦ by
      by_contra hne
      exact (emb n).property (mem_iUnion.mpr ⟨m, mem_iUnion₂.mpr ⟨x, hx, hne⟩⟩)
    exact (closure_minimal hD_zero hclosed) (hD_sub m ⟨z, rfl⟩)
  let g : ℕ → HilbertCube → lp (fun _ : ℝ ↦ ℝ) 2 := fun n z ↦
    f n z + (β (f n z) / 2) • lp.single 2 (k n) (1 : ℝ)
  have hdist_fg : ∀ n z, dist (f n z) (g n z) = β (f n z) / 2 := fun n z ↦ by
    rw [dist_eq_norm, show f n z - g n z = -((β (f n z) / 2) • lp.single 2 (k n) (1 : ℝ)) by
      dsimp only [g]; abel]
    rw [norm_neg, norm_smul, lp.norm_single (by norm_num : (0 : ENNReal) < 2), Real.norm_eq_abs,
      abs_of_pos (half_pos (hβ_pos _)), norm_one, mul_one]
  refine ⟨g, fun n ↦ (hf n).add (((hβ_lip.continuous.comp (hf n)).div_const 2).smul
      continuous_const), fun n z ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨U, hU, hball⟩ := hβ_ball (f n z)
    refine ⟨U, hU, hball (Metric.mem_ball_self (hβ_pos _)), hball ?_⟩
    rw [Metric.mem_ball, dist_comm, hdist_fg]
    exact half_lt_self (hβ_pos _)
  · refine ⟨Metric.ball x (β x / 8), Metric.isOpen_ball,
      Metric.mem_ball_self (by linarith [hβ_pos x]), fun m hm n hn ↦ ?_⟩
    by_contra hmn
    obtain ⟨_, hbm, w, rfl⟩ := hm
    obtain ⟨_, hbn, z, rfl⟩ := hn
    refine not_both_mem_ball_of_sep hβ_lip hβ_pos
      (by rw [hdist_fg]; linarith [hβ_pos (f n z)]) hbn hbm ?_
    have hcoord_n : g n z (k n) = β (f n z) / 2 := by
      dsimp only [g]
      rw [FunLike.coe_add, Pi.add_apply, hk_zero, zero_add, FunLike.coe_smul, Pi.smul_apply,
        lp.single_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    have hcoord_m : g m w (k n) = 0 := by
      dsimp only [g]
      rw [FunLike.coe_add, Pi.add_apply, hk_zero, zero_add, FunLike.coe_smul, Pi.smul_apply,
        lp.single_apply, Pi.single_eq_of_ne (fun heq ↦ hmn (hk_inj heq.symm)),
        smul_eq_mul, mul_zero]
    have hle : |g n z (k n) - g m w (k n)| ≤ dist (g n z) (g m w) := by
      rw [dist_eq_norm]
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) (g n z - g m w) (k n)
    rwa [hcoord_n, hcoord_m, sub_zero, abs_of_pos (half_pos (hβ_pos _))] at hle

/-- The real Hilbert space $\ell^2(\mathbb{R})$ is not separable, witnessed by the uncountable
family of unit basis vectors `lp.single 2 r 1` at pairwise distance $\ge 1$. -/
theorem not_separableSpace_lp_real : ¬ SeparableSpace (lp (fun _ : ℝ ↦ ℝ) 2) :=
  lp.not_separableSpace_of_not_countable (not_countable_iff.mpr inferInstance)

end HilbertSpaceWitnesses

section LocallyCompactObstruction

/-- Locally-compact obstruction: no nonempty $T_1$ weakly locally compact space satisfies
`TopologicalSpace.HasTorunczykDiscreteCellsProperty`. -/
theorem not_hasTorunczykDiscreteCellsProperty_of_weaklyLocallyCompactSpace {X : Type*}
    [TopologicalSpace X] [T1Space X] [WeaklyLocallyCompactSpace X] [Nonempty X] :
    ¬ HasTorunczykDiscreteCellsProperty X := by
  intro hX
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds x₀
  obtain ⟨W, hWK, hW_open, hxW⟩ := mem_nhds_iff.mp hK_nhds
  let 𝒰 : Set (Set X) := {W, ({x₀} : Set X)ᶜ}
  have h𝒰_open : ∀ U ∈ 𝒰, IsOpen U := by
    rintro U (rfl | rfl)
    · exact hW_open
    · exact isClosed_singleton.isOpen_compl
  have h𝒰_cover : ⋃₀ 𝒰 = Set.univ := by
    ext x
    simp only [𝒰, mem_sUnion, mem_insert_iff, mem_singleton_iff, mem_univ, iff_true]
    by_cases hx : x = x₀
    · exact ⟨W, Or.inl rfl, hx ▸ hxW⟩
    · exact ⟨({x₀} : Set X)ᶜ, Or.inr rfl, hx⟩
  obtain ⟨g, -, hg_close, hg_disc⟩ :=
    hX 𝒰 h𝒰_open h𝒰_cover (fun _ _ ↦ x₀) fun _ ↦ continuous_const
  refine not_isDiscreteFamily_nat_nonempty_of_isCompact (A := fun n ↦ Set.range (g n)) hK_comp
    (fun n ↦ ⟨g n hilbertCubeZero, hilbertCubeZero, rfl⟩) (fun n y hy ↦ ?_) hg_disc
  obtain ⟨z, rfl⟩ := hy
  obtain ⟨U, hU, hxU, hgzU⟩ := hg_close n z
  rcases hU with rfl | rfl
  · exact hWK hgzU
  · exact (hxU rfl).elim

/-- The real line $\mathbb{R}$ does not satisfy
`TopologicalSpace.HasTorunczykDiscreteCellsProperty`. -/
theorem not_hasTorunczykDiscreteCellsProperty_real :
    ¬ HasTorunczykDiscreteCellsProperty ℝ :=
  not_hasTorunczykDiscreteCellsProperty_of_weaklyLocallyCompactSpace

/-- The Hilbert cube `TopologicalSpace.HilbertCube` does not satisfy
`TopologicalSpace.HasTorunczykDiscreteCellsProperty`. -/
theorem not_hasTorunczykDiscreteCellsProperty_hilbertCube :
    ¬ HasTorunczykDiscreteCellsProperty HilbertCube := by
  have : Nonempty HilbertCube := ⟨hilbertCubeZero⟩
  exact not_hasTorunczykDiscreteCellsProperty_of_weaklyLocallyCompactSpace

/-- No nonempty $T_1$ weakly locally compact space is homeomorphic to
`TopologicalSpace.ell2Space`. -/
theorem not_nonempty_homeomorph_ell2Space_of_weaklyLocallyCompactSpace {X : Type*}
    [TopologicalSpace X] [T1Space X] [WeaklyLocallyCompactSpace X] [Nonempty X] :
    ¬ Nonempty (X ≃ₜ ell2Space) := fun h ↦
  not_hasTorunczykDiscreteCellsProperty_of_weaklyLocallyCompactSpace
    (hasTorunczykDiscreteCellsProperty_of_nonempty_homeomorph_ell2Space h)

/-- The real line $\mathbb{R}$ is not homeomorphic to `TopologicalSpace.ell2Space`. -/
theorem not_nonempty_real_homeomorph_ell2Space : ¬ Nonempty (ℝ ≃ₜ ell2Space) :=
  not_nonempty_homeomorph_ell2Space_of_weaklyLocallyCompactSpace

/-- The Hilbert cube `TopologicalSpace.HilbertCube` is not homeomorphic to
`TopologicalSpace.ell2Space`. -/
theorem not_nonempty_hilbertCube_homeomorph_ell2Space : ¬ Nonempty (HilbertCube ≃ₜ ell2Space) := by
  have : Nonempty HilbertCube := ⟨hilbertCubeZero⟩
  exact not_nonempty_homeomorph_ell2Space_of_weaklyLocallyCompactSpace

/-- Non-vacuity witness: `TopologicalSpace.ell2Space` is a nontrivial space satisfying
`TopologicalSpace.HasTorunczykDiscreteCellsProperty`. -/
theorem exists_nontrivial_hasTorunczykDiscreteCellsProperty :
    ∃ (X : Type) (tX : TopologicalSpace X),
      Nontrivial X ∧ @HasTorunczykDiscreteCellsProperty X tX :=
  ⟨ell2Space, inferInstance, nontrivial_ell2Space, hasTorunczykDiscreteCellsProperty_ell2Space⟩

/-- Non-tautology witness: $\mathbb{R}$ is a nontrivial space failing
`TopologicalSpace.HasTorunczykDiscreteCellsProperty`. -/
theorem exists_nontrivial_not_hasTorunczykDiscreteCellsProperty :
    ∃ (X : Type) (tX : TopologicalSpace X),
      Nontrivial X ∧ ¬ @HasTorunczykDiscreteCellsProperty X tX :=
  ⟨ℝ, inferInstance, inferInstance, not_hasTorunczykDiscreteCellsProperty_real⟩

end LocallyCompactObstruction

end TopologicalSpace
