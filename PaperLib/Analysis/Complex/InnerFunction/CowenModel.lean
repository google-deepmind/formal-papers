/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.WolffDenjoy
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Geometry.Manifold.Diffeomorph

import PaperLib.Analysis.CoronaCauchyBeltrami.TransitiveAut
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Covering
import TauCeti.Analysis.Complex.Conformal.EntireInjection
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Gluing.Basic

/-!
# Cowen Intertwining Models from Arbitrary Fundamental Sets

Constructs the canonical Cowen model (`HasCowenModelFor`) of doubly parabolic, hyperbolic, or
simply parabolic type on any fundamental set `V` for a holomorphic self-map `g` of
`Metric.ball (0 : ℂ) 1` with boundary Denjoy–Wolff point `p ∈ sphere 0 1`:

1. **Direct-limit Riemann surface `CowenLimit`**: glues copies `ℕ × ↥V` along the injective
   holomorphic transition maps `g^[m - n] : V → V`, yielding a noncompact Hausdorff
   second-countable simply connected complex $1$-manifold with a fixed-point-free biholomorphic
   shift automorphism `cowenShift`.
2. **Uniformization and normal-form conjugation**: applies
   `Complex.noncompact_uniformization_complex_or_upperHalfPlane` together with entire affine
   classification (`Differentiable.exists_eq_mul_add_of_injective`) and $\mathrm{PSL}_2(\mathbb{R})$
   automorphism conjugation (`Complex.exists_psl2R_smul_eq_of_biholomorph_upperHalfPlane`,
   `Complex.exists_conj_diagonal_of_hyperbolic`, `Complex.exists_conj_upperTriangular_of_parabolic`)
   to normalize `cowenShift` to `w ↦ w + 1` on `ℂ`, `w ↦ l * w` (`1 < l`) on `ℍ`, or
   `w ↦ w + s` (`s = ±1`) on `ℍ`, producing `Complex.hasCowenModelFor_of_isFundamentalSet`.

## Main declarations

* `Complex.exists_conj_normalForm_of_biholomorph_uhp`
* `Complex.hasCowenModelFor_of_isFundamentalSet`
-/

public section

open Filter Function Metric Set Topology TopologicalSpace
open scoped ComplexConjugate ContDiff Manifold MatrixGroups UpperHalfPlane

namespace Complex

private lemma cowen_iterate_injOn {g : ℂ → ℂ} {V : Set ℂ} (hmaps : MapsTo g V V)
    (hinj : InjOn g V) : ∀ n : ℕ, InjOn (g^[n]) V
  | 0 => injOn_id V
  | n + 1 => fun _ hx₁ _ hx₂ heq ↦ by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
      exact cowen_iterate_injOn hmaps hinj n hx₁ hx₂
        (hinj (hmaps.iterate n hx₁) (hmaps.iterate n hx₂) heq)

private lemma cowen_iterate_diffOn {g : ℂ → ℂ} {V : Set ℂ} (hg : DifferentiableOn ℂ g V)
    (hmaps : MapsTo g V V) : ∀ n : ℕ, DifferentiableOn ℂ (g^[n]) V
  | 0 => differentiableOn_id
  | n + 1 => by
      rw [Function.iterate_succ']
      exact hg.comp (cowen_iterate_diffOn hg hmaps n) (hmaps.iterate n)

private lemma cowen_iterate_semiconjOn {g T ψ : ℂ → ℂ} {U : Set ℂ} (hmaps : MapsTo g U U)
    (hs : ∀ z ∈ U, ψ (g z) = T (ψ z)) : ∀ n : ℕ, ∀ z ∈ U, ψ (g^[n] z) = T^[n] (ψ z)
  | 0, _, _ => rfl
  | n + 1, z, hz => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hs _ (hmaps.iterate n hz),
        cowen_iterate_semiconjOn hmaps hs n z hz]

private def cowenRel (g : ℂ → ℂ) (V : Set ℂ) : (ℕ × ↥V) → (ℕ × ↥V) → Prop
  | (n, x), (m, y) => ∃ k : ℕ, n ≤ k ∧ m ≤ k ∧ g^[k - n] x.val = g^[k - m] y.val

private lemma cowenRel_equivalence (g : ℂ → ℂ) (V : Set ℂ) : Equivalence (cowenRel g V) where
  refl p := ⟨p.1, le_rfl, le_rfl, rfl⟩
  symm := by rintro ⟨n, x⟩ ⟨m, y⟩ ⟨k, hn, hm, heq⟩; exact ⟨k, hm, hn, heq.symm⟩
  trans := by
    rintro ⟨n, x⟩ ⟨m, y⟩ ⟨l, z⟩ ⟨k₁, hn₁, hm₁, h₁⟩ ⟨k₂, hm₂, hl₂, h₂⟩
    refine ⟨max k₁ k₂, hn₁.trans (le_max_left _ _), hl₂.trans (le_max_right _ _), ?_⟩
    have e1 : max k₁ k₂ - n = (max k₁ k₂ - k₁) + (k₁ - n) := by omega
    have e2 : max k₁ k₂ - m = (max k₁ k₂ - k₁) + (k₁ - m) := by omega
    have e3 : max k₁ k₂ - m = (max k₁ k₂ - k₂) + (k₂ - m) := by omega
    have e4 : max k₁ k₂ - l = (max k₁ k₂ - k₂) + (k₂ - l) := by omega
    rw [e1, Function.iterate_add_apply, h₁, ← Function.iterate_add_apply, ← e2, e3,
      Function.iterate_add_apply, h₂, ← Function.iterate_add_apply, ← e4]

private def cowenSetoid (g : ℂ → ℂ) (V : Set ℂ) : Setoid (ℕ × ↥V) :=
  ⟨cowenRel g V, cowenRel_equivalence g V⟩

private abbrev CowenLimit (g : ℂ → ℂ) (V : Set ℂ) : Type :=
  Quotient (cowenSetoid g V)

private def cowenIncl (g : ℂ → ℂ) (V : Set ℂ) (n : ℕ) (x : ↥V) : CowenLimit g V :=
  Quotient.mk (cowenSetoid g V) (n, x)

private lemma cowenIncl_eq_of_le {g : ℂ → ℂ} {V : Set ℂ} (hmaps : MapsTo g V V)
    {n m : ℕ} (hnm : n ≤ m) (x : ↥V) :
    cowenIncl g V n x = cowenIncl g V m ⟨g^[m - n] x.val, hmaps.iterate (m - n) x.property⟩ :=
  Quotient.sound ⟨m, hnm, le_rfl, by simp⟩

private lemma cowenIncl_eq_iff_of_le {g : ℂ → ℂ} {V : Set ℂ} (hmaps : MapsTo g V V)
    (hinj : InjOn g V) {n m : ℕ} (hnm : n ≤ m) (x y : ↥V) :
    cowenIncl g V n x = cowenIncl g V m y ↔ g^[m - n] x.val = y.val := by
  constructor
  · intro heq
    obtain ⟨k, _, hmk, hk_eq⟩ := Quotient.exact heq
    have e1 : k - n = (k - m) + (m - n) := by omega
    rw [e1, Function.iterate_add_apply] at hk_eq
    exact cowen_iterate_injOn hmaps hinj (k - m) (hmaps.iterate (m - n) x.property) y.property hk_eq
  · intro heq
    rw [cowenIncl_eq_of_le hmaps hnm x]
    exact congrArg (cowenIncl g V m) (Subtype.ext heq)

private lemma cowenIncl_injective {g : ℂ → ℂ} {V : Set ℂ} (hmaps : MapsTo g V V)
    (hinj : InjOn g V) (n : ℕ) : Function.Injective (cowenIncl g V n) := by
  intro x y heq
  exact Subtype.ext (by simpa using (cowenIncl_eq_iff_of_le hmaps hinj le_rfl x y).mp heq)

private lemma isOpenEmbedding_cowenIncl {g : ℂ → ℂ} {V : Set ℂ}
    (hg : DifferentiableOn ℂ g V) (hVo : IsOpen V) (hmaps : MapsTo g V V) (hinj : InjOn g V)
    (n : ℕ) : IsOpenEmbedding (cowenIncl g V n) := by
  refine .of_continuous_injective_isOpenMap
    (continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id))
    (cowenIncl_injective hmaps hinj n) fun W hWo ↦ ?_
  rw [isOpen_coinduced, isOpen_prod_iff]
  intro m y hmy
  refine ⟨{m}, {z : ↥V | cowenIncl g V m z ∈ cowenIncl g V n '' W}, isOpen_discrete {m}, ?_,
    rfl, hmy, fun ⟨a, z⟩ ⟨ha, hz⟩ ↦ by cases ha; exact hz⟩
  by_cases hnm : n ≤ m
  · have heq : {z : ↥V | cowenIncl g V m z ∈ cowenIncl g V n '' W} =
        Subtype.val ⁻¹' ((g^[m - n]) '' (Subtype.val '' W)) := by
      ext z; constructor
      · rintro ⟨x, hxW, hxz⟩
        rw [cowenIncl_eq_iff_of_le hmaps hinj hnm x z] at hxz
        exact ⟨x.val, ⟨x, hxW, rfl⟩, hxz⟩
      · rintro ⟨u, ⟨x, hxW, rfl⟩, huz⟩
        exact ⟨x, hxW, (cowenIncl_eq_iff_of_le hmaps hinj hnm x z).mpr huz⟩
    rw [heq]
    have hW_open_C : IsOpen (Subtype.val '' W : Set ℂ) := hVo.isOpenMap_subtypeVal W hWo
    have hW_sub : (Subtype.val '' W : Set ℂ) ⊆ V := by rintro _ ⟨x, -, rfl⟩; exact x.property
    exact (TauCeti.isOpen_image_of_differentiableOn_of_injOn hW_open_C
      ((cowen_iterate_diffOn hg hmaps (m - n)).mono hW_sub)
      ((cowen_iterate_injOn hmaps hinj (m - n)).mono hW_sub)).preimage continuous_subtypeVal
  · have hmn : m ≤ n := le_of_not_ge hnm
    have heq : {z : ↥V | cowenIncl g V m z ∈ cowenIncl g V n '' W} =
        (fun z : ↥V ↦ (⟨g^[n - m] z.val, hmaps.iterate (n - m) z.property⟩ : ↥V)) ⁻¹' W := by
      ext z; constructor
      · rintro ⟨x, hxW, hxz⟩
        have hzx := (cowenIncl_eq_iff_of_le hmaps hinj hmn z x).mp hxz.symm
        rwa [mem_preimage, show (⟨g^[n - m] z.val, hmaps.iterate (n - m) z.property⟩ : ↥V) = x from
          Subtype.ext hzx]
      · intro hzW
        exact ⟨⟨g^[n - m] z.val, hmaps.iterate (n - m) z.property⟩, hzW,
          (cowenIncl_eq_of_le hmaps hmn z).symm⟩
    rw [heq]
    have hcont : Continuous (fun z : ↥V ↦ (⟨g^[n - m] z.val, hmaps.iterate (n -
        m) z.property⟩ : ↥V)) :=
      Continuous.subtype_mk ((cowen_iterate_diffOn hg hmaps (n - m)).continuousOn.comp_continuous
        continuous_subtypeVal fun z ↦ z.property) _
    exact hWo.preimage hcont

private lemma cowenLimit_t2 {g : ℂ → ℂ} {V : Set ℂ} (hg : DifferentiableOn ℂ g V)
    (hVo : IsOpen V) (hmaps : MapsTo g V V) (hinj : InjOn g V) :
    T2Space (CowenLimit g V) := by
  refine ⟨fun {p₁ p₂} hne ↦ ?_⟩
  obtain ⟨⟨n₁, x₁⟩, rfl⟩ := Quotient.exists_rep p₁
  obtain ⟨⟨n₂, x₂⟩, rfl⟩ := Quotient.exists_rep p₂
  set m : ℕ := max n₁ n₂
  let y₁ : ↥V := ⟨g^[m - n₁] x₁.val, hmaps.iterate (m - n₁) x₁.property⟩
  let y₂ : ↥V := ⟨g^[m - n₂] x₂.val, hmaps.iterate (m - n₂) x₂.property⟩
  have hp₁ : Quotient.mk (cowenSetoid g V) (n₁, x₁) = cowenIncl g V m y₁ :=
    cowenIncl_eq_of_le hmaps (le_max_left n₁ n₂) x₁
  have hp₂ : Quotient.mk (cowenSetoid g V) (n₂, x₂) = cowenIncl g V m y₂ :=
    cowenIncl_eq_of_le hmaps (le_max_right n₁ n₂) x₂
  have hy_ne : y₁ ≠ y₂ := fun heq ↦ hne (by rw [hp₁, hp₂, heq])
  obtain ⟨U₁, U₂, hU₁o, hU₂o, hy₁, hy₂, hdisj⟩ := t2_separation hy_ne
  have hm := isOpenEmbedding_cowenIncl hg hVo hmaps hinj m
  refine ⟨cowenIncl g V m '' U₁, cowenIncl g V m '' U₂, hm.isOpenMap U₁ hU₁o,
    hm.isOpenMap U₂ hU₂o, hp₁ ▸ mem_image_of_mem _ hy₁, hp₂ ▸ mem_image_of_mem _ hy₂, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  exact Set.disjoint_left.mp hdisj ha (cowenIncl_injective hmaps hinj m hab ▸ hb)

private lemma cowenLimit_secondCountable {g : ℂ → ℂ} {V : Set ℂ} (hg : DifferentiableOn ℂ g V)
    (hVo : IsOpen V) (hmaps : MapsTo g V V) (hinj : InjOn g V) :
    SecondCountableTopology (CowenLimit g V) := by
  classical
  let φ := cowenIncl g V
  have hφ : ∀ n, IsOpenEmbedding (φ n) := isOpenEmbedding_cowenIncl hg hVo hmaps hinj
  choose B hB_count _ hB_basis using fun _ : ℕ ↦ TopologicalSpace.exists_countable_basis (↥V)
  let B' : Set (Set (CowenLimit g V)) := ⋃ n : ℕ, (fun W : Set ↥V ↦ φ n '' W) '' B n
  have hB'_count : B'.Countable := Set.countable_iUnion fun n ↦ (hB_count n).image _
  have hbasis : IsTopologicalBasis B' := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨_, ⟨n, rfl⟩, W, hW, rfl⟩
      exact (hφ n).isOpenMap W ((hB_basis n).isOpen hW)
    · intro p U hpU hUo
      obtain ⟨⟨n, x⟩, rfl⟩ := Quotient.exists_rep p
      have hpre : IsOpen (φ n ⁻¹' U) := hUo.preimage (hφ n).continuous
      obtain ⟨W, hWB, hxW, hWU⟩ := (hB_basis n).exists_subset_of_mem_open hpU hpre
      refine ⟨φ n '' W, Set.mem_iUnion.mpr ⟨n, ⟨W, hWB, rfl⟩⟩, mem_image_of_mem _ hxW, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hWU hy
  exact ⟨⟨B', hB'_count, hbasis.eq_generateFrom⟩⟩

private lemma cowenLimit_simplyConnected {g : ℂ → ℂ} {V : Set ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hV : IsFundamentalSet g (ball 0 1) V) :
    IsSimplyConnectedSpace (CowenLimit g V) := by
  have hmaps := hV.isAbsorbingDomain.mapsTo
  have hinj := hV.injOn
  have hgV := hg.mono hV.isAbsorbingDomain.subset
  have hφ := isOpenEmbedding_cowenIncl hgV hV.isAbsorbingDomain.isOpen hmaps hinj
  have : SimplyConnectedSpace ↥V := hV.isSimplyConnected
  obtain ⟨v₀, hv₀⟩ := hV.isAbsorbingDomain.nonempty
  let x₀ : ↥V := ⟨v₀, hv₀⟩
  let p₀ : CowenLimit g V := cowenIncl g V 0 x₀
  have hjoin : ∀ q : CowenLimit g V, Joined p₀ q := fun q ↦ by
    obtain ⟨⟨n, y⟩, rfl⟩ := Quotient.exists_rep q
    let y₀ : ↥V := ⟨g^[n] v₀, hmaps.iterate n hv₀⟩
    have hp₀_eq : p₀ = cowenIncl g V n y₀ := cowenIncl_eq_of_le hmaps (Nat.zero_le n) x₀
    obtain ⟨γ⟩ := PathConnectedSpace.joined y₀ y
    exact hp₀_eq ▸ ⟨γ.map (hφ n).continuous⟩
  have hpc : PathConnectedSpace (CowenLimit g V) :=
    { nonempty := ⟨p₀⟩
      joined := fun q₁ q₂ ↦ (hjoin q₁).symm.trans (hjoin q₂) }
  have hsc : SimplyConnectedSpace (CowenLimit g V) := by
    rw [simply_connected_iff_paths_homotopic']
    refine ⟨hpc, fun {a b} γ₁ γ₂ ↦ ?_⟩
    have hcomp : IsCompact (Set.range γ₁ ∪ Set.range γ₂) :=
      (isCompact_range γ₁.continuous).union (isCompact_range γ₂.continuous)
    have hcov : Set.range γ₁ ∪ Set.range γ₂ ⊆ ⋃ n : ℕ, Set.range (cowenIncl g V n) := by
      intro z _
      obtain ⟨⟨n, y⟩, rfl⟩ := Quotient.exists_rep z
      exact Set.mem_iUnion.mpr ⟨n, mem_range_self y⟩
    obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover (fun n ↦ Set.range (cowenIncl g V n))
      (fun n ↦ (hφ n).isOpen_range) hcov
    let N : ℕ := s.sup id
    have hsub_N : Set.range γ₁ ∪ Set.range γ₂ ⊆ Set.range (cowenIncl g V N) := by
      refine hs.trans (Set.iUnion₂_subset fun n hn _ hz ↦ ?_)
      obtain ⟨y, rfl⟩ := hz
      have hle : n ≤ N := Finset.le_sup (f := id) hn
      exact ⟨⟨g^[N - n] y.val, hmaps.iterate (N - n) y.property⟩,
        (cowenIncl_eq_of_le hmaps hle y).symm⟩
    let eN := (hφ N).toHomeomorph
    have ha_mem : a ∈ Set.range (cowenIncl g V N) := hsub_N (Or.inl ⟨0, γ₁.source⟩)
    have hb_mem : b ∈ Set.range (cowenIncl g V N) := hsub_N (Or.inl ⟨1, γ₁.target⟩)
    let a' : ↥V := eN.symm ⟨a, ha_mem⟩
    let b' : ↥V := eN.symm ⟨b, hb_mem⟩
    let η₁ : Path a' b' :=
      { toFun := fun t ↦ eN.symm ⟨γ₁ t, hsub_N (Or.inl (mem_range_self t))⟩
        continuous_toFun := eN.symm.continuous.comp
          (Continuous.subtype_mk γ₁.continuous _)
        source' := by simp [a']
        target' := by simp [b'] }
    let η₂ : Path a' b' :=
      { toFun := fun t ↦ eN.symm ⟨γ₂ t, hsub_N (Or.inr (mem_range_self t))⟩
        continuous_toFun := eN.symm.continuous.comp
          (Continuous.subtype_mk γ₂.continuous _)
        source' := by simp [a']
        target' := by simp [b'] }
    have hhom_V : Path.Homotopic η₁ η₂ := SimplyConnectedSpace.paths_homotopic η₁ η₂
    have ha_eq : cowenIncl g V N a' = a :=
      congrArg Subtype.val (eN.apply_symm_apply ⟨a, ha_mem⟩)
    have hb_eq : cowenIncl g V N b' = b :=
      congrArg Subtype.val (eN.apply_symm_apply ⟨b, hb_mem⟩)
    have hhom_cast : Path.Homotopic ((η₁.map (hφ N).continuous).cast ha_eq.symm hb_eq.symm)
        ((η₂.map (hφ N).continuous).cast ha_eq.symm hb_eq.symm) :=
      (hhom_V.map ⟨cowenIncl g V N, (hφ N).continuous⟩).pathCast ha_eq.symm hb_eq.symm
    have h1 : γ₁ = (η₁.map (hφ N).continuous).cast ha_eq.symm hb_eq.symm := by
      ext t
      exact (congrArg Subtype.val
        (eN.apply_symm_apply ⟨γ₁ t, hsub_N (Or.inl (mem_range_self t))⟩)).symm
    have h2 : γ₂ = (η₂.map (hφ N).continuous).cast ha_eq.symm hb_eq.symm := by
      ext t
      exact (congrArg Subtype.val
        (eN.apply_symm_apply ⟨γ₂ t, hsub_N (Or.inr (mem_range_self t))⟩)).symm
    rwa [← h1, ← h2] at hhom_cast
  exact isSimplyConnectedSpace_of_simplyConnectedSpace (CowenLimit g V)

private lemma cowenLimit_not_compact {g : ℂ → ℂ} {V : Set ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hV : IsFundamentalSet g (ball 0 1) V) :
    ¬ CompactSpace (CowenLimit g V) := by
  intro hcomp
  have hgV := hg.mono hV.isAbsorbingDomain.subset
  have hφ := isOpenEmbedding_cowenIncl hgV hV.isAbsorbingDomain.isOpen hV.isAbsorbingDomain.mapsTo
    hV.injOn
  have hcov : (Set.univ : Set (CowenLimit g V)) ⊆ ⋃ n : ℕ, Set.range (cowenIncl g V n) := by
    intro z _
    obtain ⟨⟨n, y⟩, rfl⟩ := Quotient.exists_rep z
    exact Set.mem_iUnion.mpr ⟨n, mem_range_self y⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun n ↦ Set.range (cowenIncl g V n))
    (fun n ↦ (hφ n).isOpen_range) hcov
  let N : ℕ := s.sup id
  have hsurj : Function.Surjective (cowenIncl g V N) := fun z ↦ by
    have hz := hs (mem_univ z)
    rw [Set.mem_iUnion₂] at hz
    obtain ⟨n, hn, y, rfl⟩ := hz
    have hle : n ≤ N := Finset.le_sup (f := id) hn
    exact ⟨⟨g^[N - n] y.val, hV.isAbsorbingDomain.mapsTo.iterate (N - n) y.property⟩,
      (cowenIncl_eq_of_le hV.isAbsorbingDomain.mapsTo hle y).symm⟩
  have hhomeo : ↥V ≃ₜ CowenLimit g V :=
    (hφ N).toHomeomorphOfSurjective hsurj
  have hV_comp_space : CompactSpace ↥V := hhomeo.symm.compactSpace
  have hV_comp : IsCompact V := isCompact_iff_compactSpace.mpr hV_comp_space
  have hV_univ : V = Set.univ :=
    IsClopen.eq_univ ⟨hV_comp.isClosed, hV.isAbsorbingDomain.isOpen⟩ hV.isAbsorbingDomain.nonempty
  have h2_mem : (2 : ℂ) ∈ ball (0 : ℂ) 1 := hV.isAbsorbingDomain.subset (hV_univ ▸ mem_univ (2 : ℂ))
  rw [mem_ball_zero_iff, Complex.norm_ofNat] at h2_mem
  norm_num at h2_mem

private lemma contMDiffAt_sub_ball_of_differentiableOn {V : Set ℂ} (hVo : IsOpen V)
    [Nonempty ↥V] {f : ℂ → ℂ} {U : Set ℂ} (hUo : IsOpen U)
    (hf_diff : DifferentiableOn ℂ f U) (hf_maps : MapsTo f U V)
    {T : ↥V → ↥V} {x : ↥V} (hx : x.val ∈ U) (hT : ∀ z : ↥V, z.val ∈ U → (T z).val = f z.val) :
    let _ := hVo.isOpenEmbedding_subtypeVal.singletonChartedSpace
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω T x := by
  let := hVo.isOpenEmbedding_subtypeVal.singletonChartedSpace
  have := hVo.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓘(ℂ)) (n := ω)
  let eV := hVo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : ↥V → ℂ)
  have heV_symm : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω eV.symm (range (Subtype.val : ↥V → ℂ)) :=
    contMDiffOn_isOpenEmbedding_symm hVo.isOpenEmbedding_subtypeVal
  have hfx_mem : f x.val ∈ range (Subtype.val : ↥V → ℂ) := by
    rw [Subtype.range_val]; exact hf_maps hx
  have hsymm_at : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω eV.symm (f x.val) :=
    heV_symm.contMDiffAt (by rw [Subtype.range_val]; exact hVo.mem_nhds (hf_maps hx))
  have hval : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (Subtype.val : ↥V → ℂ) :=
    contMDiff_isOpenEmbedding hVo.isOpenEmbedding_subtypeVal
  have hf_at : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f x.val :=
    (hf_diff.analyticOnNhd hUo _ hx).contDiffAt.contMDiffAt
  have hcomp_at : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (eV.symm ∘ f ∘ Subtype.val) x :=
    hsymm_at.comp x (hf_at.comp x (hval x))
  refine hcomp_at.congr_of_eventuallyEq ?_
  filter_upwards [(hUo.preimage continuous_subtypeVal).mem_nhds hx] with z hz
  change T z = eV.symm (f z.val)
  rw [← hT z hz]
  exact (hVo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv Subtype.val).symm

private lemma cowenLimit_deck {g : ℂ → ℂ} {V : Set ℂ} [Nonempty ↥V]
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hV : IsFundamentalSet g (ball 0 1) V)
    (j k : ℕ) (x y : ↥V) (hxy : cowenIncl g V j x = cowenIncl g V k y) :
    let _ := hV.isAbsorbingDomain.isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
    ∃ T : ↥V → ↥V, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω T x ∧
      cowenIncl g V k ∘ T =ᶠ[𝓝 x] cowenIncl g V j := by
  have hVo := hV.isAbsorbingDomain.isOpen
  have hmaps := hV.isAbsorbingDomain.mapsTo
  have hinj := hV.injOn
  have hgV := hg.mono hV.isAbsorbingDomain.subset
  let := hVo.isOpenEmbedding_subtypeVal.singletonChartedSpace
  by_cases hjk : j ≤ k
  · let T : ↥V → ↥V := fun z ↦ ⟨g^[k - j] z.val, hmaps.iterate (k - j) z.property⟩
    refine ⟨T, contMDiffAt_sub_ball_of_differentiableOn hVo hVo
      (cowen_iterate_diffOn hgV hmaps (k - j)) (hmaps.iterate (k -
          j)) x.property (fun _ _ ↦ rfl), ?_⟩
    exact Eventually.of_forall fun z ↦ (cowenIncl_eq_of_le hmaps hjk z).symm
  · have hkj : k ≤ j := le_of_not_ge hjk
    have hx_eq : x.val = g^[j - k] y.val :=
      ((cowenIncl_eq_iff_of_le hmaps hinj hkj y x).mp hxy.symm).symm
    let W₀ : Set ℂ := (g^[j - k]) '' V
    have hW₀_open : IsOpen W₀ := TauCeti.isOpen_image_of_differentiableOn_of_injOn hVo
      (cowen_iterate_diffOn hgV hmaps (j - k)) (cowen_iterate_injOn hmaps hinj (j - k))
    let inv := Function.invFunOn (g^[j - k]) V
    have hinv_diff : DifferentiableOn ℂ inv W₀ :=
      DifferentiableOn.invFunOn (cowen_iterate_diffOn hgV hmaps (j - k)) hVo
        (cowen_iterate_injOn hmaps hinj (j - k))
    have hinv_maps : MapsTo inv W₀ V := by
      rintro _ ⟨w, hw, rfl⟩
      dsimp only [inv]
      rw [(cowen_iterate_injOn hmaps hinj (j - k)).leftInvOn_invFunOn hw]
      exact hw
    classical
    let T : ↥V → ↥V := fun z ↦ if hz : z.val ∈ W₀ then ⟨inv z.val, hinv_maps hz⟩ else y
    have hT_eq : ∀ z : ↥V, z.val ∈ W₀ → (T z).val = inv z.val := fun z hz ↦ by
      simp only [T, hz, ↓reduceDIte]
    refine ⟨T, contMDiffAt_sub_ball_of_differentiableOn hVo hW₀_open hinv_diff hinv_maps
      ⟨y.val, y.property, hx_eq.symm⟩ hT_eq, ?_⟩
    filter_upwards [(hW₀_open.preimage continuous_subtypeVal).mem_nhds ⟨y.val, y.property,
        hx_eq.symm⟩]
      with z hz
    have hginv : g^[j - k] (T z).val = z.val := by
      rw [hT_eq z hz]
      exact Function.invFunOn_eq hz
    exact (cowenIncl_eq_iff_of_le hmaps hinj hkj (T z) z).mpr hginv

private noncomputable def cowenShiftEquiv (g : ℂ → ℂ) {V : Set ℂ} (hmaps : MapsTo g V V) :
    CowenLimit g V ≃ CowenLimit g V where
  toFun := Quotient.lift (fun p : ℕ × ↥V ↦ cowenIncl g V p.1 ⟨g p.2.val, hmaps p.2.property⟩) <| by
    rintro ⟨n, x⟩ ⟨m, y⟩ ⟨k, hn, hm, heq⟩
    apply Quotient.sound
    refine ⟨k, hn, hm, ?_⟩
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply',
      ← Function.iterate_succ_apply, Function.iterate_succ_apply', heq]
  invFun := Quotient.lift (fun p : ℕ × ↥V ↦ cowenIncl g V (p.1 + 1) p.2) <| by
    rintro ⟨n, x⟩ ⟨m, y⟩ ⟨k, hn, hm, heq⟩
    apply Quotient.sound
    exact ⟨k + 1, by omega, by omega, by
      rwa [show k + 1 - (n + 1) = k - n by omega, show k + 1 - (m + 1) = k - m by omega]⟩
  left_inv q := by
    obtain ⟨⟨n, x⟩, rfl⟩ := Quotient.exists_rep q
    apply Quotient.sound
    refine ⟨n + 1, le_rfl, by omega, ?_⟩
    simp
  right_inv q := by
    obtain ⟨⟨n, x⟩, rfl⟩ := Quotient.exists_rep q
    apply Quotient.sound
    refine ⟨n + 1, le_rfl, by omega, ?_⟩
    simp

private lemma cowenShiftEquiv_no_fixedPt {g : ℂ → ℂ} {V : Set ℂ}
    (hmaps : MapsTo g V V) (hinj : InjOn g V) (hnofix : ∀ z ∈ V, g z ≠ z)
    (q : CowenLimit g V) : cowenShiftEquiv g hmaps q ≠ q := by
  obtain ⟨⟨n, x⟩, rfl⟩ := Quotient.exists_rep q
  intro heq
  have h1 := (cowenIncl_eq_iff_of_le hmaps hinj le_rfl ⟨g x.val, hmaps x.property⟩ x).mp heq
  exact hnofix x.val x.property (by simpa using h1)

private lemma exists_cowenOrb_mem {g : ℂ → ℂ} {V : Set ℂ} (hV : IsFundamentalSet g (ball 0 1) V)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ∃ n : ℕ, g^[n] z ∈ V := by
  obtain ⟨n, hn⟩ := hV.isAbsorbingDomain.exists_iterate_mapsTo isCompact_singleton
    (singleton_subset_iff.mpr hz)
  exact ⟨n, hn (mem_singleton z)⟩

private noncomputable def cowenProj {g : ℂ → ℂ} {V : Set ℂ} (hV : IsFundamentalSet g (ball 0 1) V)
    (z : ℂ) : CowenLimit g V :=
  by
    classical
    exact if hz : z ∈ ball (0 : ℂ) 1 then
      let n := Classical.choose (exists_cowenOrb_mem hV hz)
      cowenIncl g V n ⟨g^[n] z, Classical.choose_spec (exists_cowenOrb_mem hV hz)⟩
    else cowenIncl g V 0 ⟨hV.isAbsorbingDomain.nonempty.some,
      hV.isAbsorbingDomain.nonempty.some_mem⟩

private lemma cowenProj_eq_of_mem {g : ℂ → ℂ} {V : Set ℂ} (hV : IsFundamentalSet g (ball 0 1) V)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {n : ℕ} (hn : g^[n] z ∈ V) :
    cowenProj hV z = cowenIncl g V n ⟨g^[n] z, hn⟩ := by
  classical
  dsimp only [cowenProj]
  simp only [hz, ↓reduceDIte]
  set m := Classical.choose (exists_cowenOrb_mem hV hz)
  have hm := Classical.choose_spec (exists_cowenOrb_mem hV hz)
  rcases le_total m n with hmn | hmn
  · rw [cowenIncl_eq_of_le hV.isAbsorbingDomain.mapsTo hmn]
    have heq : g^[n - m] (g^[m] z) = g^[n] z := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmn]
    exact congrArg (cowenIncl g V n) (Subtype.ext heq)
  · rw [cowenIncl_eq_of_le hV.isAbsorbingDomain.mapsTo hmn ⟨g^[n] z, hn⟩]
    have heq : g^[m] z = g^[m - n] (g^[n] z) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmn]
    exact congrArg (cowenIncl g V m) (Subtype.ext heq)

private lemma cowenProj_apply_g {g : ℂ → ℂ} {V : Set ℂ} (hV : IsFundamentalSet g (ball 0 1) V)
    (hmaps : MapsTo g (ball 0 1) (ball 0 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    cowenProj hV (g z) = cowenShiftEquiv g hV.isAbsorbingDomain.mapsTo (cowenProj hV z) := by
  obtain ⟨n, hn⟩ := exists_cowenOrb_mem hV hz
  have hn1 : g^[n] (g z) ∈ V := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    exact hV.isAbsorbingDomain.mapsTo hn
  rw [cowenProj_eq_of_mem hV hz hn, cowenProj_eq_of_mem hV (hmaps hz) hn1]
  apply congrArg (cowenIncl g V n)
  have heq : g^[n] (g z) = g (g^[n] z) := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  exact Subtype.ext heq

private lemma contMDiffOn_cowenProj_at {g : ℂ → ℂ} {V : Set ℂ} [Nonempty ↥V]
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    (hV : IsFundamentalSet g (ball 0 1) V) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    let _ := hV.isAbsorbingDomain.isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
    let _ := TauCeti.chartedSpaceOfIsOpenEmbedding (H := ℂ)
      (U := fun _ : ℕ ↦ ↥V) (φ := cowenIncl g V)
      (isOpenEmbedding_cowenIncl (hg.mono hV.isAbsorbingDomain.subset)
        hV.isAbsorbingDomain.isOpen hV.isAbsorbingDomain.mapsTo hV.injOn)
      (fun q ↦ let ⟨⟨n, x⟩, hx⟩ := Quotient.exists_rep q; ⟨n, x, hx⟩)
    ∃ r > 0, ball z₀ r ⊆ ball (0 : ℂ) 1 ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (cowenProj hV) (ball z₀ r) := by
  have hVo := hV.isAbsorbingDomain.isOpen
  have hmapsV := hV.isAbsorbingDomain.mapsTo
  have hinjV := hV.injOn
  have hgV := hg.mono hV.isAbsorbingDomain.subset
  let _ := hVo.isOpenEmbedding_subtypeVal.singletonChartedSpace
  have := hVo.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓘(ℂ)) (n := ω)
  let _ := TauCeti.chartedSpaceOfIsOpenEmbedding (H := ℂ) (U := fun _ : ℕ ↦ ↥V)
    (φ := cowenIncl g V) (isOpenEmbedding_cowenIncl hgV hVo hmapsV hinjV)
    (fun q ↦ let ⟨⟨n, x⟩, hx⟩ := Quotient.exists_rep q; ⟨n, x, hx⟩)
  have hman := TauCeti.isManifold_chartedSpaceOfIsOpenEmbedding (I := 𝓘(ℂ)) (n := ω)
    (U := fun _ : ℕ ↦ ↥V) (φ := cowenIncl g V)
    (isOpenEmbedding_cowenIncl hgV hVo hmapsV hinjV)
    (fun q ↦ let ⟨⟨n, x⟩, hx⟩ := Quotient.exists_rep q; ⟨n, x, hx⟩)
    (cowenLimit_deck hg hV)
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp isOpen_ball z₀ hz₀
  have hcl_sub : closedBall z₀ (R / 2) ⊆ ball (0 : ℂ) 1 :=
    (closedBall_subset_ball (half_lt_self hR)).trans hRsub
  obtain ⟨n, hn⟩ := hV.isAbsorbingDomain.exists_iterate_mapsTo (isCompact_closedBall z₀ (R / 2))
    hcl_sub
  have hball_sub : ball z₀ (R / 2) ⊆ ball (0 : ℂ) 1 := ball_subset_closedBall.trans hcl_sub
  refine ⟨R / 2, half_pos hR, hball_sub, ?_⟩
  intro z hz
  have hgn_maps : MapsTo (g^[n]) (ball z₀ (R / 2)) V := fun w hw ↦ hn (ball_subset_closedBall hw)
  have hgn_diff : DifferentiableOn ℂ (g^[n]) (ball z₀ (R / 2)) :=
    (cowen_iterate_diffOn hg hmaps n).mono hball_sub
  classical
  let F : ℂ → ↥V := fun w ↦ if hw : w ∈ ball z₀ (R / 2) then ⟨g^[n] w, hgn_maps hw⟩ else
    ⟨hV.isAbsorbingDomain.nonempty.some, hV.isAbsorbingDomain.nonempty.some_mem⟩
  have hF_at : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω F z := by
    let eV := hVo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : ↥V → ℂ)
    have heV_symm : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω eV.symm (range (Subtype.val : ↥V → ℂ)) :=
      contMDiffOn_isOpenEmbedding_symm hVo.isOpenEmbedding_subtypeVal
    have hsymm_at : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω eV.symm (g^[n] z) :=
      heV_symm.contMDiffAt (by rw [Subtype.range_val]; exact hVo.mem_nhds (hgn_maps hz))
    have hgn_at : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (g^[n]) z :=
      (hgn_diff.analyticOnNhd isOpen_ball _ hz).contDiffAt.contMDiffAt
    refine (hsymm_at.comp z hgn_at).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    change F w = eV.symm (g^[n] w)
    have hFw : (F w).val = g^[n] w := by
      dsimp only [F]
      split_ifs with h
      · rfl
      · exact absurd hw h
    rw [← hFw]
    exact (hVo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv Subtype.val).symm
  have hι_cont : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (cowenIncl g V n) :=
    TauCeti.contMDiff_chartedSpaceOfIsOpenEmbedding (I := 𝓘(ℂ)) (n := ω)
      (U := fun _ : ℕ ↦ ↥V) (φ := cowenIncl g V)
      (isOpenEmbedding_cowenIncl hgV hVo hmapsV hinjV)
      (fun q ↦ let ⟨⟨m, x⟩, hx⟩ := Quotient.exists_rep q; ⟨m, x, hx⟩)
      (cowenLimit_deck hg hV) n
  have hcomp_eq : cowenProj hV =ᶠ[𝓝 z] (cowenIncl g V n ∘ F) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hw_ball : w ∈ ball (0 : ℂ) 1 := hball_sub hw
    rw [cowenProj_eq_of_mem hV hw_ball (hgn_maps hw)]
    dsimp only [Function.comp_apply, F]
    split_ifs with h
    · rfl
    · exact absurd hw h
  exact ((hι_cont _).comp z hF_at).congr_of_eventuallyEq hcomp_eq |>.contMDiffWithinAt

private lemma sl2_conj_eq_of_mul_eq (M K : SL(2, ℝ)) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (hmul : (M : Matrix (Fin 2) (Fin 2) ℝ) * K = K * R) :
    ((K⁻¹ * M * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = R := by
  have hKinv : ((K⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * K = 1 := by
    change ((K⁻¹ * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 1; rw [inv_mul_cancel]; rfl
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc,
    hmul, ← Matrix.mul_assoc, hKinv, Matrix.one_mul]

private lemma exists_fixedPoint_sl2R_of_trace_sq_lt_four {M : SL(2, ℝ)}
    (htr : (M 0 0 + M 1 1) ^ 2 < 4) : ∃ z : ℍ, M • z = z := by
  set p := M 0 0; set q := M 0 1; set r := M 1 0; set s := M 1 1
  have hdet : p * s - q * r = 1 := by have h := M.prop; rw [Matrix.det_fin_two] at h; exact h
  have hr : r ≠ 0 := fun hr0 ↦ by
    have hps : p * s = 1 := by rw [hr0, mul_zero, sub_zero] at hdet; exact hdet
    nlinarith [sq_nonneg (p - s)]
  have hD_pos : 0 < 4 - (p + s) ^ 2 := by linarith
  set d : ℝ := Real.sqrt (4 - (p + s) ^ 2)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hD_pos
  have hd_sq : d ^ 2 = 4 - (p + s) ^ 2 := Real.sq_sqrt hD_pos.le
  let σ : ℝ := if 0 < r then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσr_pos : 0 < σ / (2 * r) := by
    dsimp only [σ]
    split_ifs with hpos
    · positivity
    · exact div_pos_of_neg_of_neg (by norm_num) (by linarith [lt_of_le_of_ne (not_lt.mp hpos) hr])
  set x : ℝ := (p - s) / (2 * r)
  set y : ℝ := σ * d / (2 * r)
  have hy_pos : 0 < y := by
    rw [show y = (σ / (2 * r)) * d by dsimp only [y]; ring]; exact mul_pos hσr_pos hd_pos
  let z0 : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  let z : ℍ := ⟨z0, by simpa [z0] using hy_pos⟩
  refine ⟨z, UpperHalfPlane.ext ?_⟩
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  have hden : (r : ℂ) * z0 + (s : ℂ) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.toGL M) z
  change ((p : ℂ) * z0 + (q : ℂ)) / ((r : ℂ) * z0 + (s : ℂ)) = z0
  rw [div_eq_iff hden]
  have hz0_re : z0.re = x := by simp [z0]
  have hz0_im_eq : z0.im = y := by simp [z0]
  have hσd : (σ * d) ^ 2 = 4 - (p + s) ^ 2 := by rw [mul_pow, hσ_sq, one_mul, hd_sq]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero, hz0_re, hz0_im_eq]
    dsimp only [x, y]; field_simp [hr]
    linear_combination -4 * hdet + hσd
  · simp only [Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, sub_zero, hz0_re, hz0_im_eq]
    dsimp only [x, y]; field_simp [hr]; ring

private lemma exists_conj_upperTriangular_of_parabolic {M : SL(2, ℝ)}
    (htr : (M 0 0 + M 1 1) ^ 2 = 4) (hns : M ≠ 1 ∧ M ≠ -1) :
    ∃ (K : SL(2, ℝ)) (ε t : ℝ), (ε = 1 ∨ ε = -1) ∧ t ≠ 0 ∧
      ((K⁻¹ * M * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![ε, t], ![0, ε]] := by
  set p := M 0 0; set q := M 0 1; set r := M 1 0; set s := M 1 1
  have hdet : p * s - q * r = 1 := by have h := M.prop; rw [Matrix.det_fin_two] at h; exact h
  have hε : p + s = 2 ∨ p + s = -2 := by
    rcases mul_eq_zero.mp (by linarith : (p + s - 2) * (p + s + 2) = 0) with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hstep : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → p + s = 2 * ε →
      ∃ (K : SL(2, ℝ)) (t : ℝ), t ≠ 0 ∧
        ((K⁻¹ * M * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![ε, t], ![0, ε]] := by
    intro ε hε1 hsum
    have hε2 : ε ^ 2 = 1 := by rcases hε1 with rfl | rfl <;> norm_num
    have hqr : q * r = -(p - ε) ^ 2 := by
      have hs : s = 2 * ε - p := by linarith
      rw [hs] at hdet; linear_combination -hdet + hε2
    by_cases hr : r = 0
    · have hpε : p = ε := by
        linarith [sq_eq_zero_iff.mp (by rw [← neg_eq_zero, ← hqr, hr, mul_zero] : (p - ε) ^ 2 = 0)]
      have hsε : s = ε := by linarith
      have hq : q ≠ 0 := fun hq0 ↦ by
        rcases hε1 with rfl | rfl
        · exact hns.1 (by
            ext i j; fin_cases i <;> fin_cases j <;> simp [p, q, r, s, hpε, hq0, hr, hsε])
        · exact hns.2 (by
            ext i j; fin_cases i <;> fin_cases j <;> simp [p, q, r, s, hpε, hq0, hr, hsε])
      refine ⟨1, q, hq, by ext i j; fin_cases i <;> fin_cases j <;> simp [p, q, r, s, hpε, hr, hsε]⟩
    · let Kmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![p - ε, -(r⁻¹)], ![r, 0]]
      let K : SL(2, ℝ) := ⟨Kmat, by simp [Kmat, Matrix.det_fin_two]; field_simp [hr]⟩
      refine ⟨K, -(r⁻¹), neg_ne_zero.mpr (inv_ne_zero hr), sl2_conj_eq_of_mul_eq M K _ ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [K, Kmat, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one]
      · change p * (p - ε) + q * r = (p - ε) * ε + -(r⁻¹) * 0; linear_combination hqr
      · change p * -(r⁻¹) + q * 0 = (p - ε) * -(r⁻¹) + -(r⁻¹) * ε; ring
      · change r * (p - ε) + s * r = r * ε + 0 * 0; linear_combination r * hsum
      · change r * -(r⁻¹) + s * 0 = r * -(r⁻¹) + 0 * ε; ring
  rcases hε with h2 | hm2
  · obtain ⟨K, t, ht, hK⟩ := hstep 1 (Or.inl rfl) (by linarith)
    exact ⟨K, 1, t, Or.inl rfl, ht, hK⟩
  · obtain ⟨K, t, ht, hK⟩ := hstep (-1) (Or.inr rfl) (by linarith)
    exact ⟨K, -1, t, Or.inr rfl, ht, hK⟩

private lemma exists_conj_diagonal_of_hyperbolic {M : SL(2, ℝ)}
    (htr : 4 < (M 0 0 + M 1 1) ^ 2) :
    ∃ (K : SL(2, ℝ)) (l₁ l₂ : ℝ), l₁ ≠ l₂ ∧
      ((K⁻¹ * M * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![l₁, 0], ![0, l₂]] := by
  set p := M 0 0; set q := M 0 1; set r := M 1 0; set s := M 1 1
  have hdet : p * s - q * r = 1 := by have h := M.prop; rw [Matrix.det_fin_two] at h; exact h
  by_cases hr : r = 0
  · have hps : p * s = 1 := by rw [hr, mul_zero, sub_zero] at hdet; exact hdet
    have hpns : p - s ≠ 0 := fun h0 ↦ by have hpeq : p = s := sub_eq_zero.mp h0; nlinarith
    let Kmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -(q / (p - s))], ![0, 1]]
    let K : SL(2, ℝ) := ⟨Kmat, by simp [Kmat, Matrix.det_fin_two]⟩
    refine ⟨K, p, s, sub_ne_zero.mp hpns, sl2_conj_eq_of_mul_eq M K _ ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [K, Kmat, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one]
    · change p * 1 + q * 0 = 1 * p + -(q / (p - s)) * 0; ring
    · change p * -(q / (p - s)) + q * 1 = 1 * 0 + -(q / (p - s)) * s; field_simp [hpns]; ring
    · change r * 1 + s * 0 = 0 * p + 1 * 0; simp [hr]
    · change r * -(q / (p - s)) + s * 1 = 0 * 0 + 1 * s; simp [hr]
  · have hD_pos : 0 < (p + s) ^ 2 - 4 := by linarith
    set d : ℝ := Real.sqrt ((p + s) ^ 2 - 4)
    have hd_pos : 0 < d := Real.sqrt_pos.mpr hD_pos
    have hd_sq : d ^ 2 = (p + s) ^ 2 - 4 := Real.sq_sqrt hD_pos.le
    set l₁ : ℝ := (p + s + d) / 2
    set l₂ : ℝ := (p + s - d) / 2
    have hne : l₁ ≠ l₂ := fun h0 ↦ hd_pos.ne' (by dsimp only [l₁, l₂] at h0; linarith)
    have hchar1 : l₁ ^ 2 - (p + s) * l₁ + 1 = 0 := by
      dsimp only [l₁]; linear_combination (1 / 4 : ℝ) * hd_sq
    have hchar2 : l₂ ^ 2 - (p + s) * l₂ + 1 = 0 := by
      dsimp only [l₂]; linear_combination (1 / 4 : ℝ) * hd_sq
    set D : ℝ := (l₁ - l₂) * r
    have hD_ne : D ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hne) hr
    let Kmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![l₁ - s, (l₂ - s) / D], ![r, r / D]]
    let K : SL(2, ℝ) := ⟨Kmat, by
      simp only [Kmat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hD_def : D = (l₁ - l₂) * r := rfl
      field_simp [hD_ne]; linear_combination -hD_def⟩
    refine ⟨K, l₁, l₂, hne, sl2_conj_eq_of_mul_eq M K _ ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [K, Kmat, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one]
    · change p * (l₁ - s) + q * r = (l₁ - s) * l₁ + (l₂ - s) / D * 0
      linear_combination -hdet - hchar1
    · change p * ((l₂ - s) / D) + q * (r / D) = (l₁ - s) * 0 + (l₂ - s) / D * l₂
      field_simp [hD_ne]; linear_combination -hdet - hchar2
    · change r * (l₁ - s) + s * r = r * l₁ + r / D * 0; ring
    · change r * ((l₂ - s) / D) + s * (r / D) = r * 0 + r / D * l₂; field_simp [hD_ne]; ring

private lemma uhp_affine_aut_of_im_ge {l₁ l₂ : ℝ} {K M : SL(2, ℝ)}
    (hconj : ((K⁻¹ * M * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![l₁, 0], ![0, l₂]]) :
    l₁ * l₂ = 1 := by
  have hdet := (K⁻¹ * M * K).prop
  rw [hconj, Matrix.det_fin_two] at hdet
  simpa using hdet

private lemma hasCowenModelFor_ball_of_biholomorph_complex {g : ℂ → ℂ} {V : Set ℂ}
    [ChartedSpace ℂ (CowenLimit g V)]
    (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    (hV : IsFundamentalSet g (ball 0 1) V)
    (hnofix : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ z)
    (τ : CowenLimit g V ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CowenLimit g V)
    (hτ : ∀ q : CowenLimit g V, τ q = cowenShiftEquiv g hV.isAbsorbingDomain.mapsTo q)
    (hproj : ∀ z₀ ∈ ball (0 : ℂ) 1, ∃ r > 0, ball z₀ r ⊆ ball (0 : ℂ) 1 ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (cowenProj hV) (ball z₀ r))
    (hτ_it_incl : ∀ (N : ℕ) (x : ↥V),
      τ^[N] (cowenIncl g V N x) =
        cowenIncl g V N ⟨g^[N] x.val, hV.isAbsorbingDomain.mapsTo.iterate N x.property⟩)
    (hcov_incl : ∀ (K : Set (CowenLimit g V)), IsCompact K →
      ∃ N : ℕ, K ⊆ Set.range (cowenIncl g V N))
    (e : CowenLimit g V ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) :
    HasCowenModelFor g V Set.univ (· + 1) := by
  have hVo := hV.isAbsorbingDomain.isOpen
  have hmapsV := hV.isAbsorbingDomain.mapsTo
  have hinjV := hV.injOn
  let T₀ : ℂ → ℂ := fun w ↦ e (τ (e.symm w))
  have hT₀_diff : Differentiable ℂ T₀ := fun w ↦ by
    have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T₀ :=
      ((e.contMDiff.of_le le_top).mdifferentiable one_ne_zero).comp
        (((τ.contMDiff.of_le le_top).mdifferentiable one_ne_zero).comp
          ((e.symm.contMDiff.of_le le_top).mdifferentiable one_ne_zero))
    exact mdifferentiableAt_iff_differentiableAt.mp (hmd w)
  have hT₀_inj : Function.Injective T₀ :=
    e.injective.comp (τ.injective.comp e.symm.injective)
  obtain ⟨a, b, ha0, hT₀_eq⟩ := hT₀_diff.exists_eq_mul_add_of_injective hT₀_inj
  have hT₀_nofix : ∀ w : ℂ, T₀ w ≠ w := fun w heq ↦ by
    have hfix : τ (e.symm w) = e.symm w := e.injective (by simpa [T₀] using heq)
    rw [hτ] at hfix
    exact cowenShiftEquiv_no_fixedPt hmapsV hinjV
      (fun z hz ↦ hnofix z (hV.isAbsorbingDomain.subset hz)) (e.symm w) hfix
  have ha1 : a = 1 := by
    by_contra hne
    have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    refine hT₀_nofix (b / (1 - a)) ?_
    rw [hT₀_eq]
    field_simp [h1a]
    ring
  have hb0 : b ≠ 0 := fun hb ↦ hT₀_nofix 0 (by simp [hT₀_eq, hb])
  let scale : ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ :=
    { toEquiv :=
        { toFun := fun w ↦ w / b, invFun := fun w ↦ b * w
          left_inv := fun w ↦ mul_div_cancel₀ w hb0
          right_inv := fun w ↦ mul_div_cancel_left₀ w hb0 }
      contMDiff_toFun := contMDiff_id.div_const b
      contMDiff_invFun := contMDiff_const.mul contMDiff_id }
  let e' : CowenLimit g V ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ := e.trans scale
  have he'_shift : ∀ q : CowenLimit g V, e' (τ q) = e' q + 1 := fun q ↦ by
    have h1 : e (τ q) = e q + b := by
      simpa [T₀, ha1, one_mul] using hT₀_eq (e q)
    change e (τ q) / b = e q / b + 1
    rw [h1]
    field_simp [hb0]
  let ψ : ℂ → ℂ := fun z ↦ e' (cowenProj hV z)
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) := fun z hz ↦ by
    obtain ⟨r, hr, _, hc⟩ := hproj z hz
    have hcomp : ContMDiffWithinAt 𝓘(ℂ) 𝓘(ℂ) ω ψ (ball z r) z :=
      (e'.contMDiff _).comp_contMDiffWithinAt z (hc z (mem_ball_self hr))
    have hda : DifferentiableWithinAt ℂ ψ (ball z r) z :=
      mdifferentiableWithinAt_iff_differentiableWithinAt.mp
        ((hcomp.of_le le_top).mdifferentiableWithinAt one_ne_zero)
    exact (hda.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableWithinAt
  have hψ_inj : InjOn ψ V := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have h1 : cowenProj hV z₁ = cowenProj hV z₂ := e'.injective heq
    rw [cowenProj_eq_of_mem hV (hV.isAbsorbingDomain.subset hz₁) (n := 0) hz₁,
      cowenProj_eq_of_mem hV (hV.isAbsorbingDomain.subset hz₂) (n := 0) hz₂] at h1
    exact congrArg Subtype.val (cowenIncl_injective hmapsV hinjV 0 h1)
  have hψ_semi : ∀ z ∈ ball (0 : ℂ) 1, ψ (g z) = ψ z + 1 := fun z hz ↦ by
    dsimp only [ψ]
    rw [cowenProj_apply_g hV hmaps hz, ← hτ]
    exact he'_shift (cowenProj hV z)
  have hψV_eq : ψ '' V = e' '' Set.range (cowenIncl g V 0) := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨cowenIncl g V 0 ⟨z, hz⟩, mem_range_self _, ?_⟩
      dsimp only [ψ]
      rw [cowenProj_eq_of_mem hV (hV.isAbsorbingDomain.subset hz) (n := 0) hz]
      rfl
    · rintro ⟨_, ⟨⟨z, hz⟩, rfl⟩, rfl⟩
      refine ⟨z, hz, ?_⟩
      dsimp only [ψ]
      rw [cowenProj_eq_of_mem hV (hV.isAbsorbingDomain.subset hz) (n := 0) hz]
      rfl
  have hψV_open : IsOpen (ψ '' V) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn hVo (hψ_diff.mono hV.isAbsorbingDomain.subset)
      hψ_inj
  have hψV_conn : IsConnected (ψ '' V) :=
    hV.isAbsorbingDomain.isConnected.image ψ (hψ_diff.continuousOn.mono hV.isAbsorbingDomain.subset)
  have hψV_sc : IsSimplyConnected (ψ '' V) :=
    TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn hVo hV.isSimplyConnected
      (hψ_diff.mono hV.isAbsorbingDomain.subset) hψ_inj
  have hψV_abs : ∀ K : Set ℂ, IsCompact K → K ⊆ Set.univ →
      ∃ n : ℕ, MapsTo ((· + (1 : ℂ))^[n]) K (ψ '' V) := fun K hKc _ ↦ by
    obtain ⟨N, hN⟩ := hcov_incl (e'.symm '' K) (hKc.image e'.symm.continuous)
    refine ⟨N, fun w hw ↦ ?_⟩
    obtain ⟨y, hy⟩ := hN (mem_image_of_mem e'.symm hw)
    have hq_eq : e'.symm w = cowenIncl g V N y := hy.symm
    have hτ_it : ∀ m : ℕ, ∀ q : CowenLimit g V, e' (τ^[m] q) = (· + (1 : ℂ))^[m] (e' q) := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih => intro q; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          he'_shift, ih]
    have hw_it : (· + (1 : ℂ))^[N] w = e' (τ^[N] (e'.symm w)) := by
      simpa using (hτ_it N (e'.symm w)).symm
    have hτ_N : τ^[N] (cowenIncl g V N y) = cowenIncl g V 0 y := by
      rw [hτ_it_incl N y]
      simpa using (cowenIncl_eq_of_le hmapsV (Nat.zero_le N) y).symm
    rw [hw_it, hq_eq, hτ_N, hψV_eq]
    exact mem_image_of_mem e' (mem_range_self _)
  rw [hasCowenModelFor_iff]
  refine ⟨hV, ψ, hψ_diff, mapsTo_univ _ _, hψ_inj, ?_, hψ_semi⟩
  rw [isFundamentalSet_iff, isAbsorbingDomain_iff]
  refine ⟨⟨hψV_open, hψV_conn, subset_univ _, fun _ hw ↦ ?_, hψV_abs⟩,
    hψV_sc, fun _ _ _ _ h ↦ add_right_cancel h⟩
  obtain ⟨z, hz, rfl⟩ := hw
  dsimp only
  rw [← hψ_semi z (hV.isAbsorbingDomain.subset hz)]
  exact mem_image_of_mem ψ (hmapsV hz)

private lemma exists_conj_parabolic_normalForm (T_H : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ) (M : SL(2, ℝ))
    (hγ : ∀ z : ℍ, T_H z = (QuotientGroup.mk M : PSL(2, ℝ)) • z)
    (htr : (M 0 0 + M 1 1) ^ 2 = 4) (hns : M ≠ 1 ∧ M ≠ -1) :
    ∃ (K_bih : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ) (s : ℝ), (s = 1 ∨ s = -1) ∧
      ∀ z : ℍ, (K_bih (T_H (K_bih.symm z)) : ℂ) = (z : ℂ) + (s : ℂ) := by
  obtain ⟨K, ε, t, hε, ht, hK⟩ := exists_conj_upperTriangular_of_parabolic htr hns
  let u : ℝ := t / ε
  have hu0 : u ≠ 0 := div_ne_zero ht (by rcases hε with rfl | rfl <;> norm_num)
  let s : ℝ := if 0 < u then 1 else -1
  have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have ha_pos : 0 < |u|⁻¹ := inv_pos.mpr (abs_pos.mpr hu0)
  let conjK : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ :=
    { toEquiv :=
        { toFun := fun z ↦ K⁻¹ • z, invFun := fun z ↦ K • z
          left_inv := fun z ↦ smul_inv_smul K z, right_inv := fun z ↦ inv_smul_smul K z }
      contMDiff_toFun := UpperHalfPlane.contMDiff_smul
        (g := Matrix.SpecialLinearGroup.mapGL ℝ K⁻¹) (by simp)
      contMDiff_invFun := UpperHalfPlane.contMDiff_smul
        (g := Matrix.SpecialLinearGroup.mapGL ℝ K) (by simp) }
  let scaleH : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ :=
    { toEquiv :=
        { toFun := fun z ↦ ⟨((|u|⁻¹ : ℝ) : ℂ) * (z : ℂ), by
            rw [Complex.im_ofReal_mul]; exact mul_pos ha_pos z.im_pos⟩
          invFun := fun z ↦ ⟨((|u| : ℝ) : ℂ) * (z : ℂ), by
            rw [Complex.im_ofReal_mul]; exact mul_pos (abs_pos.mpr hu0) z.im_pos⟩
          left_inv := fun z ↦ UpperHalfPlane.ext <| by
            push_cast; simp [abs_ne_zero.mpr hu0]
          right_inv := fun z ↦ UpperHalfPlane.ext <| by
            push_cast; simp [abs_ne_zero.mpr hu0] }
      contMDiff_toFun := ContMDiff.of_comp_isOpenEmbedding UpperHalfPlane.isOpenEmbedding_coe
        (contMDiff_const.mul UpperHalfPlane.contMDiff_coe)
      contMDiff_invFun := ContMDiff.of_comp_isOpenEmbedding UpperHalfPlane.isOpenEmbedding_coe
        (contMDiff_const.mul UpperHalfPlane.contMDiff_coe) }
  refine ⟨conjK.trans scaleH, s, hs, fun z ↦ ?_⟩
  have hK_act : ((K⁻¹ • (M • (K • (scaleH.symm z))) : ℍ) : ℂ) =
      (scaleH.symm z : ℂ) + (u : ℂ) := by
    have h1 : K⁻¹ • (M • (K • (scaleH.symm z))) = (K⁻¹ * M * K) • (scaleH.symm z) := by
      simp only [mul_smul]
    rw [h1, UpperHalfPlane.coe_specialLinearGroup_apply]
    have h00 : (K⁻¹ * M * K) 0 0 = ε := by
      have := congrFun (congrFun hK 0) 0; simpa using this
    have h01 : (K⁻¹ * M * K) 0 1 = t := by
      have := congrFun (congrFun hK 0) 1; simpa using this
    have h10 : (K⁻¹ * M * K) 1 0 = 0 := by
      have := congrFun (congrFun hK 1) 0; simpa using this
    have h11 : (K⁻¹ * M * K) 1 1 = ε := by
      have := congrFun (congrFun hK 1) 1; simpa using this
    rw [h00, h01, h10, h11]
    have hεc : (ε : ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    dsimp [u]
    push_cast
    field_simp [hεc]
    ring
  have hstep : (conjK (T_H (conjK.symm (scaleH.symm z))) : ℂ) =
      (scaleH.symm z : ℂ) + (u : ℂ) := by
    change ((K⁻¹ • T_H (K • scaleH.symm z) : ℍ) : ℂ) = _
    rw [show T_H (K • scaleH.symm z) = M • (K • scaleH.symm z) by
      simpa [UpperHalfPlane.pslMk_smul] using hγ (K • scaleH.symm z)]
    exact hK_act
  change ((|u|⁻¹ : ℝ) : ℂ) * (conjK (T_H (conjK.symm (scaleH.symm z))) : ℂ) =
    (z : ℂ) + (s : ℂ)
  rw [hstep, mul_add]
  have h1 : ((|u|⁻¹ : ℝ) : ℂ) * (scaleH.symm z : ℂ) = (z : ℂ) :=
    congrArg UpperHalfPlane.coe (scaleH.apply_symm_apply z)
  have h2 : ((|u|⁻¹ : ℝ) : ℂ) * (u : ℂ) = (s : ℂ) := by
    have hsu : |u|⁻¹ * u = s := by
      dsimp [s]
      split_ifs with hp
      · rw [abs_of_pos hp, inv_mul_cancel₀ hp.ne']
      · have hn : u < 0 := lt_of_le_of_ne (not_lt.mp hp) hu0
        rw [abs_of_neg hn, inv_neg, neg_mul, inv_mul_cancel₀ hn.ne]
    exact_mod_cast hsu
  rw [h1, h2]

private lemma exists_conj_hyperbolic_normalForm (T_H : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ) (M : SL(2, ℝ))
    (hγ : ∀ z : ℍ, T_H z = (QuotientGroup.mk M : PSL(2, ℝ)) • z)
    (htr : 4 < (M 0 0 + M 1 1) ^ 2) :
    ∃ (K_bih : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ) (l : ℝ), 1 < l ∧
      ∀ z : ℍ, (K_bih (T_H (K_bih.symm z)) : ℂ) = (l : ℂ) * (z : ℂ) := by
  obtain ⟨K, l₁, l₂, hlne, hK⟩ := exists_conj_diagonal_of_hyperbolic htr
  have hl12 : l₁ * l₂ = 1 := uhp_affine_aut_of_im_ge hK
  have hl₁0 : l₁ ≠ 0 := left_ne_zero_of_mul_eq_one hl12
  have hl₁_sq_ne : l₁ ^ 2 ≠ 1 := fun h1 ↦ by
    rcases sq_eq_one_iff.mp h1 with rfl | rfl
    · exact hlne (by linarith)
    · exact hlne (by linarith)
  let J : SL(2, ℝ) := ⟨Matrix.of ![![0, -1], ![1, 0]], by simp [Matrix.det_fin_two]⟩
  have hJinv : ((J⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![0, 1], ![-1, 0]] := by
    have hmul : (Matrix.of ![![0, 1], ![-1, 0]] : Matrix (Fin 2) (Fin 2) ℝ) *
        (J : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
    have hinv := congrArg
      (fun x : Matrix (Fin 2) (Fin 2) ℝ ↦ x * ((J⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ))
      hmul
    rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one, Matrix.one_mul] at hinv
    exact hinv.symm
  obtain ⟨K', a, b, hl_gt1, hab1, hK'⟩ : ∃ (K' : SL(2, ℝ)) (a b : ℝ), 1 < a ^ 2 ∧ a * b = 1 ∧
      ((K'⁻¹ * M * K' : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.of ![![a, 0], ![0, b]] := by
    rcases lt_or_gt_of_ne hl₁_sq_ne with hlt | hgt
    · have hgt1 : 1 < l₂ ^ 2 := by
        have hl2_eq : l₂ = l₁⁻¹ := eq_inv_of_mul_eq_one_right hl12
        rw [hl2_eq, inv_pow]
        exact one_lt_inv_iff₀.mpr ⟨sq_pos_of_ne_zero hl₁0, hlt⟩
      refine ⟨K * J, l₂, l₁, hgt1, by linarith, ?_⟩
      have hconj : (K * J)⁻¹ * M * (K * J) = J⁻¹ * (K⁻¹ * M * K) * J := by group
      rw [hconj, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        hJinv, hK]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [J, Matrix.mul_apply, Fin.sum_univ_two]
    · exact ⟨K, l₁, l₂, hgt, hl12, hK⟩
  let l : ℝ := a ^ 2
  let conjK : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ :=
    { toEquiv :=
        { toFun := fun z ↦ K'⁻¹ • z, invFun := fun z ↦ K' • z
          left_inv := fun z ↦ smul_inv_smul K' z, right_inv := fun z ↦ inv_smul_smul K' z }
      contMDiff_toFun := UpperHalfPlane.contMDiff_smul
        (g := Matrix.SpecialLinearGroup.mapGL ℝ K'⁻¹) (by simp)
      contMDiff_invFun := UpperHalfPlane.contMDiff_smul
        (g := Matrix.SpecialLinearGroup.mapGL ℝ K') (by simp) }
  refine ⟨conjK, l, hl_gt1, fun z ↦ ?_⟩
  change ((K'⁻¹ • T_H (K' • z) : ℍ) : ℂ) = _
  rw [show T_H (K' • z) = M • (K' • z) by
    simpa [UpperHalfPlane.pslMk_smul] using hγ (K' • z),
    show K'⁻¹ • (M • (K' • z)) = (K'⁻¹ * M * K') • z by simp only [mul_smul],
    UpperHalfPlane.coe_specialLinearGroup_apply]
  have h00 : (K'⁻¹ * M * K') 0 0 = a := by
    have := congrFun (congrFun hK' 0) 0; simpa using this
  have h01 : (K'⁻¹ * M * K') 0 1 = 0 := by
    have := congrFun (congrFun hK' 0) 1; simpa using this
  have h10 : (K'⁻¹ * M * K') 1 0 = 0 := by
    have := congrFun (congrFun hK' 1) 0; simpa using this
  have h11 : (K'⁻¹ * M * K') 1 1 = b := by
    have := congrFun (congrFun hK' 1) 1; simpa using this
  rw [h00, h01, h10, h11]
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (left_ne_zero_of_mul_eq_one hab1)
  have hbc : (b : ℂ) = (a : ℂ)⁻¹ := by
    exact_mod_cast eq_inv_of_mul_eq_one_right hab1
  dsimp [l]
  push_cast
  rw [hbc]
  field_simp [ha0]
  ring

/-- Normal form of a fixed-point-free biholomorphic automorphism `T_H` of `ℍ`: via conjugation
by a biholomorphic automorphism `K_bih : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ`, `T_H` becomes either a
hyperbolic scaling `w ↦ l * w` (`1 < l`) or a unit horizontal translation `w ↦ w + s` (`s = ±1`). -/
theorem exists_conj_normalForm_of_biholomorph_uhp
    (T_H : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ) (hnofix : ∀ z : ℍ, T_H z ≠ z) :
    (∃ (K_bih : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ) (l : ℝ), 1 < l ∧
      ∀ z : ℍ, (K_bih (T_H (K_bih.symm z)) : ℂ) = (l : ℂ) * (z : ℂ)) ∨
    (∃ (K_bih : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ) (s : ℝ), (s = 1 ∨ s = -1) ∧
      ∀ z : ℍ, (K_bih (T_H (K_bih.symm z)) : ℂ) = (z : ℂ) + (s : ℂ)) := by
  obtain ⟨γ, hγ, _⟩ := exists_psl2R_smul_eq_of_biholomorph_upperHalfPlane T_H
  have hγ_nofix : ∀ z : ℍ, γ • z ≠ z := fun z heq ↦ hnofix z ((hγ z).trans heq)
  obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective γ
  have hM_nofix : ∀ z : ℍ, M • z ≠ z := fun z heq ↦
    hγ_nofix z (by simpa [UpperHalfPlane.pslMk_smul] using heq)
  have hM_ns : M ≠ 1 ∧ M ≠ -1 := by
    refine ⟨fun h1 ↦ hM_nofix UpperHalfPlane.I (by simp [h1]),
      fun hm1 ↦ hM_nofix UpperHalfPlane.I ?_⟩
    simp [hm1]
  have htr_ge : 4 ≤ (M 0 0 + M 1 1) ^ 2 := by
    by_contra hlt; push Not at hlt
    obtain ⟨z, hz⟩ := exists_fixedPoint_sl2R_of_trace_sq_lt_four hlt
    exact hM_nofix z hz
  rcases eq_or_lt_of_le htr_ge with htr_eq | htr_gt
  · exact Or.inr (exists_conj_parabolic_normalForm T_H M hγ htr_eq.symm hM_ns)
  · exact Or.inl (exists_conj_hyperbolic_normalForm T_H M hγ htr_gt)

private lemma hasCowenModelFor_ball_of_biholomorph_uhp {g : ℂ → ℂ} {V : Set ℂ}
    [ChartedSpace ℂ (CowenLimit g V)]
    (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    (hV : IsFundamentalSet g (ball 0 1) V)
    (hnofix : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ z)
    (τ : CowenLimit g V ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CowenLimit g V)
    (hτ : ∀ q : CowenLimit g V, τ q = cowenShiftEquiv g hV.isAbsorbingDomain.mapsTo q)
    (hproj : ∀ z₀ ∈ ball (0 : ℂ) 1, ∃ r > 0, ball z₀ r ⊆ ball (0 : ℂ) 1 ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (cowenProj hV) (ball z₀ r))
    (hτ_it_incl : ∀ (N : ℕ) (x : ↥V),
      τ^[N] (cowenIncl g V N x) =
        cowenIncl g V N ⟨g^[N] x.val, hV.isAbsorbingDomain.mapsTo.iterate N x.property⟩)
    (hcov_incl : ∀ (K : Set (CowenLimit g V)), IsCompact K →
      ∃ N : ℕ, K ⊆ Set.range (cowenIncl g V N))
    (e : CowenLimit g V ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ) :
    (∃ l : ℝ, 1 < l ∧ HasCowenModelFor g V UpperHalfPlane.upperHalfPlaneSet (fun w ↦ (l : ℂ) * w)) ∨
      (∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        HasCowenModelFor g V UpperHalfPlane.upperHalfPlaneSet (fun w ↦ w + (s : ℂ))) := by
  have hVo := hV.isAbsorbingDomain.isOpen
  have hmapsV := hV.isAbsorbingDomain.mapsTo
  have hinjV := hV.injOn
  let T_H : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ := (e.symm.trans τ).trans e
  have hT_H_nofix : ∀ z : ℍ, T_H z ≠ z := fun z heq ↦ by
    have hfix : τ (e.symm z) = e.symm z := e.injective (by simpa [T_H] using heq)
    rw [hτ] at hfix
    exact cowenShiftEquiv_no_fixedPt hmapsV hinjV
      (fun w hw ↦ hnofix w (hV.isAbsorbingDomain.subset hw)) (e.symm z) hfix
  let buildModel : ∀ (e' : CowenLimit g V ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ) (T : ℂ → ℂ),
      InjOn T UpperHalfPlane.upperHalfPlaneSet →
      (∀ q : CowenLimit g V, (e' (τ q) : ℂ) = T (e' q)) →
      HasCowenModelFor g V UpperHalfPlane.upperHalfPlaneSet T := fun e' T hT_inj he'_shift ↦ by
    let ψ : ℂ → ℂ := fun z ↦ (e' (cowenProj hV z) : ℂ)
    have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) := fun z hz ↦ by
      obtain ⟨r, hr, _, hc⟩ := hproj z hz
      have hcoe : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (UpperHalfPlane.coe : ℍ → ℂ) :=
        UpperHalfPlane.contMDiff_coe
      have hcomp : ContMDiffWithinAt 𝓘(ℂ) 𝓘(ℂ) ω ψ (ball z r) z :=
        ((hcoe _).comp _ (e'.contMDiff _)).comp_contMDiffWithinAt z (hc z (mem_ball_self hr))
      have hda : DifferentiableWithinAt ℂ ψ (ball z r) z :=
        mdifferentiableWithinAt_iff_differentiableWithinAt.mp
          ((hcomp.of_le le_top).mdifferentiableWithinAt one_ne_zero)
      exact (hda.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableWithinAt
    have hψ_maps : MapsTo ψ (ball 0 1) UpperHalfPlane.upperHalfPlaneSet := fun z _ ↦
      (e' (cowenProj hV z)).im_pos
    have hψ_inj : InjOn ψ V := fun z₁ hz₁ z₂ hz₂ heq ↦ by
      have h1 : cowenProj hV z₁ = cowenProj hV z₂ :=
        e'.injective (UpperHalfPlane.ext heq)
      rw [cowenProj_eq_of_mem hV (hV.isAbsorbingDomain.subset hz₁) (n := 0) hz₁,
        cowenProj_eq_of_mem hV (hV.isAbsorbingDomain.subset hz₂) (n := 0) hz₂] at h1
      exact congrArg Subtype.val (cowenIncl_injective hmapsV hinjV 0 h1)
    have hψ_semi : ∀ z ∈ ball (0 : ℂ) 1, ψ (g z) = T (ψ z) := fun z hz ↦ by
      dsimp only [ψ]
      rw [cowenProj_apply_g hV hmaps hz, ← hτ]
      exact he'_shift (cowenProj hV z)
    have hψV_eq : ψ '' V = (UpperHalfPlane.coe ∘ e') '' Set.range (cowenIncl g V 0) := by
      ext w; constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨cowenIncl g V 0 ⟨z, hz⟩, mem_range_self _, ?_⟩
        dsimp only [ψ, Function.comp_apply]
        rw [cowenProj_eq_of_mem hV (hV.isAbsorbingDomain.subset hz) (n := 0) hz]
        rfl
      · rintro ⟨_, ⟨⟨z, hz⟩, rfl⟩, rfl⟩
        refine ⟨z, hz, ?_⟩
        dsimp only [ψ, Function.comp_apply]
        rw [cowenProj_eq_of_mem hV (hV.isAbsorbingDomain.subset hz) (n := 0) hz]
        rfl
    have hψV_open : IsOpen (ψ '' V) :=
      TauCeti.isOpen_image_of_differentiableOn_of_injOn hVo
        (hψ_diff.mono hV.isAbsorbingDomain.subset) hψ_inj
    have hψV_conn : IsConnected (ψ '' V) :=
      hV.isAbsorbingDomain.isConnected.image ψ
        (hψ_diff.continuousOn.mono hV.isAbsorbingDomain.subset)
    have hψV_sc : IsSimplyConnected (ψ '' V) :=
      TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn hVo hV.isSimplyConnected
        (hψ_diff.mono hV.isAbsorbingDomain.subset) hψ_inj
    have hψV_abs : ∀ K : Set ℂ, IsCompact K → K ⊆ UpperHalfPlane.upperHalfPlaneSet →
        ∃ n : ℕ, MapsTo (T^[n]) K (ψ '' V) := fun K hKc hKU ↦ by
      let K_H : Set ℍ := UpperHalfPlane.coe ⁻¹' K
      have hK_H_comp : IsCompact K_H := by
        rw [UpperHalfPlane.isEmbedding_coe.isCompact_iff]
        have himg : UpperHalfPlane.coe '' K_H = K := by
          ext w
          constructor
          · rintro ⟨u, hu, rfl⟩; exact hu
          · intro hw; exact ⟨⟨w, hKU hw⟩, hw, rfl⟩
        rwa [himg]
      obtain ⟨N, hN⟩ := hcov_incl (e'.symm '' K_H) (hK_H_comp.image e'.symm.continuous)
      refine ⟨N, fun w hw ↦ ?_⟩
      let w_H : ℍ := ⟨w, hKU hw⟩
      obtain ⟨y, hy⟩ := hN (mem_image_of_mem e'.symm (show w_H ∈ K_H from hw))
      have hq_eq : e'.symm w_H = cowenIncl g V N y := hy.symm
      have hτ_it : ∀ m : ℕ, ∀ q : CowenLimit g V, (e' (τ^[m] q) : ℂ) = T^[m] (e' q : ℂ) := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ih => intro q; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            he'_shift, ih]
      have hw_it : T^[N] w = (e' (τ^[N] (e'.symm w_H)) : ℂ) := by
        simpa [w_H] using (hτ_it N (e'.symm w_H)).symm
      have hτ_N : τ^[N] (cowenIncl g V N y) = cowenIncl g V 0 y := by
        rw [hτ_it_incl N y]
        simpa using (cowenIncl_eq_of_le hmapsV (Nat.zero_le N) y).symm
      rw [hw_it, hq_eq, hτ_N, hψV_eq]
      exact mem_image_of_mem (UpperHalfPlane.coe ∘ e') (mem_range_self _)
    rw [hasCowenModelFor_iff]
    refine ⟨hV, ψ, hψ_diff, hψ_maps, hψ_inj, ?_, hψ_semi⟩
    rw [isFundamentalSet_iff, isAbsorbingDomain_iff]
    refine ⟨⟨hψV_open, hψV_conn, (Set.image_mono hV.isAbsorbingDomain.subset).trans
        hψ_maps.image_subset, fun _ hw ↦ ?_, hψV_abs⟩, hψV_sc,
      hT_inj.mono ((Set.image_mono hV.isAbsorbingDomain.subset).trans hψ_maps.image_subset)⟩
    obtain ⟨z, hz, rfl⟩ := hw
    rw [← hψ_semi z (hV.isAbsorbingDomain.subset hz)]
    exact mem_image_of_mem ψ (hmapsV hz)
  rcases exists_conj_normalForm_of_biholomorph_uhp T_H hT_H_nofix with
    ⟨K_bih, l, hl, hconj⟩ | ⟨K_bih, s, hs, hconj⟩
  · left
    let e' : CowenLimit g V ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ := e.trans K_bih
    have he'_shift : ∀ q : CowenLimit g V, (e' (τ q) : ℂ) = (l : ℂ) * (e' q : ℂ) := fun q ↦ by
      have hc := hconj (e' q)
      simpa [e', T_H] using hc
    exact ⟨l, hl, buildModel e' (fun w ↦ (l : ℂ) * w)
      (fun _ _ _ _ h ↦ mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith)) h) he'_shift⟩
  · right
    let e' : CowenLimit g V ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ := e.trans K_bih
    have he'_shift : ∀ q : CowenLimit g V, (e' (τ q) : ℂ) = (e' q : ℂ) + (s : ℂ) := fun q ↦ by
      have hc := hconj (e' q)
      simpa [e', T_H] using hc
    exact ⟨s, hs, buildModel e' (fun w ↦ w + (s : ℂ))
      (fun _ _ _ _ h ↦ add_right_cancel h) he'_shift⟩

/-- **Cowen Model from Any Fundamental Set**: every holomorphic self-map `g` of
`Metric.ball (0 : ℂ) 1` with boundary Denjoy–Wolff point `p ∈ sphere 0 1` admits a doubly
parabolic, hyperbolic, or simply parabolic Cowen model on every fundamental set `V` of `g` in
`ball 0 1`. -/
theorem hasCowenModelFor_of_isFundamentalSet {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {p : ℂ} (hp : p ∈ sphere (0 : ℂ) 1)
    (hconv : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n : ℕ ↦ g^[n] z) atTop (𝓝 p))
    {V : Set ℂ} (hV : IsFundamentalSet g (ball (0 : ℂ) 1) V) :
    HasCowenModelFor g V Set.univ (· + 1) ∨
      (∃ l : ℝ, 1 < l ∧
        HasCowenModelFor g V UpperHalfPlane.upperHalfPlaneSet (fun w ↦ (l : ℂ) * w)) ∨
      (∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        HasCowenModelFor g V UpperHalfPlane.upperHalfPlaneSet (fun w ↦ w + (s : ℂ))) := by
  have hnofix : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ z := fun z hz hgz ↦ by
    have hpeq : z = p := tendsto_nhds_unique
      (tendsto_const_nhds.congr fun n ↦ (Function.IsFixedPt.iterate hgz n).symm) (hconv z hz)
    have hnorm := mem_ball_zero_iff.mp hz
    rw [hpeq, mem_sphere_zero_iff_norm.mp hp] at hnorm
    exact lt_irrefl 1 hnorm
  have hVo := hV.isAbsorbingDomain.isOpen
  have hmapsV := hV.isAbsorbingDomain.mapsTo
  have hinjV := hV.injOn
  have hgV := hg.mono hV.isAbsorbingDomain.subset
  have : Nonempty ↥V := hV.isAbsorbingDomain.nonempty.to_subtype
  let _ := hVo.isOpenEmbedding_subtypeVal.singletonChartedSpace
  have := hVo.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓘(ℂ)) (n := ω)
  let _ := TauCeti.chartedSpaceOfIsOpenEmbedding (H := ℂ) (U := fun _ : ℕ ↦ ↥V)
    (φ := cowenIncl g V) (isOpenEmbedding_cowenIncl hgV hVo hmapsV hinjV)
    (fun q ↦ let ⟨⟨n, x⟩, hx⟩ := Quotient.exists_rep q; ⟨n, x, hx⟩)
  have hman := TauCeti.isManifold_chartedSpaceOfIsOpenEmbedding (I := 𝓘(ℂ)) (n := ω)
    (U := fun _ : ℕ ↦ ↥V) (φ := cowenIncl g V)
    (isOpenEmbedding_cowenIncl hgV hVo hmapsV hinjV)
    (fun q ↦ let ⟨⟨n, x⟩, hx⟩ := Quotient.exists_rep q; ⟨n, x, hx⟩)
    (cowenLimit_deck hg hV)
  have : T2Space (CowenLimit g V) := cowenLimit_t2 hgV hVo hmapsV hinjV
  have : SecondCountableTopology (CowenLimit g V) :=
    cowenLimit_secondCountable hgV hVo hmapsV hinjV
  have hsc := cowenLimit_simplyConnected hg hV
  have hnc := cowenLimit_not_compact hg hV
  let τ : CowenLimit g V ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CowenLimit g V :=
    { toEquiv := cowenShiftEquiv g hmapsV
      contMDiff_toFun := by
        rw [TauCeti.contMDiff_iff_chartedSpaceOfIsOpenEmbedding (I := 𝓘(ℂ)) (n := ω)
          (U := fun _ : ℕ ↦ ↥V) (φ := cowenIncl g V)
          (isOpenEmbedding_cowenIncl hgV hVo hmapsV hinjV)
          (fun q ↦ let ⟨⟨n, x⟩, hx⟩ := Quotient.exists_rep q; ⟨n, x, hx⟩)
          (cowenLimit_deck hg hV)]
        intro n
        have hι : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (cowenIncl g V n) :=
          TauCeti.contMDiff_chartedSpaceOfIsOpenEmbedding (I := 𝓘(ℂ)) (n := ω)
            (U := fun _ : ℕ ↦ ↥V) (φ := cowenIncl g V)
            (isOpenEmbedding_cowenIncl hgV hVo hmapsV hinjV)
            (fun q ↦ let ⟨⟨m, x⟩, hx⟩ := Quotient.exists_rep q; ⟨m, x, hx⟩)
            (cowenLimit_deck hg hV) n
        have hg_md : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω
            (fun z : ↥V ↦ (⟨g z.val, hmapsV z.property⟩ : ↥V)) := fun z ↦
          contMDiffAt_sub_ball_of_differentiableOn hVo hVo hgV hmapsV z.property (fun _ _ ↦ rfl)
        exact hι.comp hg_md
      contMDiff_invFun := by
        rw [TauCeti.contMDiff_iff_chartedSpaceOfIsOpenEmbedding (I := 𝓘(ℂ)) (n := ω)
          (U := fun _ : ℕ ↦ ↥V) (φ := cowenIncl g V)
          (isOpenEmbedding_cowenIncl hgV hVo hmapsV hinjV)
          (fun q ↦ let ⟨⟨n, x⟩, hx⟩ := Quotient.exists_rep q; ⟨n, x, hx⟩)
          (cowenLimit_deck hg hV)]
        intro n
        exact TauCeti.contMDiff_chartedSpaceOfIsOpenEmbedding (I := 𝓘(ℂ)) (n := ω)
          (U := fun _ : ℕ ↦ ↥V) (φ := cowenIncl g V)
          (isOpenEmbedding_cowenIncl hgV hVo hmapsV hinjV)
          (fun q ↦ let ⟨⟨m, x⟩, hx⟩ := Quotient.exists_rep q; ⟨m, x, hx⟩)
          (cowenLimit_deck hg hV) (n + 1) }
  have hτ_it_incl : ∀ (N : ℕ) (x : ↥V),
      τ^[N] (cowenIncl g V N x) = cowenIncl g V N ⟨g^[N] x.val, hmapsV.iterate N x.property⟩ :=
    fun N x ↦ by
      have hstep : ∀ m : ℕ, ∀ y : ↥V,
          τ^[m] (cowenIncl g V N y) =
              cowenIncl g V N ⟨g^[m] y.val, hmapsV.iterate m y.property⟩ := by
        intro m; induction m with
        | zero => intro y; rfl
        | succ m ihm =>
          intro y
          rw [Function.iterate_succ_apply', ihm y]
          apply congrArg (cowenIncl g V N)
          exact Subtype.ext (Function.iterate_succ_apply' g m y.val).symm
      exact hstep N x
  have hcov_incl : ∀ (K : Set (CowenLimit g V)), IsCompact K →
      ∃ N : ℕ, K ⊆ Set.range (cowenIncl g V N) := fun K hKc ↦ by
    have hφ := isOpenEmbedding_cowenIncl hgV hVo hmapsV hinjV
    have hcov : K ⊆ ⋃ n : ℕ, Set.range (cowenIncl g V n) := by
      intro q _
      obtain ⟨⟨n, y⟩, rfl⟩ := Quotient.exists_rep q
      exact Set.mem_iUnion.mpr ⟨n, mem_range_self y⟩
    obtain ⟨s, hs⟩ := hKc.elim_finite_subcover (fun n ↦ Set.range (cowenIncl g V n))
      (fun n ↦ (hφ n).isOpen_range) hcov
    let N : ℕ := s.sup id
    refine ⟨N, hs.trans (Set.iUnion₂_subset fun n hn _ hz ↦ ?_)⟩
    obtain ⟨y, rfl⟩ := hz
    have hle : n ≤ N := Finset.le_sup (f := id) hn
    exact ⟨⟨g^[N - n] y.val, hmapsV.iterate (N - n) y.property⟩,
      (cowenIncl_eq_of_le hmapsV hle y).symm⟩
  rcases noncompact_uniformization_complex_or_upperHalfPlane (CowenLimit g V) hsc hnc with
    hC | hH
  · obtain ⟨e⟩ := hC
    exact Or.inl (hasCowenModelFor_ball_of_biholomorph_complex hmaps hV hnofix τ (fun _ ↦ rfl)
      (fun z₀ hz₀ ↦ contMDiffOn_cowenProj_at hg hmaps hV hz₀) hτ_it_incl hcov_incl e)
  · obtain ⟨e⟩ := hH
    exact Or.inr (hasCowenModelFor_ball_of_biholomorph_uhp hmaps hV hnofix τ (fun _ ↦ rfl)
      (fun z₀ hz₀ ↦ contMDiffOn_cowenProj_at hg hmaps hV hz₀) hτ_it_incl hcov_incl e)

end Complex
