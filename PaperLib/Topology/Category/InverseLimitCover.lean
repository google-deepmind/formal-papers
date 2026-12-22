module

public import PaperLib.Topology.Category.DirectedInverseLimit
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Real.Cardinality

/-!
# Directed Inverse Limit Projections and Open-Cover Refinements

This module proves surjectivity of coordinate projections for surjective compact Hausdorff
directed inverse systems, establishes Goodwyn's open-cover preimage refinement lemma
(Goodwyn 1971, Lemma 3) for directed inverse limits of compact Hausdorff spaces, and gives
Waterhouse's non-Hausdorff counterexample showing that the Hausdorff hypothesis cannot be omitted.

## Main declarations

* `Topology.DirectedInverseLimit.self_eq_id_of_surjective`: in a composable inverse system, any
  surjective self-bonding map $f_{\gamma \le \gamma}$ equals the identity.
* `Topology.DirectedInverseLimit.surjective_proj`: every coordinate projection $\pi_\gamma$ of a
  continuous composable inverse system of compact Hausdorff spaces over a directed preorder with
  surjective bonding maps is surjective.
* `Topology.DirectedInverseLimit.exists_openCover_preimage_refinement`,
  `Topology.DirectedInverseLimit.exists_openCover_preimage_refinement_of_nonempty`,
  `Topology.DirectedInverseLimit.exists_openCover_preimage_refinement_of_surjective`,
  `Topology.DirectedInverseLimit.exists_openCover_preimage_refinement_finset`, and
  `Topology.DirectedInverseLimit.exists_openCover_preimage_refinement_finset_of_surjective`:
  Goodwyn's open-cover preimage refinement theorem, lifting any open cover of
  $\varprojlim_{\gamma \in \Gamma} P_\gamma$ to a finite open cover of a single stage $P_\gamma$.
* `Topology.DirectedInverseLimit.exists_not_surjective_proj_non_t2`: Waterhouse's non-Hausdorff
  counterexample on $\Gamma = \mathrm{Finset}(\mathbb{R})$ and
  $P_F = (F \hookrightarrow \mathbb{N})$ with the indiscrete topology, showing that dropping
  $T_2$ allows surjective continuous functorial bonding maps between nonempty compact spaces whose
  inverse limit is empty.

## References

* Mauricio Achigar, *Abstract entropy and expansiveness*, arXiv:2203.10394 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace Topology.DirectedInverseLimit

section SurjectiveProj

/-- In a composable inverse system over a preorder, if a self-bonding map
$f_{\gamma \le \gamma} \colon P_\gamma \to P_\gamma$ is surjective, then it equals the
identity on $P_\gamma$. -/
theorem self_eq_id_of_surjective {Γ : Type*} [Preorder Γ] {P : Γ → Type*}
    {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}
    (hf_comp : ∀ ⦃γ₁ γ₂ γ₃ : Γ⦄ (h₁₂ : γ₁ ≤ γ₂) (h₂₃ : γ₂ ≤ γ₃) (x : P γ₃),
      f (h₁₂.trans h₂₃) x = f h₁₂ (f h₂₃ x))
    {γ : Γ} (hf_surj : Function.Surjective (f (le_refl γ))) (x : P γ) :
    f le_rfl x = x := by
  obtain ⟨y, hy⟩ := hf_surj x
  rw [← hy, ← hf_comp le_rfl le_rfl y]

/-- Every coordinate projection $\pi_\gamma \colon \varprojlim_{\delta \in \Gamma} P_\delta \to
P_\gamma$ of a continuous composable inverse system of compact Hausdorff spaces over a directed
preorder with surjective bonding maps is surjective. Neither nonemptiness of $\Gamma$, nonemptiness
of $P_\gamma$, nor the identity axiom $f_{\gamma \le \gamma} = \mathrm{id}$ is assumed. -/
theorem surjective_proj {Γ : Type*} [Preorder Γ] [IsDirected Γ (· ≤ ·)]
    {P : Γ → Type*} [∀ γ, TopologicalSpace (P γ)] [∀ γ, CompactSpace (P γ)]
    [∀ γ, T2Space (P γ)]
    {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}
    (hf_comp : ∀ ⦃γ₁ γ₂ γ₃ : Γ⦄ (h₁₂ : γ₁ ≤ γ₂) (h₂₃ : γ₂ ≤ γ₃) (x : P γ₃),
      f (h₁₂.trans h₂₃) x = f h₁₂ (f h₂₃ x))
    (hf_cont : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (f h))
    (hf_surj : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Function.Surjective (f h))
    (γ : Γ) : Function.Surjective (proj (P := P) (f := f) γ) := by
  intro y₀
  let Γ' : Set Γ := {γ' : Γ | γ ≤ γ'}
  have h_cof : ∀ δ : Γ, ∃ γ' ∈ Γ', δ ≤ γ' := fun δ ↦ by
    obtain ⟨γ', hδ, hγ⟩ := directed_of (· ≤ ·) δ γ
    exact ⟨γ', hγ, hδ⟩
  have instDir : IsDirected Γ' (· ≤ ·) :=
    ⟨fun a b ↦
      let ⟨c, hac, hbc⟩ := directed_of (· ≤ ·) a.val b.val
      ⟨⟨c, a.property.trans hac⟩, hac, hbc⟩⟩
  let Q : Γ' → Type _ := fun γ' ↦ {x : P γ'.val | f γ'.property x = y₀}
  have instComp : ∀ γ' : Γ', CompactSpace (Q γ') := fun γ' ↦
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage (hf_cont γ'.property)).isCompact
  have instNe : ∀ γ' : Γ', Nonempty (Q γ') := fun γ' ↦
    let ⟨x, hx⟩ := hf_surj γ'.property y₀
    ⟨⟨x, hx⟩⟩
  let g : ∀ ⦃γ'₁ γ'₂ : Γ'⦄, γ'₁ ≤ γ'₂ → Q γ'₂ → Q γ'₁ := fun ⦃γ'₁ _⦄ h x ↦
    ⟨f h x.val, show f γ'₁.property (f h x.val) =
        y₀ by rw [← hf_comp γ'₁.property h x.val]; exact x.property⟩
  have hg_id : ∀ (γ' : Γ') (x : Q γ'), g le_rfl x = x := fun γ' x ↦
    Subtype.ext (self_eq_id_of_surjective hf_comp (hf_surj (le_refl γ'.val)) x.val)
  have hg_comp : ∀ ⦃γ'₁ γ'₂ γ'₃ : Γ'⦄ (h₁₂ : γ'₁ ≤ γ'₂) (h₂₃ : γ'₂ ≤ γ'₃) (x : Q γ'₃),
      g (h₁₂.trans h₂₃) x = g h₁₂ (g h₂₃ x) := fun _ _ _ h₁₂ h₂₃ x ↦
    Subtype.ext (hf_comp h₁₂ h₂₃ x.val)
  have hg_cont : ∀ ⦃γ'₁ γ'₂ : Γ'⦄ (h : γ'₁ ≤ γ'₂), Continuous (g h) := fun _ _ h ↦
    ((hf_cont h).comp continuous_subtypeVal).subtype_mk _
  obtain ⟨z⟩ := Topology.nonempty_directedInverseLimit hg_id hg_comp hg_cont
  let y : DirectedInverseLimit (fun γ' : Γ' ↦ P γ'.val) (fun _ _ h ↦ f h) :=
    ⟨fun γ' ↦ (z.val γ').val, fun _ _ h ↦ congrArg Subtype.val (z.bond h)⟩
  refine ⟨cofinalExtend h_cof hf_comp y, ?_⟩
  let γ'₀ : Γ' := ⟨γ, le_rfl⟩
  rw [proj_apply]
  change (cofinalExtend h_cof hf_comp y).val γ'₀.val = y₀
  rw [cofinalExtend_apply_coe h_cof hf_comp y γ'₀]
  calc
    (z.val γ'₀).val = f (le_rfl : γ ≤ γ) (z.val γ'₀).val :=
      (self_eq_id_of_surjective hf_comp (hf_surj (le_refl γ)) (z.val γ'₀).val).symm
    _ = y₀ := (z.val γ'₀).property

end SurjectiveProj

section OpenCoverRefinement

/-- Each point of a directed inverse limit covered by `𝒰` lies in a finite-coordinate cylinder
open set contained in some member of `𝒰`. -/
private lemma exists_cylinder_subset_cover
    {Γ : Type*} [Preorder Γ] {P : Γ → Type*} [∀ γ, TopologicalSpace (P γ)]
    {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}
    {𝒰 : Set (Set (DirectedInverseLimit P f))}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cover : ⋃₀ 𝒰 = Set.univ)
    (x : DirectedInverseLimit P f) :
    ∃ (U : Set (DirectedInverseLimit P f)) (I : Finset Γ) (u : ∀ γ, Set (P γ)),
      U ∈ 𝒰 ∧ (∀ δ ∈ I, IsOpen (u δ) ∧ x.val δ ∈ u δ) ∧
        Subtype.val ⁻¹' ((I : Set Γ).pi u) ⊆ U := by
  have hx_univ : x ∈ (Set.univ : Set (DirectedInverseLimit P f)) := Set.mem_univ x
  rw [← h𝒰_cover] at hx_univ
  obtain ⟨U, hU, hxU⟩ := hx_univ
  obtain ⟨W, hW_open, hWU⟩ := isInducing_val.isOpen_iff.mp (h𝒰_open U hU)
  have hxW : x.val ∈ W := by rw [← hWU] at hxU; exact hxU
  obtain ⟨I, u, hu_open, hu_sub⟩ := isOpen_pi_iff.mp hW_open x.val hxW
  have hsub : Subtype.val ⁻¹' ((I : Set Γ).pi u) ⊆ U := by
    rw [← hWU]
    exact Set.preimage_mono hu_sub
  exact ⟨U, I, u, hU, hu_open, hsub⟩

/-- **Goodwyn's Open-Cover Preimage Refinement Lemma** (Goodwyn 1971, Lemma 3): for any nonempty
directed inverse limit $\varprojlim_{\gamma \in \Gamma} P_\gamma$ of compact Hausdorff spaces with
continuous bonding maps over a nonempty directed preorder $\Gamma$, every open cover $\mathcal{U}$
of $\varprojlim_{\gamma \in \Gamma} P_\gamma$ admits an index $\gamma \in \Gamma$ and a finite
open cover $\alpha$ of $P_\gamma$ whose $\pi_\gamma$-preimages refine $\mathcal{U}$. Neither
composability, the identity law, nor surjectivity of bonding maps is required. -/
theorem exists_openCover_preimage_refinement
    {Γ : Type*} [Preorder Γ] [IsDirected Γ (· ≤ ·)] [Nonempty Γ]
    {P : Γ → Type*} [∀ γ, TopologicalSpace (P γ)] [∀ γ, CompactSpace (P γ)]
    [∀ γ, T2Space (P γ)]
    {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}
    (hf_cont : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (f h))
    (hne : Nonempty (DirectedInverseLimit P f))
    {𝒰 : Set (Set (DirectedInverseLimit P f))}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cover : ⋃₀ 𝒰 = Set.univ) :
    ∃ (γ : Γ) (α : Finset (Set (P γ))),
      (∀ V ∈ α, IsOpen V) ∧ (⋃ V ∈ α, V) = Set.univ ∧
        ∀ V ∈ α, ∃ U ∈ 𝒰, (proj (P := P) (f := f) γ) ⁻¹' V ⊆ U := by
  classical
  have instCompact : CompactSpace (DirectedInverseLimit P f) :=
    compactSpace_directedInverseLimit hf_cont
  choose Ux Ix ux hUx_mem hux_prop hsub using
    exists_cylinder_subset_cover h𝒰_open h𝒰_cover
  let B : DirectedInverseLimit P f → Set (DirectedInverseLimit P f) :=
    fun x ↦ Subtype.val ⁻¹' ((Ix x : Set Γ).pi (ux x))
  have hB_open : ∀ x, IsOpen (B x) := fun x ↦
    (isOpen_set_pi (Ix x).finite_toSet fun δ hδ ↦ (hux_prop x δ hδ).1).preimage
      continuous_subtypeVal
  have hB_cover : Set.univ ⊆ ⋃ x, B x := fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, fun δ hδ ↦ (hux_prop x δ hδ).2⟩
  obtain ⟨S, hS_cover⟩ := isCompact_univ.elim_finite_subcover B hB_open hB_cover
  obtain ⟨γ, hγ⟩ := Finset.exists_le (S.biUnion Ix)
  let W : S → Set (P γ) := fun x ↦
    ⋂ δ : Ix x.val,
      f (hγ δ.val (Finset.mem_biUnion.mpr ⟨x.val, x.property, δ.property⟩)) ⁻¹' (ux x.val δ.val)
  have hW_open : ∀ x : S, IsOpen (W x) := fun x ↦
    isOpen_iInter_of_finite fun δ ↦ (hux_prop x.val δ.val δ.property).1.preimage (hf_cont _)
  have hW_ref : ∀ x : S, (proj (P := P) (f := f) γ) ⁻¹' (W x) ⊆ Ux x.val := by
    intro x y hy
    refine hsub x.val fun δ hδ ↦ ?_
    have hyδ := Set.mem_iInter.mp hy ⟨δ, hδ⟩
    rw [Set.mem_preimage, proj_apply, y.bond] at hyδ
    exact hyδ
  let O : Set (P γ) := (Set.range (proj (P := P) (f := f) γ))ᶜ
  have hO_open : IsOpen O := by
    have hK_compact : IsCompact (Set.range (proj (P := P) (f := f) γ)) := by
      simpa using isCompact_univ.image (continuous_proj (P := P) (f := f) γ)
    exact hK_compact.isClosed.isOpen_compl
  obtain ⟨x₀⟩ := hne
  have hx₀_univ : x₀ ∈ (Set.univ : Set (DirectedInverseLimit P f)) := Set.mem_univ x₀
  rw [← h𝒰_cover] at hx₀_univ
  obtain ⟨U₀, hU₀, _⟩ := hx₀_univ
  refine ⟨γ, insert O (S.attach.image W), ?_, ?_, ?_⟩
  · intro V hV
    rcases Finset.mem_insert.mp hV with rfl | hV_img
    · exact hO_open
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hV_img
      exact hW_open x
  · refine Set.eq_univ_iff_forall.mpr fun p ↦ Set.mem_iUnion₂.mpr ?_
    by_cases hp : p ∈ Set.range (proj (P := P) (f := f) γ)
    · obtain ⟨y, rfl⟩ := hp
      obtain ⟨x, hxS, hyB⟩ := Set.mem_iUnion₂.mp (hS_cover (Set.mem_univ y))
      refine ⟨W ⟨x, hxS⟩, Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem W (Finset.mem_attach S ⟨x, hxS⟩)), ?_⟩
      refine Set.mem_iInter.mpr fun δ ↦ ?_
      rw [Set.mem_preimage, proj_apply, y.bond]
      exact hyB δ.val δ.property
    · exact ⟨O, Finset.mem_insert_self O _, hp⟩
  · intro V hV
    rcases Finset.mem_insert.mp hV with rfl | hV_img
    · refine ⟨U₀, hU₀, fun y hy ↦ False.elim ?_⟩
      exact hy ⟨y, rfl⟩
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hV_img
      exact ⟨Ux x.val, hUx_mem x.val, hW_ref x⟩

/-- Goodwyn's open-cover preimage refinement lemma for a continuous functorial inverse system of
nonempty compact Hausdorff spaces over a nonempty directed preorder. -/
theorem exists_openCover_preimage_refinement_of_nonempty
    {Γ : Type*} [Preorder Γ] [IsDirected Γ (· ≤ ·)] [Nonempty Γ]
    {P : Γ → Type*} [∀ γ, TopologicalSpace (P γ)] [∀ γ, CompactSpace (P γ)]
    [∀ γ, T2Space (P γ)] [∀ γ, Nonempty (P γ)]
    {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}
    (hf_id : ∀ (γ : Γ) (x : P γ), f le_rfl x = x)
    (hf_comp : ∀ ⦃γ₁ γ₂ γ₃ : Γ⦄ (h₁₂ : γ₁ ≤ γ₂) (h₂₃ : γ₂ ≤ γ₃) (x : P γ₃),
      f (h₁₂.trans h₂₃) x = f h₁₂ (f h₂₃ x))
    (hf_cont : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (f h))
    {𝒰 : Set (Set (DirectedInverseLimit P f))}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cover : ⋃₀ 𝒰 = Set.univ) :
    ∃ (γ : Γ) (α : Finset (Set (P γ))),
      (∀ V ∈ α, IsOpen V) ∧ (⋃ V ∈ α, V) = Set.univ ∧
        ∀ V ∈ α, ∃ U ∈ 𝒰, (proj (P := P) (f := f) γ) ⁻¹' V ⊆ U :=
  exists_openCover_preimage_refinement hf_cont
    (nonempty_directedInverseLimit hf_id hf_comp hf_cont) h𝒰_open h𝒰_cover

/-- Goodwyn's open-cover preimage refinement lemma for a continuous composable inverse system of
compact Hausdorff spaces with surjective bonding maps over a nonempty directed preorder (requiring
no prior nonemptiness hypothesis on the limit or fibres; when the limit is empty, `surjective_proj`
yields an empty fibre with empty cover `α = ∅`). -/
theorem exists_openCover_preimage_refinement_of_surjective
    {Γ : Type*} [Preorder Γ] [IsDirected Γ (· ≤ ·)] [Nonempty Γ]
    {P : Γ → Type*} [∀ γ, TopologicalSpace (P γ)] [∀ γ, CompactSpace (P γ)]
    [∀ γ, T2Space (P γ)]
    {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}
    (hf_comp : ∀ ⦃γ₁ γ₂ γ₃ : Γ⦄ (h₁₂ : γ₁ ≤ γ₂) (h₂₃ : γ₂ ≤ γ₃) (x : P γ₃),
      f (h₁₂.trans h₂₃) x = f h₁₂ (f h₂₃ x))
    (hf_cont : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (f h))
    (hf_surj : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Function.Surjective (f h))
    {𝒰 : Set (Set (DirectedInverseLimit P f))}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cover : ⋃₀ 𝒰 = Set.univ) :
    ∃ (γ : Γ) (α : Finset (Set (P γ))),
      (∀ V ∈ α, IsOpen V) ∧ (⋃ V ∈ α, V) = Set.univ ∧
        ∀ V ∈ α, ∃ U ∈ 𝒰, (proj (P := P) (f := f) γ) ⁻¹' V ⊆ U := by
  by_cases hne : Nonempty (DirectedInverseLimit P f)
  · exact exists_openCover_preimage_refinement hf_cont hne h𝒰_open h𝒰_cover
  · obtain ⟨γ⟩ := ‹Nonempty Γ›
    have hempty : IsEmpty (P γ) := ⟨fun y ↦ by
      obtain ⟨x, _⟩ := surjective_proj hf_comp hf_cont hf_surj γ y
      exact hne ⟨x⟩⟩
    refine ⟨γ, ∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h), ?_,
      fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    ext y
    exact (hempty.false y).elim

/-- Finite-cover (`Finset`) input variant of
`Topology.DirectedInverseLimit.exists_openCover_preimage_refinement`. -/
theorem exists_openCover_preimage_refinement_finset
    {Γ : Type*} [Preorder Γ] [IsDirected Γ (· ≤ ·)] [Nonempty Γ]
    {P : Γ → Type*} [∀ γ, TopologicalSpace (P γ)] [∀ γ, CompactSpace (P γ)]
    [∀ γ, T2Space (P γ)]
    {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}
    (hf_cont : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (f h))
    (hne : Nonempty (DirectedInverseLimit P f))
    {𝒰 : Finset (Set (DirectedInverseLimit P f))}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cover : (⋃ U ∈ 𝒰, U) = Set.univ) :
    ∃ (γ : Γ) (α : Finset (Set (P γ))),
      (∀ V ∈ α, IsOpen V) ∧ (⋃ V ∈ α, V) = Set.univ ∧
        ∀ V ∈ α, ∃ U ∈ 𝒰, (proj (P := P) (f := f) γ) ⁻¹' V ⊆ U := by
  simpa only [Finset.mem_coe, Set.sUnion_eq_biUnion] using
    exists_openCover_preimage_refinement hf_cont hne
      (𝒰 := (𝒰 : Set (Set (DirectedInverseLimit P f))))
      (fun U hU ↦ h𝒰_open U (Finset.mem_coe.mp hU))
      (by simpa only [Set.sUnion_eq_biUnion, Finset.mem_coe] using h𝒰_cover)

/-- Finite-cover (`Finset`) input variant of
`Topology.DirectedInverseLimit.exists_openCover_preimage_refinement_of_surjective`. -/
theorem exists_openCover_preimage_refinement_finset_of_surjective
    {Γ : Type*} [Preorder Γ] [IsDirected Γ (· ≤ ·)] [Nonempty Γ]
    {P : Γ → Type*} [∀ γ, TopologicalSpace (P γ)] [∀ γ, CompactSpace (P γ)]
    [∀ γ, T2Space (P γ)]
    {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}
    (hf_comp : ∀ ⦃γ₁ γ₂ γ₃ : Γ⦄ (h₁₂ : γ₁ ≤ γ₂) (h₂₃ : γ₂ ≤ γ₃) (x : P γ₃),
      f (h₁₂.trans h₂₃) x = f h₁₂ (f h₂₃ x))
    (hf_cont : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (f h))
    (hf_surj : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Function.Surjective (f h))
    {𝒰 : Finset (Set (DirectedInverseLimit P f))}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cover : (⋃ U ∈ 𝒰, U) = Set.univ) :
    ∃ (γ : Γ) (α : Finset (Set (P γ))),
      (∀ V ∈ α, IsOpen V) ∧ (⋃ V ∈ α, V) = Set.univ ∧
        ∀ V ∈ α, ∃ U ∈ 𝒰, (proj (P := P) (f := f) γ) ⁻¹' V ⊆ U := by
  simpa only [Finset.mem_coe, Set.sUnion_eq_biUnion] using
    exists_openCover_preimage_refinement_of_surjective hf_comp hf_cont hf_surj
      (𝒰 := (𝒰 : Set (Set (DirectedInverseLimit P f))))
      (fun U hU ↦ h𝒰_open U (Finset.mem_coe.mp hU))
      (by simpa only [Set.sUnion_eq_biUnion, Finset.mem_coe] using h𝒰_cover)

end OpenCoverRefinement

section Counterexample

/-- **Waterhouse's Non-Hausdorff Counterexample** (Waterhouse 1972): for the directed
poset $\Gamma = (\mathrm{Finset}(\mathbb{R}), \subseteq)$ and spaces
$P_F = (F \hookrightarrow \mathbb{N})$ equipped with the indiscrete topology $\top$, every $P_F$
is nonempty and compact, and the restriction bonding maps form a continuous functorial inverse
system of surjections; yet $\varprojlim_{F \in \mathrm{Finset}(\mathbb{R})} P_F$ is empty (because
any coherent thread would inject $\mathbb{R}$ into $\mathbb{N}$) and coordinate projections fail
to be surjective. Thus the Hausdorff assumption in `surjective_proj` and
`nonempty_directedInverseLimit` cannot be dropped. -/
theorem exists_not_surjective_proj_non_t2 :
    IsDirected (Finset ℝ) (· ≤ ·) ∧
    Nonempty (Finset ℝ) ∧
    ∃ (f : ∀ ⦃F₁ F₂ : Finset ℝ⦄, F₁ ≤ F₂ → (F₂ ↪ ℕ) → (F₁ ↪ ℕ)),
      (∀ F : Finset ℝ, @CompactSpace (F ↪ ℕ) ⊤) ∧
      (∀ F : Finset ℝ, Nonempty (F ↪ ℕ)) ∧
      (∀ (F : Finset ℝ) (e : F ↪ ℕ), f le_rfl e = e) ∧
      (∀ ⦃F₁ F₂ F₃ : Finset ℝ⦄ (h₁₂ : F₁ ≤ F₂) (h₂₃ : F₂ ≤ F₃) (e : F₃ ↪ ℕ),
        f (h₁₂.trans h₂₃) e = f h₁₂ (f h₂₃ e)) ∧
      (∀ ⦃F₁ F₂ : Finset ℝ⦄ (h : F₁ ≤ F₂),
        @Continuous (F₂ ↪ ℕ) (F₁ ↪ ℕ) ⊤ ⊤ (f h)) ∧
      (∀ ⦃F₁ F₂ : Finset ℝ⦄ (h : F₁ ≤ F₂), Function.Surjective (f h)) ∧
      IsEmpty (DirectedInverseLimit (fun F : Finset ℝ ↦ (F ↪ ℕ)) f) ∧
      ∀ F : Finset ℝ,
        ¬ Function.Surjective (proj (P := fun F : Finset ℝ ↦ (F ↪ ℕ)) (f := f) F) := by
  classical
  have hdir : IsDirected (Finset ℝ) (· ≤ ·) :=
    ⟨fun A B ↦ ⟨A ∪ B, Finset.subset_union_left, Finset.subset_union_right⟩⟩
  let P : Finset ℝ → Type := fun F ↦ (F ↪ ℕ)
  let f : ∀ ⦃F₁ F₂ : Finset ℝ⦄, F₁ ≤ F₂ → P F₂ → P F₁ := fun ⦃F₁ F₂⦄ h e ↦
    ⟨fun x ↦ e ⟨x.val, h x.property⟩, fun x y hxy ↦
      Subtype.ext (congrArg (Subtype.val : F₂ → ℝ) (e.injective hxy))⟩
  have hcomp : ∀ F : Finset ℝ, @CompactSpace (P F) ⊤ := by
    intro F
    let instTop : TopologicalSpace (P F) := ⊤
    refine ⟨isCompact_of_finite_subcover fun U hUo hU ↦ ?_⟩
    by_cases hne : Nonempty (P F)
    · obtain ⟨e⟩ := hne
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU (Set.mem_univ e))
      refine ⟨{i}, fun y _ ↦ Set.mem_iUnion₂.mpr ⟨i, Finset.mem_singleton_self i, ?_⟩⟩
      rcases (TopologicalSpace.isOpen_top_iff _).mp (hUo i) with hbot | huniv
      · exfalso; rw [hbot] at hi; exact hi
      · rw [huniv]; trivial
    · refine ⟨∅, fun y _ ↦ False.elim (hne ⟨y⟩)⟩
  have hne : ∀ F : Finset ℝ, Nonempty (P F) := fun F ↦
    ⟨(Fintype.equivFin F).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩⟩
  have hf_id : ∀ (F : Finset ℝ) (e : P F), f le_rfl e = e := fun _ _ ↦ by
    ext _; rfl
  have hf_comp : ∀ ⦃F₁ F₂ F₃ : Finset ℝ⦄ (h₁₂ : F₁ ≤ F₂) (h₂₃ : F₂ ≤ F₃) (e : P F₃),
      f (h₁₂.trans h₂₃) e = f h₁₂ (f h₂₃ e) := fun _ _ _ _ _ _ ↦ by
    ext _; rfl
  have hf_cont : ∀ ⦃F₁ F₂ : Finset ℝ⦄ (h : F₁ ≤ F₂), @Continuous (P F₂) (P F₁) ⊤ ⊤ (f h) :=
    fun _ _ _ ↦ continuous_top
  have hf_surj : ∀ ⦃F₁ F₂ : Finset ℝ⦄ (h : F₁ ≤ F₂), Function.Surjective (f h) := by
    intro F₁ F₂ h e₁
    let M : ℕ := (F₁.attach.image e₁).sup id + 1
    have hltM : ∀ x : F₁, e₁ x < M := fun x ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem e₁ (F₁.mem_attach x)))
    let ψ := Fintype.equivFin ↥(F₂ \ F₁)
    let raw : F₂ → ℕ := fun x ↦
      if hx : x.val ∈ F₁ then e₁ ⟨x.val, hx⟩
      else M + (ψ ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩).val
    have hraw_inj : Function.Injective raw := by
      intro x y hxy
      by_cases hx : x.val ∈ F₁ <;> by_cases hy : y.val ∈ F₁
      · simp only [raw, dite_eq_left hx, dite_eq_left hy] at hxy
        exact Subtype.ext (congrArg (Subtype.val : F₁ → ℝ) (e₁.injective hxy))
      · simp only [raw, dite_eq_left hx, dite_eq_right hy] at hxy
        have h1 := hltM ⟨x.val, hx⟩
        omega
      · simp only [raw, dite_eq_right hx, dite_eq_left hy] at hxy
        have h1 := hltM ⟨y.val, hy⟩
        omega
      · simp only [raw, dite_eq_right hx, dite_eq_right hy] at hxy
        have hval : (ψ ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩).val =
            (ψ ⟨y.val, Finset.mem_sdiff.mpr ⟨y.property, hy⟩⟩).val := Nat.add_left_cancel hxy
        exact Subtype.ext (congrArg (Subtype.val : ↥(F₂ \ F₁) → ℝ) (ψ.injective (Fin.ext hval)))
    refine ⟨⟨raw, hraw_inj⟩, ?_⟩
    ext x
    exact dite_eq_left x.property
  have hempty : IsEmpty (DirectedInverseLimit P f) := by
    refine ⟨fun x ↦ ?_⟩
    let g : ℝ → ℕ := fun r ↦ x.val {r} ⟨r, Finset.mem_singleton_self r⟩
    have hg_inj : Function.Injective g := by
      intro r₁ r₂ hgr
      let F : Finset ℝ := {r₁, r₂}
      have h₁ : ({r₁} : Finset ℝ) ≤ F :=
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_self r₁ {r₂})
      have h₂ : ({r₂} : Finset ℝ) ≤ F :=
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂))
      have hb₁ : x.val F ⟨r₁, h₁ (Finset.mem_singleton_self r₁)⟩ = g r₁ :=
        congrArg (fun e : P {r₁} ↦ e ⟨r₁, Finset.mem_singleton_self r₁⟩) (x.bond h₁)
      have hb₂ : x.val F ⟨r₂, h₂ (Finset.mem_singleton_self r₂)⟩ = g r₂ :=
        congrArg (fun e : P {r₂} ↦ e ⟨r₂, Finset.mem_singleton_self r₂⟩) (x.bond h₂)
      have heq : x.val F ⟨r₁, h₁ (Finset.mem_singleton_self r₁)⟩ =
          x.val F ⟨r₂, h₂ (Finset.mem_singleton_self r₂)⟩ := hb₁.trans (hgr.trans hb₂.symm)
      exact congrArg Subtype.val ((x.val F).injective heq)
    exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr hg_inj.countable)
  have hnot_surj : ∀ F : Finset ℝ, ¬ Function.Surjective (proj (P := P) (f := f) F) := by
    intro F hsurj
    obtain ⟨e⟩ := hne F
    obtain ⟨x, _⟩ := hsurj e
    exact hempty.false x
  exact ⟨hdir, ⟨∅⟩, f, hcomp, hne, hf_id, hf_comp, hf_cont, hf_surj, hempty, hnot_surj⟩

end Counterexample

end Topology.DirectedInverseLimit
