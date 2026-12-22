module

public import PaperLib.AlgebraicTopology.Homotopy.ReducedSuspension
public import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# Topological Loop--Suspension Adjunction for CW Complexes

In `PaperLib.AlgebraicTopology.Homotopy.ReducedSuspension`, currying along the suspension
coordinate defines a natural bijection `TauCeti.ReducedSuspension.basedMapCurryEquiv` between
`BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀` and
`BasedMap X (Ω Z z₀) x₀ (Path.refl z₀)`,
which descends to the adjunction on pointed homotopy sets.

In this module we upgrade `basedMapCurryEquiv` to a compact-open homeomorphism
`TauCeti.ReducedSuspension.basedMapCurryHomeomorph` whenever `X` is a Hausdorff CW complex
(`[T2Space X] [CWComplex (univ : Set X)]`) with arbitrary basepoint `x₀ : X` and `(Z, z₀)` is an
arbitrary based topological space.

The key topological steps are:
1. `TauCeti.ReducedSuspension.instT2Space`: `ReducedSuspension X x₀` is Hausdorff whenever `X` is.
2. `TauCeti.ReducedSuspension.exists_isCompact_image_eq`: every compact subset `K` of
   `ReducedSuspension X x₀` (for a Hausdorff CW complex `X`) is the image of a compact subset of
   `I × X`, proved by showing that `mk x₀ ⁻¹' K` outside the collapsed set meets only finitely many
   open cells of `X`.
3. `TauCeti.ReducedSuspension.isEmbedding_precomp_mk` (and `isInducing_precomp_mk`): precomposition
   with the quotient map `mk x₀ : C(I × X, ReducedSuspension X x₀)` is a topological embedding for
   the compact-open topologies on `C(ReducedSuspension X x₀, Z) → C(I × X, Z)`.
4. `TauCeti.ReducedSuspension.continuous_curry` (for Hausdorff `X`) and
   `TauCeti.ReducedSuspension.continuous_uncurry` (for Hausdorff CW `X`) assemble into
   `TauCeti.ReducedSuspension.basedMapCurryHomeomorph`, natural in both variables.

## Main declarations

* `TauCeti.ReducedSuspension.instT2Space`: Hausdorffness of `ReducedSuspension X x₀`.
* `TauCeti.ReducedSuspension.exists_isCompact_image_eq`: compact lifting along `mk x₀` for a
  Hausdorff CW complex `X`.
* `TauCeti.ReducedSuspension.isInducing_precomp_mk`,
  `TauCeti.ReducedSuspension.isEmbedding_precomp_mk`: precomposition with `mk x₀` is a topological
  embedding (in particular inducing) for the compact-open topology on
  `C(ReducedSuspension X x₀, Z)`.
* `TauCeti.ReducedSuspension.continuous_curry`, `TauCeti.ReducedSuspension.continuous_uncurry`:
  continuity of currying and uncurrying on based mapping spaces.
* `TauCeti.ReducedSuspension.basedMapCurryHomeomorph`: natural compact-open homeomorphism
  `BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀ ≃ₜ BasedMap X (Ω Z z₀) x₀ (Path.refl z₀)`.
-/

public section

noncomputable section

open Function Set Topology Topology.Homotopy unitInterval

namespace TauCeti.ReducedSuspension

section Hausdorff

variable {X : Type*} [TopologicalSpace X]

private def collapsedSet (X : Type*) (x₀ : X) : Set (I × X) :=
  ({(0 : I), 1} ×ˢ (univ : Set X)) ∪ ((univ : Set I) ×ˢ {x₀})

omit [TopologicalSpace X] in
private theorem mem_collapsedSet_iff {x₀ : X} {p : I × X} :
    p ∈ collapsedSet X x₀ ↔ p.1 = 0 ∨ p.1 = 1 ∨ p.2 = x₀ := by
  simp [collapsedSet, mem_union, mem_prod, mem_insert_iff, mem_singleton_iff, or_assoc]

private theorem isClosed_collapsedSet [T2Space X] (x₀ : X) : IsClosed (collapsedSet X x₀) :=
  ((isClosed_singleton.union isClosed_singleton).prod isClosed_univ).union
    (isClosed_univ.prod isClosed_singleton)

private theorem preimage_image_mk_of_disjoint {x₀ : X} {O : Set (I × X)}
    (h : Disjoint O (collapsedSet X x₀)) :
    mk x₀ ⁻¹' (mk x₀ '' O) = O := by
  ext ⟨t, x⟩
  simp only [mem_preimage, mem_image, Prod.exists, mk_eq_mk_iff]
  refine ⟨?_, fun htx ↦ ⟨t, x, htx, .inl ⟨rfl, rfl⟩⟩⟩
  rintro ⟨s, y, hsy, ⟨rfl, rfl⟩ | ⟨hs, _⟩⟩
  · exact hsy
  · exact (h.le_bot ⟨hsy, mem_collapsedSet_iff.mpr hs⟩).elim

private theorem preimage_image_mk_of_subset {x₀ : X} {O : Set (I × X)}
    (h : collapsedSet X x₀ ⊆ O) :
    mk x₀ ⁻¹' (mk x₀ '' O) = O := by
  ext ⟨t, x⟩
  simp only [mem_preimage, mem_image, Prod.exists, mk_eq_mk_iff]
  refine ⟨?_, fun htx ↦ ⟨t, x, htx, .inl ⟨rfl, rfl⟩⟩⟩
  rintro ⟨s, y, hsy, ⟨rfl, rfl⟩ | ⟨_, ht⟩⟩
  · exact hsy
  · exact h (mem_collapsedSet_iff.mpr ht)

private theorem isOpen_image_mk_of_disjoint {x₀ : X} {O : Set (I × X)} (hO : IsOpen O)
    (h : Disjoint O (collapsedSet X x₀)) :
    IsOpen (mk x₀ '' O) := by
  rw [← (isQuotientMap_mk x₀).isOpen_preimage, preimage_image_mk_of_disjoint h]
  exact hO

private theorem isOpen_image_mk_of_subset {x₀ : X} {O : Set (I × X)} (hO : IsOpen O)
    (h : collapsedSet X x₀ ⊆ O) :
    IsOpen (mk x₀ '' O) := by
  rw [← (isQuotientMap_mk x₀).isOpen_preimage, preimage_image_mk_of_subset h]
  exact hO

private theorem separate_from_collapsedSet [T2Space X] {x₀ : X} {p : I × X}
    (hp : p ∉ collapsedSet X x₀) :
    ∃ O₁ O₂ : Set (I × X), IsOpen O₁ ∧ IsOpen O₂ ∧ p ∈ O₁ ∧
      collapsedSet X x₀ ⊆ O₂ ∧ Disjoint O₁ O₂ := by
  rcases p with ⟨t, x⟩
  have ht0 : t ≠ 0 := fun h ↦ hp (mem_collapsedSet_iff.mpr (.inl h))
  have ht1 : t ≠ 1 := fun h ↦ hp (mem_collapsedSet_iff.mpr (.inr (.inl h)))
  have hx : x ≠ x₀ := fun h ↦ hp (mem_collapsedSet_iff.mpr (.inr (.inr h)))
  obtain ⟨Ut0, U0, hUt0, hU0, htUt0, h0U0, hdisj0⟩ := t2_separation ht0
  obtain ⟨Ut1, U1, hUt1, hU1, htUt1, h1U1, hdisj1⟩ := t2_separation ht1
  obtain ⟨Ux, Ux0, hUx, hUx0, hxUx, hx0Ux0, hdisjX⟩ := t2_separation hx
  refine ⟨(Ut0 ∩ Ut1) ×ˢ Ux, ((U0 ∪ U1) ×ˢ univ) ∪ (univ ×ˢ Ux0),
    (hUt0.inter hUt1).prod hUx, ((hU0.union hU1).prod isOpen_univ).union (isOpen_univ.prod hUx0),
    ⟨⟨htUt0, htUt1⟩, hxUx⟩, ?_, ?_⟩
  · rintro ⟨t', x'⟩ ht'x'
    rcases mem_collapsedSet_iff.mp ht'x' with rfl | rfl | rfl
    · exact .inl ⟨.inl h0U0, trivial⟩
    · exact .inl ⟨.inr h1U1, trivial⟩
    · exact .inr ⟨trivial, hx0Ux0⟩
  · rw [Set.disjoint_left]
    rintro ⟨t', x'⟩ ⟨⟨ht0', ht1'⟩, hx'⟩ (⟨ht' | ht', _⟩ | ⟨_, hx0'⟩)
    · exact Set.disjoint_left.mp hdisj0 ht0' ht'
    · exact Set.disjoint_left.mp hdisj1 ht1' ht'
    · exact Set.disjoint_left.mp hdisjX hx' hx0'

/-- The reduced suspension of a Hausdorff space is Hausdorff. -/
instance instT2Space [T2Space X] (x₀ : X) : T2Space (ReducedSuspension X x₀) := by
  rw [t2Space_iff]
  intro z₁ z₂ hne
  obtain ⟨p₁, rfl⟩ := mk_surjective x₀ z₁
  obtain ⟨p₂, rfl⟩ := mk_surjective x₀ z₂
  by_cases hp₁ : p₁ ∈ collapsedSet X x₀
  · have hp₂ : p₂ ∉ collapsedSet X x₀ := fun h ↦
      hne (mk_eq_mk_iff.mpr (.inr ⟨mem_collapsedSet_iff.mp hp₁, mem_collapsedSet_iff.mp h⟩))
    obtain ⟨O₂, O₁, hO₂, hO₁, hp₂O₂, hAO₁, hdisj⟩ := separate_from_collapsedSet hp₂
    have hdisj₂A : Disjoint O₂ (collapsedSet X x₀) := hdisj.mono_right hAO₁
    refine ⟨mk x₀ '' O₁, mk x₀ '' O₂, isOpen_image_mk_of_subset hO₁ hAO₁,
      isOpen_image_mk_of_disjoint hO₂ hdisj₂A, ⟨p₁, hAO₁ hp₁, rfl⟩, ⟨p₂, hp₂O₂, rfl⟩, ?_⟩
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨p, rfl⟩ := mk_surjective x₀ z
    have hpO₁ : p ∈ O₁ := by
      rw [← preimage_image_mk_of_subset hAO₁]
      exact hz₁
    have hpO₂ : p ∈ O₂ := by
      rw [← preimage_image_mk_of_disjoint hdisj₂A]
      exact hz₂
    exact Set.disjoint_left.mp hdisj hpO₂ hpO₁
  · by_cases hp₂ : p₂ ∈ collapsedSet X x₀
    · obtain ⟨O₁, O₂, hO₁, hO₂, hp₁O₁, hAO₂, hdisj⟩ := separate_from_collapsedSet hp₁
      have hdisj₁A : Disjoint O₁ (collapsedSet X x₀) := hdisj.mono_right hAO₂
      refine ⟨mk x₀ '' O₁, mk x₀ '' O₂, isOpen_image_mk_of_disjoint hO₁ hdisj₁A,
        isOpen_image_mk_of_subset hO₂ hAO₂, ⟨p₁, hp₁O₁, rfl⟩, ⟨p₂, hAO₂ hp₂, rfl⟩, ?_⟩
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      obtain ⟨p, rfl⟩ := mk_surjective x₀ z
      have hpO₁ : p ∈ O₁ := by
        rw [← preimage_image_mk_of_disjoint hdisj₁A]
        exact hz₁
      have hpO₂ : p ∈ O₂ := by
        rw [← preimage_image_mk_of_subset hAO₂]
        exact hz₂
      exact Set.disjoint_left.mp hdisj hpO₁ hpO₂
    · have hp12 : p₁ ≠ p₂ := fun h ↦ hne (congrArg (mk x₀) h)
      obtain ⟨V₁, V₂, hV₁, hV₂, hp₁V₁, hp₂V₂, hdisjV⟩ := t2_separation hp12
      have hO₁ : IsOpen (V₁ \ collapsedSet X x₀) := hV₁.sdiff (isClosed_collapsedSet x₀)
      have hO₂ : IsOpen (V₂ \ collapsedSet X x₀) := hV₂.sdiff (isClosed_collapsedSet x₀)
      refine ⟨mk x₀ '' (V₁ \ collapsedSet X x₀), mk x₀ '' (V₂ \ collapsedSet X x₀),
        isOpen_image_mk_of_disjoint hO₁ disjoint_sdiff_left,
        isOpen_image_mk_of_disjoint hO₂ disjoint_sdiff_left,
        ⟨p₁, ⟨hp₁V₁, hp₁⟩, rfl⟩, ⟨p₂, ⟨hp₂V₂, hp₂⟩, rfl⟩, ?_⟩
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      obtain ⟨p, rfl⟩ := mk_surjective x₀ z
      have hpO₁ : p ∈ V₁ \ collapsedSet X x₀ := by
        rw [← preimage_image_mk_of_disjoint disjoint_sdiff_left]
        exact hz₁
      have hpO₂ : p ∈ V₂ \ collapsedSet X x₀ := by
        rw [← preimage_image_mk_of_disjoint disjoint_sdiff_left]
        exact hz₂
      exact Set.disjoint_left.mp hdisjV hpO₁.1 hpO₂.1

end Hausdorff

section CompactLifting

variable {X : Type*} [TopologicalSpace X]

private theorem isClosed_of_subsingleton_inter_openCell [T2Space X] [CWComplex (univ : Set X)]
    {E : Set X}
    (hE : ∀ n (j : RelCWComplex.cell (univ : Set X) n),
      (E ∩ CWComplex.openCell (C := (univ : Set X)) n j).Subsingleton) :
    IsClosed E := by
  apply CWComplex.isClosed_of_isClosed_inter_openCell_or_isClosed_inter_closedCell (subset_univ E)
  intro n _ j
  exact Or.inl (hE n j).isClosed

private theorem isClosed_prod_of_injOn_snd [T2Space X] [CWComplex (univ : Set X)]
    {Q : Set (I × X)}
    (h_sub : ∀ n (j : RelCWComplex.cell (univ : Set X) n),
      ((Prod.snd '' Q) ∩ CWComplex.openCell (C := (univ : Set X)) n j).Subsingleton)
    (h_inj : Set.InjOn Prod.snd Q) :
    IsClosed Q := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨t, x⟩ htx
  have hE : IsClosed ((Prod.snd '' Q) \ {x}) := by
    apply isClosed_of_subsingleton_inter_openCell
    intro n j
    exact (h_sub n j).anti (inter_subset_inter_left _ sdiff_subset)
  by_cases hx : ∃ t₀, (t₀, x) ∈ Q
  · rcases hx with ⟨t₀, ht₀⟩
    refine ⟨{t₀}ᶜ ×ˢ ((Prod.snd '' Q) \ {x})ᶜ, ?_, isOpen_compl_singleton.prod hE.isOpen_compl,
      ⟨?_, fun h ↦ h.2 rfl⟩⟩
    · rintro ⟨t', x'⟩ ⟨ht', hx'⟩ hQ
      have hx'x : x' = x := by
        by_contra hne
        exact hx' ⟨⟨(t', x'), hQ, rfl⟩, hne⟩
      subst hx'x
      have hpair : (t', x') = (t₀, x') := h_inj hQ ht₀ rfl
      exact ht' (Prod.ext_iff.mp hpair).1
    · rintro rfl
      exact htx ht₀
  · refine ⟨univ ×ˢ ((Prod.snd '' Q) \ {x})ᶜ, ?_, isOpen_univ.prod hE.isOpen_compl,
      ⟨trivial, fun h ↦ h.2 rfl⟩⟩
    rintro ⟨t', x'⟩ ⟨_, hx'⟩ hQ
    have hx'x : x' = x := by
      by_contra hne
      exact hx' ⟨⟨(t', x'), hQ, rfl⟩, hne⟩
    subst hx'x
    exact hx ⟨t', hQ⟩

private theorem finite_of_injective_of_isCompact_of_forall_isClosed_image {α Z : Type*}
    [TopologicalSpace Z] {K : Set Z} (hK : IsCompact K) {f : α → Z} (hf : Function.Injective f)
    (hrange : range f ⊆ K) (hclosed : ∀ U : Set α, IsClosed (f '' U)) :
    Finite α := by
  have hK' : IsCompact (range f) :=
    hK.of_isClosed_subset (by simpa using hclosed univ) hrange
  obtain ⟨t, ht⟩ := hK'.elim_finite_subcover (fun a : α ↦ (f '' {a}ᶜ)ᶜ)
    (fun a ↦ (hclosed {a}ᶜ).isOpen_compl)
    (by
      rintro _ ⟨a, rfl⟩
      rw [mem_iUnion]
      refine ⟨a, fun h ↦ ?_⟩
      rcases h with ⟨b, hb, hfb⟩
      exact hb (hf hfb))
  rw [← Set.finite_univ_iff]
  refine t.finite_toSet.subset (fun a _ ↦ ?_)
  have ha : f a ∈ ⋃ i ∈ t, (f '' {i}ᶜ)ᶜ := ht (mem_range_self a)
  rw [mem_iUnion₂] at ha
  rcases ha with ⟨b, hb, hab⟩
  by_contra hne
  exact hab ⟨a, fun h : a = b ↦ hne (h ▸ hb), rfl⟩

/-- Every compact subset of the reduced suspension of a Hausdorff CW complex `X` is the image
under `ReducedSuspension.mk x₀` of a compact subset of `I × X`. -/
theorem exists_isCompact_image_eq [T2Space X] [CWComplex (univ : Set X)] (x₀ : X)
    {K : Set (ReducedSuspension X x₀)} (hK : IsCompact K) :
    ∃ C : Set (I × X), IsCompact C ∧ mk x₀ '' C = K := by
  let A := collapsedSet X x₀
  let P := mk x₀ ⁻¹' K \ A
  let D := Prod.snd '' P
  let S : Set (Σ n, RelCWComplex.cell (univ : Set X) n) :=
    {c | (D ∩ CWComplex.openCell (C := (univ : Set X)) c.1 c.2).Nonempty}
  have hS_ex : ∀ c : S, ∃ p ∈ P, p.2 ∈ CWComplex.openCell (C :=
      (univ : Set X)) c.val.1 c.val.2 := by
    rintro ⟨⟨n, j⟩, ⟨x, ⟨⟨p, hp, rfl⟩, hxo⟩⟩⟩
    exact ⟨p, hp, hxo⟩
  choose p hpP hp_cell using hS_ex
  have h_cell_eq : ∀ {c : S} {n : ℕ} {j : RelCWComplex.cell (univ : Set X) n},
      (p c).2 ∈ CWComplex.openCell (C := (univ : Set X)) n j → c.val = ⟨n, j⟩ := by
    intro c n j hx
    exact RelCWComplex.eq_of_not_disjoint_openCell
      (Set.not_disjoint_iff.mpr ⟨(p c).2, hp_cell c, hx⟩)
  have hp_snd_inj : Function.Injective (fun c : S ↦ (p c).2) := by
    intro c₁ c₂ h
    dsimp at h
    ext1
    apply h_cell_eq
    rw [h]
    exact hp_cell c₂
  have hqp_inj : Function.Injective (fun c : S ↦ mk x₀ (p c)) := by
    intro c₁ c₂ h
    rcases mk_eq_mk_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hp_snd_inj h2
    · exact ((hpP c₁).2 (mem_collapsedSet_iff.mpr h1)).elim
  have hS_fin : S.Finite := by
    change Finite S
    refine finite_of_injective_of_isCompact_of_forall_isClosed_image hK hqp_inj ?_ ?_
    · rintro _ ⟨c, rfl⟩
      exact (hpP c).1
    · intro U
      rw [← Set.image_image]
      have hQ_closed : IsClosed (p '' U) := by
        apply isClosed_prod_of_injOn_snd
        · rintro n j x₁ ⟨⟨_, ⟨c₁, _, rfl⟩, rfl⟩, hx₁⟩ x₂ ⟨⟨_, ⟨c₂, _, rfl⟩, rfl⟩, hx₂⟩
          have hc₁ : c₁ = c₂ := Subtype.ext ((h_cell_eq hx₁).trans (h_cell_eq hx₂).symm)
          rw [hc₁]
        · rintro _ ⟨c₁, _, rfl⟩ _ ⟨c₂, _, rfl⟩ h
          rw [hp_snd_inj h]
      have hdisj : Disjoint (p '' U) A := by
        rw [Set.disjoint_left]
        rintro _ ⟨c, _, rfl⟩ hA
        exact (hpP c).2 hA
      rw [← isOpen_compl_iff, ← (isQuotientMap_mk x₀).isOpen_preimage, preimage_compl,
        preimage_image_mk_of_disjoint hdisj]
      exact hQ_closed.isOpen_compl
  let B₀ := ⋃ c ∈ S, CWComplex.closedCell (C := (univ : Set X)) c.1 c.2
  have hB₀ : IsCompact B₀ := hS_fin.isCompact_biUnion (fun _ _ ↦ RelCWComplex.isCompact_closedCell)
  let B := insert x₀ B₀
  have hB : IsCompact B := hB₀.insert x₀
  have hK_sub : K ⊆ mk x₀ '' ((univ : Set I) ×ˢ B) := by
    intro z hz
    obtain ⟨⟨t, x⟩, rfl⟩ := mk_surjective x₀ z
    by_cases htx : (t, x) ∈ A
    · refine ⟨(0, x₀), ⟨trivial, .inl rfl⟩, ?_⟩
      exact mk_eq_mk_iff.mpr (.inr ⟨.inl rfl, mem_collapsedSet_iff.mp htx⟩)
    · have hxD : x ∈ D := ⟨(t, x), ⟨hz, htx⟩, rfl⟩
      have hx_univ : x ∈ ⋃ (n : ℕ) (j : RelCWComplex.cell (univ : Set X) n),
          CWComplex.openCell (C := (univ : Set X)) n j := by
        rw [CWComplex.iUnion_openCell_eq_complex]
        trivial
      rw [mem_iUnion₂] at hx_univ
      rcases hx_univ with ⟨n, j, hx_open⟩
      have hcS : (⟨n, j⟩ : Σ n, RelCWComplex.cell (univ : Set X) n) ∈ S := ⟨x, hxD, hx_open⟩
      have hxB₀ : x ∈ B₀ := mem_biUnion hcS (RelCWComplex.openCell_subset_closedCell n j hx_open)
      exact ⟨(t, x), ⟨trivial, .inr hxB₀⟩, rfl⟩
  refine ⟨((univ : Set I) ×ˢ B) ∩ mk x₀ ⁻¹' K, ?_, ?_⟩
  · exact (isCompact_univ.prod hB).inter_right (hK.isClosed.preimage (mk x₀).continuous)
  · ext z
    simp only [mem_image, mem_inter_iff, mem_preimage]
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨q, ⟨_, hz⟩, rfl⟩
      exact hz
    · obtain ⟨q, hqB, rfl⟩ := hK_sub hz
      exact ⟨q, ⟨hqB, hz⟩, rfl⟩

/-- For a Hausdorff CW complex `X`, precomposition with `ReducedSuspension.mk x₀` induces the
compact-open topology on `C(ReducedSuspension X x₀, Z)` from `C(I × X, Z)`. -/
theorem isInducing_precomp_mk [T2Space X] [CWComplex (univ : Set X)] (x₀ : X)
    {Z : Type*} [TopologicalSpace Z] :
    IsInducing (fun f : C(ReducedSuspension X x₀, Z) ↦ f.comp (mk x₀)) where
  eq_induced := by
    refine le_antisymm (ContinuousMap.continuous_precomp _).le_induced ?_
    rw [ContinuousMap.compactOpen_eq]
    refine le_generateFrom <| forall_mem_image2.2 fun K (hK : IsCompact K) U (hU : IsOpen U) ↦ ?_
    obtain ⟨C, hC, rfl⟩ := exists_isCompact_image_eq x₀ hK
    rw [isOpen_induced_iff]
    refine ⟨{h : C(I × X, Z) | MapsTo h C U}, ContinuousMap.isOpen_setOfPred_mapsTo hC hU, ?_⟩
    ext f
    simp only [preimage_ofPred_eq, ContinuousMap.coe_comp, mem_ofPred_eq, mapsTo_image_iff]

/-- For a Hausdorff CW complex `X`, precomposition with `ReducedSuspension.mk x₀` is a topological
embedding `C(ReducedSuspension X x₀, Z) → C(I × X, Z)` for the compact-open topologies. -/
theorem isEmbedding_precomp_mk [T2Space X] [CWComplex (univ : Set X)] (x₀ : X)
    {Z : Type*} [TopologicalSpace Z] :
    IsEmbedding (fun f : C(ReducedSuspension X x₀, Z) ↦ f.comp (mk x₀)) where
  toIsInducing := isInducing_precomp_mk x₀
  injective _ _ h := by
    ext p
    exact congrArg (fun φ : C(I × X, Z) ↦ φ p) h

end CompactLifting

section Homeomorph

variable {V X Y Z : Type*} [TopologicalSpace V] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

private theorem continuous_curry_swap [T2Space X] :
    Continuous (fun f : C(I × X, Z) ↦ (f.comp ContinuousMap.prodSwap).curry) := by
  rw [ContinuousMap.compactOpen_eq_iInf_induced (X := X) (Y := C(I, Z)), continuous_iInf_rng]
  intro K
  rw [continuous_iInf_rng]
  intro hK
  rw [continuous_induced_rng]
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let j : C(K × I, I × X) :=
    ContinuousMap.prodSwap.comp (((ContinuousMap.id X).restrict K).prodMap (ContinuousMap.id I))
  change Continuous (fun f : C(I × X, Z) ↦ (f.comp j).curry)
  exact ContinuousMap.continuous_curry.comp (ContinuousMap.continuous_precomp j)

private theorem continuous_uncurry_swap [T2Space X] :
    Continuous (fun g : C(X, C(I, Z)) ↦ g.uncurry.comp ContinuousMap.prodSwap) := by
  rw [ContinuousMap.compactOpen_eq_iInf_induced (X := I × X) (Y := Z), continuous_iInf_rng]
  intro C
  rw [continuous_iInf_rng]
  intro hC
  rw [continuous_induced_rng]
  let K : Set X := Prod.snd '' C
  have hK : IsCompact K := hC.image continuous_snd
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ι : C(C, K × I) := ⟨fun p ↦ (⟨p.val.2, ⟨p.val, p.property, rfl⟩⟩, p.val.1),
    (Continuous.subtype_mk (continuous_snd.comp continuous_subtypeVal) _).prodMk
      (continuous_fst.comp continuous_subtypeVal)⟩
  change Continuous (fun g : C(X, C(I, Z)) ↦ ((g.restrict K).uncurry).comp ι)
  exact (ContinuousMap.continuous_precomp ι).comp
    (ContinuousMap.continuous_uncurry.comp (ContinuousMap.continuous_restrict K))

/-- Loop--suspension currying `BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀ →
BasedMap X (Ω Z z₀) x₀ (Path.refl z₀)` is continuous for the compact-open topologies whenever `X`
is Hausdorff. -/
theorem continuous_curry [T2Space X] (x₀ : X) (z₀ : Z) :
    Continuous (curry (X := X) (Z := Z) (x₀ := x₀) (z₀ := z₀)) := by
  refine Continuous.subtype_mk ?_ _
  let valPath : C(Ω Z z₀, C(I, Z)) := ⟨Path.toContinuousMap, continuous_induced_dom⟩
  have hval : IsInducing valPath := ⟨rfl⟩
  rw [(ContinuousMap.isInducing_postcomp valPath hval).continuous_iff]
  have heq : (valPath.comp ∘ fun Φ : BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀ ↦
      (curry Φ).val) = fun Φ ↦ ((Φ.val.comp (mk x₀)).comp ContinuousMap.prodSwap).curry := by
    funext Φ
    ext x t
    exact curry_apply Φ x t
  rw [heq]
  exact continuous_curry_swap.comp
    ((ContinuousMap.continuous_precomp (mk x₀)).comp continuous_subtypeVal)

/-- Loop--suspension uncurrying `BasedMap X (Ω Z z₀) x₀ (Path.refl z₀) →
BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀` is continuous for the compact-open
topologies whenever `X` is a Hausdorff CW complex. -/
theorem continuous_uncurry [T2Space X] [CWComplex (univ : Set X)] (x₀ : X) (z₀ : Z) :
    Continuous (uncurry (X := X) (Z := Z) (x₀ := x₀) (z₀ := z₀)) := by
  refine Continuous.subtype_mk ?_ _
  let valPath : C(Ω Z z₀, C(I, Z)) := ⟨Path.toContinuousMap, continuous_induced_dom⟩
  rw [(isInducing_precomp_mk x₀).continuous_iff]
  have heq : ((fun f : C(ReducedSuspension X x₀, Z) ↦ f.comp (mk x₀)) ∘
      fun Ψ : BasedMap X (Ω Z z₀) x₀ (Path.refl z₀) ↦ (uncurry Ψ).val) =
      fun Ψ ↦ (valPath.comp Ψ.val).uncurry.comp ContinuousMap.prodSwap := by
    funext Ψ
    ext ⟨t, x⟩
    exact uncurry_mk Ψ t x
  rw [heq]
  exact continuous_uncurry_swap.comp
    ((ContinuousMap.continuous_postcomp valPath).comp continuous_subtypeVal)

end Homeomorph

section AdjunctionHomeomorph

/-- **Topological loop--suspension adjunction for CW complexes.** For a Hausdorff CW complex `X`
with arbitrary basepoint `x₀ : X` and any based space `(Z, z₀)`, currying yields a compact-open
homeomorphism
`BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀ ≃ₜ BasedMap X (Ω Z z₀) x₀ (Path.refl z₀)`
whose underlying bijection is `ReducedSuspension.basedMapCurryEquiv`. -/
def basedMapCurryHomeomorph (X : Type*) [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] (x₀ : X) (Z : Type*) [TopologicalSpace Z] (z₀ : Z) :
    BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀ ≃ₜ
      BasedMap X (Ω Z z₀) x₀ (Path.refl z₀) where
  toEquiv := basedMapCurryEquiv X x₀ Z z₀
  continuous_toFun := by
    have heq : (basedMapCurryEquiv X x₀ Z z₀).toFun = curry := funext basedMapCurryEquiv_apply
    rw [heq]
    exact continuous_curry x₀ z₀
  continuous_invFun := by
    have heq : (basedMapCurryEquiv X x₀ Z z₀).invFun = uncurry :=
      funext basedMapCurryEquiv_symm_apply
    rw [heq]
    exact continuous_uncurry x₀ z₀

variable {V X Y Z : Type*} [TopologicalSpace V] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- The underlying equivalence of `basedMapCurryHomeomorph` is `basedMapCurryEquiv`. -/
theorem basedMapCurryHomeomorph_toEquiv [T2Space X] [CWComplex (univ : Set X)] (x₀ : X) (z₀ : Z) :
    (basedMapCurryHomeomorph X x₀ Z z₀).toEquiv = basedMapCurryEquiv X x₀ Z z₀ := by
  rw [basedMapCurryHomeomorph]

/-- Forward evaluation of `basedMapCurryHomeomorph` equals `ReducedSuspension.curry`. -/
@[simp, grind =]
theorem basedMapCurryHomeomorph_apply [T2Space X] [CWComplex (univ : Set X)] {x₀ : X} {z₀ : Z}
    (Φ : BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀) :
    basedMapCurryHomeomorph X x₀ Z z₀ Φ = curry Φ := by
  rw [basedMapCurryHomeomorph]
  exact basedMapCurryEquiv_apply Φ

/-- Inverse evaluation of `basedMapCurryHomeomorph` equals `ReducedSuspension.uncurry`. -/
@[simp, grind =]
theorem basedMapCurryHomeomorph_symm_apply [T2Space X] [CWComplex (univ : Set X)] {x₀ : X}
    {z₀ : Z} (Ψ : BasedMap X (Ω Z z₀) x₀ (Path.refl z₀)) :
    (basedMapCurryHomeomorph X x₀ Z z₀).symm Ψ = uncurry Ψ := by
  rw [basedMapCurryHomeomorph]
  exact basedMapCurryEquiv_symm_apply Ψ

/-- Naturality of `basedMapCurryHomeomorph` in the CW source `(X, x₀)`. -/
theorem basedMapCurryHomeomorph_precomp_map [T2Space V] [CWComplex (univ : Set V)] [T2Space X]
    [CWComplex (univ : Set X)] {v₀ : V} {x₀ : X} {z₀ : Z} (e : C(V, X)) (he : e v₀ = x₀)
    (Φ : BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀) :
    basedMapCurryHomeomorph V v₀ Z z₀
        ⟨Φ.val.comp (map e he),
          (ContinuousMap.comp_apply Φ.val (map e he) (basepoint v₀)).trans
            ((congrArg Φ.val (map_basepoint e he)).trans Φ.property)⟩ =
      ⟨(basedMapCurryHomeomorph X x₀ Z z₀ Φ).val.comp e,
        (ContinuousMap.comp_apply (basedMapCurryHomeomorph X x₀ Z z₀ Φ).val e v₀).trans
          ((congrArg (basedMapCurryHomeomorph X x₀ Z z₀ Φ).val he).trans
            (basedMapCurryHomeomorph X x₀ Z z₀ Φ).property)⟩ := by
  apply Subtype.ext
  ext v t
  simp

/-- Naturality of `basedMapCurryHomeomorph` in the target `(Z, z₀)`. -/
theorem basedMapCurryHomeomorph_postcomp [T2Space X] [CWComplex (univ : Set X)] {x₀ : X} {y₀ : Y}
    {z₀ : Z} (g : C(Y, Z)) (hg : g y₀ = z₀)
    (Φ : BasedMap (ReducedSuspension X x₀) Y (basepoint x₀) y₀) :
    basedMapCurryHomeomorph X x₀ Z z₀ (BasedMap.map g hg Φ) =
      BasedMap.map (g.loopMap hg) (g.loopMap_refl hg) (basedMapCurryHomeomorph X x₀ Y y₀ Φ) := by
  rw [basedMapCurryHomeomorph_apply, basedMapCurryHomeomorph_apply]
  exact curry_postcomp g hg Φ

end AdjunctionHomeomorph

section Witness

/-- Nontrivial witness: for the discrete CW complex `S^0 = (Bool, false)` and target `(ℝ, 0)`,
`basedMapCurryHomeomorph` exhibits a homeomorphism between nontrivial based mapping spaces
`Map_*(Σ S^0, ℝ) ≃ₜ Map_*(S^0, Ω ℝ)`. -/
theorem nontrivial_basedMap_reducedSuspension_bool :
    Nontrivial (BasedMap (ReducedSuspension Bool false) ℝ (basepoint false) 0) := by
  refine (basedMapCurryHomeomorph Bool false ℝ 0).toEquiv.nontrivial_congr.mpr ?_
  refine (BasedMap.boolHomeomorph (Ω ℝ 0) (Path.refl 0)).toEquiv.nontrivial_congr.mpr ?_
  refine ⟨⟨Path.refl 0,
    { toFun t := (t : ℝ) * (1 - (t : ℝ))
      continuous_toFun := by fun_prop
      source' := by norm_num
      target' := by norm_num }, ?_⟩⟩
  intro h
  have hhalf := congrArg (fun γ : Ω ℝ 0 ↦ γ ⟨1 / 2, by norm_num, by norm_num⟩) h
  norm_num at hhalf

end Witness

end TauCeti.ReducedSuspension
