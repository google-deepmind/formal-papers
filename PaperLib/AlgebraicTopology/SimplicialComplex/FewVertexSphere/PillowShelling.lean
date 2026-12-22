module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.ManifoldSimplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.SphereComplement

import PaperLib.AlgebraicTopology.SimplicialComplex.CombinatorialSphere
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.ZeroDimensional
import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Combinatorial
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Link
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Manifold

/-!
# Spherical Pillow Shelling on Combinatorial Manifolds and Balls

Proves the spherical pillow shelling theorem (`PillowSphere(m')`) by strong induction on sphere
dimension `m'` and edge-or-vertex stellar moves on the join factor `S`: attaching a spherical pillow
`disjJoin (simplex W₀) S` (for a combinatorial `m'`-sphere `S` and nonempty proper restriction
`R₀ ⊂ W₀` with `R₀ ∉ M`) onto a finite-face combinatorial `k`-manifold `M` (`W₀.card + m' = k`)
along the boundary union `disjJoin (⨆ v ∈ R₀, simplex (W₀.erase v)) S ≤ M.pseudomanifoldBoundary k`
preserves intrinsic `StellarEquivalent`, and hence preserves `IsCombinatorialBall` over arbitrary
decidable-equality vertex types.

## Main results

- `PreAbstractSimplicialComplex.deletion_sup`:
  deletion of a simplex distributes over binary suprema of simplicial precomplexes.
- `PreAbstractSimplicialComplex.IsCombinatorialManifold.stellarEquivalent_sup_disjJoin_sphere`:
  intrinsic stellar-equivalence form of spherical pillow shelling on finite-face combinatorial
  `k`-manifolds over `[Infinite κ]`.
- `PreAbstractSimplicialComplex.IsCombinatorialBall.sup_disjJoin_isCombinatorialSphere`:
  spherical pillow shelling permanence on combinatorial `k`-balls over arbitrary decidable-equality
  vertex types.
- `PreAbstractSimplicialComplex.pillowShelling_fin_four_witness`:
  concrete `Fin 4` witness attaching a `2`-dimensional spherical pillow onto a `2`-simplex.

## References

* W. B. R. Lickorish, *Simplicial moves on complexes and manifolds*,
  Geom. Topol. Monogr. 2 (1999), 299–320, doi:10.2140/gtm.1999.2.299.
* M. H. A. Newman, *A Theorem in Combinatory Topology*,
  J. London Math. Soc. s1-6 (1931), 186–192, doi:10.1112/jlms/s1-6.3.186.
* C. P. Rourke and B. J. Sanderson, *Introduction to Piecewise-Linear Topology*,
  Springer-Verlag, Berlin-Heidelberg, 1972, doi:10.1007/978-3-642-81735-9.
-/

public section

open Finset

namespace PreAbstractSimplicialComplex

/-! ### Spherical pillow shelling (`PillowSphere(m')`) -/

section PillowShelling

/-- Face deletion distributes over binary suprema of simplicial precomplexes. -/
@[simp]
theorem deletion_sup {ι : Type*}
    (K L : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    deletion (K ⊔ L) σ = deletion K σ ⊔ deletion L σ := by
  refine SetLike.ext fun τ ↦ ?_
  simp only [mem_deletion, mem_sup]
  tauto

private lemma mem_iSup_pillow {ι : Type*} {α : Sort*} (P : α → PreAbstractSimplicialComplex ι)
    {σ : Finset ι} :
    σ ∈ ⨆ i, P i ↔ ∃ i, σ ∈ P i := by
  change σ ∈ ⋃ K ∈ Set.range P, K.faces ↔ ∃ i, σ ∈ P i
  rw [Set.mem_iUnion₂]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨P i, ⟨i, rfl⟩, hi⟩⟩

private lemma mem_biSup_pillow {ι α : Type*} (S : Finset α)
    (P : α → PreAbstractSimplicialComplex ι) {σ : Finset ι} :
    σ ∈ ⨆ x ∈ S, P x ↔ ∃ x ∈ S, σ ∈ P x := by
  simp only [mem_iSup_pillow, exists_prop]

private lemma mem_biSup_faces_pillow {ι α : Type*} (S : Finset α)
    (P : α → PreAbstractSimplicialComplex ι) {σ : Finset ι} :
    σ ∈ (⨆ x ∈ S, P x).faces ↔ ∃ x ∈ S, σ ∈ P x :=
  mem_biSup_pillow S P

private lemma biSup_empty_pillow {ι α : Type*} (P : α → PreAbstractSimplicialComplex ι) :
    (⨆ x ∈ (∅ : Finset α), P x) = ⊥ := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_biSup_pillow]
  exact ⟨fun ⟨_, hx, _⟩ ↦ absurd hx (notMem_empty _), False.elim⟩

private lemma biSup_insert_pillow {ι α : Type*} [DecidableEq α] (a : α) (S : Finset α)
    (P : α → PreAbstractSimplicialComplex ι) :
    (⨆ x ∈ insert a S, P x) = P a ⊔ ⨆ x ∈ S, P x := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_biSup_pillow, mem_sup, mem_biSup_pillow]
  exact ⟨fun ⟨x, hx, hσ⟩ ↦ (mem_insert.mp hx).elim (fun e ↦ Or.inl (e ▸ hσ))
      (fun hxS ↦ Or.inr ⟨x, hxS, hσ⟩),
    fun h ↦ h.elim (fun hσ ↦ ⟨a, mem_insert_self a S, hσ⟩)
      (fun ⟨x, hxS, hσ⟩ ↦ ⟨x, mem_insert_of_mem hxS, hσ⟩)⟩

private lemma biSup_singleton_pillow {ι α : Type*} (a : α)
    (P : α → PreAbstractSimplicialComplex ι) :
    (⨆ x ∈ ({a} : Finset α), P x) = P a := by
  classical
  rw [← insert_empty_eq a, biSup_insert_pillow, biSup_empty_pillow, sup_bot_eq]

private lemma map_sup_pillow {α β : Type*} [DecidableEq β]
    (K L : PreAbstractSimplicialComplex α) (f : α → β) :
    (K ⊔ L).map f = K.map f ⊔ L.map f := by
  refine SetLike.ext fun τ ↦ ?_
  simp only [mem_sup, mem_map_iff]
  exact ⟨fun ⟨σ, hσ, hEq⟩ ↦ hσ.elim (fun h ↦ Or.inl ⟨σ, h, hEq⟩) (fun h ↦ Or.inr ⟨σ, h, hEq⟩),
    fun h ↦ h.elim (fun ⟨σ, h, hEq⟩ ↦ ⟨σ, Or.inl h, hEq⟩) (fun ⟨σ, h, hEq⟩ ↦ ⟨σ, Or.inr h, hEq⟩)⟩

private lemma finite_faces_sup_pillow {κ : Type*} {X Y : PreAbstractSimplicialComplex κ}
    (hX : X.faces.Finite) (hY : Y.faces.Finite) : (X ⊔ Y).faces.Finite :=
  (hX.union hY).subset fun _ h ↦ mem_sup.mp h

private lemma inf_sup_left_pillow {ι : Type*}
    (X Y Z : PreAbstractSimplicialComplex ι) :
    X ⊓ (Y ⊔ Z) = (X ⊓ Y) ⊔ (X ⊓ Z) := by
  refine SetLike.ext fun σ ↦ ?_
  simp only [mem_inf, mem_sup]
  tauto

private def PillowProp {κ : Type*} [DecidableEq κ] (m' : ℕ)
    (S : PreAbstractSimplicialComplex κ) : Prop :=
  ∀ (k : ℕ) (M : PreAbstractSimplicialComplex κ) (W₀ R₀ : Finset κ),
    M.IsCombinatorialManifold k → M.faces.Finite →
    R₀ ⊆ W₀ → 1 ≤ R₀.card → R₀.card + 1 ≤ W₀.card → W₀.card + m' = k →
    simplex W₀ ⊓ S = ⊥ → R₀ ∉ M →
    M ⊓ disjJoin (simplex W₀) S = disjJoin (⨆ v ∈ R₀, simplex (W₀.erase v)) S →
    M ⊓ disjJoin (simplex W₀) S ≤ M.pseudomanifoldBoundary k →
    StellarEquivalent M (M ⊔ disjJoin (simplex W₀) S)

private lemma pillow_hypotheses_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    {M S : PreAbstractSimplicialComplex α} {W₀ R₀ : Finset α} {k : ℕ}
    {f : α → β} (hf : Function.Injective f) (hdis : simplex W₀ ⊓ S = ⊥) (hR_not : R₀ ∉ M)
    (hinter : M ⊓ disjJoin (simplex W₀) S = disjJoin (⨆ v ∈ R₀, simplex (W₀.erase v)) S)
    (hbdry : M ⊓ disjJoin (simplex W₀) S ≤ M.pseudomanifoldBoundary k) :
    simplex (W₀.image f) ⊓ S.map f = ⊥ ∧ R₀.image f ∉ M.map f ∧
      (M.map f ⊓ disjJoin (simplex (W₀.image f)) (S.map f) =
        disjJoin (⨆ y ∈ R₀.image f, simplex ((W₀.image f).erase y)) (S.map f)) ∧
      (M.map f ⊓ disjJoin (simplex (W₀.image f)) (S.map f) ≤
        (M.map f).pseudomanifoldBoundary k) := by
  have hmap_inf : ∀ X Y : PreAbstractSimplicialComplex α,
      (X ⊓ Y).map f = X.map f ⊓ Y.map f := fun X Y ↦ SetLike.ext fun τ ↦ by
    rw [mem_map_iff, mem_inf, mem_map_iff, mem_map_iff]
    exact ⟨fun ⟨σ, hσ, e⟩ ↦ ⟨⟨σ, (mem_inf.mp hσ).1, e⟩, ⟨σ, (mem_inf.mp hσ).2, e⟩⟩,
      fun ⟨⟨σ₁, h₁, e₁⟩, ⟨σ₂, h₂, e₂⟩⟩ ↦
        ⟨σ₁, mem_inf.mpr ⟨h₁, image_injective hf (e₁.trans e₂.symm) ▸ h₂⟩, e₁⟩⟩
  have hbiSup_map : (⨆ v ∈ R₀, simplex (W₀.erase v)).map f =
      ⨆ y ∈ R₀.image f, simplex ((W₀.image f).erase y) := SetLike.ext fun τ ↦ by
    rw [mem_map_iff, mem_biSup_pillow]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      obtain ⟨v, hvR, hv_er⟩ := (mem_biSup_pillow R₀ _).mp hσ
      refine ⟨f v, mem_image_of_mem f hvR, ?_⟩
      rw [← image_erase hf, ← map_simplex]
      exact mem_map_iff.mpr ⟨σ, hv_er, rfl⟩
    · rintro ⟨_, hy, hτ⟩
      obtain ⟨v, hvR, rfl⟩ := mem_image.mp hy
      rw [← image_erase hf, ← map_simplex] at hτ
      obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.mp hτ
      exact ⟨σ, (mem_biSup_pillow R₀ _).mpr ⟨v, hvR, hσ⟩, rfl⟩
  refine ⟨inf_eq_bot_iff_forall_singleton.mpr fun y hyW hyS ↦ ?_,
    fun hm ↦ ?_, ?_, ?_⟩
  · obtain ⟨x, hxW, rfl⟩ := mem_image.mp (singleton_mem_simplex.mp hyW)
    obtain ⟨σ, hσS, hEq⟩ := mem_map_iff.mp hyS
    obtain ⟨z, hzσ, hzx⟩ := mem_image.mp (hEq.symm ▸ mem_singleton_self (f x))
    exact inf_eq_bot_iff_forall_singleton.mp hdis x (singleton_mem_simplex.mpr hxW)
      (hf hzx ▸ singleton_mem_of_mem hσS hzσ)
  · obtain ⟨σ, hσM, hEq⟩ := mem_map_iff.mp hm
    exact hR_not (image_injective hf hEq ▸ hσM)
  · rw [← map_simplex, ← map_disjJoin, ← hmap_inf, hinter, map_disjJoin, hbiSup_map]
  · rw [← PaperLib.PreAbstractSimplicialComplex.map_pseudomanifoldBoundary M k hf,
      ← map_simplex, ← map_disjJoin, ← hmap_inf]
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.mp hτ
    exact mem_map_iff.mpr ⟨σ, hbdry hσ, rfl⟩

private lemma pillowProp_map_equiv {κ : Type*} [DecidableEq κ] {m' : ℕ}
    {S : PreAbstractSimplicialComplex κ} (e : κ ≃ κ) (h : PillowProp m' S) :
    PillowProp m' (S.map e) := by
  intro k M W₀ R₀ hMm hMf hRW hR1 hRW_lt hk hdis hR_not hinter hbdry
  have hfwd : ∀ X : PreAbstractSimplicialComplex κ, (X.map e.symm).map e = X := fun X ↦ by
    rw [map_map, e.self_comp_symm, map_id]
  have hS_symm : (S.map e).map e.symm = S := by
    rw [map_map, e.symm_comp_self, map_id]
  obtain ⟨hdis', hR'_not, hinter', hbdry'⟩ :=
    pillow_hypotheses_map e.symm.injective hdis hR_not hinter hbdry
  rw [hS_symm] at hdis' hinter' hbdry'
  have hM'_man : (M.map e.symm).IsCombinatorialManifold k :=
    (isCombinatorialManifold_map_iff e.symm.injective).mpr hMm
  have hse := (h k (M.map e.symm) (W₀.image e.symm) (R₀.image e.symm)
    hM'_man ((finite_faces_map_iff_of_injOn _ e.symm.injective.injOn).mpr hMf)
    (image_subset_image hRW)
    (by rwa [card_image_of_injective _ e.symm.injective])
    (by rwa [card_image_of_injective _ e.symm.injective,
      card_image_of_injective _ e.symm.injective])
    (by rwa [card_image_of_injective _ e.symm.injective])
    hdis' hR'_not hinter' hbdry').map e e.injective
  have hW_img : (W₀.image e.symm).image e = W₀ := by
    simp [image_image, e.self_comp_symm]
  simpa only [map_sup_pillow, map_disjJoin, map_simplex, hW_img, hfwd] using hse

private lemma pillowProp_simplexBoundary {κ : Type*} [DecidableEq κ] [Infinite κ]
    {γ : Finset κ} {m' : ℕ} (hγ : γ.card = m' + 2) :
    PillowProp m' (simplexBoundary γ) := by
  intro k M W₀ R₀ hMm hMf hRW hR1 hRW_lt hk hdis hR_not hinter hbdry
  have hdis_Wγ : Disjoint W₀ γ := disjoint_left.mpr fun x hxW hxγ ↦
    inf_eq_bot_iff_forall_singleton.mp hdis x (singleton_mem_simplex.mpr hxW)
      (singleton_mem_simplexBoundary.mpr ⟨hxγ, fun hEq ↦ by
        have hc := congrArg card hEq
        rw [hγ, card_singleton] at hc
        omega⟩)
  have hk1 : 1 ≤ k := by omega
  let M_step : Finset κ → PreAbstractSimplicialComplex κ := fun T ↦
    M ⊔ ⨆ y ∈ T, simplex (W₀ ∪ γ.erase y)
  have hstep : ∀ T : Finset κ, T ⊆ γ →
      StellarEquivalent M (M_step T) ∧
      (∀ ρ : Finset κ, ρ.card = k → ρ ∈ M.pseudomanifoldBoundary k →
        (∀ y ∈ T, ¬ ρ ⊆ W₀ ∪ γ.erase y) → ρ ∈ (M_step T).pseudomanifoldBoundary k) ∧
      (∀ y ∈ T, ∀ z ∈ γ \ T,
        simplex (W₀ ∪ (γ.erase y).erase z) ≤ (M_step T).pseudomanifoldBoundary k) := by
    intro T
    refine Finset.induction_on T ?_ ?_
    · intro _
      have hM0 : M_step ∅ = M := by
        simp only [M_step, biSup_empty_pillow, sup_bot_eq]
      rw [hM0]
      exact ⟨.refl M, fun _ _ hρ _ ↦ hρ, fun _ hy ↦ absurd hy (notMem_empty _)⟩
    · intro y₀ T hy₀T ih hins_sub
      have hy₀γ : y₀ ∈ γ := hins_sub (mem_insert_self y₀ T)
      have hTγ : T ⊆ γ := (subset_insert y₀ T).trans hins_sub
      obtain ⟨hse_T, hbdry_M_T, hbdry_T⟩ := ih hTγ
      have hMT_man : (M_step T).IsCombinatorialManifold k :=
        hse_T.isCombinatorialManifold_iff.mp hMm
      have hMT_fin : (M_step T).faces.Finite := hse_T.finite_faces_iff.mp hMf
      let F₀ := W₀ ∪ γ.erase y₀
      let R' := R₀ ∪ T
      have hT_le : T.card + 1 ≤ m' + 2 := by
        rw [← hγ, ← card_insert_of_notMem hy₀T]
        exact card_le_card hins_sub
      have hF₀c : F₀.card = k + 1 := by
        rw [card_union_of_disjoint (hdis_Wγ.mono_right (erase_subset y₀ γ)),
          card_erase_of_mem hy₀γ, hγ]
        omega
      have hR'F₀ : R' ⊆ F₀ := union_subset (hRW.trans subset_union_left) fun y hyT ↦
        mem_union_right W₀ (mem_erase.mpr ⟨fun e ↦ hy₀T (e ▸ hyT), hTγ hyT⟩)
      have hR'c : R'.card = R₀.card + T.card :=
        card_union_of_disjoint ((hdis_Wγ.mono_left hRW).mono_right hTγ)
      have hR'1 : 1 ≤ R'.card := by omega
      have hR'k : R'.card ≤ k := by omega
      have her_R₀ : ∀ v ∈ R₀, F₀.erase v = W₀.erase v ∪ γ.erase y₀ := fun v hv ↦ by
        rw [erase_union_distrib,
          erase_eq_of_notMem (fun h ↦ disjoint_left.mp hdis_Wγ (hRW hv) (erase_subset y₀ γ h))]
      have her_T : ∀ y ∈ T, F₀.erase y = W₀ ∪ (γ.erase y).erase y₀ := fun y hyT ↦ by
        rw [erase_union_distrib,
          erase_eq_of_notMem (fun h ↦ disjoint_left.mp hdis_Wγ h (hTγ hyT)), erase_right_comm]
      have hinter_step : M_step T ⊓ simplex F₀ = ⨆ z ∈ R', simplex (F₀.erase z) := by
        refine SetLike.ext fun σ ↦ ?_
        rw [mem_inf, mem_biSup_pillow]
        constructor
        · rintro ⟨hσMT, hσF₀⟩
          obtain ⟨hσne, hσ_sub⟩ := mem_simplex.mp hσF₀
          rcases mem_sup.mp hσMT with hσM | hσ_prev
          · have hσ_sb : σ ∈ M ⊓ disjJoin (simplex W₀) (simplexBoundary γ) := by
              refine mem_inf.mpr ⟨hσM, ?_⟩
              have hF₀_mem : σ ∈ disjJoin (simplex W₀) (simplex (γ.erase y₀)) := by
                rwa [disjJoin_simplex]
              refine disjJoin_mono le_rfl (fun τ hτ ↦ ?_) hF₀_mem
              rw [simplexBoundary_eq_biSup_erase (by omega : 2 ≤ γ.card)]
              exact (mem_biSup_pillow γ _).mpr ⟨y₀, hy₀γ, hτ⟩
            rw [hinter, disjJoin_biSup_left R₀ _ _ (card_pos.mp hR1), mem_biSup_pillow] at hσ_sb
            obtain ⟨v, hvR, hv_mem⟩ := hσ_sb
            refine ⟨v, mem_union_left T hvR, mem_simplex.mpr ⟨hσne, ?_⟩⟩
            rw [her_R₀ v hvR]
            intro x hxσ
            rcases mem_union.mp (hσ_sub hxσ) with hxW | hxγ
            · have hxv : x ≠ v := by
                rcases mem_disjJoin_iff.mp hv_mem with h1 | h2 | ⟨α, hα, β, hβ, hEq⟩
                · exact (mem_erase.mp ((mem_simplex.mp h1).2 hxσ)).1
                · exact fun e ↦ disjoint_left.mp hdis_Wγ (e ▸ hxW)
                    ((mem_simplexBoundary.mp h2).2.subset hxσ)
                · rcases mem_union.mp (hEq ▸ hxσ) with hxα | hxβ
                  · exact (mem_erase.mp ((mem_simplex.mp hα).2 hxα)).1
                  · exact fun e ↦ disjoint_left.mp hdis_Wγ (e ▸ hxW)
                      ((mem_simplexBoundary.mp hβ).2.subset hxβ)
              exact mem_union_left _ (mem_erase.mpr ⟨hxv, hxW⟩)
            · exact mem_union_right _ hxγ
          · obtain ⟨y, hyT, hy_mem⟩ := (mem_biSup_faces_pillow T _).mp hσ_prev
            refine ⟨y, mem_union_right R₀ hyT, mem_simplex.mpr ⟨hσne, ?_⟩⟩
            rw [her_T y hyT]
            intro x hxσ
            rcases mem_union.mp (hσ_sub hxσ) with hxW | hxγ
            · exact mem_union_left _ hxW
            · have hxy : x ≠ y := fun e ↦ by
                rcases mem_union.mp ((mem_simplex.mp hy_mem).2 hxσ) with hxW' | hxγ'
                · exact disjoint_left.mp hdis_Wγ hxW' (e ▸ hTγ hyT)
                · exact notMem_erase y γ (e ▸ hxγ')
              have hxy₀ : x ≠ y₀ := (mem_erase.mp hxγ).1
              exact mem_union_right _ (mem_erase.mpr
                ⟨hxy₀, mem_erase.mpr ⟨hxy, erase_subset y₀ γ hxγ⟩⟩)
        · rintro ⟨z, hzR', hσ⟩
          obtain ⟨hσne, hσ_sub⟩ := mem_simplex.mp hσ
          refine ⟨?_, mem_simplex.mpr ⟨hσne, hσ_sub.trans (erase_subset z F₀)⟩⟩
          rcases mem_union.mp hzR' with hzR₀ | hzT
          · left
            have hmem : σ ∈ disjJoin (simplex (W₀.erase z)) (simplexBoundary γ) := by
              have hσ_join : σ ∈ disjJoin (simplex (W₀.erase z)) (simplex (γ.erase y₀)) := by
                rwa [disjJoin_simplex, ← her_R₀ z hzR₀]
              refine disjJoin_mono le_rfl (fun τ hτ ↦ ?_) hσ_join
              rw [simplexBoundary_eq_biSup_erase (by omega : 2 ≤ γ.card)]
              exact (mem_biSup_pillow γ _).mpr ⟨y₀, hy₀γ, hτ⟩
            have hmem_inf : σ ∈ M ⊓ disjJoin (simplex W₀) (simplexBoundary γ) := by
              rw [hinter, disjJoin_biSup_left R₀ _ _ (card_pos.mp hR1), mem_biSup_pillow]
              exact ⟨z, hzR₀, hmem⟩
            exact (mem_inf.mp hmem_inf).1
          · right
            refine (mem_biSup_pillow T _).mpr ⟨z, hzT, mem_simplex.mpr ⟨hσne, ?_⟩⟩
            rw [her_T z hzT] at hσ_sub
            exact hσ_sub.trans (union_subset_union Subset.rfl (erase_subset y₀ (γ.erase z)))
      have hbdry_step : M_step T ⊓ simplex F₀ ≤ (M_step T).pseudomanifoldBoundary k := by
        rw [hinter_step]
        intro σ hσ
        obtain ⟨z, hzR', hσz⟩ := (mem_biSup_faces_pillow R' _).mp hσ
        rcases mem_union.mp hzR' with hzR₀ | hzT
        · let ρ₀ := F₀.erase z
          have hρ₀c : ρ₀.card = k := by
            rw [card_erase_of_mem (hR'F₀ hzR'), hF₀c]
            omega
          have hρ₀_pos : 0 < ρ₀.card := by
            rw [hρ₀c]
            omega
          have hρ₀_Mbdry : ρ₀ ∈ M.pseudomanifoldBoundary k := by
            apply hbdry
            rw [hinter, disjJoin_biSup_left R₀ _ _ (card_pos.mp hR1), mem_biSup_faces_pillow]
            refine ⟨z, hzR₀, ?_⟩
            have hjoin_mem : ρ₀ ∈ disjJoin (simplex (W₀.erase z)) (simplex (γ.erase y₀)) := by
              rw [disjJoin_simplex]
              dsimp only [ρ₀]
              rw [← her_R₀ z hzR₀]
              exact self_mem_simplex.mpr (card_pos.mp hρ₀_pos)
            refine disjJoin_mono le_rfl (fun τ hτ ↦ ?_) hjoin_mem
            rw [simplexBoundary_eq_biSup_erase (by omega : 2 ≤ γ.card)]
            exact (mem_biSup_pillow γ _).mpr ⟨y₀, hy₀γ, hτ⟩
          have hρ₀_avoid : ∀ y ∈ T, ¬ ρ₀ ⊆ W₀ ∪ γ.erase y := fun y hyT hsub ↦ by
            have hy_in : y ∈ ρ₀ := by
              dsimp only [ρ₀]
              rw [her_R₀ z hzR₀]
              exact mem_union_right _ (mem_erase.mpr ⟨fun e ↦ hy₀T (e ▸ hyT), hTγ hyT⟩)
            rcases mem_union.mp (hsub hy_in) with hyW | hy_er
            · exact disjoint_left.mp hdis_Wγ hyW (hTγ hyT)
            · exact notMem_erase y γ hy_er
          have hρ₀_MT := hbdry_M_T ρ₀ hρ₀c hρ₀_Mbdry hρ₀_avoid
          exact (((M_step T).pseudomanifoldBoundary k).isRelLowerSet_faces hρ₀_MT).2
            (mem_simplex.mp hσz).2 (mem_simplex.mp hσz).1
        · rw [her_T z hzT] at hσz
          exact hbdry_T z hzT y₀ (mem_sdiff.mpr ⟨hy₀γ, hy₀T⟩) hσz
      have hM_ins_eq : M_step (insert y₀ T) = M_step T ⊔ simplex F₀ := by
        simp only [M_step, biSup_insert_pillow]
        ac_rfl
      have hse_next : StellarEquivalent M (M_step (insert y₀ T)) :=
        hse_T.trans (hM_ins_eq ▸ hMT_man.stellarEquivalent_sup_simplex hMT_fin hk1 hF₀c
          hR'F₀ hR'1 hR'k hinter_step hbdry_step)
      refine ⟨hse_next, ?_, ?_⟩
      · intro ρ hρc hρM hρ_avoid
        rw [hM_ins_eq, mem_pseudomanifoldBoundary_sup_simplex_iff hMT_man hk1 hF₀c
          hR'F₀ hR'1 hR'k hinter_step hbdry_step hρc]
        exact Or.inl ⟨hbdry_M_T ρ hρc hρM (fun y hyT ↦ hρ_avoid y (mem_insert_of_mem hyT)),
          hρ_avoid y₀ (mem_insert_self y₀ T)⟩
      · intro y hy_ins z hz_sdiff
        have hzγ : z ∈ γ := (mem_sdiff.mp hz_sdiff).1
        have hz_not_ins : z ∉ insert y₀ T := (mem_sdiff.mp hz_sdiff).2
        have hzy₀ : z ≠ y₀ := fun e ↦ hz_not_ins (e ▸ mem_insert_self y₀ T)
        have hzT : z ∉ T := fun h ↦ hz_not_ins (mem_insert_of_mem h)
        intro σ hσ
        obtain ⟨hσne, hσ_sub⟩ := mem_simplex.mp hσ
        rcases mem_insert.mp hy_ins with hy_eq | hyT
        · subst hy_eq
          have hρc : (W₀ ∪ (γ.erase y).erase z).card = k := by
            rw [card_union_of_disjoint (hdis_Wγ.mono_right
              ((erase_subset z _).trans (erase_subset y γ))),
              card_erase_of_mem (mem_erase.mpr ⟨hzy₀, hzγ⟩), card_erase_of_mem hy₀γ, hγ]
            omega
          have hρ_er : W₀ ∪ (γ.erase y).erase z = F₀.erase z := by
            rw [erase_union_distrib, erase_eq_of_notMem
              (fun h ↦ disjoint_left.mp hdis_Wγ h hzγ)]
          have hz_sdiff_F₀ : z ∈ F₀ \ R' := mem_sdiff.mpr
            ⟨mem_union_right W₀ (mem_erase.mpr ⟨hzy₀, hzγ⟩),
              fun hzR' ↦ (mem_union.mp hzR').elim
                (fun hzR₀ ↦ disjoint_left.mp hdis_Wγ (hRW hzR₀) hzγ) hzT⟩
          have hρ_mem : W₀ ∪ (γ.erase y).erase z ∈
              (M_step (insert y T)).pseudomanifoldBoundary k := by
            rw [hM_ins_eq, mem_pseudomanifoldBoundary_sup_simplex_iff hMT_man hk1 hF₀c
              hR'F₀ hR'1 hR'k hinter_step hbdry_step hρc]
            exact Or.inr ⟨z, hz_sdiff_F₀, hρ_er⟩
          exact (((M_step (insert y T)).pseudomanifoldBoundary k).isRelLowerSet_faces hρ_mem).2
            hσ_sub hσne
        · let ρ_yz := W₀ ∪ (γ.erase y).erase z
          have hy_ne_y₀ : y ≠ y₀ := fun e ↦ hy₀T (e ▸ hyT)
          have hy_ne_z : y ≠ z := fun e ↦ hzT (e ▸ hyT)
          have hρc : ρ_yz.card = k := by
            rw [card_union_of_disjoint (hdis_Wγ.mono_right
              ((erase_subset z _).trans (erase_subset y γ))),
              card_erase_of_mem (mem_erase.mpr ⟨hy_ne_z.symm, hzγ⟩),
              card_erase_of_mem (hTγ hyT), hγ]
            omega
          have hρ_pos : 0 < ρ_yz.card := by
            rw [hρc]
            omega
          have hρ_prev : ρ_yz ∈ (M_step T).pseudomanifoldBoundary k :=
            hbdry_T y hyT z (mem_sdiff.mpr ⟨hzγ, hzT⟩) (self_mem_simplex.mpr (card_pos.mp hρ_pos))
          have hρ_not_F₀ : ¬ ρ_yz ⊆ F₀ := fun hsub ↦ by
            have hy₀_in : y₀ ∈ ρ_yz := mem_union_right W₀
              (mem_erase.mpr ⟨hzy₀.symm, mem_erase.mpr ⟨hy_ne_y₀.symm, hy₀γ⟩⟩)
            rcases mem_union.mp (hsub hy₀_in) with hy₀W | hy₀_er
            · exact disjoint_left.mp hdis_Wγ hy₀W hy₀γ
            · exact notMem_erase y₀ γ hy₀_er
          have hρ_mem : ρ_yz ∈ (M_step (insert y₀ T)).pseudomanifoldBoundary k := by
            rw [hM_ins_eq, mem_pseudomanifoldBoundary_sup_simplex_iff hMT_man hk1 hF₀c
              hR'F₀ hR'1 hR'k hinter_step hbdry_step hρc]
            exact Or.inl ⟨hρ_prev, hρ_not_F₀⟩
          exact (((M_step (insert y₀ T)).pseudomanifoldBoundary k).isRelLowerSet_faces hρ_mem).2
            hσ_sub hσne
  have hfinal := (hstep γ Subset.rfl).1
  have hM_gamma_eq : M_step γ = M ⊔ disjJoin (simplex W₀) (simplexBoundary γ) := by
    simp only [M_step]
    congr 1
    rw [simplexBoundary_eq_biSup_erase (by omega : 2 ≤ γ.card), disjJoin_comm,
      disjJoin_biSup_left γ _ (simplex W₀) (card_pos.mp (by omega))]
    refine SetLike.ext fun σ ↦ ?_
    rw [mem_biSup_pillow, mem_biSup_pillow]
    exact exists_congr fun y ↦ and_congr_right fun _ ↦ by
      rw [disjJoin_comm, disjJoin_simplex]
  rwa [hM_gamma_eq] at hfinal

private lemma pillowProp_of_stellarSubdivision {κ : Type*} [DecidableEq κ] [Infinite κ]
    {S : PreAbstractSimplicialComplex κ} {τ : Finset κ} {u : κ} {m' : ℕ}
    (hS : IsCombinatorialSphere S m') (hτ : τ ∈ S) (hu : ({u} : Finset κ) ∉ S)
    (ih : PillowProp m' (stellarSubdivision S τ u)) : PillowProp m' S := by
  intro k M W₀ R₀ hMm hMf hRW hR1 hRW_lt hk hdis hR_not hinter hbdry
  have hτne : τ.Nonempty := (S.isRelLowerSet_faces hτ).1
  have hk1 : 1 ≤ k := by omega
  obtain ⟨u', _, hu'_not⟩ := exists_fresh_vertex
    (finite_faces_sup_pillow (finite_faces_sup_pillow hMf (finite_faces_simplex W₀))
      (finite_faces_sup_pillow hS.finite_faces
        (finite_faces_stellarSubdivision (σ := τ) (v := u) hS.finite_faces))) {u}
  have hu'M : ({u'} : Finset κ) ∉ M := fun h ↦ hu'_not (Or.inl (Or.inl h))
  have hu'W₀ : u' ∉ W₀ := fun h ↦ hu'_not (Or.inl (Or.inr (singleton_mem_simplex.mpr h)))
  have hu'S : ({u'} : Finset κ) ∉ S := fun h ↦ hu'_not (Or.inr (Or.inl h))
  have hswap_S : (stellarSubdivision S τ u).map (Equiv.swap u u') = stellarSubdivision S τ u' := by
    rw [map_stellarSubdivision (Equiv.swap u u') (Equiv.swap u u').injective,
      Equiv.swap_apply_left,
      show S.map (Equiv.swap u u') = S from
        (map_congr (g := id) fun x hx ↦ Equiv.swap_apply_of_ne_of_ne
          (fun e : x = u ↦ hu (e ▸ hx)) (fun e : x = u' ↦ hu'S (e ▸ hx))).trans map_id,
      show τ.image (Equiv.swap u u') = τ from
        (image_congr (g := id) fun x hx ↦ Equiv.swap_apply_of_ne_of_ne
          (fun e : x = u ↦ notMem_of_singleton_notMem hu hτ (e ▸ hx))
          (fun e : x = u' ↦ notMem_of_singleton_notMem hu'S hτ (e ▸ hx))).trans image_id]
  have ih' : PillowProp m' (stellarSubdivision S τ u') :=
    hswap_S ▸ pillowProp_map_equiv (Equiv.swap u u') ih
  let S' := stellarSubdivision S τ u'
  let M' := stellarSubdivision M τ u'
  have hτ_in_M : τ ∈ M := (mem_inf.mp (hinter.symm ▸ right_le_disjJoin _ S hτ)).1
  have hτ_dis_W₀ : simplex τ ⊓ simplex W₀ = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_right _ (simplex_le_iff.mpr fun _ ↦ hτ)).trans
      ((inf_comm _ _).trans hdis).le)
  have hbiSup_le_W₀ : (⨆ v ∈ R₀, simplex (W₀.erase v)) ≤ simplex W₀ := fun σ hσ ↦ by
    obtain ⟨v, _, hv⟩ := (mem_biSup_faces_pillow R₀ _).mp hσ
    exact simplex_mono (erase_subset v W₀) hv
  have hτ_dis_er : simplex τ ⊓ (⨆ v ∈ R₀, simplex (W₀.erase v)) = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_left _ hbiSup_le_W₀).trans hτ_dis_W₀.le)
  have her_dis_S : (⨆ v ∈ R₀, simplex (W₀.erase v)) ⊓ S = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_right S hbiSup_le_W₀).trans hdis.le)
  have hu'_not_er : ({u'} : Finset κ) ∉ ⨆ v ∈ R₀, simplex (W₀.erase v) := fun h ↦
    hu'W₀ (singleton_mem_simplex.mp (hbiSup_le_W₀ h))
  have hdis' : simplex W₀ ⊓ S' = ⊥ :=
    inf_eq_bot_iff_forall_singleton.mpr fun x hxW hxS' ↦ by
      by_cases hxu' : x = u'
      · exact hu'W₀ (hxu' ▸ singleton_mem_simplex.mp hxW)
      · exact inf_eq_bot_iff_forall_singleton.mp hdis x hxW
          ((mem_stellarSubdivision_iff_of_notMem (by simpa [eq_comm] using hxu')).mp hxS').1
  have hR_not' : R₀ ∉ M' := by
    rw [mem_stellarSubdivision_iff_of_notMem (fun h ↦ hu'W₀ (hRW h))]
    exact fun h ↦ hR_not h.1
  have hinter' : M' ⊓ disjJoin (simplex W₀) S' =
      disjJoin (⨆ v ∈ R₀, simplex (W₀.erase v)) S' := by
    rw [← stellarSubdivision_disjJoin_right hdis hτne hτ_dis_W₀
        (fun h ↦ hu'W₀ (singleton_mem_simplex.mp h)),
      ← stellarSubdivision_inf, hinter,
      stellarSubdivision_disjJoin_right her_dis_S hτne hτ_dis_er hu'_not_er]
  have hbdry' : M' ⊓ disjJoin (simplex W₀) S' ≤ M'.pseudomanifoldBoundary k := by
    rw [← stellarSubdivision_disjJoin_right hdis hτne hτ_dis_W₀
        (fun h ↦ hu'W₀ (singleton_mem_simplex.mp h)),
      ← stellarSubdivision_inf,
      PaperLib.PreAbstractSimplicialComplex.pseudomanifoldBoundary_stellarSubdivision
        hk1 hMm.isPure hu'M]
    exact stellarSubdivision_mono hbdry
  have hsd_sup : stellarSubdivision (M ⊔ disjJoin (simplex W₀) S) τ u' =
      M' ⊔ disjJoin (simplex W₀) S' := by
    rw [stellarSubdivision_sup, stellarSubdivision_disjJoin_right hdis hτne hτ_dis_W₀
      (fun h ↦ hu'W₀ (singleton_mem_simplex.mp h))]
  have hu'_not_sup : ({u'} : Finset κ) ∉ M ⊔ disjJoin (simplex W₀) S := by
    rw [mem_sup, singleton_mem_disjJoin_iff, singleton_mem_simplex]
    exact fun h ↦ h.elim hu'M (fun h' ↦ h'.elim hu'W₀ hu'S)
  have hM'_man : M'.IsCombinatorialManifold k :=
    (stellarEquivalent_stellarSubdivision hτ_in_M hu'M).isCombinatorialManifold_iff.mp hMm
  have hmid := ih' k M' W₀ R₀ hM'_man (finite_faces_stellarSubdivision hMf)
    hRW hR1 hRW_lt hk hdis' hR_not' hinter' hbdry'
  exact (stellarEquivalent_stellarSubdivision hτ_in_M hu'M).trans
    (hmid.trans
      (hsd_sup ▸ (stellarEquivalent_stellarSubdivision (Or.inl hτ_in_M) hu'_not_sup).symm))

private lemma stellarSubdivision_disjJoin_simplex_pair {κ : Type*} [DecidableEq κ]
    {U : Finset κ} {x y w : κ} {L₂ : PreAbstractSimplicialComplex κ}
    (hxy : x ≠ y) (hxU : x ∉ U) (hyU : y ∉ U) (_hwU : w ∉ U) (_hwx : w ≠ x) (_hwy : w ≠ y)
    (hdis_UL₂ : simplex U ⊓ L₂ = ⊥) (hdis_xyL₂ : simplex ({x, y} : Finset κ) ⊓ L₂ = ⊥)
    (hwL₂ : ({w} : Finset κ) ∉ L₂) :
    stellarSubdivision (disjJoin (simplex (U ∪ {x, y})) L₂) {x, y} w =
      disjJoin (simplex (insert w U)) (disjJoin (point x ⊔ point y) L₂) := by
  have hdis_all : simplex (U ∪ {x, y}) ⊓ L₂ = ⊥ := by
    rw [← disjJoin_simplex, disjJoin_inf_eq_bot_iff]
    exact ⟨hdis_UL₂, hdis_xyL₂⟩
  have her_x : insert w ((U ∪ {x, y}).erase x) = insert y (insert w U) := by
    ext a
    simp only [mem_insert, mem_erase, mem_union, mem_singleton]
    refine ⟨fun h ↦ h.elim (fun e ↦ Or.inr (Or.inl e)) fun ⟨hax, ha⟩ ↦
      ha.elim (fun hU ↦ Or.inr (Or.inr hU)) (fun hxy' ↦ Or.inl (hxy'.resolve_left hax)),
      fun h ↦ h.elim (fun e ↦ Or.inr ⟨e ▸ hxy.symm, Or.inr (Or.inr e)⟩)
        (fun hw' ↦ hw'.elim Or.inl (fun hU ↦ Or.inr ⟨fun e ↦ hxU (e ▸ hU), Or.inl hU⟩))⟩
  have her_y : insert w ((U ∪ {x, y}).erase y) = insert x (insert w U) := by
    ext a
    simp only [mem_insert, mem_erase, mem_union, mem_singleton]
    refine ⟨fun h ↦ h.elim (fun e ↦ Or.inr (Or.inl e)) fun ⟨hay, ha⟩ ↦
      ha.elim (fun hU ↦ Or.inr (Or.inr hU)) (fun hxy' ↦ Or.inl (hxy'.resolve_right hay)),
      fun h ↦ h.elim (fun e ↦ Or.inr ⟨e ▸ hxy, Or.inr (Or.inl e)⟩)
        (fun hw' ↦ hw'.elim Or.inl (fun hU ↦ Or.inr ⟨fun e ↦ hyU (e ▸ hU), Or.inl hU⟩))⟩
  rw [stellarSubdivision_disjJoin_left hdis_all (insert_nonempty x {y}) hdis_xyL₂ hwL₂,
    stellarSubdivision_simplex_of_subset (insert_nonempty x {y}) subset_union_right,
    biSup_insert_pillow, biSup_singleton_pillow, her_x, her_y,
    ← disjJoin_point_simplex y, ← disjJoin_point_simplex x,
    disjJoin_comm (point y), disjJoin_comm (point x), ← disjJoin_sup_right, sup_comm,
    disjJoin_assoc]

private lemma pillowProp_stellarSubdivision_edge {κ : Type*} [DecidableEq κ] [Infinite κ]
    {S : PreAbstractSimplicialComplex κ} {x y u : κ} {m' : ℕ}
    (hS : IsCombinatorialSphere S m') (hxy_ne : x ≠ y)
    (hxyS : ({x, y} : Finset κ) ∈ S) (huS : ({u} : Finset κ) ∉ S)
    (outer_ih : ∀ m'' < m', ∀ E : PreAbstractSimplicialComplex κ,
      IsCombinatorialSphere E m'' → PillowProp m'' E)
    (inner_ih : PillowProp m' S) :
    PillowProp m' (stellarSubdivision S {x, y} u) := by
  intro k M' W₀ R₀ hM'm hM'f hRW hR1 hRW_lt hk hdis' hR_not' hinter' hbdry'
  let S' := stellarSubdivision S {x, y} u
  have hm'1 : 1 ≤ m' := by
    have hle := hS.isPure.card_le hxyS
    rw [card_pair hxy_ne] at hle
    omega
  have hk1 : 1 ≤ k := by omega
  have hu_S' : ({u} : Finset κ) ∈ S' := singleton_mem_stellarSubdivision_iff.mpr hxyS
  have hux : u ≠ x := fun e ↦ huS (e ▸ singleton_mem_of_mem hxyS (mem_insert_self x {y}))
  have huy : u ≠ y := fun e ↦ huS (e ▸ singleton_mem_of_mem hxyS
    (mem_insert_of_mem (mem_singleton_self y)))
  have hx_S' : ({x} : Finset κ) ∈ S' :=
    (mem_stellarSubdivision_iff_of_notMem (by simpa [eq_comm] using hux)).mpr
      ⟨singleton_mem_of_mem hxyS (mem_insert_self x {y}), fun hs ↦ hxy_ne
        (mem_singleton.mp (hs (mem_insert_of_mem (mem_singleton_self y)))).symm⟩
  have hy_S' : ({y} : Finset κ) ∈ S' :=
    (mem_stellarSubdivision_iff_of_notMem (by simpa [eq_comm] using huy)).mpr
      ⟨singleton_mem_of_mem hxyS (mem_insert_of_mem (mem_singleton_self y)), fun hs ↦ hxy_ne
        (mem_singleton.mp (hs (mem_insert_self x {y})))⟩
  have huW₀ : u ∉ W₀ := fun h ↦
    inf_eq_bot_iff_forall_singleton.mp hdis' u (singleton_mem_simplex.mpr h) hu_S'
  have hxW₀ : x ∉ W₀ := fun h ↦
    inf_eq_bot_iff_forall_singleton.mp hdis' x (singleton_mem_simplex.mpr h) hx_S'
  have hyW₀ : y ∉ W₀ := fun h ↦
    inf_eq_bot_iff_forall_singleton.mp hdis' y (singleton_mem_simplex.mpr h) hy_S'
  have hdis_S : simplex W₀ ⊓ S = ⊥ :=
    inf_eq_bot_iff_forall_singleton.mpr fun z hzW hzS ↦ by
      have hzu : z ≠ u := fun e ↦ huS (e ▸ hzS)
      have hzS' : ({z} : Finset κ) ∈ S' :=
        (mem_stellarSubdivision_iff_of_notMem (by simpa [eq_comm] using hzu)).mpr
          ⟨hzS, fun hs ↦ by
            have hc := card_le_card hs
            rw [card_pair hxy_ne, card_singleton] at hc
            omega⟩
      exact inf_eq_bot_iff_forall_singleton.mp hdis' z hzW hzS'
  have hxy_not_WS' : ({x, y} : Finset κ) ∉ disjJoin (simplex W₀) S' :=
    notMem_disjJoin_of_inf_eq_bot (insert_nonempty x {y})
      (inf_eq_bot_iff_forall_singleton.mpr fun z hzxy hzW ↦
        (mem_insert.mp (singleton_mem_simplex.mp hzxy)).elim
          (fun e ↦ hxW₀ (e ▸ singleton_mem_simplex.mp hzW))
          (fun e ↦ hyW₀ (mem_singleton.mp e ▸ singleton_mem_simplex.mp hzW)))
      (self_notMem_stellarSubdivision (by simp [hux, huy]))
  obtain ⟨t₀, ht₀_avoid, ht₀_not⟩ := exists_fresh_vertex
    (finite_faces_sup_pillow (finite_faces_sup_pillow hM'f (finite_faces_simplex W₀))
      (finite_faces_sup_pillow hS.finite_faces
        (finite_faces_stellarSubdivision (σ := {x, y}) (v := u) hS.finite_faces))) {u, x, y}
  have ht₀M' : ({t₀} : Finset κ) ∉ M' := fun h ↦ ht₀_not (Or.inl (Or.inl h))
  have ht₀W₀ : t₀ ∉ W₀ := fun h ↦ ht₀_not (Or.inl (Or.inr (singleton_mem_simplex.mpr h)))
  have ht₀S' : ({t₀} : Finset κ) ∉ S' := fun h ↦ ht₀_not (Or.inr (Or.inr h))
  have hsd_WS'_t₀ : stellarSubdivision (disjJoin (simplex W₀) S') {x, y} t₀ =
      disjJoin (simplex W₀) S' :=
    stellarSubdivision_eq_self_of_notMem
      (by rw [singleton_mem_disjJoin_iff, singleton_mem_simplex]
          exact fun h ↦ h.elim ht₀W₀ ht₀S')
      (insert_nonempty x {y}) hxy_not_WS'
  have hbiSup_le_W₀ : (⨆ v ∈ R₀, simplex (W₀.erase v)) ≤ simplex W₀ := fun σ hσ ↦ by
    obtain ⟨v, _, hv⟩ := (mem_biSup_faces_pillow R₀ _).mp hσ
    exact simplex_mono (erase_subset v W₀) hv
  have hsd_rhs_t₀ : stellarSubdivision (disjJoin (⨆ v ∈ R₀, simplex (W₀.erase v)) S') {x, y} t₀ =
      disjJoin (⨆ v ∈ R₀, simplex (W₀.erase v)) S' :=
    stellarSubdivision_eq_self_of_notMem
      (by rw [singleton_mem_disjJoin_iff]
          exact fun h ↦ h.elim
            (fun hr ↦ ht₀W₀ (singleton_mem_simplex.mp (hbiSup_le_W₀ hr))) ht₀S')
      (insert_nonempty x {y})
      (fun h ↦ hxy_not_WS' (disjJoin_mono hbiSup_le_W₀ le_rfl h))
  let M'' := stellarSubdivision M' {x, y} t₀
  have hse_M'M'' : StellarEquivalent M' M'' ∧
      StellarEquivalent (M' ⊔ disjJoin (simplex W₀) S') (M'' ⊔ disjJoin (simplex W₀) S') := by
    by_cases hxyM' : ({x, y} : Finset κ) ∈ M'
    · have ht₀_not_sup : ({t₀} : Finset κ) ∉ M' ⊔ disjJoin (simplex W₀) S' := by
        rw [mem_sup, singleton_mem_disjJoin_iff, singleton_mem_simplex]
        exact fun h ↦ h.elim ht₀M' (fun h' ↦ h'.elim ht₀W₀ ht₀S')
      have hsd_sup : stellarSubdivision (M' ⊔ disjJoin (simplex W₀) S') {x, y} t₀ =
          M'' ⊔ disjJoin (simplex W₀) S' := by
        rw [stellarSubdivision_sup, hsd_WS'_t₀]
      exact ⟨stellarEquivalent_stellarSubdivision hxyM' ht₀M',
        hsd_sup ▸ stellarEquivalent_stellarSubdivision (Or.inl hxyM') ht₀_not_sup⟩
    · have hM''_eq : M'' = M' :=
        stellarSubdivision_eq_self_of_notMem ht₀M' (insert_nonempty x {y}) hxyM'
      rw [hM''_eq]
      exact ⟨.refl _, .refl _⟩
  have hxy_not_M'' : ({x, y} : Finset κ) ∉ M'' :=
    self_notMem_stellarSubdivision (by simp [show t₀ ≠ x from fun e ↦ ht₀_avoid (by simp [e]),
      show t₀ ≠ y from fun e ↦ ht₀_avoid (by simp [e])])
  have hM''m : M''.IsCombinatorialManifold k := hse_M'M''.1.isCombinatorialManifold_iff.mp hM'm
  have hM''f : M''.faces.Finite := hse_M'M''.1.finite_faces_iff.mp hM'f
  have hR_not'' : R₀ ∉ M'' := by
    rw [mem_stellarSubdivision_iff_of_notMem (fun h ↦ ht₀W₀ (hRW h))]
    exact fun h ↦ hR_not' h.1
  have hinter'' : M'' ⊓ disjJoin (simplex W₀) S' =
      disjJoin (⨆ v ∈ R₀, simplex (W₀.erase v)) S' := by
    rw [← hsd_WS'_t₀, ← stellarSubdivision_inf, hinter', hsd_rhs_t₀]
  have hbdry'' : M'' ⊓ disjJoin (simplex W₀) S' ≤ M''.pseudomanifoldBoundary k := by
    by_cases hxyM' : ({x, y} : Finset κ) ∈ M'
    · rw [PaperLib.PreAbstractSimplicialComplex.pseudomanifoldBoundary_stellarSubdivision
          hk1 hM'm.isPure ht₀M',
        ← hsd_WS'_t₀, ← stellarSubdivision_inf]
      exact stellarSubdivision_mono hbdry'
    · have hM''_eq : M'' = M' :=
        stellarSubdivision_eq_self_of_notMem ht₀M' (insert_nonempty x {y}) hxyM'
      simpa [hM''_eq] using hbdry'
  let L₂ := link S {x, y}
  have hS_eq : S = deletion S {x, y} ⊔ disjJoin (simplex {x, y}) L₂ := by
    conv_lhs => rw [← closedStar_sup_deletion (K := S) (σ := {x, y})]
    rw [sup_comm, closedStar_eq_disjJoin_simplex_link hxyS]
  have hS'_eq : S' = deletion S {x, y} ⊔
      disjJoin (point u) (disjJoin (point x ⊔ point y) L₂) := by
    dsimp only [S']
    rw [stellarSubdivision_eq_deletion_sup_disjJoin hxyS huS,
      closedStar_inf_deletion_eq_disjJoin hxyS, simplexBoundary_pair_eq_sup_point hxy_ne]
  have hL₂_card_le : ∀ β ∈ L₂, β.card ≤ m' - 1 := fun β hβ ↦ by
    rcases eq_or_lt_of_le hm'1 with rfl | hm'2
    · have hbot : L₂ = ⊥ := (hS.isPure.link_eq_bot_iff hxyS).mpr (card_pair hxy_ne)
      rw [hbot] at hβ
      exact False.elim hβ
    · have hL₂_sph : IsCombinatorialSphere L₂ (m' - 2) := by
        simpa [L₂, card_pair hxy_ne] using hS.link_isCombinatorialSphere hxyS (by
          rw [card_pair hxy_ne]
          omega)
      have hc := hL₂_sph.isPure.card_le hβ
      omega
  have hL₂_dis_xyu : simplex ({x, y, u} : Finset κ) ⊓ L₂ = ⊥ :=
    inf_eq_bot_iff_forall_singleton.mpr fun z hzxyu hzL₂ ↦ by
      have hdis_xy := (mem_link.mp hzL₂).2.1
      rcases mem_insert.mp (singleton_mem_simplex.mp hzxyu) with rfl | hzyu
      · exact disjoint_left.mp hdis_xy (mem_singleton_self z) (mem_insert_self z {y})
      · rcases mem_insert.mp hzyu with rfl | hzu
        · exact disjoint_left.mp hdis_xy (mem_singleton_self z)
            (mem_insert_of_mem (mem_singleton_self z))
        · exact huS (mem_singleton.mp hzu ▸ link_le hzL₂)
  have hL₂_dis_W₀ : simplex W₀ ⊓ L₂ = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_left _ link_le).trans hdis_S.le)
  let W_piece : κ → Finset κ := fun v ↦ W₀.erase v ∪ {x, y, u}
  let Q_piece : κ → PreAbstractSimplicialComplex κ := fun v ↦ disjJoin (simplex (W_piece v)) L₂
  let M_mid : Finset κ → PreAbstractSimplicialComplex κ := fun T ↦
    M'' ⊔ ⨆ v ∈ T, Q_piece v
  have hW_piece_c : ∀ v ∈ R₀, (W_piece v).card = W₀.card + 2 := fun v hv ↦ by
    have hdis_v : Disjoint (W₀.erase v) ({x, y, u} : Finset κ) := disjoint_right.mpr fun z hz h ↦
      (mem_insert.mp hz).elim (fun e ↦ hxW₀ (erase_subset v W₀ (e ▸ h))) fun hzyu ↦
        (mem_insert.mp hzyu).elim (fun e ↦ hyW₀ (erase_subset v W₀ (e ▸ h)))
          (fun hzu ↦ huW₀ (erase_subset v W₀ (mem_singleton.mp hzu ▸ h)))
    have hxyu_c : ({x, y, u} : Finset κ).card = 3 := by
      rw [card_insert_of_notMem (by simp [hxy_ne, hux.symm]), card_pair huy.symm]
    rw [card_union_of_disjoint hdis_v, card_erase_of_mem (hRW hv), hxyu_c]
    omega
  have hpure_AL₂ : ∀ A : Finset κ, A.card = W₀.card + 1 → simplex A ⊓ L₂ = ⊥ →
      (disjJoin (simplex A) L₂).IsPure (k - 1) := fun A hAc hAdis ↦ by
    rcases eq_or_lt_of_le hm'1 with rfl | hm'2
    · have hbot : L₂ = ⊥ := (hS.isPure.link_eq_bot_iff hxyS).mpr (card_pair hxy_ne)
      rw [hbot, disjJoin_bot_right]
      exact (isCombinatorialBall_simplex (n := k - 1) (by omega)).isPure
    · have hL₂_sph : IsCombinatorialSphere L₂ (m' - 2) := by
        simpa [L₂, card_pair hxy_ne] using hS.link_isCombinatorialSphere hxyS (by
          rw [card_pair hxy_ne]
          omega)
      rw [disjJoin_comm]
      have hdim : (m' - 2) + W₀.card + 1 = k - 1 := by omega
      exact (hdim ▸ hL₂_sph.disjJoin_ball_of_inf_eq_bot ((inf_comm _ _).trans hAdis)
        (isCombinatorialBall_simplex hAc)).isPure
  have hsub_er_S' : ∀ v₀ ∈ R₀, ∀ z ∈ ({x, y} : Finset κ),
      disjJoin (simplex ((W_piece v₀).erase z)) L₂ ≤ disjJoin (simplex (W₀.erase v₀)) S' :=
    fun v₀ _ z hzxy ↦ by
      have her_sub : (W_piece v₀).erase z ⊆
          W₀.erase v₀ ∪ insert u (({x, y} : Finset κ).erase z) := fun a ha ↦ by
        obtain ⟨haz, ha_in⟩ := mem_erase.mp ha
        rcases mem_union.mp ha_in with haW | haxyu
        · exact mem_union_left _ haW
        · rcases mem_insert.mp haxyu with rfl | hayu
          · exact mem_union_right _
              (mem_insert_of_mem (mem_erase.mpr ⟨haz, mem_insert_self a {y}⟩))
          · rcases mem_insert.mp hayu with rfl | hau
            · exact mem_union_right _ (mem_insert_of_mem
                (mem_erase.mpr ⟨haz, mem_insert_of_mem (mem_singleton_self a)⟩))
            · rw [mem_singleton.mp hau]
              exact mem_union_right _ (mem_insert_self u _)
      have hxy_er_le : simplex (({x, y} : Finset κ).erase z) ≤ point x ⊔ point y := by
        rcases mem_insert.mp hzxy with rfl | hzy
        · rw [erase_insert (by simp [hxy_ne]), simplex_singleton]
          exact le_sup_right
        · rw [mem_singleton.mp hzy, pair_comm x y, erase_insert (by simp [hxy_ne.symm]),
            simplex_singleton]
          exact le_sup_left
      refine (disjJoin_mono (simplex_mono her_sub) le_rfl).trans ?_
      rw [← disjJoin_simplex, disjJoin_assoc, ← disjJoin_point_simplex]
      refine disjJoin_mono le_rfl ?_
      rw [hS'_eq]
      refine le_sup_right.trans' ?_
      rw [← disjJoin_assoc (point u) (point x ⊔ point y) L₂]
      exact disjJoin_mono (disjJoin_mono le_rfl hxy_er_le) le_rfl
  have hshell_Q : ∀ (N : PreAbstractSimplicialComplex κ) (v₀ : κ) (R' : Finset κ),
      N.IsCombinatorialManifold k → N.faces.Finite → v₀ ∈ R₀ →
      R' ⊆ W_piece v₀ → 1 ≤ R'.card → R'.card + 1 ≤ (W_piece v₀).card → R' ∉ N →
      N ⊓ Q_piece v₀ = disjJoin (⨆ z ∈ R', simplex ((W_piece v₀).erase z)) L₂ →
      N ⊓ Q_piece v₀ ≤ N.pseudomanifoldBoundary k →
      StellarEquivalent N (N ⊔ Q_piece v₀) ∧
      (∀ ρ : Finset κ, ρ.card = k →
        (ρ ∈ (N ⊔ Q_piece v₀).pseudomanifoldBoundary k ↔
          (ρ ∈ N.pseudomanifoldBoundary k ∧ ρ ∉ Q_piece v₀) ∨
          (∃ w ∈ W_piece v₀ \ R', ρ ∈ disjJoin (simplex ((W_piece v₀).erase w)) L₂))) := by
    intro N v₀ R' hNm hNf hv₀R hR'sub hR'1 hR'lt hR'not hN_inf hN_bdry
    rcases eq_or_lt_of_le hm'1 with rfl | hm'2
    · have hL₂_bot : L₂ = ⊥ := (hS.isPure.link_eq_bot_iff hxyS).mpr (card_pair hxy_ne)
      have hQ_eq : Q_piece v₀ = simplex (W_piece v₀) := by simp [Q_piece, hL₂_bot]
      have hWc : (W_piece v₀).card = k + 1 := by
        rw [hW_piece_c v₀ hv₀R]
        omega
      have hinf_s : N ⊓ simplex (W_piece v₀) = ⨆ z ∈ R', simplex ((W_piece v₀).erase z) := by
        simpa [Q_piece, hL₂_bot] using hN_inf
      have hbdry_s : N ⊓ simplex (W_piece v₀) ≤ N.pseudomanifoldBoundary k := by
        simpa [hQ_eq] using hN_bdry
      refine ⟨hQ_eq ▸ hNm.stellarEquivalent_sup_simplex hNf hk1 hWc hR'sub hR'1 (by omega)
        hinf_s hbdry_s, fun ρ hρc ↦ ?_⟩
      rw [hQ_eq, mem_pseudomanifoldBoundary_sup_simplex_iff hNm hk1 hWc hR'sub hR'1 (by omega)
        hinf_s hbdry_s hρc]
      have hρne : ρ.Nonempty := card_pos.mp (by omega)
      simp only [hL₂_bot, disjJoin_bot_right, mem_simplex, and_iff_right hρne]
      refine or_congr_right (exists_congr fun w ↦ and_congr_right fun hw ↦ ?_)
      have her_c : ((W_piece v₀).erase w).card = k := by
        rw [card_erase_of_mem (mem_sdiff.mp hw).1, hWc]
        omega
      exact ⟨fun hEq ↦ hEq ▸ Subset.rfl,
        fun hsub ↦ eq_of_subset_of_card_le hsub (by rw [hρc, her_c])⟩
    · have hL₂_sph : IsCombinatorialSphere L₂ (m' - 2) := by
        simpa [L₂, card_pair hxy_ne] using hS.link_isCombinatorialSphere hxyS (by
          rw [card_pair hxy_ne]
          omega)
      have hdis_Wv : simplex (W_piece v₀) ⊓ L₂ = ⊥ := by
        rw [← disjJoin_simplex, disjJoin_inf_eq_bot_iff]
        exact ⟨eq_bot_iff.mpr ((inf_le_inf_right L₂ (simplex_mono (erase_subset v₀ W₀))).trans
          hL₂_dis_W₀.le), hL₂_dis_xyu⟩
      have hdim_Wv : (W_piece v₀).card + (m' - 2) = k := by
        rw [hW_piece_c v₀ hv₀R]
        omega
      exact ⟨outer_ih (m' - 2) (by omega) L₂ hL₂_sph k N (W_piece v₀) R'
        hNm hNf hR'sub hR'1 hR'lt hdim_Wv hdis_Wv hR'not hN_inf hN_bdry,
        fun ρ hρc ↦ mem_pseudomanifoldBoundary_sup_disjJoin_sphere_iff hL₂_sph hNm hR'sub hR'1
          hR'lt hdim_Wv hdis_Wv hR'not hN_inf hN_bdry hρc⟩
  have hQ_not_vert : ∀ v ∈ R₀, ({v} : Finset κ) ∉ Q_piece v := fun v hv hmem ↦ by
    dsimp only [Q_piece] at hmem
    rw [singleton_mem_disjJoin_iff, singleton_mem_simplex] at hmem
    rcases hmem with hvW | hvL₂
    · rcases mem_union.mp hvW with hver | hvxyu
      · exact notMem_erase v W₀ hver
      · exact (mem_insert.mp hvxyu).elim (fun e ↦ hxW₀ (e ▸ hRW hv)) fun hvyu ↦
          (mem_insert.mp hvyu).elim (fun e ↦ hyW₀ (e ▸ hRW hv))
            (fun hvu ↦ huW₀ (mem_singleton.mp hvu ▸ hRW hv))
    · exact inf_eq_bot_iff_forall_singleton.mp hL₂_dis_W₀ v
        (singleton_mem_simplex.mpr (hRW hv)) hvL₂
  have hchain_Q : ∀ T : Finset κ, T ⊆ R₀ →
      StellarEquivalent M'' (M_mid T) ∧
      (∀ ρ : Finset κ, ρ.card = k → ρ ∈ M''.pseudomanifoldBoundary k →
        (∀ v ∈ T, ρ ∉ Q_piece v) → ρ ∈ (M_mid T).pseudomanifoldBoundary k) ∧
      (∀ v ∈ T, ∀ w ∈ W_piece v \ ({x, y} ∪ T),
        disjJoin (simplex ((W_piece v).erase w)) L₂ ≤ (M_mid T).pseudomanifoldBoundary k) := by
    intro T
    refine Finset.induction_on T ?_ ?_
    · intro _
      have hM0 : M_mid ∅ = M'' := by simp only [M_mid, biSup_empty_pillow, sup_bot_eq]
      rw [hM0]
      exact ⟨.refl M'', fun _ _ hρ _ ↦ hρ, fun _ hv ↦ absurd hv (notMem_empty _)⟩
    · intro v₀ T hv₀T ih hins_sub
      have hv₀R : v₀ ∈ R₀ := hins_sub (mem_insert_self v₀ T)
      have hTR : T ⊆ R₀ := (subset_insert v₀ T).trans hins_sub
      obtain ⟨hse_T, hbdry_M_T, hbdry_T⟩ := ih hTR
      have hMT_man : (M_mid T).IsCombinatorialManifold k :=
        hse_T.isCombinatorialManifold_iff.mp hM''m
      have hMT_fin : (M_mid T).faces.Finite := hse_T.finite_faces_iff.mp hM''f
      let R' := ({x, y} : Finset κ) ∪ T
      have hdis_xyT : Disjoint ({x, y} : Finset κ) T := disjoint_left.mpr fun z hzxy hzT ↦
        (mem_insert.mp hzxy).elim (fun e ↦ hxW₀ (e ▸ hRW (hTR hzT)))
          (fun e ↦ hyW₀ (mem_singleton.mp e ▸ hRW (hTR hzT)))
      have hR'sub : R' ⊆ W_piece v₀ := union_subset
        ((insert_subset_insert x (singleton_subset_iff.mpr (mem_insert_self y {u}))).trans
          subset_union_right)
        (fun v hvT ↦ mem_union_left _ (mem_erase.mpr ⟨fun e ↦ hv₀T (e ▸ hvT), hRW (hTR hvT)⟩))
      have hR'c : R'.card = 2 + T.card := by
        rw [card_union_of_disjoint hdis_xyT, card_pair hxy_ne]
      have hT_lt : T.card + 1 ≤ R₀.card := by
        rw [← card_insert_of_notMem hv₀T]
        exact card_le_card hins_sub
      have hR'1 : 1 ≤ R'.card := by omega
      have hR'lt : R'.card + 1 ≤ (W_piece v₀).card := by
        rw [hW_piece_c v₀ hv₀R]
        omega
      have hR'not : R' ∉ M_mid T := by
        rintro (hM'' | hQT)
        · exact hxy_not_M'' ((M''.isRelLowerSet_faces hM'').2 subset_union_left
            (insert_nonempty x {y}))
        · obtain ⟨v, hvT, hv_mem⟩ := (mem_biSup_faces_pillow T _).mp hQT
          exact hQ_not_vert v (hTR hvT)
            (singleton_mem_of_mem hv_mem (mem_union_right _ hvT))
      have hdis_Wv : simplex (W_piece v₀) ⊓ L₂ = ⊥ := by
        rw [← disjJoin_simplex, disjJoin_inf_eq_bot_iff]
        exact ⟨eq_bot_iff.mpr ((inf_le_inf_right L₂ (simplex_mono (erase_subset v₀ W₀))).trans
          hL₂_dis_W₀.le), hL₂_dis_xyu⟩
      have hinter_Q : M_mid T ⊓ Q_piece v₀ =
          disjJoin (⨆ z ∈ R', simplex ((W_piece v₀).erase z)) L₂ := by
        refine SetLike.ext fun ω ↦ ?_
        rw [mem_inf, disjJoin_biSup_left R' _ L₂ (card_pos.mp hR'1), mem_biSup_pillow]
        constructor
        · rintro ⟨hωMT, hωQ⟩
          have her_mem : ∀ z : κ, z ∉ ω →
              ω ∈ disjJoin (simplex ((W_piece v₀).erase z)) L₂ := fun z hzω ↦ by
            rcases mem_disjJoin_iff.mp hωQ with h1 | h2 | ⟨α, hα, β, hβ, rfl⟩
            · obtain ⟨hne, hsub⟩ := mem_simplex.mp h1
              exact left_le_disjJoin _ L₂ (mem_simplex.mpr ⟨hne, subset_erase.mpr ⟨hsub, hzω⟩⟩)
            · exact right_le_disjJoin _ L₂ h2
            · obtain ⟨hne, hsub⟩ := mem_simplex.mp hα
              exact mem_disjJoin_iff.mpr (Or.inr (Or.inr
                ⟨α, mem_simplex.mpr ⟨hne, subset_erase.mpr
                  ⟨hsub, fun h ↦ hzω (mem_union_left β h)⟩⟩, β, hβ, rfl⟩))
          rcases mem_sup.mp hωMT with hωM'' | hωQT
          · obtain ⟨z, hzxy, hzω⟩ := not_subset.mp fun hsub : ({x, y} : Finset κ) ⊆ ω ↦
              hxy_not_M'' ((M''.isRelLowerSet_faces hωM'').2 hsub (insert_nonempty x {y}))
            exact ⟨z, mem_union_left T hzxy, her_mem z hzω⟩
          · obtain ⟨v, hvT, hvQ⟩ := (mem_biSup_faces_pillow T _).mp hωQT
            exact ⟨v, mem_union_right _ hvT, her_mem v
              (fun hvω ↦ hQ_not_vert v (hTR hvT) (singleton_mem_of_mem hvQ hvω))⟩
        · rintro ⟨z, hzR', hωz⟩
          refine ⟨?_, disjJoin_mono (simplex_mono (erase_subset z _)) le_rfl hωz⟩
          rcases mem_union.mp hzR' with hzxy | hzT
          · left
            have hmem_inf : ω ∈ M'' ⊓ disjJoin (simplex W₀) S' := by
              rw [hinter'', disjJoin_biSup_left R₀ _ S' (card_pos.mp hR1), mem_biSup_pillow]
              exact ⟨v₀, hv₀R, hsub_er_S' v₀ hv₀R z hzxy hωz⟩
            exact (mem_inf.mp hmem_inf).1
          · right
            refine (mem_biSup_pillow T _).mpr ⟨z, hzT, disjJoin_mono (simplex_mono ?_) le_rfl hωz⟩
            intro a ha
            obtain ⟨haz, ha_in⟩ := mem_erase.mp ha
            exact (mem_union.mp ha_in).elim
              (fun haW ↦ mem_union_left _ (mem_erase.mpr ⟨haz, erase_subset v₀ W₀ haW⟩))
              (mem_union_right _)
      have hbdry_Q : M_mid T ⊓ Q_piece v₀ ≤ (M_mid T).pseudomanifoldBoundary k := by
        rw [hinter_Q, disjJoin_biSup_left R' _ L₂ (card_pos.mp hR'1)]
        intro σ hσ
        obtain ⟨z, hzR', hσz⟩ := (mem_biSup_faces_pillow R' _).mp hσ
        rcases mem_union.mp hzR' with hzxy | hzT
        · have her_c : ((W_piece v₀).erase z).card = W₀.card + 1 := by
            rw [card_erase_of_mem (hR'sub hzR'), hW_piece_c v₀ hv₀R]
            omega
          have hpure_er := hpure_AL₂ ((W_piece v₀).erase z) her_c
            (eq_bot_iff.mpr ((inf_le_inf_right L₂ (simplex_mono (erase_subset z _))).trans
              hdis_Wv.le))
          obtain ⟨ρ, hρ_er, hσρ, hρc_sub⟩ := hpure_er.exists_coface hσz
          have hρc : ρ.card = k := by omega
          have hρ_M''bdry : ρ ∈ M''.pseudomanifoldBoundary k := hbdry'' (by
            rw [hinter'', disjJoin_biSup_left R₀ _ S' (card_pos.mp hR1), mem_biSup_faces_pillow]
            exact ⟨v₀, hv₀R, hsub_er_S' v₀ hv₀R z hzxy hρ_er⟩)
          have hρ_avoid : ∀ v ∈ T, ρ ∉ Q_piece v := fun v hvT hρQv ↦ by
            have hv_in_er : v ∈ (W_piece v₀).erase z := mem_erase.mpr
              ⟨fun e ↦ disjoint_right.mp hdis_xyT hvT (e ▸ hzxy),
                mem_union_left _ (mem_erase.mpr ⟨fun e ↦ hv₀T (e ▸ hvT), hRW (hTR hvT)⟩)⟩
            have hsub_ρ : (W_piece v₀).erase z ⊆ ρ :=
              subset_of_mem_disjJoin_simplex hρ_er (by omega) hL₂_card_le
            exact hQ_not_vert v (hTR hvT) (singleton_mem_of_mem hρQv (hsub_ρ hv_in_er))
          exact (((M_mid T).pseudomanifoldBoundary k).isRelLowerSet_faces
            (hbdry_M_T ρ hρc hρ_M''bdry hρ_avoid)).2 hσρ
            ((disjJoin _ L₂).isRelLowerSet_faces hσz).1
        · have her_eq : (W_piece v₀).erase z = (W_piece z).erase v₀ := by
            have hnot_xyu : ∀ w₀ ∈ W₀, w₀ ∉ ({x, y, u} : Finset κ) := fun w₀ hw₀ hm ↦
              (mem_insert.mp hm).elim (fun e ↦ hxW₀ (e ▸ hw₀)) fun hmyu ↦
                (mem_insert.mp hmyu).elim (fun e ↦ hyW₀ (e ▸ hw₀))
                  (fun hmu ↦ huW₀ (mem_singleton.mp hmu ▸ hw₀))
            dsimp only [W_piece]
            rw [erase_union_distrib, erase_union_distrib,
              erase_eq_of_notMem (hnot_xyu z (hRW (hTR hzT))),
              erase_eq_of_notMem (hnot_xyu v₀ (hRW hv₀R)), erase_right_comm]
          have hv₀_sdiff : v₀ ∈ W_piece z \ ({x, y} ∪ T) := mem_sdiff.mpr
            ⟨mem_union_left _ (mem_erase.mpr ⟨fun e ↦ hv₀T (e ▸ hzT), hRW hv₀R⟩),
              fun h ↦ (mem_union.mp h).elim
                (fun hxy ↦ (mem_insert.mp hxy).elim (fun e ↦ hxW₀ (e ▸ hRW hv₀R))
                  (fun e ↦ hyW₀ (mem_singleton.mp e ▸ hRW hv₀R))) hv₀T⟩
          rw [her_eq] at hσz
          exact hbdry_T z hzT v₀ hv₀_sdiff hσz
      obtain ⟨hse_step, hbdry_iff_step⟩ := hshell_Q (M_mid T) v₀ R' hMT_man hMT_fin
        hv₀R hR'sub hR'1 hR'lt hR'not hinter_Q hbdry_Q
      have hM_ins_eq : M_mid (insert v₀ T) = M_mid T ⊔ Q_piece v₀ := by
        simp only [M_mid, biSup_insert_pillow]
        ac_rfl
      refine ⟨hse_T.trans (hM_ins_eq ▸ hse_step), ?_, ?_⟩
      · intro ρ hρc hρM'' hρ_avoid
        rw [hM_ins_eq, hbdry_iff_step ρ hρc]
        exact Or.inl ⟨hbdry_M_T ρ hρc hρM'' (fun v hvT ↦ hρ_avoid v (mem_insert_of_mem hvT)),
          hρ_avoid v₀ (mem_insert_self v₀ T)⟩
      · intro v hv_ins w hw_sdiff
        have hw_mem_Wv : w ∈ W_piece v := (mem_sdiff.mp hw_sdiff).1
        have hw_not_ins : w ∉ ({x, y} : Finset κ) ∪ insert v₀ T := (mem_sdiff.mp hw_sdiff).2
        have hw_not_R' : w ∉ R' := fun h ↦ hw_not_ins ((mem_union.mp h).elim
          (mem_union_left _) (fun hT ↦ mem_union_right _ (mem_insert_of_mem hT)))
        have hwv₀ : w ≠ v₀ := fun e ↦ hw_not_ins (mem_union_right _ (e ▸ mem_insert_self v₀ T))
        have her_c : ((W_piece v).erase w).card = W₀.card + 1 := by
          rw [card_erase_of_mem hw_mem_Wv, hW_piece_c v (hins_sub hv_ins)]
          omega
        have hdis_v : simplex ((W_piece v).erase w) ⊓ L₂ = ⊥ :=
          eq_bot_iff.mpr ((inf_le_inf_right L₂
            (simplex_mono ((erase_subset w _).trans
              (union_subset_union (erase_subset v W₀) Subset.rfl)))).trans
            (show simplex (W₀ ∪ {x, y, u}) ⊓ L₂ = ⊥ by
              rw [← disjJoin_simplex, disjJoin_inf_eq_bot_iff]
              exact ⟨hL₂_dis_W₀, hL₂_dis_xyu⟩).le)
        have hpure_w := hpure_AL₂ ((W_piece v).erase w) her_c hdis_v
        intro σ hσ
        obtain ⟨ρ, hρ_w, hσρ, hρc_sub⟩ := hpure_w.exists_coface hσ
        have hρc : ρ.card = k := by omega
        have hρ_mem : ρ ∈ (M_mid (insert v₀ T)).pseudomanifoldBoundary k := by
          rw [hM_ins_eq, hbdry_iff_step ρ hρc]
          rcases mem_insert.mp hv_ins with hv_eq | hvT
          · subst hv_eq
            exact Or.inr ⟨w, mem_sdiff.mpr ⟨hw_mem_Wv, hw_not_R'⟩, hρ_w⟩
          · refine Or.inl ⟨hbdry_T v hvT w (mem_sdiff.mpr ⟨hw_mem_Wv, hw_not_R'⟩) hρ_w,
              fun hρQv₀ ↦ ?_⟩
            have hv₀_in_er : v₀ ∈ (W_piece v).erase w := mem_erase.mpr
              ⟨hwv₀.symm, mem_union_left _
                (mem_erase.mpr ⟨fun e ↦ hv₀T (e ▸ hvT), hRW hv₀R⟩)⟩
            have hsub_ρ : (W_piece v).erase w ⊆ ρ :=
              subset_of_mem_disjJoin_simplex hρ_w (by omega) hL₂_card_le
            exact hQ_not_vert v₀ hv₀R (singleton_mem_of_mem hρQv₀ (hsub_ρ hv₀_in_er))
        exact (((M_mid (insert v₀ T)).pseudomanifoldBoundary k).isRelLowerSet_faces hρ_mem).2
          hσρ ((disjJoin _ L₂).isRelLowerSet_faces hσ).1
  obtain ⟨hse_M''', hbdry_M''_R₀, hbdry_Q_R₀⟩ := hchain_Q R₀ Subset.rfl
  let M''' := M_mid R₀
  have hM'''m : M'''.IsCombinatorialManifold k := hse_M'''.isCombinatorialManifold_iff.mp hM''m
  have hM'''f : M'''.faces.Finite := hse_M'''.finite_faces_iff.mp hM''f
  have hR_not''' : R₀ ∉ M''' := by
    rintro (hM'' | hQR)
    · exact hR_not'' hM''
    · obtain ⟨v, hvR, hvQ⟩ := (mem_biSup_faces_pillow R₀ _).mp hQR
      exact hQ_not_vert v hvR (singleton_mem_of_mem hvQ hvR)
  have hu_erase_Wv : ∀ v ∈ R₀, (W_piece v).erase u = W₀.erase v ∪ {x, y} := fun v _ ↦ by
    dsimp only [W_piece]
    rw [erase_union_distrib,
      erase_eq_of_notMem (fun h ↦ huW₀ (erase_subset v W₀ h))]
    congr 1
    ext a
    simp only [mem_erase, mem_insert, mem_singleton]
    exact ⟨fun ⟨hau, h⟩ ↦ h.elim Or.inl (fun hyu ↦ Or.inr (hyu.resolve_right hau)),
      fun h ↦ h.elim (fun e ↦ ⟨e ▸ hux.symm, Or.inl e⟩)
        (fun e ↦ ⟨e ▸ huy.symm, Or.inr (Or.inl e)⟩)⟩
  have hinter''' : M''' ⊓ disjJoin (simplex W₀) S =
      disjJoin (⨆ v ∈ R₀, simplex (W₀.erase v)) S := by
    refine SetLike.ext fun ω ↦ ?_
    rw [mem_inf]
    constructor
    · rintro ⟨hωM''', hωWS⟩
      have hu_not_ω : u ∉ ω := fun huω ↦ by
        have hmem_s := singleton_mem_of_mem hωWS huω
        rw [singleton_mem_disjJoin_iff, singleton_mem_simplex] at hmem_s
        exact hmem_s.elim huW₀ huS
      rcases mem_sup.mp hωM''' with hωM'' | hωQR
      · have hnot_xy : ¬ ({x, y} : Finset κ) ⊆ ω :=
          fun hsub ↦ hxy_not_M'' ((M''.isRelLowerSet_faces hωM'').2 hsub (insert_nonempty x {y}))
        have hω_del : ω ∈ disjJoin (simplex W₀) (deletion S {x, y}) := by
          rcases mem_disjJoin_iff.mp hωWS with h1 | h2 | ⟨α, hα, β, hβ, rfl⟩
          · exact left_le_disjJoin _ _ h1
          · exact right_le_disjJoin _ _ (mem_deletion.mpr ⟨h2, hnot_xy⟩)
          · exact mem_disjJoin_iff.mpr (Or.inr (Or.inr ⟨α, hα, β,
              mem_deletion.mpr ⟨hβ, fun hs ↦ hnot_xy (hs.trans subset_union_right)⟩, rfl⟩))
        have hω_S' : ω ∈ M'' ⊓ disjJoin (simplex W₀) S' := mem_inf.mpr
          ⟨hωM'', disjJoin_mono le_rfl (hS'_eq ▸ le_sup_left) hω_del⟩
        rw [hinter'', disjJoin_biSup_left R₀ _ S' (card_pos.mp hR1), mem_biSup_pillow] at hω_S'
        obtain ⟨v, hvR, hv_mem⟩ := hω_S'
        rw [disjJoin_biSup_left R₀ _ S (card_pos.mp hR1), mem_biSup_pillow]
        refine ⟨v, hvR, ?_⟩
        rcases mem_disjJoin_iff.mp hv_mem with h1 | h2 | ⟨α, hα, β, hβ, rfl⟩
        · exact left_le_disjJoin _ S h1
        · exact right_le_disjJoin _ S
            ((mem_stellarSubdivision_iff_of_notMem hu_not_ω).mp h2).1
        · exact mem_disjJoin_iff.mpr (Or.inr (Or.inr ⟨α, hα, β,
            ((mem_stellarSubdivision_iff_of_notMem
              (fun h ↦ hu_not_ω (mem_union_right α h))).mp hβ).1, rfl⟩))
      · obtain ⟨v, hvR, hvQ⟩ := (mem_biSup_faces_pillow R₀ _).mp hωQR
        rw [disjJoin_biSup_left R₀ _ S (card_pos.mp hR1), mem_biSup_pillow]
        refine ⟨v, hvR, ?_⟩
        have hω_er : ω ∈ disjJoin (simplex ((W_piece v).erase u)) L₂ := by
          rcases mem_disjJoin_iff.mp hvQ with h1 | h2 | ⟨α, hα, β, hβ, rfl⟩
          · obtain ⟨hne, hsub⟩ := mem_simplex.mp h1
            exact left_le_disjJoin _ L₂ (mem_simplex.mpr ⟨hne, subset_erase.mpr ⟨hsub, hu_not_ω⟩⟩)
          · exact right_le_disjJoin _ L₂ h2
          · obtain ⟨hne, hsub⟩ := mem_simplex.mp hα
            exact mem_disjJoin_iff.mpr (Or.inr (Or.inr ⟨α, mem_simplex.mpr
              ⟨hne, subset_erase.mpr ⟨hsub, fun h ↦ hu_not_ω (mem_union_left β h)⟩⟩, β, hβ, rfl⟩))
        rw [hu_erase_Wv v hvR, ← disjJoin_simplex, disjJoin_assoc] at hω_er
        exact disjJoin_mono le_rfl (hS_eq ▸ le_sup_right) hω_er
    · intro hω
      refine ⟨?_, disjJoin_mono hbiSup_le_W₀ le_rfl hω⟩
      rw [disjJoin_biSup_left R₀ _ S (card_pos.mp hR1), mem_biSup_pillow] at hω
      obtain ⟨v, hvR, hωv⟩ := hω
      have hωv' : ω ∈ disjJoin (simplex (W₀.erase v))
          (deletion S {x, y} ⊔ disjJoin (simplex {x, y}) L₂) := hS_eq ▸ hωv
      rw [disjJoin_sup_right] at hωv'
      rcases mem_sup.mp hωv' with hdel | hcs
      · left
        have hmem_inf : ω ∈ M'' ⊓ disjJoin (simplex W₀) S' := by
          rw [hinter'', disjJoin_biSup_left R₀ _ S' (card_pos.mp hR1), mem_biSup_pillow]
          exact ⟨v, hvR, disjJoin_mono le_rfl (hS'_eq ▸ le_sup_left) hdel⟩
        exact (mem_inf.mp hmem_inf).1
      · right
        refine (mem_biSup_pillow R₀ _).mpr ⟨v, hvR, ?_⟩
        rw [← disjJoin_assoc, disjJoin_simplex, ← hu_erase_Wv v hvR] at hcs
        exact disjJoin_mono (simplex_mono (erase_subset u _)) le_rfl hcs
  have hbdry''' : M''' ⊓ disjJoin (simplex W₀) S ≤ M'''.pseudomanifoldBoundary k := by
    rw [hinter''', disjJoin_biSup_left R₀ _ S (card_pos.mp hR1)]
    intro σ hσ
    obtain ⟨v, hvR, hσv⟩ := (mem_biSup_faces_pillow R₀ _).mp hσ
    have her_c : (W₀.erase v).card = W₀.card - 1 := card_erase_of_mem (hRW hvR)
    have hpure_v : (disjJoin (simplex (W₀.erase v)) S).IsPure (k - 1) := by
      rw [disjJoin_comm]
      have hdim : m' + (W₀.card - 2) + 1 = k - 1 := by omega
      exact (hdim ▸ hS.disjJoin_ball_of_inf_eq_bot
        ((inf_comm _ _).trans (eq_bot_iff.mpr
          ((inf_le_inf_right S (simplex_mono (erase_subset v W₀))).trans hdis_S.le)))
        (isCombinatorialBall_simplex (by omega))).isPure
    obtain ⟨ρ, hρv, hσρ, hρc_sub⟩ := hpure_v.exists_coface hσv
    have hρc : ρ.card = k := by omega
    have hρv' : ρ ∈ disjJoin (simplex (W₀.erase v))
        (deletion S {x, y} ⊔ disjJoin (simplex {x, y}) L₂) := hS_eq ▸ hρv
    rw [disjJoin_sup_right] at hρv'
    rcases mem_sup.mp hρv' with hρ_del | hρ_cs
    · have hρ_M'' : ρ ∈ M''.pseudomanifoldBoundary k := hbdry'' (by
        rw [hinter'', disjJoin_biSup_left R₀ _ S' (card_pos.mp hR1), mem_biSup_faces_pillow]
        exact ⟨v, hvR, disjJoin_mono le_rfl (hS'_eq ▸ le_sup_left) hρ_del⟩)
      have hnot_xy : ¬ ({x, y} : Finset κ) ⊆ ρ := fun hsub ↦ by
        rcases mem_disjJoin_iff.mp hρ_del with h1 | h2 | ⟨α, hα, β, hβ, rfl⟩
        · exact hxW₀ (erase_subset v W₀ ((mem_simplex.mp h1).2 (hsub (mem_insert_self x {y}))))
        · exact (mem_deletion.mp h2).2 hsub
        · refine (mem_deletion.mp hβ).2 fun z hzxy ↦ ?_
          exact (mem_union.mp (hsub hzxy)).resolve_left fun hzα ↦
            (mem_insert.mp hzxy).elim
              (fun e ↦ hxW₀ (erase_subset v W₀ ((mem_simplex.mp hα).2 (e ▸ hzα))))
              (fun e ↦ hyW₀ (erase_subset v W₀ ((mem_simplex.mp hα).2
                (mem_singleton.mp e ▸ hzα))))
      have hu_not_ρ : u ∉ ρ := fun huρ ↦ by
        rcases mem_disjJoin_iff.mp hρ_del with h1 | h2 | ⟨α, hα, β, hβ, rfl⟩
        · exact huW₀ (erase_subset v W₀ ((mem_simplex.mp h1).2 huρ))
        · exact huS (singleton_mem_of_mem (deletion_le h2) huρ)
        · exact (mem_union.mp huρ).elim
            (fun h ↦ huW₀ (erase_subset v W₀ ((mem_simplex.mp hα).2 h)))
            (fun h ↦ huS (singleton_mem_of_mem (deletion_le hβ) h))
      have hρ_avoid : ∀ v' ∈ R₀, ρ ∉ Q_piece v' := fun v' hv'R hρQ ↦ by
        have hρQ_er : ρ ∈ disjJoin (simplex ((W_piece v').erase u)) L₂ := by
          rcases mem_disjJoin_iff.mp hρQ with h1 | h2 | ⟨α₁, hα₁, β₁, hβ₁, rfl⟩
          · obtain ⟨hne, hsub⟩ := mem_simplex.mp h1
            exact left_le_disjJoin _ L₂ (mem_simplex.mpr ⟨hne, subset_erase.mpr ⟨hsub, hu_not_ρ⟩⟩)
          · exact right_le_disjJoin _ L₂ h2
          · obtain ⟨hne, hsub⟩ := mem_simplex.mp hα₁
            refine mem_disjJoin_iff.mpr (Or.inr (Or.inr ⟨α₁, mem_simplex.mpr ?_, β₁, hβ₁, rfl⟩))
            exact ⟨hne, subset_erase.mpr ⟨hsub, fun h ↦ hu_not_ρ (mem_union_left β₁ h)⟩⟩
        rw [hu_erase_Wv v' hv'R] at hρQ_er
        have hdis_er_xy : Disjoint (W₀.erase v') ({x, y} : Finset κ) :=
          disjoint_right.mpr fun z hz h ↦
            (mem_insert.mp hz).elim
              (fun e ↦ hxW₀ (erase_subset v' W₀ (e ▸ h)))
              (fun e ↦ by
                rw [mem_singleton.mp e] at h
                exact hyW₀ (erase_subset v' W₀ h))
        have hc_er : (W₀.erase v' ∪ {x, y}).card = W₀.card + 1 := by
          rw [card_union_of_disjoint hdis_er_xy,
            card_erase_of_mem (hRW hv'R), card_pair hxy_ne]
          omega
        have hsub_ρ : W₀.erase v' ∪ {x, y} ⊆ ρ :=
          subset_of_mem_disjJoin_simplex hρQ_er (by omega) hL₂_card_le
        exact hnot_xy (subset_union_right.trans hsub_ρ)
      exact ((M'''.pseudomanifoldBoundary k).isRelLowerSet_faces
        (hbdry_M''_R₀ ρ hρc hρ_M'' hρ_avoid)).2 hσρ
        ((disjJoin _ S).isRelLowerSet_faces hσv).1
    · rw [← disjJoin_assoc, disjJoin_simplex, ← hu_erase_Wv v hvR] at hρ_cs
      have hu_sdiff : u ∈ W_piece v \ ({x, y} ∪ R₀) := mem_sdiff.mpr
        ⟨mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self u))),
          fun h ↦ (mem_union.mp h).elim
            (fun hxy ↦ (mem_insert.mp hxy).elim hux (fun hy ↦ huy (mem_singleton.mp hy)))
            (fun hR ↦ huW₀ (hRW hR))⟩
      exact ((M'''.pseudomanifoldBoundary k).isRelLowerSet_faces
        (hbdry_Q_R₀ v hvR u hu_sdiff hρ_cs)).2 hσρ
        ((disjJoin _ S).isRelLowerSet_faces hσv).1
  have hse_inner := inner_ih k M''' W₀ R₀ hM'''m hM'''f hRW hR1 hRW_lt hk hdis_S
    hR_not''' hinter''' hbdry'''
  obtain ⟨w, hw_avoid, hw_not⟩ := exists_fresh_vertex
    (finite_faces_sup_pillow (finite_faces_sup_pillow hM'''f (finite_faces_simplex W₀))
      (finite_faces_sup_pillow hS.finite_faces
        (finite_faces_stellarSubdivision (σ := {x, y}) (v := u) hS.finite_faces))) {u, x, y}
  have hwM''' : ({w} : Finset κ) ∉ M''' := fun h ↦ hw_not (Or.inl (Or.inl h))
  have hwM'' : ({w} : Finset κ) ∉ M'' := fun h ↦ hwM''' (Or.inl h)
  have hwW₀ : w ∉ W₀ := fun h ↦ hw_not (Or.inl (Or.inr (singleton_mem_simplex.mpr h)))
  have hwS : ({w} : Finset κ) ∉ S := fun h ↦ hw_not (Or.inr (Or.inl h))
  have hwS' : ({w} : Finset κ) ∉ S' := fun h ↦ hw_not (Or.inr (Or.inr h))
  have hwu : w ≠ u := fun e ↦ hw_avoid (by simp [e])
  have hwx : w ≠ x := fun e ↦ hw_avoid (by simp [e])
  have hwy : w ≠ y := fun e ↦ hw_avoid (by simp [e])
  have hwL₂ : ({w} : Finset κ) ∉ L₂ := fun h ↦ hwS (link_le h)
  have huR₀_mem : insert u R₀ ∈ M'' ⊔ disjJoin (simplex W₀) S' := by
    refine Or.inr (mem_disjJoin_iff.mpr (Or.inr (Or.inr
      ⟨R₀, mem_simplex.mpr ⟨card_pos.mp hR1, hRW⟩, {u}, hu_S', ?_⟩)))
    rw [union_comm, singleton_union]
  have hw_not_LHS : ({w} : Finset κ) ∉ M'' ⊔ disjJoin (simplex W₀) S' := by
    rw [mem_sup, singleton_mem_disjJoin_iff, singleton_mem_simplex]
    exact fun h ↦ h.elim hwM'' (fun h' ↦ h'.elim hwW₀ hwS')
  have hxy_mem_RHS : ({x, y} : Finset κ) ∈ M''' ⊔ disjJoin (simplex W₀) S :=
    Or.inr (right_le_disjJoin (simplex W₀) S hxyS)
  have hw_not_RHS : ({w} : Finset κ) ∉ M''' ⊔ disjJoin (simplex W₀) S := by
    rw [mem_sup, singleton_mem_disjJoin_iff, singleton_mem_simplex]
    exact fun h ↦ h.elim hwM''' (fun h' ↦ h'.elim hwW₀ hwS)
  have huR₀_not_M'' : insert u R₀ ∉ M'' := fun h ↦
    hR_not'' ((M''.isRelLowerSet_faces h).2 (subset_insert u R₀) (card_pos.mp hR1))
  have huR₀_not_Wdel : insert u R₀ ∉ disjJoin (simplex W₀) (deletion S {x, y}) := fun h ↦ by
    have hmem := singleton_mem_of_mem h (mem_insert_self u R₀)
    rw [singleton_mem_disjJoin_iff, singleton_mem_simplex] at hmem
    exact hmem.elim huW₀ (fun hd ↦ huS (deletion_le hd))
  have hxy_not_Wdel : ({x, y} : Finset κ) ∉ disjJoin (simplex W₀) (deletion S {x, y}) :=
    notMem_disjJoin_of_inf_eq_bot (insert_nonempty x {y})
      (inf_eq_bot_iff_forall_singleton.mpr fun z hzxy hzW ↦
        (mem_insert.mp (singleton_mem_simplex.mp hzxy)).elim
          (fun e ↦ hxW₀ (e ▸ singleton_mem_simplex.mp hzW))
          (fun e ↦ hyW₀ (mem_singleton.mp e ▸ singleton_mem_simplex.mp hzW)))
      (fun hd ↦ (mem_deletion.mp hd).2 Subset.rfl)
  have hw_not_Wdel : ({w} : Finset κ) ∉ disjJoin (simplex W₀) (deletion S {x, y}) := by
    rw [singleton_mem_disjJoin_iff, singleton_mem_simplex]
    exact fun h ↦ h.elim hwW₀ (fun hd ↦ hwS (deletion_le hd))
  have hxyL₂_dis_uW₀ : simplex (insert u W₀) ⊓ disjJoin (point x ⊔ point y) L₂ = ⊥ :=
    inf_eq_bot_iff_forall_singleton.mpr fun z hzuW hzxyL₂ ↦ by
      have hz_in := singleton_mem_simplex.mp hzuW
      rw [singleton_mem_disjJoin_iff, mem_sup, mem_point, mem_point, singleton_inj,
        singleton_inj] at hzxyL₂
      rcases mem_insert.mp hz_in with rfl | hzW
      · exact hzxyL₂.elim (fun h ↦ h.elim hux huy) (fun hL ↦ huS (link_le hL))
      · exact hzxyL₂.elim
          (fun h ↦ h.elim (fun e ↦ hxW₀ (e ▸ hzW)) (fun e ↦ hyW₀ (e ▸ hzW)))
          (fun hL ↦ inf_eq_bot_iff_forall_singleton.mp hL₂_dis_W₀ z
            (singleton_mem_simplex.mpr hzW) hL)
  have hxy_dis_L₂ : simplex ({x, y} : Finset κ) ⊓ L₂ = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_right L₂ (simplex_mono (by simp))).trans hL₂_dis_xyu.le)
  have hOneMove :
      stellarSubdivision (M'' ⊔ disjJoin (simplex W₀) S') (insert u R₀) w =
      stellarSubdivision (M''' ⊔ disjJoin (simplex W₀) S) {x, y} w := by
    have hLHS : stellarSubdivision (M'' ⊔ disjJoin (simplex W₀) S') (insert u R₀) w =
        M'' ⊔ disjJoin (simplex W₀) (deletion S {x, y}) ⊔
          disjJoin (simplex (insert w W₀)) (disjJoin (point x ⊔ point y) L₂) ⊔
          ⨆ v ∈ R₀, disjJoin (simplex (insert w (insert u (W₀.erase v))))
            (disjJoin (point x ⊔ point y) L₂) := by
      have huW₀_join : disjJoin (simplex W₀)
          (disjJoin (point u) (disjJoin (point x ⊔ point y) L₂)) =
          disjJoin (simplex (insert u W₀)) (disjJoin (point x ⊔ point y) L₂) := by
        rw [← disjJoin_assoc, disjJoin_comm (simplex W₀) (point u), disjJoin_point_simplex]
      have huR_dis_xyL₂ : simplex (insert u R₀) ⊓ disjJoin (point x ⊔ point y) L₂ = ⊥ :=
        eq_bot_iff.mpr ((inf_le_inf_right _
          (simplex_mono (insert_subset_insert u hRW))).trans hxyL₂_dis_uW₀.le)
      have hw_not_xyL₂ : ({w} : Finset κ) ∉ disjJoin (point x ⊔ point y) L₂ := by
        rw [singleton_mem_disjJoin_iff, mem_sup, mem_point, mem_point, singleton_inj, singleton_inj]
        exact fun h ↦ h.elim (fun h' ↦ h'.elim hwx hwy) hwL₂
      have hsd_uW₀ : stellarSubdivision (simplex (insert u W₀)) (insert u R₀) w =
          simplex (insert w W₀) ⊔ ⨆ v ∈ R₀, simplex (insert w (insert u (W₀.erase v))) := by
        rw [stellarSubdivision_simplex_of_subset (insert_nonempty u R₀)
          (insert_subset_insert u hRW),
          biSup_insert_pillow, erase_insert huW₀]
        congr 1
        refine SetLike.ext fun σ ↦ ?_
        rw [mem_biSup_pillow, mem_biSup_pillow]
        exact exists_congr fun v ↦ and_congr_right fun hvR ↦ by
          have huv : v ≠ u := fun e ↦ huW₀ (e ▸ hRW hvR)
          rw [erase_insert_of_ne huv.symm]
      rw [hS'_eq, disjJoin_sup_right, huW₀_join, stellarSubdivision_sup, stellarSubdivision_sup,
        stellarSubdivision_eq_self_of_notMem hwM'' (insert_nonempty u R₀) huR₀_not_M'',
        stellarSubdivision_eq_self_of_notMem hw_not_Wdel (insert_nonempty u R₀) huR₀_not_Wdel,
        stellarSubdivision_disjJoin_left hxyL₂_dis_uW₀ (insert_nonempty u R₀)
          huR_dis_xyL₂ hw_not_xyL₂,
        hsd_uW₀, disjJoin_sup_left,
        disjJoin_biSup_left R₀ _ _ (card_pos.mp hR1)]
      ac_rfl
    have hW_piece_union : ∀ v : κ, W_piece v = insert u (W₀.erase v) ∪ {x, y} := fun v ↦ by
      ext a
      simp only [W_piece, mem_union, mem_insert, mem_singleton]
      tauto
    have hsd_Q_biSup : stellarSubdivision (⨆ v ∈ R₀, Q_piece v) {x, y} w =
        ⨆ v ∈ R₀, disjJoin (simplex (insert w (insert u (W₀.erase v))))
          (disjJoin (point x ⊔ point y) L₂) := by
      rw [stellarSubdivision_biSup]
      refine SetLike.ext fun σ ↦ ?_
      rw [mem_biSup_pillow, mem_biSup_pillow]
      refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
      have hdis_uWv : simplex (insert u (W₀.erase v)) ⊓ L₂ = ⊥ :=
        eq_bot_iff.mpr ((inf_le_inf_right L₂ (simplex_mono (insert_subset_insert u
          (erase_subset v W₀)))).trans
          ((inf_le_inf_left _ (right_le_disjJoin (point x ⊔ point y) L₂)).trans
            hxyL₂_dis_uW₀.le))
      dsimp only [Q_piece]
      rw [hW_piece_union v, stellarSubdivision_disjJoin_simplex_pair hxy_ne
        (by simp [hux.symm, show x ∉ W₀.erase v from fun h ↦ hxW₀ (erase_subset v W₀ h)])
        (by simp [huy.symm, show y ∉ W₀.erase v from fun h ↦ hyW₀ (erase_subset v W₀ h)])
        (by simp [hwu, show w ∉ W₀.erase v from fun h ↦ hwW₀ (erase_subset v W₀ h)])
        hwx hwy hdis_uWv hxy_dis_L₂ hwL₂]
    have hWS_decomp : disjJoin (simplex W₀) S =
        disjJoin (simplex W₀) (deletion S {x, y}) ⊔
          disjJoin (simplex (W₀ ∪ {x, y})) L₂ := by
      conv_lhs => rw [hS_eq]
      rw [disjJoin_sup_right, ← disjJoin_assoc, disjJoin_simplex]
    have hRHS : stellarSubdivision (M''' ⊔ disjJoin (simplex W₀) S) {x, y} w =
        M'' ⊔ disjJoin (simplex W₀) (deletion S {x, y}) ⊔
          disjJoin (simplex (insert w W₀)) (disjJoin (point x ⊔ point y) L₂) ⊔
          ⨆ v ∈ R₀, disjJoin (simplex (insert w (insert u (W₀.erase v))))
            (disjJoin (point x ⊔ point y) L₂) := by
      dsimp only [M''', M_mid]
      rw [hWS_decomp, stellarSubdivision_sup, stellarSubdivision_sup, stellarSubdivision_sup,
        stellarSubdivision_eq_self_of_notMem hwM'' (insert_nonempty x {y}) hxy_not_M'',
        hsd_Q_biSup,
        stellarSubdivision_eq_self_of_notMem hw_not_Wdel (insert_nonempty x {y}) hxy_not_Wdel,
        stellarSubdivision_disjJoin_simplex_pair hxy_ne hxW₀ hyW₀ hwW₀ hwx hwy
          hL₂_dis_W₀ hxy_dis_L₂ hwL₂]
      ac_rfl
    rw [hLHS, hRHS]
  have hse_bridge : StellarEquivalent (M''' ⊔ disjJoin (simplex W₀) S)
      (M'' ⊔ disjJoin (simplex W₀) S') :=
    (stellarEquivalent_stellarSubdivision hxy_mem_RHS hw_not_RHS).trans
      (hOneMove.symm ▸ (stellarEquivalent_stellarSubdivision huR₀_mem hw_not_LHS).symm)
  exact hse_M'M''.1.trans (hse_M'''.trans (hse_inner.trans (hse_bridge.trans hse_M'M''.2.symm)))

private lemma pillowProp_of_isCombinatorialSphere {κ : Type*} [DecidableEq κ] [Infinite κ] :
    ∀ (m' : ℕ) {S : PreAbstractSimplicialComplex κ},
      IsCombinatorialSphere S m' → PillowProp m' S := by
  intro m'
  induction m' using Nat.strong_induction_on with
  | ind m' outer_ih =>
    intro S hS
    obtain ⟨γ, hγ, hse⟩ := hS.exists_simplexBoundary_stellarEquivalent
    have heqv := (stellarEquivalent_card_le_two hS.finite_faces).mp hse
    have hchain : ∀ A B : PreAbstractSimplicialComplex κ,
        Relation.EqvGen IsEdgeOrVertexStellarMove A B →
        (IsCombinatorialSphere A m' ↔ IsCombinatorialSphere B m') ∧
        ((IsCombinatorialSphere A m' → PillowProp m' A) ↔
          (IsCombinatorialSphere B m' → PillowProp m' B)) := by
      intro A B hAB
      induction hAB with
      | rel X Y hM =>
        obtain ⟨τ, u, hτ, hcard, hu, rfl⟩ := isEdgeOrVertexStellarMove_iff.mp hM
        have hs_iff : IsCombinatorialSphere X m' ↔
            IsCombinatorialSphere (stellarSubdivision X τ u) m' :=
          ⟨fun hX ↦ hX.stellarSubdivision hτ hu,
            IsCombinatorialSphere.of_stellarEquivalentUpToRelabeling
              (stellarEquivalent_stellarSubdivision hτ hu).stellarEquivalentUpToRelabeling⟩
        refine ⟨hs_iff, ⟨fun hX hY ↦ ?_, fun hY hX ↦ ?_⟩⟩
        · have hXs := hs_iff.mpr hY
          have hpos : 1 ≤ τ.card := card_pos.mpr (X.isRelLowerSet_faces hτ).1
          rcases eq_or_lt_of_le hpos with hc1 | hc2
          · obtain ⟨x, rfl⟩ := card_eq_one.mp hc1.symm
            rw [stellarSubdivision_singleton_eq_map_swap hτ hu]
            exact pillowProp_map_equiv (Equiv.swap x u) (hX hXs)
          · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (le_antisymm hcard hc2)
            exact pillowProp_stellarSubdivision_edge hXs hxy hτ hu
              (fun m'' hm'' E hE ↦ outer_ih m'' hm'' hE) (hX hXs)
        · exact pillowProp_of_stellarSubdivision hX hτ hu (hY (hs_iff.mp hX))
      | refl _ => exact ⟨Iff.rfl, Iff.rfl⟩
      | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
      | trans _ _ _ _ _ h1 h2 => exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    exact ((hchain S (simplexBoundary γ) heqv).2.mpr fun _ ↦ pillowProp_simplexBoundary hγ) hS

/-- **Spherical Pillow Shelling (Stellar Equivalence Form)**: over an infinite ambient vertex type
`κ`, attaching `disjJoin (simplex W₀) S` (for a combinatorial `m'`-sphere `S` and nonempty proper
restriction `R₀ ⊂ W₀` with `R₀ ∉ M`) onto a finite-face combinatorial `k`-manifold `M`
(`W₀.card + m' = k`) along the boundary union
`disjJoin (⨆ v ∈ R₀, simplex (W₀.erase v)) S ≤ M.pseudomanifoldBoundary k`
preserves intrinsic `StellarEquivalent`. -/
theorem IsCombinatorialManifold.stellarEquivalent_sup_disjJoin_sphere
    {κ : Type*} [DecidableEq κ] [Infinite κ]
    {M S : PreAbstractSimplicialComplex κ} {W₀ R₀ : Finset κ} {m' k : ℕ}
    (hM : IsCombinatorialManifold M k) (hfin : M.faces.Finite)
    (hS : IsCombinatorialSphere S m')
    (hRW : R₀ ⊆ W₀) (hR1 : 1 ≤ R₀.card) (hRW_lt : R₀.card + 1 ≤ W₀.card)
    (hk : W₀.card + m' = k) (hdis : simplex W₀ ⊓ S = ⊥) (hR_not : R₀ ∉ M)
    (hinter : M ⊓ disjJoin (simplex W₀) S = disjJoin (⨆ v ∈ R₀, simplex (W₀.erase v)) S)
    (hbdry : M ⊓ disjJoin (simplex W₀) S ≤ M.pseudomanifoldBoundary k) :
    StellarEquivalent M (M ⊔ disjJoin (simplex W₀) S) :=
  pillowProp_of_isCombinatorialSphere m' hS k M W₀ R₀ hM hfin hRW hR1 hRW_lt hk hdis hR_not
    hinter hbdry

/-- **Spherical Pillow Shelling on Combinatorial Balls**: over any decidable-equality vertex type
`ι`, gluing `disjJoin (simplex W₀) S` (for a combinatorial `m'`-sphere `S` and nonempty proper
restriction `R₀ ⊂ W₀` with `R₀ ∉ B`) onto a combinatorial `k`-ball `B` (`W₀.card + m' = k`) along
`disjJoin (⨆ v ∈ R₀, simplex (W₀.erase v)) S ≤ B.pseudomanifoldBoundary k` yields a combinatorial
`k`-ball `B ⊔ disjJoin (simplex W₀) S`. -/
theorem IsCombinatorialBall.sup_disjJoin_isCombinatorialSphere {ι : Type*} [DecidableEq ι]
    {B S : PreAbstractSimplicialComplex ι} {W₀ R₀ : Finset ι} {m' k : ℕ}
    (hB : IsCombinatorialBall B k) (hS : IsCombinatorialSphere S m')
    (hRW : R₀ ⊆ W₀) (hR1 : 1 ≤ R₀.card) (hRW_lt : R₀.card + 1 ≤ W₀.card)
    (hk : W₀.card + m' = k) (hdis : simplex W₀ ⊓ S = ⊥) (hR_not : R₀ ∉ B)
    (hinter : B ⊓ disjJoin (simplex W₀) S = disjJoin (⨆ v ∈ R₀, simplex (W₀.erase v)) S)
    (hbdry : B ⊓ disjJoin (simplex W₀) S ≤ B.pseudomanifoldBoundary k) :
    IsCombinatorialBall (B ⊔ disjJoin (simplex W₀) S) k := by
  let f : ι → ℕ ⊕ ι := Sum.inr
  have hf : Function.Injective f := Sum.inr_injective
  have hB' : IsCombinatorialBall (B.map f) k :=
    (isCombinatorialBall_map_iff hf).mpr hB
  obtain ⟨hdis', hR'_not, hinter', hbdry'⟩ :=
    pillow_hypotheses_map hf hdis hR_not hinter hbdry
  have hse :=
    hB'.isCombinatorialManifold.stellarEquivalent_sup_disjJoin_sphere
    hB'.finite_faces ((isCombinatorialSphere_map_iff hf).mpr hS) (image_subset_image hRW)
    (by rwa [card_image_of_injective _ hf])
    (by rwa [card_image_of_injective _ hf, card_image_of_injective _ hf])
    (by rwa [card_image_of_injective _ hf])
    hdis' hR'_not hinter' hbdry'
  refine (isCombinatorialBall_map_iff hf).mp ?_
  rw [map_sup_pillow, map_disjJoin, map_simplex]
  exact hB'.of_stellarEquivalentUpToRelabeling hse.symm.stellarEquivalentUpToRelabeling

/-- Concrete `[Nontrivial]` witness on `Fin 4`: shelling the `2`-pillow
`disjJoin (simplex {0, 1}) (simplexBoundary {2, 3})` onto the `2`-ball `simplex {0, 2, 3}` along
`disjJoin (simplex {0}) (simplexBoundary {2, 3})` yields a combinatorial `2`-ball. -/
theorem pillowShelling_fin_four_witness :
    IsCombinatorialBall
      (simplex ({0, 2, 3} : Finset (Fin 4)) ⊔
        disjJoin (simplex {0, 1}) (simplexBoundary {2, 3})) 2 := by
  let B₀ : PreAbstractSimplicialComplex (Fin 4) := simplex {0, 2, 3}
  let S₀ : PreAbstractSimplicialComplex (Fin 4) := simplexBoundary {2, 3}
  let W₀ : Finset (Fin 4) := {0, 1}
  let R₀ : Finset (Fin 4) := {1}
  have hB₀ : IsCombinatorialBall B₀ 2 := isCombinatorialBall_simplex (by decide)
  have hS₀ : IsCombinatorialSphere S₀ 0 := isCombinatorialSphere_simplexBoundary (by decide)
  have hdis : simplex W₀ ⊓ S₀ = ⊥ :=
    inf_eq_bot_iff_forall_singleton.mpr fun x hxW hxS ↦ by
      have hx1 : x ∈ ({0, 1} : Finset (Fin 4)) := singleton_mem_simplex.mp hxW
      have hx2 : x ∈ ({2, 3} : Finset (Fin 4)) :=
        (mem_simplexBoundary.mp hxS).2.subset (mem_singleton_self x)
      rcases mem_insert.mp hx1 with rfl | hx1'
      · exact absurd hx2 (by decide)
      · rw [mem_singleton.mp hx1'] at hx2
        exact absurd hx2 (by decide)
  have hR_not : R₀ ∉ B₀ := fun h ↦
    absurd ((mem_simplex.mp h).2 (by decide : (1 : Fin 4) ∈ R₀)) (by decide)
  have hbiSup_eq : (⨆ v ∈ R₀, simplex (W₀.erase v)) = simplex ({0} : Finset (Fin 4)) := by
    rw [biSup_singleton_pillow]
    have her : W₀.erase 1 = ({0} : Finset (Fin 4)) := by decide
    rw [her]
  have hP_eq : disjJoin (simplex W₀) S₀ =
      simplex ({0, 1, 2} : Finset (Fin 4)) ⊔ simplex {0, 1, 3} := by
    change disjJoin (simplex {0, 1}) (simplexBoundary {2, 3}) = _
    rw [simplexBoundary_pair_eq_sup_point (by decide), disjJoin_sup_right,
      ← simplex_singleton 2, ← simplex_singleton 3, disjJoin_simplex, disjJoin_simplex]
    rfl
  have h0_eq : disjJoin (simplex ({0} : Finset (Fin 4))) S₀ =
      simplex ({0, 2} : Finset (Fin 4)) ⊔ simplex {0, 3} := by
    change disjJoin (simplex {0}) (simplexBoundary {2, 3}) = _
    rw [simplexBoundary_pair_eq_sup_point (by decide), disjJoin_sup_right,
      ← simplex_singleton 2, ← simplex_singleton 3, disjJoin_simplex, disjJoin_simplex]
    rfl
  have hinter : B₀ ⊓ disjJoin (simplex W₀) S₀ =
      disjJoin (⨆ v ∈ R₀, simplex (W₀.erase v)) S₀ := by
    rw [hP_eq, hbiSup_eq, h0_eq]
    change simplex {0, 2, 3} ⊓ (simplex {0, 1, 2} ⊔ simplex {0, 1, 3}) = _
    rw [inf_sup_left_pillow, simplex_inf_simplex, simplex_inf_simplex]
    rfl
  have hbdry : B₀ ⊓ disjJoin (simplex W₀) S₀ ≤ B₀.pseudomanifoldBoundary 2 := by
    rw [hinter, hbiSup_eq, h0_eq]
    change _ ≤ (simplex {0, 2, 3}).pseudomanifoldBoundary 2
    rw [pseudomanifoldBoundary_simplex (by decide) (by decide)]
    refine sup_le ?_ ?_
    · intro σ hσ
      obtain ⟨hne, hsub⟩ := mem_simplex.mp hσ
      refine mem_simplexBoundary.mpr ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun hEq ↦ ?_⟩⟩
      · exact hsub.trans (by decide)
      · exact absurd (hsub (hEq ▸ by decide : (3 : Fin 4) ∈ σ)) (by decide)
    · intro σ hσ
      obtain ⟨hne, hsub⟩ := mem_simplex.mp hσ
      refine mem_simplexBoundary.mpr ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun hEq ↦ ?_⟩⟩
      · exact hsub.trans (by decide)
      · exact absurd (hsub (hEq ▸ by decide : (2 : Fin 4) ∈ σ)) (by decide)
  exact hB₀.sup_disjJoin_isCombinatorialSphere hS₀ (by decide) (by decide) (by decide)
    (by decide) hdis hR_not hinter hbdry

end PillowShelling

end PreAbstractSimplicialComplex
