module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CombinatorialSphere
public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability
public import PaperLib.Order.Interval.ShellablePoset
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Realization

import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Pure

/-!
# Danaraj–Klee's Theorem: Shellable Closed Weak Pseudomanifolds Are Combinatorial Spheres

Strong pseudomanifold structure of combinatorial spheres, subcomplex rigidity for closed weak
pseudomanifolds inside strong pseudomanifolds and combinatorial spheres, Danaraj–Klee's theorem
(1974) proving via boundary-cone bistellar (Pachner) flips that every nonvoid shellable closed
weak $d$-pseudomanifold ($1 \le d$) is a combinatorial $d$-sphere (hence has geometric realization
homeomorphic to $S^d$), and the topological sphere corollary for thin graded bounded posets whose
open-interval order complex is shellable.

## Main declarations

- `PreAbstractSimplicialComplex.IsCombinatorialSphere.isPseudomanifold`:
  every combinatorial $n$-sphere is a strong $n$-pseudomanifold.
- `PreAbstractSimplicialComplex.eq_of_le_of_isClosedWeakPseudomanifold_of_isPseudomanifold`,
  `PreAbstractSimplicialComplex.eq_of_le_of_isCombinatorialSphere_zero`,
  `PreAbstractSimplicialComplex.eq_of_le_of_isCombinatorialSphere`:
  subcomplex rigidity for closed weak pseudomanifolds and combinatorial spheres.
- `IsShellingOrder.isCombinatorialSphere_of_isClosedWeakPseudomanifold`,
  `IsShellable.isCombinatorialSphere_of_isClosedWeakPseudomanifold`
  (in `PreAbstractSimplicialComplex`):
  Danaraj–Klee's theorem (1974) for shellable closed weak $d$-pseudomanifolds ($1 \le d$).
- `AbstractSimplicialComplex.IsCombinatorialSphere.nonempty_homeomorph_sphere_realization`,
  `AbstractSimplicialComplex.IsShellable.nonempty_homeomorph_sphere_of_isClosedWeakPseudomanifold`,
  `Order.IsThinPoset.isCombinatorialSphere_orderComplex_Ioo`,
  `Order.IsThinPoset.nonempty_homeomorph_sphere_orderComplex_Ioo`:
  geometric realization homeomorphisms to $S^d$ for shellable closed weak pseudomanifolds and
  thin shellable graded bounded posets (including $d = 0$).
- `PreAbstractSimplicialComplex.isCombinatorialSphere_simplexBoundary_fin_three_of_shellable`,
  `Order.nonempty_homeomorph_sphere_orderComplex_Ioo_finset_fin_three`,
  `PreAbstractSimplicialComplex.simplex_fin_three_isShellable_not_isCombinatorialSphere`:
  positive and sharpness witnesses on `[Nontrivial]` carriers.

## References

* Huanchen Bao, Xuhua He, *Product structure and regularity theorem for totally nonnegative flag
  varieties*, arXiv:2203.02137 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset

/-! ### 1. Strong pseudomanifold structure of combinatorial spheres and subcomplex rigidity -/

namespace PreAbstractSimplicialComplex

section SpherePseudomanifoldAndRigidity

private def StronglyRidgeConnected {α : Type*} (M : PreAbstractSimplicialComplex α) (n : ℕ) :
    Prop :=
  M.IsPure n ∧
    ∀ σ₁ σ₂ : {σ : Finset α // σ ∈ M ∧ σ.card = n + 1},
      Relation.ReflTransGen (fun τ₁ τ₂ ↦ RidgeAdjacent n τ₁.val τ₂.val) σ₁ σ₂

private lemma stronglyRidgeConnected_map_iff {α β : Type*} [DecidableEq β]
    {M : PreAbstractSimplicialComplex α} {n : ℕ} {f : α → β} (hf : Function.Injective f) :
    StronglyRidgeConnected (M.map f) n ↔ StronglyRidgeConnected M n := by
  classical
  have hadj : ∀ {σ₁ σ₂ : Finset α},
      RidgeAdjacent n (σ₁.image f) (σ₂.image f) ↔ RidgeAdjacent n σ₁ σ₂ := fun {σ₁ σ₂} ↦ by
    rw [ridgeAdjacent_iff_card_inter, ridgeAdjacent_iff_card_inter, ← image_inter _ _ hf,
      card_image_of_injective _ hf, (image_injective hf).ne_iff]
  let g : {σ : Finset α // σ ∈ M ∧ σ.card = n + 1} →
      {τ : Finset β // τ ∈ M.map f ∧ τ.card = n + 1} :=
    fun σ ↦ ⟨σ.val.image f, mem_map_iff.mpr ⟨σ.val, σ.property.1, rfl⟩,
      by rw [card_image_of_injective _ hf, σ.property.2]⟩
  refine and_congr (isPure_map_iff f hf) ⟨fun h σ₁ σ₂ ↦ ?_, fun h σ₁ σ₂ ↦ ?_⟩
  · have hstep : ∀ a b : {τ : Finset β // τ ∈ M.map f ∧ τ.card = n + 1},
        Relation.ReflTransGen (fun τ₁ τ₂ ↦ RidgeAdjacent n τ₁.val τ₂.val) a b →
        ∀ u v : {σ : Finset α // σ ∈ M ∧ σ.card = n + 1}, g u = a → g v = b →
        Relation.ReflTransGen (fun τ₁ τ₂ ↦ RidgeAdjacent n τ₁.val τ₂.val) u v := by
      intro a b hr; induction hr with
      | refl =>
        intro u v hu hv
        exact Subtype.ext (image_injective hf
          ((congrArg Subtype.val hu).trans (congrArg Subtype.val hv).symm)) ▸ .refl
      | @tail b c _ hbc ih =>
        intro u v hu hv
        obtain ⟨w, hwM, hwb⟩ := mem_map_iff.mp b.property.1
        let w' : {σ : Finset α // σ ∈ M ∧ σ.card = n + 1} :=
          ⟨w, hwM, by rw [← card_image_of_injective w hf, hwb, b.property.2]⟩
        have hgw : g w' = b := Subtype.ext hwb
        have hvc' : v.val.image f = c.val := congrArg Subtype.val hv
        refine (ih u w' hu hgw).tail (hadj.mp ?_)
        rw [hwb, hvc']
        exact hbc
    exact hstep (g σ₁) (g σ₂) (h (g σ₁) (g σ₂)) σ₁ σ₂ rfl rfl
  · obtain ⟨u₁, hu₁M, hu₁eq⟩ := mem_map_iff.mp σ₁.property.1
    obtain ⟨u₂, hu₂M, hu₂eq⟩ := mem_map_iff.mp σ₂.property.1
    let w₁ : {σ : Finset α // σ ∈ M ∧ σ.card = n + 1} :=
      ⟨u₁, hu₁M, by rw [← card_image_of_injective u₁ hf, hu₁eq, σ₁.property.2]⟩
    let w₂ : {σ : Finset α // σ ∈ M ∧ σ.card = n + 1} :=
      ⟨u₂, hu₂M, by rw [← card_image_of_injective u₂ hf, hu₂eq, σ₂.property.2]⟩
    have hlift : ∀ a b : {σ : Finset α // σ ∈ M ∧ σ.card = n + 1},
        Relation.ReflTransGen (fun τ₁ τ₂ ↦ RidgeAdjacent n τ₁.val τ₂.val) a b →
        Relation.ReflTransGen (fun τ₁ τ₂ ↦ RidgeAdjacent n τ₁.val τ₂.val) (g a) (g b) := by
      intro a b hr; induction hr with
      | refl => exact .refl
      | @tail _ _ _ hbc ih => exact ih.tail (hadj.mpr hbc)
    exact (Subtype.ext hu₁eq : g w₁ = σ₁) ▸ (Subtype.ext hu₂eq : g w₂ = σ₂) ▸ hlift w₁ w₂ (h w₁ w₂)

private lemma ridgeAdjacent_insert_erase_of_mem {α : Type*} [DecidableEq α] {τ : Finset α}
    {v x y : α} {n : ℕ} (hτc : τ.card = n + 1) (hvτ : v ∉ τ) (hx : x ∈ τ) (hy : y ∈ τ)
    (hxy : x ≠ y) :
    RidgeAdjacent n (insert v (τ.erase x)) (insert v (τ.erase y)) := by
  refine ridgeAdjacent_iff_card_inter.mpr ⟨fun heq ↦ ?_, ?_⟩
  · have hy_in : y ∈ insert v (τ.erase y) := heq ▸ mem_insert_of_mem (mem_erase.mpr ⟨hxy.symm, hy⟩)
    rcases mem_insert.mp hy_in with rfl | hy'
    · exact hvτ hy
    · exact (mem_erase.mp hy').1 rfl
  · have hinter : insert v (τ.erase x) ∩ insert v (τ.erase y) = insert v ((τ.erase x).erase y) := by
      ext z; simp only [mem_inter, mem_insert, mem_erase]; tauto
    rw [hinter, card_insert_of_notMem (fun h ↦ hvτ (mem_of_mem_erase (mem_of_mem_erase h))),
      card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy⟩), card_erase_of_mem hx, hτc]
    have h2 : 2 ≤ τ.card := by
      simpa [card_pair hxy] using card_le_card (insert_subset hx (singleton_subset_iff.mpr hy))
    omega

private lemma stellarSubdivision_facet_structure {α : Type*} [DecidableEq α]
    {M : PreAbstractSimplicialComplex α} {σ : Finset α} {v : α} {n : ℕ}
    (hpure : M.IsPure n) {αf : Finset α}
    (hαL : αf ∈ stellarSubdivision M σ v) (hαc : αf.card = n + 1) (hvα : v ∈ αf) :
    let τ := αf.erase v ∪ σ
    τ ∈ M ∧ τ.card = n + 1 ∧ σ ⊆ τ ∧ ∃ x ∈ σ, αf = insert v (τ.erase x) := by
  obtain ⟨hnotσ, hτM⟩ :=
    (insert_mem_stellarSubdivision_iff (notMem_erase v αf)).mp ((insert_erase hvα).symm ▸ hαL)
  obtain ⟨x, hxσ, hxρ⟩ := not_subset.mp hnotσ
  have hρc : (αf.erase v).card = n := by rw [card_erase_of_mem hvα, hαc]; omega
  have hτge : n + 1 ≤ (αf.erase v ∪ σ).card := by
    have := card_le_card (insert_subset (mem_union_right (αf.erase v) hxσ) subset_union_left)
    rwa [card_insert_of_notMem hxρ, hρc] at this
  have hτc : (αf.erase v ∪ σ).card = n + 1 := le_antisymm (hpure.card_le hτM) hτge
  have hρeq : αf.erase v = (αf.erase v ∪ σ).erase x := eq_of_subset_of_card_le
    (subset_erase.mpr ⟨subset_union_left, hxρ⟩)
    (by rw [card_erase_of_mem (mem_union_right _ hxσ), hτc, hρc]; omega)
  exact ⟨hτM, hτc, subset_union_right, x, hxσ, by rw [← hρeq, insert_erase hvα]⟩

private lemma stronglyRidgeConnected_of_stellarSubdivision {α : Type*} [DecidableEq α]
    {M : PreAbstractSimplicialComplex α} {σ : Finset α} {v : α} {n : ℕ}
    (hσ : σ ∈ M) (hv : ({v} : Finset α) ∉ M)
    (hL : StronglyRidgeConnected (stellarSubdivision M σ v) n) :
    StronglyRidgeConnected M n := by
  let L := stellarSubdivision M σ v
  let FM := {τ : Finset α // τ ∈ M ∧ τ.card = n + 1}
  let FL := {τ : Finset α // τ ∈ L ∧ τ.card = n + 1}
  obtain ⟨hpureL, hconnL⟩ := hL
  have hpureM : M.IsPure n := (isPure_stellarSubdivision_iff hσ hv).mp hpureL
  obtain ⟨x₀, hx₀σ⟩ := (M.isRelLowerSet_faces hσ).1
  let rep : FM → FL := fun τ ↦
    if hστ : σ ⊆ τ.val then
      have hvτ : v ∉ τ.val := notMem_of_singleton_notMem hv τ.property.1
      ⟨insert v (τ.val.erase x₀), insert_erase_mem_stellarSubdivision τ.property.1 hvτ hστ hx₀σ, by
        rw [card_insert_of_notMem (fun h ↦ hvτ (mem_of_mem_erase h)),
          card_erase_of_mem (hστ hx₀σ), τ.property.2]; omega⟩
    else ⟨τ.val, (mem_stellarSubdivision_iff_of_notMem
      (notMem_of_singleton_notMem hv τ.property.1)).mpr ⟨τ.property.1, hστ⟩, τ.property.2⟩
  let par : FL → FM := fun a ↦
    if hva : v ∈ a.val then
      let h := stellarSubdivision_facet_structure hpureM a.property.1 a.property.2 hva
      ⟨a.val.erase v ∪ σ, h.1, h.2.1⟩
    else ⟨a.val, ((mem_stellarSubdivision_iff_of_notMem hva).mp a.property.1).1, a.property.2⟩
  have hpar_rep : ∀ τ : FM, par (rep τ) = τ := fun τ ↦ by
    apply Subtype.ext; dsimp only [rep, par]
    by_cases hστ : σ ⊆ τ.val
    · have hvτ : v ∉ τ.val := notMem_of_singleton_notMem hv τ.property.1
      simp only [hστ, ↓reduceDIte, mem_insert_self]
      rw [erase_insert (fun h ↦ hvτ (mem_of_mem_erase h)),
        erase_union_of_mem hx₀σ τ.val, union_eq_left.mpr hστ]
    · simp only [hστ, ↓reduceDIte, notMem_of_singleton_notMem hv τ.property.1]
  have hstep : ∀ a b : FL, RidgeAdjacent n a.val b.val →
      par a = par b ∨ RidgeAdjacent n (par a).val (par b).val := fun a b hab ↦ by
    by_cases heq : par a = par b
    · exact Or.inl heq
    · refine Or.inr (ridgeAdjacent_iff_card_inter.mpr ⟨fun h ↦ heq (Subtype.ext h), ?_⟩)
      obtain ⟨_, hρc⟩ := ridgeAdjacent_iff_card_inter.mp hab
      let ρ := a.val ∩ b.val
      have hle : ((par a).val ∩ (par b).val).card ≤ n := by
        have hlt : ((par a).val ∩ (par b).val).card < (par a).val.card := by
          by_contra hge
          have h1 : (par a).val ∩ (par b).val = (par a).val :=
            eq_of_subset_of_card_le inter_subset_left (by omega)
          exact heq (Subtype.ext (eq_of_subset_of_card_le
            (h1 ▸ inter_subset_right) (by rw [(par a).property.2, (par b).property.2])))
        rw [(par a).property.2] at hlt; omega
      refine le_antisymm hle ?_
      by_cases hvρ : v ∈ ρ
      · have hva : v ∈ a.val := (mem_inter.mp hvρ).1
        have hvb : v ∈ b.val := (mem_inter.mp hvρ).2
        have hstr := stellarSubdivision_facet_structure hpureM a.property.1 a.property.2 hva
        obtain ⟨x, hxσ, hax⟩ := hstr.2.2.2
        have hx_not_a : x ∉ a.val.erase v := by
          rw [hax, erase_insert (fun h ↦ notMem_of_singleton_notMem hv hstr.1 (mem_of_mem_erase h))]
          exact notMem_erase x _
        have hx_not_ρ : x ∉ ρ.erase v := fun h ↦
          hx_not_a (mem_erase.mpr ⟨(mem_erase.mp h).1, (mem_inter.mp (mem_of_mem_erase h)).1⟩)
        have hsub : insert x (ρ.erase v) ⊆ (par a).val ∩ (par b).val := by
          simp only [par, hva, hvb, ↓reduceDIte]
          refine insert_subset (mem_inter.mpr ⟨mem_union_right _ hxσ, mem_union_right _ hxσ⟩)
            fun z hz ↦ ?_
          obtain ⟨hzv, hzρ⟩ := mem_erase.mp hz
          exact mem_inter.mpr ⟨mem_union_left _ (mem_erase.mpr ⟨hzv, (mem_inter.mp hzρ).1⟩),
            mem_union_left _ (mem_erase.mpr ⟨hzv, (mem_inter.mp hzρ).2⟩)⟩
        have hc := card_le_card hsub
        rw [card_insert_of_notMem hx_not_ρ, card_erase_of_mem hvρ, hρc] at hc
        have h1 : 1 ≤ ρ.card := card_pos.mpr ⟨v, hvρ⟩; omega
      · have hsub_par : ∀ c : FL, ρ ⊆ c.val → ρ ⊆ (par c).val := fun c hρc' ↦ by
          dsimp only [par]; by_cases hvc : v ∈ c.val
          · simp only [hvc, ↓reduceDIte]
            exact (subset_erase.mpr ⟨hρc', hvρ⟩).trans subset_union_left
          · simp only [hvc, ↓reduceDIte]; exact hρc'
        have hc := card_le_card (subset_inter (hsub_par a inter_subset_left)
          (hsub_par b inter_subset_right))
        rwa [hρc] at hc
  refine ⟨hpureM, fun τ₁ τ₂ ↦ ?_⟩
  have hlift : ∀ a b : FL, Relation.ReflTransGen (fun u w ↦ RidgeAdjacent n u.val w.val) a b →
      Relation.ReflTransGen (fun u w ↦ RidgeAdjacent n u.val w.val) (par a) (par b) := by
    intro a b hr; induction hr with
    | refl => exact .refl
    | @tail _ _ _ hbc ih =>
      exact (hstep _ _ hbc).elim (fun heq ↦ heq ▸ ih) (fun hadj ↦ ih.tail hadj)
  simpa only [hpar_rep] using hlift (rep τ₁) (rep τ₂) (hconnL (rep τ₁) (rep τ₂))

private lemma stronglyRidgeConnected_stellarSubdivision {α : Type*} [DecidableEq α]
    {M : PreAbstractSimplicialComplex α} {σ : Finset α} {v : α} {n : ℕ}
    (hσ : σ ∈ M) (hv : ({v} : Finset α) ∉ M) (hM : StronglyRidgeConnected M n) :
    StronglyRidgeConnected (stellarSubdivision M σ v) n := by
  let L := stellarSubdivision M σ v
  let FM := {τ : Finset α // τ ∈ M ∧ τ.card = n + 1}
  let FL := {τ : Finset α // τ ∈ L ∧ τ.card = n + 1}
  let RM : FM → FM → Prop := fun a b ↦ RidgeAdjacent n a.val b.val
  let RL : FL → FL → Prop := fun a b ↦ RidgeAdjacent n a.val b.val
  obtain ⟨hpureM, hconnM⟩ := hM
  obtain ⟨x₀, hx₀σ⟩ := (M.isRelLowerSet_faces hσ).1
  have hmkL : ∀ (τ : FM) (x : α), σ ⊆ τ.val → x ∈ σ →
      insert v (τ.val.erase x) ∈ L ∧ (insert v (τ.val.erase x)).card = n + 1 := fun τ x hστ hxσ ↦ by
    have hvτ : v ∉ τ.val := notMem_of_singleton_notMem hv τ.property.1
    refine ⟨insert_erase_mem_stellarSubdivision τ.property.1 hvτ hστ hxσ, ?_⟩
    rw [card_insert_of_notMem (fun h ↦ hvτ (mem_of_mem_erase h)),
      card_erase_of_mem (hστ hxσ), τ.property.2]; omega
  let rep : FM → FL := fun τ ↦
    if hστ : σ ⊆ τ.val then ⟨insert v (τ.val.erase x₀), hmkL τ x₀ hστ hx₀σ⟩
    else ⟨τ.val, (mem_stellarSubdivision_iff_of_notMem
      (notMem_of_singleton_notMem hv τ.property.1)).mpr ⟨τ.property.1, hστ⟩, τ.property.2⟩
  have hpiece : ∀ (τ : FM) (hστ : σ ⊆ τ.val) (x y : α) (hx : x ∈ σ) (hy : y ∈ σ),
      Relation.ReflTransGen RL ⟨insert v (τ.val.erase x), hmkL τ x hστ hx⟩
        ⟨insert v (τ.val.erase y), hmkL τ y hστ hy⟩ := fun τ hστ x y hx hy ↦ by
    by_cases hxy : x = y
    · subst hxy; exact .refl
    · exact .single (ridgeAdjacent_insert_erase_of_mem τ.property.2
        (notMem_of_singleton_notMem hv τ.property.1) (hστ hx) (hστ hy) hxy)
  have hto_rep : ∀ c : FL, ∃ τ : FM,
      Relation.ReflTransGen RL c (rep τ) ∧ Relation.ReflTransGen RL (rep τ) c := fun c ↦ by
    by_cases hvc : v ∈ c.val
    · have hstr := stellarSubdivision_facet_structure hpureM c.property.1 c.property.2 hvc
      obtain ⟨x, hxσ, hcx⟩ := hstr.2.2.2
      let τ : FM := ⟨c.val.erase v ∪ σ, hstr.1, hstr.2.1⟩
      have hrep : rep τ = ⟨insert v (τ.val.erase x₀), hmkL τ x₀ hstr.2.2.1 hx₀σ⟩ := by
        simp [rep, hstr.2.2.1, τ]
      have hceq : c = ⟨insert v (τ.val.erase x), hmkL τ x hstr.2.2.1 hxσ⟩ := Subtype.ext hcx
      exact ⟨τ, hceq ▸ hrep ▸ hpiece τ hstr.2.2.1 x x₀ hxσ hx₀σ,
        hceq ▸ hrep ▸ hpiece τ hstr.2.2.1 x₀ x hx₀σ hxσ⟩
    · obtain ⟨hcM, hnotσ⟩ := (mem_stellarSubdivision_iff_of_notMem hvc).mp c.property.1
      let τ : FM := ⟨c.val, hcM, c.property.2⟩
      have hrep : rep τ = c := Subtype.ext (by simp [rep, hnotσ, τ])
      exact ⟨τ, hrep ▸ .refl, hrep ▸ .refl⟩
  have hstep : ∀ τ₁ τ₂ : FM, RM τ₁ τ₂ → Relation.ReflTransGen RL (rep τ₁) (rep τ₂) := by
    intro τ₁ τ₂ h12
    obtain ⟨hne, hρc⟩ := ridgeAdjacent_iff_card_inter.mp h12
    let ρ := τ₁.val ∩ τ₂.val
    have hv₁ : v ∉ τ₁.val := notMem_of_singleton_notMem hv τ₁.property.1
    have hv₂ : v ∉ τ₂.val := notMem_of_singleton_notMem hv τ₂.property.1
    by_cases hσρ : σ ⊆ ρ
    · have hστ₁ : σ ⊆ τ₁.val := hσρ.trans inter_subset_left
      have hστ₂ : σ ⊆ τ₂.val := hσρ.trans inter_subset_right
      simp only [rep, hστ₁, hστ₂, ↓reduceDIte]
      refine .single (ridgeAdjacent_iff_card_inter.mpr ⟨fun heq ↦ hne ?_, ?_⟩)
      · have her : τ₁.val.erase x₀ = τ₂.val.erase x₀ := by
          simpa only [erase_insert (fun h ↦ hv₁ (mem_of_mem_erase h)),
            erase_insert (fun h ↦ hv₂ (mem_of_mem_erase h))] using
            congrArg (fun s ↦ s.erase v) heq
        rw [← insert_erase (hστ₁ hx₀σ), her, insert_erase (hστ₂ hx₀σ)]
      · have hinter : insert v (τ₁.val.erase x₀) ∩ insert v (τ₂.val.erase x₀) =
            insert v (ρ.erase x₀) := by
          ext z; simp only [ρ, mem_inter, mem_insert, mem_erase]; tauto
        rw [hinter, card_insert_of_notMem (fun h ↦ hv₁ (mem_inter.mp (mem_of_mem_erase h)).1),
          card_erase_of_mem (hσρ hx₀σ), hρc]
        have h1 : 1 ≤ n := hρc ▸ card_pos.mpr ⟨x₀, hσρ hx₀σ⟩; omega
    · have hbridge : ∀ (u w : FM), u.val ∩ w.val = ρ → σ ⊆ u.val → ¬ σ ⊆ w.val →
          Relation.ReflTransGen RL (rep u) (rep w) ∧
          Relation.ReflTransGen RL (rep w) (rep u) := fun u w huw hσu hnotw ↦ by
        obtain ⟨x, hxσ, hxρ⟩ := not_subset.mp hσρ
        have hvw : v ∉ w.val := notMem_of_singleton_notMem hv w.property.1
        have hρeq : ρ = u.val.erase x := eq_of_subset_of_card_le
          (subset_erase.mpr ⟨huw ▸ inter_subset_left, hxρ⟩)
          (by rw [card_erase_of_mem (hσu hxσ), u.property.2, hρc]; omega)
        let c : FL := ⟨insert v (u.val.erase x), hmkL u x hσu hxσ⟩
        have hrep_u : rep u = ⟨insert v (u.val.erase x₀), hmkL u x₀ hσu hx₀σ⟩ := by simp [rep, hσu]
        have hrep_w : rep w = ⟨w.val, (mem_stellarSubdivision_iff_of_notMem hvw).mpr
            ⟨w.property.1, hnotw⟩, w.property.2⟩ := by simp [rep, hnotw]
        have hadj_cw : RL c (rep w) := by
          rw [hrep_w]
          refine ridgeAdjacent_iff_card_inter.mpr ⟨fun heq ↦ hvw (heq ▸ mem_insert_self v _), ?_⟩
          have hinter : insert v (u.val.erase x) ∩ w.val = ρ := by
            rw [← hρeq]; ext z; simp only [mem_inter, mem_insert]
            exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun e ↦ (hvw (e ▸ h2)).elim) id,
              fun h ↦ ⟨Or.inr h, (huw ▸ inter_subset_right) h⟩⟩
          rw [hinter, hρc]
        exact ⟨(hrep_u ▸ hpiece u hσu x₀ x hx₀σ hxσ).tail hadj_cw,
          .head hadj_cw.symm (hrep_u ▸ hpiece u hσu x x₀ hxσ hx₀σ)⟩
      by_cases hστ₁ : σ ⊆ τ₁.val
      · exact (hbridge τ₁ τ₂ rfl hστ₁ fun h ↦ hσρ (subset_inter hστ₁ h)).1
      · by_cases hστ₂ : σ ⊆ τ₂.val
        · exact (hbridge τ₂ τ₁ (inter_comm _ _) hστ₂ hστ₁).2
        · simp only [rep, hστ₁, hστ₂, ↓reduceDIte]; exact .single h12
  refine ⟨hpureM.stellarSubdivision hv, fun a b ↦ ?_⟩
  have hlift : ∀ τ₁ τ₂ : FM, Relation.ReflTransGen RM τ₁ τ₂ →
      Relation.ReflTransGen RL (rep τ₁) (rep τ₂) := by
    intro τ₁ τ₂ hr; induction hr with
    | refl => exact .refl
    | @tail _ _ _ h23 ih => exact ih.trans (hstep _ _ h23)
  obtain ⟨τ₁, ha1, _⟩ := hto_rep a
  obtain ⟨τ₂, _, hb2⟩ := hto_rep b
  exact (ha1.trans (hlift τ₁ τ₂ (hconnM τ₁ τ₂))).trans hb2

/-- Every combinatorial $n$-sphere is a strong $n$-pseudomanifold (ridge-connected weak
$n$-pseudomanifold). -/
theorem IsCombinatorialSphere.isPseudomanifold {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {n : ℕ} (hK : IsCombinatorialSphere K n) :
    K.IsPseudomanifold n := by
  have hse : ∀ {A B : PreAbstractSimplicialComplex (ι ⊕ ℕ)},
      StellarEquivalent A B → (StronglyRidgeConnected A n ↔ StronglyRidgeConnected B n) := fun h ↦
    h.induction_on (P := fun A B ↦ StronglyRidgeConnected A n ↔ StronglyRidgeConnected B n)
      (fun _ _ hM ↦ let ⟨_, _, hσ, hv, e⟩ := isStellarMove_iff.mp hM
        e ▸ ⟨stronglyRidgeConnected_stellarSubdivision hσ hv,
          stronglyRidgeConnected_of_stellarSubdivision hσ hv⟩)
      (fun _ ↦ Iff.rfl) (fun _ _ ih ↦ ih.symm) (fun _ _ _ h1 h2 ↦ h1.trans h2)
  have hrel : ∀ {A B : PreAbstractSimplicialComplex ι},
      StellarEquivalentUpToRelabeling A B →
        (StronglyRidgeConnected A n ↔ StronglyRidgeConnected B n) := fun h ↦
    h.induction_on (P := fun A B ↦ StronglyRidgeConnected A n ↔ StronglyRidgeConnected B n)
      (fun _ _ f g he ↦ (stronglyRidgeConnected_map_iff f.injective).symm.trans
        ((hse he).trans (stronglyRidgeConnected_map_iff g.injective)))
      (fun _ ↦ Iff.rfl) (fun _ _ ih ↦ ih.symm) (fun _ _ _ h1 h2 ↦ h1.trans h2)
  obtain ⟨V, hV, he⟩ := isCombinatorialSphere_iff.mp hK
  obtain ⟨hsbw, hsbc⟩ := isPseudomanifold_iff.mp (isPseudomanifold_simplexBoundary hV)
  have hsrc : StronglyRidgeConnected K n := (hrel he).mpr ⟨hsbw.isPure, hsbc⟩
  exact isPseudomanifold_iff.mpr
    ⟨(isClosedWeakPseudomanifold_iff.mp hK.isClosedWeakPseudomanifold).1, hsrc.2⟩

/-- **Subcomplex rigidity for pseudomanifolds**: any nonvoid closed weak $n$-pseudomanifold
($1 \le n$) contained in a strong $n$-pseudomanifold coincides with it. -/
theorem eq_of_le_of_isClosedWeakPseudomanifold_of_isPseudomanifold {ι : Type*}
    {K L : PreAbstractSimplicialComplex ι} {n : ℕ} (hn : 1 ≤ n) (hle : K ≤ L) (hKne : K ≠ ⊥)
    (hK : K.IsClosedWeakPseudomanifold n) (hL : L.IsPseudomanifold n) : K = L := by
  classical
  obtain ⟨hKw, hKbot⟩ := isClosedWeakPseudomanifold_iff.mp hK
  obtain ⟨hLw, hLconn⟩ := isPseudomanifold_iff.mp hL
  obtain ⟨ω₀, hω₀K, _⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hKne)
  obtain ⟨σ₀, hσ₀K, _, hσ₀c⟩ := hKw.isPure.exists_coface hω₀K
  have hfacets : ∀ σ : {τ : Finset ι // τ ∈ L ∧ τ.card = n + 1}, σ.val ∈ K := by
    intro σ
    have hpath := hLconn ⟨σ₀, hle hσ₀K, hσ₀c⟩ σ
    induction hpath with
    | refl => exact hσ₀K
    | @tail τ₁ τ₂ _ h12 ih =>
      obtain ⟨_, hρc⟩ := ridgeAdjacent_iff_card_inter.mp h12
      let ρ := τ₁.val ∩ τ₂.val
      have hρne : ρ.Nonempty := card_pos.mp (by dsimp only [ρ]; rw [hρc]; omega)
      have hρK : K.IsRidge n ρ := isRidge_iff.mpr
        ⟨(K.isRelLowerSet_faces ih).2 inter_subset_left hρne, hρc⟩
      have hρL : L.IsRidge n ρ := isRidge_iff.mpr ⟨hle (isRidge_iff.mp hρK).1, hρc⟩
      obtain ⟨-, a, b, hab, hKset⟩ := isInteriorRidge_iff_exists_pair.mp
        ((hKw.isBoundaryRidge_or_isInteriorRidge hρK).resolve_left
          (pseudomanifoldBoundary_eq_bot_iff.mp hKbot ρ))
      have hinc_sub : K.incidentFacets n ρ ⊆ L.incidentFacets n ρ := fun τ hτ ↦
        mem_incidentFacets_iff.mpr
          ⟨hle (mem_incidentFacets_iff.mp hτ).1, (mem_incidentFacets_iff.mp hτ).2⟩
      have hτ₂L : τ₂.val ∈ L.incidentFacets n ρ :=
        mem_incidentFacets_iff.mpr ⟨τ₂.property.1, inter_subset_right, τ₂.property.2⟩
      by_contra hnotK
      have hnot_ab : τ₂.val ∉ ({a, b} : Set (Finset ι)) := fun h ↦
        hnotK (mem_incidentFacets_iff.mp (hKset.symm ▸ h)).1
      have h3sub : ({τ₂.val, a, b} : Set (Finset ι)) ⊆ L.incidentFacets n ρ :=
        fun _ h ↦ h.elim (fun e ↦ e ▸ hτ₂L) (fun h ↦ hinc_sub (hKset.symm ▸ h))
      have h3card : ({τ₂.val, a, b} : Set (Finset ι)).encard = 3 := by
        rw [Set.encard_insert_of_notMem hnot_ab, Set.encard_pair hab]; norm_num
      have hle2 := (Set.encard_mono h3sub).trans ((isWeakPseudomanifold_iff.mp hLw).2 hρL)
      rw [h3card] at hle2; exact absurd hle2 (by decide)
  refine le_antisymm hle fun ω hωL ↦ ?_
  obtain ⟨σ, hσL, hωσ, hσc⟩ := hLw.isPure.exists_coface hωL
  exact (K.isRelLowerSet_faces (hfacets ⟨σ, hσL, hσc⟩)).2 hωσ (L.isRelLowerSet_faces hωL).1

/-- **Zero-dimensional sphere rigidity**: any combinatorial $0$-sphere contained in another
combinatorial $0$-sphere coincides with it. -/
theorem eq_of_le_of_isCombinatorialSphere_zero {ι : Type*} [DecidableEq ι]
    {K L : PreAbstractSimplicialComplex ι} (hle : K ≤ L)
    (hK : IsCombinatorialSphere K 0) (hL : IsCombinatorialSphere L 0) : K = L := by
  obtain ⟨U, hU, rfl⟩ := IsCombinatorialSphere.zero_iff.mp hK
  obtain ⟨V, hV, rfl⟩ := IsCombinatorialSphere.zero_iff.mp hL
  have hUV : U ⊆ V := fun x hx ↦ by
    have hxU : ({x} : Finset ι) ∈ simplexBoundary U := singleton_mem_simplexBoundary.mpr
      ⟨hx, fun e ↦ by have := congrArg card e; simp [hU] at this⟩
    exact (singleton_mem_simplexBoundary.mp (hle hxU)).1
  rw [eq_of_subset_of_card_le hUV (by omega)]

/-- **Combinatorial sphere rigidity**: any combinatorial $n$-sphere contained in another
combinatorial $n$-sphere coincides with it. -/
theorem eq_of_le_of_isCombinatorialSphere {ι : Type*} [DecidableEq ι]
    {K L : PreAbstractSimplicialComplex ι} {n : ℕ} (hle : K ≤ L)
    (hK : IsCombinatorialSphere K n) (hL : IsCombinatorialSphere L n) : K = L := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact eq_of_le_of_isCombinatorialSphere_zero hle hK hL
  · have hKne : K ≠ ⊥ := fun hbot ↦ by
      have hdim := hK.dimension_eq; rw [hbot, dimension_bot] at hdim; exact absurd hdim (by simp)
    exact eq_of_le_of_isClosedWeakPseudomanifold_of_isPseudomanifold hn hle hKne
      hK.isClosedWeakPseudomanifold hL.isPseudomanifold

end SpherePseudomanifoldAndRigidity

/-! ### 2. Danaraj–Klee's theorem via boundary-cone bistellar flips -/

section DanarajKlee

variable {ι : Type*} [DecidableEq ι]

private def idxLe {m : ℕ} (j : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ i ≤ j

private def bdryRidges {m : ℕ} (d : ℕ) (F : Fin m → Finset ι) (j : Fin m) : Finset (Finset ι) :=
  ((idxLe j).biUnion fun i ↦ (F i).powersetCard d).filter fun ρ ↦
    ((idxLe j).filter fun i ↦ ρ ⊆ F i).card = 1

private def boundaryConeFacets {m : ℕ} (d : ℕ) (F : Fin m → Finset ι) (j : Fin m) :
    Finset (Finset (Option ι)) :=
  (idxLe j).image (fun i ↦ (F i).image Option.some) ∪
    (bdryRidges d F j).image (fun ρ ↦ insert none (ρ.image Option.some))

private lemma mem_bdryRidges_iff {d m : ℕ} {F : Fin m → Finset ι} {j : Fin m} {ρ : Finset ι} :
    ρ ∈ bdryRidges d F j ↔
      ρ.card = d ∧ ((idxLe j).filter fun i ↦ ρ ⊆ F i).card = 1 := by
  simp only [bdryRidges, mem_filter, mem_biUnion, mem_powersetCard]
  refine ⟨fun ⟨⟨_, _, _, hρc⟩, hc⟩ ↦ ⟨hρc, hc⟩, fun ⟨hρc, hc⟩ ↦ ⟨?_, hc⟩⟩
  obtain ⟨i, hi⟩ := card_pos.mp (hc ▸ Nat.zero_lt_one)
  obtain ⟨hij, hρi⟩ := mem_filter.mp hi
  exact ⟨i, hij, hρi, hρc⟩

private lemma exists_erase_eq_of_subset_card {W ρ : Finset ι} {d : ℕ}
    (hW : W.card = d + 1) (hsub : ρ ⊆ W) (hρc : ρ.card = d) :
    ∃ x ∈ W, ρ = W.erase x := by
  obtain ⟨x, hx⟩ := card_eq_one.mp
    (by rw [card_sdiff_of_subset hsub, hW, hρc]; omega : (W \ ρ).card = 1)
  have hx_mem : x ∈ W \ ρ := hx.symm ▸ mem_singleton_self x
  exact ⟨x, (mem_sdiff.mp hx_mem).1, eq_of_subset_of_card_le
    (subset_erase.mpr ⟨hsub, (mem_sdiff.mp hx_mem).2⟩)
    (by rw [card_erase_of_mem (mem_sdiff.mp hx_mem).1, hW, hρc]; omega)⟩

private lemma card_filter_subset_of_closed {d m : ℕ} {F : Fin m → Finset ι} (hd : 1 ≤ d)
    (hF : IsShellingOrder d F) (hclosed : (ofFacets F).IsClosedWeakPseudomanifold d)
    {ρ : Finset ι} (hρc : ρ.card = d) (hex : ∃ i : Fin m, ρ ⊆ F i) :
    (Finset.univ.filter fun i : Fin m ↦ ρ ⊆ F i).card = 2 := by
  have hFcard := (isShellingOrder_iff.mp hF).1
  obtain ⟨hweak, hbot⟩ := isClosedWeakPseudomanifold_iff.mp hclosed
  obtain ⟨i₀, hi₀⟩ := hex
  have hρne : ρ.Nonempty := card_pos.mp (by omega)
  have hρr : (ofFacets F).IsRidge d ρ :=
    isRidge_iff.mpr ⟨mem_ofFacets_iff.mpr ⟨hρne, i₀, hi₀⟩, hρc⟩
  have h2 : ((ofFacets F).incidentFacets d ρ).encard = 2 :=
    (isInteriorRidge_iff.mp ((hweak.isBoundaryRidge_or_isInteriorRidge hρr).resolve_left
      (pseudomanifoldBoundary_eq_bot_iff.mp hbot ρ))).2
  have himg : F '' ((Finset.univ.filter fun i : Fin m ↦ ρ ⊆ F i) : Set (Fin m)) =
      (ofFacets F).incidentFacets d ρ := by
    ext σ; simp only [Set.mem_image, mem_coe, mem_filter, mem_univ, true_and,
      mem_incidentFacets_iff]
    refine ⟨fun ⟨i, hρi, hEq⟩ ↦ hEq ▸ ⟨mem_ofFacets_iff.mpr ⟨hρne.mono hρi, i, Subset.rfl⟩,
        hρi, hFcard i⟩, fun ⟨hσ, hρσ, hσc⟩ ↦ ?_⟩
    obtain ⟨_, i, hσi⟩ := mem_ofFacets_iff.mp hσ
    have hEq : σ = F i := eq_of_subset_of_card_le hσi (by rw [hσc, hFcard i])
    exact ⟨i, hEq ▸ hρσ, hEq.symm⟩
  have hcard : ((Finset.univ.filter fun i : Fin m ↦ ρ ⊆ F i).card : ℕ∞) = 2 := by
    rw [← Set.encard_coe_eq_coe_finsetCard, ← hF.injective.injOn.encard_image, himg, h2]
  exact_mod_cast hcard

private lemma bdryRidges_zero {d m : ℕ} {F : Fin m → Finset ι} (hm : 0 < m)
    (hF : IsShellingOrder d F) :
    bdryRidges d F ⟨0, hm⟩ = (F ⟨0, hm⟩).image (F ⟨0, hm⟩).erase := by
  have hFcard := (isShellingOrder_iff.mp hF).1
  have hidx0 : idxLe (⟨0, hm⟩ : Fin m) = {⟨0, hm⟩} := by
    ext i; simp only [idxLe, mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h ↦ Fin.ext (Nat.le_zero.mp h), fun h ↦ h ▸ le_rfl⟩
  ext ρ; rw [mem_bdryRidges_iff, mem_image, hidx0]
  constructor
  · rintro ⟨hρc, hc⟩
    obtain ⟨i, hi⟩ := card_pos.mp (hc ▸ Nat.zero_lt_one)
    obtain ⟨hi0, hρi⟩ := mem_filter.mp hi
    obtain ⟨x, hx, hEq⟩ :=
      exists_erase_eq_of_subset_card (hFcard ⟨0, hm⟩) (mem_singleton.mp hi0 ▸ hρi) hρc
    exact ⟨x, hx, hEq.symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨by rw [card_erase_of_mem hx, hFcard ⟨0, hm⟩]; omega, ?_⟩
    have hf : ({⟨0, hm⟩} : Finset (Fin m)).filter (fun i ↦ (F ⟨0, hm⟩).erase x ⊆ F i) =
        {⟨0, hm⟩} := by
      ext i; simp only [mem_filter, mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ erase_subset x _⟩⟩
    rw [hf, card_singleton]

private lemma ofFacetFinset_boundaryConeFacets_zero {d m : ℕ} {F : Fin m → Finset ι} (hm : 0 < m)
    (hF : IsShellingOrder d F) :
    ofFacetFinset (boundaryConeFacets d F ⟨0, hm⟩) =
      simplexBoundary (insert none ((F ⟨0, hm⟩).image Option.some)) := by
  let W := F ⟨0, hm⟩
  have hidx0 : idxLe (⟨0, hm⟩ : Fin m) = {⟨0, hm⟩} := by
    ext i; simp only [idxLe, mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h ↦ Fin.ext (Nat.le_zero.mp h), fun h ↦ h ▸ le_rfl⟩
  refine SetLike.ext fun ω ↦ ?_
  rw [mem_ofFacetFinset_iff, mem_simplexBoundary]
  refine and_congr_right fun _ ↦ ⟨fun ⟨φ, hφ, hωφ⟩ ↦ ?_, fun hωV ↦ ?_⟩
  · simp only [boundaryConeFacets, hidx0, bdryRidges_zero hm hF, image_singleton, mem_union,
      mem_singleton, mem_image] at hφ
    rcases hφ with rfl | ⟨_, ⟨x, hxW, rfl⟩, rfl⟩
    · exact hωφ.trans_ssubset (ssubset_insert (by simp))
    · refine hωφ.trans_ssubset (Finset.ssubset_iff_subset_ne.mpr
        ⟨insert_subset_insert none (image_subset_image (erase_subset x W)), fun hEq ↦ ?_⟩)
      have hx_in : Option.some x ∈ insert none ((W.erase x).image Option.some) :=
        hEq.symm ▸ mem_insert_of_mem (mem_image_of_mem Option.some hxW)
      simp at hx_in
  · obtain ⟨y, hyV, hyω⟩ := exists_of_ssubset hωV
    rcases mem_insert.mp hyV with rfl | hyW
    · refine ⟨W.image Option.some, mem_union_left _ (by simp [hidx0, W]), fun z hz ↦ ?_⟩
      exact (mem_insert.mp (hωV.subset hz)).resolve_left fun e ↦ hyω (e ▸ hz)
    · obtain ⟨x, hxW, rfl⟩ := mem_image.mp hyW
      refine ⟨insert none ((W.erase x).image Option.some),
        mem_union_right _ (mem_image_of_mem _
          (by rw [bdryRidges_zero hm hF]; exact mem_image_of_mem _ hxW)),
        fun z hz ↦ ?_⟩
      rcases mem_insert.mp (hωV.subset hz) with rfl | hzW
      · exact mem_insert_self none _
      · obtain ⟨a, haW, rfl⟩ := mem_image.mp hzW
        exact mem_insert_of_mem (mem_image_of_mem Option.some
          (mem_erase.mpr ⟨fun h ↦ hyω (h ▸ hz), haW⟩))

private lemma bdryRidges_succ_eq {d m : ℕ} {F : Fin m → Finset ι} (hd : 1 ≤ d)
    (hF : IsShellingOrder d F) (hclosed : (ofFacets F).IsClosedWeakPseudomanifold d)
    {k : ℕ} (hk1 : k + 1 < m) :
    let j : Fin m := ⟨k, Nat.lt_of_succ_lt hk1⟩
    let j1 : Fin m := ⟨k + 1, hk1⟩
    let W := F j1
    let R := restrictionSet F j1
    (∀ x ∈ R, W.erase x ∈ bdryRidges d F j) ∧
    bdryRidges d F j1 = (bdryRidges d F j \ R.image W.erase) ∪ (W \ R).image W.erase := by
  intro j j1 W R
  have hFcard := (isShellingOrder_iff.mp hF).1
  have hj1_not_le : j1 ∉ idxLe j := by simp [idxLe, j, j1]
  have hidx_succ : idxLe j1 = insert j1 (idxLe j) := by
    ext i; simp only [idxLe, mem_filter, mem_univ, true_and, mem_insert, Fin.le_iff_val_le_val,
      Fin.ext_iff, j, j1]; omega
  have hcard_er : ∀ x ∈ W, (W.erase x).card = d := fun x hx ↦ by
    rw [card_erase_of_mem hx, hFcard j1]; omega
  have hR_bdry : ∀ x ∈ R, W.erase x ∈ bdryRidges d F j := fun x hxR ↦ by
    obtain ⟨hxW, i₀, hi₀lt, hi₀sub⟩ := mem_restrictionSet_iff_erase_subset.mp hxR
    have hi₀le : i₀ ∈ idxLe j := mem_filter.mpr ⟨mem_univ _, Nat.le_of_lt_succ hi₀lt⟩
    have h2 := card_filter_subset_of_closed hd hF hclosed (hcard_er x hxW)
      ⟨j1, erase_subset x W⟩
    have hsub_er : ((idxLe j).filter fun i ↦ W.erase x ⊆ F i) ⊆
        (Finset.univ.filter fun i ↦ W.erase x ⊆ F i).erase j1 := fun i hi ↦ by
      obtain ⟨hile, hsub⟩ := mem_filter.mp hi
      exact mem_erase.mpr ⟨fun h ↦ hj1_not_le (h ▸ hile), mem_filter.mpr ⟨mem_univ _, hsub⟩⟩
    have hj1_mem : j1 ∈ Finset.univ.filter (fun i : Fin m ↦ W.erase x ⊆ F i) :=
      mem_filter.mpr ⟨mem_univ j1, erase_subset x W⟩
    have hle1 : ((idxLe j).filter fun i ↦ W.erase x ⊆ F i).card ≤ 1 := by
      have := card_le_card hsub_er; rw [card_erase_of_mem hj1_mem, h2] at this; omega
    have hge1 : 1 ≤ ((idxLe j).filter fun i ↦ W.erase x ⊆ F i).card :=
      card_pos.mpr ⟨i₀, mem_filter.mpr ⟨hi₀le, hi₀sub⟩⟩
    exact mem_bdryRidges_iff.mpr ⟨hcard_er x hxW, le_antisymm hle1 hge1⟩
  refine ⟨hR_bdry, ?_⟩
  ext ρ
  rw [mem_bdryRidges_iff, mem_union, mem_sdiff, mem_bdryRidges_iff, mem_image, mem_image]
  by_cases hρW : ρ ⊆ W ∧ ρ.card = d
  · obtain ⟨hsubW, hρc⟩ := hρW
    obtain ⟨x, hxW, hρeq⟩ := exists_erase_eq_of_subset_card (hFcard j1) hsubW hρc
    have hfilt : ((idxLe j1).filter fun i ↦ ρ ⊆ F i) =
        insert j1 ((idxLe j).filter fun i ↦ ρ ⊆ F i) := by
      rw [hidx_succ, filter_insert]; simp only [show ρ ⊆ F j1 from hsubW, ↓reduceIte]
    have hnot : j1 ∉ (idxLe j).filter fun i ↦ ρ ⊆ F i := fun h ↦ hj1_not_le (mem_filter.mp h).1
    rw [hfilt, card_insert_of_notMem hnot]
    by_cases hxR : x ∈ R
    · have hc1 : ((idxLe j).filter fun i ↦ ρ ⊆ F i).card = 1 :=
        (mem_bdryRidges_iff.mp (hρeq ▸ hR_bdry x hxR)).2
      have hnotS : ¬ ∃ y ∈ W \ R, W.erase y = ρ := fun ⟨y, hyS, hy⟩ ↦
        (mem_sdiff.mp hyS).2 ((erase_inj W (mem_sdiff.mp hyS).1).mp (hy.trans hρeq) ▸ hxR)
      simp only [hc1, hnotS, or_false, Nat.reduceEqDiff, and_false, false_iff, not_and, not_not]
      exact fun _ ↦ ⟨x, hxR, hρeq.symm⟩
    · have hc0 : ((idxLe j).filter fun i ↦ ρ ⊆ F i).card = 0 := by
        by_contra hne
        obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
        obtain ⟨hile, hsub⟩ := mem_filter.mp hi
        exact hxR (mem_restrictionSet_iff_erase_subset.mpr
          ⟨hxW, i, Nat.lt_succ_of_le (mem_filter.mp hile).2, hρeq ▸ hsub⟩)
      exact ⟨fun _ ↦ Or.inr ⟨x, mem_sdiff.mpr ⟨hxW, hxR⟩, hρeq.symm⟩, fun _ ↦ ⟨hρc, by omega⟩⟩
  · by_cases hρc : ρ.card = d
    · have hnotW : ¬ ρ ⊆ W := fun h ↦ hρW ⟨h, hρc⟩
      have hfilt_eq : ((idxLe j1).filter fun i ↦ ρ ⊆ F i) =
          (idxLe j).filter fun i ↦ ρ ⊆ F i := by
        rw [hidx_succ, filter_insert]; simp only [show ¬ ρ ⊆ F j1 from hnotW, ↓reduceIte]
      have hnotR : ¬ ∃ x ∈ R, W.erase x = ρ := fun ⟨x, _, hEq⟩ ↦ hnotW (hEq ▸ erase_subset x W)
      have hnotS : ¬ ∃ y ∈ W \ R, W.erase y = ρ := fun ⟨y, _, hEq⟩ ↦ hnotW (hEq ▸ erase_subset y W)
      simp only [hρc, hfilt_eq, hnotR, hnotS, true_and, not_false_eq_true, and_true, or_false]
    · have hnotS : ¬ ∃ y ∈ W \ R, W.erase y = ρ := fun ⟨y, hyS, hEq⟩ ↦
        hρc (hEq ▸ hcard_er y (mem_sdiff.mp hyS).1)
      simp only [hρc, hnotS, false_and, or_false]

private lemma boundaryConeFacets_flip_eq {d m : ℕ} {F : Fin m → Finset ι} (hd : 1 ≤ d)
    (hF : IsShellingOrder d F) (hclosed : (ofFacets F).IsClosedWeakPseudomanifold d)
    {k : ℕ} (hk1 : k + 1 < m) :
    let j : Fin m := ⟨k, Nat.lt_of_succ_lt hk1⟩
    let j1 : Fin m := ⟨k + 1, hk1⟩
    let W := F j1
    let R := restrictionSet F j1
    let σ : Finset (Option ι) := insert none ((W \ R).image Option.some)
    let τ : Finset (Option ι) := R.image Option.some
    (boundaryConeFacets d F j \ τ.image fun x ↦ σ ∪ τ.erase x) ∪
        (σ.image fun y ↦ τ ∪ σ.erase y) =
      boundaryConeFacets d F j1 := by
  intro j j1 W R σ τ
  have hRsub : R ⊆ W := restrictionSet_subset F j1
  obtain ⟨_, hbdry_succ⟩ := bdryRidges_succ_eq hd hF hclosed hk1
  change bdryRidges d F j1 =
      (bdryRidges d F j \ R.image W.erase) ∪ (W \ R).image W.erase at hbdry_succ
  have hidx_succ : idxLe j1 = insert j1 (idxLe j) := by
    ext i; simp only [idxLe, mem_filter, mem_univ, true_and, mem_insert, Fin.le_iff_val_le_val,
      Fin.ext_iff, j, j1]; omega
  have hswapR : ∀ r ∈ R,
      σ ∪ τ.erase (Option.some r) = insert none ((W.erase r).image Option.some) :=
    fun r hrR ↦ by
      ext (_ | a)
      · simp [σ, τ]
      · simp only [σ, τ, mem_union, mem_insert, mem_erase, mem_image, mem_sdiff,
          Option.some.injEq, ne_eq, reduceCtorEq, false_or, exists_eq_right]
        exact ⟨fun h ↦ h.elim (fun ⟨haW, haR⟩ ↦ ⟨fun e ↦ haR (e ▸ hrR), haW⟩)
          (fun ⟨har, haR⟩ ↦ ⟨har, hRsub haR⟩), fun ⟨har, haW⟩ ↦
          if haR : a ∈ R then Or.inr ⟨har, haR⟩ else Or.inl ⟨haW, haR⟩⟩
  have hswapS : ∀ s ∈ W \ R, τ ∪ σ.erase (Option.some s) =
      insert none ((W.erase s).image Option.some) := fun s hsS ↦ by
    ext (_ | a)
    · simp [σ, τ]
    · simp only [σ, τ, mem_union, mem_insert, mem_erase, mem_image, mem_sdiff,
        Option.some.injEq, ne_eq, reduceCtorEq, false_or, exists_eq_right]
      exact ⟨fun h ↦ h.elim (fun haR ↦ ⟨fun e ↦ (mem_sdiff.mp hsS).2 (e ▸ haR), hRsub haR⟩)
        (fun ⟨has, haW, _⟩ ↦ ⟨has, haW⟩), fun ⟨has, haW⟩ ↦
        if haR : a ∈ R then Or.inl haR else Or.inr ⟨has, haW, haR⟩⟩
  have hnone_img : τ ∪ σ.erase none = W.image Option.some := by
    ext (_ | a)
    · simp [σ, τ]
    · simp only [σ, τ, mem_union, mem_erase, mem_insert, mem_image, mem_sdiff,
        Option.some.injEq, ne_eq, Option.some_ne_none, not_false_eq_true, true_and,
        false_or, exists_eq_right]
      exact ⟨fun h ↦ h.elim (fun haR ↦ hRsub haR) (·.1),
        fun haW ↦ if haR : a ∈ R then Or.inl haR else Or.inr ⟨haW, haR⟩⟩
  ext φ
  simp only [boundaryConeFacets, hidx_succ, hbdry_succ, image_insert, image_union, mem_union,
    mem_sdiff, mem_insert, mem_image]
  constructor
  · rintro (⟨hφBF, hnot_rm⟩ | ⟨y, hyσ, rfl⟩)
    · rcases hφBF with ⟨i, hile, rfl⟩ | ⟨ρ, hρ, rfl⟩
      · exact Or.inl (Or.inr ⟨i, hile, rfl⟩)
      · refine Or.inr (Or.inl ⟨ρ, ⟨hρ, fun ⟨r, hrR, hρeq⟩ ↦
          hnot_rm ⟨Option.some r, mem_image_of_mem Option.some hrR, by rw [hswapR r hrR, hρeq]⟩⟩,
          rfl⟩)
    · rcases mem_insert.mp hyσ with rfl | hyS
      · exact Or.inl (Or.inl hnone_img)
      · obtain ⟨s, hsS, rfl⟩ := mem_image.mp hyS
        exact Or.inr (Or.inr ⟨W.erase s, ⟨s, mem_sdiff.mp hsS, rfl⟩, (hswapS s hsS).symm⟩)
  · rintro ((rfl | ⟨i, hile, rfl⟩) | (⟨ρ, hρsdiff, rfl⟩ | ⟨ρ, hρS, rfl⟩))
    · exact Or.inr ⟨none, mem_insert_self none _, hnone_img⟩
    · refine Or.inl ⟨Or.inl ⟨i, hile, rfl⟩, fun ⟨x, hxτ, hEq⟩ ↦ ?_⟩
      obtain ⟨r, hrR, rfl⟩ := mem_image.mp hxτ
      have hnone_in : none ∈ (F i).image Option.some := hEq ▸ hswapR r hrR ▸ mem_insert_self none _
      simp at hnone_in
    · obtain ⟨hρ, hρnotR⟩ := hρsdiff
      refine Or.inl ⟨Or.inr ⟨ρ, hρ, rfl⟩, fun ⟨x, hxτ, hEq⟩ ↦ ?_⟩
      obtain ⟨r, hrR, rfl⟩ := mem_image.mp hxτ
      rw [hswapR r hrR] at hEq
      have hEq' : (W.erase r).image Option.some = ρ.image Option.some := by
        have h1 : none ∉ (W.erase r).image Option.some := by simp
        have h2 : none ∉ ρ.image Option.some := by simp
        simpa only [Finset.erase_insert h1, Finset.erase_insert h2] using
          congrArg (fun s ↦ s.erase none) hEq
      exact hρnotR ⟨r, hrR, image_injective (Option.some_injective ι) hEq'⟩
    · obtain ⟨s, ⟨hsW, hsR⟩, rfl⟩ := hρS
      exact Or.inr ⟨Option.some s,
        mem_insert_of_mem (mem_image_of_mem Option.some (mem_sdiff.mpr ⟨hsW, hsR⟩)),
        hswapS s (mem_sdiff.mpr ⟨hsW, hsR⟩)⟩

private lemma danaraj_klee_step_proper {d m : ℕ} {F : Fin m → Finset ι} (hd : 1 ≤ d)
    (hF : IsShellingOrder d F) (hclosed : (ofFacets F).IsClosedWeakPseudomanifold d)
    {k : ℕ} (hk1 : k + 1 < m)
    (hSphere : IsCombinatorialSphere
      (ofFacetFinset (boundaryConeFacets d F ⟨k, Nat.lt_of_succ_lt hk1⟩)) d)
    (hSne : (F ⟨k + 1, hk1⟩ \ restrictionSet F ⟨k + 1, hk1⟩).Nonempty) :
    (bdryRidges d F ⟨k + 1, hk1⟩).Nonempty ∧
      IsCombinatorialSphere (ofFacetFinset (boundaryConeFacets d F ⟨k + 1, hk1⟩)) d := by
  have hFcard := (isShellingOrder_iff.mp hF).1
  let j : Fin m := ⟨k, Nat.lt_of_succ_lt hk1⟩
  let j1 : Fin m := ⟨k + 1, hk1⟩
  let W := F j1
  let R := restrictionSet F j1
  let S := W \ R
  let BF := boundaryConeFacets d F j
  let B := ofFacetFinset BF
  have hRsub : R ⊆ W := restrictionSet_subset F j1
  have hRne : R.Nonempty := hF.restrictionSet_nonempty (j := j1) (Nat.succ_pos k)
  obtain ⟨hR_bdry, hbdry_succ⟩ := bdryRidges_succ_eq hd hF hclosed hk1
  refine ⟨let ⟨y, hyS⟩ := hSne
    ⟨W.erase y, hbdry_succ ▸ mem_union_right _ (mem_image_of_mem _ hyS)⟩, ?_⟩
  let σ : Finset (Option ι) := insert none (S.image Option.some)
  let τ : Finset (Option ι) := R.image Option.some
  have hσne : σ.Nonempty := insert_nonempty _ _
  have hτne : τ.Nonempty := hRne.image Option.some
  have hdisj : Disjoint σ τ := disjoint_left.mpr fun z hzσ hzτ ↦ by
    obtain ⟨r, hrR, rfl⟩ := mem_image.mp hzτ
    rcases mem_insert.mp hzσ with h | hzS
    · exact Option.some_ne_none r h
    · obtain ⟨s, hsS, hs⟩ := mem_image.mp hzS
      exact (mem_sdiff.mp hsS).2 (Option.some.inj hs ▸ hrR)
  have hτnot : τ ∉ B := fun hmem ↦ by
    obtain ⟨-, φ, hφ, hτφ⟩ := mem_ofFacetFinset_iff.mp hmem
    have hRlt : ∃ i < j1, R ⊆ F i := by
      rcases mem_union.mp hφ with h1 | h2
      · obtain ⟨i, hile, rfl⟩ := mem_image.mp h1
        exact ⟨i, Nat.lt_succ_of_le (mem_filter.mp hile).2,
          (image_subset_image_iff (Option.some_injective ι)).mp hτφ⟩
      · obtain ⟨ρ, hρ, rfl⟩ := mem_image.mp h2
        obtain ⟨-, hc⟩ := mem_bdryRidges_iff.mp hρ
        obtain ⟨i, hi⟩ := card_pos.mp (hc ▸ Nat.zero_lt_one)
        obtain ⟨hile, hρi⟩ := mem_filter.mp hi
        have hRρ : R ⊆ ρ := fun x hxR ↦ by
          rcases mem_insert.mp (hτφ (mem_image_of_mem Option.some hxR)) with h | h
          · exact (Option.some_ne_none x h).elim
          · obtain ⟨a, haρ, ha⟩ := mem_image.mp h; exact Option.some.inj ha ▸ haρ
        exact ⟨i, Nat.lt_succ_of_le (mem_filter.mp hile).2, hRρ.trans hρi⟩
    exact (hF.exists_lt_subset_iff hRsub).mp hRlt Subset.rfl
  have hAsub : ∀ x ∈ τ, σ ∪ τ.erase x ∈ BF := fun x hxτ ↦ by
    obtain ⟨r, hrR, rfl⟩ := mem_image.mp hxτ
    have hswap : σ ∪ τ.erase (Option.some r) = insert none ((W.erase r).image Option.some) := by
      ext (_ | a)
      · simp [σ, τ]
      · simp only [σ, τ, S, mem_union, mem_insert, mem_erase, mem_image, mem_sdiff,
          Option.some.injEq, ne_eq, reduceCtorEq, false_or, exists_eq_right]
        exact ⟨fun h ↦ h.elim (fun ⟨haW, haR⟩ ↦ ⟨fun e ↦ haR (e ▸ hrR), haW⟩)
          (fun ⟨har, haR⟩ ↦ ⟨har, hRsub haR⟩), fun ⟨har, haW⟩ ↦
          if haR : a ∈ R then Or.inr ⟨har, haR⟩ else Or.inl ⟨haW, haR⟩⟩
    rw [hswap]; exact mem_union_right _ (mem_image_of_mem _ (hR_bdry r hrR))
  have hBFcard : ∀ φ ∈ BF, φ.card = d + 1 := fun φ hφ ↦ by
    rcases mem_union.mp hφ with h1 | h2
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h1
      rw [card_image_of_injective _ (Option.some_injective ι), hFcard i]
    · obtain ⟨ρ, hρ, rfl⟩ := mem_image.mp h2
      rw [card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective ι),
        (mem_bdryRidges_iff.mp hρ).1]
  have hRS_card : R.card + S.card = d + 1 := by
    rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset hRsub, hFcard j1]
  have hσcard : σ.card = S.card + 1 := by
    rw [card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective ι)]
  have hτcard : τ.card = R.card := card_image_of_injective _ (Option.some_injective ι)
  have hstar : ∀ φ ∈ BF, σ ⊆ φ → ∃ x ∈ τ, φ = σ ∪ τ.erase x := fun φ hφ hσφ ↦ by
    by_cases hR1 : R.card = 1
    · obtain ⟨r, hr⟩ := card_eq_one.mp hR1
      have hφeq : φ = σ := (eq_of_subset_of_card_le hσφ (by rw [hBFcard φ hφ, hσcard]; omega)).symm
      exact ⟨Option.some r, mem_image_of_mem Option.some (hr.symm ▸ mem_singleton_self r), by
        rw [hφeq, show τ = {Option.some r} by simp [τ, hr], erase_singleton, union_empty]⟩
    · have hRge2 : 2 ≤ R.card := by have := card_pos.mpr hRne; omega
      have hσB : σ ∈ B := let ⟨x, hx⟩ := hτne
        mem_ofFacetFinset_iff.mpr ⟨hσne, σ ∪ τ.erase x, hAsub x hx, subset_union_left⟩
      have hlink_sph : IsCombinatorialSphere (link B σ) (R.card - 2) := by
        simpa only [show d - σ.card = R.card - 2 by omega] using
          hSphere.link_isCombinatorialSphere hσB (by omega)
      have hsb_sph : IsCombinatorialSphere (simplexBoundary τ) (R.card - 2) :=
        isCombinatorialSphere_simplexBoundary (by rw [hτcard]; omega)
      have hsb_le : simplexBoundary τ ≤ link B σ := fun η hη ↦ by
        obtain ⟨hηne, hητ⟩ := mem_simplexBoundary.mp hη
        obtain ⟨x, hxτ, hxη⟩ := exists_of_ssubset hητ
        exact mem_link_nonempty.mpr ⟨hηne, hdisj.symm.mono_left hητ.subset,
          mem_ofFacetFinset_iff.mpr ⟨hηne.mono subset_union_left, σ ∪ τ.erase x, hAsub x hxτ,
            union_subset ((subset_erase.mpr ⟨hητ.subset, hxη⟩).trans subset_union_right)
              subset_union_left⟩⟩
      have hlink_eq : simplexBoundary τ = link B σ :=
        eq_of_le_of_isCombinatorialSphere hsb_le hsb_sph hlink_sph
      have hηc : (φ \ σ).card = R.card - 1 := by
        rw [card_sdiff_of_subset hσφ, hBFcard φ hφ, hσcard]; omega
      have hηne : (φ \ σ).Nonempty := card_pos.mp (by omega)
      have hη_in : φ \ σ ∈ simplexBoundary τ := hlink_eq ▸ mem_link_nonempty.mpr
        ⟨hηne, sdiff_disjoint, by
          rw [sdiff_union_of_subset hσφ]
          exact mem_ofFacetFinset_iff.mpr ⟨hηne.mono sdiff_subset, φ, hφ, Subset.rfl⟩⟩
      obtain ⟨x, hxτ, hηeq⟩ := exists_erase_eq_of_subset_card
        (by rw [hτcard]; omega : τ.card = (R.card - 1) + 1)
        (mem_simplexBoundary.mp hη_in).2.subset hηc
      exact ⟨x, hxτ, by rw [← union_sdiff_of_subset hσφ, hηeq]⟩
  have hflip :=
    (ofFacetFinset_isCombinatorialSphere_iff_of_flip hσne hτne hdisj hτnot hAsub hstar).mp hSphere
  rwa [boundaryConeFacets_flip_eq hd hF hclosed hk1] at hflip

private lemma boundaryCone_eq_stellarSubdivision_of_spanning {d m : ℕ} {F : Fin m → Finset ι}
    (hF : IsShellingOrder d F) {k : ℕ} (hk1 : k + 1 < m) (hlast : k + 1 + 1 = m)
    (hbdry_j : bdryRidges d F ⟨k, Nat.lt_of_succ_lt hk1⟩ =
      (F ⟨k + 1, hk1⟩).image (F ⟨k + 1, hk1⟩).erase) :
    ofFacetFinset (boundaryConeFacets d F ⟨k, Nat.lt_of_succ_lt hk1⟩) =
      stellarSubdivision ((ofFacets F).map Option.some)
        ((F ⟨k + 1, hk1⟩).image Option.some) none := by
  have hFcard := (isShellingOrder_iff.mp hF).1
  let j : Fin m := ⟨k, Nat.lt_of_succ_lt hk1⟩
  let j1 : Fin m := ⟨k + 1, hk1⟩
  let W := F j1
  have hWne : W.Nonempty := card_pos.mp (by rw [hFcard j1]; omega)
  have hW_bdry : ∀ x ∈ W, W.erase x ∈ bdryRidges d F j := fun x hx ↦
    hbdry_j.symm ▸ mem_image_of_mem _ hx
  have hK_eq : (ofFacets F).map Option.some =
      ofFacetFinset ((idxLe j1).image fun i ↦ (F i).image Option.some) := by
    have hidx_univ : idxLe j1 = Finset.univ := by
      ext i; simp only [idxLe, mem_filter, mem_univ, true_and, iff_true, Fin.le_iff_val_le_val, j1]
      have := i.isLt; omega
    refine SetLike.ext fun ω ↦ ?_
    rw [mem_map_iff, mem_ofFacetFinset_iff, hidx_univ]
    exact ⟨fun ⟨σ, hσ, hEq⟩ ↦ let ⟨hσne, i, hσi⟩ := mem_ofFacets_iff.mp hσ
        ⟨hEq ▸ hσne.image _, (F i).image Option.some, mem_image_of_mem _ (mem_univ i),
          hEq ▸ image_subset_image hσi⟩,
      fun ⟨hωne, _, hφ, hωφ⟩ ↦ let ⟨i, _, hφeq⟩ := mem_image.mp hφ
        let ⟨σ, hσi, hEq⟩ := subset_image_iff.mp (hφeq ▸ hωφ)
        ⟨σ, mem_ofFacets_iff.mpr ⟨image_nonempty.mp (hEq ▸ hωne), i, hσi⟩, hEq⟩⟩
  refine SetLike.ext fun ω ↦ ?_
  by_cases hnone : none ∈ ω
  · rw [← insert_erase hnone, insert_mem_stellarSubdivision_iff (notMem_erase none ω),
      mem_ofFacetFinset_iff]
    constructor
    · rintro ⟨-, φ, hφ, hωφ⟩
      rcases mem_union.mp hφ with h1 | h2
      · obtain ⟨i, _, rfl⟩ := mem_image.mp h1
        have : none ∈ (F i).image Option.some := hωφ (mem_insert_self none _); simp at this
      · obtain ⟨ρ, hρ, rfl⟩ := mem_image.mp h2
        obtain ⟨x, hxW, rfl⟩ := mem_image.mp (hbdry_j ▸ hρ)
        have hsub_er : ω.erase none ⊆ (W.erase x).image Option.some := fun z hz ↦
          (mem_insert.mp (hωφ (mem_insert_of_mem hz))).resolve_left (mem_erase.mp hz).1
        refine ⟨fun hsub ↦ ?_, ?_⟩
        · have := hsub_er (hsub (mem_image_of_mem Option.some hxW)); simp at this
        · rw [union_eq_right.mpr (hsub_er.trans (image_subset_image (erase_subset x W)))]
          exact mem_map_iff.mpr ⟨W, mem_ofFacets_iff.mpr ⟨hWne, j1, Subset.rfl⟩, rfl⟩
    · rintro ⟨hnotW, hun⟩
      have hsubW : ω.erase none ⊆ W.image Option.some := by
        obtain ⟨η, hη, hηeq⟩ := mem_map_iff.mp hun
        have hηc : (ω.erase none ∪ W.image Option.some).card ≤ d + 1 := by
          rw [← hηeq, card_image_of_injective _ (Option.some_injective ι)]
          exact (isPure_ofFacets hFcard).card_le hη
        have hEq : W.image Option.some = ω.erase none ∪ W.image Option.some :=
          eq_of_subset_of_card_le subset_union_right
            (by rw [card_image_of_injective _ (Option.some_injective ι), hFcard j1]; omega)
        exact subset_union_left.trans hEq.symm.subset
      obtain ⟨z, hzW, hznot⟩ := not_subset.mp hnotW
      obtain ⟨x, hxW, rfl⟩ := mem_image.mp hzW
      refine ⟨insert_nonempty _ _, insert none ((W.erase x).image Option.some),
        mem_union_right _ (mem_image_of_mem _ (hW_bdry x hxW)),
        insert_subset_insert none fun u hu ↦ ?_⟩
      obtain ⟨a, haW, rfl⟩ := mem_image.mp (hsubW hu)
      exact mem_image_of_mem Option.some (mem_erase.mpr ⟨fun h ↦ hznot (h ▸ hu), haW⟩)
  · rw [mem_stellarSubdivision_iff_of_notMem hnone, mem_ofFacetFinset_iff, hK_eq,
      mem_ofFacetFinset_iff]
    constructor
    · rintro ⟨hωne, φ, hφ, hωφ⟩
      rcases mem_union.mp hφ with h1 | h2
      · obtain ⟨i, hile, rfl⟩ := mem_image.mp h1
        have hi_lt : i < j1 := Nat.lt_succ_of_le (mem_filter.mp hile).2
        refine ⟨⟨hωne, (F i).image Option.some,
          mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, le_of_lt hi_lt⟩), hωφ⟩, fun hWω ↦ ?_⟩
        have hsub : W ⊆ F i :=
          (image_subset_image_iff (Option.some_injective ι)).mp (hWω.trans hωφ)
        exact hi_lt.ne (hF.injective
          (eq_of_subset_of_card_le hsub (by rw [hFcard j1, hFcard i])).symm)
      · obtain ⟨ρ, hρ, rfl⟩ := mem_image.mp h2
        obtain ⟨x, hxW, rfl⟩ := mem_image.mp (hbdry_j ▸ hρ)
        have hωer : ω ⊆ (W.erase x).image Option.some := fun z hz ↦
          (mem_insert.mp (hωφ hz)).resolve_left (fun h ↦ hnone (h ▸ hz))
        refine ⟨⟨hωne, W.image Option.some,
          mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, le_rfl⟩),
          hωer.trans (image_subset_image (erase_subset x W))⟩, fun hWω ↦ ?_⟩
        have := hωer (hWω (mem_image_of_mem Option.some hxW)); simp at this
    · rintro ⟨⟨hωne, φ, hφ, hωφ⟩, hnotW⟩
      obtain ⟨i, hile, rfl⟩ := mem_image.mp hφ
      by_cases hij : i = j1
      · subst hij
        obtain ⟨z, hzW, hzω⟩ := not_subset.mp hnotW
        obtain ⟨x, hxW, rfl⟩ := mem_image.mp hzW
        refine ⟨hωne, insert none ((W.erase x).image Option.some),
          mem_union_right _ (mem_image_of_mem _ (hW_bdry x hxW)), fun u hu ↦ ?_⟩
        obtain ⟨a, haW, rfl⟩ := mem_image.mp (hωφ hu)
        exact mem_insert_of_mem (mem_image_of_mem Option.some
          (mem_erase.mpr ⟨fun h ↦ hzω (h ▸ hu), haW⟩))
      · have hilej : i ∈ idxLe j := mem_filter.mpr ⟨mem_univ _,
          Nat.le_of_lt_succ (lt_of_le_of_ne (a := i) (b := j1) (mem_filter.mp hile).2 hij)⟩
        exact ⟨hωne, (F i).image Option.some, mem_union_left _ (mem_image_of_mem _ hilej), hωφ⟩

private lemma danaraj_klee_step_spanning {d m : ℕ} {F : Fin m → Finset ι} (hd : 1 ≤ d)
    (hF : IsShellingOrder d F) (hclosed : (ofFacets F).IsClosedWeakPseudomanifold d)
    {k : ℕ} (hk1 : k + 1 < m)
    (hSphere : IsCombinatorialSphere
      (ofFacetFinset (boundaryConeFacets d F ⟨k, Nat.lt_of_succ_lt hk1⟩)) d)
    (hReq : restrictionSet F ⟨k + 1, hk1⟩ = F ⟨k + 1, hk1⟩) :
    k + 1 + 1 = m ∧ IsCombinatorialSphere (ofFacets F) d := by
  have hFcard := (isShellingOrder_iff.mp hF).1
  let j : Fin m := ⟨k, Nat.lt_of_succ_lt hk1⟩
  let j1 : Fin m := ⟨k + 1, hk1⟩
  let W := F j1
  let B := ofFacetFinset (boundaryConeFacets d F j)
  obtain ⟨hR_bdry, hbdry_succ⟩ := bdryRidges_succ_eq hd hF hclosed hk1
  have hW_bdry : ∀ x ∈ W, W.erase x ∈ bdryRidges d F j := fun x hx ↦ hR_bdry x (hReq.symm ▸ hx)
  have hWne : W.Nonempty := card_pos.mp (by rw [hFcard j1]; omega)
  have hnoneB : ({none} : Finset (Option ι)) ∈ B := by
    obtain ⟨x, hxW⟩ := hWne
    exact mem_ofFacetFinset_iff.mpr ⟨singleton_nonempty none,
      insert none ((W.erase x).image Option.some),
      mem_union_right _ (mem_image_of_mem _ (hW_bdry x hxW)),
      singleton_subset_iff.mpr (mem_insert_self none _)⟩
  have hlink_sph : IsCombinatorialSphere (link B {none}) (d - 1) := by
    simpa only [card_singleton] using hSphere.link_isCombinatorialSphere hnoneB (by simp [hd])
  have hsb_sph : IsCombinatorialSphere (simplexBoundary (W.image Option.some)) (d - 1) :=
    isCombinatorialSphere_simplexBoundary
      (by rw [card_image_of_injective _ (Option.some_injective ι), hFcard j1]; omega)
  have hsb_le : simplexBoundary (W.image Option.some) ≤ link B {none} := fun η hη ↦ by
    obtain ⟨hηne, hηW⟩ := mem_simplexBoundary.mp hη
    obtain ⟨z, hzW, hzη⟩ := exists_of_ssubset hηW
    obtain ⟨x, hxW, rfl⟩ := mem_image.mp hzW
    have hη_er : η ⊆ (W.erase x).image Option.some := fun w hw ↦ by
      obtain ⟨a, haW, rfl⟩ := mem_image.mp (hηW.subset hw)
      exact mem_image_of_mem Option.some (mem_erase.mpr ⟨fun h ↦ hzη (h ▸ hw), haW⟩)
    exact mem_link_nonempty.mpr ⟨hηne,
      disjoint_singleton_right.mpr fun h ↦ by have := hηW.subset h; simp at this,
      mem_ofFacetFinset_iff.mpr ⟨hηne.mono subset_union_left,
        insert none ((W.erase x).image Option.some),
        mem_union_right _ (mem_image_of_mem _ (hW_bdry x hxW)),
        by rw [union_singleton]; exact insert_subset_insert none hη_er⟩⟩
  have hlink_eq : simplexBoundary (W.image Option.some) = link B {none} :=
    eq_of_le_of_isCombinatorialSphere hsb_le hsb_sph hlink_sph
  have hbdry_j : bdryRidges d F j = W.image W.erase := by
    ext ρ; rw [mem_image]
    refine ⟨fun hρ ↦ ?_, fun ⟨x, hxW, hEq⟩ ↦ hEq ▸ hW_bdry x hxW⟩
    have hρc : ρ.card = d := (mem_bdryRidges_iff.mp hρ).1
    have hρ_in : ρ.image Option.some ∈ simplexBoundary (W.image Option.some) :=
      hlink_eq ▸ mem_link_nonempty.mpr ⟨(card_pos.mp (by omega : 0 < ρ.card)).image _,
        disjoint_singleton_right.mpr (by simp),
        mem_ofFacetFinset_iff.mpr ⟨(card_pos.mp (by omega : 0 < ρ.card)).image _ |>.mono
          subset_union_left, insert none (ρ.image Option.some),
          mem_union_right _ (mem_image_of_mem _ hρ), by rw [union_singleton]⟩⟩
    obtain ⟨x, hxW, hEq⟩ := exists_erase_eq_of_subset_card (hFcard j1)
      ((image_subset_image_iff (Option.some_injective ι)).mp
        (mem_simplexBoundary.mp hρ_in).2.subset) hρc
    exact ⟨x, hxW, hEq.symm⟩
  have hbdry_j1 : bdryRidges d F j1 = ∅ := by
    rw [hbdry_succ, hbdry_j]
    have hReq' : restrictionSet F j1 = W := hReq
    dsimp only [W, j1] at *
    simp [hReq']
  have hlast : k + 1 + 1 = m := by
    by_contra hne
    let j2 : Fin m := ⟨k + 2, by omega⟩
    obtain ⟨x, hxR2⟩ := hF.restrictionSet_nonempty (j := j2) (Nat.succ_pos (k + 1))
    obtain ⟨hx2, i₀, hi₀lt, hi₀sub⟩ := mem_restrictionSet_iff_erase_subset.mp hxR2
    let ρ := (F j2).erase x
    have hρc : ρ.card = d := by rw [card_erase_of_mem hx2, hFcard j2]; omega
    have hge1 : 1 ≤ ((idxLe j1).filter fun i ↦ ρ ⊆ F i).card := card_pos.mpr
      ⟨i₀, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Nat.le_of_lt_succ hi₀lt⟩, hi₀sub⟩⟩
    have hne1 : ((idxLe j1).filter fun i ↦ ρ ⊆ F i).card ≠ 1 := fun h1 ↦
      notMem_empty ρ (hbdry_j1 ▸ mem_bdryRidges_iff.mpr ⟨hρc, h1⟩)
    have hj2_not : j2 ∉ (idxLe j1).filter fun i ↦ ρ ⊆ F i := fun h ↦ by
      have : k + 2 ≤ k + 1 := (mem_filter.mp (mem_filter.mp h).1).2; omega
    have h3 := card_le_card (insert_subset (mem_filter.mpr ⟨mem_univ _, erase_subset x (F j2)⟩)
      (filter_subset_filter _ (subset_univ _)) :
      insert j2 ((idxLe j1).filter fun i ↦ ρ ⊆ F i) ⊆ Finset.univ.filter fun i ↦ ρ ⊆ F i)
    rw [card_insert_of_notMem hj2_not,
      card_filter_subset_of_closed hd hF hclosed hρc ⟨j2, erase_subset x (F j2)⟩] at h3
    omega
  refine ⟨hlast, ?_⟩
  have hB_eq := boundaryCone_eq_stellarSubdivision_of_spanning hF hk1 hlast hbdry_j
  have hWmem : W.image Option.some ∈ (ofFacets F).map Option.some :=
    mem_map_iff.mpr ⟨W, mem_ofFacets_iff.mpr ⟨hWne, j1, Subset.rfl⟩, rfl⟩
  have hnone_not : ({none} : Finset (Option ι)) ∉ (ofFacets F).map Option.some := fun h ↦ by
    obtain ⟨_, _, hEq⟩ := mem_map_iff.mp h
    obtain ⟨x, -, hx⟩ := mem_image.mp (hEq.symm ▸ mem_singleton_self none)
    exact Option.some_ne_none x hx
  have hmap_sph : IsCombinatorialSphere ((ofFacets F).map Option.some) d :=
    hSphere.of_stellarEquivalentUpToRelabeling
      (hB_eq ▸ stellarEquivalent_stellarSubdivision hWmem hnone_not).stellarEquivalentUpToRelabeling
  exact hmap_sph.of_map (Option.some_injective ι)

/-- **Danaraj–Klee's theorem (1974)** for a shelling order: if `F : Fin m → Finset ι` (`0 < m`) is
a shelling order of dimension `d` (`1 ≤ d`) whose generated complex `ofFacets F` is a closed weak
`d`-pseudomanifold, then `ofFacets F` is a combinatorial `d`-sphere. -/
theorem IsShellingOrder.isCombinatorialSphere_of_isClosedWeakPseudomanifold
    {d m : ℕ} {F : Fin m → Finset ι} (hd : 1 ≤ d) (hm : 0 < m)
    (hF : IsShellingOrder d F) (hclosed : (ofFacets F).IsClosedWeakPseudomanifold d) :
    IsCombinatorialSphere (ofFacets F) d := by
  have hFcard := (isShellingOrder_iff.mp hF).1
  have hind : ∀ (k : ℕ) (hk : k < m),
      (k + 1 = m ∧ IsCombinatorialSphere (ofFacets F) d) ∨
      ((bdryRidges d F ⟨k, hk⟩).Nonempty ∧
        IsCombinatorialSphere (ofFacetFinset (boundaryConeFacets d F ⟨k, hk⟩)) d) := by
    intro k; induction k with
    | zero =>
      intro hk
      refine Or.inr ⟨?_, ?_⟩
      · obtain ⟨x, hx⟩ := card_pos.mp (by rw [hFcard ⟨0, hk⟩]; omega : 0 < (F ⟨0, hk⟩).card)
        exact ⟨(F ⟨0, hk⟩).erase x, bdryRidges_zero hk hF ▸ mem_image_of_mem _ hx⟩
      · rw [ofFacetFinset_boundaryConeFacets_zero hk hF]
        exact isCombinatorialSphere_simplexBoundary
          (by rw [card_insert_of_notMem (by simp),
            card_image_of_injective _ (Option.some_injective ι), hFcard ⟨0, hk⟩])
    | succ k ih =>
      intro hk1
      rcases ih (Nat.lt_of_succ_lt hk1) with ⟨hkm, _⟩ | ⟨_, hSphere⟩
      · omega
      · rcases (F ⟨k + 1, hk1⟩ \ restrictionSet F ⟨k + 1, hk1⟩).eq_empty_or_nonempty with
          hemp | hSne
        · exact Or.inl (danaraj_klee_step_spanning hd hF hclosed hk1 hSphere
            (Subset.antisymm (restrictionSet_subset F ⟨k + 1, hk1⟩)
              (sdiff_eq_empty_iff_subset.mp hemp)))
        · exact Or.inr (danaraj_klee_step_proper hd hF hclosed hk1 hSphere hSne)
  rcases hind (m - 1) (by omega) with ⟨_, hSph⟩ | ⟨⟨ρ, hρ⟩, _⟩
  · exact hSph
  · exfalso
    obtain ⟨hρc, hc1⟩ := mem_bdryRidges_iff.mp hρ
    have hidx : idxLe (⟨m - 1, by omega⟩ : Fin m) = Finset.univ := by
      ext i; simp only [idxLe, mem_filter, mem_univ, true_and, iff_true, Fin.le_iff_val_le_val]
      have := i.isLt; omega
    rw [hidx] at hc1
    obtain ⟨i, hi⟩ := card_pos.mp (hc1 ▸ Nat.zero_lt_one)
    have h2 := card_filter_subset_of_closed hd hF hclosed hρc ⟨i, (mem_filter.mp hi).2⟩
    omega

/-- **Danaraj–Klee's theorem (1974)**: every nonvoid shellable closed weak `d`-pseudomanifold
(`1 ≤ d`) is a combinatorial `d`-sphere. -/
theorem IsShellable.isCombinatorialSphere_of_isClosedWeakPseudomanifold
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d) (hKne : K ≠ ⊥)
    (hshell : K.IsShellable d) (hclosed : K.IsClosedWeakPseudomanifold d) :
    IsCombinatorialSphere K d := by
  obtain ⟨m, F, hF, rfl⟩ := isShellable_iff.mp hshell
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact absurd (ofFacets_zero F) hKne
  · exact hF.isCombinatorialSphere_of_isClosedWeakPseudomanifold hd hm hclosed

end DanarajKlee

end PreAbstractSimplicialComplex

/-! ### 3. Topological sphere realizations and thin shellable posets -/

namespace AbstractSimplicialComplex

/-- The full geometric realization `K.Realization` of an abstract simplicial complex whose
underlying precomplex is a combinatorial `d`-sphere is homeomorphic to the unit Euclidean
`d`-sphere `S^d`. -/
theorem IsCombinatorialSphere.nonempty_homeomorph_sphere_realization {ι : Type*} [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere d) :
    Nonempty (K.Realization ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  obtain ⟨e⟩ := hK.nonempty_homeomorph_sphere (A := K) le_rfl
  let r : K.Realization ≃ₜ
      {x : K.Realization // x.val.support ∈ K.toPreAbstractSimplicialComplex} :=
    { toFun := fun x ↦ ⟨x, K.support_mem x⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtypeVal }
  exact ⟨r.trans e⟩

/-- Every shellable closed weak `d`-pseudomanifold (`1 ≤ d`) on a nonempty vertex type has
geometric realization homeomorphic to the unit Euclidean `d`-sphere `S^d`. -/
theorem IsShellable.nonempty_homeomorph_sphere_of_isClosedWeakPseudomanifold
    {ι : Type*} [Nonempty ι] {K : AbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d)
    (hshell : K.IsShellable d) (hclosed : K.IsClosedWeakPseudomanifold d) :
    Nonempty (K.Realization ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty ι›
  have hKne : K.toPreAbstractSimplicialComplex ≠ ⊥ := fun hbot ↦ by
    have hv : ({v₀} : Finset ι) ∈ K.toPreAbstractSimplicialComplex :=
      mem_toPreAbstractSimplicialComplex.mpr (K.singleton_mem v₀)
    rw [hbot] at hv; exact hv.elim
  exact IsCombinatorialSphere.nonempty_homeomorph_sphere_realization
    ((isShellable_def K d).mp hshell |>.isCombinatorialSphere_of_isClosedWeakPseudomanifold
      hd hKne ((isClosedWeakPseudomanifold_def K d).mp hclosed))

end AbstractSimplicialComplex

namespace Order

/-- In a thin `ℕ`-graded bounded poset of rank `d + 2` (`grade ℕ ⊤ = grade ℕ ⊥ + (d + 2)`), if the
open-interval order complex `orderComplex (Set.Ioo ⊥ ⊤)` is shellable of dimension `d`, then its
underlying precomplex is a combinatorial `d`-sphere (for every `d : ℕ`, including `d = 0`). -/
theorem IsThinPoset.isCombinatorialSphere_orderComplex_Ioo {P : Type*}
    [PartialOrder P] [GradeOrder ℕ P] [BoundedOrder P] [DecidableEq P]
    (hThin : Order.IsThinPoset P) {d : ℕ}
    (hRank : grade ℕ (⊤ : P) = grade ℕ (⊥ : P) + (d + 2))
    (hShell : (TauCeti.AbstractSimplicialComplex.orderComplex (Set.Ioo (⊥ : P) ⊤)).IsShellable d) :
    (TauCeti.AbstractSimplicialComplex.orderComplex (Set.Ioo (⊥ : P) ⊤)
      ).toPreAbstractSimplicialComplex.IsCombinatorialSphere d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨y₁, y₂, hne, hoo⟩ :=
      (Order.isThinPoset_iff_exists_Ioo_eq_pair.mp hThin) (⊥ : P) ⊤ bot_le hRank
    let u₁ : Set.Ioo (⊥ : P) ⊤ := ⟨y₁, by rw [hoo]; exact Set.mem_insert y₁ {y₂}⟩
    let u₂ : Set.Ioo (⊥ : P) ⊤ := ⟨y₂, by rw [hoo]; exact Set.mem_insert_of_mem y₁ rfl⟩
    have hu_ne : u₁ ≠ u₂ := fun h ↦ hne (congrArg Subtype.val h)
    have hgr_eq : ∀ u : Set.Ioo (⊥ : P) ⊤, grade ℕ u.val = grade ℕ (⊥ : P) + 1 := fun u ↦ by
      have := grade_strictMono (𝕆 := ℕ) u.property.1
      have := grade_strictMono (𝕆 := ℕ) u.property.2; omega
    have hcomp_eq : ∀ u v : Set.Ioo (⊥ : P) ⊤, u ≤ v → u = v := fun u v huv ↦
      huv.eq_of_not_lt fun hlt ↦ by
        have := grade_strictMono (𝕆 := ℕ) (Subtype.coe_lt_coe.mpr hlt)
        have := hgr_eq u; have := hgr_eq v; omega
    have hEq : (TauCeti.AbstractSimplicialComplex.orderComplex (Set.Ioo (⊥ : P) ⊤)
        ).toPreAbstractSimplicialComplex =
        PreAbstractSimplicialComplex.simplexBoundary ({u₁, u₂} : Finset (Set.Ioo (⊥ : P) ⊤)) := by
      refine SetLike.ext fun σ ↦ ?_
      rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff',
        PreAbstractSimplicialComplex.mem_simplexBoundary, Finset.ssubset_iff_subset_ne]
      have hsub_all : ∀ s : Finset (Set.Ioo (⊥ : P) ⊤), s ⊆ {u₁, u₂} := fun s x _ ↦ by
        rcases (hoo ▸ x.property : x.val ∈ ({y₁, y₂} : Set P)) with h1 | h2
        · exact mem_insert.mpr (Or.inl (Subtype.ext h1))
        · exact mem_insert_of_mem (mem_singleton.mpr (Subtype.ext h2))
      refine and_congr_right fun hσne ↦ ⟨fun hch ↦ ⟨hsub_all σ, fun hpair ↦ ?_⟩,
        fun ⟨_, hne_pair⟩ a ha b hb ↦ ?_⟩
      · have h1 := hpair ▸ mem_insert_self u₁ {u₂}
        have h2 := hpair ▸ mem_insert_of_mem (mem_singleton_self u₂)
        exact hu_ne ((hch u₁ h1 u₂ h2).elim (hcomp_eq u₁ u₂) (fun h ↦ (hcomp_eq u₂ u₁ h).symm))
      · have hcard : σ.card ≤ 1 := by
          have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_all σ, hne_pair⟩)
          rw [card_pair hu_ne] at this; omega
        obtain ⟨w, hw⟩ := card_eq_one.mp (le_antisymm hcard (card_pos.mpr hσne))
        rw [hw, mem_singleton] at ha hb; rw [ha, hb]; exact Or.inl le_rfl
    rw [hEq]
    exact PreAbstractSimplicialComplex.isCombinatorialSphere_simplexBoundary (card_pair hu_ne)
  · have hclosed := hThin.isClosedWeakPseudomanifold_orderComplex_Ioo (⊥ : P) ⊤
    have hdim : grade ℕ (⊤ : P) - grade ℕ (⊥ : P) - 2 = d := by omega
    rw [hdim] at hclosed
    obtain ⟨y, hboty, hytop⟩ := exists_covBy_le_of_lt_of_gradeOrder
      ((bot_le : (⊥ : P) ≤ ⊤).lt_of_ne fun h ↦ by rw [h] at hRank; omega)
    have hgy := (covBy_iff_lt_covBy_grade (𝕆 := ℕ) |>.mp hboty).2
    have hgy_eq : grade ℕ y = grade ℕ (⊥ : P) + 1 := by
      rw [Nat.covBy_iff_add_one_eq] at hgy; omega
    have hyIoo : y ∈ Set.Ioo (⊥ : P) ⊤ :=
      ⟨hboty.lt, hytop.lt_of_ne fun h ↦ by rw [h] at hgy_eq; omega⟩
    have hKne : (TauCeti.AbstractSimplicialComplex.orderComplex (Set.Ioo (⊥ : P) ⊤)
        ).toPreAbstractSimplicialComplex ≠ ⊥ := fun hbot ↦ by
      have hv : ({⟨y, hyIoo⟩} : Finset (Set.Ioo (⊥ : P) ⊤)) ∈
          (TauCeti.AbstractSimplicialComplex.orderComplex (Set.Ioo (⊥ : P) ⊤)
            ).toPreAbstractSimplicialComplex :=
        AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mpr
          ((TauCeti.AbstractSimplicialComplex.orderComplex (Set.Ioo (⊥ : P) ⊤)).singleton_mem
            ⟨y, hyIoo⟩)
      rw [hbot] at hv; exact hv.elim
    exact ((AbstractSimplicialComplex.isShellable_def _ d).mp hShell
      ).isCombinatorialSphere_of_isClosedWeakPseudomanifold hd hKne
        ((AbstractSimplicialComplex.isClosedWeakPseudomanifold_def _ d).mp hclosed)

/-- **Björner–Danaraj–Klee topological sphere theorem for thin shellable posets**: if `P` is a thin
`ℕ`-graded bounded poset of rank `d + 2` (`grade ℕ ⊤ = grade ℕ ⊥ + (d + 2)`) whose open-interval
order complex `orderComplex (Set.Ioo ⊥ ⊤)` is shellable of dimension `d` (for any `d : ℕ`,
including `d = 0`), then its geometric realization is homeomorphic to the unit Euclidean `d`-sphere
`S^d`. -/
theorem IsThinPoset.nonempty_homeomorph_sphere_orderComplex_Ioo {P : Type*}
    [PartialOrder P] [GradeOrder ℕ P] [BoundedOrder P]
    (hThin : Order.IsThinPoset P) {d : ℕ}
    (hRank : grade ℕ (⊤ : P) = grade ℕ (⊥ : P) + (d + 2))
    (hShell : (TauCeti.AbstractSimplicialComplex.orderComplex (Set.Ioo (⊥ : P) ⊤)).IsShellable d) :
    Nonempty ((TauCeti.AbstractSimplicialComplex.orderComplex (Set.Ioo (⊥ : P) ⊤)).Realization ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  classical
  exact AbstractSimplicialComplex.IsCombinatorialSphere.nonempty_homeomorph_sphere_realization
    (hThin.isCombinatorialSphere_orderComplex_Ioo hRank hShell)

end Order

/-! ### 4. Concrete `[Nontrivial]` positive and sharpness witnesses -/

namespace PreAbstractSimplicialComplex

/-- Positive witness on `Fin 3`: the triangle boundary `simplexBoundary Finset.univ` is shellable
of dimension `1` and a closed weak `1`-pseudomanifold, hence a combinatorial `1`-sphere by
Danaraj–Klee's theorem. -/
theorem isCombinatorialSphere_simplexBoundary_fin_three_of_shellable :
    (simplexBoundary (Finset.univ : Finset (Fin 3))).IsShellable 1 ∧
      (simplexBoundary (Finset.univ : Finset (Fin 3))).IsClosedWeakPseudomanifold 1 ∧
      IsCombinatorialSphere (simplexBoundary (Finset.univ : Finset (Fin 3))) 1 := by
  have hsh : (simplexBoundary (Finset.univ : Finset (Fin 3))).IsShellable 1 :=
    isShellable_simplexBoundary (by decide)
  have hcl : (simplexBoundary (Finset.univ : Finset (Fin 3))).IsClosedWeakPseudomanifold 1 :=
    isClosedWeakPseudomanifold_simplexBoundary (by decide)
  have hne : simplexBoundary (Finset.univ : Finset (Fin 3)) ≠ ⊥ := fun hbot ↦ by
    have h0 : ({(0 : Fin 3)} : Finset (Fin 3)) ∈ simplexBoundary (Finset.univ : Finset (Fin 3)) :=
      singleton_mem_simplexBoundary.mpr (by decide)
    rw [hbot] at h0; exact h0.elim
  exact ⟨hsh, hcl, hsh.isCombinatorialSphere_of_isClosedWeakPseudomanifold le_rfl hne hcl⟩

/-- Sharpness witness on `Fin 3`: the filled triangle `simplex Finset.univ` is nonvoid and
shellable of dimension `2`, yet fails closedness and is not a combinatorial `2`-sphere. -/
theorem simplex_fin_three_isShellable_not_isCombinatorialSphere :
    (simplex (Finset.univ : Finset (Fin 3))).IsShellable 2 ∧
      simplex (Finset.univ : Finset (Fin 3)) ≠ ⊥ ∧
      ¬ (simplex (Finset.univ : Finset (Fin 3))).IsClosedWeakPseudomanifold 2 ∧
      ¬ IsCombinatorialSphere (simplex (Finset.univ : Finset (Fin 3))) 2 := by
  have hsh : (simplex (Finset.univ : Finset (Fin 3))).IsShellable 2 :=
    isShellable_simplex (by decide)
  have hne : simplex (Finset.univ : Finset (Fin 3)) ≠ ⊥ := fun hbot ↦ by
    have h0 : ({(0 : Fin 3)} : Finset (Fin 3)) ∈ simplex (Finset.univ : Finset (Fin 3)) :=
      mem_simplex.mpr ⟨singleton_nonempty 0, subset_univ _⟩
    rw [hbot] at h0; exact h0.elim
  have hnot_cl : ¬ (simplex (Finset.univ : Finset (Fin 3))).IsClosedWeakPseudomanifold 2 := by
    intro hcl
    have hbot := (isClosedWeakPseudomanifold_iff.mp hcl).2
    rw [pseudomanifoldBoundary_simplex (by omega) (by decide)] at hbot
    have h0 : ({(0 : Fin 3)} : Finset (Fin 3)) ∈ simplexBoundary (Finset.univ : Finset (Fin 3)) :=
      singleton_mem_simplexBoundary.mpr (by decide)
    rw [hbot] at h0; exact h0.elim
  exact ⟨hsh, hne, hnot_cl, fun hsph ↦ hnot_cl hsph.isClosedWeakPseudomanifold⟩

end PreAbstractSimplicialComplex

namespace Order

/-- Positive topological witness on the Boolean lattice `Finset (Fin 3)`: the geometric realization
of `orderComplex (Set.Ioo (⊥ : Finset (Fin 3)) ⊤)` (the hexagon) is homeomorphic to the unit
circle `S^1`. -/
theorem nonempty_homeomorph_sphere_orderComplex_Ioo_finset_fin_three :
    Nonempty ((TauCeti.AbstractSimplicialComplex.orderComplex
      (Set.Ioo (⊥ : Finset (Fin 3)) ⊤)).Realization ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  (isThinPoset_finset (Fin 3)).nonempty_homeomorph_sphere_orderComplex_Ioo (d := 1)
    (by decide) isShellable_orderComplex_Ioo_finset_fin_three

end Order
