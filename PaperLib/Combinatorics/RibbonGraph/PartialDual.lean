module

public import PaperLib.Combinatorics.RibbonGraph.EdgeDeletion
public import TauCeti.GroupTheory.GroupAction.Orbit.Finset

/-!
# Surface Genus of Arbitrary Ribbon Graphs and Partial Duality

This module develops Chmutov's partial duality on uncolored finite ribbon graphs
(`PaperLib.RibbonGraph`), the total surface genus of arbitrary (possibly disconnected) ribbon
graphs, and a computable orbit-counting bridge via `Finset.orbitFinset`.

## Main declarations

* `Equiv.Perm.orbitCount_eq_card_filter_orbitFinset`,
  `PaperLib.RibbonGraph.componentCount_eq_card_filter_orbitFinset`,
  `PaperLib.RibbonGraph.isConnected_iff_orbitFinset`:
  computable characterizations of permutation cycle counts and ribbon-graph component counts via
  `Finset.orbitFinset`.
* `PaperLib.RibbonGraph.surfaceGenus`, `PaperLib.RibbonGraph.two_mul_surfaceGenus_add_eulerChar`,
  `PaperLib.RibbonGraph.surfaceGenus_eq_sum_componentRibbonGraph`,
  `PaperLib.RibbonGraph.surfaceGenus_eq_genus_of_isConnected`,
  `PaperLib.RibbonGraph.Iso.componentCount_eq`, `PaperLib.RibbonGraph.Iso.surfaceGenus_eq`:
  the surface genus of an arbitrary finite ribbon graph, its additivity over connected components,
  and invariance under ribbon-graph isomorphism and Poincaré duality.
* `PaperLib.RibbonGraph.edgeSubsetInv`, `PaperLib.RibbonGraph.partialDual`,
  `PaperLib.RibbonGraph.partialDual_empty`, `PaperLib.RibbonGraph.partialDual_partialDual`,
  `PaperLib.RibbonGraph.partialDual_self`, `PaperLib.RibbonGraph.partialDual_insert_of_not_mem`,
  `PaperLib.RibbonGraph.componentCount_partialDual`,
  `PaperLib.RibbonGraph.isConnected_partialDual_iff`,
  `PaperLib.RibbonGraph.surfaceGenus_partialDual_univ`, `PaperLib.RibbonGraph.Iso.partialDual`:
  Chmutov's partial dual `M.partialDual A` relative to an edge subset `A : Finset M.Edge`, its
  symmetric-difference composition law, single-edge step decomposition, component preservation,
  total-dual genus identity, and isomorphism functoriality.

## References

* Sergei Chmutov, *Partial-dual genus polynomial as a weight system*, arXiv:2307.15211 (2023)
  (source licensed under CC0 1.0).
-/

public section

open Equiv Equiv.Perm Finset TauCeti

universe u

/-! ### 1. Computable orbit-counting bridge -/

namespace Equiv.Perm

private theorem card_quotient_eq_card_filter_orbitFinset {G α : Type*} [Group G] [MulAction G α]
    [Fintype α] [LinearOrder α] [DecidableEq α] (S : Finset G) :
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure (S : Set G)) α) =
      (Finset.univ.filter fun x : α ↦ ∀ y ∈ Finset.orbitFinset S x, x ≤ y).card := by
  let H := Subgroup.closure (S : Set G)
  let Q := MulAction.orbitRel.Quotient H α
  let P (x : α) : Prop := ∀ y ∈ Finset.orbitFinset S x, x ≤ y
  let _ : DecidablePred P := fun _ ↦ inferInstance
  have hrel (x y : α) : y ∈ Finset.orbitFinset S x ↔ (Quotient.mk'' y : Q) = Quotient.mk'' x := by
    rw [Finset.mem_orbitFinset, MulAction.mem_orbit_iff]
    exact (@Quotient.eq'' α (MulAction.orbitRel H α) y x).symm
  have horb_eq {x y : α} (hxy : (Quotient.mk'' y : Q) = Quotient.mk'' x) :
      Finset.orbitFinset S y = Finset.orbitFinset S x := by
    ext z
    rw [hrel, hrel, hxy]
  have hf_inj : Function.Injective (fun x : {x : α // P x} ↦ (Quotient.mk'' x.val : Q)) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hyx : y ∈ Finset.orbitFinset S x := (hrel x y).mpr hxy.symm
    have hxy' : x ∈ Finset.orbitFinset S y := (hrel y x).mpr hxy
    exact Subtype.ext (le_antisymm (hx y hyx) (hy x hxy'))
  have hf_surj : Function.Surjective (fun x : {x : α // P x} ↦ (Quotient.mk'' x.val : Q)) := by
    intro q
    induction q using Quotient.inductionOn with | _ x =>
    have hne : (Finset.orbitFinset S x).Nonempty := ⟨x, Finset.mem_orbitFinset_self S x⟩
    let m := (Finset.orbitFinset S x).min' hne
    have hm_mem : m ∈ Finset.orbitFinset S x := Finset.min'_mem (Finset.orbitFinset S x) hne
    have hmq : (Quotient.mk'' m : Q) = Quotient.mk'' x := (hrel x m).mp hm_mem
    have hmP : P m := fun y hy ↦ by
      rw [horb_eq hmq] at hy
      exact Finset.min'_le (Finset.orbitFinset S x) y hy
    exact ⟨⟨m, hmP⟩, hmq⟩
  let _ : Fintype Q := Fintype.ofFinite Q
  have hcard := Fintype.card_congr (Equiv.ofBijective _ ⟨hf_inj, hf_surj⟩)
  rw [Fintype.card_subtype, ← Nat.card_eq_fintype_card] at hcard
  exact hcard.symm

/-- Computable formula for `TauCeti.orbitCount σ` on a linearly ordered finite type via
`Finset.orbitFinset`. -/
theorem orbitCount_eq_card_filter_orbitFinset {α : Type*} [Fintype α] [LinearOrder α]
    [DecidableEq α] (σ : Perm α) :
    orbitCount σ =
      (Finset.univ.filter fun x : α ↦ ∀ y ∈ Finset.orbitFinset ({σ} : Finset (Perm α)) x,
        x ≤ y).card := by
  let S : Finset (Perm α) := {σ}
  have hq : Quotient (SameCycle.setoid σ) ≃
      MulAction.orbitRel.Quotient (Subgroup.closure (S : Set (Perm α))) α :=
    Quotient.congr (Equiv.refl α) fun x y ↦ by
      have h1 : (SameCycle.setoid σ).r x y ↔ σ.SameCycle x y := Iff.rfl
      have hS : (S : Set (Perm α)) = {σ} := Finset.coe_singleton σ
      change (SameCycle.setoid σ).r x y ↔
        (MulAction.orbitRel (Subgroup.closure (S : Set (Perm α))) α).r x y
      rw [h1, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      refine ⟨fun ⟨k, hk⟩ ↦
        ⟨⟨σ ^ (-k), Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp [S])) (-k)⟩,
          by simpa [Subgroup.smul_def] using congrArg (σ ^ (-k)) hk.symm⟩,
        fun ⟨⟨g, hg⟩, hxy⟩ ↦ ?_⟩
      rw [hS, Subgroup.mem_closure_singleton] at hg
      obtain ⟨k, rfl⟩ := hg
      exact ⟨-k, by simpa [Subgroup.smul_def] using congrArg (σ ^ (-k)) hxy.symm⟩
  rw [orbitCount_def, Nat.card_congr hq]
  exact card_quotient_eq_card_filter_orbitFinset S

end Equiv.Perm

namespace PaperLib.RibbonGraph

/-- Computable formula for the connected-component count of a ribbon graph whose dart type is
linearly ordered. -/
theorem componentCount_eq_card_filter_orbitFinset
    (M : RibbonGraph.{u}) [LinearOrder M.D] :
    M.componentCount =
      (Finset.univ.filter fun d : M.D ↦
        ∀ y ∈ Finset.orbitFinset ({M.rot, M.edgeRev} : Finset (Perm M.D)) d, d ≤ y).card := by
  let S : Finset (Perm M.D) := {M.rot, M.edgeRev}
  have hq : M.ConnectedComponent ≃
      MulAction.orbitRel.Quotient (Subgroup.closure (S : Set (Perm M.D))) M.D :=
    Quotient.congr (Equiv.refl M.D) fun x y ↦ by
      have h1 : (MulAction.orbitRel M.monodromyGroup M.D).r x y ↔
          M.componentOf x = M.componentOf y :=
        (@Quotient.eq'' M.D (MulAction.orbitRel M.monodromyGroup M.D) x y).symm
      have hS : (S : Set (Perm M.D)) = {M.rot, M.edgeRev} := by simp [S]
      change (MulAction.orbitRel M.monodromyGroup M.D).r x y ↔
        (MulAction.orbitRel (Subgroup.closure (S : Set (Perm M.D))) M.D).r x y
      rw [h1, MulAction.orbitRel_apply, M.componentOf_eq_componentOf_iff]
      change x ∈ MulAction.orbit M.monodromyGroup y ↔
        x ∈ MulAction.orbit (Subgroup.closure (S : Set (Perm M.D))) y
      rw [M.monodromyGroup_def, hS]
  rw [M.componentCount_def, ← Nat.card_eq_fintype_card, Nat.card_congr hq]
  exact Equiv.Perm.card_quotient_eq_card_filter_orbitFinset S

/-- Decidable characterization of connectedness for a finite ribbon graph via
`Finset.orbitFinset`. -/
theorem isConnected_iff_orbitFinset (M : RibbonGraph.{u}) :
    M.IsConnected ↔ Nonempty M.D ∧
      ∀ d : M.D, Finset.orbitFinset ({M.rot, M.edgeRev} : Finset (Perm M.D)) d = Finset.univ := by
  let S : Finset (Perm M.D) := {M.rot, M.edgeRev}
  have hS : (S : Set (Perm M.D)) = {M.rot, M.edgeRev} := by simp [S]
  rw [M.isConnected_iff, M.monodromyGroup_def, ← hS]
  exact and_congr Iff.rfl
    (Finset.isPretransitive_closure_iff_forall_orbitFinset_eq_univ S)

/-! ### 2. Surface genus of arbitrary (connected or disconnected) ribbon graphs -/

private theorem monodromy_invariant {α : Type*} (rot edgeRev : Perm α) {P : α → Prop}
    (hrot : ∀ d, P (rot d) ↔ P d) (hedge : ∀ d, P (edgeRev d) ↔ P d)
    {g : Perm α} (hg : g ∈ Subgroup.closure ({rot, edgeRev} : Set (Perm α))) (x : α) :
    P (g x) ↔ P x := by
  have hall : ∀ τ ∈ Subgroup.closure ({rot, edgeRev} : Set (Perm α)), ∀ y, P (τ y) ↔ P y :=
    fun τ hτ ↦ Subgroup.closure_induction
      (fun ρ hρ y ↦ by
        rcases hρ with rfl | rfl
        · exact hrot y
        · exact hedge y)
      (fun _ ↦ Iff.rfl)
      (fun ρ₁ ρ₂ _ _ ih₁ ih₂ y ↦ (ih₁ (ρ₂ y)).trans (ih₂ y))
      (fun ρ _ ih y ↦ by simpa using (ih (ρ⁻¹ y)).symm)
      hτ
  exact hall g hg x

section SurfaceGenus

/-- The total surface genus of an arbitrary (possibly disconnected) finite ribbon graph `M`,
defined by `g(M) = (2 * c(M) - χ(M)) / 2`, where `c(M)` is the number of connected components.
When `M` is connected (`c(M) = 1`), this agrees with `M.genus`. -/
@[expose] noncomputable def surfaceGenus (M : RibbonGraph.{u}) : ℕ :=
  ((2 * (M.componentCount : ℤ) - M.eulerChar) / 2).toNat

/-- Defining equation for `RibbonGraph.surfaceGenus`. -/
theorem surfaceGenus_def (M : RibbonGraph.{u}) :
    M.surfaceGenus = ((2 * (M.componentCount : ℤ) - M.eulerChar) / 2).toNat := (rfl)

/-- For any finite ribbon graph `M`,
`2 * M.surfaceGenus + M.eulerChar = 2 * M.componentCount`. -/
theorem two_mul_surfaceGenus_add_eulerChar (M : RibbonGraph.{u}) :
    2 * (M.surfaceGenus : ℤ) + M.eulerChar = 2 * (M.componentCount : ℤ) := by
  have hsum : 2 * (M.componentCount : ℤ) - M.eulerChar =
      2 * ((∑ c : M.ConnectedComponent, (M.componentRibbonGraph c).genus : ℕ) : ℤ) := by
    rw [M.componentCount_def, M.eulerChar_eq_sum_componentRibbonGraph]
    have hcard : ((Fintype.card M.ConnectedComponent : ℕ) : ℤ) =
        ∑ _c : M.ConnectedComponent, (1 : ℤ) := by
      simp
    rw [hcard, Finset.mul_sum, ← Finset.sum_sub_distrib, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc := (M.isConnected_componentRibbonGraph c).two_sub_two_mul_genus
    omega
  rw [M.surfaceGenus_def, hsum, Int.mul_ediv_cancel_left _ (by omega),
    Int.toNat_of_nonneg (by omega)]
  omega

/-- The surface genus of a ribbon graph equals the sum of the genera of its connected
components. -/
theorem surfaceGenus_eq_sum_componentRibbonGraph (M : RibbonGraph.{u}) :
    M.surfaceGenus = ∑ c : M.ConnectedComponent, (M.componentRibbonGraph c).genus := by
  have h := M.two_mul_surfaceGenus_add_eulerChar
  have hsum : 2 * (M.componentCount : ℤ) - M.eulerChar =
      2 * ((∑ c : M.ConnectedComponent, (M.componentRibbonGraph c).genus : ℕ) : ℤ) := by
    rw [M.componentCount_def, M.eulerChar_eq_sum_componentRibbonGraph]
    have hcard : ((Fintype.card M.ConnectedComponent : ℕ) : ℤ) =
        ∑ _c : M.ConnectedComponent, (1 : ℤ) := by
      simp
    rw [hcard, Finset.mul_sum, ← Finset.sum_sub_distrib, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc := (M.isConnected_componentRibbonGraph c).two_sub_two_mul_genus
    omega
  omega

/-- On any connected ribbon graph, `surfaceGenus` agrees with `genus`. -/
@[simp]
theorem surfaceGenus_eq_genus_of_isConnected {M : RibbonGraph.{u}} (hM : M.IsConnected) :
    M.surfaceGenus = M.genus := by
  have h1 := M.two_mul_surfaceGenus_add_eulerChar
  have h2 := hM.two_sub_two_mul_genus
  have hc := M.isConnected_iff_componentCount_eq_one.mp hM
  rw [hc] at h1
  omega

/-- Computable formula for `2 * M.surfaceGenus` on a linearly ordered dart type. -/
theorem two_mul_surfaceGenus_eq_sub_of_linearOrder (M : RibbonGraph.{u}) [LinearOrder M.D] :
    2 * (M.surfaceGenus : ℤ) =
      2 * ((Finset.univ.filter fun d : M.D ↦
        ∀ y ∈ Finset.orbitFinset ({M.rot, M.edgeRev} : Finset (Perm M.D)) d,
          d ≤ y).card : ℤ) -
      M.eulerChar := by
  rw [← M.componentCount_eq_card_filter_orbitFinset]
  have h := M.two_mul_surfaceGenus_add_eulerChar
  omega

/-- Isomorphic ribbon graphs have equal connected-component counts. -/
theorem Iso.componentCount_eq {M N : RibbonGraph.{u}} (e : M.Iso N) :
    M.componentCount = N.componentCount := by
  have hcomp (u v : M.D) :
      M.componentOf u = M.componentOf v ↔ N.componentOf (e.dart u) = N.componentOf (e.dart v) := by
    refine ⟨fun huv ↦ ?_, fun huv ↦ ?_⟩
    · obtain ⟨g, hg⟩ := M.componentOf_eq_componentOf_iff.mp huv
      have hg' : (g : Perm M.D) v = u := hg
      have hgmem : (g : Perm M.D) ∈ Subgroup.closure ({M.rot, M.edgeRev} : Set (Perm M.D)) := by
        rw [← M.monodromyGroup_def]
        exact g.property
      have hact := monodromy_invariant M.rot M.edgeRev
        (P := fun w ↦ N.componentOf (e.dart w) = N.componentOf (e.dart v))
        (fun w ↦ by rw [e.map_rot w, N.componentOf_rot])
        (fun w ↦ by rw [e.map_edgeRev w, N.componentOf_edgeRev])
        hgmem v
      rw [hg'] at hact
      exact hact.mpr rfl
    · obtain ⟨g, hg⟩ := N.componentOf_eq_componentOf_iff.mp huv
      have hg' : (g : Perm N.D) (e.dart v) = e.dart u := hg
      have hgmem : (g : Perm N.D) ∈ Subgroup.closure ({N.rot, N.edgeRev} : Set (Perm N.D)) := by
        rw [← N.monodromyGroup_def]
        exact g.property
      have hact := monodromy_invariant N.rot N.edgeRev
        (P := fun w ↦ M.componentOf (e.dart.symm w) = M.componentOf v)
        (fun w ↦ by
          have hr : e.dart.symm (N.rot w) = M.rot (e.dart.symm w) :=
            e.dart.symm_apply_eq.mpr
              (by simpa [e.dart.apply_symm_apply] using (e.map_rot (e.dart.symm w)).symm)
          rw [hr, M.componentOf_rot])
        (fun w ↦ by
          have he : e.dart.symm (N.edgeRev w) = M.edgeRev (e.dart.symm w) :=
            e.dart.symm_apply_eq.mpr
              (by simpa [e.dart.apply_symm_apply] using (e.map_edgeRev (e.dart.symm w)).symm)
          rw [he, M.componentOf_edgeRev])
        hgmem (e.dart v)
      rw [hg', e.dart.symm_apply_apply, e.dart.symm_apply_apply] at hact
      exact hact.mpr rfl
  rw [M.componentCount_def, N.componentCount_def]
  refine Fintype.card_congr (Quotient.congr e.dart fun u v ↦
    (@Quotient.eq'' M.D (MulAction.orbitRel M.monodromyGroup M.D) u v).symm.trans
      ((hcomp u v).trans
      (@Quotient.eq'' N.D (MulAction.orbitRel N.monodromyGroup N.D) (e.dart u) (e.dart v))))

/-- Isomorphic ribbon graphs have equal surface genera. -/
theorem Iso.surfaceGenus_eq {M N : RibbonGraph.{u}} (e : M.Iso N) :
    M.surfaceGenus = N.surfaceGenus := by
  have h1 := M.two_mul_surfaceGenus_add_eulerChar
  have h2 := N.two_mul_surfaceGenus_add_eulerChar
  rw [e.componentCount_eq, e.eulerChar_eq] at h1
  omega

/-- Poincaré duality preserves the connected-component count of any finite ribbon graph. -/
@[simp]
theorem componentCount_dual (M : RibbonGraph.{u}) : M.dual.componentCount = M.componentCount := by
  have hcomp (u v : M.D) :
      M.dual.componentOf u = M.dual.componentOf v ↔ M.componentOf u = M.componentOf v := by
    refine ⟨fun huv ↦ ?_, fun huv ↦ ?_⟩
    · obtain ⟨⟨g, hg⟩, hgu⟩ := M.dual.componentOf_eq_componentOf_iff.mp huv
      have hg' : g ∈ M.monodromyGroup := M.monodromyGroup_dual ▸ hg
      exact M.componentOf_eq_componentOf_iff.mpr ⟨⟨g, hg'⟩, hgu⟩
    · obtain ⟨⟨g, hg⟩, hgu⟩ := M.componentOf_eq_componentOf_iff.mp huv
      have hg' : g ∈ M.dual.monodromyGroup := M.monodromyGroup_dual.symm ▸ hg
      exact M.dual.componentOf_eq_componentOf_iff.mpr ⟨⟨g, hg'⟩, hgu⟩
  rw [M.dual.componentCount_def, M.componentCount_def]
  exact Fintype.card_congr (Quotient.congr (Equiv.refl M.D) fun u v ↦
    (@Quotient.eq'' M.dual.D
      (MulAction.orbitRel M.dual.monodromyGroup M.dual.D) u v).symm.trans
      ((hcomp u v).trans
      (@Quotient.eq'' M.D (MulAction.orbitRel M.monodromyGroup M.D) u v)))

/-- Poincaré duality preserves the surface genus of arbitrary (even disconnected) ribbon graphs. -/
@[simp]
theorem surfaceGenus_dual (M : RibbonGraph.{u}) : M.dual.surfaceGenus = M.surfaceGenus := by
  have h1 := M.dual.two_mul_surfaceGenus_add_eulerChar
  have h2 := M.two_mul_surfaceGenus_add_eulerChar
  rw [M.componentCount_dual, M.eulerChar_dual] at h1
  omega

end SurfaceGenus

/-! ### 3. Partial duality relative to an edge subset -/

section PartialDual

/-- The dart-reversal involution supported on an edge subset `A : Finset M.Edge`. -/
@[expose] def edgeSubsetInv (M : RibbonGraph.{u}) (A : Finset M.Edge) : Perm M.D where
  toFun d := if M.edgeOf d ∈ A then M.edgeRev d else d
  invFun d := if M.edgeOf d ∈ A then M.edgeRev d else d
  left_inv d := by
    dsimp only
    split_ifs with h1 h2
    · exact M.edgeRev_apply_apply d
    · exact False.elim (h2 ((M.edgeOf_edgeRev d).symm ▸ h1))
    · rfl
  right_inv d := by
    dsimp only
    split_ifs with h1 h2
    · exact M.edgeRev_apply_apply d
    · exact False.elim (h2 ((M.edgeOf_edgeRev d).symm ▸ h1))
    · rfl

/-- Evaluation of `edgeSubsetInv M A` on a dart `d`. -/
@[simp, grind =]
theorem edgeSubsetInv_apply (M : RibbonGraph.{u}) (A : Finset M.Edge) (d : M.D) :
    M.edgeSubsetInv A d = if M.edgeOf d ∈ A then M.edgeRev d else d := (rfl)

/-- `edgeSubsetInv` is an involution: its square is `1`. -/
@[simp]
theorem edgeSubsetInv_mul_self (M : RibbonGraph.{u}) (A : Finset M.Edge) :
    M.edgeSubsetInv A * M.edgeSubsetInv A = 1 :=
  Equiv.ext fun d ↦ by
    change M.edgeSubsetInv A (M.edgeSubsetInv A d) = d
    rw [edgeSubsetInv_apply, edgeSubsetInv_apply]
    split_ifs with h1 h2
    · exact M.edgeRev_apply_apply d
    · exact False.elim (h2 ((M.edgeOf_edgeRev d).symm ▸ h1))
    · rfl

/-- The inverse of `edgeSubsetInv M A` is itself. -/
@[simp]
theorem edgeSubsetInv_inv (M : RibbonGraph.{u}) (A : Finset M.Edge) :
    (M.edgeSubsetInv A)⁻¹ = M.edgeSubsetInv A :=
  inv_eq_iff_mul_eq_one.mpr (M.edgeSubsetInv_mul_self A)

/-- `edgeSubsetInv` on the empty edge set is the identity permutation. -/
@[simp]
theorem edgeSubsetInv_empty (M : RibbonGraph.{u}) : M.edgeSubsetInv ∅ = 1 :=
  Equiv.ext fun d ↦ by simp

/-- `edgeSubsetInv` on all edges is `M.edgeRev`. -/
@[simp]
theorem edgeSubsetInv_univ (M : RibbonGraph.{u}) : M.edgeSubsetInv Finset.univ = M.edgeRev :=
  Equiv.ext fun d ↦ by simp

/-- Composition of `edgeSubsetInv` corresponds to symmetric difference of edge sets. -/
theorem edgeSubsetInv_mul_edgeSubsetInv (M : RibbonGraph.{u}) (A B : Finset M.Edge) :
    M.edgeSubsetInv A * M.edgeSubsetInv B = M.edgeSubsetInv (symmDiff A B) := by
  ext d
  simp only [Perm.mul_apply, edgeSubsetInv_apply, Finset.mem_symmDiff]
  by_cases hB : M.edgeOf d ∈ B
  · rw [ite_eq_left hB, M.edgeOf_edgeRev]
    by_cases hA : M.edgeOf d ∈ A
    · rw [ite_eq_left hA, M.edgeRev_apply_apply, ite_eq_right (by simp [hA, hB])]
    · rw [ite_eq_right hA, ite_eq_left (by simp [hA, hB])]
  · rw [ite_eq_right hB]
    by_cases hA : M.edgeOf d ∈ A
    · rw [ite_eq_left hA, ite_eq_left (by simp [hA, hB])]
    · rw [ite_eq_right hA, ite_eq_right (by simp [hA, hB])]

/-- **Partial dual of a ribbon graph.** Given `M` and a subset of edges `A : Finset M.Edge`, the
partial dual `M.partialDual A` keeps the same darts `M.D` and edge-reversal `M.edgeRev` while
replacing the vertex rotation `M.rot` by `M.edgeSubsetInv A * M.rot`. -/
@[expose] def partialDual (M : RibbonGraph.{u}) (A : Finset M.Edge) : RibbonGraph.{u} where
  D := M.D
  fintypeD := M.fintypeD
  decidableEqD := M.decidableEqD
  rot := M.edgeSubsetInv A * M.rot
  edgeRev := M.edgeRev
  isPerfectMatching_edgeRev := M.isPerfectMatching_edgeRev

/-- The vertex rotation of `M.partialDual A` is `M.edgeSubsetInv A * M.rot`. -/
@[simp]
theorem rot_partialDual (M : RibbonGraph.{u}) (A : Finset M.Edge) :
    (M.partialDual A).rot = M.edgeSubsetInv A * M.rot := (rfl)

/-- The edge reversal of `M.partialDual A` is `M.edgeRev`. -/
@[simp]
theorem edgeRev_partialDual (M : RibbonGraph.{u}) (A : Finset M.Edge) :
    (M.partialDual A).edgeRev = M.edgeRev := (rfl)

/-- The partial dual relative to the empty set of edges is `M` itself. -/
@[simp]
theorem partialDual_empty (M : RibbonGraph.{u}) : M.partialDual ∅ = M := by
  cases M
  simp [partialDual]

/-- Iterated partial duality composes edge subsets by symmetric difference:
`(M.partialDual A).partialDual B = M.partialDual (symmDiff A B)`. -/
theorem partialDual_partialDual (M : RibbonGraph.{u}) (A B : Finset M.Edge) :
    (M.partialDual A).partialDual (B : Finset (M.partialDual A).Edge) =
      M.partialDual (symmDiff A B) := by
  have hrot (d : M.D) :
      ((M.partialDual A).edgeSubsetInv (B : Finset (M.partialDual A).Edge))
        (M.edgeSubsetInv A (M.rot d)) =
        M.edgeSubsetInv (symmDiff A B) (M.rot d) := by
    let x : M.D := M.edgeSubsetInv A (M.rot d)
    have hB : ((M.partialDual A).edgeSubsetInv (B : Finset (M.partialDual A).Edge)) x =
        M.edgeSubsetInv B x := by
      by_cases hx : M.edgeOf x ∈ B
      · have hx' : (M.partialDual A).edgeOf x ∈ (B : Finset (M.partialDual A).Edge) := hx
        exact ((M.partialDual A).edgeSubsetInv_apply _ x).trans
          ((ite_eq_left hx').trans (ite_eq_left hx).symm)
      · have hx' : (M.partialDual A).edgeOf x ∉ (B : Finset (M.partialDual A).Edge) := hx
        exact ((M.partialDual A).edgeSubsetInv_apply _ x).trans
          ((ite_eq_right hx').trans (ite_eq_right hx).symm)
    change ((M.partialDual A).edgeSubsetInv (B : Finset (M.partialDual A).Edge)) x = _
    rw [hB]
    change (M.edgeSubsetInv B * M.edgeSubsetInv A) (M.rot d) = _
    rw [M.edgeSubsetInv_mul_edgeSubsetInv, symmDiff_comm]
  rcases M with ⟨D, fintypeD, decidableEqD, rot, edgeRev, hpm⟩
  refine congrArg (fun r ↦ RibbonGraph.mk D fintypeD decidableEqD r edgeRev hpm) ?_
  ext d
  exact hrot d

/-- Taking the partial dual twice relative to `A` recovers `M`. -/
@[simp]
theorem partialDual_self (M : RibbonGraph.{u}) (A : Finset M.Edge) :
    (M.partialDual A).partialDual (A : Finset (M.partialDual A).Edge) = M := by
  rw [M.partialDual_partialDual A A, symmDiff_self, Finset.bot_eq_empty, M.partialDual_empty]

/-- Step-by-step single-edge decomposition of partial duality: inserting a fresh edge `e ∉ A`
is equivalent to taking the single-edge partial dual at `{e}` on `M.partialDual A`. -/
theorem partialDual_insert_of_not_mem (M : RibbonGraph.{u}) {e : M.Edge} {A : Finset M.Edge}
    (he : e ∉ A) :
    M.partialDual (insert e A) =
      (M.partialDual A).partialDual ({e} : Finset (M.partialDual A).Edge) := by
  have hsing : ({e} : Finset (M.partialDual A).Edge) =
      (({e} : Finset M.Edge) : Finset (M.partialDual A).Edge) := rfl
  rw [hsing, M.partialDual_partialDual A {e}]
  refine congrArg M.partialDual ?_
  ext x
  by_cases hxe : x = e
  · subst hxe
    simp [Finset.mem_symmDiff, he]
  · simp [Finset.mem_symmDiff, hxe]

/-- Applying `edgeSubsetInv M A` preserves the connected component of a dart in `M`. -/
theorem componentOf_edgeSubsetInv (M : RibbonGraph.{u}) (A : Finset M.Edge) (d : M.D) :
    M.componentOf (M.edgeSubsetInv A d) = M.componentOf d := by
  rw [edgeSubsetInv_apply]
  split_ifs
  · exact M.componentOf_edgeRev d
  · rfl

/-- Partial duality preserves the number of connected components. -/
@[simp]
theorem componentCount_partialDual (M : RibbonGraph.{u}) (A : Finset M.Edge) :
    (M.partialDual A).componentCount = M.componentCount := by
  have hcomp (u v : M.D) :
      (M.partialDual A).componentOf u = (M.partialDual A).componentOf v ↔
        M.componentOf u = M.componentOf v := by
    refine ⟨fun huv ↦ ?_, fun huv ↦ ?_⟩
    · obtain ⟨⟨g, hg⟩, hgu⟩ := (M.partialDual A).componentOf_eq_componentOf_iff.mp huv
      rw [(M.partialDual A).monodromyGroup_def] at hg
      have hact := monodromy_invariant (M.partialDual A).rot (M.partialDual A).edgeRev
        (P := fun w : (M.partialDual A).D ↦ M.componentOf w = M.componentOf v)
        (fun w ↦ by
          have hr : M.componentOf ((M.partialDual A).rot w) = M.componentOf w :=
            (M.componentOf_edgeSubsetInv A (M.rot w)).trans (M.componentOf_rot w)
          rw [hr])
        (fun w ↦ by
          have he : M.componentOf ((M.partialDual A).edgeRev w) = M.componentOf w :=
            M.componentOf_edgeRev w
          rw [he])
        hg v
      have hgv : g v = u := hgu
      rw [hgv] at hact
      exact hact.mpr rfl
    · obtain ⟨⟨g, hg⟩, hgu⟩ := M.componentOf_eq_componentOf_iff.mp huv
      rw [M.monodromyGroup_def] at hg
      have hact := monodromy_invariant M.rot M.edgeRev
        (P := fun w : M.D ↦ (M.partialDual A).componentOf w = (M.partialDual A).componentOf v)
        (fun w ↦ by
          have hrot : M.rot w =
              (M.partialDual A).edgeSubsetInv (A : Finset (M.partialDual A).Edge)
                ((M.partialDual A).rot w) := by
            change M.rot w = M.edgeSubsetInv A (M.edgeSubsetInv A (M.rot w))
            rw [← Perm.mul_apply, M.edgeSubsetInv_mul_self, Perm.one_apply]
          have hstep : (M.partialDual A).componentOf (M.rot w) =
              (M.partialDual A).componentOf w := by
            conv_lhs => rw [hrot]
            exact ((M.partialDual A).componentOf_edgeSubsetInv
              (A : Finset (M.partialDual A).Edge) ((M.partialDual A).rot w)).trans
              ((M.partialDual A).componentOf_rot w)
          rw [hstep])
        (fun w ↦ by
          have he : (M.partialDual A).componentOf (M.edgeRev w) =
              (M.partialDual A).componentOf w :=
            (M.partialDual A).componentOf_edgeRev w
          rw [he])
        hg v
      have hgv : g v = u := hgu
      rw [hgv] at hact
      exact hact.mpr rfl
  rw [(M.partialDual A).componentCount_def, M.componentCount_def]
  exact Fintype.card_congr (Quotient.congr (Equiv.refl M.D) fun u v ↦
    (@Quotient.eq'' (M.partialDual A).D
      (MulAction.orbitRel (M.partialDual A).monodromyGroup (M.partialDual A).D)
      u v).symm.trans
      ((hcomp u v).trans
      (@Quotient.eq'' M.D (MulAction.orbitRel M.monodromyGroup M.D) u v)))

/-- Partial duality preserves connectedness. -/
@[simp]
theorem isConnected_partialDual_iff (M : RibbonGraph.{u}) (A : Finset M.Edge) :
    (M.partialDual A).IsConnected ↔ M.IsConnected := by
  rw [(M.partialDual A).isConnected_iff_componentCount_eq_one,
    M.isConnected_iff_componentCount_eq_one, M.componentCount_partialDual]

/-- Total partial dual (`A = Finset.univ`) has the same surface genus as `M.dual`. -/
@[simp]
theorem surfaceGenus_partialDual_univ (M : RibbonGraph.{u}) :
    (M.partialDual Finset.univ).surfaceGenus = M.dual.surfaceGenus := by
  have hfp : (M.partialDual Finset.univ).facePerm = M.rot⁻¹ := by
    change (M.edgeRev * (M.edgeSubsetInv Finset.univ * M.rot))⁻¹ = M.rot⁻¹
    rw [edgeSubsetInv_univ, ← mul_assoc, M.edgeRev_mul_self, one_mul]
  have hV : (M.partialDual Finset.univ).vertexCount = M.faceCount := by
    rw [(M.partialDual Finset.univ).vertexCount_eq_orbitCount, M.faceCount_eq_orbitCount_mul]
    change orbitCount (M.edgeSubsetInv Finset.univ * M.rot) = orbitCount (M.edgeRev * M.rot)
    rw [edgeSubsetInv_univ]
  have hE : (M.partialDual Finset.univ).edgeCount = M.edgeCount :=
    Fintype.card_congr (Equiv.refl _)
  have hF : (M.partialDual Finset.univ).faceCount = M.vertexCount := by
    rw [(M.partialDual Finset.univ).faceCount_eq_orbitCount, hfp]
    change orbitCount M.rot⁻¹ = M.vertexCount
    rw [Equiv.Perm.orbitCount_inv, M.vertexCount_eq_orbitCount]
  have hχ : (M.partialDual Finset.univ).eulerChar = M.dual.eulerChar := by
    rw [(M.partialDual Finset.univ).eulerChar_def, M.dual.eulerChar_def,
      M.vertexCount_dual, M.edgeCount_dual, M.faceCount_dual, hV, hE, hF]
  have h1 := (M.partialDual Finset.univ).two_mul_surfaceGenus_add_eulerChar
  have h2 := M.dual.two_mul_surfaceGenus_add_eulerChar
  rw [componentCount_partialDual M Finset.univ, hχ] at h1
  rw [M.componentCount_dual] at h2
  omega

/-- Transport of `edgeSubsetInv` along a ribbon-graph isomorphism. -/
theorem Iso.edgeSubsetInv_conj {M N : RibbonGraph.{u}} (e : M.Iso N) (A : Finset M.Edge)
    (d : N.D) :
    N.edgeSubsetInv (A.image e.edgeEquiv) d =
      e.dart (M.edgeSubsetInv A (e.dart.symm d)) := by
  change (if N.edgeOf d ∈ A.image e.edgeEquiv then N.edgeRev d else d) =
    e.dart (if M.edgeOf (e.dart.symm d) ∈ A then M.edgeRev (e.dart.symm d) else e.dart.symm d)
  simp only [Finset.mem_image]
  have hedge : N.edgeOf d = e.edgeEquiv (M.edgeOf (e.dart.symm d)) := by
    have h1 := e.edgeEquiv_edgeOf (e.dart.symm d)
    rw [e.dart.apply_symm_apply] at h1
    exact h1.symm
  have hmem : (∃ a ∈ A, e.edgeEquiv a = N.edgeOf d) ↔ M.edgeOf (e.dart.symm d) ∈ A := by
    rw [hedge]
    exact ⟨fun ⟨a, ha, hea⟩ ↦ e.edgeEquiv.injective hea ▸ ha, fun h ↦ ⟨_, h, rfl⟩⟩
  split_ifs with h1 h2 h2
  · have hm : N.edgeRev (e.dart (e.dart.symm d)) = e.dart (M.edgeRev (e.dart.symm d)) :=
      (e.map_edgeRev (e.dart.symm d)).symm
    rwa [e.dart.apply_symm_apply] at hm
  · exact False.elim (h2 (hmem.mp h1))
  · exact False.elim (h1 (hmem.mpr h2))
  · exact (e.dart.apply_symm_apply d).symm

/-- Functoriality of `partialDual` under ribbon-graph isomorphisms. -/
def Iso.partialDual {M N : RibbonGraph.{u}} (e : M.Iso N) (A : Finset M.Edge) :
    (M.partialDual A).Iso (N.partialDual (A.image e.edgeEquiv)) where
  dart := e.dart
  map_rot d := by
    change e.dart (M.edgeSubsetInv A (M.rot d)) =
      (N.edgeSubsetInv (A.image e.edgeEquiv)) (N.rot (e.dart d))
    have hm : e.dart (M.rot d) = N.rot (e.dart d) := e.map_rot d
    have h1 := e.edgeSubsetInv_conj A (e.dart (M.rot d))
    rw [e.dart.symm_apply_apply] at h1
    rw [← hm]
    exact h1.symm
  map_edgeRev := e.map_edgeRev

end PartialDual

end PaperLib.RibbonGraph
