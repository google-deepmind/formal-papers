module

public import PaperLib.Algebra.Jordan.CentralExtension
public import PaperLib.Algebra.NonAssoc.Series
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Cocycle Radicals, Automorphism Actions, and Central Components of Jordan Algebras

Reusable theory of cocycle radicals, automorphism actions on second Jordan cohomology,
automorphism groups of central extensions, central components, descendants, and coordinate
decompositions over commutative rings and fields:

1. **Nilpotency equivalences**: `NonAssocAlgebra.annihilator_ne_bot_of_isRightNilpotent`,
   `NonAssocAlgebra.isRightNilpotent_iff_isNilpotent_of_finiteDimensional`, and
   `NonAssocAlgebra.annihilator_ne_bot_of_isNilpotent`.
2. **Cocycle, class, and subspace radicals**: `CommJordan.cocycleRadical` ($\theta^\perp$),
   `CommJordan.classRadical` ($Z(J) \cap [\theta]^\perp$), `CommJordan.subspaceRadical`
   ($Z(J) \cap W^\perp$), the annihilator of `CentralExt θ`, quotient recovery
   `CentralExt.quotientAnnihilatorEquiv`, and the sharpness witness
   `CommJordan.exists_subspaceRadical_bot_forall_classRadical_ne_bot_rat`.
3. **Automorphism actions and transport**: `CommJordan.actBilin`, `CommJordan.actCocycle`,
   `CommJordan.actH2`, `CommJordan.postcompBilin`, `CommJordan.comapBilin`,
   `CommJordan.CentralExt.equivOfEquiv`, and equivariance of radicals under `Aut(J)`.
4. **Automorphisms of central extensions, central components, and descendants**:
   `CommJordan.CentralExt.autEquiv`, `CommJordan.HasCentralComponent`,
   `CommJordan.hasCentralComponent_iff_not_annihilator_le_squareSubmodule`,
   `CommJordan.IsDescendant`, `CommJordan.IsStepDescendant`, `CommJordan.coordCocycle`,
   `CommJordan.piCocycle`, and `CommJordan.coordSpan`.

## Main declarations

- `NonAssocAlgebra.annihilator_ne_bot_of_isRightNilpotent`,
  `NonAssocAlgebra.isRightNilpotent_iff_isNilpotent_of_finiteDimensional`,
  `NonAssocAlgebra.annihilator_ne_bot_of_isNilpotent`
- `CommJordan.cocycleRadical`, `CommJordan.classRadical`, `CommJordan.subspaceRadical`,
  `CommJordan.CentralExt.annihilator_eq`, `CommJordan.CentralExt.annihilator_eq_ker_proj_iff`,
  `CommJordan.CentralExt.finrank_annihilator_eq`,
  `CommJordan.CentralExt.quotientAnnihilatorEquiv`
- `CommJordan.actBilin`, `CommJordan.actCocycle`, `CommJordan.actH2`,
  `CommJordan.postcompBilin`, `CommJordan.postcompCocycle`, `CommJordan.comapBilin`,
  `CommJordan.comapCocycle`, `CommJordan.CentralExt.equivOfEquiv`,
  `CommJordan.subspaceRadical_map_actH2`, `CommJordan.CentralExt.autEquiv`,
  `CommJordan.isNilpotent_centralExt_of_isNilpotent`
- `CommJordan.HasCentralComponent`,
  `CommJordan.hasCentralComponent_iff_not_annihilator_le_squareSubmodule`,
  `CommJordan.IsDescendant`, `CommJordan.IsStepDescendant`, `CommJordan.coordCocycle`,
  `CommJordan.piCocycle`, `CommJordan.coordSpan`,
  `CommJordan.annihilator_inf_cocycleRadical_eq_subspaceRadical`,
  `CommJordan.exists_subspaceRadical_bot_forall_classRadical_ne_bot_rat`

## References

* A. S. Hegazi, H. Abdelwahab, *Construction of Nilpotent Jordan Algebras Over any Arbitrary
  Fields*, arXiv:1301.6349 (2013) (source licensed under CC-PDDC).
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

/-! ### 1. Nilpotency Equivalences for Commutative Non-Associative Algebras -/

namespace NonAssocAlgebra

section RightNilpotent

/-- Every nontrivial right-nilpotent commutative non-associative algebra has a nonzero
annihilator. -/
theorem annihilator_ne_bot_of_isRightNilpotent {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocCommRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [Nontrivial A] (h : IsRightNilpotent R A) : annihilator R A ≠ ⊥ := by
  classical
  let m := Nat.find h
  have hm : 1 ≤ m ∧ rightPower R A m = ⊥ := Nat.find_spec h
  have hm2 : 2 ≤ m := by
    by_contra hm1
    have h1 : m = 1 := by omega
    have htop : (⊤ : Submodule R A) = ⊥ := by simpa [h1, rightPower_one] using hm.2
    obtain ⟨x, hx0⟩ := exists_ne (0 : A)
    have hmem : x ∈ (⊥ : Submodule R A) := htop ▸ Submodule.mem_top
    exact hx0 ((Submodule.mem_bot R).mp hmem)
  have hm_prev : rightPower R A (m - 1) ≠ ⊥ := by
    intro hbot
    have hlt : m - 1 < m := by omega
    exact Nat.find_min h hlt ⟨by omega, hbot⟩
  obtain ⟨x, hxmem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm_prev
  have hann : x ∈ annihilator R A := by
    rw [mem_annihilator_iff]
    intro y
    have hxy : x * y ∈ rightPower R A m := by
      rw [show m = (m - 1) + 1 by omega, rightPower_succ R A (by omega)]
      exact mul_mem_mulSubmodule hxmem Submodule.mem_top
    rw [hm.2, Submodule.mem_bot] at hxy
    exact ⟨hxy, (mul_comm y x).trans hxy⟩
  intro hbot
  rw [hbot, Submodule.mem_bot] at hann
  exact hx0 hann

universe u in
/-- For any finite-dimensional commutative non-associative algebra over a field `K`,
right-nilpotency (`rightPower`) is equivalent to nilpotency (`lowerPower`). -/
theorem isRightNilpotent_iff_isNilpotent_of_finiteDimensional (K : Type*) (J : Type u)
    [Field K] [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J]
    [SMulCommClass K J J] [FiniteDimensional K J] :
    IsRightNilpotent K J ↔ IsNilpotent K J := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isRightNilpotent⟩
  suffices key : ∀ (n : ℕ) (A : Type u) [NonUnitalNonAssocCommRing A] [Module K A]
      [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A],
      Module.finrank K A = n → IsRightNilpotent K A → IsNilpotent K A from
    key (Module.finrank K J) J rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A _ _ _ _ _ hfin hright
    rcases subsingleton_or_nontrivial A with hsub | hnt
    · refine ⟨1, le_rfl, ?_⟩
      ext x
      simp [Subsingleton.elim x 0]
    · have hann : annihilator K A ≠ ⊥ := annihilator_ne_bot_of_isRightNilpotent hright
      let I : Ideal K A := Ideal.ofMulMem (annihilator K A)
        (fun a _ hx ↦ by
          rw [mem_annihilator_iff] at hx ⊢
          intro y
          rw [(hx a).2, zero_mul, mul_zero]; exact ⟨rfl, rfl⟩)
        (fun _ hx a ↦ by
          rw [mem_annihilator_iff] at hx ⊢
          intro y
          rw [(hx a).1, zero_mul, mul_zero]; exact ⟨rfl, rfl⟩)
      have hpos : 0 < Module.finrank K I.toSubmodule :=
        Nat.pos_of_ne_zero fun h0 ↦ hann (Submodule.finrank_eq_zero.mp h0)
      have hadd := Submodule.finrank_quotient_add_finrank I.toSubmodule
      have hlt : Module.finrank K (A ⧸ I) < n := by
        change Module.finrank K (A ⧸ I) + Module.finrank K I.toSubmodule = Module.finrank K A
          at hadd
        omega
      have hrightQ : IsRightNilpotent K (A ⧸ I) := hright.map_surjective I.mkQ_surjective
      let _instFinQ : FiniteDimensional K (A ⧸ I) :=
        inferInstanceAs (FiniteDimensional K (A ⧸ I.toSubmodule))
      obtain ⟨t, ht, hbot⟩ := ih (Module.finrank K (A ⧸ I)) hlt (A ⧸ I) rfl hrightQ
      have hle_ann : ∀ k : ℕ, t ≤ k → lowerPower K A k ≤ annihilator K A := by
        intro k hk x hx
        have hmap : NonUnitalAlgHom.toLinearMap' K I.mkQ x ∈
            (lowerPower K A k).map (NonUnitalAlgHom.toLinearMap' K I.mkQ) := ⟨x, hx, rfl⟩
        rw [lowerPower_map_of_surjective K I.mkQ_surjective (le_trans ht hk)] at hmap
        have h0 : I.mkQ x = 0 := by
          have hmem := lowerPower_antitone K (A ⧸ I) ht hk hmap
          rwa [hbot, Submodule.mem_bot] at hmem
        exact (Ideal.mkQ_eq_zero_iff (I := I)).mp h0
      refine ⟨2 * t, by omega, ?_⟩
      rw [lowerPower_eq_iSup K A (by omega), eq_bot_iff]
      refine iSup₂_le fun i hi ↦ ?_
      simp only [Finset.mem_Ico] at hi
      rw [mulSubmodule_le_iff]
      intro x hx y hy
      rw [Submodule.mem_bot]
      rcases lt_or_ge i t with hit | hti
      · have hyann : y ∈ annihilator K A := hle_ann (2 * t - i) (by omega) hy
        exact (mem_annihilator_iff.mp hyann x).2
      · have hxann : x ∈ annihilator K A := hle_ann i hti hx
        exact (mem_annihilator_iff.mp hxann y).1

/-- Every nontrivial nilpotent commutative non-associative algebra has a nonzero annihilator. -/
theorem annihilator_ne_bot_of_isNilpotent {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocCommRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [Nontrivial A] (h : IsNilpotent R A) : annihilator R A ≠ ⊥ :=
  annihilator_ne_bot_of_isRightNilpotent h.isRightNilpotent

end RightNilpotent

end NonAssocAlgebra

/-! ### 2. Cocycle, Class, and Subspace Radicals -/

namespace CommJordan

section Radicals

variable {R J V : Type*} [CommRing R] [NonUnitalNonAssocCommRing J] [Module R J]
  [AddCommGroup V] [Module R V]

/-- The radical `θ^⊥ = {x ∈ J | ∀ y ∈ J, θ x y = 0}` of a bilinear map `θ : J →ₗ[R] J →ₗ[R] V`.
-/
def cocycleRadical (θ : J →ₗ[R] J →ₗ[R] V) : Submodule R J where
  carrier := {x : J | ∀ y : J, θ x y = 0}
  add_mem' {a b} ha hb y := by simp [ha y, hb y]
  zero_mem' y := by simp
  smul_mem' r {x} hx y := by simp [hx y]

theorem cocycleRadical_def (θ : J →ₗ[R] J →ₗ[R] V) :
    (cocycleRadical θ : Set J) = {x : J | ∀ y : J, θ x y = 0} :=
  rfl

@[simp, grind =]
theorem mem_cocycleRadical_iff {θ : J →ₗ[R] J →ₗ[R] V} {x : J} :
    x ∈ cocycleRadical θ ↔ ∀ y : J, θ x y = 0 :=
  Iff.rfl

@[simp]
theorem cocycleRadical_zero : cocycleRadical (0 : J →ₗ[R] J →ₗ[R] V) = ⊤ :=
  eq_top_iff.mpr fun _ _ _ ↦ rfl

theorem cocycleRadical_inf_le_add (θ₁ θ₂ : J →ₗ[R] J →ₗ[R] V) :
    cocycleRadical θ₁ ⊓ cocycleRadical θ₂ ≤ cocycleRadical (θ₁ + θ₂) := by
  intro x ⟨h₁, h₂⟩ y
  simp [h₁ y, h₂ y]

theorem cocycleRadical_le_smul (r : R) (θ : J →ₗ[R] J →ₗ[R] V) :
    cocycleRadical θ ≤ cocycleRadical (r • θ) := by
  intro x hx y
  simp [hx y]

section CoboundaryRadical

variable [SMulCommClass R J J] [IsScalarTower R J J]

/-- The annihilator of `J` is contained in the radical of every coboundary `δ f`. -/
theorem annihilator_le_cocycleRadical_coboundary (f : J →ₗ[R] V) :
    NonAssocAlgebra.annihilator R J ≤ cocycleRadical (coboundaryBilin f) := by
  intro x hx y
  simp [coboundaryBilin_apply, (NonAssocAlgebra.mem_annihilator_iff.mp hx y).1]

/-- Adding a coboundary `δ f` preserves `NonAssocAlgebra.annihilator R J ⊓ cocycleRadical θ`. -/
theorem annihilator_inf_cocycleRadical_add_coboundary (θ : J →ₗ[R] J →ₗ[R] V) (f : J →ₗ[R] V) :
    NonAssocAlgebra.annihilator R J ⊓ cocycleRadical (θ + coboundaryBilin f) =
      NonAssocAlgebra.annihilator R J ⊓ cocycleRadical θ := by
  ext x
  simp only [Submodule.mem_inf, NonAssocAlgebra.mem_annihilator_iff, mem_cocycleRadical_iff,
    LinearMap.add_apply, coboundaryBilin_apply]
  refine ⟨fun ⟨ha, hθ⟩ ↦ ⟨ha, fun y ↦ ?_⟩, fun ⟨ha, hθ⟩ ↦ ⟨ha, fun y ↦ ?_⟩⟩
  · have := hθ y
    rw [(ha y).1, map_zero, add_zero] at this
    exact this
  · rw [hθ y, (ha y).1, map_zero, add_zero]

variable [IsCommJordan J]

theorem annihilator_inf_cocycleRadical_congr {θ₁ θ₂ : cocycleSubmodule R J V}
    (h : H2.mk R J V θ₁ = H2.mk R J V θ₂) :
    NonAssocAlgebra.annihilator R J ⊓ cocycleRadical (θ₁ : J →ₗ[R] J →ₗ[R] V) =
      NonAssocAlgebra.annihilator R J ⊓ cocycleRadical (θ₂ : J →ₗ[R] J →ₗ[R] V) := by
  obtain ⟨f, hf⟩ := H2.mk_eq_mk_iff.mp h
  rw [hf, annihilator_inf_cocycleRadical_add_coboundary]

/-- The well-defined subspace `Z(J) ∩ [θ]^⊥` attached to a cohomology class in `H2 R J V`. -/
def classRadical (c : H2 R J V) : Submodule R J :=
  Quotient.liftOn c
    (fun θ : cocycleSubmodule R J V ↦
      NonAssocAlgebra.annihilator R J ⊓ cocycleRadical (θ : J →ₗ[R] J →ₗ[R] V))
    fun _ _ h ↦ annihilator_inf_cocycleRadical_congr (Quotient.sound h)

@[simp, grind =]
theorem classRadical_mk (θ : cocycleSubmodule R J V) :
    classRadical (H2.mk R J V θ) =
      NonAssocAlgebra.annihilator R J ⊓ cocycleRadical (θ : J →ₗ[R] J →ₗ[R] V) :=
  rfl

@[simp]
theorem classRadical_zero :
    classRadical (0 : H2 R J V) = NonAssocAlgebra.annihilator R J := by
  change classRadical (H2.mk R J V 0) = NonAssocAlgebra.annihilator R J
  rw [classRadical_mk, ZeroMemClass.coe_zero, cocycleRadical_zero, inf_top_eq]

/-- The subspace radical `⋂ c ∈ W, classRadical c` of a submodule `W ≤ H2 R J V`. -/
def subspaceRadical (W : Submodule R (H2 R J V)) : Submodule R J :=
  ⨅ c ∈ W, classRadical c

theorem subspaceRadical_def (W : Submodule R (H2 R J V)) :
    subspaceRadical W = ⨅ c ∈ W, classRadical c :=
  rfl

theorem mem_subspaceRadical_iff {W : Submodule R (H2 R J V)} {x : J} :
    x ∈ subspaceRadical W ↔ ∀ c ∈ W, x ∈ classRadical c := by
  simp [subspaceRadical_def]

theorem subspaceRadical_le_annihilator (W : Submodule R (H2 R J V)) :
    subspaceRadical W ≤ NonAssocAlgebra.annihilator R J := by
  have h : subspaceRadical W ≤ classRadical (0 : H2 R J V) :=
    iInf₂_le (0 : H2 R J V) W.zero_mem
  simpa using h

theorem subspaceRadical_eq_iInf_cocycle (W : Submodule R (H2 R J V)) :
    subspaceRadical W = ⨅ (θ : cocycleSubmodule R J V) (_ : H2.mk R J V θ ∈ W),
      NonAssocAlgebra.annihilator R J ⊓ cocycleRadical (θ : J →ₗ[R] J →ₗ[R] V) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun θ hθ ↦ ?_
    rw [← classRadical_mk θ]
    exact iInf₂_le (H2.mk R J V θ) hθ
  · refine le_iInf₂ fun c hc ↦ ?_
    obtain ⟨θ, rfl⟩ := H2.mk_surjective c
    rw [classRadical_mk]
    exact iInf₂_le θ hc

@[simp]
theorem subspaceRadical_bot :
    subspaceRadical (⊥ : Submodule R (H2 R J V)) = NonAssocAlgebra.annihilator R J := by
  refine le_antisymm (subspaceRadical_le_annihilator ⊥) (le_iInf₂ fun c hc ↦ ?_)
  rw [(Submodule.mem_bot R).mp hc, classRadical_zero]

theorem subspaceRadical_span_eq {ι : Type*} (θ : ι → cocycleSubmodule R J V) :
    subspaceRadical (Submodule.span R (Set.range fun i ↦ H2.mk R J V (θ i))) =
      NonAssocAlgebra.annihilator R J ⊓ ⨅ i, cocycleRadical (θ i : J →ₗ[R] J →ₗ[R] V) := by
  refine le_antisymm ?_ ?_
  · refine le_inf (subspaceRadical_le_annihilator _) (le_iInf fun i ↦ ?_)
    have hmem : H2.mk R J V (θ i) ∈ Submodule.span R (Set.range fun j ↦ H2.mk R J V (θ j)) :=
      Submodule.subset_span ⟨i, rfl⟩
    exact le_trans (iInf₂_le (H2.mk R J V (θ i)) hmem) (by simp)
  · intro x hx
    rw [Submodule.mem_inf, Submodule.mem_iInf] at hx
    rcases hx with ⟨hxa, hxθ⟩
    let S : Submodule R (H2 R J V) :=
      { carrier := {c : H2 R J V | x ∈ classRadical c}
        add_mem' := fun {c₁ c₂} hc₁ hc₂ ↦ by
          obtain ⟨η₁, rfl⟩ := H2.mk_surjective c₁
          obtain ⟨η₂, rfl⟩ := H2.mk_surjective c₂
          change x ∈ classRadical (H2.mk R J V η₁) at hc₁
          change x ∈ classRadical (H2.mk R J V η₂) at hc₂
          rw [classRadical_mk, Submodule.mem_inf] at hc₁ hc₂
          change x ∈ classRadical (H2.mk R J V η₁ + H2.mk R J V η₂)
          rw [← map_add, classRadical_mk, Submodule.mem_inf, Submodule.coe_add]
          exact ⟨hxa, cocycleRadical_inf_le_add _ _ ⟨hc₁.2, hc₂.2⟩⟩
        zero_mem' := by simp [hxa]
        smul_mem' := fun r {c} hc ↦ by
          obtain ⟨η, rfl⟩ := H2.mk_surjective c
          change x ∈ classRadical (H2.mk R J V η) at hc
          rw [classRadical_mk, Submodule.mem_inf] at hc
          change x ∈ classRadical (r • H2.mk R J V η)
          rw [← map_smul, classRadical_mk, Submodule.mem_inf, SetLike.val_smul]
          exact ⟨hxa, cocycleRadical_le_smul r _ hc.2⟩ }
    have hspan : Submodule.span R (Set.range fun i ↦ H2.mk R J V (θ i)) ≤ S :=
      Submodule.span_le.mpr fun c ⟨i, hi⟩ ↦ by
        subst hi
        change x ∈ classRadical (H2.mk R J V (θ i))
        rw [classRadical_mk, Submodule.mem_inf]
        exact ⟨hxa, hxθ i⟩
    exact mem_subspaceRadical_iff.mpr fun c hc ↦ hspan hc

end CoboundaryRadical

end Radicals

/-! ### 3. Annihilator of Central Extensions and Quotient Recovery -/

namespace CentralExt

section Annihilator

variable {R J V : Type*} [CommRing R] [NonUnitalNonAssocCommRing J] [Module R J]
  [IsScalarTower R J J] [SMulCommClass R J J] [AddCommGroup V] [Module R V]

/-- Characterization of membership in `NonAssocAlgebra.annihilator R (CentralExt θ)`:
`p` is central if and only if `p.base ∈ Z(J) ∩ θ^⊥`. -/
@[grind =]
theorem mem_annihilator_iff {θ : cocycleSubmodule R J V} {p : CentralExt θ} :
    p ∈ NonAssocAlgebra.annihilator R (CentralExt θ) ↔
      p.base ∈ NonAssocAlgebra.annihilator R J ∧
        p.base ∈ cocycleRadical (θ : J →ₗ[R] J →ₗ[R] V) := by
  simp only [NonAssocAlgebra.mem_annihilator_iff, mem_cocycleRadical_iff, CentralExt.ext_iff,
    mul_base, mul_center, zero_base, zero_center]
  refine ⟨fun h ↦ ⟨fun y ↦ ?_, fun y ↦ ?_⟩, fun ⟨ha, hc⟩ q ↦ ?_⟩
  · exact ⟨(h ⟨y, 0⟩).1.1, (h ⟨y, 0⟩).2.1⟩
  · exact (h ⟨y, 0⟩).1.2
  · have haq := ha q.base
    have hcq := hc q.base
    exact ⟨⟨haq.1, hcq⟩, ⟨haq.2,
        ((mem_cocycleSubmodule_iff.mp θ.property).1 q.base p.base).trans hcq⟩⟩

/-- The center `Z(CentralExt θ)` corresponds to `(Z(J) ∩ θ^⊥) × V`. -/
theorem annihilator_eq (θ : cocycleSubmodule R J V) :
    NonAssocAlgebra.annihilator R (CentralExt θ) =
      Submodule.comap (toProdLinearEquiv (R := R) θ).toLinearMap
        ((NonAssocAlgebra.annihilator R J ⊓
          cocycleRadical (θ : J →ₗ[R] J →ₗ[R] V)).prod ⊤) := by
  ext p
  simp only [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, toProdLinearEquiv_apply,
    Submodule.mem_prod, Submodule.mem_top, and_true, Submodule.mem_inf]
  exact mem_annihilator_iff

/-- `Z(CentralExt θ) = ker (proj θ)` if and only if `Z(J) ∩ θ^⊥ = ⊥`. -/
theorem annihilator_eq_ker_proj_iff (θ : cocycleSubmodule R J V) :
    NonAssocAlgebra.annihilator R (CentralExt θ) =
        (NonAssocAlgebra.Ideal.ker (proj θ)).toSubmodule ↔
      NonAssocAlgebra.annihilator R J ⊓ cocycleRadical (θ : J →ₗ[R] J →ₗ[R] V) = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    intro x hx
    have hmem : (⟨x, 0⟩ : CentralExt θ) ∈ NonAssocAlgebra.annihilator R (CentralExt θ) :=
      mem_annihilator_iff.mpr hx
    rw [h, NonAssocAlgebra.Ideal.mem_toSubmodule, NonAssocAlgebra.Ideal.mem_ker, proj_apply]
      at hmem
    exact (Submodule.mem_bot R).mpr hmem
  · intro h
    ext p
    rw [mem_annihilator_iff, NonAssocAlgebra.Ideal.mem_toSubmodule,
      NonAssocAlgebra.Ideal.mem_ker, proj_apply]
    constructor
    · intro hp
      exact (Submodule.mem_bot R).mp (h ▸ Submodule.mem_inf.mpr hp)
    · intro hp
      rw [hp]
      exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩

end Annihilator

section AnnihilatorField

variable {K J V : Type*} [Field K] [NonUnitalNonAssocCommRing J] [Module K J]
  [IsScalarTower K J J] [SMulCommClass K J J] [AddCommGroup V] [Module K V]

/-- Dimension of `Z(CentralExt θ)` equals `finrank K V` when `Z(J) ∩ θ^⊥ = ⊥`. -/
theorem finrank_annihilator_eq (θ : cocycleSubmodule K J V)
    (hθ : NonAssocAlgebra.annihilator K J ⊓ cocycleRadical (θ : J →ₗ[K] J →ₗ[K] V) = ⊥) :
    Module.finrank K (NonAssocAlgebra.annihilator K (CentralExt θ)) = Module.finrank K V := by
  let f : V →ₗ[K] NonAssocAlgebra.annihilator K (CentralExt θ) :=
    { toFun := fun v ↦ ⟨inl θ ⟨v⟩, by
        rw [(annihilator_eq_ker_proj_iff θ).mpr hθ, NonAssocAlgebra.Ideal.mem_toSubmodule,
          NonAssocAlgebra.Ideal.mem_ker, proj_apply, inl_apply]⟩
      map_add' := fun _ _ ↦ Subtype.ext (CentralExt.ext (add_zero _).symm rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (CentralExt.ext (smul_zero _).symm rfl) }
  let e : V ≃ₗ[K] NonAssocAlgebra.annihilator K (CentralExt θ) :=
    LinearEquiv.ofBijective f
      ⟨fun _ _ h ↦ congrArg (fun x : NonAssocAlgebra.annihilator K (CentralExt θ) ↦ x.val.center) h,
        fun ⟨p, hp⟩ ↦ by
          rw [(annihilator_eq_ker_proj_iff θ).mpr hθ, NonAssocAlgebra.Ideal.mem_toSubmodule,
            NonAssocAlgebra.Ideal.mem_ker, proj_apply] at hp
          exact ⟨p.center, Subtype.ext (CentralExt.ext hp.symm rfl)⟩⟩
  exact e.symm.finrank_eq

end AnnihilatorField

section AnnihilatorFieldQuotient

variable (K : Type*) [Field K] {J V : Type*}
  [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
  [AddCommGroup V] [Module K V]

/-- When `Z(J) ∩ θ^⊥ = ⊥`, `CentralExt θ ⧸ annihilatorIdeal K (CentralExt θ) ≃ₙₐ[K] J`. -/
def quotientAnnihilatorEquiv (θ : cocycleSubmodule K J V)
    (hθ : NonAssocAlgebra.annihilator K J ⊓ cocycleRadical (θ : J →ₗ[K] J →ₗ[K] V) = ⊥) :
    (CentralExt θ ⧸ annihilatorIdeal K (CentralExt θ)) ≃ₙₐ[K] J :=
  let I := annihilatorIdeal K (CentralExt θ)
  let leKer : I ≤ NonAssocAlgebra.Ideal.ker (proj θ) := by
    intro p hp
    have hmem : p ∈ (NonAssocAlgebra.Ideal.ker (proj θ)).toSubmodule := by
      rwa [← (annihilator_eq_ker_proj_iff θ).mpr hθ]
    exact NonAssocAlgebra.Ideal.mem_toSubmodule.mp hmem
  let φ : (CentralExt θ ⧸ I) →ₙₐ[K] J := I.liftQ (proj θ) leKer
  { toFun := φ
    invFun := fun x ↦ I.mkQ ⟨x, 0⟩
    left_inv := fun q ↦ by
      obtain ⟨p, rfl⟩ := I.mkQ_surjective q
      change I.mkQ ⟨p.base, 0⟩ = I.mkQ p
      rw [← sub_eq_zero, ← map_sub, NonAssocAlgebra.Ideal.mkQ_eq_zero_iff, mem_annihilatorIdeal_iff,
        (annihilator_eq_ker_proj_iff θ).mpr hθ, NonAssocAlgebra.Ideal.mem_toSubmodule,
        NonAssocAlgebra.Ideal.mem_ker]
      change p.base - p.base = 0
      exact sub_self p.base
    right_inv := fun x ↦ by
      change (proj θ) ⟨x, 0⟩ = x
      rfl
    map_mul' := map_mul φ
    map_add' := map_add φ
    map_smul' := map_smul φ }

@[simp, grind =]
theorem quotientAnnihilatorEquiv_mkQ (θ : cocycleSubmodule K J V)
    (hθ : NonAssocAlgebra.annihilator K J ⊓ cocycleRadical (θ : J →ₗ[K] J →ₗ[K] V) = ⊥)
    (p : CentralExt θ) :
    quotientAnnihilatorEquiv K θ hθ ((annihilatorIdeal K (CentralExt θ)).mkQ p) = p.base :=
  rfl

@[simp, grind =]
theorem quotientAnnihilatorEquiv_symm_apply (θ : cocycleSubmodule K J V)
    (hθ : NonAssocAlgebra.annihilator K J ⊓ cocycleRadical (θ : J →ₗ[K] J →ₗ[K] V) = ⊥)
    (x : J) :
    (quotientAnnihilatorEquiv K θ hθ).symm x =
      (annihilatorIdeal K (CentralExt θ)).mkQ ⟨x, 0⟩ :=
  rfl

end AnnihilatorFieldQuotient

end CentralExt

/-! ### 4. Automorphism Actions, Postcomposition, Pullback, and Transport -/

section Actions

variable {R J V W : Type*} [CommRing R] [NonUnitalNonAssocCommRing J] [Module R J]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Precomposition action `(φ • θ)(x, y) = θ (φ x) (φ y)` of `φ : J ≃ₙₐ[R] J` on bilinear maps
`J →ₗ[R] J →ₗ[R] V`. -/
def actBilin (φ : J ≃ₙₐ[R] J) :
    (J →ₗ[R] J →ₗ[R] V) ≃ₗ[R] (J →ₗ[R] J →ₗ[R] V) where
  toFun θ := θ.compl₁₂ (φ : J →ₗ[R] J) (φ : J →ₗ[R] J)
  invFun θ := θ.compl₁₂ (φ.symm : J →ₗ[R] J) (φ.symm : J →ₗ[R] J)
  left_inv θ := LinearMap.ext₂ fun x y ↦ by simp
  right_inv θ := LinearMap.ext₂ fun x y ↦ by simp
  map_add' _ _ := LinearMap.ext₂ fun _ _ ↦ rfl
  map_smul' _ _ := LinearMap.ext₂ fun _ _ ↦ rfl

@[simp, grind =]
theorem actBilin_apply (φ : J ≃ₙₐ[R] J) (θ : J →ₗ[R] J →ₗ[R] V) (x y : J) :
    actBilin (V := V) φ θ x y = θ (φ x) (φ y) :=
  rfl

@[simp]
theorem actBilin_refl (θ : J →ₗ[R] J →ₗ[R] V) :
    actBilin (V := V) (NonUnitalAlgEquiv.refl R J) θ = θ :=
  LinearMap.ext₂ fun _ _ ↦ rfl

theorem actBilin_trans (φ ψ : J ≃ₙₐ[R] J) (θ : J →ₗ[R] J →ₗ[R] V) :
    actBilin (V := V) (φ.trans ψ) θ = actBilin (V := V) φ (actBilin (V := V) ψ θ) :=
  LinearMap.ext₂ fun _ _ ↦ rfl

@[simp]
theorem actBilin_symm (φ : J ≃ₙₐ[R] J) :
    (actBilin (V := V) φ).symm = actBilin (V := V) φ.symm :=
  rfl

theorem actBilin_mem_cocycleSubmodule (φ : J ≃ₙₐ[R] J) {θ : J →ₗ[R] J →ₗ[R] V} :
    actBilin (V := V) φ θ ∈ cocycleSubmodule R J V ↔ θ ∈ cocycleSubmodule R J V := by
  simp only [mem_cocycleSubmodule_iff, isJordanCocycle_iff, actBilin_apply, map_mul]
  refine ⟨fun ⟨hs, hj⟩ ↦ ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩,
      fun ⟨hs, hj⟩ ↦ ⟨fun x y ↦ hs _ _, fun x y ↦ hj _ _⟩⟩
  · simpa using hs (φ.symm x) (φ.symm y)
  · simpa [map_mul] using hj (φ.symm x) (φ.symm y)

/-- Induced linear automorphism `actCocycle φ : cocycleSubmodule R J V ≃ₗ[R] cocycleSubmodule R J V`
for `φ : J ≃ₙₐ[R] J`. -/
def actCocycle (φ : J ≃ₙₐ[R] J) :
    cocycleSubmodule R J V ≃ₗ[R] cocycleSubmodule R J V where
  toFun θ := ⟨actBilin (V := V) φ θ.val, (actBilin_mem_cocycleSubmodule φ).mpr θ.property⟩
  invFun θ := ⟨actBilin (V :=
      V) φ.symm θ.val, (actBilin_mem_cocycleSubmodule φ.symm).mpr θ.property⟩
  left_inv θ := Subtype.ext <| (actBilin (V := V) φ).left_inv θ.val
  right_inv θ := Subtype.ext <| (actBilin (V := V) φ).right_inv θ.val
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

@[simp, grind =]
theorem actCocycle_apply_coe (φ : J ≃ₙₐ[R] J) (θ : cocycleSubmodule R J V) :
    (actCocycle (V := V) φ θ : J →ₗ[R] J →ₗ[R] V) = actBilin (V := V) φ (θ : J →ₗ[R] J →ₗ[R] V) :=
  rfl

theorem actBilin_coboundaryBilin [SMulCommClass R J J] [IsScalarTower R J J]
    (φ : J ≃ₙₐ[R] J) (f : J →ₗ[R] V) :
    actBilin (V := V) φ (coboundaryBilin f) = coboundaryBilin (f.comp (φ : J →ₗ[R] J)) :=
  LinearMap.ext₂ fun x y ↦ by simp [coboundaryBilin_apply]

section ActH2

variable [SMulCommClass R J J] [IsScalarTower R J J] [IsCommJordan J]

/-- Induced `R`-linear automorphism of `H2 R J V` for `φ : J ≃ₙₐ[R] J`. -/
def actH2 (φ : J ≃ₙₐ[R] J) : H2 R J V ≃ₗ[R] H2 R J V where
  toFun := Quotient.lift (fun θ ↦ H2.mk R J V (actCocycle (V := V) φ θ)) fun _ _ h ↦ by
    obtain ⟨f, hf⟩ := H2.mk_eq_mk_iff.mp (Quotient.sound h)
    refine H2.mk_eq_mk_iff.mpr ⟨f.comp (φ : J →ₗ[R] J), ?_⟩
    rw [actCocycle_apply_coe, actCocycle_apply_coe, hf, map_add, actBilin_coboundaryBilin]
  invFun := Quotient.lift (fun θ ↦ H2.mk R J V (actCocycle (V := V) φ.symm θ)) fun _ _ h ↦ by
    obtain ⟨f, hf⟩ := H2.mk_eq_mk_iff.mp (Quotient.sound h)
    refine H2.mk_eq_mk_iff.mpr ⟨f.comp (φ.symm : J →ₗ[R] J), ?_⟩
    rw [actCocycle_apply_coe, actCocycle_apply_coe, hf, map_add, actBilin_coboundaryBilin]
  left_inv c := by
    induction c using H2.induction_on with
    | h θ =>
      change H2.mk R J V (actCocycle (V := V) φ.symm (actCocycle (V := V) φ θ)) = H2.mk R J V θ
      congr 1
      exact Subtype.ext (LinearMap.ext₂ fun x y ↦ by simp)
  right_inv c := by
    induction c using H2.induction_on with
    | h θ =>
      change H2.mk R J V (actCocycle (V := V) φ (actCocycle (V := V) φ.symm θ)) = H2.mk R J V θ
      congr 1
      exact Subtype.ext (LinearMap.ext₂ fun x y ↦ by simp)
  map_add' c₁ c₂ := by
    induction c₁ using H2.induction_on with
    | h θ₁ =>
      induction c₂ using H2.induction_on with
      | h θ₂ =>
        change H2.mk R J V (actCocycle (V := V) φ (θ₁ + θ₂)) =
          H2.mk R J V (actCocycle (V := V) φ θ₁) + H2.mk R J V (actCocycle (V := V) φ θ₂)
        rw [map_add, map_add]
  map_smul' r c := by
    induction c using H2.induction_on with
    | h θ =>
      change H2.mk R J V (actCocycle (V := V) φ (r • θ)) =
        r • H2.mk R J V (actCocycle (V := V) φ θ)
      rw [map_smul, map_smul]

@[simp, grind =]
theorem actH2_mk (φ : J ≃ₙₐ[R] J) (θ : cocycleSubmodule R J V) :
    actH2 (V := V) φ (H2.mk R J V θ) = H2.mk R J V (actCocycle (V := V) φ θ) :=
  rfl

@[simp]
theorem actH2_refl (c : H2 R J V) :
    actH2 (V := V) (NonUnitalAlgEquiv.refl R J) c = c := by
  induction c using H2.induction_on with
  | h θ =>
    rw [actH2_mk]
    congr 1

theorem actH2_trans (φ ψ : J ≃ₙₐ[R] J) (c : H2 R J V) :
    actH2 (V := V) (φ.trans ψ) c = actH2 (V := V) φ (actH2 (V := V) ψ c) := by
  induction c using H2.induction_on with
  | h θ =>
    simp only [actH2_mk]
    congr 1

@[simp]
theorem actH2_symm (φ : J ≃ₙₐ[R] J) :
    (actH2 (V := V) φ).symm = actH2 (V := V) φ.symm :=
  LinearEquiv.ext fun _ ↦ rfl

end ActH2

/-- Postcomposition of a bilinear map `θ : J →ₗ[R] J →ₗ[R] V` by `ψ : V →ₗ[R] W`. -/
def postcompBilin (ψ : V →ₗ[R] W) (θ : J →ₗ[R] J →ₗ[R] V) : J →ₗ[R] J →ₗ[R] W :=
  θ.compr₂ ψ

@[simp, grind =]
theorem postcompBilin_apply (ψ : V →ₗ[R] W) (θ : J →ₗ[R] J →ₗ[R] V) (x y : J) :
    postcompBilin ψ θ x y = ψ (θ x y) :=
  rfl

theorem postcompBilin_mem_cocycle (ψ : V →ₗ[R] W) {θ : J →ₗ[R] J →ₗ[R] V}
    (hθ : θ ∈ cocycleSubmodule R J V) :
    postcompBilin ψ θ ∈ cocycleSubmodule R J W := by
  rw [mem_cocycleSubmodule_iff, isJordanCocycle_iff] at hθ ⊢
  exact ⟨fun x y ↦ congrArg ψ (hθ.1 x y), fun x y ↦ congrArg ψ (hθ.2 x y)⟩

/-- Postcomposition of a Jordan 2-cocycle `θ ∈ Z^2(J, V)` by `ψ : V →ₗ[R] W`. -/
def postcompCocycle (ψ : V →ₗ[R] W) (θ : cocycleSubmodule R J V) : cocycleSubmodule R J W :=
  ⟨postcompBilin ψ θ.val, postcompBilin_mem_cocycle ψ θ.property⟩

@[simp]
theorem postcompCocycle_coe (ψ : V →ₗ[R] W) (θ : cocycleSubmodule R J V) :
    (postcompCocycle ψ θ : J →ₗ[R] J →ₗ[R] W) = postcompBilin ψ (θ : J →ₗ[R] J →ₗ[R] V) :=
  rfl

section Comap

variable {B : Type*} [NonUnitalNonAssocCommRing B] [Module R B]

/-- Pullback of a bilinear map `θ : J →ₗ[R] J →ₗ[R] V` along an algebra equivalence
`e : B ≃ₙₐ[R] J`. -/
def comapBilin (e : B ≃ₙₐ[R] J) (θ : J →ₗ[R] J →ₗ[R] V) : B →ₗ[R] B →ₗ[R] V :=
  θ.compl₁₂ (e : B →ₗ[R] J) (e : B →ₗ[R] J)

@[simp, grind =]
theorem comapBilin_apply (e : B ≃ₙₐ[R] J) (θ : J →ₗ[R] J →ₗ[R] V) (x y : B) :
    comapBilin e θ x y = θ (e x) (e y) :=
  rfl

theorem comapBilin_mem_cocycle (e : B ≃ₙₐ[R] J) (θ : J →ₗ[R] J →ₗ[R] V) :
    comapBilin e θ ∈ cocycleSubmodule R B V ↔ θ ∈ cocycleSubmodule R J V := by
  simp only [mem_cocycleSubmodule_iff, isJordanCocycle_iff, comapBilin_apply, map_mul]
  refine ⟨fun ⟨hs, hj⟩ ↦ ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩,
      fun ⟨hs, hj⟩ ↦ ⟨fun x y ↦ hs _ _, fun x y ↦ hj _ _⟩⟩
  · simpa using hs (e.symm x) (e.symm y)
  · simpa [map_mul] using hj (e.symm x) (e.symm y)

/-- Pullback of a Jordan 2-cocycle along `e : B ≃ₙₐ[R] J`. -/
def comapCocycle (e : B ≃ₙₐ[R] J) (θ : cocycleSubmodule R J V) : cocycleSubmodule R B V :=
  ⟨comapBilin e θ.val, (comapBilin_mem_cocycle e θ.val).mpr θ.property⟩

@[simp]
theorem comapCocycle_coe (e : B ≃ₙₐ[R] J) (θ : cocycleSubmodule R J V) :
    (comapCocycle e θ : B →ₗ[R] B →ₗ[R] V) = comapBilin e (θ : J →ₗ[R] J →ₗ[R] V) :=
  rfl

theorem annihilator_inf_cocycleRadical_comapBilin [IsScalarTower R J J] [SMulCommClass R J J]
    [IsScalarTower R B B] [SMulCommClass R B B] (e : B ≃ₙₐ[R] J) (θ : J →ₗ[R] J →ₗ[R] V) :
    NonAssocAlgebra.annihilator R B ⊓ cocycleRadical (comapBilin e θ) =
      (NonAssocAlgebra.annihilator R J ⊓ cocycleRadical θ).comap (e : B →ₗ[R] J) := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_comap, NonAssocAlgebra.mem_annihilator_iff,
    mem_cocycleRadical_iff, comapBilin_apply]
  refine ⟨fun ⟨ha, hc⟩ ↦ ⟨fun y ↦ ?_, fun y ↦ ?_⟩, fun ⟨ha, hc⟩ ↦ ⟨fun y ↦ ?_, fun y ↦ ?_⟩⟩
  · have hy := ha (e.symm y)
    refine ⟨?_, ?_⟩
    · simpa [map_mul] using congrArg e hy.1
    · simpa [map_mul] using congrArg e hy.2
  · simpa using hc (e.symm y)
  · have hy := ha (e y)
    exact ⟨e.injective (by simpa [map_mul] using hy.1),
      e.injective (by simpa [map_mul] using hy.2)⟩
  · exact hc (e y)

end Comap

namespace CentralExt

/-- Equality of cocycles induces an algebra isomorphism of central extensions. -/
def castEquiv {θ₁ θ₂ : cocycleSubmodule R J V} (h : θ₁ = θ₂) :
    CentralExt θ₁ ≃ₙₐ[R] CentralExt θ₂ :=
  h ▸ NonUnitalAlgEquiv.refl R (CentralExt θ₁)

/-- Postcomposition by `ψ : V ≃ₗ[R] W` induces `CentralExt (postcompCocycle ψ θ) ≃ₙₐ[R]
CentralExt θ`. -/
def postcompEquiv (ψ : V ≃ₗ[R] W) (θ : cocycleSubmodule R J V) :
    CentralExt (postcompCocycle (ψ : V →ₗ[R] W) θ) ≃ₙₐ[R] CentralExt θ where
  toFun p := ⟨p.base, ψ.symm p.center⟩
  invFun p := ⟨p.base, ψ p.center⟩
  left_inv p := CentralExt.ext rfl (by simp)
  right_inv p := CentralExt.ext rfl (by simp)
  map_mul' p q := CentralExt.ext rfl (by simp)
  map_add' p q := CentralExt.ext rfl (by simp)
  map_smul' r p := CentralExt.ext rfl (by simp)

/-- Transporting a central extension along `(eJ : J ≃ₙₐ[R] B, ψ : V ≃ₗ[R] W)` yields an
isomorphic central extension. -/
def equivOfEquiv {B : Type*} [NonUnitalNonAssocCommRing B] [Module R B]
    (eJ : J ≃ₙₐ[R] B) (ψ : V ≃ₗ[R] W) (θ : cocycleSubmodule R J V) :
    CentralExt (postcompCocycle (ψ : V →ₗ[R] W) (comapCocycle eJ.symm θ)) ≃ₙₐ[R]
      CentralExt θ where
  toFun p := ⟨eJ.symm p.base, ψ.symm p.center⟩
  invFun p := ⟨eJ p.base, ψ p.center⟩
  left_inv p := CentralExt.ext (by simp) (by simp)
  right_inv p := CentralExt.ext (by simp) (by simp)
  map_mul' p q := CentralExt.ext (by simp) (by simp)
  map_add' p q := CentralExt.ext (map_add eJ.symm _ _) (map_add ψ.symm _ _)
  map_smul' r p := CentralExt.ext (map_smul eJ.symm _ _) (map_smul ψ.symm _ _)

@[simp, grind =]
theorem equivOfEquiv_apply {B : Type*} [NonUnitalNonAssocCommRing B] [Module R B]
    (eJ : J ≃ₙₐ[R] B) (ψ : V ≃ₗ[R] W) (θ : cocycleSubmodule R J V)
    (p : CentralExt (postcompCocycle (ψ : V →ₗ[R] W) (comapCocycle eJ.symm θ))) :
    equivOfEquiv eJ ψ θ p = ⟨eJ.symm p.base, ψ.symm p.center⟩ :=
  rfl

@[simp, grind =]
theorem equivOfEquiv_symm_apply {B : Type*} [NonUnitalNonAssocCommRing B] [Module R B]
    (eJ : J ≃ₙₐ[R] B) (ψ : V ≃ₗ[R] W) (θ : cocycleSubmodule R J V) (p : CentralExt θ) :
    (equivOfEquiv eJ ψ θ).symm p = ⟨eJ p.base, ψ p.center⟩ :=
  rfl

end CentralExt

section RadicalEquivariance

theorem cocycleRadical_actBilin (φ : J ≃ₙₐ[R] J) (θ : J →ₗ[R] J →ₗ[R] V) :
    cocycleRadical (actBilin (V := V) φ θ) = (cocycleRadical θ).comap (φ : J →ₗ[R] J) := by
  ext x
  simp only [mem_cocycleRadical_iff, Submodule.mem_comap, actBilin_apply]
  change (∀ y : J, θ (φ x) (φ y) = 0) ↔ ∀ y : J, θ (φ x) y = 0
  exact ⟨fun h y ↦ by simpa using h (φ.symm y), fun h y ↦ h (φ y)⟩

variable [SMulCommClass R J J] [IsScalarTower R J J]

theorem annihilator_comap_aut (φ : J ≃ₙₐ[R] J) :
    (NonAssocAlgebra.annihilator R J).comap (φ : J →ₗ[R] J) = NonAssocAlgebra.annihilator R J := by
  ext x
  rw [Submodule.mem_comap, NonAssocAlgebra.mem_annihilator_iff,
    NonAssocAlgebra.mem_annihilator_iff]
  change (∀ y : J, φ x * y = 0 ∧ y * φ x = 0) ↔ ∀ y : J, x * y = 0 ∧ y * x = 0
  constructor
  · intro h y
    have hy := h (φ y)
    exact ⟨φ.injective (by rw [map_mul, map_zero]; exact hy.1),
      φ.injective (by rw [map_mul, map_zero]; exact hy.2)⟩
  · intro h y
    have hy := h (φ.symm y)
    refine ⟨?_, ?_⟩
    · simpa [map_mul] using congrArg φ hy.1
    · simpa [map_mul] using congrArg φ hy.2

variable [IsCommJordan J]

theorem classRadical_actH2 (φ : J ≃ₙₐ[R] J) (c : H2 R J V) :
    classRadical (actH2 (V := V) φ c) = (classRadical c).comap (φ : J →ₗ[R] J) := by
  induction c using H2.induction_on with
  | h θ =>
    rw [actH2_mk, classRadical_mk, classRadical_mk, actCocycle_apply_coe,
      cocycleRadical_actBilin, Submodule.comap_inf, annihilator_comap_aut]

/-- Equivariance of `subspaceRadical` under `Aut(J)`: `(φ · W)^⊥ ∩ Z(J) = φ⁻¹(W^⊥ ∩ Z(J))`. -/
theorem subspaceRadical_map_actH2 (φ : J ≃ₙₐ[R] J) (W : Submodule R (H2 R J V)) :
    subspaceRadical (W.map (actH2 (V := V) φ : H2 R J V →ₗ[R] H2 R J V)) =
      (subspaceRadical W).comap (φ : J →ₗ[R] J) := by
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [Submodule.mem_comap, mem_subspaceRadical_iff]
    intro c hc
    have hmem := mem_subspaceRadical_iff.mp hx _ (Submodule.mem_map_of_mem hc)
    rw [LinearEquiv.coe_toLinearMap, classRadical_actH2] at hmem
    exact hmem
  · intro x hx
    rw [mem_subspaceRadical_iff]
    rintro c ⟨d, hd, rfl⟩
    change x ∈ classRadical (actH2 (V := V) φ d)
    rw [classRadical_actH2, Submodule.mem_comap]
    exact mem_subspaceRadical_iff.mp hx d hd

/-- Allowable subspaces (`subspaceRadical W = ⊥`) are stable under `Aut(J)`. -/
theorem subspaceRadical_map_actH2_eq_bot (φ : J ≃ₙₐ[R] J) {W : Submodule R (H2 R J V)}
    (hW : subspaceRadical W = ⊥) :
    subspaceRadical (W.map (actH2 (V := V) φ : H2 R J V →ₗ[R] H2 R J V)) = ⊥ := by
  rw [subspaceRadical_map_actH2, hW, Submodule.comap_bot,
    LinearMap.ker_eq_bot.mpr φ.injective]

end RadicalEquivariance

end Actions

/-! ### 5. Automorphism Group of `CentralExt θ`, Nilpotency, Central Components, and Descendants -/

section AutAndNilpotency

variable {R J V : Type*} [CommRing R] [NonUnitalNonAssocCommRing J] [Module R J]
  [IsScalarTower R J J] [SMulCommClass R J J] [AddCommGroup V] [Module R V]

/-- Characterization of `Aut(CentralExt θ)` when `Z(J) ∩ θ^⊥ = ⊥`: automorphisms correspond
bijectively to triples `(α₀, ψ, φ)` with `α₀ ∈ Aut(J)`, `ψ ∈ GL(V)`, and `φ ∈ Hom_R(J, V)`
satisfying `θ (α₀ x) (α₀ y) = φ (x * y) + ψ (θ x y)`. -/
def CentralExt.autEquiv (θ : cocycleSubmodule R J V)
    (hθ : NonAssocAlgebra.annihilator R J ⊓ cocycleRadical (θ : J →ₗ[R] J →ₗ[R] V) = ⊥) :
    (CentralExt θ ≃ₙₐ[R] CentralExt θ) ≃
      { t : (J ≃ₙₐ[R] J) × (V ≃ₗ[R] V) × (J →ₗ[R] V) //
        actBilin (V := V) t.1 (θ : J →ₗ[R] J →ₗ[R] V) =
          coboundaryBilin t.2.2 + postcompBilin (t.2.1 : V →ₗ[R] V) (θ : J →ₗ[R] J →ₗ[R] V) } :=
  have hbase0 : ∀ (Φ : CentralExt θ ≃ₙₐ[R] CentralExt θ) (v : V), (Φ ⟨0, v⟩).base = 0 := by
    intro Φ v
    have hmem : (⟨0, v⟩ : CentralExt θ) ∈ NonAssocAlgebra.annihilator R (CentralExt θ) := by
      rw [CentralExt.mem_annihilator_iff]
      exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    have himg : Φ ⟨0, v⟩ ∈ NonAssocAlgebra.annihilator R (CentralExt θ) := by
      rw [← NonAssocAlgebra.annihilator_map Φ]
      exact ⟨⟨0, v⟩, hmem, rfl⟩
    rw [(CentralExt.annihilator_eq_ker_proj_iff θ).mpr hθ, NonAssocAlgebra.Ideal.mem_toSubmodule,
      NonAssocAlgebra.Ideal.mem_ker, CentralExt.proj_apply] at himg
    exact himg
  { toFun := fun Φ ↦
      let ψ : V ≃ₗ[R] V :=
        { toFun := fun v ↦ (Φ ⟨0, v⟩).center
          invFun := fun v ↦ (Φ.symm ⟨0, v⟩).center
          left_inv := fun v ↦ by
            have h0 : (⟨0, (Φ ⟨0, v⟩).center⟩ : CentralExt θ) = Φ ⟨0, v⟩ :=
              CentralExt.ext (hbase0 Φ v).symm rfl
            change (Φ.symm ⟨0, (Φ ⟨0, v⟩).center⟩).center = v
            rw [h0, Φ.symm_apply_apply]
          right_inv := fun v ↦ by
            have h0 : (⟨0, (Φ.symm ⟨0, v⟩).center⟩ : CentralExt θ) = Φ.symm ⟨0, v⟩ :=
              CentralExt.ext (hbase0 Φ.symm v).symm rfl
            change (Φ ⟨0, (Φ.symm ⟨0, v⟩).center⟩).center = v
            rw [h0, Φ.apply_symm_apply]
          map_add' := fun v₁ v₂ ↦ by
            have h0 : (⟨0, v₁ + v₂⟩ : CentralExt θ) = ⟨0, v₁⟩ + ⟨0, v₂⟩ :=
              CentralExt.ext (add_zero 0).symm rfl
            rw [h0, map_add, CentralExt.add_center]
          map_smul' := fun r v ↦ by
            have h0 : (⟨0, r • v⟩ : CentralExt θ) = r • (⟨0, v⟩ : CentralExt θ) :=
              CentralExt.ext (smul_zero r).symm rfl
            rw [h0, map_smul, CentralExt.smul_center]; rfl }
      let α₀ : J ≃ₙₐ[R] J :=
        { toFun := fun x ↦ (Φ ⟨x, 0⟩).base
          invFun := fun x ↦ (Φ.symm ⟨x, 0⟩).base
          left_inv := fun x ↦ by
            have h1 : Φ ⟨x, 0⟩ = ⟨(Φ ⟨x, 0⟩).base, 0⟩ + ⟨0, (Φ ⟨x, 0⟩).center⟩ :=
              CentralExt.ext (add_zero _).symm (zero_add _).symm
            have h2 := congrArg Φ.symm h1
            rw [Φ.symm_apply_apply, map_add] at h2
            have h3 := congrArg CentralExt.base h2
            rw [CentralExt.add_base, hbase0 Φ.symm _, add_zero] at h3
            exact h3.symm
          right_inv := fun x ↦ by
            have h1 : Φ.symm ⟨x, 0⟩ = ⟨(Φ.symm ⟨x, 0⟩).base, 0⟩ + ⟨0, (Φ.symm ⟨x, 0⟩).center⟩ :=
              CentralExt.ext (add_zero _).symm (zero_add _).symm
            have h2 := congrArg Φ h1
            rw [Φ.apply_symm_apply, map_add] at h2
            have h3 := congrArg CentralExt.base h2
            rw [CentralExt.add_base, hbase0 Φ _, add_zero] at h3
            exact h3.symm
          map_mul' := fun x y ↦ by
            have h0 : (⟨x * y, 0⟩ : CentralExt θ) =
                (⟨x, 0⟩ : CentralExt θ) * ⟨y, 0⟩ - ⟨0, (θ : J →ₗ[R] J →ₗ[R] V) x y⟩ :=
              CentralExt.ext (sub_zero _).symm (sub_self _).symm
            rw [h0, map_sub, map_mul, CentralExt.sub_base, CentralExt.mul_base, hbase0 Φ _,
              sub_zero]
          map_add' := fun x y ↦ by
            have h0 : (⟨x + y, 0⟩ : CentralExt θ) = ⟨x, 0⟩ + ⟨y, 0⟩ :=
              CentralExt.ext rfl (add_zero 0).symm
            rw [h0, map_add, CentralExt.add_base]
          map_smul' := fun r x ↦ by
            have h0 : (⟨r • x, 0⟩ : CentralExt θ) = r • (⟨x, 0⟩ : CentralExt θ) :=
              CentralExt.ext rfl (smul_zero r).symm
            rw [h0, map_smul, CentralExt.smul_base] }
      let φ : J →ₗ[R] V :=
        { toFun := fun x ↦ (Φ ⟨x, 0⟩).center
          map_add' := fun x y ↦ by
            have h0 : (⟨x + y, 0⟩ : CentralExt θ) = ⟨x, 0⟩ + ⟨y, 0⟩ :=
              CentralExt.ext rfl (add_zero 0).symm
            rw [h0, map_add, CentralExt.add_center]
          map_smul' := fun r x ↦ by
            have h0 : (⟨r • x, 0⟩ : CentralExt θ) = r • (⟨x, 0⟩ : CentralExt θ) :=
              CentralExt.ext rfl (smul_zero r).symm
            rw [h0, map_smul, CentralExt.smul_center]; rfl }
      ⟨(α₀, ψ, φ), LinearMap.ext₂ fun x y ↦ by
        have hmul := congrArg CentralExt.center (Φ.map_mul ⟨x, 0⟩ ⟨y, 0⟩)
        have hdecomp : (⟨x, 0⟩ : CentralExt θ) * ⟨y, 0⟩ =
            ⟨x * y, 0⟩ + ⟨0, (θ : J →ₗ[R] J →ₗ[R] V) x y⟩ :=
          CentralExt.ext (add_zero _).symm (zero_add _).symm
        rw [hdecomp, map_add, CentralExt.add_center] at hmul
        exact hmul.symm⟩
    invFun := fun ⟨⟨α₀, ψ, φ⟩, hrel⟩ ↦
      { toFun := fun p ↦ ⟨α₀ p.base, φ p.base + ψ p.center⟩
        invFun := fun p ↦ ⟨α₀.symm p.base, ψ.symm (p.center - φ (α₀.symm p.base))⟩
        left_inv := fun p ↦ CentralExt.ext (by simp) (by simp)
        right_inv := fun p ↦ CentralExt.ext (by simp) (by simp)
        map_mul' := fun p q ↦ by
          refine CentralExt.ext (map_mul α₀ _ _) ?_
          have he := LinearMap.congr_fun (LinearMap.congr_fun hrel p.base) q.base
          simp only [actBilin_apply, LinearMap.add_apply, coboundaryBilin_apply,
            postcompBilin_apply, LinearEquiv.coe_toLinearMap] at he
          exact he.symm
        map_add' := fun p q ↦ CentralExt.ext (map_add α₀ _ _) (by simp [map_add]; abel)
        map_smul' := fun r p ↦ CentralExt.ext (map_smul α₀ _ _) (by simp [map_smul]) }
    left_inv := fun Φ ↦ by
      ext p
      · have hsplit : p = ⟨p.base, 0⟩ + ⟨0, p.center⟩ :=
          CentralExt.ext (add_zero _).symm (zero_add _).symm
        conv_rhs => rw [hsplit, map_add]
        simp [hbase0 Φ p.center]
      · have hsplit : p = ⟨p.base, 0⟩ + ⟨0, p.center⟩ :=
          CentralExt.ext (add_zero _).symm (zero_add _).symm
        conv_rhs => rw [hsplit, map_add]
        simp
    right_inv := fun ⟨⟨α₀, ψ, φ⟩, _⟩ ↦ by
      ext x
      · rfl
      · simp
      · simp }

end AutAndNilpotency

section Nilpotency

variable {R J V : Type*} [CommRing R] [NonUnitalNonAssocCommRing J] [Module R J]
  [AddCommGroup V] [Module R V]

/-- Every central extension `CentralExt θ` of a nilpotent algebra `J` is nilpotent. -/
theorem isNilpotent_centralExt_of_isNilpotent (θ : cocycleSubmodule R J V)
    (hJ : NonAssocAlgebra.IsNilpotent R J) :
    NonAssocAlgebra.IsNilpotent R (CentralExt θ) := by
  obtain ⟨t, ht, hbot⟩ := hJ
  refine ⟨2 * t, by omega, ?_⟩
  have hbase : ∀ k : ℕ, t ≤ k → ∀ p ∈ NonAssocAlgebra.lowerPower R (CentralExt θ) k,
      p.base = 0 := by
    intro k hk p hp
    have hmap : NonAssocAlgebra.NonUnitalAlgHom.toLinearMap' R (CentralExt.proj θ) p ∈
        (NonAssocAlgebra.lowerPower R (CentralExt θ) k).map
          (NonAssocAlgebra.NonUnitalAlgHom.toLinearMap' R (CentralExt.proj θ)) := ⟨p, hp, rfl⟩
    rw [NonAssocAlgebra.lowerPower_map_of_surjective R CentralExt.proj_surjective
      (le_trans ht hk)] at hmap
    have hmem := NonAssocAlgebra.lowerPower_antitone R J ht hk hmap
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem
  rw [NonAssocAlgebra.lowerPower_eq_iSup R (CentralExt θ) (by omega), eq_bot_iff]
  refine iSup₂_le fun i hi ↦ ?_
  simp only [Finset.mem_Ico] at hi
  rw [NonAssocAlgebra.mulSubmodule_le_iff]
  intro p hp q hq
  rw [Submodule.mem_bot]
  rcases lt_or_ge i t with hit | hti
  · have hq0 : q.base = 0 := hbase (2 * t - i) (by omega) q hq
    exact CentralExt.ext (by simp [hq0]) (by simp [hq0])
  · have hp0 : p.base = 0 := hbase i hti p hp
    exact CentralExt.ext (by simp [hp0]) (by simp [hp0])

end Nilpotency

/-! ### 6. Central Components, Descendants, Coordinate Spans, and Radical Witness -/

section CentralComponentsAndDescendants

variable (R J : Type*) [CommRing R] [NonUnitalNonAssocCommRing J] [Module R J]
  [IsScalarTower R J J] [SMulCommClass R J J]

/-- `J` has a (nonzero) *central component* if `J = I₁ ⊕ I₂` as two-sided ideals with `I₂ ≠ ⊥`
and `I₂ ≤ NonAssocAlgebra.annihilator R J`. -/
def HasCentralComponent : Prop :=
  ∃ I₁ I₂ : NonAssocAlgebra.Ideal R J,
    IsCompl I₁.toSubmodule I₂.toSubmodule ∧ I₂ ≠ ⊥ ∧
      I₂.toSubmodule ≤ NonAssocAlgebra.annihilator R J

theorem hasCentralComponent_def :
    HasCentralComponent R J =
      (∃ I₁ I₂ : NonAssocAlgebra.Ideal R J,
        IsCompl I₁.toSubmodule I₂.toSubmodule ∧ I₂ ≠ ⊥ ∧
          I₂.toSubmodule ≤ NonAssocAlgebra.annihilator R J) :=
  rfl

variable {R J}

private theorem hasCentralComponent_of_equiv {A C : Type*} [NonUnitalNonAssocCommRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [NonUnitalNonAssocCommRing C]
    [Module R C] [IsScalarTower R C C] [SMulCommClass R C C] (φ : A ≃ₙₐ[R] C) :
    HasCentralComponent R A → HasCentralComponent R C := by
  rintro ⟨I₁, I₂, hcomp, hne, hann⟩
  let φH : A →ₙₐ[R] C := (φ : A →ₙₐ[R] C)
  let φL : A ≃ₗ[R] C := NonAssocAlgebra.toLinearEquiv φ
  let J₁ := I₁.mapOfSurjective (f := φH) φ.surjective
  let J₂ := I₂.mapOfSurjective (f := φH) φ.surjective
  have hlin : NonAssocAlgebra.Ideal.homToLinearMap φH = (φL : A →ₗ[R] C) := rfl
  have hcompJ : IsCompl J₁.toSubmodule J₂.toSubmodule := by
    have h1 : J₁.toSubmodule = I₁.toSubmodule.map (φL : A →ₗ[R] C) := by
      rw [← hlin]; exact NonAssocAlgebra.Ideal.toSubmodule_mapOfSurjective _ _
    have h2 : J₂.toSubmodule = I₂.toSubmodule.map (φL : A →ₗ[R] C) := by
      rw [← hlin]; exact NonAssocAlgebra.Ideal.toSubmodule_mapOfSurjective _ _
    rw [h1, h2, isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
    refine ⟨fun y hy ↦ ?_, fun y _ ↦ ?_⟩
    · rcases Submodule.mem_inf.mp hy with ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx12⟩⟩
      have hx : x₁ = x₂ := φL.injective hx12.symm
      have hbot : x₁ ∈ I₁.toSubmodule ⊓ I₂.toSubmodule := ⟨hx₁, hx ▸ hx₂⟩
      rw [hcomp.inf_eq_bot, Submodule.mem_bot] at hbot
      simp [hbot]
    · obtain ⟨x₁, hx₁, x₂, hx₂, hxsum⟩ := Submodule.mem_sup.mp
        (by rw [hcomp.sup_eq_top]; exact Submodule.mem_top : φL.symm y ∈ _)
      refine Submodule.mem_sup.mpr ⟨φL x₁, Submodule.mem_map_of_mem hx₁, φL x₂,
        Submodule.mem_map_of_mem hx₂, ?_⟩
      rw [← map_add, hxsum, φL.apply_symm_apply]
  have hneJ : J₂ ≠ ⊥ := by
    intro hbot
    apply hne
    apply NonAssocAlgebra.Ideal.toSubmodule_injective
    have h2 : J₂.toSubmodule = I₂.toSubmodule.map (φL : A →ₗ[R] C) := by
      rw [← hlin]; exact NonAssocAlgebra.Ideal.toSubmodule_mapOfSurjective _ _
    rw [hbot, NonAssocAlgebra.Ideal.toSubmodule_bot] at h2
    exact Submodule.map_eq_bot_iff.mp h2.symm
  have hannJ : J₂.toSubmodule ≤ NonAssocAlgebra.annihilator R C := by
    have h2 : J₂.toSubmodule = I₂.toSubmodule.map (φL : A →ₗ[R] C) := by
      rw [← hlin]; exact NonAssocAlgebra.Ideal.toSubmodule_mapOfSurjective _ _
    rw [h2, ← NonAssocAlgebra.annihilator_map φ]
    exact Submodule.map_mono hann
  exact ⟨J₁, J₂, hcompJ, hneJ, hannJ⟩

theorem hasCentralComponent_congr {B : Type*} [NonUnitalNonAssocCommRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] (e : J ≃ₙₐ[R] B) :
    HasCentralComponent R J ↔ HasCentralComponent R B :=
  ⟨hasCentralComponent_of_equiv e, hasCentralComponent_of_equiv e.symm⟩

/-- Over a field `K`, `J` has a nonzero central component if and only if `Z(J) ≰ J²`. -/
theorem hasCentralComponent_iff_not_annihilator_le_squareSubmodule {K : Type*} [Field K]
    {A : Type*} [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A]
    [SMulCommClass K A A] :
    HasCentralComponent K A ↔
      ¬ (NonAssocAlgebra.annihilator K A ≤ NonAssocAlgebra.squareSubmodule K A) := by
  constructor
  · rintro ⟨I₁, I₂, hcomp, hne, hann⟩ hle
    have hsq : NonAssocAlgebra.squareSubmodule K A ≤ I₁.toSubmodule := by
      rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
      intro a _ b _
      have hab : a + b ∈ I₁.toSubmodule ⊔ I₂.toSubmodule := by rw [hcomp.sup_eq_top]; trivial
      obtain ⟨a₁, ha₁, a₂, ha₂, haeq⟩ := Submodule.mem_sup.mp (by
        rw [hcomp.sup_eq_top]; exact Submodule.mem_top : a ∈ _)
      obtain ⟨b₁, hb₁, b₂, hb₂, hbeq⟩ := Submodule.mem_sup.mp (by
        rw [hcomp.sup_eq_top]; exact Submodule.mem_top : b ∈ _)
      have ha2 : a₂ ∈ NonAssocAlgebra.annihilator K A := hann ha₂
      have hb2 : b₂ ∈ NonAssocAlgebra.annihilator K A := hann hb₂
      have hmul : a * b = a₁ * b₁ := by
        rw [← haeq, ← hbeq, add_mul, mul_add, mul_add,
          (NonAssocAlgebra.mem_annihilator_iff.mp hb2 a₁).2,
          (NonAssocAlgebra.mem_annihilator_iff.mp ha2 b₁).1,
          (NonAssocAlgebra.mem_annihilator_iff.mp ha2 b₂).1]
        simp
      rw [hmul]
      exact I₁.mul_mem_right ha₁ b₁
    have hI2 : I₂ ≤ I₁ := (hann.trans hle).trans hsq
    have hbot : I₂ = ⊥ := by
      apply NonAssocAlgebra.Ideal.toSubmodule_injective
      exact eq_bot_iff.mpr (fun x hx ↦ hcomp.inf_eq_bot ▸ Submodule.mem_inf.mpr ⟨hI2 hx, hx⟩)
    exact hne hbot
  · intro hnot
    obtain ⟨z, hzann, hzsq⟩ := not_le_iff_exists_mem_notMem.mp hnot
    let S := NonAssocAlgebra.squareSubmodule K A
    have hq0 : S.mkQ z ≠ 0 := by
      intro h0
      exact hzsq ((Submodule.Quotient.mk_eq_zero S).mp h0)
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (Submodule.span K {S.mkQ z})
    let I₁Sub : Submodule K A := Q.comap S.mkQ
    have hS_le : S ≤ I₁Sub := fun x hx ↦ by
      rw [Submodule.mem_comap]
      change Submodule.Quotient.mk (p := S) x ∈ Q
      rw [(Submodule.Quotient.mk_eq_zero S).mpr hx]
      exact Q.zero_mem
    let I₁ : NonAssocAlgebra.Ideal K A := NonAssocAlgebra.Ideal.ofMulMem I₁Sub
      (fun a _ _ ↦ hS_le (NonAssocAlgebra.mul_mem_squareSubmodule a _))
      (fun _ _ a ↦ hS_le (NonAssocAlgebra.mul_mem_squareSubmodule _ a))
    let I₂ : NonAssocAlgebra.Ideal K A := NonAssocAlgebra.Ideal.ofMulMem (Submodule.span K {z})
      (fun a _ hx ↦ by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [mul_smul_comm, (NonAssocAlgebra.mem_annihilator_iff.mp hzann a).2, smul_zero]
        exact Submodule.zero_mem _)
      (fun _ hx a ↦ by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [smul_mul_assoc, (NonAssocAlgebra.mem_annihilator_iff.mp hzann a).1, smul_zero]
        exact Submodule.zero_mem _)
    have hcomp : IsCompl I₁.toSubmodule I₂.toSubmodule := by
      rw [isCompl_iff, disjoint_iff, codisjoint_iff, Submodule.eq_bot_iff, Submodule.eq_top_iff']
      refine ⟨fun x hx ↦ ?_, fun x ↦ ?_⟩
      · rcases Submodule.mem_inf.mp hx with ⟨hx1, hx2⟩
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx2
        have hqmem : r • S.mkQ z ∈ Submodule.span K {S.mkQ z} ⊓ Q := by
          refine ⟨Submodule.mem_span_singleton.mpr ⟨r, rfl⟩, ?_⟩
          have hx1' : S.mkQ (r • z) ∈ Q := hx1
          rwa [map_smul] at hx1'
        rw [hQ.inf_eq_bot, Submodule.mem_bot, smul_eq_zero] at hqmem
        rcases hqmem with rfl | hqmem'
        · simp
        · exact False.elim (hq0 hqmem')
      · have hsup : S.mkQ x ∈ Submodule.span K {S.mkQ z} ⊔ Q := by rw [hQ.sup_eq_top]; trivial
        obtain ⟨u, hu, q, hq, huq⟩ := Submodule.mem_sup.mp hsup
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
        have hdiff : x - r • z ∈ I₁.toSubmodule := by
          change S.mkQ (x - r • z) ∈ Q
          rw [map_sub, map_smul, ← huq]
          simpa using hq
        rw [← sub_add_cancel x (r • z)]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hdiff)
          (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨r, rfl⟩))
    have hne : I₂ ≠ ⊥ := by
      intro hbot
      have hz0 : z = 0 := by
        have hmem : z ∈ I₂.toSubmodule := Submodule.mem_span_singleton_self z
        rw [hbot, NonAssocAlgebra.Ideal.toSubmodule_bot, Submodule.mem_bot] at hmem
        exact hmem
      exact hzsq (hz0 ▸ S.zero_mem)
    have hann : I₂.toSubmodule ≤ NonAssocAlgebra.annihilator K A :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzann)
    exact ⟨I₁, I₂, hcomp, hne, hann⟩

end CentralComponentsAndDescendants

section Descendants

/-- `Jtilde` is a *descendant* of `J` if `Jtilde ⧸ Z(Jtilde) ≃ₙₐ[K] J` and
`Z(Jtilde) ≤ Jtilde²`. -/
def IsDescendant (K : Type*) [Field K] (J Jtilde : Type*)
    [NonUnitalNonAssocCommRing J] [Module K J]
    [NonUnitalNonAssocCommRing Jtilde] [Module K Jtilde] [IsScalarTower K Jtilde Jtilde]
    [SMulCommClass K Jtilde Jtilde] : Prop :=
  Nonempty ((Jtilde ⧸ annihilatorIdeal K Jtilde) ≃ₙₐ[K] J) ∧
    NonAssocAlgebra.annihilator K Jtilde ≤ NonAssocAlgebra.squareSubmodule K Jtilde

/-- `Jtilde` is a *step-`r` descendant* of `J` if `IsDescendant K J Jtilde` and
`finrank K (annihilator K Jtilde) = r`. -/
def IsStepDescendant (K : Type*) [Field K] (J Jtilde : Type*)
    [NonUnitalNonAssocCommRing J] [Module K J]
    [NonUnitalNonAssocCommRing Jtilde] [Module K Jtilde] [IsScalarTower K Jtilde Jtilde]
    [SMulCommClass K Jtilde Jtilde] (r : ℕ) : Prop :=
  IsDescendant K J Jtilde ∧ Module.finrank K (NonAssocAlgebra.annihilator K Jtilde) = r

/-- For `θ : cocycleSubmodule K J (Fin r → K)` with `Z(J) ∩ θ^⊥ = ⊥`, `CentralExt θ` is a
step-`r` descendant of `J` if and only if `¬ HasCentralComponent K (CentralExt θ)`. -/
theorem isStepDescendant_centralExt_iff {K J : Type*} [Field K] [NonUnitalNonAssocCommRing J]
    [Module K J] [IsScalarTower K J J] [SMulCommClass K J J] {r : ℕ}
    (θ : cocycleSubmodule K J (Fin r → K))
    (hθ : NonAssocAlgebra.annihilator K J ⊓
      cocycleRadical (θ : J →ₗ[K] J →ₗ[K] (Fin r → K)) = ⊥) :
    IsStepDescendant K J (CentralExt θ) r ↔ ¬ HasCentralComponent K (CentralExt θ) := by
  rw [hasCentralComponent_iff_not_annihilator_le_squareSubmodule, not_not]
  refine ⟨fun ⟨⟨_, hsq⟩, _⟩ ↦ hsq, fun hsq ↦ ⟨⟨⟨CentralExt.quotientAnnihilatorEquiv K θ hθ⟩,
    hsq⟩, ?_⟩⟩
  rw [CentralExt.finrank_annihilator_eq θ hθ, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

end Descendants

section CoordCocycle

variable {R J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J] [Module R J]

/-- The `i`-th coordinate cocycle `θᵢ ∈ Z^2(J, R)` of `θ ∈ Z^2(J, Fin s → R)`. -/
def coordCocycle {s : ℕ} (θ : cocycleSubmodule R J (Fin s → R)) (i : Fin s) :
    cocycleSubmodule R J R :=
  postcompCocycle (LinearMap.proj i : (Fin s → R) →ₗ[R] R) θ

@[simp, grind =]
theorem coordCocycle_apply {s : ℕ} (θ : cocycleSubmodule R J (Fin s → R)) (i : Fin s) (x y : J) :
    (coordCocycle θ i : J →ₗ[R] J →ₗ[R] R) x y = (θ : J →ₗ[R] J →ₗ[R] (Fin s → R)) x y i :=
  rfl

/-- Bundles `η : Fin s → (J →ₗ[R] J →ₗ[R] R)` into a single bilinear map
`J →ₗ[R] J →ₗ[R] (Fin s → R)`. -/
def piBilin {s : ℕ} (η : Fin s → (J →ₗ[R] J →ₗ[R] R)) : J →ₗ[R] J →ₗ[R] (Fin s → R) :=
  LinearMap.mk₂ R (fun x y i ↦ η i x y)
    (fun _ _ _ ↦ funext fun _ ↦ by simp) (fun _ _ _ ↦ funext fun _ ↦ by simp)
    (fun _ _ _ ↦ funext fun _ ↦ by simp) (fun _ _ _ ↦ funext fun _ ↦ by simp)

@[simp, grind =]
theorem piBilin_apply {s : ℕ} (η : Fin s → (J →ₗ[R] J →ₗ[R] R)) (x y : J) (i : Fin s) :
    piBilin η x y i = η i x y :=
  rfl

/-- Bundles `η : Fin s → cocycleSubmodule R J R` into `cocycleSubmodule R J (Fin s → R)`. -/
def piCocycle {s : ℕ} (η : Fin s → cocycleSubmodule R J R) :
    cocycleSubmodule R J (Fin s → R) :=
  ⟨piBilin fun i ↦ (η i : J →ₗ[R] J →ₗ[R] R), by
    rw [mem_cocycleSubmodule_iff, isJordanCocycle_iff]
    refine ⟨fun x y ↦ funext fun i ↦ ?_, fun x y ↦ funext fun i ↦ ?_⟩
    · exact (mem_cocycleSubmodule_iff.mp (η i).property).1 x y
    · exact (mem_cocycleSubmodule_iff.mp (η i).property).2 x y⟩

@[simp]
theorem coordCocycle_piCocycle {s : ℕ} (η : Fin s → cocycleSubmodule R J R) (i : Fin s) :
    coordCocycle (piCocycle η) i = η i :=
  Subtype.ext <| LinearMap.ext₂ fun _ _ ↦ rfl

@[simp]
theorem piCocycle_coordCocycle {s : ℕ} (θ : cocycleSubmodule R J (Fin s → R)) :
    piCocycle (coordCocycle θ) = θ :=
  Subtype.ext <| LinearMap.ext₂ fun _ _ ↦ funext fun _ ↦ rfl

section CoordSpan

variable [IsScalarTower R J J] [SMulCommClass R J J] [IsCommJordan J]

/-- The submodule `W_θ ≤ H2 R J R` spanned by the coordinate cohomology classes of `θ`. -/
def coordSpan {s : ℕ} (θ : cocycleSubmodule R J (Fin s → R)) : Submodule R (H2 R J R) :=
  Submodule.span R (Set.range fun i ↦ H2.mk R J R (coordCocycle θ i))

theorem coordSpan_def {s : ℕ} (θ : cocycleSubmodule R J (Fin s → R)) :
    coordSpan θ = Submodule.span R (Set.range fun i ↦ H2.mk R J R (coordCocycle θ i)) :=
  rfl

/-- `Z(J) ∩ θ^⊥ = Z(J) ∩ (coordSpan θ)^⊥`. -/
theorem annihilator_inf_cocycleRadical_eq_subspaceRadical {s : ℕ}
    (θ : cocycleSubmodule R J (Fin s → R)) :
    NonAssocAlgebra.annihilator R J ⊓ cocycleRadical (θ : J →ₗ[R] J →ₗ[R] (Fin s → R)) =
      subspaceRadical (coordSpan θ) := by
  rw [coordSpan_def, subspaceRadical_span_eq]
  congr 1
  ext x
  simp only [Submodule.mem_iInf, mem_cocycleRadical_iff, coordCocycle_apply]
  exact ⟨fun h i y ↦ congrFun (h y) i, fun h y ↦ funext fun i ↦ h i y⟩

end CoordSpan

end CoordCocycle

/-! ### 7. Sharpness Witness for Subspace vs Per-Element Radical Conditions -/

section RadicalWitness

private def witnessCocycle02 :
    cocycleSubmodule ℚ (Abelian (Fin 3 → ℚ)) ℚ :=
  ⟨LinearMap.mk₂ ℚ (fun x y ↦ x.val 0 * y.val 2 + x.val 2 * y.val 0)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring),
   ⟨fun x y ↦ by dsimp; ring, fun x y ↦ by simp⟩⟩

private theorem witnessCocycle02_apply (x y : Abelian (Fin 3 → ℚ)) :
    (witnessCocycle02 : _ →ₗ[ℚ] _ →ₗ[ℚ] ℚ) x y = x.val 0 * y.val 2 + x.val 2 * y.val 0 :=
  rfl

private def witnessCocycle12 :
    cocycleSubmodule ℚ (Abelian (Fin 3 → ℚ)) ℚ :=
  ⟨LinearMap.mk₂ ℚ (fun x y ↦ x.val 1 * y.val 2 + x.val 2 * y.val 1)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring),
   ⟨fun x y ↦ by dsimp; ring, fun x y ↦ by simp⟩⟩

private theorem witnessCocycle12_apply (x y : Abelian (Fin 3 → ℚ)) :
    (witnessCocycle12 : _ →ₗ[ℚ] _ →ₗ[ℚ] ℚ) x y = x.val 1 * y.val 2 + x.val 2 * y.val 1 :=
  rfl

/-- On the 3-dimensional abelian Jordan algebra `Abelian (Fin 3 → ℚ)`, the 2-dimensional
subspace `W = span {[θ₁], [θ₂]} ≤ H2 ℚ J ℚ` has `subspaceRadical W = ⊥`, even though every
cohomology class `c ∈ W` individually satisfies `classRadical c ≠ ⊥`. -/
theorem exists_subspaceRadical_bot_forall_classRadical_ne_bot_rat :
    ∃ (W : Submodule ℚ (H2 ℚ (Abelian (Fin 3 → ℚ)) ℚ)),
      Module.finrank ℚ W = 2 ∧ subspaceRadical W = ⊥ ∧ ∀ c ∈ W, classRadical c ≠ ⊥ := by
  let c₁ := H2.mk ℚ (Abelian (Fin 3 → ℚ)) ℚ witnessCocycle02
  let c₂ := H2.mk ℚ (Abelian (Fin 3 → ℚ)) ℚ witnessCocycle12
  let W : Submodule ℚ (H2 ℚ (Abelian (Fin 3 → ℚ)) ℚ) := Submodule.span ℚ {c₁, c₂}
  have hc_indep : LinearIndependent ℚ ![c₁, c₂] := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hcob :
        (a 0 • witnessCocycle02 + a 1 • witnessCocycle12 :
          cocycleSubmodule ℚ (Abelian (Fin 3 → ℚ)) ℚ) ∈
            coboundarySubmodule ℚ (Abelian (Fin 3 → ℚ)) ℚ := by
      rw [← H2.mk_eq_zero_iff, map_add, map_smul, map_smul]
      simpa [c₁, c₂, Fin.sum_univ_two] using ha
    rw [mem_coboundarySubmodule_iff] at hcob
    obtain ⟨f, hf⟩ := hcob
    have heval : ∀ x y : Abelian (Fin 3 → ℚ),
        a 0 * (witnessCocycle02 : _ →ₗ[ℚ] _ →ₗ[ℚ] ℚ) x y +
          a 1 * (witnessCocycle12 : _ →ₗ[ℚ] _ →ₗ[ℚ] ℚ) x y = f (x * y) := by
      intro x y
      have h := LinearMap.congr_fun (LinearMap.congr_fun hf x) y
      simpa only [Submodule.coe_add, SetLike.val_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, coboundaryBilin_apply] using h
    have h02 := heval ⟨![1, 0, 0]⟩ ⟨![0, 0, 1]⟩
    have h12 := heval ⟨![0, 1, 0]⟩ ⟨![0, 0, 1]⟩
    rw [witnessCocycle02_apply, witnessCocycle12_apply, Abelian.mul_eq_zero, map_zero] at h02 h12
    have ha0 : a 0 = 0 := by simpa using h02
    have ha1 : a 1 = 0 := by simpa using h12
    fin_cases i
    · exact ha0
    · exact ha1
  have hrange : Set.range ![c₁, c₂] = {c₁, c₂} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  have hdim : Module.finrank ℚ W = 2 := by
    rw [show W = Submodule.span ℚ (Set.range ![c₁, c₂]) by rw [hrange]]
    rw [finrank_span_eq_card hc_indep, Fintype.card_fin]
  have hrad : subspaceRadical W = ⊥ := by
    let θ := piCocycle ![witnessCocycle02, witnessCocycle12]
    have hspan : coordSpan θ = W := by
      rw [coordSpan_def]
      congr 1
      ext y
      simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
        Matrix.cons_val_zero, Matrix.cons_val_one, θ, coordCocycle_piCocycle, c₁, c₂]
      tauto
    rw [← hspan, ← annihilator_inf_cocycleRadical_eq_subspaceRadical, eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, mem_cocycleRadical_iff] at hx
    have h0 : x.val 0 = 0 := by
      have h := congrFun (hx.2 ⟨![0, 0, 1]⟩) 0
      rw [← coordCocycle_apply θ 0 x ⟨![0, 0, 1]⟩] at h
      simp only [θ, coordCocycle_piCocycle, Matrix.cons_val_zero] at h
      rw [witnessCocycle02_apply] at h
      simpa using h
    have h1 : x.val 1 = 0 := by
      have h := congrFun (hx.2 ⟨![0, 0, 1]⟩) 1
      rw [← coordCocycle_apply θ 1 x ⟨![0, 0, 1]⟩] at h
      simp only [θ, coordCocycle_piCocycle, Matrix.cons_val_one, Matrix.cons_val_zero] at h
      rw [witnessCocycle12_apply] at h
      simpa using h
    have h2 : x.val 2 = 0 := by
      have h := congrFun (hx.2 ⟨![1, 0, 0]⟩) 0
      rw [← coordCocycle_apply θ 0 x ⟨![1, 0, 0]⟩] at h
      simp only [θ, coordCocycle_piCocycle, Matrix.cons_val_zero] at h
      rw [witnessCocycle02_apply] at h
      simpa using h
    rw [Submodule.mem_bot]
    exact Abelian.ext (funext fun i ↦ by fin_cases i <;> [exact h0; exact h1; exact h2])
  refine ⟨W, hdim, hrad, fun c hc hbot ↦ ?_⟩
  rw [Submodule.mem_span_pair] at hc
  obtain ⟨a₀, a₁, rfl⟩ := hc
  let v : Abelian (Fin 3 → ℚ) := ⟨![-a₁, a₀, 0]⟩
  by_cases hv : v = 0
  · have ha0 : a₀ = 0 := congrArg (fun u : Abelian (Fin 3 → ℚ) ↦ u.val 1) hv
    have ha1 : a₁ = 0 := by
      have h := congrArg (fun u : Abelian (Fin 3 → ℚ) ↦ u.val 0) hv
      dsimp [v] at h
      exact neg_eq_zero.mp h
    have hc0 : a₀ • c₁ + a₁ • c₂ = 0 := by simp [ha0, ha1]
    rw [hc0, classRadical_zero] at hbot
    have hmem : (⟨![1, 0, 0]⟩ : Abelian (Fin 3 → ℚ)) ∈
        NonAssocAlgebra.annihilator ℚ (Abelian (Fin 3 → ℚ)) := by
      rw [NonAssocAlgebra.mem_annihilator_iff]
      intro y
      exact ⟨rfl, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h10 := congrArg (fun u : Abelian (Fin 3 → ℚ) ↦ u.val 0) hmem
    simp at h10
  · have hv_mem : v ∈ classRadical (a₀ • c₁ + a₁ • c₂) := by
      have hceq : a₀ • c₁ + a₁ • c₂ =
          H2.mk ℚ (Abelian (Fin 3 → ℚ)) ℚ (a₀ • witnessCocycle02 + a₁ • witnessCocycle12) := by
        simp [c₁, c₂]
      rw [hceq, classRadical_mk, Submodule.mem_inf, NonAssocAlgebra.mem_annihilator_iff,
        mem_cocycleRadical_iff]
      refine ⟨fun y ↦ ⟨rfl, rfl⟩, fun y ↦ ?_⟩
      rw [Submodule.coe_add, SetLike.val_smul, SetLike.val_smul, LinearMap.add_apply,
        LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        witnessCocycle02_apply, witnessCocycle12_apply]
      dsimp [v]
      ring
    rw [hbot, Submodule.mem_bot] at hv_mem
    exact hv hv_mem

end RadicalWitness

end CommJordan
