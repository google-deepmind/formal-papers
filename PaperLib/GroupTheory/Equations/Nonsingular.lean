module

public import PaperLib.Algebra.Order.LeftOrderable
public import PaperLib.GroupTheory.Equations.ExponentSum
public import PaperLib.GroupTheory.Torsion.DivisibleHull
public import PaperLib.GroupTheory.Subgroup.Variety.Quasivariety

import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.DivisibleHull

/-!
# Solvability of Nonsingular Group Equations, Local $p$-Indicability, and Howie Quasivarieties

Building on the unified exponent-sum and nonsingularity/unimodularity infrastructure of
`PaperLib.GroupTheory.Equations.ExponentSum`, this module develops solvability of systems of
equations inside a group, in arbitrary overgroups, and within classes and quasivarieties of groups:

1. **Solvability in `G`, solvability in a class, compactness, and variable reduction**:
   `TauCeti.GroupAlgGeom.IsSolvableIn` and `TauCeti.GroupAlgGeom.IsSolvableInClass` (with its
   retraction characterization), finite-subsystem compactness
   `TauCeti.GroupAlgGeom.isSolvableInOvergroup_iff_forall_finite`, and reduction to finite systems
   on `ULift.{u} (Fin n)` variables (`exists_fin_system_equiv_of_finite`,
   `isSolvableInOvergroup_of_forall_finite_fin`).
2. **Locally $p$-indicable groups**:
   `Group.IsLocallyPIndicable`, implication from `Group.IsLocallyIndicable`, converse when a group
   is locally $p$-indicable for arbitrarily large primes $p$, and positive/negative witnesses on
   `Multiplicative ℤ` and `Multiplicative (ZMod 2)`.
3. **The Howie conjecture, Howie classes, Howie quasivarieties, and Howie subclasses**:
   `TauCeti.GroupAlgGeom.HowieConjectureAt` (pointwise at a group $G$, with finite-system and
   `Fin n`-variable compactness equivalences), `TauCeti.GroupAlgGeom.HowieConjecture` (universal in
   universe `u`, equivalent to `∀ G, HowieConjectureAt G` and to `IsHowieClass (fun _ _ ↦ True)`),
   `TauCeti.GroupAlgGeom.IsHowieClass`, `TauCeti.GroupAlgGeom.IsHowieQuasivariety`,
   `TauCeti.GroupAlgGeom.howieSubClass`, and `TauCeti.GroupAlgGeom.howieFinSubClass`.
4. **Divisible abelian base case and fundamental Howie quasivarieties**:
   solvability inside any divisible commutative group via Baer splitting
   (`IsNonsingularSystem.isSolvableIn_of_isDivisible`, `howieConjectureAt_of_isDivisible`), and
   proofs that the quasivarieties of trivial groups, torsion-free abelian groups, and all abelian
   groups are Howie quasivarieties.
5. **Concrete solvability and separation witnesses**:
   solvability of Mikheenko's $3 \times 3$ system inside `Multiplicative ℚ`, the square-root
   equation $x^2 = g$ over `Multiplicative ℤ` (nonsingular, non-unimodular, unsolvable in `ℤ`,
   solvable in $\mathbb{Q}$), and the singular unsolvable conjugacy equation $x a x^{-1} = a^2$ over
   `Multiplicative (ZMod 4)`.

## Main declarations

* `TauCeti.GroupAlgGeom.IsSolvableIn`, `TauCeti.GroupAlgGeom.IsSolvableInClass`,
  `TauCeti.GroupAlgGeom.isSolvableInClass_iff_exists_retraction`,
  `TauCeti.GroupAlgGeom.isSolvableInOvergroup_iff_forall_finite`,
  `TauCeti.GroupAlgGeom.exists_fin_system_equiv_of_finite`,
  `TauCeti.GroupAlgGeom.isSolvableInOvergroup_of_forall_finite_fin`.
* `Group.IsLocallyPIndicable`, `Group.IsLocallyIndicable.isLocallyPIndicable`,
  `Group.isLocallyIndicable_of_locallyPIndicable_arbitrarily_large`.
* `TauCeti.GroupAlgGeom.HowieConjectureAt`, `TauCeti.GroupAlgGeom.HowieConjecture`,
  `TauCeti.GroupAlgGeom.howieConjectureAt_iff_forall_finite`,
  `TauCeti.GroupAlgGeom.howieConjectureAt_iff_forall_fin`,
  `TauCeti.GroupAlgGeom.howieConjecture_iff_forall_howieConjectureAt`,
  `TauCeti.GroupAlgGeom.IsHowieClass`, `TauCeti.GroupAlgGeom.IsHowieQuasivariety`,
  `TauCeti.GroupAlgGeom.howieSubClass`, `TauCeti.GroupAlgGeom.howieFinSubClass`.
* `TauCeti.GroupAlgGeom.IsNonsingularSystem.isSolvableIn_of_isDivisible`,
  `TauCeti.GroupAlgGeom.howieConjectureAt_of_isDivisible`,
  `TauCeti.GroupAlgGeom.isHowieQuasivariety_subsingleton`,
  `TauCeti.GroupAlgGeom.isHowieQuasivariety_torsionFreeAbelian`,
  `TauCeti.GroupAlgGeom.isHowieQuasivariety_mem_torsionFreeAbelian`,
  `TauCeti.GroupAlgGeom.isHowieQuasivariety_isMulCommutative`.
* `TauCeti.GroupAlgGeom.isSolvableIn_multiplicative_rat_mikheenkoWords`,
  `TauCeti.GroupAlgGeom.nonsingular_not_unimodular_sq_eq_int_witness`,
  `TauCeti.GroupAlgGeom.singular_not_isSolvableInOvergroup_conjEquationWord_zmod_four`.

## References

* Anton A. Klyachko, Mikhail A. Mikheenko, Vitaly A. Roman'kov, *Equations over solvable
  groups*, arXiv:2303.13240 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open PaperLib.AddCommGroup PaperLib.AddSubgroup

open Monoid.Coprod Subgroup

universe u

/-! ### 1. Solvability in `G`, Solvability in a Class, Compactness, and Variable Reduction -/

namespace TauCeti.GroupAlgGeom

section SolvabilityAndCompactness

/-- A system `S ⊆ GX G I` is *solvable in `G`* if `∃ v : I → G, v ∈ V (MonoidHom.id G) S`. -/
def IsSolvableIn (G : Type*) [Group G] {I : Type*} (S : Set (GX G I)) : Prop :=
  ∃ v : I → G, v ∈ V (MonoidHom.id G) S

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.IsSolvableIn`. -/
theorem isSolvableIn_def (G : Type*) [Group G] {I : Type*} (S : Set (GX G I)) :
    IsSolvableIn G S = ∃ v : I → G, v ∈ V (MonoidHom.id G) S := rfl

/-- Characterization of `TauCeti.GroupAlgGeom.IsSolvableIn`. -/
@[simp, grind =]
theorem isSolvableIn_iff {G : Type*} [Group G] {I : Type*} {S : Set (GX G I)} :
    IsSolvableIn G S ↔ ∃ v : I → G, v ∈ V (MonoidHom.id G) S := Iff.rfl

/-- `IsSolvableIn G S` is equivalent to nonemptiness of `V (MonoidHom.id G) S`. -/
theorem isSolvableIn_iff_nonempty_V {G : Type*} [Group G] {I : Type*} {S : Set (GX G I)} :
    IsSolvableIn G S ↔ (V (MonoidHom.id G) S).Nonempty := Iff.rfl

/-- Solvability in `G` passes to subsystems. -/
theorem IsSolvableIn.mono {G : Type*} [Group G] {I : Type*} {S T : Set (GX G I)} (hST : S ⊆ T)
    (hT : IsSolvableIn G T) : IsSolvableIn G S :=
  hT.imp fun _ hv ↦ V_antitone (.id G) hST hv

/-- The empty system is solvable in `G`. -/
theorem isSolvableIn_empty (G : Type*) [Group G] {I : Type*} :
    IsSolvableIn G (∅ : Set (GX G I)) := ⟨fun _ ↦ 1, by simp⟩

/-- A system solvable in `G` itself is solvable in an overgroup of `G`. -/
theorem IsSolvableIn.isSolvableInOvergroup {G I : Type u} [Group G]
    {S : Set (GX G I)} (h : IsSolvableIn G S) : IsSolvableInOvergroup S :=
  let ⟨v, hv⟩ := h
  isSolvableInOvergroup_iff.mpr ⟨G, inferInstance, .id G, v, Function.injective_id, hv⟩

/-- **Compactness of solvability in overgroups**: `S ⊆ GX G I` is solvable in an overgroup of `G`
iff every finite subsystem `S₀ ⊆ S` is solvable in an overgroup of `G`. -/
theorem isSolvableInOvergroup_iff_forall_finite {G I : Type u} [Group G] {S : Set (GX G I)} :
    IsSolvableInOvergroup S ↔ ∀ S₀ ⊆ S, S₀.Finite → IsSolvableInOvergroup S₀ := by
  refine ⟨fun hS S₀ hS₀ _ ↦ hS.mono hS₀, fun hfin ↦ ?_⟩
  rw [isSolvableInOvergroup_iff_inl_not_mem_normalClosure]; intro g hg
  let K : Subgroup (GX G I) :=
    { carrier := {w : GX G I | ∃ S₀ ⊆ S, S₀.Finite ∧ w ∈ normalClosure S₀}
      mul_mem' := fun ⟨S₁, hS₁, hf₁, ha⟩ ⟨S₂, hS₂, hf₂, hb⟩ ↦
        ⟨S₁ ∪ S₂, Set.union_subset hS₁ hS₂, hf₁.union hf₂, (normalClosure (S₁ ∪ S₂)).mul_mem
          (normalClosure_mono Set.subset_union_left ha)
          (normalClosure_mono Set.subset_union_right hb)⟩
      one_mem' := ⟨∅, Set.empty_subset S, Set.finite_empty, one_mem _⟩
      inv_mem' := fun ⟨S₀, hS₀, hf₀, ha⟩ ↦ ⟨S₀, hS₀, hf₀, inv_mem ha⟩ }
  have _ : K.Normal := ⟨fun x ⟨S₀, hS₀, hf₀, hx⟩ z ↦
    ⟨S₀, hS₀, hf₀, (inferInstance : (normalClosure S₀).Normal).conj_mem x hx z⟩⟩
  have hle : normalClosure S ≤ K := normalClosure_le_normal fun s hs ↦
    ⟨{s}, Set.singleton_subset_iff.mpr hs, Set.finite_singleton s, subset_normalClosure rfl⟩
  obtain ⟨S₀, hS₀, hf₀, hgS₀⟩ := hle hg
  exact isSolvableInOvergroup_iff_inl_not_mem_normalClosure.mp (hfin S₀ hS₀ hf₀) g hgS₀

/-- **Compactness for nonsingular systems**: if every finite nonsingular subsystem of a nonsingular
system `S` is solvable over `G`, then `S` is solvable over `G`. -/
theorem IsNonsingularSystem.isSolvableInOvergroup_of_forall_finite {G I : Type u} [Group G]
    {S : Set (GX G I)} (hS : IsNonsingularSystem S)
    (hfin : ∀ S₀ ⊆ S, S₀.Finite → IsNonsingularSystem S₀ → IsSolvableInOvergroup S₀) :
    IsSolvableInOvergroup S :=
  isSolvableInOvergroup_iff_forall_finite.mpr fun S₀ hS₀ hf₀ ↦ hfin S₀ hS₀ hf₀ (hS.mono hS₀)

/-- **Compactness for `p`-nonsingular systems**. -/
theorem IsPNonsingularSystem.isSolvableInOvergroup_of_forall_finite {G I : Type u} [Group G]
    {p : ℕ} {S : Set (GX G I)} (hS : IsPNonsingularSystem p S)
    (hfin : ∀ S₀ ⊆ S, S₀.Finite → IsPNonsingularSystem p S₀ → IsSolvableInOvergroup S₀) :
    IsSolvableInOvergroup S :=
  isSolvableInOvergroup_iff_forall_finite.mpr fun S₀ hS₀ hf₀ ↦ hfin S₀ hS₀ hf₀ (hS.mono hS₀)

/-- **Compactness for unimodular systems**. -/
theorem IsUnimodularSystem.isSolvableInOvergroup_of_forall_finite {G I : Type u} [Group G]
    {S : Set (GX G I)} (hS : IsUnimodularSystem S)
    (hfin : ∀ S₀ ⊆ S, S₀.Finite → IsUnimodularSystem S₀ → IsSolvableInOvergroup S₀) :
    IsSolvableInOvergroup S :=
  isSolvableInOvergroup_iff_forall_finite.mpr fun S₀ hS₀ hf₀ ↦ hfin S₀ hS₀ hf₀ (hS.mono hS₀)

private theorem coprodMap_free_comp {G A B C : Type*} [Group G] (f : B → C) (g : A → B) :
    (Monoid.Coprod.map (.id G) (FreeGroup.map f)).comp
        (Monoid.Coprod.map (.id G) (FreeGroup.map g)) =
      Monoid.Coprod.map (.id G) (FreeGroup.map (f ∘ g)) :=
  Monoid.Coprod.hom_ext (by ext x; simp) (FreeGroup.ext_hom _ _ fun _ ↦ by simp)

private theorem isSolvableInOvergroup_image_map_iff {G Y I : Type u} [Group G]
    (e : Y ↪ I) (T : Set (GX G Y)) :
    IsSolvableInOvergroup ((Monoid.Coprod.map (.id G) (FreeGroup.map e)) '' T) ↔
      IsSolvableInOvergroup T := by
  classical
  simp only [isSolvableInOvergroup_iff]
  refine ⟨fun ⟨H, instH, ι, v, hι, hv⟩ ↦ ⟨H, instH, ι, v ∘ e, hι, mem_V.mpr fun t ht ↦ by
      simpa [eval_map] using mem_V.mp hv _ ⟨t, ht, rfl⟩⟩,
    fun ⟨H, instH, ι, v, hι, hv⟩ ↦ ?_⟩
  let v' : I → H := fun i ↦ if h : ∃ y : Y, e y = i then v h.choose else 1
  have hcomp : v' ∘ e = v := funext fun y ↦ by
    have hex : ∃ y' : Y, e y' = e y := ⟨y, rfl⟩
    simp only [Function.comp_apply, v', dite_eq_left_of_eq_true (eq_true hex)]
    rw [e.injective hex.choose_spec]
  refine ⟨H, instH, ι, v', hι, mem_V.mpr ?_⟩
  rintro _ ⟨t, ht, rfl⟩; simp only [eval_map, MonoidHom.comp_id, hcomp]; exact mem_V.mp hv t ht

private theorem exists_finset_vars_gx_mul {G I : Type*} [Group G] {x y : GX G I}
    (hx : ∃ s : Finset I, ∃ u : GX G s,
      Monoid.Coprod.map (.id G) (FreeGroup.map Subtype.val) u = x)
    (hy : ∃ s : Finset I, ∃ u : GX G s,
      Monoid.Coprod.map (.id G) (FreeGroup.map Subtype.val) u = y) :
    ∃ s : Finset I, ∃ u : GX G s,
      Monoid.Coprod.map (.id G) (FreeGroup.map Subtype.val) u = x * y := by
  classical
  obtain ⟨s₁, u₁, hu₁⟩ := hx; obtain ⟨s₂, u₂, hu₂⟩ := hy
  refine ⟨s₁ ∪ s₂, Monoid.Coprod.map (.id G) (FreeGroup.map fun a ↦ ⟨a.val,
      Finset.mem_union_left _ a.property⟩) u₁ *
    Monoid.Coprod.map (.id G)
        (FreeGroup.map fun a ↦ ⟨a.val, Finset.mem_union_right _ a.property⟩) u₂, ?_⟩
  rw [map_mul, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply, coprodMap_free_comp,
    coprodMap_free_comp]
  exact congrArg₂ (· * ·) hu₁ hu₂

private theorem exists_finset_vars_gx_range {G I : Type*} [Group G] (w : GX G I) :
    ∃ s : Finset I, ∃ u : GX G s,
      Monoid.Coprod.map (.id G) (FreeGroup.map Subtype.val) u = w := by
  classical
  induction w using Monoid.Coprod.induction_on with
  | inl g => exact ⟨∅, inl g, by simp⟩
  | inr fw =>
    induction fw using FreeGroup.induction_on with
    | one => exact ⟨∅, 1, by simp⟩
    | of i => exact ⟨{i}, inr (FreeGroup.of ⟨i, Finset.mem_singleton_self i⟩), by simp⟩
    | inv_of i => exact ⟨{i}, (inr (FreeGroup.of ⟨i, Finset.mem_singleton_self i⟩))⁻¹, by simp⟩
    | mul _ _ ih₁ ih₂ => rw [map_mul]; exact exists_finset_vars_gx_mul ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact exists_finset_vars_gx_mul ih₁ ih₂

/-- Any finite system `S₀ ⊆ GX G I` factors through `GX G (ULift.{u} (Fin n))` via an embedding
`e : ULift.{u} (Fin n) ↪ I`. -/
theorem exists_fin_system_equiv_of_finite {G I : Type u} [Group G] {S₀ : Set (GX G I)}
    (hS₀ : S₀.Finite) :
    ∃ (n : ℕ) (e : ULift.{u} (Fin n) ↪ I) (T : Set (GX G (ULift.{u} (Fin n)))),
      T.Finite ∧ S₀ = (Monoid.Coprod.map (.id G) (FreeGroup.map e)) '' T := by
  classical
  let s_fun : S₀ → Finset I := fun w ↦ (exists_finset_vars_gx_range w.val).choose
  let _ : Fintype S₀ := hS₀.fintype
  let V₀ : Finset I := Finset.univ.biUnion s_fun
  let eqV : V₀ ≃ ULift.{u} (Fin (Fintype.card V₀)) :=
    (Fintype.equivFin V₀).trans Equiv.ulift.symm
  let e : ULift.{u} (Fin (Fintype.card V₀)) ↪ I :=
    ⟨Subtype.val ∘ eqV.symm, Subtype.val_injective.comp eqV.symm.injective⟩
  let m : GX G (ULift.{u} (Fin (Fintype.card V₀))) →* GX G I :=
    Monoid.Coprod.map (.id G) (FreeGroup.map e)
  refine ⟨Fintype.card V₀, e, m ⁻¹' S₀, hS₀.preimage (map_id_freeGroup_injective e).injOn, ?_⟩
  ext w; refine ⟨fun hw ↦ ?_, fun ⟨t, ht, htw⟩ ↦ htw ▸ ht⟩
  obtain ⟨u₀, hu₀⟩ := (exists_finset_vars_gx_range w).choose_spec
  let inc : s_fun ⟨w, hw⟩ → V₀ := fun x ↦
    ⟨x.val, Finset.mem_biUnion.mpr ⟨⟨w, hw⟩, Finset.mem_univ _, x.property⟩⟩
  let t := Monoid.Coprod.map (.id G) (FreeGroup.map (eqV ∘ inc)) u₀
  have hmt : m t = w := by
    rw [← MonoidHom.comp_apply, coprodMap_free_comp]
    have hev : e ∘ (eqV ∘ inc) = Subtype.val := by funext x; simp [e]; rfl
    rw [hev]; exact hu₀
  exact ⟨t, by simpa [Set.mem_preimage, hmt] using hw, hmt⟩

private theorem compactness_fin_aux {G : Type u} [Group G]
    (P : ∀ {X : Type u}, Set (GX G X) → Prop)
    (hmono : ∀ {X : Type u} {S T : Set (GX G X)}, S ⊆ T → P T → P S)
    (hmap : ∀ {X Y : Type u} (e : X ↪ Y) (T : Set (GX G X)),
      P ((Monoid.Coprod.map (.id G) (FreeGroup.map e)) '' T) → P T)
    (hfin : ∀ (n : ℕ) (T : Set (GX G (ULift.{u} (Fin n)))),
      T.Finite → P T → IsSolvableInOvergroup T)
    {I : Type u} {S : Set (GX G I)} (hS : P S) : IsSolvableInOvergroup S := by
  refine isSolvableInOvergroup_iff_forall_finite.mpr fun S₀ hS₀ hf₀ ↦ ?_
  obtain ⟨n, e, T, hTfin, rfl⟩ := exists_fin_system_equiv_of_finite hf₀
  exact (isSolvableInOvergroup_image_map_iff e T).mpr (hfin n T hTfin (hmap e T (hmono hS₀ hS)))

/-- Compactness for nonsingular systems reduced to finite systems on `ULift.{u} (Fin n)`. -/
theorem isSolvableInOvergroup_of_forall_finite_fin {G : Type u} [Group G]
    (hfin : ∀ (n : ℕ) (T : Set (GX G (ULift.{u} (Fin n)))),
      T.Finite → IsNonsingularSystem T → IsSolvableInOvergroup T)
    {I : Type u} {S : Set (GX G I)} (hS : IsNonsingularSystem S) : IsSolvableInOvergroup S :=
  compactness_fin_aux IsNonsingularSystem (fun h ↦ IsNonsingularSystem.mono h)
    (fun e T h ↦ (isNonsingularSystem_image_map_iff e T).mp h) hfin hS

/-- Compactness for `p`-nonsingular systems reduced to finite systems on `ULift.{u} (Fin n)`. -/
theorem isSolvableInOvergroup_of_forall_finite_fin_pNonsingular {G : Type u} [Group G] {p : ℕ}
    (hfin : ∀ (n : ℕ) (T : Set (GX G (ULift.{u} (Fin n)))),
      T.Finite → IsPNonsingularSystem p T → IsSolvableInOvergroup T)
    {I : Type u} {S : Set (GX G I)} (hS : IsPNonsingularSystem p S) : IsSolvableInOvergroup S :=
  compactness_fin_aux (IsPNonsingularSystem p) (fun h ↦ IsPNonsingularSystem.mono h)
    (fun e T h ↦ (isPNonsingularSystem_image_map_iff p e T).mp h) hfin hS

/-- Compactness for unimodular systems reduced to finite systems on `ULift.{u} (Fin n)`. -/
theorem isSolvableInOvergroup_of_forall_finite_fin_unimodular {G : Type u} [Group G]
    (hfin : ∀ (n : ℕ) (T : Set (GX G (ULift.{u} (Fin n)))),
      T.Finite → IsUnimodularSystem T → IsSolvableInOvergroup T)
    {I : Type u} {S : Set (GX G I)} (hS : IsUnimodularSystem S) : IsSolvableInOvergroup S :=
  compactness_fin_aux IsUnimodularSystem (fun h ↦ IsUnimodularSystem.mono h)
    (fun e T h ↦ (isUnimodularSystem_image_map_iff e T).mp h) hfin hS

/-- An indexed system of equations `w : I → G[X]` is *solvable in a class of groups `K`* if `G`
embeds via an injective group homomorphism `ι : G →* H` into some group `H` satisfying `K H` that
carries a simultaneous solution `v : X → H` of all `w i`. -/
def IsSolvableInClass (K : ∀ (H : Type u) [Group H], Prop) {G X I : Type u} [Group G]
    (w : I → GX G X) : Prop :=
  ∃ (H : Type u) (_ : Group H) (ι : G →* H) (v : X → H),
    K H ∧ Function.Injective ι ∧ ∀ i, eval ι v (w i) = 1

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.IsSolvableInClass`. -/
theorem isSolvableInClass_def (K : ∀ (H : Type u) [Group H], Prop) {G X I : Type u} [Group G]
    (w : I → GX G X) :
    IsSolvableInClass K w =
      ∃ (H : Type u) (_ : Group H) (ι : G →* H) (v : X → H),
        K H ∧ Function.Injective ι ∧ ∀ i, eval ι v (w i) = 1 := rfl

/-- Characterization of `TauCeti.GroupAlgGeom.IsSolvableInClass`. -/
@[simp, grind =]
theorem isSolvableInClass_iff {K : ∀ (H : Type u) [Group H], Prop} {G X I : Type u} [Group G]
    {w : I → GX G X} :
    IsSolvableInClass K w ↔
      ∃ (H : Type u) (_ : Group H) (ι : G →* H) (v : X → H),
        K H ∧ Function.Injective ι ∧ ∀ i, eval ι v (w i) = 1 := Iff.rfl

/-- Solvability in a class of groups is monotone in the target class. -/
theorem IsSolvableInClass.mono_class {K L : ∀ (H : Type u) [Group H], Prop}
    (hKL : ∀ (H : Type u) [Group H], K H → L H) {G X I : Type u} [Group G]
    {w : I → GX G X} (hw : IsSolvableInClass K w) : IsSolvableInClass L w := by
  obtain ⟨H, instH, ι, v, hKH, hι, hsol⟩ := hw
  exact ⟨H, instH, ι, v, hKL H hKH, hι, hsol⟩

/-- Solvability in a class of groups passes to any reindexed subsystem `w ∘ f`. -/
theorem IsSolvableInClass.comp {K : ∀ (H : Type u) [Group H], Prop}
    {G X I J : Type u} [Group G] {w : I → GX G X} (hw : IsSolvableInClass K w) (f : J → I) :
    IsSolvableInClass K (w ∘ f) := by
  obtain ⟨H, instH, ι, v, hKH, hι, hsol⟩ := hw
  exact ⟨H, instH, ι, v, hKH, hι, fun j ↦ hsol (f j)⟩

/-- **Retraction characterization of solvability in a class**: `w : I → G[X]` is solvable in `K`
if and only if `G` embeds into a group `H` in `K` admitting a retraction `r : H[X] →* H` of
`Monoid.Coprod.inl : H →* H[X]` whose kernel contains the pushed-forward equations `w i`. -/
theorem isSolvableInClass_iff_exists_retraction {K : ∀ (H : Type u) [Group H], Prop}
    {G X I : Type u} [Group G] {w : I → GX G X} :
    IsSolvableInClass K w ↔
      ∃ (H : Type u) (_ : Group H) (ι : G →* H) (r : GX H X →* H),
        K H ∧ Function.Injective ι ∧ r.comp Monoid.Coprod.inl = MonoidHom.id H ∧
          ∀ i, r (Monoid.Coprod.map ι (MonoidHom.id (FreeGroup X)) (w i)) = 1 := by
  constructor
  · rintro ⟨H, instH, ι, v, hKH, hι, hsol⟩
    refine ⟨H, instH, ι, eval (MonoidHom.id H) v, hKH, hι, eval_comp_inl _ _, fun i ↦ ?_⟩
    have hcomp :
        (eval (MonoidHom.id H) v).comp (Monoid.Coprod.map ι (MonoidHom.id (FreeGroup X))) =
          eval ι v :=
      hom_ext (MonoidHom.ext fun g ↦ by simp) (FreeGroup.ext_hom _ _ fun x ↦ by simp)
    exact (DFunLike.congr_fun hcomp (w i)).trans (hsol i)
  · rintro ⟨H, instH, ι, r, hKH, hι, hret, hsol⟩
    let v : X → H := fun x ↦ r (inr (FreeGroup.of x))
    refine ⟨H, instH, ι, v, hKH, hι, fun i ↦ ?_⟩
    have hr : eval (MonoidHom.id H) v = r := eval_eq_of_comp_inl hret
    have hcomp :
        r.comp (Monoid.Coprod.map ι (MonoidHom.id (FreeGroup X))) = eval ι v := by
      rw [← hr]
      exact hom_ext (MonoidHom.ext fun g ↦ by simp) (FreeGroup.ext_hom _ _ fun x ↦ by simp)
    exact (DFunLike.congr_fun hcomp (w i)).symm.trans (hsol i)

/-- Solvability of an indexed system `w : I → G[X]` in the class of all groups coincides with
`IsSolvableInOvergroup (Set.range w)`. -/
theorem isSolvableInClass_top_iff_isSolvableInOvergroup {G X I : Type u} [Group G]
    {w : I → GX G X} :
    IsSolvableInClass (fun (_ : Type u) _ ↦ True) w ↔ IsSolvableInOvergroup (Set.range w) := by
  rw [isSolvableInClass_iff, isSolvableInOvergroup_iff]
  exact ⟨fun ⟨H, instH, ι, v, _, hι, hsol⟩ ↦
      ⟨H, instH, ι, v, hι, mem_V.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ hsol i⟩,
    fun ⟨H, instH, ι, v, hι, hv⟩ ↦
      ⟨H, instH, ι, v, trivial, hι, fun i ↦ mem_V.mp hv (w i) ⟨i, rfl⟩⟩⟩

end SolvabilityAndCompactness

end TauCeti.GroupAlgGeom

/-! ### 2. Locally `p`-Indicable Groups -/

namespace Group

/-- A group `G` is *locally `p`-indicable* (`p : ℕ`) if every nontrivial finitely generated
subgroup `H ≤ G` admits a surjective homomorphism onto `Multiplicative (ZMod p)`. -/
def IsLocallyPIndicable (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → H ≠ ⊥ → ∃ f : H →* Multiplicative (ZMod p), Function.Surjective f

/-- Definitional unfolding of `Group.IsLocallyPIndicable`. -/
theorem isLocallyPIndicable_def (p : ℕ) (G : Type*) [Group G] :
    IsLocallyPIndicable p G = ∀ H : Subgroup G, H.FG → H ≠ ⊥ →
      ∃ f : H →* Multiplicative (ZMod p), Function.Surjective f := rfl

/-- Characterization of `Group.IsLocallyPIndicable`. -/
@[simp, grind =]
theorem isLocallyPIndicable_iff {p : ℕ} {G : Type*} [Group G] :
    IsLocallyPIndicable p G ↔ ∀ H : Subgroup G, H.FG → H ≠ ⊥ →
      ∃ f : H →* Multiplicative (ZMod p), Function.Surjective f := Iff.rfl

/-- Every locally indicable group is locally `p`-indicable for every `p : ℕ`. -/
theorem IsLocallyIndicable.isLocallyPIndicable {G : Type*} [Group G]
    (hG : IsLocallyIndicable G) (p : ℕ) : IsLocallyPIndicable p G := by
  intro H hHFG hH_ne; obtain ⟨f, hf⟩ := hG H hHFG hH_ne
  let π : Multiplicative ℤ →* Multiplicative (ZMod p) :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((Multiplicative.toAdd x : ℤ) : ZMod p)
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [ofAdd_add] }
  have hπ : Function.Surjective π := fun z ↦
    let ⟨n, hn⟩ := ZMod.intCast_surjective (Multiplicative.toAdd z)
    ⟨Multiplicative.ofAdd n, by simp [π, hn]⟩
  exact ⟨π.comp f, hπ.comp hf⟩

/-- If `G` is locally `p`-indicable for arbitrarily large primes `p`, then `G` is locally
indicable. -/
theorem isLocallyIndicable_of_locallyPIndicable_arbitrarily_large {G : Type*} [Group G]
    (hG : ∀ N : ℕ, ∃ p ≥ N, p.Prime ∧ IsLocallyPIndicable p G) : IsLocallyIndicable G := by
  intro H hHFG hH_ne
  have _ : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hHFG
  have _ : Group.FG (Group.Abelianization H) := QuotientGroup.fg (commutator H)
  obtain ⟨ι, j, _, _, p_i, hp_i, e_i, ⟨φ⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod (Group.Abelianization H)
  have hne : ∀ i : ι, NeZero (p_i i ^ e_i i) := fun i ↦ ⟨pow_ne_zero (e_i i) (hp_i i).ne_zero⟩
  have _ : ∀ i : ι, Finite (Multiplicative (ZMod (p_i i ^ e_i i))) := fun i ↦
    have := hne i; inferInstance
  let T := (i : ι) → Multiplicative (ZMod (p_i i ^ e_i i))
  by_cases hj : Nonempty j
  · obtain ⟨j₀⟩ := hj
    let proj : (j → Multiplicative ℤ) × T →* Multiplicative ℤ :=
      (Pi.evalMonoidHom (fun _ : j ↦ Multiplicative ℤ) j₀).comp (MonoidHom.fst _ _)
    exact ⟨(proj.comp φ.toMonoidHom).comp Group.Abelianization.of,
      (((Function.surjective_eval j₀).comp Prod.fst_surjective).comp φ.surjective).comp
        QuotientGroup.mk_surjective⟩
  · rw [not_nonempty_iff] at hj
    have _ : Finite (j → Multiplicative ℤ) := Finite.of_subsingleton
    have _ : Finite (Group.Abelianization H) := Finite.of_equiv _ φ.symm.toEquiv
    obtain ⟨p, hpN, hp, hLP⟩ := hG (Nat.card T + 1)
    obtain ⟨f, hf⟩ := hLP H hHFG hH_ne
    let f_ab : Group.Abelianization H →* Multiplicative (ZMod p) := Group.Abelianization.lift f
    have hf_ab : Function.Surjective f_ab := fun z ↦
      let ⟨x, hx⟩ := hf z; ⟨Group.Abelianization.of x, by simpa [f_ab] using hx⟩
    have _ : NeZero p := ⟨hp.ne_zero⟩
    let _ : Fintype (Group.Abelianization H) := Fintype.ofFinite _
    let _ : Fintype (Multiplicative (ZMod p)) := Fintype.ofFinite _
    have hcard_le := Fintype.card_le_of_surjective f_ab hf_ab
    have hcard_ab : Nat.card (Group.Abelianization H) = Nat.card T := by
      rw [Nat.card_congr φ.toEquiv, Nat.card_prod, Nat.card_unique, one_mul]
    have hcard_zp : Nat.card (Multiplicative (ZMod p)) = p := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_ab, hcard_zp] at hcard_le
    omega

/-- Positive witness: `Multiplicative ℤ` is locally `p`-indicable for every `p : ℕ`. -/
theorem isLocallyPIndicable_multiplicative_int (p : ℕ) :
    IsLocallyPIndicable p (Multiplicative ℤ) :=
  isLocallyIndicable_multiplicative_int.isLocallyPIndicable p

private theorem eq_top_of_ne_bot_zmod_two (H : Subgroup (Multiplicative (ZMod 2))) (hH : H ≠ ⊥) :
    H = ⊤ := by
  obtain ⟨⟨x, hxH⟩, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hH
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hx_eq : x = Multiplicative.ofAdd (1 : ZMod 2) := by
    rcases hz2 (Multiplicative.toAdd x) with h0 | h1
    · exact False.elim (hx1 (Subtype.ext (Multiplicative.toAdd.injective h0)))
    · exact Multiplicative.toAdd.injective h1
  rw [eq_top_iff]; intro y _
  rcases hz2 (Multiplicative.toAdd y) with h0 | h1
  · rw [Multiplicative.toAdd.injective h0]; exact one_mem H
  · have hy_eq : y = x := by rw [hx_eq]; exact Multiplicative.toAdd.injective h1
    rw [hy_eq]; exact hxH

/-- Positive witness: `Multiplicative (ZMod 2)` is locally `2`-indicable. -/
theorem isLocallyPIndicable_two_zmod_two : IsLocallyPIndicable 2 (Multiplicative (ZMod 2)) := by
  intro H _ hH_ne; have htop : H = ⊤ := eq_top_of_ne_bot_zmod_two H hH_ne; subst htop
  exact ⟨(Subgroup.topEquiv : (⊤ : Subgroup (Multiplicative (ZMod 2))) ≃* _).toMonoidHom,
    Subgroup.topEquiv.surjective⟩

/-- Negative witness: `Multiplicative (ZMod 2)` is not locally `3`-indicable. -/
theorem not_isLocallyPIndicable_three_zmod_two :
    ¬ IsLocallyPIndicable 3 (Multiplicative (ZMod 2)) := by
  intro h
  have hfg : (⊤ : Subgroup (Multiplicative (ZMod 2))).FG :=
    (Group.fg_iff_subgroup_fg ⊤).mp inferInstance
  obtain ⟨f, hf⟩ := h ⊤ hfg fun hbot ↦ by
    have h1 : (Multiplicative.ofAdd (1 : ZMod 2)) = 1 :=
      Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top _)
    exact (by decide : (1 : ZMod 2) ≠ 0) (Multiplicative.ofAdd.injective h1)
  let _ : Fintype (⊤ : Subgroup (Multiplicative (ZMod 2))) := Fintype.ofFinite _
  let _ : Fintype (Multiplicative (ZMod 3)) := Fintype.ofFinite _
  have hle := Fintype.card_le_of_surjective f hf
  have h3 : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
  have h2 : Nat.card (⊤ : Subgroup (Multiplicative (ZMod 2))) = 2 := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_congr Multiplicative.toAdd,
      Nat.card_eq_fintype_card, ZMod.card]
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h3, h2] at hle; omega

/-- Negative witness: `Multiplicative (ZMod 2)` is not locally indicable. -/
theorem not_isLocallyIndicable_zmod_two : ¬ IsLocallyIndicable (Multiplicative (ZMod 2)) :=
  fun h ↦ not_isLocallyPIndicable_three_zmod_two (h.isLocallyPIndicable 3)

end Group

/-! ### 3. Howie Conjecture, Howie Classes, Howie Quasivarieties, and Howie Subclasses -/

namespace TauCeti.GroupAlgGeom

section HowieDefinitions

/-- **The Howie conjecture at a group `G`**: every nonsingular system over `G : Type u` is solvable
in an overgroup of `G`. -/
def HowieConjectureAt (G : Type u) [Group G] : Prop :=
  ∀ (I : Type u) (S : Set (GX G I)), IsNonsingularSystem S → IsSolvableInOvergroup S

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.HowieConjectureAt`. -/
theorem howieConjectureAt_def (G : Type u) [Group G] :
    HowieConjectureAt G =
      ∀ (I : Type u) (S : Set (GX G I)), IsNonsingularSystem S → IsSolvableInOvergroup S := rfl

/-- Characterization of `TauCeti.GroupAlgGeom.HowieConjectureAt`. -/
@[simp, grind =]
theorem howieConjectureAt_iff {G : Type u} [Group G] :
    HowieConjectureAt G ↔
      ∀ (I : Type u) (S : Set (GX G I)), IsNonsingularSystem S → IsSolvableInOvergroup S := Iff.rfl

/-- **Compactness equivalence for `HowieConjectureAt`**: `HowieConjectureAt G` holds iff every
finite nonsingular system over `G` is solvable in an overgroup of `G`. -/
theorem howieConjectureAt_iff_forall_finite (G : Type u) [Group G] :
    HowieConjectureAt G ↔ ∀ (I : Type u) (S : Set (GX G I)),
      S.Finite → IsNonsingularSystem S → IsSolvableInOvergroup S :=
  ⟨fun h I S _ hS ↦ h I S hS, fun h I _ hS ↦
    hS.isSolvableInOvergroup_of_forall_finite fun S₀ _ hS₀ hNS₀ ↦ h I S₀ hS₀ hNS₀⟩

/-- **Finite-variable compactness equivalence for `HowieConjectureAt`**: `HowieConjectureAt G`
holds iff every finite nonsingular system in `ULift.{u} (Fin n)` variables is solvable over `G`. -/
theorem howieConjectureAt_iff_forall_fin (G : Type u) [Group G] :
    HowieConjectureAt G ↔ ∀ (n : ℕ) (S : Set (GX G (ULift.{u} (Fin n)))),
      S.Finite → IsNonsingularSystem S → IsSolvableInOvergroup S :=
  ⟨fun h _ S _ hS ↦ h _ S hS, fun h _ _ hS ↦ isSolvableInOvergroup_of_forall_finite_fin h hS⟩

/-- **The Howie Conjecture (1981)** (generalizing the Kervaire–Laudenbach conjecture): every
nonsingular system of equations over any group `G` in universe `u` is solvable in an overgroup of
`G`. -/
def HowieConjecture : Prop :=
  ∀ (G : Type u) [Group G] (X I : Type u) (w : I → GX G X),
    IsNonsingular w → IsSolvableInOvergroup (Set.range w)

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.HowieConjecture`. -/
theorem howieConjecture_def :
    HowieConjecture.{u} =
      ∀ (G : Type u) [Group G] (X I : Type u) (w : I → GX G X),
        IsNonsingular w → IsSolvableInOvergroup (Set.range w) := rfl

/-- Characterization of `TauCeti.GroupAlgGeom.HowieConjecture`. -/
@[simp, grind =]
theorem howieConjecture_iff :
    HowieConjecture.{u} ↔
      ∀ (G : Type u) [Group G] (X I : Type u) (w : I → GX G X),
        IsNonsingular w → IsSolvableInOvergroup (Set.range w) := Iff.rfl

/-- `HowieConjecture.{u}` holds if and only if `HowieConjectureAt G` holds for every group
`G : Type u`. -/
theorem howieConjecture_iff_forall_howieConjectureAt :
    HowieConjecture.{u} ↔ ∀ (G : Type u) [Group G], HowieConjectureAt G := by
  refine ⟨fun h G _ I S hS ↦ ?_, fun h G _ X I w hw ↦
    h G X (Set.range w) (isNonsingular_iff_system_and_injective.mp hw).1⟩
  simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using
    h G I S (Subtype.val : S → GX G I) hS

/-- A class `K` of groups in universe `u` is a *Howie class* if every nonsingular system of
equations over every group `G` in `K` is solvable in an overgroup belonging to `K`. -/
def IsHowieClass (K : ∀ (G : Type u) [Group G], Prop) : Prop :=
  ∀ (G : Type u) [Group G], K G →
    ∀ (X I : Type u) (w : I → GX G X), IsNonsingular w → IsSolvableInClass K w

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.IsHowieClass`. -/
theorem isHowieClass_def (K : ∀ (G : Type u) [Group G], Prop) :
    IsHowieClass K =
      ∀ (G : Type u) [Group G], K G →
        ∀ (X I : Type u) (w : I → GX G X), IsNonsingular w → IsSolvableInClass K w := rfl

/-- Characterization of `TauCeti.GroupAlgGeom.IsHowieClass`. -/
@[simp, grind =]
theorem isHowieClass_iff {K : ∀ (G : Type u) [Group G], Prop} :
    IsHowieClass K ↔
      ∀ (G : Type u) [Group G], K G →
        ∀ (X I : Type u) (w : I → GX G X), IsNonsingular w → IsSolvableInClass K w := Iff.rfl

/-- Extensionally equivalent classes of groups are simultaneously Howie classes. -/
theorem isHowieClass_congr {K L : ∀ (G : Type u) [Group G], Prop}
    (hKL : ∀ (G : Type u) [Group G], K G ↔ L G) : IsHowieClass K ↔ IsHowieClass L :=
  ⟨fun hK G _ hLG X I w hw ↦
      (hK G ((hKL G).mpr hLG) X I w hw).mono_class fun H _ hKH ↦ (hKL H).mp hKH,
    fun hL G _ hKG X I w hw ↦
      (hL G ((hKL G).mp hKG) X I w hw).mono_class fun H _ hLH ↦ (hKL H).mpr hLH⟩

/-- The Howie conjecture in universe `u` holds if and only if the class of all groups in universe
`u` is a Howie class. -/
theorem howieConjecture_iff_isHowieClass_top :
    HowieConjecture.{u} ↔ IsHowieClass (fun (_ : Type u) _ ↦ True) := by
  rw [howieConjecture_iff, isHowieClass_iff]
  exact ⟨fun h G _ _ X I w hw ↦ isSolvableInClass_top_iff_isSolvableInOvergroup.mpr (h G X I w hw),
    fun h G _ X I w hw ↦ isSolvableInClass_top_iff_isSolvableInOvergroup.mp (h G trivial X I w hw)⟩

/-- A class `K` of groups in universe `u` is a *Howie quasivariety* if it is both a quasivariety
(`PaperLib.Group.IsQuasivariety K`) and a Howie class (`IsHowieClass K`). -/
def IsHowieQuasivariety (K : ∀ (G : Type u) [Group G], Prop) : Prop :=
  PaperLib.Group.IsQuasivariety K ∧ IsHowieClass K

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.IsHowieQuasivariety`. -/
theorem isHowieQuasivariety_def (K : ∀ (G : Type u) [Group G], Prop) :
    IsHowieQuasivariety K = (PaperLib.Group.IsQuasivariety K ∧ IsHowieClass K) := rfl

/-- Characterization of `TauCeti.GroupAlgGeom.IsHowieQuasivariety`. -/
@[simp, grind =]
theorem isHowieQuasivariety_iff {K : ∀ (G : Type u) [Group G], Prop} :
    IsHowieQuasivariety K ↔ PaperLib.Group.IsQuasivariety K ∧ IsHowieClass K := Iff.rfl

/-- Extensionally equivalent classes of groups are simultaneously Howie quasivarieties. -/
theorem isHowieQuasivariety_congr {K L : ∀ (G : Type u) [Group G], Prop}
    (hKL : ∀ (G : Type u) [Group G], K G ↔ L G) :
    IsHowieQuasivariety K ↔ IsHowieQuasivariety L := by
  rw [isHowieQuasivariety_iff, isHowieQuasivariety_iff, isHowieClass_congr hKL]
  refine and_congr_left fun _ ↦ ?_
  rw [PaperLib.Group.isQuasivariety_iff, PaperLib.Group.isQuasivariety_iff]
  exact ⟨fun ⟨Q, hQ⟩ ↦ ⟨Q, fun G _ ↦ (hKL G).symm.trans (hQ G)⟩,
    fun ⟨Q, hQ⟩ ↦ ⟨Q, fun G _ ↦ (hKL G).trans (hQ G)⟩⟩

/-- The Howie subclass $\mathbf{H}(\mathcal{Q})$ of a class `Q` of groups in universe `u`: those
groups `G ∈ Q` over which every nonsingular system of equations is solvable in `Q`. -/
def howieSubClass (Q : ∀ (G : Type u) [Group G], Prop) (G : Type u) [Group G] : Prop :=
  Q G ∧ ∀ (X I : Type u) (w : I → GX G X), IsNonsingular w → IsSolvableInClass Q w

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.howieSubClass`. -/
theorem howieSubClass_def (Q : ∀ (G : Type u) [Group G], Prop) (G : Type u) [Group G] :
    howieSubClass Q G =
      (Q G ∧ ∀ (X I : Type u) (w : I → GX G X), IsNonsingular w → IsSolvableInClass Q w) := rfl

/-- Characterization of `TauCeti.GroupAlgGeom.howieSubClass`. -/
@[simp, grind =]
theorem howieSubClass_iff {Q : ∀ (G : Type u) [Group G], Prop} {G : Type u} [Group G] :
    howieSubClass Q G ↔
      Q G ∧ ∀ (X I : Type u) (w : I → GX G X), IsNonsingular w → IsSolvableInClass Q w := Iff.rfl

/-- A class `Q` of groups is a Howie class if and only if
$\mathbf{H}(\mathcal{Q}) = \mathcal{Q}$. -/
theorem isHowieClass_iff_howieSubClass_eq {Q : ∀ (G : Type u) [Group G], Prop} :
    IsHowieClass Q ↔ howieSubClass Q = Q := by
  constructor
  · intro hQ; funext G instG; exact propext ⟨fun h ↦ h.1, fun hG ↦ ⟨hG, hQ G hG⟩⟩
  · intro heq G instG hG X I w hw
    have hsub : howieSubClass Q G := by rwa [heq]
    exact hsub.2 X I w hw

/-- The finite-system Howie subclass $\mathbf{H}_{\mathrm{fin}}(\mathcal{Q})$ of a class `Q` of
groups in universe `u`: those groups `G ∈ Q` over which every finite nonsingular system of
equations is solvable in `Q`. -/
def howieFinSubClass (Q : ∀ (G : Type u) [Group G], Prop) (G : Type u) [Group G] : Prop :=
  Q G ∧ ∀ (X I : Type u) [Finite I] (w : I → GX G X), IsNonsingular w → IsSolvableInClass Q w

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.howieFinSubClass`. -/
theorem howieFinSubClass_def (Q : ∀ (G : Type u) [Group G], Prop) (G : Type u) [Group G] :
    howieFinSubClass Q G =
      (Q G ∧ ∀ (X I : Type u) [Finite I] (w : I → GX G X),
        IsNonsingular w → IsSolvableInClass Q w) := rfl

/-- Characterization of `TauCeti.GroupAlgGeom.howieFinSubClass`. -/
@[simp, grind =]
theorem howieFinSubClass_iff {Q : ∀ (G : Type u) [Group G], Prop} {G : Type u} [Group G] :
    howieFinSubClass Q G ↔
      Q G ∧ ∀ (X I : Type u) [Finite I] (w : I → GX G X),
        IsNonsingular w → IsSolvableInClass Q w := Iff.rfl

/-- Every group in $\mathbf{H}(\mathcal{Q})$ belongs to $\mathbf{H}_{\mathrm{fin}}(\mathcal{Q})$. -/
theorem howieSubClass_le_howieFinSubClass {Q : ∀ (G : Type u) [Group G], Prop}
    {G : Type u} [Group G] (h : howieSubClass Q G) : howieFinSubClass Q G :=
  ⟨h.1, fun X I _ w hw ↦ h.2 X I w hw⟩

end HowieDefinitions

/-! ### 4. Divisible Abelian Base Case and Fundamental Howie Quasivarieties -/

section DivisibleAndHowieQuasivarieties

private noncomputable def abelianProjHom {H I : Type*} [CommGroup H] :
    GX H I →* Multiplicative (Additive H × (I →₀ ℤ)) :=
  Monoid.Coprod.lift
    { toFun := fun h ↦ Multiplicative.ofAdd (Additive.ofMul h, (0 : I →₀ ℤ))
      map_one' := rfl
      map_mul' := fun x y ↦ by ext <;> simp [ofMul_mul] }
    (FreeGroup.lift fun i ↦ Multiplicative.ofAdd ((0 : Additive H), Finsupp.single i (1 : ℤ)))

private theorem abelianProjHom_snd {H I : Type*} [CommGroup H] (w : GX H I) :
    (Multiplicative.toAdd (abelianProjHom w)).2 = exponentSum w := by
  have hhom :
      (AddMonoidHom.toMultiplicative (AddMonoidHom.snd (Additive H) (I →₀ ℤ))).comp
          (abelianProjHom : GX H I →* Multiplicative (Additive H × (I →₀ ℤ))) =
        exponentSumHom :=
    Monoid.Coprod.hom_ext (by ext h; simp [abelianProjHom])
      (FreeGroup.ext_hom _ _ fun i ↦ by simp [abelianProjHom, AddMonoidHom.toMultiplicative])
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hhom w)

/-- **Abelian divisible base case**: every nonsingular system `S ⊆ GX H I` over a divisible
commutative group `H` in any variable universe `I` is solvable in `H` itself. -/
theorem IsNonsingularSystem.isSolvableIn_of_isDivisible {H I : Type*} [CommGroup H]
    [CommGroup.IsDivisible H] {S : Set (GX H I)} (hS : IsNonsingularSystem S) :
    IsSolvableIn H S := by
  classical
  let M := Additive H × (I →₀ ℤ)
  let ab : GX H I → M := fun w ↦ Multiplicative.toAdd (abelianProjHom w)
  let K : AddSubgroup M := AddSubgroup.closure (ab '' S)
  let Q := M ⧸ K
  let ι₀ : Additive H →+ Q := (QuotientAddGroup.mk' K).comp (AddMonoidHom.inl (Additive H) (I →₀ ℤ))
  have hι₀_inj : Function.Injective ι₀ := by
    rw [injective_iff_map_eq_zero]; intro h hh
    have hmem : (h, (0 : I →₀ ℤ)) ∈ K := (QuotientAddGroup.eq_zero_iff (h, 0)).mp hh
    let spanS : AddSubgroup M :=
      { carrier := {x : M | ∃ l : S →₀ ℤ, Finsupp.linearCombination ℤ (fun s : S ↦ ab s.val) l = x}
        zero_mem' := ⟨0, map_zero _⟩
        add_mem' := fun ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ ↦ ⟨l₁ + l₂, by rw [map_add, hl₁, hl₂]⟩
        neg_mem' := fun ⟨l, hl⟩ ↦ ⟨-l, by rw [map_neg, hl]⟩ }
    have hle : K ≤ spanS := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨w, hw, rfl⟩; exact ⟨Finsupp.single ⟨w, hw⟩ 1, by simp⟩
    obtain ⟨l, hl⟩ := hle hmem
    let projQ : M →+ (I →₀ ℚ) :=
      (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)).comp (AddMonoidHom.snd _ _)
    have h2 : projQ (Finsupp.linearCombination ℤ (fun s : S ↦ ab s.val) l) = 0 := by
      rw [hl]; exact map_zero projQ
    have hterm : ∀ s : S, projQ (l s • ab s.val) = (l s : ℚ) • expSumRow ℚ s.val := fun s ↦ by
      have hsnd : (AddMonoidHom.snd (Additive H) (I →₀ ℤ)) (ab s.val) = exponentSum s.val :=
        abelianProjHom_snd s.val
      rw [map_zsmul, AddMonoidHom.comp_apply, hsnd]; ext i; simp [expSumRow_def, zsmul_eq_mul]
    have hl_rat : Finsupp.linearCombination ℚ (fun s : S ↦ expSumRow ℚ s.val)
        (l.mapRange Int.cast Int.cast_zero) = 0 := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by intro; simp),
        Finsupp.sum]
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at h2
      simpa only [hterm] using h2
    have hl_zero : l.mapRange Int.cast Int.cast_zero = 0 :=
      (linearIndependent_iff.mp hS) (l.mapRange Int.cast Int.cast_zero) hl_rat
    have hl0 : l = 0 := by
      ext s; simpa [Int.cast_eq_zero] using congrArg (fun f : S →₀ ℚ ↦ f s) hl_zero
    have h1 := congrArg Prod.fst hl; rw [hl0, map_zero] at h1; exact h1.symm
  obtain ⟨r, hr⟩ := (PaperLib.AddCommGroup.IsDivisible.baer_int (Additive
    H)).extension_property_addMonoidHom
    ι₀ hι₀_inj (AddMonoidHom.id (Additive H))
  let π : GX H I →* H :=
    { toFun := fun w ↦ Additive.toMul (r (QuotientAddGroup.mk (ab w)))
      map_one' := by simp [ab]
      map_mul' := fun u v ↦ by
        simp only [ab, map_mul, toAdd_mul, QuotientAddGroup.mk_add, map_add, toMul_add] }
  have hπ_inl : π.comp inl = MonoidHom.id H := by
    ext h; exact congrArg Additive.toMul (DFunLike.congr_fun hr (Additive.ofMul h))
  refine ⟨fun i ↦ π (inr (FreeGroup.of i)), mem_V.mpr fun w hw ↦ ?_⟩
  rw [eval_eq_of_comp_inl hπ_inl]
  have hwK : ab w ∈ K := AddSubgroup.subset_closure ⟨w, hw, rfl⟩
  have hmk0 : (QuotientAddGroup.mk (ab w) : Q) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hwK
  simp [π, hmk0]

/-- Abelian divisible base case assuming `[PaperLib.AddCommGroup.IsDivisible (Additive H)]`. -/
theorem IsNonsingularSystem.isSolvableIn_of_addDivisible {H I : Type*} [CommGroup H]
    [PaperLib.AddCommGroup.IsDivisible (Additive H)] {S : Set (GX H I)} (hS : IsNonsingularSystem
      S) :
    IsSolvableIn H S :=
  let _ : CommGroup.IsDivisible H := (CommGroup.isDivisible_additive_iff H).mp ‹_›
  hS.isSolvableIn_of_isDivisible

/-- Any nonsingular system over a divisible commutative group `H` is solvable in an overgroup of
`H`. -/
theorem IsNonsingularSystem.isSolvableInOvergroup_of_isDivisible {H I : Type u} [CommGroup H]
    [CommGroup.IsDivisible H] {S : Set (GX H I)} (hS : IsNonsingularSystem S) :
    IsSolvableInOvergroup S := hS.isSolvableIn_of_isDivisible.isSolvableInOvergroup

/-- Every divisible commutative group satisfies `TauCeti.GroupAlgGeom.HowieConjectureAt`. -/
theorem howieConjectureAt_of_isDivisible (H : Type u) [CommGroup H] [CommGroup.IsDivisible H] :
    HowieConjectureAt H := fun _ _ hS ↦ hS.isSolvableInOvergroup_of_isDivisible

/-- Concrete witness: `Multiplicative ℚ` satisfies `TauCeti.GroupAlgGeom.HowieConjectureAt`. -/
theorem howieConjectureAt_multiplicative_rat : HowieConjectureAt (Multiplicative ℚ) :=
  howieConjectureAt_of_isDivisible (Multiplicative ℚ)

/-- The class of trivial (subsingleton) groups in universe `u` is a Howie class. -/
theorem isHowieClass_subsingleton :
    IsHowieClass (fun (G : Type u) [Group G] ↦ Subsingleton G) :=
  fun G instG hG _ _ _ _ ↦ ⟨G, instG, MonoidHom.id G, fun _ ↦ 1, hG, Function.injective_id,
    fun _ ↦ Subsingleton.elim _ 1⟩

/-- The class of trivial (subsingleton) groups in universe `u` is a Howie quasivariety. -/
theorem isHowieQuasivariety_subsingleton :
    IsHowieQuasivariety (fun (G : Type u) [Group G] ↦ Subsingleton G) :=
  ⟨PaperLib.Group.isQuasivariety_subsingleton, isHowieClass_subsingleton⟩

private lemma toAdd_eval_eq_const_add_linearCombination {G X D : Type*} [Group G] [AddCommGroup D]
    (ι : G →* Multiplicative D) (v : X → Multiplicative D) (u : GX G X) :
    Multiplicative.toAdd (eval ι v u) =
      Multiplicative.toAdd (eval ι (fun _ ↦ 1) u) +
        Finsupp.linearCombination ℤ (fun x ↦ Multiplicative.toAdd (v x)) (exponentSum u) := by
  let L₀ : (X →₀ ℤ) →+ D :=
    (Finsupp.linearCombination ℤ (fun x ↦ Multiplicative.toAdd (v x))).toAddMonoidHom
  let L : GX G X →* Multiplicative D := L₀.toMultiplicative.comp exponentSumHom
  have hhom : eval ι v = (eval ι (fun _ ↦ 1)) * L :=
    hom_ext (MonoidHom.ext fun g ↦ by simp [L, L₀])
      (FreeGroup.ext_hom _ _ fun x ↦ by simp [L, L₀])
  simpa [L, L₀, exponentSum_def] using congrArg Multiplicative.toAdd (DFunLike.congr_fun hhom u)

private lemma linearCombination_int_eq_linearCombination_rat {G X V : Type*} [Group G]
    [AddCommGroup V] [Module ℚ V] (v₀ : X → V) (u : GX G X) :
    Finsupp.linearCombination ℤ v₀ (exponentSum u) =
      Finsupp.linearCombination ℚ v₀ (exponentSumRat u) := by
  simp only [exponentSumRat_def, Finsupp.linearCombination_apply]
  rw [Finsupp.sum_mapRange_index (by intro _; simp)]
  simp only [Int.cast_smul_eq_zsmul]

private lemma exists_linearCombination_eq_of_isNonsingular {G X I V : Type*} [Group G]
    [AddCommGroup V] [Module ℚ V] {w : I → GX G X} (hw : IsNonsingular w) (b : I → V) :
    ∃ v₀ : X → V, ∀ i : I, Finsupp.linearCombination ℤ v₀ (exponentSum (w i)) = b i := by
  let T : (I →₀ ℚ) →ₗ[ℚ] (X →₀ ℚ) :=
    Finsupp.linearCombination ℚ (fun i ↦ exponentSumRat (w i))
  have hker : LinearMap.ker T = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun c hc ↦ linearIndependent_iff.mp (isNonsingular_iff.mp hw) c hc
  obtain ⟨S, hST⟩ := T.exists_leftInverse_of_injective hker
  let Φ : (I →₀ ℚ) →ₗ[ℚ] V := Finsupp.linearCombination ℚ b
  let ψ : (X →₀ ℚ) →ₗ[ℚ] V := Φ.comp S
  refine ⟨fun x ↦ ψ (Finsupp.single x 1), fun i ↦ ?_⟩
  rw [linearCombination_int_eq_linearCombination_rat]
  have hψ : Finsupp.linearCombination ℚ (fun x ↦ ψ (Finsupp.single x 1)) = ψ :=
    Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring (by simp)
  rw [hψ]
  have hSi : S (exponentSumRat (w i)) = Finsupp.single i 1 := by
    simpa [T] using LinearMap.congr_fun hST (Finsupp.single i 1)
  simp [ψ, Φ, hSi]

/-- Every nonsingular system of equations over a torsion-free abelian group `A` in universe `u`
admits a solution in a torsion-free abelian overgroup `A'` in the same universe (realized as
`Multiplicative (DivisibleHull (Additive A))`). -/
theorem exists_commGroup_isMulTorsionFree_solution {A X I : Type u} [CommGroup A]
    [IsMulTorsionFree A] {w : I → GX A X} (hw : IsNonsingular w) :
    ∃ (A' : Type u) (_ : CommGroup A') (_ : IsMulTorsionFree A') (ι : A →* A') (v : X → A'),
      Function.Injective ι ∧ ∀ i, eval ι v (w i) = 1 := by
  let V : Type u := DivisibleHull (Additive A)
  let ι : A →* Multiplicative V :=
    { toFun := fun a ↦ Multiplicative.ofAdd (DivisibleHull.coeAddMonoidHom (Additive A)
        (Additive.ofMul a))
      map_one' := by simp
      map_mul' := fun a b ↦ by simp }
  have hι_inj : Function.Injective ι := by
    intro a₁ a₂ h
    have hV : DivisibleHull.mk (Additive.ofMul a₁) 1 =
        DivisibleHull.mk (Additive.ofMul a₂) 1 := by
      simpa [ι, DivisibleHull.coeAddMonoidHom] using congrArg Multiplicative.toAdd h
    obtain ⟨k, hk⟩ := DivisibleHull.mk_eq_mk.mp hV
    have hpow : a₁ ^ k.val = a₂ ^ k.val := by
      simpa [one_smul, toMul_nsmul] using congrArg Additive.toMul hk
    have : HasUniqueRoots A := IsMulTorsionFree.hasUniqueRoots
    exact pow_left_injective k.ne_zero hpow
  have htfV : IsMulTorsionFree (Multiplicative V) := by
    refine ⟨fun n hn x y _ hxy ↦ ?_⟩
    have hsmul : (n : ℚ) • Multiplicative.toAdd x = (n : ℚ) • Multiplicative.toAdd y := by
      simpa [Nat.cast_smul_eq_nsmul] using congrArg Multiplicative.toAdd hxy
    have hq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    exact Multiplicative.toAdd.injective
      (by simpa [smul_smul, inv_mul_cancel₀ hq] using congrArg ((n : ℚ)⁻¹ • ·) hsmul)
  obtain ⟨v₀, hv₀⟩ := exists_linearCombination_eq_of_isNonsingular (V := V) hw
    (fun i ↦ -Multiplicative.toAdd (eval ι (fun _ ↦ 1) (w i)))
  refine ⟨Multiplicative V, inferInstance, htfV, ι, fun x ↦ Multiplicative.ofAdd (v₀ x),
    hι_inj, fun i ↦ ?_⟩
  apply Multiplicative.toAdd.injective
  rw [toAdd_eval_eq_const_add_linearCombination, toAdd_one]
  simp [hv₀ i]

/-- The class of torsion-free abelian groups in universe `u` is a Howie class. -/
theorem isHowieClass_torsionFreeAbelian :
    IsHowieClass (fun (G : Type u) [Group G] ↦ IsMulCommutative G ∧ IsMulTorsionFree G) := by
  rintro G instG ⟨hcomm, htf⟩ X I w hw
  let instCG : CommGroup G := { instG with mul_comm := hcomm.is_comm.comm }
  obtain ⟨A', instCA', htfA', ι, v, hι, hsol⟩ :=
    exists_commGroup_isMulTorsionFree_solution (A := G) hw
  exact ⟨A', inferInstance, ι, v, ⟨inferInstance, htfA'⟩, hι, hsol⟩

/-- The class of torsion-free abelian groups (`IsMulCommutative G ∧ IsMulTorsionFree G`) in
universe `u` is a Howie quasivariety. -/
theorem isHowieQuasivariety_torsionFreeAbelian :
    IsHowieQuasivariety
      (fun (G : Type u) [Group G] ↦ IsMulCommutative G ∧ IsMulTorsionFree G) := by
  refine ⟨?_, isHowieClass_torsionFreeAbelian⟩
  obtain ⟨Q, hQ⟩ :=
    PaperLib.Group.isQuasivariety_iff.mp PaperLib.Group.isQuasivariety_torsionFreeAbelian.{u}
  exact PaperLib.Group.isQuasivariety_iff.mpr ⟨Q, fun G _ ↦ and_comm.trans (hQ G)⟩

/-- The syntactic quasivariety `PaperLib.Group.Quasivariety.torsionFreeAbelian` is a Howie
quasivariety. -/
theorem isHowieQuasivariety_mem_torsionFreeAbelian :
    IsHowieQuasivariety.{u} PaperLib.Group.Quasivariety.torsionFreeAbelian.Mem := by
  refine (isHowieQuasivariety_congr fun G _ ↦ ?_).mp isHowieQuasivariety_torsionFreeAbelian
  rw [PaperLib.Group.Quasivariety.mem_torsionFreeAbelian_iff, and_comm]

/-- Every nonsingular system of equations over an arbitrary abelian group `A` in universe `u`
admits a solution in an abelian overgroup `A'` in the same universe (constructed as the quotient
of `A →₀ ℚ` by the image of the presentation kernel of `A →₀ ℤ ↠ A`). -/
theorem exists_commGroup_solution {A X I : Type u} [CommGroup A]
    {w : I → GX A X} (hw : IsNonsingular w) :
    ∃ (A' : Type u) (_ : CommGroup A') (ι : A →* A') (v : X → A'),
      Function.Injective ι ∧ ∀ i, eval ι v (w i) = 1 := by
  let Fℤ : Type u := A →₀ ℤ
  let Fℚ : Type u := A →₀ ℚ
  let j : Fℤ →+ Fℚ := Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)
  have hj_inj : Function.Injective j :=
    Finsupp.mapRange_injective (Int.cast : ℤ → ℚ) Int.cast_zero Int.cast_injective
  let q : Fℤ →+ Additive A :=
    (Finsupp.linearCombination ℤ (fun a : A ↦ Additive.ofMul a)).toAddMonoidHom
  have hq_single : ∀ a : A, q (Finsupp.single a (1 : ℤ)) = Additive.ofMul a := fun a ↦ by
    change Finsupp.linearCombination ℤ (fun a : A ↦ Additive.ofMul a) (Finsupp.single a (1 : ℤ)) = _
    rw [Finsupp.linearCombination_single, one_smul]
  have hj_single : ∀ a : A, j (Finsupp.single a (1 : ℤ)) = Finsupp.single a (1 : ℚ) := fun a ↦ by
    change (Finsupp.single a (1 : ℤ)).mapRange (Int.cast : ℤ → ℚ) Int.cast_zero = _
    rw [Finsupp.mapRange_single, Int.cast_one]
  let K : AddSubgroup Fℚ := AddSubgroup.map j q.ker
  let D : Type u := Fℚ ⧸ K
  let π : Fℚ →+ D := QuotientAddGroup.mk' K
  let ι : A →* Multiplicative D :=
    { toFun := fun a ↦ Multiplicative.ofAdd (π (Finsupp.single a (1 : ℚ)))
      map_one' := by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd, toAdd_one]
        change QuotientAddGroup.mk (Finsupp.single (1 : A) (1 : ℚ)) = (0 : D)
        rw [QuotientAddGroup.eq_zero_iff]
        refine ⟨Finsupp.single (1 : A) (1 : ℤ), ?_, hj_single 1⟩
        rw [SetLike.mem_coe, AddMonoidHom.mem_ker, hq_single, ofMul_one]
      map_mul' := fun a b ↦ by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_mul, toAdd_ofAdd, ← map_add]
        change QuotientAddGroup.mk (Finsupp.single (a * b) (1 : ℚ)) =
          QuotientAddGroup.mk (Finsupp.single a (1 : ℚ) + Finsupp.single b (1 : ℚ))
        rw [QuotientAddGroup.eq]
        refine ⟨-(Finsupp.single (a * b) (1 : ℤ)) +
            (Finsupp.single a (1 : ℤ) + Finsupp.single b (1 : ℤ)), ?_, ?_⟩
        · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_add, map_neg, map_add, hq_single,
            hq_single, hq_single, ofMul_mul, neg_add_cancel]
        · simp [map_add, map_neg, hj_single] }
  have hι_inj : Function.Injective ι := by
    refine (injective_iff_map_eq_one ι).mpr fun a ha ↦ ?_
    have hmem : Finsupp.single a (1 : ℚ) ∈ K := by
      have h0 := congrArg Multiplicative.toAdd ha
      simp only [ι, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one] at h0
      exact (QuotientAddGroup.eq_zero_iff _).mp h0
    obtain ⟨z, hz_ker, hjz⟩ := hmem
    have hz_eq : z = Finsupp.single a (1 : ℤ) := hj_inj (hjz.trans (hj_single a).symm)
    rw [hz_eq, SetLike.mem_coe, AddMonoidHom.mem_ker, hq_single] at hz_ker
    exact Additive.ofMul.injective (hz_ker.trans ofMul_one.symm)
  choose b hb using fun i : I ↦
    QuotientAddGroup.mk'_surjective K (-Multiplicative.toAdd (eval ι (fun _ ↦ 1) (w i)))
  obtain ⟨v₀, hv₀⟩ := exists_linearCombination_eq_of_isNonsingular (V := Fℚ) hw b
  refine ⟨Multiplicative D, inferInstance, ι, fun x ↦ Multiplicative.ofAdd (π (v₀ x)),
    hι_inj, fun i ↦ ?_⟩
  apply Multiplicative.toAdd.injective
  rw [toAdd_eval_eq_const_add_linearCombination, toAdd_one]
  have hπ_lin :
      Finsupp.linearCombination ℤ (fun x ↦ Multiplicative.toAdd (Multiplicative.ofAdd (π (v₀ x))))
          (exponentSum (w i)) =
        π (Finsupp.linearCombination ℤ v₀ (exponentSum (w i))) := by
    simp only [toAdd_ofAdd, Finsupp.linearCombination_apply, map_finsuppSum, map_zsmul]
  rw [hπ_lin, hv₀ i]
  have hbi : π (b i) = -Multiplicative.toAdd (eval ι (fun _ ↦ 1) (w i)) := hb i
  rw [hbi, add_neg_cancel]

/-- The class of abelian (`IsMulCommutative`) groups in universe `u` is a Howie class. -/
theorem isHowieClass_isMulCommutative :
    IsHowieClass (fun (G : Type u) [Group G] ↦ IsMulCommutative G) := by
  intro G instG hcomm X I w hw
  let instCG : CommGroup G := { instG with mul_comm := hcomm.is_comm.comm }
  obtain ⟨A', instCA', ι, v, hι, hsol⟩ := exists_commGroup_solution (A := G) hw
  exact ⟨A', inferInstance, ι, v, inferInstance, hι, hsol⟩

/-- The class of abelian (`IsMulCommutative`) groups in universe `u` is a Howie quasivariety. -/
theorem isHowieQuasivariety_isMulCommutative :
    IsHowieQuasivariety (fun (G : Type u) [Group G] ↦ IsMulCommutative G) :=
  ⟨PaperLib.Group.isQuasivariety_isMulCommutative, isHowieClass_isMulCommutative⟩

end DivisibleAndHowieQuasivarieties

/-! ### 5. Concrete Solvability, Separation, and Sharpness Witnesses -/

section Witnesses

/-- Positive solvability witness: Mikheenko's `3 × 3` system over `Multiplicative ℚ` is solvable
inside `Multiplicative ℚ`. -/
theorem isSolvableIn_multiplicative_rat_mikheenkoWords (g₁ g₂ g₃ : Multiplicative ℚ) :
    IsSolvableIn (Multiplicative ℚ) (Set.range (mikheenkoWords g₁ g₂ g₃)) :=
  (mikheenkoWords_system_properties g₁ g₂ g₃).1.isSolvableIn_of_isDivisible

/-- **Nonsingular non-unimodular separation witness**: over `Multiplicative ℤ`, the square-root
equation `x ^ 2 = g` (with generator `g = ofAdd 1`) is nonsingular, fails to be unimodular, has no
solution in `Multiplicative ℤ` itself, yet is solvable in the torsion-free abelian overgroup
`Multiplicative ℚ`. -/
theorem nonsingular_not_unimodular_sq_eq_int_witness :
    let w : GX (Multiplicative ℤ) Unit :=
      (inr (FreeGroup.of ())) ^ 2 * (inl (Multiplicative.ofAdd (1 : ℤ)))⁻¹
    IsNonsingular (fun _ : Unit ↦ w) ∧
      ¬ IsUnimodular (fun _ : Unit ↦ w) ∧
      (¬ ∃ v : Unit → Multiplicative ℤ, eval (MonoidHom.id _) v w = 1) ∧
      ∃ (ι : Multiplicative ℤ →* Multiplicative ℚ) (v : Unit → Multiplicative ℚ),
        Function.Injective ι ∧ eval ι v w = 1 := by
  intro w
  have hexp : exponentSum w () = 2 := by simp [w]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isNonsingular_unit_iff, hexp]; decide
  · rw [isUnimodular_unit_iff, hexp]; decide
  · rintro ⟨v, hv⟩
    have hadd := congrArg Multiplicative.toAdd hv
    simp only [w, map_mul, map_pow, map_inv, eval_inr_of, eval_inl, MonoidHom.id_apply,
      toAdd_mul, toAdd_pow, toAdd_inv, toAdd_ofAdd, toAdd_one, nsmul_eq_mul] at hadd
    omega
  · refine ⟨(Int.castAddHom ℚ).toMultiplicative, fun _ ↦ Multiplicative.ofAdd ((1 : ℚ) / 2),
      fun _ _ h ↦ Multiplicative.toAdd.injective
        (Int.cast_injective (congrArg Multiplicative.toAdd h)), ?_⟩
    apply Multiplicative.toAdd.injective
    simp only [w, map_mul, map_pow, map_inv, eval_inr_of, eval_inl, toAdd_mul, toAdd_pow,
      toAdd_inv, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, Nat.cast_ofNat]
    change (2 : ℚ) * (1 / 2) + -(1 : ℚ) = 0
    norm_num

/-- **Sharpness of nonsingularity in the Howie conjecture**: in `Multiplicative (ZMod 4)`, the
conjugacy equation `x a x⁻¹ = a²` (for generator `a = ofAdd 1`) has zero exponent sum, fails to be
nonsingular, and has no solution in any overgroup. -/
theorem singular_not_isSolvableInOvergroup_conjEquationWord_zmod_four :
    let w : GX (Multiplicative (ZMod 4)) PUnit.{1} :=
      conjEquationWord (Multiplicative.ofAdd (1 : ZMod 4)) (Multiplicative.ofAdd (2 : ZMod 4))
    exponentSum w = 0 ∧
      ¬ IsNonsingular (fun _ : PUnit.{1} ↦ w) ∧
      ¬ IsSolvableInOvergroup (Set.range (fun _ : PUnit.{1} ↦ w)) := by
  intro w
  refine ⟨exponentSum_conjEquationWord _ _, not_isNonsingular_conjEquationWord _ _, ?_⟩
  rw [Set.range_const]
  exact not_isSolvableInOvergroup_conjEquationWord_zmod_four

end Witnesses

end TauCeti.GroupAlgGeom
