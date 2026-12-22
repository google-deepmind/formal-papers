module

public import PaperLib.GroupTheory.GroupHomology.HopfFormula.Theorem
public import PaperLib.GroupTheory.OneRelator.Magnus
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.FreeGroup.Conjugacy.Basic
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced
import TauCeti.GroupTheory.PresentedGroup
import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality

/-!
# Torsion Element Orders, Second Integral Homology, and Free-Product Obstructions

This module establishes three structural results in one-relator group theory under standard Lean
axioms:

1. **Exact order of the root of a proper-power relator
   (Magnus–Karrass–Solitar Corollary 4.4.11)**: for every alphabet `α : Type u`, nonidentity element
   `p : FreeGroup α`, and `m ≥ 1`, the image `PresentedGroup.mk {p ^ m} p` has exact order `m`
   (`PresentedGroup.orderOf_mk_pow_eq`), hence finite order
   (`PresentedGroup.isOfFinOrder_mk_pow_of_pos`), whereas at `m = 0` it has infinite order
   (`PresentedGroup.not_isOfFinOrder_mk_pow_zero`).
2. **Cyclicity of second integral homology of one-relator groups**: for every one-relator group `G`,
   `groupHomology (Rep.trivial ℤ G ℤ) 2` is cyclic
   (`Group.isAddCyclic_groupHomology_two_of_isOneRelatorGroup`), providing an unconditional homology
   obstruction (`Group.not_isOneRelatorGroup_of_not_isAddCyclic_groupHomology_two`).
3. **Free product of genus-two closed surface groups**: letting
   `PresentedGroup.SurfaceGroupGenusTwo = ⟨a, b, c, d | [a, b][c, d]⟩`, we prove that the surface
   relator is not a proper power, so both `SurfaceGroupGenusTwo` and
   `SurfaceGroupGenusTwo ∗ SurfaceGroupGenusTwo` are torsion-free, compute
   `H₂(SurfaceGroupGenusTwo, ℤ) ≃+ ℤ` and
   `H₂(SurfaceGroupGenusTwo ∗ SurfaceGroupGenusTwo, ℤ) ≃+ ℤ × ℤ`, and conclude that
   `SurfaceGroupGenusTwo ∗ SurfaceGroupGenusTwo` is a finitely presented torsion-free group that is
   not a one-relator group.

## Main declarations

* `PresentedGroup.orderOf_mk_pow_eq`, `PresentedGroup.isOfFinOrder_mk_pow_of_pos`,
  `PresentedGroup.not_isOfFinOrder_mk_pow_zero`.
* `Group.isAddCyclic_groupHomology_two_of_isOneRelatorGroup`,
  `Group.not_isOneRelatorGroup_of_not_isAddCyclic_groupHomology_two`.
* `PresentedGroup.surfaceGenusTwoRel`, `PresentedGroup.surfaceGenusTwoRel_def`,
  `PresentedGroup.SurfaceGroupGenusTwo`, `PresentedGroup.SurfaceGroupGenusTwo_def`,
  `PresentedGroup.not_isProperPower_surfaceGenusTwoRel`,
  `PresentedGroup.isMulTorsionFree_surfaceGroupGenusTwo`,
  `PresentedGroup.isMulTorsionFree_surfaceGroupGenusTwo_coprod`.
* `groupHomology.H2SurfaceGroupGenusTwoAddEquiv`,
  `groupHomology.H2SurfaceGroupGenusTwoCoprodAddEquiv`.
* `PresentedGroup.not_isAddCyclic_H2_surfaceGroupGenusTwo_coprod`,
  `PresentedGroup.not_isOneRelatorGroup_surfaceGroupGenusTwo_coprod`,
  `PresentedGroup.isFinitelyPresented_surfaceGroupGenusTwo_coprod`.

## References

* Robert D. Gray, Nik Ruškuc, *On groups of units of special and one-relator inverse monoids*,
  arXiv:2103.02995 (2023) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory
open scoped Monoid.Coprod commutatorElement

universe u

/-! ### 1. Exact order of the root of a proper-power relator -/

namespace PresentedGroup

section OrderOfRoot

private lemma orderOf_of_isConj {G : Type*} [Group G] {x y : G} (h : IsConj x y) :
    orderOf x = orderOf y := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  exact (orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective x).symm

private lemma isConj_map {G H : Type*} [Group G] [Group H] (f : G →* H) {x y : G}
    (h : IsConj x y) : IsConj (f x) (f y) := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨f c, by simp⟩

private lemma equivOfIsConjSingleton_mk {α : Type*} {r₁ r₂ : FreeGroup α} (h : IsConj r₁ r₂)
    (v : FreeGroup α) :
    equivOfIsConjSingleton h (PresentedGroup.mk ({r₁} : Set (FreeGroup α)) v) =
      PresentedGroup.mk ({r₂} : Set (FreeGroup α)) v := by
  induction v using FreeGroup.induction_on with
  | one => simp
  | of a => exact equivOfIsConjSingleton_of h a
  | inv_of _ ih => rw [map_inv, map_inv, ih, map_inv]
  | mul _ _ ih₁ ih₂ => rw [map_mul, map_mul, ih₁, ih₂, map_mul]

private lemma orderOf_mk_pow_of_mulEquiv {α β : Type*} (e : α ≃ β) (w : FreeGroup α) (n : ℕ) :
    orderOf (PresentedGroup.mk ({w ^ n} : Set (FreeGroup α)) w) =
      orderOf (PresentedGroup.mk
        ({(FreeGroup.freeGroupCongr e w) ^ n} : Set (FreeGroup β))
        (FreeGroup.freeGroupCongr e w)) := by
  let w' := FreeGroup.freeGroupCongr e w
  let ψ : PresentedGroup ({w ^ n} : Set (FreeGroup α)) ≃*
      PresentedGroup ({w' ^ n} : Set (FreeGroup β)) :=
    (equivPresentedGroup ({w ^ n} : Set (FreeGroup α)) e).trans
      (equivOfNormalClosureEq (by
        have himg : FreeGroup.freeGroupCongr e '' ({w ^ n} : Set _) = ({w' ^ n} : Set _) := by
          simp [Set.image_singleton, w', map_pow]
        rw [himg]))
  have hψw : ψ (PresentedGroup.mk ({w ^ n} : Set (FreeGroup α)) w) =
      PresentedGroup.mk ({w' ^ n} : Set (FreeGroup β)) w' := by
    change equivOfNormalClosureEq _ (equivPresentedGroup _ e (PresentedGroup.mk _ w)) = _
    rw [equivPresentedGroup_mk, equivOfNormalClosureEq_mk]
  rw [← hψw]
  exact (orderOf_injective ψ.toMonoidHom ψ.injective _).symm

private lemma orderOf_mk_pow_of_support {α : Type u} (P : α → Prop)
    {w₀ : FreeGroup {x : α // P x}} {w : FreeGroup α} (hw : FreeGroup.map Subtype.val w₀ = w)
    (n : ℕ) :
    orderOf (PresentedGroup.mk ({w ^ n} : Set (FreeGroup α)) w) =
      orderOf (PresentedGroup.mk ({w₀ ^ n} : Set (FreeGroup {x : α // P x})) w₀) := by
  classical
  let ψsplit : PresentedGroup ({w ^ n} : Set (FreeGroup α)) ≃*
      (PresentedGroup ({w₀ ^ n} : Set (FreeGroup {x : α // P x})) ∗ FreeGroup {x : α // ¬ P x}) :=
    equivCoprodFreeGroupOfSupport P (by rw [map_pow, hw])
  have hψsplit_w : ψsplit (PresentedGroup.mk ({w ^ n} : Set (FreeGroup α)) w) =
      Monoid.Coprod.inl (PresentedGroup.mk ({w₀ ^ n} : Set _) w₀) := by
    have hcomp : ψsplit.toMonoidHom.comp
        ((PresentedGroup.mk ({w ^ n} : Set (FreeGroup α))).comp (FreeGroup.map Subtype.val)) =
        Monoid.Coprod.inl.comp (PresentedGroup.mk ({w₀ ^ n} : Set _)) := by
      apply FreeGroup.ext_hom; intro x
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, FreeGroup.map.of]
      change ψsplit (PresentedGroup.of x.val) = Monoid.Coprod.inl (PresentedGroup.of x)
      exact equivCoprodFreeGroupOfSupport_of_pos P (by rw [map_pow, hw]) x.property
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hw] using
      DFunLike.congr_fun hcomp w₀
  rw [← orderOf_injective ψsplit.toMonoidHom ψsplit.injective, MulEquiv.coe_toMonoidHom,
    hψsplit_w]
  exact orderOf_injective
    (Monoid.Coprod.inl (M := PresentedGroup ({w₀ ^ n} : Set (FreeGroup {x : α // P x})))
      (N := FreeGroup {x : α // ¬ P x}))
    Monoid.Coprod.inl_injective _

private lemma isCyclicallyReduced_of_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {w : FreeGroup α}
    (hcr : FreeGroup.IsCyclicallyReduced (FreeGroup.map f w).toWord) :
    FreeGroup.IsCyclicallyReduced w.toWord := by
  have htw : (FreeGroup.map f w).toWord = w.toWord.map (Prod.map f id) :=
    FreeGroup.toWord_map_of_injective hf w
  refine ⟨FreeGroup.isReduced_toWord, fun u hu v hv hfst ↦ ?_⟩
  have hu' : Prod.map f id u ∈ (FreeGroup.map f w).toWord.getLast? := by
    rw [htw]
    cases hL : w.toWord with
    | nil => rw [hL] at hu; simp at hu
    | cons hd tl =>
      rw [hL, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.mem_some_iff] at hu
      have hne_m : (hd :: tl).map (Prod.map f id) ≠ [] := by simp
      rw [List.getLast?_eq_some_getLast hne_m, Option.mem_some_iff, List.getLast_map hne_m, hu]
  have hv' : Prod.map f id v ∈ (FreeGroup.map f w).toWord.head? := by
    rw [htw]
    cases hL : w.toWord with
    | nil => rw [hL] at hv; simp at hv
    | cons hd tl =>
      rw [hL] at hv
      simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hv ⊢
      rw [hv]
  exact hcr.2 _ hu' _ hv' (congrArg f hfst)

private lemma orderOf_mk_pow_length_one {k : ℕ} {w : FreeGroup (Fin k)} {n : ℕ}
    (hlen : w.toWord.length = 1) :
    orderOf (PresentedGroup.mk ({w ^ n} : Set (FreeGroup (Fin k))) w) = n := by
  cases htw : w.toWord with
  | nil => rw [htw] at hlen; simp at hlen
  | cons p tl =>
    cases tl with
    | cons _ _ => rw [htw] at hlen; simp at hlen
    | nil =>
      rcases p with ⟨a₀, b₀⟩
      have hw_eq : w = if b₀ then FreeGroup.of a₀ else (FreeGroup.of a₀)⁻¹ := by
        rw [← FreeGroup.mk_toWord (x := w), htw]; cases b₀ <;> rfl
      let f : Fin k → Multiplicative (ZMod n) := fun _ ↦ Multiplicative.ofAdd (1 : ZMod n)
      have hf_w : FreeGroup.lift f w =
          if b₀ then Multiplicative.ofAdd (1 : ZMod n)
          else Multiplicative.ofAdd (-1 : ZMod n) := by
        rw [hw_eq]; cases b₀ <;> simp [f, ← ofAdd_neg]
      have hf_rel : ∀ r ∈ ({w ^ n} : Set (FreeGroup (Fin k))), FreeGroup.lift f r = 1 := by
        rintro _ rfl; rw [map_pow, hf_w]
        cases b₀ <;>
        · change Multiplicative.ofAdd (n • (_ : ZMod n)) = Multiplicative.ofAdd 0
          simp [nsmul_eq_mul]
      let φ : PresentedGroup ({w ^ n} : Set (FreeGroup (Fin k))) →* Multiplicative (ZMod n) :=
        PresentedGroup.toGroup hf_rel
      let g : PresentedGroup ({w ^ n} : Set (FreeGroup (Fin k))) :=
        PresentedGroup.mk ({w ^ n} : Set (FreeGroup (Fin k))) w
      have hw_pow : g ^ n = 1 := by
        dsimp only [g]; rw [← map_pow]; exact PresentedGroup.one_of_mem rfl
      have hord_φ : orderOf (φ g) = n := by
        have hφ_g : φ g = if b₀ then Multiplicative.ofAdd (1 : ZMod n)
            else Multiplicative.ofAdd (-1 : ZMod n) := by
          dsimp only [g, φ]; rw [PresentedGroup.toGroup_mk, hf_w]
        rw [hφ_g]
        cases b₀
        · simp only [Bool.false_eq_true, ↓reduceIte, orderOf_ofAdd_eq_addOrderOf,
            addOrderOf_neg, ZMod.addOrderOf_one]
        · simp only [↓reduceIte, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
      have hdvd₂ : n ∣ orderOf g := by have h := orderOf_map_dvd φ g; rwa [hord_φ] at h
      exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hw_pow) hdvd₂

private def liftIndexedListOrd {α : Type*} {t : α} (lo hi : {x : α // x ≠ t} → ℤ) :
    ∀ K : List (({x : α // x ≠ t} × ℤ) × Bool),
      (∀ p ∈ K, lo p.1.1 ≤ p.1.2 ∧ p.1.2 ≤ hi p.1.1) →
      FreeGroup (Σ x : {x : α // x ≠ t}, {i : ℤ // lo x ≤ i ∧ i ≤ hi x})
  | [], _ => 1
  | ((x, i), b) :: K, hK =>
      let z : Σ x : {x : α // x ≠ t}, {i : ℤ // lo x ≤ i ∧ i ≤ hi x} :=
        ⟨x, ⟨i, hK ((x, i), b) (List.mem_cons_self ..)⟩⟩
      (if b then FreeGroup.of z else (FreeGroup.of z)⁻¹) *
        liftIndexedListOrd lo hi K (fun q hq ↦ hK q (List.mem_cons_of_mem _ hq))

private lemma map_liftIndexedListOrd {α : Type*} {t : α} (lo hi : {x : α // x ≠ t} → ℤ)
    (K : List (({x : α // x ≠ t} × ℤ) × Bool))
    (hK : ∀ p ∈ K, lo p.1.1 ≤ p.1.2 ∧ p.1.2 ≤ hi p.1.1) :
    FreeGroup.map (fun z : Σ x : {x : α // x ≠ t}, {i : ℤ // lo x ≤ i ∧ i ≤ hi x} ↦
      (z.1, z.2.val)) (liftIndexedListOrd lo hi K hK) = FreeGroup.mk K := by
  induction K with
  | nil => rfl
  | cons p K ih =>
    rcases p with ⟨⟨x, i⟩, b⟩
    rw [liftIndexedListOrd, map_mul, ih]; cases b <;> rfl

/-- Given a finite indexed alphabet `Z = Σ x, [lo x, hi x]` containing all letters of `w₁` and
such that `(x₀, lo x₀)` and `(x₀, hi x₀)` occur in `wZ`, embeds `H = ⟨Z | wZ ^ n⟩` into an HNN
extension receiving a homomorphism `PresentedGroup {w ^ n} →* HNNExtension H A B φ` mapping
`mk w` to `HNNExtension.of (mk wZ)`. -/
private lemma orderOf_mk_pow_eq_of_rsHNN {k : ℕ} {w : FreeGroup (Fin k)} {n : ℕ} {t : Fin k}
    (hw0 : Multiplicative.toAdd (FreeGroup.expSum w) t = 0) (hn : 1 ≤ n)
    (lo hi : {x : Fin k // x ≠ t} → ℤ) (hle : ∀ x, lo x ≤ hi x)
    (x₀ : {x : Fin k // x ≠ t})
    (wZ : FreeGroup (Σ x : {x : Fin k // x ≠ t}, {i : ℤ // lo x ≤ i ∧ i ≤ hi x}))
    (hwZ_map : FreeGroup.map (fun z ↦ (z.1, z.2.val)) wZ = FreeGroup.rsRewrite t w)
    (hcrZ : FreeGroup.IsCyclicallyReduced wZ.toWord)
    (hz_lo : (⟨x₀, ⟨lo x₀, le_refl _, hle x₀⟩⟩ :
        Σ x : {x : Fin k // x ≠ t}, {i : ℤ // lo x ≤ i ∧ i ≤ hi x}) ∈ wZ.toWord.map Prod.fst)
    (hz_hi : (⟨x₀, ⟨hi x₀, hle x₀, le_refl _⟩⟩ :
        Σ x : {x : Fin k // x ≠ t}, {i : ℤ // lo x ≤ i ∧ i ≤ hi x}) ∈ wZ.toWord.map Prod.fst)
    (hordZ : orderOf (PresentedGroup.mk ({wZ ^ n} : Set _) wZ) = n) :
    orderOf (PresentedGroup.mk ({w ^ n} : Set (FreeGroup (Fin k))) w) = n := by
  let Z := Σ x : {x : Fin k // x ≠ t}, {i : ℤ // lo x ≤ i ∧ i ≤ hi x}
  let emb : Z → {x : Fin k // x ≠ t} × ℤ := fun z ↦ (z.1, z.2.val)
  have hcrZn : FreeGroup.IsCyclicallyReduced (wZ ^ n).toWord := by
    have hrep := hcrZ.flatten_replicate n
    have heq : FreeGroup.mk (List.replicate n wZ.toWord).flatten = wZ ^ n := by
      rw [← FreeGroup.pow_mk, FreeGroup.mk_toWord]
    rw [← heq, FreeGroup.toWord_mk, hrep.1.reduce_eq]; exact hrep
  have hmem_pow : ∀ z₀ ∈ wZ.toWord.map Prod.fst, z₀ ∈ (wZ ^ n).toWord.map Prod.fst := by
    intro z₀ hz₀
    have hrep := hcrZ.flatten_replicate n
    have heq : FreeGroup.mk (List.replicate n wZ.toWord).flatten = wZ ^ n := by
      rw [← FreeGroup.pow_mk, FreeGroup.mk_toWord]
    rw [← heq, FreeGroup.toWord_mk, hrep.1.reduce_eq]
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz₀
    exact List.mem_map.mpr
      ⟨p, List.mem_flatten.mpr ⟨wZ.toWord, List.mem_replicate.mpr ⟨by omega, rfl⟩, hp⟩, rfl⟩
  let H := PresentedGroup ({wZ ^ n} : Set (FreeGroup Z))
  let z_lo : Z := ⟨x₀, ⟨lo x₀, le_refl _, hle x₀⟩⟩
  let z_hi : Z := ⟨x₀, ⟨hi x₀, hle x₀, le_refl _⟩⟩
  let Z_A := {z : Z // z.2.val < hi z.1}
  let Z_B := {z : Z // lo z.1 < z.2.val}
  let fA : FreeGroup Z_A →* H := FreeGroup.lift fun z ↦ PresentedGroup.of z.val
  let fB : FreeGroup Z_B →* H := FreeGroup.lift fun z ↦ PresentedGroup.of z.val
  have hfA_inj : Function.Injective fA := by
    let inclA : Z_A → {z : Z // z ≠ z_hi} :=
      fun z ↦ ⟨z.val, fun h ↦ ne_of_lt z.property (by rw [h])⟩
    have hcomp : fA = (FreeGroup.lift fun z : {z : Z // z ≠ z_hi} ↦
        (PresentedGroup.of z.val : H)).comp (FreeGroup.map inclA) :=
      FreeGroup.ext_hom _ _ fun z ↦ by simp [fA, inclA]
    rw [hcomp]
    exact (magnus_freiheitssatz hcrZn (hmem_pow z_hi hz_hi)).comp
      (FreeGroup.map_injective fun _ _ h ↦
        Subtype.ext (congrArg (fun u : {z : Z // z ≠ z_hi} ↦ u.val) h))
  have hfB_inj : Function.Injective fB := by
    let inclB : Z_B → {z : Z // z ≠ z_lo} :=
      fun z ↦ ⟨z.val, fun h ↦ ne_of_gt z.property (by rw [h])⟩
    have hcomp : fB = (FreeGroup.lift fun z : {z : Z // z ≠ z_lo} ↦
        (PresentedGroup.of z.val : H)).comp (FreeGroup.map inclB) :=
      FreeGroup.ext_hom _ _ fun z ↦ by simp [fB, inclB]
    rw [hcomp]
    exact (magnus_freiheitssatz hcrZn (hmem_pow z_lo hz_lo)).comp
      (FreeGroup.map_injective fun _ _ h ↦
        Subtype.ext (congrArg (fun u : {z : Z // z ≠ z_lo} ↦ u.val) h))
  let eA : FreeGroup Z_A ≃* fA.range := MonoidHom.ofInjective hfA_inj
  let eB : FreeGroup Z_B ≃* fB.range := MonoidHom.ofInjective hfB_inj
  let σ : Z_A ≃ Z_B :=
    { toFun := fun ⟨⟨x, ⟨i, h1, h2⟩⟩, hlt⟩ ↦
        have : i < hi x := hlt
        ⟨⟨x, ⟨i + 1, by omega, by omega⟩⟩, by dsimp; omega⟩
      invFun := fun ⟨⟨x, ⟨i, h1, h2⟩⟩, hgt⟩ ↦
        have : lo x < i := hgt
        ⟨⟨x, ⟨i - 1, by omega, by omega⟩⟩, by dsimp; omega⟩
      left_inv := fun ⟨⟨x, ⟨i, _, _⟩⟩, _⟩ ↦ by ext <;> simp
      right_inv := fun ⟨⟨x, ⟨i, _, _⟩⟩, _⟩ ↦ by ext <;> simp }
  let φ : fA.range ≃* fB.range := (eA.symm.trans (FreeGroup.freeGroupCongr σ)).trans eB
  have hφ_of : ∀ (x : {x : Fin k // x ≠ t}) (i : ℤ) (h1 : lo x ≤ i) (hlt : i < hi x),
      (φ ⟨PresentedGroup.of ⟨x, ⟨i, h1, le_of_lt hlt⟩⟩,
        ⟨FreeGroup.of ⟨⟨x, ⟨i, h1, le_of_lt hlt⟩⟩, hlt⟩, by simp [fA]⟩⟩ : H) =
        PresentedGroup.of ⟨x, ⟨i + 1, by omega, by omega⟩⟩ := by
    intro x i h1 hlt
    let zA : Z_A := ⟨⟨x, ⟨i, h1, le_of_lt hlt⟩⟩, hlt⟩
    change (eB (FreeGroup.freeGroupCongr σ (eA.symm (eA (FreeGroup.of zA)))) : H) = _
    rw [eA.symm_apply_apply, FreeGroup.freeGroupCongr_apply, FreeGroup.map.of]
    change fB (FreeGroup.of (σ zA)) = _
    rw [FreeGroup.lift_apply_of]; rfl
  let fG : Fin k → HNNExtension H fA.range fB.range φ := fun a ↦
    if h : a = t then HNNExtension.t
    else HNNExtension.t ^ (-(lo ⟨a, h⟩)) *
      HNNExtension.of (PresentedGroup.of ⟨⟨a, h⟩, ⟨lo ⟨a, h⟩, le_refl _, hle ⟨a, h⟩⟩⟩) *
      HNNExtension.t ^ (lo ⟨a, h⟩)
  have hconj_HNN : ∀ z : Z,
      HNNExtension.t ^ z.2.val * fG z.1.val * (HNNExtension.t ^ z.2.val)⁻¹ =
        HNNExtension.of (PresentedGroup.of z) := by
    rintro ⟨x, ⟨i, h1, h2⟩⟩
    have hd_eq : i = lo x + ((i - lo x).toNat : ℤ) := by omega
    have hstep : ∀ (d : ℕ) (hd : lo x + (d : ℤ) ≤ hi x),
        HNNExtension.t ^ (lo x + (d : ℤ)) * fG x.val * (HNNExtension.t ^ (lo x + (d : ℤ)))⁻¹ =
          HNNExtension.of (PresentedGroup.of ⟨x, ⟨lo x + d, by omega, hd⟩⟩) := by
      intro d; induction d with
      | zero => intro _; simp only [Nat.cast_zero, add_zero, fG, x.property, ↓reduceDIte]; group
      | succ d ihd =>
        intro hd
        have hd' : lo x + (d : ℤ) < hi x := by omega
        have hrel := HNNExtension.equiv_eq_conj (φ := φ)
          ⟨PresentedGroup.of ⟨x, ⟨lo x + d, by omega, le_of_lt hd'⟩⟩,
            ⟨FreeGroup.of ⟨⟨x, ⟨lo x + d, by omega, le_of_lt hd'⟩⟩, hd'⟩, by simp [fA]⟩⟩
        have hcast : lo x + ((d + 1 : ℕ) : ℤ) = 1 + (lo x + (d : ℤ)) := by push_cast; ring
        have hcast' : lo x + (d : ℤ) + 1 = lo x + ((d + 1 : ℕ) : ℤ) := by push_cast; ring
        calc
          HNNExtension.t ^ (lo x + ((d + 1 : ℕ) : ℤ)) * fG x.val *
              (HNNExtension.t ^ (lo x + ((d + 1 : ℕ) : ℤ)))⁻¹
              = HNNExtension.t * (HNNExtension.t ^ (lo x + (d : ℤ)) * fG x.val *
                  (HNNExtension.t ^ (lo x + (d : ℤ)))⁻¹) * HNNExtension.t⁻¹ := by
                rw [hcast, zpow_add, zpow_one]; group
          _ = HNNExtension.t *
                HNNExtension.of (PresentedGroup.of ⟨x, ⟨lo x + d, by omega, le_of_lt hd'⟩⟩) *
                HNNExtension.t⁻¹ := by rw [ihd (le_of_lt hd')]
          _ = HNNExtension.of (φ ⟨PresentedGroup.of ⟨x, ⟨lo x + d, by omega, le_of_lt hd'⟩⟩,
                ⟨FreeGroup.of ⟨⟨x, ⟨lo x + d, by omega, le_of_lt hd'⟩⟩, hd'⟩, by simp [fA]⟩⟩ : H) :=
                hrel.symm
          _ = HNNExtension.of (PresentedGroup.of ⟨x, ⟨lo x + d + 1, by omega, by omega⟩⟩) := by
                rw [hφ_of x (lo x + d) (by omega) hd']
          _ = HNNExtension.of
                (PresentedGroup.of ⟨x, ⟨lo x + ((d + 1 : ℕ) : ℤ), by omega, hd⟩⟩) := by
                congr 3; exact Subtype.ext hcast'
    have hres := hstep (i - lo x).toNat (by omega)
    convert hres using 2
    · rw [← hd_eq]
    · rw [← hd_eq]
    · congr 2; exact Subtype.ext hd_eq
  have hfG_w : FreeGroup.lift fG w =
      HNNExtension.of (PresentedGroup.mk ({wZ ^ n} : Set (FreeGroup Z)) wZ) := by
    have hcomp : (FreeGroup.lift fG).comp ((FreeGroup.rsEval t).comp (FreeGroup.map emb)) =
        HNNExtension.of.comp (PresentedGroup.mk ({wZ ^ n} : Set (FreeGroup Z))) := by
      apply FreeGroup.ext_hom; intro z
      change FreeGroup.lift fG (FreeGroup.rsEval t (FreeGroup.map emb (FreeGroup.of z))) =
        HNNExtension.of (PresentedGroup.of z)
      rw [FreeGroup.map.of]; dsimp only [emb]
      rw [FreeGroup.rsEval_of, map_mul, map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of,
        FreeGroup.lift_apply_of, show fG t = HNNExtension.t by simp [fG]]
      exact hconj_HNN z
    have hw_eq : FreeGroup.rsEval t (FreeGroup.map emb wZ) = w := by
      rw [hwZ_map, FreeGroup.rsEval_rsRewrite_of_expSum_eq_zero t hw0]
    rw [← hw_eq, ← MonoidHom.comp_apply (FreeGroup.rsEval t),
      ← MonoidHom.comp_apply (FreeGroup.lift fG), hcomp, MonoidHom.comp_apply]
  have hfG_rel : ∀ r ∈ ({w ^ n} : Set (FreeGroup (Fin k))), FreeGroup.lift fG r = 1 := by
    rintro _ rfl
    rw [map_pow, hfG_w, ← map_pow, ← map_pow, PresentedGroup.one_of_mem rfl, map_one]
  let toHNN := PresentedGroup.toGroup hfG_rel
  let g : PresentedGroup ({w ^ n} : Set (FreeGroup (Fin k))) :=
    PresentedGroup.mk ({w ^ n} : Set (FreeGroup (Fin k))) w
  have hw_pow : g ^ n = 1 := by
    dsimp only [g]; rw [← map_pow]; exact PresentedGroup.one_of_mem rfl
  have hord_img : orderOf (toHNN g) = n := by
    have hto : toHNN g = HNNExtension.of (PresentedGroup.mk ({wZ ^ n} : Set (FreeGroup Z)) wZ) := by
      dsimp only [g, toHNN]; rw [PresentedGroup.toGroup_mk, hfG_w]
    rw [hto, orderOf_injective HNNExtension.of (HNNExtension.of_injective (φ := φ)), hordZ]
  have hdvd₂ : n ∣ orderOf g := by have h := orderOf_map_dvd toHNN g; rwa [hord_img] at h
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hw_pow) hdvd₂

/-- Zero-exponent-sum step for element order: computes the index interval `[lo x, hi x]` for each
non-`t` generator occurring in `rsRewrite t w`, applies the induction hypothesis to the lifted word
`wZ`, and delegates to `orderOf_mk_pow_eq_of_rsHNN`. -/
private lemma orderOf_mk_pow_zero_expSum {L : ℕ}
    (ih : ∀ L' < L, ∀ (k : ℕ) (w : FreeGroup (Fin k)) (n : ℕ),
      FreeGroup.IsCyclicallyReduced w.toWord → w.toWord.length = L' →
      w ≠ 1 → ¬ TauCeti.IsProperPower w → 1 ≤ n →
      orderOf (PresentedGroup.mk ({w ^ n} : Set (FreeGroup (Fin k))) w) = n)
    {k : ℕ} {w : FreeGroup (Fin k)} {n : ℕ} {t : Fin k}
    (hcr : FreeGroup.IsCyclicallyReduced w.toWord)
    (hnon_t : ∃ x ∈ w.toWord.map Prod.fst, x ≠ t)
    (hw0 : Multiplicative.toAdd (FreeGroup.expSum w) t = 0)
    (hnp : ¬ TauCeti.IsProperPower w) (hn : 1 ≤ n)
    (hshort : (FreeGroup.rsRewrite t w).toWord.length < L) :
    orderOf (PresentedGroup.mk ({w ^ n} : Set (FreeGroup (Fin k))) w) = n := by
  set w₁ := FreeGroup.rsRewrite t w
  have hw₁_tw : w₁.toWord = FreeGroup.rsRewriteList t 0 w.toWord :=
    FreeGroup.toWord_rsRewrite_of_isCyclicallyReduced t hcr hw0
  have hcr₁ : FreeGroup.IsCyclicallyReduced w₁.toWord := by
    rw [hw₁_tw]; exact FreeGroup.isCyclicallyReduced_rsRewriteList t hcr hw0
  have hnp₁ : ¬ TauCeti.IsProperPower w₁ := FreeGroup.not_isProperPower_rsRewrite t hw0 hnp
  have hne₁ : w₁ ≠ 1 := TauCeti.ne_one_of_not_isProperPower hnp₁
  let indicesOf (x : {x : Fin k // x ≠ t}) : Finset ℤ :=
    ((w₁.toWord.filter fun p ↦ decide (p.1.1 = x)).map fun p ↦ p.1.2).toFinset
  have hmem_indices : ∀ {x : {x : Fin k // x ≠ t}} {i : ℤ},
      i ∈ indicesOf x ↔ (x, i) ∈ w₁.toWord.map Prod.fst := by
    intro x i; simp only [indicesOf, List.mem_toFinset]
    constructor
    · intro hi
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
      obtain ⟨hpw, hpx⟩ := List.mem_filter.mp hp
      exact List.mem_map.mpr ⟨p, hpw, by rw [← of_decide_eq_true hpx]⟩
    · intro hi
      obtain ⟨p, hpw, hpeq⟩ := List.mem_map.mp hi
      exact List.mem_map.mpr
        ⟨p, List.mem_filter.mpr ⟨hpw, decide_eq_true (congrArg Prod.fst hpeq)⟩,
          congrArg Prod.snd hpeq⟩
  let lo (x : {x : Fin k // x ≠ t}) : ℤ :=
    if h : (indicesOf x).Nonempty then (indicesOf x).min' h else 0
  let hi (x : {x : Fin k // x ≠ t}) : ℤ :=
    if h : (indicesOf x).Nonempty then (indicesOf x).max' h else 0
  have hle : ∀ x, lo x ≤ hi x := fun x ↦ by
    by_cases h : (indicesOf x).Nonempty
    · simp only [lo, hi, h, ↓reduceDIte]; exact Finset.min'_le_max' _ h
    · simp [lo, hi, h]
  have hbounds : ∀ p ∈ w₁.toWord, lo p.1.1 ≤ p.1.2 ∧ p.1.2 ≤ hi p.1.1 := fun p hp ↦ by
    have hmem : p.1.2 ∈ indicesOf p.1.1 := hmem_indices.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hne : (indicesOf p.1.1).Nonempty := ⟨p.1.2, hmem⟩
    simp only [lo, hi, hne, ↓reduceDIte]
    exact ⟨Finset.min'_le _ _ hmem, Finset.le_max' _ _ hmem⟩
  obtain ⟨a₀, ha₀_mem, ha₀_ne⟩ := hnon_t
  let x₀ : {x : Fin k // x ≠ t} := ⟨a₀, ha₀_ne⟩
  have hx₀_ne : (indicesOf x₀).Nonempty := by
    obtain ⟨i, _, hib⟩ :=
      FreeGroup.exists_mem_rsRewriteList_of_mem_map_fst t 0 w.toWord ha₀_mem ha₀_ne
    rw [← hw₁_tw] at hib
    exact ⟨i, hmem_indices.mpr (List.mem_map.mpr ⟨_, hib, rfl⟩)⟩
  have hmem_lo : (x₀, lo x₀) ∈ w₁.toWord.map Prod.fst := by
    simp only [lo, hx₀_ne, ↓reduceDIte]; exact hmem_indices.mp (Finset.min'_mem _ hx₀_ne)
  have hmem_hi : (x₀, hi x₀) ∈ w₁.toWord.map Prod.fst := by
    simp only [hi, hx₀_ne, ↓reduceDIte]; exact hmem_indices.mp (Finset.max'_mem _ hx₀_ne)
  let Z := Σ x : {x : Fin k // x ≠ t}, {i : ℤ // lo x ≤ i ∧ i ≤ hi x}
  let emb : Z → {x : Fin k // x ≠ t} × ℤ := fun z ↦ (z.1, z.2.val)
  have hemb_inj : Function.Injective emb := by
    rintro ⟨x₁, ⟨i₁, _⟩⟩ ⟨x₂, ⟨i₂, _⟩⟩ h
    have hx := congrArg Prod.fst h; have hi' := congrArg Prod.snd h
    subst hx; subst hi'; rfl
  let wZ : FreeGroup Z := liftIndexedListOrd lo hi w₁.toWord hbounds
  have hwZ_map : FreeGroup.map emb wZ = w₁ := by
    rw [map_liftIndexedListOrd, FreeGroup.mk_toWord]
  have htwZ : w₁.toWord = wZ.toWord.map (Prod.map emb id) := by
    rw [← hwZ_map]; exact FreeGroup.toWord_map_of_injective hemb_inj wZ
  have hcrZ : FreeGroup.IsCyclicallyReduced wZ.toWord :=
    isCyclicallyReduced_of_map_injective hemb_inj (hwZ_map.symm ▸ hcr₁)
  have hlenZ : wZ.toWord.length < L := by
    have : wZ.toWord.length = w₁.toWord.length := by rw [htwZ, List.length_map]
    omega
  have hneZ : wZ ≠ 1 := fun h0 ↦ hne₁ (by rw [← hwZ_map, h0, map_one])
  have hnpZ : ¬ TauCeti.IsProperPower wZ :=
    fun hpp ↦ hnp₁ (hwZ_map ▸ hpp.map (FreeGroup.map emb))
  let instFintypeIcc : ∀ x : {x : Fin k // x ≠ t}, Fintype {i : ℤ // lo x ≤ i ∧ i ≤ hi x} :=
    fun x ↦
      have hlo_hi : lo x ≤ hi x := hle x
      let eqv : Fin ((hi x - lo x).toNat + 1) ≃ {i : ℤ // lo x ≤ i ∧ i ≤ hi x} :=
        { toFun := fun ⟨j, hj⟩ ↦ ⟨lo x + (j : ℤ), by omega, by omega⟩
          invFun := fun ⟨i, h1, h2⟩ ↦ ⟨(i - lo x).toNat, by omega⟩
          left_inv := fun ⟨j, hj⟩ ↦ by apply Fin.ext; dsimp; omega
          right_inv := fun ⟨i, h1, h2⟩ ↦ by apply Subtype.ext; dsimp; omega }
      Fintype.ofEquiv (Fin ((hi x - lo x).toNat + 1)) eqv
  let instFintypeZ : Fintype Z := @Sigma.instFintype _ _ instFintypeIcc inferInstance
  let eZ : Z ≃ Fin (@Fintype.card Z instFintypeZ) := @Fintype.equivFin Z instFintypeZ
  let kZ := @Fintype.card Z instFintypeZ
  let wZ' : FreeGroup (Fin kZ) := FreeGroup.freeGroupCongr eZ wZ
  have htwZ' : wZ'.toWord = wZ.toWord.map (Prod.map eZ id) :=
    FreeGroup.toWord_freeGroupCongr eZ wZ
  have hcrZ' : FreeGroup.IsCyclicallyReduced wZ'.toWord := by
    rw [htwZ']; exact FreeGroup.isCyclicallyReduced_map_prod_id eZ.injective hcrZ
  have hordZ : orderOf (PresentedGroup.mk ({wZ ^ n} : Set (FreeGroup Z)) wZ) = n := by
    rw [orderOf_mk_pow_of_mulEquiv eZ wZ n]
    refine ih wZ'.toWord.length (by rw [htwZ', List.length_map]; exact hlenZ) kZ wZ' n hcrZ' rfl
      (fun h0 ↦ hneZ ((FreeGroup.freeGroupCongr eZ).injective (by simpa [wZ'] using h0)))
      (fun hpp ↦ hnpZ <| by
        rw [← (FreeGroup.freeGroupCongr eZ).symm_apply_apply wZ]
        exact hpp.map (FreeGroup.freeGroupCongr eZ).symm.toMonoidHom) hn
  have hmemZ : ∀ (i : ℤ) (h1 : lo x₀ ≤ i) (h2 : i ≤ hi x₀),
      (x₀, i) ∈ w₁.toWord.map Prod.fst →
      (⟨x₀, ⟨i, h1, h2⟩⟩ : Z) ∈ wZ.toWord.map Prod.fst := fun i h1 h2 hm ↦ by
    have hm' : (x₀, i) ∈ (wZ.toWord.map (Prod.map emb id)).map Prod.fst := htwZ ▸ hm
    obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hm'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact List.mem_map.mpr ⟨q, hq, hemb_inj hpf⟩
  exact orderOf_mk_pow_eq_of_rsHNN hw0 hn lo hi hle x₀ wZ hwZ_map hcrZ
    (hmemZ _ (le_refl _) (hle x₀) hmem_lo) (hmemZ _ (hle x₀) (le_refl _) hmem_hi) hordZ

/-- Nonzero-exponent-sum step for element order: reduces to a strictly shorter word (directly or
via Case 1) using the injective power-substitution embedding
`PresentedGroup.magnusSubst'_presentedGroup_injective`. -/
private lemma orderOf_mk_pow_nonzero_expSum {L : ℕ}
    (ih : ∀ L' < L, ∀ (k : ℕ) (w : FreeGroup (Fin k)) (n : ℕ),
      FreeGroup.IsCyclicallyReduced w.toWord → w.toWord.length = L' →
      w ≠ 1 → ¬ TauCeti.IsProperPower w → 1 ≤ n →
      orderOf (PresentedGroup.mk ({w ^ n} : Set (FreeGroup (Fin k))) w) = n)
    {k : ℕ} {w : FreeGroup (Fin k)} {n : ℕ}
    (hall : ∀ i : Fin k, i ∈ w.toWord.map Prod.fst)
    (hcr : FreeGroup.IsCyclicallyReduced w.toWord) (hlen : w.toWord.length = L)
    (hL2 : 2 ≤ L) (hnp : ¬ TauCeti.IsProperPower w) (hn : 1 ≤ n)
    (hnz : ∀ t : Fin k, Multiplicative.toAdd (FreeGroup.expSum w) t ≠ 0) :
    orderOf (PresentedGroup.mk ({w ^ n} : Set (FreeGroup (Fin k))) w) = n := by
  have hk_pos : 0 < k := by
    cases htw : w.toWord with
    | nil => rw [htw, List.length_nil] at hlen; omega
    | cons p _ => exact p.1.pos
  let y : Fin k := ⟨0, hk_pos⟩
  obtain ⟨x, hxy⟩ := exists_ne_of_two_le_length hcr (hlen ▸ hL2) hnp y
  have hpos_step : ∀ (u : FreeGroup (Fin k)),
      FreeGroup.IsCyclicallyReduced u.toWord → u.toWord.length = L →
      ¬ TauCeti.IsProperPower u → y ∈ u.toWord.map Prod.fst →
      0 < Multiplicative.toAdd (FreeGroup.expSum u) x →
      orderOf (PresentedGroup.mk ({u ^ n} : Set (FreeGroup (Fin k))) u) = n := by
    intro u hcr_u hlen_u hnp_u hy_u hpos_u
    let m' : ℕ := (Multiplicative.toAdd (FreeGroup.expSum u) x).natAbs
    have hm' : 1 ≤ m' := by omega
    have hm'_cast : (m' : ℤ) = Multiplicative.toAdd (FreeGroup.expSum u) x :=
      Int.natAbs_of_nonneg (le_of_lt hpos_u)
    let β : ℤ := Multiplicative.toAdd (FreeGroup.expSum u) y
    let u_sub := FreeGroup.magnusSubst' x y m' β u
    let u' := FreeGroup.mk (FreeGroup.reduceCyclically u_sub.toWord)
    have hrc_cr := FreeGroup.reduceCyclically.isCyclicallyReduced
      (L := u_sub.toWord) FreeGroup.isReduced_toWord
    have htw_u' : u'.toWord = FreeGroup.reduceCyclically u_sub.toWord := by
      rw [FreeGroup.toWord_mk, hrc_cr.1.reduce_eq]
    have hcr_u' : FreeGroup.IsCyclicallyReduced u'.toWord := htw_u'.symm ▸ hrc_cr
    have hconj_sub : IsConj u_sub u' := by
      conv_lhs => rw [← FreeGroup.mk_toWord (x := u_sub)]
      exact FreeGroup.isConj_mk_reduceCyclically u_sub.toWord
    have hx_u : x ∈ u.toWord.map Prod.fst :=
      FreeGroup.mem_map_fst_toWord_of_expSum_ne_zero (by omega)
    have hnp_sub : ¬ TauCeti.IsProperPower u_sub := by
      refine FreeGroup.not_isProperPower_magnusSubst' hxy hm' β hnp_u ?_
      rw [FreeGroup.reduceCyclically_eq_self hcr_u]; exact ⟨x, hx_u, hxy⟩
    have hnp_u' : ¬ TauCeti.IsProperPower u' := fun hpp ↦ by
      obtain ⟨c, hc⟩ := isConj_iff.mp hconj_sub.symm
      exact hnp_sub (hc ▸ (TauCeti.isProperPower_conj_iff c u').mpr hpp)
    have hnonY_lt : FreeGroup.nonYCount y u'.toWord < L := by
      rw [htw_u', ← hlen_u]
      exact FreeGroup.nonYCount_reduceCyclically_magnusSubst'_lt hxy m' β hy_u
    have hexp_y' : Multiplicative.toAdd (FreeGroup.expSum u') y = 0 := by
      rw [← FreeGroup.expSum_eq_of_isConj y hconj_sub]
      exact FreeGroup.expSum_magnusSubst'_eq_zero hxy hm'_cast
    have hexp_x' : Multiplicative.toAdd (FreeGroup.expSum u') x =
        Multiplicative.toAdd (FreeGroup.expSum u) x := by
      rw [← FreeGroup.expSum_eq_of_isConj x hconj_sub]
      exact FreeGroup.expSum_magnusSubst'_of_ne hxy m' β u
    have hord_u' : orderOf (PresentedGroup.mk ({u' ^ n} : Set (FreeGroup (Fin k))) u') = n := by
      by_cases hy' : y ∈ u'.toWord.map Prod.fst
      · have hx'_mem : x ∈ u'.toWord.map Prod.fst :=
          FreeGroup.mem_map_fst_toWord_of_expSum_ne_zero (by omega)
        have hshort : (FreeGroup.rsRewrite y u').toWord.length < L := by
          rw [FreeGroup.toWord_rsRewrite_of_isCyclicallyReduced y hcr_u' hexp_y',
            FreeGroup.length_rsRewriteList, ← FreeGroup.nonYCount_def]
          exact hnonY_lt
        exact orderOf_mk_pow_zero_expSum ih hcr_u' ⟨x, hx'_mem, hxy⟩ hexp_y' hnp_u' hn hshort
      · have hlen_eq : u'.toWord.length = FreeGroup.nonYCount y u'.toWord :=
          (FreeGroup.nonYCount_eq_length_of_not_mem hy').symm
        exact ih u'.toWord.length (by omega) k u' n hcr_u' rfl
          (TauCeti.ne_one_of_not_isProperPower hnp_u') hnp_u' hn
    let j₁ := PresentedGroup.map (FreeGroup.magnusSubst' x y m' β)
      (show ({u ^ n} : Set (FreeGroup (Fin k))).MapsTo (FreeGroup.magnusSubst' x y m' β)
          ({u_sub ^ n} : Set (FreeGroup (Fin k))) by rintro _ rfl; exact map_pow _ _ _)
    let ψconj := equivOfIsConjSingleton (hconj_sub.pow n)
    let ιG := ψconj.toMonoidHom.comp j₁
    have hιG_inj : Function.Injective ιG :=
      ψconj.injective.comp (magnusSubst'_presentedGroup_injective hxy n hm' hm'_cast)
    have hιG_u : ιG (PresentedGroup.mk ({u ^ n} : Set _) u) =
        PresentedGroup.mk ({u' ^ n} : Set _) u_sub :=
      equivOfIsConjSingleton_mk (hconj_sub.pow n) u_sub
    rw [← orderOf_injective ιG hιG_inj, hιG_u,
      orderOf_of_isConj (isConj_map (PresentedGroup.mk ({u' ^ n} : Set _)) hconj_sub), hord_u']
  rcases lt_trichotomy 0 (Multiplicative.toAdd (FreeGroup.expSum w) x) with hpos | hzero | hneg
  · exact hpos_step w hcr hlen hnp (hall y) hpos
  · exact (hnz x hzero.symm).elim
  · let w₁ := FreeGroup.flipGenEquiv x w
    have hord₁ := hpos_step w₁ (FreeGroup.isCyclicallyReduced_flipGenEquiv x hcr)
      (by rw [FreeGroup.length_toWord_flipGenEquiv, hlen])
      (fun hpp ↦ hnp <| by
        rw [← FreeGroup.flipGenEquiv_involutive x w]
        exact hpp.map (FreeGroup.flipGenEquiv x).toMonoidHom)
      ((FreeGroup.mem_map_fst_toWord_flipGenEquiv_iff x y w).mpr (hall y))
      (by rw [FreeGroup.expSum_flipGenEquiv_eq]; omega)
    let ψ := equivOfFlipGen x w n
    have hψ_w : ψ.toMonoidHom (PresentedGroup.mk ({w ^ n} : Set _) w) =
        PresentedGroup.mk ({w₁ ^ n} : Set _) w₁ := rfl
    rw [← orderOf_injective ψ.toMonoidHom ψ.injective, hψ_w, hord₁]

/-- Strong induction on word length `w.toWord.length` for `orderOf (mk {w ^ n} w) = n` when
`w : FreeGroup (Fin k)` is cyclically reduced, `w ≠ 1`, not a proper power, and `1 ≤ n`. -/
private lemma orderOf_mk_pow_fin {k : ℕ} {w : FreeGroup (Fin k)} {n : ℕ}
    (hcr : FreeGroup.IsCyclicallyReduced w.toWord)
    (hne : w ≠ 1) (hnp : ¬ TauCeti.IsProperPower w) (hn : 1 ≤ n) :
    orderOf (PresentedGroup.mk ({w ^ n} : Set (FreeGroup (Fin k))) w) = n := by
  have hmain : ∀ L : ℕ, ∀ (k : ℕ) (w : FreeGroup (Fin k)) (n : ℕ),
      FreeGroup.IsCyclicallyReduced w.toWord → w.toWord.length = L →
      w ≠ 1 → ¬ TauCeti.IsProperPower w → 1 ≤ n →
      orderOf (PresentedGroup.mk ({w ^ n} : Set (FreeGroup (Fin k))) w) = n := by
    intro L
    induction L using Nat.strong_induction_on with
    | _ L ih =>
      intro k w n hcr hlen hne hnp hn
      let P : Fin k → Prop := fun i ↦ i ∈ w.toWord.map Prod.fst
      have hwP : ∀ p ∈ w.toWord, P p.1 := fun p hp ↦ List.mem_map.mpr ⟨p, hp, rfl⟩
      let w₀ : FreeGroup {i : Fin k // P i} := liftFreeGroupToSubtype P w hwP
      have hw₀ : FreeGroup.map Subtype.val w₀ = w := map_liftFreeGroupToSubtype P w hwP
      let e : {i : Fin k // P i} ≃ Fin (Fintype.card {i : Fin k // P i}) := Fintype.equivFin _
      let k' := Fintype.card {i : Fin k // P i}
      let w' : FreeGroup (Fin k') := FreeGroup.freeGroupCongr e w₀
      have htw₀ : w.toWord = w₀.toWord.map (Prod.map Subtype.val id) := by
        rw [← hw₀]; exact FreeGroup.toWord_map_of_injective Subtype.val_injective w₀
      have htw' : w'.toWord = w₀.toWord.map (Prod.map e id) :=
        FreeGroup.toWord_freeGroupCongr e w₀
      have hcr' : FreeGroup.IsCyclicallyReduced w'.toWord := by
        rw [htw']
        exact FreeGroup.isCyclicallyReduced_map_prod_id e.injective
          (isCyclicallyReduced_of_map_injective Subtype.val_injective (hw₀.symm ▸ hcr))
      have hlen' : w'.toWord.length = L := by
        rw [htw', List.length_map, ← List.length_map (Prod.map Subtype.val id), ← htw₀, hlen]
      have hne' : w' ≠ 1 := fun h0 ↦ hne <| by
        have h0' : w₀ = 1 := (FreeGroup.freeGroupCongr e).injective (by simpa [w'] using h0)
        rw [← hw₀, h0', map_one]
      have hnp' : ¬ TauCeti.IsProperPower w' := fun hpp ↦ hnp <| by
        rw [← hw₀]
        have hpp0 : TauCeti.IsProperPower w₀ := by
          rw [← (FreeGroup.freeGroupCongr e).symm_apply_apply w₀]
          exact hpp.map (FreeGroup.freeGroupCongr e).symm.toMonoidHom
        exact hpp0.map (FreeGroup.map Subtype.val)
      have hall' : ∀ j : Fin k', j ∈ w'.toWord.map Prod.fst := by
        intro j
        have hjP : (e.symm j).val ∈ (w₀.toWord.map (Prod.map Subtype.val id)).map Prod.fst :=
          htw₀ ▸ (e.symm j).property
        obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hjP
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        rw [htw']
        exact List.mem_map.mpr
          ⟨Prod.map e id q, List.mem_map.mpr ⟨q, hq, rfl⟩, by simp [Subtype.ext hpf]⟩
      rw [orderOf_mk_pow_of_support P hw₀ n, orderOf_mk_pow_of_mulEquiv e w₀ n]
      rcases L with _ | L'
      · exfalso
        have h0 : w'.toWord = [] := List.length_eq_zero_iff.mp hlen'
        apply hne'; rw [← FreeGroup.mk_toWord (x := w'), h0]; rfl
      · rcases L' with _ | L''
        · exact orderOf_mk_pow_length_one hlen'
        · have hL2 : 2 ≤ L'' + 2 := by omega
          by_cases hex : ∃ t : Fin k', Multiplicative.toAdd (FreeGroup.expSum w') t = 0
          · obtain ⟨t, htw0⟩ := hex
            obtain ⟨x, hxt⟩ := exists_ne_of_two_le_length hcr' (hlen' ▸ hL2) hnp' t
            have hshort : (FreeGroup.rsRewrite t w').toWord.length < L'' + 2 := by
              rw [← hlen']
              exact FreeGroup.toWord_rsRewrite_length_lt t hcr' htw0 (hall' t)
            exact orderOf_mk_pow_zero_expSum ih hcr' ⟨x, hall' x, hxt⟩ htw0 hnp' hn hshort
          · push Not at hex
            exact orderOf_mk_pow_nonzero_expSum ih hall' hcr' hlen' hL2 hnp' hn hex
  exact hmain w.toWord.length k w n hcr rfl hne hnp hn

/-- **Magnus–Karrass–Solitar Corollary 4.4.11 (Exact Order of a Root)**:
for any alphabet `α : Type u`, any nonidentity word `p : FreeGroup α`, and any `m ≥ 1`, the image
`PresentedGroup.mk {p ^ m} p` in the one-relator group `⟨α | p ^ m⟩` has exact order `m`. -/
theorem orderOf_mk_pow_eq {α : Type u} {p : FreeGroup α} (hp : p ≠ 1) {m : ℕ} (hm : 1 ≤ m) :
    orderOf (PresentedGroup.mk ({p ^ m} : Set (FreeGroup α)) p) = m := by
  classical
  let supp : Finset α := (p.toWord.map Prod.fst).toFinset
  let P : α → Prop := fun x ↦ x ∈ supp
  have hpP : ∀ q ∈ p.toWord, P q.1 := fun q hq ↦
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hq, rfl⟩)
  let p₀ : FreeGroup {x : α // P x} := liftFreeGroupToSubtype P p hpP
  have hp₀_map : FreeGroup.map Subtype.val p₀ = p := map_liftFreeGroupToSubtype P p hpP
  let instFinSupp : Fintype {x : α // P x} := Finset.Subtype.fintype supp
  let k : ℕ := @Fintype.card {x : α // P x} instFinSupp
  let e : {x : α // P x} ≃ Fin k := @Fintype.equivFin {x : α // P x} instFinSupp
  let p' : FreeGroup (Fin k) := FreeGroup.freeGroupCongr e p₀
  have hp'_ne : p' ≠ 1 := fun h0 ↦ hp <| by
    have hp₀1 : p₀ = 1 := (FreeGroup.freeGroupCongr e).injective (by simpa [p'] using h0)
    rw [← hp₀_map, hp₀1, map_one]
  obtain ⟨w, d, hd, hw_ne, hw_cr, hconj, hw_np⟩ :=
    FreeGroup.exists_isConj_pow_not_isProperPower hp'_ne
  have hord_w : orderOf (PresentedGroup.mk ({w ^ (d * m)} : Set (FreeGroup (Fin k))) w) = d * m :=
    orderOf_mk_pow_fin hw_cr hw_ne hw_np (Nat.mul_pos (by omega) (by omega))
  have hord_wd :
      orderOf (PresentedGroup.mk ({w ^ (d * m)} : Set (FreeGroup (Fin k))) (w ^ d)) = m := by
    rw [map_pow, orderOf_pow' _ (by omega), hord_w, Nat.gcd_eq_right (dvd_mul_right d m),
      Nat.mul_div_cancel_left m (by omega)]
  have hconj_pow : IsConj (p' ^ m) (w ^ (d * m)) := by rw [pow_mul]; exact hconj.pow m
  let ψconj := equivOfIsConjSingleton hconj_pow
  rw [orderOf_mk_pow_of_support P hp₀_map m, orderOf_mk_pow_of_mulEquiv e p₀ m,
    ← orderOf_injective ψconj.toMonoidHom ψconj.injective, MulEquiv.coe_toMonoidHom,
    equivOfIsConjSingleton_mk hconj_pow p',
    orderOf_of_isConj (isConj_map (PresentedGroup.mk ({w ^ (d * m)} : Set _)) hconj), hord_wd]

/-- For every `p : FreeGroup α` and `m ≥ 1`, the image of `p` in `PresentedGroup {p ^ m}` has
finite order. -/
theorem isOfFinOrder_mk_pow_of_pos {α : Type u} (p : FreeGroup α) {m : ℕ} (hm : 1 ≤ m) :
    IsOfFinOrder (PresentedGroup.mk ({p ^ m} : Set (FreeGroup α)) p) :=
  isOfFinOrder_iff_pow_eq_one.mpr
    ⟨m, by omega, by rw [← map_pow]; exact PresentedGroup.one_of_mem rfl⟩

/-- At `m = 0`, `PresentedGroup {p ^ 0} ≃* FreeGroup α` is torsion-free, so the image of any
nonidentity word `p ≠ 1` does not have finite order. -/
theorem not_isOfFinOrder_mk_pow_zero {α : Type u} {p : FreeGroup α} (hp : p ≠ 1) :
    ¬ IsOfFinOrder (PresentedGroup.mk ({p ^ 0} : Set (FreeGroup α)) p) := by
  have h1 : ∀ r ∈ ({p ^ 0} : Set (FreeGroup α)), FreeGroup.lift FreeGroup.of r = 1 := by
    rintro _ rfl; rw [pow_zero]; exact map_one _
  let φ : PresentedGroup ({p ^ 0} : Set (FreeGroup α)) →* FreeGroup α :=
    PresentedGroup.toGroup h1
  intro hfin
  have hfin' : IsOfFinOrder (φ (PresentedGroup.mk ({p ^ 0} : Set (FreeGroup α)) p)) :=
    φ.isOfFinOrder hfin
  have hφp : φ (PresentedGroup.mk ({p ^ 0} : Set (FreeGroup α)) p) = p := by
    rw [PresentedGroup.toGroup_mk]; exact FreeGroup.lift_of_apply p
  rw [hφp] at hfin'
  exact hp (FreeGroup.eq_one_of_isOfFinOrder hfin')

end OrderOfRoot

end PresentedGroup

/-! ### 2. Cyclicity of second integral homology of one-relator groups -/

namespace Group

section OneRelatorH2

private lemma isCyclic_normalClosure_singleton_quotient {F : Type*} [Group F] (r : F) :
    let R := Subgroup.normalClosure ({r} : Set F)
    IsCyclic (R ⧸ ⁅(⊤ : Subgroup F), R⁆.subgroupOf R) := by
  intro R
  let r₀ : R := ⟨r, Subgroup.subset_normalClosure rfl⟩
  let N := ⁅(⊤ : Subgroup F), R⁆.subgroupOf R
  refine ⟨⟨QuotientGroup.mk r₀, fun q ↦ ?_⟩⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective q
  let K : Subgroup F :=
    { carrier := {y : F | ∃ hy : y ∈ R, ∃ k : ℤ,
        (QuotientGroup.mk r₀ : R ⧸ N) ^ k = QuotientGroup.mk ⟨y, hy⟩}
      one_mem' := ⟨R.one_mem, 0, by simp; rfl⟩
      mul_mem' := by
        rintro a b ⟨ha, ka, hka⟩ ⟨hb, kb, hkb⟩
        refine ⟨R.mul_mem ha hb, ka + kb, ?_⟩
        rw [zpow_add, hka, hkb, ← QuotientGroup.mk_mul]; rfl
      inv_mem' := by
        rintro a ⟨ha, ka, hka⟩
        refine ⟨R.inv_mem ha, -ka, ?_⟩
        rw [zpow_neg, hka, ← QuotientGroup.mk_inv]; rfl }
  have hK_norm : K.Normal := ⟨by
    rintro y ⟨hy, k, hk⟩ g
    refine ⟨Subgroup.normalClosure_normal.conj_mem y hy g, k, ?_⟩
    rw [hk, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have hcomm : ((⟨y, hy⟩⁻¹ * ⟨g * y * g⁻¹,
          Subgroup.normalClosure_normal.conj_mem y hy g⟩ : R) : F) = ⁅g, y⁻¹⁆⁻¹ := by
      change y⁻¹ * (g * y * g⁻¹) = (g * y⁻¹ * g⁻¹ * y⁻¹⁻¹)⁻¹; group
    rw [hcomm]
    exact Subgroup.inv_mem _
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (R.inv_mem hy))⟩
  have hle : R ≤ K := Subgroup.normalClosure_le_normal fun y hy ↦ by
    rw [Set.mem_singleton_iff.mp hy]
    exact ⟨Subgroup.subset_normalClosure rfl, 1, by rw [zpow_one]⟩
  obtain ⟨_, k, hk⟩ := hle hx
  exact ⟨k, hk⟩

/-- **Cyclicity of Second Integral Homology of One-Relator Groups**:
for every one-relator group `G : Type`, the second integral homology group
`groupHomology (Rep.trivial ℤ G ℤ) 2` is a cyclic abelian group. -/
theorem isAddCyclic_groupHomology_two_of_isOneRelatorGroup
    {G : Type} [Group G] [IsOneRelatorGroup G] :
    IsAddCyclic (groupHomology (Rep.trivial ℤ G ℤ) 2) := by
  obtain ⟨α, r, ⟨e⟩⟩ := IsOneRelatorGroup.exists_equiv_presentedGroup (G := G)
  let p : FreeGroup α →* G := e.symm.toMonoidHom.comp (PresentedGroup.mk ({r} : Set (FreeGroup α)))
  have hp_surj : Function.Surjective p :=
    e.symm.surjective.comp (PresentedGroup.mk_surjective ({r} : Set (FreeGroup α)))
  have hp_ker : p.ker = Subgroup.normalClosure ({r} : Set (FreeGroup α)) := by
    ext x; simp [p, MonoidHom.mem_ker, PresentedGroup.mk_eq_one_iff]
  let eH2 := groupHomology.hopfFreeAddEquiv p hp_surj
  let eKer := groupHomology.hopfSubgroupAddEquivKer (FreeGroup α) p.ker
  let f : groupHomology (Rep.trivial ℤ G ℤ) 2 →+
      Additive (p.ker ⧸ ⁅(⊤ : Subgroup (FreeGroup α)), p.ker⁆.subgroupOf p.ker) :=
    (AddSubgroup.subtype _).comp (eKer.toAddMonoidHom.comp eH2.toAddMonoidHom)
  have hcyc_R : IsCyclic (p.ker ⧸ ⁅(⊤ : Subgroup (FreeGroup α)), p.ker⁆.subgroupOf p.ker) := by
    rw [hp_ker]; exact isCyclic_normalClosure_singleton_quotient r
  have : IsAddCyclic (Additive (p.ker ⧸ ⁅(⊤ : Subgroup (FreeGroup α)), p.ker⁆.subgroupOf p.ker)) :=
    isAddCyclic_additive_iff.mpr hcyc_R
  exact isAddCyclic_of_injective f (Subtype.val_injective.comp (eKer.injective.comp eH2.injective))

/-- Contrapositive homology obstruction: if `groupHomology (Rep.trivial ℤ G ℤ) 2` is not cyclic,
then `G` is not a one-relator group. -/
theorem not_isOneRelatorGroup_of_not_isAddCyclic_groupHomology_two
    {G : Type} [Group G]
    (h : ¬ IsAddCyclic (groupHomology (Rep.trivial ℤ G ℤ) 2)) :
    ¬ IsOneRelatorGroup G :=
  fun _ ↦ h isAddCyclic_groupHomology_two_of_isOneRelatorGroup

end OneRelatorH2

end Group

/-! ### 3. Genus-two surface group and its free square -/

namespace PresentedGroup

/-- The defining surface relator `[a, b] * [c, d]` of the closed orientable surface of genus `2`
in `FreeGroup (Fin 4)`. -/
@[expose] def surfaceGenusTwoRel : FreeGroup (Fin 4) :=
  ⁅FreeGroup.of (0 : Fin 4), FreeGroup.of (1 : Fin 4)⁆ *
    ⁅FreeGroup.of (2 : Fin 4), FreeGroup.of (3 : Fin 4)⁆

/-- Defining expression for `PresentedGroup.surfaceGenusTwoRel`. -/
theorem surfaceGenusTwoRel_def :
    surfaceGenusTwoRel = ⁅FreeGroup.of (0 : Fin 4), FreeGroup.of (1 : Fin 4)⁆ *
      ⁅FreeGroup.of (2 : Fin 4), FreeGroup.of (3 : Fin 4)⁆ := rfl

/-- The fundamental group `⟨a, b, c, d | [a, b][c, d]⟩` of the closed orientable surface of
genus `2`. -/
abbrev SurfaceGroupGenusTwo : Type :=
  PresentedGroup ({surfaceGenusTwoRel} : Set (FreeGroup (Fin 4)))

/-- Defining expression for `PresentedGroup.SurfaceGroupGenusTwo`. -/
theorem SurfaceGroupGenusTwo_def :
    SurfaceGroupGenusTwo = PresentedGroup ({surfaceGenusTwoRel} : Set (FreeGroup (Fin 4))) := rfl

end PresentedGroup

section HeisenbergSurfaceHelpers

/-- Private discrete Heisenberg group over `ℤ` for certifying non-proper-powerhood and computing
`H₂` of the genus-two surface group and its free square. -/
@[ext]
private structure SurfHeis where
  a : ℤ
  b : ℤ
  c : ℤ

namespace SurfHeis

private instance : One SurfHeis := ⟨⟨0, 0, 0⟩⟩

private instance : Mul SurfHeis := ⟨fun x y ↦ ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩

private instance : Inv SurfHeis := ⟨fun x ↦ ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

@[simp] private lemma one_a : (1 : SurfHeis).a = 0 := rfl

@[simp] private lemma one_b : (1 : SurfHeis).b = 0 := rfl

@[simp] private lemma one_c : (1 : SurfHeis).c = 0 := rfl

@[simp] private lemma mul_a (x y : SurfHeis) : (x * y).a = x.a + y.a := rfl

@[simp] private lemma mul_b (x y : SurfHeis) : (x * y).b = x.b + y.b := rfl

@[simp] private lemma mul_c (x y : SurfHeis) : (x * y).c = x.c + y.c + x.a * y.b := rfl

@[simp] private lemma inv_a (x : SurfHeis) : x⁻¹.a = -x.a := rfl

@[simp] private lemma inv_b (x : SurfHeis) : x⁻¹.b = -x.b := rfl

@[simp] private lemma inv_c (x : SurfHeis) : x⁻¹.c = -x.c + x.a * x.b := rfl

private instance : Group SurfHeis where
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  inv_mul_cancel _ := by ext <;> simp

private lemma pow_a (x : SurfHeis) (k : ℕ) : (x ^ k).a = (k : ℤ) * x.a := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_a, ih]; push_cast; ring

private lemma pow_c_of_a_zero {x : SurfHeis} (ha : x.a = 0) (k : ℕ) :
    (x ^ k).c = (k : ℤ) * x.c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_c, pow_a, ha, mul_zero, zero_mul, add_zero, ih]; push_cast; ring

/-- Homomorphism `FreeGroup (Fin 4) →* SurfHeis` sending `0 ↦ (1, 0, 0)`, `1 ↦ (0, 1, 0)`,
`2, 3 ↦ 1`, hence mapping `surfaceGenusTwoRel` to the central generator `(0, 0, 1)`. -/
private def surfLift : FreeGroup (Fin 4) →* SurfHeis :=
  FreeGroup.lift fun i ↦
    if i = 0 then ⟨1, 0, 0⟩ else if i = 1 then ⟨0, 1, 0⟩ else 1

private lemma surfLift_rel : surfLift PresentedGroup.surfaceGenusTwoRel = ⟨0, 0, 1⟩ := by
  rw [PresentedGroup.surfaceGenusTwoRel_def, map_mul, commutatorElement_def, commutatorElement_def]
  simp only [map_mul, map_inv, surfLift, FreeGroup.lift_apply_of]
  ext <;> decide

/-- General Heisenberg central-extension descent: for any homomorphism `φ : F →* SurfHeis` sending
a generating set `S` into the center (`a = b = 0`), every `w ∈ normalClosure S` has `a = b = 0`,
and every `w ∈ ⁅⊤, normalClosure S⁆` has `c = 0`. -/
private lemma ab_zero_of_mem_normalClosure {F : Type*} [Group F] (φ : F →* SurfHeis) (S : Set F)
    (hS : ∀ s ∈ S, (φ s).a = 0 ∧ (φ s).b = 0) {w : F} (hw : w ∈ Subgroup.normalClosure S) :
    (φ w).a = 0 ∧ (φ w).b = 0 := by
  let K : Subgroup F :=
    { carrier := {w | (φ w).a = 0 ∧ (φ w).b = 0}
      one_mem' := by simp
      mul_mem' := fun ⟨ha1, hb1⟩ ⟨ha2, hb2⟩ ↦ by simp [ha1, hb1, ha2, hb2]
      inv_mem' := fun ⟨ha, hb⟩ ↦ by simp [ha, hb] }
  have : K.Normal := ⟨fun w ⟨ha, hb⟩ g ↦ by
    change (φ (g * w * g⁻¹)).a = 0 ∧ (φ (g * w * g⁻¹)).b = 0
    simp only [map_mul, map_inv, mul_a, inv_a, mul_b, inv_b, ha, hb]
    exact ⟨by ring, by ring⟩⟩
  have hle : Subgroup.normalClosure S ≤ K := Subgroup.normalClosure_le_normal fun s hs ↦ hS s hs
  exact hle hw

private lemma c_zero_of_mem_mutualCommutator {F : Type*} [Group F] (φ : F →* SurfHeis)
    {K : Subgroup F} [K.Normal] (hK : ∀ r ∈ K, (φ r).a = 0 ∧ (φ r).b = 0)
    {w : F} (hw : w ∈ ⁅(⊤ : Subgroup F), K⁆) : (φ w).c = 0 :=
  Subgroup.closure_induction
    (fun _ ⟨g, _, r, hr, h⟩ ↦ by
      subst h; obtain ⟨hra, hrb⟩ := hK r hr
      simp only [commutatorElement_def, map_mul, map_inv, mul_c, mul_a, inv_a, inv_b, inv_c, hra,
        hrb]; ring)
    (by simp)
    (fun u _ hu _ ihu ihv ↦ by simp [(hK u (Subgroup.commutator_le_right ⊤ K hu)).1, ihu, ihv])
    (fun u hu ihu ↦ by simp [(hK u (Subgroup.commutator_le_right ⊤ K hu)).1, ihu]) hw

end SurfHeis

end HeisenbergSurfaceHelpers

namespace PresentedGroup

/-- The genus-two surface relator `[a, b] * [c, d]` is not a proper power in `FreeGroup (Fin 4)`,
certified by evaluating in the discrete Heisenberg group. -/
theorem not_isProperPower_surfaceGenusTwoRel : ¬ TauCeti.IsProperPower surfaceGenusTwoRel := by
  rw [TauCeti.isProperPower_iff]
  rintro ⟨u, k, hk, hu⟩
  have hpow : SurfHeis.surfLift u ^ k = ⟨0, 0, 1⟩ := by
    rw [← map_pow, ← hu, SurfHeis.surfLift_rel]
  have ha0 : (SurfHeis.surfLift u).a = 0 := by
    have ha : (k : ℤ) * (SurfHeis.surfLift u).a = 0 := by
      have := congrArg SurfHeis.a hpow; rwa [SurfHeis.pow_a] at this
    exact (mul_eq_zero.mp ha).resolve_left (by omega)
  have hc : (k : ℤ) * (SurfHeis.surfLift u).c = 1 := by
    have := congrArg SurfHeis.c hpow; rwa [SurfHeis.pow_c_of_a_zero ha0] at this
  have h1 : ((k : ℤ)).natAbs * (SurfHeis.surfLift u).c.natAbs = 1 := by
    have := congrArg Int.natAbs hc; rwa [Int.natAbs_mul] at this
  have hk1 : k = 1 := by simpa using Nat.eq_one_of_mul_eq_one_right h1
  omega

/-- The genus-two closed surface group `PresentedGroup.SurfaceGroupGenusTwo` is torsion-free. -/
theorem isMulTorsionFree_surfaceGroupGenusTwo : IsMulTorsionFree SurfaceGroupGenusTwo :=
  IsMulTorsionFree.of_not_isOfFinOrder fun _ hg hfin ↦
    hg (eq_one_of_isOfFinOrder_of_not_isProperPower not_isProperPower_surfaceGenusTwoRel hfin)

/-- The free product `SurfaceGroupGenusTwo ∗ SurfaceGroupGenusTwo` of two genus-two surface groups
is torsion-free. -/
theorem isMulTorsionFree_surfaceGroupGenusTwo_coprod :
    IsMulTorsionFree (SurfaceGroupGenusTwo ∗ SurfaceGroupGenusTwo) :=
  IsMulTorsionFree.of_not_isOfFinOrder fun _ hg hfin ↦
    hg (Monoid.Coprod.eq_one_of_isOfFinOrder
      (fun _ ha ↦ eq_one_of_isOfFinOrder_of_not_isProperPower
        not_isProperPower_surfaceGenusTwoRel ha)
      (fun _ hb ↦ eq_one_of_isOfFinOrder_of_not_isProperPower
        not_isProperPower_surfaceGenusTwoRel hb) hfin)

end PresentedGroup

namespace groupHomology

section SurfaceGroupH2

private lemma surfaceGenusTwoRel_mem_commutator :
    PresentedGroup.surfaceGenusTwoRel ∈ commutator (FreeGroup (Fin 4)) := by
  rw [PresentedGroup.surfaceGenusTwoRel_def, commutator_def]
  exact Subgroup.mul_mem _
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))

/-- If `K = R ⊓ commutator F` where `R = Subgroup.normalClosure S` and every element of `S` lies in
`K`, then `K ⧸ ⁅⊤, R⁆.subgroupOf K` is generated by the cosets of `S`. -/
private lemma mem_closure_hopfQuotient_of_normalClosure {F : Type*} [Group F]
    {R : Subgroup F} [R.Normal] {S : Set F} (hR : R = Subgroup.normalClosure S)
    (hS : ∀ s ∈ S, s ∈ commutator F)
    (q : ↥(R ⊓ commutator F) ⧸ ⁅(⊤ : Subgroup F), R⁆.subgroupOf (R ⊓ commutator F)) :
    q ∈ Subgroup.closure
      {x | ∃ s : F, ∃ hs : s ∈ S,
        x = QuotientGroup.mk ⟨s, hR.symm ▸ Subgroup.subset_normalClosure hs, hS s hs⟩} := by
  let K := R ⊓ commutator F
  let N := ⁅(⊤ : Subgroup F), R⁆.subgroupOf K
  let C : Subgroup (K ⧸ N) := Subgroup.closure
    {x | ∃ s : F, ∃ hs : s ∈ S,
      x = QuotientGroup.mk ⟨s, hR.symm ▸ Subgroup.subset_normalClosure hs, hS s hs⟩}
  obtain ⟨⟨x, hxR, _⟩, rfl⟩ := QuotientGroup.mk_surjective q
  let L : Subgroup F :=
    { carrier := {y : F | ∃ hy : y ∈ K, (QuotientGroup.mk ⟨y, hy⟩ : K ⧸ N) ∈ C}
      one_mem' := ⟨K.one_mem, C.one_mem⟩
      mul_mem' := fun ⟨ha, hca⟩ ⟨hb, hcb⟩ ↦ ⟨K.mul_mem ha hb, C.mul_mem hca hcb⟩
      inv_mem' := fun ⟨ha, hca⟩ ↦ ⟨K.inv_mem ha, C.inv_mem hca⟩ }
  have : L.Normal := ⟨fun y ⟨hy, hcy⟩ g ↦ by
    have hgy : g * y * g⁻¹ ∈ K :=
      ⟨(inferInstance : R.Normal).conj_mem y hy.1 g,
       (inferInstance : (commutator F).Normal).conj_mem y hy.2 g⟩
    refine ⟨hgy, ?_⟩
    have heq : (QuotientGroup.mk ⟨y, hy⟩ : K ⧸ N) = QuotientGroup.mk ⟨g * y * g⁻¹, hgy⟩ := by
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      have hcomm : ((⟨y, hy⟩⁻¹ * ⟨g * y * g⁻¹, hgy⟩ : K) : F) = ⁅g, y⁻¹⁆⁻¹ := by
        change y⁻¹ * (g * y * g⁻¹) = (g * y⁻¹ * g⁻¹ * y⁻¹⁻¹)⁻¹; group
      rw [hcomm]
      exact Subgroup.inv_mem _
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (R.inv_mem hy.1))
    rwa [← heq]⟩
  have hle : Subgroup.normalClosure S ≤ L :=
    Subgroup.normalClosure_le_normal fun s hs ↦
      ⟨⟨hR.symm ▸ Subgroup.subset_normalClosure hs, hS s hs⟩,
       Subgroup.subset_closure ⟨s, hs, rfl⟩⟩
  have hxS : x ∈ Subgroup.normalClosure S := by rwa [← hR]
  obtain ⟨_, hc⟩ := hle hxS
  exact hc

/-- **Second Integral Homology of the Genus-Two Surface Group**:
`H₂(PresentedGroup.SurfaceGroupGenusTwo, ℤ) ≃+ ℤ`. -/
noncomputable def H2SurfaceGroupGenusTwoAddEquiv :
    groupHomology (Rep.trivial ℤ PresentedGroup.SurfaceGroupGenusTwo ℤ) 2 ≃+ ℤ := by
  let F := FreeGroup (Fin 4)
  let r := PresentedGroup.surfaceGenusTwoRel
  let p : F →* PresentedGroup.SurfaceGroupGenusTwo := PresentedGroup.mk ({r} : Set F)
  have hp_surj : Function.Surjective p := PresentedGroup.mk_surjective ({r} : Set F)
  have hp_ker : p.ker = Subgroup.normalClosure ({r} : Set F) := QuotientGroup.ker_mk' _
  have hab_ker : ∀ w ∈ p.ker, (SurfHeis.surfLift w).a = 0 ∧ (SurfHeis.surfLift w).b = 0 :=
    fun w hw ↦ SurfHeis.ab_zero_of_mem_normalClosure SurfHeis.surfLift {r}
      (fun s hs ↦ by
        rw [Set.mem_singleton_iff.mp hs]
        change (SurfHeis.surfLift PresentedGroup.surfaceGenusTwoRel).a = 0 ∧
          (SurfHeis.surfLift PresentedGroup.surfaceGenusTwoRel).b = 0
        rw [SurfHeis.surfLift_rel]; exact ⟨rfl, rfl⟩)
      (hp_ker ▸ hw)
  let K := p.ker ⊓ commutator F
  let N := ⁅(⊤ : Subgroup F), p.ker⁆.subgroupOf K
  let fwdMul : K ⧸ N →* Multiplicative ℤ :=
    QuotientGroup.lift N
      { toFun := fun x ↦ Multiplicative.ofAdd (SurfHeis.surfLift x.val).c
        map_one' := rfl
        map_mul' := fun x y ↦ by
          simp [Subgroup.coe_mul, (hab_ker x.val x.property.1).1, ofAdd_add] }
      fun x hx ↦ ofAdd_eq_one.mpr
        (SurfHeis.c_zero_of_mem_mutualCommutator SurfHeis.surfLift hab_ker hx)
  let rK : K :=
    ⟨r, hp_ker.symm ▸ Subgroup.subset_normalClosure rfl, surfaceGenusTwoRel_mem_commutator⟩
  have hgen : ∀ q : K ⧸ N, ∃ m : ℤ, (QuotientGroup.mk rK : K ⧸ N) ^ m = q := fun q ↦ by
    have hmem := mem_closure_hopfQuotient_of_normalClosure hp_ker
      (fun s hs ↦ by rw [Set.mem_singleton_iff.mp hs]; exact surfaceGenusTwoRel_mem_commutator) q
    have hsub : {x : K ⧸ N | ∃ s : F, ∃ hs : s ∈ ({r} : Set F),
        x = QuotientGroup.mk ⟨s, hp_ker.symm ▸ Subgroup.subset_normalClosure hs,
          by rw [Set.mem_singleton_iff.mp hs]; exact surfaceGenusTwoRel_mem_commutator⟩} =
        {QuotientGroup.mk rK} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨s, hs, hx⟩ ↦ by subst hs; exact hx, fun hx ↦ ⟨r, rfl, hx⟩⟩
    rw [hsub, ← Subgroup.zpowers_eq_closure] at hmem
    exact Subgroup.mem_zpowers_iff.mp hmem
  have hfwd_rK : fwdMul (QuotientGroup.mk rK) = Multiplicative.ofAdd (1 : ℤ) := by
    change Multiplicative.ofAdd (SurfHeis.surfLift PresentedGroup.surfaceGenusTwoRel).c = _
    rw [SurfHeis.surfLift_rel]
  have hbij : Function.Bijective fwdMul := by
    refine ⟨(MonoidHom.ker_eq_bot_iff fwdMul).mp <| eq_bot_iff.mpr fun q hq ↦ ?_, fun m ↦ ?_⟩
    · obtain ⟨k, rfl⟩ := hgen q
      rw [MonoidHom.mem_ker, map_zpow, hfwd_rK, ← ofAdd_zsmul, zsmul_one, Int.cast_id,
        ofAdd_eq_one] at hq
      rw [hq, zpow_zero, Subgroup.mem_bot]
    · refine ⟨(QuotientGroup.mk rK : K ⧸ N) ^ m.toAdd, ?_⟩
      rw [map_zpow, hfwd_rK, ← ofAdd_zsmul, zsmul_one, Int.cast_id, ofAdd_toAdd]
  exact (hopfFreeAddEquiv p hp_surj).trans
    ((MulEquiv.ofBijective fwdMul hbij).toAdditive.trans
      ⟨⟨fun x ↦ x.toMul.toAdd, fun n ↦ Additive.ofMul (Multiplicative.ofAdd n),
        fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩)

/-- **Second Integral Homology of the Free Square of the Genus-Two Surface Group**:
`H₂(SurfaceGroupGenusTwo ∗ SurfaceGroupGenusTwo, ℤ) ≃+ ℤ × ℤ`. -/
noncomputable def H2SurfaceGroupGenusTwoCoprodAddEquiv :
    groupHomology (Rep.trivial ℤ
      (PresentedGroup.SurfaceGroupGenusTwo ∗ PresentedGroup.SurfaceGroupGenusTwo) ℤ) 2 ≃+
      ℤ × ℤ := by
  let S := ({PresentedGroup.surfaceGenusTwoRel} : Set (FreeGroup (Fin 4)))
  let F := FreeGroup (Fin 4 ⊕ Fin 4)
  let r₁ : F := FreeGroup.map Sum.inl PresentedGroup.surfaceGenusTwoRel
  let r₂ : F := FreeGroup.map Sum.inr PresentedGroup.surfaceGenusTwoRel
  let rels : Set F := FreeGroup.map Sum.inl '' S ∪ FreeGroup.map Sum.inr '' S
  have hrels_eq : rels = {r₁, r₂} := by
    simp [rels, S, r₁, r₂, Set.image_singleton, Set.union_singleton, Set.pair_comm]
  let eCoprod := PresentedGroup.coprodPresentations S S
  let p : F →* (PresentedGroup.SurfaceGroupGenusTwo ∗ PresentedGroup.SurfaceGroupGenusTwo) :=
    eCoprod.toMonoidHom.comp (PresentedGroup.mk rels)
  have hp_surj : Function.Surjective p :=
    eCoprod.surjective.comp (PresentedGroup.mk_surjective rels)
  have hp_ker : p.ker = Subgroup.normalClosure ({r₁, r₂} : Set F) := by
    ext x; rw [MonoidHom.mem_ker]
    change eCoprod (PresentedGroup.mk rels x) = 1 ↔ _
    rw [map_eq_one_iff eCoprod eCoprod.injective, PresentedGroup.mk_eq_one_iff, hrels_eq]
  have hr_comm : ∀ s ∈ ({r₁, r₂} : Set F), s ∈ commutator F := by
    rintro s (rfl | rfl) <;>
    · rw [commutator_def]
      change FreeGroup.map _ PresentedGroup.surfaceGenusTwoRel ∈ _
      rw [PresentedGroup.surfaceGenusTwoRel_def, map_mul, map_commutatorElement,
        map_commutatorElement]
      exact Subgroup.mul_mem _
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  let π₁ : F →* SurfHeis :=
    FreeGroup.lift (Sum.elim (fun i ↦ SurfHeis.surfLift (FreeGroup.of i)) (fun _ ↦ 1))
  let π₂ : F →* SurfHeis :=
    FreeGroup.lift (Sum.elim (fun _ ↦ 1) (fun i ↦ SurfHeis.surfLift (FreeGroup.of i)))
  have hπ₁_inl : π₁.comp (FreeGroup.map Sum.inl) = SurfHeis.surfLift :=
    FreeGroup.ext_hom _ _ fun i ↦ by
      change π₁ (FreeGroup.map Sum.inl (FreeGroup.of i)) = SurfHeis.surfLift (FreeGroup.of i)
      rw [FreeGroup.map.of]; dsimp only [π₁]; rw [FreeGroup.lift_apply_of]; rfl
  have hπ₁_inr : π₁.comp (FreeGroup.map Sum.inr) = 1 :=
    FreeGroup.ext_hom _ _ fun i ↦ by
      change π₁ (FreeGroup.map Sum.inr (FreeGroup.of i)) = 1
      rw [FreeGroup.map.of]; dsimp only [π₁]; rw [FreeGroup.lift_apply_of]; rfl
  have hπ₂_inl : π₂.comp (FreeGroup.map Sum.inl) = 1 :=
    FreeGroup.ext_hom _ _ fun i ↦ by
      change π₂ (FreeGroup.map Sum.inl (FreeGroup.of i)) = 1
      rw [FreeGroup.map.of]; dsimp only [π₂]; rw [FreeGroup.lift_apply_of]; rfl
  have hπ₂_inr : π₂.comp (FreeGroup.map Sum.inr) = SurfHeis.surfLift :=
    FreeGroup.ext_hom _ _ fun i ↦ by
      change π₂ (FreeGroup.map Sum.inr (FreeGroup.of i)) = SurfHeis.surfLift (FreeGroup.of i)
      rw [FreeGroup.map.of]; dsimp only [π₂]; rw [FreeGroup.lift_apply_of]; rfl
  have hπ₁_r₁ : π₁ r₁ = ⟨0, 0, 1⟩ := by
    change (π₁.comp (FreeGroup.map Sum.inl)) PresentedGroup.surfaceGenusTwoRel = _
    rw [hπ₁_inl, SurfHeis.surfLift_rel]
  have hπ₁_r₂ : π₁ r₂ = 1 := by
    change (π₁.comp (FreeGroup.map Sum.inr)) PresentedGroup.surfaceGenusTwoRel = 1
    rw [hπ₁_inr]; rfl
  have hπ₂_r₁ : π₂ r₁ = 1 := by
    change (π₂.comp (FreeGroup.map Sum.inl)) PresentedGroup.surfaceGenusTwoRel = 1
    rw [hπ₂_inl]; rfl
  have hπ₂_r₂ : π₂ r₂ = ⟨0, 0, 1⟩ := by
    change (π₂.comp (FreeGroup.map Sum.inr)) PresentedGroup.surfaceGenusTwoRel = _
    rw [hπ₂_inr, SurfHeis.surfLift_rel]
  have hab₁ : ∀ w ∈ p.ker, (π₁ w).a = 0 ∧ (π₁ w).b = 0 := fun w hw ↦
    SurfHeis.ab_zero_of_mem_normalClosure π₁ {r₁, r₂}
      (fun u hu ↦ by
        rcases hu with rfl | rfl
        · rw [hπ₁_r₁]; exact ⟨rfl, rfl⟩
        · rw [hπ₁_r₂]; exact ⟨rfl, rfl⟩)
      (hp_ker ▸ hw)
  have hab₂ : ∀ w ∈ p.ker, (π₂ w).a = 0 ∧ (π₂ w).b = 0 := fun w hw ↦
    SurfHeis.ab_zero_of_mem_normalClosure π₂ {r₁, r₂}
      (fun u hu ↦ by
        rcases hu with rfl | rfl
        · rw [hπ₂_r₁]; exact ⟨rfl, rfl⟩
        · rw [hπ₂_r₂]; exact ⟨rfl, rfl⟩)
      (hp_ker ▸ hw)
  let K := p.ker ⊓ commutator F
  let N := ⁅(⊤ : Subgroup F), p.ker⁆.subgroupOf K
  let fwdMul : K ⧸ N →* Multiplicative (ℤ × ℤ) :=
    QuotientGroup.lift N
      { toFun := fun x ↦ Multiplicative.ofAdd ((π₁ x.val).c, (π₂ x.val).c)
        map_one' := rfl
        map_mul' := fun x y ↦ by
          change Multiplicative.ofAdd ((π₁ (x.val * y.val)).c, (π₂ (x.val * y.val)).c) =
            Multiplicative.ofAdd ((π₁ x.val).c, (π₂ x.val).c) *
              Multiplicative.ofAdd ((π₁ y.val).c, (π₂ y.val).c)
          rw [← ofAdd_add]; simp [(hab₁ x.val x.property.1).1, (hab₂ x.val x.property.1).1] }
      fun x hx ↦ ofAdd_eq_one.mpr (Prod.ext
        (SurfHeis.c_zero_of_mem_mutualCommutator π₁ hab₁ hx)
        (SurfHeis.c_zero_of_mem_mutualCommutator π₂ hab₂ hx))
  let r₁K : K :=
    ⟨r₁, hp_ker.symm ▸ Subgroup.subset_normalClosure (Set.mem_insert r₁ _),
      hr_comm r₁ (Set.mem_insert r₁ _)⟩
  let r₂K : K :=
    ⟨r₂, hp_ker.symm ▸ Subgroup.subset_normalClosure (Set.mem_insert_of_mem _ rfl),
      hr_comm r₂ (Set.mem_insert_of_mem _ rfl)⟩
  have hgen : ∀ q : K ⧸ N, ∃ m₁ m₂ : ℤ,
      (QuotientGroup.mk r₁K : K ⧸ N) ^ m₁ * (QuotientGroup.mk r₂K : K ⧸ N) ^ m₂ = q := fun q ↦ by
    have hmem := mem_closure_hopfQuotient_of_normalClosure hp_ker hr_comm q
    let T : Subgroup (K ⧸ N) :=
      { carrier := {y | ∃ m₁ m₂ : ℤ,
          (QuotientGroup.mk r₁K : K ⧸ N) ^ m₁ * (QuotientGroup.mk r₂K : K ⧸ N) ^ m₂ = y}
        one_mem' := ⟨0, 0, by simp⟩
        mul_mem' := fun ⟨m₁, m₂, hm⟩ ⟨n₁, n₂, hn⟩ ↦
          ⟨m₁ + n₁, m₂ + n₂, by rw [zpow_add, zpow_add, mul_mul_mul_comm, hm, hn]⟩
        inv_mem' := fun ⟨m₁, m₂, hm⟩ ↦
          ⟨-m₁, -m₂, by
            rw [zpow_neg, zpow_neg, mul_comm ((QuotientGroup.mk r₁K : K ⧸ N) ^ m₁)⁻¹,
              ← mul_inv_rev, hm]⟩ }
    have hle : Subgroup.closure
        {x : K ⧸ N | ∃ s : F, ∃ hs : s ∈ ({r₁, r₂} : Set F),
          x = QuotientGroup.mk ⟨s, hp_ker.symm ▸ Subgroup.subset_normalClosure hs,
            hr_comm s hs⟩} ≤ T :=
      (Subgroup.closure_le T).2 fun x ⟨s, hs, hx⟩ ↦ by
        rcases hs with rfl | rfl
        · exact ⟨1, 0, by simp [hx]; rfl⟩
        · exact ⟨0, 1, by simp [hx]; rfl⟩
    exact hle hmem
  have hfwd_r₁ : fwdMul (QuotientGroup.mk r₁K) = Multiplicative.ofAdd (1, 0) := by
    change Multiplicative.ofAdd ((π₁ r₁).c, (π₂ r₁).c) = _; rw [hπ₁_r₁, hπ₂_r₁]; rfl
  have hfwd_r₂ : fwdMul (QuotientGroup.mk r₂K) = Multiplicative.ofAdd (0, 1) := by
    change Multiplicative.ofAdd ((π₁ r₂).c, (π₂ r₂).c) = _; rw [hπ₁_r₂, hπ₂_r₂]; rfl
  have hbij : Function.Bijective fwdMul := by
    refine ⟨(MonoidHom.ker_eq_bot_iff fwdMul).mp <| eq_bot_iff.mpr fun q hq ↦ ?_, fun m ↦ ?_⟩
    · obtain ⟨m₁, m₂, rfl⟩ := hgen q
      rw [MonoidHom.mem_ker, map_mul, map_zpow, map_zpow, hfwd_r₁, hfwd_r₂,
        ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add, ofAdd_eq_one] at hq
      have hm₁ : m₁ = 0 := by simpa using congrArg Prod.fst hq
      have hm₂ : m₂ = 0 := by simpa using congrArg Prod.snd hq
      rw [hm₁, hm₂, zpow_zero, zpow_zero, mul_one, Subgroup.mem_bot]
    · refine ⟨(QuotientGroup.mk r₁K : K ⧸ N) ^ m.toAdd.1 *
          (QuotientGroup.mk r₂K : K ⧸ N) ^ m.toAdd.2, ?_⟩
      rw [map_mul, map_zpow, map_zpow, hfwd_r₁, hfwd_r₂, ← ofAdd_zsmul, ← ofAdd_zsmul,
        ← ofAdd_add]
      apply Multiplicative.toAdd.injective; ext <;> simp
  exact (hopfFreeAddEquiv p hp_surj).trans
    ((MulEquiv.ofBijective fwdMul hbij).toAdditive.trans
      ⟨⟨fun x ↦ x.toMul.toAdd, fun n ↦ Additive.ofMul (Multiplicative.ofAdd n),
        fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩)

end SurfaceGroupH2

end groupHomology

namespace PresentedGroup

private lemma not_isAddCyclic_int_prod_int : ¬ IsAddCyclic (ℤ × ℤ) := by
  rintro ⟨⟨⟨u, v⟩, hgen⟩⟩
  obtain ⟨k, hk⟩ := hgen (1, 0)
  obtain ⟨l, hl⟩ := hgen (0, 1)
  have hku : k * u = 1 := by simpa [zsmul_eq_mul] using congrArg Prod.fst hk
  have hkv : k * v = 0 := by simpa [zsmul_eq_mul] using congrArg Prod.snd hk
  have hlv : l * v = 1 := by simpa [zsmul_eq_mul] using congrArg Prod.snd hl
  have hk0 : k ≠ 0 := by rintro rfl; simp at hku
  have hv0 : v = 0 := (mul_eq_zero.mp hkv).resolve_left hk0
  rw [hv0, mul_zero] at hlv
  exact zero_ne_one hlv

/-- The second integral homology group `H₂(SurfaceGroupGenusTwo ∗ SurfaceGroupGenusTwo, ℤ) ≃+ ℤ × ℤ`
is not cyclic. -/
theorem not_isAddCyclic_H2_surfaceGroupGenusTwo_coprod :
    ¬ IsAddCyclic (groupHomology (Rep.trivial ℤ
      (SurfaceGroupGenusTwo ∗ SurfaceGroupGenusTwo) ℤ) 2) := fun _ ↦
  not_isAddCyclic_int_prod_int
    (isAddCyclic_of_surjective groupHomology.H2SurfaceGroupGenusTwoCoprodAddEquiv.toAddMonoidHom
      groupHomology.H2SurfaceGroupGenusTwoCoprodAddEquiv.surjective)

/-- The free square `SurfaceGroupGenusTwo ∗ SurfaceGroupGenusTwo` of the genus-two closed surface
group is not a one-relator group (certified by non-cyclicity of its second integral homology). -/
theorem not_isOneRelatorGroup_surfaceGroupGenusTwo_coprod :
    ¬ Group.IsOneRelatorGroup (SurfaceGroupGenusTwo ∗ SurfaceGroupGenusTwo) :=
  Group.not_isOneRelatorGroup_of_not_isAddCyclic_groupHomology_two
    not_isAddCyclic_H2_surfaceGroupGenusTwo_coprod

/-- The free square `SurfaceGroupGenusTwo ∗ SurfaceGroupGenusTwo` is finitely presented. -/
theorem isFinitelyPresented_surfaceGroupGenusTwo_coprod :
    Group.IsFinitelyPresented (SurfaceGroupGenusTwo ∗ SurfaceGroupGenusTwo) :=
  inferInstance

end PresentedGroup

end
