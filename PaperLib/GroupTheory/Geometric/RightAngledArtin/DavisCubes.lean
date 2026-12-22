module

public import PaperLib.GroupTheory.Geometric.RightAngledArtin.InversionMedian

import TauCeti.GroupTheory.Coxeter.Parabolic.Basic
import TauCeti.GroupTheory.Coxeter.Parabolic.Product

/-!
# Davis Cubes, Cubical Neighborhoods, and Right-Descent Factorization

For a simple graph `Γ : SimpleGraph V`, this module defines the Davis cubes `Γ.davisCubes` in the
Right-Angled Coxeter Group `W(Γ) = Γ.RightAngledCoxeterGroup`, the `1`-skeleton
`Γ.davisOneSkeleton`, the canonical `Finset` constructor `Γ.davisCube`, the cubical neighborhoods
`Γ.davisTwoNeighborhood` and `Γ.davisCubicalBall`, and the RACG product/length/right-descent API
used for simplicial collapse and contractibility of `D_Γ`.

## Main declarations

* `SimpleGraph.davisCubes`, `SimpleGraph.singleton_mem_davisCubes`,
  `SimpleGraph.inter_mem_davisCubes`, `SimpleGraph.davisCubeBoolEquiv`.
* `SimpleGraph.davisOneSkeleton`, `SimpleGraph.davisOneSkeleton_adj_iff`,
  `SimpleGraph.davisOneSkeleton_adj_iff_mem_davisCubes`.
* `SimpleGraph.davisCube`, `SimpleGraph.card_davisCube`, `SimpleGraph.davisTwoNeighborhood`,
  `SimpleGraph.davisCubicalBall`.
* `SimpleGraph.length_racgProd`, `SimpleGraph.racgProd_mul_racgProd`.
-/

public section

noncomputable section

open Set TauCeti

namespace SimpleGraph

/-! ### 1. Davis cubes and `1`-skeleton -/

section DavisCubes

variable {V : Type*} (Γ : SimpleGraph V)

/-- The set of Davis cubes in `W(Γ)`: all finsets `σ` equal to a left coset `w • W_S` for some
`w : W(Γ)` and some clique `S : Finset V` in `Γ`. -/
@[expose] def davisCubes : Set (Finset Γ.RightAngledCoxeterGroup) :=
  {σ : Finset Γ.RightAngledCoxeterGroup |
    ∃ (w : Γ.RightAngledCoxeterGroup) (S : Finset V), Γ.IsClique (S : Set V) ∧
      (σ : Set Γ.RightAngledCoxeterGroup) =
        (fun x ↦ w * x) '' (Γ.rightAngledCoxeterSystem.parabolic (S : Set V) :
          Set Γ.RightAngledCoxeterGroup)}

/-- Definitional unfolding of `Γ.davisCubes`. -/
theorem davisCubes_def :
    Γ.davisCubes =
      {σ : Finset Γ.RightAngledCoxeterGroup |
        ∃ (w : Γ.RightAngledCoxeterGroup) (S : Finset V), Γ.IsClique (S : Set V) ∧
          (σ : Set Γ.RightAngledCoxeterGroup) =
            (fun x ↦ w * x) '' (Γ.rightAngledCoxeterSystem.parabolic (S : Set V) :
              Set Γ.RightAngledCoxeterGroup)} := rfl

/-- Membership characterization for `Γ.davisCubes`. -/
theorem mem_davisCubes_iff {σ : Finset Γ.RightAngledCoxeterGroup} :
    σ ∈ Γ.davisCubes ↔
      ∃ (w : Γ.RightAngledCoxeterGroup) (S : Finset V), Γ.IsClique (S : Set V) ∧
        (σ : Set Γ.RightAngledCoxeterGroup) =
          (fun x ↦ w * x) '' (Γ.rightAngledCoxeterSystem.parabolic (S : Set V) :
            Set Γ.RightAngledCoxeterGroup) :=
  Iff.rfl

/-- Every singleton `{w}` is a `0`-dimensional Davis cube. -/
theorem singleton_mem_davisCubes (w : Γ.RightAngledCoxeterGroup) : {w} ∈ Γ.davisCubes :=
  ⟨w, ∅, by simp, by ext x; simp [Γ.rightAngledCoxeterSystem.parabolic_empty]⟩

/-- Every Davis cube is nonempty. -/
theorem nonempty_of_mem_davisCubes {σ : Finset Γ.RightAngledCoxeterGroup}
    (hσ : σ ∈ Γ.davisCubes) : σ.Nonempty := by
  rcases hσ with ⟨w, _, _, h⟩
  exact ⟨w, Finset.mem_coe.mp (h ▸ ⟨1, (Γ.rightAngledCoxeterSystem.parabolic _).one_mem,
    mul_one w⟩)⟩

/-- Rewriting a Davis cube coset at any member `w ∈ σ`. -/
theorem eq_coset_of_mem_davisCubes {σ : Finset Γ.RightAngledCoxeterGroup}
    {w u : Γ.RightAngledCoxeterGroup} {S : Set V} (hw : w ∈ σ)
    (hσ : (σ : Set Γ.RightAngledCoxeterGroup) =
      (fun x ↦ u * x) '' (Γ.rightAngledCoxeterSystem.parabolic S :
        Set Γ.RightAngledCoxeterGroup)) :
    (σ : Set Γ.RightAngledCoxeterGroup) =
      (fun x ↦ w * x) '' (Γ.rightAngledCoxeterSystem.parabolic S :
        Set Γ.RightAngledCoxeterGroup) := by
  rcases (hσ ▸ (Finset.mem_coe.mpr hw) : w ∈ _) with ⟨z, hz, rfl⟩
  rw [hσ]
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨z⁻¹ * x, (Γ.rightAngledCoxeterSystem.parabolic S).mul_mem
    ((Γ.rightAngledCoxeterSystem.parabolic S).inv_mem hz) hx, by rw [← hxy]; group⟩,
    fun ⟨x, hx, hxy⟩ ↦ ⟨z * x, (Γ.rightAngledCoxeterSystem.parabolic S).mul_mem hz hx,
      by rw [← hxy]; group⟩⟩

/-- Bijection between a Davis cube `w • W_S` and the hypercube vertex set `S → Bool`. -/
def davisCubeBoolEquiv {σ : Finset Γ.RightAngledCoxeterGroup} {w : Γ.RightAngledCoxeterGroup}
    {S : Finset V} (hS : Γ.IsClique (S : Set V))
    (hσ : (σ : Set Γ.RightAngledCoxeterGroup) =
      (fun x ↦ w * x) '' (Γ.rightAngledCoxeterSystem.parabolic (S : Set V) :
        Set Γ.RightAngledCoxeterGroup)) :
    σ ≃ (S → Bool) :=
  (Equiv.subtypeEquivRight (fun x ↦ by rw [← Finset.mem_coe, hσ])).trans
    (((Equiv.Set.image _ _ (mul_right_injective w)).symm).trans (Γ.cliqueParabolicEquiv hS))

/-- Injectivity of `Γ.racgProd` on cliques. -/
theorem racgProd_inj {S T : Finset V} (hS : Γ.IsClique (S : Set V))
    (hT : Γ.IsClique (T : Set V)) (heq : Γ.racgProd S hS = Γ.racgProd T hT) : S = T := by
  classical
  ext v
  have h1 := congrArg (fun z ↦ Multiplicative.toAdd (Γ.racgAbelianization z) v) heq
  rw [Γ.racgAbelianization_racgProd hS, Γ.racgAbelianization_racgProd hT] at h1
  by_cases hvS : v ∈ S <;> by_cases hvT : v ∈ T <;> simp_all

/-- Intersection of two clique parabolic subgroups equals the parabolic subgroup of the
intersection of the cliques. -/
theorem parabolic_inter_of_isClique {S T : Finset V} [DecidableEq V]
    (hS : Γ.IsClique (S : Set V)) (hT : Γ.IsClique (T : Set V)) :
    Γ.rightAngledCoxeterSystem.parabolic (S : Set V) ⊓
        Γ.rightAngledCoxeterSystem.parabolic (T : Set V) =
      Γ.rightAngledCoxeterSystem.parabolic ((S ∩ T : Finset V) : Set V) := by
  classical
  apply le_antisymm
  · intro x ⟨hxS, hxT⟩
    obtain ⟨U, hUS, hU, hUx⟩ := exists_finset_prod_of_mem_parabolic Γ hS hxS
    obtain ⟨U', hUT, hU', hUx'⟩ := exists_finset_prod_of_mem_parabolic Γ hT hxT
    obtain rfl := Γ.racgProd_inj hU hU' (hUx.symm.trans hUx')
    rw [hUx]
    exact Γ.racgProd_mem_parabolic hU
      (by simp only [Finset.coe_inter]; exact Set.subset_inter hUS hUT)
  · exact le_inf (Γ.rightAngledCoxeterSystem.parabolic_mono (by simp))
      (Γ.rightAngledCoxeterSystem.parabolic_mono (by simp))

/-- Nonempty intersections of Davis cubes are Davis cubes. -/
theorem inter_mem_davisCubes {σ τ : Finset Γ.RightAngledCoxeterGroup}
    [DecidableEq Γ.RightAngledCoxeterGroup]
    (hσ : σ ∈ Γ.davisCubes) (hτ : τ ∈ Γ.davisCubes) (hne : (σ ∩ τ).Nonempty) :
    σ ∩ τ ∈ Γ.davisCubes := by
  classical
  rcases hne with ⟨w, hw⟩
  rcases Finset.mem_inter.mp hw with ⟨hwσ, hwτ⟩
  rcases hσ with ⟨u₁, S₁, hS₁, h₁⟩
  rcases hτ with ⟨u₂, S₂, hS₂, h₂⟩
  have h₁' := Γ.eq_coset_of_mem_davisCubes hwσ h₁
  have h₂' := Γ.eq_coset_of_mem_davisCubes hwτ h₂
  refine ⟨w, S₁ ∩ S₂, fun _ ha _ hb hab ↦ hS₁ (Finset.mem_inter.mp ha).1
    (Finset.mem_inter.mp hb).1 hab, ?_⟩
  ext x
  simp only [Finset.mem_coe, Finset.mem_inter]
  rw [← Finset.mem_coe, ← Finset.mem_coe, h₁', h₂']
  simp only [Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
    have hba' : b = a := mul_left_cancel hba
    rw [hba'] at hb
    rw [← Γ.parabolic_inter_of_isClique hS₁ hS₂]
    exact ⟨a, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    rw [← Γ.parabolic_inter_of_isClique hS₁ hS₂] at ha
    exact ⟨⟨a, ha.1, rfl⟩, ⟨a, ha.2, rfl⟩⟩

/-- Every sub-clique coset of a Davis cube is again a Davis cube. -/
theorem coset_subset_mem_davisCubes (w : Γ.RightAngledCoxeterGroup) {S T : Finset V}
    (hS : Γ.IsClique (S : Set V)) (hTS : T ⊆ S) :
    ∃ τ ∈ Γ.davisCubes,
      (τ : Set Γ.RightAngledCoxeterGroup) =
        (fun x ↦ w * x) '' (Γ.rightAngledCoxeterSystem.parabolic (T : Set V) :
          Set Γ.RightAngledCoxeterGroup) := by
  classical
  have hT : Γ.IsClique (T : Set V) := fun _ ha _ hb hab ↦ hS (hTS ha) (hTS hb) hab
  let : Fintype (Γ.rightAngledCoxeterSystem.parabolic (T : Set V)) :=
    Fintype.ofEquiv _ (Γ.cliqueParabolicEquiv hT).symm
  let τ : Finset Γ.RightAngledCoxeterGroup :=
    Finset.univ.image fun x : Γ.rightAngledCoxeterSystem.parabolic (T : Set V) ↦ w * x.val
  have heq : (τ : Set Γ.RightAngledCoxeterGroup) = (fun x ↦ w * x) ''
      (Γ.rightAngledCoxeterSystem.parabolic (T : Set V) : Set Γ.RightAngledCoxeterGroup) := by
    ext y
    simp only [τ, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
      Subtype.exists, SetLike.mem_coe, Set.mem_image]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩
  exact ⟨τ, ⟨w, T, hT, heq⟩, heq⟩

/-- The `1`-skeleton of `Γ.davisCubes` is the right Cayley graph of `W(Γ)` with respect to
`Γ.racgSimple`. -/
theorem davisOneSkeleton_adj_iff [DecidableEq Γ.RightAngledCoxeterGroup]
    (u v : Γ.RightAngledCoxeterGroup) :
    ({u, v} ∈ Γ.davisCubes ∧ u ≠ v) ↔ ∃ s : V, v = u * Γ.racgSimple s := by
  classical
  constructor
  · rintro ⟨⟨w, S, hS, heq⟩, huv⟩
    have heq' := Γ.eq_coset_of_mem_davisCubes (by simp : u ∈ ({u, v} : Finset _)) heq
    have hcard : Fintype.card (S → Bool) = 2 := by
      rw [← Fintype.card_congr (Γ.davisCubeBoolEquiv hS heq'), Fintype.card_coe,
        Finset.card_pair huv]
    rw [Fintype.card_fun, Fintype.card_bool] at hcard
    obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp
      (Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by simpa [Fintype.card_coe] using hcard))
    have hv : v ∈ (fun x ↦ u * x) ''
        (Γ.rightAngledCoxeterSystem.parabolic ({s} : Set V) : Set _) := by
      rw [← Finset.coe_singleton, ← heq']; simp
    rcases hv with ⟨x, hx, rfl⟩
    obtain ⟨T, hTS, hT, hTx⟩ := exists_finset_prod_of_mem_parabolic Γ (by simp) hx
    rw [Set.subset_singleton_iff] at hTS
    rcases Finset.eq_empty_or_nonempty T with rfl | ⟨b, hb⟩
    · rw [hTx, racgProd_empty] at huv; dsimp only at huv; rw [mul_one] at huv; exact absurd rfl huv
    · have hTeq : T = {s} := by
        ext a; exact ⟨fun ha ↦ Finset.mem_singleton.mpr (hTS a ha),
          fun ha ↦ (Finset.mem_singleton.mp ha).symm ▸ (hTS b hb ▸ hb)⟩
      subst hTeq
      exact ⟨s, congrArg (u * ·) (hTx.trans
        ((racgProd_insert Γ (Finset.notMem_empty s) hT (by simp)).trans
          (by rw [racgProd_empty, mul_one])))⟩
  · rintro ⟨s, rfl⟩
    refine ⟨⟨u, {s}, by simp, ?_⟩, fun h ↦ ?_⟩
    · ext x
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_image, SetLike.mem_coe]
      constructor
      · rintro (hx | hx)
        · exact ⟨1, (Γ.rightAngledCoxeterSystem.parabolic _).one_mem, by rw [hx, mul_one]⟩
        · exact ⟨Γ.racgSimple s, by
            rw [Γ.racgSimple_def]
            exact Γ.rightAngledCoxeterSystem.simple_mem_parabolic rfl, hx.symm⟩
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨T, hTS, hT, hTz⟩ := exists_finset_prod_of_mem_parabolic Γ (by simp) hz
        rw [Set.subset_singleton_iff] at hTS
        rcases Finset.eq_empty_or_nonempty T with rfl | ⟨b, hb⟩
        · left; simp [hTz, racgProd_empty]
        · have hTeq : T = {s} := by
            ext a; exact ⟨fun ha ↦ Finset.mem_singleton.mpr (hTS a ha),
              fun ha ↦ (Finset.mem_singleton.mp ha).symm ▸ (hTS b hb ▸ hb)⟩
          subst hTeq
          right
          exact congrArg (u * ·) (hTz.trans
            ((racgProd_insert Γ (Finset.notMem_empty s) hT (by simp)).trans
              (by rw [racgProd_empty, mul_one])))
    · have h1 : Γ.racgSimple s = 1 := mul_left_cancel (h.symm.trans (mul_one u).symm)
      have hlen : Γ.rightAngledCoxeterSystem.length (Γ.racgSimple s) = 1 := by
        rw [Γ.racgSimple_def]; exact Γ.rightAngledCoxeterSystem.length_simple s
      rw [h1, Γ.rightAngledCoxeterSystem.length_one] at hlen
      omega

/-- The `1`-skeleton of `Γ.davisCubes` as a simple graph on `W(Γ)`: two elements are adjacent iff
they differ by right multiplication by a simple reflection `Γ.racgSimple s`. -/
@[expose] def davisOneSkeleton : SimpleGraph Γ.RightAngledCoxeterGroup where
  Adj u v := ∃ s : V, v = u * Γ.racgSimple s
  symm := ⟨fun _ _ ⟨s, h⟩ ↦ ⟨s, by rw [h, mul_assoc, Γ.racgSimple_mul_self, mul_one]⟩⟩
  loopless := ⟨fun u ⟨s, h⟩ ↦ by
    have h1 : Γ.racgSimple s = 1 := mul_left_cancel (h.symm.trans (mul_one u).symm)
    have hlen : Γ.rightAngledCoxeterSystem.length (Γ.racgSimple s) = 1 := by
      rw [Γ.racgSimple_def]; exact Γ.rightAngledCoxeterSystem.length_simple s
    rw [h1, Γ.rightAngledCoxeterSystem.length_one] at hlen
    omega⟩

/-- Definitional characterization of adjacency in `Γ.davisOneSkeleton`. -/
theorem davisOneSkeleton_adj_def (u v : Γ.RightAngledCoxeterGroup) :
    Γ.davisOneSkeleton.Adj u v ↔ ∃ s : V, v = u * Γ.racgSimple s := Iff.rfl

/-- Characterization of adjacency in `Γ.davisOneSkeleton` via `2`-element Davis cubes. -/
theorem davisOneSkeleton_adj_iff_mem_davisCubes [DecidableEq Γ.RightAngledCoxeterGroup]
    (u v : Γ.RightAngledCoxeterGroup) :
    Γ.davisOneSkeleton.Adj u v ↔ ({u, v} ∈ Γ.davisCubes ∧ u ≠ v) :=
  (Γ.davisOneSkeleton_adj_iff u v).symm

end DavisCubes

/-! ### 2. `Finset` Davis cubes and cubical neighborhoods -/

section DavisCubeAPI

variable {V : Type*} (Γ : SimpleGraph V)

/-- Explicit `Finset` representing the Davis cube `w • W_S` for a clique `S : Finset V`. -/
def davisCube (w : Γ.RightAngledCoxeterGroup) (S : Finset V)
    (hS : Γ.IsClique (S : Set V)) : Finset Γ.RightAngledCoxeterGroup := by
  classical
  exact S.powerset.image fun T ↦ w * Γ.racgProd (T ∩ S)
    fun _ ha _ hb hab ↦ hS (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hb).2 hab

theorem coe_davisCube (w : Γ.RightAngledCoxeterGroup) (S : Finset V)
    (hS : Γ.IsClique (S : Set V)) :
    (Γ.davisCube w S hS : Set Γ.RightAngledCoxeterGroup) =
      (fun x ↦ w * x) '' (Γ.rightAngledCoxeterSystem.parabolic (S : Set V) :
        Set Γ.RightAngledCoxeterGroup) := by
  classical
  ext y
  simp only [davisCube, Finset.coe_image, Finset.coe_powerset, Set.mem_image,
    Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset, SetLike.mem_coe]
  constructor
  · rintro ⟨T, _, rfl⟩
    exact ⟨_, Γ.racgProd_mem_parabolic
      (fun _ ha _ hb hab ↦ hS (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hb).2 hab)
      (by simp), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨T, hTS, hT, rfl⟩ := exists_finset_prod_of_mem_parabolic Γ hS hx
    have hTS' : T ⊆ S := by simpa using hTS
    refine ⟨T, hTS', ?_⟩
    simp [Finset.inter_eq_left.mpr hTS']

theorem davisCube_mem_davisCubes (w : Γ.RightAngledCoxeterGroup) (S : Finset V)
    (hS : Γ.IsClique (S : Set V)) : Γ.davisCube w S hS ∈ Γ.davisCubes :=
  ⟨w, S, hS, Γ.coe_davisCube w S hS⟩

@[simp]
theorem self_mem_davisCube (w : Γ.RightAngledCoxeterGroup) (S : Finset V)
    (hS : Γ.IsClique (S : Set V)) : w ∈ Γ.davisCube w S hS := by
  rw [← Finset.mem_coe, Γ.coe_davisCube]
  exact ⟨1, (Γ.rightAngledCoxeterSystem.parabolic _).one_mem, mul_one w⟩

theorem mem_davisCube_iff {w y : Γ.RightAngledCoxeterGroup} {S : Finset V}
    (hS : Γ.IsClique (S : Set V)) :
    y ∈ Γ.davisCube w S hS ↔ w⁻¹ * y ∈ Γ.rightAngledCoxeterSystem.parabolic (S : Set V) := by
  rw [← Finset.mem_coe, Γ.coe_davisCube]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, inv_mul_cancel_left],
    fun hy ↦ ⟨w⁻¹ * y, hy, mul_inv_cancel_left w y⟩⟩

theorem davisCube_eq_coset {σ : Finset Γ.RightAngledCoxeterGroup}
    {w : Γ.RightAngledCoxeterGroup} {S : Finset V} (hS : Γ.IsClique (S : Set V))
    (hσ : (σ : Set Γ.RightAngledCoxeterGroup) =
      (fun x ↦ w * x) '' (Γ.rightAngledCoxeterSystem.parabolic (S : Set V) :
        Set Γ.RightAngledCoxeterGroup)) :
    σ = Γ.davisCube w S hS :=
  Finset.coe_injective (hσ.trans (Γ.coe_davisCube w S hS).symm)

theorem davisCube_subset_davisCube_iff {w : Γ.RightAngledCoxeterGroup}
    {S₁ S₂ : Finset V} (hS₁ : Γ.IsClique (S₁ : Set V)) (hS₂ : Γ.IsClique (S₂ : Set V)) :
    Γ.davisCube w S₁ hS₁ ⊆ Γ.davisCube w S₂ hS₂ ↔ S₁ ⊆ S₂ := by
  classical
  refine ⟨fun h s hs ↦ ?_, fun hsub x hx ↦ ?_⟩
  · have hmem : w * Γ.racgSimple s ∈ Γ.davisCube w S₁ hS₁ := by
      rw [Γ.mem_davisCube_iff, inv_mul_cancel_left, Γ.racgSimple_def]
      exact Γ.rightAngledCoxeterSystem.simple_mem_parabolic hs
    have h2 := (Γ.mem_davisCube_iff hS₂).mp (h hmem)
    rw [inv_mul_cancel_left] at h2
    obtain ⟨T, hT2, hT, hTeq⟩ := exists_finset_prod_of_mem_parabolic Γ hS₂ h2
    have h1 := congrArg (fun z ↦ Multiplicative.toAdd (Γ.racgAbelianization z) s) hTeq
    rw [Γ.racgAbelianization_racgSimple, Γ.racgAbelianization_racgProd hT] at h1
    simp only [↓reduceIte] at h1
    by_cases hsT : s ∈ T
    · exact hT2 hsT
    · simp only [ite_eq_right hsT] at h1
      exact absurd h1 (by decide)
  · rw [Γ.mem_davisCube_iff hS₂]
    exact Γ.rightAngledCoxeterSystem.parabolic_mono (Finset.coe_subset.mpr hsub)
      ((Γ.mem_davisCube_iff hS₁).mp hx)

theorem davisCube_eq_of_mem {w u : Γ.RightAngledCoxeterGroup} {S : Finset V}
    (hS : Γ.IsClique (S : Set V)) (hu : u ∈ Γ.davisCube w S hS) :
    Γ.davisCube u S hS = Γ.davisCube w S hS :=
  (Γ.davisCube_eq_coset hS (Γ.eq_coset_of_mem_davisCubes hu (Γ.coe_davisCube w S hS))).symm

theorem davisCube_inj_clique {w : Γ.RightAngledCoxeterGroup} {S₁ S₂ : Finset V}
    (hS₁ : Γ.IsClique (S₁ : Set V)) (hS₂ : Γ.IsClique (S₂ : Set V))
    (heq : Γ.davisCube w S₁ hS₁ = Γ.davisCube w S₂ hS₂) : S₁ = S₂ :=
  Finset.Subset.antisymm ((Γ.davisCube_subset_davisCube_iff hS₁ hS₂).mp heq.subset)
    ((Γ.davisCube_subset_davisCube_iff hS₂ hS₁).mp heq.symm.subset)

@[simp]
theorem card_davisCube (w : Γ.RightAngledCoxeterGroup) (S : Finset V)
    (hS : Γ.IsClique (S : Set V)) : (Γ.davisCube w S hS).card = 2 ^ S.card := by
  classical
  have hc := Fintype.card_congr (Γ.davisCubeBoolEquiv hS (Γ.coe_davisCube w S hS))
  simpa [Fintype.card_coe] using hc

theorem exists_davisCube_eq {σ : Finset Γ.RightAngledCoxeterGroup} (hσ : σ ∈ Γ.davisCubes)
    {w : Γ.RightAngledCoxeterGroup} (hw : w ∈ σ) :
    ∃ (S : Finset V) (hS : Γ.IsClique (S : Set V)), σ = Γ.davisCube w S hS := by
  rcases hσ with ⟨u, S, hS, h⟩
  exact ⟨S, hS, Γ.davisCube_eq_coset hS (Γ.eq_coset_of_mem_davisCubes hw h)⟩

theorem exists_subset_davisCube_of_subset {τ : Finset Γ.RightAngledCoxeterGroup}
    (hτ : τ ∈ Γ.davisCubes) {w u : Γ.RightAngledCoxeterGroup} {S : Finset V}
    (hS : Γ.IsClique (S : Set V)) (hu : u ∈ τ) (hsub : τ ⊆ Γ.davisCube w S hS) :
    ∃ (T : Finset V) (hT : Γ.IsClique (T : Set V)), T ⊆ S ∧ τ = Γ.davisCube u T hT := by
  obtain ⟨T, hT, rfl⟩ := Γ.exists_davisCube_eq hτ hu
  rw [← Γ.davisCube_eq_of_mem hS (hsub hu), Γ.davisCube_subset_davisCube_iff] at hsub
  exact ⟨T, hT, hsub, rfl⟩

/-- The cubical `2`-neighborhood of a vertex `w₀` in `D_Γ`: all Davis cubes contained in some cube
`τ₂` meeting a cube `τ₁` containing `w₀`. -/
@[expose] def davisTwoNeighborhood (w₀ : Γ.RightAngledCoxeterGroup) :
    Set (Finset Γ.RightAngledCoxeterGroup) :=
  {σ | σ ∈ Γ.davisCubes ∧ ∃ τ₁ ∈ Γ.davisCubes, ∃ τ₂ ∈ Γ.davisCubes,
    w₀ ∈ τ₁ ∧ ((τ₁ : Set Γ.RightAngledCoxeterGroup) ∩ τ₂).Nonempty ∧ σ ⊆ τ₂}

/-- The cubical `r`-ball around a vertex `w₀` in `D_Γ`: all Davis cubes whose vertices lie at
Coxeter word distance at most `r` from `w₀`. -/
@[expose] def davisCubicalBall (w₀ : Γ.RightAngledCoxeterGroup) (r : ℕ) :
    Set (Finset Γ.RightAngledCoxeterGroup) :=
  {σ | σ ∈ Γ.davisCubes ∧ ∀ w ∈ σ, Γ.rightAngledCoxeterSystem.length (w₀⁻¹ * w) ≤ r}

theorem finite_length_le [Finite V] (r : ℕ) :
    {w : Γ.RightAngledCoxeterGroup | Γ.rightAngledCoxeterSystem.length w ≤ r}.Finite := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have hf : ({ω : List V | ω.length ≤ r}).Finite := by
    have : {ω : List V | ω.length ≤ r} = ⋃ k ≤ r, {ω : List V | ω.length = k} := by
      ext ω; simp
    rw [this]
    refine (Set.finite_le_nat r).biUnion fun k _ ↦
      (Set.finite_univ.image (List.ofFn : (Fin k → V) → List V)).subset fun l hl ↦ ?_
    refine ⟨fun i ↦ l[i.val]'(hl.symm ▸ i.isLt), Set.mem_univ _,
      List.ext_getElem (List.length_ofFn.trans hl.symm) fun i h1 h2 ↦ by simp⟩
  refine (hf.image Γ.rightAngledCoxeterSystem.wordProd).subset fun w hw ↦ ?_
  obtain ⟨ω, hω, rfl⟩ := Γ.rightAngledCoxeterSystem.exists_isReduced w
  exact ⟨ω, by simpa [hω.eq] using hw, rfl⟩

theorem finite_davisCubes_subset_finite {S : Set Γ.RightAngledCoxeterGroup}
    (hS : S.Finite) : {σ : Finset Γ.RightAngledCoxeterGroup | (σ : Set _) ⊆ S}.Finite := by
  classical
  refine (hS.toFinset.powerset.finite_toSet).subset fun σ hσ ↦ ?_
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro x hx
  exact hS.mem_toFinset.mpr (hσ hx)

theorem finite_davisCubicalBall [Finite V] (w₀ : Γ.RightAngledCoxeterGroup) (r : ℕ) :
    (Γ.davisCubicalBall w₀ r).Finite := by
  refine (Γ.finite_davisCubes_subset_finite
    ((Γ.finite_length_le r).image fun x ↦ w₀ * x)).subset fun σ hσ w hw ↦ ?_
  exact ⟨w₀⁻¹ * w, hσ.2 w hw, mul_inv_cancel_left w₀ w⟩

theorem finite_davisTwoNeighborhood [Finite V] (w₀ : Γ.RightAngledCoxeterGroup) :
    (Γ.davisTwoNeighborhood w₀).Finite := by
  let : Fintype V := Fintype.ofFinite V
  refine (Γ.finite_davisCubicalBall w₀ (2 * Fintype.card V)).subset fun σ hσ ↦ ⟨hσ.1, ?_⟩
  rcases hσ.2 with ⟨τ₁, ⟨u₁, S₁, hS₁, hτ₁⟩, τ₂, ⟨u₂, S₂, hS₂, hτ₂⟩, hw₀, ⟨x, hx⟩, hστ₂⟩
  rcases hx with ⟨hx₁, hx₂⟩
  have h₁ := Γ.eq_coset_of_mem_davisCubes hw₀ hτ₁
  have h₂ := Γ.eq_coset_of_mem_davisCubes hx₂ hτ₂
  intro w hw
  have hwτ₂ : w ∈ τ₂ := hστ₂ hw
  have hx₁' : w₀⁻¹ * x ∈ Γ.rightAngledCoxeterSystem.parabolic (S₁ : Set V) := by
    rw [h₁] at hx₁
    rcases hx₁ with ⟨a, ha, hax⟩
    rwa [← hax, inv_mul_cancel_left]
  have hw₂' : x⁻¹ * w ∈ Γ.rightAngledCoxeterSystem.parabolic (S₂ : Set V) := by
    rw [← Finset.mem_coe, h₂] at hwτ₂
    rcases hwτ₂ with ⟨b, hb, hbw⟩
    rwa [← hbw, inv_mul_cancel_left]
  have hlen_prod : ∀ (T : Finset V) (hT : Γ.IsClique (T : Set V)),
      Γ.rightAngledCoxeterSystem.length (Γ.racgProd T hT) ≤ T.card := by
    classical
    intro T
    induction T using Finset.induction with
    | empty => intro hT; simp [racgProd_empty]
    | insert a s ha ih =>
      intro hT
      have hs : Γ.IsClique (s : Set V) :=
        fun _ hu _ hv huv ↦ hT (by simp [hu]) (by simp [hv]) huv
      have hih := ih hs
      rw [racgProd_insert Γ ha hT hs, Finset.card_insert_of_notMem ha]
      have hm := Γ.rightAngledCoxeterSystem.length_mul_le (Γ.racgSimple a) (Γ.racgProd s hs)
      have ha1 : Γ.rightAngledCoxeterSystem.length (Γ.racgSimple a) = 1 := by
        rw [Γ.racgSimple_def, CoxeterSystem.length_simple]
      omega
  have hlen_par : ∀ {S : Finset V} (hS : Γ.IsClique (S : Set V)) {z : Γ.RightAngledCoxeterGroup},
      z ∈ Γ.rightAngledCoxeterSystem.parabolic (S : Set V) →
      Γ.rightAngledCoxeterSystem.length z ≤ Fintype.card V := by
    intro S hS z hz
    obtain ⟨T, -, hT, rfl⟩ := exists_finset_prod_of_mem_parabolic Γ hS hz
    exact (hlen_prod T hT).trans (Finset.card_le_univ T)
  have heq : w₀⁻¹ * w = (w₀⁻¹ * x) * (x⁻¹ * w) := by group
  rw [heq]
  have hm := Γ.rightAngledCoxeterSystem.length_mul_le (w₀⁻¹ * x) (x⁻¹ * w)
  have h1 := hlen_par hS₁ hx₁'
  have h2 := hlen_par hS₂ hw₂'
  omega

end DavisCubeAPI

/-! ### 3. RACG products, length, and right-descent factorization -/

section RightDescent

variable {V : Type*} (Γ : SimpleGraph V)

theorem isClique_subset {S T : Finset V} (hT : Γ.IsClique (T : Set V)) (hST : S ⊆ T) :
    Γ.IsClique (S : Set V) :=
  fun _ ha _ hb hab ↦ hT (hST ha) (hST hb) hab

theorem isClique_symmDiff [DecidableEq V] {S T : Finset V}
    (hST : Γ.IsClique ((S ∪ T : Finset V) : Set V)) :
    Γ.IsClique ((symmDiff S T : Finset V) : Set V) :=
  Γ.isClique_subset hST (fun _ hv ↦ Finset.mem_coe.mpr (Finset.mem_union.mpr
    ((Finset.mem_symmDiff.mp (Finset.mem_coe.mp hv)).imp And.left And.left)))

theorem racgProd_congr {A B : Finset V} (hAB : A = B) (hA : Γ.IsClique (A : Set V))
    (hB : Γ.IsClique (B : Set V)) : Γ.racgProd A hA = Γ.racgProd B hB := by
  subst hAB; rfl

theorem racgProd_singleton (s : V) :
    Γ.racgProd ({s} : Finset V) (by simp) = Γ.racgSimple s := by
  classical
  have h1 : Γ.racgProd (insert s (∅ : Finset V)) (by simp) =
      Γ.racgSimple s * Γ.racgProd ∅ (by simp) :=
    racgProd_insert Γ (Finset.notMem_empty s) (by simp) (by simp)
  change Γ.racgProd (insert s (∅ : Finset V)) (by simp) = Γ.racgSimple s
  rw [h1, racgProd_empty, mul_one]

/-- Exact Coxeter word length of a commuting clique product `Γ.racgProd T hT`. -/
theorem length_racgProd {T : Finset V} (hT : Γ.IsClique (T : Set V)) :
    Γ.rightAngledCoxeterSystem.length (Γ.racgProd T hT) = T.card := by
  classical
  refine le_antisymm ?_ ?_
  · induction T using Finset.induction with
    | empty => simp [racgProd_empty]
    | insert a s ha ih =>
      have hs : Γ.IsClique (s : Set V) := Γ.isClique_subset hT (Finset.subset_insert a s)
      rw [racgProd_insert Γ ha hT hs, Finset.card_insert_of_notMem ha]
      have hm := Γ.rightAngledCoxeterSystem.length_mul_le (Γ.racgSimple a) (Γ.racgProd s hs)
      have ha1 : Γ.rightAngledCoxeterSystem.length (Γ.racgSimple a) = 1 := by
        rw [Γ.racgSimple_def, CoxeterSystem.length_simple]
      have := ih hs
      omega
  · obtain ⟨ω, hred, hω⟩ := Γ.rightAngledCoxeterSystem.exists_isReduced (Γ.racgProd T hT)
    have hsub : T ⊆ ω.toFinset := by
      intro v hvT
      rw [List.mem_toFinset]
      by_contra hvω
      have h0 : ∀ (l : List V), v ∉ l →
          Multiplicative.toAdd (Γ.racgAbelianization
            (Γ.rightAngledCoxeterSystem.wordProd l)) v = 0 := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          have hne : v ≠ a := fun h ↦ hl (h ▸ List.mem_cons_self)
          rw [CoxeterSystem.wordProd_cons, ← Γ.racgSimple_def, map_mul, toAdd_mul, Pi.add_apply,
            Γ.racgAbelianization_racgSimple, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
            ih (fun h ↦ hl (List.mem_cons_of_mem a h)), zero_add]
      have h1 := congrArg (fun z ↦ Multiplicative.toAdd (Γ.racgAbelianization z) v) hω
      rw [Γ.racgAbelianization_racgProd hT, ite_eq_left_iff.mpr (fun h ↦ absurd hvT h),
        h0 ω hvω] at h1
      exact absurd h1 (by decide)
    calc T.card ≤ ω.toFinset.card := Finset.card_le_card hsub
      _ ≤ ω.length := List.toFinset_card_le ω
      _ = Γ.rightAngledCoxeterSystem.length (Γ.racgProd T hT) := by rw [hω, hred.eq]

/-- Product of two commuting clique products inside a common clique equals the product over the
symmetric difference. -/
theorem racgProd_mul_racgProd [DecidableEq V] {S T : Finset V}
    (hS : Γ.IsClique (S : Set V)) (hT : Γ.IsClique (T : Set V))
    (hST : Γ.IsClique ((S ∪ T : Finset V) : Set V)) :
    Γ.racgProd S hS * Γ.racgProd T hT =
      Γ.racgProd (symmDiff S T) (Γ.isClique_symmDiff hST) := by
  have hmem1 : Γ.racgProd S hS * Γ.racgProd T hT ∈
      Γ.rightAngledCoxeterSystem.parabolic ((S ∪ T : Finset V) : Set V) :=
    Subgroup.mul_mem _ (Γ.racgProd_mem_parabolic hS (by simp))
      (Γ.racgProd_mem_parabolic hT (by simp))
  have hmem2 : Γ.racgProd (symmDiff S T) (Γ.isClique_symmDiff hST) ∈
      Γ.rightAngledCoxeterSystem.parabolic ((S ∪ T : Finset V) : Set V) :=
    Γ.racgProd_mem_parabolic _ (fun _ hv ↦ Finset.mem_coe.mpr (Finset.mem_union.mpr
      ((Finset.mem_symmDiff.mp (Finset.mem_coe.mp hv)).imp And.left And.left)))
  refine Γ.injOn_racgAbelianization_parabolic hST hmem1 hmem2 (Multiplicative.toAdd.injective ?_)
  ext v
  simp only [map_mul, toAdd_mul, Pi.add_apply, Γ.racgAbelianization_racgProd]
  by_cases hvS : v ∈ S <;> by_cases hvT : v ∈ T <;>
    simp [hvS, hvT, Finset.mem_symmDiff, (by decide : (1 : ZMod 2) + 1 = 0)]

/-- Finset of right descents of `u : W(Γ)` when `V` is finite. -/
noncomputable def rightDescentFinset [Fintype V] (u : Γ.RightAngledCoxeterGroup) :
    Finset V := by
  classical
  exact Finset.univ.filter fun s ↦ Γ.rightAngledCoxeterSystem.IsRightDescent u s

theorem mem_rightDescentFinset_iff [Fintype V] {u : Γ.RightAngledCoxeterGroup} {s : V} :
    s ∈ Γ.rightDescentFinset u ↔ Γ.rightAngledCoxeterSystem.IsRightDescent u s := by
  classical
  simp [rightDescentFinset]

theorem isClique_rightDescentFinset [Fintype V] (u : Γ.RightAngledCoxeterGroup) :
    Γ.IsClique (Γ.rightDescentFinset u : Set V) := by
  intro _ ha _ hb hab
  rw [Finset.mem_coe, Γ.mem_rightDescentFinset_iff] at ha hb
  exact Γ.isClique_rightDescentSet u ha hb hab

theorem eq_minimalCosetRep_mul_racgProd [Fintype V] (u : Γ.RightAngledCoxeterGroup) :
    let S := Γ.rightDescentFinset u
    let m := Γ.rightAngledCoxeterSystem.minimalCosetRep (S : Set V) u
    Γ.rightAngledCoxeterSystem.IsMinimalCosetRep (S : Set V) m ∧
      u = m * Γ.racgProd S (Γ.isClique_rightDescentFinset u) ∧
      Γ.rightAngledCoxeterSystem.length u = Γ.rightAngledCoxeterSystem.length m + S.card := by
  classical
  intro S m
  have hm : Γ.rightAngledCoxeterSystem.IsMinimalCosetRep (S : Set V) m :=
    Γ.rightAngledCoxeterSystem.isMinimalCosetRep_minimalCosetRep (S : Set V) u
  have hmu : m⁻¹ * u ∈ Γ.rightAngledCoxeterSystem.parabolic (S : Set V) := by
    simpa using Subgroup.inv_mem _ (Γ.rightAngledCoxeterSystem.inv_mul_minimalCosetRep_mem
      (S : Set V) u)
  have hS := Γ.isClique_rightDescentFinset u
  obtain ⟨T, hTS, hT, hTeq⟩ := exists_finset_prod_of_mem_parabolic Γ hS hmu
  have hTS' : T ⊆ S := by simpa using hTS
  have hTeqS : T = S := by
    refine Finset.Subset.antisymm hTS' fun s hs ↦ ?_
    by_contra hsT
    have hnot : ¬ Γ.rightAngledCoxeterSystem.IsRightDescent (Γ.racgProd T hT) s := by
      rw [CoxeterSystem.isRightDescent_iff, ← Γ.racgSimple_def]
      have hST : Γ.IsClique ((T ∪ {s} : Finset V) : Set V) :=
        Γ.isClique_subset hS (Finset.union_subset hTS' (Finset.singleton_subset_iff.mpr hs))
      have hmul : Γ.racgProd T hT * Γ.racgSimple s =
          Γ.racgProd (symmDiff T {s}) (Γ.isClique_symmDiff hST) := by
        rw [← Γ.racgProd_singleton s]
        exact Γ.racgProd_mul_racgProd hT (by simp) hST
      rw [hmul, Γ.length_racgProd, Γ.length_racgProd]
      have hcard : (symmDiff T {s}).card = T.card + 1 := by
        have : symmDiff T {s} = insert s T := by
          ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
          exact ⟨fun h ↦ h.elim (fun h ↦ Or.inr h.1) (fun h ↦ Or.inl h.1),
            fun h ↦ h.elim (fun h ↦ Or.inr ⟨h, h ▸ hsT⟩)
              (fun h ↦ Or.inl ⟨h, fun h' ↦ hsT (h' ▸ h)⟩)⟩
        rw [this, Finset.card_insert_of_notMem hsT]
      omega
    have hnd := Γ.rightAngledCoxeterSystem.not_isRightDescent_mul_of_isMinimalCosetRep hm hmu
      (Γ.rightAngledCoxeterSystem.simple_mem_parabolic (by simpa using hs))
      (by rwa [← hTeq] at hnot)
    rw [mul_inv_cancel_left] at hnd
    exact hnd (Γ.mem_rightDescentFinset_iff.mp hs)
  have hu : u = m * Γ.racgProd S hS := by
    rw [← Γ.racgProd_congr hTeqS hT hS, ← hTeq, mul_inv_cancel_left]
  refine ⟨hm, hu, ?_⟩
  conv_lhs => rw [hu]
  rw [Γ.rightAngledCoxeterSystem.length_mul_of_isMinimalCosetRep hm
    (Γ.racgProd_mem_parabolic hS Subset.rfl), Γ.length_racgProd]

theorem length_mul_racgProd_of_subset_rightDescentFinset [Fintype V]
    {u : Γ.RightAngledCoxeterGroup} {T : Finset V}
    (hT : T ⊆ Γ.rightDescentFinset u) (hTcl : Γ.IsClique (T : Set V)) :
    Γ.rightAngledCoxeterSystem.length (u * Γ.racgProd T hTcl) =
      Γ.rightAngledCoxeterSystem.length u - T.card := by
  classical
  obtain ⟨hm, hu, hlen⟩ := Γ.eq_minimalCosetRep_mul_racgProd u
  set S := Γ.rightDescentFinset u
  have hS := Γ.isClique_rightDescentFinset u
  have hST : Γ.IsClique ((S ∪ T : Finset V) : Set V) := by
    rw [Finset.union_eq_left.mpr hT]; exact hS
  have hsymm : symmDiff S T = S \ T := by
    ext x; simp only [Finset.mem_symmDiff, Finset.mem_sdiff]; constructor
    · rintro (⟨hxS, hxT⟩ | ⟨hxT, hxS⟩)
      · exact ⟨hxS, hxT⟩
      · exact absurd (hT hxT) hxS
    · rintro ⟨hxS, hxT⟩; exact Or.inl ⟨hxS, hxT⟩
  have hdiff : Γ.IsClique ((S \ T : Finset V) : Set V) := Γ.isClique_subset hS Finset.sdiff_subset
  have hmul : u * Γ.racgProd T hTcl =
      Γ.rightAngledCoxeterSystem.minimalCosetRep (S : Set V) u * Γ.racgProd (S \ T) hdiff := by
    conv_lhs => rw [hu, mul_assoc, Γ.racgProd_mul_racgProd hS hTcl hST]
    exact congrArg _ (Γ.racgProd_congr hsymm _ hdiff)
  rw [hmul, Γ.rightAngledCoxeterSystem.length_mul_of_isMinimalCosetRep hm
    (Γ.racgProd_mem_parabolic hdiff (by simp)),
    Γ.length_racgProd, Finset.card_sdiff_of_subset hT, hlen]
  have := Finset.card_le_card hT
  omega

theorem davisTwoNeighborhood_mul_left [DecidableEq Γ.RightAngledCoxeterGroup]
    (w₀ : Γ.RightAngledCoxeterGroup) {σ : Finset Γ.RightAngledCoxeterGroup} :
    σ ∈ Γ.davisTwoNeighborhood w₀ ↔
      σ.image (w₀⁻¹ * ·) ∈ Γ.davisTwoNeighborhood 1 := by
  have himg : ∀ (a : Γ.RightAngledCoxeterGroup) (τ : Finset Γ.RightAngledCoxeterGroup),
      τ ∈ Γ.davisCubes → τ.image (a * ·) ∈ Γ.davisCubes := by
    rintro a τ ⟨u, S, hS, hτ⟩
    refine ⟨a * u, S, hS, ?_⟩
    rw [Finset.coe_image, hτ]
    ext y; simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by rw [mul_assoc]⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨u * x, ⟨x, hx, rfl⟩, by rw [mul_assoc]⟩
  constructor
  · rintro ⟨hσ, τ₁, hτ₁, τ₂, hτ₂, hw₀, ⟨x, hx₁, hx₂⟩, hστ₂⟩
    refine ⟨himg w₀⁻¹ σ hσ, τ₁.image (w₀⁻¹ * ·), himg w₀⁻¹ τ₁ hτ₁,
      τ₂.image (w₀⁻¹ * ·), himg w₀⁻¹ τ₂ hτ₂,
      Finset.mem_image.mpr ⟨w₀, hw₀, inv_mul_cancel w₀⟩,
      ⟨w₀⁻¹ * x, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hx₁, rfl⟩),
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hx₂, rfl⟩)⟩,
      Finset.image_subset_image hστ₂⟩
  · rintro ⟨hσ, τ₁, hτ₁, τ₂, hτ₂, hw₀, ⟨x, hx₁, hx₂⟩, hστ₂⟩
    have hid : (σ.image (w₀⁻¹ * ·)).image (w₀ * ·) = σ := by ext y; simp
    rw [← hid]
    refine ⟨himg w₀ _ hσ, τ₁.image (w₀ * ·), himg w₀ τ₁ hτ₁,
      τ₂.image (w₀ * ·), himg w₀ τ₂ hτ₂,
      Finset.mem_image.mpr ⟨1, hw₀, mul_one w₀⟩,
      ⟨w₀ * x, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hx₁, rfl⟩),
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hx₂, rfl⟩)⟩,
      Finset.image_subset_image hστ₂⟩

theorem rightDescentCube_mem_davisTwoNeighborhood [Fintype V]
    {w₀ v : Γ.RightAngledCoxeterGroup} {τ : Finset Γ.RightAngledCoxeterGroup}
    (hτ : τ ∈ Γ.davisTwoNeighborhood w₀) (hv : v ∈ τ) :
    Γ.davisCube v (Γ.rightDescentFinset (w₀⁻¹ * v))
      (Γ.isClique_rightDescentFinset (w₀⁻¹ * v)) ∈ Γ.davisTwoNeighborhood w₀ := by
  classical
  suffices h1 : ∀ {v' : Γ.RightAngledCoxeterGroup} {τ' : Finset Γ.RightAngledCoxeterGroup},
      τ' ∈ Γ.davisTwoNeighborhood 1 → v' ∈ τ' →
      Γ.davisCube v' (Γ.rightDescentFinset v') (Γ.isClique_rightDescentFinset v') ∈
        Γ.davisTwoNeighborhood 1 by
    have hτ' := (Γ.davisTwoNeighborhood_mul_left w₀).mp hτ
    have hv' : w₀⁻¹ * v ∈ τ.image (w₀⁻¹ * ·) := Finset.mem_image.mpr ⟨v, hv, rfl⟩
    have hres := h1 hτ' hv'
    rw [Γ.davisTwoNeighborhood_mul_left w₀]
    convert hres using 1
    ext y
    simp only [Finset.mem_image, Γ.mem_davisCube_iff]
    exact ⟨fun ⟨z, hz, hy⟩ ↦ by subst y; simpa [mul_assoc] using hz,
      fun hy ↦ ⟨w₀ * y, by simpa [mul_assoc] using hy, inv_mul_cancel_left w₀ y⟩⟩
  rintro v' τ' ⟨hτ', τ₁, hτ₁, τ₂, hτ₂, h1τ₁, ⟨x, hx₁, hx₂⟩, hτ'τ₂⟩ hv'
  obtain ⟨S₁, hS₁, rfl⟩ := Γ.exists_davisCube_eq hτ₁ h1τ₁
  obtain ⟨S₂, hS₂, rfl⟩ := Γ.exists_davisCube_eq hτ₂ (Finset.mem_coe.mp hx₂)
  set m := Γ.rightAngledCoxeterSystem.minimalCosetRep (S₂ : Set V) x
  have hm_rep : Γ.rightAngledCoxeterSystem.IsMinimalCosetRep (S₂ : Set V) m :=
    Γ.rightAngledCoxeterSystem.isMinimalCosetRep_minimalCosetRep (S₂ : Set V) x
  have hxm : x⁻¹ * m ∈ Γ.rightAngledCoxeterSystem.parabolic (S₂ : Set V) :=
    Γ.rightAngledCoxeterSystem.inv_mul_minimalCosetRep_mem (S₂ : Set V) x
  have hm_mem_τ₁ : m ∈ Γ.davisCube 1 S₁ hS₁ := by
    rw [Γ.mem_davisCube_iff, inv_one, one_mul]
    have hx_par : x ∈ Γ.rightAngledCoxeterSystem.parabolic (S₁ : Set V) := by
      have := (Γ.mem_davisCube_iff hS₁).mp (Finset.mem_coe.mp hx₁)
      simpa using this
    let y := m⁻¹ * x
    have hy_par : y ∈ Γ.rightAngledCoxeterSystem.parabolic (S₂ : Set V) := by
      simpa [y] using Subgroup.inv_mem _ hxm
    obtain ⟨α, hα, hmα⟩ := Γ.rightAngledCoxeterSystem.exists_isReduced m
    obtain ⟨β, hβ, hyβ⟩ := Γ.rightAngledCoxeterSystem.exists_isReduced y
    have hxy : m * y = x := mul_inv_cancel_left m x
    have hlen : Γ.rightAngledCoxeterSystem.length (Γ.rightAngledCoxeterSystem.wordProd (α ++ β)) =
        (α ++ β).length := by
      rw [CoxeterSystem.wordProd_append, ← hmα, ← hyβ,
        Γ.rightAngledCoxeterSystem.length_mul_of_isMinimalCosetRep hm_rep hy_par,
        hmα, hyβ, hα.eq, hβ.eq, List.length_append]
    have hall := Γ.rightAngledCoxeterSystem.simple_mem_parabolic_of_isReduced (α ++ β) hlen
      (by rw [CoxeterSystem.wordProd_append, ← hmα, ← hyβ, hxy]; exact hx_par)
    rw [hmα]
    have hall' : ∀ b ∈ α, Γ.rightAngledCoxeterSystem.simple b ∈
        Γ.rightAngledCoxeterSystem.parabolic (S₁ : Set V) :=
      fun b hb ↦ hall b (List.mem_append_left _ hb)
    clear hxy hlen hmα hyβ hα hβ hall
    induction α with
    | nil => simp [CoxeterSystem.wordProd_nil]
    | cons a l ih =>
      rw [CoxeterSystem.wordProd_cons]
      exact mul_mem (hall' a List.mem_cons_self)
        (ih (fun b hb ↦ hall' b (List.mem_cons_of_mem a hb)))
  have hv₂ : v' ∈ Γ.davisCube x S₂ hS₂ := hτ'τ₂ hv'
  have hm_v' : m⁻¹ * v' ∈ Γ.rightAngledCoxeterSystem.parabolic (S₂ : Set V) := by
    have hvx := (Γ.mem_davisCube_iff hS₂).mp hv₂
    have hmv : m⁻¹ * v' = (m⁻¹ * x) * (x⁻¹ * v') := by group
    rw [hmv]
    exact Subgroup.mul_mem _ (by simpa using Subgroup.inv_mem _ hxm) hvx
  obtain ⟨T₂, hT₂S₂, hT₂, hT₂eq⟩ := exists_finset_prod_of_mem_parabolic Γ hS₂ hm_v'
  have hT₂S : T₂ ⊆ Γ.rightDescentFinset v' := by
    intro s hsT₂
    rw [Γ.mem_rightDescentFinset_iff, CoxeterSystem.isRightDescent_iff, ← Γ.racgSimple_def]
    have hv'eq : v' = m * Γ.racgProd T₂ hT₂ := by rw [← hT₂eq, mul_inv_cancel_left]
    have hT₂er : Γ.IsClique ((T₂.erase s : Finset V) : Set V) :=
      Γ.isClique_subset hT₂ (Finset.erase_subset _ _)
    have hsymm : symmDiff T₂ {s} = T₂.erase s := by
      ext z; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      exact ⟨fun h ↦ h.elim (fun ⟨hz, hzs⟩ ↦ ⟨hzs, hz⟩) (fun ⟨hzs, hz⟩ ↦ absurd (hzs ▸ hsT₂) hz),
        fun ⟨hzs, hz⟩ ↦ Or.inl ⟨hz, hzs⟩⟩
    have hT₂s_cl : Γ.IsClique ((T₂ ∪ {s} : Finset V) : Set V) := by
      rw [Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hsT₂)]; exact hT₂
    have hv's : v' * Γ.racgSimple s = m * Γ.racgProd (T₂.erase s) hT₂er := by
      rw [hv'eq, mul_assoc, ← Γ.racgProd_singleton s, Γ.racgProd_mul_racgProd hT₂ (by simp) hT₂s_cl]
      exact congrArg _ (Γ.racgProd_congr hsymm _ hT₂er)
    rw [hv's, hv'eq,
      Γ.rightAngledCoxeterSystem.length_mul_of_isMinimalCosetRep hm_rep
        (Γ.racgProd_mem_parabolic hT₂er (Set.Subset.trans (by simp) hT₂S₂)),
      Γ.rightAngledCoxeterSystem.length_mul_of_isMinimalCosetRep hm_rep
        (Γ.racgProd_mem_parabolic hT₂ hT₂S₂),
      Γ.length_racgProd, Γ.length_racgProd, Finset.card_erase_of_mem hsT₂]
    have := Finset.card_pos.mpr ⟨s, hsT₂⟩
    omega
  have hm_mem_cube : m ∈ Γ.davisCube v' (Γ.rightDescentFinset v')
      (Γ.isClique_rightDescentFinset v') := by
    rw [Γ.mem_davisCube_iff]
    have hmv : v'⁻¹ * m = Γ.racgProd T₂ hT₂ := by
      have hv'eq : v' = m * Γ.racgProd T₂ hT₂ := by rw [← hT₂eq, mul_inv_cancel_left]
      have hsq : Γ.racgProd T₂ hT₂ * Γ.racgProd T₂ hT₂ = 1 := by
        calc Γ.racgProd T₂ hT₂ * Γ.racgProd T₂ hT₂
            = Γ.racgProd (symmDiff T₂ T₂) _ := Γ.racgProd_mul_racgProd hT₂ hT₂ (by simpa using hT₂)
          _ = Γ.racgProd ∅ (by simp) := Γ.racgProd_congr (symmDiff_self T₂) _ (by simp)
          _ = 1 := racgProd_empty _ _
      calc v'⁻¹ * m = (Γ.racgProd T₂ hT₂)⁻¹ * m⁻¹ * m := by rw [hv'eq, mul_inv_rev]
        _ = (Γ.racgProd T₂ hT₂)⁻¹ := by simp
        _ = Γ.racgProd T₂ hT₂ := inv_eq_of_mul_eq_one_left hsq
    rw [hmv]
    exact Γ.racgProd_mem_parabolic hT₂ (Finset.coe_subset.mpr hT₂S)
  exact ⟨Γ.davisCube_mem_davisCubes _ _ _, Γ.davisCube 1 S₁ hS₁, Γ.davisCube_mem_davisCubes _ _ _,
    Γ.davisCube v' _ _, Γ.davisCube_mem_davisCubes _ _ _, Γ.self_mem_davisCube _ _ _,
    ⟨m, Finset.mem_coe.mpr hm_mem_τ₁, Finset.mem_coe.mpr hm_mem_cube⟩, Subset.rfl⟩

theorem davisCube_self_mul_racgProd {u : Γ.RightAngledCoxeterGroup} {S : Finset V}
    (hS : Γ.IsClique (S : Set V)) :
    Γ.davisCube (u * Γ.racgProd S hS) S hS = Γ.davisCube u S hS := by
  refine Γ.davisCube_eq_of_mem hS ?_
  rw [Γ.mem_davisCube_iff, inv_mul_cancel_left]
  exact Γ.racgProd_mem_parabolic hS (by simp)

end RightDescent

end SimpleGraph
