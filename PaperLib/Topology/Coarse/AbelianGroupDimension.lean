module

public import PaperLib.Topology.Coarse.CoarseGroup
public import PaperLib.Topology.Coarse.EuclideanDimension
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Dimension.Basic
import PaperLib.Topology.Coarse.Invariance
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Analysis.Real.Cardinality
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Asymptotic Dimension of Abelian Groups (Dranishnikov–Smith Theorem)

This module proves the Dranishnikov–Smith theorem for arbitrary abelian groups endowed with the
finitary group coarse structure: the asymptotic dimension of `(G, E_finitary)` equals the
torsion-free rank `r₀(G) ∈ WithTop ℕ`.

## Main declarations

- `CoarseSpace.torsionFreeRank` and `CoarseSpace.commGroupTorsionFreeRank`: torsion-free rank
  in `WithTop ℕ`, characterized via `ℤ`-linearly independent finite tuples and `Module.rank ℤ G`.
- `CoarseSpace.ofAddGroupIdealLeft_finitary_eq_ofPseudoMetricSpace_pi_int` and
  `CoarseSpace.asymptoticDim_finitary_pi_int`: the finitary coarse structure on `Fin d → ℤ`
  coincides with its `ℓ∞` metric coarse structure, hence has asymptotic dimension `d`.
- `CoarseSpace.isCoarseEmbedding_finitary_of_injective` and
  `CoarseSpace.isCoarseEquiv_finitary_of_surjective_of_finite_ker`: injective homomorphisms are
  coarse embeddings and surjective homomorphisms with finite kernel are coarse equivalences for
  the finitary coarse structure.
- `CoarseSpace.hasAsymptoticDimLE_finitary_of_forall_fg`: coset-lifting reduction from finitely
  generated subgroups to arbitrary groups.
- `CoarseSpace.asymptoticDim_finitary_addCommGroup` and
  `CoarseSpace.asymptoticDim_finitary_commGroup`: the Dranishnikov–Smith theorem
  `asdim(G, E_finitary) = r₀(G)`.
- Corollaries for `ℤ` (`asdim = 1`), `ℝ` (`asdim = ⊤`), and their coarse non-equivalence under
  finitary coarse structures.

## References

* Najmeh Khajoei, *Unified dynamical systems on coarse spaces*, arXiv:2105.02729 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Set
open scoped Cardinal

universe u

namespace CoarseSpace

/-! ### Torsion-free rank in `WithTop ℕ` -/

section TorsionFreeRank

/-- The **torsion-free rank** `r₀(G)` of an additive abelian group `G`, valued in `WithTop ℕ`,
defined as the natural-number truncation of `Module.rank ℤ G` when finite and `⊤` otherwise. -/
noncomputable def torsionFreeRank (G : Type*) [AddCommGroup G] : WithTop ℕ :=
  if Module.rank ℤ G < ℵ₀ then
    ((Module.rank ℤ G).toNat : WithTop ℕ)
  else
    ⊤

/-- Unfolding identity for `CoarseSpace.torsionFreeRank`. -/
theorem torsionFreeRank_def (G : Type*) [AddCommGroup G] :
    torsionFreeRank G =
      if Module.rank ℤ G < ℵ₀ then ((Module.rank ℤ G).toNat : WithTop ℕ) else ⊤ := by
  rfl

/-- The **torsion-free rank** of a multiplicative commutative group `G`, valued in `WithTop ℕ`. -/
noncomputable def commGroupTorsionFreeRank (G : Type*) [CommGroup G] : WithTop ℕ :=
  torsionFreeRank (Additive G)

/-- Unfolding identity for `CoarseSpace.commGroupTorsionFreeRank`. -/
theorem commGroupTorsionFreeRank_def (G : Type*) [CommGroup G] :
    commGroupTorsionFreeRank G = torsionFreeRank (Additive G) := by
  rfl

/-- When `Module.rank ℤ G < ℵ₀`, `torsionFreeRank G` equals `(Module.rank ℤ G).toNat`. -/
theorem torsionFreeRank_eq_rank_toNat {G : Type*} [AddCommGroup G]
    (h : Module.rank ℤ G < ℵ₀) :
    torsionFreeRank G = ((Module.rank ℤ G).toNat : WithTop ℕ) := by
  rw [torsionFreeRank_def]
  exact ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

/-- `torsionFreeRank G ≤ n` if and only if `Module.rank ℤ G ≤ n`. -/
theorem torsionFreeRank_le_natCast_iff_rank_le {G : Type*} [AddCommGroup G] {n : ℕ} :
    torsionFreeRank G ≤ (n : WithTop ℕ) ↔ Module.rank ℤ G ≤ (n : Cardinal) := by
  rw [torsionFreeRank_def]
  split_ifs with h
  · have hcast : ((Module.rank ℤ G).toNat : Cardinal) = Module.rank ℤ G :=
      Cardinal.cast_toNat_of_lt_aleph0 h
    constructor
    · intro hle
      have hle' : (Module.rank ℤ G).toNat ≤ n := by exact_mod_cast hle
      rw [← hcast]
      exact_mod_cast hle'
    · intro hle
      rw [← hcast] at hle
      have hle' : (Module.rank ℤ G).toNat ≤ n := by exact_mod_cast hle
      exact_mod_cast hle'
  · constructor
    · intro hle
      exact (WithTop.top_ne_coe (le_antisymm hle le_top)).elim
    · intro hle
      exact (h (lt_of_le_of_lt hle (Cardinal.natCast_lt_aleph0 (n := n)))).elim

/-- `n ≤ torsionFreeRank G` if and only if `(n : Cardinal) ≤ Module.rank ℤ G`. -/
theorem natCast_le_torsionFreeRank_iff_le_rank {G : Type*} [AddCommGroup G] {n : ℕ} :
    (n : WithTop ℕ) ≤ torsionFreeRank G ↔ (n : Cardinal) ≤ Module.rank ℤ G := by
  rw [torsionFreeRank_def]
  split_ifs with h
  · have hcast : ((Module.rank ℤ G).toNat : Cardinal) = Module.rank ℤ G :=
      Cardinal.cast_toNat_of_lt_aleph0 h
    constructor
    · intro hle
      have hle' : n ≤ (Module.rank ℤ G).toNat := by exact_mod_cast hle
      rw [← hcast]
      exact_mod_cast hle'
    · intro hle
      rw [← hcast] at hle
      have hle' : n ≤ (Module.rank ℤ G).toNat := by exact_mod_cast hle
      exact_mod_cast hle'
  · constructor
    · intro _
      exact (Cardinal.natCast_lt_aleph0 (n := n)).le.trans (not_lt.mp h)
    · intro _
      exact le_top

/-- `n ≤ torsionFreeRank G` if and only if `G` admits a `ℤ`-linearly independent `n`-tuple. -/
theorem natCast_le_torsionFreeRank_iff {G : Type u} [AddCommGroup G] {n : ℕ} :
    (n : WithTop ℕ) ≤ torsionFreeRank G ↔ ∃ v : Fin n → G, LinearIndependent ℤ v := by
  rw [natCast_le_torsionFreeRank_iff_le_rank]
  constructor
  · intro hle
    by_contra hno
    push Not at hno
    have hrank : Module.rank ℤ G < (n : Cardinal) := by
      cases n with
      | zero =>
        exact (hno Fin.elim0 linearIndependent_empty_type).elim
      | succ m =>
        have hle_m : Module.rank ℤ G ≤ (m : Cardinal) := by
          rw [Module.rank_def]
          refine ciSup_le' fun s ↦ ?_
          by_contra hgt
          have hge : ((m + 1 : ℕ) : Cardinal.{u}) ≤ #s.val := by
            rw [Nat.cast_add, Nat.cast_one]
            exact Cardinal.add_one_le_of_lt (lt_of_not_ge hgt)
          have hfin : Cardinal.lift.{u, 0} #(Fin (m + 1)) ≤ Cardinal.lift.{0, u} #s.val := by
            simpa using hge
          obtain ⟨f⟩ := Cardinal.lift_mk_le'.mp hfin
          exact hno (Subtype.val ∘ f) (s.property.comp f f.injective)
        exact lt_of_le_of_lt hle_m (by exact_mod_cast Nat.lt_succ_self m)
    exact (not_lt_of_ge hle) hrank
  · rintro ⟨v, hv⟩
    have h := hv.cardinal_lift_le_rank
    simpa using h

/-- `torsionFreeRank G ≤ n` if and only if no `(n + 1)`-tuple in `G` is `ℤ`-linearly
independent. -/
theorem torsionFreeRank_le_natCast_iff {G : Type u} [AddCommGroup G] {n : ℕ} :
    torsionFreeRank G ≤ (n : WithTop ℕ) ↔ ∀ v : Fin (n + 1) → G, ¬ LinearIndependent ℤ v := by
  constructor
  · intro hle v hv
    have hge : ((n + 1 : ℕ) : WithTop ℕ) ≤ torsionFreeRank G :=
      natCast_le_torsionFreeRank_iff.mpr ⟨v, hv⟩
    have hcontr : ((n + 1 : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ) := hge.trans hle
    exact Nat.not_succ_le_self n (by exact_mod_cast hcontr)
  · intro hno
    rw [torsionFreeRank_le_natCast_iff_rank_le, Module.rank_def]
    refine ciSup_le' fun s ↦ ?_
    by_contra hgt
    have hge : ((n + 1 : ℕ) : Cardinal.{u}) ≤ #s.val := by
      rw [Nat.cast_add, Nat.cast_one]
      exact Cardinal.add_one_le_of_lt (lt_of_not_ge hgt)
    have hfin : Cardinal.lift.{u, 0} #(Fin (n + 1)) ≤ Cardinal.lift.{0, u} #s.val := by
      simpa using hge
    obtain ⟨f⟩ := Cardinal.lift_mk_le'.mp hfin
    exact hno (Subtype.val ∘ f) (s.property.comp f f.injective)

/-- `torsionFreeRank G = ⊤` if and only if `G` admits `ℤ`-linearly independent `n`-tuples for
every `n : ℕ`. -/
theorem torsionFreeRank_eq_top_iff {G : Type*} [AddCommGroup G] :
    torsionFreeRank G = ⊤ ↔ ∀ n : ℕ, ∃ v : Fin n → G, LinearIndependent ℤ v := by
  constructor
  · intro htop n
    exact natCast_le_torsionFreeRank_iff.mp (by rw [htop]; exact le_top)
  · intro hall
    by_contra hne
    rcases WithTop.ne_top_iff_exists.mp hne with ⟨n, hn⟩
    have hle : torsionFreeRank G ≤ (n : WithTop ℕ) := hn.symm.le
    obtain ⟨v, hv⟩ := hall (n + 1)
    exact (torsionFreeRank_le_natCast_iff.mp hle) v hv

end TorsionFreeRank

/-! ### Finitary coarse structure on `Fin d → ℤ` -/

section PiInt

private theorem dist_add_left_pi_int (d : ℕ) (g x y : Fin d → ℤ) :
    dist (g + x) (g + y) = dist x y := by
  simp [dist_eq_norm, add_sub_add_left_eq_sub]

/-- On `Fin d → ℤ`, the finitary left additive coarse structure coincides with the pseudometric
coarse structure induced by the `ℓ∞` metric. -/
theorem ofAddGroupIdealLeft_finitary_eq_ofPseudoMetricSpace_pi_int (d : ℕ) :
    ofAddGroupIdealLeft (AddGroupIdeal.finitary (Fin d → ℤ)) =
      ofPseudoMetricSpace (Fin d → ℤ) := by
  rw [← ofAddGroupIdealLeft_ofPseudoMetric_eq (dist_add_left_pi_int d)]
  congr 1
  ext H
  rw [AddGroupIdeal.mem_finitary_iff, AddGroupIdeal.mem_ofPseudoMetric_iff]
  constructor
  · intro hH
    let s : Finset (Fin d → ℤ) := hH.toFinset
    let R : NNReal := s.sup fun x ↦ nnDist (0 : Fin d → ℤ) x
    refine ⟨(R : ℝ), NNReal.coe_nonneg R, fun x hx ↦ ?_⟩
    have hmem : x ∈ s := hH.mem_toFinset.mpr hx
    have hle : nnDist (0 : Fin d → ℤ) x ≤ R :=
      Finset.le_sup (f := fun y ↦ nnDist (0 : Fin d → ℤ) y) hmem
    exact_mod_cast hle
  · rintro ⟨R, _, hR⟩
    let M : ℤ := ⌈R⌉
    have hsub : H ⊆ Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-M) M) := by
      intro x hx i _
      have hi : dist (0 : ℤ) (x i) ≤ R :=
        (dist_le_pi_dist (0 : Fin d → ℤ) x i).trans (hR x hx)
      have habs : |(x i : ℝ)| ≤ R := by
        simpa [Int.dist_eq, abs_neg] using hi
      have hleM : |(x i : ℝ)| ≤ (M : ℝ) := habs.trans (Int.le_ceil R)
      rw [abs_le] at hleM
      exact ⟨by exact_mod_cast hleM.1, by exact_mod_cast hleM.2⟩
    exact ((Set.Finite.pi fun _ : Fin d ↦ Set.finite_Icc (-M) M)).subset hsub

/-- The asymptotic dimension of `Fin d → ℤ` with the finitary coarse structure equals `d`. -/
theorem asymptoticDim_finitary_pi_int (d : ℕ) :
    @asymptoticDim (Fin d → ℤ) (ofAddGroupIdealLeft (AddGroupIdeal.finitary (Fin d → ℤ))) =
      (d : WithTop ℕ) := by
  rw [ofAddGroupIdealLeft_finitary_eq_ofPseudoMetricSpace_pi_int d]
  exact Metric.asymptoticDim_pi_int d

end PiInt

/-! ### Homomorphisms, finite-kernel quotients, and finitary coarse maps -/

section FinitaryMaps

private theorem finite_preimage_of_finite_ker {G H : Type*} [AddGroup G] [AddGroup H]
    (f : G →+ H) (hker : (f.ker : Set G).Finite) {K : Set H} (hK : K.Finite) :
    (f ⁻¹' K).Finite := by
  have hEq : f ⁻¹' K = ⋃ b ∈ K, f ⁻¹' {b} := by
    ext x
    simp
  rw [hEq]
  refine hK.biUnion fun b _ ↦ ?_
  by_cases hne : (f ⁻¹' {b}).Nonempty
  · obtain ⟨g₀, hg₀⟩ := hne
    have hfiber : f ⁻¹' {b} = (fun k : G ↦ g₀ + k) '' (f.ker : Set G) := by
      ext x
      constructor
      · intro hx
        refine ⟨-g₀ + x, ?_, by simp⟩
        change f (-g₀ + x) = 0
        rw [map_add, map_neg, Set.mem_preimage, Set.mem_singleton_iff] at *
        rw [hg₀, hx, neg_add_cancel]
      · rintro ⟨k, hk, rfl⟩
        change f (g₀ + k) = b
        rw [map_add, show f k = 0 from hk, add_zero]
        exact hg₀
    rw [hfiber]
    exact hker.image _
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

/-- Every additive group homomorphism is bornologous for the finitary coarse structures. -/
theorem isBornologous_finitary_of_addMonoidHom {G H : Type*} [AddGroup G] [AddGroup H]
    (f : G →+ H) :
    @IsBornologous G H (ofAddGroupIdealLeft (AddGroupIdeal.finitary G))
      (ofAddGroupIdealLeft (AddGroupIdeal.finitary H)) f := by
  let : CoarseSpace G := ofAddGroupIdealLeft (AddGroupIdeal.finitary G)
  let : CoarseSpace H := ofAddGroupIdealLeft (AddGroupIdeal.finitary H)
  rw [isBornologous_iff]
  intro E hE
  obtain ⟨F, hF, hsub⟩ := isControlled_ofAddGroupIdealLeft_finitary_iff.mp hE
  refine isControlled_ofAddGroupIdealLeft_finitary_iff.mpr ⟨f '' F, hF.image f, ?_⟩
  rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
  obtain ⟨a, ha, hEq⟩ := mem_leftAddGroupEntourage_iff.mp (hsub hxy)
  dsimp only at hEq
  subst hEq
  exact mem_leftAddGroupEntourage_iff.mpr ⟨f a, ⟨a, ha, rfl⟩, by simp [map_add]⟩

/-- An additive group homomorphism with finite kernel is a coarse embedding for the finitary
coarse structures. -/
theorem isCoarseEmbedding_finitary_of_finite_ker {G H : Type*} [AddGroup G] [AddGroup H]
    (f : G →+ H) (hker : (f.ker : Set G).Finite) :
    @IsCoarseEmbedding G H (ofAddGroupIdealLeft (AddGroupIdeal.finitary G))
      (ofAddGroupIdealLeft (AddGroupIdeal.finitary H)) f := by
  let : CoarseSpace G := ofAddGroupIdealLeft (AddGroupIdeal.finitary G)
  let : CoarseSpace H := ofAddGroupIdealLeft (AddGroupIdeal.finitary H)
  rw [isCoarseEmbedding_iff]
  refine ⟨isBornologous_finitary_of_addMonoidHom f, fun F hF ↦ ?_⟩
  obtain ⟨K, hK, hsub⟩ := isControlled_ofAddGroupIdealLeft_finitary_iff.mp hF
  refine isControlled_ofAddGroupIdealLeft_finitary_iff.mpr
    ⟨f ⁻¹' K, finite_preimage_of_finite_ker f hker hK, ?_⟩
  rintro ⟨x, y⟩ hxy
  rw [mem_leftAddGroupEntourage_iff_neg_add]
  have hmem : (f x, f y) ∈ leftAddGroupEntourage K := hsub hxy
  rw [mem_leftAddGroupEntourage_iff_neg_add] at hmem
  change f (-x + y) ∈ K
  simpa [map_add, map_neg] using hmem

/-- An injective additive group homomorphism is a coarse embedding for the finitary coarse
structures. -/
theorem isCoarseEmbedding_finitary_of_injective {G H : Type*} [AddGroup G] [AddGroup H]
    (f : G →+ H) (hf : Function.Injective f) :
    @IsCoarseEmbedding G H (ofAddGroupIdealLeft (AddGroupIdeal.finitary G))
      (ofAddGroupIdealLeft (AddGroupIdeal.finitary H)) f := by
  refine isCoarseEmbedding_finitary_of_finite_ker f ?_
  have hker : (f.ker : Set G) = {0} := by
    ext x
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ hf (hx.trans (map_zero f).symm), fun hx ↦ hx ▸ map_zero f⟩
  rw [hker]
  exact Set.finite_singleton 0

/-- A surjective additive group homomorphism with finite kernel is a coarse equivalence for the
finitary coarse structures. -/
theorem isCoarseEquiv_finitary_of_surjective_of_finite_ker {G H : Type*} [AddGroup G] [AddGroup H]
    (f : G →+ H) (hsurj : Function.Surjective f) (hker : (f.ker : Set G).Finite) :
    @IsCoarseEquiv G H (ofAddGroupIdealLeft (AddGroupIdeal.finitary G))
      (ofAddGroupIdealLeft (AddGroupIdeal.finitary H)) f := by
  let : CoarseSpace G := ofAddGroupIdealLeft (AddGroupIdeal.finitary G)
  let : CoarseSpace H := ofAddGroupIdealLeft (AddGroupIdeal.finitary H)
  let g : H → G := Function.surjInv hsurj
  have hfg : ∀ y : H, f (g y) = y := Function.surjInv_eq hsurj
  rw [isCoarseEquiv_iff]
  refine ⟨isBornologous_finitary_of_addMonoidHom f, g, ?_, ?_, ?_⟩
  · rw [isBornologous_iff]
    intro F hF
    obtain ⟨K, hK, hsub⟩ := isControlled_ofAddGroupIdealLeft_finitary_iff.mp hF
    refine isControlled_ofAddGroupIdealLeft_finitary_iff.mpr
      ⟨f ⁻¹' K, finite_preimage_of_finite_ker f hker hK, ?_⟩
    rintro _ ⟨⟨u, v⟩, huv, rfl⟩
    rw [mem_leftAddGroupEntourage_iff_neg_add]
    have hmem : -u + v ∈ K := (mem_leftAddGroupEntourage_iff_neg_add).mp (hsub huv)
    change f (-g u + g v) ∈ K
    simpa [map_add, map_neg, hfg u, hfg v] using hmem
  · rw [isCoarselyClose_iff]
    refine isControlled_ofAddGroupIdealLeft_finitary_iff.mpr ⟨(f.ker : Set G), hker, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [mem_leftAddGroupEntourage_iff_neg_add]
    change f (-g (f x) + x) = 0
    simp [map_add, map_neg, hfg (f x)]
  · have hcomp : f ∘ g = id := funext hfg
    rw [hcomp]

/-- An additive group isomorphism is a coarse equivalence for the finitary coarse structures. -/
theorem isCoarseEquiv_finitary_of_addEquiv {G H : Type*} [AddGroup G] [AddGroup H] (e : G ≃+ H) :
    @IsCoarseEquiv G H (ofAddGroupIdealLeft (AddGroupIdeal.finitary G))
      (ofAddGroupIdealLeft (AddGroupIdeal.finitary H)) e := by
  refine isCoarseEquiv_finitary_of_surjective_of_finite_ker e.toAddMonoidHom e.surjective ?_
  have hker : (e.toAddMonoidHom.ker : Set G) = {0} := by
    ext x
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ e.injective (hx.trans (map_zero e.toAddMonoidHom).symm),
      fun hx ↦ hx ▸ map_zero e.toAddMonoidHom⟩
  rw [hker]
  exact Set.finite_singleton 0

/-- The canonical bijection `Additive.ofMul : G → Additive G` is a coarse equivalence between
the multiplicative and additive finitary coarse structures. -/
theorem isCoarseEquiv_finitary_additiveOfMul (G : Type*) [Group G] :
    @IsCoarseEquiv G (Additive G) (ofGroupIdealLeft (GroupIdeal.finitary G))
      (ofAddGroupIdealLeft (AddGroupIdeal.finitary (Additive G))) Additive.ofMul := by
  let : CoarseSpace G := ofGroupIdealLeft (GroupIdeal.finitary G)
  let : CoarseSpace (Additive G) := ofAddGroupIdealLeft (AddGroupIdeal.finitary (Additive G))
  rw [isCoarseEquiv_iff]
  refine ⟨?_, Additive.toMul, ?_, IsCoarselyClose.refl id, IsCoarselyClose.refl id⟩
  · rw [isBornologous_iff]
    intro E hE
    obtain ⟨F, hF, hsub⟩ := isControlled_ofGroupIdealLeft_finitary_iff.mp hE
    refine isControlled_ofAddGroupIdealLeft_finitary_iff.mpr
      ⟨Additive.ofMul '' F, hF.image _, ?_⟩
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    obtain ⟨a, ha, hEq⟩ := mem_leftGroupEntourage_iff.mp (hsub hxy)
    dsimp only at hEq
    subst hEq
    exact mem_leftAddGroupEntourage_iff.mpr ⟨Additive.ofMul a, ⟨a, ha, rfl⟩, rfl⟩
  · rw [isBornologous_iff]
    intro E hE
    obtain ⟨F, hF, hsub⟩ := isControlled_ofAddGroupIdealLeft_finitary_iff.mp hE
    refine isControlled_ofGroupIdealLeft_finitary_iff.mpr
      ⟨Additive.toMul '' F, hF.image _, ?_⟩
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    obtain ⟨a, ha, hEq⟩ := mem_leftAddGroupEntourage_iff.mp (hsub hxy)
    dsimp only at hEq
    subst hEq
    exact mem_leftGroupEntourage_iff.mpr ⟨Additive.toMul a, ⟨a, ha, rfl⟩, rfl⟩

end FinitaryMaps

/-! ### Coset-lifting reduction from finitely generated subgroups -/

section CosetLifting

/-- If every finitely generated subgroup `H ≤ G` has asymptotic dimension at most `n` with respect
to its finitary coarse structure, then so does `G`. -/
theorem hasAsymptoticDimLE_finitary_of_forall_fg {n : ℕ} {G : Type*} [AddGroup G]
    (hfg : ∀ H : AddSubgroup G, H.FG →
      @HasAsymptoticDimLE n H (ofAddGroupIdealLeft (AddGroupIdeal.finitary H))) :
    @HasAsymptoticDimLE n G (ofAddGroupIdealLeft (AddGroupIdeal.finitary G)) := by
  let : CoarseSpace G := ofAddGroupIdealLeft (AddGroupIdeal.finitary G)
  rw [hasAsymptoticDimLE_def, hasAsymptoticDimLESet_def]
  intro E hE
  obtain ⟨F, hF, hEsub⟩ := isControlled_ofAddGroupIdealLeft_finitary_iff.mp hE
  let H : AddSubgroup G := AddSubgroup.closure F
  have hHFG : H.FG := (AddSubgroup.fg_iff H).mpr ⟨F, rfl, hF⟩
  let : CoarseSpace H := ofAddGroupIdealLeft (AddGroupIdeal.finitary H)
  let F_H : Set H := ((↑) : H → G) ⁻¹' F
  have hF_H : F_H.Finite := hF.preimage Subtype.val_injective.injOn
  let E_H : SetRel H H := leftAddGroupEntourage F_H
  have hE_H : @IsControlled H (ofAddGroupIdealLeft (AddGroupIdeal.finitary H)) E_H :=
    isControlled_ofAddGroupIdealLeft_finitary_iff.mpr ⟨F_H, hF_H, Subset.rfl⟩
  obtain ⟨𝒞, hBddH, hMultH, hCovH⟩ :=
    (hasAsymptoticDimLESet_def n Set.univ).mp ((hasAsymptoticDimLE_def n H).mp (hfg H hHFG))
      E_H hE_H
  let r : (G ⧸ H) → G := Quotient.out
  let U : (G ⧸ H) × 𝒞 → Set G := fun p ↦ (fun h : H ↦ r p.1 + (h : G)) '' (p.2 : Set H)
  refine exists_set_cover_of_indexed U ?_ ?_ ?_
  · rw [isUniformlyBoundedFamily_iff] at hBddH ⊢
    obtain ⟨K, hK, hKsub⟩ := isControlled_ofAddGroupIdealLeft_finitary_iff.mp hBddH
    refine isControlled_ofAddGroupIdealLeft_finitary_iff.mpr
      ⟨((↑) : H → G) '' K, hK.image _, ?_⟩
    rintro ⟨x, y⟩ hxy
    simp only [Set.mem_iUnion, Set.mem_prod] at hxy
    obtain ⟨⟨q, s⟩, ⟨h₁, hh₁, rfl⟩, ⟨h₂, hh₂, rfl⟩⟩ := hxy
    have h12 : (h₁, h₂) ∈ leftAddGroupEntourage K :=
      hKsub (Set.mem_iUnion.mpr ⟨s, hh₁, hh₂⟩)
    obtain ⟨k, hk, hEq⟩ := mem_leftAddGroupEntourage_iff.mp h12
    refine mem_leftAddGroupEntourage_iff.mpr ⟨(k : G), ⟨k, hk, rfl⟩, ?_⟩
    have hEq' : (h₂ : G) = (h₁ : G) + (k : G) := congrArg Subtype.val hEq
    dsimp only
    rw [hEq', add_assoc]
  · rw [hasCoarseMultiplicityLE_def] at hMultH ⊢
    intro x
    let q : G ⧸ H := (x : G ⧸ H)
    have hmemH : -r q + x ∈ H := QuotientAddGroup.eq.mp (Quotient.out_eq q)
    let h₀ : H := ⟨-r q + x, hmemH⟩
    have hx_eq : r q + (h₀ : G) = x := by
      change r q + (-r q + x) = x
      simp
    have hcoset : ∀ {q' : G ⧸ H} {h' : H} {a : G}, a ∈ F → r q' + (h' : G) = x + a → q' = q := by
      intro q' h' a haF hyU
      have haH : a ∈ H := AddSubgroup.subset_closure haF
      have hq_y : (x + a : G ⧸ H) = q := by
        change QuotientAddGroup.mk (x + a) = QuotientAddGroup.mk x
        rw [QuotientAddGroup.eq, neg_add_rev, add_assoc, neg_add_cancel, add_zero]
        exact H.neg_mem haH
      have hq'_y : (r q' + (h' : G) : G ⧸ H) = q' := by
        conv_rhs => rw [← Quotient.out_eq q']
        change QuotientAddGroup.mk (r q' + (h' : G)) = QuotientAddGroup.mk (r q')
        rw [QuotientAddGroup.eq, neg_add_rev, add_assoc, neg_add_cancel, add_zero]
        exact H.neg_mem h'.property
      rw [← hq'_y, hyU, hq_y]
    have hsub_inj : Set.InjOn Prod.snd {p : (G ⧸ H) × 𝒞 | (E.image {x} ∩ U p).Nonempty} := by
      rintro ⟨q₁, s₁⟩ hp₁ ⟨q₂, s₂⟩ hp₂ hs
      dsimp only at hs
      have hq₁ : q₁ = q := by
        obtain ⟨y, hyE, h₁, _, hyU⟩ := hp₁
        have hxy : (x, y) ∈ E := by simpa using hyE
        obtain ⟨a, haF, hEq⟩ := mem_leftAddGroupEntourage_iff.mp (hEsub hxy)
        dsimp only at hEq hyU
        exact hcoset haF (hyU.trans hEq)
      have hq₂ : q₂ = q := by
        obtain ⟨y, hyE, h₂, _, hyU⟩ := hp₂
        have hxy : (x, y) ∈ E := by simpa using hyE
        obtain ⟨a, haF, hEq⟩ := mem_leftAddGroupEntourage_iff.mp (hEsub hxy)
        dsimp only at hEq hyU
        exact hcoset haF (hyU.trans hEq)
      exact Prod.ext (hq₁.trans hq₂.symm) hs
    have himg : Prod.snd '' {p : (G ⧸ H) × 𝒞 | (E.image {x} ∩ U p).Nonempty} ⊆
        {s : 𝒞 | (E_H.image {h₀} ∩ (s : Set H)).Nonempty} := by
      rintro _ ⟨⟨q', s⟩, hp, rfl⟩
      obtain ⟨y, hyE, h', hh's, hyU⟩ := hp
      have hxy : (x, y) ∈ E := by simpa using hyE
      obtain ⟨a, haF, hEq⟩ := mem_leftAddGroupEntourage_iff.mp (hEsub hxy)
      dsimp only at hEq hyU
      have haH : a ∈ H := AddSubgroup.subset_closure haF
      have hq_eq : q' = q := hcoset haF (hyU.trans hEq)
      subst hq_eq
      have hval : (h' : G) = (h₀ : G) + a := by
        have h1 : r q + (h' : G) = r q + ((h₀ : G) + a) := by
          rw [← add_assoc, hx_eq, hyU, hEq]
        exact add_left_cancel h1
      have hEh : (h₀, h') ∈ E_H := by
        refine mem_leftAddGroupEntourage_iff.mpr ⟨⟨a, haH⟩, haF, ?_⟩
        exact Subtype.ext hval
      exact ⟨h', ⟨h₀, rfl, hEh⟩, hh's⟩
    calc
      {p : (G ⧸ H) × 𝒞 | (E.image {x} ∩ U p).Nonempty}.encard
          = (Prod.snd '' {p : (G ⧸ H) × 𝒞 | (E.image {x} ∩ U p).Nonempty}).encard :=
            (hsub_inj.encard_image).symm
      _ ≤ {s : 𝒞 | (E_H.image {h₀} ∩ (s : Set H)).Nonempty}.encard := Set.encard_le_encard himg
      _ ≤ n + 1 := hMultH h₀
  · intro x _
    let q : G ⧸ H := (x : G ⧸ H)
    have hmemH : -r q + x ∈ H := QuotientAddGroup.eq.mp (Quotient.out_eq q)
    let h₀ : H := ⟨-r q + x, hmemH⟩
    have hcov := hCovH (Set.mem_univ h₀)
    simp only [Set.mem_iUnion] at hcov ⊢
    obtain ⟨s, hs⟩ := hcov
    refine ⟨(q, s), h₀, hs, ?_⟩
    change r q + (-r q + x) = x
    simp

end CosetLifting

/-! ### Dranishnikov–Smith theorem for abelian groups -/

section MainTheorem

private theorem finite_torsion_of_moduleFinite (H : Type*) [AddCommGroup H] [Module.Finite ℤ H] :
    Finite (Submodule.torsion ℤ H) := by
  have : IsNoetherian ℤ H := isNoetherian_of_isNoetherianRing_of_finite ℤ H
  have hfg : (Submodule.torsion ℤ H).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs⟩ := hfg
  have hex : ∀ x : H, x ∈ s → ∃ m : ℕ, 0 < m ∧ (m : ℤ) • x = 0 := by
    intro x hx
    have hmem : x ∈ Submodule.torsion ℤ H := hs ▸ Submodule.subset_span hx
    obtain ⟨⟨a, ha⟩, hax⟩ := hmem
    have hax' : a • x = 0 := hax
    have ha0 : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
    refine ⟨a.natAbs, Int.natAbs_pos.mpr ha0, ?_⟩
    rcases Int.natAbs_eq a with hpos | hneg
    · rw [← hpos]
      exact hax'
    · rw [show (a.natAbs : ℤ) = -a by omega, neg_smul, hax', neg_zero]
  choose m hm_pos hm_zero using hex
  let N : ℕ := ∏ x ∈ s.attach, m x.val x.property
  have hN_pos : 0 < N := Finset.prod_pos fun x _ ↦ hm_pos x.val x.property
  have hN_zero : ∀ x : H, (hx : x ∈ s) → (N : ℤ) • x = 0 := by
    intro x hx
    have hdvd : m x hx ∣ N :=
      Finset.dvd_prod_of_mem (fun y : {y // y ∈ s} ↦ m y.val y.property)
          (Finset.mem_attach s ⟨x, hx⟩)
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, Nat.cast_mul, mul_comm, mul_smul, hm_zero x hx, smul_zero]
  let φ : (s → Fin N) → H := fun c ↦ ∑ x ∈ s.attach, (c x : ℤ) • x.val
  have hrange : (Submodule.torsion ℤ H : Set H) ⊆ Set.range φ := by
    intro y hy
    change y ∈ Submodule.torsion ℤ H at hy
    rw [← hs, Finsupp.mem_span_iff_linearCombination] at hy
    obtain ⟨l, hl⟩ := hy
    let c : s → Fin N := fun x ↦
      ⟨((l x) % (N : ℤ)).toNat, by
        have hnn : 0 ≤ (l x) % (N : ℤ) := Int.emod_nonneg _ (by positivity)
        have hlt : (l x) % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos _ (by positivity)
        omega⟩
    refine ⟨c, ?_⟩
    rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    change ∑ x ∈ s.attach, (c x : ℤ) • x.val = ∑ x : s, l x • x.val
    rw [← Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hmod : ((c x : ℕ) : ℤ) = l x % (N : ℤ) := by
      dsimp only [c]
      exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
    have hdiv : l x = (N : ℤ) * (l x / (N : ℤ)) + l x % (N : ℤ) :=
      (Int.mul_ediv_add_emod _ _).symm
    rw [hmod]
    conv_rhs => rw [hdiv, add_smul, mul_comm, mul_smul, hN_zero x.val x.property, smul_zero,
        zero_add]
  have hfin : (Submodule.torsion ℤ H : Set H).Finite := (Set.finite_range φ).subset hrange
  exact hfin.to_subtype

private theorem hasAsymptoticDimLE_finitary_of_fg_of_rank_le {G : Type*} [AddCommGroup G]
    {n : ℕ} (hrank : torsionFreeRank G ≤ (n : WithTop ℕ))
    (H : AddSubgroup G) (hH : H.FG) :
    @HasAsymptoticDimLE n H (ofAddGroupIdealLeft (AddGroupIdeal.finitary H)) := by
  let : CoarseSpace H := ofAddGroupIdealLeft (AddGroupIdeal.finitary H)
  have : AddGroup.FG H := hH
  have : Module.Finite ℤ H := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let T : Submodule ℤ H := Submodule.torsion ℤ H
  have : Finite T := finite_torsion_of_moduleFinite H
  have hTfin : (T.mkQ.toAddMonoidHom.ker : Set H).Finite := by
    have hker : (T.mkQ.toAddMonoidHom.ker : Set H) = (T : Set H) := by
      ext x
      simp [AddMonoidHom.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rw [hker]
    exact Set.toFinite _
  have hq : @IsCoarseEquiv H (H ⧸ T) (ofAddGroupIdealLeft (AddGroupIdeal.finitary H))
      (ofAddGroupIdealLeft (AddGroupIdeal.finitary (H ⧸ T))) T.mkQ.toAddMonoidHom :=
    isCoarseEquiv_finitary_of_surjective_of_finite_ker T.mkQ.toAddMonoidHom T.mkQ_surjective hTfin
  have : Module.Finite ℤ (H ⧸ T) := Module.Finite.of_surjective T.mkQ T.mkQ_surjective
  have : Module.IsTorsionFree ℤ (H ⧸ T) := inferInstance
  obtain ⟨k, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := H ⧸ T)
  have hb : @IsCoarseEquiv (H ⧸ T) (Fin k → ℤ)
      (ofAddGroupIdealLeft (AddGroupIdeal.finitary (H ⧸ T)))
      (ofAddGroupIdealLeft (AddGroupIdeal.finitary (Fin k → ℤ))) b.equivFun.toAddEquiv :=
    isCoarseEquiv_finitary_of_addEquiv b.equivFun.toAddEquiv
  have hdimH :
      @asymptoticDim H (ofAddGroupIdealLeft (AddGroupIdeal.finitary H)) = (k : WithTop ℕ) := by
    let : CoarseSpace (H ⧸ T) := ofAddGroupIdealLeft (AddGroupIdeal.finitary (H ⧸ T))
    let : CoarseSpace (Fin k → ℤ) := ofAddGroupIdealLeft (AddGroupIdeal.finitary (Fin k → ℤ))
    rw [IsCoarseEquiv.asymptoticDim_eq hq, IsCoarseEquiv.asymptoticDim_eq hb,
      asymptoticDim_finitary_pi_int k]
  have hk_le : k ≤ n := by
    choose v hv using fun i : Fin k ↦ T.mkQ_surjective (b i)
    let w : Fin k → G := fun i ↦ (v i : G)
    have hw : LinearIndependent ℤ w := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hcH : ∑ i : Fin k, c i • v i = 0 := by
        apply Subtype.ext
        simpa [w] using hc
      have hcQ : ∑ i : Fin k, c i • b i = 0 := by
        have hmap := congrArg T.mkQ hcH
        simp only [map_sum, map_zsmul, map_zero] at hmap
        simpa [hv] using hmap
      exact Fintype.linearIndependent_iff.mp b.linearIndependent c hcQ
    have hkle : (k : WithTop ℕ) ≤ torsionFreeRank G :=
      natCast_le_torsionFreeRank_iff.mpr ⟨w, hw⟩
    exact_mod_cast hkle.trans hrank
  have hleH :
      @asymptoticDim H (ofAddGroupIdealLeft (AddGroupIdeal.finitary H)) ≤ (n : WithTop ℕ) := by
    rw [hdimH]
    exact_mod_cast hk_le
  exact asymptoticDim_le_natCast_iff.mp hleH

/-- **Dranishnikov–Smith Theorem (additive form)**: For every abelian group `G` equipped with
the finitary coarse structure, the asymptotic dimension of `G` equals its torsion-free rank
`r₀(G)`. -/
theorem asymptoticDim_finitary_addCommGroup (G : Type*) [AddCommGroup G] :
    @asymptoticDim G (ofAddGroupIdealLeft (AddGroupIdeal.finitary G)) = torsionFreeRank G := by
  let : CoarseSpace G := ofAddGroupIdealLeft (AddGroupIdeal.finitary G)
  apply le_antisymm
  · cases h : torsionFreeRank G with
    | top => exact le_top
    | coe n =>
      change @asymptoticDim G (ofAddGroupIdealLeft (AddGroupIdeal.finitary G)) ≤ (n : WithTop ℕ)
      rw [asymptoticDim_le_natCast_iff]
      exact hasAsymptoticDimLE_finitary_of_forall_fg
        (hasAsymptoticDimLE_finitary_of_fg_of_rank_le (by rw [h]; rfl))
  · cases h : @asymptoticDim G (ofAddGroupIdealLeft (AddGroupIdeal.finitary G)) with
    | top => exact le_top
    | coe m =>
      change torsionFreeRank G ≤ (m : WithTop ℕ)
      rw [torsionFreeRank_le_natCast_iff]
      intro v hv
      let f : (Fin (m + 1) → ℤ) →+ G :=
        { toFun := fun c ↦ ∑ i : Fin (m + 1), c i • v i
          map_zero' := by simp
          map_add' := fun c₁ c₂ ↦ by simp [add_zsmul, Finset.sum_add_distrib] }
      have hfinj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]
        intro c hc
        ext i
        exact Fintype.linearIndependent_iff.mp hv c hc i
      let : CoarseSpace (Fin (m + 1) → ℤ) :=
        ofAddGroupIdealLeft (AddGroupIdeal.finitary (Fin (m + 1) → ℤ))
      have hemb : @IsCoarseEmbedding (Fin (m + 1) → ℤ) G
          (ofAddGroupIdealLeft (AddGroupIdeal.finitary (Fin (m + 1) → ℤ)))
          (ofAddGroupIdealLeft (AddGroupIdeal.finitary G)) f :=
        isCoarseEmbedding_finitary_of_injective f hfinj
      have hle : ((m + 1 : ℕ) : WithTop ℕ) ≤ (m : WithTop ℕ) := by
        calc
          ((m + 1 : ℕ) : WithTop ℕ) =
              @asymptoticDim (Fin (m + 1) → ℤ)
                (ofAddGroupIdealLeft (AddGroupIdeal.finitary (Fin (m + 1) → ℤ))) :=
            (asymptoticDim_finitary_pi_int (m + 1)).symm
          _ ≤ @asymptoticDim G (ofAddGroupIdealLeft (AddGroupIdeal.finitary G)) :=
            IsCoarseEmbedding.asymptoticDim_le hemb
          _ = (m : WithTop ℕ) := by rw [h]; rfl
      exact Nat.not_succ_le_self m (by exact_mod_cast hle)

/-- **Dranishnikov–Smith Theorem (multiplicative form)**: For every commutative group `G`
equipped with the finitary coarse structure, the asymptotic dimension of `G` equals its
torsion-free rank `r₀(G)`. -/
theorem asymptoticDim_finitary_commGroup (G : Type*) [CommGroup G] :
    @asymptoticDim G (ofGroupIdealLeft (GroupIdeal.finitary G)) =
      commGroupTorsionFreeRank G := by
  let : CoarseSpace G := ofGroupIdealLeft (GroupIdeal.finitary G)
  let : CoarseSpace (Additive G) := ofAddGroupIdealLeft (AddGroupIdeal.finitary (Additive G))
  rw [IsCoarseEquiv.asymptoticDim_eq (isCoarseEquiv_finitary_additiveOfMul G),
    asymptoticDim_finitary_addCommGroup (Additive G), commGroupTorsionFreeRank_def]

end MainTheorem

/-! ### Corollaries for `ℤ` and `ℝ` -/

section Examples

/-- The torsion-free rank of `ℤ` is `1`. -/
theorem torsionFreeRank_int : torsionFreeRank ℤ = 1 := by
  have hlt : Module.rank ℤ ℤ < ℵ₀ := by
    rw [Module.rank_self]
    exact Cardinal.one_lt_aleph0
  rw [torsionFreeRank_eq_rank_toNat hlt, Module.rank_self]
  simp

/-- The asymptotic dimension of `ℤ` with the finitary coarse structure is `1`. -/
theorem asymptoticDim_finitary_int :
    @asymptoticDim ℤ (ofAddGroupIdealLeft (AddGroupIdeal.finitary ℤ)) = 1 := by
  rw [asymptoticDim_finitary_addCommGroup ℤ, torsionFreeRank_int]

/-- The torsion-free rank of `ℝ` is `⊤`. -/
theorem torsionFreeRank_real : torsionFreeRank ℝ = ⊤ := by
  rw [torsionFreeRank_eq_top_iff]
  have hinf : ℵ₀ ≤ Module.rank ℚ ℝ := by
    by_contra hlt
    have : Module.Finite ℚ ℝ := Module.rank_lt_aleph0_iff.mp (lt_of_not_ge hlt)
    let b := Module.finBasis ℚ ℝ
    have hcnt : Countable ℝ := b.equivFun.toEquiv.countable_iff.mpr inferInstance
    exact Cardinal.not_countable_real (Set.to_countable (Set.univ : Set ℝ))
  let b := Module.Free.chooseBasis ℚ ℝ
  have hcard : ℵ₀ ≤ #(Module.Free.ChooseBasisIndex ℚ ℝ) := by
    rw [b.mk_eq_rank'']
    exact hinf
  intro n
  have hle : Cardinal.lift.{0, 0} #(Fin n) ≤
      Cardinal.lift.{0, 0} #(Module.Free.ChooseBasisIndex ℚ ℝ) := by
    simpa using (Cardinal.natCast_lt_aleph0 (n := n)).le.trans hcard
  obtain ⟨e⟩ := Cardinal.lift_mk_le'.mp hle
  refine ⟨fun i ↦ b (e i), ?_⟩
  have hq : LinearIndependent ℚ (fun i : Fin n ↦ b (e i)) :=
    b.linearIndependent.comp e e.injective
  rw [Fintype.linearIndependent_iff] at hq ⊢
  intro c hc i
  have hc' : ∑ j : Fin n, ((c j : ℤ) : ℚ) • b (e j) = 0 := by
    simpa [Int.cast_smul_eq_zsmul] using hc
  exact Int.cast_eq_zero.mp (hq (fun j ↦ (c j : ℚ)) hc' i)

/-- The asymptotic dimension of `ℝ` with the finitary coarse structure is `⊤`. -/
theorem asymptoticDim_finitary_real :
    @asymptoticDim ℝ (ofAddGroupIdealLeft (AddGroupIdeal.finitary ℝ)) = ⊤ := by
  rw [asymptoticDim_finitary_addCommGroup ℝ, torsionFreeRank_real]

/-- Under their finitary additive group coarse structures, `ℤ` and `ℝ` are not coarsely
equivalent (in sharp contrast to their Euclidean metric coarse structures). -/
theorem not_isCoarselyEquivalent_finitary_int_real :
    ¬ @IsCoarselyEquivalent ℤ ℝ
      (ofAddGroupIdealLeft (AddGroupIdeal.finitary ℤ))
      (ofAddGroupIdealLeft (AddGroupIdeal.finitary ℝ)) := by
  let : CoarseSpace ℤ := ofAddGroupIdealLeft (AddGroupIdeal.finitary ℤ)
  let : CoarseSpace ℝ := ofAddGroupIdealLeft (AddGroupIdeal.finitary ℝ)
  intro h
  have heq := IsCoarselyEquivalent.asymptoticDim_eq h
  rw [asymptoticDim_finitary_int, asymptoticDim_finitary_real] at heq
  exact WithTop.coe_ne_top heq

end Examples

end CoarseSpace
