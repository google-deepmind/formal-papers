module

public import PaperLib.GroupTheory.Amenable.Coamenable
public import PaperLib.GroupTheory.Geometric.WreathProduct.ICC
public import TauCeti.GroupTheory.CSA
public import TauCeti.GroupTheory.LocallyFinite

import Mathlib.Analysis.Normed.Lp.LpEquiv
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.Amenable.DirectedUnion
import TauCeti.GroupTheory.Amenable.Finite
import TauCeti.GroupTheory.Amenable.FreeGroup
import TauCeti.GroupTheory.FreeGroup.MaximalRoot.Basic

/-!
# Locally Finite Amenability, Stabilizer Descent, and Inner Amenable Groups

Amenability of locally finite groups (`TauCeti.Group.IsLocallyFinite`), Juschenko's stabilizer
descent for amenable actions, and the structural theory of inner amenable (`Group.IsInnerAmenable`)
and diffusely inner amenable (`Group.IsDiffuseInnerAmenable`) groups: conjugation Følner sets
(`Group.IsCFolnerSet`), Reiter's `ℓ¹` criterion on `G \ {1}`, permanence for nontrivial amenable
groups and finite conjugacy classes, centralizer and CT descent (yielding non-inner-amenability of
non-abelian free groups), equivalence of diffuse inner amenability with arbitrarily large c-Følner
sets and its coincidence with inner amenability for ICC groups (`Group.IsICC`), and the
Duchesne–Tucker-Drob–Wesolek direct product theorem.

## Main declarations

* `TauCeti.Group.IsLocallyFinite.amenable`, `TauCeti.Group.IsLocallyFinite.hasFoelnerSets`,
  `MulAction.IsAmenable.hasFoelnerSets_of_stabilizer`, `MulAction.IsAmenable.amenable_of_stabilizer`
* `ConjAct.instMulActionNonOne`, `ConjAct.coe_smul_nonOne`, `Group.IsInnerAmenable`,
  `Group.isInnerAmenable_def`, `Group.isInnerAmenable_iff`,
  `Group.isInnerAmenable_iff_exists_addContent`, `MulEquiv.isInnerAmenable_iff`,
  `Group.IsInnerAmenable.nontrivial`, `Group.not_isInnerAmenable_of_subsingleton`,
  `Group.IsCFolnerSet`, `Group.isCFolnerSet_def`, `Group.isCFolnerSet_iff`,
  `Group.isInnerAmenable_iff_cFolner`, `Group.isInnerAmenable_iff_reiter`,
  `Group.IsInnerAmenable.of_hasFoelnerSets`, `Group.IsInnerAmenable.of_amenable`,
  `Group.isInnerAmenable_of_finite_conjugatesOf`, `Group.isInnerAmenable_of_mem_center`,
  `Group.IsInnerAmenable.hasFoelnerSets_of_centralizer`,
  `Group.IsInnerAmenable.hasFoelnerSets_of_isCommTransitive`
* `Group.IsDiffuseInnerAmenable`, `Group.isDiffuseInnerAmenable_def`,
  `Group.isDiffuseInnerAmenable_iff`, `Group.isDiffuseInnerAmenable_iff_singleton`,
  `Group.IsDiffuseInnerAmenable.infinite`, `Group.not_isDiffuseInnerAmenable_of_finite`,
  `Group.IsDiffuseInnerAmenable.isInnerAmenable`, `Group.IsDiffuseInnerAmenable.of_hasFoelnerSets`,
  `MulEquiv.isDiffuseInnerAmenable_iff`,
  `Group.isDiffuseInnerAmenable_iff_arbitrarily_large_cFolner`,
  `Group.IsICC.isInnerAmenable_iff_isDiffuseInnerAmenable`, `Group.isInnerAmenable_prod_iff`,
  `Group.IsDiffuseInnerAmenable.of_prod_finite`, `Group.not_isInnerAmenable_freeGroup`, and
  `[Nontrivial]` separating witnesses.

## References

* Isaac Goldbring, *A non-uniformly inner amenable group*, arXiv:2311.15409 (2023) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section
open Set Function MeasureTheory Filter
open scoped lp ENNReal Pointwise symmDiff BoundedContinuousFunction Topology Finset

/-! ### 1. Locally finite groups are amenable -/

namespace TauCeti.Group.IsLocallyFinite
/-- Every locally finite topological group is amenable, as the directed union of its finite
finitely generated subgroups. -/
theorem amenable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TauCeti.Group.IsLocallyFinite G] : TauCeti.Amenable G := by
  have : ∀ s : Finset G, TauCeti.Amenable (Subgroup.closure (s : Set G)) :=
    fun _ ↦ TauCeti.Amenable.of_finite
  exact TauCeti.Amenable.of_directed_of_iSup_eq_top
    (TauCeti.Group.directed_closure_finset G) (TauCeti.Group.iSup_closure_finset G)

/-- Every locally finite group admits counting-measure Følner sets. -/
theorem hasFoelnerSets {G : Type*} [Group G] [TauCeti.Group.IsLocallyFinite G] :
    TauCeti.HasFoelnerSets G := by
  let _ : TopologicalSpace G := ⊥; have : DiscreteTopology G := ⟨rfl⟩
  have : TauCeti.Amenable G := amenable
  exact TauCeti.amenable_iff_hasFoelnerSets.1 this
end TauCeti.Group.IsLocallyFinite

/-! ### 2. Amenable actions with amenable stabilizers -/

section Helpers
private theorem abs_apply_le_norm_of_map_one {X : Type*} (m : ℓ^∞(X, ℝ) →ₚ[ℝ] ℝ) (hm1 : m 1 = 1)
    (f : ℓ^∞(X, ℝ)) : |m f| ≤ ‖f‖ := by
  have hle : f ≤ ‖f‖ • (1 : ℓ^∞(X, ℝ)) := fun x ↦ by
    simpa only [FunLike.coe_smul, FunLike.coe_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      mul_one] using (le_abs_self (f x)).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero f x)
  have hge : (-‖f‖) • (1 : ℓ^∞(X, ℝ)) ≤ f := fun x ↦ by
    simpa only [FunLike.coe_smul, FunLike.coe_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      mul_one] using neg_le.1 ((neg_le_abs (f x)).trans
        (lp.norm_apply_le_norm ENNReal.top_ne_zero f x))
  have h1 := OrderHomClass.mono m hle; have h2 := OrderHomClass.mono m hge
  rw [map_smul, hm1, smul_eq_mul, mul_one] at h1 h2; exact abs_le.2 ⟨h2, h1⟩

private theorem addContent_eq_zero_of_infinite_invariant {G X : Type*} [Group G] [MulAction G X]
    {ν : AddContent ℝ≥0∞ (univ : Set (Set X))} (hν1 : ν univ = 1)
    (hν : ∀ (g : G) (A : Set X), ν (g • A) = ν A) {x : X}
    (hinf : (MulAction.orbit G x).Infinite) : ν {x} = 0 := by
  classical
  have hfin_u := addContent_ne_top_of_univ_ne_top (hν1.trans_ne ENNReal.one_ne_top) {x}
  have h_le (n : ℕ) : (n : ℝ≥0∞) * ν {x} ≤ 1 := by
    obtain ⟨s, hs_sub, hs_card⟩ := hinf.exists_subset_card_eq n
    have hmem (y : X) (hy : y ∈ s) : ν {y} = ν {x} := by
      obtain ⟨g, rfl⟩ := hs_sub hy; simpa only [smul_set_singleton] using hν g {x}
    have hsum : ν (⋃ y ∈ s, ({y} : Set X)) = ∑ y ∈ s, ν {y} :=
      addContent_biUnion_eq isSetRing_univ (fun _ _ ↦ mem_univ _)
        (fun _ _ _ _ hyz ↦ disjoint_singleton.2 hyz)
    rw [← hν1, ← hs_card, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_congr rfl hmem, ← hsum]
    exact addContent_mono isSetRing_univ.isSetSemiring (mem_univ _) (mem_univ _) (subset_univ _)
  by_contra hne
  have hpos : 0 < (ν {x}).toReal := ENNReal.toReal_pos hne hfin_u
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (ν {x}).toReal)
  have hle_real := ENNReal.toReal_mono ENNReal.one_ne_top (h_le n)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at hle_real
  linarith [(div_lt_iff₀ hpos).1 hn]
end Helpers

namespace MulAction
/-- **Stabilizer descent for amenable actions (Juschenko)**: if a group `G` acts amenably on a set
`X` and every point stabilizer `MulAction.stabilizer G x` admits Følner sets, then `G` admits
Følner sets. -/
theorem IsAmenable.hasFoelnerSets_of_stabilizer {G X : Type*} [Group G] [MulAction G X]
    (hX : IsAmenable G X) (hstab : ∀ x : X, TauCeti.HasFoelnerSets (stabilizer G x)) :
    TauCeti.HasFoelnerSets G := by
  classical
  rw [← isAmenable_self_iff_hasFoelnerSets, isAmenable_iff_exists_positiveLinearMap]
  obtain ⟨mX, hmX1, hmX⟩ := isAmenable_iff_exists_positiveLinearMap.1 hX
  let r : X → X := fun x ↦ (Quotient.mk (orbitRel G X) x).out
  have hr_smul (g : G) (x : X) : r (g • x) = r x := by
    dsimp only [r]; congr 1; exact Quotient.sound ⟨g, rfl⟩
  choose s hs using fun x : X ↦ show ∃ g : G, g • r x = x from by
    obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel G X) x))
    exact ⟨g⁻¹, by dsimp only [r]; rw [← hg, inv_smul_smul]⟩
  choose mS hmS1 hmS using fun y : X ↦ show ∃ m : ℓ^∞(stabilizer G y, ℝ) →ₚ[ℝ] ℝ, m 1 = 1 ∧
      ∀ (h : stabilizer G y) (ψ : ℓ^∞(stabilizer G y, ℝ)),
        m (lp.compRightInfty (h⁻¹ * ·) ψ) = m ψ from by
    simpa only [smul_eq_mul] using isAmenable_iff_exists_positiveLinearMap.1
      (isAmenable_self_iff_hasFoelnerSets.2 (hstab y))
  let slice (f : ℓ^∞(G, ℝ)) (x : X) : ℓ^∞(stabilizer G (r x), ℝ) :=
    lp.compRightInfty (fun h : stabilizer G (r x) ↦ s x * (h : G)) f
  let Φ (f : ℓ^∞(G, ℝ)) : ℓ^∞(X, ℝ) :=
    lp.ofForallNormLe (fun x ↦ mS (r x) (slice f x)) ‖f‖ fun x ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_apply_le_norm_of_map_one _ (hmS1 _) _).trans (lp.norm_compRightInfty_le _ f)
  let M : ℓ^∞(G, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ mX (Φ f)
      map_add' := fun f₁ f₂ ↦ by
        have h : Φ (f₁ + f₂) = Φ f₁ + Φ f₂ := lp.ext <| funext fun x ↦ by
          simp [Φ, slice, lp.compRightInfty_add]
        rw [h, map_add]
      map_smul' := fun c f ↦ by
        have h : Φ (c • f) = c • Φ f := lp.ext <| funext fun x ↦ by
          simp [Φ, slice, lp.compRightInfty_smul]
        simp [h]
      monotone' := fun _ _ hle ↦ OrderHomClass.mono mX fun x ↦ by
        simp only [Φ, lp.ofForallNormLe_apply]
        exact OrderHomClass.mono (mS (r x)) (lp.compRightInfty_mono _ hle) }
  refine ⟨M, ?_, fun g f ↦ ?_⟩
  · have h1 : Φ 1 = 1 := lp.ext <| funext fun x ↦ by simp [Φ, slice, lp.compRightInfty_one, hmS1]
    change mX (Φ 1) = 1; rw [h1, hmX1]
  · have heq : Φ (lp.compRightInfty (g⁻¹ • ·) f) = lp.compRightInfty (g⁻¹ • ·) (Φ f) := by
      refine lp.ext <| funext fun x ↦ ?_
      simp only [Φ, lp.ofForallNormLe_apply, lp.compRightInfty_apply]
      have hr : r (g⁻¹ • x) = r x := hr_smul g⁻¹ x
      have hc_mem : (s (g⁻¹ • x))⁻¹ * g⁻¹ * s x ∈ stabilizer G (r x) := by
        rw [mem_stabilizer_iff, mul_assoc, mul_smul, mul_smul, hs x, ← hr, inv_smul_eq_iff,
          hs (g⁻¹ • x)]
      let c : stabilizer G (r x) := ⟨(s (g⁻¹ • x))⁻¹ * g⁻¹ * s x, hc_mem⟩
      let ψ : ℓ^∞(stabilizer G (r x), ℝ) :=
        lp.compRightInfty (fun h : stabilizer G (r x) ↦ s (g⁻¹ • x) * (h : G)) f
      have hslice : slice (lp.compRightInfty (g⁻¹ • ·) f) x = lp.compRightInfty (c⁻¹⁻¹ * ·) ψ :=
        lp.ext <| funext fun h ↦ by simp [slice, ψ, c, mul_assoc]
      refine (by rw [hslice, hmS (r x) c⁻¹ ψ] : mS (r x) _ = mS (r x) ψ).trans ?_
      suffices ∀ (y : X) (hy : r (g⁻¹ • x) = y),
          mS y (lp.compRightInfty (fun h : stabilizer G y ↦ s (g⁻¹ • x) * (h : G)) f) =
            mS (r (g⁻¹ • x)) (slice f (g⁻¹ • x)) from this (r x) hr
      rintro y rfl; rfl
    change mX (Φ (lp.compRightInfty (g⁻¹ • ·) f)) = mX (Φ f); rw [heq, hmX g (Φ f)]

/-- **Topological stabilizer descent**: if a topological group `G` acts amenably on a set `X` and
every point stabilizer admits Følner sets, then `G` is amenable for its group topology. -/
theorem IsAmenable.amenable_of_stabilizer {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulAction G X] (hX : IsAmenable G X)
    (hstab : ∀ x : X, TauCeti.HasFoelnerSets (stabilizer G x)) : TauCeti.Amenable G :=
  TauCeti.Amenable.of_hasFoelnerSets (hX.hasFoelnerSets_of_stabilizer hstab)
end MulAction

/-! ### 3. Conjugation action on `G \ {1}`, inner amenability, and c-Følner sets -/

namespace ConjAct

/-- Conjugation action of `ConjAct G` restricted to `{x : G // x ≠ 1}`. -/
instance instMulActionNonOne {G : Type*} [Group G] :
    MulAction (ConjAct G) {x : G // x ≠ 1} where
  smul g x := ⟨g • x.val, fun h ↦ x.property ((MulAut.conj (ofConjAct g)).map_eq_one_iff.1 h)⟩
  one_smul x := Subtype.ext (one_smul (ConjAct G) x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

/-- Coercing `g • x` on `{x : G // x ≠ 1}` recovers `g • (x : G)`. -/
@[simp, grind =]
theorem coe_smul_nonOne {G : Type*} [Group G] (g : ConjAct G) (x : {x : G // x ≠ 1}) :
    ((g • x : {x : G // x ≠ 1}) : G) = g • (x : G) := (rfl)

/-- Explicit formula for `ConjAct.toConjAct g • x` on `{x : G // x ≠ 1}`. -/
theorem val_toConjAct_smul_nonOne {G : Type*} [Group G] (g : G) (x : {x : G // x ≠ 1}) :
    ((toConjAct g • x : {x : G // x ≠ 1}) : G) = g * (x : G) * g⁻¹ := (rfl)

end ConjAct

namespace Group
section Defs
variable (G : Type*) [Group G]

/-- A group `G` is **inner amenable** if the conjugation action of `G` on `G \ {1}` is amenable,
i.e. `MulAction.IsAmenable (ConjAct G) {x : G // x ≠ 1}`. -/
def IsInnerAmenable : Prop := MulAction.IsAmenable (ConjAct G) {x : G // x ≠ 1}

/-- Definitional unfolding of `Group.IsInnerAmenable`. -/
theorem isInnerAmenable_def :
    IsInnerAmenable G = MulAction.IsAmenable (ConjAct G) {x : G // x ≠ 1} := (rfl)

/-- A group `G` is **diffusely (non-atomically) inner amenable** if there exists a
conjugation-invariant finitely additive probability content `ν` on `Set G` vanishing on every
finite subset of `G`. -/
def IsDiffuseInnerAmenable : Prop :=
  ∃ ν : AddContent ℝ≥0∞ (univ : Set (Set G)),
    ν univ = 1 ∧ (∀ (g : ConjAct G) (A : Set G), ν (g • A) = ν A) ∧ ∀ F : Set G, F.Finite → ν F = 0

/-- Definitional unfolding of `Group.IsDiffuseInnerAmenable`. -/
theorem isDiffuseInnerAmenable_def :
    IsDiffuseInnerAmenable G = (∃ ν : AddContent ℝ≥0∞ (univ : Set (Set G)),
      ν univ = 1 ∧ (∀ (g : ConjAct G) (A : Set G), ν (g • A) = ν A) ∧
        ∀ F : Set G, F.Finite → ν F = 0) := (rfl)
end Defs

section CFolnerDef
variable {G : Type*} [Group G] [DecidableEq G]

/-- A finite subset `T ⊆ G` is an `(S, ε)`-**conjugation Følner set** (`c`-Følner set) if `T` is
nonempty and `#((T.image fun t ↦ g * t * g⁻¹) ∆ T) < ε * #T` for every `g ∈ S`. -/
def IsCFolnerSet (S : Finset G) (ε : ℝ) (T : Finset G) : Prop :=
  T.Nonempty ∧ ∀ g ∈ S, (#((T.image fun t ↦ g * t * g⁻¹) ∆ T) : ℝ) < ε * #T

/-- Definitional unfolding of `Group.IsCFolnerSet`. -/
theorem isCFolnerSet_def (S : Finset G) (ε : ℝ) (T : Finset G) :
    IsCFolnerSet S ε T =
      (T.Nonempty ∧ ∀ g ∈ S, (#((T.image fun t ↦ g * t * g⁻¹) ∆ T) : ℝ) < ε * #T) := (rfl)

/-- Equivalence characterization of `Group.IsCFolnerSet`. -/
@[simp, grind =]
theorem isCFolnerSet_iff {S : Finset G} {ε : ℝ} {T : Finset G} :
    IsCFolnerSet S ε T ↔
      T.Nonempty ∧ ∀ g ∈ S, (#((T.image fun t ↦ g * t * g⁻¹) ∆ T) : ℝ) < ε * #T := Iff.rfl
end CFolnerDef

section InnerAmenableBasic
variable {G : Type*} [Group G]

/-- Equivalence characterization of `Group.IsInnerAmenable`. -/
@[simp, grind =]
theorem isInnerAmenable_iff :
    IsInnerAmenable G ↔ MulAction.IsAmenable (ConjAct G) {x : G // x ≠ 1} := Iff.rfl

/-- Equivalence characterization of `Group.IsDiffuseInnerAmenable`. -/
@[simp, grind =]
theorem isDiffuseInnerAmenable_iff :
    IsDiffuseInnerAmenable G ↔
      ∃ ν : AddContent ℝ≥0∞ (univ : Set (Set G)),
        ν univ = 1 ∧ (∀ (g : ConjAct G) (A : Set G), ν (g • A) = ν A) ∧
          ∀ F : Set G, F.Finite → ν F = 0 := Iff.rfl

/-- Every inner amenable group is nontrivial. -/
theorem IsInnerAmenable.nontrivial (h : IsInnerAmenable G) : Nontrivial G := by
  obtain ⟨⟨x, hx⟩⟩ := h.nonempty; exact (nontrivial_iff_exists_ne 1).2 ⟨x, hx⟩

/-- No subsingleton (trivial) group is inner amenable. -/
theorem not_isInnerAmenable_of_subsingleton [Subsingleton G] : ¬ IsInnerAmenable G :=
  fun h ↦ not_subsingleton_iff_nontrivial.2 h.nontrivial ‹_›

/-- `G` is inner amenable if and only if `Set G` admits a conjugation-invariant finitely additive
probability content assigning mass `0` to `{1}`. -/
theorem isInnerAmenable_iff_exists_addContent :
    IsInnerAmenable G ↔
      ∃ ν : AddContent ℝ≥0∞ (univ : Set (Set G)),
        ν univ = 1 ∧ (∀ (g : ConjAct G) (A : Set G), ν (g • A) = ν A) ∧ ν {1} = 0 := by
  rw [isInnerAmenable_iff, MulAction.isAmenable_iff]
  constructor
  · rintro ⟨ν, hν1, hν⟩
    refine ⟨ν.map Subtype.val fun _ _ ↦ mem_univ _,
      by rw [AddContent.map_apply, preimage_univ, hν1], fun g A ↦ ?_, ?_⟩
    · rw [AddContent.map_apply, AddContent.map_apply]
      have hpre : (Subtype.val : {x : G // x ≠ 1} → G) ⁻¹' (g • A) = g • (Subtype.val ⁻¹' A) := by
        ext x; simp only [mem_preimage, mem_smul_set_iff_inv_smul_mem, ConjAct.coe_smul_nonOne]
      rw [hpre, hν g]
    · rw [AddContent.map_apply]
      have hpre : (Subtype.val : {x : G // x ≠ 1} → G) ⁻¹' {1} = ∅ := by ext ⟨x, hx⟩; simp [hx]
      rw [hpre, addContent_empty]
  · rintro ⟨ν, hν1, hν, hν_one⟩
    let ν' : AddContent ℝ≥0∞ (univ : Set (Set {x : G // x ≠ 1})) :=
      isSetRing_univ.addContent_of_union (fun B ↦ ν (Subtype.val '' B))
        (by rw [image_empty, addContent_empty]) fun _ _ hdisj ↦ by
          rw [image_union, addContent_union isSetRing_univ (mem_univ _) (mem_univ _)
            (Set.disjoint_image_of_injective Subtype.val_injective hdisj)]
    have hν' (B : Set {x : G // x ≠ 1}) : ν' B = ν (Subtype.val '' B) := rfl
    refine ⟨ν', ?_, fun g B ↦ ?_⟩
    · have him : (Subtype.val : {x : G // x ≠ 1} → G) '' univ = ({1} : Set G)ᶜ := by ext x; simp
      have hsplit : ν ({1} : Set G)ᶜ + ν {1} = ν univ := by
        rw [← addContent_union isSetRing_univ (mem_univ _) (mem_univ _) disjoint_compl_left,
          compl_union_self]
      rw [hν']; simpa [him, hν_one, hν1] using hsplit
    · have him : (Subtype.val : {x : G // x ≠ 1} → G) '' (g • B) = g • (Subtype.val '' B) := by
        ext x; simp only [mem_image, mem_smul_set]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y.val, ⟨y, hy, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨g • y, ⟨y, hy, rfl⟩, rfl⟩
      rw [hν', hν', him, hν g]

/-- Every group with a non-identity element whose conjugacy class is finite is inner amenable. -/
theorem isInnerAmenable_of_finite_conjugatesOf {x : G} (hx : x ≠ 1)
    (hfin : (conjugatesOf x).Finite) : IsInnerAmenable G := by
  let x₀ : {y : G // y ≠ 1} := ⟨x, hx⟩
  have hsub : Subtype.val '' MulAction.orbit (ConjAct G) x₀ ⊆ conjugatesOf x := by
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; exact isConj_iff.2 ⟨ConjAct.ofConjAct g, rfl⟩
  have : Finite ↥(MulAction.orbit (ConjAct G) x₀) :=
    ((hfin.subset hsub).of_finite_image Subtype.val_injective.injOn).to_subtype
  have : Nonempty ↥(MulAction.orbit (ConjAct G) x₀) := ⟨⟨x₀, MulAction.mem_orbit_self x₀⟩⟩
  exact (MulAction.isAmenable_of_finite (G := ConjAct G)
    (X := ↥(MulAction.orbit (ConjAct G) x₀))).of_equivariant (f := Subtype.val) fun _ _ ↦ rfl

/-- Every group with a nontrivial center is inner amenable. -/
theorem isInnerAmenable_of_mem_center {x : G} (hx : x ≠ 1) (hxc : x ∈ Subgroup.center G) :
    IsInnerAmenable G :=
  isInnerAmenable_of_finite_conjugatesOf hx
    (Group.mem_fcCenter_iff.1 (Group.center_le_fcCenter hxc))

/-- **Conjugation Følner characterization of inner amenability**: `G` is inner amenable if and only
if for every finite `S ⊆ G` and `ε > 0`, there is a nonempty finite subset `T ⊆ G \ {1}` satisfying
`IsCFolnerSet S ε T`. -/
theorem isInnerAmenable_iff_cFolner [DecidableEq G] :
    IsInnerAmenable G ↔
      ∀ (S : Finset G) (ε : ℝ), 0 < ε →
        ∃ T : Finset G, T.Nonempty ∧ (1 : G) ∉ T ∧ IsCFolnerSet S ε T := by
  classical
  rw [isInnerAmenable_iff, MulAction.isAmenable_iff_foelner]
  have him_conj (g : G) (F : Finset {x : G // x ≠ 1}) :
      (F.image Subtype.val).image (fun t ↦ g * t * g⁻¹) =
        (ConjAct.toConjAct g • F).image Subtype.val := by
    ext y; simp only [Finset.mem_image, Finset.mem_smul_finset]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨ConjAct.toConjAct g • x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.val, ⟨x, hx, rfl⟩, rfl⟩
  constructor
  · intro h S ε hε
    obtain ⟨F, hFne, hF⟩ := h (S.image ConjAct.toConjAct) ε hε
    refine ⟨F.image Subtype.val, hFne.image _, by simp, hFne.image _, fun g hg ↦ ?_⟩
    rw [him_conj g F, ← Finset.image_symmDiff _ _ Subtype.val_injective,
      Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_image_of_injective F Subtype.val_injective]
    exact hF (ConjAct.toConjAct g) (Finset.mem_image_of_mem _ hg)
  · intro h K ε hε
    obtain ⟨T, hTne, hT1, -, hT⟩ := h (K.image ConjAct.ofConjAct) ε hε
    let F : Finset {x : G // x ≠ 1} := T.subtype (· ≠ 1)
    have hFT : F.image Subtype.val = T := by
      ext x; simp only [F, Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨fun h1 ↦ hT1 (h1 ▸ hx), hx⟩⟩
    have hcard : #F = #T := by rw [← hFT, Finset.card_image_of_injective F Subtype.val_injective]
    refine ⟨F, Finset.card_pos.1 (hcard ▸ hTne.card_pos), fun g hg ↦ ?_⟩
    have him := him_conj (ConjAct.ofConjAct g) F
    rw [ConjAct.toConjAct_ofConjAct, hFT] at him
    rw [← Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.image_symmDiff _ _ Subtype.val_injective, ← him, hFT, hcard]
    exact hT (ConjAct.ofConjAct g) (Finset.mem_image_of_mem _ hg)

/-- **Reiter's `ℓ¹` characterization of inner amenability**: `G` is inner amenable if and only if
for every finite `S ⊆ G` and `ε > 0`, there is a finitely supported probability density `p : G → ℝ`
with `p 1 = 0` and `∑ g ∈ S, ∑' x, |p (g⁻¹ * x * g) - p x| < ε`. -/
theorem isInnerAmenable_iff_reiter :
    IsInnerAmenable G ↔
      ∀ (S : Finset G) (ε : ℝ), 0 < ε →
        ∃ p : G → ℝ, 0 ≤ p ∧ p 1 = 0 ∧ p.HasFiniteSupport ∧ ∑' x, p x = 1 ∧
          ∑ g ∈ S, ∑' x, |p (g⁻¹ * x * g) - p x| < ε := by
  classical
  rw [isInnerAmenable_iff, MulAction.isAmenable_iff_reiter]
  have hts_zero {f : G → ℝ} (hf1 : f 1 = 0) :
      ∑' x : {y : G // y ≠ 1}, f x.val = ∑' x : G, f x :=
    tsum_subtype_eq_of_support_subset (s := {x : G | x ≠ 1}) fun x hx h1 ↦ hx (h1 ▸ hf1)
  constructor
  · intro h S ε hε
    obtain ⟨q, hq0, hqfin, hq1, hq⟩ := h (S.image ConjAct.toConjAct) ε hε
    let p : G → ℝ := fun x ↦ if hx : x ≠ 1 then q ⟨x, hx⟩ else 0
    have hp1 : p 1 = 0 := by simp [p]
    have hp0 : 0 ≤ p := fun x ↦ by
      change (0 : ℝ) ≤ p x
      by_cases hx : x ≠ 1
      · simpa [p, hx] using hq0 ⟨x, hx⟩
      · rw [show p x = 0 from dite_eq_right hx]
    have hpfin : p.HasFiniteSupport :=
      (hqfin.image Subtype.val).subset fun x hx ↦
        have hx1 : x ≠ 1 := fun h1 ↦ hx (h1 ▸ hp1)
        ⟨⟨x, hx1⟩, by simpa [p, hx1] using hx, rfl⟩
    refine ⟨p, hp0, hp1, hpfin,
      by rw [← hts_zero hp1, ← hq1]; exact tsum_congr fun x ↦ by simp [p, x.property], ?_⟩
    have hdiff (g : G) : ∑' x : G, |p (g⁻¹ * x * g) - p x| =
        ∑' x : {y : G // y ≠ 1}, |q ((ConjAct.toConjAct g)⁻¹ • x) - q x| := by
      rw [← hts_zero (by simp [hp1])]
      refine tsum_congr fun x ↦ ?_
      have hgx : g⁻¹ * x.val * g ≠ 1 := by
        simpa [ConjAct.smul_def] using ((ConjAct.toConjAct g)⁻¹ • x).property
      have heq : (⟨g⁻¹ * x.val * g, hgx⟩ : {y : G // y ≠ 1}) = (ConjAct.toConjAct g)⁻¹ • x :=
        Subtype.ext (by simp [ConjAct.smul_def])
      simp only [p, dite_eq_left hgx, dite_eq_left x.property, heq]
    calc ∑ g ∈ S, ∑' x, |p (g⁻¹ * x * g) - p x|
        = ∑ γ ∈ S.image ConjAct.toConjAct, ∑' x : {y : G // y ≠ 1}, |q (γ⁻¹ • x) - q x| := by
          rw [Finset.sum_image (fun _ _ _ _ he ↦ ConjAct.toConjAct.injective he)]
          exact Finset.sum_congr rfl fun g _ ↦ hdiff g
      _ < ε := hq
  · intro h K ε hε
    obtain ⟨p, hp0, hp1, hpfin, hpsum, hp⟩ := h (K.image ConjAct.ofConjAct) ε hε
    refine ⟨fun x ↦ p x.val, fun x ↦ hp0 x.val, hpfin.preimage Subtype.val_injective.injOn,
      (hts_zero hp1).trans hpsum, ?_⟩
    have hdiff (γ : ConjAct G) :
        ∑' x : {y : G // y ≠ 1}, |p ((γ⁻¹ • x : {y : G // y ≠ 1}).val) - p x.val| =
          ∑' x : G, |p ((ConjAct.ofConjAct γ)⁻¹ * x * ConjAct.ofConjAct γ) - p x| := by
      rw [← hts_zero (f := fun x ↦
        |p ((ConjAct.ofConjAct γ)⁻¹ * x * ConjAct.ofConjAct γ) - p x|) (by simp [hp1])]
      exact tsum_congr fun x ↦ by simp [ConjAct.smul_def]
    calc ∑ γ ∈ K, ∑' x : {y : G // y ≠ 1}, |p ((γ⁻¹ • x : {y : G // y ≠ 1}).val) - p x.val|
        = ∑ g ∈ K.image ConjAct.ofConjAct, ∑' x : G, |p (g⁻¹ * x * g) - p x| := by
          rw [Finset.sum_image (fun _ _ _ _ he ↦ ConjAct.ofConjAct.injective he)]
          exact Finset.sum_congr rfl fun γ _ ↦ hdiff γ
      _ < ε := hp

/-- If `G` is inner amenable and the centralizer of every non-identity element admits Følner sets,
then `G` admits Følner sets. -/
theorem IsInnerAmenable.hasFoelnerSets_of_centralizer (h : IsInnerAmenable G)
    (hcen : ∀ g : G, g ≠ 1 → TauCeti.HasFoelnerSets (Subgroup.centralizer ({g} : Set G))) :
    TauCeti.HasFoelnerSets G := by
  have hstab (x : {y : G // y ≠ 1}) :
      TauCeti.HasFoelnerSets (MulAction.stabilizer (ConjAct G) x) := by
    let e : Subgroup.centralizer ({x.val} : Set G) ≃* MulAction.stabilizer (ConjAct G) x :=
      { toFun := fun k ↦ ⟨ConjAct.toConjAct k.val, Subtype.ext <| by
          change ConjAct.toConjAct k.val • x.val = x.val
          rw [ConjAct.toConjAct_smul, mul_inv_eq_iff_eq_mul]
          exact Subgroup.mem_centralizer_singleton_iff.1 k.property⟩
        invFun := fun k ↦ ⟨ConjAct.ofConjAct k.val, Subgroup.mem_centralizer_singleton_iff.2 <|
          mul_inv_eq_iff_eq_mul.1 (congrArg Subtype.val k.property)⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
    exact e.hasFoelnerSets_iff.1 (hcen x.val x.property)
  exact ConjAct.ofConjAct.hasFoelnerSets_iff.1 (h.hasFoelnerSets_of_stabilizer hstab)

/-- Every inner amenable commutative-transitive group admits Følner sets. -/
theorem IsInnerAmenable.hasFoelnerSets_of_isCommTransitive (h : IsInnerAmenable G)
    (hct : Group.IsCommTransitive G) : TauCeti.HasFoelnerSets G := by
  refine h.hasFoelnerSets_of_centralizer fun g hg ↦ ?_
  have hcomm := Group.isCommTransitive_iff_centralizer_isMulCommutative.1 hct g hg
  let _ : CommGroup (Subgroup.centralizer ({g} : Set G)) := { mul_comm := hcomm.is_comm.comm }
  let _ : TopologicalSpace (Subgroup.centralizer ({g} : Set G)) := ⊥
  have : DiscreteTopology (Subgroup.centralizer ({g} : Set G)) := ⟨rfl⟩
  have : TauCeti.Amenable (Subgroup.centralizer ({g} : Set G)) := TauCeti.Amenable.of_commGroup
  exact TauCeti.amenable_iff_hasFoelnerSets.1 this
end InnerAmenableBasic
end Group

namespace MulEquiv
/-- Inner amenability is invariant under group isomorphisms. -/
theorem isInnerAmenable_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsInnerAmenable G ↔ Group.IsInnerAmenable H := by
  let σ : ConjAct G →* ConjAct H :=
    ConjAct.toConjAct.toMonoidHom.comp (e.toMonoidHom.comp ConjAct.ofConjAct.toMonoidHom)
  let e' : {x : G // x ≠ 1} ≃ {y : H // y ≠ 1} :=
    { toFun := fun x ↦ ⟨e x.val, fun h ↦ x.property (e.map_eq_one_iff.1 h)⟩
      invFun := fun y ↦ ⟨e.symm y.val, fun h ↦ y.property (e.symm.map_eq_one_iff.1 h)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val) }
  refine MulAction.isAmenable_iff_of_equiv_surjective (σ := σ)
    (ConjAct.toConjAct.surjective.comp (e.surjective.comp ConjAct.ofConjAct.surjective))
    e' fun g x ↦ Subtype.ext ?_
  change e (ConjAct.ofConjAct g * x.val * (ConjAct.ofConjAct g)⁻¹) =
    e (ConjAct.ofConjAct g) * e x.val * (e (ConjAct.ofConjAct g))⁻¹
  simp
end MulEquiv

/-! ### 4. Diffuse inner amenability, arbitrarily large c-Følner sets, and ICC groups -/

namespace Group
section DiffuseBasic
variable {G : Type*} [Group G]

/-- Diffuse inner amenability is equivalent to a conjugation-invariant probability content
vanishing on all singletons. -/
theorem isDiffuseInnerAmenable_iff_singleton :
    IsDiffuseInnerAmenable G ↔
      ∃ ν : AddContent ℝ≥0∞ (univ : Set (Set G)),
        ν univ = 1 ∧ (∀ (g : ConjAct G) (A : Set G), ν (g • A) = ν A) ∧ ∀ x : G, ν {x} = 0 := by
  refine ⟨fun ⟨ν, h1, hinv, hfin⟩ ↦ ⟨ν, h1, hinv, fun x ↦ hfin {x} (finite_singleton x)⟩,
    fun ⟨ν, h1, hinv, hsing⟩ ↦ ⟨ν, h1, hinv, fun F hF ↦ ?_⟩⟩
  classical
  have hF_eq : F = ⋃ x ∈ hF.toFinset, ({x} : Set G) := by ext x; simp
  rw [hF_eq, addContent_biUnion_eq isSetRing_univ (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ hyz ↦ disjoint_singleton.2 hyz)]
  simp [hsing]

/-- Every diffusely inner amenable group is infinite. -/
theorem IsDiffuseInnerAmenable.infinite (h : IsDiffuseInnerAmenable G) : Infinite G := by
  obtain ⟨ν, h1, -, hfin⟩ := h; by_contra hnot
  have : Finite G := not_infinite_iff_finite.1 hnot
  exact one_ne_zero (h1.symm.trans (hfin univ finite_univ))

/-- No finite group is diffusely inner amenable. -/
theorem not_isDiffuseInnerAmenable_of_finite [Finite G] : ¬ IsDiffuseInnerAmenable G :=
  fun h ↦ h.infinite.not_finite ‹_›

/-- Every diffusely inner amenable group is inner amenable. -/
theorem IsDiffuseInnerAmenable.isInnerAmenable (h : IsDiffuseInnerAmenable G) :
    IsInnerAmenable G := by
  obtain ⟨ν, h1, hinv, hfin⟩ := h
  exact isInnerAmenable_iff_exists_addContent.2 ⟨ν, h1, hinv, hfin {1} (finite_singleton 1)⟩

/-- Every infinite group admitting Følner sets is diffusely inner amenable. -/
theorem IsDiffuseInnerAmenable.of_hasFoelnerSets [Infinite G] (h : TauCeti.HasFoelnerSets G) :
    IsDiffuseInnerAmenable G := by
  classical
  obtain ⟨m, hm1, hm⟩ := MulAction.isAmenable_iff_exists_positiveLinearMap.1
    (MulAction.isAmenable_self_iff_hasFoelnerSets.2 h)
  let slice (f : ℓ^∞(G, ℝ)) (x : G) : ℓ^∞(G, ℝ) :=
    lp.compRightInfty (fun y : G ↦ x * y⁻¹) f
  let Φ (f : ℓ^∞(G, ℝ)) : ℓ^∞(G, ℝ) :=
    lp.ofForallNormLe (fun x ↦ m (slice f x)) ‖f‖ fun x ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_apply_le_norm_of_map_one m hm1 _).trans (lp.norm_compRightInfty_le _ f)
  let M : ℓ^∞(G, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ m (Φ f)
      map_add' := fun f₁ f₂ ↦ by
        have hadd : Φ (f₁ + f₂) = Φ f₁ + Φ f₂ := lp.ext <| funext fun x ↦ by
          simp [Φ, slice, lp.compRightInfty_add]
        rw [hadd, map_add]
      map_smul' := fun c f ↦ by
        have hsmul : Φ (c • f) = c • Φ f := lp.ext <| funext fun x ↦ by
          simp [Φ, slice, lp.compRightInfty_smul]
        simp [hsmul]
      monotone' := fun _ _ hle ↦ OrderHomClass.mono m fun x ↦ by
        simp only [Φ, lp.ofForallNormLe_apply]
        exact OrderHomClass.mono m (lp.compRightInfty_mono _ hle) }
  have hM1 : M 1 = 1 := by
    have h1 : Φ 1 = 1 := lp.ext <| funext fun x ↦ by simp [Φ, slice, lp.compRightInfty_one, hm1]
    change m (Φ 1) = 1; rw [h1, hm1]
  have hM_left (g : G) (f : ℓ^∞(G, ℝ)) : M (lp.compRightInfty (g⁻¹ * ·) f) = M f := by
    have heq : Φ (lp.compRightInfty (g⁻¹ * ·) f) = lp.compRightInfty (g⁻¹ * ·) (Φ f) := by
      refine lp.ext <| funext fun x ↦ ?_
      simp only [Φ, lp.ofForallNormLe_apply, lp.compRightInfty_apply]
      congr 1; exact lp.ext <| funext fun y ↦ by simp [slice, mul_assoc]
    change m (Φ (lp.compRightInfty (g⁻¹ * ·) f)) = m (Φ f)
    rw [heq]; simpa only [smul_eq_mul] using hm g (Φ f)
  have hM_right (g : G) (f : ℓ^∞(G, ℝ)) : M (lp.compRightInfty (· * g) f) = M f := by
    have heq : Φ (lp.compRightInfty (· * g) f) = Φ f := by
      refine lp.ext <| funext fun x ↦ ?_
      simp only [Φ, lp.ofForallNormLe_apply]
      have hs : slice (lp.compRightInfty (· * g) f) x =
          lp.compRightInfty (g⁻¹ • ·) (slice f x) :=
        lp.ext <| funext fun y ↦ by simp [slice, mul_assoc]
      rw [hs, hm g (slice f x)]
    change m (Φ (lp.compRightInfty (· * g) f)) = m (Φ f); rw [heq]
  let ind (A : Set G) : ℓ^∞(G, ℝ) :=
    lp.ofForallNormLe (fun y : G ↦ if y ∈ A then (1 : ℝ) else 0) 1 fun y ↦ by
      split_ifs <;> norm_num
  have hM_nonneg (A : Set G) : 0 ≤ M (ind A) := by
    rw [← map_zero M]
    exact OrderHomClass.mono M fun y ↦ by
      simp only [ind, lp.ofForallNormLe_apply, FunLike.coe_zero, Pi.zero_apply]
      split_ifs <;> norm_num
  let ν : AddContent ℝ≥0∞ (univ : Set (Set G)) :=
    isSetRing_univ.addContent_of_union (fun A ↦ ENNReal.ofReal (M (ind A)))
      (by
        have h0 : ind ∅ = 0 := lp.ext <| funext fun y ↦ by simp [ind]
        rw [h0, map_zero, ENNReal.ofReal_zero])
      fun {A B} _ _ hdisj ↦ by
        have hu : ind (A ∪ B) = ind A + ind B := lp.ext <| funext fun y ↦ by
          simp only [ind, lp.ofForallNormLe_apply, FunLike.coe_add, Pi.add_apply, mem_union]
          by_cases hA : y ∈ A
          · have hB : y ∉ B := disjoint_left.1 hdisj hA
            simp [hA, hB]
          · by_cases hB : y ∈ B <;> simp [hA, hB]
        rw [hu, map_add, ENNReal.ofReal_add (hM_nonneg A) (hM_nonneg B)]
  have hν_apply (A : Set G) : ν A = ENNReal.ofReal (M (ind A)) := rfl
  have hν_univ : ν univ = 1 := by
    have h1 : ind univ = 1 := lp.ext <| funext fun y ↦ by simp [ind]
    rw [hν_apply, h1, hM1, ENNReal.ofReal_one]
  have hν_left (g : G) (A : Set G) : ν (g • A) = ν A := by
    have hind : ind (g • A) = lp.compRightInfty (g⁻¹ * ·) (ind A) := lp.ext <| funext fun y ↦ by
      simp only [ind, lp.ofForallNormLe_apply, lp.compRightInfty_apply,
        mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
    rw [hν_apply, hν_apply, hind, hM_left]
  refine isDiffuseInnerAmenable_iff_singleton.2 ⟨ν, hν_univ, fun g A ↦ ?_, fun x ↦ ?_⟩
  · have hind : ind (g • A) =
        lp.compRightInfty ((ConjAct.ofConjAct g)⁻¹ * ·)
          (lp.compRightInfty (· * ConjAct.ofConjAct g) (ind A)) := lp.ext <| funext fun y ↦ by
      simp only [ind, lp.ofForallNormLe_apply, lp.compRightInfty_apply,
        mem_smul_set_iff_inv_smul_mem, ConjAct.smul_def, ConjAct.ofConjAct_inv, inv_inv]
    rw [hν_apply, hν_apply, hind, hM_left, hM_right]
  · have horb : (MulAction.orbit G x).Infinite := by
      have : MulAction.orbit G x = univ := by
        ext y; exact ⟨fun _ ↦ mem_univ y, fun _ ↦ ⟨y * x⁻¹, by simp⟩⟩
      rw [this]; exact infinite_univ
    exact addContent_eq_zero_of_infinite_invariant hν_univ hν_left horb

/-- Every nontrivial group admitting Følner sets is inner amenable. -/
theorem IsInnerAmenable.of_hasFoelnerSets [Nontrivial G] (h : TauCeti.HasFoelnerSets G) :
    IsInnerAmenable G := by
  rcases finite_or_infinite G with _ | _
  · obtain ⟨x, hx⟩ := exists_ne (1 : G); have : Nonempty {y : G // y ≠ 1} := ⟨⟨x, hx⟩⟩
    exact MulAction.isAmenable_of_finite
  · exact (IsDiffuseInnerAmenable.of_hasFoelnerSets h).isInnerAmenable

/-- Every nontrivial amenable discrete group is inner amenable. -/
theorem IsInnerAmenable.of_amenable [TopologicalSpace G] [IsTopologicalGroup G]
    [DiscreteTopology G] [Nontrivial G] [TauCeti.Amenable G] : IsInnerAmenable G :=
  IsInnerAmenable.of_hasFoelnerSets (TauCeti.amenable_iff_hasFoelnerSets.1 ‹_›)

/-- For every ICC group, inner amenability coincides with diffuse inner amenability. -/
theorem IsICC.isInnerAmenable_iff_isDiffuseInnerAmenable [Group.IsICC G] :
    IsInnerAmenable G ↔ IsDiffuseInnerAmenable G := by
  refine ⟨fun h ↦ ?_, IsDiffuseInnerAmenable.isInnerAmenable⟩
  obtain ⟨ν, hν1, hν, hν_one⟩ := isInnerAmenable_iff_exists_addContent.1 h
  refine isDiffuseInnerAmenable_iff_singleton.2 ⟨ν, hν1, hν, fun x ↦ ?_⟩
  by_cases hx : x = 1
  · exact hx ▸ hν_one
  · have horb : (MulAction.orbit (ConjAct G) x).Infinite := by
      have heq : MulAction.orbit (ConjAct G) x = conjugatesOf x := by
        ext y; simp only [ConjAct.mem_orbit_conjAct, conjugatesOf, Set.mem_ofPred_eq, isConj_comm]
      rw [heq]; exact Group.IsICC.infinite_conjugatesOf x hx
    exact addContent_eq_zero_of_infinite_invariant hν1 hν horb
end DiffuseBasic
end Group

private theorem isDiffuseInnerAmenable_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hG : Group.IsDiffuseInnerAmenable G) : Group.IsDiffuseInnerAmenable H := by
  obtain ⟨ν, hν1, hν, hν_fin⟩ := hG
  refine ⟨ν.map e fun _ _ ↦ mem_univ _, by rw [AddContent.map_apply, preimage_univ, hν1],
    fun g S ↦ ?_, fun F hF ↦ ?_⟩
  · rw [AddContent.map_apply, AddContent.map_apply]
    have hpre : e ⁻¹' (g • S) = ConjAct.toConjAct (e.symm (ConjAct.ofConjAct g)) • (e ⁻¹' S) := by
      ext a; simp only [mem_preimage, mem_smul_set_iff_inv_smul_mem, ConjAct.smul_def,
        ConjAct.ofConjAct_toConjAct, inv_inv, map_mul, map_inv, e.apply_symm_apply]
    rw [hpre, hν]
  · rw [AddContent.map_apply]; exact hν_fin _ (hF.preimage e.injective.injOn)

namespace MulEquiv
/-- Diffuse inner amenability is invariant under group isomorphisms. -/
theorem isDiffuseInnerAmenable_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsDiffuseInnerAmenable G ↔ Group.IsDiffuseInnerAmenable H :=
  ⟨isDiffuseInnerAmenable_of_mulEquiv e, isDiffuseInnerAmenable_of_mulEquiv e.symm⟩
end MulEquiv

section DiffuseCFolnerProof

private theorem exists_diffuse_positiveLinearMap {G : Type*} [Group G] [DecidableEq G]
    (h : Group.IsDiffuseInnerAmenable G) :
    ∃ m : ℓ^∞(G, ℝ) →ₚ[ℝ] ℝ, m 1 = 1 ∧
      (∀ (g : ConjAct G) (f : ℓ^∞(G, ℝ)), m (lp.compRightInfty (g⁻¹ • ·) f) = m f) ∧
      ∀ F : Finset G, m (lp.ofForallNormLe (fun y : G ↦ if y ∈ F then (1 : ℝ) else 0) 1
        fun y ↦ by split_ifs <;> norm_num) = 0 := by
  obtain ⟨ν, hν1, hν, hν_fin⟩ := h
  let _ : TopologicalSpace G := ⊥; have : DiscreteTopology G := ⟨rfl⟩
  let eL : ℓ^∞(G, ℝ) ≃ₗ[ℝ] (G →ᵇ ℝ) := (lpBCFₗᵢ ℝ ℝ).toLinearEquiv
  have hfin : ∀ s ∈ (univ : Set (Set G)), ν s ≠ ∞ := fun s _ ↦
    addContent_ne_top_of_univ_ne_top (hν1.trans_ne ENNReal.one_ne_top) s
  let mBCF : (G →ᵇ ℝ) →ₚ[ℝ] ℝ :=
    (PositiveLinearMap.addContentEquiv G).symm ⟨ν.toReal hfin, AddContent.toReal_nonneg ν hfin⟩
  refine ⟨{ toLinearMap := mBCF.toLinearMap.comp eL.toLinearMap
            monotone' := fun _ _ hle ↦ mBCF.monotone' fun x ↦ hle x }, ?_, fun g f ↦ ?_, fun F ↦ ?_⟩
  · have he1 : eL 1 = 1 := BoundedContinuousFunction.ext fun _ ↦ rfl
    change mBCF (eL 1) = 1
    rw [he1, PositiveLinearMap.addContentEquiv_symm_apply_one, AddContent.toReal_apply, hν1,
      ENNReal.toReal_one]
  · let rC : C(G, G) := ⟨(g⁻¹ • ·), continuous_of_discreteTopology⟩
    let pullL : (G →ᵇ ℝ) →ₗ[ℝ] (G →ᵇ ℝ) :=
      { toFun := fun φ ↦ φ.compContinuous rC
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let mBCF_g : (G →ᵇ ℝ) →ₚ[ℝ] ℝ :=
      { toLinearMap := mBCF.toLinearMap.comp pullL
        monotone' := fun _ _ hle ↦ mBCF.monotone' fun x ↦ hle (g⁻¹ • x) }
    have hm_eq : mBCF_g = mBCF := by
      apply (PositiveLinearMap.addContentEquiv G).injective; ext s
      simp only [PositiveLinearMap.coe_addContentEquiv_apply, LinearMap.toAddContent_apply]
      change mBCF ((BoundedContinuousFunction.indicator s
        (isClopen_discrete s)).compContinuous rC) =
        mBCF (BoundedContinuousFunction.indicator s (isClopen_discrete s))
      rw [BoundedContinuousFunction.indicator_compContinuous]
      simp only [rC, ContinuousMap.coe_mk, preimage_smul_inv, mBCF,
        PositiveLinearMap.addContentEquiv_symm_apply_indicator, AddContent.toReal_apply, hν g s]
    have hpull : eL (lp.compRightInfty (g⁻¹ • ·) f) = (eL f).compContinuous rC :=
      BoundedContinuousFunction.ext fun y ↦ lp.compRightInfty_apply (g⁻¹ • ·) f y
    change mBCF (eL (lp.compRightInfty (g⁻¹ • ·) f)) = mBCF (eL f)
    rw [hpull]; exact DFunLike.congr_fun hm_eq (eL f)
  · have hind : eL (lp.ofForallNormLe (fun y : G ↦ if y ∈ F then (1 : ℝ) else 0) 1
        fun y ↦ by split_ifs <;> norm_num) =
        BoundedContinuousFunction.indicator (F : Set G) (isClopen_discrete _) := by
      ext y
      change (lp.ofForallNormLe (fun y : G ↦ if y ∈ F then (1 : ℝ) else 0) 1 _) y = _
      rw [lp.ofForallNormLe_apply, BoundedContinuousFunction.indicator_apply]
      by_cases hy : y ∈ F <;> simp [hy]
    change mBCF (eL _) = 0
    rw [hind, PositiveLinearMap.addContentEquiv_symm_apply_indicator, AddContent.toReal_apply,
      hν_fin (F : Set G) F.finite_toSet, ENNReal.toReal_zero]

/-- In a diffusely inner amenable group, for any finite `S, F ⊆ G` and `ε > 0`, there is an
`(S, ε)`-c-Følner set `T` disjoint from `F`. -/
private theorem exists_disjoint_cFolner {G : Type*} [Group G] [DecidableEq G]
    (h : Group.IsDiffuseInnerAmenable G) (S F : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset G, Disjoint T F ∧ Group.IsCFolnerSet S ε T := by
  classical
  obtain ⟨m, hm1, hminv, hmF⟩ := exists_diffuse_positiveLinearMap h
  let K : Finset (ConjAct G) := S.image ConjAct.toConjAct
  let v (x : {y : G // y ∉ F}) : K → lp (fun _ : G ↦ ℝ) 1 :=
    fun γ ↦ lp.single 1 (γ.val • x.val) 1 - lp.single 1 x.val 1
  have hcl : (0 : K → lp (fun _ : G ↦ ℝ) 1) ∈ closure (convexHull ℝ (Set.range v)) := by
    by_contra hnot
    obtain ⟨Λ, u, hΛ0, hΛ⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ _).closure isClosed_closure hnot
    rw [map_zero] at hΛ0
    let f : K → G → ℝ := fun γ y ↦ Λ (Pi.single γ (lp.single 1 y 1))
    have hf (γ : K) (y : G) : ‖f γ y‖ ≤ ‖Λ‖ := by
      simpa [f, Pi.norm_single] using Λ.le_opNorm (Pi.single γ (lp.single 1 y 1))
    have hv (x : {y : G // y ∉ F}) : Λ (v x) = ∑ γ : K, (f γ (γ.val • x.val) - f γ x.val) := by
      conv_lhs => rw [← Finset.univ_sum_single (v x)]
      simp only [v, map_sum, Pi.single_sub, map_sub, Finset.sum_sub_distrib, f]
    let Φ (γ : K) : ℓ^∞(G, ℝ) := lp.ofForallNormLe (f γ) ‖Λ‖ (hf γ)
    let H : ℓ^∞(G, ℝ) := ∑ γ : K, (lp.compRightInfty (γ.val • ·) (Φ γ) - Φ γ)
    have hH0 : m H = 0 := by
      have hinv (γ : K) : m (lp.compRightInfty (γ.val • ·) (Φ γ)) = m (Φ γ) := by
        simpa only [inv_inv] using hminv γ.val⁻¹ (Φ γ)
      simp only [H, map_sum, map_sub, hinv, sub_self, Finset.sum_const_zero]
    let indF : ℓ^∞(G, ℝ) := lp.ofForallNormLe (fun y : G ↦ if y ∈ F then (1 : ℝ) else 0) 1
      fun y ↦ by split_ifs <;> norm_num
    have hpt : u • (1 : ℓ^∞(G, ℝ)) - (u + ‖H‖) • indF ≤ H := fun y ↦ by
      simp only [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_one, Pi.sub_apply, Pi.smul_apply,
        Pi.one_apply, smul_eq_mul, mul_one, indF, lp.ofForallNormLe_apply]
      by_cases hy : y ∈ F
      · rw [ite_eq_left hy, mul_one]
        linarith [neg_le.1 ((neg_le_abs (H y)).trans
          (lp.norm_apply_le_norm ENNReal.top_ne_zero H y))]
      · rw [ite_eq_right hy, mul_zero, sub_zero]
        have hx := (hΛ _ (subset_closure (subset_convexHull ℝ _ ⟨⟨y, hy⟩, rfl⟩))).le
        rw [hv] at hx
        simpa only [H, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_sub, Pi.sub_apply,
          lp.compRightInfty_apply, Φ, lp.ofForallNormLe_apply] using hx
    have hle := OrderHomClass.mono m hpt
    rw [map_sub, map_smul, map_smul, hm1, hmF F, hH0, smul_eq_mul, smul_eq_mul, mul_one, mul_zero,
      sub_zero] at hle
    linarith
  obtain ⟨c, hc, hcε⟩ := Metric.mem_closure_iff.1 hcl (ε / (#K + 1)) (by positivity)
  rw [dist_zero_left] at hcε; rw [convexHull_range_eq_exists_affineCombination] at hc
  obtain ⟨s, w, hw0, hw1, rfl⟩ := hc
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hcε
  let p : G → ℝ := fun y ↦ ∑ x ∈ s, if x.val = y then w x else 0
  have hp0 : 0 ≤ p := fun y ↦ Finset.sum_nonneg fun x hx ↦ by
    split_ifs
    · exact hw0 x hx
    · exact le_rfl
  have hpF (y : G) (hy : y ∈ F) : p y = 0 :=
    Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun (heq : x.val = y) ↦ x.property (heq ▸ hy)
  let U : Finset G := s.image Subtype.val
  have hpU (y : G) (hy : y ∉ U) : p y = 0 :=
    Finset.sum_eq_zero fun x hx ↦ ite_eq_right fun heq ↦ hy (Finset.mem_image.2 ⟨x, hx, heq⟩)
  have hpfin : p.HasFiniteSupport :=
    U.finite_toSet.subset fun y hy ↦ by by_contra hnot; exact hy (hpU y hnot)
  have hp1 : ∑' y, p y = 1 := by
    rw [tsum_eq_sum hpU]
    calc ∑ y ∈ U, ∑ x ∈ s, (if x.val = y then w x else 0)
        = ∑ x ∈ s, ∑ y ∈ U, (if x.val = y then w x else 0) := Finset.sum_comm
      _ = ∑ x ∈ s, w x := Finset.sum_congr rfl fun x hx ↦ by simp [U, Finset.mem_image_of_mem _ hx]
      _ = 1 := hw1
  have hcomp (γ : K) : ⇑((∑ x ∈ s, w x • v x) γ) = fun y ↦ p (γ.val⁻¹ • y) - p y := by
    ext y; rw [Finset.sum_apply, FunLike.coe_sum, Finset.sum_apply]
    simp only [v, Pi.smul_apply, FunLike.coe_smul, FunLike.coe_sub, lp.coeFn_single, Pi.sub_apply,
      Pi.single_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, p]
    congr 1
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hiff : y = γ.val • x.val ↔ x.val = γ.val⁻¹ • y := by
          rw [eq_comm, eq_inv_smul_iff, eq_comm]
      simp only [hiff]
    · exact Finset.sum_congr rfl fun x _ ↦ by simp only [eq_comm]
  have hp_shift : ∑ γ ∈ K, ∑' y, |p (γ⁻¹ • y) - p y| < ε * ∑' y, p y := by
    have hnorm (γ : K) : ∑' y, |p (γ.val⁻¹ • y) - p y| ≤ ‖∑ x ∈ s, w x • v x‖ := by
      refine le_of_eq_of_le ?_ (norm_le_pi_norm _ γ)
      rw [lp.norm_eq_tsum_rpow (by simp), hcomp]; simp
    rw [hp1, mul_one]
    calc ∑ γ ∈ K, ∑' y, |p (γ⁻¹ • y) - p y|
        = ∑ γ : K, ∑' y, |p (γ.val⁻¹ • y) - p y| := (Finset.sum_coe_sort K _).symm
      _ ≤ ∑ _γ : K, ‖∑ x ∈ s, w x • v x‖ := Finset.sum_le_sum fun γ _ ↦ hnorm γ
      _ = #K * ‖∑ x ∈ s, w x • v x‖ := by simp
      _ ≤ #K * (ε / (#K + 1)) := by gcongr
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨wL, hwL, -, hmass, hboundary⟩ :=
    TauCeti.exists_finsupp_layerCake (G := ConjAct G) hp0 hpfin
  let L (t : ℝ) : Finset G := hpfin.toFinset.filter fun x ↦ t < p x
  have hsum_lt : (∑ t ∈ wL.support, wL t * ∑ γ ∈ K, (#((γ • L t) ∆ L t) : ℝ)) <
      ∑ t ∈ wL.support, wL t * (ε * #(L t)) := by
    simp only [hboundary, hmass, Finsupp.sum] at hp_shift; rw [Finset.sum_comm] at hp_shift
    simpa only [L, ← Finset.mul_sum, Finset.mul_sum, mul_left_comm] using hp_shift
  obtain ⟨t, -, ht_lt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  have hlt : ∑ γ ∈ K, (#((γ • L t) ∆ L t) : ℝ) < ε * #(L t) := lt_of_mul_lt_mul_left ht_lt (hwL t)
  have hLne : (L t).Nonempty := by
    by_contra hemp; simp [Finset.not_nonempty_iff_eq_empty.1 hemp] at hlt
  have hdisj : Disjoint (L t) F := Finset.disjoint_left.2 fun x hx hxF ↦
    hpfin.mem_toFinset.1 (Finset.mem_filter.1 hx).1 (hpF x hxF)
  exact ⟨L t, hdisj, hLne, fun g hg ↦ (Finset.single_le_sum (f := fun γ ↦ (#((γ • L t) ∆ L t) : ℝ))
    (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_image_of_mem ConjAct.toConjAct hg)).trans_lt hlt⟩

end DiffuseCFolnerProof

namespace Group

/-- **Characterization of diffuse inner amenability via arbitrarily large c-Følner sets**: a group
`G` is diffusely inner amenable if and only if for every finite `S ⊆ G`, every `ε > 0`, and every
`n : ℕ`, there exists an `(S, ε)`-c-Følner set `T` with `#T ≥ n`. -/
theorem isDiffuseInnerAmenable_iff_arbitrarily_large_cFolner {G : Type*} [Group G] [DecidableEq G] :
    IsDiffuseInnerAmenable G ↔
      ∀ (S : Finset G) (ε : ℝ), 0 < ε → ∀ n : ℕ,
        ∃ T : Finset G, n ≤ #T ∧ IsCFolnerSet S ε T := by
  constructor
  · intro h S ε hε n
    induction n with
    | zero =>
      obtain ⟨T, -, hT⟩ := exists_disjoint_cFolner h S ∅ hε; exact ⟨T, Nat.zero_le _, hT⟩
    | succ k ih =>
      obtain ⟨T₁, hk, hT₁ne, hT₁⟩ := ih
      obtain ⟨T₂, hdisj, hT₂ne, hT₂⟩ := exists_disjoint_cFolner h S T₁ hε
      refine ⟨T₁ ∪ T₂, ?_, hT₁ne.mono Finset.subset_union_left, fun g hg ↦ ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj.symm]; have := hT₂ne.card_pos; omega
      · let φ : G → G := fun t ↦ g * t * g⁻¹
        have hsub : ((T₁ ∪ T₂).image φ) ∆ (T₁ ∪ T₂) ⊆ (T₁.image φ ∆ T₁) ∪ (T₂.image φ ∆ T₂) :=
          fun x hx ↦ by
            simp only [Finset.image_union, Finset.mem_symmDiff, Finset.mem_union] at hx ⊢; tauto
        have hcard_le : (#(((T₁ ∪ T₂).image φ) ∆ (T₁ ∪ T₂)) : ℝ) ≤
            (#(T₁.image φ ∆ T₁) : ℝ) + (#(T₂.image φ ∆ T₂) : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hcard_eq : (#(T₁ ∪ T₂) : ℝ) = (#T₁ : ℝ) + (#T₂ : ℝ) := by
          exact_mod_cast Finset.card_union_of_disjoint hdisj.symm
        dsimp only [φ] at hcard_le; rw [hcard_eq]; linarith [hT₁ g hg, hT₂ g hg]
  · intro h; classical
    let _ : MeasurableSpace G := ⊤
    have : DiscreteMeasurableSpace G := ⟨fun _ ↦ trivial⟩
    have : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
    have : SMulInvariantMeasure (ConjAct G) G (Measure.count : Measure G) := ⟨fun g s _ ↦ by
      rw [preimage_smul, ← Set.image_smul,
        Measure.count_injective_image (MulAction.injective g⁻¹) s]⟩
    choose T hTcard hTcf using fun i : Finset G × ℕ ↦
      h i.1 (1 / (i.2 + 1)) (by positivity) (i.2 + 1)
    have hTne (i : Finset G × ℕ) : (T i).Nonempty := (hTcf i).1
    have hsnd : Tendsto (fun i : Finset G × ℕ ↦ i.2) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun _ _ hle ↦ hle.2) fun n ↦ ⟨(∅, n), le_rfl⟩
    have hbound : Tendsto (fun i : Finset G × ℕ ↦ ENNReal.ofReal (1 / (i.2 + 1 : ℝ)))
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat).comp hsnd
    have hF : IsFoelner (ConjAct G) (Measure.count : Measure G) atTop (fun i ↦ (T i : Set G)) := by
      refine ⟨Eventually.of_forall fun i ↦ (T i).measurableSet,
        Eventually.of_forall fun i ↦ by simp [(hTne i).ne_empty],
        Eventually.of_forall fun i ↦ by simp, fun γ ↦ ?_⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
        (Eventually.of_forall fun _ ↦ zero_le) ?_
      filter_upwards [eventually_ge_atTop ({ConjAct.ofConjAct γ}, 0)] with i hi
      exact ((Measure.count_smul_symmDiff_div_count_lt_ofReal_iff (hTne i) γ).2 <|
        (hTcf i).2 (ConjAct.ofConjAct γ) (hi.1 (Finset.mem_singleton_self _))).le
    have : (atTop : Filter (Finset G × ℕ)).NeBot := atTop_neBot
    let u : Ultrafilter (Finset G × ℕ) := Ultrafilter.of atTop
    have hu : (u : Filter (Finset G × ℕ)) ≤ atTop := Ultrafilter.of_le atTop
    have hFu := hF.mono hu
    refine isDiffuseInnerAmenable_iff_singleton.2
      ⟨hFu.addContent, hFu.addContent_univ, hFu.addContent_smul, fun x ↦ ?_⟩
    refine tendsto_nhds_unique (hFu.tendsto_addContent ({x} : Set G)) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hbound.mono_left hu)
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun i ↦ ?_)
    have hnum : Measure.count (({x} : Set G) ∩ (T i : Set G)) ≤ 1 :=
      (measure_mono Set.inter_subset_left).trans (by simp)
    have hden : ((i.2 + 1 : ℕ) : ℝ≥0∞) ≤ Measure.count (T i : Set G) := by
      rw [Measure.count_apply_finset]; exact_mod_cast hTcard i
    calc Measure.count (({x} : Set G) ∩ (T i : Set G)) / Measure.count (T i : Set G)
        ≤ 1 / ((i.2 + 1 : ℕ) : ℝ≥0∞) := ENNReal.div_le_div hnum hden
      _ = ENNReal.ofReal (1 / (i.2 + 1 : ℝ)) := by
          rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
            ← Nat.cast_add_one, ENNReal.ofReal_natCast]

/-! ### 5. Direct product theorem and finite-factor descent -/

section Product
variable {G H : Type*} [Group G] [Group H]

private theorem isInnerAmenable_prod_of_left (hG : IsInnerAmenable G) :
    IsInnerAmenable (G × H) := by
  obtain ⟨ν, hν1, hν⟩ := MulAction.isAmenable_iff.1 hG
  let ι : {x : G // x ≠ 1} → {p : G × H // p ≠ 1} :=
    fun x ↦ ⟨(x.val, 1), fun h ↦ x.property (congrArg Prod.fst h)⟩
  refine MulAction.isAmenable_iff.2 ⟨ν.map ι fun _ _ ↦ mem_univ _,
    by rw [AddContent.map_apply, preimage_univ, hν1], fun γ A ↦ ?_⟩
  rw [AddContent.map_apply, AddContent.map_apply]
  have hpre : ι ⁻¹' (γ • A) = ConjAct.toConjAct (ConjAct.ofConjAct γ).1 • (ι ⁻¹' A) := by
    ext x; simp only [mem_preimage, mem_smul_set_iff_inv_smul_mem]
    have hact : γ⁻¹ • ι x = ι ((ConjAct.toConjAct (ConjAct.ofConjAct γ).1)⁻¹ • x) :=
      Subtype.ext <| Prod.ext rfl (by simp [ι, ConjAct.smul_def])
    rw [hact]
  rw [hpre, hν]

/-- **Product theorem for inner amenability (Duchesne–Tucker-Drob–Wesolek)**: a direct product
`G × H` is inner amenable if and only if at least one factor is inner amenable. -/
theorem isInnerAmenable_prod_iff :
    IsInnerAmenable (G × H) ↔ IsInnerAmenable G ∨ IsInnerAmenable H := by
  classical
  constructor
  · intro h
    obtain ⟨ν, hν1, hν, hν_one⟩ := isInnerAmenable_iff_exists_addContent.1 h
    let A : Set (G × H) := {p | p.1 ≠ 1}
    have hA_top : ν A ≠ ∞ := addContent_ne_top_of_univ_ne_top (hν1.trans_ne ENNReal.one_ne_top) A
    by_cases hA0 : ν A = 0
    · right
      refine isInnerAmenable_iff_exists_addContent.2 ⟨ν.map Prod.snd fun _ _ ↦ mem_univ _,
        by rw [AddContent.map_apply, preimage_univ, hν1], fun h' S ↦ ?_, ?_⟩
      · rw [AddContent.map_apply, AddContent.map_apply]
        have hpre : (Prod.snd : G × H → H) ⁻¹' (h' • S) =
            ConjAct.toConjAct ((1 : G), ConjAct.ofConjAct h') • (Prod.snd ⁻¹' S) := by
          ext ⟨x, y⟩; simp only [mem_preimage, mem_smul_set_iff_inv_smul_mem, ConjAct.smul_def,
            ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, Prod.inv_mk, Prod.snd_mul]
        rw [hpre, hν]
      · rw [AddContent.map_apply]
        have hsub : (Prod.snd : G × H → H) ⁻¹' {1} ⊆ A ∪ {(1 : G × H)} := fun ⟨x, y⟩ hy ↦
          if hx1 : x = 1 then Or.inr (Prod.ext hx1 hy) else Or.inl hx1
        have hle : ν ((Prod.snd : G × H → H) ⁻¹' {1}) ≤ ν A + ν {(1 : G × H)} :=
          (addContent_mono isSetRing_univ.isSetSemiring (mem_univ _) (mem_univ _) hsub).trans
            (addContent_union_le isSetRing_univ (mem_univ _) (mem_univ _))
        rw [hA0, hν_one, add_zero] at hle; exact le_antisymm hle zero_le
    · left
      let νG : AddContent ℝ≥0∞ (univ : Set (Set G)) :=
        isSetRing_univ.addContent_of_union (fun S ↦ (ν A)⁻¹ * ν (Prod.fst ⁻¹' S ∩ A))
          (by simp) fun _ _ hdisj ↦ by
            rw [preimage_union, union_inter_distrib_right,
              addContent_union isSetRing_univ (mem_univ _) (mem_univ _)
                ((hdisj.preimage Prod.fst).mono inter_subset_left inter_subset_left), mul_add]
      have hνG (S : Set G) : νG S = (ν A)⁻¹ * ν (Prod.fst ⁻¹' S ∩ A) := rfl
      refine isInnerAmenable_iff_exists_addContent.2 ⟨νG, ?_, fun g S ↦ ?_, ?_⟩
      · rw [hνG, preimage_univ, univ_inter, ENNReal.inv_mul_cancel hA0 hA_top]
      · rw [hνG, hνG]; congr 1
        have hpre : (Prod.fst : G × H → G) ⁻¹' (g • S) ∩ A =
            ConjAct.toConjAct (ConjAct.ofConjAct g, (1 : H)) • (Prod.fst ⁻¹' S ∩ A) := by
          ext ⟨x, y⟩; simp only [mem_inter_iff, mem_preimage, mem_smul_set_iff_inv_smul_mem,
            ConjAct.smul_def, ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, Prod.inv_mk,
            Prod.fst_mul, A, Set.mem_ofPred_eq]
          refine and_congr_right fun _ ↦ ⟨fun hx h0 ↦ hx ?_, fun hx h0 ↦ hx (by simp [h0])⟩
          simpa [mul_assoc] using congrArg
            (fun z ↦ ConjAct.ofConjAct g * z * (ConjAct.ofConjAct g)⁻¹) h0
        rw [hpre, hν]
      · rw [hνG]; have hemp : (Prod.fst : G × H → G) ⁻¹' {1} ∩ A = ∅ := by ext ⟨x, y⟩; simp [A]
        rw [hemp, addContent_empty, mul_zero]
  · rintro (hG | hH)
    · exact isInnerAmenable_prod_of_left hG
    · exact (MulEquiv.prodComm (M := G) (N := H)).isInnerAmenable_iff.2
        (isInnerAmenable_prod_of_left hH)

/-- If `G × H` is diffusely inner amenable and `H` is finite, then `G` is diffusely inner
amenable. -/
theorem IsDiffuseInnerAmenable.of_prod_finite [Finite H] (h : IsDiffuseInnerAmenable (G × H)) :
    IsDiffuseInnerAmenable G := by
  obtain ⟨ν, hν1, hν, hν_fin⟩ := h
  refine isDiffuseInnerAmenable_iff_singleton.2 ⟨ν.map Prod.fst fun _ _ ↦ mem_univ _,
    by rw [AddContent.map_apply, preimage_univ, hν1], fun g S ↦ ?_, fun x ↦ ?_⟩
  · rw [AddContent.map_apply, AddContent.map_apply]
    have hpre : (Prod.fst : G × H → G) ⁻¹' (g • S) =
        ConjAct.toConjAct (ConjAct.ofConjAct g, (1 : H)) • (Prod.fst ⁻¹' S) := by
      ext ⟨x, y⟩; simp only [mem_preimage, mem_smul_set_iff_inv_smul_mem, ConjAct.smul_def,
        ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, Prod.inv_mk, Prod.fst_mul]
    rw [hpre, hν]
  · rw [AddContent.map_apply]
    have : (Prod.fst : G × H → G) ⁻¹' {x} = ({x} : Set G) ×ˢ (univ : Set H) := by ext ⟨a, b⟩; simp
    rw [this]; exact hν_fin _ ((finite_singleton x).prod finite_univ)
end Product

/-! ### 6. Free groups and `[Nontrivial]` witnesses -/

section Witnesses
/-- Every non-abelian free group `FreeGroup α` (`[Nontrivial α]`) fails to be inner amenable. -/
theorem not_isInnerAmenable_freeGroup {α : Type*} [Nontrivial α] :
    ¬ IsInnerAmenable (FreeGroup α) := by
  intro h
  have hct : Group.IsCommTransitive (FreeGroup α) := by
    rw [Group.isCommTransitive_iff_centralizer_isMulCommutative]
    intro g hg
    obtain ⟨⟨r, k⟩, ⟨hk, hrk, hnp⟩, -⟩ := IsFreeGroup.exists_maximalRoot hg
    rw [IsFreeGroup.centralizer_singleton_eq_zpowers hk hnp hrk]
    exact ⟨⟨fun ⟨_, m, rfl⟩ ⟨_, n, rfl⟩ ↦ Subtype.ext <| by
      change r ^ m * r ^ n = r ^ n * r ^ m
      rw [← zpow_add, ← zpow_add, add_comm]⟩⟩
  let _ : TopologicalSpace (FreeGroup α) := ⊥; have : DiscreteTopology (FreeGroup α) := ⟨rfl⟩
  exact TauCeti.not_amenable_freeGroup
    (TauCeti.Amenable.of_hasFoelnerSets (h.hasFoelnerSets_of_isCommTransitive hct))

/-- `[Nontrivial]` positive witness: `Multiplicative ℤ` is diffusely inner amenable. -/
theorem isDiffuseInnerAmenable_multiplicative_int :
    IsDiffuseInnerAmenable (Multiplicative ℤ) := by
  let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
  have : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
  have : TauCeti.Amenable (Multiplicative ℤ) := TauCeti.Amenable.of_commGroup
  exact IsDiffuseInnerAmenable.of_hasFoelnerSets (TauCeti.amenable_iff_hasFoelnerSets.1 this)

/-- `[Nontrivial]` positive witness: `Multiplicative ℤ` is inner amenable. -/
theorem isInnerAmenable_multiplicative_int : IsInnerAmenable (Multiplicative ℤ) :=
  isDiffuseInnerAmenable_multiplicative_int.isInnerAmenable

/-- `[Nontrivial]` negative witness: `FreeGroup (Fin 2)` is not inner amenable. -/
theorem not_isInnerAmenable_freeGroup_fin_two : ¬ IsInnerAmenable (FreeGroup (Fin 2)) :=
  not_isInnerAmenable_freeGroup

/-- `[Nontrivial]` finite positive witness: `Multiplicative (ZMod 2)` is inner amenable. -/
theorem isInnerAmenable_multiplicative_zmod_two : IsInnerAmenable (Multiplicative (ZMod 2)) := by
  have : Nontrivial (Multiplicative (ZMod 2)) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  exact IsInnerAmenable.of_hasFoelnerSets
    (MulAction.isAmenable_self_iff_hasFoelnerSets.1 MulAction.isAmenable_of_finite)

/-- `[Nontrivial]` negative witness for diffuse inner amenability: `Multiplicative (ZMod 2)` is
finite and hence not diffusely inner amenable. -/
theorem not_isDiffuseInnerAmenable_multiplicative_zmod_two :
    ¬ IsDiffuseInnerAmenable (Multiplicative (ZMod 2)) := not_isDiffuseInnerAmenable_of_finite

/-- `[Nontrivial]` infinite separating witness: `FreeGroup (Fin 2) × Multiplicative (ZMod 2)` is
inner amenable. -/
theorem isInnerAmenable_freeGroup_prod_zmod_two :
    IsInnerAmenable (FreeGroup (Fin 2) × Multiplicative (ZMod 2)) :=
  isInnerAmenable_prod_iff.2 (Or.inr isInnerAmenable_multiplicative_zmod_two)

/-- `[Nontrivial]` infinite separating witness: `FreeGroup (Fin 2) × Multiplicative (ZMod 2)` is
not diffusely inner amenable, separating `IsInnerAmenable` from `IsDiffuseInnerAmenable` among
infinite groups. -/
theorem not_isDiffuseInnerAmenable_freeGroup_prod_zmod_two :
    ¬ IsDiffuseInnerAmenable (FreeGroup (Fin 2) × Multiplicative (ZMod 2)) :=
  fun h ↦ not_isInnerAmenable_freeGroup_fin_two h.of_prod_finite.isInnerAmenable

/-- Sharpness witness: the trivial group `Unit` admits Følner sets (is amenable) yet is not inner
amenable, showing that `[Nontrivial G]` cannot be dropped from
`IsInnerAmenable.of_hasFoelnerSets`. -/
theorem hasFoelnerSets_unit_and_not_isInnerAmenable :
    TauCeti.HasFoelnerSets Unit ∧ ¬ IsInnerAmenable Unit :=
  ⟨MulAction.isAmenable_self_iff_hasFoelnerSets.1 MulAction.isAmenable_of_finite,
    not_isInnerAmenable_of_subsingleton⟩
end Witnesses
end Group
