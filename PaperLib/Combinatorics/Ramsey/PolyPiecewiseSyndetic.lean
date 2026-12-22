module

public import PaperLib.Combinatorics.CentralSet.Basic
public import Mathlib.Algebra.Group.Subsemigroup.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import PaperLib.Combinatorics.Ramsey.BergelsonLeibman
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Abel

/-!
# Polynomial van der Waerden Theorems for Piecewise Syndetic Sets

This module derives piecewise-syndetic polynomial van der Waerden theorems in additive
commutative groups, rings, thick additive subsemigroups, and `ℕ` under standard Lean axioms from
`Combinatorics.exists_mono_poly_addCommGroup` and
`PaperLib.Set.IsAddPiecewiseSyndeticSet.exists_mem_inter_isAddPiecewiseSyndeticSet`.

## Main declarations

- Subsemigroup & preimage transfer: `Set.isThickSet_image_val_iff`,
  `Set.isThickSet_preimage_val_iff`, `Set.isPiecewiseSyndeticSet_image_val_iff`,
  `Set.isPiecewiseSyndeticSet_preimage_val_iff` (and additive variants),
  `Set.IsThickSet.biInter_leftPreimageSet`, `Set.IsPiecewiseSyndeticSet.of_biUnion_leftPreimageSet`.
- Polynomial van der Waerden (groups, rings, thick subsemigroups, `ℕ`):
  `Set.IsAddPiecewiseSyndeticSet.exists_poly_shift_isAddPiecewiseSyndeticSet` (`_mul`, `_notMem`,
  `_one`, `_of_addSubsemigroup`, `_nat`), and `exists_ring_poly_shift_isAddPiecewiseSyndeticSet`.
- Sharpness & witnesses: `Set.not_exists_poly_shift_const_one`,
  `Set.not_exists_poly_shift_singleton_zero`, `Set.exists_nonThick_addSubsemigroup_not_image`,
  `Set.exists_square_shift_isAddPiecewiseSyndeticSet_nat`.

## References

* Matt Bowen, *Composite Ramsey theorems via trees*, arXiv:2210.14311 (2022) (source licensed
  under CC BY 4.0).
-/

public section

namespace Set

/-! ### 1. Thick Subsemigroup and Shift-Preimage Transfer -/

section SubsemigroupTransfer

/-- An internal subset $A \subseteq S$ of a thick subsemigroup $S \le G$ is thick in $S$ if and
only if `Subtype.val '' A` is thick in $G$. -/
@[to_additive isAddThickSet_image_val_iff
  /-- An internal subset $A \subseteq S$ of an additively thick subsemigroup $S \le G$ is
  additively thick in $S$ if and only if `Subtype.val '' A` is additively thick in $G$. -/]
theorem isThickSet_image_val_iff {G : Type*} [Semigroup G] {S : Subsemigroup G}
    (hS : IsThickSet (S : Set G)) {A : Set S} :
    IsThickSet (Subtype.val '' A) ↔ IsThickSet A := by
  classical
  constructor
  · intro hA F
    obtain ⟨g₀, _⟩ := hS ∅; obtain ⟨g₁, hg₁⟩ := hS {g₀}
    let s₀ : S := ⟨g₀ * g₁, hg₁ g₀ (Finset.mem_singleton_self g₀)⟩
    obtain ⟨g, hg⟩ := hA (insert (s₀ : G) (F.image fun u : S ↦ (u : G) * (s₀ : G)))
    obtain ⟨s₁, _, hs₁eq⟩ := hg (s₀ : G) (Finset.mem_insert_self _ _)
    refine ⟨s₁, fun u huF ↦ ?_⟩
    obtain ⟨x, hxA, hxeq⟩ :=
      hg ((u : G) * (s₀ : G)) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ huF))
    have hval : x = u * s₁ := Subtype.val_injective
      (show (x : G) = (u : G) * (s₁ : G) by rw [hxeq, mul_assoc, ← hs₁eq])
    exact hval ▸ hxA
  · intro hA F
    obtain ⟨g, hg⟩ := hS F; let F_S : Finset S :=
        F.attach.image fun t ↦ ⟨t.val * g, hg t.val t.property⟩
    obtain ⟨s, hs⟩ := hA F_S
    refine ⟨g * (s : G), fun t htF ↦ ?_⟩
    let u : S := ⟨t * g, hg t htF⟩
    exact ⟨u * s, hs u (Finset.mem_image.mpr ⟨⟨t, htF⟩, Finset.mem_attach F _, rfl⟩),
      mul_assoc t g (s : G)⟩

/-- A subset $A \subseteq G$ contained in a thick subsemigroup $S \le G$ is thick in $G$ if and
only if `(Subtype.val : S → G) ⁻¹' A` is thick in $S$. -/
@[to_additive isAddThickSet_preimage_val_iff
  /-- A subset $A \subseteq G$ contained in an additively thick subsemigroup $S \le G$ is
  additively thick in $G$ if and only if `(Subtype.val : S → G) ⁻¹' A` is additively thick in $S$.
-/]
theorem isThickSet_preimage_val_iff {G : Type*} [Semigroup G] {S : Subsemigroup G}
    (hS : IsThickSet (S : Set G)) {A : Set G} (hA : A ⊆ (S : Set G)) :
    IsThickSet ((Subtype.val : S → G) ⁻¹' A) ↔ IsThickSet A := by
  have himg : ((Subtype.val : S → G) '' ((Subtype.val : S → G) ⁻¹' A)) = A :=
    Set.image_preimage_eq_iff.mpr fun x hx ↦ ⟨⟨x, hA hx⟩, rfl⟩
  rw [← isThickSet_image_val_iff hS, himg]

/-- An internal subset $A \subseteq S$ of a thick subsemigroup $S$ of a commutative semigroup $G$
is piecewise syndetic in $S$ if and only if `Subtype.val '' A` is piecewise syndetic in $G$. -/
@[to_additive isAddPiecewiseSyndeticSet_image_val_iff
  /-- An internal subset $A \subseteq S$ of an additively thick subsemigroup $S$ of an additive
  commutative semigroup $G$ is additively piecewise syndetic in $S$ if and only if
  `Subtype.val '' A` is additively piecewise syndetic in $G$. -/]
theorem isPiecewiseSyndeticSet_image_val_iff {G : Type*} [CommSemigroup G] {S : Subsemigroup G}
    (hS : IsThickSet (S : Set G)) {A : Set S} :
    IsPiecewiseSyndeticSet (Subtype.val '' A) ↔ IsPiecewiseSyndeticSet A := by
  classical
  constructor
  · intro hA; rw [isPiecewiseSyndeticSet_iff] at hA ⊢
    obtain ⟨K, ⟨k₀, hk₀⟩, hT⟩ := hA; obtain ⟨m, hm⟩ := hS K
    let H : Finset S := K.attach.image fun k ↦ ⟨k.val * m, hm k.val k.property⟩
    refine ⟨H, ⟨⟨k₀ * m, hm k₀ hk₀⟩,
      Finset.mem_image.mpr ⟨⟨k₀, hk₀⟩, Finset.mem_attach K _, rfl⟩⟩, fun F ↦ ?_⟩
    obtain ⟨g, hg⟩ := hT (insert m ((F ×ˢ K).image fun uk ↦ (uk.1 : G) * uk.2 * m * m))
    obtain ⟨j₀, hj₀K, hj₀_mem⟩ := Set.mem_iUnion₂.mp (hg m (Finset.mem_insert_self _ _))
    obtain ⟨s, _, hseq⟩ := mem_leftPreimageSet_iff.mp hj₀_mem
    refine ⟨s, fun u huF ↦ ?_⟩
    have hz := hg ((u : G) * j₀ * m * m) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(u, j₀), Finset.mem_product.mpr ⟨huF, hj₀K⟩, rfl⟩))
    obtain ⟨k, hkK, hk_mem⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨y, hyA, hyeq⟩ := mem_leftPreimageSet_iff.mp hk_mem
    have hval : ((⟨k * m, hm k hkK⟩ * (u * s) : S) : G) = (y : G) := by
      change (k * m) * ((u : G) * (s : G)) = (y : G)
      rw [hseq, hyeq]; simp only [mul_left_comm, mul_comm]
    exact Set.mem_iUnion₂.mpr ⟨⟨k * m, hm k hkK⟩, Finset.mem_image.mpr
      ⟨⟨k, hkK⟩, Finset.mem_attach K _, rfl⟩,
      mem_leftPreimageSet_iff.mpr (Subtype.val_injective hval ▸ hyA)⟩
  · intro hA; rw [isPiecewiseSyndeticSet_iff] at hA ⊢; obtain ⟨H, hHne, hT⟩ := hA
    refine ⟨H.image Subtype.val, hHne.image Subtype.val,
      ((isThickSet_image_val_iff hS).mpr hT).mono ?_⟩
    rintro x ⟨s, hs, rfl⟩; obtain ⟨h, hhH, hhs⟩ := Set.mem_iUnion₂.mp hs
    exact Set.mem_iUnion₂.mpr ⟨(h : G), Finset.mem_image_of_mem Subtype.val hhH,
      mem_leftPreimageSet_iff.mpr ⟨h * s, mem_leftPreimageSet_iff.mp hhs, rfl⟩⟩

/-- A subset $A \subseteq G$ contained in a thick subsemigroup $S$ of a commutative semigroup $G$
is piecewise syndetic in $G$ if and only if `(Subtype.val : S → G) ⁻¹' A` is piecewise syndetic in
$S$. -/
@[to_additive isAddPiecewiseSyndeticSet_preimage_val_iff
  /-- A subset $A \subseteq G$ contained in an additively thick subsemigroup $S$ of an additive
  commutative semigroup $G$ is additively piecewise syndetic in $G$ if and only if
  `(Subtype.val : S → G) ⁻¹' A` is additively piecewise syndetic in $S$. -/]
theorem isPiecewiseSyndeticSet_preimage_val_iff {G : Type*} [CommSemigroup G] {S : Subsemigroup G}
    (hS : IsThickSet (S : Set G)) {A : Set G} (hA : A ⊆ (S : Set G)) :
    IsPiecewiseSyndeticSet ((Subtype.val : S → G) ⁻¹' A) ↔ IsPiecewiseSyndeticSet A := by
  have himg : ((Subtype.val : S → G) '' ((Subtype.val : S → G) ⁻¹' A)) = A :=
    Set.image_preimage_eq_iff.mpr fun x hx ↦ ⟨⟨x, hA hx⟩, rfl⟩
  rw [← isPiecewiseSyndeticSet_image_val_iff hS, himg]

/-- Finite intersections of left-translation preimages preserve thickness in any semigroup. -/
@[to_additive IsAddThickSet.biInter_leftAddPreimageSet
  /-- Finite intersections of additive left-translation preimages preserve additive thickness in
  any additive semigroup. -/]
theorem IsThickSet.biInter_leftPreimageSet {S ι : Type*} [Semigroup S] {T : Set S}
    (hT : IsThickSet T) (K : Finset ι) (f : ι → S) :
    IsThickSet (⋂ k ∈ K, leftPreimageSet (f k) T) := by
  classical
  intro F; obtain ⟨s, hs⟩ := hT ((K ×ˢ F).image fun kf ↦ f kf.1 * kf.2)
  refine ⟨s, fun u huF ↦ Set.mem_iInter₂.mpr fun k hkK ↦ ?_⟩
  rw [mem_leftPreimageSet_iff, ← mul_assoc]
  exact hs (f k * u) (Finset.mem_image.mpr ⟨(k, u), Finset.mem_product.mpr ⟨hkK, huF⟩, rfl⟩)

/-- If a finite union of left-translation preimages of $B \subseteq S$ is piecewise syndetic, then
$B$ itself is piecewise syndetic. -/
@[to_additive IsAddPiecewiseSyndeticSet.of_biUnion_leftAddPreimageSet
  /-- If a finite union of additive left-translation preimages of $B \subseteq S$ is additively
  piecewise syndetic, then $B$ itself is additively piecewise syndetic. -/]
theorem IsPiecewiseSyndeticSet.of_biUnion_leftPreimageSet {S ι : Type*} [Semigroup S] {B : Set S}
    {K : Finset ι} {f : ι → S} (hU : IsPiecewiseSyndeticSet (⋃ k ∈ K, leftPreimageSet (f k) B)) :
    IsPiecewiseSyndeticSet B := by
  classical
  rw [isPiecewiseSyndeticSet_iff] at hU ⊢
  obtain ⟨G, hGne, hT⟩ := hU; have ⟨g₀, hg₀G⟩ := hGne; have _ : Nonempty S := ⟨g₀⟩
  have hKne : K.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
    simp only [Finset.notMem_empty, Set.iUnion_false, Set.iUnion_empty] at hT
    exact not_isPiecewiseSyndeticSet_empty (isPiecewiseSyndeticSet_iff.mpr ⟨G, hGne, hT⟩)
  obtain ⟨k₀, hk₀⟩ := hKne
  refine ⟨(K ×ˢ G).image fun kg ↦ f kg.1 * kg.2,
    ⟨f k₀ * g₀, Finset.mem_image.mpr ⟨(k₀, g₀), Finset.mem_product.mpr ⟨hk₀, hg₀G⟩, rfl⟩⟩,
    hT.mono fun s hs ↦ ?_⟩
  obtain ⟨g, hgG, hgs⟩ := Set.mem_iUnion₂.mp hs
  obtain ⟨k, hkK, hks⟩ := Set.mem_iUnion₂.mp (mem_leftPreimageSet_iff.mp hgs)
  rw [mem_leftPreimageSet_iff, ← mul_assoc] at hks
  exact Set.mem_iUnion₂.mpr ⟨f k * g,
    Finset.mem_image.mpr ⟨(k, g), Finset.mem_product.mpr ⟨hkK, hgG⟩, rfl⟩,
    mem_leftPreimageSet_iff.mpr hks⟩

end SubsemigroupTransfer

/-! ### 2. Piecewise-Syndetic Polynomial van der Waerden Theorems -/

section PolyPiecewiseSyndetic

private lemma isAddThickSet_nonneg_int : IsAddThickSet {z : ℤ | (0 : ℤ) ≤ z} := fun F ↦ by
  refine ⟨((F.sup Int.natAbs : ℕ) : ℤ), fun t htF ↦ ?_⟩
  have habs : |t| ≤ ((F.sup Int.natAbs : ℕ) : ℤ) := by
    simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr (Finset.le_sup (f := Int.natAbs) htF)
  have hle := (abs_le.mp habs).1; exact Set.mem_ofPred_eq.mpr (by omega)

private lemma isAddPiecewiseSyndeticSet_addEquiv_iff {S₁ S₂ : Type*}
    [AddSemigroup S₁] [AddSemigroup S₂] (e : S₁ ≃+ S₂) {A : Set S₁} :
    IsAddPiecewiseSyndeticSet (e '' A) ↔ IsAddPiecewiseSyndeticSet A := by
  classical
  have hthick : ∀ T : Set S₁, IsAddThickSet (e '' T) ↔ IsAddThickSet T := fun T ↦ ⟨fun hT F ↦ by
    obtain ⟨s, hs⟩ := hT (F.image e); refine ⟨e.symm s, fun t htF ↦ ?_⟩
    obtain ⟨x, hxT, hxeq⟩ := hs (e t) (Finset.mem_image_of_mem e htF)
    exact e.injective (show e (t + e.symm s) = e x by rw [map_add, e.apply_symm_apply, hxeq]) ▸ hxT,
    fun hT F ↦ by
    obtain ⟨s, hs⟩ := hT (F.image e.symm)
    exact ⟨e s, fun t htF ↦ ⟨e.symm t + s, hs (e.symm t) (Finset.mem_image_of_mem e.symm htF),
      by rw [map_add, e.apply_symm_apply]⟩⟩⟩
  rw [isAddPiecewiseSyndeticSet_iff, isAddPiecewiseSyndeticSet_iff]
  refine ⟨fun ⟨G, hGne, hT⟩ ↦ ⟨G.image e.symm, hGne.image e.symm, (hthick _).mp (hT.mono ?_)⟩,
    fun ⟨G, hGne, hT⟩ ↦ ⟨G.image e, hGne.image e, ((hthick _).mpr hT).mono ?_⟩⟩
  · intro s hs; obtain ⟨g, hgG, hgs⟩ := Set.mem_iUnion₂.mp hs
    obtain ⟨a, haA, haeq⟩ := mem_leftAddPreimageSet_iff.mp hgs
    have heq : e (e.symm g + e.symm s) = e a := by
      rw [map_add, e.apply_symm_apply, e.apply_symm_apply, haeq]
    exact ⟨e.symm s, Set.mem_iUnion₂.mpr ⟨e.symm g, Finset.mem_image_of_mem e.symm hgG,
      mem_leftAddPreimageSet_iff.mpr (e.injective heq ▸ haA)⟩, e.apply_symm_apply s⟩
  · rintro x ⟨s, hs, rfl⟩; obtain ⟨g, hgG, hgs⟩ := Set.mem_iUnion₂.mp hs
    exact Set.mem_iUnion₂.mpr ⟨e g, Finset.mem_image_of_mem e hgG,
      mem_leftAddPreimageSet_iff.mpr ⟨g + s, mem_leftAddPreimageSet_iff.mp hgs, map_add e g s⟩⟩

/-- **Piecewise-syndetic polynomial van der Waerden theorem in additive commutative groups**:
for every additively piecewise syndetic `A : Set G`, finite family `F` of zero-constant
polynomial tuples `ι → ℤ[X]`, and generators `v : ι → G`, there exists `d ≥ 1` such that
`A ∩ ⋂ p ∈ F, leftAddPreimageSet (∑ i, ((p i).eval d) • v i) A` is additively piecewise
syndetic. -/
theorem IsAddPiecewiseSyndeticSet.exists_poly_shift_isAddPiecewiseSyndeticSet
    {G ι : Type*} [AddCommGroup G] [Fintype ι] {A : Set G}
    (hA : IsAddPiecewiseSyndeticSet A) (F : Finset (ι → Polynomial ℤ))
    (hF : ∀ p ∈ F, ∀ i, (p i).eval 0 = 0) (v : ι → G) :
    ∃ d : ℕ, 1 ≤ d ∧
      IsAddPiecewiseSyndeticSet
        (A ∩ ⋂ p ∈ F, leftAddPreimageSet (∑ i, ((p i).eval (d : ℤ)) • v i) A) := by
  classical
  obtain ⟨Y, T, hY, hT, hYT⟩ :=
    isAddPiecewiseSyndeticSet_iff_exists_isAddSyndeticSet_inter_isAddThickSet.mp hA
  obtain ⟨H, hH⟩ := isAddSyndeticSet_iff.mp hY
  let c : G → {h : G // h ∈ H} := fun s ↦ ⟨(hH s).choose, (hH s).choose_spec.1⟩
  have hc_mem : ∀ s : G, (c s : G) + s ∈ Y := fun s ↦ (hH s).choose_spec.2
  obtain ⟨B, K, _, hmono⟩ :=
    Combinatorics.exists_mono_poly_addCommGroup (κ := {h : G // h ∈ H}) F hF
  let Box : Finset (ι → ℤ) := Fintype.piFinset fun _ : ι ↦ Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hBox : ∀ {u : ι → ℤ}, (∀ i, |u i| ≤ (B : ℤ)) → u ∈ Box := fun hu ↦
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (abs_le.mp (hu i))
  let K₀ : Finset G := ((H ×ˢ Box).image fun hu ↦ hu.1 + ∑ i, hu.2 i • v i) ∪
    ((H ×ˢ (Box ×ˢ (Finset.Icc 1 K ×ˢ F))).image
      fun x ↦ x.1 + ∑ i, (x.2.1 i + (x.2.2.2 i).eval (x.2.2.1 : ℤ)) • v i)
  have hcov : (⋂ k ∈ K₀, leftAddPreimageSet k T) ⊆
      ⋃ d ∈ Finset.Icc 1 K, ⋃ k ∈ K₀, leftAddPreimageSet k
        (A ∩ ⋂ p ∈ F, leftAddPreimageSet (∑ i, ((p i).eval (d : ℤ)) • v i) A) := by
    intro a₀ ha₀; obtain ⟨u, d, col, hu, hd1, hdK, hc0, hcp⟩ := hmono a₀ v c
    let k : G := (col : G) + ∑ i, u i • v i
    have hk_mem : k ∈ K₀ := Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(col.val, u), Finset.mem_product.mpr ⟨col.property, hBox hu⟩, rfl⟩)
    have hka₀_T : k + a₀ ∈ T := mem_leftAddPreimageSet_iff.mp (Set.mem_iInter₂.mp ha₀ k hk_mem)
    have hka₀_Y : k + a₀ ∈ Y := by
      have hmem := hc_mem (a₀ + ∑ i, u i • v i)
      rw [hc0] at hmem; simpa only [k, add_assoc, add_left_comm, add_comm] using hmem
    refine Set.mem_iUnion₂.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd1, hdK⟩, Set.mem_iUnion₂.mpr
      ⟨k, hk_mem, mem_leftAddPreimageSet_iff.mpr ⟨hYT ▸ ⟨hka₀_Y, hka₀_T⟩,
        Set.mem_iInter₂.mpr fun p hpF ↦ ?_⟩⟩⟩
    rw [mem_leftAddPreimageSet_iff]
    let k' : G := (col : G) + ∑ i, (u i + (p i).eval (d : ℤ)) • v i
    have hk'_mem : k' ∈ K₀ := Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(col.val, u, d, p), Finset.mem_product.mpr ⟨col.property, Finset.mem_product.mpr ⟨hBox hu,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdK⟩, hpF⟩⟩⟩, rfl⟩)
    have hk'a₀_T : k' + a₀ ∈ T := mem_leftAddPreimageSet_iff.mp (Set.mem_iInter₂.mp ha₀ k' hk'_mem)
    have hk'a₀_Y : k' + a₀ ∈ Y := by
      have hmem := hc_mem (a₀ + ∑ i, (u i + (p i).eval (d : ℤ)) • v i)
      rw [hcp p hpF] at hmem; simpa only [k', add_assoc, add_left_comm, add_comm] using hmem
    have hsum : (∑ i, (p i).eval (d : ℤ) • v i) + (k + a₀) = k' + a₀ := by
      simp only [k, k', add_smul, Finset.sum_add_distrib]; abel
    rw [hsum, hYT]; exact ⟨hk'a₀_Y, hk'a₀_T⟩
  have hT₁ := (hT.biInter_leftAddPreimageSet K₀ id).isAddPiecewiseSyndeticSet
  obtain ⟨d, hd_mem, hP⟩ :=
    PaperLib.Set.IsAddPiecewiseSyndeticSet.exists_mem_inter_isAddPiecewiseSyndeticSet hT₁ hcov
  exact ⟨d, (Finset.mem_Icc.mp hd_mem).1,
    (hP.mono Set.inter_subset_right).of_biUnion_leftAddPreimageSet⟩

/-- **Multiple-step variant**: for any prescribed `r ≥ 1`, the step `d ≥ 1` in
`Set.IsAddPiecewiseSyndeticSet.exists_poly_shift_isAddPiecewiseSyndeticSet` may be chosen to
satisfy `r ∣ d`. -/
theorem IsAddPiecewiseSyndeticSet.exists_poly_shift_mul
    {G ι : Type*} [AddCommGroup G] [Fintype ι] {A : Set G}
    (hA : IsAddPiecewiseSyndeticSet A) (F : Finset (ι → Polynomial ℤ))
    (hF : ∀ p ∈ F, ∀ i, (p i).eval 0 = 0) (v : ι → G) {r : ℕ} (hr : 1 ≤ r) :
    ∃ d : ℕ, 1 ≤ d ∧ r ∣ d ∧
      IsAddPiecewiseSyndeticSet
        (A ∩ ⋂ p ∈ F, leftAddPreimageSet (∑ i, ((p i).eval (d : ℤ)) • v i) A) := by
  classical
  let shift (p : ι → Polynomial ℤ) : ι → Polynomial ℤ :=
    fun i ↦ (p i).comp (Polynomial.C (r : ℤ) * Polynomial.X)
  let F' : Finset (ι → Polynomial ℤ) := F.image shift
  have hF' : ∀ q ∈ F', ∀ i, (q i).eval 0 = 0 := fun q hq i ↦ by
    obtain ⟨p, hpF, rfl⟩ := Finset.mem_image.mp hq; simp [shift, Polynomial.eval_comp, hF p hpF i]
  obtain ⟨d, hd1, hP⟩ := hA.exists_poly_shift_isAddPiecewiseSyndeticSet F' hF' v
  refine ⟨r * d, Nat.mul_pos hr hd1, ⟨d, rfl⟩, hP.mono (Set.inter_subset_inter_right A fun x hx ↦
    Set.mem_iInter₂.mpr fun p hpF ↦ ?_)⟩
  simpa [shift, Polynomial.eval_comp, Nat.cast_mul] using
    Set.mem_iInter₂.mp hx (shift p) (Finset.mem_image_of_mem shift hpF)

/-- **Avoidance variant**: in any additive commutative group, the polynomial step `d ≥ 1` may be
chosen outside any prescribed finite set `avoid : Finset ℕ`. -/
theorem IsAddPiecewiseSyndeticSet.exists_poly_shift_notMem
    {G ι : Type*} [AddCommGroup G] [Fintype ι] {A : Set G}
    (hA : IsAddPiecewiseSyndeticSet A) (F : Finset (ι → Polynomial ℤ))
    (hF : ∀ p ∈ F, ∀ i, (p i).eval 0 = 0) (v : ι → G) (avoid : Finset ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ d ∉ avoid ∧
      IsAddPiecewiseSyndeticSet
        (A ∩ ⋂ p ∈ F, leftAddPreimageSet (∑ i, ((p i).eval (d : ℤ)) • v i) A) := by
  let r : ℕ := avoid.sup id + 1
  obtain ⟨d, hd1, hdvd, hP⟩ := hA.exists_poly_shift_mul F hF v (Nat.le_add_left 1 _)
  have hge : r ≤ d := Nat.le_of_dvd hd1 hdvd
  refine ⟨d, hd1, fun hmem ↦ ?_, hP⟩
  have hle : d ≤ avoid.sup id := Finset.le_sup (f := id) hmem; dsimp only [r] at hge; omega

/-- **One-dimensional group specialization**: for zero-constant polynomials `F : Finset ℤ[X]` and
`v : G`, there exists `d ≥ 1` making `A ∩ ⋂ p ∈ F, leftAddPreimageSet (p.eval d • v) A`
additively piecewise syndetic. -/
theorem IsAddPiecewiseSyndeticSet.exists_poly_shift_one
    {G : Type*} [AddCommGroup G] {A : Set G} (hA : IsAddPiecewiseSyndeticSet A)
    (F : Finset (Polynomial ℤ)) (hF : ∀ p ∈ F, p.eval 0 = 0) (v : G) :
    ∃ d : ℕ, 1 ≤ d ∧
      IsAddPiecewiseSyndeticSet
        (A ∩ ⋂ p ∈ F, leftAddPreimageSet ((p.eval (d : ℤ)) • v) A) := by
  classical
  obtain ⟨d, hd1, hP⟩ := hA.exists_poly_shift_isAddPiecewiseSyndeticSet
    (F.image fun p (_ : Unit) ↦ p)
    (fun q hq _ ↦ by obtain ⟨p, hpF, rfl⟩ := Finset.mem_image.mp hq; exact hF p hpF) (fun _ ↦ v)
  refine ⟨d, hd1, hP.mono (Set.inter_subset_inter_right A fun x hx ↦
    Set.mem_iInter₂.mpr fun p hpF ↦ ?_)⟩
  simpa using Set.mem_iInter₂.mp hx (fun _ : Unit ↦ p) (Finset.mem_image_of_mem _ hpF)

/-- **Ring polynomial evaluation theorem**: for a ring `R`, additively piecewise syndetic
`A : Set R`, zero-constant polynomial tuples `F : Finset (ι → Polynomial R)`, and `x : ι → R`,
there exists `d ≥ 1` making `A ∩ ⋂ p ∈ F, leftAddPreimageSet (∑ i, (p i).eval (d • x i)) A`
additively piecewise syndetic. -/
theorem IsAddPiecewiseSyndeticSet.exists_ring_poly_shift_isAddPiecewiseSyndeticSet
    {R ι : Type*} [Ring R] [Fintype ι] {A : Set R}
    (hA : IsAddPiecewiseSyndeticSet A) (F : Finset (ι → Polynomial R))
    (hF : ∀ p ∈ F, ∀ i, (p i).eval 0 = 0) (x : ι → R) :
    ∃ d : ℕ, 1 ≤ d ∧
      IsAddPiecewiseSyndeticSet
        (A ∩ ⋂ p ∈ F, leftAddPreimageSet (∑ i, (p i).eval ((d : ℤ) • x i)) A) := by
  classical
  let D : ℕ := F.sup fun p ↦ Finset.univ.sup fun i ↦ (p i).natDegree
  let ι' := {p : ι → Polynomial R // p ∈ F} × ι × Fin D
  let v : ι' → R := fun t ↦ (t.1.val t.2.1).coeff (t.2.2 : ℕ).succ * x t.2.1 ^ (t.2.2 : ℕ).succ
  let toTuple (p : {q : ι → Polynomial R // q ∈ F}) : ι' → Polynomial ℤ := fun t ↦
    if t.1 = p then Polynomial.X ^ (t.2.2 : ℕ).succ else 0
  let F' : Finset (ι' → Polynomial ℤ) := F.attach.image toTuple
  have hF' : ∀ q ∈ F', ∀ t, (q t).eval 0 = 0 := fun q hq t ↦ by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
    by_cases ht : t.1 = p <;> simp [toTuple, ht, zero_pow (Nat.succ_ne_zero _)]
  obtain ⟨d, hd1, hP⟩ := hA.exists_poly_shift_isAddPiecewiseSyndeticSet F' hF' v
  refine ⟨d, hd1, hP.mono (Set.inter_subset_inter_right A fun y hy ↦
    Set.mem_iInter₂.mpr fun p hpF ↦ ?_)⟩
  have hy' := Set.mem_iInter₂.mp hy (toTuple ⟨p, hpF⟩)
    (Finset.mem_image_of_mem toTuple (Finset.mem_attach F ⟨p, hpF⟩))
  have heq : (∑ t : ι', ((toTuple ⟨p, hpF⟩ t).eval (d : ℤ)) • v t) =
      ∑ i : ι, (p i).eval ((d : ℤ) • x i) := by
    have hterm : ∀ t : ι', ((toTuple ⟨p, hpF⟩ t).eval (d : ℤ)) • v t =
        if t.1 = ⟨p, hpF⟩ then
          (p t.2.1).coeff (t.2.2 : ℕ).succ * ((d : ℤ) • x t.2.1) ^ (t.2.2 : ℕ).succ
        else 0 := fun ⟨q, i, k⟩ ↦ by
      by_cases hqp : q = ⟨p, hpF⟩
      · subst hqp
        simp only [toTuple, v, ↓reduceIte, Polynomial.eval_pow, Polynomial.eval_X, zsmul_eq_mul]
        rw [(Int.cast_commute (d : ℤ) (x i)).mul_pow, Int.cast_pow, ← mul_assoc,
          ((Int.cast_commute (d : ℤ) ((p i).coeff (k : ℕ).succ)).pow_left _).eq, mul_assoc]
      · simp [toTuple, hqp]
    simp_rw [hterm]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem ⟨p, hpF⟩ (Finset.mem_univ _)]
    · simp only [↓reduceIte, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpdeg : (p i).natDegree < D + 1 := Nat.lt_succ_of_le <|
        le_trans (Finset.le_sup (f := fun j ↦ (p j).natDegree) (Finset.mem_univ i))
          (Finset.le_sup (f := fun q ↦ Finset.univ.sup fun j ↦ (q j).natDegree) hpF)
      have hc0 : (p i).coeff 0 = 0 := (Polynomial.coeff_zero_eq_eval_zero (p i)).trans (hF p hpF i)
      rw [Polynomial.eval_eq_sum_range' hpdeg, ← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ]
      simp [hc0]
    · intro q _ hne; simp [hne]
  simpa only [heq] using hy'

/-- **One-dimensional ring polynomial evaluation theorem**: for a ring `R`, additively piecewise
syndetic `A : Set R`, zero-constant polynomials `F : Finset (Polynomial R)`, and `x₀ : R`, there
exists `d ≥ 1` making `A ∩ ⋂ p ∈ F, leftAddPreimageSet (p.eval (d • x₀)) A` additively piecewise
syndetic. -/
theorem IsAddPiecewiseSyndeticSet.exists_ring_poly_shift_one
    {R : Type*} [Ring R] {A : Set R} (hA : IsAddPiecewiseSyndeticSet A)
    (F : Finset (Polynomial R)) (hF : ∀ p ∈ F, p.eval 0 = 0) (x₀ : R) :
    ∃ d : ℕ, 1 ≤ d ∧
      IsAddPiecewiseSyndeticSet (A ∩ ⋂ p ∈ F, leftAddPreimageSet (p.eval ((d : ℤ) • x₀)) A) := by
  classical
  obtain ⟨d, hd1, hP⟩ := hA.exists_ring_poly_shift_isAddPiecewiseSyndeticSet
    (F.image fun p (_ : Unit) ↦ p)
    (fun q hq _ ↦ by obtain ⟨p, hpF, rfl⟩ := Finset.mem_image.mp hq; exact hF p hpF)
    (fun _ ↦ x₀)
  refine ⟨d, hd1, hP.mono (Set.inter_subset_inter_right A fun y hy ↦
    Set.mem_iInter₂.mpr fun p hpF ↦ ?_)⟩
  simpa using Set.mem_iInter₂.mp hy (fun _ : Unit ↦ p) (Finset.mem_image_of_mem _ hpF)

private lemma isAddPiecewiseSyndeticSet_shift_of_addSubsemigroup
    {G ι : Type*} [AddCommGroup G] [Fintype ι] {S : AddSubsemigroup G}
    (hS : IsAddThickSet (S : Set G)) {A : Set S} (F : Finset (ι → Polynomial ℤ)) (v : ι → G)
    (d : ℕ) (hP : IsAddPiecewiseSyndeticSet ((Subtype.val '' A) ∩
      ⋂ p ∈ F, leftAddPreimageSet (∑ i, ((p i).eval (d : ℤ)) • v i) (Subtype.val '' A))) :
    IsAddPiecewiseSyndeticSet (A ∩ ⋂ p ∈ F,
      {a : S | (a : G) + ∑ i, ((p i).eval (d : ℤ)) • v i ∈ Subtype.val '' A}) := by
  rw [← isAddPiecewiseSyndeticSet_image_val_iff hS]
  have himg : (Subtype.val '' (A ∩ ⋂ p ∈ F,
      {a : S | (a : G) + ∑ i, ((p i).eval (d : ℤ)) • v i ∈ Subtype.val '' A}) : Set G) =
        (Subtype.val '' A) ∩ ⋂ p ∈ F,
          leftAddPreimageSet (∑ i, ((p i).eval (d : ℤ)) • v i) (Subtype.val '' A) := by
    ext x; refine ⟨fun ⟨a, ⟨haA, haF⟩, hax⟩ ↦ ⟨⟨a, haA, hax⟩, Set.mem_iInter₂.mpr fun p hpF ↦ by
        rw [mem_leftAddPreimageSet_iff, ← hax, add_comm]; exact Set.mem_iInter₂.mp haF p hpF⟩,
      fun ⟨⟨a, haA, hax⟩, hxF⟩ ↦ ⟨a, ⟨haA, Set.mem_iInter₂.mpr fun p hpF ↦ by
        have hp := Set.mem_iInter₂.mp hxF p hpF
        rw [mem_leftAddPreimageSet_iff, ← hax, add_comm] at hp; exact hp⟩, hax⟩⟩
  rwa [himg]

/-- **Thick subsemigroup polynomial van der Waerden theorem**: if `S : AddSubsemigroup G` is
additively thick in `[AddCommGroup G]` and `A : Set S` is additively piecewise syndetic in `S`,
then there exists `d ≥ 1` such that
`A ∩ ⋂ p ∈ F, {a : S | (a : G) + ∑ i, ((p i).eval d) • v i ∈ Subtype.val '' A}` is additively
piecewise syndetic in `S`. -/
theorem IsAddPiecewiseSyndeticSet.exists_poly_shift_isAddPiecewiseSyndeticSet_of_addSubsemigroup
    {G ι : Type*} [AddCommGroup G] [Fintype ι] {S : AddSubsemigroup G}
    (hS : IsAddThickSet (S : Set G)) {A : Set S} (hA : IsAddPiecewiseSyndeticSet A)
    (F : Finset (ι → Polynomial ℤ)) (hF : ∀ p ∈ F, ∀ i, (p i).eval 0 = 0) (v : ι → G) :
    ∃ d : ℕ, 1 ≤ d ∧ IsAddPiecewiseSyndeticSet (A ∩ ⋂ p ∈ F,
      {a : S | (a : G) + ∑ i, ((p i).eval (d : ℤ)) • v i ∈ Subtype.val '' A}) := by
  have hImg := (isAddPiecewiseSyndeticSet_image_val_iff hS).mpr hA
  obtain ⟨d, hd1, hP⟩ := hImg.exists_poly_shift_isAddPiecewiseSyndeticSet F hF v
  exact ⟨d, hd1, isAddPiecewiseSyndeticSet_shift_of_addSubsemigroup hS F v d hP⟩

/-- **Multiple-step thick subsemigroup variant**: for any prescribed `r ≥ 1`, the step `d ≥ 1` in
`exists_poly_shift_isAddPiecewiseSyndeticSet_of_addSubsemigroup` may satisfy `r ∣ d`. -/
theorem IsAddPiecewiseSyndeticSet.exists_poly_shift_mul_of_addSubsemigroup
    {G ι : Type*} [AddCommGroup G] [Fintype ι] {S : AddSubsemigroup G}
    (hS : IsAddThickSet (S : Set G)) {A : Set S} (hA : IsAddPiecewiseSyndeticSet A)
    (F : Finset (ι → Polynomial ℤ)) (hF : ∀ p ∈ F, ∀ i, (p i).eval 0 = 0) (v : ι → G)
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ d : ℕ, 1 ≤ d ∧ r ∣ d ∧ IsAddPiecewiseSyndeticSet (A ∩ ⋂ p ∈ F,
      {a : S | (a : G) + ∑ i, ((p i).eval (d : ℤ)) • v i ∈ Subtype.val '' A}) := by
  obtain ⟨d, hd1, hdvd, hP⟩ :=
    ((isAddPiecewiseSyndeticSet_image_val_iff hS).mpr hA).exists_poly_shift_mul F hF v hr
  exact ⟨d, hd1, hdvd, isAddPiecewiseSyndeticSet_shift_of_addSubsemigroup hS F v d hP⟩

/-- **Avoidance thick subsemigroup variant**: the step `d ≥ 1` in a thick additive subsemigroup
may be chosen outside any finite set `avoid : Finset ℕ`. -/
theorem IsAddPiecewiseSyndeticSet.exists_poly_shift_notMem_of_addSubsemigroup
    {G ι : Type*} [AddCommGroup G] [Fintype ι] {S : AddSubsemigroup G}
    (hS : IsAddThickSet (S : Set G)) {A : Set S} (hA : IsAddPiecewiseSyndeticSet A)
    (F : Finset (ι → Polynomial ℤ)) (hF : ∀ p ∈ F, ∀ i, (p i).eval 0 = 0) (v : ι → G)
    (avoid : Finset ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ d ∉ avoid ∧ IsAddPiecewiseSyndeticSet (A ∩ ⋂ p ∈ F,
      {a : S | (a : G) + ∑ i, ((p i).eval (d : ℤ)) • v i ∈ Subtype.val '' A}) := by
  obtain ⟨d, hd1, hnot, hP⟩ :=
    ((isAddPiecewiseSyndeticSet_image_val_iff hS).mpr hA).exists_poly_shift_notMem F hF v avoid
  exact ⟨d, hd1, hnot, isAddPiecewiseSyndeticSet_shift_of_addSubsemigroup hS F v d hP⟩

/-- **Natural-number piecewise-syndetic polynomial van der Waerden theorem**: for any additively
piecewise syndetic `A : Set ℕ` and zero-constant polynomials `F : Finset (Polynomial ℕ)`, there
exists `d ≥ 1` such that `A ∩ ⋂ p ∈ F, leftAddPreimageSet (p.eval d) A` is additively piecewise
syndetic in `ℕ`. -/
theorem IsAddPiecewiseSyndeticSet.exists_poly_shift_nat {A : Set ℕ}
    (hA : IsAddPiecewiseSyndeticSet A) (F : Finset (Polynomial ℕ))
    (hF : ∀ p ∈ F, p.eval 0 = 0) :
    ∃ d : ℕ, 1 ≤ d ∧
      IsAddPiecewiseSyndeticSet (A ∩ ⋂ p ∈ F, leftAddPreimageSet (p.eval d) A) := by
  classical
  let S_nat : AddSubsemigroup ℤ :=
    { carrier := {z : ℤ | (0 : ℤ) ≤ z}
      add_mem' := fun ha hb ↦ add_nonneg (Set.mem_ofPred_eq.mp ha) (Set.mem_ofPred_eq.mp hb) }
  let e : ℕ ≃+ S_nat :=
    { toFun := fun n ↦ ⟨(n : ℤ), Int.natCast_nonneg n⟩, invFun := fun z ↦ z.val.toNat
      left_inv := Int.toNat_natCast, right_inv :=
          fun z ↦ Subtype.ext (Int.toNat_of_nonneg z.property)
      map_add' := fun m n ↦ Subtype.ext (Nat.cast_add m n) }
  have hev : ∀ (p : Polynomial ℕ) (n : ℕ),
      (p.map (Nat.castRingHom ℤ)).eval (n : ℤ) = ((p.eval n : ℕ) : ℤ) := fun p n ↦ by
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
    push_cast; rfl
  let lift (p : Polynomial ℕ) : Unit → Polynomial ℤ := fun _ ↦ p.map (Nat.castRingHom ℤ)
  let F' : Finset (Unit → Polynomial ℤ) := F.image lift
  have hF' : ∀ q ∈ F', ∀ _ : Unit, (q ()).eval 0 = 0 := fun q hq _ ↦ by
    obtain ⟨p, hpF, rfl⟩ := Finset.mem_image.mp hq; simp [lift, hF p hpF]
  have hAe := (isAddPiecewiseSyndeticSet_addEquiv_iff e).mpr hA
  obtain ⟨d, hd1, hP⟩ := hAe.exists_poly_shift_isAddPiecewiseSyndeticSet_of_addSubsemigroup
    isAddThickSet_nonneg_int F' hF' (fun _ ↦ 1)
  refine ⟨d, hd1, (isAddPiecewiseSyndeticSet_addEquiv_iff e).mp (hP.mono ?_)⟩
  rintro s ⟨⟨n, hnA, rfl⟩, hnF⟩; refine ⟨n, ⟨hnA, Set.mem_iInter₂.mpr fun p hpF ↦ ?_⟩, rfl⟩
  obtain ⟨_, ⟨m, hmA, rfl⟩, hmeq⟩ :=
    Set.mem_iInter₂.mp hnF (lift p) (Finset.mem_image_of_mem lift hpF)
  have hZ : (n : ℤ) + ((p.eval d : ℕ) : ℤ) = (m : ℤ) := by
    simpa [e, lift, hev p d, smul_eq_mul, mul_one] using hmeq.symm
  rw [mem_leftAddPreimageSet_iff, add_comm, show n + p.eval d = m by omega]; exact hmA

end PolyPiecewiseSyndetic

/-! ### 3. Sharpness Counterexamples and Concrete Witness -/

section SharpnessAndWitnesses

/-- **Sharpness of the zero-constant-term hypothesis**: `{x : ℤ | Even x}` is additively
piecewise syndetic in `ℤ`, yet for `p = Polynomial.C 1` and every `d : ℕ`,
`A ∩ leftAddPreimageSet (p.eval d • 1) A = ∅`. -/
theorem not_exists_poly_shift_const_one :
    IsAddPiecewiseSyndeticSet {x : ℤ | Even x} ∧ ∀ d : ℕ,
      ({x : ℤ | Even x} ∩ leftAddPreimageSet
          (((Polynomial.C 1 : Polynomial ℤ).eval (d : ℤ)) • (1 : ℤ)) {x : ℤ | Even x} = ∅) ∧
        ¬ IsAddPiecewiseSyndeticSet ({x : ℤ | Even x} ∩ leftAddPreimageSet
          (((Polynomial.C 1 : Polynomial ℤ).eval (d : ℤ)) • (1 : ℤ)) {x : ℤ | Even x}) := by
  have hsyn : IsAddSyndeticSet {x : ℤ | Even x} := isAddSyndeticSet_iff.mpr ⟨{0, 1}, fun s ↦ by
    rcases Int.even_or_odd s with ⟨k, _⟩ | ⟨k, _⟩
    exacts [⟨0, by simp, ⟨k, by omega⟩⟩, ⟨1, by simp, ⟨k + 1, by omega⟩⟩]⟩
  refine ⟨hsyn.isAddPiecewiseSyndeticSet, fun d ↦ ?_⟩
  have hemp : ({x : ℤ | Even x} ∩ leftAddPreimageSet
      (((Polynomial.C 1 : Polynomial ℤ).eval (d : ℤ)) • (1 : ℤ)) {x : ℤ | Even x}) = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_leftAddPreimageSet_iff,
      Polynomial.eval_C, one_smul, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨k, _⟩ ⟨m, _⟩; omega
  rw [hemp]; exact ⟨rfl, not_isAddPiecewiseSyndeticSet_empty⟩

/-- **Sharpness of piecewise syndeticity on `A`**: `{0} : Set ℤ` is not additively piecewise
syndetic in `ℤ`, and for `p = Polynomial.X` and every `d ≥ 1`,
`{0} ∩ leftAddPreimageSet (p.eval d • 1) {0} = ∅`. -/
theorem not_exists_poly_shift_singleton_zero :
    ¬ IsAddPiecewiseSyndeticSet ({0} : Set ℤ) ∧ ∀ d : ℕ, 1 ≤ d →
      (({0} : Set ℤ) ∩ leftAddPreimageSet
          (((Polynomial.X : Polynomial ℤ).eval (d : ℤ)) • (1 : ℤ)) ({0} : Set ℤ) = ∅) ∧
        ¬ IsAddPiecewiseSyndeticSet (({0} : Set ℤ) ∩ leftAddPreimageSet
          (((Polynomial.X : Polynomial ℤ).eval (d : ℤ)) • (1 : ℤ)) ({0} : Set ℤ)) := by
  have hnot : ¬ IsAddPiecewiseSyndeticSet ({0} : Set ℤ) := by
    rw [isAddPiecewiseSyndeticSet_iff]; rintro ⟨G, _, hT⟩
    obtain ⟨s, hs⟩ := hT ((Finset.range (G.card + 1)).image Int.ofNat)
    have hsub : ((Finset.range (G.card + 1)).image Int.ofNat).image (· + s) ⊆ G.image (-·) := by
      intro y hy; obtain ⟨t, htF, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨g, hgG, hgt⟩ := Set.mem_iUnion₂.mp (hs t htF)
      rw [mem_leftAddPreimageSet_iff, Set.mem_singleton_iff] at hgt
      exact Finset.mem_image.mpr ⟨g, hgG, by omega⟩
    have hc := Finset.card_image_of_injective ((Finset.range (G.card + 1)).image Int.ofNat)
      (add_left_injective s)
    rw [Finset.card_image_of_injective _ Int.ofNat_injective, Finset.card_range] at hc
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le; omega
  refine ⟨hnot, fun d hd1 ↦ ?_⟩
  have hemp : (({0} : Set ℤ) ∩ leftAddPreimageSet
      (((Polynomial.X : Polynomial ℤ).eval (d : ℤ)) • (1 : ℤ)) ({0} : Set ℤ)) = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, mem_leftAddPreimageSet_iff,
      Polynomial.eval_X, smul_eq_mul, mul_one, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx0; subst hx0; omega
  rw [hemp]; exact ⟨rfl, not_isAddPiecewiseSyndeticSet_empty⟩

/-- **Sharpness of thickness in subsemigroup transfer**: `{0} ≤ ℤ` is not additively thick in `ℤ`,
and `Set.univ` is additively piecewise syndetic in `{0}` while its image `{0}` is not. -/
theorem exists_nonThick_addSubsemigroup_not_image :
    ∃ (S : AddSubsemigroup ℤ) (A : Set S), ¬ IsAddThickSet (S : Set ℤ) ∧
      IsAddPiecewiseSyndeticSet A ∧ ¬ IsAddPiecewiseSyndeticSet (Subtype.val '' A) := by
  let S : AddSubsemigroup ℤ :=
    { carrier := {0}, add_mem' := fun ha hb ↦ by rw [Set.mem_singleton_iff] at ha hb ⊢; omega }
  have _ : Nonempty S := ⟨⟨0, rfl⟩⟩
  refine ⟨S, Set.univ, fun hS ↦ ?_, isAddPiecewiseSyndeticSet_univ, ?_⟩
  · obtain ⟨s, hs⟩ := hS {0, 1}
    have h0 : (0 + s : ℤ) = 0 := hs 0 (by simp)
    have h1 : (1 + s : ℤ) = 0 := hs 1 (by simp); omega
  · have himg : ((Subtype.val : S → ℤ) '' (Set.univ : Set S)) = {0} := by
      ext x; exact ⟨fun ⟨y, _, hy⟩ ↦ hy ▸ y.property, fun hx ↦ ⟨⟨0, rfl⟩, trivial, hx.symm⟩⟩
    rw [himg]; exact not_exists_poly_shift_singleton_zero.1

/-- **Concrete nontrivial polynomial shift witness on `ℕ`**: `{n : ℕ | Even n}` is a proper
additively piecewise syndetic subset of `ℕ`, and `d = 2` witnesses that
`A ∩ leftAddPreimageSet ((Polynomial.X ^ 2).eval 2) A` is additively piecewise syndetic. -/
theorem exists_square_shift_isAddPiecewiseSyndeticSet_nat :
    IsAddPiecewiseSyndeticSet {n : ℕ | Even n} ∧ {n : ℕ | Even n} ≠ Set.univ ∧
      IsAddPiecewiseSyndeticSet ({n : ℕ | Even n} ∩
        leftAddPreimageSet ((Polynomial.X ^ 2 : Polynomial ℕ).eval 2) {n : ℕ | Even n}) := by
  have heq : ({n : ℕ | Even n} ∩ leftAddPreimageSet
      ((Polynomial.X ^ 2 : Polynomial ℕ).eval 2) {n : ℕ | Even n}) = {n : ℕ | Even n} := by
    ext n; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_leftAddPreimageSet_iff,
      Polynomial.eval_pow, Polynomial.eval_X, and_iff_left_iff_imp]
    rintro ⟨k, _⟩; exact ⟨k + 2, by omega⟩
  rw [heq]; exact ⟨isAddSyndeticSet_even_nat.1.isAddPiecewiseSyndeticSet,
    isAddSyndeticSet_even_nat.2, isAddSyndeticSet_even_nat.1.isAddPiecewiseSyndeticSet⟩

end SharpnessAndWitnesses

end Set

end
