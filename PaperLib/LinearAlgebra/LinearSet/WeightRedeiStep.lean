module

public import PaperLib.FieldTheory.FiniteDirection.Linearized
public import PaperLib.LinearAlgebra.LinearSet.Basic
public import PaperLib.LinearAlgebra.LinearSet.BlockingSet

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Planar Rédei Slices and Hyperplane Pencils for Affine Direction Sets

For a finite field `F` of cardinality `q = Nat.card F` and a finite-dimensional `F`-vector space
`V`, this module develops the coordinate-free affine-coset, planar Rédei slice, and hyperplane
pencil reductions underlying the Storme–Sziklai prime-characteristic line-multiplicity theorem in
`PaperLib`:

1. **Affine subspace cosets (`affineSubspaceCoset`)**: cosets `{w : V | w - v ∈ H.submodule}` of
   projective subspaces `H : Projectivization.Subspace F V`, together with exact intersection counts
   `(S ∩ affineSubspaceCoset F v H).ncard = q ^ (Module.finrank F H.submodule - 1)` whenever
   `S.ncard = q ^ (Module.finrank F V - 1)` and `(H : Set (ℙ F V))` is not contained in
   `Projectivization.affineDirectionSet F S`.
2. **Planar Rédei slice lower bounds (`planar_two_mul_direction_ge_of_not_dvd`,
   `two_mul_ncard_sdiff_ge_of_slice_secant`, `one_le_ncard_sdiff_of_slice_one`)**: reducing any
   `2`-dimensional affine slice with a `1`-point direction and a non-`ringChar F`-divisible secant
   line to `FiniteField.case_s_eq_one_bound`.
3. **Hyperplane pencils through a determined direction (`directionContainedHyperplanes`,
   `directionContainedHyperplanes_nonempty`,
   `ncard_affineLine_eq_of_unique_contained_hyperplane`)**: double counting point-hyperplane
   incidences across all `qSum q (n - 1)` projective hyperplanes through `R ∈ D` to prove that at
   least one hyperplane through `R` lies wholly in `D`, and deducing shift invariance of
   `R`-line multiplicities along `H₀.submodule` when `H₀` is unique.

## Main declarations

* `LinearAlgebra.LinearSet.WeightRedeiStep.affineSubspaceCoset`
* `LinearAlgebra.LinearSet.WeightRedeiStep.ncard_inter_affineSubspaceCoset_eq_pow_of_not_subset`
* `LinearAlgebra.LinearSet.WeightRedeiStep.planar_two_mul_direction_ge_of_not_dvd`
* `LinearAlgebra.LinearSet.WeightRedeiStep.two_mul_ncard_sdiff_ge_of_slice_secant`
* `LinearAlgebra.LinearSet.WeightRedeiStep.directionContainedHyperplanes`
* `LinearAlgebra.LinearSet.WeightRedeiStep.directionContainedHyperplanes_nonempty`
* `LinearAlgebra.LinearSet.WeightRedeiStep.ncard_affineLine_eq_of_unique_contained_hyperplane`

## References

* Olga Polverino, Paolo Santonastaso, John Sheekey, Ferdinando Zullo, *Divisible linear rank
  metric codes*, arXiv:2211.08180 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped LinearAlgebra.Projectivization

namespace LinearAlgebra.LinearSet.WeightRedeiStep

universe u v

/-! ### 1. Affine Subspace Cosets and Non-Direction Intersection Counts -/

section AffineSubspaceCosets

private theorem rep_mem_submodule {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (P : ℙ F V) : P.rep ∈ P.submodule := by
  suffices h : P.rep ∈ (Projectivization.mk F P.rep P.rep_ne_zero).submodule by
    rwa [P.mk_rep] at h
  rw [Projectivization.submodule_mk]
  exact Submodule.mem_span_singleton_self P.rep

private theorem finite_subspace {F : Type*} [Field F] [Finite F] {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] : Finite (Projectivization.Subspace F V) := by
  have : Finite V := Module.finite_of_finite F
  exact Finite.of_injective (fun L : Projectivization.Subspace F V ↦ (L : Set (ℙ F V)))
    SetLike.coe_injective

private theorem ncard_slice_inter_affineLine_eq
    {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]
    {S : Set V} (v : V) {W : Submodule F V} {P : ℙ F V} (hpW : P.rep ∈ W) (x : W) :
    ({y : W | v + (y : V) ∈ S} ∩ Projectivization.affineLine F x
      (Projectivization.mk F ⟨P.rep, hpW⟩
        (fun h ↦ P.rep_ne_zero (congrArg Subtype.val h)))).ncard =
      (S ∩ Projectivization.affineLine F (v + (x : V)) P).ncard := by
  refine Set.ncard_congr (fun y _ ↦ v + (y : V))
    (fun y ⟨hyT, hyL⟩ ↦ ⟨hyT, ?_⟩)
    (fun y₁ y₂ _ _ h ↦ Subtype.ext (add_left_cancel h))
    (fun w ⟨hwS, hwL⟩ ↦ ?_)
  · rw [Projectivization.mem_affineLine_iff, Projectivization.submodule_mk,
      Submodule.mem_span_singleton] at hyL
    obtain ⟨c, hc⟩ := hyL
    have hcV : (y : V) - (x : V) = c • P.rep := (congrArg Subtype.val hc).symm
    rw [Projectivization.mem_affineLine_iff]
    have heq : (v + (y : V)) - (v + (x : V)) = (y : V) - (x : V) := by abel
    rw [heq, hcV]
    exact P.submodule.smul_mem c (rep_mem_submodule P)
  · rw [Projectivization.mem_affineLine_iff] at hwL
    have hwL' : w - (v + (x : V)) ∈ (Projectivization.mk F P.rep P.rep_ne_zero).submodule := by
      rwa [P.mk_rep]
    rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hwL'
    obtain ⟨c, hc⟩ := hwL'
    let y : W := x + c • ⟨P.rep, hpW⟩
    have hvy : v + (y : V) = w := by
      change v + ((x : V) + c • P.rep) = w
      rw [← add_assoc, hc, add_sub_cancel]
    refine ⟨y, ⟨?_, ?_⟩, hvy⟩
    · change v + (y : V) ∈ S
      rwa [hvy]
    · rw [Projectivization.mem_affineLine_iff, Projectivization.submodule_mk,
        Submodule.mem_span_singleton]
      exact ⟨c, by simp [y]⟩

/-- The affine coset `{w : V | w - v ∈ H.submodule}` passing through `v : V` in the direction of a
projective subspace `H : Projectivization.Subspace F V`. -/
@[expose]
def affineSubspaceCoset (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (v : V) (H : Projectivization.Subspace F V) : Set V :=
  {w : V | w - v ∈ H.submodule}

/-- Definitional unfolding of `affineSubspaceCoset`. -/
theorem affineSubspaceCoset_def (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (v : V) (H : Projectivization.Subspace F V) :
    affineSubspaceCoset F v H = {w : V | w - v ∈ H.submodule} := rfl

/-- Membership characterization for `affineSubspaceCoset`. -/
@[scoped simp]
theorem mem_affineSubspaceCoset_iff {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {v w : V} {H : Projectivization.Subspace F V} :
    w ∈ affineSubspaceCoset F v H ↔ w - v ∈ H.submodule := Iff.rfl

/-- Every affine subspace coset contains its basepoint `v`. -/
theorem self_mem_affineSubspaceCoset (F : Type*) [Field F] {V : Type*} [AddCommGroup V]
    [Module F V] (v : V) (H : Projectivization.Subspace F V) :
    v ∈ affineSubspaceCoset F v H := by
  rw [mem_affineSubspaceCoset_iff, sub_self]
  exact H.submodule.zero_mem

/-- Translating the basepoint inside `affineSubspaceCoset F v H` preserves the coset. -/
theorem affineSubspaceCoset_eq_of_mem {F : Type*} [Field F] {V : Type*} [AddCommGroup V]
    [Module F V] {v v' : V} {H : Projectivization.Subspace F V}
    (hv' : v' ∈ affineSubspaceCoset F v H) :
    affineSubspaceCoset F v' H = affineSubspaceCoset F v H := by
  ext w
  rw [mem_affineSubspaceCoset_iff, mem_affineSubspaceCoset_iff]
  rw [mem_affineSubspaceCoset_iff] at hv'
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hadd := H.submodule.add_mem h hv'
    rwa [sub_add_sub_cancel] at hadd
  · have hsub := H.submodule.sub_mem h hv'
    rwa [sub_sub_sub_cancel_right] at hsub

/-- An affine line `Projectivization.affineLine F v P` is the affine subspace coset of the
singleton projective span `Projectivization.Subspace.span {P}`. -/
theorem affineLine_eq_affineSubspaceCoset_span (F : Type*) [Field F] {V : Type*} [AddCommGroup V]
    [Module F V] (v : V) (P : ℙ F V) :
    Projectivization.affineLine F v P =
      affineSubspaceCoset F v (Projectivization.Subspace.span {P}) := by
  ext w
  rw [Projectivization.mem_affineLine_iff, mem_affineSubspaceCoset_iff,
    Projectivization.Subspace.submodule_span_singleton]

/-- When `2 ≤ Module.finrank F V` and `S.ncard = Nat.card F ^ (Module.finrank F V - 1)` over a
finite field `F`, the projective direction set `Projectivization.affineDirectionSet F S` is
nonempty. -/
theorem affineDirectionSet_nonempty_of_ncard_pow
    {F : Type u} {V : Type v} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hn : 2 ≤ Module.finrank F V) {S : Set V}
    (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1)) :
    (Projectivization.affineDirectionSet F S).Nonempty := by
  have hfinV : Finite V := Module.finite_of_finite F
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hexp : 1 ≤ Module.finrank F V - 1 := by omega
  have hpow : 2 ≤ Nat.card F ^ (Module.finrank F V - 1) := by
    calc 2 ≤ Nat.card F ^ 1 := by
          rw [pow_one]
          omega
      _ ≤ Nat.card F ^ (Module.finrank F V - 1) :=
          Nat.pow_le_pow_right (by omega) hexp
  have hgt1 : 1 < S.ncard := by omega
  obtain ⟨u₁, u₂, hu₁, hu₂, hne⟩ := (Set.one_lt_ncard_iff (Set.toFinite S)).mp hgt1
  have hsub : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
  exact ⟨Projectivization.mk F (u₁ - u₂) hsub,
    Projectivization.mem_affineDirectionSet_iff.mpr ⟨u₁, hu₁, u₂, hu₂, hsub, rfl⟩⟩

/-- If `1 ≤ Module.finrank F V`, `S.ncard = Nat.card F ^ (Module.finrank F V - 1)`, and a
projective subspace `H : Projectivization.Subspace F V` is not contained in
`Projectivization.affineDirectionSet F S`, then every affine coset `affineSubspaceCoset F v H`
intersects `S` in `Nat.card F ^ (Module.finrank F H.submodule - 1)` points. -/
theorem ncard_inter_affineSubspaceCoset_eq_pow_of_not_subset
    {F : Type u} {V : Type v} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hn : 1 ≤ Module.finrank F V) {S : Set V}
    (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1))
    {H : Projectivization.Subspace F V}
    (hH : ¬ ((H : Set (ℙ F V)) ⊆ Projectivization.affineDirectionSet F S)) (v : V) :
    (S ∩ affineSubspaceCoset F v H).ncard =
      Nat.card F ^ (Module.finrank F H.submodule - 1) := by
  classical
  let _ := hn
  have hfinV : Finite V := Module.finite_of_finite F
  obtain ⟨P, hpH, hpD⟩ : ∃ P ∈ (H : Set (ℙ F V)), P ∉ Projectivization.affineDirectionSet F S :=
    Set.not_subset.mp hH
  let W := H.submodule
  have hfinW : Finite W := Module.finite_of_finite F
  have hpW : P.rep ∈ W := by
    have hmk : Projectivization.mk F P.rep P.rep_ne_zero ∈ H := by
      rw [P.mk_rep]
      exact hpH
    exact (Projectivization.Subspace.mem_submodule_iff H P.rep_ne_zero).mpr hmk
  let P' : ℙ F W := Projectivization.mk F ⟨P.rep, hpW⟩
    (fun h ↦ P.rep_ne_zero (congrArg Subtype.val h))
  let T : Set W := {x : W | v + (x : V) ∈ S}
  have hbij_T : (S ∩ affineSubspaceCoset F v H).ncard = T.ncard := by
    refine Set.ncard_congr (fun w hw ↦ ⟨w - v, hw.2⟩)
      (fun w hw ↦ ?_)
      (fun w₁ w₂ _ _ h ↦ sub_left_injective (congrArg Subtype.val h))
      (fun x hx ↦ ⟨v + (x : V), ⟨hx, ?_⟩, Subtype.ext (add_sub_cancel_left v (x : V))⟩)
    · change v + (w - v) ∈ S
      rw [add_sub_cancel]
      exact hw.1
    · rw [mem_affineSubspaceCoset_iff, add_sub_cancel_left]
      exact x.property
  have hline_one : ∀ x : W, (T ∩ Projectivization.affineLine F x P').ncard = 1 := fun x ↦
    (ncard_slice_inter_affineLine_eq v hpW x).trans
      (Projectivization.ncard_inter_affineLine_eq_one_of_notMem hS hpD (v + (x : V)))
  let Q' := W ⧸ P'.submodule
  have hfinQ' : Finite Q' := Module.finite_of_finite F
  let instFW : Fintype W := Fintype.ofFinite W
  let instFQ' : Fintype Q' := Fintype.ofFinite Q'
  let Tfin : Finset W := (Set.toFinite T).toFinset
  let π' : W →ₗ[F] Q' := P'.submodule.mkQ
  have hpart : Tfin.card = ∑ q₀ ∈ (Finset.univ : Finset Q'),
      (Tfin.filter fun y ↦ π' y = q₀).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun y ↦ π' y) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
  have hfib1 : ∀ q₀ ∈ (Finset.univ : Finset Q'),
      (Tfin.filter fun y ↦ π' y = q₀).card = 1 := by
    intro q₀ _
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P'.submodule q₀
    change (Tfin.filter fun y ↦ π' y = π' x).card = 1
    have heq : (Tfin.filter fun y ↦ π' y = π' x).card =
        (T ∩ Projectivization.affineLine F x P').ncard := by
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      congr 1
      ext y
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Tfin, Set.mem_inter_iff,
        Projectivization.mem_affineLine_iff]
      refine and_congr_right fun _ ↦ ?_
      rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    rw [heq, hline_one x]
  have hTcard : T.ncard = Fintype.card Q' := by
    rw [Set.ncard_eq_toFinset_card T (Set.toFinite T), hpart, Finset.sum_congr rfl hfib1,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  have hQ'dim : Module.finrank F Q' = Module.finrank F W - 1 := by
    have hadd : Module.finrank F Q' + Module.finrank F P'.submodule = Module.finrank F W :=
      Submodule.finrank_quotient_add_finrank P'.submodule
    have hP'1 : Module.finrank F P'.submodule = 1 := P'.finrank_submodule
    omega
  rw [hbij_T, hTcard, ← Nat.card_eq_fintype_card,
    Module.natCard_eq_pow_finrank (K := F) (V := Q'), hQ'dim]

end AffineSubspaceCosets

/-! ### 2. Planar Graph Reduction and Planar Slice Lower Bounds -/

section PlanarReduction

/-- **Planar Rédei direction lower bound**: on a `2`-dimensional `F`-vector space `W` over a finite
field `F`, if `T ⊆ W` admits a projective direction `P₁` whose affine lines all meet `T` in `1`
point, while some determined direction `R₀ ∈ Projectivization.affineDirectionSet F T` has an affine
line whose intersection count with `T` is not divisible by `ringChar F`, then
`Nat.card F + 3 ≤ 2 * (Projectivization.affineDirectionSet F T).ncard`. -/
theorem planar_two_mul_direction_ge_of_not_dvd
    {F : Type u} {W : Type v} [Field F] [Finite F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (hW : Module.finrank F W = 2) {T : Set W}
    {P₁ R₀ : ℙ F W} (hP₁ : ∀ w : W, (T ∩ Projectivization.affineLine F w P₁).ncard = 1)
    (hR₀ : R₀ ∈ Projectivization.affineDirectionSet F T)
    {w₀ : W} (hndvd : ¬ ringChar F ∣ (T ∩ Projectivization.affineLine F w₀ R₀).ncard) :
    Nat.card F + 3 ≤ 2 * (Projectivization.affineDirectionSet F T).ncard := by
  classical
  have hfinW : Finite W := Module.finite_of_finite F
  have hfinPW : Finite (ℙ F W) := inferInstance
  have hP₁_notMem : P₁ ∉ Projectivization.affineDirectionSet F T :=
    (Projectivization.ncard_inter_affineLine_le_one_iff_notMem F).mp fun w ↦ (hP₁ w).le
  have hne_RP : R₀ ≠ P₁ := fun heq ↦ hP₁_notMem (heq ▸ hR₀)
  let e₀ : W := R₀.rep
  let e₁ : W := P₁.rep
  have he₀ : e₀ ≠ 0 := R₀.rep_ne_zero
  have he₁ : e₁ ≠ 0 := P₁.rep_ne_zero
  let φ : (F × F) →ₗ[F] W :=
    (LinearMap.fst F F F).smulRight e₀ + (LinearMap.snd F F F).smulRight e₁
  have hφ_apply : ∀ a b : F, φ (a, b) = a • e₀ + b • e₁ := fun _ _ ↦ rfl
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨a, b⟩ hab
    rw [LinearMap.mem_ker, hφ_apply] at hab
    by_cases ha0 : a = 0
    · subst ha0
      rw [zero_smul, zero_add] at hab
      have hb0 : b = 0 := (smul_eq_zero.mp hab).resolve_right he₁
      subst hb0
      rfl
    · exfalso
      have h1 : a • e₀ = (-b) • e₁ := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left hab
      have he₀_eq : (a⁻¹ * (-b)) • e₁ = e₀ := by
        rw [mul_smul, ← h1, inv_smul_smul₀ ha0]
      have hc0 : a⁻¹ * (-b) ≠ 0 := fun h0 ↦ he₀ (by rw [← he₀_eq, h0, zero_smul])
      have hmk_eq : Projectivization.mk F e₀ he₀ = Projectivization.mk F e₁ he₁ :=
        (Projectivization.mk_eq_mk_iff F e₀ e₁ he₀ he₁).mpr
          ⟨Units.mk0 (a⁻¹ * (-b)) hc0, by simpa [Units.smul_def] using he₀_eq⟩
      exact hne_RP (R₀.mk_rep.symm.trans (hmk_eq.trans P₁.mk_rep))
  have hdim_prod : Module.finrank F (F × F) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hinj, hdim_prod, hW]
  let Φ : (F × F) ≃ₗ[F] W := LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩
  have hΦ_apply : ∀ a b : F, Φ (a, b) = a • e₀ + b • e₁ := fun _ _ ↦ rfl
  have hex_y : ∀ x : F, ∃ y : F, Φ (x, y) ∈ T := by
    intro x
    have hpos : 0 < (T ∩ Projectivization.affineLine F (x • e₀) P₁).ncard := by
      rw [hP₁ (x • e₀)]
      exact Nat.one_pos
    obtain ⟨w, hwT, hwL⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
    rw [Projectivization.mem_affineLine_iff] at hwL
    have hwL' : w - x • e₀ ∈ (Projectivization.mk F e₁ he₁).submodule := by
      rwa [P₁.mk_rep]
    rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hwL'
    obtain ⟨y, hy⟩ := hwL'
    refine ⟨y, ?_⟩
    have hwy : Φ (x, y) = w := by
      rw [hΦ_apply, hy, add_sub_cancel]
    rwa [hwy]
  choose g hg using hex_y
  have hg_iff : ∀ x y : F, Φ (x, y) ∈ T ↔ y = g x := by
    intro x y
    refine ⟨fun hxy ↦ ?_, fun hy ↦ hy ▸ hg x⟩
    have hmem1 : Φ (x, y) ∈ T ∩ Projectivization.affineLine F (x • e₀) P₁ := by
      refine ⟨hxy, ?_⟩
      rw [Projectivization.mem_affineLine_iff, hΦ_apply, add_sub_cancel_left]
      exact P₁.submodule.smul_mem y (rep_mem_submodule P₁)
    have hmem2 : Φ (x, g x) ∈ T ∩ Projectivization.affineLine F (x • e₀) P₁ := by
      refine ⟨hg x, ?_⟩
      rw [Projectivization.mem_affineLine_iff, hΦ_apply, add_sub_cancel_left]
      exact P₁.submodule.smul_mem (g x) (rep_mem_submodule P₁)
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (hP₁ (x • e₀))
    have heq1 : Φ (x, y) = z := Set.mem_singleton_iff.mp (hz ▸ hmem1)
    have heq2 : Φ (x, g x) = z := Set.mem_singleton_iff.mp (hz ▸ hmem2)
    exact (Prod.mk.inj (Φ.injective (heq1.trans heq2.symm))).2
  have hzero_dir : (0 : F) ∈ FiniteField.directionSet g := by
    obtain ⟨u₁, hu₁, u₂, hu₂, hne_u, hmk_u⟩ := Projectivization.mem_affineDirectionSet_iff.mp hR₀
    let p₁ := Φ.symm u₁
    let p₂ := Φ.symm u₂
    have hp₁T : p₁.2 = g p₁.1 := (hg_iff p₁.1 p₁.2).mp (by simp [p₁, hu₁])
    have hp₂T : p₂.2 = g p₂.1 := (hg_iff p₂.1 p₂.2).mp (by simp [p₂, hu₂])
    have hmk_e0 : Projectivization.mk F (u₁ - u₂) hne_u = Projectivization.mk F e₀ he₀ :=
      hmk_u.trans R₀.mk_rep.symm
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F (u₁ - u₂) e₀ hne_u he₀).mp hmk_e0
    have hpair : Φ (p₁.1 - p₂.1, p₁.2 - p₂.2) = Φ (c.val, 0) := by
      have hlhs : Φ (p₁.1 - p₂.1, p₁.2 - p₂.2) = u₁ - u₂ := by
        change Φ (p₁ - p₂) = u₁ - u₂
        rw [map_sub, Φ.apply_symm_apply, Φ.apply_symm_apply]
      have hrhs : Φ (c.val, 0) = u₁ - u₂ := by
        rw [hΦ_apply, zero_smul, add_zero]
        simpa [Units.smul_def] using hc
      exact hlhs.trans hrhs.symm
    have hinj_pair := Prod.mk.inj (Φ.injective hpair)
    have hx_ne : p₁.1 ≠ p₂.1 := fun hxeq ↦ c.ne_zero (by rw [← hinj_pair.1, hxeq, sub_self])
    have hgy_eq : g p₁.1 - g p₂.1 = 0 := by
      rw [← hp₁T, ← hp₂T, hinj_pair.2]
    exact FiniteField.mem_directionSet.mpr ⟨p₁.1, p₂.1, hx_ne, by rw [hgy_eq, zero_div]⟩
  let q₀ := Φ.symm w₀
  have hcount_eq : (T ∩ Projectivization.affineLine F w₀ R₀).ncard =
      FiniteField.lineIntersectionCount g 0 q₀.2 := by
    rw [FiniteField.lineIntersectionCount_def]
    refine Set.ncard_congr (fun w _ ↦ (Φ.symm w).1)
      (fun w ⟨hwT, hwL⟩ ↦ ?_)
      (fun w₁ w₂ ⟨hw₁T, _⟩ ⟨hw₂T, _⟩ hxeq ↦ ?_)
      (fun x hx ↦ ⟨Φ (x, g x), ⟨hg x, ?_⟩, by simp⟩)
    · simp only [Set.mem_ofPred_eq, zero_mul, sub_zero]
      have hgy : (Φ.symm w).2 = g (Φ.symm w).1 := (hg_iff _ _).mp (by simp [hwT])
      rw [Projectivization.mem_affineLine_iff] at hwL
      have hwL' : w - w₀ ∈ (Projectivization.mk F e₀ he₀).submodule := by
        rwa [R₀.mk_rep]
      rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hwL'
      obtain ⟨c, hc⟩ := hwL'
      have hsub : Φ.symm w - q₀ = (c, 0) := Φ.injective (by
        rw [map_sub, Φ.apply_symm_apply, Φ.apply_symm_apply, hΦ_apply, zero_smul, add_zero, hc])
      have hy_eq : (Φ.symm w).2 - q₀.2 = 0 := congrArg Prod.snd hsub
      rw [← hgy]
      exact sub_eq_zero.mp hy_eq
    · have hy₁ : (Φ.symm w₁).2 = g (Φ.symm w₁).1 := (hg_iff _ _).mp (by simp [hw₁T])
      have hy₂ : (Φ.symm w₂).2 = g (Φ.symm w₂).1 := (hg_iff _ _).mp (by simp [hw₂T])
      exact Φ.symm.injective (Prod.ext hxeq (by rw [hy₁, hy₂, hxeq]))
    · simp only [Set.mem_ofPred_eq, zero_mul, sub_zero] at hx
      rw [Projectivization.mem_affineLine_iff]
      have hw₀_eq : w₀ = Φ (q₀.1, q₀.2) := (Φ.apply_symm_apply w₀).symm
      have hdiff : Φ (x, g x) - w₀ = (x - q₀.1) • e₀ := by
        rw [hw₀_eq, hΦ_apply, hΦ_apply, hx, sub_smul]
        abel
      rw [hdiff]
      exact R₀.submodule.smul_mem (x - q₀.1) (rep_mem_submodule R₀)
  have hnot_mult : ¬ FiniteField.HasLineMultiplicityDvd (ringChar F) g := fun hmult ↦
    hndvd (hcount_eq ▸ hmult 0 hzero_dir q₀.2)
  obtain ⟨e, he, _⟩ := FiniteField.existsUnique_isMaxDirectionPrimePow g
  have he0 : e = 0 := by
    by_contra hne0
    have hdvd : ringChar F ∣ ringChar F ^ e := dvd_pow_self (ringChar F) hne0
    exact hnot_mult (FiniteField.hasLineMultiplicityDvd_of_dvd hdvd he.1)
  subst he0
  have hbound := FiniteField.case_s_eq_one_bound he
  have h1d_ne : ∀ d : F, Φ (1, d) ≠ 0 := fun d h0 ↦
    one_ne_zero (congrArg Prod.fst (Φ.injective (h0.trans Φ.map_zero.symm)))
  let ψ : F → ℙ F W := fun d ↦ Projectivization.mk F (Φ (1, d)) (h1d_ne d)
  have hψ_inj : Function.Injective ψ := by
    intro d₁ d₂ hψ
    obtain ⟨c, hc⟩ :=
      (Projectivization.mk_eq_mk_iff F (Φ (1, d₁)) (Φ (1, d₂)) (h1d_ne d₁) (h1d_ne d₂)).mp hψ
    have hprod : ((c : F) * 1, (c : F) * d₂) = (1, d₁) := Φ.injective (by
      have hsmul : Φ ((c : F) • (1, d₂)) = Φ (1, d₁) := by
        rw [Φ.map_smul]
        simpa [Units.smul_def] using hc
      exact hsmul)
    have hc1 : (c : F) = 1 := by simpa using congrArg Prod.fst hprod
    have hd : (c : F) * d₂ = d₁ := congrArg Prod.snd hprod
    rw [hc1, one_mul] at hd
    exact hd.symm
  have hψ_sub : ψ '' FiniteField.directionSet g ⊆ Projectivization.affineDirectionSet F T := by
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨x₁, x₂, hx₁₂, rfl⟩ := FiniteField.mem_directionSet.mp hd
    have hsub_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx₁₂
    have hvec_ne : Φ (x₁, g x₁) - Φ (x₂, g x₂) ≠ 0 := fun h0 ↦
      hsub_ne (congrArg Prod.fst (Φ.map_eq_zero_iff.mp ((map_sub Φ _ _).trans h0)))
    refine Projectivization.mem_affineDirectionSet_iff.mpr
      ⟨Φ (x₁, g x₁), hg x₁, Φ (x₂, g x₂), hg x₂, hvec_ne, ?_⟩
    refine (Projectivization.mk_eq_mk_iff F _ _ hvec_ne _).mpr ⟨Units.mk0 (x₁ - x₂) hsub_ne, ?_⟩
    have hcalc : (x₁ - x₂) • Φ (1, (g x₁ - g x₂) / (x₁ - x₂)) = Φ (x₁, g x₁) - Φ (x₂, g x₂) := by
      rw [← Φ.map_smul, ← map_sub]
      congr 1
      ext
      · simp
      · simp [mul_div_cancel₀ _ hsub_ne]
    simpa [Units.smul_def] using hcalc
  have hN_le : (FiniteField.directionSet g).ncard ≤
      (Projectivization.affineDirectionSet F T).ncard := by
    rw [← Set.ncard_image_of_injective _ hψ_inj]
    exact Set.ncard_le_ncard hψ_sub (Set.toFinite _)
  omega

/-- On any projective line `L ∈ Projectivization.linePencil R` contained in `D`, removing `R`
leaves `Nat.card F` points of `D`. -/
theorem ncard_sdiff_singleton_eq_card_of_subset
    {F : Type u} {V : Type v} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {D : Set (ℙ F V)} {R : ℙ F V} {L : Projectivization.Subspace F V}
    (hL : L ∈ Projectivization.linePencil R) (hsub : (L : Set (ℙ F V)) ⊆ D) :
    (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard = Nat.card F := by
  have hfinV : Finite V := Module.finite_of_finite F
  have hfinPV : Finite (ℙ F V) := inferInstance
  obtain ⟨hRL, hLdim⟩ := Projectivization.mem_linePencil_iff.mp hL
  have hinter : (L : Set (ℙ F V)) ∩ D = (L : Set (ℙ F V)) := Set.inter_eq_left.mpr hsub
  rw [hinter, Set.ncard_sdiff (Set.singleton_subset_iff.mpr hRL),
    Set.ncard_singleton, Projectivization.ncard_subspace_eq_qSum, hLdim,
    Projectivization.qSum_succ, Projectivization.qSum_one, pow_one]
  omega

private theorem slice_direction_le_inter_ncard
    {F : Type u} {V : Type v} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {S : Set V} (v₀ : V) (L : Projectivization.Subspace F V) :
    (Projectivization.affineDirectionSet F {x : L.submodule | v₀ + (x : V) ∈ S}).ncard ≤
      ((L : Set (ℙ F V)) ∩ Projectivization.affineDirectionSet F S).ncard := by
  have hfinV : Finite V := Module.finite_of_finite F
  have hfinPV : Finite (ℙ F V) := inferInstance
  have hι_inj : Function.Injective
      (Projectivization.map L.submodule.subtype L.submodule.subtype_injective) :=
    Projectivization.map_injective L.submodule.subtype L.submodule.subtype_injective
  have himg_sub : (Projectivization.map L.submodule.subtype L.submodule.subtype_injective) ''
      Projectivization.affineDirectionSet F {x : L.submodule | v₀ + (x : V) ∈ S} ⊆
      (L : Set (ℙ F V)) ∩ Projectivization.affineDirectionSet F S := by
    rintro _ ⟨Q, hQ, rfl⟩
    obtain ⟨x₁, hx₁, x₂, hx₂, hne, rfl⟩ := Projectivization.mem_affineDirectionSet_iff.mp hQ
    have hneV : (v₀ + (x₁ : V)) - (v₀ + (x₂ : V)) ≠ 0 := by
      have heq : (v₀ + (x₁ : V)) - (v₀ + (x₂ : V)) = ((x₁ - x₂ : L.submodule) : V) := by
        change (v₀ + (x₁ : V)) - (v₀ + (x₂ : V)) = (x₁ : V) - (x₂ : V)
        abel
      rw [heq]
      exact fun h0 ↦ hne (Subtype.ext h0)
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, Projectivization.map_mk, ← Projectivization.Subspace.mem_submodule_iff L]
      exact (x₁ - x₂).property
    · refine Projectivization.mem_affineDirectionSet_iff.mpr
        ⟨v₀ + (x₁ : V), hx₁, v₀ + (x₂ : V), hx₂, hneV, ?_⟩
      rw [Projectivization.map_mk]
      refine (Projectivization.mk_eq_mk_iff F _ _ hneV _).mpr ⟨1, ?_⟩
      simp only [one_smul, Submodule.coe_subtype, AddSubgroupClass.coe_sub]
      abel
  rw [← Set.ncard_image_of_injective _ hι_inj]
  exact Set.ncard_le_ncard himg_sub (Set.toFinite _)

/-- If a projective line `L ∈ Projectivization.linePencil R` is not contained in `D`, while a
coset slice `{x : L.submodule | v₀ + (x : V) ∈ S}` has both a non-`ringChar F`-divisible `R`-line
at `v₀` and an `R`-secant pair, then
`Nat.card F + 1 ≤ 2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard`. -/
theorem two_mul_ncard_sdiff_ge_of_slice_secant
    {F : Type u} {V : Type v} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hn : 1 ≤ Module.finrank F V) {S : Set V}
    (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1))
    {R : ℙ F V} (hR : R ∈ Projectivization.affineDirectionSet F S)
    {L : Projectivization.Subspace F V} (hL : L ∈ Projectivization.linePencil R)
    (hnot_sub : ¬ ((L : Set (ℙ F V)) ⊆ Projectivization.affineDirectionSet F S))
    {v₀ : V} (hndvd : ¬ ringChar F ∣ (S ∩ Projectivization.affineLine F v₀ R).ncard)
    (hsec : ∃ x₁ : L.submodule, ∃ x₂ : L.submodule,
      v₀ + (x₁ : V) ∈ S ∧ v₀ + (x₂ : V) ∈ S ∧ x₁ ≠ x₂ ∧
        (x₁ : V) - (x₂ : V) ∈ R.submodule) :
    Nat.card F + 1 ≤
      2 * (((L : Set (ℙ F V)) ∩ Projectivization.affineDirectionSet F S) \ {R}).ncard := by
  let _ := hn
  have hfinV : Finite V := Module.finite_of_finite F
  have hfinPV : Finite (ℙ F V) := inferInstance
  obtain ⟨hRL, hLdim⟩ := Projectivization.mem_linePencil_iff.mp hL
  obtain ⟨P₁, hP₁L, hP₁D⟩ := Set.not_subset.mp hnot_sub
  let W := L.submodule
  have hp₁W : P₁.rep ∈ W := by
    have hmk : Projectivization.mk F P₁.rep P₁.rep_ne_zero ∈ L := by
      rw [P₁.mk_rep]
      exact hP₁L
    exact (Projectivization.Subspace.mem_submodule_iff L P₁.rep_ne_zero).mpr hmk
  have hrW : R.rep ∈ W := by
    have hmk : Projectivization.mk F R.rep R.rep_ne_zero ∈ L := by
      rw [R.mk_rep]
      exact hRL
    exact (Projectivization.Subspace.mem_submodule_iff L R.rep_ne_zero).mpr hmk
  let P₁' : ℙ F W := Projectivization.mk F ⟨P₁.rep, hp₁W⟩
    (fun h ↦ P₁.rep_ne_zero (congrArg Subtype.val h))
  let R' : ℙ F W := Projectivization.mk F ⟨R.rep, hrW⟩
    (fun h ↦ R.rep_ne_zero (congrArg Subtype.val h))
  let T : Set W := {x : W | v₀ + (x : V) ∈ S}
  have hP₁'_one : ∀ x : W, (T ∩ Projectivization.affineLine F x P₁').ncard = 1 := fun x ↦
    (ncard_slice_inter_affineLine_eq v₀ hp₁W x).trans
      (Projectivization.ncard_inter_affineLine_eq_one_of_notMem hS hP₁D (v₀ + (x : V)))
  have hR'_mem : R' ∈ Projectivization.affineDirectionSet F T := by
    obtain ⟨x₁, x₂, hx₁S, hx₂S, hne_x, hmemR⟩ := hsec
    have hsub_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne_x
    have hmemR' : (x₁ : V) - (x₂ : V) ∈ (Projectivization.mk F R.rep R.rep_ne_zero).submodule := by
      rwa [R.mk_rep]
    rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hmemR'
    obtain ⟨c, hc⟩ := hmemR'
    have hc0 : c ≠ 0 := fun h0 ↦ hsub_ne (Subtype.ext (by
      change (x₁ : V) - (x₂ : V) = 0
      rw [← hc, h0, zero_smul]))
    refine Projectivization.mem_affineDirectionSet_iff.mpr ⟨x₁, hx₁S, x₂, hx₂S, hsub_ne, ?_⟩
    refine (Projectivization.mk_eq_mk_iff F (x₁ - x₂) ⟨R.rep, hrW⟩ hsub_ne _).mpr
      ⟨Units.mk0 c hc0, Subtype.ext ?_⟩
    simpa [Units.smul_def] using hc
  have hcount_eq : (T ∩ Projectivization.affineLine F 0 R').ncard =
      (S ∩ Projectivization.affineLine F v₀ R).ncard := by
    have h0 := ncard_slice_inter_affineLine_eq (S := S) v₀ hrW 0
    simpa using h0
  have hplanar := planar_two_mul_direction_ge_of_not_dvd hLdim hP₁'_one hR'_mem
    (hcount_eq.symm ▸ hndvd)
  have hle := slice_direction_le_inter_ncard (S := S) v₀ L
  change (Projectivization.affineDirectionSet F T).ncard ≤
    ((L : Set (ℙ F V)) ∩ Projectivization.affineDirectionSet F S).ncard at hle
  have hR_in : R ∈ (L : Set (ℙ F V)) ∩ Projectivization.affineDirectionSet F S := ⟨hRL, hR⟩
  have hsdiff : (((L : Set (ℙ F V)) ∩ Projectivization.affineDirectionSet F S) \ {R}).ncard =
      ((L : Set (ℙ F V)) ∩ Projectivization.affineDirectionSet F S).ncard - 1 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hR_in), Set.ncard_singleton]
  have hpos : 1 ≤ ((L : Set (ℙ F V)) ∩ Projectivization.affineDirectionSet F S).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨R, hR_in⟩
  rw [hsdiff]
  omega

/-- If a projective line `L ∈ Projectivization.linePencil R` is not contained in `D` and every
`R`-line inside `affineSubspaceCoset F v₀ L` meets `S` in `1` point, then `L` still contains at
least one point of `D \ {R}`. -/
theorem one_le_ncard_sdiff_of_slice_one
    {F : Type u} {V : Type v} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hn : 1 ≤ Module.finrank F V) {S : Set V}
    (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1))
    {R : ℙ F V} {L : Projectivization.Subspace F V} (hL : L ∈ Projectivization.linePencil R)
    (hnot_sub : ¬ ((L : Set (ℙ F V)) ⊆ Projectivization.affineDirectionSet F S))
    {v₀ : V} (hone : ∀ x : L.submodule,
      (S ∩ Projectivization.affineLine F (v₀ + (x : V)) R).ncard = 1) :
    1 ≤ (((L : Set (ℙ F V)) ∩ Projectivization.affineDirectionSet F S) \ {R}).ncard := by
  have hfinV : Finite V := Module.finite_of_finite F
  have hfinPV : Finite (ℙ F V) := inferInstance
  obtain ⟨_, hLdim⟩ := Projectivization.mem_linePencil_iff.mp hL
  have hcoset := ncard_inter_affineSubspaceCoset_eq_pow_of_not_subset hn hS hnot_sub v₀
  rw [hLdim] at hcoset
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hgt1 : 1 < (S ∩ affineSubspaceCoset F v₀ L).ncard := by
    rw [hcoset]
    simpa using hq
  obtain ⟨w₁, w₂, ⟨hw₁S, hw₁L⟩, ⟨hw₂S, hw₂L⟩, hne⟩ :=
    (Set.one_lt_ncard_iff (Set.toFinite _)).mp hgt1
  have hsub_ne : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr hne
  let Q : ℙ F V := Projectivization.mk F (w₁ - w₂) hsub_ne
  have hQL : Q ∈ (L : Set (ℙ F V)) := by
    rw [SetLike.mem_coe, ← Projectivization.Subspace.mem_submodule_iff L]
    have h1 := L.submodule.sub_mem hw₁L hw₂L
    rwa [sub_sub_sub_cancel_right] at h1
  have hQD : Q ∈ Projectivization.affineDirectionSet F S :=
    Projectivization.mem_affineDirectionSet_iff.mpr ⟨w₁, hw₁S, w₂, hw₂S, hsub_ne, rfl⟩
  have hQR : Q ≠ R := by
    intro heq
    have hw₁₂R : w₁ - w₂ ∈ R.submodule := by
      have hmem : w₁ - w₂ ∈ Q.submodule := by
        rw [Projectivization.submodule_mk]
        exact Submodule.mem_span_singleton_self (w₁ - w₂)
      rwa [heq] at hmem
    let x₂ : L.submodule := ⟨w₂ - v₀, hw₂L⟩
    have hx₂_eq : v₀ + (x₂ : V) = w₂ := add_sub_cancel v₀ w₂
    have hcard1 := hone x₂
    rw [hx₂_eq] at hcard1
    have hpair : ({w₁, w₂} : Set V) ⊆ S ∩ Projectivization.affineLine F w₂ R := by
      rw [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨⟨hw₁S, hw₁₂R⟩, ⟨hw₂S, Projectivization.self_mem_affineLine F w₂ R⟩⟩
    have h2 : ({w₁, w₂} : Set V).ncard = 2 := Set.ncard_pair hne
    have hle := Set.ncard_le_ncard hpair (Set.toFinite _)
    omega
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨Q, ⟨hQL, hQD⟩, hQR⟩

end PlanarReduction

/-! ### 3. Hyperplane Pencil Through a Direction and Contained Hyperplanes -/

section HyperplanePencil

/-- The family of projective hyperplanes (`Module.finrank F H.submodule = Module.finrank F V - 1`)
passing through `R : ℙ F V` whose underlying point set lies entirely inside
`Projectivization.affineDirectionSet F S`. -/
@[expose]
def directionContainedHyperplanes (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (S : Set V) (R : ℙ F V) : Set (Projectivization.Subspace F V) :=
  {H : Projectivization.Subspace F V |
    R ∈ H ∧ Module.finrank F H.submodule = Module.finrank F V - 1 ∧
      (H : Set (ℙ F V)) ⊆ Projectivization.affineDirectionSet F S}

/-- Definitional unfolding of `directionContainedHyperplanes`. -/
theorem directionContainedHyperplanes_def (F : Type*) [Field F] {V : Type*} [AddCommGroup V]
    [Module F V] (S : Set V) (R : ℙ F V) :
    directionContainedHyperplanes F S R =
      {H : Projectivization.Subspace F V |
        R ∈ H ∧ Module.finrank F H.submodule = Module.finrank F V - 1 ∧
          (H : Set (ℙ F V)) ⊆ Projectivization.affineDirectionSet F S} := rfl

/-- Membership characterization for `directionContainedHyperplanes`. -/
theorem mem_directionContainedHyperplanes_iff
    {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {S : Set V} {R : ℙ F V} {H : Projectivization.Subspace F V} :
    H ∈ directionContainedHyperplanes F S R ↔
      R ∈ H ∧ Module.finrank F H.submodule = Module.finrank F V - 1 ∧
        (H : Set (ℙ F V)) ⊆ Projectivization.affineDirectionSet F S := Iff.rfl

private theorem card_hyperplanes_containing_point
    {F : Type u} {V : Type v} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hn : 3 ≤ Module.finrank F V) (R : ℙ F V)
    {Hfin : Finset (Projectivization.Subspace F V)}
    (hHfin : (Hfin : Set (Projectivization.Subspace F V)) =
      {H : Projectivization.Subspace F V |
        Projectivization.Subspace.span {R} ≤ H ∧
          Module.finrank F H.submodule = Module.finrank F V - 1}) :
    Hfin.card = Projectivization.qSum (Nat.card F) (Module.finrank F V - 1) := by
  have hcard := Projectivization.ncard_hyperplanes_containing
    (Projectivization.Subspace.span {R}) (by omega)
  rw [Projectivization.Subspace.submodule_span_singleton, R.finrank_submodule] at hcard
  rw [← Set.ncard_coe_finset, hHfin, hcard]

private theorem sum_ncard_inter_hyperplanes_containing
    {F : Type u} {V : Type v} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hn : 3 ≤ Module.finrank F V) {S : Set V}
    (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1)) (R : ℙ F V) (v₀ : V) :
    ∀ Hfin : Finset (Projectivization.Subspace F V),
      (Hfin : Set (Projectivization.Subspace F V)) =
        {H : Projectivization.Subspace F V |
          Projectivization.Subspace.span {R} ≤ H ∧
            Module.finrank F H.submodule = Module.finrank F V - 1} →
      ∑ H ∈ Hfin, (S ∩ affineSubspaceCoset F v₀ H).ncard =
        Nat.card F ^ (Module.finrank F V - 2) *
            (S ∩ Projectivization.affineLine F v₀ R).ncard +
          Projectivization.qSum (Nat.card F) (Module.finrank F V - 2) *
            Nat.card F ^ (Module.finrank F V - 1) := by
  classical
  have hfinV : Finite V := Module.finite_of_finite F
  intro Hfin hHfin
  let Sfin : Finset V := (Set.toFinite S).toFinset
  have hSfin_card : Sfin.card = Nat.card F ^ (Module.finrank F V - 1) := by
    rw [← Set.ncard_eq_toFinset_card S (Set.toFinite S), hS]
  have hHfin_card := card_hyperplanes_containing_point hn R hHfin
  have hterm : ∀ H ∈ Hfin, (S ∩ affineSubspaceCoset F v₀ H).ncard =
      (Sfin.filter fun s ↦ s ∈ affineSubspaceCoset F v₀ H).card := by
    intro H _
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1
    ext s
    simp [Sfin]
  rw [Finset.sum_congr rfl hterm]
  have hswap : ∑ H ∈ Hfin, (Sfin.filter fun s ↦ s ∈ affineSubspaceCoset F v₀ H).card =
      ∑ s ∈ Sfin, (Hfin.filter fun H ↦ s ∈ affineSubspaceCoset F v₀ H).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  let S_on : Finset V := Sfin.filter fun s ↦ s ∈ Projectivization.affineLine F v₀ R
  let S_off : Finset V := Sfin.filter fun s ↦ s ∉ Projectivization.affineLine F v₀ R
  have hsplit : ∑ s ∈ Sfin, (Hfin.filter fun H ↦ s ∈ affineSubspaceCoset F v₀ H).card =
      ∑ s ∈ S_on, (Hfin.filter fun H ↦ s ∈ affineSubspaceCoset F v₀ H).card +
        ∑ s ∈ S_off, (Hfin.filter fun H ↦ s ∈ affineSubspaceCoset F v₀ H).card :=
    (Finset.sum_filter_add_sum_filter_not Sfin
      (fun s ↦ s ∈ Projectivization.affineLine F v₀ R) _).symm
  rw [hsplit]
  have hon_val : ∀ s ∈ S_on,
      (Hfin.filter fun H ↦ s ∈ affineSubspaceCoset F v₀ H).card =
        Projectivization.qSum (Nat.card F) (Module.finrank F V - 1) := by
    intro s hs
    have hsL : s - v₀ ∈ R.submodule := (Finset.mem_filter.mp hs).2
    have hfilt : Hfin.filter (fun H ↦ s ∈ affineSubspaceCoset F v₀ H) = Hfin := by
      refine Finset.filter_true_of_mem fun H hH ↦ ?_
      have hHmem : Projectivization.Subspace.span {R} ≤ H := by
        have h1 : H ∈ (Hfin : Set _) := hH
        rw [hHfin] at h1
        exact h1.1
      have hsub_le : R.submodule ≤ H.submodule := by
        rw [← Projectivization.Subspace.submodule_span_singleton]
        exact Projectivization.Subspace.submodule.monotone hHmem
      exact hsub_le hsL
    rw [hfilt, hHfin_card]
  have hoff_val : ∀ s ∈ S_off,
      (Hfin.filter fun H ↦ s ∈ affineSubspaceCoset F v₀ H).card =
        Projectivization.qSum (Nat.card F) (Module.finrank F V - 2) := by
    intro s hs
    have hsnot : s - v₀ ∉ R.submodule := (Finset.mem_filter.mp hs).2
    have hsne : s - v₀ ≠ 0 := fun h0 ↦ hsnot (h0 ▸ R.submodule.zero_mem)
    let Qs : ℙ F V := Projectivization.mk F (s - v₀) hsne
    have hQsR : Qs ≠ R := fun heq ↦ hsnot (by
      rw [← heq, Projectivization.submodule_mk]
      exact Submodule.mem_span_singleton_self (s - v₀))
    have hjoin_dim : Module.finrank F (Projectivization.joinLine R Qs).submodule = 2 :=
      Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hQsR.symm
    have hcount := Projectivization.ncard_hyperplanes_containing
      (Projectivization.joinLine R Qs) (by omega)
    rw [hjoin_dim] at hcount
    rw [← Set.ncard_coe_finset]
    have hset_eq : ((Hfin.filter fun H ↦ s ∈ affineSubspaceCoset F v₀ H : Finset _) :
        Set (Projectivization.Subspace F V)) =
        {H : Projectivization.Subspace F V |
          Projectivization.joinLine R Qs ≤ H ∧
            Module.finrank F H.submodule = Module.finrank F V - 1} := by
      ext H
      rw [Finset.mem_coe, Finset.mem_filter, ← Finset.mem_coe, hHfin]
      simp only [Set.mem_ofPred_eq, mem_affineSubspaceCoset_iff, Projectivization.joinLine_le_iff,
        Projectivization.Subspace.span_le_subspace_iff, Set.singleton_subset_iff]
      have hQs_iff : Qs ∈ H ↔ s - v₀ ∈ H.submodule :=
        (Projectivization.Subspace.mem_submodule_iff H hsne).symm
      rw [hQs_iff]
      exact ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
    rw [hset_eq, hcount]
  have hSon_card : S_on.card = (S ∩ Projectivization.affineLine F v₀ R).ncard := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1
    ext s
    simp [S_on, Sfin]
  have hSoff_card : S_off.card =
      Nat.card F ^ (Module.finrank F V - 1) -
        (S ∩ Projectivization.affineLine F v₀ R).ncard := by
    have htot := Finset.card_filter_add_card_filter_not
      (p := fun s ↦ s ∈ Projectivization.affineLine F v₀ R) (s := Sfin)
    change S_on.card + S_off.card = Sfin.card at htot
    rw [hSon_card, hSfin_card] at htot
    omega
  have hSon_le : (S ∩ Projectivization.affineLine F v₀ R).ncard ≤
      Nat.card F ^ (Module.finrank F V - 1) := by
    rw [← hS]
    exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite S)
  rw [Finset.sum_congr rfl hon_val, Finset.sum_congr rfl hoff_val, Finset.sum_const,
    Finset.sum_const, smul_eq_mul, smul_eq_mul, hSon_card, hSoff_card]
  have hqSum_step : Projectivization.qSum (Nat.card F) (Module.finrank F V - 1) =
      Projectivization.qSum (Nat.card F) (Module.finrank F V - 2) +
        Nat.card F ^ (Module.finrank F V - 2) := by
    rw [show Module.finrank F V - 1 = (Module.finrank F V - 2) + 1 by omega,
      Projectivization.qSum_succ]
  rw [hqSum_step]
  set A := (S ∩ Projectivization.affineLine F v₀ R).ncard
  set B := Nat.card F ^ (Module.finrank F V - 1)
  set Q2 := Projectivization.qSum (Nat.card F) (Module.finrank F V - 2)
  set P2 := Nat.card F ^ (Module.finrank F V - 2)
  have hAB : A + (B - A) = B := Nat.add_sub_of_le hSon_le
  calc A * (Q2 + P2) + (B - A) * Q2
      = P2 * A + (A + (B - A)) * Q2 := by ring
    _ = P2 * A + Q2 * B := by
        rw [hAB]
        ring

/-- For `3 ≤ Module.finrank F V`, `S.ncard = Nat.card F ^ (Module.finrank F V - 1)`, and any
determined direction `R ∈ Projectivization.affineDirectionSet F S`, there exists at least one
projective hyperplane containing `R` whose point set is contained in
`Projectivization.affineDirectionSet F S`. -/
theorem directionContainedHyperplanes_nonempty
    {F : Type u} {V : Type v} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hn : 3 ≤ Module.finrank F V) {S : Set V}
    (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1))
    {R : ℙ F V} (hR : R ∈ Projectivization.affineDirectionSet F S) :
    (directionContainedHyperplanes F S R).Nonempty := by
  classical
  have hfinV : Finite V := Module.finite_of_finite F
  have hfinSub : Finite (Projectivization.Subspace F V) := finite_subspace
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨u₁, hu₁, u₂, hu₂, hne, hmk⟩ := Projectivization.mem_affineDirectionSet_iff.mp hR
  have hsec2 : 2 ≤ (S ∩ Projectivization.affineLine F u₂ R).ncard := by
    have hpair : ({u₁, u₂} : Set V) ⊆ S ∩ Projectivization.affineLine F u₂ R := by
      rw [Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨⟨hu₁, ?_⟩, ⟨hu₂, Projectivization.self_mem_affineLine F u₂ R⟩⟩
      rw [Projectivization.mem_affineLine_iff, ← hmk, Projectivization.submodule_mk]
      exact Submodule.mem_span_singleton_self (u₁ - u₂)
    have h2 : ({u₁, u₂} : Set V).ncard = 2 := Set.ncard_pair (sub_ne_zero.mp hne)
    rw [← h2]
    exact Set.ncard_le_ncard hpair (Set.toFinite _)
  let Hset : Set (Projectivization.Subspace F V) :=
    {H : Projectivization.Subspace F V |
      Projectivization.Subspace.span {R} ≤ H ∧
        Module.finrank F H.submodule = Module.finrank F V - 1}
  let Hfin : Finset (Projectivization.Subspace F V) := (Set.toFinite Hset).toFinset
  have hsum := sum_ncard_inter_hyperplanes_containing hn hS R u₂ Hfin (Set.Finite.coe_toFinset _)
  have hall_eq : ∀ H ∈ Hfin,
      (S ∩ affineSubspaceCoset F u₂ H).ncard = Nat.card F ^ (Module.finrank F V - 2) := by
    intro H hH
    have hHmem : H ∈ Hset := (Set.Finite.mem_toFinset _).mp hH
    have hRH : R ∈ H :=
      (Projectivization.Subspace.span_le_subspace_iff.mp hHmem.1) (Set.mem_singleton R)
    have hnot_sub : ¬ ((H : Set (ℙ F V)) ⊆ Projectivization.affineDirectionSet F S) :=
      fun hsub ↦ by
        have hin : H ∈ directionContainedHyperplanes F S R := ⟨hRH, hHmem.2, hsub⟩
        rw [hemp] at hin
        exact hin
    have hpow := ncard_inter_affineSubspaceCoset_eq_pow_of_not_subset (by omega) hS hnot_sub u₂
    rw [hpow, hHmem.2, Nat.sub_sub]
  have hHfin_card := card_hyperplanes_containing_point hn R
    (Set.Finite.coe_toFinset (Set.toFinite Hset))
  rw [Finset.sum_congr rfl hall_eq, Finset.sum_const, smul_eq_mul, hHfin_card] at hsum
  have hqSum_horner : Projectivization.qSum (Nat.card F) (Module.finrank F V - 1) =
      Nat.card F * Projectivization.qSum (Nat.card F) (Module.finrank F V - 2) + 1 := by
    rw [show Module.finrank F V - 1 = (Module.finrank F V - 2) + 1 by omega,
      Projectivization.qSum_succ_eq_mul_add_one]
  have hpow_step : Nat.card F ^ (Module.finrank F V - 1) =
      Nat.card F * Nat.card F ^ (Module.finrank F V - 2) := by
    rw [show Module.finrank F V - 1 = (Module.finrank F V - 2) + 1 by omega, pow_succ']
  rw [hqSum_horner, hpow_step] at hsum
  have hq_pos : 0 < Nat.card F ^ (Module.finrank F V - 2) := pow_pos Nat.card_pos _
  have heq1 : Nat.card F ^ (Module.finrank F V - 2) * 1 =
      Nat.card F ^ (Module.finrank F V - 2) *
        (S ∩ Projectivization.affineLine F u₂ R).ncard := by
    linarith
  have hone := Nat.eq_of_mul_eq_mul_left hq_pos heq1
  omega

/-- When `directionContainedHyperplanes F S R` is a singleton `{H₀}`, the line intersection
multiplicity `(S ∩ Projectivization.affineLine F v R).ncard` is invariant under shifts `v₁ - v₀`
lying in `H₀.submodule`. -/
theorem ncard_affineLine_eq_of_unique_contained_hyperplane
    {F : Type u} {V : Type v} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hn : 3 ≤ Module.finrank F V) {S : Set V}
    (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1))
    {R : ℙ F V} {H₀ : Projectivization.Subspace F V}
    (huniq : directionContainedHyperplanes F S R = {H₀})
    {v₀ v₁ : V} (hv : v₁ - v₀ ∈ H₀.submodule) :
    (S ∩ Projectivization.affineLine F v₁ R).ncard =
      (S ∩ Projectivization.affineLine F v₀ R).ncard := by
  classical
  have hfinSub : Finite (Projectivization.Subspace F V) := finite_subspace
  have hH₀_mem : H₀ ∈ directionContainedHyperplanes F S R := by
    rw [huniq]
    exact Set.mem_singleton H₀
  let Hset : Set (Projectivization.Subspace F V) :=
    {H : Projectivization.Subspace F V |
      Projectivization.Subspace.span {R} ≤ H ∧
        Module.finrank F H.submodule = Module.finrank F V - 1}
  let Hfin : Finset (Projectivization.Subspace F V) := (Set.toFinite Hset).toFinset
  have hH₀_in_Hfin : H₀ ∈ Hfin := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨Projectivization.Subspace.span_le_subspace_iff.mpr
      (Set.singleton_subset_iff.mpr hH₀_mem.1), hH₀_mem.2.1⟩
  have hHfin_card := card_hyperplanes_containing_point hn R
    (Set.Finite.coe_toFinset (Set.toFinite Hset))
  have hcoset_formula : ∀ w : V,
      (S ∩ affineSubspaceCoset F w H₀).ncard =
        Nat.card F ^ (Module.finrank F V - 2) *
          (S ∩ Projectivization.affineLine F w R).ncard := by
    intro w
    have hsum := sum_ncard_inter_hyperplanes_containing hn hS R w Hfin (Set.Finite.coe_toFinset _)
    rw [← Finset.add_sum_erase Hfin _ hH₀_in_Hfin] at hsum
    have herase_eq : ∀ H ∈ Hfin.erase H₀,
        (S ∩ affineSubspaceCoset F w H).ncard = Nat.card F ^ (Module.finrank F V - 2) := by
      intro H hH
      obtain ⟨hneH, hHin⟩ := Finset.mem_erase.mp hH
      have hHmem : H ∈ Hset := (Set.Finite.mem_toFinset _).mp hHin
      have hRH : R ∈ H :=
        (Projectivization.Subspace.span_le_subspace_iff.mp hHmem.1) (Set.mem_singleton R)
      have hnot_sub : ¬ ((H : Set (ℙ F V)) ⊆ Projectivization.affineDirectionSet F S) :=
        fun hsub ↦ by
          have hin : H ∈ directionContainedHyperplanes F S R := ⟨hRH, hHmem.2, hsub⟩
          rw [huniq, Set.mem_singleton_iff] at hin
          exact hneH hin
      have hpow := ncard_inter_affineSubspaceCoset_eq_pow_of_not_subset (by omega) hS hnot_sub w
      rw [hpow, hHmem.2, Nat.sub_sub]
    rw [Finset.sum_congr rfl herase_eq, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem hH₀_in_Hfin, hHfin_card] at hsum
    have hqSum_horner : Projectivization.qSum (Nat.card F) (Module.finrank F V - 1) - 1 =
        Nat.card F * Projectivization.qSum (Nat.card F) (Module.finrank F V - 2) := by
      rw [show Module.finrank F V - 1 = (Module.finrank F V - 2) + 1 by omega,
        Projectivization.qSum_succ_eq_mul_add_one]
      omega
    have hpow_step : Nat.card F ^ (Module.finrank F V - 1) =
        Nat.card F * Nat.card F ^ (Module.finrank F V - 2) := by
      rw [show Module.finrank F V - 1 = (Module.finrank F V - 2) + 1 by omega, pow_succ']
    rw [hqSum_horner, hpow_step] at hsum
    linarith
  have hcoset_eq : affineSubspaceCoset F v₁ H₀ = affineSubspaceCoset F v₀ H₀ :=
    affineSubspaceCoset_eq_of_mem hv
  have hmul_eq : Nat.card F ^ (Module.finrank F V - 2) *
      (S ∩ Projectivization.affineLine F v₁ R).ncard =
      Nat.card F ^ (Module.finrank F V - 2) *
        (S ∩ Projectivization.affineLine F v₀ R).ncard := by
    rw [← hcoset_formula v₁, ← hcoset_formula v₀, hcoset_eq]
  exact Nat.eq_of_mul_eq_mul_left (pow_pos Nat.card_pos _) hmul_eq

end HyperplanePencil

/-! ### 4. Closed Ground Producers and Step Sharpness Witnesses -/

section GroundWitnessesAndSharpness

/-- Closed ground producer for `affineSubspaceCoset` on `Fin 3 → ZMod 3`. -/
private theorem ground_witness_affineSubspaceCoset_fin_three :
    affineSubspaceCoset (ZMod 3) (0 : Fin 3 → ZMod 3)
      (⊤ : Projectivization.Subspace (ZMod 3) (Fin 3 → ZMod 3)) = Set.univ := by
  ext v
  rw [mem_affineSubspaceCoset_iff, Projectivization.Subspace.submodule.map_top]
  simp

/-- Closed ground producer for `directionContainedHyperplanes` on `Fin 3 → ZMod 3`. -/
private theorem ground_witness_directionContainedHyperplanes_fin_three :
    (directionContainedHyperplanes (ZMod 3) {v : Fin 3 → ZMod 3 | v 2 = 0}
      (Projectivization.mk (ZMod 3) ![1, 0, 0]
        (Function.ne_iff.mpr ⟨0, one_ne_zero⟩))).Nonempty := by
  have hcard : ({v : Fin 3 → ZMod 3 | v 2 = 0} : Set (Fin 3 → ZMod 3)).ncard =
      Nat.card (ZMod 3) ^ (Module.finrank (ZMod 3) (Fin 3 → ZMod 3) - 1) := by
    rw [Nat.card_zmod, Module.finrank_fin_fun]
    let f : ZMod 3 × ZMod 3 → Fin 3 → ZMod 3 := fun ab ↦ ![ab.1, ab.2, 0]
    have hf_inj : Function.Injective f := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      Prod.ext (congrFun h 0) (congrFun h 1)
    have hset : ({v : Fin 3 → ZMod 3 | v 2 = 0} : Set (Fin 3 → ZMod 3)) = Set.range f := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_range, f]
      refine ⟨fun hv ↦ ⟨(v 0, v 1), ?_⟩, fun ⟨⟨_, _⟩, hab⟩ ↦ by
        rw [← hab]
        rfl⟩
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact hv.symm
    rw [hset, Set.ncard_range_of_injective hf_inj, Nat.card_prod, Nat.card_zmod]
    norm_num
  have hne : (![1, 0, 0] : Fin 3 → ZMod 3) - 0 ≠ 0 := by
    rw [sub_zero]
    exact Function.ne_iff.mpr ⟨0, one_ne_zero⟩
  have hmem : Projectivization.mk (ZMod 3) ![1, 0, 0] (Function.ne_iff.mpr ⟨0, one_ne_zero⟩) ∈
      Projectivization.affineDirectionSet (ZMod 3) {v : Fin 3 → ZMod 3 | v 2 = 0} := by
    refine Projectivization.mem_affineDirectionSet_iff.mpr ⟨![1, 0, 0], rfl, 0, rfl, hne, ?_⟩
    refine (Projectivization.mk_eq_mk_iff (ZMod 3) _ _ hne _).mpr ⟨1, ?_⟩
    simp
  have hn : 3 ≤ Module.finrank (ZMod 3) (Fin 3 → ZMod 3) := by
    rw [Module.finrank_fin_fun]
  exact directionContainedHyperplanes_nonempty hn hcard hmem

/-- **Step Sharpness 1 (necessity of `P ∉ affineDirectionSet F S` in
`Projectivization.ncard_inter_affineLine_eq_one_of_notMem`)**: on `Fin 2 → ZMod 3`, the
horizontal line `S = {v | v 1 = 0}` has cardinality `3 ^ (2 - 1) = 3`, while the determined
direction `P = [1 : 0]` meets `S` in `3 ≠ 1` points along
`Projectivization.affineLine (ZMod 3) 0 P`. -/
theorem sharpness_notMem_direction_hyp_fin_two :
    ({v : Fin 2 → ZMod 3 | v 1 = 0} : Set (Fin 2 → ZMod 3)).ncard =
        Nat.card (ZMod 3) ^ (Module.finrank (ZMod 3) (Fin 2 → ZMod 3) - 1) ∧
      Projectivization.mk (ZMod 3) ![1, 0] (Function.ne_iff.mpr ⟨0, one_ne_zero⟩) ∈
        Projectivization.affineDirectionSet (ZMod 3) {v : Fin 2 → ZMod 3 | v 1 = 0} ∧
      ({v : Fin 2 → ZMod 3 | v 1 = 0} ∩
          Projectivization.affineLine (ZMod 3) (0 : Fin 2 → ZMod 3)
            (Projectivization.mk (ZMod 3) ![1, 0]
              (Function.ne_iff.mpr ⟨0, one_ne_zero⟩))).ncard ≠ 1 := by
  let S : Set (Fin 2 → ZMod 3) := {v : Fin 2 → ZMod 3 | v 1 = 0}
  let P := Projectivization.mk (ZMod 3) (![1, 0] : Fin 2 → ZMod 3)
    (Function.ne_iff.mpr ⟨0, one_ne_zero⟩)
  have hS3 : S.ncard = 3 := by
    let f : ZMod 3 → Fin 2 → ZMod 3 := fun a ↦ ![a, 0]
    have hf_inj : Function.Injective f := fun _ _ h ↦ congrFun h 0
    have hset : S = Set.range f := by
      ext v
      simp only [S, Set.mem_ofPred_eq, Set.mem_range, f]
      refine ⟨fun hv ↦ ⟨v 0, ?_⟩, fun ⟨_, ha⟩ ↦ by
        rw [← ha]
        rfl⟩
      ext i
      fin_cases i
      · rfl
      · exact hv.symm
    rw [hset, Set.ncard_range_of_injective hf_inj, Nat.card_zmod]
  refine ⟨?_, ?_, ?_⟩
  · change S.ncard = _
    rw [hS3, Nat.card_zmod, Module.finrank_fin_fun]
    norm_num
  · have hne : (![1, 0] : Fin 2 → ZMod 3) - 0 ≠ 0 := by
      rw [sub_zero]
      exact Function.ne_iff.mpr ⟨0, one_ne_zero⟩
    refine Projectivization.mem_affineDirectionSet_iff.mpr ⟨![1, 0], rfl, 0, rfl, hne, ?_⟩
    refine (Projectivization.mk_eq_mk_iff (ZMod 3) _ _ hne _).mpr ⟨1, ?_⟩
    simp
  · have hinter : S ∩ Projectivization.affineLine (ZMod 3) 0 P = S := by
      refine Set.inter_eq_left.mpr fun v hv ↦ ?_
      change v 1 = 0 at hv
      rw [Projectivization.mem_affineLine_iff, sub_zero]
      change v ∈ (Projectivization.mk (ZMod 3) _ _).submodule
      rw [Projectivization.submodule_mk, Submodule.mem_span_singleton]
      refine ⟨v 0, ?_⟩
      ext i
      fin_cases i
      · simp
      · simp [hv]
    change (S ∩ Projectivization.affineLine (ZMod 3) 0 P).ncard ≠ 1
    rw [hinter, hS3]
    omega

/-- **Step Sharpness 2 (necessity of `¬ (H ⊆ D)` in
`ncard_inter_affineSubspaceCoset_eq_pow_of_not_subset`)**: for the hyperplane
`S = {v : Fin 3 → ZMod 3 | v 2 = 0}` and `H = (LinearMap.ker (LinearMap.proj 2)).projectivization`,
`(H : Set _) ⊆ D` holds and `(S ∩ affineSubspaceCoset (ZMod 3) 0 H).ncard = 9 ≠ 3 ^ (2 - 1)`. -/
theorem sharpness_coset_not_subset_hyp_fin_three :
    ((LinearMap.ker (LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin 3 ↦ ZMod 3) 2)
        ).projectivization : Set (ℙ (ZMod 3) (Fin 3 → ZMod 3))) ⊆
        Projectivization.affineDirectionSet (ZMod 3) {v : Fin 3 → ZMod 3 | v 2 = 0} ∧
      ({v : Fin 3 → ZMod 3 | v 2 = 0} ∩ affineSubspaceCoset (ZMod 3) (0 : Fin 3 → ZMod 3)
          (LinearMap.ker (LinearMap.proj (R := ZMod 3)
            (φ := fun _ : Fin 3 ↦ ZMod 3) 2)).projectivization).ncard ≠
        Nat.card (ZMod 3) ^
          (Module.finrank (ZMod 3)
            (LinearMap.ker (LinearMap.proj (R := ZMod 3)
              (φ := fun _ : Fin 3 ↦ ZMod 3) 2)).projectivization.submodule - 1) := by
  let S : Set (Fin 3 → ZMod 3) := {v : Fin 3 → ZMod 3 | v 2 = 0}
  let K : Submodule (ZMod 3) (Fin 3 → ZMod 3) :=
    LinearMap.ker (LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin 3 ↦ ZMod 3) 2)
  let H : Projectivization.Subspace (ZMod 3) (Fin 3 → ZMod 3) := K.projectivization
  have hH_sub : H.submodule = K := Projectivization.Subspace.submodule.apply_symm_apply K
  refine ⟨?_, ?_⟩
  · intro P hPH
    induction P using Projectivization.ind with | h v hv =>
    have hvK : v ∈ K := by
      rw [← hH_sub, Projectivization.Subspace.mem_submodule_iff H hv]
      exact hPH
    have hv2 : v 2 = 0 := hvK
    have hne : v - 0 ≠ 0 := by simpa using hv
    refine Projectivization.mem_affineDirectionSet_iff.mpr ⟨v, hv2, 0, rfl, hne, ?_⟩
    refine (Projectivization.mk_eq_mk_iff (ZMod 3) _ _ hne hv).mpr ⟨1, ?_⟩
    simp
  · have hinter : S ∩ affineSubspaceCoset (ZMod 3) 0 H = S := by
      refine Set.inter_eq_left.mpr fun v hv ↦ ?_
      rw [mem_affineSubspaceCoset_iff, sub_zero, hH_sub]
      exact hv
    have hS9 : S.ncard = 9 := by
      let f : ZMod 3 × ZMod 3 → Fin 3 → ZMod 3 := fun ab ↦ ![ab.1, ab.2, 0]
      have hf_inj : Function.Injective f := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
        Prod.ext (congrFun h 0) (congrFun h 1)
      have hset : S = Set.range f := by
        ext v
        simp only [S, Set.mem_ofPred_eq, Set.mem_range, f]
        refine ⟨fun hv ↦ ⟨(v 0, v 1), ?_⟩, fun ⟨⟨_, _⟩, hab⟩ ↦ by
          rw [← hab]
          rfl⟩
        ext i
        fin_cases i
        · rfl
        · rfl
        · exact hv.symm
      rw [hset, Set.ncard_range_of_injective hf_inj, Nat.card_prod, Nat.card_zmod]
    have hK_lt : Module.finrank (ZMod 3) K < 3 := by
      have hlt : K < ⊤ := lt_of_le_of_ne le_top fun htop ↦ by
        have hmem : (![0, 0, 1] : Fin 3 → ZMod 3) ∈ K := by
          rw [htop]
          trivial
        change (![0, 0, 1] : Fin 3 → ZMod 3) 2 = 0 at hmem
        norm_num at hmem
      have h1 := Submodule.finrank_lt_finrank_of_lt hlt
      rwa [finrank_top, Module.finrank_fin_fun] at h1
    change (S ∩ affineSubspaceCoset (ZMod 3) 0 H).ncard ≠
      Nat.card (ZMod 3) ^ (Module.finrank (ZMod 3) H.submodule - 1)
    rw [hinter, hS9, hH_sub, Nat.card_zmod]
    have hpow_le : 3 ^ (Module.finrank (ZMod 3) K - 1) ≤ 3 ^ 1 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- **Step Sharpness 3 (necessity of `R ∈ affineDirectionSet F S` in
`directionContainedHyperplanes_nonempty`)**: for `S = {v : Fin 3 → ZMod 3 | v 2 = 0}` and the
non-determined vertical direction `R = [0 : 0 : 1]`, `directionContainedHyperplanes (ZMod 3) S R`
is empty because every hyperplane containing `R` contains `R ∉ D`. -/
theorem sharpness_contained_hyperplanes_mem_hyp_fin_three :
    Projectivization.mk (ZMod 3) ![0, 0, 1] (Function.ne_iff.mpr ⟨2, one_ne_zero⟩) ∉
        Projectivization.affineDirectionSet (ZMod 3) {v : Fin 3 → ZMod 3 | v 2 = 0} ∧
      directionContainedHyperplanes (ZMod 3) {v : Fin 3 → ZMod 3 | v 2 = 0}
        (Projectivization.mk (ZMod 3) ![0, 0, 1]
          (Function.ne_iff.mpr ⟨2, one_ne_zero⟩)) = ∅ := by
  let S : Set (Fin 3 → ZMod 3) := {v : Fin 3 → ZMod 3 | v 2 = 0}
  let R := Projectivization.mk (ZMod 3) (![0, 0, 1] : Fin 3 → ZMod 3)
    (Function.ne_iff.mpr ⟨2, one_ne_zero⟩)
  have hnotD : R ∉ Projectivization.affineDirectionSet (ZMod 3) S := by
    rintro ⟨u, hu, w, hw, hne, hmk⟩
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff (ZMod 3) (u - w) _ hne _).mp hmk
    have hc2 : (c : ZMod 3) = u 2 - w 2 := by
      have h2 := congrFun hc 2
      simpa [Units.smul_def] using h2
    change u 2 = 0 at hu
    change w 2 = 0 at hw
    rw [hu, hw, sub_self] at hc2
    exact c.ne_zero hc2
  refine ⟨hnotD, Set.eq_empty_iff_forall_notMem.mpr fun H hH ↦ ?_⟩
  exact hnotD (hH.2.2 hH.1)

end GroundWitnessesAndSharpness

end LinearAlgebra.LinearSet.WeightRedeiStep
