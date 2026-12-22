module

public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Connected.TotallyDisconnected

import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Instances.RatLemmas

/-!
# Nowhere Locally Constant Maps from Compacta into Totally Separated Spaces

This module defines nowhere locally constant maps (`TopologicalSpace.IsNowhereLocallyConstant`) and
proves the Cantor-tree dichotomy (`TopologicalSpace.IsNowhereLocallyConstant.continuum_le_mk_range`,
generalizing Proposition 2.1 of Detomi--Klopsch--Shumyatsky, 2020): every continuous nowhere locally
constant map from a nonempty compact space into a totally separated space (in particular, a
profinite space) has image of cardinality at least the continuum $\mathfrak{c} = 2^{\aleph_0}$.

## Main declarations

* `TopologicalSpace.IsNowhereLocallyConstant`, `TopologicalSpace.isNowhereLocallyConstant_def`,
  `TopologicalSpace.isNowhereLocallyConstant_iff`,
  `TopologicalSpace.isNowhereLocallyConstant_iff_not_exists_isOpen_const`,
  `TopologicalSpace.isNowhereLocallyConstant_iff_not_isOpen_subsingleton_image`,
  `TopologicalSpace.IsNowhereLocallyConstant.comp_injective`,
  `TopologicalSpace.isNowhereLocallyConstant_id_iff`: predicate, characterizations, permanence
  under injective postcomposition, and isolated-point criterion for the identity map.
* `TopologicalSpace.IsNowhereLocallyConstant.continuum_le_mk_range`,
  `TopologicalSpace.IsNowhereLocallyConstant.continuum_le_mk_range_profinite`,
  `TopologicalSpace.exists_isOpen_const_of_mk_range_lt_continuum`,
  `TopologicalSpace.exists_isOpen_const_of_mk_range_lt_continuum_profinite`,
  `TopologicalSpace.continuum_le_mk_of_not_isOpen_singleton`: Cantor dichotomy theorem, profinite
  specialization, contrapositive local-constancy criteria, and continuum cardinality lower bound
  for isolated-point-free compact totally separated spaces.
* `TopologicalSpace.isNowhereLocallyConstant_id_nat_fun_bool`,
  `TopologicalSpace.continuum_le_mk_nat_fun_bool`,
  `TopologicalSpace.not_compactSpace_rat_witness`,
  `TopologicalSpace.not_totallySeparatedSpace_indiscreteBool_witness`,
  `TopologicalSpace.not_isNowhereLocallyConstant_const_nat_fun_bool`: positive Cantor-space witness
  and three sharpness counterexamples.

## References

* Pavel Shumyatsky, *On profinite groups admitting a word with only few values*,
  arXiv:2401.15707 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Cardinal Set Topology

namespace TopologicalSpace

section Definition

variable {X Y Z : Type*} [TopologicalSpace X]

/-- A map `f : X → Y` from a topological space `X` is *nowhere locally constant* if on every
nonempty open subset `U ⊆ X`, `f` takes at least two distinct values. -/
def IsNowhereLocallyConstant (f : X → Y) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ∃ x ∈ U, ∃ y ∈ U, f x ≠ f y

/-- Definitional unfolding of `TopologicalSpace.IsNowhereLocallyConstant`. -/
theorem isNowhereLocallyConstant_def (f : X → Y) :
    IsNowhereLocallyConstant f =
      (∀ U : Set X, IsOpen U → U.Nonempty → ∃ x ∈ U, ∃ y ∈ U, f x ≠ f y) :=
  rfl

/-- Characterization of `TopologicalSpace.IsNowhereLocallyConstant`. -/
@[simp, grind =]
theorem isNowhereLocallyConstant_iff {f : X → Y} :
    IsNowhereLocallyConstant f ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ x ∈ U, ∃ y ∈ U, f x ≠ f y :=
  Iff.rfl

/-- A map `f : X → Y` is nowhere locally constant if and only if there is no nonempty open subset
of `X` on which `f` is constant. -/
theorem isNowhereLocallyConstant_iff_not_exists_isOpen_const {f : X → Y} :
    IsNowhereLocallyConstant f ↔
      ¬ ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∃ y : Y, ∀ x ∈ U, f x = y := by
  rw [isNowhereLocallyConstant_iff]
  constructor
  · rintro h ⟨U, hUo, hUne, y, hconst⟩
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := h U hUo hUne
    exact hne ((hconst x₁ hx₁).trans (hconst x₂ hx₂).symm)
  · intro h U hUo hUne
    by_contra! hconst
    obtain ⟨x₀, hx₀⟩ := hUne
    exact h ⟨U, hUo, ⟨x₀, hx₀⟩, f x₀, fun x hx ↦ hconst x hx x₀ hx₀⟩

/-- A map `f : X → Y` is nowhere locally constant if and only if the image of every nonempty open
subset is not a subsingleton. -/
theorem isNowhereLocallyConstant_iff_not_isOpen_subsingleton_image {f : X → Y} :
    IsNowhereLocallyConstant f ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → ¬ (f '' U).Subsingleton := by
  rw [isNowhereLocallyConstant_iff]
  refine forall₃_congr fun U _ _ ↦ ?_
  constructor
  · rintro ⟨x, hx, y, hy, hne⟩ hsub
    exact hne (hsub (mem_image_of_mem f hx) (mem_image_of_mem f hy))
  · intro hnot
    by_contra! hsame
    apply hnot
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hsame x hx y hy

/-- Postcomposing a nowhere locally constant map with an injective function yields a nowhere
locally constant map. -/
theorem IsNowhereLocallyConstant.comp_injective {f : X → Y} (hf : IsNowhereLocallyConstant f)
    {g : Y → Z} (hg : Function.Injective g) : IsNowhereLocallyConstant (g ∘ f) := by
  rw [isNowhereLocallyConstant_iff] at hf ⊢
  intro U hUo hUne
  obtain ⟨x, hx, y, hy, hne⟩ := hf U hUo hUne
  exact ⟨x, hx, y, hy, fun heq ↦ hne (hg heq)⟩

/-- The identity map on `X` is nowhere locally constant if and only if no singleton subset of `X`
is open (i.e., `X` has no isolated points). -/
theorem isNowhereLocallyConstant_id_iff :
    IsNowhereLocallyConstant (id : X → X) ↔ ∀ x : X, ¬ IsOpen ({x} : Set X) := by
  rw [isNowhereLocallyConstant_iff]
  constructor
  · intro h x hxopen
    obtain ⟨a, ha, b, hb, hne⟩ := h {x} hxopen (singleton_nonempty x)
    exact hne ((mem_singleton_iff.mp ha).trans (mem_singleton_iff.mp hb).symm)
  · intro hno U hUo hUne
    obtain ⟨x, hx⟩ := hUne
    by_contra! hsame
    have hU : U = {x} := eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy ↦ hsame y hy x hx⟩
    exact hno x (hU ▸ hUo)

end Definition

section CantorDichotomy

private structure DyadicOpen (X : Type*) [TopologicalSpace X] where
  carrier : Set X
  isOpen : IsOpen carrier
  nonempty : carrier.Nonempty

private structure DyadicSplit (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] where
  clopenSet : Set Y
  isClopen : IsClopen clopenSet
  left : DyadicOpen X
  right : DyadicOpen X

private noncomputable def dyadicSplit {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TotallySeparatedSpace Y] {φ : X → Y} (hφ : Continuous φ) (hnw : IsNowhereLocallyConstant φ)
    (U : DyadicOpen X) : DyadicSplit X Y := by
  classical
  have hspec := (isNowhereLocallyConstant_iff.mp hnw) U.carrier U.isOpen U.nonempty
  let x : X := hspec.choose
  let hx : x ∈ U.carrier := hspec.choose_spec.1
  let hyEx := hspec.choose_spec.2
  let y : X := hyEx.choose
  let hy : y ∈ U.carrier := hyEx.choose_spec.1
  let hne : φ x ≠ φ y := hyEx.choose_spec.2
  have hsep := exists_isClopen_of_totally_separated hne
  let W : Set Y := hsep.choose
  have hW : IsClopen W := hsep.choose_spec.1
  have hxW : φ x ∈ W := hsep.choose_spec.2.1
  have hyWc : φ y ∈ Wᶜ := hsep.choose_spec.2.2
  exact ⟨W, hW,
    ⟨U.carrier ∩ φ ⁻¹' W, U.isOpen.inter (hW.isOpen.preimage hφ), ⟨x, hx, hxW⟩⟩,
    ⟨U.carrier ∩ φ ⁻¹' Wᶜ, U.isOpen.inter (hW.compl.isOpen.preimage hφ), ⟨y, hy, hyWc⟩⟩⟩

private noncomputable def dyadicNode {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] [TotallySeparatedSpace Y] {φ : X → Y} (hφ : Continuous φ)
    (hnw : IsNowhereLocallyConstant φ) : List Bool → DyadicOpen X
  | [] => ⟨univ, isOpen_univ, univ_nonempty⟩
  | b :: l =>
      let sp := dyadicSplit hφ hnw (dyadicNode hφ hnw l)
      if b then sp.right else sp.left

private lemma dyadicNode_subset_cons {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] [TotallySeparatedSpace Y] {φ : X → Y} (hφ : Continuous φ)
    (hnw : IsNowhereLocallyConstant φ) (b : Bool) (l : List Bool) :
    (dyadicNode hφ hnw (b :: l)).carrier ⊆ (dyadicNode hφ hnw l).carrier := by
  cases b <;> dsimp only [dyadicNode, dyadicSplit] <;> exact inter_subset_left

private lemma dyadicNode_disjoint_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] [TotallySeparatedSpace Y] {φ : X → Y} (hφ : Continuous φ)
    (hnw : IsNowhereLocallyConstant φ) (l : List Bool) :
    Disjoint (φ '' closure (dyadicNode hφ hnw (false :: l)).carrier)
      (φ '' closure (dyadicNode hφ hnw (true :: l)).carrier) := by
  let sp := dyadicSplit hφ hnw (dyadicNode hφ hnw l)
  have hWcl : IsClosed sp.clopenSet := sp.isClopen.isClosed
  have hWcompl : IsClosed sp.clopenSetᶜ := sp.isClopen.compl.isClosed
  have hsubF : closure (dyadicNode hφ hnw (false :: l)).carrier ⊆ φ ⁻¹' sp.clopenSet :=
    closure_minimal (by dsimp only [dyadicNode, dyadicSplit]; exact inter_subset_right)
      (hWcl.preimage hφ)
  have hsubT : closure (dyadicNode hφ hnw (true :: l)).carrier ⊆ φ ⁻¹' sp.clopenSetᶜ :=
    closure_minimal (by dsimp only [dyadicNode, dyadicSplit]; exact inter_subset_right)
      (hWcompl.preimage hφ)
  rw [Set.disjoint_left]
  rintro y ⟨x₀, hx₀, rfl⟩ ⟨x₁, hx₁, heq⟩
  exact (hsubT hx₁) (heq ▸ hsubF hx₀)

private def revTake (α : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => α n :: revTake α n

private lemma revTake_eq_of_eq_lt {α β : ℕ → Bool} :
    ∀ {n : ℕ}, (∀ k < n, α k = β k) → revTake α n = revTake β n
  | 0, _ => rfl
  | m + 1, h => by
      have hm := h m (Nat.lt_succ_self m)
      have hrest := revTake_eq_of_eq_lt (n := m) fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
      rw [revTake, revTake, hm, hrest]

/-- **Cantor dichotomy for nowhere locally constant maps**: if `φ : X → Y` is a continuous nowhere
locally constant map from a nonempty compact space `X` into a totally separated space `Y`, then
the image of `φ` has cardinality at least `𝔠 = 2 ^ ℵ₀`. -/
theorem IsNowhereLocallyConstant.continuum_le_mk_range
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] [CompactSpace X] [TotallySeparatedSpace Y]
    {φ : X → Y} (hφ : Continuous φ) (hnw : IsNowhereLocallyConstant φ) :
    𝔠 ≤ #(Set.range φ) := by
  classical
  have hpt :
      ∀ α : ℕ → Bool, ∃ x : X, ∀ n : ℕ, x ∈ closure (dyadicNode hφ hnw (revTake α n)).carrier :=
    fun α ↦ by
      let t : ℕ → Set X := fun n ↦ closure (dyadicNode hφ hnw (revTake α n)).carrier
      have hne : (⋂ n : ℕ, t n).Nonempty :=
        IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
          (fun n ↦ closure_mono (dyadicNode_subset_cons hφ hnw (α n) (revTake α n)))
          (fun n ↦ (dyadicNode hφ hnw (revTake α n)).nonempty.closure)
          (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _))
          (fun _ ↦ isClosed_closure)
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, mem_iInter.mp hx⟩
  choose pick hpick using hpt
  let emb : ULift (ℕ → Bool) → Set.range φ := fun α ↦ ⟨φ (pick α.down), mem_range_self _⟩
  have hemb : Function.Injective emb := by
    rintro ⟨α⟩ ⟨β⟩ heq
    by_contra hne
    have hαβ : α ≠ β := fun h ↦ hne (congrArg ULift.up h)
    have hex : ∃ n : ℕ, α n ≠ β n := by
      by_contra! hall
      exact hαβ (funext hall)
    let n : ℕ := Nat.find hex
    have hdiff : α n ≠ β n := Nat.find_spec hex
    have hmin : ∀ k < n, α k = β k := fun k hk ↦ by
      by_contra hkd
      exact Nat.find_min hex hk hkd
    have hrev : revTake α n = revTake β n := revTake_eq_of_eq_lt hmin
    have hfx : φ (pick α) = φ (pick β) := congrArg Subtype.val heq
    have hdisj := dyadicNode_disjoint_image hφ hnw (revTake α n)
    have hx0 := hpick α (n + 1)
    have hx1 := hpick β (n + 1)
    rw [revTake] at hx0 hx1
    rw [← hrev] at hx1
    cases hα : α n <;> cases hβ : β n
    · exact (hdiff (hα.trans hβ.symm)).elim
    · rw [hα] at hx0
      rw [hβ] at hx1
      exact Set.disjoint_left.mp hdisj
        (mem_image_of_mem φ hx0) (hfx ▸ mem_image_of_mem φ hx1)
    · rw [hα] at hx0
      rw [hβ] at hx1
      exact Set.disjoint_left.mp hdisj
        (hfx ▸ mem_image_of_mem φ hx1) (mem_image_of_mem φ hx0)
    · exact (hdiff (hα.trans hβ.symm)).elim
  have hle : #(ULift (ℕ → Bool)) ≤ #(Set.range φ) := Cardinal.mk_le_of_injective hemb
  have hmk : #(ULift (ℕ → Bool)) = 𝔠 := by
    rw [Cardinal.mk_uLift, ← Cardinal.power_def Bool ℕ, Cardinal.mk_bool, Cardinal.mk_nat,
      Cardinal.two_power_aleph0, Cardinal.lift_continuum]
  exact hmk ▸ hle

/-- Profinite specialization of `IsNowhereLocallyConstant.continuum_le_mk_range`: any continuous
nowhere locally constant map from a nonempty compact space into a compact Hausdorff totally
disconnected space has image of cardinality at least `𝔠 = 2 ^ ℵ₀`. -/
theorem IsNowhereLocallyConstant.continuum_le_mk_range_profinite
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] [CompactSpace X] [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y]
    {φ : X → Y} (hφ : Continuous φ) (hnw : IsNowhereLocallyConstant φ) :
    𝔠 ≤ #(Set.range φ) :=
  hnw.continuum_le_mk_range hφ

/-- Contrapositive criterion: if a continuous map `φ : X → Y` from a nonempty compact space into
a totally separated space takes strictly fewer than `𝔠` values, then `φ` is constant on some
nonempty open subset of `X`. -/
theorem exists_isOpen_const_of_mk_range_lt_continuum
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] [CompactSpace X] [TotallySeparatedSpace Y]
    {φ : X → Y} (hφ : Continuous φ) (hlt : #(Set.range φ) < 𝔠) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∃ y : Y, ∀ x ∈ U, φ x = y := by
  by_contra hnone
  have hnw : IsNowhereLocallyConstant φ :=
    isNowhereLocallyConstant_iff_not_exists_isOpen_const.mpr hnone
  exact hlt.not_ge (hnw.continuum_le_mk_range hφ)

/-- Profinite specialization of `exists_isOpen_const_of_mk_range_lt_continuum`: if a continuous map
from a nonempty compact space into a compact Hausdorff totally disconnected space takes strictly
fewer than `𝔠` values, it is constant on some nonempty open set. -/
theorem exists_isOpen_const_of_mk_range_lt_continuum_profinite
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] [CompactSpace X] [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y]
    {φ : X → Y} (hφ : Continuous φ) (hlt : #(Set.range φ) < 𝔠) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∃ y : Y, ∀ x ∈ U, φ x = y :=
  exists_isOpen_const_of_mk_range_lt_continuum hφ hlt

/-- Any nonempty compact totally separated space with no isolated points has cardinality at least
`𝔠 = 2 ^ ℵ₀`. -/
theorem continuum_le_mk_of_not_isOpen_singleton
    {X : Type*} [TopologicalSpace X] [Nonempty X] [CompactSpace X] [TotallySeparatedSpace X]
    (hno : ∀ x : X, ¬ IsOpen ({x} : Set X)) :
    𝔠 ≤ #X := by
  have hnw : IsNowhereLocallyConstant (id : X → X) := isNowhereLocallyConstant_id_iff.mpr hno
  have hle := hnw.continuum_le_mk_range continuous_id
  simpa only [range_id, Cardinal.mk_univ] using hle

end CantorDichotomy

section Witnesses

private lemma exists_update_mem_of_isOpen {U : Set (ℕ → Bool)} (hUo : IsOpen U)
    (hUne : U.Nonempty) : ∃ f ∈ U, ∃ k : ℕ, Function.update f k (!(f k)) ∈ U := by
  obtain ⟨f, hfU⟩ := hUne
  have hmem : U ∈ 𝓝 f := hUo.mem_nhds hfU
  rw [nhds_pi] at hmem
  obtain ⟨I, hI, t, ht, hIt⟩ := Filter.mem_pi.mp hmem
  let k : ℕ := hI.toFinset.sup id + 1
  have hk : k ∉ I :=
    fun hkI ↦ Nat.lt_irrefl k
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) (hI.mem_toFinset.mpr hkI)))
  refine ⟨f, hfU, k, hIt fun i hi ↦ ?_⟩
  have hne : i ≠ k := fun heq ↦ hk (heq ▸ hi)
  simp only [Function.update_of_ne hne]
  exact mem_of_mem_nhds (ht i)

/-- Positive witness: the identity map on the Cantor space `ℕ → Bool` is nowhere locally
constant. -/
theorem isNowhereLocallyConstant_id_nat_fun_bool :
    IsNowhereLocallyConstant (id : (ℕ → Bool) → (ℕ → Bool)) := by
  rw [isNowhereLocallyConstant_id_iff]
  intro f hf
  obtain ⟨g, hg, k, hgk⟩ := exists_update_mem_of_isOpen hf (singleton_nonempty f)
  rw [mem_singleton_iff] at hg hgk
  subst hg
  have heq : Function.update g k (!(g k)) k = g k := congrFun hgk k
  rw [Function.update_self] at heq
  exact (Bool.not_eq_self (g k)).mp heq

/-- The Cantor space `ℕ → Bool` attains `𝔠 ≤ #(Set.range (id : (ℕ → Bool) → (ℕ → Bool)))` via
`IsNowhereLocallyConstant.continuum_le_mk_range`. -/
theorem continuum_le_mk_nat_fun_bool :
    𝔠 ≤ #(Set.range (id : (ℕ → Bool) → (ℕ → Bool))) :=
  isNowhereLocallyConstant_id_nat_fun_bool.continuum_le_mk_range continuous_id

private lemma totallySeparatedSpace_rat : TotallySeparatedSpace ℚ := by
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro p q hpq
  suffices hlt : ∀ a b : ℚ, a < b → ∃ U : Set ℚ, IsClopen U ∧ a ∈ U ∧ b ∈ Uᶜ by
    rcases hpq.lt_or_gt with hab | hba
    · exact hlt p q hab
    · obtain ⟨U, hU, hqU, hpUc⟩ := hlt q p hba
      exact ⟨Uᶜ, hU.compl, hpUc, by simpa only [compl_compl] using hqU⟩
  intro a b hab
  obtain ⟨z, hz, haz, hzb⟩ := exists_irrational_btwn (Rat.cast_lt.mpr hab)
  let U : Set ℚ := ((↑) : ℚ → ℝ) ⁻¹' Iio z
  have hUo : IsOpen U := isOpen_Iio.preimage Rat.continuous_coe_real
  have hUco : IsOpen Uᶜ := by
    have hcompl : Uᶜ = ((↑) : ℚ → ℝ) ⁻¹' Ioi z := by
      ext x
      simp only [mem_compl_iff, mem_preimage, mem_Iio, mem_Ioi, not_lt, U]
      exact ⟨fun h ↦ lt_of_le_of_ne' h (hz.ne_rat x).symm, le_of_lt⟩
    rw [hcompl]
    exact isOpen_Ioi.preimage Rat.continuous_coe_real
  exact ⟨U, ⟨isOpen_compl_iff.mp hUco, hUo⟩, haz, not_lt_of_gt hzb⟩

/-- Sharpness witness 1 (compactness essential): there exists a non-compact nonempty totally
separated space (witnessed by `ℚ`) whose identity map is continuous and nowhere locally constant
yet has image of cardinality `< 𝔠`. -/
theorem not_compactSpace_rat_witness :
    ∃ (X : Type) (_ : TopologicalSpace X),
      Nonempty X ∧ ¬ CompactSpace X ∧ TotallySeparatedSpace X ∧
        Continuous (id : X → X) ∧ IsNowhereLocallyConstant (id : X → X) ∧
        #(Set.range (id : X → X)) < 𝔠 := by
  have hts : TotallySeparatedSpace ℚ := totallySeparatedSpace_rat
  have hnc : ¬ CompactSpace ℚ :=
    fun _ ↦ Rat.instNoncompactSpace.noncompact_univ isCompact_univ
  have hno : ∀ q : ℚ, ¬ IsOpen ({q} : Set ℚ) := fun q hq ↦ by
    rw [Metric.isOpen_iff] at hq
    obtain ⟨ε, hε, hball⟩ := hq q rfl
    obtain ⟨δ, hδ0, hδlt⟩ := exists_rat_btwn hε
    have hδpos : (0 : ℚ) < δ := Rat.cast_pos.mp hδ0
    have hmem : q + δ ∈ ({q} : Set ℚ) := hball (by
      simpa [Rat.dist_eq, abs_of_pos hδ0] using hδlt)
    exact hδpos.ne' (add_eq_left.mp (mem_singleton_iff.mp hmem))
  have hmk : #(Set.range (id : ℚ → ℚ)) < 𝔠 := by
    rw [range_id, Cardinal.mk_univ]
    exact Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_continuum
  exact ⟨ℚ, inferInstance, inferInstance, hnc, hts, continuous_id,
    isNowhereLocallyConstant_id_iff.mpr hno, hmk⟩

private def finiteDiffSetoid : Setoid (ℕ → Bool) where
  r f g := {n : ℕ | f n ≠ g n}.Finite
  iseqv :=
    ⟨fun f ↦ by simp,
     fun h ↦ by simpa [ne_comm] using h,
     fun h₁ h₂ ↦ (h₁.union h₂).subset fun n hn ↦ by
       by_contra hneither
       simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hneither
       exact hn (hneither.1.trans hneither.2)⟩

private noncomputable def canonicalRep (f : ℕ → Bool) : ℕ → Bool :=
  Quotient.out (Quotient.mk finiteDiffSetoid f)

private lemma finiteDiff_canonicalRep (f : ℕ → Bool) :
    ({n : ℕ | f n ≠ canonicalRep f n}).Finite :=
  finiteDiffSetoid.iseqv.symm (Quotient.mk_out f)

private noncomputable def parityWitness (f : ℕ → Bool) : WithTopology Bool ⊤ :=
  WithTopology.toTopology (⊤ : TopologicalSpace Bool)
    (decide ((finiteDiff_canonicalRep f).toFinset.card % 2 = 0))

private lemma parityWitness_update_ne (f : ℕ → Bool) (k : ℕ) :
    parityWitness (Function.update f k (!(f k))) ≠ parityWitness f := by
  classical
  let f' : ℕ → Bool := Function.update f k (!(f k))
  have hrel : finiteDiffSetoid.r f' f :=
    (Set.finite_singleton k).subset fun n hn ↦ by
      by_contra hnk
      exact hn (Function.update_of_ne hnk _ _)
  have hrep : canonicalRep f' = canonicalRep f := congrArg Quotient.out (Quotient.sound hrel)
  let S : Finset ℕ := (finiteDiff_canonicalRep f).toFinset
  let S' : Finset ℕ := (finiteDiff_canonicalRep f').toFinset
  have hS'eq : S' = if k ∈ S then S.erase k else insert k S := by
    ext n
    by_cases hnk : n = k
    · subst hnk
      by_cases hkS : n ∈ S
      · simp only [S, S', hkS, ↓reduceIte, Finset.mem_erase, ne_eq, not_true_eq_false,
          false_and, Set.Finite.mem_toFinset, mem_ofPred_eq, hrep, iff_false, not_not, f',
          Function.update_self]
        have hfk : f n ≠ canonicalRep f n := by simpa [S] using hkS
        cases hfn : f n <;> cases hcn : canonicalRep f n <;> simp_all
      · simp only [S, S', hkS, ↓reduceIte, Finset.mem_insert, true_or, iff_true,
          Set.Finite.mem_toFinset, mem_ofPred_eq, hrep, f', Function.update_self]
        have hfk : f n = canonicalRep f n := by simpa [S] using hkS
        cases hfn : f n <;> cases hcn : canonicalRep f n <;> simp_all
    · by_cases hkS : k ∈ S
      · simp [S, S', hkS, hnk, hrep, f', Function.update_of_ne]
      · simp [S, S', hkS, hnk, hrep, f', Function.update_of_ne]
  have hcard : S'.card % 2 ≠ S.card % 2 := by
    rw [hS'eq]
    split_ifs with hkS
    · have hpos : 0 < S.card := Finset.card_pos.mpr ⟨k, hkS⟩
      rw [Finset.card_erase_of_mem hkS]
      omega
    · rw [Finset.card_insert_of_notMem hkS]
      omega
  intro heq
  have hbool := congrArg (WithTopology.ofTopology (t := (⊤ : TopologicalSpace Bool))) heq
  change decide (S'.card % 2 = 0) = decide (S.card % 2 = 0) at hbool
  have : S'.card % 2 = 0 ↔ S.card % 2 = 0 := decide_eq_decide.mp hbool
  omega

/-- Sharpness witness 2 (total separation essential): there exists a continuous nowhere locally
constant map from the nonempty compact profinite space `ℕ → Bool` into the compact indiscrete space
`WithTopology Bool ⊤` whose image has cardinality `< 𝔠`. -/
theorem not_totallySeparatedSpace_indiscreteBool_witness :
    ∃ φ : (ℕ → Bool) → WithTopology Bool ⊤,
      Continuous φ ∧ IsNowhereLocallyConstant φ ∧
        ¬ TotallySeparatedSpace (WithTopology Bool ⊤) ∧ #(Set.range φ) < 𝔠 := by
  refine ⟨parityWitness, ?_, ?_, ?_, ?_⟩
  · rw [continuous_def]
    intro U hUo
    rcases (IndiscreteTopology.isOpen_iff U).mp hUo with rfl | rfl
    · simp
    · simp
  · rw [isNowhereLocallyConstant_iff]
    intro U hUo hUne
    obtain ⟨f, hfU, k, hf'U⟩ := exists_update_mem_of_isOpen hUo hUne
    exact ⟨Function.update f k (!(f k)), hf'U, f, hfU, parityWitness_update_ne f k⟩
  · intro hsep
    let b₀ : WithTopology Bool ⊤ := WithTopology.toTopology (⊤ : TopologicalSpace Bool) false
    let b₁ : WithTopology Bool ⊤ := WithTopology.toTopology (⊤ : TopologicalSpace Bool) true
    have hne : b₀ ≠ b₁ := fun h ↦
      Bool.false_ne_true (congrArg (WithTopology.ofTopology (t := (⊤ : TopologicalSpace Bool))) h)
    obtain ⟨U, hU, hb₀, hb₁⟩ := exists_isClopen_of_totally_separated hne
    rcases (IndiscreteTopology.isOpen_iff U).mp hU.isOpen with rfl | rfl
    · exact hb₀
    · exact hb₁ (mem_univ b₁)
  · have : Finite (Set.range parityWitness) := by
      have : Finite (WithTopology Bool ⊤) :=
        Finite.of_equiv Bool (WithTopology.equiv Bool (⊤ : TopologicalSpace Bool)).symm
      exact Subtype.finite
    exact (Cardinal.mk_lt_aleph0_iff.mpr this).trans Cardinal.aleph0_lt_continuum

/-- Sharpness witness 3 (nowhere local constancy essential): a constant map on `ℕ → Bool` is
continuous between nonempty profinite spaces yet is not nowhere locally constant and has image of
cardinality `< 𝔠`. -/
theorem not_isNowhereLocallyConstant_const_nat_fun_bool :
    ¬ IsNowhereLocallyConstant (fun _ : ℕ → Bool ↦ true) ∧
      #(Set.range (fun _ : ℕ → Bool ↦ true)) < 𝔠 := by
  refine ⟨fun hnw ↦ ?_, ?_⟩
  · obtain ⟨_, _, _, _, hne⟩ := hnw univ isOpen_univ univ_nonempty
    exact hne rfl
  · simpa using Cardinal.nat_lt_continuum 1

end Witnesses

end TopologicalSpace
