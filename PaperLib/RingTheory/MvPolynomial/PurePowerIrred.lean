module

public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import Mathlib.Order.Irreducible
public import TauCeti.RingTheory.CohenMacaulay.Ring

import PaperLib.RingTheory.CohenMacaulay.Permanence.Constructions
import PaperLib.RingTheory.CohenMacaulay.Unmixed.Macaulay
import Mathlib.RingTheory.Lasker
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Height of Coordinate Primes and Irreducible Pure-Power Decompositions

This module develops two structural theorems for monomial ideals in multivariate polynomial rings
`MvPolynomial V R`:

1. **Height and grade of coordinate variable prime ideals**: Over any nontrivial Cohen–Macaulay
   commutative ring `R` and finite variable type `V`, `coordVarIdeal R T` has height and grade
   `T.ncard`, specializing over a field `K` to `(coordVarIdeal K T).height = T.ncard`,
   `(coordVarIdeal K (C : Set V)).height = C.card`, and `(idealOfVars V K).height = Fintype.card V`.
2. **Full-lattice irreducibility and unique irredundant pure-power decomposition**: Over an integral
   domain `R` and any variable type `V`, every pure variable-power ideal `purePowerIdeal R α` is
   `InfIrred` in the full ideal lattice `Ideal (MvPolynomial V R)` (not merely among monomial
   ideals). When `V` is finite, a proper monomial ideal `Q` is `InfIrred` in
   `Ideal (MvPolynomial V R)` iff it is `InfIrred` among monomial ideals iff
   `Q = purePowerIdeal R α` for a unique `α`, and every proper monomial ideal `I` over any
   commutative semiring `R` admits a unique irredundant finite family of pure variable-power ideals
   intersecting to `I`.

## Main declarations

- `MvPolynomial.height_coordVarIdeal_of_isCohenMacaulay`, `MvPolynomial.grade_coordVarIdeal`,
  `MvPolynomial.height_coordVarIdeal_field`, `MvPolynomial.height_coordVarIdeal_finset_field`,
  `MvPolynomial.height_idealOfVars`: height and grade of coordinate variable prime ideals.
- `MvPolynomial.purePowerIdeal_injective`, `MvPolynomial.infIrred_purePowerIdeal`,
  `MvPolynomial.IsMonomialIdeal.infIrred_tfae`,
  `MvPolynomial.IsMonomialIdeal.exists_unique_finset_inf_purePowerIdeal`: injectivity, full-lattice
  meet-irreducibility, three-way irreducibility equivalence, and unique irredundant pure-power
  decomposition.
- `MvPolynomial.purePowerIdeal_witness_fin_two`: concrete `ℚ[X₀, X₁]` witness for height,
  full-lattice irreducibility, and unique irredundant pure-power decomposition of `(X₀ X₁²)`.

## References

* Yuriko Pitones, Enrique Reyes, Jonathan Toledo, *Monomial ideals of weighted oriented graphs*,
  arXiv:1710.03785 (2017) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory RingTheory.Sequence

namespace MvPolynomial

/-! ### 1. Height and grade of coordinate variable prime ideals -/

section CoordVarHeight

/-- Over any nontrivial Cohen–Macaulay commutative ring `R` and finite variable type `V`, the
coordinate variable ideal `coordVarIdeal R T` has height equal to `T.ncard`. -/
theorem height_coordVarIdeal_of_isCohenMacaulay {R V : Type*} [CommRing R] [Nontrivial R]
    [TauCeti.Ring.IsCohenMacaulay R] [Finite V] (T : Set V) :
    (coordVarIdeal R T).height = T.ncard := by
  classical
  let s : Finset V := T.toFinite.toFinset
  have hs_coe : (s : Set V) = T := T.toFinite.coe_toFinset
  let l : List V := s.toList
  have hl_nodup : l.Nodup := Finset.nodup_toList s
  let xs : List (MvPolynomial V R) := l.map (X (R := R))
  have hreg : IsRegular (MvPolynomial V R) xs := MvPolynomial.isRegular_map_X l hl_nodup
  have hofList : Ideal.ofList xs = coordVarIdeal R T := by
    rw [Ideal.ofList, coordVarIdeal_def]
    congr 1
    ext p
    simp only [xs, l, Set.mem_image, List.mem_map, Finset.mem_toList, SetLike.mem_coe,
      Set.mem_ofPred_eq, ← hs_coe]
  have hunmix : (Ideal.ofList xs).IsHeightUnmixed xs.length :=
    TauCeti.Ring.IsCohenMacaulay.isHeightUnmixed_ofList_of_isRegular hreg
  have hne : Ideal.ofList xs ≠ ⊤ := fun htop ↦
    hreg.top_ne_smul (by rw [Ideal.smul_eq_mul, Ideal.mul_top, htop])
  have hht : (Ideal.ofList xs).height = xs.length := hunmix.height_eq hne
  have hlen : xs.length = T.ncard := by
    rw [List.length_map, Finset.length_toList, ← hs_coe, Set.ncard_coe_finset]
  rw [hofList] at hht
  rw [hht, hlen]

/-- Over any nontrivial Cohen–Macaulay commutative ring `R` and finite variable type `V`, the
grade `(coordVarIdeal R T).depth (ModuleCat.of _ _)` equals `T.ncard`. -/
theorem grade_coordVarIdeal {R V : Type*} [CommRing R] [Nontrivial R]
    [TauCeti.Ring.IsCohenMacaulay R] [Finite V] (T : Set V) :
    (coordVarIdeal R T).depth (ModuleCat.of (MvPolynomial V R) (MvPolynomial V R)) = T.ncard := by
  rw [TauCeti.Ring.IsCohenMacaulay.grade_eq_height, height_coordVarIdeal_of_isCohenMacaulay]

/-- Over a field `K` and finite variable type `V`, `(coordVarIdeal K T).height = T.ncard`. -/
theorem height_coordVarIdeal_field {K V : Type*} [Field K] [Finite V] (T : Set V) :
    (coordVarIdeal K T).height = T.ncard :=
  height_coordVarIdeal_of_isCohenMacaulay T

/-- Over a field `K` and finite variable type `V`,
`(coordVarIdeal K (C : Set V)).height = C.card` for every `C : Finset V`. -/
theorem height_coordVarIdeal_finset_field {K V : Type*} [Field K] [Finite V] (C : Finset V) :
    (coordVarIdeal K (C : Set V)).height = C.card := by
  rw [height_coordVarIdeal_field, Set.ncard_coe_finset]

/-- Over a field `K` and finite variable type `V`, `(idealOfVars V K).height = Fintype.card V`. -/
theorem height_idealOfVars {K V : Type*} [Field K] [Fintype V] :
    (idealOfVars V K).height = Fintype.card V := by
  rw [← coordVarIdeal_univ K (ι := V), height_coordVarIdeal_field, Set.ncard_univ,
    Nat.card_eq_fintype_card]

end CoordVarHeight

/-! ### 2. Full-lattice irreducibility and unique irredundant pure-power decomposition -/

section IrreducibleDecompositions

/-- Over any nontrivial commutative semiring `R`, the map `α ↦ purePowerIdeal R α` is injective. -/
theorem purePowerIdeal_injective {R V : Type*} [CommSemiring R] [Nontrivial R] :
    Function.Injective (purePowerIdeal R (σ := V)) := by
  intro α β h
  have hiff (v : V) (m : ℕ) : (v ∈ α.support ∧ α v ≤ m) ↔ (v ∈ β.support ∧ β v ≤ m) := by
    have h1 : Finsupp.single v m ∈ monomialUpperSet (purePowerIdeal R α) ↔
        Finsupp.single v m ∈ monomialUpperSet (purePowerIdeal R β) := by rw [h]
    simp only [mem_monomialUpperSet_purePowerIdeal_iff] at h1
    constructor
    · rintro ⟨hv, hle⟩
      obtain ⟨w, hw, hwm⟩ := h1.mp ⟨v, hv, by simpa using hle⟩
      by_cases hwv : w = v
      · subst hwv; exact ⟨hw, by simpa using hwm⟩
      · exfalso
        rw [Finsupp.single_eq_of_ne hwv] at hwm
        exact Finsupp.mem_support_iff.mp hw (Nat.le_zero.mp hwm)
    · rintro ⟨hv, hle⟩
      obtain ⟨w, hw, hwm⟩ := h1.mpr ⟨v, hv, by simpa using hle⟩
      by_cases hwv : w = v
      · subst hwv; exact ⟨hw, by simpa using hwm⟩
      · exfalso
        rw [Finsupp.single_eq_of_ne hwv] at hwm
        exact Finsupp.mem_support_iff.mp hw (Nat.le_zero.mp hwm)
  ext v
  by_cases hv : v ∈ α.support
  · obtain ⟨hvβ, hβ_le⟩ := (hiff v (α v)).mp ⟨hv, le_rfl⟩
    obtain ⟨_, hα_le⟩ := (hiff v (β v)).mpr ⟨hvβ, le_rfl⟩
    exact le_antisymm hα_le hβ_le
  · have hvβ : v ∉ β.support := fun hβ ↦ hv ((hiff v (β v)).mpr ⟨hβ, le_rfl⟩).1
    rw [Finsupp.notMem_support_iff.mp hv, Finsupp.notMem_support_iff.mp hvβ]

private lemma purePowerIdeal_mem_filter_compl_support {R V : Type*} [CommRing R] [IsDomain R]
    {α : V →₀ ℕ} {I : Ideal (MvPolynomial V R)} (hsub : purePowerIdeal R α ≤ I)
    {f : MvPolynomial V R} (hfI : f ∈ I) (hf_not : f ∉ purePowerIdeal R α) :
    ∃ (u : V →₀ ℕ) (g : MvPolynomial V R),
      g ≠ 0 ∧ (∀ m ∈ g.support, ∀ v ∈ α.support, m v = 0) ∧
      (∀ v ∈ α.support, u v = α v - 1) ∧ (∀ v, v ∉ α.support → u v = 0) ∧
      g * monomial u (1 : R) ∈ I := by
  classical
  set S : Finset V := α.support
  let B : Finset (V →₀ ℕ) := {m ∈ f.support | ∀ v ∈ S, m v < α v}
  have hB_ne : B.Nonempty := by
    rw [mem_purePowerIdeal_iff] at hf_not
    push Not at hf_not
    obtain ⟨m, hm, hlt⟩ := hf_not
    exact ⟨m, Finset.mem_filter.mpr ⟨hm, hlt⟩⟩
  let sDeg : (V →₀ ℕ) → ℕ := fun m ↦ ∑ v ∈ S, m v
  obtain ⟨m₀, hm₀B, hm₀_min⟩ := B.exists_min_image sDeg hB_ne
  let u : V →₀ ℕ := α.mapRange (· - 1) (by simp)
  have hu_mem : ∀ v ∈ S, u v = α v - 1 := fun v _ ↦ Finsupp.mapRange_apply
  have hu_not : ∀ v, v ∉ S → u v = 0 := fun v hv ↦ by
    have hv0 : α v = 0 := Finsupp.notMem_support_iff.mp hv
    simp [u, hv0]
  let u₀ : V →₀ ℕ := m₀.filter (· ∈ S)
  let γ : V →₀ ℕ := u - u₀
  have hm₀_lt : ∀ v ∈ S, m₀ v < α v := (Finset.mem_filter.mp hm₀B).2
  have hu₀_le_u : u₀ ≤ u := fun v ↦ by
    by_cases hv : v ∈ S
    · rw [Finsupp.filter_apply_pos (· ∈ S) m₀ hv, hu_mem v hv]
      exact Nat.le_pred_of_lt (hm₀_lt v hv)
    · rw [Finsupp.filter_apply_neg (· ∈ S) m₀ hv, hu_not v hv]
  let g : MvPolynomial V R :=
    ∑ m ∈ f.support with m.filter (· ∈ S) = u₀, monomial (m.filter (· ∉ S)) (f.coeff m)
  have hg_supp : ∀ c ∈ g.support, ∀ v ∈ S, c v = 0 := by
    intro c hc v hv
    have hc' : c ∈ (f.support.filter fun m ↦ m.filter (· ∈ S) = u₀).biUnion
        fun m ↦ (monomial (m.filter (· ∉ S)) (f.coeff m)).support := by
      by_contra hnot
      apply mem_support_iff.mp hc
      rw [coeff_sum]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      by_contra hc_ne
      exact hnot (Finset.mem_biUnion.mpr ⟨m, hm, mem_support_iff.mpr hc_ne⟩)
    obtain ⟨m, _, hcm⟩ := Finset.mem_biUnion.mp hc'
    have hce : c = m.filter (· ∉ S) := by
      rw [support_monomial] at hcm
      split_ifs at hcm with hc0
      · exact (Finset.notMem_empty c hcm).elim
      · exact Finset.mem_singleton.mp hcm
    rw [hce, Finsupp.filter_apply_neg (· ∉ S) m (not_not.mpr hv)]
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hcoeff := congrArg (fun p : MvPolynomial V R ↦ p.coeff (m₀.filter (· ∉ S))) hg0
    change (∑ m ∈ f.support with m.filter (· ∈ S) = u₀,
        monomial (m.filter (· ∉ S)) (f.coeff m)).coeff (m₀.filter (· ∉ S)) = 0 at hcoeff
    rw [coeff_sum] at hcoeff
    have hm₀_filt : m₀.filter (· ∈ S) = u₀ := rfl
    have hsum_single : (∑ m ∈ f.support with m.filter (· ∈ S) = u₀,
        (monomial (m.filter (· ∉ S)) (f.coeff m)).coeff (m₀.filter (· ∉ S))) = f.coeff m₀ := by
      rw [Finset.sum_eq_single m₀]
      · rw [coeff_monomial, ite_eq_left rfl]
      · intro m hm hne
        rw [coeff_monomial, ite_eq_right]
        intro hfeq
        apply hne
        have hm_filt : m.filter (· ∈ S) = u₀ := (Finset.mem_filter.mp hm).2
        ext v
        by_cases hv : v ∈ S
        · have h1 := congrArg (· v) hm_filt
          have h2 := congrArg (· v) hm₀_filt
          simpa [Finsupp.filter_apply_pos (· ∈ S) _ hv] using h1.trans h2.symm
        · have h1 := congrArg (· v) hfeq
          simpa [Finsupp.filter_apply_pos (· ∉ S) _ hv] using h1.symm
      · intro hnot
        exact False.elim (hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm₀B).1, rfl⟩))
    rw [hsum_single] at hcoeff
    exact mem_support_iff.mp (Finset.mem_filter.mp hm₀B).1 hcoeff
  have hsplit : ∀ m ∈ f.support, m.filter (· ∈ S) = u₀ →
      m.filter (· ∉ S) + u = m + γ := fun m _ hmu ↦ by
    ext v
    by_cases hv : v ∈ S
    · have hu_v : u v = α v - 1 := hu_mem v hv
      have hu₀_v : u₀ v = m v := by
        have := congrArg (· v) hmu
        simpa [Finsupp.filter_apply_pos (· ∈ S) m hv] using this.symm
      have hγ_v : γ v = u v - u₀ v := Finsupp.tsub_apply u u₀ v
      have hle_v : u₀ v ≤ u v := hu₀_le_u v
      rw [add_apply, add_apply, Finsupp.filter_apply_neg (· ∉ S) m (not_not.mpr hv),
        zero_add, hγ_v]
      omega
    · have hu_v : u v = 0 := hu_not v hv
      have hu₀_v : u₀ v = 0 := Finsupp.filter_apply_neg (· ∈ S) m₀ hv
      have hγ_v : γ v = 0 := by rw [Finsupp.tsub_apply, hu_v, hu₀_v, Nat.sub_self]
      rw [add_apply, add_apply, Finsupp.filter_apply_pos (· ∉ S) m hv,
        hu_v, hγ_v]
  have hprod_eq : monomial γ (1 : R) * f - g * monomial u (1 : R) ∈ purePowerIdeal R α := by
    let tail := ∑ m ∈ f.support with m.filter (· ∈ S) ≠ u₀,
      monomial (m + γ) (f.coeff m)
    have hsplit_f : monomial γ (1 : R) * f = g * monomial u (1 : R) + tail := by
      conv_lhs => rw [f.as_sum, Finset.mul_sum]
      have hmul_mon (m : V →₀ ℕ) :
          monomial γ (1 : R) * monomial m (f.coeff m) = monomial (m + γ) (f.coeff m) := by
        rw [monomial_mul_monomial, one_mul, add_comm]
      simp_rw [hmul_mon]
      rw [← Finset.sum_filter_add_sum_filter_not f.support (fun m ↦ m.filter (· ∈ S) = u₀)]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [monomial_mul_monomial, mul_one, hsplit m (Finset.mem_filter.mp hm).1
        (Finset.mem_filter.mp hm).2]
    have htail_mem : tail ∈ purePowerIdeal R α := by
      refine Ideal.sum_mem _ fun m hm ↦ ?_
      obtain ⟨hm_supp, hm_ne⟩ := Finset.mem_filter.mp hm
      have hex_ge : ∃ v ∈ S, α v ≤ (m + γ) v := by
        by_contra! hlt_all
        have hm_B : m ∈ B := Finset.mem_filter.mpr ⟨hm_supp, fun v hv ↦ by
          have h1 := hlt_all v hv
          rw [add_apply] at h1
          omega⟩
        have hmin := hm₀_min m hm_B
        have hm_not_lt : ¬ ∀ v ∈ S, m v ≤ m₀ v := by
          intro hle
          have hge_all : ∀ v ∈ S, m₀ v ≤ m v := fun v hv ↦ by
            by_contra! hlt_mv
            have hm_sum_lt : sDeg m < sDeg m₀ :=
              Finset.sum_lt_sum (fun w hw ↦ hle w hw) ⟨v, hv, hlt_mv⟩
            omega
          apply hm_ne
          ext v
          by_cases hv : v ∈ S
          · rw [Finsupp.filter_apply_pos (· ∈ S) m hv]
            have h1 := hle v hv
            have h2 := hge_all v hv
            have h3 : u₀ v = m₀ v := Finsupp.filter_apply_pos (· ∈ S) m₀ hv
            omega
          · rw [Finsupp.filter_apply_neg (· ∈ S) m hv, Finsupp.filter_apply_neg (· ∈ S) m₀ hv]
        push Not at hm_not_lt
        obtain ⟨v, hvS, hvgt⟩ := hm_not_lt
        have h1 : (m + γ) v = m v + (α v - 1 - m₀ v) := by
          rw [add_apply, Finsupp.tsub_apply, hu_mem v hvS,
            Finsupp.filter_apply_pos (· ∈ S) m₀ hvS]
        have hlt_v := hlt_all v hvS
        have hm₀_v_lt := hm₀_lt v hvS
        omega
      rw [← mul_one (f.coeff m), ← C_mul_monomial]
      refine Ideal.mul_mem_left _ (C (f.coeff m)) ?_
      exact mem_monomialUpperSet_iff.mp (mem_monomialUpperSet_purePowerIdeal_iff.mpr hex_ge)
    rw [hsplit_f, add_sub_cancel_left]
    exact htail_mem
  have hmemI : g * monomial u (1 : R) ∈ I := by
    have hdiff := hsub hprod_eq
    have hsub_mem := I.sub_mem (I.mul_mem_left (monomial γ 1) hfI) hdiff
    simpa using hsub_mem
  exact ⟨u, g, hg_ne, hg_supp, hu_mem, hu_not, hmemI⟩

/-- **Full-lattice meet-irreducibility of pure variable-power ideals.** Over any integral domain `R`
and arbitrary index type `V`, every pure variable-power ideal `purePowerIdeal R α` is
`InfIrred` in the full ideal lattice `Ideal (MvPolynomial V R)` (not merely among monomial ideals).
-/
theorem infIrred_purePowerIdeal {R V : Type*} [CommRing R] [IsDomain R] (α : V →₀ ℕ) :
    InfIrred (purePowerIdeal R α) := by
  classical
  refine ⟨not_isMax_iff.mpr ⟨⊤, (purePowerIdeal_ne_top R α).lt_top⟩, ?_⟩
  intro I J hIJ
  by_contra! hne
  have hsubI : purePowerIdeal R α ≤ I := hIJ ▸ inf_le_left
  have hsubJ : purePowerIdeal R α ≤ J := hIJ ▸ inf_le_right
  have hI_not : ¬ I ≤ purePowerIdeal R α := fun h ↦ hne.1 (le_antisymm h hsubI)
  have hJ_not : ¬ J ≤ purePowerIdeal R α := fun h ↦ hne.2 (le_antisymm h hsubJ)
  obtain ⟨f₁, hf₁I, hf₁_not⟩ := Set.not_subset.mp hI_not
  obtain ⟨f₂, hf₂J, hf₂_not⟩ := Set.not_subset.mp hJ_not
  obtain ⟨u₁, g₁, hg₁_ne, hg₁_supp, hu₁_mem, hu₁_not, hg₁_mem⟩ :=
    purePowerIdeal_mem_filter_compl_support hsubI hf₁I hf₁_not
  obtain ⟨u₂, g₂, hg₂_ne, hg₂_supp, hu₂_mem, hu₂_not, hg₂_mem⟩ :=
    purePowerIdeal_mem_filter_compl_support hsubJ hf₂J hf₂_not
  have hu_eq : u₁ = u₂ := Finsupp.ext fun v ↦ by
    by_cases hv : v ∈ α.support
    · rw [hu₁_mem v hv, hu₂_mem v hv]
    · rw [hu₁_not v hv, hu₂_not v hv]
  subst hu_eq
  have hprod_mem : (g₁ * g₂) * monomial u₁ (1 : R) ∈ purePowerIdeal R α := by
    rw [← hIJ]
    refine ⟨?_, ?_⟩
    · have hmem : g₂ * (g₁ * monomial u₁ (1 : R)) ∈ I := I.mul_mem_left g₂ hg₁_mem
      simpa [mul_assoc, mul_comm, mul_left_comm] using hmem
    · have hmem : g₁ * (g₂ * monomial u₁ (1 : R)) ∈ J := J.mul_mem_left g₁ hg₂_mem
      simpa [mul_assoc, mul_comm, mul_left_comm] using hmem
  have hg₁₂_ne : g₁ * g₂ ≠ 0 := mul_ne_zero hg₁_ne hg₂_ne
  obtain ⟨c, hc_supp⟩ := support_nonempty.mpr hg₁₂_ne
  have hc_zero : ∀ v ∈ α.support, c v = 0 := by
    intro v hv
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul g₁ g₂ hc_supp)
    rw [add_apply, hg₁_supp m₁ hm₁ v hv, hg₂_supp m₂ hm₂ v hv]
  have hcu_supp : c + u₁ ∈ ((g₁ * g₂) * monomial u₁ (1 : R)).support := by
    rw [mem_support_iff, mul_comm (g₁ * g₂), add_comm c u₁, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp hc_supp
  obtain ⟨v, hvS, hle⟩ := mem_purePowerIdeal_iff.mp hprod_mem (c + u₁) hcu_supp
  rw [add_apply, hc_zero v hvS, zero_add, hu₁_mem v hvS] at hle
  have hv_pos : 0 < α v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hvS)
  omega

/-- Over an integral domain `R` and finite variable type `V`, a proper monomial ideal `Q` is
`InfIrred` in `Ideal (MvPolynomial V R)` iff it is `InfIrred` in the subposet of monomial ideals iff
it equals `purePowerIdeal R α` for a unique `α : V →₀ ℕ`. -/
theorem IsMonomialIdeal.infIrred_tfae {R V : Type*} [CommRing R] [IsDomain R] [Finite V]
    {Q : Ideal (MvPolynomial V R)} (hQ : IsMonomialIdeal Q) (hQ_ne : Q ≠ ⊤) :
    [InfIrred Q,
     Q ≠ ⊤ ∧ ∀ ⦃I J : Ideal (MvPolynomial V R)⦄,
       IsMonomialIdeal I → IsMonomialIdeal J → I ⊓ J = Q → I = Q ∨ J = Q,
     ∃! α : V →₀ ℕ, Q = purePowerIdeal R α].TFAE := by
  tfae_have 1 → 2 := fun h ↦ ⟨hQ_ne, fun _ _ _ _ hIJ ↦ h.2 hIJ⟩
  tfae_have 2 → 3 := fun ⟨_, hirr⟩ ↦ by
    classical
    have hmem : ∃ α : V →₀ ℕ, Q = purePowerIdeal R α := by
      suffices ∀ (t : Finset (V →₀ ℕ)),
          t.Nonempty →
          (∀ ⦃I J : Ideal (MvPolynomial V R)⦄, IsMonomialIdeal I → IsMonomialIdeal J →
            I ⊓ J = t.inf (purePowerIdeal R) → I = t.inf (purePowerIdeal R) ∨
              J = t.inf (purePowerIdeal R)) →
          ∃ α ∈ t, t.inf (purePowerIdeal R) = purePowerIdeal R α by
        obtain ⟨s, hne_s, hs⟩ := hQ.exists_finset_inf_purePowerIdeal hQ_ne
        have ⟨α, _, hQα⟩ := this s hne_s (by simpa [← hs] using hirr)
        exact ⟨α, hs.trans hQα⟩
      intro t
      induction t using Finset.induction_on with
      | empty => intro hne; simp at hne
      | insert a u ha ih =>
        intro _ ht_irr
        rcases u.eq_empty_or_nonempty with rfl | hu_ne
        · exact ⟨a, Finset.mem_singleton_self a, by simp⟩
        · have ha_mon : IsMonomialIdeal (purePowerIdeal R a) := isMonomialIdeal_purePowerIdeal R a
          have hu_mon : IsMonomialIdeal (u.inf (purePowerIdeal R)) := by
            rw [Finset.inf_eq_iInf]
            exact isMonomialIdeal_iInf fun b ↦ isMonomialIdeal_iInf fun _ ↦
              isMonomialIdeal_purePowerIdeal R b
          have hinf : purePowerIdeal R a ⊓ u.inf (purePowerIdeal R) =
              (insert a u).inf (purePowerIdeal R) := (Finset.inf_insert).symm
          rcases ht_irr ha_mon hu_mon hinf with heq | heq
          · exact ⟨a, Finset.mem_insert_self a u, heq.symm⟩
          · obtain ⟨b, hbu, hbu_eq⟩ := ih hu_ne fun I J hI hJ hIJ ↦
              (ht_irr hI hJ (hIJ.trans heq)).imp (·.trans heq.symm) (·.trans heq.symm)
            exact ⟨b, Finset.mem_insert_of_mem hbu, heq.symm.trans hbu_eq⟩
    obtain ⟨α, hQα⟩ := hmem
    refine ⟨α, hQα, fun β hQβ ↦ ?_⟩
    exact purePowerIdeal_injective (R := R) (hQβ.symm.trans hQα)
  tfae_have 3 → 1 := fun ⟨α, hQα, _⟩ ↦ hQα ▸ infIrred_purePowerIdeal α
  tfae_finish

private lemma isMonomialIdeal_inf_le_purePowerIdeal_iff {R V : Type*} [CommSemiring R]
    [Nontrivial R] {t : Finset (Ideal (MvPolynomial V R))}
    (ht : ∀ I ∈ t, IsMonomialIdeal I) {α : V →₀ ℕ} :
    t.inf id ≤ purePowerIdeal R α ↔ ∃ I ∈ t, I ≤ purePowerIdeal R α := by
  refine ⟨fun hinf ↦ ?_, fun ⟨I, hIt, hI⟩ ↦ (Finset.inf_le hIt).trans hI⟩
  by_contra! hnot
  have hex : ∀ I : t, ∃ m : V →₀ ℕ,
      monomial m (1 : R) ∈ I.val ∧ ∀ v ∈ α.support, m v < α v := fun I ↦ by
    have hI_mon := ht I.val I.property
    have hsub : ¬ I.val ≤ purePowerIdeal R α := hnot I.val I.property
    have hnot_mon : ¬ ∀ m : V →₀ ℕ, monomial m (1 : R) ∈ I.val →
        monomial m (1 : R) ∈ purePowerIdeal R α := fun hall ↦ by
      apply hsub
      intro f hf
      rw [f.as_sum]
      refine Ideal.sum_mem _ fun m hm ↦ ?_
      rw [← mul_one (f.coeff m), ← C_mul_monomial]
      exact Ideal.mul_mem_left _ _ (hall m (hI_mon.mem_iff.mp hf m hm))
    push Not at hnot_mon
    obtain ⟨m, hmI, hm_not⟩ := hnot_mon
    rw [← mem_monomialUpperSet_iff, mem_monomialUpperSet_purePowerIdeal_iff] at hm_not
    push Not at hm_not
    exact ⟨m, hmI, hm_not⟩
  choose g hgI hglt using hex
  let β : V →₀ ℕ := t.attach.sup g
  have hβ_mem : monomial β (1 : R) ∈ t.inf id := by
    rw [Submodule.mem_finsetInf]
    intro I hIt
    exact monomial_one_mem_of_le (Finset.le_sup (f := g) (Finset.mem_attach t ⟨I, hIt⟩))
      (hgI ⟨I, hIt⟩)
  obtain ⟨v, hvS, hv_ge⟩ := mem_monomialUpperSet_purePowerIdeal_iff.mp
    (mem_monomialUpperSet_iff.mpr (hinf hβ_mem))
  have hsup_lt : (t.attach.sup g) v < α v := by
    have happ : (t.attach.sup g) v = t.attach.sup fun I ↦ g I v := by
      classical
      induction t.attach using Finset.induction_on with
      | empty => simp [bot_eq_zero]
      | insert a u ha ih =>
        rw [Finset.sup_insert, Finset.sup_insert, Finsupp.sup_apply, ih]
    rw [happ, Finset.sup_lt_iff (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hvS))]
    intro I _
    exact hglt I v hvS
  exact absurd hv_ge (not_le_of_gt hsup_lt)

/-- **Existence and uniqueness of irredundant pure-power decompositions.** Over any commutative
semiring `R` and finite variable type `V`, every proper monomial ideal `I ≠ ⊤` admits a unique
finite set `C` of pure variable-power ideals such that `C.inf id = I` and no proper subset of `C`
has infimum `I` (equivalently, `(C.erase Q).inf id ≠ I` for every `Q ∈ C`). -/
theorem IsMonomialIdeal.exists_unique_finset_inf_purePowerIdeal {R V : Type*} [CommSemiring R]
    [Finite V] {I : Ideal (MvPolynomial V R)} (hI : IsMonomialIdeal I) (hI_ne : I ≠ ⊤) :
    ∃! C : Finset (Ideal (MvPolynomial V R)),
      (∀ Q ∈ C, ∃ α : V →₀ ℕ, Q = purePowerIdeal R α) ∧
      C.inf id = I ∧
      ∀ Q ∈ C, (C.erase Q).inf id ≠ I := by
  classical
  have : Nontrivial R := ⟨⟨1, 0, fun h10 ↦ hI_ne ((Ideal.eq_top_iff_one I).mpr (by
    change C (1 : R) ∈ I
    rw [h10, map_zero]
    exact I.zero_mem))⟩⟩
  obtain ⟨s, -, hs⟩ := hI.exists_finset_inf_purePowerIdeal hI_ne
  let C₀ : Finset (Ideal (MvPolynomial V R)) := s.image (purePowerIdeal R)
  have hC₀_inf : C₀.inf id = I := by
    rw [Finset.inf_image]
    simpa [Function.comp_def] using hs.symm
  obtain ⟨C, hC_sub, hC_inf, hC_irr⟩ := Submodule.decomposition_erase_inf hC₀_inf
  have hC_pure : ∀ Q ∈ C, ∃ α : V →₀ ℕ, Q = purePowerIdeal R α := fun Q hQ ↦ by
    obtain ⟨α, _, hQα⟩ := Finset.mem_image.mp (hC_sub hQ)
    exact ⟨α, hQα.symm⟩
  have hC_ne : ∀ Q ∈ C, (C.erase Q).inf id ≠ I := fun Q hQ heq ↦
    hC_irr hQ (heq.symm ▸ hC_inf ▸ Finset.inf_le hQ)
  refine ⟨C, ⟨hC_pure, hC_inf, hC_ne⟩, fun C' ⟨hC'_pure, hC'_inf, hC'_ne⟩ ↦ ?_⟩
  have hsub_dir : ∀ (A B : Finset (Ideal (MvPolynomial V R))),
      (∀ Q ∈ A, ∃ α : V →₀ ℕ, Q = purePowerIdeal R α) →
      (∀ Q ∈ B, ∃ α : V →₀ ℕ, Q = purePowerIdeal R α) →
      A.inf id = I → B.inf id = I → (∀ Q ∈ A, (A.erase Q).inf id ≠ I) → A ⊆ B := by
    intro A B hAp hBp hAi hBi hAn Q hQA
    obtain ⟨α, rfl⟩ := hAp Q hQA
    have hmonB : ∀ P ∈ B, IsMonomialIdeal P := fun P hPB ↦ by
      obtain ⟨β, rfl⟩ := hBp P hPB
      exact isMonomialIdeal_purePowerIdeal R β
    have hBle : B.inf id ≤ purePowerIdeal R α := hBi ▸ hAi ▸ Finset.inf_le hQA
    obtain ⟨P, hPB, hPQ⟩ := (isMonomialIdeal_inf_le_purePowerIdeal_iff hmonB).mp hBle
    obtain ⟨β, rfl⟩ := hBp P hPB
    have hAle : A.inf id ≤ purePowerIdeal R β := hAi ▸ hBi ▸ Finset.inf_le hPB
    have hmonA : ∀ Q' ∈ A, IsMonomialIdeal Q' := fun Q' hQ'A ↦ by
      obtain ⟨γ, rfl⟩ := hAp Q' hQ'A
      exact isMonomialIdeal_purePowerIdeal R γ
    obtain ⟨Q', hQ'A, hQ'P⟩ := (isMonomialIdeal_inf_le_purePowerIdeal_iff hmonA).mp hAle
    have hQ'Q : Q' = purePowerIdeal R α := by
      by_contra hne
      apply hAn (purePowerIdeal R α) hQA
      refine le_antisymm ?_ (hAi ▸ Finset.inf_mono (Finset.erase_subset _ _))
      have hsub_erase : (A.erase (purePowerIdeal R α)).inf id ≤ Q' :=
        Finset.inf_le (Finset.mem_erase.mpr ⟨hne, hQ'A⟩)
      have hle_Q : (A.erase (purePowerIdeal R α)).inf id ≤ purePowerIdeal R α :=
        hsub_erase.trans (hQ'P.trans hPQ)
      have hinj : (A.erase (purePowerIdeal R α)).inf id ⊓ purePowerIdeal R α = A.inf id := by
        conv_rhs => rw [← Finset.insert_erase hQA, Finset.inf_insert, id_eq, inf_comm]
      rw [← hAi, ← hinj]
      exact le_inf le_rfl hle_Q
    subst hQ'Q
    have heq : purePowerIdeal R β = purePowerIdeal R α := le_antisymm hPQ hQ'P
    exact heq ▸ hPB
  exact Finset.Subset.antisymm (hsub_dir C' C hC'_pure hC_pure hC'_inf hC_inf hC'_ne)
    (hsub_dir C C' hC_pure hC'_pure hC_inf hC'_inf hC_ne)

end IrreducibleDecompositions

/-! ### 3. Concrete witness over `ℚ` -/

section Witness

/-- **Concrete witness over `ℚ[X₀, X₁]`.** The coordinate prime `(X₀)` has height `1`,
`(X₀, X₁)` has height `2`, the pure variable-power ideals `(X₀)` and `(X₁²)` are `InfIrred` in the
full ideal lattice `Ideal (MvPolynomial (Fin 2) ℚ)`, and `{ (X₀), (X₁²) }` is the unique irredundant
pure-power decomposition of `(X₀ * X₁²)`. -/
theorem purePowerIdeal_witness_fin_two :
    let S := MvPolynomial (Fin 2) ℚ
    let Q₀ : Ideal S := purePowerIdeal ℚ (Finsupp.single (0 : Fin 2) 1)
    let Q₁ : Ideal S := purePowerIdeal ℚ (Finsupp.single (1 : Fin 2) 2)
    let I : Ideal S := Ideal.span {X 0 * X 1 ^ 2}
    (coordVarIdeal ℚ ({0} : Set (Fin 2))).height = 1 ∧
      (idealOfVars (Fin 2) ℚ).height = 2 ∧
      InfIrred Q₀ ∧ InfIrred Q₁ ∧
      ({Q₀, Q₁} : Finset (Ideal S)).inf id = I ∧
      (∀ Q ∈ ({Q₀, Q₁} : Finset (Ideal S)),
        (({Q₀, Q₁} : Finset (Ideal S)).erase Q).inf id ≠ I) := by
  classical
  intro S Q₀ Q₁ I
  have hht0 : (coordVarIdeal ℚ ({0} : Set (Fin 2))).height = 1 := by
    rw [height_coordVarIdeal_field, Set.ncard_singleton]
    rfl
  have hhtM : (idealOfVars (Fin 2) ℚ).height = 2 := by
    rw [height_idealOfVars]
    decide
  have hI_eq : I = Q₀ ⊓ Q₁ := by
    have hsp : I = Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        {Finsupp.single 0 1 + Finsupp.single 1 2}) := by
      dsimp only [I]; congr 1; ext p
      simp only [Set.mem_singleton_iff, Set.mem_image]
      have hmul : (X (0 : Fin 2) : S) * X 1 ^ 2 =
          monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 := by
        rw [X, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
      rw [hmul]
      exact ⟨fun h ↦ ⟨_, rfl, h.symm⟩, fun ⟨_, h, hp⟩ ↦ (h ▸ hp).symm⟩
    have hI_mon : IsMonomialIdeal I := hsp ▸ isMonomialIdeal_span_monomial_image _
    have hQ_mon : IsMonomialIdeal (Q₀ ⊓ Q₁) :=
      (isMonomialIdeal_purePowerIdeal ℚ _).inf (isMonomialIdeal_purePowerIdeal ℚ _)
    refine (hI_mon.ext_iff hQ_mon).mpr fun β ↦ ?_
    rw [hsp, mem_ideal_span_monomial_image, support_monomial, ite_eq_right one_ne_zero,
      Ideal.mem_inf, ← mem_monomialUpperSet_iff, ← mem_monomialUpperSet_iff,
      mem_monomialUpperSet_purePowerIdeal_iff, mem_monomialUpperSet_purePowerIdeal_iff]
    simp only [Finset.mem_singleton, forall_eq, Set.mem_singleton_iff, exists_eq_left,
      Finsupp.support_single (0 : Fin 2) (one_ne_zero : (1 : ℕ) ≠ 0),
      Finsupp.support_single (1 : Fin 2) (by decide : (2 : ℕ) ≠ 0),
      Finsupp.single_eq_same]
    constructor
    · intro hle
      exact ⟨by simpa using hle 0, by simpa using hle 1⟩
    · rintro ⟨h0, h1⟩ v
      fin_cases v <;> simp [h0, h1]
  have hQ_ne : Q₀ ≠ Q₁ := fun h ↦ by
    have heq := purePowerIdeal_injective (R := ℚ) h
    have h0 := congrArg (· (0 : Fin 2)) heq
    simp at h0
  have hinf : ({Q₀, Q₁} : Finset (Ideal S)).inf id = I := by
    rw [Finset.inf_insert, Finset.inf_singleton, id_eq, id_eq, hI_eq]
  refine ⟨hht0, hhtM, infIrred_purePowerIdeal _, infIrred_purePowerIdeal _, hinf, ?_⟩
  intro Q hQ heq
  rcases Finset.mem_insert.mp hQ with rfl | hQ1
  · have hQ1_eq : Q₁ = I := by
      have her : ({Q₀, Q₁} : Finset (Ideal S)).erase Q₀ = {Q₁} := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hx0, hx⟩ ↦ hx.resolve_left hx0, fun hx ↦ ⟨hx ▸ hQ_ne.symm, Or.inr hx⟩⟩
      rw [her, Finset.inf_singleton, id_eq] at heq
      exact heq
    have hmem : monomial (Finsupp.single (1 : Fin 2) 2) (1 : ℚ) ∈ I := by
      rw [← hQ1_eq, ← mem_monomialUpperSet_iff, mem_monomialUpperSet_purePowerIdeal_iff]
      exact ⟨1, by simp, by simp⟩
    have hmem0 : monomial (Finsupp.single (1 : Fin 2) 2) (1 : ℚ) ∈ Q₀ := (hI_eq ▸ hmem).1
    rw [← mem_monomialUpperSet_iff, mem_monomialUpperSet_purePowerIdeal_iff] at hmem0
    obtain ⟨v, hv, hle⟩ := hmem0
    rw [Finsupp.support_single (0 : Fin 2) one_ne_zero, Finset.mem_singleton] at hv
    subst hv
    simp at hle
  · rw [Finset.mem_singleton] at hQ1
    subst hQ1
    have hQ0_eq : Q₀ = I := by
      have her : ({Q₀, Q₁} : Finset (Ideal S)).erase Q₁ = {Q₀} := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hx1, hx⟩ ↦ hx.resolve_right hx1, fun hx ↦ ⟨hx ▸ hQ_ne, Or.inl hx⟩⟩
      rw [her, Finset.inf_singleton, id_eq] at heq
      exact heq
    have hmem : monomial (Finsupp.single (0 : Fin 2) 1) (1 : ℚ) ∈ I := by
      rw [← hQ0_eq, ← mem_monomialUpperSet_iff, mem_monomialUpperSet_purePowerIdeal_iff]
      exact ⟨0, by simp, by simp⟩
    have hmem1 : monomial (Finsupp.single (0 : Fin 2) 1) (1 : ℚ) ∈ Q₁ := (hI_eq ▸ hmem).2
    rw [← mem_monomialUpperSet_iff, mem_monomialUpperSet_purePowerIdeal_iff] at hmem1
    obtain ⟨v, hv, hle⟩ := hmem1
    rw [Finsupp.support_single (1 : Fin 2) (by decide : (2 : ℕ) ≠ 0), Finset.mem_singleton] at hv
    subst hv
    simp at hle

end Witness

end MvPolynomial
