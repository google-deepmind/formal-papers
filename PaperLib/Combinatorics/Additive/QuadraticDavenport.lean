module

public import PaperLib.Combinatorics.Additive.PrimePowerWeights
public import PaperLib.Combinatorics.Additive.WeightedEquiv

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Quadratic-Residue Davenport Constants and Three-Coset Completion

This module establishes the index-two structure of `U(p^r)^2` for odd primes `p`, Chintamani–Moriya
three-coset completion modulo `p^r` (`p ≥ 7`) for both quadratic residues and nonresidues,
Adhikari–Gun–Rath's evaluation `D_{Q_p}(p) = 3` and classification of `Q_p`-extremal sequences,
and concrete non-vacuity and sharpness witnesses.

## Main declarations

- **Index-two structure and three-coset completion**: `ZMod.powMonoidHom_two_index_of_primePow`,
  `ZMod.exists_unit_notMem_unitPowSet_two_of_primePow`, `ZMod.unitPowSet_two_compl_eq_mul`,
  `ZMod.three_unitPowSet_two_smul_add_eq_univ_primePow`,
  `ZMod.three_coset_unitPowSet_two_add_eq_univ_primePow`.
- **Adhikari–Gun–Rath theorem and extremal characterization**:
  `ZMod.weightedDavenport_unitPowSet_two_prime`, `ZMod.isWeightedExtremal_unitPowSet_two_prime_iff`.
- **Concrete witness**: `ZMod.five_unitPowSet_two_witness`.

## References

* Santanu Mondal, Krishnendu Paul, Shameek Paul, *Zero-sum constants related to the Jacobi
  symbol*, arXiv:2111.14477 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Pointwise

namespace ZMod

/-! ### 1. Index-Two Quadratic Subgroups and Three-Coset Completion -/

/-- For an odd prime `p` and `1 ≤ r`, the subgroup of quadratic residues `(powMonoidHom 2).range`
has index `2` in `(ZMod (p ^ r))ˣ`. -/
theorem powMonoidHom_two_index_of_primePow {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : 1 ≤ r) :
    (powMonoidHom 2 : (ZMod (p ^ r))ˣ →* (ZMod (p ^ r))ˣ).range.index = 2 := by
  have : IsCyclic (ZMod (p ^ r))ˣ := isCyclic_units_of_prime_pow p hp hp2 r
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  rw [IsCyclic.index_powMonoidHom_range, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp hr]
  have hp_odd := hp.eq_two_or_odd.resolve_left hp2
  have hdvd : 2 ∣ p ^ (r - 1) * (p - 1) :=
    dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
  exact Nat.gcd_eq_right hdvd

/-- For an odd prime `p` and `1 ≤ r`, there exists a unit in `ZMod (p ^ r)` that is not a
quadratic residue in `U(p ^ r)^2`. -/
theorem exists_unit_notMem_unitPowSet_two_of_primePow {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : 1 ≤ r) :
    ∃ g : (ZMod (p ^ r))ˣ, (g : ZMod (p ^ r)) ∉ unitPowSet (p ^ r) 2 := by
  let G := (powMonoidHom 2 : (ZMod (p ^ r))ˣ →* (ZMod (p ^ r))ˣ).range
  have hidx : G.index = 2 := powMonoidHom_two_index_of_primePow hp hp2 hr
  have hne_top : G ≠ ⊤ := fun htop ↦ by
    rw [htop, Subgroup.index_top] at hidx
    omega
  have hex : ∃ g : (ZMod (p ^ r))ˣ, g ∉ G := by
    by_contra hnot
    push Not at hnot
    exact hne_top (Subgroup.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ hnot x⟩)
  obtain ⟨g, hg⟩ := hex
  exact ⟨g, fun hmem ↦ hg (coe_mem_unitPowSet_iff.mp hmem)⟩

/-- For an odd prime `p`, `1 ≤ r`, and any quadratic nonresidue unit `g ∉ U(p ^ r)^2`, the coset
complement `U(p ^ r) \ U(p ^ r)^2` equals `(g : ZMod (p ^ r)) * U(p ^ r)^2`. -/
theorem unitPowSet_two_compl_eq_mul {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : 1 ≤ r)
    {g : (ZMod (p ^ r))ˣ} (hg : (g : ZMod (p ^ r)) ∉ unitPowSet (p ^ r) 2) :
    {x : ZMod (p ^ r) | IsUnit x} \ unitPowSet (p ^ r) 2 =
      (fun a ↦ (g : ZMod (p ^ r)) * a) '' unitPowSet (p ^ r) 2 := by
  classical
  let G := (powMonoidHom 2 : (ZMod (p ^ r))ˣ →* (ZMod (p ^ r))ˣ).range
  have hidx : G.index = 2 := powMonoidHom_two_index_of_primePow hp hp2 hr
  have hg_notG : g ∉ G := fun h ↦ hg (coe_mem_unitPowSet_iff.mpr h)
  have : Finite ((ZMod (p ^ r))ˣ ⧸ G) := Quotient.finite _
  have hfinQ : Fintype ((ZMod (p ^ r))ˣ ⧸ G) := Fintype.ofFinite _
  ext x
  constructor
  · rintro ⟨⟨u, rfl⟩, hnot⟩
    have hu_notG : u ∉ G := fun h ↦ hnot (coe_mem_unitPowSet_iff.mpr h)
    have hcardQ : Fintype.card ((ZMod (p ^ r))ˣ ⧸ G) = 2 := by
      rw [← Nat.card_eq_fintype_card]; exact hidx
    let q : (ZMod (p ^ r))ˣ →* (ZMod (p ^ r))ˣ ⧸ G := QuotientGroup.mk' G
    have h1_ne_g : (1 : (ZMod (p ^ r))ˣ ⧸ G) ≠ q g := by
      intro heq
      exact hg_notG ((QuotientGroup.eq_one_iff g).mp heq.symm)
    have huniv : (Finset.univ : Finset ((ZMod (p ^ r))ˣ ⧸ G)) = {1, q g} := by
      refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
      rw [Finset.card_pair h1_ne_g, Finset.card_univ, hcardQ]
    have hmem : q u ∈ ({1, q g} : Finset _) := by rw [← huniv]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact (hu_notG ((QuotientGroup.eq_one_iff u).mp h1)).elim
    · have hquot : g⁻¹ * u ∈ G := (QuotientGroup.eq.mp h2.symm)
      refine ⟨((g⁻¹ * u : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)),
        coe_mem_unitPowSet_iff.mpr hquot, ?_⟩
      simp [← mul_assoc]
  · rintro ⟨a, ha, rfl⟩
    rcases ha with ⟨v, rfl⟩
    refine ⟨(g * v ^ 2).isUnit, fun hmem ↦ ?_⟩
    have hgv : g * v ^ 2 ∈ G := coe_mem_unitPowSet_iff.mp (by simpa using hmem)
    have hv : v ^ 2 ∈ G := ⟨v, rfl⟩
    exact hg_notG (by simpa using G.mul_mem hgv (G.inv_mem hv))

/-- **Chintamani–Moriya three-coset prime-power theorem**: for any prime `p ≥ 7`, `r : ℕ`, and
units `c₁, c₂, c₃ : (ZMod (p ^ r))ˣ`,
`(c₁ • U(p^r)^2) + (c₂ • U(p^r)^2) + (c₃ • U(p^r)^2) = Set.univ`. -/
theorem three_unitPowSet_two_smul_add_eq_univ_primePow {p r : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (c₁ c₂ c₃ : (ZMod (p ^ r))ˣ) :
    ((fun a ↦ (c₁ : ZMod (p ^ r)) * a) '' unitPowSet (p ^ r) 2) +
      ((fun a ↦ (c₂ : ZMod (p ^ r)) * a) '' unitPowSet (p ^ r) 2) +
      ((fun a ↦ (c₃ : ZMod (p ^ r)) * a) '' unitPowSet (p ^ r) 2) = Set.univ := by
  classical
  ext z
  simp only [Set.mem_univ, iff_true]
  rcases eq_or_ne r 0 with rfl | hr0
  · have hsub : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; exact inferInstance
    have hz : z = (c₁ : ZMod (p ^ 0)) * 1 + (c₂ : ZMod (p ^ 0)) * 1 + (c₃ : ZMod (p ^ 0)) * 1 :=
      Subsingleton.elim _ _
    rw [hz]
    refine Set.add_mem_add (Set.add_mem_add ?_ ?_) ?_ <;>
      exact ⟨1, one_mem_unitPowSet _ 2, rfl⟩
  · let S : List (ZMod (p ^ r)) :=
      [(c₁ : ZMod (p ^ r)), (c₂ : ZMod (p ^ r)), (c₃ : ZMod (p ^ r)), -z]
    have hunits : 3 ≤ Nat.card {i : Fin S.length // IsUnit S[i]} := by
      have hcard3 : Fintype.card (Fin 3) ≤ Nat.card {i : Fin S.length // IsUnit S[i]} := by
        rw [Nat.card_eq_fintype_card]
        refine Fintype.card_le_of_injective
          (fun j : Fin 3 ↦ ⟨⟨j.val, by simp [S]; omega⟩, ?_⟩) (fun j₁ j₂ h ↦ ?_)
        · fin_cases j <;> simp [S, Units.isUnit]
        · simpa [Fin.ext_iff] using congrArg Subtype.val h
      simpa using hcard3
    obtain ⟨a, ha, hzero⟩ := isWeightedZeroSum_unitPowSet_two_of_primePow hp hp7 r hunits
    rcases mem_unitPowSet_iff.mp (ha ⟨3, by simp [S]⟩) with ⟨u₃, hu₃⟩
    have hu₃inv : ((u₃⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) ^ 2 ∈ unitPowSet (p ^ r) 2 :=
      pow_mem_unitPowSet 2 u₃⁻¹
    let inv3sq : ZMod (p ^ r) := ((u₃⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) ^ 2
    let b₀ : ZMod (p ^ r) := a ⟨0, by simp [S]⟩ * inv3sq
    let b₁ : ZMod (p ^ r) := a ⟨1, by simp [S]⟩ * inv3sq
    let b₂ : ZMod (p ^ r) := a ⟨2, by simp [S]⟩ * inv3sq
    have hb₀ : b₀ ∈ unitPowSet (p ^ r) 2 := mul_mem_unitPowSet (ha _) hu₃inv
    have hb₁ : b₁ ∈ unitPowSet (p ^ r) 2 := mul_mem_unitPowSet (ha _) hu₃inv
    have hb₂ : b₂ ∈ unitPowSet (p ^ r) 2 := mul_mem_unitPowSet (ha _) hu₃inv
    have hsum4 : a ⟨0, by simp [S]⟩ * (c₁ : ZMod (p ^ r)) +
        a ⟨1, by simp [S]⟩ * (c₂ : ZMod (p ^ r)) +
        a ⟨2, by simp [S]⟩ * (c₃ : ZMod (p ^ r)) -
        a ⟨3, by simp [S]⟩ * z = 0 := by
      have h' : ∑ i : Fin 4, a (i.cast (by simp [S])) • S[i.val] = 0 := by
        refine (Fintype.sum_equiv (finCongr (by simp [S])) _ _ fun i ↦ ?_).trans hzero
        simp
      rw [Fin.sum_univ_four] at h'
      simpa [S, smul_eq_mul, add_assoc, sub_eq_add_neg] using h'
    have hscaled : (c₁ : ZMod (p ^ r)) * b₀ + (c₂ : ZMod (p ^ r)) * b₁ +
        (c₃ : ZMod (p ^ r)) * b₂ = z := by
      have hmul := congrArg (· * inv3sq) hsum4
      have ha3 : a ⟨3, by simp [S]⟩ * inv3sq = 1 := by
        dsimp only [inv3sq]
        rw [← hu₃, ← mul_pow, Units.mul_inv, one_pow]
      have h1 : (a ⟨0, by simp [S]⟩ * (c₁ : ZMod (p ^ r)) +
          a ⟨1, by simp [S]⟩ * (c₂ : ZMod (p ^ r)) +
          a ⟨2, by simp [S]⟩ * (c₃ : ZMod (p ^ r)) -
          a ⟨3, by simp [S]⟩ * z) * inv3sq =
          (c₁ : ZMod (p ^ r)) * b₀ + (c₂ : ZMod (p ^ r)) * b₁ +
            (c₃ : ZMod (p ^ r)) * b₂ - z := by
        dsimp only [b₀, b₁, b₂]
        linear_combination -z * ha3
      rw [zero_mul, h1, sub_eq_zero] at hmul
      exact hmul
    rw [← hscaled]
    exact Set.add_mem_add (Set.add_mem_add ⟨b₀, hb₀, rfl⟩ ⟨b₁, hb₁, rfl⟩) ⟨b₂, hb₂, rfl⟩

/-- **Three-coset completion for `U(p ^ r)^2` and its complement**: for prime `p ≥ 7`, `r ≥ 1`,
units `x₁, x₂, x₃ ∈ (ZMod (p ^ r))ˣ`, and any `f : Fin 3 → Bool` selecting `U(p^r)^2` or
`U(p^r) \ U(p^r)^2`, we have `A_{f 0} * x₁ + A_{f 1} * x₂ + A_{f 2} * x₃ = Set.univ`. -/
theorem three_coset_unitPowSet_two_add_eq_univ_primePow {p r : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hr : 1 ≤ r) (x₁ x₂ x₃ : (ZMod (p ^ r))ˣ) (f : Fin 3 → Bool) :
    let A1 : Set (ZMod (p ^ r)) := unitPowSet (p ^ r) 2
    let A2 : Set (ZMod (p ^ r)) := {x : ZMod (p ^ r) | IsUnit x} \ unitPowSet (p ^ r) 2
    let pick : Bool → Set (ZMod (p ^ r)) := fun b ↦ if b then A1 else A2
    ((fun a ↦ a * (x₁ : ZMod (p ^ r))) '' pick (f 0)) +
      ((fun a ↦ a * (x₂ : ZMod (p ^ r))) '' pick (f 1)) +
      ((fun a ↦ a * (x₃ : ZMod (p ^ r))) '' pick (f 2)) = Set.univ := by
  intro A1 A2 pick
  have hp2 : p ≠ 2 := by omega
  obtain ⟨g, hg⟩ := exists_unit_notMem_unitPowSet_two_of_primePow hp hp2 hr
  have hA2 : A2 = (fun a ↦ (g : ZMod (p ^ r)) * a) '' A1 :=
    unitPowSet_two_compl_eq_mul hp hp2 hr hg
  let k₀ : (ZMod (p ^ r))ˣ := if f 0 then x₁ else g * x₁
  let k₁ : (ZMod (p ^ r))ˣ := if f 1 then x₂ else g * x₂
  let k₂ : (ZMod (p ^ r))ˣ := if f 2 then x₃ else g * x₃
  have himg : ∀ (b : Bool) (u : (ZMod (p ^ r))ˣ),
      (fun a ↦ a * (u : ZMod (p ^ r))) '' pick b =
        (fun a ↦ ((if b then u else g * u : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * a) '' A1 := by
    intro b u
    cases b with
    | true =>
      simp only [pick, ↓reduceIte]
      ext y; simp [mul_comm]
    | false =>
      simp only [pick, Bool.false_eq_true, ↓reduceIte, hA2]
      ext y
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨a, ha, by push_cast; ring⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨(g : ZMod (p ^ r)) * a, ⟨a, ha, rfl⟩, by push_cast; ring⟩
  rw [himg (f 0) x₁, himg (f 1) x₂, himg (f 2) x₃]
  exact three_unitPowSet_two_smul_add_eq_univ_primePow hp hp7 k₀ k₁ k₂

/-! ### 2. Adhikari–Gun–Rath Theorem (`D_{Q_p}(p) = 3`) and `Q_p`-Extremal Sequences -/

private lemma zmod3_nonzero_add :
    ∀ x y z : ZMod 3, x ≠ 0 → y ≠ 0 → z ≠ 0 →
      x + y = 0 ∨ x + z = 0 ∨ y + z = 0 ∨ x + y + z = 0 := by
  decide

private lemma zmod5_nonzero_pair :
    ∀ x y z : ZMod 5, x ≠ 0 → y ≠ 0 → z ≠ 0 →
      (x + y = 0 ∨ 4 * x + y = 0) ∨
      (x + z = 0 ∨ 4 * x + z = 0) ∨
      (y + z = 0 ∨ 4 * y + z = 0) := by
  decide

private lemma zmod5_four_mem_unitPowSet_two : (4 : ZMod 5) ∈ unitPowSet 5 2 :=
  ⟨ZMod.unitOfCoprime 2 (by decide), by decide⟩

/-- **Adhikari–Gun–Rath theorem (2006)**: for every odd prime `p`, `D_{Q_p}(p) = 3`. -/
theorem weightedDavenport_unitPowSet_two_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Module.weightedDavenport (ZMod p) (ZMod p) (unitPowSet p 2) = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  apply le_antisymm
  · rw [Module.weightedDavenport_le_iff (unitPowSet_nonempty p 2)]
    refine ⟨by omega, fun S hS ↦ ?_⟩
    rcases S with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩
    · simp only [List.length_nil, Nat.zero_ne_add_one] at hS
    · simp only [List.length_cons, List.length_nil] at hS; omega
    · simp only [List.length_cons, List.length_nil] at hS; omega
    · by_cases hz : x = 0 ∨ y = 0 ∨ z = 0
      · rcases hz with rfl | rfl | rfl
        · exact List.hasWeightedZeroSumSubseq_of_zero_mem (unitPowSet_nonempty p 2) (by simp)
        · exact List.hasWeightedZeroSumSubseq_of_zero_mem (unitPowSet_nonempty p 2) (by simp)
        · exact List.hasWeightedZeroSumSubseq_of_zero_mem (unitPowSet_nonempty p 2) (by simp)
      · push Not at hz
        rcases hz with ⟨hx, hy, hz⟩
        by_cases hp7 : 7 ≤ p
        · refine ⟨[x, y, z], by simp, List.Sublist.refl _, ?_⟩
          let e : ZMod p ≃+* ZMod (p ^ 1) := ZMod.ringEquivCongr (pow_one p).symm
          have hunits : 3 ≤ Nat.card {i : Fin ([x, y, z].map e).length //
              IsUnit ([x, y, z].map e)[i]} := by
            have hcard3 : Fintype.card (Fin 3) ≤
                Nat.card {i : Fin ([x, y, z].map e).length // IsUnit ([x, y, z].map e)[i]} := by
              rw [Nat.card_eq_fintype_card]
              refine Fintype.card_le_of_injective
                (fun j : Fin 3 ↦ ⟨⟨j.val, by simp⟩, ?_⟩) (fun j₁ j₂ h ↦ ?_)
              · fin_cases j <;> simp [isUnit_iff_ne_zero, hx, hy, hz]
              · exact Fin.ext (Fin.ext_iff.mp (congrArg Subtype.val h))
            simpa using hcard3
          have hp1 := isWeightedZeroSum_unitPowSet_two_of_primePow hp hp7 1 hunits
          have hback := (List.isWeightedZeroSum_map_ringEquiv_iff e.symm).mpr hp1
          have hmap_id : ([x, y, z].map e).map e.symm = [x, y, z] := by
            simp
          have hpow_eq : e.symm '' unitPowSet (p ^ 1) 2 = unitPowSet p 2 := by
            have hsub : (e.symm : ZMod (p ^ 1) →+* ZMod p) =
                castHom (dvd_pow_self p one_ne_zero) (ZMod p) := Subsingleton.elim _ _
            have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
            change (e.symm : ZMod (p ^ 1) →+* ZMod p) '' unitPowSet (p ^ 1) 2 = unitPowSet p 2
            rw [hsub]
            exact castHom_image_unitPowSet_eq (m := p) (n := p ^ 1) (j := 2)
              (dvd_pow_self p one_ne_zero)
          rwa [hmap_id, hpow_eq] at hback
        · have hp35 : p = 3 ∨ p = 5 := by
            have := hp.two_le
            rcases eq_or_ne p 3 with rfl | h3
            · left; rfl
            · right
              have h4 : p ≠ 4 := fun h4 ↦ by subst h4; exact absurd hp (by decide)
              have h6 : p ≠ 6 := fun h6 ↦ by subst h6; exact absurd hp (by decide)
              omega
          rcases hp35 with rfl | rfl
          · have h1_mem : (1 : ZMod 3) ∈ unitPowSet 3 2 := one_mem_unitPowSet 3 2
            rcases zmod3_nonzero_add x y z hx hy hz with h | h | h | h
            · exact ⟨[x, y], by simp, by simp,
                List.isWeightedZeroSum_pair.mpr ⟨1, h1_mem, 1, h1_mem, by simpa⟩⟩
            · exact ⟨[x, z], by simp, by simp,
                List.isWeightedZeroSum_pair.mpr ⟨1, h1_mem, 1, h1_mem, by simpa⟩⟩
            · exact ⟨[y, z], by simp, by simp,
                List.isWeightedZeroSum_pair.mpr ⟨1, h1_mem, 1, h1_mem, by simpa⟩⟩
            · exact ⟨[x, y, z], by simp, List.Sublist.refl _,
                List.isWeightedZeroSum_triple.mpr ⟨1, h1_mem, 1, h1_mem, 1, h1_mem, by simpa⟩⟩
          · have h1_mem : (1 : ZMod 5) ∈ unitPowSet 5 2 := one_mem_unitPowSet 5 2
            have h4_mem : (4 : ZMod 5) ∈ unitPowSet 5 2 := zmod5_four_mem_unitPowSet_two
            have hpair : ∀ u v : ZMod 5, (u + v = 0 ∨ 4 * u + v = 0) →
                ([u, v] : List (ZMod 5)).IsWeightedZeroSum (unitPowSet 5 2) := by
              rintro u v (huv | huv)
              · exact List.isWeightedZeroSum_pair.mpr ⟨1, h1_mem, 1, h1_mem, by simpa using huv⟩
              · exact List.isWeightedZeroSum_pair.mpr ⟨4, h4_mem, 1, h1_mem, by simpa using huv⟩
            rcases zmod5_nonzero_pair x y z hx hy hz with hxy | hxz | hyz
            · exact ⟨[x, y], by simp, by simp, hpair x y hxy⟩
            · exact ⟨[x, z], by simp, by simp, hpair x z hxz⟩
            · exact ⟨[y, z], by simp, by simp, hpair y z hyz⟩
    · simp only [List.length_cons] at hS; omega
  · suffices 2 < Module.weightedDavenport (ZMod p) (ZMod p) (unitPowSet p 2) by omega
    rw [Module.lt_weightedDavenport_iff (unitPowSet_nonempty p 2)]
    obtain ⟨g₀, hg₀⟩ := exists_unit_notMem_unitPowSet_two_of_primePow hp hp2 (le_refl 1)
    let e : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
    let g : (ZMod p)ˣ := Units.map e.toMonoidHom g₀
    have hg : (g : ZMod p) ∉ unitPowSet p 2 := by
      rintro ⟨u, hu⟩
      apply hg₀
      refine ⟨Units.map e.symm.toMonoidHom u, ?_⟩
      have heq := congrArg e.symm hu
      simpa [g, ← map_pow] using heq
    refine ⟨[1, -(g : ZMod p)], rfl, ?_⟩
    rintro ⟨T, hTne, hTsub, hTwzs⟩
    have hcases : T = [1] ∨ T = [-(g : ZMod p)] ∨ T = [1, -(g : ZMod p)] := by
      cases hTsub with
      | cons _ h1 =>
        rcases List.sublist_singleton.mp h1 with rfl | rfl
        · exact (hTne rfl).elim
        · exact Or.inr (Or.inl rfl)
      | cons_cons _ h1 =>
        rcases List.sublist_singleton.mp h1 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
    rcases hcases with rfl | rfl | rfl
    · rw [List.isWeightedZeroSum_singleton] at hTwzs
      rcases hTwzs with ⟨a, ha, h0⟩
      rw [smul_eq_mul, mul_one] at h0
      exact zero_notMem_unitPowSet (h0 ▸ ha)
    · rw [List.isWeightedZeroSum_singleton] at hTwzs
      rcases hTwzs with ⟨a, ha, h0⟩
      rw [smul_eq_mul, mul_neg, neg_eq_zero] at h0
      exact zero_notMem_unitPowSet (((Units.mul_left_eq_zero g).mp h0) ▸ ha)
    · rw [List.isWeightedZeroSum_pair] at hTwzs
      rcases hTwzs with ⟨a, ha, b, hb, h0⟩
      rcases mem_unitPowSet_iff.mp ha with ⟨ua, rfl⟩
      rcases mem_unitPowSet_iff.mp hb with ⟨ub, rfl⟩
      have hge : (g : ZMod p) = ((ua * ub⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 := by
        have h1 : (ua : ZMod p) ^ 2 = (g : ZMod p) * (ub : ZMod p) ^ 2 := by
          linear_combination h0
        have h2 := congrArg (· * ((ub⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2) h1
        rw [← mul_pow, mul_assoc, ← mul_pow (ub : ZMod p), Units.mul_inv, one_pow, mul_one] at h2
        rw [← h2, Units.val_mul]
      exact hg ⟨ua * ub⁻¹, hge.symm⟩

/-- Classification of `Q_p`-extremal sequences for an odd prime `p`: a sequence `S` over `ZMod p`
is `Q_p`-extremal iff it has the form `[x₁, x₂]` with `x₁, x₂ ≠ 0` and `-x₂ * x₁⁻¹ ∉ Q_p`. -/
theorem isWeightedExtremal_unitPowSet_two_prime_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (S : List (ZMod p)) :
    Module.IsWeightedExtremal (ZMod p) (ZMod p) (unitPowSet p 2) S ↔
      ∃ x₁ x₂ : ZMod p, S = [x₁, x₂] ∧ x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ -x₂ * x₁⁻¹ ∉ unitPowSet p 2 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Module.isWeightedExtremal_iff, weightedDavenport_unitPowSet_two_prime hp hp2]
  constructor
  · rintro ⟨hlen, hno⟩
    rcases S with _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩ <;> simp at hlen
    have hx₁ : x₁ ≠ 0 := fun h ↦ by
      subst h
      exact hno (List.hasWeightedZeroSumSubseq_of_zero_mem (unitPowSet_nonempty p 2) (by simp))
    have hx₂ : x₂ ≠ 0 := fun h ↦ by
      subst h
      exact hno (List.hasWeightedZeroSumSubseq_of_zero_mem (unitPowSet_nonempty p 2) (by simp))
    refine ⟨x₁, x₂, rfl, hx₁, hx₂, fun hmem ↦ ?_⟩
    rcases mem_unitPowSet_iff.mp hmem with ⟨u, hu⟩
    refine hno ⟨[x₁, x₂], by simp, List.Sublist.refl _, ?_⟩
    rw [List.isWeightedZeroSum_pair]
    refine ⟨(u : ZMod p) ^ 2, ⟨u, rfl⟩, 1, one_mem_unitPowSet p 2, ?_⟩
    rw [smul_eq_mul, smul_eq_mul, one_mul, hu, mul_assoc, inv_mul_cancel₀ hx₁, mul_one,
      neg_add_cancel]
  · rintro ⟨x₁, x₂, rfl, hx₁, hx₂, hnot⟩
    refine ⟨rfl, ?_⟩
    rintro ⟨T, hTne, hTsub, hTwzs⟩
    have hcases : T = [x₁] ∨ T = [x₂] ∨ T = [x₁, x₂] := by
      cases hTsub with
      | cons _ h1 =>
        rcases List.sublist_singleton.mp h1 with rfl | rfl
        · exact (hTne rfl).elim
        · exact Or.inr (Or.inl rfl)
      | cons_cons _ h1 =>
        rcases List.sublist_singleton.mp h1 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
    rcases hcases with rfl | rfl | rfl
    · rw [List.isWeightedZeroSum_singleton] at hTwzs
      rcases hTwzs with ⟨a, ha, h0⟩
      rw [smul_eq_mul] at h0
      rcases mul_eq_zero.mp h0 with rfl | rfl
      · exact zero_notMem_unitPowSet ha
      · exact hx₁ rfl
    · rw [List.isWeightedZeroSum_singleton] at hTwzs
      rcases hTwzs with ⟨a, ha, h0⟩
      rw [smul_eq_mul] at h0
      rcases mul_eq_zero.mp h0 with rfl | rfl
      · exact zero_notMem_unitPowSet ha
      · exact hx₂ rfl
    · rw [List.isWeightedZeroSum_pair] at hTwzs
      rcases hTwzs with ⟨a, ha, b, hb, h0⟩
      rcases mem_unitPowSet_iff.mp ha with ⟨ua, rfl⟩
      rcases mem_unitPowSet_iff.mp hb with ⟨ub, rfl⟩
      have heq : -x₂ * x₁⁻¹ = ((ub⁻¹ * ua : (ZMod p)ˣ) : ZMod p) ^ 2 := by
        have h1 : (ub : ZMod p) ^ 2 * (-x₂) = (ua : ZMod p) ^ 2 * x₁ := by
          linear_combination -h0
        let invb : ZMod p := ((ub⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2
        calc
          -x₂ * x₁⁻¹ = (invb * ((ub : ZMod p) ^ 2 * (-x₂))) * x₁⁻¹ := by
            have hinv : invb * (ub : ZMod p) ^ 2 = 1 := by
              dsimp only [invb]
              rw [← mul_pow, Units.inv_mul, one_pow]
            rw [← mul_assoc, hinv, one_mul]
          _ = (invb * ((ua : ZMod p) ^ 2 * x₁)) * x₁⁻¹ := by rw [h1]
          _ = ((ub⁻¹ * ua : (ZMod p)ˣ) : ZMod p) ^ 2 * (x₁ * x₁⁻¹) := by
            dsimp only [invb]; rw [Units.val_mul, mul_pow]; ring
          _ = ((ub⁻¹ * ua : (ZMod p)ˣ) : ZMod p) ^ 2 := by rw [mul_inv_cancel₀ hx₁, mul_one]
      exact hnot ⟨ub⁻¹ * ua, heq.symm⟩

/-! ### 3. Concrete Non-Vacuity & Sharpness Witness -/

private lemma zmod5_unitPowSet_two_mem (u : (ZMod 5)ˣ) :
    (u : ZMod 5) ^ 2 = 1 ∨ (u : ZMod 5) ^ 2 = 4 := by
  have hsq : ∀ x : ZMod 5, x ≠ 0 → x ^ 2 = 1 ∨ x ^ 2 = 4 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact hsq u u.ne_zero

/-- Concrete witness for Adhikari–Gun–Rath's theorem at `p = 5`: `D_{Q_5}(5) = 3` and `[1, 3]` is
`Q_5`-extremal, while `p = 5` witnesses sharpness of `7 ≤ p` in three-coset coverage since
`0 ∉ Q_5 + Q_5 + Q_5`. -/
theorem five_unitPowSet_two_witness :
    Module.weightedDavenport (ZMod 5) (ZMod 5) (unitPowSet 5 2) = 3 ∧
      Module.IsWeightedExtremal (ZMod 5) (ZMod 5) (unitPowSet 5 2) [1, 3] ∧
      (0 : ZMod 5) ∉ unitPowSet 5 2 + unitPowSet 5 2 + unitPowSet 5 2 := by
  have hp5 : Nat.Prime 5 := by decide
  refine ⟨weightedDavenport_unitPowSet_two_prime hp5 (by decide), ?_, ?_⟩
  · rw [isWeightedExtremal_unitPowSet_two_prime_iff hp5 (by decide)]
    refine ⟨1, 3, rfl, by decide, by decide, ?_⟩
    rintro ⟨u, hu⟩
    have hval : -(3 : ZMod 5) * (1 : ZMod 5)⁻¹ = 2 := by
      rw [ZMod.inv_one, mul_one]; decide
    rw [hval] at hu
    rcases zmod5_unitPowSet_two_mem u with h | h <;> rw [h] at hu <;> exact absurd hu (by decide)
  · rintro ⟨s12, ⟨a, ha, b, hb, rfl⟩, c, hc, hsum⟩
    rcases mem_unitPowSet_iff.mp ha with ⟨ua, rfl⟩
    rcases mem_unitPowSet_iff.mp hb with ⟨ub, rfl⟩
    rcases mem_unitPowSet_iff.mp hc with ⟨uc, rfl⟩
    rcases zmod5_unitPowSet_two_mem ua with ha' | ha' <;>
      rcases zmod5_unitPowSet_two_mem ub with hb' | hb' <;>
      rcases zmod5_unitPowSet_two_mem uc with hc' | hc' <;>
      rw [ha', hb', hc'] at hsum <;> exact absurd hsum (by decide)

end ZMod

end
