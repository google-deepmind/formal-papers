module

public import PaperLib.Algebra.GeneralisedGaussKuzmin.TailMixing

import PaperLib.Algebra.ContinuedFractions.BorelBernstein
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# Admissible Denominator Residue Pairs and Continuant Step Permutations

This module develops the finite modular state space and continuant step dynamics for regular
continued-fraction convergent denominators modulo `v ≥ 2`:

1. **Admissible denominator-pair space and fiber multiplicities**: defines `admissibleModPairs v`
   (`G_v`), its cardinality `admissibleModPairCard v` (`k(v)`), and the marginal fiber
   multiplicity `admissibleModFiberCard v u` (`m(u, v)`), proving fiber partition identities,
   lower bounds `1 ≤ m(u, v) ≤ v` and `v + 1 ≤ k(v)`, `m(1, v) = v`, and exact `v = 2`
   evaluations.
2. **Continuant step permutation and uniform five-step transitivity**: constructs the bijection
   `continuantModStep v a` (`τ_{v, a}`) on `G_v` with explicit inverse, proves that consecutive
   convergent denominator residues `(q_{n-1}(x) mod v, q_n(x) mod v)` lie in `G_v` and evolve via
   `continuantModStep` on `[0, 1)`, and establishes uniform five-step transitivity over digits in
   `{1, …, v}` for all `v ≥ 2`.

## Main declarations

- `GenContFract.admissibleModPairs`, `GenContFract.admissibleModPairCard`,
  `GenContFract.admissibleModFiberCard`, `GenContFract.continuantModStep`: admissible residue-pair
  space `G_v`, total cardinality `k(v)`, marginal fiber multiplicity `m(u, v)`, and continuant
  step permutation `τ_{v, a}`.
- `GenContFract.one_le_admissibleModFiberCard`, `GenContFract.admissibleModFiberCard_le`,
  `GenContFract.sum_admissibleModFiberCard_eq`, `GenContFract.admissibleModFiberCard_one`,
  `GenContFract.add_one_le_admissibleModPairCard`, `GenContFract.convDenModPair`,
  `GenContFract.convDenModPair_succ`, `GenContFract.exists_five_step_continuantModStep`:
  arithmetic bounds, denominator residue evolution, and uniform five-step transitivity on `G_v`.

## References

* Lorenz Frühwirth, Manuel Hauke, *On the metric upper density of Birkhoff sums for irrational
  rotations*, arXiv:2303.15992 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set

namespace GenContFract

section AdmissibleModPairs

/-- The admissible residue-pair set `G_v = {(u₁, u₂) ∈ (Fin v)² | gcd(u₁, u₂, v) = 1}` modulo
`v`. -/
def admissibleModPairs (v : ℕ) : Finset (Fin v × Fin v) :=
  Finset.univ.filter fun p ↦ Nat.gcd (Nat.gcd p.1.val p.2.val) v = 1

/-- Definitional formula for `GenContFract.admissibleModPairs`. -/
theorem admissibleModPairs_def (v : ℕ) :
    admissibleModPairs v =
      Finset.univ.filter fun p ↦ Nat.gcd (Nat.gcd p.1.val p.2.val) v = 1 := by rfl

@[simp, grind =]
theorem mem_admissibleModPairs_iff {v : ℕ} {p : Fin v × Fin v} :
    p ∈ admissibleModPairs v ↔ Nat.gcd (Nat.gcd p.1.val p.2.val) v = 1 := by
  simp [admissibleModPairs_def]

/-- Cardinality `k(v) = |G_v|` of the admissible residue-pair set modulo `v`. -/
def admissibleModPairCard (v : ℕ) : ℕ := (admissibleModPairs v).card

/-- Definitional formula for `GenContFract.admissibleModPairCard`. -/
theorem admissibleModPairCard_def (v : ℕ) :
    admissibleModPairCard v = (admissibleModPairs v).card := by rfl

@[simp, grind =]
theorem card_admissibleModPairs (v : ℕ) :
    (admissibleModPairs v).card = admissibleModPairCard v := by rfl

theorem fintypeCard_admissibleModPairs (v : ℕ) :
    Fintype.card {p : Fin v × Fin v // p ∈ admissibleModPairs v} = admissibleModPairCard v := by
  exact (Fintype.card_coe (admissibleModPairs v)).trans (card_admissibleModPairs v)

/-- Marginal fiber multiplicity
`m(u, v) = |{u₁ ∈ {0, …, v - 1} | gcd(u₁, u mod v, v) = 1}|`. -/
def admissibleModFiberCard (v u : ℕ) : ℕ :=
  ((Finset.range v).filter fun u₁ ↦ Nat.gcd (Nat.gcd u₁ (u % v)) v = 1).card

/-- Definitional formula for `GenContFract.admissibleModFiberCard`. -/
theorem admissibleModFiberCard_def (v u : ℕ) :
    admissibleModFiberCard v u =
      ((Finset.range v).filter fun u₁ ↦ Nat.gcd (Nat.gcd u₁ (u % v)) v = 1).card := by rfl

@[simp, grind =]
theorem admissibleModFiberCard_mod (v u : ℕ) :
    admissibleModFiberCard v (u % v) = admissibleModFiberCard v u := by
  simp [admissibleModFiberCard_def]

/-- For `u < v`, `admissibleModFiberCard v u` counts `u₁ < v` with `gcd(u₁, u, v) = 1`. -/
theorem admissibleModFiberCard_eq_of_lt {v u : ℕ} (hu : u < v) :
    admissibleModFiberCard v u =
      ((Finset.range v).filter fun u₁ ↦ Nat.gcd (Nat.gcd u₁ u) v = 1).card := by
  rw [admissibleModFiberCard_def, Nat.mod_eq_of_lt hu]

/-- The second-coordinate fiber of `admissibleModPairs v` over `u : Fin v` has cardinality
`admissibleModFiberCard v u.val`. -/
theorem card_filter_snd_admissibleModPairs {v : ℕ} (u : Fin v) :
    ((admissibleModPairs v).filter fun p ↦ p.2 = u).card = admissibleModFiberCard v u.val := by
  rw [admissibleModFiberCard_eq_of_lt u.isLt]
  refine Finset.card_bij (fun p _ ↦ p.1.val) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, mem_admissibleModPairs_iff] at hp
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨p.1.isLt, hp.2 ▸ hp.1⟩
  · intro p₁ hp₁ p₂ hp₂ hval
    simp only [Finset.mem_filter] at hp₁ hp₂
    exact Prod.ext (Fin.ext hval) (hp₁.2.trans hp₂.2.symm)
  · intro u₁ hu₁
    simp only [Finset.mem_filter, Finset.mem_range] at hu₁
    refine ⟨(⟨u₁, hu₁.1⟩, u), ?_, rfl⟩
    simp [hu₁.2]

/-- Upper bound `m(u, v) ≤ v` for all `v, u : ℕ`. -/
theorem admissibleModFiberCard_le (v u : ℕ) : admissibleModFiberCard v u ≤ v := by
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range v)

/-- Lower bound `1 ≤ m(u, v)` for every `v ≥ 2` and `u : ℕ`. -/
theorem one_le_admissibleModFiberCard {v : ℕ} (hv : 2 ≤ v) (u : ℕ) :
    1 ≤ admissibleModFiberCard v u := by
  rw [admissibleModFiberCard_def]
  refine Finset.one_le_card.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
  simp

/-- Exact fiber partition identity `∑_{u < v} m(u, v) = k(v)`. -/
theorem sum_admissibleModFiberCard_eq (v : ℕ) :
    ∑ u ∈ Finset.range v, admissibleModFiberCard v u = admissibleModPairCard v := by
  have hpart : (admissibleModPairs v).card =
      ∑ u : Fin v, ((admissibleModPairs v).filter fun p ↦ p.2 = u).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
  rw [admissibleModPairCard_def, hpart,
    Finset.sum_congr rfl fun u _ ↦ card_filter_snd_admissibleModPairs u,
    ← Fin.sum_univ_eq_sum_range (fun u ↦ admissibleModFiberCard v u) v]

/-- At `u = 1` (`v ≥ 2`), every residue `u₁ ∈ {0, …, v - 1}` is admissible: `m(1, v) = v`. -/
theorem admissibleModFiberCard_one {v : ℕ} (hv : 2 ≤ v) :
    admissibleModFiberCard v 1 = v := by
  rw [admissibleModFiberCard_eq_of_lt (by omega : 1 < v),
    Finset.filter_true_of_mem fun u₁ _ ↦ by simp, Finset.card_range]

/-- Lower bound `v + 1 ≤ k(v)` for all `v ≥ 2`. -/
theorem add_one_le_admissibleModPairCard {v : ℕ} (hv : 2 ≤ v) :
    v + 1 ≤ admissibleModPairCard v := by
  rw [← sum_admissibleModFiberCard_eq]
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  calc v + 1 = admissibleModFiberCard v 1 + 1 := by rw [admissibleModFiberCard_one hv]
    _ ≤ admissibleModFiberCard v 0 + admissibleModFiberCard v 1 := by
        linarith [one_le_admissibleModFiberCard hv 0]
    _ = ∑ u ∈ ({0, 1} : Finset ℕ), admissibleModFiberCard v u := by simp
    _ ≤ ∑ u ∈ Finset.range v, admissibleModFiberCard v u :=
        Finset.sum_le_sum_of_subset hsub

/-- Strict lower bound `v < k(v)` for all `v ≥ 2`. -/
theorem lt_admissibleModPairCard {v : ℕ} (hv : 2 ≤ v) : v < admissibleModPairCard v := by
  exact Nat.lt_of_succ_le (add_one_le_admissibleModPairCard hv)

/-- Positivity `0 < k(v)` for all `v ≥ 2`. -/
theorem admissibleModPairCard_pos {v : ℕ} (hv : 2 ≤ v) : 0 < admissibleModPairCard v := by
  exact Nat.zero_lt_of_lt (lt_admissibleModPairCard hv)

@[simp, grind =]
theorem admissibleModPairCard_two : admissibleModPairCard 2 = 3 := by decide

@[simp, grind =]
theorem admissibleModFiberCard_two_zero : admissibleModFiberCard 2 0 = 1 := by decide

@[simp, grind =]
theorem admissibleModFiberCard_two_one : admissibleModFiberCard 2 1 = 2 := by decide

end AdmissibleModPairs

/-! ### 2. Continuant Step Permutation and Uniform Five-Step Transitivity -/

section ContinuantModStep

private lemma toNat_emod_lt {v : ℕ} (hv : 0 < v) (z : ℤ) :
    (z % (v : ℤ)).toNat < v := by
  have hvz : (0 : ℤ) < v := Nat.cast_pos.mpr hv
  have hnn : 0 ≤ z % (v : ℤ) := Int.emod_nonneg z hvz.ne'
  have hlt : z % (v : ℤ) < v := Int.emod_lt_of_pos z hvz
  omega

private lemma natCast_toNat_emod {v : ℕ} (hv : 0 < v) (z : ℤ) :
    (((z % (v : ℤ)).toNat : ℕ) : ℤ) = z % (v : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg z (Nat.cast_pos.mpr hv).ne')

private lemma gcd_three_step {v : ℕ} (hv : 0 < v) (a : ℤ) (u₁ u₂ : ℕ) :
    Nat.gcd (Nat.gcd u₂ ((a * (u₂ : ℤ) + (u₁ : ℤ)) % (v : ℤ)).toNat) v =
      Nat.gcd (Nat.gcd u₁ u₂) v := by
  set w : ℕ := ((a * (u₂ : ℤ) + (u₁ : ℤ)) % (v : ℤ)).toNat
  have hwz : (w : ℤ) = (a * (u₂ : ℤ) + (u₁ : ℤ)) % (v : ℤ) := natCast_toNat_emod hv _
  have hdiv : a * (u₂ : ℤ) + (u₁ : ℤ) = (v : ℤ) * ((a * (u₂ : ℤ) + (u₁ : ℤ)) / (v : ℤ)) + w := by
    rw [hwz]; exact (Int.mul_ediv_add_emod (a * (u₂ : ℤ) + (u₁ : ℤ)) (v : ℤ)).symm
  refine Nat.dvd_antisymm ?_ ?_
  · rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
    set g := Nat.gcd (Nat.gcd u₂ w) v
    have hg_u₂ : (g : ℤ) ∣ u₂ := Int.natCast_dvd_natCast.mpr
      ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
    have hg_w : (g : ℤ) ∣ w := Int.natCast_dvd_natCast.mpr
      ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
    have hg_v : (g : ℤ) ∣ v := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hg_sum : (g : ℤ) ∣ a * (u₂ : ℤ) + (u₁ : ℤ) := by
      rw [hdiv]; exact dvd_add (hg_v.mul_right _) hg_w
    have hg_u₁ : (g : ℤ) ∣ u₁ := (dvd_add_right (hg_u₂.mul_left a)).mp hg_sum
    exact ⟨⟨Int.natCast_dvd_natCast.mp hg_u₁,
      (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)⟩, Nat.gcd_dvd_right _ _⟩
  · rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
    set g := Nat.gcd (Nat.gcd u₁ u₂) v
    have hg_u₁ : (g : ℤ) ∣ u₁ := Int.natCast_dvd_natCast.mpr
      ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
    have hg_u₂ : (g : ℤ) ∣ u₂ := Int.natCast_dvd_natCast.mpr
      ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
    have hg_v : (g : ℤ) ∣ v := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hg_w : (g : ℤ) ∣ w := by
      have hsum : (g : ℤ) ∣ a * (u₂ : ℤ) + (u₁ : ℤ) := dvd_add (hg_u₂.mul_left a) hg_u₁
      rw [hdiv] at hsum
      exact (dvd_add_right (hg_v.mul_right _)).mp hsum
    exact ⟨⟨(Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _),
      Int.natCast_dvd_natCast.mp hg_w⟩, Nat.gcd_dvd_right _ _⟩

/-- The continuant step permutation `τ_{v, a} : G_v ≃ G_v` sending
`(u₁, u₂) ↦ (u₂, (a * u₂ + u₁) mod v)` with inverse `(w₁, w₂) ↦ ((w₂ - a * w₁) mod v, w₁)`. -/
def continuantModStep (v : ℕ) (a : ℤ) :
    {p : Fin v × Fin v // p ∈ admissibleModPairs v} ≃
      {p : Fin v × Fin v // p ∈ admissibleModPairs v} where
  toFun g :=
    ⟨(g.val.2, ⟨((a * (g.val.2.val : ℤ) + (g.val.1.val : ℤ)) % (v : ℤ)).toNat,
        toNat_emod_lt g.val.1.pos _⟩),
      by
        rw [mem_admissibleModPairs_iff, gcd_three_step g.val.1.pos a]
        exact mem_admissibleModPairs_iff.mp g.property⟩
  invFun g :=
    ⟨(⟨(((g.val.2.val : ℤ) - a * (g.val.1.val : ℤ)) % (v : ℤ)).toNat,
        toNat_emod_lt g.val.1.pos _⟩, g.val.1),
      by
        have hv : 0 < v := g.val.1.pos
        set u₁ := (((g.val.2.val : ℤ) - a * (g.val.1.val : ℤ)) % (v : ℤ)).toNat
        have hback : ((a * (g.val.1.val : ℤ) + (u₁ : ℤ)) % (v : ℤ)).toNat = g.val.2.val := by
          have hu₁ : (u₁ : ℤ) = ((g.val.2.val : ℤ) - a * (g.val.1.val : ℤ)) % (v : ℤ) :=
            natCast_toNat_emod hv _
          have hmod : (a * (g.val.1.val : ℤ) + (u₁ : ℤ)) % (v : ℤ) = g.val.2.val := by
            rw [hu₁, Int.add_emod, Int.emod_emod, ← Int.add_emod,
              show a * (g.val.1.val : ℤ) + ((g.val.2.val : ℤ) - a * (g.val.1.val : ℤ)) = g.val.2.val
                by ring,
              Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr g.val.2.isLt)]
          rw [hmod, Int.toNat_natCast]
        rw [mem_admissibleModPairs_iff, ← gcd_three_step hv a u₁ g.val.1.val, hback]
        exact mem_admissibleModPairs_iff.mp g.property⟩
  left_inv g := by
    refine Subtype.ext (Prod.ext (Fin.ext ?_) rfl)
    have hv : 0 < v := g.val.1.pos
    have hw : ((((a * (g.val.2.val : ℤ) + (g.val.1.val : ℤ)) % (v : ℤ)).toNat : ℕ) : ℤ) =
        (a * (g.val.2.val : ℤ) + (g.val.1.val : ℤ)) % (v : ℤ) := natCast_toNat_emod hv _
    dsimp only
    rw [hw, Int.sub_emod, Int.emod_emod, ← Int.sub_emod,
      show a * (g.val.2.val : ℤ) + (g.val.1.val : ℤ) - a * (g.val.2.val : ℤ) = g.val.1.val by ring,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr g.val.1.isLt), Int.toNat_natCast]
  right_inv g := by
    refine Subtype.ext (Prod.ext rfl (Fin.ext ?_))
    have hv : 0 < v := g.val.1.pos
    have hw : (((((g.val.2.val : ℤ) - a * (g.val.1.val : ℤ)) % (v : ℤ)).toNat : ℕ) : ℤ) =
        ((g.val.2.val : ℤ) - a * (g.val.1.val : ℤ)) % (v : ℤ) := natCast_toNat_emod hv _
    dsimp only
    rw [hw, Int.add_emod, Int.emod_emod, ← Int.add_emod,
      show a * (g.val.1.val : ℤ) + ((g.val.2.val : ℤ) - a * (g.val.1.val : ℤ)) =
          g.val.2.val by ring,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr g.val.2.isLt), Int.toNat_natCast]

@[simp, grind =]
theorem continuantModStep_fst (v : ℕ) (a : ℤ)
    (g : {p : Fin v × Fin v // p ∈ admissibleModPairs v}) :
    (continuantModStep v a g).val.1 = g.val.2 := by rfl

@[simp, grind =]
theorem continuantModStep_snd_val (v : ℕ) (a : ℤ)
    (g : {p : Fin v × Fin v // p ∈ admissibleModPairs v}) :
    (continuantModStep v a g).val.2.val =
      ((a * (g.val.2.val : ℤ) + (g.val.1.val : ℤ)) % (v : ℤ)).toNat := by rfl

@[simp, grind =]
theorem continuantModStep_symm_fst_val (v : ℕ) (a : ℤ)
    (g : {p : Fin v × Fin v // p ∈ admissibleModPairs v}) :
    ((continuantModStep v a).symm g).val.1.val =
      (((g.val.2.val : ℤ) - a * (g.val.1.val : ℤ)) % (v : ℤ)).toNat := by rfl

@[simp, grind =]
theorem continuantModStep_symm_snd (v : ℕ) (a : ℤ)
    (g : {p : Fin v × Fin v // p ∈ admissibleModPairs v}) :
    ((continuantModStep v a).symm g).val.2 = g.val.1 := by rfl

/-- Coordinate formula for `GenContFract.continuantModStep`. -/
theorem continuantModStep_def (v : ℕ) (a : ℤ)
    (g : {p : Fin v × Fin v // p ∈ admissibleModPairs v}) :
    (continuantModStep v a g).val.1 = g.val.2 ∧
      (continuantModStep v a g).val.2.val =
        ((a * (g.val.2.val : ℤ) + (g.val.1.val : ℤ)) % (v : ℤ)).toNat := by
  exact ⟨rfl, rfl⟩

/-- Periodicity of `continuantModStep` in `a` modulo `v`. -/
theorem continuantModStep_emod (v : ℕ) (a : ℤ) :
    continuantModStep v (a % (v : ℤ)) = continuantModStep v a := by
  ext g : 1; apply Subtype.ext; apply Prod.ext; · rfl
  · apply Fin.ext
    simp only [continuantModStep_snd_val]
    congr 1
    rw [Int.add_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]

private lemma gcd_convDenPred_convDen (x : ℝ) :
    ∀ n : ℕ, Nat.gcd (Dynamics.convDenPred x n) (Dynamics.convDen x n) = 1
  | 0 => by simp
  | n + 1 => by
    rw [Dynamics.convDenPred_succ, Dynamics.convDen_succ_eq]
    have h := gcd_convDenPred_convDen x n
    rw [Nat.gcd_comm] at h
    rw [Nat.gcd_comm, add_comm (Dynamics.cfPartQuotNat x (n + 1) * Dynamics.convDen x n),
      mul_comm (Dynamics.cfPartQuotNat x (n + 1)), Nat.gcd_comm, Nat.gcd_add_mul_left_right]
    exact h

private lemma gcd_mod_pair_eq_one {v a b : ℕ} (hcop : Nat.gcd a b = 1) :
    Nat.gcd (Nat.gcd (a % v) (b % v)) v = 1 := by
  refine Nat.dvd_one.mp ?_
  set d := Nat.gcd (Nat.gcd (a % v) (b % v)) v
  have hd_am : d ∣ a % v := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hd_bm : d ∣ b % v := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hd_v : d ∣ v := Nat.gcd_dvd_right _ _
  have hd_a : d ∣ a := by
    rw [← Nat.div_add_mod a v]; exact dvd_add (hd_v.mul_right _) hd_am
  have hd_b : d ∣ b := by
    rw [← Nat.div_add_mod b v]; exact dvd_add (hd_v.mul_right _) hd_bm
  exact hcop ▸ Nat.dvd_gcd hd_a hd_b

/-- For every `v ≥ 2`, `x : ℝ`, and `n ≥ 1`, the consecutive convergent-denominator residue pair
`(q_{n - 1}(x) mod v, q_n(x) mod v)` lies in `admissibleModPairs v`. -/
theorem convDenModPair_mem_admissibleModPairs {v : ℕ} (hv : 2 ≤ v) (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (⟨Dynamics.convDen x (n - 1) % v, Nat.mod_lt _ (by omega)⟩,
      ⟨Dynamics.convDen x n % v, Nat.mod_lt _ (by omega)⟩) ∈ admissibleModPairs v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [mem_admissibleModPairs_iff, Nat.add_sub_cancel]
  simpa using gcd_mod_pair_eq_one (v := v) (gcd_convDenPred_convDen x (k + 1))

/-- Bundled residue-pair state `(q_{n - 1}(x) mod v, q_n(x) mod v) ∈ G_v` for all `n : ℕ`
(with `(0, 1)` at `n = 0` via `Dynamics.convDenPred`). -/
noncomputable def convDenModPair {v : ℕ} (hv : 2 ≤ v) (x : ℝ) (n : ℕ) :
    {p : Fin v × Fin v // p ∈ admissibleModPairs v} :=
  ⟨(⟨Dynamics.convDenPred x n % v, Nat.mod_lt _ (by omega)⟩,
    ⟨Dynamics.convDen x n % v, Nat.mod_lt _ (by omega)⟩),
    mem_admissibleModPairs_iff.mpr (gcd_mod_pair_eq_one (gcd_convDenPred_convDen x n))⟩

/-- Definitional formula for `GenContFract.convDenModPair`. -/
theorem convDenModPair_def {v : ℕ} (hv : 2 ≤ v) (x : ℝ) (n : ℕ) :
    (convDenModPair hv x n).val =
      (⟨Dynamics.convDenPred x n % v, Nat.mod_lt _ (by omega)⟩,
        ⟨Dynamics.convDen x n % v, Nat.mod_lt _ (by omega)⟩) := by rfl

@[simp, grind =]
theorem convDenModPair_zero {v : ℕ} (hv : 2 ≤ v) (x : ℝ) :
    (convDenModPair hv x 0).val = (⟨0, by omega⟩, ⟨1, by omega⟩) := by
  simp [convDenModPair_def, Nat.mod_eq_of_lt hv]

/-- For `n ≥ 1`, `convDenModPair hv x n` has coordinates
`(Dynamics.convDen x (n - 1) % v, Dynamics.convDen x n % v)`. -/
theorem convDenModPair_of_pos {v : ℕ} (hv : 2 ≤ v) (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (convDenModPair hv x n).val =
      (⟨Dynamics.convDen x (n - 1) % v, Nat.mod_lt _ (by omega)⟩,
        ⟨Dynamics.convDen x n % v, Nat.mod_lt _ (by omega)⟩) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [convDenModPair_def]

/-- One-step evolution of `convDenModPair` on `[0, 1)` via `continuantModStep` and `cfDigit`. -/
theorem convDenModPair_succ {v : ℕ} (hv : 2 ≤ v) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    convDenModPair hv x (n + 1) =
      continuantModStep v (cfDigit x (n + 1) : ℤ) (convDenModPair hv x n) := by
  apply Subtype.ext; apply Prod.ext
  · simp [convDenModPair_def]
  · apply Fin.ext
    simp only [convDenModPair_def, continuantModStep_snd_val]
    rw [Dynamics.convDen_succ_eq, ← cfDigit_eq_cfPartQuotNat hx n]
    have hcast : (((cfDigit x (n + 1) : ℤ) * ((Dynamics.convDen x n % v : ℕ) : ℤ) +
          ((Dynamics.convDenPred x n % v : ℕ) : ℤ)) % (v : ℤ)) =
        (((cfDigit x (n + 1) * Dynamics.convDen x n + Dynamics.convDenPred x n) % v : ℕ) : ℤ) := by
      rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_emod]
      push_cast
      rw [Int.add_emod, Int.mul_emod, Int.emod_emod (Dynamics.convDen x n : ℤ),
        ← Int.mul_emod, Int.emod_emod (Dynamics.convDenPred x n : ℤ), ← Int.add_emod]
    rw [hcast, Int.toNat_natCast]

/-- Borel measurability of `x ↦ Dynamics.convDen x k` for all `k : ℕ`. -/
theorem measurable_convDen (k : ℕ) : Measurable (fun x : ℝ ↦ Dynamics.convDen x k) := by
  have hgd : Measurable (fun x : ℝ ↦ (gaussDigit x).toNat) := by
    have h2 : (fun x : ℝ ↦ (gaussDigit x).toNat) = fun x ↦ Int.toNat ⌊1 / x⌋ := by
      ext x; rw [gaussDigit_eq_floor_inv, one_div]
    rw [h2]
    exact (Measurable.of_discrete (f := Int.toNat)).comp
      ((measurable_const.div measurable_id).floor)
  induction k using Nat.strong_induction_on with | ind k ih =>
    rcases k with _ | _ | r
    · have h0 : (fun x : ℝ ↦ Dynamics.convDen x 0) = fun _ ↦ 1 :=
        funext Dynamics.convDen_zero
      rw [h0]; exact measurable_const
    · have h1 : (fun x : ℝ ↦ Dynamics.convDen x 1) = fun x ↦ (gaussDigit (Int.fract x)).toNat := by
        ext x; rw [Dynamics.convDen_one, Dynamics.cfPartQuotNat_succ, Function.iterate_zero_apply]
      rw [h1]; exact hgd.comp measurable_fract
    · have h2 : (fun x : ℝ ↦ Dynamics.convDen x (r + 2)) =
          fun x ↦ (gaussDigit (gaussMap^[r + 1] (Int.fract x))).toNat *
            Dynamics.convDen x (r + 1) + Dynamics.convDen x r := by
        ext x; rw [Dynamics.convDen_add_two, Dynamics.cfPartQuotNat_succ]
      rw [h2]
      exact ((hgd.comp ((measurable_gaussMap.iterate (r + 1)).comp measurable_fract)).mul
        (ih (r + 1) (by omega))).add (ih r (by omega))

/-- Borel measurability of `x ↦ convDenModPair hv x n` for all `n : ℕ`. -/
theorem measurable_convDenModPair {v : ℕ} (hv : 2 ≤ v) (n : ℕ) :
    Measurable (fun x : ℝ ↦ convDenModPair hv x n) := by
  rcases n with _ | k
  · have h0 : (fun x : ℝ ↦ convDenModPair hv x 0) = fun _ ↦ convDenModPair hv 0 0 := by
      ext x : 1; apply Subtype.ext; simp [convDenModPair_zero]
    rw [h0]; exact measurable_const
  · let mkPair : ℕ × ℕ → {p : Fin v × Fin v // p ∈ admissibleModPairs v} := fun ab ↦
      if h : (⟨ab.1 % v, Nat.mod_lt _ (by omega)⟩,
          ⟨ab.2 % v, Nat.mod_lt _ (by omega)⟩) ∈ admissibleModPairs v
      then ⟨(⟨ab.1 % v, Nat.mod_lt _ (by omega)⟩, ⟨ab.2 % v, Nat.mod_lt _ (by omega)⟩), h⟩
      else convDenModPair hv 0 0
    have heq : (fun x : ℝ ↦ convDenModPair hv x (k + 1)) =
        fun x ↦ mkPair (Dynamics.convDen x k, Dynamics.convDen x (k + 1)) := by
      ext x : 1; apply Subtype.ext
      dsimp only [mkPair]
      have hmem : (⟨Dynamics.convDen x k % v, Nat.mod_lt _ (by omega)⟩,
          ⟨Dynamics.convDen x (k + 1) % v, Nat.mod_lt _ (by omega)⟩) ∈ admissibleModPairs v :=
        convDenModPair_mem_admissibleModPairs hv x (Nat.succ_pos k)
      rw [dite_eq_left hmem]
      rfl
    rw [heq]
    exact (Measurable.of_discrete (f := mkPair)).comp
      ((measurable_convDen k).prodMk (measurable_convDen (k + 1)))

/-- Iterated skew-product step along the Gauss orbit `(g, x) ↦ (g_p(g, x), T^p x)`. -/
noncomputable def skewModStep {v : ℕ} (hv : 2 ≤ v) (p : ℕ)
    (g : {p : Fin v × Fin v // p ∈ admissibleModPairs v}) (x : ℝ) :
    {p : Fin v × Fin v // p ∈ admissibleModPairs v} :=
  match p with
  | 0 => g
  | k + 1 => skewModStep hv k (continuantModStep v (cfDigit x 1 : ℤ) g) (gaussMap x)

/-- Definitional base case `skewModStep hv 0 g x = g`. -/
@[simp, grind =]
theorem skewModStep_zero {v : ℕ} (hv : 2 ≤ v)
    (g : {p : Fin v × Fin v // p ∈ admissibleModPairs v}) (x : ℝ) :
    skewModStep hv 0 g x = g := by rfl

/-- Left-step recursion for `GenContFract.skewModStep`. -/
theorem skewModStep_succ_left {v : ℕ} (hv : 2 ≤ v) (p : ℕ)
    (g : {p : Fin v × Fin v // p ∈ admissibleModPairs v}) (x : ℝ) :
    skewModStep hv (p + 1) g x =
      skewModStep hv p (continuantModStep v (cfDigit x 1 : ℤ) g) (gaussMap x) := by rfl

/-- Right-step recursion for `GenContFract.skewModStep`. -/
theorem skewModStep_succ_right {v : ℕ} (hv : 2 ≤ v) (p : ℕ)
    (g : {p : Fin v × Fin v // p ∈ admissibleModPairs v}) (x : ℝ) :
    skewModStep hv (p + 1) g x =
      continuantModStep v (cfDigit x (p + 1) : ℤ) (skewModStep hv p g x) := by
  induction p generalizing g x with
  | zero => simp [skewModStep]
  | succ p ih => rw [skewModStep_succ_left, ih, skewModStep_succ_left, cfDigit_gaussMap]

/-- Cocycle compatibility of `skewModStep` with `convDenModPair` along `gaussMap^[m]` on `[0, 1)`.
-/
theorem skewModStep_convDenModPair {v : ℕ} (hv : 2 ≤ v)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (m p : ℕ) :
    skewModStep hv p (convDenModPair hv x m) (gaussMap^[m] x) =
      convDenModPair hv x (m + p) := by
  induction p with
  | zero => simp [skewModStep]
  | succ p ih =>
    rw [skewModStep_succ_right, ih, ← Nat.add_assoc, convDenModPair_succ hv hx (m + p),
      cfDigit_succ, cfDigit_succ, ← Function.iterate_add_apply gaussMap p m, Nat.add_comm p m]

/-- Borel measurability of `x ↦ skewModStep hv p g x`. -/
theorem measurable_skewModStep {v : ℕ} (hv : 2 ≤ v) (p : ℕ)
    (g : {p : Fin v × Fin v // p ∈ admissibleModPairs v}) :
    Measurable (fun x : ℝ ↦ skewModStep hv p g x) := by
  let G := {p : Fin v × Fin v // p ∈ admissibleModPairs v}
  induction p generalizing g with
  | zero =>
    have h0 : (fun x : ℝ ↦ skewModStep hv 0 g x) = fun _ ↦ g := rfl
    rw [h0]; exact measurable_const
  | succ p ih =>
    have heq : (fun x : ℝ ↦ skewModStep hv (p + 1) g x) =
        fun x ↦ continuantModStep v (cfDigit x (p + 1) : ℤ) (skewModStep hv p g x) :=
      funext fun x ↦ skewModStep_succ_right hv p g x
    rw [heq]
    exact (Measurable.of_discrete (f := fun xy : ℕ × G ↦ continuantModStep v (xy.1 : ℤ) xy.2)).comp
      ((measurable_cfDigit (p + 1)).prodMk (ih g))

private lemma exists_coprime_step_forward {v : ℕ} (hv : 2 ≤ v) {w₁ w₂ : ℕ}
    (hgcd : Nat.gcd (Nat.gcd w₁ w₂) v = 1) :
    ∃ d ∈ Finset.Icc 1 v, Nat.Coprime ((d * w₂ + w₁) % v) v := by
  let d₀ : ℕ := ∏ p ∈ v.primeFactors.filter (fun p ↦ ¬ p ∣ w₁), p
  have hcop₀ : Nat.Coprime (d₀ * w₂ + w₁) v := by
    rw [Nat.Coprime]
    by_contra hne
    obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hp_sum : p ∣ d₀ * w₂ + w₁ := hp_dvd.trans (Nat.gcd_dvd_left _ _)
    have hp_v : p ∣ v := hp_dvd.trans (Nat.gcd_dvd_right _ _)
    have hp_pf : p ∈ v.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_v, by omega⟩
    by_cases hpw₁ : p ∣ w₁
    · have hp_prod : p ∣ d₀ * w₂ := (Nat.dvd_add_iff_left hpw₁).mpr hp_sum
      rcases hp.dvd_mul.mp hp_prod with hpd₀ | hpw₂
      · have hprod_dvd : ∀ s : Finset ℕ, p ∣ ∏ q ∈ s, q → ∃ q ∈ s, p ∣ q := by
          intro s; induction s using Finset.induction_on with
          | empty => simp only [Finset.prod_empty, Nat.dvd_one]; exact fun h ↦ absurd h hp.ne_one
          | insert a s has ih =>
            rw [Finset.prod_insert has]; intro h
            rcases hp.dvd_mul.mp h with hpa | hps
            · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
            · obtain ⟨q, hqs, hpq⟩ := ih hps; exact ⟨q, Finset.mem_insert_of_mem hqs, hpq⟩
        obtain ⟨q, hq_mem, hpq⟩ := hprod_dvd _ hpd₀
        rw [Finset.mem_filter] at hq_mem
        have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp
          (Nat.prime_of_mem_primeFactors hq_mem.1)).mp hpq
        exact hq_mem.2 (hqp ▸ hpw₁)
      · exact hp.not_dvd_one (hgcd ▸ Nat.dvd_gcd (Nat.dvd_gcd hpw₁ hpw₂) hp_v)
    · have hpd₀ : p ∣ d₀ := Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨hp_pf, hpw₁⟩)
      exact hpw₁ ((Nat.dvd_add_right (dvd_mul_of_dvd_left hpd₀ w₂)).mp hp_sum)
  set d : ℕ := if d₀ % v = 0 then v else d₀ % v
  have hd_mem : d ∈ Finset.Icc 1 v := by
    rw [Finset.mem_Icc]
    dsimp only [d]; split_ifs with h0
    · omega
    · exact ⟨Nat.pos_of_ne_zero h0, (Nat.mod_lt _ (by omega)).le⟩
  have hd_mod : (d * w₂ + w₁) % v = (d₀ * w₂ + w₁) % v := by
    have hdm : d % v = d₀ % v := by
      dsimp only [d]; split_ifs with h0
      · rw [Nat.mod_self, h0]
      · exact Nat.mod_mod _ _
    rw [Nat.add_mod, Nat.mul_mod, hdm, ← Nat.mul_mod, ← Nat.add_mod]
  refine ⟨d, hd_mem, ?_⟩
  rw [Nat.Coprime, hd_mod, ← Nat.gcd_rec v, Nat.gcd_comm]
  exact hcop₀

private lemma exists_coprime_step_backward {v : ℕ} (hv : 2 ≤ v)
    (h : {p : Fin v × Fin v // p ∈ admissibleModPairs v}) :
    ∃ d₅ ∈ Finset.Icc 1 v,
      Nat.Coprime (((continuantModStep v (d₅ : ℤ)).symm h).val.1.val) v := by
  have hgcd' : Nat.gcd (Nat.gcd h.val.2.val h.val.1.val) v = 1 := by
    rw [Nat.gcd_comm h.val.2.val]; exact mem_admissibleModPairs_iff.mp h.property
  obtain ⟨c, hc_mem, hc_cop⟩ := exists_coprime_step_forward hv hgcd'
  rw [Finset.mem_Icc] at hc_mem
  set d₅ : ℕ := if c = v then v else v - c
  have hd₅_mem : d₅ ∈ Finset.Icc 1 v := by
    rw [Finset.mem_Icc]; dsimp only [d₅]; split_ifs <;> omega
  refine ⟨d₅, hd₅_mem, ?_⟩
  have heq : (((h.val.2.val : ℤ) - (d₅ : ℤ) * (h.val.1.val : ℤ)) % (v : ℤ)).toNat =
      (c * h.val.1.val + h.val.2.val) % v := by
    have hmod_int : ((h.val.2.val : ℤ) - (d₅ : ℤ) * (h.val.1.val : ℤ)) % (v : ℤ) =
        (((c * h.val.1.val + h.val.2.val) % v : ℕ) : ℤ) := by
      rw [Int.natCast_emod]
      push_cast
      have hcd : (-(d₅ : ℤ)) % (v : ℤ) = (c : ℤ) % (v : ℤ) := by
        dsimp only [d₅]; split_ifs with hcv
        · subst hcv; simp
        · rw [Nat.cast_sub hc_mem.2, show -((v : ℤ) - (c : ℤ)) = (c : ℤ) - (v : ℤ) by ring,
            Int.sub_emod_right]
      rw [sub_eq_add_neg, add_comm (h.val.2.val : ℤ),
        show -((d₅ : ℤ) * (h.val.1.val : ℤ)) = (-(d₅ : ℤ)) * (h.val.1.val : ℤ) by ring,
        Int.add_emod, Int.mul_emod, hcd, ← Int.mul_emod, ← Int.add_emod]
    rw [hmod_int, Int.toNat_natCast]
  simpa only [continuantModStep_symm_fst_val, heq] using hc_cop

private lemma exists_nat_Icc_cast_zmod {v : ℕ} (hv : 2 ≤ v) (z : ZMod v) :
    ∃ d ∈ Finset.Icc 1 v, (d : ZMod v) = z := by
  have : NeZero v := ⟨by omega⟩
  set d : ℕ := if z.val = 0 then v else z.val
  refine ⟨d, ?_, ?_⟩
  · rw [Finset.mem_Icc]; dsimp only [d]; split_ifs with h0
    · omega
    · exact ⟨Nat.pos_of_ne_zero h0, (ZMod.val_lt z).le⟩
  · dsimp only [d]; split_ifs with h0
    · rw [ZMod.natCast_self, (ZMod.val_eq_zero z).mp h0]
    · exact ZMod.natCast_zmod_val z

private lemma zmod_cast_toNat_emod {v : ℕ} (hv : 2 ≤ v) (z : ℤ) :
    ((((z % (v : ℤ)).toNat : ℕ) : ZMod v)) = (z : ZMod v) := by
  have h1 : (((z % (v : ℤ)).toNat : ℕ) : ℤ) = z % (v : ℤ) := natCast_toNat_emod (by omega) z
  have h2 := congrArg (Int.cast : ℤ → ZMod v) h1
  simpa only [Int.cast_natCast, ZMod.intCast_mod] using h2

private lemma fin_eq_of_zmod_cast_eq {v : ℕ} (hv : 2 ≤ v) {a b : Fin v}
    (h : (a.val : ZMod v) = (b.val : ZMod v)) : a = b := by
  have : NeZero v := ⟨by omega⟩
  apply Fin.ext
  have hval := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at hval

/-- **Uniform five-step transitivity on `G_v`**: for every `v ≥ 2` and every pair of states
`g, h ∈ admissibleModPairs v`, there exist five digits `d₁, d₂, d₃, d₄, d₅ ∈ {1, …, v}` carrying
`g` to `h` under `continuantModStep`. -/
theorem exists_five_step_continuantModStep {v : ℕ} (hv : 2 ≤ v)
    (g h : {p : Fin v × Fin v // p ∈ admissibleModPairs v}) :
    ∃ d₁ ∈ Finset.Icc 1 v, ∃ d₂ ∈ Finset.Icc 1 v, ∃ d₃ ∈ Finset.Icc 1 v,
      ∃ d₄ ∈ Finset.Icc 1 v, ∃ d₅ ∈ Finset.Icc 1 v,
      continuantModStep v d₅ (continuantModStep v d₄ (continuantModStep v d₃
        (continuantModStep v d₂ (continuantModStep v d₁ g)))) = h := by
  have : NeZero v := ⟨by omega⟩
  obtain ⟨d₁, hd₁_mem, hd₁_cop⟩ :=
    exists_coprime_step_forward hv (mem_admissibleModPairs_iff.mp g.property)
  set g₁ := continuantModStep v d₁ g
  have hy₁_val : g₁.val.2.val = (d₁ * g.val.2.val + g.val.1.val) % v := by
    simp only [g₁, continuantModStep_snd_val]
    rw [show (d₁ : ℤ) * (g.val.2.val : ℤ) + (g.val.1.val : ℤ) =
        ((d₁ * g.val.2.val + g.val.1.val : ℕ) : ℤ) by push_cast; ring,
      ← Int.natCast_emod, Int.toNat_natCast]
  have hy₁_cop : Nat.Coprime g₁.val.2.val v := hy₁_val ▸ hd₁_cop
  obtain ⟨d₅, hd₅_mem, hx₁_cop⟩ := exists_coprime_step_backward hv h
  set h₄ := (continuantModStep v d₅).symm h
  let uy : (ZMod v)ˣ := ZMod.unitOfCoprime g₁.val.2.val hy₁_cop
  let ux : (ZMod v)ˣ := ZMod.unitOfCoprime h₄.val.1.val hx₁_cop
  obtain ⟨d₂, hd₂_mem, hd₂_eq⟩ :=
    exists_nat_Icc_cast_zmod hv ((1 - (g.val.2.val : ZMod v)) * ↑uy⁻¹)
  obtain ⟨d₃, hd₃_mem, hd₃_eq⟩ :=
    exists_nat_Icc_cast_zmod hv ((h₄.val.1.val : ZMod v) - (g₁.val.2.val : ZMod v))
  obtain ⟨d₄, hd₄_mem, hd₄_eq⟩ :=
    exists_nat_Icc_cast_zmod hv (((h.val.1.val : ZMod v) - 1) * ↑ux⁻¹)
  set g₂ := continuantModStep v d₂ g₁
  have hg₂_snd : g₂.val.2 = ⟨1, by omega⟩ := by
    apply fin_eq_of_zmod_cast_eq hv
    rw [continuantModStep_snd_val, zmod_cast_toNat_emod hv]
    push_cast
    rw [hd₂_eq, continuantModStep_fst]
    have huy : (uy : ZMod v) = (g₁.val.2.val : ZMod v) := ZMod.coe_unitOfCoprime _ _
    rw [mul_assoc, ← huy, Units.inv_mul, mul_one, sub_add_cancel]
  set g₃ := continuantModStep v d₃ g₂
  have hg₃_fst : g₃.val.1 = ⟨1, by omega⟩ := by rw [continuantModStep_fst, hg₂_snd]
  have hg₃_snd : g₃.val.2 = h₄.val.1 := by
    apply fin_eq_of_zmod_cast_eq hv
    rw [continuantModStep_snd_val, zmod_cast_toNat_emod hv]
    push_cast
    rw [hg₂_snd, continuantModStep_fst, hd₃_eq]
    simp
  set g₄ := continuantModStep v d₄ g₃
  have hg₄_eq : g₄ = h₄ := by
    apply Subtype.ext; apply Prod.ext
    · rw [continuantModStep_fst, hg₃_snd]
    · rw [continuantModStep_symm_snd]
      apply fin_eq_of_zmod_cast_eq hv
      rw [continuantModStep_snd_val, zmod_cast_toNat_emod hv]
      push_cast
      rw [hg₃_snd, hg₃_fst, hd₄_eq]
      have hux : (ux : ZMod v) = (h₄.val.1.val : ZMod v) := ZMod.coe_unitOfCoprime _ _
      rw [mul_assoc, ← hux, Units.inv_mul, mul_one]
      simp
  refine ⟨d₁, hd₁_mem, d₂, hd₂_mem, d₃, hd₃_mem, d₄, hd₄_mem, d₅, hd₅_mem, ?_⟩
  change continuantModStep v d₅ g₄ = h
  rw [hg₄_eq, Equiv.apply_symm_apply]

end ContinuantModStep

end GenContFract
