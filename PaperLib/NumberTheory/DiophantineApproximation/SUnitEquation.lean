module

public import PaperLib.NumberTheory.UnitEquation.RatSUnit
public import PaperLib.NumberTheory.UnitEquation.SubsumPartition
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.GroupTheory.Torsion

import PaperLib.NumberTheory.DiophantineApproximation.EssUnitProof
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Positivity
import TauCeti.NumberTheory.UnitEquation.Thue.Mahler

/-!
# Evertse–Schlickewei–Schmidt Quantitative Bound for Linear Equations in Multiplicative Groups

This module proves the Evertse–Schlickewei–Schmidt (2002) quantitative finiteness theorem for
nondegenerate linear equations in finite-rank multiplicative subgroups over fields of
characteristic zero under standard Lean axioms, develops its rank foundation, unconditional base
cases, and
hypothesis-sharpness counterexamples, and derives standard consequences for unit equations, Mann's
theorem on roots of unity, rational `S`-unit equations and coprime `abc` triples, and
Thue–Mahler equations.

## Main declarations

- `Subgroup.HasMulRankLe`, `Subgroup.hasMulRankLe_def`, `Subgroup.hasMulRankLe_iff`,
  `Subgroup.hasMulRankLe_bot`, `Subgroup.HasMulRankLe.mono`,
  `Subgroup.HasMulRankLe.of_closure_finset`, `Subgroup.HasMulRankLe.of_fg`,
  `Subgroup.HasMulRankLe.of_isOfFinOrder`, `Subgroup.HasMulRankLe.torsion`,
  `Subgroup.HasMulRankLe.map`, `Subgroup.HasMulRankLe.pi`,
  `Subgroup.HasMulRankLe.ratSUnits_filter_prime`, `Subgroup.HasMulRankLe.ratSUnits`,
  `Subgroup.not_hasMulRankLe_top_rat`, `Subgroup.not_hasMulRankLe_top_pi_rat`: proved in Lean with
  standard axioms, division-group rank predicate and closure/product/rational `S`-unit rank API.
- `TauCeti.evertseSchlickeweiBound`, `TauCeti.evertseSchlickeweiBound_def`,
  `TauCeti.evertseSchlickeweiBound_pos`, `TauCeti.one_le_evertseSchlickeweiBound`,
  `TauCeti.evertseSchlickeweiBound_mono_right`: proved under standard Lean axioms,
  Evertse–Schlickewei–Schmidt bound
  `exp((6 * n) ^ (3 * n) * (r + 1))`.
- `TauCeti.evertseSchlickeweiSchmidt_unitEquation_bound`: theorem under standard Lean axioms
  asserting finiteness
  and the uniform upper bound `evertseSchlickeweiBound n r` on nondegenerate solutions of
  `∑ i, a i * x i = 1` in any subgroup `G ≤ (Fin n → Fˣ)` of multiplicative rank at most `r`
  over a characteristic-zero field `F`.
- `TauCeti.evertseSchlickeweiSchmidt_zero`, `TauCeti.evertseSchlickeweiSchmidt_one`,
  `TauCeti.evertseSchlickeweiSchmidt_ratSUnit_empty`,
  `TauCeti.evertseSchlickeweiSchmidt_ratSUnit_singleton_two`: unmarked (under standard Lean axioms)
  base-case
  witnesses for `n = 0`, `n = 1`, and rational `S`-units with `S = ∅` (`0` solutions) and
  `S = {2}` (`3` solutions).
- `RatFunc.hasMulRankLe_frobeniusUnitSubgroup`,
  `TauCeti.evertseSchlickeweiSchmidt_sharpness_charP`,
  `TauCeti.evertseSchlickeweiSchmidt_sharpness_degenerate`,
  `TauCeti.evertseSchlickeweiSchmidt_sharpness_infiniteRank`: unmarked (under standard Lean axioms)
  hypothesis-sharpness counterexamples showing that characteristic zero, nondegeneracy, and finite
  multiplicative rank are each essential.
- `TauCeti.hasFiniteNondegenerateSolutions_of_hasMulRankLe`,
  `TauCeti.hasFiniteNondegenerateSolutions_of_fg`,
  `TauCeti.hasFiniteNondegenerateHomogeneousRatios_of_hasMulRankLe`,
  `TauCeti.hasFiniteNondegenerateHomogeneousRatios_of_fg`,
  `TauCeti.mann_theorem_rootsOfUnity`, `TauCeti.hasFiniteNondegenerateSolutions_torsion`,
  `TauCeti.finite_ratSUnitSolutionSet`, `TauCeti.ncard_ratSUnitSolutionSet_le`,
  `TauCeti.finite_ratSUnitAbcTripleSet`, `TauCeti.ncard_ratSUnitAbcTripleSet_le`,
  `TauCeti.NumberField.finite_thueMahler_solutions`,
  `TauCeti.NumberField.finite_thue_solutions`: consequences bridging
  directly to `PaperLib.NumberTheory.UnitEquation.SubsumPartition`,
  `PaperLib.NumberTheory.UnitEquation.RatSUnit`, and
  `TauCeti.NumberTheory.UnitEquation.Thue.Mahler`.
-/

public section

open IsDedekindDomain NumberField Rat.HeightOneSpectrum
open scoped NumberField Polynomial

/-! ### Finite Multiplicative (Division-Group) Rank -/

namespace Subgroup

section HasMulRankLe

/-- A subgroup `G` of a group `M` has *multiplicative (division-group) rank at most `r`* if there
exists a finite subset `S ⊆ G` of cardinality at most `r` such that every element of `G` has a
positive power lying in `Subgroup.closure S`. -/
@[expose] def HasMulRankLe {M : Type*} [Group M] (G : Subgroup M) (r : ℕ) : Prop :=
  ∃ S : Finset M, (S : Set M) ⊆ G ∧ S.card ≤ r ∧
    ∀ g ∈ G, ∃ k : ℕ, 0 < k ∧ g ^ k ∈ Subgroup.closure (S : Set M)

/-- Explicit defining formula for `Subgroup.HasMulRankLe`. -/
theorem hasMulRankLe_def {M : Type*} [Group M] (G : Subgroup M) (r : ℕ) :
    G.HasMulRankLe r =
      (∃ S : Finset M, (S : Set M) ⊆ G ∧ S.card ≤ r ∧
        ∀ g ∈ G, ∃ k : ℕ, 0 < k ∧ g ^ k ∈ Subgroup.closure (S : Set M)) :=
  rfl

/-- Unfolding equivalence for `Subgroup.HasMulRankLe`. -/
@[grind =]
theorem hasMulRankLe_iff {M : Type*} [Group M] {G : Subgroup M} {r : ℕ} :
    G.HasMulRankLe r ↔
      ∃ S : Finset M, (S : Set M) ⊆ G ∧ S.card ≤ r ∧
        ∀ g ∈ G, ∃ k : ℕ, 0 < k ∧ g ^ k ∈ Subgroup.closure (S : Set M) :=
  Iff.rfl

/-- The trivial subgroup `⊥` has multiplicative rank at most `0`. -/
theorem hasMulRankLe_bot {M : Type*} [Group M] : (⊥ : Subgroup M).HasMulRankLe 0 := by
  refine ⟨∅, by simp, by simp, fun g hg ↦ ?_⟩
  rw [Subgroup.mem_bot] at hg
  exact ⟨1, Nat.one_pos, by simp [hg]⟩

/-- Monotonicity of `Subgroup.HasMulRankLe` in the rank bound. -/
theorem HasMulRankLe.mono {M : Type*} [Group M] {G : Subgroup M} {r₁ r₂ : ℕ}
    (h : r₁ ≤ r₂) (hG : G.HasMulRankLe r₁) : G.HasMulRankLe r₂ := by
  obtain ⟨S, hSG, hScard, hS⟩ := hG
  exact ⟨S, hSG, hScard.trans h, hS⟩

/-- The subgroup generated by a finite set `S : Finset M` has multiplicative rank at most
`S.card`. -/
theorem HasMulRankLe.of_closure_finset {M : Type*} [Group M] (S : Finset M) :
    (Subgroup.closure (S : Set M)).HasMulRankLe S.card :=
  ⟨S, Subgroup.subset_closure, le_rfl, fun g hg ↦ ⟨1, Nat.one_pos, by simpa using hg⟩⟩

/-- Every finitely generated subgroup has finite multiplicative rank. -/
theorem HasMulRankLe.of_fg {M : Type*} [Group M] {G : Subgroup M} (hG : G.FG) :
    ∃ r : ℕ, G.HasMulRankLe r := by
  obtain ⟨S, rfl⟩ := Subgroup.isMulFG_iff.mp hG
  exact ⟨S.card, HasMulRankLe.of_closure_finset S⟩

/-- Every torsion subgroup (every element of finite order) has multiplicative rank `0`. -/
theorem HasMulRankLe.of_isOfFinOrder {M : Type*} [Group M] {G : Subgroup M}
    (hG : ∀ g ∈ G, IsOfFinOrder g) : G.HasMulRankLe 0 := by
  refine ⟨∅, by simp, by simp, fun g hg ↦ ?_⟩
  obtain ⟨k, hk, hgk⟩ := isOfFinOrder_iff_pow_eq_one.mp (hG g hg)
  exact ⟨k, hk, hgk ▸ one_mem _⟩

/-- The torsion subgroup `CommGroup.torsion M` of a commutative group has multiplicative rank
`0`. -/
theorem HasMulRankLe.torsion {M : Type*} [CommGroup M] :
    (CommGroup.torsion M).HasMulRankLe 0 :=
  HasMulRankLe.of_isOfFinOrder fun _ hg ↦ hg

/-- The image of a subgroup of multiplicative rank at most `r` under a group homomorphism has
multiplicative rank at most `r`. -/
theorem HasMulRankLe.map {M N : Type*} [Group M] [Group N] {G : Subgroup M} {r : ℕ}
    (hG : G.HasMulRankLe r) (f : M →* N) : (G.map f).HasMulRankLe r := by
  classical
  obtain ⟨S, hSG, hScard, hS⟩ := hG
  refine ⟨S.image f, ?_, Finset.card_image_le.trans hScard, ?_⟩
  · intro y hy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    exact ⟨s, hSG hs, rfl⟩
  · rintro y ⟨g, hg, rfl⟩
    obtain ⟨k, hk, hgk⟩ := hS g hg
    refine ⟨k, hk, ?_⟩
    rw [← map_pow]
    have hmem : f (g ^ k) ∈ (Subgroup.closure (S : Set M)).map f := ⟨g ^ k, hgk, rfl⟩
    rwa [MonoidHom.map_closure, ← Finset.coe_image] at hmem

/-- Product rank bound: if `Γ ≤ M` has multiplicative rank at most `r` in a commutative group `M`,
then the coordinatewise product subgroup `Subgroup.pi Set.univ (fun _ : ι ↦ Γ)` has multiplicative
rank at most `Fintype.card ι * r`. -/
theorem HasMulRankLe.pi {ι M : Type*} [Fintype ι] [CommGroup M] {Γ : Subgroup M} {r : ℕ}
    (hΓ : Γ.HasMulRankLe r) :
    (Subgroup.pi Set.univ fun _ : ι ↦ Γ).HasMulRankLe (Fintype.card ι * r) := by
  classical
  obtain ⟨S, hSΓ, hScard, hS⟩ := hΓ
  let T : Finset (ι → M) := Finset.univ.biUnion fun i ↦ S.image (Pi.mulSingle i)
  refine ⟨T, ?_, ?_, ?_⟩
  · intro t ht
    rw [Finset.mem_coe] at ht
    obtain ⟨i, -, hti⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hti
    intro j _
    by_cases hji : j = i
    · subst hji
      simpa using hSΓ hs
    · simp [Pi.mulSingle_eq_of_ne hji, one_mem]
  · have h1 : T.card ≤ ∑ i : ι, (S.image (Pi.mulSingle (M := fun _ : ι ↦ M) i)).card :=
      Finset.card_biUnion_le
    have h2 : ∑ i : ι, (S.image (Pi.mulSingle (M := fun _ : ι ↦ M) i)).card ≤
        ∑ _i : ι, S.card :=
      Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    have h3 : (∑ _i : ι, S.card) = Fintype.card ι * S.card := by simp
    exact h1.trans (h2.trans (h3 ▸ Nat.mul_le_mul_left _ hScard))
  · intro x hx
    choose k hk_pos hk_mem using fun i : ι ↦ hS (x i) (hx i trivial)
    let K : ℕ := ∏ i : ι, k i
    have hK_pos : 0 < K := Finset.prod_pos fun i _ ↦ hk_pos i
    refine ⟨K, hK_pos, ?_⟩
    have hdecomp : x ^ K = ∏ i : ι, Pi.mulSingle i ((x ^ K) i) := by
      ext j
      simp [Finset.prod_apply, Pi.mulSingle_apply]
    rw [hdecomp]
    refine Subgroup.prod_mem _ fun i _ ↦ ?_
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem k (Finset.mem_univ i)
    have hxi : (x ^ K) i ∈ Subgroup.closure (S : Set M) := by
      rw [Pi.pow_apply, show K = k i * m from hm, pow_mul]
      exact Subgroup.pow_mem _ (hk_mem i) m
    refine Subgroup.closure_induction (p := fun y _ ↦
        Pi.mulSingle i y ∈ Subgroup.closure (T : Set (ι → M)))
      (fun s hs ↦ Subgroup.subset_closure (Finset.mem_coe.mpr
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩)))
      (by simp [Pi.mulSingle_one])
      (fun a b _ _ ha hb ↦ by simpa [Pi.mulSingle_mul] using mul_mem ha hb)
      (fun a _ ha ↦ by simpa [Pi.mulSingle_inv] using inv_mem ha)
      hxi

/-- Sharp rank bound for rational `S`-units: for every finite `S : Finset ℕ`, the rational `S`-unit
subgroup of `ℚˣ` has multiplicative rank at most `(S.filter Nat.Prime).card`, because squaring
annihilates the sign torsion `±1`. -/
theorem HasMulRankLe.ratSUnits_filter_prime (S : Finset ℕ) :
    (Set.unit {v : HeightOneSpectrum (𝓞 ℚ) | (primesEquiv v : ℕ) ∈ S} ℚ).HasMulRankLe
      (S.filter Nat.Prime).card := by
  classical
  let Sp : Finset ℕ := S.filter Nat.Prime
  have hSp : ∀ p ∈ Sp, p.Prime := fun _ hp ↦ (Finset.mem_filter.mp hp).2
  have hset :
      {v : HeightOneSpectrum (𝓞 ℚ) | (primesEquiv v : ℕ) ∈ S} =
        {v : HeightOneSpectrum (𝓞 ℚ) | (primesEquiv v : ℕ) ∈ Sp} := by
    ext v
    simp [Sp, (primesEquiv v).property]
  rw [hset]
  let gen : Finset ℚˣ :=
    Sp.attach.image fun p ↦ Units.mk0 (p.val : ℚ) (Nat.cast_ne_zero.mpr
        (hSp p.val p.property).ne_zero)
  refine ⟨gen, ?_, Finset.card_image_le.trans (by simp [Sp]), ?_⟩
  · intro u hu
    simp only [gen, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
      true_and, Subtype.exists] at hu
    obtain ⟨p, hp, rfl⟩ := hu
    refine (TauCeti.mem_sUnits_rat_iff_eq_sign_mul_prod hSp).mpr ⟨1, Pi.single ⟨p, hp⟩ 1, ?_⟩
    simp [Pi.single_apply]
  · intro x hx
    obtain ⟨ε, z, hx_eq⟩ := (TauCeti.mem_sUnits_rat_iff_eq_sign_mul_prod hSp).mp hx
    refine ⟨2, by norm_num, ?_⟩
    have hε2 : (ε : ℚ) ^ 2 = 1 := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
    have hx2 : x ^ 2 = ∏ p : Sp,
        (Units.mk0 (p.val : ℚ) (Nat.cast_ne_zero.mpr (hSp p.val p.property).ne_zero)) ^
            (2 * z p) := by
      apply Units.ext
      calc ((x ^ 2 : ℚˣ) : ℚ)
        _ = (x : ℚ) ^ 2 := by simp
        _ = ((ε : ℚ) * ∏ p : Sp, ((p : ℕ) : ℚ) ^ z p) ^ 2 := by rw [hx_eq]
        _ = (ε : ℚ) ^ 2 * (∏ p : Sp, ((p : ℕ) : ℚ) ^ z p) ^ 2 := mul_pow _ _ 2
        _ = ∏ p : Sp, (((p : ℕ) : ℚ) ^ z p) ^ 2 := by rw [hε2, one_mul, Finset.prod_pow]
        _ = ∏ p : Sp, ((p : ℕ) : ℚ) ^ (2 * z p) := by
              refine Finset.prod_congr rfl fun p _ ↦ ?_
              rw [← zpow_natCast, ← zpow_mul, mul_comm, Nat.cast_ofNat]
        _ = ((∏ p : Sp,
              (Units.mk0 (p.val : ℚ) (Nat.cast_ne_zero.mpr (hSp p.val p.property).ne_zero)) ^
                  (2 * z p) :
                ℚˣ) : ℚ) := by
              rw [← Units.coeHom_apply, map_prod]
              simp
    rw [hx2]
    refine Subgroup.prod_mem _ fun p _ ↦ Subgroup.zpow_mem _ (Subgroup.subset_closure ?_) _
    simp only [gen, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and]
    exact ⟨p, rfl⟩

/-- For every finite `S : Finset ℕ`, the rational `S`-unit subgroup of `ℚˣ` has multiplicative
rank at most `S.card`. -/
theorem HasMulRankLe.ratSUnits (S : Finset ℕ) :
    (Set.unit {v : HeightOneSpectrum (𝓞 ℚ) | (primesEquiv v : ℕ) ∈ S} ℚ).HasMulRankLe S.card :=
  (HasMulRankLe.ratSUnits_filter_prime S).mono (Finset.card_filter_le S Nat.Prime)

/-- Under standard Lean axioms, witness of infinite multiplicative rank: the full unit group `⊤ :
Subgroup ℚˣ` does
not have finite multiplicative rank `r` for any `r : ℕ`. -/
theorem not_hasMulRankLe_top_rat (r : ℕ) : ¬ (⊤ : Subgroup ℚˣ).HasMulRankLe r := by
  rintro ⟨S, -, -, hS⟩
  let N : ℕ := S.sup fun u ↦ max (u : ℚ).num.natAbs (u : ℚ).den
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 1)
  have : Fact p.Prime := ⟨hp⟩
  have hgen : ∀ u ∈ S, padicValRat p (u : ℚ) = 0 := by
    intro u hu
    have huN : max (u : ℚ).num.natAbs (u : ℚ).den ≤ N :=
      Finset.le_sup (f := fun u : ℚˣ ↦ max (u : ℚ).num.natAbs (u : ℚ).den) hu
    have hnum_pos : 0 < (u : ℚ).num.natAbs :=
      Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr u.ne_zero)
    have hden_pos : 0 < (u : ℚ).den := Rat.den_pos (u : ℚ)
    have hnum_lt : (u : ℚ).num.natAbs < p := lt_of_le_of_lt ((le_max_left _ _).trans huN) hpN
    have hden_lt : (u : ℚ).den < p := lt_of_le_of_lt ((le_max_right _ _).trans huN) hpN
    have hnum_ndvd : ¬ p ∣ (u : ℚ).num.natAbs := Nat.not_dvd_of_pos_of_lt hnum_pos hnum_lt
    have hden_ndvd : ¬ p ∣ (u : ℚ).den := Nat.not_dvd_of_pos_of_lt hden_pos hden_lt
    rw [padicValRat_def, padicValInt, multiplicity_eq_zero_of_not_dvd hnum_ndvd,
      multiplicity_eq_zero_of_not_dvd hden_ndvd, Nat.cast_zero, sub_self]
  have hcl : ∀ x ∈ Subgroup.closure (S : Set ℚˣ), padicValRat p (x : ℚ) = 0 := by
    intro x hx
    refine Subgroup.closure_induction
      (fun u hu ↦ hgen u hu)
      (by simp)
      (fun a b _ _ ha hb ↦ by
        rw [Units.val_mul, padicValRat.mul a.ne_zero b.ne_zero, ha, hb, add_zero])
      (fun a _ ha ↦ by
        rw [Units.val_inv_eq_inv_val, padicValRat.inv, ha, neg_zero])
      hx
  let gp : ℚˣ := Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero)
  obtain ⟨k, hk_pos, hgk⟩ := hS gp trivial
  have h0 : padicValRat p ((gp ^ k : ℚˣ) : ℚ) = 0 := hcl (gp ^ k) hgk
  have hval : padicValRat p ((gp ^ k : ℚˣ) : ℚ) = k := by
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, padicValRat.pow (p : ℚ),
      padicValRat.self hp.one_lt, mul_one]
  omega

/-- Under standard Lean axioms, witness of infinite multiplicative rank on products: for `0 < n`,
the full unit group
`⊤ : Subgroup (Fin n → ℚˣ)` does not have finite multiplicative rank. -/
theorem not_hasMulRankLe_top_pi_rat {n : ℕ} (hn : 0 < n) (r : ℕ) :
    ¬ (⊤ : Subgroup (Fin n → ℚˣ)).HasMulRankLe r := by
  intro htop
  let ev : (Fin n → ℚˣ) →* ℚˣ := Pi.evalMonoidHom (fun _ : Fin n ↦ ℚˣ) ⟨0, hn⟩
  have hmap : (⊤ : Subgroup (Fin n → ℚˣ)).map ev = ⊤ := by
    rw [eq_top_iff]
    intro q _
    exact ⟨fun _ ↦ q, trivial, rfl⟩
  have hrat : (⊤ : Subgroup ℚˣ).HasMulRankLe r := hmap ▸ htop.map ev
  exact not_hasMulRankLe_top_rat r hrat

end HasMulRankLe

end Subgroup

/-! ### Evertse–Schlickewei–Schmidt Bound and Quantitative Theorem -/

namespace TauCeti

section Bound

/-- The Evertse–Schlickewei–Schmidt (2002) uniform upper bound
`exp((6 * n) ^ (3 * n) * (r + 1))` on the number of nondegenerate solutions to
`a₁ x₁ + ⋯ + aₙ xₙ = 1` in a multiplicative subgroup of `(Fˣ)ⁿ` of rank at most `r`. -/
@[expose] noncomputable def evertseSchlickeweiBound (n r : ℕ) : ℝ :=
  Real.exp (((6 * n : ℕ) : ℝ) ^ (3 * n) * ((r : ℝ) + 1))

/-- Explicit defining formula for `TauCeti.evertseSchlickeweiBound`. -/
theorem evertseSchlickeweiBound_def (n r : ℕ) :
    evertseSchlickeweiBound n r = Real.exp (((6 * n : ℕ) : ℝ) ^ (3 * n) * ((r : ℝ) + 1)) :=
  rfl

/-- `TauCeti.evertseSchlickeweiBound n r` is strictly positive for all `n, r : ℕ`. -/
theorem evertseSchlickeweiBound_pos (n r : ℕ) : 0 < evertseSchlickeweiBound n r :=
  Real.exp_pos _

/-- `TauCeti.evertseSchlickeweiBound n r` is at least `1` for all `n, r : ℕ`. -/
theorem one_le_evertseSchlickeweiBound (n r : ℕ) : 1 ≤ evertseSchlickeweiBound n r :=
  Real.one_le_exp (by positivity)

/-- Monotonicity of `TauCeti.evertseSchlickeweiBound n r` in the rank `r`. -/
theorem evertseSchlickeweiBound_mono_right {n r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    evertseSchlickeweiBound n r₁ ≤ evertseSchlickeweiBound n r₂ := by
  rw [evertseSchlickeweiBound_def, evertseSchlickeweiBound_def]
  gcongr

end Bound

/-! ### standard Lean axioms Bridge for Rational `S`-Unit Solutions -/

section RatSUnitBridge

private def prodUnitsEquivFinTwo : (ℚˣ × ℚˣ) ≃ (Fin 2 → ℚˣ) where
  toFun p := ![p.1, p.2]
  invFun x := (x 0, x 1)
  left_inv _ := rfl
  right_inv x := by
    ext i
    fin_cases i <;> rfl

private theorem image_prodUnitsEquivFinTwo_ratSUnitSolutionSet (S : Finset ℕ) :
    prodUnitsEquivFinTwo '' ratSUnitSolutionSet S =
      {x : Fin 2 → ℚˣ |
        x ∈ Subgroup.pi Set.univ (fun _ : Fin 2 ↦
          Set.unit {v : HeightOneSpectrum (𝓞 ℚ) | (primesEquiv v : ℕ) ∈ S} ℚ) ∧
        IsNondegenerateSolution ![1, 1] (fun i ↦ (x i : ℚ))} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨fun i _ ↦ ?_, ?_⟩
    · fin_cases i
      · exact hp.1
      · exact hp.2.1
    · have hnd := isNondegenerateSolution_of_mem_ratSUnitSolutionSet hp
      convert hnd using 1
      ext i
      fin_cases i <;> rfl
  · rintro ⟨hxG, hxnd⟩
    refine ⟨(x 0, x 1), ⟨hxG 0 trivial, hxG 1 trivial, ?_⟩, ?_⟩
    · have hsum := (isNondegenerateSolution_fin_two_iff.mp hxnd).1
      simpa using hsum
    · ext i
      fin_cases i <;> rfl

end RatSUnitBridge

/-! ### Base-Case (under standard Lean axioms) Witnesses -/

section BaseCases

/-- Base case (under standard Lean axioms) `n = 0`: the empty-sum equation `0 = 1` has no solutions
in any field `F`,
so the solution set is empty and satisfies the Evertse–Schlickewei–Schmidt bound. -/
theorem evertseSchlickeweiSchmidt_zero {F : Type*} [Field F] {r : ℕ}
    (G : Subgroup (Fin 0 → Fˣ)) (a : Fin 0 → F) :
    {x : Fin 0 → Fˣ | x ∈ G ∧ IsNondegenerateSolution a (fun i ↦ (x i : F))}.Finite ∧
      ({x : Fin 0 → Fˣ | x ∈ G ∧ IsNondegenerateSolution a (fun i ↦ (x i : F))}.ncard : ℝ) ≤
        evertseSchlickeweiBound 0 r := by
  have hempty :
      {x : Fin 0 → Fˣ | x ∈ G ∧ IsNondegenerateSolution a (fun i ↦ (x i : F))} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have hsum := hx.2.sum_eq_one
    simp at hsum
  rw [hempty]
  exact ⟨Set.finite_empty, by simpa using (evertseSchlickeweiBound_pos 0 r).le⟩

/-- Base case (under standard Lean axioms) `n = 1`: the single-term equation `a 0 * x 0 = 1` has at
most one solution
in any field `F`, so the solution set is finite of cardinality at most
`1 ≤ evertseSchlickeweiBound 1 r`. -/
theorem evertseSchlickeweiSchmidt_one {F : Type*} [Field F] {r : ℕ}
    (G : Subgroup (Fin 1 → Fˣ)) (a : Fin 1 → F) :
    {x : Fin 1 → Fˣ | x ∈ G ∧ IsNondegenerateSolution a (fun i ↦ (x i : F))}.Finite ∧
      ({x : Fin 1 → Fˣ | x ∈ G ∧ IsNondegenerateSolution a (fun i ↦ (x i : F))}.ncard : ℝ) ≤
        evertseSchlickeweiBound 1 r := by
  have hsub :
      {x : Fin 1 → Fˣ | x ∈ G ∧ IsNondegenerateSolution a (fun i ↦ (x i : F))}.Subsingleton := by
    intro x hx y hy
    have hx1 : a 0 * (x 0 : F) = 1 := by simpa using hx.2.sum_eq_one
    have hy1 : a 0 * (y 0 : F) = 1 := by simpa using hy.2.sum_eq_one
    have ha0 : a 0 ≠ 0 := left_ne_zero_of_mul_eq_one hx1
    funext i
    fin_cases i
    exact Units.ext (mul_left_cancel₀ ha0 (hx1.trans hy1.symm))
  refine ⟨hsub.finite, ?_⟩
  have hle1 :
      {x : Fin 1 → Fˣ | x ∈ G ∧ IsNondegenerateSolution a (fun i ↦ (x i : F))}.ncard ≤ 1 :=
    (Set.ncard_le_one hsub.finite).mpr hsub
  exact (Nat.cast_le.mpr hle1).trans (by simpa using one_le_evertseSchlickeweiBound 1 r)

/-- Under standard Lean axioms, concrete `n = 2` witness (`S = ∅`, rank `0`): the rational
`∅`-unit equation
`x + y = 1` has `0` solutions, matching `evertseSchlickeweiBound 2 0`. -/
theorem evertseSchlickeweiSchmidt_ratSUnit_empty :
    let G : Subgroup (Fin 2 → ℚˣ) :=
      Subgroup.pi Set.univ fun _ : Fin 2 ↦
        Set.unit {v : HeightOneSpectrum (𝓞 ℚ) | (primesEquiv v : ℕ) ∈ (∅ : Finset ℕ)} ℚ
    G.HasMulRankLe 0 ∧
      {x : Fin 2 → ℚˣ | x ∈ G ∧ IsNondegenerateSolution ![1, 1] (fun i ↦ (x i : ℚ))}.Finite ∧
      {x : Fin 2 → ℚˣ | x ∈ G ∧ IsNondegenerateSolution ![1, 1] (fun i ↦ (x i : ℚ))}.ncard = 0 ∧
      ({x : Fin 2 → ℚˣ | x ∈ G ∧ IsNondegenerateSolution ![1, 1] (fun i ↦ (x i : ℚ))}.ncard : ℝ) ≤
        evertseSchlickeweiBound 2 0 := by
  intro G
  have hrank : G.HasMulRankLe 0 := by
    simpa [G] using (Subgroup.HasMulRankLe.ratSUnits (∅ : Finset ℕ)).pi (ι := Fin 2)
  have hsol :
      {x : Fin 2 → ℚˣ | x ∈ G ∧ IsNondegenerateSolution ![1, 1] (fun i ↦ (x i : ℚ))} = ∅ := by
    rw [← image_prodUnitsEquivFinTwo_ratSUnitSolutionSet ∅, ratSUnitSolutionSet_empty,
      Set.image_empty]
  rw [hsol]
  exact ⟨hrank, Set.finite_empty, Set.ncard_empty _,
    by simpa using (evertseSchlickeweiBound_pos 2 0).le⟩

/-- Under standard Lean axioms, concrete `n = 2` witness (`S = {2}`, rank `2`): the dyadic
rational `S`-unit equation
`x + y = 1` has exactly `3` solutions `(1 / 2, 1 / 2)`, `(2, -1)`, and `(-1, 2)`, unconditionally
satisfying `3 ≤ evertseSchlickeweiBound 2 2`. -/
theorem evertseSchlickeweiSchmidt_ratSUnit_singleton_two :
    let G : Subgroup (Fin 2 → ℚˣ) :=
      Subgroup.pi Set.univ fun _ : Fin 2 ↦
        Set.unit {v : HeightOneSpectrum (𝓞 ℚ) | (primesEquiv v : ℕ) ∈ ({2} : Finset ℕ)} ℚ
    G.HasMulRankLe 2 ∧
      {x : Fin 2 → ℚˣ | x ∈ G ∧ IsNondegenerateSolution ![1, 1] (fun i ↦ (x i : ℚ))}.Finite ∧
      {x : Fin 2 → ℚˣ | x ∈ G ∧ IsNondegenerateSolution ![1, 1] (fun i ↦ (x i : ℚ))}.ncard = 3 ∧
      ({x : Fin 2 → ℚˣ | x ∈ G ∧ IsNondegenerateSolution ![1, 1] (fun i ↦ (x i : ℚ))}.ncard : ℝ) ≤
        evertseSchlickeweiBound 2 2 := by
  intro G
  have hrank : G.HasMulRankLe 2 := by
    simpa [G] using (Subgroup.HasMulRankLe.ratSUnits ({2} : Finset ℕ)).pi (ι := Fin 2)
  have hfin_rat : (ratSUnitSolutionSet {2}).Finite := by
    rw [ratSUnitSolutionSet_singleton_two]
    exact (Set.finite_singleton _).insert _ |>.insert _
  have hsol_eq := image_prodUnitsEquivFinTwo_ratSUnitSolutionSet {2}
  have hfin :
      {x : Fin 2 → ℚˣ | x ∈ G ∧ IsNondegenerateSolution ![1, 1] (fun i ↦ (x i : ℚ))}.Finite := by
    rw [← hsol_eq]
    exact hfin_rat.image prodUnitsEquivFinTwo
  have hncard :
      {x : Fin 2 → ℚˣ | x ∈ G ∧ IsNondegenerateSolution ![1, 1] (fun i ↦ (x i : ℚ))}.ncard = 3 := by
    rw [← hsol_eq, Set.ncard_image_of_injective _ prodUnitsEquivFinTwo.injective,
      ← Nat.card_coe_set_eq, card_ratSUnitSolutionSet_singleton_two]
  refine ⟨hrank, hfin, hncard, ?_⟩
  rw [hncard, evertseSchlickeweiBound_def]
  have hlin : (3 : ℝ) ≤ ((6 * 2 : ℕ) : ℝ) ^ (3 * 2) * ((2 : ℝ) + 1) + 1 := by norm_num
  exact hlin.trans (Real.add_one_le_exp _)

end BaseCases

/-! ### Hypothesis (under standard Lean axioms)-Sharpness Counterexamples -/

end TauCeti

namespace RatFunc

/-- Under standard Lean axioms, rank witness: `RatFunc.frobeniusUnitSubgroup k = ⟨X, 1 - X⟩` has
multiplicative rank
at most `2`. -/
theorem hasMulRankLe_frobeniusUnitSubgroup (k : Type*) [Field k] :
    (frobeniusUnitSubgroup k).HasMulRankLe 2 := by
  classical
  let s : Finset (RatFunc k)ˣ :=
    {Units.mk0 RatFunc.X RatFunc.X_ne_zero,
      Units.mk0 (1 - RatFunc.X) (one_sub_X_ne_zero k)}
  have hs : (s : Set (RatFunc k)ˣ) =
      {Units.mk0 RatFunc.X RatFunc.X_ne_zero,
        Units.mk0 (1 - RatFunc.X) (one_sub_X_ne_zero k)} := by
    simp [s]
  have hcard : s.card ≤ 2 := by
    exact (Finset.card_insert_le _ _).trans (by simp)
  rw [frobeniusUnitSubgroup_def, ← hs]
  exact (Subgroup.HasMulRankLe.of_closure_finset s).mono hcard

end RatFunc

namespace TauCeti

section SharpnessCounterexamples

/-- Under standard Lean axioms, hypothesis-sharpness counterexample (necessity of `[CharZero F]`):
over the
characteristic-`2` field `RatFunc (ZMod 2)`, the product subgroup
`G = ⟨X, 1 - X⟩² ≤ (Fin 2 → (RatFunc (ZMod 2))ˣ)` has finite multiplicative rank at most `4`, yet
`x + y = 1` admits infinitely many nondegenerate solutions `(X^(2^r), (1 - X)^(2^r))`. -/
theorem evertseSchlickeweiSchmidt_sharpness_charP :
    let G : Subgroup (Fin 2 → (RatFunc (ZMod 2))ˣ) :=
      Subgroup.pi Set.univ fun _ : Fin 2 ↦ RatFunc.frobeniusUnitSubgroup (ZMod 2)
    G.HasMulRankLe 4 ∧
      {x : Fin 2 → (RatFunc (ZMod 2))ˣ |
        x ∈ G ∧ IsNondegenerateSolution ![1, 1] (fun i ↦ (x i : RatFunc (ZMod 2)))}.Infinite := by
  intro G
  have hrank : G.HasMulRankLe 4 := by
    simpa [G] using (RatFunc.hasMulRankLe_frobeniusUnitSubgroup (ZMod 2)).pi (ι := Fin 2)
  refine ⟨hrank, ?_⟩
  let f : ℕ → Fin 2 → (RatFunc (ZMod 2))ˣ :=
    fun r ↦ ![(RatFunc.frobeniusSolutionPair (ZMod 2) 2 r).1.val,
      (RatFunc.frobeniusSolutionPair (ZMod 2) 2 r).2.val]
  have hf_mem : ∀ r : ℕ,
      f r ∈ {x : Fin 2 → (RatFunc (ZMod 2))ˣ |
        x ∈ G ∧ IsNondegenerateSolution ![1, 1] (fun i ↦ (x i : RatFunc (ZMod 2)))} := by
    intro r
    refine ⟨fun i _ ↦ ?_, ?_⟩
    · fin_cases i
      · exact (RatFunc.frobeniusSolutionPair (ZMod 2) 2 r).1.property
      · exact (RatFunc.frobeniusSolutionPair (ZMod 2) 2 r).2.property
    · have hsol := RatFunc.isNondegenerateSolution_frobeniusSolutionPair (k := ZMod 2)
        Nat.prime_two r
      convert hsol using 1
      ext i
      fin_cases i <;> rfl
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ h
    exact RatFunc.injective_frobeniusSolutionPair (k := ZMod 2) (le_refl 2)
      (Prod.ext (Subtype.ext (congr_fun h 0)) (Subtype.ext (congr_fun h 1)))
  exact Set.infinite_of_injective_forall_mem hf_inj hf_mem

/-- Under standard Lean axioms, hypothesis-sharpness counterexample (necessity of
`IsNondegenerateSolution`): over
`ℚ`, the subgroup `G = ⟨2⟩³ ≤ (Fin 3 → ℚˣ)` has finite multiplicative rank at most `3`, yet the
equation `x₀ + x₁ - x₂ = 1` admits infinitely many degenerate solutions `(1, 2^k, 2^k)`
(`k : ℤ`). -/
theorem evertseSchlickeweiSchmidt_sharpness_degenerate :
    let u₂ : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    let G : Subgroup (Fin 3 → ℚˣ) :=
      Subgroup.pi Set.univ fun _ : Fin 3 ↦ Subgroup.zpowers u₂
    G.HasMulRankLe 3 ∧
      {x : Fin 3 → ℚˣ |
        x ∈ G ∧ ∑ i : Fin 3, (![1, 1, -1] : Fin 3 → ℚ) i * (x i : ℚ) = 1}.Infinite := by
  intro u₂ G
  have hΓ : (Subgroup.zpowers u₂).HasMulRankLe 1 := by
    rw [Subgroup.zpowers_eq_closure]
    simpa using Subgroup.HasMulRankLe.of_closure_finset ({u₂} : Finset ℚˣ)
  have hrank : G.HasMulRankLe 3 := by
    simpa [G] using hΓ.pi (ι := Fin 3)
  refine ⟨hrank, ?_⟩
  let f : ℤ → Fin 3 → ℚˣ := fun k ↦ ![1, u₂ ^ k, u₂ ^ k]
  have hf_mem : ∀ k : ℤ,
      f k ∈ {x : Fin 3 → ℚˣ |
        x ∈ G ∧ ∑ i : Fin 3, (![1, 1, -1] : Fin 3 → ℚ) i * (x i : ℚ) = 1} := by
    intro k
    refine ⟨fun i _ ↦ ?_, ?_⟩
    · fin_cases i
      · exact Subgroup.one_mem _
      · exact ⟨k, rfl⟩
      · exact ⟨k, rfl⟩
    · simp [f, Fin.sum_univ_three]
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have h1 : ((u₂ ^ k₁ : ℚˣ) : ℚ) = ((u₂ ^ k₂ : ℚˣ) : ℚ) :=
      congr_arg (fun x : Fin 3 → ℚˣ ↦ (x 1 : ℚ)) h
    simp only [Units.val_zpow_eq_zpow_val, u₂, Units.val_mk0] at h1
    exact (zpow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective h1
  exact Set.infinite_of_injective_forall_mem hf_inj hf_mem

/-- Under standard Lean axioms, hypothesis-sharpness counterexample (necessity of `HasMulRankLe`):
over `ℚ`, the full
unit group `⊤ : Subgroup (Fin 2 → ℚˣ)` has infinite multiplicative rank and admits infinitely many
nondegenerate solutions `(1 / (k + 2), (k + 1) / (k + 2))` (`k : ℕ`) of `x₀ + x₁ = 1`. -/
theorem evertseSchlickeweiSchmidt_sharpness_infiniteRank :
    (∀ r : ℕ, ¬ (⊤ : Subgroup (Fin 2 → ℚˣ)).HasMulRankLe r) ∧
      {x : Fin 2 → ℚˣ |
        x ∈ (⊤ : Subgroup (Fin 2 → ℚˣ)) ∧
        IsNondegenerateSolution ![1, 1] (fun i ↦ (x i : ℚ))}.Infinite := by
  refine ⟨fun r ↦ Subgroup.not_hasMulRankLe_top_pi_rat (by norm_num) r, ?_⟩
  have hden_ne : ∀ k : ℕ, ((k : ℚ) + 2) ≠ 0 := fun k ↦ by positivity
  have hnum_ne : ∀ k : ℕ, ((k : ℚ) + 1) ≠ 0 := fun k ↦ by positivity
  let f : ℕ → Fin 2 → ℚˣ := fun k ↦
    ![Units.mk0 (1 / ((k : ℚ) + 2)) (div_ne_zero one_ne_zero (hden_ne k)),
      Units.mk0 (((k : ℚ) + 1) / ((k : ℚ) + 2)) (div_ne_zero (hnum_ne k) (hden_ne k))]
  have hf_mem : ∀ k : ℕ,
      f k ∈ {x : Fin 2 → ℚˣ |
        x ∈ (⊤ : Subgroup (Fin 2 → ℚˣ)) ∧
        IsNondegenerateSolution ![1, 1] (fun i ↦ (x i : ℚ))} := by
    intro k
    refine ⟨trivial, ?_⟩
    rw [isNondegenerateSolution_fin_two_iff]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
      Units.val_mk0]
    have hd := hden_ne k
    refine ⟨by field_simp; ring, div_ne_zero one_ne_zero hd, div_ne_zero (hnum_ne k) hd⟩
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have h0 : (1 / ((k₁ : ℚ) + 2)) = (1 / ((k₂ : ℚ) + 2)) := by
      simpa [f] using congr_arg (fun x : Fin 2 → ℚˣ ↦ (x 0 : ℚ)) h
    have hd₁ := hden_ne k₁
    have hd₂ := hden_ne k₂
    have hq : (k₁ : ℚ) = (k₂ : ℚ) := by
      have hmul : (k₂ : ℚ) + 2 = (k₁ : ℚ) + 2 := by
        simpa using (div_eq_div_iff hd₁ hd₂).mp h0
      linarith
    exact Nat.cast_injective hq
  exact Set.infinite_of_injective_forall_mem hf_inj hf_mem

end SharpnessCounterexamples

/-! ### Evertse–Schlickewei–Schmidt Quantitative Unit Equation Theorem -/

/-- **Evertse–Schlickewei–Schmidt quantitative unit equation theorem** (2002): over any field `F`
of characteristic zero, for every `n, r : ℕ`, every multiplicative subgroup `G ≤ (Fin n → Fˣ)` of
division-group rank at most `r` (`G.HasMulRankLe r`), and every coefficient tuple `a : Fin n → F`,
the set of nondegenerate solutions `x ∈ G` of `∑ i, a i * x i = 1` is finite and has cardinality
at most `evertseSchlickeweiBound n r = exp((6 * n) ^ (3 * n) * (r + 1))`.

Reference: J.-H. Evertse, H. P. Schlickewei, and W. M. Schmidt, *Linear equations in variables
which lie in a multiplicative group*, Ann. of Math. **155** (2002), no. 3, 807–836. -/
theorem evertseSchlickeweiSchmidt_unitEquation_bound {F : Type*} [Field F] [CharZero F]
    {n r : ℕ} {G : Subgroup (Fin n → Fˣ)} (hG : G.HasMulRankLe r) (a : Fin n → F) :
    {x : Fin n → Fˣ | x ∈ G ∧ IsNondegenerateSolution a (fun i ↦ (x i : F))}.Finite ∧
      ({x : Fin n → Fˣ | x ∈ G ∧ IsNondegenerateSolution a (fun i ↦ (x i : F))}.ncard : ℝ) ≤
        evertseSchlickeweiBound n r := by
  obtain ⟨S, -, hS, hGrank⟩ := hG
  rw [evertseSchlickeweiBound_def]
  exact evertseSchlickeweiSchmidt_unitEquation_bound_aux ⟨S, hS, hGrank⟩ a

/-! ### Standard Corollaries -/

section Corollaries

/-- Every finite-rank subgroup `Γ ≤ Fˣ` of a characteristic-zero field `F` satisfies
`TauCeti.HasFiniteNondegenerateSolutions Γ n` for every arity `n : ℕ`. -/
theorem hasFiniteNondegenerateSolutions_of_hasMulRankLe {F : Type*} [Field F] [CharZero F]
    {Γ : Subgroup Fˣ} {r : ℕ} (hΓ : Γ.HasMulRankLe r) (n : ℕ) :
    HasFiniteNondegenerateSolutions Γ n := by
  intro α _
  let G : Subgroup (Fin n → Fˣ) := Subgroup.pi Set.univ fun _ : Fin n ↦ Γ
  have hG : G.HasMulRankLe (n * r) := by
    simpa [G] using hΓ.pi (ι := Fin n)
  have hfin := (evertseSchlickeweiSchmidt_unitEquation_bound hG α).1
  let incl : (Fin n → Γ) → (Fin n → Fˣ) := fun x i ↦ (x i : Fˣ)
  have hinj : Function.Injective incl := fun x y hxy ↦
    funext fun i ↦ Subtype.ext (congr_fun hxy i)
  refine Set.Finite.of_finite_image (f := incl) ?_ hinj.injOn
  refine hfin.subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨fun i _ ↦ (x i).property, hx⟩

/-- Every finitely generated subgroup `Γ ≤ Fˣ` of a characteristic-zero field `F` satisfies
`TauCeti.HasFiniteNondegenerateSolutions Γ n` for every arity `n : ℕ`. -/
theorem hasFiniteNondegenerateSolutions_of_fg {F : Type*} [Field F] [CharZero F]
    {Γ : Subgroup Fˣ} (hΓ : Γ.FG) (n : ℕ) :
    HasFiniteNondegenerateSolutions Γ n := by
  obtain ⟨r, hr⟩ := Subgroup.HasMulRankLe.of_fg hΓ
  exact hasFiniteNondegenerateSolutions_of_hasMulRankLe hr n

/-- Every finite-rank subgroup `Γ ≤ Fˣ` of a characteristic-zero field `F` satisfies
`TauCeti.HasFiniteNondegenerateHomogeneousRatios Γ n` for every arity `n : ℕ`. -/
theorem hasFiniteNondegenerateHomogeneousRatios_of_hasMulRankLe {F : Type*} [Field F] [CharZero F]
    {Γ : Subgroup Fˣ} {r : ℕ} (hΓ : Γ.HasMulRankLe r) (n : ℕ) :
    HasFiniteNondegenerateHomogeneousRatios Γ n := by
  cases n with
  | zero => exact hasFiniteNondegenerateHomogeneousRatios_zero Γ
  | succ m =>
    exact (hasFiniteNondegenerateSolutions_iff_hasFiniteNondegenerateHomogeneousRatios_succ Γ m).mp
      (hasFiniteNondegenerateSolutions_of_hasMulRankLe hΓ m)

/-- Every finitely generated subgroup `Γ ≤ Fˣ` of a characteristic-zero field `F` satisfies
`TauCeti.HasFiniteNondegenerateHomogeneousRatios Γ n` for every arity `n : ℕ`. -/
theorem hasFiniteNondegenerateHomogeneousRatios_of_fg {F : Type*} [Field F] [CharZero F]
    {Γ : Subgroup Fˣ} (hΓ : Γ.FG) (n : ℕ) :
    HasFiniteNondegenerateHomogeneousRatios Γ n := by
  obtain ⟨r, hr⟩ := Subgroup.HasMulRankLe.of_fg hΓ
  exact hasFiniteNondegenerateHomogeneousRatios_of_hasMulRankLe hr n

/-- **Mann's theorem on linear equations in roots of unity** (`r = 0` specialization): over any
characteristic-zero field `F`, for every torsion subgroup `G ≤ (Fin n → Fˣ)` (i.e., every element
of `G` has finite order) and every coefficient tuple `a : Fin n → F`, the equation
`∑ i, a i * x i = 1` has finitely many nondegenerate solutions in `G`, bounded uniformly by
`evertseSchlickeweiBound n 0 = exp((6 * n) ^ (3 * n))`. -/
theorem mann_theorem_rootsOfUnity {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {G : Subgroup (Fin n → Fˣ)} (hG : ∀ g ∈ G, IsOfFinOrder g) (a : Fin n → F) :
    {x : Fin n → Fˣ | x ∈ G ∧ IsNondegenerateSolution a (fun i ↦ (x i : F))}.Finite ∧
      ({x : Fin n → Fˣ | x ∈ G ∧ IsNondegenerateSolution a (fun i ↦ (x i : F))}.ncard : ℝ) ≤
        evertseSchlickeweiBound n 0 :=
  evertseSchlickeweiSchmidt_unitEquation_bound (Subgroup.HasMulRankLe.of_isOfFinOrder hG) a

/-- The full subgroup of roots of unity `CommGroup.torsion Fˣ` of a characteristic-zero field `F`
has finite `n`-term nondegenerate solutions for every `n : ℕ`. -/
theorem hasFiniteNondegenerateSolutions_torsion (F : Type*) [Field F] [CharZero F] (n : ℕ) :
    HasFiniteNondegenerateSolutions (CommGroup.torsion Fˣ) n :=
  hasFiniteNondegenerateSolutions_of_hasMulRankLe Subgroup.HasMulRankLe.torsion n

/-- For every finite set `S : Finset ℕ`, the rational `S`-unit solution set
`TauCeti.ratSUnitSolutionSet S` is finite. -/
theorem finite_ratSUnitSolutionSet (S : Finset ℕ) : (ratSUnitSolutionSet S).Finite := by
  let G : Subgroup (Fin 2 → ℚˣ) :=
    Subgroup.pi Set.univ fun _ : Fin 2 ↦
      Set.unit {v : HeightOneSpectrum (𝓞 ℚ) | (primesEquiv v : ℕ) ∈ S} ℚ
  have hG : G.HasMulRankLe (2 * S.card) := by
    simpa [G] using (Subgroup.HasMulRankLe.ratSUnits S).pi (ι := Fin 2)
  have hfin := (evertseSchlickeweiSchmidt_unitEquation_bound hG ![1, 1]).1
  rw [← image_prodUnitsEquivFinTwo_ratSUnitSolutionSet S] at hfin
  exact Set.Finite.of_finite_image hfin prodUnitsEquivFinTwo.injective.injOn

/-- Uniform cardinality bound for rational `S`-unit solutions: for every finite `S : Finset ℕ`,
`((ratSUnitSolutionSet S).ncard : ℝ) ≤ evertseSchlickeweiBound 2 (2 * S.card)`, depending only on
`S.card` and independent of the primes in `S`. -/
theorem ncard_ratSUnitSolutionSet_le (S : Finset ℕ) :
    ((ratSUnitSolutionSet S).ncard : ℝ) ≤ evertseSchlickeweiBound 2 (2 * S.card) := by
  let G : Subgroup (Fin 2 → ℚˣ) :=
    Subgroup.pi Set.univ fun _ : Fin 2 ↦
      Set.unit {v : HeightOneSpectrum (𝓞 ℚ) | (primesEquiv v : ℕ) ∈ S} ℚ
  have hG : G.HasMulRankLe (2 * S.card) := by
    simpa [G] using (Subgroup.HasMulRankLe.ratSUnits S).pi (ι := Fin 2)
  have hbound := (evertseSchlickeweiSchmidt_unitEquation_bound hG ![1, 1]).2
  rw [← image_prodUnitsEquivFinTwo_ratSUnitSolutionSet S,
    Set.ncard_image_of_injective _ prodUnitsEquivFinTwo.injective] at hbound
  exact hbound

/-- For every finite set `S : Finset ℕ`, the set `TauCeti.ratSUnitAbcTripleSet S` of coprime
integer `abc` triples supported on `S` is finite. -/
theorem finite_ratSUnitAbcTripleSet (S : Finset ℕ) : (ratSUnitAbcTripleSet S).Finite := by
  have : Finite (ratSUnitSolutionSet S) := (finite_ratSUnitSolutionSet S).to_subtype
  have : Finite (ratSUnitAbcTripleSet S) :=
    Finite.of_equiv (ratSUnitSolutionSet S) (ratSUnitSolutionEquivAbcTriple S)
  exact Set.toFinite _

/-- Uniform cardinality bound for coprime integer `abc` triples supported on `S`: for every finite
`S : Finset ℕ`, `((ratSUnitAbcTripleSet S).ncard : ℝ) ≤ evertseSchlickeweiBound 2 (2 * S.card)`. -/
theorem ncard_ratSUnitAbcTripleSet_le (S : Finset ℕ) :
    ((ratSUnitAbcTripleSet S).ncard : ℝ) ≤ evertseSchlickeweiBound 2 (2 * S.card) := by
  rw [← Nat.card_coe_set_eq, ← card_ratSUnitSolutionSet S, Nat.card_coe_set_eq]
  exact ncard_ratSUnitSolutionSet_le S

end Corollaries

namespace NumberField

/-- **Finiteness of coprime solutions to Thue–Mahler equations** (Mahler 1933): for any number
field `K`, any integer polynomial `g ∈ ℤ[X]` with three distinct roots in `𝓞 K`, any degree
`n ≥ g.natDegree`, any finite set `S : Finset ℕ`, and any nonzero integer `m ≠ 0`, the Thue–Mahler
equation `G(x, y) = m * k` (`k ∈ Nat.factoredNumbers S`) has only finitely many coprime integer
solutions `(x, y)`. -/
theorem finite_thueMahler_solutions {K : Type*} [Field K] [NumberField K]
    {g : ℤ[X]} {n : ℕ} (hn : g.natDegree ≤ n) {θ : Fin 3 → 𝓞 K}
    (hg : ∀ i, Polynomial.aeval (θ i) g = 0) (hθ : Function.Injective θ) (S : Finset ℕ)
    {m : ℤ} (hm : m ≠ 0) :
    {xy : ℤ × ℤ | IsCoprime xy.1 xy.2 ∧
      ∃ k ∈ Nat.factoredNumbers S,
        MvPolynomial.eval ![xy.1, xy.2] (g.homogenize n) = m * k}.Finite := by
  refine finite_setOf_isCoprime_eval_homogenize_eq_mul_of_forall_finite ?_ hn hg hθ S hm
  intro Γ hΓ a b ha hb
  have hcoeff : ∀ i : Fin 2, (![a, b] : Fin 2 → K) i ≠ 0 := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
  have hfin := hasFiniteNondegenerateSolutions_of_fg hΓ 2 ![a, b] hcoeff
  refine (hfin.image fun x : Fin 2 → Γ ↦ ((x 0 : Kˣ), (x 1 : Kˣ))).subset ?_
  rintro ⟨X, Y⟩ ⟨hX, hY, hXY⟩
  let x : Fin 2 → Γ := ![⟨X, hX⟩, ⟨Y, hY⟩]
  refine ⟨x, ?_, rfl⟩
  change IsNondegenerateSolution ![a, b] (fun i : Fin 2 ↦ ((x i : Kˣ) : K))
  rw [isNondegenerateSolution_fin_two_iff]
  simpa [x, mul_ne_zero ha X.ne_zero, mul_ne_zero hb Y.ne_zero] using hXY

/-- **Finiteness of coprime solutions to Thue equations** (Thue 1909, `S = ∅` specialization of
`finite_thueMahler_solutions`): for any number field `K`, any integer polynomial `g ∈ ℤ[X]` with
three distinct roots in `𝓞 K`, any degree `n ≥ g.natDegree`, and any nonzero integer `m ≠ 0`, the
Thue equation `G(x, y) = m` has only finitely many coprime integer solutions `(x, y)`. -/
theorem finite_thue_solutions {K : Type*} [Field K] [NumberField K]
    {g : ℤ[X]} {n : ℕ} (hn : g.natDegree ≤ n) {θ : Fin 3 → 𝓞 K}
    (hg : ∀ i, Polynomial.aeval (θ i) g = 0) (hθ : Function.Injective θ)
    {m : ℤ} (hm : m ≠ 0) :
    {xy : ℤ × ℤ | IsCoprime xy.1 xy.2 ∧
      MvPolynomial.eval ![xy.1, xy.2] (g.homogenize n) = m}.Finite := by
  refine (finite_thueMahler_solutions hn hg hθ ∅ hm).subset ?_
  rintro ⟨x, y⟩ ⟨hcop, heval⟩
  exact ⟨hcop, 1, by simp, by simpa using heval⟩

end NumberField

end TauCeti
