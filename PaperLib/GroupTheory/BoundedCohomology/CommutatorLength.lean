module

public import PaperLib.GroupTheory.BoundedCohomology.Quasimorphism
public import PaperLib.GroupTheory.Commutator.CommutatorLength

import Mathlib.Analysis.Subadditive
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Perm.Fin

/-!
# Commutator Length, Stable Commutator Length, and Odd-Power Collection

Commutator length and stable commutator length on the derived subgroup `[G, G]` (re-exported from
`PaperLib.GroupTheory.Commutator.CommutatorLength`), Fekete convergence, functoriality, and
universal odd-power commutator collection with homogeneous quasimorphism bounds.

## Main declarations

- `Group.mem_commutator_iff_exists_list_commutator`, `Group.commutatorElementSubgroup`,
  `Group.mapCommutator`, `Group.tendsto_stableCommutatorLength` (building on
  `Group.conjCommutator`, `Group.commutatorLength`, `Group.stableCommutatorLength`, and
  `Group.commutatorMap` from `PaperLib.GroupTheory.Commutator.CommutatorLength`).
- `Group.oddPowCollect`, `Group.oddPowCollect_spec`,
  `Group.stableCommutatorLength_le_of_odd_pow_bound`,
  `Group.commutatorLength_commutatorElementSubgroup_odd_pow_le`,
  `Group.stableCommutatorLength_commutatorElementSubgroup_le`.
- `Group.IsHomogeneousQuasimorphism.abs_map_le_two_mul_commutatorLength_sub_one`,
  `Group.IsHomogeneousQuasimorphism.abs_map_le_two_mul_stableCommutatorLength`,
  `FreeGroup.commutatorLength_commutatorElementSubgroup_of_ne`.
-/

public section

open Filter Function Set
open scoped Topology commutatorElement

namespace Group

section CommutatorLength
variable {G H : Type*} [Group G] [Group H]

/-- `g ∈ commutator G` iff `g` is a finite product of single commutators. -/
theorem mem_commutator_iff_exists_list_commutator {g : G} :
    g ∈ commutator G ↔ ∃ L : List (G × G), (L.map fun p ↦ ⁅p.1, p.2⁆).prod = g :=
  mem_commutator_iff_exists_isCommutatorProduct.trans
    ⟨fun ⟨_, L, _, hprod⟩ ↦ ⟨L, hprod⟩, fun ⟨L, hL⟩ ↦ ⟨L.length, L, rfl, hL⟩⟩

/-- A single commutator `⁅x, y⁆` bundled in `commutator G`. -/
@[expose] def commutatorElementSubgroup (x y : G) : commutator G :=
  ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)⟩

/-- Definitional unfolding of `commutatorElementSubgroup`. -/
theorem commutatorElementSubgroup_def (x y : G) :
    commutatorElementSubgroup x y =
      ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top x)
        (Subgroup.mem_top y)⟩ := rfl

/-- Coercing `commutatorElementSubgroup x y` to `G` recovers `⁅x, y⁆`. -/
@[simp, grind =] theorem coe_commutatorElementSubgroup (x y : G) :
    (commutatorElementSubgroup x y : G) = ⁅x, y⁆ := rfl

/-- Action of a group homomorphism `α : G →* H` on `commutator G`, factored through
`Group.commutatorMap`. -/
@[expose] def mapCommutator (α : G →* H) (g : commutator G) : commutator H :=
  commutatorMap α g

/-- Coercing `mapCommutator α g` to `H` yields `α g`. -/
@[simp, grind =] theorem coe_mapCommutator (α : G →* H) (g : commutator G) :
    (mapCommutator α g : H) = α g :=
  coe_commutatorMap α g

/-- `mapCommutator` acts as the identity for `MonoidHom.id G`. -/
@[simp] theorem mapCommutator_id (g : commutator G) : mapCommutator (MonoidHom.id G) g = g :=
  commutatorMap_id g

/-- Functoriality of `mapCommutator` under composition of group homomorphisms. -/
@[simp] theorem mapCommutator_comp {K : Type*} [Group K] (β : H →* K) (α : G →* H)
    (g : commutator G) : mapCommutator (β.comp α) g = mapCommutator β (mapCommutator α g) :=
  commutatorMap_comp β α g

/-- `mapCommutator α` commutes with natural-number powers in the commutator subgroup. -/
@[simp] theorem mapCommutator_pow (α : G →* H) (g : commutator G) (n : ℕ) :
    mapCommutator α (g ^ n) = mapCommutator α g ^ n :=
  commutatorMap_pow α g n

/-- Any representation of `g : commutator G` by `L` bounds `commutatorLength g ≤ L.length`. -/
theorem commutatorLength_le_of_list {g : commutator G} (L : List (G × G))
    (hL : (L.map fun p ↦ ⁅p.1, p.2⁆).prod = (g : G)) : commutatorLength g ≤ L.length :=
  commutatorLength_le_of_isCommutatorProduct (isCommutatorProduct_iff.mpr ⟨L, rfl, hL⟩)

/-- Every single commutator has commutator length at most `1`. -/
theorem commutatorLength_commutatorElementSubgroup_le (x y : G) :
    commutatorLength (commutatorElementSubgroup x y) ≤ 1 :=
  commutatorLength_commutatorElement_le_one x y

/-- If `¬Commute x y`, then `commutatorLength (commutatorElementSubgroup x y) = 1`. -/
theorem commutatorLength_commutatorElementSubgroup_of_not_commute {x y : G} (hxy : ¬Commute x y) :
    commutatorLength (commutatorElementSubgroup x y) = 1 :=
  (commutatorLength_commutatorElement_eq_one_iff x y).mpr hxy

/-- If `x * y ≠ y * x`, then `commutatorLength (commutatorElementSubgroup x y) = 1`. -/
theorem commutatorLength_commutatorElementSubgroup_of_mul_ne {x y : G} (hxy : x * y ≠ y * x) :
    commutatorLength (commutatorElementSubgroup x y) = 1 :=
  commutatorLength_commutatorElementSubgroup_of_not_commute hxy

/-- Functorial monotonicity of commutator length under `α : G →* H`. -/
theorem commutatorLength_mapCommutator_le (α : G →* H) (g : commutator G) :
    commutatorLength (mapCommutator α g) ≤ commutatorLength g :=
  commutatorLength_map_le α g

/-- Commutator length is preserved when `α : G →* H` admits a left inverse `β : H →* G`. -/
theorem commutatorLength_mapCommutator_of_leftInverse {α : G →* H} {β : H →* G}
    (hβα : β.comp α = MonoidHom.id G) (g : commutator G) :
    commutatorLength (mapCommutator α g) = commutatorLength g :=
  commutatorLength_map_of_leftInverse hβα g

/-- Isomorphism invariance of commutator length. -/
@[simp] theorem commutatorLength_mapCommutator_mulEquiv (e : G ≃* H) (g : commutator G) :
    commutatorLength (mapCommutator (e : G →* H) g) = commutatorLength g :=
  commutatorLength_mulEquiv e g

end CommutatorLength

section StableCommutatorLength
variable {G H : Type*} [Group G] [Group H]

/-- For fixed `g : commutator G`, `n ↦ (commutatorLength (g ^ n) : ℝ)` is subadditive. -/
theorem subadditive_commutatorLength_pow (g : commutator G) :
    Subadditive (fun n : ℕ ↦ (commutatorLength (g ^ n) : ℝ)) := fun m n ↦ by
  dsimp only; rw [pow_add]; exact_mod_cast commutatorLength_mul_le (g ^ m) (g ^ n)

/-- By Fekete's lemma, `commutatorLength (g ^ n) / n → stableCommutatorLength g` as
`n → ∞`. -/
theorem tendsto_stableCommutatorLength (g : commutator G) :
    Tendsto (fun n : ℕ ↦ (commutatorLength (g ^ n) : ℝ) / (n : ℝ)) atTop
      (𝓝 (stableCommutatorLength g)) :=
  tendsto_commutatorLength_div_atTop g

/-- Subadditivity of stable commutator length on commuting elements of `commutator G`. -/
theorem stableCommutatorLength_mul_le_of_commute {g h : commutator G} (hgh : Commute g h) :
    stableCommutatorLength (g * h) ≤ stableCommutatorLength g + stableCommutatorLength h := by
  refine le_of_tendsto_of_tendsto (tendsto_stableCommutatorLength (g * h))
    ((tendsto_stableCommutatorLength g).add (tendsto_stableCommutatorLength h))
    ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only; rw [← add_div, div_le_div_iff_of_pos_right (by positivity), hgh.mul_pow]
  exact_mod_cast commutatorLength_mul_le (g ^ n) (h ^ n)

/-- Subadditivity of stable commutator length when `(g : G) * (h : G) = (h : G) * (g : G)`. -/
theorem stableCommutatorLength_mul_le_of_coe_mul_comm {g h : commutator G}
    (hgh : (g : G) * (h : G) = (h : G) * (g : G)) :
    stableCommutatorLength (g * h) ≤ stableCommutatorLength g + stableCommutatorLength h :=
  stableCommutatorLength_mul_le_of_commute (Subtype.ext hgh)

/-- Functorial monotonicity of stable commutator length under `α : G →* H`. -/
theorem stableCommutatorLength_mapCommutator_le (α : G →* H) (g : commutator G) :
    stableCommutatorLength (mapCommutator α g) ≤ stableCommutatorLength g :=
  stableCommutatorLength_map_le α g

/-- Stable commutator length is preserved when `α : G →* H` admits a left inverse
`β : H →* G`. -/
theorem stableCommutatorLength_mapCommutator_of_leftInverse {α : G →* H} {β : H →* G}
    (hβα : β.comp α = MonoidHom.id G) (g : commutator G) :
    stableCommutatorLength (mapCommutator α g) = stableCommutatorLength g :=
  stableCommutatorLength_map_of_leftInverse hβα g

/-- Isomorphism invariance of stable commutator length. -/
@[simp] theorem stableCommutatorLength_mapCommutator_mulEquiv (e : G ≃* H) (g : commutator G) :
    stableCommutatorLength (mapCommutator (e : G →* H) g) = stableCommutatorLength g :=
  stableCommutatorLength_mulEquiv e g

end StableCommutatorLength

section OddPowerCollection
variable {G : Type*} [Group G]

private lemma tendsto_linear_div_odd (A B D : ℝ) (hD : 0 < D) :
    Tendsto (fun m : ℕ ↦ (A * (m : ℝ) + B) / (D * (2 * (m : ℝ) + 1))) atTop
      (𝓝 (A / (2 * D))) := by
  have h1 : Tendsto (fun m : ℕ ↦ (A + B / (m : ℝ)) / (D * (2 + 1 / (m : ℝ)))) atTop
      (𝓝 ((A + 0) / (D * (2 + 0)))) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).div
      ((tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).const_mul D) (by positivity)
  rw [add_zero, add_zero, mul_comm D 2] at h1
  exact h1.congr' ((eventually_ne_atTop 0).mono fun m hm ↦ by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm; field_simp [hm0, hD.ne'])

/-- If `commutatorLength (g ^ (N * (2 * m + 1))) ≤ A * m + B` for all `m : ℕ` with `0 < N`,
then `stableCommutatorLength g ≤ A / (2 * N)`. -/
theorem stableCommutatorLength_le_of_odd_pow_bound {g : commutator G} {N A B : ℕ} (hN : 0 < N)
    (hbound : ∀ m : ℕ, commutatorLength (g ^ (N * (2 * m + 1))) ≤ A * m + B) :
    stableCommutatorLength g ≤ (A : ℝ) / (2 * (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  refine ge_of_tendsto (tendsto_linear_div_odd (A : ℝ) (B : ℝ) (N : ℝ) hN_pos)
    (Eventually.of_forall fun m ↦ ?_)
  have hle : (commutatorLength (g ^ (N * (2 * m + 1))) : ℝ) ≤
      (A : ℝ) * (m : ℝ) + (B : ℝ) := by
    exact_mod_cast hbound m
  have hdiv := stableCommutatorLength_le_div g
    (n := N * (2 * m + 1)) (Nat.succ_le_of_lt (Nat.mul_pos hN (by omega)))
  exact hdiv.trans ((div_le_div_of_nonneg_right hle (by positivity)).trans_eq (by push_cast; ring))

/-- Universal odd-power commutator collector `w_m ∈ commutator G` satisfying
`commutatorLength (oddPowCollect a b m) ≤ m` and `(a * b) ^ (2 * m + 1) =
oddPowCollect a b m * a ^ (2 * m + 1) * (a ^ (-m) * b ^ (2 * m + 1) * a ^ m)`. -/
@[expose] def oddPowCollect (a b : G) : ℕ → commutator G
  | 0 => 1
  | m + 1 =>
    conjCommutator ((a * b) ^ (2 * m + 1) * (a ^ m)⁻¹)
      (commutatorElementSubgroup (a ^ (m + 1) * b ^ (2 * m + 2))
        ((b ^ (2 * m + 1))⁻¹ * a * b * (a ^ (m + 1))⁻¹)) * oddPowCollect a b m

/-- Definitional equations characterizing `oddPowCollect` at `0` and `m + 1`. -/
theorem oddPowCollect_def (a b : G) : oddPowCollect a b 0 = 1 ∧ ∀ m : ℕ,
    oddPowCollect a b (m + 1) = conjCommutator ((a * b) ^ (2 * m + 1) * (a ^ m)⁻¹)
      (commutatorElementSubgroup (a ^ (m + 1) * b ^ (2 * m + 2))
        ((b ^ (2 * m + 1))⁻¹ * a * b * (a ^ (m + 1))⁻¹)) * oddPowCollect a b m :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- At `m = 0`, the odd-power commutator collector is trivial: `oddPowCollect a b 0 = 1`. -/
@[simp] theorem oddPowCollect_zero (a b : G) : oddPowCollect a b 0 = 1 := rfl

/-- Universal odd-power commutator collection: `commutatorLength (oddPowCollect a b m) ≤ m` and
`(a * b) ^ (2 * m + 1) = oddPowCollect a b m * a ^ (2 * m + 1) *
(a ^ (-m) * b ^ (2 * m + 1) * a ^ m)`. -/
theorem oddPowCollect_spec (a b : G) (m : ℕ) :
    commutatorLength (oddPowCollect a b m) ≤ m ∧
      (a * b) ^ (2 * m + 1) = (oddPowCollect a b m : G) * a ^ (2 * m + 1) *
        (a ^ (-(m : ℤ)) * b ^ (2 * m + 1) * a ^ m) := by
  have hQ : ∀ k : ℕ, commutatorLength (oddPowCollect a b k) ≤ k ∧
      (oddPowCollect a b k : G) =
        (a * b) ^ (2 * k + 1) * (a ^ (k + 1) * b ^ (2 * k + 1) * a ^ k)⁻¹ := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨by simp, ?_⟩
      simp only [oddPowCollect_zero, Subgroup.coe_one, Nat.mul_zero, zero_add, pow_one, pow_zero]
      group
    | succ k ih =>
      refine ⟨(commutatorLength_mul_le _ _).trans ?_, ?_⟩
      · rw [commutatorLength_conj, Nat.add_comm k 1]
        exact Nat.add_le_add (commutatorLength_commutatorElementSubgroup_le _ _) ih.1
      · simp only [oddPowCollect, Subgroup.coe_mul, coe_conjCommutator,
          coe_commutatorElementSubgroup, ih.2]
        rw [show (a * b) ^ (2 * (k + 1) + 1) = (a * b) ^ (2 * k + 1) * (a * b) * (a * b) by
          rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega, pow_succ, pow_succ, mul_assoc],
          commutatorElement_def]; group
  obtain ⟨hlen, hcoe⟩ := hQ m; refine ⟨hlen, ?_⟩
  rw [hcoe, zpow_neg, zpow_natCast, show a ^ (2 * m + 1) = a ^ (m + 1) * a ^ m by
    rw [← pow_add]; congr 1; omega]; group

/-- `commutatorLength (oddPowCollect a b m) ≤ m` for all `a, b : G` and `m : ℕ`. -/
theorem commutatorLength_oddPowCollect_le (a b : G) (m : ℕ) :
    commutatorLength (oddPowCollect a b m) ≤ m := (oddPowCollect_spec a b m).1

/-- Odd-power product decomposition via `oddPowCollect`. -/
theorem mul_odd_pow_eq_oddPowCollect (a b : G) (m : ℕ) :
    (a * b) ^ (2 * m + 1) = (oddPowCollect a b m : G) * a ^ (2 * m + 1) *
      (a ^ (-(m : ℤ)) * b ^ (2 * m + 1) * a ^ m) := (oddPowCollect_spec a b m).2

/-- Odd powers `[x, y] ^ (2 * m + 1)` of a single commutator have commutator length `≤ m + 1`. -/
theorem commutatorLength_commutatorElementSubgroup_odd_pow_le (x y : G) (m : ℕ) :
    commutatorLength (commutatorElementSubgroup x y ^ (2 * m + 1)) ≤ m + 1 := by
  have hfac : commutatorElementSubgroup x y ^ (2 * m + 1) =
      oddPowCollect x (y * x⁻¹ * y⁻¹) m *
        commutatorElementSubgroup (x ^ (2 * m + 1)) (x ^ (-(m : ℤ)) * y) := by
    ext; simp only [Subgroup.coe_pow, Subgroup.coe_mul, coe_commutatorElementSubgroup]
    have hcol := mul_odd_pow_eq_oddPowCollect x (y * x⁻¹ * y⁻¹) m
    rw [show x * (y * x⁻¹ * y⁻¹) = ⁅x, y⁆ by rw [commutatorElement_def]; group,
      conj_pow, inv_pow] at hcol
    rw [hcol, commutatorElement_def, zpow_neg, zpow_natCast]; group
  rw [hfac]
  exact (commutatorLength_mul_le _ _).trans (Nat.add_le_add
    (commutatorLength_oddPowCollect_le _ _ m) (commutatorLength_commutatorElementSubgroup_le _ _))

/-- Every single commutator has stable commutator length at most `1 / 2`. -/
theorem stableCommutatorLength_commutatorElementSubgroup_le (x y : G) :
    stableCommutatorLength (commutatorElementSubgroup x y) ≤ 1 / 2 := by
  simpa using stableCommutatorLength_le_of_odd_pow_bound (N := 1) (A := 1) (B := 1) one_pos
    (fun m ↦ by simpa using commutatorLength_commutatorElementSubgroup_odd_pow_le x y m)

/-- For `φ ∈ HQM(G)` and `g : commutator G` with `g ≠ 1`,
`|φ g| ≤ (2 * commutatorLength g - 1) * quasimorphismDefect φ`. -/
theorem IsHomogeneousQuasimorphism.abs_map_le_two_mul_commutatorLength_sub_one {φ : G → ℝ}
    (hφ : IsHomogeneousQuasimorphism φ) {g : commutator G} (hg : g ≠ 1) :
    |φ g| ≤ (2 * (commutatorLength g : ℝ) - 1) * quasimorphismDefect φ := by
  obtain ⟨L, hlen, hprod⟩ := exists_list_of_commutatorLength g
  have hL : L ≠ [] := fun hemp ↦
    hg (commutatorLength_eq_zero_iff.mp (by rw [← hlen, hemp, List.length_nil]))
  let cs := L.map fun p ↦ ⁅p.1, p.2⁆
  have h1 := hφ.1.isQuasimorphismWith_quasimorphismDefect.abs_map_list_prod_sub_sum_le
    (l := cs) (by simp [cs, hL])
  have hsum : ∀ K : List (G × G),
      |((K.map fun p ↦ ⁅p.1, p.2⁆).map φ).sum| ≤
        (K.length : ℝ) * quasimorphismDefect φ := by
    intro K; induction K with
    | nil => simp
    | cons p K ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      exact (abs_add_le _ _).trans
        ((add_le_add (hφ.abs_map_commutatorElement_le p.1 p.2) ih).trans_eq (by ring))
  rw [show (cs.length - 1 : ℕ) = L.length - 1 by simp [cs],
    Nat.cast_sub (List.length_pos_iff.mpr hL), Nat.cast_one] at h1
  rw [show (g : G) = cs.prod from hprod.symm, ← hlen]
  exact (show |φ cs.prod| ≤ |φ cs.prod - (cs.map φ).sum| + |(cs.map φ).sum| by
    simpa using abs_add_le (φ cs.prod - (cs.map φ).sum) (cs.map φ).sum).trans
      ((add_le_add h1 (hsum L)).trans_eq (by ring))

private lemma abs_map_le_two_mul_commutatorLength {φ : G → ℝ}
    (hφ : IsHomogeneousQuasimorphism φ) (g : commutator G) :
    |φ g| ≤ 2 * quasimorphismDefect φ * commutatorLength g := by
  by_cases hg : g = 1
  · subst hg; simp [hφ.2.map_one]
  · exact (hφ.abs_map_le_two_mul_commutatorLength_sub_one hg).trans
      ((mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one)
        (quasimorphismDefect_nonneg φ)).trans_eq (by ring))

/-- Bavard bound: `|φ g| ≤ 2 * quasimorphismDefect φ * stableCommutatorLength g`. -/
theorem IsHomogeneousQuasimorphism.abs_map_le_two_mul_stableCommutatorLength {φ : G → ℝ}
    (hφ : IsHomogeneousQuasimorphism φ) (g : commutator G) :
    |φ g| ≤ 2 * quasimorphismDefect φ * stableCommutatorLength g := by
  refine ge_of_tendsto ((tendsto_stableCommutatorLength g).const_mul (2 * quasimorphismDefect φ))
    ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : 0 < (n : ℝ) := by positivity
  change |φ g| ≤ 2 * quasimorphismDefect φ * ((commutatorLength (g ^ n) : ℝ) / (n : ℝ))
  rw [← mul_div_assoc, le_div_iff₀ hn_pos, mul_comm |φ g|, ← abs_of_pos hn_pos, ← abs_mul,
    ← hφ.2.map_pow (g : G) n, ← Subgroup.coe_pow]
  exact abs_map_le_two_mul_commutatorLength hφ (g ^ n)

end OddPowerCollection

section PermSeparationWitness

/-- Non-vacuity witness on `Equiv.Perm (Fin 3)`: `[Equiv.swap 0 1, Equiv.swap 1 2]` has
`commutatorLength = 1` (hence `≠ 0`) and `stableCommutatorLength = 0` (torsion in
`[S_3, S_3]`). -/
theorem exists_nontrivial_commutatorLength_permFinThree :
    Nontrivial (commutator (Equiv.Perm (Fin 3))) ∧
      ∃ g : commutator (Equiv.Perm (Fin 3)),
        commutatorLength g = 1 ∧ stableCommutatorLength g = 0 := by
  let s₀₁ := Equiv.swap (0 : Fin 3) 1; let s₁₂ := Equiv.swap (1 : Fin 3) 2
  let g₂ := commutatorElementSubgroup s₀₁ s₁₂
  have hcl₂ : commutatorLength g₂ = 1 :=
    commutatorLength_commutatorElementSubgroup_of_not_commute fun h ↦
      absurd (Equiv.Perm.ext_iff.mp h.eq 0) (by decide)
  have hpow3 : g₂ ^ 3 = 1 := Subtype.ext (Equiv.Perm.ext fun i ↦ by fin_cases i <;> decide)
  have hscl₂ : stableCommutatorLength g₂ = 0 := by
    have hp := stableCommutatorLength_pow g₂ 3
    rw [hpow3, stableCommutatorLength_one] at hp; push_cast at hp; linarith
  have hne₂ : g₂ ≠ 1 := fun h ↦ by
    rw [h, commutatorLength_one] at hcl₂; norm_num at hcl₂
  exact ⟨⟨⟨g₂, 1, hne₂⟩⟩, g₂, hcl₂, hscl₂⟩

end PermSeparationWitness

end Group

namespace FreeGroup

section CommutatorLength
variable {α : Type*} {a b : α}

/-- For distinct generators `a ≠ b` in `FreeGroup α`, `commutatorLength [of a, of b] = 1`. -/
theorem commutatorLength_commutatorElementSubgroup_of_ne (hab : a ≠ b) :
    Group.commutatorLength (Group.commutatorElementSubgroup (of a) (of b)) = 1 := by
  classical
  refine Group.commutatorLength_commutatorElementSubgroup_of_not_commute fun hcomm ↦ ?_
  have h1 : (of a * of b).toWord = [(a, true), (b, true)] :=
    (show IsReduced [(a, true), (b, true)] by simp [IsReduced, hab]).reduce_eq
  have h2 : (of b * of a).toWord = [(b, true), (a, true)] :=
    (show IsReduced [(b, true), (a, true)] by simp [IsReduced, hab.symm]).reduce_eq
  have heq := congrArg toWord hcomm.eq
  rw [h1, h2, List.cons.injEq] at heq; exact hab (Prod.mk.inj heq.1).1

end CommutatorLength

end FreeGroup
