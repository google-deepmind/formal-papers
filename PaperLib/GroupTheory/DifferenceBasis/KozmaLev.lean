module

public import PaperLib.GroupTheory.DifferenceBasis.Basic

import PaperLib.Meta.Megatheorem

/-!
# Subquadratic Minimal Index of Nonabelian Simple Groups and the General Kozma–Lev Theorem

This module states the canonical Classification-dependent group-theoretic pillar that every finite
nonabelian simple group $G$ satisfies $q(G)^2 < |G|$
(`Group.satisfiesSubquadraticMinimalIndex_of_isNonabelianSimple`), combines it with the inductive
machinery of `PaperLib.GroupTheory.DifferenceBasis.Basic` to deduce Theorems 1 and 2 of Kozma
and Lev (1992) for arbitrary finite groups (`@[megatheorem_corollary]`), and proves unconditional
alternating-group base cases and hypothesis-sharpness counterexamples under standard Lean axioms.

## Main declarations

- **Base-case and sharpness theorems (under standard Lean axioms)**:
  - `Group.exists_proper_subgroup_card_gt_sqrt_alternatingGroup`,
    `Group.satisfiesSubquadraticMinimalIndex_finPi_alternatingGroup`:
    for every $n \ge 5$, $A_n$ possesses a proper subgroup of cardinality strictly exceeding
    $\sqrt{|A_n|}$, and direct powers `Fin m → alternatingGroup (Fin n)` ($m \ge 1$) satisfy
    `Group.SatisfiesSubquadraticMinimalIndex` when $m = 1$.
  - `Group.isSimpleGroup_and_card_proper_subgroup_lt_sqrt_multiplicative_zmod`,
    `Group.minimalProperIndex_sq_eq_card_multiplicative_zmod_sq`,
    `Group.not_forall_decompositionNumber_le_of_lt_four_div_sqrt_three`,
    `Group.sqrt_natCard_le_natCard_of_isProductBasis`,
    `Group.sqrt_natCard_le_natCard_of_isDifferenceBasis`:
    sharpness of noncommutativity (`Multiplicative (ZMod p)` has no proper subgroup of order
    $\ge \sqrt{p}$), sharpness of simplicity (`Multiplicative (ZMod (p ^ 2))` has
    $q(G)^2 = |G|$), sharpness of the constant $4 / \sqrt{3}$ in Kozma–Lev's decomposition bound,
    and lower-bound sharpness $\sqrt{|G|} \le |T|$ for arbitrary product and difference bases.
- **Canonical CFSG pillar megatheorem**:
  - `Group.satisfiesSubquadraticMinimalIndex_of_isNonabelianSimple`:
    every finite nonabelian simple group $G$ satisfies $q(G)^2 < |G|$ (Guterman 1972; Patton 1972;
    Kleidman–Liebeck 1990, Theorem 5.2.2; Kozma–Lev 1992, Lemma 4).
- **Kozma–Lev corollaries (`@[megatheorem_corollary]`)**:
  - `Group.minimalProperIndex_sq_lt_natCard_of_isNonabelianSimple`,
    `Group.exists_lt_top_sqrt_natCard_lt_card_of_isNonabelianSimple`:
    explicit minimal-index and large proper subgroup consequences on finite nonabelian simple
    groups.
  - `Group.satisfiesAsymmetricDecomposition_four_div_sqrt_three`,
    `Group.decompositionNumber_le_four_div_sqrt_three_mul_sqrt_natCard`:
    asymmetric decomposition at $4 / \sqrt{3}$ and $d(G) \le (4 / \sqrt{3}) \sqrt{|G|}$ for every
    finite group $G$ (Kozma–Lev 1992, Theorem 2).
  - `Group.productBasisSize_lt_four_div_sqrt_three_mul_sqrt_natCard`,
    `Group.productBasisSize_le_four_div_sqrt_three_mul_sqrt_natCard`,
    `Group.differenceBasisSize_lt_four_div_sqrt_three_mul_sqrt_natCard`,
    `Group.differenceBasisSize_le_four_div_sqrt_three_mul_sqrt_natCard`,
    `Group.exists_finset_isProductBasis_card_le`,
    `Group.exists_isProductBasis_natCard_le`,
    `Group.exists_finset_isDifferenceBasis_card_le`,
    `Group.exists_isDifferenceBasis_natCard_le`:
    product and difference bases of cardinality $\le (4 / \sqrt{3}) \sqrt{|G|}$ for every finite
    group $G$ (Kozma–Lev 1992, Theorem 1).

## References

* Chuck Akemann, *Thick Difference Sets of Haar Null Compact Sets in Locally Compact Groups*,
  arXiv:2603.27479 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

universe u

namespace Group

/-! ### 1. Base-Case and Hypothesis-Sharpness Theorems under standard Lean axioms -/

section StandardAxiomsWitnesses

private lemma sqrt_natCard_lt_card_of_index_sq_lt {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hidx : H.index ^ 2 < Nat.card G) :
    Real.sqrt (Nat.card G) < Nat.card H := by
  have hmul : Nat.card H * H.index = Nat.card G := Subgroup.card_mul_index H
  have hH_pos : 0 < Nat.card H := Nat.card_pos
  have hidx_pos : 0 < H.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hidx_lt_H : H.index < Nat.card H := by nlinarith [sq H.index]
  have hG_lt_sq : Nat.card G < Nat.card H ^ 2 := by
    rw [← hmul, sq]
    exact Nat.mul_lt_mul_of_pos_left hidx_lt_H hH_pos
  have hG_rlt : (Nat.card G : ℝ) < (Nat.card H : ℝ) ^ 2 := by exact_mod_cast hG_lt_sq
  have hsq : Real.sqrt (Nat.card G) ^ 2 = Nat.card G := Real.sq_sqrt (Nat.cast_nonneg _)
  nlinarith [Real.sqrt_nonneg (Nat.card G)]

private lemma nontrivial_alternatingGroup_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    Nontrivial (alternatingGroup (Fin n)) := by
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let f2 : Fin n := ⟨2, by omega⟩
  have h01 : f0 ≠ f1 := Fin.ne_of_val_ne (by dsimp [f0, f1]; omega)
  have h02 : f0 ≠ f2 := Fin.ne_of_val_ne (by dsimp [f0, f2]; omega)
  have h12 : f1 ≠ f2 := Fin.ne_of_val_ne (by dsimp [f1, f2]; omega)
  let σ : Equiv.Perm (Fin n) := Equiv.swap f0 f1 * Equiv.swap f1 f2
  have hσA : σ ∈ alternatingGroup (Fin n) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap h01,
      Equiv.Perm.sign_swap h12]
    decide
  refine ⟨⟨⟨σ, hσA⟩, 1, fun h ↦ h01 ?_⟩⟩
  have hval := Equiv.Perm.ext_iff.mp (congrArg Subtype.val h) f0
  simpa [σ, Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left] using hval.symm

/-- **Unconditional alternating base-case family (under standard Lean axioms):**
for every $n \ge 5$, the nonabelian simple alternating group `alternatingGroup (Fin n)` possesses a
proper subgroup $H < \top$ satisfying $H.\mathrm{index}^2 < |A_n|$ and $\sqrt{|A_n|} < |H|$. -/
theorem exists_proper_subgroup_card_gt_sqrt_alternatingGroup {n : ℕ} (hn : 5 ≤ n) :
    ∃ H : Subgroup (alternatingGroup (Fin n)), H < ⊤ ∧
      H.index ^ 2 < Nat.card (alternatingGroup (Fin n)) ∧
      Real.sqrt (Nat.card (alternatingGroup (Fin n))) < Nat.card H := by
  have : Nontrivial (alternatingGroup (Fin n)) :=
    nontrivial_alternatingGroup_of_three_le (by omega)
  obtain ⟨H, hlt, hidx⟩ := exists_lt_top_index_eq_minimalProperIndex (alternatingGroup (Fin n))
  have hsq : H.index ^ 2 < Nat.card (alternatingGroup (Fin n)) := by
    rw [hidx]
    exact minimalProperIndex_alternatingGroup_sq_lt_card hn
  exact ⟨H, hlt, hsq, sqrt_natCard_lt_card_of_index_sq_lt hsq⟩

/-- **Unconditional direct-power base-case family (under standard Lean axioms):**
for every $n \ge 5$ and $m \ge 1$, the direct power `Fin m → alternatingGroup (Fin n)` satisfies
`Group.SatisfiesSubquadraticMinimalIndex` (since $q(A_n^m) = q(A_n) \le n$ while $|A_n^m| =
|A_n|^m \ge |A_n| > n^2$). -/
theorem satisfiesSubquadraticMinimalIndex_finPi_alternatingGroup {n m : ℕ} (hn : 5 ≤ n)
    (hm : 1 ≤ m) :
    SatisfiesSubquadraticMinimalIndex (Fin m → alternatingGroup (Fin n)) := by
  let A := alternatingGroup (Fin n)
  have : Nontrivial A := nontrivial_alternatingGroup_of_three_le (by omega)
  rw [satisfiesSubquadraticMinimalIndex_iff, minimalProperIndex_finPi A hm]
  have hq : minimalProperIndex A ^ 2 < Nat.card A :=
    minimalProperIndex_alternatingGroup_sq_lt_card hn
  have hcard_pow : Nat.card (Fin m → A) = Nat.card A ^ m := by
    cases nonempty_fintype A
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card]
  have hle_pow : Nat.card A ≤ Nat.card A ^ m := Nat.le_self_pow (by omega) _
  exact hq.trans_le (hcard_pow ▸ hle_pow)

/-- **Sharpness of noncommutativity under standard Lean axioms:**
for every prime $p$, the prime-order cyclic group `Multiplicative (ZMod p)` is finite and simple,
yet fails `Group.SatisfiesSubquadraticMinimalIndex` and admits no proper subgroup of cardinality at
least $\sqrt{p}$. -/
theorem isSimpleGroup_and_card_proper_subgroup_lt_sqrt_multiplicative_zmod
    (p : ℕ) [Fact p.Prime] :
    IsSimpleGroup (Multiplicative (ZMod p)) ∧
      ¬ SatisfiesSubquadraticMinimalIndex (Multiplicative (ZMod p)) ∧
      ∀ H : Subgroup (Multiplicative (ZMod p)), H < ⊤ →
        (Nat.card H : ℝ) < Real.sqrt (Nat.card (Multiplicative (ZMod p))) := by
  have hp : p.Prime := Fact.out
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hsimp : IsSimpleGroup (Multiplicative (ZMod p)) := isSimpleGroup_of_prime_card hcard
  refine ⟨hsimp, not_satisfiesSubquadraticMinimalIndex_multiplicative_zmod p, fun H hlt ↦ ?_⟩
  have hdvd : Nat.card H ∣ p := by
    have hd := Subgroup.card_subgroup_dvd_card H
    rwa [hcard] at hd
  have hne_p : Nat.card H ≠ p := fun heq ↦ by
    have hmul := Subgroup.card_mul_index H
    rw [heq, hcard] at hmul
    have h1 : H.index = 1 := by nlinarith [hp.pos]
    exact hlt.ne (Subgroup.index_eq_one.mp h1)
  have hH1 : Nat.card H = 1 := (hp.eq_one_or_self_of_dvd _ hdvd).resolve_right hne_p
  rw [hH1, hcard, Nat.cast_one, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hp.one_lt)

/-- **Sharpness of simplicity under standard Lean axioms:**
for every prime $p$, the non-simple cyclic group `Multiplicative (ZMod (p ^ 2))` of order $p^2$ has
`minimalProperIndex (Multiplicative (ZMod (p ^ 2))) ^ 2 = Nat.card (Multiplicative (ZMod (p ^ 2)))`,
refuting `Group.SatisfiesSubquadraticMinimalIndex`. -/
theorem minimalProperIndex_sq_eq_card_multiplicative_zmod_sq (p : ℕ) [Fact p.Prime] :
    minimalProperIndex (Multiplicative (ZMod (p ^ 2))) ^ 2 =
      Nat.card (Multiplicative (ZMod (p ^ 2))) ∧
    ¬ SatisfiesSubquadraticMinimalIndex (Multiplicative (ZMod (p ^ 2))) := by
  have hp : p.Prime := Fact.out
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let G := Multiplicative (ZMod (p ^ 2))
  have hcard : Nat.card G = p ^ 2 := by
    dsimp [G]
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hp2_gt1 : 1 < p ^ 2 := by nlinarith [hp.two_le]
  have : Nontrivial G :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; exact hp2_gt1)
  -- Upper bound `q(G) ≤ p` via the subgroup generated by `ofAdd p` of order `p` and index `p`.
  let g : G := Multiplicative.ofAdd (p : ZMod (p ^ 2))
  let K : Subgroup G := Subgroup.zpowers g
  have hg_ne1 : g ≠ 1 := by
    intro h1
    have h0 : (p : ZMod (p ^ 2)) = 0 := Multiplicative.toAdd.injective h1
    have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp h0
    have hle := Nat.le_of_dvd hp.pos hdvd
    nlinarith [hp.two_le]
  have hg_pow : g ^ p = 1 := by
    change Multiplicative.ofAdd ((p : ℕ) • (p : ZMod (p ^ 2))) = 1
    have h0 : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
    have hsmul : (p : ℕ) • (p : ZMod (p ^ 2)) = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) := by
      simp [sq]
    rw [hsmul, h0, ofAdd_zero]
  have hK_card : Nat.card K = p := by
    rw [Nat.card_zpowers, orderOf_eq_prime hg_pow hg_ne1]
  have hK_idx : K.index = p := by
    have hmul : Nat.card K * K.index = Nat.card G := Subgroup.card_mul_index K
    rw [hK_card, hcard] at hmul
    nlinarith [hp.pos, sq p]
  have hK_lt : K < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    rw [htop, Subgroup.index_top] at hK_idx
    exact hp.ne_one hK_idx.symm
  have hq_le : minimalProperIndex G ≤ p := by
    calc minimalProperIndex G ≤ K.index := minimalProperIndex_le_index hK_lt
      _ = p := hK_idx
  -- Lower bound `p ≤ q(G)` since any proper subgroup index divides `p ^ 2` and exceeds `1`.
  obtain ⟨M, hMlt, hMidx⟩ := exists_lt_top_index_eq_minimalProperIndex G
  have hdvd : M.index ∣ p ^ 2 := by
    have hd := Subgroup.index_dvd_card M
    rwa [hcard] at hd
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hk_ne0 : k ≠ 0 := fun h0 ↦ hMlt.ne <| Subgroup.index_eq_one.mp <| by
    rw [hk_eq, h0, pow_zero]
  have hp_le : p ≤ M.index := by
    rw [hk_eq]
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · simp
    · nlinarith [hp.two_le]
  have hq_eq : minimalProperIndex G = p := le_antisymm hq_le (hMidx ▸ hp_le)
  refine ⟨by rw [hq_eq, hcard], ?_⟩
  rw [satisfiesSubquadraticMinimalIndex_iff, hq_eq, hcard]
  exact lt_irrefl _

/-- **Sharpness of the constant `4 / Real.sqrt 3` in Kozma–Lev's decomposition theorem:**
for every real `c < 4 / Real.sqrt 3`, there exists a finite group `G` (namely
`Multiplicative (ZMod 3)`) with `c * Real.sqrt (Nat.card G) < decompositionNumber G`. -/
theorem not_forall_decompositionNumber_le_of_lt_four_div_sqrt_three {c : ℝ}
    (hc : c < 4 / Real.sqrt 3) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      c * Real.sqrt (Nat.card G) < decompositionNumber G := by
  refine ⟨Multiplicative (ZMod 3), inferInstance, inferInstance, ?_⟩
  rw [decompositionNumber_multiplicative_zmod_three_eq_bound]
  have hs_pos : 0 < Real.sqrt (Nat.card (Multiplicative (ZMod 3))) := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    exact Real.sqrt_pos.mpr (by norm_num)
  exact mul_lt_mul_of_pos_right hc hs_pos

/-- **Lower-bound sharpness for arbitrary product bases:**
for every finite group `G` and every product basis `S : Set G`,
`Real.sqrt (Nat.card G) ≤ Nat.card S`. -/
theorem sqrt_natCard_le_natCard_of_isProductBasis {G : Type*} [Group G] [Finite G]
    {S : Set G} (hS : IsProductBasis S) :
    Real.sqrt (Nat.card G) ≤ Nat.card S := by
  classical
  cases nonempty_fintype G
  let Sf : Finset G := S.toFinset
  have hSf : IsProductBasis (Sf : Set G) := by simpa [Sf] using hS
  have hcard : Nat.card S = Sf.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
  rw [hcard]
  exact (sqrt_natCard_le_productBasisSize G).trans
    (by exact_mod_cast productBasisSize_le_card hSf)

/-- **Lower-bound sharpness for arbitrary difference bases:**
for every finite group `G` and every difference basis `T : Set G`,
`Real.sqrt (Nat.card G) ≤ Nat.card T`. -/
theorem sqrt_natCard_le_natCard_of_isDifferenceBasis {G : Type*} [Group G] [Finite G]
    {T : Set G} (hT : IsDifferenceBasis T) :
    Real.sqrt (Nat.card G) ≤ Nat.card T := by
  classical
  cases nonempty_fintype G
  let Tf : Finset G := T.toFinset
  have hTf : IsDifferenceBasis (Tf : Set G) := by simpa [Tf] using hT
  have hcard : Nat.card T = Tf.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
  rw [hcard]
  exact (sqrt_natCard_le_differenceBasisSize G).trans
    (by exact_mod_cast differenceBasisSize_le_card hTf)

end StandardAxiomsWitnesses

/-! ### 2. Canonical CFSG Pillar Megatheorem and Kozma–Lev Corollaries -/

section KozmaLevMegatheorem

/-- **Subquadratic Minimal Proper Index Theorem for Finite Nonabelian Simple Groups.**
Every finite nonabelian simple group $G$ possesses a proper subgroup of index strictly smaller than
$\sqrt{|G|}$, i.e., `Group.minimalProperIndex G ^ 2 < Nat.card G`.

References:
- M. M. Guterman, *A characterization of $F_4(2^n)$ as a permutation group of rank $3$*,
  J. Algebra **20** (1972), 1–23.
- W. H. Patton, *The Minimum Index for Subgroups in Some Classical Groups: A Generalization of a
  Theorem of Galois*, Ph.D. thesis, Univ. of Illinois at Chicago Circle, 1972.
- P. B. Kleidman and M. W. Liebeck, *The Subgroup Structure of the Finite Classical Groups*,
  LMS Lecture Note Series **129**, Cambridge Univ. Press, 1990, Theorem 5.2.2.
- G. Kozma and A. Lev, *Bases and decomposition numbers of finite groups*, Arch. Math. (Basel)
  **58** (1992), 417–424, Lemma 4 & Theorem 1. -/
megatheorem satisfiesSubquadraticMinimalIndex_of_isNonabelianSimple
    (G : Type u) [Group G] [Finite G] [Group.IsNonabelianSimple G] :
    Group.SatisfiesSubquadraticMinimalIndex G

/-- Explicit inequality form `minimalProperIndex G ^ 2 < Nat.card G` for every finite nonabelian
simple group `G`. -/
@[megatheorem_corollary]
theorem minimalProperIndex_sq_lt_natCard_of_isNonabelianSimple
    (G : Type u) [Group G] [Finite G] [Group.IsNonabelianSimple G] :
    minimalProperIndex G ^ 2 < Nat.card G :=
  satisfiesSubquadraticMinimalIndex_iff.mp
    (satisfiesSubquadraticMinimalIndex_of_isNonabelianSimple G)

/-- Every finite nonabelian simple group `G` contains a proper subgroup `H < ⊤` with
`H.index ^ 2 < Nat.card G` and `Real.sqrt (Nat.card G) < Nat.card H`. -/
@[megatheorem_corollary]
theorem exists_lt_top_sqrt_natCard_lt_card_of_isNonabelianSimple
    (G : Type u) [Group G] [Finite G] [hG : Group.IsNonabelianSimple G] :
    ∃ H : Subgroup G, H < ⊤ ∧ H.index ^ 2 < Nat.card G ∧
      Real.sqrt (Nat.card G) < Nat.card H := by
  have : Nontrivial G := hG.toIsSimpleGroup.toNontrivial
  obtain ⟨H, hlt, hidx⟩ := exists_lt_top_index_eq_minimalProperIndex G
  have hsq : H.index ^ 2 < Nat.card G := by
    rw [hidx]
    exact minimalProperIndex_sq_lt_natCard_of_isNonabelianSimple G
  exact ⟨H, hlt, hsq, sqrt_natCard_lt_card_of_index_sq_lt hsq⟩

/-- **Kozma–Lev Asymmetric Decomposition Theorem for Finite Groups.**
Every finite group `G` satisfies `Group.SatisfiesAsymmetricDecomposition G (4 / Real.sqrt 3)`: for
all `x ∈ [1, Nat.card G]`, there exist finite subsets `A, B ⊆ G` with `A * B = Set.univ` and
`A.card / x + B.card * x / Nat.card G ≤ 4 / Real.sqrt 3`.

Reference: G. Kozma and A. Lev, *Bases and decomposition numbers of finite groups*, Arch. Math.
(Basel) **58** (1992), 417–424. -/
@[megatheorem_corollary]
theorem satisfiesAsymmetricDecomposition_four_div_sqrt_three (G : Type u) [Group G] [Finite G] :
    SatisfiesAsymmetricDecomposition G (4 / Real.sqrt 3) :=
  satisfiesAsymmetricDecomposition_of_forall_isNonabelianSimple fun H _ _ _ _ ↦
    satisfiesSubquadraticMinimalIndex_of_isNonabelianSimple H

/-- **Kozma–Lev Subset Decomposition Theorem (Kozma–Lev 1992, Theorem 2).**
For every finite group `G`, the subset decomposition number satisfies
`(decompositionNumber G : ℝ) ≤ (4 / Real.sqrt 3) * Real.sqrt (Nat.card G)`. -/
@[megatheorem_corollary]
theorem decompositionNumber_le_four_div_sqrt_three_mul_sqrt_natCard
    (G : Type u) [Group G] [Finite G] :
    (decompositionNumber G : ℝ) ≤ (4 / Real.sqrt 3) * Real.sqrt (Nat.card G) :=
  (satisfiesAsymmetricDecomposition_four_div_sqrt_three G).decompositionNumber_le

/-- Strict product basis size bound `(productBasisSize G : ℝ) < (4 / √3) * √|G|` for every finite
group `G` (Kozma–Lev 1992, Theorem 1). -/
@[megatheorem_corollary]
theorem productBasisSize_lt_four_div_sqrt_three_mul_sqrt_natCard
    (G : Type u) [Group G] [Finite G] :
    (productBasisSize G : ℝ) < (4 / Real.sqrt 3) * Real.sqrt (Nat.card G) :=
  (satisfiesAsymmetricDecomposition_four_div_sqrt_three G).productBasisSize_lt

/-- Weak product basis size bound `(productBasisSize G : ℝ) ≤ (4 / √3) * √|G|` for every finite
group `G` (Kozma–Lev 1992, Theorem 1). -/
@[megatheorem_corollary]
theorem productBasisSize_le_four_div_sqrt_three_mul_sqrt_natCard
    (G : Type u) [Group G] [Finite G] :
    (productBasisSize G : ℝ) ≤ (4 / Real.sqrt 3) * Real.sqrt (Nat.card G) :=
  (productBasisSize_lt_four_div_sqrt_three_mul_sqrt_natCard G).le

/-- Strict difference basis size bound `(differenceBasisSize G : ℝ) < (4 / √3) * √|G|` for every
finite group `G`. -/
@[megatheorem_corollary]
theorem differenceBasisSize_lt_four_div_sqrt_three_mul_sqrt_natCard
    (G : Type u) [Group G] [Finite G] :
    (differenceBasisSize G : ℝ) < (4 / Real.sqrt 3) * Real.sqrt (Nat.card G) :=
  (satisfiesAsymmetricDecomposition_four_div_sqrt_three G).differenceBasisSize_lt

/-- Weak difference basis size bound `(differenceBasisSize G : ℝ) ≤ (4 / √3) * √|G|` for every
finite group `G`. -/
@[megatheorem_corollary]
theorem differenceBasisSize_le_four_div_sqrt_three_mul_sqrt_natCard
    (G : Type u) [Group G] [Finite G] :
    (differenceBasisSize G : ℝ) ≤ (4 / Real.sqrt 3) * Real.sqrt (Nat.card G) :=
  (differenceBasisSize_lt_four_div_sqrt_three_mul_sqrt_natCard G).le

/-- **Kozma–Lev Product Basis Theorem (`Finset` form; Kozma–Lev 1992, Theorem 1):**
every finite group `G` admits a finite subset `S : Finset G` with `(S : Set G) * (S : Set G) =
Set.univ` and `(S.card : ℝ) ≤ (4 / Real.sqrt 3) * Real.sqrt (Nat.card G)`. -/
@[megatheorem_corollary]
theorem exists_finset_isProductBasis_card_le (G : Type u) [Group G] [Finite G] :
    ∃ S : Finset G, IsProductBasis (S : Set G) ∧
      (S.card : ℝ) ≤ (4 / Real.sqrt 3) * Real.sqrt (Nat.card G) :=
  (satisfiesAsymmetricDecomposition_four_div_sqrt_three G).exists_isProductBasis_card_le

/-- **Kozma–Lev Product Basis Theorem (`Set` / `Nat.card` form; Kozma–Lev 1992, Theorem 1):**
every finite group `G` admits a subset `S : Set G` with `S * S = Set.univ` and
`(Nat.card S : ℝ) ≤ (4 / Real.sqrt 3) * Real.sqrt (Nat.card G)`. -/
@[megatheorem_corollary]
theorem exists_isProductBasis_natCard_le (G : Type u) [Group G] [Finite G] :
    ∃ S : Set G, IsProductBasis S ∧
      (Nat.card S : ℝ) ≤ (4 / Real.sqrt 3) * Real.sqrt (Nat.card G) := by
  obtain ⟨S, hS, hle⟩ := exists_finset_isProductBasis_card_le G
  refine ⟨(S : Set G), hS, ?_⟩
  rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- **Kozma–Lev Difference Basis Theorem (`Finset` form):**
every finite group `G` admits a finite subset `T : Finset G` with `(T : Set G) * (T : Set G)⁻¹ =
Set.univ` and `(T.card : ℝ) ≤ (4 / Real.sqrt 3) * Real.sqrt (Nat.card G)`. -/
@[megatheorem_corollary]
theorem exists_finset_isDifferenceBasis_card_le (G : Type u) [Group G] [Finite G] :
    ∃ T : Finset G, IsDifferenceBasis (T : Set G) ∧
      (T.card : ℝ) ≤ (4 / Real.sqrt 3) * Real.sqrt (Nat.card G) :=
  (satisfiesAsymmetricDecomposition_four_div_sqrt_three G).exists_isDifferenceBasis_card_le

/-- **Kozma–Lev Difference Basis Theorem (`Set` / `Nat.card` form):**
every finite group `G` admits a subset `T : Set G` with `T * T⁻¹ = Set.univ` and
`(Nat.card T : ℝ) ≤ (4 / Real.sqrt 3) * Real.sqrt (Nat.card G)`. -/
@[megatheorem_corollary]
theorem exists_isDifferenceBasis_natCard_le (G : Type u) [Group G] [Finite G] :
    ∃ T : Set G, IsDifferenceBasis T ∧
      (Nat.card T : ℝ) ≤ (4 / Real.sqrt 3) * Real.sqrt (Nat.card G) := by
  obtain ⟨T, hT, hle⟩ := exists_finset_isDifferenceBasis_card_le G
  refine ⟨(T : Set G), hT, ?_⟩
  rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset]

end KozmaLevMegatheorem

end Group
