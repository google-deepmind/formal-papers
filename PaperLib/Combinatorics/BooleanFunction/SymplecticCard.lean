module

public import PaperLib.Combinatorics.BooleanFunction.BentFunction

/-!
# Cardinality of the Off-Diagonal Symplectic Group over $\mathbb{F}_2$

Formalizes the exact product formula and `+2` step recurrence for the cardinality of the
off-diagonal symplectic group $\mathrm{Sp}(m, 2)$ (`BooleanFunction.offDiagSymplecticGroup`) in even
dimensions via the transitive action on hyperbolic pairs, hyperbolic-plane block splitting
(`BooleanFunction.symplecticBlockSplit`), and orbit-stabilizer counting, together with concrete
even-dimension evaluations ($m = 0, 2, 4$) and odd-dimension ($m = 3$) sharpness counterexamples.

## Main declarations

* `BooleanFunction.offDiagSymplecticGroupOrder`, `BooleanFunction.offDiagSymplecticGroupOrder_def`,
  `BooleanFunction.offDiagSymplecticGroupOrder_zero`,
  `BooleanFunction.offDiagSymplecticGroupOrder_add_two`,
  `BooleanFunction.offDiagSymplecticGroupOrder_pos`: closed product formula
  $\prod_{j=0}^{m/2 - 1} (2^{2(j+1)} - 1) 2^{2(j+1)-1}$ and its recurrence and positivity.
* `BooleanFunction.HypPair`, `BooleanFunction.coe_smul_hypPair`,
  `BooleanFunction.isPretransitive_hypPair`, `BooleanFunction.card_hypPair`,
  `BooleanFunction.baseHypPair`, `BooleanFunction.stabilizerBaseHypPairEquiv`: hyperbolic-pair
  carrier, transitive `MulAction` of $\mathrm{Sp}(n+2, 2)$, exact cardinality
  $(2^{n+2} - 1) 2^{n+1}$, canonical hyperbolic pair in the last block, and stabilizer isomorphism
  onto $\mathrm{Sp}(n, 2)$.
* `BooleanFunction.natCard_offDiagSymplecticGroup_add_two`,
  `BooleanFunction.natCard_offDiagSymplecticGroup`, `BooleanFunction.card_offDiagSymplecticGroup`,
  `BooleanFunction.zero_lt_natCard_offDiagSymplecticGroup`: exact $+2$ step recurrence, closed
  product cardinality for `Nat.card` and `Fintype.card`, and unconditional positivity.
* `BooleanFunction.natCard_offDiagSymplecticGroup_zero`,
  `BooleanFunction.natCard_offDiagSymplecticGroup_two`,
  `BooleanFunction.natCard_offDiagSymplecticGroup_four`,
  `BooleanFunction.offDiagSymplecticGroup_apply_ones_of_odd`,
  `BooleanFunction.not_exists_mem_offDiagSymplecticGroup_three_apply_ones`,
  `BooleanFunction.not_isPretransitive_offDiagSymplecticGroup_three`,
  `BooleanFunction.natCard_offDiagSymplecticGroup_three`,
  `BooleanFunction.natCard_offDiagSymplecticGroup_three_ne_order`: concrete evaluative witnesses
  and odd-dimension sharpness counterexamples.
-/

@[expose] public section

namespace BooleanFunction

open Finset

section OrderFormula

/-- Closed product formula for the cardinality of `BooleanFunction.offDiagSymplecticGroup m` in
even dimensions $m$: $\prod_{j=0}^{m/2 - 1} (2^{2(j+1)} - 1)\, 2^{2(j+1)-1}$. -/
def offDiagSymplecticGroupOrder (m : ℕ) : ℕ :=
  ∏ j ∈ Finset.range (m / 2), ((2 ^ (2 * (j + 1)) - 1) * 2 ^ (2 * (j + 1) - 1))

/-- Definitional unfolding of `BooleanFunction.offDiagSymplecticGroupOrder`. -/
theorem offDiagSymplecticGroupOrder_def (m : ℕ) :
    offDiagSymplecticGroupOrder m =
      ∏ j ∈ Finset.range (m / 2), ((2 ^ (2 * (j + 1)) - 1) * 2 ^ (2 * (j + 1) - 1)) := rfl

/-- At $m = 0$, `BooleanFunction.offDiagSymplecticGroupOrder` equals $1$. -/
@[simp, grind =]
theorem offDiagSymplecticGroupOrder_zero : offDiagSymplecticGroupOrder 0 = 1 := by
  simp [offDiagSymplecticGroupOrder]

/-- Step recurrence for `BooleanFunction.offDiagSymplecticGroupOrder` on even dimensions:
$\mathrm{order}(m + 2) = (2^{m + 2} - 1)\, 2^{m + 1}\, \mathrm{order}(m)$. -/
theorem offDiagSymplecticGroupOrder_add_two {m : ℕ} (hm : Even m) :
    offDiagSymplecticGroupOrder (m + 2) =
      (2 ^ (m + 2) - 1) * 2 ^ (m + 1) * offDiagSymplecticGroupOrder m := by
  rcases hm with ⟨k, rfl⟩
  rw [offDiagSymplecticGroupOrder_def, offDiagSymplecticGroupOrder_def,
    show (k + k + 2) / 2 = k + 1 by omega, show (k + k) / 2 = k by omega,
    Finset.prod_range_succ, mul_comm]
  congr 1
  rw [show 2 * (k + 1) = k + k + 2 by omega, show k + k + 2 - 1 = k + k + 1 by omega]

/-- `BooleanFunction.offDiagSymplecticGroupOrder m` is strictly positive for every
$m \in \mathbb{N}$. -/
theorem offDiagSymplecticGroupOrder_pos (m : ℕ) : 0 < offDiagSymplecticGroupOrder m := by
  rw [offDiagSymplecticGroupOrder_def]
  refine Finset.prod_pos fun j _ ↦ Nat.mul_pos ?_ (by positivity)
  have hpow : 4 ≤ 2 ^ (2 * (j + 1)) := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (2 * (j + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end OrderFormula

section HyperbolicPairsAndStabilizer

/-- Hyperbolic pairs in $\mathbb{F}_2^{n+2}$, i.e. pairs $(u, v)$ with
`BooleanFunction.offDiagSymplecticForm (n + 2) u v = 1`. -/
abbrev HypPair (n : ℕ) : Type :=
  {p : (Fin (n + 2) → ZMod 2) × (Fin (n + 2) → ZMod 2) //
    offDiagSymplecticForm (n + 2) p.1 p.2 = 1}

/-- Natural left action of `BooleanFunction.offDiagSymplecticGroup (n + 2)` on
`BooleanFunction.HypPair n`. -/
instance instMulActionOffDiagSymplecticGroupHypPair (n : ℕ) :
    MulAction (offDiagSymplecticGroup (n + 2)) (HypPair n) where
  smul K p :=
    ⟨((K : (Fin (n + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + 2) → ZMod 2)) p.val.1,
      (K : (Fin (n + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + 2) → ZMod 2)) p.val.2), by
      rw [mem_offDiagSymplecticGroup_iff.mp K.property p.val.1 p.val.2, p.property]⟩
  one_smul _ := Subtype.ext (Prod.ext rfl rfl)
  mul_smul _ _ _ := Subtype.ext (Prod.ext rfl rfl)

/-- Underlying pair of `K • p` for `K : offDiagSymplecticGroup (n + 2)` and `p : HypPair n`. -/
@[simp, grind =]
theorem coe_smul_hypPair {n : ℕ} (K : offDiagSymplecticGroup (n + 2)) (p : HypPair n) :
    ((K • p : HypPair n) : (Fin (n + 2) → ZMod 2) × (Fin (n + 2) → ZMod 2)) =
      ((K : (Fin (n + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + 2) → ZMod 2)) p.val.1,
        (K : (Fin (n + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + 2) → ZMod 2)) p.val.2) := rfl

/-- When $n$ is even, `BooleanFunction.offDiagSymplecticGroup (n + 2)` acts pretransitively on
`BooleanFunction.HypPair n`. -/
theorem isPretransitive_hypPair {n : ℕ} (hn : Even n) :
    MulAction.IsPretransitive (offDiagSymplecticGroup (n + 2)) (HypPair n) where
  exists_smul_eq p q := by
    have hn2 : Even (n + 2) := hn.add (by decide : Even 2)
    rcases exists_mem_offDiagSymplecticGroup_apply_pair_eq_of_symplectic_one hn2 p.property
        q.property with
      ⟨K, hK, h1, h2⟩
    exact ⟨⟨K, hK⟩, Subtype.ext (Prod.ext h1 h2)⟩

/-- When $n$ is even, `BooleanFunction.HypPair n` has cardinality $(2^{n+2} - 1)\, 2^{n+1}$. -/
theorem card_hypPair {n : ℕ} (hn : Even n) :
    Fintype.card (HypPair n) = (2 ^ (n + 2) - 1) * 2 ^ (n + 1) := by
  have hn2 : Even (n + 2) := hn.add (by decide : Even 2)
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun u v : Fin (n + 2) → ZMod 2 ↦ offDiagSymplecticForm (n + 2) u v = 1)),
    Fintype.card_sigma]
  simp_rw [Fintype.card_subtype]
  have hzero : #{v : Fin (n + 2) → ZMod 2 | offDiagSymplecticForm (n + 2) 0 v = 1} = 0 := by
    simp [offDiagSymplecticForm_zero_left]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 2) → ZMod 2)), hzero, zero_add]
  have hterm :
      ∑ u ∈ Finset.univ.erase (0 : Fin (n + 2) → ZMod 2),
          #{v : Fin (n + 2) → ZMod 2 | offDiagSymplecticForm (n + 2) u v = 1} =
        ∑ _u ∈ Finset.univ.erase (0 : Fin (n + 2) → ZMod 2), 2 ^ (n + 1) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    simpa [Nat.add_sub_cancel] using card_filter_offDiagSymplecticForm_eq_one hn2 hu0
  rw [hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul]

/-- Canonical hyperbolic pair `baseHypPair n : HypPair n` lying in the split-off $2$-dimensional
hyperbolic plane of `BooleanFunction.symplecticBlockSplit n`. -/
def baseHypPair (n : ℕ) : HypPair n :=
  ⟨((symplecticBlockSplit n).symm (0, Pi.single 0 1),
    (symplecticBlockSplit n).symm (0, Pi.single 1 1)), by
    rw [offDiagSymplecticForm_symplecticBlockSplit_symm, offDiagSymplecticForm_zero_left, zero_add]
    simp⟩

/-- Definitional unfolding of `BooleanFunction.baseHypPair`. -/
theorem baseHypPair_def (n : ℕ) :
    (baseHypPair n : (Fin (n + 2) → ZMod 2) × (Fin (n + 2) → ZMod 2)) =
      ((symplecticBlockSplit n).symm (0, Pi.single 0 1),
        (symplecticBlockSplit n).symm (0, Pi.single 1 1)) := rfl

/-- First component of `BooleanFunction.baseHypPair n`. -/
@[simp, grind =]
theorem baseHypPair_fst (n : ℕ) :
    (baseHypPair n).val.1 = (symplecticBlockSplit n).symm (0, Pi.single 0 1) := rfl

/-- Second component of `BooleanFunction.baseHypPair n`. -/
@[simp, grind =]
theorem baseHypPair_snd (n : ℕ) :
    (baseHypPair n).val.2 = (symplecticBlockSplit n).symm (0, Pi.single 1 1) := rfl

private lemma stabilizer_baseHypPair_apply_zero_prod {n : ℕ}
    (K : MulAction.stabilizer (offDiagSymplecticGroup (n + 2)) (baseHypPair n))
    (y : Fin 2 → ZMod 2) :
    (K.val : (Fin (n + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + 2) → ZMod 2))
        ((symplecticBlockSplit n).symm (0, y)) =
      (symplecticBlockSplit n).symm (0, y) := by
  have hfst : (K.val : (Fin (n + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + 2) → ZMod 2))
      ((symplecticBlockSplit n).symm (0, Pi.single 0 1)) =
      (symplecticBlockSplit n).symm (0, Pi.single 0 1) := by
    simpa using congrArg (fun p : HypPair n ↦ p.val.1) (MulAction.mem_stabilizer_iff.mp K.property)
  have hsnd : (K.val : (Fin (n + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + 2) → ZMod 2))
      ((symplecticBlockSplit n).symm (0, Pi.single 1 1)) =
      (symplecticBlockSplit n).symm (0, Pi.single 1 1) := by
    simpa using congrArg (fun p : HypPair n ↦ p.val.2) (MulAction.mem_stabilizer_iff.mp K.property)
  have hy : y = y 0 • Pi.single 0 1 + y 1 • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  have hpair : ((0 : Fin n → ZMod 2), y) =
      y 0 • ((0 : Fin n → ZMod 2), Pi.single 0 1) +
        y 1 • ((0 : Fin n → ZMod 2), Pi.single 1 1) := by
    conv_lhs => rw [hy]
    ext i <;> simp
  rw [hpair, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hfst, hsnd]

private lemma symplecticBlockSplit_symm_stabilizerRestrict {n : ℕ}
    (K : MulAction.stabilizer (offDiagSymplecticGroup (n + 2)) (baseHypPair n))
    (x : Fin n → ZMod 2) :
    (symplecticBlockSplit n).symm
        ((symplecticBlockSplit n
          ((K.val : (Fin (n + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + 2) → ZMod 2))
            ((symplecticBlockSplit n).symm (x, 0)))).1, 0) =
      (K.val : (Fin (n + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + 2) → ZMod 2))
        ((symplecticBlockSplit n).symm (x, 0)) := by
  let u := (symplecticBlockSplit n).symm (x, 0)
  let Klin : (Fin (n + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + 2) → ZMod 2) := K.val
  have hpair (k : Fin 2) :
      offDiagSymplecticForm (n + 2) (Klin u) ((symplecticBlockSplit n).symm (0, Pi.single k 1)) =
        0 := by
    have hiso := (mem_offDiagSymplecticGroup_iff.mp K.val.property) u
      ((symplecticBlockSplit n).symm (0, Pi.single k 1))
    rw [← stabilizer_baseHypPair_apply_zero_prod K (Pi.single k 1), hiso,
      offDiagSymplecticForm_symplecticBlockSplit_symm]
    simp [offDiagSymplecticForm_zero_right]
  have h0 : (symplecticBlockSplit n (Klin u)).2 0 = 0 := by
    have h := hpair 1
    rw [offDiagSymplecticForm_symplecticBlockSplit, LinearEquiv.apply_symm_apply] at h
    simpa [offDiagSymplecticForm_zero_right] using h
  have h1 : (symplecticBlockSplit n (Klin u)).2 1 = 0 := by
    have h := hpair 0
    rw [offDiagSymplecticForm_symplecticBlockSplit, LinearEquiv.apply_symm_apply] at h
    simpa [offDiagSymplecticForm_zero_right] using h
  have hsnd : (symplecticBlockSplit n (Klin u)).2 = 0 := by
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hprod : ((symplecticBlockSplit n (Klin u)).1, (0 : Fin 2 → ZMod 2)) =
      symplecticBlockSplit n (Klin u) := Prod.ext rfl hsnd.symm
  rw [hprod, LinearEquiv.symm_apply_apply]

private lemma stabilizer_restrict_symm_apply {n : ℕ}
    (K : MulAction.stabilizer (offDiagSymplecticGroup (n + 2)) (baseHypPair n))
    (x : Fin n → ZMod 2) :
    (symplecticBlockSplit n ((K⁻¹.val : _ ≃ₗ[ZMod 2] _) ((symplecticBlockSplit n).symm
      ((symplecticBlockSplit n ((K.val : _ ≃ₗ[ZMod 2] _)
        ((symplecticBlockSplit n).symm (x, 0)))).1, 0)))).1 = x := by
  rw [symplecticBlockSplit_symm_stabilizerRestrict K x]
  have hinv : (K⁻¹.val : (Fin (n + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + 2) → ZMod 2)) =
      (K.val : (Fin (n + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + 2) → ZMod 2)).symm := rfl
  rw [hinv, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

private lemma stabilizer_restrict_mem {n : ℕ}
    (K : MulAction.stabilizer (offDiagSymplecticGroup (n + 2)) (baseHypPair n))
    (e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (he : ∀ x : Fin n → ZMod 2, e x = (symplecticBlockSplit n
      ((K.val : (Fin (n + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + 2) → ZMod 2))
        ((symplecticBlockSplit n).symm (x, 0)))).1) :
    e ∈ offDiagSymplecticGroup n := by
  rw [mem_offDiagSymplecticGroup_iff]
  intro x y
  calc offDiagSymplecticForm n (e x) (e y)
      = offDiagSymplecticForm (n + 2) ((symplecticBlockSplit n).symm (e x, 0))
          ((symplecticBlockSplit n).symm (e y, 0)) := by
        rw [offDiagSymplecticForm_symplecticBlockSplit_symm]
        simp
    _ = offDiagSymplecticForm (n + 2)
          ((K.val : (Fin (n + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + 2) → ZMod 2))
            ((symplecticBlockSplit n).symm (x, 0)))
          ((K.val : (Fin (n + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + 2) → ZMod 2))
            ((symplecticBlockSplit n).symm (y, 0))) := by
        rw [he x, he y, symplecticBlockSplit_symm_stabilizerRestrict K x,
          symplecticBlockSplit_symm_stabilizerRestrict K y]
    _ = offDiagSymplecticForm (n + 2) ((symplecticBlockSplit n).symm (x, 0))
          ((symplecticBlockSplit n).symm (y, 0)) :=
        (mem_offDiagSymplecticGroup_iff.mp K.val.property) _ _
    _ = offDiagSymplecticForm n x y := by
        rw [offDiagSymplecticForm_symplecticBlockSplit_symm]
        simp

private lemma stabilizer_lift_mem_symplectic {n : ℕ} (H : offDiagSymplecticGroup n) :
    (symplecticBlockSplit n).trans
        ((LinearEquiv.prodCongr H.val (LinearEquiv.refl (ZMod 2) (Fin 2 → ZMod 2))).trans
          (symplecticBlockSplit n).symm) ∈
      offDiagSymplecticGroup (n + 2) := by
  rw [mem_offDiagSymplecticGroup_iff]
  intro u v
  simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
    offDiagSymplecticForm_symplecticBlockSplit_symm]
  rw [(mem_offDiagSymplecticGroup_iff.mp H.property) _ _, ←
      offDiagSymplecticForm_symplecticBlockSplit]

private lemma stabilizer_lift_mem_stabilizer {n : ℕ} (H : offDiagSymplecticGroup n) :
    (⟨(symplecticBlockSplit n).trans
        ((LinearEquiv.prodCongr H.val (LinearEquiv.refl (ZMod 2) (Fin 2 → ZMod 2))).trans
          (symplecticBlockSplit n).symm), stabilizer_lift_mem_symplectic H⟩ :
        offDiagSymplecticGroup (n + 2)) ∈
      MulAction.stabilizer (offDiagSymplecticGroup (n + 2)) (baseHypPair n) := by
  rw [MulAction.mem_stabilizer_iff]
  ext1
  refine Prod.ext ?_ ?_ <;>
    simp only [coe_smul_hypPair, baseHypPair_fst, baseHypPair_snd, LinearEquiv.trans_apply,
      LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, LinearEquiv.apply_symm_apply, map_zero]

/-- Canonical group isomorphism between the stabilizer of `BooleanFunction.baseHypPair n` in
`BooleanFunction.offDiagSymplecticGroup (n + 2)` and `BooleanFunction.offDiagSymplecticGroup n`. -/
def stabilizerBaseHypPairEquiv (n : ℕ) :
    MulAction.stabilizer (offDiagSymplecticGroup (n + 2)) (baseHypPair n) ≃*
      offDiagSymplecticGroup n where
  toFun K :=
    let restrict (L : MulAction.stabilizer (offDiagSymplecticGroup (n + 2)) (baseHypPair n)) :
        (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      { toFun x := (symplecticBlockSplit n
          ((L.val : (Fin (n + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + 2) → ZMod 2))
            ((symplecticBlockSplit n).symm (x, 0)))).1
        map_add' x y := by
          have hpair : (x + y, (0 : Fin 2 → ZMod 2)) = (x, 0) + (y, 0) := by ext <;> simp
          rw [hpair, map_add, map_add, map_add, Prod.fst_add]
        map_smul' c x := by
          have hpair : (c • x, (0 : Fin 2 → ZMod 2)) = c • (x, 0) := by ext <;> simp
          rw [hpair, map_smul, map_smul, map_smul, Prod.smul_fst, RingHom.id_apply] }
    ⟨LinearEquiv.ofLinearMap (restrict K) (restrict K⁻¹)
        (by
          refine LinearMap.ext fun x ↦ ?_
          have h := stabilizer_restrict_symm_apply K⁻¹ x
          rw [inv_inv] at h
          exact h)
        (by
          refine LinearMap.ext fun x ↦ ?_
          exact stabilizer_restrict_symm_apply K x),
      by
        exact stabilizer_restrict_mem K _ fun _ ↦ rfl⟩
  invFun H :=
    ⟨⟨(symplecticBlockSplit n).trans
        ((LinearEquiv.prodCongr H.val (LinearEquiv.refl (ZMod 2) (Fin 2 → ZMod 2))).trans
          (symplecticBlockSplit n).symm),
        by exact stabilizer_lift_mem_symplectic H⟩,
      by exact stabilizer_lift_mem_stabilizer H⟩
  left_inv K := by
    refine Subtype.ext (Subtype.ext (LinearEquiv.ext fun x ↦ ?_))
    have hx : x = (symplecticBlockSplit n).symm ((symplecticBlockSplit n x).1, 0) +
        (symplecticBlockSplit n).symm (0, (symplecticBlockSplit n x).2) := by
      have hsum : ((symplecticBlockSplit n x).1, (0 : Fin 2 → ZMod 2)) +
          ((0 : Fin n → ZMod 2), (symplecticBlockSplit n x).2) = symplecticBlockSplit n x := by
        ext <;> simp
      rw [← map_add, hsum, LinearEquiv.symm_apply_apply]
    change (symplecticBlockSplit n).symm
      ((symplecticBlockSplit n (K.val.val ((symplecticBlockSplit n).symm
        ((symplecticBlockSplit n x).1, 0)))).1,
        (symplecticBlockSplit n x).2) = K.val.val x
    have hsplit : ((symplecticBlockSplit n (K.val.val ((symplecticBlockSplit n).symm
        ((symplecticBlockSplit n x).1, 0)))).1, (symplecticBlockSplit n x).2) =
        ((symplecticBlockSplit n (K.val.val ((symplecticBlockSplit n).symm
          ((symplecticBlockSplit n x).1, 0)))).1, (0 : Fin 2 → ZMod 2)) +
        ((0 : Fin n → ZMod 2), (symplecticBlockSplit n x).2) := by
      ext <;> simp
    rw [hsplit, map_add, symplecticBlockSplit_symm_stabilizerRestrict K _,
      ← stabilizer_baseHypPair_apply_zero_prod K (symplecticBlockSplit n x).2, ← map_add, ← hx]
  right_inv H := by
    refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
    change (symplecticBlockSplit n ((symplecticBlockSplit n).symm
      (H.val (symplecticBlockSplit n ((symplecticBlockSplit n).symm (x, 0))).1,
        (symplecticBlockSplit n ((symplecticBlockSplit n).symm (x, 0))).2))).1 = H.val x
    simp
  map_mul' K₁ K₂ := by
    refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
    change (symplecticBlockSplit n (K₁.val.val (K₂.val.val
      ((symplecticBlockSplit n).symm (x, 0))))).1 =
      (symplecticBlockSplit n (K₁.val.val ((symplecticBlockSplit n).symm
        ((symplecticBlockSplit n (K₂.val.val ((symplecticBlockSplit n).symm (x, 0)))).1, 0)))).1
    rw [symplecticBlockSplit_symm_stabilizerRestrict K₂ x]

/-- Forward evaluation of `BooleanFunction.stabilizerBaseHypPairEquiv`. -/
@[simp, grind =]
theorem stabilizerBaseHypPairEquiv_apply (n : ℕ)
    (K : MulAction.stabilizer (offDiagSymplecticGroup (n + 2)) (baseHypPair n))
    (x : Fin n → ZMod 2) :
    ((stabilizerBaseHypPairEquiv n K : offDiagSymplecticGroup n) :
        (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) x =
      (symplecticBlockSplit n
        ((K.val : (Fin (n + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + 2) → ZMod 2))
          ((symplecticBlockSplit n).symm (x, 0)))).1 := rfl

/-- Inverse evaluation of `BooleanFunction.stabilizerBaseHypPairEquiv`. -/
@[simp, grind =]
theorem stabilizerBaseHypPairEquiv_symm_apply (n : ℕ) (H : offDiagSymplecticGroup n)
    (u : Fin (n + 2) → ZMod 2) :
    (((stabilizerBaseHypPairEquiv n).symm H :
        MulAction.stabilizer (offDiagSymplecticGroup (n + 2)) (baseHypPair n)).val :
        (Fin (n + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + 2) → ZMod 2)) u =
      (symplecticBlockSplit n).symm
        ((H : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (symplecticBlockSplit n u).1,
          (symplecticBlockSplit n u).2) := rfl

end HyperbolicPairsAndStabilizer

section SymplecticGroupCardinality

private lemma finite_linearEquiv_fin_zmod_two (m : ℕ) :
    Finite ((Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2)) :=
  Finite.of_injective (fun e ↦ (e : (Fin m → ZMod 2) → (Fin m → ZMod 2))) DFunLike.coe_injective

/-- Step recurrence for the cardinality of `BooleanFunction.offDiagSymplecticGroup` in even
dimensions: $|\mathrm{Sp}(n + 2, 2)| = (2^{n + 2} - 1)\, 2^{n + 1}\, |\mathrm{Sp}(n, 2)|$. -/
theorem natCard_offDiagSymplecticGroup_add_two (n : ℕ) (hn : Even n) :
    Nat.card (offDiagSymplecticGroup (n + 2)) =
      (2 ^ (n + 2) - 1) * 2 ^ (n + 1) * Nat.card (offDiagSymplecticGroup n) := by
  classical
  have _ : Finite ((Fin (n + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + 2) → ZMod 2)) :=
    finite_linearEquiv_fin_zmod_two (n + 2)
  have _ : Finite ((Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :=
    finite_linearEquiv_fin_zmod_two n
  have _ : Fintype (offDiagSymplecticGroup (n + 2)) := Fintype.ofFinite _
  have _ : Fintype (offDiagSymplecticGroup n) := Fintype.ofFinite _
  have _ := isPretransitive_hypPair hn
  have _ : Fintype (MulAction.orbit (offDiagSymplecticGroup (n + 2)) (baseHypPair n)) :=
    Fintype.ofFinite _
  have _ : Fintype (MulAction.stabilizer (offDiagSymplecticGroup (n + 2)) (baseHypPair n)) :=
    Fintype.ofFinite _
  have horbit :
      Fintype.card (MulAction.orbit (offDiagSymplecticGroup (n + 2)) (baseHypPair n)) =
        Fintype.card (HypPair n) :=
    Fintype.card_congr
      ((Set.equivOfEq (MulAction.orbit_eq_univ
          (offDiagSymplecticGroup (n + 2)) (baseHypPair n))).trans
        (Equiv.Set.univ (HypPair n)))
  have hstab :
      Fintype.card (MulAction.stabilizer (offDiagSymplecticGroup (n + 2)) (baseHypPair n)) =
        Fintype.card (offDiagSymplecticGroup n) :=
    Fintype.card_congr (stabilizerBaseHypPairEquiv n).toEquiv
  have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
    (offDiagSymplecticGroup (n + 2)) (baseHypPair n)
  rw [horbit, hstab, card_hypPair hn] at hos
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact hos.symm

/-- Closed-form cardinality of `BooleanFunction.offDiagSymplecticGroup m` for even $m$ expressed via
`BooleanFunction.offDiagSymplecticGroupOrder`. -/
theorem natCard_offDiagSymplecticGroup_eq_order {m : ℕ} (hm : Even m) :
    Nat.card (offDiagSymplecticGroup m) = offDiagSymplecticGroupOrder m := by
  rcases hm with ⟨k, rfl⟩
  rw [show k + k = 2 * k by omega]
  induction k with
  | zero =>
    rw [mul_zero, offDiagSymplecticGroupOrder_zero]
    exact Nat.card_unique
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega,
      natCard_offDiagSymplecticGroup_add_two (2 * k) (even_two_mul k),
      offDiagSymplecticGroupOrder_add_two (even_two_mul k), ih]

/-- Closed product formula for `Nat.card (offDiagSymplecticGroup m)` when $m$ is even:
$|\mathrm{Sp}(m, 2)| = \prod_{j=0}^{m/2 - 1} (2^{2(j+1)} - 1)\, 2^{2(j+1)-1}$. -/
theorem natCard_offDiagSymplecticGroup {m : ℕ} (hm : Even m) :
    Nat.card (offDiagSymplecticGroup m) =
      ∏ j ∈ Finset.range (m / 2), ((2 ^ (2 * (j + 1)) - 1) * 2 ^ (2 * (j + 1) - 1)) :=
  (natCard_offDiagSymplecticGroup_eq_order hm).trans (offDiagSymplecticGroupOrder_def m)

/-- Closed product formula for `Fintype.card (offDiagSymplecticGroup m)` when $m$ is even. -/
theorem card_offDiagSymplecticGroup {m : ℕ} (hm : Even m)
    [Fintype (offDiagSymplecticGroup m)] :
    Fintype.card (offDiagSymplecticGroup m) =
      ∏ j ∈ Finset.range (m / 2), ((2 ^ (2 * (j + 1)) - 1) * 2 ^ (2 * (j + 1) - 1)) := by
  rw [Fintype.card_eq_nat_card]
  exact natCard_offDiagSymplecticGroup hm

/-- The cardinality of `BooleanFunction.offDiagSymplecticGroup m` is strictly positive for every
$m \in \mathbb{N}$. -/
theorem zero_lt_natCard_offDiagSymplecticGroup (m : ℕ) :
    0 < Nat.card (offDiagSymplecticGroup m) := by
  have _ : Finite ((Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2)) :=
    finite_linearEquiv_fin_zmod_two m
  exact Nat.card_pos

end SymplecticGroupCardinality

section WitnessesAndSharpness

/-- Concrete evaluation at $m = 0$: $|\mathrm{Sp}(0, 2)| = 1$. -/
theorem natCard_offDiagSymplecticGroup_zero : Nat.card (offDiagSymplecticGroup 0) = 1 := by
  rw [natCard_offDiagSymplecticGroup (by decide : Even 0)]
  norm_num

/-- Concrete evaluation at $m = 2$: $|\mathrm{Sp}(2, 2)| = 6$. -/
theorem natCard_offDiagSymplecticGroup_two : Nat.card (offDiagSymplecticGroup 2) = 6 := by
  rw [natCard_offDiagSymplecticGroup (by decide : Even 2)]
  norm_num

/-- Concrete evaluation at $m = 4$: $|\mathrm{Sp}(4, 2)| = 720$. -/
theorem natCard_offDiagSymplecticGroup_four : Nat.card (offDiagSymplecticGroup 4) = 720 := by
  rw [natCard_offDiagSymplecticGroup (by decide : Even 4)]
  norm_num [Finset.prod_range_succ]

private lemma zmod_two_ne_zero_iff {c : ZMod 2} : c ≠ 0 ↔ c = 1 := by
  fin_cases c
  · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h zero_ne_one⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ one_ne_zero⟩

private lemma eq_const_allOnesForm_of_forall_offDiagSymplecticForm_eq_zero {m : ℕ}
    {u : Fin m → ZMod 2} (h : ∀ v : Fin m → ZMod 2, offDiagSymplecticForm m u v = 0) :
    ∀ k : Fin m, u k = allOnesForm u := by
  intro k
  have hk := h (Pi.single k 1)
  rw [offDiagSymplecticForm_single_right] at hk
  simpa [← add_assoc, CharTwo.add_self_eq_zero] using congr_arg (fun z ↦ allOnesForm u + z) hk

/-- For odd $m$, every element of `BooleanFunction.offDiagSymplecticGroup m` fixes the all-ones
vector $\mathbf{1}_m$. -/
theorem offDiagSymplecticGroup_apply_ones_of_odd {m : ℕ} (hm : Odd m)
    (K : offDiagSymplecticGroup m) : K.val (fun _ ↦ 1) = fun _ ↦ 1 := by
  have hm1 : 1 ≤ m := by rcases hm with ⟨k, rfl⟩; omega
  have hrad : ∀ v : Fin m → ZMod 2, offDiagSymplecticForm m (K.val (fun _ ↦ 1)) v = 0 := by
    intro v
    have hv := (mem_offDiagSymplecticGroup_iff.mp K.property) (fun _ ↦ 1) (K.val.symm v)
    rw [LinearEquiv.apply_symm_apply, offDiagSymplecticForm_ones_left_of_odd hm] at hv
    exact hv
  have hconst := eq_const_allOnesForm_of_forall_offDiagSymplecticForm_eq_zero hrad
  have hne : K.val (fun _ ↦ 1) ≠ 0 := by
    intro h0
    have h1 : (fun _ : Fin m ↦ (1 : ZMod 2)) = 0 := K.val.injective (h0.trans (map_zero K.val).symm)
    exact one_ne_zero (congr_fun h1 ⟨0, hm1⟩)
  have hall : allOnesForm (K.val (fun _ ↦ 1)) = 1 := by
    by_contra hall0
    have hallz : allOnesForm (K.val (fun _ ↦ 1)) = 0 := by
      by_contra hne0
      exact hall0 (zmod_two_ne_zero_iff.mp hne0)
    exact hne (funext fun k ↦ (hconst k).trans hallz)
  ext k
  rw [hconst k, hall]

/-- At odd dimension $m = 3$, no element of `BooleanFunction.offDiagSymplecticGroup 3` maps the
nonzero all-ones vector $\mathbf{1}_3$ to $e_0$. -/
theorem not_exists_mem_offDiagSymplecticGroup_three_apply_ones :
    ¬ ∃ K ∈ offDiagSymplecticGroup 3, K (fun _ ↦ 1) = Pi.single 0 1 := by
  rintro ⟨K, hK, heq⟩
  have hfix := offDiagSymplecticGroup_apply_ones_of_odd (by decide : Odd 3) ⟨K, hK⟩
  have h1 : (1 : ZMod 2) = 0 := by
    simpa [Pi.single_apply] using congr_fun (hfix.symm.trans heq) 1
  exact one_ne_zero h1

/-- Left action of `BooleanFunction.offDiagSymplecticGroup m` on nonzero vectors in
$\mathbb{F}_2^m$. -/
instance instMulActionOffDiagSymplecticGroupNonzeroVec (m : ℕ) :
    MulAction (offDiagSymplecticGroup m) {x : Fin m → ZMod 2 // x ≠ 0} where
  smul K x := ⟨K.val x.val, fun h ↦ x.property (K.val.injective (h.trans (map_zero K.val).symm))⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

/-- Underlying vector of `K • x` for `K : offDiagSymplecticGroup m` and a nonzero vector `x`. -/
@[simp, grind =]
theorem coe_smul_nonzeroVec {m : ℕ} (K : offDiagSymplecticGroup m)
    (x : {x : Fin m → ZMod 2 // x ≠ 0}) :
    ((K • x : {x : Fin m → ZMod 2 // x ≠ 0}) : Fin m → ZMod 2) = K.val x.val := rfl

/-- For even $m$, `BooleanFunction.offDiagSymplecticGroup m` acts pretransitively on nonzero
vectors in $\mathbb{F}_2^m$. -/
theorem isPretransitive_offDiagSymplecticGroup_nonzero {m : ℕ} (hm : Even m) :
    MulAction.IsPretransitive (offDiagSymplecticGroup m) {x : Fin m → ZMod 2 // x ≠ 0} where
  exists_smul_eq x y := by
    rcases exists_mem_offDiagSymplecticGroup_apply_eq hm x.property y.property with ⟨K, hK, hxy⟩
    exact ⟨⟨K, hK⟩, Subtype.ext hxy⟩

/-- Odd-dimension sharpness witness: at $m = 3$, `BooleanFunction.offDiagSymplecticGroup 3` does
not act pretransitively on nonzero vectors in $\mathbb{F}_2^3$. -/
theorem not_isPretransitive_offDiagSymplecticGroup_three :
    ¬ MulAction.IsPretransitive (offDiagSymplecticGroup 3) {x : Fin 3 → ZMod 2 // x ≠ 0} := by
  intro htrans
  have h1ne : (fun _ : Fin 3 ↦ (1 : ZMod 2)) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h (0 : Fin 3))
  have h0ne : (Pi.single (0 : Fin 3) (1 : ZMod 2) : Fin 3 → ZMod 2) ≠ 0 := by
    intro h
    have h0 := congr_fun h (0 : Fin 3)
    simp at h0
  rcases htrans.exists_smul_eq ⟨fun _ ↦ 1, h1ne⟩ ⟨Pi.single 0 1, h0ne⟩ with ⟨K, hK⟩
  exact not_exists_mem_offDiagSymplecticGroup_three_apply_ones
    ⟨K.val, K.property, congrArg Subtype.val hK⟩

/-- At odd dimension $m = 1$, `BooleanFunction.offDiagSymplecticGroup 1` is trivial of cardinality
$1$. -/
theorem natCard_offDiagSymplecticGroup_one : Nat.card (offDiagSymplecticGroup 1) = 1 := by
  have hsub : Subsingleton (offDiagSymplecticGroup 1) := by
    refine ⟨fun K₁ K₂ ↦ Subtype.ext (LinearEquiv.ext fun x ↦ ?_)⟩
    have hfix₁ := offDiagSymplecticGroup_apply_ones_of_odd (by decide : Odd 1) K₁
    have hfix₂ := offDiagSymplecticGroup_apply_ones_of_odd (by decide : Odd 1) K₂
    have hx : x = x (0 : Fin 1) • (fun _ : Fin 1 ↦ (1 : ZMod 2)) := by
      ext i
      fin_cases i
      simp
    rw [hx, map_smul, map_smul, hfix₁, hfix₂]
  exact Nat.card_unique

private def finThreeBasisVec₁ : Fin 3 → ZMod 2 := Pi.single 0 1 + Pi.single 1 1

private def finThreeBasisVec₂ : Fin 3 → ZMod 2 := Pi.single 0 1 + Pi.single 2 1

private lemma finThree_decomp (x : Fin 3 → ZMod 2) :
    (x 0 + x 2) • finThreeBasisVec₁ + (x 0 + x 1) • finThreeBasisVec₂ +
        (x 0 + x 1 + x 2) • (fun _ ↦ 1) = x := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  have h3 : (3 : ZMod 2) = 1 := rfl
  ext i
  fin_cases i <;>
    · simp [finThreeBasisVec₁, finThreeBasisVec₂]
      ring_nf
      simp [h2, h3]

private lemma offDiagSymplecticForm_finThreeBasis :
    offDiagSymplecticForm 3 finThreeBasisVec₁ finThreeBasisVec₂ = 1 := by
  rw [offDiagSymplecticForm_eq_allOnesForm_mul_add_dotProduct]
  have ha1 : allOnesForm finThreeBasisVec₁ = 0 := by
    simp [finThreeBasisVec₁, CharTwo.add_self_eq_zero]
  have ha2 : allOnesForm finThreeBasisVec₂ = 0 := by
    simp [finThreeBasisVec₂, CharTwo.add_self_eq_zero]
  rw [ha1, ha2, zero_mul, zero_add]
  simp [finThreeBasisVec₁, finThreeBasisVec₂, dotProduct, Fin.sum_univ_three]

private lemma offDiagSymplecticForm_finThree_formula (x y : Fin 3 → ZMod 2) :
    offDiagSymplecticForm 3 x y =
      (x 0 + x 2) * (y 0 + y 1) + (x 0 + x 1) * (y 0 + y 2) := by
  rw [offDiagSymplecticForm_eq_allOnesForm_mul_add_dotProduct, allOnesForm_def, allOnesForm_def,
    dotProduct, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  generalize x 0 = x0, x 1 = x1, x 2 = x2, y 0 = y0, y 1 = y1, y 2 = y2
  rw [show (x0 + x1 + x2) * (y0 + y1 + y2) + (x0 * y0 + x1 * y1 + x2 * y2) =
      (x0 + x2) * (y0 + y1) + (x0 + x1) * (y0 + y2) +
        (x1 * y1 + x1 * y1) + (x2 * y2 + x2 * y2) by ring,
    CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero]

private lemma offDiagSymplecticForm_finThree_lincomb {v₁ v₂ : Fin 3 → ZMod 2}
    (hv : offDiagSymplecticForm 3 v₁ v₂ = 1) (a₁ b₁ c₁ a₂ b₂ c₂ : ZMod 2) :
    offDiagSymplecticForm 3 (a₁ • v₁ + b₁ • v₂ + c₁ • (fun _ ↦ 1))
        (a₂ • v₁ + b₂ • v₂ + c₂ • (fun _ ↦ 1)) =
      a₁ * b₂ + b₁ * a₂ := by
  have hv21 : offDiagSymplecticForm 3 v₂ v₁ = 1 := by rw [offDiagSymplecticForm_comm, hv]
  have h1r (u : Fin 3 → ZMod 2) : offDiagSymplecticForm 3 u (fun _ ↦ 1) = 0 := by
    rw [offDiagSymplecticForm_comm, offDiagSymplecticForm_ones_left_of_odd (by decide : Odd 3)]
  simp only [offDiagSymplecticForm_add_left, offDiagSymplecticForm_add_right,
    offDiagSymplecticForm_smul_left, offDiagSymplecticForm_smul_right,
    offDiagSymplecticForm_self, offDiagSymplecticForm_ones_left_of_odd (by decide : Odd 3),
    h1r, hv, hv21, mul_one, mul_zero, add_zero, zero_add]
  ring

private def sympThreeLinearMap (p : HypPair 1) : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun x := (x 0 + x 2) • p.val.1 + (x 0 + x 1) • p.val.2 + (x 0 + x 1 + x 2) • (fun _ ↦ 1)
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  map_smul' c x := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private lemma sympThreeLinearMap_apply (p : HypPair 1) (x : Fin 3 → ZMod 2) :
    sympThreeLinearMap p x =
      (x 0 + x 2) • p.val.1 + (x 0 + x 1) • p.val.2 + (x 0 + x 1 + x 2) • (fun _ ↦ 1) := rfl

private lemma sympThreeLinearMap_injective (p : HypPair 1) :
    Function.Injective (sympThreeLinearMap p) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hfx_v2 := congr_arg (fun z ↦ offDiagSymplecticForm 3 z p.val.2) hx
  have hfx_v1 := congr_arg (fun z ↦ offDiagSymplecticForm 3 z p.val.1) hx
  have hv12 : offDiagSymplecticForm 3 p.val.1 p.val.2 = 1 := p.property
  have hv21 : offDiagSymplecticForm 3 p.val.2 p.val.1 = 1 := by
      rw [offDiagSymplecticForm_comm, hv12]
  simp only [sympThreeLinearMap_apply, offDiagSymplecticForm_add_left,
    offDiagSymplecticForm_smul_left, offDiagSymplecticForm_self,
    offDiagSymplecticForm_ones_left_of_odd (by decide : Odd 3), offDiagSymplecticForm_zero_left,
    hv12, mul_one, mul_zero, add_zero] at hfx_v2
  simp only [sympThreeLinearMap_apply, offDiagSymplecticForm_add_left,
    offDiagSymplecticForm_smul_left, offDiagSymplecticForm_self,
    offDiagSymplecticForm_ones_left_of_odd (by decide : Odd 3), offDiagSymplecticForm_zero_left,
    hv21, mul_one, mul_zero, add_zero, zero_add] at hfx_v1
  have hones : (x 0 + x 1 + x 2) • (fun _ : Fin 3 ↦ (1 : ZMod 2)) = 0 := by
    simpa [sympThreeLinearMap_apply, hfx_v2, hfx_v1] using hx
  have hsum0 : x 0 + x 1 + x 2 = 0 := by simpa using congr_fun hones 0
  have hx1 : x 1 = 0 := by
    calc x 1 = (x 0 + x 1 + x 2) - (x 0 + x 2) := by ring
      _ = 0 := by rw [hsum0, hfx_v2, sub_self]
  have hx0 : x 0 = 0 := by simpa [hx1] using hfx_v1
  have hx2 : x 2 = 0 := by simpa [hx0] using hfx_v2
  ext i
  fin_cases i <;> simp [hx0, hx1, hx2]

private noncomputable def sympThreeOfHypPair (p : HypPair 1) : offDiagSymplecticGroup 3 :=
  ⟨LinearEquiv.ofBijective (sympThreeLinearMap p)
      ((Fintype.bijective_iff_injective_and_card (sympThreeLinearMap p)).mpr
        ⟨sympThreeLinearMap_injective p, rfl⟩),
    by
      rw [mem_offDiagSymplecticGroup_iff]
      intro x y
      rw [LinearEquiv.ofBijective_apply, LinearEquiv.ofBijective_apply,
        sympThreeLinearMap_apply, sympThreeLinearMap_apply,
        offDiagSymplecticForm_finThree_lincomb p.property, offDiagSymplecticForm_finThree_formula]⟩

private noncomputable def offDiagSymplecticGroupThreeEquivHypPair :
    offDiagSymplecticGroup 3 ≃ HypPair 1 where
  toFun K := ⟨(K.val finThreeBasisVec₁, K.val finThreeBasisVec₂), by
    rw [(mem_offDiagSymplecticGroup_iff.mp K.property) _ _, offDiagSymplecticForm_finThreeBasis]⟩
  invFun := sympThreeOfHypPair
  left_inv K := by
    ext x
    have hfix := offDiagSymplecticGroup_apply_ones_of_odd (by decide : Odd 3) K
    have happ :
        (sympThreeOfHypPair
            ⟨(K.val finThreeBasisVec₁, K.val finThreeBasisVec₂), by
              rw [(mem_offDiagSymplecticGroup_iff.mp K.property) _ _,
                offDiagSymplecticForm_finThreeBasis]⟩).val x =
          (x 0 + x 2) • K.val finThreeBasisVec₁ + (x 0 + x 1) • K.val finThreeBasisVec₂ +
            (x 0 + x 1 + x 2) • (fun _ ↦ 1) := rfl
    rw [happ]
    conv_lhs => rw [← hfix]
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add, finThree_decomp x]
  right_inv p := by
    ext i
    · change (finThreeBasisVec₁ 0 + finThreeBasisVec₁ 2) • p.val.1 i +
          (finThreeBasisVec₁ 0 + finThreeBasisVec₁ 1) • p.val.2 i +
          (finThreeBasisVec₁ 0 + finThreeBasisVec₁ 1 + finThreeBasisVec₁ 2) • (1 : ZMod 2) =
        p.val.1 i
      simp [finThreeBasisVec₁, CharTwo.add_self_eq_zero]
    · change (finThreeBasisVec₂ 0 + finThreeBasisVec₂ 2) • p.val.1 i +
          (finThreeBasisVec₂ 0 + finThreeBasisVec₂ 1) • p.val.2 i +
          (finThreeBasisVec₂ 0 + finThreeBasisVec₂ 1 + finThreeBasisVec₂ 2) • (1 : ZMod 2) =
        p.val.2 i
      simp [finThreeBasisVec₂, CharTwo.add_self_eq_zero]

private lemma card_hypPair_one : Fintype.card (HypPair 1) = 24 := by
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun u v : Fin 3 → ZMod 2 ↦ offDiagSymplecticForm 3 u v = 1)),
    Fintype.card_sigma]
  simp_rw [Fintype.card_subtype]
  have hzero : #{v : Fin 3 → ZMod 2 | offDiagSymplecticForm 3 0 v = 1} = 0 := by
    simp [offDiagSymplecticForm_zero_left]
  have hones : #{v : Fin 3 → ZMod 2 | offDiagSymplecticForm 3 (fun _ ↦ 1) v = 1} = 0 := by
    simp [offDiagSymplecticForm_ones_left_of_odd (by decide : Odd 3)]
  have h1ne : (fun _ : Fin 3 ↦ (1 : ZMod 2)) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h (0 : Fin 3))
  have hother (u : Fin 3 → ZMod 2) (hu0 : u ≠ 0) (hu1 : u ≠ fun _ ↦ 1) :
      #{v : Fin 3 → ZMod 2 | offDiagSymplecticForm 3 u v = 1} = 4 := by
    have hex : ∃ w : Fin 3 → ZMod 2, offDiagSymplecticForm 3 u w = 1 := by
      by_contra! h
      have hz : ∀ v : Fin 3 → ZMod 2, offDiagSymplecticForm 3 u v = 0 := fun v ↦ by
        by_contra hne
        exact h v (zmod_two_ne_zero_iff.mp hne)
      have hc := eq_const_allOnesForm_of_forall_offDiagSymplecticForm_eq_zero hz
      by_cases hall : allOnesForm u = 0
      · exact hu0 (funext fun k ↦ (hc k).trans hall)
      · exact hu1 (funext fun k ↦ (hc k).trans (zmod_two_ne_zero_iff.mp hall))
    rcases hex with ⟨w, hw⟩
    have hbij : #{v : Fin 3 → ZMod 2 | offDiagSymplecticForm 3 u v = 0} =
        #{v : Fin 3 → ZMod 2 | offDiagSymplecticForm 3 u v = 1} := by
      refine Finset.card_bij (fun v _ ↦ v + w) (fun v hv ↦ ?_)
        (fun _ _ _ _ h ↦ add_right_cancel h) (fun z hz ↦ ?_)
      · simp only [mem_filter, mem_univ, true_and] at hv ⊢
        rw [offDiagSymplecticForm_add_right, hv, hw, zero_add]
      · simp only [mem_filter, mem_univ, true_and] at hz
        refine ⟨z + w, ?_, by ext i; simp [add_assoc, CharTwo.add_self_eq_zero]⟩
        simp only [mem_filter, mem_univ, true_and]
        rw [offDiagSymplecticForm_add_right, hz, hw, CharTwo.add_self_eq_zero]
    have hnot : univ.filter (fun v : Fin 3 → ZMod 2 ↦ ¬ offDiagSymplecticForm 3 u v = 0) =
        univ.filter (fun v : Fin 3 → ZMod 2 ↦ offDiagSymplecticForm 3 u v = 1) := by
      ext v
      simp [zmod_two_ne_zero_iff]
    have hsum := Finset.card_filter_add_card_filter_not
      (fun v : Fin 3 → ZMod 2 ↦ offDiagSymplecticForm 3 u v = 0)
      (s := (univ : Finset (Fin 3 → ZMod 2)))
    rw [hnot, hbij, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hsum
    omega
  let S := (Finset.univ.erase (0 : Fin 3 → ZMod 2)).erase (fun _ ↦ 1)
  have h1mem : (fun _ : Fin 3 ↦ (1 : ZMod 2)) ∈ Finset.univ.erase (0 : Fin 3 → ZMod 2) :=
    Finset.mem_erase.mpr ⟨h1ne, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 3 → ZMod 2)), hzero, zero_add,
    ← Finset.add_sum_erase _ _ h1mem, hones, zero_add]
  have hsumS :
      ∑ u ∈ S, #{v : Fin 3 → ZMod 2 | offDiagSymplecticForm 3 u v = 1} = ∑ _u ∈ S, 4 :=
    Finset.sum_congr rfl fun u hu ↦
      hother u (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1 (Finset.mem_erase.mp hu).1
  rw [hsumS, Finset.sum_const, smul_eq_mul]
  have hcardS : S.card = 6 := by
    rw [Finset.card_erase_of_mem h1mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  rw [hcardS]

/-- At odd dimension $m = 3$, `BooleanFunction.offDiagSymplecticGroup 3` has cardinality $24$. -/
theorem natCard_offDiagSymplecticGroup_three : Nat.card (offDiagSymplecticGroup 3) = 24 := by
  rw [Nat.card_congr offDiagSymplecticGroupThreeEquivHypPair, Nat.card_eq_fintype_card,
    card_hypPair_one]

/-- Odd-dimension sharpness: at $m = 3$, the true cardinality $24$ of
`BooleanFunction.offDiagSymplecticGroup 3` differs from
`BooleanFunction.offDiagSymplecticGroupOrder 3` ($6$). -/
theorem natCard_offDiagSymplecticGroup_three_ne_order :
    Nat.card (offDiagSymplecticGroup 3) ≠ offDiagSymplecticGroupOrder 3 := by
  rw [natCard_offDiagSymplecticGroup_three, offDiagSymplecticGroupOrder_def]
  norm_num

/-- Odd-dimension sharpness: the even-dimension $+2$ recurrence fails between odd dimensions $m = 1$
and $m = 3$ ($24 \ne 28$). -/
theorem natCard_offDiagSymplecticGroup_three_ne_step :
    Nat.card (offDiagSymplecticGroup 3) ≠
      (2 ^ (1 + 2) - 1) * 2 ^ (1 + 1) * Nat.card (offDiagSymplecticGroup 1) := by
  rw [natCard_offDiagSymplecticGroup_three, natCard_offDiagSymplecticGroup_one]
  norm_num

end WitnessesAndSharpness

end BooleanFunction
