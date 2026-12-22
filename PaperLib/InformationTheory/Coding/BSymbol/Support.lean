module

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.BSymbol
public import PaperLib.InformationTheory.Coding.BSymbolBounds
public import PaperLib.InformationTheory.Coding.BSymbolSingleton

/-!
# b-Symbol Supports, Cyclic Shift Invariance, Monotonicity, and Weight Enumerators

Supplementary API for `TauCeti.bSymbolRead`, `TauCeti.bSymbolWeight`, `TauCeti.bSymbolDist`,
`TauCeti.bSymbolMinDist`, `TauCeti.bSymbolWeightDistribution`, and `TauCeti.bSymbolWeightPolynomial`
(`PaperLib.InformationTheory.Coding.BSymbol`, `BSymbolBounds`, `BSymbolSingleton`):

1. **Shift compatibility and `b`-symbol supports (`InformationTheory.bSymbolSupport`)**: connects
   `TauCeti.bSymbolRead` and `cyclicShiftPerm` / `cyclicShiftEquiv`, defines the `b`-symbol support
   `I_b(x) = {i : bSymbolRead b n x i ≠ 0}` with `(bSymbolSupport b x).card = bSymbolWeight b x`,
   and proves monotonicity, full-length threshold `n ≤ b → x ≠ 0 → bSymbolWeight b x = n`,
   cyclic shift invariance, and strict step growth `bSymbolWeight_lt_succ_of_lt_card`.
2. **Minimum `b`-symbol distance monotonicity and finite-code enumerators**: proves monotonicity
   `bSymbolMinDist_mono` and Wei-style strict monotonicity `bSymbolMinDist_lt_succ` /
   `bSymbolMinDist_strictMonoOn` up to `Module.finrank F C`, together with finite-code counting
   formulas for `TauCeti.bSymbolWeightDistribution` and `TauCeti.bSymbolWeightPolynomial`.
3. **Binary and sharpness witnesses** on `ZMod 2`: `bSymbolWeight_two_single_fin_three` and
   `bSymbolMinDist_not_lt_succ_at_finrank`.

## Main declarations

* `InformationTheory.cyclicShiftPerm_pow_apply_val`, `InformationTheory.leftCyclicShift_pow_apply`,
  `InformationTheory.bSymbolRead_comp_cyclicShiftPerm`,
  `InformationTheory.bSymbolRead_comp_cyclicShiftPerm_symm`,
  `InformationTheory.ker_bSymbolReadLinearMap_eq_bot`.
* `InformationTheory.bSymbolSupport`, `InformationTheory.bSymbolSupport_def`,
  `InformationTheory.mem_bSymbolSupport_iff`,
  `InformationTheory.mem_bSymbolSupport_iff_leftCyclicShift`,
  `InformationTheory.bSymbolSupport_zero`, `InformationTheory.bSymbolSupport_zero_left`,
  `InformationTheory.bSymbolSupport_one`, `InformationTheory.bSymbolSupport_mono`,
  `InformationTheory.card_bSymbolSupport`.
* `InformationTheory.bSymbolWeight_zero_left`, `InformationTheory.bSymbolWeight_mono`,
  `InformationTheory.bSymbolWeight_eq_card_of_le`, `InformationTheory.bSymbolDist_zero_width`,
  `InformationTheory.bSymbolWeight_smul`, `InformationTheory.bSymbolWeight_comp_cyclicShiftPerm`,
  `InformationTheory.bSymbolWeight_cyclicShift`, `InformationTheory.bSymbolWeight_leftCyclicShift`,
  `InformationTheory.bSymbolWeight_lt_succ_of_lt_card`.
* `InformationTheory.bSymbolMinDist_zero_width`, `InformationTheory.bSymbolMinDist_mono`,
  `InformationTheory.bSymbolMinDist_lt_succ`, `InformationTheory.bSymbolMinDist_strictMonoOn`.
* `InformationTheory.bSymbolWeightDistribution_eq_card_filter`,
  `InformationTheory.bSymbolWeightDistribution_eq_weightDistribution_image`,
  `InformationTheory.bSymbolWeightDistribution_eq_zero_of_card_lt`,
  `InformationTheory.bSymbolWeightDistribution_zero`,
  `InformationTheory.bSymbolWeightDistribution_one`,
  `InformationTheory.bSymbolWeightDistribution_ne_zero_iff`,
  `InformationTheory.sum_bSymbolWeightDistribution`,
  `InformationTheory.bSymbolWeightPolynomial_one`,
  `InformationTheory.bSymbolWeightPolynomial_eq_weightPolynomial_image`,
  `InformationTheory.eval_one_bSymbolWeightPolynomial`,
  `InformationTheory.bSymbolWeightPolynomial_eq_sum_X_pow`,
  `InformationTheory.bSymbolMinDist_eq_sInf_bSymbolWeightDistribution`.
* `InformationTheory.bSymbolWeight_two_single_fin_three`,
  `InformationTheory.bSymbolMinDist_not_lt_succ_at_finrank`.

## References

* Hongwei Zhu, Minjia Shi, *The b-symbol weight hierarchy of the Kasami codes*, arXiv:2112.04019
  (2021) (source licensed under CC0 1.0).
-/

public section

open Finset TauCeti

namespace InformationTheory

/-! ### Shift compatibility and `b`-symbol supports -/

section BSymbolSupport

variable {α : Type*}

/-- Iterated application of `cyclicShiftPerm n` shifts index `i` by `k` modulo `n`. -/
theorem cyclicShiftPerm_pow_apply_val {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    (((cyclicShiftPerm n) ^ k) i : ℕ) = ((i : ℕ) + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

/-- Iterated left cyclic shifts evaluate `x` at `(cyclicShiftPerm n ^ k) i`. -/
theorem leftCyclicShift_pow_apply {R : Type*} [Semiring R] {n k : ℕ} (x : Fin n → R)
    (i : Fin n) :
    (((cyclicShiftEquiv R n).symm ^ k) x) i = x ((cyclicShiftPerm n ^ k) i) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, cyclicShiftEquiv_symm_apply]
    exact ih (cyclicShiftPerm n i)

/-- Precomposing by `cyclicShiftPerm n` commutes with `TauCeti.bSymbolRead`. -/
theorem bSymbolRead_comp_cyclicShiftPerm (b : ℕ) {n : ℕ} (x : Fin n → α) (i : Fin n) :
    bSymbolRead b n (fun k ↦ x (cyclicShiftPerm n k)) i =
      bSymbolRead b n x (cyclicShiftPerm n i) := by
  funext j
  rw [bSymbolRead_apply, bSymbolRead_apply, ← Equiv.Perm.mul_apply, ← pow_succ', pow_succ,
    Equiv.Perm.mul_apply]

/-- Precomposing by `(cyclicShiftPerm n).symm` commutes with `TauCeti.bSymbolRead`. -/
theorem bSymbolRead_comp_cyclicShiftPerm_symm (b : ℕ) {n : ℕ} (x : Fin n → α) (i : Fin n) :
    bSymbolRead b n (fun k ↦ x ((cyclicShiftPerm n).symm k)) i =
      bSymbolRead b n x ((cyclicShiftPerm n).symm i) := by
  funext j
  rw [bSymbolRead_apply, bSymbolRead_apply]
  congr 1
  change ((cyclicShiftPerm n)⁻¹ * cyclicShiftPerm n ^ (j : ℕ)) i =
    (cyclicShiftPerm n ^ (j : ℕ)) ((cyclicShiftPerm n)⁻¹ i)
  have hcomm : (cyclicShiftPerm n)⁻¹ * cyclicShiftPerm n ^ (j : ℕ) =
      cyclicShiftPerm n ^ (j : ℕ) * (cyclicShiftPerm n)⁻¹ :=
    (Commute.inv_left (Commute.pow_right rfl (j : ℕ))).eq
  rw [hcomm, Equiv.Perm.mul_apply]

/-- For `1 ≤ b`, `TauCeti.bSymbolReadLinearMap b n R R` has trivial kernel. -/
@[simp]
theorem ker_bSymbolReadLinearMap_eq_bot (R : Type*) [Semiring R] {b n : ℕ} (hb : 1 ≤ b) :
    LinearMap.ker (bSymbolReadLinearMap b n R R) = ⊥ :=
  LinearMap.ker_eq_bot_of_injective (bSymbolRead_injective hb n R)

/-- The `b`-symbol support `I_b(x) ⊆ Fin n`: indices `i` where `bSymbolRead b n x i` is nonzero. -/
def bSymbolSupport [Zero α] [DecidableEq α] (b : ℕ) {n : ℕ} (x : Fin n → α) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ bSymbolRead b n x i ≠ 0

/-- Definitional expansion of `InformationTheory.bSymbolSupport`. -/
theorem bSymbolSupport_def [Zero α] [DecidableEq α] (b : ℕ) {n : ℕ} (x : Fin n → α) :
    bSymbolSupport b x = Finset.univ.filter fun i : Fin n ↦ bSymbolRead b n x i ≠ 0 := by
  rfl

/-- Membership characterization of `InformationTheory.bSymbolSupport`. -/
@[simp, grind =]
theorem mem_bSymbolSupport_iff [Zero α] [DecidableEq α] {b n : ℕ} {x : Fin n → α} {i : Fin n} :
    i ∈ bSymbolSupport b x ↔ ∃ j : Fin b, x ((cyclicShiftPerm n ^ (j : ℕ)) i) ≠ 0 := by
  simp [bSymbolSupport, bSymbolRead_apply, funext_iff]

/-- Over a semiring `R`, `i ∈ bSymbolSupport b x` iff some iterated left shift of `x` is nonzero
at `i`. -/
theorem mem_bSymbolSupport_iff_leftCyclicShift {R : Type*} [Semiring R] [DecidableEq R]
    {b n : ℕ} {x : Fin n → R} {i : Fin n} :
    i ∈ bSymbolSupport b x ↔ ∃ j : Fin b, (((cyclicShiftEquiv R n).symm ^ (j : ℕ)) x) i ≠ 0 := by
  simp [mem_bSymbolSupport_iff, leftCyclicShift_pow_apply]

/-- The `b`-symbol support of `0` is empty. -/
@[simp]
theorem bSymbolSupport_zero [Zero α] [DecidableEq α] (b n : ℕ) :
    bSymbolSupport b (0 : Fin n → α) = ∅ := by
  simp [bSymbolSupport, bSymbolRead_zero]

/-- The `0`-symbol support of any word is empty. -/
@[simp]
theorem bSymbolSupport_zero_left [Zero α] [DecidableEq α] {n : ℕ} (x : Fin n → α) :
    bSymbolSupport 0 x = ∅ := by
  ext i
  simp [mem_bSymbolSupport_iff]

/-- The `1`-symbol support equals the ordinary coordinate support. -/
@[simp]
theorem bSymbolSupport_one [Zero α] [DecidableEq α] {n : ℕ} (x : Fin n → α) :
    bSymbolSupport 1 x = Finset.univ.filter fun i : Fin n ↦ x i ≠ 0 := by
  ext i
  simp [mem_bSymbolSupport_iff]

/-- Monotonicity of `bSymbolSupport` in `b`. -/
theorem bSymbolSupport_mono [Zero α] [DecidableEq α] {b₁ b₂ n : ℕ} (hb : b₁ ≤ b₂)
    (x : Fin n → α) : bSymbolSupport b₁ x ⊆ bSymbolSupport b₂ x := by
  intro i hi
  obtain ⟨j, hj⟩ := mem_bSymbolSupport_iff.mp hi
  exact mem_bSymbolSupport_iff.mpr ⟨Fin.castLE hb j, hj⟩

/-- `(bSymbolSupport b x).card = bSymbolWeight b x`. -/
@[simp]
theorem card_bSymbolSupport [Zero α] [DecidableEq α] (b : ℕ) {n : ℕ} (x : Fin n → α) :
    (bSymbolSupport b x).card = bSymbolWeight b x := by
  rw [bSymbolSupport_def, bSymbolWeight_def, hammingNorm]

/-- The `0`-symbol weight of every word is `0`. -/
@[simp]
theorem bSymbolWeight_zero_left [Zero α] [DecidableEq α] {n : ℕ} (x : Fin n → α) :
    bSymbolWeight 0 x = 0 := by
  rw [← card_bSymbolSupport, bSymbolSupport_zero_left, Finset.card_empty]

/-- Monotonicity of `TauCeti.bSymbolWeight` in `b`. -/
theorem bSymbolWeight_mono [Zero α] [DecidableEq α] {b₁ b₂ n : ℕ} (hb : b₁ ≤ b₂)
    (x : Fin n → α) : bSymbolWeight b₁ x ≤ bSymbolWeight b₂ x := by
  rw [← card_bSymbolSupport, ← card_bSymbolSupport]
  exact Finset.card_le_card (bSymbolSupport_mono hb x)

/-- Whenever `n ≤ b` and `x ≠ 0`, every `b`-symbol window covers all coordinates, so
`bSymbolWeight b x = n`. -/
theorem bSymbolWeight_eq_card_of_le [Zero α] [DecidableEq α] {b n : ℕ} (hb : n ≤ b)
    {x : Fin n → α} (hx : x ≠ 0) : bSymbolWeight b x = n := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  have hn : 0 < n := k.pos
  have : NeZero n := ⟨hn.ne'⟩
  have hsupp : bSymbolSupport b x = Finset.univ := by
    ext i
    simp only [Finset.mem_univ, iff_true, mem_bSymbolSupport_iff]
    let d : ℕ := ((k : ℕ) + (n - (i : ℕ))) % n
    have hd : d < n := Nat.mod_lt _ hn
    refine ⟨⟨d, hd.trans_le hb⟩, ?_⟩
    have hidx : ((cyclicShiftPerm n ^ d) i : ℕ) = (k : ℕ) := by
      rw [cyclicShiftPerm_pow_apply_val]
      change ((i : ℕ) + (((k : ℕ) + (n - (i : ℕ))) % n)) % n = (k : ℕ)
      rw [Nat.add_mod_mod, show (i : ℕ) + ((k : ℕ) + (n - (i : ℕ))) = (k : ℕ) + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    rwa [show (cyclicShiftPerm n ^ d) i = k from Fin.ext hidx]
  rw [← card_bSymbolSupport, hsupp, Finset.card_univ, Fintype.card_fin]

/-- The `0`-symbol distance vanishes identically. -/
@[simp]
theorem bSymbolDist_zero_width [DecidableEq α] {n : ℕ} (x y : Fin n → α) :
    bSymbolDist 0 x y = 0 := by
  simp only [bSymbolDist_def, hammingDist]
  exact Finset.card_eq_zero.mpr
    (Finset.filter_eq_empty_iff.mpr fun i _ h ↦ h (Subsingleton.elim _ _))

/-- Nonzero field scalar multiplication preserves `TauCeti.bSymbolWeight`. -/
theorem bSymbolWeight_smul {F : Type*} [Field F] [DecidableEq F] (b : ℕ) {n : ℕ}
    {c : F} (hc : c ≠ 0) (x : Fin n → F) : bSymbolWeight b (c • x) = bSymbolWeight b x := by
  rw [← card_bSymbolSupport, ← card_bSymbolSupport]
  congr 1
  ext i
  simp [mem_bSymbolSupport_iff, hc]

/-- Cyclic coordinate permutation preserves `TauCeti.bSymbolWeight`. -/
@[simp]
theorem bSymbolWeight_comp_cyclicShiftPerm [Zero α] [DecidableEq α] (b : ℕ) {n : ℕ}
    (x : Fin n → α) :
    bSymbolWeight b (fun i ↦ x (cyclicShiftPerm n i)) = bSymbolWeight b x := by
  simp only [bSymbolWeight_def, hammingNorm]
  refine Finset.card_bij (fun i _ ↦ cyclicShiftPerm n i)
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rwa [← bSymbolRead_comp_cyclicShiftPerm])
    (fun _ _ _ _ h ↦ (cyclicShiftPerm n).injective h)
    fun k hk ↦ ⟨(cyclicShiftPerm n).symm k, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rwa [bSymbolRead_comp_cyclicShiftPerm, Equiv.apply_symm_apply],
      by simp⟩

/-- Right cyclic shift preserves `TauCeti.bSymbolWeight`. -/
@[simp]
theorem bSymbolWeight_cyclicShift {R : Type*} [Semiring R] [DecidableEq R] (b : ℕ) {n : ℕ}
    (x : Fin n → R) : bSymbolWeight b (cyclicShift R n x) = bSymbolWeight b x := by
  have h := bSymbolWeight_comp_cyclicShiftPerm b (cyclicShift R n x)
  simpa [cyclicShift_apply] using h.symm

/-- Left cyclic shift preserves `TauCeti.bSymbolWeight`. -/
@[simp]
theorem bSymbolWeight_leftCyclicShift {R : Type*} [Semiring R] [DecidableEq R] (b : ℕ) {n : ℕ}
    (x : Fin n → R) : bSymbolWeight b ((cyclicShiftEquiv R n).symm x) = bSymbolWeight b x :=
  bSymbolWeight_comp_cyclicShiftPerm b x

/-- Whenever `1 ≤ b`, `x ≠ 0`, and `bSymbolWeight b x < n`, the `(b + 1)`-symbol weight of `x` is
strictly greater than its `b`-symbol weight. -/
theorem bSymbolWeight_lt_succ_of_lt_card [Zero α] [DecidableEq α] {b n : ℕ} (hb : 1 ≤ b)
    {x : Fin n → α} (hx : x ≠ 0) (hlt : bSymbolWeight b x < n) :
    bSymbolWeight b x < bSymbolWeight (b + 1) x := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hlt
  have : NeZero n := ⟨hn.ne'⟩
  have hex : ∃ i : Fin n, i ∉ bSymbolSupport b x ∧ cyclicShiftPerm n i ∈ bSymbolSupport b x := by
    by_contra hnot
    push Not at hnot
    have hinv : ∀ t : ℕ, ∀ j : Fin n, j ∉ bSymbolSupport b x →
        (cyclicShiftPerm n ^ t) j ∉ bSymbolSupport b x := by
      intro t
      induction t with
      | zero => intro j hj; simpa using hj
      | succ t ih =>
        intro j hj
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact hnot _ (ih j hj)
    have hnot_univ : bSymbolSupport b x ≠ Finset.univ := by
      intro huniv
      have hcard : bSymbolWeight b x = n := by
        rw [← card_bSymbolSupport, huniv, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨j, _, hjnot⟩ := Finset.not_subset.mp fun h ↦ hnot_univ (Finset.eq_univ_iff_forall.mpr
      fun z ↦ h (Finset.mem_univ z))
    have hpos : 0 < (bSymbolSupport b x).card := by
      rw [card_bSymbolSupport]
      exact (bSymbolWeight_pos_iff hb).mpr hx
    obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
    let t : ℕ := ((k : ℕ) + (n - (j : ℕ))) % n
    have htk : (cyclicShiftPerm n ^ t) j = k := Fin.ext (by
      rw [cyclicShiftPerm_pow_apply_val]
      change ((j : ℕ) + (((k : ℕ) + (n - (j : ℕ))) % n)) % n = (k : ℕ)
      rw [Nat.add_mod_mod, show (j : ℕ) + ((k : ℕ) + (n - (j : ℕ))) = (k : ℕ) + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt])
    exact hinv t j hjnot (htk ▸ hk)
  obtain ⟨i, hi_not, hi_succ⟩ := hex
  obtain ⟨j, hj⟩ := mem_bSymbolSupport_iff.mp hi_succ
  have hi_in : i ∈ bSymbolSupport (b + 1) x := by
    refine mem_bSymbolSupport_iff.mpr ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, ?_⟩
    simpa [pow_succ, Equiv.Perm.mul_apply] using hj
  rw [← card_bSymbolSupport, ← card_bSymbolSupport]
  exact Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨bSymbolSupport_mono (Nat.le_succ b) x,
      fun heq ↦ hi_not (heq ▸ hi_in)⟩)

end BSymbolSupport

/-! ### Minimum `b`-symbol distance monotonicity and enumerator identities -/

section MinDistAndEnumerators

variable {α : Type*} [DecidableEq α] {b n : ℕ} {C : Set (Fin n → α)}

/-- The minimum `0`-symbol distance of every code is `0`. -/
@[simp]
theorem bSymbolMinDist_zero_width (C : Set (Fin n → α)) : bSymbolMinDist 0 C = 0 := by
  rcases C.subsingleton_or_nontrivial with hC | ⟨x, hx, y, hy, hxy⟩
  · exact bSymbolMinDist_eq_zero_of_subsingleton hC
  · refine Nat.sInf_eq_zero.mpr (Or.inl ?_)
    exact ⟨x, hx, y, hy, hxy, bSymbolDist_zero_width x y⟩

/-- Monotonicity of `TauCeti.bSymbolMinDist` in `b`. -/
theorem bSymbolMinDist_mono {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (C : Set (Fin n → α)) :
    bSymbolMinDist b₁ C ≤ bSymbolMinDist b₂ C := by
  rcases C.subsingleton_or_nontrivial with hC | hC
  · rw [bSymbolMinDist_eq_zero_of_subsingleton hC, bSymbolMinDist_eq_zero_of_subsingleton hC]
  · obtain ⟨x, hx, y, hy, hxy, hdist⟩ := exists_bSymbolDist_eq_bSymbolMinDist (b := b₂) hC
    calc
      bSymbolMinDist b₁ C ≤ bSymbolDist b₁ x y := bSymbolMinDist_le hx hy hxy
      _ ≤ bSymbolDist b₂ x y := by
        rcases Nat.eq_zero_or_pos b₁ with rfl | _
        · simp [bSymbolDist_zero_width]
        · simp only [bSymbolDist_def, hammingDist]
          refine Finset.card_le_card fun i hi ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, funext_iff,
            not_forall] at hi ⊢
          obtain ⟨j, hj⟩ := hi
          exact ⟨Fin.castLE hb j, hj⟩
      _ = bSymbolMinDist b₂ C := hdist

/-- For any linear code `C ≤ Fin n → F` over a field `F`, `bSymbolMinDist` increases strictly on
each step up to `Module.finrank F C`. -/
theorem bSymbolMinDist_lt_succ {F : Type*} [Field F] [DecidableEq F] {n r : ℕ}
    (C : LinearCode F (Fin n)) (hr : r + 1 ≤ Module.finrank F C) :
    bSymbolMinDist r (C : Set (Fin n → F)) < bSymbolMinDist (r + 1) (C : Set (Fin n → F)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · rw [bSymbolMinDist_zero_width]
    refine (bSymbolMinDist_pos_iff le_rfl).mpr ?_
    have hCne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hr; omega
    exact Set.nontrivial_coe_sort.mp (Submodule.nontrivial_iff_ne_bot.mpr hCne)
  · have hCne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hr; omega
    obtain ⟨c, hcC, hc0, hcw⟩ := exists_bSymbolWeight_eq_bSymbolMinDist (b := r + 1) hCne
    rcases lt_or_ge (bSymbolWeight r c) n with hlt | hle
    · calc
        bSymbolMinDist r (C : Set (Fin n → F)) ≤ bSymbolWeight r c :=
          bSymbolMinDist_le_bSymbolWeight C.zero_mem hcC hc0
        _ < bSymbolWeight (r + 1) c :=
          bSymbolWeight_lt_succ_of_lt_card hrpos hc0 hlt
        _ = bSymbolMinDist (r + 1) (C : Set (Fin n → F)) := hcw
    · have hdim_le : Module.finrank F C ≤ n := by
        simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
      have hrn : r < n := lt_of_lt_of_le (Nat.lt_of_succ_le hr) hdim_le
      have hcw_eq : bSymbolMinDist (r + 1) (C : Set (Fin n → F)) = n := by
        have hup : bSymbolWeight (r + 1) c ≤ n := bSymbolWeight_le (r + 1) c
        have hmono : bSymbolWeight r c ≤ bSymbolWeight (r + 1) c :=
          bSymbolWeight_mono (Nat.le_succ r) c
        omega
      let p : C →ₗ[F] (Fin r → F) :=
        { toFun := fun x j ↦ x.val ⟨j.val, lt_trans j.isLt hrn⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hker : LinearMap.ker p ≠ ⊥ := by
        intro hbot
        have hinj : Module.finrank F C ≤ Module.finrank F (Fin r → F) :=
          LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hinj
        omega
      obtain ⟨⟨x₀, hx₀C⟩, hx₀ker, hx₀ne⟩ := (LinearMap.ker p).ne_bot_iff.mp hker
      have hx₀0 : x₀ ≠ 0 := fun h ↦ hx₀ne (Subtype.ext h)
      have hnpos : 0 < n := lt_trans hrpos hrn
      have : NeZero n := ⟨hnpos.ne'⟩
      have h0_not : (⟨0, hnpos⟩ : Fin n) ∉ bSymbolSupport r x₀ := by
        intro hmem
        obtain ⟨j, hj⟩ := mem_bSymbolSupport_iff.mp hmem
        have hjlt : (j : ℕ) < r := j.isLt
        have hjidx : ((cyclicShiftPerm n ^ (j : ℕ)) ⟨0, hnpos⟩ : ℕ) = (j : ℕ) := by
          rw [cyclicShiftPerm_pow_apply_val]
          simp [Nat.mod_eq_of_lt (hjlt.trans hrn)]
        have hpj : p ⟨x₀, hx₀C⟩ j = 0 := congrFun (LinearMap.mem_ker.mp hx₀ker) j
        apply hj
        have hfin : (cyclicShiftPerm n ^ (j : ℕ)) ⟨0, hnpos⟩ =
            ⟨(j : ℕ), lt_trans j.isLt hrn⟩ := Fin.ext hjidx
        rwa [hfin]
      have hnorm_lt : bSymbolWeight r x₀ < n := by
        rw [← card_bSymbolSupport]
        have hss : bSymbolSupport r x₀ ⊂ Finset.univ :=
          Finset.ssubset_univ_iff.mpr fun huniv ↦ h0_not (huniv.symm ▸ Finset.mem_univ _)
        simpa using Finset.card_lt_card hss
      calc
        bSymbolMinDist r (C : Set (Fin n → F)) ≤ bSymbolWeight r x₀ :=
          bSymbolMinDist_le_bSymbolWeight C.zero_mem hx₀C hx₀0
        _ < n := hnorm_lt
        _ = bSymbolMinDist (r + 1) (C : Set (Fin n → F)) := hcw_eq.symm

/-- For any linear code `C ≤ Fin n → F` over a field `F`, `b ↦ bSymbolMinDist b C` is strictly
monotone on `Set.Iic (Module.finrank F C)`. -/
theorem bSymbolMinDist_strictMonoOn {F : Type*} [Field F] {n : ℕ} [DecidableEq F]
    (C : LinearCode F (Fin n)) :
    StrictMonoOn (fun b ↦ bSymbolMinDist b (C : Set (Fin n → F)))
      (Set.Iic (Module.finrank F C)) := by
  intro a _ b hb hab
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction m with
  | zero => exact bSymbolMinDist_lt_succ C hb
  | succ m ih =>
    have hlt := bSymbolMinDist_lt_succ C hb
    have hprev := ih (by rw [Set.mem_Iic] at hb ⊢; omega) (by omega)
    rw [Nat.add_assoc a m 1] at hprev
    exact hprev.trans hlt

section Enumerator

variable [Zero α]

/-- For a finite code, `TauCeti.bSymbolWeightDistribution b C w` counts the filtered `Finset`. -/
theorem bSymbolWeightDistribution_eq_card_filter (hC : C.Finite) (b w : ℕ) :
    bSymbolWeightDistribution b C w =
      #{x ∈ hC.toFinset | bSymbolWeight b x = w} := by
  refine (Nat.card_eq_card_finite_toFinset
    (hC.subset (t := {x | x ∈ C ∧ bSymbolWeight b x = w}) fun _ hx ↦ hx.1)).trans ?_
  congr 1
  ext x
  simp

/-- For `1 ≤ b`, `bSymbolWeightDistribution b C w` equals the ordinary weight distribution of the
projected code `bSymbolRead b n '' C`. -/
theorem bSymbolWeightDistribution_eq_weightDistribution_image (hb : 1 ≤ b)
    (C : Set (Fin n → α)) (w : ℕ) :
    bSymbolWeightDistribution b C w =
      (bSymbolRead b n '' C).weightDistribution w := by
  rw [bSymbolWeightDistribution_def, Set.weightDistribution_def]
  refine Nat.card_congr ?_
  refine Equiv.ofBijective
    (fun x ↦ ⟨bSymbolRead b n x.val, ⟨x.val, x.property.1, rfl⟩, x.property.2⟩) ⟨?_, ?_⟩
  · intro x y hxy
    exact Subtype.ext (bSymbolRead_injective hb n α (congrArg Subtype.val hxy))
  · rintro ⟨_, ⟨x, hx, rfl⟩, hxw⟩
    exact ⟨⟨x, hx, hxw⟩, rfl⟩

/-- No word has `b`-symbol weight exceeding the block length `n`. -/
theorem bSymbolWeightDistribution_eq_zero_of_card_lt {w : ℕ} (hw : n < w) :
    bSymbolWeightDistribution b C w = 0 := by
  rw [bSymbolWeightDistribution_def, Nat.card_eq_zero]
  exact Or.inl ⟨fun x ↦ ((bSymbolWeight_le b x.val).trans_lt hw).ne x.property.2⟩

/-- When `1 ≤ b`, any code containing `0` has exactly one word of `b`-symbol weight `0`. -/
theorem bSymbolWeightDistribution_zero (hb : 1 ≤ b) (h0 : 0 ∈ C) :
    bSymbolWeightDistribution b C 0 = 1 := by
  rw [bSymbolWeightDistribution_eq_weightDistribution_image hb]
  exact Set.weightDistribution_zero ⟨0, h0, bSymbolRead_zero b n⟩

/-- The `1`-symbol weight distribution coincides with `Set.weightDistribution`. -/
@[simp]
theorem bSymbolWeightDistribution_one (C : Set (Fin n → α)) (w : ℕ) :
    bSymbolWeightDistribution 1 C w = C.weightDistribution w := by
  simp [bSymbolWeightDistribution_def, Set.weightDistribution_def, bSymbolWeight_one]

/-- In a finite code, `w` occurs in the `b`-symbol weight distribution iff some codeword has
`b`-symbol weight `w`. -/
theorem bSymbolWeightDistribution_ne_zero_iff (hC : C.Finite) {b w : ℕ} :
    bSymbolWeightDistribution b C w ≠ 0 ↔ ∃ x ∈ C, bSymbolWeight b x = w := by
  rw [bSymbolWeightDistribution_eq_card_filter hC, Ne, Finset.card_eq_zero, ← Ne,
    Finset.ne_empty_iff_nonempty]
  simp [Finset.Nonempty]

/-- The `b`-symbol weight distribution of a finite code sums to `Nat.card C`. -/
theorem sum_bSymbolWeightDistribution (hC : C.Finite) (b : ℕ) :
    ∑ w ∈ Finset.range (n + 1), bSymbolWeightDistribution b C w = Nat.card C := by
  rw [Nat.card_eq_card_finite_toFinset hC,
    Finset.card_eq_sum_card_fiberwise (f := bSymbolWeight b)
      (t := Finset.range (n + 1)) fun x _ ↦
        Finset.mem_range_succ_iff.mpr (bSymbolWeight_le b x)]
  exact Finset.sum_congr rfl fun w _ ↦ bSymbolWeightDistribution_eq_card_filter hC b w

/-- The `1`-symbol weight polynomial equals `Set.weightPolynomial`. -/
@[simp]
theorem bSymbolWeightPolynomial_one (C : Set (Fin n → α)) :
    bSymbolWeightPolynomial 1 C = C.weightPolynomial := by
  simp [bSymbolWeightPolynomial_def, Set.weightPolynomial_def]

/-- For `1 ≤ b`, `bSymbolWeightPolynomial b C` equals
`(bSymbolRead b n '' C).weightPolynomial`. -/
theorem bSymbolWeightPolynomial_eq_weightPolynomial_image (hb : 1 ≤ b) (C : Set (Fin n → α)) :
    bSymbolWeightPolynomial b C = (bSymbolRead b n '' C).weightPolynomial := by
  simp only [bSymbolWeightPolynomial_def, Set.weightPolynomial_def, Fintype.card_fin]
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [bSymbolWeightDistribution_eq_weightDistribution_image hb]

/-- Evaluating `bSymbolWeightPolynomial b C` at `1` yields `Nat.card C` for finite `C`. -/
@[simp]
theorem eval_one_bSymbolWeightPolynomial (hC : C.Finite) (b : ℕ) :
    (bSymbolWeightPolynomial b C).eval 1 = Nat.card C := by
  rw [bSymbolWeightPolynomial_def, Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_monomial, one_pow, mul_one, ← Nat.cast_sum]
  rw [sum_bSymbolWeightDistribution hC]

/-- For a finite code, `bSymbolWeightPolynomial b C` is the sum of `T ^ (w_b(x))` over `x ∈ C`. -/
theorem bSymbolWeightPolynomial_eq_sum_X_pow (hC : C.Finite) (b : ℕ) :
    bSymbolWeightPolynomial b C =
      ∑ c ∈ hC.toFinset, Polynomial.X ^ bSymbolWeight b c := by
  rw [bSymbolWeightPolynomial_def,
    ← Finset.sum_fiberwise_of_maps_to (g := bSymbolWeight b)
      (t := Finset.range (n + 1)) fun x _ ↦
        Finset.mem_range_succ_iff.mpr (bSymbolWeight_le b x)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2], Finset.sum_const,
    nsmul_eq_mul, bSymbolWeightDistribution_eq_card_filter hC,
    ← Polynomial.C_eq_natCast, Polynomial.C_mul_X_pow_eq_monomial]

end Enumerator

end MinDistAndEnumerators

/-- For a finite additive code and `1 ≤ b`, `bSymbolMinDist` is the least positive `b`-symbol
weight with nonzero multiplicity. -/
theorem bSymbolMinDist_eq_sInf_bSymbolWeightDistribution {α : Type*} [AddGroup α] [DecidableEq α]
    {n : ℕ} {E : AddSubgroup (Fin n → α)} (hE : (E : Set (Fin n → α)).Finite) {b : ℕ}
    (hb : 1 ≤ b) :
    bSymbolMinDist b (E : Set (Fin n → α)) =
      sInf {w | 0 < w ∧ bSymbolWeightDistribution b (E : Set (Fin n → α)) w ≠ 0} := by
  rw [bSymbolMinDist_eq_sInf_bSymbolWeight]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, bSymbolWeightDistribution_ne_zero_iff hE, SetLike.mem_coe]
  constructor
  · rintro ⟨x, hx, hx0, rfl⟩
    exact ⟨(bSymbolWeight_pos_iff hb).mpr hx0, x, hx, rfl⟩
  · rintro ⟨hw, x, hx, rfl⟩
    exact ⟨x, hx, (bSymbolWeight_pos_iff hb).mp hw, rfl⟩

/-! ### Binary and sharpness witnesses -/

section Witnesses

/-- Concrete binary witness: on `Fin 3 → ZMod 2`, the word `![1, 0, 0]` has symbol-pair weight `2`.
-/
theorem bSymbolWeight_two_single_fin_three :
    bSymbolWeight 2 (![1, 0, 0] : Fin 3 → ZMod 2) = 2 := by
  rw [← card_bSymbolSupport]
  have hset : bSymbolSupport 2 (![1, 0, 0] : Fin 3 → ZMod 2) = {0, 2} := by
    ext i
    rw [mem_bSymbolSupport_iff]
    fin_cases i <;> decide
  rw [hset]
  decide

/-- Sharpness witness for `bSymbolMinDist_lt_succ` at `r = Module.finrank F C`: for the full
code `⊤ : LinearCode (ZMod 2) (Fin 3)` of dimension `3`, `d_3 = 3 = d_4`. -/
theorem bSymbolMinDist_not_lt_succ_at_finrank :
    bSymbolMinDist 3 ((⊤ : LinearCode (ZMod 2) (Fin 3)) : Set (Fin 3 → ZMod 2)) = 3 ∧
      bSymbolMinDist 4 ((⊤ : LinearCode (ZMod 2) (Fin 3)) : Set (Fin 3 → ZMod 2)) = 3 := by
  let C : LinearCode (ZMod 2) (Fin 3) := ⊤
  have hCne : C ≠ ⊥ := by
    intro hbot
    have hc : (![1, 0, 0] : Fin 3 → ZMod 2) ∈ C := Submodule.mem_top
    rw [hbot] at hc
    exact (by decide : (![1, 0, 0] : Fin 3 → ZMod 2) ≠ 0) hc
  have hd3 : bSymbolMinDist 3 (C : Set (Fin 3 → ZMod 2)) = 3 := by
    refine le_antisymm (bSymbolMinDist_le_card 3 _) ?_
    rw [le_bSymbolMinDist_iff_bSymbolWeight hCne]
    intro x _ hx0
    exact le_of_eq (bSymbolWeight_eq_card_of_le le_rfl hx0).symm
  have hd4 : bSymbolMinDist 4 (C : Set (Fin 3 → ZMod 2)) = 3 := by
    refine le_antisymm (bSymbolMinDist_le_card 4 _) ?_
    exact hd3.symm.trans_le (bSymbolMinDist_mono (by omega) _)
  exact ⟨hd3, hd4⟩

end Witnesses

end InformationTheory
