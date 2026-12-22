module

public import PaperLib.InformationTheory.Coding.BSymbol
public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import PaperLib.InformationTheory.Coding.SingletonBound
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

/-!
# $b$-Symbol Singleton Bound, MDS/AMDS Codes, and Constacyclic Symbol-Pair Bound

This module develops the $b$-symbol Singleton bound, $b$-symbol MDS and AMDS linear codes,
coordinate-scaling and coordinate-reversal symmetries, and the Chen--Lin--Liu characterization of
minimum symbol-pair distance for constacyclic codes:

1. **Coordinate-restriction injectivity and $b$-symbol Singleton bounds**:
   `InformationTheory.bSymbolSingleton_restrict_injective` shows that for `1 ≤ b` and
   `b ≤ bSymbolMinDist b C`, projecting `C ⊆ Fin n → α` onto the first
   `n - bSymbolMinDist b C + b` coordinates is injective, yielding the nonlinear bound
   `InformationTheory.natCard_le_pow_card_sub_bSymbolMinDist_add` and the linear bound
   `InformationTheory.finrank_add_bSymbolMinDist_le_add` over an arbitrary field `F`, together
   with `InformationTheory.two_le_bSymbolMinDist_of_ne_bot` (`2 ≤ bSymbolMinDist 2 C` for
   `2 ≤ n` and `C ≠ ⊥`).
2. **$b$-symbol MDS and AMDS linear codes**: `InformationTheory.IsBSymbolMDS` and
   `InformationTheory.IsBSymbolAMDS` (reaching equality or deficit `1` in
   `finrank F C + bSymbolMinDist b C ≤ n + b`), `b = 1` equivalence with `TauCeti.IsMDS`, and
   finite-field cardinality characterizations at `b = 2`.
3. **Symmetries and additive minimum-weight characterization**:
   `InformationTheory.bSymbolWeight_comp_units`, `InformationTheory.bSymbolWeight_comp_rev`,
   `InformationTheory.bSymbolDist_comp_rev`,
   `InformationTheory.bSymbolMinDist_eq_sInf_bSymbolWeight`,
   `InformationTheory.exists_bSymbolWeight_eq_bSymbolMinDist`, and
   `InformationTheory.le_bSymbolMinDist_iff_bSymbolWeight`.
4. **Chen--Lin--Liu constacyclic symbol-pair bound**:
   `InformationTheory.bSymbolWeight_two_eq_hammingNorm_add_transitions` decomposes
   `bSymbolWeight 2 y` as `hammingNorm y` plus the count of `0 → ≠0` cyclic transitions, and
   `InformationTheory.hammingMinDist_add_two_le_bSymbolMinDist_iff` proves that for any
   `c`-constacyclic linear code `C` over a field `F` with `2 ≤ hammingMinDist C ≤ n`,
   `hammingMinDist C + 2 ≤ bSymbolMinDist 2 C ↔ ¬ IsMDS C`.
5. **Concrete `[Nontrivial]` witnesses over `ZMod 2`**: `⟨X^2 - 1⟩` and `⟨X^3 + X^2 + X + 1⟩`
   of length `4`, realizing both sides of the Chen--Lin--Liu equivalence as well as MDS `(4, 4)_2`
   and AMDS `(4, 4)_2` symbol-pair codes.

## Main declarations

* `InformationTheory.bSymbolSingleton_restrict_injective`,
  `InformationTheory.natCard_le_pow_card_sub_bSymbolMinDist_add`,
  `InformationTheory.natCard_le_pow_card_sub_bSymbolMinDist_add_of_nontrivial`,
  `InformationTheory.finrank_add_bSymbolMinDist_le_add`,
  `InformationTheory.two_le_bSymbolMinDist_of_ne_bot`.
* `InformationTheory.IsBSymbolMDS`, `InformationTheory.isBSymbolMDS_def`,
  `InformationTheory.isBSymbolMDS_iff_of_ne_bot`, `InformationTheory.not_isBSymbolMDS_bot`,
  `InformationTheory.isBSymbolMDS_one_iff_isMDS`,
  `InformationTheory.isBSymbolMDS_two_iff_natCard`.
* `InformationTheory.IsBSymbolAMDS`, `InformationTheory.isBSymbolAMDS_def`,
  `InformationTheory.isBSymbolAMDS_iff_of_ne_bot`, `InformationTheory.not_isBSymbolAMDS_bot`,
  `InformationTheory.isBSymbolAMDS_two_iff_natCard`.
* `InformationTheory.bSymbolWeight_comp_units`, `InformationTheory.bSymbolWeight_comp_rev`,
  `InformationTheory.bSymbolDist_comp_rev`,
  `InformationTheory.bSymbolMinDist_eq_sInf_bSymbolWeight`,
  `InformationTheory.bSymbolMinDist_le_bSymbolWeight`,
  `InformationTheory.exists_bSymbolWeight_eq_bSymbolMinDist`,
  `InformationTheory.le_bSymbolMinDist_iff_bSymbolWeight`.
* `InformationTheory.bSymbolWeight_two_eq_hammingNorm_add_transitions`,
  `InformationTheory.hammingMinDist_add_two_le_bSymbolMinDist_iff`,
  `InformationTheory.hammingMinDist_add_two_le_bSymbolMinDist_iff_of_isCyclicCode`.
* `InformationTheory.isBSymbolMDS_two_genPoly_X_sq_sub_one_zmod_two`,
  `InformationTheory.isBSymbolAMDS_two_genPoly_rep_zmod_two`.

## References

* Xiuxin Tang, Rong Luo, *MDS and AMDS symbol-pair codes are constructed from repeated-root
  codes*, arXiv:2204.02670 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace InformationTheory

open Finset Polynomial TauCeti

/-! ### $b$-symbol Singleton bound -/

section BSymbolSingletonBound

private lemma card_filter_ge_le {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ n - d + 1 ≤ i.val).card ≤ d - 1 := by
  let f : Fin (d - 1) → Fin n := fun j ↦ ⟨n - d + 1 + j.val, by omega⟩
  have hsub : (Finset.univ.filter fun i : Fin n ↦ n - d + 1 ≤ i.val) ⊆ Finset.univ.image f := by
    intro i hi
    have hge : n - d + 1 ≤ i.val := (Finset.mem_filter.mp hi).2
    refine Finset.mem_image.mpr ⟨⟨i.val - (n - d + 1), by omega⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext (by dsimp [f]; omega)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private lemma eq_of_agree_prefix_of_le_bSymbolMinDist {b n : ℕ} (hb : 1 ≤ b) {α : Type*}
    [DecidableEq α] {C : Set (Fin n → α)} (hd : b ≤ bSymbolMinDist b C)
    {x y : Fin n → α} (hx : x ∈ C) (hy : y ∈ C)
    (hagree : ∀ j : Fin (n - bSymbolMinDist b C + b),
      x ⟨j.val, by have := bSymbolMinDist_le_card b C; omega⟩ =
        y ⟨j.val, by have := bSymbolMinDist_le_card b C; omega⟩) :
    x = y := by
  have hd_le : bSymbolMinDist b C ≤ n := bSymbolMinDist_le_card b C
  have hd1 : 1 ≤ bSymbolMinDist b C := le_trans hb hd
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨Nat.ne_of_gt hn_pos⟩
  by_contra hxy
  have hsub : (Finset.univ.filter fun i : Fin n ↦ bSymbolRead b n x i ≠ bSymbolRead b n y i) ⊆
      (Finset.univ.filter fun i : Fin n ↦ n - bSymbolMinDist b C + 1 ≤ i.val) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ i, ?_⟩
    have hex : ∃ r : Fin b, bSymbolRead b n x i r ≠ bSymbolRead b n y i r := by
      by_contra hall
      push Not at hall
      exact hi.2 (funext hall)
    obtain ⟨r, hr⟩ := hex
    rw [bSymbolRead_apply_val, bSymbolRead_apply_val] at hr
    have hge : n - bSymbolMinDist b C + b ≤ (i.val + r.val) % n := by
      by_contra hlt
      push Not at hlt
      exact hr (hagree ⟨(i.val + r.val) % n, hlt⟩)
    have hlt_n : i.val + r.val < n := by
      by_contra hge_n
      push Not at hge_n
      have hlt_rem : i.val + r.val - n < n := by omega
      have hmod : (i.val + r.val) % n = i.val + r.val - n := by
        conv_lhs => rw [show i.val + r.val = (i.val + r.val - n) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt_rem]
      omega
    rw [Nat.mod_eq_of_lt hlt_n] at hge
    omega
  have hdist_lt : bSymbolDist b x y < bSymbolMinDist b C := by
    rw [bSymbolDist_def, hammingDist]
    have hle := (Finset.card_le_card hsub).trans (card_filter_ge_le hd1 hd_le)
    omega
  exact not_le_of_gt hdist_lt (bSymbolMinDist_le hx hy hxy)

/-- **Coordinate-restriction injectivity for $b$-symbol codes**: if `1 ≤ b` and
`b ≤ bSymbolMinDist b C`, restricting words in `C ⊆ Fin n → α` to the first
`n - bSymbolMinDist b C + b` coordinates is injective. -/
theorem bSymbolSingleton_restrict_injective {b n : ℕ} (hb : 1 ≤ b) {α : Type*} [DecidableEq α]
    {C : Set (Fin n → α)} (hd : b ≤ bSymbolMinDist b C) :
    Function.Injective
      (fun x : C ↦ fun j : Fin (n - bSymbolMinDist b C + b) ↦
        x.val ⟨j.val, by have := bSymbolMinDist_le_card b C; omega⟩) :=
  fun x y hxy ↦ Subtype.ext (eq_of_agree_prefix_of_le_bSymbolMinDist hb hd x.property y.property
      (congrFun hxy))

/-- **Nonlinear $b$-symbol Singleton bound**: for `1 ≤ b` and any nonempty finite alphabet `α`,
every code `C ⊆ Fin n → α` satisfies `Nat.card C ≤ Fintype.card α ^ (n - bSymbolMinDist b C + b)`.
-/
theorem natCard_le_pow_card_sub_bSymbolMinDist_add {b n : ℕ} (hb : 1 ≤ b)
    {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] (C : Set (Fin n → α)) :
    Nat.card C ≤ Fintype.card α ^ (n - bSymbolMinDist b C + b) := by
  by_cases hd : b ≤ bSymbolMinDist b C
  · calc
      Nat.card C ≤ Nat.card (Fin (n - bSymbolMinDist b C + b) → α) :=
        Nat.card_le_card_of_injective _ (bSymbolSingleton_restrict_injective hb hd)
      _ = Fintype.card α ^ (n - bSymbolMinDist b C + b) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  · have hd_le : bSymbolMinDist b C ≤ n := bSymbolMinDist_le_card b C
    calc
      Nat.card C ≤ Nat.card (Fin n → α) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = Fintype.card α ^ n := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
      _ ≤ Fintype.card α ^ (n - bSymbolMinDist b C + b) :=
        Nat.pow_le_pow_right Fintype.card_pos (by omega)

/-- **Nonlinear $b$-symbol Singleton bound for nontrivial codes** (without `[Nonempty α]`):
for `1 ≤ b` and any finite alphabet `α`, any code `C ⊆ Fin n → α` with at least two words satisfies
`Nat.card C ≤ Fintype.card α ^ (n - bSymbolMinDist b C + b)`. -/
theorem natCard_le_pow_card_sub_bSymbolMinDist_add_of_nontrivial {b n : ℕ} (hb : 1 ≤ b)
    {α : Type*} [Fintype α] [DecidableEq α] {C : Set (Fin n → α)} (hC : C.Nontrivial) :
    Nat.card C ≤ Fintype.card α ^ (n - bSymbolMinDist b C + b) := by
  have hd_pos : 0 < bSymbolMinDist b C := (bSymbolMinDist_pos_iff hb).mpr hC
  have hd_le : bSymbolMinDist b C ≤ n := bSymbolMinDist_le_card b C
  obtain ⟨x, _, _, _, _⟩ := hC
  have : Nonempty α := ⟨x ⟨0, by omega⟩⟩
  exact natCard_le_pow_card_sub_bSymbolMinDist_add hb C

/-- **Linear $b$-symbol Singleton bound**: over any field `F` (not necessarily finite) and for
`1 ≤ b`, every linear code `C : LinearCode F (Fin n)` satisfies
`Module.finrank F C + bSymbolMinDist b (C : Set (Fin n → F)) ≤ n + b`. -/
theorem finrank_add_bSymbolMinDist_le_add {F : Type*} [Field F] [DecidableEq F]
    {b n : ℕ} (hb : 1 ≤ b) (C : LinearCode F (Fin n)) :
    Module.finrank F C + bSymbolMinDist b (C : Set (Fin n → F)) ≤ n + b := by
  have hd_le : bSymbolMinDist b (C : Set (Fin n → F)) ≤ n := bSymbolMinDist_le_card b _
  have hfin_le : Module.finrank F C ≤ n := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using Submodule.finrank_le C
  by_cases hd : b ≤ bSymbolMinDist b (C : Set (Fin n → F))
  · let res : C →ₗ[F] (Fin (n - bSymbolMinDist b (C : Set (Fin n → F)) + b) → F) :=
      { toFun := fun x j ↦ x.val ⟨j.val, by omega⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hle : Module.finrank F C ≤ n - bSymbolMinDist b (C : Set (Fin n → F)) + b := by
      simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
        LinearMap.finrank_le_finrank_of_injective (f := res)
          (bSymbolSingleton_restrict_injective hb hd)
    omega
  · omega

end BSymbolSingletonBound

/-! ### Symmetries and additive minimum-weight characterization -/

section SymmetriesAndAdditive

/-- Coordinatewise scaling by units preserves `bSymbolWeight b`. -/
theorem bSymbolWeight_comp_units {b n : ℕ} {R : Type*} [Semiring R] [DecidableEq R]
    (u : Fin n → Rˣ) (x : Fin n → R) :
    bSymbolWeight b (fun i ↦ (u i : R) * x i) = bSymbolWeight b x := by
  rw [bSymbolWeight_def, bSymbolWeight_def, hammingNorm, hammingNorm]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  refine not_congr ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ funext fun j ↦ ?_⟩
  · have hj := congrFun h j
    simp only [bSymbolRead_apply, Pi.zero_apply] at hj ⊢
    exact (u (((cyclicShiftPerm n) ^ j.val) i)).isUnit.mul_right_eq_zero.mp hj
  · have hj := congrFun h j
    simp only [bSymbolRead_apply, Pi.zero_apply] at hj ⊢
    rw [hj, mul_zero]

private lemma rev_cyclicShiftPerm_succ {m : ℕ} (x : Fin (m + 1)) :
    Fin.rev (cyclicShiftPerm (m + 1) x) = (cyclicShiftPerm (m + 1)).symm (Fin.rev x) := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) x
  · have h1 : cyclicShiftPerm (m + 1) (Fin.last m) = 0 := by
      apply (cyclicShiftPerm (m + 1)).symm.injective
      simp
    rw [h1, Fin.rev_zero, Fin.rev_last, cyclicShiftPerm_symm_zero]
  · have h1 : cyclicShiftPerm (m + 1) i.castSucc = i.succ := by
      apply (cyclicShiftPerm (m + 1)).symm.injective
      simp
    rw [h1, Fin.rev_succ, Fin.rev_castSucc, cyclicShiftPerm_symm_succ]

private lemma rev_cyclicShiftPerm_pow {n : ℕ} (k : ℕ) (i : Fin n) :
    Fin.rev (((cyclicShiftPerm n) ^ k) i) = ((cyclicShiftPerm n) ^ k).symm (Fin.rev i) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, Equiv.Perm.mul_apply, ih, rev_cyclicShiftPerm_succ]
      apply ((cyclicShiftPerm (m + 1)) ^ (k + 1)).injective
      rw [← pow_succ, Equiv.apply_symm_apply, pow_succ', Equiv.Perm.mul_apply,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Coordinate reversal `x ∘ Fin.rev` preserves `bSymbolWeight b`. -/
theorem bSymbolWeight_comp_rev {b n : ℕ} {α : Type*} [Zero α] [DecidableEq α] (x : Fin n → α) :
    bSymbolWeight b (x ∘ Fin.rev) = bSymbolWeight b x := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [bSymbolWeight_def, bSymbolWeight_def, hammingNorm, hammingNorm]
    have h0 : ∀ z : Fin n → α,
        (Finset.univ.filter fun i : Fin n ↦ bSymbolRead 0 n z i ≠ 0) = ∅ := by
      intro z
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Finset.notMem_empty,
        iff_false, not_not]
      ext j
      exact Fin.elim0 j
    rw [h0, h0]
  · let π : Fin n ≃ Fin n := (Fin.revPerm).trans ((cyclicShiftPerm n) ^ (b - 1)).symm
    rw [bSymbolWeight_def, bSymbolWeight_def, hammingNorm, hammingNorm]
    refine Finset.card_bij (fun i _ ↦ π i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ π.injective h)
      (fun k hk ↦ ⟨π.symm k, ?_, π.apply_symm_apply k⟩)
    · rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, fun hzero ↦ hi.2 (funext fun j ↦ ?_)⟩
      have hj := congrFun hzero ⟨b - 1 - j.val, by omega⟩
      simp only [bSymbolRead_apply, Function.comp_apply, Pi.zero_apply] at hj ⊢
      have hidx : ((cyclicShiftPerm n) ^ (b - 1 - j.val)) (π i) =
          Fin.rev (((cyclicShiftPerm n) ^ j.val) i) := by
        rw [rev_cyclicShiftPerm_pow]
        apply ((cyclicShiftPerm n) ^ j.val).injective
        rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_add,
          show j.val + (b - 1 - j.val) = b - 1 by omega]
        exact Equiv.apply_symm_apply _ _
      rwa [hidx] at hj
    · rw [Finset.mem_filter] at hk ⊢
      refine ⟨Finset.mem_univ _, fun hzero ↦ hk.2 (funext fun j ↦ ?_)⟩
      have hj := congrFun hzero ⟨b - 1 - j.val, by omega⟩
      simp only [bSymbolRead_apply, Function.comp_apply, Pi.zero_apply] at hj ⊢
      have hidx : Fin.rev (((cyclicShiftPerm n) ^ (b - 1 - j.val)) (π.symm k)) =
          ((cyclicShiftPerm n) ^ j.val) k := by
        rw [rev_cyclicShiftPerm_pow]
        dsimp [π]
        rw [Fin.revPerm_apply, Fin.rev_rev]
        apply ((cyclicShiftPerm n) ^ (b - 1 - j.val)).injective
        rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_add,
          show b - 1 - j.val + j.val = b - 1 by omega]
      rwa [hidx] at hj

/-- Coordinate reversal preserves `bSymbolDist b`. -/
theorem bSymbolDist_comp_rev {b n : ℕ} {α : Type*} [DecidableEq α] (x y : Fin n → α) :
    bSymbolDist b (x ∘ Fin.rev) (y ∘ Fin.rev) = bSymbolDist b x y := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [bSymbolDist_def, bSymbolDist_def, hammingDist, hammingDist]
    have h0 : ∀ u v : Fin n → α,
        (Finset.univ.filter fun i : Fin n ↦ bSymbolRead 0 n u i ≠ bSymbolRead 0 n v i) = ∅ := by
      intro u v
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Finset.notMem_empty,
        iff_false, not_not]
      ext j
      exact Fin.elim0 j
    rw [h0, h0]
  · let π : Fin n ≃ Fin n := (Fin.revPerm).trans ((cyclicShiftPerm n) ^ (b - 1)).symm
    rw [bSymbolDist_def, bSymbolDist_def, hammingDist, hammingDist]
    refine Finset.card_bij (fun i _ ↦ π i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ π.injective h)
      (fun k hk ↦ ⟨π.symm k, ?_, π.apply_symm_apply k⟩)
    · rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, fun heq ↦ hi.2 (funext fun j ↦ ?_)⟩
      have hj := congrFun heq ⟨b - 1 - j.val, by omega⟩
      simp only [bSymbolRead_apply, Function.comp_apply] at hj ⊢
      have hidx : ((cyclicShiftPerm n) ^ (b - 1 - j.val)) (π i) =
          Fin.rev (((cyclicShiftPerm n) ^ j.val) i) := by
        rw [rev_cyclicShiftPerm_pow]
        apply ((cyclicShiftPerm n) ^ j.val).injective
        rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_add,
          show j.val + (b - 1 - j.val) = b - 1 by omega]
        exact Equiv.apply_symm_apply _ _
      rwa [hidx] at hj
    · rw [Finset.mem_filter] at hk ⊢
      refine ⟨Finset.mem_univ _, fun heq ↦ hk.2 (funext fun j ↦ ?_)⟩
      have hj := congrFun heq ⟨b - 1 - j.val, by omega⟩
      simp only [bSymbolRead_apply, Function.comp_apply] at hj ⊢
      have hidx : Fin.rev (((cyclicShiftPerm n) ^ (b - 1 - j.val)) (π.symm k)) =
          ((cyclicShiftPerm n) ^ j.val) k := by
        rw [rev_cyclicShiftPerm_pow]
        dsimp [π]
        rw [Fin.revPerm_apply, Fin.rev_rev]
        apply ((cyclicShiftPerm n) ^ (b - 1 - j.val)).injective
        rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_add,
          show b - 1 - j.val + j.val = b - 1 by omega]
      rwa [hidx] at hj

/-- For an additive subgroup `E ≤ Fin n → α`, `bSymbolMinDist b E` is the infimum of
`bSymbolWeight b x` over nonzero `x ∈ E`. -/
theorem bSymbolMinDist_eq_sInf_bSymbolWeight {b n : ℕ} {α : Type*} [AddGroup α] [DecidableEq α]
    (E : AddSubgroup (Fin n → α)) :
    bSymbolMinDist b (E : Set (Fin n → α)) =
      sInf {d | ∃ x ∈ E, x ≠ 0 ∧ bSymbolWeight b x = d} := by
  rw [bSymbolMinDist_def]
  congr 1
  ext d
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    refine ⟨x - y, E.sub_mem hx hy, sub_ne_zero.mpr hxy, ?_⟩
    exact (bSymbolDist_eq_bSymbolWeight_sub b x y).symm
  · rintro ⟨x, hx, hx0, rfl⟩
    exact ⟨x, hx, 0, E.zero_mem, hx0, bSymbolDist_zero_right b x⟩

/-- In a code containing `0`, `bSymbolMinDist b C` is bounded above by the $b$-symbol weight of
every nonzero codeword. -/
theorem bSymbolMinDist_le_bSymbolWeight {b n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    {C : Set (Fin n → α)} (h0 : 0 ∈ C) {x : Fin n → α} (hx : x ∈ C) (hx0 : x ≠ 0) :
    bSymbolMinDist b C ≤ bSymbolWeight b x := by
  simpa only [bSymbolDist_zero_right] using bSymbolMinDist_le hx h0 hx0

/-- Every nonzero linear code `C : LinearCode F (Fin n)` attains its minimum $b$-symbol distance
at a nonzero codeword. -/
theorem exists_bSymbolWeight_eq_bSymbolMinDist {F : Type*} [Field F] [DecidableEq F]
    {b n : ℕ} {C : LinearCode F (Fin n)} (hC : C ≠ ⊥) :
    ∃ x ∈ C, x ≠ 0 ∧ bSymbolWeight b x = bSymbolMinDist b (C : Set (Fin n → F)) := by
  have hE : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
  obtain ⟨x, hx, hx0⟩ := C.toAddSubgroup.bot_or_exists_ne_zero.resolve_left hE
  rw [← Submodule.coe_toAddSubgroup, bSymbolMinDist_eq_sInf_bSymbolWeight]
  exact Nat.sInf_mem (s := {d | ∃ x ∈ C.toAddSubgroup, x ≠ 0 ∧ bSymbolWeight b x = d})
    ⟨_, x, hx, hx0, rfl⟩

/-- Weight lower bounds characterize the minimum $b$-symbol distance of a nonzero linear code. -/
theorem le_bSymbolMinDist_iff_bSymbolWeight {F : Type*} [Field F] [DecidableEq F]
    {b n : ℕ} {C : LinearCode F (Fin n)} (hC : C ≠ ⊥) {d : ℕ} :
    d ≤ bSymbolMinDist b (C : Set (Fin n → F)) ↔
      ∀ x ∈ C, x ≠ 0 → d ≤ bSymbolWeight b x := by
  refine ⟨fun hd x hx hx0 ↦ hd.trans (bSymbolMinDist_le_bSymbolWeight C.zero_mem hx hx0),
    fun hd ↦ ?_⟩
  obtain ⟨x, hx, hx0, hwt⟩ := exists_bSymbolWeight_eq_bSymbolMinDist hC
  exact hwt ▸ hd x hx hx0

/-- For `2 ≤ n`, every nonzero linear code `C : LinearCode F (Fin n)` has
`2 ≤ bSymbolMinDist 2 (C : Set (Fin n → F))`. -/
theorem two_le_bSymbolMinDist_of_ne_bot {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (hn : 2 ≤ n) {C : LinearCode F (Fin n)} (hC : C ≠ ⊥) :
    2 ≤ bSymbolMinDist 2 (C : Set (Fin n → F)) := by
  rw [le_bSymbolMinDist_iff_bSymbolWeight hC]
  intro x hx hx0
  have hpos : 0 < hammingNorm x := hammingNorm_pos_iff.mpr hx0
  have hle : hammingNorm x ≤ n := by
    simpa only [Fintype.card_fin] using hammingNorm_le_card_fintype (x := x)
  by_cases hfull : hammingNorm x ≤ n - 1
  · have hlb := hammingNorm_add_sub_one_le_bSymbolWeight (b := 2) (n := n) (y := x)
      (by omega) hn hpos hfull
    omega
  · have heq : hammingNorm x = n := by omega
    have hall : ∀ i : Fin n, x i ≠ 0 := by
      have hcard : (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card =
          (Finset.univ : Finset (Fin n)).card := by
        simpa [hammingNorm] using heq
      have hfilt := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard.ge
      intro i
      exact (Finset.mem_filter.mp (hfilt.ge (Finset.mem_univ i))).2
    have hwt : bSymbolWeight 2 x = n := by
      rw [bSymbolWeight_def, hammingNorm]
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ bSymbolRead 2 n x i ≠ 0) = Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, iff_true]
        intro hzero
        exact hall i (by simpa [bSymbolRead_apply] using congrFun hzero 0)
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
    omega

end SymmetriesAndAdditive

/-! ### $b$-symbol MDS and AMDS linear codes -/

section BSymbolMDSAndAMDS

/-- A linear code `C : LinearCode F (Fin n)` is **$b$-symbol MDS** if `C ≠ ⊥` and
`Module.finrank F C + bSymbolMinDist b (C : Set (Fin n → F)) = n + b`. -/
def IsBSymbolMDS (b : ℕ) {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : LinearCode F (Fin n)) : Prop :=
  C ≠ ⊥ ∧ Module.finrank F C + bSymbolMinDist b (C : Set (Fin n → F)) = n + b

/-- Defining conjunction for `IsBSymbolMDS`. -/
theorem isBSymbolMDS_def (b : ℕ) {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : LinearCode F (Fin n)) :
    IsBSymbolMDS b C ↔
      C ≠ ⊥ ∧ Module.finrank F C + bSymbolMinDist b (C : Set (Fin n → F)) = n + b :=
  Iff.rfl

/-- For a nonzero linear code `C`, `IsBSymbolMDS b C` holds iff
`Module.finrank F C + bSymbolMinDist b (C : Set (Fin n → F)) = n + b`. -/
@[simp, grind =]
theorem isBSymbolMDS_iff_of_ne_bot {b n : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {C : LinearCode F (Fin n)} (hC : C ≠ ⊥) :
    IsBSymbolMDS b C ↔ Module.finrank F C + bSymbolMinDist b (C : Set (Fin n → F)) = n + b :=
  and_iff_right hC

/-- The zero code is never $b$-symbol MDS. -/
@[simp]
theorem not_isBSymbolMDS_bot (b n : ℕ) (F : Type*) [Field F] [DecidableEq F] :
    ¬ IsBSymbolMDS b (⊥ : LinearCode F (Fin n)) :=
  fun h ↦ h.1 rfl

/-- At `b = 1`, `IsBSymbolMDS 1 C` coincides with Hamming `IsMDS C`. -/
@[simp]
theorem isBSymbolMDS_one_iff_isMDS {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : LinearCode F (Fin n)) :
    IsBSymbolMDS 1 C ↔ IsMDS C := by
  rw [isBSymbolMDS_def, isMDS_def, bSymbolMinDist_one_eq_hammingMinDist, Fintype.card_fin]

/-- Over a finite field `F` (`2 ≤ n`), a nonzero linear code `C` is MDS symbol-pair (`b = 2`) iff
`Nat.card C = Fintype.card F ^ (n - bSymbolMinDist 2 (C : Set (Fin n → F)) + 2)`. -/
theorem isBSymbolMDS_two_iff_natCard {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 2 ≤ n) {C : LinearCode F (Fin n)} (hC : C ≠ ⊥) :
    IsBSymbolMDS 2 C ↔
      Nat.card C = Fintype.card F ^ (n - bSymbolMinDist 2 (C : Set (Fin n → F)) + 2) := by
  classical
  let _ := Fintype.ofFinite C
  have hd_ge := two_le_bSymbolMinDist_of_ne_bot hn hC
  have hd_le : bSymbolMinDist 2 (C : Set (Fin n → F)) ≤ n := bSymbolMinDist_le_card 2 _
  have hcard : Nat.card C = Fintype.card F ^ Module.finrank F C := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := C)]
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  rw [isBSymbolMDS_iff_of_ne_bot hC, hcard, Nat.pow_right_inj hq]
  omega

/-- A linear code `C : LinearCode F (Fin n)` is **$b$-symbol AMDS** if `C ≠ ⊥` and
`Module.finrank F C + bSymbolMinDist b (C : Set (Fin n → F)) = n + b - 1`. -/
def IsBSymbolAMDS (b : ℕ) {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : LinearCode F (Fin n)) : Prop :=
  C ≠ ⊥ ∧ Module.finrank F C + bSymbolMinDist b (C : Set (Fin n → F)) = n + b - 1

/-- Defining conjunction for `IsBSymbolAMDS`. -/
theorem isBSymbolAMDS_def (b : ℕ) {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : LinearCode F (Fin n)) :
    IsBSymbolAMDS b C ↔
      C ≠ ⊥ ∧ Module.finrank F C + bSymbolMinDist b (C : Set (Fin n → F)) = n + b - 1 :=
  Iff.rfl

/-- For a nonzero linear code `C`, `IsBSymbolAMDS b C` holds iff
`Module.finrank F C + bSymbolMinDist b (C : Set (Fin n → F)) = n + b - 1`. -/
@[simp, grind =]
theorem isBSymbolAMDS_iff_of_ne_bot {b n : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {C : LinearCode F (Fin n)} (hC : C ≠ ⊥) :
    IsBSymbolAMDS b C ↔
      Module.finrank F C + bSymbolMinDist b (C : Set (Fin n → F)) = n + b - 1 :=
  and_iff_right hC

/-- The zero code is never $b$-symbol AMDS. -/
@[simp]
theorem not_isBSymbolAMDS_bot (b n : ℕ) (F : Type*) [Field F] [DecidableEq F] :
    ¬ IsBSymbolAMDS b (⊥ : LinearCode F (Fin n)) :=
  fun h ↦ h.1 rfl

/-- Over a finite field `F` (`2 ≤ n`), a nonzero linear code `C` is AMDS symbol-pair (`b = 2`) iff
`Nat.card C = Fintype.card F ^ (n - bSymbolMinDist 2 (C : Set (Fin n → F)) + 1)`. -/
theorem isBSymbolAMDS_two_iff_natCard {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 2 ≤ n) {C : LinearCode F (Fin n)} (hC : C ≠ ⊥) :
    IsBSymbolAMDS 2 C ↔
      Nat.card C = Fintype.card F ^ (n - bSymbolMinDist 2 (C : Set (Fin n → F)) + 1) := by
  classical
  let _ := Fintype.ofFinite C
  have hd_ge := two_le_bSymbolMinDist_of_ne_bot hn hC
  have hd_le : bSymbolMinDist 2 (C : Set (Fin n → F)) ≤ n := bSymbolMinDist_le_card 2 _
  have hcard : Nat.card C = Fintype.card F ^ Module.finrank F C := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := C)]
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  rw [isBSymbolAMDS_iff_of_ne_bot hC, hcard, Nat.pow_right_inj hq]
  omega

end BSymbolMDSAndAMDS

/-! ### Chen--Lin--Liu constacyclic symbol-pair bound -/

section ChenLinLiu

private lemma cyclicShiftPerm_pow_val_aux {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    (((cyclicShiftPerm n) ^ k) i : ℕ) = ((i : ℕ) + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

/-- Exact symbol-pair weight transition identity: `bSymbolWeight 2 y` equals `hammingNorm y` plus
the number of cyclic transitions `i` with `y i = 0` and `y (cyclicShiftPerm n i) ≠ 0`. -/
theorem bSymbolWeight_two_eq_hammingNorm_add_transitions {n : ℕ} {α : Type*} [Zero α]
    [DecidableEq α] (y : Fin n → α) :
    bSymbolWeight 2 y = hammingNorm y +
      (Finset.univ.filter fun i : Fin n ↦ y i = 0 ∧ y (cyclicShiftPerm n i) ≠ 0).card := by
  rw [bSymbolWeight_def, hammingNorm, hammingNorm, ← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Finset.mem_union]
    constructor
    · intro h
      by_cases hyi : y i = 0
      · right
        refine ⟨hyi, fun hyi1 ↦ h (funext fun j ↦ ?_)⟩
        fin_cases j <;> simp [bSymbolRead_apply, hyi, hyi1]
      · exact Or.inl hyi
    · rintro (hyi | ⟨_, hyi1⟩)
      · intro hzero
        exact hyi (by simpa [bSymbolRead_apply] using congrFun hzero 0)
      · intro hzero
        exact hyi1 (by simpa [bSymbolRead_apply] using congrFun hzero 1)
  · rw [Finset.disjoint_filter]
    intro _ _ h1 h2
    exact h1 h2.1

private lemma exists_zero_to_nonzero_transition {n : ℕ} {α : Type*} [Zero α]
    (y : Fin n → α) (hy0 : y ≠ 0) (hnotall : ∃ j : Fin n, y j = 0) :
    ∃ i : Fin n, y i = 0 ∧ y (cyclicShiftPerm n i) ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨j₀, hj₀⟩ := hnotall
  have hn_pos : 0 < n := j₀.pos
  have : NeZero n := ⟨Nat.ne_of_gt hn_pos⟩
  have hpow : ∀ k : ℕ, y (((cyclicShiftPerm n) ^ k) j₀) = 0 := by
    intro k
    induction k with
    | zero => simpa using hj₀
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hall _ ih
  apply hy0
  ext i
  have hi_eq : ((cyclicShiftPerm n) ^ ((i.val + (n - j₀.val)) % n)) j₀ = i := by
    ext
    rw [cyclicShiftPerm_pow_val_aux]
    have hsum : (j₀.val + (i.val + (n - j₀.val)) % n) % n = i.val := by
      rw [Nat.add_mod_mod, show j₀.val + (i.val + (n - j₀.val)) = i.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    exact hsum
  rw [← hi_eq]
  exact hpow _

private lemma constacyclicShiftEquiv_pow_mem_of_isConstacyclicCode {F : Type*} [Field F]
    {n : ℕ} {c : Fˣ} {C : LinearCode F (Fin n)} (hC : IsConstacyclicCode c C)
    (k : ℕ) {y : Fin n → F} (hy : y ∈ C) :
    ((constacyclicShiftEquiv F n c) ^ k) y ∈ C := by
  induction k with
  | zero => simpa using hy
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact hC _ ih

private lemma bSymbolWeight_two_constacyclicShiftEquiv {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (c : Fˣ) (y : Fin n → F) :
    bSymbolWeight 2 (constacyclicShiftEquiv F n c y) = bSymbolWeight 2 y := by
  have heq : constacyclicShiftEquiv F n c y = fun i : Fin n ↦
      ((if (i : ℕ) = 0 then c else 1 : Fˣ) : F) * y ((cyclicShiftPerm n).symm i) := by
    ext i
    by_cases hi : (i : ℕ) = 0 <;> simp [constacyclicShiftEquiv_apply, hi, mul_comm]
  rw [heq, bSymbolWeight_comp_units, bSymbolWeight_def, bSymbolWeight_def,
    hammingNorm, hammingNorm]
  refine Finset.card_bij (fun i _ ↦ (cyclicShiftPerm n).symm i) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ (cyclicShiftPerm n).symm.injective h)
    (fun k hk ↦ ⟨cyclicShiftPerm n k, ?_, Equiv.symm_apply_apply _ k⟩)
  · rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, fun hzero ↦ hi.2 (funext fun j ↦ ?_)⟩
    have hj := congrFun hzero j
    simp only [bSymbolRead_apply, Pi.zero_apply] at hj ⊢
    have hcomm : ((cyclicShiftPerm n) ^ j.val) ((cyclicShiftPerm n).symm i) =
        (cyclicShiftPerm n).symm (((cyclicShiftPerm n) ^ j.val) i) := by
      apply (cyclicShiftPerm n).injective
      rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply,
        (Commute.self_pow (cyclicShiftPerm n) j.val).eq, Equiv.Perm.mul_apply,
        Equiv.apply_symm_apply]
    rwa [hcomm] at hj
  · rw [Finset.mem_filter] at hk ⊢
    refine ⟨Finset.mem_univ _, fun hzero ↦ hk.2 (funext fun j ↦ ?_)⟩
    have hj := congrFun hzero j
    simp only [bSymbolRead_apply, Pi.zero_apply] at hj ⊢
    have hcomm : (cyclicShiftPerm n).symm (((cyclicShiftPerm n) ^ j.val) (cyclicShiftPerm n k)) =
        ((cyclicShiftPerm n) ^ j.val) k := by
      apply (cyclicShiftPerm n).injective
      rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply,
        ← (Commute.self_pow (cyclicShiftPerm n) j.val).eq, Equiv.Perm.mul_apply]
    rwa [hcomm] at hj

private lemma hammingNorm_constacyclicShiftEquiv {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (c : Fˣ) (y : Fin n → F) :
    hammingNorm (constacyclicShiftEquiv F n c y) = hammingNorm y := by
  have heq : constacyclicShiftEquiv F n c y = fun i : Fin n ↦
      ((if (i : ℕ) = 0 then c else 1 : Fˣ) : F) * y ((cyclicShiftPerm n).symm i) := by
    ext i
    by_cases hi : (i : ℕ) = 0 <;> simp [constacyclicShiftEquiv_apply, hi, mul_comm]
  rw [← bSymbolWeight_one, heq, bSymbolWeight_comp_units, bSymbolWeight_one,
    hammingNorm, hammingNorm]
  refine Finset.card_bij (fun i _ ↦ (cyclicShiftPerm n).symm i)
    (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ (cyclicShiftPerm n).symm.injective h)
    (fun k hk ↦ ⟨cyclicShiftPerm n k, by simpa using hk, Equiv.symm_apply_apply _ k⟩)

private lemma linearIndependent_echelon_of_last_nonzero {F : Type*} [Field F] {n m : ℕ}
    (w : Fin m → (Fin n → F)) (idx : Fin m → Fin n)
    (hmono : StrictMono idx)
    (hne : ∀ r : Fin m, w r (idx r) ≠ 0)
    (hzero : ∀ r : Fin m, ∀ j : Fin n, idx r < j → w r j = 0) :
    LinearIndependent F w := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hsum
  by_contra hne_g
  have hsupp : (Finset.univ.filter fun r : Fin m ↦ g r ≠ 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne_g
    intro r
    by_contra hgr
    have hmem : r ∈ Finset.univ.filter fun r : Fin m ↦ g r ≠ 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, hgr⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty r hmem
  let r₀ : Fin m := (Finset.univ.filter fun r : Fin m ↦ g r ≠ 0).max' hsupp
  have hr₀_mem := Finset.max'_mem (Finset.univ.filter fun r : Fin m ↦ g r ≠ 0) hsupp
  have hgr₀ : g r₀ ≠ 0 := (Finset.mem_filter.mp hr₀_mem).2
  have heval := congrFun hsum (idx r₀)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  rw [Finset.sum_eq_single r₀] at heval
  · exact mul_ne_zero hgr₀ (hne r₀) heval
  · intro r _ hrr₀
    by_cases hgr : g r = 0
    · simp [hgr]
    · have hlt : r < r₀ := lt_of_le_of_ne
        (Finset.le_max' _ r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hgr⟩)) hrr₀
      rw [hzero r (idx r₀) (hmono hlt), mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ r₀) hmem

private lemma finrank_ge_of_echelon_shifted_word {F : Type*} [Field F]
    {n dH : ℕ} {c : Fˣ} {C : LinearCode F (Fin n)} (hC : IsConstacyclicCode c C)
    (hdH_ge : 2 ≤ dH) (hdH_le : dH ≤ n) {y' : Fin n → F} (hy'_mem : y' ∈ C)
    (hy'_dH_ne : y' ⟨dH - 1, by omega⟩ ≠ 0)
    (hy'_ge_zero : ∀ j : Fin n, dH ≤ j.val → y' j = 0) :
    n - dH + 1 ≤ Module.finrank F C := by
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨Nat.ne_of_gt hn_pos⟩
  let m : ℕ := n - dH + 1
  let w : Fin m → C := fun r ↦
    ⟨((constacyclicShiftEquiv F n c) ^ r.val) y',
      constacyclicShiftEquiv_pow_mem_of_isConstacyclicCode hC r.val hy'_mem⟩
  let idx : Fin m → Fin n := fun r ↦ ⟨dH - 1 + r.val, by omega⟩
  have hli : LinearIndependent F (fun r : Fin m ↦ (w r : Fin n → F)) := by
    refine linearIndependent_echelon_of_last_nonzero (fun r ↦ (w r : Fin n → F)) idx
      (fun a b hab ↦ Fin.lt_def.mpr (by dsimp [idx]; omega)) (fun r ↦ ?_) (fun r j hj ↦ ?_)
    · have hshift : ((cyclicShiftPerm n) ^ r.val) ⟨dH - 1, by omega⟩ = idx r := by
        ext
        rw [cyclicShiftPerm_pow_val_aux]
        dsimp [idx]
        rw [Nat.mod_eq_of_lt (by omega)]
      dsimp [w]
      rw [← hshift, constacyclicShiftEquiv_pow_apply_shift]
      exact mul_ne_zero hy'_dH_ne (Units.ne_zero _)
    · have hj_gt : dH - 1 + r.val < j.val := hj
      let orig : Fin n := ⟨j.val - r.val, by omega⟩
      have hshift : ((cyclicShiftPerm n) ^ r.val) orig = j := by
        ext
        rw [cyclicShiftPerm_pow_val_aux]
        dsimp [orig]
        rw [show j.val - r.val + r.val = j.val by omega, Nat.mod_eq_of_lt j.isLt]
      dsimp [w]
      rw [← hshift, constacyclicShiftEquiv_pow_apply_shift,
        hy'_ge_zero orig (by dsimp [orig]; omega), zero_mul]
  have hli_sub : LinearIndependent F w := LinearIndependent.of_comp C.subtype hli
  simpa only [Fintype.card_fin] using hli_sub.fintype_card_le_finrank

/-- **Chen--Lin--Liu constacyclic symbol-pair bound**: let `C` be a `c`-constacyclic linear code
of length `n` over an arbitrary field `F` with `2 ≤ hammingMinDist C ≤ n`. Then
`hammingMinDist C + 2 ≤ bSymbolMinDist 2 C` if and only if `C` is not a Hamming MDS code. -/
theorem hammingMinDist_add_two_le_bSymbolMinDist_iff {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} {c : Fˣ} {C : LinearCode F (Fin n)} (hC : IsConstacyclicCode c C)
    (hd_ge : 2 ≤ (C : Set (Fin n → F)).hammingMinDist)
    (hd_le : (C : Set (Fin n → F)).hammingMinDist ≤ n) :
    (C : Set (Fin n → F)).hammingMinDist + 2 ≤ bSymbolMinDist 2 (C : Set (Fin n → F)) ↔
      ¬ IsMDS C := by
  obtain ⟨dH, hdH⟩ : ∃ dH, dH = (C : Set (Fin n → F)).hammingMinDist := ⟨_, rfl⟩
  rw [← hdH] at hd_ge hd_le ⊢
  have hC_ne : C ≠ ⊥ := by
    intro hbot
    subst hbot
    simp at hdH
    omega
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨Nat.ne_of_gt hn_pos⟩
  constructor
  · intro hge hmds
    have hmds_eq : Module.finrank F C + dH = n + 1 := by
      simpa only [Fintype.card_fin, ← hdH] using hmds.finrank_add_hammingMinDist
    have hsing := finrank_add_bSymbolMinDist_le_add (b := 2) (by omega) C
    omega
  · intro hnot_mds
    have hsing_H : Module.finrank F C + dH ≤ n + 1 := by
      simpa only [Fintype.card_fin, ← hdH] using finrank_add_hammingMinDist_le_card_add_one hC_ne
    have hfin_lt : Module.finrank F C + dH ≤ n := by
      have hne : Module.finrank F C + dH ≠ n + 1 := by
        intro heq
        exact hnot_mds ((isMDS_def C).mpr
          ⟨hC_ne, by simpa only [Fintype.card_fin, ← hdH] using heq⟩)
      omega
    rw [le_bSymbolMinDist_iff_bSymbolWeight hC_ne]
    intro y hy hy0
    by_contra hwt_lt
    push Not at hwt_lt
    have hy_dH : dH ≤ hammingNorm y := by
      rw [hdH]
      exact Set.hammingMinDist_le_hammingNorm C.zero_mem hy hy0
    have hy_le_n : hammingNorm y ≤ n := by
      simpa only [Fintype.card_fin] using hammingNorm_le_card_fintype (x := y)
    have htrans := bSymbolWeight_two_eq_hammingNorm_add_transitions y
    by_cases hy_full : hammingNorm y = n
    · have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC_ne
      have hfin_pos : 0 < Module.finrank F C := Module.finrank_pos
      by_cases hdH_eq : dH = n
      · omega
      · have hn_eq : n = dH + 1 := by omega
        have hfin1 : Module.finrank F C = 1 := by omega
        have hall_y : ∀ i : Fin n, y i ≠ 0 := by
          have hcard : (Finset.univ.filter fun i : Fin n ↦ y i ≠ 0).card =
              (Finset.univ : Finset (Fin n)).card := by
            simpa [hammingNorm] using hy_full
          have hfilt := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard.ge
          intro i
          exact (Finset.mem_filter.mp (hfilt.ge (Finset.mem_univ i))).2
        have hspan : Submodule.span F ({y} : Set (Fin n → F)) = C := by
          apply Submodule.eq_of_le_of_finrank_eq
          · exact (Submodule.span_singleton_le_iff_mem y C).mpr hy
          · rw [finrank_span_singleton hy0, hfin1]
        have hdH_ge_n : n ≤ dH := by
          have hC' : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC_ne (Submodule.toAddSubgroup_injective h)
          rw [hdH]
          change n ≤ (C.toAddSubgroup : Set (Fin n → F)).hammingMinDist
          rw [Set.le_hammingMinDist_iff_hammingNorm hC']
          intro w hw hw0
          have hwC : w ∈ Submodule.span F ({y} : Set (Fin n → F)) := hspan.symm ▸ hw
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hwC
          have ha0 : a ≠ 0 := fun h ↦ hw0 (by simp [h])
          have hwa : hammingNorm (a • y) = hammingNorm y := by
            rw [hammingNorm, hammingNorm]
            congr 1
            ext i
            simp [ha0]
          exact (hwa.trans hy_full).ge
        omega
    · have hex_zero : ∃ j : Fin n, y j = 0 := by
        by_contra hall
        push Not at hall
        have hfilt : (Finset.univ.filter fun i : Fin n ↦ y i ≠ 0) = Finset.univ := by
          ext i; simp [hall i]
        apply hy_full
        rw [hammingNorm, hfilt, Finset.card_univ, Fintype.card_fin]
      obtain ⟨i₀, hi₀_zero, hi₀_succ⟩ := exists_zero_to_nonzero_transition y hy0 hex_zero
      obtain ⟨t, ht⟩ : ∃ t, t = (Finset.univ.filter fun i : Fin n ↦
          y i = 0 ∧ y (cyclicShiftPerm n i) ≠ 0).card := ⟨_, rfl⟩
      rw [← ht] at htrans
      have hT_pos : 1 ≤ t := by
        rw [ht]
        exact Finset.one_le_card.mpr
          ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_zero, hi₀_succ⟩⟩
      have hT_eq1 : t = 1 := by omega
      have hy_eq_dH : hammingNorm y = dH := by omega
      let k : ℕ := n - 1 - i₀.val
      let y' : Fin n → F := ((constacyclicShiftEquiv F n c) ^ k) y
      have hy'_mem : y' ∈ C := constacyclicShiftEquiv_pow_mem_of_isConstacyclicCode hC k hy
      have hy'_norm : hammingNorm y' = dH := by
        have hpow_norm : ∀ m : ℕ, hammingNorm (((constacyclicShiftEquiv F n c) ^ m) y) =
            hammingNorm y := fun m ↦ by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ', mul_apply_eq_comp, hammingNorm_constacyclicShiftEquiv, ih]
        exact (hpow_norm k).trans hy_eq_dH
      have hy'_wt2 : bSymbolWeight 2 y' = dH + 1 := by
        have hpow_wt : ∀ m : ℕ, bSymbolWeight 2 (((constacyclicShiftEquiv F n c) ^ m) y) =
            bSymbolWeight 2 y := fun m ↦ by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ', mul_apply_eq_comp, bSymbolWeight_two_constacyclicShiftEquiv, ih]
        have hy_wt2 : bSymbolWeight 2 y = dH + 1 := by omega
        exact (hpow_wt k).trans hy_wt2
      have hk_last : ((cyclicShiftPerm n) ^ k) i₀ = ⟨n - 1, by omega⟩ := by
        ext
        rw [cyclicShiftPerm_pow_val_aux]
        dsimp [k]
        rw [show i₀.val + (n - 1 - i₀.val) = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      have hk_zero : ((cyclicShiftPerm n) ^ k) (cyclicShiftPerm n i₀) = 0 := by
        ext
        rw [cyclicShiftPerm_pow_val_aux, cyclicShiftPerm_apply_val]
        dsimp [k]
        rw [Nat.mod_add_mod, show i₀.val + 1 + (n - 1 - i₀.val) = n by omega, Nat.mod_self]
      have hy'_last : y' ⟨n - 1, by omega⟩ = 0 := by
        dsimp [y']
        rw [← hk_last, constacyclicShiftEquiv_pow_apply_shift, hi₀_zero, zero_mul]
      have hy'_zero : y' 0 ≠ 0 := by
        dsimp [y']
        rw [← hk_zero, constacyclicShiftEquiv_pow_apply_shift]
        exact mul_ne_zero hi₀_succ (Units.ne_zero _)
      let Tfin' := Finset.univ.filter fun i : Fin n ↦ y' i = 0 ∧ y' (cyclicShiftPerm n i) ≠ 0
      have hT'_card : Tfin'.card = 1 := by
        have htr := bSymbolWeight_two_eq_hammingNorm_add_transitions y'
        obtain ⟨t', ht'⟩ : ∃ t', t' = (Finset.univ.filter fun i : Fin n ↦
            y' i = 0 ∧ y' (cyclicShiftPerm n i) ≠ 0).card := ⟨_, rfl⟩
        rw [← ht'] at htr ⊢
        omega
      have hlast_mem : ⟨n - 1, by omega⟩ ∈ Tfin' := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'_last, ?_⟩
        have hsucc : cyclicShiftPerm n ⟨n - 1, by omega⟩ = 0 := by
          ext
          rw [cyclicShiftPerm_apply_val]
          dsimp
          rw [show n - 1 + 1 = n by omega, Nat.mod_self]
        rwa [hsucc]
      have hT'_eq : Tfin' = {⟨n - 1, by omega⟩} := by
        apply Finset.eq_of_subset_of_card_le
        · intro i hi
          rw [Finset.mem_singleton]
          by_contra hne
          have hpair : ({i, ⟨n - 1, by omega⟩} : Finset (Fin n)).card ≤ Tfin'.card := by
            refine Finset.card_le_card fun z hz ↦ ?_
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hi
            · rw [Finset.mem_singleton.mp hz']
              exact hlast_mem
          rw [Finset.card_pair hne, hT'_card] at hpair
          omega
        · rw [Finset.card_singleton, hT'_card]
      have hdown : ∀ m₁ m₂ : Fin n, m₁ ≤ m₂ → y' m₂ ≠ 0 → y' m₁ ≠ 0 := by
        intro m₁ m₂ hle hm₂
        obtain ⟨δ, hδ⟩ : ∃ δ : ℕ, m₂.val = m₁.val + δ := ⟨m₂.val - m₁.val, by omega⟩
        induction δ generalizing m₁ m₂ with
        | zero =>
          have : m₁ = m₂ := Fin.ext (by omega)
          rwa [this]
        | succ δ ih =>
          have hm_mid_lt_n : m₁.val + δ < n := by omega
          let m_mid : Fin n := ⟨m₁.val + δ, hm_mid_lt_n⟩
          have hm_mid_ne : y' m_mid ≠ 0 := by
            intro hm_mid0
            have hm_mid_lt : m_mid.val < n - 1 := by dsimp [m_mid]; omega
            have hsucc_eq : cyclicShiftPerm n m_mid = m₂ := by
              ext
              rw [cyclicShiftPerm_apply_val]
              dsimp [m_mid]
              rw [Nat.mod_eq_of_lt (by omega)]
              omega
            have hmem : m_mid ∈ Tfin' :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_mid0, hsucc_eq ▸ hm₂⟩
            rw [hT'_eq, Finset.mem_singleton] at hmem
            have hval := congrArg Fin.val hmem
            dsimp [m_mid] at hval
            omega
          exact ih m₁ m_mid (Fin.le_def.mpr (by dsimp [m_mid]; omega)) hm_mid_ne (by dsimp [m_mid])
      have hsupp_eq : (Finset.univ.filter fun i : Fin n ↦ y' i ≠ 0) =
          (Finset.univ.filter fun i : Fin n ↦ i.val < dH) := by
        have hcard_lt : (Finset.univ.filter fun i : Fin n ↦ i.val < dH).card = dH := by
          let emb : Fin dH → Fin n := fun j ↦ ⟨j.val, by omega⟩
          have hinj : Function.Injective emb :=
            fun a b h ↦ Fin.ext (by simpa [emb] using congrArg Fin.val h)
          have himg : (Finset.univ.filter fun i : Fin n ↦ i.val < dH) = Finset.univ.image emb := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun h ↦ ⟨⟨i.val, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
          rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        apply Finset.eq_of_subset_of_card_le
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_univ i, ?_⟩
          by_contra hge
          push Not at hge
          have hsub_ge : (Finset.univ.filter fun j : Fin n ↦ j.val < dH + 1) ⊆
              (Finset.univ.filter fun j : Fin n ↦ y' j ≠ 0) := by
            intro j hj
            rw [Finset.mem_filter] at hj ⊢
            exact ⟨Finset.mem_univ j, hdown j i (by omega) hi.2⟩
          have hcard_ge := Finset.card_le_card hsub_ge
          have hcard_dH1 : (Finset.univ.filter fun j : Fin n ↦ j.val < dH + 1).card = dH + 1 := by
            let emb : Fin (dH + 1) → Fin n := fun j ↦ ⟨j.val, by omega⟩
            have hinj : Function.Injective emb :=
              fun a b h ↦ Fin.ext (by simpa [emb] using congrArg Fin.val h)
            have himg : (Finset.univ.filter fun j : Fin n ↦ j.val < dH + 1) =
                Finset.univ.image emb := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              exact ⟨fun h ↦ ⟨⟨j.val, h⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.isLt⟩
            rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
          rw [hcard_dH1, ← hammingNorm, hy'_norm] at hcard_ge
          omega
        · rw [← hammingNorm, hy'_norm, hcard_lt]
      have hy'_dH_ne : y' ⟨dH - 1, by omega⟩ ≠ 0 := by
        have hmem : (⟨dH - 1, by omega⟩ : Fin n) ∈ Finset.univ.filter fun i : Fin n ↦ i.val < dH :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        rw [← hsupp_eq, Finset.mem_filter] at hmem
        exact hmem.2
      have hy'_ge_zero : ∀ j : Fin n, dH ≤ j.val → y' j = 0 := by
        intro j hj
        by_contra hne
        have hmem : j ∈ Finset.univ.filter fun i : Fin n ↦ y' i ≠ 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
        rw [hsupp_eq, Finset.mem_filter] at hmem
        omega
      have hfin_ge :=
        finrank_ge_of_echelon_shifted_word hC hd_ge hd_le hy'_mem hy'_dH_ne hy'_ge_zero
      omega

/-- Specialization of `hammingMinDist_add_two_le_bSymbolMinDist_iff` to cyclic codes. -/
theorem hammingMinDist_add_two_le_bSymbolMinDist_iff_of_isCyclicCode {F : Type*} [Field F]
    [DecidableEq F] {n : ℕ} {C : LinearCode F (Fin n)} (hC : IsCyclicCode C)
    (hd_ge : 2 ≤ (C : Set (Fin n → F)).hammingMinDist)
    (hd_le : (C : Set (Fin n → F)).hammingMinDist ≤ n) :
    (C : Set (Fin n → F)).hammingMinDist + 2 ≤ bSymbolMinDist 2 (C : Set (Fin n → F)) ↔
      ¬ IsMDS C :=
  hammingMinDist_add_two_le_bSymbolMinDist_iff
    (isConstacyclicCode_one_iff_isCyclicCode.mpr hC) hd_ge hd_le

end ChenLinLiu

/-! ### Concrete `[Nontrivial]` witnesses -/

section ConcreteWitnesses

private lemma finrank_zmod_two_code_witness_sq :
    Module.finrank (ZMod 2) (cyclicCodeOfGenPoly (R := ZMod 2) 4 (X ^ 2 - 1)) = 2 := by
  have hdvd : (X ^ 2 - 1 : (ZMod 2)[X]) ∣ X ^ 4 - 1 :=
    ⟨X ^ 2 + 1, by ring⟩
  rw [finrank_cyclicCodeOfGenPoly hdvd]
  have hdeg : (X ^ 2 - 1 : (ZMod 2)[X]).natDegree = 2 := by
    rw [sub_eq_add_neg, ← C_1, ← map_neg, Polynomial.natDegree_X_pow_add_C]
  rw [hdeg]

private lemma mem_zmod_two_code_witness_sq_iff (v : Fin 4 → ZMod 2) :
    v ∈ cyclicCodeOfGenPoly (R := ZMod 2) 4 (X ^ 2 - 1) ↔
      v 0 = v 2 ∧ v 1 = v 3 := by
  rw [mem_cyclicCodeOfGenPoly]
  constructor
  · rintro ⟨q, hq⟩
    have hq_deg : ∀ k : ℕ, 2 ≤ k → q.coeff k = 0 := by
      intro k hk
      by_cases hq0 : q = 0
      · simp [hq0]
      · by_contra hck
        have hd_ge : 2 ≤ q.natDegree := hk.trans (Polynomial.le_natDegree_of_ne_zero hck)
        have hcoeff_ge := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff (q.natDegree + 2)) hq
        rw [coeff_codewordToPoly_of_ge v (by omega)] at hcoeff_ge
        simp only [sub_mul, mul_comm (X ^ 2 : (ZMod 2)[X]), coeff_mul_X_pow', one_mul,
          coeff_sub, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < q.natDegree + 2),
          sub_zero] at hcoeff_ge
        exact Polynomial.leadingCoeff_ne_zero.mpr hq0 hcoeff_ge.symm
    have h0 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) hq
    have h1 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) hq
    have h2 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 2) hq
    have h3 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 3) hq
    simp only [sub_mul, mul_comm (X ^ 2 : (ZMod 2)[X]),
      coeff_mul_X_pow', one_mul, coeff_sub] at h0 h1 h2 h3
    simp only [show ¬ (2 ≤ (0 : ℕ)) by omega, show ¬ (2 ≤ (1 : ℕ)) by omega,
      show 2 ≤ (2 : ℕ) by omega, show 2 ≤ (3 : ℕ) by omega, ↓reduceIte, zero_sub,
      Nat.sub_self, show 3 - 2 = 1 by rfl, hq_deg 2 (by omega), hq_deg 3 (by omega),
      sub_zero] at h0 h1 h2 h3
    rw [coeff_codewordToPoly v ⟨0, by omega⟩] at h0
    rw [coeff_codewordToPoly v ⟨1, by omega⟩] at h1
    rw [coeff_codewordToPoly v ⟨2, by omega⟩] at h2
    rw [coeff_codewordToPoly v ⟨3, by omega⟩] at h3
    constructor
    · change v ⟨0, by omega⟩ = v ⟨2, by omega⟩
      rw [h0, h2]
      exact CharTwo.neg_eq _
    · change v ⟨1, by omega⟩ = v ⟨3, by omega⟩
      rw [h1, h3]
      exact CharTwo.neg_eq _
  · rintro ⟨h02, h13⟩
    refine ⟨C (v 0) + C (v 1) * X, ?_⟩
    ext k
    by_cases hk : k < 4
    · have hk_fin : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk_fin with rfl | rfl | rfl | rfl
      · simpa using (coeff_codewordToPoly v ⟨0, by omega⟩)
      · rw [coeff_codewordToPoly v ⟨1, by omega⟩]
        simp [sub_mul, mul_add, mul_comm (X ^ 2 : (ZMod 2)[X]),
          coeff_mul_X_pow', CharTwo.neg_eq]
      · rw [coeff_codewordToPoly v ⟨2, by omega⟩, h02]
        simp [sub_mul, mul_comm (X ^ 2 : (ZMod 2)[X]), coeff_mul_X_pow']
      · rw [coeff_codewordToPoly v ⟨3, by omega⟩, h13]
        simp [sub_mul, add_mul, mul_assoc, mul_comm (X ^ 2 : (ZMod 2)[X]), coeff_mul_X_pow']
    · have hk4 : 4 ≤ k := by omega
      rw [coeff_codewordToPoly_of_ge v hk4]
      have hdeg_rhs : ((X ^ 2 - 1) * (C (v 0) + C (v 1) * X) : (ZMod 2)[X]).degree ≤ 3 := by
        compute_degree!
      exact (Polynomial.coeff_eq_zero_of_degree_lt (hdeg_rhs.trans_lt (Nat.cast_lt.mpr hk4))).symm

/-- Positive `[Nontrivial]` witness over `ZMod 2`: the length-`4` cyclic code `⟨X ^ 2 - 1⟩`
has `d_H = 2` (not Hamming MDS), `d_2 = 4 ≥ d_H + 2`, and is an MDS `(4, 4)_2` symbol-pair code. -/
theorem isBSymbolMDS_two_genPoly_X_sq_sub_one_zmod_two :
    let C := cyclicCodeOfGenPoly (R := ZMod 2) 4 (X ^ 2 - 1)
    ¬ IsMDS C ∧
      (C : Set (Fin 4 → ZMod 2)).hammingMinDist = 2 ∧
      bSymbolMinDist 2 (C : Set (Fin 4 → ZMod 2)) = 4 ∧
      IsBSymbolMDS 2 C := by
  intro C
  have hfin : Module.finrank (ZMod 2) C = 2 := finrank_zmod_two_code_witness_sq
  have hC_ne : C ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hfin
    omega
  have hw_mem : (![1, 0, 1, 0] : Fin 4 → ZMod 2) ∈ C := by
    rw [mem_zmod_two_code_witness_sq_iff]
    decide
  have hw_ne : (![1, 0, 1, 0] : Fin 4 → ZMod 2) ≠ 0 := by decide
  have hdH_ge : 2 ≤ (C : Set (Fin 4 → ZMod 2)).hammingMinDist := by
    have hE : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC_ne (Submodule.toAddSubgroup_injective h)
    change 2 ≤ (C.toAddSubgroup : Set (Fin 4 → ZMod 2)).hammingMinDist
    rw [Set.le_hammingMinDist_iff_hammingNorm hE]
    intro v hv hv0
    have hv' : v 0 = v 2 ∧ v 1 = v 3 := (mem_zmod_two_code_witness_sq_iff v).mp hv
    clear hv
    revert v
    decide
  have hdH_le : (C : Set (Fin 4 → ZMod 2)).hammingMinDist ≤ 2 := by
    have hle := Set.hammingMinDist_le_hammingNorm C.zero_mem hw_mem hw_ne
    have hwt : hammingNorm (![1, 0, 1, 0] : Fin 4 → ZMod 2) = 2 := by decide
    omega
  have hdH : (C : Set (Fin 4 → ZMod 2)).hammingMinDist = 2 := le_antisymm hdH_le hdH_ge
  have hnot_mds : ¬ IsMDS C := by
    intro hmds
    have := hmds.finrank_add_hammingMinDist
    simp only [Fintype.card_fin, hfin, hdH] at this
    omega
  have hd2_ge : 4 ≤ bSymbolMinDist 2 (C : Set (Fin 4 → ZMod 2)) := by
    have hcyc : IsCyclicCode C :=
      isCyclicCode_cyclicCodeOfGenPoly ⟨X ^ 2 + 1, by ring⟩
    have hcll := (hammingMinDist_add_two_le_bSymbolMinDist_iff_of_isCyclicCode hcyc
      (by omega) (by omega)).mpr hnot_mds
    omega
  have hd2_le : bSymbolMinDist 2 (C : Set (Fin 4 → ZMod 2)) ≤ 4 :=
    bSymbolMinDist_le_card 2 _
  have hd2 : bSymbolMinDist 2 (C : Set (Fin 4 → ZMod 2)) = 4 := le_antisymm hd2_le hd2_ge
  exact ⟨hnot_mds, hdH, hd2, (isBSymbolMDS_iff_of_ne_bot hC_ne).mpr (by omega)⟩

/-- Sharpness `[Nontrivial]` witness over `ZMod 2`: the length-`4` repetition code
`⟨X ^ 3 + X ^ 2 + X + 1⟩` is Hamming MDS (`d_H = 4`, `dim = 1`), violates `d_2 ≥ d_H + 2`
(`d_2 = 4`), and is an AMDS `(4, 4)_2` symbol-pair code. -/
theorem isBSymbolAMDS_two_genPoly_rep_zmod_two :
    let C := cyclicCodeOfGenPoly (R := ZMod 2) 4 (X ^ 3 + X ^ 2 + X + 1)
    IsMDS C ∧
      bSymbolMinDist 2 (C : Set (Fin 4 → ZMod 2)) = 4 ∧
      ¬ ((C : Set (Fin 4 → ZMod 2)).hammingMinDist + 2 ≤
        bSymbolMinDist 2 (C : Set (Fin 4 → ZMod 2))) ∧
      IsBSymbolAMDS 2 C := by
  intro C
  have hdvd : (X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ X ^ 4 - 1 := by
    refine ⟨X - 1, ?_⟩
    ring_nf
  have hfin : Module.finrank (ZMod 2) C = 1 := by
    rw [finrank_cyclicCodeOfGenPoly hdvd]
    have hdeg : (X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 3 := by
      compute_degree!
    rw [hdeg]
  have hC_ne : C ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hfin
    omega
  have h1_mem : (![1, 1, 1, 1] : Fin 4 → ZMod 2) ∈ C := by
    rw [mem_cyclicCodeOfGenPoly]
    refine ⟨1, ?_⟩
    ext k
    by_cases hk : k < 4
    · have hk_fin : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk_fin with rfl | rfl | rfl | rfl
      · simpa using (coeff_codewordToPoly (![1, 1, 1, 1] : Fin 4 → ZMod 2) ⟨0, by omega⟩)
      · rw [coeff_codewordToPoly (![1, 1, 1, 1] : Fin 4 → ZMod 2) ⟨1, by omega⟩]
        simp [coeff_X, coeff_one]
      · rw [coeff_codewordToPoly (![1, 1, 1, 1] : Fin 4 → ZMod 2) ⟨2, by omega⟩]
        simp [coeff_X, coeff_one]
      · rw [coeff_codewordToPoly (![1, 1, 1, 1] : Fin 4 → ZMod 2) ⟨3, by omega⟩]
        simp [coeff_X, coeff_one]
    · have hk4 : 4 ≤ k := by omega
      rw [coeff_codewordToPoly_of_ge _ hk4, mul_one]
      have hdeg_le : (X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]).degree ≤ 3 := by
        compute_degree!
      exact (Polynomial.coeff_eq_zero_of_degree_lt (hdeg_le.trans_lt (Nat.cast_lt.mpr hk4))).symm
  have h1_ne : (![1, 1, 1, 1] : Fin 4 → ZMod 2) ≠ 0 := by decide
  have hspan :
      Submodule.span (ZMod 2) ({(![1, 1, 1, 1] : Fin 4 → ZMod 2)} : Set (Fin 4 → ZMod 2)) = C := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (Submodule.span_singleton_le_iff_mem (![1, 1, 1, 1] : Fin 4 → ZMod 2) C).mpr h1_mem
    · rw [finrank_span_singleton h1_ne, hfin]
  have hdH : (C : Set (Fin 4 → ZMod 2)).hammingMinDist = 4 := by
    refine le_antisymm (Set.hammingMinDist_le_card.trans_eq (Fintype.card_fin 4)) ?_
    have hE : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC_ne (Submodule.toAddSubgroup_injective h)
    change 4 ≤ (C.toAddSubgroup : Set (Fin 4 → ZMod 2)).hammingMinDist
    rw [Set.le_hammingMinDist_iff_hammingNorm hE]
    intro v hv hv0
    have hv' :
        v ∈ Submodule.span (ZMod 2) ({(![1, 1, 1, 1] : Fin 4 → ZMod 2)} : Set (Fin 4 → ZMod 2)) :=
      hspan.symm ▸ hv
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv'
    have ha : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases ha a with rfl | rfl
    · exact absurd (zero_smul _ _) hv0
    · decide
  have hmds : IsMDS C := (isMDS_iff_of_ne_bot hC_ne).mpr (by simp [hfin, hdH])
  have hd2_ge : 4 ≤ bSymbolMinDist 2 (C : Set (Fin 4 → ZMod 2)) := by
    rw [le_bSymbolMinDist_iff_bSymbolWeight hC_ne]
    intro v hv hv0
    have hv' :
        v ∈ Submodule.span (ZMod 2) ({(![1, 1, 1, 1] : Fin 4 → ZMod 2)} : Set (Fin 4 → ZMod 2)) :=
      hspan.symm ▸ hv
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv'
    have ha : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases ha a with rfl | rfl
    · exact absurd (zero_smul _ _) hv0
    · decide
  have hd2 : bSymbolMinDist 2 (C : Set (Fin 4 → ZMod 2)) = 4 :=
    le_antisymm (bSymbolMinDist_le_card 2 _) hd2_ge
  exact ⟨hmds, hd2, by omega, (isBSymbolAMDS_iff_of_ne_bot hC_ne).mpr (by omega)⟩

end ConcreteWitnesses

end InformationTheory
