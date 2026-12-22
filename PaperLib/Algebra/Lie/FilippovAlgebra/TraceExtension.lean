module

public import PaperLib.Algebra.Lie.FilippovAlgebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Trace Extensions of Filippov Algebras by Bracket-Annihilating Linear Forms

Given an `n`-ary Filippov algebra `L` over a commutative ring `R` and an `R`-linear form
`f : L →ₗ[R] R` satisfying `IsBracketTrace R n f` (`f (bracket R x) = 0` for all `x : Fin n → L`),
the Laplace-type alternating `(n + 1)`-ary bracket `traceExtensionBracket R n f` equips `L` (and the
type wrapper `TraceExtendedFilippov R n L f`) with an `(n + 1)`-ary `FilippovAlgebra` structure over
`R` that remains annihilated by `f`.

## Main declarations
- `Algebra.FilippovAlgebra.IsBracketTrace`, `Algebra.FilippovAlgebra.bracketTraceSubmodule`
- `Algebra.FilippovAlgebra.traceExtensionBracket`,
  `Algebra.FilippovAlgebra.traceExtensionBracket_apply`,
  `Algebra.FilippovAlgebra.traceExtensionBracket_snoc`
- `Algebra.FilippovAlgebra.apply_traceExtensionBracket_eq_zero`,
  `Algebra.FilippovAlgebra.IsBracketTrace.traceExtension`,
  `Algebra.FilippovAlgebra.traceExtensionBracket_filippov`
- `Algebra.FilippovAlgebra.traceExtendedFilippovAlgebra`,
  `Algebra.FilippovAlgebra.TraceExtendedFilippov`
- `Algebra.FilippovAlgebra.detAbelianProjTrace`,
  `Algebra.FilippovAlgebra.isBracketTrace_detAbelianProjTrace`,
  `Algebra.FilippovAlgebra.exists_traceExtended_bracket_ne_zero`

## References

* Shuai Hou, Yunhe Sheng, *Reynolds $n$-Lie algebras and NS-$n$-Lie algebras*, arXiv:2108.04407
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Algebra.FilippovAlgebra

/-! ### 1. Bracket-Annihilating Linear Forms (`IsBracketTrace`) -/

section TraceForms
variable (R : Type*) (n : ℕ) {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [FilippovAlgebra R n L]

/-- An `R`-linear functional `f : L →ₗ[R] R` is a bracket trace on an `n`-ary Filippov algebra `L`
if `f` vanishes on all `n`-ary brackets `bracket R x`. -/
def IsBracketTrace (f : L →ₗ[R] R) : Prop :=
  ∀ x : Fin n → L, f (bracket R x) = 0

/-- Definitional unfolding of `FilippovAlgebra.IsBracketTrace`. -/
theorem isBracketTrace_def (f : L →ₗ[R] R) :
    IsBracketTrace R n f = ∀ x : Fin n → L, f (bracket R x) = 0 := by rfl

@[simp, grind =]
theorem isBracketTrace_iff {f : L →ₗ[R] R} :
    IsBracketTrace R n f ↔ ∀ x : Fin n → L, f (bracket R x) = 0 := Iff.rfl

variable {R n}

/-- Alternating-map characterization of `FilippovAlgebra.IsBracketTrace`. -/
theorem isBracketTrace_iff_compAlternatingMap_eq_zero {f : L →ₗ[R] R} :
    IsBracketTrace R n f ↔ f.compAlternatingMap (bracket R (n := n)) = 0 := by
  rw [AlternatingMap.ext_iff]
  exact forall_congr' fun _ ↦ Iff.rfl

/-- The zero functional is a bracket trace on every `n`-ary Filippov algebra. -/
theorem isBracketTrace_zero : IsBracketTrace R n (0 : L →ₗ[R] R) := fun _ ↦ by simp

/-- Bracket traces are closed under addition. -/
theorem IsBracketTrace.add {f g : L →ₗ[R] R}
    (hf : IsBracketTrace R n f) (hg : IsBracketTrace R n g) :
    IsBracketTrace R n (f + g) := fun x ↦ by simp [hf x, hg x]

/-- Bracket traces are closed under negation. -/
theorem IsBracketTrace.neg {f : L →ₗ[R] R} (hf : IsBracketTrace R n f) :
    IsBracketTrace R n (-f) := fun x ↦ by simp [hf x]

/-- Bracket traces are closed under subtraction. -/
theorem IsBracketTrace.sub {f g : L →ₗ[R] R}
    (hf : IsBracketTrace R n f) (hg : IsBracketTrace R n g) :
    IsBracketTrace R n (f - g) := fun x ↦ by simp [hf x, hg x]

/-- Bracket traces are closed under scalar multiplication. -/
theorem IsBracketTrace.smul (c : R) {f : L →ₗ[R] R} (hf : IsBracketTrace R n f) :
    IsBracketTrace R n (c • f) := fun x ↦ by simp [hf x]

variable (R n L) in
/-- Submodule of `L →ₗ[R] R` consisting of all bracket traces on `L`. -/
def bracketTraceSubmodule : Submodule R (L →ₗ[R] R) where
  carrier := {f | IsBracketTrace R n f}
  zero_mem' := isBracketTrace_zero
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

@[simp, grind =]
theorem mem_bracketTraceSubmodule {f : L →ₗ[R] R} :
    f ∈ bracketTraceSubmodule R n L ↔ IsBracketTrace R n f := Iff.rfl

end TraceForms

/-! ### 2. Alternating `(n + 1)`-Ary Trace-Extended Bracket -/

section TraceBracket

private theorem removeNth_update_succAbove {n : ℕ} {α : Type*} (i : Fin (n + 1)) (s : Fin n)
    (x : Fin (n + 1) → α) (v : α) :
    i.removeNth (Function.update x (i.succAbove s) v) = Function.update (i.removeNth x) s v := by
  ext j
  rcases eq_or_ne j s with rfl | hjs
  · simp [Fin.removeNth]
  · have hne : i.succAbove j ≠ i.succAbove s := Fin.succAbove_right_injective.ne hjs
    simp [Fin.removeNth, Function.update_of_ne hne, Function.update_of_ne hjs]

private def traceSummandMultilinear (R : Type*) (n : ℕ) {L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] [FilippovAlgebra R n L] (f : L →ₗ[R] R) (i : Fin (n + 1)) :
    (Fin (n + 1) → L) →ₘₗ[R] L where
  toFun x := f (x i) • bracket R (i.removeNth x)
  map_update_add' {dec} x k u v := by
    rw [Subsingleton.elim dec (instDecidableEqFin (n + 1))]
    rcases eq_or_ne k i with rfl | hki
    · simp [add_smul]
    · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hki
      simp [smul_add]
  map_update_smul' {dec} x k c u := by
    rw [Subsingleton.elim dec (instDecidableEqFin (n + 1))]
    rcases eq_or_ne k i with rfl | hki
    · simp [mul_smul]
    · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hki
      simp [smul_comm c (f (x i))]

private theorem succAbove_pred_of_lt {m : ℕ} {j k : Fin (m + 2)} (hjk : j < k) :
    j.succAbove (k.pred (Fin.ne_zero_of_lt hjk)) = k := by
  have hs : (k.pred (Fin.ne_zero_of_lt hjk)).val = k.val - 1 :=
    Fin.val_pred k (Fin.ne_zero_of_lt hjk)
  have hlt : j.val < k.val := hjk
  ext
  dsimp only [Fin.succAbove]
  split_ifs with h
  · simp only [Fin.lt_def, Fin.val_castSucc, hs] at h
    omega
  · simp only [Fin.val_succ, hs]
    omega

private theorem succAbove_castPred_of_lt {m : ℕ} {j k : Fin (m + 2)} (hjk : j < k) :
    k.succAbove (j.castPred (Fin.ne_last_of_lt hjk)) = j := by
  have ht : (j.castPred (Fin.ne_last_of_lt hjk)).val = j.val := rfl
  have hlt : j.val < k.val := hjk
  ext
  dsimp only [Fin.succAbove]
  split_ifs with h
  · exact ht
  · simp only [Fin.lt_def, Fin.val_castSucc, ht] at h
    omega

private theorem removeNth_insert_cancel {R : Type*} {m : ℕ} {L : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] [FilippovAlgebra R (m + 1) L]
    (y : Fin (m + 2) → L) (B : L) {j k : Fin (m + 2)} (hjk : j < k) :
    let s : Fin (m + 1) := k.pred (Fin.ne_zero_of_lt hjk)
    let t : Fin (m + 1) := j.castPred (Fin.ne_last_of_lt hjk)
    (-1 : R) ^ j.val • bracket R (Function.update (j.removeNth y) s B) +
      (-1 : R) ^ k.val • bracket R (Function.update (k.removeNth y) t B) = 0 := by
  intro s t
  have hs_val : s.val = k.val - 1 := Fin.val_pred k (Fin.ne_zero_of_lt hjk)
  have ht_val : t.val = j.val := rfl
  have hj_lt : j.val < k.val := hjk
  have hrem_eq : s.removeNth (j.removeNth y) = t.removeNth (k.removeNth y) := by
    ext r
    change y (j.succAbove (s.succAbove r)) = y (k.succAbove (t.succAbove r))
    congr 1
    ext
    dsimp only [Fin.succAbove]
    split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, hs_val, ht_val] at * <;>
      omega
  rw [← (bracket R).smul_map_snoc_removeNth s (j.removeNth y) B,
    ← (bracket R).smul_map_snoc_removeNth t (k.removeNth y) B, hrem_eq, smul_smul, smul_smul,
    ← pow_add, ← pow_add, ← add_smul]
  have hsum_odd : (j.val + (m - s.val)) + (k.val + (m - t.val)) = 2 * m + 1 := by
    have hk_le : k.val ≤ m + 1 := Nat.lt_succ_iff.mp k.isLt
    omega
  have hsign : (-1 : R) ^ (j.val + (m - s.val)) + (-1 : R) ^ (k.val + (m - t.val)) = 0 := by
    rcases Nat.even_or_odd (j.val + (m - s.val)) with he | ho
    · have ho' : Odd (k.val + (m - t.val)) := by
        rcases he with ⟨c, hc⟩
        exact ⟨m - c, by omega⟩
      rw [he.neg_one_pow, ho'.neg_one_pow, add_neg_cancel]
    · have he' : Even (k.val + (m - t.val)) := by
        rcases ho with ⟨c, hc⟩
        exact ⟨m - c, by omega⟩
      rw [ho.neg_one_pow, he'.neg_one_pow, neg_add_cancel]
  rw [hsign, zero_smul]

private theorem traceExtension_sum_eq_zero_of_lt {R : Type*} {n : ℕ} {L : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] [FilippovAlgebra R n L] (f : L →ₗ[R] R)
    (x : Fin (n + 1) → L) {a b : Fin (n + 1)} (hx : x a = x b) (hab : a < b) :
    ∑ i : Fin (n + 1), (-1 : R) ^ i.val • (f (x i) • bracket R (i.removeNth x)) = 0 := by
  rcases n with _ | m
  · exact absurd hab (by omega)
  have hvanish : ∀ i : Fin (m + 2), i ≠ a ∧ i ≠ b →
      (-1 : R) ^ i.val • (f (x i) • bracket R (i.removeNth x)) = 0 := by
    rintro i ⟨hia, hib⟩
    obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hia.symm
    obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hib.symm
    have hab' : a' ≠ b' := fun h ↦ hab.ne (ha'.symm.trans (by rw [h, hb']))
    have hzero : bracket R (i.removeNth x) = 0 :=
      bracket_eq_zero_of_eq R (i.removeNth x)
        (by simp [Fin.removeNth, ha', hb', hx]) hab'
    simp [hzero]
  rw [Fintype.sum_eq_add a b hab.ne hvanish]
  let s : Fin (m + 1) := b.pred (Fin.ne_zero_of_lt hab)
  let t : Fin (m + 1) := a.castPred (Fin.ne_last_of_lt hab)
  have has : a.succAbove s = b := succAbove_pred_of_lt hab
  have hbt : b.succAbove t = a := succAbove_castPred_of_lt hab
  have hupa : Function.update (a.removeNth x) s (x a) = a.removeNth x :=
    Function.update_eq_self_iff.mpr (by simp [Fin.removeNth, has, hx.symm])
  have hupb : Function.update (b.removeNth x) t (x a) = b.removeNth x :=
    Function.update_eq_self_iff.mpr (by simp [Fin.removeNth, hbt])
  have hcancel := removeNth_insert_cancel (R := R) x (x a) hab
  dsimp only at hcancel
  rw [hupa, hupb] at hcancel
  rw [← hx, smul_comm ((-1 : R) ^ a.val) (f (x a)), smul_comm ((-1 : R) ^ b.val) (f (x a)),
    ← smul_add, hcancel, smul_zero]

/-- Laplace-type alternating `(n + 1)`-ary trace-extension bracket sending `x : Fin (n + 1) → L` to
`∑ i : Fin (n + 1), (-1)^i • f (x i) • bracket R (i.removeNth x)`. -/
def traceExtensionBracket (R : Type*) (n : ℕ) {L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] [FilippovAlgebra R n L] (f : L →ₗ[R] R) : L [⋀^Fin (n + 1)]→ₗ[R] L where
  toMultilinearMap := ∑ i : Fin (n + 1), (-1 : R) ^ i.val • traceSummandMultilinear R n f i
  map_eq_zero_of_eq' x a b hx hab := by
    change (∑ i : Fin (n + 1), (-1 : R) ^ i.val • traceSummandMultilinear R n f i) x = 0
    simp only [sum_apply, smul_apply]
    dsimp only [traceSummandMultilinear, MultilinearMap.coe_mk]
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact traceExtension_sum_eq_zero_of_lt f x hx hlt
    · exact absurd rfl hab
    · exact traceExtension_sum_eq_zero_of_lt f x hx.symm hgt

/-- Definitional characterization of `FilippovAlgebra.traceExtensionBracket`. -/
theorem traceExtensionBracket_def (R : Type*) (n : ℕ) {L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] [FilippovAlgebra R n L] (f : L →ₗ[R] R) (x : Fin (n + 1) → L) :
    traceExtensionBracket R n f x =
      ∑ i : Fin (n + 1), (-1 : R) ^ i.val • (f (x i) • bracket R (i.removeNth x)) := by
  change (∑ i : Fin (n + 1), (-1 : R) ^ i.val • traceSummandMultilinear R n f i) x = _
  simp [traceSummandMultilinear]

@[simp, grind =]
theorem traceExtensionBracket_apply (R : Type*) {n : ℕ} {L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] [FilippovAlgebra R n L] (f : L →ₗ[R] R) (x : Fin (n + 1) → L) :
    traceExtensionBracket R n f x =
      ∑ i : Fin (n + 1), (-1 : R) ^ i.val • (f (x i) • bracket R (i.removeNth x)) :=
  traceExtensionBracket_def R n f x

/-- Evaluating `traceExtensionBracket R n f` on `Fin.snoc x v` splits off the last slot via
`snocRemoveNth`. -/
theorem traceExtensionBracket_snoc (R : Type*) {n : ℕ} {L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] [FilippovAlgebra R n L] (f : L →ₗ[R] R) (x : Fin n → L) (v : L) :
    traceExtensionBracket R n f (Fin.snoc x v) =
      (∑ i : Fin n, (-1 : R) ^ i.val • (f (x i) • bracket R (snocRemoveNth i x v))) +
        (-1 : R) ^ n • (f v • bracket R x) := by
  have hlast : (Fin.last n).removeNth (Fin.snoc (α := fun _ ↦ L) x v) = x := by
    ext i; simp [Fin.removeNth, Fin.succAbove_last]
  rw [traceExtensionBracket_apply, Fin.sum_univ_castSucc, Fin.val_last, Fin.snoc_last, hlast]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrem : i.castSucc.removeNth (Fin.snoc (α := fun _ ↦ L) x v) = snocRemoveNth i x v := by
    rcases n with _ | m
    · exact i.elim0
    · rw [snocRemoveNth_succ]
      ext j
      refine Fin.lastCases ?_ (fun q ↦ ?_) j
      · have hi : ¬ m < i.val := not_lt_of_ge (Nat.lt_succ_iff.mp i.isLt)
        simp [Fin.removeNth, Fin.succAbove, Fin.lt_def, hi]
      · have hcs : i.castSucc.succAbove q.castSucc = (i.succAbove q).castSucc := by
          ext; dsimp only [Fin.succAbove]; split_ifs <;>
            simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
        rw [Fin.removeNth, hcs, Fin.snoc_castSucc, Fin.snoc_castSucc]
        rfl
  rw [Fin.val_castSucc, Fin.snoc_castSucc, hrem]

/-- A bracket trace `f` annihilates all `(n + 1)`-ary trace-extended brackets. -/
theorem apply_traceExtensionBracket_eq_zero {R : Type*} {n : ℕ} {L : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] [FilippovAlgebra R n L] {f : L →ₗ[R] R}
    (hf : IsBracketTrace R n f) (x : Fin (n + 1) → L) :
    f (traceExtensionBracket R n f x) = 0 := by
  rw [traceExtensionBracket_apply, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [hf (i.removeNth x)]

end TraceBracket

/-! ### 3. The `(n + 1)`-Ary Filippov Identity and `TraceExtendedFilippov` -/

section FilippovIdentity

private theorem pairwise_extra_sum_eq_zero {R : Type*} {n : ℕ} {L : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] [FilippovAlgebra R n L] (f : L →ₗ[R] R)
    (y : Fin (n + 1) → L) (B : L) :
    ∑ j : Fin (n + 1), ∑ s : Fin n,
      (-1 : R) ^ j.val • f (y j) • (-1 : R) ^ n • f (j.removeNth y s) •
        bracket R (Function.update (j.removeNth y) s B) = 0 := by
  rcases n with _ | m
  · simp
  let S : Finset (Fin (m + 2) × Fin (m + 2)) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let idxOf : ∀ (p : Fin (m + 2) × Fin (m + 2)), p.1 ≠ p.2 → Fin (m + 1) := fun p hne ↦
    if hlt : p.1 < p.2 then p.2.pred (Fin.ne_zero_of_lt hlt)
    else p.2.castPred (Fin.ne_last_of_lt (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm))
  have hsuccAbove_idxOf (p : Fin (m + 2) × Fin (m + 2)) (hne : p.1 ≠ p.2) :
      p.1.succAbove (idxOf p hne) = p.2 := by
    dsimp only [idxOf]
    split_ifs with hlt
    · exact succAbove_pred_of_lt hlt
    · exact succAbove_castPred_of_lt (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  let term : Fin (m + 2) × Fin (m + 2) → L := fun p ↦
    if hne : p.1 ≠ p.2 then
      (-1 : R) ^ p.1.val • f (y p.1) • (-1 : R) ^ (m + 1) • f (y p.2) •
        bracket R (Function.update (p.1.removeNth y) (idxOf p hne) B)
    else 0
  have hbij : (∑ j : Fin (m + 2), ∑ s : Fin (m + 1),
      (-1 : R) ^ j.val • f (y j) • (-1 : R) ^ (m + 1) • f (j.removeNth y s) •
        bracket R (Function.update (j.removeNth y) s B)) = ∑ p ∈ S, term p := by
    have hprod : (∑ p ∈ S, term p) = ∑ p : Fin (m + 2) × Fin (m + 2), term p :=
      Finset.sum_subset (Finset.subset_univ S) fun p _ hp ↦ by
        have hp_eq : ¬ p.1 ≠ p.2 := fun hne ↦ hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne⟩)
        simp [term, hp_eq]
    rw [hprod, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_succAbove (fun k ↦ term (j, k)) j]
    have hdiag : term (j, j) = 0 := by simp [term]
    rw [hdiag, zero_add]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hne : j ≠ j.succAbove s := (Fin.succAbove_ne j s).symm
    have hterm_js : term (j, j.succAbove s) =
        (-1 : R) ^ j.val • f (y j) • (-1 : R) ^ (m + 1) • f (y (j.succAbove s)) •
          bracket R (Function.update (j.removeNth y) (idxOf (j, j.succAbove s) hne) B) := by
      simp [term, hne]
    rw [hterm_js]
    have hidx : idxOf (j, j.succAbove s) hne = s :=
      Fin.succAbove_right_injective (hsuccAbove_idxOf (j, j.succAbove s) hne)
    rw [hidx]
    rfl
  rw [hbij]
  refine Finset.sum_involution (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
  · intro ⟨j, k⟩ hp
    have hne : j ≠ k := (Finset.mem_filter.mp hp).2
    have hpair : ∀ {a b : Fin (m + 2)} (hab : a < b),
        term (a, b) + term (b, a) = 0 := by
      intro a b hab
      have hne_ab : a ≠ b := hab.ne
      have hne_ba : b ≠ a := hab.ne.symm
      have htab : term (a, b) = (-1 : R) ^ a.val • f (y a) • (-1 : R) ^ (m + 1) • f (y b) •
          bracket R (Function.update (a.removeNth y) (b.pred (Fin.ne_zero_of_lt hab)) B) := by
        simp [term, idxOf, hne_ab, hab]
      have htba : term (b, a) = (-1 : R) ^ b.val • f (y b) • (-1 : R) ^ (m + 1) • f (y a) •
          bracket R (Function.update (b.removeNth y) (a.castPred (Fin.ne_last_of_lt hab)) B) := by
        simp [term, idxOf, hne_ba, not_lt_of_gt hab]
      rw [htab, htba]
      have hcancel := removeNth_insert_cancel (R := R) y B hab
      dsimp only at hcancel
      have hfactor (c₁ c₂ c₃ : R) (v : L) :
          c₁ • c₂ • c₃ • f (y b) • v = (c₂ * c₃ * f (y b)) • (c₁ • v) := by
        simp only [smul_smul]; ring_nf
      have hfactor' (c₁ c₂ c₃ : R) (v : L) :
          c₁ • f (y b) • c₃ • c₂ • v = (c₂ * c₃ * f (y b)) • (c₁ • v) := by
        simp only [smul_smul]; ring_nf
      rw [hfactor ((-1 : R) ^ a.val) (f (y a)) ((-1 : R) ^ (m + 1)),
        hfactor' ((-1 : R) ^ b.val) (f (y a)) ((-1 : R) ^ (m + 1)),
        ← smul_add, hcancel, smul_zero]
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact hpair hlt
    · exact absurd rfl hne
    · rw [add_comm]; exact hpair hgt
  · intro ⟨j, k⟩ hp _ hswap
    exact (Finset.mem_filter.mp hp).2 (Prod.ext_iff.mp hswap).1.symm
  · intro ⟨j, k⟩ hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.symm⟩
  · intro ⟨j, k⟩ _; rfl

/-- If `f : L →ₗ[R] R` is a bracket trace on an `n`-ary Filippov algebra `L`, then
`traceExtensionBracket R n f` satisfies the `(n + 1)`-ary Filippov identity. -/
theorem traceExtensionBracket_filippov {R : Type*} {n : ℕ} {L : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] [FilippovAlgebra R n L] {f : L →ₗ[R] R}
    (hf : IsBracketTrace R n f) (x y : Fin (n + 1) → L) (k : Fin (n + 1)) :
    traceExtensionBracket R n f (Function.update x k (traceExtensionBracket R n f y)) =
      ∑ r : Fin (n + 1), traceExtensionBracket R n f
        (Function.update y r (traceExtensionBracket R n f (Function.update x k (y r)))) := by
  set ω := traceExtensionBracket R n f
  suffices hsnoc : ∀ x' : Fin n → L, ω (Fin.snoc x' (ω y)) =
      ∑ r : Fin (n + 1), ω (Function.update y r (ω (Fin.snoc x' (y r)))) by
    rw [← ω.smul_map_snoc_removeNth k x (ω y), hsnoc (k.removeNth x), Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← ω.map_update_smul, ω.smul_map_snoc_removeNth]
  intro x'
  have hfw : f (ω y) = 0 := apply_traceExtensionBracket_eq_zero hf y
  have hLHS : ω (Fin.snoc x' (ω y)) =
      ∑ i : Fin n, ∑ j : Fin (n + 1), (-1 : R) ^ i.val • f (x' i) • (-1 : R) ^ j.val • f (y j) •
        ∑ s : Fin n, bracket R
          (Function.update (j.removeNth y) s
            (bracket R (snocRemoveNth i x' (j.removeNth y s)))) := by
    rw [traceExtensionBracket_snoc, hfw, zero_smul, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlin (w : L) : bracket R (snocRemoveNth i x' w) =
        (-1 : R) ^ (n - 1 - i.val) • bracket R (Function.update x' i w) :=
      bracket_snocRemoveNth R i x' w
    rw [hlin (ω y), traceExtensionBracket_apply R f y, (bracket R).map_update_sum,
      Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(bracket R).map_update_smul, (bracket R).map_update_smul,
      smul_comm ((-1 : R) ^ (n - 1 - i.val)), smul_comm ((-1 : R) ^ (n - 1 - i.val)),
      ← hlin, bracket_snocRemoveNth_bracket]
  have hRHS : (∑ r : Fin (n + 1), ω (Function.update y r (ω (Fin.snoc x' (y r))))) =
      ∑ i : Fin n, ∑ j : Fin (n + 1), (-1 : R) ^ i.val • f (x' i) • (-1 : R) ^ j.val • f (y j) •
        ∑ s : Fin n, bracket R
          (Function.update (j.removeNth y) s
            (bracket R (snocRemoveNth i x' (j.removeNth y s)))) := by
    have houter (r : Fin (n + 1)) : ω (Function.update y r (ω (Fin.snoc x' (y r)))) =
        ∑ j : Fin (n + 1), if j = r then 0 else
          (-1 : R) ^ j.val • (f (y j) •
            bracket R (j.removeNth (Function.update y r (ω (Fin.snoc x' (y r)))))) := by
      rw [traceExtensionBracket_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases eq_or_ne j r with rfl | hjr
      · have hfz : f (ω (Fin.snoc x' (y j))) = 0 :=
          apply_traceExtensionBracket_eq_zero hf (Fin.snoc x' (y j))
        simp [hfz]
      · simp [hjr]
    simp_rw [houter]
    rw [Finset.sum_comm]
    have hby_j (j : Fin (n + 1)) :
        (∑ r : Fin (n + 1), if j = r then (0 : L) else
          (-1 : R) ^ j.val • (f (y j) •
            bracket R (j.removeNth (Function.update y r (ω (Fin.snoc x' (y r))))))) =
        ∑ s : Fin n, (-1 : R) ^ j.val • (f (y j) •
          bracket R (Function.update (j.removeNth y) s (ω (Fin.snoc x' (j.removeNth y s))))) := by
      rw [Fin.sum_univ_succAbove _ j, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, zero_add]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hne : j ≠ j.succAbove s := (Fin.succAbove_ne j s).symm
      rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hne, removeNth_update_succAbove]
      rfl
    simp_rw [hby_j]
    have hexpand (j : Fin (n + 1)) (s : Fin n) :
        (-1 : R) ^ j.val • (f (y j) •
          bracket R (Function.update (j.removeNth y) s (ω (Fin.snoc x' (j.removeNth y s))))) =
        (∑ i : Fin n, (-1 : R) ^ i.val • f (x' i) • (-1 : R) ^ j.val • f (y j) •
          bracket R (Function.update (j.removeNth y) s
            (bracket R (snocRemoveNth i x' (j.removeNth y s))))) +
        (-1 : R) ^ j.val • f (y j) • (-1 : R) ^ n • f (j.removeNth y s) •
          bracket R (Function.update (j.removeNth y) s (bracket R x')) := by
      rw [traceExtensionBracket_snoc, (bracket R).map_update_add, smul_add, smul_add]
      congr 1
      · rw [(bracket R).map_update_sum, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [(bracket R).map_update_smul, (bracket R).map_update_smul]
        simp only [smul_smul]; ring_nf
      · rw [(bracket R).map_update_smul, (bracket R).map_update_smul]
    simp_rw [hexpand, Finset.sum_add_distrib]
    rw [pairwise_extra_sum_eq_zero f y (bracket R x'), add_zero]
    have hswap_inner (j : Fin (n + 1)) :
        (∑ s : Fin n, ∑ i : Fin n, (-1 : R) ^ i.val • f (x' i) • (-1 : R) ^ j.val • f (y j) •
          bracket R (Function.update (j.removeNth y) s
            (bracket R (snocRemoveNth i x' (j.removeNth y s))))) =
        ∑ i : Fin n, (-1 : R) ^ i.val • f (x' i) • (-1 : R) ^ j.val • f (y j) •
          ∑ s : Fin n, bracket R (Function.update (j.removeNth y) s
            (bracket R (snocRemoveNth i x' (j.removeNth y s)))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finset.smul_sum]
    simp_rw [hswap_inner]
    exact Finset.sum_comm
  rw [hLHS, hRHS]

/-- Explicit `(n + 1)`-ary `FilippovAlgebra` structure on `L` induced by a bracket trace `f`. -/
@[instance_reducible]
def traceExtendedFilippovAlgebra {R : Type*} {n : ℕ} {L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] [FilippovAlgebra R n L] {f : L →ₗ[R] R} (hf : IsBracketTrace R n f) :
    FilippovAlgebra R (n + 1) L where
  bracket := traceExtensionBracket R n f
  filippov_top := traceExtensionBracket_filippov hf

/-- Bracket evaluation on `traceExtendedFilippovAlgebra hf`. -/
theorem traceExtendedFilippovAlgebra_bracket_apply {R : Type*} {n : ℕ} {L : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] [FilippovAlgebra R n L] {f : L →ₗ[R] R}
    (hf : IsBracketTrace R n f) (x : Fin (n + 1) → L) :
    @bracket R (n + 1) L _ _ _ (traceExtendedFilippovAlgebra hf) x =
      traceExtensionBracket R n f x := by rfl

/-- Any bracket trace `f` remains a bracket trace on `traceExtendedFilippovAlgebra hf`, allowing
iterated trace extensions. -/
theorem IsBracketTrace.traceExtension {R : Type*} {n : ℕ} {L : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] [FilippovAlgebra R n L] {f : L →ₗ[R] R}
    (hf : IsBracketTrace R n f) :
    @IsBracketTrace R (n + 1) L _ _ _ (traceExtendedFilippovAlgebra hf) f :=
  apply_traceExtensionBracket_eq_zero hf

/-- Wrapper equipping an `n`-ary Filippov algebra `L` with the `(n + 1)`-ary trace-extension
bracket induced by `f : L →ₗ[R] R`. -/
structure TraceExtendedFilippov (R : Type*) (n : ℕ) (L : Type*)
    [CommRing R] [AddCommGroup L] [Module R L] (f : L →ₗ[R] R) where
  /-- Wrap an element of `L` in `TraceExtendedFilippov R n L f`. -/
  ofModule ::
  /-- Underlying element of `L`. -/
  val : L

namespace TraceExtendedFilippov
section Structure
variable {R : Type*} {n : ℕ} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  {f : L →ₗ[R] R}

@[ext]
theorem ext {a b : TraceExtendedFilippov R n L f} (h : a.val = b.val) : a = b := by
  cases a; cases b; exact congrArg _ h

/-- Additive commutative group structure on `TraceExtendedFilippov R n L f`. -/
instance : AddCommGroup (TraceExtendedFilippov R n L f) :=
  { add := fun a b ↦ ⟨a.val + b.val⟩, zero := ⟨0⟩, neg := fun a ↦ ⟨-a.val⟩,
    sub := fun a b ↦ ⟨a.val - b.val⟩, nsmul := fun k a ↦ ⟨k • a.val⟩,
    zsmul := fun k a ↦ ⟨k • a.val⟩, add_assoc := fun _ _ _ ↦ ext (add_assoc _ _ _),
    zero_add := fun _ ↦ ext (zero_add _), add_zero := fun _ ↦ ext (add_zero _),
    nsmul_zero := fun _ ↦ ext (zero_smul ℕ _), nsmul_succ := fun _ _ ↦ ext (succ_nsmul _ _),
    zsmul_zero' := fun _ ↦ ext (zero_smul ℤ _),
    zsmul_succ' := fun _ _ ↦ ext (SubNegMonoid.zsmul_succ' _ _),
    zsmul_neg' := fun _ _ ↦ ext (SubNegMonoid.zsmul_neg' _ _),
    neg_add_cancel := fun _ ↦ ext (neg_add_cancel _),
    sub_eq_add_neg := fun _ _ ↦ ext (sub_eq_add_neg _ _), add_comm := fun _ _ ↦ ext (add_comm _ _) }

/-- `R`-module structure on `TraceExtendedFilippov R n L f`. -/
instance : Module R (TraceExtendedFilippov R n L f) :=
  { smul := fun c a ↦ ⟨c • a.val⟩, one_smul := fun _ ↦ ext (one_smul R _),
    mul_smul := fun _ _ _ ↦ ext (mul_smul _ _ _), smul_zero := fun _ ↦ ext (smul_zero _),
    smul_add := fun _ _ _ ↦ ext (smul_add _ _ _), add_smul := fun _ _ _ ↦ ext (add_smul _ _ _),
    zero_smul := fun _ ↦ ext (zero_smul R _) }

@[simp] theorem val_zero : (0 : TraceExtendedFilippov R n L f).val = 0 := by rfl

@[simp] theorem val_add (a b : TraceExtendedFilippov R n L f) : (a + b).val = a.val + b.val := by
  rfl

@[simp] theorem val_neg (a : TraceExtendedFilippov R n L f) : (-a).val = -a.val := by rfl

@[simp] theorem val_sub (a b : TraceExtendedFilippov R n L f) : (a - b).val = a.val - b.val := by
  rfl

@[simp] theorem val_smul (c : R) (a : TraceExtendedFilippov R n L f) : (c • a).val = c • a.val :=
  by rfl

variable (R n L f) in
/-- Canonical `R`-linear equivalence identifying `L` with `TraceExtendedFilippov R n L f`. -/
def linearEquiv : L ≃ₗ[R] TraceExtendedFilippov R n L f :=
  { toFun := ofModule, invFun := val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem linearEquiv_apply (x : L) : linearEquiv R n L f x = ⟨x⟩ := by rfl

@[simp]
theorem linearEquiv_symm_apply (x : TraceExtendedFilippov R n L f) :
    (linearEquiv R n L f).symm x = x.val := by rfl

variable (R n f) in
/-- `(n + 1)`-ary `FilippovAlgebra` instance on `TraceExtendedFilippov R n L f` when
`[Fact (IsBracketTrace R n f)]`. -/
instance instFilippovAlgebra [FilippovAlgebra R n L] [hf : Fact (IsBracketTrace R n f)] :
    FilippovAlgebra R (n + 1) (TraceExtendedFilippov R n L f) :=
  @ofLinearEquiv R (n + 1) L (TraceExtendedFilippov R n L f) _ _ _
    (traceExtendedFilippovAlgebra hf.out) _ _ (linearEquiv R n L f)

variable (R n f) in
@[simp, grind =]
theorem val_bracket [FilippovAlgebra R n L] [Fact (IsBracketTrace R n f)]
    (x : Fin (n + 1) → TraceExtendedFilippov R n L f) :
    (bracket R x).val = traceExtensionBracket R n f (val ∘ x) := by rfl

variable (R n f) in
@[simp, grind =]
theorem bracket_ofModule [FilippovAlgebra R n L] [Fact (IsBracketTrace R n f)]
    (x : Fin (n + 1) → L) :
    bracket R (ofModule (R := R) (n := n) (f := f) ∘ x) =
      ⟨traceExtensionBracket R n f x⟩ := by rfl

end Structure
end TraceExtendedFilippov

end FilippovIdentity

/-! ### 4. Non-Abelian Trace Extension Witness at Arbitrary Arity -/

section Witness
variable (R : Type*) (n : ℕ) [CommRing R]

/-- Second-coordinate projection on `DetFilippov R n × AbelianFilippov n R`, serving as a bracket
trace whose trace extension is non-abelian at arity `n + 1`. -/
def detAbelianProjTrace : (DetFilippov R n × AbelianFilippov n R) →ₗ[R] R :=
  (AbelianFilippov.linearEquiv R n R).symm.toLinearMap.comp
    (LinearMap.snd R (DetFilippov R n) (AbelianFilippov n R))

/-- Definitional unfolding of `FilippovAlgebra.detAbelianProjTrace`. -/
theorem detAbelianProjTrace_def :
    detAbelianProjTrace R n =
      (AbelianFilippov.linearEquiv R n R).symm.toLinearMap.comp
        (LinearMap.snd R (DetFilippov R n) (AbelianFilippov n R)) := by rfl

@[simp, grind =]
theorem detAbelianProjTrace_apply (p : DetFilippov R n × AbelianFilippov n R) :
    detAbelianProjTrace R n p = p.2.val := by rfl

/-- `detAbelianProjTrace R n` annihilates all `n`-ary brackets on
`DetFilippov R n × AbelianFilippov n R`. -/
theorem isBracketTrace_detAbelianProjTrace :
    IsBracketTrace R n (detAbelianProjTrace R n) := by
  intro x
  simp only [detAbelianProjTrace_apply, snd_bracket]
  rfl

/-- Over any nontrivial commutative ring `R`, the `(n + 1)`-ary trace extension of
`DetFilippov R n × AbelianFilippov n R` by `detAbelianProjTrace R n` is non-abelian. -/
theorem exists_traceExtended_bracket_ne_zero [Nontrivial R] :
    let _ : Fact (IsBracketTrace R n (detAbelianProjTrace R n)) :=
      ⟨isBracketTrace_detAbelianProjTrace R n⟩
    ∃ y : Fin (n + 1) →
      TraceExtendedFilippov R n (DetFilippov R n × AbelianFilippov n R)
        (detAbelianProjTrace R n), bracket R y ≠ 0 := by
  let _ : Fact (IsBracketTrace R n (detAbelianProjTrace R n)) :=
    ⟨isBracketTrace_detAbelianProjTrace R n⟩
  obtain ⟨u, hu⟩ := DetFilippov.exists_bracket_ne_zero R n
  let y₀ : Fin (n + 1) → DetFilippov R n × AbelianFilippov n R :=
    Fin.cons (0, ⟨1⟩) (fun i ↦ (u i, 0))
  refine ⟨fun j ↦ ⟨y₀ j⟩, fun h ↦ hu ?_⟩
  have hfst := congrArg (fun z ↦ z.val.1) h
  simp only [TraceExtendedFilippov.val_bracket, TraceExtendedFilippov.val_zero, Prod.fst_zero,
    Function.comp_def, traceExtensionBracket_apply, Fin.sum_univ_succ, y₀, Fin.cons_zero,
    Fin.cons_succ, detAbelianProjTrace_apply, Fin.val_zero, pow_zero, one_smul,
    Fin.removeNth_zero] at hfst
  have htail : (∑ i : Fin n, (-1 : R) ^ i.succ.val • ((0 : AbelianFilippov n R).val •
      bracket R (i.succ.removeNth y₀))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hz : (0 : AbelianFilippov n R).val = 0 := rfl
      simp [hz]
  rw [htail, add_zero] at hfst
  simpa [Fin.tail, Function.comp_def] using hfst

end Witness

end Algebra.FilippovAlgebra
