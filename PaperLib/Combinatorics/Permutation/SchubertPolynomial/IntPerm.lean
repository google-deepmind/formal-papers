module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Perm.Support

/-!
# Finitely Supported Permutations of the Integers, Bruhat Order, and Coxeter Length

This module develops the group-theoretic and Coxeter foundations of the group
$\mathcal{S}_{\mathbb{Z}}$ of finitely supported permutations of $\mathbb{Z}$:
its positive, negative, and interval subgroups, exhausting unions, one-line notation, the Bruhat
rank function $k_w(p, q) = \#\{a \le p \mid w(a) > q\}$, the Bruhat partial order and simple
reflections, and Coxeter inversion length with descent and length-additivity laws.

## Main definitions

- `PaperLib.Equiv.Perm.finSupp`: subgroup of finitely supported permutations of an arbitrary
  type `α`.
- `PaperLib.Combinatorics.IntPerm.symmZ`, `symmPos`, `symmNeg`, `symmNeZero`, `symmIcc`,
  `symmNat`, `oneLineNotation`: $\mathcal{S}_{\mathbb{Z}}$, its standard subgroups, and
  one-line notation.
- `PaperLib.Combinatorics.IntPerm.bruhatRankSet`, `bruhatRank`, `BruhatLE`,
  `instPartialOrderSymmZ`, `instOrderBotSymmZ`, `simpleReflection`: Bruhat rank function,
  Bruhat partial order with bottom element `1`, and simple reflections.
- `PaperLib.Combinatorics.IntPerm.inversionSet`, `inversionFinset`, `length`,
  `IsLengthAdditiveMul`: inversion set, Coxeter length, and length-additive factorizations.

## Main results

- `PaperLib.Combinatorics.IntPerm.symmNeZeroMulEquiv`, `symmIccMulEquivPermIcc`,
  `iSup_symmNat_eq_symmPos`, `iSup_symmIcc_neg_zero_eq_symmNeg`,
  `iSup_symmIcc_neg_pos_eq_symmZ`, `eq_iff_oneLineNotation_eq`: direct-product splitting,
  interval isomorphisms, exhausting unions, and one-line uniqueness.
- `PaperLib.Combinatorics.IntPerm.bruhatRank_step_left`, `bruhatRank_step_right`,
  `bruhatRank_add_eq_bruhatRank_symm_add`, `eq_of_bruhatRank_eq`, `bruhatRank_one_le`,
  `bruhatRank_simpleReflection`, `simpleReflection_le_iff`: Bruhat rank recurrences, transpose
  identity, and simple-reflection comparison.
- `PaperLib.Combinatorics.IntPerm.length_eq_zero_iff`, `length_inv`, `length_simpleReflection`,
  `length_mul_simpleReflection_of_lt`, `length_mul_simpleReflection_of_gt`,
  `exists_descent_of_ne_one`, `exists_mem_symmPos_shift`: Coxeter length laws and descent
  existence.

## References

- W. Fulton, *Flags, Schubert polynomials, degeneracy loci, and determinantal formulas*,
  Duke Math. J. 65 (1992), 381–420. DOI: 10.1215/s0012-7094-92-06516-1.
- S. Billey and M. Haiman, *Schubert Polynomials for the Classical Groups*,
  J. Amer. Math. Soc. 8 (1995), 443–482. DOI: 10.1090/s0894-0347-1995-1290232-1.
- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995. DOI: 10.1093/oso/9780198534891.001.0001.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999.
  DOI: 10.1017/cbo9780511609589.
-/

public section

namespace PaperLib.Equiv.Perm

/-- The subgroup of permutations of a type `α` that move only finitely many elements. -/
@[expose] def finSupp (α : Type*) : Subgroup (Equiv.Perm α) where
  carrier := {w : Equiv.Perm α | {x : α | w x ≠ x}.Finite}
  mul_mem' {p q} hp hq := (hp.union hq).subset (Equiv.Perm.set_support_mul_subset p q)
  one_mem' := by simp
  inv_mem' {p} hp := by
    change {x : α | p.symm x ≠ x}.Finite
    rwa [Equiv.Perm.set_support_symm_eq]

@[simp, grind =]
lemma mem_finSupp_iff {α : Type*} {w : Equiv.Perm α} :
    w ∈ finSupp α ↔ {x : α | w x ≠ x}.Finite := Iff.rfl

/-- Every transposition `Equiv.swap a b` belongs to `PaperLib.Equiv.Perm.finSupp α`. -/
lemma swap_mem_finSupp {α : Type*} [DecidableEq α] (a b : α) : Equiv.swap a b ∈ finSupp α := by
  refine ((Set.finite_singleton a).union (Set.finite_singleton b)).subset fun x hx ↦ ?_
  by_contra hnot
  simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hnot
  exact hx (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)

end PaperLib.Equiv.Perm

namespace PaperLib.Combinatorics.IntPerm

section SubgroupsAndIntervals

/-- The group $\mathcal{S}_{\mathbb{Z}}$ of finitely supported permutations of $\mathbb{Z}$. -/
@[expose] def symmZ : Subgroup (Equiv.Perm ℤ) := PaperLib.Equiv.Perm.finSupp ℤ

lemma symmZ_def : symmZ = PaperLib.Equiv.Perm.finSupp ℤ := rfl

@[simp, grind =]
lemma mem_symmZ_iff {w : Equiv.Perm ℤ} : w ∈ symmZ ↔ {i : ℤ | w i ≠ i}.Finite := Iff.rfl

/-- Every transposition `Equiv.swap a b` of integers belongs to $\mathcal{S}_{\mathbb{Z}}$. -/
lemma swap_mem_symmZ (a b : ℤ) : Equiv.swap a b ∈ symmZ :=
  PaperLib.Equiv.Perm.swap_mem_finSupp a b

lemma inv_apply_eq_self_of_apply_eq_self (w : Equiv.Perm ℤ) {i : ℤ} (hi : w i = i) :
    w⁻¹ i = i := (Equiv.Perm.inv_eq_iff_eq).mpr hi.symm

/-- Every finitely supported permutation of $\mathbb{Z}$ fixes all integers outside $[-n, n]$ for
some positive natural number $n$. -/
lemma exists_pos_forall_apply_eq_self_of_mem_symmZ {w : Equiv.Perm ℤ} (hw : w ∈ symmZ) :
    ∃ n : ℕ, 0 < n ∧ ∀ i : ℤ, i ∉ Set.Icc (-(n : ℤ)) (n : ℤ) → w i = i := by
  classical
  let s := hw.toFinset
  refine ⟨s.sup Int.natAbs + 1, Nat.succ_pos _, fun i hi ↦ ?_⟩
  by_contra hne
  have habs : i.natAbs ≤ s.sup Int.natAbs := Finset.le_sup (hw.mem_toFinset.mpr hne)
  exact hi (Set.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- A permutation of $\mathbb{Z}$ belongs to $\mathcal{S}_{\mathbb{Z}}$ if and only if it fixes
all integers outside some finite interval $[m, n]$. -/
lemma mem_symmZ_iff_exists_Icc {w : Equiv.Perm ℤ} :
    w ∈ symmZ ↔ ∃ m n : ℤ, ∀ i : ℤ, i ∉ Set.Icc m n → w i = i := by
  refine ⟨fun hw ↦ ?_, fun ⟨m, n, hmn⟩ ↦ (Set.finite_Icc m n).subset fun i hi ↦
    by_contra fun hnot ↦ hi (hmn i hnot)⟩
  obtain ⟨k, _, hk⟩ := exists_pos_forall_apply_eq_self_of_mem_symmZ hw
  exact ⟨-k, k, hk⟩

lemma apply_mem_of_forall_notMem_apply_eq_self {w : Equiv.Perm ℤ} {s : Set ℤ}
    (hs : ∀ i ∉ s, w i = i) {i : ℤ} (hi : i ∈ s) : w i ∈ s := by
  by_contra hwi
  exact hwi ((w.injective (hs (w i) hwi)).symm ▸ hi)

/-- The subgroup $\mathcal{S}_+$ of finitely supported permutations fixing $\mathbb{Z}_{\le 0}$. -/
@[expose] def symmPos : Subgroup (Equiv.Perm ℤ) where
  carrier := {w : Equiv.Perm ℤ | w ∈ symmZ ∧ ∀ i ≤ 0, w i = i}
  mul_mem' {u v} hu hv :=
    ⟨symmZ.mul_mem hu.1 hv.1, fun i hi ↦ by simp [Equiv.Perm.mul_apply, hv.2 i hi, hu.2 i hi]⟩
  one_mem' := ⟨symmZ.one_mem, fun _ _ ↦ rfl⟩
  inv_mem' {u} hu :=
    ⟨symmZ.inv_mem hu.1, fun i hi ↦ inv_apply_eq_self_of_apply_eq_self u (hu.2 i hi)⟩

@[grind =]
lemma mem_symmPos_iff {w : Equiv.Perm ℤ} :
    w ∈ symmPos ↔ w ∈ symmZ ∧ ∀ i ≤ 0, w i = i := Iff.rfl

lemma symmPos_le_symmZ : symmPos ≤ symmZ := fun _ hw ↦ hw.1

lemma apply_pos_of_mem_symmPos {w : Equiv.Perm ℤ} (hw : w ∈ symmPos) {i : ℤ} (hi : 0 < i) :
    0 < w i :=
  apply_mem_of_forall_notMem_apply_eq_self (s := {k : ℤ | 0 < k})
    (fun k hk ↦ hw.2 k (not_lt.mp hk)) hi

/-- The subgroup $\mathcal{S}_-$ of finitely supported permutations fixing $\mathbb{Z}_{> 0}$. -/
@[expose] def symmNeg : Subgroup (Equiv.Perm ℤ) where
  carrier := {w : Equiv.Perm ℤ | w ∈ symmZ ∧ ∀ i : ℤ, 0 < i → w i = i}
  mul_mem' {u v} hu hv :=
    ⟨symmZ.mul_mem hu.1 hv.1, fun i hi ↦ by simp [Equiv.Perm.mul_apply, hv.2 i hi, hu.2 i hi]⟩
  one_mem' := ⟨symmZ.one_mem, fun _ _ ↦ rfl⟩
  inv_mem' {u} hu :=
    ⟨symmZ.inv_mem hu.1, fun i hi ↦ inv_apply_eq_self_of_apply_eq_self u (hu.2 i hi)⟩

@[grind =]
lemma mem_symmNeg_iff {w : Equiv.Perm ℤ} :
    w ∈ symmNeg ↔ w ∈ symmZ ∧ ∀ i : ℤ, 0 < i → w i = i := Iff.rfl

lemma symmNeg_le_symmZ : symmNeg ≤ symmZ := fun _ hw ↦ hw.1

lemma apply_nonpos_of_mem_symmNeg {w : Equiv.Perm ℤ} (hw : w ∈ symmNeg) {i : ℤ} (hi : i ≤ 0) :
    w i ≤ 0 :=
  apply_mem_of_forall_notMem_apply_eq_self (s := {k : ℤ | k ≤ 0})
    (fun k hk ↦ hw.2 k (not_le.mp hk)) hi

/-- The subgroup $\mathcal{S}_{\neq 0}$ of finitely supported permutations preserving both
$\mathbb{Z}_{> 0}$ and $\mathbb{Z}_{\le 0}$. -/
@[expose] def symmNeZero : Subgroup (Equiv.Perm ℤ) where
  carrier := {w : Equiv.Perm ℤ | w ∈ symmZ ∧ ∀ i : ℤ, 0 < i ↔ 0 < w i}
  mul_mem' {u v} hu hv := ⟨symmZ.mul_mem hu.1 hv.1, fun i ↦ (hv.2 i).trans (hu.2 (v i))⟩
  one_mem' := ⟨symmZ.one_mem, fun _ ↦ Iff.rfl⟩
  inv_mem' {u} hu := ⟨symmZ.inv_mem hu.1, fun i ↦ by simpa using (hu.2 (u⁻¹ i)).symm⟩

@[grind =]
lemma mem_symmNeZero_iff {w : Equiv.Perm ℤ} :
    w ∈ symmNeZero ↔ w ∈ symmZ ∧ ∀ i : ℤ, 0 < i ↔ 0 < w i := Iff.rfl

lemma symmNeZero_le_symmZ : symmNeZero ≤ symmZ := fun _ hw ↦ hw.1

lemma nonpos_iff_apply_nonpos_of_mem_symmNeZero {w : Equiv.Perm ℤ} (hw : w ∈ symmNeZero) (i : ℤ) :
    i ≤ 0 ↔ w i ≤ 0 := by rw [← not_lt, ← not_lt, hw.2 i]

/-- The positive component $w_+ \in \mathcal{S}_+$ of $w \in \mathcal{S}_{\neq 0}$. -/
def posPart (w : symmNeZero) : symmPos :=
  ⟨Equiv.Perm.ofSubtype (w.val.subtypePerm fun i ↦ (w.property.2 i).symm),
    ⟨w.property.1.subset fun i hi ↦ by
      by_cases hpos : 0 < i
      · simpa [Equiv.Perm.ofSubtype_apply_of_mem _ hpos] using hi
      · exact False.elim (hi (Equiv.Perm.ofSubtype_apply_of_not_mem _ hpos)),
    fun i hi ↦ Equiv.Perm.ofSubtype_apply_of_not_mem _ (not_lt.mpr hi)⟩⟩

@[simp, grind =]
lemma posPart_apply_of_pos (w : symmNeZero) {i : ℤ} (hi : 0 < i) :
    (posPart w : Equiv.Perm ℤ) i = w.val i := by
  simp [posPart, Equiv.Perm.ofSubtype_apply_of_mem _ hi]

@[simp, grind =]
lemma posPart_apply_of_nonpos (w : symmNeZero) {i : ℤ} (hi : i ≤ 0) :
    (posPart w : Equiv.Perm ℤ) i = i := (posPart w).property.2 i hi

/-- The non-positive component $w_- \in \mathcal{S}_-$ of $w \in \mathcal{S}_{\neq 0}$. -/
def negPart (w : symmNeZero) : symmNeg :=
  ⟨Equiv.Perm.ofSubtype (w.val.subtypePerm fun i ↦
      (nonpos_iff_apply_nonpos_of_mem_symmNeZero w.property i).symm),
    ⟨w.property.1.subset fun i hi ↦ by
      change _ ≠ i at hi
      by_cases hle : i ≤ 0
      · rwa [Equiv.Perm.ofSubtype_apply_of_mem (p := fun k : ℤ ↦ k ≤ 0) _ hle] at hi
      · exact False.elim (hi (Equiv.Perm.ofSubtype_apply_of_not_mem _ hle)),
    fun i hi ↦ Equiv.Perm.ofSubtype_apply_of_not_mem _ (not_le.mpr hi)⟩⟩

@[simp, grind =]
lemma negPart_apply_of_nonpos (w : symmNeZero) {i : ℤ} (hi : i ≤ 0) :
    (negPart w : Equiv.Perm ℤ) i = w.val i :=
  Equiv.Perm.ofSubtype_apply_of_mem (p := fun k : ℤ ↦ k ≤ 0) _ hi

@[simp, grind =]
lemma negPart_apply_of_pos (w : symmNeZero) {i : ℤ} (hi : 0 < i) :
    (negPart w : Equiv.Perm ℤ) i = i := (negPart w).property.2 i hi

lemma commute_of_mem_symmPos_of_mem_symmNeg {u v : Equiv.Perm ℤ}
    (hu : u ∈ symmPos) (hv : v ∈ symmNeg) : Commute u v :=
  Equiv.Perm.Disjoint.commute fun i ↦
    (le_or_gt i 0).elim (fun hi ↦ Or.inl (hu.2 i hi)) (fun hi ↦ Or.inr (hv.2 i hi))

lemma mul_mem_symmNeZero_of_mem_symmPos_of_mem_symmNeg {u v : Equiv.Perm ℤ}
    (hu : u ∈ symmPos) (hv : v ∈ symmNeg) : u * v ∈ symmNeZero := by
  refine ⟨symmZ.mul_mem hu.1 hv.1, fun i ↦ ⟨fun hi ↦ ?_, fun hwi ↦ ?_⟩⟩
  · rw [Equiv.Perm.mul_apply, hv.2 i hi]; exact apply_pos_of_mem_symmPos hu hi
  · by_contra hle
    have hvle : v i ≤ 0 := apply_nonpos_of_mem_symmNeg hv (not_lt.mp hle)
    rw [Equiv.Perm.mul_apply, hu.2 (v i) hvle] at hwi; omega

/-- Canonical group isomorphism $\mathcal{S}_{\neq 0} \simeq^* \mathcal{S}_+ \times \mathcal{S}_-$
splitting a permutation into its positive and non-positive components. -/
def symmNeZeroMulEquiv : symmNeZero ≃* symmPos × symmNeg where
  toFun w := (posPart w, negPart w)
  invFun p := ⟨p.1.val * p.2.val,
    mul_mem_symmNeZero_of_mem_symmPos_of_mem_symmNeg p.1.property p.2.property⟩
  left_inv w := by
    ext i; rcases le_or_gt i 0 with hi | hi
    · simp [Equiv.Perm.mul_apply, negPart_apply_of_nonpos w hi,
        posPart_apply_of_nonpos w ((nonpos_iff_apply_nonpos_of_mem_symmNeZero w.property i).mp hi)]
    · simp [Equiv.Perm.mul_apply, negPart_apply_of_pos w hi, posPart_apply_of_pos w hi]
  right_inv p := by
    ext i
    · rcases le_or_gt i 0 with hi | hi
      · simp [posPart_apply_of_nonpos _ hi, p.1.property.2 i hi]
      · simp [posPart_apply_of_pos _ hi, Equiv.Perm.mul_apply, p.2.property.2 i hi]
    · rcases le_or_gt i 0 with hi | hi
      · simp [negPart_apply_of_nonpos _ hi, Equiv.Perm.mul_apply,
          p.1.property.2 (p.2.val i) (apply_nonpos_of_mem_symmNeg p.2.property hi)]
      · simp [negPart_apply_of_pos _ hi, p.2.property.2 i hi]
  map_mul' u v := by
    ext i
    · rcases le_or_gt i 0 with hi | hi
      · simp [posPart_apply_of_nonpos _ hi]
      · simp [posPart_apply_of_pos _ hi, posPart_apply_of_pos _ ((v.property.2 i).mp hi),
          Equiv.Perm.mul_apply]
    · rcases le_or_gt i 0 with hi | hi
      · simp [negPart_apply_of_nonpos _ hi,
          negPart_apply_of_nonpos _
            ((nonpos_iff_apply_nonpos_of_mem_symmNeZero v.property i).mp hi),
          Equiv.Perm.mul_apply]
      · simp [negPart_apply_of_pos _ hi]

@[simp, grind =]
lemma symmNeZeroMulEquiv_apply (w : symmNeZero) :
    symmNeZeroMulEquiv w = (posPart w, negPart w) := by rfl

@[simp, grind =]
lemma symmNeZeroMulEquiv_symm_apply_coe (p : symmPos × symmNeg) :
    ((symmNeZeroMulEquiv.symm p : symmNeZero) : Equiv.Perm ℤ) = p.1.val * p.2.val := by rfl

/-- The interval subgroup $\mathcal{S}_{[m,n]} \le \mathrm{Bij}(\mathbb{Z})$ of permutations
fixing all integers outside $[m, n]$. -/
@[expose] def symmIcc (m n : ℤ) : Subgroup (Equiv.Perm ℤ) where
  carrier := {w : Equiv.Perm ℤ | ∀ i ∉ Set.Icc m n, w i = i}
  mul_mem' {u v} hu hv i hi := by simp [Equiv.Perm.mul_apply, hv i hi, hu i hi]
  one_mem' _ _ := rfl
  inv_mem' {u} hu i hi := inv_apply_eq_self_of_apply_eq_self u (hu i hi)

@[grind =]
lemma mem_symmIcc_iff {m n : ℤ} {w : Equiv.Perm ℤ} :
    w ∈ symmIcc m n ↔ ∀ i ∉ Set.Icc m n, w i = i := Iff.rfl

lemma symmIcc_le_symmZ (m n : ℤ) : symmIcc m n ≤ symmZ :=
  fun _ hw ↦ mem_symmZ_iff_exists_Icc.mpr ⟨m, n, hw⟩

lemma symmIcc_mono {m₁ n₁ m₂ n₂ : ℤ} (hm : m₂ ≤ m₁) (hn : n₁ ≤ n₂) :
    symmIcc m₁ n₁ ≤ symmIcc m₂ n₂ :=
  fun _ hw i hi ↦ hw i fun hmem ↦ hi (Set.Icc_subset_Icc hm hn hmem)

/-- Canonical group isomorphism $\mathcal{S}_{[m,n]} \simeq^* \mathrm{Bij}([m,n])$. -/
def symmIccMulEquivPermIcc (m n : ℤ) : symmIcc m n ≃* Equiv.Perm (Set.Icc m n) where
  toFun w := w.val.subtypePerm fun i ↦
    ⟨fun hwi ↦ by_contra fun hnot ↦ hnot (w.property i hnot ▸ hwi),
     fun hi ↦ apply_mem_of_forall_notMem_apply_eq_self w.property hi⟩
  invFun u := ⟨Equiv.Perm.ofSubtype u, fun i hi ↦ Equiv.Perm.ofSubtype_apply_of_not_mem u hi⟩
  left_inv w := by
    ext i; by_cases hi : i ∈ Set.Icc m n
    · simp [Equiv.Perm.ofSubtype_apply_of_mem _ hi]
    · simp [Equiv.Perm.ofSubtype_apply_of_not_mem _ hi, w.property i hi]
  right_inv _ := by ext ⟨_, _⟩; simp
  map_mul' _ _ := by ext ⟨_, _⟩; rfl

@[simp, grind =]
lemma symmIccMulEquivPermIcc_apply_coe (m n : ℤ) (w : symmIcc m n) (x : Set.Icc m n) :
    (symmIccMulEquivPermIcc m n w x : ℤ) = w.val x := by rfl

@[simp, grind =]
lemma symmIccMulEquivPermIcc_symm_apply_coe (m n : ℤ) (u : Equiv.Perm (Set.Icc m n)) :
    ((symmIccMulEquivPermIcc m n).symm u : Equiv.Perm ℤ) = Equiv.Perm.ofSubtype u := by rfl

/-- The symmetric group $\mathcal{S}_n = \mathcal{S}_{[1,n]}$ embedded in
$\mathcal{S}_{\mathbb{Z}}$. -/
@[expose] def symmNat (n : ℕ) : Subgroup (Equiv.Perm ℤ) := symmIcc 1 (n : ℤ)

lemma symmNat_def (n : ℕ) : symmNat n = symmIcc 1 (n : ℤ) := rfl

@[grind =]
lemma mem_symmNat_iff {n : ℕ} {w : Equiv.Perm ℤ} :
    w ∈ symmNat n ↔ ∀ i ∉ Set.Icc (1 : ℤ) (n : ℤ), w i = i := Iff.rfl

private lemma exists_pos_mem_symmNat_of_mem_symmPos {w : Equiv.Perm ℤ} (hw : w ∈ symmPos) :
    ∃ n : ℕ, 0 < n ∧ w ∈ symmNat n := by
  obtain ⟨n, hn, hfix⟩ := exists_pos_forall_apply_eq_self_of_mem_symmZ hw.1
  exact ⟨n, hn, fun i hi ↦ (le_or_gt i 0).elim (hw.2 i)
    fun hgt ↦ hfix i fun hmem ↦ hi ⟨by omega, hmem.2⟩⟩

private lemma exists_pos_mem_symmIcc_neg_zero_of_mem_symmNeg {w : Equiv.Perm ℤ}
    (hw : w ∈ symmNeg) : ∃ n : ℕ, 0 < n ∧ w ∈ symmIcc (-(n : ℤ)) 0 := by
  obtain ⟨n, hn, hfix⟩ := exists_pos_forall_apply_eq_self_of_mem_symmZ hw.1
  exact ⟨n, hn, fun i hi ↦ (le_or_gt i 0).elim
    (fun hle ↦ hfix i fun hmem ↦ hi ⟨hmem.1, hle⟩) (hw.2 i)⟩

/-- $\mathcal{S}_+$ is the rising union $\bigcup_{n > 0} \mathcal{S}_n$ at the carrier level. -/
theorem iUnion_symmNat_eq_symmPos :
    (⋃ (n : ℕ) (_ : 0 < n), (symmNat n : Set (Equiv.Perm ℤ))) = (symmPos : Set (Equiv.Perm ℤ)) := by
  ext w; simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]
  exact ⟨fun ⟨n, _, hw⟩ ↦ ⟨symmIcc_le_symmZ 1 n hw,
    fun i hi ↦ hw i fun hmem ↦ by rw [Set.mem_Icc] at hmem; omega⟩,
    exists_pos_mem_symmNat_of_mem_symmPos⟩

/-- $\mathcal{S}_+$ is the supremum $\bigsqcup_{n > 0} \mathcal{S}_n$ in the subgroup lattice. -/
theorem iSup_symmNat_eq_symmPos : (⨆ (n : ℕ) (_ : 0 < n), symmNat n) = symmPos := by
  refine le_antisymm (iSup₂_le fun n _ w hw ↦ ⟨symmIcc_le_symmZ 1 n hw,
    fun i hi ↦ hw i fun hmem ↦ by rw [Set.mem_Icc] at hmem; omega⟩) fun w hw ↦ ?_
  obtain ⟨n, hn, hwn⟩ := exists_pos_mem_symmNat_of_mem_symmPos hw
  exact Subgroup.mem_iSup_of_mem n (Subgroup.mem_iSup_of_mem hn hwn)

/-- $\mathcal{S}_-$ is the rising union $\bigcup_{n > 0} \mathcal{S}_{[-n,0]}$. -/
theorem iUnion_symmIcc_neg_zero_eq_symmNeg :
    (⋃ (n : ℕ) (_ : 0 < n), (symmIcc (-(n : ℤ)) 0 : Set (Equiv.Perm ℤ))) =
      (symmNeg : Set (Equiv.Perm ℤ)) := by
  ext w; simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]
  exact ⟨fun ⟨n, _, hw⟩ ↦ ⟨symmIcc_le_symmZ (-n) 0 hw,
    fun i hi ↦ hw i fun hmem ↦ by rw [Set.mem_Icc] at hmem; omega⟩,
    exists_pos_mem_symmIcc_neg_zero_of_mem_symmNeg⟩

/-- $\mathcal{S}_-$ is the supremum $\bigsqcup_{n > 0} \mathcal{S}_{[-n,0]}$. -/
theorem iSup_symmIcc_neg_zero_eq_symmNeg :
    (⨆ (n : ℕ) (_ : 0 < n), symmIcc (-(n : ℤ)) 0) = symmNeg := by
  refine le_antisymm (iSup₂_le fun n _ w hw ↦ ⟨symmIcc_le_symmZ (-n) 0 hw,
    fun i hi ↦ hw i fun hmem ↦ by rw [Set.mem_Icc] at hmem; omega⟩) fun w hw ↦ ?_
  obtain ⟨n, hn, hwn⟩ := exists_pos_mem_symmIcc_neg_zero_of_mem_symmNeg hw
  exact Subgroup.mem_iSup_of_mem n (Subgroup.mem_iSup_of_mem hn hwn)

/-- $\mathcal{S}_{\mathbb{Z}}$ is the rising union $\bigcup_{n > 0} \mathcal{S}_{[-n,n]}$. -/
theorem iUnion_symmIcc_neg_pos_eq_symmZ :
    (⋃ (n : ℕ) (_ : 0 < n), (symmIcc (-(n : ℤ)) (n : ℤ) : Set (Equiv.Perm ℤ))) =
      (symmZ : Set (Equiv.Perm ℤ)) := by
  ext w; simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]
  exact ⟨fun ⟨n, _, hw⟩ ↦ symmIcc_le_symmZ (-n) n hw, exists_pos_forall_apply_eq_self_of_mem_symmZ⟩

/-- $\mathcal{S}_{\mathbb{Z}}$ is the supremum $\bigsqcup_{n > 0} \mathcal{S}_{[-n,n]}$. -/
theorem iSup_symmIcc_neg_pos_eq_symmZ :
    (⨆ (n : ℕ) (_ : 0 < n), symmIcc (-(n : ℤ)) (n : ℤ)) = symmZ := by
  refine le_antisymm (iSup₂_le fun n _ ↦ symmIcc_le_symmZ (-n) n) fun w hw ↦ ?_
  obtain ⟨n, hn, hwn⟩ := exists_pos_forall_apply_eq_self_of_mem_symmZ hw
  exact Subgroup.mem_iSup_of_mem n (Subgroup.mem_iSup_of_mem hn hwn)

/-- One-line notation $[w(m), \dots, w(n)]$ of $w : \mathbb{Z} \to \mathbb{Z}$ on $[m, n]$. -/
def oneLineNotation (w : ℤ → ℤ) (m n : ℤ) : List ℤ :=
  ((Finset.Icc m n).sort (· ≤ ·)).map w

lemma oneLineNotation_def (w : ℤ → ℤ) (m n : ℤ) :
    oneLineNotation w m n = ((Finset.Icc m n).sort (· ≤ ·)).map w := by rfl

/-- Two permutations in $\mathcal{S}_{[m,n]}$ are equal iff their one-line notations on $[m, n]$
agree. -/
theorem eq_iff_oneLineNotation_eq {m n : ℤ} {u v : Equiv.Perm ℤ}
    (hu : u ∈ symmIcc m n) (hv : v ∈ symmIcc m n) :
    u = v ↔ oneLineNotation u m n = oneLineNotation v m n := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ ?_⟩
  ext i; by_cases hi : i ∈ Set.Icc m n
  · obtain ⟨k, hk, rfl⟩ :=
      List.getElem_of_mem ((Finset.mem_sort (r := (· ≤ ·))).mpr (Finset.mem_Icc.mpr hi))
    have hk' := congr_arg (·[k]?) h
    rw [oneLineNotation, oneLineNotation, List.getElem?_map, List.getElem?_map,
      List.getElem?_eq_getElem hk] at hk'
    exact Option.some.inj hk'
  · rw [hu i hi, hv i hi]

end SubgroupsAndIntervals

section BruhatOrder

/-- The Bruhat rank set $\{a \in \mathbb{Z} \mid a \le p \wedge q < w(a)\}$. -/
@[expose] def bruhatRankSet (w : ℤ → ℤ) (p q : ℤ) : Set ℤ := {a : ℤ | a ≤ p ∧ q < w a}

@[simp, grind =]
lemma mem_bruhatRankSet_iff {w : ℤ → ℤ} {p q a : ℤ} :
    a ∈ bruhatRankSet w p q ↔ a ≤ p ∧ q < w a := Iff.rfl

/-- For $w \in \mathcal{S}_{\mathbb{Z}}$ and $p, q \in \mathbb{Z}$, `bruhatRankSet w p q` is
finite. -/
lemma finite_bruhatRankSet {w : Equiv.Perm ℤ} (hw : w ∈ symmZ) (p q : ℤ) :
    (bruhatRankSet w p q).Finite :=
  ((Set.finite_Ioc q p).union hw).subset fun a ⟨hap, hqa⟩ ↦
    if hfix : w a = a then Or.inl ⟨hfix ▸ hqa, hap⟩ else Or.inr hfix

/-- The Bruhat rank function $k_w(p, q) = \#\{a \le p \mid w(a) > q\}$. -/
noncomputable def bruhatRank (w : ℤ → ℤ) (p q : ℤ) : ℕ := (bruhatRankSet w p q).ncard

lemma bruhatRank_def (w : ℤ → ℤ) (p q : ℤ) :
    bruhatRank w p q = (bruhatRankSet w p q).ncard := by rfl

lemma bruhatRank_eq_natCard (w : ℤ → ℤ) (p q : ℤ) :
    bruhatRank w p q = Nat.card (bruhatRankSet w p q) := (Nat.card_coe_set_eq _).symm

@[simp]
lemma bruhatRank_id (p q : ℤ) : bruhatRank id p q = (p - q).toNat := by
  have h : bruhatRankSet id p q = Set.Ioc q p := by ext a; simp [and_comm]
  rw [bruhatRank, h, ← Finset.coe_Ioc, Set.ncard_coe_finset, Int.card_Ioc]

/-- For the identity permutation, $k_1(p, q) = \max(0, p - q)$. -/
lemma bruhatRank_one (p q : ℤ) : bruhatRank (1 : Equiv.Perm ℤ) p q = (p - q).toNat :=
  bruhatRank_id p q

/-- Step formula for $k_w(p, q)$ as $p$ increases by $1$. -/
lemma bruhatRank_step_left {w : Equiv.Perm ℤ} (hw : w ∈ symmZ) (p q : ℤ) :
    bruhatRank w p q = bruhatRank w (p - 1) q + if q < w p then 1 else 0 := by
  have hunion : bruhatRankSet w p q =
      bruhatRankSet w (p - 1) q ∪ (if q < w p then {p} else ∅) := by
    ext a; simp only [mem_bruhatRankSet_iff, Set.mem_union]
    split_ifs with h
    · simp only [Set.mem_singleton_iff]
      exact ⟨fun ⟨hap, hqa⟩ ↦ (eq_or_lt_of_le hap).elim Or.inr fun hlt ↦ Or.inl ⟨by omega, hqa⟩,
        fun ha ↦ ha.elim (fun ⟨hap, hqa⟩ ↦ ⟨by omega, hqa⟩)
          fun ha' ↦ by subst ha'; exact ⟨le_rfl, h⟩⟩
    · simp only [Set.mem_empty_iff_false, or_false]
      exact ⟨fun ⟨hap, hqa⟩ ↦ ⟨(eq_or_lt_of_le hap).elim (fun h' ↦ (h (h' ▸ hqa)).elim)
        (by omega), hqa⟩, fun ⟨hap, hqa⟩ ↦ ⟨by omega, hqa⟩⟩
  rw [bruhatRank, bruhatRank, hunion]
  split_ifs with h
  · rw [Set.union_singleton,
      Set.ncard_insert_of_notMem (by simp) (finite_bruhatRankSet hw (p - 1) q)]
  · simp

/-- Step formula for $k_w(p, q)$ as $q$ increases by $1$. -/
lemma bruhatRank_step_right {w : Equiv.Perm ℤ} (hw : w ∈ symmZ) (p q : ℤ) :
    bruhatRank w p q = bruhatRank w p (q + 1) + if w.symm (q + 1) ≤ p then 1 else 0 := by
  have hunion : bruhatRankSet w p q =
      bruhatRankSet w p (q + 1) ∪ (if w.symm (q + 1) ≤ p then {w.symm (q + 1)} else ∅) := by
    ext a; simp only [mem_bruhatRankSet_iff, Set.mem_union]
    split_ifs with h
    · simp only [Set.mem_singleton_iff]
      refine ⟨fun ⟨hap, hqa⟩ ↦ (eq_or_lt_of_le (Int.add_one_le_iff.mpr hqa)).elim
        (fun heq ↦ Or.inr (by rw [heq, w.symm_apply_apply])) (fun hlt ↦ Or.inl ⟨hap, hlt⟩),
        fun ha ↦ ha.elim (fun ⟨hap, hqa⟩ ↦ ⟨hap, by omega⟩)
          fun ha' ↦ by subst ha'; exact ⟨h, by simp⟩⟩
    · simp only [Set.mem_empty_iff_false, or_false]
      refine ⟨fun ⟨hap, hqa⟩ ↦ ⟨hap, (eq_or_lt_of_le (Int.add_one_le_iff.mpr hqa)).elim
        (fun heq ↦ False.elim (h (by have : w.symm (q + 1) = a := by rw [heq, w.symm_apply_apply]
                                     omega))) id⟩,
        fun ⟨hap, hqa⟩ ↦ ⟨hap, by omega⟩⟩
  rw [bruhatRank, bruhatRank, hunion]
  split_ifs with h
  · rw [Set.union_singleton,
      Set.ncard_insert_of_notMem (by simp) (finite_bruhatRankSet hw p (q + 1))]
  · simp

lemma bruhatRank_eq_bruhatRank_one_of_forall_le_apply_eq {w : Equiv.Perm ℤ} {p : ℤ}
    (hfix : ∀ a ≤ p, w a = a) (q : ℤ) :
    bruhatRank w p q = bruhatRank (1 : Equiv.Perm ℤ) p q := by
  rw [bruhatRank, bruhatRank]; congr 1; ext a
  simp only [mem_bruhatRankSet_iff, Equiv.Perm.coe_one, id_eq]
  exact and_congr_right fun hap ↦ by rw [hfix a hap]

/-- Fundamental counting identity relating $k_w(p, q)$ and $\#\{a > p \mid w(a) \le q\}$. -/
theorem natCast_bruhatRank_eq_ncard_gt_le_add {w : Equiv.Perm ℤ} (hw : w ∈ symmZ)
    (p q : ℤ) :
    (bruhatRank w p q : ℤ) = ({a : ℤ | p < a ∧ w a ≤ q}.ncard : ℤ) + (p - q) := by
  classical
  obtain ⟨n, _, hn⟩ := exists_pos_forall_apply_eq_self_of_mem_symmZ hw
  let M : ℤ := max (max (p.natAbs : ℤ) (q.natAbs : ℤ)) (n : ℤ) + 1
  have hfix : ∀ a ∉ Set.Ioc (-M) M, w a = a := fun a ha ↦
    hn a (fun hm ↦ ha ⟨by rw [Set.mem_Icc] at hm; omega, by rw [Set.mem_Icc] at hm; omega⟩)
  let A := (Finset.Ioc (-M) p).filter fun a ↦ q < w a
  let B := (Finset.Ioc (-M) p).filter fun a ↦ w a ≤ q
  let C := (Finset.Ioc p M).filter fun a ↦ w a ≤ q
  have hA : bruhatRankSet w p q = (A : Set ℤ) := by
    ext a; simp only [mem_bruhatRankSet_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc, A]
    refine ⟨fun ⟨hap, hqa⟩ ↦ ⟨⟨by_contra fun hle ↦ ?_, hap⟩, hqa⟩, fun ⟨⟨_, hap⟩, hqa⟩ ↦ ⟨hap, hqa⟩⟩
    have hwa : w a = a := hfix a fun hm ↦ hle hm.1; omega
  have hC : {a : ℤ | p < a ∧ w a ≤ q} = (C : Set ℤ) := by
    ext a; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc, C]
    refine ⟨fun ⟨hpa, hwa⟩ ↦ ⟨⟨hpa, by_contra fun hgt ↦ ?_⟩, hwa⟩, fun ⟨⟨hpa, _⟩, hwa⟩ ↦ ⟨hpa, hwa⟩⟩
    have hwa' : w a = a := hfix a fun hm ↦ hgt hm.2; omega
  have hAB : A.card + B.card = (Finset.Ioc (-M) p).card := by
    simpa [A, B, not_lt] using
      Finset.card_filter_add_card_filter_not (s := Finset.Ioc (-M) p) (p := fun a ↦ q < w a)
  have hBC_eq : B ∪ C = (Finset.Ioc (-M) M).filter fun a ↦ w a ≤ q := by
    ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc, B, C]; omega
  have hBC_disj : Disjoint B C := Finset.disjoint_left.mpr fun a ha hb ↦ by
    simp only [Finset.mem_filter, Finset.mem_Ioc, B, C] at ha hb; omega
  have hS_card : ((Finset.Ioc (-M) M).filter fun a ↦ w a ≤ q).card = (Finset.Ioc (-M) q).card := by
    refine Finset.card_bij (fun a _ ↦ w a) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ w.injective h)
      (fun b hb ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_Ioc] at ha ⊢
      exact ⟨(apply_mem_of_forall_notMem_apply_eq_self hfix ha.1).1, ha.2⟩
    · simp only [Finset.mem_Ioc] at hb
      refine ⟨w.symm b, ?_, w.apply_symm_apply b⟩
      simp only [Finset.mem_filter, Finset.mem_Ioc, Equiv.apply_symm_apply]
      exact ⟨apply_mem_of_forall_notMem_apply_eq_self
        (fun x hx ↦ inv_apply_eq_self_of_apply_eq_self w (hfix x hx)) ⟨hb.1, by omega⟩, hb.2⟩
  have hBC : B.card + C.card = (Finset.Ioc (-M) q).card := by
    rw [← Finset.card_union_of_disjoint hBC_disj, hBC_eq, hS_card]
  have hIp := Int.card_Ioc (-M) p; have hIq := Int.card_Ioc (-M) q
  rw [bruhatRank, hA, hC, Set.ncard_coe_finset, Set.ncard_coe_finset]; omega

/-- Transpose identity for the Bruhat rank function:
$k_w(p, q) + q = k_{w^{-1}}(q, p) + p$. -/
theorem bruhatRank_add_eq_bruhatRank_symm_add {w : Equiv.Perm ℤ} (hw : w ∈ symmZ) (p q : ℤ) :
    (bruhatRank w p q : ℤ) + q = (bruhatRank w.symm q p : ℤ) + p := by
  have hcard : {a : ℤ | p < a ∧ w a ≤ q}.ncard = bruhatRank w.symm q p := by
    rw [bruhatRank_eq_natCard, ← Nat.card_coe_set_eq]
    exact Nat.card_congr
      { toFun := fun ⟨a, ha⟩ ↦ ⟨w a, ⟨ha.2, by simpa using ha.1⟩⟩
        invFun := fun ⟨b, hb⟩ ↦ ⟨w.symm b, ⟨hb.2, by simpa using hb.1⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ by simp
        right_inv := fun ⟨_, _⟩ ↦ by simp }
  have h := natCast_bruhatRank_eq_ncard_gt_le_add hw p q
  rw [hcard] at h; omega

/-- Two permutations in $\mathcal{S}_{\mathbb{Z}}$ with identical Bruhat rank functions are
equal. -/
lemma eq_of_bruhatRank_eq {u v : Equiv.Perm ℤ} (hu : u ∈ symmZ) (hv : v ∈ symmZ)
    (h : ∀ p q : ℤ, bruhatRank u p q = bruhatRank v p q) : u = v := by
  ext p
  have hlt (q : ℤ) : q < u p ↔ q < v p := by
    have h1 := bruhatRank_step_left hu p q; have h2 := bruhatRank_step_left hv p q
    rw [h p q, h (p - 1) q] at h1; split_ifs at h1 h2 <;> omega
  have h1 : ¬ u p < v p := fun h' ↦ by simpa using (hlt (u p)).mpr h'
  have h2 : ¬ v p < u p := fun h' ↦ by simpa using (hlt (v p)).mp h'
  omega

/-- For any $w \in \mathcal{S}_{\mathbb{Z}}$ and $p, q \in \mathbb{Z}$,
$k_1(p, q) \le k_w(p, q)$. -/
theorem bruhatRank_one_le {w : Equiv.Perm ℤ} (hw : w ∈ symmZ) (p q : ℤ) :
    bruhatRank (1 : Equiv.Perm ℤ) p q ≤ bruhatRank w p q := by
  have h := natCast_bruhatRank_eq_ncard_gt_le_add hw p q; rw [bruhatRank_one]; omega

/-- Bruhat order on $\mathcal{S}_{\mathbb{Z}}$: $v \le w \iff \forall p, q,\ k_v(p, q) \le
k_w(p, q)$. -/
@[expose] def BruhatLE (v w : symmZ) : Prop :=
  ∀ p q : ℤ, bruhatRank v.val p q ≤ bruhatRank w.val p q

lemma bruhatLE_iff {v w : symmZ} :
    BruhatLE v w ↔ ∀ p q : ℤ, bruhatRank v.val p q ≤ bruhatRank w.val p q := Iff.rfl

/-- The Bruhat partial order on $\mathcal{S}_{\mathbb{Z}}$. -/
instance instPartialOrderSymmZ : PartialOrder symmZ where
  le := BruhatLE
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ huv hvw p q := (huv p q).trans (hvw p q)
  le_antisymm u v huv hvu := Subtype.ext <|
    eq_of_bruhatRank_eq u.property v.property fun p q ↦ le_antisymm (huv p q) (hvu p q)

@[grind =]
lemma le_iff_forall_bruhatRank_le {v w : symmZ} :
    v ≤ w ↔ ∀ p q : ℤ, bruhatRank v.val p q ≤ bruhatRank w.val p q := Iff.rfl

/-- The identity permutation $1$ is the bottom element of $\mathcal{S}_{\mathbb{Z}}$ in Bruhat
order. -/
instance instOrderBotSymmZ : OrderBot symmZ where
  bot := 1
  bot_le w p q := bruhatRank_one_le w.property p q

@[simp, grind =]
lemma bot_eq_one : (⊥ : symmZ) = 1 := rfl

lemma one_le_symmZ (w : symmZ) : (1 : symmZ) ≤ w := bot_le

/-- The simple reflection $s_k = (k\;\; k + 1) \in \mathcal{S}_{\mathbb{Z}}$. -/
@[expose] def simpleReflection (k : ℤ) : symmZ := ⟨Equiv.swap k (k + 1), swap_mem_symmZ k (k + 1)⟩

@[simp, grind =]
lemma coe_simpleReflection (k : ℤ) :
    (simpleReflection k : Equiv.Perm ℤ) = Equiv.swap k (k + 1) := rfl

lemma simpleReflection_apply_self (k : ℤ) : (simpleReflection k).val k = k + 1 :=
  Equiv.swap_apply_left k (k + 1)

lemma simpleReflection_apply_add_one (k : ℤ) : (simpleReflection k).val (k + 1) = k :=
  Equiv.swap_apply_right k (k + 1)

lemma simpleReflection_apply_of_ne {k i : ℤ} (h1 : i ≠ k) (h2 : i ≠ k + 1) :
    (simpleReflection k).val i = i := Equiv.swap_apply_of_ne_of_ne h1 h2

@[simp]
lemma simpleReflection_mul_self (k : ℤ) : simpleReflection k * simpleReflection k = 1 :=
  Subtype.ext (Equiv.swap_mul_self k (k + 1))

@[simp]
lemma simpleReflection_inv (k : ℤ) : (simpleReflection k)⁻¹ = simpleReflection k :=
  Subtype.ext (Equiv.swap_inv k (k + 1))

lemma simpleReflection_ne_one (k : ℤ) : simpleReflection k ≠ 1 := fun h ↦ by
  have hk := congr_arg (fun u : symmZ ↦ u.val k) h
  simp only [simpleReflection_apply_self, OneMemClass.coe_one, Equiv.Perm.coe_one, id_eq] at hk
  omega

/-- Exact Bruhat rank formula for the simple reflection $s_k$:
$k_{s_k}(p, q) = (p - q)_+ + \mathbf{1}_{p = k \wedge q = k}$. -/
theorem bruhatRank_simpleReflection (k p q : ℤ) :
    bruhatRank (simpleReflection k).val p q = (p - q).toNat + if p = k ∧ q = k then 1 else 0 := by
  rcases lt_trichotomy p k with hlt | rfl | hgt
  · have hfix : ∀ a ≤ p, (simpleReflection k).val a = a := fun a ha ↦
      simpleReflection_apply_of_ne (by omega) (by omega)
    rw [bruhatRank_eq_bruhatRank_one_of_forall_le_apply_eq hfix, bruhatRank_one]
    have hne : ¬ (p = k ∧ q = k) := by omega
    simp [hne]
  · rcases eq_or_ne q p with rfl | hq
    · have hset : bruhatRankSet (simpleReflection q).val q q = {q} := by
        ext a; simp only [mem_bruhatRankSet_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hap, hpa⟩ ↦ (eq_or_lt_of_le hap).elim id fun hlt ↦ ?_,
          fun h ↦ by subst h; simp⟩
        rw [simpleReflection_apply_of_ne (by omega) (by omega)] at hpa; omega
      rw [bruhatRank, hset, Set.ncard_singleton]; simp
    · simp only [hq, and_false, ↓reduceIte, add_zero]
      rw [← bruhatRank_one, bruhatRank, bruhatRank]
      congr 1; ext a
      simp only [mem_bruhatRankSet_iff, Equiv.Perm.coe_one, id_eq]
      refine and_congr_right fun hap ↦ (eq_or_lt_of_le hap).elim (fun h ↦ by subst h; simp; omega)
        (fun hlt ↦ by rw [simpleReflection_apply_of_ne (by omega) (by omega)])
  · have hne : ¬ (p = k ∧ q = k) := by omega
    simp only [hne, ↓reduceIte, add_zero]
    rw [← bruhatRank_one, bruhatRank_eq_natCard, bruhatRank_eq_natCard]
    have hpres : ∀ a ≤ p, (simpleReflection k).val a ≤ p := fun a ha ↦ by
      by_cases h1 : a = k
      · subst h1; simp; omega
      · by_cases h2 : a = k + 1
        · subst h2; simp; omega
        · rw [simpleReflection_apply_of_ne h1 h2]; exact ha
    exact Nat.card_congr
      { toFun := fun ⟨a, ha⟩ ↦ ⟨(simpleReflection k).val a, ⟨hpres a ha.1, ha.2⟩⟩
        invFun := fun ⟨b, hb⟩ ↦ ⟨(simpleReflection k).val b,
          ⟨hpres b hb.1, by simpa [coe_simpleReflection] using hb.2⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ by simp [coe_simpleReflection]
        right_inv := fun ⟨_, _⟩ ↦ by simp [coe_simpleReflection] }

/-- Bruhat comparison with a simple reflection: $s_k \le w \iff \exists a \le k,\ k < w(a)$. -/
theorem simpleReflection_le_iff (k : ℤ) (w : symmZ) :
    simpleReflection k ≤ w ↔ ∃ a ≤ k, k < w.val a := by
  rw [le_iff_forall_bruhatRank_le]
  refine ⟨fun h ↦ ?_, fun ⟨a, hak, hwa⟩ p q ↦ ?_⟩
  · have hk := h k k
    rw [bruhatRank_simpleReflection] at hk
    simp only [sub_self, Int.toNat_zero, true_and, ↓reduceIte, zero_add] at hk
    have hpos : 0 < (bruhatRankSet w.val k k).ncard := by rw [← bruhatRank_def]; omega
    obtain ⟨a, ha⟩ := (Set.ncard_pos (finite_bruhatRankSet w.property k k)).mp hpos
    exact ⟨a, ha.1, ha.2⟩
  · rw [bruhatRank_simpleReflection]
    split_ifs with hpq
    · rcases hpq with ⟨rfl, rfl⟩
      simp only [sub_self, Int.toNat_zero, zero_add]
      have hpos := (Set.ncard_pos (finite_bruhatRankSet w.property _ _)).mpr ⟨a, hak, hwa⟩
      rw [← bruhatRank_def] at hpos; omega
    · rw [add_zero, ← bruhatRank_one]; exact bruhatRank_one_le w.property p q

/-- Non-degeneracy witness for Bruhat order: $1 < s_0$ and $s_0 \not\le s_1$. -/
lemma one_lt_simpleReflection_zero_and_not_le :
    (1 : symmZ) < simpleReflection 0 ∧ ¬ simpleReflection 0 ≤ simpleReflection 1 := by
  refine ⟨lt_of_le_of_ne (one_le_symmZ _) (simpleReflection_ne_one 0).symm, ?_⟩
  rw [simpleReflection_le_iff]
  rintro ⟨a, ha0, hwa⟩
  rw [simpleReflection_apply_of_ne (by omega) (by omega)] at hwa; omega

end BruhatOrder

section CoxeterLength

/-- The inversion set $\{(i, j) \in \mathbb{Z}^2 \mid i < j \wedge w(j) < w(i)\}$. -/
@[expose] def inversionSet (w : ℤ → ℤ) : Set (ℤ × ℤ) := {p : ℤ × ℤ | p.1 < p.2 ∧ w p.2 < w p.1}

@[simp, grind =]
lemma mem_inversionSet_iff {w : ℤ → ℤ} {p : ℤ × ℤ} :
    p ∈ inversionSet w ↔ p.1 < p.2 ∧ w p.2 < w p.1 := Iff.rfl

private lemma inversionSet_subset_Icc_prod {w : Equiv.Perm ℤ} {m n : ℤ}
    (hfix : ∀ i ∉ Set.Icc m n, w i = i) :
    inversionSet w ⊆ Set.Icc m n ×ˢ Set.Icc m n := by
  rintro ⟨i, j⟩ ⟨hij, hwij⟩
  change i < j at hij; change w j < w i at hwij
  have hmem (k : ℤ) (hk : k ∈ Set.Icc m n) : w k ∈ Set.Icc m n :=
    apply_mem_of_forall_notMem_apply_eq_self hfix hk
  have hi : i ∈ Set.Icc m n := by_contra fun hnot ↦ by
    have hfi := hfix i hnot; rw [Set.mem_Icc] at hnot
    by_cases hj : j ∈ Set.Icc m n
    · have := Set.mem_Icc.mp hj; have := Set.mem_Icc.mp (hmem j hj); omega
    · have := hfix j hj; rw [Set.mem_Icc] at hj; omega
  have hj : j ∈ Set.Icc m n := by_contra fun hnot ↦ by
    have := hfix j hnot; have := Set.mem_Icc.mp (hmem i hi)
    have := Set.mem_Icc.mp hi; rw [Set.mem_Icc] at hnot; omega
  exact ⟨hi, hj⟩

/-- For any finitely supported permutation $w \in \mathcal{S}_{\mathbb{Z}}$, its inversion set is
finite. -/
theorem finite_inversionSet {w : Equiv.Perm ℤ} (hw : w ∈ symmZ) :
    (inversionSet w).Finite := by
  obtain ⟨n, _, hn⟩ := exists_pos_forall_apply_eq_self_of_mem_symmZ hw
  exact ((Set.finite_Icc (-(n : ℤ)) n).prod (Set.finite_Icc (-(n : ℤ)) n)).subset
    (inversionSet_subset_Icc_prod hn)

/-- The finite inversion set of $w \in \mathcal{S}_{\mathbb{Z}}$ as a `Finset (ℤ × ℤ)`. -/
noncomputable def inversionFinset (w : symmZ) : Finset (ℤ × ℤ) :=
  (finite_inversionSet w.property).toFinset

@[simp, grind =]
lemma mem_inversionFinset_iff {w : symmZ} {p : ℤ × ℤ} :
    p ∈ inversionFinset w ↔ p.1 < p.2 ∧ w.val p.2 < w.val p.1 :=
  (finite_inversionSet w.property).mem_toFinset

/-- The Coxeter length $\ell(w) = \#\{i < j \mid w(i) > w(j)\}$. -/
noncomputable def length (w : ℤ → ℤ) : ℕ := (inversionSet w).ncard

lemma length_def (w : ℤ → ℤ) : length w = (inversionSet w).ncard := by rfl

lemma length_eq_natCard (w : ℤ → ℤ) : length w = Nat.card (inversionSet w) :=
  (Nat.card_coe_set_eq _).symm

lemma length_eq_card_inversionFinset (w : symmZ) : length w.val = (inversionFinset w).card := by
  rw [length, ← Set.ncard_coe_finset, inversionFinset, Set.Finite.coe_toFinset]

@[simp]
lemma length_id : length id = 0 := by
  have hempty : inversionSet id = ∅ := by ext ⟨i, j⟩; simp; omega
  rw [length, hempty, Set.ncard_empty]

lemma length_one : length (1 : Equiv.Perm ℤ) = 0 := length_id

private lemma sub_le_sub_of_strictMono {w : ℤ → ℤ} (hw : StrictMono w) {a b : ℤ} (hab : a ≤ b) :
    w a - a ≤ w b - b := by
  obtain ⟨k, rfl⟩ := Int.le.dest hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : w (a + k) < w (a + k + 1) := hw (by omega)
    have hih := ih (by omega)
    have heq : a + ↑(k + 1) = a + (k : ℤ) + 1 := by push_cast; omega
    rw [heq]; omega

/-- A finitely supported permutation $w \in \mathcal{S}_{\mathbb{Z}}$ has length $0$ iff
$w = 1$. -/
theorem length_eq_zero_iff {w : Equiv.Perm ℤ} (hw : w ∈ symmZ) : length w = 0 ↔ w = 1 := by
  refine ⟨fun hlen ↦ ?_, fun h ↦ h ▸ length_one⟩
  have hempty : inversionSet w = ∅ := (Set.ncard_eq_zero (finite_inversionSet hw)).mp hlen
  have hmono : StrictMono w := fun a b hab ↦ by_contra fun hnot ↦
    (eq_or_lt_of_le (not_lt.mp hnot)).elim (fun heq ↦ hab.ne (w.injective heq.symm))
      fun hlt ↦ by have hm : (a, b) ∈ inversionSet w := ⟨hab, hlt⟩; rw [hempty] at hm; exact hm
  obtain ⟨n, _, hn⟩ := exists_pos_forall_apply_eq_self_of_mem_symmZ hw
  ext i; change w i = i
  let M : ℤ := max (i.natAbs + 1) (n + 1)
  have h1 := sub_le_sub_of_strictMono hmono (a := -M) (b := i) (by omega)
  have h2 := sub_le_sub_of_strictMono hmono (a := i) (b := M) (by omega)
  rw [hn (-M) (by rw [Set.mem_Icc]; omega)] at h1
  rw [hn M (by rw [Set.mem_Icc]; omega)] at h2; omega

/-- For any permutation $w \in \mathrm{Bij}(\mathbb{Z})$, $\ell(w^{-1}) = \ell(w)$. -/
theorem length_inv (w : Equiv.Perm ℤ) : length (w⁻¹ : Equiv.Perm ℤ) = length w := by
  rw [length_eq_natCard, length_eq_natCard]
  exact Nat.card_congr
    { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦
        ⟨(w⁻¹ j, w⁻¹ i), ⟨hij.2, by change w (w⁻¹ i) < w (w⁻¹ j); simpa using hij.1⟩⟩
      invFun := fun ⟨⟨a, b⟩, hab⟩ ↦
        ⟨(w b, w a), ⟨hab.2, by change w⁻¹ (w a) < w⁻¹ (w b); simpa using hab.1⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp }

/-- Every simple reflection $s_k$ has Coxeter length $1$. -/
theorem length_simpleReflection (k : ℤ) : length (simpleReflection k).val = 1 := by
  have hfix : ∀ i ∉ Set.Icc k (k + 1), (simpleReflection k).val i = i := fun i hi ↦
    simpleReflection_apply_of_ne (fun h ↦ hi ⟨h.ge, by omega⟩) (fun h ↦ hi ⟨by omega, h.le⟩)
  have hset : inversionSet (simpleReflection k).val = {(k, k + 1)} := by
    ext ⟨i, j⟩; simp only [Set.mem_singleton_iff, Prod.mk.injEq]
    refine ⟨fun h ↦ ?_, fun ⟨hi, hj⟩ ↦ by subst hi hj; simp⟩
    obtain ⟨hi, hj⟩ := inversionSet_subset_Icc_prod hfix h
    rw [Set.mem_Icc] at hi hj; have := h.1; omega
  rw [length, hset, Set.ncard_singleton]

private lemma swap_lt_swap_of_ne_pair {k i j : ℤ} (hij : i < j) (hne : (i, j) ≠ (k, k + 1)) :
    Equiv.swap k (k + 1) i < Equiv.swap k (k + 1) j := by
  by_cases hi1 : i = k
  · subst hi1
    have hj1 : j ≠ i + 1 := fun h ↦ hne (Prod.ext rfl h)
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega) hj1]; omega
  · by_cases hi2 : i = k + 1
    · subst hi2
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]; omega
    · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
      by_cases hj1 : j = k
      · subst hj1; rw [Equiv.swap_apply_left]; omega
      · by_cases hj2 : j = k + 1
        · subst hj2; rw [Equiv.swap_apply_right]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]; exact hij

/-- Right multiplication by $s_k$ increases Coxeter length by $1$ whenever $w(k) < w(k + 1)$. -/
theorem length_mul_simpleReflection_of_lt (w : symmZ) (k : ℤ) (h : w.val k < w.val (k + 1)) :
    length (w * simpleReflection k).val = length w.val + 1 := by
  let s : Equiv.Perm ℤ := Equiv.swap k (k + 1)
  let φ : ℤ × ℤ → ℤ × ℤ := fun p ↦ (s p.1, s p.2)
  have hφ_inj : Function.Injective φ := fun ⟨a, b⟩ ⟨c, d⟩ hcd ↦ by
    simp only [φ, Prod.mk.injEq] at hcd
    exact Prod.ext (s.injective hcd.1) (s.injective hcd.2)
  have hmem : (k, k + 1) ∈ inversionSet (w * simpleReflection k).val := by
    simp only [mem_inversionSet_iff, Subgroup.coe_mul, Equiv.Perm.mul_apply,
      simpleReflection_apply_self, simpleReflection_apply_add_one]
    exact ⟨by omega, h⟩
  have hnotmem : (k, k + 1) ∉ φ '' inversionSet w.val := by
    rintro ⟨⟨i, j⟩, ⟨hij, _⟩, heq⟩
    simp only [φ, Prod.mk.injEq] at heq
    have hi : i = k + 1 := by simpa [s] using congr_arg s heq.1
    have hj : j = k := by simpa [s] using congr_arg s heq.2
    omega
  have heq : inversionSet (w * simpleReflection k).val =
      insert (k, k + 1) (φ '' inversionSet w.val) := by
    ext ⟨a, b⟩
    simp only [Set.mem_insert_iff, Set.mem_image, Prod.mk.injEq]
    refine ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩
    · by_cases hpair : a = k ∧ b = k + 1
      · exact Or.inl hpair
      · refine Or.inr ⟨(s a, s b), ⟨?_, ?_⟩, by simp [φ, s]⟩
        · exact swap_lt_swap_of_ne_pair hab.1 fun h' ↦
            hpair ⟨congr_arg Prod.fst h', congr_arg Prod.snd h'⟩
        · have h2 : (w * simpleReflection k).val b < (w * simpleReflection k).val a := hab.2
          simpa only [Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_simpleReflection, s] using h2
    · rcases hab with ⟨rfl, rfl⟩ | ⟨⟨i, j⟩, hij, rfl, rfl⟩
      · exact hmem
      · refine ⟨swap_lt_swap_of_ne_pair hij.1 fun h' ↦ ?_, ?_⟩
        · have hi : i = k := congr_arg Prod.fst h'
          have hj : j = k + 1 := congr_arg Prod.snd h'
          have h2 : w.val j < w.val i := hij.2
          rw [hi, hj] at h2; omega
        · change (w * simpleReflection k).val (s j) < (w * simpleReflection k).val (s i)
          simpa only [Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_simpleReflection, s,
            Equiv.swap_apply_self] using hij.2
  rw [length, heq, Set.ncard_insert_of_notMem hnotmem ((finite_inversionSet w.property).image φ),
    Set.ncard_image_of_injective _ hφ_inj, ← length_def]

/-- Right multiplication by $s_k$ decreases Coxeter length by $1$ whenever $w(k + 1) < w(k)$. -/
theorem length_mul_simpleReflection_of_gt (w : symmZ) (k : ℤ) (h : w.val (k + 1) < w.val k) :
    length (w * simpleReflection k).val + 1 = length w.val := by
  have hlt : (w * simpleReflection k).val k < (w * simpleReflection k).val (k + 1) := by
    simpa [Subgroup.coe_mul, Equiv.Perm.mul_apply] using h
  have hstep := length_mul_simpleReflection_of_lt (w * simpleReflection k) k hlt
  rw [mul_assoc, simpleReflection_mul_self, mul_one] at hstep
  exact hstep.symm

/-- Every non-identity permutation in $\mathcal{S}_{\mathbb{Z}}$ has a descent
$w(k + 1) < w(k)$. -/
theorem exists_descent_of_ne_one (w : symmZ) (hw : w ≠ 1) :
    ∃ k : ℤ, w.val (k + 1) < w.val k := by
  by_contra hno
  push Not at hno
  have hmono : StrictMono w.val := strictMono_int_of_lt_succ fun k ↦
    lt_of_le_of_ne (hno k) fun heq ↦ by
      have : k = k + 1 := w.val.injective heq
      omega
  have hempty : inversionSet w.val = ∅ := by
    ext ⟨i, j⟩
    simp only [mem_inversionSet_iff, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    exact fun hij ↦ (hmono hij).le
  have hlen : length w.val = 0 := by rw [length, hempty, Set.ncard_empty]
  exact hw (Subtype.ext ((length_eq_zero_iff w.property).mp hlen))

/-- Shifting any $w \in \mathcal{S}_{\mathbb{Z}}$ by a sufficiently large $m \in \mathbb{N}$
conjugates $w$ into $\mathcal{S}_+$. -/
theorem exists_mem_symmPos_shift (w : symmZ) :
    ∃ m : ℕ, Equiv.addLeft (m : ℤ) * w.val * Equiv.addLeft (-(m : ℤ)) ∈ symmPos := by
  obtain ⟨n, _, hn⟩ := exists_pos_forall_apply_eq_self_of_mem_symmZ w.property
  refine ⟨n + 1, mem_symmZ_iff_exists_Icc.mpr ⟨1, 2 * (n : ℤ) + 1, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩
  · rw [Set.mem_Icc] at hi
    simp only [Equiv.Perm.mul_apply, Equiv.coe_addLeft]
    rw [hn (-(n + 1 : ℕ) + i) (by rw [Set.mem_Icc]; omega)]; omega
  · simp only [Equiv.Perm.mul_apply, Equiv.coe_addLeft]
    rw [hn (-(n + 1 : ℕ) + i) (by rw [Set.mem_Icc]; omega)]; omega

/-- Length-additive multiplication in $\mathcal{S}_{\mathbb{Z}}$: $u \cdot v = w$ with
$\ell(u) + \ell(v) = \ell(w)$. -/
@[expose] def IsLengthAdditiveMul (u v w : symmZ) : Prop :=
  u * v = w ∧ length u.val + length v.val = length w.val

@[simp, grind =]
lemma isLengthAdditiveMul_iff {u v w : symmZ} :
    IsLengthAdditiveMul u v w ↔ u * v = w ∧ length u.val + length v.val = length w.val := Iff.rfl

lemma isLengthAdditiveMul_one_left (w : symmZ) : IsLengthAdditiveMul 1 w w := by
  simp [IsLengthAdditiveMul]

lemma isLengthAdditiveMul_one_right (w : symmZ) : IsLengthAdditiveMul w 1 w := by
  simp [IsLengthAdditiveMul]

lemma isLengthAdditiveMul_inv {u v w : symmZ} (h : IsLengthAdditiveMul u v w) :
    IsLengthAdditiveMul v⁻¹ u⁻¹ w⁻¹ := by
  refine ⟨by rw [← mul_inv_rev, h.1], ?_⟩
  change length (v.val⁻¹ : Equiv.Perm ℤ) + length (u.val⁻¹ : Equiv.Perm ℤ) =
    length (w.val⁻¹ : Equiv.Perm ℤ)
  rw [length_inv, length_inv, length_inv]; have := h.2; omega

/-- Non-trivial positive witness for `IsLengthAdditiveMul`: $s_0 \cdot s_1$ is length-additive. -/
lemma exists_isLengthAdditiveMul_ne_one :
    ∃ u v w : symmZ, u ≠ 1 ∧ v ≠ 1 ∧ IsLengthAdditiveMul u v w := by
  refine ⟨simpleReflection 0, simpleReflection 1, simpleReflection 0 * simpleReflection 1,
    simpleReflection_ne_one 0, simpleReflection_ne_one 1, rfl, ?_⟩
  have hlt : (simpleReflection 0).val 1 < (simpleReflection 0).val (1 + 1) := by decide
  rw [length_mul_simpleReflection_of_lt _ 1 hlt, length_simpleReflection, length_simpleReflection]

/-- Negative witness for `IsLengthAdditiveMul`: $s_0 \cdot s_0 = 1$ is not length-additive. -/
lemma exists_not_isLengthAdditiveMul :
    ∃ u v w : symmZ, u * v = w ∧ ¬ IsLengthAdditiveMul u v w := by
  refine ⟨simpleReflection 0, simpleReflection 0, 1, simpleReflection_mul_self 0, fun h ↦ ?_⟩
  have hlen := h.2
  rw [length_simpleReflection] at hlen
  simp at hlen

end CoxeterLength

end PaperLib.Combinatorics.IntPerm
