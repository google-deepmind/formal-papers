module

public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Combinatorics.Enumerative.BooleanChainBound
public import PaperLib.Combinatorics.PermutationPattern.Defs
public import PaperLib.Combinatorics.Words.SubwordPoset
public import TauCeti.Data.Finset.Inversions

/-!
# Descents, Inversions, Adjacencies, and General Möbius Bounds on `PatternPerm`

Covering relations, descent and inverse-descent statistics (reusing `Equiv.Perm.descentSet` and
`Equiv.Perm.descentCount`), inversions and `321`-avoidance (reusing `Finset.inversions`),
top/bottom decomposition and injective binary word encoding of `ides = 1` permutations into
`Subword Bool`, adjacencies, dihedral invariance and trailing fixed-point identities for the
Möbius function, and factorial / ordered-Bell upper bounds on chains and `|μ(σ, π)|`.
-/

@[expose] public section

open Finset

namespace PatternPerm

/-! ### 1. Covering relation -/

section Covering

private lemma exists_notMem_img_of_size_lt {σ π : PatternPerm} (f : PatternEmbedding σ π)
    (hlt : σ.size < π.size) : ∃ x : Fin π.size, x ∉ f.img := by
  by_contra hall; push Not at hall
  have hc := congrArg card (Finset.eq_univ_iff_forall.mpr hall); simp at hc; omega

/-- A permutation `σ` is covered by `π` in `PatternPerm` iff `σ ≤ π` and `|π| = |σ| + 1`. -/
theorem covBy_iff_le_and_size_eq_add_one {σ π : PatternPerm} :
    σ ⋖ π ↔ σ ≤ π ∧ π.size = σ.size + 1 := by
  refine ⟨fun h ↦ ⟨h.le, ?_⟩, fun ⟨hle, hsz⟩ ↦ ⟨lt_iff_le_and_size_lt.mpr ⟨hle, by omega⟩,
    fun τ h1 h2 ↦ by have := size_lt_of_lt h1; have := size_lt_of_lt h2; omega⟩⟩
  have hlt := size_lt_of_lt h.lt; by_contra hne; obtain ⟨f⟩ := h.le
  obtain ⟨x, hx⟩ := exists_notMem_img_of_size_lt f hlt
  have hS : (insert x f.img).Nonempty := ⟨x, Finset.mem_insert_self _ _⟩
  have hSc : (insert x f.img).card = σ.size + 1 := by
    rw [Finset.card_insert_of_notMem hx, f.card_img]
  exact h.2 (lt_iff_le_and_size_lt.mpr ⟨le_subperm_of_img_subset hS f (Finset.subset_insert _ _),
      by rw [size_subperm, hSc]; omega⟩)
    (lt_iff_le_and_size_lt.mpr ⟨π.subperm_le _ hS, by rw [size_subperm, hSc]; omega⟩)

/-- Computable decidability of the covering relation on `PatternPerm`. -/
instance instDecidableCovBy : DecidableRel ((· ⋖ ·) : PatternPerm → PatternPerm → Prop) :=
  fun σ π ↦ decidable_of_iff (σ ≤ π ∧ π.size = σ.size + 1) covBy_iff_le_and_size_eq_add_one.symm

/-- A permutation `σ` is covered by `π` iff `σ` is obtained from `π` by deleting one position. -/
theorem covBy_iff_exists_subperm_erase {σ π : PatternPerm} :
    σ ⋖ π ↔ ∃ (i : Fin π.size) (h : (Finset.univ.erase i).Nonempty),
      σ = π.subperm (Finset.univ.erase i) h := by
  rw [covBy_iff_le_and_size_eq_add_one]
  refine ⟨fun ⟨⟨f⟩, hsz⟩ ↦ ?_, fun ⟨i, h, hσ⟩ ↦ ?_⟩
  · obtain ⟨i, hi⟩ := exists_notMem_img_of_size_lt f (by omega)
    have heq : f.img = Finset.univ.erase i := Finset.eq_of_subset_of_card_le
      (Finset.subset_erase.mpr ⟨Finset.subset_univ _, hi⟩) (by simp [f.card_img]; omega)
    exact ⟨i, heq ▸ f.img_nonempty, (subperm_img_eq f).symm.trans (by congr 1)⟩
  · subst hσ; have hc : (Finset.univ.erase i).card = π.size - 1 := by simp
    have := Finset.card_pos.mpr h; exact ⟨π.subperm_le _ h, by rw [size_subperm]; omega⟩

end Covering

/-! ### 2. Descents and inverse descents -/

section Descents

/-- The descent finset of `π`, delegating to `Equiv.Perm.descentSet`. -/
def descentSet (π : PatternPerm) : Finset (Fin π.size) := π.perm.descentSet

theorem descentSet_def (π : PatternPerm) : π.descentSet = π.perm.descentSet := rfl

/-- The descent count `des(π) = |Des(π)|`, delegating to `Equiv.Perm.descentCount`. -/
def des (π : PatternPerm) : ℕ := π.perm.descentCount

theorem des_def (π : PatternPerm) : π.des = π.perm.descentCount := rfl

theorem des_eq_card_descentSet (π : PatternPerm) : π.des = π.descentSet.card := rfl

/-- The inverse descent finset `Des(π⁻¹)` of `π`. -/
def invDescentSet (π : PatternPerm) : Finset (Fin π.size) := Equiv.Perm.descentSet π.perm.symm

theorem invDescentSet_def (π : PatternPerm) :
    π.invDescentSet = Equiv.Perm.descentSet π.perm.symm := rfl

/-- The inverse descent count `ides(π) = des(π⁻¹)` of `π`. -/
def ides (π : PatternPerm) : ℕ := Equiv.Perm.descentCount π.perm.symm

theorem ides_def (π : PatternPerm) : π.ides = Equiv.Perm.descentCount π.perm.symm := rfl

theorem ides_eq_card_invDescentSet (π : PatternPerm) : π.ides = π.invDescentSet.card := rfl

theorem ides_eq_des_inv (π : PatternPerm) : π.ides = π.inv.des := rfl

theorem des_eq_ides_inv (π : PatternPerm) : π.des = π.inv.ides := rfl

theorem des_le_pred (π : PatternPerm) : π.des ≤ π.size - 1 := π.perm.descentCount_le_pred

theorem ides_le_pred (π : PatternPerm) : π.ides ≤ π.size - 1 :=
  Equiv.Perm.descentCount_le_pred π.perm.symm

/-- Adjacent-position filter formula for `π.des`. -/
theorem des_eq_card_filter (π : PatternPerm) :
    π.des =
      #{i : Fin (π.size - 1) |
        π.perm ⟨i.val + 1, by omega⟩ < π.perm ⟨i.val, by omega⟩} := by
  rw [des_eq_card_descentSet]; symm
  refine Finset.card_bij (fun (i : Fin (π.size - 1)) _ ↦ (⟨i.val, by omega⟩ : Fin π.size))
    (fun i hi ↦ (Equiv.Perm.mem_descentSet_iff π.perm _).mpr
      ⟨by have := i.isLt; have := π.size_pos; dsimp; omega, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)) (fun j hj ↦ ?_)
  obtain ⟨h1, h2⟩ := (Equiv.Perm.mem_descentSet_iff π.perm j).mp hj
  exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, Fin.ext rfl⟩

/-- Adjacent-value filter formula for `π.ides`. -/
theorem ides_eq_card_filter (π : PatternPerm) :
    π.ides =
      #{v : Fin (π.size - 1) |
        π.perm.symm ⟨v.val + 1, by omega⟩ < π.perm.symm ⟨v.val, by omega⟩} :=
  des_eq_card_filter π.inv

/-- Reversal complements descents: `πʳ.des + π.des = |π| - 1`. -/
theorem des_reverse (π : PatternPerm) : π.reverse.des + π.des = π.size - 1 := by
  cases π with | mk n hn p => cases n with | zero => omega | succ m =>
    exact Equiv.Perm.descentCount_mul_revPerm_add p

/-- Complement complements descents: `πᶜ.des + π.des = |π| - 1`. -/
theorem des_complement (π : PatternPerm) : π.complement.des + π.des = π.size - 1 := by
  rw [des_eq_card_filter, des_eq_card_filter]
  have h : #{i : Fin (π.size - 1) |
      π.complement.perm ⟨i.val + 1, by rw [size_complement]; omega⟩ <
        π.complement.perm ⟨i.val, by rw [size_complement]; omega⟩} =
      #{i : Fin (π.size - 1) | ¬ (π.perm ⟨i.val + 1, by omega⟩ < π.perm ⟨i.val, by omega⟩)} := by
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    change (π.perm ⟨i.val + 1, by omega⟩).rev < (π.perm ⟨i.val, by omega⟩).rev ↔ _
    rw [Fin.rev_lt_rev]
    exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle fun heq ↦ by
      have := congrArg Fin.val (π.perm.injective heq); dsimp at this; omega⟩
  change #{i : Fin (π.size - 1) | π.complement.perm ⟨i.val + 1, by rw [size_complement]; omega⟩ <
      π.complement.perm ⟨i.val, by rw [size_complement]; omega⟩} + _ = _
  rw [h, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- Reverse-complement preserves descent count. -/
@[simp, grind =] theorem des_revComplement (π : PatternPerm) : π.revComplement.des = π.des := by
  have h1 := des_complement π.reverse; have h2 := des_reverse π
  rw [← revComplement_def, size_reverse] at h1; omega

/-- Reversal complements inverse descents: `πʳ.ides + π.ides = |π| - 1`. -/
theorem ides_reverse (π : PatternPerm) : π.reverse.ides + π.ides = π.size - 1 := by
  rw [ides_eq_des_inv, inv_reverse, ides_eq_des_inv]; exact des_complement π.inv

/-- Complement complements inverse descents: `πᶜ.ides + π.ides = |π| - 1`. -/
theorem ides_complement (π : PatternPerm) : π.complement.ides + π.ides = π.size - 1 := by
  rw [ides_eq_des_inv, inv_complement, ides_eq_des_inv]; exact des_reverse π.inv

/-- Reverse-complement preserves inverse descent count. -/
@[simp, grind =] theorem ides_revComplement (π : PatternPerm) : π.revComplement.ides = π.ides := by
  have h1 := ides_complement π.reverse; have h2 := ides_reverse π
  rw [← revComplement_def, size_reverse] at h1; omega

@[simp, grind =] theorem des_increasingPerm (n : ℕ) (hn : 0 < n) :
    (increasingPerm n hn).des = 0 := Equiv.Perm.descentCount_perm_one n

@[simp, grind =] theorem ides_increasingPerm (n : ℕ) (hn : 0 < n) :
    (increasingPerm n hn).ides = 0 := Equiv.Perm.descentCount_perm_one n

@[simp, grind =] theorem des_decreasingPerm (n : ℕ) (hn : 0 < n) :
    (decreasingPerm n hn).des = n - 1 := by
  have h := des_reverse (increasingPerm n hn)
  rw [reverse_increasingPerm, des_increasingPerm, size_increasingPerm, add_zero] at h; exact h

@[simp, grind =] theorem ides_decreasingPerm (n : ℕ) (hn : 0 < n) :
    (decreasingPerm n hn).ides = n - 1 := by
  rw [ides_eq_des_inv, inv_decreasingPerm, des_decreasingPerm]

@[simp, grind =] theorem des_perm1 : perm1.des = 0 := des_increasingPerm 1 (by decide)

@[simp, grind =] theorem ides_perm1 : perm1.ides = 0 := ides_increasingPerm 1 (by decide)

@[simp, grind =] theorem des_perm12 : perm12.des = 0 := des_increasingPerm 2 (by decide)

@[simp, grind =] theorem ides_perm12 : perm12.ides = 0 := ides_increasingPerm 2 (by decide)

@[simp, grind =] theorem des_perm21 : perm21.des = 1 := des_decreasingPerm 2 (by decide)

@[simp, grind =] theorem ides_perm21 : perm21.ides = 1 := ides_decreasingPerm 2 (by decide)

@[simp, grind =] theorem des_perm123 : perm123.des = 0 := des_increasingPerm 3 (by decide)

@[simp, grind =] theorem ides_perm123 : perm123.ides = 0 := ides_increasingPerm 3 (by decide)

@[simp, grind =] theorem des_perm321 : perm321.des = 2 := des_decreasingPerm 3 (by decide)

@[simp, grind =] theorem ides_perm321 : perm321.ides = 2 := ides_decreasingPerm 3 (by decide)

private lemma exists_descent_between {π : PatternPerm} {a b : Fin π.size} (hab : a < b)
    (hval : π.perm b < π.perm a) : ∃ k ∈ π.descentSet, a ≤ k ∧ k < b := by
  by_contra hnone; push Not at hnone
  have hmono : ∀ d : ℕ, ∀ hd : a.val + d ≤ b.val, π.perm a ≤ π.perm ⟨a.val + d, by omega⟩ := by
    intro d; induction d with
    | zero => exact fun _ ↦ le_rfl
    | succ d ih =>
      intro hd
      have hnd : (⟨a.val + d, by omega⟩ : Fin π.size) ∉ π.descentSet := fun hm ↦
        not_lt_of_ge (hnone _ hm (Fin.le_def.mpr (by dsimp; omega)))
          (Fin.lt_def.mpr (by dsimp; omega))
      rw [descentSet_def, Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff] at hnd
      push Not at hnd; exact (ih (by omega)).trans (hnd (by have := b.isLt; dsimp; omega))
  have hbeq : (⟨a.val + (b.val - a.val), by have := b.isLt; omega⟩ : Fin π.size) = b :=
    Fin.ext (by dsimp; have : a.val < b.val := hab; omega)
  exact not_lt_of_ge (hbeq ▸ hmono (b.val - a.val) (by have : a.val < b.val := hab; omega)) hval

/-- Descent count is monotone under pattern containment: if `σ ≤ π`, then `σ.des ≤ π.des`. -/
theorem des_le_of_le {σ π : PatternPerm} (h : σ ≤ π) : σ.des ≤ π.des := by
  classical
  obtain ⟨f⟩ := h
  have hlt_of : ∀ {i}, i ∈ σ.descentSet → i.val + 1 < σ.size := fun hi ↦
    ((Equiv.Perm.mem_descentSet_iff σ.perm _).mp hi).1
  have hex : ∀ i (hi : i ∈ σ.descentSet),
      ∃ k ∈ π.descentSet, f i ≤ k ∧ k < f ⟨i.val + 1, hlt_of hi⟩ := fun i hi ↦
    exists_descent_between (f.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self i.val)))
      ((f.perm_apply_lt_iff _ _).mpr ((Equiv.Perm.mem_descentSet_iff σ.perm i).mp hi).2)
  let g (i : Fin σ.size) : Fin π.size :=
    if hi : i ∈ σ.descentSet then (hex i hi).choose else ⟨0, π.size_pos⟩
  have hgs : ∀ i (hi : i ∈ σ.descentSet),
      g i ∈ π.descentSet ∧ f i ≤ g i ∧ g i < f ⟨i.val + 1, hlt_of hi⟩ := fun i hi ↦ by
    simpa [g, dite_eq_left hi] using (hex i hi).choose_spec
  refine Finset.card_le_card_of_injOn g (fun i hi ↦ (hgs i hi).1) fun i₁ hi₁ i₂ hi₂ heq ↦ ?_
  by_contra hne
  have hcontra : ∀ {x y}, x ∈ σ.descentSet → y ∈ σ.descentSet → x < y → g x = g y → False :=
    fun hx hy hlt hxy ↦ not_lt_of_ge
      ((f.toOrderEmbedding.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hlt))).trans (hgs _ hy).2.1)
      (hxy ▸ (hgs _ hx).2.2)
  exact (lt_or_gt_of_ne hne).elim (fun h ↦ hcontra hi₁ hi₂ h heq)
    (fun h ↦ hcontra hi₂ hi₁ h heq.symm)

/-- Inverse descent count is monotone under pattern containment: `σ ≤ π → σ.ides ≤ π.ides`. -/
theorem ides_le_of_le {σ π : PatternPerm} (h : σ ≤ π) : σ.ides ≤ π.ides :=
  des_le_of_le (invOrderIso.monotone h)

/-- A permutation has zero descents iff it is the increasing permutation of its size. -/
theorem des_eq_zero_iff_eq_increasingPerm (π : PatternPerm) :
    π.des = 0 ↔ π = increasingPerm π.size π.size_pos := by
  constructor
  · intro h0
    have hsm : StrictMono π.perm := fun a b hab ↦ by
      by_contra hge
      obtain ⟨k, hk, _, _⟩ := exists_descent_between hab
        (lt_of_le_of_ne (not_lt.mp hge) fun h ↦ hab.ne' (π.perm.injective h))
      exact Finset.notMem_empty k (Finset.card_eq_zero.mp (show π.descentSet.card = 0 from h0) ▸ hk)
    exact eq_of_size_eq rfl fun i ↦ congrArg Fin.val (congrFun hsm.eq_id i)
  · intro h; conv_lhs => rw [h]; exact des_increasingPerm π.size π.size_pos

/-- A permutation has zero inverse descents iff it is the increasing permutation of its size. -/
theorem ides_eq_zero_iff_eq_increasingPerm (π : PatternPerm) :
    π.ides = 0 ↔ π = increasingPerm π.size π.size_pos := by
  rw [ides_eq_des_inv, des_eq_zero_iff_eq_increasingPerm]
  exact ⟨fun h ↦ by simpa [inv_increasingPerm] using congrArg inv h,
    fun h ↦ by simpa [inv_increasingPerm] using congrArg inv h⟩

/-- Construct a `PatternEmbedding perm21 π` from an inversion `(i, j)` of `π`. -/
def perm21EmbeddingOfLt {π : PatternPerm} {i j : Fin π.size} (hij : i < j)
    (hval : π.perm j < π.perm i) : PatternEmbedding perm21 π where
  toOrderEmbedding := OrderEmbedding.ofStrictMono (fun k : Fin 2 ↦ if k = 0 then i else j)
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all)
  orderIso_values a b := by
    have hanti : StrictAnti (fun k : Fin 2 ↦ π.perm (if k = 0 then i else j)) := fun x y hxy ↦ by
      fin_cases x <;> fin_cases y <;> simp_all
    let a' : Fin 2 := a; let b' : Fin 2 := b
    exact (hanti.lt_iff_gt (a := a') (b := b')).trans (Fin.rev_lt_rev (i := a') (j := b')).symm

/-- A permutation has a positive descent count iff it contains `perm21`. -/
theorem des_pos_iff_perm21_le (π : PatternPerm) : 0 < π.des ↔ perm21 ≤ π := by
  constructor
  · intro hpos
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < π.descentSet.card from hpos)
    obtain ⟨_, hval⟩ := (Equiv.Perm.mem_descentSet_iff π.perm i).mp hi
    exact ⟨perm21EmbeddingOfLt (Fin.lt_def.mpr (Nat.lt_succ_self i.val)) hval⟩
  · intro hle; have := des_le_of_le hle; rw [des_perm21] at this; omega

/-- A permutation has a positive inverse descent count iff it contains `perm21`. -/
theorem ides_pos_iff_perm21_le (π : PatternPerm) : 0 < π.ides ↔ perm21 ≤ π := by
  rw [ides_eq_des_inv, des_pos_iff_perm21_le]
  simpa [inv_perm21] using invOrderIso.le_iff_le (x := perm21) (y := π)

/-- Inversion distributes over direct sum: `(σ ⊕ τ)⁻¹ = σ⁻¹ ⊕ τ⁻¹`. -/
theorem inv_directSum (σ τ : PatternPerm) : (σ.directSum τ).inv = σ.inv.directSum τ.inv := by
  refine eq_of_size_eq rfl fun x ↦ ?_
  refine Fin.addCases (m := σ.size) (n := τ.size) (fun i ↦ ?_) (fun j ↦ ?_) x
  · have h := perm_directSum_castAdd σ τ (σ.perm.symm i)
    rw [Equiv.apply_symm_apply] at h
    exact congrArg Fin.val ((Equiv.symm_apply_eq _).mpr h.symm |>.trans
      (perm_directSum_castAdd σ.inv τ.inv i).symm)
  · have h := perm_directSum_natAdd σ τ (τ.perm.symm j)
    rw [Equiv.apply_symm_apply] at h
    exact congrArg Fin.val ((Equiv.symm_apply_eq _).mpr h.symm |>.trans
      (perm_directSum_natAdd σ.inv τ.inv j).symm)

/-- Direct sum is additive on descent count: `des(σ ⊕ τ) = des(σ) + des(τ)`. -/
@[simp, grind =] theorem des_directSum (σ τ : PatternPerm) :
    (σ.directSum τ).des = σ.des + τ.des := by
  rw [des_eq_card_descentSet, des_eq_card_descentSet, des_eq_card_descentSet,
    ← Finset.card_filter_add_card_filter_not (fun x ↦ x.val < σ.size)]
  congr 1 <;> symm
  · refine Finset.card_bij (fun (i : Fin σ.size) _ ↦ (⟨i.val, by rw [size_directSum]; omega⟩ :
        Fin (σ.directSum τ).size)) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)) (fun x hx ↦ ?_)
    · obtain ⟨hi1, hlt⟩ := (Equiv.Perm.mem_descentSet_iff σ.perm i).mp hi
      refine Finset.mem_filter.mpr ⟨(Equiv.Perm.mem_descentSet_iff _ _).mpr ⟨by dsimp; omega,
        Fin.lt_def.mpr ?_⟩, i.isLt⟩
      rw [val_perm_directSum, val_perm_directSum, dite_eq_left hi1, dite_eq_left i.isLt]; exact hlt
    · obtain ⟨hxd, hxlt⟩ := Finset.mem_filter.mp hx
      obtain ⟨hx1, hlt⟩ := (Equiv.Perm.mem_descentSet_iff _ x).mp hxd
      change ((σ.directSum τ).perm ⟨x.val + 1, hx1⟩).val < ((σ.directSum τ).perm x).val at hlt
      rw [val_perm_directSum, val_perm_directSum, dite_eq_left hxlt] at hlt
      have h1 : x.val + 1 < σ.size := by
        by_contra hge; rw [dite_eq_right hge] at hlt; have := (σ.perm ⟨x.val, hxlt⟩).isLt; omega
      rw [dite_eq_left h1] at hlt
      exact ⟨⟨x.val, hxlt⟩, (Equiv.Perm.mem_descentSet_iff σ.perm _).mpr ⟨h1, hlt⟩, Fin.ext rfl⟩
  · refine Finset.card_bij (fun (j : Fin τ.size) _ ↦ (⟨σ.size + j.val,
        by rw [size_directSum]; omega⟩ : Fin (σ.directSum τ).size)) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun x hx ↦ ?_)
    · obtain ⟨hj1, hlt⟩ := (Equiv.Perm.mem_descentSet_iff τ.perm j).mp hj
      refine Finset.mem_filter.mpr ⟨(Equiv.Perm.mem_descentSet_iff _ _).mpr ⟨by dsimp; omega,
        Fin.lt_def.mpr ?_⟩, by dsimp; omega⟩
      rw [val_perm_directSum, val_perm_directSum, dite_eq_right (by dsimp; omega),
        dite_eq_right (by dsimp; omega)]
      rw [show (⟨σ.size + j.val + 1 - σ.size, by omega⟩ : Fin τ.size) = ⟨j.val + 1, hj1⟩ from
          Fin.ext (by dsimp; omega),
        show (⟨σ.size + j.val - σ.size, by omega⟩ : Fin τ.size) = j from Fin.ext (by dsimp; omega)]
      exact Nat.add_lt_add_left hlt σ.size
    · obtain ⟨hxd, hxge⟩ := Finset.mem_filter.mp hx
      obtain ⟨hx1, hlt⟩ := (Equiv.Perm.mem_descentSet_iff _ x).mp hxd
      change ((σ.directSum τ).perm ⟨x.val + 1, hx1⟩).val < ((σ.directSum τ).perm x).val at hlt
      rw [val_perm_directSum, val_perm_directSum, dite_eq_right (by dsimp; omega),
        dite_eq_right hxge] at hlt
      have hxτ : x.val - σ.size + 1 < τ.size := by simp only [size_directSum] at hx1; omega
      refine ⟨⟨x.val - σ.size, by omega⟩, (Equiv.Perm.mem_descentSet_iff τ.perm _).mpr
        ⟨hxτ, Fin.lt_def.mpr ?_⟩, Fin.ext (by dsimp; omega)⟩
      have hc : (⟨x.val + 1 - σ.size, by simp only [size_directSum] at hx1; omega⟩ :
          Fin τ.size) = ⟨x.val - σ.size + 1, hxτ⟩ := Fin.ext (by dsimp; omega)
      rw [hc] at hlt; dsimp; omega

/-- Direct sum is additive on inverse descent count: `ides(σ ⊕ τ) = ides(σ) + ides(τ)`. -/
@[simp, grind =] theorem ides_directSum (σ τ : PatternPerm) :
    (σ.directSum τ).ides = σ.ides + τ.ides := by
  rw [ides_eq_des_inv, inv_directSum, des_directSum]; rfl

/-- Appending a top element preserves descent count. -/
@[simp, grind =] theorem des_appendTop (π : PatternPerm) : π.appendTop.des = π.des := by
  rw [← directSum_perm1_eq_appendTop, des_directSum, des_perm1, add_zero]

/-- Appending a top element preserves inverse descent count. -/
@[simp, grind =] theorem ides_appendTop (π : PatternPerm) : π.appendTop.ides = π.ides := by
  rw [← directSum_perm1_eq_appendTop, ides_directSum, ides_perm1, add_zero]

end Descents

/-! ### 3. Inversions and `321`-avoidance -/

section InversionsAnd321

/-- Canonical bijection between embeddings of `perm21` into `π` and inversions of `π.perm`. -/
def perm21EmbeddingEquiv (π : PatternPerm) :
    PatternEmbedding perm21 π ≃
      {p : Fin π.size × Fin π.size // p ∈ Finset.univ.inversions π.perm} where
  toFun f :=
    ⟨(f ⟨0, by decide⟩, f ⟨1, by decide⟩), Finset.mem_inversions.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _, f.strictMono (by decide),
        (f.perm_apply_lt_iff ⟨1, by decide⟩ ⟨0, by decide⟩).mpr (by decide)⟩⟩
  invFun p :=
    have hp := Finset.mem_inversions.mp p.property
    perm21EmbeddingOfLt hp.2.2.1 hp.2.2.2
  left_inv f := PatternEmbedding.ext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := Subtype.ext (Prod.ext rfl rfl)

/-- The number of embeddings of `perm21` into `π` equals the inversion count of `π.perm`. -/
theorem embeddingCount_perm21_eq_card_inversions (π : PatternPerm) :
    embeddingCount perm21 π = #(Finset.univ.inversions π.perm) := by
  rw [embeddingCount_eq_card, Fintype.card_congr (perm21EmbeddingEquiv π), Fintype.card_coe]

/-- Explicit characterization of `321`-avoidance: no triple `i < j < k` has
`π(k) < π(j) < π(i)`. -/
theorem avoids_perm321_iff (π : PatternPerm) :
    π.Avoids perm321 ↔
      ∀ i j k : Fin π.size, i < j → j < k → ¬ (π.perm k < π.perm j ∧ π.perm j < π.perm i) := by
  rw [avoids_iff, le_iff_nonempty_embedding]
  constructor
  · intro h i j k hij hjk ⟨hkj, hji⟩
    let pos : Fin 3 → Fin π.size := fun t ↦ if t = 0 then i else if t = 1 then j else k
    have hsm : StrictMono pos := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [pos, hij.trans hjk]
    have hanti : StrictAnti (fun t : Fin 3 ↦ π.perm (pos t)) := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [pos, hkj.trans hji]
    refine h ⟨⟨OrderEmbedding.ofStrictMono pos hsm, fun a b ↦ ?_⟩⟩
    let a' : Fin 3 := a; let b' : Fin 3 := b
    exact (hanti.lt_iff_gt (a := a') (b := b')).trans (Fin.rev_lt_rev (i := a') (j := b')).symm
  · rintro h ⟨f⟩
    exact h (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) (f ⟨2, by decide⟩)
      (f.strictMono (by decide)) (f.strictMono (by decide))
      ⟨(f.perm_apply_lt_iff ⟨2, by decide⟩ ⟨1, by decide⟩).mpr (by decide),
       (f.perm_apply_lt_iff ⟨1, by decide⟩ ⟨0, by decide⟩).mpr (by decide)⟩

/-- Every permutation with at most one inverse descent avoids `321`. -/
theorem avoids_perm321_of_ides_le_one {π : PatternPerm} (h : π.ides ≤ 1) : π.Avoids perm321 := by
  rw [avoids_iff]; intro hle; have := ides_le_of_le hle; rw [ides_perm321] at this; omega

/-- Reverse-complement preserves `321`-avoidance. -/
theorem avoids_perm321_revComplement (π : PatternPerm) :
    π.revComplement.Avoids perm321 ↔ π.Avoids perm321 := by
  simpa only [avoids_iff, revComplementOrderIso_apply,
    show perm321.revComplement = perm321 from revComplement_decreasingPerm 3 (by decide)] using
    (revComplementOrderIso.le_iff_le (x := perm321) (y := π)).not

/-- Inversion preserves `321`-avoidance. -/
theorem avoids_perm321_inv (π : PatternPerm) : π.inv.Avoids perm321 ↔ π.Avoids perm321 := by
  simpa only [avoids_iff, invOrderIso_apply,
    show perm321.inv = perm321 from inv_decreasingPerm 3 (by decide)] using
    (invOrderIso.le_iff_le (x := perm321) (y := π)).not

/-- Appending a top element preserves `321`-avoidance. -/
theorem avoids_perm321_appendTop (π : PatternPerm) :
    π.appendTop.Avoids perm321 ↔ π.Avoids perm321 := by
  simp only [avoids_iff, le_appendTop_iff, not_or]
  refine ⟨And.left, fun h ↦ ⟨h, fun ⟨τ, heq, _⟩ ↦ ?_⟩⟩
  have hsz : τ.size + 1 = 3 := congrArg size heq.symm
  have hlast := (ext_iff.mp heq).2 ⟨2, by decide⟩
  rw [show (⟨2, by decide⟩ : Fin perm321.size).cast (congrArg size heq) = Fin.last τ.size from
    Fin.ext (by change 2 = τ.size; omega), perm_appendTop_last, Fin.val_last] at hlast
  change 0 = τ.size at hlast; omega

end InversionsAnd321

/-! ### 4. One-inverse-descent (`ides = 1`) decomposition and binary word encoding -/

section IdesOne

/-- For `π` with `π.ides = 1`, the unique value index `v < |π| - 1` with `π⁻¹(v + 1) < π⁻¹(v)`. -/
def idesOneSplit (π : PatternPerm) (h : π.ides = 1) : ℕ :=
  (π.invDescentSet.min' (Finset.card_pos.mp (by rw [← ides_eq_card_invDescentSet, h]; omega))).val

private lemma idesOneSplit_isDescent (π : PatternPerm) (h : π.ides = 1) :
    Equiv.Perm.IsDescentAt π.perm.symm (π.invDescentSet.min'
      (Finset.card_pos.mp (by rw [← ides_eq_card_invDescentSet, h]; omega))) :=
  (Equiv.Perm.mem_descentSet_iff π.perm.symm _).mp (Finset.min'_mem _ _)

/-- The split index `π.idesOneSplit h` satisfies `π.idesOneSplit h + 1 < π.size`. -/
theorem idesOneSplit_lt (π : PatternPerm) (h : π.ides = 1) : π.idesOneSplit h + 1 < π.size :=
  (idesOneSplit_isDescent π h).1

/-- At the split index `v = π.idesOneSplit h`, we have `π⁻¹(v + 1) < π⁻¹(v)`. -/
theorem perm_symm_idesOneSplit_succ_lt (π : PatternPerm) (h : π.ides = 1) :
    π.perm.symm ⟨π.idesOneSplit h + 1, π.idesOneSplit_lt h⟩ <
      π.perm.symm ⟨π.idesOneSplit h, by have := π.idesOneSplit_lt h; omega⟩ :=
  (idesOneSplit_isDescent π h).2

/-- When `π.ides = 1`, `π.invDescentSet` is the singleton `{π.idesOneSplit h}`. -/
theorem invDescentSet_eq_singleton (π : PatternPerm) (h : π.ides = 1) :
    π.invDescentSet = {⟨π.idesOneSplit h, by have := π.idesOneSplit_lt h; omega⟩} := by
  have hne : π.invDescentSet.Nonempty :=
    Finset.card_pos.mp (by rw [← ides_eq_card_invDescentSet, h]; omega)
  obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp (show π.invDescentSet.card = 1 from h)
  have hmin : π.invDescentSet.min' hne = v₀ :=
    Finset.mem_singleton.mp (hv₀ ▸ Finset.min'_mem π.invDescentSet hne)
  rw [hv₀]; congr 1; exact Fin.ext (by simp [idesOneSplit, hmin])

/-- Uniqueness of the split index: any `v` with `π⁻¹(v + 1) < π⁻¹(v)` equals `π.idesOneSplit h`. -/
theorem eq_idesOneSplit_of_perm_symm_lt {π : PatternPerm} (h : π.ides = 1) {v : ℕ}
    (hv : v + 1 < π.size) (hlt : π.perm.symm ⟨v + 1, hv⟩ < π.perm.symm ⟨v, by omega⟩) :
    v = π.idesOneSplit h := by
  have hmem : (⟨v, by omega⟩ : Fin π.size) ∈ π.invDescentSet :=
    (Equiv.Perm.mem_descentSet_iff π.perm.symm _).mpr ⟨hv, hlt⟩
  rw [invDescentSet_eq_singleton π h, Finset.mem_singleton] at hmem; exact congrArg Fin.val hmem

/-- Value belonging to the lower increasing run `{0, ..., idesOneSplit}` when `ides = 1`. -/
def IsBottomVal (π : PatternPerm) (h : π.ides = 1) (v : Fin π.size) : Prop :=
  v.val ≤ π.idesOneSplit h

/-- Value belonging to the upper increasing run `{idesOneSplit + 1, ..., n - 1}` when `ides = 1`. -/
def IsTopVal (π : PatternPerm) (h : π.ides = 1) (v : Fin π.size) : Prop :=
  π.idesOneSplit h < v.val

/-- Position whose value lies in the bottom run. -/
def IsBottomPos (π : PatternPerm) (h : π.ides = 1) (i : Fin π.size) : Prop :=
  π.IsBottomVal h (π.perm i)

/-- Position whose value lies in the top run. -/
def IsTopPos (π : PatternPerm) (h : π.ides = 1) (i : Fin π.size) : Prop :=
  π.IsTopVal h (π.perm i)

@[simp, grind =] theorem isBottomVal_iff (π : PatternPerm) (h : π.ides = 1) (v : Fin π.size) :
    π.IsBottomVal h v ↔ v.val ≤ π.idesOneSplit h := Iff.rfl

@[simp, grind =] theorem isTopVal_iff (π : PatternPerm) (h : π.ides = 1) (v : Fin π.size) :
    π.IsTopVal h v ↔ π.idesOneSplit h < v.val := Iff.rfl

@[simp, grind =] theorem isBottomPos_iff (π : PatternPerm) (h : π.ides = 1) (i : Fin π.size) :
    π.IsBottomPos h i ↔ (π.perm i).val ≤ π.idesOneSplit h := Iff.rfl

@[simp, grind =] theorem isTopPos_iff (π : PatternPerm) (h : π.ides = 1) (i : Fin π.size) :
    π.IsTopPos h i ↔ π.idesOneSplit h < (π.perm i).val := Iff.rfl

/-- Decidability of `IsBottomVal`. -/
instance instDecidablePredIsBottomVal (π : PatternPerm) (h : π.ides = 1) :
    DecidablePred (π.IsBottomVal h) := fun v ↦ inferInstanceAs (Decidable (v.val ≤ _))

/-- Decidability of `IsTopVal`. -/
instance instDecidablePredIsTopVal (π : PatternPerm) (h : π.ides = 1) :
    DecidablePred (π.IsTopVal h) := fun v ↦ inferInstanceAs (Decidable (_ < v.val))

/-- Decidability of `IsBottomPos`. -/
instance instDecidablePredIsBottomPos (π : PatternPerm) (h : π.ides = 1) :
    DecidablePred (π.IsBottomPos h) := fun i ↦ inferInstanceAs (Decidable ((π.perm i).val ≤ _))

/-- Decidability of `IsTopPos`. -/
instance instDecidablePredIsTopPos (π : PatternPerm) (h : π.ides = 1) :
    DecidablePred (π.IsTopPos h) := fun i ↦ inferInstanceAs (Decidable (_ < (π.perm i).val))

theorem not_isBottomPos_iff (π : PatternPerm) (h : π.ides = 1) (i : Fin π.size) :
    ¬ π.IsBottomPos h i ↔ π.IsTopPos h i := not_le

theorem not_isTopPos_iff (π : PatternPerm) (h : π.ides = 1) (i : Fin π.size) :
    ¬ π.IsTopPos h i ↔ π.IsBottomPos h i := not_lt

private lemma perm_lt_of_no_split {π : PatternPerm} (h : π.ides = 1) {i j : Fin π.size}
    (hij : i < j) (hno : ∀ w : ℕ, (π.perm j).val ≤ w → w < (π.perm i).val → w ≠ π.idesOneSplit h) :
    π.perm i < π.perm j := by
  by_contra hge
  have huv := lt_of_le_of_ne (not_lt.mp hge) fun heq ↦ hij.ne' (π.perm.injective heq)
  have hstep : ∀ d : ℕ, ∀ hd : (π.perm j).val + d ≤ (π.perm i).val,
      d = 0 ∨ j < π.perm.symm ⟨(π.perm j).val + d, by omega⟩ := by
    intro d; induction d with
    | zero => exact fun _ ↦ Or.inl rfl
    | succ d ih =>
      intro hd; right
      have hlt_s : π.perm.symm ⟨(π.perm j).val + d, by omega⟩ <
          π.perm.symm ⟨(π.perm j).val + d + 1, by omega⟩ := by
        by_contra hge'
        have hgt := lt_of_le_of_ne (not_lt.mp hge') fun heq ↦ by
          have := congrArg Fin.val (π.perm.symm.injective heq); dsimp at this; omega
        exact hno ((π.perm j).val + d) (by omega) (by omega)
          (eq_idesOneSplit_of_perm_symm_lt h (by have := (π.perm i).isLt; omega) hgt)
      rcases ih (by omega) with rfl | hprev
      · simpa using hlt_s
      · exact hprev.trans hlt_s
  have hres := (hstep ((π.perm i).val - (π.perm j).val)
    (by have : (π.perm j).val < (π.perm i).val := huv; omega)).resolve_left
      (by have : (π.perm j).val < (π.perm i).val := huv; omega)
  have heq : (⟨(π.perm j).val + ((π.perm i).val - (π.perm j).val),
      by have := (π.perm i).isLt; omega⟩ : Fin π.size) = π.perm i :=
    Fin.ext (by dsimp; have : (π.perm j).val < (π.perm i).val := huv; omega)
  rw [heq, Equiv.symm_apply_apply] at hres; exact not_lt_of_gt hij hres

/-- Values on bottom positions are strictly increasing (indeed `i < j` with `i` bottom implies
`π(i) < π(j)`). -/
theorem perm_lt_of_isBottomPos {π : PatternPerm} (h : π.ides = 1) {i j : Fin π.size}
    (hi : π.IsBottomPos h i) (hij : i < j) : π.perm i < π.perm j :=
  perm_lt_of_no_split h hij fun _ _ hw _ ↦ by have : (π.perm i).val ≤ π.idesOneSplit h := hi; omega

/-- Values on top positions are strictly increasing (indeed `i < j` with `j` top implies
`π(i) < π(j)`). -/
theorem perm_lt_of_isTopPos {π : PatternPerm} (h : π.ides = 1) {i j : Fin π.size}
    (hj : π.IsTopPos h j) (hij : i < j) : π.perm i < π.perm j :=
  perm_lt_of_no_split h hij fun _ hw _ _ ↦ by have : π.idesOneSplit h < (π.perm j).val := hj; omega

/-- Binary word encoding of a permutation with `π.ides = 1` in `Subword Bool`, recording `false`
at bottom positions and `true` at top positions. -/
def idesOneWord (π : PatternPerm) (h : π.ides = 1) : Subword Bool :=
  toSubword (List.ofFn fun i : Fin π.size ↦ decide (π.IsTopPos h i))

theorem idesOneWord_def (π : PatternPerm) (h : π.ides = 1) :
    π.idesOneWord h = toSubword (List.ofFn fun i : Fin π.size ↦ decide (π.IsTopPos h i)) := rfl

@[simp, grind =] theorem length_idesOneWord (π : PatternPerm) (h : π.ides = 1) :
    (π.idesOneWord h).length = π.size := by simp [idesOneWord]

theorem getElem_ofSubword_idesOneWord (π : PatternPerm) (h : π.ides = 1) (i : Fin π.size) :
    (π.idesOneWord h).ofSubword[i.val]'(by simp) = decide (π.IsTopPos h i) := by simp [idesOneWord]

private lemma card_Iio_filter_eq_pos {π : PatternPerm} (P : Fin π.size → Prop) [DecidablePred P]
    {i : Fin π.size} (hi : P i)
    (hmono : ∀ {a b}, P a → P b → a < b → π.perm a < π.perm b) :
    #{v ∈ Finset.Iio (π.perm i) | P (π.perm.symm v)} = #{j : Fin π.size | j < i ∧ P j} := by
  refine Finset.card_bij (fun v _ ↦ π.perm.symm v) (fun v hv ↦ ?_)
    (fun _ _ _ _ heq ↦ π.perm.symm.injective heq) (fun j hj ↦ ?_)
  · obtain ⟨hv1, hv2⟩ := Finset.mem_filter.mp hv; have hlt := Finset.mem_Iio.mp hv1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hv2⟩
    by_contra hge; rcases (not_lt.mp hge).eq_or_lt with heq | hlt'
    · exact hlt.ne' (by rw [heq, Equiv.apply_symm_apply])
    · exact not_lt_of_gt hlt (by simpa using hmono hi hv2 hlt')
  · obtain ⟨_, hj1, hj2⟩ := Finset.mem_filter.mp hj
    exact ⟨π.perm j, Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr (hmono hj2 hi hj1), by simpa⟩,
      π.perm.symm_apply_apply j⟩

private lemma card_filter_le_split (π : PatternPerm) (h : π.ides = 1) :
    #{v : Fin π.size | v.val ≤ π.idesOneSplit h} = π.idesOneSplit h + 1 := by
  have hlt := π.idesOneSplit_lt h
  rw [← Fintype.card_fin (π.idesOneSplit h + 1), ← Finset.card_univ]; symm
  refine Finset.card_bij (fun (k : Fin (π.idesOneSplit h + 1)) _ ↦ (⟨k.val, by omega⟩ : Fin π.size))
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ k.isLt⟩)
    (fun _ _ _ _ heq ↦ Fin.ext (by simpa [Fin.ext_iff] using heq))
    (fun v hv ↦ ⟨⟨v.val, by have := (Finset.mem_filter.mp hv).2; omega⟩, Finset.mem_univ _, rfl⟩)

private lemma val_perm_of_isBottomPos {π : PatternPerm} (h : π.ides = 1) {i : Fin π.size}
    (hi : π.IsBottomPos h i) :
    (π.perm i).val = #{j : Fin π.size | j < i ∧ π.IsBottomPos h j} := by
  rw [← card_Iio_filter_eq_pos (π.IsBottomPos h) hi
      (fun ha _ hab ↦ perm_lt_of_isBottomPos h ha hab), ← Fin.card_Iio (π.perm i)]
  congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_Iio, isBottomPos_iff,
    Equiv.apply_symm_apply]
  exact ⟨fun hlt ↦ ⟨hlt, (le_of_lt hlt).trans hi⟩, fun h ↦ h.1⟩

private lemma val_perm_of_isTopPos {π : PatternPerm} (h : π.ides = 1) {i : Fin π.size}
    (hi : π.IsTopPos h i) :
    (π.perm i).val =
      (π.idesOneSplit h + 1) + #{j : Fin π.size | j < i ∧ π.IsTopPos h j} := by
  rw [← Fin.card_Iio (π.perm i), ← Finset.card_filter_add_card_filter_not
      (s := Finset.Iio (π.perm i)) (fun v ↦ v.val ≤ π.idesOneSplit h),
    ← card_filter_le_split π h,
    ← card_Iio_filter_eq_pos (π.IsTopPos h) hi (fun _ hb hab ↦ perm_lt_of_isTopPos h hb hab)]
  congr 1
  · congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_Iio, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hv ↦ Fin.lt_def.mpr (lt_of_le_of_lt hv hi)
  · congr 1; ext v; simp only [Finset.mem_filter, isTopPos_iff, Equiv.apply_symm_apply, not_le]

/-- **Injectivity of the binary word encoding**: two permutations with `ides = 1` having the same
binary word `idesOneWord` are equal. -/
theorem idesOneWord_injective {σ τ : PatternPerm} (hσ : σ.ides = 1) (hτ : τ.ides = 1)
    (heq : σ.idesOneWord hσ = τ.idesOneWord hτ) : σ = τ := by
  have hsz : σ.size = τ.size := by simpa only [length_idesOneWord] using congrArg Subword.length heq
  have htop : ∀ i : Fin σ.size, σ.IsTopPos hσ i ↔ τ.IsTopPos hτ (i.cast hsz) := fun i ↦ by
    have hi : (σ.idesOneWord hσ).ofSubword[i.val]'(by simp) =
        (τ.idesOneWord hτ).ofSubword[(i.cast hsz).val]'(by simp [← hsz]) := by
      have hl := congrArg Subword.ofSubword heq; simp only [Fin.val_cast, hl]
    rw [getElem_ofSubword_idesOneWord σ hσ i, getElem_ofSubword_idesOneWord τ hτ (i.cast hsz)] at hi
    exact decide_eq_decide.mp hi
  have hbot : ∀ i : Fin σ.size, σ.IsBottomPos hσ i ↔ τ.IsBottomPos hτ (i.cast hsz) := fun i ↦ by
    rw [← not_isTopPos_iff, ← not_isTopPos_iff, htop i]
  have hcard : ∀ (P : Fin σ.size → Prop) [DecidablePred P] (Q : Fin τ.size → Prop)
      [DecidablePred Q], (∀ i, P i ↔ Q (i.cast hsz)) → #{i | P i} = #{j | Q j} :=
    fun _ _ _ _ hpq ↦ Finset.card_nbij' (·.cast hsz) (·.cast hsz.symm)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpq i).mp (Finset.mem_filter.mp hi).2⟩)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hpq (j.cast hsz.symm)).mpr (by simpa using (Finset.mem_filter.mp hj).2)⟩)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hbc : ∀ (ρ : PatternPerm) (hρ : ρ.ides = 1),
      #{i : Fin ρ.size | ρ.IsBottomPos hρ i} = ρ.idesOneSplit hρ + 1 := fun ρ hρ ↦
    (Finset.card_nbij' ρ.perm ρ.perm.symm
      (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [isBottomPos_iff] using (Finset.mem_filter.mp hv).2⟩)
      (fun _ _ ↦ ρ.perm.symm_apply_apply _) (fun _ _ ↦ ρ.perm.apply_symm_apply _)).trans
      (card_filter_le_split ρ hρ)
  have hsplit : σ.idesOneSplit hσ = τ.idesOneSplit hτ := by
    have hc := hcard (σ.IsBottomPos hσ) (τ.IsBottomPos hτ) hbot
    rw [hbc σ hσ, hbc τ hτ] at hc; omega
  refine eq_of_size_eq hsz fun i ↦ ?_
  by_cases hi : σ.IsTopPos hσ i
  · rw [val_perm_of_isTopPos hσ hi, val_perm_of_isTopPos hτ ((htop i).mp hi), hsplit]
    congr 1; exact hcard _ _ fun j ↦ and_congr (Fin.lt_def.trans Fin.lt_def.symm) (htop j)
  · have hiσ := (not_isTopPos_iff σ hσ i).mp hi
    rw [val_perm_of_isBottomPos hσ hiσ, val_perm_of_isBottomPos hτ ((hbot i).mp hiσ)]
    exact hcard _ _ fun j ↦ and_congr (Fin.lt_def.trans Fin.lt_def.symm) (hbot j)

/-- Reverse-complement reverses the binary word `idesOneWord` and flips every Boolean letter. -/
theorem idesOneWord_revComplement (π : PatternPerm) (h : π.ides = 1) :
    π.revComplement.idesOneWord (by rwa [ides_revComplement]) =
      toSubword ((π.idesOneWord h).ofSubword.reverse.map (! ·)) := by
  have hrc : π.revComplement.ides = 1 := by rwa [ides_revComplement]
  have hlt := π.idesOneSplit_lt h
  have hsymm_rc : ∀ v : Fin π.revComplement.size,
      (π.revComplement.perm.symm v).val =
        ((π.perm.symm (v.cast (size_revComplement π)).rev).rev).val := fun v ↦
    congrArg Fin.val (π.revComplement.perm.symm_apply_eq.mpr (Fin.ext (by
      change v.val = ((π.perm (π.perm.symm (v.cast (size_revComplement π)).rev).rev.rev).rev).val
      simp only [Fin.rev_rev, Equiv.apply_symm_apply]; rfl)))
  have hsplit_rc : π.revComplement.idesOneSplit hrc = π.size - 2 - π.idesOneSplit h := by
    symm; refine eq_idesOneSplit_of_perm_symm_lt hrc (by simp only [size_revComplement]; omega) ?_
    rw [Fin.lt_def, hsymm_rc, hsymm_rc, ← Fin.lt_def, Fin.rev_lt_rev]
    convert perm_symm_idesOneSplit_succ_lt π h using 2 <;>
      exact Fin.ext (by simp [Fin.val_rev]; omega)
  apply Subword.ofSubword_inj.mp; refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  have hk_lt : k < π.size := by simpa using hk₁
  have hiff : π.revComplement.IsTopPos hrc ⟨k, hk_lt⟩ ↔
      ¬ π.IsTopPos h (⟨k, hk_lt⟩ : Fin π.size).rev := by
    rw [isTopPos_iff, isTopPos_iff, hsplit_rc, not_lt]
    change π.size - 2 - π.idesOneSplit h < ((π.perm (⟨k, hk_lt⟩ : Fin π.size).rev).rev).val ↔ _
    rw [Fin.val_rev]; have := (π.perm (⟨k, hk_lt⟩ : Fin π.size).rev).isLt; omega
  rw [getElem_ofSubword_idesOneWord π.revComplement hrc ⟨k, hk_lt⟩, decide_eq_decide.mpr hiff,
    decide_not]
  simp only [Subword.ofSubword_toSubword, List.getElem_map, List.getElem_reverse]
  have hidx : (π.idesOneWord h).ofSubword.length - 1 - k = (⟨k, hk_lt⟩ : Fin π.size).rev.val := by
    simp [Fin.val_rev]; omega
  simp_rw [hidx]; exact (congrArg (! ·)
    (getElem_ofSubword_idesOneWord π h (⟨k, hk_lt⟩ : Fin π.size).rev)).symm

end IdesOne

/-! ### 5. Adjacencies and adjacency-free permutations -/

section Adjacencies

/-- Ascending adjacency at position `i`: `π(i + 1) = π(i) + 1`. -/
def IsAscAdjacencyAt (π : PatternPerm) (i : Fin (π.size - 1)) : Prop :=
  (π.perm ⟨i.val + 1, by omega⟩).val = (π.perm ⟨i.val, by omega⟩).val + 1

/-- Descending adjacency at position `i`: `π(i) = π(i + 1) + 1`. -/
def IsDescAdjacencyAt (π : PatternPerm) (i : Fin (π.size - 1)) : Prop :=
  (π.perm ⟨i.val, by omega⟩).val = (π.perm ⟨i.val + 1, by omega⟩).val + 1

/-- Adjacency (ascending or descending) at position `i`. -/
def IsAdjacencyAt (π : PatternPerm) (i : Fin (π.size - 1)) : Prop :=
  π.IsAscAdjacencyAt i ∨ π.IsDescAdjacencyAt i

/-- A permutation is adjacency-free when it has no ascending or descending adjacency. -/
def IsAdjacencyFree (π : PatternPerm) : Prop :=
  ∀ i : Fin (π.size - 1), ¬ π.IsAdjacencyAt i

@[simp, grind =] theorem isAscAdjacencyAt_iff (π : PatternPerm) (i : Fin (π.size - 1)) :
    π.IsAscAdjacencyAt i ↔
      (π.perm ⟨i.val + 1, by omega⟩).val = (π.perm ⟨i.val, by omega⟩).val + 1 := Iff.rfl

@[simp, grind =] theorem isDescAdjacencyAt_iff (π : PatternPerm) (i : Fin (π.size - 1)) :
    π.IsDescAdjacencyAt i ↔
      (π.perm ⟨i.val, by omega⟩).val = (π.perm ⟨i.val + 1, by omega⟩).val + 1 := Iff.rfl

@[simp, grind =] theorem isAdjacencyAt_iff (π : PatternPerm) (i : Fin (π.size - 1)) :
    π.IsAdjacencyAt i ↔ π.IsAscAdjacencyAt i ∨ π.IsDescAdjacencyAt i := Iff.rfl

theorem isAdjacencyFree_iff (π : PatternPerm) :
    π.IsAdjacencyFree ↔ ∀ i : Fin (π.size - 1), ¬ π.IsAdjacencyAt i := Iff.rfl

/-- Decidability of `IsAscAdjacencyAt`. -/
instance instDecidablePredIsAscAdjacencyAt (π : PatternPerm) :
    DecidablePred π.IsAscAdjacencyAt := fun _ ↦ inferInstanceAs (Decidable (_ = _ + 1))

/-- Decidability of `IsDescAdjacencyAt`. -/
instance instDecidablePredIsDescAdjacencyAt (π : PatternPerm) :
    DecidablePred π.IsDescAdjacencyAt := fun _ ↦ inferInstanceAs (Decidable (_ = _ + 1))

/-- Decidability of `IsAdjacencyAt`. -/
instance instDecidablePredIsAdjacencyAt (π : PatternPerm) :
    DecidablePred π.IsAdjacencyAt := fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- Decidability of `IsAdjacencyFree`. -/
instance instDecidablePredIsAdjacencyFree : DecidablePred IsAdjacencyFree :=
  fun π ↦ inferInstanceAs (Decidable (∀ i : Fin (π.size - 1), ¬ π.IsAdjacencyAt i))

private lemma isAdjacencyFree_iff_nat (π : PatternPerm) :
    π.IsAdjacencyFree ↔ ∀ (i : ℕ) (h : i + 1 < π.size),
      (π.perm ⟨i + 1, h⟩).val ≠ (π.perm ⟨i, by omega⟩).val + 1 ∧
        (π.perm ⟨i, by omega⟩).val ≠ (π.perm ⟨i + 1, h⟩).val + 1 :=
  ⟨fun hf i h ↦ not_or.mp (hf ⟨i, by omega⟩),
   fun hf i h ↦ (not_or.mpr (hf i.val (by have := i.isLt; have := π.size_pos; omega))) h⟩

/-- Reversal preserves adjacency-freeness. -/
theorem isAdjacencyFree_reverse (π : PatternPerm) :
    π.reverse.IsAdjacencyFree ↔ π.IsAdjacencyFree := by
  have himp : ∀ σ : PatternPerm, σ.IsAdjacencyFree → σ.reverse.IsAdjacencyFree := fun σ hσ ↦ by
    rw [isAdjacencyFree_iff_nat] at hσ ⊢; intro i hi; have hi' : i + 1 < σ.size := hi
    have h := hσ (σ.size - 2 - i) (by omega)
    change (σ.perm (⟨i + 1, hi'⟩ : Fin σ.size).rev).val ≠
        (σ.perm (⟨i, by omega⟩ : Fin σ.size).rev).val + 1 ∧
      (σ.perm (⟨i, by omega⟩ : Fin σ.size).rev).val ≠
        (σ.perm (⟨i + 1, hi'⟩ : Fin σ.size).rev).val + 1
    rw [show (⟨i, by omega⟩ : Fin σ.size).rev = ⟨σ.size - 2 - i + 1, by omega⟩ from
        Fin.ext (by simp [Fin.val_rev]; omega),
      show (⟨i + 1, hi'⟩ : Fin σ.size).rev = ⟨σ.size - 2 - i, by omega⟩ from
        Fin.ext (by simp [Fin.val_rev]; omega)]
    exact ⟨h.2, h.1⟩
  exact ⟨fun h ↦ π.reverse_reverse ▸ himp π.reverse h, himp π⟩

/-- Complement preserves adjacency-freeness. -/
theorem isAdjacencyFree_complement (π : PatternPerm) :
    π.complement.IsAdjacencyFree ↔ π.IsAdjacencyFree := by
  have himp : ∀ σ : PatternPerm, σ.IsAdjacencyFree → σ.complement.IsAdjacencyFree := fun σ hσ ↦ by
    rw [isAdjacencyFree_iff_nat] at hσ ⊢; intro i hi; have hi' : i + 1 < σ.size := hi
    have := hσ i hi'; have := (σ.perm ⟨i, by omega⟩).isLt; have := (σ.perm ⟨i + 1, hi'⟩).isLt
    change ((σ.perm ⟨i + 1, hi'⟩).rev).val ≠ ((σ.perm ⟨i, by omega⟩).rev).val + 1 ∧
      ((σ.perm ⟨i, by omega⟩).rev).val ≠ ((σ.perm ⟨i + 1, hi'⟩).rev).val + 1
    rw [Fin.val_rev, Fin.val_rev]; omega
  exact ⟨fun h ↦ π.complement_complement ▸ himp π.complement h, himp π⟩

/-- Reverse-complement preserves adjacency-freeness. -/
theorem isAdjacencyFree_revComplement (π : PatternPerm) :
    π.revComplement.IsAdjacencyFree ↔ π.IsAdjacencyFree := by
  rw [revComplement_def, isAdjacencyFree_complement, isAdjacencyFree_reverse]

/-- Inversion preserves adjacency-freeness. -/
theorem isAdjacencyFree_inv (π : PatternPerm) :
    π.inv.IsAdjacencyFree ↔ π.IsAdjacencyFree := by
  have himp : ∀ σ : PatternPerm, σ.IsAdjacencyFree → σ.inv.IsAdjacencyFree := fun σ hσ ↦ by
    rw [isAdjacencyFree_iff_nat] at hσ ⊢; intro v hv; have hv' : v + 1 < σ.size := hv
    have hstep : ∀ {a b : Fin σ.size}, (σ.perm.symm b).val = (σ.perm.symm a).val + 1 →
        b.val ≠ a.val + 1 ∧ a.val ≠ b.val + 1 := fun {a b} heq ↦ by
      have hi : (σ.perm.symm a).val + 1 < σ.size := by have := (σ.perm.symm b).isLt; omega
      simpa [show (⟨(σ.perm.symm a).val, by omega⟩ : Fin σ.size) = σ.perm.symm a from rfl,
        show (⟨(σ.perm.symm a).val + 1, hi⟩ : Fin σ.size) = σ.perm.symm b from Fin.ext heq.symm]
        using hσ (σ.perm.symm a).val hi
    change (σ.perm.symm ⟨v + 1, hv'⟩).val ≠ (σ.perm.symm ⟨v, by omega⟩).val + 1 ∧
      (σ.perm.symm ⟨v, by omega⟩).val ≠ (σ.perm.symm ⟨v + 1, hv'⟩).val + 1
    exact ⟨fun heq ↦ (hstep heq).1 rfl, fun heq ↦ (hstep heq).2 rfl⟩
  exact ⟨fun h ↦ π.inv_inv ▸ himp π.inv h, himp π⟩

end Adjacencies

/-! ### 6. Möbius function properties and general chain upper bounds -/

section Mobius

/-- Reversal leaves the incidence-algebra Möbius function invariant. -/
theorem mu_reverse {𝕜 : Type*} [Ring 𝕜] (σ π : PatternPerm) :
    IncidenceAlgebra.mu 𝕜 σ.reverse π.reverse = IncidenceAlgebra.mu 𝕜 σ π :=
  reverseOrderIso.mu_map σ π

/-- Complement leaves the incidence-algebra Möbius function invariant. -/
theorem mu_complement {𝕜 : Type*} [Ring 𝕜] (σ π : PatternPerm) :
    IncidenceAlgebra.mu 𝕜 σ.complement π.complement = IncidenceAlgebra.mu 𝕜 σ π :=
  complementOrderIso.mu_map σ π

/-- Reverse-complement leaves the incidence-algebra Möbius function invariant. -/
theorem mu_revComplement {𝕜 : Type*} [Ring 𝕜] (σ π : PatternPerm) :
    IncidenceAlgebra.mu 𝕜 σ.revComplement π.revComplement = IncidenceAlgebra.mu 𝕜 σ π :=
  revComplementOrderIso.mu_map σ π

/-- Inversion leaves the incidence-algebra Möbius function invariant. -/
theorem mu_inv {𝕜 : Type*} [Ring 𝕜] (σ π : PatternPerm) :
    IncidenceAlgebra.mu 𝕜 σ.inv π.inv = IncidenceAlgebra.mu 𝕜 σ π :=
  invOrderIso.mu_map σ π

/-- A permutation is not of the form `ρ.appendTop` iff either `π = perm1` or `π` does not fix its
maximum index. -/
theorem not_exists_appendTop_iff (π : PatternPerm) :
    (∀ ρ : PatternPerm, π ≠ ρ.appendTop) ↔
      π = perm1 ∨
        π.perm ⟨π.size - 1, by have := π.size_pos; omega⟩ ≠
          ⟨π.size - 1, by have := π.size_pos; omega⟩ := by
  refine ⟨fun h ↦ if hsz : π.size = 1 then Or.inl (eq_perm1_of_size_eq_one hsz) else
      Or.inr fun hfix ↦ h (π.dropTop (by have := π.size_pos; omega) hfix)
        (appendTop_dropTop π (by have := π.size_pos; omega) hfix).symm, ?_⟩
  rintro (rfl | hne) ρ hρ
  · have := congrArg size hρ; change 1 = ρ.size + 1 at this; have := ρ.size_pos; omega
  · subst hρ; exact hne (perm_appendTop_last ρ)

private lemma sum_Icc_appendTop_split (ρ : PatternPerm)
    [DecidablePred fun τ : PatternPerm ↦ ∀ ν : PatternPerm, τ ≠ ν.appendTop]
    [DecidablePred fun τ : PatternPerm ↦ ∃ ν : PatternPerm, τ = ν.appendTop.appendTop] :
    ∑ σ ∈ (Finset.Icc perm1 ρ).filter (fun τ ↦ ∀ ν : PatternPerm, τ ≠ ν.appendTop),
        (IncidenceAlgebra.mu ℤ perm1 σ + IncidenceAlgebra.mu ℤ perm1 σ.appendTop) +
      ∑ τ ∈ (Finset.Icc perm1 ρ.appendTop).filter
          (fun τ ↦ ∃ ν : PatternPerm, τ = ν.appendTop.appendTop),
        IncidenceAlgebra.mu ℤ perm1 τ = 0 := by
  classical
  let T0 := (Finset.Icc perm1 ρ).filter fun τ ↦ ∀ ν : PatternPerm, τ ≠ ν.appendTop
  let T1 := T0.image appendTop
  let T2 := (Finset.Icc perm1 ρ.appendTop).filter fun τ ↦ ∃ ν : PatternPerm,
    τ = ν.appendTop.appendTop
  have hunion : Finset.Icc perm1 ρ.appendTop = T0 ∪ T1 ∪ T2 := by
    ext τ; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_filter, Finset.mem_image,
      T0, T1, T2]
    refine ⟨fun ⟨h1τ, hτρ⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hτ : ∃ σ : PatternPerm, τ = σ.appendTop
      · rcases hτ with ⟨σ, rfl⟩
        by_cases hσ : ∃ ν : PatternPerm, σ = ν.appendTop
        · rcases hσ with ⟨ν, rfl⟩; exact Or.inr ⟨⟨h1τ, hτρ⟩, ν, rfl⟩
        · push Not at hσ; exact Or.inl (Or.inr ⟨σ, ⟨⟨perm1_le σ,
            appendTop_le_appendTop_iff.mp hτρ⟩, hσ⟩, rfl⟩)
      · push Not at hτ; exact Or.inl (Or.inl ⟨⟨h1τ, (le_appendTop_iff.mp hτρ).resolve_right
          fun ⟨σ, heq, _⟩ ↦ hτ σ heq⟩, hτ⟩)
    · rcases h with ((⟨⟨h1τ, hτle⟩, _⟩ | ⟨σ, ⟨⟨_, hσle⟩, _⟩, rfl⟩) | ⟨hIcc, _⟩)
      · exact ⟨h1τ, hτle.trans (le_appendTop ρ)⟩
      · exact ⟨perm1_le _, appendTop_le_appendTop_iff.mpr hσle⟩
      · exact hIcc
  have hd01 : Disjoint T0 T1 := Finset.disjoint_left.mpr fun _ h0 h1 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨σ, _, rfl⟩; exact (Finset.mem_filter.mp h0).2 σ rfl
  have hd012 : Disjoint (T0 ∪ T1) T2 := Finset.disjoint_left.mpr fun _ h01 h2 ↦ by
    rcases (Finset.mem_filter.mp h2).2 with ⟨ν, rfl⟩
    rcases Finset.mem_union.mp h01 with h0 | h1
    · exact (Finset.mem_filter.mp h0).2 ν.appendTop rfl
    · rcases Finset.mem_image.mp h1 with ⟨σ, hσ0, heq⟩
      exact (Finset.mem_filter.mp hσ0).2 ν (appendTop_injective heq)
  have hsum0 : ∑ τ ∈ Finset.Icc perm1 ρ.appendTop, IncidenceAlgebra.mu ℤ perm1 τ = 0 := by
    rw [IncidenceAlgebra.sum_Icc_mu_right]; refine ite_eq_right fun heq ↦ ?_
    have := congrArg size heq; change 1 = ρ.size + 1 at this; have := ρ.size_pos; omega
  rwa [hunion, Finset.sum_union hd012, Finset.sum_union hd01,
    Finset.sum_image (fun _ _ _ _ heq ↦ appendTop_injective heq), ← Finset.sum_add_distrib] at hsum0

private lemma mu_perm1_appendTop_aux (n : ℕ) :
    ∀ π : PatternPerm, π.size = n →
      (∀ ν : PatternPerm, π = ν.appendTop.appendTop → IncidenceAlgebra.mu ℤ perm1 π = 0) ∧
      (∀ ρ : PatternPerm, π = ρ.appendTop → (∀ ν : PatternPerm, ρ ≠ ν.appendTop) →
        IncidenceAlgebra.mu ℤ perm1 π = -IncidenceAlgebra.mu ℤ perm1 ρ) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro π hπ; refine ⟨?_, ?_⟩
    · rintro ν rfl; have hsplit := sum_Icc_appendTop_split ν.appendTop
      rwa [Finset.sum_eq_zero fun σ hσ ↦ by
          obtain ⟨hIcc, hnot⟩ := Finset.mem_filter.mp hσ
          have hlt := size_lt_of_lt (lt_of_le_of_ne (Finset.mem_Icc.mp hIcc).2 (hnot ν))
          rw [(ih _ (by simp only [size_appendTop] at hπ hlt ⊢; omega) σ.appendTop rfl).2 σ rfl
            hnot, add_neg_cancel],
        zero_add, ← Finset.add_sum_erase _ _
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨perm1_le _, le_rfl⟩, ν, rfl⟩),
        Finset.sum_eq_zero fun τ hτ ↦ by
          obtain ⟨hne, hτf⟩ := Finset.mem_erase.mp hτ; obtain ⟨hIcc, ⟨μ, rfl⟩⟩ :=
            Finset.mem_filter.mp hτf
          exact (ih _ (hπ ▸ size_lt_of_lt (lt_of_le_of_ne (Finset.mem_Icc.mp hIcc).2 hne))
            _ rfl).1 μ rfl, add_zero] at hsplit
    · rintro ρ rfl hnot; have hsplit := sum_Icc_appendTop_split ρ
      rw [Finset.sum_eq_zero (s := (Finset.Icc perm1 ρ.appendTop).filter _) fun τ hτ ↦ by
          obtain ⟨hIcc, ⟨μ, rfl⟩⟩ := Finset.mem_filter.mp hτ
          exact (ih _ (hπ ▸ size_lt_of_lt (lt_of_le_of_ne (Finset.mem_Icc.mp hIcc).2
            fun heq ↦ hnot μ (appendTop_injective heq).symm)) _ rfl).1 μ rfl,
        add_zero, ← Finset.add_sum_erase _ _
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨perm1_le ρ, le_rfl⟩, hnot⟩),
        Finset.sum_eq_zero fun σ hσ ↦ by
          obtain ⟨hne, hσf⟩ := Finset.mem_erase.mp hσ; obtain ⟨hIcc, hσnot⟩ :=
            Finset.mem_filter.mp hσf
          have hlt := size_lt_of_lt (lt_of_le_of_ne (Finset.mem_Icc.mp hIcc).2 hne)
          rw [(ih _ (by simp only [size_appendTop] at hπ ⊢; omega) σ.appendTop rfl).2 σ rfl
            hσnot, add_neg_cancel], add_zero] at hsplit
      exact eq_neg_of_add_eq_zero_right hsplit

/-- **Trailing double-top Möbius vanishing**: for every permutation `π`,
`μ(1, π ⊕ 1 ⊕ 1) = 0`. -/
theorem mu_perm1_appendTop_appendTop_eq_zero (π : PatternPerm) :
    IncidenceAlgebra.mu ℤ perm1 π.appendTop.appendTop = 0 :=
  (mu_perm1_appendTop_aux _ π.appendTop.appendTop rfl).1 π rfl

/-- **Trailing fixed-point sign flip**: if `π` does not end in a fixed maximum (including
`π = perm1`), then `μ(1, π ⊕ 1) = -μ(1, π)`. -/
theorem mu_perm1_appendTop (π : PatternPerm)
    (h : π = perm1 ∨
      π.perm ⟨π.size - 1, by have := π.size_pos; omega⟩ ≠
        ⟨π.size - 1, by have := π.size_pos; omega⟩) :
    IncidenceAlgebra.mu ℤ perm1 π.appendTop = -IncidenceAlgebra.mu ℤ perm1 π :=
  (mu_perm1_appendTop_aux _ π.appendTop rfl).2 π rfl ((not_exists_appendTop_iff π).mpr h)

private lemma map_strictChain_anti {α β : Type*} [PartialOrder α] [PartialOrder β]
    [LocallyFiniteOrder α] [LocallyFiniteOrder β] [DecidableEq α] [DecidableEq β] [DecidableLT α]
    [DecidableLT β] (e : α ≃ β) (he : ∀ x y, e x ≤ e y ↔ y ≤ x) {a b : α} {C : Finset α}
    (hC : C ∈ PosetChain.strictChainFinsetsIcc a b) :
    C.map e.toEmbedding ∈ PosetChain.strictChainFinsetsIcc (e b) (e a) := by
  have hlt : ∀ x y, e x < e y ↔ y < x := fun _ _ ↦ by simp only [lt_iff_le_not_ge, he]
  rcases PosetChain.mem_strictChainFinsetsIcc.mp hC with ⟨hsub, hch, ha, hb⟩
  refine PosetChain.mem_strictChainFinsetsIcc.mpr ⟨fun x hx ↦ ?_, fun x hx y hy hne ↦ ?_,
    Finset.mem_map.mpr ⟨b, hb, rfl⟩, Finset.mem_map.mpr ⟨a, ha, rfl⟩⟩
  · rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact Finset.mem_Icc.mpr ⟨(he _ _).mpr (Finset.mem_Icc.mp (hsub hy)).2,
      (he _ _).mpr (Finset.mem_Icc.mp (hsub hy)).1⟩
  · rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨v, hv, rfl⟩
    exact ((hch hu hv fun h ↦ hne (congrArg e h)).imp (hlt v u).mpr (hlt u v).mpr).symm

private lemma map_maximalChain_anti {α β : Type*} [PartialOrder α] [PartialOrder β]
    [LocallyFiniteOrder α] [LocallyFiniteOrder β] [DecidableEq α] [DecidableEq β] [DecidableLT α]
    [DecidableLT β] (e : α ≃ β) (he : ∀ x y, e x ≤ e y ↔ y ≤ x) {a b : α} {C : Finset α}
    (hC : C ∈ PosetChain.maximalChainFinsetsIcc a b) :
    C.map e.toEmbedding ∈ PosetChain.maximalChainFinsetsIcc (e b) (e a) := by
  have hlt : ∀ x y, e x < e y ↔ y < x := fun _ _ ↦ by simp only [lt_iff_le_not_ge, he]
  rcases PosetChain.mem_maximalChainFinsetsIcc.mp hC with ⟨hCs, hCmax⟩
  refine PosetChain.mem_maximalChainFinsetsIcc.mpr
    ⟨map_strictChain_anti e he hCs, fun x hx hxnot hxch ↦ hCmax (e.symm x)
      (Finset.mem_Icc.mpr ⟨(he _ _).mp (by simpa using (Finset.mem_Icc.mp hx).2),
        (he _ _).mp (by simpa using (Finset.mem_Icc.mp hx).1)⟩)
      (fun hm ↦ hxnot (Finset.mem_map.mpr ⟨e.symm x, hm, e.apply_symm_apply x⟩))
      fun u hu v hv huv ↦ ?_⟩
  have hm : ∀ w ∈ (insert (e.symm x) C : Finset α), e w ∈ insert x (C.map e.toEmbedding) :=
    fun w hw ↦ (Finset.mem_insert.mp hw).elim
      (fun h ↦ h ▸ by rw [e.apply_symm_apply]; exact Finset.mem_insert_self _ _)
      fun hwC ↦ Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨w, hwC, rfl⟩)
  exact ((hxch (hm u hu) (hm v hv) fun h ↦ huv (e.injective h)).imp (hlt u v).mp (hlt v u).mp).symm

private lemma card_strictChainFinsetsIcc_toDual (a b : PatternPerm) :
    #(PosetChain.strictChainFinsetsIcc (OrderDual.toDual b) (OrderDual.toDual a)) =
      #(PosetChain.strictChainFinsetsIcc a b) :=
  Finset.card_nbij' (·.map OrderDual.ofDual.toEmbedding) (·.map OrderDual.toDual.toEmbedding)
    (fun _ hC ↦ map_strictChain_anti OrderDual.ofDual (fun _ _ ↦ Iff.rfl) hC)
    (fun _ hC ↦ map_strictChain_anti OrderDual.toDual (fun _ _ ↦ Iff.rfl) hC)
    (fun _ _ ↦ by ext x; simp) (fun _ _ ↦ by ext x; simp)

private lemma card_maximalChainFinsetsIcc_toDual (a b : PatternPerm) :
    #(PosetChain.maximalChainFinsetsIcc (OrderDual.toDual b) (OrderDual.toDual a)) =
      #(PosetChain.maximalChainFinsetsIcc a b) :=
  Finset.card_nbij' (·.map OrderDual.ofDual.toEmbedding) (·.map OrderDual.toDual.toEmbedding)
    (fun _ hC ↦ map_maximalChain_anti OrderDual.ofDual (fun _ _ ↦ Iff.rfl) hC)
    (fun _ hC ↦ map_maximalChain_anti OrderDual.toDual (fun _ _ ↦ Iff.rfl) hC)
    (fun _ _ ↦ by ext x; simp) (fun _ _ ↦ by ext x; simp)

private lemma card_Ico_size_eq_le_choose (σ π : PatternPerm) (k : ℕ) :
    #((Finset.Ico σ π).filter fun τ ↦ τ.size = k) ≤ π.size.choose k := by
  classical
  by_cases hk0 : k = 0
  · subst hk0; rw [Finset.filter_eq_empty_iff.mpr fun τ _ h0 ↦ (Nat.ne_of_gt τ.size_pos) h0]
    exact Nat.zero_le _
  · let P := Finset.powersetCard k (Finset.univ : Finset (Fin π.size))
    refine (Finset.card_le_card (t := P.attach.image fun S ↦ π.subperm S.val
        (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp S.property).2]; omega))) fun τ hτ
            ↦ by
      obtain ⟨hI, hτk⟩ := Finset.mem_filter.mp hτ
      obtain ⟨S, _, rfl⟩ := le_iff_exists_subperm.mp (Finset.mem_Ico.mp hI).2.le
      exact Finset.mem_image.mpr ⟨⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hτk⟩⟩,
        Finset.mem_attach _ _, rfl⟩).trans (Finset.card_image_le.trans (by
      rw [Finset.card_attach, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]))

/-- **Factorial upper bound on maximal chains**: every interval `[σ, π]` in `PatternPerm` contains
at most `|π|!` maximal chains. -/
theorem card_maximalChainFinsetsIcc_le_factorial (σ π : PatternPerm) :
    #(PosetChain.maximalChainFinsetsIcc σ π) ≤ π.size.factorial := by
  classical
  induction hn : π.size using Nat.strong_induction_on generalizing σ π with
  | _ n ih =>
    by_cases hle : σ ≤ π
    · rcases hle.eq_or_lt with rfl | hlt
      · simpa [PosetChain.maximalChainFinsetsIcc_self] using Nat.succ_le_of_lt (Nat.factorial_pos n)
      · have hpos : 0 < n := hn ▸ π.size_pos
        have hdual : #(PosetChain.maximalChainFinsetsIcc σ π) =
            ∑ τ ∈ (Finset.Ico σ π).filter (· ⋖ π), #(PosetChain.maximalChainFinsetsIcc σ τ) := by
          rw [← card_maximalChainFinsetsIcc_toDual,
            PosetChain.card_maximalChainFinsetsIcc_eq_sum_covBy (show OrderDual.toDual π <
              OrderDual.toDual σ from hlt)]
          refine Finset.sum_nbij' OrderDual.ofDual OrderDual.toDual
            (fun _ hx ↦ by
              obtain ⟨hI, hc⟩ := Finset.mem_filter.mp hx; exact Finset.mem_filter.mpr
                ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ioc.mp hI).2, (Finset.mem_Ioc.mp hI).1⟩,
                  ⟨hc.lt, fun _ h1 h2 ↦ hc.2 h2 h1⟩⟩)
            (fun _ hx ↦ by
              obtain ⟨hI, hc⟩ := Finset.mem_filter.mp hx; exact Finset.mem_filter.mpr
                ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_Ico.mp hI).2, (Finset.mem_Ico.mp hI).1⟩,
                  ⟨hc.lt, fun _ h1 h2 ↦ hc.2 h2 h1⟩⟩)
            (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
            (fun x _ ↦ card_maximalChainFinsetsIcc_toDual σ (OrderDual.ofDual x))
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have hcov : #((Finset.Ico σ π).filter (· ⋖ π)) ≤ m + 1 :=
          (Finset.card_le_card fun τ hτ ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).1, by
            have := (covBy_iff_le_and_size_eq_add_one.mp (Finset.mem_filter.mp hτ).2).2
            omega⟩).trans ((card_Ico_size_eq_le_choose σ π m).trans_eq
              (by rw [hn, Nat.choose_succ_self_right]))
        rw [hdual, Nat.factorial_succ]
        exact ((Finset.sum_le_sum fun τ hτ ↦ ih m (Nat.lt_succ_self m) σ τ (by
          have := (covBy_iff_le_and_size_eq_add_one.mp (Finset.mem_filter.mp hτ).2).2
          omega)).trans_eq (by rw [Finset.sum_const, smul_eq_mul])).trans
          (Nat.mul_le_mul_right _ hcov)
    · rw [PosetChain.maximalChainFinsetsIcc_eq_empty_of_not_le hle, Finset.card_empty]
      exact Nat.zero_le _

/-- **Factorial Möbius bound on `PatternPerm`**: `|μ(σ, π)| ≤ |π|!` for all `σ, π`. -/
theorem natAbs_mu_le_factorial (σ π : PatternPerm) :
    (IncidenceAlgebra.mu ℤ σ π).natAbs ≤ π.size.factorial :=
  (IncidenceAlgebra.natAbs_mu_le_card_maximalChainFinsetsIcc σ π).trans
    (card_maximalChainFinsetsIcc_le_factorial σ π)

/-- **Ordered-Bell upper bound on strict chains**: every interval `[σ, π]` in `PatternPerm`
contains at most `Nat.orderedBell |π|` endpoint-inclusive strict chains. -/
theorem card_strictChainFinsetsIcc_le_orderedBell (σ π : PatternPerm) :
    #(PosetChain.strictChainFinsetsIcc σ π) ≤ Nat.orderedBell π.size := by
  classical
  induction hn : π.size using Nat.strong_induction_on generalizing σ π with
  | _ n ih =>
    by_cases hle : σ ≤ π
    · rcases hle.eq_or_lt with rfl | hlt
      · simpa [PosetChain.strictChainFinsetsIcc_self] using
          Nat.succ_le_of_lt (Nat.orderedBell_pos n)
      · have hpos : 0 < n := hn ▸ π.size_pos
        have hdual : #(PosetChain.strictChainFinsetsIcc σ π) =
            ∑ τ ∈ Finset.Ico σ π, #(PosetChain.strictChainFinsetsIcc σ τ) := by
          rw [← card_strictChainFinsetsIcc_toDual,
            PosetChain.card_strictChainFinsetsIcc_eq_sum_Ioc (show OrderDual.toDual π <
              OrderDual.toDual σ from hlt)]
          refine Finset.sum_nbij' OrderDual.ofDual OrderDual.toDual
            (fun _ hx ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_Ioc.mp hx).2, (Finset.mem_Ioc.mp hx).1⟩)
            (fun _ hx ↦ Finset.mem_Ioc.mpr ⟨(Finset.mem_Ico.mp hx).2, (Finset.mem_Ico.mp hx).1⟩)
            (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
            (fun x _ ↦ card_strictChainFinsetsIcc_toDual σ (OrderDual.ofDual x))
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        rw [hdual, ← Finset.sum_fiberwise_of_maps_to (g := PatternPerm.size)
          (t := Finset.range (m + 1)) (fun τ hτ ↦ Finset.mem_range.mpr
            (by have := size_lt_of_lt (Finset.mem_Ico.mp hτ).2; omega)),
          Nat.orderedBell_succ]
        exact Finset.sum_le_sum fun k hk ↦
          ((Finset.sum_le_sum fun τ hτ ↦
            ih k (Finset.mem_range.mp hk) σ τ (Finset.mem_filter.mp hτ).2).trans_eq
            (by rw [Finset.sum_const, smul_eq_mul])).trans
            (Nat.mul_le_mul_right _ (by simpa only [hn] using card_Ico_size_eq_le_choose σ π k))
    · rw [PosetChain.strictChainFinsetsIcc_eq_empty_of_not_le hle, Finset.card_empty]
      exact Nat.zero_le _

/-- **Ordered-Bell Möbius bound on `PatternPerm`**: `|μ(σ, π)| ≤ Nat.orderedBell |π|` for all
`σ, π`. -/
theorem natAbs_mu_le_orderedBell (σ π : PatternPerm) :
    (IncidenceAlgebra.mu ℤ σ π).natAbs ≤ Nat.orderedBell π.size :=
  (IncidenceAlgebra.natAbs_mu_le_card_strictChainFinsetsIcc σ π).trans
    (card_strictChainFinsetsIcc_le_orderedBell σ π)

end Mobius

/-! ### 7. Concrete non-vacuity witnesses -/

section Witnesses

/-- Concrete non-vacuity and separation witnesses on `PatternPerm`. -/
theorem basic_witnesses :
    perm1 ⋖ perm12 ∧ perm21.IsTopPos ides_perm21 ⟨0, by decide⟩ ∧
      perm21.IsBottomPos ides_perm21 ⟨1, by decide⟩ ∧ perm12.IsAscAdjacencyAt ⟨0, by decide⟩ ∧
      perm21.IsDescAdjacencyAt ⟨0, by decide⟩ ∧ ¬ perm12.IsAdjacencyFree ∧
      (ofList [2, 4, 1, 3] (by decide) (by decide) (by decide)).IsAdjacencyFree ∧
      IncidenceAlgebra.mu ℤ perm1 perm12 = -1 ∧ IncidenceAlgebra.mu ℤ perm1 perm123 = 0 := by
  have h12 : perm12 = perm1.appendTop := eq_of_size_eq rfl fun i ↦ by fin_cases i <;> rfl
  have h123 : perm123 = perm1.appendTop.appendTop := eq_of_size_eq rfl fun i ↦ by
    fin_cases i <;> rfl
  refine ⟨by rw [covBy_iff_le_and_size_eq_add_one]; exact ⟨perm1_le perm12, rfl⟩,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by rw [h12, mu_perm1_appendTop perm1 (Or.inl rfl)]; simp,
    by rw [h123, mu_perm1_appendTop_appendTop_eq_zero]⟩

end Witnesses

end PatternPerm
