module

public import PaperLib.RepresentationTheory.Crystal.WordTensor
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Base
public import TauCeti.Combinatorics.Young.RobinsonSchensted

/-!
# Standard Vector Crystal of `GL_{n+1}` and Robinson--Schensted Crystal Equivariance

Over `(diagonalRootDatum (n + 1), diagonalRootBase n)` of `GL_{n+1}`, this module defines the
standard vector crystal `B_{n+1}` on `Fin (n + 1)` together with `[Nontrivial]` rank-one `GL₂`
witnesses on `Fin 2`, proves single-row Schensted bumping equivariance on `B_{n+1}*`, and
establishes Robinson--Schensted row-insertion crystal commutation and recording-word invariance.

## Main declarations

- `TauCeti.GeneralLinear.diagonalSimpleNode`, `TauCeti.GeneralLinear.diagonalSimpleSupportEquiv`,
  `TauCeti.GeneralLinear.standardCrystal`, `TauCeti.GeneralLinear.exponentToDiagonalWeight`,
  `TauCeti.GeneralLinear.isHighestWeight_standardCrystal_zero`,
  `TauCeti.GeneralLinear.not_isHighestWeight_standardCrystal_one`.
- `TauCeti.standardCrystal_wordCrystal_ε_reverse_of_sortedLE`,
  `TauCeti.standardCrystal_wordCrystal_φ_reverse_of_sortedLE`,
  `TauCeti.exists_sortedLE_of_standardCrystal_wordCrystal_e_reverse`,
  `TauCeti.standardCrystal_wordCrystal_ε_rowBump`, `TauCeti.standardCrystal_wordCrystal_φ_rowBump`,
  `TauCeti.standardCrystal_wordCrystal_e_rowBump_isSome_iff`,
  `TauCeti.standardCrystal_wordCrystal_e_rowBump`.
- `TauCeti.rowsReadingWord`, `TauCeti.standardCrystal_wordCrystal_ε_φ_rowInsert`,
  `TauCeti.standardCrystal_wordCrystal_e_rowInsert`,
  `TauCeti.robinsonSchensted_fst_reverse_rowsReadingWord`,
  `TauCeti.robinsonSchensted_fst_map_length_eq_of_snd_eq`,
  `TauCeti.standardCrystal_wordCrystal_ε_φ_robinsonSchensted`,
  `TauCeti.standardCrystal_wordCrystal_e_robinsonSchensted`,
  `TauCeti.standardCrystal_wordCrystal_e_robinsonSchensted_eq_none_iff`,
  `TauCeti.standardCrystal_wordCrystal_f_robinsonSchensted`,
  `TauCeti.standardCrystal_wordCrystal_f_robinsonSchensted_eq_none_iff`.
-/

public section

namespace TauCeti

namespace GeneralLinear

universe u

/-- Extraction of the Bourbaki simple-node index `i : Fin n` from a simple root `p` in the support
of `diagonalRootBase n`. -/
def diagonalSimpleNode (n : ℕ) (p : (diagonalRootBase.{u} n).support) : Fin n :=
  ⟨p.val.val.1.down.val, by
    obtain ⟨i, hi⟩ := (mem_diagonalRootBase_support n p.val).mp p.property
    have h1 := congrArg (fun q : DiagonalRootIndex (n + 1) ↦ q.val.1.down.val) hi.symm
    exact (by simpa using h1 : p.val.val.1.down.val = i.val).trans_lt i.isLt⟩

/-- Defining coordinate projection for `TauCeti.GeneralLinear.diagonalSimpleNode`. -/
theorem diagonalSimpleNode_def (n : ℕ) (p : (diagonalRootBase.{u} n).support) :
    (diagonalSimpleNode n p).val = p.val.val.1.down.val := (rfl)

/-- `diagonalSimpleNode` recovers the Bourbaki index `i : Fin n` from
`diagonalSimpleRootIndex n i`. -/
@[simp, grind =] theorem diagonalSimpleNode_diagonalSimpleRootIndex (n : ℕ) (i : Fin n)
    (h : diagonalSimpleRootIndex n i ∈ (diagonalRootBase.{u} n).support :=
      (mem_diagonalRootBase_support n _).mpr ⟨i, rfl⟩) :
    diagonalSimpleNode n ⟨diagonalSimpleRootIndex n i, h⟩ = i := by
  ext; simp [diagonalSimpleNode_def]

/-- Applying `diagonalSimpleRootIndex` to `diagonalSimpleNode n p` recovers `p.1`. -/
@[simp, grind =] theorem diagonalSimpleRootIndex_diagonalSimpleNode (n : ℕ)
    (p : (diagonalRootBase.{u} n).support) :
    diagonalSimpleRootIndex n (diagonalSimpleNode n p) = p.val := by
  obtain ⟨i, hi⟩ := (mem_diagonalRootBase_support n p.val).mp p.property
  have hp : p = ⟨diagonalSimpleRootIndex n i,
      (mem_diagonalRootBase_support n _).mpr ⟨i, rfl⟩⟩ := Subtype.ext hi.symm
  rw [hp, diagonalSimpleNode_diagonalSimpleRootIndex]

/-- Bijection between the support of `diagonalRootBase n` and `Fin n`. -/
def diagonalSimpleSupportEquiv (n : ℕ) : (diagonalRootBase.{u} n).support ≃ Fin n where
  toFun := diagonalSimpleNode n
  invFun i := ⟨diagonalSimpleRootIndex n i, (mem_diagonalRootBase_support n _).mpr ⟨i, rfl⟩⟩
  left_inv p := Subtype.ext (diagonalSimpleRootIndex_diagonalSimpleNode n p)
  right_inv i := diagonalSimpleNode_diagonalSimpleRootIndex n i

/-- Forward evaluation of `diagonalSimpleSupportEquiv` as `diagonalSimpleNode`. -/
@[simp, grind =] theorem diagonalSimpleSupportEquiv_apply (n : ℕ)
    (p : (diagonalRootBase.{u} n).support) :
    diagonalSimpleSupportEquiv n p = diagonalSimpleNode n p := (rfl)

/-- Underlying root-index value of `(diagonalSimpleSupportEquiv n).symm i`. -/
@[simp, grind =] theorem diagonalSimpleSupportEquiv_symm_apply_coe (n : ℕ) (i : Fin n) :
    ((diagonalSimpleSupportEquiv.{u} n).symm i).val = diagonalSimpleRootIndex n i := (rfl)

/-- The **standard vector crystal** `B_{n+1}` on the ordered alphabet `Fin (n + 1)` over the
diagonal split-torus root datum of `GL_{n+1}`. -/
noncomputable def standardCrystal (n : ℕ) :
    NormalCrystal (diagonalRootDatum.{u} (n + 1)) (diagonalRootBase.{u} n) (Fin (n + 1)) where
  wt a := Finsupp.single (ULift.up a) 1
  e p a :=
    if a = (diagonalSimpleNode n p).succ then some (diagonalSimpleNode n p).castSucc else none
  f p a :=
    if a = (diagonalSimpleNode n p).castSucc then some (diagonalSimpleNode n p).succ else none
  ε p a := if a = (diagonalSimpleNode n p).succ then 1 else 0
  φ p a := if a = (diagonalSimpleNode n p).castSucc then 1 else 0
  f_eq_some_iff {p a b} := by
    have hne := (diagonalSimpleNode n p).castSucc_lt_succ.ne; split_ifs <;> simp_all [eq_comm]
  wt_of_e_eq_some {p a b} h := by
    split_ifs at h with ha; obtain rfl := Option.some.inj h.symm; subst ha
    rw [← diagonalSimpleRootIndex_diagonalSimpleNode n p,
      diagonalRootDatum_root_diagonalSimpleRootIndex]
    ext ⟨c⟩; simp [Finsupp.single_apply]
  ε_eq_zero_iff {p a} := by split_ifs <;> simp
  ε_of_e_eq_some {p a b} h := by
    have hne := (diagonalSimpleNode n p).castSucc_lt_succ.ne
    split_ifs at h with ha; obtain rfl := Option.some.inj h.symm; simp [ha, hne]
  φ_eq_zero_iff {p a} := by split_ifs <;> simp
  φ_sub_ε p a := by
    have hpair : (diagonalRootDatum.{u} (n + 1)).toLinearMap
        (Finsupp.single (ULift.up a) 1) ((diagonalRootDatum.{u} (n + 1)).coroot p.val) =
        (diagonalRootDatum.{u} (n + 1)).coroot' p.val (Finsupp.single (ULift.up a) 1) := rfl
    rw [hpair, diagonalRootDatum_coroot'_apply, ← diagonalSimpleRootIndex_diagonalSimpleNode n p]
    simp only [diagonalSimpleRootIndex_fst, diagonalSimpleRootIndex_snd, Finsupp.single_apply,
      ULift.up_inj]
    split_ifs <;> omega

/-- Weight of a letter `a` in `standardCrystal n` as the basis vector
`Finsupp.single (ULift.up a) 1`. -/
@[simp, grind =] theorem standardCrystal_wt {n : ℕ} (a : Fin (n + 1)) :
    (standardCrystal.{u} n).wt a = Finsupp.single (ULift.up a) 1 := (rfl)

/-- Raising operator `e p` of `standardCrystal n` on a letter `a`. -/
@[simp, grind =] theorem standardCrystal_e {n : ℕ} (p : (diagonalRootBase.{u} n).support)
    (a : Fin (n + 1)) : (standardCrystal.{u} n).e p a =
      if a = (diagonalSimpleNode n p).succ then some (diagonalSimpleNode n p).castSucc
      else none := (rfl)

/-- Lowering operator `f p` of `standardCrystal n` on a letter `a`. -/
@[simp, grind =] theorem standardCrystal_f {n : ℕ} (p : (diagonalRootBase.{u} n).support)
    (a : Fin (n + 1)) : (standardCrystal.{u} n).f p a =
      if a = (diagonalSimpleNode n p).castSucc then some (diagonalSimpleNode n p).succ
      else none := (rfl)

/-- Raising string length `ε p` of `standardCrystal n` on a letter `a`. -/
@[simp, grind =] theorem standardCrystal_ε {n : ℕ} (p : (diagonalRootBase.{u} n).support)
    (a : Fin (n + 1)) :
    (standardCrystal.{u} n).ε p a = if a = (diagonalSimpleNode n p).succ then 1 else 0 := (rfl)

/-- Lowering string length `φ p` of `standardCrystal n` on a letter `a`. -/
@[simp, grind =] theorem standardCrystal_φ {n : ℕ} (p : (diagonalRootBase.{u} n).support)
    (a : Fin (n + 1)) :
    (standardCrystal.{u} n).φ p a = if a = (diagonalSimpleNode n p).castSucc then 1 else 0 := (rfl)

/-- Coordinate evaluation of `(standardCrystal n).wordCrystal.wt w`: the `a`-th coordinate equals
the multiplicity `(w.count a : ℤ)` of `a` in `w`. -/
@[simp, grind =] theorem standardCrystal_wordCrystal_wt_apply {n : ℕ}
    (w : List (Fin (n + 1))) (a : Fin (n + 1)) :
    (standardCrystal.{u} n).wordCrystal.wt w (ULift.up a) = (w.count a : ℤ) := by
  induction w with | nil => simp | cons x u ih =>
    simp only [NormalCrystal.wordCrystal_wt_cons, standardCrystal_wt, add_apply,
      Finsupp.single_apply, ULift.up_inj, ih, List.count_cons, beq_iff_eq]
    split_ifs with h <;> subst_vars <;> omega

/-- Additive embedding of exponent vectors `d : Fin N →₀ ℕ` into the split-torus character lattice
`ULift.{u} (Fin N) →₀ ℤ` sending coordinate `a` to `(d a : ℤ)`. -/
noncomputable def exponentToDiagonalWeight {N : ℕ} (d : Fin N →₀ ℕ) : ULift.{u} (Fin N) →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm fun a : ULift.{u} (Fin N) ↦ (d a.down : ℤ)

/-- Defining formula for `TauCeti.GeneralLinear.exponentToDiagonalWeight`. -/
theorem exponentToDiagonalWeight_def {N : ℕ} (d : Fin N →₀ ℕ) :
    exponentToDiagonalWeight.{u} d =
      Finsupp.equivFunOnFinite.symm fun a : ULift.{u} (Fin N) ↦ (d a.down : ℤ) := (rfl)

/-- Coordinate evaluation of `exponentToDiagonalWeight d` at `ULift.up a`. -/
@[simp, grind =] theorem exponentToDiagonalWeight_apply {N : ℕ} (d : Fin N →₀ ℕ) (a : Fin N) :
    exponentToDiagonalWeight.{u} d (ULift.up a) = (d a : ℤ) := (rfl)

/-- `exponentToDiagonalWeight` is injective: distinct exponent vectors yield distinct weights. -/
theorem exponentToDiagonalWeight_injective (N : ℕ) :
    Function.Injective (exponentToDiagonalWeight.{u} (N := N)) := fun _ _ h ↦ by
  ext a
  simpa only [exponentToDiagonalWeight_apply, Int.natCast_inj] using
    congrArg (fun χ : ULift.{u} (Fin N) →₀ ℤ ↦ χ (ULift.up a)) h

/-- Positive `[Nontrivial]` witness: `0 : Fin 2` is highest-weight in `standardCrystal 1`. -/
theorem isHighestWeight_standardCrystal_zero :
    Nontrivial (Fin 2) ∧ (standardCrystal.{0} 1).IsHighestWeight 0 :=
  ⟨inferInstance, (standardCrystal.{0} 1).isHighestWeight_iff.mpr fun p ↦ by
    rw [standardCrystal_e, ite_eq_right (Fin.succ_ne_zero _).symm]⟩

/-- Negative `[Nontrivial]` witness: `1 : Fin 2` is not highest-weight in `standardCrystal 1`. -/
theorem not_isHighestWeight_standardCrystal_one :
    Nontrivial (Fin 2) ∧ ¬ (standardCrystal.{0} 1).IsHighestWeight 1 :=
  ⟨inferInstance, fun h ↦ by
    have hp := h.e_eq_none ((diagonalSimpleSupportEquiv.{0} 1).symm 0)
    have h0 : diagonalSimpleNode 1 ((diagonalSimpleSupportEquiv.{0} 1).symm 0) = 0 :=
      (diagonalSimpleSupportEquiv.{0} 1).apply_symm_apply 0
    simp [h0] at hp⟩

end GeneralLinear

section RowBumpEquivariance

open GeneralLinear

universe u
private lemma inert_mid {n : ℕ} (p : (diagonalRootBase.{u} n).support)
    (u : List (Fin (n + 1))) {m : List (Fin (n + 1))}
    (hm : ∀ z ∈ m, z ≠ (diagonalSimpleNode n p).castSucc ∧ z ≠ (diagonalSimpleNode n p).succ)
    (v : List (Fin (n + 1))) :
    (standardCrystal.{u} n).wordCrystal.ε p (u ++ m ++ v) =
        (standardCrystal.{u} n).wordCrystal.ε p (u ++ v) ∧
      (standardCrystal.{u} n).wordCrystal.φ p (u ++ m ++ v) =
        (standardCrystal.{u} n).wordCrystal.φ p (u ++ v) ∧
      (standardCrystal.{u} n).wordCrystal.e p (u ++ m ++ v) =
        if (standardCrystal.{u} n).wordCrystal.ε p v ≤
            (standardCrystal.{u} n).wordCrystal.φ p u then
          ((standardCrystal.{u} n).wordCrystal.e p u).map (· ++ m ++ v)
        else ((standardCrystal.{u} n).wordCrystal.e p v).map (u ++ m ++ ·) := by
  have ⟨hmε, hmφ⟩ : (standardCrystal.{u} n).wordCrystal.ε p m = 0 ∧
      (standardCrystal.{u} n).wordCrystal.φ p m = 0 := by
    induction m with | nil => simp | cons z ms ih =>
      obtain ⟨hz1, hz2⟩ := hm z List.mem_cons_self
      obtain ⟨ih1, ih2⟩ := ih fun w hw ↦ hm w (List.mem_cons_of_mem _ hw)
      simp [hz1, hz2, ih1, ih2]
  have hme := (standardCrystal.{u} n).wordCrystal.ε_eq_zero_iff.mp hmε
  refine ⟨by simp [hmε, hmφ], by simp [hmε, hmφ], ?_⟩
  rw [List.append_assoc, NormalCrystal.wordCrystal_e_append, NormalCrystal.wordCrystal_ε_append,
    NormalCrystal.wordCrystal_e_append, hmε, hmφ]
  simp only [Nat.zero_add, Nat.sub_zero]
  split_ifs with h1 h2
  · simp [List.append_assoc]
  · simp [hme, (standardCrystal.{u} n).wordCrystal.ε_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h2)]
  · simp [Option.map_map, Function.comp_def, List.append_assoc]

private lemma inert_surround {n : ℕ} (p : (diagonalRootBase.{u} n).support)
    {u : List (Fin (n + 1))}
    (hu : ∀ z ∈ u, z ≠ (diagonalSimpleNode n p).castSucc ∧ z ≠ (diagonalSimpleNode n p).succ)
    (v : List (Fin (n + 1))) {w : List (Fin (n + 1))}
    (hw : ∀ z ∈ w, z ≠ (diagonalSimpleNode n p).castSucc ∧ z ≠ (diagonalSimpleNode n p).succ) :
    (standardCrystal.{u} n).wordCrystal.ε p (u ++ v ++ w) =
        (standardCrystal.{u} n).wordCrystal.ε p v ∧
      (standardCrystal.{u} n).wordCrystal.φ p (u ++ v ++ w) =
        (standardCrystal.{u} n).wordCrystal.φ p v ∧
      (standardCrystal.{u} n).wordCrystal.e p (u ++ v ++ w) =
        ((standardCrystal.{u} n).wordCrystal.e p v).map (fun v' ↦ u ++ v' ++ w) := by
  have h1 := inert_mid p [] hu (v ++ w); have h2 := inert_mid p v hw []
  simp only [List.nil_append, List.append_nil, NormalCrystal.wordCrystal_φ_nil, Nat.le_zero,
    NormalCrystal.wordCrystal_e_nil, Option.map_none, NormalCrystal.wordCrystal_ε_nil,
    Nat.zero_le, ↓reduceIte] at h1 h2
  refine ⟨by rw [List.append_assoc, h1.1, h2.1], by rw [List.append_assoc, h1.2.1, h2.2.1], ?_⟩
  rw [List.append_assoc, h1.2.2]
  split_ifs with hz
  · rw [(standardCrystal.{u} n).wordCrystal.ε_eq_zero_iff.mp (h2.1.symm.trans hz)]; rfl
  · rw [h2.2.2]; simp [Option.map_map, Function.comp_def, List.append_assoc]

private lemma sortedLE_reverse_ε_φ {n : ℕ} (p : (diagonalRootBase.{u} n).support)
    {R : List (Fin (n + 1))} (hR : R.SortedLE) :
    (standardCrystal.{u} n).wordCrystal.ε p R.reverse =
        R.count (diagonalSimpleNode n p).succ ∧
      (standardCrystal.{u} n).wordCrystal.φ p R.reverse =
        R.count (diagonalSimpleNode n p).castSucc := by
  induction R with | nil => simp | cons a R ih =>
    obtain ⟨haR, hRs⟩ := List.sortedLE_cons.mp hR; obtain ⟨ihε, ihφ⟩ := ih hRs
    rw [List.reverse_cons, NormalCrystal.wordCrystal_ε_append, NormalCrystal.wordCrystal_φ_append,
      NormalCrystal.wordCrystal_ε_singleton, NormalCrystal.wordCrystal_φ_singleton,
      standardCrystal_ε, standardCrystal_φ, ihε, ihφ, List.count_cons, List.count_cons]
    simp only [beq_iff_eq]
    by_cases ha_s : a = (diagonalSimpleNode n p).succ
    · subst ha_s; simp [List.count_eq_zero.mpr fun hm ↦
        (haR _ hm).not_gt (diagonalSimpleNode n p).castSucc_lt_succ,
        (diagonalSimpleNode n p).castSucc_lt_succ.ne']
    · by_cases ha_c : a = (diagonalSimpleNode n p).castSucc
      · subst ha_c; simp only [↓reduceIte, (diagonalSimpleNode n p).castSucc_lt_succ.ne]; omega
      · simp [ha_s, ha_c]

private def lowerFirst {n : ℕ} (i : Fin n) : List (Fin (n + 1)) → List (Fin (n + 1))
  | [] => []
  | a :: R => if a = i.succ then i.castSucc :: R else a :: lowerFirst i R

private lemma mem_lowerFirst {n : ℕ} {i : Fin n} {R : List (Fin (n + 1))} {w : Fin (n + 1)}
    (hw : w ∈ lowerFirst i R) : w ∈ R ∨ (i.succ ∈ R ∧ w = i.castSucc) := by
  induction R with | nil => simp [lowerFirst] at hw | cons b S ihS =>
    dsimp [lowerFirst] at hw; split_ifs at hw with hb
    · subst hb; exact (List.mem_cons.mp hw).elim (fun h ↦ Or.inr ⟨List.mem_cons_self, h⟩)
        (Or.inl ∘ List.mem_cons_of_mem _)
    · exact (List.mem_cons.mp hw).elim (fun h ↦ Or.inl (h ▸ List.mem_cons_self)) fun hwS ↦
        (ihS hwS).imp (List.mem_cons_of_mem _) fun ⟨hs, h⟩ ↦ ⟨List.mem_cons_of_mem _ hs, h⟩

private lemma sortedLE_lowerFirst {n : ℕ} (i : Fin n) {R : List (Fin (n + 1))} (hR : R.SortedLE) :
    (lowerFirst i R).SortedLE := by
  induction R with | nil => exact List.sortedLE_nil | cons a R ih =>
    obtain ⟨haR, hRs⟩ := List.sortedLE_cons.mp hR
    dsimp [lowerFirst]; split_ifs with ha
    · subst ha
      exact List.sortedLE_cons.mpr ⟨fun z hz ↦ i.castSucc_lt_succ.le.trans (haR z hz), hRs⟩
    · refine List.sortedLE_cons.mpr ⟨fun z hz ↦ ?_, ih hRs⟩
      exact (mem_lowerFirst hz).elim (haR z) fun ⟨hsR, h⟩ ↦
        h ▸ Fin.le_castSucc_iff.mpr (lt_of_le_of_ne (haR _ hsR) ha)

private lemma length_lowerFirst {n : ℕ} (i : Fin n) (R : List (Fin (n + 1))) :
    (lowerFirst i R).length = R.length := by
  induction R with | nil => rfl | cons _ R ih => dsimp [lowerFirst]; split_ifs <;> simp [ih]

private lemma lowerFirst_append_of_notMem {n : ℕ} {i : Fin n} {A B : List (Fin (n + 1))}
    (h : i.succ ∉ A) :
    lowerFirst i (A ++ B) = A ++ lowerFirst i B := by
  induction A with | nil => rfl | cons a As ih =>
    simp [lowerFirst, show a ≠ i.succ from fun h0 ↦ h (h0 ▸ List.mem_cons_self),
      ih fun h0 ↦ h (List.mem_cons_of_mem _ h0)]

private lemma sortedLE_reverse_e {n : ℕ} (p : (diagonalRootBase.{u} n).support)
    {R : List (Fin (n + 1))} (hR : R.SortedLE)
    (hpos : 0 < R.count (diagonalSimpleNode n p).succ) :
    (standardCrystal.{u} n).wordCrystal.e p R.reverse =
      some (lowerFirst (diagonalSimpleNode n p) R).reverse := by
  induction R with | nil => simp at hpos | cons a R ih =>
    obtain ⟨haR, hRs⟩ := List.sortedLE_cons.mp hR
    rw [List.reverse_cons, NormalCrystal.wordCrystal_e_append,
      NormalCrystal.wordCrystal_ε_singleton, standardCrystal_ε, (sortedLE_reverse_ε_φ p hRs).2]
    by_cases ha : a = (diagonalSimpleNode n p).succ
    · subst ha; rw [List.count_eq_zero.mpr fun hm ↦
        (haR _ hm).not_gt (diagonalSimpleNode n p).castSucc_lt_succ]; simp [lowerFirst]
    · have hposR : 0 < R.count (diagonalSimpleNode n p).succ := by
        rw [List.count_cons, beq_false_of_ne ha] at hpos; simpa using hpos
      simp only [ha, ↓reduceIte, Nat.zero_le, lowerFirst, ih hRs hposR]; simp

private lemma sortedLE_reverse_e_eq_some_iff {n : ℕ} (p : (diagonalRootBase.{u} n).support)
    {R : List (Fin (n + 1))} (hR : R.SortedLE) {u : List (Fin (n + 1))} :
    (standardCrystal.{u} n).wordCrystal.e p R.reverse = some u ↔
      0 < R.count (diagonalSimpleNode n p).succ ∧
        u = (lowerFirst (diagonalSimpleNode n p) R).reverse := by
  refine ⟨fun h ↦ ?_, by rintro ⟨hpos, rfl⟩; exact sortedLE_reverse_e p hR hpos⟩
  have hpos := Nat.pos_of_ne_zero ((sortedLE_reverse_ε_φ p hR).1 ▸
    (standardCrystal.{u} n).wordCrystal.e_ne_none_iff.mp (h ▸ Option.some_ne_none u))
  rw [sortedLE_reverse_e p hR hpos] at h; exact ⟨hpos, Option.some.inj h.symm⟩

private lemma sortedLE_append_cons {α : Type*} [LinearOrder α] {A B : List α} {x y : α}
    (hA : A.SortedLE) (hB : B.SortedLE) (hleA : ∀ z ∈ A, z ≤ x) (hxy : x ≤ y)
    (hleB : ∀ z ∈ B, y ≤ z) : (A ++ y :: B).SortedLE :=
  List.sortedLE_append.mpr ⟨hA, List.sortedLE_cons.mpr ⟨hleB, hB⟩, fun z hz w hw ↦
    (List.mem_cons.mp hw).elim (fun h ↦ h ▸ (hleA z hz).trans hxy)
      fun hwB ↦ ((hleA z hz).trans hxy).trans (hleB w hwB)⟩

private abbrev BumpSplitProp {n : ℕ} (p : (diagonalRootBase.{u} n).support)
    (A B : List (Fin (n + 1))) (x y : Fin (n + 1)) : Prop :=
  (standardCrystal.{u} n).wordCrystal.ε p (x :: (A ++ y :: B).reverse) =
      (standardCrystal.{u} n).wordCrystal.ε p ((A ++ x :: B).reverse ++ [y]) ∧
    (standardCrystal.{u} n).wordCrystal.φ p (x :: (A ++ y :: B).reverse) =
      (standardCrystal.{u} n).wordCrystal.φ p ((A ++ x :: B).reverse ++ [y]) ∧
    (∀ x₁ R₁, (standardCrystal.{u} n).wordCrystal.e p (x :: (A ++ y :: B).reverse) =
        some (x₁ :: R₁.reverse) →
      R₁.SortedLE ∧ (rowBump x₁ R₁).2 ≠ none ∧
        (standardCrystal.{u} n).wordCrystal.e p ((A ++ x :: B).reverse ++ [y]) =
          some ((rowBump x₁ R₁).1.reverse ++ (rowBump x₁ R₁).2.toList))

private lemma bump_split_of_lt_castSucc {n : ℕ} (p : (diagonalRootBase.{u} n).support)
    {A B : List (Fin (n + 1))} {x y : Fin (n + 1)} (hA : A.SortedLE) (hB : B.SortedLE)
    (hleA : ∀ z ∈ A, z ≤ x) (hxy : x < y) (hleB : ∀ z ∈ B, y ≤ z)
    (hx_lt : x < (diagonalSimpleNode n p).castSucc) : BumpSplitProp p A B x y := by
  have hyB_s : (y :: B).SortedLE := List.sortedLE_cons.mpr ⟨hleB, hB⟩
  have hinert : ∀ {z : Fin (n + 1)}, z ≤ x →
      z ≠ (diagonalSimpleNode n p).castSucc ∧ z ≠ (diagonalSimpleNode n p).succ := fun hz ↦
    ⟨(hz.trans_lt hx_lt).ne,
      ((hz.trans_lt hx_lt).trans (diagonalSimpleNode n p).castSucc_lt_succ).ne⟩
  have hin := inert_surround p (fun z hz ↦ hinert (List.mem_singleton.mp hz).le) (y :: B).reverse
    (fun z hz ↦ hinert (hleA z (List.mem_reverse.mp hz)))
  have hout := inert_mid p B.reverse (fun z hz ↦ (List.mem_append.mp hz).elim
    (fun h ↦ hinert (List.mem_singleton.mp h).le)
    fun h ↦ hinert (hleA z (List.mem_reverse.mp h))) [y]
  have hsIn : x :: (A ++ y :: B).reverse = [x] ++ (y :: B).reverse ++ A.reverse := by
    simp [List.reverse_append, List.append_assoc]
  have hsOut : (A ++ x :: B).reverse ++ [y] = B.reverse ++ ([x] ++ A.reverse) ++ [y] := by
    simp [List.reverse_append, List.append_assoc]
  refine ⟨by rw [hsIn, hin.1, hsOut, hout.1, List.reverse_cons],
    by rw [hsIn, hin.2.1, hsOut, hout.2.1, List.reverse_cons], fun x₁ R₁ he_in ↦ ?_⟩
  rw [hsIn, hin.2.2] at he_in
  obtain ⟨v₁, hv₁, hv₁eq⟩ := Option.map_eq_some_iff.mp he_in
  obtain ⟨hposyB, hv₁lf⟩ := (sortedLE_reverse_e_eq_some_iff p hyB_s).mp hv₁
  obtain ⟨rfl, hR₁rev⟩ := List.cons.inj hv₁eq
  obtain rfl : R₁ = A ++ lowerFirst (diagonalSimpleNode n p) (y :: B) := List.reverse_injective
    (by simpa [hv₁lf, List.reverse_append] using hR₁rev.symm)
  have hR₁_s : (A ++ lowerFirst (diagonalSimpleNode n p) (y :: B)).SortedLE := by
    rw [← lowerFirst_append_of_notMem fun hm ↦ (hinert (hleA _ hm)).2 rfl]
    exact sortedLE_lowerFirst _ (sortedLE_append_cons hA hB hleA hxy.le hleB)
  dsimp [lowerFirst] at hR₁_s ⊢
  by_cases hys : y = (diagonalSimpleNode n p).succ
  · subst hys; simp only [↓reduceIte] at hR₁_s ⊢
    have hb1 := (rowBump_eq_some_iff x (diagonalSimpleNode n p).castSucc _ _).mpr
      ⟨A, B, rfl, rfl, hleA, hx_lt⟩
    have hφB0 : (standardCrystal.{u} n).wordCrystal.φ p B.reverse = 0 := by
      rw [(sortedLE_reverse_ε_φ p hB).2]; exact List.count_eq_zero.mpr fun hm ↦
        ((diagonalSimpleNode n p).castSucc_lt_succ.trans_le (hleB _ hm)).ne rfl
    refine ⟨hR₁_s, by simp [hb1], ?_⟩
    rw [hb1, hsOut, hout.2.2]; simp [hφB0, List.reverse_append, List.append_assoc]
  · simp only [hys, ↓reduceIte] at hR₁_s ⊢
    have hb1 := (rowBump_eq_some_iff x y _ _).mpr
      ⟨A, lowerFirst (diagonalSimpleNode n p) B, rfl, rfl, hleA, hxy⟩
    have hposB : 0 < B.count (diagonalSimpleNode n p).succ := by
      rw [List.count_cons, beq_false_of_ne hys] at hposyB; simpa using hposyB
    refine ⟨hR₁_s, by simp [hb1], ?_⟩
    rw [hb1, hsOut, hout.2.2]
    simp [hys, sortedLE_reverse_e p hB hposB, List.reverse_append, List.append_assoc]

private lemma bump_split_of_succ_lt {n : ℕ} (p : (diagonalRootBase.{u} n).support)
    {A B : List (Fin (n + 1))} {x y : Fin (n + 1)} (hA : A.SortedLE) (hB : B.SortedLE)
    (hleA : ∀ z ∈ A, z ≤ x) (hxy : x < y) (hleB : ∀ z ∈ B, y ≤ z)
    (hy_gt : (diagonalSimpleNode n p).succ < y) : BumpSplitProp p A B x y := by
  have hinert : ∀ {z : Fin (n + 1)}, y ≤ z →
      z ≠ (diagonalSimpleNode n p).castSucc ∧ z ≠ (diagonalSimpleNode n p).succ := fun hz ↦
    ⟨(((diagonalSimpleNode n p).castSucc_lt_succ.trans hy_gt).trans_le hz).ne',
      (hy_gt.trans_le hz).ne'⟩
  have hin := inert_mid p [x] (fun z hz ↦ (List.mem_append.mp hz).elim
    (fun h ↦ hinert (hleB z (List.mem_reverse.mp h)))
    fun h ↦ hinert (List.mem_singleton.mp h).ge) A.reverse
  have hout := inert_surround p (fun z hz ↦ hinert (hleB z (List.mem_reverse.mp hz)))
    (A ++ [x]).reverse (fun z hz ↦ hinert (List.mem_singleton.mp hz).ge)
  have hsIn : x :: (A ++ y :: B).reverse = [x] ++ (B.reverse ++ [y]) ++ A.reverse := by
    simp [List.reverse_append, List.append_assoc]
  have hsOut : (A ++ x :: B).reverse ++ [y] = B.reverse ++ (A ++ [x]).reverse ++ [y] := by
    simp [List.reverse_append, List.append_assoc]
  refine ⟨by rw [hsIn, hin.1, hsOut, hout.1]; simp,
    by rw [hsIn, hin.2.1, hsOut, hout.2.1]; simp, fun x₁ R₁ he_in ↦ ?_⟩
  rw [hsIn, hin.2.2] at he_in
  have he_xA : (standardCrystal.{u} n).wordCrystal.e p (A ++ [x]).reverse =
      if (standardCrystal.{u} n).wordCrystal.ε p A.reverse ≤
          (standardCrystal.{u} n).wordCrystal.φ p [x] then
        ((standardCrystal.{u} n).wordCrystal.e p [x]).map (· ++ A.reverse)
      else ((standardCrystal.{u} n).wordCrystal.e p A.reverse).map ([x] ++ ·) := by
    simpa [List.reverse_append] using (standardCrystal.{u} n).wordCrystal_e_append p [x] A.reverse
  split_ifs at he_in with hle_xA
  · obtain ⟨u₁, hu₁, hcons⟩ := Option.map_eq_some_iff.mp he_in
    rw [NormalCrystal.wordCrystal_e_singleton] at hu₁
    obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.mp hu₁
    obtain ⟨rfl, hR₁rev⟩ := List.cons.inj (by simpa using hcons)
    obtain rfl : R₁ = A ++ y :: B := List.reverse_injective
      (by simpa [List.reverse_append, List.append_assoc] using hR₁rev.symm)
    rw [standardCrystal_e] at hx'; split_ifs at hx' with hxs
    obtain rfl := Option.some.inj hx'.symm
    rw [(sortedLE_reverse_ε_φ p hA).1, NormalCrystal.wordCrystal_φ_singleton, hxs,
      standardCrystal_φ, ite_eq_right (diagonalSimpleNode n p).castSucc_lt_succ.ne.symm] at hle_xA
    have hA_no := List.count_eq_zero.mp (Nat.eq_zero_of_le_zero hle_xA)
    have hb1 := (rowBump_eq_some_iff (diagonalSimpleNode n p).castSucc y _ _).mpr ⟨A, B, rfl, rfl,
      fun z hz ↦ Fin.le_castSucc_iff.mpr
        (lt_of_le_of_ne (hxs ▸ hleA z hz) fun h0 ↦ hA_no (h0 ▸ hz)),
      (diagonalSimpleNode n p).castSucc_lt_succ.trans hy_gt⟩
    refine ⟨sortedLE_append_cons hA hB hleA hxy.le hleB, by simp [hb1], ?_⟩
    rw [hb1, hsOut, hout.2.2, he_xA, ite_eq_left (by
      rw [(sortedLE_reverse_ε_φ p hA).1, List.count_eq_zero.mpr hA_no]; exact Nat.zero_le _)]
    simp [hxs, List.reverse_append, List.append_assoc]
  · obtain ⟨v₁, hv₁, hcons⟩ := Option.map_eq_some_iff.mp he_in
    obtain ⟨hposA, hv₁lf⟩ := (sortedLE_reverse_e_eq_some_iff p hA).mp hv₁
    obtain ⟨rfl, hR₁rev⟩ := List.cons.inj (by simpa using hcons)
    obtain rfl : R₁ = lowerFirst (diagonalSimpleNode n p) A ++ y :: B := List.reverse_injective
      (by simpa [hv₁lf, List.reverse_append, List.append_assoc] using hR₁rev.symm)
    have hleA1 : ∀ z ∈ lowerFirst (diagonalSimpleNode n p) A, z ≤ x := fun z hz ↦
      (mem_lowerFirst hz).elim (hleA z) fun ⟨hm, heq⟩ ↦
        heq ▸ (diagonalSimpleNode n p).castSucc_lt_succ.le.trans (hleA _ hm)
    have hb1 := (rowBump_eq_some_iff x y _ _).mpr ⟨_, B, rfl, rfl, hleA1, hxy⟩
    refine ⟨sortedLE_append_cons (sortedLE_lowerFirst _ hA) hB hleA1 hxy.le hleB,
      by simp [hb1], ?_⟩
    rw [hb1, hsOut, hout.2.2, he_xA, ite_eq_right hle_xA, sortedLE_reverse_e p hA hposA]
    simp [List.reverse_append, List.append_assoc]

private lemma bump_split_equivariance {n : ℕ} (p : (diagonalRootBase.{u} n).support)
    {A B : List (Fin (n + 1))} {x y : Fin (n + 1)} (hA : A.SortedLE) (hB : B.SortedLE)
    (hleA : ∀ z ∈ A, z ≤ x) (hxy : x < y) (hleB : ∀ z ∈ B, y ≤ z) : BumpSplitProp p A B x y := by
  by_cases hx_lt : x < (diagonalSimpleNode n p).castSucc
  · exact bump_split_of_lt_castSucc p hA hB hleA hxy hleB hx_lt
  · by_cases hy_gt : (diagonalSimpleNode n p).succ < y
    · exact bump_split_of_succ_lt p hA hB hleA hxy hleB hy_gt
    · have hne_i := (diagonalSimpleNode n p).castSucc_lt_succ.ne
      obtain rfl : x = (diagonalSimpleNode n p).castSucc := le_antisymm
        (Fin.le_castSucc_iff.mpr (hxy.trans_le (not_lt.mp hy_gt))) (not_lt.mp hx_lt)
      obtain rfl : y = (diagonalSimpleNode n p).succ := le_antisymm (not_lt.mp hy_gt)
        (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hxy)))
      have hA_no : (diagonalSimpleNode n p).succ ∉ A := fun hm ↦ (hleA _ hm).not_gt hxy
      have hB_no : (diagonalSimpleNode n p).castSucc ∉ B := fun hm ↦ (hleB _ hm).not_gt hxy
      have hAxB_s := sortedLE_append_cons hA hB hleA le_rfl fun z hz ↦ hxy.le.trans (hleB z hz)
      have hAyB_s := sortedLE_append_cons hA hB hleA hxy.le hleB
      refine ⟨?_, ?_, fun x₁ R₁ he_in ↦ ?_⟩
      · rw [NormalCrystal.wordCrystal_ε_cons, NormalCrystal.wordCrystal_ε_append,
          (sortedLE_reverse_ε_φ p hAyB_s).1, (sortedLE_reverse_ε_φ p hAxB_s).1,
          (sortedLE_reverse_ε_φ p hAxB_s).2, NormalCrystal.wordCrystal_ε_singleton]
        simp only [standardCrystal_ε, standardCrystal_φ, hne_i, ↓reduceIte, List.count_append,
          List.count_cons_self, List.count_cons_of_ne hne_i,
          List.count_eq_zero.mpr hA_no, List.count_eq_zero.mpr hB_no]; omega
      · rw [NormalCrystal.wordCrystal_φ_cons, NormalCrystal.wordCrystal_φ_append,
          (sortedLE_reverse_ε_φ p hAyB_s).1, (sortedLE_reverse_ε_φ p hAyB_s).2,
          (sortedLE_reverse_ε_φ p hAxB_s).2, NormalCrystal.wordCrystal_ε_singleton,
          NormalCrystal.wordCrystal_φ_singleton]
        simp only [standardCrystal_ε, standardCrystal_φ, hne_i.symm, ↓reduceIte, List.count_append,
          List.count_cons_self, List.count_cons_of_ne hne_i.symm,
          List.count_eq_zero.mpr hA_no, List.count_eq_zero.mpr hB_no]; omega
      · rw [NormalCrystal.wordCrystal_e_cons] at he_in
        split_ifs at he_in with hle_bad
        · simp [hne_i] at he_in
        · push Not at hle_bad
          obtain ⟨u₁, hu₁, hcons⟩ := Option.map_eq_some_iff.mp he_in
          obtain ⟨rfl, hu₁rev⟩ := List.cons.inj hcons
          obtain ⟨_, hu₁lf⟩ := (sortedLE_reverse_e_eq_some_iff p hAyB_s).mp hu₁
          obtain rfl : R₁ = A ++ (diagonalSimpleNode n p).castSucc :: B := by
            have := List.reverse_injective (hu₁rev.symm.trans hu₁lf)
            rwa [lowerFirst_append_of_notMem hA_no, lowerFirst, ite_eq_left rfl] at this
          rw [(sortedLE_reverse_ε_φ p hAyB_s).1, standardCrystal_φ, ite_eq_left rfl,
            List.count_append, List.count_cons_self, List.count_eq_zero.mpr hA_no, Nat.zero_add]
            at hle_bad
          have hBmem : (diagonalSimpleNode n p).succ ∈ B := List.count_pos_iff.mp (by omega)
          obtain ⟨b₀, Bs, rfl⟩ : ∃ b₀ Bs, B = b₀ :: Bs := by
            cases B with | nil => simp at hBmem | cons b₀ Bs => exact ⟨b₀, Bs, rfl⟩
          obtain rfl : b₀ = (diagonalSimpleNode n p).succ := le_antisymm
            ((List.mem_cons.mp hBmem).elim ge_of_eq ((List.sortedLE_cons.mp hB).1 _))
            (hleB b₀ List.mem_cons_self)
          have hb1 : rowBump (diagonalSimpleNode n p).castSucc
              (A ++ (diagonalSimpleNode n p).castSucc :: (diagonalSimpleNode n p).succ :: Bs) =
              ((A ++ [(diagonalSimpleNode n p).castSucc]) ++
                (diagonalSimpleNode n p).castSucc :: Bs,
                some (diagonalSimpleNode n p).succ) := by
            rw [show A ++ (diagonalSimpleNode n p).castSucc ::
                (diagonalSimpleNode n p).succ :: Bs =
                (A ++ [(diagonalSimpleNode n p).castSucc]) ++
                  (diagonalSimpleNode n p).succ :: Bs by simp]
            exact (rowBump_eq_some_iff _ _ _ _).mpr ⟨_, Bs, rfl, rfl,
              fun z hz ↦ (List.mem_append.mp hz).elim (hleA z) fun hz' ↦
                (List.mem_singleton.mp hz').le, hxy⟩
          refine ⟨hAxB_s, by simp [hb1], ?_⟩
          rw [hb1, (standardCrystal.{u} n).wordCrystal_e_append_of_le (by
              rw [(sortedLE_reverse_ε_φ p hAxB_s).2, NormalCrystal.wordCrystal_ε_singleton,
                standardCrystal_ε, ite_eq_left rfl]
              exact Nat.succ_le_of_lt (List.count_pos_iff.mpr (by simp))),
            sortedLE_reverse_e p hAxB_s (List.count_pos_iff.mpr (by simp)),
            lowerFirst_append_of_notMem hA_no]
          simp [lowerFirst, hne_i]

/-- On the reversed word `R.reverse` of a weakly increasing row `R`, the raising string length
`ε p` counts occurrences of `(diagonalSimpleNode n p).succ`. -/
theorem standardCrystal_wordCrystal_ε_reverse_of_sortedLE {n : ℕ}
    (p : (diagonalRootBase.{u} n).support) {R : List (Fin (n + 1))} (hR : R.SortedLE) :
    (standardCrystal.{u} n).wordCrystal.ε p R.reverse =
      R.count (diagonalSimpleNode n p).succ := (sortedLE_reverse_ε_φ p hR).1

/-- On the reversed word `R.reverse` of a weakly increasing row `R`, the lowering string length
`φ p` counts occurrences of `(diagonalSimpleNode n p).castSucc`. -/
theorem standardCrystal_wordCrystal_φ_reverse_of_sortedLE {n : ℕ}
    (p : (diagonalRootBase.{u} n).support) {R : List (Fin (n + 1))} (hR : R.SortedLE) :
    (standardCrystal.{u} n).wordCrystal.φ p R.reverse =
      R.count (diagonalSimpleNode n p).castSucc := (sortedLE_reverse_ε_φ p hR).2

/-- Raising on the reversed word `R.reverse` of a weakly increasing row `R` produces another
reversed weakly increasing row of the same length. -/
theorem exists_sortedLE_of_standardCrystal_wordCrystal_e_reverse {n : ℕ}
    {p : (diagonalRootBase.{u} n).support} {R u : List (Fin (n + 1))} (hR : R.SortedLE)
    (he : (standardCrystal.{u} n).wordCrystal.e p R.reverse = some u) :
    ∃ R₁ : List (Fin (n + 1)), R₁.SortedLE ∧ R₁.length = R.length ∧ u = R₁.reverse := by
  obtain ⟨_, rfl⟩ := (sortedLE_reverse_e_eq_some_iff p hR).mp he
  exact ⟨_, sortedLE_lowerFirst _ hR, length_lowerFirst _ R, rfl⟩

private lemma rowBump_ε_φ {n : ℕ} (p : (diagonalRootBase.{u} n).support)
    (x : Fin (n + 1)) {R : List (Fin (n + 1))} (hR : R.SortedLE) :
    (standardCrystal.{u} n).wordCrystal.ε p (x :: R.reverse) =
        (standardCrystal.{u} n).wordCrystal.ε p
          ((rowBump x R).1.reverse ++ (rowBump x R).2.toList) ∧
      (standardCrystal.{u} n).wordCrystal.φ p (x :: R.reverse) =
        (standardCrystal.{u} n).wordCrystal.φ p
          ((rowBump x R).1.reverse ++ (rowBump x R).2.toList) := by
  cases hb : (rowBump x R).2 with
  | none => rw [rowBump_of_forall_le x R ((rowBump_snd_eq_none_iff x R).mp hb)]; simp
  | some y =>
    obtain ⟨A, B, rfl, hout, hleA, hxy⟩ :=
      (rowBump_eq_some_iff x y R (rowBump x R).1).mp (Prod.ext rfl hb)
    rw [List.sortedLE_append, List.sortedLE_cons] at hR
    have hsp := bump_split_equivariance p hR.1 hR.2.1.2 hleA hxy hR.2.1.1
    exact ⟨by simpa [hout] using hsp.1, by simpa [hout] using hsp.2.1⟩

/-- **Single-row bump crystal equivariance for `ε`**. -/
theorem standardCrystal_wordCrystal_ε_rowBump {n : ℕ} (p : (diagonalRootBase.{u} n).support)
    (x : Fin (n + 1)) {R : List (Fin (n + 1))} (hR : R.SortedLE) :
    (standardCrystal.{u} n).wordCrystal.ε p (x :: R.reverse) =
      (standardCrystal.{u} n).wordCrystal.ε p
        ((rowBump x R).1.reverse ++ (rowBump x R).2.toList) := (rowBump_ε_φ p x hR).1

/-- **Single-row bump crystal equivariance for `φ`**. -/
theorem standardCrystal_wordCrystal_φ_rowBump {n : ℕ} (p : (diagonalRootBase.{u} n).support)
    (x : Fin (n + 1)) {R : List (Fin (n + 1))} (hR : R.SortedLE) :
    (standardCrystal.{u} n).wordCrystal.φ p (x :: R.reverse) =
      (standardCrystal.{u} n).wordCrystal.φ p
        ((rowBump x R).1.reverse ++ (rowBump x R).2.toList) := (rowBump_ε_φ p x hR).2

/-- Raising is defined on `x :: R.reverse` iff it is defined on the bumped output word. -/
theorem standardCrystal_wordCrystal_e_rowBump_isSome_iff {n : ℕ}
    (p : (diagonalRootBase.{u} n).support) (x : Fin (n + 1)) {R : List (Fin (n + 1))}
    (hR : R.SortedLE) :
    ((standardCrystal.{u} n).wordCrystal.e p (x :: R.reverse)).isSome ↔
      ((standardCrystal.{u} n).wordCrystal.e p
        ((rowBump x R).1.reverse ++ (rowBump x R).2.toList)).isSome := by
  rw [Option.isSome_iff_ne_none, Option.isSome_iff_ne_none,
    (standardCrystal.{u} n).wordCrystal.e_ne_none_iff,
    (standardCrystal.{u} n).wordCrystal.e_ne_none_iff,
    standardCrystal_wordCrystal_ε_rowBump p x hR]

/-- **Single-row bump crystal equivariance for `e`**. -/
theorem standardCrystal_wordCrystal_e_rowBump {n : ℕ} (p : (diagonalRootBase.{u} n).support)
    {x x₁ : Fin (n + 1)} {R R₁ : List (Fin (n + 1))} (hR : R.SortedLE)
    (he : (standardCrystal.{u} n).wordCrystal.e p (x :: R.reverse) = some (x₁ :: R₁.reverse)) :
    R₁.SortedLE ∧ ((rowBump x R).2 = none ↔ (rowBump x₁ R₁).2 = none) ∧
      (standardCrystal.{u} n).wordCrystal.e p
        ((rowBump x R).1.reverse ++ (rowBump x R).2.toList) =
        some ((rowBump x₁ R₁).1.reverse ++ (rowBump x₁ R₁).2.toList) := by
  cases hb : (rowBump x R).2 with
  | none =>
    have hle : ∀ z ∈ R, z ≤ x := (rowBump_snd_eq_none_iff x R).mp hb
    have hRx_s : (R ++ [x]).SortedLE := List.sortedLE_append.mpr
      ⟨hR, List.sortedLE_cons.mpr ⟨by simp, List.sortedLE_nil⟩,
        fun z hz w hw ↦ (List.mem_singleton.mp hw) ▸ hle z hz⟩
    have he' : (standardCrystal.{u} n).wordCrystal.e p (R ++ [x]).reverse =
        some (R₁ ++ [x₁]).reverse := by simpa using he
    obtain ⟨S₁, hS₁_s, _, hS₁_rev⟩ :=
      exists_sortedLE_of_standardCrystal_wordCrystal_e_reverse hRx_s he'
    rw [← List.reverse_injective hS₁_rev, List.sortedLE_append] at hS₁_s
    have hle1 : ∀ z ∈ R₁, z ≤ x₁ := fun z hz ↦ hS₁_s.2.2 z hz x₁ List.mem_cons_self
    have hb1 : (rowBump x₁ R₁).2 = none := (rowBump_snd_eq_none_iff x₁ R₁).mpr hle1
    refine ⟨hS₁_s.1, by simp [hb1], ?_⟩
    rw [rowBump_of_forall_le x R hle, rowBump_of_forall_le x₁ R₁ hle1]; simpa using he
  | some y =>
    obtain ⟨A, B, rfl, hout, hleA, hxy⟩ :=
      (rowBump_eq_some_iff x y R (rowBump x R).1).mp (Prod.ext rfl hb)
    rw [List.sortedLE_append, List.sortedLE_cons] at hR
    obtain ⟨hR₁_s, hb1_ne, he_out⟩ :=
      (bump_split_equivariance p hR.1 hR.2.1.2 hleA hxy hR.2.1.1).2.2 x₁ R₁ he
    exact ⟨hR₁_s, iff_of_false (by simp) hb1_ne, by simpa [hout] using he_out⟩

end RowBumpEquivariance

section SchenstedEquivariance

open GeneralLinear List

universe u

/-- The **top-to-bottom, right-to-left reading word** of a list of rows `P`. -/
def rowsReadingWord {α : Type*} (P : List (List α)) : List α := (P.map List.reverse).flatten

/-- Defining equation for `TauCeti.rowsReadingWord`. -/
theorem rowsReadingWord_def {α : Type*} (P : List (List α)) :
    rowsReadingWord P = (P.map List.reverse).flatten := (rfl)

/-- The reading word of the empty row-list is `[]`. -/
@[simp, grind =] theorem rowsReadingWord_nil {α : Type*} :
    rowsReadingWord ([] : List (List α)) = [] := (rfl)

/-- The reading word of `R :: Ps` reverses `R` and prepends it to `rowsReadingWord Ps`. -/
@[simp, grind =] theorem rowsReadingWord_cons {α : Type*} (R : List α) (Ps : List (List α)) :
    rowsReadingWord (R :: Ps) = R.reverse ++ rowsReadingWord Ps := (rfl)

/-- `rowsReadingWord` distributes over concatenation of row-lists. -/
@[simp, grind =] theorem rowsReadingWord_append {α : Type*} (P Q : List (List α)) :
    rowsReadingWord (P ++ Q) = rowsReadingWord P ++ rowsReadingWord Q := by
  simp [rowsReadingWord_def]

/-- The length of `rowsReadingWord P` equals the total number of entries `P.flatten.length`. -/
@[simp, grind =] theorem length_rowsReadingWord {α : Type*} (P : List (List α)) :
    (rowsReadingWord P).length = P.flatten.length := by
  induction P with | nil => simp | cons _ _ ih => simp [ih]

/-- Two row-lists of equal row lengths are equal iff their reading words are equal. -/
theorem rowsReadingWord_eq_iff_of_map_length_eq {α : Type*} {P Q : List (List α)}
    (hlen : P.map List.length = Q.map List.length) :
    rowsReadingWord P = rowsReadingWord Q ↔ P = Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  induction P generalizing Q with
  | nil => cases Q with | nil => rfl | cons _ _ => simp at hlen
  | cons R Ps ih =>
    cases Q with
    | nil => simp at hlen
    | cons S Qs =>
      obtain ⟨hRS_l, hPQ_l⟩ := List.cons.inj hlen
      obtain ⟨hRS, hPsQs⟩ := List.append_inj h (by simp [hRS_l])
      rw [List.reverse_injective hRS, ih hPQ_l hPsQs]

/-- **Row-insertion crystal equivariance for `ε` and `φ`**. -/
theorem standardCrystal_wordCrystal_ε_φ_rowInsert {n : ℕ}
    (p : (diagonalRootBase.{u} n).support) (x : Fin (n + 1)) {P : List (List (Fin (n + 1)))}
    (hP : ∀ R ∈ P, R.SortedLE) :
    (standardCrystal.{u} n).wordCrystal.ε p (x :: rowsReadingWord P) =
        (standardCrystal.{u} n).wordCrystal.ε p (rowsReadingWord (rowInsert x P)) ∧
      (standardCrystal.{u} n).wordCrystal.φ p (x :: rowsReadingWord P) =
        (standardCrystal.{u} n).wordCrystal.φ p (rowsReadingWord (rowInsert x P)) := by
  induction P generalizing x with | nil => simp | cons R Ps ih =>
    have hRs := hP R List.mem_cons_self
    have hPs : ∀ S ∈ Ps, S.SortedLE := fun S hS ↦ hP S (List.mem_cons_of_mem _ hS)
    have hbε := standardCrystal_wordCrystal_ε_rowBump p x hRs
    have hbφ := standardCrystal_wordCrystal_φ_rowBump p x hRs
    cases hb : (rowBump x R).2 with
    | none =>
      rw [rowInsert_cons_of_eq_none Ps hb, rowsReadingWord_cons, rowsReadingWord_cons,
        ← List.cons_append, NormalCrystal.wordCrystal_ε_append, NormalCrystal.wordCrystal_φ_append,
        hbε, hbφ]; simp [hb]
    | some y =>
      obtain ⟨ihε, ihφ⟩ := ih y hPs
      rw [rowInsert_cons_of_eq_some Ps hb, rowsReadingWord_cons, rowsReadingWord_cons,
        ← List.cons_append, NormalCrystal.wordCrystal_ε_append, NormalCrystal.wordCrystal_φ_append,
        hbε, hbφ, hb]
      simp only [Option.toList_some, ← NormalCrystal.wordCrystal_ε_append,
        ← NormalCrystal.wordCrystal_φ_append, List.append_assoc, List.singleton_append]
      rw [NormalCrystal.wordCrystal_ε_append, NormalCrystal.wordCrystal_φ_append, ihε, ihφ,
        ← NormalCrystal.wordCrystal_ε_append, ← NormalCrystal.wordCrystal_φ_append]
      exact ⟨rfl, rfl⟩

/-- **Row-insertion crystal equivariance for `e` and insertion index**. -/
theorem standardCrystal_wordCrystal_e_rowInsert {n : ℕ}
    (p : (diagonalRootBase.{u} n).support) {x x₁ : Fin (n + 1)}
    {P P₁ : List (List (Fin (n + 1)))} (hP : ∀ R ∈ P, R.SortedLE) (hP₁ : ∀ R ∈ P₁, R.SortedLE)
    (hlen : P₁.map List.length = P.map List.length)
    (he : (standardCrystal.{u} n).wordCrystal.e p (x :: rowsReadingWord P) =
      some (x₁ :: rowsReadingWord P₁)) :
    rowInsertIndex x₁ P₁ = rowInsertIndex x P ∧
      (standardCrystal.{u} n).wordCrystal.e p (rowsReadingWord (rowInsert x P)) =
        some (rowsReadingWord (rowInsert x₁ P₁)) := by
  induction P generalizing x x₁ P₁ with
  | nil => cases P₁ with | nil => exact ⟨by simp, by simpa using he⟩ | cons _ _ => simp at hlen
  | cons R Ps ih =>
    cases P₁ with
    | nil => simp at hlen
    | cons R₁ Ps₁ =>
      obtain ⟨hRlen, hPslen⟩ := List.cons.inj hlen
      have hRs := hP R List.mem_cons_self
      have hPs : ∀ S ∈ Ps, S.SortedLE := fun S hS ↦ hP S (List.mem_cons_of_mem _ hS)
      have hPs₁ : ∀ S ∈ Ps₁, S.SortedLE := fun S hS ↦ hP₁ S (List.mem_cons_of_mem _ hS)
      rw [rowsReadingWord_cons, ← List.cons_append, rowsReadingWord_cons, ← List.cons_append] at he
      have hbφ := standardCrystal_wordCrystal_φ_rowBump p x hRs
      by_cases hleft : (standardCrystal.{u} n).wordCrystal.ε p (rowsReadingWord Ps) ≤
          (standardCrystal.{u} n).wordCrystal.φ p (x :: R.reverse)
      · rw [(standardCrystal.{u} n).wordCrystal_e_append_of_le hleft] at he
        obtain ⟨u₁, hu₁, heq⟩ := Option.map_eq_some_iff.mp he
        have hu₁_len : u₁.length = R₁.length + 1 := by
          simpa [hRlen] using (standardCrystal.{u} n).length_of_wordCrystal_e_eq_some hu₁
        obtain ⟨z₁, zs₁, rfl⟩ : ∃ z₁ zs₁, u₁ = z₁ :: zs₁ := by
          cases u₁ with | nil => simp at hu₁_len | cons z₁ zs₁ => exact ⟨z₁, zs₁, rfl⟩
        obtain ⟨rfl, hzs_eq⟩ := List.cons.inj heq
        obtain ⟨rfl, hPs_eq⟩ := List.append_inj hzs_eq
          (by rw [List.length_reverse]; exact Nat.succ.inj hu₁_len)
        obtain rfl : Ps = Ps₁ := (rowsReadingWord_eq_iff_of_map_length_eq hPslen.symm).mp hPs_eq
        obtain ⟨_, hnone_iff, he_bump⟩ := standardCrystal_wordCrystal_e_rowBump p hRs hu₁
        cases hb : (rowBump x R).2 with
        | none =>
          have hb₁ := hnone_iff.mp hb
          have hφ' : (standardCrystal.{u} n).wordCrystal.φ p (x :: R.reverse) =
              (standardCrystal.{u} n).wordCrystal.φ p (rowBump x R).1.reverse := by
            simpa [hb] using hbφ
          refine ⟨by simp [rowInsertIndex_cons_of_eq_none, hb, hb₁], ?_⟩
          rw [rowInsert_cons_of_eq_none _ hb, rowInsert_cons_of_eq_none _ hb₁, rowsReadingWord_cons,
            rowsReadingWord_cons, (standardCrystal.{u} n).wordCrystal_e_append_of_le (by omega)]
          simpa [hb, hb₁] using congrArg (Option.map (· ++ rowsReadingWord Ps)) he_bump
        | some y =>
          obtain ⟨y₁, hb₁⟩ := Option.ne_none_iff_exists'.mp fun h0 ↦
            Option.some_ne_none y (hb.symm.trans (hnone_iff.mpr h0))
          rw [hb, hb₁, Option.toList_some, Option.toList_some] at he_bump
          have hφ' : (standardCrystal.{u} n).wordCrystal.φ p (x :: R.reverse) =
              (standardCrystal.{u} n).wordCrystal.φ p ((rowBump x R).1.reverse ++ [y]) := by
            simpa [hb] using hbφ
          have he_mid : (standardCrystal.{u} n).wordCrystal.e p
              ((rowBump x R).1.reverse ++ (y :: rowsReadingWord Ps)) =
              some ((rowBump z₁ R₁).1.reverse ++ (y₁ :: rowsReadingWord Ps)) := by
            rw [show (rowBump x R).1.reverse ++ (y :: rowsReadingWord Ps) =
                ((rowBump x R).1.reverse ++ [y]) ++ rowsReadingWord Ps by simp,
              (standardCrystal.{u} n).wordCrystal_e_append_of_le (by omega), he_bump]; simp
          have hrlen : (rowBump x R).1.reverse.length = (rowBump z₁ R₁).1.reverse.length := by
            have h2 := length_rowBump x R; have h3 := length_rowBump z₁ R₁
            rw [hb] at h2; rw [hb₁] at h3; simp at h2 h3 ⊢; omega
          by_cases hsub : (standardCrystal.{u} n).wordCrystal.ε p (y :: rowsReadingWord Ps) ≤
              (standardCrystal.{u} n).wordCrystal.φ p (rowBump x R).1.reverse
          · rw [(standardCrystal.{u} n).wordCrystal_e_append_of_le hsub] at he_mid
            obtain ⟨v₁, hv₁, hveq⟩ := Option.map_eq_some_iff.mp he_mid
            obtain ⟨rfl, hy_eq⟩ := List.append_inj hveq
              (((standardCrystal.{u} n).length_of_wordCrystal_e_eq_some hv₁).trans hrlen)
            obtain ⟨rfl, _⟩ := List.cons.inj hy_eq
            refine ⟨by simp [rowInsertIndex_cons_of_eq_some, hb, hb₁], ?_⟩
            rw [rowInsert_cons_of_eq_some _ hb, rowInsert_cons_of_eq_some _ hb₁,
              rowsReadingWord_cons, rowsReadingWord_cons,
              (standardCrystal.{u} n).wordCrystal_e_append_of_le
                (by rwa [← (standardCrystal_wordCrystal_ε_φ_rowInsert p y hPs).1]), hv₁]; simp
          · push Not at hsub
            rw [(standardCrystal.{u} n).wordCrystal_e_append_of_lt hsub] at he_mid
            obtain ⟨w_sub, hw_sub, hweq⟩ := Option.map_eq_some_iff.mp he_mid
            obtain ⟨hrow_eq, hw_eq⟩ := List.append_inj hweq hrlen
            obtain ⟨hidx_ih, he_ih⟩ := ih hPs hPs rfl (hw_eq ▸ hw_sub)
            refine ⟨by simp [rowInsertIndex_cons_of_eq_some, hb, hb₁, hidx_ih], ?_⟩
            rw [rowInsert_cons_of_eq_some _ hb, rowInsert_cons_of_eq_some _ hb₁,
              rowsReadingWord_cons, rowsReadingWord_cons,
              (standardCrystal.{u} n).wordCrystal_e_append_of_lt
                (by rwa [← (standardCrystal_wordCrystal_ε_φ_rowInsert p y hPs).1]), he_ih, hrow_eq]
            simp
      · push Not at hleft
        rw [(standardCrystal.{u} n).wordCrystal_e_append_of_lt hleft] at he
        obtain ⟨v₁, hv₁, heq⟩ := Option.map_eq_some_iff.mp he
        obtain ⟨rfl, htail_eq⟩ := List.cons.inj heq
        obtain ⟨hRrev_eq, rfl⟩ := List.append_inj htail_eq (by simp [hRlen])
        obtain rfl : R = R₁ := List.reverse_injective hRrev_eq
        cases hb : (rowBump x R).2 with
        | none =>
          have hφ' : (standardCrystal.{u} n).wordCrystal.φ p (x :: R.reverse) =
              (standardCrystal.{u} n).wordCrystal.φ p (rowBump x R).1.reverse := by
            simpa [hb] using hbφ
          refine ⟨by simp [rowInsertIndex_cons_of_eq_none, hb], ?_⟩
          rw [rowInsert_cons_of_eq_none _ hb, rowInsert_cons_of_eq_none _ hb, rowsReadingWord_cons,
            rowsReadingWord_cons, (standardCrystal.{u} n).wordCrystal_e_append_of_lt (by omega),
            hv₁]; simp
        | some y =>
          have hφ_bump : (standardCrystal.{u} n).wordCrystal.φ p ((rowBump x R).1.reverse ++ [y]) =
              (standardCrystal.{u} n).wordCrystal.φ p (x :: R.reverse) := by
            simpa [hb] using hbφ.symm
          rw [NormalCrystal.wordCrystal_φ_append, NormalCrystal.wordCrystal_φ_singleton,
            NormalCrystal.wordCrystal_ε_singleton] at hφ_bump
          obtain ⟨hidx_ih, he_ih⟩ := ih (x := y) (x₁ := y) hPs hPs₁ hPslen (by
            rw [(standardCrystal.{u} n).wordCrystal_e_cons_of_lt (by omega), hv₁]; simp)
          refine ⟨by rw [rowInsertIndex_cons_of_eq_some _ hb,
            rowInsertIndex_cons_of_eq_some _ hb, hidx_ih], ?_⟩
          rw [rowInsert_cons_of_eq_some _ hb, rowInsert_cons_of_eq_some _ hb, rowsReadingWord_cons,
            rowsReadingWord_cons, (standardCrystal.{u} n).wordCrystal_e_append_of_lt (by
              rw [← (standardCrystal_wordCrystal_ε_φ_rowInsert p y hPs).1,
                NormalCrystal.wordCrystal_ε_cons]; omega), he_ih]; simp

private lemma foldl_rowInsert_take_of_isRowAbove {α : Type*} [LinearOrder α]
    {R Q₀ : List α} (hR : R.SortedLE) (Qs : List (List α)) (habove : R.IsRowAbove Q₀) :
    ∀ k ≤ Q₀.length, (R.take k).foldl (fun T x ↦ rowInsert x T) (Q₀ :: Qs) =
      (R.take k ++ Q₀.drop k) :: (Q₀.take k).foldl (fun T x ↦ rowInsert x T) Qs := by
  intro k hk; induction k with
  | zero => simp
  | succ k ih =>
    have hkR : k < R.length := lt_of_lt_of_le hk habove.length_le
    rw [show R.take (k + 1) = R.take k ++ [R[k]] by
        rw [take_add_one, getElem?_eq_getElem hkR, Option.toList_some],
      show Q₀.take (k + 1) = Q₀.take k ++ [Q₀[k]] by
        rw [take_add_one, getElem?_eq_getElem hk, Option.toList_some],
      foldl_append, foldl_cons, foldl_nil, foldl_append, foldl_cons, foldl_nil,
      ih (Nat.le_of_succ_le hk), drop_eq_getElem_cons hk]
    have hpre : ∀ z ∈ R.take k, z ≤ R[k] := by
      have hRs := hR
      rw [show R = R.take k ++ R[k] :: R.drop (k + 1) by
        rw [← drop_eq_getElem_cons hkR, take_append_drop], sortedLE_append] at hRs
      exact fun z hz ↦ hRs.2.2 z hz R[k] mem_cons_self
    have hbump : rowBump R[k] (R.take k ++ Q₀[k] :: Q₀.drop (k + 1)) =
        (R.take k ++ R[k] :: Q₀.drop (k + 1), some Q₀[k]) := by
      rw [rowBump_append _ _ _ hpre, rowBump_cons_of_lt _ (habove.getElem_lt k hkR hk)]
    rw [rowInsert_cons_of_eq_some _ (congrArg Prod.snd hbump),
      congrArg Prod.fst hbump, append_assoc, singleton_append]

private lemma foldl_rowInsert_append_of_sortedLE {α : Type*} [LinearOrder α]
    (Qs : List (List α)) (pre suf : List α) (hsuf : (pre ++ suf).SortedLE) :
    suf.foldl (fun T x ↦ rowInsert x T) (pre :: Qs) = (pre ++ suf) :: Qs := by
  induction suf generalizing pre with | nil => simp | cons x suf ihs =>
    have hprex : ∀ z ∈ pre, z ≤ x := fun z hz ↦ (sortedLE_append.mp hsuf).2.2 z hz x mem_cons_self
    have hb : (rowBump x pre).2 = none := (rowBump_snd_eq_none_iff x pre).mpr hprex
    simp only [foldl_cons, rowInsert_cons_of_eq_none Qs hb, rowBump_of_forall_le x pre hprex]
    simpa [append_assoc] using ihs (pre ++ [x]) (by rwa [append_assoc, singleton_append])

private lemma foldl_rowInsert_of_isRowAbove {α : Type*} [LinearOrder α]
    {R : List α} (hRne : R ≠ []) (hR : R.SortedLE) {Q : List (List α)} (hQ : Q.IsTableauRows)
    (habove : R.IsRowAbove (Q.headD [])) :
    R.foldl (fun T x ↦ rowInsert x T) Q = R :: Q := by
  induction Q generalizing R with
  | nil =>
    obtain ⟨r₀, rs, rfl⟩ := exists_cons_of_ne_nil hRne
    simpa [foldl_cons, rowInsert_nil] using
      foldl_rowInsert_append_of_sortedLE [] [r₀] rs (show ([r₀] ++ rs).SortedLE from hR)
  | cons Q₀ Qs ih =>
    obtain ⟨hQ₀ne, hQ₀s, hQ₀above, hQs⟩ := isTableauRows_cons.mp hQ
    simp only [headD_cons] at habove
    conv_lhs => rw [(take_append_drop Q₀.length R).symm]
    rw [foldl_append, foldl_rowInsert_take_of_isRowAbove hR Qs habove Q₀.length le_rfl]
    simp only [drop_length, append_nil, take_length]
    rw [ih hQ₀ne hQ₀s hQs hQ₀above]
    simpa [take_append_drop] using foldl_rowInsert_append_of_sortedLE (Q₀ :: Qs)
      (R.take Q₀.length) (R.drop Q₀.length) (by rwa [take_append_drop])

/-- **Reading-word section of Robinson--Schensted**. -/
theorem robinsonSchensted_fst_reverse_rowsReadingWord {α : Type*} [LinearOrder α]
    {P : List (List α)} (hP : P.IsTableauRows) :
    (robinsonSchensted (rowsReadingWord P).reverse).1 = P := by
  have hfst : ∀ u v : List α, (robinsonSchensted (u ++ v)).1 =
      v.foldl (fun T x ↦ rowInsert x T) (robinsonSchensted u).1 := fun u v ↦ by
    induction v using reverseRecOn with
    | nil => simp
    | append_singleton v x ih => simp [← append_assoc, robinsonSchensted_append_singleton, ih]
  induction P with | nil => simp | cons R Ps ih =>
    obtain ⟨hRne, hRs, habove, hPs⟩ := isTableauRows_cons.mp hP
    rw [show (rowsReadingWord (R :: Ps)).reverse = (rowsReadingWord Ps).reverse ++ R by simp,
      hfst, ih hPs, foldl_rowInsert_of_isRowAbove hRne hRs hPs habove]

/-- **Robinson--Schensted invariance of `ε` and `φ`**. -/
theorem standardCrystal_wordCrystal_ε_φ_robinsonSchensted {n : ℕ}
    (p : (diagonalRootBase.{u} n).support) (w : List (Fin (n + 1))) :
    (standardCrystal.{u} n).wordCrystal.ε p w =
        (standardCrystal.{u} n).wordCrystal.ε p
          (rowsReadingWord (robinsonSchensted w.reverse).1) ∧
      (standardCrystal.{u} n).wordCrystal.φ p w =
        (standardCrystal.{u} n).wordCrystal.φ p
          (rowsReadingWord (robinsonSchensted w.reverse).1) := by
  induction w with | nil => simp | cons x u ih =>
    obtain ⟨ihε, ihφ⟩ := ih
    obtain ⟨hins_ε, hins_φ⟩ := standardCrystal_wordCrystal_ε_φ_rowInsert.{u} p x
      (isTableauRows_robinsonSchensted_fst u.reverse).sortedLE
    rw [List.reverse_cons, robinsonSchensted_append_singleton, ← hins_ε, ← hins_φ]
    simp [ihε, ihφ]

private lemma lt_length_iff_pos_getD_length {γ : Type*} {R : List (List γ)}
    (hR : [] ∉ R) (k : ℕ) : k < R.length ↔ 0 < (R.getD k []).length :=
  ⟨fun hk ↦ List.getD_eq_getElem R [] hk ▸
      List.length_pos_iff.mpr fun hnil ↦ hR (hnil ▸ List.getElem_mem hk),
   fun hpos ↦ not_le.mp fun hge ↦ by rw [List.getD_eq_default _ _ hge] at hpos; simp at hpos⟩

private lemma map_length_eq_of_getD_length_eq {α β : Type*} {P : List (List α)} {Q : List (List β)}
    (hP : [] ∉ P) (hQ : [] ∉ Q)
    (hgetD : ∀ k, (P.getD k []).length = (Q.getD k []).length) :
    P.map List.length = Q.map List.length := by
  have hlen : P.length = Q.length := le_antisymm
    (not_lt.mp fun h ↦ (Nat.lt_irrefl _) ((lt_length_iff_pos_getD_length hQ _).mpr
      (hgetD _ ▸ (lt_length_iff_pos_getD_length hP _).mp h)))
    (not_lt.mp fun h ↦ (Nat.lt_irrefl _) ((lt_length_iff_pos_getD_length hP _).mpr
      (hgetD _ ▸ (lt_length_iff_pos_getD_length hQ _).mp h)))
  refine List.ext_getElem (by simp [hlen]) fun k hk1 hk2 ↦ ?_
  simp only [List.getElem_map]
  rw [← List.getD_eq_getElem _ [] (by simpa using hk1),
    ← List.getD_eq_getElem _ [] (by simpa using hk2), hgetD]

/-- Equal recording words yield equal row-length profiles of Robinson--Schensted insertion
tableaux. -/
theorem robinsonSchensted_fst_map_length_eq_of_snd_eq {α β : Type*} [LinearOrder α] [LinearOrder β]
    {u : List α} {v : List β} (h : (robinsonSchensted u).2 = (robinsonSchensted v).2) :
    (robinsonSchensted u).1.map List.length = (robinsonSchensted v).1.map List.length :=
  map_length_eq_of_getD_length_eq (isTableauRows_robinsonSchensted_fst u).nil_notMem
    (isTableauRows_robinsonSchensted_fst v).nil_notMem fun k ↦ by
      rw [length_getD_robinsonSchensted_fst, length_getD_robinsonSchensted_fst, h]

/-- **Robinson--Schensted commutation and recording-word invariance for `e`**. -/
theorem standardCrystal_wordCrystal_e_robinsonSchensted {n : ℕ}
    {p : (diagonalRootBase.{u} n).support} {w w' : List (Fin (n + 1))}
    (he : (standardCrystal.{u} n).wordCrystal.e p w = some w') :
    (standardCrystal.{u} n).wordCrystal.e p
        (rowsReadingWord (robinsonSchensted w.reverse).1) =
      some (rowsReadingWord (robinsonSchensted w'.reverse).1) ∧
      (robinsonSchensted w'.reverse).2 = (robinsonSchensted w.reverse).2 := by
  induction w generalizing w' with | nil => simp at he | cons x u ih =>
    have hlen_w' := (standardCrystal.{u} n).length_of_wordCrystal_e_eq_some he
    obtain ⟨x₁, u₁, rfl⟩ : ∃ x₁ u₁, w' = x₁ :: u₁ := by
      cases w' with | nil => simp at hlen_w' | cons x₁ u₁ => exact ⟨x₁, u₁, rfl⟩
    have hPu := isTableauRows_robinsonSchensted_fst u.reverse
    have hPu₁ := isTableauRows_robinsonSchensted_fst u₁.reverse
    obtain ⟨ihε, _⟩ := standardCrystal_wordCrystal_ε_φ_robinsonSchensted.{u} p u
    by_cases hact : (standardCrystal.{u} n).wordCrystal.ε p u ≤ (standardCrystal.{u} n).φ p x
    · rw [(standardCrystal.{u} n).wordCrystal_e_cons_of_le hact] at he
      obtain ⟨z, hz, hcons⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨rfl, rfl⟩ := List.cons.inj hcons
      obtain ⟨hidx, he_ins⟩ := standardCrystal_wordCrystal_e_rowInsert p hPu.sortedLE
        hPu.sortedLE rfl
        (by rw [(standardCrystal.{u} n).wordCrystal_e_cons_of_le (ihε ▸ hact), hz]; rfl)
      rw [List.reverse_cons, List.reverse_cons, robinsonSchensted_append_singleton,
        robinsonSchensted_append_singleton]
      exact ⟨he_ins, by rw [hidx]⟩
    · push Not at hact
      rw [(standardCrystal.{u} n).wordCrystal_e_cons_of_lt hact] at he
      obtain ⟨v₁, hv₁, hcons⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨rfl, rfl⟩ := List.cons.inj hcons
      obtain ⟨he_ih, hrec_ih⟩ := ih hv₁
      have hlen_rows := robinsonSchensted_fst_map_length_eq_of_snd_eq hrec_ih
      obtain ⟨hidx, he_ins⟩ := standardCrystal_wordCrystal_e_rowInsert p hPu.sortedLE
        hPu₁.sortedLE hlen_rows
        (by rw [(standardCrystal.{u} n).wordCrystal_e_cons_of_lt (ihε ▸ hact), he_ih]; rfl)
      rw [List.reverse_cons, List.reverse_cons, robinsonSchensted_append_singleton,
        robinsonSchensted_append_singleton]
      exact ⟨he_ins, by rw [hrec_ih, hidx]⟩

/-- Raising vanishes on `w` iff it vanishes on `rowsReadingWord (robinsonSchensted w.reverse).1`. -/
theorem standardCrystal_wordCrystal_e_robinsonSchensted_eq_none_iff {n : ℕ}
    (p : (diagonalRootBase.{u} n).support) (w : List (Fin (n + 1))) :
    (standardCrystal.{u} n).wordCrystal.e p w = none ↔
      (standardCrystal.{u} n).wordCrystal.e p
        (rowsReadingWord (robinsonSchensted w.reverse).1) = none := by
  rw [← (standardCrystal.{u} n).wordCrystal.ε_eq_zero_iff,
    ← (standardCrystal.{u} n).wordCrystal.ε_eq_zero_iff,
    (standardCrystal_wordCrystal_ε_φ_robinsonSchensted p w).1]

/-- **Robinson--Schensted commutation and recording-word invariance for `f`**. -/
theorem standardCrystal_wordCrystal_f_robinsonSchensted {n : ℕ}
    {p : (diagonalRootBase.{u} n).support} {w w' : List (Fin (n + 1))}
    (hf : (standardCrystal.{u} n).wordCrystal.f p w = some w') :
    (standardCrystal.{u} n).wordCrystal.f p
        (rowsReadingWord (robinsonSchensted w.reverse).1) =
      some (rowsReadingWord (robinsonSchensted w'.reverse).1) ∧
      (robinsonSchensted w'.reverse).2 = (robinsonSchensted w.reverse).2 := by
  obtain ⟨he_rs, hrec⟩ := standardCrystal_wordCrystal_e_robinsonSchensted
    ((standardCrystal.{u} n).wordCrystal.f_eq_some_iff.mp hf)
  exact ⟨(standardCrystal.{u} n).wordCrystal.f_eq_some_iff.mpr he_rs, hrec.symm⟩

/-- Lowering vanishes on `w` iff on `rowsReadingWord (robinsonSchensted w.reverse).1`. -/
theorem standardCrystal_wordCrystal_f_robinsonSchensted_eq_none_iff {n : ℕ}
    (p : (diagonalRootBase.{u} n).support) (w : List (Fin (n + 1))) :
    (standardCrystal.{u} n).wordCrystal.f p w = none ↔
      (standardCrystal.{u} n).wordCrystal.f p
        (rowsReadingWord (robinsonSchensted w.reverse).1) = none := by
  rw [← (standardCrystal.{u} n).wordCrystal.φ_eq_zero_iff,
    ← (standardCrystal.{u} n).wordCrystal.φ_eq_zero_iff,
    (standardCrystal_wordCrystal_ε_φ_robinsonSchensted p w).2]

end SchenstedEquivariance

end TauCeti
