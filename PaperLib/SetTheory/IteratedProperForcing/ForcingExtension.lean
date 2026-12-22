module

public import PaperLib.SetTheory.IteratedProperForcing.ForcingSyntax

/-!
# Forcing Calculus, Generic Extension $\mathrm{ZF}$ Axioms, and Minimality

Syntactic forcing calculus, parameter abstraction, $\mathrm{ZF}$ axioms, and minimality for
generic extensions `M.genericExtension G`.

## Main declarations

- `ZFSet.isOrdinal_sUnion`, `ZFSet.forcesEq_refl`, `ZFSet.forcesEq_trans`,
  `ZFSet.forcesMem_congr_left`, `ZFSet.forcesEq_checkName_iff`, `ZFSet.forcesMem_checkName_iff`,
  `ZFSet.rank_nameVal_le`, `ZFSet.pairName`, `ZFSet.nameVal_pairName`.
- `ZFClass.forces_not_iff`, `ZFClass.forces_inf_iff`, `ZFClass.forces_ex_iff`, `ZFClass.bdMem0`,
  `ZFClass.abstract_boundedFormula`, `ZFClass.abstract_boundedFormula_genericExtension`.
- `ZFClass.subset_genericExtension`, `ZFClass.isTransitiveClass_genericExtension`,
  `ZFClass.toZFSet_mem_genericExtension_iff`, `ZFClass.satisfiesComprehension_genericExtension`,
  `ZFClass.isRudimentaryClosed_genericExtension`, `ZFClass.satisfiesPowerset_genericExtension`,
  `ZFClass.satisfiesReplacement_genericExtension`, `ZFClass.isZFModel_genericExtension`,
  `ZFClass.exists_gSet_and_minimal`.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Ordinal

/-! ### 1. Syntactic Forcing Calculus -/

namespace ZFSet

/-- The union of a set of ordinals is an ordinal. -/
theorem isOrdinal_sUnion {A : ZFSet.{u}} (h : ∀ z ∈ A, z.IsOrdinal) : A.sUnion.IsOrdinal := by
  rw [isOrdinal_iff_forall_mem_isTransitive]
  refine ⟨fun u hu v hvu ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨α, hαA, huα⟩ := mem_sUnion.mp hu
    exact mem_sUnion.mpr ⟨α, hαA, (h α hαA).isTransitive.mem_trans hvu huα⟩
  · obtain ⟨α, hαA, huα⟩ := mem_sUnion.mp hu
    exact ((h α hαA).mem huα).isTransitive

/-- Reflexivity of weak equality forcing: every condition `p ∈ pSet` forces `τ = τ`. -/
theorem forcesEq_refl {pSet leSet one p : ZFSet.{u}} (hP : IsZFForcingPoset pSet leSet one)
    (hp : p ∈ pSet) (τ : ZFSet.{u}) : ForcesEq pSet leSet p τ τ := by
  induction τ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction
    generalizing p with
  | h τ ih =>
    refine forcesEq_iff.mpr ⟨hp,
      fun σ s hσ q hq _ hqs ↦ ⟨q, hq, hP.2.2.1 q hq, σ, s, hσ, hqs,
        ih σ (rank_lt_of_pair_mem hσ) hq⟩,
      fun σ s hσ q hq _ hqs ↦ ⟨q, hq, hP.2.2.1 q hq, σ, s, hσ, hqs,
        ih σ (rank_lt_of_pair_mem hσ) hq⟩⟩

/-- Transitivity of weak equality forcing: `p ⊩* (τ₁ = τ₂)` and `p ⊩* (τ₂ = τ₃)` imply
`p ⊩* (τ₁ = τ₃)`. -/
theorem forcesEq_trans {pSet leSet one p τ₁ τ₂ τ₃ : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one)
    (h12 : ForcesEq pSet leSet p τ₁ τ₂) (h23 : ForcesEq pSet leSet p τ₂ τ₃) :
    ForcesEq pSet leSet p τ₁ τ₃ := by
  induction τ₁ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction
    generalizing p τ₂ τ₃ with
  | h τ₁ ih =>
    obtain ⟨hp, h12a, h12b⟩ := forcesEq_iff.mp h12
    obtain ⟨_, h23a, h23b⟩ := forcesEq_iff.mp h23
    refine forcesEq_iff.mpr ⟨hp, fun σ s hσ q hq hqp hqs ↦ ?_, fun ρ u hρ q hq hqp hqu ↦ ?_⟩
    · obtain ⟨r₁, hr₁, hr₁q, π, t, hπ, hr₁t, hEq1⟩ := h12a σ s hσ q hq hqp hqs
      obtain ⟨r₂, hr₂, hr₂r₁, ρ, u, hρ, hr₂u, hEq2⟩ :=
        h23a π t hπ r₁ hr₁ (hP.2.2.2.1 r₁ hr₁ q hq p hp hr₁q hqp) hr₁t
      exact ⟨r₂, hr₂, hP.2.2.2.1 r₂ hr₂ r₁ hr₁ q hq hr₂r₁ hr₁q, ρ, u, hρ, hr₂u,
        ih σ (rank_lt_of_pair_mem hσ) (hEq1.mono hP hr₂ hr₂r₁) hEq2⟩
    · obtain ⟨r₁, hr₁, hr₁q, π, t, hπ, hr₁t, hEq2⟩ := h23b ρ u hρ q hq hqp hqu
      obtain ⟨r₂, hr₂, hr₂r₁, σ, s, hσ, hr₂s, hEq1⟩ :=
        h12b π t hπ r₁ hr₁ (hP.2.2.2.1 r₁ hr₁ q hq p hp hr₁q hqp) hr₁t
      exact ⟨r₂, hr₂, hP.2.2.2.1 r₂ hr₂ r₁ hr₁ q hq hr₂r₁ hr₁q, σ, s, hσ, hr₂s,
        ih σ (rank_lt_of_pair_mem hσ) hEq1 (hEq2.mono hP hr₂ hr₂r₁)⟩

/-- Left congruence of weak membership forcing with respect to weak equality forcing. -/
theorem forcesMem_congr_left {pSet leSet one p τ₁ τ₂ σ : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one)
    (hmem : ForcesMem pSet leSet p τ₁ σ) (hEq : ForcesEq pSet leSet p τ₁ τ₂) :
    ForcesMem pSet leSet p τ₂ σ := by
  refine ⟨hmem.1, fun q hq hqp ↦ ?_⟩
  obtain ⟨r, hr, hrq, π, t, hπ, hrt, hEq'⟩ := hmem.2 q hq hqp
  exact ⟨r, hr, hrq, π, t, hπ, hrt, forcesEq_trans hP
    (forcesEq_symm (hEq.mono hP hr (hP.2.2.2.1 r hr q hq p hmem.1 hrq hqp))) hEq'⟩

/-- A condition forces equality of two canonical check-names iff it belongs to `pSet` and the
underlying sets are equal. -/
theorem forcesEq_checkName_iff {pSet leSet one p a b : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one) :
    ForcesEq pSet leSet p (checkName one a) (checkName one b) ↔ p ∈ pSet ∧ a = b := by
  refine ⟨fun hfe ↦ ⟨hfe.mem_pSet, ?_⟩, fun ⟨hp, h⟩ ↦ h ▸ forcesEq_refl hP hp _⟩
  induction a using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction
    generalizing p b with
  | h a ih =>
    obtain ⟨hp, h1, h2⟩ := forcesEq_iff.mp hfe
    ext z
    constructor
    · intro hza
      obtain ⟨_, _, _, π, _, hπ, _, hEq⟩ :=
        h1 _ one (mem_checkName_iff.mpr ⟨z, hza, rfl⟩) p hp (hP.2.2.1 p hp) (hP.2.2.2.2 p hp)
      obtain ⟨w, hwb, hpair⟩ := mem_checkName_iff.mp hπ
      obtain ⟨rfl, _⟩ := pair_injective hpair
      exact (ih z (rank_lt_of_mem hza) hEq) ▸ hwb
    · intro hzb
      obtain ⟨_, _, _, σ, _, hσ, _, hEq⟩ :=
        h2 _ one (mem_checkName_iff.mpr ⟨z, hzb, rfl⟩) p hp (hP.2.2.1 p hp) (hP.2.2.2.2 p hp)
      obtain ⟨w, hwa, hpair⟩ := mem_checkName_iff.mp hσ
      obtain ⟨rfl, _⟩ := pair_injective hpair
      exact (ih w (rank_lt_of_mem hwa) hEq) ▸ hwa

/-- A condition forces membership between two canonical check-names iff it belongs to `pSet` and
the membership holds in the ground universe. -/
theorem forcesMem_checkName_iff {pSet leSet one p a b : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one) :
    ForcesMem pSet leSet p (checkName one a) (checkName one b) ↔ p ∈ pSet ∧ a ∈ b := by
  constructor
  · intro hfm
    obtain ⟨_, _, _, π, _, hπ, _, hEq⟩ := hfm.2 p hfm.1 (hP.2.2.1 p hfm.1)
    obtain ⟨w, hwb, hpair⟩ := mem_checkName_iff.mp hπ
    obtain ⟨rfl, _⟩ := pair_injective hpair
    exact ⟨hfm.1, ((forcesEq_checkName_iff hP).mp hEq).2 ▸ hwb⟩
  · rintro ⟨hp, hab⟩
    exact ⟨hp, fun q hq _ ↦ ⟨q, hq, hP.2.2.1 q hq, checkName one a, one,
      mem_checkName_iff.mpr ⟨a, hab, rfl⟩, hP.2.2.2.2 q hq, forcesEq_refl hP hq _⟩⟩

/-- Evaluating a forcing name cannot increase its von Neumann rank: `(nameVal G τ).rank ≤ τ.rank`.
-/
theorem rank_nameVal_le (G : Set ZFSet.{u}) (τ : ZFSet.{u}) :
    (nameVal G τ).rank ≤ τ.rank := by
  induction τ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h τ ih =>
    refine rank_le_iff.mpr fun y hy ↦ ?_
    obtain ⟨σ, _, _, hσ, rfl⟩ := mem_nameVal_iff.mp hy
    exact (ih σ (rank_lt_of_pair_mem hσ)).trans_lt (rank_lt_of_pair_mem hσ)

theorem nameVal_upair {G : Set ZFSet.{u}} {one : ZFSet.{u}} (hone : one ∈ G) (a b : ZFSet.{u}) :
    nameVal G {pair a one, pair b one} = {nameVal G a, nameVal G b} := by
  ext z
  simp only [mem_nameVal_iff, mem_insert_iff, mem_singleton]
  constructor
  · rintro ⟨σ, _, _, hEq | hEq, hval⟩
    · exact .inl (hval.symm.trans (congrArg (nameVal G) (pair_injective hEq).1))
    · exact .inr (hval.symm.trans (congrArg (nameVal G) (pair_injective hEq).1))
  · rintro (rfl | rfl)
    · exact ⟨a, one, hone, .inl rfl, rfl⟩
    · exact ⟨b, one, hone, .inr rfl, rfl⟩

/-- Canonical forcing name for the Kuratowski ordered pair `⟨val_G a, val_G b⟩`. -/
def pairName (one a b : ZFSet.{u}) : ZFSet.{u} :=
  {pair {pair a one} one, pair {pair a one, pair b one} one}

/-- Evaluating `pairName one a b` along any filter containing `one` yields the Kuratowski pair
`pair (nameVal G a) (nameVal G b)`. -/
@[simp]
theorem nameVal_pairName {G : Set ZFSet.{u}} {one : ZFSet.{u}} (hone : one ∈ G)
    (a b : ZFSet.{u}) :
    nameVal G (pairName one a b) = pair (nameVal G a) (nameVal G b) := by
  have hsing : ∀ x : ZFSet.{u}, nameVal G {pair x one} = {nameVal G x} := fun x ↦ by
    have h := nameVal_upair hone x x
    simpa [ZFSet.ext_iff] using h
  rw [pairName, nameVal_upair hone, hsing, nameVal_upair hone, pair]

end ZFSet

namespace ZFClass

/-- Semantic unfolding of weak forcing for negated formulas `φ.not`. -/
theorem forces_not_iff {M : ZFClass.{u}} {pSet leSet one p : ZFSet.{u}}
    {n : ℕ} {φ : Language.set.BoundedFormula Empty n} {τ : Fin n → M} :
    Forces M pSet leSet one p φ.not τ ↔
      p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet → ¬ Forces M pSet leSet one q φ τ := by
  change Forces M pSet leSet one p (φ.imp .falsum) τ ↔ _
  rw [forces_imp]; rfl

/-- Weak forcing distributes over conjunction `φ ⊓ ψ`. -/
theorem forces_inf_iff {M : ZFClass.{u}} {pSet leSet one p : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    {n : ℕ} {φ ψ : Language.set.BoundedFormula Empty n} {τ : Fin n → M} :
    Forces M pSet leSet one p (φ ⊓ ψ) τ ↔
      Forces M pSet leSet one p φ τ ∧ Forces M pSet leSet one p ψ τ := by
  change Forces M pSet leSet one p (φ.imp ψ.not).not τ ↔ _
  rw [forces_not_iff]
  constructor
  · rintro ⟨hp, hno⟩
    refine ⟨Forces.of_dense hP hp fun q hq hqp ↦ ?_, Forces.of_dense hP hp fun q hq hqp ↦ ?_⟩
    · have hnot := hno q hq hqp; rw [forces_imp] at hnot; push Not at hnot
      obtain ⟨r, hr, hrq, hφ, _⟩ := hnot hq; exact ⟨r, hr, hrq, hφ⟩
    · have hnot := hno q hq hqp; rw [forces_imp] at hnot; push Not at hnot
      obtain ⟨r, hr, hrq, _, hnotψ⟩ := hnot hq; rw [forces_not_iff] at hnotψ; push Not at hnotψ
      obtain ⟨s, hs, hsr, hψ⟩ := hnotψ hr
      exact ⟨s, hs, hP.2.2.2.1 s hs r hr q hq hsr hrq, hψ⟩
  · rintro ⟨hφ, hψ⟩
    refine ⟨hφ.mem_pSet, fun q hq hqp himp ↦ ?_⟩
    rw [forces_imp] at himp
    exact (forces_not_iff.mp (himp.2 q hq (hP.2.2.1 q hq) (hφ.mono hP hq hqp))).2
      q hq (hP.2.2.1 q hq) (hψ.mono hP hq hqp)

/-- Semantic unfolding of weak forcing for existential formulas `ψ.ex`. -/
theorem forces_ex_iff {M : ZFClass.{u}} {pSet leSet one p : ZFSet.{u}}
    {n : ℕ} {ψ : Language.set.BoundedFormula Empty (n + 1)} {τ : Fin n → M} :
    Forces M pSet leSet one p ψ.ex τ ↔
      p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧
          ∃ σ : M, Forces M pSet leSet one r ψ (Fin.snoc τ σ) := by
  change Forces M pSet leSet one p ψ.not.all.not τ ↔ _
  rw [forces_not_iff]
  constructor
  · rintro ⟨hp, hno⟩
    refine ⟨hp, fun q hq hqp ↦ ?_⟩
    have hna := hno q hq hqp; rw [forces_all] at hna; push Not at hna
    obtain ⟨σ, hnot⟩ := hna hq; rw [forces_not_iff] at hnot; push Not at hnot
    obtain ⟨r, hr, hrq, hψ⟩ := hnot hq; exact ⟨r, hr, hrq, σ, hψ⟩
  · rintro ⟨hp, hd⟩
    refine ⟨hp, fun q hq hqp hall ↦ ?_⟩
    rw [forces_all] at hall
    obtain ⟨r, hr, hrq, σ, hψ⟩ := hd q hq hqp
    exact (forces_not_iff.mp (hall.2 σ)).2 r hr hrq hψ

/-- Parameter-free atomic membership formula `v_i ∈ v_j`. -/
def bdMem0 {n : ℕ} (i j : Fin n) : Language.set.BoundedFormula Empty n :=
  (Term.var (Sum.inr i)).bdMem (Term.var (Sum.inr j))

@[simp]
theorem forces_bdMem0 {M : ZFClass.{u}} {pSet leSet one p : ZFSet.{u}} {n : ℕ}
    (i j : Fin n) (τ : Fin n → M) :
    Forces M pSet leSet one p (bdMem0 i j) τ =
        ZFSet.ForcesMem pSet leSet p (τ i).val (τ j).val := rfl

private def abstractTerm {α : Type*} {k : ℕ} :
    Language.set.Term (α ⊕ Fin k) →
      Σ m : ℕ, Language.set.Term (Empty ⊕ Fin (m + k)) × (Fin m → α)
  | .var (.inl a) => ⟨1, Term.var (.inr (Fin.castAdd k 0)), ![a]⟩
  | .var (.inr i) => ⟨0, Term.var (.inr (Fin.natAdd 0 i)), Fin.elim0⟩
  | .func f _ => Empty.elim f

private lemma realize_abstractTerm {α N : Type*} [Language.set.Structure N] {k : ℕ}
    (t : Language.set.Term (α ⊕ Fin k)) (v : α → N) (xs : Fin k → N) :
    (abstractTerm t).2.1.realize
        (Sum.elim Empty.elim (Fin.addCases (v ∘ (abstractTerm t).2.2) xs)) =
      t.realize (Sum.elim v xs) := by
  cases t with
  | var x =>
    cases x with
    | inl a => simp [abstractTerm]
    | inr i => simp only [abstractTerm, Term.realize_var, Sum.elim_inr, Fin.addCases_right]
  | func f _ => exact Empty.elim f

private lemma fin_addCases_snoc {N : Type*} {m k : ℕ} (u : Fin m → N) (xs : Fin k → N) (a : N) :
    Fin.addCases (m := m) (n := k + 1) u (Fin.snoc (α := fun _ ↦ N) xs a) =
      Fin.snoc (α := fun _ ↦ N) (Fin.addCases u xs) a := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change Fin.addCases (m := m) (n := k + 1) u (Fin.snoc (α := fun _ ↦ N) xs a)
        (Fin.last (m + k)) =
      Fin.snoc (α := fun _ ↦ N) (Fin.addCases u xs) a (Fin.last (m + k))
    rw [Fin.snoc_last, show Fin.last (m + k) = Fin.natAdd m (Fin.last k) from Fin.ext (by simp),
      Fin.addCases_right, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) j
    · rw [show (Fin.castAdd k r).castSucc = Fin.castAdd (k + 1) r from Fin.ext rfl,
        Fin.addCases_left, Fin.addCases_left]
    · rw [show (Fin.natAdd m s).castSucc = Fin.natAdd m s.castSucc from Fin.ext rfl,
        Fin.addCases_right, Fin.addCases_right, Fin.snoc_castSucc]

private def leftMap (m₁ m₂ k : ℕ) : Fin (m₁ + k) → Fin ((m₁ + m₂) + k) :=
  Fin.addCases (fun i ↦ Fin.castAdd k (Fin.castAdd m₂ i)) (Fin.natAdd (m₁ + m₂))

private def rightMap (m₁ m₂ k : ℕ) : Fin (m₂ + k) → Fin ((m₁ + m₂) + k) :=
  Fin.addCases (fun i ↦ Fin.castAdd k (Fin.natAdd m₁ i)) (Fin.natAdd (m₁ + m₂))

private lemma addCases_comp_leftMap {N : Type*} {m₁ m₂ k : ℕ}
    (u₁ : Fin m₁ → N) (u₂ : Fin m₂ → N) (xs : Fin k → N) :
    Fin.addCases (Fin.addCases u₁ u₂) xs ∘ leftMap m₁ m₂ k = Fin.addCases u₁ xs :=
  funext fun i ↦ Fin.addCases (fun _ ↦ by simp [leftMap]) (fun _ ↦ by simp [leftMap]) i

private lemma addCases_comp_rightMap {N : Type*} {m₁ m₂ k : ℕ}
    (u₁ : Fin m₁ → N) (u₂ : Fin m₂ → N) (xs : Fin k → N) :
    Fin.addCases (Fin.addCases u₁ u₂) xs ∘ rightMap m₁ m₂ k = Fin.addCases u₂ xs :=
  funext fun i ↦ Fin.addCases (fun _ ↦ by simp [rightMap]) (fun _ ↦ by simp [rightMap]) i

private lemma comp_addCases {α β : Type*} {m₁ m₂ : ℕ} (v : α → β)
    (u₁ : Fin m₁ → α) (u₂ : Fin m₂ → α) :
    v ∘ Fin.addCases u₁ u₂ = Fin.addCases (v ∘ u₁) (v ∘ u₂) :=
  funext fun i ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i

/-- Parameter abstraction for bounded first-order formulas: every `BoundedFormula α k` is
equivalent to a parameter-free `BoundedFormula Empty (m + k)` evaluated at finitely many
parameters `ps : Fin m → α`. -/
theorem abstract_boundedFormula {α : Type*} :
    ∀ {k : ℕ} (φ : Language.set.BoundedFormula α k),
      ∃ (m : ℕ) (ψ : Language.set.BoundedFormula Empty (m + k)) (ps : Fin m → α),
        ∀ {N : Type*} [Language.set.Structure N] (v : α → N) (xs : Fin k → N),
          φ.Realize v xs ↔ ψ.Realize Empty.elim (Fin.addCases (v ∘ ps) xs)
  | _, .falsum => ⟨0, .falsum, Fin.elim0, fun _ _ ↦ Iff.rfl⟩
  | k, .equal t₁ t₂ => by
    let a₁ := abstractTerm t₁; let a₂ := abstractTerm t₂
    refine ⟨a₁.1 + a₂.1,
      BoundedFormula.equal (BoundedFormula.reindexTerm (leftMap a₁.1 a₂.1 k) a₁.2.1)
        (BoundedFormula.reindexTerm (rightMap a₁.1 a₂.1 k) a₂.2.1),
      Fin.addCases a₁.2.2 a₂.2.2, fun v xs ↦ ?_⟩
    simp only [BoundedFormula.Realize, BoundedFormula.realize_reindexTerm, comp_addCases,
      addCases_comp_leftMap, addCases_comp_rightMap, a₁, a₂, realize_abstractTerm]
  | k, .rel R ts => by
    cases R
    let a₁ := abstractTerm (ts 0); let a₂ := abstractTerm (ts 1)
    refine ⟨a₁.1 + a₂.1,
      (BoundedFormula.reindexTerm (leftMap a₁.1 a₂.1 k) a₁.2.1).bdMem
        (BoundedFormula.reindexTerm (rightMap a₁.1 a₂.1 k) a₂.2.1),
      Fin.addCases a₁.2.2 a₂.2.2, fun v xs ↦ ?_⟩
    simp only [BoundedFormula.Realize, Term.realize_bdMem, BoundedFormula.realize_reindexTerm,
      comp_addCases, addCases_comp_leftMap, addCases_comp_rightMap, a₁, a₂, realize_abstractTerm]
    exact iff_of_eq (congrArg (Structure.RelMap Language.memSymb)
      (funext fun i ↦ by fin_cases i <;> rfl))
  | k, .imp φ₁ φ₂ => by
    obtain ⟨m₁, ψ₁, ps₁, h₁⟩ := abstract_boundedFormula φ₁
    obtain ⟨m₂, ψ₂, ps₂, h₂⟩ := abstract_boundedFormula φ₂
    refine ⟨m₁ + m₂,
      (BoundedFormula.reindex (leftMap m₁ m₂ k) ψ₁).imp
        (BoundedFormula.reindex (rightMap m₁ m₂ k) ψ₂),
      Fin.addCases ps₁ ps₂, fun v xs ↦ ?_⟩
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_reindex, comp_addCases,
      addCases_comp_leftMap, addCases_comp_rightMap, h₁ v xs, h₂ v xs]
  | _, .all φ => by
    obtain ⟨m, ψ, ps, h⟩ := abstract_boundedFormula φ
    refine ⟨m, ψ.all, ps, fun v xs ↦ ?_⟩
    simp only [BoundedFormula.realize_all]
    exact forall_congr' fun a ↦ (h v (Fin.snoc xs a)).trans (by rw [fin_addCases_snoc])

/-- Parameter abstraction combined with Cohen's Truth Lemma for formulas with parameters in
`M.genericExtension G`. -/
theorem abstract_boundedFormula_genericExtension {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G)
    {k : ℕ} (φ : Language.set.BoundedFormula (M.genericExtension G) k) :
    ∃ (m : ℕ) (ψ : Language.set.BoundedFormula Empty (m + k)) (σ : Fin m → M),
      ∀ (τ : Fin k → M),
        φ.Realize id (fun i ↦ (⟨ZFSet.nameVal G (τ i).val,
            mem_genericExtension_iff.mpr ⟨(τ i).val,
                (τ i).property, rfl⟩⟩ : M.genericExtension G)) ↔
          ∃ p ∈ G, Forces M pSet leSet one p ψ (Fin.addCases σ τ) := by
  classical
  obtain ⟨m, ψ, ps, h⟩ := abstract_boundedFormula φ
  let σ : Fin m → M := fun i ↦
    ⟨Classical.choose (mem_genericExtension_iff.mp (ps i).property),
     (Classical.choose_spec (mem_genericExtension_iff.mp (ps i).property)).1⟩
  have hσval : ∀ i : Fin m,
      (⟨ZFSet.nameVal G (σ i).val,
        mem_genericExtension_iff.mpr ⟨(σ i).val, (σ i).property, rfl⟩⟩ : M.genericExtension G) =
            ps i :=
    fun i ↦ Subtype.ext (Classical.choose_spec (mem_genericExtension_iff.mp (ps i).property)).2
  refine ⟨m, ψ, σ, fun τ ↦ ?_⟩
  rw [h id, ← forces_iff_realize_genericExtension hM hP hpM hleM honeM hG ψ (Fin.addCases σ τ)]
  exact iff_of_eq (congrArg (ψ.Realize Empty.elim)
    (funext fun i ↦ Fin.addCases (fun r ↦ by simp [hσval r]) (fun _ ↦ by simp) i))

/-- The ground model `M` is contained in its generic extension `M.genericExtension G` via
canonical check-names. -/
theorem subset_genericExtension {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    M ⊆ M.genericExtension G := fun x hx ↦
  mem_genericExtension_iff.mpr
    ⟨ZFSet.checkName one x, hM.checkName_mem honeM hx, ZFSet.nameVal_checkName hG.2.1 x⟩

/-- The generic extension `M.genericExtension G` is a transitive class. -/
theorem isTransitiveClass_genericExtension {M : ZFClass.{u}} (hM : M.IsZFModel)
    (G : Set ZFSet.{u}) : (M.genericExtension G).IsTransitiveClass := by
  intro x hx y hy
  obtain ⟨τ, hτM, rfl⟩ := mem_genericExtension_iff.mp hx
  obtain ⟨σ, _, _, hσ, rfl⟩ := ZFSet.mem_nameVal_iff.mp hy
  exact mem_genericExtension_iff.mpr
    ⟨σ, pair_left_mem_of_isTransitive hM.isTransitiveClass (hM.isTransitiveClass hτM hσ), rfl⟩

/-- Ordinal absoluteness: `M` and `M.genericExtension G` contain the exact same ordinals. -/
theorem toZFSet_mem_genericExtension_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) (α : Ordinal.{u}) :
    α.toZFSet ∈ M.genericExtension G ↔ α.toZFSet ∈ M := by
  refine ⟨fun h ↦ ?_, fun h ↦ subset_genericExtension hM honeM hG h⟩
  obtain ⟨τ, hτM, hval⟩ := mem_genericExtension_iff.mp h
  have hle : α ≤ τ.rank := by
    rw [← Ordinal.rank_toZFSet α, ← hval]
    exact ZFSet.rank_nameVal_le G τ
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact hM.rank_toZFSet_mem hτM
  · exact hM.isTransitiveClass.mem_of_mem (hM.rank_toZFSet_mem hτM)
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)

/-! ### 3. Relativized $\mathrm{ZF}$ Axioms in $M[G]$ -/

theorem IsRudimentaryClosed.pairName_mem {M : ZFClass.{u}} (hrud : M.IsRudimentaryClosed)
    {one a b : ZFSet.{u}} (honeM : one ∈ M) (haM : a ∈ M) (hbM : b ∈ M) :
    ZFSet.pairName one a b ∈ M :=
  hrud.upair_mem (hrud.pair_mem (hrud.singleton_mem (hrud.pair_mem haM honeM)) honeM)
    (hrud.pair_mem (hrud.upair_mem (hrud.pair_mem haM honeM) (hrud.pair_mem hbM honeM)) honeM)

/-- The generic extension `M.genericExtension G` satisfies the Comprehension axiom schema. -/
theorem satisfiesComprehension_genericExtension {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).SatisfiesComprehension := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  rw [satisfiesComprehension_iff_boundedFormula]
  intro x hx φ
  obtain ⟨τ, hτM, rfl⟩ := mem_genericExtension_iff.mp hx
  obtain ⟨m, ψ, σ, hψ⟩ :=
    abstract_boundedFormula_genericExtension hM hP hpM hleM honeM hG φ
  let domτ : ZFSet.{u} := τ.sUnion.sUnion
  have hdomM : domτ ∈ M := hrud.sUnion_mem (hrud.sUnion_mem hτM)
  have hdMem : IsDef M 2 (fun xs ↦ ZFSet.ForcesMem pSet leSet (xs 0).val (xs 1).val τ) :=
    (((((zfDef_forcesMem.toIsDef hM).fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩).relabel
      ![1, 2, 0]).fix ⟨τ, hτM⟩).congr fun _ ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hdPsi : IsDef M 2 (fun xs ↦
      Forces M pSet leSet one (xs 0).val ψ (Fin.addCases σ ![xs 1])) :=
    (isDef_forces_addCases hM hpM hleM honeM ψ σ).congr fun xs ↦
      iff_of_eq (congrArg (Forces M pSet leSet one (xs 0).val ψ)
        (funext fun i ↦ Fin.addCases (fun _ ↦ by simp) (fun j ↦ by fin_cases j; simp) i))
  let ρ : ZFSet.{u} := (domτ.prod pSet).sep fun z ↦
    ∃ π p : M, z = ZFSet.pair π.val p.val ∧
      ZFSet.ForcesMem pSet leSet p.val π.val τ ∧
      Forces M pSet leSet one p.val ψ (Fin.addCases σ ![π])
  have hρM : ρ ∈ M :=
    (IsDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <|
      IsDef.ex (IsDef.ex (((zfDef_isPair.toIsDef hM).relabel ![1, 0, 2]).and
        ((hdMem.relabel ![0, 1]).and (hdPsi.relabel ![0, 1])))))
      |>.sep_mem htr hM.satisfiesComprehension (hrud.prod_mem hdomM hpM)
  refine mem_genericExtension_iff.mpr ⟨ρ, hρM, ?_⟩
  ext z
  rw [ZFSet.mem_nameVal_iff, ZFSet.mem_sep]
  constructor
  · rintro ⟨π, p, hpG, hpair, rfl⟩
    obtain ⟨_, π', p', hEq, hfm, hfp⟩ := ZFSet.mem_sep.mp hpair
    obtain ⟨hπEq, hpEq⟩ := ZFSet.pair_injective hEq
    have hπM : π ∈ M := hπEq ▸ π'.property
    have hmem : ZFSet.nameVal G π ∈ ZFSet.nameVal G τ :=
      (truth_forcesMem hM hP hpM hleM hG hπM hτM).mpr ⟨p, hpG, hπEq ▸ hpEq ▸ hfm⟩
    refine ⟨hmem, mem_genericExtension_iff.mpr ⟨π, hπM, rfl⟩, ?_⟩
    have hπSub : (⟨π, hπM⟩ : M) = π' := Subtype.ext hπEq
    have hreal := (hψ ![⟨π, hπM⟩]).mpr ⟨p, hpG, hpEq ▸ hπSub ▸ hfp⟩
    convert hreal using 1
    funext i; fin_cases i; rfl
  · rintro ⟨hz, _, hφ⟩
    obtain ⟨π, s, hsG, hπs, rfl⟩ := ZFSet.mem_nameVal_iff.mp hz
    have hπM := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hτM hπs)
    have hfm_s : ZFSet.ForcesMem pSet leSet s π τ :=
      ⟨hG.1 s hsG, fun q hq hqs ↦ ⟨q, hq, hP.2.2.1 q hq, π, s, hπs, hqs,
        ZFSet.forcesEq_refl hP hq π⟩⟩
    have hreal' : φ.Realize id (fun i ↦ (⟨ZFSet.nameVal G ((![⟨π, hπM⟩] : Fin 1 → M) i).val,
        mem_genericExtension_iff.mpr ⟨_, (![⟨π, hπM⟩] : Fin 1 → M) i |>.property, rfl⟩⟩ :
        M.genericExtension G)) := by
      convert hφ using 1; funext i; fin_cases i; rfl
    obtain ⟨q, hqG, hfq⟩ := (hψ ![⟨π, hπM⟩]).mp hreal'
    obtain ⟨p, hpG, hps, hpq⟩ := hG.2.2.2.1 s hsG q hqG
    have hp := hG.1 p hpG
    refine ⟨π, p, hpG, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
      ⟨ZFSet.left_mem_sUnion_sUnion hπs, hp⟩, ⟨π, hπM⟩, ⟨p, htr.mem_of_mem hpM hp⟩, rfl,
      hfm_s.mono hP hp hps, hfq.mono hP hp hpq⟩, rfl⟩

theorem isDef_pairName {M : ZFClass.{u}} (hM : M.IsZFModel) {one : ZFSet.{u}} (honeM : one ∈ M) :
    IsDef M 3 (fun xs ↦ (xs 2).val = ZFSet.pairName one (xs 0).val (xs 1).val) := by
  let hrud := hM.isRudimentaryClosed
  have hdPair := zfDef_isPair.toIsDef hM
  have hdUpair := zfDef_isUpair.toIsDef hM
  have hdPairOne : IsDef M 2 (fun xs ↦ (xs 1).val = ZFSet.pair (xs 0).val one) :=
    ((hdPair.relabel ![1, 0, 2]).fix ⟨one, honeM⟩).congr fun _ ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine IsDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · intro hEq
      have ha1 := hrud.pair_mem (xs 0).property honeM
      have hb1 := hrud.pair_mem (xs 1).property honeM
      have hs := hrud.singleton_mem ha1
      have ht := hrud.upair_mem ha1 hb1
      refine ⟨⟨_, ha1⟩, ⟨_, hb1⟩, ⟨_, hs⟩, ⟨_, ht⟩, ⟨_, hrud.pair_mem hs honeM⟩,
        ⟨_, hrud.pair_mem ht honeM⟩, rfl, rfl, ?_, rfl, rfl, rfl, hEq⟩
      ext z; simp
    · rintro ⟨a1, b1, s, t, ps, pt, ha1, hb1, hs, ht, hps, hpt, hu⟩
      have hs' : s.val = {a1.val} := by rw [hs]; ext z; simp
      rw [hu, hps, hpt, hs', ht, ha1, hb1, ZFSet.pairName]) <|
    IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex <|
      (hdPairOne.relabel ![6, 5]).and <| (hdPairOne.relabel ![7, 4]).and <|
      (hdUpair.relabel ![5, 5, 3]).and <| (hdUpair.relabel ![5, 4, 2]).and <|
      (hdPairOne.relabel ![3, 1]).and <| (hdPairOne.relabel ![2, 0]).and <|
      (hdUpair.relabel ![1, 0, 8]))))))

/-- The generic extension `M.genericExtension G` is closed under rudimentary set operations. -/
theorem isRudimentaryClosed_genericExtension {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).IsRudimentaryClosed := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  have hsub := subset_genericExtension hM honeM hG
  have htrG := isTransitiveClass_genericExtension hM G
  have hcompG := satisfiesComprehension_genericExtension hM hP hpM hleM honeM hG
  refine ⟨hsub hrud.empty_mem, hsub hrud.omega_mem, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨τ₁, hτ₁M, rfl⟩ := mem_genericExtension_iff.mp hx
    obtain ⟨τ₂, hτ₂M, rfl⟩ := mem_genericExtension_iff.mp hy
    exact mem_genericExtension_iff.mpr ⟨{ZFSet.pair τ₁ one, ZFSet.pair τ₂ one},
      hrud.upair_mem (hrud.pair_mem hτ₁M honeM) (hrud.pair_mem hτ₂M honeM),
      ZFSet.nameVal_upair hG.2.1 τ₁ τ₂⟩
  · intro x hx
    obtain ⟨τ, hτM, rfl⟩ := mem_genericExtension_iff.mp hx
    let big : ZFSet.{u} := τ.sUnion.sUnion.sUnion.sUnion.sUnion
    have hbigM : big ∈ M :=
      hrud.sUnion_mem (hrud.sUnion_mem (hrud.sUnion_mem (hrud.sUnion_mem (hrud.sUnion_mem hτM))))
    let ρ : ZFSet.{u} := (big.prod pSet).sep fun z ↦
      ∃ π p σ s t : M, z = ZFSet.pair π.val p.val ∧
        ZFSet.pair σ.val s.val ∈ τ ∧ ZFSet.pair π.val t.val ∈ σ.val ∧
        ZFSet.pair p.val s.val ∈ leSet ∧ ZFSet.pair p.val t.val ∈ leSet
    have hρM : ρ ∈ M :=
      (IsDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <|
        IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex <|
          ((zfDef_isPair.toIsDef hM).relabel ![4, 3, 5]).and <|
          (isDef_pairMem_const hM ⟨τ, hτM⟩ 2 1).and <|
          ((zfDef_pairMem.toIsDef hM).relabel ![4, 0, 2]).and <|
          (isDef_pairMem_const hM ⟨leSet, hleM⟩ 3 1).and <|
          (isDef_pairMem_const hM ⟨leSet, hleM⟩ 3 0))))))
      |>.sep_mem htr hM.satisfiesComprehension (hrud.prod_mem hbigM hpM)
    refine mem_genericExtension_iff.mpr ⟨ρ, hρM, ?_⟩
    ext w
    rw [ZFSet.mem_nameVal_iff, ZFSet.mem_sUnion]
    constructor
    · rintro ⟨π, p, hpG, hpair, rfl⟩
      obtain ⟨_, π', p', σ, s, t, hEq, hσs, hπt, hps, hpt⟩ := ZFSet.mem_sep.mp hpair
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      have hsG := hG.2.2.1 p'.val hpG s.val (ZFSet.pair_mem_prod.mp (hP.2.1 hps)).2 hps
      have htG := hG.2.2.1 p'.val hpG t.val (ZFSet.pair_mem_prod.mp (hP.2.1 hpt)).2 hpt
      exact ⟨ZFSet.nameVal G σ.val, ZFSet.mem_nameVal_iff.mpr ⟨σ.val, s.val, hsG, hσs, rfl⟩,
        ZFSet.mem_nameVal_iff.mpr ⟨π'.val, t.val, htG, hπt, rfl⟩⟩
    · rintro ⟨y, hy, hwy⟩
      obtain ⟨σ, s, hsG, hσs, rfl⟩ := ZFSet.mem_nameVal_iff.mp hy
      obtain ⟨π, t, htG, hπt, rfl⟩ := ZFSet.mem_nameVal_iff.mp hwy
      obtain ⟨p, hpG, hps, hpt⟩ := hG.2.2.2.1 s hsG t htG
      have hσbig : σ ∈ τ.sUnion.sUnion := ZFSet.left_mem_sUnion_sUnion hσs
      have hπbig : π ∈ big := ZFSet.left_mem_sUnion_sUnion (ZFSet.mem_sUnion.mpr ⟨σ, hσbig, hπt⟩)
      have hσM := htr.mem_of_mem (hrud.sUnion_mem (hrud.sUnion_mem hτM)) hσbig
      refine ⟨π, p, hpG, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hπbig, hG.1 p hpG⟩,
        ⟨π, htr.mem_of_mem hbigM hπbig⟩, ⟨p, htr.mem_of_mem hpM (hG.1 p hpG)⟩,
        ⟨σ, hσM⟩, ⟨s, pair_right_mem_of_isTransitive htr (htr.mem_of_mem hτM hσs)⟩,
        ⟨t, pair_right_mem_of_isTransitive htr (htr.mem_of_mem hσM hπt)⟩,
        rfl, hσs, hπt, hps, hpt⟩, rfl⟩
  · intro x y hx hy
    exact (by ext z; simp [ZFSet.mem_sdiff] : x \ y = x.sep (· ∉ y)) ▸
      ((IsDef.of_mem_const 0 ⟨y, hy⟩).not).sep_mem htrG hcompG hx
  · intro x y hx hy
    obtain ⟨τ₁, hτ₁M, rfl⟩ := mem_genericExtension_iff.mp hx
    obtain ⟨τ₂, hτ₂M, rfl⟩ := mem_genericExtension_iff.mp hy
    let D₁ := τ₁.sUnion.sUnion; let D₂ := τ₂.sUnion.sUnion
    have hD₁M : D₁ ∈ M := hrud.sUnion_mem (hrud.sUnion_mem hτ₁M)
    have hD₂M : D₂ ∈ M := hrud.sUnion_mem (hrud.sUnion_mem hτ₂M)
    have hdPP := zfDef_isPairPair.toIsDef hM
    let W : ZFSet.{u} := (D₁.prod (D₂.prod pSet)).sep fun q ↦
      ∃ a b p s t : M, q = ZFSet.pair a.val (ZFSet.pair b.val p.val) ∧
        ZFSet.pair a.val s.val ∈ τ₁ ∧ ZFSet.pair b.val t.val ∈ τ₂ ∧
        ZFSet.pair p.val s.val ∈ leSet ∧ ZFSet.pair p.val t.val ∈ leSet
    have hWM : W ∈ M :=
      (IsDef.congr (fun _ ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <|
        IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex <|
          (hdPP.relabel ![4, 3, 2, 5]).and <|
          (isDef_pairMem_const hM ⟨τ₁, hτ₁M⟩ 4 1).and <|
          (isDef_pairMem_const hM ⟨τ₂, hτ₂M⟩ 3 0).and <|
          (isDef_pairMem_const hM ⟨leSet, hleM⟩ 2 1).and <|
          (isDef_pairMem_const hM ⟨leSet, hleM⟩ 2 0))))))
      |>.sep_mem htr hM.satisfiesComprehension (hrud.prod_mem hD₁M (hrud.prod_mem hD₂M hpM))
    have hdP : IsDef M 2 fun xs ↦
        ∃ a b p w : M, (xs 0).val = ZFSet.pair a.val (ZFSet.pair b.val p.val) ∧
          w.val = ZFSet.pairName one a.val b.val ∧ (xs 1).val = ZFSet.pair w.val p.val :=
      IsDef.congr (fun _ ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <|
      IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex <|
        (hdPP.relabel ![3, 2, 1, 4]).and <|
        ((isDef_pairName hM honeM).relabel ![3, 2, 0]).and <|
        ((zfDef_isPair.toIsDef hM).relabel ![0, 1, 5]))))
    have huniq : ∀ q : M, q.val ∈ W → ∃! z : M,
        ∃ a b p w : M, q.val = ZFSet.pair a.val (ZFSet.pair b.val p.val) ∧
          w.val = ZFSet.pairName one a.val b.val ∧ z.val = ZFSet.pair w.val p.val := fun q hq ↦ by
      obtain ⟨_, a, b, p, _, _, hqEq, _, _, _, _⟩ := ZFSet.mem_sep.mp hq
      have hwM := hrud.pairName_mem honeM a.property b.property
      refine ⟨⟨_, hrud.pair_mem hwM p.property⟩, ⟨a, b, p, ⟨_, hwM⟩, hqEq, rfl, rfl⟩,
        fun z ⟨a', b', p', w', hq', hw', hz'⟩ ↦ Subtype.ext ?_⟩
      obtain ⟨ea, hbp⟩ := ZFSet.pair_injective (hqEq.symm.trans hq')
      obtain ⟨eb, ep⟩ := ZFSet.pair_injective hbp
      dsimp only; rw [hz', hw', ← ea, ← eb, ← ep]
    obtain ⟨ρ, hρM, hρ⟩ := hdP.replacement hM.satisfiesReplacement hWM huniq
    refine mem_genericExtension_iff.mpr ⟨ρ, hρM, ?_⟩
    ext w
    rw [ZFSet.mem_nameVal_iff, ZFSet.mem_prod]
    constructor
    · rintro ⟨σ, p, hpG, hpair, rfl⟩
      obtain ⟨_, q, hqW, a, b, p', w', hqEq, hw', hσp⟩ := (hρ _).mp hpair
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hσp
      obtain ⟨_, a', b', p'', s, t, hq', has, hbt, hps, hpt⟩ := ZFSet.mem_sep.mp hqW
      obtain ⟨ea, hbp⟩ := ZFSet.pair_injective (hqEq.symm.trans hq')
      obtain ⟨eb, ep⟩ := ZFSet.pair_injective hbp
      have hsG := hG.2.2.1 p'.val hpG s.val (ZFSet.pair_mem_prod.mp (hP.2.1 (ep ▸ hps))).2
          (ep ▸ hps)
      have htG := hG.2.2.1 p'.val hpG t.val (ZFSet.pair_mem_prod.mp (hP.2.1 (ep ▸ hpt))).2
          (ep ▸ hpt)
      exact ⟨ZFSet.nameVal G a.val, ZFSet.mem_nameVal_iff.mpr ⟨a.val, s.val, hsG, ea ▸ has, rfl⟩,
        ZFSet.nameVal G b.val, ZFSet.mem_nameVal_iff.mpr ⟨b.val, t.val, htG, eb ▸ hbt, rfl⟩,
        by rw [hw', ZFSet.nameVal_pairName hG.2.1]⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨a, s, hsG, has, rfl⟩ := ZFSet.mem_nameVal_iff.mp hu
      obtain ⟨b, t, htG, hbt, rfl⟩ := ZFSet.mem_nameVal_iff.mp hv
      obtain ⟨p, hpG, hps, hpt⟩ := hG.2.2.2.1 s hsG t htG
      have haD := ZFSet.left_mem_sUnion_sUnion has; have hbD := ZFSet.left_mem_sUnion_sUnion hbt
      have haM := htr.mem_of_mem hD₁M haD; have hbM := htr.mem_of_mem hD₂M hbD
      have hpM' := htr.mem_of_mem hpM (hG.1 p hpG)
      have hwM := hrud.pairName_mem honeM haM hbM
      have hqW : ZFSet.pair a (ZFSet.pair b p) ∈ W := ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨haD, ZFSet.pair_mem_prod.mpr ⟨hbD, hG.1 p hpG⟩⟩,
          ⟨a, haM⟩, ⟨b, hbM⟩, ⟨p, hpM'⟩,
          ⟨s, pair_right_mem_of_isTransitive htr (htr.mem_of_mem hτ₁M has)⟩,
          ⟨t, pair_right_mem_of_isTransitive htr (htr.mem_of_mem hτ₂M hbt)⟩,
          rfl, has, hbt, hps, hpt⟩
      exact ⟨ZFSet.pairName one a b, p, hpG,
        (hρ _).mpr ⟨hrud.pair_mem hwM hpM', ⟨_, hrud.pair_mem haM (hrud.pair_mem hbM hpM')⟩,
          hqW, ⟨a, haM⟩, ⟨b, hbM⟩, ⟨p, hpM'⟩, ⟨_, hwM⟩, rfl, rfl, rfl⟩,
        ZFSet.nameVal_pairName hG.2.1 a b⟩

/-- The generic extension `M.genericExtension G` satisfies the Powerset axiom. -/
theorem satisfiesPowerset_genericExtension {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).SatisfiesPowerset := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  have htrG := isTransitiveClass_genericExtension hM G
  have hcompG := satisfiesComprehension_genericExtension hM hP hpM hleM honeM hG
  intro x hx
  obtain ⟨τ, hτM, rfl⟩ := mem_genericExtension_iff.mp hx
  let D : ZFSet.{u} := τ.sUnion.sUnion
  have hDM : D ∈ M := hrud.sUnion_mem (hrud.sUnion_mem hτM)
  let P : ZFSet.{u} := (D.prod pSet).powerset.sep (· ∈ M)
  have hPM : P ∈ M := hM.satisfiesPowerset _ (hrud.prod_mem hDM hpM)
  let B : ZFSet.{u} := P.prod {one}
  have hBM : B ∈ M := hrud.prod_mem hPM (hrud.singleton_mem honeM)
  have hBG : ZFSet.nameVal G B ∈ M.genericExtension G := mem_genericExtension_iff.mpr ⟨B, hBM, rfl⟩
  have hpowEq : (ZFSet.nameVal G τ).powerset.sep (· ∈ M.genericExtension G) =
      (ZFSet.nameVal G B).sep (· ⊆ ZFSet.nameVal G τ) := by
    ext y
    rw [ZFSet.mem_sep, ZFSet.mem_sep, ZFSet.mem_powerset]
    constructor
    · rintro ⟨hysub, hyG⟩
      obtain ⟨ρ, hρM, rfl⟩ := mem_genericExtension_iff.mp hyG
      have hdMem : IsDef M 2 (fun xs ↦ ZFSet.ForcesMem pSet leSet (xs 0).val (xs 1).val ρ) :=
        (((((zfDef_forcesMem.toIsDef hM).fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩).relabel
          ![1, 2, 0]).fix ⟨ρ, hρM⟩).congr fun _ ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]
      let ρ' : ZFSet.{u} := (D.prod pSet).sep fun z ↦
        ∃ σ p : M, z = ZFSet.pair σ.val p.val ∧ ZFSet.ForcesMem pSet leSet p.val σ.val ρ
      have hρ'M : ρ' ∈ M :=
        (IsDef.congr (fun _ ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]) <|
          IsDef.ex (IsDef.ex (((zfDef_isPair.toIsDef hM).relabel ![1, 0, 2]).and
            (hdMem.relabel ![0, 1]))))
          |>.sep_mem htr hM.satisfiesComprehension (hrud.prod_mem hDM hpM)
      have hρ'P : ρ' ∈ P := ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ZFSet.sep_subset, hρ'M⟩
      have hvalEq : ZFSet.nameVal G ρ' = ZFSet.nameVal G ρ := by
        ext w
        rw [ZFSet.mem_nameVal_iff]
        constructor
        · rintro ⟨σ, p, hpG, hpair, rfl⟩
          obtain ⟨_, σ', p', hEq, hfm⟩ := ZFSet.mem_sep.mp hpair
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
          exact (truth_forcesMem hM hP hpM hleM hG σ'.property hρM).mpr ⟨p'.val, hpG, hfm⟩
        · intro hw
          obtain ⟨σ, s, _, hσs, rfl⟩ := ZFSet.mem_nameVal_iff.mp (hysub hw)
          have hσD := ZFSet.left_mem_sUnion_sUnion hσs
          have hσM := htr.mem_of_mem hDM hσD
          obtain ⟨p, hpG, hfm⟩ := (truth_forcesMem hM hP hpM hleM hG hσM hρM).mp hw
          have hp := hG.1 p hpG
          exact ⟨σ, p, hpG, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hσD, hp⟩,
            ⟨σ, hσM⟩, ⟨p, htr.mem_of_mem hpM hp⟩, rfl, hfm⟩, rfl⟩
      exact ⟨ZFSet.mem_nameVal_iff.mpr ⟨ρ', one, hG.2.1,
          ZFSet.pair_mem_prod.mpr ⟨hρ'P, ZFSet.mem_singleton.mpr rfl⟩, hvalEq⟩, hysub⟩
    · rintro ⟨hyB, hysub⟩; exact ⟨hysub, htrG.mem_of_mem hBG hyB⟩
  have hdSub : IsDef (M.genericExtension G) 1 fun xs ↦ (xs 0).val ⊆ ZFSet.nameVal G τ :=
    (IsDef.all ((IsDef.of_mem 0 1).imp (IsDef.of_mem_const 0 ⟨_, hx⟩))).congr fun xs ↦
      ⟨fun h z hz ↦ h hz, fun h z hz ↦ h ⟨z, htrG.mem_of_mem (xs 0).property hz⟩ hz⟩
  exact hpowEq ▸ hdSub.sep_mem htrG hcompG hBG

/-- The generic extension `M.genericExtension G` satisfies the Replacement axiom schema. -/
theorem satisfiesReplacement_genericExtension {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).SatisfiesReplacement := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  have htrG := isTransitiveClass_genericExtension hM G
  have hcompG := satisfiesComprehension_genericExtension hM hP hpM hleM honeM hG
  rw [satisfiesReplacement_iff_boundedFormula]
  intro x hx ψ huniq
  obtain ⟨τ, hτM, rfl⟩ := mem_genericExtension_iff.mp hx
  obtain ⟨m, θ, σ, hθ⟩ :=
    abstract_boundedFormula_genericExtension hM hP hpM hleM honeM hG ψ
  let D : ZFSet.{u} := τ.sUnion.sUnion
  have hDM : D ∈ M := hrud.sUnion_mem (hrud.sUnion_mem hτM)
  let Q : ZFSet.{u} := D.prod pSet
  have hQM : Q ∈ M := hrud.prod_mem hDM hpM
  have hdTheta : IsDef M 3 (fun xs ↦
      Forces M pSet leSet one (xs 0).val θ (Fin.addCases σ ![xs 1, xs 2])) :=
    (isDef_forces_addCases hM hpM hleM honeM θ σ).congr fun xs ↦
      iff_of_eq (congrArg (Forces M pSet leSet one (xs 0).val θ)
        (funext fun i ↦ Fin.addCases (fun _ ↦ by simp) (fun j ↦ by fin_cases j <;> simp) i))
  let WitAt : ZFSet.{u} → ZFSet.{u} → Prop := fun q α ↦
    ∃ a p b : M, q = ZFSet.pair a.val p.val ∧ b.val.rank.toZFSet = α ∧
      Forces M pSet leSet one p.val θ (Fin.addCases σ ![a, b])
  have hdWitAt : IsDef M 2 (fun xs ↦ WitAt (xs 0).val (xs 1).val) :=
    IsDef.congr (fun xs ↦ by
      simp only [WitAt, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, eq_comm]) <|
    IsDef.ex (IsDef.ex (IsDef.ex <|
      ((zfDef_isPair.toIsDef hM).relabel ![2, 1, 3]).and <|
      (hM.rank_toZFSet_mem_and_def.2.relabel ![0, 4]).and (hdTheta.relabel ![1, 2, 0])))
  let HasWit : ZFSet.{u} → Prop := fun q ↦ ∃ α : M, WitAt q α.val
  have hdHasWit : IsDef M 1 (fun xs ↦ HasWit (xs 0).val) :=
    IsDef.congr (fun xs ↦ by
      simp only [HasWit, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]) <|
    IsDef.ex (hdWitAt.relabel ![1, 0])
  let MinRank : M → M → Prop := fun q α ↦
    (α.val.IsOrdinal ∧ WitAt q.val α.val ∧ ∀ β : M, β.val ∈ α.val → ¬ WitAt q.val β.val) ∨
    (¬ HasWit q.val ∧ α.val = ∅)
  have hdMinRank : IsDef M 2 (fun xs ↦ MinRank (xs 0) (xs 1)) :=
    IsDef.congr (fun xs ↦ by
      simp only [MinRank, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
    ((((zfDef_isOrd.toIsDef hM).relabel ![1]).and (hdWitAt.and
        (IsDef.all ((IsDef.of_mem 0 2).imp ((hdWitAt.relabel ![1, 0]).not))))).or
      ((hdHasWit.relabel ![0]).not.and (IsDef.of_const_eq 1 ⟨∅, hrud.empty_mem⟩)))
  have huniqQ : ∀ q : M, q.val ∈ Q → ∃! α : M, MinRank q α := fun q _ ↦ by
    by_cases hw : HasWit q.val
    · let S : Set Ordinal.{u} := {o : Ordinal.{u} | WitAt q.val o.toZFSet}
      have hSne : S.Nonempty := by
        obtain ⟨α, a, p, b, hq, hbr, hfp⟩ := hw
        exact ⟨b.val.rank, a, p, b, hq, hbr.symm ▸ hbr, hfp⟩
      let o₀ := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) S hSne
      have ho₀ : WitAt q.val o₀.toZFSet := WellFounded.min_mem _ S hSne
      have ⟨_, _, b₀, _, hb₀r, _⟩ := ho₀
      have ho₀M : o₀.toZFSet ∈ M := hb₀r ▸ hM.rank_toZFSet_mem b₀.property
      refine ⟨⟨o₀.toZFSet, ho₀M⟩, .inl ⟨ZFSet.isOrdinal_toZFSet o₀, ho₀, fun β hβ hW ↦ ?_⟩,
        fun α hα ↦ Subtype.ext ?_⟩
      · obtain ⟨γ, hγ, hβEq⟩ := Ordinal.mem_toZFSet_iff.mp hβ
        exact WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S
          (show WitAt q.val γ.toZFSet from hβEq.symm ▸ hW) hγ
      · rcases hα with ⟨hord, hW, hmin⟩ | ⟨hno, _⟩
        · have hαEq := hord.toZFSet_rank_eq
          rcases lt_trichotomy α.val.rank o₀ with hlt | hEq | hgt
          · exact (WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S
              (show WitAt q.val α.val.rank.toZFSet from hαEq.symm ▸ hW) hlt).elim
          · exact hαEq.symm.trans (congrArg Ordinal.toZFSet hEq)
          · exact (hmin ⟨o₀.toZFSet, ho₀M⟩
              (hαEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt) ho₀).elim
        · exact (hno hw).elim
    · refine ⟨⟨∅, hrud.empty_mem⟩, .inr ⟨hw, rfl⟩, fun α hα ↦ Subtype.ext ?_⟩
      rcases hα with ⟨_, hW, _⟩ | ⟨_, hEq⟩
      · exact (hw ⟨α, hW⟩).elim
      · exact hEq
  obtain ⟨A, hAM, hA⟩ := hdMinRank.replacement hM.satisfiesReplacement hQM huniqQ
  have hAord : ∀ z ∈ A, z.IsOrdinal := fun z hz ↦ by
    obtain ⟨_, _, _, hMR⟩ := (hA z).mp hz
    rcases hMR with ⟨ho, _, _⟩ | ⟨_, rfl⟩
    · exact ho
    · exact Ordinal.toZFSet_zero ▸ ZFSet.isOrdinal_toZFSet 0
  let U : ZFSet.{u} := A.sUnion
  have hUM : U ∈ M := hrud.sUnion_mem hAM
  have hUord : U.IsOrdinal := ZFSet.isOrdinal_sUnion hAord
  let δ : Ordinal.{u} := U.rank + 1
  have hδM : δ.toZFSet ∈ M := by
    rw [Ordinal.toZFSet_add_one, hUord.toZFSet_rank_eq]; exact hrud.insert_mem hUM hUM
  let S : ZFSet.{u} := rankSlice M δ
  let B : ZFSet.{u} := S.prod {one}
  have hBM : B ∈ M := hrud.prod_mem (hM.rankSlice_mem hδM) (hrud.singleton_mem honeM)
  have hBG : ZFSet.nameVal G B ∈ M.genericExtension G := mem_genericExtension_iff.mpr ⟨B, hBM, rfl⟩
  let φimg : Language.set.BoundedFormula (M.genericExtension G) 1 :=
    (((Term.var (.inr 1)).bdMem (Term.var (.inl ⟨_, hx⟩))) ⊓
      (BoundedFormula.reindex ![1, 0] ψ)).ex
  refine ⟨(ZFSet.nameVal G B).sep (fun z ↦ ∃ hz : z ∈ M.genericExtension G,
      φimg.Realize id ![⟨z, hz⟩]), hcompG.sep_boundedFormula_mem hBG φimg, fun z ↦ ?_⟩
  rw [ZFSet.mem_sep]
  have himgIff : ∀ hz : z ∈ M.genericExtension G,
      φimg.Realize id ![⟨z, hz⟩] ↔
        ∃ a : M.genericExtension G, a.val ∈ ZFSet.nameVal G τ ∧ ψ.Realize id ![a, ⟨z, hz⟩] := by
    intro hz
    simp only [φimg, BoundedFormula.realize_ex, BoundedFormula.realize_inf, Term.realize_bdMem,
      Term.realize_var, Sum.elim_inr, Sum.elim_inl, relMap_memSymb, BoundedFormula.realize_reindex,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine exists_congr fun a ↦ and_congr_right fun _ ↦ iff_of_eq (congrArg (ψ.Realize id) ?_)
    funext i; fin_cases i <;> rfl
  constructor
  · rintro ⟨_, hzG, hφ⟩; exact ⟨hzG, (himgIff hzG).mp hφ⟩
  · rintro ⟨hzG, a, ha, hψaz⟩
    obtain ⟨aDot, s, _, has, haEq⟩ := ZFSet.mem_nameVal_iff.mp ha
    obtain ⟨bDot, hbDotM, hbEq⟩ := mem_genericExtension_iff.mp hzG
    have haD := ZFSet.left_mem_sUnion_sUnion has
    have haDotM := htr.mem_of_mem hDM haD
    have hψ' : ψ.Realize id (fun i ↦ (⟨ZFSet.nameVal G ((![⟨aDot, haDotM⟩, ⟨bDot, hbDotM⟩] :
        Fin 2 → M) i).val, mem_genericExtension_iff.mpr
          ⟨_, (![⟨aDot, haDotM⟩, ⟨bDot, hbDotM⟩] : Fin 2 → M) i |>.property, rfl⟩⟩ :
        M.genericExtension G)) := by
      convert hψaz using 1
      funext i; fin_cases i
      · exact Subtype.ext haEq
      · exact Subtype.ext hbEq
    obtain ⟨p, hpG, hfp⟩ := (hθ ![⟨aDot, haDotM⟩, ⟨bDot, hbDotM⟩]).mp hψ'
    have hp := hG.1 p hpG
    have hpM' := htr.mem_of_mem hpM hp
    let q : M := ⟨ZFSet.pair aDot p, hrud.pair_mem haDotM hpM'⟩
    have hqQ : q.val ∈ Q := ZFSet.pair_mem_prod.mpr ⟨haD, hp⟩
    obtain ⟨α, hαMR, _⟩ := huniqQ q hqQ
    have hαA : α.val ∈ A := (hA α.val).mpr ⟨α.property, q, hqQ, hαMR⟩
    have hhasW : HasWit q.val :=
      ⟨⟨bDot.rank.toZFSet, hM.rank_toZFSet_mem hbDotM⟩, ⟨aDot, haDotM⟩, ⟨p, hpM'⟩,
        ⟨bDot, hbDotM⟩, rfl, rfl, hfp⟩
    rcases hαMR with ⟨_, ⟨a', p', b₀, hqEq, hb₀r, hfp₀⟩, _⟩ | ⟨hno, _⟩
    · obtain ⟨ha'Eq, hp'Eq⟩ := ZFSet.pair_injective hqEq
      have ha'Sub : a' = ⟨aDot, haDotM⟩ := Subtype.ext ha'Eq.symm
      have hp'Sub : p' = ⟨p, hpM'⟩ := Subtype.ext hp'Eq.symm
      rw [ha'Sub, hp'Sub] at hfp₀
      have hψb₀ := (hθ ![⟨aDot, haDotM⟩, b₀]).mpr ⟨p, hpG, hfp₀⟩
      have hψb₀' : ψ.Realize id ![a, ⟨ZFSet.nameVal G b₀.val,
          mem_genericExtension_iff.mpr ⟨b₀.val, b₀.property, rfl⟩⟩] := by
        convert hψb₀ using 1
        funext i; fin_cases i
        · exact Subtype.ext haEq.symm
        · rfl
      have hzb₀ : z = ZFSet.nameVal G b₀.val :=
        congrArg Subtype.val ((huniq a ha).unique hψaz hψb₀')
      have hb₀lt : b₀.val.rank < δ := by
        have hle : b₀.val.rank ≤ U.rank := by
          rw [← Ordinal.rank_toZFSet b₀.val.rank, hb₀r]
          exact ZFSet.rank_le_iff.mpr fun u hu ↦
            ZFSet.rank_lt_of_mem (ZFSet.mem_sUnion.mpr ⟨α.val, hαA, hu⟩)
        exact hle.trans_lt (lt_add_one U.rank)
      have hb₀S : b₀.val ∈ S := mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr hb₀lt, b₀.property⟩
      exact ⟨ZFSet.mem_nameVal_iff.mpr ⟨b₀.val, one, hG.2.1,
          ZFSet.pair_mem_prod.mpr ⟨hb₀S, ZFSet.mem_singleton.mpr rfl⟩, hzb₀.symm⟩,
        hzG, (himgIff hzG).mpr ⟨a, ha, hψaz⟩⟩
    · exact (hno hhasW).elim

/-- Every generic extension `M.genericExtension G` of a transitive `ZF` model `M` is a transitive
`ZF` model. -/
theorem isZFModel_genericExtension {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).IsZFModel :=
  ⟨isTransitiveClass_genericExtension hM G,
   isRudimentaryClosed_genericExtension hM hP hpM hleM honeM hG,
   satisfiesPowerset_genericExtension hM hP hpM hleM honeM hG,
   satisfiesComprehension_genericExtension hM hP hpM hleM honeM hG,
   satisfiesReplacement_genericExtension hM hP hpM hleM honeM hG⟩

/-- Minimality of the generic extension: `M[G]` contains a set `gSet` coding `G`, and every
transitive `ZFC` model `N ⊇ M` containing `gSet` contains `M[G]`. -/
theorem exists_gSet_and_minimal {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hpM : pSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    ∃ gSet ∈ M.genericExtension G,
      (∀ p, p ∈ gSet ↔ p ∈ G) ∧
      ∀ N : ZFClass.{u}, N.IsZFCModel → M ⊆ N → gSet ∈ N → M.genericExtension G ⊆ N := by
  let hrud := hM.isRudimentaryClosed
  have hdG : IsDef M 2 (fun xs ↦
      ∃ c : M, c.val = ZFSet.checkName one (xs 0).val ∧ (xs 1).val = ZFSet.pair c.val (xs 0).val) :=
    IsDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
    IsDef.ex (((hM.checkName_mem_and_def honeM).2.relabel ![1, 0]).and
      ((zfDef_isPair.toIsDef hM).relabel ![0, 1, 2]))
  have huniq : ∀ p : M, p.val ∈ pSet → ∃! z : M,
      ∃ c : M, c.val = ZFSet.checkName one p.val ∧ z.val = ZFSet.pair c.val p.val := fun p _ ↦ by
    have hcM := hM.checkName_mem honeM p.property
    refine ⟨⟨_, hrud.pair_mem hcM p.property⟩, ⟨⟨_, hcM⟩, rfl, rfl⟩,
      fun z ⟨c, hc, hz⟩ ↦ Subtype.ext (by dsimp only; rw [hz, hc])⟩
  obtain ⟨Gdot, hGdotM, hGdot⟩ := hdG.replacement hM.satisfiesReplacement hpM huniq
  let gSet : ZFSet.{u} := ZFSet.nameVal G Gdot
  have hcode : ∀ p, p ∈ gSet ↔ p ∈ G := fun p ↦ by
    rw [ZFSet.mem_nameVal_iff]
    constructor
    · rintro ⟨σ, q, hqG, hpair, rfl⟩
      obtain ⟨_, q', _, c, hc, hEq⟩ := (hGdot _).mp hpair
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      rw [hc, ZFSet.nameVal_checkName hG.2.1]; exact hqG
    · intro hpG
      have hpp := hG.1 p hpG
      have hpM' := hM.isTransitiveClass.mem_of_mem hpM hpp
      have hcM := hM.checkName_mem honeM hpM'
      exact ⟨ZFSet.checkName one p, p, hpG,
        (hGdot _).mpr ⟨hrud.pair_mem hcM hpM', ⟨p, hpM'⟩, hpp, ⟨_, hcM⟩, rfl, rfl⟩,
        ZFSet.nameVal_checkName hG.2.1 p⟩
  refine ⟨gSet, mem_genericExtension_iff.mpr ⟨Gdot, hGdotM, rfl⟩, hcode,
    fun N hN hMN hgSetN y hy ↦ ?_⟩
  obtain ⟨τ, hτM, rfl⟩ := mem_genericExtension_iff.mp hy
  exact hN.isZFModel.nameVal_mem hgSetN hcode (hMN hτM)

end ZFClass
